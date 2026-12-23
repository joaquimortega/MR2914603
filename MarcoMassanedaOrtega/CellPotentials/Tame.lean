/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Integrals

/-!
# Logarithmic potentials of tame measures

Adapted from MR2006561 (`MarcoMassanedaOrtega/CellPotentials/Tame.lean`), see `VENDORED_D.md`.
-/

open MeasureTheory Metric Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO.Cells

/-- **No atoms**: a measure with bounded logarithmic energy at the scale `ρ_μ` (`μ` doubling)
has no atoms. -/
theorem measure_singleton_eq_zero_of_logEnergy_le {Cd : ℝ≥0} {μ γ : Measure ℂ} {E : ℝ}
    (hμ : IsDoublingMeasure μ Cd)
    (h : ∀ z : ℂ, ∫⁻ ζ, ENNReal.ofReal (Real.log (massRadius μ z / ‖z - ζ‖)) ∂γ ≤
      ENNReal.ofReal E)
    (a : ℂ) : γ {a} = 0 := by
  have hρa := hμ.massRadius_pos a
  have key : ∀ T : ℝ, 0 ≤ T → γ {a} * ENNReal.ofReal T ≤ ENNReal.ofReal E := by
    intro T hT
    set ε := massRadius μ a / (2 * Real.exp T) with hε
    have hexp : 1 ≤ Real.exp T := Real.one_le_exp hT
    have hε0 : 0 < ε := by positivity
    have hεle : ε ≤ massRadius μ a / 2 := by
      rw [hε]; exact div_le_div_of_nonneg_left hρa.le (by norm_num) (by linarith)
    set z' : ℂ := a + (ε : ℂ)
    have hdist : ‖z' - a‖ = ε := by
      simp only [z', add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
    have hρz' : massRadius μ a / 2 ≤ massRadius μ z' := by
      have h1 := hμ.lipschitzWith_massRadius.dist_le_mul a z'
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm, dist_eq_norm, hdist] at h1
      have := le_abs_self (massRadius μ a - massRadius μ z')
      linarith
    have hlog : T ≤ Real.log (massRadius μ z' / ‖z' - a‖) := by
      rw [hdist]
      have h2 : Real.exp T ≤ massRadius μ z' / ε := by
        rw [le_div_iff₀ hε0, hε]
        have : Real.exp T * (massRadius μ a / (2 * Real.exp T)) = massRadius μ a / 2 := by
          field_simp
        linarith
      calc T = Real.log (Real.exp T) := (Real.log_exp T).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos T) h2
    calc γ {a} * ENNReal.ofReal T
        ≤ γ {a} * ENNReal.ofReal (Real.log (massRadius μ z' / ‖z' - a‖)) := by
          gcongr
      _ = ∫⁻ ζ in {a}, ENNReal.ofReal (Real.log (massRadius μ z' / ‖z' - ζ‖)) ∂γ := by
          rw [lintegral_singleton, mul_comm]
      _ ≤ ∫⁻ ζ, ENNReal.ofReal (Real.log (massRadius μ z' / ‖z' - ζ‖)) ∂γ :=
          setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal E := h z'
  by_contra hne
  by_cases htop : γ {a} = ∞
  · have := key 1 zero_le_one
    rw [htop, ENNReal.ofReal_one, mul_one] at this
    exact ENNReal.ofReal_ne_top (top_le_iff.1 this)
  set w := (γ {a}).toReal with hw
  have hw0 : 0 < w := ENNReal.toReal_pos hne htop
  have h1 := key ((max E 0 + 1) / w) (by positivity)
  rw [← ENNReal.ofReal_toReal htop, ← hw, ← ENNReal.ofReal_mul hw0.le,
    mul_div_cancel₀ _ hw0.ne'] at h1
  rcases (ENNReal.ofReal_le_ofReal_iff' (p := max E 0 + 1) (q := E)).1 h1 with h2 | h2
  · linarith [le_max_left E 0]
  · linarith [le_max_right E 0]

/-- Integrability of `log(|z - ζ|/ρ)` and a bound for its `L¹` norm, from the logarithmic energy
and a bound for the support. -/
theorem integrable_log_div_of_logEnergy_le {γ : Measure ℂ} [IsFiniteMeasure γ] {z : ℂ}
    {ρ B E : ℝ} (hρ : 0 < ρ)
    (hE : ∫⁻ ζ, ENNReal.ofReal (Real.log (ρ / ‖z - ζ‖)) ∂γ ≤ ENNReal.ofReal E)
    (hsupp : ∀ᵐ ζ ∂γ, ‖z - ζ‖ ≤ B * ρ) :
    Integrable (fun ζ ↦ Real.log (‖z - ζ‖ / ρ)) γ ∧
      ∫ ζ, |Real.log (‖z - ζ‖ / ρ)| ∂γ ≤ γ.real univ * max (Real.log B) 0 + max E 0 := by
  set f : ℂ → ℝ := fun ζ ↦ Real.log (‖z - ζ‖ / ρ) with hf
  have hfm : Measurable f := by fun_prop
  set b := max (Real.log B) 0
  have hb0 : 0 ≤ b := le_max_right _ _
  have hpt : ∀ᵐ ζ ∂γ, ENNReal.ofReal |f ζ| ≤
      ENNReal.ofReal b + ENNReal.ofReal (Real.log (ρ / ‖z - ζ‖)) := by
    filter_upwards [hsupp] with ζ hζ
    have hneg : -f ζ = Real.log (ρ / ‖z - ζ‖) := by
      rw [hf, ← Real.log_inv, inv_div]
    have hpos : f ζ ≤ b := by
      rcases (norm_nonneg (z - ζ)).eq_or_lt with h0 | h0
      · rw [hf]; dsimp only; rw [← h0, zero_div, Real.log_zero]; exact hb0
      · exact (Real.log_le_log (div_pos h0 hρ) ((div_le_iff₀ hρ).2 hζ)).trans (le_max_left _ _)
    have habs : |f ζ| ≤ b + max (Real.log (ρ / ‖z - ζ‖)) 0 := by
      rw [← hneg]
      rcases le_or_gt 0 (f ζ) with h | h
      · rw [abs_of_nonneg h]; linarith [le_max_right (-f ζ) 0]
      · rw [abs_of_neg h]; linarith [le_max_left (-f ζ) 0]
    calc ENNReal.ofReal |f ζ| ≤ ENNReal.ofReal (b + max (Real.log (ρ / ‖z - ζ‖)) 0) :=
          ENNReal.ofReal_le_ofReal habs
      _ = ENNReal.ofReal b + ENNReal.ofReal (max (Real.log (ρ / ‖z - ζ‖)) 0) :=
          ENNReal.ofReal_add hb0 (le_max_right _ _)
      _ = ENNReal.ofReal b + ENNReal.ofReal (Real.log (ρ / ‖z - ζ‖)) := by
          congr 1
          rcases le_or_gt 0 (Real.log (ρ / ‖z - ζ‖)) with h | h
          · rw [max_eq_left h]
          · rw [max_eq_right h.le, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h.le]
  have hlint : ∫⁻ ζ, ENNReal.ofReal |f ζ| ∂γ ≤ γ univ * ENNReal.ofReal b + ENNReal.ofReal E := by
    calc ∫⁻ ζ, ENNReal.ofReal |f ζ| ∂γ
        ≤ ∫⁻ ζ, (ENNReal.ofReal b + ENNReal.ofReal (Real.log (ρ / ‖z - ζ‖))) ∂γ :=
          lintegral_mono_ae hpt
      _ = γ univ * ENNReal.ofReal b + ∫⁻ ζ, ENNReal.ofReal (Real.log (ρ / ‖z - ζ‖)) ∂γ := by
          rw [lintegral_add_left measurable_const, lintegral_const, mul_comm]
      _ ≤ γ univ * ENNReal.ofReal b + ENNReal.ofReal E := by gcongr
  have hfin : γ univ * ENNReal.ofReal b + ENNReal.ofReal E < ∞ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (measure_lt_top γ univ) ENNReal.ofReal_lt_top,
      ENNReal.ofReal_lt_top⟩
  have hint : Integrable f γ := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs]
    exact hlint.trans_lt hfin
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
    hint.abs.aestronglyMeasurable]
  calc (∫⁻ ζ, ENNReal.ofReal |f ζ| ∂γ).toReal
      ≤ (γ univ * ENNReal.ofReal b + ENNReal.ofReal E).toReal :=
        ENNReal.toReal_mono hfin.ne hlint
    _ = γ.real univ * b + max E 0 := by
        rw [ENNReal.toReal_add (ENNReal.mul_lt_top (measure_lt_top γ univ)
          ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hb0, ENNReal.toReal_ofReal']
        rfl

/-- Without an atom at `z`, `∫ log|z - ζ| dγ = ∫ log(|z - ζ|/ρ) dγ + γ(ℂ) log ρ`. -/
theorem integral_log_norm_sub_eq {γ : Measure ℂ} [IsFiniteMeasure γ] {z : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hz : γ {z} = 0) (hint : Integrable (fun ζ ↦ Real.log (‖z - ζ‖ / ρ)) γ) :
    ∫ ζ, Real.log ‖z - ζ‖ ∂γ = ∫ ζ, Real.log (‖z - ζ‖ / ρ) ∂γ + γ.real univ * Real.log ρ := by
  have hae : ∀ᵐ ζ ∂γ, Real.log ‖z - ζ‖ = Real.log (‖z - ζ‖ / ρ) + Real.log ρ := by
    have : ∀ᵐ ζ ∂γ, ζ ≠ z := by
      rw [ae_iff]; simpa using hz
    filter_upwards [this] with ζ hζ
    have h0 : ‖z - ζ‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hζ.symm)
    rw [Real.log_div h0 hρ.ne']; ring
  rw [integral_congr_ae hae, integral_add hint (integrable_const _), integral_const, smul_eq_mul]

/-- A continuous function is integrable for a finite measure carried by a closed disc. -/
theorem integrable_of_continuous_of_closedBall {α : Measure ℂ} [IsFiniteMeasure α] {c : ℂ}
    {r : ℝ} (hα : α (closedBall c r)ᶜ = 0) {g : ℂ → ℝ} (hg : Continuous g) : Integrable g α := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.mpr hα] with ζ hζ
  exact hC ζ hζ

/-- Lemma 5(a) for a measure dominated by a doubling measure. -/
theorem exists_lintegral_log_le_of_le_smul (Cd : ℝ≥0) :
    ∃ C₅ : ℝ, 0 < C₅ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (K : ℝ) (α : Measure ℂ),
      α ≤ ENNReal.ofReal K • μ → ∀ (z : ℂ) (t : ℝ), 0 < t →
        ∫⁻ ζ, (ball z t).indicator (fun ζ ↦ ENNReal.ofReal (Real.log (2 * t / dist z ζ))) ζ ∂α ≤
          ENNReal.ofReal (max K 0 * C₅) * μ (ball z t) := by
  obtain ⟨C₅, hC₅, h5⟩ := lemma5a Cd
  refine ⟨C₅, hC₅, fun μ hμ K α hα z t ht ↦ ?_⟩
  calc ∫⁻ ζ, (ball z t).indicator (fun ζ ↦ ENNReal.ofReal (Real.log (2 * t / dist z ζ))) ζ ∂α
      ≤ ∫⁻ ζ, (ball z t).indicator (fun ζ ↦ ENNReal.ofReal (Real.log (2 * t / dist z ζ))) ζ
          ∂(ENNReal.ofReal K • μ) := lintegral_mono' hα le_rfl
    _ = ENNReal.ofReal K * ∫⁻ ζ in ball z t, ENNReal.ofReal (Real.log (2 * t / dist z ζ)) ∂μ := by
        rw [lintegral_smul_measure, lintegral_indicator measurableSet_ball, smul_eq_mul]
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal C₅ * μ (ball z t)) := by gcongr; exact h5 μ hμ z t ht
    _ = ENNReal.ofReal (max K 0 * C₅) * μ (ball z t) := by
        rw [← mul_assoc, ENNReal.ofReal_mul (le_max_right _ _)]
        congr 2
        rcases le_or_gt 0 K with hK | hK
        · rw [max_eq_left hK]
        · rw [max_eq_right hK.le, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hK.le]

/-- The logarithmic energy of a measure dominated by a doubling measure. -/
theorem logEnergy_le_of_le_smul {Cd : ℝ≥0} {C₅ : ℝ}
    (h5 : ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (K : ℝ) (α : Measure ℂ),
      α ≤ ENNReal.ofReal K • μ → ∀ (z : ℂ) (t : ℝ), 0 < t →
        ∫⁻ ζ, (ball z t).indicator (fun ζ ↦ ENNReal.ofReal (Real.log (2 * t / dist z ζ))) ζ ∂α ≤
          ENNReal.ofReal (max K 0 * C₅) * μ (ball z t))
    {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd) {K : ℝ} {α : Measure ℂ}
    (hα : α ≤ ENNReal.ofReal K • μ) (z : ℂ) :
    ∫⁻ ζ, ENNReal.ofReal (Real.log (massRadius μ z / ‖z - ζ‖)) ∂α ≤
      ENNReal.ofReal (max K 0 * C₅) := by
  have hρ := hμ.massRadius_pos z
  calc ∫⁻ ζ, ENNReal.ofReal (Real.log (massRadius μ z / ‖z - ζ‖)) ∂α
      ≤ ∫⁻ ζ, (ball z (massRadius μ z)).indicator
          (fun ζ ↦ ENNReal.ofReal (Real.log (2 * massRadius μ z / dist z ζ))) ζ ∂α := by
        refine lintegral_mono fun ζ ↦ ?_
        rcases (norm_nonneg (z - ζ)).eq_or_lt with h0 | h0
        · rw [← h0, div_zero, Real.log_zero, ENNReal.ofReal_zero]; exact zero_le
        by_cases hζ : ζ ∈ ball z (massRadius μ z)
        · rw [indicator_of_mem hζ, dist_eq_norm]
          refine ENNReal.ofReal_le_ofReal (Real.log_le_log (div_pos hρ h0) ?_)
          exact div_le_div_of_nonneg_right (by linarith) h0.le
        · rw [indicator_of_notMem hζ]
          rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at hζ
          rw [ENNReal.ofReal_of_nonpos]
          exact Real.log_nonpos (div_nonneg hρ.le h0.le) ((div_le_one h0).2 hζ)
    _ ≤ ENNReal.ofReal (max K 0 * C₅) * μ (ball z (massRadius μ z)) := h5 μ hμ K α hα z _ hρ
    _ = ENNReal.ofReal (max K 0 * C₅) := by rw [hμ.measure_ball_massRadius, mul_one]

/-- Truncation error of the logarithmic potential of a measure dominated by a doubling measure:
`log|z - ζ|` is `α`-integrable and
`|∫ log|z - ζ| dα - ∫ log max(|z - ζ|, t) dα| ≤ K C₅ μ(D(z, t))`. -/
theorem abs_logPot_sub_trunc_le {Cd : ℝ≥0} {C₅ : ℝ}
    (h5 : ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (K : ℝ) (α : Measure ℂ),
      α ≤ ENNReal.ofReal K • μ → ∀ (z : ℂ) (t : ℝ), 0 < t →
        ∫⁻ ζ, (ball z t).indicator (fun ζ ↦ ENNReal.ofReal (Real.log (2 * t / dist z ζ))) ζ ∂α ≤
          ENNReal.ofReal (max K 0 * C₅) * μ (ball z t))
    {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd) {K : ℝ} {α : Measure ℂ} [IsFiniteMeasure α]
    (hα : α ≤ ENNReal.ofReal K • μ) {c : ℂ} {r : ℝ} (hsupp : α (closedBall c r)ᶜ = 0)
    (z : ℂ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun ζ ↦ Real.log ‖z - ζ‖) α ∧
      |∫ ζ, Real.log ‖z - ζ‖ ∂α - ∫ ζ, Real.log (max ‖z - ζ‖ t) ∂α| ≤
        (ENNReal.ofReal (max K 0 * C₅) * μ (ball z t)).toReal := by
  have hz : α {z} = 0 := by
    refine le_antisymm ((hα {z}).trans ?_) (zero_le)
    rw [smul_apply, hμ.measure_singleton, smul_zero]
  set g : ℂ → ℝ := fun ζ ↦ Real.log (max ‖z - ζ‖ t) with hg
  have hgc : Continuous g :=
    (by fun_prop : Continuous fun ζ ↦ max ‖z - ζ‖ t).log fun ζ ↦
      (ht.trans_le (le_max_right _ _)).ne'
  have hgi : Integrable g α := integrable_of_continuous_of_closedBall hsupp hgc
  set d : ℂ → ℝ := fun ζ ↦ Real.log ‖z - ζ‖ - g ζ with hd
  have hdm : Measurable d := by
    simp only [hd, hg]; fun_prop
  have hpt : ∀ᵐ ζ ∂α, ENNReal.ofReal |d ζ| ≤
      (ball z t).indicator (fun ζ ↦ ENNReal.ofReal (Real.log (2 * t / dist z ζ))) ζ := by
    have : ∀ᵐ ζ ∂α, ζ ≠ z := by rw [ae_iff]; simpa using hz
    filter_upwards [this] with ζ hζ
    have h0 : 0 < ‖z - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 hζ.symm)
    by_cases hb : ζ ∈ ball z t
    · rw [indicator_of_mem hb]
      have hlt : ‖z - ζ‖ < t := by rw [mem_ball, dist_eq_norm, norm_sub_rev] at hb; exact hb
      have hdζ : d ζ = Real.log ‖z - ζ‖ - Real.log t := by
        simp only [hd, hg, max_eq_right hlt.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hdζ, abs_of_nonpos (by linarith [Real.log_le_log h0 hlt.le]), dist_eq_norm,
        Real.log_div (by positivity) h0.ne', Real.log_mul two_ne_zero ht.ne']
      linarith [Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)]
    · rw [indicator_of_notMem hb]
      rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at hb
      have : d ζ = 0 := by simp only [hd, hg, max_eq_left hb, sub_self]
      rw [this, abs_zero, ENNReal.ofReal_zero]
  have hlint := (lintegral_mono_ae hpt).trans (h5 μ hμ K α hα z t ht)
  have hfin : ENNReal.ofReal (max K 0 * C₅) * μ (ball z t) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hμ.measure_ball_lt_top z t)
  have hdi : Integrable d α := by
    refine ⟨hdm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs]
    exact hlint.trans_lt hfin
  have hli : Integrable (fun ζ ↦ Real.log ‖z - ζ‖) α := by
    refine (hdi.add hgi).congr (Eventually.of_forall fun ζ ↦ ?_)
    simp [hd]
  refine ⟨hli, ?_⟩
  rw [← integral_sub hli hgi]
  calc |∫ ζ, d ζ ∂α| ≤ ∫ ζ, |d ζ| ∂α := abs_integral_le_integral_abs
    _ = (∫⁻ ζ, ENNReal.ofReal |d ζ| ∂α).toReal :=
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
          hdi.abs.aestronglyMeasurable
    _ ≤ _ := ENNReal.toReal_mono hfin.ne hlint

/-- Continuity of the truncated logarithmic potential. -/
theorem continuous_logPot_trunc {α : Measure ℂ} [IsFiniteMeasure α] {c : ℂ} {r : ℝ}
    (hsupp : α (closedBall c r)ᶜ = 0) {t : ℝ} (ht : 0 < t) :
    Continuous fun z ↦ ∫ ζ, Real.log (max ‖z - ζ‖ t) ∂α := by
  refine continuous_iff_continuousAt.2 fun z₀ ↦ ?_
  set S := ‖z₀‖ + 1 + ‖c‖ + |r| + t
  have hS0 : t ≤ S := by
    have := abs_nonneg r; have := norm_nonneg z₀; have := norm_nonneg c; linarith
  refine continuousAt_of_dominated (bound := fun _ ↦ |Real.log t| + |Real.log S|) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun z ↦ (by fun_prop : Measurable fun ζ ↦
      Real.log (max ‖z - ζ‖ t)).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds z₀ one_pos] with z hz
    filter_upwards [mem_ae_iff.mpr hsupp] with ζ hζ
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_closedBall, dist_eq_norm] at hζ
    have h1 : t ≤ max ‖z - ζ‖ t := le_max_right _ _
    have h2 : max ‖z - ζ‖ t ≤ S := by
      refine max_le ?_ hS0
      have e1 : ‖z - ζ‖ ≤ ‖z - z₀‖ + ‖z₀‖ + ‖ζ - c‖ + ‖c‖ := by
        calc ‖z - ζ‖ = ‖(z - z₀) + z₀ - (ζ - c) - c‖ := by ring_nf
          _ ≤ ‖(z - z₀) + z₀ - (ζ - c)‖ + ‖c‖ := norm_sub_le _ _
          _ ≤ ‖(z - z₀) + z₀‖ + ‖ζ - c‖ + ‖c‖ := by gcongr; exact norm_sub_le _ _
          _ ≤ ‖z - z₀‖ + ‖z₀‖ + ‖ζ - c‖ + ‖c‖ := by gcongr; exact norm_add_le _ _
      have := le_abs_self r
      linarith
    have l1 := Real.log_le_log ht h1
    have l2 := Real.log_le_log (ht.trans_le h1) h2
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (Real.log t), abs_nonneg (Real.log S)]
    · linarith [le_abs_self (Real.log S), abs_nonneg (Real.log t)]
  · exact Eventually.of_forall fun ζ ↦ ((by fun_prop : Continuous fun z ↦ max ‖z - ζ‖ t).log
      fun z ↦ (ht.trans_le (le_max_right _ _)).ne').continuousAt

/-- **Continuity of the logarithmic potential** of a finite measure with bounded support that is
dominated by a doubling measure (truncation + Lemma 5(a)). -/
theorem continuous_logPot_of_le_smul {Cd : ℝ≥0} {C₅ : ℝ}
    (h5 : ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (K : ℝ) (α : Measure ℂ),
      α ≤ ENNReal.ofReal K • μ → ∀ (z : ℂ) (t : ℝ), 0 < t →
        ∫⁻ ζ, (ball z t).indicator (fun ζ ↦ ENNReal.ofReal (Real.log (2 * t / dist z ζ))) ζ ∂α ≤
          ENNReal.ofReal (max K 0 * C₅) * μ (ball z t))
    {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd) {K : ℝ} {α : Measure ℂ} [IsFiniteMeasure α]
    (hα : α ≤ ENNReal.ofReal K • μ) {c : ℂ} {r : ℝ} (hsupp : α (closedBall c r)ᶜ = 0) :
    Continuous fun z ↦ ∫ ζ, Real.log ‖z - ζ‖ ∂α := by
  set K' := max K 0 * C₅
  rw [Metric.continuous_iff]
  intro z₀ ε hε
  set η := ε / 3 with hη
  have hη0 : 0 < η := by positivity
  -- the error term tends to `0` with the radius
  have hlim : Tendsto (fun s : ℝ ↦ (ENNReal.ofReal K' * μ (ball z₀ s)).toReal) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ μ (ball z₀ s)) (𝓝 0) (𝓝 0) := by
      have := (hμ.continuous_measure_ball z₀).tendsto 0
      rwa [ball_zero, measure_empty] at this
    have h2 : Tendsto (fun s : ℝ ↦ ENNReal.ofReal K' * μ (ball z₀ s)) (𝓝 0) (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal K')
      rwa [mul_zero] at this
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  obtain ⟨s₀, hs₀, hs₀'⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually (gt_mem_nhds hη0))
  set t := s₀ / 4 with ht
  have ht0 : 0 < t := by positivity
  have h2t : (ENNReal.ofReal K' * μ (ball z₀ (2 * t))).toReal < η :=
    hs₀' (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  have hbound : ∀ z, dist z z₀ < t →
      (ENNReal.ofReal K' * μ (ball z t)).toReal < η := by
    intro z hz
    refine lt_of_le_of_lt (ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (hμ.measure_ball_lt_top z₀ _)).ne ?_) h2t
    gcongr
    intro w hw
    rw [mem_ball] at hw ⊢
    calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle _ _ _
      _ < 2 * t := by linarith
  have hcont := (continuous_logPot_trunc hsupp ht0).continuousAt (x := z₀)
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.1 hcont η hη0
  refine ⟨min t δ₁, lt_min ht0 hδ₁, fun z hz ↦ ?_⟩
  have hzt : dist z z₀ < t := hz.trans_le (min_le_left _ _)
  have hzδ : dist z z₀ < δ₁ := hz.trans_le (min_le_right _ _)
  have e1 := (abs_logPot_sub_trunc_le h5 hμ hα hsupp z ht0).2
  have e0 := (abs_logPot_sub_trunc_le h5 hμ hα hsupp z₀ ht0).2
  have e2 := hδ₁' hzδ
  have b1 := hbound z hzt
  have b0 := hbound z₀ (by rw [dist_self]; exact ht0)
  rw [Real.dist_eq] at e2 ⊢
  calc |∫ ζ, Real.log ‖z - ζ‖ ∂α - ∫ ζ, Real.log ‖z₀ - ζ‖ ∂α|
      ≤ |∫ ζ, Real.log ‖z - ζ‖ ∂α - ∫ ζ, Real.log (max ‖z - ζ‖ t) ∂α| +
        |∫ ζ, Real.log (max ‖z - ζ‖ t) ∂α - ∫ ζ, Real.log (max ‖z₀ - ζ‖ t) ∂α| +
        |∫ ζ, Real.log ‖z₀ - ζ‖ ∂α - ∫ ζ, Real.log (max ‖z₀ - ζ‖ t) ∂α| := by
        have := abs_sub_le (∫ ζ, Real.log ‖z - ζ‖ ∂α) (∫ ζ, Real.log (max ‖z - ζ‖ t) ∂α)
          (∫ ζ, Real.log ‖z₀ - ζ‖ ∂α)
        have := abs_sub_le (∫ ζ, Real.log (max ‖z - ζ‖ t) ∂α)
          (∫ ζ, Real.log (max ‖z₀ - ζ‖ t) ∂α) (∫ ζ, Real.log ‖z₀ - ζ‖ ∂α)
        rw [abs_sub_comm (∫ ζ, Real.log (max ‖z₀ - ζ‖ t) ∂α)] at this
        linarith
    _ < η + η + η := by gcongr <;> linarith
    _ = ε := by rw [hη]; ring

end MMO.Cells
