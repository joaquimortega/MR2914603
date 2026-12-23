/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Partition
public import MarcoMassanedaOrtega.CellPotentials.Geometry
public import MarcoMassanedaOrtega.CellPotentials.Kernel
public import MarcoMassanedaOrtega.CellPotentials.Tame
public import AnalysisToolkit.Complex.LogModulus
public import AnalysisToolkit.Complex.LogPotential
public import AnalysisToolkit.Complex.Wirtinger.Laplacian
public import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# Cell potentials and the multiplier of balanced cells

Adapted from MR2006561 (`MarcoMassanedaOrtega/CellPotentials.lean`), see `VENDORED_D.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal
open MMO.Cells

@[expose] public noncomputable section

namespace MMO

/-- `z ↦ log ‖z - w‖` is locally integrable. -/
private theorem locallyIntegrable_log_norm_sub (w : ℂ) :
    LocallyIntegrable (fun z : ℂ ↦ Real.log ‖z - w‖) := by
  simpa only [norm_sub_rev w] using
    TauCeti.locallyIntegrable_log_norm_sub (μ := (volume : Measure ℂ)) w

/-- The Laplacian vanishes off the support. -/
private theorem laplacian_eq_zero_of_notMem_tsupport {f : ℂ → ℝ} {z : ℂ} (hz : z ∉ tsupport f) :
    Laplacian.laplacian f z = 0 := by
  have h : ddbar f z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (tsupport_ddbar_subset _ h)
  rw [laplacian_eq_four_mul_ddbar, h, mul_zero]


/-! ## Tame measures -/

/-- A measure `α` is *log-tame* at the scale `ρ_μ` with energy `E`: its logarithmic energy at the
scale `ρ_μ(z)` is at most `E` at every point, and its logarithmic potential is continuous.
(The first condition excludes atoms when `μ` is doubling.) -/
structure IsLogTame (μ : Measure ℂ) (E : ℝ) (α : Measure ℂ) : Prop where
  logEnergy_le : ∀ z : ℂ,
    ∫⁻ ζ, ENNReal.ofReal (Real.log (massRadius μ z / ‖z - ζ‖)) ∂α ≤ ENNReal.ofReal E
  continuous_logPot : Continuous fun z ↦ ∫ ζ, Real.log ‖z - ζ‖ ∂α

theorem isLogTame_zero (μ : Measure ℂ) (E : ℝ) : IsLogTame μ E 0 where
  logEnergy_le z := by simp
  continuous_logPot := by simpa using continuous_const

/-- Measures dominated by a doubling measure with bounded support are log-tame (by Lemma 5(a)). -/
theorem isLogTame_of_le_smul (Cd : ℝ≥0) (K : ℝ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ α : Measure ℂ,
      α ≤ ENNReal.ofReal K • μ → (∃ (c : ℂ) (r : ℝ), α (closedBall c r)ᶜ = 0) →
        IsLogTame μ E α := by
  obtain ⟨C₅, hC₅, h5⟩ := exists_lintegral_log_le_of_le_smul Cd
  refine ⟨max K 0 * C₅, by positivity, fun μ hμ α hα ⟨c, r, hsupp⟩ ↦ ?_⟩
  have hfin : IsFiniteMeasure α := by
    refine ⟨?_⟩
    rw [← measure_add_measure_compl (s := closedBall c r) measurableSet_closedBall, hsupp,
      add_zero]
    refine (hα _).trans_lt ?_
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hμ.measure_closedBall_lt_top c r)
  exact ⟨logEnergy_le_of_le_smul h5 hμ hα, continuous_logPot_of_le_smul h5 hμ hα hsupp⟩

/-! ## Balanced cells -/

/-- **Balanced cells** at the scale `ρ = ρ_μ`: centres `c k`, pairwise `δ`-separated; finite
log-tame measures `α k`, `β k` of mass `≤ M` and at most `M` atoms `Λ k`, all carried by
`D̄(c k, A ρ(c k))`; atoms of different cells distinct; and the signed measures
`α_k - β_k - Σ_{w ∈ Λ_k} δ_w` have vanishing complex moments of order `< m`. -/
structure IsBalancedCells (μ : Measure ℂ) (δ A M E : ℝ) (m : ℕ) (c : ℕ → ℂ)
    (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ) : Prop where
  separated : ∀ k l, k ≠ l →
    δ * max (massRadius μ (c k)) (massRadius μ (c l)) ≤ dist (c k) (c l)
  measure_α_le : ∀ k, α k univ ≤ ENNReal.ofReal M
  measure_β_le : ∀ k, β k univ ≤ ENNReal.ofReal M
  card_le : ∀ k, ((Λ k).card : ℝ) ≤ M
  support_α : ∀ k, α k (closedBall (c k) (A * massRadius μ (c k)))ᶜ = 0
  support_β : ∀ k, β k (closedBall (c k) (A * massRadius μ (c k)))ᶜ = 0
  atoms_mem : ∀ k, ∀ w ∈ Λ k, dist w (c k) ≤ A * massRadius μ (c k)
  disjoint_atoms : Pairwise (Function.onFun Disjoint Λ)
  tame_α : ∀ k, IsLogTame μ E (α k)
  tame_β : ∀ k, IsLogTame μ E (β k)
  moments : ∀ k, ∀ j < m, ∫ ζ, ζ ^ j ∂(α k) = ∫ ζ, ζ ^ j ∂(β k) + ∑ w ∈ Λ k, w ^ j

/-- The logarithmic potential of the cell `k`:
`∫ log|z - ζ| dα_k - ∫ log|z - ζ| dβ_k - Σ_{w ∈ Λ_k} log|z - w|`. -/
def cellPot (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ) (k : ℕ) (z : ℂ) : ℝ :=
  ∫ ζ, Real.log ‖z - ζ‖ ∂(α k) - ∫ ζ, Real.log ‖z - ζ‖ ∂(β k) - ∑ w ∈ Λ k, Real.log ‖z - w‖

/-- The potential `U(z) = Σ_k ∫ log|z - ζ| dσ_k(ζ)`. -/
def cellSum (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ) (z : ℂ) : ℝ :=
  ∑' k, cellPot α β Λ k z

/-- The set of all atoms `⋃_k Λ_k`. -/
def atomSet (Λ : ℕ → Finset ℂ) : Set ℂ :=
  ⋃ k, (Λ k : Set ℂ)

/-- Degenerate case `r < 0` of `abs_cellPot_le_of_far`. -/
private theorem abs_cellPot_le_of_far_neg {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ}
    {k m : ℕ} {c z : ℂ} {r : ℝ} (hα : α k (closedBall c r)ᶜ = 0)
    (hβ : β k (closedBall c r)ᶜ = 0) (hΛ : ∀ w ∈ Λ k, dist w c ≤ r) (hr : r < 0) :
    |cellPot α β Λ k z| ≤
      2 * ((α k univ).toReal + (β k univ).toReal + (Λ k).card) * (r / dist z c) ^ m := by
  have hb : (closedBall c r)ᶜ = univ := by rw [closedBall_eq_empty.2 hr, compl_empty]
  rw [hb] at hα hβ
  have hα0 : α k = 0 := Measure.measure_univ_eq_zero.1 hα
  have hβ0 : β k = 0 := Measure.measure_univ_eq_zero.1 hβ
  have hΛ0 : Λ k = ∅ := Finset.eq_empty_of_forall_notMem fun w hw ↦ by
    have := hΛ w hw; linarith [dist_nonneg (x := w) (y := c)]
  simp [cellPot, hα0, hβ0, hΛ0]

/-- Degenerate case `z = c` of `abs_cellPot_le_of_far`. -/
private theorem abs_cellPot_le_of_far_self {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ}
    {k m : ℕ} {c z : ℂ} {r : ℝ} (hα : α k (closedBall c r)ᶜ = 0)
    (hβ : β k (closedBall c r)ᶜ = 0) (hΛ : ∀ w ∈ Λ k, dist w c ≤ r)
    (hz : 2 * r ≤ dist z c) (hr : 0 ≤ r) (hzc : z = c) :
    |cellPot α β Λ k z| ≤
      2 * ((α k univ).toReal + (β k univ).toReal + (Λ k).card) * (r / dist z c) ^ m := by
  subst hzc
  rw [dist_self] at hz
  have hr0 : r = 0 := by linarith
  subst hr0
  have hzero : ∀ (γ : Measure ℂ), γ (closedBall z 0)ᶜ = 0 → ∫ ζ, Real.log ‖z - ζ‖ ∂γ = 0 := by
    intro γ hγ
    refine integral_eq_zero_of_ae ?_
    filter_upwards [mem_ae_iff.mpr hγ] with ζ hζ
    rw [mem_closedBall, dist_le_zero] at hζ
    simp [hζ]
  have hs : ∑ w ∈ Λ k, Real.log ‖z - w‖ = 0 := Finset.sum_eq_zero fun w hw ↦ by
    have := hΛ w hw
    rw [dist_le_zero] at this
    simp [this]
  rw [cellPot, hzero _ hα, hzero _ hβ, hs]
  simp only [sub_zero, abs_zero]
  positivity

/-- **Per-cell far-field bound** (Taylor expansion of `log|z - ζ|` at `c` plus moment
cancellation): if the cell is carried by `D̄(c, r)` and `2r ≤ |z - c|`, then
`|∫ log|z - ζ| dσ_k| ≤ 2 ‖σ_k‖ (r/|z - c|)^m`. -/
theorem abs_cellPot_le_of_far {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ} {k m : ℕ} {c z : ℂ}
    {r : ℝ} (hαf : IsFiniteMeasure (α k)) (hβf : IsFiniteMeasure (β k))
    (hα : α k (closedBall c r)ᶜ = 0) (hβ : β k (closedBall c r)ᶜ = 0)
    (hΛ : ∀ w ∈ Λ k, dist w c ≤ r)
    (hmom : ∀ j < m, ∫ ζ, ζ ^ j ∂(α k) = ∫ ζ, ζ ^ j ∂(β k) + ∑ w ∈ Λ k, w ^ j) (hm : 1 ≤ m)
    (hz : 2 * r ≤ dist z c) :
    |cellPot α β Λ k z| ≤
      2 * ((α k univ).toReal + (β k univ).toReal + (Λ k).card) * (r / dist z c) ^ m := by
  rcases lt_or_ge r 0 with hr | hr
  · exact abs_cellPot_le_of_far_neg hα hβ hΛ hr
  by_cases hzc : z = c
  · exact abs_cellPot_le_of_far_self hα hβ hΛ hz hr hzc
  have hd : 0 < dist z c := dist_pos.2 hzc
  obtain ⟨p, hp, hT⟩ := exists_poly_taylorPlane hm z c
  set T := taylorPlane m z c
  set ε := 2 * (r / dist z c) ^ m with hε
  have hbd : ∀ ζ ∈ closedBall c r, |Real.log ‖z - ζ‖ - T ζ| ≤ ε := by
    intro ζ hζ
    rw [mem_closedBall, dist_eq_norm] at hζ
    have h2 : 2 * ‖ζ - c‖ ≤ ‖z - c‖ := by rw [← dist_eq_norm z c]; linarith
    calc _ ≤ 2 * (‖ζ - c‖ / ‖z - c‖) ^ m := abs_log_norm_sub_sub_taylorPlane_le hm hzc h2
      _ ≤ ε := by rw [hε, dist_eq_norm]; gcongr
  have hznot : z ∉ closedBall c r := by
    rw [mem_closedBall, not_le]
    rcases hr.eq_or_lt with h | h
    · rw [← h]; exact hd
    · linarith
  have hlogc : ContinuousOn (fun ζ ↦ Real.log ‖z - ζ‖) (closedBall c r) := by
    refine ContinuousOn.log (by fun_prop) fun ζ hζ ↦ ?_
    exact norm_ne_zero_iff.2 (sub_ne_zero.2 fun h ↦ hznot (h ▸ hζ))
  have hlogint : ∀ (γ : Measure ℂ) [IsFiniteMeasure γ], γ (closedBall c r)ᶜ = 0 →
      Integrable (fun ζ ↦ Real.log ‖z - ζ‖) γ := by
    intro γ _ hγ
    obtain ⟨C, hC⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hlogc
    refine Integrable.of_bound
      (by fun_prop : Measurable fun ζ ↦ Real.log ‖z - ζ‖).aestronglyMeasurable
      C ?_
    filter_upwards [mem_ae_iff.mpr hγ] with ζ hζ
    exact hC ζ hζ
  have hTint : ∀ (γ : Measure ℂ) [IsFiniteMeasure γ], γ (closedBall c r)ᶜ = 0 →
      Integrable T γ := by
    intro γ _ hγ
    have := (integrable_poly_eval hγ p).re
    refine this.congr (Eventually.of_forall fun ζ ↦ ?_)
    simp [hT ζ]
  have hmomT : ∫ ζ, T ζ ∂(α k) = ∫ ζ, T ζ ∂(β k) + ∑ w ∈ Λ k, T w := by
    have h := congrArg Complex.re (integral_poly_eq_of_moments hα hβ hmom hp)
    have eα := integral_re (𝕜 := ℂ) (integrable_poly_eval hα p)
    have eβ := integral_re (𝕜 := ℂ) (integrable_poly_eval hβ p)
    simp only [RCLike.re_to_complex] at eα eβ
    simp_rw [hT]
    rw [eα, eβ, h, Complex.add_re, Complex.re_sum]
  have hcell : cellPot α β Λ k z =
      ∫ ζ, (Real.log ‖z - ζ‖ - T ζ) ∂(α k) - ∫ ζ, (Real.log ‖z - ζ‖ - T ζ) ∂(β k) -
        ∑ w ∈ Λ k, (Real.log ‖z - w‖ - T w) := by
    rw [cellPot, integral_sub (hlogint _ hα) (hTint _ hα),
      integral_sub (hlogint _ hβ) (hTint _ hβ), Finset.sum_sub_distrib, hmomT]
    ring
  have hI : ∀ (γ : Measure ℂ) [IsFiniteMeasure γ], γ (closedBall c r)ᶜ = 0 →
      |∫ ζ, (Real.log ‖z - ζ‖ - T ζ) ∂γ| ≤ ε * (γ univ).toReal := by
    intro γ _ hγ
    have := norm_integral_le_of_norm_le_const (μ := γ) (f := fun ζ ↦ Real.log ‖z - ζ‖ - T ζ)
      (C := ε) (by
        filter_upwards [mem_ae_iff.mpr hγ] with ζ hζ
        exact hbd ζ hζ)
    simpa [Real.norm_eq_abs, Measure.real] using this
  have hS : |∑ w ∈ Λ k, (Real.log ‖z - w‖ - T w)| ≤ ε * (Λ k).card := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ w ∈ Λ k, |Real.log ‖z - w‖ - T w| ≤ ∑ _w ∈ Λ k, ε :=
          Finset.sum_le_sum fun w hw ↦ hbd w (by rw [mem_closedBall]; exact hΛ w hw)
      _ = ε * (Λ k).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcell]
  have h1 := hI (α k) hα
  have h2 := hI (β k) hβ
  calc _ ≤ |∫ ζ, (Real.log ‖z - ζ‖ - T ζ) ∂(α k)| + |∫ ζ, (Real.log ‖z - ζ‖ - T ζ) ∂(β k)| +
        |∑ w ∈ Λ k, (Real.log ‖z - w‖ - T w)| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ ε * (α k univ).toReal + ε * (β k univ).toReal + ε * (Λ k).card := by gcongr
    _ = _ := by rw [hε]; ring

/-! ## Basic API of balanced cells -/

namespace IsBalancedCells

variable {μ : Measure ℂ} {δ A M E : ℝ} {m : ℕ} {c : ℕ → ℂ} {α β : ℕ → Measure ℂ}
  {Λ : ℕ → Finset ℂ}

private theorem M_nonneg (hC : IsBalancedCells μ δ A M E m c α β Λ) : 0 ≤ M :=
  (Nat.cast_nonneg _).trans (hC.card_le 0)

private theorem isFiniteMeasure_α (hC : IsBalancedCells μ δ A M E m c α β Λ) (k : ℕ) :
    IsFiniteMeasure (α k) :=
  ⟨(hC.measure_α_le k).trans_lt ENNReal.ofReal_lt_top⟩

private theorem isFiniteMeasure_β (hC : IsBalancedCells μ δ A M E m c α β Λ) (k : ℕ) :
    IsFiniteMeasure (β k) :=
  ⟨(hC.measure_β_le k).trans_lt ENNReal.ofReal_lt_top⟩

private theorem closedBall_subset (μ : Measure ℂ) (A : ℝ) (c : ℕ → ℂ) (k : ℕ) :
    closedBall (c k) (A * massRadius μ (c k)) ⊆
      closedBall (c k) (max A 0 * massRadius μ (c k)) :=
  closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (massRadius_nonneg _ _))

private theorem support_α' (hC : IsBalancedCells μ δ A M E m c α β Λ) (k : ℕ) :
    α k (closedBall (c k) (max A 0 * massRadius μ (c k)))ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.2 (closedBall_subset μ A c k)) (hC.support_α k)

private theorem support_β' (hC : IsBalancedCells μ δ A M E m c α β Λ) (k : ℕ) :
    β k (closedBall (c k) (max A 0 * massRadius μ (c k)))ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.2 (closedBall_subset μ A c k)) (hC.support_β k)

private theorem atoms_mem' (hC : IsBalancedCells μ δ A M E m c α β Λ) (k : ℕ) (w : ℂ)
    (hw : w ∈ Λ k) :
    dist w (c k) ≤ max A 0 * massRadius μ (c k) :=
  (hC.atoms_mem k w hw).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (massRadius_nonneg _ _))

private theorem toReal_α_le (hC : IsBalancedCells μ δ A M E m c α β Λ) (k : ℕ) :
    (α k univ).toReal ≤ M :=
  ENNReal.toReal_le_of_le_ofReal hC.M_nonneg (hC.measure_α_le k)

private theorem toReal_β_le (hC : IsBalancedCells μ δ A M E m c α β Λ) (k : ℕ) :
    (β k univ).toReal ≤ M :=
  ENNReal.toReal_le_of_le_ofReal hC.M_nonneg (hC.measure_β_le k)

/-- Mass balance (the moment of order `0`). -/
private theorem mass_balance (hC : IsBalancedCells μ δ A M E m c α β Λ) (hm : 1 ≤ m) (k : ℕ) :
    (α k univ).toReal = (β k univ).toReal + (Λ k).card := by
  have h0 := hC.moments k 0 hm
  simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, integral_const,
    Complex.real_smul] at h0
  have h1 : ((α k).real univ : ℂ) = ((β k).real univ + (Λ k).card : ℝ) := by
    rw [h0]; push_cast; ring
  exact_mod_cast h1

/-- The cell bound far from the cell. -/
private theorem abs_cellPot_le (hC : IsBalancedCells μ δ A M E m c α β Λ) (hm : 1 ≤ m)
    {k : ℕ} {z : ℂ}
    (h : 2 * max A 0 * massRadius μ (c k) ≤ dist z (c k)) :
    |cellPot α β Λ k z| ≤ 6 * M * (max A 0 * massRadius μ (c k) / dist z (c k)) ^ m := by
  have := hC.isFiniteMeasure_α k
  have := hC.isFiniteMeasure_β k
  refine (abs_cellPot_le_of_far (hC.isFiniteMeasure_α k) (hC.isFiniteMeasure_β k)
    (hC.support_α' k) (hC.support_β' k) (hC.atoms_mem' k) (hC.moments k) hm
    (by rw [← mul_assoc]; exact h)).trans ?_
  have h1 := hC.toReal_α_le k
  have h2 := hC.toReal_β_le k
  have h3 := hC.card_le k
  have h4 : 0 ≤ (max A 0 * massRadius μ (c k) / dist z (c k)) ^ m := by
    have := massRadius_nonneg μ (c k)
    have := le_max_right A 0
    positivity
  calc 2 * ((α k univ).toReal + (β k univ).toReal + (Λ k).card) *
        (max A 0 * massRadius μ (c k) / dist z (c k)) ^ m
      ≤ 2 * (M + M + M) * (max A 0 * massRadius μ (c k) / dist z (c k)) ^ m := by gcongr
    _ = _ := by ring

end IsBalancedCells

/-- `ρ/d ≤ 2 (1 + d/ρ)⁻¹` for `0 < ρ ≤ d`. -/
private theorem div_le_two_mul_inv_one_add {ρ d : ℝ} (hρ : 0 < ρ) (hd : ρ ≤ d) :
    ρ / d ≤ 2 * (1 + d / ρ)⁻¹ := by
  have hd0 : 0 < d := hρ.trans_le hd
  have h1 : ρ / d ≤ 1 := (div_le_one hd0).2 hd
  have h2 : ρ / d * (1 + d / ρ) = ρ / d + 1 := by field_simp
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), h2]
  linarith

/-- The far-field cell bound in the summable form. -/
private theorem IsBalancedCells.abs_cellPot_le_series {μ : Measure ℂ} {δ A M E : ℝ} {m : ℕ}
    {c : ℕ → ℂ} {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) (hC : IsBalancedCells μ δ A M E m c α β Λ) (hm : 1 ≤ m)
    {k : ℕ} {z : ℂ} (h : max (2 * max A 0) 1 * massRadius μ (c k) ≤ dist z (c k)) :
    |cellPot α β Λ k z| ≤
      6 * M * max A 0 ^ m * 2 ^ m * ((1 + qdist μ (c k) z) ^ m)⁻¹ := by
  have hρ := hμ.massRadius_pos (c k)
  have h1 : 2 * max A 0 * massRadius μ (c k) ≤ dist z (c k) :=
    le_trans (by gcongr; exact le_max_left _ _) h
  have h2 : massRadius μ (c k) ≤ dist z (c k) :=
    le_trans (by nlinarith [le_max_right (2 * max A 0) 1]) h
  refine (hC.abs_cellPot_le hm h1).trans ?_
  have hq : massRadius μ (c k) / dist z (c k) ≤ 2 * (1 + qdist μ (c k) z)⁻¹ := by
    rw [qdist, dist_comm (c k) z]; exact div_le_two_mul_inv_one_add hρ h2
  have hM := hC.M_nonneg
  calc 6 * M * (max A 0 * massRadius μ (c k) / dist z (c k)) ^ m
      = 6 * M * max A 0 ^ m * (massRadius μ (c k) / dist z (c k)) ^ m := by
        rw [mul_div_assoc, mul_pow]; ring
    _ ≤ 6 * M * max A 0 ^ m * (2 * (1 + qdist μ (c k) z)⁻¹) ^ m := by gcongr
    _ = _ := by rw [mul_pow, inv_pow]; ring

/-! ## Far field -/

/-- **Absolute summability and far field**: for `m` larger than a threshold depending only on
`Cd` and `δ`, `Σ_k |∫ log|z - ζ| dσ_k|` converges for every `z`, and the part over the cells with
`|z - c_k| ≥ L₀ ρ(z)` is bounded by a constant `C = C(Cd, δ, m, A, M)`. -/
theorem balancedCells_farField (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ A M E : ℝ, ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 < C ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ)
        (Λ : ℕ → Finset ℂ), IsBalancedCells μ δ A M E m c α β Λ → ∀ z : ℂ,
        Summable (fun k ↦ |cellPot α β Λ k z|) ∧
          ∑' k, {k | L₀ * massRadius μ z ≤ dist z (c k)}.indicator
            (fun k ↦ |cellPot α β Λ k z|) k ≤ C := by
  obtain ⟨m₀, hm₀1, hser⟩ := exists_series_bound Cd hδ
  refine ⟨m₀, fun m hm A M E ↦ ?_⟩
  obtain ⟨C₆, hC₆, h6⟩ := hser m hm
  have hm1 : 1 ≤ m := hm₀1.trans hm
  obtain ⟨L₀, hL₀1, hL₀⟩ := exists_far_threshold Cd (max (2 * max A 0) 1)
  set K := 6 * max M 0 * max A 0 ^ m * 2 ^ m with hK
  have hK0 : 0 ≤ K := by
    have := le_max_right M 0; have := le_max_right A 0; positivity
  refine ⟨L₀, K * C₆ + 1, by linarith, by positivity, fun μ hμ c α β Λ hC z ↦ ?_⟩
  obtain ⟨hsum, htsum⟩ := h6 μ hμ c hC.separated z
  have hM : max M 0 = M := max_eq_left hC.M_nonneg
  have hkey : ∀ k, L₀ * massRadius μ z ≤ dist z (c k) →
      |cellPot α β Λ k z| ≤ K * ((1 + qdist μ (c k) z) ^ m)⁻¹ := fun k hk ↦ by
    rw [hK, hM]
    exact hC.abs_cellPot_le_series hμ hm1 (hL₀ μ hμ z (c k) hk)
  have hf0 : ∀ k, 0 ≤ ((1 + qdist μ (c k) z) ^ m)⁻¹ := fun k ↦ by
    have : 0 ≤ qdist μ (c k) z := div_nonneg dist_nonneg (massRadius_nonneg _ _)
    positivity
  have hind : ∀ k, {k | L₀ * massRadius μ z ≤ dist z (c k)}.indicator
      (fun k ↦ |cellPot α β Λ k z|) k ≤ K * ((1 + qdist μ (c k) z) ^ m)⁻¹ := fun k ↦ by
    by_cases hk : k ∈ {k | L₀ * massRadius μ z ≤ dist z (c k)}
    · rw [indicator_of_mem hk]; exact hkey k hk
    · rw [indicator_of_notMem hk]; exact mul_nonneg hK0 (hf0 k)
  constructor
  · refine Summable.of_norm_bounded_eventually (hsum.mul_left K) ?_
    have hfin := finite_setOf_dist_le hμ hδ hC.separated z (L₀ * massRadius μ z)
    filter_upwards [hfin.compl_mem_cofinite] with k hk
    rw [Real.norm_eq_abs, abs_abs]
    have hk' : L₀ * massRadius μ z < dist z (c k) := by simpa using hk
    exact hkey k hk'.le
  · calc ∑' k, {k | L₀ * massRadius μ z ≤ dist z (c k)}.indicator
          (fun k ↦ |cellPot α β Λ k z|) k
        ≤ ∑' k, K * ((1 + qdist μ (c k) z) ^ m)⁻¹ :=
          (Summable.of_nonneg_of_le (fun k ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _) k) hind
            (hsum.mul_left K)).tsum_le_tsum hind (hsum.mul_left K)
      _ = K * ∑' k, ((1 + qdist μ (c k) z) ^ m)⁻¹ := tsum_mul_left
      _ ≤ K * C₆ := by gcongr
      _ ≤ K * C₆ + 1 := by linarith

/-- Near cells: the diffuse part plus the atoms, at the scale `ρ(z)`. -/
private theorem IsBalancedCells.abs_cellPot_add_sum_le {Cd : ℝ≥0} {μ : Measure ℂ} {δ A M E : ℝ}
    {m : ℕ}
    {c : ℕ → ℂ} {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ} (hμ : IsDoublingMeasure μ Cd)
    (hC : IsBalancedCells μ δ A M E m c α β Λ) (hm : 1 ≤ m) {k : ℕ} {z : ℂ} {B : ℝ}
    (hz : z ∉ Λ k)
    (hB : ∀ ζ ∈ closedBall (c k) (max A 0 * massRadius μ (c k)), ‖z - ζ‖ ≤ B * massRadius μ z) :
    |cellPot α β Λ k z + ∑ w ∈ Λ k, Real.log (‖z - w‖ / massRadius μ z)| ≤
      2 * (M * max (Real.log B) 0 + max E 0) := by
  have hρ := hμ.massRadius_pos z
  set ρ := massRadius μ z
  have := hC.isFiniteMeasure_α k
  have := hC.isFiniteMeasure_β k
  have hsα : ∀ᵐ ζ ∂(α k), ‖z - ζ‖ ≤ B * ρ := by
    filter_upwards [mem_ae_iff.mpr (hC.support_α' k)] with ζ hζ using hB ζ hζ
  have hsβ : ∀ᵐ ζ ∂(β k), ‖z - ζ‖ ≤ B * ρ := by
    filter_upwards [mem_ae_iff.mpr (hC.support_β' k)] with ζ hζ using hB ζ hζ
  obtain ⟨hiα, hbα⟩ := integrable_log_div_of_logEnergy_le hρ ((hC.tame_α k).logEnergy_le z) hsα
  obtain ⟨hiβ, hbβ⟩ := integrable_log_div_of_logEnergy_le hρ ((hC.tame_β k).logEnergy_le z) hsβ
  have h0α := measure_singleton_eq_zero_of_logEnergy_le hμ (hC.tame_α k).logEnergy_le z
  have h0β := measure_singleton_eq_zero_of_logEnergy_le hμ (hC.tame_β k).logEnergy_le z
  have hatoms : ∑ w ∈ Λ k, Real.log ‖z - w‖ =
      ∑ w ∈ Λ k, Real.log (‖z - w‖ / ρ) + (Λ k).card * Real.log ρ := by
    rw [Finset.sum_congr rfl fun w hw ↦ (by
      have hne : ‖z - w‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 fun h ↦ hz (h ▸ hw))
      rw [Real.log_div hne hρ.ne'] : Real.log (‖z - w‖ / ρ) = Real.log ‖z - w‖ - Real.log ρ),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hbal := hC.mass_balance hm k
  have e : cellPot α β Λ k z + ∑ w ∈ Λ k, Real.log (‖z - w‖ / ρ) =
      ∫ ζ, Real.log (‖z - ζ‖ / ρ) ∂(α k) - ∫ ζ, Real.log (‖z - ζ‖ / ρ) ∂(β k) := by
    rw [cellPot, integral_log_norm_sub_eq hρ h0α hiα, integral_log_norm_sub_eq hρ h0β hiβ,
      hatoms]
    simp only [Measure.real]
    rw [hbal]
    ring
  rw [e]
  have hα' : (α k).real univ ≤ M := hC.toReal_α_le k
  have hβ' : (β k).real univ ≤ M := hC.toReal_β_le k
  calc |∫ ζ, Real.log (‖z - ζ‖ / ρ) ∂(α k) - ∫ ζ, Real.log (‖z - ζ‖ / ρ) ∂(β k)|
      ≤ |∫ ζ, Real.log (‖z - ζ‖ / ρ) ∂(α k)| + |∫ ζ, Real.log (‖z - ζ‖ / ρ) ∂(β k)| :=
        abs_sub _ _
    _ ≤ ∫ ζ, |Real.log (‖z - ζ‖ / ρ)| ∂(α k) + ∫ ζ, |Real.log (‖z - ζ‖ / ρ)| ∂(β k) :=
        add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs
    _ ≤ ((α k).real univ * max (Real.log B) 0 + max E 0) +
        ((β k).real univ * max (Real.log B) 0 + max E 0) := add_le_add hbα hbβ
    _ ≤ (M * max (Real.log B) 0 + max E 0) + (M * max (Real.log B) 0 + max E 0) := by
        gcongr
    _ = 2 * (M * max (Real.log B) 0 + max E 0) := by ring

/-- Tail estimate: if the terms off a finite set `Near` all lie in a set on which the
absolute values have tsum at most `C`, then so does the tail. -/
private theorem nearField_tail_bound {f : ℕ → ℝ} {Near : Finset ℕ} {P : ℕ → Prop} {C : ℝ}
    (hsumabs : Summable fun k ↦ |f k|) (hP : ∀ k, k ∉ Near → P k)
    (htail : ∑' k, {k | P k}.indicator (fun k ↦ |f k|) k ≤ C) :
    |∑' k, (if k ∈ Near then 0 else f k)| ≤ C := by
  classical
  have hb : ∀ k, |if k ∈ Near then 0 else f k| ≤ {k | P k}.indicator (fun k ↦ |f k|) k :=
    fun k ↦ by
      by_cases hk : k ∈ Near
      · simp only [hk, ↓reduceIte, abs_zero]; exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
      · simp only [hk, ↓reduceIte]
        rw [indicator_of_mem (show k ∈ {k | P k} from hP k hk)]
  have hs1 : Summable fun k ↦ |if k ∈ Near then 0 else f k| :=
    hsumabs.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun k ↦ by
      by_cases hk : k ∈ Near <;> simp [hk]
  have hs2 : Summable fun k ↦ {k | P k}.indicator (fun k ↦ |f k|) k :=
    hsumabs.of_nonneg_of_le (fun k ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _) k)
      fun k ↦ indicator_le_self' (fun _ _ ↦ abs_nonneg _) k
  calc |∑' k, (if k ∈ Near then 0 else f k)|
      ≤ ∑' k, |if k ∈ Near then 0 else f k| := by
        have := norm_tsum_le_tsum_norm (f := fun k ↦ if k ∈ Near then 0 else f k)
          (by simpa [Real.norm_eq_abs] using hs1)
        simpa [Real.norm_eq_abs] using this
    _ ≤ _ := hs1.tsum_le_tsum hb hs2
    _ ≤ C := htail

open scoped Classical in
/-- The atoms of the near cells that lie outside `D(z, Lρ(z))` contribute a bounded amount. -/
private theorem nearField_rest_bound {μ : Measure ℂ} {δ A M E : ℝ} {m : ℕ} {c : ℕ → ℂ}
    {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ} (hC : IsBalancedCells μ δ A M E m c α β Λ)
    {z : ℂ} {L B N' : ℝ} (hL : 0 < L) (hρ : 0 < massRadius μ z) (Near : Finset ℕ)
    (hcardNear : (Near.card : ℝ) ≤ N')
    (hnearB : ∀ k, k ∈ Near → ∀ ζ ∈ closedBall (c k) (max A 0 * massRadius μ (c k)),
      ‖z - ζ‖ ≤ B * massRadius μ z) :
    |∑ w ∈ (Near.biUnion Λ).filter (fun w ↦ w ∉ ball z (L * massRadius μ z)),
        Real.log (‖z - w‖ / massRadius μ z)| ≤
      N' * max M 0 * max |Real.log L| |Real.log B| := by
  classical
  set ρ := massRadius μ z
  set M' := max M 0
  set G := max |Real.log L| |Real.log B|
  set S := Near.biUnion Λ with hS
  set g : ℂ → ℝ := fun w ↦ Real.log (‖z - w‖ / ρ) with hg
  have hM : M' = M := max_eq_left hC.M_nonneg
  have hcardS : (S.card : ℝ) ≤ N' * M' := by
    have h1 : S.card ≤ ∑ k ∈ Near, (Λ k).card := Finset.card_biUnion_le
    have h2 : (∑ k ∈ Near, (Λ k).card : ℝ) ≤ Near.card * M' := by
      calc (∑ k ∈ Near, (Λ k).card : ℝ) ≤ ∑ _k ∈ Near, M' :=
            Finset.sum_le_sum fun k _ ↦ hM ▸ hC.card_le k
        _ = Near.card * M' := by rw [Finset.sum_const, nsmul_eq_mul]
    calc (S.card : ℝ) ≤ (∑ k ∈ Near, (Λ k).card : ℕ) := by exact_mod_cast h1
      _ ≤ Near.card * M' := by push_cast; exact h2
      _ ≤ N' * M' := by gcongr
  have hgw : ∀ w ∈ S.filter (fun w ↦ w ∉ ball z (L * ρ)), |g w| ≤ G := by
    intro w hw
    rw [Finset.mem_filter, hS, Finset.mem_biUnion] at hw
    obtain ⟨⟨k, hk, hwk⟩, hwb⟩ := hw
    rw [mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hwb
    have hwB := hnearB k hk w (hC.atoms_mem' k w hwk)
    have hl1 : Real.log L ≤ g w := by
      rw [hg]; exact Real.log_le_log hL ((le_div_iff₀ hρ).2 hwb)
    have hl2 : g w ≤ Real.log B := by
      rw [hg]
      exact Real.log_le_log (hL.trans_le ((le_div_iff₀ hρ).2 hwb)) ((div_le_iff₀ hρ).2 hwB)
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log L), le_max_left |Real.log L| |Real.log B|]
    · linarith [le_abs_self (Real.log B), le_max_right |Real.log L| |Real.log B|]
  calc |∑ w ∈ S.filter (fun w ↦ w ∉ ball z (L * ρ)), g w|
      ≤ ∑ w ∈ S.filter (fun w ↦ w ∉ ball z (L * ρ)), |g w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ S.filter (fun w ↦ w ∉ ball z (L * ρ)), G := Finset.sum_le_sum hgw
    _ = (S.filter (fun w ↦ w ∉ ball z (L * ρ))).card * G := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ S.card * G := by
        gcongr
        exact Finset.filter_subset _ _
    _ ≤ N' * M' * G := by gcongr

/-- The diffuse parts plus atoms of the near cells, summed. -/
private theorem nearField_near_bound {Cd : ℝ≥0} {μ : Measure ℂ} {δ A M E : ℝ} {m : ℕ}
    {c : ℕ → ℂ} {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ} (hμ : IsDoublingMeasure μ Cd)
    (hC : IsBalancedCells μ δ A M E m c α β Λ) (hm1 : 1 ≤ m) {z : ℂ} {B N' : ℝ}
    (hz : z ∉ atomSet Λ) (Near : Finset ℕ) (hcardNear : (Near.card : ℝ) ≤ N')
    (hnearB : ∀ k, k ∈ Near → ∀ ζ ∈ closedBall (c k) (max A 0 * massRadius μ (c k)),
      ‖z - ζ‖ ≤ B * massRadius μ z) :
    |∑ k ∈ Near, (cellPot α β Λ k z + ∑ w ∈ Λ k, Real.log (‖z - w‖ / massRadius μ z))| ≤
      N' * (2 * (M * max (Real.log B) 0 + max E 0)) := by
  set Dk := 2 * (M * max (Real.log B) 0 + max E 0)
  calc |∑ k ∈ Near, (cellPot α β Λ k z + ∑ w ∈ Λ k, Real.log (‖z - w‖ / massRadius μ z))|
      ≤ ∑ k ∈ Near, |cellPot α β Λ k z + ∑ w ∈ Λ k, Real.log (‖z - w‖ / massRadius μ z)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Near, Dk := Finset.sum_le_sum fun k hk ↦ by
        have hzk : z ∉ Λ k := fun h ↦ hz (mem_iUnion.2 ⟨k, h⟩)
        exact hC.abs_cellPot_add_sum_le hμ hm1 hzk (hnearB k hk)
    _ = Near.card * Dk := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N' * Dk := by
        have : 0 ≤ Dk := by
          have := hC.M_nonneg
          positivity
        gcongr

open scoped Classical in
/-- The atoms in a ball are those of the near cells, when the other atoms are far away. -/
private theorem atomSet_inter_ball_eq {Λ : ℕ → Finset ℂ} {Near : Finset ℕ} {z : ℂ} {r : ℝ}
    (hfarw : ∀ k, k ∉ Near → ∀ w ∈ Λ k, r ≤ dist w z) :
    atomSet Λ ∩ ball z r = ↑((Near.biUnion Λ).filter fun w ↦ w ∈ ball z r) := by
  ext w
  simp only [mem_inter_iff, Finset.coe_filter, Set.mem_ofPred_eq,  Finset.mem_biUnion, atomSet,
    mem_iUnion, Finset.mem_coe]
  constructor
  · rintro ⟨⟨k, hk⟩, hw⟩
    refine ⟨⟨k, ?_, hk⟩, hw⟩
    by_contra hkN
    have := hfarw k hkN w hk
    rw [mem_ball] at hw
    linarith
  · rintro ⟨⟨k, -, hk⟩, hw⟩
    exact ⟨⟨k, hk⟩, hw⟩

/-- Points of the carrier disc of a near cell lie in `D̄(z, Bρ(z))`. -/
private theorem nearField_mem_closedBall {μ : Measure ℂ} {z c ζ : ℂ} {A' L' : ℝ}
    (hA' : 0 ≤ A') (hk : dist z c ≤ L' * massRadius μ z)
    (hζ : ζ ∈ closedBall c (A' * massRadius μ c)) :
    ‖z - ζ‖ ≤ (L' + A' * (1 + L')) * massRadius μ z := by
  have h2 : massRadius μ c ≤ massRadius μ z + dist c z := massRadius_le_add_dist μ c z
  rw [dist_comm] at h2
  rw [mem_closedBall] at hζ
  rw [← dist_eq_norm]
  calc dist z ζ ≤ dist z c + dist ζ c := by
        rw [dist_comm ζ]; exact dist_triangle _ _ _
    _ ≤ L' * massRadius μ z + A' * (massRadius μ z + L' * massRadius μ z) := by
        gcongr
        exact hζ.trans (by gcongr; linarith)
    _ = (L' + A' * (1 + L')) * massRadius μ z := by ring

/-- **Near field** (the paper's `I₂`, `S₂`; pp. 879, 881, 908): off the atoms,
`U(z) = -Σ_{w ∈ atoms, |z - w| < Lρ(z)} log(|z - w|/ρ(z)) + O(1)`, with a bound depending only on
`Cd, δ, m, A, M, E, L`.  In particular `|U| ≤ C` when there are no atoms. -/
theorem balancedCells_nearField (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ A M E L : ℝ, 0 < L → ∃ C : ℝ, 0 < C ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ)
        (Λ : ℕ → Finset ℂ), IsBalancedCells μ δ A M E m c α β Λ → ∀ z : ℂ, z ∉ atomSet Λ →
        |cellSum α β Λ z + ∑ᶠ w ∈ atomSet Λ ∩ ball z (L * massRadius μ z),
            Real.log (‖z - w‖ / massRadius μ z)| ≤ C := by
  classical
  obtain ⟨m₀, hfar⟩ := balancedCells_farField Cd δ hδ
  refine ⟨max m₀ 1, fun m hm A M E L hL ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  obtain ⟨L₀, Cfar, hL₀, hCfar, hfarm⟩ := hfar m ((le_max_left _ _).trans hm) A M E
  set A' := max A 0
  obtain ⟨L₁, -, hL₁⟩ := exists_far_threshold Cd (2 * A')
  set L' := max (max L₀ L₁) (max (2 * L) 1)
  have hL'1 : 1 ≤ L' := (le_max_right (2 * L) 1).trans (le_max_right _ _)
  have hL'0 : L₀ ≤ L' := (le_max_left _ _).trans (le_max_left _ _)
  have hL'1' : L₁ ≤ L' := (le_max_right _ _).trans (le_max_left _ _)
  have hL'2 : 2 * L ≤ L' := (le_max_left _ _).trans (le_max_right _ _)
  set B := L' + A' * (1 + L')
  obtain ⟨Cc, sc, hCc, -, hcount⟩ := exists_card_le_of_separated Cd δ hδ
  set N' := Cc * L' ^ sc
  set M' := max M 0
  set Dk := 2 * (M' * max (Real.log B) 0 + max E 0) with hDk
  set G := max |Real.log L| |Real.log B|
  refine ⟨Cfar + N' * Dk + N' * M' * G + 1, by positivity, fun μ hμ c α β Λ hC z hz ↦ ?_⟩
  have hM : M' = M := max_eq_left hC.M_nonneg
  have hρ := hμ.massRadius_pos z
  set ρ := massRadius μ z
  obtain ⟨hsumabs, htail⟩ := hfarm μ hμ c α β Λ hC z
  have hsum : Summable fun k ↦ cellPot α β Λ k z := hsumabs.of_abs
  -- the near cells
  set Near : Finset ℕ := (finite_setOf_dist_le hμ hδ hC.separated z (L' * ρ)).toFinset
    with hNear
  have hmemNear : ∀ k, k ∈ Near ↔ dist z (c k) ≤ L' * ρ := fun k ↦ by
    rw [hNear, Set.Finite.mem_toFinset]; rfl
  have hinj := injective_of_separated hμ.massRadius_pos hδ hC.separated
  have hcardNear : (Near.card : ℝ) ≤ N' := by
    rw [← Finset.card_image_of_injective Near hinj]
    refine hcount μ hμ (range c) (isRhoSeparatedWith_range hC.separated) z L' hL'1 _ ?_
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
    exact ⟨mem_range_self k, by rw [mem_closedBall, dist_comm]; exact (hmemNear k).1 hk⟩
  -- far cells are far from `z`, together with their atoms
  have hfarc : ∀ k, k ∉ Near → 2 * A' * massRadius μ (c k) ≤ dist z (c k) := fun k hk ↦ by
    have : L' * ρ < dist z (c k) := by rw [hmemNear] at hk; push Not at hk; exact hk
    exact hL₁ μ hμ z (c k) (by nlinarith)
  have hfarw : ∀ k, k ∉ Near → ∀ w ∈ Λ k, L * ρ ≤ dist w z := fun k hk w hw ↦ by
    have h1 : L' * ρ < dist z (c k) := by rw [hmemNear] at hk; push Not at hk; exact hk
    have h2 := hfarc k hk
    have h3 := hC.atoms_mem' k w hw
    have h4 := dist_triangle z w (c k)
    rw [dist_comm z w] at h4
    nlinarith
  -- near cells sit in `D̄(z, Bρ)`
  have hnearB : ∀ k, k ∈ Near → ∀ ζ ∈ closedBall (c k) (A' * massRadius μ (c k)),
      ‖z - ζ‖ ≤ B * ρ := fun k hk ζ hζ ↦
    nearField_mem_closedBall (le_max_right A 0) ((hmemNear k).1 hk) hζ
  -- the split
  have hsplit := tsum_eq_sum_add_tsum_ite hsum Near
  set tail := ∑' k, (if k ∈ Near then 0 else cellPot α β Λ k z)
  have htailb : |tail| ≤ Cfar :=
    nearField_tail_bound (P := fun k ↦ L₀ * ρ ≤ dist z (c k)) hsumabs
      (fun k hk ↦ by
        have : L' * ρ < dist z (c k) := by rw [hmemNear] at hk; push Not at hk; exact hk
        nlinarith) htail
  -- the atoms
  set g : ℂ → ℝ := fun w ↦ Real.log (‖z - w‖ / ρ)
  set S := Near.biUnion Λ
  have hdisj : (Near : Set ℕ).PairwiseDisjoint Λ := fun k _ l _ hkl ↦ hC.disjoint_atoms hkl
  have hSsum : ∑ k ∈ Near, ∑ w ∈ Λ k, g w = ∑ w ∈ S, g w := (Finset.sum_biUnion hdisj).symm
  have hAz : atomSet Λ ∩ ball z (L * ρ) = ↑(S.filter fun w ↦ w ∈ ball z (L * ρ)) :=
    atomSet_inter_ball_eq hfarw
  have hfinsum : ∑ᶠ w ∈ atomSet Λ ∩ ball z (L * ρ), g w =
      ∑ w ∈ S.filter (fun w ↦ w ∈ ball z (L * ρ)), g w := by
    rw [hAz, finsum_mem_coe_finset]
  have hSsplit := Finset.sum_filter_add_sum_filter_not S (fun w ↦ w ∈ ball z (L * ρ)) g
  -- bound on the rest
  have hrest : |∑ w ∈ S.filter (fun w ↦ w ∉ ball z (L * ρ)), g w| ≤ N' * M' * G :=
    nearField_rest_bound hC hL hρ Near hcardNear hnearB
  -- the near diffuse parts
  have hnear : |∑ k ∈ Near, (cellPot α β Λ k z + ∑ w ∈ Λ k, g w)| ≤ N' * Dk := by
    rw [hDk, hM]
    exact nearField_near_bound hμ hC hm1 hz Near hcardNear hnearB
  -- assemble
  have e : cellSum α β Λ z + ∑ᶠ w ∈ atomSet Λ ∩ ball z (L * ρ), g w =
      ∑ k ∈ Near, (cellPot α β Λ k z + ∑ w ∈ Λ k, g w) -
        ∑ w ∈ S.filter (fun w ↦ w ∉ ball z (L * ρ)), g w + tail := by
    rw [cellSum, hsplit, hfinsum, Finset.sum_add_distrib, hSsum, ← hSsplit]
    ring
  rw [e]
  calc _ ≤ |∑ k ∈ Near, (cellPot α β Λ k z + ∑ w ∈ Λ k, g w)| +
        |∑ w ∈ S.filter (fun w ↦ w ∉ ball z (L * ρ)), g w| + |tail| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ N' * Dk + N' * M' * G + Cfar := by gcongr
    _ ≤ Cfar + N' * Dk + N' * M' * G + 1 := by linarith

/-- The atoms are locally finite. -/
theorem balancedCells_atomSet_finite {Cd : ℝ≥0} {δ A M E : ℝ} {m : ℕ} {μ : Measure ℂ}
    {c : ℕ → ℂ} {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ} (hμ : IsDoublingMeasure μ Cd)
    (hδ : 0 < δ) (hcells : IsBalancedCells μ δ A M E m c α β Λ) (K : Set ℂ)
    (hK : Bornology.IsBounded K) : (K ∩ atomSet Λ).Finite := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  obtain ⟨Kc, -, hKc⟩ := exists_massRadius_le_of_dist_le Cd (max A 0)
  set R₂ := max R 0 + max A 0 * (Kc * (massRadius μ 0 + max R 0))
  have hfin := finite_setOf_dist_le hμ hδ hcells.separated 0 R₂
  refine (hfin.biUnion fun k _ ↦ (Λ k).finite_toSet).subset ?_
  rintro w ⟨hwK, hw⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hw
  refine mem_iUnion₂.2 ⟨k, ?_, hk⟩
  have hwc := hcells.atoms_mem' k w hk
  have h1 : massRadius μ (c k) ≤ Kc * massRadius μ w :=
    hKc μ hμ (c k) w (by rw [dist_comm]; exact hwc)
  have hw0 : ‖w‖ ≤ max R 0 := by
    have := hR hwK
    rw [mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have h2 : massRadius μ w ≤ massRadius μ 0 + max R 0 := by
    have := massRadius_le_add_dist μ w 0
    rw [dist_zero_right] at this
    linarith
  have hKc0 : 0 ≤ Kc := by
    have := hμ.massRadius_pos (c k); have := hμ.massRadius_pos w
    by_contra h; push Not at h; nlinarith
  change dist 0 (c k) ≤ R₂
  calc dist 0 (c k) ≤ dist 0 w + dist w (c k) := dist_triangle _ _ _
    _ ≤ max R 0 + max A 0 * (Kc * (massRadius μ 0 + max R 0)) := by
        rw [dist_zero_left]
        gcongr
        exact hwc.trans (by gcongr; exact h1.trans (by gcongr))

/-! ## Continuity, local integrability, Laplacian -/

namespace IsBalancedCells

variable {μ : Measure ℂ} {δ A M E : ℝ} {m : ℕ} {c : ℕ → ℂ} {α β : ℕ → Measure ℂ}
  {Λ : ℕ → Finset ℂ}

/-- Each cell potential is continuous off its atoms. -/
private theorem continuousAt_cellPot (hC : IsBalancedCells μ δ A M E m c α β Λ) {k : ℕ} {z : ℂ}
    (hz : z ∉ Λ k) : ContinuousAt (cellPot α β Λ k) z := by
  have h1 := (hC.tame_α k).continuous_logPot.continuousAt (x := z)
  have h2 := (hC.tame_β k).continuous_logPot.continuousAt (x := z)
  have h3 : ContinuousAt (fun z ↦ ∑ w ∈ Λ k, Real.log ‖z - w‖) z := by
    refine tendsto_finsetSum (Λ k) fun w hw ↦ ?_
    have hne : z - w ≠ 0 := sub_ne_zero.2 fun h ↦ hz (h ▸ hw)
    exact ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.log
      (norm_ne_zero_iff.2 hne) :)
  exact (h1.sub h2).sub h3

private theorem continuousOn_cellPot (hC : IsBalancedCells μ δ A M E m c α β Λ) {k : ℕ} {s : Set ℂ}
    (hs : ∀ z ∈ s, z ∉ Λ k) : ContinuousOn (cellPot α β Λ k) s :=
  fun z hz ↦ (hC.continuousAt_cellPot (hs z hz)).continuousWithinAt

/-- Each cell potential is locally integrable. -/
private theorem locallyIntegrable_cellPot (hC : IsBalancedCells μ δ A M E m c α β Λ) (k : ℕ) :
    LocallyIntegrable (cellPot α β Λ k) := by
  have h1 := (hC.tame_α k).continuous_logPot.locallyIntegrable (μ := volume)
  have h2 := (hC.tame_β k).continuous_logPot.locallyIntegrable (μ := volume)
  have h3 : LocallyIntegrable (fun z ↦ ∑ w ∈ Λ k, Real.log ‖z - w‖) := by
    have := locallyIntegrable_finsetSum (Λ k) fun w _ ↦ locallyIntegrable_log_norm_sub w
    convert this using 1
  exact (h1.sub h2).sub h3

end IsBalancedCells

/-- **Local control of the tail**: around every point, all but finitely many cells are
uniformly far, with a summable bound. -/
private theorem exists_local_bound (Cd : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ (A M E : ℝ) (μ : Measure ℂ),
      IsDoublingMeasure μ Cd → ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
      IsBalancedCells μ δ A M E m c α β Λ → ∀ (z₀ : ℂ) (R : ℝ), ∃ (F : Finset ℕ) (b : ℕ → ℝ),
        (∀ k, 0 ≤ b k) ∧ Summable b ∧ ∀ k, k ∉ F → ∀ z ∈ closedBall z₀ R,
          |cellPot α β Λ k z| ≤ b k ∧ max A 0 * massRadius μ (c k) < dist z (c k) := by
  obtain ⟨m₀, hm₀1, hser⟩ := exists_series_bound Cd hδ
  refine ⟨m₀, hm₀1, fun m hm A M E μ hμ c α β Λ hC z₀ R ↦ ?_⟩
  have hm1 : 1 ≤ m := hm₀1.trans hm
  obtain ⟨C₆, -, h6⟩ := hser m hm
  obtain ⟨hsum, -⟩ := h6 μ hμ c hC.separated z₀
  set A' := max A 0
  have hA'0 : 0 ≤ A' := le_max_right _ _
  obtain ⟨L₀, -, hL₀⟩ := exists_far_threshold Cd (2 * max (2 * A') 1)
  set F : Finset ℕ := (finite_setOf_dist_le hμ hδ hC.separated z₀
    (max (L₀ * massRadius μ z₀) (2 * R))).toFinset with hF
  set K := 6 * M * A' ^ m * 2 ^ m * 2 ^ m with hK
  have hK0 : 0 ≤ K := by have := hC.M_nonneg; positivity
  have hf0 : ∀ k, 0 ≤ ((1 + qdist μ (c k) z₀) ^ m)⁻¹ := fun k ↦ by
    have : 0 ≤ qdist μ (c k) z₀ := div_nonneg dist_nonneg (massRadius_nonneg _ _)
    positivity
  refine ⟨F, fun k ↦ K * ((1 + qdist μ (c k) z₀) ^ m)⁻¹, fun k ↦ mul_nonneg hK0 (hf0 k),
    hsum.mul_left K, fun k hk z hz ↦ ?_⟩
  have hk' : max (L₀ * massRadius μ z₀) (2 * R) < dist z₀ (c k) := by
    rw [hF, Set.Finite.mem_toFinset] at hk
    simpa using hk
  have hd1 : L₀ * massRadius μ z₀ < dist z₀ (c k) := (le_max_left _ _).trans_lt hk'
  have hd2 : 2 * R < dist z₀ (c k) := (le_max_right _ _).trans_lt hk'
  have hT := hL₀ μ hμ z₀ (c k) hd1.le
  rw [mem_closedBall] at hz
  have hzc : dist z₀ (c k) / 2 < dist z (c k) := by
    have := dist_triangle z₀ z (c k)
    rw [dist_comm z₀ z] at this
    linarith
  have hρ := hμ.massRadius_pos (c k)
  have hfar : max (2 * A') 1 * massRadius μ (c k) ≤ dist z (c k) := by
    have : max (2 * A') 1 * massRadius μ (c k) ≤ dist z₀ (c k) / 2 := by linarith
    linarith
  refine ⟨?_, ?_⟩
  · refine (hC.abs_cellPot_le_series hμ hm1 hfar).trans ?_
    have hq : (1 + qdist μ (c k) z₀) ≤ 2 * (1 + qdist μ (c k) z) := by
      rw [qdist, qdist, dist_comm (c k) z₀, dist_comm (c k) z]
      have : dist z₀ (c k) / massRadius μ (c k) ≤ 2 * (dist z (c k) / massRadius μ (c k)) := by
        rw [← mul_div_assoc]; gcongr; linarith
      have : 0 ≤ dist z (c k) / massRadius μ (c k) := div_nonneg dist_nonneg hρ.le
      linarith
    have hq0 : 0 < 1 + qdist μ (c k) z₀ := by
      have : 0 ≤ qdist μ (c k) z₀ := div_nonneg dist_nonneg hρ.le
      linarith
    have hinv : ((1 + qdist μ (c k) z) ^ m)⁻¹ ≤ 2 ^ m * ((1 + qdist μ (c k) z₀) ^ m)⁻¹ := by
      calc ((1 + qdist μ (c k) z) ^ m)⁻¹ = 2 ^ m * ((2 * (1 + qdist μ (c k) z)) ^ m)⁻¹ := by
            rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        _ ≤ 2 ^ m * ((1 + qdist μ (c k) z₀) ^ m)⁻¹ := by gcongr
    rw [hK]
    calc 6 * M * A' ^ m * 2 ^ m * ((1 + qdist μ (c k) z) ^ m)⁻¹
        ≤ 6 * M * A' ^ m * 2 ^ m * (2 ^ m * ((1 + qdist μ (c k) z₀) ^ m)⁻¹) := by
          have := hC.M_nonneg; gcongr
      _ = _ := by ring
  · have : A' * massRadius μ (c k) ≤ max (2 * A') 1 * massRadius μ (c k) := by
      gcongr; exact (by linarith : A' ≤ 2 * A').trans (le_max_left _ _)
    linarith

/-- Local decomposition `U = Σ_{k ∈ F} cellPot k + tail` on a disc, with a continuous tail. -/
private theorem IsBalancedCells.local_decomposition {μ : Measure ℂ} {δ A M E : ℝ} {m : ℕ}
    {c : ℕ → ℂ} {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ}
    (hC : IsBalancedCells μ δ A M E m c α β Λ) {z₀ : ℂ} {R : ℝ} {F : Finset ℕ} {b : ℕ → ℝ}
    (hb0 : ∀ k, 0 ≤ b k) (hb : Summable b)
    (hF : ∀ k, k ∉ F → ∀ z ∈ closedBall z₀ R,
      |cellPot α β Λ k z| ≤ b k ∧ max A 0 * massRadius μ (c k) < dist z (c k)) :
    ContinuousOn (fun z ↦ ∑' k, if k ∈ F then 0 else cellPot α β Λ k z) (closedBall z₀ R) ∧
      ∀ z ∈ closedBall z₀ R, cellSum α β Λ z =
        ∑ k ∈ F, cellPot α β Λ k z + ∑' k, if k ∈ F then 0 else cellPot α β Λ k z := by
  constructor
  · refine continuousOn_tsum (u := b) (fun k ↦ ?_) hb (fun k z hz ↦ ?_)
    · by_cases hk : k ∈ F
      · simp only [hk, ↓reduceIte]; exact continuousOn_const
      · simp only [hk, ↓reduceIte]
        refine hC.continuousOn_cellPot fun z hz hzk ↦ ?_
        have h1 := (hF k hk z hz).2
        have h2 := hC.atoms_mem' k z hzk
        linarith
    · by_cases hk : k ∈ F
      · simp only [hk, ↓reduceIte, norm_zero]; exact hb0 k
      · simp only [hk, ↓reduceIte, Real.norm_eq_abs]; exact (hF k hk z hz).1
  · intro z hz
    have hsum : Summable fun k ↦ cellPot α β Λ k z := by
      refine Summable.of_norm_bounded_eventually hb ?_
      filter_upwards [F.finite_toSet.compl_mem_cofinite] with k hk
      rw [Real.norm_eq_abs]
      exact (hF k hk z hz).1
    exact tsum_eq_sum_add_tsum_ite hsum F

/-- The distributional Laplacian of one cell potential. -/
private theorem IsBalancedCells.integral_cellPot_mul_laplacian {μ : Measure ℂ} {δ A M E : ℝ} {m : ℕ}
    {c : ℕ → ℂ} {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ}
    (hC : IsBalancedCells μ δ A M E m c α β Λ) (k : ℕ) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    Integrable (fun z ↦ cellPot α β Λ k z * Laplacian.laplacian χ z) ∧
      ∫ z, cellPot α β Λ k z * Laplacian.laplacian χ z =
        2 * Real.pi * (∫ ζ, χ ζ ∂(α k) - ∫ ζ, χ ζ ∂(β k) - ∑ w ∈ Λ k, χ w) := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
  have hΔc := hχ2.continuous_laplacian
  have hΔs := hc.laplacian
  have := hC.isFiniteMeasure_α k
  have := hC.isFiniteMeasure_β k
  have i1 : Integrable fun z ↦ (∫ ζ, Real.log ‖z - ζ‖ ∂(α k)) * Laplacian.laplacian χ z :=
    ((hC.tame_α k).continuous_logPot.mul hΔc).integrable_of_hasCompactSupport hΔs.mul_left
  have i2 : Integrable fun z ↦ (∫ ζ, Real.log ‖z - ζ‖ ∂(β k)) * Laplacian.laplacian χ z :=
    ((hC.tame_β k).continuous_logPot.mul hΔc).integrable_of_hasCompactSupport hΔs.mul_left
  have i3 : ∀ w, Integrable fun z ↦ Real.log ‖z - w‖ * Laplacian.laplacian χ z := fun w ↦ by
    simpa [smul_eq_mul] using
      (locallyIntegrable_log_norm_sub w).integrable_smul_right_of_hasCompactSupport hΔc hΔs
  have i4 : Integrable fun z ↦ ∑ w ∈ Λ k, Real.log ‖z - w‖ * Laplacian.laplacian χ z :=
    integrable_finsetSum _ fun w _ ↦ i3 w
  have e1 := integral_integral_log_norm_sub_mul_laplacian (α k)
    (isCompact_closedBall (c k) (max A 0 * massRadius μ (c k))).isBounded
    (mem_ae_iff.2 (hC.support_α' k)) hχ2 hc
  have e2 := integral_integral_log_norm_sub_mul_laplacian (β k)
    (isCompact_closedBall (c k) (max A 0 * massRadius μ (c k))).isBounded
    (mem_ae_iff.2 (hC.support_β' k)) hχ2 hc
  have hfun : (fun z ↦ cellPot α β Λ k z * Laplacian.laplacian χ z) = fun z ↦
      (∫ ζ, Real.log ‖z - ζ‖ ∂(α k)) * Laplacian.laplacian χ z -
        (∫ ζ, Real.log ‖z - ζ‖ ∂(β k)) * Laplacian.laplacian χ z -
          ∑ w ∈ Λ k, Real.log ‖z - w‖ * Laplacian.laplacian χ z := by
    ext z; simp [cellPot, sub_mul, Finset.sum_mul]
  have i12 : Integrable fun z ↦ (∫ ζ, Real.log ‖z - ζ‖ ∂(α k)) * Laplacian.laplacian χ z -
      (∫ ζ, Real.log ‖z - ζ‖ ∂(β k)) * Laplacian.laplacian χ z := i1.sub i2
  rw [hfun]
  refine ⟨i12.sub i4, ?_⟩
  rw [integral_sub i12 i4, integral_sub i1 i2, e1, e2,
    integral_finsetSum _ (fun w _ ↦ i3 w),
    Finset.sum_congr rfl (fun w _ ↦ integral_log_norm_sub_mul_laplacian hχ2 hc w),
    ← Finset.mul_sum]
  ring

/-- `U` is continuous off the atoms. -/
theorem balancedCells_continuousOn (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (A M E : ℝ) (μ : Measure ℂ), IsDoublingMeasure μ Cd →
      ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
        IsBalancedCells μ δ A M E m c α β Λ → ContinuousOn (cellSum α β Λ) (atomSet Λ)ᶜ := by
  obtain ⟨m₀, -, hloc⟩ := exists_local_bound Cd hδ
  refine ⟨m₀, fun m hm A M E μ hμ c α β Λ hC z₀ hz₀ ↦ ?_⟩
  obtain ⟨F, b, hb0, hb, hF⟩ := hloc m hm A M E μ hμ c α β Λ hC z₀ 1
  obtain ⟨htc, hdec⟩ := hC.local_decomposition hb0 hb hF
  have hhead : ContinuousAt (fun z ↦ ∑ k ∈ F, cellPot α β Λ k z) z₀ :=
    tendsto_finsetSum F fun k _ ↦
      hC.continuousAt_cellPot fun h ↦ hz₀ (mem_iUnion.2 ⟨k, h⟩)
  have htail := htc.continuousAt (closedBall_mem_nhds z₀ one_pos)
  refine ((hhead.add htail).congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [closedBall_mem_nhds z₀ one_pos] with z hz
  exact hdec z hz

/-- `U` is locally integrable. -/
theorem balancedCells_locallyIntegrable (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (A M E : ℝ) (μ : Measure ℂ), IsDoublingMeasure μ Cd →
      ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
        IsBalancedCells μ δ A M E m c α β Λ → LocallyIntegrable (cellSum α β Λ) := by
  obtain ⟨m₀, -, hloc⟩ := exists_local_bound Cd hδ
  refine ⟨m₀, fun m hm A M E μ hμ c α β Λ hC z₀ ↦ ?_⟩
  obtain ⟨F, b, hb0, hb, hF⟩ := hloc m hm A M E μ hμ c α β Λ hC z₀ 1
  obtain ⟨htc, hdec⟩ := hC.local_decomposition hb0 hb hF
  refine ⟨closedBall z₀ 1, closedBall_mem_nhds z₀ one_pos, ?_⟩
  have hhead : IntegrableOn (fun z ↦ ∑ k ∈ F, cellPot α β Λ k z) (closedBall z₀ 1) :=
    integrable_finsetSum F fun k _ ↦
      (hC.locallyIntegrable_cellPot k).integrableOn_isCompact (isCompact_closedBall z₀ 1)
  have htail := htc.integrableOn_compact (μ := volume) (isCompact_closedBall z₀ 1)
  exact (hhead.add htail).congr_fun (fun z hz ↦ (hdec z hz).symm) measurableSet_closedBall

/-- A test function vanishing on the carrier disc of the `k`-th cell has zero cell term. -/
private theorem balancedCells_term_zero {μ : Measure ℂ} {δ A M E : ℝ} {m : ℕ} {c : ℕ → ℂ}
    {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ} (hC : IsBalancedCells μ δ A M E m c α β Λ)
    {χ : ℂ → ℝ} {k : ℕ}
    (hfarχ : ∀ ζ ∈ closedBall (c k) (max A 0 * massRadius μ (c k)), χ ζ = 0) :
    ∫ ζ, χ ζ ∂(α k) - ∫ ζ, χ ζ ∂(β k) - ∑ w ∈ Λ k, χ w = 0 := by
  have h1 : ∫ ζ, χ ζ ∂(α k) = 0 := integral_eq_zero_of_ae (by
    filter_upwards [mem_ae_iff.mpr (hC.support_α' k)] with ζ hζ
    exact hfarχ ζ hζ)
  have h2 : ∫ ζ, χ ζ ∂(β k) = 0 := integral_eq_zero_of_ae (by
    filter_upwards [mem_ae_iff.mpr (hC.support_β' k)] with ζ hζ
    exact hfarχ ζ hζ)
  have h3 : ∑ w ∈ Λ k, χ w = 0 := Finset.sum_eq_zero fun w hw ↦
    hfarχ w (by rw [mem_closedBall]; exact hC.atoms_mem' k w hw)
  rw [h1, h2, h3]; ring

/-- **The distributional Laplacian** `ΔU = 2π Σ_k σ_k`:
`∫ U Δχ = 2π Σ_k (∫ χ dα_k - ∫ χ dβ_k - Σ_{w ∈ Λ_k} χ(w))` for test functions `χ`. -/
theorem balancedCells_laplacian (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (A M E : ℝ) (μ : Measure ℂ), IsDoublingMeasure μ Cd →
      ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
        IsBalancedCells μ δ A M E m c α β Λ → ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ →
          HasCompactSupport χ →
          ∫ z, cellSum α β Λ z * Laplacian.laplacian χ z =
            2 * Real.pi * ∑' k, (∫ ζ, χ ζ ∂(α k) - ∫ ζ, χ ζ ∂(β k) - ∑ w ∈ Λ k, χ w) := by
  obtain ⟨m₀, -, hloc⟩ := exists_local_bound Cd hδ
  obtain ⟨m₁, hli⟩ := balancedCells_locallyIntegrable Cd δ hδ
  refine ⟨max m₀ m₁, fun m hm A M E μ hμ c α β Λ hC χ hχ hc ↦ ?_⟩
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
  have hΔc := hχ2.continuous_laplacian
  have hΔs := hc.laplacian
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨F, b, hb0, hb, hF⟩ := hloc m ((le_max_left _ _).trans hm) A M E μ hμ c α β Λ hC 0 R
  obtain ⟨-, hdec⟩ := hC.local_decomposition hb0 hb hF
  have hU := hli m ((le_max_right _ _).trans hm) A M E μ hμ c α β Λ hC
  set head : ℂ → ℝ := fun z ↦ ∑ k ∈ F, cellPot α β Λ k z with hhead_def
  set tail : ℂ → ℝ := fun z ↦ ∑' k, if k ∈ F then 0 else cellPot α β Λ k z with htail_def
  have hΔ0 : ∀ z, z ∉ closedBall (0 : ℂ) R → Laplacian.laplacian χ z = 0 := fun z hz ↦
    laplacian_eq_zero_of_notMem_tsupport fun h ↦ hz (hR h)
  have hfarχ : ∀ k, k ∉ F → ∀ ζ ∈ closedBall (c k) (max A 0 * massRadius μ (c k)), χ ζ = 0 := by
    intro k hk ζ hζ
    refine image_eq_zero_of_notMem_tsupport fun hζt ↦ ?_
    have := (hF k hk ζ (hR hζt)).2
    rw [mem_closedBall] at hζ
    linarith
  have hterm0 : ∀ k, k ∉ F → ∫ ζ, χ ζ ∂(α k) - ∫ ζ, χ ζ ∂(β k) - ∑ w ∈ Λ k, χ w = 0 :=
    fun k hk ↦ balancedCells_term_zero hC (hfarχ k hk)
  have hRHS : ∑' k, (∫ ζ, χ ζ ∂(α k) - ∫ ζ, χ ζ ∂(β k) - ∑ w ∈ Λ k, χ w) =
      ∑ k ∈ F, (∫ ζ, χ ζ ∂(α k) - ∫ ζ, χ ζ ∂(β k) - ∑ w ∈ Λ k, χ w) :=
    tsum_eq_sum fun k hk ↦ hterm0 k hk
  have hhead_int : Integrable fun z ↦ head z * Laplacian.laplacian χ z := by
    simp_rw [hhead_def, Finset.sum_mul]
    exact integrable_finsetSum F fun k _ ↦ (hC.integral_cellPot_mul_laplacian k hχ hc).1
  have hhead : ∫ z, head z * Laplacian.laplacian χ z =
      2 * Real.pi * ∑ k ∈ F, (∫ ζ, χ ζ ∂(α k) - ∫ ζ, χ ζ ∂(β k) - ∑ w ∈ Λ k, χ w) := by
    simp_rw [hhead_def, Finset.sum_mul]
    rw [integral_finsetSum F fun k _ ↦ (hC.integral_cellPot_mul_laplacian k hχ hc).1,
      Finset.sum_congr rfl fun k _ ↦ (hC.integral_cellPot_mul_laplacian k hχ hc).2,
      Finset.mul_sum]
  have hUeq : ∀ z, cellSum α β Λ z * Laplacian.laplacian χ z =
      head z * Laplacian.laplacian χ z + tail z * Laplacian.laplacian χ z := by
    intro z
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · rw [hdec z hz]; ring
    · simp [hΔ0 z hz]
  have htail_int : Integrable fun z ↦ tail z * Laplacian.laplacian χ z := by
    have hUi : Integrable fun z ↦ cellSum α β Λ z * Laplacian.laplacian χ z := by
      simpa [smul_eq_mul] using hU.integrable_smul_right_of_hasCompactSupport hΔc hΔs
    refine (hUi.sub hhead_int).congr (Eventually.of_forall fun z ↦ ?_)
    simp only [Pi.sub_apply]
    rw [hUeq z]; ring
  have htail : ∫ z, tail z * Laplacian.laplacian χ z = 0 := by
    set G : ℕ → ℂ → ℝ := fun k z ↦
      (if k ∈ F then 0 else cellPot α β Λ k z) * Laplacian.laplacian χ z with hG
    have hG_int : ∀ k, Integrable (G k) := by
      intro k
      by_cases hk : k ∈ F
      · simp only [hG, hk, ↓reduceIte, zero_mul]; exact integrable_zero _ _ _
      · simp only [hG, hk, ↓reduceIte]; exact (hC.integral_cellPot_mul_laplacian k hχ hc).1
    have hG0 : ∀ k, ∫ z, G k z = 0 := by
      intro k
      by_cases hk : k ∈ F
      · simp [hG, hk]
      · simp only [hG, hk, ↓reduceIte]
        rw [(hC.integral_cellPot_mul_laplacian k hχ hc).2, hterm0 k hk, mul_zero]
    have hΔi : Integrable fun z ↦ |Laplacian.laplacian χ z| :=
      (hΔc.integrable_of_hasCompactSupport hΔs).abs
    have hGnorm : ∀ k, ∫ z, ‖G k z‖ ≤ b k * ∫ z, |Laplacian.laplacian χ z| := by
      intro k
      rw [← integral_const_mul]
      refine integral_mono (hG_int k).norm (hΔi.const_mul _) fun z ↦ ?_
      by_cases hz : z ∈ closedBall (0 : ℂ) R
      · by_cases hk : k ∈ F
        · simp only [hG, hk, ↓reduceIte, zero_mul, norm_zero]
          exact mul_nonneg (hb0 k) (abs_nonneg _)
        · simp only [hG, hk, ↓reduceIte, norm_mul, Real.norm_eq_abs]
          gcongr
          exact (hF k hk z hz).1
      · simp [hG, hΔ0 z hz]
    have hsumG : Summable fun k ↦ ∫ z, ‖G k z‖ :=
      (hb.mul_right _).of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hGnorm
    have h1 := integral_tsum_of_summable_integral_norm hG_int hsumG
    have e : (fun z ↦ ∑' k, G k z) = fun z ↦ tail z * Laplacian.laplacian χ z := by
      ext z; simp only [hG, htail_def]; rw [tsum_mul_right]
    rw [← e, ← h1]
    simp [hG0]
  calc ∫ z, cellSum α β Λ z * Laplacian.laplacian χ z
      = ∫ z, (head z * Laplacian.laplacian χ z + tail z * Laplacian.laplacian χ z) := by
        congr 1; ext z; exact hUeq z
    _ = (∫ z, head z * Laplacian.laplacian χ z) + ∫ z, tail z * Laplacian.laplacian χ z :=
        integral_add hhead_int htail_int
    _ = _ := by rw [hhead, htail, hRHS, add_zero]

/-! ## The multiplier -/

/-- A test function supported in `D̄(z₀, R)` vanishes on the cells that are far from `D̄(z₀, R)`. -/
private theorem IsBalancedCells.eq_zero_of_far {μ : Measure ℂ} {δ A M E : ℝ} {m : ℕ}
    {c : ℕ → ℂ} {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ}
    (hC : IsBalancedCells μ δ A M E m c α β Λ) {z₀ : ℂ} {R : ℝ} {k : ℕ}
    (hk : ∀ z ∈ closedBall z₀ R, max A 0 * massRadius μ (c k) < dist z (c k))
    {χ : ℂ → ℝ} (hR : tsupport χ ⊆ closedBall z₀ R) :
    ∫ ζ, χ ζ ∂(α k) = 0 ∧ ∫ ζ, χ ζ ∂(β k) = 0 ∧ ∀ w ∈ Λ k, χ w = 0 := by
  have hfarχ : ∀ ζ ∈ closedBall (c k) (max A 0 * massRadius μ (c k)), χ ζ = 0 := by
    intro ζ hζ
    refine image_eq_zero_of_notMem_tsupport fun hζt ↦ ?_
    have := hk ζ (hR hζt)
    rw [mem_closedBall] at hζ
    linarith
  refine ⟨integral_eq_zero_of_ae ?_, integral_eq_zero_of_ae ?_, fun w hw ↦
    hfarχ w (by rw [mem_closedBall]; exact hC.atoms_mem' k w hw)⟩
  · filter_upwards [mem_ae_iff.mpr (hC.support_α' k)] with ζ hζ
    exact hfarχ ζ hζ
  · filter_upwards [mem_ae_iff.mpr (hC.support_β' k)] with ζ hζ
    exact hfarχ ζ hζ

/-- A simple zero: analytic order `1` gives a nonzero derivative. -/
private theorem deriv_ne_zero_of_analyticOrderAt_eq_one {g : ℂ → ℂ} {w : ℂ} (hg : AnalyticAt ℂ g w)
    (h : analyticOrderAt g w = 1) : deriv g w ≠ 0 := by
  obtain ⟨h₁, hh₁, hh₁w, hev⟩ := (hg.analyticOrderAt_eq_natCast (n := 1)).1 (by simpa using h)
  have hd : HasDerivAt (fun z ↦ (z - w) ^ 1 • h₁ z) (h₁ w) w := by
    have h2 : HasDerivAt (fun z ↦ (z - w) * h₁ z) (1 * h₁ w + (w - w) * deriv h₁ w) w :=
      ((hasDerivAt_id w).sub_const w).mul hh₁.differentiableAt.hasDerivAt
    simp only [sub_self, zero_mul, add_zero, one_mul] at h2
    simpa only [pow_one, smul_eq_mul] using h2
  rw [(hd.congr_of_eventuallyEq hev).deriv]
  exact hh₁w

/-- **The multiplier** (pp. 880, 908): if `Δφ = ν` and `ν = 2π Σ_k (α_k - β_k)` as distributions,
there is an entire `g` vanishing exactly on the atoms, with simple zeros, and
`log|g| = φ - U` off the atoms. -/
theorem exists_multiplier_of_balancedCells (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (A M E : ℝ) (μ : Measure ℂ), IsDoublingMeasure μ Cd →
      ∀ (φ : ℂ → ℝ) (ν : Measure ℂ), IsSubharmonicWeight univ φ ν →
      ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
        IsBalancedCells μ δ A M E m c α β Λ →
        (∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
          ∫ ζ, χ ζ ∂ν = 2 * Real.pi * ∑' k, (∫ ζ, χ ζ ∂(α k) - ∫ ζ, χ ζ ∂(β k))) →
        ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ w, g w = 0 ↔ w ∈ atomSet Λ) ∧
          (∀ w ∈ atomSet Λ, deriv g w ≠ 0) ∧
          ∀ z, z ∉ atomSet Λ → Real.log ‖g z‖ = φ z - cellSum α β Λ z := by
  classical
  obtain ⟨m₁, hcont⟩ := balancedCells_continuousOn Cd δ hδ
  obtain ⟨m₂, hli⟩ := balancedCells_locallyIntegrable Cd δ hδ
  obtain ⟨m₃, hlap⟩ := balancedCells_laplacian Cd δ hδ
  obtain ⟨m₄, -, hloc⟩ := exists_local_bound Cd hδ
  refine ⟨max (max m₁ m₂) (max m₃ m₄), fun m hm A M E μ hμ φ ν hφ c α β Λ hC hν ↦ ?_⟩
  have hm1 : m₁ ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hm2 : m₂ ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hm3 : m₃ ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm4 : m₄ ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  set n : ℂ → ℕ := fun z ↦ if z ∈ atomSet Λ then 1 else 0 with hn
  set v : ℂ → ℝ := fun z ↦ φ z - cellSum α β Λ z with hv
  have hsupp_n : Function.support n = atomSet Λ := by
    ext z; by_cases hz : z ∈ atomSet Λ <;> simp [hn, hz]
  have hU := hli m hm2 A M E μ hμ c α β Λ hC
  have hφc : Continuous φ := continuousOn_univ.1 hφ.continuousOn
  have hweak : IsWeakLogModulus univ v n := by
    refine
      { finite_inter_support := fun K _ hK ↦ by
          rw [hsupp_n]; exact balancedCells_atomSet_finite hμ hδ hC K hK.isBounded
        locallyIntegrableOn := (hφc.locallyIntegrable.sub hU).locallyIntegrableOn univ
        continuousOn := by
          rw [hsupp_n, ← compl_eq_univ_sdiff]
          exact hφc.continuousOn.sub (hcont m hm1 A M E μ hμ c α β Λ hC)
        integral_mul_laplacian := fun χ hχ hc _ ↦ ?_ }
    have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
    have hΔc := hχ2.continuous_laplacian
    have hΔs := hc.laplacian
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
    obtain ⟨F, b, -, -, hF⟩ := hloc m hm4 A M E μ hμ c α β Λ hC 0 R
    have hfar := fun k (hk : k ∉ F) ↦
      hC.eq_zero_of_far (fun z hz ↦ (hF k hk z hz).2) hR
    have i1 : Integrable fun z ↦ φ z * Laplacian.laplacian χ z :=
      (hφc.mul hΔc).integrable_of_hasCompactSupport hΔs.mul_left
    have i2 : Integrable fun z ↦ cellSum α β Λ z * Laplacian.laplacian χ z := by
      simpa [smul_eq_mul] using hU.integrable_smul_right_of_hasCompactSupport hΔc hΔs
    have e1 : ∫ z, v z * Laplacian.laplacian χ z =
        (∫ z, φ z * Laplacian.laplacian χ z) - ∫ z, cellSum α β Λ z * Laplacian.laplacian χ z := by
      rw [← integral_sub i1 i2]; congr 1; ext z; simp [hv, sub_mul]
    rw [e1, hφ.integral_mul_laplacian χ hχ hc (subset_univ _), hν χ hχ hc,
      hlap m hm3 A M E μ hμ c α β Λ hC χ hχ hc,
      tsum_eq_sum (s := F) fun k hk ↦ by simp [(hfar k hk).1, (hfar k hk).2.1],
      tsum_eq_sum (s := F) fun k hk ↦ by
        simp [(hfar k hk).1, (hfar k hk).2.1, Finset.sum_eq_zero (hfar k hk).2.2]]
    -- the atoms
    set S := F.biUnion Λ with hS
    have hdisj : (F : Set ℕ).PairwiseDisjoint Λ := fun k _ l _ hkl ↦ hC.disjoint_atoms hkl
    have hsub : Function.support (fun ζ ↦ (n ζ : ℝ) * χ ζ) ⊆ S := by
      intro ζ hζ
      have hnz : n ζ ≠ 0 := fun h ↦ hζ (by simp [h])
      have hχz : χ ζ ≠ 0 := fun h ↦ hζ (by simp [h])
      have hza : ζ ∈ atomSet Λ := by rw [← hsupp_n]; exact hnz
      obtain ⟨k, hk⟩ := mem_iUnion.1 hza
      refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨k, ?_, hk⟩)
      by_contra hkF
      exact hχz ((hfar k hkF).2.2 ζ hk)
    rw [finsum_eq_sum_of_support_subset _ hsub, hS, Finset.sum_biUnion hdisj]
    have hnS : ∀ k ∈ F, ∀ w ∈ Λ k, (n w : ℝ) * χ w = χ w := fun k _ w hw ↦ by
      have : w ∈ atomSet Λ := mem_iUnion.2 ⟨k, hw⟩
      simp [hn, this]
    rw [Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl (hnS k hk), ← mul_sub,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  obtain ⟨g, hga, hgn, hgo⟩ := hweak.exists_analyticOnNhd_norm_eq_exp_univ
  have hgA : ∀ z, AnalyticAt ℂ g z := fun z ↦ hga z (mem_univ z)
  refine ⟨g, fun z ↦ (hgA z).differentiableAt, fun w ↦ ?_, fun w hw ↦ ?_, fun z hz ↦ ?_⟩
  · constructor
    · intro h0
      by_contra hw
      have := hgn w (by simp [hn, hw])
      rw [h0, norm_zero] at this
      exact (Real.exp_pos _).ne' this.symm
    · intro hw
      have h1 := hgo w
      simp only [hn, hw, ↓reduceIte, Nat.cast_one] at h1
      by_contra h0
      have := ((hgA w).analyticOrderAt_eq_zero).2 h0
      rw [this] at h1
      exact zero_ne_one h1
  · have h1 := hgo w
    simp only [hn, hw, ↓reduceIte, Nat.cast_one] at h1
    exact deriv_ne_zero_of_analyticOrderAt_eq_one (hgA w) h1
  · rw [hgn z (by simp [hn, hz]), Real.log_exp]

/-- The atoms of a balanced-cell system are `R`-dense when the cells are dense. -/
private theorem multiplier_of_balancedCells_dense {μ : Measure ℂ} {δ A M E D Kc : ℝ}
    {m : ℕ} {c : ℕ → ℂ} {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ}
    (hC : IsBalancedCells μ δ A M E m c α β Λ)
    (hdense : ∀ z, ∃ k, dist z (c k) ≤ D * massRadius μ (c k)) (hne : ∀ k, (Λ k).Nonempty)
    (hKc : ∀ x y : ℂ, dist x y ≤ max D 0 * massRadius μ x → massRadius μ x ≤ Kc * massRadius μ y) :
    ∀ z, ∃ w ∈ atomSet Λ, dist z w ≤ (max D 0 + max A 0) * Kc * massRadius μ z := by
  intro z
  obtain ⟨k, hk⟩ := hdense z
  obtain ⟨w, hw⟩ := hne k
  refine ⟨w, mem_iUnion.2 ⟨k, hw⟩, ?_⟩
  have hwk := hC.atoms_mem' k w hw
  have hρk : massRadius μ (c k) ≤ Kc * massRadius μ z :=
    hKc (c k) z (by
      rw [dist_comm]
      exact hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (massRadius_nonneg _ _)))
  calc dist z w ≤ dist z (c k) + dist w (c k) := by
        rw [dist_comm w]; exact dist_triangle _ _ _
    _ ≤ max D 0 * massRadius μ (c k) + max A 0 * massRadius μ (c k) := by
        gcongr
        exact hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (massRadius_nonneg _ _))
    _ = (max D 0 + max A 0) * massRadius μ (c k) := by ring
    _ ≤ (max D 0 + max A 0) * (Kc * massRadius μ z) := by gcongr
    _ = (max D 0 + max A 0) * Kc * massRadius μ z := by ring

/-- The nearest atom `ws` (inside a ball containing an atom) among a locally finite set. -/
private theorem exists_nearest_of_finite {Z : Set ℂ} {z : ℂ} {r : ℝ}
    (hfin : (closedBall z r ∩ Z).Finite) (hex : ∃ w ∈ Z, dist z w ≤ r) :
    ∃ ws ∈ Z, dist z ws ≤ r ∧ ∀ y ∈ Z, dist z ws ≤ dist z y := by
  obtain ⟨w₀, hw₀Z, hw₀d⟩ := hex
  have hFne : hfin.toFinset.Nonempty :=
    ⟨w₀, hfin.mem_toFinset.2 ⟨by rw [mem_closedBall, dist_comm]; exact hw₀d, hw₀Z⟩⟩
  obtain ⟨ws, hwsF, hwsmin⟩ := Finset.exists_min_image _ (dist z) hFne
  rw [hfin.mem_toFinset] at hwsF
  obtain ⟨hwsB, hwsZ⟩ := hwsF
  rw [mem_closedBall, dist_comm] at hwsB
  refine ⟨ws, hwsZ, hwsB, fun y hy ↦ ?_⟩
  by_cases hyB : y ∈ closedBall z r
  · exact hwsmin y (hfin.mem_toFinset.2 ⟨hyB, hy⟩)
  · rw [mem_closedBall, not_le, dist_comm] at hyB
    linarith

/-- Lower bound for `log (|z - w| / ρ(z))` at the other atoms near `z`, from separation. -/
private theorem multiplier_of_balancedCells_low {{Cd : ℝ≥0}} {{μ : Measure ℂ}}
    (hμ : IsDoublingMeasure μ Cd) {{c₁ : ℝ}} (hc₁ : 0 < c₁) {{Z : Set ℂ}}
    (hsep : IsRhoSeparatedWith μ c₁ Z) {{z ws w : ℂ}} (hwZ : w ∈ Z) (hwsZ : ws ∈ Z) (hwne : w ≠ ws)
    (hmin : ∀ y ∈ Z, dist z ws ≤ dist z y) (hd0 : 0 < dist z ws) :
    -|Real.log (min (c₁ / 2) 1 / 2)| ≤ Real.log (‖z - w‖ / massRadius μ z) := by
  set ρ := massRadius μ z with hρdef
  set d := dist z ws
  set κ := min (c₁ / 2) 1 / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  have hρ := hμ.massRadius_pos z
  have h1 : d ≤ dist z w := hmin w hwZ
  have h2 := hsep w hwZ ws hwsZ hwne
  have h3 : dist w ws ≤ dist z w + d := by
    rw [dist_comm z w]; exact dist_triangle _ _ _
  have h4 : c₁ * massRadius μ ws ≤ c₁ * max (massRadius μ w) (massRadius μ ws) := by
    gcongr; exact le_max_right _ _
  have h5 : ρ ≤ massRadius μ ws + d := by
    have := massRadius_le_add_dist μ z ws; rw [← hρdef] at this; exact this
  have hmin1 : min (c₁ / 2) 1 ≤ c₁ / 2 := min_le_left _ _
  have hmin2 : min (c₁ / 2) 1 ≤ 1 := min_le_right _ _
  have hρws := hμ.massRadius_pos ws
  have h6 : κ * ρ ≤ dist z w := by
    have e0 : c₁ / 2 * massRadius μ ws ≤ dist z w := by linarith
    have e1 : min (c₁ / 2) 1 * massRadius μ ws ≤ dist z w :=
      (mul_le_mul_of_nonneg_right hmin1 hρws.le).trans e0
    have e2 : min (c₁ / 2) 1 * d ≤ dist z w :=
      (mul_le_of_le_one_left hd0.le hmin2).trans h1
    have e3 : κ * ρ ≤ κ * (massRadius μ ws + d) := mul_le_mul_of_nonneg_left h5 hκ0.le
    have e4 : κ * (massRadius μ ws + d) =
        (min (c₁ / 2) 1 * massRadius μ ws + min (c₁ / 2) 1 * d) / 2 := by rw [hκ]; ring
    linarith
  calc -|Real.log κ| ≤ Real.log κ := neg_abs_le _
    _ ≤ Real.log (‖z - w‖ / ρ) := by
      rw [← dist_eq_norm]
      exact Real.log_le_log hκ0 ((le_div_iff₀ hρ).2 h6)

/-- Upper bound for a finite sum of which one term is singled out. -/
private theorem sum_le_of_erase {ι : Type*} [DecidableEq ι] {Tf : Finset ι} {ws : ι}
    (hws : ws ∈ Tf) (f : ι → ℝ) {N U : ℝ} (hcard : ((Tf.erase ws).card : ℝ) ≤ N)
    (hup : ∀ w ∈ Tf.erase ws, f w ≤ U) (hU : 0 ≤ U) : ∑ w ∈ Tf, f w ≤ f ws + N * U := by
  rw [← Finset.add_sum_erase Tf f hws]
  have : ∑ w ∈ Tf.erase ws, f w ≤ ((Tf.erase ws).card : ℝ) * U := by
    have := Finset.sum_le_sum hup
    rwa [Finset.sum_const, nsmul_eq_mul] at this
  have h2 : ((Tf.erase ws).card : ℝ) * U ≤ N * U := mul_le_mul_of_nonneg_right hcard hU
  linarith

/-- Lower bound for a finite sum of which one term is singled out. -/
private theorem le_sum_of_erase {ι : Type*} [DecidableEq ι] {Tf : Finset ι} {ws : ι}
    (hws : ws ∈ Tf) (f : ι → ℝ) {N V : ℝ} (hcard : ((Tf.erase ws).card : ℝ) ≤ N)
    (hlow : ∀ w ∈ Tf.erase ws, -V ≤ f w) (hV : 0 ≤ V) : f ws - N * V ≤ ∑ w ∈ Tf, f w := by
  rw [← Finset.add_sum_erase Tf f hws]
  have : ((Tf.erase ws).card : ℝ) * (-V) ≤ ∑ w ∈ Tf.erase ws, f w := by
    have := Finset.sum_le_sum hlow
    rwa [Finset.sum_const, nsmul_eq_mul] at this
  have h2 : ((Tf.erase ws).card : ℝ) * V ≤ N * V := mul_le_mul_of_nonneg_right hcard hV
  linarith

/-- Exponentiating two-sided logarithmic bounds. -/
private theorem exp_two_sided {y φ q X : ℝ} (hgpos : 0 < y) (hq : 0 < q)
    (hupper : Real.log y ≤ φ + Real.log q + X) (hlower : φ + Real.log q - X ≤ Real.log y) :
    (Real.exp X)⁻¹ * (Real.exp φ * q) ≤ y ∧ y ≤ Real.exp X * (Real.exp φ * q) := by
  constructor
  · calc (Real.exp X)⁻¹ * (Real.exp φ * q) = Real.exp (φ + Real.log q - X) := by
          rw [Real.exp_sub, Real.exp_add, Real.exp_log hq]; field_simp
      _ ≤ Real.exp (Real.log y) := Real.exp_le_exp.2 hlower
      _ = y := Real.exp_log hgpos
  · calc y = Real.exp (Real.log y) := (Real.exp_log hgpos).symm
      _ ≤ Real.exp (φ + Real.log q + X) := Real.exp_le_exp.2 hupper
      _ = Real.exp X * (Real.exp φ * q) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log hq]; ring

/-- **The multiplier with its two-sided bound** (the last step of Theorems 17 and 41, pp. 881,
908): if moreover the centres are `D`-dense (every `z` is within `D ρ(c_k)` of some `c_k`), every
cell has at least one atom and the atoms are `c₁`-separated, then the multiplier `g` vanishes
exactly on the atoms, the atoms are `R`-dense, and
`C⁻¹ e^{φ(z)} d(z, atoms)/ρ(z) ≤ |g(z)| ≤ C e^{φ(z)} d(z, atoms)/ρ(z)` for all `z`.  The threshold
`m₀` depends only on `Cd` and the separation `δ` of the centres; `C, R` on
`Cd, δ, m, A, M, E, c₁, D`.
(Without the density hypothesis the bound fails: far from all cells `φ` may be harmonic.) -/
theorem multiplier_of_balancedCells (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (A M E c₁ D : ℝ), 0 < c₁ → ∃ C R : ℝ, 0 < C ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (φ : ℂ → ℝ) (ν : Measure ℂ),
      IsSubharmonicWeight univ φ ν → ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
      IsBalancedCells μ δ A M E m c α β Λ →
      (∀ z, ∃ k, dist z (c k) ≤ D * massRadius μ (c k)) → (∀ k, (Λ k).Nonempty) →
      IsRhoSeparatedWith μ c₁ (atomSet Λ) →
      (∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        ∫ ζ, χ ζ ∂ν = 2 * Real.pi * ∑' k, (∫ ζ, χ ζ ∂(α k) - ∫ ζ, χ ζ ∂(β k))) →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ {w | g w = 0} = atomSet Λ ∧
        (∀ z, ∃ w ∈ atomSet Λ, dist z w ≤ R * massRadius μ z) ∧
        ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z (atomSet Λ) / massRadius μ z)) ≤ ‖g z‖ ∧
          ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z (atomSet Λ) / massRadius μ z)) := by
  classical
  obtain ⟨m₁, hmult⟩ := exists_multiplier_of_balancedCells Cd δ hδ
  obtain ⟨m₂, hnf⟩ := balancedCells_nearField Cd δ hδ
  refine ⟨max m₁ m₂, fun m hm A M E c₁ D hc₁ ↦ ?_⟩
  set A' := max A 0
  set D' := max D 0
  obtain ⟨Kc, hKc1, hKc⟩ := exists_massRadius_le_of_dist_le Cd D'
  set R := (D' + A') * Kc
  have hR0 : 0 ≤ R := by positivity
  set L := R + 1 with hL
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨Cnf, -, hnf'⟩ := hnf m ((le_max_right _ _).trans hm) A M E L (by linarith)
  obtain ⟨Cc, sc, hCc, -, hcount⟩ := exists_card_le_of_separated Cd c₁ hc₁
  set NL := Cc * L ^ sc
  have hNL0 : 0 ≤ NL := by positivity
  set κ := min (c₁ / 2) 1 / 2
  set X := Cnf + NL * (max (Real.log L) 0 + |Real.log κ|) with hX
  refine ⟨Real.exp X, R, Real.exp_pos _, fun μ hμ φ ν hφ c α β Λ hC hdense hne hsep hν ↦ ?_⟩
  obtain ⟨g, hgd, hg0, -, hglog⟩ := hmult m ((le_max_left _ _).trans hm) A M E μ hμ φ ν hφ c α β
    Λ hC hν
  set Z := atomSet Λ
  have hdensity : ∀ z, ∃ w ∈ Z, dist z w ≤ R * massRadius μ z :=
    multiplier_of_balancedCells_dense hC hdense hne fun x y h ↦ hKc μ hμ x y h
  refine ⟨g, hgd, by ext w; exact hg0 w, hdensity, fun z ↦ ?_⟩
  by_cases hz : z ∈ Z
  · have h1 : g z = 0 := (hg0 z).2 hz
    rw [h1, norm_zero, infDist_zero_of_mem hz]
    simp
  have hρ := hμ.massRadius_pos z
  set ρ := massRadius μ z
  have hFfin := balancedCells_atomSet_finite hμ hδ hC (closedBall z (R * ρ)) isBounded_closedBall
  obtain ⟨ws, hwsZ, hdR, hmin⟩ := exists_nearest_of_finite hFfin (hdensity z)
  have hd : infDist z Z = dist z ws :=
    le_antisymm (infDist_le_dist_of_mem hwsZ) ((le_infDist ⟨ws, hwsZ⟩).2 hmin)
  set d := dist z ws with hddef
  have hd0 : 0 < d := dist_pos.2 fun h ↦ hz (h ▸ hwsZ)
  have hnear := hnf' μ hμ c α β Λ hC z hz
  set T := Z ∩ ball z (L * ρ) with hT
  have hTfin : T.Finite := (balancedCells_atomSet_finite hμ hδ hC (ball z (L * ρ))
    isBounded_ball).subset (by rw [hT, inter_comm])
  rw [finsum_mem_eq_finite_toFinset_sum _ hTfin] at hnear
  set Tf := hTfin.toFinset
  have hwsT : ws ∈ Tf := hTfin.mem_toFinset.2 ⟨hwsZ, by
    rw [mem_ball, dist_comm]; rw [hL]; nlinarith⟩
  have hcardT : ((Tf.erase ws).card : ℝ) ≤ NL := by
    have h1 : (Tf.card : ℝ) ≤ NL := by
      refine hcount μ hμ Z hsep z L hL1 Tf fun w hw ↦ ?_
      rw [Finset.mem_coe, hTfin.mem_toFinset] at hw
      exact ⟨hw.1, ball_subset_closedBall hw.2⟩
    have h2 : (Tf.erase ws).card ≤ Tf.card := Finset.card_erase_le
    calc ((Tf.erase ws).card : ℝ) ≤ Tf.card := by exact_mod_cast h2
      _ ≤ NL := h1
  set f : ℂ → ℝ := fun w ↦ Real.log (‖z - w‖ / ρ) with hf
  have hsplit := Finset.add_sum_erase Tf f hwsT
  have hfws : f ws = Real.log (d / ρ) := by
    change Real.log (‖z - ws‖ / ρ) = Real.log (d / ρ)
    rw [hddef, dist_eq_norm]
  have hup : ∀ w ∈ Tf.erase ws, f w ≤ max (Real.log L) 0 := by
    intro w hw
    obtain ⟨hwZ, hwb⟩ := hTfin.mem_toFinset.1 (Finset.mem_of_mem_erase hw)
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hwb
    have hpos : 0 < ‖z - w‖ := by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hz ?_)
      rw [h]; exact hwZ
    refine (Real.log_le_log (div_pos hpos hρ) ?_).trans (le_max_left _ _)
    rw [div_le_iff₀ hρ]; exact hwb.le
  have hlow : ∀ w ∈ Tf.erase ws, -|Real.log κ| ≤ f w := fun w hw ↦
    multiplier_of_balancedCells_low hμ hc₁ hsep (hTfin.mem_toFinset.1
      (Finset.mem_of_mem_erase hw)).1 hwsZ (Finset.ne_of_mem_erase hw) hmin hd0
  have hSup : ∑ w ∈ Tf, f w ≤ Real.log (d / ρ) + NL * max (Real.log L) 0 := by
    have := sum_le_of_erase hwsT f hcardT hup (le_max_right (Real.log L) 0)
    rwa [hfws] at this
  have hSlow : Real.log (d / ρ) - NL * |Real.log κ| ≤ ∑ w ∈ Tf, f w := by
    have := le_sum_of_erase hwsT f hcardT hlow (abs_nonneg (Real.log κ))
    rwa [hfws] at this
  have hgz : g z ≠ 0 := fun h ↦ hz ((hg0 z).1 h)
  have hlogg := hglog z hz
  rw [abs_le] at hnear
  have hmax0 := le_max_right (Real.log L) 0
  have habs0 := abs_nonneg (Real.log κ)
  have hupper : Real.log ‖g z‖ ≤ φ z + Real.log (d / ρ) + X := by
    rw [hlogg, hX]; nlinarith [hnear.1, hnear.2]
  have hlower : φ z + Real.log (d / ρ) - X ≤ Real.log ‖g z‖ := by
    rw [hlogg, hX]; nlinarith [hnear.1, hnear.2]
  rw [hd]
  exact exp_two_sided (norm_pos_iff.2 hgz) (div_pos hd0 hρ) hupper hlower

/-- **Balanced cells from a quasi-square partition** (Theorems 17 and 41): the cells
`α_k = μ|R_k`, `β_k = 0`, with atoms `Λ_k` carried by `D̄(c_k, B ρ_ν(c_k))` that match the
moments of `μ|R_k` of order `< m` (e.g. those of `lemma15`). -/
theorem isBalancedCells_of_partition (Cd : ℝ≥0) (K : ℝ) :
    ∃ E : ℝ, ∀ (μ ν : Measure ℂ), IsDoublingMeasure ν Cd → μ ≤ ENNReal.ofReal K • ν →
      ∀ (s L a A B : ℝ) (R : ℕ → Box), IsQuasiSquarePartition μ ν s L a A R → A ≤ B →
      ∀ (m : ℕ) (Λ : ℕ → Finset ℂ), 1 ≤ m →
        (∀ k, ∀ w ∈ Λ k, dist w (R k).centre ≤ B * massRadius ν (R k).centre) →
        Pairwise (Function.onFun Disjoint Λ) →
        (∀ k, ∀ j < m, ∫ ζ in (R k).toSet, ζ ^ j ∂μ = ∑ w ∈ Λ k, w ^ j) →
        IsBalancedCells ν a B (max s 0) E m (fun k ↦ (R k).centre)
          (fun k ↦ μ.restrict (R k).toSet) 0 Λ := by
  obtain ⟨E, -, hE⟩ := isLogTame_of_le_smul Cd K
  refine ⟨E, fun μ ν hν hμν s L a A B R hP hAB m Λ hm hΛ hdisj hmom ↦ ?_⟩
  have hsupp : ∀ k, μ.restrict (R k).toSet
      (closedBall (R k).centre (B * massRadius ν (R k).centre))ᶜ = 0 := by
    intro k
    rw [Measure.restrict_apply isClosed_closedBall.isOpen_compl.measurableSet]
    convert measure_empty (μ := μ)
    ext w
    simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    exact h1 (closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right hAB (massRadius_nonneg _ _)) (hP.subset_closedBall k h2))
  have hmass : ∀ k, μ.restrict (R k).toSet univ = ENNReal.ofReal s := fun k ↦ by
    rw [Measure.restrict_apply_univ, hP.measure_eq k]
  refine
    { separated := hP.separated
      measure_α_le := fun k ↦ by rw [hmass]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
      measure_β_le := fun k ↦ by simp
      card_le := fun k ↦ ?_
      support_α := hsupp
      support_β := fun k ↦ by simp
      atoms_mem := hΛ
      disjoint_atoms := hdisj
      tame_α := fun k ↦ hE ν hν _ (Measure.restrict_le_self.trans hμν) ⟨_, _, hsupp k⟩
      tame_β := fun _ ↦ isLogTame_zero ν E
      moments := fun k j hj ↦ by simp [hmom k j hj] }
  have h0 := hmom k 0 hm
  simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, integral_const,
    Measure.real, hmass, ENNReal.toReal_ofReal', Complex.real_smul] at h0
  have h1 : ((Λ k).card : ℝ) = max s 0 := by exact_mod_cast h0.symm
  exact h1.le

end MMO
