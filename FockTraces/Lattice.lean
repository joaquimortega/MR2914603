/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Defs
public import MarcoMassanedaOrtega.CellPotentials.Geometry
public import MarcoMassanedaOrtega.Doubling.Basic
public import MarcoMassanedaOrtega.Metric
public import MarcoMassanedaOrtega.MultiplierBasic
public import MarcoMassanedaOrtega.Separated
public import TauCeti.MeasureTheory.Integral.NormRpow
public import WeightedFock.Metric

/-!
# The radius `ρ`, separated sequences and critical lattices (Section 2)

Lemma 3, the growth `ρ(z) = o(|z|)`, the sums over `ρ`-separated sequences that are used in Lemma 8 and in Lemma 14, the
Euclidean form of the definition of a multiplier, and the cells
`Q_λ = {z : d_φ(z, Λ) = d_φ(z, λ)}`.

## Implementation notes

* The sums over separated sequences follow from one estimate (`exists_tsum_sq_le_of_far`): the sum
  of `ρ(λ)² / |λ - a|^{2+s}` over separated points with `|λ - a| ≥ max(δ ρ(λ), r)` is `≲ r^{-s}`,
  for an arbitrary centre `a`.  In the two summability statements it is applied with `a ∉ Λ`
  allowed: `r > 0` exists because `Λ` has finitely many points near `a`.
* The bound `ρ(λ)⁻¹ ≲ |λ - a|^η` uses `MMO.massRadius_comparison` centred at `a`, instead of
  `MMO.remark1_five`, which is centred at `0` and only covers `|z| > 1`.
* The passage from `d_φ`-density to Euclidean density uses the global estimate
  `WeightedFock.phiDist_global`, without distinguishing near and far points.
* In the comparison `d_φ(z, Λ) ≃ d(z, Λ)/ρ(z)` no nearest point is needed: for a far point `λ`
  one compares with the point given by density.
* The inclusion `D^{δ₁}(λ) ⊆ Q_λ` uses the separation of `Λ` for `d_φ`
  (`MMO.isRhoSeparated_iff_rhoDist`) and the triangle inequality, instead of a Euclidean lower
  bound for `|z - λ'|`.
* In the last clause of `IsMultiplier.exists_cell_bounds` the hypothesis `λ ≠ λ'` is not needed
  (the inequality is trivial for `λ = λ'`).
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-! ## The radius `ρ` -/

/-- **Lemma 3.** The inequality `ρ(z)/ρ(ζ) ≲ (|z - ζ|/ρ(ζ))^{1-t}`, `ζ ∉ D(z)`, holds for some
`t ∈ (0, 1)` that depends only on the doubling constant.  (The constant in the inequality may be
taken uniform too, see `MMO.lemma2`; `IsLemma3Exponent` does not record it.) -/
theorem exists_isLemma3Exponent (Cd : ℝ≥0) :
    ∃ t : ℝ, ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → IsLemma3Exponent μ t := by
  obtain ⟨A, δ, -, hδ, hδ1, H⟩ := lemma2 Cd
  refine ⟨δ, fun μ hμ ↦ ⟨hδ, hδ1, A, fun z ζ h ↦ H μ hμ z ζ ?_⟩⟩
  rw [mem_ball, not_lt, dist_comm] at h
  exact h

/-- `ρ` is comparable at points at distance `≤ K ρ`. -/
theorem exists_massRadius_comparable {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    (K : ℝ) : ∃ A : ℝ, 1 ≤ A ∧ ∀ z ζ : ℂ, dist z ζ ≤ K * massRadius μ z →
      massRadius μ ζ ≤ A * massRadius μ z ∧ massRadius μ z ≤ A * massRadius μ ζ := by
  obtain ⟨A, γ, hA, hγ, H⟩ := corollary3 Cd
  have hr : 1 ≤ max K 1 := le_max_right _ _
  have hr0 : 0 < max K 1 := by linarith
  have hrγ : 1 ≤ max K 1 ^ γ := Real.one_le_rpow hr hγ.le
  refine ⟨A * max K 1 ^ γ, one_le_mul_of_one_le_of_one_le hA hrγ, fun z ζ h ↦ ?_⟩
  have hρz := hμ.massRadius_pos z
  have hρζ := hμ.massRadius_pos ζ
  obtain ⟨h1, h2⟩ := H μ hμ z ζ _ hr
    (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hρz.le))
  rw [div_le_iff₀ hρζ] at h2
  rw [le_div_iff₀ hρζ, Real.rpow_neg hr0.le, ← mul_inv, inv_mul_le_iff₀ (by positivity)] at h1
  exact ⟨h1, h2⟩

/-- Lemma 3 for `|z - ζ| ≥ δ ρ(z)`: `ρ(z) ≤ A ρ(ζ)^t |z - ζ|^{1-t}`. -/
theorem IsLemma3Exponent.exists_massRadius_le {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {t : ℝ} (ht : IsLemma3Exponent μ t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ z ζ : ℂ, δ * massRadius μ z ≤ dist z ζ →
      massRadius μ z ≤ A * (massRadius μ ζ ^ t * dist z ζ ^ (1 - t)) := by
  obtain ⟨ht0, ht1, C, hC⟩ := ht
  obtain ⟨A, hA, hcomp⟩ := exists_massRadius_comparable hμ 1
  refine ⟨max (max C (A ^ t * δ⁻¹ ^ (1 - t))) 1, lt_max_of_lt_right one_pos, fun z ζ h ↦ ?_⟩
  have hρz := hμ.massRadius_pos z
  have hρζ := hμ.massRadius_pos ζ
  have hM : 0 ≤ massRadius μ ζ ^ t * dist z ζ ^ (1 - t) := by positivity
  rcases le_or_gt (massRadius μ z) (dist z ζ) with hd | hd
  · have h1 := hC z ζ (by rwa [mem_ball, not_lt, dist_comm])
    rw [div_le_iff₀ hρζ, Real.div_rpow dist_nonneg hρζ.le] at h1
    have h2 : massRadius μ ζ ^ (1 - t) * massRadius μ ζ ^ t = massRadius μ ζ := by
      rw [← Real.rpow_add hρζ, sub_add_cancel, Real.rpow_one]
    have h3 : C * (dist z ζ ^ (1 - t) / massRadius μ ζ ^ (1 - t)) * massRadius μ ζ =
        C * (massRadius μ ζ ^ t * dist z ζ ^ (1 - t)) := by
      have h4 : massRadius μ ζ ^ (1 - t) ≠ 0 := (Real.rpow_pos_of_pos hρζ _).ne'
      nth_rw 2 [← h2]
      field_simp
    rw [h3] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) hM)
  · have h1 := (hcomp z ζ (by rw [one_mul]; exact hd.le)).2
    have h2 : massRadius μ z ≤ δ⁻¹ * dist z ζ := by
      rwa [inv_mul_eq_div, le_div_iff₀ hδ, mul_comm]
    have hA0 : 0 ≤ A := by linarith
    calc massRadius μ z = massRadius μ z ^ t * massRadius μ z ^ (1 - t) := by
          rw [← Real.rpow_add hρz, add_sub_cancel, Real.rpow_one]
      _ ≤ (A * massRadius μ ζ) ^ t * (δ⁻¹ * dist z ζ) ^ (1 - t) := by
          gcongr
      _ = A ^ t * δ⁻¹ ^ (1 - t) * (massRadius μ ζ ^ t * dist z ζ ^ (1 - t)) := by
          rw [Real.mul_rpow hA0 hρζ.le, Real.mul_rpow (by positivity) dist_nonneg]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_left _ _)) hM

/-- `ρ(z) = o(|z|)`: for every `ε > 0`, `ρ(z) ≤ ε |z| + M`. -/
theorem exists_massRadius_le_mul_norm_add {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ z, massRadius μ z ≤ ε * ‖z‖ + M := by
  obtain ⟨t, ht⟩ := exists_isLemma3Exponent Cd
  have ht' := ht μ hμ
  obtain ⟨A, hA, h⟩ := ht'.exists_massRadius_le hμ (δ := 1 / 2) (by norm_num)
  have ht0 := ht'.1
  have ht1 := ht'.2.1
  have hρ0 := hμ.massRadius_pos 0
  set B := A * massRadius μ 0 ^ t with hB
  have : 0 < B := by positivity
  set x₀ := (B / ε) ^ t⁻¹ with hx₀
  have hx0 : 0 < x₀ := by positivity
  refine ⟨2 * massRadius μ 0 + B * x₀ ^ (1 - t), fun z ↦ ?_⟩
  have h0 : 0 ≤ B * x₀ ^ (1 - t) := by positivity
  have h1 : 0 ≤ ε * ‖z‖ := by positivity
  rcases le_or_gt (1 / 2 * massRadius μ z) (dist z 0) with hz | hz
  · have h2 := h z 0 hz
    rw [← mul_assoc, ← hB, dist_zero_right] at h2
    have h3 : B * ‖z‖ ^ (1 - t) ≤ ε * ‖z‖ + B * x₀ ^ (1 - t) := by
      rcases le_or_gt x₀ ‖z‖ with hx | hx
      · have hz0 : 0 < ‖z‖ := hx0.trans_le hx
        have h4 : B / ε ≤ ‖z‖ ^ t := by
          refine le_of_eq_of_le ?_ (Real.rpow_le_rpow hx0.le hx ht0.le)
          rw [hx₀, Real.rpow_inv_rpow (by positivity) ht0.ne']
        rw [div_le_iff₀ hε] at h4
        have h5 : B * ‖z‖ ^ (1 - t) ≤ ε * ‖z‖ := by
          have h6 : ‖z‖ ^ t * ‖z‖ ^ (1 - t) = ‖z‖ := by
            rw [← Real.rpow_add hz0, add_sub_cancel, Real.rpow_one]
          calc B * ‖z‖ ^ (1 - t) ≤ (‖z‖ ^ t * ε) * ‖z‖ ^ (1 - t) := by gcongr
            _ = ε * (‖z‖ ^ t * ‖z‖ ^ (1 - t)) := by ring
            _ = ε * ‖z‖ := by rw [h6]
        linarith
      · have : B * ‖z‖ ^ (1 - t) ≤ B * x₀ ^ (1 - t) := by
          gcongr
        linarith
    linarith
  · have h2 := massRadius_le_add_dist μ z 0
    linarith

/-! ## Sums over separated sequences -/

/-- The integral of `|z - a|^{-2-s}` outside the disc of radius `R` centred at `a`. -/
private theorem setLIntegral_compl_closedBall_rpow (a : ℂ) {s R : ℝ} (hs : 0 < s) (hR : 0 < R) :
    ∫⁻ z in (closedBall a R)ᶜ, ENNReal.ofReal (‖z - a‖ ^ (-(2 + s))) =
      ENNReal.ofReal (2 * Real.pi * R ^ (-s) / s) := by
  have hlt : -(2 + s) < -(Module.finrank ℝ ℂ : ℝ) := by
    rw [Complex.finrank_real_complex]
    push_cast
    linarith
  have htr : ∫⁻ z in (closedBall a R)ᶜ, ENNReal.ofReal (‖z - a‖ ^ (-(2 + s))) =
      ∫⁻ x in (closedBall (0 : ℂ) R)ᶜ, ENNReal.ofReal (‖x‖ ^ (-(2 + s))) := by
    rw [← lintegral_indicator measurableSet_closedBall.compl,
      ← lintegral_indicator measurableSet_closedBall.compl,
      ← lintegral_sub_right_eq_self ((closedBall (0 : ℂ) R)ᶜ.indicator
        fun x ↦ ENNReal.ofReal (‖x‖ ^ (-(2 + s)))) a]
    congr 1
    ext z
    have h : z ∈ (closedBall a R)ᶜ ↔ z - a ∈ (closedBall (0 : ℂ) R)ᶜ := by
      simp [dist_eq_norm]
    by_cases hz : z ∈ (closedBall a R)ᶜ
    · rw [indicator_of_mem hz, indicator_of_mem (h.1 hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt h.2 hz)]
  rw [htr, ← ofReal_integral_eq_lintegral_ofReal
    ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) hR).2 hlt)
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) _),
    TauCeti.integral_norm_rpow_compl_closedBall hlt hR]
  have hπ : volume.real (ball (0 : ℂ) 1) = Real.pi := by
    simp [measureReal_def, Complex.volume_ball]
  have he : (2 : ℝ) + -(2 + s) = -s := by ring
  rw [hπ, Complex.finrank_real_complex]
  push_cast
  rw [he, neg_neg]
  ring_nf

/-- The sum of `ρ(λ)² / |λ - a|^{2+s}` over separated points far from `a`. -/
private theorem exists_tsum_sq_le_of_far {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) :
    ∃ C : ℝ≥0, ∀ (S : Set ℂ) (a : ℂ) (r : ℝ), 0 < r → IsRhoSeparatedWith μ δ S →
      (∀ l ∈ S, δ * massRadius μ l ≤ dist l a ∧ r ≤ dist l a) →
      ∑' l : S, ENNReal.ofReal (massRadius μ l ^ 2 / dist (l : ℂ) a ^ (2 + s)) ≤
        C * ENNReal.ofReal (r ^ (-s)) := by
  set δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  set K : ℝ := 4 * (3 / 2) ^ (2 + s) / (Real.pi * δ' ^ 2)
  have hK : 0 < K := by positivity
  set M : ℝ := K * (2 * Real.pi * 2 ^ s / s)
  have hM : 0 ≤ M := by positivity
  refine ⟨M.toNNReal, fun S a r hr hS hfar ↦ ?_⟩
  have hS' : IsRhoSeparatedWith μ δ' S := hS.mono (min_le_left _ _) subset_rfl
  have hfar' : ∀ l ∈ S, δ' * massRadius μ l ≤ dist l a := fun l hl ↦
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (hμ.massRadius_pos l).le).trans (hfar l hl).1
  have hgeo : ∀ l ∈ S, ∀ z ∈ rhoBall μ l (δ' / 2),
      dist l a / 2 < dist z a ∧ dist z a ≤ 3 / 2 * dist l a := by
    intro l hl z hz
    rw [rhoBall, mem_ball] at hz
    have h1 := hfar' l hl
    have h2 := dist_triangle l z a
    have h3 := dist_triangle z l a
    rw [dist_comm l z] at h2
    constructor <;> linarith
  have hdisc : ∀ l : S, ENNReal.ofReal (massRadius μ l ^ 2 / dist (l : ℂ) a ^ (2 + s)) ≤
      ENNReal.ofReal K *
        ∫⁻ z in rhoBall μ l (δ' / 2), ENNReal.ofReal (‖z - a‖ ^ (-(2 + s))) := by
    rintro ⟨l, hl⟩
    have hρ := hμ.massRadius_pos l
    have hd : 0 < dist l a := hr.trans_le (hfar l hl).2
    set c : ℝ := (3 / 2 * dist l a) ^ (-(2 + s))
    have hc : ENNReal.ofReal c * volume (rhoBall μ l (δ' / 2)) ≤
        ∫⁻ z in rhoBall μ l (δ' / 2), ENNReal.ofReal (‖z - a‖ ^ (-(2 + s))) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
      obtain ⟨h1, h2⟩ := hgeo l hl z hz
      rw [← dist_eq_norm]
      exact Real.rpow_le_rpow_of_nonpos (lt_trans (by positivity) h1) h2 (by linarith)
    refine le_trans (le_of_eq ?_) (mul_le_mul_right hc _)
    have hvol : volume (rhoBall μ l (δ' / 2)) =
        ENNReal.ofReal ((δ' / 2 * massRadius μ l) ^ 2 * Real.pi) := by
      rw [rhoBall, Complex.volume_ball, ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_pow (by positivity), ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [hvol, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK.le]
    congr 1
    have : (0 : ℝ) < (3 / 2) ^ (2 + s) := by positivity
    have : 0 < dist l a ^ (2 + s) := Real.rpow_pos_of_pos hd _
    simp only [c, K]
    rw [Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) hd.le]
    field_simp
    ring
  have hsub : ∀ l ∈ S, rhoBall μ l (δ' / 2) ⊆ (closedBall a (r / 2))ᶜ := by
    intro l hl z hz
    have h1 := (hgeo l hl z hz).1
    have h2 := (hfar l hl).2
    rw [mem_compl_iff, mem_closedBall, not_le]
    linarith
  calc ∑' l : S, ENNReal.ofReal (massRadius μ l ^ 2 / dist (l : ℂ) a ^ (2 + s))
      ≤ ∑' l : S, ENNReal.ofReal K *
          ∫⁻ z in rhoBall μ l (δ' / 2), ENNReal.ofReal (‖z - a‖ ^ (-(2 + s))) :=
        tsum_le_tsum hdisc
    _ = ENNReal.ofReal K * ∑' l : S,
          ∫⁻ z in rhoBall μ l (δ' / 2), ENNReal.ofReal (‖z - a‖ ^ (-(2 + s))) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal K *
          ∫⁻ z in (closedBall a (r / 2))ᶜ, ENNReal.ofReal (‖z - a‖ ^ (-(2 + s))) := by
        gcongr
        exact hS'.tsum_setLIntegral_le hμ hδ' hsub volume _
    _ = M.toNNReal * ENNReal.ofReal (r ^ (-s)) := by
        rw [setLIntegral_compl_closedBall_rpow a hs (half_pos hr),
          ← ENNReal.ofReal_mul hK.le]
        change _ = ENNReal.ofReal M * _
        rw [← ENNReal.ofReal_mul hM]
        congr 1
        rw [Real.div_rpow hr.le zero_le_two, Real.rpow_neg zero_le_two]
        simp only [M]
        field_simp

/-- A `ρ`-separated sequence has finitely many points in every disc. -/
theorem finite_inter_closedBall {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) (a : ℂ) (R : ℝ) : (Λ ∩ closedBall a R).Finite := by
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  exact MMO.Cells.finite_inter_closedBall_of_separated hμ hδ hsep a R

/-- `∑_{λ ≠ λ'} ρ(λ)² / |λ - λ'|^{2+s} ≲ ρ(λ')^{-s}` for `s > 0`. -/
theorem exists_tsum_massRadius_sq_le {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ≥0, ∀ b ∈ Λ, ∑' l : ↥(Λ \ {b}),
      ENNReal.ofReal (massRadius μ l ^ 2 / dist (l : ℂ) b ^ (2 + s)) ≤
        C * ENNReal.ofReal (massRadius μ b ^ (-s)) := by
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  obtain ⟨C, H⟩ := exists_tsum_sq_le_of_far hμ hδ hs
  refine ⟨C * (δ ^ (-s)).toNNReal, fun b hb ↦ ?_⟩
  have hρb := hμ.massRadius_pos b
  refine (H (Λ \ {b}) b (δ * massRadius μ b) (mul_pos hδ hρb)
    (IsRhoSeparatedWith.mono hsep le_rfl sdiff_subset) fun l hl ↦ ?_).trans_eq ?_
  · have h := hsep l hl.1 b hb hl.2
    exact ⟨(mul_le_mul_of_nonneg_left (le_max_left _ _) hδ.le).trans h,
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le).trans h⟩
  · rw [Real.mul_rpow hδ.le hρb.le, ENNReal.ofReal_mul (by positivity), ENNReal.coe_mul,
      mul_assoc]
    rfl

/-- `∑_{λ ≠ λ'} ρ(λ)³ / |λ - λ'|³ ≲ 1`. -/
theorem exists_tsum_massRadius_cube_le {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) :
    ∃ C : ℝ≥0, ∀ b ∈ Λ, ∑' l : ↥(Λ \ {b}),
      ENNReal.ofReal (massRadius μ l ^ 3 / dist (l : ℂ) b ^ 3) ≤ C := by
  obtain ⟨t, ht⟩ := exists_isLemma3Exponent Cd
  have ht := ht μ hμ
  obtain ⟨C, hC⟩ := exists_tsum_massRadius_sq_le hμ hΛ ht.1
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  obtain ⟨A, hA, H⟩ := ht.exists_massRadius_le hμ hδ
  refine ⟨A.toNNReal * C, fun b hb ↦ ?_⟩
  have hρb := hμ.massRadius_pos b
  have hterm : ∀ l : ↥(Λ \ {b}),
      ENNReal.ofReal (massRadius μ l ^ 3 / dist (l : ℂ) b ^ 3) ≤
        ENNReal.ofReal (A * massRadius μ b ^ t) *
          ENNReal.ofReal (massRadius μ l ^ 2 / dist (l : ℂ) b ^ (2 + t)) := by
    rintro ⟨l, hl⟩
    have hρl := hμ.massRadius_pos l
    have hd : δ * massRadius μ l ≤ dist l b :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hδ.le).trans (hsep l hl.1 b hb hl.2)
    have hd0 : 0 < dist l b := lt_of_lt_of_le (mul_pos hδ hρl) hd
    have h := H l b hd
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : dist l b ^ 3 = dist l b ^ (2 + t) * dist l b ^ (1 - t) := by
      rw [← Real.rpow_add hd0, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    have : 0 < dist l b ^ (2 + t) := Real.rpow_pos_of_pos hd0 _
    have : 0 < dist l b ^ (1 - t) := Real.rpow_pos_of_pos hd0 _
    calc massRadius μ l ^ 3 / dist l b ^ 3
        = massRadius μ l ^ 2 * massRadius μ l / dist l b ^ 3 := by ring
      _ ≤ massRadius μ l ^ 2 * (A * (massRadius μ b ^ t * dist l b ^ (1 - t))) /
            dist l b ^ 3 := by gcongr
      _ = A * massRadius μ b ^ t * (massRadius μ l ^ 2 / dist l b ^ (2 + t)) := by
          rw [h3]
          field_simp
  calc _ ≤ ∑' l : ↥(Λ \ {b}), ENNReal.ofReal (A * massRadius μ b ^ t) *
          ENNReal.ofReal (massRadius μ l ^ 2 / dist (l : ℂ) b ^ (2 + t)) :=
        tsum_le_tsum hterm
    _ ≤ ENNReal.ofReal (A * massRadius μ b ^ t) *
          (C * ENNReal.ofReal (massRadius μ b ^ (-t))) := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact hC b hb
    _ = (A.toNNReal * C : ℝ≥0) := by
        have h1 : ENNReal.ofReal (massRadius μ b ^ t) *
            ENNReal.ofReal (massRadius μ b ^ (-t)) = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hρb, add_neg_cancel,
            Real.rpow_zero, ENNReal.ofReal_one]
        rw [ENNReal.ofReal_mul hA.le, ENNReal.coe_mul, mul_mul_mul_comm, h1, mul_one]
        rfl

/-- `∑_{λ ≠ λ'} ρ(λ) / |λ - λ'|^{N+1} ≲ ρ(λ')^{-N}` for `N > 1/t`. -/
theorem IsLemma3Exponent.exists_tsum_massRadius_le {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {t : ℝ} (ht : IsLemma3Exponent μ t) {Λ : Set ℂ}
    (hΛ : IsRhoSeparated μ Λ) {N : ℕ} (hN : 1 / t < N) :
    ∃ C : ℝ≥0, ∀ b ∈ Λ, ∑' l : ↥(Λ \ {b}),
      ENNReal.ofReal (massRadius μ l / dist (l : ℂ) b ^ (N + 1)) ≤
        C * ENNReal.ofReal ((massRadius μ b ^ N)⁻¹) := by
  have ht0 := ht.1
  have hs : 0 < (N : ℝ) - 1 / t := by linarith
  obtain ⟨C, hC⟩ := exists_tsum_massRadius_sq_le hμ hΛ hs
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  obtain ⟨A, hA, H⟩ := ht.exists_massRadius_le hμ hδ
  refine ⟨(A ^ (1 / t)).toNNReal * C, fun b hb ↦ ?_⟩
  have hρb := hμ.massRadius_pos b
  have hterm : ∀ l : ↥(Λ \ {b}),
      ENNReal.ofReal (massRadius μ l / dist (l : ℂ) b ^ (N + 1)) ≤
        ENNReal.ofReal (A ^ (1 / t) * massRadius μ b ^ (-(1 / t))) *
          ENNReal.ofReal (massRadius μ l ^ 2 / dist (l : ℂ) b ^ (2 + ((N : ℝ) - 1 / t))) := by
    rintro ⟨l, hl⟩
    have hρl := hμ.massRadius_pos l
    have hd : δ * massRadius μ b ≤ dist b l := by
      rw [dist_comm]
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le).trans (hsep l hl.1 b hb hl.2)
    have hd0 : 0 < dist l b := by
      rw [dist_comm]
      exact lt_of_lt_of_le (mul_pos hδ hρb) hd
    have h := H b l hd
    rw [dist_comm b l] at h
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : massRadius μ b ^ (1 / t) ≤
        A ^ (1 / t) * (massRadius μ l * dist l b ^ (1 / t - 1)) := by
      refine (Real.rpow_le_rpow hρb.le h (by positivity)).trans_eq ?_
      rw [Real.mul_rpow hA.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hρl.le, ← Real.rpow_mul dist_nonneg, mul_one_div_cancel ht0.ne',
        Real.rpow_one]
      congr 3
      field_simp
    have h3 : dist l b ^ (N + 1) =
        dist l b ^ (2 + ((N : ℝ) - 1 / t)) * dist l b ^ (1 / t - 1) := by
      rw [← Real.rpow_add hd0, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    have h4 : 0 < dist l b ^ (2 + ((N : ℝ) - 1 / t)) := Real.rpow_pos_of_pos hd0 _
    have h5 : 0 < dist l b ^ (1 / t - 1) := Real.rpow_pos_of_pos hd0 _
    have h6 : 0 < massRadius μ b ^ (1 / t) := Real.rpow_pos_of_pos hρb _
    rw [Real.rpow_neg hρb.le, h3]
    set x := dist l b ^ (2 + ((N : ℝ) - 1 / t))
    set y := dist l b ^ (1 / t - 1)
    set w := massRadius μ b ^ (1 / t)
    calc massRadius μ l / (x * y) = massRadius μ l * w / (x * y * w) := by
          field_simp
      _ ≤ massRadius μ l * (A ^ (1 / t) * (massRadius μ l * y)) / (x * y * w) := by
          gcongr
      _ = A ^ (1 / t) * w⁻¹ * (massRadius μ l ^ 2 / x) := by
          field_simp
  calc _ ≤ ∑' l : ↥(Λ \ {b}),
          ENNReal.ofReal (A ^ (1 / t) * massRadius μ b ^ (-(1 / t))) *
            ENNReal.ofReal (massRadius μ l ^ 2 / dist (l : ℂ) b ^ (2 + ((N : ℝ) - 1 / t))) :=
        tsum_le_tsum hterm
    _ ≤ ENNReal.ofReal (A ^ (1 / t) * massRadius μ b ^ (-(1 / t))) *
          (C * ENNReal.ofReal (massRadius μ b ^ (-((N : ℝ) - 1 / t)))) := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact hC b hb
    _ = ((A ^ (1 / t)).toNNReal * C : ℝ≥0) * ENNReal.ofReal ((massRadius μ b ^ N)⁻¹) := by
        have h1 : ENNReal.ofReal (massRadius μ b ^ (-(1 / t))) *
            ENNReal.ofReal (massRadius μ b ^ (-((N : ℝ) - 1 / t))) =
              ENNReal.ofReal ((massRadius μ b ^ N)⁻¹) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hρb, ← Real.rpow_natCast,
            ← Real.rpow_neg hρb.le]
          ring_nf
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.coe_mul, mul_mul_mul_comm, h1]
        rfl

/-- Around an arbitrary centre `a`, the points of `Λ \ {a}` are uniformly far from `a` and from the
scale of their own radius. -/
private theorem exists_far {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ}
    (hΛ : IsRhoSeparated μ Λ) (a : ℂ) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ IsRhoSeparatedWith μ δ (Λ \ {a}) ∧
      ∀ l ∈ Λ \ {a}, δ * massRadius μ l ≤ dist l a ∧ r ≤ dist l a := by
  have hfin : ((Λ \ {a}) ∩ closedBall a 1).Finite :=
    (finite_inter_closedBall hμ hΛ a 1).subset (inter_subset_inter_left _ sdiff_subset)
  have hr : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ l ∈ Λ \ {a}, r ≤ dist l a := by
    rcases ((Λ \ {a}) ∩ closedBall a 1).eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, le_rfl, fun l hl ↦ le_of_lt (not_le.1 fun hle ↦ ?_)⟩
      exact (Set.eq_empty_iff_forall_notMem.1 h l) ⟨hl, hle⟩
    · obtain ⟨m, hm, hmin⟩ := exists_min_image _ (fun l ↦ dist l a) hfin h
      refine ⟨min (dist m a) 1, lt_min (dist_pos.2 hm.1.2) one_pos, min_le_right _ _,
        fun l hl ↦ ?_⟩
      rcases le_or_gt (dist l a) 1 with h1 | h1
      · exact (min_le_left _ _).trans (hmin l ⟨hl, h1⟩)
      · exact (min_le_right _ _).trans h1.le
  obtain ⟨r, hr0, -, hrl⟩ := hr
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  have hρa := hμ.massRadius_pos a
  refine ⟨min δ (r / (massRadius μ a + r)), r, lt_min hδ (by positivity), hr0,
    IsRhoSeparatedWith.mono hsep (min_le_left _ _) sdiff_subset,
    fun l hl ↦ ⟨?_, hrl l hl⟩⟩
  have h1 := massRadius_le_add_dist μ l a
  have h2 := hrl l hl
  have hρl := hμ.massRadius_pos l
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hρl.le).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h3 : r * massRadius μ a ≤ dist l a * massRadius μ a :=
    mul_le_mul_of_nonneg_right h2 hρa.le
  have h4 := mul_le_mul_of_nonneg_left h1 hr0.le
  nlinarith

/-- `ρ(λ)⁻¹ ≤ M |λ - a|^η` for the points at distance `≥ r` from `a`. -/
private theorem exists_one_le_massRadius_mul {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) :
    ∃ η : ℝ, 0 < η ∧ ∀ (a : ℂ) (r : ℝ), 0 < r → ∃ M : ℝ, 0 < M ∧ ∀ l : ℂ, r ≤ dist l a →
      1 ≤ M * dist l a ^ η * massRadius μ l := by
  obtain ⟨A, δ, η, hA, -, -, hη, H⟩ := massRadius_comparison Cd
  refine ⟨η, hη, fun a r hr ↦ ?_⟩
  have hρa := hμ.massRadius_pos a
  have : 0 < A := by linarith
  set K := r⁻¹ + (massRadius μ a)⁻¹
  have hK : 0 < K := by positivity
  refine ⟨A * K ^ η / massRadius μ a, by positivity, fun l hl ↦ ?_⟩
  have h := (H μ hμ a l).2
  have hq : 1 + qdist μ a l ≤ K * dist l a := by
    have h1 : 1 ≤ r⁻¹ * dist l a := by
      rwa [inv_mul_eq_div, one_le_div hr]
    rw [qdist, dist_comm a l, add_mul, inv_mul_eq_div (massRadius μ a)]
    linarith
  have hq0 : 0 ≤ qdist μ a l := div_nonneg dist_nonneg hρa.le
  have hρl := hμ.massRadius_pos l
  have h2 : massRadius μ a ≤ A * massRadius μ l * (K ^ η * dist l a ^ η) := by
    rw [← Real.mul_rpow hK.le dist_nonneg]
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hq hη.le)
      (by positivity))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hρa]
  linarith

/-- A nonnegative family on separated points that is dominated by `ρ(λ)² / |λ - a|^{2+s}` is
summable. -/
private theorem summable_of_le_sq {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {S : Set ℂ} {a : ℂ} {δ r s M : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hs : 0 < s)
    (hS : IsRhoSeparatedWith μ δ S)
    (hfar : ∀ l ∈ S, δ * massRadius μ l ≤ dist l a ∧ r ≤ dist l a) {f : S → ℝ}
    (hf0 : ∀ l, 0 ≤ f l)
    (hf : ∀ l : S, f l ≤ M * (massRadius μ l ^ 2 / dist (l : ℂ) a ^ (2 + s))) : Summable f := by
  obtain ⟨C, H⟩ := exists_tsum_sq_le_of_far hμ hδ hs
  have hfin : ∑' l : S, ENNReal.ofReal (massRadius μ l ^ 2 / dist (l : ℂ) a ^ (2 + s)) ≠ ∞ :=
    ((H S a r hr hS hfar).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)).ne
  have hsum := (ENNReal.summable_toReal hfin).congr fun l : S ↦
    ENNReal.toReal_ofReal (div_nonneg (sq_nonneg (massRadius μ (l : ℂ)))
      (Real.rpow_nonneg (dist_nonneg (x := (l : ℂ)) (y := a)) (2 + s)))
  exact Summable.of_nonneg_of_le hf0 hf (hsum.mul_left M)

/-- `∑_{λ ≠ a} ρ(λ) / |λ - a|^n < ∞` for `n` large (proof of Lemma 14: `n > 2 + 2η + β`). -/
theorem exists_summable_massRadius_div_pow {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) (a : ℂ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      Summable fun l : ↥(Λ \ {a}) ↦ massRadius μ l / dist (l : ℂ) a ^ n := by
  obtain ⟨η, -, H⟩ := exists_one_le_massRadius_mul hμ
  obtain ⟨δ, r, hδ, hr, hsep, hfar⟩ := exists_far hμ hΛ a
  obtain ⟨M, hM, hM'⟩ := H a r hr
  refine ⟨⌈η⌉₊ + 3, fun n hn ↦ ?_⟩
  have hn' : η + 3 ≤ n := by
    have h1 := Nat.le_ceil η
    have h2 : ((⌈η⌉₊ + 3 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hn
    push_cast at h2
    linarith
  have hs : 0 < (n : ℝ) - η - 2 := by linarith
  refine summable_of_le_sq hμ hδ hr hs hsep hfar (M := M)
    (fun l ↦ div_nonneg (hμ.massRadius_pos _).le (pow_nonneg dist_nonneg _)) ?_
  rintro ⟨l, hl⟩
  have hd := (hfar l hl).2
  have hd0 : 0 < dist l a := hr.trans_le hd
  have hρ := hμ.massRadius_pos l
  have h := hM' l hd
  have h3 : dist l a ^ n = dist l a ^ (2 + ((n : ℝ) - η - 2)) * dist l a ^ η := by
    rw [← Real.rpow_add hd0, ← Real.rpow_natCast]
    ring_nf
  have h1 : 0 < dist l a ^ (2 + ((n : ℝ) - η - 2)) := Real.rpow_pos_of_pos hd0 _
  have h2 : 0 < dist l a ^ η := Real.rpow_pos_of_pos hd0 _
  change massRadius μ l / dist l a ^ n ≤
    M * (massRadius μ l ^ 2 / dist l a ^ (2 + ((n : ℝ) - η - 2)))
  rw [h3]
  set x := dist l a ^ (2 + ((n : ℝ) - η - 2))
  set y := dist l a ^ η
  calc massRadius μ l / (x * y) = massRadius μ l * 1 / (x * y) := by rw [mul_one]
    _ ≤ massRadius μ l * (M * y * massRadius μ l) / (x * y) := by gcongr
    _ = M * (massRadius μ l ^ 2 / x) := by
        field_simp

/-- `∑_{λ ≠ 0} |λ|^{-α} < ∞` for `α > 2 + 2η`, with `η` as in (2) (Section 2.3). -/
theorem exists_summable_norm_rpow_neg {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) :
    ∃ η : ℝ, 0 < η ∧ ∀ Λ : Set ℂ, IsRhoSeparated μ Λ → ∀ α : ℝ, 2 + 2 * η < α →
      Summable fun l : ↥(Λ \ {0}) ↦ ‖(l : ℂ)‖ ^ (-α) := by
  obtain ⟨η, hη, H⟩ := exists_one_le_massRadius_mul hμ
  refine ⟨η, hη, fun Λ hΛ α hα ↦ ?_⟩
  obtain ⟨δ, r, hδ, hr, hsep, hfar⟩ := exists_far hμ hΛ 0
  obtain ⟨M, hM, hM'⟩ := H 0 r hr
  have hs : 0 < α - 2 * η - 2 := by linarith
  refine summable_of_le_sq hμ hδ hr hs hsep hfar (M := M ^ 2)
    (fun l ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
  rintro ⟨l, hl⟩
  have hd := (hfar l hl).2
  have hd0 : 0 < dist l 0 := hr.trans_le hd
  have hρ := hμ.massRadius_pos l
  have h := hM' l hd
  change ‖l‖ ^ (-α) ≤ M ^ 2 * (massRadius μ l ^ 2 / dist l 0 ^ (2 + (α - 2 * η - 2)))
  rw [← dist_zero_right l]
  have h3 : dist l 0 ^ α =
      dist l 0 ^ (2 + (α - 2 * η - 2)) * (dist l 0 ^ η) ^ 2 := by
    rw [← Real.rpow_natCast (dist l 0 ^ η), ← Real.rpow_mul dist_nonneg, ← Real.rpow_add hd0]
    push_cast
    ring_nf
  have h1 : 0 < dist l 0 ^ (2 + (α - 2 * η - 2)) := Real.rpow_pos_of_pos hd0 _
  have h2 : 0 < dist l 0 ^ η := Real.rpow_pos_of_pos hd0 _
  rw [Real.rpow_neg dist_nonneg, h3]
  set x := dist l 0 ^ (2 + (α - 2 * η - 2))
  set y := dist l 0 ^ η
  have h4 : 1 ≤ (M * y * massRadius μ l) ^ 2 := one_le_pow₀ h
  calc (x * y ^ 2)⁻¹ = 1 / (x * y ^ 2) := (one_div _).symm
    _ ≤ (M * y * massRadius μ l) ^ 2 / (x * y ^ 2) := by gcongr
    _ = M ^ 2 * (massRadius μ l ^ 2 / x) := by
        field_simp

/-! ## Multipliers in terms of the Euclidean distance -/

/-- The Euclidean constants of a multiplier, by Lemma 4: `g` is entire, its zeros are `ρ`-separated
with constant `δ`, every `z` is at distance `≤ R ρ(z)` from a zero, and
`|g(z)| ≃ e^{φ(z)} d(z, Z(g))/ρ(z)`. -/
structure MultiplierBounds (φ : ℂ → ℝ) (μ : Measure ℂ) (g : ℂ → ℂ) (C R δ : ℝ) : Prop where
  one_le : 1 ≤ C
  R_pos : 0 < R
  δ_pos : 0 < δ
  δ_le : δ ≤ 1
  separated : ∀ a ∈ zeroSet g, ∀ b ∈ zeroSet g, a ≠ b →
    δ * max (massRadius μ a) (massRadius μ b) ≤ dist a b
  dense : ∀ z, ∃ l ∈ zeroSet g, dist z l ≤ R * massRadius μ z
  le_norm : ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z (zeroSet g) / massRadius μ z)) ≤ ‖g z‖
  norm_le : ∀ z, ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z (zeroSet g) / massRadius μ z))
  le_deriv : ∀ a ∈ zeroSet g, C⁻¹ * (Real.exp (φ a) / massRadius μ a) ≤ ‖deriv g a‖
  deriv_le : ∀ a ∈ zeroSet g, ‖deriv g a‖ ≤ C * (Real.exp (φ a) / massRadius μ a)

/-- Euclidean density from density for `d_φ`. -/
private theorem exists_dist_le_of_phiDist_le {Cd : ℝ≥0} (R : ℝ) :
    ∃ R' : ℝ, 1 ≤ R' ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z w : ℂ,
      phiDist μ z w ≤ R → dist z w ≤ R' * massRadius μ z := by
  obtain ⟨A, δ, hA, hδ, -, H⟩ := phiDist_global Cd
  have hB : 1 ≤ A * (1 + max R 0) :=
    one_le_mul_of_one_le_of_one_le hA (le_add_of_nonneg_right (le_max_right _ _))
  refine ⟨(A * (1 + max R 0)) ^ δ⁻¹, Real.one_le_rpow hB (inv_nonneg.2 hδ.le),
    fun μ hμ z w h ↦ ?_⟩
  have hρ := hμ.massRadius_pos z
  have hq : 0 ≤ qdist μ z w := div_nonneg dist_nonneg hρ.le
  have h1 : (1 + qdist μ z w) ^ δ ≤ A * (1 + max R 0) :=
    (H μ hμ z w).1.trans (mul_le_mul_of_nonneg_left
      (by linarith [le_max_left R 0]) (by linarith))
  have h2 : 1 + qdist μ z w ≤ (A * (1 + max R 0)) ^ δ⁻¹ := by
    calc 1 + qdist μ z w = ((1 + qdist μ z w) ^ δ) ^ δ⁻¹ :=
          (Real.rpow_rpow_inv (by linarith) hδ.ne').symm
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1 (inv_nonneg.2 hδ.le)
  rw [← div_le_iff₀ hρ]
  change qdist μ z w ≤ _
  linarith

private theorem bddBelow_phiDist (μ : Measure ℂ) (z : ℂ) (Λ : Set ℂ) :
    BddBelow (range fun l : Λ ↦ phiDist μ z l) :=
  ⟨0, by rintro _ ⟨l, rfl⟩; exact phiDist_nonneg μ z l⟩

private theorem phiInfDist_le {μ : Measure ℂ} {Λ : Set ℂ} {l : ℂ} (hl : l ∈ Λ) (z : ℂ) :
    phiInfDist μ z Λ ≤ phiDist μ z l :=
  ciInf_le (bddBelow_phiDist μ z Λ) (⟨l, hl⟩ : Λ)

/-- The comparison `d_φ(z, Λ) ≃ d(z, Λ)/ρ(z)` for a `ρ`-dense set `Λ`. -/
private theorem exists_phiInfDist_bounds {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} {R : ℝ} (hR : 1 ≤ R) (hd : ∀ z, ∃ l ∈ Λ, dist z l ≤ R * massRadius μ z) :
    ∃ K : ℝ, 0 < K ∧ ∀ z, K⁻¹ * (infDist z Λ / massRadius μ z) ≤ phiInfDist μ z Λ ∧
      phiInfDist μ z Λ ≤ K * (infDist z Λ / massRadius μ z) := by
  obtain ⟨C₁, hC₁, H₁⟩ := lemma2_6_near Cd R
  obtain ⟨δ, hδ, -, H⟩ := lemma2_6_far Cd
  obtain ⟨C₂, hC₂, H₂⟩ := H R (by linarith)
  have : 0 < R := by linarith
  set K := max C₁ (C₂ * R)
  have hK : 0 < K := lt_max_of_lt_left hC₁
  refine ⟨K, hK, fun z ↦ ?_⟩
  have hρ := hμ.massRadius_pos z
  obtain ⟨l₀, hl₀, hd₀⟩ := hd z
  have : Nonempty Λ := ⟨⟨l₀, hl₀⟩⟩
  have hinf0 : 0 ≤ infDist z Λ / massRadius μ z := div_nonneg infDist_nonneg hρ.le
  have hinfR : infDist z Λ / massRadius μ z ≤ R := by
    rw [div_le_iff₀ hρ]
    exact (infDist_le_dist_of_mem hl₀).trans hd₀
  constructor
  · refine le_ciInf fun ⟨l, hl⟩ ↦ ?_
    have hle : infDist z Λ / massRadius μ z ≤ dist z l / massRadius μ z :=
      div_le_div_of_nonneg_right (infDist_le_dist_of_mem hl) hρ.le
    rcases le_or_gt (dist z l) (R * massRadius μ z) with h | h
    · refine le_trans ?_ (H₁ μ hμ z l h).1
      exact mul_le_mul (inv_anti₀ hC₁ (le_max_left _ _)) hle hinf0 (inv_nonneg.2 hC₁.le)
    · refine le_trans ?_ (H₂ μ hμ z l h).1
      have h1 : 1 ≤ (dist z l / massRadius μ z) ^ δ := by
        refine Real.one_le_rpow (hR.trans ?_) hδ.le
        rw [le_div_iff₀ hρ]
        exact h.le
      calc K⁻¹ * (infDist z Λ / massRadius μ z) ≤ (C₂ * R)⁻¹ * R :=
            mul_le_mul (inv_anti₀ (by positivity) (le_max_right _ _)) hinfR hinf0
              (by positivity)
        _ = C₂⁻¹ * 1 := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hC₂.le)
  · have key : ∀ l ∈ Λ, phiInfDist μ z Λ ≤ C₁ * (dist z l / massRadius μ z) := by
      intro l hl
      rcases le_or_gt (dist z l) (R * massRadius μ z) with h | h
      · exact (phiInfDist_le hl z).trans (H₁ μ hμ z l h).2
      · refine ((phiInfDist_le hl₀ z).trans (H₁ μ hμ z l₀ hd₀).2).trans ?_
        gcongr
        exact hd₀.trans h.le
    have h1 : phiInfDist μ z Λ * massRadius μ z / C₁ ≤ infDist z Λ := by
      refine (le_infDist ⟨l₀, hl₀⟩).2 fun l hl ↦ ?_
      have := key l hl
      rw [mul_div_assoc', le_div_iff₀ hρ] at this
      rwa [div_le_iff₀' hC₁]
    have h2 : phiInfDist μ z Λ ≤ C₁ * (infDist z Λ / massRadius μ z) := by
      rw [div_le_iff₀ hC₁] at h1
      rw [mul_div_assoc', le_div_iff₀ hρ, mul_comm C₁]
      exact h1
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hinf0)

/-- A multiplier has Euclidean bounds, and `|g'(λ)| ≃ e^{φ(λ)}/ρ(λ)` at its zeros. -/
theorem IsMultiplier.exists_bounds {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) : ∃ C R δ : ℝ, MultiplierBounds φ μ g C R δ := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨R, hR⟩ := hg.dense
  obtain ⟨R', hR', HR⟩ := exists_dist_le_of_phiDist_le (Cd := Cd) R
  have hd : ∀ z, ∃ l ∈ zeroSet g, dist z l ≤ R' * massRadius μ z := fun z ↦ by
    obtain ⟨l, hl, h⟩ := hR z
    exact ⟨l, hl, HR μ hμ z l h⟩
  obtain ⟨K, hK, HK⟩ := exists_phiInfDist_bounds hμ hR' hd
  obtain ⟨C, hC, hgr⟩ := hg.growth
  obtain ⟨δ, hδ, hsep⟩ := hg.separated
  set C' := max (C * K) 1
  have hC' : C * K ≤ C' := le_max_left _ _
  have : 0 < C' := lt_max_of_lt_right one_pos
  set δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have hsep' : IsRhoSeparatedWith μ δ' (zeroSet g) :=
    IsRhoSeparatedWith.mono hsep (min_le_left _ _) subset_rfl
  have hq0 : ∀ z, 0 ≤ infDist z (zeroSet g) / massRadius μ z := fun z ↦
    div_nonneg infDist_nonneg (hμ.massRadius_pos z).le
  have hlow : ∀ z,
      C'⁻¹ * (Real.exp (φ z) * (infDist z (zeroSet g) / massRadius μ z)) ≤ ‖g z‖ := by
    intro z
    have h0 := hq0 z
    refine le_trans ?_ (hgr z).1
    calc C'⁻¹ * (Real.exp (φ z) * (infDist z (zeroSet g) / massRadius μ z))
        ≤ (C * K)⁻¹ * (Real.exp (φ z) * (infDist z (zeroSet g) / massRadius μ z)) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hC') (by positivity)
      _ = C⁻¹ * (Real.exp (φ z) * (K⁻¹ * (infDist z (zeroSet g) / massRadius μ z))) := by
          rw [mul_inv]
          ring
      _ ≤ _ := by
          gcongr
          exact (HK z).1
  have hup : ∀ z,
      ‖g z‖ ≤ C' * (Real.exp (φ z) * (infDist z (zeroSet g) / massRadius μ z)) := by
    intro z
    have h0 := hq0 z
    refine (hgr z).2.trans ?_
    calc C * (Real.exp (φ z) * phiInfDist μ z (zeroSet g))
        ≤ C * (Real.exp (φ z) * (K * (infDist z (zeroSet g) / massRadius μ z))) := by
          gcongr
          exact (HK z).2
      _ = C * K * (Real.exp (φ z) * (infDist z (zeroSet g) / massRadius μ z)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC' (by positivity)
  have hM : IsMultiplierWith φ μ C' R' δ' g := ⟨hg.differentiable, hsep', hd, hlow, hup⟩
  exact ⟨C', R', δ', le_max_right _ _, by linarith, hδ', min_le_right _ _, hsep', hd, hlow, hup,
    fun a ha ↦ (hM.norm_deriv_bounds hφ hδ' ha).1,
    fun a ha ↦ (hM.norm_deriv_bounds hφ hδ' ha).2⟩

/-- The converse: the Euclidean form of Theorem 7 gives a multiplier. -/
theorem isMultiplier_of_bounds {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hsep : IsRhoSeparated μ (zeroSet g))
    (hdense : ∃ R : ℝ, ∀ z, ∃ l ∈ zeroSet g, dist z l ≤ R * massRadius μ z)
    (hgrowth : ∃ C : ℝ, 0 < C ∧ ∀ z,
      C⁻¹ * (Real.exp (φ z) * (infDist z (zeroSet g) / massRadius μ z)) ≤ ‖g z‖ ∧
        ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z (zeroSet g) / massRadius μ z))) :
    IsMultiplier φ μ g := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨R, hR⟩ := hdense
  have hR' : 1 ≤ max R 1 := le_max_right _ _
  have hd : ∀ z, ∃ l ∈ zeroSet g, dist z l ≤ max R 1 * massRadius μ z := fun z ↦ by
    obtain ⟨l, hl, h⟩ := hR z
    exact ⟨l, hl, h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (hμ.massRadius_pos z).le)⟩
  obtain ⟨K, hK, HK⟩ := exists_phiInfDist_bounds hμ hR' hd
  obtain ⟨C, hC, hgr⟩ := hgrowth
  have hq0 : ∀ z, 0 ≤ infDist z (zeroSet g) / massRadius μ z := fun z ↦
    div_nonneg infDist_nonneg (hμ.massRadius_pos z).le
  have hphi0 : ∀ z, 0 ≤ phiInfDist μ z (zeroSet g) := fun z ↦
    Real.iInf_nonneg fun l ↦ phiDist_nonneg μ z l
  refine ⟨hg, hsep, ?_, C * K, mul_pos hC hK, fun z ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨C₁, hC₁, H₁⟩ := lemma2_6_near Cd (max R 1)
    refine ⟨C₁ * max R 1, fun z ↦ ?_⟩
    obtain ⟨l, hl, h⟩ := hd z
    refine ⟨l, hl, (H₁ μ hμ z l h).2.trans ?_⟩
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hμ.massRadius_pos z)).2 h) hC₁.le
  · have := hphi0 z
    refine le_trans ?_ (hgr z).1
    have h1 : K⁻¹ * phiInfDist μ z (zeroSet g) ≤ infDist z (zeroSet g) / massRadius μ z := by
      rw [inv_mul_le_iff₀ hK]
      exact (HK z).2
    calc (C * K)⁻¹ * (Real.exp (φ z) * phiInfDist μ z (zeroSet g))
        = C⁻¹ * (Real.exp (φ z) * (K⁻¹ * phiInfDist μ z (zeroSet g))) := by
          rw [mul_inv]
          ring
      _ ≤ _ := by gcongr
  · have := hq0 z
    refine (hgr z).2.trans ?_
    have h1 : infDist z (zeroSet g) / massRadius μ z ≤ K * phiInfDist μ z (zeroSet g) := by
      rw [← inv_mul_le_iff₀ hK]
      exact (HK z).1
    calc C * (Real.exp (φ z) * (infDist z (zeroSet g) / massRadius μ z))
        ≤ C * (Real.exp (φ z) * (K * phiInfDist μ z (zeroSet g))) := by gcongr
      _ = C * K * (Real.exp (φ z) * phiInfDist μ z (zeroSet g)) := by ring

/-! ## The cells `Q_λ` -/

/-- The cell `Q_λ = {z : d_φ(z, Λ) = d_φ(z, λ)}`. -/
def cell (μ : Measure ℂ) (Λ : Set ℂ) (b : ℂ) : Set ℂ := {z | phiInfDist μ z Λ = phiDist μ z b}

/-- `z ↦ d_φ(z, Λ)` is continuous. -/
private theorem continuous_phiInfDist {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} [Nonempty Λ] : Continuous fun z ↦ phiInfDist μ z Λ := by
  have key : ∀ z w, phiInfDist μ z Λ - phiDist μ z w ≤ phiInfDist μ w Λ := by
    intro z w
    refine le_ciInf fun l ↦ ?_
    have h1 := phiInfDist_le (μ := μ) l.property z
    have h2 := phiDist_triangle μ z w l
    linarith
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  have h0 : Tendsto (fun w ↦ phiDist μ w z) (𝓝 z) (𝓝 0) := by
    have h : Continuous fun w ↦ phiDist μ w z :=
      (continuous_phiDist hμ).comp (continuous_id.prodMk continuous_const)
    simpa [phiDist_self] using h.tendsto z
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun w ↦ ?_) h0
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1 := key w z
  have h2 := key z w
  rw [phiDist_comm μ z w] at h2
  constructor <;> linarith

/-- The cells of the points of a nonempty `ρ`-separated set cover the plane. -/
private theorem iUnion_cell_eq_univ {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) (hne : Λ.Nonempty) : (⋃ b ∈ Λ, cell μ Λ b) = univ := by
  have := hne.to_subtype
  obtain ⟨l₀, hl₀⟩ := hne
  refine eq_univ_of_forall fun z ↦ ?_
  obtain ⟨R, -, HR⟩ := exists_dist_le_of_phiDist_le (Cd := Cd) (phiDist μ z l₀)
  set T := {l ∈ Λ | phiDist μ z l ≤ phiDist μ z l₀}
  have hT : T.Finite := by
    refine (finite_inter_closedBall hμ hΛ z (R * massRadius μ z)).subset fun l hl ↦ ⟨hl.1, ?_⟩
    rw [mem_closedBall, dist_comm]
    exact HR μ hμ z l hl.2
  obtain ⟨m, hm, hmin⟩ := exists_min_image T (fun l ↦ phiDist μ z l) hT ⟨l₀, hl₀, le_rfl⟩
  have hle : ∀ l ∈ Λ, phiDist μ z m ≤ phiDist μ z l := by
    intro l hl
    rcases le_total (phiDist μ z l) (phiDist μ z l₀) with h | h
    · exact hmin l ⟨hl, h⟩
    · exact hm.2.trans h
  exact mem_iUnion₂.2 ⟨m, hm.1, le_antisymm (phiInfDist_le hm.1 z)
    (le_ciInf fun l ↦ hle l l.property)⟩

/-- `D^{δ₁}(λ) ⊆ Q_λ` for a `ρ`-separated `Λ` and `δ₁` small, and these discs are disjoint. -/
private theorem exists_rhoBall_subset_cell {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ Λ.PairwiseDisjoint (fun b ↦ rhoBall μ b δ₁) ∧
      ∀ b ∈ Λ, rhoBall μ b δ₁ ⊆ cell μ Λ b := by
  obtain ⟨c₀, hc₀, hsepd⟩ := (isRhoSeparated_iff_rhoDist hμ Λ).1 hΛ
  obtain ⟨δ₀, hδ₀, hsep⟩ := hΛ
  obtain ⟨C₀, hC₀, H₀⟩ := lemma2_6_near Cd 1
  set δ₁ := min (min (δ₀ / 2) 1) (c₀ / (2 * C₀))
  have hδ₁ : 0 < δ₁ := lt_min (lt_min (half_pos hδ₀) one_pos) (by positivity)
  have hδ₁1 : δ₁ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₁2 : δ₁ ≤ δ₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hCδ : C₀ * δ₁ ≤ c₀ / 2 := by
    have h := min_le_right (min (δ₀ / 2) 1) (c₀ / (2 * C₀))
    calc C₀ * δ₁ ≤ C₀ * (c₀ / (2 * C₀)) := mul_le_mul_of_nonneg_left h hC₀.le
      _ = c₀ / 2 := by
          field_simp
  refine ⟨δ₁, hδ₁, ?_, fun b hb z hz ↦ ?_⟩
  · have h := IsRhoSeparatedWith.pairwiseDisjoint (μ := μ) (δ := δ₀) (Λ := Λ) hsep
    refine h.mono fun b ↦ ball_subset_ball ?_
    exact mul_le_mul_of_nonneg_right hδ₁2 (hμ.massRadius_pos b).le
  have hρb := hμ.massRadius_pos b
  rw [rhoBall, mem_ball, dist_comm] at hz
  have h1 : phiDist μ b z ≤ C₀ * δ₁ := by
    have h := (H₀ μ hμ b z (hz.le.trans (mul_le_mul_of_nonneg_right hδ₁1 hρb.le))).2
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC₀.le)
    exact (div_le_iff₀ hρb).2 hz.le
  have h2 : ∀ l ∈ Λ, phiDist μ z b ≤ phiDist μ z l := by
    intro l hl
    rcases eq_or_ne l b with rfl | hlb
    · exact le_rfl
    have h3 : c₀ ≤ phiDist μ b l := by
      rw [phiDist_eq_rhoDist hμ]
      exact hsepd b hb l hl hlb.symm
    have h4 := phiDist_triangle μ b z l
    rw [phiDist_comm μ z b]
    linarith
  have : Nonempty Λ := ⟨⟨b, hb⟩⟩
  exact le_antisymm (phiInfDist_le hb z) (le_ciInf fun l ↦ h2 l l.property)

/-- `|λ - λ'| ≤ C |z - λ|` for `z ∈ Q_{λ'}`, if `|z - λ'| ≤ R ρ(z)`. -/
private theorem exists_dist_le_mul_of_mem_cell {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Λ : Set ℂ) (b z : ℂ), z ∈ cell μ Λ b → dist z b ≤ R * massRadius μ z →
      ∀ l ∈ Λ, dist l b ≤ C * dist z l := by
  obtain ⟨C₁, hC₁, H₁⟩ := lemma2_6_near Cd R
  refine ⟨max R (C₁ ^ 2) + 1, by positivity, fun Λ b z hz hzb l hl ↦ ?_⟩
  have hρz := hμ.massRadius_pos z
  have key : dist z b ≤ max R (C₁ ^ 2) * dist z l := by
    rcases le_or_gt (massRadius μ z) (dist z l) with h | h
    · exact hzb.trans (mul_le_mul (le_max_left _ _) h hρz.le
        (le_max_of_le_left (by linarith)))
    · have hzl : dist z l ≤ R * massRadius μ z := h.le.trans (le_mul_of_one_le_left hρz.le hR)
      have h1 := (H₁ μ hμ z b hzb).1
      have h2 := (H₁ μ hμ z l hzl).2
      have h3 : phiDist μ z b ≤ phiDist μ z l := by
        rw [← show phiInfDist μ z Λ = phiDist μ z b from hz]
        exact phiInfDist_le hl z
      have h4 := (h1.trans h3).trans h2
      rw [inv_mul_le_iff₀ hC₁, ← mul_assoc, ← sq, mul_div_assoc',
        div_le_div_iff_of_pos_right hρz] at h4
      exact h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  have h5 := dist_triangle l z b
  rw [dist_comm l z] at h5
  linarith

/-- The properties of the cells `Q_λ` of a multiplier (Section 2.3): they cover the plane, they are
closed, `D^{δ₁}(λ) ⊆ Q_λ ⊆ D^{R₁}(λ)`, the discs `D^{δ₁}(λ)` are pairwise disjoint, the estimate
(7) `∫_{Q_λ} ρ⁻² dm ≲ 1` holds, and `|λ - λ'| ≲ |z - λ|` for `z ∈ Q_{λ'}`, `λ ≠ λ'`. -/
theorem IsMultiplier.exists_cell_bounds {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) :
    (⋃ b ∈ zeroSet g, cell μ (zeroSet g) b) = univ ∧
    (∀ b, IsClosed (cell μ (zeroSet g) b)) ∧
    ∃ δ₁ R₁ C : ℝ, 0 < δ₁ ∧ 0 < R₁ ∧ 0 < C ∧
      (zeroSet g).PairwiseDisjoint (fun b ↦ rhoBall μ b δ₁) ∧
      ∀ b ∈ zeroSet g,
        rhoBall μ b δ₁ ⊆ cell μ (zeroSet g) b ∧ cell μ (zeroSet g) b ⊆ rhoBall μ b R₁ ∧
        sigmaMeasure μ (cell μ (zeroSet g) b) ≤ ENNReal.ofReal C ∧
        ∀ z ∈ cell μ (zeroSet g) b, ∀ l ∈ zeroSet g, l ≠ b → dist l b ≤ C * dist z l := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨R, hR⟩ := hg.dense
  obtain ⟨R', hR', HR⟩ := exists_dist_le_of_phiDist_le (Cd := Cd) R
  set Λ := zeroSet g
  have hne : Λ.Nonempty := by
    obtain ⟨l, hl, -⟩ := hR 0
    exact ⟨l, hl⟩
  have hmem : ∀ b, ∀ z ∈ cell μ Λ b, phiDist μ z b ≤ R := by
    intro b z hz
    obtain ⟨l, hl, h⟩ := hR z
    rw [← show phiInfDist μ z Λ = phiDist μ z b from hz]
    exact (phiInfDist_le hl z).trans h
  have := hne.to_subtype
  refine ⟨iUnion_cell_eq_univ hμ hg.separated hne, fun b ↦ isClosed_eq (continuous_phiInfDist hμ)
    ((continuous_phiDist hμ).comp (continuous_id.prodMk continuous_const)), ?_⟩
  obtain ⟨δ₁, hδ₁, hdisj, hinner⟩ := exists_rhoBall_subset_cell hμ hg.separated
  obtain ⟨C', hC', hcmp⟩ := exists_dist_le_mul_of_mem_cell hμ hR'
  set R₁ := R' + 1
  have hR₁ : 0 < R₁ := by positivity
  obtain ⟨A, -, hσ⟩ := sigma_rhoBall_bounds Cd R₁
  refine ⟨δ₁, R₁, max C' (A * R₁ ^ 2), hδ₁, hR₁, lt_max_of_lt_left hC', hdisj, fun b hb ↦ ?_⟩
  have hρb := hμ.massRadius_pos b
  have hsub : cell μ Λ b ⊆ rhoBall μ b R₁ := by
    intro z hz
    have h := HR μ hμ b z (by rw [phiDist_comm]; exact hmem b z hz)
    rw [rhoBall, mem_ball, dist_comm]
    refine h.trans_lt (mul_lt_mul_of_pos_right ?_ hρb)
    exact lt_add_one R'
  refine ⟨hinner b hb, hsub, ?_, fun z hz l hl _ ↦ ?_⟩
  · refine (measure_mono hsub).trans ((hσ μ hμ b R₁ hR₁ le_rfl).2.trans ?_)
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · exact (hcmp Λ b z hz (HR μ hμ z b (hmem b z hz)) l hl).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

end FockTraces
