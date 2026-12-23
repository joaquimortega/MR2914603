/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Defs
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Legendre
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Sigma

/-!
# The Weierstrass `σ`-function of the lattice `√(π/2) (ℤ + iℤ)`

`σ` of `FockTraces.Defs` is the Weierstrass `σ`-function of Tau Ceti for the periods
`(i √(π/2), √(π/2))`.  The lattice is invariant under `z ↦ iz`, so the complex-linear part of the
quasi-period map vanishes and `η(l) = 2 conj l`.  Hence `|σ(z)| e^{-|z|²}` is periodic, and it is
comparable to the distance to the lattice since it is so on a fundamental square.

## Implementation notes

* The simplicity of the zeros at all the lattice points is not used: on the fundamental square the
  only zero is `0`, and `dslope σ 0` is continuous and does not vanish there since `σ'(0) = 1`.
-/

open Complex Metric Set PeriodPair
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FockTraces

/-- The side `√(π/2)` of the square lattice. -/
private def side : ℝ := Real.sqrt (Real.pi / 2)

private theorem side_pos : 0 < side := Real.sqrt_pos.2 (by positivity)

private theorem side_sq : side ^ 2 = Real.pi / 2 := Real.sq_sqrt (by positivity)

private theorem side_ne : (side : ℂ) ≠ 0 := ofReal_ne_zero.2 side_pos.ne'

/-- The periods `(i √(π/2), √(π/2))`. -/
private def sqPair : PeriodPair := Units.mk0 (side : ℂ) side_ne • UpperHalfPlane.I.periodPair

private theorem sqPair_ω₁ : sqPair.ω₁ = side * I := by
  rw [sqPair, smul_ω₁, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.coe_I]

private theorem sqPair_ω₂ : sqPair.ω₂ = side := by
  rw [sqPair, smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₂, mul_one]

private theorem mem_sqPair {z : ℂ} : z ∈ sqPair.lattice ↔ z ∈ squareLattice := by
  rw [mem_lattice, sqPair_ω₁, sqPair_ω₂]
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨b, a, ?_⟩
    unfold side
    ring
  · rintro ⟨m, n, rfl⟩
    refine ⟨n, m, ?_⟩
    unfold side
    ring

private theorem sigma_eq : sigma = sqPair.weierstrassSigma := by
  funext z
  rw [weierstrassSigma_def, sigma]
  congr 1
  have hinj : Function.Injective fun l : ↥(squareLattice \ {0}) ↦
      (⟨l, mem_sqPair.2 l.property.1⟩ : sqPair.lattice) :=
    fun a b h ↦ Subtype.ext (congrArg (fun x : sqPair.lattice ↦ (x : ℂ)) h)
  rw [← hinj.tprod_eq (f := fun l : sqPair.lattice ↦ Complex.weierstrassFactor 2 (z / l))]
  · refine tprod_congr fun l ↦ ?_
    rw [Complex.weierstrassFactor_eq_mul_exp_sum, Finset.sum_range_succ, Finset.sum_range_one]
    congr 2
    push_cast
    ring
  · intro l hl
    have h0 : (l : ℂ) ≠ 0 := by
      intro h
      exact hl (by simp [h, Complex.weierstrassFactor_zero])
    exact ⟨⟨l, mem_sqPair.1 l.property, h0⟩, rfl⟩

/-- The complex-linear part of the quasi-period map vanishes, by the invariance under `z ↦ iz`. -/
private theorem sigmaCorrection_sqPair : sqPair.sigmaCorrection = 0 := by
  have h : (Units.mk0 I I_ne_zero • sqPair).lattice = sqPair.lattice := by
    ext z
    rw [mem_lattice, mem_lattice, smul_ω₁, smul_ω₂, Units.val_mk0, sqPair_ω₁, sqPair_ω₂]
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨b, -a, ?_⟩
      push_cast
      linear_combination (-(a : ℂ) * side) * I_sq
    · rintro ⟨a, b, rfl⟩
      refine ⟨-b, a, ?_⟩
      push_cast
      linear_combination (-(b : ℂ) * side) * I_sq
  have h' := sigmaCorrection_eq_of_lattice_eq h
  rw [sigmaCorrection_smul, Units.val_mk0, inv_I, neg_sq, I_sq, neg_one_mul] at h'
  linear_combination (-(1 : ℂ) / 2) * h'

private theorem covolume_sqPair : ZLattice.covolume sqPair.lattice = Real.pi / 2 := by
  rw [sqPair.covolume_lattice, sqPair_ω₁, sqPair_ω₂, ← side_sq]
  have : (conj ((side : ℂ) * I) * side).im = -side ^ 2 := by
    simp [sq]
  rw [this, abs_neg, abs_of_nonneg (sq_nonneg _)]

private theorem quasiPeriod_sqPair (l : sqPair.lattice) :
    sqPair.quasiPeriod l = 2 * conj (l : ℂ) := by
  have h := sqPair.quasiPeriod_sub_sigmaCorrection_mul l
  rw [sigmaCorrection_sqPair, zero_mul, sub_zero, covolume_sqPair] at h
  rw [h]
  congr 1
  rw [div_div_cancel₀ Real.pi_ne_zero]
  norm_num

/-- `|σ(z)| e^{-|z|²}`. -/
private def weighted (z : ℂ) : ℝ := ‖sqPair.weierstrassSigma z‖ * Real.exp (-‖z‖ ^ 2)

private theorem weighted_add (z : ℂ) (l : sqPair.lattice) : weighted (z + l) = weighted z := by
  have hn : ‖sqPair.weierstrassSigma (z + l)‖ =
      ‖cexp (sqPair.quasiPeriod l * (z + l / 2))‖ * ‖sqPair.weierstrassSigma z‖ := by
    by_cases h : (l : ℂ) / 2 ∈ sqPair.lattice
    · rw [sqPair.weierstrassSigma_add_coe_of_div_two_mem z h, norm_mul]
    · rw [sqPair.weierstrassSigma_add_coe_of_div_two_notMem z h, norm_mul, norm_neg]
  have he : (sqPair.quasiPeriod l * (z + l / 2)).re + -‖z + l‖ ^ 2 = -‖z‖ ^ 2 := by
    rw [quasiPeriod_sqPair]
    simp only [Complex.sq_norm, normSq_apply, mul_re, mul_im, add_re, add_im, conj_re, conj_im,
      div_ofNat_re, div_ofNat_im, re_ofNat, im_ofNat]
    ring
  unfold weighted
  rw [hn, norm_exp, mul_right_comm, ← Real.exp_add, he, mul_comm]

/-- The closed fundamental square. -/
private def square : Set ℂ := {w | |w.re| ≤ side / 2 ∧ |w.im| ≤ side / 2}

private theorem isCompact_square : IsCompact square := by
  refine isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le (continuous_abs.comp continuous_re) continuous_const).inter
      (isClosed_le (continuous_abs.comp continuous_im) continuous_const)
  · refine isBounded_iff_forall_norm_le.2 ⟨side / 2 + side / 2, fun w hw ↦ ?_⟩
    exact (norm_le_abs_re_add_abs_im w).trans (add_le_add hw.1 hw.2)

private theorem abs_le_abs_sub_intCast {x s : ℝ} (hs : 0 < s) (hx : |x| ≤ s / 2) (m : ℤ) :
    |x| ≤ |x - s * m| := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  have h2 : s ≤ |s * m| := by
    rw [abs_mul, abs_of_pos hs]
    exact le_mul_of_one_le_right hs.le h1
  have h3 := abs_sub_abs_le_abs_sub (s * m) x
  rw [abs_sub_comm] at h3
  linarith

private theorem mem_squareLattice_iff {l : ℂ} :
    l ∈ squareLattice ↔ ∃ m n : ℤ, l.re = side * m ∧ l.im = side * n := by
  unfold squareLattice side
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n, by simp, by simp⟩
  · rintro ⟨m, n, h1, h2⟩
    exact ⟨m, n, Complex.ext (by simpa using h1) (by simpa using h2)⟩

private theorem norm_le_dist_of_mem_square {w l : ℂ} (hw : w ∈ square) (hl : l ∈ squareLattice) :
    ‖w‖ ≤ dist w l := by
  obtain ⟨m, n, h1, h2⟩ := mem_squareLattice_iff.1 hl
  have hr := abs_le_abs_sub_intCast side_pos hw.1 m
  have hi := abs_le_abs_sub_intCast side_pos hw.2 n
  rw [← h1, ← sub_re] at hr
  rw [← h2, ← sub_im] at hi
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply, ← sq, ← sq, ← sq, ← sq]
  exact add_le_add (sq_le_sq.2 hr) (sq_le_sq.2 hi)

private theorem zero_mem_squareLattice : (0 : ℂ) ∈ squareLattice := ⟨0, 0, by simp⟩

/-- Every point is a lattice translate of a point of the fundamental square. -/
private theorem exists_sub_mem_square (z : ℂ) : ∃ l ∈ squareLattice, z - l ∈ square := by
  have key : ∀ x : ℝ, |x - side * round (x / side)| ≤ side / 2 := by
    intro x
    have h := abs_sub_round (x / side)
    have e : x - side * round (x / side) = side * (x / side - round (x / side)) := by
      rw [mul_sub, mul_div_cancel₀ _ side_pos.ne']
    rw [e, abs_mul, abs_of_pos side_pos]
    calc side * |x / side - round (x / side)| ≤ side * (1 / 2) :=
          mul_le_mul_of_nonneg_left h side_pos.le
      _ = side / 2 := by ring
  refine ⟨⟨side * round (z.re / side), side * round (z.im / side)⟩,
    mem_squareLattice_iff.2 ⟨_, _, rfl, rfl⟩, ?_, ?_⟩
  · simpa using key z.re
  · simpa using key z.im

private theorem exists_weighted_bounds_square :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ square, C⁻¹ * ‖w‖ ≤ weighted w ∧ weighted w ≤ C * ‖w‖ := by
  set h : ℂ → ℂ := dslope sqPair.weierstrassSigma 0 with hdef
  have hd := sqPair.differentiable_weierstrassSigma
  have h0 : sqPair.weierstrassSigma 0 = 0 := sqPair.weierstrassSigma_zero
  have hmul : ∀ w, sqPair.weierstrassSigma w = w * h w := by
    intro w
    have := sub_smul_dslope sqPair.weierstrassSigma 0 w
    rw [sub_zero, h0, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hcont : Continuous h := by
    refine continuous_iff_continuousAt.2 fun w ↦ ?_
    rcases eq_or_ne w 0 with rfl | hw
    · exact continuousAt_dslope_same.2 (hd 0)
    · exact (continuousAt_dslope_of_ne hw).2 (hd w).continuousAt
  have hne : ∀ w ∈ square, h w ≠ 0 := by
    intro w hw hh
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [hdef, dslope_same, sqPair.deriv_weierstrassSigma_zero] at hh
      exact one_ne_zero hh
    have hl : w ∈ squareLattice := by
      rw [← mem_sqPair, ← sqPair.weierstrassSigma_eq_zero_iff, hmul, hh, mul_zero]
    have := norm_le_dist_of_mem_square hw hl
    rw [dist_self] at this
    exact hw0 (norm_le_zero_iff.1 this)
  set F : ℂ → ℝ := fun w ↦ ‖h w‖ * Real.exp (-‖w‖ ^ 2) with hF
  have hFc : Continuous F := by fun_prop
  have hS0 : square.Nonempty := ⟨0, by simp [square, side_pos.le, div_nonneg]⟩
  obtain ⟨a, ha, hmin⟩ := isCompact_square.exists_isMinOn hS0 hFc.continuousOn
  obtain ⟨b, -, hmax⟩ := isCompact_square.exists_isMaxOn hS0 hFc.continuousOn
  have hFa : 0 < F a := mul_pos (norm_pos_iff.2 (hne a ha)) (Real.exp_pos _)
  set C := max (F b) (F a)⁻¹
  have hC : 0 < C := lt_max_of_lt_right (inv_pos.2 hFa)
  refine ⟨C, hC, fun w hw ↦ ?_⟩
  have e : weighted w = F w * ‖w‖ := by
    rw [weighted, hmul, norm_mul, hF]
    ring
  rw [e]
  have h1 : C⁻¹ ≤ F w := (inv_le_of_inv_le₀ hFa (le_max_right _ _)).trans (hmin hw)
  have h2 : F w ≤ C := (show F w ≤ F b from hmax hw).trans (le_max_left _ _)
  exact ⟨mul_le_mul_of_nonneg_right h1 (norm_nonneg _),
    mul_le_mul_of_nonneg_right h2 (norm_nonneg _)⟩

/-- `Z(σ) = √(π/2) (ℤ + iℤ)`. -/
theorem zeroSet_sigma : zeroSet sigma = squareLattice := by
  ext z
  rw [zeroSet, mem_ofPred_eq, sigma_eq, sqPair.weierstrassSigma_eq_zero_iff, mem_sqPair]

/-- The function `σ` is of the type `τ`: its zeros are separated and relatively dense, and
`|σ(z)| ≃ e^{|z|²} d(z, Λ)`. -/
theorem isSigmaType_sigma_square : IsSigmaType sigma := by
  refine ⟨?_, ⟨side, side_pos, ?_⟩, ⟨side / 2 + side / 2, fun z ↦ ?_⟩, ?_⟩
  · rw [sigma_eq]
    exact sqPair.differentiable_weierstrassSigma
  · rw [zeroSet_sigma]
    intro a ha b hb hab
    obtain ⟨m, n, h1, h2⟩ := mem_squareLattice_iff.1 ha
    obtain ⟨m', n', h1', h2'⟩ := mem_squareLattice_iff.1 hb
    have key : ∀ k k' : ℤ, k ≠ k' → side ≤ |side * k - side * k'| := by
      intro k k' hk
      have : (1 : ℝ) ≤ |(k : ℝ) - k'| := by
        rw [← Int.cast_sub, ← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hk)
      rw [← mul_sub, abs_mul, abs_of_pos side_pos]
      exact le_mul_of_one_le_right side_pos.le this
    rw [dist_eq_norm]
    by_cases hm : m = m'
    · have hn : n ≠ n' := by
        rintro rfl
        exact hab (Complex.ext (by rw [h1, h1', hm]) (by rw [h2, h2']))
      refine (key n n' hn).trans ?_
      rw [← h2, ← h2', ← sub_im]
      exact abs_im_le_norm _
    · refine (key m m' hm).trans ?_
      rw [← h1, ← h1', ← sub_re]
      exact abs_re_le_norm _
  · rw [zeroSet_sigma]
    obtain ⟨l, hl, hw⟩ := exists_sub_mem_square z
    refine ⟨l, hl, ?_⟩
    rw [dist_eq_norm]
    exact (norm_le_abs_re_add_abs_im _).trans (add_le_add hw.1 hw.2)
  · obtain ⟨C, hC, H⟩ := exists_weighted_bounds_square
    refine ⟨C, hC, fun z ↦ ?_⟩
    rw [zeroSet_sigma]
    obtain ⟨l, hl, hw⟩ := exists_sub_mem_square z
    have hper : weighted z = weighted (z - l) := by
      have := weighted_add (z - l) ⟨l, mem_sqPair.2 hl⟩
      rwa [sub_add_cancel] at this
    have hdist : infDist z squareLattice = ‖z - l‖ := by
      refine le_antisymm ((infDist_le_dist_of_mem hl).trans_eq (dist_eq_norm _ _)) ?_
      refine (le_infDist ⟨0, zero_mem_squareLattice⟩).2 fun l' hl' ↦ ?_
      have hsub : l' - l ∈ squareLattice := by
        rw [← mem_sqPair] at hl hl' ⊢
        exact sub_mem hl' hl
      refine (norm_le_dist_of_mem_square hw hsub).trans_eq ?_
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      ring
    have hz : ‖sigma z‖ = Real.exp (‖z‖ ^ 2) * weighted z := by
      rw [weighted, sigma_eq, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        mul_one]
    obtain ⟨h1, h2⟩ := H _ hw
    rw [hz, hper, hdist, mul_left_comm, mul_left_comm C]
    exact ⟨mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le,
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le⟩

end FockTraces
