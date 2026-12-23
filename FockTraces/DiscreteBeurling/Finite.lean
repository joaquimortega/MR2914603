/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Beurling
public import AnalysisToolkit.Complex.LocalEstimates
public import MarcoMassanedaOrtega.Separated

/-!
# The discrete Beurling–Ahlfors transform of finitely supported sequences

The bound of Theorem 15 for the sums over a finite subset `s` of `Λ`, with a constant that does not
depend on `s`.

## Implementation notes

The paper evaluates `T f` at the points of `Λ` and estimates the two parts of (21).  Here `T f`,
where `f = ∑_{λ ∈ s} d_λ |D_λ|⁻¹ 1_{D_λ}` and `D_λ = D^{δ₁}(λ)`, is averaged over `D_b`: this
avoids point values of an `L²` function.  The part of `f` supported away from `D_b` gives exactly
the sum `∑_{λ ≠ b} d_λ / (b - λ)²`, by the mean value property in both variables; no Fubini
argument is needed, since `f` is a finite sum.  The part of `f` on `D_b` is controlled by the
`L²` bound of `T`, and the rest of `T f` by the weighted bound, since the discs `D_λ` are disjoint.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- Two positive numbers which are comparable with constant `2` have comparable powers. -/
theorem rpow_le_two_rpow_abs_mul_rpow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h₁ : x ≤ 2 * y)
    (h₂ : y ≤ 2 * x) (a : ℝ) : x ^ a ≤ 2 ^ |a| * y ^ a := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, ← Real.mul_rpow zero_le_two hy.le]
    exact Real.rpow_le_rpow hx.le h₁ ha
  · have h3 : y / 2 ≤ x := by linarith
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h3 ha).trans_eq ?_
    rw [abs_of_nonpos ha, Real.div_rpow hy.le zero_le_two, Real.rpow_neg zero_le_two,
      div_eq_inv_mul]

/-- A `ρ`-separated set is separated with a constant at most `1`. -/
theorem exists_isRhoSeparatedWith_le_one {μ : Measure ℂ} {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ IsRhoSeparatedWith μ δ Λ := by
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  exact ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _,
    IsRhoSeparatedWith.mono (δ := δ) hsep (min_le_left δ 1) Subset.rfl⟩

/-- `ρ` is comparable to `ρ(b)` on `D^δ(b)`, `δ ≤ 1/4`. -/
theorem massRadius_comparable_of_mem_ball (μ : Measure ℂ) {b z : ℂ} {δ : ℝ} (hδ : δ ≤ 1 / 4)
    (hz : z ∈ ball b (δ * massRadius μ b)) :
    massRadius μ z ≤ 2 * massRadius μ b ∧ massRadius μ b ≤ 2 * massRadius μ z := by
  have h0 := massRadius_nonneg μ b
  have h1 : dist z b ≤ massRadius μ b / 4 := by
    refine (mem_ball.1 hz).le.trans ?_
    nlinarith
  have h2 := massRadius_le_add_dist μ z b
  have h3 := massRadius_le_add_dist μ b z
  rw [dist_comm b z] at h3
  constructor <;> linarith

/-- The mean value of `(ζ - ·)⁻²` over a disc which does not contain `ζ` in its closure. -/
private theorem setIntegral_ball_one_div_sub_sq {ζ a : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ζ ∉ closedBall a r) :
    ∫ y in ball a r, 1 / (ζ - y) ^ 2 = (Real.pi * r ^ 2 : ℝ) • (1 / (ζ - a) ^ 2) := by
  have hd : DifferentiableOn ℂ (fun y : ℂ ↦ 1 / (ζ - y) ^ 2) (closedBall a r) := by
    intro y hy
    have h0 : ζ - y ≠ 0 := sub_ne_zero.2 fun e ↦ h (e ▸ hy)
    have h1 : DifferentiableAt ℂ (fun y : ℂ ↦ (ζ - y) ^ 2) y := by fun_prop
    exact ((differentiableAt_const (1 : ℂ)).div h1 (pow_ne_zero 2 h0)).differentiableWithinAt
  exact DiffContOnCl.setIntegral_ball (hd.diffContOnCl_ball Subset.rfl) hr

/-- The mean value of `(· - a)⁻²` over a disc which does not contain `a` in its closure. -/
private theorem setIntegral_ball_one_div_sub_sq' {a b : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : a ∉ closedBall b r) :
    ∫ ζ in ball b r, 1 / (ζ - a) ^ 2 = (Real.pi * r ^ 2 : ℝ) • (1 / (b - a) ^ 2) := by
  have h' : ∀ z : ℂ, (z - a) ^ 2 = (a - z) ^ 2 := fun z ↦ by ring
  simp only [h']
  exact setIntegral_ball_one_div_sub_sq hr h

/-- An operator with the kernel `(x - y)⁻²`, applied to a multiple of the indicator of a disc,
away from the closed disc. -/
private theorem ae_apply_indicatorConstLp_ball
    {T : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ)} {C : ℝ≥0} {δ : ℝ}
    (hT : TauCeti.HasStandardKernel T (fun x y ↦ 1 / (x - y) ^ 2) C δ) (a : ℂ) {r : ℝ}
    (hr : 0 ≤ r) (c : ℂ) :
    ∀ᵐ ζ, ζ ∉ closedBall a r →
      T (indicatorConstLp 2 (μ := volume) (s := ball a r) measurableSet_ball
        measure_ball_lt_top.ne c) ζ = c * (Real.pi * r ^ 2 : ℝ) / (ζ - a) ^ 2 := by
  set f := indicatorConstLp 2 (μ := volume) (s := ball a r) measurableSet_ball
    measure_ball_lt_top.ne c
  have hae : (f : ℂ → ℂ) =ᵐ[volume] (ball a r).indicator fun _ ↦ c := indicatorConstLp_coeFn
  have h0 : ∀ᵐ x, x ∉ closedBall a r → f x = 0 := by
    filter_upwards [hae] with x hx hxa
    rw [hx, indicator_of_notMem fun h ↦ hxa (ball_subset_closedBall h)]
  filter_upwards [hT.ae_apply_eq_integral f _ (isCompact_closedBall a r) h0] with ζ hζ hζa
  have h1 : (fun y ↦ (1 / (ζ - y) ^ 2) • f y) =ᵐ[volume]
      (ball a r).indicator fun y ↦ c * (1 / (ζ - y) ^ 2) := by
    filter_upwards [hae] with y hy
    by_cases hya : y ∈ ball a r
    · rw [hy, indicator_of_mem hya, indicator_of_mem hya, smul_eq_mul, mul_comm]
    · rw [hy, indicator_of_notMem hya, indicator_of_notMem hya, smul_zero]
  rw [hζ hζa, integral_congr_ae h1, integral_indicator measurableSet_ball, integral_const_mul,
    setIntegral_ball_one_div_sub_sq hr hζa, real_smul]
  ring

/-- The integral of `‖T g‖` over a disc, by the Cauchy–Schwarz inequality. -/
private theorem lintegral_ball_enorm_apply_le
    (T : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ))
    (g : Lp ℂ 2 (volume : Measure ℂ)) (b : ℂ) (r : ℝ) :
    ∫⁻ z in ball b r, ‖T g z‖ₑ ≤ ‖T‖ₑ * ‖g‖ₑ * volume (ball b r) ^ (1 / 2 : ℝ) := by
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (ball b r))
    (p := 1) (q := 2) one_le_two (Lp.aestronglyMeasurable (T g)).restrict
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (T g)).restrict,
    Measure.restrict_apply_univ] at h1
  have h2 : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = 1 / 2 := by norm_num
  rw [h2] at h1
  refine h1.trans ?_
  gcongr
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  rw [← Lp.eNorm_def]
  exact T.le_opENorm g

/-- The norm in `L²` of the normalized indicator of a disc. -/
private theorem enorm_indicatorConstLp_ball (a : ℂ) {r : ℝ} (hr : 0 < r) (c : ℂ) :
    ‖indicatorConstLp 2 (μ := volume) (s := ball a r) measurableSet_ball
        measure_ball_lt_top.ne c‖ₑ * volume (ball a r) ^ (1 / 2 : ℝ) =
      ‖c‖ₑ * volume (ball a r : Set ℂ) := by
  have hv0 : volume (ball a r) ≠ 0 := (measure_ball_pos volume a hr).ne'
  have hvt : volume (ball a r) ≠ ∞ := measure_ball_lt_top.ne
  rw [Lp.eNorm_def, eLpNorm_congr_ae indicatorConstLp_coeFn,
    eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top,
    mul_assoc, ENNReal.toReal_ofNat, ← ENNReal.rpow_add _ _ hv0 hvt]
  norm_num

/-- Jensen's inequality for the lower integral over a set of finite positive measure. -/
private theorem rpow_setLIntegral_le {s : Set ℂ} {g : ℂ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict s)) {p : ℝ} (hp : 1 < p) :
    (∫⁻ z in s, g z) ^ p ≤ volume s ^ (p - 1) * ∫⁻ z in s, g z ^ p := by
  have hp0 : 0 < p := by linarith
  have hpq := Real.HolderConjugate.conjExponent hp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict s) hpq hg
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
    Measure.restrict_apply_univ] at h
  refine (ENNReal.rpow_le_rpow h hp0.le).trans_eq ?_
  have h1 : 1 / Real.conjExponent p * p = p - 1 := by
    rw [Real.conjExponent]
    field_simp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, h1, mul_comm]

/-- The discs `D^δ(λ)`, `λ ∈ Λ`, `4δ ≤ δ₀`, have pairwise disjoint closures. -/
private theorem notMem_closedBall_of_mem_closedBall {μ : Measure ℂ} {Λ : Set ℂ} {δ₀ δ₁ : ℝ}
    (hρ : ∀ z, 0 < massRadius μ z) (hδ₀ : 0 < δ₀)
    (hsep : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ₀ * max (massRadius μ a) (massRadius μ b) ≤ dist a b)
    (hδ : 4 * δ₁ ≤ δ₀) :
    ∀ b ∈ Λ, ∀ l ∈ Λ, b ≠ l → ∀ ζ ∈ closedBall b (δ₁ * massRadius μ b),
      ζ ∉ closedBall l (δ₁ * massRadius μ l) := by
  intro b hb l hl hbl ζ hζb hζl
  have h1 := hsep b hb l hl hbl
  have h2 := dist_triangle_left b l ζ
  rw [mem_closedBall] at hζb hζl
  have h3 : δ₀ * massRadius μ b ≤ δ₀ * max (massRadius μ b) (massRadius μ l) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hδ₀.le
  have h4 : δ₀ * massRadius μ l ≤ δ₀ * max (massRadius μ b) (massRadius μ l) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hδ₀.le
  have h5 := mul_pos hδ₀ (hρ b)
  have h6 := mul_le_mul_of_nonneg_right hδ (hρ b).le
  have h7 := mul_le_mul_of_nonneg_right hδ (hρ l).le
  linarith

/-- The function `∑_{λ ∈ s} d_λ |D_λ|⁻¹ 1_{D_λ}`, `D_λ = D^δ(λ)`, as an element of `L²`. -/
private def testFunction (μ : Measure ℂ) (δ : ℝ) (s : Finset ℂ) (d : ℂ → ℂ) :
    Lp ℂ 2 (volume : Measure ℂ) :=
  ∑ l ∈ s, indicatorConstLp 2 (μ := volume) (s := ball l (δ * massRadius μ l))
    measurableSet_ball measure_ball_lt_top.ne
    (d l / (Real.pi * (δ * massRadius μ l) ^ 2 : ℝ))

/-- The pointwise values of `testFunction`. -/
private theorem testFunction_ae (μ : Measure ℂ) (δ : ℝ) (s : Finset ℂ) (d : ℂ → ℂ) :
    ∀ᵐ z, testFunction μ δ s d z = ∑ l ∈ s, (ball l (δ * massRadius μ l)).indicator
      (fun _ ↦ d l / (Real.pi * (δ * massRadius μ l) ^ 2 : ℝ)) z := by
  set F : ℂ → Lp ℂ 2 (volume : Measure ℂ) := fun l ↦ indicatorConstLp 2 (μ := volume)
    (s := ball l (δ * massRadius μ l)) measurableSet_ball measure_ball_lt_top.ne
    (d l / (Real.pi * (δ * massRadius μ l) ^ 2 : ℝ))
  have h1 : ∀ᵐ z, ∀ l ∈ s, F l z = (ball l (δ * massRadius μ l)).indicator
      (fun _ ↦ d l / (Real.pi * (δ * massRadius μ l) ^ 2 : ℝ)) z :=
    (ae_ball_iff s.countable_toSet).2 fun l _ ↦ indicatorConstLp_coeFn
  filter_upwards [Lp.coeFn_finsetSum s F, h1] with z hz hz'
  change (∑ l ∈ s, F l : Lp ℂ 2 (volume : Measure ℂ)) z = _
  rw [hz, Finset.sum_apply]
  exact Finset.sum_congr rfl hz'

/-- `testFunction` vanishes outside a compact set. -/
private theorem testFunction_boundedSupport {μ : Measure ℂ} {δ : ℝ} (hρ : ∀ z, 0 < massRadius μ z)
    (hδ : 0 < δ) (s : Finset ℂ) (d : ℂ → ℂ) :
    ∃ R : ℝ, ∀ᵐ z, R < ‖z‖ → testFunction μ δ s d z = 0 := by
  have hr (l : ℂ) : 0 < δ * massRadius μ l := mul_pos hδ (hρ l)
  refine ⟨∑ l ∈ s, (‖l‖ + δ * massRadius μ l), ?_⟩
  filter_upwards [testFunction_ae μ δ s d] with z hz hzR
  rw [hz]
  refine Finset.sum_eq_zero fun l hl ↦ indicator_of_notMem (fun hzl ↦ ?_) _
  have h1 : ‖l‖ + δ * massRadius μ l ≤ ∑ l ∈ s, (‖l‖ + δ * massRadius μ l) :=
    Finset.single_le_sum (f := fun l ↦ ‖l‖ + δ * massRadius μ l)
      (fun k _ ↦ add_nonneg (norm_nonneg _) (hr k).le) hl
  rw [mem_ball, dist_eq_norm] at hzl
  have h2 := norm_le_norm_add_norm_sub' z l
  linarith

/-- The `p`-th power of a sum of indicators, of which at most one does not vanish at `z`. -/
private theorem enorm_sum_indicator_rpow_le {s : Finset ℂ} {B : ℂ → Set ℂ} (a : ℂ → ℂ) {p : ℝ}
    (hp : 0 < p) (z : ℂ) (hdisj : ∀ k ∈ s, ∀ l ∈ s, l ≠ k → z ∈ B k → z ∉ B l) :
    ‖∑ l ∈ s, (B l).indicator (fun _ ↦ a l) z‖ₑ ^ p ≤
      ∑ l ∈ s, (B l).indicator (fun _ ↦ ‖a l‖ₑ ^ p) z := by
  by_cases h : ∃ k ∈ s, z ∈ B k
  · obtain ⟨k, hk, hzk⟩ := h
    rw [Finset.sum_eq_single_of_mem k hk, indicator_of_mem hzk]
    · refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) hk)
      rw [indicator_of_mem hzk]
    · exact fun l hl hlk ↦ indicator_of_notMem (hdisj k hk l hl hlk hzk) _
  · push Not at h
    rw [Finset.sum_eq_zero fun l hl ↦ indicator_of_notMem (h l hl) _, eNorm_zero,
      ENNReal.zero_rpow_of_pos hp]
    exact zero_le

/-- The contribution of one disc to the weighted `L^p` norm of `testFunction`. -/
private theorem rpow_enorm_mul_setLIntegral_le {μ : Measure ℂ} {δ₁ p : ℝ}
    (hρ : ∀ z, 0 < massRadius μ z) (hδ₁ : 0 < δ₁) (hδ₁4 : δ₁ ≤ 1 / 4) (hp0 : 0 < p) (l c : ℂ) :
    ‖c / (Real.pi * (δ₁ * massRadius μ l) ^ 2 : ℝ)‖ₑ ^ p *
        (∫⁻ z in ball l (δ₁ * massRadius μ l), ENNReal.ofReal (massRadius μ z ^ (p - 2))) ≤
      ENNReal.ofReal (2 ^ |p - 2| * (Real.pi * δ₁ ^ 2) ^ (1 - p)) *
        ENNReal.ofReal ((‖c‖ / massRadius μ l) ^ p) := by
  have hρl := hρ l
  set r : ℝ := δ₁ * massRadius μ l with hr
  have hr0 : 0 < r := mul_pos hδ₁ hρl
  set K : ℝ := 2 ^ |p - 2|
  set V : ℝ := Real.pi * δ₁ ^ 2 with hVdef
  have hV : 0 < V := by positivity
  set a : ℂ := c / (Real.pi * r ^ 2 : ℝ) with ha
  have h2 : ∫⁻ z in ball l r, ENNReal.ofReal (massRadius μ z ^ (p - 2)) ≤
      ENNReal.ofReal (K * massRadius μ l ^ (p - 2)) * volume (ball l r) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
    have h3 := massRadius_comparable_of_mem_ball μ hδ₁4 hz
    exact rpow_le_two_rpow_abs_mul_rpow (hρ z) hρl h3.1 h3.2 _
  refine (mul_le_mul_right h2 _).trans_eq ?_
  have har : ‖a‖ = ‖c‖ / massRadius μ l / (V * massRadius μ l) := by
    rw [ha]
    simp only [norm_div, norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity), hr, hVdef]
    field_simp
  have h4 : ‖a‖ ^ p * (K * massRadius μ l ^ (p - 2) * (Real.pi * r ^ 2)) =
      K * V ^ (1 - p) * (‖c‖ / massRadius μ l) ^ p := by
    have h5 : Real.pi * r ^ 2 = V * massRadius μ l ^ 2 := by
      simp only [hr, hVdef]
      ring
    rw [har, h5, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow hV.le hρl.le, Real.rpow_sub hρl, Real.rpow_sub hV, Real.rpow_one,
      Real.rpow_two]
    have := Real.rpow_pos_of_pos hρl p
    have := Real.rpow_pos_of_pos hV p
    field_simp
  rw [volume_ball_eq_ofReal l hr0.le, ← ofReal_norm a,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), h4,
    ← ENNReal.ofReal_mul (by positivity)]

/-- The weighted `L^p` norm of `testFunction`. -/
private theorem lintegral_testFunction_le {μ : Measure ℂ} {Λ : Set ℂ} {δ₁ p : ℝ}
    (hρ : ∀ z, 0 < massRadius μ z) (hδ₁ : 0 < δ₁) (hδ₁4 : δ₁ ≤ 1 / 4) (hp0 : 0 < p)
    (hfar : ∀ b ∈ Λ, ∀ l ∈ Λ, b ≠ l → ∀ ζ ∈ closedBall b (δ₁ * massRadius μ b),
      ζ ∉ closedBall l (δ₁ * massRadius μ l))
    {s : Finset ℂ} (hs : ↑s ⊆ Λ) (d : ℂ → ℂ) :
    ∫⁻ z, ‖testFunction μ δ₁ s d z‖ₑ ^ p * ENNReal.ofReal (massRadius μ z ^ (p - 2)) ≤
      ENNReal.ofReal (2 ^ |p - 2| * (Real.pi * δ₁ ^ 2) ^ (1 - p)) *
        ∑ l ∈ s, ENNReal.ofReal ((‖d l‖ / massRadius μ l) ^ p) := by
  set r : ℂ → ℝ := fun l ↦ δ₁ * massRadius μ l
  set a : ℂ → ℂ := fun l ↦ d l / (Real.pi * r l ^ 2 : ℝ)
  set w : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (massRadius μ z ^ (p - 2))
  have hwm : Measurable w :=
    ((continuous_massRadius_any μ).measurable.pow_const _).ennreal_ofReal
  have h1 : ∫⁻ z, ‖testFunction μ δ₁ s d z‖ₑ ^ p * w z ≤
      ∫⁻ z, ∑ l ∈ s, (ball l (r l)).indicator (fun z ↦ ‖a l‖ₑ ^ p * w z) z := by
    refine lintegral_mono_ae ?_
    filter_upwards [testFunction_ae μ δ₁ s d] with z hz
    rw [hz]
    have hone := enorm_sum_indicator_rpow_le (s := s) (B := fun l ↦ ball l (r l)) a hp0 z
      fun k hk l hl hlk hzk hzl ↦ hfar k (hs hk) l (hs hl) hlk.symm z
        (ball_subset_closedBall hzk) (ball_subset_closedBall hzl)
    refine (mul_le_mul_left hone _).trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases h : z ∈ ball l (r l) <;> simp [h]
  refine h1.trans ?_
  rw [lintegral_finsetSum s fun l _ ↦ ((hwm.const_mul _).indicator measurableSet_ball),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [lintegral_indicator measurableSet_ball, lintegral_const_mul _ hwm]
  exact rpow_enorm_mul_setLIntegral_le hρ hδ₁ hδ₁4 hp0 l (d l)

/-- The mean value over `D_b` of `T f`, for `f` supported away from `D_b`, is the sum of (18). -/
private theorem setIntegral_ball_apply_testFunction
    {T : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ)} {C : ℝ≥0} {δ : ℝ}
    (hT : TauCeti.HasStandardKernel T (fun x y ↦ 1 / (x - y) ^ 2) C δ) {μ : Measure ℂ}
    {δ₁ : ℝ} (hρ : ∀ z, 0 < massRadius μ z) (hδ₁ : 0 < δ₁) (s : Finset ℂ) (d : ℂ → ℂ) {b : ℂ}
    (hfar : ∀ l ∈ s, ∀ ζ ∈ closedBall b (δ₁ * massRadius μ b),
      ζ ∉ closedBall l (δ₁ * massRadius μ l)) :
    ∫ ζ in ball b (δ₁ * massRadius μ b), T (testFunction μ δ₁ s d) ζ =
      (Real.pi * (δ₁ * massRadius μ b) ^ 2 : ℝ) • ∑ l ∈ s, d l / (b - l) ^ 2 := by
  set r : ℂ → ℝ := fun l ↦ δ₁ * massRadius μ l
  have hr (l : ℂ) : 0 < r l := mul_pos hδ₁ (hρ l)
  set a : ℂ → ℂ := fun l ↦ d l / (Real.pi * r l ^ 2 : ℝ) with hadef
  set F : ℂ → Lp ℂ 2 (volume : Measure ℂ) := fun l ↦ indicatorConstLp 2 (μ := volume)
    (s := ball l (r l)) measurableSet_ball measure_ball_lt_top.ne (a l)
  change ∫ ζ in ball b (r b), T (∑ l ∈ s, F l) ζ = _
  set D := ball b (r b)
  have hae : ∀ᵐ ζ, ζ ∈ D → T (∑ l ∈ s, F l) ζ = ∑ l ∈ s, d l * (1 / (ζ - l) ^ 2) := by
    have h1 : ∀ᵐ ζ, ∀ l ∈ s, ζ ∉ closedBall l (r l) →
        T (F l) ζ = a l * (Real.pi * r l ^ 2 : ℝ) / (ζ - l) ^ 2 :=
      (ae_ball_iff s.countable_toSet).2 fun l _ ↦
        ae_apply_indicatorConstLp_ball hT l (hr l).le (a l)
    rw [map_sum]
    filter_upwards [h1, Lp.coeFn_finsetSum s fun l ↦ T (F l)] with ζ h1ζ h4 hζ
    rw [h4, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [h1ζ l hl (hfar l hl ζ (ball_subset_closedBall hζ)), hadef]
    have : ((Real.pi * r l ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have := hr l
      exact ofReal_ne_zero.2 (by positivity)
    rw [div_mul_cancel₀ _ this, mul_one_div]
  have hint : ∀ l ∈ s, IntegrableOn (fun ζ : ℂ ↦ d l * (1 / (ζ - l) ^ 2)) D := by
    intro l hl
    refine (ContinuousOn.integrableOn_compact (isCompact_closedBall b (r b))
      ?_).mono_set ball_subset_closedBall
    intro ζ hζ
    have h0 : ζ - l ≠ 0 := by
      refine sub_ne_zero.2 fun h ↦ ?_
      exact hfar l hl ζ hζ (by rw [h]; exact mem_closedBall_self (hr l).le)
    exact (continuousAt_const.mul (continuousAt_const.div
      ((continuousAt_id.sub continuousAt_const).pow 2)
      (pow_ne_zero 2 h0))).continuousWithinAt
  rw [setIntegral_congr_ae measurableSet_ball hae, integral_finsetSum _ hint, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have h1 : l ∉ closedBall b (r b) := fun h ↦ hfar l hl l h (mem_closedBall_self (hr l).le)
  rw [integral_const_mul, setIntegral_ball_one_div_sub_sq' (hr b).le h1, real_smul, real_smul]
  ring

/-- The local part: the integral over `D_b` of `‖T g‖`, where `g` is the term of `b` in
`testFunction`. -/
private theorem setLIntegral_enorm_apply_term_le
    (T : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ)) {μ : Measure ℂ}
    {δ₁ : ℝ} (hρ : ∀ z, 0 < massRadius μ z) (hδ₁ : 0 < δ₁) (d : ℂ → ℂ) (b : ℂ) :
    ∫⁻ z in ball b (δ₁ * massRadius μ b), ‖T (testFunction μ δ₁ {b} d) z‖ₑ ≤
      ‖T‖ₑ * ‖d b‖ₑ := by
  have hr : 0 < δ₁ * massRadius μ b := mul_pos hδ₁ (hρ b)
  rw [testFunction, Finset.sum_singleton]
  refine (lintegral_ball_enorm_apply_le T _ b _).trans ?_
  rw [mul_assoc]
  gcongr
  refine (enorm_indicatorConstLp_ball b hr _).trans_le ?_
  have hpos : 0 < Real.pi * (δ₁ * massRadius μ b) ^ 2 := by positivity
  rw [volume_ball_eq_ofReal b hr.le, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  simp only [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  exact div_mul_cancel₀ _ hpos.ne'

/-- Jensen's inequality on the disc `D_b`, with the weights `ρ(b)` and `ρ^{p-2}`. -/
private theorem rpow_average_ball_le {μ : Measure ℂ} {δ₁ p : ℝ} (hρ : ∀ z, 0 < massRadius μ z)
    (hδ₁ : 0 < δ₁) (hδ₁4 : δ₁ ≤ 1 / 4) (hp : 1 < p) {b : ℂ} {g : ℂ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (ball b (δ₁ * massRadius μ b)))) :
    (ENNReal.ofReal (massRadius μ b) *
        (ENNReal.ofReal (Real.pi * (δ₁ * massRadius μ b) ^ 2))⁻¹ *
        ∫⁻ z in ball b (δ₁ * massRadius μ b), g z) ^ p ≤
      ENNReal.ofReal (2 ^ |p - 2| * (Real.pi * δ₁ ^ 2)⁻¹) *
        ∫⁻ z in ball b (δ₁ * massRadius μ b),
          g z ^ p * ENNReal.ofReal (massRadius μ z ^ (p - 2)) := by
  have hp0 : 0 < p := by linarith
  have hρb := hρ b
  set r : ℝ := δ₁ * massRadius μ b with hr
  have hr0 : 0 < r := mul_pos hδ₁ hρb
  set K : ℝ := 2 ^ |p - 2|
  set V : ℝ := Real.pi * δ₁ ^ 2 with hVdef
  have hV : 0 < V := by positivity
  set W := ENNReal.ofReal (Real.pi * r ^ 2)
  have hW0 : W ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hWt : W ≠ ∞ := ENNReal.ofReal_ne_top
  have hDW : volume (ball b r) = W := volume_ball_eq_ofReal b hr0.le
  set R := ENNReal.ofReal (massRadius μ b)
  have h1 : (R * W⁻¹ * ∫⁻ z in ball b r, g z) ^ p ≤
      (R * W⁻¹) ^ p * (W ^ (p - 1) * ∫⁻ z in ball b r, g z ^ p) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← hDW]
    gcongr
    exact rpow_setLIntegral_le hg hp
  have h2 : (R * W⁻¹) ^ p * W ^ (p - 1) = R ^ p * W⁻¹ := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.inv_rpow, mul_assoc,
      ENNReal.rpow_sub _ _ hW0 hWt, ENNReal.rpow_one, div_eq_mul_inv, ← mul_assoc (W ^ p)⁻¹,
      ENNReal.inv_mul_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.2 hW0) hWt).ne'
        (ENNReal.rpow_ne_top_of_nonneg hp0.le hWt), one_mul]
  rw [← mul_assoc, h2] at h1
  refine h1.trans ?_
  have h3 : R ^ p * W⁻¹ = ENNReal.ofReal (V⁻¹ * massRadius μ b ^ (p - 2)) := by
    have h4 : V⁻¹ * massRadius μ b ^ (p - 2) = massRadius μ b ^ p * (Real.pi * r ^ 2)⁻¹ := by
      have h5 : Real.pi * r ^ 2 = V * massRadius μ b ^ 2 := by
        simp only [hr, hVdef]
        ring
      rw [h5, Real.rpow_sub hρb, Real.rpow_two]
      field_simp
    rw [h4, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg hρb.le hp0.le]
  rw [h3, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
  have h6 := massRadius_comparable_of_mem_ball μ hδ₁4 hz
  have h7 := rpow_le_two_rpow_abs_mul_rpow hρb (hρ z) h6.2 h6.1 (p - 2)
  have h8 : ENNReal.ofReal (V⁻¹ * massRadius μ b ^ (p - 2)) ≤
      ENNReal.ofReal (K * V⁻¹) * ENNReal.ofReal (massRadius μ z ^ (p - 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm K, mul_assoc]
    gcongr
  refine (mul_le_mul_left h8 _).trans_eq ?_
  ring

/-- The `p`-th power of the term of `b`. -/
private theorem rpow_term_le
    (T : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ)) {μ : Measure ℂ}
    {δ₁ p : ℝ} (hρ : ∀ z, 0 < massRadius μ z) (hδ₁ : 0 < δ₁) (hp0 : 0 < p) (s : Finset ℂ)
    (d : ℂ → ℂ) (b : ℂ) :
    (ENNReal.ofReal (massRadius μ b) *
        (ENNReal.ofReal (Real.pi * (δ₁ * massRadius μ b) ^ 2))⁻¹ *
        (‖T‖ₑ * (s : Set ℂ).indicator (fun l ↦ ‖d l‖ₑ) b)) ^ p ≤
      ENNReal.ofReal ((‖T‖ / (Real.pi * δ₁ ^ 2)) ^ p) * (s : Set ℂ).indicator
        (fun l ↦ ENNReal.ofReal ((‖d l‖ / massRadius μ l) ^ p)) b := by
  have hρb := hρ b
  by_cases h : b ∈ s
  swap
  · rw [indicator_of_notMem (by simpa using h), mul_zero, mul_zero,
      ENNReal.zero_rpow_of_pos hp0]
    exact zero_le
  set V : ℝ := Real.pi * δ₁ ^ 2 with hVdef
  have : 0 < V := by positivity
  have h1 : massRadius μ b * (Real.pi * (δ₁ * massRadius μ b) ^ 2)⁻¹ * (‖T‖ * ‖d b‖) =
      ‖T‖ / V * (‖d b‖ / massRadius μ b) := by
    have h2 : Real.pi * (δ₁ * massRadius μ b) ^ 2 = V * massRadius μ b ^ 2 := by
      simp only [hVdef]
      ring
    rw [h2]
    field_simp
  have h3 : ENNReal.ofReal (massRadius μ b) *
      (ENNReal.ofReal (Real.pi * (δ₁ * massRadius μ b) ^ 2))⁻¹ * (‖T‖ₑ * ‖d b‖ₑ) =
      ENNReal.ofReal (‖T‖ / V * (‖d b‖ / massRadius μ b)) := by
    have : 0 < δ₁ * massRadius μ b := mul_pos hδ₁ hρb
    rw [← h1, ENNReal.ofReal_mul (p := massRadius μ b * _) (by positivity),
      ENNReal.ofReal_mul hρb.le, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  rw [indicator_of_mem (Finset.mem_coe.2 h), indicator_of_mem (Finset.mem_coe.2 h), h3,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
    Real.mul_rpow (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]

/-- The estimate of the finite sum at one point `b` of `Λ`, by the integral of `T f` over
`D^δ(b)` and the term of `b`. -/
private theorem ofReal_norm_sum_erase_le
    {T : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ)} {C : ℝ≥0} {δ : ℝ}
    (hT : TauCeti.HasStandardKernel T (fun x y ↦ 1 / (x - y) ^ 2) C δ) {μ : Measure ℂ}
    {Λ : Set ℂ} {δ₁ p : ℝ} (hρ : ∀ z, 0 < massRadius μ z) (hδ₁ : 0 < δ₁) (hδ₁4 : δ₁ ≤ 1 / 4)
    (hp : 1 < p)
    (hfar : ∀ b ∈ Λ, ∀ l ∈ Λ, b ≠ l → ∀ ζ ∈ closedBall b (δ₁ * massRadius μ b),
      ζ ∉ closedBall l (δ₁ * massRadius μ l))
    {s : Finset ℂ} (hs : ↑s ⊆ Λ) (d : ℂ → ℂ) {b : ℂ} (hb : b ∈ Λ) :
    ENNReal.ofReal ((massRadius μ b * ‖∑ l ∈ s.erase b, d l / (b - l) ^ 2‖) ^ p) ≤
      2 ^ (p - 1) * (ENNReal.ofReal (2 ^ |p - 2| * (Real.pi * δ₁ ^ 2)⁻¹) *
          (∫⁻ z in ball b (δ₁ * massRadius μ b), ‖T (testFunction μ δ₁ s d) z‖ₑ ^ p *
            ENNReal.ofReal (massRadius μ z ^ (p - 2))) +
        ENNReal.ofReal ((‖T‖ / (Real.pi * δ₁ ^ 2)) ^ p) *
          (s : Set ℂ).indicator
            (fun l ↦ ENNReal.ofReal ((‖d l‖ / massRadius μ l) ^ p)) b) := by
  have hp0 : 0 < p := by linarith
  have hρb := hρ b
  set r : ℝ := δ₁ * massRadius μ b
  have : 0 < r := mul_pos hδ₁ hρb
  set V : ℝ := Real.pi * δ₁ ^ 2
  have : 0 < V := by positivity
  set f := testFunction μ δ₁ s d
  set f' := testFunction μ δ₁ (s.erase b) d
  set g := f - f'
  set B := ∑ l ∈ s.erase b, d l / (b - l) ^ 2
  set D := ball b r
  set e : ℝ≥0∞ := (s : Set ℂ).indicator (fun l ↦ ‖d l‖ₑ) b
  have hmean : ∫ ζ in D, (T f ζ - T g ζ) = (Real.pi * r ^ 2 : ℝ) • B := by
    have h1 : ∀ᵐ ζ, T f ζ - T g ζ = T f' ζ := by
      have h2 : T f - T g = T f' := by rw [← map_sub, sub_sub_cancel]
      filter_upwards [Lp.coeFn_sub (T f) (T g)] with ζ hζ
      rw [← Pi.sub_apply, ← hζ, h2]
    rw [integral_congr_ae (ae_restrict_of_ae h1)]
    exact setIntegral_ball_apply_testFunction hT hρ hδ₁ _ d fun l hl ↦
      hfar b hb l (hs (Finset.mem_of_mem_erase hl)) (Finset.ne_of_mem_erase hl).symm
  have hloc : ∫⁻ z in D, ‖T g z‖ₑ ≤ ‖T‖ₑ * e := by
    by_cases h : b ∈ s
    · have hg : g = testFunction μ δ₁ {b} d := by
        refine sub_eq_of_eq_add ?_
        simp only [testFunction, Finset.sum_singleton]
        exact (Finset.add_sum_erase s _ h).symm
      rw [hg, show e = ‖d b‖ₑ from indicator_of_mem (Finset.mem_coe.2 h) _]
      exact setLIntegral_enorm_apply_term_le T hρ hδ₁ d b
    · have hg : g = 0 := by
        refine sub_eq_zero.2 ?_
        change testFunction μ δ₁ s d = testFunction μ δ₁ (s.erase b) d
        rw [Finset.erase_eq_of_notMem h]
      have h0 : ∀ᵐ z, ‖T g z‖ₑ = 0 := by
        rw [hg, map_zero]
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with z hz
        rw [hz, Pi.zero_apply, eNorm_zero]
      rw [lintegral_congr_ae (ae_restrict_of_ae h0), lintegral_zero]
      exact zero_le
  have hTf : AEMeasurable (fun z ↦ ‖T f z‖ₑ) (volume.restrict D) :=
    (Lp.aestronglyMeasurable (T f)).eNorm.restrict
  have hmain : ENNReal.ofReal (Real.pi * r ^ 2) * ‖B‖ₑ ≤ (∫⁻ z in D, ‖T f z‖ₑ) + ‖T‖ₑ * e := by
    have h1 : ‖∫ ζ in D, (T f ζ - T g ζ)‖ₑ ≤
        (∫⁻ z in D, ‖T f z‖ₑ) + ∫⁻ z in D, ‖T g z‖ₑ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [← lintegral_add_left' hTf]
      exact lintegral_mono fun z ↦ eNorm_sub_le
    rw [hmean, eNorm_smul, Real.eNorm_of_nonneg (by positivity)] at h1
    exact h1.trans (by gcongr)
  set W := ENNReal.ofReal (Real.pi * r ^ 2)
  have hW0 : W ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hWt : W ≠ ∞ := ENNReal.ofReal_ne_top
  set R := ENNReal.ofReal (massRadius μ b)
  set Y := R * W⁻¹ * ∫⁻ z in D, ‖T f z‖ₑ with hY
  set Z := R * W⁻¹ * (‖T‖ₑ * e) with hZ
  have hYZ : R * ‖B‖ₑ ≤ Y + Z := by
    have h1 : ‖B‖ₑ ≤ W⁻¹ * ((∫⁻ z in D, ‖T f z‖ₑ) + ‖T‖ₑ * e) := by
      refine le_of_eq_of_le ?_ (mul_le_mul_right hmain W⁻¹)
      rw [← mul_assoc, ENNReal.inv_mul_cancel hW0 hWt, one_mul]
    refine (mul_le_mul_right h1 R).trans_eq ?_
    rw [hY, hZ]
    ring
  have hlhs : ENNReal.ofReal ((massRadius μ b * ‖B‖) ^ p) = (R * ‖B‖ₑ) ^ p := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      ENNReal.ofReal_mul hρb.le, ofReal_norm]
  have hZp : Z ^ p ≤ ENNReal.ofReal ((‖T‖ / V) ^ p) * (s : Set ℂ).indicator
      (fun l ↦ ENNReal.ofReal ((‖d l‖ / massRadius μ l) ^ p)) b :=
    rpow_term_le T hρ hδ₁ hp0 s d b
  rw [hlhs]
  refine (ENNReal.rpow_le_rpow hYZ hp0.le).trans ?_
  refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp.le).trans ?_
  gcongr
  exact rpow_average_ball_le hρ hδ₁ hδ₁4 hp hTf

/-- The bound of Theorem 15 for finite sums: for a finite `s ⊆ Λ`, the sums
`∑_{λ ∈ s, λ ≠ b} d_λ / (b - λ)²` are bounded from `ℓ^p(ρ⁻¹)` to `ℓ^p(ρ)`, uniformly in `s`. -/
theorem exists_tsum_finset_le {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) {p : ℝ} (hp : 1 < p)
    (hA : IsMuckenhoupt p fun z ↦ massRadius μ z ^ (p - 2)) :
    ∃ C : ℝ≥0, ∀ s : Finset ℂ, ↑s ⊆ Λ → ∀ d : ℂ → ℂ,
      ∑' b : Λ, ENNReal.ofReal
          ((massRadius μ b * ‖∑ l ∈ s.erase b, d l / ((b : ℂ) - l) ^ 2‖) ^ p) ≤
        C * ∑ l ∈ s, ENNReal.ofReal ((‖d l‖ / massRadius μ l) ^ p) := by
  have hp0 : 0 < p := by linarith
  have hρ := hμ.massRadius_pos
  obtain ⟨T, CK, hT, -⟩ := exists_beurlingOperator
  obtain ⟨A, hAT⟩ := exists_weighted_bound hT hp hA
  obtain ⟨δ₀, hδ₀, hδ₀1, hsep₀⟩ := exists_isRhoSeparatedWith_le_one hΛ
  set δ₁ := δ₀ / 2 / 2 with hδ₁def
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₁4 : δ₁ ≤ 1 / 4 := by linarith
  have hfar := notMem_closedBall_of_mem_closedBall hρ hδ₀ hsep₀ (δ₁ := δ₁) (by linarith)
  have hsep₁ : IsRhoSeparatedWith μ (δ₀ / 2) Λ := hsep₀.mono (by linarith) Subset.rfl
  set c₁ : ℝ≥0∞ := ENNReal.ofReal (2 ^ |p - 2| * (Real.pi * δ₁ ^ 2)⁻¹)
  set c₂ : ℝ≥0∞ := ENNReal.ofReal ((‖T‖ / (Real.pi * δ₁ ^ 2)) ^ p)
  set c₃ : ℝ≥0∞ := ENNReal.ofReal (2 ^ |p - 2| * (Real.pi * δ₁ ^ 2) ^ (1 - p))
  set c : ℝ≥0∞ := 2 ^ (p - 1) * (c₁ * (A * c₃) + c₂) with hc
  have hctop : c ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top), ENNReal.ofReal_ne_top⟩)
  refine ⟨c.toNNReal, fun s hs d ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hctop]
  set S : ℝ≥0∞ := ∑ l ∈ s, ENNReal.ofReal ((‖d l‖ / massRadius μ l) ^ p) with hS
  set f := testFunction μ δ₁ s d
  set G : Λ → ℝ≥0∞ := fun b ↦
    ∫⁻ z in ball (b : ℂ) (δ₁ * massRadius μ b),
      ‖T f z‖ₑ ^ p * ENNReal.ofReal (massRadius μ z ^ (p - 2))
  set e : ℂ → ℝ≥0∞ := (s : Set ℂ).indicator
    fun l ↦ ENNReal.ofReal ((‖d l‖ / massRadius μ l) ^ p)
  have hpt (b : Λ) : ENNReal.ofReal
      ((massRadius μ b * ‖∑ l ∈ s.erase b, d l / ((b : ℂ) - l) ^ 2‖) ^ p) ≤
        2 ^ (p - 1) * (c₁ * G b + c₂ * e b) :=
    ofReal_norm_sum_erase_le hT hρ hδ₁ hδ₁4 hp hfar hs d b.property
  -- summation
  have hG : ∑' b : Λ, G b ≤ A * (c₃ * S) := by
    have h1 := hsep₁.tsum_setLIntegral_le (T := univ) hμ (half_pos hδ₀) (fun _ _ ↦ subset_univ _)
      volume fun z ↦ ‖T f z‖ₑ ^ p * ENNReal.ofReal (massRadius μ z ^ (p - 2))
    rw [Measure.restrict_univ] at h1
    exact h1.trans ((hAT f (testFunction_boundedSupport hρ hδ₁ s d)).trans
      (mul_le_mul_right (lintegral_testFunction_le hρ hδ₁ hδ₁4 hp0 hfar hs d) _))
  have he' : ∑' b : Λ, e b ≤ S := by
    rw [tsum_subtype Λ e, hS]
    refine le_of_le_of_eq (tsum_le_tsum fun z ↦ indicator_le_self Λ e z) ?_
    rw [tsum_eq_sum (s := s) fun z hz ↦ ?_]
    · exact Finset.sum_congr rfl fun z hz ↦ indicator_of_mem (Finset.mem_coe.2 hz) _
    · exact indicator_of_notMem (by simpa using hz) _
  refine (tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hc,
    mul_assoc, add_mul, mul_assoc c₁, mul_assoc (A : ℝ≥0∞)]
  gcongr

end FockTraces
