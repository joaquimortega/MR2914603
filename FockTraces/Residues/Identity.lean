/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.DSlope
public import AnalysisToolkit.Complex.CauchyTransform
public import AnalysisToolkit.Complex.Wirtinger.Basic

/-!
# The residue identity with a cutoff

For `f`, `g` entire, `χ` a `C¹` function with compact support which is `1` near a simple zero `a`
of `g`, and such that the other zeros of `g` near the support of `χ` are simple,
`∑_λ χ(λ) f(λ)/(g'(λ)(λ - a)^n) + Res = -(1/π) ∫ ∂̄χ f/(g (w - a)^n) dm`,
where `Res` is the residue of `f/(g (w - a)^n)` at `a`.  The cutoff replaces the contour of the
paper.

## Implementation notes

The partial fraction decomposition of `f/(g (w - a)^n)` is obtained by subtracting the principal
parts (with the Taylor coefficients at `a` given by iterated `dslope`) and removing the
singularities of the difference.  That `∫ ∂̄χ (w - a)^{-k} = 0` for `k ≥ 2` is proved by partial
fractions and continuity, without differentiating the Cauchy transform.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit TauCeti Function
open scoped Real

public section

namespace FockTraces

variable {χ : ℂ → ℂ}

/-- `∂̄χ` vanishes where `χ` is locally `1`. -/
private theorem dbar_eq_zero_of_mem_ball {a w : ℂ} {r : ℝ} (h1 : ∀ w ∈ ball a r, χ w = 1)
    (hw : w ∈ ball a r) : dbar χ w = 0 := by
  have : χ =ᶠ[𝓝 w] fun _ ↦ (1 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hw] with y hy using h1 y hy
  rw [dbar_congr this, dbar_const]

/-- `∫ ∂̄χ H = 0` for `H` holomorphic near the support of `χ`. -/
private theorem integral_dbar_mul_eq_zero {H : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hH : DifferentiableOn ℂ H Ω) (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Ω) : ∫ w, dbar χ w * H w = 0 := by
  obtain ⟨z, hz⟩ : ∃ z, z ∉ tsupport χ :=
    (ne_univ_iff_exists_notMem _).1 fun h ↦ noncompact_univ ℂ (h ▸ hc.isCompact)
  have h := cauchyTransform_mul_dbar (H := fun w ↦ (z - w) * H w) hΩ
    ((differentiableOn_id.const_sub z).mul hH) hχ hc hs z
  rw [cauchyTransform_apply, image_eq_zero_of_notMem_tsupport hz, mul_zero,
    smul_eq_zero] at h
  have h' := h.resolve_left (by simp [Real.pi_ne_zero])
  rw [← h']
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  rcases eq_or_ne w z with rfl | hw
  · simp [dbar_eq_zero_of_notMem_tsupport hz]
  · have : z - w ≠ 0 := sub_ne_zero.2 hw.symm
    simp only [smul_eq_mul]
    field_simp

/-- Pompeiu's formula, in the form `∫ ∂̄χ/(w - l) = -π χ l`. -/
private theorem integral_dbar_mul_inv (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (l : ℂ) :
    ∫ w, dbar χ w * (w - l)⁻¹ = -(π * χ l) := by
  have h := cauchyTransform_dbar hχ hc l
  rw [cauchyTransform_apply, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (by simp [Real.pi_ne_zero])] at h
  rw [← h, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  simp only [smul_eq_mul, ← neg_sub w l, inv_neg]
  ring

private theorem integrable_dbar_mul_inv (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (l : ℂ) :
    Integrable fun w ↦ dbar χ w * (w - l)⁻¹ := by
  refine (integrable_div_sub (continuous_dbar hχ) (hasCompactSupport_dbar hc) l).neg.congr
    (Eventually.of_forall fun w ↦ ?_)
  simp only [Pi.neg_apply, ← neg_sub w l, div_eq_mul_inv, inv_neg, mul_neg, neg_neg]

private theorem continuous_mul_of_vanish {β h : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hβ : Continuous β) (h0 : ∀ w ∈ ball a r, β w = 0)
    (hh : ∀ w, r / 2 < dist w a → ContinuousAt h w) : Continuous fun w ↦ β w * h w := by
  refine continuous_iff_continuousAt.2 fun w ↦ ?_
  by_cases hw : w ∈ ball a r
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hw] with y hy
    rw [h0 y hy, zero_mul]
  · rw [mem_ball, not_lt] at hw
    exact hβ.continuousAt.mul (hh w (by linarith))

private theorem integrable_dbar_mul_inv_sub_mul_inv_pow (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) {a : ℂ} {r : ℝ} (hr : 0 < r) (h0 : ∀ w ∈ ball a r, dbar χ w = 0)
    (k : ℕ) {ξ : ℂ} (hξ : ξ ∈ ball a (r / 2)) :
    Integrable fun w ↦ dbar χ w * ((w - ξ)⁻¹ * ((w - a) ^ k)⁻¹) := by
  refine (continuous_mul_of_vanish hr (continuous_dbar hχ) h0 fun w hw ↦ ?_)
    |>.integrable_of_hasCompactSupport (hasCompactSupport_dbar hc).mul_right
  rw [mem_ball] at hξ
  have h2 : w - ξ ≠ 0 := sub_ne_zero.2 fun h ↦ by rw [h] at hw; linarith
  have h3 : w - a ≠ 0 := sub_ne_zero.2 fun h ↦ by rw [h, dist_self] at hw; linarith
  exact ((continuousAt_id.sub continuousAt_const).inv₀ h2).mul
    (((continuousAt_id.sub continuousAt_const).pow k).inv₀ (pow_ne_zero _ h3))

/-- `ξ ↦ ∫ ∂̄χ (w - ξ)⁻¹ (w - a)^{-k}` is continuous at `a`, if `∂̄χ = 0` near `a`. -/
private theorem continuousAt_integral_dbar_mul_inv_sub (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) {a : ℂ} {r : ℝ} (hr : 0 < r) (h0 : ∀ w ∈ ball a r, dbar χ w = 0)
    (k : ℕ) : ContinuousAt (fun ξ ↦ ∫ w, dbar χ w * ((w - ξ)⁻¹ * ((w - a) ^ k)⁻¹)) a := by
  refine continuousAt_of_dominated (bound := fun w ↦ ‖dbar χ w‖ * ((2 / r) * ((r ^ k)⁻¹)))
    ?_ ?_ (((continuous_dbar hχ).integrable_of_hasCompactSupport
      (hasCompactSupport_dbar hc)).norm.mul_const _) (Eventually.of_forall fun w ↦ ?_)
  · filter_upwards [ball_mem_nhds a (half_pos hr)] with ξ hξ
    exact (integrable_dbar_mul_inv_sub_mul_inv_pow hχ hc hr h0 k hξ).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds a (half_pos hr)] with ξ hξ
    refine Eventually.of_forall fun w ↦ ?_
    by_cases hw : w ∈ ball a r
    · rw [h0 w hw]
      simp
    rw [mem_ball, not_lt] at hw
    rw [mem_ball] at hξ
    have h2 : r / 2 ≤ ‖w - ξ‖ := by
      have := dist_triangle w ξ a
      rw [← dist_eq_norm]
      linarith
    rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, ← dist_eq_norm w a]
    gcongr
    rw [← inv_div]
    exact inv_anti₀ (half_pos hr) h2
  · by_cases hw : w ∈ ball a r
    · simp only [h0 w hw, zero_mul]
      exact continuousAt_const
    have h2 : w - a ≠ 0 := sub_ne_zero.2 fun h ↦ hw (h ▸ mem_ball_self hr)
    exact continuousAt_const.mul (((continuousAt_const.sub continuousAt_id).inv₀ h2).mul
      continuousAt_const)

/-- `∫ ∂̄χ (w - a)^{-k} = 0` for `k ≥ 2`, if `χ = 1` near `a`. -/
private theorem integral_dbar_mul_inv_pow (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    {a : ℂ} {r : ℝ} (hr : 0 < r) (h1 : ∀ w ∈ ball a r, χ w = 1) {k : ℕ} (hk : 1 ≤ k) :
    ∫ w, dbar χ w * ((w - a)⁻¹ * ((w - a) ^ k)⁻¹) = 0 := by
  have h0 : ∀ w ∈ ball a r, dbar χ w = 0 := fun w hw ↦ dbar_eq_zero_of_mem_ball h1 hw
  set J : ℕ → ℂ → ℂ := fun k ξ ↦ ∫ w, dbar χ w * ((w - ξ)⁻¹ * ((w - a) ^ k)⁻¹) with hJ
  have hfar (k : ℕ) (ξ : ℂ) (hξ : ξ ∈ ball a (r / 2)) :
      Integrable fun w ↦ dbar χ w * ((w - ξ)⁻¹ * ((w - a) ^ k)⁻¹) :=
    integrable_dbar_mul_inv_sub_mul_inv_pow hχ hc hr h0 k hξ
  have hcont (k : ℕ) : ContinuousAt (J k) a := continuousAt_integral_dbar_mul_inv_sub hχ hc hr h0 k
  have key (k : ℕ) : ∃ c : ℂ, (∀ ξ ∈ ball a (r / 2), J k ξ = c) ∧ (1 ≤ k → c = 0) := by
    induction k with
    | zero =>
      refine ⟨-π, fun ξ hξ ↦ ?_, by simp⟩
      simp only [hJ, pow_zero, inv_one, mul_one]
      rw [integral_dbar_mul_inv hχ hc ξ,
        h1 ξ (ball_subset_ball (by linarith) hξ), mul_one]
    | succ k ih =>
      obtain ⟨c, hc', -⟩ := ih
      have ha : a ∈ ball a (r / 2) := mem_ball_self (half_pos hr)
      have hne : ∀ ξ ∈ ball a (r / 2), ξ ≠ a → J (k + 1) ξ = 0 := by
        intro ξ hξ hξa
        have e : J (k + 1) ξ = (ξ - a)⁻¹ * (J k ξ - J k a) := by
          simp only [hJ]
          rw [← integral_sub (hfar k ξ hξ) (hfar k a ha), ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
          by_cases hw : w ∈ ball a r
          · simp [h0 w hw]
          have hd : r ≤ dist w a := not_lt.1 hw
          rw [mem_ball] at hξ
          have h2 : w - ξ ≠ 0 := sub_ne_zero.2 fun h ↦ by rw [h] at hd; linarith
          have h3 : w - a ≠ 0 := sub_ne_zero.2 fun h ↦ by rw [h, dist_self] at hd; linarith
          have h4 : ξ - a ≠ 0 := sub_ne_zero.2 hξa
          simp only [pow_succ]
          field_simp
          ring
        rw [e, hc' ξ hξ, hc' a ha, sub_self, mul_zero]
      have hat : J (k + 1) a = 0 := by
        have h2 : Tendsto (J (k + 1)) (𝓝[≠] a) (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a (half_pos hr))] with ξ hξa hξ
          exact (hne ξ hξ hξa).symm
        exact tendsto_nhds_unique ((hcont (k + 1)).tendsto.mono_left nhdsWithin_le_nhds) h2
      refine ⟨0, fun ξ hξ ↦ ?_, fun _ ↦ rfl⟩
      rcases eq_or_ne ξ a with rfl | h
      · exact hat
      · exact hne ξ hξ h
  obtain ⟨c, hc', h0'⟩ := key k
  have := hc' a (mem_ball_self (half_pos hr))
  rwa [h0' hk] at this

/-- Removal of singularities: a function that agrees near every point of `Ω`, off that point, with
a function analytic there, agrees with a holomorphic function at its points of analyticity. -/
private theorem exists_differentiableOn_of_eventuallyEq {H₀ : ℂ → ℂ} {Ω : Set ℂ}
    (h : ∀ w ∈ Ω, ∃ k : ℂ → ℂ, AnalyticAt ℂ k w ∧ H₀ =ᶠ[𝓝[≠] w] k) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧ ∀ w, AnalyticAt ℂ H₀ w → H w = H₀ w := by
  have lim {w : ℂ} {k : ℂ → ℂ} (hk : ContinuousAt k w) (he : H₀ =ᶠ[𝓝[≠] w] k) :
      limUnder (𝓝[≠] w) H₀ = k w :=
    ((hk.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm).limUnder_eq
  refine ⟨fun w ↦ limUnder (𝓝[≠] w) H₀, fun w hw ↦ ?_,
    fun w hw ↦ lim hw.continuousAt EventuallyEq.rfl⟩
  obtain ⟨k, hk, he⟩ := h w hw
  have he' : ∀ᶠ y in 𝓝 w, y ≠ w → H₀ y = k y := eventually_nhdsWithin_iff.1 he
  have heq : (fun w ↦ limUnder (𝓝[≠] w) H₀) =ᶠ[𝓝 w] k := by
    filter_upwards [eventually_eventually_nhds.2 he', hk.eventually_analyticAt] with y hy hky
    rcases eq_or_ne y w with rfl | hyw
    · exact lim hk.continuousAt he
    · refine lim hky.continuousAt (nhdsWithin_le_nhds ?_)
      filter_upwards [hy, isOpen_ne.mem_nhds hyw] with z hz hzw using hz hzw
  exact (hk.differentiableAt.congr_of_eventuallyEq heq).differentiableWithinAt

/-- Taylor's formula with the iterated `dslope` as remainder. -/
private theorem eq_sum_add_pow_mul_iterate_dslope (G : ℂ → ℂ) (a w : ℂ) (m : ℕ) :
    G w = ∑ j ∈ Finset.range m, (swap dslope a)^[j] G a * (w - a) ^ j +
      (w - a) ^ m * (swap dslope a)^[m] G w := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := sub_smul_dslope ((swap dslope a)^[m] G) a w
    rw [smul_eq_mul] at h
    have e : (swap dslope a)^[m + 1] G = dslope ((swap dslope a)^[m] G) a := by
      rw [iterate_succ_apply']
    rw [Finset.sum_range_succ, e, pow_succ, mul_assoc, h]
    linear_combination ih

/-- At the pole `a`: `f/(g (w - a)^n)` minus its principal part is the Taylor remainder. -/
private theorem div_sub_principalPart_eq_iterate_dslope {f g : ℂ → ℂ} {a y : ℂ} (hga : g a = 0)
    (hy : y ≠ a) (n : ℕ) :
    f y / (g y * (y - a) ^ n) - ∑ j ∈ Finset.range (n + 1),
        (swap dslope a)^[j] (fun w ↦ f w / dslope g a w) a * ((y - a) ^ j / (y - a) ^ (n + 1)) =
      (swap dslope a)^[n + 1] (fun w ↦ f w / dslope g a w) y := by
  set G : ℂ → ℂ := fun w ↦ f w / dslope g a w with hG
  have hy0 : y - a ≠ 0 := sub_ne_zero.2 hy
  have hFy : f y / (g y * (y - a) ^ n) = G y / (y - a) ^ (n + 1) := by
    have h := sub_smul_dslope g a y
    rw [hga, sub_zero, smul_eq_mul] at h
    simp only [hG, ← h, pow_succ]
    rw [div_div]
    ring_nf
  have htay := eq_sum_add_pow_mul_iterate_dslope G a y (n + 1)
  simp only [← mul_div_assoc, ← Finset.sum_div]
  rw [hFy, ← sub_div, div_eq_iff (pow_ne_zero _ hy0)]
  linear_combination htay

/-- At a simple zero `l ≠ a` of `g`: `f/(g (w - a)^n)` minus its principal part is a divided
difference. -/
private theorem dslope_div_eq_sub {f g : ℂ → ℂ} {a l y : ℂ} (hgl : g l = 0) (hy : y ≠ l) (n : ℕ) :
    dslope (fun z ↦ f z / (dslope g l z * (z - a) ^ n)) l y =
      f y / (g y * (y - a) ^ n) - f l / (deriv g l * (l - a) ^ n) * (y - l)⁻¹ := by
  have h := sub_smul_dslope g l y
  rw [hgl, sub_zero, smul_eq_mul] at h
  set q : ℂ → ℂ := fun z ↦ f z / (dslope g l z * (z - a) ^ n) with hq
  have hql : q l = f l / (deriv g l * (l - a) ^ n) := by simp only [hq, dslope_same]
  have : q y / (y - l) = f y / (g y * (y - a) ^ n) := by
    simp only [hq, ← h]
    rw [div_div]
    ring_nf
  rw [dslope_of_ne _ hy, slope_def_field, sub_div, this, hql,
    div_eq_mul_inv (f l / (deriv g l * (l - a) ^ n))]

/-- `f/(g (w - a)^n)` minus its principal parts at the zeros of `g` in `Ω` and at `a` is
holomorphic on `Ω`. -/
private theorem exists_differentiableOn_eq_add_principalParts {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) {a : ℂ} (hga : g a = 0)
    (hga' : deriv g a ≠ 0) {s : Finset ℂ} (has : a ∉ s) (hs : ∀ l ∈ s, g l = 0 ∧ deriv g l ≠ 0)
    {Ω : Set ℂ} (hzeros : ∀ w ∈ Ω, g w = 0 → w = a ∨ w ∈ s) (n : ℕ) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧ ∀ w, g w ≠ 0 → w ≠ a → w ∉ s →
      f w / (g w * (w - a) ^ n) = H w +
        ∑ l ∈ s, f l / (deriv g l * (l - a) ^ n) * (w - l)⁻¹ +
        ∑ j ∈ Finset.range (n + 1), (swap dslope a)^[j] (fun w ↦ f w / dslope g a w) a *
          ((w - a) ^ j / (w - a) ^ (n + 1)) := by
  set G : ℂ → ℂ := fun w ↦ f w / dslope g a w with hG
  set c : ℂ → ℂ := fun l ↦ f l / (deriv g l * (l - a) ^ n) with hcdef
  set T : ℕ → ℂ := fun j ↦ (swap dslope a)^[j] G a with hT
  set F : ℂ → ℂ := fun w ↦ f w / (g w * (w - a) ^ n) with hF
  set P : Finset ℂ → ℂ → ℂ := fun t w ↦ ∑ l ∈ t, c l * (w - l)⁻¹ with hP
  set Q : ℂ → ℂ := fun w ↦ ∑ j ∈ Finset.range (n + 1), T j * ((w - a) ^ j / (w - a) ^ (n + 1))
    with hQ
  set H₀ : ℂ → ℂ := fun w ↦ F w - P s w - Q w with hH₀
  have hds (p : ℂ) : AnalyticAt ℂ (dslope g p) p :=
    ((Complex.differentiableOn_dslope univ_mem).2 hg.differentiableOn).analyticAt univ_mem
  have hp := ((hf.analyticAt a).fun_div (hds a) (by rwa [dslope_same])).hasFPowerSeriesAt
  have hPan (t : Finset ℂ) (w : ℂ) (hw : w ∉ t) : AnalyticAt ℂ (P t) w :=
    t.analyticAt_fun_sum fun l hl ↦ analyticAt_const.mul
      ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.2 fun h ↦ hw (by
        rw [show w = l from h]; exact hl)))
  have hQan (w : ℂ) (hw : w ≠ a) : AnalyticAt ℂ Q w :=
    Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul
      (((analyticAt_id.sub analyticAt_const).pow j).fun_div
        ((analyticAt_id.sub analyticAt_const).pow _) (pow_ne_zero _ (sub_ne_zero.2 hw)))
  have hreg (w : ℂ) (hg0 : g w ≠ 0) (hwa : w ≠ a) (hws : w ∉ s) : AnalyticAt ℂ H₀ w :=
    (((hf.analyticAt w).fun_div ((hg.analyticAt w).fun_mul
      ((analyticAt_id.sub analyticAt_const).pow n))
      (mul_ne_zero hg0 (pow_ne_zero _ (sub_ne_zero.2 hwa)))).fun_sub (hPan s w hws)).fun_sub
      (hQan w hwa)
  obtain ⟨H, hH, hHeq⟩ := exists_differentiableOn_of_eventuallyEq (H₀ := H₀) (Ω := Ω) (by
    intro w hw
    rcases eq_or_ne w a with rfl | hwa
    · -- the pole at `a`
      refine ⟨fun y ↦ (swap dslope w)^[n + 1] G y - P s y,
        (hp.has_fpower_series_iterate_dslope_fslope (n + 1)).analyticAt.fun_sub (hPan s w has), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      have : F y - Q y = (swap dslope w)^[n + 1] G y :=
        div_sub_principalPart_eq_iterate_dslope hga hy n
      simp only [hH₀, ← this]
      ring
    by_cases hws : w ∈ s
    · -- a simple pole
      obtain ⟨hgw, hgw'⟩ := hs w hws
      set q : ℂ → ℂ := fun y ↦ f y / (dslope g w y * (y - a) ^ n)
      obtain ⟨p, hp'⟩ : AnalyticAt ℂ q w :=
        (hf.analyticAt w).fun_div ((hds w).fun_mul ((analyticAt_id.sub analyticAt_const).pow n))
          (mul_ne_zero (by rwa [dslope_same]) (pow_ne_zero _ (sub_ne_zero.2 hwa)))
      refine ⟨fun y ↦ dslope q w y - P (s.erase w) y - Q y,
        (hp'.dslope_fslope.analyticAt.fun_sub
          (hPan _ w (Finset.notMem_erase _ _))).fun_sub (hQan w hwa), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      have e1 : dslope q w y = F y - c w * (y - w)⁻¹ := dslope_div_eq_sub hgw hy n
      have e2 : P s y = c w * (y - w)⁻¹ + P (s.erase w) y :=
        (Finset.add_sum_erase s (fun l ↦ c l * (y - l)⁻¹) hws).symm
      simp only [hH₀, e1, e2]
      ring
    · have hg0 : g w ≠ 0 := fun h ↦ (hzeros w hw h).elim hwa hws
      exact ⟨H₀, hreg w hg0 hwa hws, EventuallyEq.rfl⟩)
  refine ⟨H, hH, fun w hg0 hwa hws ↦ ?_⟩
  change F w = H w + P s w + Q w
  rw [hHeq w (hreg w hg0 hwa hws)]
  simp only [hH₀]
  ring

/-- `∫ ∂̄χ (w - a)^j/(w - a)^{n+1} = 0` for `j < n`, if `χ = 1` near `a`. -/
private theorem integral_dbar_mul_pow_div_pow_of_lt (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) {a : ℂ} {r : ℝ} (hr : 0 < r) (h1 : ∀ w ∈ ball a r, χ w = 1)
    {j n : ℕ} (hj : j < n) : ∫ w, dbar χ w * ((w - a) ^ j / (w - a) ^ (n + 1)) = 0 := by
  have e : (∫ w, dbar χ w * ((w - a) ^ j / (w - a) ^ (n + 1))) =
      ∫ w, dbar χ w * ((w - a)⁻¹ * ((w - a) ^ (n - j))⁻¹) := by
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    rcases eq_or_ne w a with rfl | hwa
    · simp [dbar_eq_zero_of_mem_ball h1 (mem_ball_self hr)]
    have : w - a ≠ 0 := sub_ne_zero.2 hwa
    have e' : n + 1 = j + ((n - j) + 1) := by omega
    simp only
    rw [e', pow_add, pow_succ']
    field_simp
  rw [e, integral_dbar_mul_inv_pow hχ hc hr h1 (by omega)]

/-- `∫ ∂̄χ (w - a)^n/(w - a)^{n+1} = -π`, if `χ = 1` near `a`. -/
private theorem integral_dbar_mul_pow_div_pow_succ (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) {a : ℂ} {r : ℝ} (hr : 0 < r) (h1 : ∀ w ∈ ball a r, χ w = 1)
    (n : ℕ) : ∫ w, dbar χ w * ((w - a) ^ n / (w - a) ^ (n + 1)) = -π := by
  have e : (∫ w, dbar χ w * ((w - a) ^ n / (w - a) ^ (n + 1))) =
      ∫ w, dbar χ w * (w - a)⁻¹ := by
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    rcases eq_or_ne w a with rfl | hwa
    · simp [dbar_eq_zero_of_mem_ball h1 (mem_ball_self hr)]
    have : w - a ≠ 0 := sub_ne_zero.2 hwa
    simp only
    rw [pow_succ]
    field_simp
  rw [e, integral_dbar_mul_inv hχ hc a, h1 a (mem_ball_self hr), mul_one]

/-- `∫ ∂̄χ F` computed from a decomposition of `F` into a holomorphic function `H` and principal
parts at the points of `s` and at `a`. -/
private theorem integral_dbar_mul_eq_sum {F H : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hH : DifferentiableOn ℂ H Ω) (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    (hsupp : tsupport χ ⊆ Ω) {a : ℂ} {r : ℝ} (hr : 0 < r) (h1 : ∀ w ∈ ball a r, χ w = 1)
    (s : Finset ℂ) (cs : ℂ → ℂ) (T : ℕ → ℂ) (n : ℕ)
    (hF : ∀ᵐ w, w ∈ tsupport χ → F w = H w + ∑ l ∈ s, cs l * (w - l)⁻¹ +
      ∑ j ∈ Finset.range (n + 1), T j * ((w - a) ^ j / (w - a) ^ (n + 1))) :
    ∫ w, dbar χ w * F w = -π * (∑ l ∈ s, χ l * cs l + T n) := by
  have h0 : ∀ w ∈ ball a r, dbar χ w = 0 := fun w hw ↦ dbar_eq_zero_of_mem_ball h1 hw
  have i1 : Integrable fun w ↦ dbar χ w * H w := by
    have hcont : Continuous fun w ↦ dbar χ w * H w := by
      refine continuous_iff_continuousAt.2 fun w ↦ ?_
      by_cases hw : w ∈ tsupport χ
      · exact (continuous_dbar hχ).continuousAt.mul
          (hH.continuousOn.continuousAt (hΩ.mem_nhds (hsupp hw)))
      · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hw] with y hy
        rw [dbar_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact hcont.integrable_of_hasCompactSupport (hasCompactSupport_dbar hc).mul_right
  have i2 (l : ℂ) : Integrable fun w ↦ cs l * (dbar χ w * (w - l)⁻¹) :=
    (integrable_dbar_mul_inv hχ hc l).const_mul _
  have i3 (j : ℕ) : Integrable fun w ↦ T j * (dbar χ w * ((w - a) ^ j / (w - a) ^ (n + 1))) := by
    refine Integrable.const_mul ?_ _
    refine (continuous_mul_of_vanish hr (continuous_dbar hχ) h0 fun w hw ↦ ?_)
      |>.integrable_of_hasCompactSupport (hasCompactSupport_dbar hc).mul_right
    have h3 : w - a ≠ 0 := sub_ne_zero.2 fun h ↦ by rw [h, dist_self] at hw; linarith
    exact ((continuousAt_id.sub continuousAt_const).pow j).div
      ((continuousAt_id.sub continuousAt_const).pow _) (pow_ne_zero _ h3)
  have hsplit : ∫ w, dbar χ w * F w = (∫ w, dbar χ w * H w) +
      ∑ l ∈ s, cs l * (∫ w, dbar χ w * (w - l)⁻¹) +
      ∑ j ∈ Finset.range (n + 1),
        T j * ∫ w, dbar χ w * ((w - a) ^ j / (w - a) ^ (n + 1)) := by
    have i2' := integrable_finsetSum s fun l _ ↦ i2 l
    have i3' := integrable_finsetSum (Finset.range (n + 1)) fun j _ ↦ i3 j
    simp only [← integral_const_mul]
    rw [← integral_finsetSum s fun l _ ↦ i2 l, ← integral_finsetSum _ fun j _ ↦ i3 j,
      ← integral_add i1 i2', ← integral_add (i1.fun_add i2') i3']
    refine integral_congr_ae ?_
    filter_upwards [hF] with w hw
    by_cases hwt : w ∈ tsupport χ
    swap
    · simp [dbar_eq_zero_of_notMem_tsupport hwt]
    rw [hw hwt]
    simp only [mul_add, Finset.mul_sum]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hzero : ∀ j ∈ Finset.range n,
      T j * ∫ w, dbar χ w * ((w - a) ^ j / (w - a) ^ (n + 1)) = 0 := fun j hj ↦ by
    rw [integral_dbar_mul_pow_div_pow_of_lt hχ hc hr h1 (Finset.mem_range.1 hj), mul_zero]
  have e : ∑ l ∈ s, cs l * -(π * χ l) = -π * ∑ l ∈ s, χ l * cs l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsplit, integral_dbar_mul_eq_zero hΩ hH hχ hc hsupp, zero_add,
    Finset.sum_range_succ, Finset.sum_eq_zero hzero, zero_add,
    integral_dbar_mul_pow_div_pow_succ hχ hc hr h1]
  simp only [integral_dbar_mul_inv hχ hc]
  rw [e]
  ring

/-- **The residue identity** with a cutoff `χ` instead of a contour: `s` is the set of the poles
other than `a`, and the last term of the left side is the residue at `a`. -/
theorem sum_add_iteratedDeriv_eq_integral_dbar {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    {a : ℂ} (hga : g a = 0) (hga' : deriv g a ≠ 0) (h1 : χ =ᶠ[𝓝 a] 1) {s : Finset ℂ}
    (has : a ∉ s) (hs : ∀ l ∈ s, g l = 0 ∧ deriv g l ≠ 0) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hsupp : tsupport χ ⊆ Ω) (hzeros : ∀ w ∈ Ω, g w = 0 → w = a ∨ w ∈ s) (n : ℕ) :
    ∑ l ∈ s, χ l * (f l / (deriv g l * (l - a) ^ n)) +
        iteratedDeriv n (fun w ↦ f w / dslope g a w) a / (n.factorial : ℂ) =
      -(π : ℂ)⁻¹ * ∫ w, dbar χ w * (f w / (g w * (w - a) ^ n)) := by
  set G : ℂ → ℂ := fun w ↦ f w / dslope g a w
  set c : ℂ → ℂ := fun l ↦ f l / (deriv g l * (l - a) ^ n) with hcdef
  set T : ℕ → ℂ := fun j ↦ (swap dslope a)^[j] G a
  -- the Taylor coefficient of order `n` is the residue
  have hGan : AnalyticAt ℂ G a :=
    (hf.analyticAt a).fun_div
      (((Complex.differentiableOn_dslope univ_mem).2 hg.differentiableOn).analyticAt univ_mem)
      (by rwa [dslope_same])
  have hTG : T n = iteratedDeriv n G a / (n.factorial : ℂ) := by
    have h := (hGan.hasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope n).coeff_zero 1
    rw [← FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff_iterate_fslope,
      zero_add, FormalMultilinearSeries.coeff_ofScalars] at h
    exact h.symm
  obtain ⟨H, hH, hHeq⟩ := exists_differentiableOn_eq_add_principalParts hf hg hga hga' has hs
    hzeros n
  obtain ⟨r, hr, hr1⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hF : ∀ᵐ w, w ∈ tsupport χ → f w / (g w * (w - a) ^ n) = H w +
      ∑ l ∈ s, c l * (w - l)⁻¹ +
      ∑ j ∈ Finset.range (n + 1), T j * ((w - a) ^ j / (w - a) ^ (n + 1)) := by
    filter_upwards [(s.finite_toSet.insert a).countable.ae_notMem volume] with w hw hwt
    rw [mem_insert_iff, not_or, Finset.mem_coe] at hw
    exact hHeq w (fun h ↦ (hzeros w (hsupp hwt) h).elim hw.1 hw.2) hw.1 hw.2
  rw [integral_dbar_mul_eq_sum hΩ hH hχ hc hsupp hr hr1 s c T n hF, ← hTG]
  have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  simp only [hcdef]
  field_simp

end FockTraces
