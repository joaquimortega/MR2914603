/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Regularization
public import AnalysisToolkit.Complex.Wirtinger.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A cutoff at scale `ρ` near a circle

A `C¹` function equal to `1` inside the disc of radius `R`, up to a layer of width `ρ` near the
circle, equal to `0` outside the disc, with `|∂̄χ| ≤ C/ρ`.

## Implementation notes

The blueprint uses the smooth radius `ρ̃ = S^{-1/2}`, `S` the smoothed density; the cutoff is
written directly as `θ((R² - |z|²) √S(z) / R)`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped NNReal

public section

namespace FockTraces

/-- The derivative of `Real.smoothTransition` is bounded and vanishes off `[0, 1]`. -/
private theorem exists_deriv_smoothTransition_le :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x, ‖deriv Real.smoothTransition x‖ ≤ M) ∧
      ∀ x, deriv Real.smoothTransition x ≠ 0 → x ∈ Icc (0 : ℝ) 1 := by
  have h0 (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 1) : deriv Real.smoothTransition x = 0 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [this.deriv_eq, deriv_const]
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 1 := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [this.deriv_eq, deriv_const]
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_, fun x hx ↦ by_contra fun h ↦ hx (h0 x h)⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hM x hx).trans (le_max_left _ _)
  · simp [h0 x hx]

private theorem norm_dbar_le (f : ℂ → ℂ) (z : ℂ) : ‖dbar f z‖ ≤ ‖fderiv ℝ f z‖ := by
  have h1 := (fderiv ℝ f z).le_opNorm 1
  have hI := (fderiv ℝ f z).le_opNorm I
  rw [norm_one, mul_one] at h1
  rw [norm_I, mul_one] at hI
  have h := norm_add_le (fderiv ℝ f z 1) (I * fderiv ℝ f z I)
  rw [norm_mul, norm_I, one_mul] at h
  rw [dbar, norm_mul]
  norm_num
  linarith

/-- **The cutoff.** For `R` large there is a `C¹` function with values in the unit disc, equal to
`1` near `a` and to `0` for `|z| ≥ R`, with `|∂̄χ| ≤ C/ρ`, such that `χ ≠ 1` inside the disc and
`∂̄χ ≠ 0` only happen in the layer `|R - |z|| ≤ K ρ(z)`. -/
theorem exists_cutoff {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) (a : ℂ) :
    ∃ K C R₀ : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ R : ℝ, R₀ ≤ R → ∃ χ : ℂ → ℂ,
      ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ closedBall 0 R ∧ χ =ᶠ[𝓝 a] 1 ∧
      (∀ z, ‖χ z‖ ≤ 1) ∧ (∀ z, R ≤ ‖z‖ → χ z = 0) ∧
      (∀ z, ‖z‖ < R → χ z ≠ 1 → |R - ‖z‖| ≤ K * massRadius μ z) ∧
      (∀ z, ‖dbar χ z‖ ≤ C / massRadius μ z) ∧
      (∀ z, dbar χ z ≠ 0 → |R - ‖z‖| ≤ K * massRadius μ z) := by
  obtain ⟨M, hM0, hM, hMsupp⟩ := exists_deriv_smoothTransition_le
  obtain ⟨K₀, hK1, hK⟩ := smoothedDens_bounds Cd
  obtain ⟨D, hD, hDb⟩ := smoothedDens_deriv_bounds Cd
  set S := smoothedDens μ
  have hK0 : 0 < K₀ := one_pos.trans_le hK1
  have hSpos (z : ℂ) : 0 < S z := by
    have := hμ.massRadius_pos z
    exact (show (0 : ℝ) < K₀⁻¹ / massRadius μ z ^ 2 by positivity).trans_le (hK μ hμ z).1
  have hsqrt (z : ℂ) : (√(S z))⁻¹ ≤ √K₀ * massRadius μ z := by
    have hρ := hμ.massRadius_pos z
    have h : (√K₀ * massRadius μ z)⁻¹ ≤ √(S z) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [inv_pow, mul_pow, Real.sq_sqrt hK0.le, mul_inv, ← div_eq_mul_inv]
      exact (hK μ hμ z).1
    exact inv_le_of_inv_le₀ (by positivity) h
  have hSsm : ContDiff ℝ 1 S := (contDiff_smoothedDens hμ).of_le (mod_cast le_top)
  -- a lower bound of `S` near `a`
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall a 1).exists_isMinOn
    (nonempty_closedBall.2 zero_le_one) hSsm.continuous.continuousOn
  set m := √(S y)
  have hm0 : 0 < m := Real.sqrt_pos.2 (hSpos y)
  refine ⟨√K₀, M * (D * K₀ / 2 + 2 * √K₀), max (2 * (‖a‖ + 1)) (2 / m), Real.sqrt_nonneg _,
    by positivity, fun R hR ↦ ?_⟩
  have hRa : 2 * (‖a‖ + 1) ≤ R := (le_max_left _ _).trans hR
  have hRm : 2 / m ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hRa
  set u : ℂ → ℝ := fun z ↦ (R ^ 2 - ‖z‖ ^ 2) * √(S z) / R with hu
  set χ : ℂ → ℂ := fun z ↦ (Real.smoothTransition (u z) : ℂ) with hχ
  have husm : ContDiff ℝ 1 u :=
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).mul
      (hSsm.sqrt fun z ↦ (hSpos z).ne')).div_const R
  have hχsm : ContDiff ℝ 1 χ :=
    ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp husm)
  have hout (z : ℂ) (hz : R ≤ ‖z‖) : χ z = 0 := by
    have h : u z ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ?_
        (Real.sqrt_nonneg _)) hR0.le
      nlinarith
    simp only [hχ, Real.smoothTransition.zero_of_nonpos h, ofReal_zero]
  have hsupp : Function.support χ ⊆ closedBall 0 R := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    exact le_of_not_gt fun h ↦ hz (hout z h.le)
  have htsupp : tsupport χ ⊆ closedBall 0 R := closure_minimal hsupp isClosed_closedBall
  -- the layer
  have hlayer (z : ℂ) (hz : ‖z‖ ≤ R) (h : u z ≤ 1) :
      |R - ‖z‖| ≤ √K₀ * massRadius μ z := by
    have hsq : 0 < √(S z) := Real.sqrt_pos.2 (hSpos z)
    rw [abs_of_nonneg (sub_nonneg.2 hz)]
    refine le_trans ?_ (hsqrt z)
    rw [← one_div, le_div_iff₀ hsq]
    rw [hu, div_le_one hR0] at h
    have : (R - ‖z‖) * R ≤ R ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have := mul_le_mul_of_nonneg_right this hsq.le
    nlinarith
  -- the derivative
  have hder (z : ℂ) : ‖dbar χ z‖ ≤
      ‖deriv Real.smoothTransition (u z)‖ * ‖fderiv ℝ u z‖ := by
    have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (u z)) (u z) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have h2 : HasFDerivAt χ (ofRealCLM.comp
        (deriv Real.smoothTransition (u z) • fderiv ℝ u z)) z :=
      ofRealCLM.hasFDerivAt.comp z
        (h1.comp_hasFDerivAt z (husm.differentiable one_ne_zero z).hasFDerivAt)
    refine (norm_dbar_le χ z).trans ?_
    rw [h2.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ofRealCLM_norm, one_mul, norm_smul]
  have hgrad (z : ℂ) (h : u z ∈ Icc (0 : ℝ) 1) (hz : ‖z‖ ≤ R) :
      ‖fderiv ℝ u z‖ ≤ (D * K₀ / 2 + 2 * √K₀) / massRadius μ z := by
    have hρ := hμ.massRadius_pos z
    have hsq : 0 < √(S z) := Real.sqrt_pos.2 (hSpos z)
    set N : ℂ →L[ℝ] ℝ := 2 • innerSL ℝ z with hN
    set L := fderiv ℝ S z
    have h1 : HasFDerivAt (fun w : ℂ ↦ R ^ 2 - ‖w‖ ^ 2) (-N) z :=
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub _
    have h2 : HasFDerivAt (fun w ↦ √(S w)) ((1 / (2 * √(S z))) • L) z :=
      (hSsm.differentiable one_ne_zero z).hasFDerivAt.sqrt (hSpos z).ne'
    have h3 : HasFDerivAt u (R⁻¹ • ((R ^ 2 - ‖z‖ ^ 2) • ((1 / (2 * √(S z))) • L) +
        √(S z) • (-N))) z := by
      simp only [hu, div_eq_inv_mul _ R]
      exact (h1.mul h2).const_mul R⁻¹
    have hN' : ‖N‖ ≤ 2 * R := by
      rw [hN]
      refine (norm_nsmul_le (n := 2) (a := innerSL ℝ z)).trans ?_
      rw [innerSL_apply_norm]
      push_cast
      linarith
    have hfac0 : 0 ≤ R ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hfac : R ^ 2 - ‖z‖ ^ 2 ≤ R / √(S z) := by
      rw [le_div_iff₀ hsq]
      have := h.2
      rwa [hu, div_le_one hR0] at this
    have hb : ‖fderiv ℝ u z‖ ≤ ‖L‖ / (2 * S z) + 2 * √(S z) := by
      rw [h3.fderiv, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, inv_mul_le_iff₀ hR0]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg hfac0,
        Real.norm_of_nonneg hsq.le, Real.norm_of_nonneg (by positivity)]
      calc (R ^ 2 - ‖z‖ ^ 2) * (1 / (2 * √(S z)) * ‖L‖) + √(S z) * ‖N‖
          ≤ R / √(S z) * (1 / (2 * √(S z)) * ‖L‖) + √(S z) * (2 * R) := by gcongr
        _ = R * (‖L‖ / (2 * (√(S z) * √(S z))) + 2 * √(S z)) := by
          field_simp
        _ = R * (‖L‖ / (2 * S z) + 2 * √(S z)) := by
          rw [Real.mul_self_sqrt (hSpos z).le]
    have hLb : ‖L‖ ≤ D / massRadius μ z ^ 3 := (hDb μ hμ z).1
    have h4 : ‖L‖ / (2 * S z) ≤ D * K₀ / 2 / massRadius μ z := by
      rw [div_le_iff₀ (mul_pos two_pos (hSpos z))]
      refine hLb.trans ?_
      have h5 := mul_le_mul_of_nonneg_left (hK μ hμ z).1
        (show 0 ≤ D * K₀ / massRadius μ z by positivity)
      calc D / massRadius μ z ^ 3 = D * K₀ / massRadius μ z * (K₀⁻¹ / massRadius μ z ^ 2) := by
            field_simp
        _ ≤ D * K₀ / massRadius μ z * S z := h5
        _ = D * K₀ / 2 / massRadius μ z * (2 * S z) := by ring
    have h6 : √(S z) ≤ √K₀ / massRadius μ z := by
      rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt hK0.le]
      exact (hK μ hμ z).2
    refine hb.trans ?_
    rw [add_div, mul_div_assoc 2]
    gcongr
  have hdne (z : ℂ) (h : dbar χ z ≠ 0) : u z ∈ Icc (0 : ℝ) 1 ∧ ‖z‖ ≤ R := by
    constructor
    · refine hMsupp _ fun h0 ↦ h (norm_le_zero_iff.1 ((hder z).trans ?_))
      rw [h0, norm_zero, zero_mul]
    · have : z ∈ tsupport χ := by_contra fun h' ↦
        h (image_eq_zero_of_notMem_tsupport fun h'' ↦ h' (tsupport_dbar_subset χ h''))
      exact mem_closedBall_zero_iff.1 (htsupp this)
  refine ⟨χ, hχsm, ?_, htsupp, ?_, fun z ↦ ?_, hout, fun z hz h ↦ ?_, fun z ↦ ?_,
    fun z h ↦ ?_⟩
  · exact (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (isClosed_tsupport _) htsupp
  · filter_upwards [ball_mem_nhds a one_pos] with z hz
    have h1 : m ≤ √(S z) := Real.sqrt_le_sqrt (hy (ball_subset_closedBall hz))
    have h2 : ‖z‖ ≤ ‖a‖ + 1 := by
      have := norm_le_norm_add_norm_sub' z a
      rw [mem_ball, dist_eq_norm] at hz
      linarith
    have h3 : 1 ≤ u z := by
      rw [hu, one_le_div hR0]
      have h4 : R ≤ (R ^ 2 - ‖z‖ ^ 2) * m := by
        have h5 : 2 ≤ R * m := (div_le_iff₀ hm0).1 hRm
        have : ‖z‖ ≤ R / 2 := by linarith
        have h7 : 3 / 4 * R ^ 2 ≤ R ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
        have := mul_le_mul_of_nonneg_right h7 hm0.le
        nlinarith
      refine h4.trans (mul_le_mul_of_nonneg_left h1 ?_)
      nlinarith [norm_nonneg z, norm_nonneg a]
    simp only [hχ, Real.smoothTransition.one_of_one_le h3, ofReal_one, Pi.one_apply]
  · simp only [hχ, norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · refine hlayer z hz.le (le_of_not_ge fun h1 ↦ h ?_)
    simp only [hχ, Real.smoothTransition.one_of_one_le h1, ofReal_one]
  · have hρ := hμ.massRadius_pos z
    by_cases h : dbar χ z = 0
    · rw [h, norm_zero]
      positivity
    obtain ⟨h1, h2⟩ := hdne z h
    rw [mul_div_assoc]
    exact (hder z).trans (mul_le_mul (hM _) (hgrad z h1 h2) (norm_nonneg _) hM0)
  · obtain ⟨h1, h2⟩ := hdne z h
    exact hlayer z h2 h1.2

end FockTraces
