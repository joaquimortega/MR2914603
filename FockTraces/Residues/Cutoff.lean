/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Regularization
public import AnalysisToolkit.Complex.Wirtinger.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A cutoff at scale `ρ` near a circle

A `C¹` function equal to `1` inside the disc of radius `R`, up to a layer of width `ρ` near the
circle, equal to `0` outside the disc, with `|∂̄χ| ≤ C/ρ`.

## Implementation notes

The blueprint uses the smooth radius `ρ̃ = S^{-1/2}`, `S` the smoothed density; the cutoff is
written directly as `θ(u)`, `u = (R² - |z|²) √S(z) / R`, `θ = Real.smoothTransition`.  The bounds
of `u` and of its gradient are proved for an arbitrary `S` of the sizes of the smoothed density.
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
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [dbar, norm_mul, h2]
  linarith

/-! ### The argument `u = (R² - |z|²) √S / R` of the cutoff -/

/-- If `(R² - r²) q / R ≤ 1` and `0 ≤ r ≤ R`, then `R - r ≤ q⁻¹`. -/
private theorem sub_le_inv_of_sq_sub_mul_div_le {R r q : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (hrR : r ≤ R) (hq : 0 < q) (h : (R ^ 2 - r ^ 2) * q / R ≤ 1) : R - r ≤ q⁻¹ := by
  rw [← one_div, le_div_iff₀ hq]
  rw [div_le_one hR] at h
  have : (R - r) * R ≤ R ^ 2 - r ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_right this hq.le
  nlinarith

/-- `1 ≤ u(z)` if `|z| ≤ R/2`, `m ≤ √S(z)` and `R m ≥ 2`, `R ≥ 2`. -/
private theorem one_le_sq_sub_mul_div {R r q m : ℝ} (hR : 2 ≤ R) (hr : 0 ≤ r) (hrR : r ≤ R / 2)
    (hm : 0 ≤ m) (hRm : 2 ≤ R * m) (hmq : m ≤ q) : 1 ≤ (R ^ 2 - r ^ 2) * q / R := by
  have h7 : 3 / 4 * R ^ 2 ≤ R ^ 2 - r ^ 2 := by nlinarith
  rw [one_le_div (by linarith)]
  have h4 : R ≤ (R ^ 2 - r ^ 2) * m := by
    have := mul_le_mul_of_nonneg_right h7 hm
    nlinarith
  exact h4.trans (mul_le_mul_of_nonneg_left hmq (by nlinarith))

/-- The gradient of `u = (R² - |z|²) √S / R` where `0 ≤ u ≤ 1` and `|z| ≤ R`, if `S` and its
gradient have the sizes `ρ⁻²` and `ρ⁻³`. -/
private theorem norm_fderiv_sq_sub_mul_sqrt_div_le {S : ℂ → ℝ} {z : ℂ} {R ρ K D : ℝ}
    (hS : DifferentiableAt ℝ S z) (hρ : 0 < ρ) (hK : 0 < K) (hD : 0 ≤ D)
    (hlow : K⁻¹ / ρ ^ 2 ≤ S z) (hup : S z ≤ K / ρ ^ 2) (hL : ‖fderiv ℝ S z‖ ≤ D / ρ ^ 3)
    (hR : 0 < R) (hz : ‖z‖ ≤ R) (hu : (R ^ 2 - ‖z‖ ^ 2) * √(S z) / R ≤ 1) :
    ‖fderiv ℝ (fun w ↦ (R ^ 2 - ‖w‖ ^ 2) * √(S w) / R) z‖ ≤ (D * K / 2 + 2 * √K) / ρ := by
  have hSpos : 0 < S z := (show (0 : ℝ) < K⁻¹ / ρ ^ 2 by positivity).trans_le hlow
  have hsq : 0 < √(S z) := Real.sqrt_pos.2 hSpos
  set N : ℂ →L[ℝ] ℝ := 2 • innerSL ℝ z with hN
  set L := fderiv ℝ S z
  have h1 : HasFDerivAt (fun w : ℂ ↦ R ^ 2 - ‖w‖ ^ 2) (-N) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub _
  have h2 : HasFDerivAt (fun w ↦ √(S w)) ((1 / (2 * √(S z))) • L) z :=
    hS.hasFDerivAt.sqrt hSpos.ne'
  have h3 : HasFDerivAt (fun w ↦ (R ^ 2 - ‖w‖ ^ 2) * √(S w) / R)
      (R⁻¹ • ((R ^ 2 - ‖z‖ ^ 2) • ((1 / (2 * √(S z))) • L) + √(S z) • (-N))) z := by
    simp only [div_eq_inv_mul _ R]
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
    rwa [div_le_one hR] at hu
  have hb : ‖fderiv ℝ (fun w ↦ (R ^ 2 - ‖w‖ ^ 2) * √(S w) / R) z‖ ≤
      ‖L‖ / (2 * S z) + 2 * √(S z) := by
    rw [h3.fderiv, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg hfac0,
      Real.norm_of_nonneg hsq.le, Real.norm_of_nonneg (by positivity)]
    calc (R ^ 2 - ‖z‖ ^ 2) * (1 / (2 * √(S z)) * ‖L‖) + √(S z) * ‖N‖
        ≤ R / √(S z) * (1 / (2 * √(S z)) * ‖L‖) + √(S z) * (2 * R) := by gcongr
      _ = R * (‖L‖ / (2 * (√(S z) * √(S z))) + 2 * √(S z)) := by
        field_simp
      _ = R * (‖L‖ / (2 * S z) + 2 * √(S z)) := by
        rw [Real.mul_self_sqrt hSpos.le]
  have h4 : ‖L‖ / (2 * S z) ≤ D * K / 2 / ρ := by
    rw [div_le_iff₀ (mul_pos two_pos hSpos)]
    refine hL.trans ?_
    have h5 := mul_le_mul_of_nonneg_left hlow (show 0 ≤ D * K / ρ by positivity)
    calc D / ρ ^ 3 = D * K / ρ * (K⁻¹ / ρ ^ 2) := by
          field_simp
      _ ≤ D * K / ρ * S z := h5
      _ = D * K / 2 / ρ * (2 * S z) := by ring
  have h6 : √(S z) ≤ √K / ρ := by
    rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt hK.le]
    exact hup
  refine hb.trans ?_
  rw [add_div, mul_div_assoc 2]
  gcongr

/-- `u ≥ 1` near `a`, if `R ≥ 2 (|a| + 1)`, `√S ≥ m` on `D(a, 1)` and `R m ≥ 2`. -/
private theorem eventually_one_le_sq_sub_mul_sqrt_div {S : ℂ → ℝ} {a : ℂ} {R m : ℝ}
    (hRa : 2 * (‖a‖ + 1) ≤ R) (hm : 0 ≤ m) (hRm : 2 ≤ R * m)
    (hS : ∀ z ∈ ball a 1, m ≤ √(S z)) : ∀ᶠ z in 𝓝 a, 1 ≤ (R ^ 2 - ‖z‖ ^ 2) * √(S z) / R := by
  filter_upwards [ball_mem_nhds a one_pos] with z hz
  have h2 : ‖z‖ ≤ ‖a‖ + 1 := by
    have := norm_le_norm_add_norm_sub' z a
    rw [mem_ball, dist_eq_norm] at hz
    linarith
  exact one_le_sq_sub_mul_div (by linarith [norm_nonneg a]) (norm_nonneg z) (by linarith) hm
    hRm (hS z hz)

/-- `|∂̄(θ ∘ u)| ≤ |θ'(u)| |∇u|` for `θ = Real.smoothTransition`. -/
private theorem norm_dbar_smoothTransition_comp_le {u : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) :
    ‖dbar (fun w ↦ (Real.smoothTransition (u w) : ℂ)) z‖ ≤
      ‖deriv Real.smoothTransition (u z)‖ * ‖fderiv ℝ u z‖ := by
  have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (u z)) (u z) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h2 : HasFDerivAt (fun w ↦ (Real.smoothTransition (u w) : ℂ)) (ofRealCLM.comp
      (deriv Real.smoothTransition (u z) • fderiv ℝ u z)) z :=
    ofRealCLM.hasFDerivAt.comp z (h1.comp_hasFDerivAt z hu.hasFDerivAt)
  refine (norm_dbar_le _ z).trans ?_
  rw [h2.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ofRealCLM_norm, one_mul, norm_smul]

/-- `S^{-1/2} ≤ √K ρ` if `K⁻¹ ρ⁻² ≤ S`. -/
private theorem inv_sqrt_le_sqrt_mul {S K ρ : ℝ} (hρ : 0 < ρ) (hK : 0 < K)
    (h : K⁻¹ / ρ ^ 2 ≤ S) : (√S)⁻¹ ≤ √K * ρ := by
  refine inv_le_of_inv_le₀ (by positivity) (Real.le_sqrt_of_sq_le ?_)
  rwa [inv_pow, mul_pow, Real.sq_sqrt hK.le, mul_inv, ← div_eq_mul_inv]

/-! ### The cutoff -/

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
  have hsqrt (z : ℂ) : (√(S z))⁻¹ ≤ √K₀ * massRadius μ z :=
    inv_sqrt_le_sqrt_mul (hμ.massRadius_pos z) hK0 (hK μ hμ z).1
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
  set u : ℂ → ℝ := fun z ↦ (R ^ 2 - ‖z‖ ^ 2) * √(S z) / R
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
  have htsupp : tsupport χ ⊆ closedBall 0 R := closure_minimal (fun z hz ↦
    mem_closedBall_zero_iff.2 (le_of_not_gt fun h ↦ hz (hout z h.le))) isClosed_closedBall
  -- the layer
  have hlayer (z : ℂ) (hz : ‖z‖ ≤ R) (h : u z ≤ 1) :
      |R - ‖z‖| ≤ √K₀ * massRadius μ z := by
    rw [abs_of_nonneg (sub_nonneg.2 hz)]
    exact (sub_le_inv_of_sq_sub_mul_div_le hR0 (norm_nonneg z) hz
      (Real.sqrt_pos.2 (hSpos z)) h).trans (hsqrt z)
  -- the derivative
  have hder (z : ℂ) : ‖dbar χ z‖ ≤
      ‖deriv Real.smoothTransition (u z)‖ * ‖fderiv ℝ u z‖ :=
    norm_dbar_smoothTransition_comp_le (husm.differentiable one_ne_zero z)
  have hgrad (z : ℂ) (h : u z ≤ 1) (hz : ‖z‖ ≤ R) :
      ‖fderiv ℝ u z‖ ≤ (D * K₀ / 2 + 2 * √K₀) / massRadius μ z :=
    norm_fderiv_sq_sub_mul_sqrt_div_le (hSsm.differentiable one_ne_zero z)
      (hμ.massRadius_pos z) hK0 hD.le (hK μ hμ z).1 (hK μ hμ z).2 (hDb μ hμ z).1 hR0 hz h
  have hdne (z : ℂ) (h : dbar χ z ≠ 0) : u z ∈ Icc (0 : ℝ) 1 ∧ ‖z‖ ≤ R := by
    refine ⟨hMsupp _ fun h0 ↦ h (norm_le_zero_iff.1 ((hder z).trans ?_)), ?_⟩
    · rw [h0, norm_zero, zero_mul]
    · exact mem_closedBall_zero_iff.1 (htsupp (by_contra fun h' ↦
        h (dbar_eq_zero_of_notMem_tsupport h')))
  refine ⟨χ, hχsm, ?_, htsupp, ?_, fun z ↦ ?_, hout, fun z hz h ↦ ?_, fun z ↦ ?_,
    fun z h ↦ ?_⟩
  · exact (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (isClosed_tsupport _) htsupp
  · filter_upwards [eventually_one_le_sq_sub_mul_sqrt_div hRa hm0.le
      ((div_le_iff₀ hm0).1 hRm) fun z hz ↦ Real.sqrt_le_sqrt (hy (ball_subset_closedBall hz))]
      with z (hz : 1 ≤ u z)
    simp only [hχ, Real.smoothTransition.one_of_one_le hz, ofReal_one, Pi.one_apply]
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
    exact (hder z).trans (mul_le_mul (hM _) (hgrad z h1.2 h2) (norm_nonneg _) hM0)
  · obtain ⟨h1, h2⟩ := hdne z h
    exact hlayer z h2 h1.2

end FockTraces
