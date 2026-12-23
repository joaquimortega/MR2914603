/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.CauchyTransform

/-!
# The Beurling transform on test functions

For `f` with compact support the Cauchy transform `u` of `f` satisfies `∂̄u = f` and
`∂u = C(∂f)`; off the support `∂u` is given by the kernel `-π⁻¹ (ζ - z)⁻²`; and
`‖∂u‖₂ = ‖f‖₂`.  These are used for the Beurling–Ahlfors transform (15) of the paper.

The isometry is proved by two integrations by parts.  The first, of `f ū`, needs no cutoff; in the
second a cutoff at scale `R` is used, and the error term tends to `0` because `u = O(1/|z|)` and
`∂u = O(1/|z|²)` at infinity.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit TauCeti
open scoped ENNReal NNReal Real ContDiff ComplexConjugate

public section

namespace FockTraces.Beurling

variable {f : ℂ → ℂ}

/-- `∂(Cf) = C(∂f)` for compactly supported `C¹` data. -/
theorem dz_cauchyTransform (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    dz (cauchyTransform f) = cauchyTransform (dz f) := by
  funext w
  have hcont (v : ℂ) : Continuous fun z ↦ fderiv ℝ f z v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsupp (v : ℂ) : HasCompactSupport fun z ↦ fderiv ℝ f z v := hc.fderiv_apply ℝ v
  have h : dz f = (1 / 2 : ℂ) • ((fun z ↦ fderiv ℝ f z 1) + (-I) • fun z ↦ fderiv ℝ f z I) := by
    funext z
    simp only [dz, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [h, cauchyTransform_smul, cauchyTransform_add (hcont 1) (hsupp 1)
    ((hcont I).const_smul (-I)) ((hsupp I).smul_left (f := fun _ ↦ -I)), cauchyTransform_smul]
  simp only [dz, hc.fderiv_cauchyTransform_apply hf, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- Off the support, `∂(Cf)` is given by the Beurling kernel. -/
theorem dz_cauchyTransform_of_notMem_tsupport (hf : Integrable f) {w : ℂ} (hw : w ∉ tsupport f) :
    dz (cauchyTransform f) w = -((π : ℂ)⁻¹ * ∫ z, f z / (w - z) ^ 2) := by
  have h := hasDerivAt_cauchyTransform_of_notMem_tsupport hf hw
  rw [dz_eq_deriv h.differentiableAt, h.deriv]
  simp only [smul_eq_mul, ← div_eq_inv_mul]

private theorem norm_integral_div_pow_le (hf : Integrable f) {r : ℝ}
    (hs : tsupport f ⊆ closedBall 0 r) (n : ℕ) {w : ℂ} (hw : 2 * r < ‖w‖) :
    ‖∫ z, f z / (w - z) ^ n‖ ≤ (∫ z, ‖f z‖) * (2 / ‖w‖) ^ n := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hf.norm.mul_const _) (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ tsupport f
  · have hzr : ‖z‖ ≤ r := by simpa using hs hz
    have hr : 0 ≤ r := (norm_nonneg z).trans hzr
    have hw0 : 0 < ‖w‖ := by linarith
    have h : ‖w‖ / 2 ≤ ‖w - z‖ := by
      have := norm_sub_norm_le w z
      linarith
    rw [norm_div, norm_pow, div_eq_mul_inv, ← inv_pow]
    gcongr
    rw [← inv_div]
    exact inv_anti₀ (by positivity) h
  · rw [image_eq_zero_of_notMem_tsupport hz]
    simp

private theorem integral_dz_dbar_eq_zero {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) :
    (∫ z, dz F z) = 0 ∧ (∫ z, dbar F z) = 0 := by
  have hint (v : ℂ) : Integrable fun z ↦ fderiv ℝ F z v :=
    ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have h0 (v : ℂ) : ∫ z, fderiv ℝ F z v = 0 := by
    have hFi : Integrable F := hF.continuous.integrable_of_hasCompactSupport hc
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
      (f := fun _ ↦ (1 : ℂ)) (g := F) (by simp) (by simpa using hint v) (by simpa using hFi)
      (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ hF.differentiable one_ne_zero x)
    simpa using this
  constructor
  · simp only [dz]
    rw [integral_const_mul, integral_sub (hint 1) ((hint I).const_mul I), integral_const_mul,
      h0, h0]
    simp
  · simp only [dbar]
    rw [integral_const_mul, integral_add (hint 1) ((hint I).const_mul I), integral_const_mul,
      h0, h0]
    simp

/-- Integration by parts for `∂`, for compactly supported `C¹` data. -/
theorem integral_dz_mul_eq_neg {g : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport f) : ∫ z, dz f z * g z = -∫ z, f z * dz g z := by
  have h1 : Integrable fun z ↦ dz f z * g z :=
    ((contDiff_dz (m := 0) hf (by simp)).continuous.mul
      hg.continuous).integrable_of_hasCompactSupport (hasCompactSupport_dz hc).mul_right
  have h2 : Integrable fun z ↦ f z * dz g z :=
    (hf.continuous.mul (contDiff_dz (m := 0) hg (by simp)).continuous
      ).integrable_of_hasCompactSupport hc.mul_right
  rw [eq_neg_iff_add_eq_zero, ← integral_add h1 h2,
    ← (integral_dz_dbar_eq_zero (hf.mul hg) hc.mul_right).1]
  congr 1 with z
  exact (dz_mul (hf.differentiable one_ne_zero z) (hg.differentiable one_ne_zero z)).symm

/-- If the integrals of `g ≥ 0` against the dilates of a bump function converge to `c`, then
`g` is integrable with integral `c`. -/
private theorem integrable_of_tendsto_integral_cutoff (χ : ContDiffBump (0 : ℂ)) {g : ℂ → ℝ}
    (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z) {c : ℝ}
    (hlim : Tendsto (fun R : ℝ ↦ ∫ z, χ (R⁻¹ • z) * g z) atTop (𝓝 c)) :
    Integrable g ∧ ∫ z, g z = c := by
  have hpt (z : ℂ) : Tendsto (fun R : ℝ ↦ χ (R⁻¹ • z) * g z) atTop (𝓝 (g z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (‖z‖ / χ.rIn)] with R hR hzR
    have : R⁻¹ • z ∈ closedBall (0 : ℂ) χ.rIn := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
        inv_mul_le_iff₀ hR]
      exact (div_le_iff₀ χ.rIn_pos).1 hzR
    rw [χ.one_of_mem_closedBall this, one_mul]
  have hcont (R : ℝ) : Continuous fun z ↦ χ (R⁻¹ • z) * g z :=
    (χ.continuous.comp (continuous_const_smul _)).mul hg
  have hnn (R : ℝ) (z : ℂ) : 0 ≤ χ (R⁻¹ • z) * g z := mul_nonneg χ.nonneg (hg0 _)
  have hint : Integrable g := by
    refine ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hg0)).2 ?_⟩
    have hF : ∫⁻ z, ENNReal.ofReal (g z) ≤ ENNReal.ofReal c := by
      calc ∫⁻ z, ENNReal.ofReal (g z)
          = ∫⁻ z, liminf (fun R : ℝ ↦ ENNReal.ofReal (χ (R⁻¹ • z) * g z)) atTop :=
            lintegral_congr fun z ↦ (ENNReal.tendsto_ofReal (hpt z)).liminf_eq.symm
        _ ≤ liminf (fun R : ℝ ↦ ∫⁻ z, ENNReal.ofReal (χ (R⁻¹ • z) * g z)) atTop :=
            lintegral_liminf_le' fun R ↦ (hcont R).measurable.ennreal_ofReal.aemeasurable
        _ = ENNReal.ofReal c := by
            refine ((ENNReal.tendsto_ofReal hlim).congr' ?_).liminf_eq
            filter_upwards [eventually_gt_atTop 0] with R hR
            refine ofReal_integral_eq_lintegral_ofReal ?_ (.of_forall (hnn R))
            exact (hcont R).integrable_of_hasCompactSupport
              (((χ.hasCompactSupport.comp_smul (inv_ne_zero hR.ne'))).mul_right)
    exact hF.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, tendsto_nhds_unique ?_ hlim⟩
  refine tendsto_integral_filter_of_dominated_convergence g
    (.of_forall fun R ↦ (hcont R).aestronglyMeasurable) (.of_forall fun R ↦ .of_forall fun z ↦ ?_)
    hint (.of_forall hpt)
  rw [Real.norm_of_nonneg (hnn R z)]
  exact mul_le_of_le_one_left (hg0 _) χ.le_one

/-- The first integration by parts: `∫ ∂f ū = -∫ |f|²` for `u = Cf`. -/
private theorem integral_dz_mul_conj_cauchyTransform (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    ∫ z, dz f z * conj (cauchyTransform f z) = -∫ z, ((‖f z‖ ^ 2 : ℝ) : ℂ) := by
  have hu : ContDiff ℝ 1 (cauchyTransform f) := hc.contDiff_cauchyTransform (n := 1) hf
  have hcu : ContDiff ℝ 1 (fun z ↦ conj (cauchyTransform f z)) := conjCLE.contDiff.comp hu
  rw [integral_dz_mul_eq_neg hf hcu hc]
  congr 2 with z
  rw [dz_conj, show dbar (cauchyTransform f) z = f z from dbar_cauchyTransform hf hc z, mul_conj']
  push_cast
  ring

/-- The second integration by parts: for a cutoff `χ` which is `1` on the support of `f`,
`∫ χ |∂u|² = ∫ |f|² - ∫ ∂̄χ ∂u ū`, where `u = Cf`. -/
private theorem integral_mul_normSq_dz_cauchyTransform (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {χ : ℂ → ℂ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hχ1 : ∀ z ∈ tsupport f, χ z = 1) :
    (∫ z, χ z * ((‖dz (cauchyTransform f) z‖ ^ 2 : ℝ) : ℂ)) =
      (∫ z, ((‖f z‖ ^ 2 : ℝ) : ℂ)) -
        ∫ z, dbar χ z * dz (cauchyTransform f) z * conj (cauchyTransform f z) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast le_top)
  set u := cauchyTransform f
  set v := dz u with hv
  have hdf : ContDiff ℝ 1 (dz f) := contDiff_dz hf (by exact WithTop.coe_le_coe.2 le_top)
  have hdfc : HasCompactSupport (dz f) := hasCompactSupport_dz hc
  have hu1 : ContDiff ℝ 1 u := hc.contDiff_cauchyTransform (n := 1) hf1
  have hvC : v = cauchyTransform (dz f) := dz_cauchyTransform hf1 hc
  have hv1 : ContDiff ℝ 1 v := hvC ▸ hdfc.contDiff_cauchyTransform (n := 1) hdf
  have hvd : Differentiable ℝ v := hv1.differentiable one_ne_zero
  have hdbv (z : ℂ) : dbar v z = dz f z := by rw [hvC]; exact dbar_cauchyTransform hdf hdfc z
  have hcu : ContDiff ℝ 1 (fun z ↦ conj (u z)) := conjCLE.contDiff.comp hu1
  have hcud (z : ℂ) : DifferentiableAt ℝ (fun w ↦ conj (u w)) z :=
    hcu.differentiable one_ne_zero z
  have hdzfu : Integrable fun z ↦ dz f z * conj (u z) :=
    (hdf.continuous.mul hcu.continuous).integrable_of_hasCompactSupport hdfc.mul_right
  have h1 : ∫ z, dz f z * conj (u z) = -∫ z, ((‖f z‖ ^ 2 : ℝ) : ℂ) :=
    integral_dz_mul_conj_cauchyTransform hf1 hc
  have hvv : Integrable fun z ↦ χ z * ((‖v z‖ ^ 2 : ℝ) : ℂ) :=
    (hχ.continuous.mul (continuous_ofReal.comp (hv1.continuous.norm.pow 2))
      ).integrable_of_hasCompactSupport hχc.mul_right
  have herr : Integrable fun z ↦ dbar χ z * v z * conj (u z) :=
    (((continuous_dbar hχ).mul hv1.continuous).mul
      hcu.continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_dbar hχc).mul_right.mul_right)
  have h0 := (integral_dz_dbar_eq_zero ((hχ.mul hv1).mul hcu) hχc.mul_right.mul_right).2
  have e : (fun z ↦ dbar (fun w ↦ χ w * v w * conj (u w)) z) = fun z ↦
      dbar χ z * v z * conj (u z) + dz f z * conj (u z) + χ z * ((‖v z‖ ^ 2 : ℝ) : ℂ) := by
    funext z
    have hd := hχ.differentiable one_ne_zero z
    rw [dbar_mul (f := fun w ↦ χ w * v w) (hd.mul (hvd z)) (hcud z),
      dbar_mul hd (hvd z), dbar_conj, hdbv, ← hv]
    have hsupp : χ z * dz f z = dz f z := by
      by_cases hz : z ∈ tsupport f
      · rw [hχ1 z hz, one_mul]
      · rw [dz_eq_zero_of_notMem_tsupport hz, mul_zero]
    push_cast
    rw [← mul_conj']
    linear_combination conj (u z) * hsupp
  have h3 : (∫ z, dbar (fun w ↦ χ w * v w * conj (u w)) z) =
      (∫ z, dbar χ z * v z * conj (u z)) + (∫ z, dz f z * conj (u z)) +
        ∫ z, χ z * ((‖v z‖ ^ 2 : ℝ) : ℂ) := by
    rw [e, integral_add _ hvv, integral_add herr hdzfu]
    exact herr.add hdzfu
  linear_combination h0 - h3 - h1

/-- The bump function equal to `1` on the unit disc and supported in the disc of radius `2`. -/
private noncomputable def bump : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cutoff at scale `R`. -/
private noncomputable def cutoffAt (R : ℝ) (z : ℂ) : ℂ := (bump (R⁻¹ • z) : ℂ)

private theorem contDiff_ofReal_bump : ContDiff ℝ 1 fun z ↦ (bump z : ℂ) :=
  ofRealCLM.contDiff.comp bump.contDiff

private theorem hasCompactSupport_ofReal_bump : HasCompactSupport fun z ↦ (bump z : ℂ) :=
  bump.hasCompactSupport.comp_left (g := ofReal) ofReal_zero

private theorem contDiff_cutoffAt (R : ℝ) : ContDiff ℝ 1 (cutoffAt R) :=
  contDiff_ofReal_bump.comp (contDiff_const_smul _)

private theorem hasCompactSupport_cutoffAt {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (cutoffAt R) :=
  hasCompactSupport_ofReal_bump.comp_smul (inv_ne_zero hR.ne')

private theorem cutoffAt_eventuallyEq_one {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ < R) :
    cutoffAt R =ᶠ[𝓝 z] fun _ ↦ 1 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
  have : R⁻¹ • y ∈ closedBall (0 : ℂ) bump.rIn := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
      inv_mul_le_iff₀ hR]
    simpa [bump] using le_of_lt hy
  change (bump (R⁻¹ • y) : ℂ) = 1
  rw [bump.one_of_mem_closedBall this, ofReal_one]

private theorem norm_le_of_mem_tsupport_cutoffAt {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∈ tsupport (cutoffAt R)) : ‖z‖ ≤ 2 * R := by
  have h : R⁻¹ • z ∈ tsupport fun w ↦ (bump w : ℂ) :=
    tsupport_comp_subset_preimage (fun w ↦ (bump w : ℂ)) (continuous_const_smul R⁻¹) hz
  have h' : R⁻¹ • z ∈ tsupport (bump : ℂ → ℝ) := tsupport_comp_subset ofReal_zero _ h
  rw [bump.tsupport_eq, mem_closedBall_zero_iff, norm_smul, norm_inv,
    Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR] at h'
  simpa [bump, mul_comm] using h'

private theorem exists_norm_dbar_cutoffAt_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 0 < R → ∀ z, ‖dbar (cutoffAt R) z‖ ≤ M * R⁻¹ := by
  obtain ⟨M, hM⟩ := (contDiff_ofReal_bump.continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support (hasCompactSupport_ofReal_bump.fderiv ℝ)
  refine ⟨M, (norm_nonneg _).trans (hM 0), fun R hR z ↦ ?_⟩
  have e : fderiv ℝ (cutoffAt R) z = R⁻¹ • fderiv ℝ (fun w ↦ (bump w : ℂ)) (R⁻¹ • z) := by
    rw [show cutoffAt R = fun y ↦ (fun w ↦ (bump w : ℂ)) (R⁻¹ • y) from rfl]
    exact fderiv_comp_smul (𝕜 := ℝ) (f := fun w ↦ (bump w : ℂ)) (x := z) R⁻¹
  have hb (w : ℂ) (hw : ‖w‖ = 1) : ‖fderiv ℝ (cutoffAt R) z w‖ ≤ M * R⁻¹ := by
    rw [e, _root_.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, mul_comm M]
    gcongr
    simpa [hw] using (fderiv ℝ (fun w ↦ (bump w : ℂ)) (R⁻¹ • z)).le_of_opNorm_le (hM _) w
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [dbar, norm_mul, h12]
  have hI' : ‖I * fderiv ℝ (cutoffAt R) z I‖ ≤ M * R⁻¹ := by
    rw [norm_mul, norm_I, one_mul]
    exact hb I norm_I
  have := norm_add_le_of_le (hb 1 norm_one) hI'
  linarith

/-- `Cf = O(1/|z|)` at infinity. -/
private theorem norm_cauchyTransform_le_div (hf : Integrable f) {r : ℝ}
    (hr : tsupport f ⊆ closedBall 0 r) {z : ℂ} (hz : 2 * r < ‖z‖) :
    ‖cauchyTransform f z‖ ≤ π⁻¹ * ((∫ z, ‖f z‖) * 2) / ‖z‖ := by
  have h := norm_integral_div_pow_le hf hr 1 hz
  simp only [pow_one] at h
  have e : cauchyTransform f z = (π : ℂ)⁻¹ * ∫ x, f x / (z - x) := by
    rw [cauchyTransform_apply]
    simp only [smul_eq_mul, ← div_eq_inv_mul]
  rw [e, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_div_assoc,
    mul_div_assoc]
  gcongr

/-- `∂(Cf) = O(1/|z|²)` at infinity. -/
private theorem norm_dz_cauchyTransform_le_div (hf : Integrable f) {r : ℝ}
    (hr : tsupport f ⊆ closedBall 0 r) {z : ℂ} (hz : 2 * r < ‖z‖) (hz' : z ∉ tsupport f) :
    ‖dz (cauchyTransform f) z‖ ≤ π⁻¹ * ((∫ z, ‖f z‖) * 4) / ‖z‖ ^ 2 := by
  have h := norm_integral_div_pow_le hf hr 2 hz
  rw [dz_cauchyTransform_of_notMem_tsupport hf hz', norm_neg, norm_mul, norm_inv,
    norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_div_assoc, mul_div_assoc]
  gcongr
  refine h.trans_eq ?_
  ring

/-- The error term of the second integration by parts tends to `0`. -/
private theorem tendsto_integral_dbar_cutoffAt (hfi : Integrable f) (hc : HasCompactSupport f) :
    Tendsto (fun R : ℝ ↦ ∫ z, dbar (cutoffAt R) z * dz (cauchyTransform f) z *
      conj (cauchyTransform f z)) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨M, hM0, hM⟩ := exists_norm_dbar_cutoffAt_le
  set u := cauchyTransform f
  set v := dz u
  set A : ℝ := π⁻¹ * ((∫ z, ‖f z‖) * 2)
  set B : ℝ := π⁻¹ * ((∫ z, ‖f z‖) * 4)
  have : 0 ≤ ∫ z, ‖f z‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have : 0 ≤ A := by positivity
  have : 0 ≤ B := by positivity
  refine squeeze_zero_norm' (a := fun R : ℝ ↦ M * B * A * (π * 4) * R⁻¹ ^ 2) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (2 * r)] with R hR hrR
    have hbd (z : ℂ) : ‖dbar (cutoffAt R) z * v z * conj (u z)‖ ≤
        (closedBall (0 : ℂ) (2 * R)).indicator (fun _ ↦ M * B * A * R⁻¹ ^ 4) z := by
      by_cases hz : z ∈ tsupport (cutoffAt R)
      swap
      · rw [dbar_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) _
      rw [indicator_of_mem (mem_closedBall_zero_iff.2 (norm_le_of_mem_tsupport_cutoffAt hR hz))]
      rcases lt_or_ge ‖z‖ R with h | h
      · rw [dbar_congr (cutoffAt_eventuallyEq_one hR h), dbar_const, zero_mul, zero_mul, norm_zero]
        positivity
      have h2r : 2 * r < ‖z‖ := lt_of_lt_of_le hrR h
      have hzf : z ∉ tsupport f := fun hz' ↦ by
        have : ‖z‖ ≤ r := by simpa using hr hz'
        linarith [norm_nonneg z]
      have hv' : ‖v z‖ ≤ B * R⁻¹ ^ 2 := by
        rw [inv_pow, ← div_eq_mul_inv]
        exact (norm_dz_cauchyTransform_le_div hfi hr h2r hzf).trans (by gcongr)
      have hu' : ‖u z‖ ≤ A * R⁻¹ := by
        rw [← div_eq_mul_inv]
        exact (norm_cauchyTransform_le_div hfi hr h2r).trans (by gcongr)
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      calc ‖dbar (cutoffAt R) z‖ * ‖v z‖ * ‖u z‖
          ≤ M * R⁻¹ * (B * R⁻¹ ^ 2) * (A * R⁻¹) := by
            gcongr
            exact hM R hR z
        _ = M * B * A * R⁻¹ ^ 4 := by ring
    refine (norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)) (.of_forall hbd)).trans_eq ?_
    rw [integral_indicator_const _ measurableSet_closedBall, measureReal_def,
      Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi, smul_eq_mul]
    field_simp
    ring
  · have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
    simpa using this.const_mul (M * B * A * (π * 4))

/-- **The Beurling transform is an isometry** on test functions: `∫ |∂Cf|² = ∫ |f|²`. -/
theorem integral_normSq_dz_cauchyTransform (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun z ↦ ‖dz (cauchyTransform f) z‖ ^ 2) ∧
      ∫ z, ‖dz (cauchyTransform f) z‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast le_top)
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  set v := dz (cauchyTransform f) with hv
  have hdf : ContDiff ℝ 1 (dz f) := contDiff_dz hf (by exact WithTop.coe_le_coe.2 le_top)
  have hv1 : ContDiff ℝ 1 v := by
    rw [hv, dz_cauchyTransform hf1 hc]
    exact (hasCompactSupport_dz hc).contDiff_cauchyTransform (n := 1) hdf
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hlim : Tendsto (fun R : ℝ ↦ ∫ z, bump (R⁻¹ • z) * ‖v z‖ ^ 2) atTop
      (𝓝 (∫ z, ‖f z‖ ^ 2)) := by
    have h : Tendsto (fun R : ℝ ↦ ∫ z, cutoffAt R z * ((‖v z‖ ^ 2 : ℝ) : ℂ)) atTop
        (𝓝 ((∫ z, ((‖f z‖ ^ 2 : ℝ) : ℂ)) - 0)) := by
      refine (tendsto_const_nhds.sub (tendsto_integral_dbar_cutoffAt hfi hc)).congr' ?_
      filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop r] with R hR hrR
      refine (integral_mul_normSq_dz_cauchyTransform hf hc (contDiff_cutoffAt R)
        (hasCompactSupport_cutoffAt hR) fun z hz ↦ ?_).symm
      have : ‖z‖ < R := lt_of_le_of_lt (by simpa using hr hz) hrR
      exact (cutoffAt_eventuallyEq_one hR this).self_of_nhds
    have e (R : ℝ) : (∫ z, cutoffAt R z * ((‖v z‖ ^ 2 : ℝ) : ℂ)) =
        ((∫ z, bump (R⁻¹ • z) * ‖v z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      simp only [cutoffAt, ofReal_mul]
    simp only [e, sub_zero] at h
    rw [integral_complex_ofReal] at h
    exact tendsto_ofReal_iff.1 h
  exact integrable_of_tendsto_integral_cutoff bump (hv1.continuous.norm.pow 2)
    (fun _ ↦ sq_nonneg _) hlim

end FockTraces.Beurling
