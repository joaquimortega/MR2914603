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
`‖∂u‖₂ = ‖f‖₂`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit TauCeti
open scoped ENNReal NNReal Real ContDiff ComplexConjugate

public section

namespace FockTraces.Beurling

variable {f : ℂ → ℂ}

/-- `∂f` is of class `C^m` if `f` is of class `C^n` and `m + 1 ≤ n`. -/
theorem contDiff_dz {m n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (dz f) := by
  have h := hf.fderiv_right hmn
  unfold dz
  exact contDiff_const.mul ((h.clm_apply contDiff_const).sub
    (contDiff_const.mul (h.clm_apply contDiff_const)))

/-- `∂f` is compactly supported when `f` is. -/
theorem hasCompactSupport_dz (hc : HasCompactSupport f) : HasCompactSupport (dz f) :=
  HasCompactSupport.intro hc fun _ hz ↦ dz_eq_zero_of_notMem_tsupport hz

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

/-- **The Beurling transform is an isometry** on test functions: `∫ |∂Cf|² = ∫ |f|²`. -/
theorem integral_normSq_dz_cauchyTransform (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun z ↦ ‖dz (cauchyTransform f) z‖ ^ 2) ∧
      ∫ z, ‖dz (cauchyTransform f) z‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast le_top)
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  set u := cauchyTransform f with hu
  set v := dz u with hv
  have hdf : ContDiff ℝ 1 (dz f) := contDiff_dz hf (by exact WithTop.coe_le_coe.2 le_top)
  have hdfc : HasCompactSupport (dz f) := hasCompactSupport_dz hc
  have hu1 : ContDiff ℝ 1 u := hc.contDiff_cauchyTransform (n := 1) hf1
  have hvC : v = cauchyTransform (dz f) := dz_cauchyTransform hf1 hc
  have hv1 : ContDiff ℝ 1 v := hvC ▸ hdfc.contDiff_cauchyTransform (n := 1) hdf
  have hvd : Differentiable ℝ v := hv1.differentiable one_ne_zero
  have hdbu (z : ℂ) : dbar u z = f z := dbar_cauchyTransform hf1 hc z
  have hdbv (z : ℂ) : dbar v z = dz f z := by rw [hvC]; exact dbar_cauchyTransform hdf hdfc z
  have hcu : ContDiff ℝ 1 (fun z ↦ conj (u z)) := conjCLE.contDiff.comp hu1
  have hcud (z : ℂ) : DifferentiableAt ℝ (fun w ↦ conj (u w)) z :=
    hcu.differentiable one_ne_zero z
  -- the first integration by parts
  have hdzfu : Integrable fun z ↦ dz f z * conj (u z) :=
    (hdf.continuous.mul hcu.continuous).integrable_of_hasCompactSupport hdfc.mul_right
  have hff : Integrable fun z ↦ ((‖f z‖ ^ 2 : ℝ) : ℂ) :=
    (continuous_ofReal.comp (hf.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
  have h1 : (∫ z, dz f z * conj (u z)) + ∫ z, ((‖f z‖ ^ 2 : ℝ) : ℂ) = 0 := by
    rw [← integral_add hdzfu hff, ← (integral_dz_dbar_eq_zero (hf1.mul hcu) hc.mul_right).1]
    congr 1 with z
    rw [dz_mul (hf1.differentiable one_ne_zero z) (hcud z), dz_conj, hdbu, mul_conj']
    push_cast
    ring
  -- the cutoff
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let χ : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ 1 (χ : ℂ → ℝ) := χ.contDiff
  set ψ : ℂ → ℂ := fun z ↦ (χ z : ℂ)
  have hψ1 : ContDiff ℝ 1 ψ := ofRealCLM.contDiff.comp hχ
  have hψc : HasCompactSupport ψ := χ.hasCompactSupport.comp_left (g := ofReal) ofReal_zero
  obtain ⟨M, hM⟩ := (hψ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hψc.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let χR (R : ℝ) (z : ℂ) : ℂ := ψ (R⁻¹ • z)
  have hχR1 (R : ℝ) : ContDiff ℝ 1 (χR R) := hψ1.comp (contDiff_const_smul _)
  have hχRc (R : ℝ) (hR : 0 < R) : HasCompactSupport (χR R) :=
    hψc.comp_smul (inv_ne_zero hR.ne')
  have hχR_one (R : ℝ) (hR : 0 < R) (z : ℂ) (hz : ‖z‖ < R) : χR R =ᶠ[𝓝 z] fun _ ↦ 1 := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
    have : R⁻¹ • y ∈ closedBall (0 : ℂ) χ.rIn := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
        inv_mul_le_iff₀ hR]
      simpa [χ] using le_of_lt hy
    change (χ (R⁻¹ • y) : ℂ) = 1
    rw [χ.one_of_mem_closedBall this, ofReal_one]
  have hvv (R : ℝ) (hR : 0 < R) : Integrable fun z ↦ χR R z * ((‖v z‖ ^ 2 : ℝ) : ℂ) :=
    ((hχR1 R).continuous.mul (continuous_ofReal.comp (hv1.continuous.norm.pow 2))
      ).integrable_of_hasCompactSupport (hχRc R hR).mul_right
  have herr (R : ℝ) (hR : 0 < R) : Integrable fun z ↦ dbar (χR R) z * v z * conj (u z) :=
    (((continuous_dbar (hχR1 R)).mul hv1.continuous).mul
      hcu.continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_dbar (hχRc R hR)).mul_right.mul_right)
  have h2 (R : ℝ) (hR : 0 < R) (hrR : r < R) : (∫ z, χR R z * ((‖v z‖ ^ 2 : ℝ) : ℂ)) =
      (∫ z, ((‖f z‖ ^ 2 : ℝ) : ℂ)) - ∫ z, dbar (χR R) z * v z * conj (u z) := by
    have h0 := (integral_dz_dbar_eq_zero (((hχR1 R).mul hv1).mul hcu)
      ((hχRc R hR).mul_right.mul_right)).2
    have e : (fun z ↦ dbar (fun w ↦ χR R w * v w * conj (u w)) z) = fun z ↦
        dbar (χR R) z * v z * conj (u z) + dz f z * conj (u z) +
          χR R z * ((‖v z‖ ^ 2 : ℝ) : ℂ) := by
      funext z
      have hd := (hχR1 R).differentiable one_ne_zero z
      rw [dbar_mul (f := fun w ↦ χR R w * v w) (hd.mul (hvd z)) (hcud z),
        dbar_mul hd (hvd z), dbar_conj, hdbv, ← hv]
      have hsupp : χR R z * dz f z = dz f z := by
        by_cases hz : z ∈ tsupport f
        · have : ‖z‖ < R := lt_of_le_of_lt (by simpa using hr hz) hrR
          rw [(hχR_one R hR z this).self_of_nhds, one_mul]
        · rw [dz_eq_zero_of_notMem_tsupport hz, mul_zero]
      push_cast
      rw [← mul_conj']
      linear_combination conj (u z) * hsupp
    have h3 : (∫ z, dbar (fun w ↦ χR R w * v w * conj (u w)) z) =
        (∫ z, dbar (χR R) z * v z * conj (u z)) + (∫ z, dz f z * conj (u z)) +
          ∫ z, χR R z * ((‖v z‖ ^ 2 : ℝ) : ℂ) := by
      rw [e, integral_add _ (hvv R hR), integral_add (herr R hR) hdzfu]
      exact (herr R hR).add hdzfu
    linear_combination h0 - h3 - h1
  -- the error term
  set A : ℝ := π⁻¹ * ((∫ z, ‖f z‖) * 2) with hA
  set B : ℝ := π⁻¹ * ((∫ z, ‖f z‖) * 4) with hB
  have : 0 ≤ ∫ z, ‖f z‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have : 0 ≤ A := by positivity
  have : 0 ≤ B := by positivity
  have hubd (z : ℂ) (hz : 2 * r < ‖z‖) : ‖u z‖ ≤ A / ‖z‖ := by
    have h := norm_integral_div_pow_le hfi hr 1 hz
    simp only [pow_one] at h
    have e : u z = (π : ℂ)⁻¹ * ∫ x, f x / (z - x) := by
      rw [hu, cauchyTransform_apply]
      simp only [smul_eq_mul, ← div_eq_inv_mul]
    rw [e, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le, hA, mul_div_assoc,
      mul_div_assoc]
    gcongr
  have hvbd (z : ℂ) (hz : 2 * r < ‖z‖) (hz' : z ∉ tsupport f) : ‖v z‖ ≤ B / ‖z‖ ^ 2 := by
    have h := norm_integral_div_pow_le hfi hr 2 hz
    rw [hv, hu, dz_cauchyTransform_of_notMem_tsupport hfi hz', norm_neg, norm_mul, norm_inv,
      norm_real, Real.norm_of_nonneg Real.pi_pos.le, hB, mul_div_assoc, mul_div_assoc]
    gcongr
    refine h.trans_eq ?_
    ring
  have herr0 : Tendsto (fun R : ℝ ↦ ∫ z, dbar (χR R) z * v z * conj (u z)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ M * B * A * (π * 4) * R⁻¹ ^ 2) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (2 * r)] with R hR hrR
      have hbd (z : ℂ) : ‖dbar (χR R) z * v z * conj (u z)‖ ≤
          (closedBall (0 : ℂ) (2 * R)).indicator (fun _ ↦ M * B * A * R⁻¹ ^ 4) z := by
        by_cases hz : z ∈ tsupport (χR R)
        swap
        · rw [dbar_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul, norm_zero]
          exact indicator_nonneg (fun _ _ ↦ by positivity) _
        have hz2 : ‖z‖ ≤ 2 * R := by
          have : R⁻¹ • z ∈ tsupport ψ := tsupport_comp_subset_preimage ψ
            (continuous_const_smul R⁻¹) hz
          have : R⁻¹ • z ∈ tsupport (χ : ℂ → ℝ) := tsupport_comp_subset ofReal_zero _ this
          rw [χ.tsupport_eq, mem_closedBall_zero_iff, norm_smul, norm_inv,
            Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR] at this
          simpa [χ, mul_comm] using this
        rw [indicator_of_mem (mem_closedBall_zero_iff.2 hz2)]
        rcases lt_or_ge ‖z‖ R with h | h
        · rw [dbar_congr (hχR_one R hR z h), dbar_const, zero_mul, zero_mul, norm_zero]
          positivity
        have hdb : ‖dbar (χR R) z‖ ≤ M * R⁻¹ := by
          have e : fderiv ℝ (χR R) z = R⁻¹ • fderiv ℝ ψ (R⁻¹ • z) := fderiv_comp_smul _
          have hb (w : ℂ) (hw : ‖w‖ = 1) : ‖fderiv ℝ (χR R) z w‖ ≤ M * R⁻¹ := by
            rw [e, _root_.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
              mul_comm M]
            gcongr
            simpa [hw] using (fderiv ℝ ψ (R⁻¹ • z)).le_of_opNorm_le (hM _) w
          have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          rw [dbar, norm_mul, h12]
          have hI' : ‖I * fderiv ℝ (χR R) z I‖ ≤ M * R⁻¹ := by
            rw [norm_mul, norm_I, one_mul]
            exact hb I norm_I
          have := norm_add_le_of_le (hb 1 norm_one) hI'
          linarith
        have h2r : 2 * r < ‖z‖ := lt_of_lt_of_le hrR h
        have hzf : z ∉ tsupport f := fun hz' ↦ by
          have : ‖z‖ ≤ r := by simpa using hr hz'
          linarith [norm_nonneg z]
        have hv' : ‖v z‖ ≤ B * R⁻¹ ^ 2 := by
          rw [inv_pow, ← div_eq_mul_inv]
          exact (hvbd z h2r hzf).trans (by gcongr)
        have hu' : ‖u z‖ ≤ A * R⁻¹ := by
          rw [← div_eq_mul_inv]
          exact (hubd z h2r).trans (by gcongr)
        rw [norm_mul, norm_mul, RCLike.norm_conj]
        calc ‖dbar (χR R) z‖ * ‖v z‖ * ‖u z‖ ≤ M * R⁻¹ * (B * R⁻¹ ^ 2) * (A * R⁻¹) := by
              gcongr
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
  have hlim : Tendsto (fun R : ℝ ↦ ∫ z, χ (R⁻¹ • z) * ‖v z‖ ^ 2) atTop
      (𝓝 (∫ z, ‖f z‖ ^ 2)) := by
    have h : Tendsto (fun R : ℝ ↦ ∫ z, χR R z * ((‖v z‖ ^ 2 : ℝ) : ℂ)) atTop
        (𝓝 ((∫ z, ((‖f z‖ ^ 2 : ℝ) : ℂ)) - 0)) := by
      refine (tendsto_const_nhds.sub herr0).congr' ?_
      filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop r] with R hR hrR
      exact (h2 R hR hrR).symm
    have e (R : ℝ) : (∫ z, χR R z * ((‖v z‖ ^ 2 : ℝ) : ℂ)) =
        ((∫ z, χ (R⁻¹ • z) * ‖v z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      simp only [χR, ψ, ofReal_mul]
    simp only [e, sub_zero] at h
    rw [integral_complex_ofReal] at h
    exact tendsto_ofReal_iff.1 h
  exact integrable_of_tendsto_integral_cutoff χ (hv1.continuous.norm.pow 2)
    (fun _ ↦ sq_nonneg _) hlim

end FockTraces.Beurling
