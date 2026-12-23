/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Defs
public import FockTraces.Beurling.TestFunctions

/-!
# The principal value of the Beurling transform

For `f ∈ C¹` with compact support the limit (15) exists at every point `ζ`, and its value is
`-π ∂(Cf)(ζ)`.

## Implementation notes

Green's formula on `|z - ζ| > ε` is replaced by an integration by parts on the whole plane against
a `C¹` regularization of `1 / (ζ - z)`, equal to it outside the disc of radius `ε`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit TauCeti
open scoped ENNReal NNReal Real ComplexConjugate

namespace FockTraces.Beurling

/-- The radial profile: `1 / t` for `t ≥ e`, continued in a `C¹` way below `e`. -/
private noncomputable def profile (e t : ℝ) : ℝ := e⁻¹ - ∫ s in e..t, ((max s e) ^ 2)⁻¹

private theorem continuous_profile_deriv {e : ℝ} (he : 0 < e) :
    Continuous fun s : ℝ ↦ ((max s e) ^ 2)⁻¹ :=
  ((continuous_id.max continuous_const).pow 2).inv₀ fun _ ↦
    (pow_pos (lt_max_of_lt_right he) 2).ne'

private theorem hasDerivAt_profile {e : ℝ} (he : 0 < e) (t : ℝ) :
    HasDerivAt (profile e) (-((max t e) ^ 2)⁻¹) t :=
  ((continuous_profile_deriv he).integral_hasStrictDerivAt e t).hasDerivAt.const_sub _

private theorem profile_of_le {e t : ℝ} (he : 0 < e) (ht : e ≤ t) : profile e t = t⁻¹ := by
  have h : ∫ s in e..t, ((max s e) ^ 2)⁻¹ = e⁻¹ - t⁻¹ := by
    have hpos (s : ℝ) (hs : s ∈ uIcc e t) : 0 < s := by
      rw [uIcc_of_le ht] at hs
      exact he.trans_le hs.1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ -s⁻¹)]
    · ring
    · intro s hs
      have hes : e ≤ s := by
        rw [uIcc_of_le ht] at hs
        exact hs.1
      rw [max_eq_left hes]
      exact (hasDerivAt_inv (hpos s hs).ne').neg.congr_deriv (neg_neg _)
    · exact (continuous_profile_deriv he).intervalIntegrable _ _
  rw [profile, h]
  ring

private theorem profile_of_ge {e t : ℝ} (ht : t ≤ e) :
    profile e t = e⁻¹ - (t - e) * (e ^ 2)⁻¹ := by
  have h : ∫ s in e..t, ((max s e) ^ 2)⁻¹ = ∫ _ in e..t, (e ^ 2)⁻¹ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_ge ht] at hs
    simp only [max_eq_right hs.2]
  rw [profile, h, intervalIntegral.integral_const, smul_eq_mul]

/-- The regularization of `w ↦ w⁻¹` at scale `ε`. -/
private noncomputable def regKernel (ε : ℝ) (w : ℂ) : ℂ := conj w * (profile (ε ^ 2) (‖w‖ ^ 2) : ℂ)

private theorem regKernel_of_le {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : ε ≤ ‖w‖) :
    regKernel ε w = w⁻¹ := by
  rw [regKernel, profile_of_le (pow_pos hε 2) (by gcongr), inv_def, normSq_eq_norm_sq]

private theorem norm_regKernel_le {ε : ℝ} (hε : 0 < ε) (w : ℂ) :
    ‖regKernel ε w‖ ≤ 2 * ‖w‖⁻¹ := by
  rcases le_or_gt ε ‖w‖ with h | h
  · rw [regKernel_of_le hε h, norm_inv]
    linarith [inv_nonneg.2 (norm_nonneg w)]
  rcases eq_or_ne w 0 with rfl | hw
  · simp [regKernel]
  have : 0 < ‖w‖ := norm_pos_iff.2 hw
  have : 0 < ε ^ 2 := pow_pos hε 2
  have hle : ‖w‖ ^ 2 ≤ ε ^ 2 := by gcongr
  have h0 : 0 ≤ (‖w‖ ^ 2 - ε ^ 2) * -((ε ^ 2) ^ 2)⁻¹ :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (neg_nonpos.2 (by positivity))
  have hp0 : 0 ≤ profile (ε ^ 2) (‖w‖ ^ 2) := by
    rw [profile_of_ge hle]
    have : 0 ≤ (ε ^ 2)⁻¹ := by positivity
    linarith
  have hp : profile (ε ^ 2) (‖w‖ ^ 2) ≤ 2 * (ε ^ 2)⁻¹ := by
    rw [profile_of_ge hle]
    have h1 : (ε ^ 2 - ‖w‖ ^ 2) * ((ε ^ 2) ^ 2)⁻¹ ≤ ε ^ 2 * ((ε ^ 2) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ‖w‖]) (by positivity)
    have h2 : ε ^ 2 * ((ε ^ 2) ^ 2)⁻¹ = (ε ^ 2)⁻¹ := by field_simp
    linarith
  rw [regKernel, norm_mul, RCLike.norm_conj, norm_real, Real.norm_of_nonneg hp0]
  calc ‖w‖ * profile (ε ^ 2) (‖w‖ ^ 2) ≤ ‖w‖ * (2 * (‖w‖ ^ 2)⁻¹) := by
        gcongr
        exact hp.trans (by gcongr)
    _ = 2 * ‖w‖⁻¹ := by field_simp

private theorem hasFDerivAt_regKernel {ε : ℝ} (hε : 0 < ε) (ζ z : ℂ) :
    HasFDerivAt (𝕜 := ℝ) (fun y ↦ regKernel ε (ζ - y))
      (conj (ζ - z) • ofRealCLM.comp
          (-((max (‖ζ - z‖ ^ 2) (ε ^ 2)) ^ 2)⁻¹ •
            (2 • (innerSL ℝ (ζ - z)).comp (-ContinuousLinearMap.id ℝ ℂ))) +
        (profile (ε ^ 2) (‖ζ - z‖ ^ 2) : ℂ) •
          (conjCLE : ℂ →L[ℝ] ℂ).comp (-ContinuousLinearMap.id ℝ ℂ)) z := by
  have hsub : HasFDerivAt (𝕜 := ℝ) (fun y : ℂ ↦ ζ - y) (-ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).const_sub ζ
  have hconj : HasFDerivAt (𝕜 := ℝ) (fun y : ℂ ↦ conj (ζ - y))
      ((conjCLE : ℂ →L[ℝ] ℂ).comp (-ContinuousLinearMap.id ℝ ℂ)) z :=
    conjCLE.hasFDerivAt.comp z hsub
  have hprof := (hasDerivAt_profile (pow_pos hε 2) (‖ζ - z‖ ^ 2)).comp_hasFDerivAt z hsub.norm_sq
  have hof : HasFDerivAt (𝕜 := ℝ) (fun y : ℂ ↦ (profile (ε ^ 2) (‖ζ - y‖ ^ 2) : ℂ)) _ z :=
    ofRealCLM.hasFDerivAt.comp z hprof
  exact hconj.mul hof

private theorem contDiff_regKernel {ε : ℝ} (hε : 0 < ε) (ζ : ℂ) :
    ContDiff ℝ 1 (fun y ↦ regKernel ε (ζ - y)) := by
  refine contDiff_one_iff_hasFDerivAt.2 ⟨_, ?_, hasFDerivAt_regKernel hε ζ⟩
  have hsub : Continuous fun z : ℂ ↦ ζ - z := continuous_const.sub continuous_id
  have he : 0 < ε ^ 2 := pow_pos hε 2
  have hprof : Continuous (profile (ε ^ 2)) :=
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_profile he t).continuousAt
  refine ((continuous_conj.comp hsub).smul (continuous_const.clm_comp
      (((continuous_profile_deriv he).neg.comp (hsub.norm.pow 2)).smul
        ((((innerSL ℝ).continuous.comp hsub).clm_comp continuous_const).const_smul 2)))).add
    ((continuous_ofReal.comp (hprof.comp (hsub.norm.pow 2))).smul continuous_const)

private theorem dz_regKernel {ε : ℝ} (hε : 0 < ε) (ζ z : ℂ) :
    dz (fun y ↦ regKernel ε (ζ - y)) z =
      conj (ζ - z) ^ 2 * (((max (‖ζ - z‖ ^ 2) (ε ^ 2)) ^ 2)⁻¹ : ℝ) := by
  simp only [dz, (hasFDerivAt_regKernel hε ζ z).fderiv]
  generalize ((max (‖ζ - z‖ ^ 2) (ε ^ 2)) ^ 2)⁻¹ = m
  generalize profile (ε ^ 2) (‖ζ - z‖ ^ 2) = q
  generalize ζ - z = a
  have h1 : inner ℝ a (1 : ℂ) = a.re := by simp [Complex.inner]
  have h2 : inner ℝ a I = a.im := by simp [Complex.inner]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    _root_.neg_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    h1, h2, ofRealCLM_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    map_neg, map_one, conj_I, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  push_cast
  have ha : conj a = a.re - a.im * I := by
    apply Complex.ext <;> simp
  rw [ha]
  linear_combination (-(q : ℂ) / 2) * I_sq

private theorem integral_ball_conj_sq (ζ : ℂ) (ε : ℝ) :
    ∫ z in ball ζ ε, conj (ζ - z) ^ 2 = 0 := by
  set F : ℂ → ℂ := (ball (0 : ℂ) ε).indicator fun w ↦ conj w ^ 2 with hF
  have h1 : ∫ z in ball ζ ε, conj (ζ - z) ^ 2 = ∫ w, F w := by
    rw [← integral_indicator measurableSet_ball, ← integral_sub_left_eq_self F volume ζ]
    congr 1 with z
    have : ζ - z ∈ ball (0 : ℂ) ε ↔ z ∈ ball ζ ε := by
      rw [mem_ball_zero_iff, mem_ball, dist_eq_norm, norm_sub_rev]
    by_cases h : z ∈ ball ζ ε
    · rw [indicator_of_mem h, hF, indicator_of_mem (this.2 h)]
    · rw [indicator_of_notMem h, hF, indicator_of_notMem (mt this.1 h)]
  let c : Circle := ⟨I, mem_sphere_zero_iff_norm.2 norm_I⟩
  have h2 : ∫ w, F (rotation c w) = ∫ w, F w :=
    (rotation c).measurePreserving.integral_comp
      (rotation c).toHomeomorph.measurableEmbedding F
  have h3 (w : ℂ) : F (rotation c w) = -F w := by
    have hc : rotation c w = I * w := rotation_apply c w
    have : I * w ∈ ball (0 : ℂ) ε ↔ w ∈ ball (0 : ℂ) ε := by
      simp only [mem_ball_zero_iff, norm_mul, norm_I, one_mul]
    rw [hc, hF]
    by_cases h : w ∈ ball (0 : ℂ) ε
    · rw [indicator_of_mem h, indicator_of_mem (this.2 h), map_mul, conj_I, mul_pow, neg_sq,
        I_sq, neg_one_mul]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt this.1 h), neg_zero]
  simp only [h3, integral_neg] at h2
  rw [h1]
  linear_combination (-(1 / 2 : ℂ)) * h2

/-- **The principal value** (15) of a compactly supported `C¹` function exists at every point, and
equals `-π ∂(Cf)`. -/
public theorem hasBeurlingTransformAt_dz_cauchyTransform {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (ζ : ℂ) :
    HasBeurlingTransformAt f ζ (-(π : ℂ) * dz (cauchyTransform f) ζ) := by
  have hdfc : HasCompactSupport (dz f) := hasCompactSupport_dz hc
  have hdf : Continuous (dz f) := (contDiff_dz (m := 0) hf (by simp)).continuous
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  obtain ⟨L, hL⟩ := hf.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  -- the limit of the regularized integrals
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ z, dz f z * regKernel ε (ζ - z)) (𝓝[>] 0)
      (𝓝 ((π : ℂ) * dz (cauchyTransform f) ζ)) := by
    have e : (π : ℂ) * dz (cauchyTransform f) ζ = ∫ z, dz f z * (ζ - z)⁻¹ := by
      rw [dz_cauchyTransform hf hc, cauchyTransform_apply, smul_eq_mul,
        mul_inv_cancel_left₀ (ofReal_ne_zero.2 Real.pi_ne_zero)]
      simp only [smul_eq_mul, mul_comm]
    rw [e]
    have hbound : Integrable fun z ↦ 2 * ‖dz f z / (ζ - z)‖ :=
      (integrable_div_sub hdf hdfc ζ).norm.const_mul 2
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hbound ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hdf.mul (contDiff_regKernel hε ζ).continuous).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine .of_forall fun z ↦ ?_
      rw [norm_mul, norm_div, div_eq_mul_inv, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (norm_regKernel_le hε _) (norm_nonneg _)
    · filter_upwards [compl_mem_ae_iff.2 (measure_singleton ζ)] with z hz
      have : 0 < ‖ζ - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hz))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT this] with ε hε
      rw [regKernel_of_le hε.1 hε.2.le]
  -- the error on the disc
  have herr : Tendsto (fun ε : ℝ ↦ ∫ z in ball ζ ε, f z * (conj (ζ - z) ^ 2 / (ε : ℂ) ^ 4))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun ε : ℝ ↦ L * π * ε) ?_ ?_
    swap
    · have := ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul ((L : ℝ) * π)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hi (g : ℂ → ℂ) (hg : Continuous g) : IntegrableOn g (ball ζ ε) :=
      (hg.continuousOn.integrableOn_compact (isCompact_closedBall ζ ε)).mono_set
        ball_subset_closedBall
    have hk : Continuous fun z : ℂ ↦ conj (ζ - z) ^ 2 / (ε : ℂ) ^ 4 :=
      ((continuous_conj.comp (continuous_const.sub continuous_id)).pow 2).div_const _
    have e : ∫ z in ball ζ ε, f z * (conj (ζ - z) ^ 2 / (ε : ℂ) ^ 4) =
        ∫ z in ball ζ ε, (f z - f ζ) * (conj (ζ - z) ^ 2 / (ε : ℂ) ^ 4) := by
      have h0 : ∫ z in ball ζ ε, f ζ * (conj (ζ - z) ^ 2 / (ε : ℂ) ^ 4) = 0 := by
        rw [integral_const_mul, integral_div, integral_ball_conj_sq, zero_div, mul_zero]
      have hs := integral_sub (hi _ (hf.continuous.mul hk))
        (hi _ ((continuous_const (y := f ζ)).mul hk))
      simp only [Pi.mul_apply] at hs
      simp only [sub_mul]
      rw [hs, h0, sub_zero]
    rw [e]
    have hb : ∀ z ∈ ball ζ ε,
        ‖(f z - f ζ) * (conj (ζ - z) ^ 2 / (ε : ℂ) ^ 4)‖ ≤ L * ε * (ε ^ 2 / ε ^ 4) := by
      intro z hz
      rw [mem_ball] at hz
      rw [norm_mul, norm_div, norm_pow, norm_pow, RCLike.norm_conj, norm_real,
        Real.norm_of_nonneg hε.le, ← dist_eq_norm, ← dist_eq_norm ζ, dist_comm ζ]
      gcongr
      exact (hL.dist_le_mul z ζ).trans (by gcongr)
    refine (norm_setIntegral_le_of_norm_le_const measure_ball_lt_top hb).trans_eq ?_
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hε.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
    field_simp
  have hfin := hlim.neg.sub herr
  rw [sub_zero, ← neg_mul] at hfin
  refine hfin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hg := contDiff_regKernel hε ζ
  set g : ℂ → ℂ := fun y ↦ regKernel ε (ζ - y) with hgdef
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hdg : Continuous (dz g) := (contDiff_dz (m := 0) hg (by simp)).continuous
  -- integration by parts
  have hibp (v : ℂ) : ∫ z, fderiv ℝ f z v * g z = -∫ z, f z * fderiv ℝ g z v := by
    have h1 : Continuous fun z ↦ fderiv ℝ f z v :=
      (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h2 : Continuous fun z ↦ fderiv ℝ g z v :=
      (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
      (f := f) (g := g)
      ((h1.mul hg.continuous).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_right)
      ((hf.continuous.mul h2).integrable_of_hasCompactSupport hc.mul_right)
      ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right)
      (fun x _ ↦ hfd x) (fun x _ ↦ hgd x)
    rw [h, neg_neg]
  have hparts : ∫ z, dz f z * g z = -∫ z, f z * dz g z := by
    have hi1 (v : ℂ) : Integrable fun z ↦ fderiv ℝ f z v * g z :=
      (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hg.continuous).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_right
    have hi2 (v : ℂ) : Integrable fun z ↦ f z * fderiv ℝ g z v :=
      (hf.continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
        ).integrable_of_hasCompactSupport hc.mul_right
    have e1 : (fun z ↦ dz f z * g z) = fun z ↦
        (1 / 2 : ℂ) * (fderiv ℝ f z 1 * g z - I * (fderiv ℝ f z I * g z)) := by
      funext z
      simp only [dz]
      ring
    have e2 : (fun z ↦ f z * dz g z) = fun z ↦
        (1 / 2 : ℂ) * (f z * fderiv ℝ g z 1 - I * (f z * fderiv ℝ g z I)) := by
      funext z
      simp only [dz]
      ring
    rw [e1, e2, integral_const_mul, integral_const_mul,
      integral_sub (hi1 1) ((hi1 I).const_mul I), integral_sub (hi2 1) ((hi2 I).const_mul I),
      integral_const_mul, integral_const_mul, hibp, hibp]
    ring
  -- splitting the integral
  have hint : Integrable fun z ↦ f z * dz g z :=
    (hf.continuous.mul hdg).integrable_of_hasCompactSupport hc.mul_right
  have hin : ∫ z in ball ζ ε, f z * dz g z =
      ∫ z in ball ζ ε, f z * (conj (ζ - z) ^ 2 / (ε : ℂ) ^ 4) := by
    refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    have : ‖ζ - z‖ ^ 2 ≤ ε ^ 2 := by
      rw [mem_ball, dist_comm, dist_eq_norm] at hz
      gcongr
    simp only [hgdef, dz_regKernel hε, max_eq_right this]
    push_cast
    ring
  have hout : ∫ z in (ball ζ ε)ᶜ, f z * dz g z = ∫ z in (ball ζ ε)ᶜ, f z / (ζ - z) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_ball.compl fun z hz ↦ ?_
    rw [mem_compl_iff, mem_ball, not_lt, dist_comm, dist_eq_norm] at hz
    have h0 : ζ - z ≠ 0 := norm_pos_iff.1 (hε.trans_le hz)
    have hc0 : conj (ζ - z) ≠ 0 := (map_ne_zero _).2 h0
    have : ε ^ 2 ≤ ‖ζ - z‖ ^ 2 := by gcongr
    simp only [hgdef, dz_regKernel hε, max_eq_left this]
    push_cast
    rw [← mul_conj']
    field_simp
  rw [hparts, neg_neg, ← hin, ← hout, ← integral_add_compl measurableSet_ball hint,
    add_sub_cancel_left]

end FockTraces.Beurling
