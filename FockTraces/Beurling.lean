/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.CalderonZygmundWeighted
public import AnalysisToolkit.Complex.CauchyTransform
public import FockTraces.Beurling.PrincipalValue
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Beurling–Ahlfors transform (15)

The operator `T f(ζ) = lim_{ε → 0} ∫_{|z - ζ| ≥ ε} f(z)/(ζ - z)² dm(z)` on `L²(ℂ)`, and its bound on
`L^p(ω)`, `ω ∈ A_p`.

## Implementation notes

The operator is `f ↦ -π ∂(Cf)`, extended by density from the smooth compactly supported functions,
where it is `π` times an isometry (`FockTraces.Beurling.integral_normSq_dz_cauchyTransform`).  The
isometry uses two integrations by parts, of which only the second needs a cutoff: the first is that
of `f ū`, which has compact support.  The existence and the value of the principal value are in
`FockTraces/Beurling/PrincipalValue.lean`.

The kernel representation, first for functions vanishing off a compact set and away from a
neighbourhood of it, shows that the extension is a Calderón–Zygmund operator with kernel
`(ζ - z)⁻²`; the weighted bound then follows from `FockTraces.exists_weighted_bound`.

SIMPLIFICATION: `HasCompactSupport.wirtingerDeriv_cauchyTransform_ae_eq_beurlingL2` of
`TauCeti.Analysis.Complex.Wirtinger.Beurling.Cauchy` (Fourier multiplier; not compiled here) would
replace the isometry and the extension by density for smooth `f`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

open TauCeti FockTraces.Beurling
open scoped ContDiff Real ComplexConjugate

/-- The smooth compactly supported functions. -/
private def testFunctions : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, hf.2.smul_left (f := fun _ ↦ c)⟩

private theorem memLp_testFunction (f : testFunctions) : MemLp (f : ℂ → ℂ) 2 volume :=
  f.property.1.continuous.memLp_of_hasCompactSupport f.property.2

private theorem one_le_of_testFunction (f : testFunctions) : ContDiff ℝ 1 (f : ℂ → ℂ) :=
  f.property.1.of_le (by exact_mod_cast le_top)

/-- `-π ∂(Cf)` for a test function `f`. -/
private def testTransform (f : ℂ → ℂ) (z : ℂ) : ℂ := -(π : ℂ) * dz (cauchyTransform f) z

private theorem continuous_testTransform {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) : Continuous (testTransform f) := by
  refine continuous_const.mul ?_
  rw [dz_cauchyTransform hf hc]
  exact ((hasCompactSupport_dz hc).contDiff_cauchyTransform (n := 0)
    (contDiff_dz hf (by simp))).continuous

private theorem integral_normSq_testTransform (f : testFunctions) :
    Integrable (fun z ↦ ‖testTransform f z‖ ^ 2) ∧
      ∫ z, ‖testTransform f z‖ ^ 2 = π ^ 2 * ∫ z, ‖(f : ℂ → ℂ) z‖ ^ 2 := by
  have h := integral_normSq_dz_cauchyTransform f.property.1 f.property.2
  have e (z : ℂ) : ‖testTransform f z‖ ^ 2 =
      π ^ 2 * ‖dz (cauchyTransform (f : ℂ → ℂ)) z‖ ^ 2 := by
    rw [testTransform, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_pow]
  simp only [e]
  exact ⟨h.1.const_mul _, by rw [integral_const_mul, h.2]⟩

private theorem memLp_testTransform (f : testFunctions) : MemLp (testTransform f) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (continuous_testTransform (one_le_of_testFunction f)
    f.property.2).aestronglyMeasurable).2 (integral_normSq_testTransform f).1

private theorem testTransform_add (f g : testFunctions) :
    testTransform ((f : ℂ → ℂ) + (g : ℂ → ℂ)) = testTransform f + testTransform g := by
  have hf := one_le_of_testFunction f
  have hg := one_le_of_testFunction g
  funext z
  have h : cauchyTransform ((f : ℂ → ℂ) + (g : ℂ → ℂ)) =
      fun w ↦ cauchyTransform (f : ℂ → ℂ) w + cauchyTransform (g : ℂ → ℂ) w :=
    cauchyTransform_add hf.continuous f.property.2 hg.continuous g.property.2
  simp only [testTransform, Pi.add_apply, h]
  rw [dz_add ((f.property.2.contDiff_cauchyTransform (n := 1) hf).differentiable one_ne_zero z)
    ((g.property.2.contDiff_cauchyTransform (n := 1) hg).differentiable one_ne_zero z)]
  ring

private theorem testTransform_smul (c : ℂ) (f : ℂ → ℂ) :
    testTransform (c • f) = c • testTransform f := by
  funext z
  have h : cauchyTransform (c • f) = fun w ↦ c * cauchyTransform f w := cauchyTransform_smul c f
  simp only [testTransform, Pi.smul_apply, smul_eq_mul, h, dz_const_mul]
  ring

private def testToLp : testFunctions →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℂ) where
  toFun f := (memLp_testFunction f).toLp f
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' c f := MemLp.toLp_const_smul c (memLp_testFunction f)

private def transformToLp : testFunctions →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℂ) where
  toFun f := (memLp_testTransform f).toLp (testTransform f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_eq (testTransform_add f g))
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_eq (testTransform_smul c f))

private theorem norm_transformToLp (f : testFunctions) :
    ‖transformToLp f‖ = π * ‖testToLp f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow]
  change ‖(memLp_testTransform f).toLp _‖ ^ 2 = π ^ 2 * ‖(memLp_testFunction f).toLp _‖ ^ 2
  rw [MemLp.norm_toLp_sq, MemLp.norm_toLp_sq, (integral_normSq_testTransform f).2]

private theorem denseRange_testToLp : DenseRange testToLp := by
  refine (Lp.dense_hasCompactSupport_contDiff (F := ℂ) (E := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).mono ?_
  rintro F ⟨g, hFg, hgc, hg⟩
  refine ⟨⟨g, hg, hgc⟩, Lp.ext ?_⟩
  exact (memLp_testFunction ⟨g, hg, hgc⟩).coeFn_toLp.trans hFg.symm

/-- The Beurling–Ahlfors transform on `L²(ℂ)`. -/
private def beurling : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  transformToLp.extendOfNorm testToLp

private theorem beurling_testToLp (f : testFunctions) : beurling (testToLp f) = transformToLp f :=
  LinearMap.extendOfNorm_eq denseRange_testToLp ⟨π, fun g ↦ (norm_transformToLp g).le⟩ f

/-- If test functions converge in `L²`, their transforms converge a.e. along a subsequence to the
transform of the limit. -/
private theorem exists_seq_ae_tendsto_testTransform {G : ℕ → testFunctions}
    {F : Lp ℂ 2 (volume : Measure ℂ)} (hG : Tendsto (fun n ↦ testToLp (G n)) atTop (𝓝 F)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ z, Tendsto (fun n ↦ testTransform (G (ns n)) z) atTop (𝓝 (beurling F z)) := by
  have hT := (beurling.continuous.tendsto _).comp hG
  simp only [Function.comp_def, beurling_testToLp] at hT
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hT).exists_seq_tendsto_ae
  have hco : ∀ᵐ z, ∀ n, transformToLp (G n) z = testTransform (G n) z :=
    ae_all_iff.2 fun n ↦ (memLp_testTransform (G n)).coeFn_toLp
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae, hco] with z hz hz'
  simpa only [hz'] using hz

/-- Uniformly convergent test functions with supports in a fixed disc converge in `L²`. -/
private theorem tendsto_testToLp_of_uniform {f : ℂ → ℂ} (hfm : MemLp f 2 volume)
    {G : ℕ → testFunctions} {R : ℝ}
    (hGs : ∀ n, Function.support (G n : ℂ → ℂ) ⊆ closedBall 0 R)
    (hfs : Function.support f ⊆ closedBall 0 R)
    (huni : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, ‖(G n : ℂ → ℂ) z - f z‖ ≤ ε) :
    Tendsto (fun n ↦ testToLp (G n)) atTop (𝓝 (hfm.toLp f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set V : ℝ := volume.real (closedBall (0 : ℂ) R)
  have hV0 : 0 ≤ V := measureReal_nonneg
  set η : ℝ := ε / (V + 1)
  have : 0 < η := by positivity
  filter_upwards [huni (min η 1) (by positivity)] with n hn
  have hsub : testToLp (G n) - hfm.toLp f =
      ((memLp_testFunction (G n)).sub hfm).toLp ((G n : ℂ → ℂ) - f) :=
    (MemLp.toLp_sub (memLp_testFunction (G n)) hfm).symm
  rw [dist_eq_norm, hsub]
  refine (sq_lt_sq₀ (norm_nonneg _) hε.le).1 ?_
  rw [MemLp.norm_toLp_sq]
  have hbd (z : ℂ) : ‖‖((G n : ℂ → ℂ) - f) z‖ ^ 2‖ ≤
      (closedBall (0 : ℂ) R).indicator (fun _ ↦ min η 1 ^ 2) z := by
    rw [norm_pow, norm_norm, Pi.sub_apply]
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · rw [indicator_of_mem hz]
      gcongr
      exact hn z
    · have h1 : (G n : ℂ → ℂ) z = 0 := Function.notMem_support.1 fun h ↦ hz (hGs n h)
      have h2 : f z = 0 := Function.notMem_support.1 fun h ↦ hz (hfs h)
      rw [h1, h2, indicator_of_notMem hz]
      simp
  have hle : ∫ z, ‖((G n : ℂ → ℂ) - f) z‖ ^ 2 ≤ V * min η 1 ^ 2 := by
    refine (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le
      ((integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const measure_closedBall_lt_top.ne)) (.of_forall hbd)).trans_eq ?_)
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
  refine hle.trans_lt ?_
  have h1 : min η 1 ^ 2 ≤ η ^ 2 := by
    gcongr
    exact min_le_left _ _
  have h2 : η * (V + 1) = ε := div_mul_cancel₀ _ (by positivity)
  calc V * min η 1 ^ 2 ≤ V * η ^ 2 := by gcongr
    _ < (V + 1) ^ 2 * η ^ 2 := by
        refine mul_lt_mul_of_pos_right ?_ (by positivity)
        nlinarith
    _ = ε ^ 2 := by rw [← h2]; ring

/-- If the derivatives `∂` of test functions with supports in a fixed disc converge uniformly to
`∂f`, their transforms converge pointwise to the transform of `f`. -/
private theorem tendsto_testTransform_of_uniform {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {G : ℕ → testFunctions} {R : ℝ}
    (hGs : ∀ n, Function.support (G n : ℂ → ℂ) ⊆ closedBall 0 R)
    (hfs : Function.support f ⊆ closedBall 0 R)
    (huni : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, ‖dz (G n : ℂ → ℂ) z - dz f z‖ ≤ ε) (z : ℂ) :
    Tendsto (fun n ↦ testTransform (G n) z) atTop (𝓝 (testTransform f z)) := by
  refine Tendsto.const_mul _ ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  set R' : ℝ := max (max R ‖z‖) 0 with hR'
  have hRR' : R ≤ R' := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR0 : 0 ≤ R' := le_max_right _ _
  set η : ℝ := ε / (4 * R' + 1)
  have hη0 : 0 < η := by positivity
  have hdfc : HasCompactSupport (dz f) := hasCompactSupport_dz hc
  have hdf : Continuous (dz f) := (contDiff_dz (m := 0) hf (by simp)).continuous
  filter_upwards [huni η hη0] with n hn
  have hg := one_le_of_testFunction (G n)
  have hgc : HasCompactSupport (G n : ℂ → ℂ) := (G n).property.2
  have hdgc : Continuous (dz (G n : ℂ → ℂ)) := (contDiff_dz (m := 0) hg (by simp)).continuous
  have hdgcs : HasCompactSupport (dz (G n : ℂ → ℂ)) := hasCompactSupport_dz hgc
  have hzero {g : ℂ → ℂ} (hg : Function.support g ⊆ closedBall 0 R) {w : ℂ} (hw : R' < ‖w‖) :
      dz g w = 0 := by
    refine dz_eq_zero_of_notMem_tsupport fun h ↦ ?_
    have : ‖w‖ ≤ R := by simpa using closure_minimal hg isClosed_closedBall h
    linarith
  have hdgs : Function.support (dz (G n : ℂ → ℂ) - dz f) ⊆ closedBall 0 R' := by
    intro w hw
    by_contra h
    have h' : R' < ‖w‖ := by simpa using h
    exact hw (by rw [Pi.sub_apply, hzero (hGs n) h', hzero hfs h', sub_zero])
  have hsub : cauchyTransform (dz (G n : ℂ → ℂ) - dz f) z =
      cauchyTransform (dz (G n : ℂ → ℂ)) z - cauchyTransform (dz f) z := by
    have h := congrFun (cauchyTransform_add (f := dz (G n : ℂ → ℂ) - dz f) (g := dz f)
      (hdgc.sub hdf) (hdgcs.sub hdfc) hdf hdfc) z
    rw [sub_add_cancel, Pi.add_apply] at h
    rw [h, add_sub_cancel_right]
  have hbd := norm_cauchyTransform_le_of_support_subset (f := dz (G n : ℂ → ℂ) - dz f) (M := η)
    (r := R') (R := R') (c := 0) (w := z) hR0 (.of_forall fun w ↦ by
      rw [Pi.sub_apply]
      exact hn w) hdgs (by simp [hR'])
  rw [dist_eq_norm, dz_cauchyTransform hg hgc, dz_cauchyTransform hf hc, ← hsub]
  refine hbd.trans_lt ?_
  have h2 : η * (4 * R' + 1) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith

/-- `∂` of the mollification of a compactly supported `C¹` function is the mollification of
`∂f`. -/
private theorem dz_convolution_normed {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (φ : ContDiffBump (0 : ℂ)) :
    dz (convolution (φ.normed volume) f (ContinuousLinearMap.lsmul ℝ ℝ) volume) =
      convolution (φ.normed volume) (dz f) (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  funext z
  have hD := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := volume) (f := φ.normed volume) φ.continuous_normed.locallyIntegrable hf z
  have hex : ConvolutionExistsAt (φ.normed volume) (fderiv ℝ f) z
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompR ℂ) volume :=
    (hc.fderiv ℝ).convolutionExists_right _ φ.continuous_normed.locallyIntegrable
      (hf.continuous_fderiv one_ne_zero) z
  have happ (v : ℂ) : fderiv ℝ (convolution (φ.normed volume) f (ContinuousLinearMap.lsmul ℝ ℝ)
      volume) z v = ∫ t, φ.normed volume t • fderiv ℝ f (z - t) v := by
    rw [hD.fderiv, convolution_def, ContinuousLinearMap.integral_apply hex]
    rfl
  have hi (v : ℂ) : Integrable fun t ↦ φ.normed volume t • fderiv ℝ f (z - t) v :=
    (φ.continuous_normed.smul (((hf.continuous_fderiv one_ne_zero).comp
      (continuous_const.sub continuous_id)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
      (φ.hasCompactSupport_normed.smul_right)
  change (1 / 2 : ℂ) * (fderiv ℝ _ z 1 - I * fderiv ℝ _ z I) =
    ∫ t, φ.normed volume t • dz f (z - t)
  rw [happ, happ, ← integral_const_mul I, ← integral_sub (hi 1) ((hi I).const_mul I),
    ← integral_const_mul]
  congr 1 with t
  simp only [dz, real_smul]
  ring

/-- Mollifications of a continuous compactly supported function converge uniformly. -/
private theorem eventually_norm_convolution_normed_sub_le {φ : ℕ → ContDiffBump (0 : ℂ)}
    (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0)) {h : ℂ → ℂ} (hh : Continuous h)
    (hhc : HasCompactSupport h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z, ‖convolution ((φ n).normed volume) h (ContinuousLinearMap.lsmul ℝ ℝ)
      volume z - h z‖ ≤ ε := by
  obtain ⟨δ, hδ, hδ'⟩ :=
    Metric.uniformContinuous_iff.1 (hhc.uniformContinuous_of_continuous hh) ε hε
  filter_upwards [hφ.eventually_lt_const hδ] with n hn z
  rw [← dist_eq_norm]
  refine (φ n).dist_normed_convolution_le hh.aestronglyMeasurable fun x hx ↦ (hδ' ?_).le
  exact (mem_ball.1 hx).trans hn

/-- On a compactly supported `C¹` function the extension is still `-π ∂(Cf)`: mollify. -/
private theorem beurling_toLp_ae {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hfm : MemLp f 2 volume) : beurling (hfm.toLp f) =ᵐ[volume] testTransform f := by
  let φ (n : ℕ) : ContDiffBump (0 : ℂ) :=
    ⟨1 / (n + 2), 1 / (n + 1), by positivity, by gcongr; norm_num⟩
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let g (n : ℕ) : ℂ → ℂ :=
    convolution ((φ n).normed volume) f (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hg (n : ℕ) : ContDiff ℝ ∞ (g n) := (φ n).hasCompactSupport_normed.contDiff_convolution_left
    _ (φ n).contDiff_normed (hf.continuous.locallyIntegrable)
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hfs : Function.support f ⊆ closedBall 0 (r + 1) :=
    (subset_tsupport f).trans (hr.trans (closedBall_subset_closedBall (by linarith)))
  have hgs (n : ℕ) : Function.support (g n) ⊆ closedBall 0 (r + 1) := by
    refine (support_convolution_subset _).trans ?_
    rintro z ⟨x, hx, y, hy, rfl⟩
    rw [(φ n).support_normed_eq, mem_ball_zero_iff] at hx
    have hy' : ‖y‖ ≤ r := by simpa using hr (subset_tsupport _ hy)
    have h1 : (φ n).rOut ≤ 1 := by
      change 1 / ((n : ℝ) + 1) ≤ 1
      rw [div_le_one (by positivity)]
      simp
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le _ _).trans (by linarith)
  let G (n : ℕ) : testFunctions := ⟨g n, hg n,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (hgs n)⟩
  have hL2 : Tendsto (fun n ↦ testToLp (G n)) atTop (𝓝 (hfm.toLp f)) :=
    tendsto_testToLp_of_uniform hfm (G := G) hgs hfs fun ε hε ↦
      eventually_norm_convolution_normed_sub_le hφ hf.continuous hc hε
  have hpt (z : ℂ) : Tendsto (fun n ↦ testTransform (g n) z) atTop (𝓝 (testTransform f z)) := by
    refine tendsto_testTransform_of_uniform hf hc (G := G) hgs hfs (fun ε hε ↦ ?_) z
    filter_upwards [eventually_norm_convolution_normed_sub_le hφ
      (contDiff_dz (m := 0) hf (by simp)).continuous (hasCompactSupport_dz hc) hε] with n hn w
    rw [show dz (G n : ℂ → ℂ) = _ from dz_convolution_normed hf hc (φ n)]
    exact hn w
  obtain ⟨ns, hns, hae⟩ := exists_seq_ae_tendsto_testTransform hL2
  filter_upwards [hae] with z hz
  exact tendsto_nhds_unique hz ((hpt z).comp hns.tendsto_atTop)

private theorem testTransform_eq_integral {f : ℂ → ℂ} (hf : Integrable f) {x : ℂ}
    (hx : x ∉ tsupport f) : testTransform f x = ∫ y, f y / (x - y) ^ 2 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [testTransform, dz_cauchyTransform_of_notMem_tsupport hf hx, neg_mul_neg,
    mul_inv_cancel_left₀ hπ]

/-- An `L²` function which vanishes off a compact set `s` is a limit of test functions supported
in the `δ`-neighbourhood of `s`. -/
private theorem exists_testFunctions_tendsto (f : Lp ℂ 2 (volume : Measure ℂ)) {s : Set ℂ}
    (hs : IsCompact s) (hf : ∀ᵐ x, x ∉ s → f x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : ℕ → testFunctions, (∀ n, tsupport (G n : ℂ → ℂ) ⊆ cthickening δ s) ∧
      Tendsto (fun n ↦ testToLp (G n)) atTop (𝓝 f) := by
  set t := cthickening δ s
  -- a cutoff
  obtain ⟨χ, hχ, hχr, hχt, hχ1⟩ : ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      tsupport χ ⊆ t ∧ ∀ x ∈ s, χ x = 1 := by
    obtain ⟨χ, h1, h2, h3, h4⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
      (isOpen_thickening (δ := δ) (E := s)) hs.isClosed (self_subset_thickening hδ s)
    refine ⟨χ, h1, fun x ↦ h2 (mem_range_self x), ?_, fun x hx ↦ (h4 x).1 hx⟩
    rw [tsupport, h3]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  -- approximation by test functions supported in `t`
  have happ (n : ℕ) : ∃ g : testFunctions, tsupport (g : ℂ → ℂ) ⊆ t ∧
      ‖testToLp g - f‖ ≤ 1 / (n + 1) := by
    have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
    obtain ⟨g, hgc, hg, hgf⟩ := MemLp.exist_eLpNorm_sub_le (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top one_le_two (Lp.memLp f) hpos
    have hs1 : tsupport (fun z ↦ (χ z : ℂ) * g z) ⊆ t :=
      (tsupport_mul_subset_left (f := fun z ↦ (χ z : ℂ)) (g := g)).trans
        ((tsupport_comp_subset ofReal_zero χ).trans hχt)
    let G : testFunctions := ⟨fun z ↦ (χ z : ℂ) * g z, (ofRealCLM.contDiff.comp hχ).mul hg,
      hgc.mul_left⟩
    refine ⟨G, hs1, ?_⟩
    have hle : eLpNorm (testToLp G - f : Lp ℂ 2 (volume : Measure ℂ)) 2 volume ≤
        ENNReal.ofReal (1 / (n + 1)) := by
      refine le_trans (eLpNorm_mono_ae (g := ⇑f - g) (Lp.aestronglyMeasurable _) ?_) hgf
      filter_upwards [Lp.coeFn_sub (testToLp G) f, (memLp_testFunction G).coeFn_toLp, hf]
        with z h1 h2 h3
      have h2' : testToLp G z = (χ z : ℂ) * g z := h2
      have h4 : (χ z : ℂ) * f z = f z := by
        by_cases hz : z ∈ s
        · rw [hχ1 z hz, ofReal_one, one_mul]
        · rw [h3 hz, mul_zero]
      have h5 : (testToLp G - f : Lp ℂ 2 (volume : Measure ℂ)) z = -((χ z : ℂ) * (f z - g z)) := by
        rw [h1, Pi.sub_apply, h2', mul_sub, h4]
        ring
      rw [h5, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg (hχr z).1, Pi.sub_apply]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχr z).2
    rw [Lp.norm_def]
    exact ENNReal.toReal_le_of_le_ofReal hpos.le hle
  choose G hGs hGf using happ
  exact ⟨G, hGs, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hGf
    tendsto_one_div_add_atTop_nhds_zero_nat)⟩

/-- At a point `x` at positive distance from a compact set `t`, the integral of the kernel against
a function vanishing off `t` is a continuous linear functional on `L²`. -/
private theorem exists_inner_eq_integral_kernel {t : Set ℂ} (ht : IsCompact t) {x : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hfar : ∀ y ∈ t, δ ≤ ‖x - y‖) :
    ∃ k : Lp ℂ 2 (volume : Measure ℂ), ∀ h : Lp ℂ 2 (volume : Measure ℂ),
      (∀ᵐ y, y ∉ t → h y = 0) → inner ℂ k h = ∫ y, (1 / (x - y) ^ 2) • h y := by
  set k : ℂ → ℂ := t.indicator fun y ↦ 1 / (x - y) ^ 2 with hk
  have hkm : MemLp k 2 volume := by
    have hkm' : AEStronglyMeasurable k volume :=
      ((measurable_const.div ((measurable_const.sub measurable_id).pow_const 2)).indicator
        ht.measurableSet).aestronglyMeasurable
    refine MemLp.of_le (g := t.indicator fun _ ↦ (δ ^ 2)⁻¹) (memLp_indicator_const 2
      ht.measurableSet.nullMeasurableSet _ (.inr ht.measure_lt_top.ne)) hkm'
      (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ t
    · have := hfar y hy
      rw [hk, indicator_of_mem hy, indicator_of_mem hy, norm_div, norm_one, norm_pow, one_div,
        Real.norm_of_nonneg (by positivity)]
      gcongr
    · rw [hk, indicator_of_notMem hy, norm_zero]
      exact norm_nonneg _
  have hkc : MemLp (fun y ↦ conj (k y)) 2 volume := hkm.star
  refine ⟨hkc.toLp _, fun h h0 ↦ ?_⟩
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hkc.coeFn_toLp, h0] with y h1 h2
  rw [h1, RCLike.inner_apply, conj_conj, smul_eq_mul, mul_comm]
  by_cases hy : y ∈ t
  · rw [hk, indicator_of_mem hy]
  · rw [h2 hy, mul_zero, mul_zero]

/-- The kernel representation away from a closed neighbourhood of the support. -/
private theorem beurling_ae_eq_integral_of_cthickening
    (f : Lp ℂ 2 (volume : Measure ℂ)) {s : Set ℂ} (hs : IsCompact s)
    (hf : ∀ᵐ x, x ∉ s → f x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ x, x ∉ cthickening (2 * δ) s → beurling f x = ∫ y, (1 / (x - y) ^ 2) • f y := by
  obtain ⟨G, hGs, hL2⟩ := exists_testFunctions_tendsto f hs hf hδ
  set t := cthickening δ s
  have htc : IsCompact t := hs.cthickening
  obtain ⟨ns, hns, hae⟩ := exists_seq_ae_tendsto_testTransform hL2
  filter_upwards [hae] with x hx hxt
  have hfar (y : ℂ) (hy : y ∈ t) : δ ≤ ‖x - y‖ := by
    by_contra h
    refine hxt ?_
    rw [two_mul]
    refine cthickening_cthickening_subset hδ.le hδ.le s ?_
    exact mem_cthickening_of_dist_le x y δ t hy (by rw [dist_eq_norm]; exact (not_le.1 h).le)
  obtain ⟨k, hinner⟩ := exists_inner_eq_integral_kernel htc hδ hfar
  have hG0 (n : ℕ) : ∀ᵐ y, y ∉ t → testToLp (G n) y = 0 := by
    filter_upwards [(memLp_testFunction (G n)).coeFn_toLp] with y hy hyt
    exact hy.trans (image_eq_zero_of_notMem_tsupport fun h ↦ hyt (hGs n h))
  have hf0 : ∀ᵐ y, y ∉ t → f y = 0 := by
    filter_upwards [hf] with y hy hyt
    exact hy fun h ↦ hyt (self_subset_cthickening s h)
  have hlim : Tendsto (fun n ↦ inner ℂ k (testToLp (G n))) atTop (𝓝 (inner ℂ k f)) :=
    tendsto_const_nhds.inner hL2
  rw [hinner f hf0] at hlim
  refine tendsto_nhds_unique hx ((hlim.comp hns.tendsto_atTop).congr fun n ↦ ?_)
  have hxG : x ∉ tsupport (G (ns n) : ℂ → ℂ) := fun h ↦
    hxt (cthickening_mono (by linarith) s (hGs _ h))
  rw [Function.comp_apply, hinner _ (hG0 _), testTransform_eq_integral
    ((one_le_of_testFunction _).continuous.integrable_of_hasCompactSupport
      (G (ns n)).property.2) hxG]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_testFunction (G (ns n))).coeFn_toLp] with y hy
  have hy' : testToLp (G (ns n)) y = (G (ns n) : ℂ → ℂ) y := hy
  rw [hy', smul_eq_mul, one_div_mul_eq_div]

private theorem hasStandardKernel_beurling :
    HasStandardKernel beurling (fun x y ↦ 1 / (x - y) ^ 2) 20 1 where
  exponent_pos := one_pos
  norm_le x y _ := by
    rw [norm_div, norm_one, norm_pow, Complex.finrank_real_complex, dist_eq_norm]
    gcongr
    norm_num
  norm_sub_add_norm_sub_le x y y' h := by
    have key (a b : ℂ) (hab : 2 * ‖a - b‖ < ‖a‖) :
        ‖1 / a ^ 2 - 1 / b ^ 2‖ ≤ 10 * ‖a - b‖ / ‖a‖ ^ 3 := by
      have ha : 0 < ‖a‖ := lt_of_le_of_lt (by positivity) hab
      have hb : ‖a‖ / 2 ≤ ‖b‖ := by
        have := norm_sub_norm_le a b
        linarith
      have hb' : ‖b‖ ≤ 3 / 2 * ‖a‖ := by
        have := norm_sub_norm_le b a
        rw [norm_sub_rev] at this
        linarith
      have ha0 : a ≠ 0 := norm_pos_iff.1 ha
      have hb0 : b ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hb)
      have e : 1 / a ^ 2 - 1 / b ^ 2 = (b - a) * (b + a) / (a ^ 2 * b ^ 2) := by
        field_simp
        ring
      have hsum : ‖b + a‖ ≤ 5 / 2 * ‖a‖ := (norm_add_le _ _).trans (by linarith)
      rw [e, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_sub_rev]
      calc ‖a - b‖ * ‖b + a‖ / (‖a‖ ^ 2 * ‖b‖ ^ 2)
          ≤ ‖a - b‖ * (5 / 2 * ‖a‖) / (‖a‖ ^ 2 * (‖a‖ / 2) ^ 2) := by gcongr
        _ = 10 * ‖a - b‖ / ‖a‖ ^ 3 := by
            field_simp
            ring
    rw [dist_eq_norm, dist_eq_norm] at h
    have h1 := key (x - y) (x - y') (by rwa [sub_sub_sub_cancel_left, norm_sub_rev])
    have h2 := key (y - x) (y' - x) (by rwa [sub_sub_sub_cancel_right, norm_sub_rev y x])
    rw [sub_sub_sub_cancel_left, norm_sub_rev y' y] at h1
    rw [sub_sub_sub_cancel_right, norm_sub_rev y x] at h2
    have h3 : ((Module.finrank ℝ ℂ : ℕ) : ℝ) + 1 = (3 : ℕ) := by
      rw [Complex.finrank_real_complex]
      norm_num
    rw [h3, Real.rpow_natCast, Real.rpow_one, dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
    exact (add_le_add h1 h2).trans_eq (by ring)
  ae_apply_eq_integral f s hs hf := by
    have h (n : ℕ) := beurling_ae_eq_integral_of_cthickening f hs hf
      (δ := 1 / (n + 1)) (by positivity)
    filter_upwards [ae_all_iff.2 h] with x hx hxs
    have hlim : Tendsto (fun n : ℕ ↦ 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    obtain ⟨ε, hε, hxε⟩ : ∃ ε : ℝ, 0 < ε ∧ x ∉ cthickening ε s := by
      rw [← hs.isClosed.closure_eq, closure_eq_iInter_cthickening] at hxs
      simpa using hxs
    obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hε).exists
    exact hx n fun h ↦ hxε (cthickening_mono hn.le s h)

/-- The Beurling–Ahlfors transform (15) extends to a bounded operator on `L²(ℂ)`, which is a
Calderón–Zygmund operator with kernel `1/(ζ - z)²`. -/
theorem exists_beurlingOperator :
    ∃ (T : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ)) (C : ℝ≥0),
      TauCeti.HasStandardKernel T (fun x y ↦ 1 / (x - y) ^ 2) C 1 ∧
      ∀ (f : ℂ → ℂ) (hf : MemLp f 2 volume), ContDiff ℝ 1 f → HasCompactSupport f →
        ∀ᵐ ζ, HasBeurlingTransformAt f ζ (T (hf.toLp f) ζ) := by
  refine ⟨beurling, 20, hasStandardKernel_beurling, fun f hf hfd hc ↦ ?_⟩
  filter_upwards [beurling_toLp_ae hfd hc hf] with ζ hζ
  rw [hζ]
  exact hasBeurlingTransformAt_dz_cauchyTransform hfd hc ζ

/-- The boundedness of (15) from `L^p(ω)` to `L^p(ω)` for `ω ∈ A_p`, `1 < p < ∞`, on `C¹` functions
with compact support, for which the limit exists at every point.  (These functions are dense, so
this is the bound for the operator on `L^p(ω)`, which is not constructed here.) -/
theorem exists_weighted_beurling_bound {p : ℝ} (hp : 1 < p) {w : ℂ → ℝ} (hw : IsMuckenhoupt p w) :
    ∃ A : ℝ≥0, ∀ f : ℂ → ℂ, ContDiff ℝ 1 f → HasCompactSupport f →
      ∃ u : ℂ → ℂ, (∀ ζ, HasBeurlingTransformAt f ζ (u ζ)) ∧
        ∫⁻ z, ‖u z‖ₑ ^ p * ENNReal.ofReal (w z) ≤
          A * ∫⁻ z, ‖f z‖ₑ ^ p * ENNReal.ofReal (w z) := by
  obtain ⟨T, C, hT, hpv⟩ := exists_beurlingOperator
  obtain ⟨A, hA⟩ := exists_weighted_bound hT hp hw
  refine ⟨A, fun f hf hc ↦ ?_⟩
  have hfm : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  have hex (ζ : ℂ) : ∃ u, HasBeurlingTransformAt f ζ u :=
    ⟨_, hasBeurlingTransformAt_dz_cauchyTransform hf hc ζ⟩
  choose u hu using hex
  have hTu : T (hfm.toLp f) =ᵐ[volume] u := by
    filter_upwards [hpv f hfm hf hc] with ζ hζ
    exact tendsto_nhds_unique hζ (hu ζ)
  have hff : hfm.toLp f =ᵐ[volume] f := hfm.coeFn_toLp
  have h := hA (hfm.toLp f) ?_
  · refine ⟨u, hu, ?_⟩
    have h1 : ∫⁻ z, ‖u z‖ₑ ^ p * ENNReal.ofReal (w z) =
        ∫⁻ z, ‖T (hfm.toLp f) z‖ₑ ^ p * ENNReal.ofReal (w z) :=
      lintegral_congr_ae (by filter_upwards [hTu] with z hz; rw [hz])
    have h2 : ∫⁻ z, ‖(hfm.toLp f) z‖ₑ ^ p * ENNReal.ofReal (w z) =
        ∫⁻ z, ‖f z‖ₑ ^ p * ENNReal.ofReal (w z) :=
      lintegral_congr_ae (by filter_upwards [hff] with z hz; rw [hz])
    rwa [h1, ← h2]
  · obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨R, by
      filter_upwards [hff] with z hz hzR
      rw [hz]
      refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
      have : ‖z‖ ≤ R := by simpa using hR h
      linarith⟩

end FockTraces
