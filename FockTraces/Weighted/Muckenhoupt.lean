/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Defs
public import TauCeti.MeasureTheory.Integral.MaximalFunction.Doubling
public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint

/-!
# Consequences of the `A_p` condition

For `w ∈ A_p` which is not a.e. zero, the functions `W = w` and `v = w^{-1/(p-1)}`, with values in
`[0, ∞]`, are weights which are finite and positive on every disc, and the measures `W dm` and
`v dm` are doubling.  Also the `L^p` bound of the uncentred maximal function of a doubling measure.

These are the facts on `A_p` weights used in the proof of the weighted bound of Calderón–Zygmund
operators (Stein, *Harmonic analysis*, Ch. V) and of the absolute convergence in Theorem 15.
The proofs use Hölder's inequality and, for the maximal function, Marcinkiewicz interpolation
between the weak type `(1,1)` and `L^∞` bounds.
-/

open MeasureTheory Metric Set Complex TauCeti
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- A measurable representative of an `A_p` weight which is positive a.e. -/
structure ApWeight (p : ℝ) (W : ℂ → ℝ≥0∞) : Prop where
  /-- The weight is measurable. -/
  measurable : Measurable W
  /-- The weight is finite everywhere. -/
  ne_top : ∀ z, W z ≠ ∞
  /-- The weight is positive a.e. -/
  ae_ne_zero : ∀ᵐ z, W z ≠ 0
  /-- The weight is locally integrable. -/
  setLIntegral_ne_top : ∀ (a : ℂ) (r : ℝ), ∫⁻ z in ball a r, W z ≠ ∞
  /-- The `A_p` condition. -/
  exists_le : ∃ A : ℝ≥0, ∀ (a : ℂ) (r : ℝ), 0 < r →
    (∫⁻ z in ball a r, W z) * (∫⁻ z in ball a r, W z ^ (-(1 / (p - 1)))) ^ (p - 1) ≤
      A * volume (ball a r) ^ p

/-- The averaged form of the `A_p` condition, in terms of the integrals. -/
private theorem laverage_mul_rpow {p : ℝ} (hp : 1 < p) {x y V : ℝ≥0∞} (hV : V ≠ 0)
    (hV' : V ≠ ∞) : x / V * (y / V) ^ (p - 1) = x * y ^ (p - 1) / V ^ p := by
  have hp1 : 0 ≤ p - 1 := by linarith
  have h : V ^ p = V * V ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [ENNReal.rpow_add _ _ hV hV', ENNReal.rpow_one]
  rw [ENNReal.div_rpow_of_nonneg _ _ hp1, h, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inl hV) (.inl hV')]
  ring

/-- A weight which satisfies the averaged `A_p` condition on the discs about the origin, and
which is not a.e. zero, is positive a.e. -/
private theorem ae_ne_zero_of_laverage_mul_le {p : ℝ} (hp : 1 < p) {W : ℂ → ℝ≥0∞}
    (hWm : Measurable W) {A : ℝ≥0∞} (hA : A ≠ ∞)
    (hap : ∀ (a : ℂ) (r : ℝ), 0 < r → (∫⁻ z in ball a r, W z) / volume (ball a r) *
      ((∫⁻ z in ball a r, W z ^ (-(1 / (p - 1)))) / volume (ball a r)) ^ (p - 1) ≤ A)
    (hP : volume {z | W z ≠ 0} ≠ 0) : ∀ᵐ z, W z ≠ 0 := by
  by_contra h0
  have hZ : volume {z | W z = 0} ≠ 0 := by
    rw [ae_iff] at h0
    simpa only [not_not] using h0
  have hex (s : Set ℂ) (hs : volume s ≠ 0) : ∀ᶠ n : ℕ in Filter.atTop,
      volume (s ∩ ball 0 n) ≠ 0 := by
    have h : ∃ n : ℕ, volume (s ∩ ball 0 n) ≠ 0 := by
      by_contra! h
      refine hs ?_
      rw [← inter_univ s, ← iUnion_ball_nat (0 : ℂ), inter_iUnion]
      exact measure_iUnion_null h
    obtain ⟨n, hn⟩ := h
    filter_upwards [Filter.eventually_ge_atTop n] with m hm h0
    exact hn (measure_mono_null
      (inter_subset_inter_right _ (ball_subset_ball (Nat.cast_le.2 hm))) h0)
  obtain ⟨n, ⟨hnZ, hnP⟩, hn0⟩ :=
    (((hex _ hZ).and (hex _ hP)).and (Filter.eventually_gt_atTop 0)).exists
  have hr : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  set B := ball (0 : ℂ) n
  have h1 : ∫⁻ z in B, W z ≠ 0 := by
    intro h
    rw [lintegral_eq_zero_iff hWm] at h
    refine hnP ?_
    rw [← Measure.restrict_apply' measurableSet_ball]
    exact ae_iff.1 h
  have h2 : ∫⁻ z in B, W z ^ (-(1 / (p - 1))) = ∞ := by
    refine top_unique ?_
    have hZm : MeasurableSet {z | W z = 0} := hWm (measurableSet_singleton 0)
    calc (∞ : ℝ≥0∞) = ∫⁻ _ in {z | W z = 0} ∩ B, ∞ := by
          rw [setLIntegral_const, ENNReal.top_mul hnZ]
      _ ≤ ∫⁻ z in {z | W z = 0} ∩ B, W z ^ (-(1 / (p - 1))) := by
          refine setLIntegral_mono' (hZm.inter measurableSet_ball) fun z hz ↦ ?_
          rw [hz.1, ENNReal.zero_rpow_of_neg]
          exact neg_lt_zero.2 (one_div_pos.2 (by linarith))
      _ ≤ _ := lintegral_mono_set inter_subset_right
  have h := hap 0 n hr
  rw [h2, ENNReal.top_div_of_ne_top measure_ball_lt_top.ne,
    ENNReal.top_rpow_of_pos (by linarith), ENNReal.mul_top
      (ENNReal.div_ne_zero.2 ⟨h1, measure_ball_lt_top.ne⟩)] at h
  exact hA (top_unique h)

/-- An `A_p` weight is either zero a.e. or has a representative which is positive a.e. -/
theorem exists_apWeight {p : ℝ} (hp : 1 < p) {w : ℂ → ℝ} (hw : IsMuckenhoupt p w) :
    (∀ᵐ z, w z = 0) ∨
      ∃ W : ℂ → ℝ≥0∞, ApWeight p W ∧ (fun z ↦ ENNReal.ofReal (w z)) =ᵐ[volume] W := by
  obtain ⟨hw0, hloc, A, hA⟩ := hw
  refine or_iff_not_imp_left.2 fun hnz ↦ ?_
  have hwm : AEMeasurable w volume := hloc.aestronglyMeasurable.aemeasurable
  set w' := hwm.mk w
  set W : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (w' z)
  have hWm : Measurable W := hwm.measurable_mk.ennreal_ofReal
  have hae : (fun z ↦ ENNReal.ofReal (w z)) =ᵐ[volume] W := by
    filter_upwards [hwm.ae_eq_mk] with z hz
    simp only [W, hz, w']
  have hfin (a : ℂ) (r : ℝ) : ∫⁻ z in ball a r, W z ≠ ∞ := by
    have h : IntegrableOn w (ball a r) :=
      (hloc.integrableOn_isCompact (isCompact_closedBall a r)).mono_set ball_subset_closedBall
    rw [← lintegral_congr_ae (ae_restrict_of_ae hae)]
    refine ne_top_of_le_ne_top h.hasFiniteIntegral.ne (lintegral_mono fun z ↦ ?_)
    exact Real.ofReal_le_eNorm _
  have hap (a : ℂ) (r : ℝ) (hr : 0 < r) :
      (∫⁻ z in ball a r, W z) / volume (ball a r) *
        ((∫⁻ z in ball a r, W z ^ (-(1 / (p - 1)))) / volume (ball a r)) ^ (p - 1) ≤ A := by
    have h := hA a r hr
    rw [setLAverage_eq, setLAverage_eq, lintegral_congr_ae (ae_restrict_of_ae hae)] at h
    refine le_of_eq_of_le ?_ h
    congr 3
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hae] with z hz
    rw [hz]
  have hpos : ∀ᵐ z, W z ≠ 0 := by
    refine ae_ne_zero_of_laverage_mul_le hp hWm ENNReal.coe_ne_top hap fun h ↦ hnz ?_
    have h' : ∀ᵐ z, W z = 0 := by
      rw [ae_iff]
      exact h
    filter_upwards [h', hae] with z hz hz'
    rw [hz, ENNReal.ofReal_eq_zero] at hz'
    exact le_antisymm hz' (hw0 z)
  refine ⟨W, ⟨hWm, fun _ ↦ ENNReal.ofReal_ne_top, hpos, hfin, A, fun a r hr ↦ ?_⟩, hae⟩
  have hV : volume (ball a r) ≠ 0 := (measure_ball_pos volume a hr).ne'
  have hV' : volume (ball a r) ≠ ∞ := measure_ball_lt_top.ne
  have h := hap a r hr
  rw [laverage_mul_rpow hp hV hV', ENNReal.div_le_iff
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV) hV').ne'
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) hV')] at h
  exact h

namespace ApWeight

variable {p : ℝ} {W : ℂ → ℝ≥0∞}

/-- The dual weight `v = W^{-1/(p-1)}`. -/
def dual (p : ℝ) (W : ℂ → ℝ≥0∞) (z : ℂ) : ℝ≥0∞ := W z ^ (-(1 / (p - 1)))

/-- The dual weight is measurable. -/
theorem measurable_dual (h : ApWeight p W) : Measurable (dual p W) :=
  h.measurable.pow_const _

/-- The dual weight is finite a.e. -/
theorem ae_dual_ne_top (h : ApWeight p W) (hp : 1 < p) : ∀ᵐ z, dual p W z ≠ ∞ := by
  filter_upwards [h.ae_ne_zero] with z hz
  have : 0 < 1 / (p - 1) := one_div_pos.2 (by linarith)
  simp only [dual, ne_eq, ENNReal.rpow_eq_top_iff, not_or, not_and, not_lt]
  exact ⟨fun h0 ↦ absurd h0 hz, fun htop ↦ absurd htop (h.ne_top z)⟩

/-- The dual weight does not vanish. -/
theorem dual_ne_zero (h : ApWeight p W) (hp : 1 < p) (z : ℂ) : dual p W z ≠ 0 := by
  have : 0 < 1 / (p - 1) := one_div_pos.2 (by linarith)
  simp only [dual, ne_eq, ENNReal.rpow_eq_zero_iff, not_or, not_and, not_lt]
  exact ⟨fun _ ↦ by linarith, fun htop ↦ absurd htop (h.ne_top z)⟩

/-- Every disc has positive `W`-mass. -/
theorem setLIntegral_ball_ne_zero (h : ApWeight p W) (a : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ z in ball a r, W z ≠ 0 := by
  have hs : volume (Function.support W)ᶜ = 0 := mem_ae_iff.1 h.ae_ne_zero
  rw [← pos_iff_ne_zero, setLIntegral_pos_iff h.measurable, inter_comm, measure_inter_conull hs]
  exact measure_ball_pos volume a hr

private theorem setLIntegral_ball_dual_ne_zero (h : ApWeight p W) (hp : 1 < p) (a : ℂ) {r : ℝ}
    (hr : 0 < r) : ∫⁻ z in ball a r, dual p W z ≠ 0 := by
  rw [← pos_iff_ne_zero, setLIntegral_pos_iff h.measurable_dual, inter_comm,
    show Function.support (dual p W) = univ from eq_univ_of_forall (h.dual_ne_zero hp), inter_univ]
  exact measure_ball_pos volume a hr

/-- Every disc has finite `v`-mass. -/
theorem setLIntegral_ball_dual_ne_top (h : ApWeight p W) (hp : 1 < p) (a : ℂ) (r : ℝ) :
    ∫⁻ z in ball a r, dual p W z ≠ ∞ := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr]
    simp
  intro htop
  obtain ⟨A, hA⟩ := h.exists_le
  have h1 := hA a r hr
  change _ * (∫⁻ z in ball a r, dual p W z) ^ (p - 1) ≤ _ at h1
  rw [htop, ENNReal.top_rpow_of_pos (by linarith),
    ENNReal.mul_top (h.setLIntegral_ball_ne_zero a hr)] at h1
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) measure_ball_lt_top.ne) (top_unique h1)

/-- Hölder's inequality: `|E|^p ≤ W(E) v(E)^{p-1}`. -/
private theorem volume_rpow_le (h : ApWeight p W) (hp : 1 < p) (E : Set ℂ) :
    volume E ^ p ≤ (∫⁻ z in E, W z) * (∫⁻ z in E, dual p W z) ^ (p - 1) := by
  have hp0 : 0 < p := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have h1 : volume E ≤ (∫⁻ z in E, W z) ^ (1 / p) *
      (∫⁻ z in E, dual p W z) ^ (1 / (p / (p - 1))) := by
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict E) hpq
      (h.measurable.pow_const (1 / p)).aemeasurable
      (h.measurable.pow_const (-(1 / p))).aemeasurable
    have hone : ∫⁻ z in E, (fun z ↦ W z ^ (1 / p)) z * (fun z ↦ W z ^ (-(1 / p))) z =
        volume E := by
      rw [← setLIntegral_one E]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [h.ae_ne_zero] with z hz
      rw [← ENNReal.rpow_add _ _ hz (h.ne_top z), add_neg_cancel, ENNReal.rpow_zero]
    have hW (z : ℂ) : (W z ^ (1 / p)) ^ p = W z := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    have hv (z : ℂ) : (W z ^ (-(1 / p))) ^ (p / (p - 1)) = dual p W z := by
      rw [← ENNReal.rpow_mul, dual]
      congr 1
      field_simp
    simp only [Pi.mul_apply] at hH
    rw [hone] at hH
    simpa only [hW, hv] using hH
  refine (ENNReal.rpow_le_rpow h1 hp0.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  congr 2
  field_simp

/-- A subset of a disc with a fixed proportion of its area carries a fixed proportion of the mass
of `W` and of `v`. -/
theorem exists_le_mul (h : ApWeight p W) (hp : 1 < p) (c : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (a : ℂ) (r : ℝ) (E : Set ℂ), 0 < r → E ⊆ ball a r →
      volume (ball a r) ≤ c * volume E →
      ∫⁻ z in ball a r, W z ≤ C * ∫⁻ z in E, W z ∧
      ∫⁻ z in ball a r, dual p W z ≤ C * ∫⁻ z in E, dual p W z := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  obtain ⟨A, hA⟩ := h.exists_le
  set D : ℝ≥0 := A * c ^ p with hD
  refine ⟨max D (D ^ (p - 1)⁻¹), fun a r E hr hE hc ↦ ?_⟩
  set wB := ∫⁻ z in ball a r, W z
  set vB := ∫⁻ z in ball a r, dual p W z
  set wE := ∫⁻ z in E, W z
  set vE := ∫⁻ z in E, dual p W z
  have hwB0 : wB ≠ 0 := h.setLIntegral_ball_ne_zero a hr
  have hwBt : wB ≠ ∞ := h.setLIntegral_ne_top a r
  have hvB0 : vB ≠ 0 := h.setLIntegral_ball_dual_ne_zero hp a hr
  have hvBt : vB ≠ ∞ := h.setLIntegral_ball_dual_ne_top hp a r
  have hmain : wB * vB ^ (p - 1) ≤ D * (wE * vE ^ (p - 1)) := by
    refine (hA a r hr).trans ?_
    calc (A : ℝ≥0∞) * volume (ball a r) ^ p ≤ A * (c * volume E) ^ p := by
          gcongr
      _ = A * (c : ℝ≥0∞) ^ p * volume E ^ p := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, mul_assoc]
      _ ≤ A * (c : ℝ≥0∞) ^ p * (wE * vE ^ (p - 1)) := by
          gcongr
          exact h.volume_rpow_le hp E
      _ = D * (wE * vE ^ (p - 1)) := by
          rw [hD, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hp0]
  have hvp0 : vB ^ (p - 1) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hvB0) hvBt).ne'
  have hvpt : vB ^ (p - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp1.le hvBt
  constructor
  · have h1 : wB * vB ^ (p - 1) ≤ (D * wE) * vB ^ (p - 1) := by
      refine hmain.trans ?_
      rw [mul_assoc]
      gcongr
      exact lintegral_mono_set hE
    refine ((ENNReal.mul_le_mul_iff_left hvp0 hvpt).1 h1).trans ?_
    gcongr
    exact le_max_left _ _
  · have h1 : wB * vB ^ (p - 1) ≤ wB * (D * vE ^ (p - 1)) := by
      refine hmain.trans ?_
      rw [mul_left_comm]
      gcongr
      exact lintegral_mono_set hE
    have h2 := (ENNReal.mul_le_mul_iff_right hwB0 hwBt).1 h1
    have h3 := ENNReal.rpow_le_rpow h2 (inv_nonneg.2 hp1.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp1.le), ENNReal.rpow_rpow_inv hp1.ne',
      ENNReal.rpow_rpow_inv hp1.ne', ← ENNReal.coe_rpow_of_nonneg _ (inv_nonneg.2 hp1.le)] at h3
    refine h3.trans ?_
    gcongr
    exact le_max_right _ _

/-- The measures `W dm` and `v dm` are doubling. -/
theorem exists_isDoubling (h : ApWeight p W) (hp : 1 < p) :
    ∃ D : ℝ≥0, IsDoubling (volume.withDensity W) D ∧
      IsDoubling (volume.withDensity (dual p W)) D := by
  obtain ⟨C, hC⟩ := h.exists_le_mul hp 4
  have key (x : ℂ) (r : ℝ) (hr : 0 < r) :=
    hC x (2 * r) (ball x r) (by positivity) (ball_subset_ball (by linarith)) (by
      rw [Complex.volume_ball, Complex.volume_ball, ENNReal.ofReal_mul zero_le_two, mul_pow,
        mul_assoc]
      norm_num)
  refine ⟨C, isDoubling_iff.2 fun x r ↦ ?_, isDoubling_iff.2 fun x r ↦ ?_⟩
  all_goals
    rcases le_or_gt r 0 with hr | hr
    · rw [ball_eq_empty.2 (show 2 * r ≤ 0 by linarith)]
      simp
    rw [withDensity_apply _ measurableSet_ball, withDensity_apply _ measurableSet_ball]
  · exact (key x r hr).1
  · exact (key x r hr).2

end ApWeight

/-- **The `L^p` bound of the uncentred maximal function** of a doubling measure. -/
theorem exists_lintegral_rpow_uncenteredMaximalFunction_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {D : ℝ≥0} (hD : IsDoubling μ D)
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ f : X → ℝ≥0∞, Measurable f →
      ∫⁻ x, uncenteredMaximalFunction μ f x ^ p ∂μ ≤ C * ∫⁻ x, f x ^ p ∂μ := by
  set K : ℝ≥0∞ := ENNReal.ofReal (p * (1 / 2) ^ (1 - p) / (p - 1)) *
    (ENNReal.ofReal (1 / 2)⁻¹ * (D ^ 2 : ℝ≥0∞))
  have hK : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top))
  refine ⟨K.toNNReal, fun f hf ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hK]
  have h := lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup (μ := μ) (ν := μ)
    (T := fun g : X → ℝ≥0∞ ↦ uncenteredMaximalFunction μ g) (v := f) (p := p) (b := 1)
    (c := 1 / 2) (d := 1 / 2) (A := (D ^ 2 : ℝ≥0∞)) hf.aemeasurable
    (measurable_uncenteredMaximalFunction μ f).aemeasurable hp zero_le_one (by norm_num)
    (by norm_num) (by norm_num)
    (fun g _ hg _ ↦ .of_forall fun y ↦
      uncenteredMaximalFunction_add_le (by simpa only [eNorm_eq_self] using hg) y)
    (fun g _ s ↦ mul_meas_lt_uncenteredMaximalFunction_le hD g s)
    (fun g _ ↦ .of_forall fun y ↦ by
      rw [ENNReal.ofReal_one, one_mul]
      exact uncenteredMaximalFunction_le_eLpNormEssSup μ g y)
  simpa only [eNorm_eq_self] using h

end FockTraces
