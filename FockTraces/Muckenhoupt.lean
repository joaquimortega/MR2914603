/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Defs
public import MarcoMassanedaOrtega.Examples
public import MarcoMassanedaOrtega.Metric

/-!
# `A_p` weights and the example `|z|^β` (Sections 2 and 5)

The condition (17), the weights `ρ^{p-2}` that are not `A_p`, and the bound `t ≤ β/2` for the
exponent of Lemma 3 when `φ(z) = |z|^β`.

## Implementation notes

The positivity and continuity of `ρ`
are those of the vendored library, and for `|z|^β` everything follows from `example_rpow`.

* In `not_isMuckenhoupt_rpow` the discs are `D(0, R)`, `R → ∞`. The integral of `ρ^{p-2}` over
  `D(0, R)` is bounded below by `c R^{(1-β/2)(p-2)+2}`, and that of `ρ^{q-2}` by its integral over
  `D(0, 1)`, which is a positive constant.
* NOTEBOOK: the displays of the paper for the example `|z|^β` have errors in signs and exponents.
  With `1/p + 1/q = 1`, (17) on `D(0, R)` would give `R^{1-β/2+β/p} ≤ C R²`, and the hypothesis
  `q - βq/2 + β < 0` says that `-1 - β/2 + β/p > 0`.
* NOTEBOOK: in the remark after Lemma 3 the paper takes `z = 0`, which only gives `t ≤ 2/β`.
  One takes `ζ = 0` and `|z| → ∞` in Lemma 3 (`IsLemma3Exponent.le_half_of_rpow`).
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-! ### Helpers -/

/-- The average over a disc of a function bounded by `B` is at most `B`. -/
private theorem laverage_ball_le {f : ℂ → ℝ≥0∞} {B : ℝ≥0∞} (h : ∀ z, f z ≤ B) (a : ℂ) (r : ℝ) :
    (⨍⁻ z in ball a r, f z) ≤ B :=
  (setLAverage_le_essSup _ _).trans (essSup_le_of_ae_le _ (Eventually.of_forall h))

/-- `∫_D ρ^s dσ = ∫_D ρ^{s-2} dm`. -/
private theorem lintegral_sigmaMeasure_rpow {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) (s : ℝ) (D : Set ℂ) (hD : MeasurableSet D) :
    ∫⁻ z in D, ENNReal.ofReal (massRadius μ z ^ s) ∂(sigmaMeasure μ) =
      ∫⁻ z in D, ENNReal.ofReal (massRadius μ z ^ (s - 2)) := by
  have hm : Measurable fun z ↦ ENNReal.ofReal ((massRadius μ z ^ 2)⁻¹) :=
    ENNReal.measurable_ofReal.comp ((continuous_massRadius_any μ).pow 2).measurable.inv
  have hs : Measurable fun z ↦ ENNReal.ofReal (massRadius μ z ^ s) :=
    ENNReal.measurable_ofReal.comp ((continuous_massRadius_any μ).measurable.pow_const s)
  rw [sigmaMeasure, setLIntegral_withDensity_eq_setLIntegral_mul _ hm hs hD]
  refine lintegral_congr fun z ↦ ?_
  have h0 := hμ.massRadius_pos z
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub h0, Real.rpow_two,
    div_eq_inv_mul]

/-- The `A_p` quotient of two integrals `I`, `J` over a set of measure `V`. -/
private theorem div_mul_div_rpow_eq {p q : ℝ} (hpq : p.HolderConjugate q) (I J : ℝ≥0∞)
    {V : ℝ≥0∞} (hV0 : V ≠ 0) (hV : V ≠ ∞) :
    I / V * (J / V) ^ (p - 1) = (I ^ (1 / p) * J ^ (1 / q) / V) ^ p := by
  have hp := hpq.pos
  have hp1 : 0 ≤ p - 1 := hpq.sub_one_pos.le
  have hpq' : 1 / q * p = p - 1 := by
    rw [one_div, inv_mul_eq_div, div_eq_iff hpq.symm.ne_zero]
    exact (hpq.sub_one_mul_conj).symm
  have e : V⁻¹ * V⁻¹ ^ (p - 1) = V⁻¹ ^ p := by
    conv_lhs => lhs; rw [← ENNReal.rpow_one V⁻¹]
    rw [← ENNReal.rpow_add _ _ (ENNReal.inv_ne_zero.2 hV) (ENNReal.inv_ne_top.2 hV0),
      add_sub_cancel]
  rw [div_eq_mul_inv I, div_eq_mul_inv J, div_eq_mul_inv (I ^ (1 / p) * J ^ (1 / q))]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.mul_rpow_of_nonneg _ _ hp1, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one, hpq', ← e]
  ring

/-- (16) for `ω = ρ^{p-2}` in terms of Lebesgue integrals. -/
private theorem isMuckenhoupt_iff_lintegral {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {p q : ℝ} (hpq : p.HolderConjugate q) :
    IsMuckenhoupt p (fun z ↦ massRadius μ z ^ (p - 2)) ↔
      ∃ A : ℝ≥0, ∀ (a : ℂ) (r : ℝ), 0 < r →
        (∫⁻ z in ball a r, ENNReal.ofReal (massRadius μ z ^ (p - 2))) ^ (1 / p) *
          (∫⁻ z in ball a r, ENNReal.ofReal (massRadius μ z ^ (q - 2))) ^ (1 / q) ≤
            A * volume (ball a r) := by
  have hp := hpq.pos
  have hpos := hμ.massRadius_pos
  have hexp : (p - 2) * (-(1 / (p - 1))) = q - 2 := by
    have h1 : p - 1 ≠ 0 := hpq.sub_one_pos.ne'
    rw [hpq.conjugate_eq]
    field_simp
    ring
  have hneg : ∀ z, ENNReal.ofReal (massRadius μ z ^ (p - 2)) ^ (-(1 / (p - 1))) =
      ENNReal.ofReal (massRadius μ z ^ (q - 2)) := fun z ↦ by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (hpos z) _),
      ← Real.rpow_mul (hpos z).le, hexp]
  have key : ∀ (A : ℝ≥0) (a : ℂ) (r : ℝ), 0 < r →
      (((⨍⁻ z in ball a r, ENNReal.ofReal (massRadius μ z ^ (p - 2))) *
        (⨍⁻ z in ball a r, ENNReal.ofReal (massRadius μ z ^ (p - 2)) ^ (-(1 / (p - 1)))) ^
          (p - 1) ≤ (A : ℝ≥0∞) ^ p) ↔
      (∫⁻ z in ball a r, ENNReal.ofReal (massRadius μ z ^ (p - 2))) ^ (1 / p) *
        (∫⁻ z in ball a r, ENNReal.ofReal (massRadius μ z ^ (q - 2))) ^ (1 / q) ≤
          A * volume (ball a r)) := by
    intro A a r hr
    have hV0 : volume (ball a r) ≠ 0 := (measure_ball_pos _ a hr).ne'
    have hV : volume (ball a r) ≠ ∞ := measure_ball_lt_top.ne
    simp only [hneg, setLAverage_eq]
    rw [div_mul_div_rpow_eq hpq _ _ hV0 hV, ENNReal.rpow_le_rpow_iff hp,
      ENNReal.div_le_iff hV0 hV]
  have hc : Continuous fun z ↦ massRadius μ z ^ (p - 2) :=
    (continuous_massRadius_any μ).rpow_const fun z ↦ Or.inl (hpos z).ne'
  constructor
  · rintro ⟨-, -, A, hA⟩
    refine ⟨A ^ (1 / p), fun a r hr ↦ (key _ a r hr).1 ((hA a r hr).trans_eq ?_)⟩
    rw [ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.2 hp.le), ← ENNReal.rpow_mul,
      one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  · rintro ⟨A, hA⟩
    refine ⟨fun z ↦ Real.rpow_nonneg (hpos z).le _, hc.locallyIntegrable, A ^ p, fun a r hr ↦ ?_⟩
    rw [ENNReal.coe_rpow_of_nonneg _ hp.le]
    exact (key A a r hr).2 (hA a r hr)

/-- A positive power of `x` is not bounded as `x → ∞`. -/
private theorem not_eventually_rpow_le {ε C : ℝ} (hε : 0 < ε) :
    ¬ ∀ᶠ x : ℝ in atTop, x ^ ε ≤ C := fun h ↦ by
  obtain ⟨x, h1, h2⟩ := (h.and ((tendsto_rpow_atTop hε).eventually_gt_atTop C)).exists
  exact h2.not_ge h1

/-! ### The condition (17) -/

/-- The equivalence of (16), for `ω = ρ^{p-2}`, and (17): with `dν = ρ⁻² dm` and `1/p + 1/q = 1`,
`(1/|D|) (∫_D ρ^p dν)^{1/p} (∫_D ρ^q dν)^{1/q} ≤ A` for all the discs `D`. -/
theorem isMuckenhoupt_iff {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    IsMuckenhoupt p (fun z ↦ massRadius μ z ^ (p - 2)) ↔
      ∃ A : ℝ≥0, ∀ (a : ℂ) (r : ℝ), 0 < r →
        (∫⁻ z in ball a r, ENNReal.ofReal (massRadius μ z ^ p) ∂(sigmaMeasure μ)) ^ (1 / p) *
          (∫⁻ z in ball a r, ENNReal.ofReal (massRadius μ z ^ q) ∂(sigmaMeasure μ)) ^ (1 / q) ≤
            A * volume (ball a r) := by
  rw [isMuckenhoupt_iff_lintegral hμ hpq]
  simp only [lintegral_sigmaMeasure_rpow hμ _ _ measurableSet_ball]

/-- (17) is symmetric in `p` and `q`. -/
theorem isMuckenhoupt_symm {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    IsMuckenhoupt p (fun z ↦ massRadius μ z ^ (p - 2)) ↔
      IsMuckenhoupt q fun z ↦ massRadius μ z ^ (q - 2) := by
  rw [isMuckenhoupt_iff hμ hpq, isMuckenhoupt_iff hμ hpq.symm]
  simp only [mul_comm]

/-- (17) is trivially satisfied if `p = 2`. -/
theorem isMuckenhoupt_two (μ : Measure ℂ) :
    IsMuckenhoupt 2 fun z ↦ massRadius μ z ^ (2 - 2 : ℝ) := by
  have e : (fun z ↦ massRadius μ z ^ (2 - 2 : ℝ)) = fun _ ↦ 1 := by
    funext z
    rw [sub_self, Real.rpow_zero]
  rw [e]
  refine ⟨fun _ ↦ zero_le_one, locallyIntegrable_const _, 1, fun a r _ ↦ ?_⟩
  have h1 : (⨍⁻ _ in ball a r, (1 : ℝ≥0∞)) ≤ 1 := laverage_ball_le (fun _ ↦ le_rfl) a r
  simp only [ENNReal.ofReal_one, ENNReal.one_rpow, ENNReal.coe_one]
  exact mul_le_one h1 (ENNReal.rpow_le_one h1 (by norm_num))

/-- (17) is satisfied for all `p` if `ρ ≃ 1`. -/
theorem isMuckenhoupt_of_bounds {μ : Measure ℂ} {A : ℝ} (hA : 0 < A)
    (h : ∀ z, A⁻¹ ≤ massRadius μ z ∧ massRadius μ z ≤ A) {p : ℝ} (hp : 1 < p) :
    IsMuckenhoupt p fun z ↦ massRadius μ z ^ (p - 2) := by
  have hpos : ∀ z, 0 < massRadius μ z := fun z ↦ (inv_pos.2 hA).trans_le (h z).1
  have hc : Continuous fun z ↦ massRadius μ z ^ (p - 2) :=
    (continuous_massRadius_any μ).rpow_const fun z ↦ Or.inl (hpos z).ne'
  have key : ∀ s : ℝ, ∃ B : ℝ≥0, ∀ z, ENNReal.ofReal (massRadius μ z) ^ s ≤ B := by
    intro s
    rcases le_total 0 s with hs | hs
    · refine ⟨(A ^ s).toNNReal, fun z ↦ ?_⟩
      rw [ENNReal.ofReal_rpow_of_pos (hpos z)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hpos z).le (h z).2 hs)
    · refine ⟨(A⁻¹ ^ s).toNNReal, fun z ↦ ?_⟩
      rw [ENNReal.ofReal_rpow_of_pos (hpos z)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (inv_pos.2 hA) (h z).1 hs)
  obtain ⟨B₁, h₁⟩ := key (p - 2)
  obtain ⟨B₂, h₂⟩ := key ((p - 2) * (-(1 / (p - 1))))
  refine ⟨fun z ↦ Real.rpow_nonneg (hpos z).le _, hc.locallyIntegrable, B₁ * B₂ ^ (p - 1), ?_⟩
  intro a r _
  have e₁ : (⨍⁻ z in ball a r, ENNReal.ofReal (massRadius μ z ^ (p - 2))) ≤ B₁ :=
    laverage_ball_le (fun z ↦ by
      rw [← ENNReal.ofReal_rpow_of_pos (hpos z)]
      exact h₁ z) a r
  have e₂ : (⨍⁻ z in ball a r, ENNReal.ofReal (massRadius μ z ^ (p - 2)) ^ (-(1 / (p - 1)))) ≤
      B₂ :=
    laverage_ball_le (fun z ↦ by
      rw [← ENNReal.ofReal_rpow_of_pos (hpos z), ← ENNReal.rpow_mul]
      exact h₂ z) a r
  have hp1 := sub_pos.2 hp
  calc _ ≤ (B₁ : ℝ≥0∞) * (B₂ : ℝ≥0∞) ^ (p - 1) := by gcongr
    _ = _ := by rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hp1.le]

/-! ### The discs `D(0, R)` for `φ(z) = |z|^β` -/

/-- Lower bound of `∫_{D(0, R)} ρ^s` for `s ≤ 0`, when `ρ(z) ≤ A (1 + |z|)^e` with `e ≤ 0`. -/
private theorem ofReal_le_lintegral_ball_rpow_of_le {ρ : ℂ → ℝ} (hρ : ∀ z, 0 < ρ z) {A e s R : ℝ}
    (hA : 0 < A) (he : e ≤ 0) (hs : s ≤ 0) (h : ∀ z, ρ z ≤ A * (1 + ‖z‖) ^ e) (hR : 0 ≤ R) :
    ENNReal.ofReal (A ^ s * (2 * Real.pi / (e * s + 2)) * R ^ (e * s + 2)) ≤
      ∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (ρ z ^ s) := by
  have hes : 0 ≤ e * s := mul_nonneg_of_nonpos_of_nonpos he hs
  have hpt : ∀ᵐ z : ℂ, z ∈ ball (0 : ℂ) R →
      ENNReal.ofReal (A ^ s) * ENNReal.ofReal (‖z‖ ^ (e * s)) ≤ ENNReal.ofReal (ρ z ^ s) := by
    have h0 : ∀ᵐ z : ℂ, z ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [h0] with z hz _
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ρ z ≤ A * ‖z‖ ^ e := (h z).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hz0 (by linarith) he) hA.le)
    have h2 := Real.rpow_le_rpow_of_nonpos (hρ z) h1 hs
    rwa [Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul hz0.le] at h2
  refine le_of_eq_of_le ?_ (setLIntegral_mono_ae' measurableSet_ball hpt)
  rw [lintegral_const_mul _ (by fun_prop),
    MMO.ExMeasure.lintegral_ball_zero_norm_rpow (by linarith) hR,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- `∫_{D(0, R)} ρ^s` is bounded below for `R ≥ 1` if `s ≥ 0` and `A⁻¹ (1 + |z|)^e ≤ ρ(z)` with
`e ≤ 0`. -/
private theorem exists_le_lintegral_ball_rpow_of_le {ρ : ℂ → ℝ} {A e s : ℝ} (hA : 0 < A)
    (he : e ≤ 0) (hs : 0 ≤ s) (h : ∀ z, A⁻¹ * (1 + ‖z‖) ^ e ≤ ρ z) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 1 ≤ R →
      ENNReal.ofReal c ≤ ∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (ρ z ^ s) := by
  set m : ℝ := (A⁻¹ * 2 ^ e) ^ s
  have hm0 : 0 < m := by positivity
  refine ⟨m * Real.pi, by positivity, fun R hR ↦ ?_⟩
  refine le_trans ?_ (lintegral_mono_set (ball_subset_ball hR))
  have hpt : ∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal m ≤ ENNReal.ofReal (ρ z ^ s) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hs)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (h z)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) he
  refine le_of_eq_of_le ?_ (setLIntegral_mono' measurableSet_ball hpt)
  rw [setLIntegral_const, Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.ofReal_mul hm0.le, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

/-! ### The examples -/

/-- The example of Section 5: for `φ(z) = |z|^β`, `1/p + 1/q = 1` and `q - βq/2 + β < 0`, the weight
`ρ^{p-2}` is not an `A_p` weight.  The condition implies `p < 2`.  (The displays of the paper
for this example have two misprints.) -/
theorem not_isMuckenhoupt_rpow {β p q : ℝ} (hβ : 0 < β) (hpq : p.HolderConjugate q)
    (h : q - β * q / 2 + β < 0) :
    ¬ IsMuckenhoupt p fun z ↦ massRadius (rpowDensity β) z ^ (p - 2) := by
  intro hM
  have hp := hpq.pos
  have hq := hpq.symm.pos
  obtain ⟨hw, A, hA, hρ⟩ := example_rpow hβ
  obtain ⟨Cd, hμ⟩ := hw.exists_isDoublingMeasure
  -- the condition forces `β > 2`, `q > 2`, `p < 2`
  have hβ2 : 2 < β := by
    by_contra hb
    nlinarith [mul_nonneg hq.le (sub_nonneg.2 (not_lt.1 hb))]
  have hq2 : 2 < q := by
    by_contra hc
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) (sub_pos.2 hβ2).le]
  have hp2 : p < 2 := by nlinarith [hpq.sub_one_mul_conj, hpq.lt]
  set e : ℝ := 1 - β / 2 with he
  have he0 : e < 0 := by linarith
  set γ : ℝ := e * (p - 2) with hγ
  have hγ0 : 0 < γ := mul_pos_of_neg_of_neg he0 (by linarith)
  obtain ⟨B, hB⟩ := (isMuckenhoupt_iff_lintegral hμ hpq).1 hM
  -- lower bounds for the integrals of `ρ^{p-2}` and `ρ^{q-2}`
  set c₁ : ℝ := A ^ (p - 2) * (2 * Real.pi / (γ + 2))
  have hc₁0 : 0 < c₁ := by positivity
  have hI : ∀ R : ℝ, 1 ≤ R → ENNReal.ofReal (c₁ * R ^ (γ + 2)) ≤
      ∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (massRadius (rpowDensity β) z ^ (p - 2)) :=
    fun R hR ↦ ofReal_le_lintegral_ball_rpow_of_le hμ.massRadius_pos hA he0.le (by linarith)
      (fun z ↦ (hρ z).2) (zero_le_one.trans hR)
  obtain ⟨c₂, hc₂0, hJ⟩ := exists_le_lintegral_ball_rpow_of_le hA he0.le
    (s := q - 2) (by linarith) fun z ↦ (hρ z).1
  -- the two bounds contradict (17) for large discs
  have hδ : 0 < (γ + 2) / p - 2 := by
    rw [sub_pos, lt_div_iff₀ hp]
    have h1 : (γ + 2 - 2 * p) * q = -(q - β * q / 2 + β) * p := by
      rw [hγ, he]
      linear_combination (-β) * hpq.mul_eq_add
    have h2 : 0 < (γ + 2 - 2 * p) * q := by
      rw [h1]
      exact mul_pos (by linarith) hp
    have := pos_of_mul_pos_left h2 hq.le
    linarith
  refine not_eventually_rpow_le (C := B * Real.pi / (c₁ ^ (1 / p) * c₂ ^ (1 / q))) hδ ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hR0 : 0 < R := one_pos.trans_le hR
  have h1 := le_trans (mul_le_mul' (ENNReal.rpow_le_rpow (hI R hR) (one_div_nonneg.2 hp.le))
    (ENNReal.rpow_le_rpow (hJ R hR) (one_div_nonneg.2 hq.le))) (hB 0 R hR0)
  have hV : (B : ℝ≥0∞) * volume (ball (0 : ℂ) R) = ENNReal.ofReal (B * Real.pi * R ^ 2) := by
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow hR0.le, ← NNReal.coe_real_pi,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    ring
  rw [hV, ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos hc₂0,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
    Real.mul_rpow hc₁0.le (by positivity), ← Real.rpow_mul hR0.le, mul_one_div] at h1
  rw [le_div_iff₀ (by positivity), Real.rpow_sub hR0, Real.rpow_two, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  linarith

/-- For every `p ≠ 2`, `1 < p < ∞`, there is a doubling weight for which `ρ^{p-2}` is not an `A_p`
weight. -/
theorem exists_not_isMuckenhoupt {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ ∧
      ¬ IsMuckenhoupt p fun z ↦ massRadius μ z ^ (p - 2) := by
  have key : ∀ p q : ℝ, p.HolderConjugate q → p < 2 → ∃ β : ℝ, 0 < β ∧
      ¬ IsMuckenhoupt p fun z ↦ massRadius (rpowDensity β) z ^ (p - 2) := by
    intro p q hpq hp2
    have hq2 : 2 < q := by nlinarith [hpq.sub_one_mul_conj, hpq.lt, hpq.symm.pos]
    have : 0 < q - 2 := sub_pos.2 hq2
    have hβ : 0 < 2 * q / (q - 2) + 1 := by
      have := hpq.symm.pos
      positivity
    refine ⟨_, hβ, not_isMuckenhoupt_rpow hβ hpq ?_⟩
    have e : q - (2 * q / (q - 2) + 1) * q / 2 + (2 * q / (q - 2) + 1) = -(q - 2) / 2 := by
      field_simp
      ring
    rw [e]
    linarith
  have hpq := Real.HolderConjugate.conjExponent hp
  rcases hp2.lt_or_gt with h2 | h2
  · obtain ⟨β, hβ, hn⟩ := key p _ hpq h2
    exact ⟨_, _, (example_rpow hβ).1, hn⟩
  · have hq2 : p.conjExponent < 2 := by
      nlinarith [hpq.sub_one_mul_conj, hpq.symm.lt]
    obtain ⟨β, hβ, hn⟩ := key _ p hpq.symm hq2
    have hw := (example_rpow hβ).1
    obtain ⟨Cd, hμ⟩ := hw.exists_isDoublingMeasure
    exact ⟨_, _, hw, fun h ↦ hn ((isMuckenhoupt_symm hμ hpq).1 h)⟩

/-- The remark after Lemma 3: for `φ(z) = |z|^β` the exponent of Lemma 3 satisfies `t ≤ β/2`. -/
theorem IsLemma3Exponent.le_half_of_rpow {β t : ℝ} (hβ : 0 < β)
    (ht : IsLemma3Exponent (rpowDensity β) t) : t ≤ β / 2 := by
  obtain ⟨-, ht1, C, hC⟩ := ht
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨hw, A, hA, hρ⟩ := example_rpow hβ
  obtain ⟨Cd, hμ⟩ := hw.exists_isDoublingMeasure
  set e : ℝ := 1 - β / 2 with he
  have : 0 < e := by linarith
  set r₀ : ℝ := massRadius (rpowDensity β) 0 with hr₀
  have hr0 : 0 < r₀ := hμ.massRadius_pos 0
  refine not_eventually_rpow_le (C := A * r₀ * (max C 0 / r₀ ^ (1 - t)))
    (show 0 < t - β / 2 by linarith) ?_
  have hlim : Tendsto (fun y : ℝ ↦ y ^ (β / 2)) atTop atTop := tendsto_rpow_atTop (by positivity)
  -- the point `z = y - 1` and `ζ = 0`
  filter_upwards [hlim.eventually_ge_atTop (2 * A), eventually_ge_atTop (2 : ℝ)] with y h1 h2
  have hy : 0 < y := by linarith
  set z : ℂ := ((y - 1 : ℝ) : ℂ) with hz
  have hnz : ‖z‖ = y - 1 := by rw [hz, Complex.norm_of_nonneg (by linarith)]
  have h1z : 1 + ‖z‖ = y := by
    rw [hnz]
    ring
  have hlo := (hρ z).1
  have hhi := (hρ z).2
  rw [h1z] at hlo hhi
  have hsmall : massRadius (rpowDensity β) z ≤ y - 1 := by
    have h3 : y ^ e * y ^ (β / 2) = y := by
      rw [← Real.rpow_add hy, he, sub_add_cancel, Real.rpow_one]
    have h4 : y ^ e * (2 * A) ≤ y :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq h3
    linarith
  have hmem : (0 : ℂ) ∉ ball z (massRadius (rpowDensity β) z) := by
    rw [mem_ball, dist_zero_left, hnz, not_lt]
    exact hsmall
  have h5 := hC z 0 hmem
  rw [dist_zero_right, hnz, ← hr₀] at h5
  have h6 : A⁻¹ * y ^ e / r₀ ≤ max C 0 * (y ^ (1 - t) / r₀ ^ (1 - t)) := by
    refine (div_le_div_of_nonneg_right hlo hr0.le).trans (h5.trans ?_)
    have hx : 0 ≤ (y - 1) / r₀ := div_nonneg (by linarith) hr0.le
    refine mul_le_mul (le_max_left _ _) ?_ (Real.rpow_nonneg hx _) (le_max_right _ _)
    rw [← Real.div_rpow hy.le hr0.le]
    exact Real.rpow_le_rpow hx (by gcongr; linarith) (by linarith)
  have h7 : y ^ e = y ^ (t - β / 2) * y ^ (1 - t) := by
    rw [← Real.rpow_add hy, he]
    congr 1
    ring
  have h8 : 0 < y ^ (1 - t) := Real.rpow_pos_of_pos hy _
  refine le_of_mul_le_mul_right ?_ h8
  rw [← h7]
  rw [div_le_iff₀ hr0, inv_mul_le_iff₀ hA] at h6
  exact h6.trans_eq (by ring)


end FockTraces
