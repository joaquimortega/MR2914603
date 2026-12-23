/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Lattice
public import MarcoMassanedaOrtega.Fock

/-!
# Functions of `F^p_φ` on a critical lattice (Section 2)

The inequalities (4), (5) and (6), and the decay of `|f| e^{-φ}`.  In terms of
`d_λ = c_λ/g'(λ)`, condition (a) says `(d_λ/ρ(λ))_λ ∈ ℓ^p`.

## Implementation notes

* For the decay of `|f| e^{-φ}`, the local Bessel inequality is used in its one-disc form
  (`MMO.lemma19a`), and the tail of the integral is that of the finite measure
  `|f e^{-φ}|^p dσ`.
* SIMPLIFICATION (not used): the bound `ρ(z) ≤ C |z|^β`, `β < 1`, is not needed there.  That the
  discs `D(z)` leave every compact set follows from the comparability of `ρ(z)` and `ρ(w)`,
  `w ∈ D(z)`, and the boundedness of `ρ` on compact sets.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- Condition (a) in terms of `d_λ = c_λ/g'(λ)`, `1 ≤ p < ∞` (this is how (6) follows from (4)). -/
theorem seqNorm_lt_top_iff {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {p : ℝ} (hp : 1 ≤ p) (c : ℂ → ℂ) :
    seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞ ↔
      ∑' l : zeroSet g, ENNReal.ofReal ((‖c l / deriv g l‖ / massRadius μ l) ^ p) < ∞ := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨C, R, δ, hb⟩ := IsMultiplier.exists_bounds hφ hg
  have hp0 : 0 < p := by linarith
  have hC0 : 0 < C := one_pos.trans_le hb.one_le
  have hcmp : ∀ l : zeroSet g,
      ‖c l‖ * Real.exp (-φ l) ≤ C * (‖c l / deriv g l‖ / massRadius μ l) ∧
        ‖c l / deriv g l‖ / massRadius μ l ≤ C * (‖c l‖ * Real.exp (-φ l)) := by
    intro l
    have hρ := hμ.massRadius_pos (l : ℂ)
    have h1 := hb.le_deriv l l.property
    have h2 := hb.deriv_le l l.property
    have hD : 0 < ‖deriv g l‖ := lt_of_lt_of_le (by positivity) h1
    have e1 : C⁻¹ * Real.exp (φ l) ≤ ‖deriv g l‖ * massRadius μ l := by
      rw [← div_le_iff₀ hρ, mul_div_assoc]; exact h1
    have e2 : ‖deriv g l‖ * massRadius μ l ≤ C * Real.exp (φ l) := by
      rw [← le_div_iff₀ hρ, mul_div_assoc]; exact h2
    have hP : 0 < ‖deriv g l‖ * massRadius μ l := mul_pos hD hρ
    have he := Real.exp_pos (φ l)
    rw [norm_div, div_div, Real.exp_neg, ← div_eq_mul_inv]
    constructor
    · rw [← mul_div_assoc, div_le_div_iff₀ he hP]
      nlinarith [mul_le_mul_of_nonneg_left e2 (norm_nonneg (c l))]
    · rw [← mul_div_assoc, div_le_div_iff₀ hP he]
      have e3 : Real.exp (φ l) ≤ C * (‖deriv g l‖ * massRadius μ l) := by
        rwa [inv_mul_le_iff₀ hC0] at e1
      nlinarith [mul_le_mul_of_nonneg_left e3 (norm_nonneg (c l))]
  have key : ∀ a b : zeroSet g → ℝ, (∀ l, 0 ≤ a l) → (∀ l, 0 ≤ b l) → (∀ l, a l ≤ C * b l) →
      ∑' l, ENNReal.ofReal (b l ^ p) < ∞ → ∑' l, ENNReal.ofReal (a l ^ p) < ∞ := by
    intro a b ha hb' hab h
    have h' := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C ^ p)) h
    rw [← ENNReal.tsum_mul_left] at h'
    refine lt_of_le_of_lt (tsum_le_tsum fun l ↦ ?_) h'
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hC0.le (hb' l)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (ha l) (hab l) hp0.le)
  have hseq : seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞ ↔
      ∑' l : zeroSet g, ENNReal.ofReal ((‖c l‖ * Real.exp (-φ l)) ^ p) < ∞ := by
    have hterm : ∀ l : zeroSet g, ENNReal.ofReal (‖c l‖ * Real.exp (-φ l)) ^ p =
        ENNReal.ofReal ((‖c l‖ * Real.exp (-φ l)) ^ p) := fun l ↦
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le
    simp only [seqNorm, ENNReal.ofReal_ne_top, ↓reduceIte, ENNReal.toReal_ofReal hp0.le, hterm]
    exact ENNReal.rpow_lt_top_iff_of_pos (by positivity)
  have h0 : ∀ l : zeroSet g, 0 ≤ ‖c l / deriv g l‖ / massRadius μ l := fun l ↦
    div_nonneg (norm_nonneg _) (hμ.massRadius_pos _).le
  have h0' : ∀ l : zeroSet g, 0 ≤ ‖c l‖ * Real.exp (-φ l) := fun l ↦ by positivity
  rw [hseq]
  exact ⟨key _ _ h0 h0' fun l ↦ (hcmp l).2, key _ _ h0' h0 fun l ↦ (hcmp l).1⟩


/-- Condition (i) of Theorem 13 in terms of `d_λ = c_λ/g'(λ)`. -/
theorem seqNorm_top_lt_top_iff {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) (c : ℂ → ℂ) :
    seqNorm φ ∞ (zeroSet g) c < ∞ ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ l ∈ zeroSet g, ‖c l / deriv g l‖ ≤ M * massRadius μ l := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨C, R, δ, hb⟩ := IsMultiplier.exists_bounds hφ hg
  have hC0 : 0 < C := one_pos.trans_le hb.one_le
  have hseq : seqNorm φ ∞ (zeroSet g) c < ∞ ↔
      ∃ K : ℝ, 0 ≤ K ∧ ∀ l ∈ zeroSet g, ‖c l‖ * Real.exp (-φ l) ≤ K := by
    simp only [seqNorm, ↓reduceIte]
    constructor
    · intro h
      refine ⟨_, ENNReal.toReal_nonneg, fun l hl ↦ (ENNReal.ofReal_le_iff_le_toReal h.ne).1 ?_⟩
      exact le_iSup₂ (f := fun a (_ : a ∈ zeroSet g) ↦
        ENNReal.ofReal (‖c a‖ * Real.exp (-φ a))) l hl
    · rintro ⟨K, -, h⟩
      exact lt_of_le_of_lt (iSup₂_le fun l hl ↦ ENNReal.ofReal_le_ofReal (h l hl))
        ENNReal.ofReal_lt_top
  have hcmp : ∀ l ∈ zeroSet g,
      ‖c l‖ * Real.exp (-φ l) ≤ C * (‖c l / deriv g l‖ / massRadius μ l) ∧
        ‖c l / deriv g l‖ ≤ C * (‖c l‖ * Real.exp (-φ l)) * massRadius μ l := by
    intro l hl
    have hρ := hμ.massRadius_pos l
    have h1 := hb.le_deriv l hl
    have h2 := hb.deriv_le l hl
    have hD : 0 < ‖deriv g l‖ := lt_of_lt_of_le (by positivity) h1
    have e1 : C⁻¹ * Real.exp (φ l) ≤ ‖deriv g l‖ * massRadius μ l := by
      rw [← div_le_iff₀ hρ, mul_div_assoc]; exact h1
    have e2 : ‖deriv g l‖ * massRadius μ l ≤ C * Real.exp (φ l) := by
      rw [← le_div_iff₀ hρ, mul_div_assoc]; exact h2
    have hP : 0 < ‖deriv g l‖ * massRadius μ l := mul_pos hD hρ
    have he := Real.exp_pos (φ l)
    rw [norm_div, Real.exp_neg, ← div_eq_mul_inv]
    constructor
    · rw [div_div, ← mul_div_assoc, div_le_div_iff₀ he hP]
      nlinarith [mul_le_mul_of_nonneg_left e2 (norm_nonneg (c l))]
    · rw [div_le_iff₀ hD]
      have e3 : Real.exp (φ l) ≤ C * (‖deriv g l‖ * massRadius μ l) := by
        rwa [inv_mul_le_iff₀ hC0] at e1
      have e4 : C * (‖c l‖ / Real.exp (φ l)) * massRadius μ l * ‖deriv g l‖ =
          ‖c l‖ * (C * (‖deriv g l‖ * massRadius μ l)) / Real.exp (φ l) := by ring
      rw [e4, le_div_iff₀ he]
      exact mul_le_mul_of_nonneg_left e3 (norm_nonneg _)
  rw [hseq]
  constructor
  · rintro ⟨K, hK, h⟩
    refine ⟨C * K, by positivity, fun l hl ↦ (hcmp l hl).2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h l hl) hC0.le)
      (hμ.massRadius_pos l).le
  · rintro ⟨M, hM, h⟩
    refine ⟨C * M, by positivity, fun l hl ↦ (hcmp l hl).1.trans ?_⟩
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hμ.massRadius_pos l)).2 (h l hl)) hC0.le


/-- The inequality (4): the restriction to a `ρ`-separated sequence of `f ∈ F^p_φ`, `1 ≤ p ≤ ∞`. -/
theorem seqNorm_lt_top_of_memFock {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) {f : ℂ → ℂ}
    (hf : MemFock φ μ p f) : seqNorm φ p Λ f < ∞ := by
  obtain ⟨B, hB⟩ := bessel_inequality hφ hp hΛ
  exact (hB f hf).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2)


/-- `|f(z)| e^{-φ(z)} → 0` as `|z| → ∞` for `f ∈ F^p_φ`, `1 ≤ p < ∞`. -/
theorem tendsto_norm_mul_exp_cocompact {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ} (hf : MemFock φ μ (ENNReal.ofReal p) f) :
    Tendsto (fun z ↦ ‖f z‖ * Real.exp (-φ z)) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨Cd', hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨C₀, -, h19⟩ := lemma19a Cd 1 one_pos
  obtain ⟨A, -, hcomp⟩ := exists_massRadius_comparable hμ 1
  obtain ⟨t, ht⟩ := exists_isLemma3Exponent Cd'
  have ht' : IsLemma3Exponent μ t := ht μ hμ
  obtain ⟨A', -, h3⟩ := IsLemma3Exponent.exists_massRadius_le hμ ht' one_pos
  have hp0 : 0 < p := by linarith
  set P : ℝ≥0∞ := ENNReal.ofReal p with hP
  have hP1 : 1 ≤ P := by rw [hP, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hP0 : P ≠ 0 := (lt_of_lt_of_le one_pos hP1).ne'
  have hPt : P ≠ ∞ := ENNReal.ofReal_ne_top
  have hPr : P.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  set F : ℂ → ℂ := fun z ↦ f z * (Real.exp (-φ z) : ℂ)
  have hFc : Continuous F := hf.1.continuous.mul
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφc.neg))
  set ν := (sigmaMeasure μ).withDensity fun w ↦ ‖F w‖ₑ ^ p with hν
  have hfin : ν univ ≠ ∞ := by
    have h := hf.2
    rw [fockNorm_of_ne_top hPt, eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 hPt
      hFc.aestronglyMeasurable, hPr] at h
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ((ENNReal.rpow_lt_top_iff_of_pos (by positivity)).1 h).ne
  have htail : Tendsto (fun n : ℕ ↦ ν {w | (n : ℝ) ≤ ‖w‖}) atTop (𝓝 0) := by
    have hInter : ⋂ n : ℕ, {w : ℂ | (n : ℝ) ≤ ‖w‖} = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt ‖w‖
      exact not_le.2 hn (mem_iInter.1 hw n)
    have := tendsto_measure_iInter_atTop (μ := ν) (s := fun n : ℕ ↦ {w : ℂ | (n : ℝ) ≤ ‖w‖})
      (fun n ↦ (isClosed_le continuous_const continuous_norm).measurableSet.nullMeasurableSet)
      (fun m n hmn w (hw : (n : ℝ) ≤ ‖w‖) ↦
        show (m : ℝ) ≤ ‖w‖ from (Nat.cast_le.2 hmn).trans hw)
      ⟨0, ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))⟩
    rwa [hInter, measure_empty] at this
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal C₀ * ν {w | (n : ℝ) ≤ ‖w‖} ^ (1 / p))
      atTop (𝓝 0) := by
    have h1 := (ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0 |>.comp htail
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at h1
    have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C₀) h1
      (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at h2
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
  -- `ρ(z) ≤ |z|/2` for `|z|` large, since `ρ(z) ≤ C |z|^{1-t}`
  set B : ℝ := A' * massRadius μ 0 ^ t with hB
  have hsmall : ∀ᶠ r : ℝ in atTop, B * r ^ (1 - t) ≤ r / 2 := by
    filter_upwards [(tendsto_rpow_atTop ht'.1).eventually_ge_atTop (2 * B), eventually_gt_atTop 0]
      with r hr hr0
    have e : r ^ t * r ^ (1 - t) = r := by
      rw [← Real.rpow_add hr0, add_sub_cancel, Real.rpow_one]
    have := mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hr0.le (1 - t))
    rw [e] at this
    linarith
  have hnorm := tendsto_norm_cocompact_atTop (E := ℂ)
  filter_upwards [hnorm.eventually_gt_atTop (2 * (n : ℝ)),
    hnorm.eventually_gt_atTop (A * massRadius μ 0), hnorm.eventually hsmall] with z hz hz0 hzs
  have hρz : massRadius μ z ≤ ‖z‖ / 2 := by
    rcases le_or_gt (massRadius μ z) (dist z 0) with h | h
    · have h' := h3 z 0 (by rwa [one_mul])
      rw [dist_zero_right, ← mul_assoc, ← hB] at h'
      exact h'.trans hzs
    · have h' := (hcomp z 0 (by rw [one_mul]; exact h.le)).2
      rw [dist_zero_right] at h
      linarith
  have hsub : rhoBall μ z 1 ⊆ {w | (n : ℝ) ≤ ‖w‖} := by
    intro w hw
    rw [rhoBall, one_mul, mem_ball'] at hw
    have h : ‖z‖ ≤ ‖w‖ + dist z w := by
      rw [dist_eq_norm]; exact norm_le_norm_add_norm_sub' z w
    change (n : ℝ) ≤ ‖w‖
    linarith
  have h := h19 φ μ hφ hd P hP1 f z hf.1.differentiableOn
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 hPt hFc.aestronglyMeasurable, hPr] at h
  have h' : ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) < ENNReal.ofReal ε := by
    refine lt_of_le_of_lt (h.trans ?_) hn
    gcongr
    rw [hν, withDensity_apply _ (isClosed_le continuous_const continuous_norm).measurableSet]
    exact lintegral_mono_set hsub
  rw [ENNReal.ofReal_lt_ofReal_iff hε] at h'
  rwa [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)]


/-- `F^p_φ ⊆ F^∞_φ`. -/
theorem memFock_top_of_memFock {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℂ → ℂ} (hf : MemFock φ μ p f) : MemFock φ μ ∞ f := by
  exact MemFock.of_le hφ hp le_top hf


/-- `|f(z)/g(z)| ≤ |f(z)| e^{-φ(z)} / k` if `k e^{φ(z)} ≤ |g(z)|`. -/
private theorem norm_div_le_of_le {φ : ℂ → ℝ} {f g : ℂ → ℂ} {k : ℝ} (hk : 0 < k) {z : ℂ}
    (hz : k * Real.exp (φ z) ≤ ‖g z‖) : ‖f z / g z‖ ≤ k⁻¹ * (‖f z‖ * Real.exp (-φ z)) := by
  rw [norm_div]
  refine (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hz).trans_eq ?_
  rw [Real.exp_neg]
  field_simp

/-- (5) on a `ρ`-separated sequence on which `|g| ≳ e^φ`. -/
private theorem tsum_quotient_lt_top_of_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} {S : Set ℂ} (hS : IsRhoSeparated μ S) {k : ℝ} (hk : 0 < k)
    (hSk : ∀ z ∈ S, k * Real.exp (φ z) ≤ ‖g z‖) {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : MemFock φ μ (ENNReal.ofReal p) f) :
    ∑' z : S, ENNReal.ofReal (‖f z / g z‖ ^ p) < ∞ := by
  have hp0 : 0 < p := by linarith
  have hP1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have h := seqNorm_lt_top_of_memFock hφ hP1 hS hf
  simp only [seqNorm, ENNReal.ofReal_ne_top, ↓reduceIte, ENNReal.toReal_ofReal hp0.le] at h
  rw [ENNReal.rpow_lt_top_iff_of_pos (by positivity)] at h
  have h' := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := k⁻¹ ^ p)) h
  rw [← ENNReal.tsum_mul_left] at h'
  refine lt_of_le_of_lt (tsum_le_tsum fun z : S ↦ ?_) h'
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← ENNReal.ofReal_mul (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (norm_nonneg _) (norm_div_le_of_le hk (hSk z z.property)) hp0.le)

/-- The estimate (5): `∑ |f(z_n)/g(z_n)|^p < ∞` for `f ∈ F^p_φ`, `1 ≤ p < ∞`, and a `ρ`-separated
sequence `(z_n)` with `d_φ(z_n, Λ) ≥ c > 0`. -/
theorem tsum_quotient_lt_top {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {S : Set ℂ} (hS : IsRhoSeparated μ S) {c : ℝ}
    (hc : 0 < c) (hSc : ∀ z ∈ S, c ≤ phiInfDist μ z (zeroSet g)) {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : MemFock φ μ (ENNReal.ofReal p) f) :
    ∑' z : S, ENNReal.ofReal (‖f z / g z‖ ^ p) < ∞ := by
  obtain ⟨C, hC, hgr⟩ := hg.growth
  refine tsum_quotient_lt_top_of_le hφ hS (k := C⁻¹ * c) (by positivity) (fun z hz ↦ ?_) hp hf
  refine le_trans ?_ (hgr z).1
  rw [mul_assoc, mul_comm c]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hSc z hz) (Real.exp_pos _).le) (inv_nonneg.2 hC.le)


/-- The estimate (5) for points `z_λ` with `|z_λ - λ| = δ ρ(λ)`, `δ` small, `1 ≤ p < ∞`, and the
corresponding bound for `p = ∞`. -/
theorem exists_tsum_quotient_lt_top {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) :
    ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₂ → ∀ Z : ℂ → ℂ,
      (∀ b ∈ zeroSet g, dist (Z b) b = δ * massRadius μ b) →
      (∀ b ∈ zeroSet g, Z b ∉ zeroSet g ∧
        ∀ l ∈ zeroSet g, l ≠ b → dist l b ≤ 2 * dist (Z b) l) ∧
      (∀ p : ℝ, 1 ≤ p → ∀ f, MemFock φ μ (ENNReal.ofReal p) f →
        ∑' b : zeroSet g, ENNReal.ofReal (‖f (Z b) / g (Z b)‖ ^ p) < ∞) ∧
      ∀ f, MemFock φ μ ∞ f → ∃ M : ℝ, ∀ b ∈ zeroSet g, ‖f (Z b) / g (Z b)‖ ≤ M := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨C, R, δ₀, hb⟩ := IsMultiplier.exists_bounds hφ hg
  obtain ⟨A, hA, hcomp⟩ := exists_massRadius_comparable hμ 1
  have hC0 : 0 < C := one_pos.trans_le hb.one_le
  have hA0 : 0 < A := one_pos.trans_le hA
  have hδ₀ := hb.δ_pos
  have hδ₁ := hb.δ_le
  refine ⟨δ₀ / 4, by positivity, fun δ hδ hδ₂ Z hZ ↦ ?_⟩
  have hρ := hμ.massRadius_pos
  have hsep : ∀ b ∈ zeroSet g, ∀ l ∈ zeroSet g, l ≠ b → δ₀ * massRadius μ b ≤ dist l b :=
    fun b hbz l hl hne ↦ (mul_le_mul_of_nonneg_left (le_max_right _ _) hδ₀.le).trans
      (hb.separated l hl b hbz hne)
  have hfar : ∀ b ∈ zeroSet g, ∀ l ∈ zeroSet g, l ≠ b → δ * massRadius μ b < dist (Z b) l := by
    intro b hbz l hl hne
    have h1 := hsep b hbz l hl hne
    have h2 := dist_triangle_left l b (Z b)
    rw [hZ b hbz] at h2
    nlinarith [hρ b, mul_le_mul_of_nonneg_right hδ₂ (hρ b).le]
  have hρZ : ∀ b ∈ zeroSet g, massRadius μ (Z b) ≤ A * massRadius μ b := by
    intro b hbz
    refine (hcomp b (Z b) ?_).1
    rw [dist_comm, hZ b hbz]
    exact mul_le_mul_of_nonneg_right (by linarith) (hρ b).le
  have hlow : ∀ b ∈ zeroSet g, C⁻¹ * (δ / A) * Real.exp (φ (Z b)) ≤ ‖g (Z b)‖ := by
    intro b hbz
    refine le_trans ?_ (hb.le_norm (Z b))
    have hinf : δ * massRadius μ b ≤ infDist (Z b) (zeroSet g) := by
      refine (le_infDist ⟨b, hbz⟩).2 fun l hl ↦ ?_
      by_cases h : l = b
      · rw [h, hZ b hbz]
      · exact (hfar b hbz l hl h).le
    have h : δ / A ≤ infDist (Z b) (zeroSet g) / massRadius μ (Z b) := by
      rw [div_le_div_iff₀ hA0 (hρ _)]
      calc δ * massRadius μ (Z b) ≤ δ * (A * massRadius μ b) :=
            mul_le_mul_of_nonneg_left (hρZ b hbz) hδ.le
        _ = δ * massRadius μ b * A := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hinf hA0.le
    rw [mul_assoc, mul_comm (δ / A)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
      (inv_nonneg.2 hC0.le)
  have hk : 0 < C⁻¹ * (δ / A) := by positivity
  have hZsep : ∀ a ∈ zeroSet g, ∀ b ∈ zeroSet g, a ≠ b →
      δ₀ / 2 * max (massRadius μ a) (massRadius μ b) ≤ dist (Z a) (Z b) := by
    intro a ha b hbz hne
    have h1 := hb.separated a ha b hbz hne
    have h2 := dist_triangle4 a (Z a) (Z b) b
    rw [dist_comm a (Z a), hZ a ha, hZ b hbz] at h2
    have h3 : δ * massRadius μ a ≤ δ₀ / 4 * max (massRadius μ a) (massRadius μ b) :=
      mul_le_mul hδ₂ (le_max_left _ _) (hρ a).le (by positivity)
    have h4 : δ * massRadius μ b ≤ δ₀ / 4 * max (massRadius μ a) (massRadius μ b) :=
      mul_le_mul hδ₂ (le_max_right _ _) (hρ b).le (by positivity)
    linarith
  have hZpos : ∀ a ∈ zeroSet g, ∀ b ∈ zeroSet g, a ≠ b → 0 < dist (Z a) (Z b) :=
    fun a ha b hbz hne ↦ lt_of_lt_of_le
      (mul_pos (by positivity) (lt_of_lt_of_le (hρ a) (le_max_left _ _))) (hZsep a ha b hbz hne)
  have hinj : InjOn Z (zeroSet g) := by
    intro a ha b hbz h
    by_contra hne
    have := hZpos a ha b hbz hne
    rw [h, dist_self] at this
    exact lt_irrefl _ this
  have hS : IsRhoSeparated μ (Z '' zeroSet g) := by
    refine ⟨δ₀ / (2 * A), by positivity, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hbz, rfl⟩ hne
    have hab : a ≠ b := fun h ↦ hne (by rw [h])
    refine le_trans ?_ (hZsep a ha b hbz hab)
    have h : max (massRadius μ (Z a)) (massRadius μ (Z b)) ≤
        A * max (massRadius μ a) (massRadius μ b) :=
      max_le ((hρZ a ha).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hA0.le))
        ((hρZ b hbz).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hA0.le))
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    field_simp
  refine ⟨fun b hbz ↦ ⟨?_, fun l hl hne ↦ ?_⟩, fun p hp f hf ↦ ?_, fun f hf ↦ ?_⟩
  · intro hz
    by_cases h : Z b = b
    · have := hZ b hbz
      rw [h, dist_self] at this
      exact (mul_pos hδ (hρ b)).ne this
    · have := hfar b hbz (Z b) hz h
      rw [dist_self] at this
      exact absurd this (not_lt.2 (mul_pos hδ (hρ b)).le)
  · have h1 := hsep b hbz l hl hne
    have h2 := dist_triangle_left l b (Z b)
    rw [hZ b hbz] at h2
    nlinarith [hρ b, mul_le_mul_of_nonneg_right hδ₂ (hρ b).le]
  · have h := tsum_quotient_lt_top_of_le hφ (g := g) hS hk
      (by rintro _ ⟨b, hbz, rfl⟩; exact hlow b hbz) hp hf
    rwa [← (Equiv.Set.imageOfInjOn Z (zeroSet g) hinj).tsum_eq] at h
  · have h2 := hf.2
    rw [fockNorm_top] at h2
    refine ⟨(C⁻¹ * (δ / A))⁻¹ * (⨆ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))).toReal,
      fun b hbz ↦ (norm_div_le_of_le hk (hlow b hbz)).trans
        (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hk.le))⟩
    exact (ENNReal.ofReal_le_iff_le_toReal h2.ne).1
      (le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) (Z b))

end FockTraces
