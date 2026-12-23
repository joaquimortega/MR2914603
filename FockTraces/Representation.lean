/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Representation.PrincipalValue
public import FockTraces.Representation.Series

/-!
# Representation formulas (Section 4)

Lemma 14 and the remarks after it.  As in the paper, `f/g` is compared with the series
`G(z) = d_a/(z - a) + ∑_{λ ≠ a} d_λ (z - a)^n / ((λ - a)^n (z - λ))`: the difference `h` is a
polynomial of degree `< n`, and its coefficients are principal values.

The calculus of principal values is in `FockTraces.Representation.PrincipalValue`, and the series
`G`, the entire function `h`, its growth and its coefficients in
`FockTraces.Representation.Series`.

## Implementation notes

* NOTEBOOK: in Lemma 14(i) the number `w₀` is `f'(0)/g'(0) - f(0) g''(0)/(2 g'(0)²)`; the paper
  has `g''(0)/(2 g'(0))` as the second term.
* `g G` is written as `d_a g(z)/(z - a) + (z - a)^m ∑ d_λ (λ - a)^{-m} g(z)/(z - λ)`, a series of
  entire functions, so that `G` itself is never differentiated.
* The bound `h = o(|z|^m)` off the discs comes from dominated convergence in
  `∑ d_λ (λ - a)^{-m} / (z - λ)` rather than from splitting the sum at `|λ| = R`.
* The lower bound `ρ(λ) ≳ |λ - a|^{-η}`, used for `∑ |λ - a|^{-m} < ∞`, is taken from Lemma 3.
* SIMPLIFICATION: in Remarks 1 and 2 the formulas are applied to `f` and to `f'` separately, so
  that neither `f - f' ∈ F^p_φ` nor a continuity argument on `Λ` is needed.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

variable {φ : ℂ → ℝ} {μ : Measure ℂ} {g f : ℂ → ℂ}

/-- The zeros of a multiplier are simple. -/
private theorem deriv_ne_zero_of_mem (hφ : IsDoublingWeight φ μ) (hg : IsMultiplier φ μ g) :
    ∀ l ∈ zeroSet g, deriv g l ≠ 0 := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨C, R, δ, hb⟩ := hg.exists_bounds hφ
  intro l hl
  have hC : 0 < C := one_pos.trans_le hb.one_le
  have hρ := hμ.massRadius_pos l
  exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hb.le_deriv l hl))

/-- A multiplier has finitely many zeros in every disc. -/
private theorem finite_zeros (hφ : IsDoublingWeight φ μ) (hg : IsMultiplier φ μ g)
    {Λ : Set ℂ} (hΛ : Λ ⊆ zeroSet g) (R : ℝ) : (Λ ∩ ball 0 R).Finite := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  exact (finite_inter_closedBall hμ hg.separated 0 R).subset
    (inter_subset_inter hΛ ball_subset_closedBall)

private theorem zeros_nonempty (hg : IsMultiplier φ μ g) : (zeroSet g).Nonempty := by
  obtain ⟨R, hR⟩ := hg.dense
  obtain ⟨l, hl, -⟩ := hR 0
  exact ⟨l, hl⟩

private theorem infDist_zeros_pos (hg : IsMultiplier φ μ g) {z : ℂ} (hz : g z ≠ 0) :
    0 < infDist z (zeroSet g) :=
  ((isClosed_eq hg.differentiable.continuous continuous_const).notMem_iff_infDist_pos
    (zeros_nonempty hg)).1 hz

/-- `|d_λ| ≲ ρ(λ)` for `f ∈ F^∞_φ`. -/
private theorem exists_norm_div_deriv_le (hφ : IsDoublingWeight φ μ) (hg : IsMultiplier φ μ g)
    (hf : MemFock φ μ ∞ f) : ∃ M : ℝ, ∀ l ∈ zeroSet g, ‖f l / deriv g l‖ ≤ M * massRadius μ l := by
  obtain ⟨M, -, hM⟩ := (seqNorm_top_lt_top_iff hφ hg f).1
    (seqNorm_lt_top_of_memFock hφ le_top hg.separated hf)
  exact ⟨M, hM⟩

/-- The growth of a function of `F^∞_φ`. -/
private theorem exists_norm_le_of_memFock_top (hf : MemFock φ μ ∞ f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖f z‖ ≤ M * Real.exp (φ z) := by
  have h := hf.2
  simp only [fockNorm, ↓reduceIte] at h
  refine ⟨_, ENNReal.toReal_nonneg (a := ⨆ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))),
    fun z ↦ ?_⟩
  have hz := ENNReal.toReal_mono h.ne
    (le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) z)
  rw [ENNReal.toReal_ofReal (by positivity), Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)] at hz
  exact hz

/-- `∑_{λ ≠ a} |d_λ| |λ - a|^{-m}` and `∑_{λ ≠ a} |λ - a|^{-m}` converge for some `m`. -/
private theorem exists_summable_pow (hφ : IsDoublingWeight φ μ) (hg : IsMultiplier φ μ g)
    (hf : MemFock φ μ ∞ f) {a : ℂ} (ha : a ∈ zeroSet g) :
    ∃ m : ℕ, m ≠ 0 ∧ (Summable fun l : ↥(zeroSet g \ {a}) ↦ ‖pvCoeff f g a m l‖) ∧
      Summable fun l : ↥(zeroSet g \ {a}) ↦ (‖(l : ℂ) - a‖ ^ m)⁻¹ := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨C, R, δ, hb⟩ := hg.exists_bounds hφ
  obtain ⟨M, hM⟩ := exists_norm_div_deriv_le hφ hg hf
  obtain ⟨n₀, hn₀⟩ := exists_summable_massRadius_div_pow hμ hg.separated a
  obtain ⟨t, ht⟩ := exists_isLemma3Exponent Cd
  have ht' := ht μ hμ
  obtain ⟨A, hA, hρA⟩ := ht'.exists_massRadius_le hμ hb.δ_pos
  have ht0 : 0 < t := ht'.1
  set s : ℝ := (1 - t) / t with hs
  obtain ⟨k, hk⟩ := exists_nat_ge s
  set d₀ : ℝ := δ * massRadius μ a
  have hρa := hμ.massRadius_pos a
  have hd₀0 : 0 < d₀ := mul_pos hb.δ_pos hρa
  set c : ℝ := (massRadius μ a / A) ^ (1 / t) * d₀ ^ ((k : ℝ) - s) with hc
  -- the lower bound of `ρ` on `Λ`, by Lemma 3
  have hlow : ∀ l : ↥(zeroSet g \ {a}), c ≤ massRadius μ l * dist (l : ℂ) a ^ k := by
    intro l
    have hρl := hμ.massRadius_pos l
    have hne : a ≠ (l : ℂ) := fun h ↦ l.property.2 h.symm
    have hsep := hb.separated a ha l l.property.1 hne
    have hd : d₀ ≤ dist a l :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb.δ_pos.le).trans hsep
    have hd0 : 0 < dist a (l : ℂ) := hd₀0.trans_le hd
    have h1 : massRadius μ a / A ≤ massRadius μ l ^ t * dist a (l : ℂ) ^ (1 - t) := by
      rw [div_le_iff₀ hA, mul_comm (_ * _)]
      exact hρA a l hd
    have h2 := Real.rpow_le_rpow (by positivity) h1 (one_div_nonneg.2 ht0.le)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hρl.le,
      ← Real.rpow_mul hd0.le, mul_one_div_cancel ht0.ne', Real.rpow_one, mul_one_div, ← hs] at h2
    have h3 : d₀ ^ ((k : ℝ) - s) ≤ dist a (l : ℂ) ^ ((k : ℝ) - s) :=
      Real.rpow_le_rpow hd₀0.le hd (by linarith)
    calc c ≤ massRadius μ l * dist a (l : ℂ) ^ s * dist a (l : ℂ) ^ ((k : ℝ) - s) := by
          rw [hc]
          gcongr
      _ = massRadius μ l * dist (l : ℂ) a ^ k := by
          rw [mul_assoc, ← Real.rpow_add hd0, add_sub_cancel, Real.rpow_natCast, dist_comm]
  have hdist : ∀ l : ↥(zeroSet g \ {a}), 0 < dist (l : ℂ) a := fun l ↦ dist_pos.2 l.property.2
  have : 0 < c := by positivity
  refine ⟨n₀ + k + 1, Nat.succ_ne_zero _, ?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
      ((hn₀ (n₀ + k + 1) (by lia)).mul_left M)
    rw [pvCoeff, norm_div, norm_pow, ← dist_eq_norm, ← mul_div_assoc]
    gcongr
    exact hM l l.property.1
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_)
      ((hn₀ (n₀ + 1) (by lia)).mul_left c⁻¹)
    have hd := hdist l
    rw [← dist_eq_norm, show n₀ + k + 1 = n₀ + 1 + k by lia, pow_add, inv_mul_eq_div,
      div_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc dist (l : ℂ) a ^ (n₀ + 1) * c
        ≤ dist (l : ℂ) a ^ (n₀ + 1) * (massRadius μ l * dist (l : ℂ) a ^ k) := by
          gcongr
          exact hlow l
      _ = massRadius μ l * (dist (l : ℂ) a ^ (n₀ + 1) * dist (l : ℂ) a ^ k) := by ring

/-- `div_eq_series_add_sum` for a multiplier and `f ∈ F^∞_φ`. -/
private theorem exists_div_eq_series (hφ : IsDoublingWeight φ μ) (hg : IsMultiplier φ μ g)
    (hf : MemFock φ μ ∞ f) {a : ℂ} (ha : a ∈ zeroSet g) :
    ∃ m : ℕ, m ≠ 0 ∧ (Summable fun l : ↥(zeroSet g \ {a}) ↦ ‖pvCoeff f g a m l‖) ∧
      ∀ z, g z ≠ 0 → f z / g z = f a / deriv g a / (z - a) +
        (z - a) ^ m * (∑' l : ↥(zeroSet g \ {a}), pvCoeff f g a m l / (z - l)) +
          ∑ j ∈ Finset.range m, laurentCoeff f g a (j + 1) * (z - a) ^ j := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨C, R, δ, hb⟩ := hg.exists_bounds hφ
  obtain ⟨M, hM⟩ := exists_norm_div_deriv_le hφ hg hf
  obtain ⟨Mf, hMf0, hMf⟩ := exists_norm_le_of_memFock_top hf
  obtain ⟨m, hm, hsum, hsum'⟩ := exists_summable_pow hφ hg hf ha
  refine ⟨m, hm, hsum, fun z hz ↦ ?_⟩
  set ε : ℝ := min (δ / 2) (1 / 12)
  have hε0 : 0 < ε := lt_min (half_pos hb.δ_pos) (by norm_num)
  have hC : 0 < C := one_pos.trans_le hb.one_le
  refine div_eq_series_add_sum hg.differentiable hf.1 hsum (deriv_ne_zero_of_mem hφ hg) ha hm hsum'
    (fun w ↦ hμ.massRadius_pos w) (massRadius_le_add_dist μ) hb.separated hM hε0
    (min_le_left _ _) (min_le_right _ _) (Cq := Mf * C * (1 + 1 / ε)) (fun w hw ↦ ?_) hz
  have hρ := hμ.massRadius_pos w
  have hinf : massRadius μ w / (1 + 1 / ε) ≤ infDist w (zeroSet g) := by
    refine (le_infDist (zeros_nonempty hg)).2 fun l hl ↦ ?_
    rw [div_le_iff₀ (by positivity), mul_add, mul_one, mul_one_div, add_comm]
    refine (massRadius_le_add_dist μ w l).trans (add_le_add ?_ le_rfl)
    rw [le_div_iff₀ hε0, mul_comm]
    exact hw l hl
  have hlow : C⁻¹ * (Real.exp (φ w) * (1 + 1 / ε)⁻¹) ≤ ‖g w‖ := by
    refine le_trans ?_ (hb.le_norm w)
    gcongr
    rw [le_div_iff₀ hρ, inv_mul_eq_div]
    exact hinf
  have hg0 : 0 < ‖g w‖ := lt_of_lt_of_le (by positivity) hlow
  rw [norm_div, div_le_iff₀ hg0]
  refine (hMf w).trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hlow (by positivity)))
  field_simp

/-- The identity (13) of the paper. -/
private theorem one_div_sub_add_sum {w u : ℂ} (hu : u ≠ 0) (hwu : w - u ≠ 0) (m : ℕ) :
    1 / (w - u) + ∑ j ∈ Finset.range m, w ^ j / u ^ (j + 1) = w ^ m / (u ^ m * (w - u)) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    field_simp
    ring

/-- Formula (10) with an arbitrary point `a ∈ Λ` in place of `0`: for `f ∈ F^∞_φ` and `z ∉ Λ`,
`f(z)/g(z) = c + d_a/(z - a) + p.v. ∑_{λ ≠ a} d_λ (1/(z - λ) + 1/(λ - a))`,
`c = laurentCoeff f g a 1`. -/
theorem hasPVSum_of_memFock_top {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {f : ℂ → ℂ} (hf : MemFock φ μ ∞ f) {a : ℂ} (ha : a ∈ zeroSet g)
    {z : ℂ} (hz : g z ≠ 0) :
    HasPVSum (zeroSet g \ {a}) (fun l ↦ f l / deriv g l * (1 / (z - l) + 1 / (l - a)))
      (f z / g z - laurentCoeff f g a 1 - f a / (deriv g a * (z - a))) := by
  obtain ⟨m, hm, hsum, hrep⟩ := exists_div_eq_series hφ hg hf ha
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_succ_of_ne_zero hm
  have hfin : ∀ R : ℝ, ((zeroSet g \ {a}) ∩ ball 0 R).Finite :=
    finite_zeros hφ hg sdiff_subset
  have hsumz : Summable fun l : ↥(zeroSet g \ {a}) ↦ pvCoeff f g a (n + 1) l / (z - l) := by
    have hr := infDist_zeros_pos hg hz
    refine Summable.of_norm_bounded (hsum.div_const (infDist z (zeroSet g))) fun l ↦ ?_
    rw [norm_div, ← dist_eq_norm z]
    gcongr
    exact infDist_le_dist_of_mem l.property.1
  have h1 := (hasPVSum_of_summable (a := fun l ↦ pvCoeff f g a (n + 1) l / (z - l)) hfin
    hsumz).const_mul hfin ((z - a) ^ (n + 1))
  have h2 := HasPVSum.finsetSum hfin (Finset.range n) fun j _ ↦
    (hasPVSum_div_pow hφ hg hf ha (n := j + 2) (by lia)).const_mul hfin ((z - a) ^ (j + 1))
  have hval : f z / g z - laurentCoeff f g a 1 - f a / (deriv g a * (z - a)) =
      (z - a) ^ (n + 1) * (∑' l : ↥(zeroSet g \ {a}), pvCoeff f g a (n + 1) l / (z - l)) -
        ∑ j ∈ Finset.range n, (z - a) ^ (j + 1) * -laurentCoeff f g a (j + 2) := by
    rw [hrep z hz, Finset.sum_range_succ', pow_zero, mul_one, ← div_div]
    simp only [mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
    rw [Finset.sum_congr rfl fun j _ ↦
      mul_comm (laurentCoeff f g a (j + 1 + 1)) ((z - a) ^ (j + 1))]
    ring
  rw [hval]
  refine (h1.sub hfin h2).congr fun l hl ↦ ?_
  have hla : (l : ℂ) - a ≠ 0 := sub_ne_zero.2 hl.2
  have hzl : z - l ≠ 0 := sub_ne_zero.2 fun h ↦ hz (h ▸ hl.1)
  have hid := one_div_sub_add_sum (w := z - a) (u := l - a) hla (by simpa using hzl) (n + 1)
  rw [sub_sub_sub_cancel_right, Finset.sum_range_succ', pow_zero, zero_add, pow_one] at hid
  have hsum2 : ∑ j ∈ Finset.range n, (z - a) ^ (j + 1) * (f l / (deriv g l * (l - a) ^ (j + 2))) =
      f l / deriv g l * ∑ j ∈ Finset.range n, (z - a) ^ (j + 1) / (l - a) ^ (j + 1 + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_mul_div_comm, mul_div_assoc', mul_comm (f l)]
  have hmain : (z - a) ^ (n + 1) * (pvCoeff f g a (n + 1) l / (z - l)) =
      f l / deriv g l * ((z - a) ^ (n + 1) / ((l - a) ^ (n + 1) * (z - l))) := by
    rw [pvCoeff]
    generalize (l : ℂ) - a = u
    generalize z - (l : ℂ) = v
    ring
  rw [hsum2, hmain, ← hid]
  generalize ∑ j ∈ Finset.range n, (z - a) ^ (j + 1) / (l - a) ^ (j + 1 + 1) = S
  ring

/-- The number `w₀` of Lemma 14(i): `w₀ = f'(0)/g'(0) - f(0) g''(0)/(2 g'(0)²)`.  The factor `f(0)`
and the square are missing in the paper. -/
def lemma14Const (f g : ℂ → ℂ) : ℂ :=
  deriv f 0 / deriv g 0 - f 0 * iteratedDeriv 2 g 0 / (2 * deriv g 0 ^ 2)

/-- `w₀` is the derivative at `0` of `z f(z)/g(z)`, extended by continuity. -/
private theorem deriv_div_dslope_zero {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h0 : g 0 = 0) (h1 : deriv g 0 ≠ 0) :
    deriv (fun w ↦ f w / dslope g 0 w) 0 = lemma14Const f g := by
  set D := dslope g 0
  have hDd : Differentiable ℂ D := differentiable_dslope hg 0
  have hD' : Differentiable ℂ (deriv D) := fun w ↦ (hDd.analyticAt w).deriv.differentiableAt
  have hD0 : D 0 = deriv g 0 := dslope_same g 0
  have hgD : g = fun w ↦ w * D w := by
    funext w
    have := sub_smul_dslope g 0 w
    rw [h0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hg' : deriv g = fun w ↦ D w + w * deriv D w := by
    funext w
    conv_lhs => rw [hgD]
    exact (((hasDerivAt_id w).mul (hDd w).hasDerivAt).congr_deriv (by simp)).deriv
  have h2 : iteratedDeriv 2 g 0 = 2 * deriv D 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hg']
    refine (((hDd 0).hasDerivAt.add ((hasDerivAt_id (0 : ℂ)).mul (hD' 0).hasDerivAt)).congr_deriv
      ?_).deriv
    simp [two_mul]
  refine ((hf 0).hasDerivAt.div (hDd 0).hasDerivAt (hD0 ▸ h1)).deriv.trans ?_
  rw [hD0, lemma14Const, h2]
  field_simp

/-- `w₀ = lim_{z → 0} (d/dz)(z f(z)/g(z))`. -/
theorem tendsto_deriv_lemma14Const {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) (h0 : g 0 = 0) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Tendsto (deriv fun z ↦ z * f z / g z) (𝓝[≠] 0) (𝓝 (lemma14Const f g)) := by
  have h1 := deriv_ne_zero_of_mem hφ hg 0 h0
  set F : ℂ → ℂ := fun w ↦ f w / dslope g 0 w with hF
  have hFan : AnalyticAt ℂ F 0 :=
    (hf.analyticAt 0).div ((hg.differentiable.analyticAt 0).dslope 0) (by simpa using h1)
  have hlim := hFan.deriv.continuousAt.tendsto
  rw [deriv_div_dslope_zero hf hg.differentiable h0 h1] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  simp only [hF]
  rw [dslope_of_zero h0 hw, sub_zero, div_div_eq_mul_div, mul_comm]

/-- **Lemma 14(i)**, formula (10).  Let `0 ∈ Λ`.  If `f ∈ F^∞_φ` then, for `z ∉ Λ`,
`f(z) = g(z) [w₀ + f(0)/(g'(0) z) + p.v. ∑_{λ ≠ 0} (f(λ)/g'(λ)) (1/(z - λ) + 1/λ)]`. -/
theorem lemma14_i {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) (h0 : g 0 = 0) {f : ℂ → ℂ} (hf : MemFock φ μ ∞ f) {z : ℂ}
    (hz : g z ≠ 0) :
    ∃ s : ℂ, HasPVSum (zeroSet g \ {0}) (fun l ↦ f l / deriv g l * (1 / (z - l) + 1 / l)) s ∧
      f z = g z * (lemma14Const f g + f 0 / (deriv g 0 * z) + s) := by
  have h := hasPVSum_of_memFock_top hφ hg hf h0 hz
  simp only [sub_zero, laurentCoeff, Nat.factorial_one, Nat.cast_one, div_one,
    iteratedDeriv_one] at h
  rw [deriv_div_dslope_zero hf.1 hg.differentiable h0 (deriv_ne_zero_of_mem hφ hg 0 h0)] at h
  refine ⟨_, h, ?_⟩
  field_simp
  ring

/-- **Lemma 14(ii)**, formula (11).  If `f ∈ F^p_φ`, `1 ≤ p < ∞`, then, for `z ∉ Λ`,
`f(z) = g(z) p.v. ∑_λ f(λ)/(g'(λ)(z - λ))`. -/
theorem lemma14_ii {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : MemFock φ μ (ENNReal.ofReal p) f) {z : ℂ} (hz : g z ≠ 0) :
    ∃ s : ℂ, HasPVSum (zeroSet g) (fun l ↦ f l / (deriv g l * (z - l))) s ∧ f z = g z * s := by
  obtain ⟨a, ha⟩ := zeros_nonempty hg
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hfin : ∀ R : ℝ, ((zeroSet g \ {a}) ∩ ball 0 R).Finite :=
    finite_zeros hφ hg sdiff_subset
  have h1 := hasPVSum_of_memFock_top hφ hg (memFock_top_of_memFock hφ hp' hf) ha hz
  have h2 := hasPVSum_div_pow_of_tendsto hφ hg hf.1
    (tendsto_norm_mul_exp_cocompact hφ hp hf) ha le_rfl
  have h3 : HasPVSum (zeroSet g \ {a}) (fun l ↦ f l / (deriv g l * (z - l)))
      (f z / g z - f a / (deriv g a * (z - a))) := by
    have h := h1.sub hfin h2
    rw [sub_neg_eq_add, sub_right_comm, sub_add_cancel] at h
    refine h.congr fun l _ ↦ ?_
    rw [pow_one, ← div_div (f l) (deriv g l) (l - a), ← div_div (f l) (deriv g l) (z - l)]
    ring
  have h4 := h3.insert_point (finite_zeros hφ hg subset_rfl) ha
  rw [add_sub_cancel] at h4
  exact ⟨_, h4, (mul_div_cancel₀ _ hz).symm⟩

/-- **Remark 1.** `f + C g ∈ F^∞_φ` for `f ∈ F^∞_φ`, and two functions of `F^∞_φ` that agree on `Λ`
differ by a multiple of `g`. -/
theorem remark1 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {f : ℂ → ℂ} (hf : MemFock φ μ ∞ f) :
    (∀ C : ℂ, MemFock φ μ ∞ (fun z ↦ f z + C * g z)) ∧
      ∀ f' : ℂ → ℂ, MemFock φ μ ∞ f' → (∀ l ∈ zeroSet g, f l = f' l) →
        ∃ C : ℂ, ∀ z, f z - f' z = C * g z := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨C₀, R, δ, hb⟩ := hg.exists_bounds hφ
  refine ⟨fun C ↦ ?_, fun f' hf' h ↦ ?_⟩
  · obtain ⟨M, -, hM⟩ := exists_norm_le_of_memFock_top hf
    refine ⟨hf.1.add (hg.differentiable.const_mul C), ?_⟩
    simp only [fockNorm, ↓reduceIte]
    refine lt_of_le_of_lt (iSup_le fun z ↦ ENNReal.ofReal_le_ofReal
      (?_ : _ ≤ M + ‖C‖ * (C₀ * R))) ENNReal.ofReal_lt_top
    have hC₀ : 0 < C₀ := one_pos.trans_le hb.one_le
    have hgz : ‖g z‖ ≤ C₀ * R * Real.exp (φ z) := by
      refine (hb.norm_le z).trans ?_
      rw [mul_assoc, mul_comm R]
      gcongr
      obtain ⟨l, hl, hzl⟩ := hb.dense z
      rw [div_le_iff₀ (hμ.massRadius_pos z)]
      exact (infDist_le_dist_of_mem hl).trans hzl
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), add_mul, mul_assoc ‖C‖]
    refine (norm_add_le _ _).trans (add_le_add (hM z) ?_)
    rw [norm_mul]
    gcongr
  · obtain ⟨a, ha⟩ := zeros_nonempty hg
    refine ⟨laurentCoeff f g a 1 - laurentCoeff f' g a 1, fun z ↦ ?_⟩
    by_cases hz : g z = 0
    · rw [h z hz, sub_self, hz, mul_zero]
    have h1 := (hasPVSum_of_memFock_top hφ hg hf ha hz).congr
      (b := fun l ↦ f' l / deriv g l * (1 / (z - l) + 1 / (l - a)))
      fun l hl ↦ by rw [h l hl.1]
    have h2 := h1.unique (hasPVSum_of_memFock_top hφ hg hf' ha hz)
    rw [h a ha] at h2
    have h3 : f z / g z - f' z / g z = laurentCoeff f g a 1 - laurentCoeff f' g a 1 := by
      linear_combination h2
    rw [← h3]
    field_simp

/-- **Remark 2.** `Λ` is a set of uniqueness for `F^p_φ`, `1 ≤ p < ∞`. -/
theorem remark2 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {p : ℝ} (hp : 1 ≤ p) {f f' : ℂ → ℂ}
    (hf : MemFock φ μ (ENNReal.ofReal p) f) (hf' : MemFock φ μ (ENNReal.ofReal p) f')
    (h : ∀ l ∈ zeroSet g, f l = f' l) : f = f' := by
  funext z
  by_cases hz : g z = 0
  · exact h z hz
  obtain ⟨s, hs, hfs⟩ := lemma14_ii hφ hg hp hf hz
  obtain ⟨s', hs', hfs'⟩ := lemma14_ii hφ hg hp hf' hz
  have h1 := hs.congr (b := fun l ↦ f' l / (deriv g l * (z - l))) fun l hl ↦ by rw [h l hl]
  rw [hfs, hfs', h1.unique hs']

/-- **Remark 3.** For `p = 1` the sum in (11) converges absolutely. -/
theorem remark3 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {f : ℂ → ℂ} (hf : MemFock φ μ 1 f) {z : ℂ} (hz : g z ≠ 0) :
    Summable (fun l : zeroSet g ↦ ‖f l / (deriv g l * (z - l))‖) ∧
      f z = g z * ∑' l : zeroSet g, f l / (deriv g l * (z - l)) := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hf1 : MemFock φ μ (ENNReal.ofReal 1) f := by rwa [ENNReal.ofReal_one]
  have hd := (seqNorm_lt_top_iff hφ hg le_rfl f).1
    (seqNorm_lt_top_of_memFock hφ (by simp) hg.separated hf1)
  have hd' : Summable fun l : zeroSet g ↦ ‖f l / deriv g l‖ / massRadius μ l := by
    refine (ENNReal.summable_toReal hd.ne).congr fun l ↦ ?_
    have := hμ.massRadius_pos l
    rw [ENNReal.toReal_ofReal (by positivity), Real.rpow_one]
  have hr := infDist_zeros_pos hg hz
  have hsum : Summable fun l : zeroSet g ↦ ‖f l / (deriv g l * (z - l))‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
      (hd'.mul_left (massRadius μ z / infDist z (zeroSet g) + 1))
    have hρ := hμ.massRadius_pos l
    have hρz := hμ.massRadius_pos z
    have hrl : infDist z (zeroSet g) ≤ dist z l := infDist_le_dist_of_mem l.property
    have hzl : 0 < dist z (l : ℂ) := hr.trans_le hrl
    have h1 : massRadius μ l / dist z (l : ℂ) ≤ massRadius μ z / infDist z (zeroSet g) + 1 := by
      rw [div_le_iff₀ hzl, add_mul, one_mul, dist_comm z]
      refine (massRadius_le_add_dist μ l z).trans (add_le_add ?_ le_rfl)
      rw [dist_comm (l : ℂ), div_mul_eq_mul_div, le_div_iff₀ hr]
      gcongr
    calc ‖f l / (deriv g l * (z - l))‖
        = massRadius μ l / dist z (l : ℂ) * (‖f l / deriv g l‖ / massRadius μ l) := by
          rw [← div_div, norm_div, ← dist_eq_norm z]
          field_simp
      _ ≤ _ := by gcongr
  obtain ⟨s, hs, hfs⟩ := lemma14_ii hφ hg le_rfl hf1 hz
  have h := hasPVSum_of_summable (a := fun l ↦ f l / (deriv g l * (z - l)))
    (finite_zeros hφ hg subset_rfl) hsum.of_norm
  exact ⟨hsum, by rw [← hs.unique h]; exact hfs⟩

end FockTraces
