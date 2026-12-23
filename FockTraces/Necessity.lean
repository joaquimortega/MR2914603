/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.LagrangeSeries
public import FockTraces.Representation

/-!
# Necessity (Section 6)

The conditions of Theorems 9–13 are necessary.  The representation formula is evaluated at the
points `λ' + δ ω^k ρ(λ')`, `ω = e^{2πi/N}`, and the powers are separated by linear combinations over
`k`.

## Implementation notes

* One identity serves all the statements: for `f ∈ F^∞_φ`, `b ∈ Λ` and `g(z) ≠ 0`,
  `∑_{j<N} S_{j+1} (z-b)^j = -f(z)/g(z) + d_b/(z-b) + ∑_{λ≠b} d_λ (z-b)^N/((λ-b)^N (z-λ))`, where
  `S_n = -laurentCoeff f g b n` (`sum_laurentCoeff_eq`).  So the separation of the powers gives, for
  every `m < N`, a bound of `ρ(b)^m |S_{m+1}|` (`exists_coeff_bound`); `p < ∞` and `p = ∞` differ
  only in the norm in which this bound is taken.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- The powers are separated by the `N`-th roots of unity. -/
private lemma norm_le_of_roots {N m : ℕ} (hm : m < N) {ω : ℂ} (hω : IsPrimitiveRoot ω N)
    (a : ℕ → ℂ) :
    ‖a m‖ ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖∑ j ∈ Finset.range N, a j * ω ^ (k * j)‖ := by
  have hN : N ≠ 0 := by lia
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have key : ∑ k ∈ Finset.range N, ω ^ (k * (N - m)) *
      ∑ j ∈ Finset.range N, a j * ω ^ (k * j) = N * a m := by
    have h1 : ∀ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ω ^ (k * (N - m)) * (a j * ω ^ (k * j)) =
        if j = m then (N : ℂ) * a m else 0 := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      have h2 : ∀ k : ℕ, ω ^ (k * (N - m)) * (a j * ω ^ (k * j)) =
          a j * (ω ^ (N - m + j)) ^ k := fun k ↦ by
        rw [← pow_mul, show (N - m + j) * k = k * (N - m) + k * j by ring, pow_add]
        ring
      simp_rw [h2, ← Finset.mul_sum]
      split_ifs with h
      · subst h
        rw [Nat.sub_add_cancel hm.le, hω.pow_eq_one]
        simp [mul_comm]
      · have h3 : ω ^ (N - m + j) ≠ 1 := by
          rw [Ne, hω.pow_eq_one_iff_dvd]
          rintro ⟨c, hc⟩
          rcases c with _ | _ | c
          · lia
          · lia
          · have : N * 2 ≤ N * (c + 2) := Nat.mul_le_mul_left _ (by lia)
            lia
        rw [geom_sum_eq h3, ← pow_mul, mul_comm (N - m + j), pow_mul, hω.pow_eq_one, one_pow,
          sub_self, zero_div, mul_zero]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl h1, Finset.sum_ite_eq' _ m]
    exact ite_eq_left (Finset.mem_range.2 hm)
  rw [le_inv_mul_iff₀ hN0]
  calc (N : ℝ) * ‖a m‖ = ‖(N : ℂ) * a m‖ := by rw [norm_mul, Complex.norm_natCast]
    _ ≤ ∑ k ∈ Finset.range N, ‖∑ j ∈ Finset.range N, a j * ω ^ (k * j)‖ := by
        rw [← key]
        refine norm_sum_le_of_le _ fun k _ ↦ ?_
        rw [norm_mul, norm_pow, hω.norm'_eq_one hN, one_pow, one_mul]

/-- The representation formula (11) and the identity (13) at a point `z ∉ Λ`. -/
private lemma sum_laurentCoeff_eq {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {f : ℂ → ℂ} (hf : MemFock φ μ ∞ f) {b : ℂ}
    (hb : b ∈ zeroSet g) {N : ℕ} (hN : 1 ≤ N)
    (hsum : Summable fun l : ↥(zeroSet g \ {b}) ↦ ‖f l / deriv g l‖ / dist b l ^ (N + 1))
    {z : ℂ} (hz : g z ≠ 0) :
    ∑ j ∈ Finset.range N, -laurentCoeff f g b (j + 1) * (z - b) ^ j =
      -(f z / g z) + f b / deriv g b / (z - b) +
        tailSeries g (fun l ↦ f l / deriv g l) b N z := by
  have h1 := hasPVSum_tailSeries (d := fun l ↦ f l / deriv g l) (a := b) (N := N)
    hg.differentiable (hg.finite_inter_ball_of_subset hφ subset_rfl) hsum hz hN
    (T := fun j ↦ -laurentCoeff f g b (j + 1)) fun j hj ↦ by
      have hj' := (Finset.mem_Ico.1 hj).1
      exact (hasPVSum_div_pow hφ hg hf hb (n := j + 1) (by lia)).congr fun l _ ↦ by rw [div_div]
  have h2 := (hasPVSum_of_memFock_top hφ hg hf hb hz).unique <| h1.congr fun l _ ↦ by
    simp only [Finset.sum_range_one, pow_zero, one_mul, zero_add, pow_one]
    ring
  have h3 : ∑ j ∈ Finset.range N, -laurentCoeff f g b (j + 1) * (z - b) ^ j =
      -laurentCoeff f g b 1 +
        ∑ j ∈ Finset.Ico 1 N, (z - b) ^ j * -laurentCoeff f g b (j + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by lia), pow_zero, mul_one]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
  rw [h3, div_div]
  linear_combination h2

/-- `|∑_{j<N} c_j r^j (ω^k)^j| ≤ q_k + E` for all `k` gives `r^m |c_m| ≤ ∑_k q_k + E`. -/
private lemma pow_mul_norm_le_of_roots {N m : ℕ} (hm : m < N) {ω : ℂ} (hω : IsPrimitiveRoot ω N)
    (c : ℕ → ℂ) {r E : ℝ} (hr : 0 ≤ r) {q : ℕ → ℝ} (hq : ∀ k, 0 ≤ q k)
    (h : ∀ k, ‖∑ j ∈ Finset.range N, c j * (r * ω ^ k) ^ j‖ ≤ q k + E) :
    r ^ m * ‖c m‖ ≤ ∑ k ∈ Finset.range N, q k + E := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by lia : 1 ≤ N)
  have hsep := norm_le_of_roots hm hω fun j ↦ c j * (r : ℂ) ^ j
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr, mul_comm] at hsep
  refine hsep.trans ((inv_mul_le_iff₀ (by positivity)).2 ?_)
  have h' : ∀ k ∈ Finset.range N,
      ‖∑ j ∈ Finset.range N, c j * (r : ℂ) ^ j * ω ^ (k * j)‖ ≤ q k + E := fun k _ ↦ by
    refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)) (h k)
    rw [mul_pow, pow_mul, mul_assoc]
  refine (Finset.sum_le_sum h').trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]
  exact add_le_add (le_mul_of_one_le_left (Finset.sum_nonneg fun k _ ↦ hq k) hN1) le_rfl

/-- The representation formula at a point `z ∉ Λ` far from the points of `Λ` other than `b`, as a
bound of the polynomial `∑_{j<N} S_{j+1} (z-b)^j`. -/
private lemma norm_sum_laurentCoeff_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {f : ℂ → ℂ} (hf : MemFock φ μ ∞ f) {b : ℂ}
    (hb : b ∈ zeroSet g) {N : ℕ} (hN : 1 ≤ N)
    (hsum : Summable fun l : ↥(zeroSet g \ {b}) ↦ ‖f l / deriv g l‖ / dist b l ^ (N + 1))
    {z : ℂ} (hz : g z ≠ 0) (hfar : ∀ l ∈ zeroSet g, l ≠ b → dist l b ≤ 2 * dist z l) :
    ‖∑ j ∈ Finset.range N, -laurentCoeff f g b (j + 1) * (z - b) ^ j‖ ≤
      ‖f z / g z‖ + ‖f b / deriv g b‖ / ‖z - b‖ + 2 * (‖z - b‖ ^ N *
        ∑' l : ↥(zeroSet g \ {b}), ‖f l / deriv g l‖ / dist b l ^ (N + 1)) := by
  have htail := norm_tailSeries_le (d := fun l ↦ f l / deriv g l) (a := b) (N := N) hsum
    (z := z) (r := ‖z - b‖) (C := 2) le_rfl fun l hl ↦ by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact hfar l hl.1 hl.2
  rw [sum_laurentCoeff_eq hφ hg hf hb hN hsum hz]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq ?_)
    (htail.trans_eq (by ring)))
  rw [norm_neg, norm_div (f b / deriv g b)]

/-- The bound of `ρ(b)^m |p.v. ∑_{λ≠b} d_λ/(λ-b)^{m+1}|`, `m < N`, by the values of `f/g` at `N`
points near `b`, by `d_b`, and by the sum of Lemma 8. -/
private lemma exists_coeff_bound {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {N : ℕ} (hN : 1 ≤ N) :
    ∃ Z : ℕ → ℂ → ℂ,
      (∀ k (p : ℝ), 1 ≤ p → ∀ f, MemFock φ μ (ENNReal.ofReal p) f →
        ∑' b : zeroSet g, ENNReal.ofReal (‖f (Z k b) / g (Z k b)‖ ^ p) < ∞) ∧
      (∀ k f, MemFock φ μ ∞ f → ∃ M : ℝ, ∀ b ∈ zeroSet g, ‖f (Z k b) / g (Z k b)‖ ≤ M) ∧
      ∀ m < N, ∃ C : ℝ, 0 ≤ C ∧ ∀ f, MemFock φ μ ∞ f → ∀ b ∈ zeroSet g,
        (Summable fun l : ↥(zeroSet g \ {b}) ↦ ‖f l / deriv g l‖ / dist b l ^ (N + 1)) →
        massRadius μ b ^ m * ‖laurentCoeff f g b (m + 1)‖ ≤
          C * (∑ k ∈ Finset.range N, ‖f (Z k b) / g (Z k b)‖ +
            ‖f b / deriv g b‖ / massRadius μ b + massRadius μ b ^ N *
              ∑' l : ↥(zeroSet g \ {b}), ‖f l / deriv g l‖ / dist b l ^ (N + 1)) := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨δ₂, hδ₂, H⟩ := exists_tsum_quotient_lt_top hφ hg
  set δ := min δ₂ 1
  have hδ : 0 < δ := lt_min hδ₂ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hN0 : N ≠ 0 := by lia
  set ω : ℂ := exp (2 * Real.pi * I / N)
  have hω : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N hN0
  set Z : ℕ → ℂ → ℂ := fun k b ↦ b + (δ * massRadius μ b : ℝ) * ω ^ k with hZ
  have hnorm : ∀ k b, ‖Z k b - b‖ = δ * massRadius μ b := fun k b ↦ by
    have := hμ.massRadius_pos b
    simp only [hZ, add_sub_cancel_left]
    rw [norm_mul, norm_pow, hω.norm'_eq_one hN0, one_pow, mul_one,
      Complex.norm_of_nonneg (by positivity)]
  have HZ := fun k ↦ H δ hδ (min_le_left _ _) (Z k) fun b _ ↦ by
    rw [dist_eq_norm, hnorm]
  refine ⟨Z, fun k ↦ (HZ k).2.1, fun k ↦ (HZ k).2.2, fun m hm ↦
    ⟨2 / δ ^ (m + 1), by positivity, fun f hf b hb hsum ↦ ?_⟩⟩
  set ρ := massRadius μ b
  have hρ : 0 < ρ := hμ.massRadius_pos b
  set T := ∑' l : ↥(zeroSet g \ {b}), ‖f l / deriv g l‖ / dist b l ^ (N + 1)
  have : 0 ≤ T := tsum_nonneg fun _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg dist_nonneg _)
  set q : ℕ → ℝ := fun k ↦ ‖f (Z k b) / g (Z k b)‖
  set Q := ∑ k ∈ Finset.range N, q k
  set D := ‖f b / deriv g b‖ / ρ with hD
  set Y := ρ ^ N * T
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hD0 : 0 ≤ D := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hpt : ∀ k, ‖∑ j ∈ Finset.range N,
      -laurentCoeff f g b (j + 1) * (((δ * ρ : ℝ) : ℂ) * ω ^ k) ^ j‖ ≤ q k + (D / δ + 2 * Y) := by
    intro k
    have h := norm_sum_laurentCoeff_le hφ hg hf hb hN hsum ((HZ k).1 b hb).1 ((HZ k).1 b hb).2
    rw [hnorm k b, show Z k b - b = ((δ * ρ : ℝ) : ℂ) * ω ^ k from add_sub_cancel_left _ _] at h
    have e : ‖f b / deriv g b‖ / (δ * ρ) = D / δ := by rw [hD, div_div, mul_comm δ]
    have hδN : (δ * ρ) ^ N * T ≤ Y := by
      rw [mul_pow, mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hδ.le hδ1)
    refine h.trans ?_
    rw [add_assoc, e]
    gcongr
  have h := pow_mul_norm_le_of_roots hm hω (fun j ↦ -laurentCoeff f g b (j + 1))
    (r := δ * ρ) (by positivity) (fun _ ↦ norm_nonneg _) hpt
  have h' : Q + (D / δ + 2 * Y) ≤ 2 / δ * (Q + D + Y) := by
    have h1 : 1 ≤ 2 / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    have h2 : 2 ≤ 2 / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    have h3 : D / δ ≤ 2 / δ * D := by
      rw [div_mul_eq_mul_div]
      gcongr
      linarith
    have := le_mul_of_one_le_left hQ h1
    have := mul_le_mul_of_nonneg_right h2 hY0
    rw [mul_add, mul_add]
    linarith
  have h'' := h.trans h'
  rw [norm_neg, mul_pow, mul_assoc, ← le_div_iff₀' (pow_pos hδ m)] at h''
  refine h''.trans_eq ?_
  rw [pow_succ]
  field_simp

/-- For `f ∈ F^∞_φ` and every `m`, `ρ(b)^m |p.v. ∑_{λ≠b} d_λ/(λ-b)^{m+1}|` is bounded in `b`
(for `m = 0`, read it as the coefficient `laurentCoeff f g b 1`). -/
private lemma exists_bound_laurentCoeff {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {f : ℂ → ℂ} (hf : MemFock φ μ ∞ f) (m : ℕ) :
    ∃ B : ℝ, ∀ b ∈ zeroSet g, massRadius μ b ^ m * ‖laurentCoeff f g b (m + 1)‖ ≤ B := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨t, ht⟩ := exists_isLemma3Exponent Cd
  set N := max (m + 1) (⌊1 / t⌋₊ + 1)
  have hNt : 1 / t < N := by
    refine (Nat.lt_floor_add_one _).trans_le ?_
    exact_mod_cast le_max_right (m + 1) (⌊1 / t⌋₊ + 1)
  obtain ⟨M, -, hM⟩ := (seqNorm_top_lt_top_iff hφ hg f).1
    (seqNorm_lt_top_of_memFock hφ le_top hg.separated hf)
  obtain ⟨C₈, -, h8⟩ := lemma8_ii_top hμ (ht μ hμ) hg.separated hNt
  obtain ⟨Z, -, hZ, H⟩ := exists_coeff_bound hφ hg (N := N) (by lia)
  obtain ⟨C, hC, H⟩ := H m (by lia)
  choose Mq hMq using fun k ↦ hZ k f hf
  refine ⟨C * (∑ k ∈ Finset.range N, Mq k + M + C₈ * M), fun b hb ↦ ?_⟩
  have h := h8 (fun l ↦ f l / deriv g l) M hM b hb
  refine (H f hf b hb h.1).trans (mul_le_mul_of_nonneg_left ?_ hC)
  refine add_le_add (add_le_add (Finset.sum_le_sum fun k _ ↦ hMq k b hb) ?_) h.2
  exact (div_le_iff₀ (hμ.massRadius_pos b)).2 (hM b hb)

/-- Necessity for `1 ≤ p < ∞`: for `f ∈ F^p_φ` and `1 ≤ n ≤ N`, with `N` as in Lemma 8, the
`n`-th transform of `f` on `Λ` exists and satisfies the `ℓ^p` condition `TransformSummable`. -/
theorem transformSummable_of_hasTailBound {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {p : ℝ} (hp : 1 ≤ p) {N : ℕ}
    (hN : HasTailBound μ (zeroSet g) p N) {f : ℂ → ℂ} (hf : MemFock φ μ (ENNReal.ofReal p) f)
    {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) : TransformSummable μ g (zeroSet g) p f n := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hp0.le]
  have hftop := memFock_top_of_memFock hφ hp' hf
  have hdp := (seqNorm_lt_top_iff hφ hg hp f).1
    (seqNorm_lt_top_of_memFock hφ hp' hg.separated hf)
  obtain ⟨hsum, htail⟩ := HasTailBound.summable hμ hp hN (d := fun l ↦ f l / deriv g l) hdp.ne
  refine ⟨fun b ↦ -laurentCoeff f g b n, fun b hb ↦
    hasPVSum_div_pow_of_tendsto hφ hg hf.1 (tendsto_norm_mul_exp_cocompact hφ hp hf) hb hn, ?_⟩
  obtain ⟨Z, hZ, -, H⟩ := exists_coeff_bound hφ hg (N := N) (hn.trans hnN)
  obtain ⟨C, -, H⟩ := H (n - 1) (by lia)
  have hD0 : ∀ b : zeroSet g, 0 ≤ ‖f b / deriv g b‖ / massRadius μ b := fun b ↦
    div_nonneg (norm_nonneg _) (hμ.massRadius_pos _).le
  have hfin := tsum_ofReal_mul_sum_add_rpow_ne_top hp (Finset.range N) C
    (u := fun k (b : zeroSet g) ↦ ‖f (Z k b) / g (Z k b)‖)
    (v := fun b : zeroSet g ↦ ‖f b / deriv g b‖ / massRadius μ b)
    (w := fun b : zeroSet g ↦ massRadius μ b ^ N * ∑' l : ↥(zeroSet g \ {(b : ℂ)}),
      ‖f l / deriv g l‖ / dist (b : ℂ) l ^ (N + 1))
    (fun _ _ ↦ norm_nonneg _) hD0
    (fun b ↦ mul_nonneg (pow_nonneg (hμ.massRadius_pos _).le _)
      (tsum_nonneg fun _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg dist_nonneg _)))
    (fun k _ ↦ ne_of_eq_of_ne
      (tsum_congr fun b ↦ ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le) (hZ k p hp f hf).ne)
    (ne_of_eq_of_ne
      (tsum_congr fun b ↦ ENNReal.ofReal_rpow_of_nonneg (hD0 b) hp0.le) hdp.ne)
    htail
  refine lt_of_le_of_lt (_root_.tsum_le_tsum fun b ↦ ?_) hfin.lt_top
  have hρ := hμ.massRadius_pos b
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, norm_neg]
  refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp0.le
  have h := H f hftop b b.property (hsum b b.property)
  rwa [Nat.sub_add_cancel hn] at h

/-- Necessity of (iii) of Theorem 13: for `f ∈ F^∞_φ` and every `n ≥ 2`, the `n`-th transform of
`f` on `Λ` exists and is bounded in the sense of `TransformBounded`. -/
theorem transformBounded_of_memFock {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {f : ℂ → ℂ} (hf : MemFock φ μ ∞ f) {n : ℕ}
    (hn : 2 ≤ n) : TransformBounded μ g (zeroSet g) f n := by
  obtain ⟨B, hB⟩ := exists_bound_laurentCoeff hφ hg hf (n - 1)
  rw [Nat.sub_add_cancel (by lia : 1 ≤ n)] at hB
  refine ⟨fun b ↦ -laurentCoeff f g b n, fun b hb ↦ hasPVSum_div_pow hφ hg hf hb hn, B,
    fun b hb ↦ ?_⟩
  rw [norm_neg]
  exact hB b hb

/-- The representation formula for all the points of `Λ`, the centre `a` included. -/
private lemma hasPVSum_insert_centre {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {f : ℂ → ℂ} (hf : MemFock φ μ ∞ f) {a : ℂ}
    (ha : a ∈ zeroSet g) {z : ℂ} (hz : g z ≠ 0) :
    HasPVSum (zeroSet g)
      (fun l ↦ f l / deriv g l / (z - l) + if l = a then 0 else f l / deriv g l / (l - a))
      (f z / g z - laurentCoeff f g a 1) := by
  have h : HasPVSum (zeroSet g \ {a})
      (fun l ↦ f l / deriv g l / (z - l) + if l = a then 0 else f l / deriv g l / (l - a))
      (f z / g z - laurentCoeff f g a 1 - f a / (deriv g a * (z - a))) :=
    (hasPVSum_of_memFock_top hφ hg hf ha hz).congr fun l hl ↦ by
      have hla : l ≠ a := hl.2
      simp only [ite_eq_right hla]
      ring
  have h' := h.insert_point (hg.finite_inter_ball_of_subset hφ subset_rfl) ha
  simp only [ite_true, add_zero, div_div] at h' ⊢
  rwa [add_sub_cancel] at h'

/-- Necessity of (ii) of Theorem 13: if `g(0) = 0` and `f ∈ F^∞_φ`, the regularized series of `f`
has principal values and satisfies the bound `RegularizedBounded`. -/
theorem regularizedBounded_of_memFock {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) (h0 : g 0 = 0) {f : ℂ → ℂ} (hf : MemFock φ μ ∞ f) :
    RegularizedBounded g (zeroSet g) f := by
  have hfin := hg.finite_inter_ball_of_subset hφ (Λ := zeroSet g) subset_rfl
  have h0Λ : (0 : ℂ) ∈ zeroSet g := h0
  set d : ℂ → ℂ := fun l ↦ f l / deriv g l with hd
  set L : ℂ → ℂ := fun b ↦ laurentCoeff f g b 1
  obtain ⟨z, hz⟩ : ∃ z, g z ≠ 0 := by
    by_contra! h
    exact infinite_of_mem_nhds (0 : ℂ) (ball_mem_nhds 0 one_pos)
      ((hfin 1).subset fun w hw ↦ ⟨h w, hw⟩)
  obtain ⟨M, hM0, hM⟩ := (seqNorm_top_lt_top_iff hφ hg f).1
    (seqNorm_lt_top_of_memFock hφ le_top hg.separated hf)
  obtain ⟨B, hB⟩ := exists_bound_laurentCoeff hφ hg hf 0
  obtain ⟨B', -, hB'⟩ := exists_norm_div_self_le hg.separated h0Λ (d := d) hM0 hM
  refine ⟨fun b ↦ L 0 - L b + d 0 / b + d b / b, fun b hb ↦ ?_,
    ‖L 0‖ + B + B', fun b hb ↦ ?_⟩
  · have h := hasPVSum_sdiff_pair hfin (d := d) h0Λ hb.1 hb.2
      (hasPVSum_insert_centre hφ hg hf h0Λ hz) (hasPVSum_insert_centre hφ hg hf hb.1 hz)
    rwa [show f z / g z - L b - (f z / g z - L 0) = L 0 - L b by ring] at h
  · have e : -f 0 / (deriv g 0 * b) + (L 0 - L b + d 0 / b + d b / b) = L 0 - L b + d b / b := by
      simp only [hd]
      ring
    have h1 : ‖L b‖ ≤ B := by
      have := hB b hb.1
      rwa [pow_zero, one_mul] at this
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) (hB' b hb.1 hb.2))
    exact add_le_add le_rfl h1

end FockTraces
