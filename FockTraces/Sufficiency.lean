/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.LagrangeSeries

/-!
# Sufficiency (Section 6)

The conditions of Theorems 9–13 are sufficient: the function
`f(z) = g(z) p.v. ∑_λ c_λ/(g'(λ)(z - λ))` is entire, takes the values `c` on `Λ`, and is in
`F^p_φ`.

## Implementation notes

* The function is `lagrangeSum g d σ a N`, with `d = c/g'` and any centre `a ∈ Λ`: the functions
  obtained with two centres are equal, on `Λ` because both take the values `c`, and off `Λ` because
  both are `g` times a principal value.  On the cell of `b` the centre `b` is used.  As the bound on
  a cell holds at the point of `Λ` too, the fact that `Λ` is a null set is not used.
* For `p = ∞` (not proved in the paper) the coefficient `σ_0` is `0` for the centre `0` and
  `-d_0/b + S(b) - d_b/b` for the centre `b ≠ 0`, where `S` is as in `RegularizedBounded`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- The function `lagrangeSum` of the data `c/g'` takes the values `c` on `Λ`. -/
private lemma lagrangeSum_div_deriv_of_mem {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {N : ℕ} (hN : 1 ≤ N) (c : ℂ → ℂ) (σ : ℕ → ℂ) {a l : ℂ}
    (ha : a ∈ zeroSet g) (hl : l ∈ zeroSet g) :
    lagrangeSum g (fun l ↦ c l / deriv g l) σ a N l = c l := by
  rw [lagrangeSum_of_zero hN ha hl]
  exact div_mul_cancel₀ _ (hg.deriv_ne_zero_of_mem hφ l hl)

/-- The norm of `F^p_φ` is finite if `|f| e^{-φ} ≤ X_b` on the cell of every `b ∈ Λ` and
`(X_b) ∈ ℓ^p`. -/
private lemma memFock_of_cell_bounds {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {X : zeroSet g → ℝ≥0∞} (hX : ∑' b, X b ^ p ≠ ∞)
    (h : ∀ b : zeroSet g, ∀ z ∈ cell μ (zeroSet g) b,
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ X b) :
    MemFock φ μ (ENNReal.ofReal p) f := by
  obtain ⟨hcover, hclosed, δ₁, R₁, C, -, -, -, -, hcell⟩ := hg.exists_cell_bounds hφ
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have : Countable (zeroSet g) := (countable_of_isRhoSeparated hμ hg.separated).to_subtype
  have he : ∀ z, ‖f z * (Real.exp (-φ z) : ℂ)‖ₑ = ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) := by
    intro z
    rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨hf, ?_⟩
  rw [fockNorm, ite_eq_right ENNReal.ofReal_ne_top,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
  swap
  · exact (hf.continuous.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp hφ.continuous.neg))).aestronglyMeasurable
  simp_rw [he]
  have hunion : (⋃ b : zeroSet g, cell μ (zeroSet g) b) = univ := by
    rw [← hcover, biUnion_eq_iUnion]
  rw [← setLIntegral_univ, ← hunion]
  refine (lintegral_iUnion_le _ _).trans_lt ?_
  have hb : ∀ b : zeroSet g, ∫⁻ z in cell μ (zeroSet g) b,
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ^ p ∂(sigmaMeasure μ) ≤
        X b ^ p * ENNReal.ofReal C := by
    intro b
    refine (setLIntegral_mono' (hclosed b).measurableSet fun z hz ↦
      ENNReal.rpow_le_rpow (h b z hz) hp0.le).trans ?_
    rw [setLIntegral_const]
    exact mul_le_mul_right (hcell b b.property).2.2.1 _
  refine (_root_.tsum_le_tsum hb).trans_lt ?_
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top hX.lt_top ENNReal.ofReal_lt_top

/-- Off `Λ`, `lagrangeSum` with `σ_j = p.v. ∑_{λ ≠ a} d_λ/(λ - a)^{j+1}`, `j < N`, is `g` times
the principal value of `∑_λ d_λ/(z - λ)`; in particular it does not depend on the centre. -/
private lemma exists_hasPVSum_lagrangeSum {g d : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hfin : ∀ R : ℝ, (zeroSet g ∩ ball 0 R).Finite) {a : ℂ} (ha : a ∈ zeroSet g) {N : ℕ}
    (hd : Summable fun l : ↥(zeroSet g \ {a}) ↦ ‖d l‖ / dist a l ^ (N + 1)) {σ : ℕ → ℂ}
    (hσ : ∀ j < N, HasPVSum (zeroSet g \ {a}) (fun l ↦ d l / (l - a) ^ (j + 1)) (σ j))
    {z : ℂ} (hz : g z ≠ 0) :
    ∃ U, HasPVSum (zeroSet g) (fun l ↦ d l / (z - l)) U ∧ lagrangeSum g d σ a N z = g z * U := by
  have h := hasPVSum_tailSeries (d := d) (a := a) (N := N) hg hfin hd hz (Nat.zero_le N) (T := σ)
    fun j hj ↦ hσ j (Finset.mem_Ico.1 hj).2
  simp only [Finset.range_zero, Finset.sum_empty, add_zero, ← Finset.range_eq_Ico] at h
  refine ⟨_, h.insert_point hfin ha, ?_⟩
  rw [lagrangeSum_eq ha hz, add_sub_assoc]
  simp_rw [mul_comm (σ _)]

/-- Sufficiency for `1 ≤ p < ∞`: if `c ∈ ℓ^p` satisfies `TransformSummable` for `1 ≤ n ≤ N`, with
`N ≥ 1` as in Lemma 8, then some `f ∈ F^p_φ` equals `c` on `Λ`. -/
theorem exists_memFock_of_transformSummable {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {p : ℝ} (hp : 1 ≤ p) {N : ℕ}
    (hN1 : 1 ≤ N) (hN : HasTailBound μ (zeroSet g) p N) {c : ℂ → ℂ}
    (hc : seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞)
    (hS : ∀ n : ℕ, 1 ≤ n → n ≤ N → TransformSummable μ g (zeroSet g) p c n) :
    ∃ f, MemFock φ μ (ENNReal.ofReal p) f ∧ ∀ l ∈ zeroSet g, f l = c l := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hfin := hg.finite_inter_ball_of_subset hφ (Λ := zeroSet g) subset_rfl
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set d : ℂ → ℂ := fun l ↦ c l / deriv g l with hd
  have hdp := (seqNorm_lt_top_iff hφ hg hp c).1 hc
  obtain ⟨hsum, htail⟩ := HasTailBound.summable hμ hp hN (d := d) hdp.ne
  have hS' : ∀ n : ℕ, ∃ S : ℂ → ℂ, 1 ≤ n → n ≤ N → HasTransform g (zeroSet g) c n S ∧
      ∑' b : zeroSet g, ENNReal.ofReal ((massRadius μ b ^ (n - 1) * ‖S b‖) ^ p) < ∞ := by
    intro n
    by_cases h : 1 ≤ n ∧ n ≤ N
    · obtain ⟨S, hS⟩ := hS n h.1 h.2
      exact ⟨S, fun _ _ ↦ hS⟩
    · exact ⟨0, fun h1 h2 ↦ (h ⟨h1, h2⟩).elim⟩
  choose S hS' using hS'
  set F : ℂ → ℂ → ℂ := fun a ↦ lagrangeSum g d (fun j ↦ S (j + 1) a) a N
  have hFΛ : ∀ a ∈ zeroSet g, ∀ l ∈ zeroSet g, F a l = c l := fun a ha l hl ↦
    lagrangeSum_div_deriv_of_mem hφ hg hN1 c _ ha hl
  have hpv : ∀ a ∈ zeroSet g, ∀ z, g z ≠ 0 →
      ∃ U, HasPVSum (zeroSet g) (fun l ↦ d l / (z - l)) U ∧ F a z = g z * U := fun a ha z hz ↦
    exists_hasPVSum_lagrangeSum hg.differentiable hfin ha (hsum a ha)
      (fun j hj ↦ ((hS' (j + 1) (by lia) (by lia)).1 a ha).congr fun l _ ↦ by rw [hd, div_div]) hz
  have hFeq : ∀ a ∈ zeroSet g, ∀ b ∈ zeroSet g, ∀ z, F a z = F b z := by
    intro a ha b hb z
    by_cases hz : g z = 0
    · rw [hFΛ a ha z hz, hFΛ b hb z hz]
    · obtain ⟨U, hU, hUa⟩ := hpv a ha z hz
      obtain ⟨V, hV, hVb⟩ := hpv b hb z hz
      rw [hUa, hVb, hU.unique hV]
  obtain ⟨R, hR⟩ := hg.dense
  obtain ⟨a₀, ha₀, -⟩ := hR 0
  obtain ⟨K, -, hbound⟩ := exists_norm_lagrangeSum_le hφ hg N hN1
  refine ⟨F a₀, ?_, hFΛ a₀ ha₀⟩
  have hD0 : ∀ b : zeroSet g, 0 ≤ ‖d b‖ / massRadius μ b := fun b ↦
    div_nonneg (norm_nonneg _) (hμ.massRadius_pos _).le
  have hσ0 : ∀ (j : ℕ) (b : zeroSet g), 0 ≤ massRadius μ b ^ j * ‖S (j + 1) b‖ := fun j b ↦
    mul_nonneg (pow_nonneg (hμ.massRadius_pos _).le _) (norm_nonneg _)
  have hXfin := tsum_ofReal_mul_sum_add_rpow_ne_top hp (Finset.range N) K
    (u := fun j (b : zeroSet g) ↦ massRadius μ b ^ j * ‖S (j + 1) b‖)
    (v := fun b : zeroSet g ↦ ‖d b‖ / massRadius μ b)
    (w := fun b : zeroSet g ↦ massRadius μ b ^ N *
      ∑' l : ↥(zeroSet g \ {(b : ℂ)}), ‖d l‖ / dist (b : ℂ) l ^ (N + 1))
    hσ0 hD0
    (fun b ↦ mul_nonneg (pow_nonneg (hμ.massRadius_pos _).le _)
      (tsum_nonneg fun _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg dist_nonneg _)))
    (fun j hj ↦ by
      have hj' := Finset.mem_range.1 hj
      refine ne_of_eq_of_ne (tsum_congr fun b ↦ ?_) (hS' (j + 1) (by lia) (by lia)).2.ne
      rw [Nat.add_sub_cancel]
      exact ENNReal.ofReal_rpow_of_nonneg (hσ0 j b) hp0.le)
    (ne_of_eq_of_ne (tsum_congr fun b ↦ ENNReal.ofReal_rpow_of_nonneg (hD0 b) hp0.le) hdp.ne)
    htail
  refine memFock_of_cell_bounds hφ hg hp
    (differentiable_lagrangeSum hg.differentiable _ (hsum a₀ ha₀)) hXfin fun b z hz ↦ ?_
  rw [hFeq a₀ ha₀ b b.property z]
  refine ENNReal.ofReal_le_ofReal
    ((hbound d (fun j ↦ S (j + 1) b) b b.property (hsum b b.property) z hz).trans_eq ?_)
  ring

/-- `exists_hasPVSum_lagrangeSum` when `σ_0` is arbitrary: then the principal value is that of
`∑_λ d_λ (1/(z - λ) + 1/(λ - a))`, `λ ≠ a`, and `σ_0` is subtracted from it. -/
private lemma exists_hasPVSum_lagrangeSum_top {g d : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hfin : ∀ R : ℝ, (zeroSet g ∩ ball 0 R).Finite) {a : ℂ} (ha : a ∈ zeroSet g) {N : ℕ}
    (hN : 1 ≤ N) (hd : Summable fun l : ↥(zeroSet g \ {a}) ↦ ‖d l‖ / dist a l ^ (N + 1))
    {σ : ℕ → ℂ}
    (hσ : ∀ j ∈ Finset.Ico 1 N,
      HasPVSum (zeroSet g \ {a}) (fun l ↦ d l / (l - a) ^ (j + 1)) (σ j))
    {z : ℂ} (hz : g z ≠ 0) :
    ∃ U, HasPVSum (zeroSet g) (fun l ↦ d l / (z - l) + if l = a then 0 else d l / (l - a)) U ∧
      lagrangeSum g d σ a N z = g z * (U - σ 0) := by
  have h := hasPVSum_tailSeries (d := d) (a := a) (N := N) hg hfin hd hz hN hσ
  have h' : HasPVSum (zeroSet g \ {a})
      (fun l ↦ d l / (z - l) + if l = a then 0 else d l / (l - a))
      (tailSeries g d a N z - ∑ j ∈ Finset.Ico 1 N, (z - a) ^ j * σ j) :=
    h.congr fun l hl ↦ by
      have hla : l ≠ a := hl.2
      simp only [Finset.sum_range_one, pow_zero, one_mul, zero_add, pow_one, ite_eq_right hla]
  refine ⟨_, h'.insert_point hfin ha, ?_⟩
  have hsplit : ∑ j ∈ Finset.range N, σ j * (z - a) ^ j =
      σ 0 + ∑ j ∈ Finset.Ico 1 N, (z - a) ^ j * σ j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by lia), pow_zero, mul_one]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
  rw [lagrangeSum_eq ha hz, hsplit]
  simp only [↓reduceIte, add_zero]
  ring

/-- The coefficients `σ_j` of the centre `b` for `p = ∞`: `S₀` is as in `RegularizedBounded` and
`S n` is the `n`-th transform. -/
private def sigmaTop (S₀ d : ℂ → ℂ) (S : ℕ → ℂ → ℂ) (b : ℂ) (j : ℕ) : ℂ :=
  if j = 0 then (if b = 0 then 0 else S₀ b - d 0 / b - d b / b) else S (j + 1) b

/-- `ρ(b)^j |σ_j|` is bounded, uniformly in the centre `b`. -/
private lemma exists_bound_sigmaTop {μ : Measure ℂ} {g d S₀ : ℂ → ℂ} {S : ℕ → ℂ → ℂ} {B : ℕ → ℝ}
    (hsep : IsRhoSeparated μ (zeroSet g)) (h0 : (0 : ℂ) ∈ zeroSet g) {M M₀ : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l ∈ zeroSet g, ‖d l‖ ≤ M * massRadius μ l)
    (hM₀ : ∀ b ∈ zeroSet g \ {0}, ‖S₀ b - d 0 / b‖ ≤ M₀) {N : ℕ}
    (hS : ∀ n : ℕ, 2 ≤ n → n ≤ N → ∀ b ∈ zeroSet g, massRadius μ b ^ (n - 1) * ‖S n b‖ ≤ B n) :
    ∃ B₁ : ℝ, ∀ b ∈ zeroSet g, ∀ j ∈ Finset.range N,
      massRadius μ b ^ j * ‖sigmaTop S₀ d S b j‖ ≤ B₁ := by
  obtain ⟨B', hB'0, hB'⟩ := exists_norm_div_self_le hsep h0 hM0 hM
  refine ⟨|M₀| + B' + ∑ n ∈ Finset.range (N + 1), |B n|, fun b hb j hj ↦ ?_⟩
  have hsum0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), |B n| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have := abs_nonneg M₀
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [pow_zero, one_mul, sigmaTop, ite_eq_left rfl]
    split_ifs with hb0
    · rw [norm_zero]
      positivity
    have h1 := (hM₀ b ⟨hb, hb0⟩).trans (le_abs_self _)
    have h2 := hB' b hb hb0
    have := norm_sub_le (S₀ b - d 0 / b) (d b / b)
    linarith
  · have hj' := Finset.mem_range.1 hj
    rw [sigmaTop, ite_eq_right hj0]
    have h1 := hS (j + 1) (by lia) (by lia) b hb
    rw [Nat.add_sub_cancel] at h1
    have h2 : |B (j + 1)| ≤ ∑ n ∈ Finset.range (N + 1), |B n| :=
      Finset.single_le_sum (f := fun n ↦ |B n|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (by lia))
    have := le_abs_self (B (j + 1))
    linarith

/-- Sufficiency in Theorem 13 (its proof is omitted in the paper): if `c ∈ ℓ^∞`, the regularized
series is bounded and `TransformBounded` holds for `2 ≤ n ≤ N`, `N > 1/t`, then some `f ∈ F^∞_φ`
equals `c` on `Λ`. -/
theorem exists_memFock_top_of_transformBounded {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) (h0 : g 0 = 0) {t : ℝ}
    (ht : IsLemma3Exponent μ t) {N : ℕ} (hN : 1 / t < N) {c : ℂ → ℂ}
    (hc : seqNorm φ ∞ (zeroSet g) c < ∞) (hreg : RegularizedBounded g (zeroSet g) c)
    (hS : ∀ n : ℕ, 2 ≤ n → n ≤ N → TransformBounded μ g (zeroSet g) c n) :
    ∃ f, MemFock φ μ ∞ f ∧ ∀ l ∈ zeroSet g, f l = c l := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hfin := hg.finite_inter_ball_of_subset hφ (Λ := zeroSet g) subset_rfl
  have hN1 : 1 ≤ N := by
    have h1 : 1 < 1 / t := (one_lt_div ht.1).2 ht.2.1
    exact_mod_cast (h1.trans hN).le
  have h0Λ : (0 : ℂ) ∈ zeroSet g := h0
  set d : ℂ → ℂ := fun l ↦ c l / deriv g l with hd
  obtain ⟨M, hM0, hM⟩ := (seqNorm_top_lt_top_iff hφ hg c).1 hc
  obtain ⟨C₈, -, h8⟩ := lemma8_ii_top hμ ht hg.separated hN
  have hsum : ∀ b ∈ zeroSet g,
      Summable fun l : ↥(zeroSet g \ {b}) ↦ ‖d l‖ / dist b l ^ (N + 1) :=
    fun b hb ↦ (h8 d M hM b hb).1
  obtain ⟨S₀, hS₀, M₀, hM₀⟩ := hreg
  have hS' : ∀ n : ℕ, ∃ S : ℂ → ℂ, ∃ B : ℝ, 2 ≤ n → n ≤ N →
      HasTransform g (zeroSet g) c n S ∧
        ∀ b ∈ zeroSet g, massRadius μ b ^ (n - 1) * ‖S b‖ ≤ B := by
    intro n
    by_cases h : 2 ≤ n ∧ n ≤ N
    · obtain ⟨S, hS1, B, hS2⟩ := hS n h.1 h.2
      exact ⟨S, B, fun _ _ ↦ ⟨hS1, hS2⟩⟩
    · exact ⟨0, 0, fun h1 h2 ↦ (h ⟨h1, h2⟩).elim⟩
  choose S B hS' using hS'
  set σ : ℂ → ℕ → ℂ := sigmaTop S₀ d S with hσ
  set F : ℂ → ℂ → ℂ := fun a ↦ lagrangeSum g d (σ a) a N
  have hFΛ : ∀ a ∈ zeroSet g, ∀ l ∈ zeroSet g, F a l = c l := fun a ha l hl ↦
    lagrangeSum_div_deriv_of_mem hφ hg hN1 c _ ha hl
  have hpv : ∀ a ∈ zeroSet g, ∀ z, g z ≠ 0 → ∃ U,
      HasPVSum (zeroSet g) (fun l ↦ d l / (z - l) + if l = a then 0 else d l / (l - a)) U ∧
        F a z = g z * (U - σ a 0) := fun a ha z hz ↦
    exists_hasPVSum_lagrangeSum_top hg.differentiable hfin ha hN1 (hsum a ha)
      (fun j hj ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
        rw [hσ, sigmaTop, ite_eq_right (by lia : j ≠ 0)]
        exact ((hS' (j + 1) (by lia) (by lia)).1 a ha).congr fun l _ ↦ by rw [hd, div_div]) hz
  have hFeq : ∀ b ∈ zeroSet g, ∀ z, F 0 z = F b z := by
    intro b hb z
    by_cases hz : g z = 0
    · rw [hFΛ 0 h0Λ z hz, hFΛ b hb z hz]
    rcases eq_or_ne b 0 with rfl | hb0
    · rfl
    obtain ⟨U, hU, hUa⟩ := hpv 0 h0Λ z hz
    obtain ⟨V, hV, hVb⟩ := hpv b hb z hz
    have h := (hasPVSum_sdiff_pair hfin h0Λ hb hb0 hU hV).unique (hS₀ b ⟨hb, hb0⟩)
    have h6 : σ 0 0 = 0 := by simp [hσ, sigmaTop]
    have h7 : σ b 0 = S₀ b - d 0 / b - d b / b := by simp [hσ, sigmaTop, hb0]
    rw [hUa, hVb, h6, h7, ← h]
    ring
  obtain ⟨B₁, hB₁⟩ := exists_bound_sigmaTop hg.separated h0Λ (d := d) (S₀ := S₀) (S := S) (B := B)
    hM0 hM (M₀ := M₀)
    (fun b hb ↦ by
      refine le_of_eq_of_le (congrArg _ ?_) (hM₀ b hb)
      simp only [hd]
      ring)
    (fun n h1 h2 ↦ (hS' n h1 h2).2)
  obtain ⟨K, hK, hbound⟩ := exists_norm_lagrangeSum_le hφ hg N hN1
  refine ⟨F 0, ⟨differentiable_lagrangeSum hg.differentiable _ (hsum 0 h0Λ), ?_⟩, hFΛ 0 h0Λ⟩
  rw [fockNorm_top]
  refine (iSup_ofReal_lt_top_iff _).2 ⟨K * (M + N * B₁ + C₈ * M), fun z ↦ ?_⟩
  have hz : z ∈ ⋃ b ∈ zeroSet g, cell μ (zeroSet g) b := by
    rw [(hg.exists_cell_bounds hφ).1]
    trivial
  obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 hz
  rw [hFeq b hb z]
  refine (hbound d (σ b) b hb (hsum b hb) z hzb).trans (mul_le_mul_of_nonneg_left ?_ hK)
  have h1 : ‖d b‖ / massRadius μ b ≤ M := (div_le_iff₀ (hμ.massRadius_pos b)).2 (hM b hb)
  have h2 : ∑ j ∈ Finset.range N, massRadius μ b ^ j * ‖σ b j‖ ≤ N * B₁ := by
    refine (Finset.sum_le_sum (hB₁ b hb)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact add_le_add (add_le_add h1 h2) (h8 d M hM b hb).2

end FockTraces
