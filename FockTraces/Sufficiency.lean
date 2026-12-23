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

* The function is `lagrangeSum g d d σ a N`, with `d = c/g'` and any centre `a ∈ Λ`: the functions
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

private lemma countable_zeroSet {φ : ℂ → ℝ} {μ : Measure ℂ} {g : ℂ → ℂ}
    (hφ : IsDoublingWeight φ μ) (hg : IsMultiplier φ μ g) :
    (zeroSet g).Countable := by
  refine (countable_iUnion fun n : ℕ ↦ (hg.finite_inter_ball hφ n).countable).mono fun z hz ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
  exact mem_iUnion.2 ⟨n, hz, mem_ball_zero_iff.2 hn⟩

private lemma deriv_ne_zero {φ : ℂ → ℝ} {μ : Measure ℂ} {g : ℂ → ℂ}
    (hφ : IsDoublingWeight φ μ) (hg : IsMultiplier φ μ g) {l : ℂ}
    (hl : l ∈ zeroSet g) : deriv g l ≠ 0 := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨C, R, δ, B⟩ := hg.exists_bounds hφ
  have hρ := hμ.massRadius_pos l
  have : 0 < C := zero_lt_one.trans_le B.one_le
  have h : 0 < C⁻¹ * (Real.exp (φ l) / massRadius μ l) := by positivity
  exact norm_pos_iff.1 (h.trans_le (B.le_deriv l hl))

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
  have : Countable (zeroSet g) := (countable_zeroSet hφ hg).to_subtype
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

/-- Sufficiency for `1 ≤ p < ∞`, for every `N ≥ 1` for which Lemma 8 holds. -/
theorem exists_memFock_of_transformSummable {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {p : ℝ} (hp : 1 ≤ p) {N : ℕ}
    (hN1 : 1 ≤ N) (hN : HasTailBound μ (zeroSet g) p N) {c : ℂ → ℂ}
    (hc : seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞)
    (hS : ∀ n : ℕ, 1 ≤ n → n ≤ N → TransformSummable μ g (zeroSet g) p c n) :
    ∃ f, MemFock φ μ (ENNReal.ofReal p) f ∧ ∀ l ∈ zeroSet g, f l = c l := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hfin := hg.finite_inter_ball hφ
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
  set F : ℂ → ℂ → ℂ := fun a ↦ lagrangeSum g d d (fun j ↦ S (j + 1) a) a N with hF
  have hFΛ : ∀ a ∈ zeroSet g, ∀ l ∈ zeroSet g, F a l = c l := fun a ha l hl ↦ by
    simp only [hF]
    rw [lagrangeSum_apply_zero hN1 ha hl]
    exact div_mul_cancel₀ _ (deriv_ne_zero hφ hg hl)
  have hpv : ∀ a ∈ zeroSet g, ∀ z, g z ≠ 0 →
      ∃ U, HasPVSum (zeroSet g) (fun l ↦ d l / (z - l)) U ∧ F a z = g z * U := by
    intro a ha z hz
    have h := hasPVSum_tailSeries (d := d) (a := a) (N := N) hg.differentiable hfin (hsum a ha) hz
      (Nat.zero_le N) (T := fun j ↦ S (j + 1) a) fun j hj ↦ by
        have hj' := (Finset.mem_Ico.1 hj).2
        exact ((hS' (j + 1) (by lia) (by lia)).1 a ha).congr fun l _ ↦ by rw [hd, div_div]
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, ← Finset.range_eq_Ico] at h
    refine ⟨_, h.insert_point hfin ha, ?_⟩
    simp only [hF]
    rw [lagrangeSum_eq ha hz, add_sub_assoc]
    simp_rw [mul_comm (S _ a)]
  have hFeq : ∀ a ∈ zeroSet g, ∀ b ∈ zeroSet g, ∀ z, F a z = F b z := by
    intro a ha b hb z
    by_cases hz : g z = 0
    · rw [hFΛ a ha z hz, hFΛ b hb z hz]
    · obtain ⟨U, hU, hUa⟩ := hpv a ha z hz
      obtain ⟨V, hV, hVb⟩ := hpv b hb z hz
      rw [hUa, hVb, hU.unique hV]
  obtain ⟨R, hR⟩ := hg.dense
  obtain ⟨a₀, ha₀, -⟩ := hR 0
  obtain ⟨K, hK, hbound⟩ := exists_norm_lagrangeSum_le hφ hg N hN1
  refine ⟨F a₀, ?_, hFΛ a₀ ha₀⟩
  set X : zeroSet g → ℝ≥0∞ := fun b ↦ ENNReal.ofReal K *
    (ENNReal.ofReal (‖d b‖ / massRadius μ b) +
      ∑ j ∈ Finset.range N, ENNReal.ofReal (massRadius μ b ^ j * ‖S (j + 1) b‖) +
      ENNReal.ofReal (massRadius μ b ^ N *
        ∑' l : ↥(zeroSet g \ {(b : ℂ)}), ‖d l‖ / dist (b : ℂ) l ^ (N + 1))) with hX
  refine memFock_of_cell_bounds hφ hg hp
    (differentiable_lagrangeSum hg.differentiable _ _ (hsum a₀ ha₀)) (X := X) ?_ fun b z hz ↦ ?_
  · refine tsum_rpow_const_mul_ne_top hp0.le ENNReal.ofReal_ne_top
      (tsum_rpow_add_ne_top hp (tsum_rpow_add_ne_top hp ?_ ?_) htail)
    · refine ne_of_eq_of_ne (tsum_congr fun b ↦ ?_) hdp.ne
      exact ENNReal.ofReal_rpow_of_nonneg
        (div_nonneg (norm_nonneg _) (hμ.massRadius_pos _).le) hp0.le
    · refine tsum_rpow_finset_sum_ne_top hp _ fun j hj ↦ ?_
      have hj' := Finset.mem_range.1 hj
      refine ne_of_eq_of_ne (tsum_congr fun b ↦ ?_) (hS' (j + 1) (by lia) (by lia)).2.ne
      rw [Nat.add_sub_cancel]
      have := hμ.massRadius_pos b
      exact ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le
  · have hρ := hμ.massRadius_pos b
    have h0 : ∀ j : ℕ, 0 ≤ massRadius μ b ^ j * ‖S (j + 1) b‖ := fun j ↦ by positivity
    have h1 : 0 ≤ ‖d b‖ / massRadius μ b := by positivity
    have h2 : 0 ≤ massRadius μ b ^ N *
        ∑' l : ↥(zeroSet g \ {(b : ℂ)}), ‖d l‖ / dist (b : ℂ) l ^ (N + 1) :=
      mul_nonneg (by positivity)
        (tsum_nonneg fun _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg dist_nonneg _))
    rw [hX, hFeq a₀ ha₀ b b.property z]
    dsimp only
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ h0 j,
      ← ENNReal.ofReal_add h1 (Finset.sum_nonneg fun j _ ↦ h0 j),
      ← ENNReal.ofReal_add (add_nonneg h1 (Finset.sum_nonneg fun j _ ↦ h0 j)) h2,
      ← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal
      (hbound d (fun j ↦ S (j + 1) b) b b.property (hsum b b.property) z hz)

/-- Sufficiency in Theorem 13 (its proof is omitted in the paper). -/
theorem exists_memFock_top_of_transformBounded {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) (h0 : g 0 = 0) {t : ℝ}
    (ht : IsLemma3Exponent μ t) {N : ℕ} (hN : 1 / t < N) {c : ℂ → ℂ}
    (hc : seqNorm φ ∞ (zeroSet g) c < ∞) (hreg : RegularizedBounded g (zeroSet g) c)
    (hS : ∀ n : ℕ, 2 ≤ n → n ≤ N → TransformBounded μ g (zeroSet g) c n) :
    ∃ f, MemFock φ μ ∞ f ∧ ∀ l ∈ zeroSet g, f l = c l := by
  classical
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hfin := hg.finite_inter_ball hφ
  have hN2 : 2 ≤ N := by
    have h1 : 1 < 1 / t := (one_lt_div ht.1).2 ht.2.1
    exact_mod_cast h1.trans hN
  have hN1 : 1 ≤ N := by lia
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
  set σ : ℂ → ℕ → ℂ := fun b j ↦
    if j = 0 then (if b = 0 then 0 else S₀ b - d 0 / b - d b / b) else S (j + 1) b with hσ
  set F : ℂ → ℂ → ℂ := fun a ↦ lagrangeSum g d d (σ a) a N with hF
  have hFΛ : ∀ a ∈ zeroSet g, ∀ l ∈ zeroSet g, F a l = c l := fun a ha l hl ↦ by
    simp only [hF]
    rw [lagrangeSum_apply_zero hN1 ha hl]
    exact div_mul_cancel₀ _ (deriv_ne_zero hφ hg hl)
  have hpv : ∀ a ∈ zeroSet g, ∀ z, g z ≠ 0 → ∃ U,
      HasPVSum (zeroSet g) (fun l ↦ d l / (z - l) + if l = a then 0 else d l / (l - a)) U ∧
        F a z = g z * (U - σ a 0) := by
    intro a ha z hz
    have h := hasPVSum_tailSeries (d := d) (a := a) (N := N) hg.differentiable hfin (hsum a ha) hz
      hN1 (T := fun j ↦ S (j + 1) a) fun j hj ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
        exact ((hS' (j + 1) (by lia) (by lia)).1 a ha).congr fun l _ ↦ by rw [hd, div_div]
    have h' : HasPVSum (zeroSet g \ {a})
        (fun l ↦ d l / (z - l) + if l = a then 0 else d l / (l - a))
        (tailSeries g d a N z - ∑ j ∈ Finset.Ico 1 N, (z - a) ^ j * S (j + 1) a) :=
      h.congr fun l hl ↦ by
        have hla : l ≠ a := hl.2
        simp [hla]
    refine ⟨_, h'.insert_point hfin ha, ?_⟩
    have hsplit : ∑ j ∈ Finset.range N, σ a j * (z - a) ^ j =
        σ a 0 + ∑ j ∈ Finset.Ico 1 N, (z - a) ^ j * S (j + 1) a := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by lia), pow_zero, mul_one]
      refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
      have : j ≠ 0 := by
        have := (Finset.mem_Ico.1 hj).1
        lia
      simp only [hσ, ite_eq_right this, mul_comm]
    simp only [hF]
    rw [lagrangeSum_eq ha hz, hsplit]
    simp only [↓reduceIte, add_zero]
    ring
  have hFeq : ∀ b ∈ zeroSet g, ∀ z, F 0 z = F b z := by
    intro b hb z
    by_cases hz : g z = 0
    · rw [hFΛ 0 h0Λ z hz, hFΛ b hb z hz]
    rcases eq_or_ne b 0 with rfl | hb0
    · rfl
    obtain ⟨U, hU, hUa⟩ := hpv 0 h0Λ z hz
    obtain ⟨V, hV, hVb⟩ := hpv b hb z hz
    set k : ℂ → ℂ := fun l ↦ (if l = 0 then 0 else d l / (l - 0)) -
      (if l = b then 0 else d l / (l - b)) with hk
    have hfin' : ∀ R : ℝ, ((zeroSet g \ {b}) ∩ ball 0 R).Finite := fun R ↦
      (hfin R).subset (inter_subset_inter_left _ sdiff_subset)
    have h1 : HasPVSum ((zeroSet g \ {b}) \ {0}) k (-1 * S₀ b) := by
      have h0b : HasPVSum ((zeroSet g \ {b}) \ {0})
          (fun l ↦ c l / deriv g l * (1 / (l - b) - 1 / l)) (S₀ b) := by
        rw [Set.sdiff_sdiff, singleton_union]
        exact hS₀ b ⟨hb, hb0⟩
      have hfin'' : ∀ R : ℝ, (((zeroSet g \ {b}) \ {0}) ∩ ball 0 R).Finite := fun R ↦
        (hfin' R).subset (inter_subset_inter_left _ sdiff_subset)
      have h := h0b.const_mul hfin'' (-1)
      refine h.congr fun l hl ↦ ?_
      have hl0 : l ≠ 0 := hl.2
      have hlb : l ≠ b := hl.1.2
      simp only [hk, ite_eq_right hl0, ite_eq_right hlb, hd]
      ring
    have h2 := (h1.insert_point hfin' (c := 0) ⟨h0Λ, hb0.symm⟩).insert_point hfin hb
    have h3 := hU.sub hfin hV
    have h4 : HasPVSum (zeroSet g) k (U - V) := h3.congr fun l _ ↦ by
      simp only [hk]
      ring
    have h5 := h4.unique h2
    simp only [hk, ite_true, ite_eq_right hb0, ite_eq_right hb0.symm, zero_sub, sub_zero,
      div_neg, neg_neg]
      at h5
    have h6 : σ 0 0 = 0 := by simp [hσ]
    have h7 : σ b 0 = S₀ b - d 0 / b - d b / b := by simp [hσ, hb0]
    rw [hUa, hVb, h6, h7, sub_eq_iff_eq_add.1 h5]
    ring
  obtain ⟨δ, hδ, hsep⟩ := hg.separated
  obtain ⟨K, hK, hbound⟩ := exists_norm_lagrangeSum_le hφ hg N hN1
  set B₁ : ℝ := |M₀| + M / δ + ∑ n ∈ Finset.range (N + 1), |B n|
  have hB : ∀ b ∈ zeroSet g, ∀ j ∈ Finset.range N, massRadius μ b ^ j * ‖σ b j‖ ≤ B₁ := by
    intro b hb j hj
    have hρ := hμ.massRadius_pos b
    have hsum0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), |B n| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hMδ : 0 ≤ M / δ := div_nonneg hM0 hδ.le
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [pow_zero, one_mul]
      rcases eq_or_ne b 0 with rfl | hb0
      · simp only [hσ, ite_true, norm_zero]
        positivity
      simp only [hσ, ite_true, ite_eq_right hb0]
      have h1 : ‖S₀ b - d 0 / b‖ ≤ |M₀| := by
        refine le_trans (le_of_eq ?_) ((hM₀ b ⟨hb, hb0⟩).trans (le_abs_self _))
        congr 1
        simp only [hd]
        ring
      have h2 : ‖d b / b‖ ≤ M / δ := by
        have h3 : δ * massRadius μ b ≤ ‖b‖ := by
          rw [← dist_zero_right]
          exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hδ.le).trans
            (hsep b hb 0 h0Λ hb0)
        rw [norm_div, div_le_div_iff₀ (norm_pos_iff.2 hb0) hδ]
        calc ‖d b‖ * δ ≤ M * massRadius μ b * δ := by
              gcongr
              exact hM b hb
          _ = M * (δ * massRadius μ b) := by ring
          _ ≤ M * ‖b‖ := by gcongr
      have := norm_sub_le (S₀ b - d 0 / b) (d b / b)
      linarith
    · have hj' := Finset.mem_range.1 hj
      simp only [hσ, ite_eq_right hj0]
      have h1 := (hS' (j + 1) (by lia) (by lia)).2 b hb
      rw [Nat.add_sub_cancel] at h1
      have h2 : |B (j + 1)| ≤ ∑ n ∈ Finset.range (N + 1), |B n| :=
        Finset.single_le_sum (f := fun n ↦ |B n|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.2 (by lia))
      have := le_abs_self (B (j + 1))
      have := abs_nonneg M₀
      linarith
  refine ⟨F 0, ⟨differentiable_lagrangeSum hg.differentiable _ _ (hsum 0 h0Λ), ?_⟩, hFΛ 0 h0Λ⟩
  rw [fockNorm, ite_eq_left rfl]
  refine lt_of_le_of_lt (iSup_le fun z ↦ ?_)
    (ENNReal.ofReal_lt_top (r := K * (M + N * B₁ + C₈ * M)))
  have hz : z ∈ ⋃ b ∈ zeroSet g, cell μ (zeroSet g) b := by
    rw [(hg.exists_cell_bounds hφ).1]
    trivial
  obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 hz
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hFeq b hb z]
  refine (hbound d (σ b) b hb (hsum b hb) z hzb).trans (mul_le_mul_of_nonneg_left ?_ hK)
  have h1 : ‖d b‖ / massRadius μ b ≤ M := (div_le_iff₀ (hμ.massRadius_pos b)).2 (hM b hb)
  have h2 : ∑ j ∈ Finset.range N, massRadius μ b ^ j * ‖σ b j‖ ≤ N * B₁ := by
    refine (Finset.sum_le_sum (hB b hb)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact add_le_add (add_le_add h1 h2) (h8 d M hM b hb).2

end FockTraces
