/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.DiscreteBeurling
public import FockTraces.Necessity
public import FockTraces.Sufficiency
import MarcoMassanedaOrtega.Fock

/-!
# The main theorems (Section 3)

`Λ = Z(g)` is the critical lattice of a multiplier `g` associated to `φ`.  Theorems 9–13 describe
the restrictions to `Λ` of the functions of `F^p_φ`, `1 ≤ p ≤ ∞`.

The hypothesis `0 ∈ Λ`, which the paper assumes throughout, is only needed in Theorem 13.  The
number `t` is any exponent for which the inequality of Lemma 3 holds.

## Implementation notes

* The theorems are special cases of two equivalences: (a) and the conditions for `1 ≤ n ≤ N`,
  whenever Lemma 8 holds for `N` (necessity and sufficiency); and (a) and (b), if moreover `N = 2`
  and `ρ^{p-2}` is an `A_p` weight, since then (c) follows from (a) by Theorem 15.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-! ### Principal values -/

/-- The principal value only depends on the terms of the points of `Λ`. -/
private theorem HasPVSum.congr {Λ : Set ℂ} {a a' : ℂ → ℂ} {s : ℂ} (h : HasPVSum Λ a s)
    (ha : ∀ l ∈ Λ, a l = a' l) : HasPVSum Λ a' s :=
  Tendsto.congr (fun _ ↦ finsum_mem_congr rfl fun l hl ↦ ha l hl.1) h

/-- An absolutely convergent series over a locally finite set has its sum as principal value. -/
private theorem hasPVSum_of_summable {Λ : Set ℂ} (hfin : ∀ R, (Λ ∩ ball 0 R).Finite) {a : ℂ → ℂ}
    (h : Summable fun l : Λ ↦ a l) : HasPVSum Λ a (∑' l : Λ, a l) := by
  have hF : ∀ R : ℝ, ((Subtype.val : Λ → ℂ) ⁻¹' ball 0 R).Finite := fun R ↦
    ((hfin R).preimage Subtype.val_injective.injOn).subset fun l hl ↦ ⟨l.property, hl⟩
  have hT : Tendsto (fun R ↦ (hF R).toFinset) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun R R' hR ↦ ?_) fun l ↦ ⟨‖(l : ℂ)‖ + 1, ?_⟩
    · exact Finite.toFinset_subset_toFinset.2 (preimage_mono (ball_subset_ball hR))
    · simp
  refine (h.hasSum.comp hT).congr fun R ↦ ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ (hfin R), Function.comp_apply,
    ← Finset.sum_image (g := Subtype.val) (f := a) Subtype.val_injective.injOn]
  refine Finset.sum_congr (Finset.ext fun x ↦ ?_) fun _ _ ↦ rfl
  simp [and_comm]

/-- The zeros of a multiplier, one of them removed, are locally finite. -/
private theorem finite_zeroSet_sdiff_inter_ball {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) (b : ℂ) (R : ℝ) :
    (zeroSet g \ {b} ∩ ball 0 R).Finite := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  exact (finite_inter_closedBall hμ hg.separated 0 R).subset
    (inter_subset_inter sdiff_subset ball_subset_closedBall)

/-! ### The conditions only depend on the values on `Λ` -/

private theorem HasTransform.congr {g c c' S : ℂ → ℂ} {Λ : Set ℂ} {n : ℕ}
    (h : HasTransform g Λ c n S) (hc : ∀ l ∈ Λ, c l = c' l) : HasTransform g Λ c' n S :=
  fun b hb ↦ (h b hb).congr fun l hl ↦ by rw [hc l hl.1]

private theorem TransformSummable.congr {μ : Measure ℂ} {g c c' : ℂ → ℂ} {Λ : Set ℂ} {p : ℝ}
    {n : ℕ} (h : TransformSummable μ g Λ p c n) (hc : ∀ l ∈ Λ, c l = c' l) :
    TransformSummable μ g Λ p c' n := by
  obtain ⟨S, hS, hs⟩ := h
  exact ⟨S, hS.congr hc, hs⟩

private theorem TransformBounded.congr {μ : Measure ℂ} {g c c' : ℂ → ℂ} {Λ : Set ℂ} {n : ℕ}
    (h : TransformBounded μ g Λ c n) (hc : ∀ l ∈ Λ, c l = c' l) : TransformBounded μ g Λ c' n := by
  obtain ⟨S, hS, hs⟩ := h
  exact ⟨S, hS.congr hc, hs⟩

private theorem RegularizedBounded.congr {g c c' : ℂ → ℂ} {Λ : Set ℂ}
    (h : RegularizedBounded g Λ c) (h0 : (0 : ℂ) ∈ Λ) (hc : ∀ l ∈ Λ, c l = c' l) :
    RegularizedBounded g Λ c' := by
  obtain ⟨S, hS, M, hM⟩ := h
  refine ⟨S, fun b hb ↦ (hS b hb).congr fun l hl ↦ by rw [hc l hl.1], M, fun b hb ↦ ?_⟩
  rw [← hc 0 h0]
  exact hM b hb

/-! ### The general forms of the equivalences -/

/-- A series of nonnegative numbers is finite in `ℝ≥0∞` if and only if it converges. -/
theorem tsum_ofReal_lt_top_iff {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑' i, ENNReal.ofReal (f i) < ∞ ↔ Summable f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.tsum_ofReal_lt_top⟩
  exact (ENNReal.summable_toReal h.ne).congr fun i ↦ ENNReal.toReal_ofReal (hf i)

/-- Necessity and sufficiency together, for every `N ≥ 1` for which Lemma 8 holds. -/
private theorem exists_memFock_iff {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (hN1 : 1 ≤ N)
    (hN : HasTailBound μ (zeroSet g) p N) (c : ℂ → ℂ) :
    (∃ f, MemFock φ μ (ENNReal.ofReal p) f ∧ ∀ l ∈ zeroSet g, f l = c l) ↔
      seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞ ∧
        ∀ n : ℕ, 1 ≤ n → n ≤ N → TransformSummable μ g (zeroSet g) p c n := by
  constructor
  · rintro ⟨f, hf, hfc⟩
    refine ⟨?_, fun n hn hnN ↦
      (transformSummable_of_hasTailBound hφ hg hp hN hf hn hnN).congr hfc⟩
    rw [← seqNorm_congr hfc]
    exact seqNorm_lt_top_of_memFock hφ (ENNReal.one_le_ofReal.2 hp) hg.separated hf
  · rintro ⟨hc, hS⟩
    exact exists_memFock_of_transformSummable hφ hg hp hN1 hN hc hS

/-- The case `N = 2`: conditions (a), (b) and (c). -/
private theorem exists_memFock_iff_two {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {p : ℝ} (hp : 1 ≤ p)
    (hN : HasTailBound μ (zeroSet g) p 2) (c : ℂ → ℂ) :
    (∃ f, MemFock φ μ (ENNReal.ofReal p) f ∧ ∀ l ∈ zeroSet g, f l = c l) ↔
      seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞ ∧
        TransformSummable μ g (zeroSet g) p c 1 ∧ TransformSummable μ g (zeroSet g) p c 2 := by
  rw [exists_memFock_iff hφ hg hp one_le_two hN]
  refine and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨h 1 le_rfl one_le_two, h 2 one_le_two le_rfl⟩, fun h n hn hn2 ↦ ?_⟩
  obtain rfl | rfl : n = 1 ∨ n = 2 := by lia
  exacts [h.1, h.2]

/-- Condition (c) follows from condition (a) if `ρ^{p-2}` is an `A_p` weight (Theorem 15). -/
private theorem transformSummable_two {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {p : ℝ} (hp : 1 < p)
    (hA : IsMuckenhoupt p fun z ↦ massRadius μ z ^ (p - 2)) {c : ℂ → ℂ}
    (hc : seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞) :
    TransformSummable μ g (zeroSet g) p c 2 := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨C, H⟩ := theorem15 hμ hg.separated hp hA
  have hd := (seqNorm_lt_top_iff hφ hg hp.le c).1 hc
  obtain ⟨h1, h2⟩ := H (fun l ↦ c l / deriv g l) hd
  have e : ∀ b l : ℂ, c l / deriv g l / (b - l) ^ 2 = c l / (deriv g l * (l - b) ^ 2) :=
    fun b l ↦ by rw [div_div, sub_sq_comm]
  simp only [e] at h1 h2
  refine ⟨fun b ↦ ∑' l : ↥(zeroSet g \ {b}), c l / (deriv g l * ((l : ℂ) - b) ^ 2),
    fun b hb ↦ hasPVSum_of_summable (finite_zeroSet_sdiff_inter_ball hφ hg b) (h1 b hb).of_norm, ?_⟩
  simp only [Nat.add_one_sub_one, pow_one]
  exact h2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hd)

/-- Conditions (a) and (b) suffice if `ρ^{p-2}` is an `A_p` weight. -/
private theorem exists_memFock_iff_muckenhoupt {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {p : ℝ} (hp : 1 < p)
    (hN : HasTailBound μ (zeroSet g) p 2)
    (hA : IsMuckenhoupt p fun z ↦ massRadius μ z ^ (p - 2)) (c : ℂ → ℂ) :
    (∃ f, MemFock φ μ (ENNReal.ofReal p) f ∧ ∀ l ∈ zeroSet g, f l = c l) ↔
      seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞ ∧
        TransformSummable μ g (zeroSet g) p c 1 := by
  rw [exists_memFock_iff_two hφ hg hp.le hN]
  exact and_congr_right fun hc ↦
    and_iff_left (transformSummable_two hφ hg hp hA hc)

/-- For `p = 1` and absolutely convergent inner series the principal values are the sums. -/
private theorem transformSummable_one_iff {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {c : ℂ → ℂ} {n : ℕ}
    (hs : ∀ b ∈ zeroSet g,
      Summable fun l : ↥(zeroSet g \ {b}) ↦ ‖c l / (deriv g l * ((l : ℂ) - b) ^ n)‖) :
    TransformSummable μ g (zeroSet g) 1 c n ↔
      Summable fun b : zeroSet g ↦ massRadius μ b ^ (n - 1) *
        ‖∑' l : ↥(zeroSet g \ {(b : ℂ)}), c l / (deriv g l * ((l : ℂ) - b) ^ n)‖ := by
  have hpv : HasTransform g (zeroSet g) c n fun b ↦
      ∑' l : ↥(zeroSet g \ {b}), c l / (deriv g l * ((l : ℂ) - b) ^ n) :=
    fun b hb ↦ hasPVSum_of_summable (finite_zeroSet_sdiff_inter_ball hφ hg b) (hs b hb).of_norm
  have h0 : ∀ (b : ℂ) (x : ℂ), 0 ≤ massRadius μ b ^ (n - 1) * ‖x‖ := fun b x ↦
    mul_nonneg (pow_nonneg (massRadius_nonneg μ b) _) (norm_nonneg x)
  constructor
  · rintro ⟨S, hS, h⟩
    simp only [Real.rpow_one] at h
    rw [tsum_ofReal_lt_top_iff fun b : zeroSet g ↦ h0 b (S b)] at h
    refine h.congr fun b ↦ ?_
    rw [tendsto_nhds_unique (hS b b.property) (hpv b b.property)]
  · intro h
    refine ⟨_, hpv, ?_⟩
    simp only [Real.rpow_one]
    exact (tsum_ofReal_lt_top_iff fun b : zeroSet g ↦ h0 b _).2 h

/-! ### Theorems 9–13 -/

/-- **Theorem 9.** There is `f ∈ F²_φ` with `f|Λ = c` if and only if
(i) `∑ |c_λ|² e^{-2φ(λ)} < ∞` and (ii) `∑_{λ'} |p.v. ∑_{λ ≠ λ'} c_λ/(g'(λ)(λ - λ'))|² < ∞`. -/
theorem theorem9 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) (c : ℂ → ℂ) :
    (∃ f, MemFock φ μ 2 f ∧ ∀ l ∈ zeroSet g, f l = c l) ↔
      seqNorm φ 2 (zeroSet g) c < ∞ ∧ TransformSummable μ g (zeroSet g) 2 c 1 := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have h := exists_memFock_iff_muckenhoupt hφ hg one_lt_two
    (lemma8_i hμ hg.separated one_le_two le_rfl) (isMuckenhoupt_two μ) c
  rwa [ENNReal.ofReal_ofNat] at h

/-- The inner series of Theorem 10 converge absolutely under condition (i). -/
theorem summable_transform_one {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {c : ℂ → ℂ} (hc : seqNorm φ 1 (zeroSet g) c < ∞) {b : ℂ}
    (hb : b ∈ zeroSet g) {n : ℕ} (hn : 1 ≤ n) :
    Summable fun l : ↥(zeroSet g \ {b}) ↦ ‖c l / (deriv g l * ((l : ℂ) - b) ^ n)‖ := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨δ, hδ, hsep⟩ := hg.separated
  have hd := (seqNorm_lt_top_iff hφ hg le_rfl c).1 (by rwa [ENNReal.ofReal_one])
  simp only [Real.rpow_one] at hd
  rw [tsum_ofReal_lt_top_iff fun l : zeroSet g ↦
    div_nonneg (norm_nonneg _) (massRadius_nonneg μ l)] at hd
  have hinj : Function.Injective fun l : ↥(zeroSet g \ {b}) ↦ (⟨l, l.property.1⟩ : zeroSet g) :=
    fun x y h ↦ Subtype.ext (congrArg (fun z : zeroSet g ↦ (z : ℂ)) h)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
    ((hd.comp_injective hinj).mul_right (δ⁻¹ * ((δ * massRadius μ b) ^ (n - 1))⁻¹))
  have hρl := hμ.massRadius_pos l
  have hρb := hμ.massRadius_pos b
  have h := hsep l l.property.1 b hb l.property.2
  have h1 : δ * massRadius μ l ≤ ‖(l : ℂ) - b‖ := by
    rw [← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hδ.le).trans h
  have h2 : δ * massRadius μ b ≤ ‖(l : ℂ) - b‖ := by
    rw [← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le).trans h
  set D := ‖(l : ℂ) - b‖
  have hD : 0 < D := (mul_pos hδ hρb).trans_le h2
  have e : ‖c l / (deriv g l * ((l : ℂ) - b) ^ n)‖ =
      ‖c l / deriv g l‖ / massRadius μ l * (massRadius μ l / D ^ n) := by
    rw [← div_div, norm_div, norm_pow, div_mul_div_cancel₀ hρl.ne']
  rw [e, Function.comp_apply]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (norm_nonneg _) hρl.le)
  have h3 : massRadius μ l ≤ δ⁻¹ * D := by
    rw [inv_mul_eq_div, le_div_iff₀ hδ, mul_comm]
    exact h1
  have h4 : D / D ^ n = (D ^ (n - 1))⁻¹ := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    rw [div_mul_cancel_right₀ hD.ne']
  calc massRadius μ l / D ^ n ≤ δ⁻¹ * D / D ^ n := by gcongr
    _ = δ⁻¹ * (D ^ (n - 1))⁻¹ := by rw [mul_div_assoc, h4]
    _ ≤ δ⁻¹ * ((δ * massRadius μ b) ^ (n - 1))⁻¹ := by gcongr

/-- **Theorem 10.** There is `f ∈ F¹_φ` with `f|Λ = c` if and only if
(i) `∑ |c_λ| e^{-φ(λ)} < ∞`, (ii) `∑_{λ'} |∑_{λ ≠ λ'} c_λ/(g'(λ)(λ - λ'))| < ∞` and
(iii) `∑_{λ'} |ρ(λ') ∑_{λ ≠ λ'} c_λ/(g'(λ)(λ - λ')²)| < ∞`.  By (i) the inner series converge
absolutely: `summable_transform_one`. -/
theorem theorem10 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) (c : ℂ → ℂ) :
    (∃ f, MemFock φ μ 1 f ∧ ∀ l ∈ zeroSet g, f l = c l) ↔
      seqNorm φ 1 (zeroSet g) c < ∞ ∧
      Summable (fun b : zeroSet g ↦
        ‖∑' l : ↥(zeroSet g \ {(b : ℂ)}), c l / (deriv g l * ((l : ℂ) - b))‖) ∧
      Summable (fun b : zeroSet g ↦
        ‖(massRadius μ b : ℂ) *
          ∑' l : ↥(zeroSet g \ {(b : ℂ)}), c l / (deriv g l * ((l : ℂ) - b) ^ 2)‖) := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have h := exists_memFock_iff_two hφ hg le_rfl
    (lemma8_i hμ hg.separated le_rfl one_le_two) c
  rw [ENNReal.ofReal_one] at h
  rw [h]
  refine and_congr_right fun hc ↦ ?_
  have hs : ∀ n : ℕ, 1 ≤ n → ∀ b ∈ zeroSet g,
      Summable fun l : ↥(zeroSet g \ {b}) ↦ ‖c l / (deriv g l * ((l : ℂ) - b) ^ n)‖ :=
    fun n hn b hb ↦ summable_transform_one hφ hg hc hb hn
  rw [transformSummable_one_iff hφ hg (hs 1 le_rfl),
    transformSummable_one_iff hφ hg (hs 2 one_le_two)]
  simp only [Nat.sub_self, pow_zero, one_mul, pow_one, Nat.add_one_sub_one, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (massRadius_nonneg μ _)]

/-- **Theorem 11(i).** Let `1 < p < 2` and let `ρ^{p-2}` be an `A_p` weight.  There is `f ∈ F^p_φ`
with `f|Λ = c` if and only if (a) `∑ |c_λ|^p e^{-pφ(λ)} < ∞` and
(b) `∑_{λ'} |p.v. ∑_{λ ≠ λ'} c_λ/(g'(λ)(λ - λ'))|^p < ∞`. -/
theorem theorem11_i {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hA : IsMuckenhoupt p fun z ↦ massRadius μ z ^ (p - 2)) (c : ℂ → ℂ) :
    (∃ f, MemFock φ μ (ENNReal.ofReal p) f ∧ ∀ l ∈ zeroSet g, f l = c l) ↔
      seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞ ∧
        TransformSummable μ g (zeroSet g) p c 1 := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  exact exists_memFock_iff_muckenhoupt hφ hg hp1
    (lemma8_i hμ hg.separated hp1.le hp2.le) hA c

/-- **Theorem 11(ii).** Let `1 < p < 2`.  There is `f ∈ F^p_φ` with `f|Λ = c` if and only if (a),
(b) and (c) `∑_{λ'} |ρ(λ') p.v. ∑_{λ ≠ λ'} c_λ/(g'(λ)(λ - λ')²)|^p < ∞`.  The paper states it when
`ρ^{p-2}` is not an `A_p` weight; this hypothesis is not needed. -/
theorem theorem11_ii {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (c : ℂ → ℂ) :
    (∃ f, MemFock φ μ (ENNReal.ofReal p) f ∧ ∀ l ∈ zeroSet g, f l = c l) ↔
      seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞ ∧
        TransformSummable μ g (zeroSet g) p c 1 ∧ TransformSummable μ g (zeroSet g) p c 2 := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  exact exists_memFock_iff_two hφ hg hp1.le (lemma8_i hμ hg.separated hp1.le hp2.le) c

/-- **Theorem 12(i).** Let `2 < p < ∞`, let the inequality of Lemma 3 hold with some `t > 1/2`, and
let `ρ^{p-2}` be an `A_p` weight.  There is `f ∈ F^p_φ` with `f|Λ = c` if and only if (a) and (b)
hold.  (The hypothesis `t > 1/2` is the one of the paper; it could be removed.) -/
theorem theorem12_i {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {p t : ℝ} (hp : 2 < p) (ht : IsLemma3Exponent μ t) (ht2 : 1 / 2 < t)
    (hA : IsMuckenhoupt p fun z ↦ massRadius μ z ^ (p - 2)) (c : ℂ → ℂ) :
    (∃ f, MemFock φ μ (ENNReal.ofReal p) f ∧ ∀ l ∈ zeroSet g, f l = c l) ↔
      seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞ ∧
        TransformSummable μ g (zeroSet g) p c 1 := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hN : HasTailBound μ (zeroSet g) p 2 := by
    refine lemma8_ii hμ ht hg.separated (by linarith) ?_
    rw [div_lt_iff₀ ht.1, Nat.cast_ofNat]
    linarith
  exact exists_memFock_iff_muckenhoupt hφ hg (by linarith) hN hA c

/-- **Theorem 12(ii).** Let `2 < p < ∞` and let the inequality of Lemma 3 hold with some `t > 1/2`.
There is `f ∈ F^p_φ` with `f|Λ = c` if and only if (a), (b) and (c) hold.  The paper states it when
`ρ^{p-2}` is not an `A_p` weight; this hypothesis is not needed. -/
theorem theorem12_ii {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {p t : ℝ} (hp : 2 < p) (ht : IsLemma3Exponent μ t) (ht2 : 1 / 2 < t)
    (c : ℂ → ℂ) :
    (∃ f, MemFock φ μ (ENNReal.ofReal p) f ∧ ∀ l ∈ zeroSet g, f l = c l) ↔
      seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞ ∧
        TransformSummable μ g (zeroSet g) p c 1 ∧ TransformSummable μ g (zeroSet g) p c 2 := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hN : HasTailBound μ (zeroSet g) p 2 := by
    refine lemma8_ii hμ ht hg.separated (by linarith) ?_
    rw [div_lt_iff₀ ht.1, Nat.cast_ofNat]
    linarith
  exact exists_memFock_iff_two hφ hg (by linarith) hN c

/-- **Theorem 12(iii).** Let `2 < p < ∞`.  There is `f ∈ F^p_φ` with `f|Λ = c` if and only if (a)
holds and (b') there is an integer `N > 1/t` such that, for `1 ≤ n ≤ N`,
`∑_{λ'} |ρ(λ')^{n-1} p.v. ∑_{λ ≠ λ'} c_λ/(g'(λ)(λ - λ')^n)|^p < ∞`.  The paper states it for
`t ≤ 1/2`; this hypothesis is not needed. -/
theorem theorem12_iii {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {p t : ℝ} (hp : 2 < p) (ht : IsLemma3Exponent μ t) (c : ℂ → ℂ) :
    (∃ f, MemFock φ μ (ENNReal.ofReal p) f ∧ ∀ l ∈ zeroSet g, f l = c l) ↔
      seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞ ∧
        ∃ N : ℕ, 1 / t < N ∧ ∀ n : ℕ, 1 ≤ n → n ≤ N →
          TransformSummable μ g (zeroSet g) p c n := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hp1 : 1 ≤ p := by linarith
  have key : ∀ N : ℕ, 1 / t < N →
      ((∃ f, MemFock φ μ (ENNReal.ofReal p) f ∧ ∀ l ∈ zeroSet g, f l = c l) ↔
        seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞ ∧
          ∀ n : ℕ, 1 ≤ n → n ≤ N → TransformSummable μ g (zeroSet g) p c n) := by
    intro N hN
    have hN0 : (0 : ℝ) < N := (one_div_pos.2 ht.1).trans hN
    exact exists_memFock_iff hφ hg hp1 (Nat.cast_pos.1 hN0)
      (lemma8_ii hμ ht hg.separated hp1 hN) c
  constructor
  · intro h
    have hN : 1 / t < ((⌊1 / t⌋₊ + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add_one]
      exact Nat.lt_floor_add_one _
    obtain ⟨hc, hS⟩ := (key _ hN).1 h
    exact ⟨hc, _, hN, hS⟩
  · rintro ⟨hc, N, hN, hS⟩
    exact (key N hN).2 ⟨hc, hS⟩

/-- The necessary conditions of Theorems 9–12 hold for every `n ≥ 1` and `1 ≤ p < ∞`. -/
theorem transformSummable_of_memFock {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : MemFock φ μ (ENNReal.ofReal p) f) {n : ℕ} (hn : 1 ≤ n) :
    TransformSummable μ g (zeroSet g) p f n := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨t, ht⟩ := exists_isLemma3Exponent Cd
  set N := max (⌊1 / t⌋₊ + 1) n
  have hN : 1 / t < (N : ℝ) := by
    refine (Nat.lt_floor_add_one _).trans_le ?_
    exact_mod_cast le_max_left (⌊1 / t⌋₊ + 1) n
  exact transformSummable_of_hasTailBound hφ hg hp
    (lemma8_ii hμ (ht μ hμ) hg.separated hp hN) hf hn (le_max_right _ _)

/-- **Theorem 13.** Let `0 ∈ Λ`.  There is `f ∈ F^∞_φ` with `f|Λ = c` if and only if
(i) `sup |c_λ| e^{-φ(λ)} < ∞`,
(ii) `sup_{λ' ≠ 0} |-c₀/(g'(0)λ') + p.v. ∑_{λ ≠ 0, λ'} (c_λ/g'(λ)) (1/(λ - λ') - 1/λ)| < ∞`, and
(iii) there is an integer `N > 1/t` such that, for `2 ≤ n ≤ N`,
`sup_{λ'} |ρ(λ')^{n-1} p.v. ∑_{λ ≠ λ'} c_λ/(g'(λ)(λ - λ')^n)| < ∞`. -/
theorem theorem13 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) (h0 : g 0 = 0) {t : ℝ} (ht : IsLemma3Exponent μ t) (c : ℂ → ℂ) :
    (∃ f, MemFock φ μ ∞ f ∧ ∀ l ∈ zeroSet g, f l = c l) ↔
      seqNorm φ ∞ (zeroSet g) c < ∞ ∧ RegularizedBounded g (zeroSet g) c ∧
        ∃ N : ℕ, 1 / t < N ∧ ∀ n : ℕ, 2 ≤ n → n ≤ N →
          TransformBounded μ g (zeroSet g) c n := by
  have h0' : (0 : ℂ) ∈ zeroSet g := h0
  constructor
  · rintro ⟨f, hf, hfc⟩
    refine ⟨?_, (regularizedBounded_of_memFock hφ hg h0 hf).congr h0' hfc,
      ⌊1 / t⌋₊ + 1, ?_, fun n hn _ ↦ (transformBounded_of_memFock hφ hg hf hn).congr hfc⟩
    · rw [← seqNorm_congr hfc]
      exact seqNorm_lt_top_of_memFock hφ le_top hg.separated hf
    · rw [Nat.cast_add_one]
      exact Nat.lt_floor_add_one _
  · rintro ⟨hc, hreg, N, hN, hS⟩
    exact exists_memFock_top_of_transformBounded hφ hg h0 ht hN hc hreg hS

end FockTraces
