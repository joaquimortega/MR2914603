/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Potentials
public import FockTraces.Representation.PrincipalValue
public import FockTraces.Representation.Series
public import TauCeti.Analysis.MeanInequalities

/-!
# The regularized Lagrange interpolation series (Section 6)

Common tools of the necessity and of the sufficiency.  For every centre `a ∈ Λ`, the entire function
`f_a(z) = d_a g(z)/(z - a) + g(z) ∑_{λ ≠ a} d_λ (z - a)^N/((λ - a)^N (z - λ))
  - g(z) ∑_{j < N} σ_j (z - a)^j`,
we give its values on `Λ`, its relation with the principal value `p.v. ∑_λ d_λ/(z - λ)` (by the
identity (13) of the paper, `one_div_sub_add_sum_pow_div`), and its bound on the cell of `a`.

It also has the facts on `ℓ^p` families, on the sum of Lemma 8 and on principal values that both
directions use.

## Implementation notes

* The coefficients `σ_j` are arbitrary.  In the applications `σ_j` is
  `p.v. ∑_{λ ≠ a} d_λ/(λ - a)^{j+1}` whenever that principal value exists, so that one function
  serves `p < ∞` and `p = ∞`.
* The bound on the cell of `a` also covers the point `a` itself, so no null set has to be removed.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-! ## `ℓ^p` families -/

section Lp

variable {ι κ : Type*} {p : ℝ}

private lemma tsum_rpow_add_ne_top {X Y : ι → ℝ≥0∞} (hp : 1 ≤ p) (hX : ∑' i, X i ^ p ≠ ∞)
    (hY : ∑' i, Y i ^ p ≠ ∞) : ∑' i, (X i + Y i) ^ p ≠ ∞ := by
  have hp0 : 0 < 1 / p := one_div_pos.2 (zero_lt_one.trans_le hp)
  refine ((ENNReal.rpow_lt_top_iff_of_pos hp0).1 ((ENNReal.Lp_add_le_tsum X Y hp).trans_lt
    (ENNReal.add_lt_top.2 ⟨?_, ?_⟩))).ne
  exacts [(ENNReal.rpow_lt_top_iff_of_pos hp0).2 hX.lt_top,
    (ENNReal.rpow_lt_top_iff_of_pos hp0).2 hY.lt_top]

private lemma tsum_rpow_finset_sum_ne_top (hp : 1 ≤ p) (J : Finset κ) {W : κ → ι → ℝ≥0∞}
    (h : ∀ j ∈ J, ∑' i, W j i ^ p ≠ ∞) : ∑' i, (∑ j ∈ J, W j i) ^ p ≠ ∞ := by
  induction J using Finset.cons_induction with
  | empty => simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hp)]
  | cons j J hj ih =>
    simp only [Finset.sum_cons]
    exact tsum_rpow_add_ne_top hp (h j (Finset.mem_cons_self _ _))
      (ih fun k hk ↦ h k (Finset.mem_cons_of_mem hk))

/-- If finitely many nonnegative families `u j`, and `v`, `w`, are in `ℓ^p`, `1 ≤ p`, then so is
`K (∑_j u j + v + w)`. -/
lemma tsum_ofReal_mul_sum_add_rpow_ne_top (hp : 1 ≤ p) (J : Finset κ) (K : ℝ) {u : κ → ι → ℝ}
    {v w : ι → ℝ} (hu0 : ∀ j i, 0 ≤ u j i) (hv0 : ∀ i, 0 ≤ v i) (hw0 : ∀ i, 0 ≤ w i)
    (hu : ∀ j ∈ J, ∑' i, ENNReal.ofReal (u j i) ^ p ≠ ∞)
    (hv : ∑' i, ENNReal.ofReal (v i) ^ p ≠ ∞) (hw : ∑' i, ENNReal.ofReal (w i) ^ p ≠ ∞) :
    ∑' i, ENNReal.ofReal (K * (∑ j ∈ J, u j i + v i + w i)) ^ p ≠ ∞ := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have e : ∀ i, ENNReal.ofReal (K * (∑ j ∈ J, u j i + v i + w i)) = ENNReal.ofReal K *
      (∑ j ∈ J, ENNReal.ofReal (u j i) + ENNReal.ofReal (v i) + ENNReal.ofReal (w i)) := by
    intro i
    have h := Finset.sum_nonneg fun j (_ : j ∈ J) ↦ hu0 j i
    rw [ENNReal.ofReal_mul' (add_nonneg (add_nonneg h (hv0 i)) (hw0 i)),
      ENNReal.ofReal_add (add_nonneg h (hv0 i)) (hw0 i), ENNReal.ofReal_add h (hv0 i),
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hu0 j i]
  simp_rw [e, ENNReal.mul_rpow_of_nonneg _ _ hp0]
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofReal_ne_top)
    (tsum_rpow_add_ne_top hp
      (tsum_rpow_add_ne_top hp (tsum_rpow_finset_sum_ne_top hp J hu) hv) hw)

end Lp

/-! ## Data on `Λ` -/

/-- Lemma 8 for data in `ℓ^p(ρ⁻¹)`: the series converge and their sums are in `ℓ^p(ρ^{pN})`. -/
lemma HasTailBound.summable {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ}
    {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (hN : HasTailBound μ Λ p N) {d : ℂ → ℂ}
    (hd : ∑' l : Λ, ENNReal.ofReal ((‖d l‖ / massRadius μ l) ^ p) ≠ ∞) :
    (∀ b ∈ Λ, Summable fun l : ↥(Λ \ {b}) ↦ ‖d l‖ / dist b l ^ (N + 1)) ∧
      ∑' b : Λ, ENNReal.ofReal (massRadius μ b ^ N *
        ∑' l : ↥(Λ \ {(b : ℂ)}), ‖d l‖ / dist (b : ℂ) l ^ (N + 1)) ^ p ≠ ∞ := by
  obtain ⟨C, hC⟩ := hN
  have htop := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hd) (hC d)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hnn : ∀ b : ℂ, ∀ l : ↥(Λ \ {b}), 0 ≤ ‖d l‖ / dist b l ^ (N + 1) := fun b l ↦
    div_nonneg (norm_nonneg _) (pow_nonneg dist_nonneg _)
  have hsum : ∀ b ∈ Λ, Summable fun l : ↥(Λ \ {b}) ↦ ‖d l‖ / dist b l ^ (N + 1) := by
    intro b hb
    have h1 := _root_.ne_top_of_tsum_ne_top htop ⟨b, hb⟩
    have h2 : ∑' l : ↥(Λ \ {b}), ENNReal.ofReal (‖d l‖ / dist b l ^ (N + 1)) ≠ ∞ := by
      intro h
      apply h1
      rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (pow_pos (hμ.massRadius_pos b) _)).ne',
        ENNReal.top_rpow_of_pos hp0]
    exact (tsum_ofReal_lt_top_iff (hnn b)).1 h2.lt_top
  refine ⟨hsum, ne_of_eq_of_ne (tsum_congr fun b ↦ ?_) htop⟩
  rw [ENNReal.ofReal_mul (pow_nonneg (hμ.massRadius_pos _).le _),
    ENNReal.ofReal_tsum_of_nonneg (hnn b) (hsum b b.property)]

/-- If `|d_λ| ≤ M ρ(λ)` on a `ρ`-separated set containing `0`, then `d_λ/λ` is bounded on
`Λ \ {0}`. -/
lemma exists_norm_div_self_le {μ : Measure ℂ} {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ)
    (h0 : (0 : ℂ) ∈ Λ) {d : ℂ → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l ∈ Λ, ‖d l‖ ≤ M * massRadius μ l) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ b ∈ Λ, b ≠ 0 → ‖d b / b‖ ≤ B := by
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  refine ⟨M / δ, div_nonneg hM0 hδ.le, fun b hb hb0 ↦ ?_⟩
  have h : δ * massRadius μ b ≤ ‖b‖ := by
    rw [← dist_zero_right]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hδ.le).trans (hsep b hb 0 h0 hb0)
  rw [norm_div, div_le_div_iff₀ (norm_pos_iff.2 hb0) hδ]
  calc ‖d b‖ * δ ≤ M * massRadius μ b * δ := by
        gcongr
        exact hM b hb
    _ = M * (δ * massRadius μ b) := by ring
    _ ≤ M * ‖b‖ := by gcongr

/-- The principal values of `∑ d_λ (1/(z - λ) + 1/(λ - a))`, `λ ≠ a`, at the centres `a = 0` and
`a = b` give that of the regularized series `∑_{λ ≠ 0, b} d_λ (1/(λ - b) - 1/λ)`. -/
lemma hasPVSum_sdiff_pair {Λ : Set ℂ} (hfin : ∀ R : ℝ, (Λ ∩ ball 0 R).Finite) {d : ℂ → ℂ}
    {z b U V : ℂ} (h0 : (0 : ℂ) ∈ Λ) (hb : b ∈ Λ) (hb0 : b ≠ 0)
    (hU : HasPVSum Λ (fun l ↦ d l / (z - l) + if l = 0 then 0 else d l / (l - 0)) U)
    (hV : HasPVSum Λ (fun l ↦ d l / (z - l) + if l = b then 0 else d l / (l - b)) V) :
    HasPVSum (Λ \ {b, 0}) (fun l ↦ d l * (1 / (l - b) - 1 / l))
      (V - U + d 0 / b + d b / b) := by
  have hfin' : ∀ R : ℝ, ((Λ \ {b}) ∩ ball 0 R).Finite := fun R ↦
    (hfin R).subset (inter_subset_inter_left _ sdiff_subset)
  have h := ((hU.sub hfin hV).erase_point hfin hb).erase_point hfin' (c := 0) ⟨h0, hb0.symm⟩
  rw [Set.sdiff_sdiff, singleton_union] at h
  have h' := h.const_mul (fun R ↦ (hfin R).subset (inter_subset_inter_left _ sdiff_subset)) (-1)
  have e : V - U + d 0 / b + d b / b = -1 *
      (U - V - (d b / (z - b) + (if b = 0 then 0 else d b / (b - 0)) -
          (d b / (z - b) + if b = b then 0 else d b / (b - b))) -
        (d 0 / (z - 0) + (if (0 : ℂ) = 0 then 0 else d 0 / (0 - 0)) -
          (d 0 / (z - 0) + if 0 = b then 0 else d 0 / (0 - b)))) := by
    simp only [ite_true, ite_eq_right hb0, ite_eq_right hb0.symm, sub_zero, zero_sub, div_neg]
    ring
  rw [e]
  refine h'.congr fun l hl ↦ ?_
  have hlb : l ≠ b := fun h ↦ hl.2 (Or.inl h)
  have hl0 : l ≠ 0 := fun h ↦ hl.2 (Or.inr h)
  simp only [ite_eq_right hl0, ite_eq_right hlb, sub_zero]
  ring

/-! ## The series with centre `a` -/

/-- The entire function
`d_a g(z)/(z - a) + g(z) ∑_{λ ≠ a} d_λ (z - a)^N/((λ - a)^N (z - λ)) - g(z) ∑_{j<N} σ_j (z-a)^j`,
where `Λ = Z(g)`. -/
def lagrangeSum (g d : ℂ → ℂ) (σ : ℕ → ℂ) (a : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  d a * dslope g a z + ∑' l : ↥(zeroSet g \ {a}), d l * ((z - a) / (l - a)) ^ N * dslope g l z -
    g z * ∑ j ∈ Finset.range N, σ j * (z - a) ^ j

/-- The absolutely convergent part `∑_{λ ≠ a} d_λ (z - a)^N/((λ - a)^N (z - λ))`. -/
def tailSeries (g d : ℂ → ℂ) (a : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑' l : ↥(zeroSet g \ {a}), d l * (z - a) ^ N / ((l - a) ^ N * (z - l))

section Series

variable {g d : ℂ → ℂ} {a : ℂ} {N : ℕ}

/-- `|g(z)/(z - λ)| ≲ 1/|λ - a|` on compact sets, so the terms of the series are dominated by
`|d_λ|/|λ - a|^{N+1}`. -/
private lemma exists_norm_term_le (hg : Differentiable ℂ g) (a : ℂ) (N : ℕ) (R : ℝ) :
    ∃ K : ℝ, ∀ z : ℂ, ‖z‖ ≤ R → ∀ l ∈ zeroSet g \ {a},
      ‖d l * ((z - a) / (l - a)) ^ N * dslope g l z‖ ≤ K * (‖d l‖ / dist a l ^ (N + 1)) := by
  obtain ⟨K, hK⟩ := exists_norm_dslope_le hg (|R| + 1)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) |R|).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  refine ⟨(|R| + ‖a‖) ^ N * ((|R| + ‖a‖) * K + M), fun z hz l hl ↦ ?_⟩
  have hla : 0 < ‖l - a‖ := norm_sub_pos_iff.2 hl.2
  have hzR : ‖z‖ ≤ |R| := hz.trans (le_abs_self _)
  have hza : ‖z - a‖ ≤ |R| + ‖a‖ := (norm_sub_le _ _).trans (add_le_add_left hzR _)
  have hD : ‖dslope g l z‖ ≤ K :=
    hK l hl.1 z (mem_ball_zero_iff.2 (hzR.trans_lt (lt_add_one _)))
  have hDl : ‖dslope g l z‖ ≤ ((|R| + ‖a‖) * K + M) / ‖l - a‖ := by
    have e : (l - a) * dslope g l z = (z - a) * dslope g l z - g z := by
      have h := sub_smul_dslope g l z
      rw [show g l = 0 from hl.1, sub_zero, smul_eq_mul] at h
      linear_combination -h
    rw [le_div_iff₀' hla, ← norm_mul, e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hM z (mem_closedBall_zero_iff.2 hzR)))
    rw [norm_mul]
    exact mul_le_mul hza hD (norm_nonneg _) (by positivity)
  rw [norm_mul, norm_mul, norm_pow, norm_div, dist_comm, dist_eq_norm]
  calc ‖d l‖ * (‖z - a‖ / ‖l - a‖) ^ N * ‖dslope g l z‖
      ≤ ‖d l‖ * ((|R| + ‖a‖) / ‖l - a‖) ^ N * (((|R| + ‖a‖) * K + M) / ‖l - a‖) := by
        gcongr
    _ = _ := by
        rw [div_pow, pow_succ]
        ring

private lemma summable_term (hg : Differentiable ℂ g)
    (hd : Summable fun l : ↥(zeroSet g \ {a}) ↦ ‖d l‖ / dist a l ^ (N + 1)) (z : ℂ) :
    Summable fun l : ↥(zeroSet g \ {a}) ↦ d l * ((z - a) / (l - a)) ^ N * dslope g l z := by
  obtain ⟨K, H⟩ := exists_norm_term_le (d := d) hg a N ‖z‖
  exact (hd.mul_left K).of_norm_bounded fun l ↦ H z le_rfl l l.property

/-- `lagrangeSum` is entire. -/
lemma differentiable_lagrangeSum (hg : Differentiable ℂ g) (σ : ℕ → ℂ)
    (hd : Summable fun l : ↥(zeroSet g \ {a}) ↦ ‖d l‖ / dist a l ^ (N + 1)) :
    Differentiable ℂ (lagrangeSum g d σ a N) := by
  refine (((differentiable_dslope hg a).const_mul _).add fun z ↦ ?_).sub (hg.mul (by fun_prop))
  obtain ⟨K, H⟩ := exists_norm_term_le (d := d) hg a N (‖z‖ + 1)
  have hU : DifferentiableOn ℂ (fun w ↦ ∑' l : ↥(zeroSet g \ {a}),
      d l * ((w - a) / (l - a)) ^ N * dslope g l w) (ball 0 (‖z‖ + 1)) := by
    refine differentiableOn_tsum_of_summable_norm (hd.mul_left K) (fun l ↦ ?_) isOpen_ball
      fun l w hw ↦ H w (mem_ball_zero_iff.1 hw).le l l.property
    have := differentiable_dslope hg l
    fun_prop
  refine hU.differentiableAt (isOpen_ball.mem_nhds ?_)
  simp

/-- `f_a(λ) = d_λ g'(λ)` at every zero `λ` of `g`, for every centre `a ∈ Λ`. -/
lemma lagrangeSum_of_zero (hN : 1 ≤ N) {σ : ℕ → ℂ} (ha : g a = 0) {l : ℂ} (hl : g l = 0) :
    lagrangeSum g d σ a N l = d l * deriv g l := by
  have hzero : ∀ b : ℂ, g b = 0 → b ≠ l → dslope g b l = 0 := fun b hb hbl ↦ by
    rw [dslope_of_zero hb hbl.symm, hl, zero_div]
  rw [lagrangeSum, hl, zero_mul, sub_zero]
  rcases eq_or_ne l a with rfl | hla
  · rw [dslope_same]
    refine add_eq_left.2 ?_
    refine (tsum_congr fun b ↦ ?_).trans tsum_zero
    rw [sub_self, zero_div, zero_pow (by lia), mul_zero, zero_mul]
  · rw [hzero a ha hla.symm, mul_zero, zero_add,
      tsum_eq_single (⟨l, hl, hla⟩ : ↥(zeroSet g \ {a}))]
    · rw [dslope_same, div_self (sub_ne_zero.2 hla), one_pow, mul_one]
    · intro b hb
      rw [hzero b b.property.1 fun h ↦ hb (Subtype.ext h), mul_zero]

private lemma sub_ne_zero_of_apply_ne_zero {z l : ℂ} (hz : g z ≠ 0) (hl : g l = 0) : z - l ≠ 0 :=
  sub_ne_zero.2 fun h ↦ hz (h ▸ hl)

private lemma term_eq {z l : ℂ} (hz : g z ≠ 0) (hl : g l = 0) :
    d l * ((z - a) / (l - a)) ^ N * dslope g l z =
      g z * (d l * (z - a) ^ N / ((l - a) ^ N * (z - l))) := by
  rw [dslope_of_zero hl (sub_ne_zero.1 (sub_ne_zero_of_apply_ne_zero hz hl)), div_pow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma summable_tailSeries (hg : Differentiable ℂ g)
    (hd : Summable fun l : ↥(zeroSet g \ {a}) ↦ ‖d l‖ / dist a l ^ (N + 1)) {z : ℂ}
    (hz : g z ≠ 0) :
    Summable fun l : ↥(zeroSet g \ {a}) ↦ d l * (z - a) ^ N / ((l - a) ^ N * (z - l)) := by
  refine ((summable_term hg hd z).mul_left (g z)⁻¹).congr fun l ↦ ?_
  rw [term_eq hz l.property.1, inv_mul_cancel_left₀ hz]

/-- Off `Λ`, `lagrangeSum` is `g` times the sum of its three terms. -/
lemma lagrangeSum_eq {σ : ℕ → ℂ} (ha : g a = 0) {z : ℂ} (hz : g z ≠ 0) :
    lagrangeSum g d σ a N z = g z * (d a / (z - a) + tailSeries g d a N z -
      ∑ j ∈ Finset.range N, σ j * (z - a) ^ j) := by
  rw [lagrangeSum, tailSeries, mul_sub, mul_add, ← tsum_mul_left,
    tsum_congr fun l : ↥(zeroSet g \ {a}) ↦ term_eq hz l.property.1,
    dslope_of_zero ha (sub_ne_zero.1 (sub_ne_zero_of_apply_ne_zero hz ha))]
  ring

/-- The principal value of `∑_{λ ≠ a} d_λ/(z - λ)`, regularized by the first `s` terms of (13):
it exists if the principal values `T_j = p.v. ∑_{λ≠a} d_λ/(λ - a)^{j+1}`, `s ≤ j < N`, do. -/
lemma hasPVSum_tailSeries (hg : Differentiable ℂ g)
    (hfin : ∀ R : ℝ, (zeroSet g ∩ ball 0 R).Finite)
    (hd : Summable fun l : ↥(zeroSet g \ {a}) ↦ ‖d l‖ / dist a l ^ (N + 1)) {z : ℂ}
    (hz : g z ≠ 0) {s : ℕ} (hs : s ≤ N) {T : ℕ → ℂ}
    (hT : ∀ j ∈ Finset.Ico s N,
      HasPVSum (zeroSet g \ {a}) (fun l ↦ d l / (l - a) ^ (j + 1)) (T j)) :
    HasPVSum (zeroSet g \ {a})
      (fun l ↦ d l / (z - l) + ∑ j ∈ Finset.range s, (z - a) ^ j * (d l / (l - a) ^ (j + 1)))
      (tailSeries g d a N z - ∑ j ∈ Finset.Ico s N, (z - a) ^ j * T j) := by
  have hfin' : ∀ R : ℝ, ((zeroSet g \ {a}) ∩ ball 0 R).Finite := fun R ↦
    (hfin R).subset (inter_subset_inter_left _ sdiff_subset)
  have h1 := hasPVSum_of_summable (Λ := zeroSet g \ {a})
    (a := fun l ↦ d l * (z - a) ^ N / ((l - a) ^ N * (z - l))) hfin' (summable_tailSeries hg hd hz)
  have h2 := HasPVSum.finsetSum hfin' (Finset.Ico s N)
    (a := fun j l ↦ (z - a) ^ j * (d l / (l - a) ^ (j + 1)))
    fun j hj ↦ (hT j hj).const_mul hfin' _
  refine (h1.sub hfin' h2).congr fun l hl ↦ ?_
  have hm : l - a ≠ 0 := sub_ne_zero.2 hl.2
  have hzl : z - l ≠ 0 := sub_ne_zero_of_apply_ne_zero hz hl.1
  have hw : z - a - (l - a) = z - l := by ring
  have key := one_div_sub_add_sum_pow_div (w := z - a) hm (hw ▸ hzl) N
  rw [hw, ← Finset.sum_range_add_sum_Ico _ hs] at key
  have e : ∀ J : Finset ℕ, ∑ j ∈ J, (z - a) ^ j * (d l / (l - a) ^ (j + 1)) =
      d l * ∑ j ∈ J, (z - a) ^ j / (l - a) ^ (j + 1) := fun J ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e, e, show d l * (z - a) ^ N / ((l - a) ^ N * (z - l)) =
    d l * ((z - a) ^ N / ((l - a) ^ N * (z - l))) by ring, ← key]
  ring

/-- `|∑_{λ ≠ a} d_λ (z - a)^N/((λ - a)^N (z - λ))| ≤ r^N C ∑_{λ ≠ a} |d_λ|/|λ - a|^{N+1}` if
`|z - a| ≤ r` and `|λ - a| ≤ C |z - λ|` for every `λ ≠ a`. -/
lemma norm_tailSeries_le
    (hd : Summable fun l : ↥(zeroSet g \ {a}) ↦ ‖d l‖ / dist a l ^ (N + 1)) {z : ℂ} {r C : ℝ}
    (hr : ‖z - a‖ ≤ r) (hfar : ∀ l ∈ zeroSet g \ {a}, ‖l - a‖ ≤ C * ‖z - l‖) :
    ‖tailSeries g d a N z‖ ≤
      r ^ N * C * ∑' l : ↥(zeroSet g \ {a}), ‖d l‖ / dist a l ^ (N + 1) := by
  rw [← tsum_mul_left]
  refine tsum_of_norm_bounded (hd.mul_left _).hasSum fun l ↦ ?_
  have hla : 0 < ‖(l : ℂ) - a‖ := norm_sub_pos_iff.2 l.property.2
  have h := hfar l l.property
  have hC : 0 < C := pos_of_mul_pos_left (hla.trans_le h) (norm_nonneg _)
  have : 0 < ‖z - l‖ := pos_of_mul_pos_right (hla.trans_le h) hC.le
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, dist_comm, dist_eq_norm, pow_succ]
  calc ‖d l‖ * ‖z - a‖ ^ N / (‖(l : ℂ) - a‖ ^ N * ‖z - l‖)
      ≤ ‖d l‖ * r ^ N / (‖(l : ℂ) - a‖ ^ N * (‖(l : ℂ) - a‖ / C)) := by
        gcongr
        rwa [div_le_iff₀' hC]
    _ = _ := by field_simp

/-- The polynomial part on the disc `|z - a| ≤ R r`. -/
private lemma norm_sum_mul_pow_le (σ : ℕ → ℂ) (N : ℕ) {w : ℂ} {R r : ℝ} (hR : 0 ≤ R)
    (hr : 0 ≤ r) (hw : ‖w‖ ≤ R * r) :
    ‖∑ j ∈ Finset.range N, σ j * w ^ j‖ ≤
      (∑ j ∈ Finset.range N, R ^ j) * ∑ j ∈ Finset.range N, r ^ j * ‖σ j‖ := by
  rw [Finset.mul_sum]
  refine norm_sum_le_of_le _ fun j hj ↦ ?_
  rw [norm_mul, norm_pow]
  calc ‖σ j‖ * ‖w‖ ^ j ≤ ‖σ j‖ * (R * r) ^ j := by gcongr
    _ = R ^ j * (r ^ j * ‖σ j‖) := by ring
    _ ≤ _ := by
        gcongr
        exact Finset.single_le_sum (f := fun j ↦ R ^ j) (fun _ _ ↦ pow_nonneg hR _) hj

end Series

/-! ## The bound on a cell -/

section Cell

variable {φ : ℂ → ℝ} {μ : Measure ℂ} {g d : ℂ → ℂ} {a : ℂ} {N : ℕ}

/-- The bound at the centre, where `f_a(a) = d_a g'(a)`. -/
private lemma norm_lagrangeSum_self_le (σ : ℕ → ℂ) (hN : 1 ≤ N) (ha : g a = 0) {C : ℝ}
    (hρ : 0 < massRadius μ a) (hg' : ‖deriv g a‖ ≤ C * (Real.exp (φ a) / massRadius μ a)) :
    ‖lagrangeSum g d σ a N a‖ * Real.exp (-φ a) ≤ C * (‖d a‖ / massRadius μ a) := by
  have h : ‖deriv g a‖ * Real.exp (-φ a) ≤ C / massRadius μ a := by
    refine (mul_le_mul_of_nonneg_right hg' (Real.exp_pos _).le).trans_eq ?_
    rw [Real.exp_neg]
    field_simp
  rw [lagrangeSum_of_zero hN ha ha, norm_mul, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

/-- `|g(z)| e^{-φ(z)} ≲ |z - a|/ρ(a)` at a zero `a`, if `ρ(a) ≤ A ρ(z)`. -/
private lemma norm_mul_exp_le_of_zero (ha : g a = 0) {C A : ℝ} {z : ℂ} (hC : 0 ≤ C)
    (hρa : 0 < massRadius μ a) (hρz : 0 < massRadius μ z)
    (hρ : massRadius μ a ≤ A * massRadius μ z)
    (hg : ‖g z‖ ≤ C * Real.exp (φ z) * (infDist z (zeroSet g) / massRadius μ z)) :
    ‖g z‖ * Real.exp (-φ z) ≤ C * A * ‖z - a‖ / massRadius μ a := by
  have hgle : ‖g z‖ * Real.exp (-φ z) ≤ C * (infDist z (zeroSet g) / massRadius μ z) := by
    refine (mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le).trans_eq ?_
    rw [Real.exp_neg]
    field_simp
  have hdist : infDist z (zeroSet g) ≤ ‖z - a‖ := by
    rw [← dist_eq_norm]
    exact infDist_le_dist_of_mem ha
  have hinv : (massRadius μ z)⁻¹ ≤ A / massRadius μ a := by
    rw [inv_eq_one_div, div_le_div_iff₀ hρz hρa]
    linarith
  refine hgle.trans ?_
  calc C * (infDist z (zeroSet g) / massRadius μ z)
      = C * (infDist z (zeroSet g) * (massRadius μ z)⁻¹) := by rw [div_eq_mul_inv]
    _ ≤ C * (‖z - a‖ * (A / massRadius μ a)) := by gcongr
    _ = _ := by ring

/-- The constants of the three terms of `f_a` on a cell. -/
private lemma add_le_mul_add_add {K c₁ c₂ t S X P Y : ℝ} (hX : 0 ≤ X) (hP : 0 ≤ P) (hY : 0 ≤ Y)
    (ht : 0 ≤ t) (hS : 0 ≤ S) (hc₂ : 0 ≤ c₂) (h₁ : c₁ ≤ K) (h₂ : c₂ * (1 + t + S) ≤ K) :
    c₁ * X + c₂ * (t * Y + S * P) ≤ K * (X + P + Y) := by
  have h : t * Y + S * P ≤ (1 + t + S) * (P + Y) := by nlinarith
  calc c₁ * X + c₂ * (t * Y + S * P) ≤ K * X + c₂ * ((1 + t + S) * (P + Y)) := by gcongr
    _ ≤ K * X + K * (P + Y) := by
        rw [← mul_assoc c₂]
        gcongr
    _ = K * (X + P + Y) := by ring

/-- On the cell of `a ∈ Λ`,
`|f_a| e^{-φ} ≲ |d_a|/ρ(a) + ∑_{j<N} ρ(a)^j |σ_j| + ρ(a)^N ∑_{λ≠a} |d_λ|/|λ - a|^{N+1}`. -/
lemma exists_norm_lagrangeSum_le (hφ : IsDoublingWeight φ μ) (hg : IsMultiplier φ μ g)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℂ → ℂ) (σ : ℕ → ℂ) (a : ℂ), a ∈ zeroSet g →
      (Summable fun l : ↥(zeroSet g \ {a}) ↦ ‖d l‖ / dist a l ^ (N + 1)) →
      ∀ z ∈ cell μ (zeroSet g) a, ‖lagrangeSum g d σ a N z‖ * Real.exp (-φ z) ≤
        K * (‖d a‖ / massRadius μ a + ∑ j ∈ Finset.range N, massRadius μ a ^ j * ‖σ j‖ +
          massRadius μ a ^ N * ∑' l : ↥(zeroSet g \ {a}), ‖d l‖ / dist a l ^ (N + 1)) := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨C₀, R₀, δ₀, B⟩ := hg.exists_bounds hφ
  obtain ⟨-, -, δ₁, R₁, C, -, hR₁, hC, -, hcell⟩ := hg.exists_cell_bounds hφ
  obtain ⟨A, hA1, hA⟩ := exists_massRadius_comparable hμ R₁
  have hC₀ : 0 < C₀ := zero_lt_one.trans_le B.one_le
  have : 0 < A := zero_lt_one.trans_le hA1
  set S := ∑ j ∈ Finset.range N, R₁ ^ j
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  set K := C₀ + C₀ * A + C₀ * A * R₁ * (1 + R₁ ^ N * C + S)
  have hK₀ : C₀ ≤ K := by
    have : 0 ≤ C₀ * A * R₁ * (1 + R₁ ^ N * C + S) := by positivity
    have : 0 ≤ C₀ * A := by positivity
    linarith
  have hK₁ : C₀ * A ≤ K := by
    have : 0 ≤ C₀ * A * R₁ * (1 + R₁ ^ N * C + S) := by positivity
    linarith
  have hK₂ : C₀ * A * R₁ * (1 + R₁ ^ N * C + S) ≤ K := by
    have : 0 ≤ C₀ * A := by positivity
    linarith
  refine ⟨K, hC₀.le.trans hK₀, fun d σ a ha hd z hz ↦ ?_⟩
  set ρa := massRadius μ a
  set X := ‖d a‖ / ρa
  set Sg1 := ∑ j ∈ Finset.range N, ρa ^ j * ‖σ j‖ with hSg1
  set Sg2 := ∑' l : ↥(zeroSet g \ {a}), ‖d l‖ / dist a l ^ (N + 1) with hSg2
  set Y := ρa ^ N * Sg2 with hY
  have hρa : 0 < ρa := hμ.massRadius_pos a
  have hSg10 : 0 ≤ Sg1 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hSg20 : 0 ≤ Sg2 := tsum_nonneg fun _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg dist_nonneg _)
  have hX : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hw : ‖z - a‖ ≤ R₁ * ρa := by
    rw [← dist_eq_norm]
    exact (mem_ball.1 ((hcell a ha).2.1 hz)).le
  by_cases hgz : g z = 0
  · have hza : z = a := by
      by_contra h
      have := (hcell a ha).2.2.2 z hz z hgz h
      rw [dist_self, mul_zero] at this
      exact h (dist_le_zero.1 this)
    subst hza
    refine (norm_lagrangeSum_self_le σ hN ha hρa (B.deriv_le z ha)).trans ?_
    exact mul_le_mul hK₀ (by linarith) hX (hC₀.le.trans hK₀)
  have hza : z - a ≠ 0 := sub_ne_zero_of_apply_ne_zero hgz ha
  have hG1 : ‖g z‖ * Real.exp (-φ z) ≤ C₀ * A * ‖z - a‖ / ρa :=
    norm_mul_exp_le_of_zero ha hC₀.le hρa (hμ.massRadius_pos z)
      (hA a z (by rwa [dist_comm, dist_eq_norm])).2 ((B.norm_le z).trans_eq (mul_assoc _ _ _).symm)
  have hG2 : ‖g z‖ * Real.exp (-φ z) ≤ C₀ * A * R₁ := by
    refine hG1.trans ((div_le_iff₀ hρa).2 ?_)
    rw [mul_assoc (C₀ * A)]
    gcongr
  have hT : ‖tailSeries g d a N z‖ ≤ R₁ ^ N * C * Y := by
    refine (norm_tailSeries_le (C := C) hd hw fun l hl ↦ ?_).trans_eq ?_
    swap
    · rw [hY, mul_pow]; ring
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (hcell a ha).2.2.2 z hz l hl.1 hl.2
  have hP : ‖∑ j ∈ Finset.range N, σ j * (z - a) ^ j‖ ≤ S * Sg1 :=
    norm_sum_mul_pow_le σ N hR₁.le hρa.le hw
  have h1 : ‖d a / (z - a)‖ * (‖g z‖ * Real.exp (-φ z)) ≤ C₀ * A * X := by
    rw [norm_div]
    refine (mul_le_mul_of_nonneg_left hG1 (by positivity)).trans_eq ?_
    have : ‖z - a‖ ≠ 0 := norm_ne_zero_iff.2 hza
    simp only [X]
    field_simp
  rw [lagrangeSum_eq ha hgz, norm_mul]
  calc ‖g z‖ * ‖d a / (z - a) + tailSeries g d a N z -
          ∑ j ∈ Finset.range N, σ j * (z - a) ^ j‖ * Real.exp (-φ z)
      ≤ ‖g z‖ * (‖d a / (z - a)‖ + ‖tailSeries g d a N z‖ +
          ‖∑ j ∈ Finset.range N, σ j * (z - a) ^ j‖) * Real.exp (-φ z) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = ‖d a / (z - a)‖ * (‖g z‖ * Real.exp (-φ z)) + (‖g z‖ * Real.exp (-φ z)) *
          (‖tailSeries g d a N z‖ + ‖∑ j ∈ Finset.range N, σ j * (z - a) ^ j‖) := by ring
    _ ≤ C₀ * A * X + C₀ * A * R₁ * (R₁ ^ N * C * Y + S * Sg1) := by gcongr
    _ ≤ K * (X + Sg1 + Y) :=
        add_le_mul_add_add hX hSg10 hY0 (by positivity) hS0 (by positivity) hK₁ hK₂

end Cell

end FockTraces
