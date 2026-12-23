/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Estimates
public import FockTraces.Potentials

/-!
# The regularized Lagrange interpolation series (Section 6)

Common tools of the necessity and of the sufficiency: principal values, the identity (13) of the
paper, and, for every centre `a ∈ Λ`, the entire function
`f_a(z) = d_a g(z)/(z - a) + g(z) ∑_{λ ≠ a} d_λ (z - a)^N/((λ - a)^N (z - λ))
  - g(z) ∑_{j < N} σ_j (z - a)^j`,
with its values on `Λ`, its relation with the principal value `p.v. ∑_λ d_λ/(z - λ)`, and its
bound on the cell of `a`.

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

/-! ## Principal values -/

section PVSum

variable {Λ : Set ℂ} {a b : ℂ → ℂ} {s t : ℂ}

lemma HasPVSum.congr (h : HasPVSum Λ a s) (hab : ∀ l ∈ Λ, a l = b l) : HasPVSum Λ b s :=
  Tendsto.congr (fun _ ↦ finsum_mem_congr rfl fun l hl ↦ hab l hl.1) h

lemma HasPVSum.add (hfin : ∀ R : ℝ, (Λ ∩ ball 0 R).Finite) (ha : HasPVSum Λ a s)
    (hb : HasPVSum Λ b t) : HasPVSum Λ (fun l ↦ a l + b l) (s + t) :=
  (Tendsto.add ha hb).congr fun R ↦ (finsum_mem_add_distrib (hfin R)).symm

lemma HasPVSum.const_mul (c : ℂ) (ha : HasPVSum Λ a s) : HasPVSum Λ (fun l ↦ c * a l) (c * s) :=
  (Tendsto.const_mul c ha).congr fun _ ↦ mul_finsum_mem _ _

lemma HasPVSum.sub (hfin : ∀ R : ℝ, (Λ ∩ ball 0 R).Finite) (ha : HasPVSum Λ a s)
    (hb : HasPVSum Λ b t) : HasPVSum Λ (fun l ↦ a l - b l) (s - t) := by
  have := ha.add hfin (hb.const_mul (-1))
  rw [neg_one_mul, ← sub_eq_add_neg] at this
  exact this.congr fun l _ ↦ by ring

lemma HasPVSum.finset_sum {ι : Type*} (hfin : ∀ R : ℝ, (Λ ∩ ball 0 R).Finite) (J : Finset ι)
    {u : ι → ℂ → ℂ} {v : ι → ℂ} (h : ∀ j ∈ J, HasPVSum Λ (u j) (v j)) :
    HasPVSum Λ (fun l ↦ ∑ j ∈ J, u j l) (∑ j ∈ J, v j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [HasPVSum]
  | insert j J hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add hfin
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

lemma HasPVSum.unique (ha : HasPVSum Λ a s) (ha' : HasPVSum Λ a t) : s = t :=
  tendsto_nhds_unique ha ha'

/-- An absolutely convergent series has its sum as principal value. -/
lemma hasPVSum_of_summable (hfin : ∀ R : ℝ, (Λ ∩ ball 0 R).Finite)
    (ha : Summable fun l : Λ ↦ a l) : HasPVSum Λ a (∑' l : Λ, a l) := by
  classical
  have hfin' : ∀ R : ℝ, ((↑) ⁻¹' ball (0 : ℂ) R : Set Λ).Finite := fun R ↦ by
    refine ((hfin R).preimage (f := ((↑) : Λ → ℂ)) Subtype.val_injective.injOn).subset ?_
    exact fun l hl ↦ ⟨l.property, hl⟩
  have hS : Tendsto (fun R ↦ (hfin' R).toFinset) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun J ↦ ?_
    obtain ⟨M, hM⟩ := (J.image fun l : Λ ↦ ‖(l : ℂ)‖).bddAbove
    refine ⟨M + 1, fun R hR l hl ↦ ?_⟩
    have : ‖(l : ℂ)‖ ≤ M := hM (Finset.mem_image_of_mem _ hl)
    rw [Set.Finite.mem_toFinset, mem_preimage, mem_ball_zero_iff]
    linarith
  refine (ha.hasSum.comp hS).congr fun R ↦ ?_
  have h1 : (∑ᶠ l ∈ Λ ∩ ball 0 R, a l) =
      ∑ l ∈ (hfin' R).toFinset.map (Function.Embedding.subtype _), a l := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    congr 1
    ext z
    simp
  rw [h1, Finset.sum_map]
  rfl

/-- A term that is left out of a principal value can be put back. -/
lemma HasPVSum.of_sdiff_singleton (hfin : ∀ R : ℝ, (Λ ∩ ball 0 R).Finite) {c : ℂ} (hc : c ∈ Λ)
    (h : HasPVSum (Λ \ {c}) a s) : HasPVSum Λ a (a c + s) := by
  refine (Tendsto.const_add (a c) h).congr' ?_
  filter_upwards [eventually_gt_atTop ‖c‖] with R hR
  have h1 : Λ ∩ ball 0 R = insert c ((Λ \ {c}) ∩ ball 0 R) := by
    ext z
    rcases eq_or_ne z c with rfl | hz
    · simp [hc, hR]
    · simp [hz]
  have h2 : ((Λ \ {c}) ∩ ball 0 R).Finite :=
    (hfin R).subset (inter_subset_inter_left _ sdiff_subset)
  have h3 : c ∉ (Λ \ {c}) ∩ ball 0 R := fun h' ↦ h'.1.2 rfl
  rw [h1, finsum_mem_insert _ h3 h2]

/-- A term of a principal value can be left out. -/
lemma HasPVSum.sdiff_singleton (hfin : ∀ R : ℝ, (Λ ∩ ball 0 R).Finite) {c : ℂ} (hc : c ∈ Λ)
    (h : HasPVSum Λ a s) : HasPVSum (Λ \ {c}) a (s - a c) := by
  have hfin' : ∀ R : ℝ, ((Λ \ {c}) ∩ ball 0 R).Finite := fun R ↦
    (hfin R).subset (inter_subset_inter_left _ sdiff_subset)
  have h1 : Tendsto (fun R : ℝ ↦ (∑ᶠ l ∈ Λ ∩ ball 0 R, a l) - a c) atTop (𝓝 (s - a c)) :=
    Tendsto.sub_const h _
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop ‖c‖] with R hR
  have h2 : Λ ∩ ball 0 R = insert c ((Λ \ {c}) ∩ ball 0 R) := by
    ext z
    rcases eq_or_ne z c with rfl | hz
    · simp [hc, hR]
    · simp [hz]
  have h3 : c ∉ (Λ \ {c}) ∩ ball 0 R := fun h' ↦ h'.1.2 rfl
  rw [h2, finsum_mem_insert _ h3 (hfin' R), add_sub_cancel_left]

end PVSum

/-! ## The identity (13) -/

/-- The identity (13): `1/(w - m) + ∑_{j < N} w^j/m^{j+1} = w^N/(m^N (w - m))`. -/
lemma identity13 {w m : ℂ} (hm : m ≠ 0) (hw : w - m ≠ 0) (N : ℕ) :
    1 / (w - m) + ∑ j ∈ Finset.range N, w ^ j / m ^ (j + 1) = w ^ N / (m ^ N * (w - m)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    field_simp
    ring

/-! ## `ℓ^p` families -/

section Lp

variable {ι : Type*} {p : ℝ} {X Y Z : ι → ℝ≥0∞}

lemma tsum_rpow_ne_top_of_le (hp : 0 ≤ p) (h : ∀ i, X i ≤ Y i) (hY : ∑' i, Y i ^ p ≠ ∞) :
    ∑' i, X i ^ p ≠ ∞ :=
  ne_top_of_le_ne_top hY (_root_.tsum_le_tsum fun i ↦ ENNReal.rpow_le_rpow (h i) hp)

lemma tsum_rpow_add_ne_top (hp : 1 ≤ p) (hX : ∑' i, X i ^ p ≠ ∞) (hY : ∑' i, Y i ^ p ≠ ∞) :
    ∑' i, (X i + Y i) ^ p ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := ∑' i, 2 ^ (p - 1) * (X i ^ p + Y i ^ p)) ?_
    (_root_.tsum_le_tsum fun i ↦ ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
  rw [ENNReal.tsum_mul_left, _root_.tsum_add]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
    (ENNReal.add_ne_top.2 ⟨hX, hY⟩)

lemma tsum_rpow_const_mul_ne_top (hp : 0 ≤ p) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hX : ∑' i, X i ^ p ≠ ∞) : ∑' i, (K * X i) ^ p ≠ ∞ := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp hK) hX

lemma tsum_rpow_finset_sum_ne_top {κ : Type*} (hp : 1 ≤ p) (J : Finset κ) {W : κ → ι → ℝ≥0∞}
    (h : ∀ j ∈ J, ∑' i, W j i ^ p ≠ ∞) : ∑' i, (∑ j ∈ J, W j i) ^ p ≠ ∞ := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hp)]
  | insert j J hj ih =>
    simp only [Finset.sum_insert hj]
    exact tsum_rpow_add_ne_top hp (h j (Finset.mem_insert_self _ _))
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

end Lp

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
    exact (ENNReal.summable_toReal h2).congr fun l ↦ ENNReal.toReal_ofReal (hnn b l)
  refine ⟨hsum, ne_of_eq_of_ne (tsum_congr fun b ↦ ?_) htop⟩
  rw [ENNReal.ofReal_mul (pow_nonneg (hμ.massRadius_pos _).le _),
    ENNReal.ofReal_tsum_of_nonneg (hnn b) (hsum b b.property)]

/-! ## The series with centre `a` -/

/-- The entire function
`d_a g(z)/(z - a) + g(z) ∑_{λ ≠ a} d_λ (z - a)^N/((λ - a)^N (z - λ)) - g(z) ∑_{j<N} σ_j (z-a)^j`,
where `Λ = Z(g)`. -/
def lagrangeSum (g d σ' : ℂ → ℂ) (σ : ℕ → ℂ) (a : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  σ' a * dslope g a z + ∑' l : ↥(zeroSet g \ {a}), d l * ((z - a) / (l - a)) ^ N * dslope g l z -
    g z * ∑ j ∈ Finset.range N, σ j * (z - a) ^ j

/-- The absolutely convergent part `∑_{λ ≠ a} d_λ (z - a)^N/((λ - a)^N (z - λ))`. -/
def tailSeries (g d : ℂ → ℂ) (a : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑' l : ↥(zeroSet g \ {a}), d l * (z - a) ^ N / ((l - a) ^ N * (z - l))

section Series

variable {g d : ℂ → ℂ} {a : ℂ} {N : ℕ}

private lemma norm_le_of_ne {l : ℂ} (hl : l ≠ a) : 0 < ‖l - a‖ := by
  rwa [norm_pos_iff, sub_ne_zero]

/-- `|g(z)/(z - λ)| ≲ 1/|λ - a|`, uniformly on compact sets. -/
lemma exists_norm_dslope_le (hg : Differentiable ℂ g) (a : ℂ) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ l ∈ zeroSet g \ {a},
      ‖dslope g l z‖ ≤ K / ‖l - a‖ := by
  have hcont : Continuous (deriv g) :=
    (hg.differentiableOn.deriv isOpen_univ).continuousOn |> continuousOn_univ.1
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨(|M₀| + |M₁|) * (1 + |R| + ‖a‖), by positivity, fun z hz l hl ↦ ?_⟩
  have hla : 0 < ‖l - a‖ := norm_le_of_ne hl.2
  have hgl : g l = 0 := hl.1
  have hzR : z ∈ closedBall (0 : ℂ) (R + 1) := by
    rw [mem_closedBall_zero_iff]; linarith
  have hza : ‖z - a‖ ≤ |R| + ‖a‖ :=
    (norm_sub_le _ _).trans (add_le_add_left (hz.trans (le_abs_self _)) _)
  have htri : ‖l - a‖ ≤ ‖z - l‖ + ‖z - a‖ := by
    have := norm_sub_le (z - a) (z - l)
    rwa [show z - a - (z - l) = l - a by ring, add_comm] at this
  rw [le_div_iff₀ hla]
  rcases le_or_gt 1 ‖z - l‖ with h1 | h1
  · have hzl : z ≠ l := by
      rintro rfl
      rw [sub_self, norm_zero] at h1
      linarith
    rw [dslope_of_ne _ hzl, slope_def_field, hgl, sub_zero, norm_div]
    have h2 : ‖l - a‖ ≤ (1 + |R| + ‖a‖) * ‖z - l‖ := by
      nlinarith [norm_nonneg a, abs_nonneg R]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have h3 : ‖g z‖ ≤ |M₀| + |M₁| :=
      (hM₀ z hzR).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
    calc ‖g z‖ * ‖l - a‖ ≤ (|M₀| + |M₁|) * ((1 + |R| + ‖a‖) * ‖z - l‖) := by
          gcongr
      _ = _ := by ring
  · have hlR : l ∈ closedBall (0 : ℂ) (R + 1) := by
      rw [mem_closedBall_zero_iff]
      have := norm_sub_le z (z - l)
      rw [sub_sub_cancel] at this
      linarith
    have h2 : ‖dslope g l z‖ ≤ |M₀| + |M₁| := by
      have hbound : ∀ x ∈ closedBall (0 : ℂ) (R + 1), ‖deriv g x‖ ≤ |M₀| + |M₁| := fun x hx ↦
        (hM₁ x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
      rcases eq_or_ne z l with rfl | hzl
      · rw [dslope_same]
        exact hbound _ hlR
      rw [dslope_of_ne _ hzl, slope_def_field, norm_div,
        div_le_iff₀ (by rwa [norm_pos_iff, sub_ne_zero])]
      exact (convex_closedBall (0 : ℂ) (R + 1)).norm_image_sub_le_of_norm_deriv_le
        (fun x _ ↦ hg x) hbound hlR hzR
    have h3 : ‖l - a‖ ≤ 1 + |R| + ‖a‖ := by linarith
    exact mul_le_mul h2 h3 (norm_nonneg _) (by positivity)

private lemma exists_norm_term_le (hg : Differentiable ℂ g) (a : ℂ) (N : ℕ) (R : ℝ) :
    ∃ K : ℝ, ∀ z : ℂ, ‖z‖ ≤ R → ∀ l ∈ zeroSet g \ {a},
      ‖d l * ((z - a) / (l - a)) ^ N * dslope g l z‖ ≤ K * (‖d l‖ / dist a l ^ (N + 1)) := by
  obtain ⟨K, -, H⟩ := exists_norm_dslope_le hg a R
  refine ⟨(|R| + ‖a‖) ^ N * K, fun z hz l hl ↦ ?_⟩
  have hla : 0 < ‖l - a‖ := norm_le_of_ne hl.2
  have hza : ‖z - a‖ ≤ |R| + ‖a‖ :=
    (norm_sub_le _ _).trans (add_le_add_left (hz.trans (le_abs_self _)) _)
  rw [norm_mul, norm_mul, norm_pow, norm_div, dist_comm, dist_eq_norm]
  calc ‖d l‖ * (‖z - a‖ / ‖l - a‖) ^ N * ‖dslope g l z‖
      ≤ ‖d l‖ * ((|R| + ‖a‖) / ‖l - a‖) ^ N * (K / ‖l - a‖) := by
        gcongr
        exact H z hz l hl
    _ = _ := by
        rw [div_pow, pow_succ]
        ring

private lemma summable_term (hg : Differentiable ℂ g)
    (hd : Summable fun l : ↥(zeroSet g \ {a}) ↦ ‖d l‖ / dist a l ^ (N + 1)) (z : ℂ) :
    Summable fun l : ↥(zeroSet g \ {a}) ↦ d l * ((z - a) / (l - a)) ^ N * dslope g l z := by
  obtain ⟨K, H⟩ := exists_norm_term_le (d := d) hg a N ‖z‖
  exact (hd.mul_left K).of_norm_bounded fun l ↦ H z le_rfl l l.property

lemma differentiable_lagrangeSum (hg : Differentiable ℂ g) (σ' : ℂ → ℂ) (σ : ℕ → ℂ)
    (hd : Summable fun l : ↥(zeroSet g \ {a}) ↦ ‖d l‖ / dist a l ^ (N + 1)) :
    Differentiable ℂ (lagrangeSum g d σ' σ a N) := by
  have hds : ∀ l : ℂ, Differentiable ℂ (dslope g l) := fun l ↦
    differentiableOn_univ.1 ((differentiableOn_dslope univ_mem).2 hg.differentiableOn)
  refine (((hds a).const_mul _).add fun z ↦ ?_).sub (hg.mul (by fun_prop))
  obtain ⟨K, H⟩ := exists_norm_term_le (d := d) hg a N (‖z‖ + 1)
  have hU : DifferentiableOn ℂ (fun w ↦ ∑' l : ↥(zeroSet g \ {a}),
      d l * ((w - a) / (l - a)) ^ N * dslope g l w) (ball 0 (‖z‖ + 1)) := by
    refine differentiableOn_tsum_of_summable_norm (hd.mul_left K) (fun l ↦ ?_) isOpen_ball
      fun l w hw ↦ H w (mem_ball_zero_iff.1 hw).le l l.property
    have := hds l
    fun_prop
  refine hU.differentiableAt (isOpen_ball.mem_nhds ?_)
  simp

/-- The values on `Λ`. -/
lemma lagrangeSum_apply_zero (hN : 1 ≤ N) {σ : ℕ → ℂ} (ha : g a = 0) {l : ℂ} (hl : g l = 0) :
    lagrangeSum g d d σ a N l = d l * deriv g l := by
  have hzero : ∀ b : ℂ, g b = 0 → b ≠ l → dslope g b l = 0 := fun b hb hbl ↦ by
    rw [dslope_of_ne _ hbl.symm, slope_def_field, hl, hb, sub_zero, zero_div]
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

private lemma ne_of_zero {z l : ℂ} (hz : g z ≠ 0) (hl : g l = 0) : z - l ≠ 0 :=
  sub_ne_zero.2 fun h ↦ hz (h ▸ hl)

private lemma term_eq {z l : ℂ} (hz : g z ≠ 0) (hl : g l = 0) :
    d l * ((z - a) / (l - a)) ^ N * dslope g l z =
      g z * (d l * (z - a) ^ N / ((l - a) ^ N * (z - l))) := by
  rw [dslope_of_ne _ (sub_ne_zero.1 (ne_of_zero hz hl)), slope_def_field, hl, sub_zero, div_pow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma summable_tailSeries (hg : Differentiable ℂ g)
    (hd : Summable fun l : ↥(zeroSet g \ {a}) ↦ ‖d l‖ / dist a l ^ (N + 1)) {z : ℂ}
    (hz : g z ≠ 0) :
    Summable fun l : ↥(zeroSet g \ {a}) ↦ d l * (z - a) ^ N / ((l - a) ^ N * (z - l)) := by
  refine ((summable_term hg hd z).mul_left (g z)⁻¹).congr fun l ↦ ?_
  rw [term_eq hz l.property.1, inv_mul_cancel_left₀ hz]

lemma lagrangeSum_eq {σ' : ℂ → ℂ} {σ : ℕ → ℂ} (ha : g a = 0) {z : ℂ} (hz : g z ≠ 0) :
    lagrangeSum g d σ' σ a N z = g z * (σ' a / (z - a) + tailSeries g d a N z -
      ∑ j ∈ Finset.range N, σ j * (z - a) ^ j) := by
  rw [lagrangeSum, tailSeries, mul_sub, mul_add, ← tsum_mul_left,
    tsum_congr fun l : ↥(zeroSet g \ {a}) ↦ term_eq hz l.property.1,
    dslope_of_ne _ (sub_ne_zero.1 (ne_of_zero hz ha)), slope_def_field, ha, sub_zero]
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
  have h2 := HasPVSum.finset_sum hfin' (Finset.Ico s N)
    (u := fun j l ↦ (z - a) ^ j * (d l / (l - a) ^ (j + 1)))
    fun j hj ↦ (hT j hj).const_mul _
  refine (h1.sub hfin' h2).congr fun l hl ↦ ?_
  have hm : l - a ≠ 0 := sub_ne_zero.2 hl.2
  have hzl : z - l ≠ 0 := ne_of_zero hz hl.1
  have hw : z - a - (l - a) = z - l := by ring
  have key := identity13 (w := z - a) hm (hw ▸ hzl) N
  rw [hw, ← Finset.sum_range_add_sum_Ico _ hs] at key
  have e : ∀ J : Finset ℕ, ∑ j ∈ J, (z - a) ^ j * (d l / (l - a) ^ (j + 1)) =
      d l * ∑ j ∈ J, (z - a) ^ j / (l - a) ^ (j + 1) := fun J ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e, e, show d l * (z - a) ^ N / ((l - a) ^ N * (z - l)) =
    d l * ((z - a) ^ N / ((l - a) ^ N * (z - l))) by ring, ← key]
  ring

end Series

/-! ## Zero sets of multipliers -/

section Multiplier

variable {φ : ℂ → ℝ} {μ : Measure ℂ} {g : ℂ → ℂ}

lemma IsMultiplier.finite_inter_ball (hφ : IsDoublingWeight φ μ) (hg : IsMultiplier φ μ g)
    (R : ℝ) : (zeroSet g ∩ ball 0 R).Finite := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  exact (finite_inter_closedBall hμ hg.separated 0 R).subset
    (inter_subset_inter_right _ ball_subset_closedBall)

lemma IsMultiplier.countable_zeroSet (hφ : IsDoublingWeight φ μ) (hg : IsMultiplier φ μ g) :
    (zeroSet g).Countable := by
  refine (countable_iUnion fun n : ℕ ↦ (hg.finite_inter_ball hφ n).countable).mono fun z hz ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
  exact mem_iUnion.2 ⟨n, hz, mem_ball_zero_iff.2 hn⟩

lemma IsMultiplier.deriv_ne_zero (hφ : IsDoublingWeight φ μ) (hg : IsMultiplier φ μ g) {l : ℂ}
    (hl : l ∈ zeroSet g) : deriv g l ≠ 0 := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨C, R, δ, B⟩ := hg.exists_bounds hφ
  have hρ := hμ.massRadius_pos l
  have : 0 < C := zero_lt_one.trans_le B.one_le
  have h : 0 < C⁻¹ * (Real.exp (φ l) / massRadius μ l) := by positivity
  exact norm_pos_iff.1 (h.trans_le (B.le_deriv l hl))

end Multiplier

/-! ## The bound on a cell -/

/-- On the cell of `a ∈ Λ`,
`|f_a| e^{-φ} ≲ |d_a|/ρ(a) + ∑_{j<N} ρ(a)^j |σ_j| + ρ(a)^N ∑_{λ≠a} |d_λ|/|λ - a|^{N+1}`. -/
lemma exists_norm_lagrangeSum_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) (N : ℕ) (hN : 1 ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℂ → ℂ) (σ : ℕ → ℂ) (a : ℂ), a ∈ zeroSet g →
      (Summable fun l : ↥(zeroSet g \ {a}) ↦ ‖d l‖ / dist a l ^ (N + 1)) →
      ∀ z ∈ cell μ (zeroSet g) a, ‖lagrangeSum g d d σ a N z‖ * Real.exp (-φ z) ≤
        K * (‖d a‖ / massRadius μ a + ∑ j ∈ Finset.range N, massRadius μ a ^ j * ‖σ j‖ +
          massRadius μ a ^ N * ∑' l : ↥(zeroSet g \ {a}), ‖d l‖ / dist a l ^ (N + 1)) := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨C₀, R₀, δ₀, B⟩ := hg.exists_bounds hφ
  obtain ⟨-, -, δ₁, R₁, C, -, hR₁, hC, -, hcell⟩ := hg.exists_cell_bounds hφ
  obtain ⟨A, hA1, hA⟩ := exists_massRadius_comparable hμ R₁
  have hC₀ : 0 < C₀ := zero_lt_one.trans_le B.one_le
  have : 0 < A := zero_lt_one.trans_le hA1
  refine ⟨C₀ + C₀ * A + C₀ * A * R₁ * (1 + R₁ ^ N * C + ∑ j ∈ Finset.range N, R₁ ^ j),
    by positivity, fun d σ a ha hd z hz ↦ ?_⟩
  set K := C₀ + C₀ * A + C₀ * A * R₁ * (1 + R₁ ^ N * C + ∑ j ∈ Finset.range N, R₁ ^ j)
  set ρa := massRadius μ a
  set Sg1 := ∑ j ∈ Finset.range N, ρa ^ j * ‖σ j‖ with hSg1
  set Sg2 := ∑' l : ↥(zeroSet g \ {a}), ‖d l‖ / dist a l ^ (N + 1) with hSg2
  have hρa : 0 < ρa := hμ.massRadius_pos a
  have hρz : 0 < massRadius μ z := hμ.massRadius_pos z
  have hSg10 : 0 ≤ Sg1 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hSg20 : 0 ≤ Sg2 := tsum_nonneg fun _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg dist_nonneg _)
  have hda : 0 ≤ ‖d a‖ / ρa := by positivity
  have hS1 : 0 ≤ ∑ j ∈ Finset.range N, R₁ ^ j := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hzρ : dist z a ≤ R₁ * ρa := (mem_ball.1 ((hcell a ha).2.1 hz)).le
  by_cases hgz : g z = 0
  · have hza : z = a := by
      by_contra h
      have := (hcell a ha).2.2.2 z hz z hgz h
      rw [dist_self, mul_zero] at this
      exact h (dist_le_zero.1 this)
    subst hza
    rw [lagrangeSum_apply_zero hN ha ha, norm_mul]
    have h1 : ‖deriv g z‖ * Real.exp (-φ z) ≤ C₀ / ρa := by
      refine (mul_le_mul_of_nonneg_right (B.deriv_le z ha) (Real.exp_pos _).le).trans_eq ?_
      rw [Real.exp_neg]
      change C₀ * (Real.exp (φ z) / ρa) * (Real.exp (φ z))⁻¹ = C₀ / ρa
      field_simp
    have h2 : C₀ ≤ K := by
      have : 0 ≤ C₀ * A * R₁ * (1 + R₁ ^ N * C + ∑ j ∈ Finset.range N, R₁ ^ j) := by positivity
      have : 0 ≤ C₀ * A := by positivity
      linarith
    calc ‖d z‖ * ‖deriv g z‖ * Real.exp (-φ z) = ‖d z‖ * (‖deriv g z‖ * Real.exp (-φ z)) := by
          ring
      _ ≤ ‖d z‖ * (C₀ / ρa) := by gcongr
      _ = C₀ * (‖d z‖ / ρa) := by ring
      _ ≤ K * (‖d z‖ / ρa + Sg1 + ρa ^ N * Sg2) := by
          have : 0 ≤ ρa ^ N * Sg2 := by positivity
          exact mul_le_mul h2 (by linarith) hda (h2.trans' hC₀.le)
  have hza : z - a ≠ 0 := ne_of_zero hgz ha
  have hρ : ρa ≤ A * massRadius μ z := (hA a z (by rwa [dist_comm])).2
  have hgle : ‖g z‖ * Real.exp (-φ z) ≤ C₀ * (infDist z (zeroSet g) / massRadius μ z) := by
    refine (mul_le_mul_of_nonneg_right (B.norm_le z) (Real.exp_pos _).le).trans_eq ?_
    rw [Real.exp_neg]
    field_simp
  have hdist : infDist z (zeroSet g) ≤ ‖z - a‖ := by
    rw [← dist_eq_norm]
    exact infDist_le_dist_of_mem ha
  have hinv : (massRadius μ z)⁻¹ ≤ A / ρa := by
    rw [inv_eq_one_div, div_le_div_iff₀ hρz hρa]
    linarith
  have hG1 : ‖g z‖ * Real.exp (-φ z) ≤ C₀ * A * ‖z - a‖ / ρa := by
    refine hgle.trans ?_
    calc C₀ * (infDist z (zeroSet g) / massRadius μ z)
        = C₀ * (infDist z (zeroSet g) * (massRadius μ z)⁻¹) := by rw [div_eq_mul_inv]
      _ ≤ C₀ * (‖z - a‖ * (A / ρa)) := by gcongr
      _ = _ := by ring
  have hw : ‖z - a‖ ≤ R₁ * ρa := by rwa [← dist_eq_norm]
  have hG2 : ‖g z‖ * Real.exp (-φ z) ≤ C₀ * A * R₁ := by
    refine hG1.trans ((div_le_iff₀ hρa).2 ?_)
    rw [mul_assoc (C₀ * A)]
    gcongr
  have hT : ‖tailSeries g d a N z‖ ≤ (R₁ * ρa) ^ N * C * Sg2 := by
    rw [hSg2, ← tsum_mul_left]
    refine tsum_of_norm_bounded (hd.mul_left _).hasSum fun l ↦ ?_
    have hla : 0 < ‖(l : ℂ) - a‖ := norm_le_of_ne l.property.2
    have : 0 < ‖z - l‖ := norm_pos_iff.2 (ne_of_zero hgz l.property.1)
    have h1 : ‖(l : ℂ) - a‖ ≤ C * ‖z - l‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact (hcell a ha).2.2.2 z hz l l.property.1 l.property.2
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, dist_comm, dist_eq_norm, pow_succ]
    calc ‖d l‖ * ‖z - a‖ ^ N / (‖(l : ℂ) - a‖ ^ N * ‖z - l‖)
        ≤ ‖d l‖ * (R₁ * ρa) ^ N / (‖(l : ℂ) - a‖ ^ N * (‖(l : ℂ) - a‖ / C)) := by
          gcongr
          rwa [div_le_iff₀' hC]
      _ = _ := by
          field_simp
  have hP : ‖∑ j ∈ Finset.range N, σ j * (z - a) ^ j‖ ≤
      (∑ j ∈ Finset.range N, R₁ ^ j) * Sg1 := by
    rw [hSg1, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun j hj ↦ ?_
    rw [norm_mul, norm_pow]
    calc ‖σ j‖ * ‖z - a‖ ^ j ≤ ‖σ j‖ * (R₁ * ρa) ^ j := by gcongr
      _ = R₁ ^ j * (ρa ^ j * ‖σ j‖) := by ring
      _ ≤ _ := by
          gcongr
          exact Finset.single_le_sum (f := fun j ↦ R₁ ^ j) (fun _ _ ↦ by positivity) hj
  rw [lagrangeSum_eq ha hgz, norm_mul]
  have h1 : ‖d a / (z - a)‖ * (‖g z‖ * Real.exp (-φ z)) ≤ C₀ * A * (‖d a‖ / ρa) := by
    rw [norm_div]
    refine (mul_le_mul_of_nonneg_left hG1 (by positivity)).trans_eq ?_
    have : ‖z - a‖ ≠ 0 := norm_ne_zero_iff.2 hza
    field_simp
  calc ‖g z‖ * ‖d a / (z - a) + tailSeries g d a N z -
          ∑ j ∈ Finset.range N, σ j * (z - a) ^ j‖ * Real.exp (-φ z)
      ≤ ‖g z‖ * (‖d a / (z - a)‖ + ‖tailSeries g d a N z‖ +
          ‖∑ j ∈ Finset.range N, σ j * (z - a) ^ j‖) * Real.exp (-φ z) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = ‖d a / (z - a)‖ * (‖g z‖ * Real.exp (-φ z)) + (‖g z‖ * Real.exp (-φ z)) *
          (‖tailSeries g d a N z‖ + ‖∑ j ∈ Finset.range N, σ j * (z - a) ^ j‖) := by ring
    _ ≤ C₀ * A * (‖d a‖ / ρa) + C₀ * A * R₁ *
          ((R₁ * ρa) ^ N * C * Sg2 + (∑ j ∈ Finset.range N, R₁ ^ j) * Sg1) := by
        gcongr
    _ ≤ K * (‖d a‖ / ρa + Sg1 + ρa ^ N * Sg2) := by
        set S := ∑ j ∈ Finset.range N, R₁ ^ j
        set X := ‖d a‖ / ρa
        set Y := ρa ^ N * Sg2 with hY
        have hY0 : 0 ≤ Y := by positivity
        have e : (R₁ * ρa) ^ N * C * Sg2 = R₁ ^ N * C * Y := by
          rw [hY, mul_pow]; ring
        rw [e]
        have : 0 ≤ C₀ * A * R₁ := by positivity
        have h3 : R₁ ^ N * C * Y + S * Sg1 ≤ (1 + R₁ ^ N * C + S) * (Sg1 + Y) := by
          have : 0 ≤ R₁ ^ N * C := by positivity
          nlinarith
        have h4 : C₀ * A ≤ K := by
          have : 0 ≤ C₀ * A * R₁ * (1 + R₁ ^ N * C + S) := by positivity
          linarith
        have h5 : C₀ * A * R₁ * (1 + R₁ ^ N * C + S) ≤ K := by
          have : 0 ≤ C₀ * A := by positivity
          linarith
        calc C₀ * A * X + C₀ * A * R₁ * (R₁ ^ N * C * Y + S * Sg1)
            ≤ K * X + C₀ * A * R₁ * ((1 + R₁ ^ N * C + S) * (Sg1 + Y)) := by gcongr
          _ = K * X + C₀ * A * R₁ * (1 + R₁ ^ N * C + S) * (Sg1 + Y) := by ring
          _ ≤ K * X + K * (Sg1 + Y) := by
              gcongr
          _ = K * (X + Sg1 + Y) := by ring

end FockTraces
