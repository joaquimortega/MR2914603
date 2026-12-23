/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Lattice

/-!
# Calculus of principal values

Elementary properties of `HasPVSum Λ a s` for a set `Λ` with finitely many points in every disc.
The zeros of a multiplier are such a set (`IsMultiplier.finite_inter_ball_of_subset`) and are
simple.  Also here: the identity (13) of the paper (`one_div_sub_add_sum_pow_div`) and the
finiteness of sums and suprema of `ENNReal.ofReal`, used for the norms.
-/

open MeasureTheory Metric Set Filter Topology MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- A set of zeros of a multiplier has finitely many points in every disc. -/
theorem IsMultiplier.finite_inter_ball_of_subset {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {Λ : Set ℂ}
    (hΛ : Λ ⊆ zeroSet g) (R : ℝ) : (Λ ∩ ball 0 R).Finite := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  exact (finite_inter_closedBall hμ hg.separated 0 R).subset
    (inter_subset_inter hΛ ball_subset_closedBall)

/-- The zeros of a multiplier are simple. -/
theorem IsMultiplier.deriv_ne_zero_of_mem {φ : ℂ → ℝ} {μ : Measure ℂ} {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) (hφ : IsDoublingWeight φ μ) :
    ∀ l ∈ zeroSet g, deriv g l ≠ 0 := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨C, R, δ, hb⟩ := hg.exists_bounds hφ
  intro l hl
  have hC : 0 < C := one_pos.trans_le hb.one_le
  have hρ := hμ.massRadius_pos l
  exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hb.le_deriv l hl))

/-- The identity (13) of the paper. -/
theorem one_div_sub_add_sum_pow_div {w u : ℂ} (hu : u ≠ 0) (hwu : w - u ≠ 0) (m : ℕ) :
    1 / (w - u) + ∑ j ∈ Finset.range m, w ^ j / u ^ (j + 1) = w ^ m / (u ^ m * (w - u)) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    field_simp
    ring

/-- A series of nonnegative numbers is finite in `ℝ≥0∞` if and only if it converges. -/
theorem tsum_ofReal_lt_top_iff {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑' i, ENNReal.ofReal (f i) < ∞ ↔ Summable f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.tsum_ofReal_lt_top⟩
  exact (ENNReal.summable_toReal h.ne).congr fun i ↦ ENNReal.toReal_ofReal (hf i)

/-- The supremum of the numbers `ENNReal.ofReal (f i)` is finite if and only if `f` is bounded
above. -/
theorem iSup_ofReal_lt_top_iff {ι : Type*} (f : ι → ℝ) :
    ⨆ i, ENNReal.ofReal (f i) < ∞ ↔ ∃ M : ℝ, ∀ i, f i ≤ M := by
  constructor
  · intro h
    refine ⟨(⨆ i, ENNReal.ofReal (f i)).toReal, fun i ↦ ?_⟩
    exact (ENNReal.ofReal_le_iff_le_toReal h.ne).1 (le_iSup (fun i ↦ ENNReal.ofReal (f i)) i)
  · rintro ⟨M, hM⟩
    exact (iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (hM i)).trans_lt ENNReal.ofReal_lt_top

variable {Λ : Set ℂ} {a b : ℂ → ℂ} {s t : ℂ}

/-- A principal value is unique. -/
theorem HasPVSum.unique (h : HasPVSum Λ a s) (h' : HasPVSum Λ a t) : s = t :=
  tendsto_nhds_unique h h'

/-- A principal value depends only on the terms indexed by `Λ`. -/
theorem HasPVSum.congr (h : HasPVSum Λ a s) (hab : ∀ l ∈ Λ, a l = b l) : HasPVSum Λ b s :=
  Tendsto.congr (fun _ ↦ finsum_mem_congr rfl fun l hl ↦ hab l hl.1) h

/-- The principal value of the zero series. -/
theorem hasPVSum_zero : HasPVSum Λ (fun _ ↦ 0) 0 := by
  simp [HasPVSum]

/-- Principal values are additive. -/
theorem HasPVSum.add (hΛ : ∀ R : ℝ, (Λ ∩ ball 0 R).Finite) (h : HasPVSum Λ a s)
    (h' : HasPVSum Λ b t) : HasPVSum Λ (fun l ↦ a l + b l) (s + t) :=
  (Tendsto.add h h').congr fun R ↦ (finsum_mem_add_distrib (hΛ R)).symm

/-- A constant factor of a principal value. -/
theorem HasPVSum.const_mul (hΛ : ∀ R : ℝ, (Λ ∩ ball 0 R).Finite) (c : ℂ)
    (h : HasPVSum Λ a s) : HasPVSum Λ (fun l ↦ c * a l) (c * s) :=
  (Tendsto.const_mul c h).congr fun R ↦ by
    rw [finsum_mem_eq_finite_toFinset_sum _ (hΛ R), finsum_mem_eq_finite_toFinset_sum _ (hΛ R),
      Finset.mul_sum]

/-- Principal values commute with subtraction. -/
theorem HasPVSum.sub (hΛ : ∀ R : ℝ, (Λ ∩ ball 0 R).Finite) (h : HasPVSum Λ a s)
    (h' : HasPVSum Λ b t) : HasPVSum Λ (fun l ↦ a l - b l) (s - t) := by
  simpa [sub_eq_add_neg] using h.add hΛ (h'.const_mul hΛ (-1))

/-- Principal values commute with finite sums. -/
theorem HasPVSum.finsetSum (hΛ : ∀ R : ℝ, (Λ ∩ ball 0 R).Finite) {ι : Type*} (F : Finset ι)
    {a : ι → ℂ → ℂ} {s : ι → ℂ} (h : ∀ i ∈ F, HasPVSum Λ (a i) (s i)) :
    HasPVSum Λ (fun l ↦ ∑ i ∈ F, a i l) (∑ i ∈ F, s i) := by
  induction F using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using hasPVSum_zero
  | cons i F hi ih =>
    simp only [Finset.sum_cons]
    exact (h i (Finset.mem_cons_self i F)).add hΛ
      (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj))

/-- An absolutely convergent series has its sum as principal value. -/
theorem hasPVSum_of_summable (hΛ : ∀ R : ℝ, (Λ ∩ ball 0 R).Finite)
    (h : Summable fun l : Λ ↦ a l) : HasPVSum Λ a (∑' l : Λ, a l) := by
  classical
  let F : ℝ → Finset Λ := fun R ↦ (hΛ R).toFinset.subtype (· ∈ Λ)
  have hF : Tendsto F atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun R R' hR l hl ↦ ?_) fun l ↦ ?_
    · simp only [F, Finset.mem_subtype, Set.Finite.mem_toFinset] at hl ⊢
      exact ⟨hl.1, ball_subset_ball hR hl.2⟩
    · refine ⟨‖(l : ℂ)‖ + 1, ?_⟩
      simp [F]
  refine (h.hasSum.comp hF).congr fun R ↦ ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ (hΛ R)]
  exact Finset.sum_subtype_of_mem a fun x hx ↦ ((hΛ R).mem_toFinset.1 hx).1

/-- Leaving out the term of one point of `Λ`. -/
theorem HasPVSum.erase_point (hΛ : ∀ R : ℝ, (Λ ∩ ball 0 R).Finite) {c : ℂ} (hc : c ∈ Λ)
    (h : HasPVSum Λ a s) : HasPVSum (Λ \ {c}) a (s - a c) := by
  refine (Tendsto.sub_const h (a c)).congr' ?_
  filter_upwards [eventually_gt_atTop ‖c‖] with R hR
  have hset : Λ ∩ ball 0 R = insert c ((Λ \ {c}) ∩ ball 0 R) := by
    ext l
    rcases eq_or_ne l c with rfl | hl
    · simp [hc, hR]
    · simp [hl]
  have hfin : ((Λ \ {c}) ∩ ball 0 R).Finite :=
    (hΛ R).subset (inter_subset_inter_left _ sdiff_subset)
  have hc' : c ∉ (Λ \ {c}) ∩ ball 0 R := fun h' ↦ h'.1.2 rfl
  rw [hset, finsum_mem_insert _ hc' hfin, add_sub_cancel_left]

/-- Putting back the term of one point of `Λ`. -/
theorem HasPVSum.insert_point (hΛ : ∀ R : ℝ, (Λ ∩ ball 0 R).Finite) {c : ℂ} (hc : c ∈ Λ)
    (h : HasPVSum (Λ \ {c}) a s) : HasPVSum Λ a (a c + s) := by
  refine (Tendsto.const_add (a c) h).congr' ?_
  filter_upwards [eventually_gt_atTop ‖c‖] with R hR
  have hset : Λ ∩ ball 0 R = insert c ((Λ \ {c}) ∩ ball 0 R) := by
    ext l
    by_cases hl : l = c
    · subst hl
      simp [hc, hR]
    · simp [hl]
  rw [hset, finsum_mem_insert]
  · simp
  · exact (hΛ R).subset (inter_subset_inter_left _ sdiff_subset)

end FockTraces
