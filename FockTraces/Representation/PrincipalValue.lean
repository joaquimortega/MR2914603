/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Defs

/-!
# Calculus of principal values

Elementary properties of `HasPVSum Λ a s` for a set `Λ` with finitely many points in every disc.
-/

open Metric Set Filter Topology

@[expose] public noncomputable section

namespace FockTraces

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
  classical
  induction F using Finset.induction with
  | empty => simpa using hasPVSum_zero
  | insert i F hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i F)).add hΛ
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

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
