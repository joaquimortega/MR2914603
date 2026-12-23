/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Integrals

/-!
# Comparable gauges

Adapted from MR2006561 (`MarcoMassanedaOrtega/Corona.lean`), see `VENDORED_D.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO

/-! ## Gauges and rectangles -/

/-- A *gauge* on `ℂ` comparable to the Euclidean norm with constant `c ≥ 1`: positively
homogeneous, symmetric, subadditive and `c⁻¹ ‖w‖ ≤ N w ≤ c ‖w‖`.  Its balls are the discs
(`N = ‖·‖`) or the rectangles `Q^t_α` of Remark 4 (`N = rectGauge α`). -/
structure IsComparableGauge (N : ℂ → ℝ) (c : ℝ) : Prop where
  one_le : 1 ≤ c
  smul : ∀ (t : ℝ) (w : ℂ), 0 ≤ t → N (t * w) = t * N w
  neg : ∀ w : ℂ, N (-w) = N w
  add_le : ∀ v w : ℂ, N (v + w) ≤ N v + N w
  norm_le : ∀ w : ℂ, ‖w‖ ≤ c * N w
  le_norm : ∀ w : ℂ, N w ≤ c * ‖w‖

/-! ### Elementary properties of comparable gauges (implementation helpers, blueprint §3.1) -/

namespace IsComparableGauge

variable {N : ℂ → ℝ} {c : ℝ}

theorem pos_const (hN : IsComparableGauge N c) : 0 < c := by
  linarith [hN.one_le]

theorem zero (hN : IsComparableGauge N c) : N 0 = 0 := by
  have := hN.smul 0 0 le_rfl
  rwa [ofReal_zero, zero_mul, zero_mul] at this

/-- The reverse triangle inequality `|N(a) - N(b)| ≤ N(a - b)`. -/
theorem abs_sub_le (hN : IsComparableGauge N c) (a b : ℂ) : |N a - N b| ≤ N (a - b) := by
  have h1 : N a ≤ N (a - b) + N b := by
    have := hN.add_le (a - b) b
    rwa [sub_add_cancel] at this
  have h2 : N b ≤ N (b - a) + N a := by
    have := hN.add_le (b - a) a
    rwa [sub_add_cancel] at this
  have h3 : N (b - a) = N (a - b) := by rw [← neg_sub, hN.neg]
  rw [abs_le]
  constructor <;> linarith

theorem lipschitzWith (hN : IsComparableGauge N c) : LipschitzWith (Real.toNNReal c) N := by
  refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hN.pos_const.le]
  exact (hN.abs_sub_le v w).trans (hN.le_norm _)

theorem continuous (hN : IsComparableGauge N c) : Continuous N :=
  hN.lipschitzWith.continuous

end IsComparableGauge

end MMO
