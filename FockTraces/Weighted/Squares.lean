/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Defs
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Decomposition

/-!
# Dyadic squares of the complex plane

The dyadic cubes of `Fin 2 → ℝ` of Tau Ceti, transported to `ℂ` by the volume preserving
equivalence `Complex.measurableEquivPi`: centre, side, the disc `Q* = D(c, 8ℓ)`, and the
Calderón–Zygmund squares of the indicator of a set.
-/

open MeasureTheory Metric Set Complex TauCeti
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- A dyadic square is recorded by its level and its position. -/
abbrev DSquare : Type := ℤ × (Fin 2 → ℤ)

/-- The dyadic square of level `q.1` at position `q.2`, as a subset of `ℂ`. -/
def dyadicSquare (q : DSquare) : Set ℂ := measurableEquivPi ⁻¹' dyadicCube q.1 q.2

/-- The side `2 ^ q.1` of a dyadic square. -/
def squareSide (q : DSquare) : ℝ := 2 ^ q.1

/-- The centre of a dyadic square. -/
def squareCentre (q : DSquare) : ℂ :=
  ⟨((q.2 0 : ℝ) + 2⁻¹) * squareSide q, ((q.2 1 : ℝ) + 2⁻¹) * squareSide q⟩

/-- The disc `Q* = D(c, 8ℓ)` around a dyadic square. -/
def squareStar (q : DSquare) : Set ℂ := ball (squareCentre q) (8 * squareSide q)

/-- The Calderón–Zygmund squares of the indicator of `E` at height `1/8`. -/
def czSquares (E : Set ℂ) : Set DSquare :=
  calderonZygmundCubes ((measurableEquivPi.symm ⁻¹' E).indicator 1) 8⁻¹

theorem squareSide_pos (q : DSquare) : 0 < squareSide q := sorry

theorem measurableSet_dyadicSquare (q : DSquare) : MeasurableSet (dyadicSquare q) := sorry

theorem volume_dyadicSquare (q : DSquare) :
    volume (dyadicSquare q) = ENNReal.ofReal (squareSide q ^ 2) := sorry

theorem volume_dyadicSquare_pos (q : DSquare) : 0 < volume (dyadicSquare q) := sorry

theorem volume_dyadicSquare_ne_top (q : DSquare) : volume (dyadicSquare q) ≠ ∞ := sorry

theorem volume_squareStar (q : DSquare) :
    volume (squareStar q) = ENNReal.ofReal (64 * Real.pi) * volume (dyadicSquare q) := sorry

theorem dist_squareCentre_le {q : DSquare} {z : ℂ} (hz : z ∈ dyadicSquare q) :
    dist z (squareCentre q) ≤ squareSide q := sorry

theorem dyadicSquare_subset_squareStar (q : DSquare) : dyadicSquare q ⊆ squareStar q := sorry

theorem squareStar_subset {p q : DSquare} (h : dyadicSquare p ⊆ dyadicSquare q)
    (hl : p.1 < q.1) : squareStar p ⊆ squareStar q := sorry

variable {E : Set ℂ} {q p : DSquare}

theorem czSquares_subset (hE : MeasurableSet E) (hsub : E ⊆ dyadicSquare q)
    (hvol : volume E ≤ volume (dyadicSquare q) / 16) (hp : p ∈ czSquares E) :
    dyadicSquare p ⊆ dyadicSquare q ∧ p.1 < q.1 := sorry

theorem volume_inter_czSquares_le (hE : MeasurableSet E) (hp : p ∈ czSquares E) :
    volume (E ∩ dyadicSquare p) ≤ volume (dyadicSquare p) / 2 := sorry

theorem pairwiseDisjoint_czSquares (E : Set ℂ) :
    (czSquares E).PairwiseDisjoint dyadicSquare := sorry

theorem tsum_volume_czSquares_le (hE : MeasurableSet E) :
    ∑' p : czSquares E, volume (dyadicSquare p) ≤ 8 * volume E := sorry

theorem ae_mem_biUnion_czSquares (hE : MeasurableSet E) (hfin : volume E ≠ ∞) :
    ∀ᵐ x, x ∈ E → x ∈ ⋃ p ∈ czSquares E, dyadicSquare p := sorry

end FockTraces
