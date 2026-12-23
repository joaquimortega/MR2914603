/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Main
public import FockTraces.Multiplier

/-!
# The classical space (Theorem 2)

Theorem 2, for the square lattice `Λ = √(π/2) (ℤ + iℤ)` with its Weierstrass `σ`-function, and for
the zeros of the functions `τ` with similar growth.  It follows from Theorems 9–13 with
`φ(z) = |z|²`, for which `ρ` is constant.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- `Z(σ) = √(π/2) (ℤ + iℤ)`, and `|σ(z)| ≃ e^{|z|²} d(z, Λ)`. -/
theorem isSigmaType_sigma : IsSigmaType sigma ∧ zeroSet sigma = squareLattice := by
  sorry

/-- The functions `τ` are the multipliers of `φ(z) = |z|²`, for which `Δφ = 4 dm`. -/
theorem isSigmaType_iff_isMultiplier {τ : ℂ → ℂ} :
    IsSigmaType τ ↔ IsMultiplier (fun z ↦ ‖z‖ ^ 2) ((4 : ℝ≥0∞) • volume) τ := by
  sorry

/-- There are many functions `τ`: one of the zeros can be prescribed. -/
theorem exists_isSigmaType (z₀ : ℂ) : ∃ τ : ℂ → ℂ, IsSigmaType τ ∧ τ z₀ = 0 := by
  sorry

/-- **Theorem 2**, `p = 1`, for the functions `τ`. -/
theorem theorem2_tau_one {τ : ℂ → ℂ} (hτ : IsSigmaType τ) (c : ℂ → ℂ) :
    (∃ f, MemBargmann 1 f ∧ ∀ l ∈ zeroSet τ, f l = c l) ↔
      Summable (fun l : zeroSet τ ↦ ‖c l‖ * Real.exp (-‖(l : ℂ)‖ ^ 2)) ∧
      Summable (fun b : zeroSet τ ↦
        ‖∑' l : ↥(zeroSet τ \ {(b : ℂ)}), c l / (deriv τ l * ((l : ℂ) - b))‖) ∧
      Summable (fun b : zeroSet τ ↦
        ‖∑' l : ↥(zeroSet τ \ {(b : ℂ)}), c l / (deriv τ l * ((l : ℂ) - b) ^ 2)‖) := by
  sorry

/-- **Theorem 2**, `1 < p < ∞`, for the functions `τ`. -/
theorem theorem2_tau_rpow {τ : ℂ → ℂ} (hτ : IsSigmaType τ) {p : ℝ} (hp : 1 < p) (c : ℂ → ℂ) :
    (∃ f, MemBargmann p f ∧ ∀ l ∈ zeroSet τ, f l = c l) ↔
      Summable (fun l : zeroSet τ ↦ ‖c l‖ ^ p * Real.exp (-(p * ‖(l : ℂ)‖ ^ 2))) ∧
      ∃ S : ℂ → ℂ, HasTransform τ (zeroSet τ) c 1 S ∧
        Summable fun b : zeroSet τ ↦ ‖S b‖ ^ p := by
  sorry

/-- **Theorem 2**, `p = ∞`, for the functions `τ`.  The conditions contain `c₀` and `τ'(0)`, so
`τ(0) = 0` is assumed. -/
theorem theorem2_tau_top {τ : ℂ → ℂ} (hτ : IsSigmaType τ) (h0 : τ 0 = 0) (c : ℂ → ℂ) :
    (∃ f, MemBargmannTop f ∧ ∀ l ∈ zeroSet τ, f l = c l) ↔
      (∃ M : ℝ, ∀ l ∈ zeroSet τ, ‖c l‖ * Real.exp (-‖l‖ ^ 2) ≤ M) ∧
      RegularizedBounded τ (zeroSet τ) c ∧
      ∃ S : ℂ → ℂ, HasTransform τ (zeroSet τ) c 2 S ∧ ∃ M : ℝ, ∀ b ∈ zeroSet τ, ‖S b‖ ≤ M := by
  sorry

/-- **Theorem 2**, `p = 1`. -/
theorem theorem2_one (c : ℂ → ℂ) :
    (∃ f, MemBargmann 1 f ∧ ∀ l ∈ squareLattice, f l = c l) ↔
      Summable (fun l : squareLattice ↦ ‖c l‖ * Real.exp (-‖(l : ℂ)‖ ^ 2)) ∧
      Summable (fun b : squareLattice ↦
        ‖∑' l : ↥(squareLattice \ {(b : ℂ)}), c l / (deriv sigma l * ((l : ℂ) - b))‖) ∧
      Summable (fun b : squareLattice ↦
        ‖∑' l : ↥(squareLattice \ {(b : ℂ)}), c l / (deriv sigma l * ((l : ℂ) - b) ^ 2)‖) := by
  sorry

/-- **Theorem 2**, `1 < p < ∞`. -/
theorem theorem2_rpow {p : ℝ} (hp : 1 < p) (c : ℂ → ℂ) :
    (∃ f, MemBargmann p f ∧ ∀ l ∈ squareLattice, f l = c l) ↔
      Summable (fun l : squareLattice ↦ ‖c l‖ ^ p * Real.exp (-(p * ‖(l : ℂ)‖ ^ 2))) ∧
      ∃ S : ℂ → ℂ, HasTransform sigma squareLattice c 1 S ∧
        Summable fun b : squareLattice ↦ ‖S b‖ ^ p := by
  sorry

/-- **Theorem 2**, `p = ∞`. -/
theorem theorem2_top (c : ℂ → ℂ) :
    (∃ f, MemBargmannTop f ∧ ∀ l ∈ squareLattice, f l = c l) ↔
      (∃ M : ℝ, ∀ l ∈ squareLattice, ‖c l‖ * Real.exp (-‖l‖ ^ 2) ≤ M) ∧
      RegularizedBounded sigma squareLattice c ∧
      ∃ S : ℂ → ℂ, HasTransform sigma squareLattice c 2 S ∧
        ∃ M : ℝ, ∀ b ∈ squareLattice, ‖S b‖ ≤ M := by
  sorry

end FockTraces
