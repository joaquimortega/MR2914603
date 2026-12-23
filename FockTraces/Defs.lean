/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import MarcoMassanedaOrtega.Defs
public import WeightedFock.Defs

/-!
# Definitions

J. Buckley, X. Massaneda and J. Ortega-Cerdà, *Traces of functions in Fock spaces on lattices of
critical density*, Bull. Lond. Math. Soc. **44** (2012), 222–240.

The weight is a pair `(φ, μ)` with `MMO.IsDoublingWeight φ μ`: `φ` is continuous and subharmonic on
`ℂ`, `Δφ = μ` in the sense of distributions, and `μ` is a nonzero doubling measure.
`ρ = AnalysisToolkit.massRadius μ`, `d_φ = WeightedFock.phiDist μ`, and the space `F^p_φ` is
`MMO.MemFock φ μ p`.  A sequence is a set `Λ ⊆ ℂ`, and the values `c` on `Λ` are given by a function
`c : ℂ → ℂ` of which only the restriction to `Λ` matters.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-! ## Multipliers and critical lattices (Theorem 7) -/

/-- The zero set `Z(g)`. -/
def zeroSet (g : ℂ → ℂ) : Set ℂ := {z | g z = 0}

/-- The distance `d_φ(z, Λ)` from a point to a set. -/
def phiInfDist (μ : Measure ℂ) (z : ℂ) (Λ : Set ℂ) : ℝ := ⨅ l : Λ, phiDist μ z l

/-- `g` is a *multiplier* associated to `φ` (Theorem 7): it is entire, its zero set is
`ρ`-separated, `sup_z d_φ(z, Z(g)) < ∞`, and `|g(z)| ≃ e^{φ(z)} d_φ(z, Z(g))`.  The zero set is then
a *critical lattice*. -/
structure IsMultiplier (φ : ℂ → ℝ) (μ : Measure ℂ) (g : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ g
  separated : IsRhoSeparated μ (zeroSet g)
  dense : ∃ R : ℝ, ∀ z, ∃ l ∈ zeroSet g, phiDist μ z l ≤ R
  growth : ∃ C : ℝ, 0 < C ∧ ∀ z,
    C⁻¹ * (Real.exp (φ z) * phiInfDist μ z (zeroSet g)) ≤ ‖g z‖ ∧
      ‖g z‖ ≤ C * (Real.exp (φ z) * phiInfDist μ z (zeroSet g))

/-- The inequality of Lemma 3 with the exponent `t ∈ (0, 1)`:
`ρ(z)/ρ(ζ) ≲ (|z - ζ|/ρ(ζ))^{1-t}` if `ζ ∉ D(z)`. -/
def IsLemma3Exponent (μ : Measure ℂ) (t : ℝ) : Prop :=
  0 < t ∧ t < 1 ∧ ∃ C : ℝ, ∀ z ζ : ℂ, ζ ∉ ball z (massRadius μ z) →
    massRadius μ z / massRadius μ ζ ≤ C * (dist z ζ / massRadius μ ζ) ^ (1 - t)

/-! ## Principal values and the conditions of the theorems -/

/-- `s` is the principal value of `∑_{λ ∈ Λ} a_λ`, the limit of the sums over `|λ| < R` as
`R → ∞`. -/
def HasPVSum (Λ : Set ℂ) (a : ℂ → ℂ) (s : ℂ) : Prop :=
  Tendsto (fun R : ℝ ↦ ∑ᶠ l ∈ Λ ∩ ball 0 R, a l) atTop (𝓝 s)

/-- `S λ' = p.v. ∑_{λ ∈ Λ, λ ≠ λ'} c_λ / (g'(λ) (λ - λ')^n)` for every `λ' ∈ Λ`; in particular all
these principal values exist. -/
def HasTransform (g : ℂ → ℂ) (Λ : Set ℂ) (c : ℂ → ℂ) (n : ℕ) (S : ℂ → ℂ) : Prop :=
  ∀ b ∈ Λ, HasPVSum (Λ \ {b}) (fun l ↦ c l / (deriv g l * (l - b) ^ n)) (S b)

/-- The conditions (b), (c), (b') of Theorems 9–12: the principal values exist and
`∑_{λ' ∈ Λ} |ρ(λ')^{n-1} p.v. ∑_{λ ≠ λ'} c_λ / (g'(λ) (λ - λ')^n)|^p < ∞`.
Condition (b) is `n = 1`, and (c) is `n = 2`. -/
def TransformSummable (μ : Measure ℂ) (g : ℂ → ℂ) (Λ : Set ℂ) (p : ℝ) (c : ℂ → ℂ) (n : ℕ) : Prop :=
  ∃ S : ℂ → ℂ, HasTransform g Λ c n S ∧
    ∑' b : Λ, ENNReal.ofReal ((massRadius μ b ^ (n - 1) * ‖S b‖) ^ p) < ∞

/-- Condition (iii) of Theorem 13 for one `n`: the principal values exist and
`sup_{λ' ∈ Λ} |ρ(λ')^{n-1} p.v. ∑_{λ ≠ λ'} c_λ / (g'(λ) (λ - λ')^n)| < ∞`. -/
def TransformBounded (μ : Measure ℂ) (g : ℂ → ℂ) (Λ : Set ℂ) (c : ℂ → ℂ) (n : ℕ) : Prop :=
  ∃ S : ℂ → ℂ, HasTransform g Λ c n S ∧ ∃ M : ℝ, ∀ b ∈ Λ, massRadius μ b ^ (n - 1) * ‖S b‖ ≤ M

/-- Condition (ii) of Theorem 13: the principal values exist and
`sup_{λ' ≠ 0} |-c₀/(g'(0) λ') + p.v. ∑_{λ ≠ 0, λ'} (c_λ/g'(λ)) (1/(λ - λ') - 1/λ)| < ∞`. -/
def RegularizedBounded (g : ℂ → ℂ) (Λ : Set ℂ) (c : ℂ → ℂ) : Prop :=
  ∃ S : ℂ → ℂ, (∀ b ∈ Λ \ {0},
      HasPVSum (Λ \ {b, 0}) (fun l ↦ c l / deriv g l * (1 / (l - b) - 1 / l)) (S b)) ∧
    ∃ M : ℝ, ∀ b ∈ Λ \ {0}, ‖-c 0 / (deriv g 0 * b) + S b‖ ≤ M

/-! ## Muckenhoupt weights and the Beurling–Ahlfors transform (Section 5) -/

/-- `w` is a *Muckenhoupt `A_p` weight* on the plane (Definition 6, `q/p = 1/(p-1)`): it is
nonnegative, locally integrable, and
`(⨍_D w) (⨍_D w^{-1/(p-1)})^{p-1} ≤ A` for all the discs `D`. -/
def IsMuckenhoupt (p : ℝ) (w : ℂ → ℝ) : Prop :=
  (∀ z, 0 ≤ w z) ∧ LocallyIntegrable w volume ∧ ∃ A : ℝ≥0, ∀ (a : ℂ) (r : ℝ), 0 < r →
    (⨍⁻ z in ball a r, ENNReal.ofReal (w z)) *
      (⨍⁻ z in ball a r, ENNReal.ofReal (w z) ^ (-(1 / (p - 1)))) ^ (p - 1) ≤ A

/-- `u` is the Beurling–Ahlfors transform of `f` at `ζ`, with the normalization (15) of the paper:
`u = lim_{ε → 0} ∫_{ℂ ∖ D(ζ, ε)} f(z) / (ζ - z)² dm(z)`. -/
def HasBeurlingTransformAt (f : ℂ → ℂ) (ζ u : ℂ) : Prop :=
  Tendsto (fun ε : ℝ ↦ ∫ z in (ball ζ ε)ᶜ, f z / (ζ - z) ^ 2) (𝓝[>] 0) (𝓝 u)

/-! ## The classical space (Section 1) -/

/-- The square lattice `√(π/2) (ℤ + iℤ)`. -/
def squareLattice : Set ℂ :=
  {z | ∃ m n : ℤ, z = (Real.sqrt (Real.pi / 2) : ℂ) * ((m : ℂ) + (n : ℂ) * I)}

/-- The Weierstrass `σ`-function of the square lattice:
`σ(z) = z ∏_{λ ≠ 0} (1 - z/λ) exp(z/λ + z²/(2λ²))`. -/
def sigma (z : ℂ) : ℂ :=
  z * ∏' l : ↥(squareLattice \ {0}),
    (1 - z / (l : ℂ)) * exp (z / (l : ℂ) + 1 / 2 * (z ^ 2 / (l : ℂ) ^ 2))

/-- The Bargmann–Fock space `F^p`, `1 ≤ p < ∞`: entire functions with
`∫ |f|^p e^{-p|z|²} dm < ∞`. -/
def MemBargmann (p : ℝ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧
    ∫⁻ z : ℂ, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-(p * ‖z‖ ^ 2))) < ∞

/-- The Bargmann–Fock space `F^∞`: entire functions with `sup |f| e^{-|z|²} < ∞`. -/
def MemBargmannTop (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∃ M : ℝ, ∀ z, ‖f z‖ * Real.exp (-‖z‖ ^ 2) ≤ M

/-- The functions `τ` of the remark after Theorem 2: entire, with uniformly separated and
relatively dense zeros, and `|τ(z)| ≃ e^{|z|²} d(z, Z(τ))`. -/
structure IsSigmaType (τ : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ τ
  separated : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ zeroSet τ, ∀ b ∈ zeroSet τ, a ≠ b → δ ≤ dist a b
  dense : ∃ R : ℝ, ∀ z, ∃ l ∈ zeroSet τ, dist z l ≤ R
  growth : ∃ C : ℝ, 0 < C ∧ ∀ z,
    C⁻¹ * (Real.exp (‖z‖ ^ 2) * infDist z (zeroSet τ)) ≤ ‖τ z‖ ∧
      ‖τ z‖ ≤ C * (Real.exp (‖z‖ ^ 2) * infDist z (zeroSet τ))

/-- The upper uniform density `D⁺(Λ) = limsup_{r → ∞} sup_z #(Λ ∩ D̄(z, r)) / (π r²)` of
Theorem 1. -/
def upperUniformDensity (Λ : Set ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ⨆ z : ℂ, ((Λ ∩ closedBall z r).encard : ℝ≥0∞) /
    ENNReal.ofReal (Real.pi * r ^ 2)) atTop

end FockTraces
