/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Lattice
public import MarcoMassanedaOrtega.Examples

/-!
# `A_p` weights and the example `|z|^β` (Sections 2 and 5)

The condition (17), the weights `ρ^{p-2}` that are not `A_p`, and the bound `t ≤ β/2` for the
exponent of Lemma 3 when `φ(z) = |z|^β`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- The equivalence of (16), for `ω = ρ^{p-2}`, and (17): with `dν = ρ⁻² dm` and `1/p + 1/q = 1`,
`(1/|D|) (∫_D ρ^p dν)^{1/p} (∫_D ρ^q dν)^{1/q} ≤ A` for all the discs `D`. -/
theorem isMuckenhoupt_iff {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    IsMuckenhoupt p (fun z ↦ massRadius μ z ^ (p - 2)) ↔
      ∃ A : ℝ≥0, ∀ (a : ℂ) (r : ℝ), 0 < r →
        (∫⁻ z in ball a r, ENNReal.ofReal (massRadius μ z ^ p) ∂(sigmaMeasure μ)) ^ (1 / p) *
          (∫⁻ z in ball a r, ENNReal.ofReal (massRadius μ z ^ q) ∂(sigmaMeasure μ)) ^ (1 / q) ≤
            A * volume (ball a r) := by
  sorry

/-- (17) is symmetric in `p` and `q`. -/
theorem isMuckenhoupt_symm {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    IsMuckenhoupt p (fun z ↦ massRadius μ z ^ (p - 2)) ↔
      IsMuckenhoupt q fun z ↦ massRadius μ z ^ (q - 2) := by
  sorry

/-- (17) is trivially satisfied if `p = 2`. -/
theorem isMuckenhoupt_two (μ : Measure ℂ) :
    IsMuckenhoupt 2 fun z ↦ massRadius μ z ^ (2 - 2 : ℝ) := by
  sorry

/-- (17) is satisfied for all `p` if `ρ ≃ 1`. -/
theorem isMuckenhoupt_of_bounds {μ : Measure ℂ} {A : ℝ} (hA : 0 < A)
    (h : ∀ z, A⁻¹ ≤ massRadius μ z ∧ massRadius μ z ≤ A) {p : ℝ} (hp : 1 < p) :
    IsMuckenhoupt p fun z ↦ massRadius μ z ^ (p - 2) := by
  sorry

/-- The example of Section 5: for `φ(z) = |z|^β`, `1/p + 1/q = 1` and `q - βq/2 + β < 0`, the weight
`ρ^{p-2}` is not an `A_p` weight.  The condition implies `p < 2`.  (The displays of the paper
for this example have two misprints.) -/
theorem not_isMuckenhoupt_rpow {β p q : ℝ} (hβ : 0 < β) (hpq : p.HolderConjugate q)
    (h : q - β * q / 2 + β < 0) :
    ¬ IsMuckenhoupt p fun z ↦ massRadius (rpowDensity β) z ^ (p - 2) := by
  sorry

/-- For every `p ≠ 2`, `1 < p < ∞`, there is a doubling weight for which `ρ^{p-2}` is not an `A_p`
weight. -/
theorem exists_not_isMuckenhoupt {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ ∧
      ¬ IsMuckenhoupt p fun z ↦ massRadius μ z ^ (p - 2) := by
  sorry

/-- The remark after Lemma 3: for `φ(z) = |z|^β` the exponent of Lemma 3 satisfies `t ≤ β/2`. -/
theorem IsLemma3Exponent.le_half_of_rpow {β t : ℝ} (hβ : 0 < β)
    (ht : IsLemma3Exponent (rpowDensity β) t) : t ≤ β / 2 := by
  sorry

end FockTraces
