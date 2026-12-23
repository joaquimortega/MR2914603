/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.DiscreteBeurling.Summable
public import FockTraces.Muckenhoupt
public import FockTraces.Potentials

/-!
# The discrete Beurling–Ahlfors transform (Theorem 15)

The operator `B_{λ'}(d) = ∑_{λ ≠ λ'} d_λ/(λ' - λ)²` of (18) is bounded from `ℓ^p(ρ⁻¹)` to
`ℓ^p(ρ)` if `ρ^{p-2}` is an `A_p` weight.

The proof is split in `FockTraces.DiscreteBeurling.Finite` (the bound for finite sums, from the
weighted bound of the Beurling–Ahlfors transform) and `FockTraces.DiscreteBeurling.Summable`
(absolute convergence).

## Implementation notes

The passage from finite sums to `d ∈ ℓ^p(ρ⁻¹)` is a limit along the finite subsets for each of
finitely many `b`; no dominated convergence or Fatou lemma is needed.  The statement holds for all
`1 < p < ∞` under the `A_p` condition alone.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- **Theorem 15.** Let `1 < p < ∞` and let `ρ^{p-2}` be an `A_p` weight.  For `d ∈ ℓ^p(ρ⁻¹)` the
sums (18) converge absolutely, and `d ↦ (B_{λ'}(d))_{λ'}` is bounded from `ℓ^p(ρ⁻¹)` to `ℓ^p(ρ)`.
For `p > 2` the paper assumes in addition that `t > 1/2`; this hypothesis is not needed. -/
theorem theorem15 {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ}
    (hΛ : IsRhoSeparated μ Λ) {p : ℝ} (hp : 1 < p)
    (hA : IsMuckenhoupt p fun z ↦ massRadius μ z ^ (p - 2)) :
    ∃ C : ℝ≥0, ∀ d : ℂ → ℂ, ∑' l : Λ, ENNReal.ofReal ((‖d l‖ / massRadius μ l) ^ p) < ∞ →
      (∀ b ∈ Λ, Summable fun l : ↥(Λ \ {b}) ↦ ‖d l / (b - l) ^ 2‖) ∧
      ∑' b : Λ, ENNReal.ofReal
          ((massRadius μ b * ‖∑' l : ↥(Λ \ {(b : ℂ)}), d l / ((b : ℂ) - l) ^ 2‖) ^ p) ≤
        C * ∑' l : Λ, ENNReal.ofReal ((‖d l‖ / massRadius μ l) ^ p) := by
  classical
  obtain ⟨C, hC⟩ := exists_tsum_finset_le hμ hΛ hp hA
  refine ⟨C, fun d hd ↦ ⟨fun b hb ↦ summable_norm_div_sq hμ hΛ hp hA hd hb, ?_⟩⟩
  have hp0 : 0 ≤ p := by linarith
  set g : ℂ → ℂ → ℂ := fun b ↦ (Λ \ {b}).indicator fun l ↦ d l / (b - l) ^ 2
  -- the finite partial sums
  have hfin (b : ℂ) (s : Finset ℂ) :
      ∑ l ∈ s, g b l = ∑ l ∈ (s.filter (· ∈ Λ)).erase b, d l / (b - l) ^ 2 := by
    have h : (s.filter (· ∈ Λ)).erase b = s.filter (· ∈ Λ \ {b}) := by
      ext l
      simp only [Finset.mem_erase, Finset.mem_filter, Set.mem_sdiff, mem_singleton_iff]
      tauto
    rw [h, Finset.sum_filter]
    exact Finset.sum_congr rfl fun l _ ↦ indicator_apply _ _ _
  have hlim (b : Λ) : Tendsto (fun s : Finset ℂ ↦ ∑ l ∈ s, g b l) atTop
      (𝓝 (∑' l : ↥(Λ \ {(b : ℂ)}), d l / ((b : ℂ) - l) ^ 2)) :=
    hasSum_subtype_iff_indicator.1
      (summable_norm_div_sq hμ hΛ hp hA hd b.property).of_norm.hasSum
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun t ↦ ?_
  have ht : Tendsto (fun s : Finset ℂ ↦ ∑ b ∈ t,
      ENNReal.ofReal ((massRadius μ b * ‖∑ l ∈ s, g b l‖) ^ p)) atTop
      (𝓝 (∑ b ∈ t, ENNReal.ofReal
        ((massRadius μ b * ‖∑' l : ↥(Λ \ {(b : ℂ)}), d l / ((b : ℂ) - l) ^ 2‖) ^ p))) :=
    tendsto_finsetSum _ fun b _ ↦ ENNReal.tendsto_ofReal
      (((hlim b).norm.const_mul _).rpow_const (Or.inr hp0))
  refine le_of_tendsto' ht fun s ↦ ?_
  have hs : ↑(s.filter (· ∈ Λ)) ⊆ Λ := fun l hl ↦ (Finset.mem_filter.1 hl).2
  simp only [hfin]
  refine (sum_le_tsum t).trans ((hC _ hs d).trans ?_)
  gcongr
  rw [← Finset.tsum_subtype (s.filter (· ∈ Λ))
    fun l ↦ ENNReal.ofReal ((‖d l‖ / massRadius μ l) ^ p)]
  exact tsum_mono_subtype (fun l ↦ ENNReal.ofReal ((‖d l‖ / massRadius μ l) ^ p)) hs

end FockTraces
