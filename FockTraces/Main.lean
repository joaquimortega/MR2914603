/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.DiscreteBeurling
public import FockTraces.Necessity
public import FockTraces.Sufficiency

/-!
# The main theorems (Section 3)

`Λ = Z(g)` is the critical lattice of a multiplier `g` associated to `φ`.  Theorems 9–13 describe
the restrictions to `Λ` of the functions of `F^p_φ`, `1 ≤ p ≤ ∞`.

The hypothesis `0 ∈ Λ`, which the paper assumes throughout, is only needed in Theorem 13.  The
number `t` is any exponent for which the inequality of Lemma 3 holds.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- **Theorem 9.** There is `f ∈ F²_φ` with `f|Λ = c` if and only if
(i) `∑ |c_λ|² e^{-2φ(λ)} < ∞` and (ii) `∑_{λ'} |p.v. ∑_{λ ≠ λ'} c_λ/(g'(λ)(λ - λ'))|² < ∞`. -/
theorem theorem9 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) (c : ℂ → ℂ) :
    (∃ f, MemFock φ μ 2 f ∧ ∀ l ∈ zeroSet g, f l = c l) ↔
      seqNorm φ 2 (zeroSet g) c < ∞ ∧ TransformSummable μ g (zeroSet g) 2 c 1 := by
  sorry

/-- **Theorem 10.** There is `f ∈ F¹_φ` with `f|Λ = c` if and only if
(i) `∑ |c_λ| e^{-φ(λ)} < ∞`, (ii) `∑_{λ'} |∑_{λ ≠ λ'} c_λ/(g'(λ)(λ - λ'))| < ∞` and
(iii) `∑_{λ'} |ρ(λ') ∑_{λ ≠ λ'} c_λ/(g'(λ)(λ - λ')²)| < ∞`.  By (i) the inner series converge
absolutely: `summable_transform_one`. -/
theorem theorem10 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) (c : ℂ → ℂ) :
    (∃ f, MemFock φ μ 1 f ∧ ∀ l ∈ zeroSet g, f l = c l) ↔
      seqNorm φ 1 (zeroSet g) c < ∞ ∧
      Summable (fun b : zeroSet g ↦
        ‖∑' l : ↥(zeroSet g \ {(b : ℂ)}), c l / (deriv g l * ((l : ℂ) - b))‖) ∧
      Summable (fun b : zeroSet g ↦
        ‖(massRadius μ b : ℂ) *
          ∑' l : ↥(zeroSet g \ {(b : ℂ)}), c l / (deriv g l * ((l : ℂ) - b) ^ 2)‖) := by
  sorry

/-- The inner series of Theorem 10 converge absolutely under condition (i). -/
theorem summable_transform_one {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {c : ℂ → ℂ} (hc : seqNorm φ 1 (zeroSet g) c < ∞) {b : ℂ}
    (hb : b ∈ zeroSet g) {n : ℕ} (hn : 1 ≤ n) :
    Summable fun l : ↥(zeroSet g \ {b}) ↦ ‖c l / (deriv g l * ((l : ℂ) - b) ^ n)‖ := by
  sorry

/-- **Theorem 11(i).** Let `1 < p < 2` and let `ρ^{p-2}` be an `A_p` weight.  There is `f ∈ F^p_φ`
with `f|Λ = c` if and only if (a) `∑ |c_λ|^p e^{-pφ(λ)} < ∞` and
(b) `∑_{λ'} |p.v. ∑_{λ ≠ λ'} c_λ/(g'(λ)(λ - λ'))|^p < ∞`. -/
theorem theorem11_i {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hA : IsMuckenhoupt p fun z ↦ massRadius μ z ^ (p - 2)) (c : ℂ → ℂ) :
    (∃ f, MemFock φ μ (ENNReal.ofReal p) f ∧ ∀ l ∈ zeroSet g, f l = c l) ↔
      seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞ ∧
        TransformSummable μ g (zeroSet g) p c 1 := by
  sorry

/-- **Theorem 11(ii).** Let `1 < p < 2`.  There is `f ∈ F^p_φ` with `f|Λ = c` if and only if (a),
(b) and (c) `∑_{λ'} |ρ(λ') p.v. ∑_{λ ≠ λ'} c_λ/(g'(λ)(λ - λ')²)|^p < ∞`.  The paper states it when
`ρ^{p-2}` is not an `A_p` weight; this hypothesis is not needed. -/
theorem theorem11_ii {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (c : ℂ → ℂ) :
    (∃ f, MemFock φ μ (ENNReal.ofReal p) f ∧ ∀ l ∈ zeroSet g, f l = c l) ↔
      seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞ ∧
        TransformSummable μ g (zeroSet g) p c 1 ∧ TransformSummable μ g (zeroSet g) p c 2 := by
  sorry

/-- **Theorem 12(i).** Let `2 < p < ∞`, let the inequality of Lemma 3 hold with some `t > 1/2`, and
let `ρ^{p-2}` be an `A_p` weight.  There is `f ∈ F^p_φ` with `f|Λ = c` if and only if (a) and (b)
hold.  (The hypothesis `t > 1/2` is the one of the paper; it could be removed.) -/
theorem theorem12_i {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {p t : ℝ} (hp : 2 < p) (ht : IsLemma3Exponent μ t) (ht2 : 1 / 2 < t)
    (hA : IsMuckenhoupt p fun z ↦ massRadius μ z ^ (p - 2)) (c : ℂ → ℂ) :
    (∃ f, MemFock φ μ (ENNReal.ofReal p) f ∧ ∀ l ∈ zeroSet g, f l = c l) ↔
      seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞ ∧
        TransformSummable μ g (zeroSet g) p c 1 := by
  sorry

/-- **Theorem 12(ii).** Let `2 < p < ∞` and let the inequality of Lemma 3 hold with some `t > 1/2`.
There is `f ∈ F^p_φ` with `f|Λ = c` if and only if (a), (b) and (c) hold.  The paper states it when
`ρ^{p-2}` is not an `A_p` weight; this hypothesis is not needed. -/
theorem theorem12_ii {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {p t : ℝ} (hp : 2 < p) (ht : IsLemma3Exponent μ t) (ht2 : 1 / 2 < t)
    (c : ℂ → ℂ) :
    (∃ f, MemFock φ μ (ENNReal.ofReal p) f ∧ ∀ l ∈ zeroSet g, f l = c l) ↔
      seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞ ∧
        TransformSummable μ g (zeroSet g) p c 1 ∧ TransformSummable μ g (zeroSet g) p c 2 := by
  sorry

/-- **Theorem 12(iii).** Let `2 < p < ∞`.  There is `f ∈ F^p_φ` with `f|Λ = c` if and only if (a)
holds and (b') there is an integer `N > 1/t` such that, for `1 ≤ n ≤ N`,
`∑_{λ'} |ρ(λ')^{n-1} p.v. ∑_{λ ≠ λ'} c_λ/(g'(λ)(λ - λ')^n)|^p < ∞`.  The paper states it for
`t ≤ 1/2`; this hypothesis is not needed. -/
theorem theorem12_iii {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {p t : ℝ} (hp : 2 < p) (ht : IsLemma3Exponent μ t) (c : ℂ → ℂ) :
    (∃ f, MemFock φ μ (ENNReal.ofReal p) f ∧ ∀ l ∈ zeroSet g, f l = c l) ↔
      seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞ ∧
        ∃ N : ℕ, 1 / t < N ∧ ∀ n : ℕ, 1 ≤ n → n ≤ N →
          TransformSummable μ g (zeroSet g) p c n := by
  sorry

/-- The necessary conditions of Theorems 9–12 hold for every `n ≥ 1` and `1 ≤ p < ∞`. -/
theorem transformSummable_of_memFock {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : MemFock φ μ (ENNReal.ofReal p) f) {n : ℕ} (hn : 1 ≤ n) :
    TransformSummable μ g (zeroSet g) p f n := by
  sorry

/-- **Theorem 13.** Let `0 ∈ Λ`.  There is `f ∈ F^∞_φ` with `f|Λ = c` if and only if
(i) `sup |c_λ| e^{-φ(λ)} < ∞`,
(ii) `sup_{λ' ≠ 0} |-c₀/(g'(0)λ') + p.v. ∑_{λ ≠ 0, λ'} (c_λ/g'(λ)) (1/(λ - λ') - 1/λ)| < ∞`, and
(iii) there is an integer `N > 1/t` such that, for `2 ≤ n ≤ N`,
`sup_{λ'} |ρ(λ')^{n-1} p.v. ∑_{λ ≠ λ'} c_λ/(g'(λ)(λ - λ')^n)| < ∞`. -/
theorem theorem13 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) (h0 : g 0 = 0) {t : ℝ} (ht : IsLemma3Exponent μ t) (c : ℂ → ℂ) :
    (∃ f, MemFock φ μ ∞ f ∧ ∀ l ∈ zeroSet g, f l = c l) ↔
      seqNorm φ ∞ (zeroSet g) c < ∞ ∧ RegularizedBounded g (zeroSet g) c ∧
        ∃ N : ℕ, 1 / t < N ∧ ∀ n : ℕ, 2 ≤ n → n ≤ N →
          TransformBounded μ g (zeroSet g) c n := by
  sorry

end FockTraces
