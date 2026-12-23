# Formalization of Buckley–Massaneda–Ortega-Cerdà, *Traces of functions in Fock spaces on lattices of critical density* (2012)

A Lean 4 / Mathlib formalization of

> J. Buckley, X. Massaneda, J. Ortega-Cerdà, *Traces of functions in Fock spaces on lattices of critical density*, Bull. Lond. Math. Soc. **44** (2012), 222–240. MR2914603.

The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

`φ` is a subharmonic function on `ℂ` whose Laplacian `μ = Δφ` is a doubling measure, `ρ(z)` is the radius with `μ(D(z, ρ(z))) = 1`, `d_φ` is the distance of the metric `ρ⁻²|dz|²`, and `F^p_φ` is the space of entire functions with `∫ |f|^p e^{-pφ} ρ⁻² dm < ∞`
(`sup |f| e^{-φ} < ∞` for `p = ∞`). A multiplier is an entire function `g` with `|g(z)| ≃ e^{φ(z)} d_φ(z, Z(g))` and `ρ`-separated zeros at bounded `d_φ`-distance from every point; its zero set `Λ` is a critical lattice. The paper describes the values on `Λ` of the functions of `F^p_φ`.

| Paper | Lean (namespace `FockTraces`) |
|---|---|
| **Theorem 2** (`φ = \|z\|²`, square lattice, `p = 1`, `1 < p < ∞`, `p = ∞`); the same for the zeros of the functions `τ` with similar growth | `theorem2_one`, `theorem2_rpow`, `theorem2_top`, `theorem2_tau_one`, `theorem2_tau_rpow`, `theorem2_tau_top` |
| The Weierstrass `σ`-function of the square lattice: zeros and growth; existence of functions `τ` | `isSigmaType_sigma`, `exists_isSigmaType` |
| **Lemma 3** and the bound `t ≤ γ/2` for `\|z\|^γ`; (4), (5), decay, `F^p_φ ⊆ F^∞_φ`; `∑\|λ\|^{-α} < ∞` | `exists_isLemma3Exponent`, `IsLemma3Exponent.le_half_of_rpow`, `seqNorm_lt_top_of_memFock`, `tsum_quotient_lt_top`, `tendsto_norm_mul_exp_cocompact`, `memFock_top_of_memFock`, `exists_summable_norm_rpow_neg` |
| **Theorem 7**: existence of multipliers; the cells `Q_λ` and (7) | `theorem7`, `IsMultiplier.exists_cell_bounds` |
| **Lemma 8**: discrete potentials | `lemma8_i`, `lemma8_ii`, `lemma8_ii_top` |
| **Theorem 9** (`p = 2`), **Theorem 10** (`p = 1`), **Theorem 11** (`1 < p < 2`), **Theorem 12** (`2 < p < ∞`), **Theorem 13** (`p = ∞`) | `theorem9`, `theorem10`, `summable_transform_one`, `theorem11_i`, `theorem11_ii`, `theorem12_i`, `theorem12_ii`, `theorem12_iii`, `theorem13` |
| The necessary conditions, for all `n ≥ 1` and `1 ≤ p < ∞` | `transformSummable_of_memFock` |
| **Lemma 14**: representation formulas (10), (11); Remarks 1–3 | `lemma14_i`, `tendsto_deriv_lemma14Const`, `lemma14_ii`, `remark1`, `remark2`, `remark3` |
| Section 5: (16) and (17), the example where `ρ^{p-2}` is not an `A_p` weight | `isMuckenhoupt_iff`, `isMuckenhoupt_symm`, `isMuckenhoupt_two`, `isMuckenhoupt_of_bounds`, `not_isMuckenhoupt_rpow`, `exists_not_isMuckenhoupt` |
| The Beurling–Ahlfors transform (15) on `L^p(ω)`, `ω ∈ A_p` | `exists_weighted_beurling_bound` |
| **Theorem 15**: the discrete Beurling–Ahlfors transform | `theorem15` |

The definitions are in [`FockTraces/Defs.lean`](FockTraces/Defs.lean).

**No hypotheses from the literature.** Everything that the proofs of the paper use is proved, in particular the existence of multipliers (Theorem 17 of Marco–Massaneda–Ortega-Cerdà 2003, ported from the formalization
[MR2006561](https://github.com/joaquimortega/MR2006561)) and the weighted bound for Calderón–Zygmund operators, quoted from Stein's book, for functions of `L²(ℂ)` with compact support.

**Not formalized**: Theorem 1 (Seip, Seip–Wallstén), Theorem 5 and the density `D⁺(Λ) = 1/2π` of critical lattices, quoted in the paper and not used in its proofs (Theorem 5 is proved in MR2006561, and so is the density for the multipliers constructed there, whose zeros satisfy a counting bound); the paragraph on Gabor frames; the extension of (15) to an operator on the whole of `L^p(ω)`.

## What the formalization found

The main theorems of the paper are correct. [`NOTEBOOK.md`](NOTEBOOK.md) lists the mistakes and misprints; the main ones:

- **Convergence of (18)**, p. 235: for `p > 2` and `t > 1/2` the sum need not converge, against what the paper says (counterexample with `φ = |z|³`). It converges when `ρ^{p-2}` is an `A_p` weight, and then Theorem 15 holds without the hypothesis `t > 1/2`.
- **Lemma 14(i)**: the constant is `w₀ = f'(0)/g'(0) - f(0) g''(0)/(2 g'(0)²)`.
- **Remark after Lemma 3** and **example of Section 5**: the choice of the point and two exponents must be corrected; the conclusions are right.
- The proof of Theorem 13, omitted in the paper, is written in the blueprint and in the corrected paper.

A corrected version of the paper is [`fixed/fock_traces_fixed.pdf`](fixed/fock_traces_fixed.pdf).

## Status

**No `sorry`.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. 45 theorems are accepted by
[comparator](https://github.com/leanprover/comparator) against the self-contained file [`FockTracesChallenge.lean`](FockTracesChallenge.lean)
(see [`comparator/README.md`](comparator/README.md)). The library (10972 lines, 29 files, besides the parts copied from other formalizations) builds without warnings with the Mathlib standard linter set;
see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, and the library `AnalysisToolkit` `v0.3.0` (private repository
`joaquimortega/AnalysisToolkit`, which fixes the versions of the other two).

```sh
lake exe cache get
lake build FockTraces
```

## Repository

| Path | Content |
|---|---|
| `FockTraces/` | the formalization, one file or folder per module |
| `MarcoMassanedaOrtega/`, `WeightedFock/` | parts of the formalizations MR2006561, MR2754834 and MR2538941 (see the `VENDORED` files there) |
| `FockTracesChallenge.lean`, `FockTracesSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | detailed proofs of all the modules, guide for the implementation, quality pass |
| `reviews/` | independent reviews of the statements and proofs before the implementation |
| `NOTEBOOK.md` | mistakes, changes and simplifications |
| `fixed/` | the corrected paper (the TeX and the version with changes in red are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by agents, implementation by Claude Sonnet 5.6. License: Apache-2.0.
