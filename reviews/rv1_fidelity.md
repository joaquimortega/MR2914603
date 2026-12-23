# Review A: fidelity of the statements to `literature/2012BLMS.pdf`
Method: all 19 pages read as rendered images, compared by hand with `FockTraces/*.lean`, `MarcoMassanedaOrtega/Defs.lean`, `WeightedFock/Defs.lean`, `AnalysisToolkit` (`massRadius`, `IsSubharmonicWeight`) and `TauCeti.HasStandardKernel`. No Lean file was compiled. Pages are the printed ones (222–240).

## 1. Verdict
**No BLOCKER and no MAJOR finding.** Every definition of the paper that a formalized statement uses, and every theorem, lemma and remark proved in the paper, has a faithful Lean statement or a stronger one. Two numbered displays of the paper are stated in a weaker form, enough for the proofs and declared in the docstrings: (5) (A3) and the weighted bound for (15) (A4). I found no false or vacuous statement. There are 8 MINOR findings (section 2). The paper has one false auxiliary claim that the scaffold does not record (P1), one false cited lemma (P2, recorded only in the vendored files) and several misprints (section 7).

## 2. Findings on the Lean files (all MINOR)
A1, A2, A3 ask for a correction of a docstring; A4 is a deviation to list; A5–A8 are optional notes, the statements are right.
* **A1. `Classical.lean:57-58` `theorem2_tau_top`: hypothesis `τ 0 = 0` not declared in the docstring.** The paper (p. 224) says that Theorem 2 "holds if we replace σ by τ". For `F^∞` condition (ii) contains `c₀`, `σ'(0)` and `Λ₀`, so `0 ∈ Z(τ)` is implicit and the hypothesis is right. Fix: add "with `0 ∈ Z(τ)`, which condition (ii) needs".
* **A2. `Lattice.lean:80` `exists_summable_massRadius_div_pow`: wrong reference.** `n > 2 + 2η + β` is in the proof of Lemma 14 (p. 231). Section 2.3 (p. 228) has another statement, `∑_{λ≠0} |λ|^{-α} < ∞` for `α > 2 + 2η`. Fix: cite "proof of Lemma 14". The sum of p. 228 has no counterpart, and the blueprint (Representation, line "Fix `a∈Λ`") uses it, so consider adding it.
* **A3. `Estimates.lean:55` `exists_tsum_quotient_lt_top`: docstring says `p < ∞`, but the last clause is the case `p = ∞`.** Fix the docstring. Also, (5) in the paper is for **every** `ρ`-separated `(z_n)` with `d_φ(z_n, Λ) ≥ C > 0`; here only one point `Z b` per `b ∈ Λ`, with `|Z b - b| = δρ(b)`, `δ ≤ δ₂`. The docstring declares this. It is all that Section 6 uses.
* **A4. `Beurling.lean:36` `exists_weighted_beurling_bound`: weaker than the quoted theorem** (p. 234: `T` is bounded on `L^p(ω)`). Only `C¹` functions with compact support are covered; there is no operator on `L^p(ω)` and no limit (15) for a general `f ∈ L^p(ω)`. Declared in the docstring; it should be listed as a deviation. The unweighted bound is the case `w = 1`, not stated separately.
* **A5 (optional note). `Lattice.lean:32` `exists_isLemma3Exponent`: `t` depends only on `Cd`, as in the paper, but the constant `C` is inside `IsLemma3Exponent` and may depend on `μ`.** The paper only claims the dependence of `t`, so this is faithful. The vendored `MMO.lemma2` (`Doubling/Basic.lean:848`) has both constants uniform; mention it in the docstring.
* **A6 (optional note). `Defs.lean:61` `HasPVSum`: uses `∑ᶠ`, which is `0` when the support in `Λ ∩ D(0,R)` is infinite.** Harmless: in all the statements `Λ` is `Z(g)`, `Z(τ)` or the square lattice, which are locally finite (`finite_inter_closedBall`). Fix: say in the docstring that `Λ` is meant to be locally finite.
* **A7 (optional note). `Muckenhoupt.lean:67` `le_half_of_rpow`: the docstring does not say that the argument of the paper is wrong as printed** (P4). The statement is right.
* **A8 (optional note). `Defs.lean:90` `IsMuckenhoupt`: `w ≡ 0` satisfies the definition** (`0 · ∞ = 0` in `ℝ≥0∞`). Harmless: the weighted bounds are trivial for it, and `ρ^{p-2} > 0`. Worth a word in the docstring, together with "used for `p > 1`".

Not in `comparator/challenge.json`, although they are claims of the paper: (4) `seqNorm_lt_top_of_memFock`, the decay `tendsto_norm_mul_exp_cocompact`, `F^p ⊆ F^∞` `memFock_top_of_memFock`, (5) `exists_tsum_quotient_lt_top`, (6) `seqNorm_lt_top_iff`, (24) `hasPVSum_div_pow*`, and `isSigmaType_iff_isMultiplier`. This is a choice, not an error.

## 3. Page by page
"=" same statement; "+" Lean stronger or more general; "−" Lean weaker.

| Paper | Lean | |
|---|---|---|
| p. 222 `F^p`, `F^∞` | `Defs.lean:117,122` `MemBargmann`, `MemBargmannTop` | = (`e^{-p|z|²}`, `dm`) |
| p. 222 Def. 1; p. 223 Thm 1, density `2/π` | none | quoted, see 4 |
| p. 223 `Λ = √(π/2)(ℤ+iℤ)`, `σ` | `Defs.lean:106,111` | = (exponent `z/λ + z²/(2λ²)`) |
| p. 223 `Λ = Z(σ)`, `|σ| ≃ e^{|z|²} d(z,Λ)` | `Classical.lean:27` | = (cell area `π/2` matches `e^{|z|²}`) |
| p. 223 p.v., sums over `|λ| < R` | `Defs.lean:61` | = (open disc centred at 0) |
| p. 223-224 Thm 2 | `Classical.lean:66,76,84` | = (`λ - λ'`; `p=1` without p.v., `1<p<∞`, `p=∞`) |
| p. 224 functions `τ` | `Classical.lean:40,50,58`, `:31`, `:36` | = (A1) |
| p. 225 Def. 2, `μ = Δφ`, `ρ` | `MMO.IsDoublingWeight`, `massRadius` | = (standard `Δ`; `μ(D(z,ρ(z))) = 1` is `measure_ball_massRadius`) |
| p. 225 (2), (3) | `MMO.remark1_five`, `lipschitzWith_massRadius` | = vendored |
| p. 225 Lemma 3 | `Defs.lean:53`, `Lattice.lean:32` | = (A5) |
| p. 226 `t ≤ γ/2` for `|z|^γ` | `Muckenhoupt.lean:69` | = |
| p. 226 `d_φ`, Lemma 4 | `phiDist`; `WeightedFock/Metric.lean:390,401` | (i) =; (ii) corrected (P2) |
| p. 226 `F^p_φ`, `F^∞_φ` | `MMO.fockNorm`, `MemFock` | = (`dm/ρ²`) |
| p. 226 Def. 4 and its `d_φ` form | `MMO.IsRhoSeparated`; `isRhoSeparated_iff_rhoDist` + `phiDist_eq_rhoDist` | = |
| p. 226 Def. 3, 5; p. 227 Thm 5 | none (`MMO.upperDensity` is unused) | quoted |
| p. 227 Lemma 6 | `MMO.lemma19a_pow` | + (`f` holomorphic on `D^r(z)` only) |
| p. 227 (4) | `Estimates.lean:39`; with constant `MMO.bessel_inequality` | = |
| p. 227 decay, `F^p ⊆ F^∞` | `Estimates.lean:45,51` | = |
| p. 227 Thm 7, critical lattice | `Defs.lean:43`, `Multiplier.lean:25` | = (with the prescribed zero) |
| p. 228 (5) | `Estimates.lean:56` | − (A3) |
| p. 228 `|g'(λ)| ≃ e^φ/ρ`, (6) | `Lattice.lean:106`, `Estimates.lean:25,32` | = |
| p. 228 `Q_λ`, (7) | `Lattice.lean:123,128` | = (`δ₁` existential, which is right: P6) |
| p. 228 `∑ |λ|^{-α}` | none | A2 |
| p. 228 Lemma 8(i) | `Potentials.lean:34` | + (`|d_λ|`, with the norm bound) |
| p. 228 Lemma 8(ii) | `Potentials.lean:40,46` | + (`1≤p<∞` and `p=∞`) |
| p. 230 Thm 9 | `Main.lean:29` | = |
| p. 230 Thm 10 | `Main.lean:39,51` | = (inner series absolutely convergent by (i)) |
| p. 230 Thm 11 | `Main.lean:60,71` | (i) =; (ii) + |
| p. 230-231 Thm 12 | `Main.lean:81,92,104` | (i) =; (ii), (iii) + |
| p. 231 Thm 13 | `Main.lean:124` | = (`0 ∈ Λ` explicit) |
| p. 231 Lemma 14(i), `w₀` | `Representation.lean:37,41,48` | = with `w₀` corrected (P3); + `:28` at any `a ∈ Λ` |
| p. 231 Lemma 14(ii) | `Representation.lean:57` | = |
| p. 233 residues, p. 238 (24) | `Residues.lean:34,43` | = (sign checked) |
| p. 233 Remarks 1, 2, 3 | `Representation.lean:65,73,80` | = |
| p. 234 (15) | `Defs.lean:100`, `Beurling.lean:27,36` | − (A4); kernel `1/(ζ-z)²`, no factor `-1/π` |
| p. 234 Def. 6 | `Defs.lean:93` | = (`q/p = 1/(p-1)`, `p/q = p-1`) |
| p. 234 (17), its symmetry, `p=2`, `ρ ≃ 1` | `Muckenhoupt.lean:27,37,44,49` | = |
| p. 234-235 example | `Muckenhoupt.lean:56,63` | = (`C_γ = 1`, no normalization needed) |
| p. 235 (18), Thm 15 | `DiscreteBeurling.lean:29` | + (no `t > 1/2`, any `ρ`-separated `Λ`, absolute convergence included) |
| p. 238 necessity | `Necessity.lean:27,34,40`, `Main.lean:113` | + (every `n ≥ 1`) |
| p. 239-240 sufficiency | `Sufficiency.lean:27,36` | = |

## 4. Claims without a Lean counterpart
* Declared in the blueprint: Theorem 1, Theorem 5, `D⁺(Z(g)) = 1/2π`, the paragraph on Gabor systems.
* Not declared: Definitions 1, 3, 5; "the square lattice and every `Z(τ)` have critical density `2/π`" (p. 223-224); "for `|z|²`, `t` may be taken arbitrarily close to 1" (p. 225; the blueprint uses it, `t = 3/4`, for `theorem2_tau_rpow`); `|f/g|^p → 0` uniformly away from `Λ` (p. 227); (5) for general sequences; `∑ |λ|^{-α} < ∞` (p. 228); "it suffices to check only discs of large radius" (p. 234); `T` on the whole `L^p(ω)`; convergence of (18) for `p > 2`, `t > 1/2` without `A_p`, which is **false** (P1) and must not be added.
* Only in the vendored files, without a `FockTraces` name: (2), (3), Lemma 4, Lemma 6, separation in terms of `d_φ`.

## 5. Hypotheses added or removed
* **Added:** `0 ∈ Λ` in Theorem 13, Lemma 14(i) (standing assumption of the paper from p. 228) and `theorem2_tau_top` (A1). `φ` continuous, which is automatic ([Chr91, Lemma 2.8]) and declared.
* **Removed:** `φ ∈ C^∞` (p. 226); `0 ∈ Λ` for `p < ∞`; "`ρ^{p-2}` is not `A_p`" in 11(ii) and 12(ii); `t ≤ 1/2` in 12(iii); `t > 1/2` and `Λ = Z(g)` in Theorem 15. `t` is any exponent for which Lemma 3 holds, which includes the reading of the paper. All correct and declared, except `φ ∈ C^∞` and `Λ = Z(g)`, which no docstring mentions.

## 6. Docstrings
They describe the statements correctly, except for A1, A2 and A3. `Main.lean:16` ("only needed in Theorem 13") is right for that file; Lemma 14(i) also needs `0 ∈ Λ`.

## 7. Errors in the paper (not defects of the scaffold)
* **P1 (new). p. 235, after (18): "Lemma 8 shows that … this sum converges absolutely".** Lemma 8 controls `∑|d_λ|/|λ'-λ|³` (`N = 2`), not the exponent 2.
  * `1 ≤ p ≤ 2`: true, by Hölder, since `∑_λ ρ(λ)^q/|λ'-λ|^{2q} ≲ ∫_{|z-λ'|≥cρ(λ')} |z-λ'|^{q-2-2q} dm < ∞` (for `p = 1`, `ρ(λ)/|λ'-λ|²` is bounded).
  * `2 < p < ∞`, `t > 1/2`: **false** without `A_p`. Take `φ = |z|³`, so `ρ ≃ (1+|z|)^{-1/2}`; Lemma 3 holds with `t = 2/3`: let `x = ρ(z)/ρ(ζ)`, `y = |z-ζ|/ρ(ζ) ≥ x`; if `|ζ| ≤ 2|z|+1` then `x ≤ C`, so `x ≤ C'x^{1/3} ≤ C'y^{1/3}`; if `|ζ| > 2|z|+1` then `x ≲ (1+|ζ|)^{1/2}` and `y ≳ (1+|ζ|)^{3/2}`, so `x ≲ y^{1/3}`. Take `p = 6` and `|d_λ| = ρ(λ)|λ|^{-1/2}(log|λ|)^{-1/2}` for `|λ| > 2`, with the argument of `(λ'-λ)²`. `Λ` has about `r² dr` points in `r < |λ| < r+dr`, so, with `u = log r`, `∑|d_λ/ρ(λ)|⁶ ≃ ∫ dr/(r log³r) = ∫u^{-3}du < ∞`, but `∑ d_λ/(λ'-λ)² ≃ ∫ dr/(r log^{1/2}r) = ∫u^{-1/2}du = ∞`.
  * Consequences: none for the theorems. In Theorem 15 absolute convergence follows from `A_p` (`ρ^{q-2} ∈ A_q` gives `∫ρ^{q-2}(1+|z|)^{-2q}dm < ∞`), as in the blueprint, and 12(ii) uses principal values. In the example `ρ^{p-2} ∉ A_p`.
* **P2. p. 226, Lemma 4(ii): the upper exponent `2-δ` is false.** For `φ = |z|^γ`, `γ ≥ 4`, `d_φ(0,ζ) ≃ |ζ|^{γ/2}`, which is not `O(|ζ|^{2-δ})`. The right exponent is `1/δ` (`lemma2_6_far`). Known in the vendored files (`WeightedFock/Metric.lean:18`), absent from the `FockTraces` docs. The upper bound is not used.
* **P3. p. 231, Lemma 14(i):** `w₀ = f'(0)/g'(0) - f(0)g''(0)/(2g'(0)²)`; the factor `f(0)` and the square are missing. Check: `f = g` gives `w₀ = 1`, and the printed formula gives `1 - g''(0)/(2g'(0))`, which is 0 for `g = σe^z`, `φ = |z|² + Re z`. Declared in Lean.
* **P4. p. 225, after Lemma 3:** "taking `z = 0`" must be `ζ = 0`, `|z| → ∞`. With `z = 0` one gets `t ≤ 2/γ`, also true but not what is claimed.
* **P5. p. 235, the example:** the first factor of the display after "Therefore" has the exponent `1/q` instead of `1/p`; the last expression must be `-1 + γ/2 - γ/q` (not `+γ/q`), which is `-(q - γq/2 + γ)/q > 0`. "Only bounded if `< 0`" should be `≤ 0`.
* **P6. p. 228:** `D^δ(λ) ⊆ Q_λ` for all `δ ≤ δ₁` does not follow from `|λ-λ'| > 2δ₁ max(ρ(λ),ρ(λ'))` alone, because `Q_λ` is defined with `d_φ` and Lemma 4 has constants; `δ₁` must be taken smaller. The Lean statement is right.
* **P7. p. 229, before (9):** the two integrals must be centred at `λ`, not `λ'` (the sum is over `λ'`), and be over `ℂ∖D^δ(λ)`.
* **P8. p. 227:** "the density given in Theorem 2" should be Theorem 1.
* **P9. p. 233:** `dz` should be `dw` in the two limits of the contour integrals.
* **P10. p. 239, last display:** `dm(z)/ρ(z)²` is missing in the first term, and `∑_{λ'}∫_{Q_{λ'}}` in the second.
* **P11 (less certain). p. 224:** for the *square* lattice the Gaussian should be `e^{-πx²}`; with `e^{-(π/2)x²}` the Bargmann transform gives a rectangular lattice of the same density. It is a comment, not formalized.

## 8. Checked and found correct
* `λ - λ'` in (b), (c), (b') and Theorem 13; `(λ' - λ)²` in (18), so `B_{λ'}(d)` is exactly the transform with `n = 2`. The weight `ρ(λ')^{n-1}` is at `λ'`.
* Condition (ii) of Theorem 13: sum over `Λ∖{0,λ'}`, supremum over `λ' ≠ 0`, sign of `-c₀/(g'(0)λ')`. Derived again from formula (10) at `0` and at `λ'`: the expression is `w₀ - w_{λ'} + d_{λ'}/λ'`, which agrees with the blueprint. The sufficiency identity with the terms `2 ≤ n ≤ N` also agrees.
* `laurentCoeff` and the minus sign in `Residues.lean`; the constant and the signs in `hasPVSum_of_memFock_top`.
* Laplacian: `Δ|z|² = 4`, `μ = 4 dm`, `ρ = 1/(2√π)`; densities `2/π` and `1/2π` are consistent with it.
* Lemma 8: `ℓ^p(ρ⁻¹) → ℓ^p(ρ^N)`, `N > 1/t`; `N ≥ 2` is automatic. The constant can be taken `≥ 1`, so the case of an infinite right side is fine. `M < 0` in `lemma8_ii_top` is harmless.
* Points outside `Λ`: no statement depends on the values of `c`, `d` or `S` outside `Λ`; `c 0` appears only when `0 ∈ Λ`. `deriv g l ≠ 0` on `Λ` by the growth, so there are no divisions by zero. In Lemma 14 `z ∉ Λ` is necessary.
* Theorem 15 without `t > 1/2` is true. `not_isMuckenhoupt_rpow`: the exponents were computed again. `exists_not_isMuckenhoupt` holds for `p < 2` and, by symmetry, for `p > 2`.
* `HasStandardKernel` with `K(x,y) = 1/(x-y)²`, exponent 1, agrees with (15).
