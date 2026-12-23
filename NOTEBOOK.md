# Notebook of MR2914603
J. Buckley, X. Massaneda, J. Ortega-Cerdà, *Traces of functions in Fock spaces on lattices of critical density*, Bull. Lond. Math. Soc. 44 (2012), 222–240. Page numbers are those of the published paper.

## 1. Mistakes and misprints of the paper
None of them affects the main theorems.
1. **Lemma 14(i), p. 231, the value of `w₀`.** The limit `lim_{z→0} (d/dz)(z f(z)/g(z))` is `f'(0)/g'(0) - f(0) g''(0)/(2 g'(0)²)`; the paper has `f'(0)/g'(0) - g''(0)/2g'(0)`. The formula is wrong already for `f = 0`: then `w₀ = 0`. Lean: `lemma14Const`, `tendsto_deriv_lemma14Const`.
2. **Remark after Lemma 3, p. 225.** To get `t ≤ γ/2` one must take `ζ = 0` and `|z| → ∞` in Lemma 3. With `z = 0`, as printed, the lemma gives `t ≤ 2/γ`. Lean: `IsLemma3Exponent.le_half_of_rpow`.
3. **Section 5, p. 235, the example.** In the displayed product the exponent of the first factor must be `1/p`, not `1/q`; and `-1 - γ/2 + γ/p = -1 + γ/2 - γ/q`, not `+ γ/q`. With the printed sign the last sentence does not follow. Also, "only uniformly bounded if … `< 0`" should be `≤ 0`.
4. **Section 5, p. 235, convergence of (18).** "Lemma 8 shows that this sum converges absolutely": Lemma 8 is about the exponents `3` and `N+1`, not `2`. For `p ≤ 2` the claim is true, by Hölder's inequality. For `p > 2` and `t > 1/2` it is **false** without the `A_p` condition: take `φ(z) = |z|³`, so `ρ(z) ≃ |z|^{-1/2}` and `t = 2/3`, `p = 6`, and `|d_λ| = ρ(λ)|λ|^{-1/2}(log|λ|)^{-1/2}` for `|λ| > 2`. Then `∑|d_λ/ρ(λ)|⁶ ≃ ∫ dr/(r log³ r) < ∞`, but `∑|d_λ|/|λ'-λ|² ≃ ∫ dr/(r log^{1/2} r) = ∞`. No theorem is affected: in Theorem 15 the `A_p` condition gives the convergence (see 2.4), and Theorem 12(ii) is about principal values.
5. **Lemma 4(ii), p. 226.** The upper exponent `2-δ` is false, for example for `|z|^γ` with `γ ≥ 4`; `1/δ` is right (found before in MR2538941). The upper bound is not used in this paper.
6. **p. 228.** `D^δ(λ) ⊆ Q_λ` for all `δ ≤ δ₁` needs `δ₁` small depending on the constants of Lemma 4, not only `|λ-λ'| > 2δ₁ max(ρ(λ), ρ(λ'))`.
7. **p. 229, before (9).** The two integrals must be over `ℂ∖D(λ)` with `|λ-z|`, and the factor is `ρ(λ)^t`: the sum is over `λ'`, with `λ` fixed.
8. Misprints. p. 227, line 2: "Theorem 2" should be Theorem 1. p. 228: `dm(z)` is missing in two integrals of the sum of `|λ|^{-α}`. p. 233: `dz` should be `dw` in two integrals. p. 234: that only large discs matter in (17) follows from (3), not from (16). p. 239, last display: `dm(z)/ρ(z)²` is missing in the first term of the right side, and the sum over `λ'` and the integral in the second.
9. p. 224, comment on Gabor frames: with integer translations and modulations, the window that corresponds to the square lattice is `e^{-πx²}`; `e^{-(π/2)x²}` gives a rectangular lattice of the same density.

## 2. Changes and generalizations in the formalization
1. `0 ∈ Λ` is assumed only where `0` appears in the statement (Lemma 14(i), Theorem 13).
2. `t` is any number in `(0,1)` for which Lemma 3 holds (`IsLemma3Exponent`).
3. Theorems 11(ii), 12(ii), 12(iii) do not need "`ρ^{p-2}` is not `A_p`" or "`t ≤ 1/2`": the paper uses them to separate cases. The necessary conditions hold for all `n ≥ 1` and `1 ≤ p < ∞` (`transformSummable_of_memFock`).
4. Theorem 15 holds for all `1 < p < ∞` if `ρ^{p-2} ∈ A_p`, without `t > 1/2`: the measure `ρ^{p-2} dm` is doubling, so its mass on `D(b,r)` grows at least like `r^ε`, and (17) gives `∫_{D(b,r)} ρ^{q-2} dm ≤ C r^{2q-εq/p}`, which makes (18) absolutely convergent. Theorem 12(i) is stated as in the paper.
5. The contours `γ(R)` of Lemma 14 and of Section 6 are replaced by a cutoff function with gradient of size `1/ρ` on a layer of width `ρ`, and the residue theorem by the Cauchy–Pompeiu formula.
6. In Theorem 15, the average over `D^δ(λ')` of the transform of the part of `f` outside `D^{δ₁}(λ')` is exactly `B_{λ'}`, by the mean value property in both variables. This replaces the comparison of `T[f](λ')` with an average, (19)–(23), which uses point values of `T[f]`.
7. The bound of the Beurling–Ahlfors transform on `L^p(ω)`, `ω ∈ A_p`, quoted from Stein's book, is proved (by sparse domination, not by Stein's good-λ argument).
8. The proof of Theorem 13, omitted in the paper, is written in the blueprint.

## 3. Simplifications found (the formalized proof is still the one of the paper)
1. Lemma 8: Schur's test with the weight `ρ^{1/q}` gives all `1 < p ≤ 2` at once, without interpolation.
2. Lemma 14: the residue argument with `1/(w - z)` gives (10) and (11) directly, without the series `G` and the polynomial `h`.
3. Theorem 15: the absolute convergence of (18) also follows from the bound for finite sums, applied to `d'_λ = |d_λ| (λ'-λ)²/|λ'-λ|²`: the term of the outer sum at `λ'` bounds all the partial sums of `∑ |d_λ|/|λ'-λ|²`. No doubling argument is then needed.
4. Decay of `|f| e^{-φ}` for `f ∈ F^p_φ`: a compactness argument would replace the bound `ρ(z) ≤ C|z|^{1-t}`.

## 4. The arXiv version (1008.3201v1) and the published version
The published version is the reference. The mathematical content is the same. Differences:
- The paragraph on Gabor frames (Section 1) is only in the published version.
- Lemma 14(ii) is a corollary in the arXiv version; the remarks are placed differently.
- The remark on `t` is after Lemma 3 in the published version and at the end of Section 3 in the arXiv version.
- arXiv, proof of the sufficiency: `G(z) + ∑ z^{k-1} p.v.∑ d_λ/λ^k` has the wrong sign; the published version has the minus sign.
- arXiv, Section 5: a computation for small discs, replaced by a sentence in the published version; Section 6 begins with `d_λ = c_λ/g'(λ)` for both implications.
- The mistakes 1–4 of Section 1 are in both versions.

## 5. Differences between the final Lean proofs and the blueprint
* **Lattice.** All the sums over separated sequences come from one estimate with an arbitrary centre `a`: the sum of `ρ(λ)²/|λ-a|^{2+s}` over the points with `|λ-a| ≥ max(δρ(λ), r)` is at most `C r^{-s}`.
* **Lemma 8.** Riesz–Thorin and Hölder are applied to finite subsets of `Λ`, and monotone convergence gives the infinite sums. In (i) the cases `p = 1` and `p = 2` are the two endpoint estimates.
* **Residues.** The cutoff function is `θ((R² - |z|²) √S(z)/R)`, with `S` the smooth density comparable to `ρ⁻²`. The proof uses `ρ(z) = o(|z|)`, which the blueprint did not mention and which follows from Lemma 3.
* **Beurling–Ahlfors transform.** The operator is `f ↦ -π ∂(Cf)`, with `C` the Cauchy transform, extended by density from test functions. The isometry in `L²` is proved by two integrations by parts. The principal value is found by integrating by parts against a `C¹` regularization of `1/(ζ - z)`, instead of Green's formula outside a disc.
* **Theorem 15.** The averages are over the disc `D^{δ₁}(λ')` that supports the test function. For finite sums no theorem of Fubini is needed: the mean value property is applied disc by disc.
* **Lemma 14.** `gG` is written as the series of entire functions `d_a g(z)/(z-a) + (z-a)^m ∑ d_λ (λ-a)^{-m} g(z)/(z-λ)`, and `h = o(|z|^m)` outside the discs comes from dominated convergence. Remarks 1 and 2 apply the formulas to `f` and to the other function separately.
* **Theorem 2.** `ρ` is not computed for `φ = |z|²`: only that it is constant and positive is used. The growth of `σ` comes from its quasi-periodicity and the function `σ(z)/z` on the fundamental square.
* **Necessity and sufficiency.** One identity, the representation of `f/g` centred at `b ∈ Λ`, serves `p < ∞` and `p = ∞`; for `p < ∞` the paper starts from (11). For the sufficiency one entire function with free coefficients serves both cases. The bound on a cell also holds at the point of `Λ`, so it is not needed that `Λ` has measure zero.
