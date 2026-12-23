# Blueprint of MR2914603
Paper: J. Buckley, X. Massaneda, J. Ortega-Cerdà, *Traces of functions in Fock spaces on lattices of critical density* (2012). The statements are the ones of the `.lean` files.
Notation: `ρ=massRadius μ`, `σ=sigmaMeasure μ = ρ⁻² dm`, `D^r(z)=rhoBall μ z r`, `Λ=Z(g)`, `d_λ=c_λ/g'(λ)`, `δ₀` separation constant (≤1), `A`,`C` constants that may change. `[8]`=`MarcoMassanedaOrtega/`.
Dependencies: Defs → Lattice → {Potentials, Estimates, Muckenhoupt, Multiplier}; Estimates → Residues → Representation; {Representation, Potentials} → Necessity; {Estimates, Potentials} → Sufficiency;
CalderonZygmundWeighted → Beurling → DiscreteBeurling (also Muckenhoupt, Potentials); {Necessity, Sufficiency, DiscreteBeurling} → Main; {Main, Multiplier} → Classical.

## Lattice (Sections 2.1–2.3)
* `exists_isLemma3Exponent`: `MMO.lemma2`.  `exists_massRadius_comparable`: `MMO.corollary3`.
* `IsLemma3Exponent.exists_massRadius_le`: if `|z-ζ| ≥ ρ(z)`, Lemma 3 is `ρ(z) ≤ C ρ(ζ)^t |z-ζ|^{1-t}`. If `δρ(z) ≤ |z-ζ| < ρ(z)`, then `ρ(z) ≤ Aρ(ζ)` and `ρ(z)=ρ(z)^tρ(z)^{1-t} ≤ (Aρ(ζ))^t(|z-ζ|/δ)^{1-t}`.
* `finite_inter_closedBall`: the discs `D(λ, δ₀ρ(λ)/2)` are disjoint, and `ρ` is bounded below on a compact set (continuous, positive).
* `exists_tsum_massRadius_sq_le`: for `z ∈ D(λ, δ₀ρ(λ)/2)`, `|λ-b|/2 ≤ |z-b| ≤ (3/2)|λ-b|` and `|z-b| ≥ δ₀ρ(b)/2`. As `ρ(λ)² = (4/πδ₀²)|D(λ,δ₀ρ(λ)/2)|` and the discs are disjoint, the sum is `≤ C∫_{|z-b| ≥ δ₀ρ(b)/2} |z-b|^{-2-s} dm = C'ρ(b)^{-s}` (polar coordinates; see the INDEX of the toolkit).
* `exists_tsum_massRadius_cube_le`: `ρ(λ) ≤ Aρ(b)^t|λ-b|^{1-t}`, then the previous one with `s=t`.
* `IsLemma3Exponent.exists_tsum_massRadius_le`: `ρ(b) ≤ Aρ(λ)^t|λ-b|^{1-t}` gives `ρ(λ)^{-1} ≤ (A|λ-b|^{1-t}/ρ(b))^{1/t}`; so `ρ(λ)/|λ-b|^{N+1} = ρ(λ)²ρ(λ)^{-1}/|λ-b|^{N+1} ≤ Cρ(b)^{-1/t} ρ(λ)²/|λ-b|^{2+s}` with `s=N-1/t>0`.
* `exists_summable_massRadius_div_pow`: `ρ(λ)^{-1} ≤ C(1+|λ|)^η ≤ C'|λ-a|^η` (`MMO.remark1_five`, `|λ-a| ≥ δ₀ρ(a)`), so `ρ(λ)/|λ-a|^n ≤ C'ρ(λ)²/|λ-a|^{n-η}`; take `n > 3+η`. If `a∉Λ`, add the finitely many `λ` with `|λ-a|<1` separately.
* `exists_summable_norm_rpow_neg`: `|λ|^{-α} ≤ Cρ(λ)²|λ|^{2η-α}` for `|λ|>1`, `s=α-2η-2`; finitely many `λ` have `|λ| ≤ 1`.
* `IsMultiplier.exists_bounds`. *Dense*: if `d_φ(z,l) ≤ R` and `|z-l|>ρ(z)`, `lemma2_6_far` bounds `|z-l|/ρ(z)`; so there is `l` with `|z-l| ≤ R'ρ(z)`. *Comparison* `d_φ(z,Λ) ≃ d(z,Λ)/ρ(z)`: (≤) use a nearest point and `lemma2_6_near` with `r=R'`; (≥) for every `l`: if `|z-l| ≤ R'ρ(z)` use `lemma2_6_near`, else `d_φ(z,l) ≥ c ≥ (c/R') d(z,Λ)/ρ(z)`. *Derivative*: `IsMultiplierWith.norm_deriv_bounds`. Take the maximum of the constants. `isMultiplier_of_bounds`: the same comparison backwards.
* `exists_cell_bounds`. *Cover*: only finitely many `l` have `d_φ(z,l) ≤ M`, so the infimum is attained. *Closed*: `z ↦ d_φ(z,Λ)` and `d_φ(·,b)` are continuous (triangle inequality, `continuous_phiDist`). `D^{δ₁}(b) ⊆ Q_b`: for `|z-b|<δ₁ρ(b)`, `d_φ(z,b) ≤ Cδ₁`, and for `l≠b`, `|z-l| ≥ (δ₀/2)ρ(b) ≥ cρ(z)`, so `d_φ(z,l) ≥ c'`; take `δ₁` small. `Q_b ⊆ D^{R₁}(b)`: density and the far estimate. (7): `sigma_rhoBall_bounds`. *Last claim*: `|l-b| ≤ |l-z|+|z-b|`, and `|z-b| ≤ C|z-l|`: if `|z-l| ≥ ρ(z)` since `|z-b| ≤ R'ρ(z)`; otherwise `|z-b|/ρ(z) ≤ Cd_φ(z,b) ≤ Cd_φ(z,l) ≤ C²|z-l|/ρ(z)`.

## Potentials (Lemma 8)
With `d̃=|d|/ρ`, the operator has the kernel `K_N(b,l)=ρ(b)^Nρ(l)/|b-l|^{N+1}`, `l≠b`.
* (i) `N=2`. `ℓ¹`: `∑_b ρ(b)²/|b-l|³ ≤ Cρ(l)^{-1}` (`exists_tsum_massRadius_sq_le`, `s=1`). `ℓ²`: Schur's test with the weight `ρ`: `∑_l K(b,l)ρ(l)=ρ(b)²∑ρ(l)²/|b-l|³ ≤ Cρ(b)` (`s=1`) and `∑_b K(b,l)ρ(b)=ρ(l)∑ρ(b)³/|b-l|³ ≤ Cρ(l)` (cube). The weighted Schur test is two lines of Cauchy–Schwarz: prove it (the compiled `SchurTest.lean` is unweighted). Then Riesz–Thorin (Tau Ceti `RieszThorin.lean`, compiled) between `p=1` and `p=2`: first for the kernel cut to finite subsets of `Λ`×`Λ`, with constants independent of the cut, then monotone convergence.
  SIMPLIFICATION (only for the notebook): Schur's test with the weight `ρ^{1/q}` gives all `1<p≤2` at once.
* (ii) `N ≥ 2` because `N>1/t>1`. `ℓ¹`: `ρ(b)^N/|b-l|^{N+1} ≤ δ₀^{2-N}ρ(b)²/|b-l|³`. `ℓ^∞`: `ρ(b)^N∑_l ρ(l)/|b-l|^{N+1} ≤ C` (`exists_tsum_massRadius_le`). For a positive kernel the interpolation between `ℓ¹` and `ℓ^∞` is Hölder (the paper quotes Riesz–Thorin again): `(∑K d̃)^p ≤ (∑K)^{p-1}∑K d̃^p`, then sum over `b`.
* `lemma8_ii_top`: the `ℓ^∞` bound, with summability.

## Estimates ((4)–(6))
* `seqNorm_lt_top_iff`, `seqNorm_top_lt_top_iff`: `|c_λ|/|g'(λ)|/ρ(λ) ≃ |c_λ|e^{-φ(λ)}` by `le_deriv`, `deriv_le`.
* `seqNorm_lt_top_of_memFock`: `MMO.bessel_inequality`; `memFock_top_of_memFock`: `MMO.MemFock.of_le`.
* `tendsto_norm_mul_exp_cocompact`: `(|f(z)|e^{-φ(z)})^p ≤ C∫_{D(z)}|f|^pe^{-pφ}dσ` (`bessel_local`), and `D(z)` leaves every compact set because `ρ(z) ≤ C|z|^β`, `β<1`; the tail of a convergent integral tends to 0.
* `exists_tsum_quotient_lt_top`: `tsum_quotient_lt_top`: `|g(z)| ≥ C^{-1}ce^{φ(z)}` on `S` and (4). For `δ ≤ δ₂ ≤ δ₀/4` the points `Z_b` are different and `ρ`-separated (`|Z_b-Z_{b'}| ≥ (δ₀-2δ)max(ρ(b),ρ(b'))`, and `ρ(Z_b) ≃ ρ(b)`), `d(Z_b,Λ)=δρ(b)`, so `|g(Z_b)| ≥ ce^{φ(Z_b)}`; apply (4) to `{Z_b}`. `|l-b| ≤ |l-Z_b|+δρ(b)` and `δρ(b) ≤ (δ/δ₀)|l-b|`.

## Residues (contour integrals of Lemma 14 and (24))
Change: the contour `γ(R)` is replaced by a cutoff (reason: a contour made of arcs of a circle and of many small circles is not reasonably formalizable).
Let `S=smoothedDens μ` (`theorem14_regular`: smooth, `S ≃ ρ⁻²`, `|∇S| ≤ Cρ⁻³`), `ρ̃=S^{-1/2}`: smooth, `ρ̃ ≃ ρ`, `|∇ρ̃| ≤ C`. Let `θ:ℝ→[0,1]` be smooth, `0` on `s≤0`, `1` on `s≥1`, and
`χ_R(z)=θ((R²-|z|²)/(Rρ̃(z)))`. It is `C¹` with support in `|z| ≤ R`. Where `0<χ_R<1` or `∇χ_R≠0`: `0 ≤ R-|z| ≤ ρ̃(z)`, and there `|∇χ_R| ≤ C/ρ`. Call `L_R={z : |R-|z|| ≤ Kρ(z)}` the layer.
1. *Residues.* For `R` large (`χ_R=1` near `a`), `∑_{λ≠a}χ_R(λ)d_λ/(λ-a)^n + laurentCoeff f g a n = -(1/π)∫ ∂̄χ_R(w) f(w)/(g(w)(w-a)^n) dm(w)`.
   On a neighbourhood of `supp χ_R` the function `f/(g(w-a)^n)` is `H+∑_λ [d_λ/(λ-a)^n]/(w-λ)+∑_{k=1}^{n+1}e_k/(w-a)^k`, finite sums, `H` holomorphic, `e_1=laurentCoeff f g a n`. `∫∂̄χ H=0`; `(1/π)∫∂̄χ/(w-λ)=-χ(λ)` (Pompeiu, `cauchyTransform_dbar`: `χ` need not be constant near `λ`); for `k≥2`, `∫∂̄χ(w-a)^{-k}=0`: `ξ ↦ (1/π)∫∂̄χ(w)/(w-ξ)dm(w)=-χ(ξ)` is constant near `a`, so its derivatives at `a`, `((k-1)!/π)∫∂̄χ(w-a)^{-k}`, are 0.
2. *Layer.* `∫_{L_R}dm/ρ ≤ CR` for `R ≥ R₀`: in polar coordinates, for fixed angle, `ρ(re^{iθ}) ≃ ρ(Re^{iθ})=:ρ_θ` on the layer, so `r` is in an interval of length `≤ Aρ_θ` and `1/ρ ≤ A/ρ_θ`; and `r ≤ 2R`. Hence `∑_{λ∈L_R}ρ(λ) ≤ CR` (disjoint discs) and `∫_{L_R}ρ⁻¹·(ρ/d(w,Λ))dm ≤ C∑_{λ∈L'_R}ρ(λ) ≤ CR` (on the cell of `λ`, `d(w,Λ) ≥ c|w-λ|`, `∫_{|w-λ|≤Cρ}|w-λ|^{-1}dm ≤ C'ρ(λ)`).
3. If `|f|e^{-φ} ≤ ε` on `|z| ≥ R/2`, then `|f/g| ≤ Cερ/d(·,Λ)`, `|d_λ| ≤ Cερ(λ)` and `|λ-a|,|w-a| ≥ R/4` on the layer. So the right side of 1 and `∑_{|λ|<R}(1-χ_R(λ))|d_λ|/|λ-a|^n` are `≤ CεR^{1-n}`.
`n ≥ 2`: `ε=C‖f‖_∞`. `n ≥ 1` with decay: `ε → 0`.

## Representation (Lemma 14, Remarks 1–3)
Fix `a∈Λ`, `d_λ=f(λ)/g'(λ)`, `|d_λ| ≤ Cρ(λ)`, and `m` large with `∑ρ(λ)/|λ-a|^m<∞`, `∑1/|λ-a|^m<∞` (`ρ(λ) ≥ c|λ-a|^{-η}`).
1. `G(z)=d_a/(z-a)+∑_{λ≠a}d_λ(z-a)^m/((λ-a)^m(z-λ))` converges locally uniformly off `Λ`; `gG` extends to an entire function with the values `f(λ)` (`g(z)/(z-λ)=dslope g λ z`), so `f-gG=gh` with `h` entire.
2. Off the discs `D^δ(λ)`, `|f/g| ≤ C`, and `|G(z)|=o(|z|^m)`: for `|λ|>R`, `|d_λ|/|z-λ| ≤ C/δ` and the tail of `∑|λ-a|^{-m}` is small; for `|λ| ≤ R` the terms are `O(|z|^{m-1})`. By the maximum principle in each `D^δ(λ)`, `h=o(|z|^m)`, so `h` is a polynomial of degree `≤ m-1`.
3. `G-d_a/(z-a)=O((z-a)^m)` at `a`, so `h(z)=∑_{k=1}^m laurentCoeff f g a k (z-a)^{k-1}`. For `k≥2` insert `hasPVSum_div_pow`.
4. Identity (13): `1/(z-λ)+∑_{k=1}^m(z-a)^{k-1}/(λ-a)^k=(z-a)^m/((λ-a)^m(z-λ))`. This gives `hasPVSum_of_memFock_top`.
* `lemma14_i`: `a=0`; `laurentCoeff f g 0 1=(f/dslope g 0)'(0)=f'(0)/g'(0)-f(0)g''(0)/(2g'(0)²)`. (NOTEBOOK: the paper has `g''(0)/2g'(0)` for the second term.) `tendsto_deriv_lemma14Const`: `zf(z)/g(z)=f(z)/dslope g 0 z` for `z≠0`, and the right side is analytic at 0, so its derivative is continuous there; `(dslope g 0)'(0)=g''(0)/2`.
* `lemma14_ii`: `laurentCoeff f g a 1=-p.v.∑d_λ/(λ-a)` by `hasPVSum_div_pow_of_tendsto`, for any `a∈Λ` (`Λ≠∅`).
* `remark1`: `|g| ≤ Ce^φ`; apply the formula to `f-f'`, whose `d` is 0, and use continuity on `Λ`. `remark2`: (ii) and continuity. `remark3`: `ρ(λ)/|z-λ|` is bounded for fixed `z∉Λ` and `(d_λ/ρ(λ))∈ℓ¹`.

## Necessity (Section 6)
Let `S_j(b)=p.v.∑_{λ≠b}d_λ/(λ-b)^j` (they exist by Residues), `ω_k=e^{2πik/N}`, `Z^k_b=b+δω_kρ(b)`, `δ ≤ δ₂`.
* `p<∞`: (11) at `Z^k_b` and (13) give `∑_{j=1}^N S_j(b)(δω_kρ(b))^{j-1}=-f(Z)/g(Z)+d_b/(δω_kρ(b))+∑_{λ≠b}d_λ(δω_kρ(b))^N/((λ-b)^N(Z-λ))`. The three terms are in `ℓ^p`: (5); (6); `HasTailBound` with `|Z-λ| ≥ |λ-b|/2`. As `(1/N)∑_kω_k^{m}=0` for `0<|m|<N`, `S_n(b)(δρ(b))^{n-1}=(1/N)∑_kω_k^{-(n-1)}(…)`.
* `transformBounded_of_memFock`: `N ≥ n`, `N>1/t`; use `hasPVSum_of_memFock_top` with `a=b`: the left side is now `-laurentCoeff f g b 1+∑_{j=2}^N S_j(b)(δω_kρ(b))^{j-1}`, bounded by `lemma8_ii_top`. The same combinations give the bound for `n≥2`, and for `n=1` that `laurentCoeff f g b 1` is bounded in `b`. (Private lemma used by the next item.)
* `regularizedBounded_of_memFock`: subtract the formulas with `a=0` and `a=b` at one `z∉Λ`: `-d_0/b+p.v.∑_{λ≠0,b}d_λ(1/(λ-b)-1/λ)=laurentCoeff f g 0 1-laurentCoeff f g b 1+d_b/b`, and `|d_b/b| ≤ Cρ(b)/|b| ≤ C/δ₀`.

## Sufficiency (Section 6)
* `p<∞`. `HasTailBound` gives `∑_{λ≠a}|d_λ|/|λ-a|^{N+1}<∞` for every `a∈Λ`. For `z∉Λ`, by (13), `u(z)=p.v.∑d_λ/(z-λ)` exists and, **for every `a∈Λ`**, `u(z)=d_a/(z-a)+∑_{λ≠a}d_λ(z-a)^N/((λ-a)^N(z-λ))-∑_{j=1}^N(z-a)^{j-1}S_j(a)`.
  Fix `a`; `f(z)=d_a dslope g a z+∑_{λ≠a}d_λ((z-a)/(λ-a))^N dslope g λ z-g(z)∑_j S_j(a)(z-a)^{j-1}` is entire (locally uniform convergence), `f=gu` off `Λ`, `f(λ)=d_λg'(λ)=c_λ`.
  For `z∈Q_b\Λ` use the formula with `a=b`: `|z-b| ≤ Cρ(b)`, `|z-λ| ≥ c|λ-b|`, `|g|e^{-φ} ≤ C min(1,|z-b|/ρ(b))`, so `|f(z)|e^{-φ(z)} ≤ C(|d_b|/ρ(b)+∑_jρ(b)^{j-1}|S_j(b)|+ρ(b)^N∑_{λ≠b}|d_λ|/|λ-b|^{N+1})`. Raise to `p`, integrate `σ(Q_b) ≤ C`, sum over `b`. (`Λ` is `σ`-null.)
* `p=∞` (omitted in the paper). `N ≥ 2`. `u(z)=d_0/z+p.v.∑_{λ≠0}d_λ(1/(z-λ)+1/λ)`, which exists by (13) with the terms `j=2..N`; `f=gu` as before. For `z∈Q_0` use this formula. For `z∈Q_b`, `b≠0`: `u(z)=d_b/(z-b)+d_b/b+A_b(z)-(-d_0/b+S(b))`, where `S` is the one of `RegularizedBounded` and `A_b(z)=∑_{λ≠b}d_λ(z-b)^N/((λ-b)^N(z-λ))-∑_{j=2}^N(z-b)^{j-1}S_j(b)`. All the terms times `|g|e^{-φ}` are bounded.

## Muckenhoupt (Section 5, remark after Lemma 3)
* `isMuckenhoupt_iff`: `ρ^{p-2}dm=ρ^pdσ`, `(ρ^{p-2})^{-1/(p-1)}=ρ^{q-2}`; the `1/p`-th power of (16), `(p-1)/p=1/q`. `isMuckenhoupt_symm` follows. `isMuckenhoupt_two`: the weight is 1. `isMuckenhoupt_of_bounds`: bounded above and below.
* `not_isMuckenhoupt_rpow`: `example_rpow`, discs `D(0,R)`, `R→∞`: `∫_Dρ^{p-2} ≥ cR^{2+(1-β/2)(p-2)}`, `∫_Dρ^{q-2} ≥ c`; (17) would give `R^{1-β/2+β/p} ≤ CR²`, but `-1-β/2+β/p=-1+β/2-β/q>0`. (NOTEBOOK: signs and exponents in the displays of the paper.)
* `exists_not_isMuckenhoupt`: `p<2`: `β>2q/(q-2)`; `p>2`: `isMuckenhoupt_symm`.
* `le_half_of_rpow`: Lemma 3 with **`ζ=0`** and `|z|→∞` (`0∉D(z)` since `ρ(z)=o(|z|)`): `|z|^{1-β/2} ≤ C|z|^{1-t}`. (NOTEBOOK: the paper takes `z=0`, which gives `t ≤ 2/β`.)

## CalderonZygmundWeighted (quoted from Stein, Ch. V, §4.2 Th. 2, §4.5.2)
`w=0` a.e. or `0<w` a.e. (if `w=0` on a set of positive measure of a disc, the second average is `∞`, so the first is 0). Let `v=w^{-1/(p-1)}`, locally integrable; `w(E)`, `v(E)` integrals. Dyadic squares `Q` of `ℂ` (transport of `TauCeti.dyadicCube` by `Complex.measurableEquivPi`), centre `c`, side `ℓ`, `Q*=ball c (8ℓ)`.
If `⟨|f|⟩_{Q*}=0` then `f=0` a.e. on `Q*` and there is nothing to prove; so below the average is positive.
1. *Recursion.* There are `C₀` and, for `Q` and `f`, disjoint dyadic `P_j ⊊ Q` with `∑|P_j| ≤ |Q|/2` and a.e. on `Q`: `|T(f1_{Q*})| ≤ C₀⟨|f|⟩_{Q*}+∑_j|T(f1_{P_j*})|1_{P_j}`. Let `E={x∈Q: |T(f1_{Q*})|>A⟨|f|⟩_{Q*} or M(f1_{Q*})>A⟨|f|⟩_{Q*}}`; by the weak (1,1) bounds (`HasStandardKernel.exists_mul_volume_lt_enorm_le`, `mul_meas_lt_uncenteredMaximalFunction_le`), `|E| ≤ |Q|/16` for `A` large. `P_j`: the Calderón–Zygmund squares of `1_E` at height `1/8`: contained in `Q` strictly, `|P_j∩E| ≤ |P_j|/2`, `∑|P_j| ≤ 8|E|`, `E⊆⋃P_j` a.e. As `ℓ_P ≤ ℓ_Q/2`, `P* ⊆ Q*`.
   On `P=P_j`: `T(f1_{Q*})=T(f1_{P*})+T(f1_{Q*\P*})`. The set `{x∈P: |T(f1_{P*})|>A'⟨|f|⟩_{P*}}` has measure `≤|P|/4`, so there is `x'∈P\E` outside it; there `⟨|f|⟩_{P*} ≤ C M(f1_{Q*})(x') ≤ CA⟨|f|⟩_{Q*}`, so `|T(f1_{Q*\P*})(x')| ≤ C⟨|f|⟩_{Q*}`. For `ξ∈P`, `y∉P*`: `2|ξ-x'|<|ξ-y|`, and the smoothness of `K` on dyadic annuli gives `|T(f1_{Q*\P*})(ξ)-T(f1_{Q*\P*})(x')| ≤ CM(f1_{Q*})(x')`. (`T` has the kernel off the support only a.e.: choose `x'` in the full-measure set.)
2. *Sparse bound.* Iterate: generations `G_0={Q}`, `G_{k+1}`; `|⋃G_k| ≤ 2^{-k}|Q|`, so a.e. on `Q`, `|T(f1_{Q*})| ≤ C₀∑_k∑_{P∈G_k}⟨|f|⟩_{P*}1_P`. `E_P=P\⋃(children)` are disjoint, `|E_P| ≥ |P|/2 ≥ c|P*|`.
3. *`A_p`.* Hölder: `|E|^p ≤ w(E)v(E)^{p-1}`. With `w(P*)v(P*)^{p-1} ≤ A|P*|^p`: `w(P*) ≤ Cw(E_P)`, `v(P*) ≤ Cv(E_P)`, and `w`, `v` are doubling. So `v(P*)w(P*)/|P*| ≤ A^{1/p}w(P*)^{1/q}v(P*)^{1/p} ≤ Cw(E_P)^{1/q}v(E_P)^{1/p}`.
   For `h≥0`, `f=Fv`: `∑_P⟨|f|⟩_{P*}∫_Ph w ≤ ∑(M_vF)(M_wh)`-values `≤ C∑_P(inf_{E_P}M_vF)v(E_P)^{1/p}(inf_{E_P}M_wh)w(E_P)^{1/q} ≤ C‖M_vF‖_{L^p(v)}‖M_wh‖_{L^q(w)} ≤ C'‖F‖_{L^p(v)}‖h‖_{L^q(w)}`, `‖F‖^p_{L^p(v)}=∫|f|^pw`. `M_v`, `M_w`: weak (1,1) for doubling measures, `L^∞`, Marcinkiewicz. Duality in `L^p(w)`.
4. For each of the four quadrants take squares `Q_n=` the dyadic square of side `2^n` at the origin; for `n` large `supp f⊆Q_n*`; monotone convergence.

## Beurling ((15))
1. For `f∈C_c^∞` let `u=` Cauchy transform, `∂̄u=f`, `|u| ≤ C/|z|`, `|∇u| ≤ C/|z|²` at infinity, and `Tf=-π∂u`. `∫|∂u|²=∫|∂̄u|²`: integrate by parts twice with a cutoff at scale `R`. So `‖Tf‖₂=π‖f‖₂` and `T` extends by density. For `f∈C_c^1` with Cauchy transform `u`, `Tf=-π∂u` a.e.: with mollifiers `f_n→f` in `L²`, all supported in one compact set, `∂u_n` is the Cauchy transform of `∂f_n`, which converges locally uniformly to the one of `∂f`, that is `∂u`.
2. Kernel: for `ζ∉supp f` differentiate `u(ζ)=(1/π)∫f(z)/(ζ-z)dm`; for general `f` vanishing off a compact `s` approximate by functions supported near `s`.
3. For `f∈C_c^1` and all `ζ` the limit exists: for small `ε` the integral over an annulus of `1/(ζ-z)²` is 0 and `|f(z)-f(ζ)| ≤ C|z-ζ|`; its value is `-π(∂u)(ζ)` (Green on `|z-ζ|>ε`).
4. Size: `|1/(x-y)²|`; smoothness: `|1/(x-y)²-1/(x-y')²| ≤ C|y-y'|/|x-y|³` if `2|y-y'|<|x-y|`; the kernel is symmetric.
* `exists_weighted_beurling_bound`: 3 and `exists_weighted_bound`.

## DiscreteBeurling (Theorem 15)
1. `d` with finite support in `Λ`, discs `D^{δ₁}(λ)` disjoint, `f=∑_λ d_λ/(πδ₁²ρ(λ)²)1_{D^{δ₁}(λ)}`; `∫|f|^pρ^{p-2} ≃ ∑|d_λ/ρ(λ)|^p`. For `0<δ<δ₁`: the average over `D^δ(b)` of `T(f-f1_{D^{δ₁}(b)})` is **exactly** `B_b(d)`: Fubini and the mean value property in `ζ` and in `z`. The average of `T(f1_{D^{δ₁}(b)})` is at most `|D^δ(b)|^{-1/2}‖T‖‖f1_{D^{δ₁}(b)}‖₂ ≤ C|d_b|/ρ(b)²`. So `|ρ(b)B_b|^p ≤ C∫_{D^δ(b)}|Tf|^pρ^{p-2}dm+C|d_b/ρ(b)|^p` (Jensen); sum over `b` and use `exists_weighted_bound`.
   (The paper evaluates `T[f]` at the points `λ'` and estimates the two parts of (21); the average form avoids point values of an `L²` function.)
2. *Absolute convergence*, from `A_p` alone: Hölder, and `∑_lρ(l)^q/|l-b|^{2q} ≤ C∫_{|z-b|≥cρ(b)}ρ^{q-2}|z-b|^{-2q}dm`. The measure `W=ρ^{p-2}dm` satisfies `W(B') ≥ c_0W(B)` for discs `B'⊂B` of comparable radius, so `W(D(b,3r)) ≥ (1+c)W(D(b,r))` and `W(D(b,r)) ≥ cr^ε` for `r ≥ 1`; by (17) `∫_{D(b,r)}ρ^{q-2} ≤ Cr^{2q-εq/p}`; sum over dyadic annuli.
3. General `d`: restrict to finite sets, dominated convergence for each `B_b`, Fatou for the sum over `b`.

## Main (Theorems 9–13)
* `summable_transform_one`: `|d_λ|/ρ(λ)∈ℓ¹` and `ρ(λ)/|λ-b|^n` is bounded for `λ≠b`, `n≥1` (`ρ(λ) ≤ |λ-b|/δ₀`, `|λ-b| ≥ δ₀ρ(b)`).
* An absolutely convergent series has its sum as principal value. `HasTransform` with `(l-b)^2` and `(b-l)^2` agree.
* Tail bounds: `1≤p≤2`: `lemma8_i`, `N=2`. `p>2`, `t>1/2`: `lemma8_ii`, `N=2`. Otherwise `N>1/t`.
* 9, 11(i), 12(i): ⇒ Necessity with `n=1`. ⇐ `n=2` comes from `theorem15` (`p=2`: `isMuckenhoupt_two`), then Sufficiency with `N=2`. 10, 11(ii), 12(ii), 12(iii): Necessity and Sufficiency.
* `transformSummable_of_memFock`: `lemma8_ii` with `N ≥ max(n, 2)`, `N>1/t`, `t` from `exists_isLemma3Exponent`.
* 13: `transformBounded_of_memFock`, `regularizedBounded_of_memFock`; `exists_memFock_top_of_transformBounded`.

## Classical (Theorem 2)
`φ=|z|²`, `Δφ=4dm`, `ρ=1/(2√π)`; `d_φ=2√π|z-w|`; every `t∈(0,1)` is a Lemma 3 exponent. `theorem2_tau_*`: `isSigmaType_iff_isMultiplier`: uniform and `ρ`-separation, Euclidean and `d_φ` distances differ by constants. Theorems 10; 9, 11(i), 12(i) (`isMuckenhoupt_of_bounds`, `t=3/4`); 13 with `N=2`.
`isSigmaType_sigma`: `σ` is `PeriodPair.weierstrassSigma` of `√(π/2)(1,i)`; `s₂=0` by `sigmaCorrection_smul` with `c=i`, so `quasiPeriod_sub_sigmaCorrection_mul` gives `η(l)=2l̄` (area `π/2`), `|σ(z+l)|=|σ(z)|e^{2Re(z l̄)+|l|²}`; hence `|σ(z)|e^{-|z|²}` is periodic. It is `≃ d(z,Λ)` on a compact fundamental domain because the zeros are simple and are exactly `Λ`.
`exists_isSigmaType`: Theorem 7.

## Multiplier (Theorem 7 = [8, Theorem 17])
Port of `theorem17` of MR2006561 (`Multiplier.lean` and its closure, about 6900 lines), then `isMultiplier_of_bounds`.

## Not formalized
Theorem 1 (Seip, Seip–Wallstén), Theorem 5 (=[8, Theorem B]) and `D⁺=1/2π` ([8, Lemma 37]) are quoted in the paper and are not used in any proof; [8] is formalized in MR2006561. The paragraph on Gabor frames is a comment.
Also not stated: that the square lattice and `Z(τ)` have critical density `2/π`; that `t` can be arbitrarily close to 1 for `|z|²` (every `t` is used for constant `ρ` in Classical); that in (16) it suffices to check large discs; `T` as an operator on all of `L^p(ω)`; the convergence of (18) for `p>2`, `t>1/2` without `A_p`, which is false (NOTEBOOK).
Definitions 1, 3, 5 (sampling, interpolation, density) are only used in the quoted theorems. (2), (3), Lemma 4 and Lemma 6 are in the vendored files.

## Deviations from the proofs of the paper
Cutoff instead of contours; Hölder instead of Riesz–Thorin in Lemma 8(ii); Lemma 14 expanded at any `a∈Λ`; averages in Theorem 15; convergence of (18) from `A_p`; necessity and sufficiency for `p=∞`, omitted in the paper; sparse domination for the bound quoted from Stein.
