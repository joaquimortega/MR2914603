# Review C: `blueprint/BLUEPRINT.md` against `FockTraces/*.lean` and the paper

**No blockers.** I found no false or unprovable Lean statement, and no step of the blueprint whose conclusion is false.
There is 1 MAJOR finding (a missing step, short to fill) and 11 MINOR ones. All are gaps or omissions in the written text, except C-8 (an unused hypothesis in a Lean statement).
Method: everything redone by hand. The algebraic identities (13), `u(z)` on `Q_b`, the subtraction `a=0`/`a=b`, and the sign of the residue identity were also checked numerically (finite `Λ`, `N=3`, `n=2`). Nothing was compiled, and no tracked file was changed.

## Findings

### MAJOR
**C-1. `BLUEPRINT.md`, Beurling step 1 (for `Beurling.lean:27`).** The second clause of `exists_beurlingOperator` is about `f ∈ C¹_c`. Step 1 defines `T` and proves `Tf=-π∂u` only for `f ∈ C_c^∞`. Step 3 shows only that the pointwise limit is `-π∂u(ζ)`. So `T f = -π∂u` a.e. is not proved for `f ∈ C¹_c`, and `exists_weighted_beurling_bound` uses it. Step 1 cannot simply be repeated: for `f ∈ C¹_c` one only has `u ∈ C¹` from the library, and the double integration by parts needs second derivatives.
*Correction.* Let `f_n=f*η_n`. Then `f_n→f` in `L²`, so `Tf_n→Tf` in `L²`, and a.e. for a subsequence. Also `∂u=𝒞(∂f)` for `f∈C¹_c`, and `∂f_n→∂f` uniformly with supports in one compact set, so `∂u_n→∂u` locally uniformly (`norm_cauchyTransform_le_of_support_subset`). Hence `Tf=-π∂u` a.e.
(Tau Ceti has this: `Analysis/Complex/Wirtinger/Beurling/{Basic,Cauchy,Lp}.lean`, including the `C¹` case `…ae_eq_beurlingLp_of_contDiff_one`. These modules are **not compiled**. Its operator `B` gives `T=-πB`, so if compiled they would replace step 1 and this missing link. They contain neither the kernel formula of step 2 nor the existence of the limit at *every* `ζ` with the value `-π∂u(ζ)`, step 3.)

### MINOR
**C-2. Lattice, `exists_summable_massRadius_div_pow` (`Lattice.lean:81`).** The statement has an arbitrary `a : ℂ`. The proof uses `|λ-a| ≥ δ₀ρ(a)` and `exists_tsum_massRadius_sq_le`, and both need `a∈Λ`.
*Correction.* If `a∉Λ`, then `Λ∪{a}` is again `ρ`-separated: `dist(a,Λ)>0` by local finiteness, and `ρ(λ) ≤ ρ(a)+|λ-a|`. Apply the proof to `Λ∪{a}`. (`n-η>2` is enough; `n>3+η` is fine.)

**C-3. Potentials (i): the Tau Ceti references do not give what is written.**
* There are two files `SchurTest.lean`. The compiled one (`MeasureTheory/Integral/SchurTest`) is the **unweighted** test. The weighted one (`Analysis/MeanInequalities/SchurTest`, `ENNReal.tsum_tsum_mul_mul_le_of_tsum_le`) is **not compiled**.
* `RieszThorin` asks for a linear `T` on *all* simple functions. On an infinite `Λ` these include constants, for which `∑_l K_2(b,l)` can diverge. One must first truncate to finite sets of `l`.

*Correction (all `1≤p≤2` at once, with the compiled file).* Apply `TauCeti.lintegral_rpow_lintegral_mul_le` with both measures `∑_bρ(b)^pδ_b`, `k(b,l)=K(b,l)/(ρ(b)ρ(l)^{p-1})`, `g=d̃/ρ`. The left side is `∑_b(∑_lKd̃)^p` and the right side `C∑d̃^p`.
Rows: `ρ(b)^{-1}∑_lKρ(l) ≤ C`. Columns: `ρ(l)^{1-p}∑_bKρ(b)^{p-1} ≤ C`, that is `∑_bρ(b)^{p+1}/|b-l|³ ≤ Cρ(l)^{p-2}`.
This last sum is **not** among the Lattice lemmas. It follows from `ρ(b)^{p-1} ≤ A(ρ(l)^t|b-l|^{1-t})^{p-1}` and `exists_tsum_massRadius_sq_le` with `s=1-(1-t)(p-1) ≥ t>0`. So the SIMPLIFICATION remark (weight `ρ^{1/q}`) is correct, but it needs this extra sum.

**C-4. Residues step 1, `k ≥ 2`.** "`∫∂̄χ(w-a)^{-k}=0` since `∂̄χ` vanishes near `a`" is not a reason: for `k=1` the same hypothesis holds and the integral is `-π`.
*Correction.* `(1/π)∫∂̄χ(w)/(ζ-w)dm=χ(ζ)=1` for `ζ` near `a`. Differentiate `k-1 ≥ 1` times in `ζ` at `a`; this is allowed because `∂̄χ=0` near `a`.

**C-5. `tendsto_deriv_lemma14Const` (`Representation.lean:41`) has no proof in the blueprint.**
*Correction.* `zf/g=f/dslope g 0` for `z≠0`. The right side is holomorphic near 0 (`dslope g 0 0=g'(0)≠0`), so its derivative tends to its value at 0, which is computed under `lemma14_i`.

**C-6. `isSigmaType_iff_isMultiplier` (`Classical.lean:31`) is only implicit.** Missing: `(‖·‖², 4•volume)` is a doubling weight (`example_rpow` with `β=2`, `rpowDensity 2=4•volume`); `phiInfDist=2√π·infDist` for `Λ≠∅` (both notions of density imply `Λ≠∅`); and `MemBargmann p ↔ MemFock φ μ (ofReal p)`, since `ρ` is constant. For `s₂=0` one also needs `sigmaCorrection_eq_of_lattice_eq` (it exists): `s₂(iL)=i^{-2}s₂(L)=-s₂(L)` and `iL=L` as lattices.

**C-7. CalderonZygmundWeighted step 1.** If `⟨|f|⟩_{Q*}=0`, the weak bound at height 0 gives nothing about `|E|`. Add: then `f1_{Q*}=0` a.e., `T(f1_{Q*})=0`, and there are no `P_j`. The same remark is needed for the set `{|T(f1_{P*})|>A'⟨|f|⟩_{P*}}` when `⟨|f|⟩_{P*}=0`: it is null.

**C-8. `Muckenhoupt.lean:56`: the hypothesis `hp : p < 2` is not used.** From `β>0` and `q-βq/2+β<0` one gets `β(q-2)/2>q>0`, so `q>2` and `p<2`. The proof of the blueprint never uses `p<2`, so the unused-variable linter will complain, and `GUIDE_impl.md` makes the implementer stop. *Correction.* Delete `hp` before freezing, and say in the docstring that `p<2` is automatic.

**C-9. Estimates, `exists_tsum_quotient_lt_top`.** The separation of `{Z_b}` is written with `ρ(b)`; `IsRhoSeparated` needs `ρ(Z_b)`. Add `ρ(Z_b) ≤ (1+δ)ρ(b)` (`ρ` is 1-Lipschitz). The conditions on `δ₂` should be explicit: `δ₂ ≤ δ₀/4` suffices for the separation, for `d(Z_b,Λ)=δρ(b)` and for the factor 2.

**C-10. A mistake of the paper that is not marked NOTEBOOK (p. 235, after (18)).** The paper says that by Lemma 8 the sum (18) converges absolutely for `1≤p≤2`, and for `2<p<∞` if `t>1/2`. Lemma 8 with `N=2` has the exponent **3**, not 2, so it does not give this.
* For `p≤2` the claim is true by another argument: Hölder and `ρ(λ)^{q-2} ≤ C|λ-b|^{(1-t)(q-2)}`.
* For `p>2` it is **false** without `A_p`. Take `φ=|z|³`: `ρ≃(1+|z|)^{-1/2}`, and `t=2/3>1/2` is a Lemma 3 exponent. For a critical lattice, `∑ρ(λ)^q/|λ-b|^{2q} ≃ ∫^∞ r^{(2-q)/2-2q}r dr`, which diverges iff `q ≤ 6/5`, i.e. `p ≥ 6`. By duality some `d∈ℓ^p(ρ^{-1})` has `∑|d_λ|/|λ-b|²=∞`.

Theorem 15 itself is not affected: in this example `ρ^{p-2}∉A_p` exactly for `p≥6`. The blueprint's proof "from `A_p` alone" is correct and really is needed; it should say that it replaces a wrong citation.

**C-11. A second unmarked mistake of the paper: Lemma 4(ii), upper exponent `2-δ`.** False for `φ=|z|^γ`, `γ≥4`: `d_φ(0,ζ)≃|ζ|^{γ/2}`. The vendored `lemma2_6_far` has the correct exponent `1/δ`, and only the lower bound and the finiteness of the upper bound are used, so nothing breaks. Add it to the NOTEBOOK items.

**C-12. Housekeeping.** `Main.lean` imports only `FockTraces.Defs`; it needs Necessity, Sufficiency and DiscreteBeurling. `GUIDE_impl.md` refers to `blueprint/Mx_*.md`, which do not exist. `M_v`, `M_w` need the uncentred maximal theorem for a doubling measure: only the weak (1,1) bound is compiled (`MaximalFunction/Doubling`), and `Marcinkiewicz/InfiniteEndpoint` is compiled, so the route of the blueprint works. `MaximalFunction/WeightedUncentered` is about Haar measures only, so it would not give `M_v`, `M_w` even if it were compiled.

## Deviations from the paper that the blueprint does not declare
| Where | Paper | Blueprint |
|---|---|---|
| Lemma 8(ii) | Riesz–Thorin | Hölder (written, but not marked as a change) |
| Lemma 14, (14) | expansion at `0∈Λ` | expansion at any `a∈Λ` (said in the Lean docstring only) |
| Necessity, `n≥2`, `p=∞`; Sufficiency, `p=∞` | "similar and omitted" | full proof (marked for sufficiency, not for necessity) |
| (18), absolute convergence | Lemma 8 (wrong, C-10) | Hölder and `A_p`; `t>1/2` dropped (Lean docstring only) |
| Weighted bound for `T` | quoted from Stein | proved by sparse domination (Lean docstring only) |

Declared: the cutoff in place of `γ(R)`, and averages in place of `T[f](λ')`. In Theorems 11(ii), 12(ii), 12(iii) the hypotheses "not `A_p`" and `t≤1/2` are dropped; this is declared in Lean and correct.

## Checked and correct
**Lattice.** All exponents: `s=t` in the cube sum; `ρ(b)^{-1/t-s}=ρ(b)^{-N}` with `s=N-1/t`. Comparison `d_φ(z,Λ)≃d(z,Λ)/ρ(z)`, the cells, and the last claim of `exists_cell_bounds`.

**Potentials.** `ℓ¹`, `ℓ²`, `ℓ^∞` bounds, and `N≥2` from `N>1/t>1`.

**Residues.**
* `χ_R`: `s∈[0,1]` gives `0≤R-|z|≤ρ̃`. The two terms of `∇s` are `≤2/ρ̃` and `≤|∇ρ̃|/ρ̃`, so `|∇χ_R|≤C/ρ`.
* Sign: `𝒞(∂̄χ)(λ)=χ(λ)` gives `(1/π)∫∂̄χ/(w-λ)=-χ(λ)`, hence the stated identity. Points `λ` inside the layer are treated correctly.
* Layer: on each ray the length is `≤Cρ_θ` and `1/ρ≤A/ρ_θ`, so `∫_{L_R}dm/ρ≤CR`. Final bound `CεR^{1-n}`, for the integral and for `∑(1-χ_R)`. The limit is exactly the `HasPVSum` of the statement.

**Representation.** `h=o(|z|^m)`, degree `≤m-1`, coefficients `laurentCoeff f g a k`, identity (13), the value of `w₀`, Remarks 1–3.

**Necessity.** Orthogonality of `ω_k` (`|j-n|≤N-1`). All bounds are uniform in `b`, including that of `laurentCoeff f g b 1`. The subtraction for (ii) of Theorem 13 is right with the separated terms `λ=0` and `λ=b`, and both principal values exist before they are subtracted.

**Sufficiency.** `p<∞`: existence of `u` for every centre `a`, `f` entire, `f(λ)=c_λ`, the bound on `Q_b`. `p=∞`: the formula for `u` on `Q_b` is correct, its last bracket is exactly `RegularizedBounded`, `|d_b/b|≤C/δ₀` uses `0∈Λ`, and `Q_0` is treated apart.

**CalderonZygmundWeighted** (besides C-7).
* `|P∩E|≤4|P|/8`, `∑|P_j|≤8|E|≤|Q|/2`; `P_j⊊Q` since `|E|<|Q|/8`; `P*⊆Q*` (`4ℓ+ℓ/√2<8ℓ`).
* `2|ξ-x'|≤2√2ℓ<(8-1/√2)ℓ≤|ξ-y|`; the first-variable half of the smoothness condition is used.
* `x'` exists because `|P|/2+|P|/4<|P|`.
* `A_p`: Hölder with `q/p=1/(p-1)`, `v^{1-p}=w`, `w(P*)≤Cw(E_P)`, `v(P*)≤Cv(E_P)`, the exponents `1/q`, `1/p`, the duality. The case `w=0` on a set of positive measure, with `0^{-1/(p-1)}=∞` in `ℝ≥0∞`.

**Beurling.** `Tf=-π∂u`, `‖Tf‖₂=π‖f‖₂` for smooth `f`; kernel bounds (constant 10 for each of the two differences, so 20 in `HasStandardKernel`, which bounds their sum), exponent `δ=1`, dimension 2.

**DiscreteBeurling.** The average is exactly `B_b(d)` (disjoint discs, `δ<δ₁`). `‖f1‖₂≃|d_b|/ρ(b)`. Jensen. `W(D(b,r))≥cr^ε`, `∫_{D(b,r)}ρ^{q-2}≤Cr^{2q-εq/p}`, and the series over annuli converges. Its constant depends on `b`, which is enough because Lean asks for `Summable` for each `b`; the norm bound comes from Fatou and is uniform.

**Muckenhoupt and NOTEBOOK claims** (checked on the page images).
* `w₀`, p. 231: `f(0)` and the square are missing. Correct.
* p. 235: the first factor has the exponent `1/q` instead of `1/p`, and `+γ/q` should be `-γ/q`. Correct.
* Remark after Lemma 3: `z=0` gives `t≤2/γ`; one needs `ζ=0`. Correct.

**Main, Classical, Multiplier.** The case distinctions (`N=2`, `1/t<2`), `N≥2` in Theorem 13(iii), `ρ=1/(2√π)`, `η(l)=2l̄`, `|σ(z+l)|`. `theorem17` of MR2006561 has the prescribed zero and the Euclidean form needed by `isMultiplier_of_bounds`; I did not verify the figure of 6900 lines: the files of `MarcoMassanedaOrtega/` not yet vendored have about 6400 lines, and they also use parts of `OrtegaCerdaMultipliers` (rectangles, quadrature, weak log-modulus) for which I did not look for substitutes in the toolkit.

**Quoted lemmas.** These exist and say what is needed: `lemma2`, `corollary3`, `remark1_five`, `lemma2_6_near/far`, `continuous_phiDist`, `sigma_rhoBall_bounds`, `norm_deriv_bounds`, `bessel_inequality`, `bessel_local` (use `Λ={z}`), `MemFock.of_le`, `theorem14_regular`, `cauchyTransform_dbar`, `example_rpow`, `exists_mul_volume_lt_enorm_le`, `mul_meas_lt_uncenteredMaximalFunction_le`, `dyadicCube` and the Calderón–Zygmund cubes (height `t`, upper average `4t`), `weierstrassSigma`, `sigmaCorrection_smul`, `quasiPeriod_sub_sigmaCorrection_mul`. Exception: Schur's test (C-3). There is no `MemFock.sub`; `fockNorm_add_le` and `fockNorm_const_mul` give it (Remarks 1, 2).
