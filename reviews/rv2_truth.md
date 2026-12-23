# Review B: truth and non-vacuity of the statements of `FockTraces/*.lean`

**Verdict: no blockers and no false or vacuous statement found.** 65 sorried statements: 65 true, 0 false, 0 unclear.
One correction to make before freezing (m1), four minor remarks.
Method: arguments by hand from the definitions, the Mathlib conventions and the blueprint. "True" means that I have a proof sketch, not a Lean proof.
Lean was used only for m1, one redundancy and some parsing (`scratch/review_B_muck.lean`, compiles, no `sorry`).
The paper was read with pdftotext; only the pages of Theorems 9–13 and Lemma 14 (pp. 230–231) were compared as images.

## Findings
* **m1. MINOR, fix before the freeze. `Muckenhoupt.lean:49` `isMuckenhoupt_of_bounds`: `hμ : IsDoublingMeasure μ Cd` (and `Cd`) is not needed.**
  `0 < A` and `h` give `ρ ≥ A⁻¹ > 0`, and `ρ` is continuous for every measure (`MMO.continuous_massRadius_any`).
  Proved without `hμ` in `scratch/review_B_muck.lean` (`of_bounds'`, standard axioms only). GUIDE_impl tells the implementer to stop on an unused hypothesis.
  Correction: remove `{Cd : ℝ≥0} (hμ : …)` in `Muckenhoupt.lean:49` and regenerate `FockTracesChallenge.lean` (copy at line 773).
  (By hand: `hA` is redundant too. `A<0` is impossible since `ρ ≥ 0`; `A=0` forces `ρ=0`, and the weight is constantly 0 or 1. Keep it: it is natural and the proof uses it.)
* **m2. MINOR, no change needed. `Main.lean:81` `theorem12_i`: `t > 1/2` (and `t`) is not needed.** With `f=∑|d_l|ρ(l)⁻²1_{D(l)}` (small disjoint discs),
  `ρ(b)²∑_{l≠b}|d_l|/|b-l|³ ≤ Cρ(b)·inf_{D(b)}Mf`, and `M` is bounded on `L^p(ρ^{p-2})`, so `A_p` alone gives `HasTailBound μ Λ p 2` for all `1<p<∞`.
  The statement is the one of the paper and is true; the blueprint proof uses `ht`, `ht2`. The docstrings of 11(ii), 12(ii), 12(iii), 15 record such facts, so it could be recorded here.
* **m3. MINOR, no change needed. Hypotheses implied by the others, but used by the written proofs:**
  `hβ` in `not_isMuckenhoupt_rpow` (`Muckenhoupt.lean:56`, checked in Lean); `hb` in `summable_transform_one` (`Main.lean:51`; for `b ∉ Λ`, `d(b,Λ)>0` is enough);
  `hN1` in `exists_memFock_of_transformSummable` (`Sufficiency.lean:27`; `HasTailBound μ (zeroSet g) p 0` is false: take `d=ρ1_{D(0,R)}`; the left side is `≥ c R^{(1-β)p}` times the sum on the right).
* **m4. MINOR, blueprint text (`BLUEPRINT.md:14`). `Lattice.lean:81` `exists_summable_massRadius_div_pow`** is stated for every `a : ℂ`, but the proof uses `|λ-a| ≥ δ₀ρ(a)`, which needs `a ∈ Λ`.
  The statement is true: `Λ ∩ closedBall a 1` is finite, and outside it `|λ-a|>1`. Add this to the blueprint.
* **m5. MINOR, blueprint text (`BLUEPRINT.md:29`). `Estimates.lean:56` `exists_tsum_quotient_lt_top`:** the separation `δ₀-2δ` must stay positive, so `δ₂ < δ₀/2` strictly (say `δ₀/4`), and `ρ(Z_b) ≤ (1+δ)ρ(b)` is needed to compare with `max(ρ(Z_b),ρ(Z_{b'}))`.

## Definitions and conventions
* `massRadius`, `phiDist`: `ρ>0` under `IsDoublingWeight`/`IsDoublingMeasure`; `ρ=sInf ∅=0` only for measures excluded by the hypotheses (except `isMuckenhoupt_two`, true anyway).
* `phiInfDist`, `infDist` over `∅`: excluded, since `dense` gives `zeroSet g ≠ ∅`. The `iInf` is bounded below by 0.
* `HasPVSum`: `finsum` would be 0 on an infinite support, but `Λ ∩ ball 0 R` is finite for `ρ`-separated `Λ` (`finite_inter_closedBall`). The limit is unique, so `∃ S` in the transform conditions is harmless.
* `n - 1` in ℕ: always used with `n ≥ 1`. `IsLemma3Exponent`: the bases are positive, since `ζ ∉ D(z)` gives `|z-ζ| ≥ ρ(z) > 0`.
* `IsMuckenhoupt`: `w=0` a.e. qualifies (`0·∞=0`). If `w=0` on a set of positive measure, the second average is `∞` on all large discs, so `w=0` a.e. The exponents agree with (16).
* `HasTailBound`: if the right sum is `∞`, `C>0` can be chosen. If the right side is finite, all the inner sums are finite (`ρ(b)^N>0`), as Sufficiency needs. `Λ=∅` and a singleton are fine.
* `RegularizedBounded`: `-c 0 / (…)` is `(-c₀)/(…)`; `-‖z‖ ^ 2` is `-(‖z‖²)`; `sigma` elaborates with `cexp` and the coercions expected (printed). The product is multipliable (`1+O(|l|⁻³)`), also at lattice points.
* Satisfiable: `|z|²` with `4 dm`, `σ`, `ρ` constant, every `t∈(0,1)`; `|z|^β` gives non-constant `ρ`, both with and without `A_p`.

## Statements
### Lattice
* `exists_isLemma3Exponent`: true (`MMO.lemma2`, `t` is its `δ`; `t` before `μ`, `C` after it).
* `exists_massRadius_comparable`: true (`corollary3` with `r=max 1 K`; `K<0` is vacuous).
* `IsLemma3Exponent.exists_massRadius_le`: true (two ranges, `|z-ζ|≥ρ(z)` and `δρ(z)≤|z-ζ|<ρ(z)`; `|z-ζ|>0`).
* `finite_inter_closedBall`: true (disjoint discs, `ρ` bounded below on compacts; `R<0` gives `∅`).
* `exists_tsum_massRadius_sq_le`: true (integral of `|w|^{-2-s}` over `|w|≥cρ(b)`, `= C ρ(b)^{-s}`).
* `exists_tsum_massRadius_cube_le`: true (previous one with `s=t`, powers of `ρ(b)` cancel).
* `IsLemma3Exponent.exists_tsum_massRadius_le`: true (recomputed: `s=N-1/t>0`, `ρ(b)^{-1/t-s}=ρ(b)^{-N}`).
* `exists_summable_massRadius_div_pow`: true for every `a` (m4).
* `IsMultiplier.exists_bounds`: true (`lemma2_6_near/far`, `norm_deriv_bounds`; constants enlarged so that `C≥1`, `δ≤1`).
* `isMultiplier_of_bounds`: true (the same comparison backwards).
* `IsMultiplier.exists_cell_bounds`: true (infimum attained; closed also for `b∉Λ`; last claim checked for `|z-l|<ρ(z)` and `≥ρ(z)`).
### Estimates
* `seqNorm_lt_top_iff`: true (`|c/g'|/ρ ≃ |c|e^{-φ}`, `(ofReal p).toReal=p`, `1/p>0`).
* `seqNorm_top_lt_top_iff`: true (same with sup).
* `seqNorm_lt_top_of_memFock`: true (`bessel_inequality`, includes `p=∞`).
* `tendsto_norm_mul_exp_cocompact`: true (local mean, `ρ(z)=O(|z|^β)`, `β<1`).
* `memFock_top_of_memFock`: true (`MemFock.of_le`).
* `exists_tsum_quotient_lt_top`: true (`δ₂` depends only on `g`, not on `p`, `f`, `Z`; `M` after `f`) (m5).
### Potentials
* `lemma8_i`: true (`ℓ¹` and the Schur bounds with weight `ρ` recomputed; the simplification with `ρ^{1/q}` in the blueprint is also correct).
* `lemma8_ii`: true (`N>1/t>1` gives `N≥2`; `ℓ¹`, `ℓ^∞`, Hölder; all `1≤p<∞`).
* `lemma8_ii_top`: true (`M<0` forces `Λ=∅`; `C` before `d`, `M`).
### Residues and Representation
* `hasPVSum_div_pow`: true (contour `O(R^{1-n})`; sign and Laurent index checked; discs centred at 0 with any `a∈Λ` are harmless).
* `hasPVSum_div_pow_of_tendsto`: true (`o(1)·R^{1-n}`, `n≥1`).
* `hasPVSum_of_memFock_top`: true (identity (13) checked; `laurentCoeff f g a 1` is the constant term of `f/g` at `a`).
* `tendsto_deriv_lemma14Const`: true (`zf/g=f/dslope g 0` off 0; derivative recomputed; the correction of the paper's `w₀` is right).
* `lemma14_i`: true (case `a=0`; `g z≠0` gives `z≠0`).
* `lemma14_ii`: true (`p.v.∑d_l/(l-a)=-laurentCoeff f g a 1` cancels the constant; does not need `0∈Λ`).
* `remark1`: true (`|g|≤Ce^φ` by `dense`; continuity on `Λ`).
* `remark2`: true (consistent: `g∉F^p` for `p<∞`).
* `remark3`: true (`ρ(l)/|z-l|` bounded for fixed `z∉Λ`, `(d_l/ρ(l))∈ℓ¹`).
### Necessity and Sufficiency
* `transformSummable_of_hasTailBound`: true (roots of unity separate `1≤j≤N`; signs checked).
* `transformBounded_of_memFock`: true (`N≥n`, `N>1/t`; `t` from `exists_isLemma3Exponent`).
* `regularizedBounded_of_memFock`: true (recomputed: `-d₀/b+S(b)=c₁(0)-c₁(b)+d_b/b`, `|d_b/b|≤C/δ₀`).
* `exists_memFock_of_transformSummable`: true (`u` does not depend on `a`; bound on `Q_b`; `σ(Q_b)≤C`) (m3).
* `exists_memFock_top_of_transformBounded`: true (recomputed: `u=d_b/(z-b)+d_b/b+A_b-(-d₀/b+S(b))` on `Q_b`; on `Q_0`, `b=0` is covered by `hS`).
### Main
* `theorem9`: true (`N=2`; `n=2` from Theorem 15 with `p=2`; `(2:ℝ≥0∞)=ofReal 2`).
* `theorem10`: true (the `tsum`s are meaningful because (i) is a conjunct).
* `summable_transform_one`: true (`n≥1` is needed: `d` need not be in `ℓ¹` where `ρ` is unbounded) (m3).
* `theorem11_i`: true (Theorem 15 and `lemma8_i`).
* `theorem11_ii`: true, also when `ρ^{p-2}` is `A_p` ((c) is then automatic).
* `theorem12_i`: true (`1/t<2`, `N=2`) (m2).
* `theorem12_ii`: true, also when `ρ^{p-2}` is `A_p`.
* `theorem12_iii`: true for every `t∈(0,1)` (⇒ for any `N`, ⇐ for the given `N`; `N≥2` automatically).
* `transformSummable_of_memFock`: true (`lemma8_ii` with `N≥n`, `N>1/t`).
* `theorem13`: true (`0∈Λ` is needed for (ii) as written).
### Muckenhoupt
* `isMuckenhoupt_iff`: true (`-(p-2)/(p-1)=q-2`; `1/p`-th power; `0<|D|<∞`; `ρ` continuous and positive).
* `isMuckenhoupt_symm`: true.
* `isMuckenhoupt_two`: true for every `μ` (`x^(0:ℝ)=1`, also at `x=0`).
* `isMuckenhoupt_of_bounds`: true, with an unused hypothesis (m1).
* `not_isMuckenhoupt_rpow`: true (`-1-β/2+β/p=-(q-βq/2+β)/q>0`; `h` forces `β>2`) (m3).
* `exists_not_isMuckenhoupt`: true (`p<2`: `β>2q/(q-2)`; `p>2`: symmetry).
* `IsLemma3Exponent.le_half_of_rpow`: true (`ζ=0`, `z→∞`: `1-β/2≤1-t`; the paper's `z=0` only gives `t≤2/β`).
### Calderón–Zygmund, Beurling, Theorem 15
* `exists_weighted_bound`: true (classical; the case `w=0` a.e. is trivial; the constants of the sparse argument, `8ℓ`, `1/16`, `1/8`, `1/4`, are consistent).
* `exists_beurlingOperator`: true (`K` size and smoothness with `δ=1`, `finrank=2`; sign `Tf=-π∂u`; `f(z)/(ζ-z)²` matches `K ζ z`).
* `exists_weighted_beurling_bound`: true (limit at every `ζ` for `C¹_c`; `u=Tf` a.e.; `A` before `f`).
* `theorem15`: true, also for `p>2` without `t>1/2`. Convergence: Hölder, and `∫_{|z-b|≥cρ(b)}ρ^{q-2}|z-b|^{-2q}dm<∞` because `ρ^{q-2}∈A_q` (recomputed: `v(D_r)≤Cr^{2q-ε(q-1)}`, `ε(q-1)=εq/p`). The bound: the average of `T(f-f1_{D(b)})` over `D^δ(b)` is `B_b(d)`. Finite support first, then Fatou.
### Multiplier and Classical
* `theorem7`: true (`theorem17_uniform` of MR2006561 has the prescribed zero, then `isMultiplier_of_bounds`).
* `isSigmaType_sigma`: true (cell area `π/2`, `η(l)=2l̄`, `|σ|e^{-|z|²}` periodic, no quadratic correction by symmetry).
* `isSigmaType_iff_isMultiplier`: true (`4πρ²=1`, `d_φ=2√π|z-w|`).
* `exists_isSigmaType`: true (`theorem7` and the previous one).
* `theorem2_tau_one`: true (Theorem 10, `ρ` constant).
* `theorem2_tau_rpow`: true (9, 11(i), 12(i) with `t=3/4`; `Summable` and `∑' ofReal<∞` agree for nonnegative terms).
* `theorem2_tau_top`: true (Theorem 13; `N=2>1/t` with `t=3/4`, so only `n=2` is needed).
* `theorem2_one`: true (`theorem2_tau_one` with `τ=σ`, `Z(σ)=squareLattice`).
* `theorem2_rpow`: true (`theorem2_tau_rpow`, same).
* `theorem2_top`: true (`theorem2_tau_top`, same; `σ(0)=0` and `0∈squareLattice`).

## Interfaces
* Necessity: `exists_tsum_quotient_lt_top` gives the `p<∞` and `p=∞` bounds and `|l-b|≤2|Z_b-l|`; the principal values come from Residues; the tail from `HasTailBound`/`lemma8_ii_top`. Enough.
* Sufficiency: `exists_cell_bounds` (cover, `R₁`, `σ(Q_b)≤C`, `|l-b|≤C|z-l|`) and `MultiplierBounds.norm_le`, `le_deriv`. Enough.
* Theorem 15 is for a general separated `Λ`, so it cannot use `exists_cell_bounds`; it only needs disjoint discs, which follow from the separation. It feeds `n=2` through `seqNorm_lt_top_iff`. Enough.
* Beurling → Theorem 15: `exists_weighted_bound` applies to bounded functions with compact support, i.e. to `d` with finite support. Enough.
* Residues: `theorem14_regular` gives `S` smooth, `S≃ρ⁻²`, `|∇S|≤Cρ⁻³`, as the cutoff needs. The names quoted in the blueprint that I searched (TauCeti, toolkit) exist.
* Remark, not a defect: `regularizedBounded_of_memFock` needs `laurentCoeff f g b 1` bounded in `b`, which no statement gives (`transformBounded_of_memFock` has `n≥2`). Both are in `Necessity.lean`: a common private lemma is enough.
