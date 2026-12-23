# Quality pass (Tau Ceti filters)

Final pass (23 December 2026) on the finished formalization (tag `proved`), with the guide `GUIDE_quality.md`: four agents on disjoint groups of modules.

Mechanical checks on the final tree:

* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats` in `FockTraces/`, `MarcoMassanedaOrtega/` and `WeightedFock/`.
* The 45 theorems of `comparator/challenge.json` depend only on `propext`, `Classical.choice` and `Quot.sound`.
* The library builds without warnings with the Mathlib standard linter set.
* `#lint` (14 linters): 0 errors in 513 declarations of `FockTraces`, 623 of `MarcoMassanedaOrtega` and 37 of `WeightedFock`, plus the automatically generated ones.
* No line is longer than 100 characters.
* `scripts/check_binders.py FockTraces`: 0 numerals or variables of doubtful type. In the statements of the comparator the variables of type `ℕ` or `ℤ` are exponents and indices of the lattice.
* `scripts/check_statements.py scaffold-reviewed .`: one statement of the reviewed scaffold has changed, `exists_weighted_bound`, by dropping the hypothesis that `f` is bounded, which is not needed.
* `lake comparator` accepts the 45 theorems (`comparator/last_run.log`).

What changed:

- **Q1, library duplicates.** Replaced by library lemmas, among others: differentiability of `dslope`, compactness of squares, averages and essential suprema (Mathlib); integrals of `1/|z - w|` over discs, Minkowski's inequality for series in `ℝ≥0∞` (Tau Ceti); polar coordinates, integration by parts for `∂̄` (AnalysisToolkit);
  separated sets, their countability and the sums over their discs (`MarcoMassanedaOrtega/`). `exact?` was tried on the general statements; some attempts ended with a timeout, among them Schur's test with weights, and the other helpers were compared by reading and by name, so other duplicates cannot be excluded.
- **Q2, project duplicates.** One lemma each for: the calculus of principal values, the zeros of a multiplier in a disc, the derivative at them, identity (13) (`Representation/PrincipalValue.lean`); `ρ(z) = o(|z|)` (`exists_massRadius_le_mul_norm_add`); the supremum bound of a function of `F^∞_φ` (`norm_mul_exp_le_toReal_fockNorm_top`);
  the kernel estimates that are common to both parts of Lemma 8.
- **Q3, hypotheses, imports, visibility.** Helpers that only one file uses are private. Imports that are not needed were removed, by hand.
- **Q4, proofs.** Long proofs were split into lemmas that state a step of the blueprint. The longest declaration has about 87 lines (`ofReal_norm_sum_erase_le`).
- **Q5, names and docstrings.** Every public declaration has a docstring; the module docstrings say what is proved, how, and where it is in the paper.

The vendored folders `MarcoMassanedaOrtega/` and `WeightedFock/` were not revised, except for the linters.
A Tau Ceti module that was not compiled, `Elliptic/Weierstrass/ReducedSigma`, has the transformation law of `σ(z) e^{-…}` that `Classical/Sigma.lean` proves by hand for the square lattice.
