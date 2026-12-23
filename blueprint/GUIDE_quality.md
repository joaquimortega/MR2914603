# Guide for the quality pass
The quality pass improves the code of finished modules without changing what is proved. Work only in your worktree and only in the files given to you: other modules are being proved or revised by other agents.
The build rules of `GUIDE_impl.md` stay in force: `scripts/lbuild` (one build at a time, memory cap), never `lake update`/`clean`/`cache`, no `leanchecker`, no push, no change in `.lake/packages`.

**Fixed.** `FockTraces/Defs.lean`; the vendored folders; the statements of the scaffold (`python3 scripts/check_statements.py scaffold-reviewed .` must report only the intended change in `exists_weighted_bound`); the names and statements of public
declarations that files outside your list use. If one of them should change, write it in the report. Do not add `set_option`, `nolint`, `maxHeartbeats`, `native_decide`, axioms or `sorry`.

- **Q1, library duplicates.** For each general-purpose lemma (about `ℝ`, `ℝ≥0∞`, measures, integrals over discs, …), private or not: search Mathlib, Tau Ceti and AnalysisToolkit (`grep` in `.lake/packages`, `AnalysisToolkit/INDEX.md`, and `exact?` in a
  scratch file) and use the library lemma if there is one. A timeout of `exact?` is not a proof of absence; say how many. Do not import a Tau Ceti module that is not compiled.
- **Q2, project duplicates.** The same argument twice in your files, or in another file of the project: one public lemma with docstring in the lowest module. If the other copy is in a file that is not yours, only report it.
- **Q3, hypotheses and imports.** Drop hypotheses of helpers that are not needed. Remove imports that are not used. Helpers used in one file only are `private`; public helpers have specific names.
- **Q4, proofs.** Split proofs of more than about 80 lines into named private lemmas that state a mathematical step (use the steps of `BLUEPRINT.md`). Do not split at arbitrary places.
  Replace non-terminal `simp` by `simp only` or a `have`. Remove `classical` and `have`s that are not used.
- **Q5, names and docstrings.** Mathlib naming conventions; every public declaration has a docstring that states the result; the module docstring says what the file proves and how, with the reference to the paper. Lines of at most 100 characters.
  Comments of work in progress go away.

Commit after each file that builds, with the trailer `Co-Authored-By: Claude Sonnet 5.6 <noreply@anthropic.com>`. At the end build every module of your list without warnings, and run `check_statements.py` as above and
`python3 scripts/check_binders.py FockTraces`. Report, for each of Q1–Q5: what changed, what was checked and kept, with file and name; problems in files that are not yours; general lemmas that other papers could reuse.
