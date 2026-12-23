# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) (`lake comparator`) checks for every theorem of `config.json` that it is stated in `FockTracesSolution`
exactly as in `FockTracesChallenge`, with the same definitions, that it uses no axioms beyond `propext`, `Quot.sound` and `Classical.choice`, and that the Lean kernel accepts it.

| File | Role |
|---|---|
| `../FockTracesChallenge.lean` | **The self-contained file with the main results**: imports only `Mathlib`, contains the definitions and the 45 main statements with `sorry`. Generated. |
| `challenge.json` | The list of theorems. |
| `../FockTracesSolution.lean` | Imports the project. |
| `config.json`, `last_run.log` | Configuration (generated) and log of the last run. |

```sh
python3 scripts/make_challenge.py comparator/challenge.json   # writes the challenge, the solution and config.json
lake build FockTracesChallenge FockTracesSolution
scripts/check_constants.sh                                    # quick comparison of all the constants (optional)
COMPARATOR_BWRAP=$PWD/scripts/bwrap-pkgs lake comparator --config comparator/config.json
```

`lake comparator` needs `bubblewrap`. The wrapper `scripts/bwrap-pkgs` is only needed when `.lake/packages` has links to directories outside the project.
