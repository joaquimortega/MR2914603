# Vendored files (portA, second round)

Source: `MR2006561/MarcoMassanedaOrtega/`, commit `9090708` (Lean v4.36, no modules). The new files
are modules with `@[expose] public noncomputable section`. Statements and names are unchanged.
In `Separated.lean` and `Fock.lean` numeric projections `x.2` of subtypes became `x.property`
(linter). Docstrings were rewritten or cleaned of references to the source blueprint.

## `Separated.lean` (from `Integrals.lean`, `Metric.lean`, `Basic.lean`)

The section "Separated sequences" of `Integrals.lean` (all of it, `countRho_le` included, which
`encard_setOf_mem_rhoBall_le` uses) and `isRhoSeparated_iff_rhoDist` of `Metric.lean`.
`rhoClosedBall` and `countRho` of the source `Basic.lean` are defined here (not in `Defs.lean`).

## `Fock.lean` (from `LocalPotential.lean`, `Local.lean`)

The API of `fockNorm` and `seqNorm` of `LocalPotential.lean` (up to the local potential); from
`Local.lean`, the sections on the inclusions `F^p_φ ⊆ F^q_φ` and the Bessel inequality, and
`fockNorm_eq_lintegral`. Not ported: `lemma20_radius`, `lemma20`, `fockNorm_sub_comm`,
`fockNorm_le_liminf`, completeness, normal families.

| source | replacement |
|---|---|
| `inv_neg''` (deprecated) | `inv_neg_iff` |
| `MemLp` from `eLpNorm < ∞` by definition (`MemFock.of_norm_le`) | `memLp_iff_eLpNorm_of_ne_zero`; the case `p = 0` is now treated apart |

## `MultiplierBasic.lean` (from `Multiplier.lean`)

`IsMultiplierWith`, `M09.eq_sub_mul_dslope`, `M09.differentiable_dslope`,
`IsMultiplierWith.isRhoSeparated`, `exists_isMultiplierWith_iff`,
`IsMultiplierWith.norm_deriv_bounds`. Not ported: everything else, including
`M09.le_of_forall_notMem_countable`, `measure_rhoBall_mono_radius` and
`IsMultiplierWith.const_pos` (not used by the declarations above).
