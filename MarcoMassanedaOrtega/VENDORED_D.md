# Vendored files (port17: Theorem 17, existence of multipliers)

Source: `MR2006561/MarcoMassanedaOrtega/` and `MR2006561/OrtegaCerdaMultipliers/` (same author,
Apache-2.0), commit `9090708`, Lean v4.36, no modules. All files became modules with
`@[expose] public noncomputable section`. Only the declarations in the dependency closure of
`MMO.theorem17` were ported; module docstrings were rewritten and `open AnalysisToolkit` added.
Mechanical changes throughout: numeric projections `.1`/`.2` of `Fin` → `.val`/`.isLt`, names of
hypotheses used only implicitly removed, long lines wrapped.

## `Partition/Rectangles.lean` (from `OrtegaCerdaMultipliers/Partition/Rectangles.lean`)

Namespace `OC` → `MMO.Rect`. Dropped: `measure_rect_add_y`, `rect_strip_step_right`,
`rect_strip_step_left`, `rect_exists_Ico_of_gap`, `exists_strip_cuts`. The import of
`Doubling.Export` is not needed.

## `Partition/Coarse.lean`, `Partition/Fine.lean` (from the same files)

Nothing dropped. `OC.` → `Rect.`.

## `Partition.lean` (from `Partition.lean`)

Dropped: `Box.width`, `Box.height`, `Box.IsRatioLE.height_div_width_mem`, `Box.toSet_eq_rhoRect`,
`Box.measure_toSet_eq_gaugeBall`, `remark3'`, `massRadius_inv_smul_ge`,
`IsQuasiSquarePartition.diam_le`, `IsQuasiSquarePartition.le_diam`, `corollary10`. `Corona.lean` is not ported (only the dropped
declarations and `corollary10` use it); `Integrals` is imported instead.

## `CellPotentials/{Geometry,Kernel,Tame}.lean`, `Discretization/OneCell.lean`

`Geometry` imports `Separated`. `Tame`: dropped `abs_log_norm_sub_le` and
`integrable_log_norm_sub_of_logEnergy_le`. `OneCell`: `Complex.exp_nat_mul` →
`Complex.exp_natCast_mul`.

## `Discretization.lean` (from `Discretization.lean`)

| source | replacement |
|---|---|
| `OC.exists_multiset_psum` | private adapter of `exists_multiset_sum_pow_eq` |
| `OC.msPsum` | `(Z.map (· ^ j)).sum` |
| `OC.integrable_pow_sub`, `OC.integral_eval_eq_of_moments`, `OC.norm_integral_pow_sub_le`, `OC.sum_shift_rootsOfUnity_pow` | private copies from `OrtegaCerdaMultipliers/Quadrature.lean` (the toolkit does not export them) |

## `CellPotentials.lean` (from `CellPotentials.lean`)

| source | replacement |
|---|---|
| `OC.IsWeakLogModulus Ω n v` (`finite_support`, `laplacian_eq`) | `IsWeakLogModulus Ω v n` (`finite_inter_support`, `integral_mul_laplacian`) |
| `OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus` | `IsWeakLogModulus.exists_analyticOnNhd_norm_eq_exp_univ` |
| `OC.integral_logPotential_mul_laplacian` | `integral_integral_log_norm_sub_mul_laplacian` |
| `OC.integral_log_norm_sub_mul_laplacian` | `integral_log_norm_sub_mul_laplacian` |
| `OC.continuous_laplacian`, `OC.hasCompactSupport_laplacian` | `ContDiff.continuous_laplacian`, `HasCompactSupport.laplacian` |
| `OC.laplacian_eq_zero_of_notMem_tsupport` | private lemma via `ddbar` |
| `OC.locallyIntegrable_log_norm_sub` | private lemma from `TauCeti.locallyIntegrable_log_norm_sub` |
| `IsSubharmonicWeight.laplacian_eq` | `integral_mul_laplacian` |

## `MultiplierExistence.lean` (from `Multiplier.lean`)

The part of `Multiplier.lean` not in `MultiplierBasic.lean`. **Changed statement**:
`theorem17_strong` has no counting bound (the constants `C₁`, `κ` are gone). Not ported:
`theorem17_strong_count`, `theorem17_strong_hkey`, `theorem17_strong_count_eq`,
`theorem17_counting`, `exists_countRho_ge`, `measure_rhoBall_mono_radius`.
Nothing new was needed from `Basic.lean` (the definitions used are already in `Defs.lean` and
`Separated.lean`) or from `Foundations/NormalFamily.lean`.
