/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Separated
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Multipliers: definition and basic properties

Multipliers for a doubling weight (Theorem 17 of Marco, Massaneda and Ortega-Cerdà, and p. 880):
the bundled definition with explicit constants, its unbundled form, and the size of the derivative
at the zeros.  Adapted from MR2006561 (see `VENDORED_C.md`).
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO

/-- `g` is a **multiplier** for the weight `φ` (paper, Theorem 17 and p. 880), with explicit
constants: `g` is entire, its zero set `Z(g)` is `ρ`-separated with constant `δ` and `ρ`-dense
(`d(z, Z(g)) ≤ R ρ(z)`), and `C⁻¹ e^{φ(z)} d(z, Z(g))/ρ(z) ≤ |g(z)| ≤ C e^{φ(z)} d(z, Z(g))/ρ(z)`.
-/
structure IsMultiplierWith (φ : ℂ → ℝ) (μ : Measure ℂ) (C R δ : ℝ) (g : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ g
  separated : IsRhoSeparatedWith μ δ {w | g w = 0}
  dense : ∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z
  le_norm : ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖
  norm_le : ∀ z, ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z))

/-! ## Auxiliary lemmas -/

namespace M09

/-- `g(z) = (z - a) · dslope g a z` at a zero `a` of `g`. -/
theorem eq_sub_mul_dslope {g : ℂ → ℂ} {a : ℂ} (ha : g a = 0) (z : ℂ) :
    g z = (z - a) * dslope g a z := by
  have h := sub_smul_dslope g a z
  rw [ha, sub_zero, smul_eq_mul] at h
  exact h.symm

/-- The divided difference of an entire function is entire. -/
theorem differentiable_dslope {g : ℂ → ℂ} (hg : Differentiable ℂ g) (a : ℂ) :
    Differentiable ℂ (dslope g a) :=
  differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 hg.differentiableOn)

end M09

/-- The zero set of a multiplier with `δ > 0` is `ρ`-separated. -/
theorem IsMultiplierWith.isRhoSeparated {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hδ : 0 < δ) : IsRhoSeparated μ {w | g w = 0} :=
  ⟨δ, hδ, hg.separated⟩

/-- **Bundled and unbundled multipliers**: `IsMultiplierWith` for some constants `C, δ > 0` is
equivalent to the fields of Theorem 17 of the paper without the prescribed zero (entire,
`ρ`-separated and `ρ`-dense zero set, `|g| ≃ e^φ d(·, Z(g))/ρ`), the form in which §4 uses multipliers. -/
theorem exists_isMultiplierWith_iff {φ : ℂ → ℝ} {μ : Measure ℂ} {g : ℂ → ℂ} :
    (∃ C R δ : ℝ, 0 < C ∧ 0 < δ ∧ IsMultiplierWith φ μ C R δ g) ↔
      Differentiable ℂ g ∧ IsRhoSeparated μ {w | g w = 0} ∧
        (∃ R : ℝ, ∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ z,
          C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖ ∧
            ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) := by
  constructor
  · rintro ⟨C, R, δ, hC, hδ, hg⟩
    exact ⟨hg.differentiable, ⟨δ, hδ, hg.separated⟩, ⟨R, hg.dense⟩,
      ⟨C, hC, fun z ↦ ⟨hg.le_norm z, hg.norm_le z⟩⟩⟩
  · rintro ⟨hd, ⟨δ, hδ, hsep⟩, ⟨R, hR⟩, ⟨C, hC, hb⟩⟩
    exact ⟨C, R, δ, hC, hδ, ⟨hd, hsep, hR, fun z ↦ (hb z).1, fun z ↦ (hb z).2⟩⟩

/-- **Derivative of a multiplier at its zeros**: `|g'(a)| ≃ e^{φ(a)}/ρ(a)` (paper, p. 902,
"the growth condition of the multiplier gives `|f'(λ)| ≃ e^{φ(λ)}/ρ(λ)`"). -/
theorem IsMultiplierWith.norm_deriv_bounds {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ}
    {g : ℂ → ℂ} (hg : IsMultiplierWith φ μ C R δ g) (hφ : IsDoublingWeight φ μ) (hδ : 0 < δ)
    {a : ℂ} (ha : g a = 0) :
    C⁻¹ * (Real.exp (φ a) / massRadius μ a) ≤ ‖deriv g a‖ ∧
      ‖deriv g a‖ ≤ C * (Real.exp (φ a) / massRadius μ a) := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hρ := hμ.massRadius_pos
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hq : Continuous fun z ↦ Real.exp (φ z) / massRadius μ z :=
    (Real.continuous_exp.comp hφc).div hμ.continuous_massRadius fun z ↦ (hρ z).ne'
  have hds := M09.differentiable_dslope hg.differentiable a
  set s := massRadius μ a
  have hs := hρ a
  -- near `a`, the distance to the zero set is `|z - a|`
  have hnear : ∀ z, dist z a < δ / 2 * s → infDist z {w | g w = 0} = dist z a := by
    intro z hz
    refine le_antisymm (infDist_le_dist_of_mem ha) ((le_infDist ⟨a, ha⟩).2 fun y hy ↦ ?_)
    by_cases hya : y = a
    · rw [hya]
    · have h1 := hg.separated y hy a ha hya
      have h2 : δ * s ≤ δ * max (massRadius μ y) s :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le
      have h3 := dist_triangle y z a
      rw [dist_comm y z] at h3
      linarith
  have hev : ∀ᶠ z in 𝓝[≠] a, C⁻¹ * (Real.exp (φ z) / massRadius μ z) ≤ ‖dslope g a z‖ ∧
      ‖dslope g a z‖ ≤ C * (Real.exp (φ z) / massRadius μ z) := by
    have hball : ∀ᶠ z in 𝓝[≠] a, dist z a < δ / 2 * s :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds a (by positivity))
    filter_upwards [hball, self_mem_nhdsWithin] with z hz hza
    have hD : 0 < dist z a := dist_pos.2 hza
    have hgz : ‖g z‖ = dist z a * ‖dslope g a z‖ := by
      rw [M09.eq_sub_mul_dslope ha z, norm_mul, dist_eq_norm]
    have h1 := hg.le_norm z
    have h2 := hg.norm_le z
    rw [hnear z hz, hgz] at h1 h2
    constructor
    · refine le_of_mul_le_mul_left ?_ hD
      calc dist z a * (C⁻¹ * (Real.exp (φ z) / massRadius μ z))
          = C⁻¹ * (Real.exp (φ z) * (dist z a / massRadius μ z)) := by ring
        _ ≤ _ := h1
    · refine le_of_mul_le_mul_left ?_ hD
      calc dist z a * ‖dslope g a z‖ ≤ C * (Real.exp (φ z) * (dist z a / massRadius μ z)) := h2
        _ = dist z a * (C * (Real.exp (φ z) / massRadius μ z)) := by ring
  have hlim₁ : Tendsto (fun z ↦ C⁻¹ * (Real.exp (φ z) / massRadius μ z)) (𝓝[≠] a)
      (𝓝 (C⁻¹ * (Real.exp (φ a) / s))) :=
    ((continuous_const.mul hq).tendsto a).mono_left nhdsWithin_le_nhds
  have hlim₂ : Tendsto (fun z ↦ C * (Real.exp (φ z) / massRadius μ z)) (𝓝[≠] a)
      (𝓝 (C * (Real.exp (φ a) / s))) :=
    ((continuous_const.mul hq).tendsto a).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun z ↦ ‖dslope g a z‖) (𝓝[≠] a) (𝓝 ‖deriv g a‖) := by
    rw [← dslope_same g a]
    exact (hds.continuous.norm.tendsto a).mono_left nhdsWithin_le_nhds
  exact ⟨le_of_tendsto_of_tendsto hlim₁ hlim (hev.mono fun _ h ↦ h.1),
    le_of_tendsto_of_tendsto hlim hlim₂ (hev.mono fun _ h ↦ h.2)⟩

end MMO
