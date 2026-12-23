/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.MultiplierBasic
public import MarcoMassanedaOrtega.Local
public import MarcoMassanedaOrtega.Discretization
public import MarcoMassanedaOrtega.CellPotentials

/-!
# Existence of multipliers (paper, Theorem 17)

Theorem 17 of N. Marco, X. Massaneda and J. Ortega-Cerdà (pp. 880–881): every doubling weight has
a multiplier, one zero of which can be prescribed.  The construction uses the partitions of
`Partition.lean` and the cell potentials of `CellPotentials.lean`, `Discretization.lean`.

## Main declarations

* `theorem17_strong`: the uniform construction, with zeros avoiding a given separated set;
* `IsMultiplierWith.replace_zero`: moving one zero;
* `theorem17_uniform`, `theorem17`: a multiplier with a prescribed zero.

## Implementation notes

The counting bound of `theorem17_strong` in the source, and `theorem17_counting` and
`exists_countRho_ge`, are not ported: the existence theorem does not use them.

Adapted from MR2006561 (`MarcoMassanedaOrtega/Multiplier.lean`), see `VENDORED_D.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO

/-! ## Auxiliary lemmas -/

/-! Helpers (namespace `MMO.M09`). -/

namespace M09

/-- A continuous inequality that holds off a countable set holds everywhere. -/
theorem le_of_forall_notMem_countable {f₁ f₂ : ℂ → ℝ} (h₁ : Continuous f₁)
    (h₂ : Continuous f₂) {S : Set ℂ} (hS : S.Countable) (h : ∀ z ∉ S, f₁ z ≤ f₂ z) (z : ℂ) :
    f₁ z ≤ f₂ z := by
  have hsub : closure Sᶜ ⊆ {z | f₁ z ≤ f₂ z} :=
    closure_minimal (fun z hz ↦ h z hz) (isClosed_le h₁ h₂)
  rw [(hS.dense_compl ℝ).closure_eq] at hsub
  exact hsub (mem_univ z)

end M09

/-- The constant of a multiplier (with `δ > 0`) is positive. -/
private theorem IsMultiplierWith.const_pos {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) (hδ : 0 < δ) :
    0 < C := by
  by_contra hC'
  have hC := not_lt.1 hC'
  have hz : ∀ z, g z = 0 := fun z ↦ by
    have hX : 0 ≤ Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z) :=
      mul_nonneg (Real.exp_pos _).le (div_nonneg infDist_nonneg (massRadius_nonneg μ z))
    exact norm_le_zero_iff.1 ((hg.norm_le z).trans (mul_nonpos_of_nonpos_of_nonneg hC hX))
  set s := massRadius μ 0
  have hs := hμ.massRadius_pos 0
  have hd : dist (0 : ℂ) ((δ / 2 * s : ℝ) : ℂ) = δ / 2 * s := by
    rw [dist_eq_norm, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hne : (0 : ℂ) ≠ ((δ / 2 * s : ℝ) : ℂ) := by
    intro h
    rw [← h, dist_self] at hd
    have : 0 < δ / 2 * s := by positivity
    linarith
  have h1 := hg.separated 0 (hz 0) _ (hz _) hne
  rw [hd] at h1
  have h2 : δ * s ≤ δ * max s (massRadius μ ((δ / 2 * s : ℝ) : ℂ)) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hδ.le
  have : 0 < δ * s := by positivity
  linarith

/-- Separation transfers between measures with comparable mass radii. -/
private theorem IsRhoSeparatedWith.of_massRadius_le {μ ν : Measure ℂ} {δ K : ℝ} {S : Set ℂ}
    (h : IsRhoSeparatedWith ν δ S) (hδ : 0 ≤ δ) (hK : 0 < K)
    (hρ : ∀ z, massRadius μ z ≤ K * massRadius ν z) : IsRhoSeparatedWith μ (δ / K) S := by
  intro x hx y hy hxy
  refine le_trans ?_ (h x hx y hy hxy)
  have hmax : max (massRadius μ x) (massRadius μ y) ≤
      K * max (massRadius ν x) (massRadius ν y) := by
    rw [mul_max_of_nonneg _ _ hK.le]
    exact max_le_max (hρ x) (hρ y)
  calc δ / K * max (massRadius μ x) (massRadius μ y)
      ≤ δ / K * (K * max (massRadius ν x) (massRadius ν y)) :=
        mul_le_mul_of_nonneg_left hmax (div_nonneg hδ hK.le)
    _ = δ * max (massRadius ν x) (massRadius ν y) := by field_simp

/-- Theorem 17 (strong form): the multiplier bounds for `μ` from those for the rescaled
measure `ν` (comparable radii). -/
private theorem theorem17_strong_fields {φ : ℂ → ℝ} {μ ν : Measure ℂ} {g : ℂ → ℂ} {S : Set ℂ}
    {Cg Rg A₀ : ℝ} (hρ : ∀ z, 0 < massRadius μ z) (hCg : 0 < Cg) (hA₀0 : 0 < A₀)
    (hρν : ∀ z, A₀⁻¹ * massRadius μ z ≤ massRadius ν z ∧
      massRadius ν z ≤ A₀ * massRadius μ z) (hν : ∀ z, 0 < massRadius ν z)
    (hgdense : ∀ z, ∃ w ∈ S, dist z w ≤ Rg * massRadius ν z)
    (hgb : ∀ z, Cg⁻¹ * (Real.exp (φ z) * (infDist z S / massRadius ν z)) ≤ ‖g z‖ ∧
      ‖g z‖ ≤ Cg * (Real.exp (φ z) * (infDist z S / massRadius ν z))) :
    (∀ z, ∃ w ∈ S, dist z w ≤ (max Rg 0 * A₀ + 1) * massRadius μ z) ∧
      (∀ z, (Cg * A₀)⁻¹ * (Real.exp (φ z) * (infDist z S / massRadius μ z)) ≤ ‖g z‖) ∧
      ∀ z, ‖g z‖ ≤ Cg * A₀ * (Real.exp (φ z) * (infDist z S / massRadius μ z)) := by
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨w, hw, hwz⟩ := hgdense z
    refine ⟨w, hw, hwz.trans ?_⟩
    calc Rg * massRadius ν z ≤ max Rg 0 * massRadius ν z :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (massRadius_nonneg ν z)
      _ ≤ max Rg 0 * (A₀ * massRadius μ z) :=
          mul_le_mul_of_nonneg_left (hρν z).2 (le_max_right _ _)
      _ ≤ (max Rg 0 * A₀ + 1) * massRadius μ z := by nlinarith [hρ z]
  · have h1 := (hgb z).1
    have hν0 := hν z
    calc (Cg * A₀)⁻¹ * (Real.exp (φ z) * (infDist z S / massRadius μ z))
        = Cg⁻¹ * (Real.exp (φ z) * (infDist z S / (A₀ * massRadius μ z))) := by
          rw [mul_inv]
          field_simp
      _ ≤ Cg⁻¹ * (Real.exp (φ z) * (infDist z S / massRadius ν z)) := by
          gcongr
          · exact infDist_nonneg
          · exact (hρν z).2
      _ ≤ ‖g z‖ := h1
  · have h2 := (hgb z).2
    calc ‖g z‖ ≤ Cg * (Real.exp (φ z) * (infDist z S / massRadius ν z)) := h2
      _ ≤ Cg * (Real.exp (φ z) * (infDist z S / (A₀⁻¹ * massRadius μ z))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
            hCg.le
          exact div_le_div_of_nonneg_left infDist_nonneg (mul_pos (inv_pos.2 hA₀0) (hρ z))
            (hρν z).1
      _ = Cg * A₀ * (Real.exp (φ z) * (infDist z S / massRadius μ z)) := by
          field_simp

/-- Theorem 17 (strong form): the distributional identity `∫ χ dμ = 2π ∑_k ∫ χ d(μ'|R_k)` for the
rescaled measure `μ' = (2π)⁻¹ μ` and a partition `(R_k)`. -/
private theorem theorem17_strong_hlap {μ μ' : Measure ℂ} {Rb : ℕ → Set ℂ}
    [IsLocallyFiniteMeasure μ'] (h2π : 0 < 1 / (2 * Real.pi))
    (hμ'_def : μ' = ENNReal.ofReal (1 / (2 * Real.pi)) • μ)
    (hsum : Measure.sum (fun k ↦ μ'.restrict (Rb k)) = μ') :
    ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      ∫ ζ, χ ζ ∂μ = 2 * Real.pi * ∑' k, (∫ ζ, χ ζ ∂((fun k ↦ μ'.restrict (Rb k)) k) -
        ∫ ζ, χ ζ ∂((0 : ℕ → Measure ℂ) k)) := by
  intro χ hχ hχc
  have hint : Integrable χ (Measure.sum fun k ↦ μ'.restrict (Rb k)) := by
    rw [hsum]
    exact hχ.continuous.integrable_of_hasCompactSupport hχc
  simp only [Pi.zero_apply, integral_zero_measure, sub_zero]
  rw [← integral_sum_measure hint, hsum, hμ'_def, integral_smul_measure,
    ENNReal.toReal_ofReal h2π.le, smul_eq_mul]
  field_simp

/-- Theorem 17 (strong form): comparison of the radii of `μ` and of `ν = c₂ μ`. -/
private theorem theorem17_strong_rescale {μ ν : Measure ℂ} {A₀ : ℝ} (hA₀0 : 0 < A₀)
    (hρν : ∀ z, A₀⁻¹ * massRadius μ z ≤ massRadius ν z ∧
      massRadius ν z ≤ A₀ * massRadius μ z) :
    ∀ z, massRadius μ z ≤ A₀ * massRadius ν z := fun z ↦ by
  have h := (hρν z).1
  rw [inv_mul_le_iff₀ hA₀0] at h
  exact h

/-- Theorem 17 (strong form), conclusion: the multiplier `g` with zero set `atomSet Z` is a
multiplier for `μ`, its zeros avoid `Λ₀`, and `Z(g) ∪ Λ₀` is separated. -/
private theorem theorem17_strong_finish {φ : ℂ → ℝ} {μ ν : Measure ℂ} {g : ℂ → ℂ} {Λ₀ : Set ℂ}
    {Z : ℕ → Finset ℂ} {Cg Rg A₀ c₀ : ℝ} (hρ : ∀ z, 0 < massRadius μ z) (hCg : 0 < Cg)
    (hA₀0 : 0 < A₀) (hc₀ : 0 < c₀)
    (hρν : ∀ z, A₀⁻¹ * massRadius μ z ≤ massRadius ν z ∧ massRadius ν z ≤ A₀ * massRadius μ z)
    (hν : ∀ z, 0 < massRadius ν z) (hgd : Differentiable ℂ g)
    (hZset : {w | g w = 0} = atomSet Z)
    (hgdense : ∀ z, ∃ w ∈ atomSet Z, dist z w ≤ Rg * massRadius ν z)
    (hgb : ∀ z, Cg⁻¹ * (Real.exp (φ z) * (infDist z (atomSet Z) / massRadius ν z)) ≤ ‖g z‖ ∧
      ‖g z‖ ≤ Cg * (Real.exp (φ z) * (infDist z (atomSet Z) / massRadius ν z)))
    (hZΛ₀ : ∀ k, Disjoint (Z k : Set ℂ) Λ₀)
    (hZsep : IsRhoSeparatedWith ν c₀ (Λ₀ ∪ ⋃ k, (Z k : Set ℂ))) :
    IsMultiplierWith φ μ (Cg * A₀) (max Rg 0 * A₀ + 1) (c₀ / A₀) g ∧
      Disjoint {w | g w = 0} Λ₀ ∧ IsRhoSeparatedWith μ (c₀ / A₀) ({w | g w = 0} ∪ Λ₀) := by
  have hatom : atomSet Z ⊆ Λ₀ ∪ ⋃ k, (Z k : Set ℂ) := subset_union_right
  have hsepμ : IsRhoSeparatedWith μ (c₀ / A₀) (Λ₀ ∪ ⋃ k, (Z k : Set ℂ)) :=
    IsRhoSeparatedWith.of_massRadius_le hZsep hc₀.le hA₀0
      (theorem17_strong_rescale hA₀0 hρν)
  have hfields := theorem17_strong_fields (φ := φ) (S := atomSet Z) hρ hCg hA₀0 hρν hν
    hgdense hgb
  refine ⟨⟨hgd, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hZset]
    exact hsepμ.mono le_rfl hatom
  · intro z
    obtain ⟨w, hw, hwz⟩ := hfields.1 z
    exact ⟨w, show w ∈ {w | g w = 0} by rw [hZset]; exact hw, hwz⟩
  · intro z
    rw [hZset]
    exact hfields.2.1 z
  · intro z
    rw [hZset]
    exact hfields.2.2 z
  · rw [hZset]
    exact disjoint_iUnion_left.2 hZΛ₀
  · rw [hZset]
    exact hsepμ.mono le_rfl (union_subset hatom subset_union_left)

/-- **Theorem 17, uniform strong form.**  Given `δ₀ > 0`, with constants depending only on
`(Cd, δ₀)`: for every set `Λ₀` that is `ρ`-separated with constant `δ₀` there is a multiplier `g`
for `φ` whose zeros avoid `Λ₀`, such that `Z(g) ∪ Λ₀` is `ρ`-separated with constant `δ`
(depending only on `Cd, δ₀`). -/
theorem theorem17_strong (Cd : ℝ≥0) (δ₀ : ℝ) (hδ₀ : 0 < δ₀) :
    ∃ (C R δ : ℝ), 0 < C ∧ 0 < R ∧ 0 < δ ∧
      ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ Λ₀ : Set ℂ, IsRhoSeparatedWith μ δ₀ Λ₀ →
      ∃ g : ℂ → ℂ, IsMultiplierWith φ μ C R δ g ∧ Disjoint {w | g w = 0} Λ₀ ∧
        IsRhoSeparatedWith μ δ ({w | g w = 0} ∪ Λ₀) := by
  /- Constants, in the order of their dependencies. -/
  obtain ⟨L, a, A, -, ha, -, hpart⟩ := remark3 Cd
  obtain ⟨m₀, hm₀⟩ := multiplier_of_balancedCells Cd a ha
  set m := max m₀ 1
  obtain ⟨N, hN1, hl15⟩ := lemma15 Cd m
  obtain ⟨B, -, hl15B⟩ := hl15 A 1
  set B' := max A B
  have hN : (0 : ℝ) < N := by exact_mod_cast hN1
  set c₂ : ℝ := (N : ℝ)⁻¹ * (1 / (2 * Real.pi))
  have hc₂ : 0 < c₂ := by positivity
  obtain ⟨A₀, hA₀, hcmp⟩ := massRadius_smul_comparison Cd c₂ hc₂
  have hA₀0 : 0 < A₀ := by linarith
  set δ := min a (δ₀ / A₀)
  have hδ : 0 < δ := lt_min ha (div_pos hδ₀ hA₀0)
  obtain ⟨c₀, hc₀, hl15c⟩ := hl15B δ N hδ
  obtain ⟨E, hE⟩ := isBalancedCells_of_partition Cd N
  obtain ⟨Cg, Rg, hCg, hmult⟩ := hm₀ m (le_max_left _ _) B' (max (N : ℝ) 0) E c₀ A hc₀
  refine ⟨Cg * A₀, max Rg 0 * A₀ + 1, c₀ / A₀, by positivity, by positivity,
    by positivity, ?_⟩
  /- The construction for a given weight. -/
  intro φ μ hφ hd Λ₀ hΛ₀
  have hμ := hφ.isDoublingMeasure hd
  have hρ := hμ.massRadius_pos
  have h2π : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  set μ' := ENNReal.ofReal (1 / (2 * Real.pi)) • μ with hμ'_def
  have hμ' : IsDoublingMeasure μ' Cd :=
    hμ.smul (ENNReal.ofReal_pos.2 h2π).ne' ENNReal.ofReal_ne_top
  obtain ⟨R, hR⟩ := hpart μ' hμ' N hN
  set ν := ENNReal.ofReal (N : ℝ)⁻¹ • μ' with hν_def
  have hν : IsDoublingMeasure ν Cd :=
    hμ'.smul (ENNReal.ofReal_pos.2 (inv_pos.2 hN)).ne' ENNReal.ofReal_ne_top
  have hν_eq : ν = ENNReal.ofReal c₂ • μ := by
    rw [hν_def, hμ'_def, smul_smul, ← ENNReal.ofReal_mul (inv_pos.2 hN).le]
  have hρν : ∀ z, A₀⁻¹ * massRadius μ z ≤ massRadius ν z ∧
      massRadius ν z ≤ A₀ * massRadius μ z := fun z ↦ by
    rw [hν_eq]
    exact hcmp μ hμ z
  set c : ℕ → ℂ := fun k ↦ (R k).centre
  have hΛ₀ν : IsRhoSeparatedWith ν δ Λ₀ :=
    (IsRhoSeparatedWith.of_massRadius_le hΛ₀ hδ₀.le hA₀0 fun z ↦ (hρν z).2).mono
      (min_le_right _ _) subset_rfl
  obtain ⟨Z, hZcard, hZdist, hZmom, hZdisj, hZΛ₀, hZsep⟩ :=
    hl15c ν hν c (fun k ↦ μ'.restrict (R k).toSet) (fun _ ↦ ∅) (fun _ ↦ N) Λ₀
      (fun k l hkl ↦ (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (le_max_of_le_left (massRadius_nonneg ν _))).trans (hR.separated k l hkl))
      (fun k ↦ by
        rw [Measure.restrict_apply' (Box.measurableSet_toSet _)]
        exact measure_mono_null (fun x hx ↦ hx.1 (hR.subset_closedBall k hx.2)) measure_empty)
      (fun k ↦ by
        rw [Measure.restrict_apply_univ, hR.measure_eq k, Finset.card_empty, add_zero,
          ENNReal.ofReal_natCast])
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ by simp [hN.le])
      (fun _ w hw ↦ absurd hw (Finset.notMem_empty w)) hΛ₀ν
  have hμ'ν : μ' ≤ ENNReal.ofReal N • ν := le_of_eq (by
    rw [hν_def, smul_smul, ← ENNReal.ofReal_mul hN.le, mul_inv_cancel₀ hN.ne',
      ENNReal.ofReal_one, one_smul])
  have hZB' : ∀ k, ∀ w ∈ Z k, dist w (c k) ≤ B' * massRadius ν (c k) := fun k w hw ↦
    (hZdist k w hw).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (massRadius_nonneg ν _))
  have hcells := hE μ' ν hν hμ'ν N L a A B' R hR (le_max_left _ _) m Z (le_max_right _ _) hZB'
    hZdisj (fun k j hj ↦ by
      rw [hZmom k j hj]
      simp)
  have := hμ'.isLocallyFiniteMeasure
  have hlap := theorem17_strong_hlap (Rb := fun k ↦ (R k).toSet) h2π hμ'_def hR.sum_restrict
  obtain ⟨g, hgd, hgZ, hgdense, hgb⟩ := hmult ν hν φ μ hφ.weight c _ 0 Z hcells
    (fun z ↦ by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hR.iUnion_eq.symm ▸ mem_univ z :
        z ∈ ⋃ k, (R k).toSet)
      exact ⟨k, hR.subset_closedBall k hk⟩)
    (fun k ↦ Finset.card_pos.1 (by rw [hZcard k]; exact hN1))
    (hZsep.mono le_rfl subset_union_right) hlap
  have hZset : {w | g w = 0} = atomSet Z := hgZ
  obtain ⟨hmul, hdisj, hsep⟩ := theorem17_strong_finish hρ hCg hA₀0 hc₀ hρν hν.massRadius_pos hgd
    hZset hgdense hgb hZΛ₀ hZsep
  exact ⟨g, hmul, hdisj, hsep⟩

/-- Geometry of moving one zero, first inequality: `|z - w| d(z, Z) ≤ G₀ |z - a| d(z, Z̃)`. -/
private theorem infDist_replace_left {μ : Measure ℂ} {Z : Set ℂ} {a w : ℂ} {δ K G₀ : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hG2 : 2 ≤ G₀) (hGδ : 6 * K ≤ G₀ * δ) (ha : a ∈ Z)
    (hsep : IsRhoSeparatedWith μ δ Z) (hwa : dist w a ≤ K * massRadius μ a) (z : ℂ) :
    dist z w * infDist z Z ≤ G₀ * dist z a * infDist z (insert w (Z \ {a})) := by
  set s := massRadius μ a
  set D := dist z a
  set Dw := dist z w with hDw_def
  set Z' := insert w (Z \ {a}) with hZ'_def
  have hD0 : 0 ≤ D := dist_nonneg
  have hDw0 : 0 ≤ Dw := dist_nonneg
  have hs0 : 0 ≤ s := massRadius_nonneg μ a
  have hd_le : infDist z Z ≤ D := infDist_le_dist_of_mem ha
  have hd0 : 0 ≤ infDist z Z := infDist_nonneg
  have hd'_le : infDist z Z' ≤ Dw := infDist_le_dist_of_mem (mem_insert w _)
  have hd'0 : 0 ≤ infDist z Z' := infDist_nonneg
  have htri1 : Dw ≤ D + K * s := by
    have := dist_triangle z a w
    rw [dist_comm a w] at this
    linarith
  have hconvU : ∀ x, δ * s ≤ 2 * x → 3 * K * s ≤ G₀ * x := by
    intro x hx
    refine le_of_mul_le_mul_left ?_ hδ
    calc δ * (3 * K * s) = 3 * K * (δ * s) := by ring
      _ ≤ 3 * K * (2 * x) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = (6 * K) * x := by ring
      _ ≤ (G₀ * δ) * x := by
          refine mul_le_mul_of_nonneg_right hGδ ?_
          nlinarith
      _ = δ * (G₀ * x) := by ring
  rcases hD0.eq_or_lt with hD | hD
  · have h0 : infDist z Z = 0 := le_antisymm (by rw [hD]; exact hd_le) hd0
    rw [h0, ← hD]
    simp
  have key : ∀ y ∈ Z', Dw * infDist z Z ≤ G₀ * D * dist z y := by
    intro y hy
    rcases hy with rfl | ⟨hyZ, hya⟩
    · calc Dw * infDist z Z ≤ Dw * D := mul_le_mul_of_nonneg_left hd_le hDw0
        _ ≤ G₀ * D * Dw := by nlinarith [mul_nonneg hD0 hDw0]
    · have hya' : y ≠ a := hya
      have hdy : infDist z Z ≤ dist z y := infDist_le_dist_of_mem hyZ
      have hsepy : δ * s ≤ dist y a :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le).trans (hsep y hyZ a ha hya')
      have htri3 : dist y a ≤ dist z y + D := by
        have := dist_triangle y z a
        rw [dist_comm y z] at this
        linarith
      have hzy0 : 0 ≤ dist z y := dist_nonneg
      by_cases hfar : 2 * K * s ≤ D
      · have hDw2 : Dw ≤ 2 * D := by linarith
        calc Dw * infDist z Z ≤ (2 * D) * dist z y := mul_le_mul hDw2 hdy hd0 (by linarith)
          _ ≤ G₀ * D * dist z y := by
              refine mul_le_mul_of_nonneg_right ?_ hzy0
              nlinarith
      · have hDw : Dw ≤ 3 * K * s := by linarith
        by_cases hy2 : δ * s ≤ 2 * dist z y
        · calc Dw * infDist z Z ≤ (3 * K * s) * D := mul_le_mul hDw hd_le hd0 (by positivity)
            _ ≤ (G₀ * dist z y) * D := mul_le_mul_of_nonneg_right (hconvU _ hy2) hD0
            _ = G₀ * D * dist z y := by ring
        · have hDbig : δ * s ≤ 2 * D := by linarith
          calc Dw * infDist z Z ≤ (3 * K * s) * dist z y :=
                mul_le_mul hDw hdy hd0 (by positivity)
            _ ≤ (G₀ * D) * dist z y := mul_le_mul_of_nonneg_right (hconvU _ hDbig) hzy0
  have hne : Z'.Nonempty := ⟨w, mem_insert w _⟩
  have h1 : Dw * infDist z Z / (G₀ * D) ≤ infDist z Z' := by
    rw [le_infDist hne]
    intro y hy
    rw [div_le_iff₀ (by positivity)]
    linarith [key y hy]
  rw [div_le_iff₀ (by positivity)] at h1
  linarith

/-- Geometry of moving one zero, second inequality: `|z - a| d(z, Z̃) ≤ G₀ |z - w| d(z, Z)`. -/
private theorem infDist_replace_right {μ : Measure ℂ} {Z : Set ℂ} {a w : ℂ} {δ' K Λ G₀ : ℝ}
    (hδ' : 0 < δ') (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) (hG2 : 2 ≤ G₀) (hGδ' : 4 * K * Λ ≤ G₀ * δ')
    (ha : a ∈ Z) (hsep' : IsRhoSeparatedWith μ δ' (insert w (Z \ {a})))
    (hwZ : w ∈ Z → w = a) (hwa : dist w a ≤ K * massRadius μ a)
    (hρw : massRadius μ a ≤ Λ * massRadius μ w) (z : ℂ) :
    dist z a * infDist z (insert w (Z \ {a})) ≤ G₀ * dist z w * infDist z Z := by
  set s := massRadius μ a
  set D := dist z a
  set Dw := dist z w
  set Z' := insert w (Z \ {a})
  have hD0 : 0 ≤ D := dist_nonneg
  have hDw0 : 0 ≤ Dw := dist_nonneg
  have hs0 : 0 ≤ s := massRadius_nonneg μ a
  have hd'_le : infDist z Z' ≤ Dw := infDist_le_dist_of_mem (mem_insert w _)
  have hd'0 : 0 ≤ infDist z Z' := infDist_nonneg
  have htri2 : D ≤ Dw + K * s := by
    have := dist_triangle z w a
    linarith
  have hconvL : ∀ x, 0 ≤ x → δ' * s ≤ 2 * Λ * x → 2 * K * s ≤ G₀ * x := by
    intro x hx0 hx
    refine le_of_mul_le_mul_left ?_ hδ'
    calc δ' * (2 * K * s) = 2 * K * (δ' * s) := by ring
      _ ≤ 2 * K * (2 * Λ * x) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = (4 * K * Λ) * x := by ring
      _ ≤ (G₀ * δ') * x := mul_le_mul_of_nonneg_right hGδ' hx0
      _ = δ' * (G₀ * x) := by ring
  rcases hDw0.eq_or_lt with hDw | hDw
  · have h0 : infDist z Z' = 0 := le_antisymm (by rw [hDw]; exact hd'_le) hd'0
    rw [h0, ← hDw]
    simp
  have key : ∀ y ∈ Z, D * infDist z Z' ≤ G₀ * Dw * dist z y := by
    intro y hy
    by_cases hya : y = a
    · rw [hya]
      calc D * infDist z Z' ≤ D * Dw := mul_le_mul_of_nonneg_left hd'_le hD0
        _ ≤ G₀ * Dw * D := by nlinarith [mul_nonneg hD0 hDw0]
    · have hyZ' : y ∈ Z' := mem_insert_of_mem _ ⟨hy, hya⟩
      have hdy : infDist z Z' ≤ dist z y := infDist_le_dist_of_mem hyZ'
      have hyw : y ≠ w := fun h ↦ hya (h ▸ hwZ (h ▸ hy))
      have hsepy : δ' * s ≤ Λ * dist y w := by
        have h1 : δ' * massRadius μ w ≤ dist y w :=
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hδ'.le).trans
            (hsep' y hyZ' w (mem_insert w _) hyw)
        calc δ' * s ≤ δ' * (Λ * massRadius μ w) := mul_le_mul_of_nonneg_left hρw hδ'.le
          _ = Λ * (δ' * massRadius μ w) := by ring
          _ ≤ Λ * dist y w := mul_le_mul_of_nonneg_left h1 hΛ
      have htri3 : dist y w ≤ dist z y + Dw := by
        have := dist_triangle y z w
        rw [dist_comm y z] at this
        linarith
      have hzy0 : 0 ≤ dist z y := dist_nonneg
      by_cases hfar : 2 * K * s ≤ D
      · have hD2 : D ≤ 2 * Dw := by linarith
        calc D * infDist z Z' ≤ (2 * Dw) * dist z y := mul_le_mul hD2 hdy hd'0 (by linarith)
          _ ≤ G₀ * Dw * dist z y := by
              refine mul_le_mul_of_nonneg_right ?_ hzy0
              nlinarith
      · by_cases hy2 : δ' * s ≤ 2 * Λ * dist z y
        · calc D * infDist z Z' ≤ (2 * K * s) * Dw :=
                mul_le_mul (by linarith) hd'_le hd'0 (by positivity)
            _ ≤ (G₀ * dist z y) * Dw := mul_le_mul_of_nonneg_right (hconvL _ hzy0 hy2) hDw0
            _ = G₀ * Dw * dist z y := by ring
        · have hDwbig : δ' * s ≤ 2 * Λ * Dw := by nlinarith
          calc D * infDist z Z' ≤ (2 * K * s) * dist z y :=
                mul_le_mul (by linarith) hdy hd'0 (by positivity)
            _ ≤ (G₀ * Dw) * dist z y := mul_le_mul_of_nonneg_right (hconvL _ hDw0 hDwbig) hzy0
  have hne : Z.Nonempty := ⟨a, ha⟩
  have h1 : D * infDist z Z' / (G₀ * Dw) ≤ infDist z Z := by
    rw [le_infDist hne]
    intro y hy
    rw [div_le_iff₀ (by positivity)]
    linarith [key y hy]
  rw [div_le_iff₀ (by positivity)] at h1
  linarith

/-- **Geometry of moving one zero**: if `a ∈ Z` is moved to `w` with `|w - a| ≤ K ρ(a)`, then
`|z - w| d(z, Z) ≤ G₀ |z - a| d(z, Z̃)` and `|z - a| d(z, Z̃) ≤ G₀ |z - w| d(z, Z)`, with
`Z̃ = (Z \ {a}) ∪ {w}`. -/
private theorem infDist_replace_point_bounds {μ : Measure ℂ} {Z : Set ℂ} {a w : ℂ}
    {δ δ' K Λ G₀ : ℝ}
    (hδ : 0 < δ) (hδ' : 0 < δ') (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) (hG2 : 2 ≤ G₀)
    (hGδ : 6 * K ≤ G₀ * δ) (hGδ' : 4 * K * Λ ≤ G₀ * δ') (ha : a ∈ Z)
    (hsep : IsRhoSeparatedWith μ δ Z) (hsep' : IsRhoSeparatedWith μ δ' (insert w (Z \ {a})))
    (hwZ : w ∈ Z → w = a) (hwa : dist w a ≤ K * massRadius μ a)
    (hρw : massRadius μ a ≤ Λ * massRadius μ w) (z : ℂ) :
    dist z w * infDist z Z ≤ G₀ * dist z a * infDist z (insert w (Z \ {a})) ∧
      dist z a * infDist z (insert w (Z \ {a})) ≤ G₀ * dist z w * infDist z Z :=
  ⟨infDist_replace_left hδ hK hG2 hGδ ha hsep hwa z,
    infDist_replace_right hδ' hK hΛ hG2 hGδ' ha hsep' hwZ hwa hρw z⟩

/-- Moving one zero: `g̃(z) |z - a| = |z - w| |g(z)|` with `g̃ = (z - w) · dslope g a`. -/
private theorem replace_zero_hoff {g : ℂ → ℂ} {a w : ℂ} (ha : g a = 0) (z : ℂ) :
    ‖(z - w) * dslope g a z‖ * dist z a = dist z w * ‖g z‖ := by
  rw [M09.eq_sub_mul_dslope ha z, norm_mul, norm_mul, dist_eq_norm, dist_eq_norm]
  ring

/-- Moving one zero: the lower bound for `g̃` off `a`. -/
private theorem replace_zero_hlow {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ G₀ : ℝ} {g : ℂ → ℂ}
    {a w : ℂ} {Z' : Set ℂ} (hg : IsMultiplierWith φ μ C R δ g) (hρ : ∀ z, 0 < massRadius μ z)
    (hC : 0 < C) (hG0 : 0 < G₀) (ha : g a = 0)
    (hgeom : ∀ z, dist z a * infDist z Z' ≤ G₀ * dist z w * infDist z {z | g z = 0}) (z : ℂ)
    (hza : z ≠ a) :
    (max C 1 * G₀)⁻¹ * (Real.exp (φ z) * (infDist z Z' / massRadius μ z)) ≤
      ‖(z - w) * dslope g a z‖ := by
  have hCinv : (max C 1 * G₀)⁻¹ * G₀ ≤ C⁻¹ := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hG0.ne', mul_one]
    exact inv_anti₀ hC (le_max_left _ _)
  have hC'' : 0 < max C 1 * G₀ := mul_pos (lt_max_of_lt_right one_pos) hG0
  have hD : 0 < dist z a := dist_pos.2 hza
  have hE : 0 ≤ Real.exp (φ z) / massRadius μ z := (div_pos (Real.exp_pos _) (hρ z)).le
  have h1 := hg.le_norm z
  have hL := hgeom z
  refine le_of_mul_le_mul_right ?_ hD
  rw [replace_zero_hoff ha z]
  calc (max C 1 * G₀)⁻¹ * (Real.exp (φ z) * (infDist z Z' / massRadius μ z)) * dist z a
      = (max C 1 * G₀)⁻¹ * (Real.exp (φ z) / massRadius μ z) * (dist z a * infDist z Z') := by
        ring
    _ ≤ (max C 1 * G₀)⁻¹ * (Real.exp (φ z) / massRadius μ z) * (G₀ * dist z w *
          infDist z {z | g z = 0}) :=
        mul_le_mul_of_nonneg_left hL (mul_nonneg (inv_nonneg.2 hC''.le) hE)
    _ = ((max C 1 * G₀)⁻¹ * G₀) * (dist z w * (Real.exp (φ z) / massRadius μ z) *
          infDist z {z | g z = 0}) := by ring
    _ ≤ C⁻¹ * (dist z w * (Real.exp (φ z) / massRadius μ z) * infDist z {z | g z = 0}) :=
        mul_le_mul_of_nonneg_right hCinv (mul_nonneg (mul_nonneg dist_nonneg hE) infDist_nonneg)
    _ = dist z w * (C⁻¹ * (Real.exp (φ z) * (infDist z {z | g z = 0} / massRadius μ z))) := by
        ring
    _ ≤ dist z w * ‖g z‖ := mul_le_mul_of_nonneg_left h1 dist_nonneg

/-- Moving one zero: the upper bound for `g̃` off `a`. -/
private theorem replace_zero_hup {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ G₀ : ℝ} {g : ℂ → ℂ}
    {a w : ℂ} {Z' : Set ℂ} (hg : IsMultiplierWith φ μ C R δ g) (hρ : ∀ z, 0 < massRadius μ z)
    (hC : 0 < C) (hG0 : 0 < G₀) (ha : g a = 0)
    (hgeom : ∀ z, dist z w * infDist z {z | g z = 0} ≤ G₀ * dist z a * infDist z Z') (z : ℂ)
    (hza : z ≠ a) :
    ‖(z - w) * dslope g a z‖ ≤
      max C 1 * G₀ * (Real.exp (φ z) * (infDist z Z' / massRadius μ z)) := by
  have hCG : C * G₀ ≤ max C 1 * G₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) hG0.le
  have hD : 0 < dist z a := dist_pos.2 hza
  have hE : 0 ≤ Real.exp (φ z) / massRadius μ z := (div_pos (Real.exp_pos _) (hρ z)).le
  have h2 := hg.norm_le z
  have hU := hgeom z
  refine le_of_mul_le_mul_right ?_ hD
  rw [replace_zero_hoff ha z]
  calc dist z w * ‖g z‖ ≤ dist z w * (C * (Real.exp (φ z) * (infDist z {z | g z = 0} /
        massRadius μ z))) := mul_le_mul_of_nonneg_left h2 dist_nonneg
    _ = C * (Real.exp (φ z) / massRadius μ z) * (dist z w * infDist z {z | g z = 0}) := by ring
    _ ≤ C * (Real.exp (φ z) / massRadius μ z) * (G₀ * dist z a * infDist z Z') :=
        mul_le_mul_of_nonneg_left hU (mul_nonneg hC.le hE)
    _ = (C * G₀) * ((Real.exp (φ z) / massRadius μ z) * infDist z Z' * dist z a) := by ring
    _ ≤ (max C 1 * G₀) * ((Real.exp (φ z) / massRadius μ z) * infDist z Z' * dist z a) :=
        mul_le_mul_of_nonneg_right hCG (mul_nonneg (mul_nonneg hE infDist_nonneg) hD.le)
    _ = max C 1 * G₀ * (Real.exp (φ z) * (infDist z Z' / massRadius μ z)) * dist z a := by ring

/-- Moving one zero: the zero set of `(z - w) · dslope g a`. -/
private theorem replace_zero_mem {g : ℂ → ℂ} {a w : ℂ} (ha : g a = 0) (hderiv : deriv g a ≠ 0)
    (x : ℂ) : (x - w) * dslope g a x = 0 ↔ x ∈ insert w ({z | g z = 0} \ {a}) := by
  rw [mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      by_cases hxa : x = a
      · rw [hxa, dslope_same] at h
        exact absurd h hderiv
      · refine ⟨?_, hxa⟩
        change g x = 0
        rw [M09.eq_sub_mul_dslope ha x, h, mul_zero]
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · right
      have h1' : g x = 0 := h1
      have h2' : x ≠ a := h2
      rw [M09.eq_sub_mul_dslope ha x] at h1'
      exact (mul_eq_zero.1 h1').resolve_left (sub_ne_zero.2 h2')

/-- **Moving one zero of a multiplier.**  If `g` is a multiplier, `a` a zero of `g`, `w` a point
with `|w - a| ≤ K ρ(a)` that is not another zero of `g`, and `(Z(g) \ {a}) ∪ {w}` is separated
with constant `δ'`, then `(z - w) · (g(z)/(z - a))` is a multiplier, with constants depending
only on `Cd, C, R, δ, K, δ'`. -/
theorem IsMultiplierWith.replace_zero (Cd : ℝ≥0) (C R δ K δ' : ℝ) (hδ : 0 < δ) (hδ' : 0 < δ') :
    ∃ C' R' : ℝ, 0 < C' ∧ 0 < R' ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ g : ℂ → ℂ, IsMultiplierWith φ μ C R δ g →
      ∀ a w : ℂ, g a = 0 → dist w a ≤ K * massRadius μ a → (g w = 0 → w = a) →
        IsRhoSeparatedWith μ δ' (insert w ({z | g z = 0} \ {a})) →
        IsMultiplierWith φ μ C' R' δ' (fun z ↦ (z - w) * dslope g a z) := by
  obtain ⟨A₃, γ, hA₃, -, hc3⟩ := corollary3 Cd
  set Kp := max K 0
  set Rp := max R 0
  set Λ := A₃ * max K 1 ^ γ
  have hΛ : 0 < Λ := by positivity
  set G₀ := max 2 (max (6 * Kp / δ) (4 * Kp * Λ / δ'))
  have hG2 : 2 ≤ G₀ := le_max_left _ _
  have hGδ : 6 * Kp ≤ G₀ * δ := by
    have : 6 * Kp / δ ≤ G₀ := (le_max_left _ _).trans (le_max_right _ _)
    rwa [div_le_iff₀ hδ] at this
  have hGδ' : 4 * Kp * Λ ≤ G₀ * δ' := by
    have : 4 * Kp * Λ / δ' ≤ G₀ := (le_max_right _ _).trans (le_max_right _ _)
    rwa [div_le_iff₀ hδ'] at this
  have hG0 : 0 < G₀ := by linarith
  have hRp0 : 0 ≤ Rp := le_max_right _ _
  have hKp0 : 0 ≤ Kp := le_max_right _ _
  refine ⟨max C 1 * G₀, Rp + Kp * (1 + Rp) + 1, by positivity, by positivity, ?_⟩
  intro φ μ hφ hd g hg a w ha hwa hw hsep
  have hμ := hφ.isDoublingMeasure hd
  have hρ := hμ.massRadius_pos
  have hC := hg.const_pos hμ hδ
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  set s := massRadius μ a with hs_def
  have hs := hρ a
  have hK : 0 ≤ K := by nlinarith [dist_nonneg (x := w) (y := a)]
  have hKK : Kp = K := max_eq_left hK
  rw [hKK] at hGδ hGδ'
  have hρw : s ≤ Λ * massRadius μ w := by
    have hdist : dist a w ≤ max K 1 * s := by
      rw [dist_comm]
      exact hwa.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le)
    have h := (hc3 μ hμ a w (max K 1) (le_max_right _ _) hdist).2
    rwa [div_le_iff₀ (hρ w)] at h
  set Z := {z | g z = 0}
  set Z' := insert w (Z \ {a})
  have hds := M09.differentiable_dslope hg.differentiable a
  have hderiv : deriv g a ≠ 0 := by
    have h := (hg.norm_deriv_bounds hφ hδ ha).1
    have : 0 < C⁻¹ * (Real.exp (φ a) / s) := by positivity
    exact norm_pos_iff.1 (this.trans_le h)
  have hmem := replace_zero_mem (w := w) ha hderiv
  have hzero : {x | (fun z ↦ (z - w) * dslope g a z) x = 0} = Z' := Set.ext hmem
  have hwZ : w ∈ Z → w = a := hw
  have hgeom := infDist_replace_point_bounds (Z := Z) hδ hδ' hK hΛ.le hG2 hGδ hGδ'
    (show a ∈ Z from ha) hg.separated hsep hwZ hwa hρw
  have hcont : Continuous fun z ↦ Real.exp (φ z) * (infDist z Z' / massRadius μ z) :=
    (Real.continuous_exp.comp hφc).mul
      ((continuous_infDist_pt _).div hμ.continuous_massRadius fun z ↦ (hρ z).ne')
  have hgt : Continuous fun z ↦ ‖(z - w) * dslope g a z‖ :=
    ((continuous_id.sub continuous_const).mul hds.continuous).norm
  have hlow := replace_zero_hlow hg hρ hC hG0 ha (fun z ↦ (hgeom z).2)
  have hup := replace_zero_hup hg hρ hC hG0 ha (fun z ↦ (hgeom z).1)
  refine ⟨(differentiable_id.sub_const w).mul hds, ?_, ?_, ?_, ?_⟩
  · rw [hzero]
    exact hsep
  · intro z
    obtain ⟨b, hb, hbz⟩ := hg.dense z
    have hρz := hρ z
    have hR : R ≤ Rp := le_max_left _ _
    by_cases hba : b = a
    · refine ⟨w, (hmem w).2 (mem_insert w _), ?_⟩
      rw [hba] at hbz
      have h1 : s ≤ massRadius μ z + dist z a := by
        have := massRadius_le_add_dist μ a z
        rw [dist_comm] at this
        linarith
      have h2 := dist_triangle z a w
      rw [dist_comm a w] at h2
      have hKs : K * s ≤ Kp * ((1 + Rp) * massRadius μ z) := by
        rw [hKK]
        refine mul_le_mul_of_nonneg_left ?_ hK
        nlinarith
      nlinarith
    · refine ⟨b, (hmem b).2 (mem_insert_of_mem _ ⟨hb, hba⟩), hbz.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (by nlinarith) hρz.le
  · intro z
    show (max C 1 * G₀)⁻¹ * (Real.exp (φ z) * (infDist z {x | (x - w) * dslope g a x = 0} /
      massRadius μ z)) ≤ ‖(z - w) * dslope g a z‖
    rw [show {x | (x - w) * dslope g a x = 0} = Z' from Set.ext hmem]
    exact M09.le_of_forall_notMem_countable
      (f₁ := fun z ↦ (max C 1 * G₀)⁻¹ * (Real.exp (φ z) * (infDist z Z' / massRadius μ z)))
      (continuous_const.mul hcont) hgt (countable_singleton a) (fun z hz ↦ hlow z hz) z
  · intro z
    show ‖(z - w) * dslope g a z‖ ≤ max C 1 * G₀ * (Real.exp (φ z) *
      (infDist z {x | (x - w) * dslope g a x = 0} / massRadius μ z))
    rw [show {x | (x - w) * dslope g a x = 0} = Z' from Set.ext hmem]
    exact M09.le_of_forall_notMem_countable
      (f₂ := fun z ↦ max C 1 * G₀ * (Real.exp (φ z) * (infDist z Z' / massRadius μ z)))
      hgt (continuous_const.mul hcont) (countable_singleton a) (fun z hz ↦ hup z hz) z


/-- **Theorem 17, uniform form with a prescribed zero**: constants depending only on `Cd`. -/
theorem theorem17_uniform (Cd : ℝ≥0) :
    ∃ C R δ : ℝ, 0 < C ∧ 0 < R ∧ 0 < δ ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ z₀ : ℂ, ∃ g : ℂ → ℂ, IsMultiplierWith φ μ C R δ g ∧ g z₀ = 0 := by
  obtain ⟨C, R, δ, -, hR, hδ, H⟩ := theorem17_strong Cd 1 one_pos
  obtain ⟨A₃, γ, -, -, hc3⟩ := corollary3 Cd
  set K := R * (A₃ * max R 1 ^ γ)
  set δ' := δ / (2 + δ) with hδ'_def
  have hδ' : 0 < δ' := by positivity
  obtain ⟨C', R', hC', hR', H'⟩ := IsMultiplierWith.replace_zero Cd C R δ K δ' hδ hδ'
  refine ⟨C', R', δ', hC', hR', hδ', fun φ μ hφ hd z₀ ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have hρ := hμ.massRadius_pos
  obtain ⟨g₀, hg₀, -, -⟩ := H φ μ hφ hd ∅ (fun a ha ↦ ha.elim)
  set Z := {w | g₀ w = 0}
  have hZc : IsClosed Z := isClosed_eq hg₀.differentiable.continuous continuous_const
  obtain ⟨b, hb, hbz⟩ := hg₀.dense z₀
  obtain ⟨a, ha, haz⟩ := hZc.exists_infDist_eq_dist ⟨b, hb⟩ z₀
  have hmin : ∀ y ∈ Z, dist z₀ a ≤ dist z₀ y := fun y hy ↦ haz ▸ infDist_le_dist_of_mem hy
  have hza : dist z₀ a ≤ R * massRadius μ z₀ := (hmin b hb).trans hbz
  have hρz : massRadius μ z₀ ≤ A₃ * max R 1 ^ γ * massRadius μ a := by
    have hdist : dist z₀ a ≤ max R 1 * massRadius μ z₀ :=
      hza.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hρ z₀).le)
    have h := (hc3 μ hμ z₀ a (max R 1) (le_max_right _ _) hdist).2
    rwa [div_le_iff₀ (hρ a)] at h
  have hwa : dist z₀ a ≤ K * massRadius μ a := by
    calc dist z₀ a ≤ R * massRadius μ z₀ := hza
      _ ≤ R * (A₃ * max R 1 ^ γ * massRadius μ a) := mul_le_mul_of_nonneg_left hρz hR.le
      _ = K * massRadius μ a := by ring
  have hw : g₀ z₀ = 0 → z₀ = a := fun h ↦ by
    have := hmin z₀ h
    rw [dist_self] at this
    exact dist_le_zero.1 this
  have hsep : IsRhoSeparatedWith μ δ' (insert z₀ (Z \ {a})) := by
    have hsepZ := hg₀.separated
    have hδδ' : δ' ≤ δ := div_le_self hδ.le (by linarith)
    have hz₀b : ∀ b ∈ Z \ {a}, δ' * max (massRadius μ z₀) (massRadius μ b) ≤ dist z₀ b := by
      rintro b ⟨hbZ, hba⟩
      have hba' : b ≠ a := hba
      have h1 := hsepZ b hbZ a ha hba'
      have h4 := hmin b hbZ
      have h2 : dist b a ≤ 2 * dist z₀ b := by
        have := dist_triangle b z₀ a
        rw [dist_comm b z₀] at this
        linarith
      have h3 : massRadius μ z₀ ≤ massRadius μ a + dist z₀ a := massRadius_le_add_dist μ z₀ a
      have h5 : max (massRadius μ z₀) (massRadius μ b) ≤
          max (massRadius μ b) (massRadius μ a) + dist z₀ b := by
        apply max_le
        · linarith [le_max_right (massRadius μ b) (massRadius μ a)]
        · linarith [le_max_left (massRadius μ b) (massRadius μ a), dist_nonneg (x := z₀) (y := b)]
      have h6 := mul_le_mul_of_nonneg_left h5 hδ.le
      rw [hδ'_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [dist_nonneg (x := z₀) (y := b)]
    intro x hx y hy hxy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hz₀b y hy
    · rw [max_comm, dist_comm]
      exact hz₀b x hx
    · exact (mul_le_mul_of_nonneg_right hδδ' (le_max_of_le_left (massRadius_nonneg μ x))).trans
        (hsepZ x hx.1 y hy.1 hxy)
  exact ⟨_, H' φ μ hφ hd g₀ hg₀ a z₀ ha hwa hw hsep, by simp⟩

/-- **Theorem 17** (paper, p. 880): the multiplier.  There is an entire `g`, vanishing at a
prescribed `z₀`, whose zero set `Z` is `ρ`-separated and `ρ`-dense (every `z` is within
`R ρ(z)` of `Z`; equivalently `sup_z d_φ(z, Z) < ∞`), with `|g(z)| ≃ e^{φ(z)} d(z, Z)/ρ(z)`
(equivalently `≃ e^{φ(z)} d_φ(z, Z)`, by Lemma 4(a)). -/
theorem theorem17 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (z₀ : ℂ) :
    ∃ (g : ℂ → ℂ) (R C : ℝ), Differentiable ℂ g ∧ g z₀ = 0 ∧ 0 < C ∧
      IsRhoSeparated μ {w | g w = 0} ∧
      (∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z) ∧
      ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖ ∧
        ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨C, R, δ, hC, -, hδ, H⟩ := theorem17_uniform Cd
  obtain ⟨g, hg, hz₀⟩ := H φ μ hφ hd z₀
  exact ⟨g, R, C, hg.differentiable, hz₀, hC, ⟨δ, hδ, hg.separated⟩, hg.dense,
    fun z ↦ ⟨hg.le_norm z, hg.norm_le z⟩⟩

end MMO
