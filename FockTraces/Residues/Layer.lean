/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Lattice
public import TauCeti.Analysis.Complex.CauchyKernel
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Estimates on the layer of width `ρ` around a circle

For the layer `L_R = {z : |R - |z|| ≤ K ρ(z)}` and `R` large: `∫_{L_R} dm/ρ ≤ C R`, hence
`∑_{λ ∈ Λ ∩ L_R} ρ(λ) ≤ C R` for a `ρ`-separated `Λ`, and `∫_{L_R} dm/d(z, Λ) ≤ C R` if `Λ` is
moreover relatively dense.

## Implementation notes

The last estimate is obtained without the cells of the blueprint: `d(z, Λ)` is attained at a point
`λ` with `|z - λ| ≤ C ρ(λ)`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal Real

public section

namespace FockTraces

variable {μ : Measure ℂ} {Cd : ℝ≥0}

/-- The layer `{z : |R - |z|| ≤ K ρ(z)}`. -/
def layer (μ : Measure ℂ) (K R : ℝ) : Set ℂ := {z | |R - ‖z‖| ≤ K * massRadius μ z}

/-- Membership in the layer. -/
theorem mem_layer {K R : ℝ} {z : ℂ} : z ∈ layer μ K R ↔ |R - ‖z‖| ≤ K * massRadius μ z :=
  Iff.rfl

/-- The layer is closed. -/
theorem isClosed_layer (hμ : IsDoublingMeasure μ Cd) (K R : ℝ) : IsClosed (layer μ K R) :=
  isClosed_le (continuous_const.sub continuous_norm).abs
    (continuous_const.mul hμ.continuous_massRadius)

/-- `ρ(z) = o(|z|)`. -/
theorem exists_massRadius_le_mul_norm_add (hμ : IsDoublingMeasure μ Cd) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ z, massRadius μ z ≤ ε * ‖z‖ + M := by
  obtain ⟨t, ht⟩ := exists_isLemma3Exponent Cd
  have ht' := ht μ hμ
  obtain ⟨A, hA, h⟩ := ht'.exists_massRadius_le hμ (δ := 1 / 2) (by norm_num)
  have ht0 := ht'.1
  have ht1 := ht'.2.1
  have hρ0 := hμ.massRadius_pos 0
  set B := A * massRadius μ 0 ^ t with hB
  have : 0 < B := by positivity
  set x₀ := (B / ε) ^ t⁻¹ with hx₀
  have hx0 : 0 < x₀ := by positivity
  refine ⟨2 * massRadius μ 0 + B * x₀ ^ (1 - t), fun z ↦ ?_⟩
  have h0 : 0 ≤ B * x₀ ^ (1 - t) := by positivity
  have h1 : 0 ≤ ε * ‖z‖ := by positivity
  rcases le_or_gt (1 / 2 * massRadius μ z) (dist z 0) with hz | hz
  · have h2 := h z 0 hz
    rw [← mul_assoc, ← hB, dist_zero_right] at h2
    have h3 : B * ‖z‖ ^ (1 - t) ≤ ε * ‖z‖ + B * x₀ ^ (1 - t) := by
      rcases le_or_gt x₀ ‖z‖ with hx | hx
      · have hz0 : 0 < ‖z‖ := hx0.trans_le hx
        have h4 : B / ε ≤ ‖z‖ ^ t := by
          refine le_of_eq_of_le ?_ (Real.rpow_le_rpow hx0.le hx ht0.le)
          rw [hx₀, Real.rpow_inv_rpow (by positivity) ht0.ne']
        rw [div_le_iff₀ hε] at h4
        have h5 : B * ‖z‖ ^ (1 - t) ≤ ε * ‖z‖ := by
          have h6 : ‖z‖ ^ t * ‖z‖ ^ (1 - t) = ‖z‖ := by
            rw [← Real.rpow_add hz0, add_sub_cancel, Real.rpow_one]
          calc B * ‖z‖ ^ (1 - t) ≤ (‖z‖ ^ t * ε) * ‖z‖ ^ (1 - t) := by gcongr
            _ = ε * (‖z‖ ^ t * ‖z‖ ^ (1 - t)) := by ring
            _ = ε * ‖z‖ := by rw [h6]
        linarith
      · have : B * ‖z‖ ^ (1 - t) ≤ B * x₀ ^ (1 - t) := by
          gcongr
        linarith
    linarith
  · have h2 := massRadius_le_add_dist μ z 0
    linarith

/-- `∫_{L_R} dm/ρ ≤ C R`. -/
theorem exists_lintegral_layer_le (hμ : IsDoublingMeasure μ Cd) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C R₀ : ℝ, 0 ≤ C ∧ ∀ R : ℝ, R₀ ≤ R →
      ∫⁻ z in layer μ K R, ENNReal.ofReal (massRadius μ z)⁻¹ ≤ ENNReal.ofReal (C * R) := by
  obtain ⟨A, hA1, hA⟩ := exists_massRadius_comparable hμ K
  have : 0 < A := one_pos.trans_le hA1
  have hKA : 0 < K * A + 1 := by positivity
  obtain ⟨M, hM⟩ := exists_massRadius_le_mul_norm_add hμ (ε := 1 / (2 * (K * A + 1)))
    (by positivity)
  refine ⟨8 * π * K * A ^ 2, max 1 (2 * (K * A + 1) * M), by positivity, fun R hR ↦ ?_⟩
  have hR0 : 0 < R := one_pos.trans_le ((le_max_left _ _).trans hR)
  set F : ℂ → ℝ≥0∞ := (layer μ K R).indicator fun z ↦ ENNReal.ofReal (massRadius μ z)⁻¹ with hF
  have hFm : Measurable F :=
    hμ.continuous_massRadius.measurable.inv.ennreal_ofReal.indicator
      (isClosed_layer hμ K R).measurableSet
  have hsymm : Measurable fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p := by
    have : Continuous fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p := by
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
    exact this.measurable
  have hGm : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p) :=
    measurable_fst.ennreal_ofReal.mul (hFm.comp hsymm)
  have inner (θ : ℝ) : ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal r • F (Complex.polarCoord.symm (r, θ)) ≤
        ENNReal.ofReal (4 * K * A ^ 2 * R) := by
    set z₀ : ℂ := (R : ℂ) * (Real.cos θ + Real.sin θ * I) with hz₀
    set ρ₀ := massRadius μ z₀ with hρ₀
    have hρpos : 0 < ρ₀ := hμ.massRadius_pos z₀
    have he : ‖(Real.cos θ : ℂ) + Real.sin θ * I‖ = 1 := by
      rw [ofReal_cos, ofReal_sin, ← exp_mul_I, norm_exp_ofReal_mul_I]
    have hz₀n : ‖z₀‖ = R := by
      rw [hz₀, norm_mul, he, mul_one, norm_real, Real.norm_of_nonneg hR0.le]
    have hsmall : (K * A + 1) * ρ₀ ≤ R := by
      have h1 := hM z₀
      rw [← hρ₀, hz₀n] at h1
      have h2 : 2 * (K * A + 1) * M ≤ R := (le_max_right _ _).trans hR
      have h3 := mul_le_mul_of_nonneg_left h1 hKA.le
      have h4 : (K * A + 1) * (1 / (2 * (K * A + 1)) * R + M) = R / 2 + (K * A + 1) * M := by
        field_simp
      linarith
    calc ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r • F (Complex.polarCoord.symm (r, θ))
        ≤ ∫⁻ r in Ioi (0 : ℝ), (Icc (R - K * A * ρ₀) (R + K * A * ρ₀)).indicator
            (fun _ ↦ ENNReal.ofReal (2 * R * (A / ρ₀))) r := by
          refine setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
          set z := Complex.polarCoord.symm (r, θ) with hz
          have hze : z = (r : ℂ) * (Real.cos θ + Real.sin θ * I) := by
            rw [hz, Complex.polarCoord_symm_apply]
          have hzn : ‖z‖ = r := by
            rw [hze, norm_mul, he, mul_one, norm_real, Real.norm_of_nonneg hr.le]
          by_cases hzL : z ∈ layer μ K R
          swap
          · simp [hF, hzL]
          rw [mem_layer, hzn] at hzL
          have hd : dist z z₀ = |R - r| := by
            rw [dist_eq_norm, hze, hz₀, ← sub_mul, norm_mul, he, mul_one, ← ofReal_sub,
              norm_real, Real.norm_eq_abs, abs_sub_comm]
          obtain ⟨h1, h2⟩ := hA z z₀ (hd ▸ hzL)
          have hρz := hμ.massRadius_pos z
          have h3 : |R - r| ≤ K * A * ρ₀ :=
            hzL.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hK)
          have h4 := abs_le.1 h3
          have h5 : r ∈ Icc (R - K * A * ρ₀) (R + K * A * ρ₀) :=
            ⟨by linarith [h4.2], by linarith [h4.1]⟩
          have h6 : r ≤ 2 * R := by nlinarith [h4.1]
          have h7 : (massRadius μ z)⁻¹ ≤ A / ρ₀ := by
            rw [le_div_iff₀ hρpos, inv_mul_le_iff₀ hρz, mul_comm]
            exact h1
          rw [indicator_of_mem h5, hF, indicator_of_mem (show z ∈ layer μ K R by
              rw [mem_layer, hzn]; exact hzL), smul_eq_mul, ← ENNReal.ofReal_mul hr.le]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul h6 h7 (by positivity) (by positivity))
      _ ≤ ∫⁻ r, (Icc (R - K * A * ρ₀) (R + K * A * ρ₀)).indicator
            (fun _ ↦ ENNReal.ofReal (2 * R * (A / ρ₀))) r := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (4 * K * A ^ 2 * R) := by
          rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
          ring
  calc ∫⁻ z in layer μ K R, ENNReal.ofReal (massRadius μ z)⁻¹
      = ∫⁻ z, F z := (lintegral_indicator (isClosed_layer hμ K R).measurableSet _).symm
    _ = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
          ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p) := by
        rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
    _ = ∫⁻ θ in Ioo (-π) π, ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal r • F (Complex.polarCoord.symm (r, θ)) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod_symm _ hGm.aemeasurable]
    _ ≤ ∫⁻ _ in Ioo (-π) π, ENNReal.ofReal (4 * K * A ^ 2 * R) := lintegral_mono inner
    _ = ENNReal.ofReal (8 * π * K * A ^ 2 * R) := by
        rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- A `ρ`-separated set is countable. -/
theorem countable_of_isRhoSeparated (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ}
    (hΛ : IsRhoSeparated μ Λ) : Λ.Countable := by
  have h : Λ = ⋃ n : ℕ, Λ ∩ closedBall 0 n := by
    rw [← inter_iUnion, iUnion_closedBall_nat, inter_univ]
  rw [h]
  exact countable_iUnion fun n ↦ (finite_inter_closedBall hμ hΛ 0 n).countable

/-- `∑_{λ ∈ Λ ∩ L_R} ρ(λ) ≤ C R`. -/
theorem exists_tsum_massRadius_layer_le (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ}
    (hΛ : IsRhoSeparated μ Λ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C R₀ : ℝ, 0 ≤ C ∧ ∀ R : ℝ, R₀ ≤ R →
      ∑' l : ↥(Λ ∩ layer μ K R), ENNReal.ofReal (massRadius μ l) ≤ ENNReal.ofReal (C * R) := by
  obtain ⟨δ₀, hδ₀, hsep⟩ := hΛ
  set δ := min δ₀ 1
  have hδ0 : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨C, R₀, hC, h⟩ := exists_lintegral_layer_le hμ (K := 2 * K + 1) (by positivity)
  set c := π * δ ^ 2 / 8
  have hc0 : 0 < c := by positivity
  refine ⟨C / c, R₀, by positivity, fun R hR ↦ ?_⟩
  set B : ℂ → Set ℂ := fun l ↦ ball l (δ / 2 * massRadius μ l) with hB
  have hcount : (Λ ∩ layer μ K R).Countable :=
    (countable_of_isRhoSeparated hμ ⟨δ₀, hδ₀, hsep⟩).mono inter_subset_left
  have := hcount.to_subtype
  have hdisj : Pairwise (Function.onFun Disjoint fun l : ↥(Λ ∩ layer μ K R) ↦ B l) := by
    intro l m hlm
    refine ball_disjoint_ball ?_
    have h1 := hsep l l.property.1 m m.property.1 (Subtype.coe_injective.ne hlm)
    have h2 : δ * max (massRadius μ l) (massRadius μ m) ≤
        δ₀ * max (massRadius μ l) (massRadius μ m) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _)
        ((massRadius_nonneg μ l).trans (le_max_left _ _))
    have h3 := mul_le_mul_of_nonneg_left (le_max_left (massRadius μ l) (massRadius μ m)) hδ0.le
    have h4 := mul_le_mul_of_nonneg_left (le_max_right (massRadius μ l) (massRadius μ m)) hδ0.le
    linarith
  have hball (l : ↥(Λ ∩ layer μ K R)) :
      ENNReal.ofReal c * ENNReal.ofReal (massRadius μ l) ≤
        ∫⁻ z in B l, ENNReal.ofReal (massRadius μ z)⁻¹ := by
    have hρ := hμ.massRadius_pos l
    have h1 : ∀ z ∈ B l, ENNReal.ofReal (2 * massRadius μ l)⁻¹ ≤
        ENNReal.ofReal (massRadius μ z)⁻¹ := by
      intro z hz
      refine ENNReal.ofReal_le_ofReal (inv_anti₀ (hμ.massRadius_pos z) ?_)
      have h2 := massRadius_le_add_dist μ z l
      rw [hB, mem_ball] at hz
      have := mul_le_mul_of_nonneg_right hδ1 hρ.le
      linarith
    refine le_trans ?_ (setLIntegral_mono' measurableSet_ball h1)
    rw [setLIntegral_const, hB, Complex.volume_ball, ← ENNReal.ofReal_mul hc0.le,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (2 * massRadius μ l)⁻¹ * ((δ / 2 * massRadius μ l) ^ 2 * π) =
        π * δ ^ 2 / 8 * massRadius μ l := by
      field_simp
      ring
    rw [e]
  have hsub : (⋃ l : ↥(Λ ∩ layer μ K R), B l) ⊆ layer μ (2 * K + 1) R := by
    refine iUnion_subset fun l z hz ↦ ?_
    have hρ := hμ.massRadius_pos l
    have hl : |R - ‖(l : ℂ)‖| ≤ K * massRadius μ l := l.property.2
    rw [hB, mem_ball] at hz
    have h1 := massRadius_le_add_dist μ l z
    rw [dist_comm] at h1
    have h2 := mul_le_mul_of_nonneg_right hδ1 hρ.le
    have h3 : |‖(l : ℂ)‖ - ‖z‖| ≤ dist z l := by
      rw [dist_comm, dist_eq_norm]
      exact abs_norm_sub_norm_le _ _
    have h4 := abs_sub_le R ‖(l : ℂ)‖ ‖z‖
    have h5 : massRadius μ l ≤ 2 * massRadius μ z := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ K + 1 / 2 by positivity)
    rw [mem_layer]
    linarith
  have key : ENNReal.ofReal c * ∑' l : ↥(Λ ∩ layer μ K R), ENNReal.ofReal (massRadius μ l) ≤
      ENNReal.ofReal (C * R) := by
    rw [← ENNReal.tsum_mul_left]
    refine (_root_.tsum_le_tsum hball).trans ?_
    rw [← lintegral_iUnion (s := fun l : ↥(Λ ∩ layer μ K R) ↦ B l)
      (fun _ ↦ measurableSet_ball) hdisj]
    exact (lintegral_mono_set hsub).trans (h R hR)
  rw [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos hc0, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.2 hc0).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact key

/-- `∫_{L_R} dm/d(z, Λ) ≤ C R` for a `ρ`-separated and relatively dense `Λ`. -/
theorem exists_lintegral_inv_infDist_layer_le (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ}
    (hΛ : IsRhoSeparated μ Λ) {R₁ : ℝ} (hdense : ∀ z, ∃ l ∈ Λ, dist z l ≤ R₁ * massRadius μ z)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ C R₀ : ℝ, 0 ≤ C ∧ ∀ R : ℝ, R₀ ≤ R →
      ∫⁻ z in layer μ K R, ENNReal.ofReal (infDist z Λ)⁻¹ ≤ ENNReal.ofReal (C * R) := by
  obtain ⟨A, hA1, hA⟩ := exists_massRadius_comparable hμ R₁
  have : 0 < A := one_pos.trans_le hA1
  have hR₁ : 0 ≤ R₁ := by
    obtain ⟨l, -, hl⟩ := hdense 0
    exact nonneg_of_mul_nonneg_left (dist_nonneg.trans hl) (hμ.massRadius_pos 0)
  have hK' : 0 ≤ (K + R₁) * A := by positivity
  obtain ⟨C, R₀, hC, h⟩ := exists_tsum_massRadius_layer_le hμ hΛ hK'
  refine ⟨2 * π * (R₁ * A) * C, R₀, by positivity, fun R hR ↦ ?_⟩
  set T := Λ ∩ layer μ ((K + R₁) * A) R
  have hcount : T.Countable := (countable_of_isRhoSeparated hμ hΛ).mono inter_subset_left
  have := hcount.to_subtype
  set G : ↥T → ℂ → ℝ≥0∞ := fun l ↦ (closedBall (l : ℂ) (R₁ * A * massRadius μ l)).indicator
    fun z ↦ ENNReal.ofReal ‖z - l‖⁻¹ with hG
  have hGm (l : ↥T) : Measurable (G l) :=
    (measurable_id.sub_const _).norm.inv.ennreal_ofReal.indicator measurableSet_closedBall
  have hpt : ∀ z ∈ layer μ K R, ENNReal.ofReal (infDist z Λ)⁻¹ ≤ ∑' l, G l z := by
    intro z hz
    have hρz := hμ.massRadius_pos z
    obtain ⟨l₀, hl₀, hd₀⟩ := hdense z
    set N := Λ ∩ closedBall z (R₁ * massRadius μ z) with hN
    have hNfin : N.Finite := finite_inter_closedBall hμ hΛ _ _
    have hl₀N : l₀ ∈ N := ⟨hl₀, by rwa [mem_closedBall, dist_comm]⟩
    obtain ⟨l, hlN, hmin⟩ := exists_min_image N (fun l ↦ dist z l) hNfin ⟨l₀, hl₀N⟩
    have hdl : dist z l ≤ R₁ * massRadius μ z := by
      rw [dist_comm]
      exact hlN.2
    have hinf : infDist z Λ = dist z l := by
      refine le_antisymm (infDist_le_dist_of_mem hlN.1) ((le_infDist ⟨l₀, hl₀⟩).2 fun m hm ↦ ?_)
      by_cases hmN : m ∈ N
      · exact hmin m hmN
      have : ¬dist m z ≤ R₁ * massRadius μ z := fun h ↦ hmN ⟨hm, h⟩
      rw [dist_comm] at this
      linarith
    obtain ⟨h1, h2⟩ := hA z l hdl
    have hzl : dist z l ≤ R₁ * A * massRadius μ l := by
      rw [mul_assoc]
      exact hdl.trans (mul_le_mul_of_nonneg_left h2 hR₁)
    have hlT : l ∈ T := by
      refine ⟨hlN.1, ?_⟩
      rw [mem_layer]
      have h3 : |‖z‖ - ‖l‖| ≤ dist z l := by
        rw [dist_eq_norm]
        exact abs_norm_sub_norm_le _ _
      have h4 := abs_sub_le R ‖z‖ ‖l‖
      rw [mem_layer] at hz
      have h5 := mul_le_mul_of_nonneg_left h2 (add_nonneg hK hR₁)
      linarith
    refine le_trans (le_of_eq ?_) (_root_.le_tsum (f := fun l : ↥T ↦ G l z) ⟨l, hlT⟩)
    simp only [hG]
    rw [indicator_of_mem (by rwa [mem_closedBall]), hinf, dist_eq_norm]
  have hint (l : ↥T) : ∫⁻ z, G l z ≤
      ENNReal.ofReal (2 * π * (R₁ * A)) * ENNReal.ofReal (massRadius μ l) := by
    have hρ := hμ.massRadius_pos l
    have hr : 0 ≤ R₁ * A * massRadius μ l := by positivity
    have hi : Integrable (fun z : ℂ ↦ ‖z - l‖⁻¹)
        (volume.restrict (closedBall (l : ℂ) (R₁ * A * massRadius μ l))) := by
      simpa only [norm_inv, norm_sub_rev (l : ℂ)] using
        ((Complex.locallyIntegrable_sub_inv (l : ℂ)).integrableOn_isCompact
          (isCompact_closedBall (l : ℂ) (R₁ * A * massRadius μ l))).norm
    have h2 := TauCeti.integral_norm_sub_inv_closedBall_le_add (c := (l : ℂ)) (w := (l : ℂ))
      (R := 0) hr (mem_closedBall_self le_rfl)
    rw [lintegral_indicator measurableSet_closedBall,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z ↦ by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (h2.trans_eq ?_)
    ring
  calc ∫⁻ z in layer μ K R, ENNReal.ofReal (infDist z Λ)⁻¹
      ≤ ∫⁻ z in layer μ K R, ∑' l, G l z :=
        setLIntegral_mono' (isClosed_layer hμ K R).measurableSet hpt
    _ ≤ ∫⁻ z, ∑' l, G l z := setLIntegral_le_lintegral _ _
    _ = ∑' l, ∫⁻ z, G l z := lintegral_tsum fun l ↦ (hGm l).aemeasurable
    _ ≤ ∑' l : ↥T, ENNReal.ofReal (2 * π * (R₁ * A)) * ENNReal.ofReal (massRadius μ l) :=
        _root_.tsum_le_tsum hint
    _ = ENNReal.ofReal (2 * π * (R₁ * A)) * ∑' l : ↥T, ENNReal.ofReal (massRadius μ l) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (2 * π * (R₁ * A)) * ENNReal.ofReal (C * R) := by
        gcongr
        exact h R hR
    _ = ENNReal.ofReal (2 * π * (R₁ * A) * C * R) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc]

end FockTraces
