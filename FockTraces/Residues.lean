/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Estimates
public import FockTraces.Residues.Identity
public import FockTraces.Residues.Cutoff
public import FockTraces.Residues.Layer

/-!
# Principal values by residues (proof of Lemma 14 and (24))

For `f ∈ F^∞_φ` and `a ∈ Λ`, `p.v. ∑_{λ ≠ a} d_λ/(λ - a)^n`, `d_λ = f(λ)/g'(λ)`, is minus the
residue at `a` of `f(w)/(g(w)(w - a)^n)`.  The paper integrates over a contour `γ(R)` close to the
circle of radius `R` that avoids small discs around the points of `Λ`.  Here the contour is replaced
by a cutoff function whose gradient is of size `1/ρ` on a layer of width `ρ` around the circle.

## Implementation notes

* The residue theorem on `γ(R)` is replaced by the identity of `FockTraces.Residues.Identity`, from
  Pompeiu's formula, applied to the cutoff of `FockTraces.Residues.Cutoff`; the lengths of the arcs
  of the contour are replaced by the area estimates of `FockTraces.Residues.Layer`.
* Both principal values follow from one estimate: if `|f| e^{-φ} ≤ ε` on `|z| ≥ R/2`, then the sum
  over `|λ| < R` differs from its limit by at most `C ε R^{1-n}`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- The residue at `a` of `f(w)/(g(w)(w - a)^n)`, for a simple zero `a` of `g`:
`(1/n!) (d/dw)^n ((w - a) f(w)/g(w))` at `w = a`. -/
def laurentCoeff (f g : ℂ → ℂ) (a : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (fun w ↦ f w / dslope g a w) a / (n.factorial : ℂ)

/-- The zeros of a multiplier are simple. -/
private theorem deriv_ne_zero_of_mem_zeroSet {φ : ℂ → ℝ} {μ : Measure ℂ} {g : ℂ → ℂ}
    {C R δ : ℝ} (B : MultiplierBounds φ μ g C R δ) {l : ℂ} (hρ : 0 < massRadius μ l)
    (hl : l ∈ zeroSet g) : deriv g l ≠ 0 := by
  have hC : 0 < C := one_pos.trans_le B.one_le
  exact norm_pos_iff.1 ((show (0 : ℝ) < C⁻¹ * (Real.exp (φ l) / massRadius μ l) by
    positivity).trans_le (B.le_deriv l hl))

/-- For `R` large the layer around the circle of radius `R` is far from `0` and from `a`. -/
private theorem exists_le_norm_of_mem_layer {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {K : ℝ} (hK : 0 ≤ K) (a : ℂ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ z ∈ layer μ K R, R / 2 ≤ ‖z‖ ∧ R / 4 ≤ ‖z - a‖ := by
  obtain ⟨M, hM⟩ := exists_massRadius_le_mul_norm_add hμ (ε := 1 / (4 * (K + 1)))
    (by positivity)
  refine ⟨max (4 * (K + 1) * M) (max (8 * ‖a‖) 1), (le_max_right _ _).trans (le_max_right _ _),
    fun R hR z hz ↦ ?_⟩
  simp only [max_le_iff] at hR
  obtain ⟨hRM, hRa, hR1⟩ := hR
  have h3 : K * massRadius μ z ≤ ‖z‖ / 4 + R / 4 := by
    have h4 := mul_le_mul_of_nonneg_left (hM z) (show 0 ≤ K + 1 by linarith)
    have h5 : (K + 1) * (1 / (4 * (K + 1)) * ‖z‖ + M) = ‖z‖ / 4 + (K + 1) * M := by
      field_simp
    have := hμ.massRadius_pos z
    linarith
  have h6 := (le_abs_self _).trans ((mem_layer.1 hz).trans h3)
  have h7 := norm_sub_norm_le z a
  constructor <;> linarith

/-- `|f(w)/g(w)| ≤ C ε ρ(w)/d(w, Z(g))` if `|f(w)| ≤ ε e^{φ(w)}`. -/
private theorem norm_div_le_mul_inv_infDist {φ : ℂ → ℝ} {μ : Measure ℂ} {f g : ℂ → ℂ}
    {C R δ ε : ℝ} (B : MultiplierBounds φ μ g C R δ) {w : ℂ} (hρ : 0 < massRadius μ w)
    (hε : 0 ≤ ε) (hf : ‖f w‖ ≤ ε * Real.exp (φ w)) :
    ‖f w / g w‖ ≤ C * ε * massRadius μ w * (infDist w (zeroSet g))⁻¹ := by
  have hC : 0 < C := one_pos.trans_le B.one_le
  have hd : 0 ≤ infDist w (zeroSet g) := infDist_nonneg
  rcases eq_or_ne (g w) 0 with hgw | hgw
  · rw [hgw, div_zero, norm_zero]
    positivity
  have hd0 : 0 < infDist w (zeroSet g) := by
    refine hd.lt_of_ne fun h ↦ hgw (norm_le_zero_iff.1 ((B.norm_le w).trans ?_))
    rw [← h, zero_div, mul_zero, mul_zero]
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hgw)]
  refine hf.trans ?_
  have h3 := mul_le_mul_of_nonneg_left (B.le_norm w)
    (show 0 ≤ C * ε * massRadius μ w * (infDist w (zeroSet g))⁻¹ by positivity)
  refine le_of_eq_of_le ?_ h3
  field_simp

/-- The integral term of the residue identity is at most `C ε R / R ^ n`. -/
private theorem norm_integral_dbar_mul_le {φ : ℂ → ℝ} {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {f g χ : ℂ → ℂ} {a : ℂ} {Cg Rg δ Cχ C₂ K R ε : ℝ} {n : ℕ}
    (B : MultiplierBounds φ μ g Cg Rg δ) (hCχ : 0 ≤ Cχ) (hC₂ : 0 ≤ C₂) (hR : 0 < R)
    (hε : 0 ≤ ε) (hdb : ∀ z, ‖dbar χ z‖ ≤ Cχ / massRadius μ z)
    (hsupp : ∀ z, dbar χ z ≠ 0 → z ∈ layer μ K R)
    (hf : ∀ z ∈ layer μ K R, ‖f z‖ ≤ ε * Real.exp (φ z))
    (hdist : ∀ z ∈ layer μ K R, (‖z - a‖ ^ n)⁻¹ ≤ 4 ^ n / R ^ n)
    (h2 : ∫⁻ z in layer μ K R, ENNReal.ofReal (infDist z (zeroSet g))⁻¹ ≤
      ENNReal.ofReal (C₂ * R)) :
    ‖∫ w, dbar χ w * (f w / (g w * (w - a) ^ n))‖ ≤
      Cχ * Cg * ε * (4 ^ n / R ^ n) * (C₂ * R) := by
  have hCg : 0 < Cg := one_pos.trans_le B.one_le
  set A := Cχ * Cg * ε * (4 ^ n / R ^ n) with hA
  have hA0 : 0 ≤ A := by positivity
  have hpt (w : ℂ) : ‖dbar χ w * (f w / (g w * (w - a) ^ n))‖ₑ ≤
      (layer μ K R).indicator
        (fun w ↦ ENNReal.ofReal A * ENNReal.ofReal (infDist w (zeroSet g))⁻¹) w := by
    by_cases h0 : dbar χ w = 0
    · simp [h0]
    have hw : w ∈ layer μ K R := hsupp w h0
    rw [indicator_of_mem hw, ← ENNReal.ofReal_mul hA0, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hρ := hμ.massRadius_pos w
    have hd : 0 ≤ infDist w (zeroSet g) := infDist_nonneg
    have hq := norm_div_le_mul_inv_infDist B hρ hε (hf w hw)
    rw [norm_mul, ← div_div, norm_div (f w / g w), norm_pow, div_eq_mul_inv ‖f w / g w‖]
    calc ‖dbar χ w‖ * (‖f w / g w‖ * (‖w - a‖ ^ n)⁻¹)
        ≤ Cχ / massRadius μ w *
            (Cg * ε * massRadius μ w * (infDist w (zeroSet g))⁻¹ * (4 ^ n / R ^ n)) := by
          gcongr
          exacts [hdb w, hdist w hw]
      _ = A * (infDist w (zeroSet g))⁻¹ := by
          rw [hA]
          field_simp
  have h : ‖∫ w, dbar χ w * (f w / (g w * (w - a) ^ n))‖ₑ ≤
      ∫⁻ w, (layer μ K R).indicator
        (fun w ↦ ENNReal.ofReal A * ENNReal.ofReal (infDist w (zeroSet g))⁻¹) w :=
    (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono hpt)
  rw [lintegral_indicator (isClosed_layer hμ K R).measurableSet,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  have h' := h.trans (mul_le_mul_right h2 _)
  rwa [← ENNReal.ofReal_mul hA0, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'

/-- The sum `∑ (1 - χ(λ)) d_λ/(λ - a)^n` of the residue identity is at most `C ε R / R ^ n`. -/
private theorem norm_sum_one_sub_mul_le {φ : ℂ → ℝ} {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {f g χ : ℂ → ℂ} {a : ℂ} {Cg Rg δ C₁ K R ε : ℝ} {n : ℕ}
    (B : MultiplierBounds φ μ g Cg Rg δ) (hC₁ : 0 ≤ C₁) (hR : 0 < R) (hε : 0 ≤ ε)
    (hχ : ∀ z, ‖χ z‖ ≤ 1) {t : Finset ℂ} (ht : ∀ l ∈ t, l ∈ zeroSet g)
    (htχ : ∀ l ∈ t, χ l ≠ 1 → l ∈ layer μ K R)
    (hf : ∀ z ∈ layer μ K R, ‖f z‖ ≤ ε * Real.exp (φ z))
    (hdist : ∀ z ∈ layer μ K R, (‖z - a‖ ^ n)⁻¹ ≤ 4 ^ n / R ^ n)
    (h1 : ∑' l : ↥(zeroSet g ∩ layer μ K R), ENNReal.ofReal (massRadius μ l) ≤
      ENNReal.ofReal (C₁ * R)) :
    ‖∑ l ∈ t, (1 - χ l) * (f l / (deriv g l * (l - a) ^ n))‖ ≤
      2 * Cg * ε * (4 ^ n / R ^ n) * (C₁ * R) := by
  classical
  have hCg : 0 < Cg := one_pos.trans_le B.one_le
  set t' := t.filter (· ∈ layer μ K R) with ht'
  have hρsum : ∑ l ∈ t', massRadius μ l ≤ C₁ * R := by
    have hsub : (t' : Set ℂ) ⊆ zeroSet g ∩ layer μ K R := fun l hl ↦ by
      rw [ht', Finset.coe_filter] at hl
      exact ⟨ht l hl.1, hl.2⟩
    have h := (_root_.tsum_mono_subtype (fun l ↦ ENNReal.ofReal (massRadius μ l)) hsub).trans h1
    rw [Finset.tsum_subtype' t' fun l ↦ ENNReal.ofReal (massRadius μ l),
      ← ENNReal.ofReal_sum_of_nonneg fun l _ ↦ massRadius_nonneg μ l,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    exact h
  rw [← Finset.sum_filter_of_ne (p := (· ∈ layer μ K R)) fun l hl h ↦
    htχ l hl fun h1 ↦ h (by rw [h1, sub_self, zero_mul]), ← ht']
  refine (norm_sum_le_of_le t' (f := fun l ↦ (1 - χ l) * (f l / (deriv g l * (l - a) ^ n)))
    (n := fun l ↦ 2 * Cg * ε * (4 ^ n / R ^ n) * massRadius μ l) fun l hl ↦ ?_).trans ?_
  swap
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hρsum (by positivity)
  rw [ht', Finset.mem_filter] at hl
  obtain ⟨hlt, hlL⟩ := hl
  have hlΛ := ht l hlt
  have hρ := hμ.massRadius_pos l
  have hd : ‖f l / deriv g l‖ ≤ Cg * ε * massRadius μ l := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (deriv_ne_zero_of_mem_zeroSet B hρ hlΛ))]
    refine (hf l hlL).trans ?_
    have h3 := mul_le_mul_of_nonneg_left (B.le_deriv l hlΛ)
      (show 0 ≤ Cg * ε * massRadius μ l by positivity)
    refine le_of_eq_of_le ?_ h3
    field_simp
  have h2χ : ‖1 - χ l‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [hχ l]
  rw [norm_mul, ← div_div, norm_div (f l / deriv g l), norm_pow,
    div_eq_mul_inv ‖f l / deriv g l‖]
  calc ‖1 - χ l‖ * (‖f l / deriv g l‖ * (‖l - a‖ ^ n)⁻¹)
      ≤ 2 * (Cg * ε * massRadius μ l * (4 ^ n / R ^ n)) := by
        gcongr
        exact hdist l hlL
    _ = 2 * Cg * ε * (4 ^ n / R ^ n) * massRadius μ l := by ring

/-- The residue identity for a cutoff `χ` supported in the disc of radius `R`, with the sum over
the set `t` of the points of `Λ \ {a}` in the disc. -/
private theorem sum_add_laurentCoeff_eq {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {f g χ : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hsep : IsRhoSeparated μ (zeroSet g)) (hderiv : ∀ l ∈ zeroSet g, deriv g l ≠ 0)
    {a : ℂ} (ha : a ∈ zeroSet g) {R : ℝ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    (hsupp : tsupport χ ⊆ closedBall 0 R) (hχa : χ =ᶠ[𝓝 a] 1) (hχ0 : ∀ z, R ≤ ‖z‖ → χ z = 0)
    {t : Finset ℂ} (ht : ∀ l, l ∈ t ↔ (l ∈ zeroSet g ∧ l ≠ a) ∧ ‖l‖ < R) (n : ℕ) :
    (∑ l ∈ t, f l / (deriv g l * (l - a) ^ n)) + laurentCoeff f g a n =
      -(Real.pi : ℂ)⁻¹ * (∫ w, dbar χ w * (f w / (g w * (w - a) ^ n))) +
        ∑ l ∈ t, (1 - χ l) * (f l / (deriv g l * (l - a) ^ n)) := by
  have hfin : (zeroSet g ∩ closedBall 0 (R + 1)).Finite := finite_inter_closedBall hμ hsep 0 _
  set s := hfin.toFinset.erase a with hs
  set c : ℂ → ℂ := fun l ↦ f l / (deriv g l * (l - a) ^ n)
  have hid := sum_add_iteratedDeriv_eq_integral_dbar hf hg hχ hc (a := a) ha
    (hderiv a ha) hχa (s := s) (Finset.notMem_erase _ _) (fun l hl ↦ by
      rw [hs, Finset.mem_erase, Finite.mem_toFinset] at hl
      exact ⟨hl.2.1, hderiv l hl.2.1⟩) (Ω := ball 0 (R + 1)) isOpen_ball
    (hsupp.trans (closedBall_subset_ball (by linarith))) (fun w hw hgw ↦ by
      rw [or_iff_not_imp_left]
      intro hwa
      rw [hs, Finset.mem_erase, Finite.mem_toFinset]
      exact ⟨hwa, hgw, ball_subset_closedBall hw⟩) n
  have hts : ∑ l ∈ t, χ l * c l = ∑ l ∈ s, χ l * c l := by
    refine Finset.sum_subset (fun l hl ↦ ?_) fun l hl hlt ↦ ?_
    · rw [ht] at hl
      rw [hs, Finset.mem_erase, Finite.mem_toFinset]
      exact ⟨hl.1.2, hl.1.1, mem_closedBall_zero_iff.2 (by linarith [hl.2])⟩
    · rw [hs, Finset.mem_erase, Finite.mem_toFinset] at hl
      rw [ht] at hlt
      rw [hχ0 l (le_of_not_gt fun h ↦ hlt ⟨⟨hl.2.1, hl.1⟩, h⟩), zero_mul]
  change (∑ l ∈ t, c l) + _ = _ + ∑ l ∈ t, (1 - χ l) * c l
  rw [← hid, laurentCoeff, ← hts]
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  ring

/-- The partial sum over `|λ| < R` differs from `-laurentCoeff f g a n` by at most
`C ε R / R ^ n`, if `|f| e^{-φ} ≤ ε` on `|z| ≥ R/2`. -/
private theorem exists_norm_finsum_add_laurentCoeff_le {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {a : ℂ} (ha : a ∈ zeroSet g) (n : ℕ) :
    ∃ C R₀ : ℝ, 0 ≤ C ∧ ∀ R : ℝ, R₀ ≤ R → ∀ ε : ℝ, 0 ≤ ε →
      (∀ z, R / 2 ≤ ‖z‖ → ‖f z‖ * Real.exp (-φ z) ≤ ε) →
      ‖(∑ᶠ l ∈ (zeroSet g \ {a}) ∩ ball 0 R, f l / (deriv g l * (l - a) ^ n)) +
        laurentCoeff f g a n‖ ≤ C * ε * R / R ^ n := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨Cg, Rg, δ, B⟩ := hg.exists_bounds hφ
  obtain ⟨K, Cχ, Rχ, hK, hCχ, hχ⟩ := exists_cutoff hμ a
  obtain ⟨C₁, R₁, hC₁, h1⟩ := exists_tsum_massRadius_layer_le hμ hg.separated hK
  obtain ⟨C₂, R₂, hC₂, h2⟩ :=
    exists_lintegral_inv_infDist_layer_le hμ hg.separated B.dense hK
  obtain ⟨R₃, hR₃, h3⟩ := exists_le_norm_of_mem_layer hμ hK a
  have hCg : 0 < Cg := one_pos.trans_le B.one_le
  refine ⟨Cg * 4 ^ n * (Cχ * C₂ + 2 * C₁), max (max Rχ R₁) (max R₂ R₃), by positivity,
    fun R hR ε hε hsmall ↦ ?_⟩
  simp only [max_le_iff] at hR
  obtain ⟨⟨hRχ, hR₁⟩, hR₂, hRR₃⟩ := hR
  have hR0 : 0 < R := one_pos.trans_le (hR₃.trans hRR₃)
  obtain ⟨χ, hχsm, hχc, hχsupp, hχa, hχ1, hχ0, hχne, hdb, hdbsupp⟩ := hχ R hRχ
  have hdist (z : ℂ) (hz : z ∈ layer μ K R) : (‖z - a‖ ^ n)⁻¹ ≤ 4 ^ n / R ^ n := by
    rw [← div_pow, ← inv_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (h3 R hRR₃ z hz).2 n)
  have hfe (z : ℂ) (hz : z ∈ layer μ K R) : ‖f z‖ ≤ ε * Real.exp (φ z) := by
    have h := hsmall z (h3 R hRR₃ z hz).1
    rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
  have hfin : ((zeroSet g \ {a}) ∩ ball 0 R).Finite :=
    (finite_inter_closedBall hμ hg.separated 0 R).subset
      (inter_subset_inter sdiff_subset ball_subset_closedBall)
  set t := hfin.toFinset with ht
  have htmem (l : ℂ) : l ∈ t ↔ (l ∈ zeroSet g ∧ l ≠ a) ∧ ‖l‖ < R := by
    rw [ht, Finite.mem_toFinset, mem_inter_iff, mem_ball_zero_iff]
    rfl
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← ht,
    sum_add_laurentCoeff_eq hμ hf hg.differentiable hg.separated
      (fun l hl ↦ deriv_ne_zero_of_mem_zeroSet B (hμ.massRadius_pos l) hl) ha hχsm hχc hχsupp hχa
      hχ0 htmem n]
  have hI := norm_integral_dbar_mul_le hμ B hCχ hC₂ hR0 hε hdb
    (fun z hz ↦ mem_layer.2 (hdbsupp z hz)) hfe hdist (h2 R hR₂)
  have hS := norm_sum_one_sub_mul_le hμ B hC₁ hR0 hε hχ1 (t := t)
    (fun l hl ↦ ((htmem l).1 hl).1.1)
    (fun l hl h ↦ mem_layer.2 (hχne l ((htmem l).1 hl).2 h)) hfe hdist (h1 R hR₁)
  refine (norm_add_le _ _).trans ?_
  have hπ : ‖-(Real.pi : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_neg, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  rw [norm_mul]
  refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hπ).trans hI) hS).trans_eq ?_
  ring

/-- The principal value for `n ≥ 2` and `f ∈ F^∞_φ`. -/
theorem hasPVSum_div_pow {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {f : ℂ → ℂ} (hf : MemFock φ μ ∞ f) {a : ℂ} (ha : a ∈ zeroSet g)
    {n : ℕ} (hn : 2 ≤ n) :
    HasPVSum (zeroSet g \ {a}) (fun l ↦ f l / (deriv g l * (l - a) ^ n))
      (-laurentCoeff f g a n) := by
  obtain ⟨C, R₀, hC, h⟩ := exists_norm_finsum_add_laurentCoeff_le hφ hg hf.1 ha n
  set M := (fockNorm φ μ ∞ f).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  rw [HasPVSum, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun R : ℝ ↦ C * M * R⁻¹)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (C * M))
  filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop 1] with R hR hR1
  have hR0 : 0 < R := one_pos.trans_le hR1
  rw [sub_neg_eq_add]
  refine (h R hR M hM0 fun z _ ↦ norm_mul_exp_le_toReal_fockNorm_top hf z).trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (pow_pos hR0 _), inv_mul_eq_div, le_div_iff₀ hR0, ← sq]
  exact pow_le_pow_right₀ hR1 hn

/-- The principal value for `n ≥ 1` if `|f| e^{-φ} → 0` at infinity, in particular for
`f ∈ F^p_φ`, `p < ∞`. -/
theorem hasPVSum_div_pow_of_tendsto {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : Tendsto (fun z ↦ ‖f z‖ * Real.exp (-φ z)) (cocompact ℂ) (𝓝 0)) {a : ℂ}
    (ha : a ∈ zeroSet g) {n : ℕ} (hn : 1 ≤ n) :
    HasPVSum (zeroSet g \ {a}) (fun l ↦ f l / (deriv g l * (l - a) ^ n))
      (-laurentCoeff f g a n) := by
  obtain ⟨C, R₀, hC, h⟩ := exists_norm_finsum_add_laurentCoeff_le hφ hg hf ha n
  rw [HasPVSum, Metric.tendsto_nhds]
  intro η hη
  set ε := η / (C + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hCε : C * ε < η := by
    rw [hε, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨k, hk, hsub⟩ := mem_cocompact.1 (hf0.eventually (ge_mem_nhds hε0))
  obtain ⟨r, hr⟩ := hk.isBounded.subset_closedBall 0
  filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop 1,
    eventually_gt_atTop (2 * r)] with R hR hR1 hRr
  have hR0 : 0 < R := one_pos.trans_le hR1
  rw [dist_eq_norm, sub_neg_eq_add]
  refine lt_of_le_of_lt ((h R hR ε hε0.le fun z hz ↦ hsub fun hzk ↦ ?_).trans ?_) hCε
  · have := mem_closedBall_zero_iff.1 (hr hzk)
    linarith
  rw [div_le_iff₀ (pow_pos hR0 _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [pow_one] using pow_le_pow_right₀ hR1 hn

end FockTraces
