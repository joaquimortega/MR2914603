/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Separated
public import MarcoMassanedaOrtega.Local
public import MarcoMassanedaOrtega.Local.LogEstimates

/-!
# The norms of `F^p_φ` and `ℓ^p_φ(Λ)`

Basic properties of `fockNorm` and `seqNorm`, pointwise bounds, the inclusions
`F^p_φ ⊆ F^q_φ` and the Bessel inequality for separated sequences (Proposition 28 of Marco,
Massaneda and Ortega-Cerdà).  Adapted from MR2006561 (see `VENDORED_C.md`).
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO

/-! ## Basic API of the norm `‖·‖_{F^p_φ}` -/

/-- For `p < ∞`, `fockNorm` is the `L^p(σ)` norm of `f e^{-φ}`. -/
theorem fockNorm_of_ne_top {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {f : ℂ → ℂ} (hp : p ≠ ∞) :
    fockNorm φ μ p f = eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p (sigmaMeasure μ) := by
  simp [fockNorm, hp]

/-- For `p = ∞`, `fockNorm` is the pointwise supremum of `|f| e^{-φ}`. -/
theorem fockNorm_top (φ : ℂ → ℝ) (μ : Measure ℂ) (f : ℂ → ℂ) :
    fockNorm φ μ ∞ f = ⨆ z : ℂ, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) := by
  simp [fockNorm]

/-- Homogeneity of `fockNorm`. -/
theorem fockNorm_const_mul (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (c : ℂ) (f : ℂ → ℂ) :
    fockNorm φ μ p (fun z ↦ c * f z) = ‖c‖ₑ * fockNorm φ μ p f := by
  unfold fockNorm
  split_ifs with hp
  · rw [ENNReal.mul_iSup]
    congr 1; funext z
    rw [norm_mul, mul_assoc, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  · have : (fun z ↦ c * f z * (Real.exp (-φ z) : ℂ)) = c • fun z ↦ f z * (Real.exp (-φ z) : ℂ) := by
      funext z; simp [mul_assoc]
    rw [this, eLpNorm_const_smul]

/-- Triangle inequality for `fockNorm` (`1 ≤ p`; no measurability needed, since `eLpNorm` of a
non-measurable function is `∞`). -/
theorem fockNorm_add_le {φ : ℂ → ℝ} (μ : Measure ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p) (f g : ℂ → ℂ) :
    fockNorm φ μ p (fun z ↦ f z + g z) ≤ fockNorm φ μ p f + fockNorm φ μ p g := by
  unfold fockNorm
  split_ifs with hp'
  · refine iSup_le fun z ↦ ?_
    calc ENNReal.ofReal (‖f z + g z‖ * Real.exp (-φ z))
        ≤ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z) + ‖g z‖ * Real.exp (-φ z)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le
      _ = ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) + ENNReal.ofReal (‖g z‖ * Real.exp (-φ z)) :=
          ENNReal.ofReal_add (by positivity) (by positivity)
      _ ≤ _ := add_le_add (le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) z)
          (le_iSup (fun z ↦ ENNReal.ofReal (‖g z‖ * Real.exp (-φ z))) z)
  · have := eLpNorm_add_le (μ := sigmaMeasure μ) (f := fun z ↦ f z * (Real.exp (-φ z) : ℂ))
      (g := fun z ↦ g z * (Real.exp (-φ z) : ℂ)) hp
    convert this using 2
    funext z; simp [add_mul]

/-- For `p = ∞` the pointwise supremum in `fockNorm` is the essential supremum with respect to
`σ` (continuous `f`; `σ` has a positive continuous density). -/
theorem fockNorm_top_eq_eLpNorm {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {f : ℂ → ℂ} (hf : Continuous f) :
    fockNorm φ μ ∞ f = eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) ∞ (sigmaMeasure μ) := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have := hμ.isOpenPosMeasure_sigma
  set F : ℂ → ℂ := fun z ↦ f z * (Real.exp (-φ z) : ℂ) with hF
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hFc : Continuous F :=
    hf.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφc.neg))
  have hpt : ∀ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) = ‖F z‖ₑ := fun z ↦ by
    rw [← ofReal_norm, hF, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  simp only [fockNorm, ↓reduceIte, hpt]
  rw [eLpNorm_exponent_top hFc.aestronglyMeasurable, eLpNormEssSup]
  refine le_antisymm ?_ (essSup_le_of_ae_le _ (Eventually.of_forall fun z ↦
    le_iSup (fun z ↦ ‖F z‖ₑ) z))
  have hae := ENNReal.ae_le_essSup (μ := sigmaMeasure μ) (fun z ↦ ‖F z‖ₑ)
  have hd := Measure.dense_of_ae hae
  have huniv : {z | ‖F z‖ₑ ≤ essSup (fun z ↦ ‖F z‖ₑ) (sigmaMeasure μ)} = univ := by
    rw [← hd.closure_eq, (isClosed_le hFc.eNorm continuous_const).closure_eq]
  exact iSup_le fun z ↦ (huniv.symm ▸ mem_univ z : z ∈ _)

/-! ## Basic API of the norm `‖·‖_{ℓ^p_φ(Λ)}` -/

/-- `‖v|Λ‖_{ℓ^p_φ}` is monotone in the set. -/
theorem seqNorm_mono {φ : ℂ → ℝ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ} (h : Λ ⊆ Λ') (v : ℂ → ℂ) :
    seqNorm φ p Λ v ≤ seqNorm φ p Λ' v := by
  unfold seqNorm
  split_ifs with hp
  · exact biSup_mono h
  · exact ENNReal.rpow_le_rpow (tsum_mono_subtype
      (fun a ↦ ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ^ p.toReal) h) (by positivity)

/-- `(∑ i, a i)^e ≤ ∑ i, (a i)^e` for `0 < e ≤ 1`. -/
theorem rpow_sum_fin_le_sum_rpow {n : ℕ} (a : Fin n → ℝ≥0∞) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) :
    (∑ i, a i) ^ e ≤ ∑ i, a i ^ e := by
  induction n with
  | zero => simp [ENNReal.zero_rpow_of_pos he]
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact (ENNReal.rpow_add_le_add_rpow _ _ he.le he1).trans (add_le_add le_rfl (ih _))

/-- `‖v|Λ‖_{ℓ^p_φ}` is subadditive over finite unions (`p ≥ 1`). -/
theorem seqNorm_iUnion_le {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {n : ℕ} (Λs : Fin n → Set ℂ)
    (v : ℂ → ℂ) : seqNorm φ p (⋃ i, Λs i) v ≤ ∑ i, seqNorm φ p (Λs i) v := by
  unfold seqNorm
  split_ifs with htop
  · refine iSup₂_le fun a ha ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 ha
    calc ENNReal.ofReal (‖v a‖ * Real.exp (-φ a))
        ≤ ⨆ b ∈ Λs i, ENNReal.ofReal (‖v b‖ * Real.exp (-φ b)) :=
          le_iSup₂ (f := fun b (_ : b ∈ Λs i) ↦ ENNReal.ofReal (‖v b‖ * Real.exp (-φ b))) a hi
      _ ≤ ∑ j, ⨆ b ∈ Λs j, ENNReal.ofReal (‖v b‖ * Real.exp (-φ b)) :=
          Finset.single_le_sum (f := fun j ↦ ⨆ b ∈ Λs j, ENNReal.ofReal (‖v b‖ * Real.exp (-φ b)))
            (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  · have ht : 1 ≤ p.toReal := by
      rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono htop hp
    have he : 0 < 1 / p.toReal := by positivity
    have he1 : 1 / p.toReal ≤ 1 := by rw [div_le_one (by linarith)]; exact ht
    calc (∑' a : ↥(⋃ i, Λs i), ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ^ p.toReal) ^ (1 / p.toReal)
        ≤ (∑ i, ∑' a : Λs i, ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ^ p.toReal) ^
            (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (tsum_iUnion_le
            (fun a ↦ ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ^ p.toReal) Λs) he.le
      _ ≤ _ := rpow_sum_fin_le_sum_rpow _ he he1

/-- `‖v|Λ ∪ Λ'‖_{ℓ^p_φ} ≤ ‖v|Λ‖_{ℓ^p_φ} + ‖v|Λ'‖_{ℓ^p_φ}` (`1 ≤ p`). -/
theorem seqNorm_union_le {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (Λ Λ' : Set ℂ) (v : ℂ → ℂ) :
    seqNorm φ p (Λ ∪ Λ') v ≤ seqNorm φ p Λ v + seqNorm φ p Λ' v := by
  have h := seqNorm_iUnion_le (φ := φ) hp ![Λ, Λ'] v
  have hU : (⋃ i, ![Λ, Λ'] i) = Λ ∪ Λ' := by
    ext x; simp [Fin.exists_fin_two]
  rw [hU, Fin.sum_univ_two] at h
  simpa using h

/-- One term is bounded by the `ℓ^p_φ` norm (`p ≠ 0`). -/
theorem ofReal_le_seqNorm {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0) {Λ : Set ℂ} {a : ℂ} (ha : a ∈ Λ)
    (v : ℂ → ℂ) : ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ≤ seqNorm φ p Λ v := by
  unfold seqNorm
  split_ifs with htop
  · exact le_iSup₂ (f := fun b _ ↦ ENNReal.ofReal (‖v b‖ * Real.exp (-φ b))) a ha
  · have ht : 0 < p.toReal := ENNReal.toReal_pos hp htop
    calc ENNReal.ofReal (‖v a‖ * Real.exp (-φ a))
        = (ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ^ p.toReal) ^ (1 / p.toReal) := by
          rw [one_div, ENNReal.rpow_rpow_inv ht.ne']
      _ ≤ _ := ENNReal.rpow_le_rpow (le_tsum
          (f := fun b : Λ ↦ ENNReal.ofReal (‖v b‖ * Real.exp (-φ b)) ^ p.toReal) ⟨a, ha⟩)
          (by positivity)

theorem seqNorm_eq_zero_iff {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0) {Λ : Set ℂ} {v : ℂ → ℂ} :
    seqNorm φ p Λ v = 0 ↔ ∀ a ∈ Λ, v a = 0 := by
  have hx : ∀ a, ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) = 0 ↔ v a = 0 := fun a ↦ by
    rw [ENNReal.ofReal_eq_zero]
    constructor
    · intro h
      have : ‖v a‖ ≤ 0 := by
        by_contra h'
        exact absurd h (not_le.2 (mul_pos (not_le.1 h') (Real.exp_pos _)))
      exact norm_le_zero_iff.1 this
    · intro h; simp [h]
  unfold seqNorm
  split_ifs with htop
  · simp only [ENNReal.iSup_eq_zero, hx]
  · have ht : 0 < p.toReal := ENNReal.toReal_pos hp htop
    rw [ENNReal.rpow_eq_zero_iff]
    simp only [one_div, inv_pos, ht, and_true, inv_neg_iff, not_lt.2 ht.le, and_false, or_false]
    constructor
    · intro h a ha
      have := tsum_eq_zero_iff.1 h ⟨a, ha⟩
      rw [ENNReal.rpow_eq_zero_iff] at this
      simp only [ht, and_true, not_lt.2 ht.le, and_false, or_false] at this
      exact (hx a).1 this
    · intro h
      refine tsum_eq_zero_iff.2 fun a ↦ ?_
      rw [(hx a).2 (h a a.property), ENNReal.zero_rpow_of_pos ht]

/-- `seqNorm` only depends on the values on `Λ`. -/
theorem seqNorm_congr {φ : ℂ → ℝ} {p : ℝ≥0∞} {Λ : Set ℂ} {v w : ℂ → ℂ}
    (h : ∀ a ∈ Λ, v a = w a) : seqNorm φ p Λ v = seqNorm φ p Λ w := by
  unfold seqNorm
  split_ifs
  · exact iSup_congr fun a ↦ iSup_congr fun ha ↦ by rw [h a ha]
  · congr 1
    exact tsum_congr fun a ↦ by rw [h a a.property]

/-- Homogeneity of `seqNorm` (`p ≠ 0`). -/
theorem seqNorm_const_mul {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0) (Λ : Set ℂ) (c : ℂ) (v : ℂ → ℂ) :
    seqNorm φ p Λ (fun z ↦ c * v z) = ‖c‖ₑ * seqNorm φ p Λ v := by
  have hx : ∀ a, ENNReal.ofReal (‖c * v a‖ * Real.exp (-φ a)) =
      ‖c‖ₑ * ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) := fun a ↦ by
    rw [norm_mul, mul_assoc, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  unfold seqNorm
  split_ifs with htop
  · simp only [hx, ENNReal.mul_iSup]
  · have ht : 0 < p.toReal := ENNReal.toReal_pos hp htop
    simp only [hx]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ ht.le]
    rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
      ENNReal.rpow_rpow_inv ht.ne']

/-! ## Inclusions `F^p_φ ⊆ F^q_φ` -/

/-- Pointwise bound in `F^p_φ`: `|f(z)| e^{-φ(z)} ≤ C ‖f‖_{F^p_φ}` (from Lemma 19(a), `r = 1`). -/
theorem norm_le_fockNorm (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z : ℂ,
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C * fockNorm φ μ p f := by
  obtain ⟨C, hC, h⟩ := lemma19a Cd 1 one_pos
  refine ⟨max C 1, by positivity, fun φ μ hφ hd p hp f hf z ↦ ?_⟩
  unfold fockNorm
  split_ifs with htop
  · calc ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))
        ≤ ⨆ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) :=
          le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) z
      _ ≤ _ := le_mul_of_one_le_left' (by simp)
  · calc ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))
        ≤ ENNReal.ofReal C * eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ z 1)) := h φ μ hφ hd p hp f z hf.differentiableOn
      _ ≤ _ := by
          gcongr
          · exact le_max_left _ _
          · exact Measure.restrict_le_self

/-- `F^p_φ ⊆ F^∞_φ` with `‖f‖_∞ ≤ C ‖f‖_p`. -/
theorem fockNorm_top_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : ℂ → ℂ, Differentiable ℂ f →
        fockNorm φ μ ∞ f ≤ ENNReal.ofReal C * fockNorm φ μ p f := by
  obtain ⟨C, hC, h⟩ := norm_le_fockNorm Cd
  refine ⟨C, hC, fun φ μ hφ hd p hp f hf ↦ ?_⟩
  simp only [fockNorm, ↓reduceIte]
  exact iSup_le fun z ↦ by simpa [fockNorm] using h φ μ hφ hd p hp f hf z

/-- `F^p_φ ⊆ F^q_φ` for `1 ≤ p ≤ q ≤ ∞`, with `‖f‖_q ≤ C ‖f‖_p` (`C` independent of `p, q`). -/
theorem fockNorm_le_of_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p q : ℝ≥0∞, 1 ≤ p → p ≤ q → ∀ f : ℂ → ℂ, Differentiable ℂ f →
        fockNorm φ μ q f ≤ ENNReal.ofReal C * fockNorm φ μ p f := by
  obtain ⟨C₀, hC₀, h⟩ := norm_le_fockNorm Cd
  set C := max C₀ 1
  have hC1 : 1 ≤ C := le_max_right _ _
  refine ⟨C, by positivity, fun φ μ hφ hd p q hp hpq f hf ↦ ?_⟩
  set X := fockNorm φ μ p f with hX
  have hpt : ∀ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C * X := fun z ↦
    (h φ μ hφ hd p hp f hf z).trans (by gcongr; exact le_max_left _ _)
  rcases eq_or_ne q ∞ with rfl | hq
  · simp only [fockNorm, ↓reduceIte]
    exact iSup_le hpt
  rcases eq_or_ne X ∞ with hXt | hXt
  · rw [hXt, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']; exact le_top
  have hp' : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hq0 : q ≠ 0 := (lt_of_lt_of_le (lt_of_lt_of_le one_pos hp) hpq).ne'
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  set F : ℂ → ℂ := fun z ↦ f z * (Real.exp (-φ z) : ℂ) with hF
  have hFm : AEStronglyMeasurable F (sigmaMeasure μ) :=
    (hf.continuous.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp hφc.neg))).aestronglyMeasurable
  have hFz : ∀ z, ‖F z‖ₑ = ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) := fun z ↦ by
    rw [← ofReal_norm, hF, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  set t := p.toReal with ht
  set u := q.toReal
  have ht1 : 1 ≤ t := by rw [ht, ← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp' hp
  have htu : t ≤ u := ENNReal.toReal_mono hq hpq
  have hX' : X = (∫⁻ z, ‖F z‖ₑ ^ t ∂(sigmaMeasure μ)) ^ (1 / t) := by
    rw [hX, fockNorm_of_ne_top hp', eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hFm]
  have hXt' : X ^ t = ∫⁻ z, ‖F z‖ₑ ^ t ∂(sigmaMeasure μ) := by
    rw [hX', ← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
  rw [show fockNorm φ μ q f = (∫⁻ z, ‖F z‖ₑ ^ u ∂(sigmaMeasure μ)) ^ (1 / u) by
    rw [fockNorm_of_ne_top hq, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hFm]]
  have hint : ∫⁻ z, ‖F z‖ₑ ^ u ∂(sigmaMeasure μ) ≤
      (ENNReal.ofReal C * X) ^ (u - t) * X ^ t := by
    rw [hXt', ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXt))]
    refine lintegral_mono fun z ↦ ?_
    have hsplit : ‖F z‖ₑ ^ u = ‖F z‖ₑ ^ (u - t) * ‖F z‖ₑ ^ t := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by linarith), sub_add_cancel]
    rw [hsplit]
    gcongr
    rw [hFz]; exact hpt z
  have hu0 : 0 < u := by linarith
  calc (∫⁻ z, ‖F z‖ₑ ^ u ∂(sigmaMeasure μ)) ^ (1 / u)
      ≤ ((ENNReal.ofReal C * X) ^ (u - t) * X ^ t) ^ (1 / u) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ENNReal.ofReal C ^ ((u - t) / u) * X := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.2 htu), mul_assoc,
          ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 htu) (by linarith), sub_add_cancel,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          mul_one_div_cancel hu0.ne', ENNReal.rpow_one, mul_one_div]
    _ ≤ ENNReal.ofReal C * X := by
        gcongr
        calc ENNReal.ofReal C ^ ((u - t) / u) ≤ ENNReal.ofReal C ^ (1 : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_le (by simpa using hC1)
                (by rw [div_le_one hu0]; linarith)
          _ = ENNReal.ofReal C := ENNReal.rpow_one _

theorem MemFock.of_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) {f : ℂ → ℂ} (hf : MemFock φ μ p f) : MemFock φ μ q f := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨C, -, h⟩ := fockNorm_le_of_le Cd
  exact ⟨hf.1, (h φ μ hφ hd p q hp hpq f hf.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

/-- An entire function dominated by a function of `F^p_φ` outside a disc is in `F^p_φ`
(every `p`). -/
theorem MemFock.of_norm_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞}
    {f g : ℂ → ℂ} (hf : MemFock φ μ p f) (hg : Differentiable ℂ g) {R C : ℝ}
    (hle : ∀ z, R ≤ ‖z‖ → ‖g z‖ ≤ C * ‖f z‖) : MemFock φ μ p g := by
  refine ⟨hg, ?_⟩
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have he : Continuous fun z ↦ ((Real.exp (-φ z) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφc.neg)
  set F : ℂ → ℂ := fun z ↦ f z * (Real.exp (-φ z) : ℂ) with hF
  set G : ℂ → ℂ := fun z ↦ g z * (Real.exp (-φ z) : ℂ) with hG
  have hGc : Continuous G := hg.continuous.mul he
  set D := closedBall (0 : ℂ) R with hD
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hGc.continuousOn
  set M' := max M 0
  have hpt : ∀ z, ‖G z‖ ≤ D.indicator (fun _ ↦ M') z + |C| * ‖F z‖ := by
    intro z
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]
      have h1 := hM z hz
      have h2 : 0 ≤ |C| * ‖F z‖ := by positivity
      linarith [le_max_left M 0]
    · rw [indicator_of_notMem hz, zero_add]
      have hR : R ≤ ‖z‖ := by
        rw [hD, mem_closedBall, dist_zero_right, not_le] at hz; exact hz.le
      have h1 := hle z hR
      simp only [hG, hF, norm_mul]
      have h2 : C * ‖f z‖ ≤ |C| * ‖f z‖ := by
        gcongr; exact le_abs_self C
      calc ‖g z‖ * ‖((Real.exp (-φ z) : ℝ) : ℂ)‖
          ≤ (|C| * ‖f z‖) * ‖((Real.exp (-φ z) : ℝ) : ℂ)‖ := by gcongr; linarith
        _ = |C| * (‖f z‖ * ‖((Real.exp (-φ z) : ℝ) : ℂ)‖) := by ring
  rcases eq_or_ne p ∞ with rfl | hpt'
  · have hf2 := hf.2
    rw [fockNorm_top] at hf2 ⊢
    have hbd : ∀ z, ENNReal.ofReal (‖g z‖ * Real.exp (-φ z)) ≤
        ENNReal.ofReal M' + ENNReal.ofReal |C| * ⨆ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) := by
      intro z
      have h1 : ‖g z‖ * Real.exp (-φ z) ≤ M' + |C| * (‖f z‖ * Real.exp (-φ z)) := by
        have := hpt z
        simp only [hG, hF, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)] at this
        refine this.trans ?_
        gcongr
        by_cases hz : z ∈ D
        · rw [indicator_of_mem hz]
        · rw [indicator_of_notMem hz]; exact le_max_right _ _
      calc ENNReal.ofReal (‖g z‖ * Real.exp (-φ z))
          ≤ ENNReal.ofReal (M' + |C| * (‖f z‖ * Real.exp (-φ z))) := ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal M' + ENNReal.ofReal |C| *
              ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) := by
            rw [ENNReal.ofReal_add (le_max_right _ _) (by positivity),
              ENNReal.ofReal_mul (abs_nonneg _)]
        _ ≤ _ := by gcongr; exact le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) z
    exact (iSup_le hbd).trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf2⟩)
  · have hf2 := hf.2
    rw [fockNorm_of_ne_top hpt'] at hf2 ⊢
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [eLpNorm_exponent_zero hGc.aestronglyMeasurable]
      exact ENNReal.zero_lt_top
    have hfL : MemLp F p (sigmaMeasure μ) := (memLp_iff_eLpNorm_of_ne_zero hp0).2 hf2
    have hσD : sigmaMeasure μ D ≠ ∞ :=
      (lt_of_le_of_lt (measure_mono ((closedBall_subset_closedBall (le_abs_self R)).trans
        (closedBall_subset_ball (lt_add_one |R|))))
        (hμ.sigmaMeasure_ball_lt_top 0 (|R| + 1))).ne
    have hI : MemLp (D.indicator fun _ ↦ M') p (sigmaMeasure μ) :=
      memLp_indicator_const p measurableSet_closedBall.nullMeasurableSet M' (Or.inr hσD)
    have hsum : MemLp (D.indicator (fun _ ↦ M') + fun z ↦ |C| * ‖F z‖) p (sigmaMeasure μ) :=
      hI.add (hfL.norm.const_mul |C|)
    exact (hsum.mono' hGc.aestronglyMeasurable (Eventually.of_forall fun z ↦ by
      simpa using hpt z)).eLpNorm_lt_top

/-! ## Bessel inequality for separated sequences -/

/-- **Local Bessel inequality** (Proposition 28): for `Λ` `ρ`-separated with constant `δ` and `f`
holomorphic on a set `U`, the points `a ∈ Λ` with `D^{δ/2}(a) ⊆ U` satisfy
`‖f|_{Λ_U}‖_{ℓ^p_φ} ≤ C ‖f e^{-φ}‖_{L^p(σ|U)}`, `C = C(Cd, δ)` (`bessel` is `U = ℂ`).
`U` need not be open or measurable. -/
theorem bessel_local (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ U : Set ℂ,
        ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
          seqNorm φ p {a ∈ Λ | rhoBall μ a (δ / 2) ⊆ U} f ≤
            ENNReal.ofReal C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p
              ((sigmaMeasure μ).restrict U) := by
  obtain ⟨C₀, hC₀, h19⟩ := lemma19a Cd (δ / 2) (by positivity)
  refine ⟨C₀, hC₀, fun φ μ hφ hd Λ hΛ p hp U f hf ↦ ?_⟩
  set F : ℂ → ℂ := fun z ↦ f z * (Real.exp (-φ z) : ℂ)
  set ΛU := {a ∈ Λ | rhoBall μ a (δ / 2) ⊆ U}
  have hpt : ∀ a ∈ ΛU, ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ≤
      ENNReal.ofReal C₀ * eLpNorm F p ((sigmaMeasure μ).restrict (rhoBall μ a (δ / 2))) :=
    fun a ha ↦ h19 φ μ hφ hd p hp f a (hf.mono ha.2)
  unfold seqNorm
  split_ifs with htop
  · refine iSup₂_le fun a ha ↦ (hpt a ha).trans ?_
    gcongr
    exact ha.2
  · set t := p.toReal
    have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
    have ht0 : 0 < t := ENNReal.toReal_pos hp0 htop
    by_cases hFm : AEStronglyMeasurable F ((sigmaMeasure μ).restrict U)
    swap
    · rw [eLpNorm_of_not_aestronglyMeasurable hFm, ENNReal.mul_top (by simp [hC₀])]
      exact le_top
    have hterm : ∀ a ∈ ΛU, ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ^ t ≤
        ENNReal.ofReal C₀ ^ t * ∫⁻ z in rhoBall μ a (δ / 2), ‖F z‖ₑ ^ t ∂(sigmaMeasure μ) := by
      intro a ha
      have hm : AEStronglyMeasurable F ((sigmaMeasure μ).restrict (rhoBall μ a (δ / 2))) :=
        hFm.mono_measure (Measure.restrict_mono ha.2 le_rfl)
      have h1 := hpt a ha
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 htop hm] at h1
      calc ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ^ t
          ≤ (ENNReal.ofReal C₀ * (∫⁻ z in rhoBall μ a (δ / 2), ‖F z‖ₑ ^ t ∂(sigmaMeasure μ)) ^
              (1 / t)) ^ t := ENNReal.rpow_le_rpow h1 ht0.le
        _ = _ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ ht0.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel ht0.ne', ENNReal.rpow_one]
    have hsum : ∑' a : ΛU, ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ^ t ≤
        ENNReal.ofReal C₀ ^ t * ∫⁻ z in U, ‖F z‖ₑ ^ t ∂(sigmaMeasure μ) := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun S ↦ ?_
      calc ∑ a ∈ S, ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ^ t
          ≤ ∑ a ∈ S, ENNReal.ofReal C₀ ^ t *
              ∫⁻ z in rhoBall μ a (δ / 2), ‖F z‖ₑ ^ t ∂(sigmaMeasure μ) :=
            Finset.sum_le_sum fun a _ ↦ hterm a a.property
        _ = ENNReal.ofReal C₀ ^ t * ∫⁻ z in ⋃ a ∈ S, rhoBall μ (a : ℂ) (δ / 2),
              ‖F z‖ₑ ^ t ∂(sigmaMeasure μ) := by
            rw [lintegral_biUnion_finset (t := fun a : ↥ΛU ↦ rhoBall μ (a : ℂ) (δ / 2))
              (fun (a : ↥ΛU) _ (b : ↥ΛU) _ hab ↦ hΛ.pairwiseDisjoint a.property.1 b.property.1
              (Subtype.coe_injective.ne hab)) (fun _ _ ↦ measurableSet_ball), Finset.mul_sum]
        _ ≤ _ := by
            gcongr
            exact iUnion₂_subset fun a _ ↦ a.property.2
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 htop hFm]
    calc (∑' a : ΛU, ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ^ t) ^ (1 / t)
        ≤ (ENNReal.ofReal C₀ ^ t * ∫⁻ z in U, ‖F z‖ₑ ^ t ∂(sigmaMeasure μ)) ^ (1 / t) :=
          ENNReal.rpow_le_rpow hsum (by positivity)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel ht0.ne', ENNReal.rpow_one]

/-- **Bessel inequality**: for `Λ` `ρ`-separated with constant `δ`,
`‖f|Λ‖_{ℓ^p_φ(Λ)} ≤ C ‖f‖_{F^p_φ}`, `C = C(Cd, δ)`, for every `p ∈ [1, ∞]`. -/
theorem bessel (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ → ∀ p : ℝ≥0∞, 1 ≤ p →
        ∀ f : ℂ → ℂ, Differentiable ℂ f → seqNorm φ p Λ f ≤ ENNReal.ofReal C * fockNorm φ μ p f :=
            by
  obtain ⟨C, hC, h⟩ := bessel_local Cd δ hδ
  refine ⟨C, hC, fun φ μ hφ hd Λ hΛ p hp f hf ↦ ?_⟩
  have h1 := h φ μ hφ hd Λ hΛ p hp univ f hf.differentiableOn
  have hset : {a ∈ Λ | rhoBall μ a (δ / 2) ⊆ univ} = Λ := by simp
  rw [hset, Measure.restrict_univ] at h1
  refine h1.trans ?_
  rcases eq_or_ne p ∞ with rfl | hpt
  · rw [fockNorm_top_eq_eLpNorm hφ hf.continuous]
  · rw [fockNorm_of_ne_top hpt]

/-- **Bessel (Carleson) inequality, per weight** (form used by M14, M16, M19). -/
theorem bessel_inequality {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) :
    ∃ B : ℝ≥0, ∀ f : ℂ → ℂ, MemFock φ μ p f → seqNorm φ p Λ f ≤ B * fockNorm φ μ p f := by
  obtain ⟨δ, hδ, hΛ⟩ := (isRhoSeparated_iff μ Λ).1 hsep
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨C, -, h⟩ := bessel Cd δ hδ
  exact ⟨C.toNNReal, fun f hf ↦ h φ μ hφ hd Λ hΛ p hp f hf.1⟩

/-- For `0 < p < ∞`: `‖h‖_{F^p_ψ(ν)} = (∫ (|h| e^{-ψ})^p ρ_ν⁻² dm)^{1/p}` (measurable data;
no hypothesis on `ν`). -/
theorem fockNorm_eq_lintegral {ψ : ℂ → ℝ} {ν : Measure ℂ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞)
    {h : ℂ → ℂ} (hm : Measurable fun z ↦ h z * (Real.exp (-ψ z) : ℂ)) :
    fockNorm ψ ν p h = (∫⁻ z, ENNReal.ofReal ((‖h z‖ * Real.exp (-ψ z)) ^ p.toReal *
      (massRadius ν z ^ 2)⁻¹)) ^ (1 / p.toReal) := by
  rw [fockNorm_of_ne_top hpt,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm.aestronglyMeasurable,
    sigmaMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_sigmaDensity ν)
      (hm.eNorm.pow_const _)]
  congr 1
  refine lintegral_congr fun z ↦ ?_
  simp only [Pi.mul_apply]
  rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]

end MMO
