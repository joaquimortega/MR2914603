/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Classical.Sigma
public import FockTraces.Main
public import FockTraces.Multiplier
import MarcoMassanedaOrtega.Examples
import MarcoMassanedaOrtega.Fock

/-!
# The classical space (Theorem 2)

Theorem 2, for the square lattice `Λ = √(π/2) (ℤ + iℤ)` with its Weierstrass `σ`-function, and for
the zeros of the functions `τ` with similar growth.  It follows from Theorems 9–13 with
`φ(z) = |z|²`, for which `ρ` is constant.

## Implementation notes

* The value of `ρ` is not computed: it is `ρ(0)` by the translation invariance of the area, and it
  is positive.  All the constants of the proofs are expressed through it.
* The equivalence of `IsSigmaType` with `IsMultiplier` uses the Euclidean forms
  `isMultiplier_of_bounds` and `IsMultiplier.exists_bounds`, so `d_φ` does not appear.
* Theorem 2 for `1 < p < ∞` is Theorem 11(i) for `p < 2`, Theorem 9 for `p = 2` and Theorem 12(i),
  with `t = 3/4`, for `p > 2`.
* The `σ`-function is treated in `FockTraces.Classical.Sigma`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-! ### The weight `|z|²` -/

/-- `ρ₀`, the value of `ρ` for the measure `4 dm`. -/
private def rho₀ : ℝ := massRadius ((4 : ℝ≥0∞) • (volume : Measure ℂ)) 0

private theorem isDoublingWeight_norm_sq :
    IsDoublingWeight (fun z : ℂ ↦ ‖z‖ ^ 2) ((4 : ℝ≥0∞) • volume) := by
  have h := isDoublingWeight_rpow (β := 2) two_pos
  have hμ : (densityMeasure fun z : ℂ ↦ (2 : ℝ) ^ 2 * ‖z‖ ^ ((2 : ℝ) - 2)) =
      (4 : ℝ≥0∞) • volume := by
    have e : (fun z : ℂ ↦ ENNReal.ofReal ((2 : ℝ) ^ 2 * ‖z‖ ^ ((2 : ℝ) - 2))) =
        fun _ ↦ (4 : ℝ≥0∞) := by
      funext z
      rw [sub_self, Real.rpow_zero, mul_one]
      norm_num
    rw [densityMeasure, e, withDensity_const]
  rw [hμ] at h
  simpa only [Real.rpow_two] using h

/-- `ρ` is constant. -/
private theorem massRadius_eq (z : ℂ) : massRadius ((4 : ℝ≥0∞) • volume) z = rho₀ := by
  unfold rho₀ massRadius
  simp only [smul_apply, Measure.addHaar_ball_center]

private theorem rho₀_pos : 0 < rho₀ := by
  obtain ⟨Cd, hμ⟩ := isDoublingWeight_norm_sq.exists_isDoublingMeasure
  exact hμ.massRadius_pos 0

private theorem isLemma3Exponent_classical :
    IsLemma3Exponent ((4 : ℝ≥0∞) • volume) (3 / 4) := by
  refine ⟨by norm_num, by norm_num, 1, fun z ζ h ↦ ?_⟩
  rw [mem_ball, not_lt, dist_comm, massRadius_eq] at h
  rw [massRadius_eq, massRadius_eq, div_self rho₀_pos.ne', one_mul]
  exact Real.one_le_rpow ((one_le_div rho₀_pos).2 h) (by norm_num)

private theorem isMuckenhoupt_classical {p : ℝ} (hp : 1 < p) :
    IsMuckenhoupt p fun z ↦ massRadius ((4 : ℝ≥0∞) • volume) z ^ (p - 2) := by
  have h0 := rho₀_pos
  refine isMuckenhoupt_of_bounds (A := rho₀ + rho₀⁻¹) (by positivity) (fun z ↦ ?_) hp
  rw [massRadius_eq]
  refine ⟨?_, le_add_of_nonneg_right (inv_nonneg.2 h0.le)⟩
  exact inv_le_of_inv_le₀ h0 (le_add_of_nonneg_left h0.le)

/-! ### The spaces and the conditions for `|z|²` -/

private theorem sigmaMeasure_eq :
    sigmaMeasure ((4 : ℝ≥0∞) • volume) = ENNReal.ofReal (rho₀ ^ 2)⁻¹ • volume := by
  simp only [sigmaMeasure, massRadius_eq, withDensity_const]

private theorem memBargmann_iff {p : ℝ} (hp : 1 ≤ p) (f : ℂ → ℂ) :
    MemBargmann p f ↔
      MemFock (fun z ↦ ‖z‖ ^ 2) ((4 : ℝ≥0∞) • volume) (ENNReal.ofReal p) f := by
  refine and_congr_right fun hf ↦ ?_
  have hp0 : 0 < p := by linarith
  have h0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hm : AEStronglyMeasurable (fun z ↦ f z * (Real.exp (-‖z‖ ^ 2) : ℂ))
      (ENNReal.ofReal (rho₀ ^ 2)⁻¹ • volume) := by
    have hfc := hf.continuous
    exact Continuous.aestronglyMeasurable (by fun_prop)
  have e : ∀ z : ℂ, ‖f z * (Real.exp (-‖z‖ ^ 2) : ℂ)‖ₑ ^ p =
      ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-(p * ‖z‖ ^ 2))) := by
    intro z
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  have hk : ENNReal.ofReal (rho₀ ^ 2)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.2 (inv_pos.2 (pow_pos rho₀_pos 2))).ne'
  rw [fockNorm_of_ne_top ENNReal.ofReal_ne_top, sigmaMeasure_eq,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top h0 ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp0.le, lintegral_smul_measure, smul_eq_mul]
  simp only [e]
  refine ⟨fun h ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top h, fun h ↦ ?_⟩
  exact ENNReal.lt_top_of_mul_ne_top_right h.ne hk

private theorem iSup_ofReal_lt_top_iff {ι : Type*} (f : ι → ℝ) :
    ⨆ i, ENNReal.ofReal (f i) < ∞ ↔ ∃ M : ℝ, ∀ i, f i ≤ M := by
  constructor
  · intro h
    refine ⟨(⨆ i, ENNReal.ofReal (f i)).toReal, fun i ↦ ?_⟩
    exact (ENNReal.ofReal_le_iff_le_toReal h.ne).1 (le_iSup (fun i ↦ ENNReal.ofReal (f i)) i)
  · rintro ⟨M, hM⟩
    exact (iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (hM i)).trans_lt ENNReal.ofReal_lt_top

private theorem memBargmannTop_iff (f : ℂ → ℂ) :
    MemBargmannTop f ↔ MemFock (fun z ↦ ‖z‖ ^ 2) ((4 : ℝ≥0∞) • volume) ∞ f := by
  refine and_congr_right fun _ ↦ ?_
  rw [fockNorm_top, iSup_ofReal_lt_top_iff]

private theorem seqNorm_norm_sq_lt_top_iff {p : ℝ} (hp : 0 < p) (Λ : Set ℂ) (c : ℂ → ℂ) :
    seqNorm (fun z ↦ ‖z‖ ^ 2) (ENNReal.ofReal p) Λ c < ∞ ↔
      Summable fun l : Λ ↦ ‖c l‖ ^ p * Real.exp (-(p * ‖(l : ℂ)‖ ^ 2)) := by
  have e : ∀ z : ℂ, ENNReal.ofReal (‖c z‖ * Real.exp (-‖z‖ ^ 2)) ^ p =
      ENNReal.ofReal (‖c z‖ ^ p * Real.exp (-(p * ‖z‖ ^ 2))) := by
    intro z
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
      Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  rw [seqNorm, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le,
    ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hp)]
  simp only [e]
  exact tsum_ofReal_lt_top_iff fun l : Λ ↦ by positivity

private theorem seqNorm_norm_sq_top_lt_top_iff (Λ : Set ℂ) (c : ℂ → ℂ) :
    seqNorm (fun z ↦ ‖z‖ ^ 2) ∞ Λ c < ∞ ↔
      ∃ M : ℝ, ∀ l ∈ Λ, ‖c l‖ * Real.exp (-‖l‖ ^ 2) ≤ M := by
  rw [seqNorm, ite_eq_left rfl, iSup_subtype', iSup_ofReal_lt_top_iff]
  simp only [Subtype.forall]

private theorem transformSummable_one_iff_classical {g : ℂ → ℂ} {Λ : Set ℂ} {p : ℝ}
    {c : ℂ → ℂ} :
    TransformSummable ((4 : ℝ≥0∞) • volume) g Λ p c 1 ↔
      ∃ S : ℂ → ℂ, HasTransform g Λ c 1 S ∧ Summable fun b : Λ ↦ ‖S b‖ ^ p := by
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ ?_
  simp only [Nat.sub_self, pow_zero, one_mul]
  exact tsum_ofReal_lt_top_iff fun b : Λ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-! ### Theorem 2 -/

/-- `Z(σ) = √(π/2) (ℤ + iℤ)`, and `|σ(z)| ≃ e^{|z|²} d(z, Λ)`. -/
theorem isSigmaType_sigma : IsSigmaType sigma ∧ zeroSet sigma = squareLattice :=
  ⟨isSigmaType_sigma_square, zeroSet_sigma⟩

/-- The functions `τ` are the multipliers of `φ(z) = |z|²`, for which `Δφ = 4 dm`. -/
theorem isSigmaType_iff_isMultiplier {τ : ℂ → ℂ} :
    IsSigmaType τ ↔ IsMultiplier (fun z ↦ ‖z‖ ^ 2) ((4 : ℝ≥0∞) • volume) τ := by
  have h0 := rho₀_pos
  constructor
  · intro h
    obtain ⟨δ, hδ, hsep⟩ := h.separated
    obtain ⟨R, hR⟩ := h.dense
    obtain ⟨C, hC, hgr⟩ := h.growth
    refine isMultiplier_of_bounds isDoublingWeight_norm_sq h.differentiable
      ⟨δ / rho₀, div_pos hδ h0, fun a ha b hb hab ↦ ?_⟩ ⟨R / rho₀, fun z ↦ ?_⟩
      ⟨C * (rho₀ + rho₀⁻¹), by positivity, fun z ↦ ?_⟩
    · rw [massRadius_eq, massRadius_eq, max_self, div_mul_cancel₀ _ h0.ne']
      exact hsep a ha b hb hab
    · obtain ⟨l, hl, hzl⟩ := hR z
      exact ⟨l, hl, by rwa [massRadius_eq, div_mul_cancel₀ _ h0.ne']⟩
    · rw [massRadius_eq]
      have hE : 0 ≤ Real.exp (‖z‖ ^ 2) * infDist z (zeroSet τ) :=
        mul_nonneg (Real.exp_pos _).le infDist_nonneg
      rw [mul_div_assoc']
      set E := Real.exp (‖z‖ ^ 2) * infDist z (zeroSet τ)
      have h1 : (C * (rho₀ + rho₀⁻¹))⁻¹ * (E / rho₀) ≤ C⁻¹ * E := by
        have e : (C * (rho₀ + rho₀⁻¹))⁻¹ * (E / rho₀) = (C * (rho₀ ^ 2 + 1))⁻¹ * E := by
          field_simp
        rw [e]
        gcongr
        exact le_mul_of_one_le_right hC.le (le_add_of_nonneg_left (sq_nonneg _))
      have h2 : C * E ≤ C * (rho₀ + rho₀⁻¹) * (E / rho₀) := by
        have e : C * (rho₀ + rho₀⁻¹) * (E / rho₀) = C * E + C * E / rho₀ ^ 2 := by
          field_simp
        rw [e]
        exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hC.le hE) (sq_nonneg _))
      exact ⟨h1.trans (hgr z).1, (hgr z).2.trans h2⟩
  · intro h
    obtain ⟨C, R, δ, hb⟩ := h.exists_bounds isDoublingWeight_norm_sq
    have hC : 0 < C := one_pos.trans_le hb.one_le
    refine ⟨h.differentiable, ⟨δ * rho₀, mul_pos hb.δ_pos h0, fun a ha b hb' hab ↦ ?_⟩,
      ⟨R * rho₀, fun z ↦ ?_⟩, ⟨C * (rho₀ + rho₀⁻¹), by positivity, fun z ↦ ?_⟩⟩
    · have := hb.separated a ha b hb' hab
      rwa [massRadius_eq, massRadius_eq, max_self] at this
    · obtain ⟨l, hl, hzl⟩ := hb.dense z
      exact ⟨l, hl, by rwa [massRadius_eq] at hzl⟩
    · have h1 := hb.le_norm z
      have h2 := hb.norm_le z
      rw [massRadius_eq, mul_div_assoc'] at h1 h2
      have hE : 0 ≤ Real.exp (‖z‖ ^ 2) * infDist z (zeroSet τ) :=
        mul_nonneg (Real.exp_pos _).le infDist_nonneg
      set E := Real.exp (‖z‖ ^ 2) * infDist z (zeroSet τ)
      have h3 : (C * (rho₀ + rho₀⁻¹))⁻¹ * E ≤ C⁻¹ * (E / rho₀) := by
        have e : C⁻¹ * (E / rho₀) = (C * rho₀)⁻¹ * E := by
          field_simp
        rw [e]
        gcongr
        exact le_add_of_nonneg_right (inv_nonneg.2 h0.le)
      have h4 : C * (E / rho₀) ≤ C * (rho₀ + rho₀⁻¹) * E := by
        have e : C * (rho₀ + rho₀⁻¹) * E = C * (E / rho₀) + C * rho₀ * E := by
          field_simp
          ring
        rw [e]
        exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hC.le h0.le) hE)
      exact ⟨h3.trans h1, h2.trans h4⟩

/-- There are many functions `τ`: one of the zeros can be prescribed. -/
theorem exists_isSigmaType (z₀ : ℂ) : ∃ τ : ℂ → ℂ, IsSigmaType τ ∧ τ z₀ = 0 := by
  obtain ⟨τ, hτ, h0⟩ := theorem7 isDoublingWeight_norm_sq z₀
  exact ⟨τ, isSigmaType_iff_isMultiplier.2 hτ, h0⟩

/-- **Theorem 2**, `p = 1`, for the functions `τ`. -/
theorem theorem2_tau_one {τ : ℂ → ℂ} (hτ : IsSigmaType τ) (c : ℂ → ℂ) :
    (∃ f, MemBargmann 1 f ∧ ∀ l ∈ zeroSet τ, f l = c l) ↔
      Summable (fun l : zeroSet τ ↦ ‖c l‖ * Real.exp (-‖(l : ℂ)‖ ^ 2)) ∧
      Summable (fun b : zeroSet τ ↦
        ‖∑' l : ↥(zeroSet τ \ {(b : ℂ)}), c l / (deriv τ l * ((l : ℂ) - b))‖) ∧
      Summable (fun b : zeroSet τ ↦
        ‖∑' l : ↥(zeroSet τ \ {(b : ℂ)}), c l / (deriv τ l * ((l : ℂ) - b) ^ 2)‖) := by
  have h := theorem10 isDoublingWeight_norm_sq (isSigmaType_iff_isMultiplier.1 hτ) c
  have e : ∀ f, MemBargmann 1 f ↔
      MemFock (fun z ↦ ‖z‖ ^ 2) ((4 : ℝ≥0∞) • volume) 1 f := fun f ↦ by
    rw [memBargmann_iff le_rfl, ENNReal.ofReal_one]
  have ha := seqNorm_norm_sq_lt_top_iff one_pos (zeroSet τ) c
  rw [ENNReal.ofReal_one] at ha
  simp only [Real.rpow_one, one_mul] at ha
  simp only [e]
  rw [h, ha]
  simp only [massRadius_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg rho₀_pos.le,
    summable_mul_left_iff rho₀_pos.ne']

/-- **Theorem 2**, `1 < p < ∞`, for the functions `τ`. -/
theorem theorem2_tau_rpow {τ : ℂ → ℂ} (hτ : IsSigmaType τ) {p : ℝ} (hp : 1 < p) (c : ℂ → ℂ) :
    (∃ f, MemBargmann p f ∧ ∀ l ∈ zeroSet τ, f l = c l) ↔
      Summable (fun l : zeroSet τ ↦ ‖c l‖ ^ p * Real.exp (-(p * ‖(l : ℂ)‖ ^ 2))) ∧
      ∃ S : ℂ → ℂ, HasTransform τ (zeroSet τ) c 1 S ∧
        Summable fun b : zeroSet τ ↦ ‖S b‖ ^ p := by
  have hg := isSigmaType_iff_isMultiplier.1 hτ
  have hφ := isDoublingWeight_norm_sq
  have key : (∃ f, MemFock (fun z ↦ ‖z‖ ^ 2) ((4 : ℝ≥0∞) • volume) (ENNReal.ofReal p) f ∧
        ∀ l ∈ zeroSet τ, f l = c l) ↔
      seqNorm (fun z ↦ ‖z‖ ^ 2) (ENNReal.ofReal p) (zeroSet τ) c < ∞ ∧
        TransformSummable ((4 : ℝ≥0∞) • volume) τ (zeroSet τ) p c 1 := by
    have hA := isMuckenhoupt_classical hp
    rcases lt_trichotomy p 2 with hp2 | rfl | hp2
    · exact theorem11_i hφ hg hp hp2 hA c
    · rw [ENNReal.ofReal_ofNat]
      exact theorem9 hφ hg c
    · exact theorem12_i hφ hg hp2 isLemma3Exponent_classical (by norm_num) hA c
  simp only [memBargmann_iff hp.le]
  rw [key, seqNorm_norm_sq_lt_top_iff (one_pos.trans hp), transformSummable_one_iff_classical]

/-- **Theorem 2**, `p = ∞`, for the functions `τ`.  The conditions contain `c₀` and `τ'(0)`, so
`τ(0) = 0` is assumed. -/
theorem theorem2_tau_top {τ : ℂ → ℂ} (hτ : IsSigmaType τ) (h0 : τ 0 = 0) (c : ℂ → ℂ) :
    (∃ f, MemBargmannTop f ∧ ∀ l ∈ zeroSet τ, f l = c l) ↔
      (∃ M : ℝ, ∀ l ∈ zeroSet τ, ‖c l‖ * Real.exp (-‖l‖ ^ 2) ≤ M) ∧
      RegularizedBounded τ (zeroSet τ) c ∧
      ∃ S : ℂ → ℂ, HasTransform τ (zeroSet τ) c 2 S ∧ ∃ M : ℝ, ∀ b ∈ zeroSet τ, ‖S b‖ ≤ M := by
  have h := theorem13 isDoublingWeight_norm_sq (isSigmaType_iff_isMultiplier.1 hτ) h0
    isLemma3Exponent_classical c
  simp only [memBargmannTop_iff]
  rw [h, seqNorm_norm_sq_top_lt_top_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hρ := rho₀_pos
  constructor
  · rintro ⟨N, hN, H⟩
    have hN2 : 2 ≤ N := by
      have : (1 : ℝ) < N := lt_trans (by norm_num) hN
      exact Nat.one_lt_cast.1 this
    obtain ⟨S, hS, M, hM⟩ := H 2 le_rfl hN2
    refine ⟨S, hS, M / rho₀, fun b hb ↦ ?_⟩
    have := hM b hb
    rw [massRadius_eq, Nat.add_one_sub_one, pow_one, mul_comm] at this
    exact (le_div_iff₀ hρ).2 this
  · rintro ⟨S, hS, M, hM⟩
    refine ⟨2, by norm_num, fun n hn hn2 ↦ ?_⟩
    obtain rfl : n = 2 := le_antisymm hn2 hn
    refine ⟨S, hS, rho₀ * M, fun b hb ↦ ?_⟩
    rw [massRadius_eq, Nat.add_one_sub_one, pow_one]
    exact mul_le_mul_of_nonneg_left (hM b hb) hρ.le

/-- **Theorem 2**, `p = 1`. -/
theorem theorem2_one (c : ℂ → ℂ) :
    (∃ f, MemBargmann 1 f ∧ ∀ l ∈ squareLattice, f l = c l) ↔
      Summable (fun l : squareLattice ↦ ‖c l‖ * Real.exp (-‖(l : ℂ)‖ ^ 2)) ∧
      Summable (fun b : squareLattice ↦
        ‖∑' l : ↥(squareLattice \ {(b : ℂ)}), c l / (deriv sigma l * ((l : ℂ) - b))‖) ∧
      Summable (fun b : squareLattice ↦
        ‖∑' l : ↥(squareLattice \ {(b : ℂ)}), c l / (deriv sigma l * ((l : ℂ) - b) ^ 2)‖) := by
  have h := theorem2_tau_one isSigmaType_sigma.1 c
  rwa [isSigmaType_sigma.2] at h

/-- **Theorem 2**, `1 < p < ∞`. -/
theorem theorem2_rpow {p : ℝ} (hp : 1 < p) (c : ℂ → ℂ) :
    (∃ f, MemBargmann p f ∧ ∀ l ∈ squareLattice, f l = c l) ↔
      Summable (fun l : squareLattice ↦ ‖c l‖ ^ p * Real.exp (-(p * ‖(l : ℂ)‖ ^ 2))) ∧
      ∃ S : ℂ → ℂ, HasTransform sigma squareLattice c 1 S ∧
        Summable fun b : squareLattice ↦ ‖S b‖ ^ p := by
  have h := theorem2_tau_rpow isSigmaType_sigma.1 hp c
  rwa [isSigmaType_sigma.2] at h

/-- **Theorem 2**, `p = ∞`. -/
theorem theorem2_top (c : ℂ → ℂ) :
    (∃ f, MemBargmannTop f ∧ ∀ l ∈ squareLattice, f l = c l) ↔
      (∃ M : ℝ, ∀ l ∈ squareLattice, ‖c l‖ * Real.exp (-‖l‖ ^ 2) ≤ M) ∧
      RegularizedBounded sigma squareLattice c ∧
      ∃ S : ℂ → ℂ, HasTransform sigma squareLattice c 2 S ∧
        ∃ M : ℝ, ∀ b ∈ squareLattice, ‖S b‖ ≤ M := by
  have h := theorem2_tau_top isSigmaType_sigma.1 (by simp [sigma]) c
  rwa [isSigmaType_sigma.2] at h

end FockTraces
