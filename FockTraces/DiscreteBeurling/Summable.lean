/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.DiscreteBeurling.Finite
public import FockTraces.Weighted.Muckenhoupt

/-!
# Absolute convergence of the discrete Beurling–Ahlfors transform

The sums (18) converge absolutely for `d ∈ ℓ^p(ρ⁻¹)` if `ρ^{p-2}` is an `A_p` weight.  The proof
uses only the `A_p` condition: the reverse doubling of the measure `ρ^{p-2} dm` and the condition
(17) on the dual weight `ρ^{q-2}`.

By Hölder's inequality it is enough that `∑_{λ ≠ b} (ρ(λ) / |b - λ|²)^q < ∞`.  This sum is bounded
by the integral of `ρ^{q-2} |z - b|^{-2q}` away from `b`, which is estimated over the annuli
`3^k r₀ ≤ |z - b| < 3^{k+1} r₀`: reverse doubling of `ρ^{p-2} dm` and the `A_p` condition give a
geometric decay.

## Implementation notes

SIMPLIFICATION.  There is a shorter proof: apply the bound for finite sums
(`exists_tsum_finset_le`) to `d'_λ = |d_λ| (b - λ)² / |b - λ|²`, for which the sum at `b` is
`∑_λ |d_λ| / |b - λ|²`; the single term `b` bounds all the finite partial sums uniformly.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- An `A_p` weight `W` satisfies a reverse doubling inequality on concentric discs. -/
private theorem ApWeight.exists_pow_mul_le {p : ℝ} {W : ℂ → ℝ≥0∞} (h : ApWeight p W) (hp : 1 < p) :
    ∃ κ : ℝ≥0∞, 1 < κ ∧ ∀ (b : ℂ) (r : ℝ), 0 < r → ∀ k : ℕ,
      κ ^ k * ∫⁻ z in ball b r, W z ≤ ∫⁻ z in ball b (3 ^ k * r), W z := by
  obtain ⟨C, hC⟩ := h.exists_le_mul hp 9
  set C' : ℝ≥0 := max C 1
  have hC'0 : (C' : ℝ≥0∞) ≠ 0 := by
    have : (0 : ℝ≥0) < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
    exact_mod_cast this.ne'
  set κ : ℝ≥0∞ := 1 + (C' : ℝ≥0∞)⁻¹ with hκ
  have hstep (b : ℂ) (r : ℝ) (hr : 0 < r) :
      κ * ∫⁻ z in ball b r, W z ≤ ∫⁻ z in ball b (3 * r), W z := by
    set E := ball (b + (2 * r : ℝ)) r with hE
    have hd : dist (b + (2 * r : ℝ)) b = 2 * r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by positivity)]
    have hE3 : E ⊆ ball b (3 * r) := ball_subset_ball' (by rw [hd]; linarith)
    have h1 : ball b r ⊆ ball b (3 * r) := ball_subset_ball (by linarith)
    have hdisj : Disjoint (ball b r) E := ball_disjoint_ball (by rw [dist_comm, hd]; linarith)
    have hvol : volume (ball b (3 * r)) ≤ (9 : ℝ≥0) * volume E := by
      rw [hE, Complex.volume_ball, Complex.volume_ball, ENNReal.ofReal_mul (by norm_num), mul_pow,
        mul_assoc]
      norm_num
    have h2 := (hC b (3 * r) E (by positivity) hE3 hvol).1
    have h3 : (C' : ℝ≥0∞)⁻¹ * ∫⁻ z in ball b r, W z ≤ ∫⁻ z in E, W z := by
      rw [ENNReal.inv_mul_le_iff hC'0 ENNReal.coe_ne_top]
      refine (lintegral_mono_set h1).trans (h2.trans ?_)
      gcongr
      exact_mod_cast le_max_left C 1
    rw [hκ, add_mul, one_mul]
    refine (add_le_add le_rfl h3).trans ?_
    rw [← lintegral_union measurableSet_ball hdisj]
    exact lintegral_mono_set (union_subset h1 hE3)
  refine ⟨κ, ?_, fun b r hr k ↦ ?_⟩
  · exact ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (mul_le_mul_right ih κ).trans (hstep b _ (by positivity))

/-- The dual mass of the disc of radius `3^{k+1} r₀` grows like its radius to the power `2q`,
times a factor which decays geometrically. -/
private theorem ApWeight.exists_setLIntegral_dual_le {p q : ℝ} {W : ℂ → ℝ≥0∞} (h : ApWeight p W)
    (hpq : p.HolderConjugate q) (b : ℂ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ M θ : ℝ≥0∞, M ≠ ∞ ∧ θ < 1 ∧ ∀ k : ℕ,
      ∫⁻ z in ball b (3 ^ (k + 1) * r₀), dual p W z ≤
        M * ENNReal.ofReal ((3 ^ (k + 1) * r₀) ^ (2 * q)) * θ ^ k := by
  have hp1 : 0 < p - 1 := by linarith [hpq.lt]
  have hqp : p * (p - 1)⁻¹ = q := by
    rw [← div_eq_mul_inv, ← hpq.conjugate_eq]
  obtain ⟨κ, hκ, hgrow⟩ := h.exists_pow_mul_le hpq.lt
  obtain ⟨A, hA⟩ := h.exists_le
  set W₀ := ∫⁻ z in ball b r₀, W z
  have hW₀ : W₀ ≠ 0 := h.setLIntegral_ball_ne_zero b hr₀
  have hW₀t : W₀ ≠ ∞ := h.setLIntegral_ne_top b r₀
  set e : ℝ := (p - 1)⁻¹ with he
  have he0 : 0 < e := inv_pos.2 hp1
  set θ : ℝ≥0∞ := κ⁻¹ ^ e with hθdef
  have hθ : θ < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 hκ) he0
  set M : ℝ≥0∞ := (A * ENNReal.ofReal Real.pi ^ p * W₀⁻¹) ^ e
  have hM : M ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg he0.le
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top))
      (ENNReal.inv_ne_top.2 hW₀))
  refine ⟨M, θ, hM, hθ, fun k ↦ ?_⟩
  set R := (3 : ℝ) ^ (k + 1) * r₀ with hRdef
  have hR : 0 < R := by positivity
  set V := ∫⁻ z in ball b R, dual p W z with hVdef
  have h1 : (∫⁻ z in ball b R, W z) * V ^ (p - 1) ≤ A * volume (ball b R) ^ p := hA b R hR
  have h2 : κ ^ k * W₀ ≤ ∫⁻ z in ball b R, W z :=
    (mul_le_mul_left (pow_le_pow_right₀ hκ.le k.le_succ) _).trans (hgrow b r₀ hr₀ (k + 1))
  have hκ0 : κ ^ k ≠ 0 := pow_ne_zero _ (zero_lt_one.trans hκ).ne'
  have h3 : V ^ (p - 1) ≤ A * volume (ball b R) ^ p * (W₀⁻¹ * κ⁻¹ ^ k) := by
    have h4 : κ ^ k * W₀ * V ^ (p - 1) ≤ A * volume (ball b R) ^ p :=
      (mul_le_mul_left h2 _).trans h1
    have hκt : κ ^ k ≠ ∞ := by
      refine ENNReal.pow_ne_top fun htop ↦ ?_
      have h5 := h2.trans_lt (h.setLIntegral_ne_top b R).lt_top
      rw [htop] at hκ0 h5
      have hk : k ≠ 0 := by
        rintro rfl
        rw [pow_zero] at h5
        have hk1 := hgrow b r₀ hr₀ 1
        rw [pow_one, htop, ENNReal.top_mul hW₀, top_le_iff] at hk1
        exact h.setLIntegral_ne_top b _ hk1
      rw [ENNReal.top_pow hk, ENNReal.top_mul hW₀] at h5
      exact lt_irrefl _ h5
    have h6 : (κ ^ k * W₀)⁻¹ = W₀⁻¹ * κ⁻¹ ^ k := by
      rw [ENNReal.mul_inv (.inl hκ0) (.inl hκt), ENNReal.inv_pow, mul_comm]
    rw [← h6, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
      (.inl (mul_ne_zero hκ0 hW₀)) (.inl (ENNReal.mul_ne_top hκt hW₀t)), mul_comm]
    exact h4
  have h7 := ENNReal.rpow_le_rpow h3 he0.le
  rw [he, ENNReal.rpow_rpow_inv hp1.ne', ← he] at h7
  refine h7.trans_eq ?_
  have h8 : volume (ball b R) ^ p =
      ENNReal.ofReal Real.pi ^ p * ENNReal.ofReal (R ^ (2 * p)) := by
    have h9 : volume (ball b R) = ENNReal.ofReal Real.pi * ENNReal.ofReal (R ^ 2) := by
      rw [volume_ball_eq_ofReal b hR.le, ENNReal.ofReal_mul Real.pi_pos.le]
    rw [h9, ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg R) (by linarith), ← Real.rpow_natCast R 2,
      ← Real.rpow_mul hR.le, Nat.cast_ofNat]
  have h10 : ENNReal.ofReal (R ^ (2 * p)) ^ e = ENNReal.ofReal (R ^ (2 * q)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) he0.le, ← Real.rpow_mul hR.le, mul_assoc,
      hqp]
  have h11 : (κ⁻¹ ^ k) ^ e = θ ^ k := by
    rw [hθdef, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_comm]
  have h12 : A * volume (ball b R) ^ p * (W₀⁻¹ * κ⁻¹ ^ k) =
      A * ENNReal.ofReal Real.pi ^ p * W₀⁻¹ * ENNReal.ofReal (R ^ (2 * p)) * κ⁻¹ ^ k := by
    rw [h8]
    ring
  rw [h12, ENNReal.mul_rpow_of_nonneg _ _ he0.le, ENNReal.mul_rpow_of_nonneg _ _ he0.le, h10,
    h11]

/-- For an `A_p` weight `W` with dual weight `v`, `v(z) |z - b|^{-2q}` is integrable at
infinity. -/
private theorem ApWeight.setLIntegral_compl_ball_dual_ne_top {p q : ℝ} {W : ℂ → ℝ≥0∞}
    (h : ApWeight p W) (hpq : p.HolderConjugate q) (b : ℂ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∫⁻ z in (ball b r₀)ᶜ, dual p W z * ENNReal.ofReal (‖z - b‖ ^ (-(2 * q))) ≠ ∞ := by
  have hq : 0 < q := hpq.symm.pos
  obtain ⟨M, θ, hM, hθ, hv⟩ := h.exists_setLIntegral_dual_le hpq b hr₀
  -- the annuli
  set F : ℂ → ℝ≥0∞ := fun z ↦ dual p W z * ENNReal.ofReal (‖z - b‖ ^ (-(2 * q)))
  set An : ℕ → Set ℂ := fun k ↦ ball b (3 ^ (k + 1) * r₀) \ ball b (3 ^ k * r₀)
  have hcover : (ball b r₀)ᶜ ⊆ ⋃ k, An k := by
    intro z hz
    rw [mem_compl_iff, mem_ball, not_lt] at hz
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ((one_le_div hr₀).2 hz)
      (by norm_num : (1 : ℝ) < 3)
    refine mem_iUnion.2 ⟨k, ?_, ?_⟩
    · exact mem_ball.2 ((div_lt_iff₀ hr₀).1 hk2)
    · rw [mem_ball, not_lt]
      exact (le_div_iff₀ hr₀).1 hk1
  have hann (k : ℕ) : ∫⁻ z in An k, F z ≤ M * ENNReal.ofReal (3 ^ (2 * q)) * θ ^ k := by
    set s := (3 : ℝ) ^ k * r₀ with hs
    have hs0 : 0 < s := by positivity
    have h3s : (3 : ℝ) ^ (k + 1) * r₀ = 3 * s := by
      rw [hs, pow_succ']
      ring
    calc ∫⁻ z in An k, F z
        ≤ ∫⁻ z in An k, dual p W z * ENNReal.ofReal (s ^ (-(2 * q))) := by
          refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun z hz ↦ ?_
          have h1 : s ≤ ‖z - b‖ := by
            rw [← dist_eq_norm]
            exact not_lt.1 fun hlt ↦ hz.2 (mem_ball.2 hlt)
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_nonpos hs0 h1 (by linarith))) _
      _ ≤ (∫⁻ z in ball b (3 ^ (k + 1) * r₀), dual p W z) *
            ENNReal.ofReal (s ^ (-(2 * q))) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_left (lintegral_mono_set sdiff_subset) _
      _ ≤ M * ENNReal.ofReal ((3 * s) ^ (2 * q)) * θ ^ k * ENNReal.ofReal (s ^ (-(2 * q))) := by
          rw [← h3s]
          exact mul_le_mul_left (hv k) _
      _ = M * ENNReal.ofReal (3 ^ (2 * q)) * θ ^ k := by
          have h1 : ENNReal.ofReal ((3 * s) ^ (2 * q)) * ENNReal.ofReal (s ^ (-(2 * q))) =
              ENNReal.ofReal (3 ^ (2 * q)) := by
            rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by norm_num) hs0.le,
              mul_assoc, ← Real.rpow_add hs0, add_neg_cancel, Real.rpow_zero, mul_one]
          rw [← h1]
          ring
  have hsum : ∫⁻ z in (ball b r₀)ᶜ, F z ≤ M * ENNReal.ofReal (3 ^ (2 * q)) * (1 - θ)⁻¹ := by
    refine (lintegral_mono_set hcover).trans ((lintegral_iUnion_le _ _).trans ?_)
    refine (tsum_le_tsum hann).trans_eq ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hθ).ne')) hsum

/-- The points of the disc `D^{δ/4}(λ)`, `λ ≠ b`, are away from `b`, and their distance to `b` is
at most twice that of `λ`. -/
private theorem le_norm_sub_of_mem_rhoBall {μ : Measure ℂ} {Λ : Set ℂ} {δ : ℝ}
    (hρ : ∀ z, 0 < massRadius μ z) (hδ : 0 < δ)
    (hsep : IsRhoSeparatedWith μ δ Λ) {b l z : ℂ} (hb : b ∈ Λ) (hl : l ∈ Λ \ {b})
    (hz : z ∈ rhoBall μ l (δ / 2 / 2)) :
    δ / 2 * massRadius μ b ≤ ‖z - b‖ ∧ ‖z - b‖ ≤ 2 * ‖b - l‖ := by
  obtain ⟨hl, hlb⟩ := hl
  rw [rhoBall, mem_ball] at hz
  have h1 : δ * max (massRadius μ b) (massRadius μ l) ≤ dist b l :=
    hsep b hb l hl (Ne.symm hlb)
  have h2 : δ * massRadius μ b ≤ dist b l :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hδ.le).trans h1
  have h3 : δ * massRadius μ l ≤ dist b l :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le).trans h1
  have h4 := dist_triangle_left b l z
  have h5 := dist_triangle z l b
  rw [← dist_eq_norm, ← dist_eq_norm]
  rw [dist_comm l b] at h5
  have : δ / 2 / 2 * massRadius μ l = δ * massRadius μ l / 4 := by ring
  exact ⟨by linarith, by linarith [mul_pos hδ (hρ l)]⟩

/-- The term of `λ` in the sum is bounded by the integral of `v(z) |z - b|^{-2q}` over the disc
`D^δ(λ)`, if `v = ρ^{q-2}` a.e. -/
private theorem ofReal_massRadius_div_sq_rpow_le {μ : Measure ℂ} {δ q r₀ : ℝ}
    (hρ : ∀ z, 0 < massRadius μ z) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hq : 0 < q) (hr₀ : 0 < r₀)
    {v : ℂ → ℝ≥0∞} (hv : ∀ᵐ z, v z = ENNReal.ofReal (massRadius μ z ^ (q - 2))) {b l : ℂ}
    (hbl : b ≠ l) (hgeom : ∀ z ∈ rhoBall μ l δ, r₀ ≤ ‖z - b‖ ∧ ‖z - b‖ ≤ 2 * ‖b - l‖) :
    ENNReal.ofReal ((massRadius μ l / ‖b - l‖ ^ 2) ^ q) ≤
      ENNReal.ofReal (2 ^ |q - 2| * 2 ^ (2 * q) / (Real.pi * δ ^ 2)) *
        ∫⁻ z in rhoBall μ l δ, v z * ENNReal.ofReal (‖z - b‖ ^ (-(2 * q))) := by
  set K : ℝ := 2 ^ |q - 2| * 2 ^ (2 * q) / (Real.pi * δ ^ 2) with hKdef
  have hK : 0 ≤ K := by positivity
  have hρl := hρ l
  have hbl' : 0 < ‖b - l‖ := norm_pos_iff.2 (sub_ne_zero.2 hbl)
  set m := massRadius μ l ^ (q - 2) / 2 ^ |q - 2| * (‖b - l‖ ^ (-(2 * q)) / 2 ^ (2 * q))
    with hm
  have hm0 : 0 ≤ m := by positivity
  have h1 : ENNReal.ofReal m * volume (rhoBall μ l δ) ≤
      ∫⁻ z in rhoBall μ l δ, v z * ENNReal.ofReal (‖z - b‖ ^ (-(2 * q))) := by
    rw [← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae hv, ae_restrict_mem measurableSet_ball] with z hz hzl
    have h2 := massRadius_comparable_of_mem_ball μ hδ4 hzl
    have h3 := hgeom z hzl
    have h4 := rpow_le_two_rpow_abs_mul_rpow hρl (hρ z) h2.2 h2.1 (q - 2)
    have h5 : ‖b - l‖ ^ (-(2 * q)) / 2 ^ (2 * q) ≤ ‖z - b‖ ^ (-(2 * q)) := by
      refine le_of_eq_of_le ?_ (Real.rpow_le_rpow_of_nonpos (hr₀.trans_le h3.1) h3.2
        (by linarith))
      rw [Real.mul_rpow zero_le_two hbl'.le, Real.rpow_neg zero_le_two, div_eq_inv_mul]
    rw [hz, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hρ z).le _), hm]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ h5 (by positivity)
      (Real.rpow_nonneg (hρ z).le _))
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact h4
  refine le_of_eq_of_le ?_ (mul_le_mul_right h1 _)
  rw [rhoBall, volume_ball_eq_ofReal l (by positivity), ← ENNReal.ofReal_mul hm0,
    ← ENNReal.ofReal_mul hK]
  congr 1
  have h6 : (massRadius μ l / ‖b - l‖ ^ 2) ^ q =
      massRadius μ l ^ (q - 2) * massRadius μ l ^ 2 * ‖b - l‖ ^ (-(2 * q)) := by
    rw [Real.div_rpow hρl.le (sq_nonneg _), Real.rpow_neg hbl'.le, ← Real.rpow_natCast ‖b - l‖,
      ← Real.rpow_mul hbl'.le, Nat.cast_ofNat, Real.rpow_sub hρl, Real.rpow_two,
      div_mul_cancel₀ _ (pow_ne_zero 2 hρl.ne'), div_eq_mul_inv]
  rw [h6, hKdef, hm]
  field_simp

/-- If `ρ^{p-2}` is an `A_p` weight and `Λ` is `ρ`-separated, then
`∑_{λ ≠ b} (ρ(λ) / |b - λ|²)^q < ∞`. -/
private theorem tsum_massRadius_div_sq_rpow_ne_top {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) {p q : ℝ}
    (hpq : p.HolderConjugate q) (hA : IsMuckenhoupt p fun z ↦ massRadius μ z ^ (p - 2))
    {b : ℂ} (hb : b ∈ Λ) :
    ∑' l : ↥(Λ \ {b}), ENNReal.ofReal ((massRadius μ l / ‖b - l‖ ^ 2) ^ q) ≠ ∞ := by
  have hρ := hμ.massRadius_pos
  have hp : 1 < p := hpq.lt
  have hp1 : p - 1 ≠ 0 := by linarith
  have hq : 0 < q := hpq.symm.pos
  obtain h0 | ⟨W, hW, hae⟩ := exists_apWeight hp hA
  · have : ∀ᵐ _ : ℂ, False := by
      filter_upwards [h0] with z hz
      exact (Real.rpow_pos_of_pos (hρ z) _).ne' hz
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at this
    exact absurd this (NeZero.ne volume)
  have hdual : ∀ᵐ z, ApWeight.dual p W z = ENNReal.ofReal (massRadius μ z ^ (q - 2)) := by
    filter_upwards [hae] with z hz
    rw [ApWeight.dual, ← hz, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (hρ z) _),
      ← Real.rpow_mul (hρ z).le]
    congr 2
    rw [hpq.conjugate_eq]
    field_simp
    ring
  obtain ⟨δ₀, hδ₀, hδ₀1, hsep₀⟩ := exists_isRhoSeparatedWith_le_one hΛ
  set δ₁ := δ₀ / 2 / 2 with hδ₁def
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₁4 : δ₁ ≤ 1 / 4 := by linarith
  set r₀ := δ₀ / 2 * massRadius μ b
  have hr₀ : 0 < r₀ := mul_pos (half_pos hδ₀) (hρ b)
  set F : ℂ → ℝ≥0∞ := fun z ↦ ApWeight.dual p W z * ENNReal.ofReal (‖z - b‖ ^ (-(2 * q)))
  -- the discs `D^{δ₁}(λ)`
  have hgeom (l : ℂ) (hl : l ∈ Λ \ {b}) (z : ℂ) (hz : z ∈ rhoBall μ l δ₁) :
      r₀ ≤ ‖z - b‖ ∧ ‖z - b‖ ≤ 2 * ‖b - l‖ :=
    le_norm_sub_of_mem_rhoBall hρ hδ₀ hsep₀ hb hl hz
  set K : ℝ := 2 ^ |q - 2| * 2 ^ (2 * q) / (Real.pi * δ₁ ^ 2)
  have hterm (l : ℂ) (hl : l ∈ Λ \ {b}) :
      ENNReal.ofReal ((massRadius μ l / ‖b - l‖ ^ 2) ^ q) ≤
        ENNReal.ofReal K * ∫⁻ z in rhoBall μ l δ₁, F z :=
    ofReal_massRadius_div_sq_rpow_le hρ hδ₁ hδ₁4 hq hr₀ hdual (Ne.symm hl.2) (hgeom l hl)
  have hsum := IsRhoSeparatedWith.tsum_setLIntegral_le (δ := δ₀ / 2) (S := Λ \ {b})
    (T := (ball b r₀)ᶜ) hμ (half_pos hδ₀) (hsep₀.mono (by linarith) sdiff_subset)
    (fun l hl z hz ↦ by
      rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm]
      exact (hgeom l hl z hz).1) volume F
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := K))
    (hW.setLIntegral_compl_ball_dual_ne_top hpq b hr₀)) ?_
  refine (tsum_le_tsum fun l : ↥(Λ \ {b}) ↦ hterm l l.property).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right hsum _

/-- The sums (18) converge absolutely for `d ∈ ℓ^p(ρ⁻¹)`. -/
theorem summable_norm_div_sq {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) {p : ℝ} (hp : 1 < p)
    (hA : IsMuckenhoupt p fun z ↦ massRadius μ z ^ (p - 2)) {d : ℂ → ℂ}
    (hd : ∑' l : Λ, ENNReal.ofReal ((‖d l‖ / massRadius μ l) ^ p) < ∞) {b : ℂ} (hb : b ∈ Λ) :
    Summable fun l : ↥(Λ \ {b}) ↦ ‖d l / (b - l) ^ 2‖ := by
  have hρ := hμ.massRadius_pos
  have hpq := Real.HolderConjugate.conjExponent hp
  set q := Real.conjExponent p
  have hreal {ι : Type} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
      (h : ∑' i, ENNReal.ofReal (f i) ≠ ∞) : Summable f :=
    (ENNReal.summable_toReal h).congr fun i ↦ ENNReal.toReal_ofReal (hf i)
  have h1 : Summable fun l : ↥(Λ \ {b}) ↦ (‖d l‖ / massRadius μ l) ^ p := by
    refine hreal (fun l ↦ Real.rpow_nonneg (div_nonneg (norm_nonneg _) (hρ l).le) _) ?_
    refine ne_top_of_le_ne_top hd.ne ?_
    exact tsum_mono_subtype (fun z ↦ ENNReal.ofReal ((‖d z‖ / massRadius μ z) ^ p))
      sdiff_subset
  have h2 : Summable fun l : ↥(Λ \ {b}) ↦ (massRadius μ l / ‖b - l‖ ^ 2) ^ q :=
    hreal (fun l ↦ Real.rpow_nonneg (div_nonneg (hρ l).le (sq_nonneg _)) _)
      (tsum_massRadius_div_sq_rpow_ne_top hμ hΛ hpq hA hb)
  refine (Real.summable_mul_of_Lp_Lq_of_nonneg
    (f := fun l : ↥(Λ \ {b}) ↦ ‖d l‖ / massRadius μ l)
    (g := fun l : ↥(Λ \ {b}) ↦ massRadius μ l / ‖b - l‖ ^ 2) hpq
    (fun l ↦ div_nonneg (norm_nonneg _) (hρ l).le)
    (fun l ↦ div_nonneg (hρ l).le (sq_nonneg _)) h1 h2).congr fun l ↦ ?_
  have := (hρ l).ne'
  rw [norm_div, norm_pow]
  field_simp

end FockTraces
