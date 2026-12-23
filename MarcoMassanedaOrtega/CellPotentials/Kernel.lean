/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Defs

/-!
# Taylor expansion of the logarithmic kernel

Adapted from MR2006561 (`MarcoMassanedaOrtega/CellPotentials/Kernel.lean`), see `VENDORED_D.md`.
-/

open MeasureTheory Metric Set Complex AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO.Cells

/-- Taylor polynomial of degree `< m` of `ζ ↦ log|z − ζ|` at `c`
(copied from `../MR1949832`, `OC.taylorPlane`). -/
def taylorPlane (m : ℕ) (z c ζ : ℂ) : ℝ :=
  Real.log ‖z - c‖ - (∑ k ∈ Finset.Ico 1 m, ((ζ - c) / (z - c)) ^ k / (k : ℂ)).re

theorem norm_pow_sub_pow_le' {a b : ℂ} (hab : ‖b‖ ≤ ‖a‖) (k : ℕ) :
    ‖a ^ k - b ^ k‖ ≤ k * ‖a - b‖ * ‖a‖ ^ (k - 1) := by
  rw [← geom_sum₂_mul, norm_mul]
  have h : ‖∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i)‖ ≤ k * ‖a‖ ^ (k - 1) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range k, ‖a ^ i * b ^ (k - 1 - i)‖
        ≤ ∑ _ ∈ Finset.range k, ‖a‖ ^ (k - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' : i ≤ k - 1 := by have := Finset.mem_range.1 hi; omega
          rw [norm_mul, norm_pow, norm_pow]
          calc ‖a‖ ^ i * ‖b‖ ^ (k - 1 - i) ≤ ‖a‖ ^ i * ‖a‖ ^ (k - 1 - i) := by gcongr
            _ = ‖a‖ ^ (k - 1) := by rw [← pow_add]; congr 1; omega
      _ = k * ‖a‖ ^ (k - 1) := by simp
  calc ‖∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i)‖ * ‖a - b‖
      ≤ k * ‖a‖ ^ (k - 1) * ‖a - b‖ := by gcongr
    _ = k * ‖a - b‖ * ‖a‖ ^ (k - 1) := by ring

/-- The general series remainder: `log|1 - w₁| - log|1 - w₂|` minus its Taylor polynomial. -/
theorem abs_log_sub_log_add_taylor_le {w₁ w₂ : ℂ} (h1 : ‖w₁‖ ≤ 1 / 2) (h21 : ‖w₂‖ ≤ ‖w₁‖)
    {m : ℕ} (hm : 1 ≤ m) :
    |Real.log ‖1 - w₁‖ - Real.log ‖1 - w₂‖ +
        (∑ k ∈ Finset.Ico 1 m, (w₁ ^ k - w₂ ^ k) / (k : ℂ)).re| ≤
      2 * ‖w₁ - w₂‖ * ‖w₁‖ ^ (m - 1) := by
  have hw1 : ‖w₁‖ < 1 := by linarith
  have hw2 : ‖w₂‖ < 1 := by linarith
  set f : ℕ → ℂ := fun n ↦ (w₁ ^ n - w₂ ^ n) / n with hf
  have hs : HasSum f (log (1 - w₂) - log (1 - w₁)) := by
    have := (hasSum_taylorSeries_neg_log hw1).sub (hasSum_taylorSeries_neg_log hw2)
    convert this using 1
    · ext n; simp [hf, sub_div]
    · ring
  have htail := (hasSum_nat_add_iff' m).2 hs
  have hrange : ∑ i ∈ Finset.range m, f i =
      ∑ k ∈ Finset.Ico 1 m, (w₁ ^ k - w₂ ^ k) / (k : ℂ) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp [hf]
  set r := ‖w₁‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hgeo := (hasSum_geometric_of_lt_one hr0 hw1).mul_left (‖w₁ - w₂‖ * r ^ (m - 1))
  have hbd : ∀ n, ‖f (n + m)‖ ≤ ‖w₁ - w₂‖ * r ^ (m - 1) * r ^ n := by
    intro n
    have hk : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + m by omega)
    simp only [hf, norm_div, Complex.norm_natCast]
    rw [div_le_iff₀ hk]
    calc ‖w₁ ^ (n + m) - w₂ ^ (n + m)‖ ≤ ((n + m : ℕ) : ℝ) * ‖w₁ - w₂‖ * r ^ (n + m - 1) :=
          norm_pow_sub_pow_le' h21 _
      _ = ‖w₁ - w₂‖ * r ^ (m - 1) * r ^ n * ((n + m : ℕ) : ℝ) := by
          rw [show n + m - 1 = (m - 1) + n by omega, pow_add]; ring
  have hle := htail.norm_le_of_bounded hgeo hbd
  have hlog1 : Real.log ‖1 - w₁‖ = (log (1 - w₁)).re := (log_re _).symm
  have hlog2 : Real.log ‖1 - w₂‖ = (log (1 - w₂)).re := (log_re _).symm
  have hq : Real.log ‖1 - w₁‖ - Real.log ‖1 - w₂‖ +
      (∑ k ∈ Finset.Ico 1 m, (w₁ ^ k - w₂ ^ k) / (k : ℂ)).re =
      -(log (1 - w₂) - log (1 - w₁) - ∑ i ∈ Finset.range m, f i).re := by
    rw [hlog1, hlog2, hrange]; simp only [sub_re]; ring
  rw [hq, abs_neg]
  refine (abs_re_le_norm _).trans (hle.trans ?_)
  have h1r : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  calc ‖w₁ - w₂‖ * r ^ (m - 1) * (1 - r)⁻¹ ≤ ‖w₁ - w₂‖ * r ^ (m - 1) * 2 := by gcongr
    _ = 2 * ‖w₁ - w₂‖ * r ^ (m - 1) := by ring

/-- Taylor remainder of `ζ ↦ log|z − ζ|` at `c` (copied from `../MR1949832`,
`OC.abs_kerPlane_sub_taylorPlane_le`). -/
theorem abs_log_norm_sub_sub_taylorPlane_le {m : ℕ} (hm : 1 ≤ m) {z c ζ : ℂ} (hzc : z ≠ c)
    (hζ : 2 * ‖ζ - c‖ ≤ ‖z - c‖) :
    |Real.log ‖z - ζ‖ - taylorPlane m z c ζ| ≤ 2 * (‖ζ - c‖ / ‖z - c‖) ^ m := by
  have hzc' : z - c ≠ 0 := sub_ne_zero.2 hzc
  have hn : 0 < ‖z - c‖ := norm_pos_iff.2 hzc'
  set w := (ζ - c) / (z - c) with hw
  have hwn : ‖w‖ = ‖ζ - c‖ / ‖z - c‖ := by rw [hw, norm_div]
  have hw2 : ‖w‖ ≤ 1 / 2 := by rw [hwn, div_le_iff₀ hn]; linarith
  have h1w : 1 - w ≠ 0 := by
    intro h; have : w = 1 := by linear_combination -h
    rw [this, norm_one] at hw2; norm_num at hw2
  have hfac : z - ζ = (z - c) * (1 - w) := by rw [hw]; field_simp; ring
  have hk : Real.log ‖z - ζ‖ = Real.log ‖z - c‖ + Real.log ‖1 - w‖ := by
    rw [hfac, norm_mul, Real.log_mul hn.ne' (norm_ne_zero_iff.2 h1w)]
  have hG := abs_log_sub_log_add_taylor_le (w₂ := 0) hw2 (by simp) hm
  have hsum : ∑ k ∈ Finset.Ico 1 m, (w ^ k - 0 ^ k) / (k : ℂ) =
      ∑ k ∈ Finset.Ico 1 m, w ^ k / (k : ℂ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [zero_pow (by have := (Finset.mem_Ico.1 hk).1; omega), sub_zero]
  rw [hsum] at hG
  simp only [sub_zero, norm_one, Real.log_one] at hG
  have e : Real.log ‖z - ζ‖ - taylorPlane m z c ζ =
      Real.log ‖1 - w‖ + (∑ k ∈ Finset.Ico 1 m, w ^ k / (k : ℂ)).re := by
    rw [hk, taylorPlane]; ring
  rw [e]
  calc _ ≤ 2 * ‖w‖ * ‖w‖ ^ (m - 1) := hG
    _ = 2 * ‖w‖ ^ m := by
        rw [mul_assoc, ← pow_succ']; congr 2; omega
    _ = 2 * (‖ζ - c‖ / ‖z - c‖) ^ m := by rw [hwn]

theorem natDegree_C_mul_X_sub_C_pow_le (a c : ℂ) (k : ℕ) :
    ((Polynomial.C a * (Polynomial.X - Polynomial.C c)) ^ k).natDegree ≤ k := by
  refine Polynomial.natDegree_pow_le.trans ?_
  have : (Polynomial.C a * (Polynomial.X - Polynomial.C c)).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le _)
  nlinarith

theorem exists_poly_taylorPlane {m : ℕ} (hm : 1 ≤ m) (z c : ℂ) :
    ∃ p : Polynomial ℂ, p.natDegree < m ∧ ∀ ζ, taylorPlane m z c ζ = (p.eval ζ).re := by
  open Polynomial in
  refine ⟨C (Real.log ‖z - c‖ : ℂ) - ∑ k ∈ Finset.Ico 1 m,
      C (1 / (k : ℂ)) * (C (z - c)⁻¹ * (X - C c)) ^ k, ?_, fun ζ ↦ ?_⟩
  · have : (C (Real.log ‖z - c‖ : ℂ) - ∑ k ∈ Finset.Ico 1 m,
        C (1 / (k : ℂ)) * (C (z - c)⁻¹ * (X - C c)) ^ k).natDegree ≤ m - 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
      refine (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_X_sub_C_pow_le _ _ _).trans ?_)
      have := (Finset.mem_Ico.1 hk).2; omega
    omega
  · simp only [taylorPlane, eval_sub, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X,
      sub_re, ofReal_re]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [div_eq_mul_inv]
    ring

/-! ### Moments -/

/-- Polynomials are integrable for a finite measure carried by a closed disc. -/
theorem integrable_poly_eval {α : Measure ℂ} [IsFiniteMeasure α] {c : ℂ} {r : ℝ}
    (hα : α (closedBall c r)ᶜ = 0) (p : Polynomial ℂ) : Integrable (fun ζ ↦ p.eval ζ) α := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn
    p.continuous.continuousOn
  refine Integrable.of_bound p.continuous.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.mpr hα] with ζ hζ
  exact hC ζ hζ

/-- Matching moments of order `< m` gives matching integrals of polynomials of degree `< m`. -/
theorem integral_poly_eq_of_moments {α β : Measure ℂ} [IsFiniteMeasure α] [IsFiniteMeasure β]
    {c : ℂ} {r : ℝ} (hα : α (closedBall c r)ᶜ = 0) (hβ : β (closedBall c r)ᶜ = 0)
    {Λ : Finset ℂ} {m : ℕ}
    (hmom : ∀ j < m, ∫ ζ, ζ ^ j ∂α = ∫ ζ, ζ ^ j ∂β + ∑ w ∈ Λ, w ^ j)
    {p : Polynomial ℂ} (hp : p.natDegree < m) :
    ∫ ζ, p.eval ζ ∂α = ∫ ζ, p.eval ζ ∂β + ∑ w ∈ Λ, p.eval w := by
  have hev : ∀ ζ, p.eval ζ = ∑ j ∈ Finset.range m, p.coeff j * ζ ^ j :=
    fun ζ ↦ Polynomial.eval_eq_sum_range' hp ζ
  have hpow : ∀ (γ : Measure ℂ) [IsFiniteMeasure γ], γ (closedBall c r)ᶜ = 0 → ∀ j : ℕ,
      Integrable (fun ζ : ℂ ↦ p.coeff j * ζ ^ j) γ := fun γ _ hγ j ↦ by
    have := integrable_poly_eval hγ (Polynomial.C (p.coeff j) * Polynomial.X ^ j)
    simpa using this
  simp_rw [hev]
  rw [integral_finsetSum _ fun j _ ↦ hpow α hα j, integral_finsetSum _ fun j _ ↦ hpow β hβ j,
    Finset.sum_comm (s := Λ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_const_mul, integral_const_mul, hmom j (Finset.mem_range.1 hj), mul_add,
    Finset.mul_sum]

/-! ### Series -/

/-- Splitting off a finite set of indices (copied from `../MR1949832/OrtegaCerdaMultipliers/
Multiplier/Potential.lean`, commit `0b811f4`, `OC.tsum_eq_sum_add_tsum_ite`). -/
theorem tsum_eq_sum_add_tsum_ite {f : ℕ → ℝ} (hf : Summable f) (G : Finset ℕ) :
    ∑' i, f i = ∑ i ∈ G, f i + ∑' i, (if i ∈ G then 0 else f i) := by
  have hg : Summable fun i ↦ if i ∈ G then f i else 0 :=
    summable_of_ne_finset_zero (s := G) fun i hi ↦ by simp [hi]
  have hh : Summable fun i ↦ if i ∈ G then 0 else f i := by
    have := hf.sub hg
    refine this.congr fun i ↦ ?_
    by_cases hi : i ∈ G <;> simp [hi]
  have e : ∑' i, f i = ∑' i, ((if i ∈ G then f i else 0) + (if i ∈ G then 0 else f i)) := by
    congr 1; ext i; by_cases hi : i ∈ G <;> simp [hi]
  rw [e, hg.tsum_add hh, tsum_eq_sum (s := G) (fun i hi ↦ by simp [hi])]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]

end MMO.Cells
