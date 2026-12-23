/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Separated

/-!
# Geometry of separated centres for the cell potentials

Adapted from MR2006561 (`MarcoMassanedaOrtega/CellPotentials/Geometry.lean`), see `VENDORED_D.md`.
-/

open MeasureTheory Metric Set AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO.Cells

/-- **(G1) far threshold**: for every `T` there is `L₀ ≥ 1` such that `|z - c| ≥ L₀ ρ(z)`
implies `|z - c| ≥ T ρ(c)`. -/
theorem exists_far_threshold (Cd : ℝ≥0) (T : ℝ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z c : ℂ,
      L₀ * massRadius μ z ≤ dist z c → T * massRadius μ c ≤ dist z c := by
  obtain ⟨A₁, δ₁, η₁, hA₁, hδ₁, hδ₁1, -, hcomp⟩ := massRadius_comparison Cd
  set T' := max T 0
  set L₀ := max 1 ((2 * T' * A₁) ^ (1 / δ₁))
  refine ⟨L₀, le_max_left _ _, fun μ hμ z c h ↦ ?_⟩
  have hρz := hμ.massRadius_pos z
  have hρc := hμ.massRadius_pos c
  set q := dist z c / massRadius μ z with hq
  have hLq : L₀ ≤ q := by rw [hq, le_div_iff₀ hρz]; exact h
  have hq1 : 1 ≤ q := (le_max_left _ _).trans hLq
  have hq0 : 0 < q := by linarith
  have hqL : (2 * T' * A₁) ^ (1 / δ₁) ≤ q := (le_max_right _ _).trans hLq
  have h0 : 0 ≤ 2 * T' * A₁ := by positivity
  have hqδ : 2 * T' * A₁ ≤ q ^ δ₁ := by
    calc 2 * T' * A₁ = ((2 * T' * A₁) ^ (1 / δ₁)) ^ δ₁ := by
          rw [← Real.rpow_mul h0, one_div_mul_cancel hδ₁.ne', Real.rpow_one]
      _ ≤ q ^ δ₁ := Real.rpow_le_rpow (by positivity) hqL hδ₁.le
  have h1 : massRadius μ c ≤ A₁ * massRadius μ z * (1 + q) ^ (1 - δ₁) := (hcomp μ hμ z c).1
  have h2 : (1 + q) ^ (1 - δ₁) ≤ 2 * q ^ (1 - δ₁) := by
    calc (1 + q) ^ (1 - δ₁) ≤ (2 * q) ^ (1 - δ₁) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      _ = 2 ^ (1 - δ₁) * q ^ (1 - δ₁) := Real.mul_rpow (by norm_num) hq0.le
      _ ≤ 2 * q ^ (1 - δ₁) := by
          gcongr
          calc (2 : ℝ) ^ (1 - δ₁) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
  calc T * massRadius μ c ≤ T' * massRadius μ c := by gcongr; exact le_max_left _ _
    _ ≤ T' * (A₁ * massRadius μ z * (1 + q) ^ (1 - δ₁)) := by gcongr
    _ ≤ T' * (A₁ * massRadius μ z * (2 * q ^ (1 - δ₁))) := by gcongr
    _ = (2 * T' * A₁) * q ^ (1 - δ₁) * massRadius μ z := by ring
    _ ≤ q ^ δ₁ * q ^ (1 - δ₁) * massRadius μ z := by gcongr
    _ = q * massRadius μ z := by rw [← Real.rpow_add hq0]; simp
    _ = dist z c := by rw [hq]; field_simp

/-- **(G4) reverse comparison**: if `|c - ζ| ≤ T ρ(c)` then `ρ(c) ≤ K ρ(ζ)`. -/
theorem exists_massRadius_le_of_dist_le (Cd : ℝ≥0) (T : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ c ζ : ℂ,
      dist c ζ ≤ T * massRadius μ c → massRadius μ c ≤ K * massRadius μ ζ := by
  obtain ⟨A₁, δ₁, η₁, hA₁, -, -, hη₁, hcomp⟩ := massRadius_comparison Cd
  have hT0 : 0 ≤ max T 0 := le_max_right _ _
  have h1 : 1 ≤ (1 + max T 0) ^ η₁ := Real.one_le_rpow (by linarith) hη₁.le
  refine ⟨A₁ * (1 + max T 0) ^ η₁, one_le_mul_of_one_le_of_one_le hA₁ h1,
    fun μ hμ c ζ h ↦ ?_⟩
  have hρc := hμ.massRadius_pos c
  have hρζ := hμ.massRadius_pos ζ
  have hq0 : 0 ≤ qdist μ c ζ := div_nonneg dist_nonneg hρc.le
  have hq : qdist μ c ζ ≤ max T 0 := by
    rw [qdist, div_le_iff₀ hρc]
    exact h.trans (by gcongr; exact le_max_left _ _)
  calc massRadius μ c ≤ A₁ * massRadius μ ζ * (1 + qdist μ c ζ) ^ η₁ := (hcomp μ hμ c ζ).2
    _ ≤ A₁ * massRadius μ ζ * (1 + max T 0) ^ η₁ := by
        gcongr
    _ = A₁ * (1 + max T 0) ^ η₁ * massRadius μ ζ := by ring

/-- Counting the points of a separated set in a disc `D̄(z, rρ(z))`, finset form of
`countRho_le`. -/
theorem exists_card_le_of_separated (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C s : ℝ, 0 < C ∧ 0 < s ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ Λ : Set ℂ,
      IsRhoSeparatedWith μ δ Λ → ∀ (z : ℂ) (r : ℝ), 1 ≤ r → ∀ S : Finset ℂ,
        (S : Set ℂ) ⊆ Λ ∩ closedBall z (r * massRadius μ z) → (S.card : ℝ) ≤ C * r ^ s := by
  obtain ⟨C, s, hC, hs, h⟩ := countRho_le Cd δ hδ
  refine ⟨C, s, hC, hs, fun μ hμ Λ hΛ z r hr S hS ↦ ?_⟩
  have h1 := h μ hμ Λ hΛ z r hr
  have h2 : (S.card : ℝ≥0∞) ≤ (countRho μ Λ z r : ℝ≥0∞) := by
    have : ((S.card : ℕ∞) : ℝ≥0∞) ≤ (countRho μ Λ z r : ℝ≥0∞) := by
      gcongr
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact Set.encard_le_encard hS
    simpa using this
  have h3 := ENNReal.toReal_le_of_le_ofReal (by positivity) (h2.trans h1)
  simpa using h3

/-- A `ρ`-separated set has finitely many points in every bounded disc. -/
theorem finite_inter_closedBall_of_separated {Cd : ℝ≥0} {μ : Measure ℂ} {δ : ℝ}
    (hμ : IsDoublingMeasure μ Cd) (hδ : 0 < δ) {Λ : Set ℂ} (hΛ : IsRhoSeparatedWith μ δ Λ)
    (z : ℂ) (R : ℝ) : (Λ ∩ closedBall z R).Finite := by
  obtain ⟨C, s, -, -, h⟩ := countRho_le Cd δ hδ
  set r := max 1 (R / massRadius μ z)
  have h1 := h μ hμ Λ hΛ z r (le_max_left _ _)
  have hfin : (Λ ∩ rhoClosedBall μ z r).Finite := by
    rw [← Set.encard_ne_top_iff]
    intro htop
    rw [countRho, htop] at h1
    simp at h1
  refine hfin.subset (inter_subset_inter_right _ (closedBall_subset_closedBall ?_))
  rw [← div_le_iff₀ (hμ.massRadius_pos z)]
  exact le_max_right _ _

section Centres

variable {μ : Measure ℂ} {δ : ℝ} {c : ℕ → ℂ}

/-- Separated centres are injective. -/
theorem injective_of_separated (hρ : ∀ z, 0 < massRadius μ z) (hδ : 0 < δ)
    (h : ∀ k l, k ≠ l → δ * max (massRadius μ (c k)) (massRadius μ (c l)) ≤ dist (c k) (c l)) :
    Function.Injective c := by
  intro k l hkl
  by_contra hne
  have h1 := h k l hne
  rw [hkl, dist_self] at h1
  have : 0 < δ * max (massRadius μ (c l)) (massRadius μ (c l)) :=
    mul_pos hδ (lt_max_of_lt_left (hρ _))
  linarith

theorem isRhoSeparatedWith_range
    (h : ∀ k l, k ≠ l → δ * max (massRadius μ (c k)) (massRadius μ (c l)) ≤ dist (c k) (c l)) :
    IsRhoSeparatedWith μ δ (range c) := by
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hne
  exact h k l fun hkl ↦ hne (by rw [hkl])

/-- Finitely many separated centres lie in a bounded disc. -/
theorem finite_setOf_dist_le {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) (hδ : 0 < δ)
    (h : ∀ k l, k ≠ l → δ * max (massRadius μ (c k)) (massRadius μ (c l)) ≤ dist (c k) (c l))
    (z : ℂ) (R : ℝ) : {k | dist z (c k) ≤ R}.Finite := by
  have hinj := injective_of_separated hμ.massRadius_pos hδ h
  have hfin := finite_inter_closedBall_of_separated hμ hδ (isRhoSeparatedWith_range h) z R
  refine (hfin.preimage hinj.injOn).subset fun k hk ↦ ?_
  refine ⟨mem_range_self k, ?_⟩
  rw [mem_closedBall, dist_comm]
  exact hk

/-- **The far-field series** (Lemma 6 for the centres): for `m` beyond a threshold depending only
on `Cd` and `δ`, `Σ_k (1 + |c_k - z|/ρ(c_k))^{-m}` converges with a uniform bound. -/
theorem exists_series_bound (Cd : ℝ≥0) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∃ C₆ : ℝ, 0 < C₆ ∧ ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ c : ℕ → ℂ,
      (∀ k l, k ≠ l → δ * max (massRadius μ (c k)) (massRadius μ (c l)) ≤ dist (c k) (c l)) →
      ∀ z : ℂ, Summable (fun k ↦ ((1 + qdist μ (c k) z) ^ m)⁻¹) ∧
        ∑' k, ((1 + qdist μ (c k) z) ^ m)⁻¹ ≤ C₆ := by
  obtain ⟨m₀', -, h6⟩ := lemma6 Cd δ hδ
  refine ⟨⌈m₀'⌉₊ + 1, le_add_self, fun m hm ↦ ?_⟩
  have hm' : m₀' ≤ (m : ℝ) := by
    have h1 := Nat.le_ceil m₀'
    have h2 : ((⌈m₀'⌉₊ : ℕ) : ℝ) ≤ m := by exact_mod_cast (Nat.le_succ _).trans hm
    linarith
  obtain ⟨C, hC, hC'⟩ := h6 m hm'
  refine ⟨C, hC, fun μ hμ c hsep z ↦ ?_⟩
  have hinj := injective_of_separated hμ.massRadius_pos hδ hsep
  have h1 := (hC' μ hμ (range c) (isRhoSeparatedWith_range hsep) z).2
  rw [tsum_range (fun a ↦ ENNReal.ofReal ((1 + qdist μ a z) ^ (-(m : ℝ)))) hinj] at h1
  set f : ℕ → ℝ := fun k ↦ ((1 + qdist μ (c k) z) ^ m)⁻¹
  have hq : ∀ k, 0 ≤ qdist μ (c k) z := fun k ↦ div_nonneg dist_nonneg (massRadius_nonneg _ _)
  have hf0 : ∀ k, 0 ≤ f k := fun k ↦ by have := hq k; positivity
  have hfe : ∀ k, (1 + qdist μ (c k) z) ^ (-(m : ℝ)) = f k := fun k ↦ by
    rw [Real.rpow_neg (by linarith [hq k]), Real.rpow_natCast]
  simp_rw [hfe] at h1
  have hne : ∑' k, ENNReal.ofReal (f k) ≠ ∞ := (h1.trans_lt ENNReal.ofReal_lt_top).ne
  have hsum : Summable f := by
    have := ENNReal.summable_toReal hne
    simpa [ENNReal.toReal_ofReal (hf0 _)] using this
  refine ⟨hsum, ?_⟩
  have e : ∑' k, f k = (∑' k, ENNReal.ofReal (f k)).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
    simp [ENNReal.toReal_ofReal (hf0 _)]
  rw [e]
  exact ENNReal.toReal_le_of_le_ofReal hC.le h1

end Centres

end MMO.Cells
