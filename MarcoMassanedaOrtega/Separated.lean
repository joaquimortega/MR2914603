/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Integrals
public import MarcoMassanedaOrtega.Metric

/-!
# Separated sequences (§2.1 of Marco, Massaneda and Ortega-Cerdà, pp. 869–871)

`ρ`-separated sequences: separation with an explicit constant, sums over separated sequences
(Lemma 6, Corollary 7), counting, bounded overlap, and the characterisation of separation by the
distance `d_φ`.  All constants depend only on the doubling constant `Cd` and the explicit
parameters.  Adapted from MR2006561 (see `VENDORED_C.md`).
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO

/-! ## Separated sequences: Lemma 6, Corollary 7, counting -/

/-- The closed disc `D̄^r(z) = D̄(z, r ρ(z))`. -/
def rhoClosedBall (μ : Measure ℂ) (z : ℂ) (r : ℝ) : Set ℂ :=
  closedBall z (r * massRadius μ z)

/-- The counting function `n_Λ(z, r ρ(z)) = #(Λ ∩ D̄(z, rρ(z)))` (paper, p. 888). -/
def countRho (μ : Measure ℂ) (Λ : Set ℂ) (z : ℂ) (r : ℝ) : ℕ∞ :=
  (Λ ∩ rhoClosedBall μ z r).encard

/-- Separation with an explicit constant `δ`. -/
def IsRhoSeparatedWith (μ : Measure ℂ) (δ : ℝ) (Λ : Set ℂ) : Prop :=
  ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ * max (massRadius μ a) (massRadius μ b) ≤ dist a b

theorem isRhoSeparated_iff (μ : Measure ℂ) (Λ : Set ℂ) :
    IsRhoSeparated μ Λ ↔ ∃ δ : ℝ, 0 < δ ∧ IsRhoSeparatedWith μ δ Λ := Iff.rfl

theorem IsRhoSeparatedWith.mono {μ : Measure ℂ} {δ δ' : ℝ} {Λ Λ' : Set ℂ}
    (h : IsRhoSeparatedWith μ δ Λ) (hδ : δ' ≤ δ) (hΛ : Λ' ⊆ Λ) : IsRhoSeparatedWith μ δ' Λ' := by
  intro a ha b hb hab
  have hM : 0 ≤ max (massRadius μ a) (massRadius μ b) :=
    (massRadius_nonneg μ a).trans (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_right hδ hM).trans (h a (hΛ ha) b (hΛ hb) hab)

/-- The discs `D^{δ/2}(λ)`, `λ ∈ Λ`, are pairwise disjoint. -/
theorem IsRhoSeparatedWith.pairwiseDisjoint {μ : Measure ℂ} {δ : ℝ} {Λ : Set ℂ}
    (h : IsRhoSeparatedWith μ δ Λ) : Λ.PairwiseDisjoint fun a ↦ rhoBall μ a (δ / 2) := by
  intro a ha b hb hab
  refine Metric.ball_disjoint_ball ?_
  have ha0 := massRadius_nonneg μ a
  have hb0 := massRadius_nonneg μ b
  have hsep := h a ha b hb hab
  rcases le_or_gt 0 δ with hδ | hδ
  · have h1 : δ / 2 * massRadius μ a ≤ δ / 2 * max (massRadius μ a) (massRadius μ b) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
    have h2 : δ / 2 * massRadius μ b ≤ δ / 2 * max (massRadius μ a) (massRadius μ b) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
    linarith
  · have h1 : δ / 2 * massRadius μ a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) ha0
    have h2 : δ / 2 * massRadius μ b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hb0
    linarith [dist_nonneg (x := a) (y := b)]

/-- A `ρ`-separated sequence is countable. -/
theorem IsRhoSeparatedWith.countable {μ : Measure ℂ} {Cd : ℝ≥0} {δ : ℝ} {Λ : Set ℂ}
    (hμ : IsDoublingMeasure μ Cd) (hδ : 0 < δ) (h : IsRhoSeparatedWith μ δ Λ) : Λ.Countable :=
  h.pairwiseDisjoint.countable_of_isOpen (fun _ _ ↦ isOpen_ball) fun a _ ↦
    nonempty_ball.2 (mul_pos (half_pos hδ) (hμ.massRadius_pos a))

/-- **Disjoint discs (E4)**: for a `δ`-separated `S` and discs `D^{δ/2}(a) ⊆ T`,
`∑_{a ∈ S} ∫_{D^{δ/2}(a)} g dν ≤ ∫_T g dν`. -/
theorem IsRhoSeparatedWith.tsum_setLIntegral_le {μ : Measure ℂ} {Cd : ℝ≥0} {δ : ℝ} {S T : Set ℂ}
    (hμ : IsDoublingMeasure μ Cd) (hδ : 0 < δ) (hS : IsRhoSeparatedWith μ δ S)
    (hST : ∀ a ∈ S, rhoBall μ a (δ / 2) ⊆ T) (ν : Measure ℂ) (g : ℂ → ℝ≥0∞) :
    ∑' a : S, ∫⁻ ζ in rhoBall μ a (δ / 2), g ζ ∂ν ≤ ∫⁻ ζ in T, g ζ ∂ν := by
  have := (hS.countable hμ hδ).to_subtype
  rw [← lintegral_iUnion (s := fun a : S ↦ rhoBall μ a (δ / 2)) (fun _ ↦ measurableSet_ball)
    (hS.pairwiseDisjoint.subtype _ _)]
  exact lintegral_mono_set (iUnion_subset fun a ↦ hST a a.property)

/-- **Averaging over disjoint discs**: if `μ(D^{δ/2}(a)) ≥ c > 0` and `F(a) ≤ K g(ζ)` on
`D^{δ/2}(a) ⊆ T` for every `a ∈ S`, then `∑_{a ∈ S} F(a) ≤ (K/c) ∫_T g dμ`. -/
theorem IsRhoSeparatedWith.tsum_le {μ : Measure ℂ} {Cd : ℝ≥0} {δ c K : ℝ} {S T : Set ℂ}
    (hμ : IsDoublingMeasure μ Cd) (hδ : 0 < δ) (hc : 0 < c) (hS : IsRhoSeparatedWith μ δ S)
    (hST : ∀ a ∈ S, rhoBall μ a (δ / 2) ⊆ T)
    (hμc : ∀ a ∈ S, ENNReal.ofReal c ≤ μ (rhoBall μ a (δ / 2))) (F g : ℂ → ℝ≥0∞)
    (hFg : ∀ a ∈ S, ∀ ζ ∈ rhoBall μ a (δ / 2), F a ≤ ENNReal.ofReal K * g ζ) :
    ∑' a : S, F a ≤ ENNReal.ofReal (K / c) * ∫⁻ ζ in T, g ζ ∂μ := by
  have h1 : ∀ a : S, ENNReal.ofReal c * F a ≤
      ENNReal.ofReal K * ∫⁻ ζ in rhoBall μ a (δ / 2), g ζ ∂μ := by
    intro a
    calc ENNReal.ofReal c * F a ≤ μ (rhoBall μ a (δ / 2)) * F a := by
          gcongr
          exact hμc a a.property
      _ = ∫⁻ _ in rhoBall μ a (δ / 2), F a ∂μ := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ ζ in rhoBall μ a (δ / 2), ENNReal.ofReal K * g ζ ∂μ :=
          setLIntegral_mono' measurableSet_ball fun ζ hζ ↦ hFg a a.property ζ hζ
      _ = ENNReal.ofReal K * ∫⁻ ζ in rhoBall μ a (δ / 2), g ζ ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have h2 : ENNReal.ofReal c * ∑' a : S, F a ≤ ENNReal.ofReal K * ∫⁻ ζ in T, g ζ ∂μ := by
    rw [← ENNReal.tsum_mul_left]
    calc ∑' a : S, ENNReal.ofReal c * F a
        ≤ ∑' a : S, ENNReal.ofReal K * ∫⁻ ζ in rhoBall μ a (δ / 2), g ζ ∂μ :=
          tsum_le_tsum h1
      _ = ENNReal.ofReal K * ∑' a : S, ∫⁻ ζ in rhoBall μ a (δ / 2), g ζ ∂μ :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal K * ∫⁻ ζ in T, g ζ ∂μ := by
          gcongr
          exact hS.tsum_setLIntegral_le hμ hδ hST μ g
  have hone : ENNReal.ofReal c⁻¹ * ENNReal.ofReal c = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]
  calc ∑' a : S, F a = ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * ∑' a : S, F a) := by
        rw [← mul_assoc, hone, one_mul]
    _ ≤ ENNReal.ofReal c⁻¹ * (ENNReal.ofReal K * ∫⁻ ζ in T, g ζ ∂μ) := by gcongr
    _ ≤ ENNReal.ofReal (K / c) * ∫⁻ ζ in T, g ζ ∂μ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]

/-- Points of `D^{δ/2}(a)`, `δ ≤ 1`, are at distance `< ρ(a)/2` from `a`. -/
theorem dist_lt_half_of_mem_rhoBall {μ : Measure ℂ} {δ : ℝ} (hδ1 : δ ≤ 1) {a ζ : ℂ}
    (hζ : ζ ∈ rhoBall μ a (δ / 2)) : dist ζ a < massRadius μ a / 2 := by
  rw [rhoBall, mem_ball] at hζ
  have := massRadius_nonneg μ a
  nlinarith

/-- For `ζ ∈ D^{δ/2}(a)`, `δ ≤ 1`: `1 + |z-ζ|/ρ(z) ≤ (3/2)(1 + |z-a|/ρ(z))` (Lipschitz
property (6) of `ρ`). -/
theorem one_add_qdist_le_of_mem_rhoBall {μ : Measure ℂ} {δ : ℝ} (hδ1 : δ ≤ 1) {z a ζ : ℂ}
    (hρz : 0 < massRadius μ z) (hζ : ζ ∈ rhoBall μ a (δ / 2)) :
    1 + qdist μ z ζ ≤ 3 / 2 * (1 + qdist μ z a) := by
  have h1 := dist_lt_half_of_mem_rhoBall hδ1 hζ
  have h2 := massRadius_le_add_dist μ a z
  have h3 := dist_triangle z a ζ
  rw [dist_comm a ζ, dist_comm a z] at *
  have key : dist z ζ ≤ 3 / 2 * dist z a + massRadius μ z / 2 := by linarith
  have : dist z ζ / massRadius μ z ≤ 3 / 2 * (dist z a / massRadius μ z) + 1 / 2 := by
    rw [div_le_iff₀ hρz]
    calc dist z ζ ≤ 3 / 2 * dist z a + massRadius μ z / 2 := key
      _ = (3 / 2 * (dist z a / massRadius μ z) + 1 / 2) * massRadius μ z := by
        field_simp
  rw [qdist, qdist]
  linarith

/-- For `ζ ∈ D^{δ/2}(a)`, `δ ≤ 1`: `1 + |ζ-z|/ρ(ζ) ≤ 2(1 + |a-z|/ρ(a))` (by (6),
`ρ(ζ) ≥ ρ(a)/2`). -/
theorem one_add_qdist_le_of_mem_rhoBall' {μ : Measure ℂ} {δ : ℝ} (hδ1 : δ ≤ 1) {z a ζ : ℂ}
    (hρa : 0 < massRadius μ a) (hζ : ζ ∈ rhoBall μ a (δ / 2)) :
    1 + qdist μ ζ z ≤ 2 * (1 + qdist μ a z) := by
  have h1 := dist_lt_half_of_mem_rhoBall hδ1 hζ
  have h2 := massRadius_le_add_dist μ a ζ
  have h3 := dist_triangle ζ a z
  rw [dist_comm a ζ] at h2
  have hρ : massRadius μ a / 2 ≤ massRadius μ ζ := by linarith
  have : dist ζ z / massRadius μ ζ ≤ 1 + 2 * (dist a z / massRadius μ a) := by
    calc dist ζ z / massRadius μ ζ
        ≤ (massRadius μ a / 2 + dist a z) / (massRadius μ a / 2) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hρ
      _ = 1 + 2 * (dist a z / massRadius μ a) := by
        field_simp
  rw [qdist, qdist]
  linarith

/-- **Lemma 6** (p. 870): for a `ρ`-separated `Λ` and `m` large,
`sup_z ∑_{λ ∈ Λ} (1 + |z-λ|/ρ(z))^{-m} < ∞` (and the same with `ρ(λ)`); the bound depends only
on `Cd`, `δ`, `m`. -/
theorem lemma6 (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ → ∀ z : ℂ,
        ∑' a : Λ, ENNReal.ofReal ((1 + qdist μ z a) ^ (-m)) ≤ ENNReal.ofReal C ∧
          ∑' a : Λ, ENNReal.ofReal ((1 + qdist μ a z) ^ (-m)) ≤ ENNReal.ofReal C := by
  obtain ⟨m₁, hm₁, h5b⟩ := lemma5b Cd
  obtain ⟨m₂, -, h5b'⟩ := lemma5b' Cd
  set δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  obtain ⟨c, hc, hμc⟩ := exists_measure_rhoBall_ge Cd (half_pos hδ')
  refine ⟨max m₁ m₂, lt_max_of_lt_left hm₁, fun m hm ↦ ?_⟩
  obtain ⟨C₁, hC₁, hb₁⟩ := h5b m (le_of_max_le_left hm)
  obtain ⟨C₂, hC₂, hb₂⟩ := h5b' m (le_of_max_le_right hm)
  have hm0 : 0 ≤ m := hm₁.le.trans ((le_max_left _ _).trans hm)
  refine ⟨(3 / 2) ^ m / c * C₁ + 2 ^ m / c * C₂, by positivity, fun μ hμ Λ hΛ z ↦ ⟨?_, ?_⟩⟩
  · have hΛ' : IsRhoSeparatedWith μ δ' Λ := hΛ.mono (min_le_left δ 1) subset_rfl
    have hρz := hμ.massRadius_pos z
    calc ∑' a : Λ, ENNReal.ofReal ((1 + qdist μ z a) ^ (-m))
        ≤ ENNReal.ofReal ((3 / 2) ^ m / c) *
            ∫⁻ ζ in univ, ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-m)) ∂μ := by
          refine hΛ'.tsum_le hμ hδ' hc (fun _ _ ↦ subset_univ _) (fun a _ ↦ hμc μ hμ a)
            (fun a ↦ ENNReal.ofReal ((1 + qdist μ z a) ^ (-m)))
            (fun ζ ↦ ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-m))) fun a _ ζ hζ ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (rpow_neg_le_mul_rpow_neg
            (by linarith [qdist_nonneg μ z ζ]) (by linarith [qdist_nonneg μ z a]) (by norm_num)
            (one_add_qdist_le_of_mem_rhoBall hδ'1 hρz hζ) hm0)
      _ ≤ ENNReal.ofReal ((3 / 2) ^ m / c) * ENNReal.ofReal C₁ := by
          rw [Measure.restrict_univ]
          gcongr
          exact hb₁ μ hμ z
      _ ≤ ENNReal.ofReal ((3 / 2) ^ m / c * C₁ + 2 ^ m / c * C₂) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
  · have hΛ' : IsRhoSeparatedWith μ δ' Λ := hΛ.mono (min_le_left δ 1) subset_rfl
    calc ∑' a : Λ, ENNReal.ofReal ((1 + qdist μ a z) ^ (-m))
        ≤ ENNReal.ofReal (2 ^ m / c) *
            ∫⁻ ζ in univ, ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-m)) ∂μ := by
          refine hΛ'.tsum_le hμ hδ' hc (fun _ _ ↦ subset_univ _) (fun a _ ↦ hμc μ hμ a)
            (fun a ↦ ENNReal.ofReal ((1 + qdist μ a z) ^ (-m)))
            (fun ζ ↦ ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-m))) fun a _ ζ hζ ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (rpow_neg_le_mul_rpow_neg
            (by linarith [qdist_nonneg μ ζ z]) (by linarith [qdist_nonneg μ a z]) (by norm_num)
            (one_add_qdist_le_of_mem_rhoBall' hδ'1 (hμ.massRadius_pos a) hζ) hm0)
      _ ≤ ENNReal.ofReal (2 ^ m / c) * ENNReal.ofReal C₂ := by
          rw [Measure.restrict_univ]
          gcongr
          exact hb₂ μ hμ z
      _ ≤ ENNReal.ofReal ((3 / 2) ^ m / c * C₁ + 2 ^ m / c * C₂) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))

/-- **Corollary 7** (p. 871): the tails of the sums of Lemma 6 tend to `0` uniformly. -/
theorem corollary7 (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ →
        ∀ z : ℂ, ∑' a : ↥(Λ \ rhoBall μ z R), ENNReal.ofReal ((1 + qdist μ z a) ^ (-m)) ≤
          ENNReal.ofReal ε := by
  obtain ⟨m₀, hm₀, hr2⟩ := remark2 Cd
  set δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  obtain ⟨c, hc, hμc⟩ := exists_measure_rhoBall_ge Cd (half_pos hδ')
  refine ⟨m₀, hm₀, fun m hm ε hε ↦ ?_⟩
  have hm0 : 0 ≤ m := hm₀.le.trans hm
  obtain ⟨R', hR', hR'b⟩ := hr2 m hm (ε * c / (3 / 2) ^ m) (by positivity)
  refine ⟨2 * R' + 1, by positivity, fun μ hμ Λ hΛ z ↦ ?_⟩
  have hρz := hμ.massRadius_pos z
  have hΛ' : IsRhoSeparatedWith μ δ' (Λ \ rhoBall μ z (2 * R' + 1)) :=
    hΛ.mono (min_le_left δ 1) sdiff_subset
  have hST : ∀ a ∈ Λ \ rhoBall μ z (2 * R' + 1), rhoBall μ a (δ' / 2) ⊆ (rhoBall μ z R')ᶜ := by
    intro a ha ζ hζ
    have h1 := dist_lt_half_of_mem_rhoBall hδ'1 hζ
    have h2 := massRadius_le_add_dist μ a z
    have h3 := dist_triangle a ζ z
    have ha2 := ha.2
    simp only [rhoBall, mem_ball, not_lt] at ha2
    simp only [rhoBall, mem_compl_iff, mem_ball, not_lt]
    rw [dist_comm a ζ] at h3
    linarith
  calc ∑' a : ↥(Λ \ rhoBall μ z (2 * R' + 1)), ENNReal.ofReal ((1 + qdist μ z a) ^ (-m))
      ≤ ENNReal.ofReal ((3 / 2) ^ m / c) *
          ∫⁻ ζ in (rhoBall μ z R')ᶜ, ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-m)) ∂μ := by
        refine hΛ'.tsum_le hμ hδ' hc hST (fun a _ ↦ hμc μ hμ a)
          (fun a ↦ ENNReal.ofReal ((1 + qdist μ z a) ^ (-m)))
          (fun ζ ↦ ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-m))) fun a _ ζ hζ ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (rpow_neg_le_mul_rpow_neg
          (by linarith [qdist_nonneg μ z ζ]) (by linarith [qdist_nonneg μ z a]) (by norm_num)
          (one_add_qdist_le_of_mem_rhoBall hδ'1 hρz hζ) hm0)
    _ ≤ ENNReal.ofReal ((3 / 2) ^ m / c) * ENNReal.ofReal (ε * c / (3 / 2) ^ m) := by
        gcongr
        exact hR'b μ hμ z
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- **Corollary 7, decay measured at the summation point**: the sums
`∑_{λ : |z-λ| ≥ Rρ(λ)} (1 + |z-λ|/ρ(λ))^{-m}` over a `δ`-separated `Λ` tend to `0` as `R → ∞`,
uniformly in `z`, `Λ` and `μ`. -/
theorem corollary7' (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ →
        ∀ z : ℂ, ∑' a : ↥{a ∈ Λ | R * massRadius μ a ≤ dist z a},
          ENNReal.ofReal ((1 + qdist μ a z) ^ (-m)) ≤ ENNReal.ofReal ε := by
  obtain ⟨m₀, hm₀, h7⟩ := corollary7 Cd δ hδ
  obtain ⟨A, η, hA, hη, -, hC⟩ := one_add_qdist_rpow_le Cd
  refine ⟨m₀ / η, by positivity, fun m hm ε hε ↦ ?_⟩
  have hmη : m₀ ≤ m * η := by rwa [div_le_iff₀ hη] at hm
  have hm0 : 0 ≤ m := (div_pos hm₀ hη).le.trans hm
  have hAm : 0 < A ^ m := Real.rpow_pos_of_pos (by linarith) m
  obtain ⟨R₇, hR₇, h7b⟩ := h7 (m * η) hmη (ε / A ^ m) (by positivity)
  refine ⟨(A * (1 + R₇)) ^ η⁻¹, by positivity, fun μ hμ Λ hΛ z ↦ ?_⟩
  have hsub : {a ∈ Λ | (A * (1 + R₇)) ^ η⁻¹ * massRadius μ a ≤ dist z a} ⊆
      Λ \ rhoBall μ z R₇ := by
    intro a ha
    refine ⟨ha.1, ?_⟩
    have ha2 : (A * (1 + R₇)) ^ η⁻¹ * massRadius μ a ≤ dist z a := ha.2
    have hρa := hμ.massRadius_pos a
    have hρz := hμ.massRadius_pos z
    have hq : (A * (1 + R₇)) ^ η⁻¹ ≤ qdist μ a z := by
      rw [qdist, dist_comm, le_div_iff₀ hρa]
      exact ha2
    have h1 : A * (1 + R₇) ≤ (1 + qdist μ a z) ^ η := by
      calc A * (1 + R₇) = ((A * (1 + R₇)) ^ η⁻¹) ^ η :=
            (Real.rpow_inv_rpow (by positivity) hη.ne').symm
        _ ≤ (1 + qdist μ a z) ^ η :=
            Real.rpow_le_rpow (by positivity) (by linarith) hη.le
    have h2 := h1.trans (hC μ hμ a z)
    have h3 : R₇ ≤ qdist μ z a := by
      have := le_of_mul_le_mul_left h2 (by linarith : 0 < A)
      linarith
    rw [qdist, le_div_iff₀ hρz] at h3
    simp only [rhoBall, mem_ball, not_lt]
    rw [dist_comm]
    exact h3
  calc ∑' a : ↥{a ∈ Λ | (A * (1 + R₇)) ^ η⁻¹ * massRadius μ a ≤ dist z a},
        ENNReal.ofReal ((1 + qdist μ a z) ^ (-m))
      ≤ ∑' a : ↥{a ∈ Λ | (A * (1 + R₇)) ^ η⁻¹ * massRadius μ a ≤ dist z a},
          ENNReal.ofReal (A ^ m) * ENNReal.ofReal ((1 + qdist μ z a) ^ (-(m * η))) :=
        tsum_le_tsum fun a ↦ ofReal_one_add_qdist_rpow_neg_le hA hm0 (hC μ hμ) z a
    _ ≤ ∑' a : ↥(Λ \ rhoBall μ z R₇),
          ENNReal.ofReal (A ^ m) * ENNReal.ofReal ((1 + qdist μ z a) ^ (-(m * η))) :=
        tsum_mono_subtype
          (fun a ↦ ENNReal.ofReal (A ^ m) * ENNReal.ofReal ((1 + qdist μ z a) ^ (-(m * η)))) hsub
    _ = ENNReal.ofReal (A ^ m) *
          ∑' a : ↥(Λ \ rhoBall μ z R₇), ENNReal.ofReal ((1 + qdist μ z a) ^ (-(m * η))) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (A ^ m) * ENNReal.ofReal (ε / A ^ m) := by
        gcongr
        exact h7b μ hμ Λ hΛ z
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul hAm.le]
        congr 1
        field_simp

/-- Counting for separated sequences: `#(Λ ∩ D̄^r(z)) ≤ C r^s` for `r ≥ 1`. -/
theorem countRho_le (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C s : ℝ, 0 < C ∧ 0 < s ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ → ∀ (z : ℂ) (r : ℝ), 1 ≤ r →
        (countRho μ Λ z r : ℝ≥0∞) ≤ ENNReal.ofReal (C * r ^ s) := by
  obtain ⟨B, s, hB, hs, hμb⟩ := exists_measure_rhoBall_le Cd
  set δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  obtain ⟨c, hc, hμc⟩ := exists_measure_rhoBall_ge Cd (half_pos hδ')
  refine ⟨1 / c * (B * 2 ^ s), s, by positivity, by linarith, fun μ hμ Λ hΛ z r hr ↦ ?_⟩
  have hρz := hμ.massRadius_pos z
  have hS : IsRhoSeparatedWith μ δ' (Λ ∩ rhoClosedBall μ z r) :=
    hΛ.mono (min_le_left δ 1) inter_subset_left
  have hST : ∀ a ∈ Λ ∩ rhoClosedBall μ z r, rhoBall μ a (δ' / 2) ⊆ rhoBall μ z (2 * r) := by
    intro a ha ζ hζ
    have h1 := dist_lt_half_of_mem_rhoBall hδ'1 hζ
    have h2 := massRadius_le_add_dist μ a z
    have h3 := dist_triangle ζ a z
    have ha2 : dist a z ≤ r * massRadius μ z := ha.2
    have h4 : massRadius μ z ≤ r * massRadius μ z := le_mul_of_one_le_left hρz.le hr
    simp only [rhoBall, mem_ball]
    linarith
  have key := hS.tsum_le hμ hδ' hc hST (fun a _ ↦ hμc μ hμ a) (K := 1) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ _ _ _ ↦ by simp)
  rw [ENNReal.tsum_set_one, setLIntegral_one] at key
  calc (countRho μ Λ z r : ℝ≥0∞) = ((Λ ∩ rhoClosedBall μ z r).encard : ℝ≥0∞) := rfl
    _ ≤ ENNReal.ofReal (1 / c) * μ (rhoBall μ z (2 * r)) := key
    _ ≤ ENNReal.ofReal (1 / c) * ENNReal.ofReal (B * (2 * r) ^ s) := by
        gcongr
        exact hμb μ hμ z (2 * r) (by linarith)
    _ = ENNReal.ofReal (1 / c * (B * 2 ^ s) * r ^ s) := by
        rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow zero_le_two (by linarith)]
        ring_nf

/-- **Bounded overlap**: a point lies in at most `N(Cd, δ, r)` of the discs `D^r(λ)`,
`λ ∈ Λ` (used for Bessel-type inequalities `∑_λ ∫_{D^r(λ)} ≤ N ∫`). -/
theorem encard_setOf_mem_rhoBall_le (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (r : ℝ) :
    ∃ N : ℕ, ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ Λ : Set ℂ,
      IsRhoSeparatedWith μ δ Λ → ∀ z : ℂ, {a ∈ Λ | z ∈ rhoBall μ a r}.encard ≤ N := by
  obtain ⟨C, s, -, -, hcnt⟩ := countRho_le Cd δ hδ
  obtain ⟨A, η, hA, hη, -, hcmp⟩ := one_add_qdist_rpow_le Cd
  set R' := max 1 ((A * (1 + max r 0)) ^ η⁻¹)
  have hR'1 : 1 ≤ R' := le_max_left _ _
  refine ⟨⌈C * R' ^ s⌉₊, fun μ hμ Λ hΛ z ↦ ?_⟩
  have hsub : {a ∈ Λ | z ∈ rhoBall μ a r} ⊆ Λ ∩ rhoClosedBall μ z R' := by
    intro a ha
    refine ⟨ha.1, ?_⟩
    have ha2 : dist z a < r * massRadius μ a := ha.2
    have hρa := hμ.massRadius_pos a
    have hρz := hμ.massRadius_pos z
    have hq : qdist μ a z ≤ max r 0 := by
      rw [qdist, dist_comm, div_le_iff₀ hρa]
      exact ha2.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hρa.le)
    have h1 : (1 + qdist μ z a) ^ η ≤ A * (1 + max r 0) :=
      (hcmp μ hμ z a).trans (by gcongr)
    have h2 : 1 + qdist μ z a ≤ (A * (1 + max r 0)) ^ η⁻¹ := by
      calc 1 + qdist μ z a = ((1 + qdist μ z a) ^ η) ^ η⁻¹ :=
            (Real.rpow_rpow_inv (by linarith [qdist_nonneg μ z a]) hη.ne').symm
        _ ≤ (A * (1 + max r 0)) ^ η⁻¹ :=
            Real.rpow_le_rpow (Real.rpow_nonneg (by linarith [qdist_nonneg μ z a]) _) h1
              (inv_pos.2 hη).le
    have h3 : qdist μ z a ≤ R' := by
      have := le_max_right 1 ((A * (1 + max r 0)) ^ η⁻¹)
      linarith
    rw [qdist, div_le_iff₀ hρz] at h3
    change dist a z ≤ R' * massRadius μ z
    rw [dist_comm]
    exact h3
  have h1 := hcnt μ hμ Λ hΛ z R' hR'1
  have h2 : (countRho μ Λ z R' : ℝ≥0∞) ≤ ((⌈C * R' ^ s⌉₊ : ℕ∞) : ℝ≥0∞) := by
    refine h1.trans ?_
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
  exact (Set.encard_le_encard hsub).trans (ENat.toENNReal_le.1 h2)

/-- (p. 869, after Lemma 4): `Λ` is `ρ`-separated iff `inf_{λ ≠ λ'} d_φ(λ, λ') > 0`. -/
theorem isRhoSeparated_iff_rhoDist {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd)
    (Λ : Set ℂ) :
    IsRhoSeparated μ Λ ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → ε ≤ rhoDist μ a b := by
  constructor
  · rintro ⟨δ₀, hδ₀, hsep⟩
    obtain ⟨δ, hδ, -, hb⟩ := lemma4b Cd
    obtain ⟨C, hC, hbC⟩ := hb (δ₀ / 2) (half_pos hδ₀)
    refine ⟨C⁻¹ * δ₀ ^ δ, mul_pos (inv_pos.2 hC) (Real.rpow_pos_of_pos hδ₀ _),
      fun a ha b hb hab ↦ ?_⟩
    have hρa := h.massRadius_pos a
    have hd : δ₀ * massRadius μ a ≤ dist a b :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hδ₀.le).trans (hsep a ha b hb hab)
    have hlt : δ₀ / 2 * massRadius μ a < dist a b :=
      lt_of_lt_of_le (by nlinarith) hd
    have hq : δ₀ ≤ qdist μ a b := (le_div_iff₀ hρa).2 hd
    calc C⁻¹ * δ₀ ^ δ ≤ C⁻¹ * qdist μ a b ^ δ := by
          gcongr
      _ ≤ rhoDist μ a b := (hbC μ h a b hlt).1
  · rintro ⟨ε, hε, hsep⟩
    obtain ⟨C, hC, hC1⟩ := lemma4a Cd 1
    set δ₀ := min 1 (ε / C)
    have hδ₀ : 0 < δ₀ := lt_min one_pos (div_pos hε hC)
    have key : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ₀ * massRadius μ a ≤ dist a b := by
      intro a ha b hb hab
      have hρa := h.massRadius_pos a
      by_cases hd : dist a b ≤ 1 * massRadius μ a
      · have h1 := (hsep a ha b hb hab).trans (hC1 μ h a b hd).2
        have h2 : ε / C ≤ qdist μ a b := by rw [div_le_iff₀ hC]; linarith
        calc δ₀ * massRadius μ a ≤ qdist μ a b * massRadius μ a :=
              mul_le_mul_of_nonneg_right ((min_le_right _ _).trans h2) hρa.le
          _ = dist a b := by rw [qdist]; field_simp
      · push Not at hd
        calc δ₀ * massRadius μ a ≤ 1 * massRadius μ a :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hρa.le
          _ ≤ dist a b := hd.le
    refine ⟨δ₀, hδ₀, fun a ha b hb hab ↦ ?_⟩
    rw [mul_max_of_nonneg _ _ hδ₀.le]
    exact max_le (key a ha b hb hab) (dist_comm a b ▸ key b hb a ha hab.symm)

end MMO
