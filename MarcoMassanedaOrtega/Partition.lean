/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Corona
public import MarcoMassanedaOrtega.Partition.Fine

/-!
# The partition theorem (Theorem 8, Remark 3)

Adapted from MR2006561 (`MarcoMassanedaOrtega/Partition.lean`), see `VENDORED_D.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO

/-! ## Boxes -/

/-- An axis-parallel rectangle, given by its sides; its set is the half-open
`[x₁, x₂) × [y₁, y₂)`. -/
structure Box where
  /-- The left side. -/
  x₁ : ℝ
  /-- The right side. -/
  x₂ : ℝ
  /-- The bottom side. -/
  y₁ : ℝ
  /-- The top side. -/
  y₂ : ℝ

namespace Box

/-- The half-open rectangle `[x₁, x₂) × [y₁, y₂)`. -/
def toSet (b : Box) : Set ℂ := Rect.rect b.x₁ b.x₂ b.y₁ b.y₂

/-- The centre `((x₁ + x₂)/2, (y₁ + y₂)/2)`. -/
def centre (b : Box) : ℂ := ⟨(b.x₁ + b.x₂) / 2, (b.y₁ + b.y₂) / 2⟩

/-- Non-degenerate box with side ratio at most `L` (`Rect.IsRectLE`). -/
def IsRatioLE (L : ℝ) (b : Box) : Prop := Rect.IsRectLE L b.x₁ b.x₂ b.y₁ b.y₂

theorem measurableSet_toSet (b : Box) : MeasurableSet b.toSet := Rect.measurableSet_rect _ _ _ _

theorem centre_mem_toSet {b : Box} (hx : b.x₁ < b.x₂) (hy : b.y₁ < b.y₂) :
    b.centre ∈ b.toSet := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [centre] <;> linarith

/-- Inner and outer discs of a box of mass one (Theorem 8 (c), corrected; blueprint §3.3):
`D(c, ρ(c)/(2L)) ⊆ b ⊆ D̄(c, 2Lρ(c))`. -/
theorem inner_outer {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd) {L : ℝ} {b : Box}
    (hb : b.IsRatioLE L) (h1 : μ b.toSet = 1) :
    ball b.centre (1 / (2 * L) * massRadius μ b.centre) ⊆ b.toSet ∧
      b.toSet ⊆ closedBall b.centre (2 * L * massRadius μ b.centre) := by
  obtain ⟨hx, hy, hW, hH⟩ := hb
  set m := min (b.x₂ - b.x₁) (b.y₂ - b.y₁) with hm
  set M := max (b.x₂ - b.x₁) (b.y₂ - b.y₁) with hM
  have hmw : m ≤ b.x₂ - b.x₁ := min_le_left _ _
  have hmh : m ≤ b.y₂ - b.y₁ := min_le_right _ _
  have hMw : b.x₂ - b.x₁ ≤ M := le_max_left _ _
  have hMh : b.y₂ - b.y₁ ≤ M := le_max_right _ _
  have hMLm : M ≤ L * m := by
    rcases le_total (b.x₂ - b.x₁) (b.y₂ - b.y₁) with hwh | hwh
    · rw [hM, hm, max_eq_right hwh, min_eq_left hwh]; exact hH
    · rw [hM, hm, max_eq_left hwh, min_eq_right hwh]; exact hW
  have hL : 0 < L := by
    by_contra hL
    push Not at hL
    nlinarith
  have hρ : 0 < massRadius μ b.centre := hμ.massRadius_pos b.centre
  have hre : b.centre.re = (b.x₁ + b.x₂) / 2 := rfl
  have him : b.centre.im = (b.y₁ + b.y₂) / 2 := rfl
  have hin : ball b.centre (m / 2) ⊆ b.toSet := by
    intro z hz
    obtain ⟨h1, h2⟩ := Rect.rect_abs_lt_of_mem_ball hz
    rw [abs_lt, hre] at h1
    rw [abs_lt, him] at h2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hout : b.toSet ⊆ closedBall b.centre M := by
    rintro z ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rw [mem_closedBall, Complex.dist_eq]
    have h0 := Complex.norm_le_abs_re_add_abs_im (z - b.centre)
    have e1 : |(z - b.centre).re| ≤ (b.x₂ - b.x₁) / 2 := by
      rw [Complex.sub_re, hre, abs_le]; constructor <;> linarith
    have e2 : |(z - b.centre).im| ≤ (b.y₂ - b.y₁) / 2 := by
      rw [Complex.sub_im, him, abs_le]; constructor <;> linarith
    linarith
  have h2 : m / 2 ≤ massRadius μ b.centre := by
    by_contra hlt
    push Not at hlt
    have h := hμ.strictMonoOn_measure_ball b.centre (show massRadius μ b.centre ∈ Ioi 0 from hρ)
      (show m / 2 ∈ Ioi 0 from by rw [mem_Ioi]; positivity) hlt
    dsimp only at h
    rw [hμ.measure_ball_massRadius] at h
    exact lt_irrefl _ (h.trans_le ((measure_mono hin).trans h1.le))
  have h3 : massRadius μ b.centre ≤ M := by
    rw [← hμ.one_le_measure_ball_iff, ← hμ.measure_closedBall_eq]
    exact h1.symm.le.trans (measure_mono hout)
  constructor
  · refine (ball_subset_ball ?_).trans hin
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · refine hout.trans (closedBall_subset_closedBall ?_)
    nlinarith

end Box

/-! ## Quasi-square partitions -/

/-- A partition of `ℂ` into the quasi-squares `R k` of `μ`-mass `s`, of side ratio `≤ L`, with
`D(c_k, a ρ_ν(c_k)) ⊆ R k ⊆ D̄(c_k, A ρ_ν(c_k))` for the centres `c_k` (Theorem 8 (a)–(d),
p. 871; (c) and (d) in a stronger form). -/
structure IsQuasiSquarePartition (μ ν : Measure ℂ) (s L a A : ℝ) (R : ℕ → Box) : Prop where
  ratio : ∀ k, (R k).IsRatioLE L
  pairwise_disjoint : Pairwise (Function.onFun Disjoint fun k ↦ (R k).toSet)
  iUnion_eq : ⋃ k, (R k).toSet = univ
  measure_eq : ∀ k, μ (R k).toSet = ENNReal.ofReal s
  ball_subset : ∀ k, ball (R k).centre (a * massRadius ν (R k).centre) ⊆ (R k).toSet
  subset_closedBall : ∀ k, (R k).toSet ⊆ closedBall (R k).centre (A * massRadius ν (R k).centre)

/-- **Theorem 8** (p. 871): a partition of `ℂ` into quasi-squares of mass `1`, with constants
`L, a, A` depending only on the doubling constant. -/
theorem theorem8 (Cd : ℝ≥0) :
    ∃ L a A : ℝ, 1 ≤ L ∧ 0 < a ∧ 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∃ R : ℕ → Box, IsQuasiSquarePartition μ μ 1 L a A R := by
  have hL := Partition.one_le_unitRatioBound Cd
  refine ⟨Partition.unitRatioBound Cd, 1 / (2 * Partition.unitRatioBound Cd),
    2 * Partition.unitRatioBound Cd, hL, by positivity, by positivity, fun μ hμ ↦ ?_⟩
  obtain ⟨q, hdisj, hcov, hq⟩ := Partition.exists_unit_partition hμ
  set R : ℕ → Box := fun i ↦ ⟨(q i).1, (q i).2.1, (q i).2.2.1, (q i).2.2.2⟩
  have hR1 : ∀ k, μ (R k).toSet = 1 := fun k ↦ (hq k).1
  have hRL : ∀ k, (R k).IsRatioLE (Partition.unitRatioBound Cd) := fun k ↦ (hq k).2
  have hio := fun k ↦ Box.inner_outer hμ (hRL k) (hR1 k)
  exact ⟨R, ⟨hRL, hdisj, hcov, fun k ↦ by rw [ENNReal.ofReal_one]; exact hR1 k,
    fun k ↦ (hio k).1, fun k ↦ (hio k).2⟩⟩

/-- **Remark 3** (p. 871), uniform form: quasi-squares of mass `s`, obtained from Theorem 8 for
`s⁻¹ μ`.  The constants depend only on `Cd`; the scale is `ρ_{s⁻¹μ}`. -/
theorem remark3 (Cd : ℝ≥0) :
    ∃ L a A : ℝ, 1 ≤ L ∧ 0 < a ∧ 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ s : ℝ, 0 < s → ∃ R : ℕ → Box, IsQuasiSquarePartition μ (ENNReal.ofReal s⁻¹ • μ) s L a A R :=
          by
  obtain ⟨L, a, A, hL, ha, hA, h8⟩ := theorem8 Cd
  refine ⟨L, a, A, hL, ha, hA, fun μ hμ s hs ↦ ?_⟩
  have hc0 : ENNReal.ofReal s⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hs)).ne'
  obtain ⟨R, hR⟩ := h8 _ (hμ.smul hc0 ENNReal.ofReal_ne_top)
  refine ⟨R, ⟨hR.ratio, hR.pairwise_disjoint, hR.iUnion_eq, fun k ↦ ?_, hR.ball_subset,
    hR.subset_closedBall⟩⟩
  have h1 := hR.measure_eq k
  rw [smul_apply, smul_eq_mul, ENNReal.ofReal_one, mul_comm] at h1
  rw [ENNReal.eq_inv_of_mul_eq_one_left h1, ENNReal.ofReal_inv_of_pos hs, inv_inv]

namespace IsQuasiSquarePartition

variable {μ ν : Measure ℂ} {s L a A : ℝ} {R : ℕ → Box}

theorem centre_mem (hP : IsQuasiSquarePartition μ ν s L a A R) (k : ℕ) :
    (R k).centre ∈ (R k).toSet :=
  Box.centre_mem_toSet (hP.ratio k).1 (hP.ratio k).2.1

/-- (a) of Theorem 8: `μ = Σ_k μ|R_k`. -/
theorem sum_restrict (hP : IsQuasiSquarePartition μ ν s L a A R) :
    Measure.sum (fun k ↦ μ.restrict (R k).toSet) = μ := by
  rw [← Measure.restrict_iUnion hP.pairwise_disjoint (fun k ↦ (R k).measurableSet_toSet),
    hP.iUnion_eq, Measure.restrict_univ]

/-- The centres are `a`-separated at the scale `ρ_ν`. -/
theorem separated (hP : IsQuasiSquarePartition μ ν s L a A R) :
    ∀ k l, k ≠ l → a * max (massRadius ν (R k).centre) (massRadius ν (R l).centre) ≤
      dist (R k).centre (R l).centre := by
  intro k l hkl
  by_contra hlt
  push Not at hlt
  rcases le_total (massRadius ν (R k).centre) (massRadius ν (R l).centre) with h | h
  · rw [max_eq_right h] at hlt
    have h1 : (R k).centre ∈ (R l).toSet := hP.ball_subset l (by rw [mem_ball]; exact hlt)
    exact Set.disjoint_left.1 (hP.pairwise_disjoint hkl) (hP.centre_mem k) h1
  · rw [max_eq_left h] at hlt
    have h1 : (R l).centre ∈ (R k).toSet :=
      hP.ball_subset k (by rw [mem_ball, dist_comm]; exact hlt)
    exact Set.disjoint_left.1 (hP.pairwise_disjoint hkl) h1 (hP.centre_mem l)

end IsQuasiSquarePartition

end MMO
