/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Defs
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Decomposition

/-!
# Dyadic squares of the complex plane

The dyadic cubes of `Fin 2 → ℝ` of Tau Ceti, transported to `ℂ` by the volume preserving
equivalence `Complex.measurableEquivPi`: centre, side, the disc `Q* = D(c, 8ℓ)`, and the
Calderón–Zygmund squares of the indicator of a set, which are used in the sparse domination of
`FockTraces.Weighted.Sparse` (Stein, *Harmonic analysis*, Ch. V).
-/

open MeasureTheory Metric Set Complex TauCeti
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- A dyadic square is recorded by its level and its position. -/
abbrev DSquare : Type := ℤ × (Fin 2 → ℤ)

/-- The dyadic square of level `q.1` at position `q.2`, as a subset of `ℂ`. -/
def dyadicSquare (q : DSquare) : Set ℂ := measurableEquivPi ⁻¹' dyadicCube q.1 q.2

/-- The side `2 ^ q.1` of a dyadic square. -/
def squareSide (q : DSquare) : ℝ := 2 ^ q.1

/-- The centre of a dyadic square. -/
def squareCentre (q : DSquare) : ℂ :=
  ⟨((q.2 0 : ℝ) + 2⁻¹) * squareSide q, ((q.2 1 : ℝ) + 2⁻¹) * squareSide q⟩

/-- The disc `Q* = D(c, 8ℓ)` around a dyadic square. -/
def squareStar (q : DSquare) : Set ℂ := ball (squareCentre q) (8 * squareSide q)

/-- The Calderón–Zygmund squares of the indicator of `E` at height `1/8`. -/
def czSquares (E : Set ℂ) : Set DSquare :=
  calderonZygmundCubes ((measurableEquivPi.symm ⁻¹' E).indicator 1) 8⁻¹

/-- The side of a dyadic square is positive. -/
theorem squareSide_pos (q : DSquare) : 0 < squareSide q := zpow_pos two_pos _

/-- Dyadic squares are measurable. -/
theorem measurableSet_dyadicSquare (q : DSquare) : MeasurableSet (dyadicSquare q) :=
  measurableEquivPi.measurable (measurableSet_dyadicCube q.1 q.2)

private theorem volume_preimage_equivPi {s : Set (Fin 2 → ℝ)} (hs : MeasurableSet s) :
    volume (measurableEquivPi ⁻¹' s) = volume s :=
  volume_preserving_equiv_pi.measure_preimage hs.nullMeasurableSet

private theorem volume_dyadicSquare (q : DSquare) :
    volume (dyadicSquare q) = ENNReal.ofReal (squareSide q ^ 2) := by
  rw [dyadicSquare, volume_preimage_equivPi (measurableSet_dyadicCube q.1 q.2),
    volume_dyadicCube, Fintype.card_fin, squareSide]

/-- Dyadic squares have positive area. -/
theorem volume_dyadicSquare_pos (q : DSquare) : 0 < volume (dyadicSquare q) := by
  rw [volume_dyadicSquare]
  exact ENNReal.ofReal_pos.2 (pow_pos (squareSide_pos q) 2)

/-- Dyadic squares have finite area. -/
theorem volume_dyadicSquare_ne_top (q : DSquare) : volume (dyadicSquare q) ≠ ∞ := by
  rw [volume_dyadicSquare]
  exact ENNReal.ofReal_ne_top

/-- The area of `Q*` is `64π` times that of `Q`. -/
theorem volume_squareStar (q : DSquare) :
    volume (squareStar q) = ENNReal.ofReal (64 * Real.pi) * volume (dyadicSquare q) := by
  have h := squareSide_pos q
  rw [squareStar, Complex.volume_ball, volume_dyadicSquare,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    NNReal.coe_real_pi]
  congr 1
  ring

private theorem squareCentre_mem (q : DSquare) : squareCentre q ∈ dyadicSquare q := by
  have h : measurableEquivPi (squareCentre q) =
      fun i ↦ ((q.2 i : ℝ) + 2⁻¹) * 2 ^ q.1 := by
    ext i
    fin_cases i <;> rfl
  rw [dyadicSquare, mem_preimage, h]
  exact centre_mem_dyadicCube q.1 q.2

/-- A point of a square is within one side length of its centre. -/
theorem dist_squareCentre_le {q : DSquare} {z : ℂ} (hz : z ∈ dyadicSquare q) :
    dist z (squareCentre q) ≤ squareSide q := by
  have h := dyadicCube_subset_closedBall q.1 q.2 hz
  rw [mem_closedBall, dist_pi_le_iff (by positivity)] at h
  have h0 : |z.re - (squareCentre q).re| ≤ squareSide q / 2 := h 0
  have h1 : |z.im - (squareCentre q).im| ≤ squareSide q / 2 := h 1
  rw [dist_eq]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [sub_re, sub_im]
  linarith

/-- A square lies in its disc `Q*`. -/
theorem dyadicSquare_subset_squareStar (q : DSquare) : dyadicSquare q ⊆ squareStar q := by
  intro z hz
  have := squareSide_pos q
  exact mem_ball.2 ((dist_squareCentre_le hz).trans_lt (by linarith))

/-- For a smaller square `P ⊆ Q`, the disc `P*` lies in `Q*`. -/
theorem squareStar_subset {p q : DSquare} (h : dyadicSquare p ⊆ dyadicSquare q)
    (hl : p.1 < q.1) : squareStar p ⊆ squareStar q := by
  refine ball_subset_ball' ?_
  have hd := dist_squareCentre_le (h (squareCentre_mem p))
  have hs : squareSide p * 2 ≤ squareSide q := by
    rw [squareSide, squareSide, ← zpow_add_one₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by omega)
  have := squareSide_pos p
  linarith

variable {E : Set ℂ} {q p : DSquare}

/-- The set `E`, seen in `Fin 2 → ℝ`, meets a dyadic cube in the measure in which `E` meets the
dyadic square. -/
private theorem volume_inter_dyadicCube (hE : MeasurableSet E) (p : DSquare) :
    volume (measurableEquivPi.symm ⁻¹' E ∩ dyadicCube p.1 p.2) =
      volume (E ∩ dyadicSquare p) := by
  rw [← volume_preimage_equivPi ((measurableEquivPi.symm.measurable hE).inter
    (measurableSet_dyadicCube p.1 p.2)), preimage_inter, dyadicSquare]
  congr 2
  ext z
  simp

private theorem setLIntegral_indicator_dyadicCube (hE : MeasurableSet E) (p : DSquare) :
    ∫⁻ x in dyadicCube p.1 p.2, (measurableEquivPi.symm ⁻¹' E).indicator 1 x =
      volume (E ∩ dyadicSquare p) := by
  rw [lintegral_indicator_one (measurableEquivPi.symm.measurable hE),
    Measure.restrict_apply' (measurableSet_dyadicCube _ _), volume_inter_dyadicCube hE]

/-- The Calderón–Zygmund squares of a small subset of `Q` are smaller than `Q` and lie in
it. -/
theorem czSquares_subset (hE : MeasurableSet E) (hsub : E ⊆ dyadicSquare q)
    (hvol : volume E ≤ volume (dyadicSquare q) / 16) (hp : p ∈ czSquares E) :
    dyadicSquare p ⊆ dyadicSquare q ∧ p.1 < q.1 := by
  have hq : ⨍⁻ x in dyadicCube q.1 q.2, (measurableEquivPi.symm ⁻¹' E).indicator 1 x ≤
      (8⁻¹ : ℝ≥0∞) := by
    rw [setLAverage_eq, setLIntegral_indicator_dyadicCube hE, inter_eq_left.2 hsub,
      volume_dyadicCube, Fintype.card_fin]
    rw [volume_dyadicSquare] at hvol
    refine ENNReal.div_le_of_le_mul (hvol.trans ?_)
    rw [ENNReal.div_eq_inv_mul, squareSide]
    exact mul_le_mul_left (ENNReal.inv_le_inv.2 (by norm_num)) _
  have hind : (dyadicCube q.1 q.2).indicator ((measurableEquivPi.symm ⁻¹' E).indicator
      (1 : (Fin 2 → ℝ) → ℝ≥0∞)) = (measurableEquivPi.symm ⁻¹' E).indicator 1 := by
    refine indicator_eq_self.2 fun x hx ↦ ?_
    have hxE : x ∈ measurableEquivPi.symm ⁻¹' E := support_indicator_subset hx
    have h := hsub hxE
    rwa [dyadicSquare, mem_preimage, MeasurableEquiv.apply_symm_apply] at h
  have hp' : p ∈ calderonZygmundCubes ((dyadicCube q.1 q.2).indicator
      ((measurableEquivPi.symm ⁻¹' E).indicator 1)) 8⁻¹ := by
    rw [hind]
    exact hp
  have hpq := dyadicCube_subset_of_mem_calderonZygmundCubes_indicator hq hp'
  have hsq : dyadicSquare p ⊆ dyadicSquare q := preimage_mono hpq
  refine ⟨hsq, lt_of_not_ge fun hle ↦ ?_⟩
  have h := measure_mono (μ := volume) hpq
  rw [volume_dyadicCube, volume_dyadicCube, Fintype.card_fin,
    ENNReal.ofReal_le_ofReal_iff (by positivity),
    pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero,
    zpow_le_zpow_iff_right₀ one_lt_two] at h
  have h1 : p.1 = q.1 := le_antisymm h hle
  obtain ⟨x, hx⟩ := dyadicCube_nonempty p.1 p.2
  have h2 : p.2 = q.2 := by
    have hxq := mem_dyadicCube.1 (hpq hx)
    rwa [← h1, mem_dyadicCube.1 hx] at hxq
  obtain rfl : p = q := Prod.ext h1 h2
  exact (lt_setLAverage_of_mem_calderonZygmundCubes hp).not_ge hq

/-- The set fills at most half of each of its Calderón–Zygmund squares. -/
theorem volume_inter_czSquares_le (hE : MeasurableSet E) (hp : p ∈ czSquares E) :
    volume (E ∩ dyadicSquare p) ≤ volume (dyadicSquare p) / 2 := by
  have h := setLAverage_le_of_mem_calderonZygmundCubes hp
  rw [setLAverage_eq, setLIntegral_indicator_dyadicCube hE, volume_dyadicCube, Fintype.card_fin,
    ENNReal.div_le_iff (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top] at h
  refine h.trans_eq ?_
  have h48 : (2 : ℝ≥0∞) ^ 2 * 8⁻¹ = 2⁻¹ := by
    rw [show (8 : ℝ≥0∞) = 2 ^ 2 * 2 by norm_num,
      ENNReal.mul_inv (.inr ENNReal.ofNat_ne_top) (.inr two_ne_zero), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [h48, volume_dyadicSquare, squareSide, ENNReal.div_eq_inv_mul]

/-- Calderón–Zygmund squares are pairwise disjoint. -/
theorem pairwiseDisjoint_czSquares (E : Set ℂ) :
    (czSquares E).PairwiseDisjoint dyadicSquare :=
  fun _ hp _ hp' hne ↦ (pairwiseDisjoint_calderonZygmundCubes hp hp' hne).preimage _

/-- The total area of the Calderón–Zygmund squares is at most `8 |E|`. -/
theorem tsum_volume_czSquares_le (hE : MeasurableSet E) :
    ∑' p : czSquares E, volume (dyadicSquare p) ≤ 8 * volume E := by
  have hterm (p : czSquares E) :
      volume (dyadicSquare p) ≤ 8 * volume (E ∩ dyadicSquare p) := by
    have h := mul_volume_lt_volume_inter_of_mem_calderonZygmundCubes_indicator
      (measurableEquivPi.symm.measurable hE).nullMeasurableSet p.property
    rw [volume_inter_dyadicCube hE, volume_dyadicCube, Fintype.card_fin] at h
    rw [volume_dyadicSquare, squareSide]
    have h' := mul_le_mul_right h.le 8
    rwa [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul] at h'
  refine (tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left]
  gcongr
  rw [← measure_biUnion (Set.to_countable _)
    ((pairwiseDisjoint_czSquares E).mono fun _ ↦ inter_subset_right)
    fun p _ ↦ hE.inter (measurableSet_dyadicSquare p)]
  exact measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_left)

/-- The Calderón–Zygmund squares cover the set up to a null set. -/
theorem ae_mem_biUnion_czSquares (hE : MeasurableSet E) (hfin : volume E ≠ ∞) :
    ∀ᵐ x, x ∈ E → x ∈ ⋃ p ∈ czSquares E, dyadicSquare p := by
  have hA : MeasurableSet (measurableEquivPi.symm ⁻¹' E) := measurableEquivPi.symm.measurable hE
  have hint : ∫⁻ x, (measurableEquivPi.symm ⁻¹' E).indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) x ^
      (1 : ℝ) ≠ ∞ := by
    simp_rw [ENNReal.rpow_one]
    rw [lintegral_indicator_one hA, ← volume_preimage_equivPi hA]
    refine ne_of_eq_of_ne ?_ hfin
    congr 1
    ext z
    simp
  have h := ae_le_of_forall_notMem_calderonZygmundCubes (t := 8⁻¹)
    (measurable_one.indicator hA).aemeasurable le_rfl hint (by norm_num)
  filter_upwards [volume_preserving_equiv_pi.quasiMeasurePreserving.ae h] with x hx hxE
  by_contra hnot
  have h1 := hx fun p hp hxp ↦ hnot (mem_biUnion hp hxp)
  rw [indicator_of_mem (show measurableEquivPi x ∈ measurableEquivPi.symm ⁻¹' E by
    rwa [mem_preimage, MeasurableEquiv.symm_apply_apply]), Pi.one_apply] at h1
  exact h1.not_gt (ENNReal.inv_lt_one.2 (by norm_num))

end FockTraces
