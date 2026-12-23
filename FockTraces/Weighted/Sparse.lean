/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Weighted.Squares
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Operator
public import TauCeti.MeasureTheory.Integral.MaximalFunction.Doubling
import MarcoMassanedaOrtega.Integrals

/-!
# Sparse domination of Calderón–Zygmund operators

If `T` is a Calderón–Zygmund operator on `L²(ℂ)`, `f ∈ L²` and `Q` is a dyadic square, then a.e.
on `Q` the function `|T(f 1_{Q*})|` is bounded by a sum `C ∑ ⟨|f|⟩_{P*} 1_P` over a family of
squares `P ⊆ Q` which have pairwise disjoint subsets `E_P` of at least half their area.

This is the first half of the proof of the weighted bound quoted by the paper from E. M. Stein,
*Harmonic analysis*, Chapter V.  The recursion step uses the weak type `(1,1)` bounds of `T` and of
the maximal function, the Calderón–Zygmund squares of the bad set, and the smoothness of the kernel;
the bound follows by iterating it over the generations of squares.

## Implementation notes

Differences from the written proof, none of them in the statement proved.

* The tail of the kernel is summed over dyadic annuli centred at the centre of `P`, not at the
  auxiliary point `x'`; all the discs of radius at least `8ℓ_P` about this centre contain `x'`.
* One constant `A` serves for the bad sets of `Q` and of its children.
* The case `⟨|f|⟩_{Q*} = 0`, in which the weak type estimate says nothing, is treated separately.
* The sparse family is indexed by pairs (generation, square), and `E_P` is `P` minus the union of
  the next generation; it is not needed that different generations have different squares.
-/

open MeasureTheory Metric Set Complex TauCeti MMO
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- The function `f 1_s`, as an element of `L²`. -/
def cutoffLp (f : Lp ℂ 2 (volume : Measure ℂ)) (s : Set ℂ) (hs : MeasurableSet s) :
    Lp ℂ 2 (volume : Measure ℂ) :=
  ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp _

/-- The average `⟨|f|⟩_{Q*}`. -/
def starAverage (f : ℂ → ℂ) (q : DSquare) : ℝ≥0∞ := ⨍⁻ z in squareStar q, ‖f z‖ₑ

/-- The function `f 1_{Q*}`, as an element of `L²`. -/
abbrev cutStar (f : Lp ℂ 2 (volume : Measure ℂ)) (q : DSquare) : Lp ℂ 2 (volume : Measure ℂ) :=
  cutoffLp f (squareStar q) measurableSet_ball

/-- `cutoffLp f s` is a.e. equal to `f 1_s`. -/
theorem coeFn_cutoffLp (f : Lp ℂ 2 (volume : Measure ℂ)) {s : Set ℂ} (hs : MeasurableSet s) :
    cutoffLp f s hs =ᵐ[volume] s.indicator f :=
  MemLp.coeFn_toLp _

/-- Lebesgue measure on `ℂ` is doubling with constant `4`. -/
private theorem isDoubling_volume_complex : IsDoubling (volume : Measure ℂ) 4 := by
  refine isDoubling_iff.2 fun x r ↦ ?_
  rcases le_or_gt r 0 with hr | _
  · rw [ball_eq_empty.2 (by linarith)]
    simp
  · rw [Complex.volume_ball, Complex.volume_ball, ENNReal.ofReal_mul zero_le_two, mul_pow,
      ← mul_assoc]
    norm_num

private theorem volume_squareStar_ne_zero (q : DSquare) : volume (squareStar q) ≠ 0 :=
  (measure_ball_pos volume _ (by linarith [squareSide_pos q])).ne'

private theorem lintegral_enorm_cutStar (f : Lp ℂ 2 (volume : Measure ℂ)) (q : DSquare) :
    ∫⁻ z, ‖cutStar f q z‖ₑ = volume (squareStar q) * starAverage f q := by
  have hfin : volume (squareStar q) ≠ ∞ := measure_ball_lt_top.ne
  rw [starAverage, measure_mul_setLAverage _ hfin,
    ← lintegral_indicator (show MeasurableSet (squareStar q) from measurableSet_ball)]
  refine lintegral_congr_ae ?_
  filter_upwards [coeFn_cutoffLp f (s := squareStar q) measurableSet_ball] with z hz
  rw [hz, eNorm_indicator_eq_indicator_eNorm]

private theorem starAverage_ne_top (f : Lp ℂ 2 (volume : Measure ℂ)) (q : DSquare) :
    starAverage f q ≠ ∞ := by
  have hfin : IsFiniteMeasure ((volume : Measure ℂ).restrict (squareStar q)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have h : Integrable f ((volume : Measure ℂ).restrict (squareStar q)) :=
    ((Lp.memLp f).restrict (squareStar q)).integrable one_le_two
  rw [starAverage, setLAverage_eq]
  exact ENNReal.div_ne_top h.hasFiniteIntegral.ne (volume_squareStar_ne_zero q)

/-- A weak type estimate at the height `A ⟨|f|⟩_{Q*}` gives a set of small measure. -/
private theorem volume_le_of_weak {A B : ℝ≥0} (hAB : 2048 * Real.pi * B ≤ A) (hA : 0 < A)
    {a : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ∞) (q : DSquare) {s : Set ℂ}
    (h : A * a * volume s ≤ B * (volume (squareStar q) * a)) :
    volume s ≤ volume (dyadicSquare q) / 32 := by
  have h1 : (A : ℝ≥0∞) * volume s ≤ B * volume (squareStar q) := by
    refine (ENNReal.mul_le_mul_iff_left ha ha').1 ?_
    calc (A : ℝ≥0∞) * volume s * a = A * a * volume s := by ring
      _ ≤ B * (volume (squareStar q) * a) := h
      _ = B * volume (squareStar q) * a := by ring
  have h2 : (B : ℝ≥0∞) * ENNReal.ofReal (64 * Real.pi) ≤ A / 32 := by
    rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))]
    have h3 : ENNReal.ofReal (B * (64 * Real.pi) * 32) ≤ ENNReal.ofReal A :=
      ENNReal.ofReal_le_ofReal (by linarith)
    rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul B.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat] at h3
  refine (ENNReal.mul_le_mul_iff_right (a := (A : ℝ≥0∞)) (by simpa using hA.ne')
    ENNReal.coe_ne_top).1 (h1.trans ?_)
  rw [volume_squareStar, ← mul_assoc]
  refine (mul_le_mul_left h2 _).trans_eq ?_
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  ring

variable {T : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ)} {K : ℂ → ℂ → ℂ}
  {C : ℝ≥0} {δ : ℝ}

/-- The sets where `|T(f 1_{Q*})|` or the maximal function of `f 1_{Q*}` exceed a large multiple of
`⟨|f|⟩_{Q*}` have small measure. -/
private theorem exists_bad_sets (hT : HasStandardKernel T K C δ) :
    ∃ A : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure ℂ)) (q : DSquare),
      volume {x | A * starAverage f q < ‖T (cutStar f q) x‖ₑ} ≤ volume (dyadicSquare q) / 32 ∧
      volume {x | A * starAverage f q < uncenteredMaximalFunction volume (cutStar f q) x} ≤
        volume (dyadicSquare q) / 32 := by
  obtain ⟨B, hB⟩ := hT.exists_mul_volume_lt_enorm_le
  set A : ℝ≥0 := (2048 * Real.pi * (B + 16)).toNNReal
  have hA0 : (0 : ℝ) < 2048 * Real.pi * (B + 16) := by
    have := Real.pi_pos
    positivity
  have hA : (A : ℝ) = 2048 * Real.pi * (B + 16) := Real.coe_toNNReal _ hA0.le
  have hApos : 0 < A := Real.toNNReal_pos.2 hA0
  refine ⟨A, fun f q ↦ ?_⟩
  rcases eq_or_ne (starAverage f q) 0 with ha | ha
  · have h0 : cutStar f q = 0 := by
      rw [Lp.eq_zero_iff_ae_eq_zero]
      have h := lintegral_enorm_cutStar f q
      rw [ha, mul_zero, lintegral_eq_zero_iff' (Lp.aestronglyMeasurable _).eNorm] at h
      filter_upwards [h] with z hz
      simpa using hz
    constructor
    · have h : ∀ᵐ x, ¬ (A * starAverage f q < ‖T (cutStar f q) x‖ₑ) := by
        rw [h0, map_zero]
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with x hx
        rw [hx]
        simp
      rw [ae_iff] at h
      simp only [not_not] at h
      rw [h]
      exact zero_le
    · have h : ∀ x, uncenteredMaximalFunction volume (cutStar f q) x = 0 := by
        intro x
        refine nonpos_iff_eq_zero.1 ((uncenteredMaximalFunction_le_eLpNormEssSup volume _ x).trans
          ?_)
        rw [h0, eLpNormEssSup_congr_ae (Lp.coeFn_zero _ _ _), eLpNormEssSup_zero]
      simp [h]
  · constructor
    · refine volume_le_of_weak (B := B) ?_ hApos ha (starAverage_ne_top f q) q ?_
      · rw [hA]
        have := Real.pi_pos
        nlinarith
      · refine (hB _ _).trans_eq ?_
        rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _), lintegral_enorm_cutStar]
    · refine volume_le_of_weak (B := 16) ?_ hApos ha (starAverage_ne_top f q) q ?_
      · rw [hA]
        have := Real.pi_pos
        push_cast
        nlinarith [B.coe_nonneg]
      · refine (mul_meas_lt_uncenteredMaximalFunction_le isDoubling_volume_complex _ _).trans_eq ?_
        rw [lintegral_enorm_cutStar]
        norm_num

/-- The integral of `g(y) |y - c|^{-2-δ}` outside `D(c, r)` is controlled by the averages of `g`
on the larger discs. -/
private theorem setLIntegral_compl_ball_le {g : ℂ → ℝ≥0∞} {c : ℂ} {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) {a : ℝ≥0∞}
    (h : ∀ ρ, r ≤ ρ → ∫⁻ y in ball c ρ, g y ≤ volume (ball c ρ) * a) :
    ∫⁻ y in (ball c r)ᶜ, g y * ENNReal.ofReal (dist y c ^ (-(2 + δ))) ≤
      ENNReal.ofReal (4 * Real.pi * r ^ (-δ)) * (1 - ENNReal.ofReal (2 ^ (-δ)))⁻¹ * a := by
  set A : ℕ → Set ℂ := fun j ↦ ball c (2 ^ (j + 1) * r) \ ball c (2 ^ j * r)
  have hcover : (ball c r)ᶜ ⊆ ⋃ j, A j := by
    intro y hy
    have hy' : r ≤ dist y c := not_lt.1 hy
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near ((one_le_div hr).2 hy') one_lt_two
    rw [le_div_iff₀ hr] at hj
    rw [div_lt_iff₀ hr] at hj'
    exact mem_iUnion.2 ⟨j, mem_ball.2 hj', not_lt.2 hj⟩
  have hterm : ∀ j : ℕ, ∫⁻ y in A j, g y * ENNReal.ofReal (dist y c ^ (-(2 + δ))) ≤
      ENNReal.ofReal (4 * Real.pi * r ^ (-δ)) * ENNReal.ofReal (2 ^ (-δ)) ^ j * a := by
    intro j
    set s : ℝ := 2 ^ j * r with hs
    have hs0 : 0 < s := by positivity
    have hrs : r ≤ 2 ^ (j + 1) * r := le_mul_of_one_le_left hr.le (one_le_pow₀ one_le_two)
    calc ∫⁻ y in A j, g y * ENNReal.ofReal (dist y c ^ (-(2 + δ)))
        ≤ ∫⁻ y in A j, g y * ENNReal.ofReal (s ^ (-(2 + δ))) := by
          refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ ?_
          gcongr g y * ENNReal.ofReal ?_
          exact Real.rpow_le_rpow_of_nonpos hs0 (not_lt.1 hy.2) (by linarith)
      _ = (∫⁻ y in A j, g y) * ENNReal.ofReal (s ^ (-(2 + δ))) :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ ≤ (volume (ball c (2 ^ (j + 1) * r)) * a) * ENNReal.ofReal (s ^ (-(2 + δ))) := by
          gcongr
          exact (lintegral_mono_set sdiff_subset).trans (h _ hrs)
      _ = ENNReal.ofReal (4 * Real.pi * r ^ (-δ)) * ENNReal.ofReal (2 ^ (-δ)) ^ j * a := by
          have hreal : (2 ^ (j + 1) * r) ^ 2 * Real.pi * s ^ (-(2 + δ)) =
              4 * Real.pi * r ^ (-δ) * (2 ^ (-δ)) ^ j := by
            have h2 : (2 ^ (j + 1) * r) = 2 * s := by rw [hs]; ring
            have h3 : s ^ (-(2 + δ)) = (s ^ 2)⁻¹ * s ^ (-δ) := by
              rw [neg_add, Real.rpow_add hs0, Real.rpow_neg hs0.le, Real.rpow_two]
            have h4 : s ^ (-δ) = (2 ^ (-δ)) ^ j * r ^ (-δ) := by
              rw [hs, Real.mul_rpow (by positivity) hr.le, Real.rpow_pow_comm zero_le_two]
            rw [h2, h3, h4]
            field_simp
            ring
          have hvol : volume (ball c (2 ^ (j + 1) * r)) =
              ENNReal.ofReal ((2 ^ (j + 1) * r) ^ 2 * Real.pi) := by
            rw [volume_ball_eq_ofReal c (by positivity), mul_comm Real.pi]
          rw [hvol, mul_right_comm, ← ENNReal.ofReal_mul (by positivity), hreal,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
  calc ∫⁻ y in (ball c r)ᶜ, g y * ENNReal.ofReal (dist y c ^ (-(2 + δ)))
      ≤ ∑' j, ∫⁻ y in A j, g y * ENNReal.ofReal (dist y c ^ (-(2 + δ))) :=
        (lintegral_mono_set hcover).trans (lintegral_iUnion_le _ _)
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (4 * Real.pi * r ^ (-δ)) * ENNReal.ofReal (2 ^ (-δ)) ^ j * a :=
        tsum_le_tsum hterm
    _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- The difference of the kernel at two points of a square `P`, seen from outside `P*`. -/
private theorem norm_kernel_sub_le (hT : HasStandardKernel T K C δ) {y ξ x c : ℂ} {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hξ : dist ξ c ≤ ℓ) (hx : dist x c ≤ ℓ) (hy : 8 * ℓ ≤ dist y c) :
    ‖K ξ y - K x y‖ ≤ C * (8 / 7) ^ (2 + δ) * dist ξ x ^ δ * dist y c ^ (-(2 + δ)) := by
  have hδ := hT.exponent_pos
  have hdξx : dist ξ x ≤ 2 * ℓ := by
    have := dist_triangle_right ξ x c
    linarith
  have hyξ : 7 / 8 * dist y c ≤ dist y ξ := by
    have := dist_triangle y ξ c
    linarith
  have hyc0 : 0 < dist y c := lt_of_lt_of_le (by positivity) hy
  have h2 : 2 * dist ξ x < dist y ξ := by linarith
  have h := hT.norm_sub_add_norm_sub_le y ξ x h2
  rw [Complex.finrank_real_complex, Nat.cast_ofNat] at h
  refine (le_add_of_nonneg_left (norm_nonneg _)).trans (h.trans ?_)
  have h78 : dist y ξ ^ (-(2 + δ)) ≤ (7 / 8 * dist y c) ^ (-(2 + δ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hyξ (by linarith)
  have h87 : (7 / 8 * dist y c) ^ (-(2 + δ)) = (8 / 7) ^ (2 + δ) * dist y c ^ (-(2 + δ)) := by
    rw [Real.mul_rpow (by norm_num) dist_nonneg, Real.rpow_neg (by norm_num),
      ← Real.inv_rpow (by norm_num), inv_div]
  rw [div_eq_mul_inv, ← Real.rpow_neg dist_nonneg]
  calc (C : ℝ) * dist ξ x ^ δ * dist y ξ ^ (-(2 + δ))
      ≤ C * dist ξ x ^ δ * ((8 / 7) ^ (2 + δ) * dist y c ^ (-(2 + δ))) := by
        rw [← h87]
        gcongr
    _ = C * (8 / 7) ^ (2 + δ) * dist ξ x ^ δ * dist y c ^ (-(2 + δ)) := by ring

/-- The oscillation on a square `P` of `T g`, for `g` vanishing on `P*`. -/
private theorem exists_enorm_integral_sub_le (hT : HasStandardKernel T K C δ) :
    ∃ B : ℝ≥0, ∀ (p : DSquare) (g : Lp ℂ 2 (volume : Measure ℂ)),
      (∀ᵐ y, y ∈ squareStar p → g y = 0) → ∀ (a : ℝ≥0∞),
      (∀ ρ, 8 * squareSide p ≤ ρ →
        ∫⁻ y in ball (squareCentre p) ρ, ‖g y‖ₑ ≤ volume (ball (squareCentre p) ρ) * a) →
      ∀ ξ ∈ dyadicSquare p, ∀ x ∈ dyadicSquare p,
        ‖(∫ y, K ξ y • g y) - ∫ y, K x y • g y‖ₑ ≤ B * a := by
  have hδ := hT.exponent_pos
  set c₀ : ℝ := C * (8 / 7) ^ (2 + δ)
  set S : ℝ≥0∞ := (1 - ENNReal.ofReal (2 ^ (-δ)))⁻¹ with hS
  have hSfin : S ≠ ∞ := by
    refine ENNReal.inv_ne_top.2 (tsub_pos_of_lt ?_).ne'
    rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hδ)
  have hBfin : ENNReal.ofReal (c₀ * (4 * Real.pi)) * S ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfin
  refine ⟨(ENNReal.ofReal (c₀ * (4 * Real.pi)) * S).toNNReal,
    fun p g hg a ha ξ hξ x hx ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hBfin]
  set c := squareCentre p with hc
  set ℓ := squareSide p with hℓ
  have hℓ0 : 0 < ℓ := squareSide_pos p
  have hopen : IsOpen (squareStar p) := isOpen_ball
  have hξ' := dyadicSquare_subset_squareStar p hξ
  have hx' := dyadicSquare_subset_squareStar p hx
  have hdξ : dist ξ c ≤ ℓ := dist_squareCentre_le hξ
  have hdx : dist x c ≤ ℓ := dist_squareCentre_le hx
  have hdξx : dist ξ x ≤ 2 * ℓ := by
    have := dist_triangle_right ξ x c
    linarith
  set d : ℝ := dist ξ x
  have hpt : ∀ᵐ y, ‖K ξ y • g y - K x y • g y‖ₑ ≤ ENNReal.ofReal (c₀ * d ^ δ) *
      (ball c (8 * ℓ))ᶜ.indicator
        (fun y ↦ ‖g y‖ₑ * ENNReal.ofReal (dist y c ^ (-(2 + δ)))) y := by
    filter_upwards [hg] with y hy
    by_cases hyp : y ∈ ball c (8 * ℓ)
    · rw [hy (by rwa [squareStar, ← hc, ← hℓ])]
      simp
    rw [indicator_of_mem (mem_compl hyp)]
    have hK : ‖K ξ y - K x y‖ ≤ c₀ * d ^ δ * dist y c ^ (-(2 + δ)) :=
      norm_kernel_sub_le hT hℓ0 hdξ hdx (not_lt.1 hyp)
    calc ‖K ξ y • g y - K x y • g y‖ₑ = ‖K ξ y - K x y‖ₑ * ‖g y‖ₑ := by
          rw [← sub_smul, eNorm_smul]
      _ ≤ ENNReal.ofReal (c₀ * d ^ δ * dist y c ^ (-(2 + δ))) * ‖g y‖ₑ := by
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hK
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity)]
          ring
  rw [← integral_sub (hT.integrable_smul_of_isOpen hopen hg hξ')
    (hT.integrable_smul_of_isOpen hopen hg hx')]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae hpt).trans ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_ball.compl]
  refine (mul_le_mul_right (setLIntegral_compl_ball_le (by positivity) hδ ha) _).trans ?_
  rw [← hS, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr ENNReal.ofReal ?_ * S * a
  have h1 : d ^ δ * (8 * ℓ) ^ (-δ) ≤ 1 := by
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_le_one (by positivity)]
    exact Real.rpow_le_rpow dist_nonneg (by linarith) hδ.le
  calc c₀ * d ^ δ * (4 * Real.pi * (8 * ℓ) ^ (-δ))
      = c₀ * (4 * Real.pi) * (d ^ δ * (8 * ℓ) ^ (-δ)) := by ring
    _ ≤ c₀ * (4 * Real.pi) := mul_le_of_le_one_right (by positivity) h1

/-- `f 1_{Q*}` splits into `f 1_{P*}` and the part of `f` on `Q* \ P*`. -/
private theorem cutStar_eq_add (f : Lp ℂ 2 (volume : Measure ℂ)) {p q : DSquare}
    (h : squareStar p ⊆ squareStar q) :
    cutStar f q = cutStar f p + cutoffLp f (squareStar q \ squareStar p)
      (measurableSet_ball.diff measurableSet_ball) := by
  set g := cutoffLp f (squareStar q \ squareStar p) (measurableSet_ball.diff measurableSet_ball)
    with hg
  refine Lp.ext ?_
  filter_upwards [coeFn_cutoffLp f (s := squareStar q) measurableSet_ball,
    coeFn_cutoffLp f (s := squareStar p) measurableSet_ball,
    coeFn_cutoffLp f (s := squareStar q \ squareStar p)
      (measurableSet_ball.diff measurableSet_ball),
    Lp.coeFn_add (cutStar f p) g] with y h1 h2 h3 h4
  rw [h4, Pi.add_apply, h1, h2, hg, h3]
  by_cases hyp : y ∈ squareStar p
  · rw [indicator_of_mem (h hyp), indicator_of_mem hyp,
      indicator_of_notMem (show y ∉ squareStar q \ squareStar p from fun h ↦ h.2 hyp), add_zero]
  by_cases hyq : y ∈ squareStar q
  · rw [indicator_of_mem hyq, indicator_of_notMem hyp,
      indicator_of_mem (show y ∈ squareStar q \ squareStar p from ⟨hyq, hyp⟩), zero_add]
  · rw [indicator_of_notMem hyq, indicator_of_notMem hyp,
      indicator_of_notMem (show y ∉ squareStar q \ squareStar p from fun h ↦ hyq h.1), add_zero]

/-- A square which `E` fills at most half has a point outside `E` and outside a small set `B`,
at which a given a.e. property holds. -/
private theorem exists_mem_dyadicSquare_notMem (p : DSquare) {E B : Set ℂ}
    (hE : volume (E ∩ dyadicSquare p) ≤ volume (dyadicSquare p) / 2)
    (hB : volume B ≤ volume (dyadicSquare p) / 32) {R : ℂ → Prop} (hR : ∀ᵐ x, R x) :
    ∃ x ∈ dyadicSquare p, x ∉ E ∧ x ∉ B ∧ R x := by
  by_contra! hcon
  have hsub : dyadicSquare p ⊆ (E ∩ dyadicSquare p) ∪ B ∪ {x | ¬ R x} := by
    intro x hx
    by_cases hxE : x ∈ E
    · exact .inl (.inl ⟨hxE, hx⟩)
    by_cases hxB : x ∈ B
    · exact .inl (.inr hxB)
    exact .inr (hcon x hx hxE hxB)
  have hle : volume (dyadicSquare p) ≤
      volume (dyadicSquare p) / 2 + volume (dyadicSquare p) / 32 := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [ae_iff.1 hR, add_zero]
    exact (measure_union_le _ _).trans (add_le_add hE hB)
  refine hle.not_gt ?_
  calc volume (dyadicSquare p) / 2 + volume (dyadicSquare p) / 32
      < volume (dyadicSquare p) / 2 + volume (dyadicSquare p) / 2 := by
        refine ENNReal.add_lt_add_left
          (ENNReal.div_ne_top (volume_dyadicSquare_ne_top p) two_ne_zero) ?_
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        exact ENNReal.mul_lt_mul_left (volume_dyadicSquare_pos p).ne'
          (volume_dyadicSquare_ne_top p) (ENNReal.inv_lt_inv.2 (by norm_num))
    _ = volume (dyadicSquare p) := ENNReal.add_halves _

/-- The recursion step on one child `P` of `Q`: a.e. on `P`, `|T(f 1_{Q*})|` exceeds
`|T(f 1_{P*})|` by at most a multiple of `⟨|f|⟩_{Q*}`, if `E` contains the points of `Q` at which
`|T(f 1_{Q*})|` or the maximal function are large and `E` fills at most half of `P`. -/
private theorem ae_enorm_le_add_of_child (hT : HasStandardKernel T K C δ) {A B : ℝ≥0}
    (hA : ∀ (f : Lp ℂ 2 (volume : Measure ℂ)) (q : DSquare),
      volume {x | A * starAverage f q < ‖T (cutStar f q) x‖ₑ} ≤ volume (dyadicSquare q) / 32)
    (hB : ∀ (p : DSquare) (g : Lp ℂ 2 (volume : Measure ℂ)),
      (∀ᵐ y, y ∈ squareStar p → g y = 0) → ∀ (a : ℝ≥0∞),
      (∀ ρ, 8 * squareSide p ≤ ρ →
        ∫⁻ y in ball (squareCentre p) ρ, ‖g y‖ₑ ≤ volume (ball (squareCentre p) ρ) * a) →
      ∀ ξ ∈ dyadicSquare p, ∀ x ∈ dyadicSquare p,
        ‖(∫ y, K ξ y • g y) - ∫ y, K x y • g y‖ₑ ≤ B * a)
    {f : Lp ℂ 2 (volume : Measure ℂ)} {p q : DSquare} (hpq : dyadicSquare p ⊆ dyadicSquare q)
    (hlt : p.1 < q.1) {E : Set ℂ}
    (hEp : volume (E ∩ dyadicSquare p) ≤ volume (dyadicSquare p) / 2)
    (hE : ∀ x ∈ dyadicSquare q, x ∉ E → ‖T (cutStar f q) x‖ₑ ≤ A * starAverage f q ∧
      uncenteredMaximalFunction volume (cutStar f q) x ≤ A * starAverage f q) :
    ∀ᵐ x, x ∈ dyadicSquare p → ‖T (cutStar f q) x‖ₑ ≤
      ‖T (cutStar f p) x‖ₑ + (A + A * A + B * A : ℝ≥0) * starAverage f q := by
  set a := starAverage f q
  set F := T (cutStar f q) with hF
  set M := uncenteredMaximalFunction volume (cutStar f q)
  have hstar := squareStar_subset hpq hlt
  set g₂ := cutoffLp f (squareStar q \ squareStar p) (measurableSet_ball.diff measurableSet_ball)
    with hg₂
  have hFsplit : ∀ᵐ x, F x = T (cutStar f p) x + T g₂ x := by
    rw [hF, cutStar_eq_add f hstar, map_add]
    exact Lp.coeFn_add _ _
  have hg0 : ∀ᵐ y, y ∈ squareStar p → g₂ y = 0 := by
    filter_upwards [coeFn_cutoffLp f (s := squareStar q \ squareStar p)
      (measurableSet_ball.diff measurableSet_ball)] with y hy hyp
    rw [hg₂, hy, indicator_of_notMem (show y ∉ squareStar q \ squareStar p from fun h ↦ h.2 hyp)]
  have hrep : ∀ᵐ x, x ∈ squareStar p → T g₂ x = ∫ y, K x y • g₂ y :=
    hT.ae_apply_eq_integral_of_isOpen g₂ isOpen_ball hg0
  have hgood := hFsplit.and hrep
  -- a point of `P` outside all the bad sets
  obtain ⟨x', hx'p, hx'E, hx'bad, hx'split, hx'rep⟩ :=
    exists_mem_dyadicSquare_notMem p hEp (hA f p) hgood
  have hx'bad : ‖T (cutStar f p) x'‖ₑ ≤ A * starAverage f p := not_lt.1 hx'bad
  have hx'q : x' ∈ dyadicSquare q := hpq hx'p
  obtain ⟨hx'F, hx'M⟩ : ‖F x'‖ₑ ≤ A * a ∧ M x' ≤ A * a := hE x' hx'q hx'E
  have hx's := dyadicSquare_subset_squareStar p hx'p
  have hmax : ∀ ρ, 8 * squareSide p ≤ ρ → ∫⁻ y in ball (squareCentre p) ρ, ‖cutStar f q y‖ₑ ≤
      volume (ball (squareCentre p) ρ) * M x' := fun ρ hρ ↦
    setLIntegral_ball_le_measure_mul_uncenteredMaximalFunction measure_ball_lt_top.ne
      (ball_subset_ball hρ hx's)
  have havg : starAverage f p ≤ M x' := by
    have h : starAverage f p = ⨍⁻ y in squareStar p, ‖cutStar f q y‖ₑ := by
      refine setLAverage_congr_fun_ae measurableSet_ball ?_
      filter_upwards [coeFn_cutoffLp f (s := squareStar q) measurableSet_ball] with y hy hyp
      rw [hy, indicator_of_mem (hstar hyp)]
    rw [h]
    exact setLAverage_le_uncenteredMaximalFunction volume _ hx's
  have hx'1 : ‖T (cutStar f p) x'‖ₑ ≤ A * (A * a) :=
    hx'bad.trans (by gcongr; exact havg.trans hx'M)
  have hx'2 : ‖T g₂ x'‖ₑ ≤ A * a + A * (A * a) := by
    have h : T g₂ x' = F x' - T (cutStar f p) x' := by rw [hx'split]; ring
    rw [h]
    exact eNorm_sub_le.trans (add_le_add hx'F hx'1)
  have hg₂max : ∀ ρ, 8 * squareSide p ≤ ρ → ∫⁻ y in ball (squareCentre p) ρ, ‖g₂ y‖ₑ ≤
      volume (ball (squareCentre p) ρ) * M x' := by
    refine fun ρ hρ ↦ le_trans (lintegral_mono_ae (ae_restrict_of_ae ?_)) (hmax ρ hρ)
    filter_upwards [coeFn_cutoffLp f (s := squareStar q) measurableSet_ball,
      coeFn_cutoffLp f (s := squareStar q \ squareStar p)
        (measurableSet_ball.diff measurableSet_ball)] with y h1 h2
    rw [h1, hg₂, h2, eNorm_indicator_eq_indicator_eNorm, eNorm_indicator_eq_indicator_eNorm]
    exact indicator_le_indicator_of_subset sdiff_subset (fun _ ↦ zero_le) y
  filter_upwards [hgood] with x hx hxp
  have hxs := dyadicSquare_subset_squareStar p hxp
  have hosc := hB p g₂ hg0 (M x') hg₂max x hxp x' hx'p
  rw [← hx.2 hxs, ← hx'rep hx's] at hosc
  have hx2 : ‖T g₂ x‖ₑ ≤ A * a + A * (A * a) + B * (A * a) := by
    calc ‖T g₂ x‖ₑ = ‖T g₂ x' + (T g₂ x - T g₂ x')‖ₑ := by rw [add_sub_cancel]
      _ ≤ ‖T g₂ x'‖ₑ + ‖T g₂ x - T g₂ x'‖ₑ := eNorm_add_le _ _
      _ ≤ _ := add_le_add hx'2 (hosc.trans (by gcongr))
  rw [hx.1]
  refine (eNorm_add_le _ _).trans (add_le_add le_rfl (hx2.trans_eq ?_))
  push_cast
  ring

/-- **The recursion step** of the sparse domination: up to a set of squares of total area at most
half that of `Q`, the function `|T(f 1_{Q*})|` is bounded on `Q` by `C₀ ⟨|f|⟩_{Q*}`. -/
private theorem exists_sparse_step (hT : HasStandardKernel T K C δ) :
    ∃ C₀ : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure ℂ)) (q : DSquare), ∃ ch : Set DSquare,
      (∀ p ∈ ch, dyadicSquare p ⊆ dyadicSquare q ∧ p.1 < q.1) ∧
      ch.PairwiseDisjoint dyadicSquare ∧
      ∑' p : ch, volume (dyadicSquare p) ≤ volume (dyadicSquare q) / 2 ∧
      ∀ᵐ x, x ∈ dyadicSquare q →
        (∀ p ∈ ch, x ∈ dyadicSquare p →
          ‖T (cutStar f q) x‖ₑ ≤ ‖T (cutStar f p) x‖ₑ + C₀ * starAverage f q) ∧
        ((∀ p ∈ ch, x ∉ dyadicSquare p) → ‖T (cutStar f q) x‖ₑ ≤ C₀ * starAverage f q) := by
  obtain ⟨A, hA⟩ := exists_bad_sets hT
  obtain ⟨B, hB⟩ := exists_enorm_integral_sub_le hT
  refine ⟨A + A * A + B * A, fun f q ↦ ?_⟩
  set a := starAverage f q
  set F := T (cutStar f q)
  set M := uncenteredMaximalFunction volume (cutStar f q)
  set E : Set ℂ := dyadicSquare q ∩ ({x | A * a < ‖F x‖ₑ} ∪ {x | A * a < M x})
  have hEm : MeasurableSet E :=
    (measurableSet_dyadicSquare q).inter <|
      (measurableSet_lt measurable_const (Lp.stronglyMeasurable F).eNorm).union
        (measurableSet_lt measurable_const (measurable_uncenteredMaximalFunction _ _))
  have hEvol : volume E ≤ volume (dyadicSquare q) / 16 := by
    have h16 : volume (dyadicSquare q) / 32 + volume (dyadicSquare q) / 32 =
        volume (dyadicSquare q) / 16 := by
      rw [← two_mul, show (32 : ℝ≥0∞) = 2 * 16 by norm_num, ← mul_div_assoc,
        ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top]
    rw [← h16]
    exact (measure_mono inter_subset_right).trans
      ((measure_union_le _ _).trans (add_le_add (hA f q).1 (hA f q).2))
  have hEfin : volume E ≠ ∞ :=
    ne_top_of_le_ne_top (volume_dyadicSquare_ne_top q) (measure_mono inter_subset_left)
  have hch : ∀ p ∈ czSquares E, dyadicSquare p ⊆ dyadicSquare q ∧ p.1 < q.1 :=
    fun p hp ↦ czSquares_subset hEm inter_subset_left hEvol hp
  refine ⟨czSquares E, hch, pairwiseDisjoint_czSquares E, ?_, ?_⟩
  · refine (tsum_volume_czSquares_le hEm).trans ((mul_le_mul_right hEvol 8).trans_eq ?_)
    rw [← mul_div_assoc, show (16 : ℝ≥0∞) = 8 * 2 by norm_num,
      ENNReal.mul_div_mul_left _ _ (by norm_num) ENNReal.ofNat_ne_top]
  have hE (x : ℂ) (hxq : x ∈ dyadicSquare q) (hxE : x ∉ E) : ‖F x‖ₑ ≤ A * a ∧ M x ≤ A * a :=
    ⟨not_lt.1 fun h ↦ hxE ⟨hxq, .inl h⟩, not_lt.1 fun h ↦ hxE ⟨hxq, .inr h⟩⟩
  have hcubes : ∀ p ∈ czSquares E, ∀ᵐ x, x ∈ dyadicSquare p →
      ‖F x‖ₑ ≤ ‖T (cutStar f p) x‖ₑ + (A + A * A + B * A : ℝ≥0) * a := fun p hp ↦
    ae_enorm_le_add_of_child hT (fun f q ↦ (hA f q).1) hB (hch p hp).1 (hch p hp).2
      (volume_inter_czSquares_le hEm hp) hE
  have hall : ∀ᵐ x, ∀ p ∈ czSquares E, x ∈ dyadicSquare p →
      ‖F x‖ₑ ≤ ‖T (cutStar f p) x‖ₑ + (A + A * A + B * A : ℝ≥0) * a :=
    (ae_ball_iff (Set.to_countable _)).2 hcubes
  filter_upwards [hall, ae_mem_biUnion_czSquares hEm hEfin] with x hx hcov hxq
  refine ⟨hx, fun hnot ↦ ?_⟩
  have hxE : x ∉ E := fun h ↦ by
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hcov h)
    exact hnot p hp hxp
  refine (hE x hxq hxE).1.trans ?_
  gcongr
  exact le_self_add.trans le_self_add

/-- The squares of the `k`-th generation: the children, according to `ch`, of the squares of the
generation before, starting from `q`. -/
private def generation (ch : DSquare → Set DSquare) (q : DSquare) : ℕ → Set DSquare
  | 0 => {q}
  | k + 1 => ⋃ p ∈ generation ch q k, ch p

section Generation

variable {ch : DSquare → Set DSquare} {q : DSquare}
  (hch : ∀ p, ∀ r ∈ ch p, dyadicSquare r ⊆ dyadicSquare p)
  (hdisj : ∀ p, (ch p).PairwiseDisjoint dyadicSquare)

include hch hdisj in
private theorem pairwiseDisjoint_generation (k : ℕ) :
    (generation ch q k).PairwiseDisjoint dyadicSquare := by
  induction k with
  | zero => exact pairwiseDisjoint_singleton _ _
  | succ k ih =>
    intro p hp p' hp' hne
    obtain ⟨r, hr, hpr⟩ := mem_iUnion₂.1 hp
    obtain ⟨r', hr', hpr'⟩ := mem_iUnion₂.1 hp'
    rcases eq_or_ne r r' with rfl | hrr
    · exact hdisj r hpr hpr' hne
    · exact (ih hr hr' hrr).mono (hch r p hpr) (hch r' p' hpr')

include hch in
private theorem antitone_biUnion_generation :
    Antitone fun k ↦ ⋃ p ∈ generation ch q k, dyadicSquare p := by
  refine antitone_nat_of_succ_le fun k x hx ↦ ?_
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
  obtain ⟨r, hr, hpr⟩ := mem_iUnion₂.1 hp
  exact mem_biUnion hr (hch r p hpr hxp)

variable (hsum : ∀ p, ∑' r : ch p, volume (dyadicSquare r) ≤ volume (dyadicSquare p) / 2)

include hch hdisj hsum in
/-- The part of a square covered by the next generation is covered by its children, so it has at
most half of the area. -/
private theorem volume_inter_biUnion_generation_le {k : ℕ} {p : DSquare}
    (hp : p ∈ generation ch q k) :
    volume (dyadicSquare p ∩ ⋃ r ∈ generation ch q (k + 1), dyadicSquare r) ≤
      volume (dyadicSquare p) / 2 := by
  have hsub : dyadicSquare p ∩ ⋃ r ∈ generation ch q (k + 1), dyadicSquare r ⊆
      ⋃ r ∈ ch p, dyadicSquare r := by
    rintro x ⟨hxp, hxU⟩
    obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 hxU
    obtain ⟨p', hp', hrp'⟩ := mem_iUnion₂.1 hr
    rcases eq_or_ne p p' with rfl | hne
    · exact mem_biUnion hrp' hxr
    · exact (disjoint_left.1 (pairwiseDisjoint_generation hch hdisj k hp hp' hne) hxp
        (hch p' r hrp' hxr)).elim
  exact (measure_mono hsub).trans
    ((measure_biUnion_le _ (Set.to_countable _) _).trans (hsum p))

include hch hdisj hsum in
/-- The areas of the generations decay geometrically, so a.e. point lies outside one of them. -/
private theorem ae_exists_notMem_biUnion_generation :
    ∀ᵐ x, ∃ n, x ∉ ⋃ p ∈ generation ch q n, dyadicSquare p := by
  set U : ℕ → Set ℂ := fun k ↦ ⋃ p ∈ generation ch q k, dyadicSquare p with hU
  have hUvol (k : ℕ) : volume (U k) ≤ 2⁻¹ ^ k * volume (dyadicSquare q) := by
    induction k with
    | zero => simp [hU, generation]
    | succ k ih =>
      have hsub : U (k + 1) ⊆ ⋃ p ∈ generation ch q k, dyadicSquare p ∩ U (k + 1) := by
        intro x hx
        obtain ⟨p, hp, hxp⟩ :=
          mem_iUnion₂.1 (antitone_biUnion_generation hch (Nat.le_succ k) hx)
        exact mem_biUnion hp ⟨hxp, hx⟩
      calc volume (U (k + 1))
          ≤ ∑' p : generation ch q k, volume (dyadicSquare p ∩ U (k + 1)) :=
            (measure_mono hsub).trans (measure_biUnion_le _ (Set.to_countable _) _)
        _ ≤ ∑' p : generation ch q k, 2⁻¹ * volume (dyadicSquare p) := by
            refine tsum_le_tsum fun p ↦
              (volume_inter_biUnion_generation_le hch hdisj hsum p.property).trans_eq ?_
            rw [ENNReal.div_eq_inv_mul]
        _ = 2⁻¹ * volume (U k) := by
            rw [ENNReal.tsum_mul_left, hU, measure_biUnion (Set.to_countable _)
              (pairwiseDisjoint_generation hch hdisj k) fun p _ ↦ measurableSet_dyadicSquare p]
        _ ≤ 2⁻¹ * (2⁻¹ ^ k * volume (dyadicSquare q)) := by gcongr
        _ = 2⁻¹ ^ (k + 1) * volume (dyadicSquare q) := by rw [pow_succ']; ring
  have h0 : volume (⋂ n, U n) = 0 := by
    have hlim : Filter.Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ k * volume (dyadicSquare q))
        Filter.atTop (nhds 0) := by
      have h := ENNReal.Tendsto.mul_const (b := volume (dyadicSquare q))
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
          (ENNReal.inv_lt_one.2 (by norm_num : (1 : ℝ≥0∞) < 2)))
        (.inr (volume_dyadicSquare_ne_top q))
      rwa [zero_mul] at h
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim fun k ↦
      (measure_mono (iInter_subset _ k)).trans (hUvol k))
  filter_upwards [compl_mem_ae_iff.2 h0] with x hx
  simpa only [mem_compl_iff, mem_iInter, not_forall] using hx

include hch hdisj in
/-- The squares of all the generations, each minus the union of the next generation, are
pairwise disjoint. -/
private theorem pairwiseDisjoint_sdiff_generation :
    {i : ℕ × DSquare | i.2 ∈ generation ch q i.1}.PairwiseDisjoint
      fun i ↦ dyadicSquare i.2 \ ⋃ p ∈ generation ch q (i.1 + 1), dyadicSquare p := by
  have key : ∀ k p k' p', p' ∈ generation ch q k' → k < k' →
      Disjoint (dyadicSquare p \ ⋃ r ∈ generation ch q (k + 1), dyadicSquare r)
        (dyadicSquare p' \ ⋃ r ∈ generation ch q (k' + 1), dyadicSquare r) := by
    intro k p k' p' hp' hlt
    refine disjoint_left.2 fun x hx hx' ↦
      hx.2 (antitone_biUnion_generation hch (Nat.succ_le_of_lt hlt) ?_)
    exact mem_biUnion hp' hx'.1
  rintro ⟨k, p⟩ hp ⟨k', p'⟩ hp' hne
  rcases lt_trichotomy k k' with hlt | rfl | hlt
  · exact key k p k' p' hp' hlt
  · exact (pairwiseDisjoint_generation hch hdisj k hp hp' fun h ↦ hne (Prod.ext rfl h)).mono
      sdiff_subset sdiff_subset
  · exact (key k' p' k p hp hlt).symm

include hch hdisj in
/-- The iteration of the recursion step at one point: if `F p ≤ F r + c a p` on the children and
`F p ≤ c a p` outside them, then `F q` is bounded by the sparse sum of `a`. -/
private theorem le_mul_tsum_generation {F a : DSquare → ℝ≥0∞} {c : ℝ≥0∞} {x : ℂ}
    (hchild : ∀ p, x ∈ dyadicSquare p → ∀ r ∈ ch p, x ∈ dyadicSquare r → F p ≤ F r + c * a p)
    (hrest : ∀ p, x ∈ dyadicSquare p → (∀ r ∈ ch p, x ∉ dyadicSquare r) → F p ≤ c * a p)
    (hxq : x ∈ dyadicSquare q) {n : ℕ} (hn : x ∉ ⋃ p ∈ generation ch q n, dyadicSquare p) :
    F q ≤ c * ∑' i : {i : ℕ × DSquare | i.2 ∈ generation ch q i.1},
      (dyadicSquare i.val.2).indicator (fun _ ↦ a i.val.2) x := by
  set G := generation ch q
  -- the contribution of a generation
  set A : ℕ → ℝ≥0∞ := fun k ↦ ∑' p : G k, (dyadicSquare p).indicator (fun _ ↦ a p) x
  set R : ℕ → ℝ≥0∞ := fun k ↦ ∑' p : G k, (dyadicSquare p).indicator (fun _ ↦ F p) x
  have hstepR (k : ℕ) : R k ≤ c * A k + R (k + 1) := by
    by_cases hxU : x ∈ ⋃ p ∈ G k, dyadicSquare p
    swap
    · refine le_of_eq_of_le (tsum_eq_zero_iff.2 fun p ↦ ?_) zero_le
      exact indicator_of_notMem (fun h ↦ hxU (mem_biUnion p.property h)) _
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxU
    have hRk : R k = F p := by
      refine (tsum_eq_single (⟨p, hp⟩ : G k) fun p' hp' ↦ ?_).trans (indicator_of_mem hxp _)
      refine indicator_of_notMem (fun h ↦ ?_) _
      exact disjoint_left.1 (pairwiseDisjoint_generation hch hdisj k p'.property hp
        fun e ↦ hp' (Subtype.ext e)) h hxp
    have hAk : a p ≤ A k := by
      refine le_of_eq_of_le ?_ (le_tsum
        (fun p : G k ↦ (dyadicSquare p).indicator (fun _ ↦ a p) x) ⟨p, hp⟩)
      exact (indicator_of_mem (f := fun _ ↦ a p) hxp).symm
    rw [hRk]
    by_cases hc : ∃ r ∈ ch p, x ∈ dyadicSquare r
    · obtain ⟨r, hr, hxr⟩ := hc
      have hr' : r ∈ G (k + 1) := mem_biUnion hp hr
      have hRr : F r ≤ R (k + 1) := by
        refine le_of_eq_of_le ?_ (le_tsum
          (fun p : G (k + 1) ↦ (dyadicSquare p).indicator (fun _ ↦ F p) x) ⟨r, hr'⟩)
        exact (indicator_of_mem (f := fun _ ↦ F r) hxr).symm
      refine (hchild p hxp r hr hxr).trans ?_
      rw [add_comm]
      exact add_le_add (mul_le_mul_right hAk _) hRr
    · push Not at hc
      exact (hrest p hxp hc).trans ((mul_le_mul_right hAk _).trans le_self_add)
  have hiter (m : ℕ) : F q ≤ c * ∑ k ∈ Finset.range m, A k + R m := by
    induction m with
    | zero =>
      have h0 : R 0 = F q := by
        have hq : q ∈ G 0 := mem_singleton q
        refine (tsum_eq_single (⟨q, hq⟩ : G 0) fun p hp ↦ ?_).trans (indicator_of_mem hxq _)
        exact (hp (Subtype.ext p.property)).elim
      simp [h0]
    | succ m ih =>
      refine ih.trans ((add_le_add le_rfl (hstepR m)).trans_eq ?_)
      rw [Finset.sum_range_succ, mul_add, add_assoc]
  have hRn : R n = 0 :=
    tsum_eq_zero_iff.2 fun p ↦
      indicator_of_notMem (fun h ↦ hn (mem_biUnion p.property h)) _
  refine (hiter n).trans ?_
  rw [hRn, add_zero]
  gcongr
  refine (sum_le_tsum _).trans_eq ?_
  refine Eq.trans ?_ ((Equiv.subtypeProdEquivSigmaSubtype fun k p ↦ p ∈ G k).symm.tsum_eq
    fun i : {i : ℕ × DSquare // i.2 ∈ G i.1} ↦
      (dyadicSquare i.val.2).indicator (fun _ ↦ a i.val.2) x)
  exact (tsum_sigma' fun c : (k : ℕ) × G k ↦
    (dyadicSquare c.2.val).indicator (fun _ ↦ a c.2.val) x).symm

end Generation

/-- **Sparse domination.** On a square `Q` the function `|T(f 1_{Q*})|` is bounded by
`C₀ ∑ ⟨|f|⟩_{P*} 1_P`, the sum being over a family of squares `P` which have pairwise disjoint
subsets `E_P` of at least half their area. The squares are indexed by their generation. -/
theorem exists_sparse_bound (hT : HasStandardKernel T K C δ) :
    ∃ C₀ : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure ℂ)) (q : DSquare),
      ∃ (S : Set (ℕ × DSquare)) (E : ℕ × DSquare → Set ℂ),
      (∀ i, MeasurableSet (E i)) ∧ (∀ i, E i ⊆ dyadicSquare i.2) ∧ S.PairwiseDisjoint E ∧
      (∀ i ∈ S, volume (dyadicSquare i.2) ≤ 2 * volume (E i)) ∧
      ∀ᵐ x, x ∈ dyadicSquare q → ‖T (cutStar f q) x‖ₑ ≤
        C₀ * ∑' i : S, (dyadicSquare i.val.2).indicator (fun _ ↦ starAverage f i.val.2) x := by
  obtain ⟨C₀, hstep⟩ := exists_sparse_step hT
  refine ⟨C₀, fun f q ↦ ?_⟩
  choose ch hch hdisj hsum hae using hstep f
  have hsub (p : DSquare) : ∀ r ∈ ch p, dyadicSquare r ⊆ dyadicSquare p :=
    fun r hr ↦ (hch p r hr).1
  set U : ℕ → Set ℂ := fun k ↦ ⋃ p ∈ generation ch q k, dyadicSquare p
  have hUm (k : ℕ) : MeasurableSet (U k) :=
    .biUnion (Set.to_countable _) fun p _ ↦ measurableSet_dyadicSquare p
  refine ⟨{i | i.2 ∈ generation ch q i.1}, fun i ↦ dyadicSquare i.2 \ U (i.1 + 1),
    fun i ↦ (measurableSet_dyadicSquare _).diff (hUm _), fun i ↦ sdiff_subset,
    pairwiseDisjoint_sdiff_generation hsub hdisj, ?_, ?_⟩
  · rintro ⟨k, p⟩ hp
    set V := volume (dyadicSquare p)
    have h1 : V ≤ V / 2 + volume (dyadicSquare p \ U (k + 1)) := by
      refine (measure_le_inter_add_sdiff volume (dyadicSquare p) (U (k + 1))).trans ?_
      exact add_le_add (volume_inter_biUnion_generation_le hsub hdisj hsum hp) le_rfl
    have h2 : V / 2 ≤ volume (dyadicSquare p \ U (k + 1)) := by
      refine (ENNReal.add_le_add_iff_left
        (ENNReal.div_ne_top (volume_dyadicSquare_ne_top p) two_ne_zero)).1 ?_
      rwa [ENNReal.add_halves]
    calc V = V / 2 + V / 2 := (ENNReal.add_halves V).symm
      _ ≤ _ := by
        rw [two_mul]
        exact add_le_add h2 h2
  have hall : ∀ᵐ x, ∀ p, x ∈ dyadicSquare p →
      (∀ r ∈ ch p, x ∈ dyadicSquare r →
        ‖T (cutStar f p) x‖ₑ ≤ ‖T (cutStar f r) x‖ₑ + C₀ * starAverage f p) ∧
      ((∀ r ∈ ch p, x ∉ dyadicSquare r) → ‖T (cutStar f p) x‖ₑ ≤ C₀ * starAverage f p) :=
    ae_all_iff.2 hae
  filter_upwards [hall, ae_exists_notMem_biUnion_generation (q := q) hsub hdisj hsum]
    with x hx ⟨n, hn⟩ hxq
  exact le_mul_tsum_generation hsub hdisj (F := fun p ↦ ‖T (cutStar f p) x‖ₑ)
    (a := starAverage f) (fun p hp ↦ (hx p hp).1) (fun p hp ↦ (hx p hp).2) hxq hn

end FockTraces
