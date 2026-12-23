/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Defs
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Operator
import FockTraces.Weighted.Muckenhoupt
import FockTraces.Weighted.Sparse

/-!
# Weighted bounds for Calderón–Zygmund operators

The theorem that the paper quotes from E. M. Stein, *Harmonic analysis*, Chapter V, §4.2, Theorem 2
and §4.5.2: a Calderón–Zygmund operator is bounded on `L^p(ω)`, `1 < p < ∞`, if `ω` is an `A_p`
weight.  It is proved here on the bounded functions with compact support, by sparse domination.

`FockTraces.Weighted.Sparse` bounds `|T(f 1_{Q*})|` on a dyadic square `Q` by a sparse sum,
`FockTraces.Weighted.Muckenhoupt` gives the consequences of the `A_p` condition. Here the sparse
sum is estimated in the weighted norm by duality, and the plane is exhausted by the squares of side
`2 ^ n` at the origin.

## Implementation notes

The proof uses of `f` that it belongs to `L²` and has compact support; the hypothesis that `f` is
bounded is part of the statement but is not needed.

In the duality argument the test function is built from the truncations `min(|T(f 1_{Q*})|, n)`, so
that the quantity by which one divides is finite; the bound then follows by monotone convergence.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock TauCeti
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- **The bilinear estimate for a sparse family**: the terms of the sparse sum, tested against
`h W`, are controlled by the norms of `f` in `L^p(W)` and of `h` in `L^{p'}(W)`. -/
private theorem exists_sparse_form_le {p : ℝ} (hp : 1 < p) {W : ℂ → ℝ≥0∞} (hW : ApWeight p W) :
    ∃ D : ℝ≥0, ∀ (F h : ℂ → ℝ≥0∞), Measurable F → Measurable h →
      ∀ (S : Set (ℕ × DSquare)) (E : ℕ × DSquare → Set ℂ),
      (∀ i, MeasurableSet (E i)) → (∀ i, E i ⊆ dyadicSquare i.2) → S.PairwiseDisjoint E →
      (∀ i ∈ S, volume (dyadicSquare i.2) ≤ 2 * volume (E i)) →
      ∑' i : S, (⨍⁻ z in squareStar i.val.2, F z) *
          (∫⁻ z in dyadicSquare i.val.2, h z * W z) ≤
        D * (∫⁻ z, F z ^ p * W z) ^ (1 / p) *
          (∫⁻ z, h z ^ (p / (p - 1)) * W z) ^ (1 / (p / (p - 1))) := by
  have hp0 : 0 < p := by linarith
  set p' := p / (p - 1) with hp'
  have hpq : p.HolderConjugate p' := Real.HolderConjugate.conjExponent hp
  have hp'1 : 1 < p' := hpq.symm.lt
  have hp'0 : 0 < p' := by linarith
  have hip : (0 : ℝ) ≤ 1 / p := by positivity
  have hip' : (0 : ℝ) ≤ 1 / p' := by positivity
  set v := ApWeight.dual p W
  have hvm : Measurable v := hW.measurable_dual
  set μv := volume.withDensity v
  set μw := volume.withDensity W
  obtain ⟨Ap, hAp⟩ := hW.exists_le
  obtain ⟨C, hC⟩ := hW.exists_le_mul hp (128 * NNReal.pi)
  obtain ⟨Dd, hDw, hDv⟩ := hW.exists_isDoubling hp
  obtain ⟨Cv, hCv⟩ := exists_lintegral_rpow_uncenteredMaximalFunction_le hDv hp
  obtain ⟨Cw, hCw⟩ := exists_lintegral_rpow_uncenteredMaximalFunction_le hDw hp'1
  set K : ℝ≥0∞ := (Ap : ℝ≥0∞) ^ (1 / p) * C with hK
  set D : ℝ≥0∞ := K * (Cv : ℝ≥0∞) ^ (1 / p) * (Cw : ℝ≥0∞) ^ (1 / p') with hD
  have hDt : D ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ENNReal.coe_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hip ENNReal.coe_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg hip' ENNReal.coe_ne_top)
    exact ENNReal.rpow_ne_top_of_nonneg hip ENNReal.coe_ne_top
  refine ⟨D.toNNReal, fun F h hF hh S E hEm hEs hEd hEv ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hDt]
  -- `G = F / v`, so that `G v = F` a.e.
  set G : ℂ → ℝ≥0∞ := fun z ↦ F z / v z
  have hGm : Measurable G := hF.div hvm
  have hGv : ∀ᵐ z, v z * G z = F z := by
    filter_upwards [hW.ae_dual_ne_top hp] with z hz
    exact ENNReal.mul_div_cancel (hW.dual_ne_zero hp z) hz
  set MG := uncenteredMaximalFunction μv G
  set Mh := uncenteredMaximalFunction μw h
  set X : S → ℝ≥0∞ := fun i ↦ ∫⁻ z in E i, MG z ^ p ∂μv
  set Y : S → ℝ≥0∞ := fun i ↦ ∫⁻ z in E i, Mh z ^ p' ∂μw
  have hterm (i : S) : (⨍⁻ z in squareStar i.val.2, F z) *
      (∫⁻ z in dyadicSquare i.val.2, h z * W z) ≤ K * (X i ^ (1 / p) * Y i ^ (1 / p')) := by
    set P := i.val.2 with hP
    set c := squareCentre P
    set r := 8 * squareSide P
    have hr : 0 < r := by
      have := squareSide_pos P
      positivity
    have hstar : squareStar P = ball c r := rfl
    have hEB : E i ⊆ ball c r := (hEs i).trans (dyadicSquare_subset_squareStar P)
    set V := volume (ball c r)
    set wB := ∫⁻ z in ball c r, W z
    set vB := ∫⁻ z in ball c r, v z
    set wE := ∫⁻ z in E i, W z
    set vE := ∫⁻ z in E i, v z
    have hvol : V ≤ (128 * NNReal.pi : ℝ≥0) * volume (E i) := by
      have h1 := hEv i i.property
      rw [← hP] at h1
      calc V = ENNReal.ofReal (64 * Real.pi) * volume (dyadicSquare P) := volume_squareStar P
        _ ≤ ENNReal.ofReal (64 * Real.pi) * (2 * volume (E i)) := by gcongr
        _ = (128 * NNReal.pi : ℝ≥0) * volume (E i) := by
          have h2 : ENNReal.ofReal (64 * Real.pi) * 2 = (128 * NNReal.pi : ℝ≥0) := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_coe_nnreal]
            congr 1
            push_cast [NNReal.coe_real_pi]
            ring
          rw [← mul_assoc, h2]
    obtain ⟨hwE, hvE⟩ := hC c r (E i) hr hEB hvol
    have hwBv : μw (ball c r) = wB := withDensity_apply _ measurableSet_ball
    have hvBv : μv (ball c r) = vB := withDensity_apply _ measurableSet_ball
    set m₁ := ⨍⁻ z in ball c r, G z ∂μv
    set m₂ := ⨍⁻ z in ball c r, h z ∂μw
    have h1 : ∫⁻ z in ball c r, F z = vB * m₁ := by
      rw [← hvBv, measure_mul_setLAverage _ (hvBv ▸ hW.setLIntegral_ball_dual_ne_top hp c r),
        setLIntegral_withDensity_eq_setLIntegral_mul _ hvm hGm measurableSet_ball]
      exact lintegral_congr_ae (ae_restrict_of_ae (hGv.mono fun z hz ↦ hz.symm))
    have h2 : ∫⁻ z in dyadicSquare P, h z * W z ≤ wB * m₂ := by
      rw [← hwBv, measure_mul_setLAverage _ (hwBv ▸ hW.setLIntegral_ne_top c r),
        setLIntegral_withDensity_eq_setLIntegral_mul _ hW.measurable hh measurableSet_ball]
      simp only [Pi.mul_apply, mul_comm (W _)]
      exact lintegral_mono_set (dyadicSquare_subset_squareStar P)
    -- the `A_p` condition
    have hA : vB * wB / V ≤ (Ap : ℝ≥0∞) ^ (1 / p) * (wB ^ (1 / p') * vB ^ (1 / p)) := by
      have h3 : wB ^ (1 / p) * vB ^ (1 / p') ≤ (Ap : ℝ≥0∞) ^ (1 / p) * V := by
        have h4 := ENNReal.rpow_le_rpow (hAp c r hr) hip
        change (wB * vB ^ (p - 1)) ^ (1 / p) ≤ (Ap * V ^ p) ^ (1 / p) at h4
        rw [ENNReal.mul_rpow_of_nonneg _ _ hip, ENNReal.mul_rpow_of_nonneg _ _ hip,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
          ENNReal.rpow_one] at h4
        have he : (p - 1) * (1 / p) = 1 / p' := by rw [hp', one_div_div]; ring
        rwa [he] at h4
      have hsum : 1 / p + 1 / p' = 1 := by
        simpa only [one_div] using hpq.inv_add_inv_eq_one
      have hsplit (x : ℝ≥0∞) : x = x ^ (1 / p) * x ^ (1 / p') := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hip hip', hsum, ENNReal.rpow_one]
      refine ENNReal.div_le_of_le_mul ?_
      calc vB * wB = (wB ^ (1 / p) * vB ^ (1 / p')) * (wB ^ (1 / p') * vB ^ (1 / p)) := by
            conv_lhs => rw [hsplit vB, hsplit wB]
            ring
        _ ≤ ((Ap : ℝ≥0∞) ^ (1 / p) * V) * (wB ^ (1 / p') * vB ^ (1 / p)) := by gcongr
        _ = _ := by ring
    have hC1 : wB ^ (1 / p') * vB ^ (1 / p) ≤ C * (wE ^ (1 / p') * vE ^ (1 / p)) := by
      have hsum : 1 / p' + 1 / p = 1 := by
        rw [add_comm]
        simpa only [one_div] using hpq.inv_add_inv_eq_one
      calc wB ^ (1 / p') * vB ^ (1 / p) ≤ (C * wE) ^ (1 / p') * (C * vE) ^ (1 / p) := by
            gcongr
        _ = ((C : ℝ≥0∞) ^ (1 / p') * (C : ℝ≥0∞) ^ (1 / p)) * (wE ^ (1 / p') * vE ^ (1 / p)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hip, ENNReal.mul_rpow_of_nonneg _ _ hip']
            ring
        _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ hip' hip, hsum, ENNReal.rpow_one]
    have hX : m₁ * vE ^ (1 / p) ≤ X i ^ (1 / p) := by
      have h3 : m₁ ^ p * vE ≤ X i := by
        have hvE' : μv (E i) = vE := withDensity_apply _ (hEm i)
        rw [← hvE', ← setLIntegral_const]
        refine setLIntegral_mono' (hEm i) fun x hx ↦ ?_
        gcongr
        simpa only [eNorm_eq_self] using
          setLAverage_le_uncenteredMaximalFunction μv G (hEB hx)
      have h4 := ENNReal.rpow_le_rpow h3 hip
      rwa [ENNReal.mul_rpow_of_nonneg _ _ hip, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
        ENNReal.rpow_one] at h4
    have hY : m₂ * wE ^ (1 / p') ≤ Y i ^ (1 / p') := by
      have h3 : m₂ ^ p' * wE ≤ Y i := by
        have hwE' : μw (E i) = wE := withDensity_apply _ (hEm i)
        rw [← hwE', ← setLIntegral_const]
        refine setLIntegral_mono' (hEm i) fun x hx ↦ ?_
        gcongr
        simpa only [eNorm_eq_self] using
          setLAverage_le_uncenteredMaximalFunction μw h (hEB hx)
      have h4 := ENNReal.rpow_le_rpow h3 hip'
      rwa [ENNReal.mul_rpow_of_nonneg _ _ hip', ← ENNReal.rpow_mul, mul_one_div_cancel hp'0.ne',
        ENNReal.rpow_one] at h4
    have ha : ⨍⁻ z in squareStar P, F z = vB * m₁ / V := by
      rw [hstar, setLAverage_eq, h1]
    calc (⨍⁻ z in squareStar P, F z) * (∫⁻ z in dyadicSquare P, h z * W z)
        ≤ vB * m₁ / V * (wB * m₂) := by
          rw [ha]
          gcongr
      _ = vB * wB / V * (m₁ * m₂) := by
          simp only [ENNReal.div_eq_inv_mul]
          ring
      _ ≤ ((Ap : ℝ≥0∞) ^ (1 / p) * (C * (wE ^ (1 / p') * vE ^ (1 / p)))) * (m₁ * m₂) := by
          gcongr
          exact hA.trans (by gcongr)
      _ = K * ((m₁ * vE ^ (1 / p)) * (m₂ * wE ^ (1 / p'))) := by
          rw [hK]
          ring
      _ ≤ K * (X i ^ (1 / p) * Y i ^ (1 / p')) := by gcongr
  have hsum (φ : ℂ → ℝ≥0∞) (μ : Measure ℂ) : ∑' i : S, ∫⁻ z in E i, φ z ∂μ ≤ ∫⁻ z, φ z ∂μ := by
    rw [← lintegral_biUnion (Set.to_countable S) (fun i _ ↦ hEm i) hEd]
    exact setLIntegral_le_lintegral _ _
  have hXsum : ∑' i, X i ≤ Cv * ∫⁻ z, F z ^ p * W z := by
    refine (hsum _ _).trans ((hCv G hGm).trans_eq ?_)
    congr 1
    rw [lintegral_withDensity_eq_lintegral_mul _ hvm (hGm.pow_const p)]
    refine lintegral_congr_ae ?_
    filter_upwards [hGv, hW.ae_dual_ne_top hp] with z hz hzt
    have hv0 := hW.dual_ne_zero hp z
    have hvp : v z ^ (1 - p) = W z := by
      change (W z ^ (-(1 / (p - 1)))) ^ (1 - p) = W z
      have he : -(1 / (p - 1)) * (1 - p) = 1 := by
        field_simp
        ring
      rw [← ENNReal.rpow_mul, he, ENNReal.rpow_one]
    have h1 : v z = v z ^ (1 - p) * v z ^ p := by
      rw [← ENNReal.rpow_add _ _ hv0 hzt, sub_add_cancel, ENNReal.rpow_one]
    rw [Pi.mul_apply, ← hz, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    conv_lhs => rw [h1, hvp]
    ring
  have hYsum : ∑' i, Y i ≤ Cw * ∫⁻ z, h z ^ p' * W z := by
    refine (hsum _ _).trans ((hCw h hh).trans_eq ?_)
    congr 1
    rw [lintegral_withDensity_eq_lintegral_mul _ hW.measurable (hh.pow_const p')]
    simp only [Pi.mul_apply, mul_comm (W _)]
  have hroot (s : ℝ) (hs : 0 < s) (x : ℝ≥0∞) : (x ^ (1 / s)) ^ s = x := by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hs.ne', ENNReal.rpow_one]
  calc ∑' i : S, (⨍⁻ z in squareStar i.val.2, F z) * (∫⁻ z in dyadicSquare i.val.2, h z * W z)
      ≤ ∑' i, K * (X i ^ (1 / p) * Y i ^ (1 / p')) := tsum_le_tsum hterm
    _ = K * ∑' i, X i ^ (1 / p) * Y i ^ (1 / p') := ENNReal.tsum_mul_left
    _ ≤ K * ((∑' i, X i) ^ (1 / p) * (∑' i, Y i) ^ (1 / p')) := by
        gcongr
        have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure S) hpq
          (measurable_of_countable fun i ↦ X i ^ (1 / p)).aemeasurable
          (measurable_of_countable fun i ↦ Y i ^ (1 / p')).aemeasurable
        simpa only [Pi.mul_apply, lintegral_count, hroot p hp0, hroot p' hp'0] using hH
    _ ≤ K * ((Cv * ∫⁻ z, F z ^ p * W z) ^ (1 / p) *
          (Cw * ∫⁻ z, h z ^ p' * W z) ^ (1 / p')) := by gcongr
    _ = D * (∫⁻ z, F z ^ p * W z) ^ (1 / p) * (∫⁻ z, h z ^ p' * W z) ^ (1 / p') := by
        rw [hD, ENNReal.mul_rpow_of_nonneg _ _ hip, ENNReal.mul_rpow_of_nonneg _ _ hip']
        ring

/-- The weighted bound on a dyadic square. -/
private theorem exists_setLIntegral_dyadicSquare_le
    {T : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ)} {K : ℂ → ℂ → ℂ} {C : ℝ≥0}
    {δ : ℝ} (hT : HasStandardKernel T K C δ) {p : ℝ} (hp : 1 < p) {W : ℂ → ℝ≥0∞}
    (hW : ApWeight p W) :
    ∃ A : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure ℂ)) (q : DSquare),
      ∫⁻ z in dyadicSquare q, ‖T (cutStar f q) z‖ₑ ^ p * W z ≤
        A * ∫⁻ z, ‖f z‖ₑ ^ p * W z := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set p' := p / (p - 1) with hp'
  have hpq : p.HolderConjugate p' := Real.HolderConjugate.conjExponent hp
  have hp'0 : 0 < p' := hpq.symm.pos
  obtain ⟨C₀, hsp⟩ := exists_sparse_bound hT
  obtain ⟨D, hD⟩ := exists_sparse_form_le hp hW
  refine ⟨(C₀ * D) ^ p, fun f q ↦ ?_⟩
  obtain ⟨S, E, hEm, hEs, hEd, hEv, hae⟩ := hsp f q
  set g : ℂ → ℝ≥0∞ := fun z ↦ ‖T (cutStar f q) z‖ₑ
  have hgm : Measurable g := (Lp.stronglyMeasurable _).eNorm
  have hFm : Measurable fun z ↦ ‖f z‖ₑ := (Lp.stronglyMeasurable f).eNorm
  set N := ∫⁻ z, ‖f z‖ₑ ^ p * W z
  change ∫⁻ z in dyadicSquare q, g z ^ p * W z ≤ _
  -- the estimate for the truncations of `g`
  have htr (n : ℕ) : ∫⁻ z in dyadicSquare q, min (g z) n ^ p * W z ≤
      ((C₀ * D) ^ p : ℝ≥0) * N := by
    set gn : ℂ → ℝ≥0∞ := fun z ↦ min (g z) n
    have hgnm : Measurable gn := hgm.min measurable_const
    set h : ℂ → ℝ≥0∞ := (dyadicSquare q).indicator fun z ↦ gn z ^ (p - 1)
    have hhm : Measurable h := (hgnm.pow_const _).indicator (measurableSet_dyadicSquare q)
    set X := ∫⁻ z in dyadicSquare q, gn z ^ p * W z with hX
    have hXt : X ≠ ∞ := by
      have hWq : ∫⁻ z in dyadicSquare q, W z ≠ ∞ :=
        ne_top_of_le_ne_top (hW.setLIntegral_ne_top (squareCentre q) (8 * squareSide q))
          (lintegral_mono_set (dyadicSquare_subset_squareStar q))
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le
        (ENNReal.natCast_ne_top n)) hWq) ?_
      rw [← lintegral_const_mul _ hW.measurable]
      refine lintegral_mono fun z ↦ ?_
      gcongr
      exact min_le_right _ _
    have hhX : ∫⁻ z, h z ^ p' * W z = X := by
      rw [hX, ← lintegral_indicator (measurableSet_dyadicSquare q)]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ dyadicSquare q
      · have he : (p - 1) * p' = p := by rw [hp']; field_simp
        simp only [h, indicator_of_mem hz, ← ENNReal.rpow_mul, he]
      · simp only [h, indicator_of_notMem hz, ENNReal.zero_rpow_of_pos hp'0, zero_mul]
    have hXle : X ≤ C₀ * (D * N ^ (1 / p) * X ^ (1 / p')) := by
      have h1 : X ≤ ∫⁻ z in dyadicSquare q, C₀ * ∑' i : S,
          (dyadicSquare i.val.2).indicator
            (fun y ↦ starAverage f i.val.2 * (h y * W y)) z := by
        refine lintegral_mono_ae ((ae_restrict_iff' (measurableSet_dyadicSquare q)).2 ?_)
        filter_upwards [hae] with z hz hzq
        have h2 : gn z ^ p = gn z * gn z ^ (p - 1) := by
          conv_lhs => rw [show p = 1 + (p - 1) by ring]
          rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hp1.le, ENNReal.rpow_one]
        have h3 : h z = gn z ^ (p - 1) := indicator_of_mem hzq _
        rw [h2, ← h3, mul_assoc]
        refine (mul_le_mul_left ((min_le_left _ _).trans (hz hzq)) _).trans_eq ?_
        rw [mul_assoc, ← ENNReal.tsum_mul_right]
        congr 1
        refine tsum_congr fun i ↦ ?_
        by_cases hzi : z ∈ dyadicSquare i.val.2
        · simp only [indicator_of_mem hzi]
        · simp only [indicator_of_notMem hzi, zero_mul]
      have hm (i : S) : Measurable ((dyadicSquare i.val.2).indicator
          fun y ↦ starAverage f i.val.2 * (h y * W y)) :=
        ((hhm.mul hW.measurable).const_mul _).indicator (measurableSet_dyadicSquare _)
      refine h1.trans ?_
      rw [lintegral_const_mul _ (Measurable.tsum hm), lintegral_tsum fun i ↦ (hm i).aemeasurable]
      gcongr
      refine le_trans (tsum_le_tsum fun i ↦ ?_)
        ((hD _ h hFm hhm S E hEm hEs hEd hEv).trans_eq (by rw [hhX]))
      refine (setLIntegral_le_lintegral _ _).trans_eq ?_
      rw [lintegral_indicator (measurableSet_dyadicSquare _),
        lintegral_const_mul (f := fun y ↦ h y * W y) _ (hhm.mul hW.measurable)]
      rfl
    have hfin : X ^ (1 / p) ≤ C₀ * D * N ^ (1 / p) := by
      rcases eq_or_ne X 0 with h0 | h0
      · rw [h0, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0)]
        exact zero_le
      have hsum : 1 / p + 1 / p' = 1 := by
        simpa only [one_div] using hpq.inv_add_inv_eq_one
      have hsplit : X ^ (1 / p) * X ^ (1 / p') = X := by
        rw [← ENNReal.rpow_add _ _ h0 hXt, hsum, ENNReal.rpow_one]
      refine (ENNReal.mul_le_mul_iff_left
        (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) hXt).ne'
        (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hp'0.le) hXt)).1 ?_
      rw [hsplit]
      refine hXle.trans_eq ?_
      ring
    have h4 := ENNReal.rpow_le_rpow hfin hp0.le
    have hroot (x : ℝ≥0∞) : (x ^ (1 / p)) ^ p = x := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rw [hroot, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hroot] at h4
    rwa [ENNReal.coe_rpow_of_nonneg _ hp0.le, ENNReal.coe_mul]
  -- monotone convergence
  have hsup (z : ℂ) : g z ^ p * W z = ⨆ n : ℕ, min (g z) n ^ p * W z := by
    have h1 : ⨆ n : ℕ, min (g z) n = g z := by
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    have h2 : (⨆ n : ℕ, min (g z) n) ^ p = ⨆ n : ℕ, min (g z) n ^ p :=
      (ENNReal.orderIsoRpow p hp0).map_iSup _
    rw [← ENNReal.iSup_mul, ← h2, h1]
  simp_rw [hsup]
  rw [lintegral_iSup]
  · exact iSup_le htr
  · exact fun n ↦ ((hgm.min measurable_const).pow_const _).mul hW.measurable
  · intro n m hnm z
    dsimp only
    gcongr

/-- The position of the square of side `2 ^ n` at the origin in one of the four quadrants. -/
private def quadrant (s : Fin 2 → Bool) : Fin 2 → ℤ := fun i ↦ if s i then 0 else -1

/-- **Weighted bound of a Calderón–Zygmund operator** for `ω ∈ A_p`, `1 < p < ∞`, on the bounded
functions with compact support. -/
theorem exists_weighted_bound
    {T : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ)} {K : ℂ → ℂ → ℂ} {C : ℝ≥0}
    {δ : ℝ} (hT : TauCeti.HasStandardKernel T K C δ) {p : ℝ} (hp : 1 < p) {w : ℂ → ℝ}
    (hw : IsMuckenhoupt p w) :
    ∃ A : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure ℂ), (∃ M : ℝ, ∀ᵐ z, ‖f z‖ ≤ M) →
      (∃ R : ℝ, ∀ᵐ z, R < ‖z‖ → f z = 0) →
      ∫⁻ z, ‖T f z‖ₑ ^ p * ENNReal.ofReal (w z) ≤ A * ∫⁻ z, ‖f z‖ₑ ^ p * ENNReal.ofReal (w z)  := by
  rcases exists_apWeight hp hw with h0 | ⟨W, hW, hae⟩
  · refine ⟨0, fun f _ _ ↦ le_of_eq_of_le ((lintegral_congr_ae ?_).trans lintegral_zero) zero_le⟩
    filter_upwards [h0] with z hz
    rw [hz, ENNReal.ofReal_zero, mul_zero]
  obtain ⟨A, hA⟩ := exists_setLIntegral_dyadicSquare_le hT hp hW
  refine ⟨4 * A, fun f _ ⟨R, hR⟩ ↦ ?_⟩
  have hrw (g : ℂ → ℝ≥0∞) : ∫⁻ z, g z * ENNReal.ofReal (w z) = ∫⁻ z, g z * W z := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hz]
  rw [hrw, hrw]
  set N := ∫⁻ z, ‖f z‖ₑ ^ p * W z
  set g : ℂ → ℝ≥0∞ := fun z ↦ ‖T f z‖ₑ ^ p * W z
  -- the squares of side `2 ^ n` at the origin
  set U : ℕ → Set ℂ := fun n ↦ ⋃ s : Fin 2 → Bool, dyadicSquare ((n : ℤ), quadrant s)
  have hmem (n : ℕ) (s : Fin 2 → Bool) (z : ℂ) : z ∈ dyadicSquare ((n : ℤ), quadrant s) ↔
      ∀ i, ⌊measurableEquivPi z i / 2 ^ n⌋ = quadrant s i := by
    rw [dyadicSquare, mem_preimage, mem_dyadicCube, funext_iff]
    simp only [dyadicIndex_apply, zpow_natCast]
  have hUm : Monotone U := by
    refine monotone_nat_of_le_succ fun n z hz ↦ ?_
    obtain ⟨s, hs⟩ := mem_iUnion.1 hz
    refine mem_iUnion.2 ⟨s, (hmem _ _ _).2 fun i ↦ ?_⟩
    have h := (hmem _ _ _).1 hs i
    have h2 : measurableEquivPi z i / 2 ^ (n + 1) =
        measurableEquivPi z i / 2 ^ n / (2 : ℕ) := by
      rw [pow_succ, div_div]
      norm_num
    rw [h2, Int.floor_div_natCast, h]
    unfold quadrant
    split <;> rfl
  have hUu : ⋃ n, U n = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖z‖ (one_lt_two : (1 : ℝ) < 2)
    have hzi (i : Fin 2) : |measurableEquivPi z i| < 2 ^ n := by
      refine lt_of_le_of_lt ?_ hn
      fin_cases i
      · exact abs_re_le_norm z
      · exact abs_im_le_norm z
    refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨fun i ↦ decide (0 ≤ measurableEquivPi z i),
      (hmem _ _ _).2 fun i ↦ ?_⟩⟩
    have h := abs_lt.1 (hzi i)
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    rw [Int.floor_eq_iff, le_div_iff₀ h2, div_lt_iff₀ h2]
    unfold quadrant
    by_cases h0 : 0 ≤ measurableEquivPi z i
    · simp only [h0, decide_true, ite_true, Int.cast_zero, zero_mul, zero_add, one_mul, true_and]
      exact h.2
    · simp only [h0, decide_false, Bool.false_eq_true, ite_false, Int.reduceNeg, Int.cast_neg,
        Int.cast_one, neg_mul, one_mul, neg_add_cancel, zero_mul]
      exact ⟨h.1.le, not_le.1 h0⟩
  -- for large `n` the cut-off does nothing
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt R (one_lt_two : (1 : ℝ) < 2)
  have hcut (n : ℕ) (hn : n₀ ≤ n) (s : Fin 2 → Bool) :
      cutStar f ((n : ℤ), quadrant s) = f := by
    set q : DSquare := ((n : ℤ), quadrant s)
    refine Lp.ext ?_
    filter_upwards [coeFn_cutoff f (s := squareStar q) measurableSet_ball, hR] with z hz hzR
    rw [hz]
    by_cases hzq : z ∈ squareStar q
    · exact indicator_of_mem hzq _
    rw [indicator_of_notMem hzq, hzR]
    refine lt_of_not_ge fun hzle ↦ hzq (mem_ball.2 ?_)
    have hℓ : squareSide q = 2 ^ n := zpow_natCast _ _
    have hc : ‖squareCentre q‖ ≤ 2 ^ n := by
      have habs (i : Fin 2) : |((quadrant s i : ℝ) + 2⁻¹) * squareSide q| = 2 ^ n / 2 := by
        have h1 : |(quadrant s i : ℝ) + 2⁻¹| = 2⁻¹ := by
          unfold quadrant
          split <;> norm_num
        rw [abs_mul, h1, hℓ, abs_of_nonneg (by positivity)]
        ring
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      have h0 : |(squareCentre q).re| = 2 ^ n / 2 := habs 0
      have h1 : |(squareCentre q).im| = 2 ^ n / 2 := habs 1
      linarith
    have hmono : (2 : ℝ) ^ n₀ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    calc dist z (squareCentre q) ≤ ‖z‖ + ‖squareCentre q‖ := dist_le_norm_add_norm _ _
      _ < 8 * squareSide q := by rw [hℓ]; linarith
  have hbound (n : ℕ) : ∫⁻ z in U n, g z ≤ (4 * A : ℝ≥0) * N := by
    refine (lintegral_mono_set (hUm (le_max_left n n₀))).trans ?_
    set m := max n n₀
    refine (lintegral_iUnion_le _ _).trans ?_
    have h1 (s : Fin 2 → Bool) : ∫⁻ z in dyadicSquare ((m : ℤ), quadrant s), g z ≤ A * N := by
      have h := hA f ((m : ℤ), quadrant s)
      rwa [hcut m (le_max_right _ _) s] at h
    refine (tsum_le_tsum h1).trans_eq ?_
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, ENNReal.coe_mul, mul_assoc]
    norm_num
  rw [← setLIntegral_univ g, ← hUu, setLIntegral_iUnion_of_directed _ hUm.directed_le]
  exact iSup_le hbound

end FockTraces
