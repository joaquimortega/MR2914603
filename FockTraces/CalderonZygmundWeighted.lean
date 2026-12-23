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
weight.  It is proved here on the functions of `L²(ℂ)` with compact support, by sparse domination.

`FockTraces.Weighted.Sparse` bounds `|T(f 1_{Q*})|` on a dyadic square `Q` by a sparse sum,
`FockTraces.Weighted.Muckenhoupt` gives the consequences of the `A_p` condition. Here the sparse
sum is estimated in the weighted norm by duality, and the plane is exhausted by the squares of side
`2 ^ n` at the origin.

The sparse sum is bounded term by term: the `A_p` condition on the disc `P*`, the comparison of the
`W` and `v` masses of `P*` and `E_P`, and the maximal functions of the measures `v dm` and `W dm`
evaluated on the pairwise disjoint sets `E_P`.

## Implementation notes

In the duality argument the test function is built from the truncations `min(|T(f 1_{Q*})|, n)`, so
that the quantity by which one divides is finite; the bound then follows by monotone convergence.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock TauCeti
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- The average of `g` over a disc, times the mass of a subset to the power `1 / s`, is bounded by
the `L^s` norm on the subset of the maximal function of `g`. -/
private theorem setLAverage_mul_rpow_measure_le (μ : Measure ℂ) (g : ℂ → ℝ≥0∞) {c : ℂ} {r s : ℝ}
    {E : Set ℂ} (hE : MeasurableSet E) (hEB : E ⊆ ball c r) (hs : 0 < s) :
    (⨍⁻ z in ball c r, g z ∂μ) * μ E ^ (1 / s) ≤
      (∫⁻ z in E, uncenteredMaximalFunction μ g z ^ s ∂μ) ^ (1 / s) := by
  set m := ⨍⁻ z in ball c r, g z ∂μ
  have h : m ^ s * μ E ≤ ∫⁻ z in E, uncenteredMaximalFunction μ g z ^ s ∂μ := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hE fun x hx ↦ ?_
    gcongr
    simpa only [eNorm_eq_self] using setLAverage_le_uncenteredMaximalFunction μ g (hEB hx)
  have h' := ENNReal.rpow_le_rpow h (one_div_nonneg.2 hs.le)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hs.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hs.ne', ENNReal.rpow_one] at h'

/-- The `A_p` condition `x y^{p-1} ≤ A V^p` in the form used in the duality argument. -/
private theorem mul_div_le_of_mul_rpow_le {p q : ℝ} (hpq : p.HolderConjugate q) {x y V A : ℝ≥0∞}
    (h : x * y ^ (p - 1) ≤ A * V ^ p) :
    y * x / V ≤ A ^ (1 / p) * (x ^ (1 / q) * y ^ (1 / p)) := by
  have hp0 : 0 < p := hpq.pos
  have hip : (0 : ℝ) ≤ 1 / p := by positivity
  have hiq : (0 : ℝ) ≤ 1 / q := one_div_nonneg.2 hpq.symm.pos.le
  have h1 : x ^ (1 / p) * y ^ (1 / q) ≤ A ^ (1 / p) * V := by
    have h2 := ENNReal.rpow_le_rpow h hip
    rw [ENNReal.mul_rpow_of_nonneg _ _ hip, ENNReal.mul_rpow_of_nonneg _ _ hip,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h2
    have he : (p - 1) * (1 / p) = 1 / q := by
      rw [mul_one_div, one_div, ← hpq.one_sub_inv, sub_div, div_self hp0.ne', one_div]
    rwa [he] at h2
  have hsum : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
  have hsplit (z : ℝ≥0∞) : z = z ^ (1 / p) * z ^ (1 / q) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hip hiq, hsum, ENNReal.rpow_one]
  refine ENNReal.div_le_of_le_mul ?_
  calc y * x = (x ^ (1 / p) * y ^ (1 / q)) * (x ^ (1 / q) * y ^ (1 / p)) := by
        conv_lhs => rw [hsplit y, hsplit x]
        ring
    _ ≤ (A ^ (1 / p) * V) * (x ^ (1 / q) * y ^ (1 / p)) := by gcongr
    _ = _ := by ring

/-- `v (F / v) = F` a.e., for the dual weight `v`. -/
private theorem ae_dual_mul_div {p : ℝ} (hp : 1 < p) {W : ℂ → ℝ≥0∞} (hW : ApWeight p W)
    (F : ℂ → ℝ≥0∞) : ∀ᵐ z, ApWeight.dual p W z * (F z / ApWeight.dual p W z) = F z := by
  filter_upwards [hW.ae_dual_ne_top hp] with z hz
  exact ENNReal.mul_div_cancel (hW.dual_ne_zero hp z) hz

/-- The norm of `F / v` in `L^p(v)` is the norm of `F` in `L^p(W)`. -/
private theorem lintegral_div_dual_rpow {p : ℝ} (hp : 1 < p) {W : ℂ → ℝ≥0∞} (hW : ApWeight p W)
    {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, (F z / ApWeight.dual p W z) ^ p ∂volume.withDensity (ApWeight.dual p W) =
      ∫⁻ z, F z ^ p * W z := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  set v := ApWeight.dual p W with hv
  have hvm : Measurable v := hW.measurable_dual
  refine (lintegral_withDensity_eq_lintegral_mul volume hvm ((hF.div hvm).pow_const p)).trans ?_
  refine lintegral_congr_ae ?_
  filter_upwards [ae_dual_mul_div hp hW F, hW.ae_dual_ne_top hp] with z hz hzt
  rw [← hv] at hz hzt
  have hv0 : v z ≠ 0 := hW.dual_ne_zero hp z
  have hvp : v z ^ (1 - p) = W z := by
    change (W z ^ (-(1 / (p - 1)))) ^ (1 - p) = W z
    have he : -(1 / (p - 1)) * (1 - p) = 1 := by
      field_simp
      ring
    rw [← ENNReal.rpow_mul, he, ENNReal.rpow_one]
  have h1 : v z = v z ^ (1 - p) * v z ^ p := by
    rw [← ENNReal.rpow_add _ _ hv0 hzt, sub_add_cancel, ENNReal.rpow_one]
  rw [Pi.mul_apply, Pi.div_apply]
  generalize F z / v z = g at hz ⊢
  conv_rhs => rw [← hz, ENNReal.mul_rpow_of_nonneg _ _ hp0]
  conv_lhs => rw [h1, hvp]
  ring

/-- If `E` fills at least half of `P`, then `|P*| ≤ 128 π |E|`. -/
private theorem volume_squareStar_le_of_half {P : DSquare} {E : Set ℂ}
    (h : volume (dyadicSquare P) ≤ 2 * volume E) :
    volume (squareStar P) ≤ (128 * NNReal.pi : ℝ≥0) * volume E := by
  calc volume (squareStar P)
      = ENNReal.ofReal (64 * Real.pi) * volume (dyadicSquare P) := volume_squareStar P
    _ ≤ ENNReal.ofReal (64 * Real.pi) * (2 * volume E) := by gcongr
    _ = (128 * NNReal.pi : ℝ≥0) * volume E := by
      have h2 : ENNReal.ofReal (64 * Real.pi) * 2 = (128 * NNReal.pi : ℝ≥0) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_coe_nnreal]
        congr 1
        push_cast [NNReal.coe_real_pi]
        ring
      rw [← mul_assoc, h2]

/-- A common factor of two masses comes out of the product of their powers `1/q` and `1/p`. -/
private theorem rpow_mul_rpow_le_of_le_mul {p q : ℝ} (hpq : p.HolderConjugate q)
    {x y x' y' C : ℝ≥0∞} (hx : x ≤ C * x') (hy : y ≤ C * y') :
    x ^ (1 / q) * y ^ (1 / p) ≤ C * (x' ^ (1 / q) * y' ^ (1 / p)) := by
  have hip : (0 : ℝ) ≤ 1 / p := one_div_nonneg.2 hpq.pos.le
  have hiq : (0 : ℝ) ≤ 1 / q := one_div_nonneg.2 hpq.symm.pos.le
  have hsum : 1 / q + 1 / p = 1 := by
    rw [add_comm]
    simpa only [one_div] using hpq.inv_add_inv_eq_one
  calc x ^ (1 / q) * y ^ (1 / p) ≤ (C * x') ^ (1 / q) * (C * y') ^ (1 / p) := by gcongr
    _ = (C ^ (1 / q) * C ^ (1 / p)) * (x' ^ (1 / q) * y' ^ (1 / p)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hip, ENNReal.mul_rpow_of_nonneg _ _ hiq]
        ring
    _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ hiq hip, hsum, ENNReal.rpow_one]

/-- **One term of the sparse sum**, tested against `h W`, is controlled by the maximal functions of
`F / v` for `v dm` and of `h` for `W dm` on the set `E ⊆ P`. -/
private theorem exists_sparse_term_le {p q : ℝ} (hpq : p.HolderConjugate q) {W : ℂ → ℝ≥0∞}
    (hW : ApWeight p W) :
    ∃ K : ℝ≥0, ∀ (F h : ℂ → ℝ≥0∞), Measurable F → Measurable h →
      ∀ (P : DSquare) (E : Set ℂ), MeasurableSet E → E ⊆ dyadicSquare P →
      volume (dyadicSquare P) ≤ 2 * volume E →
      (⨍⁻ z in squareStar P, F z) * (∫⁻ z in dyadicSquare P, h z * W z) ≤
        K * ((∫⁻ z in E, uncenteredMaximalFunction (volume.withDensity (ApWeight.dual p W))
              (fun y ↦ F y / ApWeight.dual p W y) z ^ p
              ∂volume.withDensity (ApWeight.dual p W)) ^ (1 / p) *
          (∫⁻ z in E, uncenteredMaximalFunction (volume.withDensity W) h z ^ q
              ∂volume.withDensity W) ^ (1 / q)) := by
  have hp : 1 < p := hpq.lt
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hip : (0 : ℝ) ≤ 1 / p := by positivity
  set v := ApWeight.dual p W
  have hvm : Measurable v := hW.measurable_dual
  set μv := volume.withDensity v
  set μw := volume.withDensity W
  obtain ⟨Ap, hAp⟩ := hW.exists_le
  obtain ⟨C, hC⟩ := hW.exists_le_mul hp (128 * NNReal.pi)
  set K : ℝ≥0∞ := (Ap : ℝ≥0∞) ^ (1 / p) * C with hK
  have hKt : K ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hip ENNReal.coe_ne_top) ENNReal.coe_ne_top
  refine ⟨K.toNNReal, fun F h hF hh P E hEm hEs hEv ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hKt]
  set G : ℂ → ℝ≥0∞ := fun z ↦ F z / v z
  have hGm : Measurable G := hF.div hvm
  set c := squareCentre P
  set r := 8 * squareSide P
  have hr : 0 < r := by
    have := squareSide_pos P
    positivity
  have hstar : squareStar P = ball c r := rfl
  have hEB : E ⊆ ball c r := hEs.trans (dyadicSquare_subset_squareStar P)
  set V := volume (ball c r)
  set wB := ∫⁻ z in ball c r, W z
  set vB := ∫⁻ z in ball c r, v z
  set wE := ∫⁻ z in E, W z
  set vE := ∫⁻ z in E, v z
  have hvol : V ≤ (128 * NNReal.pi : ℝ≥0) * volume E := volume_squareStar_le_of_half hEv
  obtain ⟨hwE, hvE⟩ := hC c r E hr hEB hvol
  have hwBv : μw (ball c r) = wB := withDensity_apply _ measurableSet_ball
  have hvBv : μv (ball c r) = vB := withDensity_apply _ measurableSet_ball
  set m₁ := ⨍⁻ z in ball c r, G z ∂μv
  set m₂ := ⨍⁻ z in ball c r, h z ∂μw
  have h1 : ∫⁻ z in ball c r, F z = vB * m₁ := by
    rw [← hvBv, measure_mul_setLAverage _ (hvBv ▸ hW.setLIntegral_ball_dual_ne_top hp c r),
      setLIntegral_withDensity_eq_setLIntegral_mul _ hvm hGm measurableSet_ball]
    exact lintegral_congr_ae (ae_restrict_of_ae ((ae_dual_mul_div hp hW F).mono fun z hz ↦ hz.symm))
  have h2 : ∫⁻ z in dyadicSquare P, h z * W z ≤ wB * m₂ := by
    rw [← hwBv, measure_mul_setLAverage _ (hwBv ▸ hW.setLIntegral_ne_top c r),
      setLIntegral_withDensity_eq_setLIntegral_mul _ hW.measurable hh measurableSet_ball]
    simp only [Pi.mul_apply, mul_comm (W _)]
    exact lintegral_mono_set (dyadicSquare_subset_squareStar P)
  have hA : vB * wB / V ≤ (Ap : ℝ≥0∞) ^ (1 / p) * (wB ^ (1 / q) * vB ^ (1 / p)) :=
    mul_div_le_of_mul_rpow_le hpq (hAp c r hr)
  have hC1 : wB ^ (1 / q) * vB ^ (1 / p) ≤ C * (wE ^ (1 / q) * vE ^ (1 / p)) :=
    rpow_mul_rpow_le_of_le_mul hpq hwE hvE
  have hX : m₁ * vE ^ (1 / p) ≤
      (∫⁻ z in E, uncenteredMaximalFunction μv G z ^ p ∂μv) ^ (1 / p) := by
    have hvE' : μv E = vE := withDensity_apply _ hEm
    rw [← hvE']
    exact setLAverage_mul_rpow_measure_le μv G hEm hEB hp0
  have hY : m₂ * wE ^ (1 / q) ≤
      (∫⁻ z in E, uncenteredMaximalFunction μw h z ^ q ∂μw) ^ (1 / q) := by
    have hwE' : μw E = wE := withDensity_apply _ hEm
    rw [← hwE']
    exact setLAverage_mul_rpow_measure_le μw h hEm hEB hq0
  have ha : ⨍⁻ z in squareStar P, F z = vB * m₁ / V := by
    rw [hstar, setLAverage_eq, h1]
  calc (⨍⁻ z in squareStar P, F z) * (∫⁻ z in dyadicSquare P, h z * W z)
      ≤ vB * m₁ / V * (wB * m₂) := by
        rw [ha]
        gcongr
    _ = vB * wB / V * (m₁ * m₂) := by
        simp only [ENNReal.div_eq_inv_mul]
        ring
    _ ≤ ((Ap : ℝ≥0∞) ^ (1 / p) * (C * (wE ^ (1 / q) * vE ^ (1 / p)))) * (m₁ * m₂) := by
        gcongr
        exact hA.trans (by gcongr)
    _ = K * ((m₁ * vE ^ (1 / p)) * (m₂ * wE ^ (1 / q))) := by
        rw [hK]
        ring
    _ ≤ _ := by gcongr

/-- **The bilinear estimate for a sparse family**: the terms of the sparse sum, tested against
`h W`, are controlled by the norms of `F` in `L^p(W)` and of `h` in `L^q(W)`. -/
private theorem exists_sparse_form_le {p q : ℝ} (hpq : p.HolderConjugate q) {W : ℂ → ℝ≥0∞}
    (hW : ApWeight p W) :
    ∃ D : ℝ≥0, ∀ (F h : ℂ → ℝ≥0∞), Measurable F → Measurable h →
      ∀ (S : Set (ℕ × DSquare)) (E : ℕ × DSquare → Set ℂ),
      (∀ i, MeasurableSet (E i)) → (∀ i, E i ⊆ dyadicSquare i.2) → S.PairwiseDisjoint E →
      (∀ i ∈ S, volume (dyadicSquare i.2) ≤ 2 * volume (E i)) →
      ∑' i : S, (⨍⁻ z in squareStar i.val.2, F z) *
          (∫⁻ z in dyadicSquare i.val.2, h z * W z) ≤
        D * (∫⁻ z, F z ^ p * W z) ^ (1 / p) * (∫⁻ z, h z ^ q * W z) ^ (1 / q) := by
  have hp : 1 < p := hpq.lt
  have hp0 : 0 < p := hpq.pos
  have hq1 : 1 < q := hpq.symm.lt
  have hq0 : 0 < q := hpq.symm.pos
  have hip : (0 : ℝ) ≤ 1 / p := by positivity
  have hiq : (0 : ℝ) ≤ 1 / q := by positivity
  set v := ApWeight.dual p W
  have hvm : Measurable v := hW.measurable_dual
  set μv := volume.withDensity v
  set μw := volume.withDensity W
  obtain ⟨Dd, hDw, hDv⟩ := hW.exists_isDoubling hp
  obtain ⟨Cv, hCv⟩ := exists_lintegral_rpow_uncenteredMaximalFunction_le hDv hp
  obtain ⟨Cw, hCw⟩ := exists_lintegral_rpow_uncenteredMaximalFunction_le hDw hq1
  obtain ⟨K, hterm⟩ := exists_sparse_term_le hpq hW
  set D : ℝ≥0∞ := K * (Cv : ℝ≥0∞) ^ (1 / p) * (Cw : ℝ≥0∞) ^ (1 / q) with hD
  have hDt : D ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hip ENNReal.coe_ne_top))
    (ENNReal.rpow_ne_top_of_nonneg hiq ENNReal.coe_ne_top)
  refine ⟨D.toNNReal, fun F h hF hh S E hEm hEs hEd hEv ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hDt]
  set G : ℂ → ℝ≥0∞ := fun z ↦ F z / v z
  have hGm : Measurable G := hF.div hvm
  set X : S → ℝ≥0∞ := fun i ↦ ∫⁻ z in E i, uncenteredMaximalFunction μv G z ^ p ∂μv
  set Y : S → ℝ≥0∞ := fun i ↦ ∫⁻ z in E i, uncenteredMaximalFunction μw h z ^ q ∂μw
  have hsum (φ : ℂ → ℝ≥0∞) (μ : Measure ℂ) : ∑' i : S, ∫⁻ z in E i, φ z ∂μ ≤ ∫⁻ z, φ z ∂μ := by
    rw [← lintegral_biUnion (Set.to_countable S) (fun i _ ↦ hEm i) hEd]
    exact setLIntegral_le_lintegral _ _
  have hXsum : ∑' i, X i ≤ Cv * ∫⁻ z, F z ^ p * W z :=
    (hsum _ _).trans ((hCv G hGm).trans_eq (by rw [lintegral_div_dual_rpow hp hW hF]))
  have hYsum : ∑' i, Y i ≤ Cw * ∫⁻ z, h z ^ q * W z := by
    refine (hsum _ _).trans ((hCw h hh).trans_eq ?_)
    congr 1
    rw [lintegral_withDensity_eq_lintegral_mul _ hW.measurable (hh.pow_const q)]
    simp only [Pi.mul_apply, mul_comm (W _)]
  have hroot (s : ℝ) (hs : 0 < s) (x : ℝ≥0∞) : (x ^ (1 / s)) ^ s = x := by
    rw [one_div, ENNReal.rpow_inv_rpow hs.ne']
  calc ∑' i : S, (⨍⁻ z in squareStar i.val.2, F z) * (∫⁻ z in dyadicSquare i.val.2, h z * W z)
      ≤ ∑' i, K * (X i ^ (1 / p) * Y i ^ (1 / q)) := tsum_le_tsum fun i ↦
        hterm F h hF hh i.val.2 (E i) (hEm i) (hEs i) (hEv i i.property)
    _ = K * ∑' i, X i ^ (1 / p) * Y i ^ (1 / q) := ENNReal.tsum_mul_left
    _ ≤ K * ((∑' i, X i) ^ (1 / p) * (∑' i, Y i) ^ (1 / q)) := by
        gcongr
        have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure S) hpq
          (measurable_of_countable fun i ↦ X i ^ (1 / p)).aemeasurable
          (measurable_of_countable fun i ↦ Y i ^ (1 / q)).aemeasurable
        simpa only [Pi.mul_apply, lintegral_count, hroot p hp0, hroot q hq0] using hH
    _ ≤ K * ((Cv * ∫⁻ z, F z ^ p * W z) ^ (1 / p) *
          (Cw * ∫⁻ z, h z ^ q * W z) ^ (1 / q)) := by gcongr
    _ = D * (∫⁻ z, F z ^ p * W z) ^ (1 / p) * (∫⁻ z, h z ^ q * W z) ^ (1 / q) := by
        rw [hD, ENNReal.mul_rpow_of_nonneg _ _ hip, ENNReal.mul_rpow_of_nonneg _ _ hiq]
        ring

/-- The absorption step: a finite `X ≤ c X^{1/q}` satisfies `X ≤ c^p`. -/
private theorem le_rpow_of_le_mul_rpow {p q : ℝ} (hpq : p.HolderConjugate q) {X c : ℝ≥0∞}
    (hX : X ≠ ∞) (h : X ≤ c * X ^ (1 / q)) : X ≤ c ^ p := by
  have hp0 : 0 < p := hpq.pos
  rcases eq_or_ne X 0 with h0 | h0
  · exact h0 ▸ zero_le
  have hsum : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
  have h1 : X ^ (1 / p) ≤ c := by
    refine (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) hX).ne'
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hpq.symm.pos.le) hX)).1 ?_
    rwa [← ENNReal.rpow_add _ _ h0 hX, hsum, ENNReal.rpow_one]
  have h2 := ENNReal.rpow_le_rpow h1 hp0.le
  rwa [one_div, ENNReal.rpow_inv_rpow hp0.ne'] at h2

/-- The weighted bound on a dyadic square for the truncations of `|T(f 1_{Q*})|`. -/
private theorem exists_setLIntegral_min_le
    {T : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ)} {K : ℂ → ℂ → ℂ} {C : ℝ≥0}
    {δ : ℝ} (hT : HasStandardKernel T K C δ) {p : ℝ} (hp : 1 < p) {W : ℂ → ℝ≥0∞}
    (hW : ApWeight p W) :
    ∃ A : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure ℂ)) (q : DSquare) (n : ℕ),
      ∫⁻ z in dyadicSquare q, min ‖T (cutStar f q) z‖ₑ n ^ p * W z ≤
        A * ∫⁻ z, ‖f z‖ₑ ^ p * W z := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set p' := p / (p - 1) with hp'
  have hpq : p.HolderConjugate p' := Real.HolderConjugate.conjExponent hp
  have hp'0 : 0 < p' := hpq.symm.pos
  obtain ⟨C₀, hsp⟩ := exists_sparse_bound hT
  obtain ⟨D, hD⟩ := exists_sparse_form_le hpq hW
  refine ⟨(C₀ * D) ^ p, fun f q n ↦ ?_⟩
  obtain ⟨S, E, hEm, hEs, hEd, hEv, hae⟩ := hsp f q
  set g : ℂ → ℝ≥0∞ := fun z ↦ ‖T (cutStar f q) z‖ₑ
  have hgm : Measurable g := (Lp.stronglyMeasurable _).eNorm
  have hFm : Measurable fun z ↦ ‖f z‖ₑ := (Lp.stronglyMeasurable f).eNorm
  set N := ∫⁻ z, ‖f z‖ₑ ^ p * W z
  set gn : ℂ → ℝ≥0∞ := fun z ↦ min (g z) n
  have hgnm : Measurable gn := hgm.min measurable_const
  set h : ℂ → ℝ≥0∞ := (dyadicSquare q).indicator fun z ↦ gn z ^ (p - 1)
  have hhm : Measurable h := (hgnm.pow_const _).indicator (measurableSet_dyadicSquare q)
  change ∫⁻ z in dyadicSquare q, gn z ^ p * W z ≤ _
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
  have h4 := le_rpow_of_le_mul_rpow hpq hXt (c := C₀ * D * N ^ (1 / p))
    (hXle.trans_eq (by ring))
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, one_div, ENNReal.rpow_inv_rpow hp0.ne',
    ← ENNReal.coe_mul, ← ENNReal.coe_rpow_of_nonneg _ hp0.le] at h4

/-- The weighted bound on a dyadic square. -/
private theorem exists_setLIntegral_dyadicSquare_le
    {T : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ)} {K : ℂ → ℂ → ℂ} {C : ℝ≥0}
    {δ : ℝ} (hT : HasStandardKernel T K C δ) {p : ℝ} (hp : 1 < p) {W : ℂ → ℝ≥0∞}
    (hW : ApWeight p W) :
    ∃ A : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure ℂ)) (q : DSquare),
      ∫⁻ z in dyadicSquare q, ‖T (cutStar f q) z‖ₑ ^ p * W z ≤
        A * ∫⁻ z, ‖f z‖ₑ ^ p * W z := by
  have hp0 : 0 < p := by linarith
  obtain ⟨A, hA⟩ := exists_setLIntegral_min_le hT hp hW
  refine ⟨A, fun f q ↦ ?_⟩
  set g : ℂ → ℝ≥0∞ := fun z ↦ ‖T (cutStar f q) z‖ₑ
  have hgm : Measurable g := (Lp.stronglyMeasurable _).eNorm
  change ∫⁻ z in dyadicSquare q, g z ^ p * W z ≤ _
  -- monotone convergence
  have hsup (z : ℂ) : g z ^ p * W z = ⨆ n : ℕ, min (g z) n ^ p * W z := by
    have h1 : ⨆ n : ℕ, min (g z) n = g z := by
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    have h2 : (⨆ n : ℕ, min (g z) n) ^ p = ⨆ n : ℕ, min (g z) n ^ p :=
      (ENNReal.orderIsoRpow p hp0).map_iSup _
    rw [← ENNReal.iSup_mul, ← h2, h1]
  simp_rw [hsup]
  rw [lintegral_iSup]
  · exact iSup_le (hA f q)
  · exact fun n ↦ ((hgm.min measurable_const).pow_const _).mul hW.measurable
  · intro n m hnm z
    dsimp only
    gcongr

/-- The position of the square of side `2 ^ n` at the origin in one of the four quadrants. -/
private def quadrant (s : Fin 2 → Bool) : Fin 2 → ℤ := fun i ↦ if s i then 0 else -1

/-- The four squares of side `2 ^ n` at the origin. -/
private def originSquares (n : ℕ) : Set ℂ :=
  ⋃ s : Fin 2 → Bool, dyadicSquare ((n : ℤ), quadrant s)

private theorem mem_dyadicSquare_quadrant (n : ℕ) (s : Fin 2 → Bool) (z : ℂ) :
    z ∈ dyadicSquare ((n : ℤ), quadrant s) ↔
      ∀ i, ⌊measurableEquivPi z i / 2 ^ n⌋ = quadrant s i := by
  rw [dyadicSquare, mem_preimage, mem_dyadicCube, funext_iff]
  simp only [dyadicIndex_apply, zpow_natCast]

private theorem monotone_originSquares : Monotone originSquares := by
  refine monotone_nat_of_le_succ fun n z hz ↦ ?_
  obtain ⟨s, hs⟩ := mem_iUnion.1 hz
  refine mem_iUnion.2 ⟨s, (mem_dyadicSquare_quadrant _ _ _).2 fun i ↦ ?_⟩
  have h := (mem_dyadicSquare_quadrant _ _ _).1 hs i
  have h2 : measurableEquivPi z i / 2 ^ (n + 1) =
      measurableEquivPi z i / 2 ^ n / (2 : ℕ) := by
    rw [pow_succ, div_div]
    norm_num
  rw [h2, Int.floor_div_natCast, h]
  unfold quadrant
  split <;> rfl

private theorem iUnion_originSquares : ⋃ n, originSquares n = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖z‖ (one_lt_two : (1 : ℝ) < 2)
  have hzi (i : Fin 2) : |measurableEquivPi z i| < 2 ^ n := by
    refine lt_of_le_of_lt ?_ hn
    fin_cases i
    · exact abs_re_le_norm z
    · exact abs_im_le_norm z
  refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨fun i ↦ decide (0 ≤ measurableEquivPi z i),
    (mem_dyadicSquare_quadrant _ _ _).2 fun i ↦ ?_⟩⟩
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

/-- For a square at the origin which is large enough, the cut-off does nothing. -/
private theorem cutStar_quadrant_eq (f : Lp ℂ 2 (volume : Measure ℂ)) {R : ℝ}
    (hR : ∀ᵐ z, R < ‖z‖ → f z = 0) {n : ℕ} (hn : R < 2 ^ n) (s : Fin 2 → Bool) :
    cutStar f ((n : ℤ), quadrant s) = f := by
  set q : DSquare := ((n : ℤ), quadrant s)
  refine Lp.ext ?_
  filter_upwards [coeFn_cutoffLp f (s := squareStar q) measurableSet_ball, hR] with z hz hzR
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
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  calc dist z (squareCentre q) ≤ ‖z‖ + ‖squareCentre q‖ := dist_le_norm_add_norm _ _
    _ < 8 * squareSide q := by rw [hℓ]; linarith

/-- **Weighted bound of a Calderón–Zygmund operator** for `ω ∈ A_p`, `1 < p < ∞`, on the
functions of `L²(ℂ)` with compact support. -/
theorem exists_weighted_bound
    {T : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ)} {K : ℂ → ℂ → ℂ} {C : ℝ≥0}
    {δ : ℝ} (hT : TauCeti.HasStandardKernel T K C δ) {p : ℝ} (hp : 1 < p) {w : ℂ → ℝ}
    (hw : IsMuckenhoupt p w) :
    ∃ A : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure ℂ), (∃ R : ℝ, ∀ᵐ z, R < ‖z‖ → f z = 0) →
      ∫⁻ z, ‖T f z‖ₑ ^ p * ENNReal.ofReal (w z) ≤ A * ∫⁻ z, ‖f z‖ₑ ^ p * ENNReal.ofReal (w z) := by
  rcases exists_apWeight hp hw with h0 | ⟨W, hW, hae⟩
  · refine ⟨0, fun f _ ↦ le_of_eq_of_le ((lintegral_congr_ae ?_).trans lintegral_zero) zero_le⟩
    filter_upwards [h0] with z hz
    rw [hz, ENNReal.ofReal_zero, mul_zero]
  obtain ⟨A, hA⟩ := exists_setLIntegral_dyadicSquare_le hT hp hW
  refine ⟨4 * A, fun f ⟨R, hR⟩ ↦ ?_⟩
  have hrw (g : ℂ → ℝ≥0∞) : ∫⁻ z, g z * ENNReal.ofReal (w z) = ∫⁻ z, g z * W z := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hz]
  rw [hrw, hrw]
  set N := ∫⁻ z, ‖f z‖ₑ ^ p * W z
  set g : ℂ → ℝ≥0∞ := fun z ↦ ‖T f z‖ₑ ^ p * W z
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt R (one_lt_two : (1 : ℝ) < 2)
  have hbound (n : ℕ) : ∫⁻ z in originSquares n, g z ≤ (4 * A : ℝ≥0) * N := by
    refine (lintegral_mono_set (monotone_originSquares (le_max_left n n₀))).trans ?_
    set m := max n n₀
    have hm : R < 2 ^ m := hn₀.trans_le (pow_le_pow_right₀ one_le_two (le_max_right _ _))
    refine (lintegral_iUnion_le _ _).trans ?_
    have h1 (s : Fin 2 → Bool) : ∫⁻ z in dyadicSquare ((m : ℤ), quadrant s), g z ≤ A * N := by
      have h := hA f ((m : ℤ), quadrant s)
      rwa [cutStar_quadrant_eq f hR hm s] at h
    refine (tsum_le_tsum h1).trans_eq ?_
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, ENNReal.coe_mul, mul_assoc]
    norm_num
  rw [← setLIntegral_univ g, ← iUnion_originSquares,
    setLIntegral_iUnion_of_directed _ monotone_originSquares.directed_le]
  exact iSup_le hbound

end FockTraces
