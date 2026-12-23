/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Lattice
public import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Discrete potentials (Section 2.4)

Lemma 8.  Its conclusion is `HasTailBound μ Λ p N`; this is what the proofs of the necessity and of
the sufficiency use.

## Implementation notes

With `x_l = |d_l|/ρ(l)` the operator of Lemma 8 has the nonnegative kernel
`K(b,l) = ρ(b)^N ρ(l)/|b-l|^{N+1}`, `l ≠ b`.  The estimates are proved for finite kernels, with
constants that do not depend on the size, and pass to `Λ` by monotone convergence.

* For Lemma 8(i) the Schur test on `ℓ²` uses the weight `ρ`; Riesz–Thorin (Tau Ceti) is applied
  on the counting measure of a finite set.
* For Lemma 8(ii) the interpolation between `ℓ¹` and `ℓ^∞` is Hölder's inequality (the paper
  quotes Riesz–Thorin again).
* SIMPLIFICATION (not used): for Lemma 8(i), Schur's test with the weight `ρ^{1/q}` gives all
  `1 < p ≤ 2` at once, without interpolation.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- The conclusion of Lemma 8: `d ↦ (ρ(λ')^N ∑_{λ ≠ λ'} |d_λ| / |λ' - λ|^{N+1})_{λ'}` is bounded
from `ℓ^p(ρ⁻¹)` to `ℓ^p`, `p < ∞`. -/
def HasTailBound (μ : Measure ℂ) (Λ : Set ℂ) (p : ℝ) (N : ℕ) : Prop :=
  ∃ C : ℝ≥0, ∀ d : ℂ → ℂ,
    ∑' b : Λ, (ENNReal.ofReal (massRadius μ b ^ N) *
      ∑' l : ↥(Λ \ {(b : ℂ)}), ENNReal.ofReal (‖d l‖ / dist (b : ℂ) l ^ (N + 1))) ^ p ≤
    C * ∑' l : Λ, ENNReal.ofReal ((‖d l‖ / massRadius μ l) ^ p)

/-! ### Finite kernels -/

section Kernels

variable {ι : Type*}

/-- The bound on `ℓ¹` for a kernel whose columns have sum `≤ B`. -/
private theorem sum_kernel_le [Fintype ι] {K : ι → ι → ℝ≥0} {B : ℝ≥0}
    (hcol : ∀ l, ∑ b, K b l ≤ B) (x : ι → ℝ≥0) :
    ∑ b, ∑ l, K b l * x l ≤ B * ∑ l, x l := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_left (hcol l) _

/-- The weighted Schur test on `ℓ²`. -/
private theorem sum_sq_kernel_le [Fintype ι] {K : ι → ι → ℝ≥0} {w : ι → ℝ≥0} (hw : ∀ i, w i ≠ 0)
    {A B : ℝ≥0} (hrow : ∀ b, ∑ l, K b l * w l ≤ A * w b)
    (hcol : ∀ l, ∑ b, K b l * w b ≤ B * w l) (x : ι → ℝ≥0) :
    ∑ b, (∑ l, K b l * x l) ^ 2 ≤ A * B * ∑ l, x l ^ 2 := by
  have h1 : ∀ b, (∑ l, K b l * x l) ^ 2 ≤ A * w b * ∑ l, K b l * (x l ^ 2 / w l) := by
    intro b
    refine le_trans ?_ (mul_le_mul_left (hrow b) _)
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ ↦ zero_le) (fun _ _ ↦ zero_le)
      fun l _ ↦ le_of_eq ?_
    have := hw l
    field_simp
  refine (Finset.sum_le_sum fun b _ ↦ h1 b).trans ?_
  have h2 : ∑ b, A * w b * ∑ l, K b l * (x l ^ 2 / w l) =
      A * ∑ l, (x l ^ 2 / w l) * ∑ b, K b l * w b := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [h2, mul_assoc, Finset.mul_sum _ _ B]
  refine mul_le_mul_right (Finset.sum_le_sum fun l _ ↦ ?_) _
  refine (mul_le_mul_right (hcol l) _).trans_eq ?_
  have := hw l
  field_simp

/-- Interpolation between `ℓ¹` and `ℓ^∞` for a nonnegative kernel, by Hölder's inequality. -/
private theorem sum_rpow_kernel_le [Fintype ι] {K : ι → ι → ℝ≥0} {A B : ℝ≥0}
    (hrow : ∀ b, ∑ l, K b l ≤ A) (hcol : ∀ l, ∑ b, K b l ≤ B) {p : ℝ} (hp : 1 ≤ p)
    (x : ι → ℝ≥0) :
    ∑ b, (∑ l, K b l * x l) ^ p ≤ A ^ (p - 1) * B * ∑ l, x l ^ p := by
  rcases hp.eq_or_lt with rfl | hp1
  · simpa using sum_kernel_le hcol x
  have hp0 : 0 < p := by linarith
  have hpq := Real.HolderConjugate.conjExponent hp1
  set q := p.conjExponent
  have h1 : ∀ b, (∑ l, K b l * x l) ^ p ≤ A ^ (p - 1) * ∑ l, K b l * x l ^ p := by
    intro b
    have h := NNReal.inner_le_Lp_mul_Lq Finset.univ (fun l ↦ K b l ^ (1 / p) * x l)
      (fun l ↦ K b l ^ (1 / q)) hpq
    have e1 : ∀ l, K b l ^ (1 / p) * x l * K b l ^ (1 / q) = K b l * x l := fun l ↦ by
      rw [mul_right_comm, ← NNReal.rpow_add_of_nonneg _ (by positivity)
        (one_div_nonneg.2 hpq.symm.nonneg), one_div, one_div, hpq.inv_add_inv_eq_one,
        NNReal.rpow_one]
    have e2 : ∀ l, (K b l ^ (1 / p) * x l) ^ p = K b l * x l ^ p := fun l ↦ by
      rw [NNReal.mul_rpow, ← NNReal.rpow_mul, one_div_mul_cancel hp0.ne', NNReal.rpow_one]
    have e3 : ∀ l, (K b l ^ (1 / q)) ^ q = K b l := fun l ↦ by
      rw [← NNReal.rpow_mul, one_div_mul_cancel hpq.symm.ne_zero, NNReal.rpow_one]
    simp only [e1, e2, e3] at h
    refine (NNReal.rpow_le_rpow h hp0.le).trans ?_
    rw [NNReal.mul_rpow, ← NNReal.rpow_mul, ← NNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      NNReal.rpow_one, mul_comm]
    have e4 : 1 / q * p = p - 1 := by
      have := hpq.sub_one_mul_conj
      have hq0 := hpq.symm.ne_zero
      field_simp
      linarith
    rw [e4]
    exact mul_le_mul_left (NNReal.rpow_le_rpow (hrow b) (by linarith)) _
  refine (Finset.sum_le_sum fun b _ ↦ h1 b).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_right (sum_kernel_le hcol fun l ↦ x l ^ p) _

/-- The `eLpNorm` for the counting measure of a finite type. -/
private theorem eLpNorm_count_rpow [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (f : ι → ℂ) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) Measure.count = (↑(∑ i, ‖f i‖₊ ^ p) : ℝ≥0∞) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    (measurable_of_finite f).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, lintegral_count,
    tsum_fintype, ENNReal.ofNNReal_finsetSum]
  simp only [eNorm_eq_nnNorm, ENNReal.coe_rpow_of_nonneg _ hp.le]

/-- A bound between `p`-th powers of sums is a bound between `eLpNorm`s. -/
private theorem eLpNorm_count_le [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (f g : ι → ℂ) {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (h : ∑ i, ‖g i‖₊ ^ p ≤ C * ∑ i, ‖f i‖₊ ^ p) :
    eLpNorm g (ENNReal.ofReal p) Measure.count ≤
      ↑(C ^ (1 / p)) * eLpNorm f (ENNReal.ofReal p) Measure.count := by
  have hp' : 0 ≤ 1 / p := by positivity
  rw [eLpNorm_count_rpow f hp, eLpNorm_count_rpow g hp, ENNReal.coe_rpow_of_nonneg _ hp',
    ← ENNReal.mul_rpow_of_nonneg _ _ hp', ← ENNReal.coe_mul]
  exact ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.2 h) hp'

/-- The operator with kernel `K` on the functions on a finite set. -/
private def kernelOp [Fintype ι] (K : ι → ι → ℝ≥0) (f : ι → ℂ) (b : ι) : ℂ :=
  ∑ l, ((K b l : ℝ) : ℂ) * f l

private theorem nnnorm_kernelOp_le [Fintype ι] (K : ι → ι → ℝ≥0) (f : ι → ℂ) (b : ι) :
    ‖kernelOp K f b‖₊ ≤ ∑ l, K b l * ‖f l‖₊ := by
  refine (nnNorm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [nnNorm_mul, Complex.nnNorm_real, NNReal.nnNorm_eq]

/-- The bound of `kernelOp` on `ℓ¹` for a kernel whose columns have sum `≤ B`. -/
private theorem eLpNorm_kernelOp_one_le [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {K : ι → ι → ℝ≥0} {B : ℝ≥0} (hcol : ∀ l, ∑ b, K b l ≤ B) (f : ι → ℂ) :
    eLpNorm (kernelOp K f) 1 Measure.count ≤ B * eLpNorm f 1 Measure.count := by
  have h := eLpNorm_count_le f (kernelOp K f) (p := 1) one_pos (C := B) (by
    simp only [NNReal.rpow_one]
    exact (Finset.sum_le_sum fun b _ ↦ nnnorm_kernelOp_le K f b).trans (sum_kernel_le hcol _))
  rwa [ENNReal.ofReal_one, div_one, NNReal.rpow_one] at h

/-- The bound of `kernelOp` on `ℓ²` by the weighted Schur test. -/
private theorem eLpNorm_kernelOp_two_le [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {K : ι → ι → ℝ≥0} {w : ι → ℝ≥0} (hw : ∀ i, w i ≠ 0) {A B : ℝ≥0}
    (hrow : ∀ b, ∑ l, K b l * w l ≤ A * w b) (hcol : ∀ l, ∑ b, K b l * w b ≤ B * w l)
    (f : ι → ℂ) :
    eLpNorm (kernelOp K f) 2 Measure.count ≤
      ↑((A * B) ^ (1 / 2 : ℝ)) * eLpNorm f 2 Measure.count := by
  have h := eLpNorm_count_le f (kernelOp K f) (p := 2) two_pos (C := A * B) (by
    simp only [NNReal.rpow_two]
    exact (Finset.sum_le_sum fun b _ ↦ pow_le_pow_left₀ zero_le (nnnorm_kernelOp_le K f b) 2).trans
      (sum_sq_kernel_le hw hrow hcol _))
  rwa [ENNReal.ofReal_ofNat 2] at h

/-- `kernelOp` as a linear map from simple functions, the form that Riesz–Thorin requires. -/
private def kernelOpSimple [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (K : ι → ι → ℝ≥0) : SimpleFunc ι ℂ →ₗ[ℂ] (ι →ₘ[Measure.count] ℂ) where
  toFun f := AEEqFun.mk (kernelOp K f) (measurable_of_finite _).aestronglyMeasurable
  map_add' f g := by
    rw [AEEqFun.mk_add_mk]
    congr 1
    funext b
    simp only [kernelOp, FunLike.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    rw [RingHom.id_apply, AEEqFun.smul_mk]
    congr 1
    funext b
    simp only [kernelOp, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Riesz–Thorin between the `ℓ¹` bound and the weighted Schur test on `ℓ²`. -/
private theorem sum_rpow_kernel_le_of_schur [Fintype ι] {K : ι → ι → ℝ≥0} {w : ι → ℝ≥0}
    (hw : ∀ i, w i ≠ 0) {B₁ A B : ℝ≥0} (h1 : ∀ l, ∑ b, K b l ≤ B₁)
    (hrow : ∀ b, ∑ l, K b l * w l ≤ A * w b) (hcol : ∀ l, ∑ b, K b l * w b ≤ B * w l)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (x : ι → ℝ≥0) :
    ∑ b, (∑ l, K b l * x l) ^ p ≤
      (B₁ ^ (1 - (2 - 2 / p)) * ((A * B) ^ (1 / 2 : ℝ)) ^ (2 - 2 / p)) ^ p * ∑ l, x l ^ p := by
  have hp0 : 0 < p := by linarith
  rcases hp1.eq_or_lt with rfl | hp1'
  · have e : (B₁ ^ (1 - (2 - 2 / (1 : ℝ))) * ((A * B) ^ (1 / 2 : ℝ)) ^ (2 - 2 / (1 : ℝ))) ^
        (1 : ℝ) = B₁ := by
      rw [show (2 : ℝ) - 2 / 1 = 0 by norm_num, sub_zero, NNReal.rpow_one, NNReal.rpow_zero,
        mul_one, NNReal.rpow_one]
    rw [e]
    simpa only [NNReal.rpow_one] using sum_kernel_le h1 x
  rcases hp2.eq_or_lt with rfl | hp2'
  · have e : (B₁ ^ (1 - (2 - 2 / (2 : ℝ))) * ((A * B) ^ (1 / 2 : ℝ)) ^ (2 - 2 / (2 : ℝ))) ^
        (2 : ℝ) = A * B := by
      rw [show (2 : ℝ) - 2 / 2 = 1 by norm_num, sub_self, NNReal.rpow_zero, NNReal.rpow_one,
        one_mul, ← NNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, NNReal.rpow_one]
    rw [e]
    simpa only [NNReal.rpow_two] using sum_sq_kernel_le hw hrow hcol x
  let : MeasurableSpace ι := ⊤
  set θ : ℝ := 2 - 2 / p with hθ
  have hθ0 : 0 < θ := by
    have : 2 / p < 2 := by rw [div_lt_iff₀ hp0]; linarith
    linarith
  have hθ1 : θ < 1 := by
    have : 1 < 2 / p := by rw [lt_div_iff₀ hp0]; linarith
    linarith
  have hT : ∀ (f : SimpleFunc ι ℂ) (q : ℝ≥0∞),
      eLpNorm (kernelOpSimple K f) q Measure.count = eLpNorm (kernelOp K f) q Measure.count :=
    fun f q ↦ eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)
  have hexp : (ENNReal.ofReal p)⁻¹ =
      ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos, inv_one, mul_one,
      ← ENNReal.ofReal_mul hθ0.le, ← ENNReal.ofReal_add (by linarith) (by positivity),
      ← ENNReal.ofReal_inv_of_pos hp0]
    congr 1
    rw [hθ]
    field_simp
    ring
  set xs : SimpleFunc ι ℂ :=
    ⟨fun l ↦ ((x l : ℝ) : ℂ), fun _ ↦ trivial, Set.finite_range _⟩
  have h := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := kernelOpSimple K)
    (p₀ := 1) (p₁ := 2) (p := ENNReal.ofReal p) (q₀ := 1) (q₁ := 2) (q := ENNReal.ofReal p) le_rfl
    one_le_two ⟨hθ0, hθ1⟩ hexp hexp ENNReal.ofReal_ne_top
    (M₀ := B₁) (M₁ := (A * B) ^ (1 / 2 : ℝ))
    (fun f ↦ (hT f 1).trans_le (eLpNorm_kernelOp_one_le h1 f))
    (fun f ↦ (hT f 2).trans_le (eLpNorm_kernelOp_two_le hw hrow hcol f)) xs
  set M : ℝ≥0 := B₁ ^ (1 - θ) * ((A * B) ^ (1 / 2 : ℝ)) ^ θ
  have hx : ∀ l, ‖xs l‖₊ = x l := fun l ↦ by
    change ‖((x l : ℝ) : ℂ)‖₊ = x l
    rw [Complex.nnNorm_real, NNReal.nnNorm_eq]
  have hy : ∀ b, ‖kernelOp K xs b‖₊ = ∑ l, K b l * x l := fun b ↦ by
    have : kernelOp K xs b = (((∑ l, K b l * x l : ℝ≥0) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [this, Complex.nnNorm_real, NNReal.nnNorm_eq]
  rw [hT, eLpNorm_count_rpow _ hp0, eLpNorm_count_rpow _ hp0] at h
  simp only [hx, hy] at h
  have h' := ENNReal.rpow_le_rpow h hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one,
    ← ENNReal.coe_rpow_of_nonneg _ hp0.le, ← ENNReal.coe_mul] at h'
  exact ENNReal.coe_le_coe.1 h'

/-- Monotone convergence: a bound for all the finite cuts of a nonnegative kernel, with a constant
independent of the cut, gives the bound for the kernel. -/
private theorem tsum_rpow_kernel_le_of_finset {K : ι → ι → ℝ≥0} {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (x : ι → ℝ≥0)
    (h : ∀ F : Finset ι, ∑ b : F, (∑ l : F, K b l * x l) ^ p ≤ C * ∑ l : F, x l ^ p) :
    ∑' b, (∑' l, (K b l : ℝ≥0∞) * x l) ^ p ≤ C * ∑' l, (x l : ℝ≥0∞) ^ p := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S ↦ ?_
  have hmono : ∀ b, Monotone fun T : Finset ι ↦ (∑ l ∈ T, (K b l : ℝ≥0∞) * x l) ^ p :=
    fun b T U hTU ↦ ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset hTU) hp.le
  have hsup : ∀ b, (∑' l, (K b l : ℝ≥0∞) * x l) ^ p =
      ⨆ T : Finset ι, (∑ l ∈ T, (K b l : ℝ≥0∞) * x l) ^ p := fun b ↦ by
    rw [tsum_eq_iSup_sum]
    exact (ENNReal.monotone_rpow_of_nonneg hp.le).map_iSup_of_continuousAt
      ENNReal.continuous_rpow_const.continuousAt (ENNReal.zero_rpow_of_pos hp)
  simp only [hsup]
  rw [ENNReal.finsetSum_iSup_of_monotone hmono]
  refine iSup_le fun T ↦ ?_
  have hF := ENNReal.coe_le_coe.2 (h (S ∪ T))
  simp only [ENNReal.ofNNReal_finsetSum, ENNReal.coe_mul,
    ENNReal.coe_rpow_of_nonneg _ hp.le] at hF
  have e : ∀ b, ∑ l : ↥(S ∪ T), (K b l : ℝ≥0∞) * x l = ∑ l ∈ S ∪ T, (K b l : ℝ≥0∞) * x l :=
    fun b ↦ Finset.sum_coe_sort (S ∪ T) fun l ↦ (K b l : ℝ≥0∞) * x l
  simp only [e] at hF
  rw [Finset.sum_coe_sort (S ∪ T) fun b ↦ (∑ l ∈ S ∪ T, (K b l : ℝ≥0∞) * x l) ^ p,
    Finset.sum_coe_sort (S ∪ T) fun l ↦ (x l : ℝ≥0∞) ^ p] at hF
  refine (Finset.sum_le_sum fun b _ ↦ hmono b Finset.subset_union_right).trans
    ((Finset.sum_le_sum_of_subset Finset.subset_union_left).trans (hF.trans ?_))
  exact mul_le_mul_right (sum_le_tsum _) _

end Kernels

/-! ### The kernel of Lemma 8 -/

/-- The kernel `ρ(b)^N ρ(l) / |b - l|^{N+1}`, `l ≠ b`. -/
private def tailKernel (μ : Measure ℂ) (N : ℕ) (b l : ℂ) : ℝ≥0 :=
  if l = b then 0 else (massRadius μ b ^ N * massRadius μ l / dist b l ^ (N + 1)).toNNReal

/-- The value of the kernel off the diagonal. -/
private theorem coe_tailKernel_of_ne (μ : Measure ℂ) (N : ℕ) {b l : ℂ} (h : l ≠ b) :
    (tailKernel μ N b l : ℝ≥0∞) =
      ENNReal.ofReal (massRadius μ b ^ N * massRadius μ l / dist b l ^ (N + 1)) := by
  rw [tailKernel, ite_eq_right h]
  rfl

/-- A sum over `Λ ∖ {b}` as a sum over `Λ`. -/
private theorem tsum_ite_eq_tsum_diff (Λ : Set ℂ) (b : ℂ) (f : ℂ → ℝ≥0∞) :
    ∑' l : Λ, (if (l : ℂ) = b then 0 else f l) = ∑' l : ↥(Λ \ {b}), f l := by
  rw [tsum_subtype Λ fun l ↦ if l = b then 0 else f l, tsum_subtype (Λ \ {b}) f]
  refine tsum_congr fun l ↦ ?_
  by_cases hl : l ∈ Λ <;> by_cases hb : l = b <;> simp [hl, hb]

/-- The sum of `|d_l|/|b - l|^{N+1}` in terms of the kernel and `x_l = |d_l|/ρ(l)`. -/
private theorem ofReal_mul_tsum_eq {μ : Measure ℂ} (hρ : ∀ z, 0 < massRadius μ z) (Λ : Set ℂ)
    (N : ℕ) (d : ℂ → ℂ) (b : ℂ) :
    ENNReal.ofReal (massRadius μ b ^ N) *
        ∑' l : ↥(Λ \ {b}), ENNReal.ofReal (‖d l‖ / dist b l ^ (N + 1)) =
      ∑' l : Λ, (tailKernel μ N b l : ℝ≥0∞) * ((‖d l‖ / massRadius μ l).toNNReal : ℝ≥0∞) := by
  rw [← ENNReal.tsum_mul_left, ← tsum_ite_eq_tsum_diff Λ b fun l ↦
    ENNReal.ofReal (massRadius μ b ^ N) * ENNReal.ofReal (‖d l‖ / dist b l ^ (N + 1))]
  refine tsum_congr fun l ↦ ?_
  unfold tailKernel
  split_ifs with h
  · simp
  change _ = ENNReal.ofReal _ * ENNReal.ofReal _
  have h1 := hρ b
  have h2 := hρ l
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- Reduction of `HasTailBound` to the finite cuts of the kernel. -/
private theorem hasTailBound_of_finset {μ : Measure ℂ} (hρ : ∀ z, 0 < massRadius μ z) {Λ : Set ℂ}
    {p : ℝ} (hp : 0 < p) {N : ℕ} {C : ℝ≥0}
    (h : ∀ (F : Finset Λ) (x : Λ → ℝ≥0),
      ∑ b : F, (∑ l : F, tailKernel μ N (b : Λ) (l : Λ) * x l) ^ p ≤ C * ∑ l : F, x l ^ p) :
    HasTailBound μ Λ p N := by
  refine ⟨C, fun d ↦ ?_⟩
  set x : Λ → ℝ≥0 := fun l ↦ (‖d l‖ / massRadius μ l).toNNReal
  have key := tsum_rpow_kernel_le_of_finset (K := fun b l : Λ ↦ tailKernel μ N b l) hp x
    fun F ↦ h F x
  simp only [ofReal_mul_tsum_eq hρ Λ N d]
  refine key.trans_eq ?_
  congr 1
  refine tsum_congr fun l ↦ ?_
  exact ENNReal.ofReal_rpow_of_nonneg (div_nonneg (norm_nonneg _) (hρ _).le) hp.le

/-- A row or column sum of a finite cut is bounded by a sum over `Λ ∖ {a}`. -/
private theorem sum_le_of_tsum_diff_le {Λ : Set ℂ} (F : Finset Λ) (a : ℂ) (g : F → ℝ≥0)
    (f : ℂ → ℝ≥0∞) (hg : ∀ l : F, (g l : ℝ≥0∞) ≤ if ((l : Λ) : ℂ) = a then 0 else f (l : Λ))
    {C : ℝ≥0} (h : ∑' l : ↥(Λ \ {a}), f l ≤ C) : ∑ l, g l ≤ C := by
  rw [← ENNReal.coe_le_coe, ENNReal.ofNNReal_finsetSum]
  refine le_trans ?_ h
  rw [← tsum_ite_eq_tsum_diff Λ a f]
  refine (Finset.sum_le_sum fun l _ ↦ hg l).trans ?_
  rw [Finset.sum_coe_sort F fun l : Λ ↦ if (l : ℂ) = a then 0 else f l]
  exact sum_le_tsum _

/-! ### The row and column sums -/

/-- `∑_{λ ≠ λ'} ρ(λ)² / |λ - λ'|³ ≲ ρ(λ')⁻¹`. -/
private theorem exists_tsum_massRadius_sq_div_cube_le {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) :
    ∃ C : ℝ≥0, ∀ b ∈ Λ, ∑' l : ↥(Λ \ {b}),
      ENNReal.ofReal (massRadius μ l ^ 2 / dist (l : ℂ) b ^ 3) ≤
        C * ENNReal.ofReal (massRadius μ b)⁻¹ := by
  obtain ⟨C, h⟩ := exists_tsum_massRadius_sq_le hμ hΛ one_pos
  have e : ∀ z w : ℂ, dist z w ^ (2 + (1 : ℝ)) = dist z w ^ 3 := fun z w ↦ by norm_num
  exact ⟨C, by simpa only [e, Real.rpow_neg_one] using h⟩

/-- The column sums of the kernel of order `N = m + 2`, for a `δ`-separated set. -/
private theorem sum_tailKernel_col_le {μ : Measure ℂ} (hρ : ∀ z, 0 < massRadius μ z) {Λ : Set ℂ}
    {δ : ℝ} (hδ : 0 < δ) (hsep : IsRhoSeparatedWith μ δ Λ) {C₁ : ℝ≥0}
    (h₁ : ∀ b ∈ Λ, ∑' l : ↥(Λ \ {b}),
      ENNReal.ofReal (massRadius μ l ^ 2 / dist (l : ℂ) b ^ 3) ≤
        C₁ * ENNReal.ofReal (massRadius μ b)⁻¹) (m : ℕ) (F : Finset Λ) (l : F) :
    ∑ b : F, tailKernel μ (m + 2) (b : Λ) (l : Λ) ≤ (δ⁻¹ ^ m).toNNReal * C₁ := by
  set a : ℂ := ((l : Λ) : ℂ)
  refine sum_le_of_tsum_diff_le F a _ (fun b ↦ ENNReal.ofReal (δ⁻¹ ^ m * massRadius μ a) *
    ENNReal.ofReal (massRadius μ b ^ 2 / dist b a ^ 3)) (fun b ↦ ?_) ?_
  · split_ifs with h
    · simp [tailKernel, a, h]
    have ha := hρ a
    have hb := hρ (b : Λ)
    rw [coe_tailKernel_of_ne _ _ (Ne.symm h), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd : δ * massRadius μ (b : Λ) ≤ dist ((b : Λ) : ℂ) a :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hδ.le).trans
        (hsep _ (b : Λ).property _ (l : Λ).property h)
    have hd0 : 0 < dist ((b : Λ) : ℂ) a := dist_pos.2 h
    have hq : massRadius μ (b : Λ) / dist ((b : Λ) : ℂ) a ≤ δ⁻¹ := by
      rw [div_le_iff₀ hd0, le_inv_mul_iff₀ hδ]
      exact hd
    have e : massRadius μ (b : Λ) ^ (m + 2) * massRadius μ a /
          dist ((b : Λ) : ℂ) a ^ (m + 2 + 1) =
        (massRadius μ (b : Λ) / dist ((b : Λ) : ℂ) a) ^ m * (massRadius μ a *
          (massRadius μ (b : Λ) ^ 2 / dist ((b : Λ) : ℂ) a ^ 3)) := by
      rw [div_pow]
      field_simp
      ring
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq m) (by positivity)
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (h₁ a (l : Λ).property) _).trans_eq ?_
  have ha := hρ a
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
    mul_inv_cancel₀ ha.ne', mul_one, ENNReal.coe_mul, mul_comm]
  rfl

/-- The row sums of the kernel of order `2` with the weight `ρ`. -/
private theorem sum_tailKernel_two_row_mul_le {μ : Measure ℂ} (hρ : ∀ z, 0 < massRadius μ z)
    {Λ : Set ℂ} {C₁ : ℝ≥0}
    (h₁ : ∀ b ∈ Λ, ∑' l : ↥(Λ \ {b}),
      ENNReal.ofReal (massRadius μ l ^ 2 / dist (l : ℂ) b ^ 3) ≤
        C₁ * ENNReal.ofReal (massRadius μ b)⁻¹) (F : Finset Λ) (b : F) :
    ∑ l : F, tailKernel μ 2 (b : Λ) (l : Λ) * (massRadius μ (l : Λ)).toNNReal ≤
      C₁ * (massRadius μ (b : Λ)).toNNReal := by
  set a : ℂ := ((b : Λ) : ℂ)
  have hrc : ∀ z, ((massRadius μ z).toNNReal : ℝ≥0∞) = ENNReal.ofReal (massRadius μ z) :=
    fun _ ↦ rfl
  have h := sum_le_of_tsum_diff_le F a
    (fun l ↦ tailKernel μ 2 a (l : Λ) * (massRadius μ (l : Λ)).toNNReal)
    (fun l ↦ ENNReal.ofReal (massRadius μ a ^ 2) *
      ENNReal.ofReal (massRadius μ l ^ 2 / dist l a ^ 3))
    (C := C₁ * (massRadius μ a).toNNReal) (fun l ↦ ?_) ?_
  · exact h
  · split_ifs with h
    · simp [tailKernel, h]
    rw [ENNReal.coe_mul, coe_tailKernel_of_ne _ _ h, hrc, ← ENNReal.ofReal_mul (by
      have := hρ a; have := hρ (l : Λ); positivity),
      ← ENNReal.ofReal_mul (by have := hρ a; positivity), dist_comm a]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    ring
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (h₁ a (b : Λ).property) _).trans_eq ?_
  have h1 := hρ a
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), ENNReal.coe_mul, hrc]
  congr 2
  field_simp

/-- The column sums of the kernel of order `2` with the weight `ρ`. -/
private theorem sum_tailKernel_two_col_mul_le {μ : Measure ℂ} (hρ : ∀ z, 0 < massRadius μ z)
    {Λ : Set ℂ} {C₃ : ℝ≥0}
    (h₃ : ∀ b ∈ Λ, ∑' l : ↥(Λ \ {b}),
      ENNReal.ofReal (massRadius μ l ^ 3 / dist (l : ℂ) b ^ 3) ≤ C₃) (F : Finset Λ) (l : F) :
    ∑ b : F, tailKernel μ 2 (b : Λ) (l : Λ) * (massRadius μ (b : Λ)).toNNReal ≤
      C₃ * (massRadius μ (l : Λ)).toNNReal := by
  set a : ℂ := ((l : Λ) : ℂ)
  have hrc : ∀ z, ((massRadius μ z).toNNReal : ℝ≥0∞) = ENNReal.ofReal (massRadius μ z) :=
    fun _ ↦ rfl
  have h := sum_le_of_tsum_diff_le F a
    (fun b ↦ tailKernel μ 2 (b : Λ) a * (massRadius μ (b : Λ)).toNNReal)
    (fun b ↦ ENNReal.ofReal (massRadius μ a) *
      ENNReal.ofReal (massRadius μ b ^ 3 / dist b a ^ 3))
    (C := C₃ * (massRadius μ a).toNNReal) (fun b ↦ ?_) ?_
  · exact h
  · split_ifs with h
    · simp [tailKernel, h]
    rw [ENNReal.coe_mul, coe_tailKernel_of_ne _ _ (Ne.symm h), hrc, ← ENNReal.ofReal_mul (by
      have := hρ a; have := hρ (b : Λ); positivity), ← ENNReal.ofReal_mul (hρ a).le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    ring
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (h₃ a (l : Λ).property) _).trans_eq ?_
  rw [ENNReal.coe_mul, hrc, mul_comm]

/-! ### Lemma 8 -/

/-- **Lemma 8(i).** Let `Λ` be `ρ`-separated and `1 ≤ p ≤ 2`.  If `d ∈ ℓ^p(ρ⁻¹)`, then
`(∑_{λ ≠ λ'} d_λ / |λ' - λ|³)_{λ'} ∈ ℓ^p(ρ²)`. -/
theorem lemma8_i {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ}
    (hΛ : IsRhoSeparated μ Λ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) : HasTailBound μ Λ p 2 := by
  have hρ := hμ.massRadius_pos
  obtain ⟨δ, hδ, hsep⟩ := id hΛ
  obtain ⟨C₁, h₁⟩ := exists_tsum_massRadius_sq_div_cube_le hμ hΛ
  obtain ⟨C₃, h₃⟩ := exists_tsum_massRadius_cube_le hμ hΛ
  exact hasTailBound_of_finset hρ (one_pos.trans_le hp1) fun F x ↦
    sum_rpow_kernel_le_of_schur (w := fun l : F ↦ (massRadius μ (l : Λ)).toNNReal)
      (fun _ ↦ (Real.toNNReal_pos.2 (hρ _)).ne') (sum_tailKernel_col_le hρ hδ hsep h₁ 0 F)
      (sum_tailKernel_two_row_mul_le hρ h₁ F) (sum_tailKernel_two_col_mul_le hρ h₃ F) hp1 hp2 _

/-- **Lemma 8(ii)**, `1 ≤ p < ∞`.  Let `Λ` be `ρ`-separated and let `N > 1/t`.  If
`d ∈ ℓ^p(ρ⁻¹)`, then `(∑_{λ ≠ λ'} d_λ / |λ' - λ|^{N+1})_{λ'} ∈ ℓ^p(ρ^N)`. -/
theorem lemma8_ii {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {t : ℝ}
    (ht : IsLemma3Exponent μ t) {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) {p : ℝ} (hp : 1 ≤ p) {N : ℕ}
    (hN : 1 / t < N) : HasTailBound μ Λ p N := by
  have hρ := hμ.massRadius_pos
  obtain ⟨δ, hδ, hsep⟩ := id hΛ
  have hN2 : 2 ≤ N := by
    have h1 : 1 < 1 / t := by rw [lt_div_iff₀ ht.1, one_mul]; exact ht.2.1
    exact Nat.one_lt_cast.1 (h1.trans hN)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN2
  obtain ⟨C₁, h₁⟩ := exists_tsum_massRadius_sq_div_cube_le hμ hΛ
  obtain ⟨C₂, h₂⟩ := IsLemma3Exponent.exists_tsum_massRadius_le hμ ht hΛ hN
  -- the row sums
  have hrow : ∀ (F : Finset Λ) (b : F), ∑ l : F, tailKernel μ (m + 2) (b : Λ) (l : Λ) ≤ C₂ := by
    intro F b
    set a : ℂ := ((b : Λ) : ℂ)
    refine sum_le_of_tsum_diff_le F a _ (fun l ↦ ENNReal.ofReal (massRadius μ a ^ (m + 2)) *
      ENNReal.ofReal (massRadius μ l / dist l a ^ (m + 2 + 1))) (fun l ↦ ?_) ?_
    · split_ifs with h
      · simp [tailKernel, a, h]
      rw [coe_tailKernel_of_ne _ _ h, ← ENNReal.ofReal_mul (by have := hρ a; positivity),
        dist_comm a]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      ring
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right (h₂ a (b : Λ).property) _).trans_eq ?_
    have h1 : 0 < massRadius μ a ^ (m + 2) := pow_pos (hρ a) _
    rw [mul_left_comm, ← ENNReal.ofReal_mul h1.le, mul_inv_cancel₀ h1.ne',
      ENNReal.ofReal_one, mul_one]
  exact hasTailBound_of_finset hρ (one_pos.trans_le hp) fun F x ↦
    sum_rpow_kernel_le (hrow F) (sum_tailKernel_col_le hρ hδ hsep h₁ m F) hp _

/-- **Lemma 8(ii)**, `p = ∞`. -/
theorem lemma8_ii_top {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {t : ℝ}
    (ht : IsLemma3Exponent μ t) {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) {N : ℕ} (hN : 1 / t < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℂ → ℂ) (M : ℝ), (∀ l ∈ Λ, ‖d l‖ ≤ M * massRadius μ l) → ∀ b ∈ Λ,
      Summable (fun l : ↥(Λ \ {b}) ↦ ‖d l‖ / dist b l ^ (N + 1)) ∧
        massRadius μ b ^ N * ∑' l : ↥(Λ \ {b}), ‖d l‖ / dist b l ^ (N + 1) ≤ C * M := by
  obtain ⟨C, hC⟩ := IsLemma3Exponent.exists_tsum_massRadius_le hμ ht hΛ hN
  refine ⟨C, C.coe_nonneg, fun d M hd b hb ↦ ?_⟩
  have hρ := hμ.massRadius_pos
  have hM : 0 ≤ M :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hd b hb)) (hρ b)
  set f : ↥(Λ \ {b}) → ℝ := fun l ↦ massRadius μ l / dist (l : ℂ) b ^ (N + 1) with hf
  have hf0 : ∀ l, 0 ≤ f l := fun l ↦ div_nonneg (hρ _).le (by positivity)
  have hbN : 0 < massRadius μ b ^ N := pow_pos (hρ b) _
  have hsum : ∑' l, ENNReal.ofReal (f l) ≤ ENNReal.ofReal (C * (massRadius μ b ^ N)⁻¹) := by
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact hC b hb
  have hfs : Summable f := by
    have h := ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum)
    simpa only [ENNReal.toReal_ofReal (hf0 _)] using h
  have hft : ∑' l, f l ≤ C * (massRadius μ b ^ N)⁻¹ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_tsum_of_nonneg hf0 hfs]
    exact hsum
  have hle : ∀ l : ↥(Λ \ {b}), ‖d l‖ / dist b l ^ (N + 1) ≤ M * f l := fun l ↦ by
    rw [hf, dist_comm]
    dsimp only
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hd l l.property.1) (by positivity)
  have hds : Summable fun l : ↥(Λ \ {b}) ↦ ‖d l‖ / dist b l ^ (N + 1) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle (hfs.mul_left M)
  refine ⟨hds, ?_⟩
  have h1 := hds.tsum_le_tsum hle (hfs.mul_left M)
  rw [tsum_mul_left] at h1
  refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hft hM))
    hbN.le).trans_eq ?_
  field_simp


end FockTraces
