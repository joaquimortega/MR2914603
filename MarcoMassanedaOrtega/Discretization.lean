/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.CellPotentials.Kernel
public import MarcoMassanedaOrtega.CellPotentials.Geometry
public import MarcoMassanedaOrtega.Discretization.OneCell
public import AnalysisToolkit.Measures.MomentMatching

/-!
# Discretization of the cell measures (Lemma 15)

Adapted from MR2006561 (`MarcoMassanedaOrtega/Discretization.lean`), see `VENDORED_D.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal
open MMO.Cells

@[expose] public noncomputable section

namespace MMO

/-! ## Moment matching: forms of the lemmas of the common library used here -/

/-- `exists_multiset_sum_pow_eq` with the bound `‖p j‖ ≤ m ρ^j`. -/
private lemma exists_multiset_psum (m : ℕ) (p : ℕ → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hp : ∀ j, ‖p j‖ ≤ m * ρ ^ j) :
    ∃ Z : Multiset ℂ, Multiset.card Z = m ∧ (∀ j, 1 ≤ j → j ≤ m → (Z.map (· ^ j)).sum = p j) ∧
      ∀ z ∈ Z, ‖z‖ ≤ 2 * m * ρ := by
  obtain ⟨Z, hcard, hsum, hnorm⟩ := exists_multiset_sum_pow_eq m p
    (B := m * ρ) (by positivity) fun j hj ↦ by
      obtain ⟨hj1, -⟩ := Finset.mem_Icc.1 hj
      refine (hp j).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Nat.le_self_pow (by omega) m
  exact ⟨Z, hcard, fun j h1 h2 ↦ hsum j (Finset.mem_Icc.2 ⟨h1, h2⟩),
    fun z hz ↦ (hnorm z hz).trans_eq (by ring)⟩

/-- Powers of `z - c` are integrable for a finite measure carried by a disc. -/
private lemma integrable_pow_sub {μ : Measure ℂ} [IsFiniteMeasure μ] {c : ℂ} {r : ℝ}
    (hsupp : μ (closedBall c r)ᶜ = 0) (t : ℕ) : Integrable (fun z ↦ (z - c) ^ t) μ := by
  refine Integrable.of_bound ((continuous_id.sub continuous_const).pow t).aestronglyMeasurable
    (r ^ t) ?_
  filter_upwards [mem_ae_iff.mpr hsupp] with z hz
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.mp hz) t

/-- Bound for the centred moments of a measure carried by a disc. -/
private lemma norm_integral_pow_sub_le {μ : Measure ℂ} [IsFiniteMeasure μ] {c : ℂ} {r : ℝ}
    (hsupp : μ (closedBall c r)ᶜ = 0) (t : ℕ) :
    ‖∫ z, (z - c) ^ t ∂μ‖ ≤ r ^ t * μ.real Set.univ := by
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [mem_ae_iff.mpr hsupp] with z hz
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.mp hz) t

/-- Matching the centred moments of order `< m` gives exactness on polynomials of degree `< m`. -/
private lemma integral_eval_eq_of_moments {μ : Measure ℂ} [IsFiniteMeasure μ] {c : ℂ} {r : ℝ}
    (hsupp : μ (closedBall c r)ᶜ = 0) (Λ : Multiset ℂ) (m : ℕ)
    (h : ∀ t < m, ∫ z, (z - c) ^ t ∂μ = (Λ.map fun w ↦ (w - c) ^ t).sum)
    (p : Polynomial ℂ) (hp : p.natDegree < m) :
    ∫ z, p.eval z ∂μ = (Λ.map fun w ↦ p.eval w).sum := by
  set p' := p.comp (Polynomial.X + Polynomial.C c) with hp'def
  have hp' : p'.natDegree < m := by
    rw [hp'def, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
    exact hp
  have hev : ∀ z, p.eval z = ∑ i ∈ Finset.range m, p'.coeff i * (z - c) ^ i := fun z ↦ by
    rw [← Polynomial.eval_eq_sum_range' hp' (z - c)]
    simp [hp'def, Polynomial.eval_comp]
  simp_rw [hev]
  rw [integral_finsetSum _ (fun i _ ↦ (integrable_pow_sub hsupp i).const_mul _)]
  simp_rw [integral_const_mul]
  rw [Finset.sum_congr rfl (fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)])]
  simp_rw [← Multiset.sum_map_mul_left]
  clear h
  generalize Finset.range m = s
  induction Λ using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]

/-- `∑_{l<k} (z + τ ζ^l)^t = k z^t` for `t < k` and `ζ` a primitive `k`-th root of unity. -/
private lemma sum_shift_rootsOfUnity_pow {k : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ k) (z τ : ℂ)
    {t : ℕ} (ht : t < k) : ∑ l ∈ Finset.range k, (z + τ * ζ ^ l) ^ t = k * z ^ t := by
  have hgeom : ∀ s < t, ∑ l ∈ Finset.range k, (ζ ^ (t - s)) ^ l = 0 := by
    intro s hs
    have hne : ζ ^ (t - s) ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]
  simp_rw [add_pow]
  rw [Finset.sum_comm, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · simp
  · intro s hs
    have hs' := Finset.mem_range.mp hs
    calc ∑ l ∈ Finset.range k, z ^ s * (τ * ζ ^ l) ^ (t - s) * (t.choose s : ℂ)
        = z ^ s * τ ^ (t - s) * (t.choose s : ℂ) * ∑ l ∈ Finset.range k, (ζ ^ (t - s)) ^ l := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm l]
          ring
      _ = 0 := by rw [hgeom s hs', mul_zero]


/-- Norm bound for the base points of one cell: after removing the `e` extra points `E`
(of norm `≤ 1`), the prescribed power sums divided by `k` are bounded as in
`exists_multiset_psum`. -/
private lemma unit_base_norm {m m' k e N : ℕ} {K' ρ₀ : ℝ} (hK'0 : 0 ≤ K') (hρ₀ : ρ₀ = 2 * K' + 1)
    (hm'1 : 1 ≤ m') (hk : m' ≤ k) (he : e < m') (hNk : m' * k + e = N) (q : ℕ → ℂ)
    (hq : ∀ t, 1 ≤ t → t < m → ‖q t‖ ≤ K' * N) (E : Finset ℂ) (hEcard : E.card = e)
    (hEnorm : ∀ x ∈ E, ‖x‖ ≤ 1) (j : ℕ) :
    ‖(if 1 ≤ j ∧ j < m then (q j - ∑ x ∈ E, x ^ j) / k else 0 : ℂ)‖ ≤ m' * ρ₀ ^ j := by
  have hρ₀1 : 1 ≤ ρ₀ := by linarith
  have hm'R : (1 : ℝ) ≤ m' := by exact_mod_cast hm'1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hm'1.trans hk
  have hNkR : (N : ℝ) ≤ 2 * m' * k := by
    have h1 : e ≤ m' * k := (he.le.trans hk).trans (Nat.le_mul_of_pos_left k hm'1)
    have h2 : N ≤ 2 * m' * k := by rw [← hNk, mul_assoc]; linarith
    exact_mod_cast h2
  have heR : (e : ℝ) ≤ k := by exact_mod_cast (he.le.trans hk)
  by_cases hj : 1 ≤ j ∧ j < m
  · simp only [hj, and_self, ↓reduceIte]
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hkR]
    have hsE : ‖∑ x ∈ E, x ^ j‖ ≤ e := by
      calc ‖∑ x ∈ E, x ^ j‖ ≤ ∑ x ∈ E, ‖x ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ _x ∈ E, (1 : ℝ) := Finset.sum_le_sum fun x hx ↦ by
            rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hEnorm x hx)
        _ = e := by simp [hEcard]
    have hqj : ‖q j‖ ≤ K' * N := hq j hj.1 hj.2
    have h1 : ‖q j - ∑ x ∈ E, x ^ j‖ ≤ K' * N + e :=
      (norm_sub_le _ _).trans (add_le_add hqj hsE)
    have hρj : ρ₀ ≤ ρ₀ ^ j := le_self_pow₀ hρ₀1 (by omega)
    have h2 : K' * N + e ≤ m' * ρ₀ * k := by
      have : K' * N ≤ K' * (2 * m' * k) := mul_le_mul_of_nonneg_left hNkR hK'0
      have : (e : ℝ) ≤ m' * k := heR.trans (le_mul_of_one_le_left hkR.le hm'R)
      rw [hρ₀]
      linarith
    have h3 : m' * ρ₀ * k ≤ m' * ρ₀ ^ j * k := by gcongr
    linarith
  · simp only [hj, ↓reduceIte, norm_zero]
    positivity

/-- Turn the multiset of `exists_multiset_psum` into a family indexed by `Fin m'`. -/
private lemma unit_fin_family {m m' : ℕ} (hmm' : m ≤ m') (p : ℕ → ℂ) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hpb : ∀ j, ‖p j‖ ≤ m' * ρ₀ ^ j) :
    ∃ w : Fin m' → ℂ, (∀ i, ‖w i‖ ≤ 2 * m' * ρ₀) ∧
      ∀ t, 1 ≤ t → t < m → ∑ i, w i ^ t = p t := by
  obtain ⟨W, hWcard, hWpsum, hWnorm⟩ := exists_multiset_psum m' p ρ₀ hρ₀ hpb
  set wl := W.toList with hwl
  have hwllen : wl.length = m' := by rw [hwl, Multiset.length_toList, hWcard]
  set w0 : Fin wl.length → ℂ := fun i ↦ wl[i.val] with hw
  refine ⟨fun i ↦ w0 (Fin.cast hwllen.symm i), fun i ↦ ?_, fun t ht1 ht2 ↦ ?_⟩
  · exact hWnorm _ (by rw [← Multiset.mem_toList]; exact List.getElem_mem _)
  · have := hWpsum t ht1 (by omega)
    rw [← this]
    refine (Fin.sum_congr' (fun j : Fin wl.length ↦ w0 j ^ t) hwllen.symm).trans ?_
    rw [hw, Fin.sum_univ_fun_getElem wl (· ^ t)]
    conv_rhs => rw [← Multiset.coe_toList W]
    rfl

/-- The sum over a circle of `k` equally spaced points (a sub-lattice of the `k S`-th roots of
unity, shifted by `s`) of the `t`-th powers, `t < k`, is `k` times the `t`-th power of the
centre. -/
private lemma unit_circle_psum {k S s : ℕ} (hk0 : 0 < k) (hS : 0 < S) (w τ : ℂ) {t : ℕ}
    (ht : t < k) :
    ∑ l : Fin k, (w + τ * rootPt (k * S) (s + S * (l : ℕ))) ^ t = k * w ^ t := by
  have hζ := Complex.isPrimitiveRoot_exp k hk0.ne'
  have e1 : ∀ l : ℕ, w + τ * rootPt (k * S) (s + S * l) =
      w + (τ * rootPt (k * S) s) * Complex.exp (2 * Real.pi * Complex.I / k) ^ l := by
    intro l
    rw [rootPt_add_mul hk0.ne' hS.ne']
    ring
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ (w + τ * rootPt (k * S) (s + S * l)) ^ t) k]
  simp_rw [e1]
  exact sum_shift_rootsOfUnity_pow hζ _ _ ht

/-- Points on different concentric circles (radii `2 + 3 D (i + 1)` around centres of norm
`≤ D`) are `D`-separated. -/
private lemma unit_circle_sep_of_ne {M k : ℕ} {D : ℝ} (hD : 0 < D) (w : Fin M → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ D) (Q : Fin M × Fin k → ℂ)
    (hQw : ∀ il, ‖Q il - w il.1‖ = 2 + 3 * D * ((il.1 : ℕ) + 1)) {il il' : Fin M × Fin k}
    (hi : il.1 ≠ il'.1) : D ≤ dist (Q il) (Q il') := by
  have hQnorm : ∀ il : Fin M × Fin k, 2 + 3 * D * ((il.1 : ℕ) + 1) - D ≤ ‖Q il‖ ∧
      ‖Q il‖ ≤ 2 + 3 * D * ((il.1 : ℕ) + 1) + D := by
    intro il
    have h1 := hQw il
    have h2 := hw il.1
    have h3 := norm_sub_le (Q il) (w il.1)
    have h4 := norm_le_insert' (Q il) (w il.1)
    constructor <;> linarith
  have hτd : 3 * D ≤ |(2 + 3 * D * ((il.1 : ℕ) + 1)) - (2 + 3 * D * ((il'.1 : ℕ) + 1))| := by
    have : ((il.1 : ℕ) : ℝ) ≠ ((il'.1 : ℕ) : ℝ) := by
      intro h; apply hi; exact Fin.ext (by exact_mod_cast h)
    have h1 : (1 : ℝ) ≤ |((il.1 : ℕ) : ℝ) - ((il'.1 : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne this with h | h
      · have : ((il.1 : ℕ) : ℝ) + 1 ≤ ((il'.1 : ℕ) : ℝ) := by
          have h' : (il.1 : ℕ) < (il'.1 : ℕ) := by exact_mod_cast h
          exact_mod_cast h'
        rw [abs_of_neg (by linarith)]; linarith
      · have : ((il'.1 : ℕ) : ℝ) + 1 ≤ ((il.1 : ℕ) : ℝ) := by
          have h' : (il'.1 : ℕ) < (il.1 : ℕ) := by exact_mod_cast h
          exact_mod_cast h'
        rw [abs_of_pos (by linarith)]; linarith
    have e : 2 + 3 * D * (((il.1 : ℕ) : ℝ) + 1) - (2 + 3 * D * (((il'.1 : ℕ) : ℝ) + 1)) =
        3 * D * (((il.1 : ℕ) : ℝ) - ((il'.1 : ℕ) : ℝ)) := by ring
    rw [e, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 3 * D)]
    nlinarith
  have h1 := hQnorm il
  have h2 := hQnorm il'
  have h3 := abs_norm_sub_norm_le (Q il) (Q il')
  rw [dist_eq_norm]
  have h4 : D ≤ |‖Q il‖ - ‖Q il'‖| := by
    rcases le_total (2 + 3 * D * ((il.1 : ℕ) + 1)) (2 + 3 * D * ((il'.1 : ℕ) + 1)) with h | h
    · rw [abs_of_nonpos (by linarith)] at hτd
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)] at hτd
      rw [abs_of_nonneg (by linarith)]; linarith
  linarith

/-- Concentric circles around the points `w i`: for each `i` a set of `k` equally spaced points on
the circle of radius `2 + 3 D (i + 1)` around `w i`, rotated so as to avoid the finite set `F`;
the union of all circles is `c₀`-separated, far from the origin, and has the power sums
`k Σ w i ^ t` for `t < k`. -/
private lemma unit_circles {M k S₂ : ℕ} {D c₀ : ℝ} (hD2 : 2 ≤ D) (hk0 : 0 < k) (hS₂ : 0 < S₂)
    (hc₀0 : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hc₀ : c₀ ≤ 4 / ((k * S₂ : ℕ) : ℝ)) (w : Fin M → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ D) (F : Finset ℂ) (hF : F.card < S₂) :
    ∃ Zc : Finset ℂ, Zc.card = M * k ∧
      (∀ x ∈ Zc, 2 + 2 * D ≤ ‖x‖ ∧ ‖x‖ ≤ 2 + 3 * D * M + D) ∧
      (∀ t, 1 ≤ t → t < k → ∑ x ∈ Zc, x ^ t = k * ∑ i, w i ^ t) ∧
      (∀ x ∈ Zc, ∀ x' ∈ Zc, x ≠ x' → c₀ ≤ dist x x') ∧
      ∀ x ∈ Zc, ∀ f ∈ F, c₀ ≤ dist x f := by
  classical
  set n := k * S₂ with hn
  set τ : Fin M → ℝ := fun i ↦ 2 + 3 * D * (i.val + 1) with hτ
  have hτ2 : ∀ i, 2 + 3 * D ≤ τ i := fun i ↦ by
    rw [hτ]
    have h1 : (1 : ℝ) ≤ i.val + 1 := by have := Nat.cast_nonneg (α := ℝ) i.val; linarith
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 3 * D)
    linarith
  have hτm : ∀ i, τ i ≤ 2 + 3 * D * M := fun i ↦ by
    rw [hτ]
    have : (i.val : ℝ) + 1 ≤ M := by
      have : i.val + 1 ≤ M := by have := i.isLt; omega
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 3 * D)
    linarith
  set y : Fin M → ℕ → ℂ := fun i j ↦ w i + τ i * rootPt n j with hy
  have hydiff : ∀ i j j', y i j - y i j' = (τ i : ℂ) * (rootPt n j - rootPt n j') := by
    intro i j j'; rw [hy]; ring
  have hysep : ∀ i, ∀ j < n, ∀ j' < n, j ≠ j' → 2 * c₀ ≤ dist (y i j) (y i j') := by
    intro i j hj j' hj' hne
    have h1 := four_div_le_norm_rootPt_sub hj hj' hne
    rw [dist_eq_norm, hydiff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [hτ2 i])]
    calc 2 * c₀ ≤ 2 * (4 / n) := by linarith
      _ ≤ τ i * (4 / n) := by gcongr; linarith [hτ2 i]
      _ ≤ τ i * ‖rootPt n j - rootPt n j'‖ := by gcongr
  have hrot := fun i ↦ exists_good_rotation (y := y i) (k := k) (S := S₂) (c₀ := c₀) (hysep i) F hF
  choose s hs hsgood using hrot
  set Q : Fin M × Fin k → ℂ := fun il ↦ y il.1 (s il.1 + S₂ * il.2) with hQ
  have hQw : ∀ il : Fin M × Fin k, ‖Q il - w il.1‖ = τ il.1 := by
    intro il
    simp only [hQ, hy, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_rootPt, mul_one]
    exact abs_of_pos (by linarith [hτ2 il.1])
  have hQnorm : ∀ il : Fin M × Fin k, τ il.1 - D ≤ ‖Q il‖ ∧ ‖Q il‖ ≤ τ il.1 + D := by
    intro il
    have h1 := hQw il
    have h2 := hw il.1
    have h3 := norm_sub_le (Q il) (w il.1)
    have h4 := norm_le_insert' (Q il) (w il.1)
    constructor <;> linarith
  have hjlt : ∀ (i : Fin M) (l : Fin k), s i + S₂ * l.val < n := by
    intro i l
    have := hs i
    have := l.isLt
    calc s i + S₂ * l.val < S₂ + S₂ * l.val := by omega
      _ = S₂ * (l.val + 1) := by ring
      _ ≤ S₂ * k := Nat.mul_le_mul_left _ this
      _ = n := by rw [hn]; ring
  have hQsep : ∀ il il' : Fin M × Fin k, il ≠ il' → c₀ ≤ dist (Q il) (Q il') := by
    intro il il' hne
    by_cases hi : il.1 = il'.1
    · have hl : il.2 ≠ il'.2 := fun h ↦ hne (Prod.ext hi h)
      have hjne : s il.1 + S₂ * il.2.val ≠ s il.1 + S₂ * il'.2.val := by
        intro h
        apply hl
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left hS₂ (by omega))
      have := hysep il.1 _ (hjlt il.1 il.2) _ (hjlt il.1 il'.2) hjne
      simp only [hQ]
      rw [← hi]
      linarith
    · have := unit_circle_sep_of_ne (by linarith) w hw Q (fun il ↦ hQw il) hi
      linarith
  have hQinj : Function.Injective Q := fun il il' h ↦ by
    by_contra hne
    have := hQsep il il' hne
    rw [h, dist_self] at this
    linarith
  refine ⟨Finset.univ.image Q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hQinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  · intro x hx
    obtain ⟨il, -, rfl⟩ := Finset.mem_image.1 hx
    constructor
    · linarith [(hQnorm il).1, hτ2 il.1]
    · linarith [(hQnorm il).2, hτm il.1]
  · intro t _ ht2
    rw [Finset.sum_image fun a _ b _ h ↦ hQinj h, Fintype.sum_prod_type]
    have hcirc : ∀ i : Fin M, ∑ l : Fin k, Q (i, l) ^ t = k * w i ^ t := fun i ↦
      unit_circle_psum (s := s i) hk0 hS₂ (w i) (τ i) ht2
    simp_rw [hcirc]
    rw [← Finset.mul_sum]
  · intro x hx x' hx' hne
    obtain ⟨il, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨il', -, rfl⟩ := Finset.mem_image.1 hx'
    exact hQsep il il' fun h ↦ hne (congrArg Q h)
  · intro x hx f hf
    obtain ⟨il, -, rfl⟩ := Finset.mem_image.1 hx
    exact hsgood il.1 il.2.val il.2.isLt f hf

/-- Gluing the extra points `E` (inside the unit disc) with the far circles `Zc`. -/
private lemma unit_union {E Zc F : Finset ℂ} {B c₀ : ℝ} (hc₀ : c₀ ≤ 1)
    (hEn : ∀ x ∈ E, ‖x‖ ≤ 1) (hEsep : ∀ x ∈ E, ∀ x' ∈ E, x ≠ x' → c₀ ≤ dist x x')
    (hEF : ∀ x ∈ E, ∀ f ∈ F, c₀ ≤ dist x f) (hZn : ∀ x ∈ Zc, 2 ≤ ‖x‖ ∧ ‖x‖ ≤ B)
    (hB1 : 1 ≤ B) (hZsep : ∀ x ∈ Zc, ∀ x' ∈ Zc, x ≠ x' → c₀ ≤ dist x x')
    (hZF : ∀ x ∈ Zc, ∀ f ∈ F, c₀ ≤ dist x f) :
    Disjoint E Zc ∧ (∀ x ∈ E ∪ Zc, ‖x‖ ≤ B) ∧
      (∀ x ∈ E ∪ Zc, ∀ x' ∈ E ∪ Zc, x ≠ x' → c₀ ≤ dist x x') ∧
      ∀ x ∈ E ∪ Zc, ∀ f ∈ F, c₀ ≤ dist x f := by
  have hcross : ∀ x ∈ E, ∀ z ∈ Zc, c₀ ≤ dist x z ∧ c₀ ≤ dist z x := by
    intro x hx z hz
    have h3 := norm_sub_norm_le z x
    have h1 := hEn x hx
    have h2 := (hZn z hz).1
    have : ‖z‖ - ‖x‖ ≤ dist z x := by rw [dist_eq_norm]; exact h3
    exact ⟨by rw [dist_comm]; linarith, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hxZ
    linarith [hEn x hx, (hZn x hxZ).1]
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · linarith [hEn x hx]
    · exact (hZn x hx).2
  · intro x hx x' hx' hne
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hx' with hx' | hx'
    · exact hEsep x hx x' hx' hne
    · exact (hcross x hx x' hx').1
    · exact (hcross x' hx' x hx).2
    · exact hZsep x hx x' hx' hne
  · intro x hx f hf
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hEF x hx f hf
    · exact hZF x hx f hf

/-- The one-cell construction at the unit scale (`c = 0`, `r = 1`). -/
private theorem exists_separated_psum_unit (m : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ K : ℝ, ∃ B : ℝ, 1 ≤ B ∧ ∀ P N₁ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
      ∀ (N : ℕ) (q : ℕ → ℂ), N₀ ≤ N → N ≤ N₁ →
        (∀ t, 1 ≤ t → t < m → ‖q t‖ ≤ K * N) → ∀ F : Finset ℂ, F.card ≤ P →
        ∃ Z : Finset ℂ, Z.card = N ∧ (∀ w ∈ Z, ‖w‖ ≤ B) ∧
          (∀ t, 1 ≤ t → t < m → ∑ w ∈ Z, w ^ t = q t) ∧
          (∀ w ∈ Z, ∀ w' ∈ Z, w ≠ w' → c₀ ≤ dist w w') ∧
          ∀ w ∈ Z, ∀ f ∈ F, c₀ ≤ dist w f := by
  classical
  set m' := max m 1
  have hm'1 : 1 ≤ m' := le_max_right _ _
  have hmm' : m ≤ m' := le_max_left _ _
  refine ⟨m' ^ 2, Nat.one_le_pow _ _ hm'1, fun K ↦ ?_⟩
  set K' := max K 0
  have hK'0 : 0 ≤ K' := le_max_right _ _
  set ρ₀ : ℝ := 2 * K' + 1
  have hρ₀1 : 1 ≤ ρ₀ := by linarith
  have hm'R : (1 : ℝ) ≤ m' := by exact_mod_cast hm'1
  set D : ℝ := 2 * m' * ρ₀ with hD
  have hD2 : 2 ≤ D := by
    have := mul_le_mul hm'R hρ₀1 zero_le_one (by linarith)
    rw [hD]; linarith
  set B : ℝ := 2 + 3 * D * m' + D with hB
  have hB1 : 1 ≤ B := by
    have : 0 ≤ 3 * D * m' := by positivity
    rw [hB]; linarith
  refine ⟨B, hB1, fun P N₁ ↦ ?_⟩
  set S₁ := P + m'
  set S₂ := P + 1
  have hS₁pos : 0 < S₁ := by omega
  have hS₂pos : 0 < S₂ := by omega
  have hS₂0 : (0 : ℝ) < S₂ := by exact_mod_cast hS₂pos
  have hS₁1 : (1 : ℝ) ≤ S₁ := by exact_mod_cast hS₁pos
  set c₀ : ℝ := min (1 / (4 * S₁)) (4 / ((N₁ + 1) * S₂))
  have hc₀0 : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hc₀1 : c₀ ≤ 1 / (4 * S₁) := min_le_left _ _
  have hc₀2 : c₀ ≤ 4 / ((N₁ + 1) * S₂) := min_le_right _ _
  have hc₀le : c₀ ≤ 1 / 4 := hc₀1.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith)
  refine ⟨c₀, hc₀0, by linarith, fun N q hN₀ hN₁ hq F hF ↦ ?_⟩
  -- decomposition `N = m' k + e`
  have hm'0 : 0 < m' := hm'1
  set k := N / m' with hkdef
  set e := N % m' with hedef
  have hk : m' ≤ k := (Nat.le_div_iff_mul_le hm'0).2 (by simpa [sq] using hN₀)
  have hk0 : 0 < k := hm'0.trans_le hk
  have hNk : m' * k + e = N := Nat.div_add_mod N m'
  have he : e < m' := Nat.mod_lt _ hm'0
  have hkN₁ : k ≤ N₁ := (Nat.div_le_self N m').trans hN₁
  -- extra points
  obtain ⟨E, hEcard, hEnorm, hEsep, hEF⟩ := exists_extra_points (S := S₁) (P := P) (e := e)
    (c₀ := c₀) (by omega) (by omega) (by
      rw [le_div_iff₀ (by positivity)] at hc₀1; linarith) F hF
  -- base points
  set p : ℕ → ℂ := fun j ↦ if 1 ≤ j ∧ j < m then (q j - ∑ x ∈ E, x ^ j) / k else 0 with hp
  have hpb : ∀ j, ‖p j‖ ≤ m' * ρ₀ ^ j := unit_base_norm hK'0 rfl hm'1 hk he hNk q
    (fun t h1 h2 ↦ (hq t h1 h2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))) E hEcard hEnorm
  obtain ⟨w, hwn, hwpsum⟩ := unit_fin_family hmm' p (by linarith : (0 : ℝ) ≤ ρ₀) hpb
  have hwD : ∀ i, ‖w i‖ ≤ D := fun i ↦ by rw [hD]; exact hwn i
  have hc₀n : c₀ ≤ 4 / ((k * S₂ : ℕ) : ℝ) := by
    refine hc₀2.trans ?_
    have hkpos : (0 : ℝ) < ((k * S₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk0 hS₂pos
    apply div_le_div_of_nonneg_left (by norm_num) hkpos
    push_cast
    have : (k : ℝ) ≤ N₁ + 1 := by exact_mod_cast hkN₁.trans (Nat.le_succ _)
    exact mul_le_mul_of_nonneg_right this hS₂0.le
  obtain ⟨Zc, hZcard, hZn, hZpsum, hZsep, hZF⟩ :=
    unit_circles hD2 hk0 hS₂pos hc₀0 (by linarith) hc₀n w hwD F (by omega)
  have hEsep' : ∀ x ∈ E, ∀ x' ∈ E, x ≠ x' → c₀ ≤ dist x x' := fun x hx x' hx' hne ↦ by
    have h4 : c₀ ≤ 1 / (2 * S₁) := hc₀1.trans (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
    exact h4.trans (hEsep x hx x' hx' hne)
  obtain ⟨hdisj, hnorm, hsep, hFZ⟩ := unit_union (B := B) (by linarith) hEnorm hEsep' hEF
    (fun x hx ↦ ⟨by linarith [(hZn x hx).1], (hZn x hx).2⟩) hB1 hZsep hZF
  refine ⟨E ∪ Zc, ?_, hnorm, fun t ht1 ht2 ↦ ?_, hsep, hFZ⟩
  · rw [Finset.card_union_of_disjoint hdisj, hZcard, hEcard]
    omega
  · rw [Finset.sum_union hdisj, hZpsum t ht1 (by omega), hwpsum t ht1 ht2, hp]
    simp only [ht1, ht2, and_self, ↓reduceIte]
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
    field_simp
    ring

/-- **One cell.**  Given `m` there is `N₀` (`= max m 1 ^ 2`), and given moreover `K` there is
`B`, such that for every bound `P` on the number of forbidden points and every bound `N₁` on the
number of points there is `c₀ > 0` with: for every centre `c`, scale `r > 0`, number of points
`N₀ ≤ N ≤ N₁`, centred power sums `q t` (`1 ≤ t < m`) with `‖q t‖ ≤ K N r^t`, and every finite
set `F` of at most `P` forbidden points, there are `N` distinct points `Z ⊆ D̄(c, B r)` with
`Σ_{w ∈ Z} (w - c)^t = q t` for `1 ≤ t < m`, pairwise at distance `≥ c₀ r` and at distance
`≥ c₀ r` from `F`.  (The order of the quantifiers matters: `N₀` depends only on `m` and `B` only
on `m, K`; this is what makes the greedy construction of `lemma15` possible.) -/
theorem exists_separated_psum (m : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ K : ℝ, ∃ B : ℝ, 1 ≤ B ∧ ∀ P N₁ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
      ∀ (c : ℂ) (r : ℝ), 0 < r → ∀ (N : ℕ) (q : ℕ → ℂ), N₀ ≤ N → N ≤ N₁ →
        (∀ t, 1 ≤ t → t < m → ‖q t‖ ≤ K * N * r ^ t) → ∀ F : Finset ℂ, F.card ≤ P →
        ∃ Z : Finset ℂ, Z.card = N ∧ (∀ w ∈ Z, dist w c ≤ B * r) ∧
          (∀ t, 1 ≤ t → t < m → ∑ w ∈ Z, (w - c) ^ t = q t) ∧
          (∀ w ∈ Z, ∀ w' ∈ Z, w ≠ w' → c₀ * r ≤ dist w w') ∧
          ∀ w ∈ Z, ∀ f ∈ F, c₀ * r ≤ dist w f := by
  classical
  obtain ⟨N₀, hN₀, hK⟩ := exists_separated_psum_unit m
  refine ⟨N₀, hN₀, fun K ↦ ?_⟩
  obtain ⟨B, hB, hP⟩ := hK K
  refine ⟨B, hB, fun P N₁ ↦ ?_⟩
  obtain ⟨c₀, hc₀, hc₀1, h⟩ := hP P N₁
  refine ⟨c₀, hc₀, hc₀1, fun c r hr N q hN₀' hN₁ hq F hF ↦ ?_⟩
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set φ : ℂ → ℂ := fun w ↦ c + r * w with hφ
  set ψ : ℂ → ℂ := fun f ↦ (f - c) / r with hψ
  have hφψ : ∀ f, φ (ψ f) = f := fun f ↦ by simp only [hφ, hψ]; field_simp; ring
  have hdist : ∀ a b, dist (φ a) (φ b) = r * dist a b := by
    intro a b
    rw [dist_eq_norm, dist_eq_norm]
    have : φ a - φ b = (r : ℂ) * (a - b) := by simp only [hφ]; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hφinj : Function.Injective φ := fun a b hab ↦ by
    have := hdist a b
    rw [hab, dist_self] at this
    exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := a) (y := b)])
  obtain ⟨Z, hZcard, hZnorm, hZpsum, hZsep, hZF⟩ := h N (fun t ↦ q t / (r : ℂ) ^ t) hN₀' hN₁
    (fun t ht1 ht2 ↦ by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
        div_le_iff₀ (by positivity)]
      exact hq t ht1 ht2) (F.image ψ) (Finset.card_image_le.trans hF)
  refine ⟨Z.image φ, by rw [Finset.card_image_of_injective _ hφinj, hZcard], ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    rw [dist_eq_norm]
    have : φ v - c = (r : ℂ) * v := by simp only [hφ]; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_comm]
    exact mul_le_mul_of_nonneg_right (hZnorm v hv) hr.le
  · intro t ht1 ht2
    rw [Finset.sum_image fun a _ b _ hab ↦ hφinj hab]
    have : ∀ v, (φ v - c) ^ t = (r : ℂ) ^ t * v ^ t := fun v ↦ by
      simp only [hφ, add_sub_cancel_left, mul_pow]
    simp_rw [this]
    rw [← Finset.mul_sum, hZpsum t ht1 ht2]
    field_simp
  · intro w hw w' hw' hne
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hw'
    rw [hdist, mul_comm]
    exact mul_le_mul_of_nonneg_left (hZsep v hv v' hv' fun h ↦ hne (by rw [h])) hr.le
  · intro w hw f hf
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    rw [← hφψ f, hdist, mul_comm]
    exact mul_le_mul_of_nonneg_left (hZF v hv (ψ f) (Finset.mem_image_of_mem ψ hf)) hr.le

/-- Moment bound for the centred data of one cell of `lemma15`. -/
private lemma lemma15_qk_bound {α : Measure ℂ} [IsFiniteMeasure α] {c : ℂ} {r A' K' : ℝ}
    {Λ' : Finset ℂ} {N m t : ℕ} (hA'0 : 0 ≤ A') (hr : 0 < r)
    (hsupp' : α (closedBall c (A' * r))ᶜ = 0) (hreal : α.real univ = N + Λ'.card)
    (hΛA' : ∀ w ∈ Λ', dist w c ≤ A' * r) (hΛK : (Λ'.card : ℝ) ≤ K' * N) (ht : t < m) :
    ‖∫ ζ, (ζ - c) ^ t ∂α - ∑ w ∈ Λ', (w - c) ^ t‖ ≤ (1 + 2 * K') * max 1 A' ^ m * N * r ^ t := by
  have h1 := norm_integral_pow_sub_le hsupp' t
  rw [hreal] at h1
  have h2 : ‖∑ w ∈ Λ', (w - c) ^ t‖ ≤ Λ'.card * (A' * r) ^ t := by
    calc ‖∑ w ∈ Λ', (w - c) ^ t‖ ≤ ∑ w ∈ Λ', ‖(w - c) ^ t‖ := norm_sum_le _ _
      _ ≤ ∑ _w ∈ Λ', (A' * r) ^ t := Finset.sum_le_sum fun w hw ↦ by
          rw [norm_pow, ← dist_eq_norm]; gcongr; exact hΛA' w hw
      _ = Λ'.card * (A' * r) ^ t := by rw [Finset.sum_const, nsmul_eq_mul]
  have h4 : A' ^ t ≤ max 1 A' ^ m := by
    calc A' ^ t ≤ max 1 A' ^ t := by gcongr; exact le_max_right _ _
      _ ≤ max 1 A' ^ m := pow_le_pow_right₀ (le_max_left _ _) ht.le
  calc ‖∫ ζ, (ζ - c) ^ t ∂α - ∑ w ∈ Λ', (w - c) ^ t‖
      ≤ ‖∫ ζ, (ζ - c) ^ t ∂α‖ + ‖∑ w ∈ Λ', (w - c) ^ t‖ := norm_sub_le _ _
    _ ≤ (A' * r) ^ t * (N + Λ'.card) + Λ'.card * (A' * r) ^ t := add_le_add h1 h2
    _ = A' ^ t * r ^ t * (N + 2 * Λ'.card) := by ring
    _ ≤ max 1 A' ^ m * r ^ t * (N + 2 * (K' * N)) := by gcongr
    _ = (1 + 2 * K') * max 1 A' ^ m * N * r ^ t := by ring

/-- Fallback of the one-cell oracle when the forbidden set is too large: any `N` points in the
disc. -/
private lemma lemma15_fallback {c : ℂ} {r B : ℝ} {N : ℕ} (hr : 0 < r) (hB1 : 1 ≤ B) (hN : 0 < N) :
    ∃ Zk : Finset ℂ, Zk.card = N ∧ ∀ w ∈ Zk, dist w c ≤ B * r := by
  have hNk : (0 : ℝ) < N := by exact_mod_cast hN
  set g : ℕ → ℂ := fun i ↦ c + ((r * i / N : ℝ) : ℂ) with hg
  have hginj : Function.Injective g := fun i j h ↦ by
    simp only [hg, add_right_inj, Complex.ofReal_inj] at h
    rw [div_left_inj₀ hNk.ne', mul_right_inj' hr.ne'] at h
    exact_mod_cast h
  refine ⟨(Finset.range N).image g, by rw [Finset.card_image_of_injective _ hginj,
    Finset.card_range], fun w hw ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
  rw [Finset.mem_range] at hi
  have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi.le
  rw [hg, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (mul_nonneg hr.le (Nat.cast_nonneg _)) hNk.le)]
  calc r * i / N ≤ r * N / N := by gcongr
    _ = 1 * r := by field_simp
    _ ≤ B * r := mul_le_mul_of_nonneg_right hB1 hr.le

/-- Recursive construction: if `G k Z` only depends on `Z j` for `j < k`, there is a fixed point
`Z k = G k Z`. -/
private lemma lemma15_recursion (G : ℕ → (ℕ → Finset ℂ) → Finset ℂ)
    (hG : ∀ k Z Z', (∀ j < k, Z j = Z' j) → G k Z = G k Z') :
    ∃ Z : ℕ → Finset ℂ, ∀ k, Z k = G k Z := by
  obtain ⟨acc, -, haccS⟩ : ∃ acc : ℕ → ℕ → Finset ℂ, acc 0 = (fun _ ↦ ∅) ∧
      ∀ k, acc (k + 1) = Function.update (acc k) k (G k (acc k)) :=
    ⟨fun n ↦ Nat.rec (motive := fun _ ↦ ℕ → Finset ℂ) (fun _ ↦ ∅)
      (fun k a ↦ Function.update a k (G k a)) n, rfl, fun _ ↦ rfl⟩
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℕ → Finset ℂ, ∀ k, Z k = G k (acc k) := ⟨_, fun _ ↦ rfl⟩
  have hacc : ∀ n j, j < n → acc n j = Z j := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      rw [haccS]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
      · rw [Function.update_of_ne h.ne, ih j h]
      · rw [h, Function.update_self, hZdef]
  exact ⟨Z, fun k ↦ by rw [hZdef]; exact hG k _ _ fun j hj ↦ hacc k j hj⟩

/-- The number of earlier cells whose points come within `(B + 1) ρ` of the centre `c k`. -/
private lemma lemma15_centre_count {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    {δ B Kc Cc sc : ℝ} (hKc1 : 1 ≤ Kc) (hB1 : 1 ≤ B)
    (hKc : ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ c ζ : ℂ,
      dist c ζ ≤ B * massRadius μ c → massRadius μ c ≤ Kc * massRadius μ ζ)
    (hcount : ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ Λ : Set ℂ,
      IsRhoSeparatedWith μ δ Λ → ∀ (z : ℂ) (r : ℝ), 1 ≤ r → ∀ S : Finset ℂ,
        (S : Set ℂ) ⊆ Λ ∩ closedBall z (r * massRadius μ z) → (S.card : ℝ) ≤ Cc * r ^ sc)
    {c : ℕ → ℂ} (hinj : Function.Injective c)
    (hsep : ∀ k l, k ≠ l → δ * max (massRadius μ (c k)) (massRadius μ (c l)) ≤ dist (c k) (c l))
    {Z : ℕ → Finset ℂ} (hZB : ∀ k, ∀ w ∈ Z k, dist w (c k) ≤ B * massRadius μ (c k)) (k : ℕ) :
    (((Finset.range k).filter fun j ↦
      ∃ w ∈ Z j, dist w (c k) ≤ (B + 1) * massRadius μ (c k)).card : ℝ) ≤
        Cc * (B * (Kc * (B + 2)) + B + 1) ^ sc := by
  set J := (Finset.range k).filter fun j ↦
    ∃ w ∈ Z j, dist w (c k) ≤ (B + 1) * massRadius μ (c k)
  have hL₂1 : 1 ≤ B * (Kc * (B + 2)) + B + 1 := by
    have : 0 ≤ B * (Kc * (B + 2)) := by positivity
    linarith
  have := hcount μ hμ (range c) (isRhoSeparatedWith_range hsep) (c k) _ hL₂1 (J.image c) (by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨-, w, hw, hwk⟩ := Finset.mem_filter.1 hj
    refine ⟨mem_range_self j, ?_⟩
    rw [mem_closedBall]
    have hwj := hZB j w hw
    have hρj : massRadius μ (c j) ≤ Kc * massRadius μ w :=
      hKc μ hμ (c j) w (by rw [dist_comm]; exact hwj)
    have hρw : massRadius μ w ≤ massRadius μ (c k) + dist w (c k) :=
      massRadius_le_add_dist μ w (c k)
    have hKc0 : 0 ≤ Kc := by linarith
    calc dist (c j) (c k) ≤ dist w (c j) + dist w (c k) := by
          rw [dist_comm w (c j)]; exact dist_triangle _ _ _
      _ ≤ B * massRadius μ (c j) + (B + 1) * massRadius μ (c k) := add_le_add hwj hwk
      _ ≤ B * (Kc * ((B + 2) * massRadius μ (c k))) + (B + 1) * massRadius μ (c k) := by
          gcongr
          refine hρj.trans (mul_le_mul_of_nonneg_left ?_ hKc0)
          linarith
      _ = (B * (Kc * (B + 2)) + B + 1) * massRadius μ (c k) := by ring)
  rwa [Finset.card_image_of_injective _ hinj] at this

/-- The greedy construction of `lemma15`: the cells are processed one after the other, each time
avoiding `Γ` and the points already placed near the cell. -/
private lemma lemma15_construct {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    {δ B c₀' Kc Cc sc : ℝ} {N₁ m Q PΓ : ℕ} (hδ : 0 < δ) (hB1 : 1 ≤ B) (hKc1 : 1 ≤ Kc)
    (hKc : ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ c ζ : ℂ,
      dist c ζ ≤ B * massRadius μ c → massRadius μ c ≤ Kc * massRadius μ ζ)
    (hcount : ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ Λ : Set ℂ,
      IsRhoSeparatedWith μ δ Λ → ∀ (z : ℂ) (r : ℝ), 1 ≤ r → ∀ S : Finset ℂ,
        (S : Set ℂ) ⊆ Λ ∩ closedBall z (r * massRadius μ z) → (S.card : ℝ) ≤ Cc * r ^ sc)
    (hQ : Cc * (B * (Kc * (B + 2)) + B + 1) ^ sc ≤ Q) (hPΓ : Cc * (B + 1) ^ sc ≤ PΓ)
    {c : ℕ → ℂ} {Γ : Set ℂ} {N : ℕ → ℕ} {q : ℕ → ℕ → ℂ}
    (hsep : ∀ k l, k ≠ l → δ * max (massRadius μ (c k)) (massRadius μ (c l)) ≤ dist (c k) (c l))
    (hΓ : IsRhoSeparatedWith μ δ Γ) (hN : ∀ k, N k ≤ N₁)
    (hex : ∀ (k : ℕ) (F : Finset ℂ), ∃ Zk : Finset ℂ, Zk.card = N k ∧
      (∀ w ∈ Zk, dist w (c k) ≤ B * massRadius μ (c k)) ∧ (F.card ≤ Q * N₁ + PΓ →
        (∀ t, 1 ≤ t → t < m → ∑ w ∈ Zk, (w - c k) ^ t = q k t) ∧
        (∀ w ∈ Zk, ∀ w' ∈ Zk, w ≠ w' → c₀' * massRadius μ (c k) ≤ dist w w') ∧
        ∀ w ∈ Zk, ∀ f ∈ F, c₀' * massRadius μ (c k) ≤ dist w f)) :
    ∃ Z : ℕ → Finset ℂ, (∀ k, (Z k).card = N k) ∧
      (∀ k, ∀ w ∈ Z k, dist w (c k) ≤ B * massRadius μ (c k)) ∧
      (∀ k t, 1 ≤ t → t < m → ∑ w ∈ Z k, (w - c k) ^ t = q k t) ∧
      (∀ k, ∀ w ∈ Z k, ∀ w' ∈ Z k, w ≠ w' → c₀' * massRadius μ (c k) ≤ dist w w') ∧
      ∀ k, ∀ w ∈ Z k, ∀ w', dist w' (c k) ≤ (B + 1) * massRadius μ (c k) →
        (w' ∈ Γ ∨ ∃ j < k, w' ∈ Z j) → c₀' * massRadius μ (c k) ≤ dist w w' := by
  classical
  choose Zf hZfcard hZfB hZf using hex
  have hfinΓ : ∀ k, (Γ ∩ closedBall (c k) ((B + 1) * massRadius μ (c k))).Finite := fun k ↦
    finite_inter_closedBall_of_separated hμ hδ hΓ _ _
  obtain ⟨ΓB, hΓB⟩ : ∃ ΓB : ℕ → Finset ℂ,
      ∀ k, (ΓB k : Set ℂ) = Γ ∩ closedBall (c k) ((B + 1) * massRadius μ (c k)) :=
    ⟨fun k ↦ (hfinΓ k).toFinset, fun k ↦ by simp⟩
  obtain ⟨Fk, hFk⟩ : ∃ Fk : ℕ → (ℕ → Finset ℂ) → Finset ℂ, ∀ k prev, Fk k prev =
      ΓB k ∪ (Finset.range k).biUnion fun j ↦
        (prev j).filter fun w ↦ dist w (c k) ≤ (B + 1) * massRadius μ (c k) :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨Z, hZ⟩ := lemma15_recursion (fun k Z ↦ Zf k (Fk k Z)) (fun k Z Z' h ↦ by
    have : Fk k Z = Fk k Z' := by
      rw [hFk, hFk]
      congr 1
      exact Finset.biUnion_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.1 hj)]
    simp only [this])
  have hZ' : ∀ k, Z k = Zf k (Fk k Z) := hZ
  have hZcard : ∀ k, (Z k).card = N k := fun k ↦ by rw [hZ']; exact hZfcard _ _
  have hZB : ∀ k, ∀ w ∈ Z k, dist w (c k) ≤ B * massRadius μ (c k) := fun k ↦ by
    rw [hZ']; exact hZfB _ _
  have hinj := injective_of_separated hμ.massRadius_pos hδ hsep
  have hFcard : ∀ k, (Fk k Z).card ≤ Q * N₁ + PΓ := by
    intro k
    rw [hFk]
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (ΓB k).card ≤ PΓ := by
      have := hcount μ hμ Γ hΓ (c k) (B + 1) (by linarith) (ΓB k) (by rw [hΓB])
      exact_mod_cast this.trans hPΓ
    set J := (Finset.range k).filter fun j ↦
      ∃ w ∈ Z j, dist w (c k) ≤ (B + 1) * massRadius μ (c k)
    have hJcard : J.card ≤ Q := by
      have := lemma15_centre_count hμ hKc1 hB1 hKc hcount hinj hsep hZB k
      exact_mod_cast this.trans hQ
    have h2 : ((Finset.range k).biUnion fun j ↦
        (Z j).filter fun w ↦ dist w (c k) ≤ (B + 1) * massRadius μ (c k)).card ≤ Q * N₁ := by
      refine Finset.card_biUnion_le.trans ?_
      rw [← Finset.sum_filter_of_ne
        (p := fun j ↦ ∃ w ∈ Z j, dist w (c k) ≤ (B + 1) * massRadius μ (c k))
        (fun j _ hj ↦ by
          obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hj)
          exact ⟨w, (Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2⟩)]
      calc ∑ j ∈ J, ((Z j).filter fun w ↦ dist w (c k) ≤ (B + 1) * massRadius μ (c k)).card
          ≤ ∑ _j ∈ J, N₁ := Finset.sum_le_sum fun j _ ↦
            (Finset.card_filter_le _ _).trans ((hZcard j).le.trans (hN j))
        _ = J.card * N₁ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Q * N₁ := Nat.mul_le_mul_right _ hJcard
    omega
  have hgood := fun k ↦ hZf k (Fk k Z) (hFcard k)
  have hmemF : ∀ k w', dist w' (c k) ≤ (B + 1) * massRadius μ (c k) →
      (w' ∈ Γ ∨ ∃ j < k, w' ∈ Z j) → w' ∈ Fk k Z := by
    intro k w' hd h
    rw [hFk, Finset.mem_union]
    rcases h with h | ⟨j, hj, hw'⟩
    · left
      rw [← Finset.mem_coe, hΓB]
      exact ⟨h, by rw [mem_closedBall]; exact hd⟩
    · right
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, Finset.mem_filter.2 ⟨hw', hd⟩⟩
  refine ⟨Z, hZcard, hZB, fun k ↦ ?_, fun k ↦ ?_, fun k w hw w' hd h ↦ ?_⟩
  · rw [hZ']; exact (hgood k).1
  · rw [hZ']; exact (hgood k).2.1
  · have hw' : w ∈ Zf k (Fk k Z) := by rw [← hZ' k]; exact hw
    exact (hgood k).2.2 w hw' w' (hmemF k w' hd h)

/-- Comparison of the scales: a point `w` of a cell, at distance `≥ c₀' ρ(x)` from `w'`, satisfies
the `c₀`-separation in the metric `ρ`. -/
private lemma lemma15_conv {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    {B c₀' c₀ : ℝ} (hB1 : 1 ≤ B) (hc₀'0 : 0 < c₀') (hc : c₀ ≤ c₀' / (1 + B + c₀'))
    {x w w' : ℂ} (h3 : dist w x ≤ B * massRadius μ x) (hd : c₀' * massRadius μ x ≤ dist w w') :
    c₀ * max (massRadius μ w) (massRadius μ w') ≤ dist w w' := by
  have h1 : massRadius μ w ≤ massRadius μ x + dist w x := massRadius_le_add_dist μ w x
  have h2 : massRadius μ w' ≤ massRadius μ w + dist w' w := massRadius_le_add_dist μ w' w
  rw [dist_comm w' w] at h2
  have hmax : max (massRadius μ w) (massRadius μ w') ≤ (1 + B) * massRadius μ x + dist w w' :=
    max_le (by nlinarith [dist_nonneg (x := w) (y := w')]) (by nlinarith)
  calc c₀ * max (massRadius μ w) (massRadius μ w')
      ≤ c₀' / (1 + B + c₀') * ((1 + B) * massRadius μ x + dist w w') := by
        gcongr
        exact (le_max_left _ _).trans' (hμ.massRadius_pos w).le
    _ ≤ dist w w' := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hd (by linarith : (0 : ℝ) ≤ 1 + B)
        nlinarith

/-- The cells `Z k` are pairwise disjoint, disjoint from `Γ`, and `Γ ∪ ⋃ Z k` is `c₀`-separated. -/
private lemma lemma15_assemble {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    {δ B c₀' c₀ : ℝ} (hB1 : 1 ≤ B) (hc₀'0 : 0 < c₀') (hc₀'1 : c₀' ≤ 1) (hcδ : c₀ ≤ δ)
    (hc : c₀ ≤ c₀' / (1 + B + c₀')) {c : ℕ → ℂ} {Γ : Set ℂ} {Z : ℕ → Finset ℂ}
    (hΓ : IsRhoSeparatedWith μ δ Γ)
    (hZB : ∀ k, ∀ w ∈ Z k, dist w (c k) ≤ B * massRadius μ (c k))
    (hsepZ : ∀ k, ∀ w ∈ Z k, ∀ w' ∈ Z k, w ≠ w' → c₀' * massRadius μ (c k) ≤ dist w w')
    (havoid : ∀ k, ∀ w ∈ Z k, ∀ w', dist w' (c k) ≤ (B + 1) * massRadius μ (c k) →
      (w' ∈ Γ ∨ ∃ j < k, w' ∈ Z j) → c₀' * massRadius μ (c k) ≤ dist w w') :
    Pairwise (Function.onFun Disjoint Z) ∧ (∀ k, Disjoint (Z k : Set ℂ) Γ) ∧
      IsRhoSeparatedWith μ c₀ (Γ ∪ ⋃ k, (Z k : Set ℂ)) := by
  have hr0 : ∀ k, 0 < massRadius μ (c k) := fun k ↦ hμ.massRadius_pos _
  have hnear : ∀ k, ∀ w ∈ Z k, ∀ w', dist w w' < c₀' * massRadius μ (c k) →
      dist w' (c k) ≤ (B + 1) * massRadius μ (c k) := by
    intro k w hw w' hd
    have := hZB k w hw
    have := dist_triangle w' w (c k)
    rw [dist_comm w' w] at this
    nlinarith [hr0 k]
  have hkey : ∀ k, ∀ w ∈ Z k, ∀ w', w' ≠ w → (w' ∈ Γ ∨ ∃ j ≤ k, w' ∈ Z j) →
      c₀' * massRadius μ (c k) ≤ dist w w' := by
    intro k w hw w' hne h
    by_contra hlt
    push Not at hlt
    have hd := hnear k w hw w' hlt
    rcases h with h | ⟨j, hj, hw'⟩
    · exact absurd (havoid k w hw w' hd (Or.inl h)) (not_le.2 hlt)
    · rcases hj.lt_or_eq with hj | rfl
      · exact absurd (havoid k w hw w' hd (Or.inr ⟨j, hj, hw'⟩)) (not_le.2 hlt)
      · exact absurd (hsepZ j w hw w' hw' hne.symm) (not_le.2 hlt)
  refine ⟨?_, ?_, ?_⟩
  · intro k l hkl
    rw [Function.onFun, Finset.disjoint_left]
    intro w hwk hwl
    rcases lt_or_gt_of_ne hkl with h | h
    · have := havoid l w hwl w (by linarith [hZB l w hwl, hr0 l]) (Or.inr ⟨k, h, hwk⟩)
      rw [dist_self] at this
      nlinarith [hr0 l]
    · have := havoid k w hwk w (by linarith [hZB k w hwk, hr0 k]) (Or.inr ⟨l, h, hwl⟩)
      rw [dist_self] at this
      nlinarith [hr0 k]
  · intro k
    rw [Set.disjoint_left]
    intro w hwk hwΓ
    have := havoid k w hwk w (by linarith [hZB k w hwk, hr0 k]) (Or.inl hwΓ)
    rw [dist_self] at this
    nlinarith [hr0 k]
  · intro a ha b hb hab
    have hmemZ : ∀ x, x ∈ ⋃ k, (Z k : Set ℂ) → ∃ k, x ∈ Z k := fun x hx ↦ by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      exact ⟨k, hk⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact (mul_le_mul_of_nonneg_right hcδ
        (le_max_of_le_left (hμ.massRadius_pos a).le)).trans (hΓ a ha b hb hab)
    · obtain ⟨k, hk⟩ := hmemZ b hb
      rw [max_comm, dist_comm]
      exact lemma15_conv hμ hB1 hc₀'0 hc (hZB k b hk) (hkey k b hk a hab (Or.inl ha))
    · obtain ⟨k, hk⟩ := hmemZ a ha
      exact lemma15_conv hμ hB1 hc₀'0 hc (hZB k a hk) (hkey k a hk b (Ne.symm hab) (Or.inl hb))
    · obtain ⟨k, hk⟩ := hmemZ a ha
      obtain ⟨l, hl⟩ := hmemZ b hb
      rcases le_total l k with h | h
      · exact lemma15_conv hμ hB1 hc₀'0 hc (hZB k a hk)
          (hkey k a hk b (Ne.symm hab) (Or.inr ⟨l, h, hl⟩))
      · rw [max_comm, dist_comm]
        exact lemma15_conv hμ hB1 hc₀'0 hc (hZB l b hl) (hkey l b hl a hab (Or.inr ⟨k, h, hk⟩))

/-- **Lemma 15** (p. 876), signed and avoiding form.  Fix `m`.  There is `N₀ = N₀(m)`; given the
support radius `A` and the constant `K` there is `B = B(m, A, K)`; given moreover the separation
`δ` (of the centres and of `Γ`) and a bound `N₁` for the number of points per cell there is
`c₀ > 0`, such that: for cells with centres `c k`, measures `α k` carried by `D̄(c k, A ρ(c k))`,
prescribed atoms `Λ' k` in the same discs (in the applications `Λ' k ⊆ Γ`), and numbers of new
points `N k ∈ [N₀, N₁]` with `α k (ℂ) = N k + #Λ' k` and `#Λ' k ≤ K N k`, there are finite sets
`Z k` of `N k` points in `D̄(c k, B ρ(c k))` such that `α_k - Σ_{Λ' k} δ` and `Σ_{Z k} δ` have the
same moments of order `< m`, the `Z k` are pairwise disjoint and disjoint from `Γ`, and
`Γ ∪ ⋃_k Z k` is `c₀`-separated. -/
theorem lemma15 (Cd : ℝ≥0) (m : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ A K : ℝ, ∃ B : ℝ, 0 < B ∧ ∀ (δ : ℝ) (N₁ : ℕ), 0 < δ →
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (c : ℕ → ℂ) (α : ℕ → Measure ℂ) (Λ' : ℕ → Finset ℂ) (N : ℕ → ℕ) (Γ : Set ℂ),
        (∀ k l, k ≠ l → δ * max (massRadius μ (c k)) (massRadius μ (c l)) ≤ dist (c k) (c l)) →
        (∀ k, α k (closedBall (c k) (A * massRadius μ (c k)))ᶜ = 0) →
        (∀ k, α k univ = ((N k + (Λ' k).card : ℕ) : ℝ≥0∞)) →
        (∀ k, N₀ ≤ N k ∧ N k ≤ N₁) → (∀ k, ((Λ' k).card : ℝ) ≤ K * N k) →
        (∀ k, ∀ w ∈ Λ' k, dist w (c k) ≤ A * massRadius μ (c k)) → IsRhoSeparatedWith μ δ Γ →
        ∃ Z : ℕ → Finset ℂ, (∀ k, (Z k).card = N k) ∧
          (∀ k, ∀ w ∈ Z k, dist w (c k) ≤ B * massRadius μ (c k)) ∧
          (∀ k, ∀ j < m, ∑ w ∈ Z k, w ^ j = ∫ ζ, ζ ^ j ∂(α k) - ∑ w ∈ Λ' k, w ^ j) ∧
          Pairwise (Function.onFun Disjoint Z) ∧ (∀ k, Disjoint (Z k : Set ℂ) Γ) ∧
          IsRhoSeparatedWith μ c₀ (Γ ∪ ⋃ k, (Z k : Set ℂ)) := by
  classical
  obtain ⟨N₀, hN₀1, hK⟩ := exists_separated_psum m
  refine ⟨N₀, hN₀1, fun A K ↦ ?_⟩
  set A' := max A 0
  set K' := max K 0
  have hA'0 : 0 ≤ A' := le_max_right _ _
  set Kcell := (1 + 2 * K') * max 1 A' ^ m
  obtain ⟨B, hB1, hPc⟩ := hK Kcell
  refine ⟨B, by linarith, fun δ N₁ hδ ↦ ?_⟩
  obtain ⟨Kc, hKc1, hKc⟩ := exists_massRadius_le_of_dist_le Cd B
  obtain ⟨Cc, sc, -, -, hcount⟩ := exists_card_le_of_separated Cd δ hδ
  set Q := ⌈Cc * (B * (Kc * (B + 2)) + B + 1) ^ sc⌉₊
  set PΓ := ⌈Cc * (B + 1) ^ sc⌉₊
  set P := Q * N₁ + PΓ
  obtain ⟨c₀', hc₀'0, hc₀'1, hcell⟩ := hPc P N₁
  set c₀ := min δ (c₀' / (1 + B + c₀'))
  refine ⟨c₀, lt_min hδ (by positivity), fun μ hμ c α Λ' N Γ hsep hsupp hmass hN hΛK hΛA hΓ ↦ ?_⟩
  set r : ℕ → ℝ := fun k ↦ massRadius μ (c k)
  have hr0 : ∀ k, 0 < r k := fun k ↦ hμ.massRadius_pos _
  have hfinα : ∀ k, IsFiniteMeasure (α k) := fun k ↦
    ⟨by rw [hmass k]; exact ENNReal.natCast_lt_top _⟩
  have hsupp' : ∀ k, α k (closedBall (c k) (A' * r k))ᶜ = 0 := fun k ↦
    measure_mono_null (compl_subset_compl.2 (closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hr0 k).le))) (hsupp k)
  have hΛA' : ∀ k, ∀ w ∈ Λ' k, dist w (c k) ≤ A' * r k := fun k w hw ↦
    (hΛA k w hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hr0 k).le)
  have hreal : ∀ k, (α k).real univ = N k + (Λ' k).card := fun k ↦ by
    rw [Measure.real, hmass k]; push_cast; rfl
  -- the centred data of each cell
  set qk : ℕ → ℕ → ℂ := fun k t ↦
    ∫ ζ, (ζ - c k) ^ t ∂(α k) - ∑ w ∈ Λ' k, (w - c k) ^ t with hqk
  have hqb : ∀ k, ∀ t, 1 ≤ t → t < m → ‖qk k t‖ ≤ Kcell * N k * r k ^ t := by
    intro k t _ ht
    have := hfinα k
    exact lemma15_qk_bound hA'0 (hr0 k) (hsupp' k) (hreal k) (hΛA' k)
      ((hΛK k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))) ht
  -- the one-cell oracle (total: a fallback when the forbidden set is too large)
  have hex : ∀ (k : ℕ) (F : Finset ℂ), ∃ Zk : Finset ℂ, Zk.card = N k ∧
      (∀ w ∈ Zk, dist w (c k) ≤ B * r k) ∧ (F.card ≤ Q * N₁ + PΓ →
        (∀ t, 1 ≤ t → t < m → ∑ w ∈ Zk, (w - c k) ^ t = qk k t) ∧
        (∀ w ∈ Zk, ∀ w' ∈ Zk, w ≠ w' → c₀' * r k ≤ dist w w') ∧
        ∀ w ∈ Zk, ∀ f ∈ F, c₀' * r k ≤ dist w f) := by
    intro k F
    by_cases hF : F.card ≤ Q * N₁ + PΓ
    · obtain ⟨Zk, hZk⟩ := hcell (c k) (r k) (hr0 k) (N k) (qk k) (hN k).1 (hN k).2
        (hqb k) F hF
      exact ⟨Zk, hZk.1, hZk.2.1, fun _ ↦ hZk.2.2⟩
    · obtain ⟨Zk, h1, h2⟩ := lemma15_fallback (hr0 k) hB1 (hN₀1.trans (hN k).1)
      exact ⟨Zk, h1, h2, fun h ↦ absurd h hF⟩
  obtain ⟨Z, hZcard, hZB, hmomc, hsepZ, havoid⟩ := lemma15_construct hμ hδ hB1 hKc1 hKc hcount
    (Nat.le_ceil _) (Nat.le_ceil _) hsep hΓ (fun k ↦ (hN k).2) hex
  refine ⟨Z, hZcard, hZB, fun k j hj ↦ ?_, lemma15_assemble hμ hB1 hc₀'0 hc₀'1 (min_le_left _ _)
    (min_le_right _ _) hΓ hZB hsepZ havoid⟩
  have := hfinα k
  have hcm : ∀ t < m, ∫ z, (z - c k) ^ t ∂(α k) =
      (((Λ' k).val + (Z k).val).map fun w ↦ (w - c k) ^ t).sum := by
    intro t ht
    rw [Multiset.map_add, Multiset.sum_add, ← Finset.sum_eq_multiset_sum,
      ← Finset.sum_eq_multiset_sum]
    rcases Nat.eq_zero_or_pos t with rfl | ht1
    · simp only [pow_zero, integral_const, Finset.sum_const, nsmul_eq_mul, mul_one,
        Complex.real_smul, hreal, hZcard]
      push_cast; ring
    · rw [hmomc k t ht1 ht, hqk]; ring
  have := integral_eval_eq_of_moments (hsupp' k) _ m hcm (Polynomial.X ^ j)
    (by rw [Polynomial.natDegree_X_pow]; exact hj)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Multiset.map_add, Multiset.sum_add,
    ← Finset.sum_eq_multiset_sum] at this
  rw [this]; ring

end MMO
