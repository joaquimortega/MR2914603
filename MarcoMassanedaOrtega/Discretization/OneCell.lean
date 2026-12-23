/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Defs

/-!
# The extra points of one cell

Adapted from MR2006561 (`MarcoMassanedaOrtega/Discretization/OneCell.lean`), see `VENDORED_D.md`.
-/

open Complex

@[expose] public noncomputable section

namespace MMO.Cells

/-- `exp(2πi j/n)`. -/
def rootPt (n j : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * j / n)

theorem norm_rootPt (n j : ℕ) : ‖rootPt n j‖ = 1 := by
  rw [rootPt, Complex.norm_exp]
  have : (2 * Real.pi * Complex.I * j / n).re = 0 := by
    simp [Complex.div_re, Complex.mul_re]
  rw [this, Real.exp_zero]

/-- `sin(πd/n) ≥ 2/n` for `1 ≤ d` and `2d ≤ n`. -/
theorem two_div_le_sin {n d : ℕ} (hd : 1 ≤ d) (hdn : 2 * d ≤ n) :
    2 / (n : ℝ) ≤ Real.sin (Real.pi * d / n) := by
  have hn : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdn' : (2 * d : ℝ) ≤ n := by exact_mod_cast hdn
  have hx0 : 0 ≤ Real.pi * d / n := by positivity
  have hx1 : Real.pi * d / n ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hn two_pos]
    nlinarith [Real.pi_pos]
  refine le_trans ?_ (Real.mul_le_sin hx0 hx1)
  rw [show 2 / Real.pi * (Real.pi * d / n) = 2 * d / n by field_simp]
  gcongr
  linarith

/-- Chord bound: `|e^{2πia/n} - e^{2πib/n}| ≥ 4/n` for distinct `a, b < n`. -/
theorem four_div_le_norm_rootPt_sub {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    4 / (n : ℝ) ≤ ‖rootPt n a - rootPt n b‖ := by
  wlog hlt : b < a generalizing a b
  · rw [norm_sub_rev]
    exact this hb ha (Ne.symm hab) (by omega)
  have hn : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  set d := a - b with hd
  have hd1 : 1 ≤ d := by omega
  have hdn : d < n := by omega
  have e1 : rootPt n a =
      rootPt n b * Complex.exp (Complex.I * ((2 * Real.pi * d / n : ℝ) : ℂ)) := by
    rw [rootPt, rootPt, ← Complex.exp_add]
    congr 1
    have : (a : ℂ) = b + d := by rw [hd]; push_cast [Nat.cast_sub hlt.le]; ring
    rw [this]
    push_cast
    field_simp
  have e2 : rootPt n a - rootPt n b =
      rootPt n b * (Complex.exp (Complex.I * ((2 * Real.pi * d / n : ℝ) : ℂ)) - 1) := by
    rw [e1]; ring
  rw [e2, norm_mul, norm_rootPt, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_two]
  have hθ : 2 * Real.pi * d / n / 2 = Real.pi * d / n := by ring
  rw [hθ]
  rcases le_total (2 * d) n with h | h
  · have := two_div_le_sin hd1 h
    rw [abs_of_nonneg ((by positivity : (0 : ℝ) ≤ 2 / n).trans this)]
    rw [show (4 : ℝ) / n = 2 * (2 / n) by ring]
    linarith
  · have h1 : 1 ≤ n - d := by omega
    have h2 : 2 * (n - d) ≤ n := by omega
    have := two_div_le_sin h1 h2
    have hs : Real.sin (Real.pi * d / n) = Real.sin (Real.pi * ((n - d : ℕ) : ℝ) / n) := by
      rw [← Real.sin_pi_sub]
      congr 1
      push_cast [Nat.cast_sub hdn.le]
      field_simp
    rw [hs, abs_of_nonneg ((by positivity : (0 : ℝ) ≤ 2 / n).trans this)]
    rw [show (4 : ℝ) / n = 2 * (2 / n) by ring]
    linarith

/-- Rotating by `s` and stepping by the `k`-th roots of unity enumerates the `kS`-gon. -/
theorem rootPt_add_mul {k S : ℕ} (hk : k ≠ 0) (hS : S ≠ 0) (s l : ℕ) :
    rootPt (k * S) (s + S * l) =
      rootPt (k * S) s * Complex.exp (2 * Real.pi * Complex.I / k) ^ l := by
  rw [rootPt, rootPt, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS
  push_cast
  field_simp

/-- **Pigeonhole for rotations**: if the points `y j`, `j < kS`, are `2c₀`-separated and `F` has
fewer than `S` points, some rotation `s < S` keeps all `y (s + S l)`, `l < k`, at distance `≥ c₀`
from `F`. -/
theorem exists_good_rotation {y : ℕ → ℂ} {k S : ℕ} {c₀ : ℝ}
    (hsep : ∀ j < k * S, ∀ j' < k * S, j ≠ j' → 2 * c₀ ≤ dist (y j) (y j'))
    (F : Finset ℂ) (hF : F.card < S) :
    ∃ s < S, ∀ l < k, ∀ f ∈ F, c₀ ≤ dist (y (s + S * l)) f := by
  classical
  set bad := F.biUnion fun f ↦
    ((Finset.range (k * S)).filter fun j ↦ dist (y j) f < c₀).image (· % S) with hbad
  have hcard : bad.card ≤ F.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ f ∈ F, (((Finset.range (k * S)).filter fun j ↦ dist (y j) f < c₀).image (· % S)).card
        ≤ ∑ _f ∈ F, 1 := by
          refine Finset.sum_le_sum fun f _ ↦ Finset.card_image_le.trans ?_
          refine Finset.card_le_one.2 fun j hj j' hj' ↦ ?_
          rw [Finset.mem_filter, Finset.mem_range] at hj hj'
          by_contra hne
          have h1 := hsep j hj.1 j' hj'.1 hne
          have h2 := dist_triangle (y j) f (y j')
          rw [dist_comm f] at h2
          linarith [hj.2, hj'.2]
      _ = F.card := by simp
  obtain ⟨s, hs, hsb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := bad) (t := Finset.range S) (by rw [Finset.card_range]; omega)
  rw [Finset.mem_range] at hs
  refine ⟨s, hs, fun l hl f hf ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  apply hsb
  rw [hbad, Finset.mem_biUnion]
  refine ⟨f, hf, Finset.mem_image.2 ⟨s + S * l, Finset.mem_filter.2 ⟨?_, hlt⟩, ?_⟩⟩
  · rw [Finset.mem_range]
    calc s + S * l < S + S * l := by omega
      _ = S * (l + 1) := by ring
      _ ≤ S * k := Nat.mul_le_mul_left _ hl
      _ = k * S := by ring
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

/-- **The extra points**: `e` points of norm in `[1/2, 1)`, mutually `1/(2S)`-separated and at
distance `≥ c₀` from a set `F` of at most `P` points, where `P + e ≤ S` and `4 S c₀ ≤ 1`. -/
theorem exists_extra_points {S P e : ℕ} {c₀ : ℝ} (hS : 0 < S) (hPe : P + e ≤ S)
    (hc₀ : 4 * S * c₀ ≤ 1) (F : Finset ℂ) (hF : F.card ≤ P) :
    ∃ E : Finset ℂ, E.card = e ∧ (∀ x ∈ E, ‖x‖ ≤ 1) ∧
      (∀ x ∈ E, ∀ x' ∈ E, x ≠ x' → 1 / (2 * S) ≤ dist x x') ∧ ∀ x ∈ E, ∀ f ∈ F, c₀ ≤ dist x f := by
  classical
  have : (0 : ℝ) < S := by exact_mod_cast hS
  set x : ℕ → ℂ := fun s ↦ (((S + s : ℝ) / (2 * S) : ℝ) : ℂ) with hx
  have hxsep : ∀ s s', s ≠ s' → 1 / (2 * S) ≤ dist (x s) (x s') := by
    intro s s' hne
    rw [hx, dist_eq_norm]
    simp only
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 : (1 : ℝ) ≤ |(s : ℝ) - s'| := by
      rcases lt_or_gt_of_ne hne with h | h
      · have : (s : ℝ) + 1 ≤ s' := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]; linarith
      · have : (s' : ℝ) + 1 ≤ s := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]; linarith
    have e1 : (S + s : ℝ) / (2 * S) - (S + s') / (2 * S) = (s - s') / (2 * S) := by ring
    rw [e1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * S)]
    gcongr
  set G := (Finset.range S).filter fun s ↦ ∀ f ∈ F, c₀ ≤ dist (x s) f with hG
  have hbad : ((Finset.range S).filter fun s ↦ ¬ ∀ f ∈ F, c₀ ≤ dist (x s) f).card ≤ P := by
    refine le_trans (Finset.card_le_card (t := F.biUnion fun f ↦
      (Finset.range S).filter fun s ↦ dist (x s) f < c₀) ?_) (Finset.card_biUnion_le.trans ?_)
    · intro s hs
      rw [Finset.mem_filter] at hs
      push Not at hs
      obtain ⟨f, hf, hlt⟩ := hs.2
      exact Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_filter.2 ⟨hs.1, hlt⟩⟩
    · calc ∑ f ∈ F, ((Finset.range S).filter fun s ↦ dist (x s) f < c₀).card
          ≤ ∑ _f ∈ F, 1 := by
            refine Finset.sum_le_sum fun f _ ↦ Finset.card_le_one.2 fun s hs s' hs' ↦ ?_
            rw [Finset.mem_filter] at hs hs'
            by_contra hne
            have h1 := hxsep s s' hne
            have h2 := dist_triangle (x s) f (x s')
            rw [dist_comm f] at h2
            have h3 : 2 * c₀ ≤ 1 / (2 * S) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            linarith [hs.2, hs'.2]
        _ = F.card := by simp
        _ ≤ P := hF
  have hGcard : e ≤ G.card := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range S)
      (p := fun s ↦ ∀ f ∈ F, c₀ ≤ dist (x s) f)
    rw [Finset.card_range] at this
    rw [hG]; omega
  obtain ⟨t, htG, htcard⟩ := Finset.exists_subset_card_eq hGcard
  have hxinj : Function.Injective x := fun s s' h ↦ by
    by_contra hne
    have := hxsep s s' hne
    rw [h, dist_self] at this
    have : (0 : ℝ) < 1 / (2 * S) := by positivity
    linarith
  refine ⟨t.image x, by rw [Finset.card_image_of_injective _ hxinj, htcard], ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
    have hsS : s < S := Finset.mem_range.1 (Finset.mem_filter.1 (htG hs)).1
    have : (s : ℝ) < S := by exact_mod_cast hsS
    rw [hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_le_one (by positivity)]
    linarith
  · intro y hy y' hy' hne
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨s', -, rfl⟩ := Finset.mem_image.1 hy'
    exact hxsep s s' fun h ↦ hne (by rw [h])
  · intro y hy f hf
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
    exact (Finset.mem_filter.1 (htG hs)).2 f hf

end MMO.Cells
