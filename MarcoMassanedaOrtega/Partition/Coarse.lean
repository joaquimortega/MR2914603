/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Doubling.Basic
public import MarcoMassanedaOrtega.Partition.Rectangles

/-!
# The partition theorem: coarse partition

Adapted from MR2006561 (`MarcoMassanedaOrtega/Partition/Coarse.lean`), see `VENDORED_D.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO.Partition

/-! ## Rectangles and discs -/

/-- Bounded rectangles.  (Copied from `../MR1949832/OrtegaCerdaMultipliers/Partition/Lemma4.lean`,
commit `0b811f4`, `Rect.l4_rect_subset_ball`.) -/
theorem rect_subset_ball (x₁ x₂ y₁ y₂ : ℝ) :
    Rect.rect x₁ x₂ y₁ y₂ ⊆ ball 0 (|x₁| + |x₂| + |y₁| + |y₂| + 1) := by
  rintro z ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  rw [mem_ball_zero_iff]
  have h0 := Complex.norm_le_abs_re_add_abs_im z
  have : |z.re| ≤ |x₁| + |x₂| := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le x₁, le_abs_self x₂, abs_nonneg x₁, abs_nonneg x₂]
  have : |z.im| ≤ |y₁| + |y₂| := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le y₁, le_abs_self y₂, abs_nonneg y₁, abs_nonneg y₂]
  linarith

/-- Rectangles have finite mass. -/
theorem measure_rect_lt_top {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    (x₁ x₂ y₁ y₂ : ℝ) : μ (Rect.rect x₁ x₂ y₁ y₂) < ∞ :=
  (measure_mono (rect_subset_ball x₁ x₂ y₁ y₂)).trans_lt (hμ.measure_ball_lt_top _ _)

/-- The disc of radius `r` about the centre of a rectangle whose half-sides are `≥ r`. -/
theorem ball_subset_rect {x₁ x₂ y₁ y₂ r : ℝ} (hx : r ≤ (x₂ - x₁) / 2) (hy : r ≤ (y₂ - y₁) / 2) :
    ball (⟨(x₁ + x₂) / 2, (y₁ + y₂) / 2⟩ : ℂ) r ⊆ Rect.rect x₁ x₂ y₁ y₂ := by
  intro z hz
  obtain ⟨h1, h2⟩ := Rect.rect_abs_lt_of_mem_ball hz
  have e1 : (⟨(x₁ + x₂) / 2, (y₁ + y₂) / 2⟩ : ℂ).re = (x₁ + x₂) / 2 := rfl
  have e2 : (⟨(x₁ + x₂) / 2, (y₁ + y₂) / 2⟩ : ℂ).im = (y₁ + y₂) / 2 := rfl
  rw [e1, abs_lt] at h1
  rw [e2, abs_lt] at h2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem measure_rect_pos {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂) : 0 < μ (Rect.rect x₁ x₂ y₁ y₂) := by
  have hr : 0 < min (x₂ - x₁) (y₂ - y₁) / 2 := half_pos (lt_min (sub_pos.2 hx) (sub_pos.2 hy))
  refine (hμ.measure_ball_pos _ hr).trans_le (measure_mono (ball_subset_rect ?_ ?_))
  · linarith [min_le_left (x₂ - x₁) (y₂ - y₁)]
  · linarith [min_le_right (x₂ - x₁) (y₂ - y₁)]

/-- From some scale `S` on, the discs `D(p, ℓ/4)` with `|p| ≤ 4ℓ`, `ℓ ≥ S`, have mass `≥ 1`
(five doublings and the growth `μ(D(0, r)) → ∞`). -/
theorem exists_good_scale {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd) :
    ∃ S : ℝ, 0 < S ∧ ∀ ℓ : ℝ, S ≤ ℓ → ∀ p : ℂ, ‖p‖ ≤ 4 * ℓ → 1 ≤ μ (ball p (ℓ / 4)) := by
  have hC : (Cd : ℝ≥0∞) ^ 5 < ∞ := ENNReal.pow_lt_top ENNReal.coe_lt_top
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.1
    ((tendsto_order.1 (hμ.tendsto_measure_ball_atTop 0)).1 _ hC)
  refine ⟨max r₀ 1, by positivity, fun ℓ hℓ p hp ↦ ?_⟩
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  have hsub : ball (0 : ℂ) ℓ ⊆ ball p (2 ^ 5 * (ℓ / 4)) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball, dist_eq_norm]
    calc ‖w - p‖ ≤ ‖w‖ + ‖p‖ := norm_sub_le _ _
      _ < 2 ^ 5 * (ℓ / 4) := by linarith
  have h1 : (Cd : ℝ≥0∞) ^ 5 < (Cd : ℝ≥0∞) ^ 5 * μ (ball p (ℓ / 4)) :=
    calc (Cd : ℝ≥0∞) ^ 5 < μ (ball 0 (max r₀ 1)) := hr₀ _ (le_max_left _ _)
      _ ≤ μ (ball 0 ℓ) := measure_mono (ball_subset_ball hℓ)
      _ ≤ μ (ball p (2 ^ 5 * (ℓ / 4))) := measure_mono hsub
      _ ≤ (Cd : ℝ≥0∞) ^ 5 * μ (ball p (ℓ / 4)) := hμ.measure_ball_two_pow_le p (ℓ / 4) 5
  by_contra hlt
  push Not at hlt
  exact absurd h1 (not_lt.2 (mul_le_of_le_one_right' hlt.le))

/-- `1 ≤ μ(rect)` for a rectangle of half-sides `≥ ℓ/4` whose centre has norm `≤ 4ℓ`, `ℓ ≥ S`. -/
theorem one_le_measure_rect {μ : Measure ℂ} {S : ℝ}
    (hgood : ∀ ℓ : ℝ, S ≤ ℓ → ∀ p : ℂ, ‖p‖ ≤ 4 * ℓ → 1 ≤ μ (ball p (ℓ / 4)))
    {x₁ x₂ y₁ y₂ ℓ : ℝ} (hℓ : S ≤ ℓ) (hx : ℓ / 2 ≤ x₂ - x₁) (hy : ℓ / 2 ≤ y₂ - y₁)
    (hpx : |x₁ + x₂| ≤ 4 * ℓ) (hpy : |y₁ + y₂| ≤ 4 * ℓ) : 1 ≤ μ (Rect.rect x₁ x₂ y₁ y₂) := by
  refine (hgood ℓ hℓ _ ?_).trans (measure_mono (ball_subset_rect (by linarith) (by linarith)))
  calc ‖(⟨(x₁ + x₂) / 2, (y₁ + y₂) / 2⟩ : ℂ)‖ ≤ |(x₁ + x₂) / 2| + |(y₁ + y₂) / 2| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 4 * ℓ := by
        rw [abs_div, abs_div, abs_two]
        linarith

/-! ## The intermediate value step in the four directions -/

/-- **Intermediate value step.**  If the mass of `F t` is continuous on `[ℓ/2, ℓ]`, positive at
`ℓ/2`, and increases by at least `1` from `ℓ/2` to `ℓ`, some `t ∈ [ℓ/2, ℓ]` gives `F t` a
positive integer mass. -/
theorem exists_nat_mass {ν : Measure ℂ} {F : ℝ → Set ℂ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hfin : ∀ t, ν (F t) < ∞) (hc : ContinuousOn (fun t ↦ (ν (F t)).toReal) (Icc (ℓ / 2) ℓ))
    (h0 : 0 < ν (F (ℓ / 2))) (h1 : ν (F (ℓ / 2)) + 1 ≤ ν (F ℓ)) :
    ∃ t, ℓ / 2 ≤ t ∧ t ≤ ℓ ∧ ∃ n : ℕ, 1 ≤ n ∧ ν (F t) = n := by
  have hf0 : 0 < (ν (F (ℓ / 2))).toReal := ENNReal.toReal_pos h0.ne' (hfin _).ne
  have hf1 : (ν (F (ℓ / 2))).toReal + 1 ≤ (ν (F ℓ)).toReal := by
    have := ENNReal.toReal_mono (hfin ℓ).ne h1
    rwa [ENNReal.toReal_add (hfin _).ne ENNReal.one_ne_top, ENNReal.toReal_one] at this
  obtain ⟨t, ⟨ht1, ht2⟩, hft⟩ := intermediate_value_Icc (by linarith : ℓ / 2 ≤ ℓ) hc
    ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one hf0.le).le.trans hf1⟩
  exact ⟨t, ht1, ht2, _, Nat.one_le_ceil_iff.2 hf0, Rect.rect_eq_natCast_of_toReal (hfin t) hft⟩

/-- A strip of integer mass added on the right of the vertical segment `{a} × [y₁, y₂)`. -/
theorem exists_strip_right {ν : Measure ℂ} (hre : ∀ x : ℝ, ν {w | w.re = x} = 0)
    (hfin : ∀ x₁ x₂ y₁ y₂ : ℝ, ν (Rect.rect x₁ x₂ y₁ y₂) < ∞) {a y₁ y₂ ℓ : ℝ} (hℓ : 0 < ℓ)
    (h0 : 0 < ν (Rect.rect a (a + ℓ / 2) y₁ y₂))
    (h1 : 1 ≤ ν (Rect.rect (a + ℓ / 2) (a + ℓ) y₁ y₂)) :
    ∃ t, ℓ / 2 ≤ t ∧ t ≤ ℓ ∧ ∃ n : ℕ, 1 ≤ n ∧ ν (Rect.rect a (a + t) y₁ y₂) = n := by
  refine exists_nat_mass (F := fun t ↦ Rect.rect a (a + t) y₁ y₂) hℓ (fun t ↦ hfin _ _ _ _) ?_ h0 ?_
  · exact ((Rect.rect_continuous_toReal hre (fun b ↦ hfin a b y₁ y₂)).comp
      (continuous_const.add continuous_id)).continuousOn
  · rw [Rect.measure_rect_add_x ν (show a ≤ a + ℓ / 2 by linarith)
      (show a + ℓ / 2 ≤ a + ℓ by linarith)]
    gcongr

/-- A strip of integer mass added on the left of the vertical segment `{b} × [y₁, y₂)`. -/
theorem exists_strip_left {ν : Measure ℂ} (hre : ∀ x : ℝ, ν {w | w.re = x} = 0)
    (hfin : ∀ x₁ x₂ y₁ y₂ : ℝ, ν (Rect.rect x₁ x₂ y₁ y₂) < ∞) {b y₁ y₂ ℓ : ℝ} (hℓ : 0 < ℓ)
    (h0 : 0 < ν (Rect.rect (b - ℓ / 2) b y₁ y₂))
    (h1 : 1 ≤ ν (Rect.rect (b - ℓ) (b - ℓ / 2) y₁ y₂)) :
    ∃ t, ℓ / 2 ≤ t ∧ t ≤ ℓ ∧ ∃ n : ℕ, 1 ≤ n ∧ ν (Rect.rect (b - t) b y₁ y₂) = n := by
  refine exists_nat_mass (F := fun t ↦ Rect.rect (b - t) b y₁ y₂) hℓ (fun t ↦ hfin _ _ _ _) ?_ h0 ?_
  · have hG : Continuous fun t : ℝ ↦ (ν (Rect.rect (b - ℓ) b y₁ y₂)).toReal -
        (ν (Rect.rect (b - ℓ) (b - t) y₁ y₂)).toReal :=
      continuous_const.sub ((Rect.rect_continuous_toReal hre (fun c ↦ hfin _ c y₁ y₂)).comp
        (continuous_const.sub continuous_id))
    refine hG.continuousOn.congr fun t ht ↦ ?_
    have h1 : b - ℓ ≤ b - t := by linarith [ht.2]
    have h2 : b - t ≤ b := by linarith [ht.1]
    simp only
    rw [Rect.rect_toReal_add_x ν h1 h2 (hfin _ _ _ _)]
    ring
  · rw [Rect.measure_rect_add_x ν (show b - ℓ ≤ b - ℓ / 2 by linarith)
      (show b - ℓ / 2 ≤ b by linarith), add_comm]
    gcongr

/-- A strip of integer mass added on top of the horizontal segment `[x₁, x₂) × {a}`. -/
theorem exists_strip_top {ν : Measure ℂ} (him : ∀ y : ℝ, ν {w | w.im = y} = 0)
    (hfin : ∀ x₁ x₂ y₁ y₂ : ℝ, ν (Rect.rect x₁ x₂ y₁ y₂) < ∞) {x₁ x₂ a ℓ : ℝ} (hℓ : 0 < ℓ)
    (h0 : 0 < ν (Rect.rect x₁ x₂ a (a + ℓ / 2)))
    (h1 : 1 ≤ ν (Rect.rect x₁ x₂ (a + ℓ / 2) (a + ℓ))) :
    ∃ t, ℓ / 2 ≤ t ∧ t ≤ ℓ ∧ ∃ n : ℕ, 1 ≤ n ∧ ν (Rect.rect x₁ x₂ a (a + t)) = n := by
  have := exists_strip_right (ν := ν.map Rect.swapReIm) (Rect.rectCore_map_swap_re him)
    (fun x₁ x₂ y₁ y₂ ↦ by rw [Rect.rectCore_map_swap_rect]; exact hfin _ _ _ _) (y₁ := x₁)
    (y₂ := x₂) hℓ (by rw [Rect.rectCore_map_swap_rect]; exact h0)
    (by rw [Rect.rectCore_map_swap_rect]; exact h1)
  simpa only [Rect.rectCore_map_swap_rect] using this

/-- A strip of integer mass added below the horizontal segment `[x₁, x₂) × {b}`. -/
theorem exists_strip_bottom {ν : Measure ℂ} (him : ∀ y : ℝ, ν {w | w.im = y} = 0)
    (hfin : ∀ x₁ x₂ y₁ y₂ : ℝ, ν (Rect.rect x₁ x₂ y₁ y₂) < ∞) {x₁ x₂ b ℓ : ℝ} (hℓ : 0 < ℓ)
    (h0 : 0 < ν (Rect.rect x₁ x₂ (b - ℓ / 2) b))
    (h1 : 1 ≤ ν (Rect.rect x₁ x₂ (b - ℓ) (b - ℓ / 2))) :
    ∃ t, ℓ / 2 ≤ t ∧ t ≤ ℓ ∧ ∃ n : ℕ, 1 ≤ n ∧ ν (Rect.rect x₁ x₂ (b - t) b) = n := by
  have := exists_strip_left (ν := ν.map Rect.swapReIm) (Rect.rectCore_map_swap_re him)
    (fun x₁ x₂ y₁ y₂ ↦ by rw [Rect.rectCore_map_swap_rect]; exact hfin _ _ _ _) (y₁ := x₁)
    (y₂ := x₂) hℓ (by rw [Rect.rectCore_map_swap_rect]; exact h0)
    (by rw [Rect.rectCore_map_swap_rect]; exact h1)
  simpa only [Rect.rectCore_map_swap_rect] using this

/-! ## The spiral -/

/-- The state of the spiral: the rectangle `[x₁, x₂) × [y₁, y₂)` built so far. -/
structure CRect where
  /-- The left side. -/
  x₁ : ℝ
  /-- The right side. -/
  x₂ : ℝ
  /-- The bottom side. -/
  y₁ : ℝ
  /-- The top side. -/
  y₂ : ℝ

namespace CRect

/-- The half-open rectangle `[x₁, x₂) × [y₁, y₂)`. -/
def toSet (Q : CRect) : Set ℂ := Rect.rect Q.x₁ Q.x₂ Q.y₁ Q.y₂

/-- The length `ℓ` of the side of `Q` on which step `n` adds a strip: the width for the top and
bottom steps (`n` even), the height for the right and left steps (`n` odd). -/
def side (n : ℕ) (Q : CRect) : ℝ := if n % 2 = 0 then Q.x₂ - Q.x₁ else Q.y₂ - Q.y₁

/-- The strip of thickness `t` added at step `n`: on the top, right, bottom, left side of `Q`
for `n % 4 = 0, 1, 2, 3`. -/
def strip (n : ℕ) (Q : CRect) (t : ℝ) : CRect :=
  if n % 4 = 0 then ⟨Q.x₁, Q.x₂, Q.y₂, Q.y₂ + t⟩
  else if n % 4 = 1 then ⟨Q.x₂, Q.x₂ + t, Q.y₁, Q.y₂⟩
  else if n % 4 = 2 then ⟨Q.x₁, Q.x₂, Q.y₁ - t, Q.y₁⟩
  else ⟨Q.x₁ - t, Q.x₁, Q.y₁, Q.y₂⟩

/-- The rectangle `Q ∪ strip n Q t`. -/
def grow (n : ℕ) (Q : CRect) (t : ℝ) : CRect :=
  if n % 4 = 0 then ⟨Q.x₁, Q.x₂, Q.y₁, Q.y₂ + t⟩
  else if n % 4 = 1 then ⟨Q.x₁, Q.x₂ + t, Q.y₁, Q.y₂⟩
  else if n % 4 = 2 then ⟨Q.x₁, Q.x₂, Q.y₁ - t, Q.y₂⟩
  else ⟨Q.x₁ - t, Q.x₂, Q.y₁, Q.y₂⟩

/-- The invariant before step `n`: `Q` contains `0` (in its closure), both sides are `≥ S`, and
the side ratio `H/W` lies in `[1/2, 6/5]` before a vertical step (`n` even) and in `[1, 11/5]`
before a horizontal step (`n` odd). -/
def Inv (S : ℝ) (n : ℕ) (Q : CRect) : Prop :=
  Q.x₁ ≤ 0 ∧ 0 ≤ Q.x₂ ∧ Q.y₁ ≤ 0 ∧ 0 ≤ Q.y₂ ∧ S ≤ Q.x₂ - Q.x₁ ∧ S ≤ Q.y₂ - Q.y₁ ∧
    (n % 2 = 0 → Q.x₂ - Q.x₁ ≤ 2 * (Q.y₂ - Q.y₁) ∧ 5 * (Q.y₂ - Q.y₁) ≤ 6 * (Q.x₂ - Q.x₁)) ∧
    (n % 2 = 1 → Q.x₂ - Q.x₁ ≤ Q.y₂ - Q.y₁ ∧ 5 * (Q.y₂ - Q.y₁) ≤ 11 * (Q.x₂ - Q.x₁))

variable {n : ℕ} {Q : CRect} {t S : ℝ}

theorem side_of_even (h : n % 2 = 0) : side n Q = Q.x₂ - Q.x₁ := by simp [side, h]

theorem side_of_odd (h : n % 2 = 1) : side n Q = Q.y₂ - Q.y₁ := by simp [side, h]

theorem strip_of_mod0 (h : n % 4 = 0) (t : ℝ) : strip n Q t = ⟨Q.x₁, Q.x₂, Q.y₂, Q.y₂ + t⟩ := by
  simp [strip, h]

theorem strip_of_mod1 (h : n % 4 = 1) (t : ℝ) : strip n Q t = ⟨Q.x₂, Q.x₂ + t, Q.y₁, Q.y₂⟩ := by
  simp [strip, h]

theorem strip_of_mod2 (h : n % 4 = 2) (t : ℝ) : strip n Q t = ⟨Q.x₁, Q.x₂, Q.y₁ - t, Q.y₁⟩ := by
  simp [strip, h]

theorem strip_of_mod3 (h : n % 4 = 3) (t : ℝ) : strip n Q t = ⟨Q.x₁ - t, Q.x₁, Q.y₁, Q.y₂⟩ := by
  simp [strip, h]

theorem grow_of_mod0 (h : n % 4 = 0) (t : ℝ) : grow n Q t = ⟨Q.x₁, Q.x₂, Q.y₁, Q.y₂ + t⟩ := by
  simp [grow, h]

theorem grow_of_mod1 (h : n % 4 = 1) (t : ℝ) : grow n Q t = ⟨Q.x₁, Q.x₂ + t, Q.y₁, Q.y₂⟩ := by
  simp [grow, h]

theorem grow_of_mod2 (h : n % 4 = 2) (t : ℝ) : grow n Q t = ⟨Q.x₁, Q.x₂, Q.y₁ - t, Q.y₂⟩ := by
  simp [grow, h]

theorem grow_of_mod3 (h : n % 4 = 3) (t : ℝ) : grow n Q t = ⟨Q.x₁ - t, Q.x₂, Q.y₁, Q.y₂⟩ := by
  simp [grow, h]

theorem mod_four (n : ℕ) : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega

/-- `Q` and the strip are disjoint. -/
theorem disjoint_strip (n : ℕ) (Q : CRect) (t : ℝ) : Disjoint Q.toSet (strip n Q t).toSet := by
  rcases mod_four n with h | h | h | h
  · rw [strip_of_mod0 h]; exact Rect.rect_disjoint_y le_rfl
  · rw [strip_of_mod1 h]; exact Rect.rect_disjoint_x le_rfl
  · rw [strip_of_mod2 h]; exact (Rect.rect_disjoint_y le_rfl).symm
  · rw [strip_of_mod3 h]; exact (Rect.rect_disjoint_x le_rfl).symm

/-- `grow n Q t = Q ∪ strip n Q t`. -/
theorem toSet_grow (hx : Q.x₁ ≤ Q.x₂) (hy : Q.y₁ ≤ Q.y₂) (ht : 0 ≤ t) :
    (grow n Q t).toSet = Q.toSet ∪ (strip n Q t).toSet := by
  rcases mod_four n with h | h | h | h
  · rw [grow_of_mod0 h, strip_of_mod0 h]
    exact (Rect.rect_union_y hy (by linarith)).symm
  · rw [grow_of_mod1 h, strip_of_mod1 h]
    exact (Rect.rect_union_x hx (by linarith)).symm
  · rw [grow_of_mod2 h, strip_of_mod2 h, union_comm]
    exact (Rect.rect_union_y (by linarith) hy).symm
  · rw [grow_of_mod3 h, strip_of_mod3 h, union_comm]
    exact (Rect.rect_union_x (by linarith) hx).symm

/-- The strip has side ratio `≤ 2`. -/
theorem strip_isRectLE (hS : 0 < S) (hQ : Inv S n Q) (ht1 : side n Q / 2 ≤ t)
    (ht2 : t ≤ side n Q) :
    Rect.IsRectLE 3 (strip n Q t).x₁ (strip n Q t).x₂ (strip n Q t).y₁ (strip n Q t).y₂ := by
  obtain ⟨-, -, -, -, h5, h6, -, -⟩ := hQ
  rcases mod_four n with h | h | h | h
  · rw [side_of_even (by omega)] at ht1 ht2
    rw [strip_of_mod0 h]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  · rw [side_of_odd (by omega)] at ht1 ht2
    rw [strip_of_mod1 h]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  · rw [side_of_even (by omega)] at ht1 ht2
    rw [strip_of_mod2 h]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  · rw [side_of_odd (by omega)] at ht1 ht2
    rw [strip_of_mod3 h]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith

/-- The invariant is preserved by a step with thickness in `[ℓ/2, ℓ]`. -/
theorem inv_grow (hQ : Inv S n Q) (ht1 : side n Q / 2 ≤ t) (ht2 : t ≤ side n Q) :
    Inv S (n + 1) (grow n Q t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hQ
  rcases mod_four n with h | h | h | h
  · rw [side_of_even (by omega)] at ht1 ht2
    obtain ⟨r1, r2⟩ := h7 (by omega)
    rw [grow_of_mod0 h]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun h' ↦ absurd h' (by omega), fun _ ↦ ⟨?_, ?_⟩⟩ <;>
      dsimp only <;> linarith
  · rw [side_of_odd (by omega)] at ht1 ht2
    obtain ⟨r1, r2⟩ := h8 (by omega)
    rw [grow_of_mod1 h]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ ⟨?_, ?_⟩, fun h' ↦ absurd h' (by omega)⟩ <;>
      dsimp only <;> linarith
  · rw [side_of_even (by omega)] at ht1 ht2
    obtain ⟨r1, r2⟩ := h7 (by omega)
    rw [grow_of_mod2 h]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun h' ↦ absurd h' (by omega), fun _ ↦ ⟨?_, ?_⟩⟩ <;>
      dsimp only <;> linarith
  · rw [side_of_odd (by omega)] at ht1 ht2
    obtain ⟨r1, r2⟩ := h8 (by omega)
    rw [grow_of_mod3 h]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ ⟨?_, ?_⟩, fun h' ↦ absurd h' (by omega)⟩ <;>
      dsimp only <;> linarith

/-- **One step of the spiral**: under the invariant, a strip of thickness `t ∈ [ℓ/2, ℓ]` with
positive integer mass. -/
theorem exists_step {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd) (hS : 0 < S)
    (hgood : ∀ ℓ : ℝ, S ≤ ℓ → ∀ p : ℂ, ‖p‖ ≤ 4 * ℓ → 1 ≤ μ (ball p (ℓ / 4)))
    (hQ : Inv S n Q) :
    ∃ t, side n Q / 2 ≤ t ∧ t ≤ side n Q ∧ ∃ k : ℕ, 1 ≤ k ∧ μ (strip n Q t).toSet = k := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hQ
  have hfin := measure_rect_lt_top hμ
  rcases mod_four n with h | h | h | h
  · obtain ⟨_, r2⟩ := h7 (by omega)
    simp only [side_of_even (show n % 2 = 0 by omega), strip_of_mod0 h]
    exact exists_strip_top hμ.measure_im_eq hfin (by linarith)
      (measure_rect_pos hμ (by linarith) (by linarith))
      (one_le_measure_rect hgood h5 (by linarith) (by linarith)
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩))
  · obtain ⟨r1, _⟩ := h8 (by omega)
    simp only [side_of_odd (show n % 2 = 1 by omega), strip_of_mod1 h]
    exact exists_strip_right hμ.measure_re_eq hfin (by linarith)
      (measure_rect_pos hμ (by linarith) (by linarith))
      (one_le_measure_rect hgood h6 (by linarith) (by linarith)
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩))
  · obtain ⟨_, r2⟩ := h7 (by omega)
    simp only [side_of_even (show n % 2 = 0 by omega), strip_of_mod2 h]
    exact exists_strip_bottom hμ.measure_im_eq hfin (by linarith)
      (measure_rect_pos hμ (by linarith) (by linarith))
      (one_le_measure_rect hgood h5 (by linarith) (by linarith)
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩))
  · obtain ⟨r1, _⟩ := h8 (by omega)
    simp only [side_of_odd (show n % 2 = 1 by omega), strip_of_mod3 h]
    exact exists_strip_left hμ.measure_re_eq hfin (by linarith)
      (measure_rect_pos hμ (by linarith) (by linarith))
      (one_le_measure_rect hgood h6 (by linarith) (by linarith)
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩))

end CRect

/-- Every side of the spiral moves outwards by at least `S/2` once every four steps. -/
private theorem exists_coarse_partition_growth {S : ℝ} {Q : ℕ → CRect} {t : ℕ → ℝ}
    (hinv0 : CRect.Inv S 0 (Q 0))
    (hQs : ∀ n, Q (n + 1) = CRect.grow n (Q n) (t n))
    (hside : ∀ n, S ≤ CRect.side n (Q n)) (ht : ∀ n, CRect.side n (Q n) / 2 ≤ t n) :
    ∀ m : ℕ, (((m + 2) / 4 : ℕ) : ℝ) * (S / 2) ≤ (Q m).x₂ ∧
      ((m / 4 : ℕ) : ℝ) * (S / 2) ≤ -(Q m).x₁ ∧
      (((m + 3) / 4 : ℕ) : ℝ) * (S / 2) ≤ (Q m).y₂ ∧
      (((m + 1) / 4 : ℕ) : ℝ) * (S / 2) ≤ -(Q m).y₁ := by
  intro m
  induction m with
  | zero =>
    obtain ⟨h1, h2, h3, h4, -⟩ := hinv0
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith
  | succ m ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have t1 := ht m
    have hs := hside m
    rw [hQs]
    rcases CRect.mod_four m with h | h | h | h
    · rw [CRect.grow_of_mod0 h]
      have c1 : ((((m + 1 + 2) / 4 : ℕ)) : ℝ) = ((((m + 2) / 4 : ℕ)) : ℝ) := by
        exact_mod_cast (show (m + 1 + 2) / 4 = (m + 2) / 4 by omega)
      have d1 : ((((m + 1 + 2) / 4 : ℕ)) : ℝ) * (S / 2) =
          ((((m + 2) / 4 : ℕ)) : ℝ) * (S / 2) := by rw [c1]
      have c2 : ((((m + 1) / 4 : ℕ)) : ℝ) = (((m / 4 : ℕ)) : ℝ) := by
        exact_mod_cast (show (m + 1) / 4 = m / 4 by omega)
      have d2 : ((((m + 1) / 4 : ℕ)) : ℝ) * (S / 2) =
          (((m / 4 : ℕ)) : ℝ) * (S / 2) := by rw [c2]
      have c3 : ((((m + 1 + 3) / 4 : ℕ)) : ℝ) = ((((m + 3) / 4 : ℕ)) : ℝ) + 1 := by
        exact_mod_cast (show (m + 1 + 3) / 4 = (m + 3) / 4 + 1 by omega)
      have d3 : ((((m + 1 + 3) / 4 : ℕ)) : ℝ) * (S / 2) =
          (((((m + 3) / 4 : ℕ)) : ℝ) + 1) * (S / 2) := by rw [c3]
      have c4 : ((((m + 1 + 1) / 4 : ℕ)) : ℝ) = ((((m + 1) / 4 : ℕ)) : ℝ) := by
        exact_mod_cast (show (m + 1 + 1) / 4 = (m + 1) / 4 by omega)
      have d4 : ((((m + 1 + 1) / 4 : ℕ)) : ℝ) * (S / 2) =
          ((((m + 1) / 4 : ℕ)) : ℝ) * (S / 2) := by rw [c4]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
    · rw [CRect.grow_of_mod1 h]
      have c1 : ((((m + 1 + 2) / 4 : ℕ)) : ℝ) = ((((m + 2) / 4 : ℕ)) : ℝ) + 1 := by
        exact_mod_cast (show (m + 1 + 2) / 4 = (m + 2) / 4 + 1 by omega)
      have d1 : ((((m + 1 + 2) / 4 : ℕ)) : ℝ) * (S / 2) =
          (((((m + 2) / 4 : ℕ)) : ℝ) + 1) * (S / 2) := by rw [c1]
      have c2 : ((((m + 1) / 4 : ℕ)) : ℝ) = (((m / 4 : ℕ)) : ℝ) := by
        exact_mod_cast (show (m + 1) / 4 = m / 4 by omega)
      have d2 : ((((m + 1) / 4 : ℕ)) : ℝ) * (S / 2) =
          (((m / 4 : ℕ)) : ℝ) * (S / 2) := by rw [c2]
      have c3 : ((((m + 1 + 3) / 4 : ℕ)) : ℝ) = ((((m + 3) / 4 : ℕ)) : ℝ) := by
        exact_mod_cast (show (m + 1 + 3) / 4 = (m + 3) / 4 by omega)
      have d3 : ((((m + 1 + 3) / 4 : ℕ)) : ℝ) * (S / 2) =
          ((((m + 3) / 4 : ℕ)) : ℝ) * (S / 2) := by rw [c3]
      have c4 : ((((m + 1 + 1) / 4 : ℕ)) : ℝ) = ((((m + 1) / 4 : ℕ)) : ℝ) := by
        exact_mod_cast (show (m + 1 + 1) / 4 = (m + 1) / 4 by omega)
      have d4 : ((((m + 1 + 1) / 4 : ℕ)) : ℝ) * (S / 2) =
          ((((m + 1) / 4 : ℕ)) : ℝ) * (S / 2) := by rw [c4]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
    · rw [CRect.grow_of_mod2 h]
      have c1 : ((((m + 1 + 2) / 4 : ℕ)) : ℝ) = ((((m + 2) / 4 : ℕ)) : ℝ) := by
        exact_mod_cast (show (m + 1 + 2) / 4 = (m + 2) / 4 by omega)
      have d1 : ((((m + 1 + 2) / 4 : ℕ)) : ℝ) * (S / 2) =
          ((((m + 2) / 4 : ℕ)) : ℝ) * (S / 2) := by rw [c1]
      have c2 : ((((m + 1) / 4 : ℕ)) : ℝ) = (((m / 4 : ℕ)) : ℝ) := by
        exact_mod_cast (show (m + 1) / 4 = m / 4 by omega)
      have d2 : ((((m + 1) / 4 : ℕ)) : ℝ) * (S / 2) =
          (((m / 4 : ℕ)) : ℝ) * (S / 2) := by rw [c2]
      have c3 : ((((m + 1 + 3) / 4 : ℕ)) : ℝ) = ((((m + 3) / 4 : ℕ)) : ℝ) := by
        exact_mod_cast (show (m + 1 + 3) / 4 = (m + 3) / 4 by omega)
      have d3 : ((((m + 1 + 3) / 4 : ℕ)) : ℝ) * (S / 2) =
          ((((m + 3) / 4 : ℕ)) : ℝ) * (S / 2) := by rw [c3]
      have c4 : ((((m + 1 + 1) / 4 : ℕ)) : ℝ) = ((((m + 1) / 4 : ℕ)) : ℝ) + 1 := by
        exact_mod_cast (show (m + 1 + 1) / 4 = (m + 1) / 4 + 1 by omega)
      have d4 : ((((m + 1 + 1) / 4 : ℕ)) : ℝ) * (S / 2) =
          (((((m + 1) / 4 : ℕ)) : ℝ) + 1) * (S / 2) := by rw [c4]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
    · rw [CRect.grow_of_mod3 h]
      have c1 : ((((m + 1 + 2) / 4 : ℕ)) : ℝ) = ((((m + 2) / 4 : ℕ)) : ℝ) := by
        exact_mod_cast (show (m + 1 + 2) / 4 = (m + 2) / 4 by omega)
      have d1 : ((((m + 1 + 2) / 4 : ℕ)) : ℝ) * (S / 2) =
          ((((m + 2) / 4 : ℕ)) : ℝ) * (S / 2) := by rw [c1]
      have c2 : ((((m + 1) / 4 : ℕ)) : ℝ) = (((m / 4 : ℕ)) : ℝ) + 1 := by
        exact_mod_cast (show (m + 1) / 4 = m / 4 + 1 by omega)
      have d2 : ((((m + 1) / 4 : ℕ)) : ℝ) * (S / 2) =
          ((((m / 4 : ℕ)) : ℝ) + 1) * (S / 2) := by rw [c2]
      have c3 : ((((m + 1 + 3) / 4 : ℕ)) : ℝ) = ((((m + 3) / 4 : ℕ)) : ℝ) := by
        exact_mod_cast (show (m + 1 + 3) / 4 = (m + 3) / 4 by omega)
      have d3 : ((((m + 1 + 3) / 4 : ℕ)) : ℝ) * (S / 2) =
          ((((m + 3) / 4 : ℕ)) : ℝ) * (S / 2) := by rw [c3]
      have c4 : ((((m + 1 + 1) / 4 : ℕ)) : ℝ) = ((((m + 1) / 4 : ℕ)) : ℝ) := by
        exact_mod_cast (show (m + 1 + 1) / 4 = (m + 1) / 4 by omega)
      have d4 : ((((m + 1 + 1) / 4 : ℕ)) : ℝ) * (S / 2) =
          ((((m + 1) / 4 : ℕ)) : ℝ) * (S / 2) := by rw [c4]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith

/-- The blocks of the spiral cover the plane. -/
private theorem exists_coarse_partition_cover {S : ℝ} (hS : 0 < S) {Q : ℕ → CRect}
    {B : ℕ → CRect}
    (hgrowth : ∀ m : ℕ, (((m + 2) / 4 : ℕ) : ℝ) * (S / 2) ≤ (Q m).x₂ ∧
      ((m / 4 : ℕ) : ℝ) * (S / 2) ≤ -(Q m).x₁ ∧
      (((m + 3) / 4 : ℕ) : ℝ) * (S / 2) ≤ (Q m).y₂ ∧
      (((m + 1) / 4 : ℕ) : ℝ) * (S / 2) ≤ -(Q m).y₁)
    (hQB : ∀ n, (Q n).toSet ⊆ ⋃ j, (B j).toSet) : ⋃ j, (B j).toSet = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((|z.re| + |z.im|) / (S / 2))
  rw [div_lt_iff₀ (by positivity)] at hN
  obtain ⟨g1, g2, g3, g4⟩ := hgrowth (4 * N)
  rw [show (4 * N + 2) / 4 = N by omega] at g1
  rw [show 4 * N / 4 = N by omega] at g2
  rw [show (4 * N + 3) / 4 = N by omega] at g3
  rw [show (4 * N + 1) / 4 = N by omega] at g4
  refine hQB (4 * N) ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    linarith [abs_nonneg z.re, abs_nonneg z.im, le_abs_self z.re, neg_abs_le z.re,
      le_abs_self z.im, neg_abs_le z.im]

/-- The coarse partition: rectangles of side ratio `≤ 3` and positive integer mass, pairwise
disjoint and covering `ℂ`. -/
theorem exists_coarse_partition {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd) :
    ∃ B : ℕ → ℝ × ℝ × ℝ × ℝ,
      Pairwise (Function.onFun Disjoint fun j ↦
        Rect.rect (B j).1 (B j).2.1 (B j).2.2.1 (B j).2.2.2) ∧
      (⋃ j, Rect.rect (B j).1 (B j).2.1 (B j).2.2.1 (B j).2.2.2) = univ ∧
      ∀ j, Rect.IsRectLE 3 (B j).1 (B j).2.1 (B j).2.2.1 (B j).2.2.2 ∧
        ∃ n : ℕ, 1 ≤ n ∧ μ (Rect.rect (B j).1 (B j).2.1 (B j).2.2.1 (B j).2.2.2) = n := by
  obtain ⟨S, hS, hgood⟩ := exists_good_scale hμ
  have hfin := measure_rect_lt_top hμ
  -- the initial rectangle `[-S, -S + t₀) × [-S, S)`, `t₀ ∈ [2S, 4S]`, of integer mass
  obtain ⟨t₀, ht₀1, ht₀2, n₀, hn₀, hμ₀⟩ := exists_strip_right hμ.measure_re_eq hfin
    (a := -S) (y₁ := -S) (y₂ := S) (ℓ := 4 * S) (by positivity)
    (measure_rect_pos hμ (by linarith) (by linarith))
    (one_le_measure_rect hgood (ℓ := S) le_rfl (by linarith) (by linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩))
  set Q₀ : CRect := ⟨-S, -S + t₀, -S, S⟩
  have hQ₀ : CRect.Inv S 0 Q₀ :=
    ⟨by dsimp only [Q₀]; linarith, by dsimp only [Q₀]; linarith, by dsimp only [Q₀]; linarith,
      by dsimp only [Q₀]; linarith, by dsimp only [Q₀]; linarith, by dsimp only [Q₀]; linarith,
      fun _ ↦ ⟨by dsimp only [Q₀]; linarith, by dsimp only [Q₀]; linarith⟩,
      fun h ↦ absurd h (by omega)⟩
  have hQ₀prop : Rect.IsRectLE 3 Q₀.x₁ Q₀.x₂ Q₀.y₁ Q₀.y₂ ∧ ∃ n : ℕ, 1 ≤ n ∧ μ Q₀.toSet = n :=
    ⟨⟨by dsimp only [Q₀]; linarith, by dsimp only [Q₀]; linarith, by dsimp only [Q₀]; linarith,
      by dsimp only [Q₀]; linarith⟩, n₀, hn₀, hμ₀⟩
  -- the steps
  have hstep : ∀ (n : ℕ) (Q : CRect), ∃ t, CRect.Inv S n Q → CRect.side n Q / 2 ≤ t ∧
      t ≤ CRect.side n Q ∧ ∃ k : ℕ, 1 ≤ k ∧ μ (CRect.strip n Q t).toSet = k := by
    intro n Q
    by_cases h : CRect.Inv S n Q
    · obtain ⟨t, ht⟩ := CRect.exists_step hμ hS hgood h
      exact ⟨t, fun _ ↦ ht⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose T hT using hstep
  obtain ⟨Q, hQ0, hQs⟩ : ∃ Q : ℕ → CRect, Q 0 = Q₀ ∧
      ∀ n, Q (n + 1) = CRect.grow n (Q n) (T n (Q n)) :=
    ⟨fun n ↦ Nat.rec (motive := fun _ ↦ CRect) Q₀ (fun m Qm ↦ CRect.grow m Qm (T m Qm)) n,
      rfl, fun _ ↦ rfl⟩
  have hinv : ∀ n, CRect.Inv S n (Q n) := by
    intro n
    induction n with
    | zero => rw [hQ0]; exact hQ₀
    | succ n ih =>
      rw [hQs]
      exact CRect.inv_grow ih (hT n (Q n) ih).1 (hT n (Q n) ih).2.1
  have hTn := fun n ↦ hT n (Q n) (hinv n)
  have hside : ∀ n, S ≤ CRect.side n (Q n) := by
    intro n
    obtain ⟨-, -, -, -, h5, h6, -⟩ := hinv n
    unfold CRect.side
    split_ifs
    · exact h5
    · exact h6
  have ht0 : ∀ n, 0 ≤ T n (Q n) := fun n ↦ by linarith [(hTn n).1, hside n]
  -- the blocks: `B 0 = Q₀`, `B (n + 1)` the strip added at step `n`
  obtain ⟨B, hB0, hBs⟩ : ∃ B : ℕ → CRect, B 0 = Q₀ ∧
      ∀ m, B (m + 1) = CRect.strip m (Q m) (T m (Q m)) :=
    ⟨fun j ↦ Nat.casesOn (motive := fun _ ↦ CRect) j Q₀
      (fun m ↦ CRect.strip m (Q m) (T m (Q m))), rfl, fun _ ↦ rfl⟩
  have hgrow : ∀ n, (Q (n + 1)).toSet = (Q n).toSet ∪ (B (n + 1)).toSet := by
    intro n
    obtain ⟨h1, h2, h3, h4, -⟩ := hinv n
    rw [hQs, hBs]
    exact CRect.toSet_grow (by linarith) (by linarith) (ht0 n)
  have hmono : Monotone fun n ↦ (Q n).toSet :=
    monotone_nat_of_le_succ fun n ↦ by rw [hgrow]; exact subset_union_left
  have hBQ : ∀ j, (B j).toSet ⊆ (Q j).toSet := by
    intro j
    cases j with
    | zero => rw [hB0, hQ0]
    | succ m => rw [hgrow]; exact subset_union_right
  have hQB : ∀ n, (Q n).toSet ⊆ ⋃ j, (B j).toSet := by
    intro n
    induction n with
    | zero =>
      rw [hQ0, ← hB0]
      exact subset_iUnion (fun j ↦ (B j).toSet) 0
    | succ n ih =>
      rw [hgrow]
      exact union_subset ih (subset_iUnion (fun j ↦ (B j).toSet) (n + 1))
  -- every side moves outwards by at least `S/2` once every four steps
  have hgrowth := exists_coarse_partition_growth (hinv 0) (t := fun n ↦ T n (Q n)) hQs hside
    fun n ↦ (hTn n).1
  have hcov : ⋃ j, (B j).toSet = univ := exists_coarse_partition_cover hS hgrowth hQB
  have hdisj : Pairwise (Function.onFun Disjoint fun j ↦ (B j).toSet) := by
    rw [pairwise_disjoint_on]
    intro j k hjk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h1 : (B j).toSet ⊆ (Q m).toSet := (hBQ j).trans (hmono (by omega : j ≤ m))
    rw [hBs]
    exact (CRect.disjoint_strip m (Q m) _).mono_left h1
  have hBprop : ∀ j, Rect.IsRectLE 3 (B j).x₁ (B j).x₂ (B j).y₁ (B j).y₂ ∧
      ∃ n : ℕ, 1 ≤ n ∧ μ (B j).toSet = n := by
    intro j
    cases j with
    | zero => rw [hB0]; exact hQ₀prop
    | succ m =>
      rw [hBs]
      exact ⟨CRect.strip_isRectLE hS (hinv m) (hTn m).1 (hTn m).2.1, (hTn m).2.2⟩
  exact ⟨fun j ↦ ((B j).x₁, (B j).x₂, (B j).y₁, (B j).y₂), hdisj, hcov, hBprop⟩

end MMO.Partition
