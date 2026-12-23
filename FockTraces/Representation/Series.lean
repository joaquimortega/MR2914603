/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Residues
public import TauCeti.Analysis.Complex.Liouville

/-!
# The series `G` and the polynomial `f/g - G` (proof of Lemma 14)

Let `g` be entire with simple zeros `Λ`, `a ∈ Λ`, `d_λ = f(λ)/g'(λ)` and
`G(z) = d_a/(z - a) + ∑_{λ ≠ a} d_λ (z - a)^m / ((λ - a)^m (z - λ))`.  Then `g G` is entire and
agrees with `f` on `Λ` (`differentiable_pvSeries`, `pvEntire_eq`), so `h = f/g - G` is entire.  If
`f/g` is bounded off the discs `D(λ, ε r(λ))`, then `h(z) = o(|z|^m)`, so `h` is a polynomial of
degree `< m`, and its coefficients are the numbers `laurentCoeff f g a k`.

The weight does not appear: `r` is any positive `1`-Lipschitz function.
-/

open Metric Set Complex Filter Topology Bornology Asymptotics

@[expose] public noncomputable section

namespace FockTraces

variable {f g : ℂ → ℂ} {a : ℂ} {m : ℕ}

/-- The coefficient `d_λ / (λ - a)^m`, `d_λ = f(λ)/g'(λ)`. -/
def pvCoeff (f g : ℂ → ℂ) (a : ℂ) (m : ℕ) (l : ℂ) : ℂ :=
  f l / deriv g l / (l - a) ^ m

/-- The entire series `∑_{λ ≠ a} d_λ (λ - a)^{-m} g(z)/(z - λ)`. -/
def pvSeries (f g : ℂ → ℂ) (a : ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  ∑' l : ↥(zeroSet g \ {a}), pvCoeff f g a m l * dslope g l z

/-- The entire function `g G`. -/
def pvEntire (f g : ℂ → ℂ) (a : ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  f a / deriv g a * dslope g a z + (z - a) ^ m * pvSeries f g a m z

/-- The entire function `h = f/g - G`. -/
def pvRemainder (f g : ℂ → ℂ) (a : ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  open scoped Classical in
  if g z = 0 then deriv (fun w ↦ f w - pvEntire f g a m w) z / deriv g z
  else (f z - pvEntire f g a m z) / g z

/-- `dslope` of an entire function is entire. -/
theorem differentiable_dslope (hg : Differentiable ℂ g) (c : ℂ) :
    Differentiable ℂ (dslope g c) :=
  fun z ↦ ((hg.analyticAt z).dslope c).differentiableAt

/-- `dslope g c z = g(z)/(z - c)` at a zero `c` of `g`, `z ≠ c`. -/
theorem dslope_of_zero {c z : ℂ} (hc : g c = 0) (hz : z ≠ c) :
    dslope g c z = g z / (z - c) := by
  rw [dslope_of_ne g hz, slope_def_field, hc, sub_zero]

/-- `g(z)/(z - λ)` is bounded on every disc, uniformly in the zero `λ`. -/
theorem exists_norm_dslope_le (hg : Differentiable ℂ g) (R : ℝ) :
    ∃ K : ℝ, ∀ c ∈ zeroSet g, ∀ z ∈ ball (0 : ℂ) R, ‖dslope g c z‖ ≤ K := by
  have hg' : Continuous (deriv g) := (hg.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  obtain ⟨K₁, hK₁⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn
    hg'.continuousOn
  refine ⟨max K₀ K₁, fun c hc z hz ↦ ?_⟩
  have hzR : ‖z‖ < R := mem_ball_zero_iff.1 hz
  have hz0 : z ∈ closedBall (0 : ℂ) R := ball_subset_closedBall hz
  have hz1 : z ∈ closedBall (0 : ℂ) (R + 1) := closedBall_subset_closedBall (by linarith) hz0
  rcases le_or_gt 1 ‖z - c‖ with h1 | h1
  · have hne : z ≠ c := by
      rintro rfl
      simp at h1
      linarith
    rw [dslope_of_zero hc hne, norm_div]
    exact ((div_le_self (norm_nonneg _) h1).trans (hK₀ z hz0)).trans (le_max_left _ _)
  · have hc1 : c ∈ closedBall (0 : ℂ) (R + 1) := by
      rw [mem_closedBall_zero_iff]
      have := norm_le_norm_add_norm_sub z c
      linarith
    refine le_trans ?_ (le_max_right K₀ K₁)
    rcases eq_or_ne z c with rfl | hne
    · rw [dslope_same]
      exact hK₁ z hz1
    have hmv : ‖g z - g c‖ ≤ K₁ * ‖z - c‖ :=
      (convex_closedBall (0 : ℂ) (R + 1)).norm_image_sub_le_of_norm_deriv_le
        (fun x _ ↦ hg x) hK₁ hc1 hz1
    rw [show g c = 0 from hc, sub_zero] at hmv
    rw [dslope_of_zero hc hne, norm_div, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))]
    exact hmv

section

variable (hg : Differentiable ℂ g)
  (hsum : Summable fun l : ↥(zeroSet g \ {a}) ↦ ‖pvCoeff f g a m l‖)

include hg hsum

/-- The series `pvSeries` converges everywhere. -/
theorem summable_pvSeries (z : ℂ) :
    Summable fun l : ↥(zeroSet g \ {a}) ↦ pvCoeff f g a m l * dslope g l z := by
  obtain ⟨K, hK⟩ := exists_norm_dslope_le hg (‖z‖ + 1)
  refine Summable.of_norm_bounded (hsum.mul_right K) fun l ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hK l l.property.1 z (by simp)) (norm_nonneg _)

/-- The series `pvSeries` is entire. -/
theorem differentiable_pvSeries : Differentiable ℂ (pvSeries f g a m) := by
  intro z
  obtain ⟨K, hK⟩ := exists_norm_dslope_le hg (‖z‖ + 1)
  have h : DifferentiableOn ℂ (pvSeries f g a m) (ball 0 (‖z‖ + 1)) := by
    refine differentiableOn_tsum_of_summable_norm (hsum.mul_right K)
      (fun l ↦ ((differentiable_dslope hg l).const_mul _).differentiableOn) isOpen_ball
      fun l w hw ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hK l l.property.1 w hw) (norm_nonneg _)
  exact h.differentiableAt (isOpen_ball.mem_nhds (by simp))

/-- `g G` is entire. -/
theorem differentiable_pvEntire : Differentiable ℂ (pvEntire f g a m) :=
  ((differentiable_dslope hg a).const_mul _).add
    (((differentiable_id.sub_const a).pow m).mul (differentiable_pvSeries hg hsum))

end

/-- `pvSeries` vanishes at `a`. -/
theorem pvSeries_self (ha : a ∈ zeroSet g) : pvSeries f g a m a = 0 := by
  refine (tsum_congr fun l ↦ ?_).trans tsum_zero
  have hne : a ≠ (l : ℂ) := fun h ↦ l.property.2 h.symm
  rw [dslope_of_zero l.property.1 hne, show g a = 0 from ha, zero_div, mul_zero]

/-- `g G` takes the values `f(λ)` on `Λ`. -/
theorem pvEntire_eq (hsimple : ∀ l ∈ zeroSet g, deriv g l ≠ 0) (ha : a ∈ zeroSet g) (hm : m ≠ 0)
    {b : ℂ} (hb : b ∈ zeroSet g) : pvEntire f g a m b = f b := by
  rcases eq_or_ne b a with rfl | hne
  · rw [pvEntire, sub_self, zero_pow hm, zero_mul, add_zero, dslope_same,
      div_mul_cancel₀ _ (hsimple b hb)]
  have hS : pvSeries f g a m b = pvCoeff f g a m b * deriv g b := by
    rw [pvSeries, tsum_eq_single (⟨b, hb, hne⟩ : ↥(zeroSet g \ {a})), dslope_same]
    intro l hl
    have hbl : b ≠ (l : ℂ) := fun h ↦ hl (Subtype.ext h.symm)
    rw [dslope_of_zero l.property.1 hbl, show g b = 0 from hb, zero_div, mul_zero]
  have h1 := hsimple b hb
  have h2 : (b - a) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hne)
  rw [pvEntire, dslope_of_zero ha hne, show g b = 0 from hb, zero_div, mul_zero, zero_add, hS,
    pvCoeff]
  field_simp

/-- `h` is entire. -/
theorem differentiable_pvRemainder (hg : Differentiable ℂ g) (hf : Differentiable ℂ f)
    (hsum : Summable fun l : ↥(zeroSet g \ {a}) ↦ ‖pvCoeff f g a m l‖)
    (hsimple : ∀ l ∈ zeroSet g, deriv g l ≠ 0) (ha : a ∈ zeroSet g) (hm : m ≠ 0) :
    Differentiable ℂ (pvRemainder f g a m) := by
  classical
  set u : ℂ → ℂ := fun w ↦ f w - pvEntire f g a m w with hu
  have hud : Differentiable ℂ u := hf.sub (differentiable_pvEntire hg hsum)
  intro z
  by_cases hz : g z = 0
  · have huz : u z = 0 := by rw [hu]; simp [pvEntire_eq hsimple ha hm hz]
    have hev : ∀ᶠ w in 𝓝[≠] z, g w ≠ 0 :=
      (hg z).hasDerivAt.eventually_ne (hsimple z hz)
    have heq : pvRemainder f g a m =ᶠ[𝓝 z] fun w ↦ dslope u z w / dslope g z w := by
      rw [eventually_nhdsWithin_iff] at hev
      filter_upwards [hev] with w hw
      rcases eq_or_ne w z with rfl | hne
      · simp [pvRemainder, hz, hu]
      have hgw : g w ≠ 0 := hw hne
      have h1 : w - z ≠ 0 := sub_ne_zero.2 hne
      rw [dslope_of_zero huz hne, dslope_of_zero hz hne]
      simp only [pvRemainder, hgw, ↓reduceIte, hu]
      field_simp
    refine (DifferentiableAt.div (differentiable_dslope hud z z) (differentiable_dslope hg z z)
      ?_).congr_of_eventuallyEq heq
    rw [dslope_same]
    exact hsimple z hz
  · have heq : pvRemainder f g a m =ᶠ[𝓝 z] fun w ↦ u w / g w := by
      filter_upwards [hg.continuous.continuousAt.eventually_ne hz] with w hw
      simp [pvRemainder, hw, hu]
    exact (DifferentiableAt.div (hud z) (hg z) hz).congr_of_eventuallyEq heq

/-- `f/g = G + h` off `Λ`. -/
theorem div_eq_add_pvRemainder {z : ℂ} (hz : g z ≠ 0) (ha : a ∈ zeroSet g) :
    f z / g z = f a / deriv g a / (z - a) +
      (z - a) ^ m * (∑' l : ↥(zeroSet g \ {a}), pvCoeff f g a m l / (z - l)) +
        pvRemainder f g a m z := by
  have hza : z ≠ a := by rintro rfl; exact hz ha
  have hS : pvSeries f g a m z =
      g z * ∑' l : ↥(zeroSet g \ {a}), pvCoeff f g a m l / (z - l) := by
    rw [pvSeries, ← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    have hzl : z ≠ (l : ℂ) := fun h ↦ hz (h ▸ l.property.1)
    rw [dslope_of_zero l.property.1 hzl]
    ring
  have h1 : z - a ≠ 0 := sub_ne_zero.2 hza
  have hh : pvRemainder f g a m z = (f z - pvEntire f g a m z) / g z := by
    simp [pvRemainder, hz]
  rw [hh, pvEntire, hS, dslope_of_zero ha hza]
  field_simp
  ring

/-! ## Growth of `h` -/

/-- `h(z) = o(|z - a|^m)`: off the discs `D(λ, ε r(λ))` this follows from the bound of `f/g` and
dominated convergence, and inside the discs from the maximum principle. -/
theorem isLittleO_pvRemainder (hg : Differentiable ℂ g) (hf : Differentiable ℂ f)
    (hsum : Summable fun l : ↥(zeroSet g \ {a}) ↦ ‖pvCoeff f g a m l‖)
    (hsimple : ∀ l ∈ zeroSet g, deriv g l ≠ 0) (ha : a ∈ zeroSet g) (hm : m ≠ 0)
    (hsum' : Summable fun l : ↥(zeroSet g \ {a}) ↦ (‖(l : ℂ) - a‖ ^ m)⁻¹)
    {r : ℂ → ℝ} (hr : ∀ z, 0 < r z) (hlip : ∀ z w, r z ≤ r w + dist z w)
    {δ : ℝ}
    (hsep : ∀ b ∈ zeroSet g, ∀ c ∈ zeroSet g, b ≠ c → δ * max (r b) (r c) ≤ dist b c)
    {M : ℝ} (hM : ∀ l ∈ zeroSet g, ‖f l / deriv g l‖ ≤ M * r l)
    {ε : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ / 2) (hε' : ε ≤ 1 / 12) {Cq : ℝ}
    (hq : ∀ z, (∀ l ∈ zeroSet g, ε * r l ≤ dist z l) → ‖f z / g z‖ ≤ Cq) :
    (fun z ↦ pvRemainder f g a m z) =o[cobounded ℂ] fun z ↦ (z - a) ^ m := by
  set S : Set ℂ := {z | ∀ l ∈ zeroSet g, ε * r l ≤ dist z l} with hS
  have hM0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (hM a ha)
    exact nonneg_of_mul_nonneg_left this (hr a)
  have hSg : ∀ z ∈ S, g z ≠ 0 := by
    intro z hz h0
    have := hz z h0
    rw [dist_self] at this
    exact (mul_pos hε (hr z)).not_ge this
  have hdist : Tendsto (fun z : ℂ ↦ ‖z - a‖) (cobounded ℂ) atTop :=
    tendsto_norm_cobounded_atTop.comp (tendsto_sub_const_cobounded a)
  have hinv : ∀ c : ℂ, Tendsto (fun z : ℂ ↦ (z - c)⁻¹) (cobounded ℂ) (𝓝 0) := fun c ↦
    tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded c)
  -- off the discs
  have hT : Tendsto (fun z ↦ ∑' l : ↥(zeroSet g \ {a}), pvCoeff f g a m l / (z - l))
      (cobounded ℂ ⊓ 𝓟 S) (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := cobounded ℂ ⊓ 𝓟 S)
      (f := fun z (l : ↥(zeroSet g \ {a})) ↦ pvCoeff f g a m l / (z - l)) (g := fun _ ↦ (0 : ℂ))
      (bound := fun l ↦ M / ε * (‖(l : ℂ) - a‖ ^ m)⁻¹) (hsum'.mul_left _) (fun l ↦ ?_) ?_
    · simpa using h
    · have h := (hinv l).const_mul (pvCoeff f g a m l)
      rw [mul_zero] at h
      exact (h.mono_left inf_le_left).congr fun z ↦ (div_eq_mul_inv _ _).symm
    · refine eventually_inf_principal.2 (Eventually.of_forall fun z hz l ↦ ?_)
      have h1 : ε * r l ≤ ‖z - l‖ := by rw [← dist_eq_norm]; exact hz l l.property.1
      have h2 : 0 < ‖z - (l : ℂ)‖ := (mul_pos hε (hr l)).trans_le h1
      have h3 : ‖f l / deriv g l‖ / ‖z - l‖ ≤ M / ε := by
        rw [div_le_div_iff₀ h2 hε]
        calc ‖f l / deriv g l‖ * ε ≤ M * r l * ε := by gcongr; exact hM l l.property.1
          _ = M * (ε * r l) := by ring
          _ ≤ M * ‖z - l‖ := by gcongr
      calc ‖pvCoeff f g a m l / (z - l)‖
          = ‖f l / deriv g l‖ / ‖z - l‖ * (‖(l : ℂ) - a‖ ^ m)⁻¹ := by
            rw [pvCoeff, norm_div, norm_div, norm_pow]
            ring
        _ ≤ M / ε * (‖(l : ℂ) - a‖ ^ m)⁻¹ := by gcongr
  have hout : Tendsto (fun z ↦ pvRemainder f g a m z / (z - a) ^ m)
      (cobounded ℂ ⊓ 𝓟 S) (𝓝 0) := by
    have h1 : Tendsto (fun z ↦ f z / g z / (z - a) ^ m) (cobounded ℂ ⊓ 𝓟 S) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun z ↦ Cq * ‖(z - a)⁻¹‖ ^ m)
        (eventually_inf_principal.2 (Eventually.of_forall fun z hz ↦ ?_)) ?_
      · rw [norm_div, norm_pow, norm_inv, inv_pow, ← div_eq_mul_inv]
        gcongr
        exact hq z hz
      · have h := (((hinv a).norm).pow m).const_mul Cq
        rw [norm_zero, zero_pow hm, mul_zero] at h
        exact h.mono_left inf_le_left
    have h2 : Tendsto (fun z ↦ f a / deriv g a * (z - a)⁻¹ ^ (m + 1))
        (cobounded ℂ ⊓ 𝓟 S) (𝓝 0) := by
      have h := ((hinv a).pow (m + 1)).const_mul (f a / deriv g a)
      rw [zero_pow (Nat.succ_ne_zero m), mul_zero] at h
      exact h.mono_left inf_le_left
    have h := (h1.sub h2).sub hT
    rw [sub_zero, sub_zero] at h
    refine h.congr' (eventually_inf_principal.2 (Eventually.of_forall fun z hz ↦ ?_))
    have hz' := hSg z hz
    have hza : z - a ≠ 0 := sub_ne_zero.2 fun h ↦ hz' (h ▸ ha)
    rw [div_eq_add_pvRemainder (f := f) (m := m) hz' ha, inv_pow, pow_succ]
    field_simp
    ring
  -- the maximum principle
  refine isLittleO_iff.2 fun η hη ↦ ?_
  have hη' : 0 < η / 2 ^ m := by positivity
  have hev : ∀ᶠ z in cobounded ℂ, z ∈ S →
      ‖pvRemainder f g a m z / (z - a) ^ m‖ < η / 2 ^ m := by
    rw [← eventually_inf_principal]
    exact (tendsto_zero_iff_norm_tendsto_zero.1 hout).eventually_lt_const hη'
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm.eventually_iff).1 hev
  have hbig : ∀ w ∈ S, max R ‖a‖ + ‖a‖ + 1 ≤ ‖w - a‖ →
      ‖pvRemainder f g a m w‖ ≤ η / 2 ^ m * ‖w - a‖ ^ m := by
    intro w hw h
    have hRw : R ≤ ‖w‖ := by
      have := norm_sub_le w a
      have := le_max_left R ‖a‖
      linarith
    have h1 := (hR hRw hw).le
    have h2 : 0 < ‖w - a‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hSg w hw (h ▸ ha))
    rwa [norm_div, norm_pow, div_le_iff₀ (pow_pos h2 m)] at h1
  filter_upwards [hdist.eventually_ge_atTop (2 * (max R ‖a‖ + ‖a‖ + 1) + r a)] with z hz
  have hra := hr a
  have hR0 : 0 ≤ max R ‖a‖ := (norm_nonneg a).trans (le_max_right _ _)
  have ha0 := norm_nonneg a
  rw [norm_pow]
  by_cases hzS : z ∈ S
  · refine (hbig z hzS (by linarith)).trans ?_
    gcongr
    exact div_le_self hη.le (one_le_pow₀ one_le_two)
  obtain ⟨l, hl, hzl⟩ : ∃ l ∈ zeroSet g, dist z l < ε * r l := by
    simpa [hS] using hzS
  have hrl := hr l
  have hsphere : ∀ w ∈ sphere l (ε * r l), w ∈ S := by
    intro w hw c hc
    rw [mem_sphere] at hw
    rcases eq_or_ne c l with rfl | hcl
    · exact hw.ge
    have h1 := hsep l hl c hc hcl.symm
    have h2 := dist_triangle_left l c w
    have h3 : ε * max (r l) (r c) ≤ δ / 2 * max (r l) (r c) := by
      gcongr
    have h4 : ε * r l ≤ ε * max (r l) (r c) := by gcongr; exact le_max_left _ _
    have h5 : ε * r c ≤ ε * max (r l) (r c) := by gcongr; exact le_max_right _ _
    linarith
  -- the points of the small disc are at a comparable distance from `a`
  have hza : ‖z - a‖ = dist z a := (dist_eq_norm z a).symm
  have hla : dist l a ≤ 2 * dist z a := by
    have h1 := hlip l a
    have h2 := dist_triangle_left l a z
    have h3 : ε * r l ≤ 1 / 12 * (r a + dist l a) := by gcongr
    linarith
  have hsmall : ε * r l ≤ dist z a / 4 := by
    have h1 := hlip l a
    have h3 : ε * r l ≤ 1 / 12 * (r a + dist l a) := by gcongr
    linarith
  have hbound : ∀ w ∈ sphere l (ε * r l),
      ‖pvRemainder f g a m w‖ ≤ η / 2 ^ m * (2 * ‖z - a‖) ^ m := by
    intro w hw
    have hwS := hsphere w hw
    rw [mem_sphere] at hw
    have h2 := dist_triangle w z a
    have h3 := dist_triangle_left z a w
    have h4 := dist_triangle_right w z l
    have hwa : ‖w - a‖ = dist w a := (dist_eq_norm w a).symm
    have hup : dist w a ≤ 2 * dist z a := by linarith
    refine (hbig w hwS (by linarith)).trans ?_
    rw [hwa, hza]
    gcongr
  have hmax : ‖pvRemainder f g a m z‖ ≤ η / 2 ^ m * (2 * ‖z - a‖) ^ m := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball l (ε * r l)) isBounded_ball
      (differentiable_pvRemainder hg hf hsum hsimple ha hm).diffContOnCl ?_
      (subset_closure (mem_ball.2 hzl))
    rw [frontier_ball l (mul_pos hε hrl).ne']
    exact hbound
  refine hmax.trans_eq ?_
  rw [mul_pow]
  field_simp

/-! ## The coefficients of `h` -/

/-- If `F = d + ∑_{j < m} c_j (w - a)^{j+1} + (w - a)^{m+1} Q(w)` near `a`, then
`F^{(k+1)}(a)/(k+1)! = c_k` for `k < m`. -/
theorem iteratedDeriv_div_factorial_eq {F Q : ℂ → ℂ} {d : ℂ} {c : ℕ → ℂ} (hQ : AnalyticAt ℂ Q a)
    (hF : F =ᶠ[𝓝 a] fun w ↦ d + (∑ j ∈ Finset.range m, c j * (w - a) ^ (j + 1)) +
      (w - a) ^ (m + 1) * Q w) {k : ℕ} (hk : k < m) :
    iteratedDeriv (k + 1) F a / ((k + 1).factorial : ℂ) = c k := by
  have hrem : AnalyticAt ℂ (fun w ↦ (w - a) ^ (m + 1) * Q w) a :=
    ((analyticAt_id.sub analyticAt_const).pow _).mul hQ
  have hord : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun w ↦ (w - a) ^ (m + 1) * Q w) a :=
    (natCast_le_analyticOrderAt hrem).2 ⟨Q, hQ, Eventually.of_forall fun w ↦ by simp⟩
  have h0 : iteratedDeriv (k + 1) (fun w ↦ (w - a) ^ (m + 1) * Q w) a = 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hrem).1 hord _ (by lia)
  have hpow : ∀ j : ℕ, iteratedDeriv (k + 1) (fun w : ℂ ↦ (w - a) ^ (j + 1)) a =
      if j = k then ((k + 1).factorial : ℂ) else 0 := by
    intro j
    rw [iteratedDeriv_comp_sub_const (k + 1) (fun w : ℂ ↦ w ^ (j + 1)) a]
    simp only [sub_self, iteratedDeriv_fun_pow_zero, Nat.add_right_cancel_iff]
    rcases eq_or_ne j k with rfl | h
    · simp
    · simp [h, h.symm]
  have hcd : ∀ j : ℕ, ContDiffAt ℂ (k + 1 : ℕ) (fun w : ℂ ↦ c j * (w - a) ^ (j + 1)) a :=
    fun j ↦ by fun_prop
  have hsumcd : ContDiffAt ℂ (k + 1 : ℕ)
      (fun w : ℂ ↦ ∑ j ∈ Finset.range m, c j * (w - a) ^ (j + 1)) a :=
    ContDiffAt.sum fun j _ ↦ hcd j
  have h1 : iteratedDeriv (k + 1) F a = c k * ((k + 1).factorial : ℂ) := by
    rw [hF.iteratedDeriv_eq, iteratedDeriv_fun_add (contDiffAt_const.add hsumcd) hrem.contDiffAt,
      h0, add_zero, iteratedDeriv_const_add k.succ_pos, iteratedDeriv_fun_sum fun j _ ↦ hcd j]
    simp only [iteratedDeriv_const_mul_field, hpow, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' (Finset.range m) k, ite_eq_left (Finset.mem_range.2 hk)]
  rw [h1, mul_div_cancel_right₀]
  exact_mod_cast (k + 1).factorial_ne_zero

/-- **The representation with the polynomial `h`.**  If `f/g` is bounded off the discs
`D(λ, ε r(λ))`, then for `z ∉ Λ`,
`f/g = d_a/(z - a) + (z - a)^m ∑_{λ ≠ a} d_λ (λ - a)^{-m}/(z - λ)`
`+ ∑_{k = 1}^m laurentCoeff f g a k (z - a)^{k-1}`. -/
theorem div_eq_series_add_sum (hg : Differentiable ℂ g) (hf : Differentiable ℂ f)
    (hsum : Summable fun l : ↥(zeroSet g \ {a}) ↦ ‖pvCoeff f g a m l‖)
    (hsimple : ∀ l ∈ zeroSet g, deriv g l ≠ 0) (ha : a ∈ zeroSet g) (hm : m ≠ 0)
    (hsum' : Summable fun l : ↥(zeroSet g \ {a}) ↦ (‖(l : ℂ) - a‖ ^ m)⁻¹)
    {r : ℂ → ℝ} (hr : ∀ z, 0 < r z) (hlip : ∀ z w, r z ≤ r w + dist z w)
    {δ : ℝ}
    (hsep : ∀ b ∈ zeroSet g, ∀ c ∈ zeroSet g, b ≠ c → δ * max (r b) (r c) ≤ dist b c)
    {M : ℝ} (hM : ∀ l ∈ zeroSet g, ‖f l / deriv g l‖ ≤ M * r l)
    {ε : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ / 2) (hε' : ε ≤ 1 / 12) {Cq : ℝ}
    (hq : ∀ z, (∀ l ∈ zeroSet g, ε * r l ≤ dist z l) → ‖f z / g z‖ ≤ Cq)
    {z : ℂ} (hz : g z ≠ 0) :
    f z / g z = f a / deriv g a / (z - a) +
      (z - a) ^ m * (∑' l : ↥(zeroSet g \ {a}), pvCoeff f g a m l / (z - l)) +
        ∑ j ∈ Finset.range m, laurentCoeff f g a (j + 1) * (z - a) ^ j := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_succ_of_ne_zero hm
  have ho := isLittleO_pvRemainder hg hf hsum hsimple ha hm hsum' hr hlip hsep hM hε hεδ hε' hq
  have hhd := differentiable_pvRemainder hg hf hsum hsimple ha hm
  have ho' : (fun w ↦ pvRemainder f g a (n + 1) (w + a)) =o[cobounded ℂ] (· ^ (n + 1)) := by
    have htend : Tendsto (fun w : ℂ ↦ w + a) (cobounded ℂ) (cobounded ℂ) := by
      simpa only [sub_neg_eq_add] using tendsto_sub_const_cobounded (-a)
    exact (ho.comp_tendsto htend).congr_right fun w ↦ by simp
  obtain ⟨p, hp, hpe⟩ := (hhd.comp (differentiable_id.add_const a)
    ).exists_eq_polynomial_eval_of_isLittleO_pow ho'
  have hpoly : ∀ w, pvRemainder f g a (n + 1) w =
      ∑ j ∈ Finset.range (n + 1), p.coeff j * (w - a) ^ j := by
    intro w
    have h := congrFun hpe (w - a)
    simp only [Function.comp_apply, id_eq, sub_add_cancel] at h
    rw [h, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  have hcoeff : ∀ j < n + 1, laurentCoeff f g a (j + 1) = p.coeff j := by
    intro j hj
    have hS := differentiable_pvSeries (f := f) (m := n + 1) hg hsum
    have hda : dslope g a a ≠ 0 := by rw [dslope_same]; exact hsimple a ha
    have hQ : AnalyticAt ℂ
        (fun w ↦ dslope (pvSeries f g a (n + 1)) a w / dslope g a w) a :=
      ((hS.analyticAt a).dslope a).div ((hg.analyticAt a).dslope a) hda
    refine iteratedDeriv_div_factorial_eq (d := f a / deriv g a) hQ ?_ hj
    have hev : ∀ᶠ w in 𝓝[≠] a, g w ≠ 0 := (hg a).hasDerivAt.eventually_ne (hsimple a ha)
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with w hw
    rcases eq_or_ne w a with rfl | hne
    · simp
    have hgw : g w ≠ 0 := hw hne
    have h1 : w - a ≠ 0 := sub_ne_zero.2 hne
    have hT : pvSeries f g a (n + 1) w =
        g w * ∑' l : ↥(zeroSet g \ {a}), pvCoeff f g a (n + 1) l / (w - l) := by
      rw [pvSeries, ← tsum_mul_left]
      refine tsum_congr fun l ↦ ?_
      have hwl : w ≠ (l : ℂ) := fun h ↦ hgw (h ▸ l.property.1)
      rw [dslope_of_zero l.property.1 hwl]
      ring
    have hF : f w / dslope g a w = (w - a) * (f w / g w) := by
      rw [dslope_of_zero ha hne]
      field_simp
    have hsum1 : ∑ j ∈ Finset.range (n + 1), p.coeff j * (w - a) ^ (j + 1) =
        (w - a) * pvRemainder f g a (n + 1) w := by
      rw [hpoly w, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hF, div_eq_add_pvRemainder (f := f) (m := n + 1) hgw ha, hsum1,
      dslope_of_zero (pvSeries_self ha) hne, dslope_of_zero ha hne, hT]
    field_simp
    ring
  rw [div_eq_add_pvRemainder (f := f) (m := n + 1) hz ha, hpoly z]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hcoeff j (Finset.mem_range.1 hj)]

end FockTraces
