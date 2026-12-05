module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López,
   "Rotational $K^\alpha$-translators in Minkowski space", arXiv:2202.06131,
   https://arxiv.org/abs/2202.06131. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06131.LightlikeAxisTranslators

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Timelike Rotational `K^α`-Translators and Lightlike Extension with Lightlike Axis

Formalizes Section 4.3 (`main.tex` lines 654–698) of Aydin–López (`arXiv:2202.06131`), classifying
timelike rotational $K^\alpha$-translators in $\mathbb{R}_1^3$ with lightlike rotation axis
$\mathbb{R}(e_2 + e_3)$ (`\eqref{p3}`):
- Theorem 4.11: `lightlikeAxisTimelikeDerivHalf`,
  `lightlikeAxisTimelikeDerivGen`, `timelike_lightlikeAxis_classification`, and maximal-domain
  existence (`isTimelikeKAlphaTranslatorOn_lightlikeAxis_half`,
  `isTimelikeKAlphaTranslatorOn_lightlikeAxis_lt_half`,
  `isTimelikeKAlphaTranslatorOn_lightlikeAxis_not_mem_Icc`).
- Lightlike-degeneration extension (`0 < \alpha < 1/2`, `main.tex` line 692):
  `lightlikeAxis_timelike_spacelike_gluing`.
- Corollary 4.12: `isTimelikeKAlphaTranslatorOn_lightlikeAxis_quarter`
  ($\alpha = 1/4$, $f(r) = c_0 + \frac{4}{3} r^3 - m r$ on $(0, \sqrt{m}/2)$ for $m > 0$).

## Main declarations

- `lightlikeAxisTimelikeDerivHalf`, `lightlikeAxisTimelikeDerivGen`
- `timelike_lightlikeAxis_classification`, `isTimelikeKAlphaTranslatorOn_lightlikeAxis_half`,
  `isTimelikeKAlphaTranslatorOn_lightlikeAxis_lt_half`,
  `isTimelikeKAlphaTranslatorOn_lightlikeAxis_not_mem_Icc`
- `lightlikeAxis_timelike_spacelike_gluing`
- `isTimelikeKAlphaTranslatorOn_lightlikeAxis_quarter`,
  `timelike_lightlikeAxis_quarter_classification`

## Source correspondence

- `main.tex` (`arXiv:2202.06131`), Section 4.3 (lines 654–698).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Interval Topology Filter

namespace Papers.arxiv_2202_06131

/-! ### 1. Theorem 4.11: Timelike Translators with Lightlike Axis -/

/-- Derivative integrand `-m exp(-4 r²)` for timelike rotational `K^(1/2)`-translators with
lightlike axis (`main.tex` lines 665, 676). -/
noncomputable def lightlikeAxisTimelikeDerivHalf (m r : ℝ) : ℝ :=
  -m * Real.exp (-4 * r ^ 2)

theorem lightlikeAxisTimelikeDerivHalf_def (m r : ℝ) :
    lightlikeAxisTimelikeDerivHalf m r = -m * Real.exp (-4 * r ^ 2) := rfl

/-- Derivative integrand `-(2(2α - 1)/α r² + m)^(2α/(1 - 2α))` for timelike rotational
`K^α`-translators with lightlike axis (`main.tex` lines 666, 678). -/
noncomputable def lightlikeAxisTimelikeDerivGen (α m r : ℝ) : ℝ :=
  -((2 * (2 * α - 1) / α * r ^ 2 + m) ^ (2 * α / (1 - 2 * α)))

theorem lightlikeAxisTimelikeDerivGen_def (α m r : ℝ) :
    lightlikeAxisTimelikeDerivGen α m r =
      -((2 * (2 * α - 1) / α * r ^ 2 + m) ^ (2 * α / (1 - 2 * α))) := rfl

private lemma lightlikeAxis_timelike_ode {α a b t₁ t₂ : ℝ} {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (hα : α ≠ 0) (ha : 0 ≤ a) (ht : t₁ < t₂)
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hsol : IsTimelikeKAlphaTranslatorOn α ![0, -1, -1] (rotLightlikeAxisParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo t₁ t₂}) :
    (∀ r ∈ Set.Ioo a b, 0 < -deriv f r) ∧
      ∀ r ∈ Set.Ioo a b,
        (-deriv f r) ^ (-(4 * α - 1) / (2 * α)) * deriv (fun t ↦ -deriv f t) r = -8 * r := by
  let t₀ : ℝ := (t₁ + t₂) / 2
  have ht₀ : t₀ ∈ Set.Ioo t₁ t₂ := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have htm : ∀ r ∈ Set.Ioo a b, deriv f r < 0 := fun r hr ↦
    (rotLightlikeAxis_timelike_iff (x := ![r, t₀])
      (hf1.differentiableAt (isOpen_Ioo.mem_nhds hr))
      (ne_of_gt (lt_of_le_of_lt ha hr.1))).mp (hsol ![r, t₀] ⟨hr, ht₀⟩).1
  refine ⟨fun r hr ↦ neg_pos.mpr (htm r hr), fun r hr ↦ ?_⟩
  have hr_ne : r ≠ 0 := ne_of_gt (lt_of_le_of_lt ha hr.1)
  have hf_nhds : ∀ᶠ s in nhds r, DifferentiableAt ℝ f s :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦
      hf1.differentiableAt (isOpen_Ioo.mem_nhds hs)
  have hf2_at := hf2.differentiableAt (isOpen_Ioo.mem_nhds hr)
  obtain ⟨_, _, hunit, hKpos, htr⟩ := hsol ![r, t₀] ⟨hr, ht₀⟩
  have huniq := (rotLightlikeAxis_unitNormal_eq_pos_or_neg
    (x := ![r, t₀]) hf_nhds.self_of_nhds hr_ne hunit).2 (htm r hr)
  have hKc : PseudoEuclidean.gaussCurv minkowski3Sign
      (rotLightlikeAxisParam f) N ![r, t₀] =
      deriv (deriv f) r / (8 * r * deriv f r ^ 2) := by
    rw [gaussCurv_eq_of_unitNormal_eq_or_neg huniq]
    exact rotLightlikeAxis_gaussCurv_timelike (x := ![r, t₀]) hf_nhds hf2_at hr_ne (htm r hr)
  rw [hKc] at hKpos htr
  have hw_pos : 0 < -deriv f r := neg_pos.mpr (htm r hr)
  have hsq_pos : 0 < Real.sqrt (-deriv f r) := Real.sqrt_pos.mpr hw_pos
  have hinner_val : minkowski3Inner (rotLightlikeAxisTimelikeNormal f ![r, t₀]) ![0, -1, -1] =
      1 / Real.sqrt (-deriv f r) := by
    rw [minkowski3Inner_timelikeNormal]; simp; field_simp [ne_of_gt hsq_pos]; ring
  have heq : (deriv (deriv f) r / (8 * r * deriv f r ^ 2)) ^ α = 1 / Real.sqrt (-deriv f r) := by
    rcases huniq with hpos | hneg
    · rwa [hpos, hinner_val] at htr
    · exfalso; rw [hneg, minkowski3Inner_neg_left, hinner_val] at htr
      have hpow_pos := Real.rpow_pos_of_pos hKpos α
      have hneg_rhs : -(1 / Real.sqrt (-deriv f r)) < 0 := neg_lt_zero.mpr (one_div_pos.mpr hsq_pos)
      linarith
  have hK_pow : deriv (deriv f) r / (8 * r * deriv f r ^ 2) = (-deriv f r) ^ (-(1 / (2 * α))) := by
    calc deriv (deriv f) r / (8 * r * deriv f r ^ 2)
        = (((deriv (deriv f) r / (8 * r * deriv f r ^ 2)) ^ α)) ^ α⁻¹ :=
          (Real.rpow_rpow_inv (le_of_lt hKpos) hα).symm
      _ = ((-deriv f r) ^ (-(1 / 2 : ℝ))) ^ α⁻¹ := by
          rw [heq, Real.sqrt_eq_rpow, one_div, Real.rpow_neg (le_of_lt hw_pos)]
      _ = (-deriv f r) ^ (-(1 / (2 * α))) := by
          rw [← Real.rpow_mul (le_of_lt hw_pos)]; congr 1; field_simp [hα]
  have hf''_eq : deriv (deriv f) r =
      (-deriv f r) ^ (-(1 / (2 * α))) * (8 * r * (-deriv f r) ^ 2) := by
    have h1 := (div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hr_ne)
      (pow_ne_zero 2 (ne_of_lt (htm r hr))))).mp hK_pow
    rwa [show deriv f r ^ 2 = (-deriv f r) ^ 2 by ring] at h1
  rw [show deriv (fun t ↦ -deriv f t) r = -deriv (deriv f) r from hf2_at.hasDerivAt.neg.deriv,
    hf''_eq, show (-deriv f r) ^ 2 = (-deriv f r) ^ (2 : ℝ) by norm_cast]
  calc (-deriv f r) ^ (-(4 * α - 1) / (2 * α)) *
        -((-deriv f r) ^ (-(1 / (2 * α))) * (8 * r * (-deriv f r) ^ (2 : ℝ)))
      = (-8 * r) * ((-deriv f r) ^ (-(4 * α - 1) / (2 * α)) *
          (-deriv f r) ^ (-(1 / (2 * α))) * (-deriv f r) ^ (2 : ℝ)) := by ring
    _ = (-8 * r) * (-deriv f r) ^ (-(4 * α - 1) / (2 * α) + -(1 / (2 * α)) + 2) := by
        rw [← Real.rpow_add hw_pos, ← Real.rpow_add hw_pos]
    _ = -8 * r := by
        have hexp : -(4 * α - 1) / (2 * α) + -(1 / (2 * α)) + 2 = 0 := by field_simp [hα]; ring
        rw [hexp, Real.rpow_zero, mul_one]

/-- **Theorem 4.11 (, necessity & maximal domain)**: Every timelike rotational
`K^α`-translator with lightlike rotation axis `ℝ (e₂ + e₃)` (`α ≠ 0`, `0 ≤ a < b`, `t₁ < t₂`)
has generating curve `f(r) = c₀ + ∫_{(a+b)/2}^r φ(t) dt` given by
`lightlikeAxisTimelikeDerivHalf` (`m > 0`, domain `(0, ∞)`) for `α = 1/2`, or
`lightlikeAxisTimelikeDerivGen` for `α ≠ 1/2`, with `(a, b)` contained in the maximal domain:
- `0 < α < 1/2`: `(0, √(α / (2 * (1 - 2 * α)) * m))` with `m > 0`;
- `α ∉ [0, 1/2]`: `(0, ∞)` if `m ≥ 0`, or `(√(α / (2 * (1 - 2 * α)) * m), ∞)` if `m < 0`. -/
theorem timelike_lightlikeAxis_classification {α a b t₁ t₂ : ℝ} (hα : α ≠ 0)
    (ha : 0 ≤ a) (hab : a < b) (ht : t₁ < t₂) {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hsol : IsTimelikeKAlphaTranslatorOn α ![0, -1, -1] (rotLightlikeAxisParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo t₁ t₂}) :
    (α = 1 / 2 →
      ∃ m > 0, ∃ c₀ : ℝ, ∀ r ∈ Set.Ioo a b,
        f r = c₀ + ∫ t in ((a + b) / 2)..r, lightlikeAxisTimelikeDerivHalf m t) ∧
    (0 < α ∧ α < 1 / 2 →
      ∃ m > 0, b ≤ Real.sqrt (α / (2 * (1 - 2 * α)) * m) ∧
        ∃ c₀ : ℝ, ∀ r ∈ Set.Ioo a b,
          f r = c₀ + ∫ t in ((a + b) / 2)..r, lightlikeAxisTimelikeDerivGen α m t) ∧
    (α < 0 ∨ 1 / 2 < α →
      ∃ m : ℝ,
        (0 ≤ m ∨ (m < 0 ∧ Real.sqrt (α / (2 * (1 - 2 * α)) * m) ≤ a)) ∧
        ∃ c₀ : ℝ, ∀ r ∈ Set.Ioo a b,
          f r = c₀ + ∫ t in ((a + b) / 2)..r, lightlikeAxisTimelikeDerivGen α m t) := by
  obtain ⟨hw_pos, hode⟩ := lightlikeAxis_timelike_ode hα ha ht hf1 hf2 hsol
  have hw_diff : DifferentiableOn ℝ (fun t ↦ -deriv f t) (Set.Ioo a b) := hf2.neg
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hmid_pos : 0 < (a + b) / 2 := lt_of_le_of_lt ha hmid.1
  have hgen : ∀ (hα2 : α ≠ 1 / 2),
      ∃ m : ℝ, (∀ r ∈ Set.Ioo a b, 0 < 2 * (2 * α - 1) / α * r ^ 2 + m) ∧
        ∃ c₀ : ℝ, ∀ r ∈ Set.Ioo a b,
          f r = c₀ + ∫ t in ((a + b) / 2)..r, lightlikeAxisTimelikeDerivGen α m t := by
    intro hα2
    have h12α : 1 - 2 * α ≠ 0 := by intro h; apply hα2; linarith
    obtain ⟨m, hm_sol⟩ := solve_rpow_ode_exponent
      (div_ne_zero h12α (mul_ne_zero two_ne_zero hα)) hab hw_diff hw_pos fun r hr ↦ by
        have h0 := hode r hr
        rwa [show -(4 * α - 1) / (2 * α) = (1 - 2 * α) / (2 * α) - 1 by field_simp [hα]; ring]
          at h0
    have hhid : ∀ r : ℝ,
        m + (1 - 2 * α) / (2 * α) * (-8) / 2 * r ^ 2 = 2 * (2 * α - 1) / α * r ^ 2 + m := fun r ↦ by
      field_simp [hα]; ring
    have hQ_pos : ∀ r ∈ Set.Ioo a b, 0 < 2 * (2 * α - 1) / α * r ^ 2 + m := fun r hr ↦ by
      have h0 := (hm_sol r hr).1; rw [hhid] at h0; exact h0
    have hderiv : ∀ r ∈ Set.Ioo a b, deriv f r = lightlikeAxisTimelikeDerivGen α m r :=
      fun r hr ↦ by
      have h0 := (hm_sol r hr).2
      rw [inv_div] at h0
      rw [lightlikeAxisTimelikeDerivGen, ← hhid]; linarith
    obtain ⟨c₀, hc₀⟩ := exists_integral_eq_of_deriv_eq hmid hf1
      (ContinuousOn.neg (ContinuousOn.rpow_const (by fun_prop) fun r hr ↦
        Or.inl (ne_of_gt (hQ_pos r hr)))) hderiv
    exact ⟨m, hQ_pos, c₀, hc₀⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hα_half
    obtain ⟨m, hm_pos, hm_eq⟩ := solve_rpow_ode_half hab hw_diff hw_pos fun r hr ↦ by
      have h0 := hode r hr; rwa [show -(4 * α - 1) / (2 * α) = -1 by rw [hα_half]; norm_num] at h0
    have hderiv : ∀ r ∈ Set.Ioo a b, deriv f r = lightlikeAxisTimelikeDerivHalf m r := fun r hr ↦ by
      have h0 := hm_eq r hr
      rw [lightlikeAxisTimelikeDerivHalf, show -4 * r ^ 2 = -8 * r ^ 2 / 2 by ring]; linarith
    obtain ⟨c₀, hc₀⟩ := exists_integral_eq_of_deriv_eq hmid hf1
      (by unfold lightlikeAxisTimelikeDerivHalf; fun_prop) hderiv
    exact ⟨m, hm_pos, c₀, hc₀⟩
  · rintro ⟨hα_pos, hα_half⟩
    have h12α : 1 - 2 * α ≠ 0 := by linarith
    obtain ⟨m, hQ_pos, c₀, hc₀⟩ := hgen (ne_of_lt hα_half)
    have hc_neg : 2 * (2 * α - 1) / α < 0 := div_neg_of_neg_of_pos (by linarith) hα_pos
    have hcoeff_pos : 0 < α / (2 * (1 - 2 * α)) := div_pos hα_pos (by linarith)
    have hpos_coeff : 0 < 2 * (1 - 2 * α) / α := div_pos (by linarith) hα_pos
    have hm_pos : 0 < m := by
      have h1 := hQ_pos _ hmid
      have h2 := mul_neg_of_neg_of_pos hc_neg (sq_pos_of_pos hmid_pos)
      linarith
    refine ⟨m, hm_pos, le_of_not_gt fun hgt ↦ ?_, c₀, hc₀⟩
    let B := Real.sqrt (α / (2 * (1 - 2 * α)) * m)
    let r₁ := (max a B + b) / 2
    have hmax : max a B < b := max_lt hab hgt
    have hr₁ : r₁ ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_lt (le_max_left a B) (by dsimp [r₁]; linarith), by dsimp [r₁]; linarith⟩
    have hr₁_gt : Real.sqrt (-(-m) / (2 * (1 - 2 * α) / α)) < r₁ := by
      have harg : -(-m) / (2 * (1 - 2 * α) / α) = α / (2 * (1 - 2 * α)) * m := by
        field_simp [ne_of_gt hα_pos, h12α]
      rw [harg]; exact lt_of_le_of_lt (le_max_right a B) (by dsimp [r₁]; linarith)
    have h1 := quad_pos_of_gt_sqrt hpos_coeff (neg_lt_zero.mpr hm_pos)
      (lt_of_le_of_lt ha hr₁.1) hr₁_gt
    have h2 : 2 * (1 - 2 * α) / α * r₁ ^ 2 + -m = -(2 * (2 * α - 1) / α * r₁ ^ 2 + m) := by
      field_simp [ne_of_gt hα_pos]; ring
    linarith [hQ_pos r₁ hr₁]
  · intro hα_out
    have h12α : 1 - 2 * α ≠ 0 := by rcases hα_out with h | h <;> linarith
    have h2α : 2 * α - 1 ≠ 0 := by rcases hα_out with h | h <;> linarith
    obtain ⟨m, hQ_pos, c₀, hc₀⟩ := hgen (by rcases hα_out with h | h <;> linarith)
    refine ⟨m, ?_, c₀, hc₀⟩
    by_cases hm_neg : m < 0
    · right; refine ⟨hm_neg, le_of_not_gt fun hlt_a ↦ ?_⟩
      let B := Real.sqrt (α / (2 * (1 - 2 * α)) * m)
      let r₁ := (a + min b B) / 2
      have hr₁ : r₁ ∈ Set.Ioo a b :=
        ⟨by dsimp [r₁]; linarith [lt_min hab hlt_a], by dsimp [r₁]; linarith [min_le_left b B]⟩
      have hr₁_lt : r₁ < Real.sqrt (-m / (2 * (2 * α - 1) / α)) := by
        have harg : α / (2 * (1 - 2 * α)) * m = -m / (2 * (2 * α - 1) / α) := by
          rw [div_div_eq_mul_div, show 2 * (1 - 2 * α) = -(2 * (2 * α - 1)) by ring, div_neg]
          ring
        rw [← harg]; dsimp [r₁]; linarith [min_le_right b B]
      have h1 := quad_pos_of_lt_sqrt (c := 2 * (2 * α - 1) / α) (by
          rcases hα_out with h | h
          · exact div_pos_of_neg_of_neg (by linarith) h
          · exact div_pos (by linarith) (by linarith))
        (neg_pos.mpr hm_neg) (lt_of_le_of_lt ha hr₁.1) hr₁_lt
      linarith [hQ_pos r₁ hr₁]
    · push Not at hm_neg; exact Or.inl hm_neg

/-! ### 2. Sufficiency & Maximal-Domain Existence for Theorem 4.11 -/

private lemma isTimelikeKAlphaTranslatorOn_lightlikeAxis_of_deriv_eq {α : ℝ}
    {S : Set ℝ} (hS_open : IsOpen S) (hS_pos : ∀ r ∈ S, 0 < r)
    {φ f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f S)
    (hf'_eq : ∀ r ∈ S, deriv f r = φ r)
    (hφ_diff : DifferentiableOn ℝ φ S)
    (hφ_neg : ∀ r ∈ S, φ r < 0)
    (hφ_ode : ∀ r ∈ S,
      0 < deriv φ r / (8 * r * φ r ^ 2) ∧
        (deriv φ r / (8 * r * φ r ^ 2)) ^ α = 1 / Real.sqrt (-φ r)) :
    DifferentiableOn ℝ (deriv f) S ∧
      ∀ t₁ t₂ : ℝ, IsTimelikeKAlphaTranslatorOn α ![0, -1, -1]
        (rotLightlikeAxisParam f) (rotLightlikeAxisTimelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ S ∧ x 1 ∈ Set.Ioo t₁ t₂} := by
  have hf'_diff : DifferentiableOn ℝ (deriv f) S := hφ_diff.congr hf'_eq
  refine ⟨hf'_diff, fun t₁ t₂ x hx ↦ ?_⟩
  obtain ⟨hr, _⟩ := hx
  have hr_ne : x 0 ≠ 0 := ne_of_gt (hS_pos (x 0) hr)
  have hf_nhds : ∀ᶠ r in nhds (x 0), DifferentiableAt ℝ f r :=
    Filter.eventually_of_mem (hS_open.mem_nhds hr) fun r hrm ↦
      hf_diff.differentiableAt (hS_open.mem_nhds hrm)
  have hf0 : DifferentiableAt ℝ f (x 0) := hf_nhds.self_of_nhds
  have hf2 : DifferentiableAt ℝ (deriv f) (x 0) := hf'_diff.differentiableAt (hS_open.mem_nhds hr)
  have hf''_eq : deriv (deriv f) (x 0) = deriv φ (x 0) :=
    ((hφ_diff.differentiableAt (hS_open.mem_nhds hr)).hasDerivAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hS_open.mem_nhds hr) hf'_eq)).deriv
  have htm : deriv f (x 0) < 0 := by rw [hf'_eq (x 0) hr]; exact hφ_neg (x 0) hr
  have htm_surf : IsTimelikeSurfaceAt (rotLightlikeAxisParam f) x :=
    (rotLightlikeAxis_timelike_iff hf0 hr_ne).mpr htm
  have hK_eq : PseudoEuclidean.gaussCurv minkowski3Sign (rotLightlikeAxisParam f)
      (rotLightlikeAxisTimelikeNormal f) x = deriv φ (x 0) / (8 * x 0 * φ (x 0) ^ 2) := by
    rw [rotLightlikeAxis_gaussCurv_timelike hf_nhds hf2 hr_ne htm, hf'_eq (x 0) hr, hf''_eq]
  obtain ⟨hK_pos, hK_pow⟩ := hφ_ode (x 0) hr
  refine ⟨htm_surf, htm_surf.isNonDegenerateAt,
    (rotLightlikeAxisTimelikeNormal_isUnitNormalAt hf0 htm).1, by rwa [hK_eq], ?_⟩
  rw [hK_eq, hK_pow, minkowski3Inner_timelikeNormal, hf'_eq (x 0) hr]
  have hsq_ne : Real.sqrt (-φ (x 0)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr (hφ_neg (x 0) hr)))
  simp; field_simp [hsq_ne]; ring

private lemma lightlikeAxisTimelikeDerivGen_ode {α m : ℝ} {S : Set ℝ}
    (hα : α ≠ 0) (hα2 : α ≠ 1 / 2) (hS_pos : ∀ r ∈ S, 0 < r)
    (hQ_pos : ∀ r ∈ S, 0 < 2 * (2 * α - 1) / α * r ^ 2 + m) :
    DifferentiableOn ℝ (lightlikeAxisTimelikeDerivGen α m) S ∧
      (∀ r ∈ S, lightlikeAxisTimelikeDerivGen α m r < 0) ∧
      ∀ r ∈ S,
        0 < deriv (lightlikeAxisTimelikeDerivGen α m) r /
          (8 * r * lightlikeAxisTimelikeDerivGen α m r ^ 2) ∧
        (deriv (lightlikeAxisTimelikeDerivGen α m) r /
          (8 * r * lightlikeAxisTimelikeDerivGen α m r ^ 2)) ^ α =
          1 / Real.sqrt (-lightlikeAxisTimelikeDerivGen α m r) := by
  have h12α : 1 - 2 * α ≠ 0 := by intro h; apply hα2; linarith
  let q : ℝ := 2 * α / (1 - 2 * α)
  have hφ_at : ∀ r ∈ S,
      HasDerivAt (lightlikeAxisTimelikeDerivGen α m)
        (8 * r * (2 * (2 * α - 1) / α * r ^ 2 + m) ^ (q - 1)) r := fun r hr ↦ by
    have hQ_at : HasDerivAt (fun t : ℝ ↦ 2 * (2 * α - 1) / α * t ^ 2 + m)
        (4 * (2 * α - 1) / α * r) r := by
      convert ((hasDerivAt_sq_real r).const_mul (2 * (2 * α - 1) / α)).add_const m using 1; ring
    refine ((hQ_at.rpow_const (p := q) (Or.inl (ne_of_gt (hQ_pos r hr)))).neg).congr_deriv ?_
    dsimp [q]; field_simp [hα, h12α]; ring
  refine ⟨fun r hr ↦ (hφ_at r hr).differentiableAt.differentiableWithinAt,
    fun r hr ↦ neg_lt_zero.mpr (Real.rpow_pos_of_pos (hQ_pos r hr) _), fun r hr ↦ ?_⟩
  let Q := 2 * (2 * α - 1) / α * r ^ 2 + m
  have hQp : 0 < Q := hQ_pos r hr
  have hval : lightlikeAxisTimelikeDerivGen α m r = -(Q ^ q) := rfl
  have hquot : deriv (lightlikeAxisTimelikeDerivGen α m) r /
      (8 * r * lightlikeAxisTimelikeDerivGen α m r ^ 2) = Q ^ (-(1 / (1 - 2 * α))) := by
    rw [(hφ_at r hr).deriv, hval, neg_sq]
    have hsq_rpow : (Q ^ q) ^ 2 = Q ^ (2 * q) := by
      rw [← Real.rpow_natCast (Q ^ q), ← Real.rpow_mul (le_of_lt hQp)]; push_cast; ring_nf
    calc 8 * r * Q ^ (q - 1) / (8 * r * (Q ^ q) ^ 2)
        = (8 * r / (8 * r)) * (Q ^ (q - 1) / Q ^ (2 * q)) := by rw [hsq_rpow]; ring
      _ = Q ^ ((q - 1) + -(2 * q)) := by
          rw [div_self (mul_ne_zero (by norm_num) (ne_of_gt (hS_pos r hr))), one_mul,
            div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hQp), ← Real.rpow_add hQp]
      _ = Q ^ (-(1 / (1 - 2 * α))) := by congr 1; dsimp [q]; field_simp [h12α]; ring
  refine ⟨by rw [hquot]; exact Real.rpow_pos_of_pos hQp _, ?_⟩
  rw [hquot, hval, neg_neg, Real.sqrt_eq_rpow, one_div ((Q ^ q) ^ _),
    ← Real.rpow_mul (le_of_lt hQp), ← Real.rpow_mul (le_of_lt hQp), ← Real.rpow_neg (le_of_lt hQp)]
  congr 1; dsimp [q]; field_simp [hα, h12α]

/-- **Theorem 4.11 (, maximal-domain existence for `α = 1/2`)**: for every
`m > 0`, `r₀ > 0`, and `c₀ ∈ ℝ`, `f(r) = c₀ + ∫_{r₀}^r (-m exp(-4 t²)) dt` defines a timelike
rotational `K^{1/2}`-translator with lightlike axis on `(0, ∞) × (t₁, t₂)`. -/
theorem isTimelikeKAlphaTranslatorOn_lightlikeAxis_half {m r₀ c₀ : ℝ}
    (hm : 0 < m) (hr₀ : r₀ ∈ Set.Ioi 0) :
    let f : ℝ → ℝ := fun r ↦ c₀ + ∫ t in r₀..r, lightlikeAxisTimelikeDerivHalf m t
    DifferentiableOn ℝ f (Set.Ioi 0) ∧
      DifferentiableOn ℝ (deriv f) (Set.Ioi 0) ∧
      (∀ r ∈ Set.Ioi 0, deriv f r = lightlikeAxisTimelikeDerivHalf m r) ∧
      ∀ t₁ t₂ : ℝ, IsTimelikeKAlphaTranslatorOn (1 / 2) ![0, -1, -1]
        (rotLightlikeAxisParam f) (rotLightlikeAxisTimelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioi 0 ∧ x 1 ∈ Set.Ioo t₁ t₂} := by
  intro f
  have hcont : Continuous (lightlikeAxisTimelikeDerivHalf m) := by
    unfold lightlikeAxisTimelikeDerivHalf; fun_prop
  obtain ⟨hf_diff, hf'_eq⟩ :=
    exists_integral_eq_of_deriv_eq_open isOpen_Ioi (convex_Ioi 0) hr₀ hcont.continuousOn c₀
  have hφ_at : ∀ r : ℝ,
      HasDerivAt (lightlikeAxisTimelikeDerivHalf m)
        (-8 * r * lightlikeAxisTimelikeDerivHalf m r) r := fun r ↦ by
    refine (((hasDerivAt_sq_real r).const_mul (-4)).exp.const_mul (-m)).congr_deriv ?_
    dsimp [lightlikeAxisTimelikeDerivHalf]; ring
  obtain ⟨hf'_diff, htrans⟩ := isTimelikeKAlphaTranslatorOn_lightlikeAxis_of_deriv_eq
    isOpen_Ioi (fun _ hr ↦ hr) hf_diff hf'_eq
    (fun r _ ↦ (hφ_at r).differentiableAt.differentiableWithinAt)
    (fun r _ ↦ by dsimp [lightlikeAxisTimelikeDerivHalf]; nlinarith [Real.exp_pos (-4 * r ^ 2)])
    (fun r hr ↦ by
      have hw_pos : 0 < -lightlikeAxisTimelikeDerivHalf m r := by
        dsimp [lightlikeAxisTimelikeDerivHalf]; nlinarith [Real.exp_pos (-4 * r ^ 2)]
      have hquot : deriv (lightlikeAxisTimelikeDerivHalf m) r /
          (8 * r * lightlikeAxisTimelikeDerivHalf m r ^ 2) =
          1 / (-lightlikeAxisTimelikeDerivHalf m r) := by
        rw [(hφ_at r).deriv]
        have hsq : lightlikeAxisTimelikeDerivHalf m r ^ 2 =
            (-lightlikeAxisTimelikeDerivHalf m r) ^ 2 := by ring
        rw [hsq]; field_simp [ne_of_gt hr, ne_of_gt hw_pos]
      refine ⟨by rw [hquot]; exact one_div_pos.mpr hw_pos, ?_⟩
      rw [hquot, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one])
  exact ⟨hf_diff, hf'_diff, hf'_eq, htrans⟩

/-- **Theorem 4.11 (, maximal-domain existence for `0 < α < 1/2`)** and
right-endpoint degeneration limit (`main.tex` line 692): for `0 < α < 1/2` and `m > 0`,
`lightlikeAxisTimelikeDerivGen α m` generates a timelike rotational `K^α`-translator on
`(0, √(α / (2 * (1 - 2 * α)) * m)) × (t₁, t₂)` with `f'(r) → 0` as `r → b⁻`. -/
theorem isTimelikeKAlphaTranslatorOn_lightlikeAxis_lt_half {α m r₀ c₀ : ℝ}
    (hα_pos : 0 < α) (hα_half : α < 1 / 2) (hm : 0 < m)
    (hr₀ : r₀ ∈ Set.Ioo 0 (Real.sqrt (α / (2 * (1 - 2 * α)) * m))) :
    let b := Real.sqrt (α / (2 * (1 - 2 * α)) * m)
    let f : ℝ → ℝ := fun r ↦ c₀ + ∫ t in r₀..r, lightlikeAxisTimelikeDerivGen α m t
    0 < b ∧ DifferentiableOn ℝ f (Set.Ioo 0 b) ∧
      DifferentiableOn ℝ (deriv f) (Set.Ioo 0 b) ∧
      (∀ r ∈ Set.Ioo 0 b, deriv f r = lightlikeAxisTimelikeDerivGen α m r) ∧
      (∀ t₁ t₂ : ℝ, IsTimelikeKAlphaTranslatorOn α ![0, -1, -1]
        (rotLightlikeAxisParam f) (rotLightlikeAxisTimelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo 0 b ∧ x 1 ∈ Set.Ioo t₁ t₂}) ∧
      Filter.Tendsto (deriv f) (nhdsWithin b (Set.Ioo 0 b)) (nhds 0) := by
  intro b f
  have h12α : 1 - 2 * α ≠ 0 := by linarith
  have hq_pos : 0 < 2 * α / (1 - 2 * α) := div_pos (by linarith) (by linarith)
  have hcoeff_pos : 0 < α / (2 * (1 - 2 * α)) := div_pos hα_pos (by linarith)
  have hpos_coeff : 0 < 2 * (1 - 2 * α) / α := div_pos (by linarith) hα_pos
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (mul_pos hcoeff_pos hm)
  have hb_sq : b ^ 2 = α / (2 * (1 - 2 * α)) * m :=
    Real.sq_sqrt (mul_nonneg (le_of_lt hcoeff_pos) (le_of_lt hm))
  have hQ_pos : ∀ r ∈ Set.Ioo 0 b, 0 < 2 * (2 * α - 1) / α * r ^ 2 + m := fun r hr ↦ by
    have harg : m / (2 * (1 - 2 * α) / α) = α / (2 * (1 - 2 * α)) * m := by
      field_simp [ne_of_gt hα_pos, h12α]
    have h1 := quad_pos_of_lt_sqrt hpos_coeff hm hr.1 (by rw [harg]; exact hr.2)
    have h2 : 2 * (2 * α - 1) / α * r ^ 2 = -(2 * (1 - 2 * α) / α * r ^ 2) := by
      field_simp [ne_of_gt hα_pos]; ring
    linarith
  obtain ⟨hφ_diff, hφ_neg, hφ_ode⟩ := lightlikeAxisTimelikeDerivGen_ode
    (ne_of_gt hα_pos) (ne_of_lt hα_half) (fun (r : ℝ) (hr : r ∈ Set.Ioo 0 b) ↦ hr.1) hQ_pos
  have hcont_all : Continuous (lightlikeAxisTimelikeDerivGen α m) :=
    Continuous.neg (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (le_of_lt hq_pos))
  obtain ⟨hf_diff, hf'_eq⟩ :=
    exists_integral_eq_of_deriv_eq_open isOpen_Ioo (convex_Ioo 0 b) hr₀ hcont_all.continuousOn c₀
  obtain ⟨hf'_diff, htrans⟩ := isTimelikeKAlphaTranslatorOn_lightlikeAxis_of_deriv_eq
    isOpen_Ioo (fun (r : ℝ) (hr : r ∈ Set.Ioo 0 b) ↦ hr.1) hf_diff hf'_eq hφ_diff hφ_neg hφ_ode
  have hval : lightlikeAxisTimelikeDerivGen α m b = 0 := by
    dsimp [lightlikeAxisTimelikeDerivGen]
    have hQb : 2 * (2 * α - 1) / α * b ^ 2 + m = 0 := by
      rw [hb_sq]; field_simp [ne_of_gt hα_pos, h12α]; ring
    rw [hQb, Real.zero_rpow (ne_of_gt hq_pos), neg_zero]
  refine ⟨hb_pos, hf_diff, hf'_diff, hf'_eq, htrans, ?_⟩
  have htend : Filter.Tendsto (lightlikeAxisTimelikeDerivGen α m)
      (nhdsWithin b (Set.Ioo 0 b)) (nhds (lightlikeAxisTimelikeDerivGen α m b)) :=
    hcont_all.continuousWithinAt.tendsto
  rw [hval] at htend
  exact htend.congr'
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun r hr ↦ (hf'_eq r hr).symm)

/-- **Theorem 4.11 (, maximal-domain existence for `α ∉ [0, 1/2]`)**: for
`α < 0 ∨ 1/2 < α` and `m ∈ ℝ`, `lightlikeAxisTimelikeDerivGen α m` generates a timelike
rotational `K^α`-translator on `(a, ∞) × (t₁, t₂)` where
`a = √(α / (2 * (1 - 2 * α)) * m)` if `m < 0` and `a = 0` if `m ≥ 0`. -/
theorem isTimelikeKAlphaTranslatorOn_lightlikeAxis_not_mem_Icc {α m r₀ c₀ : ℝ}
    (hα_out : α < 0 ∨ 1 / 2 < α)
    (hr₀ : r₀ ∈ Set.Ioi (if m < 0 then Real.sqrt (α / (2 * (1 - 2 * α)) * m) else 0)) :
    let a := if m < 0 then Real.sqrt (α / (2 * (1 - 2 * α)) * m) else 0
    let f : ℝ → ℝ := fun r ↦ c₀ + ∫ t in r₀..r, lightlikeAxisTimelikeDerivGen α m t
    0 ≤ a ∧ DifferentiableOn ℝ f (Set.Ioi a) ∧
      DifferentiableOn ℝ (deriv f) (Set.Ioi a) ∧
      (∀ r ∈ Set.Ioi a, deriv f r = lightlikeAxisTimelikeDerivGen α m r) ∧
      ∀ t₁ t₂ : ℝ, IsTimelikeKAlphaTranslatorOn α ![0, -1, -1]
        (rotLightlikeAxisParam f) (rotLightlikeAxisTimelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioi a ∧ x 1 ∈ Set.Ioo t₁ t₂} := by
  intro a f
  have hα : α ≠ 0 := by rcases hα_out with h | h <;> linarith
  have hα2 : α ≠ 1 / 2 := by rcases hα_out with h | h <;> linarith
  have h12α : 1 - 2 * α ≠ 0 := by rcases hα_out with h | h <;> linarith
  have h2α : 2 * α - 1 ≠ 0 := by rcases hα_out with h | h <;> linarith
  have hpos_coeff : 0 < 2 * (2 * α - 1) / α := by
    rcases hα_out with h | h
    · exact div_pos_of_neg_of_neg (by linarith) h
    · exact div_pos (by linarith) (by linarith)
  have ha_nonneg : 0 ≤ a := by dsimp [a]; split_ifs <;> positivity
  have hQ_pos : ∀ r ∈ Set.Ioi a, 0 < 2 * (2 * α - 1) / α * r ^ 2 + m := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_le_of_lt ha_nonneg hr
    by_cases hm_neg : m < 0
    · have ha_eq : a = Real.sqrt (α / (2 * (1 - 2 * α)) * m) :=
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hm_neg)
      have harg : -m / (2 * (2 * α - 1) / α) = α / (2 * (1 - 2 * α)) * m := by
        field_simp [hα, h12α, h2α]; ring
      exact quad_pos_of_gt_sqrt hpos_coeff hm_neg hr_pos (by rwa [harg, ← ha_eq])
    · push Not at hm_neg; linarith [mul_pos hpos_coeff (sq_pos_of_pos hr_pos)]
  obtain ⟨hφ_diff, hφ_neg, hφ_ode⟩ := lightlikeAxisTimelikeDerivGen_ode
    hα hα2 (fun r hr ↦ lt_of_le_of_lt ha_nonneg hr) hQ_pos
  obtain ⟨hf_diff, hf'_eq⟩ :=
    exists_integral_eq_of_deriv_eq_open isOpen_Ioi (convex_Ioi a) hr₀ hφ_diff.continuousOn c₀
  obtain ⟨hf'_diff, htrans⟩ := isTimelikeKAlphaTranslatorOn_lightlikeAxis_of_deriv_eq
    isOpen_Ioi (fun r hr ↦ lt_of_le_of_lt ha_nonneg hr) hf_diff hf'_eq hφ_diff hφ_neg hφ_ode
  exact ⟨ha_nonneg, hf_diff, hf'_diff, hf'_eq, htrans⟩

/-! ### 3. Lightlike-Degeneration Extension & Corollary 4.12 -/

/-- **Lightlike-degeneration extension (`0 < α < 1/2`, `main.tex` line 692)**: for `0 < α < 1/2`
and `m > 0`, gluing the timelike profile (`m > 0`) on `(0, r₀)` and the spacelike profile
(`-m < 0`) on `(r₀, ∞)` across `r₀ = √(α / (2 * (1 - 2 * α)) * m)` yields a global `C¹`
profile `f` on `(0, ∞)` with `f'(r) → 0` as `r → r₀±`, where the induced metric degenerates at
`r = r₀`. -/
theorem lightlikeAxis_timelike_spacelike_gluing {α m c₀ : ℝ}
    (hα_pos : 0 < α) (hα_half : α < 1 / 2) (hm : 0 < m) :
    let r₀ := Real.sqrt (α / (2 * (1 - 2 * α)) * m)
    let φ : ℝ → ℝ := fun r ↦
      if r ≤ r₀ then lightlikeAxisTimelikeDerivGen α m r
      else lightlikeAxisSpacelikeDerivGen α (-m) r
    let f : ℝ → ℝ := fun r ↦ c₀ + ∫ t in r₀..r, φ t
    0 < r₀ ∧ Continuous φ ∧ φ r₀ = 0 ∧
      DifferentiableOn ℝ f (Set.Ioi 0) ∧
      ContinuousOn (deriv f) (Set.Ioi 0) ∧
      (∀ r ∈ Set.Ioi 0, deriv f r = φ r) ∧
      Filter.Tendsto (deriv f) (nhdsWithin r₀ (Set.Ioo 0 r₀)) (nhds 0) ∧
      Filter.Tendsto (deriv f) (nhdsWithin r₀ (Set.Ioi r₀)) (nhds 0) ∧
      (∀ t₁ t₂ : ℝ, IsTimelikeKAlphaTranslatorOn α ![0, -1, -1]
        (rotLightlikeAxisParam f) (rotLightlikeAxisTimelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo 0 r₀ ∧ x 1 ∈ Set.Ioo t₁ t₂}) ∧
      (∀ t₁ t₂ : ℝ, IsSpacelikeKAlphaTranslatorOn α ![0, -1, -1]
        (rotLightlikeAxisParam f) (rotLightlikeAxisSpacelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioi r₀ ∧ x 1 ∈ Set.Ioo t₁ t₂}) ∧
      ∀ t : ℝ, (PseudoEuclidean.firstFundForm minkowski3Sign
        (rotLightlikeAxisParam f) ![r₀, t]).det = 0 := by
  intro r₀ φ f
  have h12α : 1 - 2 * α ≠ 0 := by linarith
  have hq_pos : 0 < 2 * α / (1 - 2 * α) := div_pos (by linarith) (by linarith)
  have hcoeff_pos : 0 < α / (2 * (1 - 2 * α)) := div_pos hα_pos (by linarith)
  have hpos_coeff : 0 < 2 * (1 - 2 * α) / α := div_pos (by linarith) hα_pos
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (mul_pos hcoeff_pos hm)
  have hr₀_sq : r₀ ^ 2 = α / (2 * (1 - 2 * α)) * m :=
    Real.sq_sqrt (mul_nonneg (le_of_lt hcoeff_pos) (le_of_lt hm))
  have htm_r₀ : lightlikeAxisTimelikeDerivGen α m r₀ = 0 := by
    dsimp [lightlikeAxisTimelikeDerivGen]
    have hQ0 : 2 * (2 * α - 1) / α * r₀ ^ 2 + m = 0 := by
      rw [hr₀_sq]; field_simp [ne_of_gt hα_pos, h12α]; ring
    rw [hQ0, Real.zero_rpow (ne_of_gt hq_pos), neg_zero]
  have hsp_r₀ : lightlikeAxisSpacelikeDerivGen α (-m) r₀ = 0 := by
    rw [lightlikeAxisSpacelikeDerivGen_def]
    have hQ0 : 2 * (1 - 2 * α) / α * r₀ ^ 2 + -m = 0 := by
      rw [hr₀_sq]; field_simp [ne_of_gt hα_pos, h12α]; ring
    rw [hQ0, Real.zero_rpow (ne_of_gt hq_pos)]
  have hcont_tm : Continuous (lightlikeAxisTimelikeDerivGen α m) :=
    Continuous.neg (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (le_of_lt hq_pos))
  have hcont_sp : Continuous (lightlikeAxisSpacelikeDerivGen α (-m)) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (le_of_lt hq_pos)
  have hφ_cont : Continuous φ :=
    hcont_tm.if_le hcont_sp continuous_id continuous_const fun r hr ↦ by rw [hr, htm_r₀, hsp_r₀]
  have hφ_r₀ : φ r₀ = 0 := by
    dsimp [φ]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)), htm_r₀]
  obtain ⟨hf_diff, hf'_eq⟩ :=
    exists_integral_eq_of_deriv_eq_open isOpen_Ioi (convex_Ioi 0) hr₀_pos hφ_cont.continuousOn c₀
  have hQ_tm : ∀ r ∈ Set.Ioo 0 r₀, 0 < 2 * (2 * α - 1) / α * r ^ 2 + m := fun r hr ↦ by
    have harg : m / (2 * (1 - 2 * α) / α) = α / (2 * (1 - 2 * α)) * m := by
      field_simp [ne_of_gt hα_pos, h12α]
    have h1 := quad_pos_of_lt_sqrt hpos_coeff hm hr.1 (by rw [harg]; exact hr.2)
    have h2 : 2 * (2 * α - 1) / α * r ^ 2 = -(2 * (1 - 2 * α) / α * r ^ 2) := by
      field_simp [ne_of_gt hα_pos]; ring
    linarith
  have hQ_sp : ∀ r ∈ Set.Ioi r₀, 0 < 2 * (1 - 2 * α) / α * r ^ 2 + -m := fun r hr ↦ by
    have harg : -(-m) / (2 * (1 - 2 * α) / α) = α / (2 * (1 - 2 * α)) * m := by
      field_simp [ne_of_gt hα_pos, h12α]
    exact quad_pos_of_gt_sqrt hpos_coeff (neg_lt_zero.mpr hm) (lt_trans hr₀_pos hr) (by rwa [harg])
  obtain ⟨hφtm_diff, hφtm_neg, hφtm_ode⟩ := lightlikeAxisTimelikeDerivGen_ode
    (ne_of_gt hα_pos) (ne_of_lt hα_half) (fun (r : ℝ) (hr : r ∈ Set.Ioo 0 r₀) ↦ hr.1) hQ_tm
  obtain ⟨_, htm_trans⟩ := isTimelikeKAlphaTranslatorOn_lightlikeAxis_of_deriv_eq
    isOpen_Ioo (fun (r : ℝ) (hr : r ∈ Set.Ioo 0 r₀) ↦ hr.1)
    (hf_diff.mono (fun _ hr ↦ hr.1))
    (fun r hr ↦ by
      rw [hf'_eq r hr.1]; dsimp [φ]
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (le_of_lt hr.2)))
    hφtm_diff hφtm_neg hφtm_ode
  obtain ⟨hφsp_diff, hφsp_pos, hφsp_ode⟩ := lightlikeAxisSpacelikeDerivGen_ode
    (ne_of_gt hα_pos) (ne_of_lt hα_half) (fun r hr ↦ lt_trans hr₀_pos hr) hQ_sp
  obtain ⟨_, hsp_trans⟩ := isSpacelikeKAlphaTranslatorOn_lightlikeAxis_of_deriv_eq
    isOpen_Ioi (fun r hr ↦ lt_trans hr₀_pos hr)
    (hf_diff.mono (fun _ hr ↦ lt_trans hr₀_pos hr))
    (fun r hr ↦ by
      rw [hf'_eq r (lt_trans hr₀_pos hr)]; dsimp [φ]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hr h))
    hφsp_diff hφsp_pos hφsp_ode
  refine ⟨hr₀_pos, hφ_cont, hφ_r₀, hf_diff, hφ_cont.continuousOn.congr hf'_eq, hf'_eq, ?_, ?_,
    htm_trans, hsp_trans, fun t ↦ ?_⟩
  · have htend : Filter.Tendsto φ (nhdsWithin r₀ (Set.Ioo 0 r₀)) (nhds (φ r₀)) :=
      hφ_cont.continuousWithinAt.tendsto
    rw [hφ_r₀] at htend
    exact htend.congr'
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun r hr ↦ (hf'_eq r hr.1).symm)
  · have htend : Filter.Tendsto φ (nhdsWithin r₀ (Set.Ioi r₀)) (nhds (φ r₀)) :=
      hφ_cont.continuousWithinAt.tendsto
    rw [hφ_r₀] at htend
    exact htend.congr'
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun r hr ↦
        (hf'_eq r (lt_trans hr₀_pos hr)).symm)
  · have hf_at : DifferentiableAt ℝ f r₀ := hf_diff.differentiableAt (isOpen_Ioi.mem_nhds hr₀_pos)
    rw [(rotLightlikeAxis_firstFundForm_det (x := ![r₀, t]) hf_at).2.2.2]
    simp only [Matrix.cons_val_zero]
    rw [hf'_eq r₀ hr₀_pos, hφ_r₀, mul_zero]

/-- **Corollary 4.12**: for every `m > 0` and `c₀ ∈ ℝ`, the explicit
polynomial profile `f(r) = c₀ + (4/3) r³ - m r` defines a timelike rotational `K^{1/4}`-translator
with lightlike axis on `(0, √m / 2) × (t₁, t₂)`. -/
theorem isTimelikeKAlphaTranslatorOn_lightlikeAxis_quarter {m : ℝ} (hm : 0 < m) (c₀ : ℝ) :
    let b := Real.sqrt m / 2
    let f : ℝ → ℝ := fun r ↦ c₀ + 4 / 3 * r ^ 3 - m * r
    0 < b ∧ DifferentiableOn ℝ f (Set.Ioo 0 b) ∧
      DifferentiableOn ℝ (deriv f) (Set.Ioo 0 b) ∧
      (∀ r ∈ Set.Ioo 0 b, deriv f r = 4 * r ^ 2 - m) ∧
      ∀ t₁ t₂ : ℝ, IsTimelikeKAlphaTranslatorOn (1 / 4) ![0, -1, -1]
        (rotLightlikeAxisParam f) (rotLightlikeAxisTimelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo 0 b ∧ x 1 ∈ Set.Ioo t₁ t₂} := by
  intro b f
  have hb_pos : 0 < b := div_pos (Real.sqrt_pos.mpr hm) two_pos
  have hf_at : ∀ r : ℝ, HasDerivAt f (4 * r ^ 2 - m) r := fun r ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ m * t) m r := by simpa using (hasDerivAt_id r).const_mul m
    convert (((hasDerivAt_cube_real r).const_mul (4 / 3)).const_add c₀).fun_sub hlin using 1; ring
  have hφ_at : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2 - m) (8 * r) r := fun r ↦ by
    convert ((hasDerivAt_sq_real r).const_mul 4).sub_const m using 1; ring
  have hφ_neg : ∀ r ∈ Set.Ioo 0 b, 4 * r ^ 2 - m < 0 := fun r hr ↦ by
    have harg : Real.sqrt (m / 4) = Real.sqrt m / 2 := by
      rw [Real.sqrt_div (le_of_lt hm), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have := quad_pos_of_lt_sqrt (c := 4) (by norm_num) hm hr.1 (by rw [harg]; exact hr.2)
    linarith
  obtain ⟨hf'_diff, htrans⟩ := isTimelikeKAlphaTranslatorOn_lightlikeAxis_of_deriv_eq
    isOpen_Ioo (fun (r : ℝ) (hr : r ∈ Set.Ioo 0 b) ↦ hr.1)
    (fun r _ ↦ (hf_at r).differentiableAt.differentiableWithinAt)
    (fun r _ ↦ (hf_at r).deriv)
    (fun r _ ↦ (hφ_at r).differentiableAt.differentiableWithinAt)
    hφ_neg
    (fun r hr ↦ by
      have hw_pos : 0 < -(4 * r ^ 2 - m) := neg_pos.mpr (hφ_neg r hr)
      have hquot : deriv (fun t : ℝ ↦ 4 * t ^ 2 - m) r / (8 * r * (4 * r ^ 2 - m) ^ 2) =
          1 / (-(4 * r ^ 2 - m)) ^ 2 := by
        rw [(hφ_at r).deriv, show (4 * r ^ 2 - m) ^ 2 = (-(4 * r ^ 2 - m)) ^ 2 by ring]
        field_simp [ne_of_gt hr.1, ne_of_gt hw_pos]
      exact ⟨by rw [hquot]; exact one_div_pos.mpr (sq_pos_of_pos hw_pos),
        by rw [hquot]; exact rpow_quarter_eq_inv_sqrt hw_pos⟩)
  exact ⟨hb_pos, fun r _ ↦ (hf_at r).differentiableAt.differentiableWithinAt,
    hf'_diff, fun r _ ↦ (hf_at r).deriv, htrans⟩

/-- **Corollary 4.12 (, necessity / classification for `α = 1/4`)**: every
timelike rotational `K^{1/4}`-translator with lightlike rotation axis `ℝ (e₂ + e₃)` and speed
`![0, -1, -1]` on `(a, b) × (t₁, t₂)` (`0 ≤ a < b`, `t₁ < t₂`) has polynomial generating curve
`f(r) = c₀ + (4/3) r³ - m r` for some `m > 0` and `c₀ ∈ ℝ` with `b ≤ √m / 2`. -/
theorem timelike_lightlikeAxis_quarter_classification {a b t₁ t₂ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (ht : t₁ < t₂) {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hsol : IsTimelikeKAlphaTranslatorOn (1 / 4) ![0, -1, -1] (rotLightlikeAxisParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo t₁ t₂}) :
    ∃ m > 0, b ≤ Real.sqrt m / 2 ∧
      ∃ c₀ : ℝ, ∀ r ∈ Set.Ioo a b, f r = c₀ + 4 / 3 * r ^ 3 - m * r := by
  obtain ⟨_, hmid_case, _⟩ :=
    timelike_lightlikeAxis_classification (by norm_num) ha hab ht hf1 hf2 hsol
  obtain ⟨m, hm_pos, hb_raw, c₁, hc₁⟩ := hmid_case ⟨by norm_num, by norm_num⟩
  have hb : b ≤ Real.sqrt m / 2 := by
    have harg : ((1 : ℝ) / 4) / (2 * (1 - 2 * ((1 : ℝ) / 4))) * m = m / 4 := by ring
    have hsqrt : Real.sqrt (m / 4) = Real.sqrt m / 2 := by
      rw [Real.sqrt_div (le_of_lt hm_pos), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq zero_le_two]
    rwa [harg, hsqrt] at hb_raw
  have hprof : ∀ t : ℝ, lightlikeAxisTimelikeDerivGen (1 / 4) m t = 4 * t ^ 2 - m := fun t ↦ by
    rw [lightlikeAxisTimelikeDerivGen_def]
    have h1 : 2 * (2 * ((1 : ℝ) / 4) - 1) / ((1 : ℝ) / 4) = -4 := by norm_num
    have h2 : 2 * ((1 : ℝ) / 4) / (1 - 2 * ((1 : ℝ) / 4)) = 1 := by norm_num
    rw [h1, h2, Real.rpow_one]; ring
  let r₀ : ℝ := (a + b) / 2
  let P : ℝ → ℝ := fun r ↦ 4 / 3 * r ^ 3 - m * r
  have hP_at : ∀ t : ℝ, HasDerivAt P (lightlikeAxisTimelikeDerivGen (1 / 4) m t) t := fun t ↦ by
    rw [hprof]
    have hlin : HasDerivAt (fun u : ℝ ↦ m * u) m t := by simpa using (hasDerivAt_id t).const_mul m
    convert ((hasDerivAt_cube_real t).const_mul (4 / 3)).fun_sub hlin using 1; ring
  have hcont : Continuous (lightlikeAxisTimelikeDerivGen (1 / 4) m) := by
    rw [funext hprof]; fun_prop
  refine ⟨m, hm_pos, hb, c₁ - P r₀, fun r hr ↦ ?_⟩
  have hint : ∫ t in r₀..r, lightlikeAxisTimelikeDerivGen (1 / 4) m t = P r - P r₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hP_at x)
      (hcont.intervalIntegrable r₀ r)
  rw [hc₁ r hr, hint]; dsimp [P]; ring

end Papers.arxiv_2202_06131
