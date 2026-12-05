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

public import Papers.arxiv_2202_06131.LightlikeAxisGeometry

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spacelike Rotational `K^α`-Translators and Speed Parallelism with Lightlike Axis

Formalizes Section 3.3 and Proposition 4.1 (, lightlike axis)
of Aydin–López (`arXiv:2202.06131`) for rotational $K^\alpha$-translators in $\mathbb{R}_1^3$ with
lightlike rotation axis $\mathbb{R}(e_2 + e_3)$ (`\eqref{p3}`):
- Proposition 3.10: `speed_parallel_lightlikeAxis_of_spacelike`.
- Proposition 4.1 (, lightlike axis):
  `speed_parallel_lightlikeAxis_of_timelike`.
- Theorem 3.11: `lightlikeAxisSpacelikeDerivHalf`,
  `lightlikeAxisSpacelikeDerivGen`, `spacelike_lightlikeAxis_classification`, and maximal-domain
  existence (`isSpacelikeKAlphaTranslatorOn_lightlikeAxis_half`,
  `isSpacelikeKAlphaTranslatorOn_lightlikeAxis_lt_half`,
  `isSpacelikeKAlphaTranslatorOn_lightlikeAxis_not_mem_Icc`).
- Corollary 3.12: `isSpacelikeKAlphaTranslatorOn_lightlikeAxis_quarter`
  ($\alpha = 1/4$, $f(r) = c_0 + \frac{4}{3} r^3 + m r$) and the explicit $m = 0$ power-law
  family `isSpacelikeKAlphaTranslatorOn_lightlikeAxis_zero_const`.

## Main declarations

- `speed_parallel_lightlikeAxis_of_spacelike`, `speed_parallel_lightlikeAxis_of_timelike`
- `lightlikeAxisSpacelikeDerivHalf`, `lightlikeAxisSpacelikeDerivGen`
- `spacelike_lightlikeAxis_classification`, `isSpacelikeKAlphaTranslatorOn_lightlikeAxis_half`,
  `isSpacelikeKAlphaTranslatorOn_lightlikeAxis_lt_half`,
  `isSpacelikeKAlphaTranslatorOn_lightlikeAxis_not_mem_Icc`
- `isSpacelikeKAlphaTranslatorOn_lightlikeAxis_quarter`,
  `spacelike_lightlikeAxis_quarter_classification`,
  `isSpacelikeKAlphaTranslatorOn_lightlikeAxis_zero_const`

## Source correspondence

- `main.tex` (`arXiv:2202.06131`), Section 3.3 (lines 392–464) and
  Section 4 (, lines 472–477).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Interval Topology Filter

namespace Papers.arxiv_2202_06131

/-! ### 1. Algebraic Helpers & Speed Parallelism -/

theorem minkowski3Inner_spacelikeNormal (f : ℝ → ℝ) (x : Fin 2 → ℝ) (v : Fin 3 → ℝ) :
    minkowski3Inner (rotLightlikeAxisSpacelikeNormal f x) v =
      (1 / (2 * Real.sqrt (deriv f (x 0)))) *
        (-2 * x 1 * v 0 + (-1 + x 1 ^ 2 + deriv f (x 0)) * v 1 -
          (1 + x 1 ^ 2 + deriv f (x 0)) * v 2) := by
  rw [rotLightlikeAxisSpacelikeNormal_def, minkowski3Inner_smul_left, minkowski3Inner_apply]
  simp

theorem minkowski3Inner_timelikeNormal (f : ℝ → ℝ) (x : Fin 2 → ℝ) (v : Fin 3 → ℝ) :
    minkowski3Inner (rotLightlikeAxisTimelikeNormal f x) v =
      (1 / (2 * Real.sqrt (-deriv f (x 0)))) *
        (-2 * x 1 * v 0 + (-1 + x 1 ^ 2 + deriv f (x 0)) * v 1 -
          (1 + x 1 ^ 2 + deriv f (x 0)) * v 2) := by
  rw [rotLightlikeAxisTimelikeNormal_def, minkowski3Inner_smul_left, minkowski3Inner_apply]
  simp

theorem gaussCurv_eq_of_unitNormal_eq_or_neg {Ψ N N₀ : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {x : Fin 2 → ℝ} (h : N x = N₀ x ∨ N x = -N₀ x) :
    PseudoEuclidean.gaussCurv minkowski3Sign Ψ N x =
      PseudoEuclidean.gaussCurv minkowski3Sign Ψ N₀ x := by
  rcases h with hpos | hneg
  · have hsff : PseudoEuclidean.secondFundForm minkowski3Sign Ψ N x =
        PseudoEuclidean.secondFundForm minkowski3Sign Ψ N₀ x := by
      ext i j; simp [PseudoEuclidean.secondFundForm_apply, hpos]
    rw [PseudoEuclidean.gaussCurv_def, PseudoEuclidean.gaussCurv_def, hpos, hsff]
  · have hsff : PseudoEuclidean.secondFundForm minkowski3Sign Ψ N x =
        -PseudoEuclidean.secondFundForm minkowski3Sign Ψ N₀ x := by
      ext i j; simp [PseudoEuclidean.secondFundForm_apply, hneg]
    rw [PseudoEuclidean.gaussCurv_def, PseudoEuclidean.gaussCurv_def, hneg, hsff,
      Matrix.det_neg, Fintype.card_fin]; simp

theorem hasDerivAt_sq_real (r : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
  convert (hasDerivAt_id r).fun_mul (hasDerivAt_id r) using 1
  · ext t; exact sq t
  · simp only [id_eq]; ring

theorem hasDerivAt_cube_real (r : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * r ^ 2) r := by
  convert (hasDerivAt_sq_real r).fun_mul (hasDerivAt_id r) using 1
  · ext t; simp only [id_eq]; ring
  · simp only [id_eq]; ring

private lemma quadratic_three_roots_zero {c₂ c₁ c₀ u₁ u₂ u₃ : ℝ}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hr₁ : c₂ * u₁ ^ 2 + c₁ * u₁ + c₀ = 0)
    (hr₂ : c₂ * u₂ ^ 2 + c₁ * u₂ + c₀ = 0)
    (hr₃ : c₂ * u₃ ^ 2 + c₁ * u₃ + c₀ = 0) : c₂ = 0 ∧ c₁ = 0 := by
  have h12' : c₂ * (u₂ + u₁) + c₁ = 0 :=
    (mul_eq_zero.mp (by linear_combination hr₂ - hr₁ :
      (u₂ - u₁) * (c₂ * (u₂ + u₁) + c₁) = 0)).resolve_left (sub_ne_zero.mpr h12.symm)
  have h13' : c₂ * (u₃ + u₁) + c₁ = 0 :=
    (mul_eq_zero.mp (by linear_combination hr₃ - hr₁ :
      (u₃ - u₁) * (c₂ * (u₃ + u₁) + c₁) = 0)).resolve_left (sub_ne_zero.mpr h13.symm)
  have hc₂ : c₂ = 0 := (mul_eq_zero.mp (by linear_combination h13' - h12' :
    c₂ * (u₃ - u₂) = 0)).resolve_right (sub_ne_zero.mpr h23.symm)
  exact ⟨hc₂, by linear_combination h12' - (u₂ + u₁) * hc₂⟩

private lemma quadratic_eq_pm_const_zero {c₂ c₁ c₀ d t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hrel : ∀ t ∈ Set.Ioo t₁ t₂,
      c₂ * t ^ 2 + c₁ * t + c₀ = d ∨ c₂ * t ^ 2 + c₁ * t + c₀ = -d) : c₂ = 0 ∧ c₁ = 0 := by
  classical
  let pts : Fin 5 → ℝ := fun k ↦ t₁ + ((k : ℝ) + 1) * (t₂ - t₁) / 6
  have hmem : ∀ k : Fin 5, pts k ∈ Set.Ioo t₁ t₂ := fun k ↦ by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have : (k : ℝ) ≤ 4 := by exact_mod_cast Fin.is_le k
    dsimp [pts]; constructor <;> nlinarith
  have hinj : Function.Injective pts := fun i j hij ↦ by
    have hmono : ∀ {a b : Fin 5}, a < b → pts a < pts b := fun {a b} hab ↦ by
      have : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab; dsimp [pts]; nlinarith
    rcases lt_trichotomy i j with h | rfl | h
    · exact False.elim (ne_of_lt (hmono h) hij)
    · rfl
    · exact False.elim (ne_of_gt (hmono h) hij)
  let P : Fin 5 → Prop := fun k ↦ c₂ * pts k ^ 2 + c₁ * pts k + c₀ = d
  let S₁ := Finset.univ.filter P
  let S₂ := Finset.univ.filter (fun k ↦ ¬P k)
  have hsum : S₁.card + S₂.card = 5 := by
    simpa [S₁, S₂] using Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  by_cases hcard : 2 < S₁.card
  · obtain ⟨i, hiS, j, hjS, l, hlS, hij, hil, hjl⟩ := Finset.two_lt_card.mp hcard
    have hi : P i := (Finset.mem_filter.mp hiS).2
    have hj : P j := (Finset.mem_filter.mp hjS).2
    have hl : P l := (Finset.mem_filter.mp hlS).2
    dsimp [P] at hi hj hl
    exact quadratic_three_roots_zero (c₀ := c₀ - d) (hinj.ne hij) (hinj.ne hil) (hinj.ne hjl)
      (by linear_combination hi) (by linear_combination hj) (by linear_combination hl)
  · obtain ⟨i, hiS, j, hjS, l, hlS, hij, hil, hjl⟩ :=
      Finset.two_lt_card.mp (show 2 < S₂.card by omega)
    have hi := (hrel (pts i) (hmem i)).resolve_left (Finset.mem_filter.mp hiS).2
    have hj := (hrel (pts j) (hmem j)).resolve_left (Finset.mem_filter.mp hjS).2
    have hl := (hrel (pts l) (hmem l)).resolve_left (Finset.mem_filter.mp hlS).2
    exact quadratic_three_roots_zero (c₀ := c₀ + d) (hinj.ne hij) (hinj.ne hil) (hinj.ne hjl)
      (by linear_combination hi) (by linear_combination hj) (by linear_combination hl)

private lemma speed_parallel_of_lightlike_normal_inner {s d t₁ t₂ : ℝ} {v : Fin 3 → ℝ}
    (ht : t₁ < t₂)
    (hrel : ∀ t ∈ Set.Ioo t₁ t₂,
      -2 * t * v 0 + (-1 + t ^ 2 + s) * v 1 - (1 + t ^ 2 + s) * v 2 = d ∨
        -2 * t * v 0 + (-1 + t ^ 2 + s) * v 1 - (1 + t ^ 2 + s) * v 2 = -d) :
    v 0 = 0 ∧ v 1 = v 2 := by
  obtain ⟨hc₂, hc₁⟩ := quadratic_eq_pm_const_zero (c₂ := v 1 - v 2) (c₁ := -2 * v 0)
    (c₀ := (s - 1) * v 1 - (s + 1) * v 2) (d := d) ht fun t htmem ↦ by
    rcases hrel t htmem with h | h <;> [left; right] <;> linear_combination h
  exact ⟨by linarith, by linarith⟩

/-- Proposition 3.10: If a spacelike rotational surface parametrized by
`\eqref{p3}` on `{x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo t₁ t₂}` (`0 ≤ a < b`, `t₁ < t₂`) is a
`K^α`-translator with speed `v ∈ ℝ₁³`, then `v` is parallel to the lightlike rotation axis
`ℝ (e₂ + e₃)` (`v 0 = 0 ∧ v 1 = v 2`). -/
theorem speed_parallel_lightlikeAxis_of_spacelike {α a b t₁ t₂ : ℝ} {v : Fin 3 → ℝ}
    {f : ℝ → ℝ} {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (ht : t₁ < t₂)
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a b)) (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hsol : IsSpacelikeKAlphaTranslatorOn α v (rotLightlikeAxisParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo t₁ t₂}) :
    v 0 = 0 ∧ v 1 = v 2 := by
  let r₀ : ℝ := (a + b) / 2
  have hr₀ : r₀ ∈ Set.Ioo a b := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
  have hr₀_ne : r₀ ≠ 0 := ne_of_gt (lt_of_le_of_lt ha hr₀.1)
  have hf_nhds : ∀ᶠ r in nhds r₀, DifferentiableAt ℝ f r :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr₀) fun r hr ↦
      hf1.differentiableAt (isOpen_Ioo.mem_nhds hr)
  have hsp : 0 < deriv f r₀ := (rotLightlikeAxis_spacelike_iff
    (x := ![r₀, (t₁ + t₂) / 2]) hf_nhds.self_of_nhds hr₀_ne).mp
    (hsol ![r₀, (t₁ + t₂) / 2] ⟨hr₀, ⟨by simp; linarith, by simp; linarith⟩⟩).1
  have hsq_ne : Real.sqrt (deriv f r₀) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsp)
  let K₀ : ℝ := deriv (deriv f) r₀ / (8 * r₀ * deriv f r₀ ^ 2)
  refine speed_parallel_of_lightlike_normal_inner (s := deriv f r₀)
    (d := 2 * Real.sqrt (deriv f r₀) * K₀ ^ α) ht fun t htmem ↦ ?_
  obtain ⟨_, _, hunit, _, htr⟩ := hsol ![r₀, t] ⟨hr₀, htmem⟩
  have huniq := (rotLightlikeAxis_unitNormal_eq_pos_or_neg
    (x := ![r₀, t]) hf_nhds.self_of_nhds hr₀_ne hunit).1 hsp
  have hK_eq : PseudoEuclidean.gaussCurv minkowski3Sign
      (rotLightlikeAxisParam f) N ![r₀, t] = K₀ := by
    rw [gaussCurv_eq_of_unitNormal_eq_or_neg huniq]
    exact rotLightlikeAxis_gaussCurv_spacelike (x := ![r₀, t]) hf_nhds
      (hf2.differentiableAt (isOpen_Ioo.mem_nhds hr₀)) hr₀_ne hsp
  rw [hK_eq] at htr
  rcases huniq with hpos | hneg
  · left; rw [htr, hpos, minkowski3Inner_spacelikeNormal] at *; simp at *; field_simp [hsq_ne]
  · right; rw [htr, hneg, minkowski3Inner_neg_left, minkowski3Inner_spacelikeNormal] at *
    simp at *; field_simp [hsq_ne]

/-- Proposition 4.1 (, lightlike axis case): If a timelike rotational surface
parametrized by `\eqref{p3}` on `{x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo t₁ t₂}` (`0 ≤ a < b`, `t₁ < t₂`)
is a `K^α`-translator with speed `v ∈ ℝ₁³`, then `v` is parallel to the lightlike rotation axis
`ℝ (e₂ + e₃)` (`v 0 = 0 ∧ v 1 = v 2`). -/
theorem speed_parallel_lightlikeAxis_of_timelike {α a b t₁ t₂ : ℝ} {v : Fin 3 → ℝ}
    {f : ℝ → ℝ} {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (ht : t₁ < t₂)
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a b)) (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hsol : IsTimelikeKAlphaTranslatorOn α v (rotLightlikeAxisParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo t₁ t₂}) :
    v 0 = 0 ∧ v 1 = v 2 := by
  let r₀ : ℝ := (a + b) / 2
  have hr₀ : r₀ ∈ Set.Ioo a b := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
  have hr₀_ne : r₀ ≠ 0 := ne_of_gt (lt_of_le_of_lt ha hr₀.1)
  have hf_nhds : ∀ᶠ r in nhds r₀, DifferentiableAt ℝ f r :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr₀) fun r hr ↦
      hf1.differentiableAt (isOpen_Ioo.mem_nhds hr)
  have htm : deriv f r₀ < 0 := (rotLightlikeAxis_timelike_iff
    (x := ![r₀, (t₁ + t₂) / 2]) hf_nhds.self_of_nhds hr₀_ne).mp
    (hsol ![r₀, (t₁ + t₂) / 2] ⟨hr₀, ⟨by simp; linarith, by simp; linarith⟩⟩).1
  have hsq_ne : Real.sqrt (-deriv f r₀) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr htm))
  let K₀ : ℝ := deriv (deriv f) r₀ / (8 * r₀ * deriv f r₀ ^ 2)
  refine speed_parallel_of_lightlike_normal_inner (s := deriv f r₀)
    (d := 2 * Real.sqrt (-deriv f r₀) * K₀ ^ α) ht fun t htmem ↦ ?_
  obtain ⟨_, _, hunit, _, htr⟩ := hsol ![r₀, t] ⟨hr₀, htmem⟩
  have huniq := (rotLightlikeAxis_unitNormal_eq_pos_or_neg
    (x := ![r₀, t]) hf_nhds.self_of_nhds hr₀_ne hunit).2 htm
  have hK_eq : PseudoEuclidean.gaussCurv minkowski3Sign
      (rotLightlikeAxisParam f) N ![r₀, t] = K₀ := by
    rw [gaussCurv_eq_of_unitNormal_eq_or_neg huniq]
    exact rotLightlikeAxis_gaussCurv_timelike (x := ![r₀, t]) hf_nhds
      (hf2.differentiableAt (isOpen_Ioo.mem_nhds hr₀)) hr₀_ne htm
  rw [hK_eq] at htr
  rcases huniq with hpos | hneg
  · left; rw [htr, hpos, minkowski3Inner_timelikeNormal] at *; simp at *; field_simp [hsq_ne]
  · right; rw [htr, hneg, minkowski3Inner_neg_left, minkowski3Inner_timelikeNormal] at *
    simp at *; field_simp [hsq_ne]

/-! ### 2. Theorem 3.11: Spacelike Translators with Lightlike Axis -/

/-- Derivative integrand `m exp(4 r²)` for spacelike rotational `K^(1/2)`-translators with
lightlike axis (`\eqref{der-l}`, `\eqref{int-light}`). -/
noncomputable def lightlikeAxisSpacelikeDerivHalf (m r : ℝ) : ℝ :=
  m * Real.exp (4 * r ^ 2)

theorem lightlikeAxisSpacelikeDerivHalf_def (m r : ℝ) :
    lightlikeAxisSpacelikeDerivHalf m r = m * Real.exp (4 * r ^ 2) := rfl

/-- Derivative integrand `(2(1 - 2α)/α r² + m)^(2α/(1 - 2α))` for spacelike rotational
`K^α`-translators with lightlike axis (`\eqref{der-l}`, `\eqref{int-light}`). -/
noncomputable def lightlikeAxisSpacelikeDerivGen (α m r : ℝ) : ℝ :=
  (2 * (1 - 2 * α) / α * r ^ 2 + m) ^ (2 * α / (1 - 2 * α))

theorem lightlikeAxisSpacelikeDerivGen_def (α m r : ℝ) :
    lightlikeAxisSpacelikeDerivGen α m r =
      (2 * (1 - 2 * α) / α * r ^ 2 + m) ^ (2 * α / (1 - 2 * α)) := rfl

theorem solve_rpow_ode_exponent {p a b c : ℝ} (hp : p ≠ 0) (hab : a < b) {w : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ w (Set.Ioo a b))
    (hpos : ∀ r ∈ Set.Ioo a b, 0 < w r)
    (hode : ∀ r ∈ Set.Ioo a b, w r ^ (p - 1) * deriv w r = c * r) :
    ∃ m : ℝ, ∀ r ∈ Set.Ioo a b,
      0 < m + p * c / 2 * r ^ 2 ∧ w r = (m + p * c / 2 * r ^ 2) ^ p⁻¹ := by
  let g : ℝ → ℝ := fun r ↦ w r ^ p - p * c / 2 * r ^ 2
  have hsq_diff : Differentiable ℝ (fun t : ℝ ↦ t ^ 2) := by
    simpa only [sq] using differentiable_id.fun_mul differentiable_id
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo a b) := by
    refine DifferentiableOn.sub ?_ ((hsq_diff.const_mul (p * c / 2)).differentiableOn)
    intro r hr
    exact (((hdiff.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt.rpow_const
      (Or.inl (ne_of_gt (hpos r hr)))).differentiableAt).differentiableWithinAt
  have hg_deriv : ∀ r ∈ Set.Ioo a b, deriv g r = 0 := fun r hr ↦ by
    have hw_at := (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
    have hrpow_at : HasDerivAt (fun t ↦ w t ^ p) (p * w r ^ (p - 1) * deriv w r) r := by
      convert hw_at.rpow_const (Or.inl (ne_of_gt (hpos r hr))) using 1; ring
    rw [(hrpow_at.fun_sub ((hasDerivAt_sq_real r).const_mul (p * c / 2))).deriv]
    have h0 := hode r hr; linear_combination p * h0
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hg_const : ∀ r ∈ Set.Ioo a b, g r = g ((a + b) / 2) := fun r hr ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hg_diff hg_deriv hr hmid
  refine ⟨g ((a + b) / 2), fun r hr ↦ ?_⟩
  have hgr : w r ^ p = g ((a + b) / 2) + p * c / 2 * r ^ 2 := by
    have h0 : g r = g ((a + b) / 2) := hg_const r hr
    change w r ^ p - p * c / 2 * r ^ 2 = g ((a + b) / 2) at h0; linarith
  refine ⟨by rw [← hgr]; exact Real.rpow_pos_of_pos (hpos r hr) p, ?_⟩
  rw [← hgr, ← Real.rpow_mul (le_of_lt (hpos r hr)), mul_inv_cancel₀ hp, Real.rpow_one]

theorem exists_integral_eq_of_deriv_eq_open {S : Set ℝ} (hS_open : IsOpen S)
    (hS_conv : Convex ℝ S) {r₀ : ℝ} (hr₀ : r₀ ∈ S)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ S) (c₀ : ℝ) :
    let f : ℝ → ℝ := fun r ↦ c₀ + ∫ t in r₀..r, φ t
    DifferentiableOn ℝ f S ∧ ∀ r ∈ S, deriv f r = φ r := by
  intro f
  have huIcc : ∀ r ∈ S, Set.uIcc r₀ r ⊆ S := fun r hr ↦ by
    rcases le_total r₀ r with h | h
    · rw [Set.uIcc_of_le h, ← segment_eq_Icc h]; exact hS_conv.segment_subset hr₀ hr
    · rw [Set.uIcc_of_ge h, ← segment_eq_Icc h]; exact hS_conv.segment_subset hr hr₀
  have hf_hasDeriv : ∀ r ∈ S, HasDerivAt f (φ r) r := fun r hr ↦ by
    simpa [f] using (intervalIntegral.integral_hasDerivAt_right
      (hφ_cont.mono (huIcc r hr)).intervalIntegrable
      (hφ_cont.stronglyMeasurableAtFilter hS_open r hr)
      (hφ_cont.continuousAt (hS_open.mem_nhds hr))).const_add c₀
  exact ⟨fun r hr ↦ (hf_hasDeriv r hr).differentiableAt.differentiableWithinAt,
    fun r hr ↦ (hf_hasDeriv r hr).deriv⟩

theorem rpow_quarter_eq_inv_sqrt {u : ℝ} (hu : 0 < u) :
    (1 / u ^ 2) ^ ((1 : ℝ) / 4) = 1 / Real.sqrt u := by
  have hpow4 : ((1 / u ^ 2) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = (1 / Real.sqrt u) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast ((1 / u ^ 2) ^ _), ← Real.rpow_mul (by positivity)]
    push_cast; norm_num
    calc u ^ 2 = (Real.sqrt u ^ 2) ^ 2 := by rw [Real.sq_sqrt (le_of_lt hu)]
      _ = Real.sqrt u ^ 4 := by ring
  exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num)).mp hpow4

theorem quad_pos_of_gt_sqrt {c m r : ℝ} (hc : 0 < c) (hm : m < 0)
    (hr0 : 0 < r) (hr : Real.sqrt (-m / c) < r) : 0 < c * r ^ 2 + m := by
  have harg : 0 < -m / c := div_pos (neg_pos.mpr hm) hc
  have hsq : -m / c < r ^ 2 := by
    calc -m / c = Real.sqrt (-m / c) ^ 2 := (Real.sq_sqrt (le_of_lt harg)).symm
      _ < r ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_pos (Real.sqrt_pos.mpr harg), abs_of_pos hr0]; exact hr)
  have hmul : -m < c * r ^ 2 := by
    have := mul_lt_mul_of_pos_left hsq hc; rwa [mul_div_cancel₀ _ (ne_of_gt hc)] at this
  linarith

theorem quad_pos_of_lt_sqrt {c m r : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hr0 : 0 < r) (hr : r < Real.sqrt (m / c)) : 0 < -c * r ^ 2 + m := by
  have harg : 0 < m / c := div_pos hm hc
  have hsq : r ^ 2 < m / c := by
    calc r ^ 2 < Real.sqrt (m / c) ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_pos hr0, abs_of_pos (Real.sqrt_pos.mpr harg)]; exact hr)
      _ = m / c := Real.sq_sqrt (le_of_lt harg)
  have hmul : c * r ^ 2 < m := by
    have := mul_lt_mul_of_pos_left hsq hc; rwa [mul_div_cancel₀ _ (ne_of_gt hc)] at this
  linarith

private lemma lightlikeAxis_spacelike_ode {α a b t₁ t₂ : ℝ} {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (hα : α ≠ 0) (ha : 0 ≤ a) (ht : t₁ < t₂)
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hsol : IsSpacelikeKAlphaTranslatorOn α ![0, -1, -1] (rotLightlikeAxisParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo t₁ t₂}) :
    (∀ r ∈ Set.Ioo a b, 0 < deriv f r) ∧
      ∀ r ∈ Set.Ioo a b, deriv f r ^ (-(4 * α - 1) / (2 * α)) * deriv (deriv f) r = 8 * r := by
  let t₀ : ℝ := (t₁ + t₂) / 2
  have ht₀ : t₀ ∈ Set.Ioo t₁ t₂ := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hsp : ∀ r ∈ Set.Ioo a b, 0 < deriv f r := fun r hr ↦
    (rotLightlikeAxis_spacelike_iff (x := ![r, t₀])
      (hf1.differentiableAt (isOpen_Ioo.mem_nhds hr))
      (ne_of_gt (lt_of_le_of_lt ha hr.1))).mp (hsol ![r, t₀] ⟨hr, ht₀⟩).1
  refine ⟨hsp, fun r hr ↦ ?_⟩
  have hr_ne : r ≠ 0 := ne_of_gt (lt_of_le_of_lt ha hr.1)
  have hf_nhds : ∀ᶠ s in nhds r, DifferentiableAt ℝ f s :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦
      hf1.differentiableAt (isOpen_Ioo.mem_nhds hs)
  obtain ⟨_, _, hunit, hKpos, htr⟩ := hsol ![r, t₀] ⟨hr, ht₀⟩
  have huniq := (rotLightlikeAxis_unitNormal_eq_pos_or_neg
    (x := ![r, t₀]) hf_nhds.self_of_nhds hr_ne hunit).1 (hsp r hr)
  have hKc : PseudoEuclidean.gaussCurv minkowski3Sign
      (rotLightlikeAxisParam f) N ![r, t₀] =
      deriv (deriv f) r / (8 * r * deriv f r ^ 2) := by
    rw [gaussCurv_eq_of_unitNormal_eq_or_neg huniq]
    exact rotLightlikeAxis_gaussCurv_spacelike (x := ![r, t₀]) hf_nhds
      (hf2.differentiableAt (isOpen_Ioo.mem_nhds hr)) hr_ne (hsp r hr)
  rw [hKc] at hKpos htr
  have hsp_pos : 0 < deriv f r := hsp r hr
  have hsq_pos : 0 < Real.sqrt (deriv f r) := Real.sqrt_pos.mpr hsp_pos
  have hinner_val : minkowski3Inner (rotLightlikeAxisSpacelikeNormal f ![r, t₀]) ![0, -1, -1] =
      1 / Real.sqrt (deriv f r) := by
    rw [minkowski3Inner_spacelikeNormal]; simp; field_simp [ne_of_gt hsq_pos]; ring
  have heq : (deriv (deriv f) r / (8 * r * deriv f r ^ 2)) ^ α = 1 / Real.sqrt (deriv f r) := by
    rcases huniq with hpos | hneg
    · rwa [hpos, hinner_val] at htr
    · exfalso; rw [hneg, minkowski3Inner_neg_left, hinner_val] at htr
      have := Real.rpow_pos_of_pos hKpos α
      linarith [neg_lt_zero.mpr (one_div_pos.mpr hsq_pos)]
  have hK_pow : deriv (deriv f) r / (8 * r * deriv f r ^ 2) = deriv f r ^ (-(1 / (2 * α))) := by
    calc deriv (deriv f) r / (8 * r * deriv f r ^ 2)
        = (((deriv (deriv f) r / (8 * r * deriv f r ^ 2)) ^ α)) ^ α⁻¹ :=
          (Real.rpow_rpow_inv (le_of_lt hKpos) hα).symm
      _ = (deriv f r ^ (-(1 / 2 : ℝ))) ^ α⁻¹ := by
          rw [heq, Real.sqrt_eq_rpow, one_div, Real.rpow_neg (le_of_lt hsp_pos)]
      _ = deriv f r ^ (-(1 / (2 * α))) := by
          rw [← Real.rpow_mul (le_of_lt hsp_pos)]; congr 1; field_simp [hα]
  have hf''_eq : deriv (deriv f) r = deriv f r ^ (-(1 / (2 * α))) * (8 * r * deriv f r ^ 2) :=
    (div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hr_ne)
      (pow_ne_zero 2 (ne_of_gt hsp_pos)))).mp hK_pow
  rw [hf''_eq, show deriv f r ^ 2 = deriv f r ^ (2 : ℝ) by norm_cast,
    show deriv f r ^ (-(4 * α - 1) / (2 * α)) *
      (deriv f r ^ (-(1 / (2 * α))) * (8 * r * deriv f r ^ (2 : ℝ))) =
      (8 * r) * (deriv f r ^ (-(4 * α - 1) / (2 * α)) *
        deriv f r ^ (-(1 / (2 * α))) * deriv f r ^ (2 : ℝ)) by ring,
    ← Real.rpow_add hsp_pos, ← Real.rpow_add hsp_pos,
    show -(4 * α - 1) / (2 * α) + -(1 / (2 * α)) + 2 = 0 by field_simp [hα]; ring,
    Real.rpow_zero, mul_one]

/-- **Theorem 3.11 (, necessity & maximal domain)**: Every spacelike
rotational `K^α`-translator with lightlike rotation axis `ℝ (e₂ + e₃)` (`α ≠ 0`, `0 ≤ a < b`,
`t₁ < t₂`) has generating curve `f(r) = c₀ + ∫_{(a+b)/2}^r φ(t) dt` given by
`lightlikeAxisSpacelikeDerivHalf` (`m > 0`, domain `(0, ∞)`) for `α = 1/2`, or
`lightlikeAxisSpacelikeDerivGen` for `α ≠ 1/2`, with `(a, b)` contained in the maximal domain:
- `0 < α < 1/2`: `(0, ∞)` if `m ≥ 0`, or `(√(α / (2 * (2 * α - 1)) * m), ∞)` if `m < 0`;
- `α ∉ [0, 1/2]`: `(0, √(α / (2 * (2 * α - 1)) * m))` with `m > 0`. -/
theorem spacelike_lightlikeAxis_classification {α a b t₁ t₂ : ℝ} (hα : α ≠ 0)
    (ha : 0 ≤ a) (hab : a < b) (ht : t₁ < t₂) {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hsol : IsSpacelikeKAlphaTranslatorOn α ![0, -1, -1] (rotLightlikeAxisParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo t₁ t₂}) :
    (α = 1 / 2 →
      ∃ m > 0, ∃ c₀ : ℝ, ∀ r ∈ Set.Ioo a b,
        f r = c₀ + ∫ t in ((a + b) / 2)..r, lightlikeAxisSpacelikeDerivHalf m t) ∧
    (0 < α ∧ α < 1 / 2 →
      ∃ m : ℝ,
        (0 ≤ m ∨ (m < 0 ∧ Real.sqrt (α / (2 * (2 * α - 1)) * m) ≤ a)) ∧
        ∃ c₀ : ℝ, ∀ r ∈ Set.Ioo a b,
          f r = c₀ + ∫ t in ((a + b) / 2)..r, lightlikeAxisSpacelikeDerivGen α m t) ∧
    (α < 0 ∨ 1 / 2 < α →
      ∃ m > 0, b ≤ Real.sqrt (α / (2 * (2 * α - 1)) * m) ∧
        ∃ c₀ : ℝ, ∀ r ∈ Set.Ioo a b,
          f r = c₀ + ∫ t in ((a + b) / 2)..r, lightlikeAxisSpacelikeDerivGen α m t) := by
  obtain ⟨hsp, hode⟩ := lightlikeAxis_spacelike_ode hα ha ht hf1 hf2 hsol
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hmid_pos : 0 < (a + b) / 2 := lt_of_le_of_lt ha hmid.1
  have hgen : ∀ (hα2 : α ≠ 1 / 2),
      ∃ m : ℝ, (∀ r ∈ Set.Ioo a b, 0 < 2 * (1 - 2 * α) / α * r ^ 2 + m) ∧
        ∃ c₀ : ℝ, ∀ r ∈ Set.Ioo a b,
          f r = c₀ + ∫ t in ((a + b) / 2)..r, lightlikeAxisSpacelikeDerivGen α m t := by
    intro hα2
    have h12α : 1 - 2 * α ≠ 0 := by intro h; apply hα2; linarith
    obtain ⟨m, hm_sol⟩ := solve_rpow_ode_exponent
      (div_ne_zero h12α (mul_ne_zero two_ne_zero hα)) hab hf2 hsp fun r hr ↦ by
        have h0 := hode r hr
        rwa [show -(4 * α - 1) / (2 * α) = (1 - 2 * α) / (2 * α) - 1 by field_simp [hα]; ring]
          at h0
    have hhid : ∀ r : ℝ,
        m + (1 - 2 * α) / (2 * α) * 8 / 2 * r ^ 2 = 2 * (1 - 2 * α) / α * r ^ 2 + m := fun r ↦ by
      field_simp [hα]; ring
    have hQ_pos : ∀ r ∈ Set.Ioo a b, 0 < 2 * (1 - 2 * α) / α * r ^ 2 + m := fun r hr ↦ by
      have h0 := (hm_sol r hr).1; rwa [hhid] at h0
    obtain ⟨c₀, hc₀⟩ := exists_integral_eq_of_deriv_eq
      (φ := lightlikeAxisSpacelikeDerivGen α m) hmid hf1
      (ContinuousOn.rpow_const (by fun_prop) fun r hr ↦ Or.inl (ne_of_gt (hQ_pos r hr)))
      fun r hr ↦ by rw [(hm_sol r hr).2, lightlikeAxisSpacelikeDerivGen, hhid, inv_div]
    exact ⟨m, hQ_pos, c₀, hc₀⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hα_half
    obtain ⟨m, hm_pos, hm_eq⟩ := solve_rpow_ode_half hab hf2 hsp fun r hr ↦ by
      have h0 := hode r hr; rwa [show -(4 * α - 1) / (2 * α) = -1 by rw [hα_half]; norm_num] at h0
    obtain ⟨c₀, hc₀⟩ := exists_integral_eq_of_deriv_eq
      (φ := lightlikeAxisSpacelikeDerivHalf m) hmid hf1
      (by unfold lightlikeAxisSpacelikeDerivHalf; fun_prop)
      fun r hr ↦ by rw [hm_eq r hr, lightlikeAxisSpacelikeDerivHalf]; congr 2; ring
    exact ⟨m, hm_pos, c₀, hc₀⟩
  · rintro ⟨hα_pos, hα_half⟩
    obtain ⟨m, hQ_pos, c₀, hc₀⟩ := hgen (ne_of_lt hα_half)
    refine ⟨m, ?_, c₀, hc₀⟩
    by_cases hm_neg : m < 0
    · right; refine ⟨hm_neg, le_of_not_gt fun hlt_a ↦ ?_⟩
      let B := Real.sqrt (α / (2 * (2 * α - 1)) * m)
      let r₁ := (a + min b B) / 2
      have hr₁ : r₁ ∈ Set.Ioo a b :=
        ⟨by dsimp [r₁]; linarith [lt_min hab hlt_a], by dsimp [r₁]; linarith [min_le_left b B]⟩
      have hr₁_lt : r₁ < Real.sqrt (-m / (2 * (1 - 2 * α) / α)) := by
        have harg : α / (2 * (2 * α - 1)) * m = -m / (2 * (1 - 2 * α) / α) := by
          rw [div_div_eq_mul_div, show 2 * (2 * α - 1) = -(2 * (1 - 2 * α)) by ring, div_neg]
          ring
        rw [← harg]; dsimp [r₁]; linarith [min_le_right b B]
      have h1 := quad_pos_of_lt_sqrt (c := 2 * (1 - 2 * α) / α) (div_pos (by linarith) hα_pos)
        (neg_pos.mpr hm_neg) (lt_of_le_of_lt ha hr₁.1) hr₁_lt
      linarith [hQ_pos r₁ hr₁]
    · push Not at hm_neg; exact Or.inl hm_neg
  · intro hα_out
    have h2α : 2 * α - 1 ≠ 0 := by rcases hα_out with h | h <;> linarith
    obtain ⟨m, hQ_pos, c₀, hc₀⟩ := hgen (by rcases hα_out with h | h <;> linarith)
    have hpos_coeff : 0 < 2 * (2 * α - 1) / α := by
      rcases hα_out with h | h
      · exact div_pos_of_neg_of_neg (by linarith) h
      · exact div_pos (by linarith) (by linarith)
    have hc_neg : 2 * (1 - 2 * α) / α < 0 := by
      have : 2 * (1 - 2 * α) / α = -(2 * (2 * α - 1) / α) := by field_simp [hα]; ring
      linarith
    have hm_pos : 0 < m := by
      linarith [hQ_pos _ hmid, mul_neg_of_neg_of_pos hc_neg (sq_pos_of_pos hmid_pos)]
    refine ⟨m, hm_pos, le_of_not_gt fun hgt ↦ ?_, c₀, hc₀⟩
    let B := Real.sqrt (α / (2 * (2 * α - 1)) * m)
    let r₁ := (max a B + b) / 2
    have hmax : max a B < b := max_lt hab hgt
    have hr₁ : r₁ ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_lt (le_max_left a B) (by dsimp [r₁]; linarith), by dsimp [r₁]; linarith⟩
    have hr₁_gt : Real.sqrt (-(-m) / (2 * (2 * α - 1) / α)) < r₁ := by
      have harg : -(-m) / (2 * (2 * α - 1) / α) = α / (2 * (2 * α - 1)) * m := by
        field_simp [hα, h2α]
      rw [harg]; exact lt_of_le_of_lt (le_max_right a B) (by dsimp [r₁]; linarith)
    have h1 := quad_pos_of_gt_sqrt hpos_coeff (neg_lt_zero.mpr hm_pos)
      (lt_of_le_of_lt ha hr₁.1) hr₁_gt
    have h2 : 2 * (2 * α - 1) / α * r₁ ^ 2 + -m = -(2 * (1 - 2 * α) / α * r₁ ^ 2 + m) := by
      field_simp [hα]; ring
    linarith [hQ_pos r₁ hr₁]

/-! ### 3. Sufficiency, Maximal-Domain Existence & Corollary 3.12 -/

theorem isSpacelikeKAlphaTranslatorOn_lightlikeAxis_of_deriv_eq {α : ℝ}
    {S : Set ℝ} (hS_open : IsOpen S) (hS_pos : ∀ r ∈ S, 0 < r)
    {φ f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f S)
    (hf'_eq : ∀ r ∈ S, deriv f r = φ r) (hφ_diff : DifferentiableOn ℝ φ S)
    (hφ_pos : ∀ r ∈ S, 0 < φ r)
    (hφ_ode : ∀ r ∈ S, 0 < deriv φ r / (8 * r * φ r ^ 2) ∧
        (deriv φ r / (8 * r * φ r ^ 2)) ^ α = 1 / Real.sqrt (φ r)) :
    DifferentiableOn ℝ (deriv f) S ∧
      ∀ t₁ t₂ : ℝ, IsSpacelikeKAlphaTranslatorOn α ![0, -1, -1]
        (rotLightlikeAxisParam f) (rotLightlikeAxisSpacelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ S ∧ x 1 ∈ Set.Ioo t₁ t₂} := by
  have hf'_diff : DifferentiableOn ℝ (deriv f) S := hφ_diff.congr hf'_eq
  refine ⟨hf'_diff, fun t₁ t₂ x hx ↦ ?_⟩
  have hr := hx.1
  have hr_ne : x 0 ≠ 0 := ne_of_gt (hS_pos (x 0) hr)
  have hf_nhds : ∀ᶠ r in nhds (x 0), DifferentiableAt ℝ f r :=
    Filter.eventually_of_mem (hS_open.mem_nhds hr) fun r hrm ↦
      hf_diff.differentiableAt (hS_open.mem_nhds hrm)
  have hf''_eq : deriv (deriv f) (x 0) = deriv φ (x 0) :=
    ((hφ_diff.differentiableAt (hS_open.mem_nhds hr)).hasDerivAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hS_open.mem_nhds hr) hf'_eq)).deriv
  have hsp : 0 < deriv f (x 0) := by rw [hf'_eq (x 0) hr]; exact hφ_pos (x 0) hr
  have hsp_surf := (rotLightlikeAxis_spacelike_iff hf_nhds.self_of_nhds hr_ne).mpr hsp
  have hK_eq : PseudoEuclidean.gaussCurv minkowski3Sign (rotLightlikeAxisParam f)
      (rotLightlikeAxisSpacelikeNormal f) x = deriv φ (x 0) / (8 * x 0 * φ (x 0) ^ 2) := by
    rw [rotLightlikeAxis_gaussCurv_spacelike hf_nhds
      (hf'_diff.differentiableAt (hS_open.mem_nhds hr)) hr_ne hsp, hf'_eq (x 0) hr, hf''_eq]
  obtain ⟨hK_pos, hK_pow⟩ := hφ_ode (x 0) hr
  refine ⟨hsp_surf, hsp_surf.isNonDegenerateAt,
    (rotLightlikeAxisSpacelikeNormal_isUnitNormalAt hf_nhds.self_of_nhds hsp).1,
    by rwa [hK_eq], ?_⟩
  rw [hK_eq, hK_pow, minkowski3Inner_spacelikeNormal, hf'_eq (x 0) hr]
  have hsq_ne : Real.sqrt (φ (x 0)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hφ_pos (x 0) hr))
  simp; field_simp [hsq_ne]; ring

theorem lightlikeAxisSpacelikeDerivGen_ode {α m : ℝ} {S : Set ℝ}
    (hα : α ≠ 0) (hα2 : α ≠ 1 / 2) (hS_pos : ∀ r ∈ S, 0 < r)
    (hQ_pos : ∀ r ∈ S, 0 < 2 * (1 - 2 * α) / α * r ^ 2 + m) :
    DifferentiableOn ℝ (lightlikeAxisSpacelikeDerivGen α m) S ∧
      (∀ r ∈ S, 0 < lightlikeAxisSpacelikeDerivGen α m r) ∧
      ∀ r ∈ S, 0 < deriv (lightlikeAxisSpacelikeDerivGen α m) r /
          (8 * r * lightlikeAxisSpacelikeDerivGen α m r ^ 2) ∧
        (deriv (lightlikeAxisSpacelikeDerivGen α m) r /
          (8 * r * lightlikeAxisSpacelikeDerivGen α m r ^ 2)) ^ α =
          1 / Real.sqrt (lightlikeAxisSpacelikeDerivGen α m r) := by
  have h12α : 1 - 2 * α ≠ 0 := by intro h; apply hα2; linarith
  let q : ℝ := 2 * α / (1 - 2 * α)
  have hφ_at : ∀ r ∈ S, HasDerivAt (lightlikeAxisSpacelikeDerivGen α m)
      (8 * r * (2 * (1 - 2 * α) / α * r ^ 2 + m) ^ (q - 1)) r := fun r hr ↦ by
    have hQ_at := ((hasDerivAt_sq_real r).const_mul (2 * (1 - 2 * α) / α)).add_const m
    refine (hQ_at.rpow_const (p := q) (Or.inl (ne_of_gt (hQ_pos r hr)))).congr_deriv ?_
    dsimp [q]; field_simp [hα, h12α]; ring
  refine ⟨fun r hr ↦ (hφ_at r hr).differentiableAt.differentiableWithinAt,
    fun r hr ↦ Real.rpow_pos_of_pos (hQ_pos r hr) _, fun r hr ↦ ?_⟩
  let Q := 2 * (1 - 2 * α) / α * r ^ 2 + m
  have hQp : 0 < Q := hQ_pos r hr
  have hquot : deriv (lightlikeAxisSpacelikeDerivGen α m) r /
      (8 * r * lightlikeAxisSpacelikeDerivGen α m r ^ 2) = Q ^ (-(1 / (1 - 2 * α))) := by
    rw [(hφ_at r hr).deriv]; change 8 * r * Q ^ (q - 1) / (8 * r * (Q ^ q) ^ 2) = _
    have hsq : (Q ^ q) ^ 2 = Q ^ (2 * q) := by
      rw [← Real.rpow_natCast (Q ^ q), ← Real.rpow_mul (le_of_lt hQp)]; push_cast; ring_nf
    rw [hsq, show 8 * r * Q ^ (q - 1) / (8 * r * Q ^ (2 * q)) =
        (8 * r / (8 * r)) * (Q ^ (q - 1) * (Q ^ (2 * q))⁻¹) by ring,
      div_self (mul_ne_zero (by norm_num) (ne_of_gt (hS_pos r hr))), one_mul,
      ← Real.rpow_neg (le_of_lt hQp), ← Real.rpow_add hQp]
    congr 1; dsimp [q]; field_simp [h12α]; ring
  refine ⟨by rw [hquot]; exact Real.rpow_pos_of_pos hQp _, ?_⟩
  change (deriv (lightlikeAxisSpacelikeDerivGen α m) r /
      (8 * r * lightlikeAxisSpacelikeDerivGen α m r ^ 2)) ^ α = 1 / Real.sqrt (Q ^ q)
  rw [hquot, Real.sqrt_eq_rpow, one_div ((Q ^ q) ^ _), ← Real.rpow_mul (le_of_lt hQp),
    ← Real.rpow_mul (le_of_lt hQp), ← Real.rpow_neg (le_of_lt hQp)]
  congr 1; dsimp [q]; field_simp [hα, h12α]

/-- **Theorem 3.11 (, maximal-domain existence for `α = 1/2`)**: for every
`m > 0`, `r₀ > 0`, and `c₀ ∈ ℝ`, `f(r) = c₀ + ∫_{r₀}^r m exp(4 t²) dt` defines a spacelike
rotational `K^{1/2}`-translator with lightlike axis on `(0, ∞) × (t₁, t₂)`. -/
theorem isSpacelikeKAlphaTranslatorOn_lightlikeAxis_half {m r₀ c₀ : ℝ}
    (hm : 0 < m) (hr₀ : r₀ ∈ Set.Ioi 0) :
    let f : ℝ → ℝ := fun r ↦ c₀ + ∫ t in r₀..r, lightlikeAxisSpacelikeDerivHalf m t
    DifferentiableOn ℝ f (Set.Ioi 0) ∧ DifferentiableOn ℝ (deriv f) (Set.Ioi 0) ∧
      (∀ r ∈ Set.Ioi 0, deriv f r = lightlikeAxisSpacelikeDerivHalf m r) ∧
      ∀ t₁ t₂ : ℝ, IsSpacelikeKAlphaTranslatorOn (1 / 2) ![0, -1, -1]
        (rotLightlikeAxisParam f) (rotLightlikeAxisSpacelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioi 0 ∧ x 1 ∈ Set.Ioo t₁ t₂} := by
  intro f
  obtain ⟨hf_diff, hf'_eq⟩ := exists_integral_eq_of_deriv_eq_open isOpen_Ioi (convex_Ioi 0) hr₀
    (by unfold lightlikeAxisSpacelikeDerivHalf; fun_prop :
      Continuous (lightlikeAxisSpacelikeDerivHalf m)).continuousOn c₀
  have hφ_at : ∀ r : ℝ, HasDerivAt (lightlikeAxisSpacelikeDerivHalf m)
      (8 * r * lightlikeAxisSpacelikeDerivHalf m r) r := fun r ↦
    (((hasDerivAt_sq_real r).const_mul 4).exp.const_mul m).congr_deriv
      (by dsimp [lightlikeAxisSpacelikeDerivHalf]; ring)
  obtain ⟨hf'_diff, htrans⟩ := isSpacelikeKAlphaTranslatorOn_lightlikeAxis_of_deriv_eq
    isOpen_Ioi (fun _ hr ↦ hr) hf_diff hf'_eq
    (fun r _ ↦ (hφ_at r).differentiableAt.differentiableWithinAt)
    (fun r _ ↦ mul_pos hm (Real.exp_pos _)) fun r hr ↦ by
      have hφ_pos : 0 < lightlikeAxisSpacelikeDerivHalf m r := mul_pos hm (Real.exp_pos _)
      have hquot : deriv (lightlikeAxisSpacelikeDerivHalf m) r /
          (8 * r * lightlikeAxisSpacelikeDerivHalf m r ^ 2) =
          1 / lightlikeAxisSpacelikeDerivHalf m r := by
        rw [(hφ_at r).deriv]; field_simp [ne_of_gt hr, ne_of_gt hφ_pos]
      refine ⟨by rw [hquot]; exact one_div_pos.mpr hφ_pos, ?_⟩
      rw [hquot, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
  exact ⟨hf_diff, hf'_diff, hf'_eq, htrans⟩

private lemma isSpacelikeKAlphaTranslatorOn_lightlikeAxis_gen_of_open {α m r₀ c₀ : ℝ}
    {S : Set ℝ} (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (hS_pos : ∀ r ∈ S, 0 < r)
    (hα : α ≠ 0) (hα2 : α ≠ 1 / 2) (hr₀ : r₀ ∈ S)
    (hQ_pos : ∀ r ∈ S, 0 < 2 * (1 - 2 * α) / α * r ^ 2 + m) :
    let f : ℝ → ℝ := fun r ↦ c₀ + ∫ t in r₀..r, lightlikeAxisSpacelikeDerivGen α m t
    DifferentiableOn ℝ f S ∧ DifferentiableOn ℝ (deriv f) S ∧
      (∀ r ∈ S, deriv f r = lightlikeAxisSpacelikeDerivGen α m r) ∧
      ∀ t₁ t₂ : ℝ, IsSpacelikeKAlphaTranslatorOn α ![0, -1, -1]
        (rotLightlikeAxisParam f) (rotLightlikeAxisSpacelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ S ∧ x 1 ∈ Set.Ioo t₁ t₂} := by
  intro f
  obtain ⟨hφ_diff, hφ_pos, hφ_ode⟩ := lightlikeAxisSpacelikeDerivGen_ode hα hα2 hS_pos hQ_pos
  obtain ⟨hf_diff, hf'_eq⟩ :=
    exists_integral_eq_of_deriv_eq_open hS_open hS_conv hr₀ hφ_diff.continuousOn c₀
  obtain ⟨hf'_diff, htrans⟩ := isSpacelikeKAlphaTranslatorOn_lightlikeAxis_of_deriv_eq
    hS_open hS_pos hf_diff hf'_eq hφ_diff hφ_pos hφ_ode
  exact ⟨hf_diff, hf'_diff, hf'_eq, htrans⟩

/-- **Theorem 3.11 (, maximal-domain existence for `0 < α < 1/2`)** and
left-endpoint degeneration limit (`main.tex` line 429): for `0 < α < 1/2` and `m ∈ ℝ`,
`lightlikeAxisSpacelikeDerivGen α m` generates a spacelike rotational `K^α`-translator on
`(a, ∞) × (t₁, t₂)` where `a = √(α / (2 * (2 * α - 1)) * m)` if `m < 0` and `a = 0` if
`m ≥ 0`, with `f'(r) → 0` as `r → a⁺` when `m < 0`. -/
theorem isSpacelikeKAlphaTranslatorOn_lightlikeAxis_lt_half {α m r₀ c₀ : ℝ}
    (hα_pos : 0 < α) (hα_half : α < 1 / 2)
    (hr₀ : r₀ ∈ Set.Ioi (if m < 0 then Real.sqrt (α / (2 * (2 * α - 1)) * m) else 0)) :
    let a := if m < 0 then Real.sqrt (α / (2 * (2 * α - 1)) * m) else 0
    let f : ℝ → ℝ := fun r ↦ c₀ + ∫ t in r₀..r, lightlikeAxisSpacelikeDerivGen α m t
    0 ≤ a ∧ DifferentiableOn ℝ f (Set.Ioi a) ∧ DifferentiableOn ℝ (deriv f) (Set.Ioi a) ∧
      (∀ r ∈ Set.Ioi a, deriv f r = lightlikeAxisSpacelikeDerivGen α m r) ∧
      (∀ t₁ t₂ : ℝ, IsSpacelikeKAlphaTranslatorOn α ![0, -1, -1]
        (rotLightlikeAxisParam f) (rotLightlikeAxisSpacelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioi a ∧ x 1 ∈ Set.Ioo t₁ t₂}) ∧
      (m < 0 → Filter.Tendsto (deriv f) (nhdsWithin a (Set.Ioi a)) (nhds 0)) := by
  intro a f
  have h12α : 1 - 2 * α ≠ 0 := by linarith
  have h2α : 2 * α - 1 ≠ 0 := by linarith
  have hq_pos : 0 < 2 * α / (1 - 2 * α) := div_pos (by linarith) (by linarith)
  have hc_pos : 0 < 2 * (1 - 2 * α) / α := div_pos (by linarith) hα_pos
  have ha_nonneg : 0 ≤ a := by dsimp [a]; split_ifs <;> positivity
  have hQ_pos : ∀ r ∈ Set.Ioi a, 0 < 2 * (1 - 2 * α) / α * r ^ 2 + m := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_le_of_lt ha_nonneg hr
    by_cases hm_neg : m < 0
    · have ha_eq : a = Real.sqrt (α / (2 * (2 * α - 1)) * m) :=
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hm_neg)
      have harg : -m / (2 * (1 - 2 * α) / α) = α / (2 * (2 * α - 1)) * m := by
        field_simp [ne_of_gt hα_pos, h12α, h2α]; ring
      exact quad_pos_of_gt_sqrt hc_pos hm_neg hr_pos (by rwa [harg, ← ha_eq])
    · push Not at hm_neg; linarith [mul_pos hc_pos (sq_pos_of_pos hr_pos)]
  obtain ⟨hf_diff, hf'_diff, hf'_eq, htrans⟩ :=
    isSpacelikeKAlphaTranslatorOn_lightlikeAxis_gen_of_open isOpen_Ioi (convex_Ioi a)
      (fun r hr ↦ lt_of_le_of_lt ha_nonneg hr) (ne_of_gt hα_pos) (ne_of_lt hα_half) hr₀ hQ_pos
  refine ⟨ha_nonneg, hf_diff, hf'_diff, hf'_eq, htrans, fun hm_neg ↦ ?_⟩
  have ha_eq : a = Real.sqrt (α / (2 * (2 * α - 1)) * m) :=
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hm_neg)
  have harg_pos : 0 < α / (2 * (2 * α - 1)) * m :=
    mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg hα_pos (by linarith)) hm_neg
  have hcont_all : Continuous (lightlikeAxisSpacelikeDerivGen α m) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (le_of_lt hq_pos)
  have hval : lightlikeAxisSpacelikeDerivGen α m a = 0 := by
    dsimp [lightlikeAxisSpacelikeDerivGen]
    have hQa : 2 * (1 - 2 * α) / α * a ^ 2 + m = 0 := by
      rw [ha_eq, Real.sq_sqrt (le_of_lt harg_pos)]; field_simp [ne_of_gt hα_pos, h12α, h2α]; ring
    rw [hQa, Real.zero_rpow (ne_of_gt hq_pos)]
  rw [← hval]
  exact hcont_all.continuousWithinAt.tendsto.congr'
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun r hr ↦ (hf'_eq r hr).symm)

/-- **Theorem 3.11 (, maximal-domain existence for `α ∉ [0, 1/2]`)**: for
`α < 0 ∨ 1/2 < α` and `m > 0`, `lightlikeAxisSpacelikeDerivGen α m` generates a spacelike
rotational `K^α`-translator on `(0, √(α / (2 * (2 * α - 1)) * m)) × (t₁, t₂)`. -/
theorem isSpacelikeKAlphaTranslatorOn_lightlikeAxis_not_mem_Icc {α m r₀ c₀ : ℝ}
    (hα_out : α < 0 ∨ 1 / 2 < α) (hm : 0 < m)
    (hr₀ : r₀ ∈ Set.Ioo 0 (Real.sqrt (α / (2 * (2 * α - 1)) * m))) :
    let b := Real.sqrt (α / (2 * (2 * α - 1)) * m)
    let f : ℝ → ℝ := fun r ↦ c₀ + ∫ t in r₀..r, lightlikeAxisSpacelikeDerivGen α m t
    0 < b ∧ DifferentiableOn ℝ f (Set.Ioo 0 b) ∧ DifferentiableOn ℝ (deriv f) (Set.Ioo 0 b) ∧
      (∀ r ∈ Set.Ioo 0 b, deriv f r = lightlikeAxisSpacelikeDerivGen α m r) ∧
      ∀ t₁ t₂ : ℝ, IsSpacelikeKAlphaTranslatorOn α ![0, -1, -1]
        (rotLightlikeAxisParam f) (rotLightlikeAxisSpacelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo 0 b ∧ x 1 ∈ Set.Ioo t₁ t₂} := by
  intro b f
  have hα : α ≠ 0 := by rcases hα_out with h | h <;> linarith
  have h2α : 2 * α - 1 ≠ 0 := by rcases hα_out with h | h <;> linarith
  have hcoeff_pos : 0 < α / (2 * (2 * α - 1)) := by
    rcases hα_out with h | h
    · exact div_pos_of_neg_of_neg h (by linarith)
    · exact div_pos (by linarith) (by linarith)
  have hpos_coeff : 0 < 2 * (2 * α - 1) / α := by
    rcases hα_out with h | h
    · exact div_pos_of_neg_of_neg (by linarith) h
    · exact div_pos (by linarith) (by linarith)
  have hQ_pos : ∀ r ∈ Set.Ioo 0 b, 0 < 2 * (1 - 2 * α) / α * r ^ 2 + m := fun r hr ↦ by
    have harg : m / (2 * (2 * α - 1) / α) = α / (2 * (2 * α - 1)) * m := by field_simp [hα, h2α]
    have h1 := quad_pos_of_lt_sqrt hpos_coeff hm hr.1 (by rw [harg]; exact hr.2)
    have h2 : 2 * (1 - 2 * α) / α * r ^ 2 = -(2 * (2 * α - 1) / α * r ^ 2) := by
      field_simp [hα]; ring
    linarith
  exact ⟨Real.sqrt_pos.mpr (mul_pos hcoeff_pos hm),
    isSpacelikeKAlphaTranslatorOn_lightlikeAxis_gen_of_open isOpen_Ioo (convex_Ioo 0 b)
      (fun (r : ℝ) (hr : r ∈ Set.Ioo 0 b) ↦ hr.1) hα (by rcases hα_out with h | h <;> linarith)
      hr₀ hQ_pos⟩

/-- **Corollary 3.12**: for every `m, c₀ ∈ ℝ`, the explicit polynomial
profile `f(r) = c₀ + (4/3) r³ + m r` defines a spacelike rotational `K^{1/4}`-translator with
lightlike axis on `(a, ∞) × (t₁, t₂)` where `a = √(-m)/2` if `m < 0` and `a = 0` if `m ≥ 0`. -/
theorem isSpacelikeKAlphaTranslatorOn_lightlikeAxis_quarter (m c₀ : ℝ) :
    let a := if m < 0 then Real.sqrt (-m) / 2 else 0
    let f : ℝ → ℝ := fun r ↦ c₀ + 4 / 3 * r ^ 3 + m * r
    0 ≤ a ∧ DifferentiableOn ℝ f (Set.Ioi a) ∧ DifferentiableOn ℝ (deriv f) (Set.Ioi a) ∧
      (∀ r ∈ Set.Ioi a, deriv f r = 4 * r ^ 2 + m) ∧
      ∀ t₁ t₂ : ℝ, IsSpacelikeKAlphaTranslatorOn (1 / 4) ![0, -1, -1]
        (rotLightlikeAxisParam f) (rotLightlikeAxisSpacelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioi a ∧ x 1 ∈ Set.Ioo t₁ t₂} := by
  intro a f
  have ha_nonneg : 0 ≤ a := by dsimp [a]; split_ifs <;> positivity
  have hf_at : ∀ r : ℝ, HasDerivAt f (4 * r ^ 2 + m) r := fun r ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ m * t) m r := by simpa using (hasDerivAt_id r).const_mul m
    convert (((hasDerivAt_cube_real r).const_mul (4 / 3)).const_add c₀).fun_add hlin using 1; ring
  have hφ_at : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2 + m) (8 * r) r := fun r ↦
    ((hasDerivAt_sq_real r).const_mul 4).add_const m |>.congr_deriv (by ring)
  have hφ_pos : ∀ r ∈ Set.Ioi a, 0 < 4 * r ^ 2 + m := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_le_of_lt ha_nonneg hr
    by_cases hm_neg : m < 0
    · have ha_eq : a = Real.sqrt (-m) / 2 := ite_eq_left_iff.mpr fun h ↦ False.elim (h hm_neg)
      have harg : Real.sqrt (-m / 4) = Real.sqrt (-m) / 2 := by
        rw [Real.sqrt_div (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      exact quad_pos_of_gt_sqrt (by norm_num) hm_neg hr_pos (by rwa [harg, ← ha_eq])
    · push Not at hm_neg; linarith [sq_pos_of_pos hr_pos]
  obtain ⟨hf'_diff, htrans⟩ := isSpacelikeKAlphaTranslatorOn_lightlikeAxis_of_deriv_eq
    isOpen_Ioi (fun r hr ↦ lt_of_le_of_lt ha_nonneg hr)
    (fun r _ ↦ (hf_at r).differentiableAt.differentiableWithinAt) (fun r _ ↦ (hf_at r).deriv)
    (fun r _ ↦ (hφ_at r).differentiableAt.differentiableWithinAt) hφ_pos fun r hr ↦ by
      have hup : 0 < 4 * r ^ 2 + m := hφ_pos r hr
      have hquot : deriv (fun t : ℝ ↦ 4 * t ^ 2 + m) r / (8 * r * (4 * r ^ 2 + m) ^ 2) =
          1 / (4 * r ^ 2 + m) ^ 2 := by
        rw [(hφ_at r).deriv]; field_simp [ne_of_gt (lt_of_le_of_lt ha_nonneg hr), ne_of_gt hup]
      exact ⟨by rw [hquot]; exact one_div_pos.mpr (sq_pos_of_pos hup),
        by rw [hquot]; exact rpow_quarter_eq_inv_sqrt hup⟩
  exact ⟨ha_nonneg, fun r _ ↦ (hf_at r).differentiableAt.differentiableWithinAt,
    hf'_diff, fun r _ ↦ (hf_at r).deriv, htrans⟩

/-- **Corollary 3.12 (, necessity / classification for `α = 1/4`)**: every
spacelike rotational `K^{1/4}`-translator with lightlike rotation axis `ℝ (e₂ + e₃)` and speed
`![0, -1, -1]` on `(a, b) × (t₁, t₂)` (`0 ≤ a < b`, `t₁ < t₂`) has polynomial generating curve
`f(r) = c₀ + (4/3) r³ + m r` for some `m, c₀ ∈ ℝ` with
`(if m < 0 then √(-m) / 2 else 0) ≤ a`. -/
theorem spacelike_lightlikeAxis_quarter_classification {a b t₁ t₂ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (ht : t₁ < t₂) {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hsol : IsSpacelikeKAlphaTranslatorOn (1 / 4) ![0, -1, -1] (rotLightlikeAxisParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo t₁ t₂}) :
    ∃ m : ℝ, (if m < 0 then Real.sqrt (-m) / 2 else 0) ≤ a ∧
      ∃ c₀ : ℝ, ∀ r ∈ Set.Ioo a b, f r = c₀ + 4 / 3 * r ^ 3 + m * r := by
  obtain ⟨_, hmid_case, _⟩ :=
    spacelike_lightlikeAxis_classification (by norm_num) ha hab ht hf1 hf2 hsol
  obtain ⟨m, hdom, c₁, hc₁⟩ := hmid_case ⟨by norm_num, by norm_num⟩
  have ha_bound : (if m < 0 then Real.sqrt (-m) / 2 else 0) ≤ a := by
    rcases hdom with hm0 | ⟨hm_neg, ha_sq⟩
    · rw [ite_eq_right (not_lt.mpr hm0)]; exact ha
    · rw [ite_eq_left hm_neg]
      have harg : ((1 : ℝ) / 4) / (2 * (2 * ((1 : ℝ) / 4) - 1)) * m = -m / 4 := by ring
      have hsqrt : Real.sqrt (-m / 4) = Real.sqrt (-m) / 2 := by
        rw [Real.sqrt_div (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rwa [harg, hsqrt] at ha_sq
  have hprof : ∀ t : ℝ, lightlikeAxisSpacelikeDerivGen (1 / 4) m t = 4 * t ^ 2 + m := fun t ↦ by
    rw [lightlikeAxisSpacelikeDerivGen_def]
    have h1 : 2 * (1 - 2 * ((1 : ℝ) / 4)) / ((1 : ℝ) / 4) = 4 := by norm_num
    have h2 : 2 * ((1 : ℝ) / 4) / (1 - 2 * ((1 : ℝ) / 4)) = 1 := by norm_num
    rw [h1, h2, Real.rpow_one]
  let r₀ : ℝ := (a + b) / 2
  let P : ℝ → ℝ := fun r ↦ 4 / 3 * r ^ 3 + m * r
  have hP_at : ∀ t : ℝ, HasDerivAt P (lightlikeAxisSpacelikeDerivGen (1 / 4) m t) t := fun t ↦ by
    rw [hprof]
    have hlin : HasDerivAt (fun u : ℝ ↦ m * u) m t := by simpa using (hasDerivAt_id t).const_mul m
    convert ((hasDerivAt_cube_real t).const_mul (4 / 3)).fun_add hlin using 1; ring
  have hcont : Continuous (lightlikeAxisSpacelikeDerivGen (1 / 4) m) := by
    rw [funext hprof]; fun_prop
  refine ⟨m, ha_bound, c₁ - P r₀, fun r hr ↦ ?_⟩
  have hint : ∫ t in r₀..r, lightlikeAxisSpacelikeDerivGen (1 / 4) m t = P r - P r₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hP_at x)
      (hcont.intervalIntegrable r₀ r)
  rw [hc₁ r hr, hint]; dsimp [P]; ring

/-- Explicit `m = 0` power-law family (`main.tex` line 462): for `0 < α < 1/2` and `c₀ ∈ ℝ`,
`f_α(r) = c₀ + ((1 - 2α)/(1 + 2α)) (2(1 - 2α)/α)^(2α/(1 - 2α)) r^((1 + 2α)/(1 - 2α))`
defines a spacelike rotational `K^α`-translator with lightlike axis on `(0, ∞) × (t₁, t₂)`. -/
theorem isSpacelikeKAlphaTranslatorOn_lightlikeAxis_zero_const {α : ℝ}
    (hα_pos : 0 < α) (hα_half : α < 1 / 2) (c₀ : ℝ) :
    let f : ℝ → ℝ := fun r ↦ c₀ + (1 - 2 * α) / (1 + 2 * α) *
      (2 * (1 - 2 * α) / α) ^ (2 * α / (1 - 2 * α)) * r ^ ((1 + 2 * α) / (1 - 2 * α))
    DifferentiableOn ℝ f (Set.Ioi 0) ∧ DifferentiableOn ℝ (deriv f) (Set.Ioi 0) ∧
      (∀ r ∈ Set.Ioi 0, deriv f r = lightlikeAxisSpacelikeDerivGen α 0 r) ∧
      ∀ t₁ t₂ : ℝ, IsSpacelikeKAlphaTranslatorOn α ![0, -1, -1]
        (rotLightlikeAxisParam f) (rotLightlikeAxisSpacelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioi 0 ∧ x 1 ∈ Set.Ioo t₁ t₂} := by
  intro f
  have h12α : 1 - 2 * α ≠ 0 := by linarith
  have h1p2α : 1 + 2 * α ≠ 0 := by linarith
  have hc_pos : 0 < 2 * (1 - 2 * α) / α := div_pos (by linarith) hα_pos
  have hf_at : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt f (lightlikeAxisSpacelikeDerivGen α 0 r) r := by
    intro r hr
    refine (((hasDerivAt_id r).rpow_const (p := (1 + 2 * α) / (1 - 2 * α))
      (Or.inl (ne_of_gt hr))).const_mul ((1 - 2 * α) / (1 + 2 * α) *
        (2 * (1 - 2 * α) / α) ^ (2 * α / (1 - 2 * α))) |>.const_add c₀).congr_deriv ?_
    dsimp [lightlikeAxisSpacelikeDerivGen]
    rw [add_zero, Real.mul_rpow (le_of_lt hc_pos) (sq_nonneg r),
      show r ^ 2 = r ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul (le_of_lt hr),
      show (1 + 2 * α) / (1 - 2 * α) - 1 = 4 * α / (1 - 2 * α) by field_simp [h12α]; ring,
      show 2 * (2 * α / (1 - 2 * α)) = 4 * α / (1 - 2 * α) by ring]
    have hcancel : ((1 - 2 * α) / (1 + 2 * α)) * ((1 + 2 * α) / (1 - 2 * α)) = 1 := by
      field_simp [h12α, h1p2α]
    linear_combination ((2 * (1 - 2 * α) / α) ^ (2 * α / (1 - 2 * α)) *
      r ^ (4 * α / (1 - 2 * α))) * hcancel
  obtain ⟨hφ_diff, hφ_pos, hφ_ode⟩ := lightlikeAxisSpacelikeDerivGen_ode
    (ne_of_gt hα_pos) (ne_of_lt hα_half) (fun (r : ℝ) (hr : r ∈ Set.Ioi 0) ↦ hr)
    (fun (r : ℝ) (hr : r ∈ Set.Ioi 0) ↦ by rw [add_zero]; exact mul_pos hc_pos (sq_pos_of_pos hr))
  obtain ⟨hf'_diff, htrans⟩ := isSpacelikeKAlphaTranslatorOn_lightlikeAxis_of_deriv_eq
    isOpen_Ioi (fun (r : ℝ) (hr : r ∈ Set.Ioi 0) ↦ hr)
    (fun r hr ↦ (hf_at r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hf_at r hr).deriv) hφ_diff hφ_pos hφ_ode
  exact ⟨fun r hr ↦ (hf_at r hr).differentiableAt.differentiableWithinAt,
    hf'_diff, fun r hr ↦ (hf_at r hr).deriv, htrans⟩

end Papers.arxiv_2202_06131
