module

/- Source paper attribution (adapted work):
Author: Thomas Ransford.
Title: "The norm of the resolvent of the Volterra operator",
arXiv:2206.09937 (v2, 25 July 2022), https://arxiv.org/abs/2206.09937
Copyright (c) 2022 Thomas Ransford. Licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties (CC BY 4.0, Section 5 disclaimer of warranties).
Adaptation notice: This Lean 4 formalization is an AI-generated adaptation of the
source preprint; Thomas Ransford does not endorse this adaptation (no endorsement). -/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent

/-!
# Transcendental Characteristic Roots for the Volterra Resolvent

This module analyzes the two real transcendental root equations governing the eigenvalues below
$|\mu|^2$ of $(V - \mu I)^* (V - \mu I)$ for the Volterra operator $V$ on $L^2[0, 1]$ at
$\mu = \alpha + i\beta \in \mathbb{C} \setminus \{0\}$:

1. **Hyperbolic regime ($\beta^2 < \alpha$)**: the equation
   $$\coth\Bigl(\frac{\gamma}{\beta^2 + \gamma^2}\Bigr) = \frac{\alpha}{\gamma}$$
   admits no positive root when $\alpha \le \beta^2$, and admits a unique positive root
   `Papers.arxiv_2206_09937.volterraHyperbolicRoot α β` (lying in $(0, \alpha)$) when
   $\beta^2 < \alpha$.
2. **Trigonometric regime ($\alpha < \beta^2$, $\beta \ne 0$)**: the equation
   $$\cot\Bigl(\frac{\gamma}{\beta^2 - \gamma^2}\Bigr) = \frac{\alpha}{\gamma}$$
   admits a unique positive root `Papers.arxiv_2206_09937.volterraTrigRoot α β` satisfying
   $\gamma / (\beta^2 - \gamma^2) \in (0, \pi)$, and this root is minimal among all roots
   $\gamma \in (0, |\beta|)$ away from the poles of $\cot$.

From these root characterizations, we derive the closed-form evaluation at $\alpha = 0$ (governing
the imaginary-axis resolvent norm) and the singular asymptotic expansion at $\beta = 0$ as
$\alpha \to 0^+$ (governing the positive real-axis resolvent norm explosion).

## Main declarations

* `Papers.arxiv_2206_09937.not_exists_pos_coth_eq_div_of_le_sq`: nonexistence of positive
  solutions to $\coth(\gamma / (\beta^2 + \gamma^2)) = \alpha / \gamma$ when $\alpha \le \beta^2$.
* `Papers.arxiv_2206_09937.existsUnique_volterraHyperbolicRoot`,
  `Papers.arxiv_2206_09937.coth_eq_div_pos_iff_mem_Ioo`,
  `Papers.arxiv_2206_09937.volterraHyperbolicRoot`,
  `Papers.arxiv_2206_09937.volterraHyperbolicRoot_of_le_sq`,
  `Papers.arxiv_2206_09937.volterraHyperbolicRoot_mem_Ioo`,
  `Papers.arxiv_2206_09937.volterraHyperbolicRoot_pos`,
  `Papers.arxiv_2206_09937.volterraHyperbolicRoot_lt`,
  `Papers.arxiv_2206_09937.coth_volterraHyperbolicRoot`,
  `Papers.arxiv_2206_09937.eq_volterraHyperbolicRoot_of_coth_eq`,
  `Papers.arxiv_2206_09937.volterraHyperbolicRoot_neg_right`: existence, uniqueness, interval
  bounds, defining equation, and $\beta \mapsto -\beta$ symmetry of the hyperbolic characteristic
  root for $\beta^2 < \alpha$.
* `Papers.arxiv_2206_09937.existsUnique_volterraTrigRoot`,
  `Papers.arxiv_2206_09937.volterraTrigRoot`,
  `Papers.arxiv_2206_09937.volterraTrigRoot_of_not`,
  `Papers.arxiv_2206_09937.volterraTrigRoot_pos`,
  `Papers.arxiv_2206_09937.volterraTrigRoot_lt_abs`,
  `Papers.arxiv_2206_09937.volterraTrigRoot_div_mem_Ioo`,
  `Papers.arxiv_2206_09937.cot_volterraTrigRoot`,
  `Papers.arxiv_2206_09937.sin_volterraTrigRoot_ne_zero`,
  `Papers.arxiv_2206_09937.eq_volterraTrigRoot_of_cot_eq`,
  `Papers.arxiv_2206_09937.volterraTrigRoot_neg_right`,
  `Papers.arxiv_2206_09937.volterraTrigRoot_le_of_cot_eq`: existence, uniqueness in the
  fundamental branch, $\beta \mapsto -\beta$ symmetry, and global minimality on $(0, |\beta|)$ of
  the trigonometric characteristic root for $\alpha < \beta^2$, $\beta \ne 0$.
* `Papers.arxiv_2206_09937.inv_volterraTrigRoot_zero`,
  `Papers.arxiv_2206_09937.inv_sqrt_volterraTrigRoot_zero`: explicit quadratic closed form at
  $\alpha = 0$, $\beta \ne 0$.
* `Papers.arxiv_2206_09937.inv_sqrt_sq_sub_volterraHyperbolicRoot_zero_sq`,
  `Papers.arxiv_2206_09937.volterraHyperbolicRoot_zero_explosion_isBigO`: exact $\cosh$ identity
  for $\alpha > 0$ at $\beta = 0$ and singular asymptotic
  $e^{1/\alpha} / (2\alpha) + O(e^{-1/\alpha} / \alpha^2)$ as $\alpha \to 0^+$.

## Source correspondence

* `manuscript.tex` (`arXiv:2206.09937v2`):
  - Theorem 2.1 (`\label{T:main}`, parts `\label{I:i}` and `\label{I:iii}`) and Section 4, Case
    I: `not_exists_pos_coth_eq_div_of_le_sq`,
    `Papers.arxiv_2206_09937.existsUnique_volterraHyperbolicRoot`,
    `Papers.arxiv_2206_09937.coth_eq_div_pos_iff_mem_Ioo`,
    `Papers.arxiv_2206_09937.volterraHyperbolicRoot`,
    `Papers.arxiv_2206_09937.coth_volterraHyperbolicRoot`,
    `Papers.arxiv_2206_09937.eq_volterraHyperbolicRoot_of_coth_eq`.
  - Section 3, Remark (1): `Papers.arxiv_2206_09937.volterraHyperbolicRoot_neg_right`,
    `Papers.arxiv_2206_09937.volterraTrigRoot_neg_right`.
  - Theorem 2.1 (`\label{T:main}`, part `\label{I:iii}`) and Section 4, Case III:
    `existsUnique_volterraTrigRoot`,
    `Papers.arxiv_2206_09937.volterraTrigRoot`,
    `Papers.arxiv_2206_09937.cot_volterraTrigRoot`,
    `Papers.arxiv_2206_09937.eq_volterraTrigRoot_of_cot_eq`,
    `Papers.arxiv_2206_09937.volterraTrigRoot_le_of_cot_eq`.
  - Theorem 3.1: `Papers.arxiv_2206_09937.inv_volterraTrigRoot_zero`,
    `Papers.arxiv_2206_09937.inv_sqrt_volterraTrigRoot_zero`.
  - Theorem 3.2:
    `Papers.arxiv_2206_09937.inv_sqrt_sq_sub_volterraHyperbolicRoot_zero_sq`,
    `Papers.arxiv_2206_09937.volterraHyperbolicRoot_zero_explosion_isBigO`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09937

open Filter Real
open scoped Asymptotics Topology

/-! ### Case I: Hyperbolic characteristic root (`β ^ 2 < α`) -/

private def hypArg (β γ : ℝ) : ℝ :=
  γ / (β ^ 2 + γ ^ 2)

private def hypAux (β γ : ℝ) : ℝ :=
  γ * coth (γ / (β ^ 2 + γ ^ 2))

private lemma sq_add_sq_pos_of_pos (β : ℝ) {γ : ℝ} (hγ : 0 < γ) : 0 < β ^ 2 + γ ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg β) (sq_pos_of_pos hγ)

private lemma hypArg_pos (β : ℝ) {γ : ℝ} (hγ : 0 < γ) : 0 < hypArg β γ :=
  div_pos hγ (sq_add_sq_pos_of_pos β hγ)

private lemma self_lt_hypAux (β : ℝ) {γ : ℝ} (hγ : 0 < γ) : γ < hypAux β γ := by
  have hu : 1 < coth (γ / (β ^ 2 + γ ^ 2)) := one_lt_coth_of_pos (hypArg_pos β hγ)
  simpa [hypAux] using (lt_mul_iff_one_lt_right hγ).mpr hu

private lemma hasDerivAt_hypArg (β : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (hypArg β) ((β ^ 2 - γ ^ 2) / (β ^ 2 + γ ^ 2) ^ 2) γ := by
  have hd : 0 < β ^ 2 + γ ^ 2 := sq_add_sq_pos_of_pos β hγ
  have hden : HasDerivAt (fun t : ℝ ↦ β ^ 2 + t ^ 2) (2 * γ) γ := by
    convert (hasDerivAt_const γ (β ^ 2)).add (hasDerivAt_pow 2 γ) using 1
    ring
  refine ((hasDerivAt_id' γ).div hden hd.ne').congr_deriv ?_
  field_simp [hd.ne']
  ring

private lemma hasDerivAt_hypAux (β : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (hypAux β)
      ((sinh (2 * hypArg β γ) / 2 -
          hypArg β γ * ((β ^ 2 - γ ^ 2) / (β ^ 2 + γ ^ 2))) /
        sinh (hypArg β γ) ^ 2) γ := by
  set u := hypArg β γ
  have hd : 0 < β ^ 2 + γ ^ 2 := sq_add_sq_pos_of_pos β hγ
  have hu : 0 < u := hypArg_pos β hγ
  have hsh : sinh u ≠ 0 := (sinh_pos_iff.mpr hu).ne'
  have hcoth_d : HasDerivAt (fun t : ℝ ↦ coth (hypArg β t))
      ((-1 / sinh u ^ 2) * ((β ^ 2 - γ ^ 2) / (β ^ 2 + γ ^ 2) ^ 2)) γ :=
    HasDerivAt.comp γ (hasDerivAt_coth hu.ne') (hasDerivAt_hypArg β hγ)
  have hprod : HasDerivAt (hypAux β)
      (1 * coth u + γ * ((-1 / sinh u ^ 2) * ((β ^ 2 - γ ^ 2) / (β ^ 2 + γ ^ 2) ^ 2))) γ :=
    (hasDerivAt_id' γ).mul hcoth_d
  refine hprod.congr_deriv ?_
  have hs2 : sinh (2 * u) = 2 * sinh u * cosh u := sinh_two_mul u
  have hu_def : u = γ / (β ^ 2 + γ ^ 2) := rfl
  rw [coth_def, hs2, hu_def]
  field_simp [hsh, hd.ne']
  ring

private lemma deriv_hypAux_pos (β : ℝ) {γ : ℝ} (hγ : 0 < γ) : 0 < deriv (hypAux β) γ := by
  rw [(hasDerivAt_hypAux β hγ).deriv]
  set u := hypArg β γ
  have hd : 0 < β ^ 2 + γ ^ 2 := sq_add_sq_pos_of_pos β hγ
  have hu : 0 < u := hypArg_pos β hγ
  have hsh_pos : 0 < sinh u ^ 2 := sq_pos_of_pos (sinh_pos_iff.mpr hu)
  have hfrac_lt : (β ^ 2 - γ ^ 2) / (β ^ 2 + γ ^ 2) < 1 := by
    rw [div_lt_one hd]
    linarith [sq_pos_of_pos hγ]
  have hmul_lt : u * ((β ^ 2 - γ ^ 2) / (β ^ 2 + γ ^ 2)) < u :=
    (mul_lt_iff_lt_one_right hu).mpr hfrac_lt
  have hsinh_gt : 2 * u < sinh (2 * u) := self_lt_sinh_iff.mpr (by linarith)
  exact div_pos (by linarith) hsh_pos

private lemma strictMonoOn_hypAux (β : ℝ) : StrictMonoOn (hypAux β) (Set.Ioi 0) := by
  have hdiff : DifferentiableOn ℝ (hypAux β) (Set.Ioi 0) := fun γ hγ ↦
    (hasDerivAt_hypAux β hγ).differentiableAt.differentiableWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hdiff.continuousOn ?_
  rw [isOpen_Ioi.interior_eq]
  exact fun γ hγ ↦ deriv_hypAux_pos β hγ

private lemma tendsto_hypAux_nhdsGT_zero (β : ℝ) :
    Tendsto (hypAux β) (𝓝[>] 0) (𝓝 (β ^ 2)) := by
  by_cases hβ : β = 0
  · subst hβ
    have hcoth : Tendsto (fun γ : ℝ ↦ coth γ⁻¹) (𝓝[>] 0) (𝓝 1) :=
      tendsto_coth_atTop.comp tendsto_inv_nhdsGT_zero
    have hid : Tendsto (fun γ : ℝ ↦ γ) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun γ : ℝ ↦ γ * coth γ⁻¹) (𝓝[>] 0) (𝓝 (0 ^ 2)) := by
      simpa using hid.mul hcoth
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    simp only [hypAux]
    congr 2
    field_simp [hγ.ne']
    ring
  · have hb2 : β ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by positivity
    have hcont : ContinuousAt (fun γ : ℝ ↦ (β ^ 2 + γ ^ 2) * mulCoth (hypArg β γ)) 0 := by
      have harg : ContinuousAt (hypArg β) 0 :=
        continuousAt_id.div (continuousAt_const.add (continuous_pow 2).continuousAt) hb2
      exact (continuousAt_const.add (continuous_pow 2).continuousAt).mul
        (continuous_mulCoth.continuousAt.comp harg)
    have hlim : Tendsto (fun γ : ℝ ↦ (β ^ 2 + γ ^ 2) * mulCoth (hypArg β γ))
        (𝓝[>] 0) (𝓝 (β ^ 2)) := by
      simpa [hypArg] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    have hu : hypArg β γ ≠ 0 := (hypArg_pos β hγ).ne'
    have hd : β ^ 2 + γ ^ 2 ≠ 0 := (sq_add_sq_pos_of_pos β hγ).ne'
    rw [mulCoth_of_ne_zero hu, hypAux]
    dsimp only [hypArg]
    field_simp [hd]

private lemma tendsto_hypAux_atTop (β : ℝ) : Tendsto (hypAux β) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  exact (self_lt_hypAux β hγ).le

private lemma sq_lt_hypAux (β : ℝ) {γ : ℝ} (hγ : 0 < γ) : β ^ 2 < hypAux β γ := by
  have hhalf_pos : 0 < γ / 2 := half_pos hγ
  have hlt : hypAux β (γ / 2) < hypAux β γ :=
    strictMonoOn_hypAux β hhalf_pos hγ (half_lt_self hγ)
  have hle : β ^ 2 ≤ hypAux β (γ / 2) := by
    refine le_of_tendsto (tendsto_hypAux_nhdsGT_zero β) ?_
    filter_upwards [Ioo_mem_nhdsGT hhalf_pos] with t ht
    exact (strictMonoOn_hypAux β ht.1 hhalf_pos ht.2).le
  exact lt_of_le_of_lt hle hlt

/-- When `α ≤ β ^ 2`, the hyperbolic characteristic equation
`Real.coth (γ / (β ^ 2 + γ ^ 2)) = α / γ` has no positive real root `γ > 0`. -/
theorem not_exists_pos_coth_eq_div_of_le_sq {α β : ℝ} (h : α ≤ β ^ 2) :
    ¬ ∃ γ : ℝ, 0 < γ ∧ coth (γ / (β ^ 2 + γ ^ 2)) = α / γ := by
  rintro ⟨γ, hγ, hcoth⟩
  have hgt : β ^ 2 < hypAux β γ := sq_lt_hypAux β hγ
  have heq : hypAux β γ = α := by
    rw [hypAux, hcoth, mul_div_cancel₀ _ hγ.ne']
  linarith

/-- When `β ^ 2 < α`, there exists a unique `γ ∈ Set.Ioo 0 α` satisfying the hyperbolic
characteristic equation `Real.coth (γ / (β ^ 2 + γ ^ 2)) = α / γ`. -/
theorem existsUnique_volterraHyperbolicRoot {α β : ℝ} (h : β ^ 2 < α) :
    ∃! γ : ℝ, γ ∈ Set.Ioo 0 α ∧ coth (γ / (β ^ 2 + γ ^ 2)) = α / γ := by
  have hcont : ContinuousOn (hypAux β) (Set.Ioi 0) :=
    fun γ hγ ↦ (hasDerivAt_hypAux β hγ).differentiableAt.continuousAt.continuousWithinAt
  have hsurj : Set.Ioi (β ^ 2) ⊆ hypAux β '' Set.Ioi 0 :=
    isPreconnected_Ioi.intermediate_value_Ioi
      (l₁ := 𝓝[>] 0) (l₂ := atTop)
      (le_principal_iff.mpr self_mem_nhdsWithin)
      (le_principal_iff.mpr (Ioi_mem_atTop 0)) hcont
      (tendsto_hypAux_nhdsGT_zero β) (tendsto_hypAux_atTop β)
  obtain ⟨γ, hγ_pos, hγ_eq⟩ := hsurj h
  have hγ_lt : γ < α := by
    rw [← hγ_eq]
    exact self_lt_hypAux β hγ_pos
  have hγ_coth : coth (γ / (β ^ 2 + γ ^ 2)) = α / γ := by
    rw [← hγ_eq, hypAux, mul_div_cancel_left₀ _ hγ_pos.ne']
  refine ⟨γ, ⟨⟨hγ_pos, hγ_lt⟩, hγ_coth⟩, ?_⟩
  rintro γ' ⟨⟨hγ'_pos, _⟩, hγ'_coth⟩
  apply (strictMonoOn_hypAux β).injOn hγ'_pos hγ_pos
  rw [hypAux, hγ'_coth, mul_div_cancel₀ _ hγ'_pos.ne', hγ_eq]

/-- When `β ^ 2 < α`, any positive solution `γ > 0` to `Real.coth (γ / (β ^ 2 + γ ^ 2)) = α / γ`
automatically satisfies `γ < α`, so positivity is equivalent to membership in `Set.Ioo 0 α`. -/
theorem coth_eq_div_pos_iff_mem_Ioo {α β γ : ℝ} (h : β ^ 2 < α) :
    (0 < γ ∧ coth (γ / (β ^ 2 + γ ^ 2)) = α / γ) ↔
      (γ ∈ Set.Ioo 0 α ∧ coth (γ / (β ^ 2 + γ ^ 2)) = α / γ) := by
  constructor
  · rintro ⟨hγ_pos, hcoth⟩
    obtain ⟨γ₀, ⟨hγ₀_mem, hγ₀_coth⟩, _⟩ := existsUnique_volterraHyperbolicRoot h
    have h_eq : γ = γ₀ := by
      apply (strictMonoOn_hypAux β).injOn hγ_pos hγ₀_mem.1
      rw [hypAux, hypAux, hcoth, hγ₀_coth,
        mul_div_cancel₀ _ hγ_pos.ne', mul_div_cancel₀ _ hγ₀_mem.1.ne']
    exact ⟨h_eq ▸ hγ₀_mem, hcoth⟩
  · exact fun ⟨hmem, hcoth⟩ ↦ ⟨hmem.1, hcoth⟩

/-- The unique root `γ ∈ (0, α)` of `Real.coth (γ / (β ^ 2 + γ ^ 2)) = α / γ` when `β ^ 2 < α`,
extended by `0` outside the hyperbolic regime `β ^ 2 < α`. -/
def volterraHyperbolicRoot (α β : ℝ) : ℝ :=
  if h : β ^ 2 < α then (existsUnique_volterraHyperbolicRoot h).choose else 0

/-- Outside the hyperbolic regime `α ≤ β ^ 2`,
`Papers.arxiv_2206_09937.volterraHyperbolicRoot α β` is `0`. -/
theorem volterraHyperbolicRoot_of_le_sq {α β : ℝ} (h : α ≤ β ^ 2) :
    volterraHyperbolicRoot α β = 0 :=
  dite_eq_right (not_lt.mpr h)

/-- For `β ^ 2 < α`, `Papers.arxiv_2206_09937.volterraHyperbolicRoot α β` lies in `(0, α)`. -/
theorem volterraHyperbolicRoot_mem_Ioo {α β : ℝ} (h : β ^ 2 < α) :
    volterraHyperbolicRoot α β ∈ Set.Ioo 0 α := by
  simp only [volterraHyperbolicRoot, h, ↓reduceDIte]
  exact (existsUnique_volterraHyperbolicRoot h).choose_spec.1.1

/-- Strict positivity `0 < Papers.arxiv_2206_09937.volterraHyperbolicRoot α β` for
`β ^ 2 < α`. -/
theorem volterraHyperbolicRoot_pos {α β : ℝ} (h : β ^ 2 < α) :
    0 < volterraHyperbolicRoot α β :=
  (volterraHyperbolicRoot_mem_Ioo h).1

/-- Strict upper bound `Papers.arxiv_2206_09937.volterraHyperbolicRoot α β < α` for
`β ^ 2 < α`. -/
theorem volterraHyperbolicRoot_lt {α β : ℝ} (h : β ^ 2 < α) :
    volterraHyperbolicRoot α β < α :=
  (volterraHyperbolicRoot_mem_Ioo h).2

/-- Defining hyperbolic equation for `Papers.arxiv_2206_09937.volterraHyperbolicRoot α β` when
`β ^ 2 < α`. -/
theorem coth_volterraHyperbolicRoot {α β : ℝ} (h : β ^ 2 < α) :
    coth (volterraHyperbolicRoot α β / (β ^ 2 + (volterraHyperbolicRoot α β) ^ 2)) =
      α / volterraHyperbolicRoot α β := by
  simp only [volterraHyperbolicRoot, h, ↓reduceDIte]
  exact (existsUnique_volterraHyperbolicRoot h).choose_spec.1.2

/-- Any positive root `γ > 0` of `Real.coth (γ / (β ^ 2 + γ ^ 2)) = α / γ` coincides with
`Papers.arxiv_2206_09937.volterraHyperbolicRoot α β`. -/
theorem eq_volterraHyperbolicRoot_of_coth_eq {α β γ : ℝ} (hγ : 0 < γ)
    (hcoth : coth (γ / (β ^ 2 + γ ^ 2)) = α / γ) :
    γ = volterraHyperbolicRoot α β := by
  have h : β ^ 2 < α := by
    by_contra hle
    exact not_exists_pos_coth_eq_div_of_le_sq (not_lt.mp hle) ⟨γ, hγ, hcoth⟩
  have hmem : γ ∈ Set.Ioo 0 α ∧ coth (γ / (β ^ 2 + γ ^ 2)) = α / γ :=
    (coth_eq_div_pos_iff_mem_Ioo h).mp ⟨hγ, hcoth⟩
  simp only [volterraHyperbolicRoot, h, ↓reduceDIte]
  exact (existsUnique_volterraHyperbolicRoot h).choose_spec.2 γ hmem

/-- Reflection symmetry of `Papers.arxiv_2206_09937.volterraHyperbolicRoot` in the imaginary
coordinate `β`. -/
@[simp, grind =]
theorem volterraHyperbolicRoot_neg_right (α β : ℝ) :
    volterraHyperbolicRoot α (-β) = volterraHyperbolicRoot α β := by
  by_cases h : β ^ 2 < α
  · have hneg : (-β) ^ 2 < α := by simpa [neg_sq] using h
    apply eq_volterraHyperbolicRoot_of_coth_eq (volterraHyperbolicRoot_pos hneg)
    simpa [neg_sq] using coth_volterraHyperbolicRoot hneg
  · have hneg : ¬ (-β) ^ 2 < α := by simpa [neg_sq] using h
    simp only [volterraHyperbolicRoot, hneg, h, ↓reduceDIte]

/-! ### Case III: Trigonometric characteristic root (`α < β ^ 2`, `β ≠ 0`) -/

private def trigArg (β γ : ℝ) : ℝ :=
  γ / (β ^ 2 - γ ^ 2)

private def trigUpper (β : ℝ) : ℝ :=
  (-1 + √(1 + 4 * π ^ 2 * β ^ 2)) / (2 * π)

private def trigAux (β γ : ℝ) : ℝ :=
  γ * cot (γ / (β ^ 2 - γ ^ 2))

private lemma sq_sub_sq_pos_of_mem_Ioo {β γ : ℝ} (hγ : γ ∈ Set.Ioo 0 |β|) :
    0 < β ^ 2 - γ ^ 2 := by
  have hlt : γ ^ 2 < |β| ^ 2 := pow_lt_pow_left₀ hγ.2 hγ.1.le two_ne_zero
  rw [sq_abs] at hlt
  linarith

private lemma trigArg_pos_of_mem_Ioo {β γ : ℝ} (hγ : γ ∈ Set.Ioo 0 |β|) :
    0 < trigArg β γ :=
  div_pos hγ.1 (sq_sub_sq_pos_of_mem_Ioo hγ)

private lemma mem_Ioo_abs_of_pos_of_trigArg_pos {β γ : ℝ} (hγ : 0 < γ) (hv : 0 < trigArg β γ) :
    γ ∈ Set.Ioo 0 |β| := by
  refine ⟨hγ, ?_⟩
  have hsub : 0 < β ^ 2 - γ ^ 2 := by
    rcases div_pos_iff.mp hv with ⟨_, hsub⟩ | ⟨hneg, _⟩
    · exact hsub
    · linarith
  have hsq : γ ^ 2 < |β| ^ 2 := by rw [sq_abs]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg β) hsq

private lemma hasDerivAt_trigArg {β γ : ℝ} (hγ : γ ∈ Set.Ioo 0 |β|) :
    HasDerivAt (trigArg β) ((β ^ 2 + γ ^ 2) / (β ^ 2 - γ ^ 2) ^ 2) γ := by
  have hd : 0 < β ^ 2 - γ ^ 2 := sq_sub_sq_pos_of_mem_Ioo hγ
  have hden : HasDerivAt (fun t : ℝ ↦ β ^ 2 - t ^ 2) (-(2 * γ)) γ := by
    convert (hasDerivAt_const γ (β ^ 2)).sub (hasDerivAt_pow 2 γ) using 1
    ring
  refine ((hasDerivAt_id' γ).div hden hd.ne').congr_deriv ?_
  field_simp [hd.ne']
  ring

private lemma strictMonoOn_trigArg (β : ℝ) : StrictMonoOn (trigArg β) (Set.Ioo 0 |β|) := by
  have hdiff : DifferentiableOn ℝ (trigArg β) (Set.Ioo 0 |β|) := fun γ hγ ↦
    (hasDerivAt_trigArg hγ).differentiableAt.differentiableWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 |β|) hdiff.continuousOn ?_
  rw [isOpen_Ioo.interior_eq]
  intro γ hγ
  rw [(hasDerivAt_trigArg hγ).deriv]
  have hd : 0 < β ^ 2 - γ ^ 2 := sq_sub_sq_pos_of_mem_Ioo hγ
  have hnum : 0 < β ^ 2 + γ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg β) (sq_pos_of_pos hγ.1)
  exact div_pos hnum (sq_pos_of_pos hd)

private lemma trigUpper_mem_Ioo {β : ℝ} (hβ : β ≠ 0) : trigUpper β ∈ Set.Ioo 0 |β| := by
  have hpi2 : 0 < 2 * π := by positivity
  have hb_pos : 0 < |β| := abs_pos.mpr hβ
  have hrad_gt_one : 1 < 1 + 4 * π ^ 2 * β ^ 2 := by
    have : 0 < 4 * π ^ 2 * β ^ 2 := by positivity
    linarith
  have hsqrt_gt : 1 < √(1 + 4 * π ^ 2 * β ^ 2) := by
    simpa using sqrt_lt_sqrt zero_le_one hrad_gt_one
  have hpos : 0 < trigUpper β := div_pos (by linarith) hpi2
  have hrad_lt : 1 + 4 * π ^ 2 * β ^ 2 < (1 + 2 * π * |β|) ^ 2 := by
    have h4 : 0 < 4 * π * |β| := by positivity
    have hsq : |β| ^ 2 = β ^ 2 := sq_abs β
    nlinarith [h4, hsq]
  have hsqrt_lt : √(1 + 4 * π ^ 2 * β ^ 2) < 1 + 2 * π * |β| := by
    have h := sqrt_lt_sqrt (by positivity) hrad_lt
    rwa [sqrt_sq (by positivity)] at h
  refine ⟨hpos, ?_⟩
  rw [trigUpper, div_lt_iff₀ hpi2]
  linarith

private lemma trigArg_trigUpper {β : ℝ} (hβ : β ≠ 0) : trigArg β (trigUpper β) = π := by
  set γ₂ := trigUpper β
  have hmem : γ₂ ∈ Set.Ioo 0 |β| := trigUpper_mem_Ioo hβ
  have hd : β ^ 2 - γ₂ ^ 2 ≠ 0 := (sq_sub_sq_pos_of_mem_Ioo hmem).ne'
  have hpi_ne : π ≠ 0 := pi_ne_zero
  have h2pi_ne : 2 * π ≠ 0 := mul_ne_zero two_ne_zero hpi_ne
  have hlin : 2 * π * γ₂ + 1 = √(1 + 4 * π ^ 2 * β ^ 2) := by
    dsimp only [γ₂, trigUpper]
    field_simp [h2pi_ne]
    ring
  have hsq : (2 * π * γ₂ + 1) ^ 2 = 1 + 4 * π ^ 2 * β ^ 2 := by
    rw [hlin, sq_sqrt (by positivity)]
  have hrel : γ₂ = π * (β ^ 2 - γ₂ ^ 2) := by
    apply mul_left_cancel₀ (a := 4 * π) (by positivity)
    linear_combination hsq
  rw [trigArg, div_eq_iff hd]
  linarith [hrel]

private lemma pos_and_trigArg_mem_Ioo_iff {β γ : ℝ} (hβ : β ≠ 0) :
    (0 < γ ∧ trigArg β γ ∈ Set.Ioo 0 π) ↔ γ ∈ Set.Ioo 0 (trigUpper β) := by
  have hupper : trigUpper β ∈ Set.Ioo 0 |β| := trigUpper_mem_Ioo hβ
  constructor
  · rintro ⟨hγ, hv0, hvpi⟩
    have hmem : γ ∈ Set.Ioo 0 |β| := mem_Ioo_abs_of_pos_of_trigArg_pos hγ hv0
    refine ⟨hγ, ?_⟩
    rw [← trigArg_trigUpper hβ] at hvpi
    by_contra hge
    have hle := (strictMonoOn_trigArg β).monotoneOn hupper hmem (not_lt.mp hge)
    linarith
  · rintro ⟨hγ0, hγu⟩
    have hmem : γ ∈ Set.Ioo 0 |β| := ⟨hγ0, lt_trans hγu hupper.2⟩
    refine ⟨hγ0, trigArg_pos_of_mem_Ioo hmem, ?_⟩
    rw [← trigArg_trigUpper hβ]
    exact strictMonoOn_trigArg β hmem hupper hγu

private lemma hasDerivAt_cot_of_sin_ne_zero {x : ℝ} (hx : sin x ≠ 0) :
    HasDerivAt cot (-1 / sin x ^ 2) x := by
  have h : HasDerivAt (fun t : ℝ ↦ cos t / sin t) _ x :=
    (hasDerivAt_cos x).div (hasDerivAt_sin x) hx
  rw [← funext cot_eq_cos_div_sin] at h
  convert h using 1
  have hpyth := sin_sq_add_cos_sq x
  field_simp [hx]
  linarith

private lemma hasDerivAt_trigAux {β γ : ℝ} (hβ : β ≠ 0) (hγ : γ ∈ Set.Ioo 0 (trigUpper β)) :
    HasDerivAt (trigAux β)
      ((sin (2 * trigArg β γ) / 2 -
          trigArg β γ * ((β ^ 2 + γ ^ 2) / (β ^ 2 - γ ^ 2))) /
        sin (trigArg β γ) ^ 2) γ := by
  have hupper : trigUpper β ∈ Set.Ioo 0 |β| := trigUpper_mem_Ioo hβ
  have hmem_abs : γ ∈ Set.Ioo 0 |β| := ⟨hγ.1, lt_trans hγ.2 hupper.2⟩
  have hv_mem : trigArg β γ ∈ Set.Ioo 0 π := ((pos_and_trigArg_mem_Ioo_iff hβ).mpr hγ).2
  set v := trigArg β γ
  have hd : 0 < β ^ 2 - γ ^ 2 := sq_sub_sq_pos_of_mem_Ioo hmem_abs
  have hsin : sin v ≠ 0 := (sin_pos_of_pos_of_lt_pi hv_mem.1 hv_mem.2).ne'
  have hcot_d : HasDerivAt (fun t : ℝ ↦ cot (trigArg β t))
      ((-1 / sin v ^ 2) * ((β ^ 2 + γ ^ 2) / (β ^ 2 - γ ^ 2) ^ 2)) γ :=
    HasDerivAt.comp γ (hasDerivAt_cot_of_sin_ne_zero hsin) (hasDerivAt_trigArg hmem_abs)
  have hprod : HasDerivAt (trigAux β)
      (1 * cot v + γ * ((-1 / sin v ^ 2) * ((β ^ 2 + γ ^ 2) / (β ^ 2 - γ ^ 2) ^ 2))) γ :=
    (hasDerivAt_id' γ).mul hcot_d
  refine hprod.congr_deriv ?_
  have hs2 : sin (2 * v) = 2 * sin v * cos v := sin_two_mul v
  have hv_def : v = γ / (β ^ 2 - γ ^ 2) := rfl
  rw [cot_eq_cos_div_sin, hs2, hv_def]
  field_simp [hsin, hd.ne']
  ring

private lemma deriv_trigAux_neg {β γ : ℝ} (hβ : β ≠ 0) (hγ : γ ∈ Set.Ioo 0 (trigUpper β)) :
    deriv (trigAux β) γ < 0 := by
  rw [(hasDerivAt_trigAux hβ hγ).deriv]
  have hupper : trigUpper β ∈ Set.Ioo 0 |β| := trigUpper_mem_Ioo hβ
  have hmem_abs : γ ∈ Set.Ioo 0 |β| := ⟨hγ.1, lt_trans hγ.2 hupper.2⟩
  have hv_mem : trigArg β γ ∈ Set.Ioo 0 π := ((pos_and_trigArg_mem_Ioo_iff hβ).mpr hγ).2
  set v := trigArg β γ
  have hd : 0 < β ^ 2 - γ ^ 2 := sq_sub_sq_pos_of_mem_Ioo hmem_abs
  have hsin_pos : 0 < sin v ^ 2 := sq_pos_of_pos (sin_pos_of_pos_of_lt_pi hv_mem.1 hv_mem.2)
  have hsin2 : sin (2 * v) < 2 * v := sin_lt (by linarith [hv_mem.1])
  have hfrac_gt : 1 < (β ^ 2 + γ ^ 2) / (β ^ 2 - γ ^ 2) := by
    rw [one_lt_div hd]
    linarith [sq_pos_of_pos hγ.1]
  have hmul_gt : v < v * ((β ^ 2 + γ ^ 2) / (β ^ 2 - γ ^ 2)) :=
    (lt_mul_iff_one_lt_right hv_mem.1).mpr hfrac_gt
  exact div_neg_of_neg_of_pos (by linarith) hsin_pos

private lemma strictAntiOn_trigAux {β : ℝ} (hβ : β ≠ 0) :
    StrictAntiOn (trigAux β) (Set.Ioo 0 (trigUpper β)) := by
  have hdiff : DifferentiableOn ℝ (trigAux β) (Set.Ioo 0 (trigUpper β)) := fun γ hγ ↦
    (hasDerivAt_trigAux hβ hγ).differentiableAt.differentiableWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (trigUpper β)) hdiff.continuousOn ?_
  rw [isOpen_Ioo.interior_eq]
  exact fun γ hγ ↦ deriv_trigAux_neg hβ hγ

private lemma tendsto_trigAux_nhdsGT_zero {β : ℝ} (hβ : β ≠ 0) :
    Tendsto (trigAux β) (𝓝[>] 0) (𝓝 (β ^ 2)) := by
  have hupper : trigUpper β ∈ Set.Ioo 0 |β| := trigUpper_mem_Ioo hβ
  have hb2 : β ^ 2 - (0 : ℝ) ^ 2 ≠ 0 := by simpa using (sq_pos_of_ne_zero hβ).ne'
  have harg_cont : ContinuousAt (trigArg β) 0 :=
    continuousAt_id.div (continuousAt_const.sub (continuous_pow 2).continuousAt) hb2
  have harg_lim : Tendsto (trigArg β) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa [trigArg] using harg_cont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hupper.1] with γ hγ
      exact Set.mem_compl_singleton_iff.mpr
        (trigArg_pos_of_mem_Ioo ⟨hγ.1, lt_trans hγ.2 hupper.2⟩).ne'
  have hd_sin : HasDerivAt sin 1 0 := by
    simpa [cos_zero] using hasDerivAt_sin 0
  have hslope_sin : Tendsto (fun x : ℝ ↦ x⁻¹ * sin x) (𝓝[≠] 0) (𝓝 1) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hd_sin).congr fun x ↦ ?_
    simp only [slope_def_field, sin_zero, sub_zero]
    ring
  have hden_lim : Tendsto (fun γ : ℝ ↦ (trigArg β γ)⁻¹ * sin (trigArg β γ)) (𝓝[>] 0) (𝓝 1) :=
    hslope_sin.comp harg_lim
  have hnum_cont : ContinuousAt (fun γ : ℝ ↦ (β ^ 2 - γ ^ 2) * cos (trigArg β γ)) 0 :=
    (continuousAt_const.sub (continuous_pow 2).continuousAt).mul
      (continuous_cos.continuousAt.comp harg_cont)
  have hnum_lim : Tendsto (fun γ : ℝ ↦ (β ^ 2 - γ ^ 2) * cos (trigArg β γ))
      (𝓝[>] 0) (𝓝 (β ^ 2)) := by
    simpa [trigArg] using hnum_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hquot : Tendsto
      (fun γ : ℝ ↦ ((β ^ 2 - γ ^ 2) * cos (trigArg β γ)) /
        ((trigArg β γ)⁻¹ * sin (trigArg β γ)))
      (𝓝[>] 0) (𝓝 (β ^ 2 / 1)) :=
    hnum_lim.div hden_lim one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hupper.1] with γ hγ
  have hmem_abs : γ ∈ Set.Ioo 0 |β| := ⟨hγ.1, lt_trans hγ.2 hupper.2⟩
  have hd : β ^ 2 - γ ^ 2 ≠ 0 := (sq_sub_sq_pos_of_mem_Ioo hmem_abs).ne'
  have hv_mem : trigArg β γ ∈ Set.Ioo 0 π := ((pos_and_trigArg_mem_Ioo_iff hβ).mpr hγ).2
  have hv_ne : trigArg β γ ≠ 0 := hv_mem.1.ne'
  have hsin_ne : sin (trigArg β γ) ≠ 0 := (sin_pos_of_pos_of_lt_pi hv_mem.1 hv_mem.2).ne'
  rw [trigAux, cot_eq_cos_div_sin]
  dsimp only [trigArg] at hv_ne hsin_ne ⊢
  field_simp [hd, hv_ne, hsin_ne]

private lemma tendsto_trigAux_nhdsLT_trigUpper {β : ℝ} (hβ : β ≠ 0) :
    Tendsto (trigAux β) (𝓝[<] (trigUpper β)) atBot := by
  set γ₂ := trigUpper β
  have hupper : γ₂ ∈ Set.Ioo 0 |β| := trigUpper_mem_Ioo hβ
  have hd : β ^ 2 - γ₂ ^ 2 ≠ 0 := (sq_sub_sq_pos_of_mem_Ioo hupper).ne'
  have harg_cont : ContinuousAt (trigArg β) γ₂ :=
    continuousAt_id.div (continuousAt_const.sub (continuous_pow 2).continuousAt) hd
  have hsin_gt : Tendsto (fun γ : ℝ ↦ sin (trigArg β γ)) (𝓝[<] γ₂) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun γ : ℝ ↦ sin (trigArg β γ)) γ₂ :=
        continuous_sin.continuousAt.comp harg_cont
      simpa [γ₂, trigArg_trigUpper hβ, sin_pi] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hupper.1] with γ hγ
      have hv_mem : trigArg β γ ∈ Set.Ioo 0 π := ((pos_and_trigArg_mem_Ioo_iff hβ).mpr hγ).2
      exact sin_pos_of_pos_of_lt_pi hv_mem.1 hv_mem.2
  have hinv_top : Tendsto (fun γ : ℝ ↦ (sin (trigArg β γ))⁻¹) (𝓝[<] γ₂) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsin_gt
  have hnum_cont : ContinuousAt (fun γ : ℝ ↦ -γ * cos (trigArg β γ)) γ₂ :=
    continuous_neg.continuousAt.mul (continuous_cos.continuousAt.comp harg_cont)
  have hnum_lim : Tendsto (fun γ : ℝ ↦ -γ * cos (trigArg β γ)) (𝓝[<] γ₂) (𝓝 γ₂) := by
    simpa [γ₂, trigArg_trigUpper hβ, cos_pi] using hnum_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hneg_top : Tendsto (fun γ : ℝ ↦ (-γ * cos (trigArg β γ)) * (sin (trigArg β γ))⁻¹)
      (𝓝[<] γ₂) atTop :=
    Tendsto.pos_mul_atTop hupper.1 hnum_lim hinv_top
  refine (tendsto_neg_atTop_atBot.comp hneg_top).congr fun γ ↦ ?_
  dsimp only [Function.comp_apply, trigAux, trigArg]
  rw [cot_eq_cos_div_sin]
  ring

private lemma trigAux_lt_sq {β γ : ℝ} (hβ : β ≠ 0) (hγ : γ ∈ Set.Ioo 0 (trigUpper β)) :
    trigAux β γ < β ^ 2 := by
  have hhalf_pos : 0 < γ / 2 := half_pos hγ.1
  have hhalf_lt : γ / 2 < γ := half_lt_self hγ.1
  have hhalf_mem : γ / 2 ∈ Set.Ioo 0 (trigUpper β) := ⟨hhalf_pos, lt_trans hhalf_lt hγ.2⟩
  have hlt : trigAux β γ < trigAux β (γ / 2) :=
    strictAntiOn_trigAux hβ hhalf_mem hγ hhalf_lt
  have hle : trigAux β (γ / 2) ≤ β ^ 2 := by
    refine ge_of_tendsto (tendsto_trigAux_nhdsGT_zero hβ) ?_
    filter_upwards [Ioo_mem_nhdsGT hhalf_pos] with t ht
    exact (strictAntiOn_trigAux hβ ⟨ht.1, lt_trans ht.2 hhalf_mem.2⟩ hhalf_mem ht.2).le
  exact lt_of_lt_of_le hlt hle

/-- When `α < β ^ 2` and `β ≠ 0`, there exists a unique `γ > 0` with
`γ / (β ^ 2 - γ ^ 2) ∈ Set.Ioo 0 Real.pi` satisfying the trigonometric characteristic equation
`Real.cot (γ / (β ^ 2 - γ ^ 2)) = α / γ`. -/
theorem existsUnique_volterraTrigRoot {α β : ℝ} (hα : α < β ^ 2) (hβ : β ≠ 0) :
    ∃! γ : ℝ, 0 < γ ∧ γ / (β ^ 2 - γ ^ 2) ∈ Set.Ioo 0 π ∧
      cot (γ / (β ^ 2 - γ ^ 2)) = α / γ := by
  set γ₂ := trigUpper β
  have hupper : γ₂ ∈ Set.Ioo 0 |β| := trigUpper_mem_Ioo hβ
  have hcont : ContinuousOn (trigAux β) (Set.Ioo 0 γ₂) :=
    fun γ hγ ↦ (hasDerivAt_trigAux hβ hγ).differentiableAt.continuousAt.continuousWithinAt
  have hsurj : Set.Iio (β ^ 2) ⊆ trigAux β '' Set.Ioo 0 γ₂ :=
    isPreconnected_Ioo.intermediate_value_Iio
      (l₁ := 𝓝[<] γ₂) (l₂ := 𝓝[>] 0)
      (le_principal_iff.mpr (Ioo_mem_nhdsLT hupper.1))
      (le_principal_iff.mpr (Ioo_mem_nhdsGT hupper.1)) hcont
      (tendsto_trigAux_nhdsLT_trigUpper hβ) (tendsto_trigAux_nhdsGT_zero hβ)
  obtain ⟨γ, hγ_mem, hγ_eq⟩ := hsurj hα
  have hγ_iff := (pos_and_trigArg_mem_Ioo_iff hβ).mpr hγ_mem
  have hγ_cot : cot (γ / (β ^ 2 - γ ^ 2)) = α / γ := by
    rw [← hγ_eq, trigAux, mul_div_cancel_left₀ _ hγ_mem.1.ne']
  refine ⟨γ, ⟨hγ_iff.1, hγ_iff.2, hγ_cot⟩, ?_⟩
  rintro γ' ⟨hγ'_pos, hγ'_v, hγ'_cot⟩
  have hγ'_mem : γ' ∈ Set.Ioo 0 γ₂ := (pos_and_trigArg_mem_Ioo_iff hβ).mp ⟨hγ'_pos, hγ'_v⟩
  apply (strictAntiOn_trigAux hβ).injOn hγ'_mem hγ_mem
  rw [trigAux, hγ'_cot, mul_div_cancel₀ _ hγ'_pos.ne', hγ_eq]

/-- The unique positive root `γ` with `γ / (β ^ 2 - γ ^ 2) ∈ (0, π)` of
`Real.cot (γ / (β ^ 2 - γ ^ 2)) = α / γ` when `α < β ^ 2` and `β ≠ 0`, extended by `0` outside
that regime. -/
def volterraTrigRoot (α β : ℝ) : ℝ :=
  if h : α < β ^ 2 ∧ β ≠ 0 then (existsUnique_volterraTrigRoot h.1 h.2).choose else 0

/-- Outside the trigonometric regime `α < β ^ 2 ∧ β ≠ 0`,
`Papers.arxiv_2206_09937.volterraTrigRoot α β` is `0`. -/
theorem volterraTrigRoot_of_not {α β : ℝ} (h : ¬ (α < β ^ 2 ∧ β ≠ 0)) :
    volterraTrigRoot α β = 0 :=
  dite_eq_right h

/-- Strict positivity `0 < Papers.arxiv_2206_09937.volterraTrigRoot α β` when `α < β ^ 2` and
`β ≠ 0`. -/
theorem volterraTrigRoot_pos {α β : ℝ} (hα : α < β ^ 2) (hβ : β ≠ 0) :
    0 < volterraTrigRoot α β := by
  rw [volterraTrigRoot, dite_eq_left_of_eq_true (eq_true ⟨hα, hβ⟩)]
  exact (existsUnique_volterraTrigRoot hα hβ).choose_spec.1.1

/-- Fundamental-branch membership
`Papers.arxiv_2206_09937.volterraTrigRoot α β /
(β ^ 2 - (Papers.arxiv_2206_09937.volterraTrigRoot α β) ^ 2) ∈ Set.Ioo 0 Real.pi`
when `α < β ^ 2` and `β ≠ 0`. -/
theorem volterraTrigRoot_div_mem_Ioo {α β : ℝ} (hα : α < β ^ 2) (hβ : β ≠ 0) :
    volterraTrigRoot α β / (β ^ 2 - (volterraTrigRoot α β) ^ 2) ∈ Set.Ioo 0 π := by
  rw [volterraTrigRoot, dite_eq_left_of_eq_true (eq_true ⟨hα, hβ⟩)]
  exact (existsUnique_volterraTrigRoot hα hβ).choose_spec.1.2.1

/-- Strict upper bound `Papers.arxiv_2206_09937.volterraTrigRoot α β < |β|` when `α < β ^ 2`
and `β ≠ 0`. -/
theorem volterraTrigRoot_lt_abs {α β : ℝ} (hα : α < β ^ 2) (hβ : β ≠ 0) :
    volterraTrigRoot α β < |β| :=
  (mem_Ioo_abs_of_pos_of_trigArg_pos (volterraTrigRoot_pos hα hβ)
    (volterraTrigRoot_div_mem_Ioo hα hβ).1).2

/-- Defining cotangent equation for `Papers.arxiv_2206_09937.volterraTrigRoot α β` when
`α < β ^ 2` and `β ≠ 0`. -/
theorem cot_volterraTrigRoot {α β : ℝ} (hα : α < β ^ 2) (hβ : β ≠ 0) :
    cot (volterraTrigRoot α β / (β ^ 2 - (volterraTrigRoot α β) ^ 2)) =
      α / volterraTrigRoot α β := by
  rw [volterraTrigRoot, dite_eq_left_of_eq_true (eq_true ⟨hα, hβ⟩)]
  exact (existsUnique_volterraTrigRoot hα hβ).choose_spec.1.2.2

/-- Nonvanishing of `Real.sin` at the scaled argument of
`Papers.arxiv_2206_09937.volterraTrigRoot α β` when `α < β ^ 2` and `β ≠ 0`. -/
theorem sin_volterraTrigRoot_ne_zero {α β : ℝ} (hα : α < β ^ 2) (hβ : β ≠ 0) :
    sin (volterraTrigRoot α β / (β ^ 2 - (volterraTrigRoot α β) ^ 2)) ≠ 0 := by
  have hv := volterraTrigRoot_div_mem_Ioo hα hβ
  exact (sin_pos_of_pos_of_lt_pi hv.1 hv.2).ne'

/-- Any positive root `γ > 0` in the fundamental branch
`γ / (β ^ 2 - γ ^ 2) ∈ Set.Ioo 0 Real.pi` of `Real.cot (γ / (β ^ 2 - γ ^ 2)) = α / γ` coincides
with `Papers.arxiv_2206_09937.volterraTrigRoot α β`. -/
theorem eq_volterraTrigRoot_of_cot_eq {α β γ : ℝ} (hγ : 0 < γ)
    (hv : γ / (β ^ 2 - γ ^ 2) ∈ Set.Ioo 0 π)
    (hcot : cot (γ / (β ^ 2 - γ ^ 2)) = α / γ) :
    γ = volterraTrigRoot α β := by
  have hmem_abs : γ ∈ Set.Ioo 0 |β| := mem_Ioo_abs_of_pos_of_trigArg_pos hγ hv.1
  have hβ : β ≠ 0 := abs_pos.mp (lt_trans hmem_abs.1 hmem_abs.2)
  have hmem_up : γ ∈ Set.Ioo 0 (trigUpper β) :=
    (pos_and_trigArg_mem_Ioo_iff hβ).mp ⟨hγ, hv⟩
  have hα : α < β ^ 2 := by
    have hlt : trigAux β γ < β ^ 2 := trigAux_lt_sq hβ hmem_up
    rwa [trigAux, hcot, mul_div_cancel₀ _ hγ.ne'] at hlt
  rw [volterraTrigRoot, dite_eq_left_of_eq_true (eq_true ⟨hα, hβ⟩)]
  exact (existsUnique_volterraTrigRoot hα hβ).choose_spec.2 γ ⟨hγ, hv, hcot⟩

/-- Reflection symmetry of `Papers.arxiv_2206_09937.volterraTrigRoot` in the imaginary
coordinate `β`. -/
@[simp, grind =]
theorem volterraTrigRoot_neg_right (α β : ℝ) :
    volterraTrigRoot α (-β) = volterraTrigRoot α β := by
  by_cases h : α < β ^ 2 ∧ β ≠ 0
  · have hneg : α < (-β) ^ 2 ∧ -β ≠ 0 := ⟨by simpa [neg_sq] using h.1, neg_ne_zero.mpr h.2⟩
    apply eq_volterraTrigRoot_of_cot_eq (volterraTrigRoot_pos hneg.1 hneg.2)
    · simpa [neg_sq] using volterraTrigRoot_div_mem_Ioo hneg.1 hneg.2
    · simpa [neg_sq] using cot_volterraTrigRoot hneg.1 hneg.2
  · have hneg : ¬ (α < (-β) ^ 2 ∧ -β ≠ 0) := by
      simpa [neg_sq, neg_ne_zero] using h
    simp only [volterraTrigRoot, hneg, h, ↓reduceDIte]

/-- Minimality of `Papers.arxiv_2206_09937.volterraTrigRoot α β` among all roots `γ ∈ (0, |β|)`
of `Real.cot (γ / (β ^ 2 - γ ^ 2)) = α / γ` away from the poles where
`Real.sin (γ / (β ^ 2 - γ ^ 2)) = 0`. -/
theorem volterraTrigRoot_le_of_cot_eq {α β γ : ℝ} (hα : α < β ^ 2) (hβ : β ≠ 0)
    (hγ0 : 0 < γ) (hγβ : γ < |β|) (hsin : sin (γ / (β ^ 2 - γ ^ 2)) ≠ 0)
    (hcot : cot (γ / (β ^ 2 - γ ^ 2)) = α / γ) :
    volterraTrigRoot α β ≤ γ := by
  have hγ_mem : γ ∈ Set.Ioo 0 |β| := ⟨hγ0, hγβ⟩
  have hv_pos : 0 < trigArg β γ := trigArg_pos_of_mem_Ioo hγ_mem
  have hv_ne_pi : trigArg β γ ≠ π := by
    intro hpi
    rw [trigArg] at hpi
    rw [hpi] at hsin
    exact hsin sin_pi
  rcases lt_or_gt_of_ne hv_ne_pi with hv_lt | hv_gt
  · exact (eq_volterraTrigRoot_of_cot_eq hγ0 ⟨hv_pos, hv_lt⟩ hcot).ge
  · have h0_mem : volterraTrigRoot α β ∈ Set.Ioo 0 |β| :=
      ⟨volterraTrigRoot_pos hα hβ, volterraTrigRoot_lt_abs hα hβ⟩
    have hv0_lt : trigArg β (volterraTrigRoot α β) < trigArg β γ :=
      lt_trans (volterraTrigRoot_div_mem_Ioo hα hβ).2 hv_gt
    by_contra hlt
    have hle := (strictMonoOn_trigArg β).monotoneOn hγ_mem h0_mem (not_le.mp hlt).le
    linarith

/-! ### Imaginary-axis closed form (`α = 0`, `β ≠ 0`) -/

/-- Closed-form reciprocal of `Papers.arxiv_2206_09937.volterraTrigRoot 0 β` for `β ≠ 0`:
`1 / Papers.arxiv_2206_09937.volterraTrigRoot 0 β =
(1 + √(1 + β ^ 2 * Real.pi ^ 2)) / (Real.pi * β ^ 2)`. -/
theorem inv_volterraTrigRoot_zero {β : ℝ} (hβ : β ≠ 0) :
    1 / volterraTrigRoot 0 β = (1 + √(1 + β ^ 2 * π ^ 2)) / (π * β ^ 2) := by
  have hα : (0 : ℝ) < β ^ 2 := sq_pos_of_ne_zero hβ
  set γ := volterraTrigRoot 0 β
  have hγ_pos : 0 < γ := volterraTrigRoot_pos hα hβ
  have hv : γ / (β ^ 2 - γ ^ 2) ∈ Set.Ioo 0 π := volterraTrigRoot_div_mem_Ioo hα hβ
  have hcot : cot (γ / (β ^ 2 - γ ^ 2)) = 0 := by
    simpa using cot_volterraTrigRoot hα hβ
  have hsin_ne : sin (γ / (β ^ 2 - γ ^ 2)) ≠ 0 := (sin_pos_of_pos_of_lt_pi hv.1 hv.2).ne'
  have hcos_eq : cos (γ / (β ^ 2 - γ ^ 2)) = 0 := by
    rw [cot_eq_cos_div_sin, div_eq_zero_iff] at hcot
    exact hcot.resolve_right hsin_ne
  have hv_eq : γ / (β ^ 2 - γ ^ 2) = π / 2 := by
    apply strictAntiOn_cos.injOn ⟨hv.1.le, hv.2.le⟩ ⟨by positivity, by linarith [pi_pos]⟩
    rw [hcos_eq, cos_pi_div_two]
  have hd_pos : 0 < β ^ 2 - γ ^ 2 :=
    sq_sub_sq_pos_of_mem_Ioo ⟨hγ_pos, volterraTrigRoot_lt_abs hα hβ⟩
  have hquad : 2 * γ = π * (β ^ 2 - γ ^ 2) := by
    rw [div_eq_div_iff hd_pos.ne' two_ne_zero] at hv_eq
    linarith
  set w := 1 / γ
  have hw_mul : γ * w = 1 := mul_one_div_cancel hγ_pos.ne'
  have hsub_pos : 0 < π * β ^ 2 * w - 1 := by
    have hpb : γ < π * β ^ 2 := by
      have : 0 < π * γ ^ 2 := by positivity
      linarith
    have hgt : 1 < π * β ^ 2 * w := by
      dsimp only [w]
      rwa [mul_one_div, one_lt_div hγ_pos]
    linarith
  have hsq : (π * β ^ 2 * w - 1) ^ 2 = 1 + β ^ 2 * π ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hγ_pos.ne')
    linear_combination
      (π * β ^ 2 * (π * β ^ 2 * (γ * w + 1) - 2 * γ)) * hw_mul - π * β ^ 2 * hquad
  have hsqrt : π * β ^ 2 * w - 1 = √(1 + β ^ 2 * π ^ 2) := by
    rw [← hsq, sqrt_sq hsub_pos.le]
  have hpib2 : π * β ^ 2 ≠ 0 := mul_ne_zero pi_ne_zero (sq_pos_of_ne_zero hβ).ne'
  rw [eq_div_iff hpib2]
  linarith

/-- Explicit formula for `1 / √(0 ^ 2 + (Papers.arxiv_2206_09937.volterraTrigRoot 0 β) ^ 2)`
when `β ≠ 0`, matching the Case III resolvent norm expression specialized to the imaginary axis
`α = 0`. -/
theorem inv_sqrt_volterraTrigRoot_zero {β : ℝ} (hβ : β ≠ 0) :
    1 / √((0 : ℝ) ^ 2 + (volterraTrigRoot 0 β) ^ 2) =
      (1 + √(1 + β ^ 2 * π ^ 2)) / (π * β ^ 2) := by
  have hγ_pos : 0 < volterraTrigRoot 0 β :=
    volterraTrigRoot_pos (sq_pos_of_ne_zero hβ) hβ
  rw [zero_pow two_ne_zero, zero_add, sqrt_sq hγ_pos.le]
  exact inv_volterraTrigRoot_zero hβ

/-! ### Positive real-axis singular explosion (`β = 0`, `α → 0⁺`) -/

private lemma volterraHyperbolicRoot_zero_eq_mul_tanh {α : ℝ} (hα : 0 < α) :
    volterraHyperbolicRoot α 0 = α * tanh (1 / volterraHyperbolicRoot α 0) := by
  have h0 : (0 : ℝ) ^ 2 < α := by simpa using hα
  set γ := volterraHyperbolicRoot α 0
  have hγ_pos : 0 < γ := volterraHyperbolicRoot_pos h0
  have hcoth : coth (1 / γ) = α / γ := by
    have hc := coth_volterraHyperbolicRoot h0
    have harg : γ / ((0 : ℝ) ^ 2 + γ ^ 2) = 1 / γ := by field_simp [hγ_pos.ne']; ring
    rwa [harg] at hc
  rw [coth_eq_inv_tanh] at hcoth
  rw [inv_eq_iff_eq_inv, inv_div] at hcoth
  rw [hcoth, mul_div_cancel₀ _ hα.ne']

/-- For `α > 0`, the Case I resolvent norm expression at `β = 0` simplifies to
`1 / √(α ^ 2 - (Papers.arxiv_2206_09937.volterraHyperbolicRoot α 0) ^ 2) =
Real.cosh (1 / Papers.arxiv_2206_09937.volterraHyperbolicRoot α 0) / α`. -/
theorem inv_sqrt_sq_sub_volterraHyperbolicRoot_zero_sq {α : ℝ} (hα : 0 < α) :
    1 / √(α ^ 2 - (volterraHyperbolicRoot α 0) ^ 2) =
      cosh (1 / volterraHyperbolicRoot α 0) / α := by
  set γ := volterraHyperbolicRoot α 0
  have hγ_eq : γ = α * tanh (1 / γ) := volterraHyperbolicRoot_zero_eq_mul_tanh hα
  have hsub : α ^ 2 - γ ^ 2 = α ^ 2 * (1 - tanh (1 / γ) ^ 2) := by
    linear_combination (-(γ + α * tanh (1 / γ))) * hγ_eq
  rw [hsub, sqrt_mul (sq_nonneg α), sqrt_sq hα.le, sqrt_one_sub_tanh_sq]
  field_simp [hα.ne', (cosh_pos (1 / γ)).ne']

private lemma exp_sub_one_le_two_mul {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    exp d - 1 ≤ 2 * d := by
  have h1 : -d + 1 ≤ exp (-d) := add_one_le_exp (-d)
  have hprod : (1 - d) * exp d ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right h1 (exp_pos d).le
    have hexp : exp (-d) * exp d = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    linarith
  have hexp_le : exp d ≤ 2 := by nlinarith [exp_pos d]
  nlinarith

private lemma exp_neg_two_div_le_sq {α : ℝ} (hα : 0 < α) : exp (-2 / α) ≤ α ^ 2 := by
  have h1 : 1 / α ≤ exp (1 / α) := by linarith [add_one_le_exp (1 / α)]
  have hsq : (1 / α) ^ 2 ≤ exp (2 / α) := by
    have h := pow_le_pow_left₀ (by positivity) h1 2
    have hexp2 : exp (1 / α) ^ 2 = exp (2 / α) := by
      rw [sq, ← exp_add]
      congr 1
      ring
    rwa [hexp2] at h
  have hmul := mul_le_mul_of_nonneg_left hsq (exp_pos (-2 / α)).le
  have hcancel : exp (-2 / α) * exp (2 / α) = 1 := by
    rw [← exp_add]
    ring_nf
    exact exp_zero
  rw [hcancel] at hmul
  have hdiv : exp (-2 / α) / α ^ 2 ≤ 1 := by
    simpa [div_eq_mul_inv, sq] using hmul
  rwa [div_le_one (sq_pos_of_pos hα)] at hdiv

/-- Singular right-hand origin asymptotic along the positive real axis: as `α → 0⁺`,
`1 / √(α ^ 2 - (Papers.arxiv_2206_09937.volterraHyperbolicRoot α 0) ^ 2) -
Real.exp (1 / α) / (2 * α) = O(Real.exp (-1 / α) / α ^ 2)`. -/
theorem volterraHyperbolicRoot_zero_explosion_isBigO :
    (fun α : ℝ ↦ 1 / √(α ^ 2 - (volterraHyperbolicRoot α 0) ^ 2) - exp (1 / α) / (2 * α))
      =O[𝓝[>] (0 : ℝ)] (fun α : ℝ ↦ exp (-1 / α) / α ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 5 ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with α ⟨hα, hα8⟩
  have h0 : (0 : ℝ) ^ 2 < α := by simpa using hα
  set γ := volterraHyperbolicRoot α 0
  have hγ_pos : 0 < γ := volterraHyperbolicRoot_pos h0
  have hγ_lt : γ < α := volterraHyperbolicRoot_lt h0
  have hγ_eq : γ = α * tanh (1 / γ) := volterraHyperbolicRoot_zero_eq_mul_tanh hα
  have hinv_lt : 1 / α < 1 / γ := one_div_lt_one_div_of_lt hγ_pos hγ_lt
  have hexp_decay : exp (-2 / α) ≤ α ^ 2 := exp_neg_two_div_le_sq hα
  have htanh_diff : 1 - tanh (1 / γ) ≤ 2 * exp (-2 / α) := by
    calc
      1 - tanh (1 / γ) ≤ 2 * exp (-(2 * (1 / γ))) := one_sub_tanh_le (1 / γ)
      _ ≤ 2 * exp (-2 / α) := by
          gcongr
          have hneg2 : -2 / α = -(2 * (1 / α)) := by ring
          linarith
  have hsub_ub : α - γ ≤ 2 * α * exp (-2 / α) := by
    have : α - γ = α * (1 - tanh (1 / γ)) := by linear_combination -hγ_eq
    rw [this]
    nlinarith
  have hγ_lb : α / 2 ≤ γ := by
    have : 2 * exp (-2 / α) ≤ 1 / 2 := by nlinarith
    nlinarith
  set δ := 1 / γ - 1 / α
  have hδ_pos : 0 < δ := sub_pos.mpr hinv_lt
  have hδ_eq : δ = (α - γ) / (α * γ) := by
    dsimp only [δ]
    field_simp [hα.ne', hγ_pos.ne']
  have hδ_ub : δ ≤ 4 * exp (-2 / α) / α := by
    rw [hδ_eq, div_le_div_iff₀ (mul_pos hα hγ_pos) hα]
    have h1 : (α - γ) * α ≤ (2 * α * exp (-2 / α)) * α :=
      mul_le_mul_of_nonneg_right hsub_ub hα.le
    have h2 : 2 * α ^ 2 * exp (-2 / α) ≤ 4 * exp (-2 / α) * (α * γ) := by
      have : α ^ 2 ≤ 2 * (α * γ) := by nlinarith
      nlinarith [exp_pos (-2 / α)]
    nlinarith
  have hδ_half : δ ≤ 1 / 2 := by
    have : 4 * exp (-2 / α) / α ≤ 4 * α := by
      rw [div_le_iff₀ hα]
      nlinarith
    linarith
  have hexp_δ : exp δ - 1 ≤ 2 * δ := exp_sub_one_le_two_mul hδ_pos.le hδ_half
  have hexp_split : exp (1 / γ) - exp (1 / α) = exp (1 / α) * (exp δ - 1) := by
    have : 1 / γ = 1 / α + δ := by dsimp only [δ]; ring
    rw [this, exp_add]
    ring
  have hexp_prod : exp (1 / α) * exp (-2 / α) = exp (-1 / α) := by
    rw [← exp_add]
    congr 1
    ring
  have hterm1 : (exp (1 / γ) - exp (1 / α)) / (2 * α) ≤ 4 * (exp (-1 / α) / α ^ 2) := by
    have hnum : exp (1 / γ) - exp (1 / α) ≤ 8 * exp (-1 / α) / α := by
      rw [hexp_split]
      calc
        exp (1 / α) * (exp δ - 1)
            ≤ exp (1 / α) * (2 * (4 * exp (-2 / α) / α)) := by
              gcongr
              exact le_trans hexp_δ (by linarith)
        _ = 8 * (exp (1 / α) * exp (-2 / α)) / α := by ring
        _ = 8 * exp (-1 / α) / α := by rw [hexp_prod]
    calc
      (exp (1 / γ) - exp (1 / α)) / (2 * α)
          ≤ (8 * exp (-1 / α) / α) / (2 * α) := by gcongr
      _ = 4 * (exp (-1 / α) / α ^ 2) := by field_simp [hα.ne']; ring
  have hterm2 : exp (-(1 / γ)) / (2 * α) ≤ exp (-1 / α) / α ^ 2 := by
    have he_le : exp (-(1 / γ)) ≤ exp (-1 / α) := by
      apply exp_le_exp.mpr
      have hneg1 : -1 / α = -(1 / α) := by ring
      linarith
    have ha_le : α ^ 2 ≤ 2 * α := by nlinarith
    calc
      exp (-(1 / γ)) / (2 * α) ≤ exp (-1 / α) / (2 * α) := by gcongr
      _ ≤ exp (-1 / α) / α ^ 2 :=
          div_le_div_of_nonneg_left (exp_pos _).le (sq_pos_of_pos hα) ha_le
  have hident : 1 / √(α ^ 2 - γ ^ 2) - exp (1 / α) / (2 * α) =
      (exp (1 / γ) - exp (1 / α)) / (2 * α) + exp (-(1 / γ)) / (2 * α) := by
    rw [inv_sqrt_sq_sub_volterraHyperbolicRoot_zero_sq hα, cosh_eq]
    ring
  have hnonneg1 : 0 ≤ (exp (1 / γ) - exp (1 / α)) / (2 * α) := by
    apply div_nonneg _ (by positivity)
    exact sub_nonneg.mpr (exp_le_exp.mpr hinv_lt.le)
  have hnonneg2 : 0 ≤ exp (-(1 / γ)) / (2 * α) := by positivity
  have hlhs_nonneg : 0 ≤ 1 / √(α ^ 2 - γ ^ 2) - exp (1 / α) / (2 * α) := by
    rw [hident]
    exact add_nonneg hnonneg1 hnonneg2
  have hrhs_nonneg : 0 ≤ exp (-1 / α) / α ^ 2 := by positivity
  rw [Real.norm_of_nonneg hlhs_nonneg, Real.norm_of_nonneg hrhs_nonneg, hident]
  linarith

end Papers.arxiv_2206_09937
