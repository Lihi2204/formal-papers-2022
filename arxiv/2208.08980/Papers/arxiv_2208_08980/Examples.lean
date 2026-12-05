module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina,
   "Stabilizing multiple equilibria and cycles with noisy prediction-based control",
   arXiv:2208.08980 (v1), https://arxiv.org/abs/2208.08980, DOI:
   https://doi.org/10.3934/dcdsb.2021281. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2208_08980.BlockDeterministic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed

/-!
# Analytical Examples: Iterated Ricker Maps and Infinite-Derivative Circulation Blocks

This module formalizes the analytical maps and theoretical properties from Section 4 of Elena
Braverman and Alexandra Rodkina, *Stabilizing multiple equilibria and cycles with noisy
prediction-based control* (`arXiv:2208.08980v1`,
`2_DCDS-B_201105_for_arXiv.tex`), proved under standard Lean
axioms:

1. **Ricker map and its second and third iterates**: smoothness, positivity on $(0, \infty)$,
   fixed-point set $\{0, 1\}$, global upper bound $e^{r-1} / r$ attained at $1 / r$, exact
   derivatives at $1$ for $f$, $f^2$, and $f^3$, and existence of positive period-$2$ equilibria
   $0 < K_1 < 1 < K_3 \le e^{r-1} / r$ of $f^2$ for all $r > 2$ (instantiated at $r = 27 / 10$
   and $r = 7 / 2$).
2. **Piecewise smooth map with infinite one-sided derivatives**: continuity on $\mathbb{R}$, exact
   six-point equilibrium set $\{0, 1, 11 / 10, 6 / 5, 41 / 14, 3\}$, infinite one-sided difference
   quotients at $1^-$, $(6 / 5)^+$, $3^-$, and $3^+$ together with finite one-sided derivatives
   $-27 / 23$ at $1^+$ and $(6 / 5)^-$, circulation-block admissibility on $[0, 41 / 14]$ with
   $\beta_0 = 27 / 50$, two exact rational period-$2$ cycles $\{9 / 10, 3 / 2\}$ and
   $\{39 / 40, 51 / 40\}$ at $\beta = 29 / 50$, non-stopping $k_0(29 / 50) = \top$ with explicit
   trapping bounds on $(d_k, \hat{d}, c_k, \hat{c})$, and strict separation $\beta_0 < 29 / 50 \le
   \beta_1$.

## Main declarations

* `Papers.«arxiv-2208.08980».rickerMap`, `Papers.«arxiv-2208.08980».rickerMap_le_max`,
  `Papers.«arxiv-2208.08980».hasDerivAt_rickerMap_sq_one`,
  `Papers.«arxiv-2208.08980».hasDerivAt_rickerMap_cube_one`,
  `Papers.«arxiv-2208.08980».exists_fixedPts_rickerMap_sq_of_two_lt`.
* `Papers.«arxiv-2208.08980».infDerivExampleMap`,
  `Papers.«arxiv-2208.08980».continuous_infDerivExampleMap`,
  `Papers.«arxiv-2208.08980».isFixedPt_infDerivExampleMap_iff`,
  `Papers.«arxiv-2208.08980».tendsto_slope_infDerivExampleMap_corners`,
  `Papers.«arxiv-2208.08980».isCirculationBlock_infDerivExampleMap`,
  `Papers.«arxiv-2208.08980».blockBetaZero_infDerivExampleMap`,
  `Papers.«arxiv-2208.08980».two_cycles_infDerivExampleMap_at_29_div_50`,
  `Papers.«arxiv-2208.08980».blockKZero_eq_top_and_lt_blockBetaOne_infDerivExampleMap`.

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * `\label{ex:Ricker2}` and `\label{ex:Ricker3}` (lines 690--771): `rickerMap`,
    `contDiff_rickerMap`, `isFixedPt_rickerMap_iff`, `rickerMap_inv_self`, `rickerMap_le_max`,
    `rickerMap_sq_le_max`, `hasDerivAt_rickerMap_one`, `hasDerivAt_rickerMap_sq_one`,
    `hasDerivAt_rickerMap_cube_one`, `exists_fixedPts_rickerMap_sq_of_two_lt`,
    `exists_fixedPts_rickerMap_sq_27_div_10`, `exists_fixedPts_rickerMap_sq_7_div_2`.
  * `\label{ex:infder}` and `\eqref{ex:1}` (lines 773--847): `infDerivExampleMap`,
    `continuous_infDerivExampleMap`, `isFixedPt_infDerivExampleMap_iff`,
    `tendsto_slope_infDerivExampleMap_corners`, `hasDerivWithinAt_infDerivExampleMap_interior`,
    `infDerivK`, `infDerivLminus`, `infDerivLplus`, `isCirculationBlock_infDerivExampleMap`,
    `blockBetaZero_infDerivExampleMap`, `two_cycles_infDerivExampleMap_at_29_div_50`,
    `blockKZero_eq_top_and_lt_blockBetaOne_infDerivExampleMap`.
-/

public section

namespace Papers.arxiv_2208_08980

/-! ### 1. Ricker Map and Its Second and Third Iterates -/

/-- Ricker map $f_r(x) = x e^{r(1 - x)}$ with growth parameter $r \in \mathbb{R}$. -/
noncomputable def rickerMap (r x : ℝ) : ℝ :=
  x * Real.exp (r * (1 - x))

/-- Unapplied definitional unfolding of `rickerMap`. -/
lemma rickerMap_def (r : ℝ) : rickerMap r = fun x ↦ x * Real.exp (r * (1 - x)) := by rfl

@[simp, grind =]
lemma rickerMap_apply (r x : ℝ) : rickerMap r x = x * Real.exp (r * (1 - x)) := by rfl

/-- Smoothness of `rickerMap r` of arbitrary order $n$. -/
theorem contDiff_rickerMap (r : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (rickerMap r) := by
  rw [rickerMap_def]
  exact contDiff_id.mul (Real.contDiff_exp.comp
    (contDiff_const.mul (contDiff_const.sub contDiff_id)))

/-- Continuity of `rickerMap r`. -/
theorem continuous_rickerMap (r : ℝ) : Continuous (rickerMap r) :=
  (contDiff_rickerMap r (n := 0)).continuous

/-- Evaluation of `rickerMap r` at $x = 0$. -/
lemma rickerMap_zero (r : ℝ) : rickerMap r 0 = 0 := by simp

/-- Evaluation of `rickerMap r` at $x = 1$. -/
lemma rickerMap_one (r : ℝ) : rickerMap r 1 = 1 := by simp

/-- Positivity of `rickerMap r x` for $x > 0$. -/
lemma rickerMap_pos (r : ℝ) {x : ℝ} (hx : 0 < x) : 0 < rickerMap r x := by
  rw [rickerMap_apply]; exact mul_pos hx (Real.exp_pos _)

/-- Nonnegativity of `rickerMap r x` for $x \ge 0$. -/
lemma rickerMap_nonneg (r : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rickerMap r x := by
  rw [rickerMap_apply]; exact mul_nonneg hx (Real.exp_pos _).le

/-- Strict upward displacement $x < f_r(x)$ on $(0, 1)$ when $r > 0$. -/
lemma lt_rickerMap_of_mem_Ioo {r x : ℝ} (hr : 0 < r) (hx : x ∈ Set.Ioo 0 1) :
    x < rickerMap r x := by
  rw [rickerMap_apply]
  have hexp : 1 < Real.exp (r * (1 - x)) :=
    Real.one_lt_exp_iff.mpr (mul_pos hr (sub_pos.mpr hx.2))
  simpa using mul_lt_mul_of_pos_left hexp hx.1

/-- For $r \neq 0$, the fixed points of `rickerMap r` are $0$ and $1$. -/
theorem isFixedPt_rickerMap_iff {r x : ℝ} (hr : r ≠ 0) :
    Function.IsFixedPt (rickerMap r) x ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    rw [Function.IsFixedPt, rickerMap_apply] at h
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inl rfl
    · right
      have hexp : Real.exp (r * (1 - x)) = Real.exp 0 := by
        rw [Real.exp_zero]; exact mul_left_cancel₀ hx0 (by linarith)
      rcases mul_eq_zero.mp (Real.exp_injective hexp) with hr0 | hx1
      · exact absurd hr0 hr
      · linarith
  · rintro (rfl | rfl) <;> simp [Function.IsFixedPt]

/-- Value of `rickerMap r` at $x = 1 / r$ equals $e^{r - 1} / r$. -/
theorem rickerMap_inv_self {r : ℝ} (hr : r ≠ 0) :
    rickerMap r (1 / r) = Real.exp (r - 1) / r := by
  rw [rickerMap_apply, show r * (1 - 1 / r) = r - 1 by field_simp [hr]]; ring

/-- Global upper bound $f_r(x) \le e^{r - 1} / r$ for $r > 0$. -/
theorem rickerMap_le_max {r : ℝ} (hr : 0 < r) (x : ℝ) :
    rickerMap r x ≤ Real.exp (r - 1) / r := by
  rcases le_or_gt x 0 with hx | hx
  · have hle0 : rickerMap r x ≤ 0 := by
      rw [rickerMap_apply]; exact mul_nonpos_of_nonpos_of_nonneg hx (Real.exp_pos _).le
    exact le_trans hle0 (div_pos (Real.exp_pos _) hr).le
  · rw [rickerMap_apply, le_div_iff₀ hr]
    have h1 : r * x ≤ Real.exp (r * x - 1) := by linarith [Real.add_one_le_exp (r * x - 1)]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (r * (1 - x))).le
    rw [← Real.exp_add, show r * x - 1 + r * (1 - x) = r - 1 by ring] at h2
    linarith

/-- Global upper bound $f_r^2(x) \le e^{r - 1} / r$ on the second iterate for $r > 0$. -/
theorem rickerMap_sq_le_max {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (rickerMap r)^[2] x ≤ Real.exp (r - 1) / r := by
  simpa [Function.iterate_succ_apply'] using rickerMap_le_max hr (rickerMap r x)

/-- Exact derivative of `rickerMap r` at an arbitrary point $x \in \mathbb{R}$. -/
theorem hasDerivAt_rickerMap (r x : ℝ) :
    HasDerivAt (rickerMap r) ((1 - r * x) * Real.exp (r * (1 - x))) x := by
  rw [rickerMap_def]
  have hlin : HasDerivAt (fun y : ℝ ↦ r * (1 - y)) (-r) x := by
    simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).const_mul r
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (r * (1 - y)))
      (Real.exp (r * (1 - x)) * (-r)) x := (Real.hasDerivAt_exp _).comp x hlin
  have hmul : HasDerivAt (fun y : ℝ ↦ y * Real.exp (r * (1 - y)))
      (1 * Real.exp (r * (1 - x)) + x * (Real.exp (r * (1 - x)) * (-r))) x :=
    (hasDerivAt_id' x).mul hexp
  have hval : 1 * Real.exp (r * (1 - x)) + x * (Real.exp (r * (1 - x)) * (-r)) =
      (1 - r * x) * Real.exp (r * (1 - x)) := by ring
  rwa [hval] at hmul

/-- Exact derivative $f_r'(1) = 1 - r$ at the positive equilibrium $x = 1$. -/
theorem hasDerivAt_rickerMap_one (r : ℝ) : HasDerivAt (rickerMap r) (1 - r) 1 := by
  simpa using hasDerivAt_rickerMap r 1

/-- Exact derivative $(f_r^2)'(1) = (1 - r)^2$ of the second iterate at $x = 1$. -/
theorem hasDerivAt_rickerMap_sq_one (r : ℝ) :
    HasDerivAt (rickerMap r)^[2] ((1 - r) ^ 2) 1 := by
  have heq : (rickerMap r)^[2] = (rickerMap r) ∘ (rickerMap r) := rfl
  rw [heq, sq]
  have h1 := hasDerivAt_rickerMap_one r
  have h2 : HasDerivAt (rickerMap r) (1 - r) (rickerMap r 1) := by rw [rickerMap_one]; exact h1
  exact h2.comp 1 h1

/-- Exact derivative $(f_r^3)'(1) = (1 - r)^3$ of the third iterate at $x = 1$. -/
theorem hasDerivAt_rickerMap_cube_one (r : ℝ) :
    HasDerivAt (rickerMap r)^[3] ((1 - r) ^ 3) 1 := by
  have heq : (rickerMap r)^[3] = (rickerMap r) ∘ (rickerMap r)^[2] :=
    funext (Function.iterate_succ_apply' (rickerMap r) 2)
  rw [heq, show (1 - r) ^ 3 = (1 - r) * (1 - r) ^ 2 by ring]
  have hsq := hasDerivAt_rickerMap_sq_one r
  have h1 : HasDerivAt (rickerMap r) (1 - r) ((rickerMap r)^[2] 1) := by
    simp [Function.iterate_succ_apply', hasDerivAt_rickerMap_one]
  exact h1.comp 1 hsq

/-- For every $r > 2$, $(1 - r)^2 > 1$ and the second iterate $(f_r)^2$ admits fixed points
$K_1 \in (0, 1)$ and $K_3 = f_r(K_1) \in (1, e^{r - 1} / r]$ forming a minimal-period-$2$ cycle of
`rickerMap r`, alongside the fixed points $K_0 = 0$ and $K_2 = 1$. -/
theorem exists_fixedPts_rickerMap_sq_of_two_lt {r : ℝ} (hr : 2 < r) :
    1 < (1 - r) ^ 2 ∧
    ∃ K₁ K₃ : ℝ,
      K₁ ∈ Set.Ioo 0 1 ∧ K₃ ∈ Set.Ioc 1 (Real.exp (r - 1) / r) ∧
      rickerMap r K₁ = K₃ ∧ rickerMap r K₃ = K₁ ∧
      Function.IsFixedPt (rickerMap r)^[2] K₁ ∧
      Function.IsFixedPt (rickerMap r)^[2] K₃ ∧
      Function.minimalPeriod (rickerMap r) K₁ = 2 := by
  have hr0 : 0 < r := by linarith
  have hsq_gt : 1 < (1 - r) ^ 2 := by nlinarith
  refine ⟨hsq_gt, ?_⟩
  set g := (rickerMap r)^[2]
  have hg_apply : ∀ x : ℝ, g x = rickerMap r (rickerMap r x) := fun _ ↦ rfl
  have hcont_f := continuous_rickerMap r
  have hcont_φ : Continuous fun x : ℝ ↦ g x - x := (hcont_f.comp hcont_f).sub continuous_id
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt hcont_f (continuous_const (y := (1 : ℝ)))) 0 (by simp)
  set x₁ := min (1 / 2) (δ / 2)
  have hx₁_pos : 0 < x₁ := lt_min (by norm_num) (by linarith)
  have hx₁_lt1 : x₁ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hfx₁_lt1 : rickerMap r x₁ < 1 := hball <| by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx₁_pos]
    linarith [min_le_right (1 / 2) (δ / 2)]
  have hφ_x₁ : 0 < g x₁ - x₁ := by
    rw [hg_apply]
    have h1 := lt_rickerMap_of_mem_Ioo hr0 ⟨hx₁_pos, hx₁_lt1⟩
    linarith [lt_rickerMap_of_mem_Ioo hr0 ⟨lt_trans hx₁_pos h1, hfx₁_lt1⟩]
  have hd_φ : HasDerivAt (fun x : ℝ ↦ g x - x) ((1 - r) ^ 2 - 1) 1 :=
    (hasDerivAt_rickerMap_sq_one r).sub (hasDerivAt_id' 1)
  have hev_slope : ∀ᶠ y in nhdsWithin 1 ({1}ᶜ), 0 < slope (fun x : ℝ ↦ g x - x) 1 y :=
    (hasDerivAt_iff_tendsto_slope.mp hd_φ).eventually (Ioi_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff] at hev_slope
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.eventually_nhds_iff.mp hev_slope
  set x₂ := max ((x₁ + 1) / 2) (1 - ε / 2)
  have hx₂_gt_x₁ : x₁ < x₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hx₂_lt1 : x₂ < 1 := max_lt (by linarith) (by linarith)
  have hslope_x₂ : 0 < ((g x₂ - x₂) - (g 1 - 1)) / (x₂ - 1) := by
    have hmem : dist x₂ 1 < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx₂_lt1)]
      linarith [le_max_right ((x₁ + 1) / 2) (1 - ε / 2)]
    simpa [slope_def_field] using hε_ball hmem hx₂_lt1.ne
  have hφ_x₂ : g x₂ - x₂ < 0 := by
    have hg1 : g 1 = 1 := by simp [hg_apply]
    rw [hg1, sub_self, sub_zero] at hslope_x₂
    by_contra hge
    linarith [div_nonpos_of_nonneg_of_nonpos (not_lt.mp hge) (sub_neg.mpr hx₂_lt1).le]
  obtain ⟨K₁, hK₁_mem, hK₁_zero⟩ := intermediate_value_Icc' hx₂_gt_x₁.le hcont_φ.continuousOn
    ⟨hφ_x₂.le, hφ_x₁.le⟩
  have hK₁_Ioo : K₁ ∈ Set.Ioo 0 1 :=
    ⟨lt_of_lt_of_le hx₁_pos hK₁_mem.1, lt_of_le_of_lt hK₁_mem.2 hx₂_lt1⟩
  have hK₁_fix : g K₁ = K₁ := sub_eq_zero.mp hK₁_zero
  set K₃ := rickerMap r K₁
  have hK₃_to_K₁ : rickerMap r K₃ = K₁ := by rw [← hg_apply, hK₁_fix]
  have hK₃_gt1 : 1 < K₃ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, rickerMap_one] at hK₃_to_K₁; linarith [hK₁_Ioo.2]
    · linarith [lt_rickerMap_of_mem_Ioo hr0 hK₁_Ioo,
        lt_rickerMap_of_mem_Ioo hr0 ⟨rickerMap_pos r hK₁_Ioo.1, hlt⟩, hK₃_to_K₁]
  have hK₃_fix : Function.IsFixedPt g K₃ := by rw [Function.IsFixedPt, hg_apply, hK₃_to_K₁]
  have hper2 : Function.IsPeriodicPt (rickerMap r) 2 K₁ := hK₁_fix
  have hmin_per : Function.minimalPeriod (rickerMap r) K₁ = 2 := by
    have hle2 := hper2.minimalPeriod_le zero_lt_two
    have hpos := hper2.minimalPeriod_pos zero_lt_two
    have hne1 : Function.minimalPeriod (rickerMap r) K₁ ≠ 1 := fun h1 ↦ by
      have hfp := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
      linarith [lt_rickerMap_of_mem_Ioo hr0 hK₁_Ioo, hfp.eq]
    omega
  exact ⟨K₁, K₃, hK₁_Ioo, ⟨hK₃_gt1, rickerMap_le_max hr0 K₁⟩, rfl, hK₃_to_K₁, hK₁_fix, hK₃_fix,
    hmin_per⟩

/-- Concrete instantiation of `exists_fixedPts_rickerMap_sq_of_two_lt` at $r = 27 / 10$ ($2.7$). -/
theorem exists_fixedPts_rickerMap_sq_27_div_10 :
    ∃ K₁ K₃ : ℝ,
      K₁ ∈ Set.Ioo 0 1 ∧ K₃ ∈ Set.Ioc 1 (Real.exp (17 / 10) / (27 / 10)) ∧
      Function.IsFixedPt (rickerMap (27 / 10))^[2] K₁ ∧
      Function.IsFixedPt (rickerMap (27 / 10))^[2] K₃ ∧
      Function.minimalPeriod (rickerMap (27 / 10)) K₁ = 2 := by
  obtain ⟨_, K₁, K₃, h1, h3, _, _, hf1, hf3, hper⟩ :=
    exists_fixedPts_rickerMap_sq_of_two_lt (r := 27 / 10) (by norm_num)
  exact ⟨K₁, K₃, h1, by convert h3 using 3; norm_num, hf1, hf3, hper⟩

/-- Concrete instantiation at $r = 7 / 2$ ($3.5$) together with $(1 - r)^3 = -125 / 8$. -/
theorem exists_fixedPts_rickerMap_sq_7_div_2 :
    HasDerivAt (rickerMap (7 / 2))^[3] (-125 / 8) 1 ∧
    ∃ K₁ K₃ : ℝ,
      K₁ ∈ Set.Ioo 0 1 ∧ K₃ ∈ Set.Ioc 1 (Real.exp (5 / 2) / (7 / 2)) ∧
      Function.IsFixedPt (rickerMap (7 / 2))^[2] K₁ ∧
      Function.IsFixedPt (rickerMap (7 / 2))^[2] K₃ := by
  refine ⟨by convert hasDerivAt_rickerMap_cube_one (7 / 2) using 1; norm_num, ?_⟩
  obtain ⟨_, K₁, K₃, h1, h3, _, _, hf1, hf3, _⟩ :=
    exists_fixedPts_rickerMap_sq_of_two_lt (r := 7 / 2) (by norm_num)
  exact ⟨K₁, K₃, h1, by convert h3 using 3; norm_num, hf1, hf3⟩

/-! ### 2. Piecewise Smooth Example with Infinite One-Sided Derivatives -/

/-- Piecewise smooth map $g : \mathbb{R} \to \mathbb{R}$ from equation (4.1) possessing six
equilibria $\{0, 1, 11 / 10, 6 / 5, 41 / 14, 3\}$ and infinite one-sided derivatives at $1^-$,
$(6 / 5)^+$, $3^-$, and $3^+$. -/
noncomputable def infDerivExampleMap (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if x ≤ 9 / 10 then (163 / 63) * x
  else if x ≤ 1 then x + (6 / 10) / ((42 / 100) * Real.sqrt (1 / 10)) * Real.sqrt (1 - x)
  else if x ≤ 6 / 5 then x - 5 / (23 * Real.pi) * Real.sin (10 * Real.pi * (x - 1))
  else if x ≤ 3 / 2 then x - (6 / 10) / ((42 / 100) * Real.sqrt (3 / 10)) * Real.sqrt (x - 6 / 5)
  else if x ≤ 41 / 14 then 2 * x - 41 / 14
  else if x ≤ 3 then x + 10 * Real.sqrt ((x - 41 / 14) * (3 - x))
  else x - Real.sqrt (x - 3)

/-- Unapplied definitional unfolding of `infDerivExampleMap`. -/
lemma infDerivExampleMap_def :
    infDerivExampleMap = fun x ↦
      if x ≤ 0 then 0
      else if x ≤ 9 / 10 then (163 / 63) * x
      else if x ≤ 1 then x + (6 / 10) / ((42 / 100) * Real.sqrt (1 / 10)) * Real.sqrt (1 - x)
      else if x ≤ 6 / 5 then x - 5 / (23 * Real.pi) * Real.sin (10 * Real.pi * (x - 1))
      else if x ≤ 3 / 2 then
        x - (6 / 10) / ((42 / 100) * Real.sqrt (3 / 10)) * Real.sqrt (x - 6 / 5)
      else if x ≤ 41 / 14 then 2 * x - 41 / 14
      else if x ≤ 3 then x + 10 * Real.sqrt ((x - 41 / 14) * (3 - x))
      else x - Real.sqrt (x - 3) := by rfl

@[simp, grind =]
lemma infDerivExampleMap_apply (x : ℝ) :
    infDerivExampleMap x =
      if x ≤ 0 then 0
      else if x ≤ 9 / 10 then (163 / 63) * x
      else if x ≤ 1 then x + (6 / 10) / ((42 / 100) * Real.sqrt (1 / 10)) * Real.sqrt (1 - x)
      else if x ≤ 6 / 5 then x - 5 / (23 * Real.pi) * Real.sin (10 * Real.pi * (x - 1))
      else if x ≤ 3 / 2 then
        x - (6 / 10) / ((42 / 100) * Real.sqrt (3 / 10)) * Real.sqrt (x - 6 / 5)
      else if x ≤ 41 / 14 then 2 * x - 41 / 14
      else if x ≤ 3 then x + 10 * Real.sqrt ((x - 41 / 14) * (3 - x))
      else x - Real.sqrt (x - 3) := by rfl

private lemma infDeriv_of_nonpos {x : ℝ} (hx : x ≤ 0) : infDerivExampleMap x = 0 := by
  rw [infDerivExampleMap_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

private lemma infDeriv_Ioc_0_9 {x : ℝ} (hx : x ∈ Set.Ioc 0 (9 / 10)) :
    infDerivExampleMap x = (163 / 63) * x := by
  rw [infDerivExampleMap_apply]; split_ifs <;> linarith [hx.1, hx.2]

private lemma infDeriv_Ioc_9_1 {x : ℝ} (hx : x ∈ Set.Ioc (9 / 10) 1) :
    infDerivExampleMap x =
      x + (6 / 10) / ((42 / 100) * Real.sqrt (1 / 10)) * Real.sqrt (1 - x) := by
  rw [infDerivExampleMap_apply]; split_ifs <;> linarith [hx.1, hx.2]

private lemma infDeriv_Ioc_1_65 {x : ℝ} (hx : x ∈ Set.Ioc 1 (6 / 5)) :
    infDerivExampleMap x = x - 5 / (23 * Real.pi) * Real.sin (10 * Real.pi * (x - 1)) := by
  rw [infDerivExampleMap_apply]; split_ifs <;> linarith [hx.1, hx.2]

private lemma infDeriv_Ioc_65_32 {x : ℝ} (hx : x ∈ Set.Ioc (6 / 5) (3 / 2)) :
    infDerivExampleMap x =
      x - (6 / 10) / ((42 / 100) * Real.sqrt (3 / 10)) * Real.sqrt (x - 6 / 5) := by
  rw [infDerivExampleMap_apply]; split_ifs <;> linarith [hx.1, hx.2]

private lemma infDeriv_Ioc_32_41 {x : ℝ} (hx : x ∈ Set.Ioc (3 / 2) (41 / 14)) :
    infDerivExampleMap x = 2 * x - 41 / 14 := by
  rw [infDerivExampleMap_apply]; split_ifs <;> linarith [hx.1, hx.2]

private lemma infDeriv_Ioc_41_3 {x : ℝ} (hx : x ∈ Set.Ioc (41 / 14) 3) :
    infDerivExampleMap x = x + 10 * Real.sqrt ((x - 41 / 14) * (3 - x)) := by
  rw [infDerivExampleMap_apply]; split_ifs <;> linarith [hx.1, hx.2]

private lemma infDeriv_Ioi_3 {x : ℝ} (hx : 3 < x) :
    infDerivExampleMap x = x - Real.sqrt (x - 3) := by
  rw [infDerivExampleMap_apply]; split_ifs <;> linarith

private lemma continuous_ite_le {a : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : f a = g a) : Continuous fun x : ℝ ↦ if x ≤ a then f x else g x :=
  continuous_if_le continuous_id continuous_const hf.continuousOn hg.continuousOn
    fun _ hx ↦ hx ▸ hfg

/-- Global continuity of `infDerivExampleMap` across all seven junction points. -/
theorem continuous_infDerivExampleMap : Continuous infDerivExampleMap := by
  rw [infDerivExampleMap_def]
  have hs1 : Real.sqrt (1 / 10 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3 : Real.sqrt (3 / 10 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hc8 : Continuous fun x : ℝ ↦ x - Real.sqrt (x - 3) :=
    continuous_id.sub (Real.continuous_sqrt.comp (continuous_id.sub continuous_const))
  have hc7 : Continuous fun x : ℝ ↦
      if x ≤ 3 then x + 10 * Real.sqrt ((x - 41 / 14) * (3 - x)) else x - Real.sqrt (x - 3) :=
    continuous_ite_le
      (continuous_id.add (continuous_const.mul (Real.continuous_sqrt.comp
        ((continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)))))
      hc8 (by simp)
  have hc6 : Continuous fun x : ℝ ↦ if x ≤ 41 / 14 then 2 * x - 41 / 14
      else if x ≤ 3 then x + 10 * Real.sqrt ((x - 41 / 14) * (3 - x))
      else x - Real.sqrt (x - 3) :=
    continuous_ite_le ((continuous_const.mul continuous_id).sub continuous_const) hc7 <| by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (41 / 14 : ℝ) ≤ 3) h]; simp; ring
  have hc5 := continuous_ite_le (a := 3 / 2)
    (f := fun x : ℝ ↦ x - (6 / 10) / ((42 / 100) * Real.sqrt (3 / 10)) * Real.sqrt (x - 6 / 5))
    (continuous_id.sub (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)))) hc6 <| by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (3 / 2 : ℝ) ≤ 41 / 14) h,
        show (3 / 2 : ℝ) - 6 / 5 = 3 / 10 by norm_num]
      field_simp [hs3]; ring
  have hc4 := continuous_ite_le (a := 6 / 5)
    (f := fun x : ℝ ↦ x - 5 / (23 * Real.pi) * Real.sin (10 * Real.pi * (x - 1)))
    (continuous_id.sub (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul (continuous_id.sub continuous_const))))) hc5 <| by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (6 / 5 : ℝ) ≤ 3 / 2) h,
        show 10 * Real.pi * (6 / 5 - 1) = 2 * Real.pi by ring, Real.sin_two_pi]; simp
  have hc3 := continuous_ite_le (a := 1)
    (f := fun x : ℝ ↦ x + (6 / 10) / ((42 / 100) * Real.sqrt (1 / 10)) * Real.sqrt (1 - x))
    (continuous_id.add (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))) hc4 <| by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (1 : ℝ) ≤ 6 / 5) h]; simp
  have hc2 := continuous_ite_le (a := 9 / 10)
    (f := fun x : ℝ ↦ (163 / 63) * x) (continuous_const.mul continuous_id) hc3 <| by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (9 / 10 : ℝ) ≤ 1) h,
        show (1 : ℝ) - 9 / 10 = 1 / 10 by norm_num]
      field_simp [hs1]; ring
  exact continuous_ite_le (a := 0) (f := fun _ : ℝ ↦ 0) continuous_const hc2 <| by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (0 : ℝ) ≤ 9 / 10) h]; ring

private lemma infDeriv_sin_sign_seg {x : ℝ} (hx1 : 1 < x) (hx2 : x < 6 / 5) :
    (x < 11 / 10 → infDerivExampleMap x < x) ∧
    (x = 11 / 10 → infDerivExampleMap x = 11 / 10) ∧
    (11 / 10 < x → x < infDerivExampleMap x) := by
  have heval := infDeriv_Ioc_1_65 ⟨hx1, hx2.le⟩
  have hcoef : 0 < 5 / (23 * Real.pi) := div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos)
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · rw [heval]
    have hsin : 0 < Real.sin (10 * Real.pi * (x - 1)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith))
        (by nlinarith [Real.pi_pos])
    linarith [mul_pos hcoef hsin]
  · rw [heval, heq, show 10 * Real.pi * (11 / 10 - 1) = Real.pi by ring, Real.sin_pi]; ring
  · rw [heval]
    have hid : 10 * Real.pi * (x - 1) = 10 * Real.pi * (x - 11 / 10) + Real.pi := by ring
    rw [hid, Real.sin_add_pi]
    have hsin : 0 < Real.sin (10 * Real.pi * (x - 11 / 10)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith))
        (by nlinarith [Real.pi_pos])
    nlinarith [mul_pos hcoef hsin]

/-- Exact characterization of the six fixed points of `infDerivExampleMap`. -/
theorem isFixedPt_infDerivExampleMap_iff (x : ℝ) :
    Function.IsFixedPt infDerivExampleMap x ↔
      x = 0 ∨ x = 1 ∨ x = 11 / 10 ∨ x = 6 / 5 ∨ x = 41 / 14 ∨ x = 3 := by
  constructor
  · intro hfix
    rw [Function.IsFixedPt] at hfix
    rcases le_or_gt x 0 with h0 | h0
    · rw [infDeriv_of_nonpos h0] at hfix; exact Or.inl hfix.symm
    · rcases le_or_gt x (9 / 10) with h9 | h9
      · rw [infDeriv_Ioc_0_9 ⟨h0, h9⟩] at hfix; linarith
      · rcases le_or_gt x 1 with h1 | h1
        · rcases eq_or_lt_of_le h1 with rfl | hlt1
          · exact Or.inr (Or.inl rfl)
          · exfalso; rw [infDeriv_Ioc_9_1 ⟨h9, h1⟩] at hfix
            have hc : 0 < (6 / 10) / ((42 / 100) * Real.sqrt (1 / 10)) * Real.sqrt (1 - x) :=
              mul_pos (div_pos (by norm_num)
                (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))))
                (Real.sqrt_pos.mpr (by linarith))
            linarith
        · rcases le_or_gt x (6 / 5) with h65 | h65
          · rcases eq_or_lt_of_le h65 with rfl | hlt65
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · rcases lt_trichotomy x (11 / 10) with hlt | rfl | hgt
              · exact absurd hfix ((infDeriv_sin_sign_seg h1 hlt65).1 hlt).ne
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact absurd hfix ((infDeriv_sin_sign_seg h1 hlt65).2.2 hgt).ne'
          · rcases le_or_gt x (3 / 2) with h32 | h32
            · exfalso; rw [infDeriv_Ioc_65_32 ⟨h65, h32⟩] at hfix
              have hc : 0 <
                  (6 / 10) / ((42 / 100) * Real.sqrt (3 / 10)) * Real.sqrt (x - 6 / 5) :=
                mul_pos (div_pos (by norm_num)
                  (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))))
                  (Real.sqrt_pos.mpr (by linarith))
              linarith
            · rcases le_or_gt x (41 / 14) with h41 | h41
              · rcases eq_or_lt_of_le h41 with rfl | hlt41
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                · rw [infDeriv_Ioc_32_41 ⟨h32, h41⟩] at hfix; linarith
              · rcases le_or_gt x 3 with h3 | h3
                · rcases eq_or_lt_of_le h3 with rfl | hlt3
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
                  · exfalso; rw [infDeriv_Ioc_41_3 ⟨h41, h3⟩] at hfix
                    have hc : 0 < 10 * Real.sqrt ((x - 41 / 14) * (3 - x)) :=
                      mul_pos (by norm_num)
                        (Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith)))
                    linarith
                · exfalso; rw [infDeriv_Ioi_3 h3] at hfix
                  have hc : 0 < Real.sqrt (x - 3) := Real.sqrt_pos.mpr (by linarith)
                  linarith
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact infDeriv_of_nonpos le_rfl
    · rw [Function.IsFixedPt, infDeriv_Ioc_9_1 ⟨by norm_num, le_rfl⟩]; simp
    · exact (infDeriv_sin_sign_seg (by norm_num) (by norm_num)).2.1 rfl
    · rw [Function.IsFixedPt, infDeriv_Ioc_1_65 ⟨by norm_num, le_rfl⟩,
        show 10 * Real.pi * (6 / 5 - 1) = 2 * Real.pi by ring, Real.sin_two_pi]; ring
    · rw [Function.IsFixedPt, infDeriv_Ioc_32_41 ⟨by norm_num, le_rfl⟩]; ring
    · rw [Function.IsFixedPt, infDeriv_Ioc_41_3 ⟨by norm_num, le_rfl⟩]; simp

private lemma tendsto_one_sub_div_sqrt_nhdsLT {a c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun x ↦ 1 - c / Real.sqrt (a - x))
      (nhdsWithin a (Set.Iio a)) Filter.atBot := by
  have hsub : Filter.Tendsto (fun x : ℝ ↦ a - x) (nhdsWithin a (Set.Iio a)) (nhds 0) := by
    have hc_sub : Continuous fun x : ℝ ↦ a - x := continuous_const.sub continuous_id
    have ht := (hc_sub.continuousWithinAt (s := Set.Iio a) (x := a)).tendsto
    rwa [sub_self] at ht
  have hsq0 : Filter.Tendsto (fun x ↦ Real.sqrt (a - x))
      (nhdsWithin a (Set.Iio a)) (nhds 0) := by
    have hcomp := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsub
    rwa [Real.sqrt_zero] at hcomp
  have h0 : Filter.Tendsto (fun x ↦ Real.sqrt (a - x))
      (nhdsWithin a (Set.Iio a)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsq0,
      eventually_nhdsWithin_of_forall fun x (hx : x < a) ↦ Real.sqrt_pos.mpr (sub_pos.mpr hx)⟩
  have hinv : Filter.Tendsto (fun x ↦ c / Real.sqrt (a - x))
      (nhdsWithin a (Set.Iio a)) Filter.atTop := by
    simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp h0)
  refine Filter.tendsto_atBot.mpr fun B ↦ ?_
  filter_upwards [Filter.tendsto_atTop.mp hinv (1 - B)] with x hx
  linarith

private lemma tendsto_one_sub_div_sqrt_nhdsGT {a c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun x ↦ 1 - c / Real.sqrt (x - a))
      (nhdsWithin a (Set.Ioi a)) Filter.atBot := by
  have hsub : Filter.Tendsto (fun x : ℝ ↦ x - a) (nhdsWithin a (Set.Ioi a)) (nhds 0) := by
    have hc_sub : Continuous fun x : ℝ ↦ x - a := continuous_id.sub continuous_const
    have ht := (hc_sub.continuousWithinAt (s := Set.Ioi a) (x := a)).tendsto
    rwa [sub_self] at ht
  have hsq0 : Filter.Tendsto (fun x ↦ Real.sqrt (x - a))
      (nhdsWithin a (Set.Ioi a)) (nhds 0) := by
    have hcomp := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsub
    rwa [Real.sqrt_zero] at hcomp
  have h0 : Filter.Tendsto (fun x ↦ Real.sqrt (x - a))
      (nhdsWithin a (Set.Ioi a)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsq0,
      eventually_nhdsWithin_of_forall fun x (hx : a < x) ↦ Real.sqrt_pos.mpr (sub_pos.mpr hx)⟩
  have hinv : Filter.Tendsto (fun x ↦ c / Real.sqrt (x - a))
      (nhdsWithin a (Set.Ioi a)) Filter.atTop := by
    simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp h0)
  refine Filter.tendsto_atBot.mpr fun B ↦ ?_
  filter_upwards [Filter.tendsto_atTop.mp hinv (1 - B)] with x hx
  linarith

/-- Infinite negative one-sided difference quotients $g'(1^-) = -\infty$, $g'((6 / 5)^+) = -\infty$,
$g'(3^-) = -\infty$, and $g'(3^+) = -\infty$ of `infDerivExampleMap`. -/
theorem tendsto_slope_infDerivExampleMap_corners :
    Filter.Tendsto (fun x ↦ (infDerivExampleMap x - infDerivExampleMap 1) / (x - 1))
      (nhdsWithin 1 (Set.Iio 1)) Filter.atBot ∧
    Filter.Tendsto (fun x ↦ (infDerivExampleMap x - infDerivExampleMap (6 / 5)) / (x - 6 / 5))
      (nhdsWithin (6 / 5) (Set.Ioi (6 / 5))) Filter.atBot ∧
    Filter.Tendsto (fun x ↦ (infDerivExampleMap x - infDerivExampleMap 3) / (x - 3))
      (nhdsWithin 3 (Set.Iio 3)) Filter.atBot ∧
    Filter.Tendsto (fun x ↦ (infDerivExampleMap x - infDerivExampleMap 3) / (x - 3))
      (nhdsWithin 3 (Set.Ioi 3)) Filter.atBot := by
  have hg1 : infDerivExampleMap 1 = 1 :=
    (isFixedPt_infDerivExampleMap_iff 1).mpr (Or.inr (Or.inl rfl))
  have hg65 : infDerivExampleMap (6 / 5) = 6 / 5 :=
    (isFixedPt_infDerivExampleMap_iff (6 / 5)).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hg3 : infDerivExampleMap 3 = 3 :=
    (isFixedPt_infDerivExampleMap_iff 3).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  refine ⟨?_, ?_, ?_, ?_⟩
  · set c₁ := (6 / 10) / ((42 / 100) * Real.sqrt (1 / 10))
    have hc₁ : 0 < c₁ :=
      div_pos (by norm_num) (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
    refine (tendsto_one_sub_div_sqrt_nhdsLT (a := 1) hc₁).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (9 / 10 : ℝ) < 1 by norm_num)] with x hx
    set u := Real.sqrt (1 - x)
    have hgx : infDerivExampleMap x = x + c₁ * u := infDeriv_Ioc_9_1 ⟨hx.1, hx.2.le⟩
    have hu_ne : u ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hx.2])).ne'
    have hu_sq : x - 1 = -(u ^ 2) := by
      have := Real.sq_sqrt (by linarith [hx.2] : 0 ≤ 1 - x)
      linarith
    rw [hgx, hg1, show x + c₁ * u - 1 = (x - 1) + c₁ * u by ring, hu_sq]
    field_simp [hu_ne]; ring
  · set c₂ := (6 / 10) / ((42 / 100) * Real.sqrt (3 / 10))
    have hc₂ : 0 < c₂ :=
      div_pos (by norm_num) (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
    refine (tendsto_one_sub_div_sqrt_nhdsGT (a := 6 / 5) hc₂).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (6 / 5 : ℝ) < 3 / 2 by norm_num)] with x hx
    set u := Real.sqrt (x - 6 / 5)
    have hgx : infDerivExampleMap x = x - c₂ * u := infDeriv_Ioc_65_32 ⟨hx.1, hx.2.le⟩
    have hu_ne : u ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hx.1])).ne'
    have hu_sq : x - 6 / 5 = u ^ 2 := (Real.sq_sqrt (by linarith [hx.1])).symm
    rw [hgx, hg65, show x - c₂ * u - 6 / 5 = (x - 6 / 5) - c₂ * u by ring, hu_sq]
    field_simp [hu_ne]
  · set c₃ := 10 * Real.sqrt (1 / 28)
    have hc₃ : 0 < c₃ := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    refine Filter.tendsto_atBot_mono' _ ?_ (tendsto_one_sub_div_sqrt_nhdsLT (a := 3) hc₃)
    filter_upwards [Ioo_mem_nhdsLT (show (83 / 28 : ℝ) < 3 by norm_num)] with x hx
    set u := Real.sqrt (3 - x)
    set v := Real.sqrt (x - 41 / 14)
    have hgx : infDerivExampleMap x = x + 10 * (v * u) := by
      rw [infDeriv_Ioc_41_3 ⟨by linarith [hx.1], hx.2.le⟩, Real.sqrt_mul (by linarith [hx.1])]
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith [hx.2])
    have hu_sq : x - 3 = -(u ^ 2) := by
      have := Real.sq_sqrt (by linarith [hx.2] : 0 ≤ 3 - x)
      linarith
    have heq_q : (infDerivExampleMap x - infDerivExampleMap 3) / (x - 3) = 1 - (10 * v) / u := by
      rw [hgx, hg3, show x + 10 * (v * u) - 3 = (x - 3) + 10 * (v * u) by ring, hu_sq]
      field_simp [hu_pos.ne']; ring
    rw [heq_q]
    have hv_ge : Real.sqrt (1 / 28) ≤ v := Real.sqrt_le_sqrt (by linarith [hx.1])
    have hdiv_le : c₃ / u ≤ (10 * v) / u :=
      div_le_div_of_nonneg_right (by dsimp [c₃]; linarith) hu_pos.le
    linarith
  · refine (tendsto_one_sub_div_sqrt_nhdsGT (a := 3) zero_lt_one).congr' ?_
    filter_upwards [eventually_nhdsWithin_of_forall fun x (hx : 3 < x) ↦ hx] with x hx
    set u := Real.sqrt (x - 3)
    have hgx : infDerivExampleMap x = x - u := infDeriv_Ioi_3 hx
    have hu_ne : u ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hu_sq : x - 3 = u ^ 2 := (Real.sq_sqrt (by linarith)).symm
    rw [hgx, hg3, show x - u - 3 = (x - 3) - u by ring, hu_sq]
    field_simp [hu_ne]

/-- Finite interior one-sided derivatives $g'(1^+) = -27 / 23$ and $g'((6 / 5)^-) = -27 / 23$. -/
theorem hasDerivWithinAt_infDerivExampleMap_interior :
    HasDerivWithinAt infDerivExampleMap (-27 / 23) (Set.Ioi 1) 1 ∧
    HasDerivWithinAt infDerivExampleMap (-27 / 23) (Set.Iio (6 / 5)) (6 / 5) := by
  set h : ℝ → ℝ := fun x ↦ x - 5 / (23 * Real.pi) * Real.sin (10 * Real.pi * (x - 1))
  have hderiv : ∀ x : ℝ, HasDerivAt h (1 - (50 / 23) * Real.cos (10 * Real.pi * (x - 1))) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ 10 * Real.pi * (y - 1)) (10 * Real.pi) x := by
      simpa using ((hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℝ))).const_mul (10 * Real.pi)
    have h2 : HasDerivAt (fun y : ℝ ↦ 5 / (23 * Real.pi) * Real.sin (10 * Real.pi * (y - 1)))
        (5 / (23 * Real.pi) * (Real.cos (10 * Real.pi * (x - 1)) * (10 * Real.pi))) x :=
      ((Real.hasDerivAt_sin _).comp x h1).const_mul (5 / (23 * Real.pi))
    have h3 : HasDerivAt h
        (1 - 5 / (23 * Real.pi) * (Real.cos (10 * Real.pi * (x - 1)) * (10 * Real.pi))) x :=
      (hasDerivAt_id' x).sub h2
    have hval : 1 - 5 / (23 * Real.pi) * (Real.cos (10 * Real.pi * (x - 1)) * (10 * Real.pi)) =
        1 - (50 / 23) * Real.cos (10 * Real.pi * (x - 1)) := by
      field_simp [Real.pi_ne_zero]; ring
    rwa [hval] at h3
  have hg1 : infDerivExampleMap 1 = h 1 := by
    rw [(isFixedPt_infDerivExampleMap_iff 1).mpr (Or.inr (Or.inl rfl))]; dsimp [h]; simp
  have hg65 : infDerivExampleMap (6 / 5) = h (6 / 5) := by
    rw [(isFixedPt_infDerivExampleMap_iff (6 / 5)).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
    dsimp [h]; rw [show 10 * Real.pi * (6 / 5 - 1) = 2 * Real.pi by ring, Real.sin_two_pi]; ring
  constructor
  · have hd1 : HasDerivWithinAt h (-27 / 23) (Set.Ioi 1) 1 := by
      convert (hderiv 1).hasDerivWithinAt using 1; simp; norm_num
    refine hd1.congr_of_eventuallyEq ?_ hg1
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 6 / 5 by norm_num)] with x hx
    exact infDeriv_Ioc_1_65 ⟨hx.1, hx.2.le⟩
  · have hd65 : HasDerivWithinAt h (-27 / 23) (Set.Iio (6 / 5)) (6 / 5) := by
      convert (hderiv (6 / 5)).hasDerivWithinAt using 1
      rw [show 10 * Real.pi * (6 / 5 - 1) = 2 * Real.pi by ring, Real.cos_two_pi]; norm_num
    refine hd65.congr_of_eventuallyEq ?_ hg65
    filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) < 6 / 5 by norm_num)] with x hx
    exact infDeriv_Ioc_1_65 ⟨hx.1, hx.2.le⟩

/-! ### 3. Circulation Block Admissibility, $\beta_0 = 27 / 50$, and $\beta_0 < \beta_1$ -/

/-- Restricted equilibrium sequence $\mathbb{K} = \{0, 1, 11 / 10, 6 / 5, 41 / 14\}$ on
$[0, 41 / 14]$. -/
noncomputable def infDerivK (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then 1 else if j = 2 then 11 / 10
  else if j = 3 then 6 / 5 else 41 / 14

/-- Unapplied definitional unfolding of `infDerivK`. -/
lemma infDerivK_def :
    infDerivK = fun j ↦
      if j = 0 then 0 else if j = 1 then 1 else if j = 2 then 11 / 10
      else if j = 3 then 6 / 5 else 41 / 14 := by rfl

@[simp, grind =]
lemma infDerivK_apply (j : ℕ) :
    infDerivK j =
      if j = 0 then 0 else if j = 1 then 1 else if j = 2 then 11 / 10
      else if j = 3 then 6 / 5 else 41 / 14 := by rfl

/-- Left one-sided Lipschitz constants on $[0, 41 / 14]$: $L_1^- = \top$, $L_3^- = 27 / 23$. -/
noncomputable def infDerivLminus (i : ℕ) : WithTop ℝ :=
  if i = 0 then ⊤ else ((27 / 23 : ℝ) : WithTop ℝ)

/-- Unapplied definitional unfolding of `infDerivLminus`. -/
lemma infDerivLminus_def :
    infDerivLminus = fun i ↦ if i = 0 then ⊤ else ((27 / 23 : ℝ) : WithTop ℝ) := by rfl

@[simp, grind =]
lemma infDerivLminus_apply (i : ℕ) :
    infDerivLminus i = if i = 0 then ⊤ else ((27 / 23 : ℝ) : WithTop ℝ) := by rfl

/-- Right one-sided Lipschitz constants on $[0, 41 / 14]$: $L_1^+ = 27 / 23$, $L_3^+ = \top$. -/
noncomputable def infDerivLplus (i : ℕ) : WithTop ℝ :=
  if i = 0 then ((27 / 23 : ℝ) : WithTop ℝ) else ⊤

/-- Unapplied definitional unfolding of `infDerivLplus`. -/
lemma infDerivLplus_def :
    infDerivLplus = fun i ↦ if i = 0 then ((27 / 23 : ℝ) : WithTop ℝ) else ⊤ := by rfl

@[simp, grind =]
lemma infDerivLplus_apply (i : ℕ) :
    infDerivLplus i = if i = 0 then ((27 / 23 : ℝ) : WithTop ℝ) else ⊤ := by rfl

private lemma infDerivExampleMap_Ioo_bounds {x : ℝ} (hx0 : 0 < x) (hx4 : x < 41 / 14) :
    0 < infDerivExampleMap x ∧ infDerivExampleMap x < 41 / 14 := by
  rcases le_or_gt x (9 / 10) with h9 | h9
  · rw [infDeriv_Ioc_0_9 ⟨hx0, h9⟩]; exact ⟨by linarith, by linarith⟩
  · rcases le_or_gt x 1 with h1 | h1
    · have hs1 : 0 < Real.sqrt (1 / 10 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
      rw [infDeriv_Ioc_9_1 ⟨h9, h1⟩]
      have hsq_le : Real.sqrt (1 - x) ≤ Real.sqrt (1 / 10) := Real.sqrt_le_sqrt (by linarith)
      have hnonneg : 0 ≤ (6 / 10) / ((42 / 100) * Real.sqrt (1 / 10)) * Real.sqrt (1 - x) :=
        mul_nonneg (div_pos (by norm_num) (mul_pos (by norm_num) hs1)).le (Real.sqrt_nonneg _)
      have hub : (6 / 10) / ((42 / 100) * Real.sqrt (1 / 10)) * Real.sqrt (1 - x) ≤ 10 / 7 := by
        calc (6 / 10) / ((42 / 100) * Real.sqrt (1 / 10)) * Real.sqrt (1 - x)
            ≤ (6 / 10) / ((42 / 100) * Real.sqrt (1 / 10)) * Real.sqrt (1 / 10) :=
              mul_le_mul_of_nonneg_left hsq_le
                (div_pos (by norm_num) (mul_pos (by norm_num) hs1)).le
          _ = 10 / 7 := by field_simp [hs1.ne']; ring
      exact ⟨by linarith, by linarith⟩
    · rcases le_or_gt x (6 / 5) with h65 | h65
      · rw [infDeriv_Ioc_1_65 ⟨h1, h65⟩]
        have hcoef_le : 5 / (23 * Real.pi) ≤ 5 / 46 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.two_le_pi])
        have habs : |5 / (23 * Real.pi) * Real.sin (10 * Real.pi * (x - 1))| ≤ 5 / 46 := by
          rw [abs_mul, abs_of_pos (div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos))]
          calc 5 / (23 * Real.pi) * |Real.sin (10 * Real.pi * (x - 1))|
              ≤ 5 / (23 * Real.pi) * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
                (div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos)).le
            _ ≤ 5 / 46 := by linarith
        have hb := abs_le.mp habs
        exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
      · rcases le_or_gt x (3 / 2) with h32 | h32
        · set s := Real.sqrt (3 / 10 : ℝ)
          set u := Real.sqrt (x - 6 / 5)
          have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
          have hs_sq : s ^ 2 = 3 / 10 := Real.sq_sqrt (by norm_num)
          have hu_sq : u ^ 2 = x - 6 / 5 := Real.sq_sqrt (by linarith)
          have hu_le_s : u ≤ s := Real.sqrt_le_sqrt (by linarith)
          have hgx : infDerivExampleMap x = x - (6 / 10) / ((42 / 100) * s) * u :=
            infDeriv_Ioc_65_32 ⟨h65, h32⟩
          have hcoef_eq : (6 / 10) / ((42 / 100) * s) = (100 / 21) * s := by
            field_simp [hs_pos.ne']; nlinarith [hs_sq]
          have hfac : infDerivExampleMap x - 1 / 14 = (s - u) * ((79 / 21) * s - u) := by
            rw [hgx, hcoef_eq]; nlinarith [hs_sq, hu_sq]
          have hge : 1 / 14 ≤ infDerivExampleMap x := by
            linarith [mul_nonneg (sub_nonneg.mpr hu_le_s) (by linarith : 0 ≤ (79 / 21) * s - u)]
          have hle : infDerivExampleMap x ≤ x := by
            rw [hgx, hcoef_eq]; nlinarith [mul_nonneg hs_pos.le (Real.sqrt_nonneg (x - 6 / 5))]
          exact ⟨by linarith, by linarith⟩
        · rw [infDeriv_Ioc_32_41 ⟨h32, hx4.le⟩]; exact ⟨by linarith, by linarith⟩

/-- On $[0, 41 / 14]$, `infDerivExampleMap` satisfies `IsCirculationBlock` with $m = 0, r = 2$,
$0 \in I^+$, and $1 \in I^-$. -/
theorem isCirculationBlock_infDerivExampleMap :
    IsCirculationBlock infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus := by
  refine isCirculationBlock_iff.mpr ⟨le_rfl,
    isAdmissibleArbEquilibria_iff.mpr ⟨isArbEquilibriaMap_iff.mpr ?_,
      isArbOneSidedLip_iff.mpr ?_, ?_, Or.inl ⟨2, rfl⟩⟩,
    fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
  · refine ⟨by omega, continuous_infDerivExampleMap,
      ⟨fun j hj ↦ ?_, WithTop.coe_lt_coe.mpr (by change (6 / 5 : ℝ) < 41 / 14; norm_num)⟩,
      ⟨fun j hj ↦ ?_, fun k hk ↦ ?_⟩, fun p hp ↦ ?_, fun htop ↦ (WithTop.coe_ne_top htop).elim⟩
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        (dsimp [infDerivK]; norm_num)
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · exact (isFixedPt_infDerivExampleMap_iff 0).mpr (Or.inl rfl)
      · exact (isFixedPt_infDerivExampleMap_iff 1).mpr (Or.inr (Or.inl rfl))
      · exact (isFixedPt_infDerivExampleMap_iff (11 / 10)).mpr (Or.inr (Or.inr (Or.inl rfl)))
      · exact (isFixedPt_infDerivExampleMap_iff (6 / 5)).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · cases WithTop.coe_inj.mp hk.symm
      exact (isFixedPt_infDerivExampleMap_iff (41 / 14)).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
      · refine ⟨fun _ x hx ↦ ?_, fun ho ↦ absurd ho (by decide)⟩
        rw [segIoo_of_add_one_lt (by omega)] at hx; change x ∈ Set.Ioo 0 1 at hx
        rcases le_or_gt x (9 / 10) with h9 | h9
        · rw [infDeriv_Ioc_0_9 ⟨hx.1, h9⟩]; linarith [hx.1]
        · rw [infDeriv_Ioc_9_1 ⟨h9, hx.2.le⟩]
          have hc : 0 ≤ (6 / 10) / ((42 / 100) * Real.sqrt (1 / 10)) * Real.sqrt (1 - x) :=
            mul_nonneg (div_pos (by norm_num)
              (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))).le (Real.sqrt_nonneg _)
          linarith
      · refine ⟨fun he ↦ absurd he (by decide), fun _ x hx ↦ ?_⟩
        rw [segIoo_of_add_one_lt (by omega)] at hx; change x ∈ Set.Ioo 1 (11 / 10) at hx
        exact (sub_neg.mpr ((infDeriv_sin_sign_seg hx.1 (by linarith [hx.2])).1 hx.2)).le
      · refine ⟨fun _ x hx ↦ ?_, fun ho ↦ absurd ho (by decide)⟩
        rw [segIoo_of_add_one_lt (by omega)] at hx; change x ∈ Set.Ioo (11 / 10) (6 / 5) at hx
        exact (sub_pos.mpr ((infDeriv_sin_sign_seg (by linarith [hx.1]) hx.2).2.2 hx.1)).le
      · refine ⟨fun he ↦ absurd he (by decide), fun _ x hx ↦ ?_⟩
        rw [segIoo_of_le_add_one (by omega), upperIoo_coe] at hx
        change x ∈ Set.Ioo (6 / 5) (41 / 14) at hx
        rcases le_or_gt x (3 / 2) with h32 | h32
        · rw [infDeriv_Ioc_65_32 ⟨hx.1, h32⟩]
          have hc : 0 ≤ (6 / 10) / ((42 / 100) * Real.sqrt (3 / 10)) * Real.sqrt (x - 6 / 5) :=
            mul_nonneg (div_pos (by norm_num)
              (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))).le (Real.sqrt_nonneg _)
          linarith
        · rw [infDeriv_Ioc_32_41 ⟨h32, hx.2.le⟩]; linarith [hx.2]
  · refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · refine ⟨show ((0 : ℝ) : WithTop ℝ) < ((27 / 23 : ℝ) : WithTop ℝ) from
          WithTop.coe_lt_coe.mpr (by norm_num), fun L hL x hx ↦ ?_⟩
        have hL_eq : L = 27 / 23 := WithTop.coe_inj.mp (by simpa [infDerivLplus] using hL.symm)
        subst hL_eq
        rw [segIoo_of_add_one_lt (by omega)] at hx; change x ∈ Set.Ioo 1 (11 / 10) at hx
        change 1 - infDerivExampleMap x ≤ (27 / 23) * (x - 1)
        have hgx := infDeriv_Ioc_1_65 ⟨hx.1, by linarith [hx.2]⟩
        have hsin := Real.sin_le (by nlinarith [Real.pi_pos, hx.1] : 0 ≤ 10 * Real.pi * (x - 1))
        have hmul := mul_le_mul_of_nonneg_left hsin
          (div_pos (by norm_num : (0 : ℝ) < 5)
            (mul_pos (by norm_num : (0 : ℝ) < 23) Real.pi_pos)).le
        have hprod : 5 / (23 * Real.pi) * (10 * Real.pi * (x - 1)) = (50 / 23) * (x - 1) := by
          field_simp [Real.pi_ne_zero]; ring
        rw [hgx]; linarith
      · exact ⟨by simp [infDerivLplus], fun L hL ↦ by simp at hL⟩
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact ⟨by simp [infDerivLminus], fun L _ hL ↦ by simp at hL⟩
      · refine ⟨show ((0 : ℝ) : WithTop ℝ) < ((27 / 23 : ℝ) : WithTop ℝ) from
          WithTop.coe_lt_coe.mpr (by norm_num), fun L k hL hk x hx ↦ ?_⟩
        have hL_eq : L = 27 / 23 := WithTop.coe_inj.mp (by simpa [infDerivLminus] using hL.symm)
        rw [equilAt_of_lt (by omega)] at hk
        have hk_eq : k = 6 / 5 := WithTop.coe_inj.mp (by simpa [infDerivK] using hk.symm)
        subst hL_eq hk_eq
        change x ∈ Set.Ioo (11 / 10) (6 / 5) at hx
        have hgx := infDeriv_Ioc_1_65 ⟨by linarith [hx.1], hx.2.le⟩
        have hid : 10 * Real.pi * (x - 1) = -(10 * Real.pi * (6 / 5 - x)) + 2 * Real.pi := by ring
        have hsin_eq :
            Real.sin (10 * Real.pi * (x - 1)) = -Real.sin (10 * Real.pi * (6 / 5 - x)) := by
          rw [hid, Real.sin_add_two_pi, Real.sin_neg]
        have hsin := Real.sin_le
          (by nlinarith [Real.pi_pos, hx.2] : 0 ≤ 10 * Real.pi * (6 / 5 - x))
        have hmul := mul_le_mul_of_nonneg_left hsin
          (div_pos (by norm_num : (0 : ℝ) < 5)
            (mul_pos (by norm_num : (0 : ℝ) < 23) Real.pi_pos)).le
        have hprod : 5 / (23 * Real.pi) * (10 * Real.pi * (6 / 5 - x)) =
            (50 / 23) * (6 / 5 - x) := by field_simp [Real.pi_ne_zero]; ring
        rw [hgx, hsin_eq]; linarith
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [infDerivLminus, infDerivLplus, WithTop.coe_lt_top]
  · have hi0 : i = 0 := by omega
    subst hi0; rw [mem_iPlusSet]; simp [infDerivLplus, infDerivLminus]
  · have hi1' : i = 1 := by omega
    subst hi1'; rw [mem_iMinusSet]; simp [infDerivLplus, infDerivLminus, WithTop.coe_lt_top]

/-- Exact evaluation $\bar{L} = 27 / 23$ and $\beta_0 = 27 / 50$ ($0.54$) on $[0, 41 / 14]$. -/
theorem blockBetaZero_infDerivExampleMap :
    barL infDerivExampleMap 4 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus = 27 / 23 ∧
    blockBetaZero infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus = 27 / 50 := by
  have hK0 : infDerivK 0 = 0 := rfl
  have hleft : leftBoundLip infDerivExampleMap (infDerivK 0) ((41 / 14 : ℝ) : WithTop ℝ) = 1 := by
    rw [leftBoundLip_apply, upperIoo_coe, hK0]
    refine max_eq_left (csSup_le ⟨(0 - infDerivExampleMap 1) / (1 - 0), 1, by norm_num, rfl⟩ ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact le_trans (div_nonpos_of_nonpos_of_nonneg
      (by linarith [(infDerivExampleMap_Ioo_bounds hx.1 hx.2).1]) (by linarith [hx.1])) zero_le_one
  have hright : rightBoundLip infDerivExampleMap (infDerivK 0) ((41 / 14 : ℝ) : WithTop ℝ) = 1 := by
    rw [rightBoundLip_coe, hK0]
    refine max_eq_left
      (csSup_le ⟨(infDerivExampleMap 1 - 41 / 14) / (41 / 14 - 1), 1, by norm_num, rfl⟩ ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact le_trans (div_nonpos_of_nonpos_of_nonneg
      (by linarith [(infDerivExampleMap_Ioo_bounds hx.1 hx.2).2]) (by linarith [hx.2])) zero_le_one
  have hbar : barL infDerivExampleMap 4 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus = 27 / 23 := by
    rw [barL_def]
    refine le_antisymm ?_ ?_
    · rw [Finset.max'_le_iff]
      intro y hy; simp only [Finset.mem_insert, Finset.mem_image, mem_oddPairIdxSet] at hy
      rcases hy with rfl | rfl | ⟨i, hi, rfl⟩
      · linarith
      · linarith
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          (rw [minLip_apply]; simp [infDerivLminus, infDerivLplus])
    · refine le_trans ?_ (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨0, mem_oddPairIdxSet.mpr (by omega), rfl⟩))))
      rw [minLip_apply]; simp [infDerivLminus, infDerivLplus]
  refine ⟨hbar, ?_⟩
  rw [isCirculationBlock_infDerivExampleMap.blockBetaZero_eq, show 2 * (0 + 2) = 4 by norm_num,
    hbar]
  norm_num

/-- At $\beta = 29 / 50$ ($0.58$), `pbcMap infDerivExampleMap (29 / 50)` possesses two exact
rational period-$2$ cycles $\{9 / 10, 3 / 2\}$ and $\{39 / 40, 51 / 40\}$ in $(0, 1) \cup
(6 / 5, 3 / 2]$. -/
theorem two_cycles_infDerivExampleMap_at_29_div_50 :
    pbcMap infDerivExampleMap (29 / 50) (9 / 10) = 3 / 2 ∧
    pbcMap infDerivExampleMap (29 / 50) (3 / 2) = 9 / 10 ∧
    pbcMap infDerivExampleMap (29 / 50) (39 / 40) = 51 / 40 ∧
    pbcMap infDerivExampleMap (29 / 50) (51 / 40) = 39 / 40 := by
  have hs1 : Real.sqrt (1 / 10 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3 : Real.sqrt (3 / 10 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hg9 : infDerivExampleMap (9 / 10) = 163 / 70 := by
    rw [infDeriv_Ioc_0_9 ⟨by norm_num, le_rfl⟩]; norm_num
  have hg15 : infDerivExampleMap (3 / 2) = 1 / 14 := by
    rw [infDeriv_Ioc_65_32 ⟨by norm_num, le_rfl⟩, show (3 / 2 : ℝ) - 6 / 5 = 3 / 10 by norm_num]
    field_simp [hs3]; ring
  have hg39 : infDerivExampleMap (39 / 40) = 473 / 280 := by
    rw [infDeriv_Ioc_9_1 ⟨by norm_num, by norm_num⟩]
    have hsq : Real.sqrt (1 - 39 / 40 : ℝ) = (1 / 2) * Real.sqrt (1 / 10) := by
      rw [show (1 : ℝ) - 39 / 40 = (1 / 2) ^ 2 * (1 / 10) by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hsq]; field_simp [hs1]; ring
  have hg51 : infDerivExampleMap (51 / 40) = 157 / 280 := by
    rw [infDeriv_Ioc_65_32 ⟨by norm_num, by norm_num⟩]
    have hsq : Real.sqrt (51 / 40 - 6 / 5 : ℝ) = (1 / 2) * Real.sqrt (3 / 10) := by
      rw [show (51 / 40 : ℝ) - 6 / 5 = (1 / 2) ^ 2 * (3 / 10) by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hsq]; field_simp [hs3]; ring
  refine ⟨by rw [pbcMap_apply, hg9]; norm_num, by rw [pbcMap_apply, hg15]; norm_num,
    by rw [pbcMap_apply, hg39]; norm_num, by rw [pbcMap_apply, hg51]; norm_num⟩

private lemma pbcTraj_two_cycle_not_tendsto {g : ℝ → ℝ} {β a b : ℝ} (hne : a ≠ b)
    (hab : pbcMap g β a = b) (hba : pbcMap g β b = a) :
    ∀ xLim : ℝ, ¬ Filter.Tendsto (pbcTraj g (fun _ ↦ β) a) Filter.atTop (nhds xLim) := by
  have h2 : ∀ n : ℕ, pbcTraj g (fun _ ↦ β) a (2 * n) = a ∧
      pbcTraj g (fun _ ↦ β) a (2 * n + 1) = b := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨pbcTraj_zero _ _ _, ?_⟩
      change pbcTraj g (fun _ ↦ β) a (0 + 1) = b
      rw [pbcTraj_succ, pbcTraj_zero, hab]
    | succ n ih =>
      have he : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      have h_even : pbcTraj g (fun _ ↦ β) a (2 * (n + 1)) = a := by
        rw [he, pbcTraj_succ, ih.2, hba]
      exact ⟨h_even, by rw [pbcTraj_succ, h_even, hab]⟩
  intro xLim hlim
  have hsub_e : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr ⟨B, fun n hn ↦ by omega⟩
  have hsub_o : Filter.Tendsto (fun n : ℕ ↦ 2 * n + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr ⟨B, fun n hn ↦ by omega⟩
  have ha : Filter.Tendsto (fun n : ℕ ↦ pbcTraj g (fun _ ↦ β) a (2 * n))
      Filter.atTop (nhds a) :=
    (tendsto_const_nhds (x := a)).congr fun n ↦ ((h2 n).1).symm
  have hb : Filter.Tendsto (fun n : ℕ ↦ pbcTraj g (fun _ ↦ β) a (2 * n + 1))
      Filter.atTop (nhds b) :=
    (tendsto_const_nhds (x := b)).congr fun n ↦ ((h2 n).2).symm
  exact hne ((tendsto_nhds_unique ha (hlim.comp hsub_e)).trans
    (tendsto_nhds_unique (hlim.comp hsub_o) hb))

/-- At $\beta = 29 / 50 \in (\beta_0, 1)$, the endpoint sequences $(d_k, c_k)$ never stabilize
($k_0(29 / 50) = \top$), satisfy $9 / 10 < 39 / 40 \le \hat{d}(29 / 50) < d_k(29 / 50) \le 1$ and
$6 / 5 \le c_k(29 / 50) < \hat{c}(29 / 50) \le 51 / 40 < 3 / 2$ for all $k \in \mathbb{N}$, and
force $27 / 50 = \beta_0 < 29 / 50 \le \beta_1$. -/
theorem blockKZero_eq_top_and_lt_blockBetaOne_infDerivExampleMap :
    (∀ k : ℕ, 39 / 40 < blockDSeq infDerivExampleMap 0 infDerivK
        ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) k ∧
      blockCSeq infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) k <
        51 / 40) ∧
    39 / 40 ≤ blockDLim infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) ∧
    blockCLim infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) ≤ 51 / 40 ∧
    blockKZero infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) = ⊤ ∧
    29 / 50 ≤ blockBetaOne infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus ∧
    blockBetaZero infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus <
      blockBetaOne infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
        infDerivLminus infDerivLplus := by
  have hblk := isCirculationBlock_infDerivExampleMap
  have hβ0 := blockBetaZero_infDerivExampleMap.2
  have hβ_Ioo : (29 / 50 : ℝ) ∈
      Set.Ioo (blockBetaZero infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
        infDerivLminus infDerivLplus) 1 := by rw [hβ0]; norm_num
  obtain ⟨hc9, hc15, hc39, hc51⟩ := two_cycles_infDerivExampleMap_at_29_div_50
  have hnot39 := pbcTraj_two_cycle_not_tendsto (by norm_num : (39 / 40 : ℝ) ≠ 51 / 40) hc39 hc51
  have hnot51 := pbcTraj_two_cycle_not_tendsto (by norm_num : (51 / 40 : ℝ) ≠ 39 / 40) hc51 hc39
  have hcore := blockDCSeq_core hblk (29 / 50)
  have hK0 : infDerivK 0 = 0 := rfl
  have hK1 : infDerivK (2 * 0 + 1) = 1 := rfl
  have hK3 : infDerivK (2 * 0 + 3) = 6 / 5 := rfl
  have hseq_bd : ∀ k : ℕ,
      39 / 40 < blockDSeq infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) k ∧
      blockCSeq infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) k <
        51 / 40 := fun k ↦ by
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      have hc_ge : (6 / 5 : ℝ) ≤
          blockCSeq infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) k :=
        hK3 ▸ (hcore k).2.2.2.1
      rcases tendsto_of_mem_Icc_blockDCSeq hblk hβ_Ioo ⟨le_rfl, by norm_num⟩ k
        (fun _ ↦ ⟨le_rfl, le_rfl⟩) (isPBCSolution_pbcTraj _ _ _)
        (by rw [pbcTraj_zero]; exact ⟨hle, by linarith⟩) with
        ⟨_, _, hlim⟩ | ⟨_, _, _, _, _, hlim⟩ | ⟨_, _, _, _, _, hlim⟩ <;> exact hnot39 _ hlim
    · by_contra hge; push Not at hge
      have hd_le :
          blockDSeq infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) k ≤ 1 :=
        hK1 ▸ (hcore k).2.1
      rcases tendsto_of_mem_Icc_blockDCSeq hblk hβ_Ioo ⟨le_rfl, by norm_num⟩ k
        (fun _ ↦ ⟨le_rfl, le_rfl⟩) (isPBCSolution_pbcTraj _ _ _)
        (by rw [pbcTraj_zero]; exact ⟨by linarith, hge⟩) with
        ⟨_, _, hlim⟩ | ⟨_, _, _, _, _, hlim⟩ | ⟨_, _, _, _, _, hlim⟩ <;> exact hnot51 _ hlim
  have hd_lim_ge :
      39 / 40 ≤ blockDLim infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) := by
    rw [blockDLim_apply]; exact le_ciInf fun k ↦ (hseq_bd k).1.le
  have hc_lim_le :
      blockCLim infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) ≤ 51 / 40 := by
    rw [blockCLim_apply]; exact ciSup_le fun k ↦ (hseq_bd k).2.le
  have hgmax_ge : (163 / 70 : ℝ) ≤ blockGMax infDerivExampleMap 0 infDerivK := by
    have hg9 : infDerivExampleMap (9 / 10) = 163 / 70 := by
      rw [infDeriv_Ioc_0_9 ⟨by norm_num, le_rfl⟩]; norm_num
    rw [← hg9]
    exact (blockGMax_bounds hblk).2 (9 / 10) ⟨by rw [hK0]; norm_num, by rw [hK1]; norm_num⟩
  have hcap_gt : (3 / 2 : ℝ) <
      blockUpperCapReal infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) := by
    refine WithTop.coe_lt_coe.mp ?_
    rw [coe_blockUpperCapReal, blockUpperCap_apply]
    exact lt_min (WithTop.coe_lt_coe.mpr (by linarith)) (WithTop.coe_lt_coe.mpr (by norm_num))
  have hstrict : ∀ k : ℕ,
      blockDSeq infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) (k + 1) <
        blockDSeq infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) k ∧
      blockCSeq infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) k <
        blockCSeq infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) (k + 1) := by
    intro k
    have hK0ck : pbcMap infDerivExampleMap (29 / 50) (infDerivK 0) <
        blockCSeq infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) k := by
      have hp0 : pbcMap infDerivExampleMap (29 / 50) (infDerivK 0) = 0 := by
        rw [hK0, pbcMap_apply, infDeriv_of_nonpos le_rfl]; ring
      linarith [hK3 ▸ (hcore k).2.2.2.1]
    have hd_spec := blockDSeq_succ_spec (m := 0) (K := infDerivK)
      (Ktop := ((41 / 14 : ℝ) : WithTop ℝ)) (β := 29 / 50) continuous_infDerivExampleMap
      (k := k) (hcore k).1 hK0ck (hcore k).2.2.2.2.2.2.1
    have hc_spec := blockCSeq_succ_spec (m := 0) (K := infDerivK)
      (Ktop := ((41 / 14 : ℝ) : WithTop ℝ)) (β := 29 / 50) continuous_infDerivExampleMap
      (k := k) (le_trans hd_spec.2.1 (hcore k).2.2.2.2.2.2.2.1)
    have hnot_all_d : ¬ ∀ y ∈ Set.Icc (infDerivK 0)
        (blockDSeq infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) k),
        pbcMap infDerivExampleMap (29 / 50) y ≤
          blockCSeq infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) k := by
      intro hall
      have hle := hall (9 / 10) ⟨by rw [hK0]; norm_num,
        le_trans (by norm_num : (9 / 10 : ℝ) ≤ 39 / 40) (hseq_bd k).1.le⟩
      linarith [hc9, (hseq_bd k).2]
    have hnot_all_c : ¬ ∀ y ∈ upperIco
        (blockCSeq infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) k)
        (blockUpperCap infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)),
        blockDSeq infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) (k + 1) ≤
          pbcMap infDerivExampleMap (29 / 50) y := by
      intro hall
      have hmem : (3 / 2 : ℝ) ∈ upperIco
          (blockCSeq infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) k)
          (blockUpperCap infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)) := by
        rw [← coe_blockUpperCapReal, upperIco_coe]
        exact ⟨le_trans (hseq_bd k).2.le (by norm_num), hcap_gt⟩
      have hge := hall (3 / 2) hmem
      linarith [hc15, (hseq_bd (k + 1)).1]
    induction k with
    | zero =>
      have hd_lt :
          blockDSeq infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) 1 <
            blockDSeq infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) 0 := by
        refine lt_of_le_of_ne hd_spec.2.1 fun heq ↦ ?_
        rcases hd_spec.2.2.2 with ⟨hall, _⟩ | ⟨_, hval⟩
        · exact hnot_all_d hall
        · rw [heq, blockDSeq_zero, blockCSeq_zero, hK1, hK3, pbcMap_apply,
            (isFixedPt_infDerivExampleMap_iff 1).mpr (Or.inr (Or.inl rfl))] at hval
          norm_num at hval
      refine ⟨hd_lt, lt_of_le_of_ne hc_spec.1 fun heq ↦ ?_⟩
      rcases hc_spec.2.2 with ⟨hall, _⟩ | ⟨_, _, hval⟩
      · exact hnot_all_c hall
      · linarith [(hcore 0).2.2.2.2.2.2.2.1, heq ▸ hval, hd_lt]
    | succ j ih =>
      obtain ⟨_, hc_lt_j⟩ := ih
        (by rw [hK0, pbcMap_apply, infDeriv_of_nonpos le_rfl]; linarith [hK3 ▸ (hcore j).2.2.2.1])
        (blockDSeq_succ_spec continuous_infDerivExampleMap (hcore j).1
          (by rw [hK0, pbcMap_apply, infDeriv_of_nonpos le_rfl]; linarith [hK3 ▸ (hcore j).2.2.2.1])
          (hcore j).2.2.2.2.2.2.1)
        (blockCSeq_succ_spec continuous_infDerivExampleMap
          (le_trans (hcore j).2.2.1 (hcore j).2.2.2.2.2.2.2.1))
        (fun hall ↦ by
          have := hall (9 / 10) ⟨by rw [hK0]; norm_num,
            le_trans (by norm_num : (9 / 10 : ℝ) ≤ 39 / 40) (hseq_bd j).1.le⟩
          linarith [hc9, (hseq_bd j).2])
        (fun hall ↦ by
          have hmem : (3 / 2 : ℝ) ∈ upperIco
              (blockCSeq infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) j)
              (blockUpperCap infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)) := by
            rw [← coe_blockUpperCapReal, upperIco_coe]
            exact ⟨le_trans (hseq_bd j).2.le (by norm_num), hcap_gt⟩
          have := hall (3 / 2) hmem
          linarith [hc15, (hseq_bd (j + 1)).1])
      have hd_lt :
          blockDSeq infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) (j + 2) <
            blockDSeq infDerivExampleMap 0 infDerivK
              ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) (j + 1) := by
        refine lt_of_le_of_ne hd_spec.2.1 fun heq ↦ ?_
        rcases hd_spec.2.2.2 with ⟨hall, _⟩ | ⟨_, hval⟩
        · exact hnot_all_d hall
        · have hle_cj := (hcore j).2.2.2.2.2.2.2.2.1
            (blockDSeq infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) (j + 1))
            ⟨le_rfl, (hcore (j + 1)).2.1⟩
          linarith [heq ▸ hval, hc_lt_j]
      refine ⟨hd_lt, lt_of_le_of_ne hc_spec.1 fun heq ↦ ?_⟩
      rcases hc_spec.2.2 with ⟨hall, _⟩ | ⟨_, _, hval⟩
      · exact hnot_all_c hall
      · linarith [(hcore (j + 1)).2.2.2.2.2.2.2.1, heq ▸ hval, hd_lt]
  have hk0_top :
      blockKZero infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) = ⊤ := by
    rw [blockKZero_apply]
    suffices hemp : blockStopSet infDerivExampleMap 0 infDerivK
        ((41 / 14 : ℝ) : WithTop ℝ) (29 / 50) = ∅ by simp [hemp]
    refine Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ ?_
    rcases (mem_blockStopSet.mp hk).2 with hd_eq | hc_eq
    · exact (hstrict k).1.ne hd_eq.symm
    · exact (hstrict k).2.ne hc_eq
  have hβ1_ge : 29 / 50 ≤ blockBetaOne infDerivExampleMap 0 2 infDerivK
      ((41 / 14 : ℝ) : WithTop ℝ) infDerivLminus infDerivLplus := by
    by_contra hlt; push Not at hlt
    obtain ⟨⟨xLim, _, _, hlim⟩, _⟩ := tendsto_of_gt_blockBetaOne_Ico hblk ⟨hlt, by norm_num⟩
      ⟨le_rfl, by norm_num⟩ (fun _ ↦ ⟨le_rfl, le_rfl⟩) (isPBCSolution_pbcTraj _ _ (39 / 40))
      (by rw [pbcTraj_zero, upperIoo_coe, hK0]; norm_num)
    exact hnot39 xLim hlim
  exact ⟨hseq_bd, hd_lim_ge, hc_lim_le, hk0_top, hβ1_ge,
    lt_of_lt_of_le (by rw [hβ0]; norm_num) hβ1_ge⟩

end Papers.arxiv_2208_08980
