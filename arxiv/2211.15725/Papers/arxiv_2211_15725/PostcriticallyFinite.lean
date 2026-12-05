module
/- Source paper attribution (adapted work):
   Adapted from: Xavier Buff and Sarah Koch, "Totally real points in the Mandelbrot set",
   arXiv:2211.15725 (v1), https://arxiv.org/abs/2211.15725v1.
   Copyright (c) 2022 Xavier Buff, Sarah Koch, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Dynamics.Complex.QuadraticArithmetic
public import Papers.arxiv_2211_15725.TotallyReal

import Papers.arxiv_2211_15725.KroneckerJoukowski

/-!
# Totally Real Postcritically Finite Quadratic Parameters

This module formalizes the postcritically finite arithmetic, real critical-orbit trichotomy, and
the Noytaptim--Petsche classification theorem in Section 1 of Xavier Buff and Sarah Koch,
*"Totally real points in the Mandelbrot set"* (`arXiv:2211.15725v1`), inside
`namespace Papers.arxiv_2211_15725` and proved in Lean with standard axioms:

1. **Milnor--Buff arithmetic and Galois-conjugate invariance**: every postcritically finite
   quadratic parameter `c ∈ ℂ` (`IsPostcriticallyFiniteQuadratic c`) is an algebraic integer over
   `ℤ` (`Papers.arxiv_2211_15725.isPostcriticallyFiniteQuadratic_isIntegral_int`), is algebraic
   over `ℚ` (`Papers.arxiv_2211_15725.isPostcriticallyFiniteQuadratic_isAlgebraic_rat`), lies in
   `algebraicClosure ℚ ℂ`
   (`Papers.arxiv_2211_15725.isPostcriticallyFiniteQuadratic_mem_algebraicClosure`),
   characterization by integrality and Mandelbrot containment of all complex `ℚ`-conjugates
   (`isPostcriticallyFiniteQuadratic_iff_isIntegral_and_rootSet_mem_mandelbrotSet`),
   and has all complex `ℚ`-conjugates postcritically finite
   (`Papers.arxiv_2211_15725.IsPostcriticallyFiniteQuadratic.of_mem_rootSet_minpoly`).
2. **Real critical-orbit trichotomy outside `[-2, 0]`**:
   - for `r ∈ (0, 1 / 4)`, the critical orbit converges to the attracting fixed point
     `((1 - √(1 - 4 r)) / 2 : ℂ)` and is infinite
     (`isAttractingFixedPt_and_tendsto_iterate_zero_of_mem_Ioo_zero_quarter`);
   - for `c = 1 / 4`, the critical orbit converges to the parabolic fixed point `1 / 2` and is
     infinite (`Papers.arxiv_2211_15725.isParabolicFixedPt_and_tendsto_iterate_zero_quarter`);
   - for `r ∈ (-∞, -2) ∪ (1 / 4, +∞)`, the critical orbit escapes to `∞` in norm and is infinite
     (`Papers.arxiv_2211_15725.tendsto_norm_iterate_zero_atTop_of_lt_neg_two_or_quarter_lt`);
   consequently every real postcritically finite parameter lies in `[-2, 0]`
   (`Papers.arxiv_2211_15725.mem_Icc_neg_two_zero_of_isPostcriticallyFiniteQuadratic_ofReal`).
3. **Classification of totally real postcritically finite parameters**:
   combining Galois invariance, the `[-2, 0]` real bound, and the Kronecker--Joukowski unit-circle
   trace classification shows that the totally real postcritically finite quadratic parameters in
   `algebraicClosure ℚ ℂ` are precisely `-2`, `-1`, and `0`
   (`Papers.arxiv_2211_15725.isTotallyRealElem_and_isPostcriticallyFiniteQuadratic_iff`,
   `Papers.arxiv_2211_15725.setOf_isTotallyRealElem_and_isPostcriticallyFiniteQuadratic`,
   `Papers.arxiv_2211_15725.isPostcriticallyFiniteQuadratic_and_forall_rootSet_im_eq_zero_iff`),
   together with non-totally-real (`Complex.I`) and real non-postcritically-finite (`1 / 4`)
   sharpness checks and exact cardinality `3`
   (`Papers.arxiv_2211_15725.ncard_isTotallyRealElem_and_isPostcriticallyFiniteQuadratic`).

## Main declarations

- `Papers.arxiv_2211_15725.isPostcriticallyFiniteQuadratic_isIntegral_int`,
  `Papers.arxiv_2211_15725.isPostcriticallyFiniteQuadratic_isAlgebraic_rat`,
  `Papers.arxiv_2211_15725.isPostcriticallyFiniteQuadratic_mem_algebraicClosure`,
  `isPostcriticallyFiniteQuadratic_iff_isIntegral_and_rootSet_mem_mandelbrotSet`,
  `Papers.arxiv_2211_15725.IsPostcriticallyFiniteQuadratic.of_mem_rootSet_minpoly`: arithmetic
  integrality, Milnor--Buff characterization, and Galois invariance of postcritically finite
  parameters.
- `Papers.arxiv_2211_15725.isAttractingFixedPt_quadraticMap_of_mem_Ioo_zero_quarter`,
  `Papers.arxiv_2211_15725.tendsto_iterate_zero_of_mem_Ioo_zero_quarter`,
  `isAttractingFixedPt_and_tendsto_iterate_zero_of_mem_Ioo_zero_quarter`,
  `Papers.arxiv_2211_15725.isParabolicFixedPt_quadraticMap_quarter`,
  `Papers.arxiv_2211_15725.tendsto_iterate_zero_quarter`,
  `Papers.arxiv_2211_15725.isParabolicFixedPt_and_tendsto_iterate_zero_quarter`,
  `Papers.arxiv_2211_15725.tendsto_norm_iterate_zero_atTop_of_lt_neg_two_or_quarter_lt`,
  `Papers.arxiv_2211_15725.mem_Icc_neg_two_zero_of_isPostcriticallyFiniteQuadratic_ofReal`: real
  critical-orbit asymptotics on `(0, 1 / 4)`, `{1 / 4}`, and `(-∞, -2) ∪ (1 / 4, +∞)` and the
  `[-2, 0]` interval bound.
- `Papers.arxiv_2211_15725.eq_neg_two_or_neg_one_or_zero_of_isPostcriticallyFiniteQuadratic`,
  `Papers.arxiv_2211_15725.isTotallyRealElem_and_isPostcriticallyFiniteQuadratic_iff`,
  `Papers.arxiv_2211_15725.setOf_isTotallyRealElem_and_isPostcriticallyFiniteQuadratic`,
  `Papers.arxiv_2211_15725.isPostcriticallyFiniteQuadratic_and_forall_rootSet_im_eq_zero_iff`:
  classification of totally real postcritically finite parameters (`{-2, -1, 0}`).
- `Papers.arxiv_2211_15725.isPostcriticallyFiniteQuadratic_I`,
  `Papers.arxiv_2211_15725.isPostcriticallyFiniteQuadratic_I_and_not_isTotallyRealElem`,
  `Papers.arxiv_2211_15725.isTotallyRealElem_quarter_and_mem_mandelbrotSet_and_not_pcf`,
  `Papers.arxiv_2211_15725.pairwise_ne_totallyReal_postcriticallyFiniteQuadratic`,
  `Papers.arxiv_2211_15725.card_finset_totallyReal_postcriticallyFiniteQuadratic`,
  `Papers.arxiv_2211_15725.ncard_isTotallyRealElem_and_isPostcriticallyFiniteQuadratic`:
  sharpness witnesses and exact 3-element count.

## Source correspondence

- Introduction, Definition 1 and arithmetic paragraph (lines 178--186, 198):
  `Papers.arxiv_2211_15725.isPostcriticallyFiniteQuadratic_isIntegral_int`,
  `Papers.arxiv_2211_15725.isPostcriticallyFiniteQuadratic_isAlgebraic_rat`,
  `Papers.arxiv_2211_15725.isPostcriticallyFiniteQuadratic_mem_algebraicClosure`,
  `isPostcriticallyFiniteQuadratic_iff_isIntegral_and_rootSet_mem_mandelbrotSet`,
  `Papers.arxiv_2211_15725.IsPostcriticallyFiniteQuadratic.of_mem_rootSet_minpoly`.
- Section 1, Proof of `\label{prop:pcf}`, real interval analysis (lines 213--218):
  `Papers.arxiv_2211_15725.isAttractingFixedPt_and_tendsto_iterate_zero_of_mem_Ioo_zero_quarter`,
  `Papers.arxiv_2211_15725.isParabolicFixedPt_and_tendsto_iterate_zero_quarter`,
  `Papers.arxiv_2211_15725.tendsto_norm_iterate_zero_atTop_of_lt_neg_two_or_quarter_lt`,
  `Papers.arxiv_2211_15725.mem_Icc_neg_two_zero_of_isPostcriticallyFiniteQuadratic_ofReal`.
- Introduction and Section 1, Proposition 1 (`\label{prop:pcf}`, lines 194--196, 212--230):
  `Papers.arxiv_2211_15725.eq_neg_two_or_neg_one_or_zero_of_isPostcriticallyFiniteQuadratic`,
  `Papers.arxiv_2211_15725.isTotallyRealElem_and_isPostcriticallyFiniteQuadratic_iff`,
  `Papers.arxiv_2211_15725.setOf_isTotallyRealElem_and_isPostcriticallyFiniteQuadratic`,
  `Papers.arxiv_2211_15725.isPostcriticallyFiniteQuadratic_and_forall_rootSet_im_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_15725

open Filter Function Polynomial Set
open scoped Topology

/-! ### Arithmetic and Galois Invariance of Postcritically Finite Parameters -/

section ArithmeticAndGaloisInvariance

/-- Every postcritically finite quadratic parameter $c \in \mathbb{C}$ is an algebraic integer
over $\mathbb{Z}$. -/
theorem isPostcriticallyFiniteQuadratic_isIntegral_int {c : ℂ}
    (hc : IsPostcriticallyFiniteQuadratic c) : IsIntegral ℤ c :=
  Complex.IsPostcriticallyFiniteQuadratic.isIntegral_int hc

/-- Every postcritically finite quadratic parameter $c \in \mathbb{C}$ is algebraic over
$\mathbb{Q}$. -/
theorem isPostcriticallyFiniteQuadratic_isAlgebraic_rat {c : ℂ}
    (hc : IsPostcriticallyFiniteQuadratic c) : IsAlgebraic ℚ c :=
  Complex.IsPostcriticallyFiniteQuadratic.isAlgebraic_rat hc

/-- Every postcritically finite quadratic parameter $c \in \mathbb{C}$ belongs to
`algebraicClosure ℚ ℂ`. -/
theorem isPostcriticallyFiniteQuadratic_mem_algebraicClosure {c : ℂ}
    (hc : IsPostcriticallyFiniteQuadratic c) : c ∈ algebraicClosure ℚ ℂ :=
  Complex.IsPostcriticallyFiniteQuadratic.mem_algebraicClosure hc

/-- Every postcritically finite quadratic parameter $c \in \mathbb{C}$ belongs to
`Complex.mandelbrotSet` (`totallyreal.tex:186`). -/
theorem isPostcriticallyFiniteQuadratic_mem_mandelbrotSet {c : ℂ}
    (hc : IsPostcriticallyFiniteQuadratic c) : c ∈ Complex.mandelbrotSet :=
  Complex.IsPostcriticallyFiniteQuadratic.mem_mandelbrotSet hc

/-- Milnor--Buff characterization: $c \in \mathbb{C}$ is postcritically finite if and only if $c$
is an algebraic integer over $\mathbb{Z}$ and every complex $\mathbb{Q}$-conjugate of $c$ lies
in `Complex.mandelbrotSet`. -/
theorem isPostcriticallyFiniteQuadratic_iff_isIntegral_and_rootSet_mem_mandelbrotSet {c : ℂ} :
    IsPostcriticallyFiniteQuadratic c ↔
      IsIntegral ℤ c ∧ ∀ c' ∈ (minpoly ℚ c).rootSet ℂ, c' ∈ Complex.mandelbrotSet :=
  Complex.isPostcriticallyFiniteQuadratic_iff_isIntegral_and_rootSet_mem_mandelbrotSet

/-- **Galois invariance of postcritically finite quadratic parameters**: if
$c \in \overline{\mathbb{Q}}$ defines a postcritically finite quadratic polynomial, then every
complex Galois conjugate $z \in \mathrm{rootSet}_{\mathbb{C}}(\mathrm{minpoly}_{\mathbb{Q}}(c))$
also defines a postcritically finite quadratic polynomial. -/
theorem IsPostcriticallyFiniteQuadratic.of_mem_rootSet_minpoly {c : algebraicClosure ℚ ℂ}
    (hc : IsPostcriticallyFiniteQuadratic (c : ℂ)) {z : ℂ}
    (hz : z ∈ (minpoly ℚ c).rootSet ℂ) : IsPostcriticallyFiniteQuadratic z := by
  obtain ⟨σ, rfl⟩ := exists_ringEquiv_complex_of_mem_rootSet c hz
  exact Complex.IsPostcriticallyFiniteQuadratic.map_ringEquiv hc σ

end ArithmeticAndGaloisInvariance

/-! ### Real Critical-Orbit Trichotomy and $[-2, 0]$ Containment -/

section RealCriticalOrbitTrichotomy

/-- For every real parameter $r \in (0, 1 / 4)$, the smaller real fixed point
$z_* = (1 - \sqrt{1 - 4 r}) / 2$ is an attracting fixed point of $q_r(z) = z^2 + r$. -/
theorem isAttractingFixedPt_quadraticMap_of_mem_Ioo_zero_quarter {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    Dynamics.IsAttractingFixedPt (Complex.quadraticMap (r : ℂ))
      (((1 - Real.sqrt (1 - 4 * r)) / 2 : ℝ) : ℂ) := by
  rcases hr with ⟨hr_pos, hr_lt⟩
  set s : ℝ := Real.sqrt (1 - 4 * r)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 - 4 * r := Real.sq_sqrt (by linarith)
  have hs_lt_one : s < 1 := by nlinarith
  have hfix_real : ((1 - s) / 2) ^ 2 + r = (1 - s) / 2 := by
    linear_combination hs_sq / 4
  refine Dynamics.isAttractingFixedPt_iff.mpr
    ⟨?_, Complex.differentiableAt_quadraticMap _ _, ?_⟩
  · change (((1 - s) / 2 : ℝ) : ℂ) ^ 2 + (r : ℂ) = (((1 - s) / 2 : ℝ) : ℂ)
    exact_mod_cast hfix_real
  · rw [Complex.deriv_quadraticMap,
      show (2 : ℂ) * (((1 - s) / 2 : ℝ) : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith

/-- For every real parameter $r \in (0, 1 / 4)$, the critical orbit $q_r^{[n]}(0)$ converges to
the attracting fixed point $(1 - \sqrt{1 - 4 r}) / 2$. -/
theorem tendsto_iterate_zero_of_mem_Ioo_zero_quarter {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    Tendsto (fun n : ℕ ↦ (Complex.quadraticMap (r : ℂ))^[n] 0) atTop
      (𝓝 (((1 - Real.sqrt (1 - 4 * r)) / 2 : ℝ) : ℂ)) := by
  have hattr := isAttractingFixedPt_quadraticMap_of_mem_Ioo_zero_quarter hr
  have hmem := Complex.zero_mem_cycleAttractingBasin_quadraticMap
    (Dynamics.isAttractingPeriodicPt_one_iff.mpr hattr)
  rwa [Dynamics.cycleAttractingBasin_one, Dynamics.mem_attractingBasin_iff] at hmem

/-- Complete critical-orbit behavior on $(0, 1 / 4)$: for $r \in (0, 1 / 4)$,
$z_* = (1 - \sqrt{1 - 4 r}) / 2$ is an attracting fixed point of $q_r$, the critical orbit
$q_r^{[n]}(0)$ converges to $z_*$, and the critical orbit is infinite (so $r$ is not
postcritically finite). -/
theorem isAttractingFixedPt_and_tendsto_iterate_zero_of_mem_Ioo_zero_quarter {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    Dynamics.IsAttractingFixedPt (Complex.quadraticMap (r : ℂ))
        (((1 - Real.sqrt (1 - 4 * r)) / 2 : ℝ) : ℂ) ∧
      Tendsto (fun n : ℕ ↦ (Complex.quadraticMap (r : ℂ))^[n] 0) atTop
        (𝓝 (((1 - Real.sqrt (1 - 4 * r)) / 2 : ℝ) : ℂ)) ∧
      (Set.range fun n : ℕ ↦ (Complex.quadraticMap (r : ℂ))^[n] 0).Infinite ∧
      ¬ IsPostcriticallyFiniteQuadratic (r : ℂ) := by
  have hnpcf : ¬ IsPostcriticallyFiniteQuadratic (r : ℂ) :=
    Complex.not_isPostcriticallyFiniteQuadratic_ofReal_of_pos hr.1
  exact ⟨isAttractingFixedPt_quadraticMap_of_mem_Ioo_zero_quarter hr,
    tendsto_iterate_zero_of_mem_Ioo_zero_quarter hr,
    isPostcriticallyFiniteQuadratic_iff.not.mp hnpcf, hnpcf⟩

/-- At the main-cardioid cusp $c = 1 / 4$, the point $z = 1 / 2$ is a parabolic fixed point of
$q_{1/4}(z) = z^2 + 1 / 4$. -/
theorem isParabolicFixedPt_quadraticMap_quarter :
    Dynamics.IsParabolicFixedPt (Complex.quadraticMap (1 / 4 : ℂ)) (1 / 2 : ℂ) := by
  refine Dynamics.isParabolicFixedPt_iff.mpr
    ⟨by change (1 / 2 : ℂ) ^ 2 + 1 / 4 = 1 / 2; norm_num,
      Complex.differentiableAt_quadraticMap _ _, 1, zero_lt_one, ?_⟩
  rw [pow_one, Complex.deriv_quadraticMap]
  norm_num

/-- At $c = 1 / 4$, the critical orbit $q_{1/4}^{[n]}(0)$ converges to the parabolic fixed point
$1 / 2$. -/
theorem tendsto_iterate_zero_quarter :
    Tendsto (fun n : ℕ ↦ (Complex.quadraticMap (1 / 4 : ℂ))^[n] 0) atTop (𝓝 (1 / 2 : ℂ)) := by
  have hmem := Complex.zero_mem_cycleAttractingBasin_quadraticMap_of_isParabolicPeriodicPt
    (Dynamics.isParabolicPeriodicPt_one_iff.mpr isParabolicFixedPt_quadraticMap_quarter)
  rwa [Dynamics.cycleAttractingBasin_one, Dynamics.mem_attractingBasin_iff] at hmem

/-- Complete critical-orbit behavior at $c = 1 / 4$: $z = 1 / 2$ is a parabolic fixed point of
$q_{1/4}$, the critical orbit $q_{1/4}^{[n]}(0)$ converges to $1 / 2$, and the critical orbit is
infinite (so $1 / 4$ is not postcritically finite). -/
theorem isParabolicFixedPt_and_tendsto_iterate_zero_quarter :
    Dynamics.IsParabolicFixedPt (Complex.quadraticMap (1 / 4 : ℂ)) (1 / 2 : ℂ) ∧
      Tendsto (fun n : ℕ ↦ (Complex.quadraticMap (1 / 4 : ℂ))^[n] 0) atTop (𝓝 (1 / 2 : ℂ)) ∧
      (Set.range fun n : ℕ ↦ (Complex.quadraticMap (1 / 4 : ℂ))^[n] 0).Infinite ∧
      ¬ IsPostcriticallyFiniteQuadratic (1 / 4 : ℂ) :=
  ⟨isParabolicFixedPt_quadraticMap_quarter, tendsto_iterate_zero_quarter,
    isPostcriticallyFiniteQuadratic_iff.not.mp
      Complex.not_isPostcriticallyFiniteQuadratic_quarter,
    Complex.not_isPostcriticallyFiniteQuadratic_quarter⟩

/-- Complete critical-orbit behavior on $(-\infty, -2) \cup (1 / 4, +\infty)$: for $r < -2$ or
$1 / 4 < r$, the critical-orbit norms $\lVert q_r^{[n]}(0) \rVert$ diverge to $+\infty$ and the
critical orbit is infinite (so $r$ is not postcritically finite). -/
theorem tendsto_norm_iterate_zero_atTop_of_lt_neg_two_or_quarter_lt {r : ℝ}
    (hr : r < -2 ∨ 1 / 4 < r) :
    Tendsto (fun n : ℕ ↦ ‖(Complex.quadraticMap (r : ℂ))^[n] 0‖) atTop atTop ∧
      (Set.range fun n : ℕ ↦ (Complex.quadraticMap (r : ℂ))^[n] 0).Infinite ∧
      ¬ IsPostcriticallyFiniteQuadratic (r : ℂ) := by
  have hnot_icc : r ∉ Set.Icc (-2 : ℝ) (1 / 4) := by
    rw [Set.mem_Icc]
    rcases hr with hlt | hgt <;> intro h <;> linarith
  have hnotM : (r : ℂ) ∉ Complex.mandelbrotSet :=
    mt Complex.ofReal_mem_mandelbrotSet_iff.mp hnot_icc
  have h0_esc : (0 : ℂ) ∈ (Complex.quadraticPoly (r : ℂ)).escapingSet :=
    Polynomial.mem_escapingSet_iff.mpr (mt Complex.mem_mandelbrotSet_iff.mpr hnotM)
  have htend : Tendsto (fun n : ℕ ↦ ‖(Complex.quadraticMap (r : ℂ))^[n] 0‖) atTop atTop := by
    rw [← Complex.eval_quadraticPoly_eq_quadraticMap (r : ℂ)]
    exact (Polynomial.mem_escapingSet_iff_tendsto_norm_atTop (by simp)).mp h0_esc
  have hnpcf : ¬ IsPostcriticallyFiniteQuadratic (r : ℂ) :=
    fun h ↦ hnotM (Complex.IsPostcriticallyFiniteQuadratic.mem_mandelbrotSet h)
  exact ⟨htend, isPostcriticallyFiniteQuadratic_iff.not.mp hnpcf, hnpcf⟩

/-- Every real postcritically finite quadratic parameter lies in $[-2, 0]$. -/
theorem mem_Icc_neg_two_zero_of_isPostcriticallyFiniteQuadratic_ofReal {r : ℝ}
    (hr : IsPostcriticallyFiniteQuadratic (r : ℂ)) : r ∈ Set.Icc (-2 : ℝ) 0 := by
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    exact (tendsto_norm_iterate_zero_atTop_of_lt_neg_two_or_quarter_lt (Or.inl hlt)).2.2 hr
  · by_contra! hpos
    rcases lt_trichotomy r (1 / 4) with hlt | rfl | hgt
    · exact (isAttractingFixedPt_and_tendsto_iterate_zero_of_mem_Ioo_zero_quarter
        ⟨hpos, hlt⟩).2.2.2 hr
    · push_cast at hr
      exact isParabolicFixedPt_and_tendsto_iterate_zero_quarter.2.2.2 hr
    · exact (tendsto_norm_iterate_zero_atTop_of_lt_neg_two_or_quarter_lt (Or.inr hgt)).2.2 hr

end RealCriticalOrbitTrichotomy

/-! ### Non-Real Postcritically Finite Witness $c = \mathrm{i}$ -/

section NonRealWitness

/-- Non-real postcritically finite witness: $c = \mathrm{i}$ has finite critical orbit
$\{0, \mathrm{i}, -1 + \mathrm{i}, -\mathrm{i}\}$ under $q_{\mathrm{i}}(z) = z^2 + \mathrm{i}$. -/
theorem isPostcriticallyFiniteQuadratic_I : IsPostcriticallyFiniteQuadratic Complex.I := by
  rw [isPostcriticallyFiniteQuadratic_iff]
  let S : Set ℂ := {0, Complex.I, -1 + Complex.I, -Complex.I}
  have horb : ∀ n : ℕ, (Complex.quadraticMap Complex.I)^[n] 0 ∈ S := fun n ↦ by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h | h
      · rw [h, Complex.quadraticMap_zero_right]; exact Or.inr (Or.inl rfl)
      · rw [h]
        exact Or.inr (Or.inr (Or.inl (by rw [Complex.quadraticMap_def, Complex.I_sq, add_comm])))
      · rw [h]
        refine Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.mpr ?_)))
        rw [Complex.quadraticMap_def]
        linear_combination Complex.I_sq
      · rw [h]
        exact Or.inr (Or.inr (Or.inl
          (by rw [Complex.quadraticMap_def, neg_sq, Complex.I_sq, add_comm])))
  refine S.toFinite.subset ?_
  rintro _ ⟨n, rfl⟩
  exact horb n

end NonRealWitness

/-! ### Noytaptim--Petsche Classification of Totally Real Postcritically Finite Parameters -/

section TotallyRealPCFClassification

/-- **Noytaptim--Petsche classification (forward direction)**: every totally real parameter
$c \in \overline{\mathbb{Q}}$ for which $z \mapsto z^2 + c$ is postcritically finite is equal to
$-2$, $-1$, or $0$. -/
theorem eq_neg_two_or_neg_one_or_zero_of_isPostcriticallyFiniteQuadratic
    {c : algebraicClosure ℚ ℂ} (htr : IsTotallyRealElem c)
    (hpcf : IsPostcriticallyFiniteQuadratic (c : ℂ)) :
    c = -2 ∨ c = -1 ∨ c = 0 := by
  refine eq_of_isTotallyRealElem_and_isIntegral_and_rootSet_mem_Icc_neg_two_zero htr
    (isPostcriticallyFiniteQuadratic_isIntegral_int hpcf) fun z hz ↦ ?_
  obtain ⟨r, rfl⟩ := isTotallyRealElem_iff.mp htr z hz
  exact ⟨r, mem_Icc_neg_two_zero_of_isPostcriticallyFiniteQuadratic_ofReal
    (hpcf.of_mem_rootSet_minpoly hz), rfl⟩

/-- **Noytaptim--Petsche theorem**: an algebraic number $c \in \overline{\mathbb{Q}}$ is totally
real and defines a postcritically finite quadratic polynomial $z \mapsto z^2 + c$ if and only if
$c \in \{-2, -1, 0\}$. -/
theorem isTotallyRealElem_and_isPostcriticallyFiniteQuadratic_iff
    (c : algebraicClosure ℚ ℂ) :
    IsTotallyRealElem c ∧ IsPostcriticallyFiniteQuadratic (c : ℂ) ↔
      c = -2 ∨ c = -1 ∨ c = 0 := by
  constructor
  · rintro ⟨htr, hpcf⟩
    exact eq_neg_two_or_neg_one_or_zero_of_isPostcriticallyFiniteQuadratic htr hpcf
  · rintro (rfl | rfl | rfl)
    · refine ⟨isTotallyRealElem_neg_two, ?_⟩
      push_cast
      exact Complex.isPostcriticallyFiniteQuadratic_neg_two
    · refine ⟨isTotallyRealElem_neg_one, ?_⟩
      push_cast
      exact Complex.isPostcriticallyFiniteQuadratic_neg_one
    · refine ⟨isTotallyRealElem_zero, ?_⟩
      push_cast
      exact Complex.isPostcriticallyFiniteQuadratic_zero

/-- The set of totally real postcritically finite quadratic parameters in `algebraicClosure ℚ ℂ`
equals $\{-2, -1, 0\}$. -/
theorem setOf_isTotallyRealElem_and_isPostcriticallyFiniteQuadratic :
    {c : algebraicClosure ℚ ℂ |
      IsTotallyRealElem c ∧ IsPostcriticallyFiniteQuadratic (c : ℂ)} =
      {-2, -1, 0} := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    isTotallyRealElem_and_isPostcriticallyFiniteQuadratic_iff]

/-- Pairwise distinctness of the three totally real postcritically finite parameters
$-2, -1, 0 \in \overline{\mathbb{Q}}$. -/
theorem pairwise_ne_totallyReal_postcriticallyFiniteQuadratic :
    (-2 : algebraicClosure ℚ ℂ) ≠ -1 ∧
      (-2 : algebraicClosure ℚ ℂ) ≠ 0 ∧
      (-1 : algebraicClosure ℚ ℂ) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Exact cardinality $3$ of the finite set $\{-2, -1, 0\} \subseteq \overline{\mathbb{Q}}$. -/
theorem card_finset_totallyReal_postcriticallyFiniteQuadratic :
    ({-2, -1, 0} : Finset (algebraicClosure ℚ ℂ)).card = 3 := by
  obtain ⟨h21, h20, h10⟩ := pairwise_ne_totallyReal_postcriticallyFiniteQuadratic
  rw [Finset.card_insert_of_notMem (by simp [h21, h20]),
    Finset.card_insert_of_notMem (by simp [h10]), Finset.card_singleton]

/-- There are exactly $3$ totally real postcritically finite quadratic parameters in
`algebraicClosure ℚ ℂ`. -/
theorem ncard_isTotallyRealElem_and_isPostcriticallyFiniteQuadratic :
    {c : algebraicClosure ℚ ℂ |
      IsTotallyRealElem c ∧ IsPostcriticallyFiniteQuadratic (c : ℂ)}.ncard = 3 := by
  rw [setOf_isTotallyRealElem_and_isPostcriticallyFiniteQuadratic,
    show ({-2, -1, 0} : Set (algebraicClosure ℚ ℂ)) =
      (({-2, -1, 0} : Finset (algebraicClosure ℚ ℂ)) : Set (algebraicClosure ℚ ℂ)) by simp,
    Set.ncard_coe_finset, card_finset_totallyReal_postcriticallyFiniteQuadratic]

/-- Sharpness of total reality: $\mathrm{i} \in \overline{\mathbb{Q}}$ is postcritically finite
under $z \mapsto z^2 + \mathrm{i}$ yet not totally real (and $\mathrm{i} \notin \{-2, -1, 0\}$). -/
theorem isPostcriticallyFiniteQuadratic_I_and_not_isTotallyRealElem :
    IsPostcriticallyFiniteQuadratic
        (⟨Complex.I, I_mem_algebraicClosure⟩ : algebraicClosure ℚ ℂ).val ∧
      ¬ IsTotallyRealElem ⟨Complex.I, I_mem_algebraicClosure⟩ :=
  ⟨isPostcriticallyFiniteQuadratic_I, not_isTotallyRealElem_I⟩

/-- Sharpness of postcritical finiteness inside the real Mandelbrot slice:
$1 / 4 \in \overline{\mathbb{Q}}$ is totally real and belongs to `Complex.mandelbrotSet`, yet is
not postcritically finite. -/
theorem isTotallyRealElem_quarter_and_mem_mandelbrotSet_and_not_pcf :
    IsTotallyRealElem (1 / 4 : algebraicClosure ℚ ℂ) ∧
      ((1 / 4 : algebraicClosure ℚ ℂ) : ℂ) ∈ Complex.mandelbrotSet ∧
      ¬ IsPostcriticallyFiniteQuadratic ((1 / 4 : algebraicClosure ℚ ℂ) : ℂ) := by
  refine ⟨isTotallyRealElem_one_div_four, ?_, ?_⟩ <;> push_cast
  · exact Complex.quarter_mem_mandelbrotSet
  · exact Complex.not_isPostcriticallyFiniteQuadratic_quarter

/-- Ambient complex formulation of the Noytaptim--Petsche classification: a parameter
$c \in \mathbb{C}$ is postcritically finite with all complex $\mathbb{Q}$-conjugates having zero
imaginary part if and only if $c \in \{-2, -1, 0\}$. -/
theorem isPostcriticallyFiniteQuadratic_and_forall_rootSet_im_eq_zero_iff {c : ℂ} :
    IsPostcriticallyFiniteQuadratic c ∧ (∀ z ∈ (minpoly ℚ c).rootSet ℂ, z.im = 0) ↔
      c = -2 ∨ c = -1 ∨ c = 0 := by
  constructor
  · rintro ⟨hpcf, him⟩
    let c_alg : algebraicClosure ℚ ℂ :=
      ⟨c, isPostcriticallyFiniteQuadratic_mem_algebraicClosure hpcf⟩
    have htr : IsTotallyRealElem c_alg :=
      (isTotallyRealElem_iff_forall_mem_rootSet_im_eq_zero c_alg).mpr him
    rcases eq_neg_two_or_neg_one_or_zero_of_isPostcriticallyFiniteQuadratic htr hpcf
      with h2 | h1 | h0
    · left
      have hc2 := congrArg ((↑) : algebraicClosure ℚ ℂ → ℂ) h2
      push_cast at hc2
      exact hc2
    · right; left; simpa [c_alg] using congrArg ((↑) : algebraicClosure ℚ ℂ → ℂ) h1
    · right; right; simpa [c_alg] using congrArg ((↑) : algebraicClosure ℚ ℂ → ℂ) h0
  · rintro (rfl | rfl | rfl)
    · refine ⟨Complex.isPostcriticallyFiniteQuadratic_neg_two, ?_⟩
      have h := (isTotallyRealElem_iff_forall_mem_rootSet_im_eq_zero
        (-2 : algebraicClosure ℚ ℂ)).mp isTotallyRealElem_neg_two
      push_cast at h
      exact h
    · refine ⟨Complex.isPostcriticallyFiniteQuadratic_neg_one, ?_⟩
      have h := (isTotallyRealElem_iff_forall_mem_rootSet_im_eq_zero
        (-1 : algebraicClosure ℚ ℂ)).mp isTotallyRealElem_neg_one
      push_cast at h
      exact h
    · refine ⟨Complex.isPostcriticallyFiniteQuadratic_zero, ?_⟩
      have h := (isTotallyRealElem_iff_forall_mem_rootSet_im_eq_zero
        (0 : algebraicClosure ℚ ℂ)).mp isTotallyRealElem_zero
      push_cast at h
      exact h

end TotallyRealPCFClassification

end Papers.arxiv_2211_15725
