module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hillel Sanhedrai, Shlomo Havlin, "External
   field and critical exponents in controlling dynamics on complex networks", arXiv:2208.03187
   (v1), https://arxiv.org/abs/2208.03187, DOI: https://doi.org/10.1088/1367-2630/acb45a.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03187.EpidemicAndRegulatory

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications: BLSS Opinion Dynamics and Table 1 Universality Summary

This module instantiates `IsContinuousControlSystem` for the Baumann–Lorenz–Spreen–Schweitzer
(BLSS) opinion dynamics model (`ArticleExternal.tex` §6.3, Eq. ), proves the
non-coincidence of its universality class with any Michaelis–Menten regulatory model (`§4`), and
collects all three models' critical exponents into a unified verification of Table 1.

## Main declarations

* `Papers.arxiv_2208_03187.blssM₀`, `blssM₁`, `blssM₂`: BLSS dynamic functions
  $M_0(x) = -x$, $M_1(x) = 1$, $M_2(x) = \tanh x$.
* `Papers.arxiv_2208_03187.blss_isContinuousControlSystem`, `blss_critical_exponents`:
  verification of $\mathcal{S}_c = 1$ and Table 1 exponents
  $(\beta, \delta, \gamma, \varphi, \phi, \theta) = (1/2, 3, 1, 1/2, 1, 2/3)$.
* `Papers.arxiv_2208_03187.blss_distinct_from_mm_universality_class`: proof that no parameter $a$
  equalizes the Michaelis–Menten exponents $(\beta, \delta)$ to those of BLSS opinion dynamics.
* `Papers.arxiv_2208_03187.table1_critical_exponents`: combined Table 1
  verification across SIS epidemic, Michaelis–Menten regulatory, and BLSS opinion dynamics.

## Source correspondence

* `ArticleExternal.tex` (`arXiv:2208.03187v1`), Section 4 (universality comparison), Section 6
  ("Applications", ), Subsection 6.3 ("Opinion", ), and
  Table 1.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2208_03187

open Asymptotics Filter Topology

public section

section HyperbolicTaylorBounds

private lemma real_exp_taylor4_bound {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)| ≤ |x| ^ 4 / 12 := by
  have hnorm : ‖(x : ℂ)‖ / ((4 : ℕ).succ : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hcb := Complex.exp_bound' (x := (x : ℂ)) (n := 4) hnorm
  have hsum :
      (∑ m ∈ Finset.range 4, (x : ℂ) ^ m / (m.factorial : ℂ)) =
        ((1 + x + x ^ 2 / 2 + x ^ 3 / 6 : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]
  rw [hsum, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs] at hcb
  linarith

private lemma sinh_taylor3_bound {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sinh x - (x + x ^ 3 / 6)| ≤ |x| ^ 4 / 12 := by
  have hp := real_exp_taylor4_bound hx
  have hm := real_exp_taylor4_bound (by rwa [abs_neg] : |-x| ≤ 1)
  rw [abs_neg] at hm
  have hid :
      Real.sinh x - (x + x ^ 3 / 6) =
        ((Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) -
          (Real.exp (-x) - (1 + -x + (-x) ^ 2 / 2 + (-x) ^ 3 / 6))) / 2 := by
    rw [Real.sinh_eq]
    ring
  rw [hid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_sub (Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6))
    (Real.exp (-x) - (1 + -x + (-x) ^ 2 / 2 + (-x) ^ 3 / 6))
  linarith

private lemma cosh_taylor2_bound {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cosh x - (1 + x ^ 2 / 2)| ≤ |x| ^ 4 / 12 := by
  have hp := real_exp_taylor4_bound hx
  have hm := real_exp_taylor4_bound (by rwa [abs_neg] : |-x| ≤ 1)
  rw [abs_neg] at hm
  have hid :
      Real.cosh x - (1 + x ^ 2 / 2) =
        ((Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) +
          (Real.exp (-x) - (1 + -x + (-x) ^ 2 / 2 + (-x) ^ 3 / 6))) / 2 := by
    rw [Real.cosh_eq]
    ring
  rw [hid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_add_le (Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6))
    (Real.exp (-x) - (1 + -x + (-x) ^ 2 / 2 + (-x) ^ 3 / 6))
  linarith

private lemma tanh_taylor3_bound {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |Real.tanh x - (x - x ^ 3 / 3)| ≤ x ^ 4 := by
  have habs : |x| ≤ 1 := by rwa [abs_of_pos hx0]
  have hs := sinh_taylor3_bound habs
  have hc := cosh_taylor2_bound habs
  rw [abs_of_pos hx0] at hs hc
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hx3 : x ^ 3 ≤ x ^ 2 := by nlinarith
  have hx4 : x ^ 4 ≤ x ^ 3 := by nlinarith
  have hx5 : x ^ 5 ≤ x ^ 4 := by nlinarith
  have hx7 : x ^ 7 ≤ x ^ 4 := by nlinarith
  have hc_abs : |Real.cosh x - 1| ≤ x ^ 2 := by
    have htri := abs_sub_le (Real.cosh x) (1 + x ^ 2 / 2) 1
    have h1 : |1 + x ^ 2 / 2 - 1| = x ^ 2 / 2 := by
      rw [add_sub_cancel_left]
      exact abs_of_nonneg (by positivity)
    linarith [pow_nonneg hx0.le 4]
  have hid :
      Real.sinh x - (x - x ^ 3 / 3) * Real.cosh x =
        (Real.sinh x - (x + x ^ 3 / 6)) -
          x * (Real.cosh x - (1 + x ^ 2 / 2)) +
          (x ^ 3 / 3) * (Real.cosh x - 1) := by ring
  have hnum : |Real.sinh x - (x - x ^ 3 / 3) * Real.cosh x| ≤ x ^ 4 := by
    rw [hid]
    have ht1 := abs_add_le
      ((Real.sinh x - (x + x ^ 3 / 6)) - x * (Real.cosh x - (1 + x ^ 2 / 2)))
      ((x ^ 3 / 3) * (Real.cosh x - 1))
    have ht2 := abs_sub (Real.sinh x - (x + x ^ 3 / 6)) (x * (Real.cosh x - (1 + x ^ 2 / 2)))
    rw [abs_mul, abs_of_pos hx0] at ht2
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 3 / 3)] at ht1
    nlinarith [pow_pos hx0 3]
  have hcosh1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have hcosh_pos : 0 < Real.cosh x := lt_of_lt_of_le zero_lt_one hcosh1
  have hquot :
      Real.tanh x - (x - x ^ 3 / 3) =
        (Real.sinh x - (x - x ^ 3 / 3) * Real.cosh x) / Real.cosh x := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh_pos.ne']
  rw [hquot, abs_div, abs_of_pos hcosh_pos]
  exact le_trans (div_le_self (abs_nonneg _) hcosh1) hnum

private lemma tanh_taylor3 :
    (fun x : ℝ ↦ Real.tanh x - (x - x ^ 3 / 3)) =o[𝓝[>] 0] (fun x : ℝ ↦ x ^ 3) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hc)] with x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := le_trans hx.2.le (min_le_left _ _)
  have hxc : x ≤ c := le_trans hx.2.le (min_le_right _ _)
  have hb := tanh_taylor3_bound hx0 hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hx0 3)]
  calc
    |Real.tanh x - (x - x ^ 3 / 3)| ≤ x ^ 4 := hb
    _ = x * x ^ 3 := by ring
    _ ≤ c * x ^ 3 := mul_le_mul_of_nonneg_right hxc (pow_nonneg hx0.le 3)

private lemma sech_sq_taylor2_bound {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |1 / Real.cosh x ^ 2 - (1 - x ^ 2)| ≤ 3 * x ^ 4 := by
  have habs : |x| ≤ 1 := by rwa [abs_of_pos hx0]
  have hc := cosh_taylor2_bound habs
  rw [abs_of_pos hx0] at hc
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hx4 : x ^ 4 ≤ x ^ 2 := by nlinarith
  have hc_abs : |Real.cosh x - 1| ≤ x ^ 2 := by
    have htri := abs_sub_le (Real.cosh x) (1 + x ^ 2 / 2) 1
    have h1 : |1 + x ^ 2 / 2 - 1| = x ^ 2 / 2 := by
      rw [add_sub_cancel_left]
      exact abs_of_nonneg (by positivity)
    linarith [pow_nonneg hx0.le 4]
  have hc_add : |Real.cosh x + (1 + x ^ 2 / 2)| ≤ 4 := by
    have htri := abs_add_le (Real.cosh x - (1 + x ^ 2 / 2)) (2 + x ^ 2)
    have h1 : |2 + x ^ 2| = 2 + x ^ 2 := abs_of_nonneg (by positivity)
    have heq : Real.cosh x + (1 + x ^ 2 / 2) =
        (Real.cosh x - (1 + x ^ 2 / 2)) + (2 + x ^ 2) := by ring
    rw [heq]
    linarith
  have hc2 : |Real.cosh x ^ 2 - (1 + x ^ 2)| ≤ x ^ 4 := by
    have hid :
        Real.cosh x ^ 2 - (1 + x ^ 2) =
          (Real.cosh x - (1 + x ^ 2 / 2)) * (Real.cosh x + (1 + x ^ 2 / 2)) + x ^ 4 / 4 := by
      ring
    rw [hid]
    have htri := abs_add_le
      ((Real.cosh x - (1 + x ^ 2 / 2)) * (Real.cosh x + (1 + x ^ 2 / 2))) (x ^ 4 / 4)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 4 / 4)] at htri
    nlinarith [abs_nonneg (Real.cosh x - (1 + x ^ 2 / 2)),
      abs_nonneg (Real.cosh x + (1 + x ^ 2 / 2))]
  have hc2_1 : |Real.cosh x ^ 2 - 1| ≤ 2 * x ^ 2 := by
    have htri := abs_sub_le (Real.cosh x ^ 2) (1 + x ^ 2) 1
    have h1 : |1 + x ^ 2 - 1| = x ^ 2 := by
      rw [add_sub_cancel_left]
      exact abs_of_nonneg (sq_nonneg x)
    linarith
  have hnum : |1 - (1 - x ^ 2) * Real.cosh x ^ 2| ≤ 3 * x ^ 4 := by
    have hid :
        1 - (1 - x ^ 2) * Real.cosh x ^ 2 =
          -(Real.cosh x ^ 2 - (1 + x ^ 2)) + x ^ 2 * (Real.cosh x ^ 2 - 1) := by ring
    rw [hid]
    have htri := abs_add_le (-(Real.cosh x ^ 2 - (1 + x ^ 2))) (x ^ 2 * (Real.cosh x ^ 2 - 1))
    rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg x)] at htri
    nlinarith [sq_nonneg x]
  have hcosh1 : 1 ≤ Real.cosh x ^ 2 := by nlinarith [Real.one_le_cosh x]
  have hcosh_pos : 0 < Real.cosh x ^ 2 := lt_of_lt_of_le zero_lt_one hcosh1
  have hquot :
      1 / Real.cosh x ^ 2 - (1 - x ^ 2) =
        (1 - (1 - x ^ 2) * Real.cosh x ^ 2) / Real.cosh x ^ 2 := by
    field_simp [hcosh_pos.ne']
  rw [hquot, abs_div, abs_of_pos hcosh_pos]
  exact le_trans (div_le_self (abs_nonneg _) hcosh1) hnum

private lemma sech_sq_taylor2 :
    (fun x : ℝ ↦ (1 / Real.cosh x ^ 2) - (1 - x ^ 2)) =o[𝓝[>] 0] (fun x : ℝ ↦ x ^ 2) := by
  rw [isLittleO_iff]
  intro c hc
  have hpos : 0 < min 1 (Real.sqrt (c / 3)) :=
    lt_min zero_lt_one (Real.sqrt_pos.mpr (by linarith))
  filter_upwards [Ioo_mem_nhdsGT hpos] with x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := le_trans hx.2.le (min_le_left _ _)
  have hxsq : x ^ 2 ≤ c / 3 := by
    have hle : x ≤ Real.sqrt (c / 3) := le_trans hx.2.le (min_le_right _ _)
    have hsq := mul_self_le_mul_self hx0.le hle
    rw [Real.mul_self_sqrt (by linarith), ← sq] at hsq
    exact hsq
  have hb := sech_sq_taylor2_bound hx0 hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hx0 2)]
  calc
    |1 / Real.cosh x ^ 2 - (1 - x ^ 2)| ≤ 3 * x ^ 4 := hb
    _ = (3 * x ^ 2) * x ^ 2 := by ring
    _ ≤ c * x ^ 2 := by nlinarith [pow_pos hx0 2]

private lemma hasDerivAt_real_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hq := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hne
  refine hq.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ Real.tanh_eq_sinh_div_cosh y)
    |>.congr_deriv ?_
  have hid : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  field_simp [hne]
  linarith

end HyperbolicTaylorBounds

section BLSSOpinionModel

/-- Self-dynamics function $M_0(x) = -x$ for the normalized BLSS opinion model.
-/
noncomputable def blssM₀ (x : ℝ) : ℝ := -x

/-- Target factor $M_1(x) = 1$ for the BLSS opinion model. -/
noncomputable def blssM₁ (_x : ℝ) : ℝ := 1

/-- Social-influence saturation factor $M_2(x) = \tanh x$ for the normalized BLSS opinion model. -/
noncomputable def blssM₂ (x : ℝ) : ℝ := Real.tanh x

lemma blssM₀_def (x : ℝ) : blssM₀ x = -x := by unfold blssM₀; rfl

lemma blssM₁_def (x : ℝ) : blssM₁ x = 1 := by unfold blssM₁; rfl

lemma blssM₂_def (x : ℝ) : blssM₂ x = Real.tanh x := by unfold blssM₂; rfl

/-- On a finite graph $G$, the normalized BLSS ODE right-hand side
$-x_i + \omega \sum_j A_{ij} \tanh x_j$ coincides with
`barzelBarabasiRhs G blssM₀ blssM₁ blssM₂`. -/
theorem blss_barzelBarabasi_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : ℝ) (x : V → ℝ) (i : V) :
    barzelBarabasiRhs G blssM₀ blssM₁ blssM₂ ω x i =
      -x i + ω * ∑ j ∈ G.neighborFinset i, Real.tanh (x j) := by
  simp [barzelBarabasiRhs_def, blssM₀_def, blssM₁_def, blssM₂_def]

private lemma blss_hahn_expansions :
    HasHahnLeadingTerms blssM₀ (-1) 1 0 4 ∧
      HasHahnLeadingTerms (fun x ↦ blssM₁ x * blssM₂ x) 1 1 (-1 / 3) 3 ∧
      HasHahnLeadingTerms blssM₁ 1 0 0 1 ∧
      HasDerivHahnLeadingTerms blssM₀ (-1) 1 0 4 ∧
      HasDerivHahnLeadingTerms (fun x ↦ blssM₁ x * blssM₂ x) 1 1 (-1 / 3) 3 ∧
      HasDerivHahnLeadingTerms blssM₁ 1 0 0 1 := by
  have hM₀ : HasHahnLeadingTerms blssM₀ (-1) 1 0 4 := by
    rw [hasHahnLeadingTerms_def]
    refine ⟨zero_le_one, by norm_num, by norm_num, ?_⟩
    have hzero : (fun x ↦ blssM₀ x - (-1 * x ^ (1 : ℝ) + 0 * x ^ (4 : ℝ))) =ᶠ[𝓝[>] 0]
        (fun _ ↦ 0) := by
      filter_upwards [self_mem_nhdsWithin] with x _
      rw [blssM₀_def, Real.rpow_one]
      ring
    exact hzero.trans_isLittleO (isLittleO_zero _ _)
  have hQ : HasHahnLeadingTerms (fun x ↦ blssM₁ x * blssM₂ x) 1 1 (-1 / 3) 3 := by
    rw [hasHahnLeadingTerms_def]
    refine ⟨zero_le_one, by norm_num, one_ne_zero, ?_⟩
    refine tanh_taylor3.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x _
      rw [blssM₁_def, blssM₂_def, Real.rpow_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      ring
    · filter_upwards [self_mem_nhdsWithin] with x _
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hM₁ : HasHahnLeadingTerms blssM₁ 1 0 0 1 := by
    rw [hasHahnLeadingTerms_def]
    refine ⟨le_rfl, zero_lt_one, one_ne_zero, ?_⟩
    have hzero : (fun x ↦ blssM₁ x - (1 * x ^ (0 : ℝ) + 0 * x ^ (1 : ℝ))) =ᶠ[𝓝[>] 0]
        (fun _ ↦ 0) := by
      filter_upwards [self_mem_nhdsWithin] with x _
      rw [blssM₁_def, Real.rpow_zero]
      ring
    exact hzero.trans_isLittleO (isLittleO_zero _ _)
  have hdM₀ : HasDerivHahnLeadingTerms blssM₀ (-1) 1 0 4 := by
    rw [hasDerivHahnLeadingTerms_def]
    have hd : ∀ x : ℝ, HasDerivAt blssM₀ (-1) x := by
      intro x
      exact ((hasDerivAt_id x).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (blssM₀_def y).symm)
    refine ⟨Eventually.of_forall fun x ↦ by rw [(hd x).deriv]; exact hd x, ?_⟩
    have hzero :
        (fun x ↦ deriv blssM₀ x -
          (-1 * 1 * x ^ ((1 : ℝ) - 1) + 0 * 4 * x ^ ((4 : ℝ) - 1))) =ᶠ[𝓝[>] 0]
          (fun _ ↦ 0) := by
      filter_upwards [self_mem_nhdsWithin] with x _
      rw [(hd x).deriv, sub_self, Real.rpow_zero]
      ring
    exact hzero.trans_isLittleO (isLittleO_zero _ _)
  have hdQ : HasDerivHahnLeadingTerms (fun x ↦ blssM₁ x * blssM₂ x) 1 1 (-1 / 3) 3 := by
    rw [hasDerivHahnLeadingTerms_def]
    have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ blssM₁ y * blssM₂ y) (1 / Real.cosh x ^ 2) x := by
      intro x
      refine (hasDerivAt_real_tanh x).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      simp [blssM₁_def, blssM₂_def]
    refine ⟨Eventually.of_forall fun x ↦ by rw [(hd x).deriv]; exact hd x, ?_⟩
    refine sech_sq_taylor2.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x _
      rw [(hd x).deriv, sub_self, Real.rpow_zero, show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      ring
    · filter_upwards [self_mem_nhdsWithin] with x _
      rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hdM₁ : HasDerivHahnLeadingTerms blssM₁ 1 0 0 1 := by
    rw [hasDerivHahnLeadingTerms_def]
    have hd : ∀ x : ℝ, HasDerivAt blssM₁ 0 x := by
      intro x
      exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (blssM₁_def y).symm)
    refine ⟨Eventually.of_forall fun x ↦ by rw [(hd x).deriv]; exact hd x, ?_⟩
    have hzero :
        (fun x ↦ deriv blssM₁ x -
          (1 * 0 * x ^ ((0 : ℝ) - 1) + 0 * 1 * x ^ ((1 : ℝ) - 1))) =ᶠ[𝓝[>] 0]
          (fun _ ↦ 0) := by
      filter_upwards with x
      rw [(hd x).deriv]
      ring
    exact hzero.trans_isLittleO (isLittleO_zero _ _)
  exact ⟨hM₀, hQ, hM₁, hdM₀, hdQ, hdM₁⟩

/-- The normalized BLSS opinion dynamics model (`ArticleExternal.tex` §6.3, Eq. )
satisfies `IsContinuousControlSystem` for every positive forcing level $\Delta > 0$, with
$(\Gamma_0, \Pi_0, \Lambda_0) = (1, 1, 0)$ and $m = \Pi_1 = 3$. -/
theorem blss_isContinuousControlSystem {Δ : ℝ} (hΔ : 0 < Δ) :
    IsContinuousControlSystem blssM₀ blssM₁ blssM₂ Δ (-1) 1 0 4 1 (-1 / 3) 3 1 0 0 1 := by
  obtain ⟨hM₀, hQ, hM₁, hdM₀, hdQ, hdM₁⟩ := blss_hahn_expansions
  have hcomb : 0 < combinedLeadCoeff ((0 : ℝ) / -1) 4 (-(-1 / 3 : ℝ) / 1) 3 := by
    rw [combinedLeadCoeff_of_gt (by norm_num : (3 : ℝ) < 4)]
    norm_num
  rw [isContinuousControlSystem_def]
  refine ⟨hM₀, hQ, hM₁, hdM₀, hdQ, hdM₁, zero_lt_one, by norm_num, one_pos, ?_, hcomb⟩
  rw [blssM₂_def, one_mul, Real.tanh_eq_sinh_div_cosh]
  have hsinh : 0 < Real.sinh Δ := by
    rw [Real.sinh_eq]
    have hexp : Real.exp (-Δ) < Real.exp Δ := Real.exp_lt_exp.mpr (by linarith)
    linarith
  exact div_pos hsinh (Real.cosh_pos Δ)

/-- Critical threshold and all six Table 1 exponents for the BLSS opinion dynamics model
(`ArticleExternal.tex` §6.3 & Table 1): $\mathcal{S}_c = 1$, $\beta = 1/2$, $\delta = 3$,
$\gamma = 1$, $\varphi = 1/2$, $\phi = 1$, and $\theta = 2/3$. -/
theorem blss_critical_exponents :
    criticalConnectivity (-1) 1 = 1 ∧
      secondOrderExponent 4 3 = 3 ∧
      betaExp 1 4 3 = 1 / 2 ∧
      deltaExp 4 3 0 = 3 ∧
      gammaExp 1 4 3 0 = 1 ∧
      varphiExp 4 3 = 1 / 2 ∧
      phiExp 1 4 3 = 1 ∧
      thetaExp 4 3 0 = 2 / 3 := by
  rw [criticalConnectivity_def, betaExp_def, deltaExp_def, gammaExp_def,
    varphiExp_def, phiExp_def, thetaExp_def, secondOrderExponent_def]
  norm_num

/-- Non-coincidence of the BLSS opinion universality class with any Michaelis–Menten regulatory
model (`ArticleExternal.tex` §4): for every parameter $a \in \mathbb{R}$, no Michaelis–Menten model
simultaneously matches $\beta = 1/2$ and $\delta = 3$. -/
theorem blss_distinct_from_mm_universality_class (a : ℝ) :
    ¬ (betaExp a (3 * a) (2 * a) = betaExp 1 4 3 ∧
        deltaExp (3 * a) (2 * a) 0 = deltaExp 4 3 0) := by
  rintro ⟨hbeta, hdelta⟩
  have h1 : betaExp 1 4 3 = 1 / 2 := blss_critical_exponents.2.2.1
  have h2 : deltaExp 4 3 0 = 3 := blss_critical_exponents.2.2.2.1
  rw [h1] at hbeta
  rw [h2] at hdelta
  rcases le_or_gt a 0 with ha | ha
  · have hda : deltaExp (3 * a) (2 * a) 0 = 3 * a := by
      rw [deltaExp_def, secondOrderExponent_def, min_eq_left (by linarith)]
      ring
    linarith
  · have hda : deltaExp (3 * a) (2 * a) 0 = 2 * a := by
      rw [deltaExp_def, secondOrderExponent_def, min_eq_right (by linarith)]
      ring
    have hba : betaExp a (3 * a) (2 * a) = 1 / a :=
      (mm_critical_exponents ha (by linarith)).2.2.1
    rw [hda] at hdelta
    rw [hba] at hbeta
    have ha_val : a = 3 / 2 := by linarith
    rw [ha_val] at hbeta
    norm_num at hbeta

/-- Combined verification of all eighteen critical exponents in Table 1 (`ArticleExternal.tex`
) across SIS epidemic dynamics, Michaelis–Menten regulatory dynamics ($a > 0$,
$2a \neq 1$), and BLSS opinion dynamics. -/
theorem table1_critical_exponents {a : ℝ} (ha : 0 < a) (ha_half : 2 * a - 1 ≠ 0) :
    (betaExp 1 3 2 = 1 ∧ deltaExp 3 2 0 = 2 ∧ gammaExp 1 3 2 0 = 1 ∧
        varphiExp 3 2 = 1 ∧ phiExp 1 3 2 = 1 ∧ thetaExp 3 2 0 = 1 / 2) ∧
      (betaExp a (3 * a) (2 * a) = 1 / a ∧ deltaExp (3 * a) (2 * a) 0 = 2 * a ∧
        gammaExp a (3 * a) (2 * a) 0 = 2 - 1 / a ∧
        varphiExp (3 * a) (2 * a) = 1 / (2 * a - 1) ∧
        phiExp a (3 * a) (2 * a) = 2 - 1 / a ∧
        thetaExp (3 * a) (2 * a) 0 = 1 - 1 / (2 * a)) ∧
      (betaExp 1 4 3 = 1 / 2 ∧ deltaExp 4 3 0 = 3 ∧ gammaExp 1 4 3 0 = 1 ∧
        varphiExp 4 3 = 1 / 2 ∧ phiExp 1 4 3 = 1 ∧ thetaExp 4 3 0 = 2 / 3) := by
  obtain ⟨_, _, h1, h2, h3, h4, h5, h6⟩ := sis_critical_exponents
  obtain ⟨_, _, g1, g2, g3, g4, g5, g6⟩ := mm_critical_exponents ha ha_half
  obtain ⟨_, _, k1, k2, k3, k4, k5, k6⟩ := blss_critical_exponents
  exact ⟨⟨h1, h2, h3, h4, h5, h6⟩, ⟨g1, g2, g3, g4, g5, g6⟩, ⟨k1, k2, k3, k4, k5, k6⟩⟩

end BLSSOpinionModel

end

end Papers.arxiv_2208_03187
