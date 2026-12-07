module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Thiparat Chotibut,
   Fryderyk Falniowski, Michal Misiurewicz, Georgios Piliouras, "Unpredictable dynamics in
   congestion games: memory loss can prevent chaos", arXiv:2201.10992 (v2),
   https://arxiv.org/abs/2201.10992. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.Schwarzian
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The Conjugate EWA Map on $\mathbb{R}$, Negative Schwarzian, and Critical-Point Asymptotics

This module formalizes the conjugate map
$F_{a,b,\sigma}(y) = (1 - \sigma) y + \frac{1}{\exp(a y) + 1} - b$ on $\mathbb{R}$ for the
two-resource Experience-Weighted Attraction (EWA) congestion game dynamics from
`arXiv:2201.10992v2`:

1. **Map, continuity, and reflection symmetry**: `ewaConjugateMap`, continuity on $\mathbb{R}$,
   and reflection symmetry $F_{a, 1 - b, \sigma}(-y) = -F_{a, b, \sigma}(y)$ and its iterates.
2. **Derivatives and negative Schwarzian derivative**: explicit formulas up to order $3$ and proof
   that $F_{a, b, \sigma}$ has negative Schwarzian derivative on $\mathbb{R}$ for
   $a > 4(1 - \sigma)$.
3. **Critical points, trimodal lap monotonicity, and large-$a$ asymptotics**: critical points
   $c_- < 0 < c_+$, strict monotonicity on $(-\infty, c_-]$ and $[c_+, \infty)$, strict
   antitonicity on $[c_-, c_+]$, and limits $c_\pm \to 0$, $F_{a,b,\sigma}(c_-) \to 1 - b$, and
   $F_{a,b,\sigma}(c_+) \to -b$ as $a \to \infty$.

## Main declarations

- `Papers.arxiv_2201_10992.ewaConjugateMap`,
  `Papers.arxiv_2201_10992.ewaConjugateMap_apply`,
  `Papers.arxiv_2201_10992.continuous_ewaConjugateMap`,
  `Papers.arxiv_2201_10992.ewaConjugateMap_one_sub_neg`,
  `Papers.arxiv_2201_10992.iterate_ewaConjugateMap_one_sub_neg`.
- `Papers.arxiv_2201_10992.hasDerivAt_ewaConjugateMap`,
  `Papers.arxiv_2201_10992.deriv_ewaConjugateMap`,
  `Papers.arxiv_2201_10992.deriv2_ewaConjugateMap`,
  `Papers.arxiv_2201_10992.deriv3_ewaConjugateMap`,
  `Papers.arxiv_2201_10992.hasNegSchwarzianOn_ewaConjugateMap`.
- `Papers.arxiv_2201_10992.ewaConjugateCritLeft`,
  `Papers.arxiv_2201_10992.ewaConjugateCritRight`,
  `Papers.arxiv_2201_10992.ewaConjugateCritLeft_eq_neg_ewaConjugateCritRight`,
  `Papers.arxiv_2201_10992.ewaConjugateCritLeft_lt_zero`,
  `Papers.arxiv_2201_10992.zero_lt_ewaConjugateCritRight`,
  `Papers.arxiv_2201_10992.exp_ewaConjugateCritLeft`,
  `Papers.arxiv_2201_10992.exp_ewaConjugateCritRight`,
  `Papers.arxiv_2201_10992.deriv_ewaConjugateMap_critLeft`,
  `Papers.arxiv_2201_10992.deriv_ewaConjugateMap_critRight`,
  `Papers.arxiv_2201_10992.strictMonoOn_ewaConjugateMap_Iic`,
  `Papers.arxiv_2201_10992.strictAntiOn_ewaConjugateMap_Icc`,
  `Papers.arxiv_2201_10992.strictMonoOn_ewaConjugateMap_Ici`,
  `Papers.arxiv_2201_10992.tendsto_ewaConjugateCritLeft_atTop`,
  `Papers.arxiv_2201_10992.tendsto_ewaConjugateCritRight_atTop`,
  `Papers.arxiv_2201_10992.tendsto_inv_exp_ewaConjugateCritLeft_atTop`,
  `Papers.arxiv_2201_10992.tendsto_inv_exp_ewaConjugateCritRight_atTop`,
  `Papers.arxiv_2201_10992.tendsto_ewaConjugateMap_critLeft_atTop`,
  `Papers.arxiv_2201_10992.tendsto_ewaConjugateMap_critRight_atTop`.

## Source correspondence

- `sigma-jet-arxiv.tex` (`arXiv:2201.10992v2`):
  - Remark 4.1, Eq. (13) (`sigma-jet-arxiv.tex:533-549, 1268-1270`):
    `ewaConjugateMap`, `continuous_ewaConjugateMap`, `ewaConjugateMap_one_sub_neg`,
    `iterate_ewaConjugateMap_one_sub_neg`.
  - Lemma 4.2 (`sigma-jet-arxiv.tex:561-595`): `hasDerivAt_ewaConjugateMap`,
    `deriv_ewaConjugateMap`, `deriv2_ewaConjugateMap`, `deriv3_ewaConjugateMap`,
    `hasNegSchwarzianOn_ewaConjugateMap`.
  - Section 4.2 & Lemma 4.22 (`sigma-jet-arxiv.tex:587-594, 1219-1255`):
    `ewaConjugateCritLeft`, `ewaConjugateCritRight`, `strictMonoOn_ewaConjugateMap_Iic`,
    `strictAntiOn_ewaConjugateMap_Icc`, `strictMonoOn_ewaConjugateMap_Ici`,
    `tendsto_ewaConjugateCritLeft_atTop`, `tendsto_ewaConjugateCritRight_atTop`,
    `tendsto_ewaConjugateMap_critLeft_atTop`, `tendsto_ewaConjugateMap_critRight_atTop`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_10992

open Dynamics Filter Function Set Topology

section ConjugateMapAndSchwarzian

/-- The conjugate EWA map $F_{a,b,\sigma}(y) = (1 - \sigma) y + \frac{1}{\exp(a y) + 1} - b$ on
$\mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def ewaConjugateMap (a b σ y : ℝ) : ℝ :=
  (1 - σ) * y + 1 / (Real.exp (a * y) + 1) - b

/-- Definitional unfolding of `ewaConjugateMap`. -/
theorem ewaConjugateMap_def :
    ewaConjugateMap = fun a b σ y : ℝ ↦
      (1 - σ) * y + 1 / (Real.exp (a * y) + 1) - b := by rfl

/-- Pointwise evaluation formula for `ewaConjugateMap`. -/
@[simp]
theorem ewaConjugateMap_apply (a b σ y : ℝ) :
    ewaConjugateMap a b σ y = (1 - σ) * y + 1 / (Real.exp (a * y) + 1) - b := by rfl

private lemma ewaConjugateMap_fun_eq (a b σ : ℝ) :
    ewaConjugateMap a b σ =
      fun y : ℝ ↦ (1 - σ) * y + 1 / (Real.exp (a * y) + 1) - b :=
  funext (ewaConjugateMap_apply a b σ)

private lemma exp_add_one_pos (z : ℝ) : 0 < Real.exp z + 1 := by
  linarith [Real.exp_pos z]

private lemma exp_add_one_ne_zero (z : ℝ) : Real.exp z + 1 ≠ 0 :=
  (exp_add_one_pos z).ne'

/-- The conjugate EWA map `ewaConjugateMap a b σ` is continuous on $\mathbb{R}$. -/
theorem continuous_ewaConjugateMap (a b σ : ℝ) : Continuous (ewaConjugateMap a b σ) := by
  rw [ewaConjugateMap_fun_eq]
  fun_prop (disch := intro x; exact exp_add_one_ne_zero _)

/-- Reflection symmetry $F_{a, 1 - b, \sigma}(-y) = -F_{a, b, \sigma}(y)$ of the conjugate
EWA map. -/
theorem ewaConjugateMap_one_sub_neg (a b σ y : ℝ) :
    ewaConjugateMap a (1 - b) σ (-y) = -ewaConjugateMap a b σ y := by
  simp only [ewaConjugateMap_apply]
  have hexp : Real.exp (a * -y) = (Real.exp (a * y))⁻¹ := by
    rw [mul_neg, Real.exp_neg]
  have hpos : Real.exp (a * y) ≠ 0 := (Real.exp_pos (a * y)).ne'
  have hden1 : Real.exp (a * y) + 1 ≠ 0 := exp_add_one_ne_zero (a * y)
  have hden2 : (Real.exp (a * y))⁻¹ + 1 ≠ 0 := by
    rw [← hexp]
    exact exp_add_one_ne_zero (a * -y)
  rw [hexp]
  field_simp
  ring

/-- Iteration of the reflection symmetry
$(F_{a, 1 - b, \sigma})^{[n]}(-y) = -(F_{a, b, \sigma})^{[n]}(y)$ for all $n \in \mathbb{N}$. -/
theorem iterate_ewaConjugateMap_one_sub_neg (a b σ : ℝ) (n : ℕ) (y : ℝ) :
    ((ewaConjugateMap a (1 - b) σ)^[n]) (-y) = -((ewaConjugateMap a b σ)^[n]) y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      ewaConjugateMap_one_sub_neg]

private lemma hasDerivAt_exp_add_one (a y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.exp (a * z) + 1) (a * Real.exp (a * y)) y := by
  have hlin : HasDerivAt (fun z : ℝ ↦ a * z) a y := by
    simpa using (hasDerivAt_id y).const_mul a
  simpa [mul_comm] using (hlin.exp).add_const (1 : ℝ)

/-- First derivative `HasDerivAt` formula for `ewaConjugateMap`:
$F'_{a,b,\sigma}(y) = 1 - \sigma - \frac{a \exp(a y)}{(\exp(a y) + 1)^2}$. -/
theorem hasDerivAt_ewaConjugateMap (a b σ y : ℝ) :
    HasDerivAt (ewaConjugateMap a b σ)
      (1 - σ - a * Real.exp (a * y) / (Real.exp (a * y) + 1) ^ 2) y := by
  rw [ewaConjugateMap_fun_eq]
  have h1 : HasDerivAt (fun z : ℝ ↦ (1 - σ) * z) (1 - σ) y := by
    simpa using (hasDerivAt_id y).const_mul (1 - σ)
  have h2 : HasDerivAt (fun z : ℝ ↦ 1 / (Real.exp (a * z) + 1))
      (-a * Real.exp (a * y) / (Real.exp (a * y) + 1) ^ 2) y := by
    have hq := (hasDerivAt_const y (1 : ℝ)).fun_div (hasDerivAt_exp_add_one a y)
      (exp_add_one_ne_zero (a * y))
    exact hq.congr_deriv (by ring)
  exact ((h1.fun_add h2).sub_const b).congr_deriv (by ring)

/-- First derivative formula for `ewaConjugateMap`:
$\mathrm{deriv}(F_{a,b,\sigma})(y) = 1 - \sigma - \frac{a \exp(a y)}{(\exp(a y) + 1)^2}$. -/
theorem deriv_ewaConjugateMap (a b σ y : ℝ) :
    deriv (ewaConjugateMap a b σ) y =
      1 - σ - a * Real.exp (a * y) / (Real.exp (a * y) + 1) ^ 2 :=
  (hasDerivAt_ewaConjugateMap a b σ y).deriv

private lemma hasDerivAt_deriv_ewaConjugateMap (a b σ y : ℝ) :
    HasDerivAt (deriv (ewaConjugateMap a b σ))
      (a ^ 2 * Real.exp (a * y) * (Real.exp (a * y) - 1) / (Real.exp (a * y) + 1) ^ 3) y := by
  have heq : deriv (ewaConjugateMap a b σ) =
      fun z : ℝ ↦ 1 - σ - a * Real.exp (a * z) / (Real.exp (a * z) + 1) ^ 2 :=
    funext (deriv_ewaConjugateMap a b σ)
  rw [heq]
  have hlin : HasDerivAt (fun z : ℝ ↦ a * z) a y := by
    simpa using (hasDerivAt_id y).const_mul a
  have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (a * z)) (a * Real.exp (a * y)) y := by
    simpa [mul_comm] using hlin.exp
  have hnum : HasDerivAt (fun z : ℝ ↦ a * Real.exp (a * z)) (a * (a * Real.exp (a * y))) y :=
    hexp.const_mul a
  have hden : HasDerivAt (fun z : ℝ ↦ (Real.exp (a * z) + 1) ^ 2)
      ((2 : ℕ) * (Real.exp (a * y) + 1) ^ (2 - 1) * (a * Real.exp (a * y))) y :=
    (hasDerivAt_exp_add_one a y).pow 2
  have hden_ne : (Real.exp (a * y) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (exp_add_one_ne_zero (a * y))
  have hdiv := hnum.fun_div hden hden_ne
  have hsub := (hasDerivAt_const y (1 - σ)).sub hdiv
  refine hsub.congr_deriv ?_
  have hne : Real.exp (a * y) + 1 ≠ 0 := exp_add_one_ne_zero (a * y)
  push_cast
  field_simp
  ring

/-- Second derivative formula for `ewaConjugateMap`:
$F''_{a,b,\sigma}(y) = \frac{a^2 \exp(a y) (\exp(a y) - 1)}{(\exp(a y) + 1)^3}$. -/
theorem deriv2_ewaConjugateMap (a b σ y : ℝ) :
    deriv^[2] (ewaConjugateMap a b σ) y =
      a ^ 2 * Real.exp (a * y) * (Real.exp (a * y) - 1) / (Real.exp (a * y) + 1) ^ 3 :=
  (hasDerivAt_deriv_ewaConjugateMap a b σ y).deriv

private lemma hasDerivAt_deriv2_ewaConjugateMap (a b σ y : ℝ) :
    HasDerivAt (deriv^[2] (ewaConjugateMap a b σ))
      (a ^ 3 * Real.exp (a * y) * (4 * Real.exp (a * y) - Real.exp (2 * a * y) - 1) /
        (Real.exp (a * y) + 1) ^ 4) y := by
  have heq : deriv^[2] (ewaConjugateMap a b σ) =
      fun z : ℝ ↦
        a ^ 2 * Real.exp (a * z) * (Real.exp (a * z) - 1) / (Real.exp (a * z) + 1) ^ 3 :=
    funext (deriv2_ewaConjugateMap a b σ)
  rw [heq]
  have hlin : HasDerivAt (fun z : ℝ ↦ a * z) a y := by
    simpa using (hasDerivAt_id y).const_mul a
  have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (a * z)) (a * Real.exp (a * y)) y := by
    simpa [mul_comm] using hlin.exp
  have hnum1 : HasDerivAt (fun z : ℝ ↦ a ^ 2 * Real.exp (a * z))
      (a ^ 2 * (a * Real.exp (a * y))) y := hexp.const_mul (a ^ 2)
  have hnum2 : HasDerivAt (fun z : ℝ ↦ Real.exp (a * z) - 1) (a * Real.exp (a * y)) y :=
    hexp.sub_const 1
  have hnum := hnum1.fun_mul hnum2
  have hden : HasDerivAt (fun z : ℝ ↦ (Real.exp (a * z) + 1) ^ 3)
      ((3 : ℕ) * (Real.exp (a * y) + 1) ^ (3 - 1) * (a * Real.exp (a * y))) y :=
    (hasDerivAt_exp_add_one a y).pow 3
  have hden_ne : (Real.exp (a * y) + 1) ^ 3 ≠ 0 := pow_ne_zero 3 (exp_add_one_ne_zero (a * y))
  have hdiv := hnum.fun_div hden hden_ne
  refine hdiv.congr_deriv ?_
  have hne : Real.exp (a * y) + 1 ≠ 0 := exp_add_one_ne_zero (a * y)
  have hexp2 : Real.exp (2 * a * y) = Real.exp (a * y) ^ 2 := by
    rw [show 2 * a * y = (2 : ℕ) * (a * y) by push_cast; ring, Real.exp_nat_mul]
  rw [hexp2]
  push_cast
  field_simp
  ring

/-- Third derivative formula for `ewaConjugateMap`:
$F'''_{a,b,\sigma}(y) = \frac{a^3 \exp(a y) (4 \exp(a y) - \exp(2 a y) - 1)}{(\exp(a y) + 1)^4}$. -/
theorem deriv3_ewaConjugateMap (a b σ y : ℝ) :
    deriv^[3] (ewaConjugateMap a b σ) y =
      a ^ 3 * Real.exp (a * y) * (4 * Real.exp (a * y) - Real.exp (2 * a * y) - 1) /
        (Real.exp (a * y) + 1) ^ 4 :=
  (hasDerivAt_deriv2_ewaConjugateMap a b σ y).deriv

/-- When $a > 0$, $\sigma \le 1$, and $4(1 - \sigma) < a$, the conjugate EWA map
`ewaConjugateMap a b σ` has negative Schwarzian derivative on all of $\mathbb{R}$. -/
theorem hasNegSchwarzianOn_ewaConjugateMap {a b σ : ℝ} (ha : 0 < a) (hσ : σ ≤ 1)
    (haσ : 4 * (1 - σ) < a) :
    HasNegSchwarzianOn (ewaConjugateMap a b σ) Set.univ := by
  rw [hasNegSchwarzianOn_iff]
  refine ⟨fun x _ ↦ ?_, fun x _ hderiv ↦ ?_⟩
  · rw [ewaConjugateMap_fun_eq]
    fun_prop (disch := exact exp_add_one_ne_zero _)
  · rw [schwarzian_eq_common_denom, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      deriv_ewaConjugateMap, deriv2_ewaConjugateMap, deriv3_ewaConjugateMap]
    set t : ℝ := Real.exp (a * x)
    have ht : 0 < t := Real.exp_pos (a * x)
    have ht1 : 0 < t + 1 := by linarith
    have ht1_ne : t + 1 ≠ 0 := ht1.ne'
    have hexp2 : Real.exp (2 * a * x) = t ^ 2 := by
      dsimp [t]
      rw [show 2 * a * x = (2 : ℕ) * (a * x) by push_cast; ring, Real.exp_nat_mul]
    rw [hexp2]
    have hnum_id :
        2 * (a ^ 3 * t * (4 * t - t ^ 2 - 1) / (t + 1) ^ 4) *
            (1 - σ - a * t / (t + 1) ^ 2) -
          3 * (a ^ 2 * t * (t - 1) / (t + 1) ^ 3) ^ 2 =
        (-2 * (1 - σ) * (t - 1) ^ 2 - (a - 4 * (1 - σ)) * t) * (a ^ 3 * t) /
          (t + 1) ^ 4 := by
      field_simp
      ring
    rw [hnum_id]
    have hfac1 : -2 * (1 - σ) * (t - 1) ^ 2 - (a - 4 * (1 - σ)) * t < 0 := by
      have h1 : 0 ≤ 2 * (1 - σ) * (t - 1) ^ 2 := by positivity
      have h2 : 0 < (a - 4 * (1 - σ)) * t := mul_pos (by linarith) ht
      linarith
    have hfac2 : 0 < a ^ 3 * t := by positivity
    have hnum_neg :
        (-2 * (1 - σ) * (t - 1) ^ 2 - (a - 4 * (1 - σ)) * t) * (a ^ 3 * t) /
          (t + 1) ^ 4 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hfac1 hfac2) (pow_pos ht1 4)
    have hden_pos : 0 < 2 * (1 - σ - a * t / (t + 1) ^ 2) ^ 2 := by
      rw [← deriv_ewaConjugateMap a b σ x]
      exact mul_pos two_pos (sq_pos_of_ne_zero hderiv)
    exact div_neg_of_neg_of_pos hnum_neg hden_pos

end ConjugateMapAndSchwarzian

section CriticalPointsAndAsymptotics

/-- The left critical point
$c_- = \frac{1}{a} \log \frac{a - 2(1 - \sigma) - \sqrt{a^2 - 4a(1 - \sigma)}}{2(1 - \sigma)}$
of `ewaConjugateMap a b σ` when $a \ge 4(1 - \sigma) > 0$. -/
@[nolint defsWithUnderscore]
noncomputable def ewaConjugateCritLeft (a σ : ℝ) : ℝ :=
  (1 / a) * Real.log ((a - 2 * (1 - σ) - Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ)))

/-- Definitional unfolding of `ewaConjugateCritLeft`. -/
theorem ewaConjugateCritLeft_def :
    ewaConjugateCritLeft = fun a σ : ℝ ↦
      (1 / a) * Real.log
        ((a - 2 * (1 - σ) - Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ))) := by rfl

/-- Evaluation formula for `ewaConjugateCritLeft`. -/
theorem ewaConjugateCritLeft_apply (a σ : ℝ) :
    ewaConjugateCritLeft a σ =
      (1 / a) * Real.log
        ((a - 2 * (1 - σ) - Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ))) := by rfl

/-- The right critical point
$c_+ = \frac{1}{a} \log \frac{a - 2(1 - \sigma) + \sqrt{a^2 - 4a(1 - \sigma)}}{2(1 - \sigma)}$
of `ewaConjugateMap a b σ` when $a \ge 4(1 - \sigma) > 0$. -/
@[nolint defsWithUnderscore]
noncomputable def ewaConjugateCritRight (a σ : ℝ) : ℝ :=
  (1 / a) * Real.log ((a - 2 * (1 - σ) + Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ)))

/-- Definitional unfolding of `ewaConjugateCritRight`. -/
theorem ewaConjugateCritRight_def :
    ewaConjugateCritRight = fun a σ : ℝ ↦
      (1 / a) * Real.log
        ((a - 2 * (1 - σ) + Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ))) := by rfl

/-- Evaluation formula for `ewaConjugateCritRight`. -/
theorem ewaConjugateCritRight_apply (a σ : ℝ) :
    ewaConjugateCritRight a σ =
      (1 / a) * Real.log
        ((a - 2 * (1 - σ) + Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ))) := by rfl

private lemma disc_nonneg {a σ : ℝ} (ha : 0 < a) (haσ : 4 * (1 - σ) ≤ a) :
    0 ≤ a ^ 2 - 4 * a * (1 - σ) := by
  have h1 : a * (4 * (1 - σ)) ≤ a * a := mul_le_mul_of_nonneg_left haσ ha.le
  linarith

private lemma disc_pos {a σ : ℝ} (ha : 0 < a) (haσ : 4 * (1 - σ) < a) :
    0 < a ^ 2 - 4 * a * (1 - σ) := by
  have h1 : a * (4 * (1 - σ)) < a * a := mul_lt_mul_of_pos_left haσ ha
  linarith

private lemma crit_rad_mul {a σ : ℝ} (ha : 0 < a) (hσ : σ < 1) (haσ : 4 * (1 - σ) ≤ a) :
    ((a - 2 * (1 - σ) - Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ))) *
      ((a - 2 * (1 - σ) + Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ))) = 1 := by
  have hsq : Real.sqrt (a ^ 2 - 4 * a * (1 - σ)) ^ 2 = a ^ 2 - 4 * a * (1 - σ) :=
    Real.sq_sqrt (disc_nonneg ha haσ)
  have hσ_ne : 2 * (1 - σ) ≠ 0 := by linarith
  have hnum :
      (a - 2 * (1 - σ) - Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) *
        (a - 2 * (1 - σ) + Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) =
      (a - 2 * (1 - σ)) ^ 2 - Real.sqrt (a ^ 2 - 4 * a * (1 - σ)) ^ 2 := by ring
  rw [div_mul_div_comm, hnum, hsq]
  field_simp
  ring

private lemma one_le_critRight_rad {a σ : ℝ} (hσ : σ < 1) (haσ : 4 * (1 - σ) ≤ a) :
    1 ≤ (a - 2 * (1 - σ) + Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ)) := by
  have hden : 0 < 2 * (1 - σ) := by linarith
  have hsqrt : 0 ≤ Real.sqrt (a ^ 2 - 4 * a * (1 - σ)) := Real.sqrt_nonneg _
  rw [le_div_iff₀ hden]
  linarith

private lemma one_lt_critRight_rad {a σ : ℝ} (ha : 0 < a) (hσ : σ < 1)
    (haσ : 4 * (1 - σ) < a) :
    1 < (a - 2 * (1 - σ) + Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ)) := by
  have hden : 0 < 2 * (1 - σ) := by linarith
  have hsqrt : 0 < Real.sqrt (a ^ 2 - 4 * a * (1 - σ)) := Real.sqrt_pos.mpr (disc_pos ha haσ)
  rw [lt_div_iff₀ hden]
  linarith

private lemma critLeft_rad_pos {a σ : ℝ} (ha : 0 < a) (hσ : σ < 1) (haσ : 4 * (1 - σ) ≤ a) :
    0 < (a - 2 * (1 - σ) - Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ)) := by
  have hmul := crit_rad_mul ha hσ haσ
  have hr : 0 < (a - 2 * (1 - σ) + Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ)) :=
    lt_of_lt_of_le zero_lt_one (one_le_critRight_rad hσ haσ)
  by_contra! hle
  have hprod :
      ((a - 2 * (1 - σ) - Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ))) *
        ((a - 2 * (1 - σ) + Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ))) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle hr.le
  linarith

/-- Symmetry of the critical points: $c_- = -c_+$ whenever $a > 0$, $\sigma < 1$, and
$4(1 - \sigma) \le a$. -/
theorem ewaConjugateCritLeft_eq_neg_ewaConjugateCritRight {a σ : ℝ} (ha : 0 < a) (hσ : σ < 1)
    (haσ : 4 * (1 - σ) ≤ a) :
    ewaConjugateCritLeft a σ = -ewaConjugateCritRight a σ := by
  rw [ewaConjugateCritLeft_apply, ewaConjugateCritRight_apply]
  have hmul := crit_rad_mul ha hσ haσ
  have hl_pos := critLeft_rad_pos ha hσ haσ
  have hr_pos : 0 < (a - 2 * (1 - σ) + Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ)) :=
    lt_of_lt_of_le zero_lt_one (one_le_critRight_rad hσ haσ)
  have hlog :
      Real.log ((a - 2 * (1 - σ) - Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ))) +
        Real.log ((a - 2 * (1 - σ) + Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ))) = 0 := by
    rw [← Real.log_mul hl_pos.ne' hr_pos.ne', hmul, Real.log_one]
  have hlog_eq :
      Real.log ((a - 2 * (1 - σ) - Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ))) =
        -Real.log ((a - 2 * (1 - σ) + Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ))) := by
    linarith
  rw [hlog_eq]
  ring

/-- For $a > 4(1 - \sigma) > 0$, the right critical point satisfies $c_+ > 0$. -/
theorem zero_lt_ewaConjugateCritRight {a σ : ℝ} (ha : 0 < a) (hσ : σ < 1)
    (haσ : 4 * (1 - σ) < a) :
    0 < ewaConjugateCritRight a σ := by
  rw [ewaConjugateCritRight_apply]
  exact mul_pos (one_div_pos.mpr ha) (Real.log_pos (one_lt_critRight_rad ha hσ haσ))

/-- For $a > 4(1 - \sigma) > 0$, the left critical point satisfies $c_- < 0$. -/
theorem ewaConjugateCritLeft_lt_zero {a σ : ℝ} (ha : 0 < a) (hσ : σ < 1)
    (haσ : 4 * (1 - σ) < a) :
    ewaConjugateCritLeft a σ < 0 := by
  rw [ewaConjugateCritLeft_eq_neg_ewaConjugateCritRight ha hσ haσ.le]
  exact neg_lt_zero.mpr (zero_lt_ewaConjugateCritRight ha hσ haσ)

/-- Evaluation of $\exp(a c_+)$ at the right critical point `ewaConjugateCritRight`. -/
theorem exp_ewaConjugateCritRight {a σ : ℝ} (ha : 0 < a) (hσ : σ < 1)
    (haσ : 4 * (1 - σ) ≤ a) :
    Real.exp (a * ewaConjugateCritRight a σ) =
      (a - 2 * (1 - σ) + Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ)) := by
  rw [ewaConjugateCritRight_apply]
  have ha_ne : a ≠ 0 := ha.ne'
  have hcancel :
      a * (1 / a * Real.log
        ((a - 2 * (1 - σ) + Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ)))) =
      Real.log ((a - 2 * (1 - σ) + Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ))) := by
    field_simp
  rw [hcancel, Real.exp_log (lt_of_lt_of_le zero_lt_one (one_le_critRight_rad hσ haσ))]

/-- Evaluation of $\exp(a c_-)$ at the left critical point `ewaConjugateCritLeft`. -/
theorem exp_ewaConjugateCritLeft {a σ : ℝ} (ha : 0 < a) (hσ : σ < 1)
    (haσ : 4 * (1 - σ) ≤ a) :
    Real.exp (a * ewaConjugateCritLeft a σ) =
      (a - 2 * (1 - σ) - Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ)) := by
  rw [ewaConjugateCritLeft_apply]
  have ha_ne : a ≠ 0 := ha.ne'
  have hcancel :
      a * (1 / a * Real.log
        ((a - 2 * (1 - σ) - Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ)))) =
      Real.log ((a - 2 * (1 - σ) - Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ))) := by
    field_simp
  rw [hcancel, Real.exp_log (critLeft_rad_pos ha hσ haσ)]

/-- Factored form of the derivative of `ewaConjugateMap a b σ` in terms of the two critical
points $c_-$ and $c_+$. -/
theorem deriv_ewaConjugateMap_factored {a b σ : ℝ} (ha : 0 < a) (hσ : σ < 1)
    (haσ : 4 * (1 - σ) ≤ a) (y : ℝ) :
    deriv (ewaConjugateMap a b σ) y =
      (1 - σ) * (Real.exp (a * y) - Real.exp (a * ewaConjugateCritLeft a σ)) *
        (Real.exp (a * y) - Real.exp (a * ewaConjugateCritRight a σ)) /
        (Real.exp (a * y) + 1) ^ 2 := by
  rw [deriv_ewaConjugateMap, exp_ewaConjugateCritLeft ha hσ haσ,
    exp_ewaConjugateCritRight ha hσ haσ]
  have hsq : Real.sqrt (a ^ 2 - 4 * a * (1 - σ)) ^ 2 = a ^ 2 - 4 * a * (1 - σ) :=
    Real.sq_sqrt (disc_nonneg ha haσ)
  have hσ_ne : 1 - σ ≠ 0 := by linarith
  have hden_ne : Real.exp (a * y) + 1 ≠ 0 := exp_add_one_ne_zero (a * y)
  have hprod :
      (1 - σ) *
        (Real.exp (a * y) -
          (a - 2 * (1 - σ) - Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ))) *
        (Real.exp (a * y) -
          (a - 2 * (1 - σ) + Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ))) =
      (1 - σ) * (Real.exp (a * y) + 1) ^ 2 - a * Real.exp (a * y) := by
    have h1 :
        (Real.exp (a * y) -
          (a - 2 * (1 - σ) - Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ))) *
        (Real.exp (a * y) -
          (a - 2 * (1 - σ) + Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ))) =
        Real.exp (a * y) ^ 2 - ((a - 2 * (1 - σ)) / (1 - σ)) * Real.exp (a * y) +
          ((a - 2 * (1 - σ)) ^ 2 - Real.sqrt (a ^ 2 - 4 * a * (1 - σ)) ^ 2) /
            (4 * (1 - σ) ^ 2) := by
      field_simp
      ring
    rw [mul_assoc, h1, hsq]
    field_simp
    ring
  rw [hprod]
  field_simp

/-- The left critical point $c_-$ is a critical point of `ewaConjugateMap a b σ`:
$\mathrm{deriv}(F_{a,b,\sigma})(c_-) = 0$. -/
theorem deriv_ewaConjugateMap_critLeft {a b σ : ℝ} (ha : 0 < a) (hσ : σ < 1)
    (haσ : 4 * (1 - σ) ≤ a) :
    deriv (ewaConjugateMap a b σ) (ewaConjugateCritLeft a σ) = 0 := by
  rw [deriv_ewaConjugateMap_factored ha hσ haσ]
  simp

/-- The right critical point $c_+$ is a critical point of `ewaConjugateMap a b σ`:
$\mathrm{deriv}(F_{a,b,\sigma})(c_+) = 0$. -/
theorem deriv_ewaConjugateMap_critRight {a b σ : ℝ} (ha : 0 < a) (hσ : σ < 1)
    (haσ : 4 * (1 - σ) ≤ a) :
    deriv (ewaConjugateMap a b σ) (ewaConjugateCritRight a σ) = 0 := by
  rw [deriv_ewaConjugateMap_factored ha hσ haσ]
  simp

/-- Ordering between the two critical points: $c_- \le c_+$ whenever $a > 0$, $\sigma < 1$, and
$4(1 - \sigma) \le a$. -/
theorem ewaConjugateCritLeft_le_critRight {a σ : ℝ} (ha : 0 < a) (hσ : σ < 1)
    (haσ : 4 * (1 - σ) ≤ a) :
    ewaConjugateCritLeft a σ ≤ ewaConjugateCritRight a σ := by
  have hr_nonneg : 0 ≤ ewaConjugateCritRight a σ := by
    rw [ewaConjugateCritRight_apply]
    exact mul_nonneg (one_div_nonneg.mpr ha.le)
      (Real.log_nonneg (one_le_critRight_rad hσ haσ))
  rw [ewaConjugateCritLeft_eq_neg_ewaConjugateCritRight ha hσ haσ]
  linarith

/-- On the left lap $(-\infty, c_-]$, `ewaConjugateMap a b σ` is strictly increasing. -/
theorem strictMonoOn_ewaConjugateMap_Iic {a b σ : ℝ} (ha : 0 < a) (hσ : σ < 1)
    (haσ : 4 * (1 - σ) ≤ a) :
    StrictMonoOn (ewaConjugateMap a b σ) (Set.Iic (ewaConjugateCritLeft a σ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _)
    (continuous_ewaConjugateMap a b σ).continuousOn fun x hx ↦ ?_
  rw [interior_Iic, Set.mem_Iio] at hx
  rw [deriv_ewaConjugateMap_factored ha hσ haσ]
  have h1 : Real.exp (a * x) < Real.exp (a * ewaConjugateCritLeft a σ) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hx ha)
  have h2 : Real.exp (a * x) < Real.exp (a * ewaConjugateCritRight a σ) :=
    h1.trans_le (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (ewaConjugateCritLeft_le_critRight ha hσ haσ) ha.le))
  have hnum : 0 < (1 - σ) * (Real.exp (a * x) - Real.exp (a * ewaConjugateCritLeft a σ)) *
      (Real.exp (a * x) - Real.exp (a * ewaConjugateCritRight a σ)) := by
    have hprod : 0 < (Real.exp (a * x) - Real.exp (a * ewaConjugateCritLeft a σ)) *
        (Real.exp (a * x) - Real.exp (a * ewaConjugateCritRight a σ)) :=
      mul_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr h2)
    nlinarith
  exact div_pos hnum (pow_pos (exp_add_one_pos (a * x)) 2)

/-- On the middle lap $[c_-, c_+]$, `ewaConjugateMap a b σ` is strictly decreasing. -/
theorem strictAntiOn_ewaConjugateMap_Icc {a b σ : ℝ} (ha : 0 < a) (hσ : σ < 1)
    (haσ : 4 * (1 - σ) ≤ a) :
    StrictAntiOn (ewaConjugateMap a b σ)
      (Set.Icc (ewaConjugateCritLeft a σ) (ewaConjugateCritRight a σ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (continuous_ewaConjugateMap a b σ).continuousOn fun x hx ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hx
  rw [deriv_ewaConjugateMap_factored ha hσ haσ]
  have h1 : Real.exp (a * ewaConjugateCritLeft a σ) < Real.exp (a * x) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hx.1 ha)
  have h2 : Real.exp (a * x) < Real.exp (a * ewaConjugateCritRight a σ) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hx.2 ha)
  have hnum : (1 - σ) * (Real.exp (a * x) - Real.exp (a * ewaConjugateCritLeft a σ)) *
      (Real.exp (a * x) - Real.exp (a * ewaConjugateCritRight a σ)) < 0 := by
    have hprod : (Real.exp (a * x) - Real.exp (a * ewaConjugateCritLeft a σ)) *
        (Real.exp (a * x) - Real.exp (a * ewaConjugateCritRight a σ)) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr h1) (sub_neg.mpr h2)
    nlinarith
  exact div_neg_of_neg_of_pos hnum (pow_pos (exp_add_one_pos (a * x)) 2)

/-- On the right lap $[c_+, \infty)$, `ewaConjugateMap a b σ` is strictly increasing. -/
theorem strictMonoOn_ewaConjugateMap_Ici {a b σ : ℝ} (ha : 0 < a) (hσ : σ < 1)
    (haσ : 4 * (1 - σ) ≤ a) :
    StrictMonoOn (ewaConjugateMap a b σ) (Set.Ici (ewaConjugateCritRight a σ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (continuous_ewaConjugateMap a b σ).continuousOn fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [deriv_ewaConjugateMap_factored ha hσ haσ]
  have h2 : Real.exp (a * ewaConjugateCritRight a σ) < Real.exp (a * x) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hx ha)
  have h1 : Real.exp (a * ewaConjugateCritLeft a σ) < Real.exp (a * x) :=
    (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (ewaConjugateCritLeft_le_critRight ha hσ haσ) ha.le)).trans_lt h2
  have hnum : 0 < (1 - σ) * (Real.exp (a * x) - Real.exp (a * ewaConjugateCritLeft a σ)) *
      (Real.exp (a * x) - Real.exp (a * ewaConjugateCritRight a σ)) := by
    have hprod : 0 < (Real.exp (a * x) - Real.exp (a * ewaConjugateCritLeft a σ)) *
        (Real.exp (a * x) - Real.exp (a * ewaConjugateCritRight a σ)) :=
      mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
    nlinarith
  exact div_pos hnum (pow_pos (exp_add_one_pos (a * x)) 2)

private lemma log_le_two_mul_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * Real.sqrt u := by
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have h1 : Real.log u = 2 * Real.log (Real.sqrt u) := by
    nth_rw 1 [← hsq]
    rw [Real.log_pow]
    push_cast
    ring
  have h2 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
  linarith

/-- As $a \to \infty$, the right critical point $c_+(a, \sigma)$ converges to $0$. -/
theorem tendsto_ewaConjugateCritRight_atTop {σ : ℝ} (hσ : σ < 1) :
    Filter.Tendsto (fun a ↦ ewaConjugateCritRight a σ) Filter.atTop (nhds 0) := by
  have hs : 0 < 1 - σ := by linarith
  have hupper : Filter.Tendsto (fun a : ℝ ↦ (2 / Real.sqrt (1 - σ)) * (Real.sqrt a)⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using
      ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (2 / Real.sqrt (1 - σ)))
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [Filter.eventually_ge_atTop (4 * (1 - σ))] with a haσ
    have ha : 0 < a := by linarith
    rw [ewaConjugateCritRight_apply]
    exact mul_nonneg (one_div_nonneg.mpr ha.le)
      (Real.log_nonneg (one_le_critRight_rad hσ haσ))
  · filter_upwards [Filter.eventually_ge_atTop (4 * (1 - σ))] with a haσ
    have ha : 0 < a := by linarith
    rw [ewaConjugateCritRight_apply]
    set u : ℝ := (a - 2 * (1 - σ) + Real.sqrt (a ^ 2 - 4 * a * (1 - σ))) / (2 * (1 - σ))
    have hu1 : 1 ≤ u := one_le_critRight_rad hσ haσ
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
    have hsqrt_le : Real.sqrt (a ^ 2 - 4 * a * (1 - σ)) ≤ a :=
      calc Real.sqrt (a ^ 2 - 4 * a * (1 - σ))
          ≤ Real.sqrt (a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = a := Real.sqrt_sq ha.le
    have hu_le : u ≤ a / (1 - σ) := by
      dsimp [u]
      rw [div_le_div_iff₀ (by linarith) hs]
      nlinarith
    have hlog_le : Real.log u ≤ 2 * Real.sqrt (a / (1 - σ)) :=
      (log_le_two_mul_sqrt hu_pos).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu_le) zero_le_two)
    calc (1 / a) * Real.log u
        ≤ (1 / a) * (2 * Real.sqrt (a / (1 - σ))) :=
          mul_le_mul_of_nonneg_left hlog_le (one_div_nonneg.mpr ha.le)
      _ = (2 / Real.sqrt (1 - σ)) * (Real.sqrt a)⁻¹ := by
          rw [Real.sqrt_div ha.le]
          have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
          have hsa_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
          have hs_ne : Real.sqrt (1 - σ) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
          field_simp
          nlinarith [hsq]

/-- As $a \to \infty$, the left critical point $c_-(a, \sigma)$ converges to $0$. -/
theorem tendsto_ewaConjugateCritLeft_atTop {σ : ℝ} (hσ : σ < 1) :
    Filter.Tendsto (fun a ↦ ewaConjugateCritLeft a σ) Filter.atTop (nhds 0) := by
  have hneg : Filter.Tendsto (fun a ↦ -ewaConjugateCritRight a σ) Filter.atTop (nhds 0) := by
    simpa using (tendsto_ewaConjugateCritRight_atTop hσ).neg
  refine hneg.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (4 * (1 - σ))] with a haσ
  have ha : 0 < a := by linarith
  exact (ewaConjugateCritLeft_eq_neg_ewaConjugateCritRight ha hσ haσ).symm

private lemma tendsto_exp_ewaConjugateCritRight_atTop {σ : ℝ} (hσ : σ < 1) :
    Filter.Tendsto (fun a ↦ Real.exp (a * ewaConjugateCritRight a σ))
      Filter.atTop Filter.atTop := by
  have hs : 0 < 2 * (1 - σ) := by linarith
  have hlin : Filter.Tendsto (fun a : ℝ ↦ (1 / (2 * (1 - σ))) * a - 1)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add
      (Filter.Tendsto.const_mul_atTop (one_div_pos.mpr hs) Filter.tendsto_id) tendsto_const_nhds
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin
  filter_upwards [Filter.eventually_ge_atTop (4 * (1 - σ))] with a haσ
  have ha : 0 < a := by linarith
  rw [exp_ewaConjugateCritRight ha hσ haσ]
  have hsqrt : 0 ≤ Real.sqrt (a ^ 2 - 4 * a * (1 - σ)) := Real.sqrt_nonneg _
  have h1 : (1 / (2 * (1 - σ))) * a - 1 = (a - 2 * (1 - σ)) / (2 * (1 - σ)) := by
    field_simp
  rw [h1]
  exact div_le_div_of_nonneg_right (by linarith) hs.le

/-- As $a \to \infty$, $\frac{1}{\exp(a c_+(a, \sigma)) + 1}$ converges to $0$. -/
theorem tendsto_inv_exp_ewaConjugateCritRight_atTop {σ : ℝ} (hσ : σ < 1) :
    Filter.Tendsto (fun a ↦ 1 / (Real.exp (a * ewaConjugateCritRight a σ) + 1))
      Filter.atTop (nhds 0) := by
  simp_rw [one_div]
  exact tendsto_inv_atTop_zero.comp
    ((tendsto_exp_ewaConjugateCritRight_atTop hσ).atTop_add tendsto_const_nhds)

/-- As $a \to \infty$, $\frac{1}{\exp(a c_-(a, \sigma)) + 1}$ converges to $1$. -/
theorem tendsto_inv_exp_ewaConjugateCritLeft_atTop {σ : ℝ} (hσ : σ < 1) :
    Filter.Tendsto (fun a ↦ 1 / (Real.exp (a * ewaConjugateCritLeft a σ) + 1))
      Filter.atTop (nhds 1) := by
  have hexp0 : Filter.Tendsto (fun a ↦ Real.exp (a * ewaConjugateCritLeft a σ))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun a ↦ (Real.exp (a * ewaConjugateCritRight a σ))⁻¹)
        Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_exp_ewaConjugateCritRight_atTop hσ)
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (4 * (1 - σ))] with a haσ
    have ha : 0 < a := by linarith
    rw [ewaConjugateCritLeft_eq_neg_ewaConjugateCritRight ha hσ haσ, mul_neg, Real.exp_neg]
  have hden : Filter.Tendsto (fun a ↦ Real.exp (a * ewaConjugateCritLeft a σ) + 1)
      Filter.atTop (nhds 1) := by
    simpa using hexp0.add (tendsto_const_nhds (x := (1 : ℝ)))
  simp_rw [one_div]
  simpa using hden.inv₀ one_ne_zero

/-- As $a \to \infty$, $F_{a,b,\sigma}(c_-(a, \sigma))$ converges to $1 - b$. -/
theorem tendsto_ewaConjugateMap_critLeft_atTop {b σ : ℝ} (hσ : σ < 1) :
    Filter.Tendsto (fun a ↦ ewaConjugateMap a b σ (ewaConjugateCritLeft a σ))
      Filter.atTop (nhds (1 - b)) := by
  simp_rw [ewaConjugateMap_apply]
  have h1 : Filter.Tendsto (fun a ↦ (1 - σ) * ewaConjugateCritLeft a σ)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_ewaConjugateCritLeft_atTop hσ).const_mul (1 - σ)
  have h2 := (h1.add (tendsto_inv_exp_ewaConjugateCritLeft_atTop hσ)).sub
    (tendsto_const_nhds (x := b))
  simpa using h2

/-- As $a \to \infty$, $F_{a,b,\sigma}(c_+(a, \sigma))$ converges to $-b$. -/
theorem tendsto_ewaConjugateMap_critRight_atTop {b σ : ℝ} (hσ : σ < 1) :
    Filter.Tendsto (fun a ↦ ewaConjugateMap a b σ (ewaConjugateCritRight a σ))
      Filter.atTop (nhds (-b)) := by
  simp_rw [ewaConjugateMap_apply]
  have h1 : Filter.Tendsto (fun a ↦ (1 - σ) * ewaConjugateCritRight a σ)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_ewaConjugateCritRight_atTop hσ).const_mul (1 - σ)
  have h2 := (h1.add (tendsto_inv_exp_ewaConjugateCritRight_atTop hσ)).sub
    (tendsto_const_nhds (x := b))
  simpa using h2

end CriticalPointsAndAsymptotics

end Papers.arxiv_2201_10992
