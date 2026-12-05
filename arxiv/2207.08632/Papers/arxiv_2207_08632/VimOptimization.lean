module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, "Convergence acceleration for
   the BLUES function method", arXiv:2207.08632, https://arxiv.org/abs/2207.08632. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08632.ResidualOptimization

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# VIM Mann and Ishikawa Parameter Optimization ($T = 1, a = 2$)

This module formalizes the variational iteration method (VIM) Mann and Ishikawa parameter
optimization at $T = 1, a = 2$ from Section 4.1 (`\label{subsec:other_procedures_ramos}`,
`\eqref{eq:ramos_VIM_mann}`--`\eqref{eq:ramos_VIM_ishikawa}`) of Jonas Berx,
*Convergence acceleration for the BLUES function method* (`arXiv:2207.08632`).

## Main declarations

* **VIM Mann optimization ($n = 1, 2, 3$)**: `vimMannOptAlpha1`, `vimMannOptAlpha2`,
  `vimMannOptAlpha3`, `vimMannOptParam`, `vimMannOptAlpha_approx`, `vimMann_step1_global_min`,
  `vimMann_step2_global_min`, `vimMann_step3_global_min`, `residualSquareError_vimMann_opt3`,
  `vimMann_opt3_err_bounds`, and `vimMannPoly_opt3_natDegree_pos`.
* **VIM Ishikawa optimization ($n = 1, 2, 3$)**: `vimIshikawaOptAlpha1`--`vimIshikawaOptAlpha3`,
  `vimIshikawaOptBeta1`--`vimIshikawaOptBeta3`, `vimIshikawaOptAlphaParam`,
  `vimIshikawaOptBetaParam`, `vimIshikawaOpt_approx`, `vimIshikawaOpt_alpha_lt_one`,
  `vimIshikawa_step1_global_min`, `vimIshikawa_step2_global_min`, `vimIshikawa_step3_global_min`,
  `vimIshikawa_opt3_res_lt`, `vimIshikawa_opt3_err_bounds`, and
  `vimIshikawaPoly_opt3_natDegree_pos`.
* **Literal-sign Ishikawa VIM counterexample**: `vimIshikawaLiteral_step1_neg_alpha`,
  `vimIshikawaLiteral_alpha1_ne_opt`, and `vimIshikawaLiteral_not_opt`.
* **Exponential enclosure**: `exp_neg_one_bounds`.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08632

open Filter MeasureTheory Set

/-! ### 1. Computable Rational Polynomial Engine -/

private def ratListGet : List ℚ → ℕ → ℚ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => ratListGet xs n

private lemma ratListGet_nil (n : ℕ) : ratListGet [] n = 0 := by cases n <;> rfl

private def polyOfRatList : List ℚ → Polynomial ℝ
  | [] => 0
  | a :: q => Polynomial.C (a : ℝ) + Polynomial.X * polyOfRatList q

private lemma polyOfRatList_coeff (q : List ℚ) (i : ℕ) :
    (polyOfRatList q).coeff i = ((ratListGet q i : ℚ) : ℝ) := by
  induction q generalizing i with
  | nil => simp [polyOfRatList, ratListGet_nil]
  | cons a q ih => cases i <;> simp [polyOfRatList, ratListGet, ih]

private lemma polyOfRatList_one : polyOfRatList [1] = 1 := by simp [polyOfRatList]

private def ratListAdd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: ratListAdd p q

private lemma ratListAdd_get (p q : List ℚ) (i : ℕ) :
    ratListGet (ratListAdd p q) i = ratListGet p i + ratListGet q i := by
  induction p generalizing q i with
  | nil => cases q <;> simp [ratListAdd, ratListGet_nil]
  | cons a p ih =>
    cases q with
    | nil => simp [ratListAdd, ratListGet_nil]
    | cons b q => cases i <;> simp [ratListAdd, ratListGet, ih]

private lemma polyOfRatList_add (p q : List ℚ) :
    polyOfRatList (ratListAdd p q) = polyOfRatList p + polyOfRatList q := by
  ext i; simp [polyOfRatList_coeff, ratListAdd_get]

private def ratListNeg : List ℚ → List ℚ
  | [] => []
  | a :: p => (-a) :: ratListNeg p

private lemma ratListNeg_get (p : List ℚ) (i : ℕ) :
    ratListGet (ratListNeg p) i = -ratListGet p i := by
  induction p generalizing i with
  | nil => simp [ratListNeg, ratListGet_nil]
  | cons a p ih => cases i <;> simp [ratListNeg, ratListGet, ih]

private def ratListSub (p q : List ℚ) : List ℚ := ratListAdd p (ratListNeg q)

private lemma polyOfRatList_sub (p q : List ℚ) :
    polyOfRatList (ratListSub p q) = polyOfRatList p - polyOfRatList q := by
  ext i; simp [polyOfRatList_coeff, ratListSub, ratListAdd_get, ratListNeg_get, sub_eq_add_neg]

private def ratListSmul (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: p => (c * a) :: ratListSmul c p

private lemma ratListSmul_get (c : ℚ) (p : List ℚ) (i : ℕ) :
    ratListGet (ratListSmul c p) i = c * ratListGet p i := by
  induction p generalizing i with
  | nil => simp [ratListSmul, ratListGet_nil]
  | cons a p ih => cases i <;> simp [ratListSmul, ratListGet, ih]

private lemma polyOfRatList_smul (c : ℚ) (p : List ℚ) :
    polyOfRatList (ratListSmul c p) = (c : ℝ) • polyOfRatList p := by
  ext i; simp [polyOfRatList_coeff, ratListSmul_get]

private def ratVimPolyStepAux : ℕ → List ℚ → List ℚ
  | _, [] => []
  | k, a :: p => (-a / ((k : ℚ) + 1)) :: ratVimPolyStepAux (k + 1) p

private lemma ratVimPolyStepAux_get (k : ℕ) (p : List ℚ) (i : ℕ) :
    ratListGet (ratVimPolyStepAux k p) i = -ratListGet p i / ((k : ℚ) + i + 1) := by
  induction p generalizing k i with
  | nil => simp [ratVimPolyStepAux, ratListGet_nil]
  | cons a p ih =>
    cases i with
    | zero => simp [ratVimPolyStepAux, ratListGet]
    | succ m => simp only [ratVimPolyStepAux, ratListGet, ih]; push_cast; ring_nf

private def ratVimPolyStep (p : List ℚ) : List ℚ := 1 :: ratVimPolyStepAux 0 p

private lemma polyOfRatList_vimPolyStep (p : List ℚ) :
    polyOfRatList (ratVimPolyStep p) = vimPolyStep 2 (polyOfRatList p) := by
  ext i
  rcases i with _ | k
  · simp [polyOfRatList_coeff, ratVimPolyStep, ratListGet]
  · simp only [polyOfRatList_coeff, ratVimPolyStep, ratListGet, ratVimPolyStepAux_get,
      vimPolyStep_coeff_succ]; push_cast; ring

private def ratListDerivAux : ℕ → List ℚ → List ℚ
  | _, [] => []
  | k, a :: p => ((k : ℚ) * a) :: ratListDerivAux (k + 1) p

private lemma ratListDerivAux_get (k : ℕ) (p : List ℚ) (i : ℕ) :
    ratListGet (ratListDerivAux k p) i = ((k : ℚ) + i) * ratListGet p i := by
  induction p generalizing k i with
  | nil => simp [ratListDerivAux, ratListGet_nil]
  | cons a p ih =>
    cases i with
    | zero => simp [ratListDerivAux, ratListGet]
    | succ m => simp only [ratListDerivAux, ratListGet, ih]; push_cast; ring

private def ratVimResPoly (p : List ℚ) : List ℚ := ratListAdd (ratListDerivAux 1 p.tail) p

private lemma polyOfRatList_vimResPoly (p : List ℚ) :
    polyOfRatList (ratVimResPoly p) = vimResPoly (polyOfRatList p) := by
  ext i
  cases p with
  | nil => simp [ratVimResPoly, ratListDerivAux, ratListAdd, polyOfRatList]
  | cons a p =>
    simp only [ratVimResPoly, List.tail_cons, polyOfRatList_coeff, ratListAdd_get,
      ratListDerivAux_get, vimResPoly_coeff, ratListGet]; push_cast; ring

private def ratPolyMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => ratListAdd (ratListSmul a q) (0 :: ratPolyMul p q)

private lemma polyOfRatList_mul (p q : List ℚ) :
    polyOfRatList (ratPolyMul p q) = polyOfRatList p * polyOfRatList q := by
  induction p with
  | nil => simp [ratPolyMul, polyOfRatList]
  | cons a p ih =>
    simp only [ratPolyMul, polyOfRatList_add, polyOfRatList_smul]
    change (a : ℝ) • polyOfRatList q +
        (Polynomial.C ((0 : ℚ) : ℝ) + Polynomial.X * polyOfRatList (ratPolyMul p q)) =
      (Polynomial.C (a : ℝ) + Polynomial.X * polyOfRatList p) * polyOfRatList q
    rw [ih, Polynomial.smul_eq_C_mul]; simp only [Rat.cast_zero, map_zero, zero_add]; ring

private def ratIntegral01Aux : ℕ → List ℚ → ℚ
  | _, [] => 0
  | k, c :: cs => c / ((k : ℚ) + 1) + ratIntegral01Aux (k + 1) cs

private lemma integral_pow_mul_polyOfRatList (k : ℕ) (cs : List ℚ) :
    (∫ s in (0 : ℝ)..1, s ^ k * (polyOfRatList cs).eval s) =
      ((ratIntegral01Aux k cs : ℚ) : ℝ) := by
  induction cs generalizing k with
  | nil => simp [polyOfRatList, ratIntegral01Aux]
  | cons c cs ih =>
    have hfun : (fun s : ℝ ↦ s ^ k * (polyOfRatList (c :: cs)).eval s) =
        fun s : ℝ ↦ (c : ℝ) * s ^ k + s ^ (k + 1) * (polyOfRatList cs).eval s := by
      ext s; simp only [polyOfRatList, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, pow_succ]; ring
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ (c : ℝ) * s ^ k) volume 0 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦ (c : ℝ) * s ^ k).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ s ^ (k + 1) * (polyOfRatList cs).eval s) volume 0
        1 := ((continuous_pow (k + 1)).mul (polyOfRatList cs).continuous).intervalIntegrable 0 1
    rw [hfun, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      integral_pow, ih (k + 1), ratIntegral01Aux]
    norm_num [div_eq_mul_inv]

private def ratVimResInner (p q : List ℚ) : ℚ :=
  ratIntegral01Aux 0 (ratPolyMul (ratVimResPoly p) (ratVimResPoly q))

private lemma vimResInner_polyOfRatList (p q : List ℚ) :
    vimResInner (polyOfRatList p) (polyOfRatList q) = ((ratVimResInner p q : ℚ) : ℝ) := by
  rw [vimResInner_eq_sum, ← polyOfRatList_vimResPoly, ← polyOfRatList_vimResPoly,
    ← polyOfRatList_mul, ← integral_poly_eval_zero_one]
  simpa [ratVimResInner] using
    integral_pow_mul_polyOfRatList 0 (ratPolyMul (ratVimResPoly p) (ratVimResPoly q))

private def ratListEvalOne : List ℚ → ℚ
  | [] => 0
  | a :: p => a + ratListEvalOne p

private lemma polyOfRatList_eval_one (p : List ℚ) :
    (polyOfRatList p).eval 1 = ((ratListEvalOne p : ℚ) : ℝ) := by
  induction p with
  | nil => simp [polyOfRatList, ratListEvalOne]
  | cons a p ih => simp [polyOfRatList, ratListEvalOne, ih]

private lemma vimMannPoly_congr_lt {a : ℝ} {α α' : ℕ → ℝ} {n : ℕ}
    (h : ∀ k < n, α k = α' k) : vimMannPoly a α n = vimMannPoly a α' n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [vimMannPoly_succ, vimMannPoly_succ,
      ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

private lemma vimIshikawaPoly_congr_lt {a : ℝ} {α α' β β' : ℕ → ℝ} {n : ℕ}
    (hα : ∀ k < n, α k = α' k) (hβ : ∀ k < n, β k = β' k) :
    vimIshikawaPoly a α β n = vimIshikawaPoly a α' β' n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [vimIshikawaPoly_succ, vimIshikawaPoly_succ,
      ih (fun j hj ↦ hα j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hβ j (Nat.lt_succ_of_lt hj)),
      hα k (Nat.lt_succ_self k), hβ k (Nat.lt_succ_self k)]

/-! ### 2. VIM Mann Optimization ($n = 1, 2, 3$) -/

/-- Exact first-step optimal Mann VIM parameter $\alpha_1 = 9 / 14 \approx 0.64286$. -/
@[expose] def vimMannOptAlpha1 : ℝ := 9 / 14
/-- Exact second-step optimal Mann VIM parameter $\alpha_2 = 855 / 1006 \approx 0.84990$. -/
@[expose] def vimMannOptAlpha2 : ℝ := 855 / 1006
/-- Exact third-step optimal Mann VIM parameter
$\alpha_3 = 1058094135 / 1423929742 \approx 0.74308$. -/
@[expose] def vimMannOptAlpha3 : ℝ := 1058094135 / 1423929742

/-- Optimal Mann VIM step-size sequence $(\alpha_0, \alpha_1, \alpha_2, \dots)$ at
$T = 1, a = 2$. -/
@[expose] def vimMannOptParam : ℕ → ℝ
  | 0 => vimMannOptAlpha1
  | 1 => vimMannOptAlpha2
  | 2 => vimMannOptAlpha3
  | _ => 1

/-- Five-decimal-place verification of the reported Mann VIM parameters
`\eqref{eq:ramos_VIM_mann_alphas}`. -/
theorem vimMannOptAlpha_approx :
    |vimMannOptAlpha1 - 0.64286| < 1e-5 ∧ |vimMannOptAlpha2 - 0.84990| < 1e-5 ∧
      |vimMannOptAlpha3 - 0.74308| < 1e-5 := by
  rw [vimMannOptAlpha1, vimMannOptAlpha2, vimMannOptAlpha3]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

private def mannLit1 : List ℚ := [1, -9 / 14]
private def mannLit2 : List ℚ := [1, -13329 / 14084, 7695 / 28168]
private def mannLit3 : List ℚ :=
  [1, -19778420603043 / 20054626486328, 1057402607580 / 2506828310791,
    -387715922325 / 5729893281808]

private lemma vimMannPoly_step_rat (p : List ℚ) (c : ℚ) :
    (1 - (c : ℝ)) • polyOfRatList p + (c : ℝ) • vimPolyStep 2 (polyOfRatList p) =
      polyOfRatList (ratListAdd (ratListSmul (1 - c) p) (ratListSmul c (ratVimPolyStep p))) := by
  rw [polyOfRatList_add, polyOfRatList_smul, polyOfRatList_smul, polyOfRatList_vimPolyStep]
  push_cast; rfl

private lemma vimMannPoly_opt1_eq :
    vimMannPoly 2 (fun _ ↦ vimMannOptAlpha1) 1 = polyOfRatList mannLit1 := by
  rw [vimMannPoly_succ, vimMannPoly_zero, ← polyOfRatList_one, vimMannOptAlpha1,
    show (9 / 14 : ℝ) = ((9 / 14 : ℚ) : ℝ) by norm_num, vimMannPoly_step_rat [1] (9 / 14)]
  congr 1; simp [ratListAdd, ratListSmul, ratVimPolyStep, ratVimPolyStepAux, mannLit1]; norm_num

private lemma vimMannPoly_opt2_eq :
    vimMannPoly 2 (fun n ↦ if n = 0 then vimMannOptAlpha1 else vimMannOptAlpha2) 2 =
      polyOfRatList mannLit2 := by
  have hp1 : vimMannPoly 2 (fun n ↦ if n = 0 then vimMannOptAlpha1 else vimMannOptAlpha2) 1 =
      vimMannPoly 2 (fun _ ↦ vimMannOptAlpha1) 1 :=
    vimMannPoly_congr_lt fun k hk ↦ by simp [Nat.lt_one_iff.mp hk]
  rw [vimMannPoly_succ, hp1, vimMannPoly_opt1_eq,
    show (if (1 : ℕ) = 0 then vimMannOptAlpha1 else vimMannOptAlpha2) =
      ((855 / 1006 : ℚ) : ℝ) by simp [vimMannOptAlpha2], vimMannPoly_step_rat mannLit1 (855 / 1006)]
  congr 1; simp [ratListAdd, ratListSmul, ratVimPolyStep, ratVimPolyStepAux, mannLit1, mannLit2]
  norm_num

private lemma vimMannPoly_opt3_eq :
    vimMannPoly 2 vimMannOptParam 3 = polyOfRatList mannLit3 := by
  have hp2 : vimMannPoly 2 vimMannOptParam 2 =
      vimMannPoly 2 (fun n ↦ if n = 0 then vimMannOptAlpha1 else vimMannOptAlpha2) 2 :=
    vimMannPoly_congr_lt fun k hk ↦ by rcases k with _ | _ | k <;> [rfl; rfl; omega]
  rw [vimMannPoly_succ, hp2, vimMannPoly_opt2_eq,
    show vimMannOptParam 2 = ((1058094135 / 1423929742 : ℚ) : ℝ) by
      simp [vimMannOptParam, vimMannOptAlpha3],
    vimMannPoly_step_rat mannLit2 (1058094135 / 1423929742)]
  congr 1; simp [ratListAdd, ratListSmul, ratVimPolyStep, ratVimPolyStepAux, mannLit2, mannLit3]
  norm_num

private lemma vimMann_step_global_min_of_rat (p : List ℚ) (dDD dPD qStar : ℚ)
    (hDD_eq : ratVimResInner (ratListSub (ratVimPolyStep p) p) (ratListSub (ratVimPolyStep p) p) =
      dDD)
    (hPD_eq : ratVimResInner p (ratListSub (ratVimPolyStep p) p) = dPD)
    (hD : 0 < dDD) (hq : qStar = -dPD / dDD) (α : ℝ) :
    vimResInner ((1 - (qStar : ℝ)) • polyOfRatList p +
          (qStar : ℝ) • vimPolyStep 2 (polyOfRatList p))
        ((1 - (qStar : ℝ)) • polyOfRatList p +
          (qStar : ℝ) • vimPolyStep 2 (polyOfRatList p)) ≤
      vimResInner ((1 - α) • polyOfRatList p + α • vimPolyStep 2 (polyOfRatList p))
        ((1 - α) • polyOfRatList p + α • vimPolyStep 2 (polyOfRatList p)) := by
  set P := polyOfRatList p
  set D := vimPolyStep 2 P - P
  have hDc : D = polyOfRatList (ratListSub (ratVimPolyStep p) p) := by
    dsimp [D, P]; rw [polyOfRatList_sub, polyOfRatList_vimPolyStep]
  have hDD : 0 < vimResInner D D := by
    rw [hDc, vimResInner_polyOfRatList, hDD_eq]; exact Rat.cast_pos.mpr hD
  have hα' : (qStar : ℝ) = -vimResInner P D / vimResInner D D := by
    rw [hDc, vimResInner_polyOfRatList, vimResInner_polyOfRatList, hPD_eq, hDD_eq, hq]
    push_cast; rfl
  have heq : ∀ t : ℝ, (1 - t) • P + t • vimPolyStep 2 P = P + t • D := fun t ↦ by
    dsimp [D]; module
  rw [heq (qStar : ℝ), heq α]
  exact vimResInner_mann_step_min P D hDD hα' α

/-- First-step global optimality of $\alpha_1 = 9 / 14$ for the Mann VIM scheme at
$T = 1, a = 2$. -/
theorem vimMann_step1_global_min (x α : ℝ) :
    residualSquareError 2 (vimMannSeq 2 (fun _ ↦ vimMannOptAlpha1) 1) x 1 ≤
      residualSquareError 2 (vimMannSeq 2 (fun _ ↦ α) 1) x 1 := by
  have h0 : ∀ g : ℕ → ℝ, vimMannPoly 2 g 0 = polyOfRatList [1] := fun _ ↦ by
    rw [vimMannPoly_zero, polyOfRatList_one]
  rw [residualSquareError_vimMannSeq_one, residualSquareError_vimMannSeq_one,
    vimMannPoly_succ, vimMannPoly_succ, h0, h0,
    show vimMannOptAlpha1 = ((9 / 14 : ℚ) : ℝ) by rw [vimMannOptAlpha1]; norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine vimMann_step_global_min_of_rat [1] (7 / 3) (-3 / 2) (9 / 14) ?_ ?_ (by norm_num)
    (by norm_num) α <;>
    · simp [ratVimResInner, ratIntegral01Aux, ratPolyMul, ratVimResPoly, ratListDerivAux,
        ratListSub, ratListNeg, ratListAdd, ratListSmul, ratVimPolyStep, ratVimPolyStepAux]
      norm_num

/-- Second-step global optimality of $\alpha_2 = 855 / 1006$ for the Mann VIM scheme at
$T = 1, a = 2$. -/
theorem vimMann_step2_global_min (x α : ℝ) :
    residualSquareError 2
        (vimMannSeq 2 (fun n ↦ if n = 0 then vimMannOptAlpha1 else vimMannOptAlpha2) 2) x 1 ≤
      residualSquareError 2 (vimMannSeq 2 (fun n ↦ if n = 0 then vimMannOptAlpha1 else α) 2)
        x 1 := by
  have hp1 : ∀ c : ℝ, vimMannPoly 2 (fun n ↦ if n = 0 then vimMannOptAlpha1 else c) 1 =
      polyOfRatList mannLit1 := fun c ↦
    (vimMannPoly_congr_lt fun k hk ↦ by simp [Nat.lt_one_iff.mp hk]).trans vimMannPoly_opt1_eq
  have hc : (if (1 : ℕ) = 0 then vimMannOptAlpha1 else vimMannOptAlpha2) =
      ((855 / 1006 : ℚ) : ℝ) := by
    rw [ite_eq_right_iff.mpr (by decide), vimMannOptAlpha2]; norm_num
  rw [residualSquareError_vimMannSeq_one, residualSquareError_vimMannSeq_one]
  conv_lhs => rw [vimMannPoly_succ, hp1 vimMannOptAlpha2, hc]
  conv_rhs => rw [vimMannPoly_succ, hp1 α]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine vimMann_step_global_min_of_rat mannLit1 (503 / 11760) (-57 / 1568) (855 / 1006)
    ?_ ?_ (by norm_num) (by norm_num) α <;>
    · simp [ratVimResInner, ratIntegral01Aux, ratPolyMul, ratVimResPoly, ratListDerivAux,
        ratListSub, ratListNeg, ratListAdd, ratListSmul, ratVimPolyStep, ratVimPolyStepAux,
        mannLit1]; norm_num

/-- Third-step global optimality of $\alpha_3 = 1058094135 / 1423929742$ for the Mann VIM scheme
at $T = 1, a = 2$. -/
theorem vimMann_step3_global_min (x α : ℝ) :
    residualSquareError 2 (vimMannSeq 2 vimMannOptParam 3) x 1 ≤
      residualSquareError 2 (vimMannSeq 2 (fun n ↦ if n < 2 then vimMannOptParam n else α) 3)
        x 1 := by
  have hp2 : vimMannPoly 2 (fun n ↦ if n < 2 then vimMannOptParam n else α) 2 =
      polyOfRatList mannLit2 :=
    (vimMannPoly_congr_lt fun k hk ↦ by rcases k with _ | _ | k <;> [rfl; rfl; omega]).trans
      vimMannPoly_opt2_eq
  have hp2' : vimMannPoly 2 vimMannOptParam 2 = polyOfRatList mannLit2 :=
    (vimMannPoly_congr_lt fun k hk ↦ by rcases k with _ | _ | k <;> [rfl; rfl; omega]).trans
      vimMannPoly_opt2_eq
  have hc : vimMannOptParam 2 = ((1058094135 / 1423929742 : ℚ) : ℝ) := by
    rw [vimMannOptParam, vimMannOptAlpha3]; norm_num
  rw [residualSquareError_vimMannSeq_one, residualSquareError_vimMannSeq_one]
  conv_lhs => rw [vimMannPoly_succ, hp2', hc]
  conv_rhs => rw [vimMannPoly_succ, hp2]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine vimMann_step_global_min_of_rat mannLit2 (711964871 / 83310803520)
    (-10077087 / 1586872448) (1058094135 / 1423929742) ?_ ?_ (by norm_num) (by norm_num) α <;>
    · simp [ratVimResInner, ratIntegral01Aux, ratPolyMul, ratVimResPoly, ratListDerivAux,
        ratListSub, ratListNeg, ratListAdd, ratListSmul, ratVimPolyStep, ratVimPolyStepAux,
        mannLit2]; norm_num

/-- Exact third-order optimal Mann VIM residual square error at $T = 1, a = 2$. -/
theorem residualSquareError_vimMann_opt3 (x : ℝ) :
    residualSquareError 2 (vimMannSeq 2 vimMannOptParam 3) x 1 =
      Real.exp (-2 * x) * (225723056170907 / 2259594875467548416) := by
  rw [residualSquareError_vimMannSeq_one, vimMannPoly_opt3_eq, vimResInner_polyOfRatList,
    show ratVimResInner mannLit3 mannLit3 = 225723056170907 / 2259594875467548416 by
      simp [ratVimResInner, ratIntegral01Aux, ratPolyMul, ratVimResPoly, ratListDerivAux,
        ratListAdd, ratListSmul, mannLit3]; norm_num]
  push_cast; rfl

/-- The third-order optimal Mann VIM temporal polynomial has strictly positive degree. -/
theorem vimMannPoly_opt3_natDegree_pos :
    0 < (vimMannPoly 2 vimMannOptParam 3).natDegree := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have hc : (vimMannPoly 2 vimMannOptParam 3).coeff 1 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [vimMannPoly_opt3_eq, polyOfRatList_coeff] at hc
  simp only [mannLit3, ratListGet] at hc; norm_num at hc

/-! ### 3. VIM Ishikawa Optimization ($n = 1, 2, 3$) and Literal-Sign Counterexample -/

/-- Exact first-step optimal Ishikawa VIM outer parameter $\alpha_1 = 576 / 611 \approx 0.94272$. -/
@[expose] def vimIshikawaOptAlpha1 : ℝ := 576 / 611
/-- Exact first-step optimal Ishikawa VIM inner parameter $\beta_1 = 95 / 144 \approx 0.65972$. -/
@[expose] def vimIshikawaOptBeta1 : ℝ := 95 / 144
/-- Exact second-step optimal Ishikawa VIM outer parameter
$\alpha_2 = 9078662845 / 9281904738 \approx 0.97810$. -/
@[expose] def vimIshikawaOptAlpha2 : ℝ := 9078662845 / 9281904738
/-- Exact second-step optimal Ishikawa VIM inner parameter
$\beta_2 = 7659815598 / 9078662845 \approx 0.84372$. -/
@[expose] def vimIshikawaOptBeta2 : ℝ := 7659815598 / 9078662845
/-- Exact third-step optimal Ishikawa VIM outer parameter $\alpha_3 \approx 0.98356$. -/
@[expose] def vimIshikawaOptAlpha3 : ℝ :=
  20226652335570117597991313142197356909087169631515760 /
    20564714752816893722800685562878168917407732297319723
/-- Exact third-step optimal Ishikawa VIM inner parameter $\beta_3 \approx 0.76055$. -/
@[expose] def vimIshikawaOptBeta3 : ℝ :=
  192291667693508146633550700196353437556768421320554 /
    252833154194626469974891414277466961363589620393947

/-- Optimal Ishikawa VIM outer parameter sequence $(\alpha_0, \alpha_1, \alpha_2, \dots)$ at
$T = 1, a = 2$. -/
@[expose] def vimIshikawaOptAlphaParam : ℕ → ℝ
  | 0 => vimIshikawaOptAlpha1
  | 1 => vimIshikawaOptAlpha2
  | 2 => vimIshikawaOptAlpha3
  | _ => 1

/-- Optimal Ishikawa VIM inner parameter sequence $(\beta_0, \beta_1, \beta_2, \dots)$ at
$T = 1, a = 2$. -/
@[expose] def vimIshikawaOptBetaParam : ℕ → ℝ
  | 0 => vimIshikawaOptBeta1
  | 1 => vimIshikawaOptBeta2
  | 2 => vimIshikawaOptBeta3
  | _ => 0

/-- Five-decimal-place verification of the reported Ishikawa VIM parameters
`\eqref{eq:ramos_VIM_ishikawa_alphass}`--`\eqref{eq:ramos_VIM_ishikawa_betas}`. -/
theorem vimIshikawaOpt_approx :
    |vimIshikawaOptAlpha1 - 0.94272| < 1e-5 ∧ |vimIshikawaOptBeta1 - 0.65972| < 1e-5 ∧
      |vimIshikawaOptAlpha2 - 0.97810| < 1e-5 ∧ |vimIshikawaOptBeta2 - 0.84372| < 1e-5 ∧
      |vimIshikawaOptAlpha3 - 0.98356| < 1e-5 ∧ |vimIshikawaOptBeta3 - 0.76055| < 1e-5 := by
  rw [vimIshikawaOptAlpha1, vimIshikawaOptBeta1, vimIshikawaOptAlpha2, vimIshikawaOptBeta2,
    vimIshikawaOptAlpha3, vimIshikawaOptBeta3]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Monotonicity and upper bound $\alpha_1 < \alpha_2 < \alpha_3 < 1$ for the optimal Ishikawa VIM
outer parameters at $T = 1, a = 2$. -/
theorem vimIshikawaOpt_alpha_lt_one :
    vimIshikawaOptAlpha1 < vimIshikawaOptAlpha2 ∧
      vimIshikawaOptAlpha2 < vimIshikawaOptAlpha3 ∧ vimIshikawaOptAlpha3 < 1 := by
  rw [vimIshikawaOptAlpha1, vimIshikawaOptAlpha2, vimIshikawaOptAlpha3]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

private def ishLit1 : List ℚ := [1, -576 / 611, 190 / 611]
private def ishLit2 : List ℚ :=
  [1, -5664130328663 / 5671243794918, 214409048615 / 436249522686,
    -1237803934577 / 8506865692377, 2127726555 / 99495505174]

private lemma vimIshikawaPoly_step_rat (p : List ℚ) (a b : ℚ) :
    polyOfRatList p + (a : ℝ) • (vimPolyStep 2 (polyOfRatList p) - polyOfRatList p) +
        ((a : ℝ) * (b : ℝ)) •
          (vimPolyStep 2 (vimPolyStep 2 (polyOfRatList p)) - vimPolyStep 2 (polyOfRatList p)) =
      polyOfRatList (ratListAdd
        (ratListAdd p (ratListSmul a (ratListSub (ratVimPolyStep p) p)))
        (ratListSmul (a * b)
          (ratListSub (ratVimPolyStep (ratVimPolyStep p)) (ratVimPolyStep p)))) := by
  simp only [polyOfRatList_add, polyOfRatList_smul, polyOfRatList_sub, polyOfRatList_vimPolyStep]
  push_cast; rfl

private lemma vimIshikawaPoly_opt1_eq :
    vimIshikawaPoly 2 (fun _ ↦ vimIshikawaOptAlpha1) (fun _ ↦ vimIshikawaOptBeta1) 1 =
      polyOfRatList ishLit1 := by
  rw [vimIshikawaPoly_succ, vimIshikawaPoly_zero, ← polyOfRatList_one,
    vimIshikawaOptAlpha1, vimIshikawaOptBeta1,
    show (576 / 611 : ℝ) = ((576 / 611 : ℚ) : ℝ) by norm_num,
    show (95 / 144 : ℝ) = ((95 / 144 : ℚ) : ℝ) by norm_num,
    vimIshikawaPoly_step_rat [1] (576 / 611) (95 / 144)]
  congr 1; simp [ratListAdd, ratListSmul, ratListSub, ratListNeg, ratVimPolyStep,
    ratVimPolyStepAux, ishLit1]; norm_num

private lemma vimIshikawaPoly_opt2_eq :
    vimIshikawaPoly 2
        (fun n ↦ if n = 0 then vimIshikawaOptAlpha1 else vimIshikawaOptAlpha2)
        (fun n ↦ if n = 0 then vimIshikawaOptBeta1 else vimIshikawaOptBeta2) 2 =
      polyOfRatList ishLit2 := by
  have hp1 : vimIshikawaPoly 2
      (fun n ↦ if n = 0 then vimIshikawaOptAlpha1 else vimIshikawaOptAlpha2)
      (fun n ↦ if n = 0 then vimIshikawaOptBeta1 else vimIshikawaOptBeta2) 1 =
      vimIshikawaPoly 2 (fun _ ↦ vimIshikawaOptAlpha1) (fun _ ↦ vimIshikawaOptBeta1) 1 :=
    vimIshikawaPoly_congr_lt (fun k hk ↦ by simp [Nat.lt_one_iff.mp hk])
      (fun k hk ↦ by simp [Nat.lt_one_iff.mp hk])
  rw [vimIshikawaPoly_succ, hp1, vimIshikawaPoly_opt1_eq,
    show (if (1 : ℕ) = 0 then vimIshikawaOptAlpha1 else vimIshikawaOptAlpha2) =
      ((9078662845 / 9281904738 : ℚ) : ℝ) by simp [vimIshikawaOptAlpha2],
    show (if (1 : ℕ) = 0 then vimIshikawaOptBeta1 else vimIshikawaOptBeta2) =
      ((7659815598 / 9078662845 : ℚ) : ℝ) by simp [vimIshikawaOptBeta2],
    vimIshikawaPoly_step_rat ishLit1 (9078662845 / 9281904738) (7659815598 / 9078662845)]
  congr 1; simp [ratListAdd, ratListSmul, ratListSub, ratListNeg, ratVimPolyStep,
    ratVimPolyStepAux, ishLit1, ishLit2]; norm_num

private lemma vimIshikawaPoly_opt2_eq_of {α β : ℕ → ℝ}
    (hα0 : α 0 = vimIshikawaOptAlpha1) (hα1 : α 1 = vimIshikawaOptAlpha2)
    (hβ0 : β 0 = vimIshikawaOptBeta1) (hβ1 : β 1 = vimIshikawaOptBeta2) :
    vimIshikawaPoly 2 α β 2 = polyOfRatList ishLit2 :=
  (vimIshikawaPoly_congr_lt
    (fun k hk ↦ by rcases k with _ | _ | k <;> [exact hα0; exact hα1; omega])
    (fun k hk ↦ by rcases k with _ | _ | k <;> [exact hβ0; exact hβ1; omega])).trans
    vimIshikawaPoly_opt2_eq

private lemma vimIshikawa_step_min_of_inner (p : List ℚ) (a11 a12 a22 b1 b2 qA qB : ℚ)
    (ha11 : ratVimResInner (ratListSub (ratVimPolyStep p) p) (ratListSub (ratVimPolyStep p) p) =
      a11)
    (ha12 : ratVimResInner (ratListSub (ratVimPolyStep p) p)
      (ratListSub (ratVimPolyStep (ratVimPolyStep p)) (ratVimPolyStep p)) = a12)
    (ha22 : ratVimResInner (ratListSub (ratVimPolyStep (ratVimPolyStep p)) (ratVimPolyStep p))
      (ratListSub (ratVimPolyStep (ratVimPolyStep p)) (ratVimPolyStep p)) = a22)
    (hb1 : ratVimResInner p (ratListSub (ratVimPolyStep p) p) = b1)
    (hb2 : ratVimResInner p (ratListSub (ratVimPolyStep (ratVimPolyStep p)) (ratVimPolyStep p)) =
      b2)
    (hD1 : 0 < a11) (hdet : 0 < a11 * a22 - a12 ^ 2)
    (hα : qA = (-b1 * a22 - -b2 * a12) / (a11 * a22 - a12 ^ 2))
    (hβ : qA * qB = (a11 * -b2 - a12 * -b1) / (a11 * a22 - a12 ^ 2)) (α β : ℝ) :
    vimResInner
        (polyOfRatList p + (qA : ℝ) • (vimPolyStep 2 (polyOfRatList p) - polyOfRatList p) +
          ((qA : ℝ) * (qB : ℝ)) •
            (vimPolyStep 2 (vimPolyStep 2 (polyOfRatList p)) - vimPolyStep 2 (polyOfRatList p)))
        (polyOfRatList p + (qA : ℝ) • (vimPolyStep 2 (polyOfRatList p) - polyOfRatList p) +
          ((qA : ℝ) * (qB : ℝ)) •
            (vimPolyStep 2 (vimPolyStep 2 (polyOfRatList p)) - vimPolyStep 2 (polyOfRatList p))) ≤
      vimResInner
        (polyOfRatList p + α • (vimPolyStep 2 (polyOfRatList p) - polyOfRatList p) +
          (α * β) •
            (vimPolyStep 2 (vimPolyStep 2 (polyOfRatList p)) - vimPolyStep 2 (polyOfRatList p)))
        (polyOfRatList p + α • (vimPolyStep 2 (polyOfRatList p) - polyOfRatList p) +
          (α * β) •
            (vimPolyStep 2 (vimPolyStep 2 (polyOfRatList p)) -
              vimPolyStep 2 (polyOfRatList p))) := by
  set P := polyOfRatList p
  set D₁ := vimPolyStep 2 P - P
  set D₂ := vimPolyStep 2 (vimPolyStep 2 P) - vimPolyStep 2 P
  have hD1eq : D₁ = polyOfRatList (ratListSub (ratVimPolyStep p) p) := by
    dsimp [D₁, P]; rw [polyOfRatList_sub, polyOfRatList_vimPolyStep]
  have hD2eq : D₂ = polyOfRatList (ratListSub (ratVimPolyStep (ratVimPolyStep p))
      (ratVimPolyStep p)) := by
    dsimp [D₂, P]; rw [polyOfRatList_sub, polyOfRatList_vimPolyStep, polyOfRatList_vimPolyStep]
  have ea11 : vimResInner D₁ D₁ = (a11 : ℝ) := by rw [hD1eq, vimResInner_polyOfRatList, ha11]
  have ea12 : vimResInner D₁ D₂ = (a12 : ℝ) := by rw [hD1eq, hD2eq, vimResInner_polyOfRatList, ha12]
  have ea22 : vimResInner D₂ D₂ = (a22 : ℝ) := by rw [hD2eq, vimResInner_polyOfRatList, ha22]
  have eb1 : vimResInner P D₁ = (b1 : ℝ) := by rw [hD1eq, vimResInner_polyOfRatList, hb1]
  have eb2 : vimResInner P D₂ = (b2 : ℝ) := by rw [hD2eq, vimResInner_polyOfRatList, hb2]
  refine vimResInner_ishikawa_step_min P D₁ D₂
    (by rw [ea11]; exact Rat.cast_pos.mpr hD1)
    (by rw [ea11, ea22, ea12]; exact_mod_cast hdet)
    (by rw [eb1, eb2, ea11, ea22, ea12, hα]; push_cast; rfl)
    (by rw [eb1, eb2, ea11, ea22, ea12, ← Rat.cast_mul, hβ]; push_cast; rfl) α β

/-- First-step global optimality of $(\alpha_1, \beta_1) = (576 / 611, 95 / 144)$ for the repaired
Ishikawa VIM scheme at $T = 1, a = 2$. -/
theorem vimIshikawa_step1_global_min (x α β : ℝ) :
    residualSquareError 2
        (vimIshikawaSeq 2 (fun _ ↦ vimIshikawaOptAlpha1) (fun _ ↦ vimIshikawaOptBeta1) 1) x 1 ≤
      residualSquareError 2 (vimIshikawaSeq 2 (fun _ ↦ α) (fun _ ↦ β) 1) x 1 := by
  have h0 : ∀ g₁ g₂ : ℕ → ℝ, vimIshikawaPoly 2 g₁ g₂ 0 = polyOfRatList [1] := fun _ _ ↦ by
    rw [vimIshikawaPoly_zero, polyOfRatList_one]
  rw [residualSquareError_vimIshikawaSeq_one, residualSquareError_vimIshikawaSeq_one,
    vimIshikawaPoly_succ, vimIshikawaPoly_succ, h0, h0,
    show vimIshikawaOptAlpha1 = ((576 / 611 : ℚ) : ℝ) by rw [vimIshikawaOptAlpha1]; norm_num,
    show vimIshikawaOptBeta1 = ((95 / 144 : ℚ) : ℝ) by rw [vimIshikawaOptBeta1]; norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine vimIshikawa_step_min_of_inner [1]
    (7 / 3) (-9 / 8) (19 / 30) (-3 / 2) (2 / 3) (576 / 611) (95 / 144)
    ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) α β <;>
    · simp [ratVimResInner, ratIntegral01Aux, ratPolyMul, ratVimResPoly, ratListDerivAux,
        ratListSub, ratListNeg, ratListAdd, ratListSmul, ratVimPolyStep, ratVimPolyStepAux]
      norm_num

/-- Second-step global optimality of $(\alpha_2, \beta_2)$ for the repaired Ishikawa VIM scheme at
$T = 1, a = 2$. -/
theorem vimIshikawa_step2_global_min (x α β : ℝ) :
    residualSquareError 2
        (vimIshikawaSeq 2
          (fun n ↦ if n = 0 then vimIshikawaOptAlpha1 else vimIshikawaOptAlpha2)
          (fun n ↦ if n = 0 then vimIshikawaOptBeta1 else vimIshikawaOptBeta2) 2) x 1 ≤
      residualSquareError 2
        (vimIshikawaSeq 2 (fun n ↦ if n = 0 then vimIshikawaOptAlpha1 else α)
          (fun n ↦ if n = 0 then vimIshikawaOptBeta1 else β) 2) x 1 := by
  have hp1 : ∀ c d : ℝ, vimIshikawaPoly 2 (fun n ↦ if n = 0 then vimIshikawaOptAlpha1 else c)
      (fun n ↦ if n = 0 then vimIshikawaOptBeta1 else d) 1 = polyOfRatList ishLit1 := fun c d ↦
    (vimIshikawaPoly_congr_lt (fun k hk ↦ by simp [Nat.lt_one_iff.mp hk])
      (fun k hk ↦ by simp [Nat.lt_one_iff.mp hk])).trans vimIshikawaPoly_opt1_eq
  have ha : (if (1 : ℕ) = 0 then vimIshikawaOptAlpha1 else vimIshikawaOptAlpha2) =
      ((9078662845 / 9281904738 : ℚ) : ℝ) := by
    rw [ite_eq_right_iff.mpr (by decide), vimIshikawaOptAlpha2]; norm_num
  have hb : (if (1 : ℕ) = 0 then vimIshikawaOptBeta1 else vimIshikawaOptBeta2) =
      ((7659815598 / 9078662845 : ℚ) : ℝ) := by
    rw [ite_eq_right_iff.mpr (by decide), vimIshikawaOptBeta2]; norm_num
  rw [residualSquareError_vimIshikawaSeq_one, residualSquareError_vimIshikawaSeq_one]
  conv_lhs => rw [vimIshikawaPoly_succ, hp1 _ _, ha, hb]
  conv_rhs => rw [vimIshikawaPoly_succ, hp1 _ _]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine vimIshikawa_step_min_of_inner ishLit1
    (21914 / 39198705) (-1 / 746642) (70607 / 4233460140)
    (-3667 / 6719778) (-2929 / 235192230)
    (9078662845 / 9281904738) (7659815598 / 9078662845)
    ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) α β <;>
    · simp [ratVimResInner, ratIntegral01Aux, ratPolyMul, ratVimResPoly, ratListDerivAux,
        ratListSub, ratListNeg, ratListAdd, ratListSmul, ratVimPolyStep, ratVimPolyStepAux,
        ishLit1]; norm_num

/-- Third-step global optimality of $(\alpha_3, \beta_3)$ for the repaired Ishikawa VIM scheme at
$T = 1, a = 2$. -/
theorem vimIshikawa_step3_global_min (x α β : ℝ) :
    residualSquareError 2
        (vimIshikawaSeq 2 vimIshikawaOptAlphaParam vimIshikawaOptBetaParam 3) x 1 ≤
      residualSquareError 2
        (vimIshikawaSeq 2 (fun n ↦ if n < 2 then vimIshikawaOptAlphaParam n else α)
          (fun n ↦ if n < 2 then vimIshikawaOptBetaParam n else β) 3) x 1 := by
  have ha : vimIshikawaOptAlphaParam 2 =
      ((20226652335570117597991313142197356909087169631515760 /
        20564714752816893722800685562878168917407732297319723 : ℚ) : ℝ) := by
    rw [vimIshikawaOptAlphaParam, vimIshikawaOptAlpha3]; norm_num
  have hb : vimIshikawaOptBetaParam 2 =
      ((192291667693508146633550700196353437556768421320554 /
        252833154194626469974891414277466961363589620393947 : ℚ) : ℝ) := by
    rw [vimIshikawaOptBetaParam, vimIshikawaOptBeta3]; norm_num
  rw [residualSquareError_vimIshikawaSeq_one, residualSquareError_vimIshikawaSeq_one]
  conv_lhs => rw [vimIshikawaPoly_succ, vimIshikawaPoly_opt2_eq_of rfl rfl rfl rfl, ha, hb]
  conv_rhs => rw [vimIshikawaPoly_succ, vimIshikawaPoly_opt2_eq_of rfl rfl rfl rfl]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine vimIshikawa_step_min_of_inner ishLit2
    (7256826080592978480388 / 2755503702656131055382731835)
    (-20508321678768214453009 / 25730404945116734434101379200)
    (551911768103529220413574189 / 2086246963355009944651373926915200)
    (-6734155848298772323909 / 3377115649046571394475806020)
    (1175620270655963906284543 / 2006006695533663408318628775880)
    (20226652335570117597991313142197356909087169631515760 /
      20564714752816893722800685562878168917407732297319723)
    (192291667693508146633550700196353437556768421320554 /
      252833154194626469974891414277466961363589620393947)
    ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) α β <;>
    · simp [ratVimResInner, ratIntegral01Aux, ratPolyMul, ratVimResPoly, ratListDerivAux,
        ratListSub, ratListNeg, ratListAdd, ratListSmul, ratVimPolyStep, ratVimPolyStepAux,
        ishLit2]; norm_num

/-- Sharp upper bound $\mathcal{E}_{\mathrm{Ish}}(3, x, 1) < \mathrm{e}^{-2x} \cdot 5.1 \times
10^{-11}$ for the third-order optimal Ishikawa VIM scheme at $T = 1, a = 2$. -/
theorem vimIshikawa_opt3_res_lt (x : ℝ) :
    residualSquareError 2
        (vimIshikawaSeq 2 vimIshikawaOptAlphaParam vimIshikawaOptBetaParam 3) x 1 <
      Real.exp (-2 * x) * (5.1e-11 : ℝ) := by
  refine (vimIshikawa_step3_global_min x (98356 / 100000) (76055 / 100000)).trans_lt ?_
  rw [residualSquareError_vimIshikawaSeq_one]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  rw [vimIshikawaPoly_succ, vimIshikawaPoly_opt2_eq_of rfl rfl rfl rfl,
    show (if (2 : ℕ) < 2 then vimIshikawaOptAlphaParam 2 else (98356 / 100000 : ℝ)) =
      ((98356 / 100000 : ℚ) : ℝ) by norm_num,
    show (if (2 : ℕ) < 2 then vimIshikawaOptBetaParam 2 else (76055 / 100000 : ℝ)) =
      ((76055 / 100000 : ℚ) : ℝ) by norm_num,
    vimIshikawaPoly_step_rat ishLit2 (98356 / 100000) (76055 / 100000), vimResInner_polyOfRatList]
  set p := ratListAdd (ratListAdd ishLit2
      (ratListSmul (98356 / 100000) (ratListSub (ratVimPolyStep ishLit2) ishLit2)))
      (ratListSmul (98356 / 100000 * (76055 / 100000))
        (ratListSub (ratVimPolyStep (ratVimPolyStep ishLit2)) (ratVimPolyStep ishLit2)))
  have hbd : ratVimResInner p p < (51 / 10 ^ 12 : ℚ) := by
    simp [p, ratVimResInner, ratIntegral01Aux, ratPolyMul, ratVimResPoly, ratListDerivAux,
      ratListAdd, ratListSmul, ratListSub, ratListNeg, ratVimPolyStep, ratVimPolyStepAux,
      ishLit2]; norm_num
  exact (Rat.cast_lt (K := ℝ).mpr hbd).trans_eq (by norm_num)

/-- High-precision enclosure $0.367879441 < \mathrm{e}^{-1} < 0.367879442$. -/
theorem exp_neg_one_bounds :
    (367879441 / 1000000000 : ℝ) < Real.exp (-1) ∧
      Real.exp (-1) < (367879442 / 1000000000 : ℝ) := by
  have hlo : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 14
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  have hhi : Real.exp 1 < (2718281829 / 1000000000 : ℝ) := by
    have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) (n := 14) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb; linarith
  rw [Real.exp_neg]
  exact ⟨(lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)).mpr (by linarith),
    (inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)⟩

/-- Pointwise evaluation error bounds at $t = 1$ for the third-order optimal Ishikawa VIM
polynomial. -/
theorem vimIshikawa_opt3_err_bounds :
    (0 : ℝ) < |Real.exp (-1) -
        (vimIshikawaPoly 2 vimIshikawaOptAlphaParam vimIshikawaOptBetaParam 3).eval 1| ∧
      |Real.exp (-1) -
        (vimIshikawaPoly 2 vimIshikawaOptAlphaParam vimIshikawaOptBetaParam 3).eval 1| <
        (5e-7 : ℝ) := by
  rw [vimIshikawaPoly_succ, vimIshikawaPoly_opt2_eq_of rfl rfl rfl rfl]
  set tp := ratVimPolyStep ishLit2
  set d1 := ratListSub tp ishLit2
  set d2 := ratListSub (ratVimPolyStep tp) tp
  rw [← polyOfRatList_vimPolyStep, ← polyOfRatList_sub, ← polyOfRatList_vimPolyStep,
    ← polyOfRatList_sub]
  simp only [Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul]
  rw [polyOfRatList_eval_one ishLit2, polyOfRatList_eval_one d1, polyOfRatList_eval_one d2,
    show ratListEvalOne ishLit2 = 6271526666501 / 17013731384754 by
      simp [ratListEvalOne, ishLit2]; norm_num,
    show ratListEvalOne d1 = -2752514399 / 2835621897459 by
      simp [d1, tp, ratListEvalOne, ratListSub, ratListNeg, ratListAdd, ratVimPolyStep,
        ratVimPolyStepAux, ishLit2]; norm_num,
    show ratListEvalOne d2 = 33106692287 / 113424875898360 by
      simp [d2, tp, ratListEvalOne, ratListSub, ratListNeg, ratListAdd, ratVimPolyStep,
        ratVimPolyStepAux, ishLit2]; norm_num]
  obtain ⟨ha3_lo, ha3_hi⟩ := abs_lt.mp vimIshikawaOpt_approx.2.2.2.2.1
  obtain ⟨hb3_lo, hb3_hi⟩ := abs_lt.mp vimIshikawaOpt_approx.2.2.2.2.2
  rw [← show vimIshikawaOptAlphaParam 2 = vimIshikawaOptAlpha3 from rfl] at ha3_lo ha3_hi
  rw [← show vimIshikawaOptBetaParam 2 = vimIshikawaOptBeta3 from rfl] at hb3_lo hb3_hi
  have hab_lo := mul_le_mul (by linarith : (0.98355 : ℝ) ≤ vimIshikawaOptAlphaParam 2)
    (by linarith : (0.76054 : ℝ) ≤ vimIshikawaOptBetaParam 2) (by norm_num) (by linarith)
  have hab_hi := mul_le_mul (by linarith : vimIshikawaOptAlphaParam 2 ≤ (0.98357 : ℝ))
    (by linarith : vimIshikawaOptBetaParam 2 ≤ (0.76056 : ℝ)) (by linarith) (by norm_num)
  obtain ⟨he_lo, he_hi⟩ := exp_neg_one_bounds; push_cast
  have hsub_pos : 0 < Real.exp (-1) - ((6271526666501 / 17013731384754 : ℝ) +
      vimIshikawaOptAlphaParam 2 * (-2752514399 / 2835621897459 : ℝ) +
      vimIshikawaOptAlphaParam 2 * vimIshikawaOptBetaParam 2 *
        (33106692287 / 113424875898360 : ℝ)) := by nlinarith
  rw [abs_of_pos hsub_pos]; exact ⟨hsub_pos, by nlinarith⟩

/-- Pointwise evaluation error bounds at $t = 1$ for the third-order optimal Mann VIM
polynomial. -/
theorem vimMann_opt3_err_bounds :
    (3.5e-5 : ℝ) < |Real.exp (-1) - (vimMannPoly 2 vimMannOptParam 3).eval 1| ∧
      |Real.exp (-1) - (vimMannPoly 2 vimMannOptParam 3).eval 1| < (3.8e-5 : ℝ) := by
  rw [vimMannPoly_opt3_eq, polyOfRatList_eval_one mannLit3,
    show ratListEvalOne mannLit3 = 2108120290225 / 5729893281808 by
      simp [ratListEvalOne, mannLit3]; norm_num]
  obtain ⟨he_lo, he_hi⟩ := exp_neg_one_bounds; push_cast
  have hsub_pos : 0 < (2108120290225 / 5729893281808 : ℝ) - Real.exp (-1) := by linarith
  rw [abs_sub_comm, abs_of_pos hsub_pos]; exact ⟨by linarith, by linarith⟩

/-- The third-order optimal Ishikawa VIM temporal polynomial has strictly positive degree. -/
theorem vimIshikawaPoly_opt3_natDegree_pos :
    0 < (vimIshikawaPoly 2 vimIshikawaOptAlphaParam vimIshikawaOptBetaParam 3).natDegree := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have hc : (vimIshikawaPoly 2 vimIshikawaOptAlphaParam vimIshikawaOptBetaParam 3).coeff 1 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [vimIshikawaPoly_succ, vimIshikawaPoly_opt2_eq_of rfl rfl rfl rfl] at hc
  set P := polyOfRatList ishLit2
  have hP0 : P.coeff 0 = 1 := by simp [P, polyOfRatList_coeff, ishLit2, ratListGet]
  have hs1 : (vimPolyStep 2 P).coeff 1 = -1 := by rw [vimPolyStep_coeff_succ, hP0]; norm_num
  have hss1 : (vimPolyStep 2 (vimPolyStep 2 P)).coeff 1 = -1 := by
    rw [vimPolyStep_coeff_succ, vimPolyStep_coeff_zero]; norm_num
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, hs1, hss1, show P.coeff 1 = (-5664130328663 / 5671243794918 : ℝ) by
      simp [P, polyOfRatList_coeff, ishLit2, ratListGet]] at hc
  obtain ⟨hα_lo, _⟩ := abs_lt.mp vimIshikawaOpt_approx.2.2.2.2.1
  have hα_hi : vimIshikawaOptAlphaParam 2 < (1 : ℝ) := vimIshikawaOpt_alpha_lt_one.2.2
  rw [← show vimIshikawaOptAlphaParam 2 = vimIshikawaOptAlpha3 from rfl] at hα_lo
  nlinarith

private lemma vimIshikawaLiteral_step1_eq_poly (α β x t : ℝ) :
    vimIshikawaLiteralSeq 2 (fun _ ↦ α) (fun _ ↦ β) 1 x t =
      Real.exp (-x) * (polyOfRatList [1] + α • polyOfRatList [0, 1] +
        (α * β) • polyOfRatList [0, -2, -1 / 2]).eval t := by
  have hmid : vimIshikawaLiteralMid 2 (fun _ ↦ α) (fun _ ↦ β) 0 =
      fun y r ↦ Real.exp (-y) * (1 - β * r) := by
    ext y r
    have hpd : ∀ s : ℝ, nonlinearPDEOp 2 vimInit y s = Real.exp (-y) := fun s ↦ by
      rw [vimInit_def, show (fun y _ : ℝ ↦ initialProfile y) =
          fun y _ : ℝ ↦ Real.exp (-y) * (1 : ℝ) by ext; simp [initialProfile_apply],
        nonlinearPDEOp_separable 2 (hasDerivAt_const s (1 : ℝ)) y]; ring
    rw [vimIshikawaLiteralMid_apply, vimIshikawaLiteralSeq_zero_step, vimInit_apply,
      initialProfile_apply, intervalIntegral.integral_congr fun s _ ↦ hpd s,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hpde : ∀ s : ℝ, nonlinearPDEOp 2 (vimIshikawaLiteralMid 2 (fun _ ↦ α) (fun _ ↦ β) 0) x s =
      Real.exp (-x) * (1 - β - β * s) := fun s ↦ by
    rw [hmid]
    exact (nonlinearPDEOp_separable 2
      (by simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id s).const_mul β)) x).trans
      (by ring)
  have hint : (∫ s in (0 : ℝ)..t,
      nonlinearPDEOp 2 (vimIshikawaLiteralMid 2 (fun _ ↦ α) (fun _ ↦ β) 0) x s) =
      Real.exp (-x) * ((1 - β) * t - (β / 2) * t ^ 2) := by
    rw [intervalIntegral.integral_congr fun s _ ↦ hpde s, intervalIntegral.integral_const_mul]
    have hanti : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ (1 - β) * r - (β / 2) * r ^ 2)
        (1 - β - β * s) s := fun s ↦ by
      have hd1 : HasDerivAt (fun r : ℝ ↦ (1 - β) * r) (1 - β) s := by
        simpa using (hasDerivAt_id s).const_mul (1 - β)
      have hd2 : HasDerivAt (fun r : ℝ ↦ (β / 2) * r ^ 2) (β * s) s := by
        convert ((hasDerivAt_pow 2 s).const_mul (β / 2)) using 1; ring
      exact hd1.fun_sub hd2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hanti s)
      ((by fun_prop : Continuous fun s : ℝ ↦ 1 - β - β * s).intervalIntegrable 0 t)]; ring_nf
  rw [vimIshikawaLiteralSeq_succ, hint, hmid, vimIshikawaLiteralSeq_zero_step, vimInit_apply,
    initialProfile_apply]
  simp only [polyOfRatList, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X, smul_eq_mul]; norm_num; ring

private lemma vimIshikawaLiteral_step1_res_eq (x a b : ℝ) :
    residualSquareError 2 (vimIshikawaLiteralSeq 2 (fun _ ↦ a) (fun _ ↦ b) 1) x 1 =
      Real.exp (-2 * x) * vimResInner (polyOfRatList [1] + a • polyOfRatList [0, 1] +
        (a * b) • polyOfRatList [0, -2, -1 / 2])
        (polyOfRatList [1] + a • polyOfRatList [0, 1] +
          (a * b) • polyOfRatList [0, -2, -1 / 2]) := by
  rw [show vimIshikawaLiteralSeq 2 (fun _ ↦ a) (fun _ ↦ b) 1 = fun y s ↦
      Real.exp (-y) * (polyOfRatList [1] + a • polyOfRatList [0, 1] +
        (a * b) • polyOfRatList [0, -2, -1 / 2]).eval s from
      funext fun y ↦ funext fun s ↦ vimIshikawaLiteral_step1_eq_poly a b y s,
    residualSquareError_vimPoly_one]

/-- Counterexample for the literal printed Ishikawa VIM sign (`\eqref{eq:ramos_VIM_ishikawa}`):
first-step residual minimization yields negative outer parameter $\alpha_1 = -1336 / 611 < 0$ and
$\beta_1 = 95 / 334$. -/
theorem vimIshikawaLiteral_step1_neg_alpha (x α β : ℝ) :
    residualSquareError 2
        (vimIshikawaLiteralSeq 2 (fun _ ↦ -1336 / 611) (fun _ ↦ 95 / 334) 1) x 1 ≤
      residualSquareError 2 (vimIshikawaLiteralSeq 2 (fun _ ↦ α) (fun _ ↦ β) 1) x 1 := by
  let D₁ : Polynomial ℝ := polyOfRatList [0, 1]
  let D₂ : Polynomial ℝ := polyOfRatList [0, -2, -1 / 2]
  rw [vimIshikawaLiteral_step1_res_eq, vimIshikawaLiteral_step1_res_eq]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hg : vimResInner D₁ D₁ = 7 / 3 ∧ vimResInner D₁ D₂ = -139 / 24 ∧
      vimResInner D₂ D₂ = 217 / 15 ∧ vimResInner (polyOfRatList [1]) D₁ = 3 / 2 ∧
      vimResInner (polyOfRatList [1]) D₂ = -11 / 3 := by
    simp only [D₁, D₂, vimResInner_polyOfRatList]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · simp [ratVimResInner, ratIntegral01Aux, ratPolyMul, ratVimResPoly, ratListDerivAux,
          ratListAdd, ratListSmul]; norm_num
  refine vimResInner_ishikawa_step_min (polyOfRatList [1]) D₁ D₂ (αStar := -1336 / 611)
    (βStar := 95 / 334) (by rw [hg.1]; norm_num) (by rw [hg.1, hg.2.2.1, hg.2.1]; norm_num)
    (by rw [hg.2.2.2.1, hg.2.2.2.2, hg.1, hg.2.2.1, hg.2.1]; norm_num)
    (by rw [hg.2.2.2.1, hg.2.2.2.2, hg.1, hg.2.2.1, hg.2.1]; norm_num) α β

/-- The optimal outer parameter $\alpha_1^{\mathrm{lit}} = -1336 / 611$ for the literal printed
Ishikawa VIM sign differs from the reported optimal parameter `vimIshikawaOptAlpha1`. -/
theorem vimIshikawaLiteral_alpha1_ne_opt : (-1336 / 611 : ℝ) ≠ vimIshikawaOptAlpha1 := by
  rw [vimIshikawaOptAlpha1]; norm_num

/-- Under the literal printed Ishikawa VIM sign, the reported first-step parameters
`(vimIshikawaOptAlpha1, vimIshikawaOptBeta1)` fail to minimize the residual square error even
over positive parameters $\alpha, \beta \in (0, 1)$ (witnessed by `(1 / 2, 9 / 10)`). -/
theorem vimIshikawaLiteral_not_opt (x : ℝ) :
    ∃ α β : ℝ, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧
      residualSquareError 2 (vimIshikawaLiteralSeq 2 (fun _ ↦ α) (fun _ ↦ β) 1) x 1 <
        residualSquareError 2
          (vimIshikawaLiteralSeq 2 (fun _ ↦ vimIshikawaOptAlpha1)
            (fun _ ↦ vimIshikawaOptBeta1) 1) x 1 := by
  refine ⟨1 / 2, 9 / 10, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [vimIshikawaLiteral_step1_res_eq, vimIshikawaLiteral_step1_res_eq]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num,
    show (9 / 10 : ℝ) = ((9 / 10 : ℚ) : ℝ) by norm_num,
    show vimIshikawaOptAlpha1 = ((576 / 611 : ℚ) : ℝ) by rw [vimIshikawaOptAlpha1]; norm_num,
    show vimIshikawaOptBeta1 = ((95 / 144 : ℚ) : ℝ) by rw [vimIshikawaOptBeta1]; norm_num]
  simp_rw [← Rat.cast_mul, ← polyOfRatList_smul, ← polyOfRatList_add, vimResInner_polyOfRatList]
  exact Rat.cast_lt.mpr (by
    simp [ratVimResInner, ratIntegral01Aux, ratPolyMul, ratVimResPoly, ratListDerivAux,
      ratListAdd, ratListSmul]; norm_num)

end Papers.arxiv_2207_08632
