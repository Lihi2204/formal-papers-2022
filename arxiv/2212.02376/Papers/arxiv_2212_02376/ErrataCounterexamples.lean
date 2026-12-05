module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiwen Qiu, Yining Li, Zhuqing Liu,
   Prashant Khanduri, Jia Liu, Ness B. Shroff, Elizabeth Serena Bentley, Kurt Turck, "DIAMOND:
   Taming Sample and Communication Complexities in Decentralized Bilevel Optimization",
   arXiv:2212.02376 (v1), https://arxiv.org/abs/2212.02376. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02376.HypergradientBounds

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples Documenting Literal Printed Discrepancies (`arXiv:2212.02376v1`)

Machine-checked counterexamples witnessing the four mathematical discrepancies in
`Sec5_ConvergenceAnalysis.tex` documented in
`README.md#formalization-notes`, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_02376.counterexample_asmp_lo_squared_bound`: refutes the literal
  squared Hessian bound `‖∇²_{xy} g_i‖² ≤ C_{g_{xy}}` in `Assumption \ref{asmp_lo}` item 5
  (`Sec5_ConvergenceAnalysis.tex:80`) against Lemma 1's `L_y = C_{g_{xy}} / μ_g`.
* `Papers.arxiv_2212_02376.counterexample_lemma_lip_sg_unrooted`: refutes the literal
  unrooted `L_K` formula in `Lemma \ref{lemma_Lip_sg}` (`Sec5_ConvergenceAnalysis.tex:116-127`).
* `Papers.arxiv_2212_02376.counterexample_printed_cBarU_zero_denom`: shows the literal printed
  `\bar{c}_u = min{1/(48 L_K²), 1/(3 \bar{c}_η)}` makes the denominator of `c_η` vanish in
  `Theorem \ref{thm1}` (`Sec5_ConvergenceAnalysis.tex:144,149`).
* `Papers.arxiv_2212_02376.counterexample_printed_cBeta_potential_descent`: refutes the literal
  printed `\bar{c}_y` and `c_β` formulas (with `L_f` instead of `L_f²`) in
  `Theorem \ref{thm1}` and `Lemma \ref{lemma:descent_potential_function}`
  (`Sec5_ConvergenceAnalysis.tex:143,149,293-304`).

## Source correspondence

Anchored to compiled `arXiv:2212.02376v1`:

* `Sec5_ConvergenceAnalysis.tex:80` (`\label{asmp_lo}` item 5):
  `counterexample_asmp_lo_squared_bound`.
* `Sec5_ConvergenceAnalysis.tex:116-127` (`\label{lemma_Lip_sg}`, Lemma 2):
  `counterexample_lemma_lip_sg_unrooted`.
* `Sec5_ConvergenceAnalysis.tex:143-152` (`\label{thm1}`, Theorem 1) and `293-304`
  (`\label{lemma:descent_potential_function}`, Lemma 9):
  `counterexample_printed_cBarU_zero_denom`, `counterexample_printed_cBeta_potential_descent`.
-/

public section

open MeasureTheory Set Optimization.Bilevel PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2212_02376

/-! ### 1. Private Scalar Calculus and `WithLp 2` Norm Helpers -/

section Helpers

private lemma abs_fst_le_withLp_two' (x y : ℝ) : |x| ≤ ‖WithLp.toLp 2 (x, y)‖ := by
  have hsq : |x| ^ 2 ≤ ‖WithLp.toLp 2 (x, y)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2
    linarith [sq_nonneg ‖y‖]
  nlinarith [abs_nonneg x, norm_nonneg (WithLp.toLp 2 (x, y))]

private lemma abs_snd_le_withLp_two' (x y : ℝ) : |y| ≤ ‖WithLp.toLp 2 (x, y)‖ := by
  have hsq : |y| ^ 2 ≤ ‖WithLp.toLp 2 (x, y)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2
    linarith [sq_nonneg ‖x‖]
  nlinarith [abs_nonneg y, norm_nonneg (WithLp.toLp 2 (x, y))]

private lemma hasGradientAt_of_hasDerivAt' {f : ℝ → ℝ} {d x : ℝ}
    (hd : HasDerivAt f d x) : HasGradientAt f d x := by
  refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr ?_
  convert hd.hasFDerivAt using 1
  ext; simp

private lemma hasDerivAt_of_hasGradientAt' {f : ℝ → ℝ} {d x : ℝ}
    (hg : HasGradientAt f d x) : HasDerivAt f d x := by
  rw [hasDerivAt_iff_hasFDerivAt]
  convert hasGradientAt_iff_hasFDerivAt_innerSL.mp hg using 1
  ext; simp

private lemma partialGradX_of_hasDerivAt' {f : ℝ → ℝ → ℝ} {x y d : ℝ}
    (hd : HasDerivAt (fun x' ↦ f x' y) d x) :
    partialGradX f x y = d := by
  rw [partialGradX_apply]
  exact (hasGradientAt_of_hasDerivAt' hd).gradient

private lemma partialGradY_of_hasDerivAt' {f : ℝ → ℝ → ℝ} {x y d : ℝ}
    (hd : HasDerivAt (f x) d y) :
    partialGradY f x y = d := by
  rw [partialGradY_apply]
  exact (hasGradientAt_of_hasDerivAt' hd).gradient

private lemma partialHessXY_of_deriv' {g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {x y d : ℝ}
    (hgrad : ∀ x', gradient (g x') y = φ x') (hd : HasDerivAt φ d x) :
    partialHessXY g x y = d • ContinuousLinearMap.id ℝ ℝ := by
  rw [partialHessXY_apply, show (fun x' ↦ gradient (g x') y) = φ from funext hgrad]
  have hfd : fderiv ℝ φ x = d • ContinuousLinearMap.id ℝ ℝ := by
    rw [hd.hasFDerivAt.fderiv]
    ext; simp
  rw [hfd, map_smul, ContinuousLinearMap.adjoint_id]

private lemma partialHessYY_of_deriv' {g : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {x y d : ℝ}
    (hgrad : ∀ y', gradient (g x) y' = ψ y') (hd : HasDerivAt ψ d y) :
    partialHessYY g x y = d • ContinuousLinearMap.id ℝ ℝ := by
  rw [partialHessYY_apply, show gradient (g x) = ψ from funext hgrad]
  rw [hd.hasFDerivAt.fderiv]
  ext; simp

private lemma contDiff_withLp_of_prod' {n : WithTop ℕ∞} {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (fun z : WithLp 2 (ℝ × ℝ) ↦ φ (z.fst, z.snd)) :=
  hφ.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff

end Helpers

/-! ### 2. Counterexample 1: Squared Mixed-Hessian Bound in `Assumption \ref{asmp_lo}` -/

/-- Counterexample showing that `LowerLevelAssumptionVerbatim` (`‖∇²_{xy} g_i‖² ≤ C_{g_{xy}}`,
`Sec5_ConvergenceAnalysis.tex:80`) does not imply Lemma 1's `L_y = C_{g_{xy}} / μ_g` Lipschitz
bound on `y_i*(x)` (nor `LowerLevelAssumption`): taking `g(x, y) = y² / 2 - (1 / 2) x y` and
`C_{g_{xy}} = 1 / 4` satisfies `LowerLevelAssumptionVerbatim`, yet
`‖y*(1) - y*(0)‖ = 1 / 2 > 1 / 4 = L_y ‖1 - 0‖`. -/
theorem counterexample_asmp_lo_squared_bound :
    ∃ (P : DecentralizedBilevelProblem (Fin 1) ℝ ℝ) (pm : BilevelParams),
      pm.C_gxy = 1 / 4 ∧ LowerLevelAssumptionVerbatim P.g pm ∧
        ¬ LowerLevelAssumption P.g pm ∧
        ∃ x₁ x₂ : ℝ, pm.L_y * ‖x₁ - x₂‖ < ‖P.yStar 0 x₁ - P.yStar 0 x₂‖ := by
  let P : DecentralizedBilevelProblem (Fin 1) ℝ ℝ :=
    { f := fun _ _ _ ↦ 0, g := fun _ x y ↦ y ^ 2 / 2 - (1 / 2 : ℝ) * x * y }
  let pm : BilevelParams :=
    { L_fx := 0, L_fy := 0, C_fy := 0, μ_g := 1, L_g := 2,
      L_gxy := 0, L_gyy := 0, C_gxy := 1 / 4, σ_f := 0, σ_g := 0 }
  have hgradY : ∀ x y : ℝ, partialGradY (P.g 0) x y = y - (1 / 2 : ℝ) * x := fun x y ↦ by
    refine partialGradY_of_hasDerivAt' ?_
    have h1 : HasDerivAt (fun y' : ℝ ↦ y' ^ 2 / 2) y y := by
      simpa using ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y' : ℝ ↦ (1 / 2 : ℝ) * x * y') ((1 / 2 : ℝ) * x) y := by
      simpa only [mul_one] using (hasDerivAt_id' y).const_mul ((1 / 2 : ℝ) * x)
    exact h1.fun_sub h2
  have hhessXY : ∀ x y : ℝ,
      partialHessXY (P.g 0) x y = (-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := fun x y ↦ by
    refine partialHessXY_of_deriv' (fun x' ↦ by rw [← partialGradY_apply, hgradY]) ?_
    have hd : HasDerivAt (fun x' : ℝ ↦ (1 / 2 : ℝ) * x') (1 / 2 : ℝ) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (1 / 2 : ℝ)
    convert (hasDerivAt_const x y).fun_sub hd using 1
    ring
  have hhessYY : ∀ x y : ℝ,
      partialHessYY (P.g 0) x y = (1 : ℝ) • ContinuousLinearMap.id ℝ ℝ := fun x y ↦ by
    refine partialHessYY_of_deriv' (fun y' ↦ by rw [← partialGradY_apply, hgradY]) ?_
    exact (hasDerivAt_id' y).sub_const ((1 / 2 : ℝ) * x)
  have hloV : LowerLevelAssumptionVerbatim P.g pm := by
    refine ⟨by norm_num [pm], by norm_num [pm], by norm_num [pm], by norm_num [pm],
      by norm_num [pm], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine contDiff_withLp_of_prod' (φ := fun p : ℝ × ℝ ↦
        p.2 ^ 2 / 2 - (1 / 2 : ℝ) * p.1 * p.2) ?_
      fun_prop
    · intro i x₁ y₁ x₂ y₂
      fin_cases i
      rw [hgradY, hgradY, Real.norm_eq_abs]
      have heq : y₁ - 1 / 2 * x₁ - (y₂ - 1 / 2 * x₂) = (y₁ - y₂) - 1 / 2 * (x₁ - x₂) := by ring
      rw [heq]
      calc |(y₁ - y₂) - 1 / 2 * (x₁ - x₂)|
          ≤ |y₁ - y₂| + |1 / 2 * (x₁ - x₂)| := abs_sub _ _
        _ = |y₁ - y₂| + 1 / 2 * |x₁ - x₂| := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        _ ≤ ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ +
            1 / 2 * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ :=
            add_le_add (abs_snd_le_withLp_two' _ _)
              (mul_le_mul_of_nonneg_left (abs_fst_le_withLp_two' _ _) (by norm_num))
        _ ≤ pm.L_g * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ := by
            dsimp [pm]
            linarith [norm_nonneg (WithLp.toLp 2 (x₁ - x₂, y₁ - y₂))]
    · intro i x
      fin_cases i
      refine strongConvexOn_of_deriv2_ge convex_univ
        (g := fun y' ↦ y' - (1 / 2 : ℝ) * x) (g' := fun _ ↦ 1)
        (fun y _ ↦ ?_) (fun y _ ↦ ?_) (fun _ _ ↦ by norm_num [pm])
      · have hdiff : DifferentiableAt ℝ (P.g 0 x) y := by dsimp [P]; fun_prop
        have hg : HasGradientAt (P.g 0 x) (gradient (P.g 0 x) y) y := hdiff.hasGradientAt
        rw [← partialGradY_apply, hgradY] at hg
        exact hasDerivAt_of_hasGradientAt' hg
      · exact (hasDerivAt_id' y).sub_const ((1 / 2 : ℝ) * x)
    · intro i x₁ y₁ x₂ y₂
      fin_cases i
      rw [hhessXY, hhessXY]; simp [pm]
    · intro i x₁ y₁ x₂ y₂
      fin_cases i
      rw [hhessYY, hhessYY]; simp [pm]
    · intro i x y
      fin_cases i
      rw [hhessXY, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
      norm_num [pm]
  have hyStar : ∀ x : ℝ, P.yStar 0 x = x / 2 := fun x ↦ by
    classical
    have hmin : IsMinOn (P.g 0 x) univ (x / 2) := fun y _ ↦ by
      dsimp [P]; nlinarith [sq_nonneg (y - x / 2)]
    have hex : ∃ y : ℝ, IsMinOn (P.g 0 x) univ y := ⟨x / 2, hmin⟩
    have hys : IsMinOn (P.g 0 x) univ (P.yStar 0 x) := by
      simp only [DecentralizedBilevelProblem.yStar_def, lowerArgMin_def, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    have hle : P.g 0 x (P.yStar 0 x) ≤ P.g 0 x (x / 2) := hys (mem_univ _)
    have hsq : (1 / 2 : ℝ) * (P.yStar 0 x - x / 2) ^ 2 ≤ 0 := by
      dsimp [P] at hle; linarith
    have hsq0 : (P.yStar 0 x - x / 2) ^ 2 = 0 := by nlinarith [sq_nonneg (P.yStar 0 x - x / 2)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hnot : ¬ LowerLevelAssumption P.g pm := fun hlo ↦ by
    have hb := hlo.bound_hessXY 0 0 0
    rw [hhessXY, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs] at hb
    norm_num [pm] at hb
  refine ⟨P, pm, rfl, hloV, hnot, 1, 0, ?_⟩
  rw [hyStar 1, hyStar 0, BilevelParams.L_y_def, argMinLipConst_apply]
  norm_num [pm]

/-! ### 3. Counterexample 2: Unrooted `L_K` Formula in `Lemma \ref{lemma_Lip_sg}` -/

/-- Counterexample showing that the literal unrooted `L_K` expression in `Lemma \ref{lemma_Lip_sg}`
(`Sec5_ConvergenceAnalysis.tex:116-127`, corresponding to `pm.L_K_sq K`) fails to bound the
expected Lipschitz increment of `∇̂ f_i` even when every assumption holds: taking
`f(x, y) = (1 / 8) x²` and `g(x, y) = y² / 2 - x y` with `L_{fx} = 1 / 4`, `L_{fy} = C_{fy} = 0`
gives `pm.L_K_sq 1 = 1 / 8`, whereas `𝔼[‖∇̂ f(1, 0) - ∇̂ f(0, 0)‖] = 1 / 4 > 1 / 8`. -/
theorem counterexample_lemma_lip_sg_unrooted :
    ∃ (P : DecentralizedBilevelProblem (Fin 1) ℝ ℝ)
      (π_f : Fin 1 → Measure (Fin 1)) (π_g : Fin 1 → Measure (Fin 1))
      (fStoch : Fin 1 → Fin 1 → ℝ → ℝ → ℝ) (gStoch : Fin 1 → Fin 1 → ℝ → ℝ → ℝ)
      (pm : BilevelParams),
      UpperLevelAssumption P.f pm ∧ LowerLevelAssumption P.g pm ∧ pm.μ_g < pm.L_g ∧
        StochasticBilevelOracle P π_f π_g fStoch gStoch ∧
        StochasticObjAssumption fStoch gStoch pm ∧
        StochasticGradAssumption P π_f π_g fStoch gStoch pm 1 ∧
        ∃ x₁ y₁ x₂ y₂ : ℝ,
          pm.L_K_sq 1 * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) <
            ∫ s, ‖neumannHypergradEst (fStoch 0) (gStoch 0) pm.L_g 1 x₁ y₁ s -
                neumannHypergradEst (fStoch 0) (gStoch 0) pm.L_g 1 x₂ y₂ s‖
              ∂neumannSampleMeasure (π_f 0) (π_g 0) 1 := by
  let P : DecentralizedBilevelProblem (Fin 1) ℝ ℝ :=
    { f := fun _ x _ ↦ (1 / 8 : ℝ) * x ^ 2, g := fun _ x y ↦ y ^ 2 / 2 - x * y }
  let π_f : Fin 1 → Measure (Fin 1) := fun _ ↦ uniformFinMeasure 1
  let π_g : Fin 1 → Measure (Fin 1) := fun _ ↦ uniformFinMeasure 1
  let fStoch : Fin 1 → Fin 1 → ℝ → ℝ → ℝ := fun i _ x y ↦ P.f i x y
  let gStoch : Fin 1 → Fin 1 → ℝ → ℝ → ℝ := fun i _ x y ↦ P.g i x y
  let pm : BilevelParams :=
    { L_fx := 1 / 4, L_fy := 0, C_fy := 0, μ_g := 1, L_g := 2,
      L_gxy := 0, L_gyy := 0, C_gxy := 1, σ_f := 0, σ_g := 0 }
  have hfX_P : ∀ x y : ℝ, partialGradX (P.f 0) x y = (1 / 4 : ℝ) * x := fun x y ↦ by
    refine partialGradX_of_hasDerivAt' ?_
    have hd : HasDerivAt (fun x' : ℝ ↦ (1 / 8 : ℝ) * x' ^ 2) ((1 / 4 : ℝ) * x) x :=
      ((hasDerivAt_pow 2 x).const_mul (1 / 8 : ℝ)).congr_deriv (by ring)
    exact hd
  have hfX : ∀ (ξ : Fin 1) (x y : ℝ), partialGradX (fStoch 0 ξ) x y = (1 / 4 : ℝ) * x :=
    fun _ ↦ hfX_P
  have hfY_P : ∀ x y : ℝ, partialGradY (P.f 0) x y = 0 := fun x y ↦ by
    refine partialGradY_of_hasDerivAt' ?_
    simpa only [P] using hasDerivAt_const y ((1 / 8 : ℝ) * x ^ 2)
  have hfY : ∀ (ξ : Fin 1) (x y : ℝ), partialGradY (fStoch 0 ξ) x y = 0 := fun _ ↦ hfY_P
  have hgY_P : ∀ x y : ℝ, partialGradY (P.g 0) x y = y - x := fun x y ↦ by
    refine partialGradY_of_hasDerivAt' ?_
    have hfun : P.g 0 x = fun y' : ℝ ↦ y' ^ 2 / 2 - x * y' := rfl
    rw [hfun]
    have h1 : HasDerivAt (fun y' : ℝ ↦ y' ^ 2 / 2) y y := by
      simpa using ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y' : ℝ ↦ x * y') x y := by
      simpa only [mul_one] using (hasDerivAt_id' y).const_mul x
    exact h1.fun_sub h2
  have hgY : ∀ (ζ : Fin 1) (x y : ℝ), partialGradY (gStoch 0 ζ) x y = y - x := fun _ ↦ hgY_P
  have hgXY_P : ∀ x y : ℝ,
      partialHessXY (P.g 0) x y = (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ := fun x y ↦ by
    refine partialHessXY_of_deriv' (fun x' ↦ by rw [← partialGradY_apply, hgY_P]) ?_
    convert (hasDerivAt_const x y).fun_sub (hasDerivAt_id' x) using 1
    ring
  have hgXY : ∀ (ζ : Fin 1) (x y : ℝ),
      partialHessXY (gStoch 0 ζ) x y = (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ := fun _ ↦ hgXY_P
  have hgYY_P : ∀ x y : ℝ,
      partialHessYY (P.g 0) x y = (1 : ℝ) • ContinuousLinearMap.id ℝ ℝ := fun x y ↦ by
    refine partialHessYY_of_deriv' (fun y' ↦ by rw [← partialGradY_apply, hgY_P]) ?_
    exact (hasDerivAt_id' y).sub_const x
  have hgYY : ∀ (ζ : Fin 1) (x y : ℝ),
      partialHessYY (gStoch 0 ζ) x y = (1 : ℝ) • ContinuousLinearMap.id ℝ ℝ := fun _ ↦ hgYY_P
  have hup : UpperLevelAssumption P.f pm := by
    refine ⟨by norm_num [pm], by norm_num [pm], by norm_num [pm], ?_, ?_, ?_, ?_⟩
    · intro i; refine contDiff_withLp_of_prod' (φ := fun p : ℝ × ℝ ↦ (1 / 8 : ℝ) * p.1 ^ 2) ?_
      fun_prop
    · intro i x₁ y₁ x₂ y₂
      fin_cases i
      rw [hfX_P, hfX_P, Real.norm_eq_abs, show (1 / 4 : ℝ) * x₁ - (1 / 4 : ℝ) * x₂ =
        (1 / 4 : ℝ) * (x₁ - x₂) by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      dsimp [pm]
      exact mul_le_mul_of_nonneg_left (abs_fst_le_withLp_two' _ _) (by norm_num)
    · intro i x₁ y₁ x₂ y₂
      fin_cases i
      rw [hfY_P, hfY_P]; simp [pm]
    · intro i x y
      fin_cases i
      rw [hfY_P]; simp [pm]
  have hlo : LowerLevelAssumption P.g pm := by
    refine ⟨by norm_num [pm], by norm_num [pm], by norm_num [pm], by norm_num [pm],
      by norm_num [pm], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; refine contDiff_withLp_of_prod' (φ := fun p : ℝ × ℝ ↦ p.2 ^ 2 / 2 - p.1 * p.2) ?_
      fun_prop
    · intro i x₁ y₁ x₂ y₂
      fin_cases i
      rw [hgY_P, hgY_P, Real.norm_eq_abs, show y₁ - x₁ - (y₂ - x₂) = (y₁ - y₂) - (x₁ - x₂) by ring]
      calc |(y₁ - y₂) - (x₁ - x₂)| ≤ |y₁ - y₂| + |x₁ - x₂| := abs_sub _ _
        _ ≤ ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ + ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ :=
            add_le_add (abs_snd_le_withLp_two' _ _) (abs_fst_le_withLp_two' _ _)
        _ = pm.L_g * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ := by dsimp [pm]; ring
    · intro i x
      fin_cases i
      refine strongConvexOn_of_deriv2_ge convex_univ (g := fun y' ↦ y' - x) (g' := fun _ ↦ 1)
        (fun y _ ↦ ?_) (fun y _ ↦ ?_) (fun _ _ ↦ by norm_num [pm])
      · have hdiff : DifferentiableAt ℝ (P.g 0 x) y := by dsimp [P]; fun_prop
        have hg : HasGradientAt (P.g 0 x) (gradient (P.g 0 x) y) y := hdiff.hasGradientAt
        rw [← partialGradY_apply, hgY_P] at hg
        exact hasDerivAt_of_hasGradientAt' hg
      · exact (hasDerivAt_id' y).sub_const x
    · intro i x₁ y₁ x₂ y₂
      fin_cases i
      rw [hgXY_P, hgXY_P]; simp [pm]
    · intro i x₁ y₁ x₂ y₂
      fin_cases i
      rw [hgYY_P, hgYY_P]; simp [pm]
    · intro i x y
      fin_cases i
      rw [hgXY_P, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
      norm_num [pm]
  have hprobF : ∀ i, IsProbabilityMeasure (π_f i) := fun _ ↦ by dsimp [π_f]; infer_instance
  have hprobG : ∀ i, IsProbabilityMeasure (π_g i) := fun _ ↦ by dsimp [π_g]; infer_instance
  have horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch := by
    refine ⟨hprobF, hprobG,
      fun i _ _ ↦ by have := hprobF i; exact Integrable.of_finite,
      fun i _ _ ↦ by have := hprobF i; exact Integrable.of_finite,
      fun i _ _ ↦ by have := hprobG i; exact Integrable.of_finite,
      fun i _ _ ↦ by have := hprobG i; exact Integrable.of_finite,
      fun i _ _ ↦ by have := hprobG i; exact Integrable.of_finite,
      ?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro i x y
      fin_cases i
      simp [π_f, π_g, fStoch, gStoch]
  have hsf : StochasticObjAssumption fStoch gStoch pm :=
    ⟨fun _ ↦ hup, fun _ ↦ hlo⟩
  have hest_eq : ∀ (x y : ℝ) (s : NeumannSample (Fin 1) (Fin 1) 1),
      neumannHypergradEst (fStoch 0) (gStoch 0) pm.L_g 1 x y s = (1 / 4 : ℝ) * x := fun x y s ↦ by
    rw [neumannHypergradEst_apply, hfX s.1, hfY s.1]
    simp
  have hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm 1 := by
    refine ⟨by norm_num [pm], by norm_num [pm],
      fun _ _ _ ↦ Integrable.of_finite, ?_, fun _ _ _ ↦ Integrable.of_finite, ?_⟩
    · intro i x y
      rw [Fin.eq_zero i]
      have hb : biasVec P π_f π_g fStoch gStoch pm.L_g 1 0 x y = 0 := by
        have := hprobF 0; have := hprobG 0
        rw [biasVec_apply, surrogateHypergrad_apply]
        simp_rw [hest_eq]
        rw [integral_const, probReal_univ, one_smul, hfX_P, hfY_P]
        simp
      have hsub0 : (fun s : NeumannSample (Fin 1) (Fin 1) 1 ↦
          ‖neumannHypergradEst (fStoch 0) (gStoch 0) pm.L_g 1 x y s -
            surrogateHypergrad (P.f 0) (P.g 0) x y -
            biasVec P π_f π_g fStoch gStoch pm.L_g 1 0 x y‖ ^ 2) = fun _ ↦ 0 :=
        funext fun s ↦ by
          rw [hb, sub_zero, hest_eq, surrogateHypergrad_apply, hfX_P, hfY_P]
          simp
      rw [hsub0]
      simp [pm]
    · intro i x y
      rw [Fin.eq_zero i]
      have h0 : (fun ζ : Fin 1 ↦
          ‖partialGradY (gStoch 0 ζ) x y - partialGradY (P.g 0) x y‖ ^ 2) = fun _ ↦ 0 :=
        funext fun _ ↦ by rw [sub_self, norm_zero, zero_pow two_ne_zero]
      rw [h0]
      simp [pm]
  refine ⟨P, π_f, π_g, fStoch, gStoch, pm, hup, hlo, by norm_num [pm], horacle, hsf, hsg,
    1, 0, 0, 0, ?_⟩
  have := isProbabilityMeasure_neumannSampleMeasure (π_f 0) (π_g 0) 1
  simp_rw [hest_eq]
  rw [integral_const, probReal_univ, one_smul, BilevelParams.L_K_sq_def, neumannLipSqConst_apply]
  norm_num [pm]

/-! ### 4. Counterexample 3: Vanishing Denominator from Printed `\bar{c}_u` -/

/-- Counterexample showing that the literal printed weight
`\bar{c}_u = min{1/(48 L_K²), 1/(3 \bar{c}_η)}` (`Sec5_ConvergenceAnalysis.tex:149`) always equals
`1 / (3 \bar{c}_η)` whenever `1 ≤ m` and `0 < L_K²`, making the denominator factor
`1 - 3 \bar{c}_u \bar{c}_η` in `c_η` (`Sec5_ConvergenceAnalysis.tex:144`) vanish identically. -/
theorem counterexample_printed_cBarU_zero_denom (pm : BilevelParams) (m K : ℕ)
    (hm : 1 ≤ m) (hLK : 0 < pm.L_K_sq K) :
    pm.printedCBarU m K = 1 / (3 * pm.cBarEta m K) ∧
      1 - 3 * pm.printedCBarU m K * pm.cBarEta m K = 0 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have heta_ge : 160 * pm.L_K_sq K ≤ pm.cBarEta m K := by
    have h1 : 160 * pm.L_K_sq K ≤ 160 * pm.L_K_sq K * (m : ℝ) := by
      nlinarith
    have h2 : 160 * pm.L_K_sq K * (m : ℝ) ≤ pm.cBarEta m K := by
      rw [BilevelParams.cBarEta_def]
      exact (le_max_left _ _).trans (le_max_right _ _)
    exact h1.trans h2
  have heta_pos : 0 < pm.cBarEta m K := by linarith
  have h3eta_ge : 48 * pm.L_K_sq K ≤ 3 * pm.cBarEta m K := by linarith
  have hinv_le : 1 / (3 * pm.cBarEta m K) ≤ 1 / (48 * pm.L_K_sq K) :=
    one_div_le_one_div_of_le (by positivity) h3eta_ge
  have hmin : pm.printedCBarU m K = 1 / (3 * pm.cBarEta m K) := by
    rw [BilevelParams.printedCBarU_def]
    exact min_eq_right hinv_le
  refine ⟨hmin, ?_⟩
  rw [hmin]
  field_simp [heta_pos.ne']
  ring

/-! ### 5. Counterexample 4: Printed `\bar{c}_y` and `c_β` Violate Potential Descent -/

/-- Counterexample showing that substituting the literal printed `\bar{c}_y` and `c_β` formulas
(missing the square on `L_f`, `Sec5_ConvergenceAnalysis.tex:143,149`) invalidates the potential
descent inequality in `Lemma \ref{lemma:descent_potential_function}`
(`Sec5_ConvergenceAnalysis.tex:293-304`): even under all hypotheses of Theorem 1 (including
`α_0 ≤ α_max`, `c_β^{printed} α_0 ≤ 1 / (μ_g + L_g)`, and `ω ≥ 2`), the printed potential drops
by strictly less than the RHS descent target. -/
theorem counterexample_printed_cBeta_potential_descent :
    ∃ (P : DecentralizedBilevelProblem (Fin 1) ℝ ℝ) (net : ConsensusNetwork (Fin 1))
      (π_f : Fin 1 → Measure (Fin 1)) (π_g : Fin 1 → Measure (Fin 1))
      (fStoch : Fin 1 → Fin 1 → ℝ → ℝ → ℝ) (gStoch : Fin 1 → Fin 1 → ℝ → ℝ → ℝ)
      (pm : BilevelParams) (K : ℕ) (_ : NeZero K) (ω_shift : ℝ)
      (sched : DiamondSchedule) (init : DiamondInit (Fin 1) ℝ ℝ),
      UpperLevelAssumption P.f pm ∧ LowerLevelAssumption P.g pm ∧ pm.μ_g < pm.L_g ∧
        StochasticBilevelOracle P π_f π_g fStoch gStoch ∧
        StochasticObjAssumption fStoch gStoch pm ∧
        StochasticGradAssumption P π_f π_g fStoch gStoch pm K ∧
        2 ≤ ω_shift ∧ sched.α 0 ≤ pm.alphaMax 1 K net.lam ∧
        sched.β 0 ≤ (pm.μ_g + pm.L_g)⁻¹ ∧
        sched.α 0 = alphaSeq ω_shift 0 ∧ sched.β 0 = pm.printedCBeta 1 * alphaSeq ω_shift 0 ∧
        let st0 := diamondIter net fStoch gStoch pm.L_g K sched init
        let printedW (t : ℕ) (st : DiamondState (Fin 1) ℝ ℝ) : ℝ :=
          P.globalUpperObj (Matrix.consensusMean st.x) +
            pm.printedCBarY 1 * ‖st.y - P.yStarStack st.x‖ ^ 2 +
            cBarX net.lam (alphaSeq ω_shift t) *
              ‖st.x - Matrix.consensusBroadcast (Matrix.consensusMean st.x)‖ ^ 2 +
            pm.cBarU 1 K *
              ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2 +
            ‖errF P π_f π_g fStoch gStoch pm.L_g K st‖ ^ 2 /
              (pm.cBarEta 1 K * alphaSeq ω_shift ((t : ℤ) - 1)) +
            ‖errG P st‖ ^ 2 /
              (pm.cBarGamma 1 * alphaSeq ω_shift ((t : ℤ) - 1))
        (∫ ω, (-(sched.α 0 / 2) *
            ‖gradient P.globalUpperObj (Matrix.consensusMean (st0 ω 0).x)‖ ^ 2 -
            (2 * pm.L_f ^ 2 / 1) * sched.α 0 * ‖P.yStarStack (st0 ω 0).x - (st0 ω 0).y‖ ^ 2 -
            (1 / (1 - net.lam)) *
              ‖(st0 ω 0).x - Matrix.consensusBroadcast (Matrix.consensusMean (st0 ω 0).x)‖ ^ 2 +
            (2 * sched.α 0 / 1) * ∑ i : Fin 1, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
              ((st0 ω 0).x i) ((st0 ω 0).y i)‖ ^ 2 +
            2 * 1 * sched.η 1 ^ 2 / (pm.cBarEta 1 K * sched.α 0) * pm.σ_f ^ 2 +
            2 * 1 * sched.γ 1 ^ 2 / (pm.cBarGamma 1 * sched.α 0) * pm.σ_g ^ 2 +
            3 * pm.cBarU 1 K * 1 * sched.η 1 ^ 2 / sched.α 0 * pm.σ_f ^ 2)
          ∂algMeasure 1 π_f π_g K) <
        (∫ ω, (printedW 1 (st0 ω 1) - printedW 0 (st0 ω 0)) ∂algMeasure 1 π_f π_g K) := by
  let P : DecentralizedBilevelProblem (Fin 1) ℝ ℝ :=
    { f := fun _ _ y ↦ 200 * Real.sin y, g := fun _ x y ↦ y ^ 2 / 2 - x * y }
  let net : ConsensusNetwork (Fin 1) := metropolisConsensusNetwork (⊥ : SimpleGraph (Fin 1))
  let π_f : Fin 1 → Measure (Fin 1) := fun _ ↦ uniformFinMeasure 1
  let π_g : Fin 1 → Measure (Fin 1) := fun _ ↦ uniformFinMeasure 1
  let fStoch : Fin 1 → Fin 1 → ℝ → ℝ → ℝ := fun i _ x y ↦ P.f i x y
  let gStoch : Fin 1 → Fin 1 → ℝ → ℝ → ℝ := fun i _ x y ↦ P.g i x y
  let pm : BilevelParams :=
    { L_fx := 0, L_fy := 200, C_fy := 200, μ_g := 1, L_g := 2,
      L_gxy := 0, L_gyy := 0, C_gxy := 1, σ_f := 0, σ_g := 0 }
  let ω_shift : ℝ := ((10 : ℝ) ^ 13) ^ 3
  let sched : DiamondSchedule :=
    { α := fun t ↦ alphaSeq ω_shift t
      β := fun t ↦ pm.printedCBeta 1 * alphaSeq ω_shift t
      η := fun | 0 => 1 | t + 1 => pm.cEta 1 1 * alphaSeq ω_shift t ^ 2
      γ := fun | 0 => 1 | t + 1 => pm.cGamma 1 1 * alphaSeq ω_shift t ^ 2 }
  let yInit : StackVec (Fin 1) ℝ := WithLp.toLp 2 fun _ ↦ Real.pi / 2
  let init : DiamondInit (Fin 1) ℝ ℝ :=
    { xPrev := 0, yPrev := yInit, x0 := 0, y0 := yInit }
  have hfX_P : ∀ x y : ℝ, partialGradX (P.f 0) x y = 0 := fun x y ↦ by
    refine partialGradX_of_hasDerivAt' ?_
    simpa only [P] using hasDerivAt_const x (200 * Real.sin y)
  have hfX : ∀ (ξ : Fin 1) (x y : ℝ), partialGradX (fStoch 0 ξ) x y = 0 := fun _ ↦ hfX_P
  have hfY_P : ∀ x y : ℝ, partialGradY (P.f 0) x y = 200 * Real.cos y := fun x y ↦ by
    refine partialGradY_of_hasDerivAt' ?_
    change HasDerivAt (fun y' ↦ 200 * Real.sin y') (200 * Real.cos y) y
    exact (Real.hasDerivAt_sin y).const_mul 200
  have hfY : ∀ (ξ : Fin 1) (x y : ℝ), partialGradY (fStoch 0 ξ) x y = 200 * Real.cos y :=
    fun _ ↦ hfY_P
  have hgY_P : ∀ x y : ℝ, partialGradY (P.g 0) x y = y - x := fun x y ↦ by
    refine partialGradY_of_hasDerivAt' ?_
    have hfun : P.g 0 x = fun y' : ℝ ↦ y' ^ 2 / 2 - x * y' := rfl
    rw [hfun]
    have h1 : HasDerivAt (fun y' : ℝ ↦ y' ^ 2 / 2) y y := by
      simpa using ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y' : ℝ ↦ x * y') x y := by
      simpa only [mul_one] using (hasDerivAt_id' y).const_mul x
    exact h1.fun_sub h2
  have hgY : ∀ (ζ : Fin 1) (x y : ℝ), partialGradY (gStoch 0 ζ) x y = y - x := fun _ ↦ hgY_P
  have hgXY_P : ∀ x y : ℝ,
      partialHessXY (P.g 0) x y = (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ := fun x y ↦ by
    refine partialHessXY_of_deriv' (fun x' ↦ by rw [← partialGradY_apply, hgY_P]) ?_
    convert (hasDerivAt_const x y).fun_sub (hasDerivAt_id' x) using 1
    ring
  have hgXY : ∀ (ζ : Fin 1) (x y : ℝ),
      partialHessXY (gStoch 0 ζ) x y = (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ := fun _ ↦ hgXY_P
  have hgYY_P : ∀ x y : ℝ,
      partialHessYY (P.g 0) x y = (1 : ℝ) • ContinuousLinearMap.id ℝ ℝ := fun x y ↦ by
    refine partialHessYY_of_deriv' (fun y' ↦ by rw [← partialGradY_apply, hgY_P]) ?_
    exact (hasDerivAt_id' y).sub_const x
  have hgYY : ∀ (ζ : Fin 1) (x y : ℝ),
      partialHessYY (gStoch 0 ζ) x y = (1 : ℝ) • ContinuousLinearMap.id ℝ ℝ := fun _ ↦ hgYY_P
  have hup : UpperLevelAssumption P.f pm := by
    refine ⟨by norm_num [pm], by norm_num [pm], by norm_num [pm], ?_, ?_, ?_, ?_⟩
    · intro i
      refine contDiff_withLp_of_prod' (φ := fun p : ℝ × ℝ ↦ 200 * Real.sin p.2) ?_
      fun_prop
    · intro i x₁ y₁ x₂ y₂
      fin_cases i
      rw [hfX_P, hfX_P]; simp [pm]
    · intro i x₁ y₁ x₂ y₂
      fin_cases i
      rw [hfY_P, hfY_P, ← mul_sub, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 200)]
      dsimp [pm]
      calc 200 * |Real.cos y₁ - Real.cos y₂| ≤ 200 * |y₁ - y₂| :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le y₁ y₂) (by norm_num)
        _ ≤ 200 * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ :=
            mul_le_mul_of_nonneg_left (abs_snd_le_withLp_two' _ _) (by norm_num)
    · intro i x y
      fin_cases i
      rw [hfY_P, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 200)]
      nlinarith [Real.abs_cos_le_one y]
  have hlo : LowerLevelAssumption P.g pm := by
    refine ⟨by norm_num [pm], by norm_num [pm], by norm_num [pm], by norm_num [pm],
      by norm_num [pm], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine contDiff_withLp_of_prod' (φ := fun p : ℝ × ℝ ↦ p.2 ^ 2 / 2 - p.1 * p.2) ?_
      fun_prop
    · intro i x₁ y₁ x₂ y₂
      fin_cases i
      rw [hgY_P, hgY_P, Real.norm_eq_abs, show y₁ - x₁ - (y₂ - x₂) = (y₁ - y₂) - (x₁ - x₂) by ring]
      calc |(y₁ - y₂) - (x₁ - x₂)| ≤ |y₁ - y₂| + |x₁ - x₂| := abs_sub _ _
        _ ≤ ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ + ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ :=
            add_le_add (abs_snd_le_withLp_two' _ _) (abs_fst_le_withLp_two' _ _)
        _ = pm.L_g * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ := by dsimp [pm]; ring
    · intro i x
      fin_cases i
      refine strongConvexOn_of_deriv2_ge convex_univ (g := fun y' ↦ y' - x) (g' := fun _ ↦ 1)
        (fun y _ ↦ ?_) (fun y _ ↦ ?_) (fun _ _ ↦ by norm_num [pm])
      · have hdiff : DifferentiableAt ℝ (P.g 0 x) y := by dsimp [P]; fun_prop
        have hg : HasGradientAt (P.g 0 x) (gradient (P.g 0 x) y) y := hdiff.hasGradientAt
        rw [← partialGradY_apply, hgY_P] at hg
        exact hasDerivAt_of_hasGradientAt' hg
      · exact (hasDerivAt_id' y).sub_const x
    · intro i x₁ y₁ x₂ y₂
      fin_cases i
      rw [hgXY_P, hgXY_P]; simp [pm]
    · intro i x₁ y₁ x₂ y₂
      fin_cases i
      rw [hgYY_P, hgYY_P]; simp [pm]
    · intro i x y
      fin_cases i
      rw [hgXY_P, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
      norm_num [pm]
  have hprobF : ∀ i, IsProbabilityMeasure (π_f i) := fun _ ↦ by dsimp [π_f]; infer_instance
  have hprobG : ∀ i, IsProbabilityMeasure (π_g i) := fun _ ↦ by dsimp [π_g]; infer_instance
  have horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch := by
    refine ⟨hprobF, hprobG,
      fun i _ _ ↦ by have := hprobF i; exact Integrable.of_finite,
      fun i _ _ ↦ by have := hprobF i; exact Integrable.of_finite,
      fun i _ _ ↦ by have := hprobG i; exact Integrable.of_finite,
      fun i _ _ ↦ by have := hprobG i; exact Integrable.of_finite,
      fun i _ _ ↦ by have := hprobG i; exact Integrable.of_finite,
      ?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro i x y
      fin_cases i
      simp [π_f, π_g, fStoch, gStoch]
  have hsf : StochasticObjAssumption fStoch gStoch pm := ⟨fun _ ↦ hup, fun _ ↦ hlo⟩
  have hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm 1 := by
    refine ⟨by norm_num [pm], by norm_num [pm],
      fun _ _ _ ↦ Integrable.of_finite, ?_, fun _ _ _ ↦ Integrable.of_finite, ?_⟩
    · intro i x y
      rw [Fin.eq_zero i]
      have h_eq : ∀ s : NeumannSample (Fin 1) (Fin 1) 1,
          neumannHypergradEst (fStoch 0) (gStoch 0) pm.L_g 1 x y s =
            neumannHypergradEst (fStoch 0) (gStoch 0) pm.L_g 1 x y
              ((0 : Fin 1), (fun _ ↦ (0 : Fin 1)), (0 : Fin 1)) := fun s ↦ by
        have hs : s = ((0 : Fin 1), (fun _ ↦ (0 : Fin 1)), (0 : Fin 1)) := Subsingleton.elim _ _
        rw [hs]
      have hconst_int : ∫ s, neumannHypergradEst (fStoch 0) (gStoch 0) pm.L_g 1 x y s
          ∂neumannSampleMeasure (π_f 0) (π_g 0) 1 =
          neumannHypergradEst (fStoch 0) (gStoch 0) pm.L_g 1 x y
            ((0 : Fin 1), (fun _ ↦ (0 : Fin 1)), (0 : Fin 1)) := by
        have := isProbabilityMeasure_neumannSampleMeasure (π_f 0) (π_g 0) 1
        simp_rw [h_eq]
        simp [integral_const]
      have hsub : (fun s : NeumannSample (Fin 1) (Fin 1) 1 ↦
          ‖neumannHypergradEst (fStoch 0) (gStoch 0) pm.L_g 1 x y s -
            surrogateHypergrad (P.f 0) (P.g 0) x y -
            biasVec P π_f π_g fStoch gStoch pm.L_g 1 0 x y‖ ^ 2) = fun _ ↦ 0 :=
        funext fun s ↦ by
          rw [biasVec_apply, hconst_int, h_eq s, sub_self, norm_zero, zero_pow two_ne_zero]
      rw [hsub]
      simp [pm]
    · intro i x y
      rw [Fin.eq_zero i]
      have h0 : (fun ζ : Fin 1 ↦
          ‖partialGradY (gStoch 0 ζ) x y - partialGradY (P.g 0) x y‖ ^ 2) = fun _ ↦ 0 :=
        funext fun _ ↦ by rw [sub_self, norm_zero, zero_pow two_ne_zero]
      rw [h0]
      simp [pm]
  have hα0 : alphaSeq ω_shift 0 = (10 : ℝ) ^ (-13 : ℤ) := by
    rw [alphaSeq_apply, Int.cast_zero, add_zero]
    dsimp [ω_shift]
    rw [← Real.rpow_natCast ((10 : ℝ) ^ 13) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlam0 : net.lam = 0 := by
    rw [ConsensusNetwork.lam_def]
    simp
  have hLf_eq : pm.L_f = 200 := by
    rw [BilevelParams.L_f_def, surrogateLipConst_apply]; norm_num [pm]
  have hLy_eq : pm.L_y = 1 := by
    rw [BilevelParams.L_y_def, argMinLipConst_apply]; norm_num [pm]
  have hLl_eq : pm.L_l = 400 := by
    rw [BilevelParams.L_l_def, hypergradLipConst_apply, ← BilevelParams.L_f_def, hLf_eq]
    norm_num [pm]
  have hLmu_eq : pm.L_mu_g = 2 / 3 := by
    rw [BilevelParams.L_mu_g_def]; norm_num [pm]
  have hLKsq_eq : pm.L_K_sq 1 = 80000 := by
    rw [BilevelParams.L_K_sq_def, neumannLipSqConst_apply]; norm_num [pm]
  have hcBarY_eq : pm.cBarY 1 = Real.sqrt 4000 := by
    rw [BilevelParams.cBarY_def, hLf_eq, hLy_eq]
    have h1 : (200 : ℝ) ^ 2 / (2 * 1 ^ 2 * ((1 : ℕ) : ℝ)) = 20000 := by norm_num
    have h2 : (200 : ℝ) ^ 2 / (10 * 1 ^ 2 * ((1 : ℕ) : ℝ) ^ 2) = 4000 := by norm_num
    rw [h1, h2]
    exact min_eq_right (Real.sqrt_le_sqrt (by norm_num))
  have hcBarY_bounds : 63 ≤ pm.cBarY 1 ∧ pm.cBarY 1 ≤ 64 := by
    rw [hcBarY_eq]
    exact ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  have hcBeta_bounds : 7500 ≤ pm.cBeta 1 ∧ pm.cBeta 1 ≤ 7620 := by
    rw [BilevelParams.cBeta_def, hLf_eq, hLmu_eq]
    have hc8 : 8 * (200 : ℝ) ^ 2 / (((1 : ℕ) : ℝ) * (2 / 3) * pm.cBarY 1) =
        480000 / pm.cBarY 1 := by ring
    rw [hc8]
    constructor
    · rw [le_div_iff₀ (by linarith [hcBarY_bounds.1])]; linarith [hcBarY_bounds.2]
    · rw [div_le_iff₀ (by linarith [hcBarY_bounds.1])]; linarith [hcBarY_bounds.1]
  have hcBarEta_bounds : 12800000 ≤ pm.cBarEta 1 1 ∧ pm.cBarEta 1 1 ≤ 700000000 := by
    rw [BilevelParams.cBarEta_def, hLKsq_eq]
    have h1 : 32 * (80000 : ℝ) = 2560000 := by norm_num
    have h2 : 160 * (80000 : ℝ) * ((1 : ℕ) : ℝ) = 12800000 := by norm_num
    have h3 : 24 * (pm.μ_g + pm.L_g) * 80000 * pm.cBeta 1 / pm.cBarY 1 =
        5760000 * pm.cBeta 1 / pm.cBarY 1 := by dsimp [pm]; ring
    rw [h1, h2, h3]
    constructor
    · exact le_max_of_le_right (le_max_left _ _)
    · refine max_le (by norm_num) (max_le (by norm_num) ?_)
      rw [div_le_iff₀ (by linarith [hcBarY_bounds.1])]
      nlinarith [hcBeta_bounds.2, hcBarY_bounds.1]
  have hcBarGamma_bounds : 640 ≤ pm.cBarGamma 1 ∧ pm.cBarGamma 1 ≤ 35000 := by
    rw [BilevelParams.cBarGamma_def]
    have h1 : 32 * pm.L_g ^ 2 = 128 := by dsimp [pm]; norm_num
    have h2 : 160 * pm.L_g ^ 2 * ((1 : ℕ) : ℝ) = 640 := by dsimp [pm]; norm_num
    have h3 : 24 * (pm.μ_g + pm.L_g) * pm.L_g ^ 2 * pm.cBeta 1 / pm.cBarY 1 =
        288 * pm.cBeta 1 / pm.cBarY 1 := by dsimp [pm]; ring
    rw [h1, h2, h3]
    constructor
    · exact le_max_of_le_right (le_max_left _ _)
    · refine max_le (by norm_num) (max_le (by norm_num) ?_)
      rw [div_le_iff₀ (by linarith [hcBarY_bounds.1])]
      nlinarith [hcBeta_bounds.2, hcBarY_bounds.1]
  have hcBarU_bounds : 2e-10 ≤ pm.cBarU 1 1 ∧ pm.cBarU 1 1 ≤ 1 / (6 * 12800000) := by
    rw [BilevelParams.cBarU_def, hLKsq_eq]
    have h1 : 1 / (48 * (80000 : ℝ)) = 1 / 3840000 := by norm_num
    rw [h1]
    constructor
    · refine le_min (by norm_num) ?_
      rw [le_div_iff₀ (by linarith [hcBarEta_bounds.1])]
      linarith [hcBarEta_bounds.2]
    · exact min_le_of_right_le
        (one_div_le_one_div_of_le (by norm_num) (by linarith [hcBarEta_bounds.1]))
  have hprintedY_eq : pm.printedCBarY 1 = Real.sqrt 20 := by
    rw [BilevelParams.printedCBarY_def, hLf_eq, hLy_eq]
    have h1 : (200 : ℝ) / (2 * 1 ^ 2 * ((1 : ℕ) : ℝ)) = 100 := by norm_num
    have h2 : (200 : ℝ) / (10 * 1 ^ 2 * ((1 : ℕ) : ℝ) ^ 2) = 20 := by norm_num
    rw [h1, h2]
    exact min_eq_right (Real.sqrt_le_sqrt (by norm_num))
  have hprintedY_bounds : 4 ≤ pm.printedCBarY 1 ∧ pm.printedCBarY 1 ≤ 5 := by
    rw [hprintedY_eq]
    exact ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  have hprintedBeta_bounds : 0 < pm.printedCBeta 1 ∧ pm.printedCBeta 1 ≤ 600 := by
    rw [BilevelParams.printedCBeta_def, hLf_eq, hLmu_eq]
    have hc8 : 8 * (200 : ℝ) / (((1 : ℕ) : ℝ) * (2 / 3) * pm.printedCBarY 1) =
        2400 / pm.printedCBarY 1 := by ring
    rw [hc8]
    constructor
    · exact div_pos (by norm_num) (by linarith [hprintedY_bounds.1])
    · rw [div_le_iff₀ (by linarith [hprintedY_bounds.1])]; linarith [hprintedY_bounds.1]
  have hα0_num : (alphaSeq ω_shift 0 : ℝ) = (10000000000000 : ℝ)⁻¹ := by
    rw [hα0]; norm_num
  have halpha_le_max : sched.α 0 ≤ pm.alphaMax 1 1 net.lam := by
    have hα_val : sched.α 0 = (10000000000000 : ℝ)⁻¹ := hα0_num
    rw [hα_val, hlam0, BilevelParams.alphaMax_def, hLl_eq, hLf_eq, hLy_eq, hLmu_eq, hLKsq_eq]
    have hμg_eq : pm.μ_g = 1 := rfl
    have hLg_eq : pm.L_g = 2 := rfl
    rw [hμg_eq, hLg_eq]
    simp only [Nat.cast_one, sub_zero]
    repeat' refine le_min ?_ ?_
    · exact Real.le_sqrt_of_sq_le (by norm_num)
    · have h1 : (10000000000000 : ℝ)⁻¹ ≤ (2e-10 : ℝ) * 1 ^ 3 / 40 := by norm_num
      exact h1.trans (by gcongr; exact hcBarU_bounds.1)
    · have hcy_le : pm.cBarY 1 ≤ 64 := hcBarY_bounds.2
      have hcy_pos : 0 < pm.cBarY 1 := by linarith [hcBarY_bounds.1]
      have hnum : (2e-10 : ℝ) * 1 * (2 / 3) * 7500 ≤
          pm.cBarU 1 1 * 1 * (2 / 3) * pm.cBeta 1 := by
        have hu := hcBarU_bounds.1
        have hb := hcBeta_bounds.1
        gcongr
      calc (10000000000000 : ℝ)⁻¹ ≤ (2e-10 : ℝ) * 1 * (2 / 3) * 7500 / (40 * 1 ^ 2 * 64) := by
            norm_num
        _ ≤ pm.cBarU 1 1 * 1 * (2 / 3) * pm.cBeta 1 / (40 * 1 ^ 2 * pm.cBarY 1) :=
            div_le_div₀ (by positivity) hnum (by positivity) (by gcongr)
    · have h1 : (2e-10 : ℝ) * 1 * 12800000 ≤ pm.cBarU 1 1 * 1 * pm.cBarEta 1 1 := by
        have hu := hcBarU_bounds.1
        have he := hcBarEta_bounds.1
        gcongr
      calc (10000000000000 : ℝ)⁻¹ ≤ (2e-10 : ℝ) * 1 * 12800000 / (80 * 80000) := by norm_num
        _ ≤ pm.cBarU 1 1 * 1 * pm.cBarEta 1 1 / (80 * 80000) := by gcongr
    · have h1 : (2e-10 : ℝ) * 1 * 640 ≤ pm.cBarU 1 1 * 1 * pm.cBarGamma 1 := by
        have hu := hcBarU_bounds.1
        have hg := hcBarGamma_bounds.1
        gcongr
      calc (10000000000000 : ℝ)⁻¹ ≤ (2e-10 : ℝ) * 1 * 640 / (80 * 2 ^ 2) := by norm_num
        _ ≤ pm.cBarU 1 1 * 1 * pm.cBarGamma 1 / (80 * 2 ^ 2) := by gcongr
    · norm_num
    · norm_num
    · exact Real.le_sqrt_of_sq_le (by norm_num)
    · have hu_pos : 0 < pm.cBarU 1 1 := by linarith [hcBarU_bounds.1]
      have hden : 240 * pm.cBarU 1 1 * 80000 * 1 ≤
          240 * (1 / (6 * 12800000)) * 80000 * 1 := by
        gcongr; exact hcBarU_bounds.2
      calc (10000000000000 : ℝ)⁻¹ ≤ 1 / (240 * (1 / (6 * 12800000)) * 80000 * 1) := by norm_num
        _ ≤ 1 / (240 * pm.cBarU 1 1 * 80000 * 1) :=
            one_div_le_one_div_of_le (by positivity) hden
    · have hu_pos : 0 < pm.cBarU 1 1 := by linarith [hcBarU_bounds.1]
      have hb_pos : 0 < pm.cBeta 1 := by linarith [hcBeta_bounds.1]
      have hden : 36 * (1 + 2) * pm.cBarU 1 1 * 80000 * pm.cBeta 1 ≤
          36 * (1 + 2) * (1 / (6 * 12800000)) * 80000 * 7620 := by
        have hu := hcBarU_bounds.2
        have hb := hcBeta_bounds.2
        gcongr
      calc (10000000000000 : ℝ)⁻¹ ≤
            63 * 1 / (36 * (1 + 2) * (1 / (6 * 12800000)) * 80000 * 7620) := by norm_num
        _ ≤ pm.cBarY 1 * 1 / (36 * (1 + 2) * pm.cBarU 1 1 * 80000 * pm.cBeta 1) := by
            have hcy_nn : 0 ≤ pm.cBarY 1 := by linarith only [hcBarY_bounds.1]
            exact div_le_div₀ (mul_nonneg hcy_nn zero_le_one)
              (by linarith only [hcBarY_bounds.1]) (by positivity) hden
    · norm_num
    · have hcEta_pos : 0 < pm.cEta 1 1 :=
        pm.cEta_pos hup hlo (by norm_num [pm]) (by rw [hLf_eq]; norm_num) (by norm_num) 1
      have hcEta_le : pm.cEta 1 1 ≤ 3e9 := by
        rw [BilevelParams.cEta_def, hLf_eq]
        have hden := pm.one_sub_three_cBarU_cBarEta_ge_half hup hlo (by norm_num [pm])
          (by rw [hLf_eq]; norm_num) 1 1
        have hden_ge : (3 * (200 : ℝ) * 1 * (1 / 2) : ℝ) ≤
            3 * 200 * (1 : ℕ) * (1 - 3 * pm.cBarU 1 1 * pm.cBarEta 1 1) := by
          simp only [Nat.cast_one]; linarith
        calc (6 * 200 * pm.cBarEta 1 1 + (1 : ℕ)) /
              (3 * 200 * (1 : ℕ) * (1 - 3 * pm.cBarU 1 1 * pm.cBarEta 1 1))
            ≤ (6 * 200 * 700000000 + 1) / (3 * 200 * 1 * (1 / 2)) :=
              div_le_div₀ (by positivity)
                (by simp only [Nat.cast_one]; linarith [hcBarEta_bounds.2])
                (by positivity) hden_ge
          _ ≤ 3e9 := by norm_num
      have hsqrt_le : Real.sqrt (pm.cEta 1 1) ≤ 1e5 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      calc (10000000000000 : ℝ)⁻¹ ≤ 1 / 1e5 := by norm_num
        _ ≤ 1 / Real.sqrt (pm.cEta 1 1) :=
            one_div_le_one_div_of_le (Real.sqrt_pos.mpr hcEta_pos) hsqrt_le
    · have hcGam_pos : 0 < pm.cGamma 1 1 :=
        pm.cGamma_pos hup hlo (by norm_num [pm]) (by rw [hLf_eq]; norm_num) (by norm_num) 1
      have hcGam_le : pm.cGamma 1 1 ≤ 2e12 := by
        rw [BilevelParams.cGamma_def, hLf_eq, hLmu_eq, hLKsq_eq, hLg_eq]
        have h1 : pm.cBeta 1 * pm.cBarY 1 ≤ 7620 * 64 :=
          mul_le_mul hcBeta_bounds.2 hcBarY_bounds.2 (by linarith [hcBarY_bounds.1]) (by norm_num)
        have h2 : pm.cBeta 1 ^ 2 ≤ 7620 ^ 2 :=
          pow_le_pow_left₀ (by linarith [hcBeta_bounds.1]) hcBeta_bounds.2 2
        have h3 : 8 * 80000 * pm.cBeta 1 ^ 2 / pm.cBarEta 1 1 ≤
            8 * 80000 * 7620 ^ 2 / 12800000 :=
          div_le_div₀ (by positivity) (by gcongr) (by norm_num) hcBarEta_bounds.1
        have h4 : 12 * 80000 * pm.cBarU 1 1 * pm.cBeta 1 ^ 2 ≤
            12 * 80000 * (1 / (6 * 12800000)) * 7620 ^ 2 := by
          have hu := hcBarU_bounds.2
          have hu0 : 0 ≤ pm.cBarU 1 1 := by linarith [hcBarU_bounds.1]
          gcongr
        have h5 : 2 * (pm.cBeta 1 * pm.cBarY 1) / (2 / 3) +
            8 * 80000 * pm.cBeta 1 ^ 2 / pm.cBarEta 1 1 +
            12 * 80000 * pm.cBarU 1 1 * pm.cBeta 1 ^ 2 ≤ 5e7 := by
          linarith
        have h6 : 2 * pm.cBeta 1 * pm.cBarY 1 / (2 / 3) +
            8 * 80000 * pm.cBeta 1 ^ 2 / pm.cBarEta 1 1 +
            12 * 80000 * pm.cBarU 1 1 * pm.cBeta 1 ^ 2 =
            2 * (pm.cBeta 1 * pm.cBarY 1) / (2 / 3) +
            8 * 80000 * pm.cBeta 1 ^ 2 / pm.cBarEta 1 1 +
            12 * 80000 * pm.cBarU 1 1 * pm.cBeta 1 ^ 2 := by ring
        have hcy0 : 0 ≤ pm.cBarY 1 := by linarith [hcBarY_bounds.1]
        have hcb0 : 0 ≤ pm.cBeta 1 := by linarith [hcBeta_bounds.1]
        have hce0 : 0 ≤ pm.cBarEta 1 1 := by linarith [hcBarEta_bounds.1]
        have hcu0 : 0 ≤ pm.cBarU 1 1 := by linarith [hcBarU_bounds.1]
        have h7 : pm.cBarGamma 1 * (2 * pm.cBeta 1 * pm.cBarY 1 / (2 / 3) +
            8 * 80000 * pm.cBeta 1 ^ 2 / pm.cBarEta 1 1 +
            12 * 80000 * pm.cBarU 1 1 * pm.cBeta 1 ^ 2) ≤ 35000 * 5e7 :=
          mul_le_mul hcBarGamma_bounds.2 (by linarith) (by positivity) (by norm_num)
        linarith
      have hsqrt_le : Real.sqrt (pm.cGamma 1 1) ≤ 2e6 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      calc (10000000000000 : ℝ)⁻¹ ≤ 1 / 2e6 := by norm_num
        _ ≤ 1 / Real.sqrt (pm.cGamma 1 1) :=
            one_div_le_one_div_of_le (Real.sqrt_pos.mpr hcGam_pos) hsqrt_le
    · have hb_pos : 0 < pm.cBeta 1 := by linarith [hcBeta_bounds.1]
      have hden : pm.cBeta 1 * (1 + 2) ≤ 7620 * (1 + 2) := by linarith [hcBeta_bounds.2]
      calc (10000000000000 : ℝ)⁻¹ ≤ 1 / (7620 * (1 + 2)) := by norm_num
        _ ≤ 1 / (pm.cBeta 1 * (1 + 2)) :=
            one_div_le_one_div_of_le (by positivity) hden
  have hbeta_le : sched.β 0 ≤ (pm.μ_g + pm.L_g)⁻¹ := by
    change pm.printedCBeta 1 * alphaSeq ω_shift 0 ≤ (pm.μ_g + pm.L_g)⁻¹
    rw [hα0_num]
    have h1 : pm.printedCBeta 1 * (10000000000000 : ℝ)⁻¹ ≤ 600 * (10000000000000 : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hprintedBeta_bounds.2 (by norm_num)
    have h2 : (pm.μ_g + pm.L_g)⁻¹ = 1 / 3 := by dsimp [pm]; norm_num
    linarith
  have hyStar_zero : P.yStar 0 0 = 0 := by
    rw [yStar_eq_of_isMinOn hlo (i := 0) (x := 0) (y := 0) fun y _ ↦ by
      dsimp [P]; nlinarith [sq_nonneg y]]
  have hl_grad_zero : gradient P.globalUpperObj 0 = 200 := by
    have hys_id : ∀ x : ℝ, P.yStar 0 x = x := fun x ↦
      yStar_eq_of_isMinOn hlo (i := 0) (x := x) (y := x) fun y _ ↦ by
        dsimp [P]; nlinarith [sq_nonneg (y - x)]
    have hfun : P.globalUpperObj = fun x : ℝ ↦ 200 * Real.sin x := by
      ext x
      rw [DecentralizedBilevelProblem.globalUpperObj_apply, Fin.sum_univ_one, Fintype.card_fin,
        DecentralizedBilevelProblem.localUpperObj_apply, hys_id]
      dsimp [P]
      norm_num
    rw [hfun]
    exact (hasGradientAt_of_hasDerivAt'
      (by simpa using (Real.hasDerivAt_sin 0).const_mul 200)).gradient
  refine ⟨P, net, π_f, π_g, fStoch, gStoch, pm, 1, inferInstance, ω_shift, sched, init,
    hup, hlo, by norm_num [pm], horacle, hsf, hsg, by dsimp [ω_shift]; norm_num,
    halpha_le_max, hbeta_le, rfl, rfl, ?_⟩
  dsimp only
  have hprobA : IsProbabilityMeasure (algMeasure 1 π_f π_g 1) :=
    isProbabilityMeasure_algMeasure 1 1 hprobF hprobG
  have hst0_x : ∀ ω : AlgSample 1 (Fin 1) (Fin 1) (Fin 1) 1,
      (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x = 0 := fun ω ↦
    diamondIter_x_zero _ _ _ _ _ _ _ _
  have hst0_y : ∀ ω : AlgSample 1 (Fin 1) (Fin 1) (Fin 1) 1,
      (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).y = yInit := fun ω ↦
    diamondIter_y_zero _ _ _ _ _ _ _ _
  have hst0_p : ∀ ω : AlgSample 1 (Fin 1) (Fin 1) (Fin 1) 1,
      (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).p = 0 := fun ω ↦ by
    ext i
    rw [Fin.eq_zero i, diamondIter_p_zero_apply]
    have hη0 : sched.η 0 = 1 := rfl
    have hx0_eq : init.x0 0 = 0 := rfl
    have hy0_eq : init.y0 0 = Real.pi / 2 := rfl
    rw [hη0, sub_self, zero_smul, add_zero, hx0_eq, hy0_eq,
      neumannHypergradEst_apply, hfX (sampleAt ω 0 0).1.1, hfY (sampleAt ω 0 0).1.1,
      Real.cos_pi_div_two]
    simp
  have hst0_u : ∀ ω : AlgSample 1 (Fin 1) (Fin 1) (Fin 1) 1,
      (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).u = 0 := fun ω ↦ by
    rw [diamondIter_u_zero, hst0_p]
  have hst0_v : ∀ ω : AlgSample 1 (Fin 1) (Fin 1) (Fin 1) 1,
      (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).v = yInit := fun ω ↦ by
    ext i
    rw [Fin.eq_zero i, diamondIter_v_zero_apply]
    have hγ0 : sched.γ 0 = 1 := rfl
    have hx0_eq : init.x0 0 = 0 := rfl
    have hy0_eq : init.y0 0 = Real.pi / 2 := rfl
    rw [hγ0, sub_self, zero_smul, add_zero, hx0_eq, hy0_eq, hgY (sampleAt ω 0 0).2]
    ring
  have hst1_x : ∀ ω : AlgSample 1 (Fin 1) (Fin 1) (Fin 1) 1,
      (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).x = 0 := fun ω ↦ by
    rw [diamondIter_x_succ, hst0_x, hst0_u]
    simp
  have hst1_y : ∀ ω : AlgSample 1 (Fin 1) (Fin 1) (Fin 1) 1,
      (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).y =
        (1 - sched.β 0) • yInit := fun ω ↦ by
    rw [diamondIter_y_succ, hst0_y, hst0_v, sub_smul, one_smul]
  have herrF0 : ∀ ω : AlgSample 1 (Fin 1) (Fin 1) (Fin 1) 1,
      errF P π_f π_g fStoch gStoch pm.L_g 1
        (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0) = 0 := fun ω ↦ by
    ext i
    rw [Fin.eq_zero i, errF_apply, hst0_p, hst0_x, hst0_y, PiLp.zero_apply]
    have hyI_eq : yInit 0 = Real.pi / 2 := rfl
    have hb0 : biasVec P π_f π_g fStoch gStoch pm.L_g 1 0 0 (Real.pi / 2) = 0 := by
      have := isProbabilityMeasure_neumannSampleMeasure (π_f 0) (π_g 0) 1
      rw [biasVec_apply, surrogateHypergrad_apply]
      have hzero : ∀ s : NeumannSample (Fin 1) (Fin 1) 1,
          neumannHypergradEst (fStoch 0) (gStoch 0) pm.L_g 1 0 (Real.pi / 2) s = 0 := fun s ↦ by
        rw [neumannHypergradEst_apply, hfX s.1, hfY s.1, Real.cos_pi_div_two]; simp
      simp_rw [hzero, integral_const]
      rw [hfX_P, hfY_P, Real.cos_pi_div_two]; simp
    have hs0 : surrogateHypergrad (P.f 0) (P.g 0) 0 (Real.pi / 2) = 0 := by
      rw [surrogateHypergrad_apply, hfX_P, hfY_P, Real.cos_pi_div_two]; simp
    rw [hyI_eq, hs0, hb0]
    simp
  have herrG0 : ∀ ω : AlgSample 1 (Fin 1) (Fin 1) (Fin 1) 1,
      errG P (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0) = 0 := fun ω ↦ by
    ext i
    rw [Fin.eq_zero i, errG_apply, hst0_v, hst0_x, hst0_y, PiLp.zero_apply, hgY_P]
    simp
  have hcmean0 : ∀ v : StackVec (Fin 1) ℝ, Matrix.consensusMean v = v 0 := fun v ↦ by
    rw [Matrix.consensusMean_apply, Fin.sum_univ_one, Fintype.card_fin]
    norm_num
  have hbc0 : ∀ v : StackVec (Fin 1) ℝ,
      v - Matrix.consensusBroadcast (Matrix.consensusMean v) = 0 := fun v ↦ by
    ext i
    rw [Fin.eq_zero i, PiLp.sub_apply, Matrix.consensusBroadcast_apply, hcmean0, sub_self,
      PiLp.zero_apply]
  have hyStar0_eq : ∀ ω : AlgSample 1 (Fin 1) (Fin 1) (Fin 1) 1,
      P.yStarStack (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x = 0 := fun ω ↦ by
    ext i
    rw [Fin.eq_zero i, DecentralizedBilevelProblem.yStarStack_apply, hst0_x, PiLp.zero_apply,
      hyStar_zero]
  have hyStar1_eq : ∀ ω : AlgSample 1 (Fin 1) (Fin 1) (Fin 1) 1,
      P.yStarStack (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).x = 0 := fun ω ↦ by
    ext i
    rw [Fin.eq_zero i, DecentralizedBilevelProblem.yStarStack_apply, hst1_x, PiLp.zero_apply,
      hyStar_zero]
  have hnorm_yInit : ‖yInit‖ ^ 2 = (Real.pi / 2) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    simp [yInit]
  have hpt_rhs : ∀ ω,
      -(sched.α 0 / 2) *
          ‖gradient P.globalUpperObj (Matrix.consensusMean (diamondIter net fStoch gStoch pm.L_g 1
            sched init ω 0).x)‖ ^ 2 -
          (2 * pm.L_f ^ 2 / 1) * sched.α 0 *
            ‖P.yStarStack (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x -
              (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).y‖ ^ 2 -
          (1 / (1 - net.lam)) *
            ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x -
              Matrix.consensusBroadcast (Matrix.consensusMean
                (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x)‖ ^ 2 +
          (2 * sched.α 0 / 1) * ∑ i : Fin 1, ‖biasVec P π_f π_g fStoch gStoch pm.L_g 1 i
            ((diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x i)
            ((diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).y i)‖ ^ 2 +
          2 * 1 * sched.η 1 ^ 2 / (pm.cBarEta 1 1 * sched.α 0) * pm.σ_f ^ 2 +
          2 * 1 * sched.γ 1 ^ 2 / (pm.cBarGamma 1 * sched.α 0) * pm.σ_g ^ 2 +
          3 * pm.cBarU 1 1 * 1 * sched.η 1 ^ 2 / sched.α 0 * pm.σ_f ^ 2 =
        -(sched.α 0 * 20000 + 80000 * sched.α 0 * (Real.pi / 2) ^ 2) := fun ω ↦ by
    rw [hyStar0_eq, hbc0, hst0_x, hcmean0, PiLp.zero_apply, hl_grad_zero, hst0_y, norm_zero,
      zero_sub, norm_neg, hnorm_yInit, hLf_eq, Fin.sum_univ_one]
    have hb00 : biasVec P π_f π_g fStoch gStoch pm.L_g 1 0 0 (yInit 0) = 0 := by
      have := isProbabilityMeasure_neumannSampleMeasure (π_f 0) (π_g 0) 1
      have hyI_eq : yInit 0 = Real.pi / 2 := rfl
      rw [hyI_eq, biasVec_apply, surrogateHypergrad_apply]
      have hzero : ∀ s : NeumannSample (Fin 1) (Fin 1) 1,
          neumannHypergradEst (fStoch 0) (gStoch 0) pm.L_g 1 0 (Real.pi / 2) s = 0 := fun s ↦ by
        rw [neumannHypergradEst_apply, hfX s.1, hfY s.1, Real.cos_pi_div_two]; simp
      simp_rw [hzero, integral_const]
      rw [hfX_P, hfY_P, Real.cos_pi_div_two]; simp
    rw [PiLp.zero_apply, hb00]
    simp [pm]
    ring
  have hpt_lhs_ge : ∀ ω,
      -4800 * sched.α 0 * (Real.pi / 2) ^ 2 ≤
        (P.globalUpperObj (Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).x) +
          pm.printedCBarY 1 * ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).y -
            P.yStarStack (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).x‖ ^ 2 +
          cBarX net.lam (alphaSeq ω_shift 1) *
            ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).x -
              Matrix.consensusBroadcast (Matrix.consensusMean
                (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).x)‖ ^ 2 +
          pm.cBarU 1 1 *
            ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).u -
              Matrix.consensusBroadcast (Matrix.consensusMean
                (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).u)‖ ^ 2 +
          ‖errF P π_f π_g fStoch gStoch pm.L_g 1
              (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1)‖ ^ 2 /
            (pm.cBarEta 1 1 * alphaSeq ω_shift ((1 : ℤ) - 1)) +
          ‖errG P (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1)‖ ^ 2 /
            (pm.cBarGamma 1 * alphaSeq ω_shift ((1 : ℤ) - 1))) -
        (P.globalUpperObj (Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x) +
          pm.printedCBarY 1 * ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).y -
            P.yStarStack (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x‖ ^ 2 +
          cBarX net.lam (alphaSeq ω_shift 0) *
            ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x -
              Matrix.consensusBroadcast (Matrix.consensusMean
                (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x)‖ ^ 2 +
          pm.cBarU 1 1 *
            ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).u -
              Matrix.consensusBroadcast (Matrix.consensusMean
                (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).u)‖ ^ 2 +
          ‖errF P π_f π_g fStoch gStoch pm.L_g 1
              (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0)‖ ^ 2 /
            (pm.cBarEta 1 1 * alphaSeq ω_shift ((0 : ℤ) - 1)) +
          ‖errG P (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0)‖ ^ 2 /
            (pm.cBarGamma 1 * alphaSeq ω_shift ((0 : ℤ) - 1))) := fun ω ↦ by
    have hu_nn : 0 ≤ pm.cBarU 1 1 *
        ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).u -
          Matrix.consensusBroadcast (Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).u)‖ ^ 2 :=
      mul_nonneg (pm.cBarU_pos hup hlo (by norm_num [pm]) (by rw [hLf_eq]; norm_num) 1 1).le
        (sq_nonneg _)
    have hα0_pos : 0 < alphaSeq ω_shift ((1 : ℤ) - 1) := by
      rw [show (1 : ℤ) - 1 = 0 by ring, hα0_num]; positivity
    have hef_nn : 0 ≤ ‖errF P π_f π_g fStoch gStoch pm.L_g 1
          (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1)‖ ^ 2 /
        (pm.cBarEta 1 1 * alphaSeq ω_shift ((1 : ℤ) - 1)) :=
      div_nonneg (sq_nonneg _)
        (mul_nonneg (pm.cBarEta_pos hup hlo (by norm_num [pm]) (by rw [hLf_eq]; norm_num) 1 1).le
          hα0_pos.le)
    have heg_nn : 0 ≤ ‖errG P (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1)‖ ^ 2 /
        (pm.cBarGamma 1 * alphaSeq ω_shift ((1 : ℤ) - 1)) :=
      div_nonneg (sq_nonneg _)
        (mul_nonneg (pm.cBarGamma_pos hlo (by norm_num [pm]) 1).le hα0_pos.le)
    have hdrop0 : pm.cBarU 1 1 *
        ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).u -
          Matrix.consensusBroadcast (Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).u)‖ ^ 2 = 0 := by
      rw [hst0_u, hbc0, norm_zero, zero_pow two_ne_zero, mul_zero]
    have hzero_bc : ‖(0 : StackVec (Fin 1) ℝ) -
        Matrix.consensusBroadcast (Matrix.consensusMean (0 : StackVec (Fin 1) ℝ))‖ ^ 2 = 0 := by
      rw [hbc0 0, norm_zero, zero_pow two_ne_zero]
    rw [hyStar1_eq, hyStar0_eq, hbc0, hbc0, hst1_x, hst0_x, hzero_bc, hdrop0, hst1_y, hst0_y,
      herrF0, herrG0, norm_zero, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hnorm_yInit]
    have hcb : pm.printedCBarY 1 * pm.printedCBeta 1 = 2400 := by
      rw [BilevelParams.printedCBeta_def, hLf_eq, hLmu_eq]
      have hcy : pm.printedCBarY 1 ≠ 0 := by linarith only [hprintedY_bounds.1]
      field_simp [hcy]
      norm_num
    have hβ_eq : sched.β 0 = pm.printedCBeta 1 * sched.α 0 := rfl
    have hquad : -4800 * sched.α 0 * (Real.pi / 2) ^ 2 ≤
        pm.printedCBarY 1 * ((1 - sched.β 0) ^ 2 * (Real.pi / 2) ^ 2) -
          pm.printedCBarY 1 * (Real.pi / 2) ^ 2 := by
      have hy0_nn : 0 ≤ pm.printedCBarY 1 := by linarith only [hprintedY_bounds.1]
      have hdiff_ge : -2 * sched.β 0 ≤ (1 - sched.β 0) ^ 2 - 1 := by
        have hsq : 0 ≤ sched.β 0 ^ 2 := sq_nonneg _
        linarith only [hsq, show (1 - sched.β 0) ^ 2 - 1 = -2 * sched.β 0 + sched.β 0 ^ 2 by ring]
      have hmul := mul_le_mul_of_nonneg_left hdiff_ge (mul_nonneg hy0_nn (sq_nonneg (Real.pi / 2)))
      have heqL : pm.printedCBarY 1 * (Real.pi / 2) ^ 2 * (-2 * sched.β 0) =
          -4800 * sched.α 0 * (Real.pi / 2) ^ 2 := by
        rw [hβ_eq]
        calc pm.printedCBarY 1 * (Real.pi / 2) ^ 2 * (-2 * (pm.printedCBeta 1 * sched.α 0))
            = -2 * (pm.printedCBarY 1 * pm.printedCBeta 1) * sched.α 0 * (Real.pi / 2) ^ 2 := by
                ring
          _ = -2 * 2400 * sched.α 0 * (Real.pi / 2) ^ 2 := by rw [hcb]
          _ = -4800 * sched.α 0 * (Real.pi / 2) ^ 2 := by ring
      have heqR : pm.printedCBarY 1 * (Real.pi / 2) ^ 2 * ((1 - sched.β 0) ^ 2 - 1) =
          pm.printedCBarY 1 * ((1 - sched.β 0) ^ 2 * (Real.pi / 2) ^ 2) -
            pm.printedCBarY 1 * (Real.pi / 2) ^ 2 := by ring
      linarith only [hmul, heqL, heqR]
    simp only [zero_pow two_ne_zero, mul_zero, zero_div, add_zero]
    linarith only [hu_nn, hef_nn, heg_nn, hquad]
  have hint_rhs : (∫ ω, (-(sched.α 0 / 2) *
        ‖gradient P.globalUpperObj (Matrix.consensusMean
          (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x)‖ ^ 2 -
        (2 * pm.L_f ^ 2 / 1) * sched.α 0 *
          ‖P.yStarStack (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x -
            (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).y‖ ^ 2 -
        (1 / (1 - net.lam)) *
          ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x -
            Matrix.consensusBroadcast (Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x)‖ ^ 2 +
        (2 * sched.α 0 / 1) * ∑ i : Fin 1, ‖biasVec P π_f π_g fStoch gStoch pm.L_g 1 i
          ((diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x i)
          ((diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).y i)‖ ^ 2 +
        2 * 1 * sched.η 1 ^ 2 / (pm.cBarEta 1 1 * sched.α 0) * pm.σ_f ^ 2 +
        2 * 1 * sched.γ 1 ^ 2 / (pm.cBarGamma 1 * sched.α 0) * pm.σ_g ^ 2 +
        3 * pm.cBarU 1 1 * 1 * sched.η 1 ^ 2 / sched.α 0 * pm.σ_f ^ 2)
      ∂algMeasure 1 π_f π_g 1) =
      -(sched.α 0 * 20000 + 80000 * sched.α 0 * (Real.pi / 2) ^ 2) := by
    simp_rw [hpt_rhs]
    simp [integral_const]
  have hint_lhs : -4800 * sched.α 0 * (Real.pi / 2) ^ 2 ≤
      ∫ ω, ((P.globalUpperObj (Matrix.consensusMean
          (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).x) +
        pm.printedCBarY 1 * ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).y -
          P.yStarStack (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).x‖ ^ 2 +
        cBarX net.lam (alphaSeq ω_shift 1) *
          ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).x -
            Matrix.consensusBroadcast (Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).x)‖ ^ 2 +
        pm.cBarU 1 1 *
          ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).u -
            Matrix.consensusBroadcast (Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).u)‖ ^ 2 +
        ‖errF P π_f π_g fStoch gStoch pm.L_g 1
            (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1)‖ ^ 2 /
          (pm.cBarEta 1 1 * alphaSeq ω_shift ((1 : ℤ) - 1)) +
        ‖errG P (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1)‖ ^ 2 /
          (pm.cBarGamma 1 * alphaSeq ω_shift ((1 : ℤ) - 1))) -
      (P.globalUpperObj (Matrix.consensusMean
          (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x) +
        pm.printedCBarY 1 * ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).y -
          P.yStarStack (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x‖ ^ 2 +
        cBarX net.lam (alphaSeq ω_shift 0) *
          ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x -
            Matrix.consensusBroadcast (Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x)‖ ^ 2 +
        pm.cBarU 1 1 *
          ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).u -
            Matrix.consensusBroadcast (Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).u)‖ ^ 2 +
        ‖errF P π_f π_g fStoch gStoch pm.L_g 1
            (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0)‖ ^ 2 /
          (pm.cBarEta 1 1 * alphaSeq ω_shift ((0 : ℤ) - 1)) +
        ‖errG P (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0)‖ ^ 2 /
          (pm.cBarGamma 1 * alphaSeq ω_shift ((0 : ℤ) - 1)))) ∂algMeasure 1 π_f π_g 1 := by
    have hconst_int : Integrable (fun _ : AlgSample 1 (Fin 1) (Fin 1) (Fin 1) 1 ↦
        -4800 * sched.α 0 * (Real.pi / 2) ^ 2) (algMeasure 1 π_f π_g 1) := integrable_const _
    have hfin_int : Integrable (fun ω ↦
        (P.globalUpperObj (Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).x) +
          pm.printedCBarY 1 * ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).y -
            P.yStarStack (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).x‖ ^ 2 +
          cBarX net.lam (alphaSeq ω_shift 1) *
            ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).x -
              Matrix.consensusBroadcast (Matrix.consensusMean
                (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).x)‖ ^ 2 +
          pm.cBarU 1 1 *
            ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).u -
              Matrix.consensusBroadcast (Matrix.consensusMean
                (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1).u)‖ ^ 2 +
          ‖errF P π_f π_g fStoch gStoch pm.L_g 1
              (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1)‖ ^ 2 /
            (pm.cBarEta 1 1 * alphaSeq ω_shift ((1 : ℤ) - 1)) +
          ‖errG P (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 1)‖ ^ 2 /
            (pm.cBarGamma 1 * alphaSeq ω_shift ((1 : ℤ) - 1))) -
        (P.globalUpperObj (Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x) +
          pm.printedCBarY 1 * ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).y -
            P.yStarStack (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x‖ ^ 2 +
          cBarX net.lam (alphaSeq ω_shift 0) *
            ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x -
              Matrix.consensusBroadcast (Matrix.consensusMean
                (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).x)‖ ^ 2 +
          pm.cBarU 1 1 *
            ‖(diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).u -
              Matrix.consensusBroadcast (Matrix.consensusMean
                (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0).u)‖ ^ 2 +
          ‖errF P π_f π_g fStoch gStoch pm.L_g 1
              (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0)‖ ^ 2 /
            (pm.cBarEta 1 1 * alphaSeq ω_shift ((0 : ℤ) - 1)) +
          ‖errG P (diamondIter net fStoch gStoch pm.L_g 1 sched init ω 0)‖ ^ 2 /
            (pm.cBarGamma 1 * alphaSeq ω_shift ((0 : ℤ) - 1))))
        (algMeasure 1 π_f π_g 1) := Integrable.of_finite
    calc -4800 * sched.α 0 * (Real.pi / 2) ^ 2
        = ∫ _ω, (-4800 * sched.α 0 * (Real.pi / 2) ^ 2) ∂algMeasure 1 π_f π_g 1 := by
          simp [integral_const]
      _ ≤ _ := integral_mono hconst_int hfin_int hpt_lhs_ge
  have hα_pos : 0 < sched.α 0 := by change 0 < alphaSeq ω_shift 0; rw [hα0_num]; positivity
  have hpi_nn : 0 ≤ (Real.pi / 2) ^ 2 := sq_nonneg _
  have hgap : -(sched.α 0 * 20000 + 80000 * sched.α 0 * (Real.pi / 2) ^ 2) <
      -4800 * sched.α 0 * (Real.pi / 2) ^ 2 := by
    have h1 : 4800 * sched.α 0 * (Real.pi / 2) ^ 2 ≤ 80000 * sched.α 0 * (Real.pi / 2) ^ 2 := by
      have hmul : 0 ≤ sched.α 0 * (Real.pi / 2) ^ 2 := mul_nonneg hα_pos.le hpi_nn
      nlinarith only [hmul]
    have h2 : 0 < sched.α 0 * 20000 := by positivity
    linarith only [h1, h2]
  rw [hint_rhs]
  exact hgap.trans_le hint_lhs

end Papers.arxiv_2212_02376
