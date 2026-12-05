module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.Assumptions
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Derivative Symmetries, Hessian Positivity, and Taylor Remainder Bounds

This module formalizes the symmetry of the second-order and third-order Fréchet derivative
tensors, positive-semidefiniteness and boundary vanishing properties of the Hessian quadratic form
for convex functions, norm bounds for bilinear and trilinear tensor contractions, and uniform
Taylor expansion remainder bounds for $F$, $\nabla F$, $\nabla^2 F$, and $\nabla^3 F$ under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.iteratedFDeriv_two_symm`,
  `Papers.arxiv_2208_07996.hessianMatrix_symm`,
  `Papers.arxiv_2208_07996.iteratedFDeriv_three_symm_12`,
  `Papers.arxiv_2208_07996.iteratedFDeriv_three_symm_23`,
  `Papers.arxiv_2208_07996.iteratedFDeriv_three_symm_13`,
  `Papers.arxiv_2208_07996.thirdDerivTensor_symm_12`,
  `Papers.arxiv_2208_07996.thirdDerivTensor_symm_23`,
  `Papers.arxiv_2208_07996.thirdDerivTensor_symm_13`:
  symmetry of the Hessian matrix and third-order Fréchet derivative tensor under
  `HasBoundedFourthDeriv`.
- `Papers.arxiv_2208_07996.quadForm_hessianMatrix_nonneg`:
  positive-semidefiniteness of the Hessian quadratic form for convex $C^4$ functions.
- `Papers.arxiv_2208_07996.taylor_thirdDeriv_bound`,
  `Papers.arxiv_2208_07996.taylor_hessian_bound`,
  `Papers.arxiv_2208_07996.taylor_quadForm_hessian_bound`,
  `Papers.arxiv_2208_07996.taylor_inner_grad_bound`,
  `Papers.arxiv_2208_07996.taylor_grad_bound`,
  `Papers.arxiv_2208_07996.taylor_F_bound`:
  uniform Taylor expansion remainder bounds for $F$, $\nabla F$, $\nabla^2 F$, and $\nabla^3 F$
  under `HasBoundedFourthDeriv`.
- `Papers.arxiv_2208_07996.abs_quadForm_le_sum_abs_mul_norm_sq`,
  `Papers.arxiv_2208_07996.abs_thirdForm_le_sum_abs_mul_norm`:
  entrywise $\ell_1$ norm bounds on quadratic and trilinear forms.
- `Papers.arxiv_2208_07996.iteratedFDeriv_three_eq_zero_of_quadForm_hessianMatrix_eq_zero`:
  vanishing of the directional third Fréchet derivative $D^3 F(\mathbf{x})[\mathbf{v}, \mathbf{v},
  \mathbf{u}]$ whenever a convex $C^4$ function with bounded fourth derivative has
  $\|\mathbf{v}\|_{H(\mathbf{x})}^2 = 0$.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{assump:F}` (§3, Assumption 2): `iteratedFDeriv_two_symm`, `hessianMatrix_symm`,
  `iteratedFDeriv_three_symm_12`, `iteratedFDeriv_three_symm_23`, `iteratedFDeriv_three_symm_13`,
  `thirdDerivTensor_symm_12`, `thirdDerivTensor_symm_23`, `thirdDerivTensor_symm_13`,
  `quadForm_hessianMatrix_nonneg`,
  `iteratedFDeriv_three_eq_zero_of_quadForm_hessianMatrix_eq_zero`.
- `\label{lm:taylor}`,
  `\label{eqn:taylor3}` (§6.3, Lemma 1): `sum_hessianMatrix_eq_iteratedFDeriv`,
  `taylor_step_three_line`, `taylor_step_two_line`, `taylor_step_one_line`,
  `taylor_step_zero_line`, `taylor_F_bound`, `taylor_grad_bound`, `taylor_inner_grad_bound`,
  `taylor_hessian_bound`, `taylor_quadForm_hessian_bound`, `taylor_thirdDeriv_bound`,
  `abs_quadForm_le_sum_abs_mul_norm_sq`, `abs_thirdForm_le_sum_abs_mul_norm`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Symmetry and Positive-Semidefiniteness of Derivative Tensors -/

/-- Under `HasBoundedFourthDeriv F`, the second Fréchet derivative of $F$ is symmetric. -/
theorem iteratedFDeriv_two_symm {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) (x u v : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 2 F x ![u, v] = iteratedFDeriv ℝ 2 F x ![v, u] := by
  rcases (hasBoundedFourthDeriv_iff F).mp hF with ⟨hFcont, _⟩
  have hsymm : IsSymmSndFDerivAt ℝ F x :=
    hFcont.contDiffAt.isSymmSndFDerivAt (by simp; norm_num)
  exact hsymm.iteratedFDeriv_cons

/-- Symmetry of the Hessian matrix $H(\mathbf{x}) = \nabla^2 F(\mathbf{x})$ under
`HasBoundedFourthDeriv F`. -/
theorem hessianMatrix_symm {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) (x : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    hessianMatrix F x a b = hessianMatrix F x b a := by
  rw [hessianMatrix_apply, hessianMatrix_apply]
  exact iteratedFDeriv_two_symm hF x (stdBasis a) (stdBasis b)

/-- Under `HasBoundedFourthDeriv F`, the third Fréchet derivative of $F$ is symmetric in its
first two vector arguments. -/
theorem iteratedFDeriv_three_symm_12 {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) (x u v w : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 3 F x ![u, v, w] = iteratedFDeriv ℝ 3 F x ![v, u, w] := by
  rcases (hasBoundedFourthDeriv_iff F).mp hF with ⟨hFcont, _⟩
  have hcont : ContDiff ℝ 3 (fderiv ℝ F) :=
    hFcont.fderiv_right (m := 3) (by norm_num)
  have hsymm : IsSymmSndFDerivAt ℝ (fderiv ℝ F) x :=
    hcont.contDiffAt.isSymmSndFDerivAt (by simp; norm_num)
  have h1 : iteratedFDeriv ℝ 3 F x ![u, v, w] =
      iteratedFDeriv ℝ 2 (fderiv ℝ F) x ![u, v] w := by
    rw [iteratedFDeriv_succ_apply_right]
    have hinit : Fin.init ![u, v, w] = ![u, v] := by
      ext i
      fin_cases i <;> rfl
    rw [hinit]
    rfl
  have h2 : iteratedFDeriv ℝ 3 F x ![v, u, w] =
      iteratedFDeriv ℝ 2 (fderiv ℝ F) x ![v, u] w := by
    rw [iteratedFDeriv_succ_apply_right]
    have hinit : Fin.init ![v, u, w] = ![v, u] := by
      ext i
      fin_cases i <;> rfl
    rw [hinit]
    rfl
  rw [h1, h2, hsymm.iteratedFDeriv_cons]

/-- Under `HasBoundedFourthDeriv F`, the third Fréchet derivative of $F$ is symmetric in its
last two vector arguments. -/
theorem iteratedFDeriv_three_symm_23 {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) (x u v w : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 3 F x ![u, v, w] = iteratedFDeriv ℝ 3 F x ![u, w, v] := by
  rcases (hasBoundedFourthDeriv_iff F).mp hF with ⟨hFcont, _⟩
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 F) x :=
    hFcont.contDiffAt.differentiableAt_iteratedFDeriv (by norm_num)
  have h1 : iteratedFDeriv ℝ 3 F x ![u, v, w] =
      fderiv ℝ (fun y ↦ iteratedFDeriv ℝ 2 F y ![v, w]) x u := by
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    have htail : Fin.tail ![u, v, w] = ![v, w] := by
      ext i
      fin_cases i <;> rfl
    rw [htail]
    rfl
  have h2 : iteratedFDeriv ℝ 3 F x ![u, w, v] =
      fderiv ℝ (fun y ↦ iteratedFDeriv ℝ 2 F y ![w, v]) x u := by
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    have htail : Fin.tail ![u, w, v] = ![w, v] := by
      ext i
      fin_cases i <;> rfl
    rw [htail]
    rfl
  have hfun : (fun y ↦ iteratedFDeriv ℝ 2 F y ![v, w]) =
      (fun y ↦ iteratedFDeriv ℝ 2 F y ![w, v]) :=
    funext fun y ↦ iteratedFDeriv_two_symm hF y v w
  rw [h1, h2, hfun]

/-- Under `HasBoundedFourthDeriv F`, the third Fréchet derivative of $F$ is symmetric in its
first and third vector arguments. -/
theorem iteratedFDeriv_three_symm_13 {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) (x u v w : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 3 F x ![u, v, w] = iteratedFDeriv ℝ 3 F x ![w, v, u] := by
  rw [iteratedFDeriv_three_symm_12 hF, iteratedFDeriv_three_symm_23 hF,
    iteratedFDeriv_three_symm_12 hF]

/-- Symmetry of `thirdDerivTensor` under transposition of the first and second indices under
`HasBoundedFourthDeriv F`. -/
theorem thirdDerivTensor_symm_12 {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) (x : EuclideanSpace ℝ (Fin d)) (a b c : Fin d) :
    thirdDerivTensor F x a b c = thirdDerivTensor F x b a c := by
  rw [thirdDerivTensor_apply, thirdDerivTensor_apply]
  exact iteratedFDeriv_three_symm_12 hF x (stdBasis a) (stdBasis b) (stdBasis c)

/-- Symmetry of `thirdDerivTensor` under transposition of the second and third indices under
`HasBoundedFourthDeriv F`. -/
theorem thirdDerivTensor_symm_23 {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) (x : EuclideanSpace ℝ (Fin d)) (a b c : Fin d) :
    thirdDerivTensor F x a b c = thirdDerivTensor F x a c b := by
  rw [thirdDerivTensor_apply, thirdDerivTensor_apply]
  exact iteratedFDeriv_three_symm_23 hF x (stdBasis a) (stdBasis b) (stdBasis c)

/-- Symmetry of `thirdDerivTensor` under transposition of the first and third indices under
`HasBoundedFourthDeriv F`. -/
theorem thirdDerivTensor_symm_13 {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) (x : EuclideanSpace ℝ (Fin d)) (a b c : Fin d) :
    thirdDerivTensor F x a b c = thirdDerivTensor F x c b a := by
  rw [thirdDerivTensor_apply, thirdDerivTensor_apply]
  exact iteratedFDeriv_three_symm_13 hF x (stdBasis a) (stdBasis b) (stdBasis c)

private lemma hasDerivAt_iteratedFDeriv_line {d k : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 4 F) (hk : k < 4)
    (x h : EuclideanSpace ℝ (Fin d)) (m : Fin k → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ k F (x + s • h) m)
      (iteratedFDeriv ℝ (k + 1) F (x + t • h) (Fin.cons h m)) t := by
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k F) (x + t • h) :=
    hF.contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast hk)
  have h1 := hdiff.hasFDerivAt.continuousMultilinear_apply_const m
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  have hcomp := h1.comp_hasDerivAt t hline
  have heq : ((fderiv ℝ (iteratedFDeriv ℝ k F) (x + t • h)).flipMultilinear m) h =
      iteratedFDeriv ℝ (k + 1) F (x + t • h) (Fin.cons h m) := by
    rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
    rfl
  rw [← heq]
  exact hcomp

private lemma hasDerivAt_comp_line {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 4 F)
    (x h : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ F (x + s • h)) (fderiv ℝ F (x + t • h) h) t := by
  have hdiff : DifferentiableAt ℝ F (x + t • h) :=
    hF.contDiffAt.differentiableAt (by norm_num)
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  exact hdiff.hasFDerivAt.comp_hasDerivAt t hline

/-- Positive-semidefiniteness of the Hessian matrix $\nabla^2 F(\mathbf{x})$ for a function $F$
satisfying `IsConvexWithBoundedFourthDeriv`: for all $\mathbf{x}, \mathbf{v} \in \mathbb{R}^d$,
$\|\mathbf{v}\|_{H(\mathbf{x})}^2 = \mathbf{v}^T \nabla^2 F(\mathbf{x}) \mathbf{v} \ge 0$. -/
theorem quadForm_hessianMatrix_nonneg {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsConvexWithBoundedFourthDeriv F) (x v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ quadForm (hessianMatrix F x) v := by
  rcases (isConvexWithBoundedFourthDeriv_iff F).mp hF with ⟨hFconv, hFcont, _⟩
  rw [quadForm_hessianMatrix_eq_iteratedFDeriv]
  let φ : ℝ → ℝ := fun t ↦ F (x + t • v)
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    have hlin : x + (a * s + b * t) • v = a • (x + s • v) + b • (x + t • v) := by
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc x i + (a * s + b * t) * v i
          = (a + b) * x i + (a * s + b * t) * v i := by rw [hab, one_mul]
        _ = a * (x i + s * v i) + b * (x i + t * v i) := by ring
    dsimp [φ]
    rw [hlin]
    exact hFconv.2 trivial trivial ha hb hab
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (iteratedFDeriv ℝ 1 F (x + t • v) ![v]) t := by
    intro t
    rw [iteratedFDeriv_one_apply]
    exact hasDerivAt_comp_line hFcont x v t
  have hderiv_eq : deriv φ = fun t ↦ iteratedFDeriv ℝ 1 F (x + t • v) ![v] :=
    funext fun t ↦ (hφ_deriv t).deriv
  have hmono : Monotone (deriv φ) := by
    rw [← monotoneOn_univ]
    exact hφ_conv.monotoneOn_deriv fun t _ ↦ (hφ_deriv t).differentiableAt
  have hnonneg : 0 ≤ deriv (deriv φ) 0 := hmono.deriv_nonneg
  have hφ2 : HasDerivAt (deriv φ) (iteratedFDeriv ℝ 2 F (x + (0 : ℝ) • v) ![v, v]) 0 := by
    rw [hderiv_eq]
    convert hasDerivAt_iteratedFDeriv_line hFcont (by norm_num : 1 < 4) x v ![v] 0
    ext i
    fin_cases i <;> rfl
  rw [hφ2.deriv, zero_smul, add_zero] at hnonneg
  exact hnonneg

/-! ### Section 2: Multilinear Contractions and Taylor Expansion Remainder Bounds -/

private lemma continuousMultilinearMap_update_eq_sum_local {d k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    (m : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin k) (w : EuclideanSpace ℝ (Fin d)) :
    M (Function.update m i w) =
      ∑ a : Fin d, w a * M (Function.update m i (stdBasis a)) := by
  change M.toMultilinearMap (Function.update m i w) =
    ∑ a : Fin d, w a * M (Function.update m i (stdBasis a))
  conv_lhs => rw [eq_sum_stdBasis w]
  rw [M.map_update_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change M (Function.update m i (w a • stdBasis a)) =
    w a * M (Function.update m i (stdBasis a))
  rw [M.map_update_smul, smul_eq_mul]

/-- Bilinear contraction $\sum_{a,b=1}^d u^a H_{ab}(\mathbf{x}) v^b$ equals the second Fréchet
derivative $D^2 F(\mathbf{x})[\mathbf{u}, \mathbf{v}]$. -/
theorem sum_hessianMatrix_eq_iteratedFDeriv {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u v : EuclideanSpace ℝ (Fin d)) :
    (∑ a : Fin d, ∑ b : Fin d, u a * hessianMatrix F x a b * v b) =
      iteratedFDeriv ℝ 2 F x ![u, v] := by
  let M := iteratedFDeriv ℝ 2 F x
  have h0 : M ![u, v] = ∑ a : Fin d, u a * M ![stdBasis a, v] := by
    have hupd : Function.update ![u, v] (0 : Fin 2) u = ![u, v] := by
      ext i; fin_cases i <;> rfl
    have hupd' : ∀ a : Fin d,
        Function.update ![u, v] (0 : Fin 2) (stdBasis a) = ![stdBasis a, v] := fun a ↦ by
      ext i; fin_cases i <;> rfl
    simpa only [hupd, hupd'] using continuousMultilinearMap_update_eq_sum_local M ![u, v] 0 u
  have h1 : ∀ a : Fin d, M ![stdBasis a, v] =
      ∑ b : Fin d, v b * M ![stdBasis a, stdBasis b] := fun a ↦ by
    have hupd : Function.update ![stdBasis a, v] (1 : Fin 2) v = ![stdBasis a, v] := by
      ext i; fin_cases i <;> rfl
    have hupd' : ∀ b : Fin d,
        Function.update ![stdBasis a, v] (1 : Fin 2) (stdBasis b) =
          ![stdBasis a, stdBasis b] := fun b ↦ by
      ext i; fin_cases i <;> rfl
    simpa only [hupd, hupd'] using
      continuousMultilinearMap_update_eq_sum_local M ![stdBasis a, v] 1 v
  change (∑ a : Fin d, ∑ b : Fin d, u a * hessianMatrix F x a b * v b) = M ![u, v]
  rw [h0]
  simp_rw [h1, hessianMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_hessianMatrix_stdBasis_left {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    (∑ b : Fin d, hessianMatrix F x a b * v b) =
      iteratedFDeriv ℝ 2 F x ![stdBasis a, v] := by
  rw [← sum_hessianMatrix_eq_iteratedFDeriv]
  simp [stdBasis_apply]

private lemma sum_thirdDerivTensor_stdBasis_12 {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x w : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    (∑ c : Fin d, thirdDerivTensor F x a b c * w c) =
      iteratedFDeriv ℝ 3 F x ![stdBasis a, stdBasis b, w] := by
  rw [← thirdForm_thirdDerivTensor_eq_iteratedFDeriv, thirdForm_def]
  simp [stdBasis_apply]

private lemma sum_thirdDerivTensor_stdBasis_1 {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    (∑ b : Fin d, ∑ c : Fin d, thirdDerivTensor F x a b c * v b * w c) =
      iteratedFDeriv ℝ 3 F x ![stdBasis a, v, w] := by
  rw [← thirdForm_thirdDerivTensor_eq_iteratedFDeriv, thirdForm_def]
  simp [stdBasis_apply]

private lemma norm_iteratedFDeriv_four_apply_le {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : ℝ} (hM : ∀ z : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 4 F z‖ ≤ M)
    (z u₁ u₂ u₃ u₄ : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ 4 F z ![u₁, u₂, u₃, u₄]‖ ≤ M * ‖u₁‖ * ‖u₂‖ * ‖u₃‖ * ‖u₄‖ := by
  have hop := (iteratedFDeriv ℝ 4 F z).le_opNorm ![u₁, u₂, u₃, u₄]
  have hprod : (∏ i : Fin 4, ‖![u₁, u₂, u₃, u₄] i‖) = ‖u₁‖ * ‖u₂‖ * ‖u₃‖ * ‖u₄‖ := by
    rw [Fin.prod_univ_four]
    rfl
  rw [hprod] at hop
  have hmul : ‖iteratedFDeriv ℝ 4 F z‖ * (‖u₁‖ * ‖u₂‖ * ‖u₃‖ * ‖u₄‖) ≤
      M * (‖u₁‖ * ‖u₂‖ * ‖u₃‖ * ‖u₄‖) :=
    mul_le_mul_of_nonneg_right (hM z) (by positivity)
  linarith

/-- Zeroth-order Taylor remainder bound along a line segment for the third Fréchet derivative
$D^3 F(\mathbf{x} + t(\mathbf{y} - \mathbf{x}))$ of a $C^4$ function with fourth derivative
bounded in operator norm by $M$. -/
theorem taylor_step_three_line {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 4 F) {M : ℝ}
    (hM : ∀ z : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 4 F z‖ ≤ M)
    (x y u v w : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖iteratedFDeriv ℝ 3 F (x + t • (y - x)) ![u, v, w] -
      iteratedFDeriv ℝ 3 F x ![u, v, w]‖ ≤
      M * ‖y - x‖ * ‖u‖ * ‖v‖ * ‖w‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg (iteratedFDeriv ℝ 4 F x)).trans (hM x)
  let g : ℝ → ℝ := fun s ↦
    iteratedFDeriv ℝ 3 F (x + s • (y - x)) ![u, v, w] -
      iteratedFDeriv ℝ 3 F x ![u, v, w]
  let g' : ℝ → ℝ := fun s ↦
    iteratedFDeriv ℝ 4 F (x + s • (y - x)) ![y - x, u, v, w]
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' s) (Icc (0 : ℝ) 1) s := by
    intro s _
    have hd : HasDerivAt g (g' s) s := by
      simpa [g, g'] using
        (hasDerivAt_iteratedFDeriv_line hF (by norm_num : 3 < 4) x (y - x) ![u, v, w] s).sub_const
          (iteratedFDeriv ℝ 3 F x ![u, v, w])
    exact hd.hasDerivWithinAt
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1, ‖g' s‖ ≤ M * ‖y - x‖ * ‖u‖ * ‖v‖ * ‖w‖ :=
    fun s _ ↦ norm_iteratedFDeriv_four_apply_le hM (x + s • (y - x)) (y - x) u v w
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment' hg hbound t ht
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero] at hseg
  have htle : (M * ‖y - x‖ * ‖u‖ * ‖v‖ * ‖w‖) * t ≤ M * ‖y - x‖ * ‖u‖ * ‖v‖ * ‖w‖ := by
    nlinarith [ht.2, show 0 ≤ M * ‖y - x‖ * ‖u‖ * ‖v‖ * ‖w‖ by positivity]
  exact hseg.trans htle

/-- First-order Taylor remainder bound along a line segment for the second Fréchet derivative
$D^2 F(\mathbf{x} + t(\mathbf{y} - \mathbf{x}))$ of a $C^4$ function with fourth derivative
bounded in operator norm by $M$. -/
theorem taylor_step_two_line {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 4 F) {M : ℝ}
    (hM : ∀ z : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 4 F z‖ ≤ M)
    (x y u v : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖iteratedFDeriv ℝ 2 F (x + t • (y - x)) ![u, v] -
      (iteratedFDeriv ℝ 2 F x ![u, v] +
        t * iteratedFDeriv ℝ 3 F x ![y - x, u, v])‖ ≤
      M * ‖u‖ * ‖v‖ * ‖y - x‖ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg (iteratedFDeriv ℝ 4 F x)).trans (hM x)
  let g : ℝ → ℝ := fun s ↦
    iteratedFDeriv ℝ 2 F (x + s • (y - x)) ![u, v] -
      (iteratedFDeriv ℝ 2 F x ![u, v] + s * iteratedFDeriv ℝ 3 F x ![y - x, u, v])
  let g' : ℝ → ℝ := fun s ↦
    iteratedFDeriv ℝ 3 F (x + s • (y - x)) ![y - x, u, v] -
      iteratedFDeriv ℝ 3 F x ![y - x, u, v]
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' s) (Icc (0 : ℝ) 1) s := by
    intro s _
    have hd1 : HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ 2 F (x + s • (y - x)) ![u, v])
        (iteratedFDeriv ℝ 3 F (x + s • (y - x)) ![y - x, u, v]) s := by
      simpa using hasDerivAt_iteratedFDeriv_line hF (by norm_num : 2 < 4) x (y - x) ![u, v] s
    have hd2 : HasDerivAt
        (fun s : ℝ ↦ iteratedFDeriv ℝ 2 F x ![u, v] +
          s * iteratedFDeriv ℝ 3 F x ![y - x, u, v])
        (iteratedFDeriv ℝ 3 F x ![y - x, u, v]) s := by
      simpa using ((hasDerivAt_id s).mul_const
        (iteratedFDeriv ℝ 3 F x ![y - x, u, v])).const_add
        (iteratedFDeriv ℝ 2 F x ![u, v])
    exact (hd1.sub hd2).hasDerivWithinAt
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1, ‖g' s‖ ≤ M * ‖u‖ * ‖v‖ * ‖y - x‖ ^ 2 := by
    intro s hs
    have h3 := taylor_step_three_line hF hM x y (y - x) u v (Ico_subset_Icc_self hs)
    calc ‖g' s‖
        ≤ M * ‖y - x‖ * ‖y - x‖ * ‖u‖ * ‖v‖ := h3
      _ = M * ‖u‖ * ‖v‖ * ‖y - x‖ ^ 2 := by ring
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment' hg hbound t ht
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero] at hseg
  have htle : (M * ‖u‖ * ‖v‖ * ‖y - x‖ ^ 2) * t ≤ M * ‖u‖ * ‖v‖ * ‖y - x‖ ^ 2 := by
    nlinarith [ht.2, show 0 ≤ M * ‖u‖ * ‖v‖ * ‖y - x‖ ^ 2 by positivity]
  exact hseg.trans htle

/-- Second-order Taylor remainder bound along a line segment for the first Fréchet derivative
$DF(\mathbf{x} + t(\mathbf{y} - \mathbf{x}))$ of a $C^4$ function with fourth derivative bounded
in operator norm by $M$. -/
theorem taylor_step_one_line {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 4 F) {M : ℝ}
    (hM : ∀ z : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 4 F z‖ ≤ M)
    (x y v : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖iteratedFDeriv ℝ 1 F (x + t • (y - x)) ![v] -
      (iteratedFDeriv ℝ 1 F x ![v] +
        t * iteratedFDeriv ℝ 2 F x ![y - x, v] +
        (t ^ 2 / 2) * iteratedFDeriv ℝ 3 F x ![y - x, y - x, v])‖ ≤
      M * ‖v‖ * ‖y - x‖ ^ 3 := by
  have hM0 : 0 ≤ M := (norm_nonneg (iteratedFDeriv ℝ 4 F x)).trans (hM x)
  let g : ℝ → ℝ := fun s ↦
    iteratedFDeriv ℝ 1 F (x + s • (y - x)) ![v] -
      (iteratedFDeriv ℝ 1 F x ![v] +
        s * iteratedFDeriv ℝ 2 F x ![y - x, v] +
        (s ^ 2 / 2) * iteratedFDeriv ℝ 3 F x ![y - x, y - x, v])
  let g' : ℝ → ℝ := fun s ↦
    iteratedFDeriv ℝ 2 F (x + s • (y - x)) ![y - x, v] -
      (iteratedFDeriv ℝ 2 F x ![y - x, v] +
        s * iteratedFDeriv ℝ 3 F x ![y - x, y - x, v])
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' s) (Icc (0 : ℝ) 1) s := by
    intro s _
    have hd1 : HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ 1 F (x + s • (y - x)) ![v])
        (iteratedFDeriv ℝ 2 F (x + s • (y - x)) ![y - x, v]) s := by
      simpa using hasDerivAt_iteratedFDeriv_line hF (by norm_num : 1 < 4) x (y - x) ![v] s
    have hd_lin : HasDerivAt
        (fun s : ℝ ↦ iteratedFDeriv ℝ 1 F x ![v] + s * iteratedFDeriv ℝ 2 F x ![y - x, v])
        (iteratedFDeriv ℝ 2 F x ![y - x, v]) s := by
      simpa using ((hasDerivAt_id s).mul_const
        (iteratedFDeriv ℝ 2 F x ![y - x, v])).const_add
        (iteratedFDeriv ℝ 1 F x ![v])
    have hd_quad : HasDerivAt
        (fun s : ℝ ↦ (s ^ 2 / 2) * iteratedFDeriv ℝ 3 F x ![y - x, y - x, v])
        (s * iteratedFDeriv ℝ 3 F x ![y - x, y - x, v]) s := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) s s := by
        convert ((hasDerivAt_pow 2 s).div_const (2 : ℝ)) using 1
        ring
      simpa using hsq.mul_const (iteratedFDeriv ℝ 3 F x ![y - x, y - x, v])
    exact (hd1.sub (hd_lin.add hd_quad)).hasDerivWithinAt
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1, ‖g' s‖ ≤ M * ‖v‖ * ‖y - x‖ ^ 3 := by
    intro s hs
    have h2 := taylor_step_two_line hF hM x y (y - x) v (Ico_subset_Icc_self hs)
    calc ‖g' s‖
        ≤ M * ‖y - x‖ * ‖v‖ * ‖y - x‖ ^ 2 := h2
      _ = M * ‖v‖ * ‖y - x‖ ^ 3 := by ring
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment' hg hbound t ht
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero] at hseg
  have htle : (M * ‖v‖ * ‖y - x‖ ^ 3) * t ≤ M * ‖v‖ * ‖y - x‖ ^ 3 := by
    nlinarith [ht.2, show 0 ≤ M * ‖v‖ * ‖y - x‖ ^ 3 by positivity]
  exact hseg.trans htle

/-- Third-order Taylor remainder bound for $F(\mathbf{y})$ around $\mathbf{x}$ for a $C^4$
function with fourth derivative bounded in operator norm by $M$. -/
theorem taylor_step_zero_line {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 4 F) {M : ℝ}
    (hM : ∀ z : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 4 F z‖ ≤ M)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖F y -
      (F x +
        iteratedFDeriv ℝ 1 F x ![y - x] +
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 F x ![y - x, y - x] +
        (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 F x ![y - x, y - x, y - x])‖ ≤
      M * ‖y - x‖ ^ 4 := by
  let g : ℝ → ℝ := fun s ↦
    F (x + s • (y - x)) -
      (F x +
        s * iteratedFDeriv ℝ 1 F x ![y - x] +
        (s ^ 2 / 2) * iteratedFDeriv ℝ 2 F x ![y - x, y - x] +
        (s ^ 3 / 6) * iteratedFDeriv ℝ 3 F x ![y - x, y - x, y - x])
  let g' : ℝ → ℝ := fun s ↦
    iteratedFDeriv ℝ 1 F (x + s • (y - x)) ![y - x] -
      (iteratedFDeriv ℝ 1 F x ![y - x] +
        s * iteratedFDeriv ℝ 2 F x ![y - x, y - x] +
        (s ^ 2 / 2) * iteratedFDeriv ℝ 3 F x ![y - x, y - x, y - x])
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' s) (Icc (0 : ℝ) 1) s := by
    intro s _
    have hd1 : HasDerivAt (fun s : ℝ ↦ F (x + s • (y - x)))
        (iteratedFDeriv ℝ 1 F (x + s • (y - x)) ![y - x]) s := by
      rw [iteratedFDeriv_one_apply]
      exact hasDerivAt_comp_line hF x (y - x) s
    have hd_lin : HasDerivAt
        (fun s : ℝ ↦ F x + s * iteratedFDeriv ℝ 1 F x ![y - x])
        (iteratedFDeriv ℝ 1 F x ![y - x]) s := by
      simpa using ((hasDerivAt_id s).mul_const
        (iteratedFDeriv ℝ 1 F x ![y - x])).const_add (F x)
    have hd_quad : HasDerivAt
        (fun s : ℝ ↦ (s ^ 2 / 2) * iteratedFDeriv ℝ 2 F x ![y - x, y - x])
        (s * iteratedFDeriv ℝ 2 F x ![y - x, y - x]) s := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) s s := by
        convert ((hasDerivAt_pow 2 s).div_const (2 : ℝ)) using 1
        ring
      simpa using hsq.mul_const (iteratedFDeriv ℝ 2 F x ![y - x, y - x])
    have hd_cub : HasDerivAt
        (fun s : ℝ ↦ (s ^ 3 / 6) * iteratedFDeriv ℝ 3 F x ![y - x, y - x, y - x])
        ((s ^ 2 / 2) * iteratedFDeriv ℝ 3 F x ![y - x, y - x, y - x]) s := by
      have hcub : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (s ^ 2 / 2) s := by
        convert ((hasDerivAt_pow 3 s).div_const (6 : ℝ)) using 1
        ring
      simpa using hcub.mul_const (iteratedFDeriv ℝ 3 F x ![y - x, y - x, y - x])
    exact (hd1.sub ((hd_lin.add hd_quad).add hd_cub)).hasDerivWithinAt
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1, ‖g' s‖ ≤ M * ‖y - x‖ ^ 4 := by
    intro s hs
    have h1 := taylor_step_one_line hF hM x y (y - x) (Ico_subset_Icc_self hs)
    calc ‖g' s‖
        ≤ M * ‖y - x‖ * ‖y - x‖ ^ 3 := h1
      _ = M * ‖y - x‖ ^ 4 := by ring
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment_01' hg hbound
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = F y -
      (F x +
        iteratedFDeriv ℝ 1 F x ![y - x] +
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 F x ![y - x, y - x] +
        (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 F x ![y - x, y - x, y - x]) := by
    simp [g]
  rw [hg0, sub_zero, hg1] at hseg
  exact hseg

/-- Uniform Lipschitz bound on the third-order derivative tensor $\nabla^3 F$ and its trilinear
form under `HasBoundedFourthDeriv F`. -/
theorem taylor_thirdDeriv_bound {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (x y : EuclideanSpace ℝ (Fin d)) (a b c : Fin d),
        |thirdDerivTensor F y a b c - thirdDerivTensor F x a b c| ≤ C * ‖y - x‖) ∧
      (∀ x y u v w : EuclideanSpace ℝ (Fin d),
        |thirdForm (thirdDerivTensor F y) u v w -
          thirdForm (thirdDerivTensor F x) u v w| ≤
          C * ‖y - x‖ * ‖u‖ * ‖v‖ * ‖w‖) := by
  rcases (hasBoundedFourthDeriv_iff F).mp hF with ⟨hFcont, M, hM0, hM⟩
  have hform : ∀ x y u v w : EuclideanSpace ℝ (Fin d),
      |thirdForm (thirdDerivTensor F y) u v w -
        thirdForm (thirdDerivTensor F x) u v w| ≤
        M * ‖y - x‖ * ‖u‖ * ‖v‖ * ‖w‖ := by
    intro x y u v w
    rw [thirdForm_thirdDerivTensor_eq_iteratedFDeriv,
      thirdForm_thirdDerivTensor_eq_iteratedFDeriv]
    have h1 := taylor_step_three_line hFcont hM x y u v w
      (right_mem_Icc.mpr zero_le_one)
    simpa [Real.norm_eq_abs] using h1
  refine ⟨M, hM0, ?_, hform⟩
  intro x y a b c
  have h := hform x y (stdBasis a) (stdBasis b) (stdBasis c)
  rw [thirdForm_thirdDerivTensor_eq_iteratedFDeriv,
    thirdForm_thirdDerivTensor_eq_iteratedFDeriv,
    norm_stdBasis, norm_stdBasis, norm_stdBasis, mul_one, mul_one, mul_one] at h
  rw [thirdDerivTensor_apply, thirdDerivTensor_apply]
  exact h

/-- First-order Taylor expansion bound for the Hessian matrix $\nabla^2 F(\mathbf{y})$ around
$\mathbf{x}$ under `HasBoundedFourthDeriv F`. -/
theorem taylor_hessian_bound {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y : EuclideanSpace ℝ (Fin d)) (a b : Fin d),
      |hessianMatrix F y a b -
        (hessianMatrix F x a b +
          ∑ c : Fin d, thirdDerivTensor F x a b c * (y c - x c))| ≤
        C * ‖y - x‖ ^ 2 := by
  rcases (hasBoundedFourthDeriv_iff F).mp hF with ⟨hFcont, M, hM0, hM⟩
  refine ⟨M, hM0, fun x y a b ↦ ?_⟩
  have h := taylor_step_two_line hFcont hM x y (stdBasis a) (stdBasis b)
    (right_mem_Icc.mpr zero_le_one)
  have hsymm : iteratedFDeriv ℝ 3 F x ![y - x, stdBasis a, stdBasis b] =
      iteratedFDeriv ℝ 3 F x ![stdBasis a, stdBasis b, y - x] := by
    rw [iteratedFDeriv_three_symm_12 hF, iteratedFDeriv_three_symm_23 hF]
  have hsum : (∑ c : Fin d, thirdDerivTensor F x a b c * (y c - x c)) =
      iteratedFDeriv ℝ 3 F x ![stdBasis a, stdBasis b, y - x] :=
    sum_thirdDerivTensor_stdBasis_12 F x (y - x) a b
  rw [one_smul, add_sub_cancel, one_mul, hsymm, ← hsum,
    norm_stdBasis, norm_stdBasis, mul_one, mul_one, Real.norm_eq_abs] at h
  rw [hessianMatrix_apply, hessianMatrix_apply]
  exact h

/-- First-order Taylor expansion bound for the Hessian quadratic form
$\|\mathbf{v}\|_{H(\mathbf{y})}^2 - \|\mathbf{v}\|_{H(\mathbf{x})}^2$ under
`HasBoundedFourthDeriv F`. -/
theorem taylor_quadForm_hessian_bound {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y v : EuclideanSpace ℝ (Fin d),
      |quadForm (hessianMatrix F y) v -
        quadForm (hessianMatrix F x) v -
        thirdForm (thirdDerivTensor F x) v v (y - x)| ≤
        C * ‖v‖ ^ 2 * ‖y - x‖ ^ 2 := by
  rcases (hasBoundedFourthDeriv_iff F).mp hF with ⟨hFcont, M, hM0, hM⟩
  refine ⟨M, hM0, fun x y v ↦ ?_⟩
  have h := taylor_step_two_line hFcont hM x y v v (right_mem_Icc.mpr zero_le_one)
  have hsymm : iteratedFDeriv ℝ 3 F x ![y - x, v, v] =
      iteratedFDeriv ℝ 3 F x ![v, v, y - x] := by
    rw [iteratedFDeriv_three_symm_12 hF, iteratedFDeriv_three_symm_23 hF]
  rw [one_smul, add_sub_cancel, one_mul, hsymm,
    ← quadForm_hessianMatrix_eq_iteratedFDeriv,
    ← quadForm_hessianMatrix_eq_iteratedFDeriv,
    ← thirdForm_thirdDerivTensor_eq_iteratedFDeriv,
    ← sub_sub, Real.norm_eq_abs] at h
  calc |quadForm (hessianMatrix F y) v - quadForm (hessianMatrix F x) v -
        thirdForm (thirdDerivTensor F x) v v (y - x)|
      ≤ M * ‖v‖ * ‖v‖ * ‖y - x‖ ^ 2 := h
    _ = M * ‖v‖ ^ 2 * ‖y - x‖ ^ 2 := by ring

/-- Second-order Taylor expansion bound for the gradient inner product
$\langle \nabla F(\mathbf{y}), \mathbf{v} \rangle$ around $\mathbf{x}$ under
`HasBoundedFourthDeriv F`. -/
theorem taylor_inner_grad_bound {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y v : EuclideanSpace ℝ (Fin d),
      |⟪gradVec F y, v⟫_ℝ -
        (⟪gradVec F x, v⟫_ℝ +
          ∑ a : Fin d, ∑ b : Fin d, v a * hessianMatrix F x a b * (y b - x b) +
          (1 / 2 : ℝ) * thirdForm (thirdDerivTensor F x) v (y - x) (y - x))| ≤
        C * ‖v‖ * ‖y - x‖ ^ 3 := by
  rcases (hasBoundedFourthDeriv_iff F).mp hF with ⟨hFcont, M, hM0, hM⟩
  refine ⟨M, hM0, fun x y v ↦ ?_⟩
  have h := taylor_step_one_line hFcont hM x y v (right_mem_Icc.mpr zero_le_one)
  have hsymm2 : iteratedFDeriv ℝ 2 F x ![y - x, v] =
      iteratedFDeriv ℝ 2 F x ![v, y - x] :=
    iteratedFDeriv_two_symm hF x (y - x) v
  have hsymm3 : iteratedFDeriv ℝ 3 F x ![y - x, y - x, v] =
      iteratedFDeriv ℝ 3 F x ![v, y - x, y - x] := by
    rw [iteratedFDeriv_three_symm_23 hF, iteratedFDeriv_three_symm_12 hF]
  have hsum2 : (∑ a : Fin d, ∑ b : Fin d, v a * hessianMatrix F x a b * (y b - x b)) =
      iteratedFDeriv ℝ 2 F x ![v, y - x] :=
    sum_hessianMatrix_eq_iteratedFDeriv F x v (y - x)
  rw [one_smul, add_sub_cancel, one_mul, one_pow,
    iteratedFDeriv_one_apply, iteratedFDeriv_one_apply,
    ← inner_gradVec_eq_fderiv, ← inner_gradVec_eq_fderiv,
    hsymm2, hsymm3, ← hsum2,
    ← thirdForm_thirdDerivTensor_eq_iteratedFDeriv, Real.norm_eq_abs] at h
  exact h

/-- Second-order Taylor expansion bound for the gradient coordinates $(\nabla F(\mathbf{y}))^a$
around $\mathbf{x}$ under `HasBoundedFourthDeriv F`. -/
theorem taylor_grad_bound {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y : EuclideanSpace ℝ (Fin d)) (a : Fin d),
      |gradVec F y a -
        (gradVec F x a +
          ∑ b : Fin d, hessianMatrix F x a b * (y b - x b) +
          (1 / 2 : ℝ) * ∑ b : Fin d, ∑ c : Fin d,
            thirdDerivTensor F x a b c * (y b - x b) * (y c - x c))| ≤
        C * ‖y - x‖ ^ 3 := by
  rcases (hasBoundedFourthDeriv_iff F).mp hF with ⟨hFcont, M, hM0, hM⟩
  refine ⟨M, hM0, fun x y a ↦ ?_⟩
  have h := taylor_step_one_line hFcont hM x y (stdBasis a) (right_mem_Icc.mpr zero_le_one)
  have hsymm2 : iteratedFDeriv ℝ 2 F x ![y - x, stdBasis a] =
      iteratedFDeriv ℝ 2 F x ![stdBasis a, y - x] :=
    iteratedFDeriv_two_symm hF x (y - x) (stdBasis a)
  have hsymm3 : iteratedFDeriv ℝ 3 F x ![y - x, y - x, stdBasis a] =
      iteratedFDeriv ℝ 3 F x ![stdBasis a, y - x, y - x] := by
    rw [iteratedFDeriv_three_symm_23 hF, iteratedFDeriv_three_symm_12 hF]
  have hsum2 : (∑ b : Fin d, hessianMatrix F x a b * (y b - x b)) =
      iteratedFDeriv ℝ 2 F x ![stdBasis a, y - x] :=
    sum_hessianMatrix_stdBasis_left F x (y - x) a
  have hsum3 : (∑ b : Fin d, ∑ c : Fin d,
      thirdDerivTensor F x a b c * (y b - x b) * (y c - x c)) =
      iteratedFDeriv ℝ 3 F x ![stdBasis a, y - x, y - x] :=
    sum_thirdDerivTensor_stdBasis_1 F x (y - x) (y - x) a
  rw [one_smul, add_sub_cancel, one_mul, one_pow,
    iteratedFDeriv_one_apply, iteratedFDeriv_one_apply,
    hsymm2, hsymm3, ← hsum2, ← hsum3,
    norm_stdBasis, mul_one, Real.norm_eq_abs] at h
  rw [gradVec_apply, gradVec_apply]
  exact h

/-- Third-order Taylor expansion bound for $F(\mathbf{y})$ around $\mathbf{x}$ with fourth-order
remainder under `HasBoundedFourthDeriv F`. -/
theorem taylor_F_bound {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      |F y -
        (F x + ⟪gradVec F x, y - x⟫_ℝ +
          (1 / 2 : ℝ) * quadForm (hessianMatrix F x) (y - x) +
          (1 / 6 : ℝ) * thirdForm (thirdDerivTensor F x) (y - x) (y - x) (y - x))| ≤
        C * ‖y - x‖ ^ 4 := by
  rcases (hasBoundedFourthDeriv_iff F).mp hF with ⟨hFcont, M, hM0, hM⟩
  refine ⟨M, hM0, fun x y ↦ ?_⟩
  have h := taylor_step_zero_line hFcont hM x y
  rw [iteratedFDeriv_one_apply, ← inner_gradVec_eq_fderiv,
    ← quadForm_hessianMatrix_eq_iteratedFDeriv,
    ← thirdForm_thirdDerivTensor_eq_iteratedFDeriv, Real.norm_eq_abs] at h
  exact h

/-! ### Section 3: Entrywise Contraction Bounds and Boundary Hessian Vanishing -/

private lemma abs_coord_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    |v a| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v a

/-- Entrywise $\ell_1$ upper bound on a quadratic form:
$|\mathbf{v}^T A \mathbf{v}| \le (\sum_{a,b=1}^d |A_{ab}|) \|\mathbf{v}\|^2$. -/
theorem abs_quadForm_le_sum_abs_mul_norm_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    |quadForm A v| ≤ (∑ a : Fin d, ∑ b : Fin d, |A a b|) * ‖v‖ ^ 2 := by
  rw [quadForm_def, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have hvab : |v a| * |v b| ≤ ‖v‖ * ‖v‖ :=
    mul_le_mul (abs_coord_le_norm v a) (abs_coord_le_norm v b) (abs_nonneg _) (norm_nonneg v)
  calc |v a| * |A a b| * |v b|
      = |A a b| * (|v a| * |v b|) := by ring
    _ ≤ |A a b| * (‖v‖ * ‖v‖) := mul_le_mul_of_nonneg_left hvab (abs_nonneg _)
    _ = |A a b| * ‖v‖ ^ 2 := by ring

/-- Entrywise $\ell_1$ upper bound on a trilinear form:
$|T_{abc} u^a v^b w^c| \le (\sum_{a,b,c=1}^d |T_{abc}|) \|\mathbf{u}\| \|\mathbf{v}\|
\|\mathbf{w}\|$. -/
theorem abs_thirdForm_le_sum_abs_mul_norm {d : ℕ} (T : Fin d → Fin d → Fin d → ℝ)
    (u v w : EuclideanSpace ℝ (Fin d)) :
    |thirdForm T u v w| ≤
      (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |T a b c|) * ‖u‖ * ‖v‖ * ‖w‖ := by
  rw [thirdForm_def, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  rw [abs_mul, abs_mul, abs_mul]
  have huv : |u a| * |v b| ≤ ‖u‖ * ‖v‖ :=
    mul_le_mul (abs_coord_le_norm u a) (abs_coord_le_norm v b) (abs_nonneg _) (norm_nonneg u)
  have huvw : |u a| * |v b| * |w c| ≤ ‖u‖ * ‖v‖ * ‖w‖ :=
    mul_le_mul huv (abs_coord_le_norm w c) (abs_nonneg _) (by positivity)
  calc |T a b c| * |u a| * |v b| * |w c|
      = |T a b c| * (|u a| * |v b| * |w c|) := by ring
    _ ≤ |T a b c| * (‖u‖ * ‖v‖ * ‖w‖) := mul_le_mul_of_nonneg_left huvw (abs_nonneg _)
    _ = |T a b c| * ‖u‖ * ‖v‖ * ‖w‖ := by ring

private lemma thirdForm_smul_right {d : ℕ} (T : Fin d → Fin d → Fin d → ℝ)
    (u v w : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    thirdForm T u v (s • w) = s * thirdForm T u v w := by
  simp only [thirdForm_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ by ring

/-- If $F$ satisfies `IsConvexWithBoundedFourthDeriv` and its Hessian quadratic form vanishes at
$(\mathbf{x}, \mathbf{v})$, then the directional third Fréchet derivative
$D^3 F(\mathbf{x})[\mathbf{v}, \mathbf{v}, \mathbf{u}]$ vanishes for every direction
$\mathbf{u} \in \mathbb{R}^d$. -/
theorem iteratedFDeriv_three_eq_zero_of_quadForm_hessianMatrix_eq_zero {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsConvexWithBoundedFourthDeriv F)
    {x v : EuclideanSpace ℝ (Fin d)} (hv : quadForm (hessianMatrix F x) v = 0)
    (u : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 3 F x ![v, v, u] = 0 := by
  rcases taylor_quadForm_hessian_bound hF.hasBoundedFourthDeriv with ⟨C, hC0, hC⟩
  let D : ℝ := thirdForm (thirdDerivTensor F x) v v u
  let K : ℝ := C * ‖v‖ ^ 2 * ‖u‖ ^ 2
  have hK0 : 0 ≤ K := by positivity
  have hineq : ∀ s : ℝ, -s * D ≤ K * s ^ 2 := by
    intro s
    have hrem := (abs_le.mp (hC x (x + s • u) v)).2
    rw [add_sub_cancel_left, hv, sub_zero, thirdForm_smul_right, norm_smul,
      Real.norm_eq_abs] at hrem
    have hnonneg : 0 ≤ quadForm (hessianMatrix F (x + s • u)) v :=
      quadForm_hessianMatrix_nonneg hF (x + s • u) v
    have hrhs : C * ‖v‖ ^ 2 * (|s| * ‖u‖) ^ 2 = K * s ^ 2 := by
      dsimp [K]
      rw [mul_pow, sq_abs]
      ring
    rw [hrhs] at hrem
    linarith
  have hK1_pos : (0 : ℝ) < K + 1 := by linarith
  have hK1_ne : K + 1 ≠ 0 := hK1_pos.ne'
  have hs := hineq (-D / (2 * (K + 1)))
  have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4 * (K + 1) ^ 2)
  have hlhs : 4 * (K + 1) ^ 2 * (-(-D / (2 * (K + 1))) * D) = 2 * (K + 1) * D ^ 2 := by
    field_simp [hK1_ne]
    ring
  have hrhs : 4 * (K + 1) ^ 2 * (K * (-D / (2 * (K + 1))) ^ 2) = K * D ^ 2 := by
    field_simp [hK1_ne]
    ring
  rw [hlhs, hrhs] at hm
  have hD_sq_nonneg : 0 ≤ D ^ 2 := sq_nonneg D
  have hKD_nonneg : 0 ≤ K * D ^ 2 := mul_nonneg hK0 hD_sq_nonneg
  have hD_sq_zero : D ^ 2 = 0 := by linarith
  have hD_zero : D = 0 := sq_eq_zero_iff.mp hD_sq_zero
  rw [← thirdForm_thirdDerivTensor_eq_iteratedFDeriv]
  exact hD_zero

end Papers.arxiv_2208_07996
