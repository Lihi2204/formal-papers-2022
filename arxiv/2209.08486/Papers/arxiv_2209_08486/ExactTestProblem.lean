module

/- Source paper attribution (adapted work):
   Adapted from: Pelin G. Geredeli, Carson Givens, and Ahmed Zytoon, "Numerical Approximations
   for the Null Controllers of Structurally Damped Plate Dynamics", arXiv:2209.08486 (v1),
   https://arxiv.org/abs/2209.08486.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import PaperLib.Analysis.PDE.RectangleSpectrum
public import Papers.arxiv_2209_08486.DampedPlateMatrix

/-!
# Exact Test Problem on $(0, \pi)^2$ and Overdamped Modal Solutions

This module formalizes the explicit exact solution construction from Section 7 and the numerical
test problem from Section 5 of Geredeli–Givens–Zytoon (`arXiv:2209.08486v1`) on the square
domain $\Omega = (0, \pi)^2$:

1. **Domain $(0, \pi)^2$ and Exact Dirichlet Eigenpairs**: `piSquareDomain`, its boundedness,
   nonemptiness, and membership characterization; the $L^2$-normalized Dirichlet Laplacian
   eigenmodes `piSquareSineMode m n` with exact eigenvalues $m^2 + n^2$ ($m, n \ge 1$) and full
   Dirichlet spectrum characterization `isDirichletEigenvalue_piSquareDomain_iff`; and the $(2, 2)$
   spatial mode `testModeSpatial` ($\lambda_{2,2} = 8$, Fourier inner product $\pi / 2$ against
   `piSquareSineMode 2 2` and $0$ against all other modes).
2. **Exact Time-Coefficient Formulas**: `testProblemCoeffV` and `testProblemCoeffW`, verified via
   `exp_smul_modalPlateMatrix_eq` at $\lambda = 8$ (`exp_modalPlateMatrix_eight_mulVec_zero_one`),
   initial values $(0, 1)$, and the overdamped $2 \times 2$ modal ODE for $\rho > 2$.
3. **Repaired Solution of `\eqref{A2ndODE}`, Printed Formulas, and Section 5 Test Problem**:
   the repaired exact solution `(repairedA9V, repairedA9W)` restoring the $1 / \sqrt{\rho^2 - 4}$
   normalization factor so that it solves the homogeneous plate system `\eqref{A2ndODE}` with
   initial data $(0, \sin(2x)\sin(2y))$ and homogeneous Dirichlet boundary conditions; the printed
   Section 7 formulas `(paperA9V, paperA9W)` (`\eqref{A9SOLREP}`) and `(paperA10V, paperA10W)`
   (`\eqref{A10SOLREP}` at $\rho = 5/2$), proving that `(paperA10V, paperA10W)` solves the
   homogeneous PDE at $\rho = 5/2$ with initial data $(0, \frac{3}{2}\sin(2x)\sin(2y))$ matching
   Section 5's `\eqref{eqn:TestProblem}`.

## Main declarations

- `Papers.arxiv_2209_08486.piSquareDomain`, `piSquareDomain_def`,
  `mem_piSquareDomain_iff`, `isBounded_piSquareDomain`, `nonempty_piSquareDomain`.
- `Papers.arxiv_2209_08486.piSquareSineMode`, `piSquareSineMode_def`,
  `piSquareSineMode_eq`, `contDiff_piSquareSineMode`, `laplacian_piSquareSineMode`,
  `piSquareSineMode_eq_zero_on_frontier`, `setIntegral_sq_piSquareSineMode`,
  `isDirichletEigenvalue_piSquareDomain_iff`.
- `Papers.arxiv_2209_08486.testModeSpatial`, `testModeSpatial_def`,
  `testModeSpatial_eq`, `contDiff_testModeSpatial`, `laplacian_testModeSpatial`,
  `testModeSpatial_eq_zero_on_frontier`, `setIntegral_testModeSpatial_mul_piSquareSineMode`.
- `Papers.arxiv_2209_08486.testProblemCoeffV`, `testProblemCoeffV_def`,
  `testProblemCoeffW`, `testProblemCoeffW_def`, `exp_modalPlateMatrix_eight_mulVec_zero_one`,
  `testProblemCoeffV_zero`, `testProblemCoeffW_zero`, `hasDerivAt_testProblemCoeffV`,
  `hasDerivAt_testProblemCoeffW`.
- `Papers.arxiv_2209_08486.repairedA9V`, `repairedA9V_def`, `repairedA9W`,
  `repairedA9W_def`, `contDiff_repairedA9V`, `contDiff_repairedA9W`, `laplacian_repairedA9V`,
  `laplacian_repairedA9W`, `hasDerivAt_repairedA9V`, `hasDerivAt_repairedA9W`,
  `repairedA9V_eq_zero_on_frontier`, `repairedA9W_eq_zero_on_frontier`,
  `repairedA9_eq_zero_on_frontier`, `repairedA9V_zero`, `repairedA9W_zero`, `repairedA9_zero`.
- `Papers.arxiv_2209_08486.paperA9V`, `paperA9V_def`, `paperA9W`, `paperA9W_def`,
  `paperA9V_eq_sqrt_mul`, `paperA9W_eq_sqrt_mul`, `paperA9V_zero`, `paperA9W_zero`.
- `Papers.arxiv_2209_08486.paperA10V`, `paperA10V_def`, `paperA10W`,
  `paperA10W_def`, `contDiff_paperA10V`, `contDiff_paperA10W`, `laplacian_paperA10V`,
  `laplacian_paperA10W`, `paperA9V_five_halves`, `paperA9W_five_halves`,
  `hasDerivAt_paperA10V`, `hasDerivAt_paperA10W`, `paperA10_eq_zero_on_frontier`,
  `paperA10V_zero`, `paperA10W_zero`.

## Source correspondence

`main.tex` (`arXiv:2209.08486v1`):
- Section 5 `\eqref{eqn:TestProblem}` (lines 1463–1474): `piSquareDomain`, `paperA10V`,
  `paperA10W`, `paperA10V_zero`, `paperA10W_zero`.
- Section 7 `\eqref{Homo}`–`\eqref{SDG1}` (lines 1690–1713), `\eqref{A6SOLREP}`–`\eqref{A7SOLREP}`
  (lines 1805–1831), and `\eqref{A2ndODE}`–`\eqref{A10SOLREP}` (lines 1846–1908):
  `piSquareSineMode`, `isDirichletEigenvalue_piSquareDomain_iff`, `testModeSpatial`,
  `testProblemCoeffV`, `testProblemCoeffW`, `exp_modalPlateMatrix_eight_mulVec_zero_one`,
  `repairedA9V`, `repairedA9W`, `paperA9V`, `paperA9W`, `paperA10V`, `paperA10W`.

## Formalization Notes

1. Section 7 (line 1877): the nonzero Fourier coefficient condition for
   `w₀(x, y) = sin(2x) sin(2y)` is printed as `i = 0 = j` instead of `i = 2 = j`
   (`setIntegral_testModeSpatial_mul_piSquareSineMode`).
2. Section 7 (`\eqref{A9SOLREP}`, lines 1889–1897): the printed formula drops the factor
   `1 / √(ρ² - 4)` from `\eqref{A6SOLREP}`, yielding initial velocity `√(ρ² - 4) sin(2x) sin(2y)`
   rather than `sin(2x) sin(2y)` (`paperA9V_eq_sqrt_mul`, `paperA9W_eq_sqrt_mul`, `paperA9W_zero`,
   `repairedA9_zero`).
3. Section 7 (`\eqref{A10SOLREP}`, lines 1899–1908) vs Section 5 (`\eqref{eqn:TestProblem}`,
   lines 1464–1474): specializing `\eqref{A9SOLREP}` at `ρ = 5/2` produces `\eqref{A10SOLREP}`
   with initial velocity `(3/2) sin(2x) sin(2y)`, matching Section 5's `\eqref{eqn:TestProblem}`
   rather than `\eqref{A2ndODE}` (`paperA9W_five_halves`, `paperA10W_zero`).
-/

@[expose] public section

noncomputable section

open Matrix NormedSpace
open scoped Topology

namespace Papers.arxiv_2209_08486

/-! ### 1. Domain $(0, \pi)^2$, Exact Dirichlet Eigenpairs, and Mode $(2, 2)$ -/

section DomainAndModes

/-- The planar square domain $\Omega = (0, \pi)^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
def piSquareDomain : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.PDE.openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ Real.pi)

/-- Definitional expansion of `piSquareDomain`. -/
theorem piSquareDomain_def :
    piSquareDomain = TauCeti.PDE.openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ Real.pi) := rfl

/-- Membership characterization for `piSquareDomain`. -/
@[simp, grind =]
theorem mem_piSquareDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ piSquareDomain ↔ 0 < x 0 ∧ x 0 < Real.pi ∧ 0 < x 1 ∧ x 1 < Real.pi := by
  rw [piSquareDomain_def, TauCeti.PDE.mem_openBox_iff]
  refine ⟨fun h ↦ ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2⟩, fun ⟨h0l, h0u, h1l, h1u⟩ i ↦ ?_⟩
  fin_cases i
  · exact ⟨h0l, h0u⟩
  · exact ⟨h1l, h1u⟩

/-- The square domain `(0, π)^2` is bounded. -/
theorem isBounded_piSquareDomain :
    Bornology.IsBounded (piSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [piSquareDomain_def]
  exact TauCeti.PDE.isBounded_openBox _ _

/-- The square domain `(0, π)^2` is nonempty. -/
theorem nonempty_piSquareDomain :
    (piSquareDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  rw [piSquareDomain_def, TauCeti.PDE.nonempty_openBox_iff]
  exact fun _ ↦ Real.pi_pos

/-- The $L^2$-normalized Dirichlet Laplacian eigenmode
$\varphi_{m,n}(x, y) = \frac{2}{\pi} \sin(m x) \sin(n y)$ on $(0, \pi)^2$. -/
def piSquareSineMode (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  TauCeti.PDE.normalizedBoxSineMode (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ Real.pi) ![m, n] x

/-- Definitional expansion of `piSquareSineMode`. -/
theorem piSquareSineMode_def (m n : ℕ) :
    piSquareSineMode m n =
      TauCeti.PDE.normalizedBoxSineMode (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ Real.pi) ![m, n] :=
  rfl

/-- Explicit product-sine evaluation formula for `piSquareSineMode`. -/
theorem piSquareSineMode_eq (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    piSquareSineMode m n x =
      (2 / Real.pi) * Real.sin ((m : ℝ) * x 0) * Real.sin ((n : ℝ) * x 1) := by
  rw [piSquareSineMode_def, TauCeti.PDE.normalizedBoxSineMode_apply, TauCeti.PDE.boxSineMode_apply,
    Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcancel : ∀ a b : ℝ, a * Real.pi * b / Real.pi = a * b := fun a b ↦ by
    field_simp [Real.pi_ne_zero]
  rw [hcancel, hcancel]
  have hsq : Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi) = 2 / Real.pi :=
    Real.mul_self_sqrt (div_nonneg zero_le_two Real.pi_pos.le)
  rw [hsq, mul_assoc]

/-- Smoothness of `piSquareSineMode m n` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_piSquareSineMode (m n : ℕ) : ContDiff ℝ ⊤ (piSquareSineMode m n) := by
  rw [piSquareSineMode_def]
  exact TauCeti.PDE.contDiff_normalizedBoxSineMode _ _ _

/-- Exact pointwise Laplacian of `piSquareSineMode m n`:
$\Delta \varphi_{m,n} = -(m^2 + n^2) \varphi_{m,n}$. -/
theorem laplacian_piSquareSineMode (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian (piSquareSineMode m n) x =
      -(((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * piSquareSineMode m n x) := by
  rw [piSquareSineMode_def, TauCeti.PDE.laplacian_normalizedBoxSineMode, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
    mul_div_cancel_right₀ _ Real.pi_ne_zero]
  ring

/-- Every `piSquareSineMode m n` vanishes on `frontier piSquareDomain`. -/
theorem piSquareSineMode_eq_zero_on_frontier (m n : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (piSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    piSquareSineMode m n x = 0 := by
  rw [piSquareSineMode_def]
  rw [piSquareDomain_def] at hx
  exact TauCeti.PDE.normalizedBoxSineMode_eq_zero_on_frontier (fun _ ↦ Real.pi_pos) ![m, n] hx

/-- Unit $L^2((0, \pi)^2)$ normalization of `piSquareSineMode m n` for `1 ≤ m` and `1 ≤ n`. -/
theorem setIntegral_sq_piSquareSineMode {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ x in (piSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), piSquareSineMode m n x ^ 2 = 1 := by
  rw [piSquareDomain_def]
  simp_rw [piSquareSineMode_def]
  exact TauCeti.PDE.setIntegral_sq_normalizedBoxSineMode (fun _ ↦ Real.pi_pos) fun i ↦ by
    fin_cases i
    · exact hm
    · exact hn

/-- Exact Dirichlet spectrum of $-\Delta$ on $(0, \pi)^2$:
the Dirichlet eigenvalues are precisely $m^2 + n^2$ with $m, n \ge 1$. -/
theorem isDirichletEigenvalue_piSquareDomain_iff {lam : ℝ} :
    TauCeti.PDE.IsDirichletEigenvalue MeasureTheory.volume piSquareDomain (fun _ ↦ 1) 0 0 lam ↔
      ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ lam = (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
  rw [piSquareDomain_def,
    TauCeti.PDE.isDirichletEigenvalue_laplacian_openBox_iff (fun _ ↦ Real.pi_pos)]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k 0, k 1, hk 0, hk 1, ?_⟩
    rw [Fin.sum_univ_two]
    simp only [sub_zero, mul_div_cancel_right₀ _ Real.pi_ne_zero]
  · rintro ⟨m, n, hm, hn, rfl⟩
    refine ⟨![m, n], fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact hm
      · exact hn
    · rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
        mul_div_cancel_right₀ _ Real.pi_ne_zero]

/-- The unnormalized $(2, 2)$ spatial profile $\sin(2 x_0) \sin(2 x_1)$. -/
def testModeSpatial (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (2 * x 0) * Real.sin (2 * x 1)

/-- Definitional expansion of `testModeSpatial`. -/
theorem testModeSpatial_def (x : EuclideanSpace ℝ (Fin 2)) :
    testModeSpatial x = Real.sin (2 * x 0) * Real.sin (2 * x 1) := rfl

/-- Relation between `testModeSpatial` and the normalized eigenmode `piSquareSineMode 2 2`,
yielding the initial modal coefficient $\beta_{2,2}(0) = \pi / 2$. -/
theorem testModeSpatial_eq (x : EuclideanSpace ℝ (Fin 2)) :
    testModeSpatial x = (Real.pi / 2) * piSquareSineMode 2 2 x := by
  rw [testModeSpatial_def, piSquareSineMode_eq]
  norm_num
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Smoothness of `testModeSpatial` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_testModeSpatial : ContDiff ℝ ⊤ testModeSpatial := by
  have hfun : testModeSpatial = (Real.pi / 2) • piSquareSineMode 2 2 :=
    funext testModeSpatial_eq
  rw [hfun]
  exact contDiff_const.smul (contDiff_piSquareSineMode 2 2)

/-- Exact pointwise Laplacian of `testModeSpatial`: $\Delta w_0 = -8 w_0$ ($\lambda_{2,2} = 8$). -/
theorem laplacian_testModeSpatial (x : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian testModeSpatial x = -(8 * testModeSpatial x) := by
  have hfun : testModeSpatial = (Real.pi / 2) • piSquareSineMode 2 2 :=
    funext testModeSpatial_eq
  rw [hfun, InnerProductSpace.laplacian_smul _
      ((contDiff_piSquareSineMode 2 2).of_le le_top).contDiffAt,
    laplacian_piSquareSineMode]
  simp only [Pi.smul_apply, smul_eq_mul]
  norm_num
  ring

/-- Vanishing of `testModeSpatial` on `frontier piSquareDomain`. -/
theorem testModeSpatial_eq_zero_on_frontier {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (piSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    testModeSpatial x = 0 := by
  rw [testModeSpatial_eq, piSquareSineMode_eq_zero_on_frontier 2 2 hx, mul_zero]

/-- Exact Fourier inner product of `testModeSpatial` against `piSquareSineMode m n` on
`(0, π)^2`: equals `π / 2` when `m = 2 ∧ n = 2` and `0` otherwise (for `1 ≤ m, 1 ≤ n`). -/
theorem setIntegral_testModeSpatial_mul_piSquareSineMode {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ x in (piSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        testModeSpatial x * piSquareSineMode m n x =
      if m = 2 ∧ n = 2 then Real.pi / 2 else 0 := by
  have hmul : ∀ x : EuclideanSpace ℝ (Fin 2),
      testModeSpatial x * piSquareSineMode m n x =
        (Real.pi / 2) * (piSquareSineMode 2 2 x * piSquareSineMode m n x) := fun x ↦ by
    rw [testModeSpatial_eq]; ring
  simp_rw [hmul, MeasureTheory.integral_const_mul]
  by_cases hmn : m = 2 ∧ n = 2
  · obtain ⟨rfl, rfl⟩ := hmn
    simp_rw [← sq]
    simp only [and_self, ↓reduceIte]
    rw [setIntegral_sq_piSquareSineMode (by omega) (by omega), mul_one]
  · rw [ite_eq_right hmn]
    have hne : (![2, 2] : Fin 2 → ℕ) ≠ ![m, n] := by
      intro heq
      apply hmn
      exact ⟨(congrFun heq 0).symm, (congrFun heq 1).symm⟩
    rw [piSquareDomain_def]
    simp_rw [piSquareSineMode_def]
    rw [TauCeti.PDE.setIntegral_normalizedBoxSineMode_mul_eq_zero (fun _ ↦ Real.pi_pos)
        (fun i ↦ by fin_cases i <;> norm_num)
        (fun i ↦ by fin_cases i <;> assumption) hne,
      mul_zero]

end DomainAndModes

/-! ### 2. Exact Time-Coefficient Formulas via `exp (t • modalPlateMatrix 8 rho)` -/

section ModalTimeCoefficients

/-- Exact scalar time coefficient `v(t)` for the $\lambda = 8$ mode with initial data `(0, 1)`. -/
def testProblemCoeffV (rho t : ℝ) : ℝ :=
  (1 / Real.sqrt (rho ^ 2 - 4)) *
    (Real.exp (-4 * t * (rho - Real.sqrt (rho ^ 2 - 4))) -
      Real.exp (-4 * t * (rho + Real.sqrt (rho ^ 2 - 4))))

/-- Definitional expansion of `testProblemCoeffV`. -/
theorem testProblemCoeffV_def (rho t : ℝ) :
    testProblemCoeffV rho t =
      (1 / Real.sqrt (rho ^ 2 - 4)) *
        (Real.exp (-4 * t * (rho - Real.sqrt (rho ^ 2 - 4))) -
          Real.exp (-4 * t * (rho + Real.sqrt (rho ^ 2 - 4)))) := rfl

/-- Exact scalar time coefficient `w(t)` for the $\lambda = 8$ mode with initial data `(0, 1)`. -/
def testProblemCoeffW (rho t : ℝ) : ℝ :=
  (1 / Real.sqrt (rho ^ 2 - 4)) *
    (((Real.sqrt (rho ^ 2 - 4) + rho) / 2) *
        Real.exp (-4 * t * (rho + Real.sqrt (rho ^ 2 - 4))) +
      ((Real.sqrt (rho ^ 2 - 4) - rho) / 2) *
        Real.exp (-4 * t * (rho - Real.sqrt (rho ^ 2 - 4))))

/-- Definitional expansion of `testProblemCoeffW`. -/
theorem testProblemCoeffW_def (rho t : ℝ) :
    testProblemCoeffW rho t =
      (1 / Real.sqrt (rho ^ 2 - 4)) *
        (((Real.sqrt (rho ^ 2 - 4) + rho) / 2) *
            Real.exp (-4 * t * (rho + Real.sqrt (rho ^ 2 - 4))) +
          ((Real.sqrt (rho ^ 2 - 4) - rho) / 2) *
            Real.exp (-4 * t * (rho - Real.sqrt (rho ^ 2 - 4)))) := rfl

/-- Exact closed-form evaluation of `exp (t • modalPlateMatrix 8 rho) *ᵥ ![0, 1]` for `rho > 2`. -/
theorem exp_modalPlateMatrix_eight_mulVec_zero_one {rho : ℝ} (hrho : 2 < rho) (t : ℝ) :
    NormedSpace.exp (t • modalPlateMatrix 8 rho) *ᵥ ![0, 1] =
      ![testProblemCoeffV rho t, testProblemCoeffW rho t] := by
  set s : ℝ := Real.sqrt (rho ^ 2 - 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = rho ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hdiag := modalPlateMatrix_mul_modalSimilarityMatrix hrho 8
  have hη₁ : modalEigenvalue₁ 8 rho = -4 * (rho + s) := by
    have h10 := congr_fun (congr_fun hdiag 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Matrix.cons_val_zero,
      modalPlateMatrix_one_zero, modalPlateMatrix_one_one,
      modalSimilarityMatrix_zero_zero, modalSimilarityMatrix_one_zero,
      modalSimilarityMatrix_one_one, mul_zero, add_zero, one_mul] at h10
    change _ = modalEigenvalue₁ 8 rho at h10
    linarith [h10]
  have hη₂ : modalEigenvalue₂ 8 rho = -4 * (rho - s) := by
    have h11 := congr_fun (congr_fun hdiag 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue,
      show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      modalPlateMatrix_one_zero, modalPlateMatrix_one_one,
      modalSimilarityMatrix_zero_one, modalSimilarityMatrix_one_zero,
      modalSimilarityMatrix_one_one, mul_zero, zero_add, one_mul] at h11
    change _ = modalEigenvalue₂ 8 rho at h11
    linarith [h11]
  rw [exp_smul_modalPlateMatrix_eq hrho 8 t, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  ext i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue,
      Fin.zero_eta, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      modalSimilarityMatrix_zero_zero, modalSimilarityMatrix_zero_one,
      modalSimilarityMatrixInv_zero_one, modalSimilarityMatrixInv_one_one,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, testProblemCoeffV_def, hη₁, hη₂]
    have hexp1 : Real.exp (-4 * (rho + s) * t) = Real.exp (-4 * t * (rho + s)) := by
      congr 1; ring
    have hexp2 : Real.exp (-4 * (rho - s) * t) = Real.exp (-4 * t * (rho - s)) := by
      congr 1; ring
    change _ = (1 / s) * (Real.exp (-4 * t * (rho - s)) - Real.exp (-4 * t * (rho + s)))
    rw [hexp1, hexp2, show Real.sqrt (rho ^ 2 - 4) = s from rfl]
    field_simp [hs_ne]
    ring_nf
    rw [hs_sq]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue,
      Fin.mk_one, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      modalSimilarityMatrix_one_zero, modalSimilarityMatrix_one_one,
      modalSimilarityMatrixInv_zero_one, modalSimilarityMatrixInv_one_one,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one,
      testProblemCoeffW_def, hη₁, hη₂]
    have hexp1 : Real.exp (-4 * (rho + s) * t) = Real.exp (-4 * t * (rho + s)) := by
      congr 1; ring
    have hexp2 : Real.exp (-4 * (rho - s) * t) = Real.exp (-4 * t * (rho - s)) := by
      congr 1; ring
    change _ = (1 / s) * (((s + rho) / 2) * Real.exp (-4 * t * (rho + s)) +
      ((s - rho) / 2) * Real.exp (-4 * t * (rho - s)))
    rw [hexp1, hexp2, show Real.sqrt (rho ^ 2 - 4) = s from rfl]
    field_simp [hs_ne]
    ring

/-- Initial value `testProblemCoeffV rho 0 = 0`. -/
@[simp, grind =]
theorem testProblemCoeffV_zero (rho : ℝ) : testProblemCoeffV rho 0 = 0 := by
  simp [testProblemCoeffV_def]

/-- Initial value `testProblemCoeffW rho 0 = 1` for `rho > 2`. -/
@[simp, grind =]
theorem testProblemCoeffW_zero {rho : ℝ} (hrho : 2 < rho) : testProblemCoeffW rho 0 = 1 := by
  have hs_ne : Real.sqrt (rho ^ 2 - 4) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  rw [testProblemCoeffW_def]
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
  field_simp [hs_ne]
  ring

private lemma hasDerivAt_neg_four_mul_exp (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-4 * s * c)) (-4 * c * Real.exp (-4 * t * c)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -4 * s * c) (-4 * c) t := by
    refine (((hasDerivAt_id t).const_mul (-4)).mul_const c).congr_deriv ?_
    ring
  refine ((Real.hasDerivAt_exp (-4 * t * c)).comp t hlin).congr_deriv ?_
  ring

/-- Time derivative of `testProblemCoeffV`: `v'(t) = 8 w(t)`. -/
theorem hasDerivAt_testProblemCoeffV (rho t : ℝ) :
    HasDerivAt (testProblemCoeffV rho) (8 * testProblemCoeffW rho t) t := by
  set s : ℝ := Real.sqrt (rho ^ 2 - 4)
  have hsub := (hasDerivAt_neg_four_mul_exp (rho - s) t).sub
    (hasDerivAt_neg_four_mul_exp (rho + s) t)
  have hmul := hsub.const_mul (1 / s)
  refine hmul.congr_deriv ?_
  rw [testProblemCoeffW_def]
  change (1 / s) * (-4 * (rho - s) * Real.exp (-4 * t * (rho - s)) -
      -4 * (rho + s) * Real.exp (-4 * t * (rho + s))) =
    8 * ((1 / s) * (((s + rho) / 2) * Real.exp (-4 * t * (rho + s)) +
      ((s - rho) / 2) * Real.exp (-4 * t * (rho - s))))
  ring

/-- Time derivative of `testProblemCoeffW` for `rho > 2`: `w'(t) = -8 v(t) - 8 rho w(t)`. -/
theorem hasDerivAt_testProblemCoeffW {rho : ℝ} (hrho : 2 < rho) (t : ℝ) :
    HasDerivAt (testProblemCoeffW rho)
      (-8 * testProblemCoeffV rho t - 8 * rho * testProblemCoeffW rho t) t := by
  set s : ℝ := Real.sqrt (rho ^ 2 - 4)
  have hs_sq : s ^ 2 = rho ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have h1 := (hasDerivAt_neg_four_mul_exp (rho + s) t).const_mul ((s + rho) / 2)
  have h2 := (hasDerivAt_neg_four_mul_exp (rho - s) t).const_mul ((s - rho) / 2)
  have hmul := (h1.add h2).const_mul (1 / s)
  refine hmul.congr_deriv ?_
  rw [testProblemCoeffV_def, testProblemCoeffW_def]
  change (1 / s) * (((s + rho) / 2) * (-4 * (rho + s) * Real.exp (-4 * t * (rho + s))) +
      ((s - rho) / 2) * (-4 * (rho - s) * Real.exp (-4 * t * (rho - s)))) =
    -8 * ((1 / s) * (Real.exp (-4 * t * (rho - s)) - Real.exp (-4 * t * (rho + s)))) -
      8 * rho * ((1 / s) * (((s + rho) / 2) * Real.exp (-4 * t * (rho + s)) +
        ((s - rho) / 2) * Real.exp (-4 * t * (rho - s))))
  set e₁ := Real.exp (-4 * t * (rho + s))
  set e₂ := Real.exp (-4 * t * (rho - s))
  calc (1 / s) * (((s + rho) / 2) * (-4 * (rho + s) * e₁) +
        ((s - rho) / 2) * (-4 * (rho - s) * e₂))
      = (1 / s) * (-2 * s ^ 2 * (e₁ - e₂) - 4 * rho * s * (e₁ + e₂) -
          2 * rho ^ 2 * (e₁ - e₂)) := by ring
    _ = (1 / s) * (-2 * (rho ^ 2 - 4) * (e₁ - e₂) - 4 * rho * s * (e₁ + e₂) -
          2 * rho ^ 2 * (e₁ - e₂)) := by rw [hs_sq]
    _ = -8 * ((1 / s) * (e₂ - e₁)) -
          8 * rho * ((1 / s) * (((s + rho) / 2) * e₁ + ((s - rho) / 2) * e₂)) := by ring

end ModalTimeCoefficients

/-! ### 3. Repaired Exact Solution, Printed Formulas, and Section 5 Test Problem -/

section ExactAndPrintedSolutions

private lemma laplacian_const_mul_testModeSpatial (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian (fun y ↦ c * testModeSpatial y) x = -8 * (c * testModeSpatial x) := by
  have hfun : (fun y ↦ c * testModeSpatial y) = c • testModeSpatial := rfl
  rw [hfun, InnerProductSpace.laplacian_smul c (contDiff_testModeSpatial.of_le le_top).contDiffAt,
    laplacian_testModeSpatial]
  rw [smul_eq_mul]
  ring

/-- Repaired first component `v(t, x)` of the exact solution with the restored `1 / √(ρ² - 4)`
factor. -/
def repairedA9V (rho t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  testProblemCoeffV rho t * testModeSpatial x

/-- Definitional expansion of `repairedA9V`. -/
theorem repairedA9V_def (rho t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    repairedA9V rho t x = testProblemCoeffV rho t * testModeSpatial x := rfl

/-- Repaired second component `w(t, x)` of the exact solution with the restored `1 / √(ρ² - 4)`
factor. -/
def repairedA9W (rho t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  testProblemCoeffW rho t * testModeSpatial x

/-- Definitional expansion of `repairedA9W`. -/
theorem repairedA9W_def (rho t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    repairedA9W rho t x = testProblemCoeffW rho t * testModeSpatial x := rfl

/-- Spatial smoothness of `repairedA9V rho t`. -/
theorem contDiff_repairedA9V (rho t : ℝ) : ContDiff ℝ ⊤ (repairedA9V rho t) := by
  have hfun : repairedA9V rho t = testProblemCoeffV rho t • testModeSpatial := funext fun _ ↦ rfl
  rw [hfun]
  exact contDiff_const.smul contDiff_testModeSpatial

/-- Spatial smoothness of `repairedA9W rho t`. -/
theorem contDiff_repairedA9W (rho t : ℝ) : ContDiff ℝ ⊤ (repairedA9W rho t) := by
  have hfun : repairedA9W rho t = testProblemCoeffW rho t • testModeSpatial := funext fun _ ↦ rfl
  rw [hfun]
  exact contDiff_const.smul contDiff_testModeSpatial

/-- Pointwise spatial Laplacian of `repairedA9V rho t`. -/
theorem laplacian_repairedA9V (rho t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian (repairedA9V rho t) x = -8 * repairedA9V rho t x := by
  rw [show repairedA9V rho t = fun y ↦ testProblemCoeffV rho t * testModeSpatial y from rfl]
  exact laplacian_const_mul_testModeSpatial (testProblemCoeffV rho t) x

/-- Pointwise spatial Laplacian of `repairedA9W rho t`. -/
theorem laplacian_repairedA9W (rho t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian (repairedA9W rho t) x = -8 * repairedA9W rho t x := by
  rw [show repairedA9W rho t = fun y ↦ testProblemCoeffW rho t * testModeSpatial y from rfl]
  exact laplacian_const_mul_testModeSpatial (testProblemCoeffW rho t) x

/-- Classical first PDE equation `∂ₜ v = -Δ w` satisfied everywhere by `(repairedA9V, repairedA9W)`.
-/
theorem hasDerivAt_repairedA9V (rho t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ repairedA9V rho s x)
      (-Laplacian.laplacian (repairedA9W rho t) x) t := by
  have hfun : (fun s ↦ repairedA9V rho s x) =
      fun s ↦ testProblemCoeffV rho s * testModeSpatial x := rfl
  rw [hfun, laplacian_repairedA9W, repairedA9W_def]
  convert (hasDerivAt_testProblemCoeffV rho t).mul_const (testModeSpatial x) using 1
  ring

/-- Classical second PDE equation `∂ₜ w = Δ v + ρ Δ w` satisfied everywhere by
`(repairedA9V, repairedA9W)` for `rho > 2`. -/
theorem hasDerivAt_repairedA9W {rho : ℝ} (hrho : 2 < rho) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ repairedA9W rho s x)
      (Laplacian.laplacian (repairedA9V rho t) x +
        rho * Laplacian.laplacian (repairedA9W rho t) x) t := by
  have hfun : (fun s ↦ repairedA9W rho s x) =
      fun s ↦ testProblemCoeffW rho s * testModeSpatial x := rfl
  rw [hfun, laplacian_repairedA9V, laplacian_repairedA9W, repairedA9V_def, repairedA9W_def]
  convert (hasDerivAt_testProblemCoeffW hrho t).mul_const (testModeSpatial x) using 1
  ring

/-- Homogeneous Dirichlet boundary condition for `repairedA9V` on `frontier piSquareDomain`. -/
theorem repairedA9V_eq_zero_on_frontier (rho t : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (piSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    repairedA9V rho t x = 0 := by
  rw [repairedA9V_def, testModeSpatial_eq_zero_on_frontier hx, mul_zero]

/-- Homogeneous Dirichlet boundary condition for `repairedA9W` on `frontier piSquareDomain`. -/
theorem repairedA9W_eq_zero_on_frontier (rho t : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (piSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    repairedA9W rho t x = 0 := by
  rw [repairedA9W_def, testModeSpatial_eq_zero_on_frontier hx, mul_zero]

/-- Joint homogeneous Dirichlet boundary condition for `(repairedA9V, repairedA9W)` on
`frontier piSquareDomain`. -/
theorem repairedA9_eq_zero_on_frontier (rho t : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (piSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    repairedA9V rho t x = 0 ∧ repairedA9W rho t x = 0 :=
  ⟨repairedA9V_eq_zero_on_frontier rho t hx, repairedA9W_eq_zero_on_frontier rho t hx⟩

/-- Initial value `repairedA9V rho 0 x = 0`. -/
@[simp, grind =]
theorem repairedA9V_zero (rho : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    repairedA9V rho 0 x = 0 := by
  rw [repairedA9V_def, testProblemCoeffV_zero, zero_mul]

/-- Initial value `repairedA9W rho 0 x = sin(2 x₀) sin(2 x₁)` for `rho > 2`. -/
@[simp, grind =]
theorem repairedA9W_zero {rho : ℝ} (hrho : 2 < rho) (x : EuclideanSpace ℝ (Fin 2)) :
    repairedA9W rho 0 x = Real.sin (2 * x 0) * Real.sin (2 * x 1) := by
  rw [repairedA9W_def, testProblemCoeffW_zero hrho, one_mul, testModeSpatial_def]

/-- Exact initial condition `(0, sin(2 x₀) sin(2 x₁))` of `(repairedA9V, repairedA9W)` for
`rho > 2`. -/
theorem repairedA9_zero {rho : ℝ} (hrho : 2 < rho) (x : EuclideanSpace ℝ (Fin 2)) :
    repairedA9V rho 0 x = 0 ∧ repairedA9W rho 0 x = Real.sin (2 * x 0) * Real.sin (2 * x 1) :=
  ⟨repairedA9V_zero rho x, repairedA9W_zero hrho x⟩

/-- Unnormalized first component `v(t, x)` (omitting the `1 / √(ρ² - 4)` factor). -/
def paperA9V (rho t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Real.exp (-4 * t * (rho - Real.sqrt (rho ^ 2 - 4))) -
    Real.exp (-4 * t * (rho + Real.sqrt (rho ^ 2 - 4)))) * testModeSpatial x

/-- Definitional expansion of `paperA9V`. -/
theorem paperA9V_def (rho t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    paperA9V rho t x =
      (Real.exp (-4 * t * (rho - Real.sqrt (rho ^ 2 - 4))) -
        Real.exp (-4 * t * (rho + Real.sqrt (rho ^ 2 - 4)))) * testModeSpatial x := rfl

/-- Unnormalized second component `w(t, x)` (omitting the `1 / √(ρ² - 4)` factor). -/
def paperA9W (rho t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (((Real.sqrt (rho ^ 2 - 4) + rho) / 2) *
      Real.exp (-4 * t * (rho + Real.sqrt (rho ^ 2 - 4))) +
    ((Real.sqrt (rho ^ 2 - 4) - rho) / 2) *
      Real.exp (-4 * t * (rho - Real.sqrt (rho ^ 2 - 4)))) * testModeSpatial x

/-- Definitional expansion of `paperA9W`. -/
theorem paperA9W_def (rho t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    paperA9W rho t x =
      (((Real.sqrt (rho ^ 2 - 4) + rho) / 2) *
          Real.exp (-4 * t * (rho + Real.sqrt (rho ^ 2 - 4))) +
        ((Real.sqrt (rho ^ 2 - 4) - rho) / 2) *
          Real.exp (-4 * t * (rho - Real.sqrt (rho ^ 2 - 4)))) * testModeSpatial x := rfl

/-- For `rho > 2`, `paperA9V` is `√(ρ² - 4)` times the repaired solution `repairedA9V`. -/
theorem paperA9V_eq_sqrt_mul {rho : ℝ} (hrho : 2 < rho) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    paperA9V rho t x = Real.sqrt (rho ^ 2 - 4) * repairedA9V rho t x := by
  have hs_ne : Real.sqrt (rho ^ 2 - 4) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  rw [paperA9V_def, repairedA9V_def, testProblemCoeffV_def]
  field_simp [hs_ne]

/-- For `rho > 2`, `paperA9W` is `√(ρ² - 4)` times the repaired solution `repairedA9W`. -/
theorem paperA9W_eq_sqrt_mul {rho : ℝ} (hrho : 2 < rho) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    paperA9W rho t x = Real.sqrt (rho ^ 2 - 4) * repairedA9W rho t x := by
  have hs_ne : Real.sqrt (rho ^ 2 - 4) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  rw [paperA9W_def, repairedA9W_def, testProblemCoeffW_def]
  field_simp [hs_ne]

/-- Initial value `paperA9V rho 0 x = 0`. -/
@[simp, grind =]
theorem paperA9V_zero (rho : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : paperA9V rho 0 x = 0 := by
  simp [paperA9V_def]

/-- Initial value `paperA9W rho 0 x = √(ρ² - 4) * testModeSpatial x`. -/
@[simp, grind =]
theorem paperA9W_zero (rho : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    paperA9W rho 0 x = Real.sqrt (rho ^ 2 - 4) * testModeSpatial x := by
  rw [paperA9W_def]
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
  ring

/-- Exact first component `v(t, x)` at `ρ = 5/2` for initial velocity `(3/2) sin(2 x₀) sin(2 x₁)`.
-/
def paperA10V (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Real.exp (-4 * t) - Real.exp (-16 * t)) * testModeSpatial x

/-- Definitional expansion of `paperA10V`. -/
theorem paperA10V_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    paperA10V t x = (Real.exp (-4 * t) - Real.exp (-16 * t)) * testModeSpatial x := rfl

/-- Exact second component `w(t, x)` at `ρ = 5/2` for initial velocity
`(3/2) sin(2 x₀) sin(2 x₁)`. -/
def paperA10W (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.exp (-16 * t) - (1 / 2 : ℝ) * Real.exp (-4 * t)) * testModeSpatial x

/-- Definitional expansion of `paperA10W`. -/
theorem paperA10W_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    paperA10W t x =
      (2 * Real.exp (-16 * t) - (1 / 2 : ℝ) * Real.exp (-4 * t)) * testModeSpatial x := rfl

/-- Spatial smoothness of `paperA10V t`. -/
theorem contDiff_paperA10V (t : ℝ) : ContDiff ℝ ⊤ (paperA10V t) := by
  have hfun : paperA10V t = (Real.exp (-4 * t) - Real.exp (-16 * t)) • testModeSpatial :=
    funext fun _ ↦ rfl
  rw [hfun]
  exact contDiff_const.smul contDiff_testModeSpatial

/-- Spatial smoothness of `paperA10W t`. -/
theorem contDiff_paperA10W (t : ℝ) : ContDiff ℝ ⊤ (paperA10W t) := by
  have hfun : paperA10W t =
      (2 * Real.exp (-16 * t) - (1 / 2 : ℝ) * Real.exp (-4 * t)) • testModeSpatial :=
    funext fun _ ↦ rfl
  rw [hfun]
  exact contDiff_const.smul contDiff_testModeSpatial

/-- Pointwise spatial Laplacian of `paperA10V t`. -/
theorem laplacian_paperA10V (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian (paperA10V t) x = -8 * paperA10V t x := by
  rw [show paperA10V t = fun y ↦ (Real.exp (-4 * t) - Real.exp (-16 * t)) * testModeSpatial y
    from rfl]
  exact laplacian_const_mul_testModeSpatial _ x

/-- Pointwise spatial Laplacian of `paperA10W t`. -/
theorem laplacian_paperA10W (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian (paperA10W t) x = -8 * paperA10W t x := by
  rw [show paperA10W t =
      fun y ↦ (2 * Real.exp (-16 * t) - (1 / 2 : ℝ) * Real.exp (-4 * t)) * testModeSpatial y
    from rfl]
  exact laplacian_const_mul_testModeSpatial _ x

private lemma sqrt_five_halves_sq_sub_four :
    Real.sqrt ((5 / 2 : ℝ) ^ 2 - 4) = 3 / 2 := by
  have h : (5 / 2 : ℝ) ^ 2 - 4 = (3 / 2 : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-- Specialization of `paperA9V` at `ρ = 5/2` equals `paperA10V`. -/
theorem paperA9V_five_halves (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    paperA9V (5 / 2) t x = paperA10V t x := by
  rw [paperA9V_def, paperA10V_def, sqrt_five_halves_sq_sub_four]
  ring_nf

/-- Specialization of `paperA9W` at `ρ = 5/2` equals `paperA10W`. -/
theorem paperA9W_five_halves (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    paperA9W (5 / 2) t x = paperA10W t x := by
  rw [paperA9W_def, paperA10W_def, sqrt_five_halves_sq_sub_four]
  ring_nf

private lemma hasDerivAt_const_mul_exp (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
    refine ((hasDerivAt_id t).const_mul a).congr_deriv ?_
    ring
  refine ((Real.hasDerivAt_exp (a * t)).comp t hlin).congr_deriv ?_
  ring

/-- Classical first PDE equation `∂ₜ v = -Δ w` satisfied everywhere by `(paperA10V, paperA10W)`. -/
theorem hasDerivAt_paperA10V (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ paperA10V s x) (-Laplacian.laplacian (paperA10W t) x) t := by
  have hfun : (fun s ↦ paperA10V s x) =
      fun s ↦ (Real.exp (-4 * s) - Real.exp (-16 * s)) * testModeSpatial x := rfl
  have hd := ((hasDerivAt_const_mul_exp (-4) t).sub
    (hasDerivAt_const_mul_exp (-16) t)).mul_const (testModeSpatial x)
  rw [hfun, laplacian_paperA10W, paperA10W_def]
  refine hd.congr_deriv ?_
  ring

/-- Classical second PDE equation `∂ₜ w = Δ v + (5/2) Δ w` satisfied everywhere by
`(paperA10V, paperA10W)`. -/
theorem hasDerivAt_paperA10W (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ paperA10W s x)
      (Laplacian.laplacian (paperA10V t) x +
        (5 / 2 : ℝ) * Laplacian.laplacian (paperA10W t) x) t := by
  have hfun : (fun s ↦ paperA10W s x) =
      fun s ↦ (2 * Real.exp (-16 * s) - (1 / 2 : ℝ) * Real.exp (-4 * s)) *
        testModeSpatial x := rfl
  have hd := (((hasDerivAt_const_mul_exp (-16) t).const_mul 2).sub
    ((hasDerivAt_const_mul_exp (-4) t).const_mul (1 / 2 : ℝ))).mul_const (testModeSpatial x)
  rw [hfun, laplacian_paperA10V, laplacian_paperA10W, paperA10V_def, paperA10W_def]
  refine hd.congr_deriv ?_
  ring

/-- Homogeneous Dirichlet boundary condition for `(paperA10V, paperA10W)` on
`frontier piSquareDomain`. -/
theorem paperA10_eq_zero_on_frontier (t : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (piSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    paperA10V t x = 0 ∧ paperA10W t x = 0 := by
  rw [paperA10V_def, paperA10W_def, testModeSpatial_eq_zero_on_frontier hx, mul_zero, mul_zero]
  exact ⟨rfl, rfl⟩

/-- Initial value `paperA10V 0 x = 0`. -/
@[simp, grind =]
theorem paperA10V_zero (x : EuclideanSpace ℝ (Fin 2)) : paperA10V 0 x = 0 := by
  simp [paperA10V_def]

/-- Initial value `paperA10W 0 x = (3 / 2) * sin(2 x₀) * sin(2 x₁)`. -/
@[simp, grind =]
theorem paperA10W_zero (x : EuclideanSpace ℝ (Fin 2)) :
    paperA10W 0 x = (3 / 2 : ℝ) * Real.sin (2 * x 0) * Real.sin (2 * x 1) := by
  rw [paperA10W_def, testModeSpatial_def]
  simp only [mul_zero, Real.exp_zero]
  ring

end ExactAndPrintedSolutions

end Papers.arxiv_2209_08486

end
