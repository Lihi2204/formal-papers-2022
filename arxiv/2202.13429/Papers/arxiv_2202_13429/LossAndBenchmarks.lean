module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lizuo Liu, Wei Cai, "DeepPropNet -- A
   Recursive Deep Propagator Neural Network for Learning Evolution PDE Operators",
   arXiv:2202.13429, https://arxiv.org/abs/2202.13429v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2202_13429.WavePropagator

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Loss Functionals and Constant/Variable Wave-Speed Benchmarks

This module formalizes the training and testing loss functionals (Sections 2, 3, and 5) and the
one-dimensional constant-speed and variable-speed wave PDE benchmarks (Section 2) of Liu and Cai
(2022), *DeepPropNet -- A Recursive Deep Propagator Neural Network for Learning Evolution PDE
Operators* (`arXiv:2202.13429`).

We formalize:

1. **Discrete and continuous loss functionals**:
   - The discrete spatio-temporal `L^2` norm `gridL2Norm`, batch mean-squared error `mseLoss`,
     batch mean relative `L^2` error `meanRelativeL2Error`, epoch-averaged relative `L^2` error
     `epochRelativeL2Error`, test relative `L^2` error `testRelativeL2Error`, block-partitioned
     MSE loss `blockMseLoss`, block-partitioned relative `L^2` error `blockRelativeL2Error`, and
     the unsupervised continuous PDE residual loss `pdeResidualLoss`.
   - Nonnegativity of all loss functionals, exact-fit zero characterizations on nonempty grids with
     nonvanishing reference norms, nonzero scalar scale invariance of relative `L^2` errors, and
     the bridge `mseLoss_eq_mean_dataLoss` connecting `mseLoss` to `NeuralNetwork.dataLoss` on
     `Fin Nt × Fin Nx`.
2. **Benchmark Case 1 (constant wave speed `c = 2`)**:
   - The forcing term `case1Rhs` and the speed-independent exact solution `case1ExactSol`, with a
     proof of `IsWaveCauchySolution c (case1ExactSol cPoly a b) (case1Rhs c cPoly a b)` for all
     wave speeds `c : ℝ` and exact recovery via `wavePropagator` for `0 < c` (in particular
     `c = 2`).
3. **Benchmark Case 2 (variable wave speed) and Source Erratum #2**:
   - The variable wave speed `case2WaveSpeed`, exact solution `case2ExactSol`, printed right-hand
     side `case2PrintedRhs`, and repaired right-hand side `case2ExactRhs = (2 : ℝ)⁻¹ *
     case2PrintedRhs`.
   - Universal proof that `case2ExactSol` is `C²` and solves `\partial_{tt} u - c(x, t)^2
     \partial_{xx} u = case2ExactRhs` for all `M, n : ℕ`, `c : Fin M → ℝ`, and `x, t : ℝ`.
   - Explicit counterexample witness `case2PrintedRhs_ne_wave_pde_witness` at `M = 1`, `n = 1`,
     `c = fun _ ↦ 1`, `(x, t) = (0, 0)` showing the PDE operator evaluates to `4 * Real.pi ^ 2`
     while `case2PrintedRhs` evaluates to `8 * Real.pi ^ 2`.

## Main declarations

* `Papers.arxiv_2202_13429.gridL2Norm`,
  `Papers.arxiv_2202_13429.mseLoss`,
  `Papers.arxiv_2202_13429.meanRelativeL2Error`,
  `Papers.arxiv_2202_13429.epochRelativeL2Error`,
  `Papers.arxiv_2202_13429.testRelativeL2Error`,
  `Papers.arxiv_2202_13429.blockMseLoss`,
  `Papers.arxiv_2202_13429.blockRelativeL2Error`,
  `Papers.arxiv_2202_13429.pdeResidualLoss`
* `Papers.arxiv_2202_13429.mseLoss_eq_mean_dataLoss`,
  `Papers.arxiv_2202_13429.meanRelativeL2Error_scale_invariant`,
  `Papers.arxiv_2202_13429.pdeResidualLoss_eq_zero_of_isWaveCauchySolution`
* `Papers.arxiv_2202_13429.case1Rhs`,
  `Papers.arxiv_2202_13429.case1ExactSol`,
  `Papers.arxiv_2202_13429.isWaveCauchySolution_case1ExactSol`,
  `Papers.arxiv_2202_13429.case1ExactSol_eq_wavePropagator`
* `Papers.arxiv_2202_13429.case2WaveSpeed`,
  `Papers.arxiv_2202_13429.case2WaveSpeed_sq`,
  `Papers.arxiv_2202_13429.case2ExactSol`,
  `Papers.arxiv_2202_13429.case2PrintedRhs`,
  `Papers.arxiv_2202_13429.case2ExactRhs`,
  `Papers.arxiv_2202_13429.contDiff_case2ExactSol`,
  `Papers.arxiv_2202_13429.case2ExactSol_wave_pde`,
  `Papers.arxiv_2202_13429.case2PrintedRhs_ne_wave_pde_witness`

## Source correspondence

* `DeepPropNet6.tex`:
  - Loss definitions (`\eqref{loss}`, eq. at line 449, `\eqref{L_2_train}`, eq. at line 469,
    line 643, cleaned eq. at line 654, `\eqref{uloss}`): `mseLoss`, `meanRelativeL2Error`,
    `epochRelativeL2Error`, `testRelativeL2Error`, `blockMseLoss`, `blockRelativeL2Error`,
    `pdeResidualLoss`.
  - Case 1 constant-speed benchmark (`\eqref{1drhs_test}`, lines 483--507): `case1Rhs`,
    `case1ExactSol`, `isWaveCauchySolution_case1ExactSol`, `case1ExactSol_eq_wavePropagator`.
  - Case 2 variable-speed benchmark (`\eqref{wavespeed}`--`\eqref{rhs_1dv}`, lines 509--545):
    `case2WaveSpeed`, `case2ExactSol`, `case2PrintedRhs`, `case2ExactRhs`, `case2ExactSol_wave_pde`.

## Formalization Notes

* `arXiv:2202.13429v1` (`DeepPropNet6.tex`, `\eqref{rhs_1dv}`, lines 522--524): the printed
  forcing term `case2PrintedRhs` omits the overall factor `1 / 2` arising from the
  product-to-sum identity `cos A cos B = (cos(A + B) + cos(A - B)) / 2`. Formalized universally in
  `case2ExactSol_wave_pde` and witnessed in `case2PrintedRhs_ne_wave_pde_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2202_13429

open MeasureTheory Set intervalIntegral
open scoped ContDiff

/-! ### Part 1: Training, Testing, Block, and Physics-Residual Loss Functionals -/

section LossFunctionals

/-- Discrete spatio-temporal `L^2` norm `√(∑ j, ∑ k, v j k ^ 2)` on an `Nt × Nx` grid. -/
noncomputable def gridL2Norm {Nt Nx : ℕ} (v : Fin Nt → Fin Nx → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin Nt, ∑ k : Fin Nx, (v j k) ^ 2)

/-- Unfolding lemma for `gridL2Norm`. -/
theorem gridL2Norm_def {Nt Nx : ℕ} (v : Fin Nt → Fin Nx → ℝ) :
    gridL2Norm v = Real.sqrt (∑ j : Fin Nt, ∑ k : Fin Nx, (v j k) ^ 2) :=
  rfl

/-- `gridL2Norm` is always nonnegative. -/
theorem gridL2Norm_nonneg {Nt Nx : ℕ} (v : Fin Nt → Fin Nx → ℝ) : 0 ≤ gridL2Norm v :=
  Real.sqrt_nonneg _

/-- Squared `gridL2Norm` equals the double sum of squares. -/
theorem gridL2Norm_sq {Nt Nx : ℕ} (v : Fin Nt → Fin Nx → ℝ) :
    (gridL2Norm v) ^ 2 = ∑ j : Fin Nt, ∑ k : Fin Nx, (v j k) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `gridL2Norm v` vanishes if and only if `v` vanishes identically. -/
theorem gridL2Norm_eq_zero_iff {Nt Nx : ℕ} (v : Fin Nt → Fin Nx → ℝ) :
    gridL2Norm v = 0 ↔ v = 0 := by
  rw [gridL2Norm_def, Real.sqrt_eq_zero
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h
    ext j k
    have hj := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _) |>.mp
      (h j (Finset.mem_univ j)) k (Finset.mem_univ k)
    exact sq_eq_zero_iff.mp hj
  · intro h j _
    subst h
    simp

/-- Positive homogeneity of `gridL2Norm` under scalar multiplication. -/
theorem gridL2Norm_smul {Nt Nx : ℕ} (a : ℝ) (v : Fin Nt → Fin Nx → ℝ) :
    gridL2Norm (fun j k ↦ a * v j k) = |a| * gridL2Norm v := by
  rw [gridL2Norm_def, gridL2Norm_def]
  have hsum : (∑ j : Fin Nt, ∑ k : Fin Nx, (a * v j k) ^ 2) =
      a ^ 2 * ∑ j : Fin Nt, ∑ k : Fin Nx, (v j k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

/-- Training mean-squared error loss over a batch of `Nb` trajectories on an `Nt × Nx` grid.
On an empty batch (`Nb = 0`), real division totalizes this loss to `0`. -/
noncomputable def mseLoss {Nb Nt Nx : ℕ} (pred y : Fin Nb → Fin Nt → Fin Nx → ℝ) : ℝ :=
  (∑ i : Fin Nb, ∑ j : Fin Nt, ∑ k : Fin Nx, (pred i j k - y i j k) ^ 2) / (Nb : ℝ)

/-- Unfolding lemma for `mseLoss`. -/
theorem mseLoss_def {Nb Nt Nx : ℕ} (pred y : Fin Nb → Fin Nt → Fin Nx → ℝ) :
    mseLoss pred y =
      (∑ i : Fin Nb, ∑ j : Fin Nt, ∑ k : Fin Nx, (pred i j k - y i j k) ^ 2) / (Nb : ℝ) :=
  rfl

/-- `mseLoss` is always nonnegative. -/
theorem mseLoss_nonneg {Nb Nt Nx : ℕ} (pred y : Fin Nb → Fin Nt → Fin Nx → ℝ) :
    0 ≤ mseLoss pred y :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Exact-fit reflexivity of `mseLoss`. -/
@[simp, grind =]
theorem mseLoss_self {Nb Nt Nx : ℕ} (y : Fin Nb → Fin Nt → Fin Nx → ℝ) :
    mseLoss y y = 0 := by
  simp [mseLoss_def]

/-- On a nonempty batch (`0 < Nb`), `mseLoss pred y = 0` if and only if `pred = y`. -/
theorem mseLoss_eq_zero_iff {Nb Nt Nx : ℕ} (hNb : 0 < Nb)
    (pred y : Fin Nb → Fin Nt → Fin Nx → ℝ) :
    mseLoss pred y = 0 ↔ pred = y := by
  have hNb' : (Nb : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNb.ne'
  rw [mseLoss_def, div_eq_zero_iff, or_iff_left hNb',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h
    ext i j k
    have hi := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      |>.mp (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have hj := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)
      |>.mp hi k (Finset.mem_univ k)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · intro h i _
    subst h
    simp

/-- Bridge relating `mseLoss` to the batch average of `NeuralNetwork.dataLoss` on the product
grid `Fin Nt × Fin Nx`. -/
theorem mseLoss_eq_mean_dataLoss {Nb Nt Nx : ℕ}
    (pred y : Fin Nb → Fin Nt → Fin Nx → ℝ) :
    mseLoss pred y =
      ((Nt : ℝ) * (Nx : ℝ)) *
        ((∑ i : Fin Nb,
          NeuralNetwork.dataLoss id
            (Function.uncurry (y i)) (Function.uncurry (pred i))) / (Nb : ℝ)) := by
  rw [mseLoss_def]
  by_cases hgrid : Nt = 0 ∨ Nx = 0
  · rcases hgrid with rfl | rfl <;> simp
  · push Not at hgrid
    have hcard : ((Nt : ℝ) * (Nx : ℝ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hgrid.1) (Nat.cast_ne_zero.mpr hgrid.2)
    have hterm : ∀ i : Fin Nb,
        ((Nt : ℝ) * (Nx : ℝ)) *
          NeuralNetwork.dataLoss id (Function.uncurry (y i)) (Function.uncurry (pred i)) =
          ∑ j : Fin Nt, ∑ k : Fin Nx, (pred i j k - y i j k) ^ 2 := fun i ↦ by
      rw [NeuralNetwork.dataLoss_def, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
      simp only [Fintype.card_fin, id_eq, Function.uncurry_apply_pair, Real.norm_eq_abs, sq_abs]
      exact mul_div_cancel₀ _ hcard
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (hterm i).symm

/-- Mean relative `L^2` error across a batch of `Nb` trajectories on an `Nt × Nx` grid.
On an empty batch (`Nb = 0`) or zero reference norm (`gridL2Norm (u i) = 0`), real division
totalizes to `0`. -/
noncomputable def meanRelativeL2Error {Nb Nt Nx : ℕ}
    (pred u : Fin Nb → Fin Nt → Fin Nx → ℝ) : ℝ :=
  (∑ i : Fin Nb,
    gridL2Norm (fun j k ↦ pred i j k - u i j k) / gridL2Norm (u i)) / (Nb : ℝ)

/-- Unfolding lemma for `meanRelativeL2Error`. -/
theorem meanRelativeL2Error_def {Nb Nt Nx : ℕ}
    (pred u : Fin Nb → Fin Nt → Fin Nx → ℝ) :
    meanRelativeL2Error pred u =
      (∑ i : Fin Nb,
        gridL2Norm (fun j k ↦ pred i j k - u i j k) / gridL2Norm (u i)) / (Nb : ℝ) :=
  rfl

/-- `meanRelativeL2Error` is always nonnegative. -/
theorem meanRelativeL2Error_nonneg {Nb Nt Nx : ℕ}
    (pred u : Fin Nb → Fin Nt → Fin Nx → ℝ) :
    0 ≤ meanRelativeL2Error pred u :=
  div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ div_nonneg (gridL2Norm_nonneg _) (gridL2Norm_nonneg _))
    (Nat.cast_nonneg _)

/-- Exact-fit reflexivity of `meanRelativeL2Error`. -/
@[simp, grind =]
theorem meanRelativeL2Error_self {Nb Nt Nx : ℕ}
    (u : Fin Nb → Fin Nt → Fin Nx → ℝ) :
    meanRelativeL2Error u u = 0 := by
  simp [meanRelativeL2Error_def, gridL2Norm_def]

/-- On a nonempty batch (`0 < Nb`) whose target fields all have nonzero `L^2` norm,
`meanRelativeL2Error pred u = 0` if and only if `pred = u`. -/
theorem meanRelativeL2Error_eq_zero_iff {Nb Nt Nx : ℕ} (hNb : 0 < Nb)
    {pred u : Fin Nb → Fin Nt → Fin Nx → ℝ} (hu : ∀ i : Fin Nb, gridL2Norm (u i) ≠ 0) :
    meanRelativeL2Error pred u = 0 ↔ pred = u := by
  have hNb' : (Nb : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNb.ne'
  rw [meanRelativeL2Error_def, div_eq_zero_iff, or_iff_left hNb',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      div_nonneg (gridL2Norm_nonneg _) (gridL2Norm_nonneg _)]
  constructor
  · intro h
    ext i j k
    have hi := h i (Finset.mem_univ i)
    rw [div_eq_zero_iff, or_iff_left (hu i), gridL2Norm_eq_zero_iff] at hi
    exact sub_eq_zero.mp (congrFun (congrFun hi j) k)
  · intro h i _
    subst h
    simp [gridL2Norm_def]

/-- Scale invariance of `meanRelativeL2Error` under nonzero scalar scaling `a ≠ 0` of both
predictions and targets. -/
theorem meanRelativeL2Error_scale_invariant {Nb Nt Nx : ℕ} {a : ℝ} (ha : a ≠ 0)
    (pred u : Fin Nb → Fin Nt → Fin Nx → ℝ) :
    meanRelativeL2Error (fun i j k ↦ a * pred i j k) (fun i j k ↦ a * u i j k) =
      meanRelativeL2Error pred u := by
  rw [meanRelativeL2Error_def, meanRelativeL2Error_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnum : (fun j k ↦ a * pred i j k - a * u i j k) =
      fun j k ↦ a * (pred i j k - u i j k) := by
    ext j k
    ring
  rw [hnum, gridL2Norm_smul, gridL2Norm_smul]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr ha)

/-- Epoch-averaged relative `L^2` error over `B` batches of size `Nb` on an `Nt × Nx` grid. -/
noncomputable def epochRelativeL2Error {B Nb Nt Nx : ℕ}
    (pred u : Fin B → Fin Nb → Fin Nt → Fin Nx → ℝ) : ℝ :=
  (∑ k : Fin B, meanRelativeL2Error (pred k) (u k)) / (B : ℝ)

/-- Unfolding lemma for `epochRelativeL2Error`. -/
theorem epochRelativeL2Error_def {B Nb Nt Nx : ℕ}
    (pred u : Fin B → Fin Nb → Fin Nt → Fin Nx → ℝ) :
    epochRelativeL2Error pred u =
      (∑ k : Fin B, meanRelativeL2Error (pred k) (u k)) / (B : ℝ) :=
  rfl

/-- `epochRelativeL2Error` is always nonnegative. -/
theorem epochRelativeL2Error_nonneg {B Nb Nt Nx : ℕ}
    (pred u : Fin B → Fin Nb → Fin Nt → Fin Nx → ℝ) :
    0 ≤ epochRelativeL2Error pred u :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ meanRelativeL2Error_nonneg _ _) (Nat.cast_nonneg _)

/-- Exact-fit reflexivity of `epochRelativeL2Error`. -/
@[simp, grind =]
theorem epochRelativeL2Error_self {B Nb Nt Nx : ℕ}
    (u : Fin B → Fin Nb → Fin Nt → Fin Nx → ℝ) :
    epochRelativeL2Error u u = 0 := by
  simp [epochRelativeL2Error_def]

/-- On nonempty batch count and batch size with nonzero target norms,
`epochRelativeL2Error pred u = 0` if and only if `pred = u`. -/
theorem epochRelativeL2Error_eq_zero_iff {B Nb Nt Nx : ℕ} (hB : 0 < B) (hNb : 0 < Nb)
    {pred u : Fin B → Fin Nb → Fin Nt → Fin Nx → ℝ}
    (hu : ∀ (k : Fin B) (i : Fin Nb), gridL2Norm (u k i) ≠ 0) :
    epochRelativeL2Error pred u = 0 ↔ pred = u := by
  have hB' : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  rw [epochRelativeL2Error_def, div_eq_zero_iff, or_iff_left hB',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ meanRelativeL2Error_nonneg _ _]
  constructor
  · intro h
    funext k
    exact (meanRelativeL2Error_eq_zero_iff hNb (hu k)).mp (h k (Finset.mem_univ k))
  · intro h k _
    subst h
    simp

/-- Scale invariance of `epochRelativeL2Error` under nonzero scalar scaling `a ≠ 0`. -/
theorem epochRelativeL2Error_scale_invariant {B Nb Nt Nx : ℕ} {a : ℝ} (ha : a ≠ 0)
    (pred u : Fin B → Fin Nb → Fin Nt → Fin Nx → ℝ) :
    epochRelativeL2Error (fun k i j m ↦ a * pred k i j m) (fun k i j m ↦ a * u k i j m) =
      epochRelativeL2Error pred u := by
  rw [epochRelativeL2Error_def, epochRelativeL2Error_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ meanRelativeL2Error_scale_invariant ha (pred k) (u k)

/-- Testing-dataset relative `L^2` error across `Ntest` test trajectories on an `Nt × Nx`
grid. -/
noncomputable def testRelativeL2Error {Ntest Nt Nx : ℕ}
    (pred u : Fin Ntest → Fin Nt → Fin Nx → ℝ) : ℝ :=
  meanRelativeL2Error pred u

/-- Unfolding lemma for `testRelativeL2Error`. -/
theorem testRelativeL2Error_def {Ntest Nt Nx : ℕ}
    (pred u : Fin Ntest → Fin Nt → Fin Nx → ℝ) :
    testRelativeL2Error pred u =
      (∑ i : Fin Ntest,
        gridL2Norm (fun j k ↦ pred i j k - u i j k) / gridL2Norm (u i)) / (Ntest : ℝ) :=
  rfl

/-- `testRelativeL2Error` is always nonnegative. -/
theorem testRelativeL2Error_nonneg {Ntest Nt Nx : ℕ}
    (pred u : Fin Ntest → Fin Nt → Fin Nx → ℝ) :
    0 ≤ testRelativeL2Error pred u :=
  meanRelativeL2Error_nonneg pred u

/-- Exact-fit reflexivity of `testRelativeL2Error`. -/
@[simp, grind =]
theorem testRelativeL2Error_self {Ntest Nt Nx : ℕ}
    (u : Fin Ntest → Fin Nt → Fin Nx → ℝ) :
    testRelativeL2Error u u = 0 :=
  meanRelativeL2Error_self u

/-- On a nonempty test set with nonzero reference norms, `testRelativeL2Error pred u = 0` if
and only if `pred = u`. -/
theorem testRelativeL2Error_eq_zero_iff {Ntest Nt Nx : ℕ} (hN : 0 < Ntest)
    {pred u : Fin Ntest → Fin Nt → Fin Nx → ℝ}
    (hu : ∀ i : Fin Ntest, gridL2Norm (u i) ≠ 0) :
    testRelativeL2Error pred u = 0 ↔ pred = u :=
  meanRelativeL2Error_eq_zero_iff hN hu

/-- Scale invariance of `testRelativeL2Error` under nonzero scalar scaling `a ≠ 0`. -/
theorem testRelativeL2Error_scale_invariant {Ntest Nt Nx : ℕ} {a : ℝ} (ha : a ≠ 0)
    (pred u : Fin Ntest → Fin Nt → Fin Nx → ℝ) :
    testRelativeL2Error (fun i j k ↦ a * pred i j k) (fun i j k ↦ a * u i j k) =
      testRelativeL2Error pred u :=
  meanRelativeL2Error_scale_invariant ha pred u

/-- Block-partitioned training mean-squared error loss over a batch of size `Nb`, `Nblocks`
time blocks, `NtBlock` steps per block, and `Nx` spatial grid points. -/
noncomputable def blockMseLoss {Nb Nblocks NtBlock Nx : ℕ}
    (pred y : Fin Nb → Fin Nblocks → Fin NtBlock → Fin Nx → ℝ) : ℝ :=
  (∑ i : Fin Nb, ∑ n : Fin Nblocks, ∑ j : Fin NtBlock, ∑ k : Fin Nx,
    (pred i n j k - y i n j k) ^ 2) / (Nb : ℝ)

/-- Unfolding lemma for `blockMseLoss`. -/
theorem blockMseLoss_def {Nb Nblocks NtBlock Nx : ℕ}
    (pred y : Fin Nb → Fin Nblocks → Fin NtBlock → Fin Nx → ℝ) :
    blockMseLoss pred y =
      (∑ i : Fin Nb, ∑ n : Fin Nblocks, ∑ j : Fin NtBlock, ∑ k : Fin Nx,
        (pred i n j k - y i n j k) ^ 2) / (Nb : ℝ) :=
  rfl

/-- `blockMseLoss` is always nonnegative. -/
theorem blockMseLoss_nonneg {Nb Nblocks NtBlock Nx : ℕ}
    (pred y : Fin Nb → Fin Nblocks → Fin NtBlock → Fin Nx → ℝ) :
    0 ≤ blockMseLoss pred y :=
  div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Nat.cast_nonneg _)

/-- Exact-fit reflexivity of `blockMseLoss`. -/
@[simp, grind =]
theorem blockMseLoss_self {Nb Nblocks NtBlock Nx : ℕ}
    (y : Fin Nb → Fin Nblocks → Fin NtBlock → Fin Nx → ℝ) :
    blockMseLoss y y = 0 := by
  simp [blockMseLoss_def]

/-- `blockMseLoss` decomposes as the sum of single-block `mseLoss` values over all blocks. -/
theorem blockMseLoss_eq_sum_mseLoss {Nb Nblocks NtBlock Nx : ℕ}
    (pred y : Fin Nb → Fin Nblocks → Fin NtBlock → Fin Nx → ℝ) :
    blockMseLoss pred y =
      ∑ n : Fin Nblocks,
        mseLoss (fun i j k ↦ pred i n j k) (fun i j k ↦ y i n j k) := by
  rw [blockMseLoss_def, Finset.sum_comm]
  rw [Finset.sum_div]
  rfl

/-- On a nonempty batch (`0 < Nb`), `blockMseLoss pred y = 0` if and only if `pred = y`. -/
theorem blockMseLoss_eq_zero_iff {Nb Nblocks NtBlock Nx : ℕ} (hNb : 0 < Nb)
    (pred y : Fin Nb → Fin Nblocks → Fin NtBlock → Fin Nx → ℝ) :
    blockMseLoss pred y = 0 ↔ pred = y := by
  rw [blockMseLoss_eq_sum_mseLoss,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mseLoss_nonneg _ _]
  constructor
  · intro h
    ext i n j k
    have hn := (mseLoss_eq_zero_iff hNb _ _).mp (h n (Finset.mem_univ n))
    exact congrFun (congrFun (congrFun hn i) j) k
  · intro h n _
    subst h
    simp

/-- Block-partitioned mean relative `L^2` error across `Nb` trajectories and `Nblocks` time
blocks, using distinct batch (`i`) and block (`n`) summation indices without extraneous
weight factors. -/
noncomputable def blockRelativeL2Error {Nb Nblocks NtBlock Nx : ℕ}
    (pred u : Fin Nb → Fin Nblocks → Fin NtBlock → Fin Nx → ℝ) : ℝ :=
  (∑ i : Fin Nb,
    (∑ n : Fin Nblocks, gridL2Norm (fun j k ↦ pred i n j k - u i n j k)) /
      (∑ n : Fin Nblocks, gridL2Norm (u i n))) / (Nb : ℝ)

/-- Unfolding lemma for `blockRelativeL2Error`. -/
theorem blockRelativeL2Error_def {Nb Nblocks NtBlock Nx : ℕ}
    (pred u : Fin Nb → Fin Nblocks → Fin NtBlock → Fin Nx → ℝ) :
    blockRelativeL2Error pred u =
      (∑ i : Fin Nb,
        (∑ n : Fin Nblocks, gridL2Norm (fun j k ↦ pred i n j k - u i n j k)) /
          (∑ n : Fin Nblocks, gridL2Norm (u i n))) / (Nb : ℝ) :=
  rfl

/-- `blockRelativeL2Error` is always nonnegative. -/
theorem blockRelativeL2Error_nonneg {Nb Nblocks NtBlock Nx : ℕ}
    (pred u : Fin Nb → Fin Nblocks → Fin NtBlock → Fin Nx → ℝ) :
    0 ≤ blockRelativeL2Error pred u :=
  div_nonneg
    (Finset.sum_nonneg fun _ _ ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ gridL2Norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ gridL2Norm_nonneg _))
    (Nat.cast_nonneg _)

/-- Exact-fit reflexivity of `blockRelativeL2Error`. -/
@[simp, grind =]
theorem blockRelativeL2Error_self {Nb Nblocks NtBlock Nx : ℕ}
    (u : Fin Nb → Fin Nblocks → Fin NtBlock → Fin Nx → ℝ) :
    blockRelativeL2Error u u = 0 := by
  simp [blockRelativeL2Error_def, gridL2Norm_def]

/-- On a nonempty batch (`0 < Nb`) with positive total block target norms,
`blockRelativeL2Error pred u = 0` if and only if `pred = u`. -/
theorem blockRelativeL2Error_eq_zero_iff {Nb Nblocks NtBlock Nx : ℕ} (hNb : 0 < Nb)
    {pred u : Fin Nb → Fin Nblocks → Fin NtBlock → Fin Nx → ℝ}
    (hu : ∀ i : Fin Nb, (∑ n : Fin Nblocks, gridL2Norm (u i n)) ≠ 0) :
    blockRelativeL2Error pred u = 0 ↔ pred = u := by
  have hNb' : (Nb : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNb.ne'
  rw [blockRelativeL2Error_def, div_eq_zero_iff, or_iff_left hNb',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ gridL2Norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ gridL2Norm_nonneg _)]
  constructor
  · intro h
    ext i n j k
    have hi := h i (Finset.mem_univ i)
    rw [div_eq_zero_iff, or_iff_left (hu i),
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ gridL2Norm_nonneg _] at hi
    have hn := (gridL2Norm_eq_zero_iff _).mp (hi n (Finset.mem_univ n))
    exact sub_eq_zero.mp (congrFun (congrFun hn j) k)
  · intro h i _
    subst h
    simp [gridL2Norm_def]

/-- Scale invariance of `blockRelativeL2Error` under nonzero scalar scaling `a ≠ 0`. -/
theorem blockRelativeL2Error_scale_invariant {Nb Nblocks NtBlock Nx : ℕ} {a : ℝ} (ha : a ≠ 0)
    (pred u : Fin Nb → Fin Nblocks → Fin NtBlock → Fin Nx → ℝ) :
    blockRelativeL2Error (fun i n j k ↦ a * pred i n j k) (fun i n j k ↦ a * u i n j k) =
      blockRelativeL2Error pred u := by
  rw [blockRelativeL2Error_def, blockRelativeL2Error_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnum : (∑ n : Fin Nblocks, gridL2Norm (fun j k ↦ a * pred i n j k - a * u i n j k)) =
      |a| * ∑ n : Fin Nblocks, gridL2Norm (fun j k ↦ pred i n j k - u i n j k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsub : (fun j k ↦ a * pred i n j k - a * u i n j k) =
        fun j k ↦ a * (pred i n j k - u i n j k) := by
      ext j k
      ring
    rw [hsub, gridL2Norm_smul]
  have hden : (∑ n : Fin Nblocks, gridL2Norm (fun j k ↦ a * u i n j k)) =
      |a| * ∑ n : Fin Nblocks, gridL2Norm (u i n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ gridL2Norm_smul a (u i n)
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr ha)

/-- Continuous unsupervised PDE residual loss
`∫_{t₀}^{t₁} ∫_{x₀}^{x₁} (waveResidual c u f x t)^2 dx dt`. -/
noncomputable def pdeResidualLoss (c : ℝ) (u f : ℝ → ℝ → ℝ) (x₀ x₁ t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, ∫ x in x₀..x₁, (waveResidual c u f x t) ^ 2

/-- Unfolding lemma for `pdeResidualLoss`. -/
theorem pdeResidualLoss_def (c : ℝ) (u f : ℝ → ℝ → ℝ) (x₀ x₁ t₀ t₁ : ℝ) :
    pdeResidualLoss c u f x₀ x₁ t₀ t₁ =
      ∫ t in t₀..t₁, ∫ x in x₀..x₁, (waveResidual c u f x t) ^ 2 :=
  rfl

/-- `pdeResidualLoss` is nonnegative on every oriented rectangle `x₀ ≤ x₁`, `t₀ ≤ t₁`. -/
theorem pdeResidualLoss_nonneg (c : ℝ) (u f : ℝ → ℝ → ℝ)
    {x₀ x₁ t₀ t₁ : ℝ} (hx : x₀ ≤ x₁) (ht : t₀ ≤ t₁) :
    0 ≤ pdeResidualLoss c u f x₀ x₁ t₀ t₁ := by
  rw [pdeResidualLoss_def]
  exact intervalIntegral.integral_nonneg ht fun t _ ↦
    intervalIntegral.integral_nonneg hx fun x _ ↦ sq_nonneg _

/-- Any global classical solution `IsWaveCauchySolution c u f` achieves zero `pdeResidualLoss`
on every rectangle `[x₀, x₁] × [t₀, t₁]`. -/
theorem pdeResidualLoss_eq_zero_of_isWaveCauchySolution {c : ℝ} {u f : ℝ → ℝ → ℝ}
    (hsol : IsWaveCauchySolution c u f) (x₀ x₁ t₀ t₁ : ℝ) :
    pdeResidualLoss c u f x₀ x₁ t₀ t₁ = 0 := by
  rw [pdeResidualLoss_def]
  simp [hsol.2]

/-- Any local classical solution `IsWaveCauchySolutionOn T c u f` achieves zero
`pdeResidualLoss` on every interior rectangle `[x₀, x₁] × [t₀, t₁]` with `0 < t₀` and
`t₁ < T`. -/
theorem pdeResidualLoss_eq_zero_of_isWaveCauchySolutionOn {T c : ℝ} {u f : ℝ → ℝ → ℝ}
    (hsol : IsWaveCauchySolutionOn T c u f) (x₀ x₁ : ℝ) {t₀ t₁ : ℝ}
    (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ < T) :
    pdeResidualLoss c u f x₀ x₁ t₀ t₁ = 0 := by
  rw [pdeResidualLoss_def]
  have hzero : ∀ t ∈ uIcc t₀ t₁,
      (∫ x in x₀..x₁, (waveResidual c u f x t) ^ 2) = 0 := by
    intro t ht
    rw [uIcc_of_le ht₀₁] at ht
    have htIoo : t ∈ Ioo 0 T := ⟨lt_of_lt_of_le ht₀ ht.1, lt_of_le_of_lt ht.2 ht₁⟩
    simp [hsol.2 _ t htIoo]
  rw [intervalIntegral.integral_congr hzero]
  simp

end LossFunctionals

/-! ### Part 2: Benchmark Case 1 (Constant Wave Speed) -/

section BenchmarkCase1

private lemma hasDerivAt_const_mul_cos (a w y : ℝ) :
    HasDerivAt (fun z ↦ a * Real.cos (w * z)) (-w * a * Real.sin (w * y)) y := by
  have harg : HasDerivAt (fun z ↦ w * z) w y := by
    simpa using (hasDerivAt_id y).const_mul w
  have hmul := harg.cos.const_mul a
  convert hmul using 1
  ring

private lemma hasDerivAt_const_mul_sin (b w y : ℝ) :
    HasDerivAt (fun z ↦ b * Real.sin (w * z)) (w * b * Real.cos (w * y)) y := by
  have harg : HasDerivAt (fun z ↦ w * z) w y := by
    simpa using (hasDerivAt_id y).const_mul w
  have hmul := harg.sin.const_mul b
  convert hmul using 1
  ring

private lemma hasDerivAt_poly_term (c : ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (fun r ↦ (c / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * r ^ (k + 2))
      ((c / ((k : ℝ) + 1)) * s ^ (k + 1)) s := by
  have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hd : (c / (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
      (((k + 2 : ℕ) : ℝ) * s ^ (k + 2 - 1)) = (c / ((k : ℝ) + 1)) * s ^ (k + 1) := by
    have hsub : k + 2 - 1 = k + 1 := rfl
    rw [hsub, Nat.cast_add, Nat.cast_ofNat]
    field_simp [h1, h2]
  rw [← hd]
  exact (hasDerivAt_pow (k + 2) s).const_mul (c / (((k : ℝ) + 1) * ((k : ℝ) + 2)))

private lemma hasDerivAt_poly_deriv_term (c : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun r ↦ (c / ((k : ℝ) + 1)) * r ^ (k + 1)) (c * t ^ k) t := by
  have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hd : (c / ((k : ℝ) + 1)) * (((k + 1 : ℕ) : ℝ) * t ^ (k + 1 - 1)) = c * t ^ k := by
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [h1]
  rw [← hd]
  exact (hasDerivAt_pow (k + 1) t).const_mul (c / ((k : ℝ) + 1))

private lemma hasDerivAt_trig_prod (a b w c1 s1 s : ℝ) :
    HasDerivAt (fun r ↦ a * Real.cos (w * r) * c1 + b * Real.sin (w * r) * s1)
      (-(w * a * c1) * Real.sin (w * s) + (w * b * s1) * Real.cos (w * s)) s := by
  have hfun : (fun r ↦ a * Real.cos (w * r) * c1 + b * Real.sin (w * r) * s1) =
      (fun r ↦ (a * c1) * Real.cos (w * r) + (b * s1) * Real.sin (w * r)) := by
    ext r
    ring
  rw [hfun]
  convert (hasDerivAt_const_mul_cos (a * c1) w s).add
    (hasDerivAt_const_mul_sin (b * s1) w s) using 1
  ring

/-- Right-hand side `f(x, t)` for the constant-speed benchmark (`c = 2`), combining a degree-2
polynomial in `t` with ten trigonometric space-time modes. -/
noncomputable def case1Rhs (c : ℝ) (cPoly : Fin 3 → ℝ) (a b : Fin 10 → ℝ) (x t : ℝ) : ℝ :=
  (∑ i : Fin 3, cPoly i * t ^ i.1) +
    ∑ i : Fin 10, 2 * (c ^ 2 - 1) * ((i.1 + 1 : ℝ) ^ 2) * Real.pi ^ 2 *
      (a i * Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
          Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * x) +
       b i * Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
          Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * x))

/-- Unfolding lemma for `case1Rhs`. -/
theorem case1Rhs_def (c : ℝ) (cPoly : Fin 3 → ℝ) (a b : Fin 10 → ℝ) (x t : ℝ) :
    case1Rhs c cPoly a b x t =
      (∑ i : Fin 3, cPoly i * t ^ i.1) +
        ∑ i : Fin 10, 2 * (c ^ 2 - 1) * ((i.1 + 1 : ℝ) ^ 2) * Real.pi ^ 2 *
          (a i * Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
              Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * x) +
           b i * Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
              Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * x)) :=
  rfl

/-- Joint continuity of `Function.uncurry (case1Rhs c cPoly a b)`. -/
theorem continuous_case1Rhs (c : ℝ) (cPoly : Fin 3 → ℝ) (a b : Fin 10 → ℝ) :
    Continuous (Function.uncurry (case1Rhs c cPoly a b)) := by
  change Continuous fun p : ℝ × ℝ ↦
    (∑ i : Fin 3, cPoly i * p.2 ^ i.1) +
      ∑ i : Fin 10, 2 * (c ^ 2 - 1) * ((i.1 + 1 : ℝ) ^ 2) * Real.pi ^ 2 *
        (a i * Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * p.2) *
            Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * p.1) +
         b i * Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * p.2) *
            Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * p.1))
  refine Continuous.add (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
    (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  · exact continuous_const.mul (continuous_snd.pow i.1)
  · refine continuous_const.mul (Continuous.add ?_ ?_)
    · exact ((continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_snd))).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_fst)))
    · exact ((continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_snd))).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_fst)))

/-- Analytical exact solution `u(x, t)` for the constant-speed benchmark, independent of `c`. -/
noncomputable def case1ExactSol (cPoly : Fin 3 → ℝ) (a b : Fin 10 → ℝ) (x t : ℝ) : ℝ :=
  (∑ i : Fin 3, cPoly i / (((i.1 + 1 : ℝ) * (i.1 + 2 : ℝ))) * t ^ (i.1 + 2)) +
    (2 : ℝ)⁻¹ * ∑ i : Fin 10,
      (a i * Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
          Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * x) +
       b i * Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
          Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * x))

/-- Unfolding lemma for `case1ExactSol`. -/
theorem case1ExactSol_def (cPoly : Fin 3 → ℝ) (a b : Fin 10 → ℝ) (x t : ℝ) :
    case1ExactSol cPoly a b x t =
      (∑ i : Fin 3, cPoly i / (((i.1 + 1 : ℝ) * (i.1 + 2 : ℝ))) * t ^ (i.1 + 2)) +
        (2 : ℝ)⁻¹ * ∑ i : Fin 10,
          (a i * Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
              Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * x) +
           b i * Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
              Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * x)) :=
  rfl

/-- Global `C^2` regularity of `Function.uncurry (case1ExactSol cPoly a b)`. -/
theorem contDiff_case1ExactSol (cPoly : Fin 3 → ℝ) (a b : Fin 10 → ℝ) :
    ContDiff ℝ 2 (Function.uncurry (case1ExactSol cPoly a b)) := by
  change ContDiff ℝ 2 fun p : ℝ × ℝ ↦
    (∑ i : Fin 3, cPoly i / (((i.1 + 1 : ℝ) * (i.1 + 2 : ℝ))) * p.2 ^ (i.1 + 2)) +
      (2 : ℝ)⁻¹ * ∑ i : Fin 10,
        (a i * Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * p.2) *
            Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * p.1) +
         b i * Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * p.2) *
            Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * p.1))
  refine ContDiff.add (ContDiff.sum fun i _ ↦ ?_)
    (contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_))
  · exact contDiff_const.mul (contDiff_snd.pow (i.1 + 2))
  · refine ContDiff.add ?_ ?_
    · exact ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd))).mul
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)))
    · exact ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))).mul
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)))

private lemma deriv_deriv_case1ExactSol_t (cPoly : Fin 3 → ℝ) (a b : Fin 10 → ℝ) (x t : ℝ) :
    deriv (fun s ↦ deriv (case1ExactSol cPoly a b x) s) t =
      (∑ i : Fin 3, cPoly i * t ^ i.1) -
        (2 : ℝ)⁻¹ * ∑ i : Fin 10, (2 * (i.1 + 1 : ℝ) * Real.pi) ^ 2 *
          (a i * Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
              Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * x) +
           b i * Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
              Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * x)) := by
  have h1 : deriv (case1ExactSol cPoly a b x) = fun s ↦
      (∑ i : Fin 3, cPoly i / (i.1 + 1 : ℝ) * s ^ (i.1 + 1)) +
        (2 : ℝ)⁻¹ * ∑ i : Fin 10,
          (-((2 * (i.1 + 1 : ℝ) * Real.pi) * a i *
              Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * x)) *
              Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * s) +
           (2 * (i.1 + 1 : ℝ) * Real.pi) * b i *
              Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * x) *
              Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * s)) := by
    ext s
    have hd : HasDerivAt (case1ExactSol cPoly a b x)
        ((∑ i : Fin 3, cPoly i / (i.1 + 1 : ℝ) * s ^ (i.1 + 1)) +
          (2 : ℝ)⁻¹ * ∑ i : Fin 10,
            (-((2 * (i.1 + 1 : ℝ) * Real.pi) * a i *
                Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * x)) *
                Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * s) +
             (2 * (i.1 + 1 : ℝ) * Real.pi) * b i *
                Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * x) *
                Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * s))) s := by
      refine (HasDerivAt.fun_sum fun i _ ↦ ?_).add
        ((HasDerivAt.fun_sum fun i _ ↦ ?_).const_mul (2 : ℝ)⁻¹)
      · exact hasDerivAt_poly_term (cPoly i) i.1 s
      · exact hasDerivAt_trig_prod (a i) (b i) (2 * (i.1 + 1 : ℝ) * Real.pi)
          (Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * x))
          (Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * x)) s
    exact hd.deriv
  rw [h1]
  have hd2 : HasDerivAt (fun s ↦
      (∑ i : Fin 3, cPoly i / (i.1 + 1 : ℝ) * s ^ (i.1 + 1)) +
        (2 : ℝ)⁻¹ * ∑ i : Fin 10,
          (-((2 * (i.1 + 1 : ℝ) * Real.pi) * a i *
              Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * x)) *
              Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * s) +
           (2 * (i.1 + 1 : ℝ) * Real.pi) * b i *
              Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * x) *
              Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * s)))
      ((∑ i : Fin 3, cPoly i * t ^ i.1) -
        (2 : ℝ)⁻¹ * ∑ i : Fin 10, (2 * (i.1 + 1 : ℝ) * Real.pi) ^ 2 *
          (a i * Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
              Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * x) +
           b i * Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
              Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * x))) t := by
    have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun i : Fin 3 ↦ fun _ ↦
        hasDerivAt_poly_deriv_term (cPoly i) i.1 t).add
      ((HasDerivAt.fun_sum (u := Finset.univ) fun i : Fin 10 ↦ fun _ ↦
        (hasDerivAt_const_mul_sin
          (-((2 * (i.1 + 1 : ℝ) * Real.pi) * a i *
            Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * x)))
          (2 * (i.1 + 1 : ℝ) * Real.pi) t).add
        (hasDerivAt_const_mul_cos
          ((2 * (i.1 + 1 : ℝ) * Real.pi) * b i *
            Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * x))
          (2 * (i.1 + 1 : ℝ) * Real.pi) t)).const_mul (2 : ℝ)⁻¹)
    convert hs using 1
    rw [sub_eq_add_neg, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  exact hd2.deriv

private lemma deriv_deriv_case1ExactSol_x (cPoly : Fin 3 → ℝ) (a b : Fin 10 → ℝ) (x t : ℝ) :
    deriv (fun y ↦ deriv (fun z ↦ case1ExactSol cPoly a b z t) y) x =
      -((2 : ℝ)⁻¹ * ∑ i : Fin 10, (2 * (i.1 + 1 : ℝ) * Real.pi) ^ 2 *
        (a i * Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
            Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * x) +
         b i * Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
            Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * x))) := by
  have h1 : deriv (fun z ↦ case1ExactSol cPoly a b z t) = fun y ↦
      (2 : ℝ)⁻¹ * ∑ i : Fin 10,
        (-((2 * (i.1 + 1 : ℝ) * Real.pi) * a i *
            Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * t)) *
            Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * y) +
         (2 * (i.1 + 1 : ℝ) * Real.pi) * b i *
            Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
            Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * y)) := by
    ext y
    have hd : HasDerivAt (fun z ↦ case1ExactSol cPoly a b z t)
        (0 + (2 : ℝ)⁻¹ * ∑ i : Fin 10,
          (-((2 * (i.1 + 1 : ℝ) * Real.pi) * a i *
              Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * t)) *
              Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * y) +
           (2 * (i.1 + 1 : ℝ) * Real.pi) * b i *
              Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
              Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * y))) y := by
      refine (hasDerivAt_const y _).add ((HasDerivAt.fun_sum fun i _ ↦ ?_).const_mul (2 : ℝ)⁻¹)
      have hcos := hasDerivAt_const_mul_cos
        (a i * Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * t)) (2 * (i.1 + 1 : ℝ) * Real.pi) y
      have hsin := hasDerivAt_const_mul_sin
        (b i * Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * t)) (2 * (i.1 + 1 : ℝ) * Real.pi) y
      convert hcos.add hsin using 1
      ring
    simpa [zero_add] using hd.deriv
  rw [h1]
  have hd2 : HasDerivAt (fun y ↦
      (2 : ℝ)⁻¹ * ∑ i : Fin 10,
        (-((2 * (i.1 + 1 : ℝ) * Real.pi) * a i *
            Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * t)) *
            Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * y) +
         (2 * (i.1 + 1 : ℝ) * Real.pi) * b i *
            Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
            Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * y)))
      (-((2 : ℝ)⁻¹ * ∑ i : Fin 10, (2 * (i.1 + 1 : ℝ) * Real.pi) ^ 2 *
        (a i * Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
            Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * x) +
         b i * Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
            Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * x)))) x := by
    have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun i : Fin 10 ↦ fun _ ↦
      (hasDerivAt_const_mul_sin
        (-((2 * (i.1 + 1 : ℝ) * Real.pi) * a i *
          Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * t)))
        (2 * (i.1 + 1 : ℝ) * Real.pi) x).add
      (hasDerivAt_const_mul_cos
        ((2 * (i.1 + 1 : ℝ) * Real.pi) * b i *
          Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * t))
        (2 * (i.1 + 1 : ℝ) * Real.pi) x)).const_mul (2 : ℝ)⁻¹
    convert hs using 1
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  exact hd2.deriv

/-- **Constant-speed benchmark solution theorem.** For every wave speed `c : ℝ` and all
parameters `cPoly, a, b`, `case1ExactSol cPoly a b` is a classical global solution of
`\partial_{tt} u - c^2 \partial_{xx} u = case1Rhs c cPoly a b`. -/
theorem isWaveCauchySolution_case1ExactSol (c : ℝ) (cPoly : Fin 3 → ℝ) (a b : Fin 10 → ℝ) :
    IsWaveCauchySolution c (case1ExactSol cPoly a b) (case1Rhs c cPoly a b) := by
  refine ⟨contDiff_case1ExactSol cPoly a b, fun x t ↦ ?_⟩
  rw [waveResidual_def, deriv_deriv_case1ExactSol_t, deriv_deriv_case1ExactSol_x, case1Rhs_def]
  have htrig : (2 : ℝ)⁻¹ * (c ^ 2 - 1) * ∑ i : Fin 10, (2 * (i.1 + 1 : ℝ) * Real.pi) ^ 2 *
        (a i * Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
            Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * x) +
         b i * Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
            Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * x)) =
      ∑ i : Fin 10, 2 * (c ^ 2 - 1) * ((i.1 + 1 : ℝ) ^ 2) * Real.pi ^ 2 *
        (a i * Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
            Real.cos (2 * (i.1 + 1 : ℝ) * Real.pi * x) +
         b i * Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * t) *
            Real.sin (2 * (i.1 + 1 : ℝ) * Real.pi * x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [← htrig]
  ring

/-- **Duhamel propagator recovery for Benchmark Case 1.** For every `0 < c`,
`case1ExactSol cPoly a b` equals `wavePropagator` applied to its own Cauchy data at `t = 0` and
forcing `case1Rhs c cPoly a b`. -/
theorem case1ExactSol_eq_wavePropagator {c : ℝ} (hc : 0 < c)
    (cPoly : Fin 3 → ℝ) (a b : Fin 10 → ℝ) (x t : ℝ) :
    case1ExactSol cPoly a b x t =
      wavePropagator c
        (fun y ↦ case1ExactSol cPoly a b y 0)
        (fun y ↦ deriv (case1ExactSol cPoly a b y) 0)
        (case1Rhs c cPoly a b) x t :=
  have hsol := isWaveCauchySolution_case1ExactSol c cPoly a b
  eq_wavePropagator_of_wave_pde hc hsol.1 (continuous_case1Rhs c cPoly a b) hsol.2 x t

/-- Specialization of `case1ExactSol_eq_wavePropagator` to the paper's benchmark wave speed
`c = 2`. -/
theorem case1ExactSol_eq_wavePropagator_two (cPoly : Fin 3 → ℝ) (a b : Fin 10 → ℝ)
    (x t : ℝ) :
    case1ExactSol cPoly a b x t =
      wavePropagator 2
        (fun y ↦ case1ExactSol cPoly a b y 0)
        (fun y ↦ deriv (case1ExactSol cPoly a b y) 0)
        (case1Rhs 2 cPoly a b) x t :=
  case1ExactSol_eq_wavePropagator (by norm_num) cPoly a b x t

end BenchmarkCase1

/-! ### Part 3: Benchmark Case 2 (Variable Wave Speed) and Source Erratum #2 -/

section BenchmarkCase2

/-- Variable wave speed `c(x, t) = √(cos(2 n π (t + x)) + 1)`. -/
noncomputable def case2WaveSpeed (n : ℕ) (x t : ℝ) : ℝ :=
  Real.sqrt (Real.cos (2 * n * Real.pi * (t + x)) + 1)

/-- Unfolding lemma for `case2WaveSpeed`. -/
theorem case2WaveSpeed_def (n : ℕ) (x t : ℝ) :
    case2WaveSpeed n x t = Real.sqrt (Real.cos (2 * n * Real.pi * (t + x)) + 1) :=
  rfl

/-- `case2WaveSpeed` is always nonnegative. -/
theorem case2WaveSpeed_nonneg (n : ℕ) (x t : ℝ) : 0 ≤ case2WaveSpeed n x t :=
  Real.sqrt_nonneg _

/-- Exact squared variable wave speed identity. -/
@[simp, grind =]
theorem case2WaveSpeed_sq (n : ℕ) (x t : ℝ) :
    (case2WaveSpeed n x t) ^ 2 = Real.cos (2 * n * Real.pi * (t + x)) + 1 :=
  Real.sq_sqrt (by linarith [Real.neg_one_le_cos (2 * (n : ℝ) * Real.pi * (t + x))])

/-- Exact solution `u(x, t) = ∑ m, c_m cos(2 (m + 1) π (t + x))` for the variable-speed
benchmark. -/
noncomputable def case2ExactSol (M : ℕ) (c : Fin M → ℝ) (x t : ℝ) : ℝ :=
  ∑ m : Fin M, c m * Real.cos (2 * (m.1 + 1 : ℝ) * Real.pi * (t + x))

/-- Unfolding lemma for `case2ExactSol`. -/
theorem case2ExactSol_def (M : ℕ) (c : Fin M → ℝ) (x t : ℝ) :
    case2ExactSol M c x t =
      ∑ m : Fin M, c m * Real.cos (2 * (m.1 + 1 : ℝ) * Real.pi * (t + x)) :=
  rfl

/-- Printed forcing term `f(x, t)` in `arXiv:2202.13429v1` for the variable-speed benchmark
(missing a leading `1 / 2` factor). -/
noncomputable def case2PrintedRhs (M n : ℕ) (c : Fin M → ℝ) (x t : ℝ) : ℝ :=
  ∑ m : Fin M, c m * (2 * (m.1 + 1 : ℝ) * Real.pi) ^ 2 *
    (Real.cos (2 * Real.pi * ((m.1 + 1 : ℝ) + n) * t) *
        Real.cos (2 * Real.pi * ((m.1 + 1 : ℝ) + n) * x) -
      Real.sin (2 * Real.pi * ((m.1 + 1 : ℝ) + n) * t) *
        Real.sin (2 * Real.pi * ((m.1 + 1 : ℝ) + n) * x) +
      Real.cos (2 * Real.pi * ((n : ℝ) - (m.1 + 1 : ℝ)) * t) *
        Real.cos (2 * Real.pi * ((n : ℝ) - (m.1 + 1 : ℝ)) * x) -
      Real.sin (2 * Real.pi * ((n : ℝ) - (m.1 + 1 : ℝ)) * t) *
        Real.sin (2 * Real.pi * ((n : ℝ) - (m.1 + 1 : ℝ)) * x))

/-- Unfolding lemma for `case2PrintedRhs`. -/
theorem case2PrintedRhs_def (M n : ℕ) (c : Fin M → ℝ) (x t : ℝ) :
    case2PrintedRhs M n c x t =
      ∑ m : Fin M, c m * (2 * (m.1 + 1 : ℝ) * Real.pi) ^ 2 *
        (Real.cos (2 * Real.pi * ((m.1 + 1 : ℝ) + n) * t) *
            Real.cos (2 * Real.pi * ((m.1 + 1 : ℝ) + n) * x) -
          Real.sin (2 * Real.pi * ((m.1 + 1 : ℝ) + n) * t) *
            Real.sin (2 * Real.pi * ((m.1 + 1 : ℝ) + n) * x) +
          Real.cos (2 * Real.pi * ((n : ℝ) - (m.1 + 1 : ℝ)) * t) *
            Real.cos (2 * Real.pi * ((n : ℝ) - (m.1 + 1 : ℝ)) * x) -
          Real.sin (2 * Real.pi * ((n : ℝ) - (m.1 + 1 : ℝ)) * t) *
            Real.sin (2 * Real.pi * ((n : ℝ) - (m.1 + 1 : ℝ)) * x)) :=
  rfl

/-- Exact (repaired) forcing term `(2 : ℝ)⁻¹ * case2PrintedRhs M n c x t` satisfying the
variable-speed wave PDE for `case2ExactSol`. -/
noncomputable def case2ExactRhs (M n : ℕ) (c : Fin M → ℝ) (x t : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * case2PrintedRhs M n c x t

/-- Unfolding lemma for `case2ExactRhs`. -/
theorem case2ExactRhs_def (M n : ℕ) (c : Fin M → ℝ) (x t : ℝ) :
    case2ExactRhs M n c x t = (2 : ℝ)⁻¹ * case2PrintedRhs M n c x t :=
  rfl

/-- Global `C^2` regularity of `Function.uncurry (case2ExactSol M c)`. -/
theorem contDiff_case2ExactSol (M : ℕ) (c : Fin M → ℝ) :
    ContDiff ℝ 2 (Function.uncurry (case2ExactSol M c)) := by
  change ContDiff ℝ 2 fun p : ℝ × ℝ ↦
    ∑ m : Fin M, c m * Real.cos (2 * (m.1 + 1 : ℝ) * Real.pi * (p.2 + p.1))
  refine ContDiff.sum fun m _ ↦ ?_
  exact contDiff_const.mul
    (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_snd.add contDiff_fst)))

private lemma hasDerivAt_const_mul_cos_add (a w x s : ℝ) :
    HasDerivAt (fun r ↦ a * Real.cos (w * (r + x))) (-w * a * Real.sin (w * (s + x))) s := by
  have harg : HasDerivAt (fun r ↦ w * (r + x)) w s := by
    simpa using ((hasDerivAt_id s).add_const x).const_mul w
  have hmul := harg.cos.const_mul a
  convert hmul using 1
  ring

private lemma hasDerivAt_const_mul_sin_add (b w x s : ℝ) :
    HasDerivAt (fun r ↦ b * Real.sin (w * (r + x))) (w * b * Real.cos (w * (s + x))) s := by
  have harg : HasDerivAt (fun r ↦ w * (r + x)) w s := by
    simpa using ((hasDerivAt_id s).add_const x).const_mul w
  have hmul := harg.sin.const_mul b
  convert hmul using 1
  ring

private lemma deriv_deriv_case2ExactSol_t (M : ℕ) (c : Fin M → ℝ) (x t : ℝ) :
    deriv (fun s ↦ deriv (case2ExactSol M c x) s) t =
      -∑ m : Fin M, c m * (2 * (m.1 + 1 : ℝ) * Real.pi) ^ 2 *
        Real.cos (2 * (m.1 + 1 : ℝ) * Real.pi * (t + x)) := by
  have h1 : deriv (case2ExactSol M c x) = fun s ↦
      ∑ m : Fin M,
        (-((2 * (m.1 + 1 : ℝ) * Real.pi) * c m)) *
          Real.sin (2 * (m.1 + 1 : ℝ) * Real.pi * (s + x)) := by
    ext s
    have hd : HasDerivAt (case2ExactSol M c x)
        (∑ m : Fin M,
          (-((2 * (m.1 + 1 : ℝ) * Real.pi) * c m)) *
            Real.sin (2 * (m.1 + 1 : ℝ) * Real.pi * (s + x))) s := by
      refine HasDerivAt.fun_sum fun m _ ↦ ?_
      convert hasDerivAt_const_mul_cos_add (c m) (2 * (m.1 + 1 : ℝ) * Real.pi) x s using 1
      ring
    exact hd.deriv
  rw [h1]
  have hd2 : HasDerivAt
      (fun s ↦ ∑ m : Fin M,
        (-((2 * (m.1 + 1 : ℝ) * Real.pi) * c m)) *
          Real.sin (2 * (m.1 + 1 : ℝ) * Real.pi * (s + x)))
      (-∑ m : Fin M, c m * (2 * (m.1 + 1 : ℝ) * Real.pi) ^ 2 *
        Real.cos (2 * (m.1 + 1 : ℝ) * Real.pi * (t + x))) t := by
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun m : Fin M ↦ fun _ ↦
      hasDerivAt_const_mul_sin_add (-((2 * (m.1 + 1 : ℝ) * Real.pi) * c m))
        (2 * (m.1 + 1 : ℝ) * Real.pi) x t
    convert hs using 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  exact hd2.deriv

private lemma deriv_deriv_case2ExactSol_x (M : ℕ) (c : Fin M → ℝ) (x t : ℝ) :
    deriv (fun y ↦ deriv (fun z ↦ case2ExactSol M c z t) y) x =
      -∑ m : Fin M, c m * (2 * (m.1 + 1 : ℝ) * Real.pi) ^ 2 *
        Real.cos (2 * (m.1 + 1 : ℝ) * Real.pi * (t + x)) := by
  have hsymm : (fun z ↦ case2ExactSol M c z t) = case2ExactSol M c t := by
    ext z
    simp only [case2ExactSol_def, add_comm t z]
  rw [hsymm]
  simpa only [add_comm x t] using deriv_deriv_case2ExactSol_t M c t x

/-- **Variable-speed benchmark PDE identity.** For all `M, n : ℕ`, `c : Fin M → ℝ`, and
`x, t : ℝ`, `case2ExactSol M c` solves `\partial_{tt} u - c(x, t)^2 \partial_{xx} u =
case2ExactRhs M n c x t`. -/
theorem case2ExactSol_wave_pde (M n : ℕ) (c : Fin M → ℝ) (x t : ℝ) :
    deriv (fun s ↦ deriv (case2ExactSol M c x) s) t -
      (case2WaveSpeed n x t) ^ 2 *
        deriv (fun y ↦ deriv (fun z ↦ case2ExactSol M c z t) y) x =
      case2ExactRhs M n c x t := by
  rw [deriv_deriv_case2ExactSol_t, deriv_deriv_case2ExactSol_x, case2WaveSpeed_sq,
    case2ExactRhs_def, case2PrintedRhs_def, Finset.mul_sum]
  have hlhs :
      (-∑ m : Fin M, c m * (2 * (m.1 + 1 : ℝ) * Real.pi) ^ 2 *
          Real.cos (2 * (m.1 + 1 : ℝ) * Real.pi * (t + x))) -
        (Real.cos (2 * (n : ℝ) * Real.pi * (t + x)) + 1) *
          (-∑ m : Fin M, c m * (2 * (m.1 + 1 : ℝ) * Real.pi) ^ 2 *
            Real.cos (2 * (m.1 + 1 : ℝ) * Real.pi * (t + x))) =
      ∑ m : Fin M, c m * (2 * (m.1 + 1 : ℝ) * Real.pi) ^ 2 *
        (Real.cos (2 * (n : ℝ) * Real.pi * (t + x)) *
          Real.cos (2 * (m.1 + 1 : ℝ) * Real.pi * (t + x))) := by
    have hfactor :
        (-∑ m : Fin M, c m * (2 * (m.1 + 1 : ℝ) * Real.pi) ^ 2 *
            Real.cos (2 * (m.1 + 1 : ℝ) * Real.pi * (t + x))) -
          (Real.cos (2 * (n : ℝ) * Real.pi * (t + x)) + 1) *
            (-∑ m : Fin M, c m * (2 * (m.1 + 1 : ℝ) * Real.pi) ^ 2 *
              Real.cos (2 * (m.1 + 1 : ℝ) * Real.pi * (t + x))) =
        Real.cos (2 * (n : ℝ) * Real.pi * (t + x)) *
          ∑ m : Fin M, c m * (2 * (m.1 + 1 : ℝ) * Real.pi) ^ 2 *
            Real.cos (2 * (m.1 + 1 : ℝ) * Real.pi * (t + x)) := by
      ring
    rw [hfactor, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hlhs]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let A : ℝ := 2 * (n : ℝ) * Real.pi * (t + x)
  let B : ℝ := 2 * (m.1 + 1 : ℝ) * Real.pi * (t + x)
  have hprod : Real.cos A * Real.cos B =
      (2 : ℝ)⁻¹ * (Real.cos (A + B) + Real.cos (A - B)) := by
    linarith [Real.cos_add A B, Real.cos_sub A B]
  have hAB_add : A + B =
      2 * Real.pi * ((m.1 + 1 : ℝ) + n) * t + 2 * Real.pi * ((m.1 + 1 : ℝ) + n) * x := by
    dsimp [A, B]
    ring
  have hAB_sub : A - B =
      2 * Real.pi * ((n : ℝ) - (m.1 + 1 : ℝ)) * t +
        2 * Real.pi * ((n : ℝ) - (m.1 + 1 : ℝ)) * x := by
    dsimp [A, B]
    ring
  have hcos_prod : Real.cos (2 * (n : ℝ) * Real.pi * (t + x)) *
        Real.cos (2 * (m.1 + 1 : ℝ) * Real.pi * (t + x)) =
      (2 : ℝ)⁻¹ *
        (Real.cos (2 * Real.pi * ((m.1 + 1 : ℝ) + n) * t) *
            Real.cos (2 * Real.pi * ((m.1 + 1 : ℝ) + n) * x) -
          Real.sin (2 * Real.pi * ((m.1 + 1 : ℝ) + n) * t) *
            Real.sin (2 * Real.pi * ((m.1 + 1 : ℝ) + n) * x) +
          Real.cos (2 * Real.pi * ((n : ℝ) - (m.1 + 1 : ℝ)) * t) *
            Real.cos (2 * Real.pi * ((n : ℝ) - (m.1 + 1 : ℝ)) * x) -
          Real.sin (2 * Real.pi * ((n : ℝ) - (m.1 + 1 : ℝ)) * t) *
            Real.sin (2 * Real.pi * ((n : ℝ) - (m.1 + 1 : ℝ)) * x)) := by
    change Real.cos A * Real.cos B = _
    rw [hprod, hAB_add, hAB_sub, Real.cos_add, Real.cos_add]
    ring
  rw [hcos_prod]
  ring

/-- **Source Erratum #2 counterexample witness.** At `M = 1`, `n = 1`, `c = fun _ ↦ 1`, and
`(x, t) = (0, 0)`, the variable-speed PDE operator on `case2ExactSol` evaluates to `4 * Real.pi ^ 2`
whereas `case2PrintedRhs` evaluates to `8 * Real.pi ^ 2`. -/
theorem case2PrintedRhs_ne_wave_pde_witness :
    deriv (fun s ↦ deriv (case2ExactSol 1 (fun _ ↦ 1) 0) s) 0 -
        (case2WaveSpeed 1 0 0) ^ 2 *
          deriv (fun y ↦ deriv (fun z ↦ case2ExactSol 1 (fun _ ↦ 1) z 0) y) 0 =
        4 * Real.pi ^ 2 ∧
      case2PrintedRhs 1 1 (fun _ ↦ 1) 0 0 = 8 * Real.pi ^ 2 ∧
      deriv (fun s ↦ deriv (case2ExactSol 1 (fun _ ↦ 1) 0) s) 0 -
        (case2WaveSpeed 1 0 0) ^ 2 *
          deriv (fun y ↦ deriv (fun z ↦ case2ExactSol 1 (fun _ ↦ 1) z 0) y) 0 ≠
        case2PrintedRhs 1 1 (fun _ ↦ 1) 0 0 := by
  have hpde := case2ExactSol_wave_pde 1 1 (fun _ ↦ 1) 0 0
  have hprint : case2PrintedRhs 1 1 (fun _ ↦ 1) 0 0 = 8 * Real.pi ^ 2 := by
    rw [case2PrintedRhs_def, Fin.sum_univ_one]
    simp only [Fin.isValue, Fin.val_zero, Nat.cast_one, mul_zero,
      Real.cos_zero, Real.sin_zero, mul_one, sub_zero, one_mul]
    ring
  have hlhs : deriv (fun s ↦ deriv (case2ExactSol 1 (fun _ ↦ 1) 0) s) 0 -
      (case2WaveSpeed 1 0 0) ^ 2 *
        deriv (fun y ↦ deriv (fun z ↦ case2ExactSol 1 (fun _ ↦ 1) z 0) y) 0 =
      4 * Real.pi ^ 2 := by
    rw [hpde, case2ExactRhs_def, hprint]
    ring
  refine ⟨hlhs, hprint, ?_⟩
  rw [hlhs, hprint]
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  linarith

end BenchmarkCase2

end Papers.arxiv_2202_13429
