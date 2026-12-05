module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien Mai, The Viet Bui, Quoc Phong Nguyen,
   Tho V. Le, "Estimation of Recursive Route Choice Models with Incomplete Trip Observations",
   arXiv:2204.12992 (v1), https://arxiv.org/abs/2204.12992. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2204_12992.DirectReaching

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Decomposition-Composition (DC) Algorithm for Incomplete Trip Observations

This module formalizes Section 4.2 (`\label{sec:DC}` subsection 4.2, Theorem 1 `\label{theo:th2}`,
Equations (15)–(17), Algorithm 2 `\label{algo:LL-missing}`, lines 604–768) and the 4-link diamond
route choice network benchmark of Tien Mai, The Viet Bui, Quoc Phong Nguyen, and Tho V. Le,
*"Estimation of Recursive Route Choice Models with Incomplete Trip Observations"*
(`arXiv:2204.12992v1`) under standard Lean axioms, building on `Defs.lean`,
`RecursiveModels.lean`, and the Section 4.1 direct reaching-probability system in
`DirectReaching.lean`:

1. **Decomposition-Composition (DC) linear system and hitting-probability recovery**: extended
   link carrier `Option L` ($\widetilde{\mathcal{A}} \cup \{r\}$), the literal and transposed
   $(|\widetilde{\mathcal{A}}| + 1) \times (|\widetilde{\mathcal{A}}| + 1)$ matrices
   $\mathbf{Q}^0$ (`dcMatrixPaper`, `dcMatrix`), source matrix $\mathbf{H}$ (`dcSourceMatrix`),
   single-pair matrix $\mathbf{Q}^j$ and artificial vector $\mathbf{q}$ (`dcSinglePairMatrix`,
   `dcArtificialVec`), the Decomposition-Composition algebraic equivalence
   (`dcSinglePairMatrix_mulVec_add_eq`, `pi_eq_dcSinglePairMatrix_mulVec_add_iff`), block-diagonal
   lifting and invertibility of $\widetilde{\mathbf{I}} - \mathbf{Q}^0$
   (`isUnit_one_sub_dcMatrix`, `isUnit_one_sub_dcMatrixPaper`,
   `isUnit_one_sub_dcMatrix_rlTransitionMatrix`,
   `isUnit_one_sub_dcMatrix_nrlTransitionMatrix`), explicit block inverse entries
   (`dcSolutionMatrix`, `dcSolutionMatrixPaper`, `dcSolutionMatrix_some_apply`,
   `dcSolutionMatrixPaper_some_apply`), the exact renewal factorization relating
   $(\mathbf{I} - \mathbf{P})^{-1}$ and `reachingProb P k a` (`one_sub_mulVec_reachingProbVec`,
   `reachingProb_eq_dcSolutionMatrix_div`,
   `reachingProb_rlTransitionMatrix_eq_dcSolutionMatrix_div`,
   `reachingProb_eq_dcSolutionMatrix_of_noReturn`), and concrete acyclic and cyclic RL
   counterexamples (`dc_transpose_counterexample_fin3`, `dc_cyclic_counterexample_fin4`).
2. **DC Jacobian (Equation (17)), triangular LU solver, Algorithm 2, and link-probability
   derivatives**: algebraic Jacobian system (`dcJacobianMatrix`, `dcJacobian_eq_and_unique`),
   genuine `HasDerivAt` differentiation of $\boldsymbol{\Pi}$ and normalized hitting probabilities
   (`hasDerivAt_dcSolutionMatrix_apply`, `hasDerivAt_reachingProb_via_dc`), Algorithm 2 RL
   composition derivative (`hasDerivAt_dcSolutionMatrix_rl`), linear-system count
   $(T + 1) N^{\mathrm{dest}}$ (`dcLinearSystemCount`,
   `dcLinearSystemCount_independent_of_pairs`), two-stage and triangular LU factorization solver
   identities (`luSolve_eq_inv_mul`, `luSolve_of_isLowerTriangular_isUpperTriangular`), and
   closed-form parameter derivatives of RL and NRL link choice probabilities
   (`hasDerivAt_rlLinkProb`, `hasDerivAt_nrlLinkProb`).
3. **Four-link diamond route choice network benchmark (`Fin 4`)**: a 4-link diamond network
   (`diamondNetwork`, `diamondUtility`, `diamondValue`, `diamondTransitionMatrix`) jointly
   instantiating negative utilities, network reachability, the RL Bellman equation, substochastic
   no-recurrent-class hypotheses, absorbed and DC system invertibility, and exact
   hitting-probability recovery.

## Main declarations

- `dcMatrixPaper`, `dcMatrix`, `dcSourceMatrix`, `dcSinglePairMatrix`, `dcArtificialVec`,
  `dcSinglePairMatrix_mulVec_add_eq`, `pi_eq_dcSinglePairMatrix_mulVec_add_iff`,
  `isUnit_one_sub_dcMatrixPaper`, `isUnit_one_sub_dcMatrix`,
  `isUnit_one_sub_dcMatrix_rlTransitionMatrix`, `isUnit_one_sub_dcMatrix_nrlTransitionMatrix`,
  `dcSolutionMatrix`, `dcSolutionMatrixPaper`, `dcSolutionMatrix_some_apply`,
  `dcSolutionMatrixPaper_some_apply`, `one_sub_mulVec_reachingProbVec`,
  `reachingProb_eq_dcSolutionMatrix_div`,
  `reachingProb_rlTransitionMatrix_eq_dcSolutionMatrix_div`,
  `reachingProb_eq_dcSolutionMatrix_of_noReturn`, `threeLinkDAG`,
  `dc_transpose_counterexample_fin3`, `fourLinkCycleNet`, `dc_cyclic_counterexample_fin4`
- `dcJacobianMatrix`, `dcJacobian_eq_and_unique`, `hasDerivAt_dcSolutionMatrix_apply`,
  `hasDerivAt_reachingProb_via_dc`, `hasDerivAt_dcSolutionMatrix_rl`,
  `hasDerivAt_dcSolutionMatrix_rl_of_bellman`, `dcLinearSystemCount`,
  `dcLinearSystemCount_independent_of_pairs`, `luSolve_eq_inv_mul`,
  `luSolve_of_isLowerTriangular_isUpperTriangular`, `hasDerivAt_rlLinkProb`,
  `hasDerivAt_nrlLinkProb`
- `diamondNetwork`, `diamondUtility`, `diamondValue`, `satisfiesRLBellman_diamondValue`,
  `diamondTransitionMatrix`, `isUnit_diamond_systems`,
  `reachingProb_diamond_zero_three_eq_dcSolutionMatrix`

## Source correspondence

- Section 4.2, Theorem 1 and Equations (15)–(16) (`\label{theo:th2}`, `\label{eq:recursive-pi'}`,
  `\label{eq:linear-system-pik}`, lines 604–726): `dcMatrixPaper`, `dcMatrix`, `dcSourceMatrix`,
  `dcSinglePairMatrix`, `dcArtificialVec`, `dcSinglePairMatrix_mulVec_add_eq`,
  `pi_eq_dcSinglePairMatrix_mulVec_add_iff`, `isUnit_one_sub_dcMatrixPaper`,
  `isUnit_one_sub_dcMatrix`, `isUnit_one_sub_dcMatrix_rlTransitionMatrix`,
  `isUnit_one_sub_dcMatrix_nrlTransitionMatrix`, `dcSolutionMatrix`, `dcSolutionMatrixPaper`,
  `reachingProb_eq_dcSolutionMatrix_div`,
  `reachingProb_rlTransitionMatrix_eq_dcSolutionMatrix_div`,
  `reachingProb_eq_dcSolutionMatrix_of_noReturn`, `dc_transpose_counterexample_fin3`,
  `dc_cyclic_counterexample_fin4`.
- Section 4.2, Equation (17), Algorithm 2, LU factorization, and link-probability derivatives
  (`\label{eq:gradient-missing-prob}`, `\label{algo:LL-missing}`, lines 728–768):
  `dcJacobianMatrix`, `dcJacobian_eq_and_unique`, `hasDerivAt_dcSolutionMatrix_apply`,
  `hasDerivAt_reachingProb_via_dc`, `hasDerivAt_dcSolutionMatrix_rl`,
  `hasDerivAt_dcSolutionMatrix_rl_of_bellman`, `dcLinearSystemCount`,
  `dcLinearSystemCount_independent_of_pairs`, `luSolve_eq_inv_mul`,
  `luSolve_of_isLowerTriangular_isUpperTriangular`, `hasDerivAt_rlLinkProb`,
  `hasDerivAt_rlLinkProb_of_mem`, `hasDerivAt_nrlLinkProb`, `hasDerivAt_nrlLinkProb_of_mem`.
- Four-link diamond benchmark: `diamondNetwork`, `diamondUtility_hasNegativeUtilities`,
  `diamondNetwork_reaches_dest`, `satisfiesRLBellman_diamondValue`,
  `diamondExpValue_eq_mulVec_add`, `diamondTransitionMatrix`,
  `isRowSubstochastic_and_hasNoRecurrentClass_diamondTransitionMatrix`, `isUnit_diamond_systems`,
  `reachingProb_diamond_zero_three_eq_dcSolutionMatrix`.
-/

open scoped Matrix

namespace Papers.arxiv_2204_12992

public section

variable {L : Type*}

private theorem mul_inv_of_isUnit [Fintype L] [DecidableEq L] {A : Matrix L L ℝ} (hA : IsUnit A) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private theorem inv_mul_of_isUnit [Fintype L] [DecidableEq L] {A : Matrix L L ℝ} (hA : IsUnit A) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private theorem inv_one_sub_of_pow_three_eq_zero [Fintype L] [DecidableEq L] {A : Matrix L L ℝ}
    (hA : A ^ 3 = 0) : (1 - A)⁻¹ = 1 + A + A ^ 2 := by
  refine Matrix.inv_eq_right_inv ?_
  have h2 : A ^ 2 = A * A := sq A
  have h3 : A ^ 3 = A * (A * A) := by rw [pow_succ', h2]
  calc (1 - A) * (1 + A + A ^ 2)
      = 1 - A ^ 3 := by
          rw [h2, h3]
          simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
    _ = 1 := by rw [hA, sub_zero]

/-! ### 1. Decomposition-Composition (DC) Linear System and Hitting-Probability Recovery -/

/-- Literal $(|\widetilde{\mathcal{A}}| + 1) \times (|\widetilde{\mathcal{A}}| + 1)$ matrix
$\mathbf{Q}^0$ on `Option L` with $Q^0_{\mathrm{some}\ s, \mathrm{some}\ s'} = P(s' \mid s)$ and
zeros in the artificial row and column `none`. -/
def dcMatrixPaper (P : Matrix L L ℝ) : Matrix (Option L) (Option L) ℝ :=
  Matrix.of fun s s' ↦ match s, s' with | some x, some y => P x y | _, _ => 0

/-- Definitional expansion of `dcMatrixPaper`. -/
theorem dcMatrixPaper_def (P : Matrix L L ℝ) :
    dcMatrixPaper P =
      Matrix.of fun s s' ↦ match s, s' with | some x, some y => P x y | _, _ => 0 := by rfl

/-- Evaluation of `dcMatrixPaper` on `(some x, some y)`. -/
@[simp, grind =] theorem dcMatrixPaper_some_some (P : Matrix L L ℝ) (x y : L) :
    dcMatrixPaper P (some x) (some y) = P x y := by rfl

/-- Evaluation of `dcMatrixPaper` on `(some x, none)`. -/
@[simp, grind =] theorem dcMatrixPaper_some_none (P : Matrix L L ℝ) (x : L) :
    dcMatrixPaper P (some x) none = 0 := by rfl

/-- Evaluation of `dcMatrixPaper` on `(none, s')`. -/
@[simp, grind =] theorem dcMatrixPaper_none (P : Matrix L L ℝ) (s' : Option L) :
    dcMatrixPaper P none s' = 0 := by rfl

/-- Transposed $(|\widetilde{\mathcal{A}}| + 1) \times (|\widetilde{\mathcal{A}}| + 1)$ matrix
$\mathbf{Q}^0$ on `Option L` with $Q^0_{\mathrm{some}\ s, \mathrm{some}\ s'} = P(s \mid s')$ and
zeros in the artificial row and column `none`. -/
def dcMatrix (P : Matrix L L ℝ) : Matrix (Option L) (Option L) ℝ :=
  Matrix.of fun s s' ↦ match s, s' with | some x, some y => P y x | _, _ => 0

/-- Definitional expansion of `dcMatrix`. -/
theorem dcMatrix_def (P : Matrix L L ℝ) :
    dcMatrix P =
      Matrix.of fun s s' ↦ match s, s' with | some x, some y => P y x | _, _ => 0 := by rfl

/-- Evaluation of `dcMatrix` on `(some x, some y)`. -/
@[simp, grind =] theorem dcMatrix_some_some (P : Matrix L L ℝ) (x y : L) :
    dcMatrix P (some x) (some y) = P y x := by rfl

/-- Evaluation of `dcMatrix` on `(some x, none)`. -/
@[simp, grind =] theorem dcMatrix_some_none (P : Matrix L L ℝ) (x : L) :
    dcMatrix P (some x) none = 0 := by rfl

/-- Evaluation of `dcMatrix` on `(none, s')`. -/
@[simp, grind =] theorem dcMatrix_none (P : Matrix L L ℝ) (s' : Option L) :
    dcMatrix P none s' = 0 := by rfl

/-- The transpose of `dcMatrix P` is `dcMatrixPaper P`
($\widehat{\mathbf{Q}} = (\mathbf{Q}^0)^\top$). -/
@[simp, grind =] theorem transpose_dcMatrix (P : Matrix L L ℝ) :
    (dcMatrix P)ᵀ = dcMatrixPaper P := by ext (_ | x) (_ | y) <;> rfl

/-- The transpose of `dcMatrixPaper P` is `dcMatrix P`. -/
@[simp, grind =] theorem transpose_dcMatrixPaper (P : Matrix L L ℝ) :
    (dcMatrixPaper P)ᵀ = dcMatrix P := by ext (_ | x) (_ | y) <;> rfl

/-- `dcMatrix P` equals `dcMatrixPaper (Pᵀ)`. -/
theorem dcMatrix_eq_dcMatrixPaper_transpose (P : Matrix L L ℝ) :
    dcMatrix P = dcMatrixPaper (Pᵀ) := by ext (_ | x) (_ | y) <;> rfl

/-- The $(|\widetilde{\mathcal{A}}| + 1) \times J$ source matrix $\mathbf{H}$ for incomplete pairs
$\{(u_j, v_j)\}_{j=1}^J$, with $H_{s, j} = 1$ if $s = r$ (`none`) or $s = u_j$ (`some (u j)`), and
$0$ otherwise. -/
def dcSourceMatrix [DecidableEq L] {J : ℕ} (u : Fin J → L) : Matrix (Option L) (Fin J) ℝ :=
  Matrix.of fun s j ↦ match s with | none => 1 | some x => if x = u j then 1 else 0

/-- Definitional expansion of `dcSourceMatrix`. -/
theorem dcSourceMatrix_def [DecidableEq L] {J : ℕ} (u : Fin J → L) :
    dcSourceMatrix u =
      Matrix.of fun s j ↦ match s with | none => 1 | some x => if x = u j then 1 else 0 := by rfl

/-- On the artificial link `none`, every entry of `dcSourceMatrix u` is `1`. -/
@[simp, grind =] theorem dcSourceMatrix_none [DecidableEq L] {J : ℕ} (u : Fin J → L) (j : Fin J) :
    dcSourceMatrix u none j = 1 := by rfl

/-- On a network link `some x`, `dcSourceMatrix u (some x) j` is the indicator of `x = u j`. -/
@[simp, grind =] theorem dcSourceMatrix_some [DecidableEq L] {J : ℕ} (u : Fin J → L) (x : L)
    (j : Fin J) : dcSourceMatrix u (some x) j = if x = u j then 1 else 0 := by rfl

/-- The single-pair $(|\widetilde{\mathcal{A}}| + 1) \times (|\widetilde{\mathcal{A}}| + 1)$
matrix $\mathbf{Q}^j$ on `Option L` with $Q^j_{\mathrm{some}\ x, \mathrm{some}\ y} = P(x \mid y)$,
$Q^j_{\mathrm{some}\ x, \mathrm{none}} = \mathbb{I}(x = u_j)$, and row `none` identically zero. -/
def dcSinglePairMatrix [DecidableEq L] (P : Matrix L L ℝ) (u_j : L) :
    Matrix (Option L) (Option L) ℝ :=
  Matrix.of fun s s' ↦
    match s, s' with
    | some x, some y => P y x
    | some x, none => if x = u_j then 1 else 0
    | none, _ => 0

/-- Definitional expansion of `dcSinglePairMatrix`. -/
theorem dcSinglePairMatrix_def [DecidableEq L] (P : Matrix L L ℝ) (u_j : L) :
    dcSinglePairMatrix P u_j =
      Matrix.of fun s s' ↦
        match s, s' with
        | some x, some y => P y x
        | some x, none => if x = u_j then 1 else 0
        | none, _ => 0 := by rfl

/-- Evaluation of `dcSinglePairMatrix` on `(some x, some y)`. -/
@[simp, grind =] theorem dcSinglePairMatrix_some_some [DecidableEq L] (P : Matrix L L ℝ)
    (u_j x y : L) : dcSinglePairMatrix P u_j (some x) (some y) = P y x := by rfl

/-- Evaluation of `dcSinglePairMatrix` on `(some x, none)`. -/
@[simp, grind =] theorem dcSinglePairMatrix_some_none [DecidableEq L] (P : Matrix L L ℝ)
    (u_j x : L) : dcSinglePairMatrix P u_j (some x) none = if x = u_j then 1 else 0 := by rfl

/-- Evaluation of `dcSinglePairMatrix` on `(none, s')`. -/
@[simp, grind =] theorem dcSinglePairMatrix_none [DecidableEq L] (P : Matrix L L ℝ) (u_j : L)
    (s' : Option L) : dcSinglePairMatrix P u_j none s' = 0 := by rfl

/-- The artificial-link indicator vector $\mathbf{q}$ on `Option L` with $q_r = 1$ (`none`) and
$q_s = 0$ for $s \in \widetilde{\mathcal{A}}$ (`some x`). -/
def dcArtificialVec : Option L → ℝ := fun s ↦ match s with | none => 1 | some _ => 0

/-- Definitional expansion of `dcArtificialVec`. -/
theorem dcArtificialVec_def :
    (dcArtificialVec : Option L → ℝ) = fun s ↦ match s with | none => 1 | some _ => 0 := by rfl

/-- `dcArtificialVec` evaluates to `1` at `none`. -/
@[simp, grind =] theorem dcArtificialVec_none :
    (dcArtificialVec : Option L → ℝ) none = 1 := by rfl

/-- `dcArtificialVec` evaluates to `0` at `some x`. -/
@[simp, grind =] theorem dcArtificialVec_some (x : L) :
    (dcArtificialVec : Option L → ℝ) (some x) = 0 := by rfl

/-- **Decomposition-Composition algebraic identity**: for any vector $\boldsymbol{\pi}^j$ on
`Option L` satisfying $\pi^j_r = 1$ (`π none = 1`), separating the last column of $\mathbf{Q}^j$
yields $\mathbf{Q}^j \boldsymbol{\pi}^j + \mathbf{q} =
\mathbf{Q}^0 \boldsymbol{\pi}^j + \mathbf{H}_{:, j}$. -/
theorem dcSinglePairMatrix_mulVec_add_eq [Fintype L] [DecidableEq L] {J : ℕ} (P : Matrix L L ℝ)
    (u : Fin J → L) (j : Fin J) {π : Option L → ℝ} (hπ : π none = 1) :
    dcSinglePairMatrix P (u j) *ᵥ π + dcArtificialVec =
      dcMatrix P *ᵥ π + (fun s ↦ dcSourceMatrix u s j) := by
  ext (_ | x)
  · simp [Matrix.mulVec, dotProduct]
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_option,
      dcSinglePairMatrix_some_none, hπ, mul_one, dcSinglePairMatrix_some_some,
      dcArtificialVec_some, add_zero, dcMatrix_some_none, dcMatrix_some_some,
      zero_add, dcSourceMatrix_some]
    exact add_comm _ _

/-- A vector $\boldsymbol{\pi}^j$ on `Option L` satisfies
$\boldsymbol{\pi}^j = \mathbf{Q}^j \boldsymbol{\pi}^j + \mathbf{q}$ iff it satisfies
$(\widetilde{\mathbf{I}} - \mathbf{Q}^0)\boldsymbol{\pi}^j = \mathbf{H}_{:, j}$. -/
theorem pi_eq_dcSinglePairMatrix_mulVec_add_iff [Fintype L] [DecidableEq L] {J : ℕ}
    (P : Matrix L L ℝ) (u : Fin J → L) (j : Fin J) (π : Option L → ℝ) :
    π = dcSinglePairMatrix P (u j) *ᵥ π + dcArtificialVec ↔
      (1 - dcMatrix P) *ᵥ π = (fun s ↦ dcSourceMatrix u s j) := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add,
    add_comm (fun s ↦ dcSourceMatrix u s j)]
  constructor
  · intro h
    have hnone : π none = 1 := by simpa [Matrix.mulVec, dotProduct] using congrFun h none
    rwa [dcSinglePairMatrix_mulVec_add_eq P u j hnone] at h
  · intro h
    have hnone : π none = 1 := by simpa [Matrix.mulVec, dotProduct] using congrFun h none
    rwa [← dcSinglePairMatrix_mulVec_add_eq P u j hnone] at h

/-! #### Block-Diagonal Lifting and Invertibility of $\widetilde{\mathbf{I}} - \mathbf{Q}^0$ -/

private def liftOptionOne (B : Matrix L L ℝ) : Matrix (Option L) (Option L) ℝ :=
  Matrix.of fun s s' ↦ match s, s' with | some x, some y => B x y | none, none => 1 | _, _ => 0

@[simp, grind =] private theorem liftOptionOne_some_some (B : Matrix L L ℝ) (x y : L) :
    liftOptionOne B (some x) (some y) = B x y := rfl

@[simp, grind =] private theorem liftOptionOne_some_none (B : Matrix L L ℝ) (x : L) :
    liftOptionOne B (some x) none = 0 := rfl

@[simp, grind =] private theorem liftOptionOne_none_some (B : Matrix L L ℝ) (y : L) :
    liftOptionOne B none (some y) = 0 := rfl

@[simp, grind =] private theorem liftOptionOne_none_none (B : Matrix L L ℝ) :
    liftOptionOne B none none = 1 := rfl

@[simp, grind =] private theorem liftOptionOne_one [DecidableEq L] :
    liftOptionOne (1 : Matrix L L ℝ) = (1 : Matrix (Option L) (Option L) ℝ) := by
  ext (_ | x) (_ | y) <;> simp [liftOptionOne, Matrix.one_apply]

@[simp, grind =] private theorem liftOptionOne_mul [Fintype L] (B₁ B₂ : Matrix L L ℝ) :
    liftOptionOne B₁ * liftOptionOne B₂ = liftOptionOne (B₁ * B₂) := by
  ext (_ | x) (_ | y) <;> simp [Matrix.mul_apply, Fintype.sum_option]

private theorem one_sub_dcMatrixPaper_eq_liftOptionOne [DecidableEq L] (P : Matrix L L ℝ) :
    1 - dcMatrixPaper P = liftOptionOne (1 - P) := by
  ext (_ | x) (_ | y) <;> simp [liftOptionOne, dcMatrixPaper, Matrix.one_apply]

private theorem one_sub_dcMatrix_eq_liftOptionOne [DecidableEq L] (P : Matrix L L ℝ) :
    1 - dcMatrix P = liftOptionOne (1 - Pᵀ) := by
  ext (_ | x) (_ | y) <;> simp [liftOptionOne, dcMatrix, Matrix.one_apply]

private theorem isUnit_liftOptionOne_iff [Fintype L] [DecidableEq L] (B : Matrix L L ℝ) :
    IsUnit (liftOptionOne B) ↔ IsUnit B := by
  constructor
  · rintro ⟨u, hu⟩
    let C : Matrix L L ℝ := Matrix.of fun x y ↦ u.inv (some x) (some y)
    have hBC : B * C = 1 := by
      ext x y; have h1 := congrFun (congrFun u.val_inv (some x)) (some y)
      rw [hu] at h1; simpa [C, Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply] using h1
    have hCB : C * B = 1 := by
      ext x y; have h1 := congrFun (congrFun u.inv_val (some x)) (some y)
      rw [hu] at h1; simpa [C, Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply] using h1
    exact ⟨⟨B, C, hBC, hCB⟩, rfl⟩
  · intro hB
    refine ⟨⟨liftOptionOne B, liftOptionOne B⁻¹, ?_, ?_⟩, rfl⟩
    · rw [liftOptionOne_mul, mul_inv_of_isUnit hB, liftOptionOne_one]
    · rw [liftOptionOne_mul, inv_mul_of_isUnit hB, liftOptionOne_one]

private theorem inv_liftOptionOne [Fintype L] [DecidableEq L] {B : Matrix L L ℝ} (hB : IsUnit B) :
    (liftOptionOne B)⁻¹ = liftOptionOne B⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [liftOptionOne_mul, mul_inv_of_isUnit hB, liftOptionOne_one])

private theorem inv_one_sub_dcMatrixPaper_eq_liftOptionOne [Fintype L] [DecidableEq L]
    {P : Matrix L L ℝ} (hU : IsUnit (1 - P)) :
    (1 - dcMatrixPaper P)⁻¹ = liftOptionOne (1 - P)⁻¹ := by
  rw [one_sub_dcMatrixPaper_eq_liftOptionOne, inv_liftOptionOne hU]

private theorem inv_one_sub_dcMatrix_eq_liftOptionOne [Fintype L] [DecidableEq L]
    {P : Matrix L L ℝ} (hU : IsUnit (1 - P)) :
    (1 - dcMatrix P)⁻¹ = liftOptionOne ((1 - P)⁻¹)ᵀ := by
  rw [one_sub_dcMatrix_eq_liftOptionOne]
  refine Matrix.inv_eq_right_inv ?_
  rw [liftOptionOne_mul]
  have hmul : (1 - Pᵀ) * ((1 - P)⁻¹)ᵀ = 1 := by
    calc (1 - Pᵀ) * ((1 - P)⁻¹)ᵀ = ((1 - P)⁻¹ * (1 - P))ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one]
      _ = 1 := by rw [inv_mul_of_isUnit hU, Matrix.transpose_one]
  rw [hmul, liftOptionOne_one]

/-- `1 - dcMatrixPaper P` is invertible if and only if `1 - P` is invertible. -/
theorem isUnit_one_sub_dcMatrixPaper_iff [Fintype L] [DecidableEq L] (P : Matrix L L ℝ) :
    IsUnit (1 - dcMatrixPaper P) ↔ IsUnit (1 - P) := by
  rw [one_sub_dcMatrixPaper_eq_liftOptionOne, isUnit_liftOptionOne_iff]

/-- `1 - dcMatrix P` is invertible if and only if `1 - P` is invertible. -/
theorem isUnit_one_sub_dcMatrix_iff [Fintype L] [DecidableEq L] (P : Matrix L L ℝ) :
    IsUnit (1 - dcMatrix P) ↔ IsUnit (1 - P) := by
  rw [one_sub_dcMatrix_eq_liftOptionOne, isUnit_liftOptionOne_iff]
  have hT : (1 : Matrix L L ℝ) - Pᵀ = (1 - P)ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one]
  rw [hT, Matrix.isUnit_transpose]

/-- When `1 - P` is invertible, `(1 - dcMatrixPaper P)⁻¹ (some s) (some s') = (1 - P)⁻¹ s s'`. -/
theorem inv_one_sub_dcMatrixPaper_some_some [Fintype L] [DecidableEq L] {P : Matrix L L ℝ}
    (hU : IsUnit (1 - P)) (s s' : L) :
    (1 - dcMatrixPaper P)⁻¹ (some s) (some s') = (1 - P)⁻¹ s s' := by
  rw [inv_one_sub_dcMatrixPaper_eq_liftOptionOne hU, liftOptionOne_some_some]

/-- When `1 - P` is invertible, `(1 - dcMatrix P)⁻¹ (some s) (some s') = (1 - P)⁻¹ s' s`. -/
theorem inv_one_sub_dcMatrix_some_some [Fintype L] [DecidableEq L] {P : Matrix L L ℝ}
    (hU : IsUnit (1 - P)) (s s' : L) :
    (1 - dcMatrix P)⁻¹ (some s) (some s') = (1 - P)⁻¹ s' s := by
  rw [inv_one_sub_dcMatrix_eq_liftOptionOne hU, liftOptionOne_some_some, Matrix.transpose_apply]

/-- If `P` is row-substochastic, then `dcMatrixPaper P` is row-substochastic. -/
theorem isRowSubstochastic_dcMatrixPaper [Fintype L] {P : Matrix L L ℝ}
    (hP : P.IsRowSubstochastic) : (dcMatrixPaper P).IsRowSubstochastic := by
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · cases s <;> cases s' <;> simp [hP.nonneg]
  · cases s with
    | none => simp
    | some x =>
      simp only [Fintype.sum_option, dcMatrixPaper_some_none, dcMatrixPaper_some_some, zero_add]
      exact hP.rowSum_le_one x

private theorem reflTransGen_dcMatrixPaper_some (P : Matrix L L ℝ) {i j : L}
    (h : Relation.ReflTransGen P.supportDigraph.Adj i j) :
    Relation.ReflTransGen (dcMatrixPaper P).supportDigraph.Adj (some i) (some j) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail hbc

/-- If `P` has no recurrent class, then `dcMatrixPaper P` has no recurrent class. -/
theorem hasNoRecurrentClass_dcMatrixPaper [Fintype L] {P : Matrix L L ℝ}
    (hnr : HasNoRecurrentClass P) : HasNoRecurrentClass (dcMatrixPaper P) := by
  rw [hasNoRecurrentClass_iff] at hnr ⊢
  intro s
  cases s with
  | none => exact ⟨none, Relation.ReflTransGen.refl, by simp⟩
  | some i =>
    obtain ⟨j, hrt, hj_lt⟩ := hnr i
    refine ⟨some j, reflTransGen_dcMatrixPaper_some P hrt, ?_⟩
    simpa [Fintype.sum_option] using hj_lt

/-- When `P` is row-substochastic and has no recurrent class, `1 - dcMatrixPaper P` is a unit. -/
theorem isUnit_one_sub_dcMatrixPaper [Fintype L] [DecidableEq L] {P : Matrix L L ℝ}
    (hP : P.IsRowSubstochastic) (hnr : HasNoRecurrentClass P) :
    IsUnit (1 - dcMatrixPaper P) :=
  (isUnit_one_sub_dcMatrixPaper_iff P).mpr (isUnit_one_sub_of_hasNoRecurrentClass hP hnr)

/-- When `P` is row-substochastic and has no recurrent class, `1 - dcMatrix P` is a unit. -/
theorem isUnit_one_sub_dcMatrix [Fintype L] [DecidableEq L] {P : Matrix L L ℝ}
    (hP : P.IsRowSubstochastic) (hnr : HasNoRecurrentClass P) :
    IsUnit (1 - dcMatrix P) :=
  (isUnit_one_sub_dcMatrix_iff P).mpr (isUnit_one_sub_of_hasNoRecurrentClass hP hnr)

/-- For an RL Bellman solution with `μ ≠ 0` on a network where every link reaches `net.dest`,
`1 - dcMatrix (rlTransitionMatrix net v μ V)` is invertible. -/
theorem isUnit_one_sub_dcMatrix_rlTransitionMatrix [Fintype L] [DecidableEq L]
    (net : RouteNetwork L) (v : L → L → ℝ) {μ : ℝ} (hμ : μ ≠ 0) (V : L → ℝ)
    (hV : ∀ k ≠ net.dest, V k = rlBellmanRHS net v μ V k)
    (hreach : ∀ s : L, Relation.ReflTransGen net.toDigraph.Adj s net.dest) :
    IsUnit (1 - dcMatrix (rlTransitionMatrix net v μ V)) :=
  (isUnit_one_sub_dcMatrix_iff _).mpr
    (isUnit_one_sub_rlTransitionMatrix net v hμ V hV hreach)

/-- For an NRL Bellman solution with `μ k ≠ 0` away from `net.dest` on a network where every link
reaches `net.dest`, `1 - dcMatrix (nrlTransitionMatrix net v μ V)` is invertible. -/
theorem isUnit_one_sub_dcMatrix_nrlTransitionMatrix [Fintype L] [DecidableEq L]
    (net : RouteNetwork L) (v : L → L → ℝ) (μ : L → ℝ) (V : L → ℝ)
    (hV : ∀ k ≠ net.dest, V k = nrlBellmanRHS net v μ V k) (hμ : ∀ k ≠ net.dest, μ k ≠ 0)
    (hreach : ∀ s : L, Relation.ReflTransGen net.toDigraph.Adj s net.dest) :
    IsUnit (1 - dcMatrix (nrlTransitionMatrix net v μ V)) :=
  (isUnit_one_sub_dcMatrix_iff _).mpr
    (isUnit_one_sub_nrlTransitionMatrix net v μ V hV hμ hreach)

/-! #### Closed-Form Entries of $\boldsymbol{\Pi}$ and Hitting-Probability Factorization -/

/-- The Decomposition-Composition solution matrix
$\boldsymbol{\Pi} = (\widetilde{\mathbf{I}} - \mathbf{Q}^0)^{-1}\mathbf{H}$ using `dcMatrix P`. -/
noncomputable def dcSolutionMatrix [Fintype L] [DecidableEq L] {J : ℕ} (P : Matrix L L ℝ)
    (u : Fin J → L) : Matrix (Option L) (Fin J) ℝ := (1 - dcMatrix P)⁻¹ * dcSourceMatrix u

/-- Definitional expansion of `dcSolutionMatrix`. -/
theorem dcSolutionMatrix_def [Fintype L] [DecidableEq L] {J : ℕ} (P : Matrix L L ℝ)
    (u : Fin J → L) : dcSolutionMatrix P u = (1 - dcMatrix P)⁻¹ * dcSourceMatrix u := by rfl

/-- The literal Decomposition-Composition solution matrix
$\boldsymbol{\Pi}^{\mathrm{paper}} = (\widetilde{\mathbf{I}} - \mathbf{Q}^0)^{-1}\mathbf{H}$ using
`dcMatrixPaper P`. -/
noncomputable def dcSolutionMatrixPaper [Fintype L] [DecidableEq L] {J : ℕ} (P : Matrix L L ℝ)
    (u : Fin J → L) : Matrix (Option L) (Fin J) ℝ := (1 - dcMatrixPaper P)⁻¹ * dcSourceMatrix u

/-- Definitional expansion of `dcSolutionMatrixPaper`. -/
theorem dcSolutionMatrixPaper_def [Fintype L] [DecidableEq L] {J : ℕ} (P : Matrix L L ℝ)
    (u : Fin J → L) :
    dcSolutionMatrixPaper P u = (1 - dcMatrixPaper P)⁻¹ * dcSourceMatrix u := by rfl

/-- When `1 - P` is invertible, `dcSolutionMatrix P u (some v) j = (1 - P)⁻¹ (u j) v`. -/
theorem dcSolutionMatrix_some_apply [Fintype L] [DecidableEq L] {J : ℕ} {P : Matrix L L ℝ}
    (hU : IsUnit (1 - P)) (u : Fin J → L) (v : L) (j : Fin J) :
    dcSolutionMatrix P u (some v) j = (1 - P)⁻¹ (u j) v := by
  rw [dcSolutionMatrix_def, inv_one_sub_dcMatrix_eq_liftOptionOne hU, Matrix.mul_apply,
    Fintype.sum_option]
  simp [Matrix.transpose_apply]

/-- When `1 - P` is invertible, `dcSolutionMatrix P u none j = 1`. -/
theorem dcSolutionMatrix_none_apply [Fintype L] [DecidableEq L] {J : ℕ} {P : Matrix L L ℝ}
    (hU : IsUnit (1 - P)) (u : Fin J → L) (j : Fin J) :
    dcSolutionMatrix P u none j = 1 := by
  rw [dcSolutionMatrix_def, inv_one_sub_dcMatrix_eq_liftOptionOne hU, Matrix.mul_apply,
    Fintype.sum_option]
  simp

/-- When `1 - P` is invertible, `dcSolutionMatrixPaper P u (some v) j = (1 - P)⁻¹ v (u j)`. -/
theorem dcSolutionMatrixPaper_some_apply [Fintype L] [DecidableEq L] {J : ℕ} {P : Matrix L L ℝ}
    (hU : IsUnit (1 - P)) (u : Fin J → L) (v : L) (j : Fin J) :
    dcSolutionMatrixPaper P u (some v) j = (1 - P)⁻¹ v (u j) := by
  rw [dcSolutionMatrixPaper_def, inv_one_sub_dcMatrixPaper_eq_liftOptionOne hU, Matrix.mul_apply,
    Fintype.sum_option]
  simp

/-- When `1 - P` is invertible, `dcSolutionMatrixPaper P u none j = 1`. -/
theorem dcSolutionMatrixPaper_none_apply [Fintype L] [DecidableEq L] {J : ℕ} {P : Matrix L L ℝ}
    (hU : IsUnit (1 - P)) (u : Fin J → L) (j : Fin J) :
    dcSolutionMatrixPaper P u none j = 1 := by
  rw [dcSolutionMatrixPaper_def, inv_one_sub_dcMatrixPaper_eq_liftOptionOne hU, Matrix.mul_apply,
    Fintype.sum_option]
  simp

/-- **Renewal identity for reaching-probability solutions**: if $\boldsymbol{\pi}$ satisfies
`SatisfiesReachingRecursion P a π`, then
$(\mathbf{I} - \mathbf{P})\boldsymbol{\pi} = (1 - (\mathbf{P}\boldsymbol{\pi})_a)\mathbf{h}^a$. -/
theorem one_sub_mulVec_of_satisfiesReachingRecursion [Fintype L] [DecidableEq L]
    (P : Matrix L L ℝ) (a : L) {π : L → ℝ} (hπ : SatisfiesReachingRecursion P a π) :
    (1 - P) *ᵥ π = (1 - (P *ᵥ π) a) • targetIndicator a := by
  rw [satisfiesReachingRecursion_iff] at hπ
  ext s
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    targetIndicator_apply]
  by_cases hs : s = a
  · subst hs; simp [hπ.2]
  · simp only [hs, ↓reduceIte, mul_zero, sub_eq_zero]; exact hπ.1 s hs

/-- **Renewal identity for `reachingProbVec`**: when `1 - absorbedTransitionMatrix P a` is
invertible, $(\mathbf{I} - \mathbf{P})\boldsymbol{\pi}^a =
(1 - (\mathbf{P}\boldsymbol{\pi}^a)_a)\mathbf{h}^a$. -/
theorem one_sub_mulVec_reachingProbVec [Fintype L] [DecidableEq L] {P : Matrix L L ℝ} {a : L}
    (hUQ : IsUnit (1 - absorbedTransitionMatrix P a)) :
    (1 - P) *ᵥ reachingProbVec P a =
      (1 - (P *ᵥ reachingProbVec P a) a) • targetIndicator a :=
  one_sub_mulVec_of_satisfiesReachingRecursion P a
    (satisfiesReachingRecursion_reachingProbVec_of_isUnit hUQ)

/-- When both `1 - P` and `1 - absorbedTransitionMatrix P a` are invertible,
`reachingProb P k a = (1 - (P *ᵥ reachingProbVec P a) a) * (1 - P)⁻¹ k a`. -/
theorem reachingProb_eq_one_sub_return_mul_inv [Fintype L] [DecidableEq L] {P : Matrix L L ℝ}
    {a : L} (hUP : IsUnit (1 - P)) (hUQ : IsUnit (1 - absorbedTransitionMatrix P a)) (k : L) :
    reachingProb P k a = (1 - (P *ᵥ reachingProbVec P a) a) * (1 - P)⁻¹ k a := by
  have hvec :
      reachingProbVec P a =
        (1 - (P *ᵥ reachingProbVec P a) a) • ((1 - P)⁻¹ *ᵥ targetIndicator a) := by
    calc reachingProbVec P a
        = (1 - P)⁻¹ *ᵥ ((1 - P) *ᵥ reachingProbVec P a) := by
            rw [Matrix.mulVec_mulVec, inv_mul_of_isUnit hUP, Matrix.one_mulVec]
      _ = (1 - (P *ᵥ reachingProbVec P a) a) • ((1 - P)⁻¹ *ᵥ targetIndicator a) := by
            rw [one_sub_mulVec_reachingProbVec hUQ, Matrix.mulVec_smul]
  have hk := congrFun hvec k
  simpa [reachingProb_def, Pi.smul_apply, smul_eq_mul, mulVec_targetIndicator] using hk

/-- When both `1 - P` and `1 - absorbedTransitionMatrix P a` are invertible,
`(1 - (P *ᵥ reachingProbVec P a) a) * (1 - P)⁻¹ a a = 1`. -/
theorem one_sub_return_mul_inv_self [Fintype L] [DecidableEq L] {P : Matrix L L ℝ} {a : L}
    (hUP : IsUnit (1 - P)) (hUQ : IsUnit (1 - absorbedTransitionMatrix P a)) :
    (1 - (P *ᵥ reachingProbVec P a) a) * (1 - P)⁻¹ a a = 1 := by
  have ha := reachingProb_eq_one_sub_return_mul_inv hUP hUQ a
  rwa [reachingProb_self_of_isUnit hUQ, eq_comm] at ha

/-- When both `1 - P` and `1 - absorbedTransitionMatrix P a` are invertible,
`(1 - P)⁻¹ a a ≠ 0`. -/
theorem inv_one_sub_self_ne_zero [Fintype L] [DecidableEq L] {P : Matrix L L ℝ} {a : L}
    (hUP : IsUnit (1 - P)) (hUQ : IsUnit (1 - absorbedTransitionMatrix P a)) :
    (1 - P)⁻¹ a a ≠ 0 :=
  right_ne_zero_of_mul_eq_one (one_sub_return_mul_inv_self hUP hUQ)

/-- **Exact hitting-probability factorization**: when both `1 - P` and
`1 - absorbedTransitionMatrix P a` are invertible,
`reachingProb P k a = (1 - P)⁻¹ k a / (1 - P)⁻¹ a a`. -/
theorem reachingProb_eq_inv_div_inv_self [Fintype L] [DecidableEq L] {P : Matrix L L ℝ} {a : L}
    (hUP : IsUnit (1 - P)) (hUQ : IsUnit (1 - absorbedTransitionMatrix P a)) (k : L) :
    reachingProb P k a = (1 - P)⁻¹ k a / (1 - P)⁻¹ a a := by
  have hne := inv_one_sub_self_ne_zero hUP hUQ
  have h1 := one_sub_return_mul_inv_self hUP hUQ
  rw [reachingProb_eq_one_sub_return_mul_inv hUP hUQ k, eq_div_iff hne, mul_right_comm, h1,
    one_mul]

/-- **General Decomposition-Composition Hitting-Probability Recovery**: when `P` is
row-substochastic and has no recurrent class, for every incomplete pair $(u_j, v_j)$,
$P(v_j \mid u_j) = \Pi_{v_j, j} / (\widetilde{\mathbf{I}} - \mathbf{Q}^0)^{-1}_{v_j, v_j}$. -/
theorem reachingProb_eq_dcSolutionMatrix_div [Fintype L] [DecidableEq L] {J : ℕ}
    {P : Matrix L L ℝ} (hP : P.IsRowSubstochastic) (hnr : HasNoRecurrentClass P)
    (u v : Fin J → L) (j : Fin J) :
    reachingProb P (u j) (v j) =
      dcSolutionMatrix P u (some (v j)) j /
        (1 - dcMatrix P)⁻¹ (some (v j)) (some (v j)) := by
  have hUP := isUnit_one_sub_of_hasNoRecurrentClass hP hnr
  have hUQ := isUnit_one_sub_absorbedTransitionMatrix_of_hasNoRecurrentClass hP hnr (v j)
  rw [reachingProb_eq_inv_div_inv_self hUP hUQ (u j), dcSolutionMatrix_some_apply hUP u (v j) j,
    inv_one_sub_dcMatrix_some_some hUP (v j) (v j)]

/-- Specialization of `reachingProb_eq_dcSolutionMatrix_div` to an RL Bellman transition matrix on
a network where every link reaches `net.dest`. -/
theorem reachingProb_rlTransitionMatrix_eq_dcSolutionMatrix_div [Fintype L] [DecidableEq L]
    {J : ℕ} (net : RouteNetwork L) (v : L → L → ℝ) {μ : ℝ} (hμ : μ ≠ 0) (V : L → ℝ)
    (hV : ∀ k ≠ net.dest, V k = rlBellmanRHS net v μ V k)
    (hreach : ∀ s : L, Relation.ReflTransGen net.toDigraph.Adj s net.dest)
    (u w : Fin J → L) (j : Fin J) :
    reachingProb (rlTransitionMatrix net v μ V) (u j) (w j) =
      dcSolutionMatrix (rlTransitionMatrix net v μ V) u (some (w j)) j /
        (1 - dcMatrix (rlTransitionMatrix net v μ V))⁻¹ (some (w j)) (some (w j)) :=
  reachingProb_eq_dcSolutionMatrix_div
    (isRowSubstochastic_rlTransitionMatrix net v hμ V hV)
    (hasNoRecurrentClass_rlTransitionMatrix net v μ V hreach) u w j

/-- **Unnormalized Decomposition-Composition Recovery under No Return Cycle at $v_j$**: when
`P` is row-substochastic, has no recurrent class, and
`(P *ᵥ reachingProbVec P (v j)) (v j) = 0`,
$(\mathbf{I} - \mathbf{P})^{-1}_{v_j, v_j} = 1$ and $P(v_j \mid u_j) = \Pi_{v_j, j}$. -/
theorem reachingProb_eq_dcSolutionMatrix_of_noReturn [Fintype L] [DecidableEq L] {J : ℕ}
    {P : Matrix L L ℝ} (hP : P.IsRowSubstochastic) (hnr : HasNoRecurrentClass P)
    (u v : Fin J → L) (j : Fin J) (hnoReturn : (P *ᵥ reachingProbVec P (v j)) (v j) = 0) :
    (1 - P)⁻¹ (v j) (v j) = 1 ∧
      reachingProb P (u j) (v j) = dcSolutionMatrix P u (some (v j)) j := by
  have hUP := isUnit_one_sub_of_hasNoRecurrentClass hP hnr
  have hUQ := isUnit_one_sub_absorbedTransitionMatrix_of_hasNoRecurrentClass hP hnr (v j)
  have hdiag : (1 - P)⁻¹ (v j) (v j) = 1 := by
    simpa [hnoReturn] using one_sub_return_mul_inv_self hUP hUQ
  refine ⟨hdiag, ?_⟩
  rw [reachingProb_eq_dcSolutionMatrix_div hP hnr u v j,
    inv_one_sub_dcMatrix_some_some hUP (v j) (v j), hdiag, div_one]

/-- When row `v j` of `P` is identically zero, `reachingProb P (u j) (v j)` equals
`dcSolutionMatrix P u (some (v j)) j`. -/
theorem reachingProb_eq_dcSolutionMatrix_of_row_zero [Fintype L] [DecidableEq L] {J : ℕ}
    {P : Matrix L L ℝ} (hP : P.IsRowSubstochastic) (hnr : HasNoRecurrentClass P)
    (u v : Fin J → L) (j : Fin J) (hrow : ∀ l : L, P (v j) l = 0) :
    reachingProb P (u j) (v j) = dcSolutionMatrix P u (some (v j)) j := by
  refine (reachingProb_eq_dcSolutionMatrix_of_noReturn hP hnr u v j ?_).2
  simp [Matrix.mulVec, dotProduct, hrow]

/-! ### 1a. Concrete Acyclic and Cyclic RL Counterexamples -/

/-- Three-link acyclic route network on `Fin 3` ($0 \to 1 \to 2 = d$). -/
def threeLinkDAG : RouteNetwork (Fin 3) where
  outgoing k := if k = 0 then {1} else if k = 1 then {2} else ∅
  dest := 2
  outgoing_dest := by decide

/-- Outgoing link neighborhoods of `threeLinkDAG`. -/
theorem threeLinkDAG_outgoing (k : Fin 3) :
    threeLinkDAG.outgoing k = if k = 0 then {1} else if k = 1 then {2} else ∅ := by rfl

/-- The destination link of `threeLinkDAG` is `2`. -/
@[simp, grind =] theorem threeLinkDAG_dest : threeLinkDAG.dest = 2 := by rfl

/-- Every link in `threeLinkDAG` reaches `threeLinkDAG.dest`. -/
theorem threeLinkDAG_reaches_dest (s : Fin 3) :
    Relation.ReflTransGen threeLinkDAG.toDigraph.Adj s threeLinkDAG.dest := by
  fin_cases s
  · exact Relation.ReflTransGen.head (b := 1)
      (by simp [threeLinkDAG_outgoing])
      (Relation.ReflTransGen.single (by simp [threeLinkDAG_outgoing]))
  · exact Relation.ReflTransGen.single (by simp [threeLinkDAG_outgoing])
  · exact Relation.ReflTransGen.refl

/-- Strictly negative deterministic link utility $v(a \mid k) = -1 < 0$ on `Fin 3`. -/
def threeLinkDAGUtility : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ -1

/-- Definitional expansion of `threeLinkDAGUtility`. -/
theorem threeLinkDAGUtility_def :
    threeLinkDAGUtility = fun _ _ : Fin 3 ↦ (-1 : ℝ) := by rfl

/-- Pointwise evaluation of `threeLinkDAGUtility`. -/
@[simp, grind =] theorem threeLinkDAGUtility_apply (k a : Fin 3) :
    threeLinkDAGUtility k a = -1 := by rfl

/-- `threeLinkDAGUtility` satisfies `HasNegativeUtilities` on `threeLinkDAG`. -/
theorem threeLinkDAGUtility_hasNegativeUtilities :
    threeLinkDAG.HasNegativeUtilities threeLinkDAGUtility := by
  rw [RouteNetwork.hasNegativeUtilities_iff]
  intro k a _
  rw [threeLinkDAGUtility_apply]
  norm_num

/-- Exact RL Bellman value function on `threeLinkDAG` ($V(0) = -2, V(1) = -1, V(2) = 0$). -/
def threeLinkDAGValue : Fin 3 → ℝ := fun k ↦ if k = 0 then -2 else if k = 1 then -1 else 0

/-- Definitional expansion of `threeLinkDAGValue`. -/
theorem threeLinkDAGValue_def :
    threeLinkDAGValue = fun k : Fin 3 ↦ if k = 0 then -2 else if k = 1 then -1 else 0 := by
  rfl

/-- Pointwise evaluation of `threeLinkDAGValue`. -/
@[simp, grind =] theorem threeLinkDAGValue_apply (k : Fin 3) :
    threeLinkDAGValue k = if k = 0 then -2 else if k = 1 then -1 else 0 := by rfl

/-- `threeLinkDAGValue` satisfies `SatisfiesRLBellman` on `threeLinkDAG` with scale $\mu = 1$. -/
theorem satisfiesRLBellman_threeLinkDAGValue :
    SatisfiesRLBellman threeLinkDAG threeLinkDAGUtility 1 threeLinkDAGValue := by
  rw [satisfiesRLBellman_iff]
  refine ⟨fun k hk ↦ ?_, by simp⟩
  fin_cases k
  · simp [threeLinkDAGValue_apply, rlBellmanRHS_def, threeLinkDAG_outgoing,
      threeLinkDAGUtility_apply]
    norm_num
  · simp [threeLinkDAGValue_apply, rlBellmanRHS_def, threeLinkDAG_outgoing,
      threeLinkDAGUtility_apply]
  · exact (hk rfl).elim

/-- The RL transition matrix on `threeLinkDAG` with $P_{0,1} = 1$, $P_{1,2} = 1$, and $0$
elsewhere. -/
noncomputable def threeLinkDAGMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  rlTransitionMatrix threeLinkDAG threeLinkDAGUtility 1 threeLinkDAGValue

/-- Definitional expansion of `threeLinkDAGMatrix`. -/
theorem threeLinkDAGMatrix_def :
    threeLinkDAGMatrix =
      rlTransitionMatrix threeLinkDAG threeLinkDAGUtility 1 threeLinkDAGValue := by rfl

private theorem threeLinkDAGMatrix_eq :
    threeLinkDAGMatrix =
      Matrix.of fun k a : Fin 3 ↦
        if (k = 0 ∧ a = 1) ∨ (k = 1 ∧ a = 2) then 1 else 0 := by
  have h01 : (-1 : ℝ) + -1 + 2 = 0 := by norm_num
  ext k a; fin_cases k <;> fin_cases a <;>
    simp [threeLinkDAGMatrix_def, rlTransitionMatrix_apply, rlLinkProb_def, threeLinkDAG_outgoing,
      threeLinkDAGUtility_apply, threeLinkDAGValue_apply, h01]

/-- `threeLinkDAGMatrix` is row-substochastic and has no recurrent class. -/
theorem isRowSubstochastic_and_hasNoRecurrentClass_threeLinkDAGMatrix :
    threeLinkDAGMatrix.IsRowSubstochastic ∧ HasNoRecurrentClass threeLinkDAGMatrix := by
  rw [threeLinkDAGMatrix_def]
  exact ⟨isRowSubstochastic_rlTransitionMatrix threeLinkDAG threeLinkDAGUtility one_ne_zero
      threeLinkDAGValue (satisfiesRLBellman_iff.mp satisfiesRLBellman_threeLinkDAGValue).1,
    hasNoRecurrentClass_rlTransitionMatrix threeLinkDAG threeLinkDAGUtility 1 threeLinkDAGValue
      threeLinkDAG_reaches_dest⟩

private theorem absorbedTransitionMatrix_threeLinkDAGMatrix_two :
    absorbedTransitionMatrix threeLinkDAGMatrix 2 = threeLinkDAGMatrix := by
  ext k a; rw [absorbedTransitionMatrix_apply, threeLinkDAGMatrix_eq]
  fin_cases k <;> fin_cases a <;> rfl

private theorem inv_one_sub_threeLinkDAGMatrix :
    (1 - threeLinkDAGMatrix)⁻¹ = 1 + threeLinkDAGMatrix + threeLinkDAGMatrix ^ 2 := by
  refine inv_one_sub_of_pow_three_eq_zero ?_
  rw [threeLinkDAGMatrix_eq]
  ext k a; fin_cases k <;> fin_cases a <;>
    simp [pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_three]

/-- Concrete 3-link acyclic RL network counterexample showing that for the unconnected pair
$(u_0, v_0) = (0, 2)$ on `threeLinkDAG` (with negative utilities and an exact RL Bellman
solution), `reachingProb threeLinkDAGMatrix 0 2 = 1` and
`dcSolutionMatrix threeLinkDAGMatrix (fun _ : Fin 1 ↦ 0) (some 2) 0 = 1`, whereas the literal
non-transposed matrix `dcMatrixPaper` gives
`dcSolutionMatrixPaper threeLinkDAGMatrix (fun _ : Fin 1 ↦ 0) (some 2) 0 = 0 ≠ 1`. -/
theorem dc_transpose_counterexample_fin3 :
    (0 : Fin 3) ≠ 2 ∧
      threeLinkDAG.IsUnconnectedPair (0, 2) ∧
      threeLinkDAG.HasNegativeUtilities threeLinkDAGUtility ∧
      SatisfiesRLBellman threeLinkDAG threeLinkDAGUtility 1 threeLinkDAGValue ∧
      threeLinkDAGMatrix.IsRowSubstochastic ∧
      HasNoRecurrentClass threeLinkDAGMatrix ∧
      reachingProb threeLinkDAGMatrix 0 2 = 1 ∧
      dcSolutionMatrix threeLinkDAGMatrix (fun _ : Fin 1 ↦ 0) (some 2) 0 = 1 ∧
      dcSolutionMatrixPaper threeLinkDAGMatrix (fun _ : Fin 1 ↦ 0) (some 2) 0 = 0 ∧
      dcSolutionMatrixPaper threeLinkDAGMatrix (fun _ : Fin 1 ↦ 0) (some 2) 0 ≠
        reachingProb threeLinkDAGMatrix 0 2 := by
  have hsub := isRowSubstochastic_and_hasNoRecurrentClass_threeLinkDAGMatrix
  have hU : IsUnit (1 - threeLinkDAGMatrix) :=
    isUnit_one_sub_of_hasNoRecurrentClass hsub.1 hsub.2
  have hunconn : threeLinkDAG.IsUnconnectedPair (0, 2) := by
    simp [RouteNetwork.isUnconnectedPair_iff, threeLinkDAG_outgoing]
  have h02 : (1 - threeLinkDAGMatrix)⁻¹ 0 2 = 1 := by
    rw [inv_one_sub_threeLinkDAGMatrix, threeLinkDAGMatrix_eq]; simp [sq, Matrix.mul_apply]
  have h20 : (1 - threeLinkDAGMatrix)⁻¹ 2 0 = 0 := by
    rw [inv_one_sub_threeLinkDAGMatrix, threeLinkDAGMatrix_eq]; simp [sq, Matrix.mul_apply]
  have hreach : reachingProb threeLinkDAGMatrix 0 2 = 1 := by
    rw [reachingProb_eq_inv_apply, absorbedTransitionMatrix_threeLinkDAGMatrix_two, h02]
  have hdc : dcSolutionMatrix threeLinkDAGMatrix (fun _ : Fin 1 ↦ 0) (some 2) 0 = 1 := by
    rw [dcSolutionMatrix_some_apply hU, h02]
  have hdcPaper :
      dcSolutionMatrixPaper threeLinkDAGMatrix (fun _ : Fin 1 ↦ 0) (some 2) 0 = 0 := by
    rw [dcSolutionMatrixPaper_some_apply hU, h20]
  refine ⟨by decide, hunconn, threeLinkDAGUtility_hasNegativeUtilities,
    satisfiesRLBellman_threeLinkDAGValue, hsub.1, hsub.2, hreach, hdc, hdcPaper, ?_⟩
  rw [hdcPaper, hreach]; exact zero_ne_one

/-- Four-link cyclic route network on `Fin 4` ($0 \to 1 \leftrightarrow 2 \to 3 = d$). -/
def fourLinkCycleNet : RouteNetwork (Fin 4) where
  outgoing k := if k = 0 then {1} else if k = 1 then {2} else if k = 2 then {1, 3} else ∅
  dest := 3
  outgoing_dest := by decide

/-- Outgoing link neighborhoods of `fourLinkCycleNet`. -/
theorem fourLinkCycleNet_outgoing (k : Fin 4) :
    fourLinkCycleNet.outgoing k =
      if k = 0 then {1} else if k = 1 then {2} else if k = 2 then {1, 3} else ∅ := by rfl

/-- The destination link of `fourLinkCycleNet` is `3`. -/
@[simp, grind =] theorem fourLinkCycleNet_dest : fourLinkCycleNet.dest = 3 := by rfl

/-- Every link in `fourLinkCycleNet` reaches `fourLinkCycleNet.dest`. -/
theorem fourLinkCycleNet_reaches_dest (s : Fin 4) :
    Relation.ReflTransGen fourLinkCycleNet.toDigraph.Adj s fourLinkCycleNet.dest := by
  have h23 : fourLinkCycleNet.toDigraph.Adj 2 3 := by simp [fourLinkCycleNet_outgoing]
  have h12 : fourLinkCycleNet.toDigraph.Adj 1 2 := by simp [fourLinkCycleNet_outgoing]
  have h01 : fourLinkCycleNet.toDigraph.Adj 0 1 := by simp [fourLinkCycleNet_outgoing]
  fin_cases s
  · exact Relation.ReflTransGen.head h01 (.head h12 (.single h23))
  · exact Relation.ReflTransGen.head h12 (.single h23)
  · exact Relation.ReflTransGen.single h23
  · exact Relation.ReflTransGen.refl

/-- Strictly negative deterministic link utilities on `fourLinkCycleNet`. -/
noncomputable def fourLinkCycleUtility : Fin 4 → Fin 4 → ℝ :=
  fun k a ↦ if k = 2 ∧ a = 3 then -2 * Real.log 2 else -(Real.log 2 / 2)

/-- Definitional expansion of `fourLinkCycleUtility`. -/
theorem fourLinkCycleUtility_def : fourLinkCycleUtility =
    fun k a : Fin 4 ↦ if k = 2 ∧ a = 3 then -2 * Real.log 2 else -(Real.log 2 / 2) := by rfl

/-- Pointwise evaluation of `fourLinkCycleUtility`. -/
@[simp, grind =] theorem fourLinkCycleUtility_apply (k a : Fin 4) :
    fourLinkCycleUtility k a =
      if k = 2 ∧ a = 3 then -2 * Real.log 2 else -(Real.log 2 / 2) := by rfl

/-- Every link utility value `fourLinkCycleUtility k a` is strictly negative. -/
theorem fourLinkCycleUtility_neg (k a : Fin 4) : fourLinkCycleUtility k a < 0 := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [fourLinkCycleUtility_apply]; split_ifs <;> linarith

/-- `fourLinkCycleUtility` satisfies `HasNegativeUtilities` on `fourLinkCycleNet`. -/
theorem fourLinkCycleUtility_hasNegativeUtilities :
    fourLinkCycleNet.HasNegativeUtilities fourLinkCycleUtility :=
  RouteNetwork.hasNegativeUtilities_iff.mpr fun k a _ ↦ fourLinkCycleUtility_neg k a

/-- Exact RL Bellman value function on `fourLinkCycleNet` for scale $\mu = 1$. -/
noncomputable def fourLinkCycleValue : Fin 4 → ℝ :=
  fun k ↦ if k = 0 then -2 * Real.log 2
    else if k = 1 then -(3 * Real.log 2 / 2)
    else if k = 2 then -Real.log 2 else 0

/-- Definitional expansion of `fourLinkCycleValue`. -/
theorem fourLinkCycleValue_def : fourLinkCycleValue = fun k : Fin 4 ↦
    if k = 0 then -2 * Real.log 2 else if k = 1 then -(3 * Real.log 2 / 2)
    else if k = 2 then -Real.log 2 else 0 := by rfl

/-- Pointwise evaluation of `fourLinkCycleValue`. -/
@[simp, grind =] theorem fourLinkCycleValue_apply (k : Fin 4) : fourLinkCycleValue k =
    if k = 0 then -2 * Real.log 2 else if k = 1 then -(3 * Real.log 2 / 2)
    else if k = 2 then -Real.log 2 else 0 := by rfl

/-- `fourLinkCycleValue` satisfies `SatisfiesRLBellman` on `fourLinkCycleNet` with $\mu = 1$. -/
theorem satisfiesRLBellman_fourLinkCycleValue :
    SatisfiesRLBellman fourLinkCycleNet fourLinkCycleUtility 1 fourLinkCycleValue := by
  rw [satisfiesRLBellman_iff]
  refine ⟨fun k hk ↦ ?_, by simp [fourLinkCycleValue_apply]⟩
  fin_cases k
  · change fourLinkCycleValue 0 =
      rlBellmanRHS fourLinkCycleNet fourLinkCycleUtility 1 fourLinkCycleValue 0
    simp only [fourLinkCycleValue_apply, rlBellmanRHS_def, Finset.logSumExp_def,
      fourLinkCycleNet_outgoing, fourLinkCycleUtility_apply, one_mul, div_one, ↓reduceIte]
    rw [Finset.sum_singleton]; dsimp
    rw [show -(Real.log 2 / 2) + -(3 * Real.log 2 / 2) = -2 * Real.log 2 by ring, Real.log_exp]
  · change fourLinkCycleValue 1 =
      rlBellmanRHS fourLinkCycleNet fourLinkCycleUtility 1 fourLinkCycleValue 1
    simp only [fourLinkCycleValue_apply, rlBellmanRHS_def, Finset.logSumExp_def,
      fourLinkCycleNet_outgoing, fourLinkCycleUtility_apply, one_mul, div_one, ↓reduceIte]
    dsimp; rw [Finset.sum_singleton]; dsimp
    rw [show -(Real.log 2 / 2) + -Real.log 2 = -(3 * Real.log 2 / 2) by ring, Real.log_exp]
  · change fourLinkCycleValue 2 =
      rlBellmanRHS fourLinkCycleNet fourLinkCycleUtility 1 fourLinkCycleValue 2
    simp only [fourLinkCycleValue_apply, rlBellmanRHS_def, Finset.logSumExp_def,
      fourLinkCycleNet_outgoing, fourLinkCycleUtility_apply, one_mul, div_one]
    dsimp; rw [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)]; dsimp
    rw [show -(Real.log 2 / 2) + -(3 * Real.log 2 / 2) = -Real.log 2 + -Real.log 2 by ring,
      show -2 * Real.log 2 + 0 = -Real.log 2 + -Real.log 2 by ring,
      Real.exp_add (-Real.log 2) (-Real.log 2),
      show Real.exp (-Real.log 2) = 1 / 2 by
        rw [← Real.log_inv, Real.exp_log (by positivity)]; norm_num,
      show (1 / 2 : ℝ) * (1 / 2) + 1 / 2 * (1 / 2) = (2 : ℝ)⁻¹ by norm_num,
      Real.log_inv]
  · exact (hk rfl).elim

/-- The RL transition matrix on `fourLinkCycleNet` ($P_{0,1}=P_{1,2}=1$, $P_{2,1}=P_{2,3}=1/2$). -/
noncomputable def fourLinkCycleMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  rlTransitionMatrix fourLinkCycleNet fourLinkCycleUtility 1 fourLinkCycleValue

/-- Definitional expansion of `fourLinkCycleMatrix`. -/
theorem fourLinkCycleMatrix_def : fourLinkCycleMatrix =
    rlTransitionMatrix fourLinkCycleNet fourLinkCycleUtility 1 fourLinkCycleValue := by rfl

private theorem fourLinkCycleMatrix_eq :
    fourLinkCycleMatrix =
      Matrix.of fun k a : Fin 4 ↦
        if k = 0 ∧ a = 1 then 1
        else if k = 1 ∧ a = 2 then 1
        else if k = 2 ∧ (a = 1 ∨ a = 3) then (1 / 2 : ℝ)
        else 0 := by
  have h0 : -(Real.log 2 / 2) + -(3 * Real.log 2 / 2) + 2 * Real.log 2 = 0 := by ring
  have h1 : -(Real.log 2 / 2) + -Real.log 2 + 3 * Real.log 2 / 2 = 0 := by ring
  have h21 : Real.exp (-(Real.log 2 / 2) + -(3 * Real.log 2 / 2) + Real.log 2) = 2⁻¹ := by
    rw [show -(Real.log 2 / 2) + -(3 * Real.log 2 / 2) + Real.log 2 = -Real.log 2 by ring,
      ← Real.log_inv, Real.exp_log (by positivity)]
  have h23 : Real.exp (-(2 * Real.log 2) + Real.log 2) = 2⁻¹ := by
    rw [show -(2 * Real.log 2) + Real.log 2 = -Real.log 2 by ring,
      ← Real.log_inv, Real.exp_log (by positivity)]
  ext k a; fin_cases k <;> fin_cases a <;>
    simp [fourLinkCycleMatrix_def, rlTransitionMatrix_apply, rlLinkProb_def,
      fourLinkCycleNet_outgoing, fourLinkCycleUtility_apply, fourLinkCycleValue_apply,
      h0, h1, h21, h23]

/-- `fourLinkCycleMatrix` is row-substochastic and has no recurrent class. -/
theorem isRowSubstochastic_and_hasNoRecurrentClass_fourLinkCycleMatrix :
    fourLinkCycleMatrix.IsRowSubstochastic ∧ HasNoRecurrentClass fourLinkCycleMatrix := by
  rw [fourLinkCycleMatrix_def]
  exact ⟨isRowSubstochastic_rlTransitionMatrix fourLinkCycleNet fourLinkCycleUtility one_ne_zero
      fourLinkCycleValue (satisfiesRLBellman_iff.mp satisfiesRLBellman_fourLinkCycleValue).1,
    hasNoRecurrentClass_rlTransitionMatrix fourLinkCycleNet fourLinkCycleUtility 1
      fourLinkCycleValue fourLinkCycleNet_reaches_dest⟩

private def fourLinkCycleInv : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun k a : Fin 4 ↦
    if (k = 0 ∧ (a = 1 ∨ a = 2)) ∨ (k = 1 ∧ (a = 1 ∨ a = 2)) ∨ (k = 2 ∧ a = 2) then 2
    else if (k = 0 ∧ (a = 0 ∨ a = 3)) ∨ (k = 1 ∧ a = 3) ∨ (k = 2 ∧ (a = 1 ∨ a = 3)) ∨
        (k = 3 ∧ a = 3) then 1
    else 0

private theorem inv_one_sub_fourLinkCycleMatrix :
    (1 - fourLinkCycleMatrix)⁻¹ = fourLinkCycleInv := by
  refine Matrix.inv_eq_right_inv ?_; rw [fourLinkCycleMatrix_eq]
  ext k a; fin_cases k <;> fin_cases a <;>
    simp [fourLinkCycleInv, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  all_goals norm_num

/-- Concrete 4-link cyclic RL network counterexample showing that for the distinct unconnected pair
$(u_0, v_0) = (0, 2)$ on `fourLinkCycleNet` (with negative utilities and an exact RL Bellman
solution), `reachingProb fourLinkCycleMatrix 0 2 = 1` whereas the unnormalized DC solution entry
is `dcSolutionMatrix fourLinkCycleMatrix (fun _ : Fin 1 ↦ 0) (some 2) 0 = 2 ≠ 1`, while the
normalized ratio equals `1`. -/
theorem dc_cyclic_counterexample_fin4 :
    (0 : Fin 4) ≠ 2 ∧
      fourLinkCycleNet.IsUnconnectedPair (0, 2) ∧
      fourLinkCycleNet.HasNegativeUtilities fourLinkCycleUtility ∧
      SatisfiesRLBellman fourLinkCycleNet fourLinkCycleUtility 1 fourLinkCycleValue ∧
      fourLinkCycleMatrix.IsRowSubstochastic ∧
      HasNoRecurrentClass fourLinkCycleMatrix ∧
      reachingProb fourLinkCycleMatrix 0 2 = 1 ∧
      dcSolutionMatrix fourLinkCycleMatrix (fun _ : Fin 1 ↦ 0) (some 2) 0 = 2 ∧
      dcSolutionMatrix fourLinkCycleMatrix (fun _ : Fin 1 ↦ 0) (some 2) 0 ≠
        reachingProb fourLinkCycleMatrix 0 2 ∧
      dcSolutionMatrix fourLinkCycleMatrix (fun _ : Fin 1 ↦ 0) (some 2) 0 /
          (1 - dcMatrix fourLinkCycleMatrix)⁻¹ (some 2) (some 2) =
        reachingProb fourLinkCycleMatrix 0 2 := by
  have hsub := isRowSubstochastic_and_hasNoRecurrentClass_fourLinkCycleMatrix
  have hUP := isUnit_one_sub_of_hasNoRecurrentClass hsub.1 hsub.2
  have hunconn : fourLinkCycleNet.IsUnconnectedPair (0, 2) := by
    simp [RouteNetwork.isUnconnectedPair_iff, fourLinkCycleNet_outgoing]
  have hdc : dcSolutionMatrix fourLinkCycleMatrix (fun _ : Fin 1 ↦ 0) (some 2) 0 = 2 := by
    rw [dcSolutionMatrix_some_apply hUP, inv_one_sub_fourLinkCycleMatrix]; rfl
  have hdiag : (1 - dcMatrix fourLinkCycleMatrix)⁻¹ (some 2) (some 2) = 2 := by
    rw [inv_one_sub_dcMatrix_some_some hUP, inv_one_sub_fourLinkCycleMatrix]; rfl
  have hdiv := reachingProb_eq_dcSolutionMatrix_div hsub.1 hsub.2
    (fun _ : Fin 1 ↦ (0 : Fin 4)) (fun _ : Fin 1 ↦ (2 : Fin 4)) 0
  have hreach : reachingProb fourLinkCycleMatrix 0 2 = 1 := by
    rw [hdiv, hdc, hdiag, div_self two_ne_zero]
  refine ⟨by decide, hunconn, fourLinkCycleUtility_hasNegativeUtilities,
    satisfiesRLBellman_fourLinkCycleValue, hsub.1, hsub.2, hreach, hdc, ?_, hdiv.symm⟩
  rw [hdc, hreach]; norm_num

/-! ### 2. DC Jacobian System, Calculus Derivatives, LU Solver, and Link Probabilities -/

/-- The Decomposition-Composition Jacobian matrix
$\frac{\partial \boldsymbol{\Pi}}{\partial \theta_t} =
(\widetilde{\mathbf{I}} - \mathbf{Q}^0)^{-1} \frac{\partial \mathbf{Q}^0}{\partial \theta_t}
(\widetilde{\mathbf{I}} - \mathbf{Q}^0)^{-1} \mathbf{H}$. -/
noncomputable def dcJacobianMatrix [Fintype L] [DecidableEq L] {J : ℕ}
    (Q0 dQ0 : Matrix (Option L) (Option L) ℝ) (H : Matrix (Option L) (Fin J) ℝ) :
    Matrix (Option L) (Fin J) ℝ := (1 - Q0)⁻¹ * dQ0 * (1 - Q0)⁻¹ * H

/-- Definitional expansion of `dcJacobianMatrix`. -/
theorem dcJacobianMatrix_def [Fintype L] [DecidableEq L] {J : ℕ}
    (Q0 dQ0 : Matrix (Option L) (Option L) ℝ) (H : Matrix (Option L) (Fin J) ℝ) :
    dcJacobianMatrix Q0 dQ0 H = (1 - Q0)⁻¹ * dQ0 * (1 - Q0)⁻¹ * H := by rfl

/-- When $\widetilde{\mathbf{I}} - \mathbf{Q}^0$ is invertible and
$\boldsymbol{\Pi} = (\widetilde{\mathbf{I}} - \mathbf{Q}^0)^{-1}\mathbf{H}$, a matrix
$\partial\boldsymbol{\Pi}$ satisfies
$(\widetilde{\mathbf{I}} - \mathbf{Q}^0)\,\partial\boldsymbol{\Pi} =
(\partial\mathbf{Q}^0)\boldsymbol{\Pi}$ iff
$\partial\boldsymbol{\Pi} =
\mathrm{dcJacobianMatrix}\ \mathbf{Q}^0\ (\partial\mathbf{Q}^0)\ \mathbf{H} =
(\widetilde{\mathbf{I}} - \mathbf{Q}^0)^{-1}(\partial\mathbf{Q}^0)\boldsymbol{\Pi}$. -/
theorem dcJacobian_eq_and_unique [Fintype L] [DecidableEq L] {J : ℕ}
    {Q0 dQ0 : Matrix (Option L) (Option L) ℝ} {H dPi : Matrix (Option L) (Fin J) ℝ}
    (hU : IsUnit (1 - Q0)) :
    let Pi_mat := (1 - Q0)⁻¹ * H
    (1 - Q0) * dPi = dQ0 * Pi_mat ↔
      dPi = dcJacobianMatrix Q0 dQ0 H ∧ dPi = (1 - Q0)⁻¹ * dQ0 * Pi_mat := by
  intro Pi_mat
  have h_assoc : dcJacobianMatrix Q0 dQ0 H = (1 - Q0)⁻¹ * dQ0 * Pi_mat := by
    simp only [dcJacobianMatrix_def, Pi_mat, Matrix.mul_assoc]
  constructor
  · intro h_eq
    have hdPi : dPi = (1 - Q0)⁻¹ * dQ0 * Pi_mat := by
      calc dPi = (1 - Q0)⁻¹ * ((1 - Q0) * dPi) := by
            rw [← Matrix.mul_assoc, inv_mul_of_isUnit hU, Matrix.one_mul]
        _ = (1 - Q0)⁻¹ * dQ0 * Pi_mat := by rw [h_eq, Matrix.mul_assoc]
    exact ⟨by rwa [h_assoc], hdPi⟩
  · rintro ⟨_, hdPi⟩
    rw [hdPi, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Q0),
      mul_inv_of_isUnit hU, Matrix.one_mul]

private theorem hasDerivAt_dcMatrix {P : ℝ → Matrix L L ℝ} {dP : Matrix L L ℝ} {θ : ℝ}
    (hP : ∀ i j, HasDerivAt (fun t ↦ P t i j) (dP i j) θ) (s₁ s₂ : Option L) :
    HasDerivAt (fun t ↦ dcMatrix (P t) s₁ s₂) (dcMatrix dP s₁ s₂) θ := by
  cases s₁ with
  | none => simpa using hasDerivAt_const θ 0
  | some x =>
    cases s₂ with
    | none => simpa using hasDerivAt_const θ 0
    | some y => simpa using hP y x

private theorem hasDerivAt_absorbedTransitionMatrix [DecidableEq L]
    {P : ℝ → Matrix L L ℝ} {dP : Matrix L L ℝ} {θ : ℝ}
    (hP : ∀ i k, HasDerivAt (fun t ↦ P t i k) (dP i k) θ) (a i k : L) :
    HasDerivAt (fun t ↦ absorbedTransitionMatrix (P t) a i k)
      (absorbedTransitionMatrix dP a i k) θ := by
  by_cases hi : i = a
  · simp only [absorbedTransitionMatrix_apply, hi, ↓reduceIte]
    exact hasDerivAt_const θ 0
  · simp only [absorbedTransitionMatrix_apply, hi, ↓reduceIte]
    exact hP i k

private theorem eventually_isUnit_one_sub [Fintype L] [DecidableEq L]
    {Q : ℝ → Matrix L L ℝ} {dQ : Matrix L L ℝ} {θ : ℝ}
    (hQ : ∀ i j, HasDerivAt (fun t ↦ Q t i j) (dQ i j) θ) (hU : IsUnit (1 - Q θ)) :
    ∀ᶠ t in nhds θ, IsUnit (1 - Q t) := by
  have hcontQ : ContinuousAt Q θ :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ (hQ i j).continuousAt
  have hcont_det : ContinuousAt (fun t ↦ (1 - Q t).det) θ :=
    (Continuous.matrix_det (continuous_id : Continuous (id : Matrix L L ℝ → _))).continuousAt.comp
      (continuousAt_const.sub hcontQ)
  have hdet_ne : (1 - Q θ).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (1 - Q θ)).mp hU)
  exact (hcont_det.eventually_ne hdet_ne).mono fun t ht ↦
    (Matrix.isUnit_iff_isUnit_det (1 - Q t)).mpr (isUnit_iff_ne_zero.mpr ht)

/-- **Entrywise calculus derivative of `dcSolutionMatrix`**: if `P` is entrywise differentiable at
`θ` with derivative `dP` and `1 - P θ` is invertible, then for every `s : Option L` and
`j : Fin J`, `t ↦ dcSolutionMatrix (P t) u s j` is differentiable at `θ` with derivative
`dcJacobianMatrix (dcMatrix (P θ)) (dcMatrix dP) (dcSourceMatrix u) s j`. -/
theorem hasDerivAt_dcSolutionMatrix_apply [Fintype L] [DecidableEq L] {J : ℕ}
    {P : ℝ → Matrix L L ℝ} {dP : Matrix L L ℝ} {θ : ℝ}
    (hP : ∀ i k, HasDerivAt (fun t ↦ P t i k) (dP i k) θ)
    (hU : IsUnit (1 - P θ)) (u : Fin J → L) (s : Option L) (j : Fin J) :
    HasDerivAt (fun t ↦ dcSolutionMatrix (P t) u s j)
      (dcJacobianMatrix (dcMatrix (P θ)) (dcMatrix dP) (dcSourceMatrix u) s j) θ := by
  have hUQ : IsUnit (1 - dcMatrix (P θ)) := (isUnit_one_sub_dcMatrix_iff (P θ)).mpr hU
  have hterm (k : Option L) :
      HasDerivAt (fun t ↦ (1 - dcMatrix (P t))⁻¹ s k * dcSourceMatrix u k j)
        (((1 - dcMatrix (P θ))⁻¹ * dcMatrix dP * (1 - dcMatrix (P θ))⁻¹) s k *
          dcSourceMatrix u k j) θ :=
    (hasDerivAt_inv_one_sub_apply (hasDerivAt_dcMatrix hP) hUQ s k).mul_const
      (dcSourceMatrix u k j)
  have hsum :
      HasDerivAt (fun t ↦ ∑ k : Option L, (1 - dcMatrix (P t))⁻¹ s k * dcSourceMatrix u k j)
        (∑ k : Option L,
          ((1 - dcMatrix (P θ))⁻¹ * dcMatrix dP * (1 - dcMatrix (P θ))⁻¹) s k *
            dcSourceMatrix u k j) θ :=
    HasDerivAt.fun_sum fun k _ ↦ hterm k
  have hfun :
      (fun t ↦ ∑ k : Option L, (1 - dcMatrix (P t))⁻¹ s k * dcSourceMatrix u k j) =
        fun t ↦ dcSolutionMatrix (P t) u s j := by
    ext t
    rw [dcSolutionMatrix_def, Matrix.mul_apply]
  have hd :
      (∑ k : Option L,
          ((1 - dcMatrix (P θ))⁻¹ * dcMatrix dP * (1 - dcMatrix (P θ))⁻¹) s k *
            dcSourceMatrix u k j) =
        dcJacobianMatrix (dcMatrix (P θ)) (dcMatrix dP) (dcSourceMatrix u) s j := by
    rw [dcJacobianMatrix_def, Matrix.mul_apply]
  rwa [hfun, hd] at hsum

/-- **Normalized hitting-probability derivative via the DC linear system**: when `P` is entrywise
differentiable at `θ` with derivative `dP`, and both `1 - P θ` and
`1 - absorbedTransitionMatrix (P θ) (w j)` are invertible, differentiating the normalized ratio
`dcSolutionMatrix (P t) u (some (w j)) j / (1 - dcMatrix (P t))⁻¹ (some (w j)) (some (w j))`
yields the exact derivative of `t ↦ reachingProb (P t) (u j) (w j)` at `θ`. -/
theorem hasDerivAt_reachingProb_via_dc [Fintype L] [DecidableEq L] {J : ℕ}
    {P : ℝ → Matrix L L ℝ} {dP : Matrix L L ℝ} {θ : ℝ}
    (hP : ∀ i k, HasDerivAt (fun t ↦ P t i k) (dP i k) θ)
    (hUP : IsUnit (1 - P θ))
    (u w : Fin J → L) (j : Fin J)
    (hUQ : IsUnit (1 - absorbedTransitionMatrix (P θ) (w j))) :
    let M := (1 - dcMatrix (P θ))⁻¹
    let dM := M * dcMatrix dP * M
    let Pi_mat := dcSolutionMatrix (P θ) u
    let dPi := dcJacobianMatrix (dcMatrix (P θ)) (dcMatrix dP) (dcSourceMatrix u)
    let a := some (w j)
    HasDerivAt (fun t ↦ reachingProb (P t) (u j) (w j))
      ((dPi a j * M a a - Pi_mat a j * dM a a) / (M a a) ^ 2) θ := by
  intro M dM Pi_mat dPi a
  have hUQ_dc : IsUnit (1 - dcMatrix (P θ)) := (isUnit_one_sub_dcMatrix_iff (P θ)).mpr hUP
  have hnum :
      HasDerivAt (fun t ↦ dcSolutionMatrix (P t) u a j) (dPi a j) θ :=
    hasDerivAt_dcSolutionMatrix_apply hP hUP u a j
  have hden :
      HasDerivAt (fun t ↦ (1 - dcMatrix (P t))⁻¹ a a) (dM a a) θ :=
    hasDerivAt_inv_one_sub_apply (hasDerivAt_dcMatrix hP) hUQ_dc a a
  have hden_ne : M a a ≠ 0 := by
    dsimp [M, a]
    rw [inv_one_sub_dcMatrix_some_some hUP]
    exact inv_one_sub_self_ne_zero hUP hUQ
  have hev1 : ∀ᶠ t in nhds θ, IsUnit (1 - P t) :=
    eventually_isUnit_one_sub hP hUP
  have hev2 : ∀ᶠ t in nhds θ, IsUnit (1 - absorbedTransitionMatrix (P t) (w j)) :=
    eventually_isUnit_one_sub (hasDerivAt_absorbedTransitionMatrix hP (w j)) hUQ
  have hev :
      (fun t ↦ reachingProb (P t) (u j) (w j)) =ᶠ[nhds θ]
        fun t ↦ dcSolutionMatrix (P t) u a j / (1 - dcMatrix (P t))⁻¹ a a := by
    filter_upwards [hev1, hev2] with t htP htQ
    dsimp only [a]
    rw [reachingProb_eq_inv_div_inv_self htP htQ (u j),
      dcSolutionMatrix_some_apply htP u (w j) j,
      inv_one_sub_dcMatrix_some_some htP (w j) (w j)]
  exact (hnum.div hden hden_ne).congr_of_eventuallyEq hev

/-- **Parameter derivative of the Recursive Logit (RL) link choice probability**: for
differentiable link utility $v_{ka}(\theta)$ and value functions $V_a(\theta), V_k(\theta)$ with
constant scale $\mu$, the derivative of
$P_{ka}(\theta) = \exp((v_{ka}(\theta) + V_a(\theta) - V_k(\theta)) / \mu)$ is
$\frac{P_{ka}(\theta)}{\mu}(\partial_\theta v_{ka} + \partial_\theta V_a -
\partial_\theta V_k)$. -/
theorem hasDerivAt_rlLinkProb {v_ka V_a V_k : ℝ → ℝ} {dv dVa dVk μ θ : ℝ}
    (hv : HasDerivAt v_ka dv θ) (hVa : HasDerivAt V_a dVa θ) (hVk : HasDerivAt V_k dVk θ) :
    let P_ka := fun t : ℝ ↦ Real.exp ((v_ka t + V_a t - V_k t) / μ)
    HasDerivAt P_ka ((P_ka θ / μ) * (dv + dVa - dVk)) θ := by
  intro P_ka
  have hinner :
      HasDerivAt (fun t : ℝ ↦ (v_ka t + V_a t - V_k t) / μ) ((dv + dVa - dVk) / μ) θ :=
    ((hv.add hVa).sub hVk).div_const μ
  refine (Real.hasDerivAt_exp _).comp θ hinner |>.congr_deriv ?_
  dsimp [P_ka]; ring

/-- Network version of `hasDerivAt_rlLinkProb` for any connected outgoing link $a \in A(k)$. -/
theorem hasDerivAt_rlLinkProb_of_mem [DecidableEq L] (net : RouteNetwork L)
    {v : ℝ → L → L → ℝ} {V : ℝ → L → ℝ} {dv dVa dVk μ θ : ℝ} {k a : L}
    (ha : a ∈ net.outgoing k) (hv : HasDerivAt (fun t ↦ v t k a) dv θ)
    (hVa : HasDerivAt (fun t ↦ V t a) dVa θ) (hVk : HasDerivAt (fun t ↦ V t k) dVk θ) :
    HasDerivAt (fun t ↦ rlLinkProb net (v t) μ (V t) k a)
      ((rlLinkProb net (v θ) μ (V θ) k a / μ) * (dv + dVa - dVk)) θ := by
  simpa only [rlLinkProb_def, ha, ↓reduceIte] using hasDerivAt_rlLinkProb hv hVa hVk

/-- **Parameter derivative of the Nested Recursive Logit (NRL) link choice probability**: for
differentiable $v_{ka}(\theta), V_a(\theta), V_k(\theta)$ and $\mu_k(\theta) \neq 0$, the
derivative of
$P_{ka}(\theta) = \exp((v_{ka}(\theta) + V_a(\theta) - V_k(\theta)) / \mu_k(\theta))$ is
$P_{ka}(\theta)\left(\frac{1}{\mu_k}(\partial_\theta v_{ka} + \partial_\theta V_a -
\partial_\theta V_k) - \frac{1}{\mu_k^2}\partial_\theta \mu_k\,(v_{ka} + V_a - V_k)\right)$. -/
theorem hasDerivAt_nrlLinkProb {v_ka V_a V_k μ_k : ℝ → ℝ} {dv dVa dVk dμ θ : ℝ}
    (hv : HasDerivAt v_ka dv θ) (hVa : HasDerivAt V_a dVa θ) (hVk : HasDerivAt V_k dVk θ)
    (hμ_deriv : HasDerivAt μ_k dμ θ) (hμ_ne : μ_k θ ≠ 0) :
    let P_ka := fun t : ℝ ↦ Real.exp ((v_ka t + V_a t - V_k t) / μ_k t)
    HasDerivAt P_ka
      (P_ka θ *
        ((1 / μ_k θ) * (dv + dVa - dVk) -
          (1 / (μ_k θ) ^ 2) * dμ * (v_ka θ + V_a θ - V_k θ))) θ := by
  intro P_ka
  have hinner :
      HasDerivAt (fun t : ℝ ↦ (v_ka t + V_a t - V_k t) / μ_k t)
        (((dv + dVa - dVk) * μ_k θ - (v_ka θ + V_a θ - V_k θ) * dμ) / (μ_k θ) ^ 2) θ :=
    ((hv.add hVa).sub hVk).div hμ_deriv hμ_ne
  refine (Real.hasDerivAt_exp _).comp θ hinner |>.congr_deriv ?_
  dsimp [P_ka]; field_simp [hμ_ne]

/-- Network version of `hasDerivAt_nrlLinkProb` for any connected outgoing link $a \in A(k)$. -/
theorem hasDerivAt_nrlLinkProb_of_mem [DecidableEq L] (net : RouteNetwork L)
    {v : ℝ → L → L → ℝ} {μ V : ℝ → L → ℝ} {dv dVa dVk dμ θ : ℝ} {k a : L}
    (ha : a ∈ net.outgoing k) (hv : HasDerivAt (fun t ↦ v t k a) dv θ)
    (hVa : HasDerivAt (fun t ↦ V t a) dVa θ) (hVk : HasDerivAt (fun t ↦ V t k) dVk θ)
    (hμ_deriv : HasDerivAt (fun t ↦ μ t k) dμ θ) (hμ_ne : μ θ k ≠ 0) :
    HasDerivAt (fun t ↦ nrlLinkProb net (v t) (μ t) (V t) k a)
      (nrlLinkProb net (v θ) (μ θ) (V θ) k a *
        ((1 / μ θ k) * (dv + dVa - dVk) -
          (1 / (μ θ k) ^ 2) * dμ * (v θ k a + V θ a - V θ k))) θ := by
  simpa only [nrlLinkProb_def, ha, ↓reduceIte] using
    hasDerivAt_nrlLinkProb hv hVa hVk hμ_deriv hμ_ne

/-- **RL parameter derivative of the DC solution matrix**: given differentiable deterministic
utilities `v` and value functions `V` at `θ` and invertible `1 - P θ` for
`P θ = rlTransitionMatrix net (v θ) μ (V θ)`, the composition of `hasDerivAt_rlLinkProb_of_mem`
and `hasDerivAt_dcSolutionMatrix_apply` gives the derivative of `dcSolutionMatrix` in terms of
`dcJacobianMatrix`. -/
theorem hasDerivAt_dcSolutionMatrix_rl [Fintype L] [DecidableEq L] {J : ℕ}
    (net : RouteNetwork L) {v : ℝ → L → L → ℝ} {V : ℝ → L → ℝ}
    {dv : L → L → ℝ} {dV : L → ℝ} {μ θ : ℝ}
    (hv : ∀ k a, HasDerivAt (fun t ↦ v t k a) (dv k a) θ)
    (hV : ∀ k, HasDerivAt (fun t ↦ V t k) (dV k) θ)
    (hU : IsUnit (1 - rlTransitionMatrix net (v θ) μ (V θ)))
    (u : Fin J → L) (s : Option L) (j : Fin J) :
    let Pθ := rlTransitionMatrix net (v θ) μ (V θ)
    let dP : Matrix L L ℝ :=
      Matrix.of fun k a ↦
        if a ∈ net.outgoing k then (Pθ k a / μ) * (dv k a + dV a - dV k) else 0
    HasDerivAt (fun t ↦ dcSolutionMatrix (rlTransitionMatrix net (v t) μ (V t)) u s j)
      (dcJacobianMatrix (dcMatrix Pθ) (dcMatrix dP) (dcSourceMatrix u) s j) θ := by
  intro Pθ dP
  have hP :
      ∀ k a, HasDerivAt (fun t ↦ rlTransitionMatrix net (v t) μ (V t) k a) (dP k a) θ := by
    intro k a
    by_cases ha : a ∈ net.outgoing k
    · have hlink := hasDerivAt_rlLinkProb_of_mem (μ := μ) net ha (hv k a) (hV a) (hV k)
      have hfun :
          (fun t ↦ rlTransitionMatrix net (v t) μ (V t) k a) =
            fun t ↦ rlLinkProb net (v t) μ (V t) k a := by
        ext t; exact rlTransitionMatrix_apply net (v t) μ (V t) k a
      have hd :
          dP k a = (rlLinkProb net (v θ) μ (V θ) k a / μ) * (dv k a + dV a - dV k) := by
        simp [dP, Pθ, ha, rlTransitionMatrix_apply]
      rwa [hfun, hd]
    · have hfun : (fun t ↦ rlTransitionMatrix net (v t) μ (V t) k a) = fun _ ↦ (0 : ℝ) := by
        ext t
        rw [rlTransitionMatrix_apply, rlLinkProb_eq_zero_of_notMem net _ _ _ ha]
      have hd : dP k a = 0 := by simp [dP, ha]
      rw [hfun, hd]
      exact hasDerivAt_const θ 0
  exact hasDerivAt_dcSolutionMatrix_apply hP hU u s j

/-- **RL parameter derivative of `dcSolutionMatrix` from the Bellman equation and reachability**:
when `μ ≠ 0`, `V θ` solves the RL Bellman equation away from `net.dest`, and every link reaches
`net.dest`, `isUnit_one_sub_rlTransitionMatrix` supplies invertibility of `1 - P θ` for
`hasDerivAt_dcSolutionMatrix_rl`. -/
theorem hasDerivAt_dcSolutionMatrix_rl_of_bellman [Fintype L] [DecidableEq L] {J : ℕ}
    (net : RouteNetwork L) {v : ℝ → L → L → ℝ} {V : ℝ → L → ℝ}
    {dv : L → L → ℝ} {dV : L → ℝ} {μ θ : ℝ} (hμ : μ ≠ 0)
    (hBell : ∀ k ≠ net.dest, V θ k = rlBellmanRHS net (v θ) μ (V θ) k)
    (hreach : ∀ s : L, Relation.ReflTransGen net.toDigraph.Adj s net.dest)
    (hv : ∀ k a, HasDerivAt (fun t ↦ v t k a) (dv k a) θ)
    (hV : ∀ k, HasDerivAt (fun t ↦ V t k) (dV k) θ)
    (u : Fin J → L) (s : Option L) (j : Fin J) :
    let Pθ := rlTransitionMatrix net (v θ) μ (V θ)
    let dP : Matrix L L ℝ :=
      Matrix.of fun k a ↦
        if a ∈ net.outgoing k then (Pθ k a / μ) * (dv k a + dV a - dV k) else 0
    HasDerivAt (fun t ↦ dcSolutionMatrix (rlTransitionMatrix net (v t) μ (V t)) u s j)
      (dcJacobianMatrix (dcMatrix Pθ) (dcMatrix dP) (dcSourceMatrix u) s j) θ :=
  hasDerivAt_dcSolutionMatrix_rl net hv hV
    (isUnit_one_sub_rlTransitionMatrix net (v θ) hμ (V θ) hBell hreach) u s j

/-- The total number $(T + 1) N^{\mathrm{dest}}$ of linear systems solved per iteration with $T$
parameters and $N^{\mathrm{dest}}$ destinations. -/
def dcLinearSystemCount (T N_dest : ℕ) : ℕ := (T + 1) * N_dest

/-- Definitional expansion of `dcLinearSystemCount`. -/
@[simp, grind =] theorem dcLinearSystemCount_def (T N_dest : ℕ) :
    dcLinearSystemCount T N_dest = (T + 1) * N_dest := by rfl

/-- `dcLinearSystemCount T N_dest` is independent of the number of incomplete link pairs $J$. -/
theorem dcLinearSystemCount_independent_of_pairs (T N_dest J₁ J₂ : ℕ) :
    (fun _ : ℕ ↦ dcLinearSystemCount T N_dest) J₁ =
      (fun _ : ℕ ↦ dcLinearSystemCount T N_dest) J₂ := by rfl

/-- **Two-stage $\mathbf{L}\mathbf{U}$ factorization solver identity**: if
$\widetilde{\mathbf{I}} - \mathbf{Q}^0 = \mathbf{L}\mathbf{U}$ with invertible factors
$\mathbf{L}$ and $\mathbf{U}$, and $\mathbf{L}\mathbf{Y} = \mathbf{H}$,
$\mathbf{U}\boldsymbol{\Pi} = \mathbf{Y}$, then $\widetilde{\mathbf{I}} - \mathbf{Q}^0$ is
invertible and $\boldsymbol{\Pi} = (\widetilde{\mathbf{I}} - \mathbf{Q}^0)^{-1}\mathbf{H}$. -/
theorem luSolve_eq_inv_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {Q0 L_mat U_mat : Matrix ι ι ℝ} {H Y Pi_mat : Matrix ι κ ℝ}
    (hLU : 1 - Q0 = L_mat * U_mat) (hL : IsUnit L_mat) (hU : IsUnit U_mat)
    (hLY : L_mat * Y = H) (hUPi : U_mat * Pi_mat = Y) :
    IsUnit (1 - Q0) ∧ Pi_mat = (1 - Q0)⁻¹ * H := by
  have hUnit : IsUnit (1 - Q0) := hLU ▸ hL.mul hU
  refine ⟨hUnit, ?_⟩
  have hsys : (1 - Q0) * Pi_mat = H := by rw [hLU, Matrix.mul_assoc, hUPi, hLY]
  calc Pi_mat = (1 - Q0)⁻¹ * ((1 - Q0) * Pi_mat) := by
        rw [← Matrix.mul_assoc, inv_mul_of_isUnit hUnit, Matrix.one_mul]
    _ = (1 - Q0)⁻¹ * H := by rw [hsys]

/-- **Triangular $\mathbf{L}\mathbf{U}$ factorization solver identity**: if
$\widetilde{\mathbf{I}} - \mathbf{Q}^0 = \mathbf{L}\mathbf{U}$ where $\mathbf{L}$ is lower
triangular and $\mathbf{U}$ is upper triangular with nonzero diagonal entries, and forward/back
substitution yields $\mathbf{L}\mathbf{Y} = \mathbf{H}$ and $\mathbf{U}\boldsymbol{\Pi} =
\mathbf{Y}$, then $\mathbf{L}$, $\mathbf{U}$, and $\widetilde{\mathbf{I}} - \mathbf{Q}^0$ are
all invertible and $\boldsymbol{\Pi} = (\widetilde{\mathbf{I}} - \mathbf{Q}^0)^{-1}\mathbf{H}$. -/
theorem luSolve_of_isLowerTriangular_isUpperTriangular {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {Q0 L_mat U_mat : Matrix ι ι ℝ} {H Y Pi_mat : Matrix ι κ ℝ}
    (hLU : 1 - Q0 = L_mat * U_mat)
    (hLtri : L_mat.IsLowerTriangular) (hUtri : U_mat.IsUpperTriangular)
    (hLdiag : ∀ i, L_mat i i ≠ 0) (hUdiag : ∀ i, U_mat i i ≠ 0)
    (hLY : L_mat * Y = H) (hUPi : U_mat * Pi_mat = Y) :
    IsUnit L_mat ∧ IsUnit U_mat ∧ IsUnit (1 - Q0) ∧ Pi_mat = (1 - Q0)⁻¹ * H := by
  have hLdet : L_mat.det ≠ 0 := hLtri.det_ne_zero_iff.mpr hLdiag
  have hUdet : U_mat.det ≠ 0 := hUtri.det_ne_zero_iff.mpr hUdiag
  have hLunit : IsUnit L_mat :=
    (Matrix.isUnit_iff_isUnit_det L_mat).mpr (isUnit_iff_ne_zero.mpr hLdet)
  have hUunit : IsUnit U_mat :=
    (Matrix.isUnit_iff_isUnit_det U_mat).mpr (isUnit_iff_ne_zero.mpr hUdet)
  have hsol := luSolve_eq_inv_mul hLU hLunit hUunit hLY hUPi
  exact ⟨hLunit, hUunit, hsol.1, hsol.2⟩

/-! ### 3. Four-Link Diamond Route Choice Network Benchmark (`Fin 4`) -/

/-- The 4-link diamond route choice network on `Fin 4` (`0 → {1, 2} → 3 = dest`). -/
def diamondNetwork : RouteNetwork (Fin 4) where
  outgoing k := if k = 0 then {1, 2} else if k = 1 then {3} else if k = 2 then {3} else ∅
  dest := 3
  outgoing_dest := by decide

/-- Outgoing link neighborhoods of `diamondNetwork`. -/
theorem diamondNetwork_outgoing (k : Fin 4) :
    diamondNetwork.outgoing k =
      if k = 0 then {1, 2} else if k = 1 then {3} else if k = 2 then {3} else ∅ := by rfl

/-- The destination link of `diamondNetwork` is `3`. -/
@[simp, grind =] theorem diamondNetwork_dest : diamondNetwork.dest = 3 := by rfl

/-- Every link in `diamondNetwork` reaches `diamondNetwork.dest`. -/
theorem diamondNetwork_reaches_dest (s : Fin 4) :
    Relation.ReflTransGen diamondNetwork.toDigraph.Adj s diamondNetwork.dest := by
  fin_cases s
  · exact Relation.ReflTransGen.head (b := 1)
      (by simp [diamondNetwork_outgoing])
      (Relation.ReflTransGen.single (by simp [diamondNetwork_outgoing]))
  · exact Relation.ReflTransGen.single (by simp [diamondNetwork_outgoing])
  · exact Relation.ReflTransGen.single (by simp [diamondNetwork_outgoing])
  · exact Relation.ReflTransGen.refl

/-- Every non-destination link in `diamondNetwork` has a nonempty outgoing link set. -/
theorem diamondNetwork_hasNonemptyOutgoing : diamondNetwork.HasNonemptyOutgoing :=
  diamondNetwork.hasNonemptyOutgoing_of_reflTransGen_dest diamondNetwork_reaches_dest

/-- Strictly negative deterministic link utility $v(a \mid k) = -1 < 0$ on `diamondNetwork`. -/
def diamondUtility : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ -1

/-- Definitional expansion of `diamondUtility`. -/
theorem diamondUtility_def : diamondUtility = fun _ _ : Fin 4 ↦ (-1 : ℝ) := by rfl

/-- Pointwise evaluation of `diamondUtility`. -/
@[simp, grind =] theorem diamondUtility_apply (k a : Fin 4) : diamondUtility k a = -1 := by rfl

/-- `diamondUtility` satisfies `HasNegativeUtilities` on `diamondNetwork`. -/
theorem diamondUtility_hasNegativeUtilities :
    diamondNetwork.HasNegativeUtilities diamondUtility := by
  rw [RouteNetwork.hasNegativeUtilities_iff]
  intro k a _
  rw [diamondUtility_apply]
  norm_num

/-- Exact RL Bellman value function on `diamondNetwork` ($V(3) = 0, V(1) = V(2) = -1,
V(0) = -2 + \ln 2$). -/
noncomputable def diamondValue : Fin 4 → ℝ :=
  fun k ↦ if k = 0 then -2 + Real.log 2 else if k = 1 then -1 else if k = 2 then -1 else 0

/-- Definitional expansion of `diamondValue`. -/
theorem diamondValue_def :
    diamondValue =
      fun k : Fin 4 ↦
        if k = 0 then -2 + Real.log 2 else if k = 1 then -1 else if k = 2 then -1 else 0 := by
  rfl

/-- Pointwise evaluation of `diamondValue`. -/
@[simp, grind =] theorem diamondValue_apply (k : Fin 4) :
    diamondValue k =
      if k = 0 then -2 + Real.log 2 else if k = 1 then -1 else if k = 2 then -1 else 0 := by rfl

/-- `diamondValue` satisfies `SatisfiesRLBellman` on `diamondNetwork` with scale $\mu = 1$. -/
theorem satisfiesRLBellman_diamondValue :
    SatisfiesRLBellman diamondNetwork diamondUtility 1 diamondValue := by
  rw [satisfiesRLBellman_iff]
  refine ⟨fun k hk ↦ ?_, by simp⟩
  fin_cases k
  · change diamondValue 0 = rlBellmanRHS diamondNetwork diamondUtility 1 diamondValue 0
    simp only [diamondValue_apply, rlBellmanRHS_def, Finset.logSumExp_def,
      diamondNetwork_outgoing, diamondUtility_apply, one_mul, div_one, ↓reduceIte]
    rw [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]; dsimp
    rw [show (-1 : ℝ) + -1 = -2 by norm_num,
      show Real.exp (-2) + Real.exp (-2) = Real.exp (-2 + Real.log 2) by
        rw [Real.exp_add, Real.exp_log zero_lt_two]; ring,
      Real.log_exp]
  · simp [diamondValue_apply, rlBellmanRHS_def, diamondNetwork_outgoing, diamondUtility_apply]
  · simp [diamondValue_apply, rlBellmanRHS_def, diamondNetwork_outgoing, diamondUtility_apply]
  · exact (hk rfl).elim

/-- On `diamondNetwork`, $\mathbf{Z} = \mathrm{rlExpValue}\ 1\ V$ satisfies
$\mathbf{Z} = \mathbf{M}\mathbf{Z} + \mathbf{b}$. -/
theorem diamondExpValue_eq_mulVec_add :
    rlExpValue 1 diamondValue =
      rlUtilityMatrix diamondNetwork diamondUtility 1 *ᵥ rlExpValue 1 diamondValue +
        rlTerminalVec diamondNetwork :=
  (rlExpValue_eq_mulVec_add_iff_satisfiesRLBellman diamondNetwork diamondUtility one_ne_zero
    diamondValue diamondNetwork_hasNonemptyOutgoing).mpr satisfiesRLBellman_diamondValue

/-- The RL transition matrix on `diamondNetwork`
($P_{0,1} = P_{0,2} = 1/2, P_{1,3} = P_{2,3} = 1$). -/
noncomputable def diamondTransitionMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  rlTransitionMatrix diamondNetwork diamondUtility 1 diamondValue

/-- Definitional expansion of `diamondTransitionMatrix`. -/
theorem diamondTransitionMatrix_def :
    diamondTransitionMatrix =
      rlTransitionMatrix diamondNetwork diamondUtility 1 diamondValue := by rfl

/-- Explicit entrywise characterization of `diamondTransitionMatrix`. -/
theorem diamondTransitionMatrix_eq :
    diamondTransitionMatrix =
      Matrix.of fun k a : Fin 4 ↦
        if k = 0 ∧ (a = 1 ∨ a = 2) then (1 / 2 : ℝ)
        else if (k = 1 ∨ k = 2) ∧ a = 3 then 1
        else 0 := by
  have h0 : Real.exp (-1 + -1 - (-2 + Real.log 2)) = 2⁻¹ := by
    rw [show (-1 : ℝ) + -1 - (-2 + Real.log 2) = -Real.log 2 by ring,
      ← Real.log_inv, Real.exp_log (by positivity)]
  ext k a; fin_cases k <;> fin_cases a <;>
    simp [diamondTransitionMatrix_def, rlTransitionMatrix_apply, rlLinkProb_def,
      diamondNetwork_outgoing, diamondUtility_apply, diamondValue_apply, h0]

/-- `diamondTransitionMatrix` is row-substochastic and has no recurrent class. -/
theorem isRowSubstochastic_and_hasNoRecurrentClass_diamondTransitionMatrix :
    diamondTransitionMatrix.IsRowSubstochastic ∧ HasNoRecurrentClass diamondTransitionMatrix := by
  rw [diamondTransitionMatrix_def]
  exact ⟨isRowSubstochastic_rlTransitionMatrix diamondNetwork diamondUtility one_ne_zero
      diamondValue (satisfiesRLBellman_iff.mp satisfiesRLBellman_diamondValue).1,
    hasNoRecurrentClass_rlTransitionMatrix diamondNetwork diamondUtility 1 diamondValue
      diamondNetwork_reaches_dest⟩

/-- Both `1 - absorbedTransitionMatrix diamondTransitionMatrix 3` and
`1 - dcMatrix diamondTransitionMatrix` are invertible. -/
theorem isUnit_diamond_systems :
    IsUnit (1 - absorbedTransitionMatrix diamondTransitionMatrix 3) ∧
      IsUnit (1 - dcMatrix diamondTransitionMatrix) := by
  have hsub := isRowSubstochastic_and_hasNoRecurrentClass_diamondTransitionMatrix
  exact ⟨isUnit_one_sub_absorbedTransitionMatrix_of_hasNoRecurrentClass hsub.1 hsub.2 3,
    isUnit_one_sub_dcMatrix hsub.1 hsub.2⟩

private theorem inv_one_sub_diamondTransitionMatrix :
    (1 - diamondTransitionMatrix)⁻¹ =
      1 + diamondTransitionMatrix + diamondTransitionMatrix ^ 2 := by
  refine inv_one_sub_of_pow_three_eq_zero ?_
  rw [diamondTransitionMatrix_eq]
  ext k a; fin_cases k <;> fin_cases a <;>
    simp [pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_four]

/-- On `diamondNetwork`, the origin-destination pair `(0, 3)` is unconnected, and the direct
reaching probability `reachingProb diamondTransitionMatrix 0 3` and the Decomposition-Composition
solution entry `dcSolutionMatrix diamondTransitionMatrix (fun _ : Fin 1 ↦ 0) (some 3) 0` both
equal `1`. -/
theorem reachingProb_diamond_zero_three_eq_dcSolutionMatrix :
    diamondNetwork.IsUnconnectedPair (0, 3) ∧
      reachingProb diamondTransitionMatrix 0 3 = 1 ∧
      dcSolutionMatrix diamondTransitionMatrix (fun _ : Fin 1 ↦ 0) (some 3) 0 = 1 ∧
      reachingProb diamondTransitionMatrix 0 3 =
        dcSolutionMatrix diamondTransitionMatrix (fun _ : Fin 1 ↦ 0) (some 3) 0 := by
  have hsub := isRowSubstochastic_and_hasNoRecurrentClass_diamondTransitionMatrix
  have hUP : IsUnit (1 - diamondTransitionMatrix) :=
    isUnit_one_sub_of_hasNoRecurrentClass hsub.1 hsub.2
  have hunconn : diamondNetwork.IsUnconnectedPair (0, 3) := by
    simp [RouteNetwork.isUnconnectedPair_iff, diamondNetwork_outgoing]
  have h03 : (1 - diamondTransitionMatrix)⁻¹ 0 3 = 1 := by
    rw [inv_one_sub_diamondTransitionMatrix, diamondTransitionMatrix_eq]
    simp [sq, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
  have hdc : dcSolutionMatrix diamondTransitionMatrix (fun _ : Fin 1 ↦ 0) (some 3) 0 = 1 := by
    rw [dcSolutionMatrix_some_apply hUP, h03]
  have hrow3 : ∀ l : Fin 4, diamondTransitionMatrix 3 l = 0 := by
    intro l; rw [diamondTransitionMatrix_eq]; fin_cases l <;> rfl
  have heq :
      reachingProb diamondTransitionMatrix 0 3 =
        dcSolutionMatrix diamondTransitionMatrix (fun _ : Fin 1 ↦ 0) (some 3) 0 :=
    reachingProb_eq_dcSolutionMatrix_of_row_zero hsub.1 hsub.2
      (fun _ : Fin 1 ↦ (0 : Fin 4)) (fun _ : Fin 1 ↦ (3 : Fin 4)) 0 hrow3
  exact ⟨hunconn, heq.trans hdc, hdc, heq⟩

end

end Papers.arxiv_2204_12992
