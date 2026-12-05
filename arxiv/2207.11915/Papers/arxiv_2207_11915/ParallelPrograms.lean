module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentina N. Aleeva, Rifkhat Zh. Aleev,
   "Parallelism Resource of Numerical Algorithms. Version 1", arXiv:2207.11915 (v1),
   https://arxiv.org/abs/2207.11915. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2207_11915.GaussJordan
public import Papers.arxiv_2207_11915.QSystemTrial
import Mathlib.Tactic

/-!
# Designing Parallel Programs and $Q$-Effective Programming in the Broad Sense

This module formalizes Sections 5 and 6 of Valentina N. Aleeva and Rifkhat Zh. Aleev,
*"Parallelism Resource of Numerical Algorithms. Version 1"* (`arXiv:2207.11915v1`), under standard
Lean axioms:

1. **Section 5 — Designing Parallel Programs for $Q$-Effective Implementations**:
   - **Subsection 5.2.1**: Dense matrix multiplication $C = A B$ with parallel doubling array
     reduction (`doublingArrayReduce`) and its agreement with both `Matrix.mul` and the
     doubling-scheme $Q$-determinant `matMulDoublingQDet`.
   - **Subsection 5.2.2**: Multi-round $Q$-effective Gauss--Jordan execution
     (`gaussJordanActiveAtRound`), prefix uniqueness across rounds $1, \dots, m$, and unique
     surviving permutation branch solving $A \vec{x} = \vec{b}$ whenever $\det A \ne 0$
     (`gaussJordanStage2_of_det_ne_zero`).
   - **Subsection 5.2.3**: The classical Jacobi iterative method for linear systems
     $A \vec{x} = \vec{b}$, including its parameterless untruncated conditional-infinite
     $Q$-determinant `classicalJacobiQDet`, syntactic well-typedness
     (`isWellTyped_classicalJacobiQDet`), semantic evaluation agreement
     (`evalReal_classicalJacobiXExpr`, `evalBool_classicalJacobiUExpr`,
     `evalReal_classicalJacobiQDet_of_first`, `evalReal_classicalJacobiQDet_of_exists`), exact
     heights for $n = 1$ (`algHeight_classicalJacobiQDet_one`, stabilized at $5$) and $n \ge 2$
     (`algHeight_classicalJacobiQDet`), realizability (`isRealizable_classicalJacobiQDet`),
     fixed-point characterization, $\ell_\infty$ contraction under strict diagonal dominance
     (`IsStrictlyDiagDominant`), multi-step error decay, and a concrete joint non-vacuity witness
     on a non-diagonal $2 \times 2$ strictly diagonally dominant linear system
     (`classicalJacobiQDet_jacobiExample2x2_joint_nonvacuous`).
   - **Subsection 5.3**: Dynamic characteristics of $Q$-effective programs: program acceleration
     $S = T_1 / T_p$ and effectiveness $E = S / p$.
2. **Section 6 — Application of $Q$-Effective Programming in the Broad Sense**:
   Two-level minimum-height algorithm selection (`BroadSenseProblem`, `BroadSenseSelection`)
   optimizing `algHeight (P.qdet A) P.nbar P.stopIdx` across a finite family of numerical methods
   $\mathcal{M}$ and algorithm classes $\mathcal{A}(M)$ ($M \in \mathcal{M}$), establishing
   existence on nonempty finite families (`exists_broadSenseSelection`), global height optimality
   across $\bigcup_{M \in \mathcal{M}} \mathcal{A}(M)$ (`broadSenseHeightMinimization`), and a
   concrete non-degenerate instantiation (`matMulBroadSenseProblem`, `matMulBroadSenseSelection`)
   directly over `{matMulSeqQDet n k m, matMulDoublingQDet n k m}` for $k \ge 4$.

## Main declarations

- `Papers.«arxiv-2207.11915».denseMatMulEntry`, `doublingArrayReduceStep`, `doublingArrayReduce`,
  `doublingArrayReduce_eq_sum`, `denseMatMulProducts`, `doublingArrayReduce_denseMatMulProducts`,
  `evalReal_matMulDoublingEntry_eq_denseMatMulEntry`: dense matrix multiplication and parallel
  doubling array reduction correctness.
- `Papers.«arxiv-2207.11915».gaussJordanActiveAtRound`, `gaussJordanActiveAtRound_prefix_unique`,
  `gaussJordanStage2_unique_active_perm`, `gaussJordanStage2_of_det_ne_zero`: multi-round
  Gauss--Jordan branch filtering and unique surviving permutation branch when $\det A \ne 0$.
- `Papers.«arxiv-2207.11915».classicalJacobiStep`, `classicalJacobiIter`, `classicalJacobiStop`,
  `classicalJacobiStep_eq_self_iff`, `IsStrictlyDiagDominant`, `jacobiRowContraction`,
  `classicalJacobiStep_sub_abs_le`, `classicalJacobiIter_dist_fixedPoint_le`,
  `jacobiExample2x2Matrix`, `isStrictlyDiagDominant_jacobiExample2x2Matrix`,
  `classicalJacobiIter_jacobiExample2x2_error_le`, `ClassicalJacobiVar`,
  `classicalJacobiXExpr`, `classicalJacobiUExpr`, `classicalJacobiQDet`,
  `evalReal_classicalJacobiXExpr`, `evalBool_classicalJacobiUExpr`,
  `isRealExpr_classicalJacobiXExpr`, `isBoolExpr_classicalJacobiUExpr`,
  `isWellTyped_classicalJacobiQDet`, `evalReal_classicalJacobiQDet_of_first`,
  `evalReal_classicalJacobiQDet_of_exists`, `algHeight_classicalJacobiQDet`,
  `classicalJacobiXExpr_one_stabilizes`, `classicalJacobiUExpr_one_stabilizes`,
  `nestingLevel_classicalJacobiXExpr_one`, `nestingLevel_classicalJacobiUExpr_one`,
  `algHeight_classicalJacobiQDet_one`, `algHeight_classicalJacobiQDet_general`,
  `isRealizable_classicalJacobiQDet`, `classicalJacobiQDet_jacobiExample2x2_joint_nonvacuous`:
  classical Jacobi $Q$-determinant, well-typedness, end-to-end evaluation, realizability,
  $n = 1$ stabilization and $n \ge 1$ heights, contraction, and $2 \times 2$ witness.
- `Papers.«arxiv-2207.11915».programAcceleration`, `programEffectiveness`,
  `programEffectiveness_programAcceleration`, `programAcceleration_and_effectiveness_ideal`,
  `programEffectiveness_le_one_iff`: dynamic characteristics $S = T_1 / T_p$ and $E = S / p$.
- `Papers.«arxiv-2207.11915».BroadSenseProblem`, `BroadSenseSelection`,
  `BroadSenseSelection.selectedAlg`, `BroadSenseSelection.selectedAlg_mem`,
  `broadSenseHeightMinimization`, `exists_broadSenseSelection`, `matMulBroadSenseProblem`,
  `matMulBroadSenseSelection`, `matMulBroadSenseSelection_selectedAlg`,
  `matMulBroadSenseSelection_height_lt_seq`: two-stage broad-sense height minimization over
  `QDeterminantRep`s and concrete dense matrix multiplication instantiation.

## Source correspondence

- Subsection 5.2.1 (`\label{qmm}`, lines 3004–3042 of
  `AleevaAleevV1.tex`): `denseMatMulEntry`,
  `doublingArrayReduceStep`, `doublingArrayReduce`, `denseMatMulProducts`,
  `doublingArrayReduce_denseMatMulProducts`, `evalReal_matMulDoublingEntry_eq_denseMatMulEntry`.
- Subsection 5.2.2 (lines 3044–3138): `gaussJordanActiveAtRound`,
  `gaussJordanActiveAtRound_prefix_unique`, `gaussJordanStage2_unique_active_perm`,
  `gaussJordanStage2_of_det_ne_zero`.
- Subsection 5.2.3 (`\label{ss:JM}`, `\label{qj}`, lines 3140–3228): `classicalJacobiStep`,
  `classicalJacobiIter`, `classicalJacobiStop`, `classicalJacobiStep_eq_self_iff`,
  `IsStrictlyDiagDominant`, `jacobiRowContraction`, `classicalJacobiStep_sub_abs_le`,
  `classicalJacobiIter_dist_fixedPoint_le`, `jacobiExample2x2Matrix`,
  `isStrictlyDiagDominant_jacobiExample2x2Matrix`,
  `classicalJacobiIter_jacobiExample2x2_error_le`, `ClassicalJacobiVar`,
  `classicalJacobiXExpr`, `classicalJacobiUExpr`, `classicalJacobiQDet`,
  `evalReal_classicalJacobiXExpr`, `evalBool_classicalJacobiUExpr`,
  `isRealExpr_classicalJacobiXExpr`, `isBoolExpr_classicalJacobiUExpr`,
  `isWellTyped_classicalJacobiQDet`, `evalReal_classicalJacobiQDet_of_first`,
  `evalReal_classicalJacobiQDet_of_exists`, `algHeight_classicalJacobiQDet`,
  `classicalJacobiXExpr_one_stabilizes`, `classicalJacobiUExpr_one_stabilizes`,
  `algHeight_classicalJacobiQDet_one`, `algHeight_classicalJacobiQDet_general`,
  `isRealizable_classicalJacobiQDet`, `classicalJacobiQDet_jacobiExample2x2_joint_nonvacuous`.
- Subsection 5.3 (`\label{resprom}`, Figures 3–10, lines 3230–3327): `programAcceleration`,
  `programEffectiveness`, `programEffectiveness_programAcceleration`,
  `programAcceleration_and_effectiveness_ideal`, `programEffectiveness_le_one_iff`.
- Section 6 (lines 3329–3351): `BroadSenseProblem`, `BroadSenseSelection`,
  `BroadSenseSelection.selectedAlg`, `BroadSenseSelection.selectedAlg_mem`,
  `broadSenseHeightMinimization`, `exists_broadSenseSelection`, `matMulBroadSenseProblem`,
  `matMulBroadSenseSelection`, `matMulBroadSenseSelection_selectedAlg`,
  `matMulBroadSenseSelection_height_lt_seq`.
-/

@[expose] public section

namespace Papers.arxiv_2207_11915

open scoped BigOperators

/-! ### Subsection 5.2.1: Dense Matrix Multiplication with Parallel Doubling Array Reduction -/

/-- Entry $c_{ij} = \sum_{s=1}^k a_{is} b_{sj}$ of the product $C = A B$ of an $n \times k$ matrix
$A$ and a $k \times m$ matrix $B$. -/
def denseMatMulEntry {n k m : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) : ℝ :=
  ∑ s : Fin k, A i s * B s j

/-- Agreement of `denseMatMulEntry A B i j` with the $(i, j)$ entry of the matrix product
`A * B`. -/
theorem denseMatMulEntry_eq_mul_apply {n k m : ℕ}
    (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    denseMatMulEntry A B i j = (A * B) i j := rfl

/-- Agreement of `denseMatMulEntry A B i j` with `scalarProduct` of row $i$ of $A$ and column $j$
of $B$. -/
theorem denseMatMulEntry_eq_scalarProduct {n k m : ℕ}
    (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    denseMatMulEntry A B i j = scalarProduct k (A i) (fun s ↦ B s j) := rfl

/-- Single parallel reduction round of the doubling scheme on a list of real numbers, adding
adjacent pairs in parallel. -/
def doublingArrayReduceStep : List ℝ → List ℝ
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (x + y) :: doublingArrayReduceStep rest

@[simp, grind =] theorem doublingArrayReduceStep_nil : doublingArrayReduceStep [] = [] := rfl
@[simp, grind =] theorem doublingArrayReduceStep_singleton (x : ℝ) :
    doublingArrayReduceStep [x] = [x] := rfl
@[simp, grind =] theorem doublingArrayReduceStep_pair_cons (x y : ℝ) (rest : List ℝ) :
    doublingArrayReduceStep (x :: y :: rest) = (x + y) :: doublingArrayReduceStep rest := rfl

/-- Every parallel doubling reduction step preserves the sum of the array elements. -/
@[simp, grind =] theorem doublingArrayReduceStep_sum :
    ∀ arr : List ℝ, (doublingArrayReduceStep arr).sum = arr.sum
  | [] => rfl
  | [x] => rfl
  | x :: y :: rest => by
    simp only [doublingArrayReduceStep_pair_cons, List.sum_cons,
      doublingArrayReduceStep_sum rest]; ring

/-- Every parallel doubling reduction step never increases the array length. -/
theorem doublingArrayReduceStep_length_le :
    ∀ arr : List ℝ, (doublingArrayReduceStep arr).length ≤ arr.length
  | [] => le_rfl
  | [_] => le_rfl
  | _ :: _ :: rest => by
    have ih := doublingArrayReduceStep_length_le rest
    simp only [doublingArrayReduceStep_pair_cons, List.length_cons]; omega

/-- Every parallel doubling reduction step strictly decreases the array length when at least two
elements remain. -/
theorem doublingArrayReduceStep_length_lt :
    ∀ arr : List ℝ, 1 < arr.length → (doublingArrayReduceStep arr).length < arr.length
  | [], h | [_], h => by simp at h
  | _ :: _ :: rest, _ => by
    have ih := doublingArrayReduceStep_length_le rest
    simp only [doublingArrayReduceStep_pair_cons, List.length_cons]; omega

/-- Fuel-bounded multi-round parallel doubling reduction of a real array. -/
def doublingArrayReduceAux : ℕ → List ℝ → ℝ
  | _, [] => 0
  | _, [x] | 0, x :: _ => x
  | fuel + 1, x :: y :: rest =>
      doublingArrayReduceAux fuel (doublingArrayReduceStep (x :: y :: rest))

/-- Complete multi-round parallel doubling reduction of a real array to a single scalar sum. -/
def doublingArrayReduce (arr : List ℝ) : ℝ :=
  doublingArrayReduceAux arr.length arr

private theorem doublingArrayReduceAux_eq_sum :
    ∀ (fuel : ℕ) (arr : List ℝ), arr.length ≤ fuel → doublingArrayReduceAux fuel arr = arr.sum
  | _, [], _ => by simp [doublingArrayReduceAux]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [x], _ => by simp [doublingArrayReduceAux]
  | fuel + 1, x :: y :: rest, h => by
    simp only [doublingArrayReduceAux]
    have hle := doublingArrayReduceStep_length_le rest
    have hfuel : (doublingArrayReduceStep (x :: y :: rest)).length ≤ fuel := by
      simp only [doublingArrayReduceStep_pair_cons, List.length_cons] at h ⊢; omega
    rw [doublingArrayReduceAux_eq_sum fuel _ hfuel, doublingArrayReduceStep_sum]

/-- The multi-round parallel doubling reduction `doublingArrayReduce arr` equals `arr.sum`. -/
@[simp, grind =] theorem doublingArrayReduce_eq_sum (arr : List ℝ) :
    doublingArrayReduce arr = arr.sum :=
  doublingArrayReduceAux_eq_sum arr.length arr le_rfl

/-- Initial product buffer `[A i 0 * B 0 j, ..., A i (k - 1) * B (k - 1) j]` computed at nesting
level $1$ of the $Q$-effective dense matrix multiplication program for entry $(i, j)$. -/
def denseMatMulProducts {n k m : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin m) ℝ) (i : Fin n) (j : Fin m) : List ℝ :=
  (List.finRange k).map fun s ↦ A i s * B s j

/-- Correctness of the parallel doubling reduction loop in the $Q$-effective dense matrix
multiplication program: reducing `denseMatMulProducts A B i j` via `doublingArrayReduce` yields
the exact matrix product entry $c_{ij} = \sum_{s=1}^k a_{is} b_{sj}$. -/
theorem doublingArrayReduce_denseMatMulProducts {n k m : ℕ}
    (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    doublingArrayReduce (denseMatMulProducts A B i j) = denseMatMulEntry A B i j := by
  rw [doublingArrayReduce_eq_sum, denseMatMulProducts, denseMatMulEntry, ← Fin.sum_univ_def]

/-- Semantic equivalence between Stage 1 ($Q$-determinant expression evaluation of
`matMulEntryProducts`) and Stage 3 (`doublingArrayReduce` on `denseMatMulProducts`). -/
theorem evalReal_matMulDoublingEntry_eq_denseMatMulEntry {n k m : ℕ}
    (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    evalReal (matMulInterp A B)
      (doublingChain .add (.const 0) (matMulEntryProducts n k m i j)) =
      some (denseMatMulEntry A B i j) :=
  evalReal_matMulDoublingEntry A B i j

/-! ### Subsection 5.2.2: Multi-Round Gauss--Jordan Execution and Unique Surviving Branch -/

/-- Predicate asserting that a candidate pivot sequence `jSeq` remains active after the first $m$
rounds of the $Q$-effective Gauss--Jordan execution: for each step $l < m$, $j_l$ is the first
nonzero entry in row $l$ of the intermediate augmented matrix $\bar{A}^{j_1 \dots j_{l-1}}$. -/
def gaussJordanActiveAtRound {n : ℕ} (M : AugMatrix n) (m : ℕ) (jSeq : Fin n → Fin n) : Prop :=
  ∀ l : Fin n, l.1 < m →
    isFirstNonzeroInRow
      (fun j : Fin n ↦
        gaussJordanStepsAux M jSeq l.1 (Nat.le_of_lt l.2) l (Fin.castSucc j))
      (jSeq l)

@[simp] theorem gaussJordanActiveAtRound_zero {n : ℕ}
    (M : AugMatrix n) (jSeq : Fin n → Fin n) : gaussJordanActiveAtRound M 0 jSeq :=
  fun l hl ↦ absurd hl (Nat.not_lt_zero l.1)

/-- At round $m = n$, `gaussJordanActiveAtRound M n jSeq` coincides with the full logical branch
condition `gaussJordanBranchCondition M jSeq`. -/
theorem gaussJordanActiveAtRound_full_iff {n : ℕ} (M : AugMatrix n) (jSeq : Fin n → Fin n) :
    gaussJordanActiveAtRound M n jSeq ↔ gaussJordanBranchCondition M jSeq :=
  ⟨fun h l ↦ h l l.2, fun h l _ ↦ h l⟩

/-- Prefix uniqueness across rounds $1, \dots, m$ of the $Q$-effective Gauss--Jordan execution:
any two branches `jSeq₁` and `jSeq₂` that remain active through round $m$ agree on all leading
column indices $r_1, \dots, r_m$ ($l < m$) and have identical intermediate augmented matrices
$\bar{A}^{r_1 \dots r_m}$. -/
theorem gaussJordanActiveAtRound_prefix_unique {n : ℕ} (M : AugMatrix n)
    {m : ℕ} (hm : m ≤ n) {jSeq₁ jSeq₂ : Fin n → Fin n}
    (h1 : gaussJordanActiveAtRound M m jSeq₁) (h2 : gaussJordanActiveAtRound M m jSeq₂) :
    (∀ l : Fin n, l.1 < m → jSeq₁ l = jSeq₂ l) ∧
      gaussJordanStepsAux M jSeq₁ m hm = gaussJordanStepsAux M jSeq₂ m hm := by
  have hPrefix : ∀ (k : ℕ), k < m → ∀ (hk : k < n), jSeq₁ ⟨k, hk⟩ = jSeq₂ ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkm hkn
      let l : Fin n := ⟨k, hkn⟩
      have hMatEq :
          gaussJordanStepsAux M jSeq₁ l.1 (Nat.le_of_lt l.2) =
            gaussJordanStepsAux M jSeq₂ l.1 (Nat.le_of_lt l.2) :=
        gaussJordanStepsAux_congr M jSeq₁ jSeq₂ k (Nat.le_of_lt hkn)
          (fun r hr ↦ ih r.1 hr (Nat.lt_trans hr hkm) r.2)
      have hl1 := h1 l hkm; have hl2 := h2 l hkm
      rw [← hMatEq] at hl2
      exact isFirstNonzeroInRow_unique _ hl1 hl2
  have hAgree : ∀ l : Fin n, l.1 < m → jSeq₁ l = jSeq₂ l := fun l hlm ↦ hPrefix l.1 hlm l.2
  exact ⟨hAgree, gaussJordanStepsAux_congr M jSeq₁ jSeq₂ m hm hAgree⟩

/-- Round-by-round Gauss--Jordan correctness and branch uniqueness: if a permutation
$\sigma \in \mathrm{Equiv.Perm}(\mathrm{Fin}\ n)$ remains active through all $n$ rounds, then
every other permutation $\tau \ne \sigma$ fails the branch condition (terminating early), and
`gaussJordanSolution A b σ` solves the linear system $A \vec{x} = \vec{b}$. -/
theorem gaussJordanStage2_unique_active_perm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (hActive : gaussJordanActiveAtRound (augMatrixOfSystem A b) n σ) :
    (∀ τ : Equiv.Perm (Fin n),
      gaussJordanActiveAtRound (augMatrixOfSystem A b) n τ → τ = σ) ∧
      Matrix.mulVec A (gaussJordanSolution A b σ) = b := by
  have hBranch : gaussJordanBranchCondition (augMatrixOfSystem A b) σ :=
    (gaussJordanActiveAtRound_full_iff (augMatrixOfSystem A b) σ).mp hActive
  refine ⟨fun τ hτ ↦ ?_, ?_⟩
  · have hBranchτ : gaussJordanBranchCondition (augMatrixOfSystem A b) τ :=
      (gaussJordanActiveAtRound_full_iff (augMatrixOfSystem A b) τ).mp hτ
    have hFunEq : (τ : Fin n → Fin n) = (σ : Fin n → Fin n) :=
      gaussJordanBranchCondition_unique (augMatrixOfSystem A b) hBranchτ hBranch
    exact Equiv.Perm.ext (congrFun hFunEq)
  · exact gaussJordanSolution_mulVec A b σ
      (gaussJordanBranchCondition_pivot_ne_zero (augMatrixOfSystem A b) σ hBranch)

/-- Stage 2 completeness and uniqueness for nonsingular $n \times n$ linear systems: whenever
$\det A \ne 0$, there exists a unique permutation $\sigma \in \mathrm{Equiv.Perm}(\mathrm{Fin}\ n)$
remaining active through all $n$ rounds of Gauss--Jordan execution, and `gaussJordanSolution A b σ`
solves $A \vec{x} = \vec{b}$. -/
theorem gaussJordanStage2_of_det_ne_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (hDet : A.det ≠ 0) :
    ∃! σ : Equiv.Perm (Fin n),
      gaussJordanActiveAtRound (augMatrixOfSystem A b) n σ ∧
      Matrix.mulVec A (gaussJordanSolution A b σ) = b := by
  obtain ⟨σ, hBranch, _⟩ := exists_gaussJordanBranchCondition_of_det_ne_zero A b hDet
  have hActive : gaussJordanActiveAtRound (augMatrixOfSystem A b) n σ :=
    (gaussJordanActiveAtRound_full_iff (augMatrixOfSystem A b) σ).mpr hBranch
  obtain ⟨hUnique, hSol⟩ := gaussJordanStage2_unique_active_perm A b σ hActive
  exact ⟨σ, ⟨hActive, hSol⟩, fun τ ⟨hτActive, _⟩ ↦ hUnique τ hτActive⟩

/-! ### Subsection 5.2.3: The Classical Jacobi Method for Systems of Linear Equations -/

/-- One iteration step of the classical Jacobi method for solving a linear system
$A \vec{x} = \vec{b}$:
$$x_i^{k+1} = \frac{b_i}{a_{ii}} - \sum_{j \ne i} \frac{a_{ij}}{a_{ii}} x_j^k.$$ -/
noncomputable def classicalJacobiStep {n : ℕ} (A : Fin n → Fin n → ℝ) (b x : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  b i / A i i - ∑ j ∈ Finset.univ.erase i, (A i j / A i i) * x j

/-- Definitional unfolding lemma for `classicalJacobiStep`. -/
theorem classicalJacobiStep_def {n : ℕ} (A : Fin n → Fin n → ℝ) (b x : Fin n → ℝ) (i : Fin n) :
    classicalJacobiStep A b x i =
      b i / A i i - ∑ j ∈ Finset.univ.erase i, (A i j / A i i) * x j := rfl

/-- The $k$-th iterate $\vec{x}^k$ of the classical Jacobi method starting from $\vec{x}^0$. -/
noncomputable def classicalJacobiIter {n : ℕ} (A : Fin n → Fin n → ℝ) (b x0 : Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => x0
  | k + 1 => classicalJacobiStep A b (classicalJacobiIter A b x0 k)

@[simp, grind =] theorem classicalJacobiIter_zero {n : ℕ}
    (A : Fin n → Fin n → ℝ) (b x0 : Fin n → ℝ) :
    classicalJacobiIter A b x0 0 = x0 := rfl

@[simp, grind =] theorem classicalJacobiIter_succ {n : ℕ}
    (A : Fin n → Fin n → ℝ) (b x0 : Fin n → ℝ) (k : ℕ) :
    classicalJacobiIter A b x0 (k + 1) =
      classicalJacobiStep A b (classicalJacobiIter A b x0 k) := rfl

/-- Stopping criterion $u^k : \|\vec{x}^k - \vec{x}^{k-1}\|_\infty < \epsilon$ of the classical
Jacobi method at iteration $k \ge 1$. -/
def classicalJacobiStop {n : ℕ} (A : Fin n → Fin n → ℝ) (b x0 : Fin n → ℝ)
    (ε : ℝ) (k : ℕ) : Prop :=
  ∀ i : Fin n, |classicalJacobiIter A b x0 k i - classicalJacobiIter A b x0 (k - 1) i| < ε

/-- Fixed-point characterization of the classical Jacobi step: when all diagonal entries $a_{ii}$
are nonzero, a vector $\vec{x}$ is a fixed point of `classicalJacobiStep A b` if and only if it
solves the linear system $A \vec{x} = \vec{b}$. -/
theorem classicalJacobiStep_eq_self_iff {n : ℕ} (A : Fin n → Fin n → ℝ) (b x : Fin n → ℝ)
    (hDiag : ∀ i : Fin n, A i i ≠ 0) :
    classicalJacobiStep A b x = x ↔ ∀ i : Fin n, ∑ j : Fin n, A i j * x j = b i := by
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  have hSplit :
      (∑ j : Fin n, A i j * x j) =
        A i i * x i + ∑ j ∈ Finset.univ.erase i, A i j * x j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * x j) (Finset.mem_univ i)]
  have hDivSum :
      (∑ j ∈ Finset.univ.erase i, (A i j / A i i) * x j) =
        (∑ j ∈ Finset.univ.erase i, A i j * x j) / A i i := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [classicalJacobiStep_def, hDivSum, hSplit]
  have hAii : A i i ≠ 0 := hDiag i
  constructor
  · intro h
    have hMul : (b i / A i i - (∑ j ∈ Finset.univ.erase i, A i j * x j) / A i i) * A i i =
        x i * A i i := congrArg (· * A i i) h
    rw [sub_mul, div_mul_cancel₀ _ hAii, div_mul_cancel₀ _ hAii] at hMul; linarith
  · intro h
    have hSub : b i - ∑ j ∈ Finset.univ.erase i, A i j * x j = A i i * x i := by linarith
    rw [← sub_div, hSub, mul_div_cancel_left₀ (x i) hAii]

/-- Strict diagonal dominance of an $n \times n$ matrix $A$:
$$|a_{ii}| > \sum_{j \ne i} |a_{ij}| \quad \text{for every } i \in \{1, \dots, n\}.$$ -/
def IsStrictlyDiagDominant {n : ℕ} (A : Fin n → Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i|

/-- Row contraction ratio $\theta_i = \left(\sum_{j \ne i} |a_{ij}|\right) / |a_{ii}|$ of the
classical Jacobi iteration at row $i$. -/
noncomputable def jacobiRowContraction {n : ℕ} (A : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, |A i j|) / |A i i|

/-- Every strictly diagonally dominant matrix has strictly positive diagonal magnitudes
$|a_{ii}| > 0$. -/
theorem IsStrictlyDiagDominant.diag_abs_pos {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hDom : IsStrictlyDiagDominant A) (i : Fin n) : 0 < |A i i| :=
  lt_of_le_of_lt (Finset.sum_nonneg fun j _ ↦ abs_nonneg (A i j)) (hDom i)

/-- Every strictly diagonally dominant matrix has nonzero diagonal entries $a_{ii} \ne 0$. -/
theorem IsStrictlyDiagDominant.diag_ne_zero {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hDom : IsStrictlyDiagDominant A) (i : Fin n) : A i i ≠ 0 :=
  abs_pos.mp (hDom.diag_abs_pos i)

/-- Nonnegativity of every row contraction ratio $\theta_i \ge 0$. -/
theorem jacobiRowContraction_nonneg {n : ℕ} (A : Fin n → Fin n → ℝ) (i : Fin n) :
    0 ≤ jacobiRowContraction A i :=
  div_nonneg (Finset.sum_nonneg fun j _ ↦ abs_nonneg (A i j)) (abs_nonneg (A i i))

/-- Under strict diagonal dominance, every row contraction factor $\theta_i$ satisfies
$\theta_i < 1$. -/
theorem IsStrictlyDiagDominant.jacobiRowContraction_lt_one {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hDom : IsStrictlyDiagDominant A) (i : Fin n) : jacobiRowContraction A i < 1 := by
  unfold jacobiRowContraction; rw [div_lt_one (hDom.diag_abs_pos i)]; exact hDom i

/-- Pointwise $\ell_\infty$ contraction bound for one step of the classical Jacobi method:
if $|x_j - y_j| \le M$ for all $j$, then for every row $i$,
$|(\mathrm{classicalJacobiStep}\ A\ b\ x\ i) - (\mathrm{classicalJacobiStep}\ A\ b\ y\ i)| \le
\theta_i \cdot M$. -/
theorem classicalJacobiStep_sub_abs_le {n : ℕ} (A : Fin n → Fin n → ℝ) (b x y : Fin n → ℝ)
    {M : ℝ} (hxy : ∀ j : Fin n, |x j - y j| ≤ M) (i : Fin n) :
    |classicalJacobiStep A b x i - classicalJacobiStep A b y i| ≤
      jacobiRowContraction A i * M := by
  have hDiff :
      classicalJacobiStep A b x i - classicalJacobiStep A b y i =
        -(∑ j ∈ Finset.univ.erase i, (A i j / A i i) * (x j - y j)) := by
    simp only [classicalJacobiStep_def]
    rw [sub_sub_sub_cancel_left, ← neg_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hDiff, abs_neg]
  calc
    |∑ j ∈ Finset.univ.erase i, (A i j / A i i) * (x j - y j)|
      ≤ ∑ j ∈ Finset.univ.erase i, |(A i j / A i i) * (x j - y j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.univ.erase i, (|A i j| / |A i i|) * |x j - y j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [abs_mul, abs_div]
    _ ≤ ∑ j ∈ Finset.univ.erase i, (|A i j| / |A i i|) * M := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hxy j) (div_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = jacobiRowContraction A i * M := by
        rw [← Finset.sum_mul, ← Finset.sum_div, jacobiRowContraction]

/-- Multi-step $\ell_\infty$ error decay for the classical Jacobi iteration towards a solution
$\vec{x}^*$ of $A \vec{x}^* = \vec{b}$: if all diagonal entries are nonzero, every row contraction
factor satisfies $\theta_i \le \theta$ ($\theta \ge 0$), and $|x^0_i - x^*_i| \le M$ for all $i$,
then after $k$ iterations $|x^k_i - x^*_i| \le \theta^k M$ for all $i$. -/
theorem classicalJacobiIter_dist_fixedPoint_le {n : ℕ} (A : Fin n → Fin n → ℝ)
    (b x0 xStar : Fin n → ℝ) (hDiag : ∀ i : Fin n, A i i ≠ 0)
    (hSol : ∀ i : Fin n, ∑ j : Fin n, A i j * xStar j = b i)
    {θ M : ℝ} (hθ : ∀ i : Fin n, jacobiRowContraction A i ≤ θ) (hM : 0 ≤ M)
    (hInit : ∀ i : Fin n, |x0 i - xStar i| ≤ M) (k : ℕ) (i : Fin n) :
    |classicalJacobiIter A b x0 k i - xStar i| ≤ θ ^ k * M := by
  have hFixed : classicalJacobiStep A b xStar = xStar :=
    (classicalJacobiStep_eq_self_iff A b xStar hDiag).mpr hSol
  have hθNonneg : 0 ≤ θ := le_trans (jacobiRowContraction_nonneg A i) (hθ i)
  induction k generalizing i with
  | zero => simp [hInit i]
  | succ k ih =>
    rw [classicalJacobiIter_succ, ← hFixed]
    have hStep := classicalJacobiStep_sub_abs_le A b (classicalJacobiIter A b x0 k) xStar ih i
    calc
      |classicalJacobiStep A b (classicalJacobiIter A b x0 k) i -
          classicalJacobiStep A b xStar i|
        ≤ jacobiRowContraction A i * (θ ^ k * M) := hStep
      _ ≤ θ * (θ ^ k * M) :=
        mul_le_mul_of_nonneg_right (hθ i) (mul_nonneg (pow_nonneg hθNonneg k) hM)
      _ = θ ^ (k + 1) * M := by rw [pow_succ']; ring

/-- Concrete non-diagonal $2 \times 2$ real matrix $\begin{pmatrix} 4 & 1 \\ 1 & 3 \end{pmatrix}$
instantiating strict diagonal dominance for the classical Jacobi method. -/
def jacobiExample2x2Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 4 else 1)
    else (if j = 0 then 1 else 3)

/-- Right-hand side vector $\vec{b} = (5, 4)^T$ for the $2 \times 2$ classical Jacobi system
`jacobiExample2x2Matrix` $\vec{x} = \vec{b}$ with exact solution $\vec{x}^* = (1, 1)^T$. -/
def jacobiExample2x2Rhs : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 5 else 4

private theorem jacobiExample2x2Matrix_erase_sum (i : Fin 2) :
    ∑ j ∈ Finset.univ.erase i, |jacobiExample2x2Matrix i j| = 1 := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num [jacobiExample2x2Matrix]

/-- The concrete $2 \times 2$ matrix $\begin{pmatrix} 4 & 1 \\ 1 & 3 \end{pmatrix}$ is strictly
diagonally dominant ($1 < 4$ on row $0$ and $1 < 3$ on row $1$). -/
theorem isStrictlyDiagDominant_jacobiExample2x2Matrix :
    IsStrictlyDiagDominant jacobiExample2x2Matrix := by
  intro i
  rw [jacobiExample2x2Matrix_erase_sum i]
  fin_cases i <;> simp [jacobiExample2x2Matrix]

/-- Joint non-vacuity and geometric error decay $(1/3)^k$ for the classical Jacobi iteration on
the $2 \times 2$ system $\begin{pmatrix} 4 & 1 \\ 1 & 3 \end{pmatrix} \vec{x} = (5, 4)^T$ starting
from $\vec{x}^0 = (0, 0)^T$ towards $\vec{x}^* = (1, 1)^T$. -/
theorem classicalJacobiIter_jacobiExample2x2_error_le (k : ℕ) (i : Fin 2) :
    |classicalJacobiIter jacobiExample2x2Matrix jacobiExample2x2Rhs 0 k i - 1| ≤
      (1 / 3 : ℝ) ^ k := by
  have hBound :=
    classicalJacobiIter_dist_fixedPoint_le jacobiExample2x2Matrix jacobiExample2x2Rhs 0
      (fun _ ↦ 1) isStrictlyDiagDominant_jacobiExample2x2Matrix.diag_ne_zero
      (fun r ↦ by
        rw [Fin.sum_univ_two]
        rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;>
          norm_num [jacobiExample2x2Matrix, jacobiExample2x2Rhs])
      (θ := 1 / 3) (M := 1)
      (fun r ↦ by
        unfold jacobiRowContraction
        rw [jacobiExample2x2Matrix_erase_sum r]
        rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;>
          norm_num [jacobiExample2x2Matrix])
      (by norm_num)
      (fun _ ↦ by simp)
      k i
  simpa using hBound

/-! #### Syntactic $Q$-Determinant and Realizability for the Classical Jacobi Method -/

/-- Input variable identifiers ($a_{ij}, b_i, x_i^0, \epsilon$) of the classical Jacobi method on
an $n \times n$ linear system $A \vec{x} = \vec{b}$. -/
inductive ClassicalJacobiVar (n : ℕ) : Type
  | a (i j : Fin n)
  | b (i : Fin n)
  | x0 (i : Fin n)
  | eps
  deriving DecidableEq, Repr

/-- Variable interpretation mapping `ClassicalJacobiVar n` to the entries of $A$, $\vec{b}$,
$\vec{x}^0$, and stopping tolerance $\epsilon$. -/
def classicalJacobiInterp {n : ℕ} (A : Fin n → Fin n → ℝ) (b x0 : Fin n → ℝ) (ε : ℝ) :
    Interp (ClassicalJacobiVar n)
  | .a i j => A i j
  | .b i => b i
  | .x0 i => x0 i
  | .eps => ε

/-- Off-diagonal column list $[j \in \mathrm{Fin}\ n \mid j \ne i]$ for row $i$. -/
def offDiagCols (n : ℕ) (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun j ↦ decide (j ≠ i))

theorem offDiagCols_nodup (n : ℕ) (i : Fin n) : (offDiagCols n i).Nodup :=
  (List.nodup_finRange n).filter _

theorem mem_offDiagCols (n : ℕ) (i j : Fin n) : j ∈ offDiagCols n i ↔ j ≠ i := by
  simp [offDiagCols, List.mem_finRange]

theorem offDiagCols_toFinset (n : ℕ) (i : Fin n) :
    (offDiagCols n i).toFinset = Finset.univ.erase i := by
  ext j; simp [mem_offDiagCols]

theorem length_offDiagCols {n : ℕ} (i : Fin n) : (offDiagCols n i).length = n - 1 := by
  rw [← List.toFinset_card_of_nodup (offDiagCols_nodup n i), offDiagCols_toFinset,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-- Recursive syntactic $Q$-expression $x_i^k$ over `ClassicalJacobiVar n` for the $k$-th
classical Jacobi iterate at coordinate $i \in \mathrm{Fin}\ n$:
$x_i^0$ at $k = 0$ and
$x_i^{k+1} = b_i / a_{ii} - \sum_{j \ne i} (a_{ij} / a_{ii}) x_j^k$ (via `doublingChain .add`). -/
def classicalJacobiXExpr (n : ℕ) : ℕ → Fin n → QExpr (ClassicalJacobiVar n)
  | 0, i => .var (.x0 i)
  | k + 1, i =>
      let diagTerm : QExpr (ClassicalJacobiVar n) := .binary .div (.var (.b i)) (.var (.a i i))
      let offTerms := (offDiagCols n i).map fun j ↦
        .binary .mul (.binary .div (.var (.a i j)) (.var (.a i i)))
          (classicalJacobiXExpr n k j)
      .binary .sub diagTerm (doublingChain .add (.const 0) offTerms)

/-- Syntactic logical stopping expression $u^k = \bigwedge_{i=1}^n (|x_i^k - x_i^{k-1}| < \epsilon)$
for the classical Jacobi method at iteration $k$. -/
def classicalJacobiUExpr (n : ℕ) (k : ℕ) : QExpr (ClassicalJacobiVar n) :=
  doublingChain .and (.boolConst true) ((List.finRange n).map fun i ↦
    .binary .lt (.unary .abs (.binary .sub
      (classicalJacobiXExpr n k i) (classicalJacobiXExpr n (k - 1) i))) (.var .eps))

/-- Untruncated conditional-infinite $Q$-determinant representation (`\label{qj}`) of the
classical Jacobi iterative method for an $n \times n$ linear system $A \vec{x} = \vec{b}$,
with $k = 0$ dimension parameters ($N = \emptyset$) and $m = n$ conditional-infinite outputs
$x_i = \{(u^1, x_i^1), (u^2, x_i^2), \dots\}$. -/
def classicalJacobiQDet (n : ℕ) : QDeterminantRep 0 n (ClassicalJacobiVar n) where
  part := AlgorithmPartition.pureInf n
  uncondTerms := fun _ _ ↦ none
  condLength := fun _ _ ↦ 0
  condTerms := fun _ _ ↦ (fun _ ↦ none, fun _ ↦ none)
  infTerms := fun i m ↦
    (fun _ ↦ some (classicalJacobiUExpr n (m + 1)),
     fun _ ↦ some (classicalJacobiXExpr n (m + 1) i))

/-- Exact real evaluation of `classicalJacobiXExpr n k i` to `some (classicalJacobiIter A b x0 k i)`
whenever all diagonal entries $a_{ii}$ are nonzero. -/
theorem evalReal_classicalJacobiXExpr {n : ℕ} (A : Fin n → Fin n → ℝ) (b x0 : Fin n → ℝ)
    (ε : ℝ) (hDiag : ∀ i : Fin n, A i i ≠ 0) (k : ℕ) (i : Fin n) :
    evalReal (classicalJacobiInterp A b x0 ε) (classicalJacobiXExpr n k i) =
      some (classicalJacobiIter A b x0 k i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
      let σ := classicalJacobiInterp A b x0 ε
      have hdiv_b : evalReal σ (.binary .div (.var (.b i)) (.var (.a i i))) =
          some (b i / A i i) := by
        simp [evalReal, σ, classicalJacobiInterp, hDiag i]
      have hoff : ∀ j ∈ offDiagCols n i,
          evalReal σ (.binary .mul (.binary .div (.var (.a i j)) (.var (.a i i)))
            (classicalJacobiXExpr n k j)) =
            some ((A i j / A i i) * classicalJacobiIter A b x0 k j) := by
        intro j _
        simp [evalReal, σ, classicalJacobiInterp, hDiag i, ih j]
      have hchain := evalReal_doublingChain_add σ (offDiagCols n i)
        (fun j ↦ .binary .mul (.binary .div (.var (.a i j)) (.var (.a i i)))
          (classicalJacobiXExpr n k j))
        (fun j ↦ (A i j / A i i) * classicalJacobiIter A b x0 k j) hoff
      have hsum : ((offDiagCols n i).map
          (fun j ↦ (A i j / A i i) * classicalJacobiIter A b x0 k j)).sum =
          ∑ j ∈ Finset.univ.erase i, (A i j / A i i) * classicalJacobiIter A b x0 k j := by
        rw [← offDiagCols_toFinset n i, ← List.sum_toFinset _ (offDiagCols_nodup n i)]
      change (match evalReal σ (.binary .div (.var (.b i)) (.var (.a i i))),
          evalReal σ (doublingChain .add (.const 0) ((offDiagCols n i).map fun j ↦
            .binary .mul (.binary .div (.var (.a i j)) (.var (.a i i)))
              (classicalJacobiXExpr n k j))) with
        | some x, some y => some (x - y)
        | _, _ => none) = _
      rw [hdiv_b, hchain, hsum]
      rfl

/-- Exact boolean evaluation of `classicalJacobiUExpr n k` to the stopping predicate
`classicalJacobiStop A b x0 ε k` whenever all diagonal entries $a_{ii}$ are nonzero. -/
theorem evalBool_classicalJacobiUExpr {n : ℕ} (A : Fin n → Fin n → ℝ) (b x0 : Fin n → ℝ)
    (ε : ℝ) (hDiag : ∀ i : Fin n, A i i ≠ 0) (k : ℕ) :
    evalBool (classicalJacobiInterp A b x0 ε) (classicalJacobiUExpr n k) =
      some (@decide (classicalJacobiStop A b x0 ε k) (Classical.propDecidable _)) := by
  let cellPred : Fin n → Bool := fun i ↦
    @decide (|classicalJacobiIter A b x0 k i - classicalJacobiIter A b x0 (k - 1) i| < ε)
      (Classical.propDecidable _)
  have hcell : ∀ i ∈ List.finRange n,
      evalBool (classicalJacobiInterp A b x0 ε)
        (.binary .lt (.unary .abs (.binary .sub
          (classicalJacobiXExpr n k i) (classicalJacobiXExpr n (k - 1) i))) (.var .eps)) =
        some (cellPred i) := by
    intro i _
    simp [evalBool, evalReal, evalReal_classicalJacobiXExpr A b x0 ε hDiag,
      classicalJacobiInterp, cellPred]
  rw [classicalJacobiUExpr, evalBool_doublingChain_and (classicalJacobiInterp A b x0 ε)
    (List.finRange n) _ cellPred hcell, Option.some.injEq, Bool.eq_iff_iff,
    @decide_eq_true_iff (classicalJacobiStop A b x0 ε k) (Classical.propDecidable _)]
  simp only [List.all_eq_true, List.mem_finRange, true_implies, cellPred, classicalJacobiStop]
  exact forall_congr' fun i ↦ @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Every expression `classicalJacobiXExpr n k i` is syntactically real (`IsRealExpr`). -/
theorem isRealExpr_classicalJacobiXExpr (n k : ℕ) (i : Fin n) :
    (classicalJacobiXExpr n k i).IsRealExpr := by
  induction k generalizing i with
  | zero => exact .var (ClassicalJacobiVar.x0 i)
  | succ k ih =>
      refine .sub (.div (.var (ClassicalJacobiVar.b i)) (.var (ClassicalJacobiVar.a i i))) ?_
      refine isRealExpr_doublingChain_add (.const 0) fun z hz ↦ ?_
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
      exact .mul (.div (.var (ClassicalJacobiVar.a i j)) (.var (ClassicalJacobiVar.a i i)))
        (ih j)

/-- Every stopping expression `classicalJacobiUExpr n k` is syntactically boolean
(`IsBoolExpr`). -/
theorem isBoolExpr_classicalJacobiUExpr (n k : ℕ) :
    (classicalJacobiUExpr n k).IsBoolExpr := by
  refine isBoolExpr_doublingChain_and (.boolConst true) fun z hz ↦ ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
  exact .lt (.abs (.sub (isRealExpr_classicalJacobiXExpr n k i)
    (isRealExpr_classicalJacobiXExpr n (k - 1) i))) (.var ClassicalJacobiVar.eps)

/-- The $Q$-determinant representation `classicalJacobiQDet n` is syntactically well-typed. -/
theorem isWellTyped_classicalJacobiQDet (n : ℕ) :
    (classicalJacobiQDet n).IsWellTyped where
  uncondReal _ hi := by change _ ∈ (∅ : Finset _) at hi; simp at hi
  condLogical _ hi := by change _ ∈ (∅ : Finset _) at hi; simp at hi
  condReal _ hi := by change _ ∈ (∅ : Finset _) at hi; simp at hi
  infLogical _ _ m _ u hu := by
    dsimp [classicalJacobiQDet] at hu
    cases hu
    exact isBoolExpr_classicalJacobiUExpr n (m + 1)
  infReal i _ m _ w hw := by
    dsimp [classicalJacobiQDet] at hw
    cases hw
    exact isRealExpr_classicalJacobiXExpr n (m + 1) i

/-- End-to-end semantic evaluation of `classicalJacobiQDet n`: when all diagonal entries
$a_{ii}$ are nonzero and $n_0 = m_0 + 1$ is the first iteration satisfying `classicalJacobiStop`,
evaluating output `i : Fin n` yields `classicalJacobiIter A b x0 (m₀ + 1) i`. -/
theorem evalReal_classicalJacobiQDet_of_first {n : ℕ}
    (A : Fin n → Fin n → ℝ) (b x0 : Fin n → ℝ) (ε : ℝ)
    (hDiag : ∀ i : Fin n, A i i ≠ 0)
    (m₀ : ℕ) (hStop : classicalJacobiStop A b x0 ε (m₀ + 1))
    (hPrev : ∀ m < m₀, ¬ classicalJacobiStop A b x0 ε (m + 1)) (i : Fin n) :
    (classicalJacobiQDet n).evalReal ParamTuple.empty (classicalJacobiInterp A b x0 ε) i =
      some (classicalJacobiIter A b x0 (m₀ + 1) i) := by
  refine (classicalJacobiQDet n).evalReal_of_mem_I_of_first ParamTuple.empty
    (classicalJacobiInterp A b x0 ε) (Finset.mem_univ i) m₀ ?_ ?_
  · have hu : UncondQTerm.evalBool ((classicalJacobiQDet n).infTerms i m₀).1 ParamTuple.empty
        (classicalJacobiInterp A b x0 ε) = some true := by
      change evalBool (classicalJacobiInterp A b x0 ε)
        (classicalJacobiUExpr n (m₀ + 1)) = some true
      rw [evalBool_classicalJacobiUExpr A b x0 ε hDiag (m₀ + 1),
        @decide_eq_true _ (Classical.propDecidable _) hStop]
    rw [CondQTerm.evalBranch_of_true _ ParamTuple.empty (classicalJacobiInterp A b x0 ε) hu]
    exact evalReal_classicalJacobiXExpr A b x0 ε hDiag (m₀ + 1) i
  · intro m hm
    have hu : UncondQTerm.evalBool ((classicalJacobiQDet n).infTerms i m).1 ParamTuple.empty
        (classicalJacobiInterp A b x0 ε) = some false := by
      change evalBool (classicalJacobiInterp A b x0 ε)
        (classicalJacobiUExpr n (m + 1)) = some false
      rw [evalBool_classicalJacobiUExpr A b x0 ε hDiag (m + 1),
        @decide_eq_false _ (Classical.propDecidable _) (hPrev m hm)]
    exact CondQTerm.evalBranch_of_false _ ParamTuple.empty (classicalJacobiInterp A b x0 ε) hu

/-- If `classicalJacobiStop A b x0 ε n₀` holds for some step $n_0 \ge 1$ and all diagonal entries
$a_{ii}$ are nonzero, then there exists a least stopping step $m_0 + 1$ at which
`classicalJacobiQDet n` evaluates every output `i : Fin n` to
`classicalJacobiIter A b x0 (m₀ + 1) i`. -/
theorem evalReal_classicalJacobiQDet_of_exists {n : ℕ}
    (A : Fin n → Fin n → ℝ) (b x0 : Fin n → ℝ) (ε : ℝ)
    (hDiag : ∀ i : Fin n, A i i ≠ 0)
    (hex : ∃ n₀ ≥ 1, classicalJacobiStop A b x0 ε n₀) :
    ∃ m₀ : ℕ, classicalJacobiStop A b x0 ε (m₀ + 1) ∧
      (∀ m < m₀, ¬ classicalJacobiStop A b x0 ε (m + 1)) ∧
      ∀ i : Fin n,
        (classicalJacobiQDet n).evalReal ParamTuple.empty (classicalJacobiInterp A b x0 ε) i =
          some (classicalJacobiIter A b x0 (m₀ + 1) i) := by
  have hex' : ∃ m : ℕ, classicalJacobiStop A b x0 ε (m + 1) := by
    obtain ⟨n₀, hn₀, hstop⟩ := hex
    exact ⟨n₀ - 1, by rwa [Nat.sub_add_cancel hn₀]⟩
  refine ⟨@Nat.find _ (Classical.decPred _) hex',
    @Nat.find_spec _ (Classical.decPred _) hex',
    fun m hm ↦ @Nat.find_min _ (Classical.decPred _) hex' m hm, ?_⟩
  exact fun i ↦ evalReal_classicalJacobiQDet_of_first A b x0 ε hDiag
    (@Nat.find _ (Classical.decPred _) hex') (@Nat.find_spec _ (Classical.decPred _) hex')
    (fun m hm ↦ @Nat.find_min _ (Classical.decPred _) hex' m hm) i

/-- Exact nesting level `k * (2 + Nat.clog 2 (n - 1)) + 1` of `classicalJacobiXExpr n k i`
for matrix size $n \ge 2$ and iteration index $k \ge 1$. -/
theorem nestingLevel_classicalJacobiXExpr {n : ℕ} (hn : 2 ≤ n) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ i : Fin n,
      nestingLevel (classicalJacobiXExpr n k i) = k * (2 + Nat.clog 2 (n - 1)) + 1
  | 0, hk, _ => absurd hk (by decide)
  | 1, _, i => by
      have hne : ((offDiagCols n i).map fun j ↦ QExpr.binary .mul
          (.binary .div (.var (.a i j)) (.var (.a i i)))
          (classicalJacobiXExpr n 0 j)) ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        simp only [List.length_map, length_offDiagCols, List.length_nil] at hlen
        omega
      have hunif : ∀ z ∈ (offDiagCols n i).map (fun j ↦ QExpr.binary .mul
          (.binary .div (.var (.a i j)) (.var (.a i i))) (classicalJacobiXExpr n 0 j)),
          nestingLevel z = 2 := by
        intro z hz
        rcases List.mem_map.mp hz with ⟨j, _, rfl⟩
        rfl
      change nestingLevel (.binary .sub (.binary .div (.var (.b i)) (.var (.a i i)))
        (doublingChain .add (.const 0) _)) = _
      rw [nestingLevel_binary,
        nestingLevel_doublingChain_of_uniform .add (.const 0) hne hunif,
        List.length_map, length_offDiagCols]
      change max 1 (2 + Nat.clog 2 (n - 1)) + 1 = _
      omega
  | k + 2, _, i => by
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have ih := fun j ↦ nestingLevel_classicalJacobiXExpr hn hk1 j
      have hne : ((offDiagCols n i).map fun j ↦ QExpr.binary .mul
          (.binary .div (.var (.a i j)) (.var (.a i i)))
          (classicalJacobiXExpr n (k + 1) j)) ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        simp only [List.length_map, length_offDiagCols, List.length_nil] at hlen
        omega
      have hunif : ∀ z ∈ (offDiagCols n i).map (fun j ↦ QExpr.binary .mul
          (.binary .div (.var (.a i j)) (.var (.a i i))) (classicalJacobiXExpr n (k + 1) j)),
          nestingLevel z = (k + 1) * (2 + Nat.clog 2 (n - 1)) + 2 := by
        intro z hz
        rcases List.mem_map.mp hz with ⟨j, _, rfl⟩
        simp only [nestingLevel_binary, nestingLevel_var, ih j]
        omega
      change nestingLevel (.binary .sub (.binary .div (.var (.b i)) (.var (.a i i)))
        (doublingChain .add (.const 0) _)) = _
      rw [nestingLevel_binary,
        nestingLevel_doublingChain_of_uniform .add (.const 0) hne hunif,
        List.length_map, length_offDiagCols]
      change max 1 ((k + 1) * (2 + Nat.clog 2 (n - 1)) + 2 + Nat.clog 2 (n - 1)) + 1 = _
      have hmul : (k + 1) * (2 + Nat.clog 2 (n - 1)) + 2 + Nat.clog 2 (n - 1) =
          (k + 2) * (2 + Nat.clog 2 (n - 1)) := by ring
      rw [hmul]
      have hge2 : 2 ≤ (k + 2) * (2 + Nat.clog 2 (n - 1)) := by nlinarith
      omega

/-- Exact nesting level `k * (2 + Nat.clog 2 (n - 1)) + 4 + Nat.clog 2 n` of the stopping
expression `classicalJacobiUExpr n k` for $n \ge 2$ and $k \ge 1$. -/
theorem nestingLevel_classicalJacobiUExpr {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    nestingLevel (classicalJacobiUExpr n k) =
      k * (2 + Nat.clog 2 (n - 1)) + 4 + Nat.clog 2 n := by
  let cellFn : Fin n → QExpr (ClassicalJacobiVar n) := fun i ↦
    .binary .lt (.unary .abs (.binary .sub
      (classicalJacobiXExpr n k i) (classicalJacobiXExpr n (k - 1) i))) (.var .eps)
  have hne : ((List.finRange n).map cellFn) ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_map, List.length_finRange, List.length_nil] at hlen
    omega
  have hunif : ∀ z ∈ (List.finRange n).map cellFn,
      nestingLevel z = k * (2 + Nat.clog 2 (n - 1)) + 4 := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
    have hcurr := nestingLevel_classicalJacobiXExpr hn hk i
    have hprev : nestingLevel (classicalJacobiXExpr n (k - 1) i) ≤
        k * (2 + Nat.clog 2 (n - 1)) + 1 := by
      rcases Nat.eq_zero_or_pos (k - 1) with hp0 | hpp
      · rw [hp0]; simp [classicalJacobiXExpr]
      · rw [nestingLevel_classicalJacobiXExpr hn hpp i]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le k 1)) 1
    simp only [cellFn, nestingLevel_binary, nestingLevel_unary, nestingLevel_var, hcurr]
    omega
  rw [classicalJacobiUExpr, nestingLevel_doublingChain_of_uniform .and (.boolConst true) hne hunif,
    List.length_map, List.length_finRange]

private theorem activeExprsWtilde_classicalJacobiQDet (n : ℕ) (stopIdx : Fin n → ℕ) :
    activeExprsWtilde (classicalJacobiQDet n) ParamTuple.empty stopIdx =
      (List.finRange n).flatMap fun i ↦
        [classicalJacobiUExpr n (stopIdx i + 1), classicalJacobiXExpr n (stopIdx i + 1) i] := by
  change
    (((List.finRange n).filter (· ∈ (∅ : Finset (Fin n)))).filterMap _ ++
      ((List.finRange n).filter (· ∈ (∅ : Finset (Fin n)))).flatMap _) ++
    ((List.finRange n).filter (· ∈ (Finset.univ : Finset (Fin n)))).flatMap
      (fun i ↦
        (some (classicalJacobiUExpr n (stopIdx i + 1))).toList ++
          (some (classicalJacobiXExpr n (stopIdx i + 1) i)).toList) = _
  simp

/-- Exact algorithm height of `classicalJacobiQDet n` when stopping at iteration $n_0 \ge 1$
(`stopIdx = fun _ ↦ n0 - 1`) for matrix order $n \ge 2$. -/
theorem algHeight_classicalJacobiQDet {n : ℕ} (hn : 2 ≤ n) {n0 : ℕ} (hn0 : 1 ≤ n0) :
    algHeight (classicalJacobiQDet n) ParamTuple.empty (fun _ ↦ n0 - 1) =
      n0 * (2 + Nat.clog 2 (n - 1)) + 4 + Nat.clog 2 n := by
  rw [algHeight_eq_maxNestingLevel_activeExprsWtilde, activeExprsWtilde_classicalJacobiQDet]
  have hn0_eq : n0 - 1 + 1 = n0 := by omega
  apply le_antisymm
  · rw [maxNestingLevelOfExprs_le_iff]
    intro w hw
    simp only [List.mem_flatMap, List.mem_finRange, true_and, hn0_eq, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    obtain ⟨i, rfl | rfl⟩ := hw
    · rw [nestingLevel_classicalJacobiUExpr hn hn0]
    · rw [nestingLevel_classicalJacobiXExpr hn hn0 i]; omega
  · let i0 : Fin n := ⟨0, by omega⟩
    have hmem : classicalJacobiUExpr n n0 ∈
        (List.finRange n).flatMap fun i ↦
          [classicalJacobiUExpr n (n0 - 1 + 1), classicalJacobiXExpr n (n0 - 1 + 1) i] := by
      rw [List.mem_flatMap]
      refine ⟨i0, List.mem_finRange i0, ?_⟩
      rw [hn0_eq]
      exact List.mem_cons_self
    rw [← nestingLevel_classicalJacobiUExpr hn hn0]
    exact nestingLevel_le_maxNestingLevelOfExprs hmem

/-- For matrix order $n = 1$, every classical Jacobi iterate expression
`classicalJacobiXExpr 1 (m + 1) 0` stabilizes syntactically to `classicalJacobiXExpr 1 1 0`
because there are no off-diagonal columns. -/
theorem classicalJacobiXExpr_one_stabilizes (m : ℕ) :
    classicalJacobiXExpr 1 (m + 1) 0 = classicalJacobiXExpr 1 1 0 := by
  have hcol : offDiagCols 1 0 = [] := by decide
  simp [classicalJacobiXExpr, hcol]

/-- For matrix order $n = 1$, every classical Jacobi stopping expression
`classicalJacobiUExpr 1 (m + 2)` stabilizes syntactically to `classicalJacobiUExpr 1 2`. -/
theorem classicalJacobiUExpr_one_stabilizes (m : ℕ) :
    classicalJacobiUExpr 1 (m + 2) = classicalJacobiUExpr 1 2 := by
  simp only [classicalJacobiUExpr, List.finRange_succ, List.finRange_zero, List.map_cons,
    List.map_nil]
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub, show m + 2 = (m + 1) + 1 by omega, show (2 : ℕ) = 1 + 1 by rfl,
    classicalJacobiXExpr_one_stabilizes (m + 1), classicalJacobiXExpr_one_stabilizes m,
    classicalJacobiXExpr_one_stabilizes 1]

/-- For matrix order $n = 1$ and iteration index $k \ge 1$, `classicalJacobiXExpr 1 k 0` has
constant nesting level $2$ (from `(b 0 / a 0 0) - 0`). -/
theorem nestingLevel_classicalJacobiXExpr_one {k : ℕ} (hk : 1 ≤ k) :
    nestingLevel (classicalJacobiXExpr 1 k 0) = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [classicalJacobiXExpr_one_stabilizes m]
  decide

/-- For matrix order $n = 1$ and iteration index $k \ge 1$, `classicalJacobiUExpr 1 k` has
constant nesting level $5$. -/
theorem nestingLevel_classicalJacobiUExpr_one {k : ℕ} (hk : 1 ≤ k) :
    nestingLevel (classicalJacobiUExpr 1 k) = 5 := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · decide
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk2
    rw [show k = m + 2 by omega, classicalJacobiUExpr_one_stabilizes]
    decide

/-- For matrix order $n = 1$ and every stopping assignment `stopIdx : Fin 1 → ℕ`, the algorithm
height of `classicalJacobiQDet 1` stabilizes at $5$. -/
theorem algHeight_classicalJacobiQDet_one (stopIdx : Fin 1 → ℕ) :
    algHeight (classicalJacobiQDet 1) ParamTuple.empty stopIdx = 5 := by
  rw [algHeight_eq_maxNestingLevel_activeExprsWtilde, activeExprsWtilde_classicalJacobiQDet]
  have hact : (List.finRange 1).flatMap (fun i ↦
      [classicalJacobiUExpr 1 (stopIdx i + 1), classicalJacobiXExpr 1 (stopIdx i + 1) i]) =
      [classicalJacobiUExpr 1 (stopIdx 0 + 1), classicalJacobiXExpr 1 (stopIdx 0 + 1) 0] := by
    simp [List.finRange_succ]
  rw [hact]
  have hu := nestingLevel_classicalJacobiUExpr_one (Nat.succ_pos (stopIdx 0))
  have hx := nestingLevel_classicalJacobiXExpr_one (Nat.succ_pos (stopIdx 0))
  apply le_antisymm
  · rw [maxNestingLevelOfExprs_le_iff]
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> [simp [hu]; simp [hx]]
  · have hle := nestingLevel_le_maxNestingLevelOfExprs
      (w := classicalJacobiUExpr 1 (stopIdx 0 + 1))
      (exprs := [classicalJacobiUExpr 1 (stopIdx 0 + 1),
        classicalJacobiXExpr 1 (stopIdx 0 + 1) 0]) List.mem_cons_self
    rwa [hu] at hle

/-- General algorithm height of `classicalJacobiQDet n` for every matrix order $n \ge 1$ and
stopping step $n_0 \ge 1$: stabilizes at $5$ when $n = 1$, and equals
$n_0 (2 + \lceil \log_2(n - 1) \rceil) + 4 + \lceil \log_2 n \rceil$ when $n \ge 2$. -/
theorem algHeight_classicalJacobiQDet_general {n : ℕ} (hn : 1 ≤ n) {n0 : ℕ} (hn0 : 1 ≤ n0) :
    algHeight (classicalJacobiQDet n) ParamTuple.empty (fun _ ↦ n0 - 1) =
      if n = 1 then 5 else n0 * (2 + Nat.clog 2 (n - 1)) + 4 + Nat.clog 2 n := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · simp [algHeight_classicalJacobiQDet_one]
  · simp only [Nat.ne_of_gt hn2, ↓reduceIte]
    exact algHeight_classicalJacobiQDet hn2 hn0

private theorem mem_opSubexprsAtLevel_binary_elim_local {B : Type*} {r : ℕ} {g : BinaryOp}
    {w v e : QExpr B} (hne : r ≠ max (nestingLevel w) (nestingLevel v) + 1)
    (he : e ∈ opSubexprsAtLevel r (.binary g w v)) :
    e ∈ opSubexprsAtLevel r w ∨ e ∈ opSubexprsAtLevel r v := by
  simpa [opSubexprsAtLevel_binary, hne] using he

private theorem mem_opSubexprsAtLevel_unary_elim_local {B : Type*} {r : ℕ} {f : UnaryOp}
    {w e : QExpr B} (hne : r ≠ nestingLevel w + 1)
    (he : e ∈ opSubexprsAtLevel r (.unary f w)) :
    e ∈ opSubexprsAtLevel r w := by
  simpa [opSubexprsAtLevel_unary, hne] using he

private def classicalJacobiXBoundList (n r : ℕ) : List (QExpr (ClassicalJacobiVar n)) :=
  (List.finRange n).map (fun i ↦ .binary .div (.var (.b i)) (.var (.a i i))) ++
  ((List.finRange n).flatMap fun i ↦
    (List.finRange n).map fun j ↦ .binary .div (.var (.a i j)) (.var (.a i i))) ++
  ((List.range (r + 1)).flatMap fun m ↦
    (List.finRange n).flatMap fun i ↦
      opSubexprsAtLevel r (classicalJacobiXExpr n (m + 1) i))

private theorem mem_classicalJacobiXBoundList {n : ℕ} (hn : 2 ≤ n) {r : ℕ} (hr : 1 ≤ r)
    (k : ℕ) (i : Fin n) {e : QExpr (ClassicalJacobiVar n)}
    (he : e ∈ opSubexprsAtLevel r (classicalJacobiXExpr n k i)) :
    e ∈ classicalJacobiXBoundList n r := by
  induction k generalizing i with
  | zero => simp [classicalJacobiXExpr] at he
  | succ m ih =>
      by_cases hmr : m < r + 1
      · simp only [classicalJacobiXBoundList, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_finRange, true_and]
        exact Or.inr ⟨m, hmr, i, he⟩
      · have hm1 : 1 ≤ m := by omega
        have hstep : 2 ≤ 2 + Nat.clog 2 (n - 1) := by omega
        have hne : ((offDiagCols n i).map fun j ↦ QExpr.binary .mul
            (.binary .div (.var (.a i j)) (.var (.a i i)))
            (classicalJacobiXExpr n m j)) ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          simp only [List.length_map, length_offDiagCols, List.length_nil] at hlen
          omega
        have hlevel_off : ∀ z ∈ (offDiagCols n i).map (fun j ↦ QExpr.binary .mul
            (.binary .div (.var (.a i j)) (.var (.a i i))) (classicalJacobiXExpr n m j)),
            nestingLevel z = m * (2 + Nat.clog 2 (n - 1)) + 2 := by
          intro z hz
          rcases List.mem_map.mp hz with ⟨j, _, rfl⟩
          simp only [nestingLevel_binary, nestingLevel_var,
            nestingLevel_classicalJacobiXExpr hn hm1 j]
          omega
        have hlevel_chain :
            nestingLevel (doublingChain .add (.const 0) ((offDiagCols n i).map fun j ↦
              QExpr.binary .mul (.binary .div (.var (.a i j)) (.var (.a i i)))
                (classicalJacobiXExpr n m j))) =
              (m + 1) * (2 + Nat.clog 2 (n - 1)) := by
          rw [nestingLevel_doublingChain_of_uniform .add (.const 0) hne hlevel_off,
            List.length_map, length_offDiagCols]
          ring
        have hsub_ne : r ≠ max
            (nestingLevel (.binary .div (.var (.b i)) (.var (.a i i)) :
              QExpr (ClassicalJacobiVar n)))
            (nestingLevel (doublingChain .add (.const 0) ((offDiagCols n i).map fun j ↦
              QExpr.binary .mul (.binary .div (.var (.a i j)) (.var (.a i i)))
                (classicalJacobiXExpr n m j)))) + 1 := by
          rw [hlevel_chain]
          have h1 : r < (m + 1) * (2 + Nat.clog 2 (n - 1)) := by nlinarith
          simp only [nestingLevel_binary, nestingLevel_var]
          omega
        change e ∈ opSubexprsAtLevel r (.binary .sub
          (.binary .div (.var (.b i)) (.var (.a i i)))
          (doublingChain .add (.const 0) _)) at he
        rcases mem_opSubexprsAtLevel_binary_elim_local hsub_ne he with he_div | he_chain
        · have he_div' : e = .binary .div (.var (.b i)) (.var (.a i i)) :=
            (by simpa [opSubexprsAtLevel_binary, opSubexprsAtLevel_var, nestingLevel_var]
              using he_div : r = 1 ∧ e = .binary .div (.var (.b i)) (.var (.a i i))).2
          subst he_div'
          simp only [classicalJacobiXBoundList, List.mem_append, List.mem_map,
            List.mem_finRange, true_and]
          exact Or.inl (Or.inl ⟨i, rfl⟩)
        · have hge_r : ∀ z ∈ (offDiagCols n i).map (fun j ↦ QExpr.binary .mul
              (.binary .div (.var (.a i j)) (.var (.a i i))) (classicalJacobiXExpr n m j)),
              r ≤ nestingLevel z := by
            intro z hz
            rw [hlevel_off z hz]
            nlinarith
          obtain ⟨z, hz, hez⟩ :=
            mem_opSubexprsAtLevel_doublingChain_of_le .add (.const 0) hne hge_r he_chain
          rcases List.mem_map.mp hz with ⟨j, _, rfl⟩
          have hmul_ne : r ≠ max
              (nestingLevel (.binary .div (.var (.a i j)) (.var (.a i i)) :
                QExpr (ClassicalJacobiVar n)))
              (nestingLevel (classicalJacobiXExpr n m j)) + 1 := by
            rw [nestingLevel_classicalJacobiXExpr hn hm1 j]
            have h1 : r < m * (2 + Nat.clog 2 (n - 1)) + 1 := by nlinarith
            simp only [nestingLevel_binary, nestingLevel_var]
            omega
          rcases mem_opSubexprsAtLevel_binary_elim_local hmul_ne hez with he_aij | he_rec
          · have he_aij' : e = .binary .div (.var (.a i j)) (.var (.a i i)) :=
              (by simpa [opSubexprsAtLevel_binary, opSubexprsAtLevel_var, nestingLevel_var]
                using he_aij : r = 1 ∧ e = .binary .div (.var (.a i j)) (.var (.a i i))).2
            subst he_aij'
            simp only [classicalJacobiXBoundList, List.mem_append, List.mem_flatMap,
              List.mem_map, List.mem_finRange, true_and]
            exact Or.inl (Or.inr ⟨i, j, rfl⟩)
          · exact ih j he_rec

/-- The $Q$-effective implementation of the untruncated conditional-infinite classical Jacobi
$Q$-determinant `classicalJacobiQDet n` is realizable for every matrix order $n \in \mathbb{N}$. -/
theorem isRealizable_classicalJacobiQDet (n : ℕ) : IsRealizable (classicalJacobiQDet n) := by
  classical
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    subst hn
    exact isRealizable_of_I_empty
      (Finset.eq_empty_of_forall_notMem fun i _ ↦ i.elim0)
  · have hI : (classicalJacobiQDet 1).part.I.Nonempty := ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
    refine isRealizable_of_cond2 hI fun r _ ↦ ?_
    let finList : List (QExpr (ClassicalJacobiVar 1)) :=
      opSubexprsAtLevel r (classicalJacobiUExpr 1 1) ++
        opSubexprsAtLevel r (classicalJacobiUExpr 1 2) ++
        opSubexprsAtLevel r (classicalJacobiXExpr 1 1 0)
    refine finList.toFinset.finite_toSet.subset ?_
    rintro e ⟨i, _, m, w, hbranch, he⟩
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    simp only [Finset.mem_coe, List.mem_toFinset, finList, List.mem_append]
    simp only [classicalJacobiQDet, Option.some.injEq] at hbranch
    rcases hbranch with rfl | rfl
    · cases m with
      | zero => exact Or.inl (Or.inl he)
      | succ m' =>
          rw [classicalJacobiUExpr_one_stabilizes m'] at he
          exact Or.inl (Or.inr he)
    · rw [classicalJacobiXExpr_one_stabilizes m] at he
      exact Or.inr he
  · have hI : (classicalJacobiQDet n).part.I.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    refine isRealizable_of_cond2 hI fun r hr ↦ ?_
    let finList : List (QExpr (ClassicalJacobiVar n)) :=
      classicalJacobiXBoundList n r ++
        (List.range r).flatMap (fun m ↦ opSubexprsAtLevel r (classicalJacobiUExpr n (m + 1)))
    refine finList.toFinset.finite_toSet.subset ?_
    rintro e ⟨i, _, m, w, hbranch, he⟩
    simp only [Finset.mem_coe, List.mem_toFinset, finList, List.mem_append]
    simp only [classicalJacobiQDet, Option.some.injEq] at hbranch
    rcases hbranch with rfl | rfl
    · by_cases hmr : m < r
      · right; exact List.mem_flatMap.mpr ⟨m, List.mem_range.mpr hmr, he⟩
      · left
        let cellFn : Fin n → QExpr (ClassicalJacobiVar n) := fun j ↦
          .binary .lt (.unary .abs (.binary .sub
            (classicalJacobiXExpr n (m + 1) j) (classicalJacobiXExpr n m j))) (.var .eps)
        have hne : ((List.finRange n).map cellFn) ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          simp only [List.length_map, List.length_finRange, List.length_nil] at hlen
          omega
        have hstep : 2 ≤ 2 + Nat.clog 2 (n - 1) := by omega
        have h2m : 2 * (m + 1) ≤ (m + 1) * (2 + Nat.clog 2 (n - 1)) := by
          rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left (m + 1) hstep
        have hge : ∀ z ∈ (List.finRange n).map cellFn, r ≤ nestingLevel z := by
          intro z hz
          rcases List.mem_map.mp hz with ⟨j, _, rfl⟩
          have hj := nestingLevel_classicalJacobiXExpr hn2 (k := m + 1) (by omega) j
          simp only [cellFn, nestingLevel_binary, nestingLevel_unary, hj]
          omega
        obtain ⟨z, hz, hez⟩ :=
          mem_opSubexprsAtLevel_doublingChain_of_le .and (.boolConst true) hne hge he
        rcases List.mem_map.mp hz with ⟨j, _, rfl⟩
        have hj := nestingLevel_classicalJacobiXExpr hn2 (k := m + 1) (by omega) j
        have hlt_ne : r ≠ max
            (nestingLevel (.unary .abs (.binary .sub
              (classicalJacobiXExpr n (m + 1) j) (classicalJacobiXExpr n m j))))
            (nestingLevel (.var .eps : QExpr (ClassicalJacobiVar n))) + 1 := by
          simp only [nestingLevel_unary, nestingLevel_binary, nestingLevel_var, hj]
          omega
        rcases mem_opSubexprsAtLevel_binary_elim_local hlt_ne hez with he_abs | he_eps
        · have habs_ne : r ≠ nestingLevel (.binary .sub
              (classicalJacobiXExpr n (m + 1) j) (classicalJacobiXExpr n m j)) + 1 := by
            simp only [nestingLevel_binary, hj]
            omega
          have he_sub := mem_opSubexprsAtLevel_unary_elim_local habs_ne he_abs
          have hsub_ne : r ≠ max (nestingLevel (classicalJacobiXExpr n (m + 1) j))
              (nestingLevel (classicalJacobiXExpr n m j)) + 1 := by
            rw [hj]; omega
          rcases mem_opSubexprsAtLevel_binary_elim_local hsub_ne he_sub with he1 | he0
          · exact mem_classicalJacobiXBoundList hn2 hr (m + 1) j he1
          · exact mem_classicalJacobiXBoundList hn2 hr m j he0
        · simp at he_eps
    · exact Or.inl (mem_classicalJacobiXBoundList hn2 hr (m + 1) i he)

/-- Concrete joint non-vacuity of syntactic well-typedness, realizability, exact height
($D = 9$), and end-to-end semantic evaluation (`11 / 12`, within `(1 / 3) ^ 2` of the exact
solution `(1, 1)^T`) for `classicalJacobiQDet 2` on the $2 \times 2$ strictly diagonally dominant
system `jacobiExample2x2Matrix` $\vec{x} = (5, 4)^T$ with $\vec{x}^0 = (0, 0)^T$ and
$\epsilon = 1 / 2$. -/
theorem classicalJacobiQDet_jacobiExample2x2_joint_nonvacuous (i : Fin 2) :
    (classicalJacobiQDet 2).IsWellTyped ∧
      IsRealizable (classicalJacobiQDet 2) ∧
      algHeight (classicalJacobiQDet 2) ParamTuple.empty (fun _ ↦ 1) = 9 ∧
      (classicalJacobiQDet 2).evalReal ParamTuple.empty
        (classicalJacobiInterp jacobiExample2x2Matrix jacobiExample2x2Rhs 0 (1 / 2)) i =
        some (11 / 12) ∧
      |(11 / 12 : ℝ) - 1| ≤ (1 / 3 : ℝ) ^ 2 := by
  have hErase0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have hErase1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hIter1 : ∀ j : Fin 2,
      classicalJacobiIter jacobiExample2x2Matrix jacobiExample2x2Rhs 0 1 j =
        if j = 0 then 5 / 4 else 4 / 3 := by
    intro j
    dsimp [classicalJacobiIter, classicalJacobiStep]
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · simp [hErase0, jacobiExample2x2Matrix, jacobiExample2x2Rhs]
    · simp [hErase1, jacobiExample2x2Matrix, jacobiExample2x2Rhs]
  have hIter2 : ∀ j : Fin 2,
      classicalJacobiIter jacobiExample2x2Matrix jacobiExample2x2Rhs 0 2 j = 11 / 12 := by
    intro j
    change classicalJacobiStep jacobiExample2x2Matrix jacobiExample2x2Rhs
      (classicalJacobiIter jacobiExample2x2Matrix jacobiExample2x2Rhs 0 1) j = 11 / 12
    dsimp [classicalJacobiStep]
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rw [hErase0, Finset.sum_singleton, hIter1 1]
      simp [jacobiExample2x2Matrix, jacobiExample2x2Rhs]; norm_num
    · rw [hErase1, Finset.sum_singleton, hIter1 0]
      simp [jacobiExample2x2Matrix, jacobiExample2x2Rhs]; norm_num
  have hStop2 :
      classicalJacobiStop jacobiExample2x2Matrix jacobiExample2x2Rhs 0 (1 / 2) 2 := by
    intro j
    fin_cases j <;> simp [hIter1, hIter2] <;> norm_num
  have hPrev : ∀ m < 1,
      ¬ classicalJacobiStop jacobiExample2x2Matrix jacobiExample2x2Rhs 0 (1 / 2) (m + 1) := by
    intro m hm hStop1
    have hm0 : m = 0 := by omega
    subst hm0
    have h0 := hStop1 0
    change |classicalJacobiIter jacobiExample2x2Matrix jacobiExample2x2Rhs 0 1 0 -
      (0 : Fin 2 → ℝ) 0| < 1 / 2 at h0
    rw [hIter1 0] at h0
    norm_num at h0
  have hHeight : algHeight (classicalJacobiQDet 2) ParamTuple.empty (fun _ ↦ 1) = 9 := by
    have h := algHeight_classicalJacobiQDet (by decide : 2 ≤ 2) (n0 := 2) (by decide)
    norm_num at h
    exact h
  have hEval := evalReal_classicalJacobiQDet_of_first jacobiExample2x2Matrix
    jacobiExample2x2Rhs 0 (1 / 2) isStrictlyDiagDominant_jacobiExample2x2Matrix.diag_ne_zero
    1 hStop2 hPrev i
  rw [hIter2 i] at hEval
  exact ⟨isWellTyped_classicalJacobiQDet 2, isRealizable_classicalJacobiQDet 2, hHeight, hEval,
    by simpa [hIter2 i] using classicalJacobiIter_jacobiExample2x2_error_le 2 i⟩

/-! ### Subsection 5.3: Dynamic Characteristics of $Q$-Effective Programs ($S$ and $E$) -/

/-- Program acceleration (speedup) $S = T_1 / T_p$, where $T_1$ is the single-core execution time
and $T_p$ is the execution time on $p$ computational cores. -/
noncomputable def programAcceleration (T1 Tp : ℝ) : ℝ := T1 / Tp

/-- Program effectiveness (efficiency) $E = S / p$, where $S$ is the program acceleration and $p$
is the number of computational cores used. -/
noncomputable def programEffectiveness (S : ℝ) (p : ℕ) : ℝ := S / (p : ℝ)

/-- Definitional unfolding lemma for `programAcceleration`. -/
theorem programAcceleration_def (T1 Tp : ℝ) : programAcceleration T1 Tp = T1 / Tp := rfl
/-- Definitional unfolding lemma for `programEffectiveness`. -/
theorem programEffectiveness_def (S : ℝ) (p : ℕ) : programEffectiveness S p = S / (p : ℝ) := rfl

/-- Combined formula $E = T_1 / (p T_p)$ expressing program effectiveness directly in terms of
$T_1$, $T_p$, and the core count $p$. -/
theorem programEffectiveness_programAcceleration (T1 Tp : ℝ) (p : ℕ) :
    programEffectiveness (programAcceleration T1 Tp) p = T1 / ((p : ℝ) * Tp) := by
  unfold programEffectiveness programAcceleration; rw [div_div, mul_comm]

@[simp, grind =] theorem programAcceleration_self {T1 : ℝ} (hT1 : T1 ≠ 0) :
    programAcceleration T1 T1 = 1 := div_self hT1

/-- On a single computational core ($p = 1$, $T_1 \ne 0$), the program effectiveness equals $1$. -/
@[grind =] theorem programEffectiveness_one_core {T1 : ℝ} (hT1 : T1 ≠ 0) :
    programEffectiveness (programAcceleration T1 T1) 1 = 1 := by
  simp [programEffectiveness, programAcceleration_self hT1]

/-- Under ideal linear speedup $T_p = T_1 / p$ ($T_1 \ne 0$, $p \ge 1$), the program acceleration
is $S = p$ and the program effectiveness is $E = 1$. -/
theorem programAcceleration_and_effectiveness_ideal {T1 : ℝ} {p : ℕ}
    (hT1 : T1 ≠ 0) (hp : 1 ≤ p) :
    programAcceleration T1 (T1 / (p : ℝ)) = (p : ℝ) ∧
      programEffectiveness (programAcceleration T1 (T1 / (p : ℝ))) p = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS : programAcceleration T1 (T1 / (p : ℝ)) = (p : ℝ) := by
    unfold programAcceleration; rw [div_div_eq_mul_div, mul_div_cancel_left₀ (p : ℝ) hT1]
  refine ⟨hS, ?_⟩
  rw [hS, programEffectiveness, div_self hp0]

/-- Equivalence between effectiveness bounded by $1$ ($E \le 1$), sublinear acceleration
($S \le p$), and the parallel work bound $T_1 \le p T_p$ for $T_p > 0$ and $p \ge 1$. -/
theorem programEffectiveness_le_one_iff {T1 Tp : ℝ} {p : ℕ} (hTp : 0 < Tp) (hp : 1 ≤ p) :
    (programEffectiveness (programAcceleration T1 Tp) p ≤ 1 ↔
      programAcceleration T1 Tp ≤ (p : ℝ)) ∧
    (programAcceleration T1 Tp ≤ (p : ℝ) ↔ T1 ≤ (p : ℝ) * Tp) := by
  have hpPos : 0 < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold programEffectiveness programAcceleration
  exact ⟨div_le_one hpPos, div_le_iff₀ hTp⟩

/-! ### Section 6: Application of $Q$-Effective Programming in the Broad Sense -/

/-- Problem specification for $Q$-effective programming in the broad sense: a finite set of
available numerical methods $\mathcal{M}$, a finite class of numerical algorithms $\mathcal{A}(M)$
for each $M \in \mathcal{M}$, a realization map assigning to each algorithm its $Q$-determinant
representation, a dimension parameter tuple $\bar{N}$, and a stopping-index assignment. -/
structure BroadSenseProblem (Method Alg : Type*) (k m : ℕ) (B : Type*) where
  /-- Finite set of numerical methods $\mathcal{M}$. -/
  methods : Finset Method
  /-- Finite class of numerical algorithms $\mathcal{A}(M)$ for each $M \in \mathcal{M}$. -/
  algClass : Method → Finset Alg
  /-- Realization of each algorithm as a `QDeterminantRep`. -/
  qdet : Alg → QDeterminantRep k m B
  /-- Dimension parameter tuple $\bar{N}$. -/
  nbar : ParamTuple k
  /-- Stopping-index assignment for conditional-infinite outputs. -/
  stopIdx : Fin m → ℕ

/-- Two-level minimum-height algorithm selection for a `BroadSenseProblem`:
1. $A^*(M) \in \mathcal{A}(M)$ minimizing `algHeight (P.qdet A) P.nbar P.stopIdx` within
   $\mathcal{A}(M)$ for each $M \in \mathcal{M}$;
2. $M^* \in \mathcal{M}$ minimizing `algHeight (P.qdet (bestAlgInMethod M)) P.nbar P.stopIdx`
   across all $M \in \mathcal{M}$. -/
structure BroadSenseSelection {Method Alg : Type*} {k m : ℕ} {B : Type*}
    (P : BroadSenseProblem Method Alg k m B) where
  /-- Representative algorithm $A^*(M)$ selected for each method $M$. -/
  bestAlgInMethod : Method → Alg
  /-- For every $M \in \mathcal{M}$, $A^*(M) \in \mathcal{A}(M)$. -/
  bestAlgInMethod_mem : ∀ M ∈ P.methods, bestAlgInMethod M ∈ P.algClass M
  /-- For every $M \in \mathcal{M}$, $A^*(M)$ achieves the minimum `algHeight` in
  $\mathcal{A}(M)$. -/
  bestAlgInMethod_min : ∀ M ∈ P.methods, ∀ A ∈ P.algClass M,
    algHeight (P.qdet (bestAlgInMethod M)) P.nbar P.stopIdx ≤
      algHeight (P.qdet A) P.nbar P.stopIdx
  /-- Optimal method $M^* \in \mathcal{M}$. -/
  bestMethod : Method
  /-- The selected method $M^*$ belongs to $\mathcal{M}$. -/
  bestMethod_mem : bestMethod ∈ P.methods
  /-- The selected method $M^*$ minimizes `algHeight (P.qdet (bestAlgInMethod M))` over all
  $M \in \mathcal{M}$. -/
  bestMethod_min : ∀ M ∈ P.methods,
    algHeight (P.qdet (bestAlgInMethod bestMethod)) P.nbar P.stopIdx ≤
      algHeight (P.qdet (bestAlgInMethod M)) P.nbar P.stopIdx

/-- The globally selected algorithm $A = A^*(M^*)$ produced by two-level broad-sense selection. -/
def BroadSenseSelection.selectedAlg {Method Alg : Type*} {k m : ℕ} {B : Type*}
    {P : BroadSenseProblem Method Alg k m B} (sel : BroadSenseSelection P) : Alg :=
  sel.bestAlgInMethod sel.bestMethod

/-- The selected algorithm $A = A^*(M^*)$ belongs to the algorithm class $\mathcal{A}(M^*)$ of the
optimal method $M^* \in \mathcal{M}$. -/
theorem BroadSenseSelection.selectedAlg_mem {Method Alg : Type*} {k m : ℕ} {B : Type*}
    {P : BroadSenseProblem Method Alg k m B} (sel : BroadSenseSelection P) :
    sel.selectedAlg ∈ P.algClass sel.bestMethod :=
  sel.bestAlgInMethod_mem sel.bestMethod sel.bestMethod_mem

/-- Global height optimality of $Q$-effective programming in the broad sense: the two-stage
selected algorithm $A = A^*(M^*)$ achieves the minimum `algHeight` across all algorithms in all
method classes $\bigcup_{M \in \mathcal{M}} \mathcal{A}(M)$. -/
theorem broadSenseHeightMinimization {Method Alg : Type*} {k m : ℕ} {B : Type*}
    {P : BroadSenseProblem Method Alg k m B} (sel : BroadSenseSelection P)
    {M : Method} (hM : M ∈ P.methods) {A : Alg} (hA : A ∈ P.algClass M) :
    algHeight (P.qdet sel.selectedAlg) P.nbar P.stopIdx ≤
      algHeight (P.qdet A) P.nbar P.stopIdx :=
  le_trans (sel.bestMethod_min M hM) (sel.bestAlgInMethod_min M hM A hA)

/-- Existence of a two-level minimum-height broad-sense selection whenever the finite set of
methods $\mathcal{M}$ is nonempty and each algorithm class $\mathcal{A}(M)$ ($M \in \mathcal{M}$)
is nonempty. -/
theorem exists_broadSenseSelection {Method Alg : Type*} {k m : ℕ} {B : Type*}
    (P : BroadSenseProblem Method Alg k m B)
    (hMethods : P.methods.Nonempty) (hClasses : ∀ M ∈ P.methods, (P.algClass M).Nonempty) :
    Nonempty (BroadSenseSelection P) := by
  classical
  have ⟨M₀, hM₀⟩ := hMethods
  have ⟨A₀, _⟩ := hClasses M₀ hM₀
  let heightOf : Alg → ℕ := fun A ↦ algHeight (P.qdet A) P.nbar P.stopIdx
  have hBestAlg : ∀ M : Method, ∃ A : Alg, M ∈ P.methods →
      A ∈ P.algClass M ∧ ∀ A' ∈ P.algClass M, heightOf A ≤ heightOf A' := by
    intro M
    by_cases hM : M ∈ P.methods
    · obtain ⟨A, hA_mem, hA_min⟩ :=
        Finset.exists_min_image (P.algClass M) heightOf (hClasses M hM)
      exact ⟨A, fun _ ↦ ⟨hA_mem, hA_min⟩⟩
    · exact ⟨A₀, fun h ↦ (hM h).elim⟩
  choose bestAlg hBestAlgSpec using hBestAlg
  obtain ⟨MStar, hMStar_mem, hMStar_min⟩ :=
    Finset.exists_min_image P.methods (fun M ↦ heightOf (bestAlg M)) hMethods
  exact ⟨{
    bestAlgInMethod := bestAlg
    bestAlgInMethod_mem := fun M hM ↦ (hBestAlgSpec M hM).1
    bestAlgInMethod_min := fun M hM ↦ (hBestAlgSpec M hM).2
    bestMethod := MStar
    bestMethod_mem := hMStar_mem
    bestMethod_min := hMStar_min
  }⟩

/-- Broad-sense algorithm-selection problem for dense $n \times k$ by $k \times m$ matrix
multiplication directly over `QDeterminantRep 0 (n * m) (MatMulVar n k m)`, comparing sequential
accumulation (`false`, class `{matMulSeqQDet n k m}`) against associative tree accumulation (`true`,
class `{matMulSeqQDet n k m, matMulDoublingQDet n k m}`). -/
noncomputable def matMulBroadSenseProblem (n k m : ℕ) :
    BroadSenseProblem Bool (QDeterminantRep 0 (n * m) (MatMulVar n k m))
      0 (n * m) (MatMulVar n k m) := by
  classical
  exact {
    methods := ({false, true} : Finset Bool)
    algClass := fun useDoubling ↦
      if useDoubling then {matMulSeqQDet n k m, matMulDoublingQDet n k m}
      else {matMulSeqQDet n k m}
    qdet := id
    nbar := ParamTuple.empty
    stopIdx := fun _ ↦ 0
  }

/-- Concrete non-degenerate two-level `BroadSenseSelection` instance for dense matrix
multiplication ($n, m \ge 1$, $k \ge 4$) optimizing genuine `algHeight` over
`{matMulSeqQDet n k m, matMulDoublingQDet n k m}`, selecting `matMulDoublingQDet n k m`. -/
noncomputable def matMulBroadSenseSelection {n k m : ℕ}
    (hn : 1 ≤ n) (hk : 4 ≤ k) (hm : 1 ≤ m) :
    BroadSenseSelection (matMulBroadSenseProblem n k m) where
  bestAlgInMethod := fun useDoubling ↦
    if useDoubling then matMulDoublingQDet n k m else matMulSeqQDet n k m
  bestAlgInMethod_mem := by
    classical
    intro M _; cases M <;> simp [matMulBroadSenseProblem]
  bestAlgInMethod_min := by
    classical
    intro M _ A hA
    have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 4) hk
    have hle : algHeight (matMulDoublingQDet n k m) ParamTuple.empty (fun _ ↦ 0) ≤
        algHeight (matMulSeqQDet n k m) ParamTuple.empty (fun _ ↦ 0) := by
      rw [algHeight_matMulDoublingQDet hn hk1 hm (fun _ ↦ 0),
        algHeight_matMulSeqQDet hn hk1 hm (fun _ ↦ 0)]
      exact le_of_lt (matMulDoublingHeight_lt_matMulSeqHeight hk)
    cases M with
    | false =>
        simp only [matMulBroadSenseProblem, Bool.false_eq_true, ↓reduceIte,
          Finset.mem_singleton] at hA
        subst hA; exact le_rfl
    | true =>
        simp only [matMulBroadSenseProblem, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at hA
        rcases hA with rfl | rfl
        · exact hle
        · exact le_rfl
  bestMethod := true
  bestMethod_mem := by simp [matMulBroadSenseProblem]
  bestMethod_min := by
    intro M _
    have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 4) hk
    have hle : algHeight (matMulDoublingQDet n k m) ParamTuple.empty (fun _ ↦ 0) ≤
        algHeight (matMulSeqQDet n k m) ParamTuple.empty (fun _ ↦ 0) := by
      rw [algHeight_matMulDoublingQDet hn hk1 hm (fun _ ↦ 0),
        algHeight_matMulSeqQDet hn hk1 hm (fun _ ↦ 0)]
      exact le_of_lt (matMulDoublingHeight_lt_matMulSeqHeight hk)
    cases M with
    | false => exact hle
    | true => exact le_rfl

/-- Two-level broad-sense selection `matMulBroadSenseSelection` selects the doubling-scheme dense
matrix multiplication $Q$-determinant `matMulDoublingQDet n k m`. -/
@[simp] theorem matMulBroadSenseSelection_selectedAlg {n k m : ℕ}
    (hn : 1 ≤ n) (hk : 4 ≤ k) (hm : 1 ≤ m) :
    (matMulBroadSenseSelection hn hk hm).selectedAlg = matMulDoublingQDet n k m := rfl

/-- For all matrix dimensions $n, m \ge 1$ and inner dimension $k \ge 4$, the $Q$-determinant
selected by `matMulBroadSenseSelection` has strictly smaller `algHeight` than `matMulSeqQDet`. -/
theorem matMulBroadSenseSelection_height_lt_seq {n k m : ℕ}
    (hn : 1 ≤ n) (hk : 4 ≤ k) (hm : 1 ≤ m) :
    algHeight (matMulBroadSenseSelection hn hk hm).selectedAlg ParamTuple.empty (fun _ ↦ 0) <
      algHeight (matMulSeqQDet n k m) ParamTuple.empty (fun _ ↦ 0) := by
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 4) hk
  rw [matMulBroadSenseSelection_selectedAlg,
    algHeight_matMulDoublingQDet hn hk1 hm (fun _ ↦ 0),
    algHeight_matMulSeqQDet hn hk1 hm (fun _ ↦ 0)]
  exact matMulDoublingHeight_lt_matMulSeqHeight hk

end Papers.arxiv_2207_11915

end
