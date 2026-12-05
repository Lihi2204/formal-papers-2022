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
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2207_11915.QDeterminant
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Gauss--Jordan Method: Elimination, Syntactic Terms, and Branch Conditions

Formalizes Subsections 3.2.1–3.2.3 of Valentina N. Aleeva and Rifkhat Zh. Aleev,
*"Parallelism Resource of Numerical Algorithms. Version 1"* (`arXiv:2207.11915v1`), under standard
Lean axioms: Gauss--Jordan elimination $\mathcal{G}$ on $n \times (n + 1)$ augmented matrices,
unique permutation branch existence when $\det A \ne 0$, syntactically well-typed expressions
(`gaussJordanExprAux`, `gaussJordanWExpr`, $T^w \in \{3n - 2, 3n\}$), recurrence $m_n(k)$
($m_n(n - 1) = 2$), staged 3-round conjunctive doubling logical conditions `gaussJordanUExpr`
($T^{u_\sigma} \le T^{u_{p_0}} = 3n - 1$), semantic equivalence, distinctness of branch
expressions, and the unreduced-$L_{j_l}$ counterexample. The $Q$-determinant representation and
parallelism-resource bounds appear in `Papers.«arxiv-2207.11915».GaussJordanQDet`.

## Main declarations

* `Papers.«arxiv-2207.11915».gaussJordanRun`, `gaussJordanRun_correct`,
  `gaussJordanSolution_mulVec`: step-by-step elimination and correctness $A \vec{x} = \vec{b}$.
* `Papers.«arxiv-2207.11915».gaussJordanBranchCondition`,
  `gaussJordanBranchCondition_unique`, `exists_gaussJordanBranchCondition_of_det_ne_zero`:
  branch uniqueness and existence of a unique pivot permutation whenever $\det A \ne 0$.
* `Papers.«arxiv-2207.11915».gaussJordanExprAux`, `gaussJordanWExpr`,
  `nestingLevel_gaussJordanExprAux`, `isRealExpr_gaussJordanWExpr`, `evalReal_gaussJordanWExpr`,
  `gaussJordanWExpr_injective`: syntactic matrix/output terms, typing, evaluation, and injectivity.
* `Papers.«arxiv-2207.11915».gaussJordanM`, `gaussJordanUExpr`, `isBoolExpr_gaussJordanUExpr`,
  `nestingLevel_gaussJordanUExpr_reversePerm`, `nestingLevel_gaussJordanUExpr_le`,
  `evalBool_gaussJordanUExpr_eq_some_true_iff`, `gaussJordanUExpr_injective`,
  `lemma3_unreduced_Lj_counterexample`: recurrence $m_n(k)$, staged logical conditions, typing,
  nesting-level bounds, semantic equivalence, injectivity, and unreduced-$L_{j_l}$ counterexample.

## Source correspondence

* Section 3, Subsection 3.2 (`\label{sss:G}`, `\label{f:nl}`, `\label{f:w}`, `\label{uiGJ}`,
  `\label{l:g1}`, lines 702–965 of `AleevaAleevV1.tex`).
-/

@[expose] public section

namespace Papers.arxiv_2207_11915

open scoped BigOperators

section
variable {n : ℕ}

/-! ### Subsection 3.2.1: Step-by-Step Gauss--Jordan Elimination ($\mathcal{G}$) -/

/-- An $n \times (n + 1)$ augmented matrix $\bar{A} = [a_{ij}]$. -/
abbrev AugMatrix (n : ℕ) : Type := Fin n → Fin (n + 1) → ℝ
/-- Augmented matrix $\bar{A} = [A \mid \vec{b}]$. -/
def augMatrixOfSystem (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : AugMatrix n :=
  fun i j ↦ Fin.lastCases (b i) (fun j' ↦ A i j') j
@[simp, grind =] theorem augMatrixOfSystem_castSucc (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i j : Fin n) : augMatrixOfSystem A b i (Fin.castSucc j) = A i j := by simp [augMatrixOfSystem]
@[simp, grind =] theorem augMatrixOfSystem_last (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i : Fin n) : augMatrixOfSystem A b i (Fin.last n) = b i := by simp [augMatrixOfSystem]
/-- Vector $\vec{x} \in \mathbb{R}^n$ satisfies the augmented system $M$. -/
def augMatrixSatisfies (M : AugMatrix n) (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ∑ j : Fin n, M i (Fin.castSucc j) * x j = M i (Fin.last n)
@[simp, grind =] theorem augMatrixSatisfies_augMatrixOfSystem_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : Fin n → ℝ) : augMatrixSatisfies (augMatrixOfSystem A b) x ↔ Matrix.mulVec A x = b := by
  simp [augMatrixSatisfies, funext_iff, Matrix.mulVec, dotProduct]

/-- Single step of $\mathcal{G}$ with pivot row $k$ and column $j_k$. -/
noncomputable def gaussJordanStep (M : AugMatrix n) (k jk : Fin n) : AugMatrix n :=
  fun i j ↦ if i = k then M k j / M k (Fin.castSucc jk)
    else M i j - (M k j / M k (Fin.castSucc jk)) * M i (Fin.castSucc jk)
@[simp, grind =] theorem gaussJordanStep_pivot_row (M : AugMatrix n) (k jk : Fin n)
    (j : Fin (n + 1)) : gaussJordanStep M k jk k j = M k j / M k (Fin.castSucc jk) := by
  simp [gaussJordanStep]
/-- Non-pivot row formula for `gaussJordanStep`. -/
theorem gaussJordanStep_other_row (M : AugMatrix n) (k jk i : Fin n) (hi : i ≠ k)
    (j : Fin (n + 1)) : gaussJordanStep M k jk i j =
      M i j - (M k j / M k (Fin.castSucc jk)) * M i (Fin.castSucc jk) := by
  simp [gaussJordanStep, hi]
/-- Pivot-column formula after one Gauss--Jordan step with nonzero pivot. -/
theorem gaussJordanStep_pivot_col (M : AugMatrix n) (k jk i : Fin n)
    (hpiv : M k (Fin.castSucc jk) ≠ 0) :
    gaussJordanStep M k jk i (Fin.castSucc jk) = if i = k then 1 else 0 := by
  by_cases hi : i = k <;> simp [gaussJordanStep, hi, div_self hpiv]
/-- A column $c$ whose pivot-row entry vanishes is unchanged by `gaussJordanStep`. -/
theorem gaussJordanStep_col_of_pivot_row_zero (M : AugMatrix n) (k jk : Fin n) (c : Fin (n + 1))
    (hc : M k c = 0) (i : Fin n) : gaussJordanStep M k jk i c = M i c := by
  by_cases hi : i = k <;> simp [gaussJordanStep, hi, hc]
/-- One step with a nonzero pivot preserves the solution set. -/
theorem augMatrixSatisfies_gaussJordanStep_iff (M : AugMatrix n) (k jk : Fin n)
    (hpiv : M k (Fin.castSucc jk) ≠ 0) (x : Fin n → ℝ) :
    augMatrixSatisfies (gaussJordanStep M k jk) x ↔ augMatrixSatisfies M x := by
  have hrow (i : Fin n) : (∑ j : Fin n, (M i (Fin.castSucc j) -
      M k (Fin.castSucc j) / M k (Fin.castSucc jk) * M i (Fin.castSucc jk)) * x j) =
      (∑ j : Fin n, M i (Fin.castSucc j) * x j) - (∑ j : Fin n, M k (Fin.castSucc j) * x j) /
        M k (Fin.castSucc jk) * M i (Fin.castSucc jk) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, div_eq_inv_mul,
      mul_right_comm _ (M i (Fin.castSucc jk)), ← Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
    ring
  refine ⟨fun hM' i ↦ ?_, fun hM i ↦ ?_⟩
  · have hk := mul_left_cancel₀ (inv_ne_zero hpiv) (by
      simpa [gaussJordanStep_pivot_row, div_eq_inv_mul, mul_assoc, ← Finset.mul_sum] using hM' k)
    by_cases hi : i = k; · exact hi ▸ hk
    · have := hM' i; simp only [gaussJordanStep_other_row M k jk i hi, hrow, hk] at this; linarith
  · by_cases hi : i = k
    · simp [hi, gaussJordanStep_pivot_row, div_eq_inv_mul, mul_assoc, ← Finset.mul_sum, hM k]
    · simp [gaussJordanStep_other_row M k jk i hi, hrow, hM i, hM k]

/-- First $m$ steps ($m \le n$) of the Gauss--Jordan method $\mathcal{G}$. -/
noncomputable def gaussJordanStepsAux (M : AugMatrix n) (jSeq : Fin n → Fin n) :
    (m : ℕ) → m ≤ n → AugMatrix n
  | 0, _ => M
  | m + 1, hm =>
      gaussJordanStep (gaussJordanStepsAux M jSeq m (Nat.le_of_succ_le hm)) ⟨m, hm⟩ (jSeq ⟨m, hm⟩)
/-- Step-$(m + 1)$ unfolding equation for `gaussJordanStepsAux`. -/
theorem gaussJordanStepsAux_succ (M : AugMatrix n) (jSeq : Fin n → Fin n) (m : ℕ)
    (hm : m + 1 ≤ n) : gaussJordanStepsAux M jSeq (m + 1) hm =
      gaussJordanStep (gaussJordanStepsAux M jSeq m (Nat.le_of_succ_le hm))
        ⟨m, hm⟩ (jSeq ⟨m, hm⟩) := rfl
/-- Agreement of `gaussJordanStepsAux` on pivot sequences matching below step $m$. -/
theorem gaussJordanStepsAux_congr (M : AugMatrix n) (jSeq₁ jSeq₂ : Fin n → Fin n) :
    ∀ (m : ℕ) (hm : m ≤ n), (∀ r : Fin n, r.1 < m → jSeq₁ r = jSeq₂ r) →
      gaussJordanStepsAux M jSeq₁ m hm = gaussJordanStepsAux M jSeq₂ m hm
  | 0, _, _ => rfl
  | m + 1, hm, hEq => by
      simp only [gaussJordanStepsAux_succ]
      rw [gaussJordanStepsAux_congr M jSeq₁ jSeq₂ m (Nat.le_of_succ_le hm)
        (fun r hr ↦ hEq r (Nat.lt_succ_of_lt hr)), hEq ⟨m, hm⟩ (Nat.lt_succ_self m)]
/-- Pivot entry at $0$-indexed step $r$ along `jSeq`. -/
noncomputable def gaussJordanPivotAt (M : AugMatrix n) (jSeq : Fin n → Fin n) (r : Fin n) : ℝ :=
  gaussJordanStepsAux M jSeq r.1 (Nat.le_of_lt r.2) r (Fin.castSucc (jSeq r))
/-- Solution-set preservation across $m$ steps with nonzero pivots. -/
theorem augMatrixSatisfies_gaussJordanStepsAux_iff (M : AugMatrix n) (jSeq : Fin n → Fin n)
    (x : Fin n → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ n), (∀ r : Fin n, r.1 < m → gaussJordanPivotAt M jSeq r ≠ 0) →
      (augMatrixSatisfies (gaussJordanStepsAux M jSeq m hm) x ↔ augMatrixSatisfies M x)
  | 0, _, _ => Iff.rfl
  | m + 1, hm, hpiv => by
      rw [gaussJordanStepsAux_succ, augMatrixSatisfies_gaussJordanStep_iff _ ⟨m, hm⟩
        (jSeq ⟨m, hm⟩) (hpiv ⟨m, hm⟩ (Nat.lt_succ_self m)) x]
      exact augMatrixSatisfies_gaussJordanStepsAux_iff M jSeq x m _ fun r hr ↦ hpiv r (by omega)
/-- Unit-column invariant after $m$ steps: column $j_r$ ($r < m$) is the $r$-th unit vector. -/
theorem gaussJordanStepsAux_unit_cols (M : AugMatrix n) (jSeq : Fin n → Fin n) :
    ∀ (m : ℕ) (hm : m ≤ n), (∀ r : Fin n, r.1 < m → gaussJordanPivotAt M jSeq r ≠ 0) →
      ∀ (r : Fin n), r.1 < m → ∀ (i : Fin n),
        gaussJordanStepsAux M jSeq m hm i (Fin.castSucc (jSeq r)) = if i = r then 1 else 0
  | 0, _, _, r, hr, _ => absurd hr (Nat.not_lt_zero r.1)
  | m + 1, hm, hpiv, r, hr, i => by
      rw [gaussJordanStepsAux_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
      · have hIH := gaussJordanStepsAux_unit_cols M jSeq m (Nat.le_of_succ_le hm)
          (fun s hs ↦ hpiv s (Nat.lt_succ_of_lt hs)) r hlt
        rw [gaussJordanStep_col_of_pivot_row_zero _ ⟨m, hm⟩ _ _ ((hIH ⟨m, hm⟩).trans
          (ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_gt hlt))) i, hIH i]
      · obtain rfl : r = ⟨m, hm⟩ := Fin.ext heq
        exact gaussJordanStep_pivot_col _ ⟨m, hm⟩ (jSeq ⟨m, hm⟩) i
          (hpiv ⟨m, hm⟩ (Nat.lt_succ_self m))

/-- Complete $n$-step elimination $\mathcal{G}$ along `jSeq`. -/
noncomputable def gaussJordanRun (M : AugMatrix n) (jSeq : Fin n → Fin n) : AugMatrix n :=
  gaussJordanStepsAux M jSeq n le_rfl
/-- Column $j_r$ is the $r$-th unit column after `gaussJordanRun`. -/
theorem gaussJordanRun_pivot_col (M : AugMatrix n) (jSeq : Fin n → Fin n)
    (hpiv : ∀ r : Fin n, gaussJordanPivotAt M jSeq r ≠ 0) (r i : Fin n) :
    gaussJordanRun M jSeq i (Fin.castSucc (jSeq r)) = if i = r then 1 else 0 :=
  gaussJordanStepsAux_unit_cols M jSeq n le_rfl (fun s _ ↦ hpiv s) r r.2 i
/-- After $n$ steps with nonzero pivots, $a_{i, j_i}^{j_1 \dots j_n} = 1$. -/
@[simp, grind =] theorem gaussJordanRun_unit_entry (M : AugMatrix n) (jSeq : Fin n → Fin n)
    (hpiv : ∀ r : Fin n, gaussJordanPivotAt M jSeq r ≠ 0) (i : Fin n) :
    gaussJordanRun M jSeq i (Fin.castSucc (jSeq i)) = 1 := by
  rw [gaussJordanRun_pivot_col M jSeq hpiv i i]; simp
/-- After $n$ steps along $\sigma$ with nonzero pivots, $a_{i, j}^{j_1 \dots j_n} = 0$ for
$j \ne \sigma(i)$. -/
theorem gaussJordanRun_zero_entry (M : AugMatrix n) (σ : Equiv.Perm (Fin n))
    (hpiv : ∀ r : Fin n, gaussJordanPivotAt M σ r ≠ 0) (i j : Fin n) (hij : j ≠ σ i) :
    gaussJordanRun M σ i (Fin.castSucc j) = 0 := by
  have hj : j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
  rw [hj, gaussJordanRun_pivot_col M σ hpiv (σ.symm j) i]
  exact ite_eq_right_iff.mpr fun hEq ↦ absurd (by rw [hEq, ← hj]) hij
/-- Entry formula for the left $n \times n$ block after `gaussJordanRun`. -/
theorem gaussJordanRun_left_block (M : AugMatrix n) (σ : Equiv.Perm (Fin n))
    (hpiv : ∀ r : Fin n, gaussJordanPivotAt M σ r ≠ 0) (i j : Fin n) :
    gaussJordanRun M σ i (Fin.castSucc j) = if j = σ i then 1 else 0 := by
  by_cases hij : j = σ i <;> simp [hij, gaussJordanRun_unit_entry, gaussJordanRun_zero_entry, hpiv]
/-- Correctness of $\mathcal{G}$: $A \vec{x} = \vec{b}$ iff
$x_{\sigma(i)} = a_{i, n+1}^{j_1 \dots j_n}$. -/
theorem gaussJordanRun_correct (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n))
    (hpiv : ∀ r : Fin n, gaussJordanPivotAt (augMatrixOfSystem A b) σ r ≠ 0) (x : Fin n → ℝ) :
    Matrix.mulVec A x = b ↔
      ∀ i : Fin n, x (σ i) = gaussJordanRun (augMatrixOfSystem A b) σ i (Fin.last n) := by
  rw [← augMatrixSatisfies_augMatrixOfSystem_iff, ← augMatrixSatisfies_gaussJordanStepsAux_iff
    (augMatrixOfSystem A b) σ x n le_rfl (fun r _ ↦ hpiv r)]
  refine forall_congr' fun i ↦ ?_
  change (∑ j : Fin n, gaussJordanRun (augMatrixOfSystem A b) σ i (Fin.castSucc j) * x j) =
    gaussJordanRun (augMatrixOfSystem A b) σ i (Fin.last n) ↔ _
  rw [Finset.sum_eq_single (σ i) (fun j _ hj ↦ by
      rw [gaussJordanRun_zero_entry _ σ hpiv i j hj, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h), gaussJordanRun_unit_entry _ σ hpiv i, one_mul]
/-- Solution vector $x_j = a_{\sigma^{-1}(j), n+1}^{j_1 \dots j_n}$. -/
noncomputable def gaussJordanSolution (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : Fin n → ℝ :=
  fun j ↦ gaussJordanRun (augMatrixOfSystem A b) σ (σ.symm j) (Fin.last n)
/-- `gaussJordanSolution A b σ` solves $A \vec{x} = \vec{b}$ when all pivots are nonzero. -/
theorem gaussJordanSolution_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n))
    (hpiv : ∀ r : Fin n, gaussJordanPivotAt (augMatrixOfSystem A b) σ r ≠ 0) :
    Matrix.mulVec A (gaussJordanSolution A b σ) = b := by
  rw [gaussJordanRun_correct A b σ hpiv]; intro i; simp [gaussJordanSolution]

/-- Zero-prefix condition $L_{j_l}$ on a row. -/
def leadingZeroPrefixCondition (row : Fin n → ℝ) (jl : Fin n) : Prop :=
  ∀ j : Fin n, j < jl → row j = 0
/-- Leading-element condition: `jl` is the first nonzero entry in `row`. -/
def isFirstNonzeroInRow (row : Fin n → ℝ) (jl : Fin n) : Prop :=
  leadingZeroPrefixCondition row jl ∧ row jl ≠ 0
/-- Uniqueness of the first nonzero column index in a row. -/
theorem isFirstNonzeroInRow_unique (row : Fin n → ℝ) {j1 j2 : Fin n}
    (h1 : isFirstNonzeroInRow row j1) (h2 : isFirstNonzeroInRow row j2) : j1 = j2 := by
  rcases lt_trichotomy j1 j2 with hlt | heq | hgt
  · exact absurd (h2.1 j1 hlt) h1.2
  · exact heq
  · exact absurd (h1.1 j2 hgt) h2.2
/-- Existence of a first nonzero entry iff the row has a nonzero entry. -/
theorem exists_isFirstNonzeroInRow_iff (row : Fin n → ℝ) :
    (∃ jl : Fin n, isFirstNonzeroInRow row jl) ↔ ∃ j : Fin n, row j ≠ 0 := by
  classical
  refine ⟨fun ⟨jl, _, hne⟩ ↦ ⟨jl, hne⟩, fun ⟨j, hj⟩ ↦ ?_⟩
  let S := Finset.univ.filter (fun k : Fin n ↦ row k ≠ 0)
  have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  refine ⟨S.min' hS, fun k hk ↦ by_contra fun h ↦ not_le_of_gt hk
    (Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)),
    (Finset.mem_filter.mp (Finset.min'_mem S hS)).2⟩
/-- Semantic branch condition: at step $l$, `jSeq l` is the first nonzero entry in row $l$. -/
def gaussJordanBranchCondition (M : AugMatrix n) (jSeq : Fin n → Fin n) : Prop :=
  ∀ l : Fin n, isFirstNonzeroInRow
    (fun j : Fin n ↦ gaussJordanStepsAux M jSeq l.1 (Nat.le_of_lt l.2) l (Fin.castSucc j)) (jSeq l)
/-- When `gaussJordanBranchCondition M jSeq` holds, every pivot entry is nonzero. -/
theorem gaussJordanBranchCondition_pivot_ne_zero (M : AugMatrix n) (jSeq : Fin n → Fin n)
    (hBranch : gaussJordanBranchCondition M jSeq) (r : Fin n) :
    gaussJordanPivotAt M jSeq r ≠ 0 := (hBranch r).2
/-- Mutual exclusivity of `gaussJordanBranchCondition`. -/
theorem gaussJordanBranchCondition_unique (M : AugMatrix n) {jSeq₁ jSeq₂ : Fin n → Fin n}
    (h1 : gaussJordanBranchCondition M jSeq₁) (h2 : gaussJordanBranchCondition M jSeq₂) :
    jSeq₁ = jSeq₂ := by
  suffices h : ∀ (m : ℕ) (hm : m < n), jSeq₁ ⟨m, hm⟩ = jSeq₂ ⟨m, hm⟩ from
    funext fun ⟨m, hm⟩ ↦ h m hm
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
  intro hm; have hl2 := h2 ⟨m, hm⟩
  rw [← gaussJordanStepsAux_congr M jSeq₁ jSeq₂ m (Nat.le_of_lt hm) (fun r hr ↦ ih r.1 hr r.2)]
    at hl2
  exact isFirstNonzeroInRow_unique _ (h1 ⟨m, hm⟩) hl2

private def augLeftMatrix (M : AugMatrix n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ M i (Fin.castSucc j)

private def augZeroRHS (M : AugMatrix n) : AugMatrix n :=
  fun i j ↦ Fin.lastCases 0 (fun j' ↦ M i (Fin.castSucc j')) j

private theorem gaussJordanStepsAux_castSucc_congr_left (jSeq : Fin n → Fin n) :
    ∀ (m : ℕ) (hm : m ≤ n) (M₁ M₂ : AugMatrix n),
      (∀ i j, M₁ i (Fin.castSucc j) = M₂ i (Fin.castSucc j)) →
      ∀ i j, gaussJordanStepsAux M₁ jSeq m hm i (Fin.castSucc j) =
        gaussJordanStepsAux M₂ jSeq m hm i (Fin.castSucc j)
  | 0, _, _, _, hEq, i, j => hEq i j
  | m + 1, hm, M₁, M₂, hEq, i, j => by
      simp only [gaussJordanStepsAux_succ]
      have ih := gaussJordanStepsAux_castSucc_congr_left jSeq m (Nat.le_of_succ_le hm)
        M₁ M₂ hEq
      by_cases hi : i = ⟨m, hm⟩ <;> simp [gaussJordanStep, hi, ih]

private theorem gaussJordanStepsAux_augZeroRHS_last (M : AugMatrix n) (jSeq : Fin n → Fin n) :
    ∀ (m : ℕ) (hm : m ≤ n) (i : Fin n),
      gaussJordanStepsAux (augZeroRHS M) jSeq m hm i (Fin.last n) = 0
  | 0, _, i => by simp [gaussJordanStepsAux, augZeroRHS]
  | m + 1, hm, i => by
      simp only [gaussJordanStepsAux_succ]
      have ih := gaussJordanStepsAux_augZeroRHS_last M jSeq m (Nat.le_of_succ_le hm)
      by_cases hi : i = ⟨m, hm⟩ <;> simp [gaussJordanStep, hi, ih]

private theorem augLeftMatrix_gaussJordanStepsAux_mulVec_eq_zero_iff
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (jSeq : Fin n → Fin n)
    (m : ℕ) (hm : m ≤ n)
    (hpiv : ∀ r : Fin n, r.val < m → gaussJordanPivotAt (augMatrixOfSystem A b) jSeq r ≠ 0)
    (v : Fin n → ℝ) :
    Matrix.mulVec (augLeftMatrix (gaussJordanStepsAux (augMatrixOfSystem A b) jSeq m hm)) v = 0 ↔
      Matrix.mulVec A v = 0 := by
  let M := augMatrixOfSystem A b
  have hcast : ∀ i j, gaussJordanStepsAux M jSeq m hm i (Fin.castSucc j) =
      gaussJordanStepsAux (augZeroRHS M) jSeq m hm i (Fin.castSucc j) :=
    gaussJordanStepsAux_castSucc_congr_left jSeq m hm M (augZeroRHS M)
      fun i j ↦ by simp [augZeroRHS]
  have hpiv0 : ∀ r : Fin n, r.val < m → gaussJordanPivotAt (augZeroRHS M) jSeq r ≠ 0 := by
    intro r hr
    have hEq := gaussJordanStepsAux_castSucc_congr_left jSeq r.val (Nat.le_of_lt r.isLt)
      M (augZeroRHS M) (fun i j ↦ by simp [augZeroRHS]) r (jSeq r)
    dsimp only [gaussJordanPivotAt]
    rw [← hEq]
    exact hpiv r hr
  have hSatM : augMatrixSatisfies (augZeroRHS M) v ↔ Matrix.mulVec A v = 0 := by
    simp [augMatrixSatisfies, augZeroRHS, funext_iff, Matrix.mulVec, dotProduct, M]
  have hSatStep :
      augMatrixSatisfies (gaussJordanStepsAux (augZeroRHS M) jSeq m hm) v ↔
        Matrix.mulVec (augLeftMatrix (gaussJordanStepsAux M jSeq m hm)) v = 0 := by
    simp [augMatrixSatisfies, augLeftMatrix, gaussJordanStepsAux_augZeroRHS_last, hcast,
      funext_iff, Matrix.mulVec, dotProduct]
  exact hSatStep.symm.trans
    ((augMatrixSatisfies_gaussJordanStepsAux_iff (augZeroRHS M) jSeq v m hm hpiv0).trans hSatM)

/-- Whenever $\det A \ne 0$, there exists a unique permutation $\sigma \in S_n$ satisfying
`gaussJordanBranchCondition (augMatrixOfSystem A b) σ`. -/
theorem exists_gaussJordanBranchCondition_of_det_ne_zero
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (hDet : A.det ≠ 0) :
    ∃! σ : Equiv.Perm (Fin n), gaussJordanBranchCondition (augMatrixOfSystem A b) σ := by
  let M := augMatrixOfSystem A b
  have hBuild : ∀ (m : ℕ) (hm : m ≤ n), ∃ jSeq : Fin n → Fin n,
      ∀ r : Fin n, r.val < m → isFirstNonzeroInRow
        (fun j : Fin n ↦ gaussJordanStepsAux M jSeq r.val (Nat.le_of_lt r.isLt) r
          (Fin.castSucc j)) (jSeq r) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun i ↦ i, fun r hr ↦ absurd hr (Nat.not_lt_zero r.val)⟩
    | succ m ih =>
        intro hm
        obtain ⟨jSeq₀, hInv₀⟩ := ih (Nat.le_of_succ_le hm)
        let m₀ : Fin n := ⟨m, hm⟩
        let M' := gaussJordanStepsAux M jSeq₀ m (Nat.le_of_succ_le hm)
        have hpiv₀ : ∀ r : Fin n, r.val < m → gaussJordanPivotAt M jSeq₀ r ≠ 0 :=
          fun r hr ↦ (hInv₀ r hr).2
        have hRowNe : ∃ j : Fin n, M' m₀ (Fin.castSucc j) ≠ 0 := by
          by_contra hZero
          push Not at hZero
          have hDet' : (augLeftMatrix M').det = 0 :=
            Matrix.det_eq_zero_of_row_eq_zero m₀ fun j ↦ hZero j
          obtain ⟨v, hv0, hvMul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDet'
          change Matrix.mulVec (augLeftMatrix M') v = 0 at hvMul
          rw [augLeftMatrix_gaussJordanStepsAux_mulVec_eq_zero_iff A b jSeq₀ m
            (Nat.le_of_succ_le hm) hpiv₀ v] at hvMul
          exact hDet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hvMul⟩)
        obtain ⟨jm, hjm⟩ := (exists_isFirstNonzeroInRow_iff _).mpr hRowNe
        refine ⟨Function.update jSeq₀ m₀ jm, fun r hr ↦ ?_⟩
        have hcongr (k : ℕ) (_ : k ≤ m) (hkn : k ≤ n) :
            gaussJordanStepsAux M (Function.update jSeq₀ m₀ jm) k hkn =
              gaussJordanStepsAux M jSeq₀ k hkn :=
          gaussJordanStepsAux_congr M _ jSeq₀ k hkn fun s hs ↦
            Function.update_of_ne (fun h ↦ absurd (congrArg Fin.val h) (by dsimp [m₀]; omega)) _ _
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · have hne : r ≠ m₀ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp [m₀]; omega)
          rw [hcongr r.val (Nat.le_of_lt hlt) (Nat.le_of_lt r.isLt), Function.update_of_ne hne]
          exact hInv₀ r hlt
        · obtain rfl : r = m₀ := Fin.ext heq
          rw [hcongr m le_rfl (Nat.le_of_lt m₀.isLt), Function.update_self]
          exact hjm
  obtain ⟨jSeq, hBranchSeq⟩ := hBuild n le_rfl
  have hBranchSeq' : gaussJordanBranchCondition M jSeq := fun r ↦ hBranchSeq r r.isLt
  have hpiv : ∀ r : Fin n, gaussJordanPivotAt M jSeq r ≠ 0 := fun r ↦ (hBranchSeq' r).2
  have hInj : Function.Injective jSeq := by
    intro r₁ r₂ hEq
    rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
    · have hZero := gaussJordanStepsAux_unit_cols M jSeq r₂.val (Nat.le_of_lt r₂.isLt)
        (fun r _ ↦ hpiv r) r₁ hlt r₂
      rw [hEq, ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_gt hlt))]
        at hZero
      exact absurd hZero (hpiv r₂)
    · exact Fin.ext heq
    · have hZero := gaussJordanStepsAux_unit_cols M jSeq r₁.val (Nat.le_of_lt r₁.isLt)
        (fun r _ ↦ hpiv r) r₂ hgt r₁
      rw [← hEq, ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_gt hgt))]
        at hZero
      exact absurd hZero (hpiv r₁)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective jSeq (Finite.injective_iff_bijective.mp hInj)
  have hBranchσ : gaussJordanBranchCondition M σ := hBranchSeq'
  refine ⟨σ, hBranchσ, fun τ hτ ↦ ?_⟩
  exact Equiv.Perm.ext (congrFun (gaussJordanBranchCondition_unique M hτ hBranchσ))

/-! ### Syntactic Gauss--Jordan Matrix-Entry and Solution `QExpr`s -/

/-- Variable interpretation mapping $(i, j) \in \mathrm{Fin}\ n \times \mathrm{Fin}\ (n + 1)$ to
$M_{i, j}$. -/
def augMatrixInterp (M : AugMatrix n) : Interp (Fin n × Fin (n + 1)) := fun p ↦ M p.1 p.2
@[simp] theorem augMatrixInterp_apply (M : AugMatrix n) (i : Fin n) (j : Fin (n + 1)) :
    augMatrixInterp M (i, j) = M i j := rfl
/-- Nesting level $T^w$ of the final right-hand side expressions $w = a_{i, n+1}^{j_1 \dots j_n}$.
-/
def gaussJordanWNestingLevel (n i : ℕ) : ℕ := if i = n then 3 * n - 2 else 3 * n
/-- Upper bound `gaussJordanWNestingLevel n i ≤ 3 * n`. -/
theorem gaussJordanWNestingLevel_le (n i : ℕ) : gaussJordanWNestingLevel n i ≤ 3 * n := by
  unfold gaussJordanWNestingLevel; split_ifs <;> omega
/-- For $n \ge 2$, the supremum of `gaussJordanWNestingLevel n i` over $i \in \{1, \dots, n\}$ is
$3n$. -/
theorem gaussJordanWNestingLevel_sup (hn : 2 ≤ n) :
    Finset.sup (Finset.Icc 1 n) (gaussJordanWNestingLevel n) = 3 * n :=
  le_antisymm (Finset.sup_le fun i _ ↦ gaussJordanWNestingLevel_le n i)
    ((ite_eq_right_iff.mpr fun h ↦ by omega : gaussJordanWNestingLevel n 1 = 3 * n) ▸
      Finset.le_sup (f := gaussJordanWNestingLevel n) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))

/-- Recursive syntactic expression $a_{i, j}^{j_1 \dots j_m}$ over $\mathrm{Fin}\ n \times
\mathrm{Fin}\ (n + 1)$ after $m$ steps of the Gauss--Jordan method along $\sigma$. -/
def gaussJordanExprAux (σ : Equiv.Perm (Fin n)) :
    (m : ℕ) → m ≤ n → Fin n → Fin (n + 1) → QExpr (Fin n × Fin (n + 1))
  | 0, _, i, j => .var (i, j)
  | m + 1, hm, i, j =>
      let k : Fin n := ⟨m, hm⟩; let jk : Fin (n + 1) := Fin.castSucc (σ k)
      let prev := gaussJordanExprAux σ m (Nat.le_of_succ_le hm)
      if i = k then .binary .div (prev k j) (prev k jk)
      else .binary .sub (prev i j) (.binary .mul (.binary .div (prev k j) (prev k jk)) (prev i jk))
@[simp] theorem gaussJordanExprAux_zero (σ : Equiv.Perm (Fin n)) (hm : 0 ≤ n) (i : Fin n)
    (j : Fin (n + 1)) : gaussJordanExprAux σ 0 hm i j = .var (i, j) := rfl
/-- Step-$(m + 1)$ unfolding equation for `gaussJordanExprAux`. -/
theorem gaussJordanExprAux_succ (σ : Equiv.Perm (Fin n)) (m : ℕ) (hm : m + 1 ≤ n) (i : Fin n)
    (j : Fin (n + 1)) : gaussJordanExprAux σ (m + 1) hm i j =
      let k : Fin n := ⟨m, hm⟩; let jk : Fin (n + 1) := Fin.castSucc (σ k)
      let prev := gaussJordanExprAux σ m (Nat.le_of_succ_le hm)
      if i = k then .binary .div (prev k j) (prev k jk)
      else .binary .sub (prev i j)
        (.binary .mul (.binary .div (prev k j) (prev k jk)) (prev i jk)) := rfl
/-- Syntactic output expression $w_\sigma^i = a_{\sigma^{-1}(i), n+1}^{j_1 \dots j_n}$ for unknown
$x_i$ along permutation $\sigma$. -/
def gaussJordanWExpr (σ : Equiv.Perm (Fin n)) (i : Fin n) : QExpr (Fin n × Fin (n + 1)) :=
  gaussJordanExprAux σ n le_rfl (σ.symm i) (Fin.last n)

/-- Exact nesting level of `gaussJordanExprAux σ m hm i j` for $1 \le m \le n$. -/
theorem nestingLevel_gaussJordanExprAux (σ : Equiv.Perm (Fin n)) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ (hm : m ≤ n) (i : Fin n) (j : Fin (n + 1)),
      nestingLevel (gaussJordanExprAux σ m hm i j) = if i.val + 1 = m then 3 * m - 2 else 3 * m
  | 0, hm1, _, _, _ => absurd hm1 (by decide)
  | 1, _, hm, i, j => by
      rw [gaussJordanExprAux_succ]; dsimp only
      by_cases hi : i = ⟨0, hm⟩; · simp [hi]
      · have hv : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hi, hv]
  | m + 2, _, hm, i, j => by
      rw [gaussJordanExprAux_succ]; dsimp only
      have hm' := Nat.le_of_succ_le hm
      have hk (c : Fin (n + 1)) :
          nestingLevel (gaussJordanExprAux σ (m + 1) hm' ⟨m + 1, hm⟩ c) = 3 * (m + 1) := by
        rw [nestingLevel_gaussJordanExprAux σ (by omega) hm' ⟨m + 1, hm⟩ c]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega)
      by_cases hi : i = ⟨m + 1, hm⟩
      · simp only [hi, ↓reduceIte, nestingLevel_binary, hk]; have : i.val = m + 1 := hi ▸ rfl; omega
      · have hle (c : Fin (n + 1)) :
            nestingLevel (gaussJordanExprAux σ (m + 1) hm' i c) ≤ 3 * (m + 1) := by
          rw [nestingLevel_gaussJordanExprAux σ (by omega) hm' i c]; split_ifs <;> omega
        have hv : i.val + 1 ≠ m + 2 := fun h ↦ hi (Fin.ext (by dsimp; omega))
        have := hle j; have := hle (Fin.castSucc (σ ⟨m + 1, hm⟩))
        simp only [hi, ↓reduceIte, nestingLevel_binary, hk, hv]; omega
/-- At step `s`, the `s`-th row entry of `gaussJordanExprAux σ s.val` has nesting level
$3s$. -/
theorem nestingLevel_gaussJordanExprAux_self (σ : Equiv.Perm (Fin n)) (s : Fin n)
    (col : Fin (n + 1)) :
    nestingLevel (gaussJordanExprAux σ s.val (Nat.le_of_lt s.isLt) s col) = 3 * s.val := by
  rcases Nat.eq_zero_or_pos s.val with hs0 | hsp
  · generalize_proofs hle; revert hle; rw [hs0]; intro _; rfl
  · simpa only [show s.val + 1 ≠ s.val by omega, ↓reduceIte] using
      nestingLevel_gaussJordanExprAux σ hsp _ s col
/-- Exact nesting level of `gaussJordanWExpr σ j` for $n \ge 1$. -/
theorem nestingLevel_gaussJordanWExpr (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    nestingLevel (gaussJordanWExpr σ j) = gaussJordanWNestingLevel n ((σ.symm j).val + 1) :=
  nestingLevel_gaussJordanExprAux σ hn le_rfl (σ.symm j) (Fin.last n)
/-- Every syntactic solution expression `gaussJordanWExpr σ j` has nesting level at most $3n$. -/
theorem nestingLevel_gaussJordanWExpr_le (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    nestingLevel (gaussJordanWExpr σ j) ≤ 3 * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · exact j.elim0
  · rw [nestingLevel_gaussJordanWExpr hn]; exact gaussJordanWNestingLevel_le n _
/-- When $2 \le n$ and $\sigma^{-1}(j) = 0$, `gaussJordanWExpr σ j` attains nesting level $3n$. -/
theorem nestingLevel_gaussJordanWExpr_eq_three_mul (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) (j : Fin n)
    (hj : (σ.symm j).val = 0) : nestingLevel (gaussJordanWExpr σ j) = 3 * n := by
  rw [nestingLevel_gaussJordanWExpr (by omega), hj]; exact ite_eq_right_iff.mpr fun h ↦ by omega
/-- For $1 \le m \le n$, `gaussJordanExprAux σ m hm i j` has at least one level-$1$ operation. -/
theorem opsAtLevel_one_gaussJordanExprAux_ge_one (σ : Equiv.Perm (Fin n)) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ (hm : m ≤ n) (i : Fin n) (j : Fin (n + 1)),
      1 ≤ opsAtLevel 1 (gaussJordanExprAux σ m hm i j)
  | 0, hm1, _, _, _ => absurd hm1 (by decide)
  | 1, _, hm, i, j => by rw [gaussJordanExprAux_succ]; dsimp only; split_ifs <;> simp
  | m + 2, _, hm, i, j => by
      rw [gaussJordanExprAux_succ]; dsimp only
      have := opsAtLevel_one_gaussJordanExprAux_ge_one σ (by omega : 1 ≤ m + 1)
        (Nat.le_of_succ_le hm) ⟨m + 1, hm⟩ j
      split_ifs <;> (simp only [opsAtLevel_binary]; split_ifs <;> omega)
/-- For $2 \le n$, every `gaussJordanWExpr σ j` has at least two level-$1$ operations. -/
theorem opsAtLevel_one_gaussJordanWExpr_ge_two (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    2 ≤ opsAtLevel 1 (gaussJordanWExpr σ j) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [gaussJordanWExpr, gaussJordanExprAux_succ]; dsimp only
  have h (c) := opsAtLevel_one_gaussJordanExprAux_ge_one σ (by omega : 1 ≤ m + 1)
    (Nat.le_of_succ_le le_rfl) ⟨m + 1, by omega⟩ c
  have := h (Fin.last (m + 2)); have := h (Fin.castSucc (σ ⟨m + 1, by omega⟩))
  split_ifs <;> (simp only [opsAtLevel_binary]; split_ifs <;> omega)
/-- Semantic evaluation of `gaussJordanExprAux` when all pivots prior to step $m$ are nonzero. -/
theorem evalReal_gaussJordanExprAux (M : AugMatrix n) (σ : Equiv.Perm (Fin n)) :
    ∀ (m : ℕ) (hm : m ≤ n), (∀ r : Fin n, r.val < m → gaussJordanPivotAt M σ r ≠ 0) →
      ∀ (i : Fin n) (j : Fin (n + 1)),
        evalReal (augMatrixInterp M) (gaussJordanExprAux σ m hm i j) =
          some (gaussJordanStepsAux M σ m hm i j)
  | 0, _, _, _, _ => rfl
  | m + 1, hm, hpiv, i, j => by
      rw [gaussJordanExprAux_succ, gaussJordanStepsAux_succ]; dsimp only
      have ih := evalReal_gaussJordanExprAux M σ m (Nat.le_of_succ_le hm)
        (fun r hr ↦ hpiv r (Nat.lt_succ_of_lt hr))
      have hp := hpiv ⟨m, hm⟩ (Nat.lt_succ_self m); dsimp only [gaussJordanPivotAt] at hp
      by_cases hik : i = ⟨m, hm⟩
      · subst hik; simp [evalReal, ih, hp, gaussJordanStep_pivot_row]
      · simp [hik, evalReal, ih, hp, gaussJordanStep_other_row _ _ _ _ hik]
/-- Semantic evaluation of `gaussJordanWExpr` to `some (gaussJordanSolution A b σ j)`. -/
theorem evalReal_gaussJordanWExpr (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n))
    (hpiv : ∀ r : Fin n, gaussJordanPivotAt (augMatrixOfSystem A b) σ r ≠ 0) (j : Fin n) :
    evalReal (augMatrixInterp (augMatrixOfSystem A b)) (gaussJordanWExpr σ j) =
      some (gaussJordanSolution A b σ j) :=
  evalReal_gaussJordanExprAux (augMatrixOfSystem A b) σ n le_rfl (fun r _ ↦ hpiv r)
    (σ.symm j) (Fin.last n)
/-- Every recursive matrix-entry expression `gaussJordanExprAux σ m hm i j` is syntactically
real (`IsRealExpr`). -/
theorem isRealExpr_gaussJordanExprAux (σ : Equiv.Perm (Fin n)) :
    ∀ (m : ℕ) (hm : m ≤ n) (i : Fin n) (j : Fin (n + 1)),
      (gaussJordanExprAux σ m hm i j).IsRealExpr
  | 0, _, i, j => .var (i, j)
  | m + 1, hm, i, j => by
      have ih := isRealExpr_gaussJordanExprAux σ m (Nat.le_of_succ_le hm)
      rw [gaussJordanExprAux_succ]; dsimp only
      split_ifs
      · exact .div (ih _ _) (ih _ _)
      · exact .sub (ih _ _) (.mul (.div (ih _ _) (ih _ _)) (ih _ _))
/-- Every output expression `gaussJordanWExpr σ i` is syntactically real (`IsRealExpr`). -/
theorem isRealExpr_gaussJordanWExpr (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (gaussJordanWExpr σ i).IsRealExpr :=
  isRealExpr_gaussJordanExprAux σ n le_rfl (σ.symm i) (Fin.last n)
/-- If all pivots strictly before step $r_0$ along $\tau$ are nonzero and the pivot at $r_0$
vanishes, then `gaussJordanExprAux τ m' hm' a c` evaluates to `none` for all $m' \ge r_0 + 1$. -/
theorem evalReal_gaussJordanExprAux_none_of_zero_pivot (M : AugMatrix n)
    (τ : Equiv.Perm (Fin n)) (r₀ : Fin n)
    (hpiv_lt : ∀ r : Fin n, r.val < r₀.val → gaussJordanPivotAt M τ r ≠ 0)
    (hpiv_zero : gaussJordanPivotAt M τ r₀ = 0) :
    ∀ (m' : ℕ) (hm' : m' ≤ n), r₀.val + 1 ≤ m' → ∀ (a : Fin n) (c : Fin (n + 1)),
      evalReal (augMatrixInterp M) (gaussJordanExprAux τ m' hm' a c) = none
  | 0, _, hle, _, _ => absurd hle (by omega)
  | m + 1, hm', hle, a, c => by
      rw [gaussJordanExprAux_succ]; dsimp only
      rcases eq_or_lt_of_le hle with heq | hlt
      · obtain rfl : m = r₀.val := by omega
        have hzero : evalReal (augMatrixInterp M)
            (gaussJordanExprAux τ r₀.val (Nat.le_of_succ_le hm') r₀ (Fin.castSucc (τ r₀))) =
            some 0 := by
          rw [evalReal_gaussJordanExprAux M τ r₀.val _ hpiv_lt r₀ (Fin.castSucc (τ r₀))]
          exact congrArg some hpiv_zero
        have hdiv (e : QExpr (Fin n × Fin (n + 1))) :
            evalReal (augMatrixInterp M) (.binary .div e
              (gaussJordanExprAux τ r₀.val (Nat.le_of_succ_le hm') ⟨r₀.val, hm'⟩
                (Fin.castSucc (τ ⟨r₀.val, hm'⟩)))) = none := by
          have hfin : (⟨r₀.val, hm'⟩ : Fin n) = r₀ := Fin.eta r₀ hm'
          change (match evalReal (augMatrixInterp M) e,
              evalReal (augMatrixInterp M) (gaussJordanExprAux τ r₀.val _ _ _) with
            | some x, some y => @ite _ (y = 0) (Classical.propDecidable _) none (some (x / y))
            | _, _ => none) = none
          rw [hfin, hzero]
          cases evalReal (augMatrixInterp M) e <;> simp
        split_ifs
        · exact hdiv _
        · change (match evalReal (augMatrixInterp M) _,
              (match evalReal (augMatrixInterp M) (.binary .div _ _),
                  evalReal (augMatrixInterp M) _ with
                | some x, some y => some (x * y)
                | _, _ => none) with
            | some x, some y => some (x - y)
            | _, _ => none) = none
          rw [hdiv _]
          cases evalReal (augMatrixInterp M)
            (gaussJordanExprAux τ r₀.val (Nat.le_of_succ_le hm') a c) <;> rfl
      · have ih := evalReal_gaussJordanExprAux_none_of_zero_pivot M τ r₀ hpiv_lt hpiv_zero
          m (Nat.le_of_succ_le hm') (by omega)
        split_ifs
        · change (match evalReal (augMatrixInterp M) _,
              evalReal (augMatrixInterp M) _ with
            | some x, some y => @ite _ (y = 0) (Classical.propDecidable _) none (some (x / y))
            | _, _ => none) = none
          rw [ih]
        · change (match evalReal (augMatrixInterp M) _, _ with
            | some x, some y => some (x - y)
            | _, _ => none) = none
          rw [ih]
/-- The leftmost variable occurring in `gaussJordanExprAux σ m hm a c` is always `(a, c)`. -/
theorem leftmostVar_gaussJordanExprAux (σ : Equiv.Perm (Fin n)) :
    ∀ (m : ℕ) (hm : m ≤ n) (a : Fin n) (c : Fin (n + 1)),
      leftmostVar (gaussJordanExprAux σ m hm a c) = some (a, c)
  | 0, _, _, _ => rfl
  | m + 1, hm, a, c => by
      rw [gaussJordanExprAux_succ]; dsimp only
      split_ifs with ha
      · subst ha; exact leftmostVar_gaussJordanExprAux σ m (Nat.le_of_succ_le hm) _ c
      · exact leftmostVar_gaussJordanExprAux σ m (Nat.le_of_succ_le hm) a c

/-! ### Subsection 3.2.2: Recurrence $m_n(k)$, Staged-Doubling `gaussJordanUExpr`, and Bounds -/

/-- Auxiliary recurrence $m_n(0) = n$, $m_n(k + 1) = \lceil m_n(k) / 8 \rceil + n - (k + 1)$. -/
def gaussJordanM (n : ℕ) : ℕ → ℕ | 0 => n | k + 1 => (gaussJordanM n k + 7) / 8 + (n - (k + 1))
@[simp, grind =] theorem gaussJordanM_zero (n : ℕ) : gaussJordanM n 0 = n := rfl
@[simp, grind =] theorem gaussJordanM_succ (n k : ℕ) :
    gaussJordanM n (k + 1) = (gaussJordanM n k + 7) / 8 + (n - (k + 1)) := rfl
/-- Lower comparison bound $m_n(k) \ge m_{n-1}(k)$ for all $n$ and $k$. -/
theorem gaussJordanM_ge_pred (n k : ℕ) : gaussJordanM (n - 1) k ≤ gaussJordanM n k := by
  induction k with | zero => simp | succ k ih => simp; omega
/-- Upper comparison bound $m_n(k) \le m_{n-1}(k) + 2$ for $n \ge 1$ and $k \le n - 1$. -/
theorem gaussJordanM_le_pred_add_two {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1) :
    gaussJordanM n k ≤ gaussJordanM (n - 1) k + 2 := by
  induction k with | zero => simp; omega | succ k ih => have := ih (by omega); simp; omega
/-- Integer comparison bounds $m_n(k) \ge m_{n-1}(k) \ge m_n(k) - 2$ for $n \ge 1, k \le n - 1$. -/
theorem gaussJordanM_bounds_int {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1) :
    (gaussJordanM n k : ℤ) ≥ (gaussJordanM (n - 1) k : ℤ) ∧
      (gaussJordanM (n - 1) k : ℤ) ≥ (gaussJordanM n k : ℤ) - 2 := by
  have := gaussJordanM_ge_pred n k; have := gaussJordanM_le_pred_add_two hn hk; omega
/-- Stabilization $m_n(n - 1) = 2$ for every $n \ge 2$. -/
theorem gaussJordanM_pred_eq_two : ∀ {n : ℕ}, 2 ≤ n → gaussJordanM n (n - 1) = 2
  | 0, hn | 1, hn => absurd hn (by decide) | 2, _ => by decide
  | n + 3, _ => by
      have h1 := gaussJordanM_pred_eq_two (n := n + 2) (by omega)
      have h2 := gaussJordanM_ge_pred (n + 3) (n + 1)
      have h3 := gaussJordanM_le_pred_add_two (n := n + 3) (k := n + 1) (by omega) (by omega)
      rw [show n + 3 - 1 = n + 2 from rfl, gaussJordanM_succ]
      rw [show n + 3 - 1 = n + 2 from rfl] at h2 h3
      rw [show n + 2 - 1 = n + 1 from rfl] at h1; omega

private theorem card_fin_lt (b : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter (fun r : Fin n ↦ r.val < b)).card = b := by
  conv_rhs => rw [← Finset.card_range b]
  exact Finset.card_bij (fun r _ ↦ r.val)
    (fun _ hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2) (fun _ _ _ _ h ↦ Fin.ext h)
    fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
private theorem card_unusedCols_eq (σ : Equiv.Perm (Fin n)) (s : Fin n) :
    (Finset.univ \ (Finset.univ.filter (fun r : Fin n ↦ r.val < s.val)).image σ).card =
      n - s.val := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ σ.injective, card_fin_lt s.val (Nat.le_of_lt s.isLt)]

/-- Uneliminated columns at step $s$ satisfying a boolean column predicate `p`. -/
def filterUnelimCols (σ : Equiv.Perm (Fin n)) (s : Fin n) (p : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter fun j ↦
    p j && (List.finRange n).all fun r ↦ !(decide (r.val < s.val) && decide (j = σ r))
/-- Membership characterization for `filterUnelimCols`. -/
theorem mem_filterUnelimCols (σ : Equiv.Perm (Fin n)) (s : Fin n) (p : Fin n → Bool)
    (j : Fin n) :
    j ∈ filterUnelimCols σ s p ↔ p j = true ∧ ∀ r : Fin n, r.val < s.val → j ≠ σ r := by
  simp only [filterUnelimCols, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
    List.all_eq_true]
  exact and_congr_right' (forall_congr' fun r ↦ by
    by_cases hr : r.val < s.val <;> by_cases hj : j = σ r <;> simp [hr, hj])
/-- Uneliminated columns strictly left of $\sigma(s)$ at step $s$. -/
def unelimLeftCols (σ : Equiv.Perm (Fin n)) (s : Fin n) : List (Fin n) :=
  filterUnelimCols σ s (fun j ↦ decide (j < σ s))
/-- Membership characterization for `unelimLeftCols`. -/
theorem mem_unelimLeftCols (σ : Equiv.Perm (Fin n)) (s j : Fin n) :
    j ∈ unelimLeftCols σ s ↔ j < σ s ∧ ∀ r : Fin n, r.val < s.val → j ≠ σ r := by
  rw [unelimLeftCols, mem_filterUnelimCols, decide_eq_true_eq]

/-- Comparison clauses at step $s$ along $\sigma$ over `unelimLeftCols σ s` plus pivot $\ne 0$. -/
def gaussJordanStepClauses (σ : Equiv.Perm (Fin n)) (s : Fin n) :
    List (QExpr (Fin n × Fin (n + 1))) :=
  let prev := gaussJordanExprAux σ s.val (Nat.le_of_lt s.isLt)
  (unelimLeftCols σ s).map (fun j ↦ .binary .eq (prev s (Fin.castSucc j)) (.const 0)) ++
    [.binary .ne (prev s (Fin.castSucc (σ s))) (.const 0)]
/-- Definitional equation for `gaussJordanStepClauses`. -/
theorem gaussJordanStepClauses_def (σ : Equiv.Perm (Fin n)) (s : Fin n) :
    gaussJordanStepClauses σ s =
      let prev := gaussJordanExprAux σ s.val (Nat.le_of_lt s.isLt)
      (unelimLeftCols σ s).map
        (fun j ↦ .binary .eq (prev s (Fin.castSucc j)) (.const 0)) ++
        [.binary .ne (prev s (Fin.castSucc (σ s))) (.const 0)] := rfl
/-- Every step produces at least one clause in `gaussJordanStepClauses`. -/
@[simp] theorem gaussJordanStepClauses_ne_nil (σ : Equiv.Perm (Fin n)) (s : Fin n) :
    gaussJordanStepClauses σ s ≠ [] := by simp [gaussJordanStepClauses]
/-- Every comparison clause generated at step $s$ has exact nesting level $3s + 1$. -/
theorem nestingLevel_mem_gaussJordanStepClauses (σ : Equiv.Perm (Fin n)) (s : Fin n)
    {c : QExpr (Fin n × Fin (n + 1))} (hc : c ∈ gaussJordanStepClauses σ s) :
    nestingLevel c = 3 * s.val + 1 := by
  simp only [gaussJordanStepClauses, List.mem_append, List.mem_map, List.mem_singleton] at hc
  rcases hc with ⟨_, _, rfl⟩ | rfl <;>
    (simp only [nestingLevel_binary, nestingLevel_gaussJordanExprAux_self, nestingLevel_const]
     omega)

/-- Order-reversing permutation $p_0 = (n, n - 1, \dots, 1)$ on $\mathrm{Fin}\ n$. -/
def reversePerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨n - 1 - i.val, by omega⟩; invFun i := ⟨n - 1 - i.val, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega); right_inv i := Fin.ext (by dsimp; omega)
@[simp] theorem reversePerm_val (i : Fin n) : (reversePerm n i).val = n - 1 - i.val := rfl

/-- Exact clause-count formula when adding the pivot column $\sigma(s)$ to `filterUnelimCols`. -/
theorem card_unelimCols_insert_eq (σ : Equiv.Perm (Fin n)) (s : Fin n) (p : Fin n → Bool)
    (hp : p (σ s) = false) (hiff : ∀ j : Fin n,
      (j = σ s ∨ j ∈ filterUnelimCols σ s p) ↔ ∀ r : Fin n, r.val < s.val → j ≠ σ r) :
    (filterUnelimCols σ s p).length + 1 = n - s.val := by
  have hnd : (filterUnelimCols σ s p).Nodup := (List.nodup_finRange n).filter _
  have hnotMem : σ s ∉ (filterUnelimCols σ s p).toFinset := by
    rw [List.mem_toFinset, mem_filterUnelimCols, hp]; exact fun ⟨h, _⟩ ↦ Bool.false_ne_true h
  rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_insert_of_notMem hnotMem,
    ← card_unusedCols_eq σ s]
  congr 1; ext j; rw [Finset.mem_insert, List.mem_toFinset, hiff j, Finset.mem_sdiff]
  simp [ne_comm]
/-- At step $s$, every permutation $\sigma$ generates at most $n - s$ comparison clauses. -/
theorem length_gaussJordanStepClauses_le (σ : Equiv.Perm (Fin n)) (s : Fin n) :
    (gaussJordanStepClauses σ s).length ≤ n - s.val := by
  simp only [gaussJordanStepClauses, List.length_append, List.length_map, List.length_singleton]
  have hnd : (unelimLeftCols σ s).Nodup := (List.nodup_finRange n).filter _
  have hnotMem : σ s ∉ (unelimLeftCols σ s).toFinset := by
    rw [List.mem_toFinset, mem_unelimLeftCols]; exact fun ⟨hlt, _⟩ ↦ lt_irrefl _ hlt
  rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_insert_of_notMem hnotMem,
    ← card_unusedCols_eq σ s]
  refine Finset.card_le_card fun j hj ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hmem ↦ ?_⟩
  rcases Finset.mem_image.mp hmem with ⟨r, hr, rfl⟩
  rcases Finset.mem_insert.mp hj with heq | hj'
  · exact ne_of_lt (Finset.mem_filter.mp hr).2 (congrArg Fin.val (σ.injective heq))
  · exact ((mem_unelimLeftCols σ s _).mp (List.mem_toFinset.mp hj')).2
      r (Finset.mem_filter.mp hr).2 rfl
/-- For `reversePerm n`, step $s$ generates exactly $n - s$ comparison clauses. -/
theorem length_gaussJordanStepClauses_reversePerm (s : Fin n) :
    (gaussJordanStepClauses (reversePerm n) s).length = n - s.val := by
  simp only [gaussJordanStepClauses, List.length_append, List.length_map, List.length_singleton]
  refine card_unelimCols_insert_eq (reversePerm n) s _ (by simp) fun j ↦ ?_
  rw [mem_filterUnelimCols, decide_eq_true_eq]
  refine ⟨fun h r hr ↦ h.elim (fun heq h' ↦ absurd (congrArg Fin.val ((reversePerm n).injective
    (heq ▸ h').symm)) (ne_of_lt hr)) fun ⟨_, h'⟩ ↦ h' r hr, fun h ↦
    (eq_or_ne j (reversePerm n s)).elim (· ▸ Or.inl rfl) fun hne ↦
      Or.inr ⟨lt_of_le_of_ne ?_ hne, h⟩⟩
  by_contra hgt; simp only [Fin.lt_def, reversePerm_val, not_le] at hgt
  exact h ⟨n - 1 - j.val, by omega⟩ (by dsimp; omega) (Fin.ext (by dsimp; omega))

/-- Three consecutive parallel conjunctive doubling rounds. -/
def doublingStep3 {B : Type*} (xs : List (QExpr B)) : List (QExpr B) :=
  doublingStep .and (doublingStep .and (doublingStep .and xs))
/-- Definitional equation for `doublingStep3`. -/
theorem doublingStep3_def {B : Type*} (xs : List (QExpr B)) :
    doublingStep3 xs = doublingStep .and (doublingStep .and (doublingStep .and xs)) := rfl
@[simp] theorem length_doublingStep3 {B : Type*} (xs : List (QExpr B)) :
    (doublingStep3 xs).length = (xs.length + 7) / 8 := by
  simp only [doublingStep3, doublingStep_length]; omega
/-- Staged 3-round conjunctive doubling accumulator across steps $0, \dots, k$. -/
def stagedClauseAccum {B : Type*} (step : Fin n → List (QExpr B)) :
    (k : ℕ) → k < n → List (QExpr B)
  | 0, hk => step ⟨0, hk⟩
  | k + 1, hk =>
      doublingStep3 (stagedClauseAccum step k (Nat.lt_of_succ_lt hk)) ++ step ⟨k + 1, hk⟩
/-- Base case $k = 0$ of `stagedClauseAccum`. -/
@[simp] theorem stagedClauseAccum_zero {B : Type*} (step : Fin n → List (QExpr B)) (hk : 0 < n) :
    stagedClauseAccum step 0 hk = step ⟨0, hk⟩ := rfl
/-- Step $k + 1$ of `stagedClauseAccum`. -/
theorem stagedClauseAccum_succ {B : Type*} (step : Fin n → List (QExpr B)) (k : ℕ)
    (hk : k + 1 < n) :
    stagedClauseAccum step (k + 1) hk =
      doublingStep3 (stagedClauseAccum step k (Nat.lt_of_succ_lt hk)) ++ step ⟨k + 1, hk⟩ := rfl
/-- Nonemptiness of `stagedClauseAccum` when every step produces at least one clause. -/
theorem stagedClauseAccum_ne_nil {B : Type*} {step : Fin n → List (QExpr B)}
    (hne : ∀ s, step s ≠ []) : ∀ (k : ℕ) (hk : k < n), stagedClauseAccum step k hk ≠ []
  | 0, hk => hne ⟨0, hk⟩ | k + 1, hk => by simp [stagedClauseAccum, hne ⟨k + 1, hk⟩]
private theorem stagedClauseAccum_length_le {B : Type*} {step : Fin n → List (QExpr B)}
    (hlen : ∀ s : Fin n, (step s).length ≤ n - s.val) :
    ∀ (k : ℕ) (hk : k < n), (stagedClauseAccum step k hk).length ≤ gaussJordanM n k
  | 0, hk => by simpa [stagedClauseAccum] using hlen ⟨0, hk⟩
  | k + 1, hk => by
      dsimp only [stagedClauseAccum]
      rw [List.length_append, length_doublingStep3, gaussJordanM_succ]
      have := stagedClauseAccum_length_le hlen k (Nat.lt_of_succ_lt hk)
      have := hlen ⟨k + 1, hk⟩; dsimp only at *; omega
/-- Exact clause count `gaussJordanM n k` when step `s` emits `n - s.val` clauses. -/
theorem stagedClauseAccum_length_eq {B : Type*} {step : Fin n → List (QExpr B)}
    (hlen : ∀ s : Fin n, (step s).length = n - s.val) :
    ∀ (k : ℕ) (hk : k < n), (stagedClauseAccum step k hk).length = gaussJordanM n k
  | 0, hk => by simpa [stagedClauseAccum] using hlen ⟨0, hk⟩
  | k + 1, hk => by
      simp only [stagedClauseAccum, List.length_append, length_doublingStep3,
        stagedClauseAccum_length_eq hlen k (Nat.lt_of_succ_lt hk), gaussJordanM_succ,
        hlen ⟨k + 1, hk⟩]
/-- Nesting-level bound `3 * k + base` across clauses in `stagedClauseAccum`. -/
theorem stagedClauseAccum_level_le {B : Type*} {step : Fin n → List (QExpr B)} {base : ℕ}
    (hlvl : ∀ (s : Fin n), ∀ c ∈ step s, nestingLevel c ≤ 3 * s.val + base) :
    ∀ (k : ℕ) (hk : k < n), ∀ z ∈ stagedClauseAccum step k hk, nestingLevel z ≤ 3 * k + base
  | 0, hk, z, hz => by simpa using hlvl ⟨0, hk⟩ z hz
  | k + 1, hk, z, hz => by
      rcases List.mem_append.mp hz with hp | hs
      · have := nestingLevel_mem_doublingStep_le .and (nestingLevel_mem_doublingStep_le .and
          (nestingLevel_mem_doublingStep_le .and
            (stagedClauseAccum_level_le hlvl k (Nat.lt_of_succ_lt hk)))) z hp; omega
      · exact hlvl ⟨k + 1, hk⟩ z hs
/-- Active conjunctive clauses accumulated through step $k < n$ along $\sigma$. -/
def gaussJordanActiveClauses (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : k < n) :
    List (QExpr (Fin n × Fin (n + 1))) := stagedClauseAccum (gaussJordanStepClauses σ) k hk
/-- Definitional equation for `gaussJordanActiveClauses`. -/
theorem gaussJordanActiveClauses_def (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : k < n) :
    gaussJordanActiveClauses σ k hk = stagedClauseAccum (gaussJordanStepClauses σ) k hk := rfl
/-- Staged-doubling syntactic logical condition $u_\sigma$ for $\mathcal{G}$ along $\sigma$. -/
def gaussJordanUExpr (σ : Equiv.Perm (Fin n)) : QExpr (Fin n × Fin (n + 1)) :=
  if _ : 0 < n then
    doublingChain .and (.boolConst true) (gaussJordanActiveClauses σ (n - 1) (by omega))
  else .boolConst true
/-- Unfolding of `gaussJordanUExpr` for $n > 0$. -/
theorem gaussJordanUExpr_of_pos (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    gaussJordanUExpr σ =
      doublingChain .and (.boolConst true) (gaussJordanActiveClauses σ (n - 1) (by omega)) :=
  dite_eq_left hn
/-- Unfolding of `gaussJordanUExpr` for $n = 0$. -/
theorem gaussJordanUExpr_of_zero (hn : n = 0) (σ : Equiv.Perm (Fin n)) :
    gaussJordanUExpr σ = .boolConst true := by subst hn; rfl
/-- Every comparison clause generated by `gaussJordanStepClauses σ s` is a syntactically boolean
expression (`IsBoolExpr`). -/
theorem isBoolExpr_gaussJordanStepClauses (σ : Equiv.Perm (Fin n)) (s : Fin n) :
    ∀ c ∈ gaussJordanStepClauses σ s, c.IsBoolExpr := by
  intro c hc
  simp only [gaussJordanStepClauses, List.mem_append, List.mem_map, List.mem_singleton] at hc
  rcases hc with ⟨_, _, rfl⟩ | rfl
  · exact .eq (isRealExpr_gaussJordanExprAux σ s.val (Nat.le_of_lt s.isLt) _ _) (.const 0)
  · exact .ne (isRealExpr_gaussJordanExprAux σ s.val (Nat.le_of_lt s.isLt) _ _) (.const 0)
/-- Three consecutive conjunctive doubling rounds preserve `IsBoolExpr`. -/
theorem isBoolExpr_doublingStep3 {B : Type*} {xs : List (QExpr B)}
    (hxs : ∀ z ∈ xs, z.IsBoolExpr) : ∀ w ∈ doublingStep3 xs, w.IsBoolExpr :=
  isBoolExpr_doublingStep_and (isBoolExpr_doublingStep_and (isBoolExpr_doublingStep_and hxs))
/-- Staged conjunctive clause accumulation preserves `IsBoolExpr`. -/
theorem isBoolExpr_stagedClauseAccum {B : Type*} {step : Fin n → List (QExpr B)}
    (hstep : ∀ s : Fin n, ∀ c ∈ step s, c.IsBoolExpr) :
    ∀ (k : ℕ) (hk : k < n), ∀ z ∈ stagedClauseAccum step k hk, z.IsBoolExpr
  | 0, hk, z, hz => hstep ⟨0, hk⟩ z hz
  | k + 1, hk, z, hz => by
      rcases List.mem_append.mp hz with hp | hs
      · exact isBoolExpr_doublingStep3
          (isBoolExpr_stagedClauseAccum hstep k (Nat.lt_of_succ_lt hk)) z hp
      · exact hstep ⟨k + 1, hk⟩ z hs
/-- Every logical branch condition `gaussJordanUExpr σ` is syntactically boolean (`IsBoolExpr`).
-/
theorem isBoolExpr_gaussJordanUExpr (σ : Equiv.Perm (Fin n)) :
    (gaussJordanUExpr σ).IsBoolExpr := by
  dsimp only [gaussJordanUExpr]
  split_ifs
  · exact isBoolExpr_doublingChain_and (.boolConst true)
      (isBoolExpr_stagedClauseAccum (isBoolExpr_gaussJordanStepClauses σ) _ _)
  · exact .boolConst true

/-- For $n \ge 2$, `gaussJordanUExpr (reversePerm n)` has exact nesting level $3n - 1$. -/
theorem nestingLevel_gaussJordanUExpr_reversePerm (hn : 2 ≤ n) :
    nestingLevel (gaussJordanUExpr (reversePerm n)) = 3 * n - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hk : m + 1 < m + 2 := by omega
  let step := gaussJordanStepClauses (reversePerm (m + 2))
  have hlen := (stagedClauseAccum_length_eq length_gaussJordanStepClauses_reversePerm
    (m + 1) hk).trans (gaussJordanM_pred_eq_two hn)
  obtain ⟨z₂, hz₂⟩ := List.length_eq_one_iff.mp
    (by simpa using length_gaussJordanStepClauses_reversePerm (n := m + 2) ⟨m + 1, hk⟩)
  change step ⟨m + 1, hk⟩ = [z₂] at hz₂
  change (doublingStep3 (stagedClauseAccum step m _) ++ step ⟨m + 1, hk⟩).length = 2 at hlen
  rw [List.length_append, hz₂, List.length_singleton] at hlen
  obtain ⟨z₁, hz₁⟩ := List.length_eq_one_iff.mp (by omega :
    (doublingStep3 (stagedClauseAccum step m (Nat.lt_of_succ_lt hk))).length = 1)
  have hlist : stagedClauseAccum step (m + 1) hk = [z₁, z₂] := by
    dsimp only [stagedClauseAccum]; rw [hz₁, hz₂]; rfl
  have hz₁_le := stagedClauseAccum_level_le
    (fun s _ hc ↦ le_of_eq (nestingLevel_mem_gaussJordanStepClauses _ s hc)) (m + 1) hk z₁
    (hlist ▸ List.mem_cons_self)
  have hz₂_eq := nestingLevel_mem_gaussJordanStepClauses (reversePerm (m + 2)) ⟨m + 1, hk⟩
    (by change z₂ ∈ step ⟨m + 1, hk⟩; exact hz₂ ▸ List.mem_cons_self)
  dsimp only at hz₂_eq; dsimp only [gaussJordanUExpr, gaussJordanActiveClauses]
  simp only [Nat.zero_lt_succ, ↓reduceDIte]
  change nestingLevel (doublingChain .and (.boolConst true) (stagedClauseAccum step (m + 1) _)) = _
  rw [hlist]; change nestingLevel (.binary .and z₁ z₂) = _; rw [nestingLevel_binary, hz₂_eq]; omega
/-- For $n \ge 2$ and every $\sigma \in S_n$, `nestingLevel (gaussJordanUExpr σ) ≤ 3 * n - 1`. -/
theorem nestingLevel_gaussJordanUExpr_le (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    nestingLevel (gaussJordanUExpr σ) ≤ 3 * n - 1 := by
  have hk : n - 1 < n := by omega
  have hb := nestingLevel_doublingChain_le .and (.boolConst true)
    (stagedClauseAccum_ne_nil (fun s ↦ by simp [gaussJordanStepClauses]) (n - 1) hk)
    (stagedClauseAccum_level_le
      (fun s _ hc ↦ le_of_eq (nestingLevel_mem_gaussJordanStepClauses σ s hc)) (n - 1) hk)
  have hlen := (stagedClauseAccum_length_le (length_gaussJordanStepClauses_le σ) (n - 1) hk).trans
    (le_of_eq (gaussJordanM_pred_eq_two hn))
  have hclog := le_trans (Nat.clog_mono_right 2 hlen) (by decide : Nat.clog 2 2 ≤ 1)
  simp only [gaussJordanUExpr, gaussJordanActiveClauses, show 0 < n by omega, ↓reduceDIte]; omega

/-! ### Semantic Evaluation of `gaussJordanUExpr` and Uneliminated-Column Counterexample -/

private theorem evalBool_doublingStep_and_true_iff {B : Type*} (I : Interp B) :
    ∀ (xs : List (QExpr B)), (∀ w ∈ doublingStep .and xs, evalBool I w = some true) ↔
      (∀ z ∈ xs, evalBool I z = some true)
  | [] | [_] => by simp
  | x :: y :: rest => by
      have hand : evalBool I (.binary .and x y) = some true ↔
          evalBool I x = some true ∧ evalBool I y = some true := by
        cases h1 : evalBool I x <;> cases h2 : evalBool I y <;> simp [evalBool, h1, h2]
      simp only [doublingStep_pair_cons, List.mem_cons, forall_eq_or_imp, hand,
        evalBool_doublingStep_and_true_iff I rest]; tauto
private theorem evalBool_doublingChainAux_and_true_iff {B : Type*} (I : Interp B) :
    ∀ (fuel : ℕ) {xs : List (QExpr B)}, xs ≠ [] → xs.length ≤ fuel →
      (evalBool I (doublingChainAux .and (.boolConst true) fuel xs) = some true ↔
        ∀ z ∈ xs, evalBool I z = some true)
  | 0, xs, hne, _ => by cases xs <;> simp_all
  | _ + 1, [x], _, _ => by change evalBool I x = some true ↔ _; simp
  | fuel + 1, x :: y :: rest, _, hfuel => by
      have hl := doublingStep_length .and (x :: y :: rest)
      change evalBool I (doublingChainAux .and (.boolConst true) fuel
        (doublingStep .and (x :: y :: rest))) = some true ↔ _
      rw [evalBool_doublingChainAux_and_true_iff I fuel (by simp)
        (by simp only [List.length_cons] at hfuel hl; omega), evalBool_doublingStep_and_true_iff]
private theorem evalBool_stagedAccum_true_iff {B : Type*} (I : Interp B)
    (step : Fin n → List (QExpr B)) : ∀ (k : ℕ) (hk : k < n),
      (∀ z ∈ stagedClauseAccum step k hk, evalBool I z = some true) ↔
        ∀ (s : Fin n), s.val ≤ k → ∀ c ∈ step s, evalBool I c = some true
  | 0, hk => ⟨fun h s _ ↦ (Fin.ext (by dsimp; omega) : s = ⟨0, hk⟩) ▸ h, fun h ↦ h ⟨0, hk⟩ le_rfl⟩
  | k + 1, hk => by
      simp only [stagedClauseAccum, doublingStep3, List.mem_append, or_imp, forall_and,
        evalBool_doublingStep_and_true_iff, evalBool_stagedAccum_true_iff I step k _]
      exact ⟨fun ⟨hp, hl⟩ s hs ↦ (Nat.lt_or_eq_of_le hs).elim
        (fun h ↦ hp s (by omega)) (fun h ↦ (Fin.ext h : s = ⟨k + 1, hk⟩) ▸ hl),
        fun h ↦ ⟨fun s hs ↦ h s (Nat.le_succ_of_le hs), h ⟨k + 1, hk⟩ le_rfl⟩⟩
private theorem evalBool_eq_zero_true_iff {B : Type*} (I : Interp B) (w : QExpr B) :
    evalBool I (.binary .eq w (.const 0)) = some true ↔ evalReal I w = some 0 := by
  cases hw : evalReal I w <;> simp [evalBool, hw]
private theorem evalBool_ne_zero_true_iff {B : Type*} (I : Interp B) (w : QExpr B) :
    evalBool I (.binary .ne w (.const 0)) = some true ↔ ∃ x : ℝ, evalReal I w = some x ∧ x ≠ 0 := by
  cases hw : evalReal I w <;> simp [evalBool, hw]
/-- Exact equivalence: `evalBool (augMatrixInterp M) (gaussJordanUExpr σ) = some true` iff
`gaussJordanBranchCondition M σ` holds. -/
theorem evalBool_gaussJordanUExpr_eq_some_true_iff (M : AugMatrix n) (σ : Equiv.Perm (Fin n)) :
    evalBool (augMatrixInterp M) (gaussJordanUExpr σ) = some true ↔
      gaussJordanBranchCondition M σ := by
  unfold gaussJordanUExpr; split_ifs with hpos
  · have hchain : ∀ xs : List (QExpr (Fin n × Fin (n + 1))),
        evalBool (augMatrixInterp M) (doublingChain .and (.boolConst true) xs) = some true ↔
          ∀ z ∈ xs, evalBool (augMatrixInterp M) z = some true
      | [] => by simp | _ :: _ => evalBool_doublingChainAux_and_true_iff _ _ (by simp) le_rfl
    rw [hchain, gaussJordanActiveClauses, evalBool_stagedAccum_true_iff]
    refine ⟨fun hAll ↦ ?_, fun hBranch s _ c hc ↦ ?_⟩
    · suffices ∀ (m : ℕ) (hm : m < n), isFirstNonzeroInRow
          (fun j ↦ gaussJordanStepsAux M σ m (Nat.le_of_lt hm) ⟨m, hm⟩ (Fin.castSucc j))
          (σ ⟨m, hm⟩) from fun l ↦ this l.val l.isLt
      intro m; induction m using Nat.strong_induction_on with | ind m ih =>
      intro hm
      have hpiv (s : Fin n) (hs : s.val < m) := (ih s.val hs s.isLt).2
      have hev (j : Fin n) := evalReal_gaussJordanExprAux M σ m (Nat.le_of_lt hm)
        hpiv ⟨m, hm⟩ (Fin.castSucc j)
      have hS := hAll ⟨m, hm⟩ (by omega)
      refine ⟨fun j hj ↦ ?_, ?_⟩ <;> dsimp only
      · by_cases hex : ∃ t : Fin n, t.val < m ∧ j = σ t
        · rcases hex with ⟨t, ht, rfl⟩
          rw [gaussJordanStepsAux_unit_cols M σ m (Nat.le_of_lt hm) hpiv t ht ⟨m, hm⟩]
          exact ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_gt ht)
        · push Not at hex
          have h0 := (evalBool_eq_zero_true_iff _ _).mp (hS _ (List.mem_append.mpr (Or.inl
            (List.mem_map.mpr ⟨j, (mem_unelimLeftCols σ ⟨m, hm⟩ j).mpr ⟨hj, hex⟩, rfl⟩))))
          exact Option.some.inj (hev j ▸ h0)
      · obtain ⟨x, hxE, hxN⟩ := (evalBool_ne_zero_true_iff _ _).mp
          (hS _ (List.mem_append.mpr (Or.inr List.mem_cons_self)))
        exact Option.some.inj (hev (σ ⟨m, hm⟩) ▸ hxE) ▸ hxN
    · have hpiv := gaussJordanBranchCondition_pivot_ne_zero M σ hBranch
      have hev (j : Fin n) := evalReal_gaussJordanExprAux M σ s.val (Nat.le_of_lt s.isLt)
        (fun r _ ↦ hpiv r) s (Fin.castSucc j)
      simp only [gaussJordanStepClauses, List.mem_append, List.mem_map, List.mem_singleton] at hc
      rcases hc with ⟨j, hj, rfl⟩ | rfl
      · rw [evalBool_eq_zero_true_iff, hev j]
        exact congrArg some ((hBranch s).1 j ((mem_unelimLeftCols σ s j).mp hj).1)
      · rw [evalBool_ne_zero_true_iff]; exact ⟨_, hev (σ s), (hBranch s).2⟩
  · obtain rfl : n = 0 := (by omega); simp [gaussJordanBranchCondition]
/-- If `gaussJordanBranchCondition M σ` holds, `gaussJordanUExpr σ` evaluates to `some true`. -/
theorem evalBool_gaussJordanUExpr_of_branchCondition {M : AugMatrix n} {σ : Equiv.Perm (Fin n)}
    (hBranch : gaussJordanBranchCondition M σ) :
    evalBool (augMatrixInterp M) (gaussJordanUExpr σ) = some true :=
  (evalBool_gaussJordanUExpr_eq_some_true_iff M σ).mpr hBranch
/-- If `gaussJordanBranchCondition M σ` holds, then for $\tau \ne \sigma$,
`gaussJordanUExpr τ` does not evaluate to `some true`. -/
theorem evalBool_gaussJordanUExpr_ne_some_true_of_ne {M : AugMatrix n} {σ τ : Equiv.Perm (Fin n)}
    (hBranch : gaussJordanBranchCondition M σ) (hne : τ ≠ σ) :
    evalBool (augMatrixInterp M) (gaussJordanUExpr τ) ≠ some true := fun hTrue ↦
  hne (Equiv.Perm.ext (congrFun (gaussJordanBranchCondition_unique M
    ((evalBool_gaussJordanUExpr_eq_some_true_iff M τ).mp hTrue) hBranch)))
/-- Permutation augmented matrix $[P_\sigma \mid \vec{0}]$ whose $i$-th row has $1$ in column
$\sigma(i)$ and $0$ elsewhere. -/
def permAugMatrix (σ : Equiv.Perm (Fin n)) : AugMatrix n :=
  fun i j ↦ Fin.lastCases 0 (fun c ↦ if c = σ i then 1 else 0) j
@[simp] theorem permAugMatrix_castSucc (σ : Equiv.Perm (Fin n)) (i c : Fin n) :
    permAugMatrix σ i (Fin.castSucc c) = if c = σ i then 1 else 0 := by
  simp [permAugMatrix]
@[simp] theorem permAugMatrix_last (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permAugMatrix σ i (Fin.last n) = 0 := by
  simp [permAugMatrix]
/-- One Gauss--Jordan step on `permAugMatrix σ` at row $k$ and column $\sigma(k)$ leaves
`permAugMatrix σ` unchanged. -/
theorem gaussJordanStep_permAugMatrix (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    gaussJordanStep (permAugMatrix σ) k (σ k) = permAugMatrix σ := by
  funext i j
  by_cases hi : i = k
  · subst hi; simp [gaussJordanStep]
  · have hne : σ i ≠ σ k := fun h ↦ hi (σ.injective h)
    simp [gaussJordanStep, hi, hne.symm]
/-- Any $m \le n$ Gauss--Jordan steps along $\sigma$ preserve `permAugMatrix σ`. -/
theorem gaussJordanStepsAux_permAugMatrix (σ : Equiv.Perm (Fin n)) :
    ∀ (m : ℕ) (hm : m ≤ n), gaussJordanStepsAux (permAugMatrix σ) σ m hm = permAugMatrix σ
  | 0, _ => rfl
  | m + 1, hm => by
      rw [gaussJordanStepsAux_succ,
        gaussJordanStepsAux_permAugMatrix σ m (Nat.le_of_succ_le hm)]
      exact gaussJordanStep_permAugMatrix σ ⟨m, hm⟩
/-- Every permutation $\sigma$ satisfies `gaussJordanBranchCondition` on `permAugMatrix σ`. -/
theorem gaussJordanBranchCondition_permAugMatrix (σ : Equiv.Perm (Fin n)) :
    gaussJordanBranchCondition (permAugMatrix σ) σ := by
  intro l
  rw [gaussJordanStepsAux_permAugMatrix σ l.val (Nat.le_of_lt l.isLt)]
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · simp [ne_of_lt hj]
  · simp
/-- Distinct permutations yield distinct logical branch expressions `gaussJordanUExpr σ`. -/
theorem gaussJordanUExpr_injective : Function.Injective (gaussJordanUExpr (n := n)) := by
  intro σ₁ σ₂ hEq
  have h1 : evalBool (augMatrixInterp (permAugMatrix σ₁)) (gaussJordanUExpr σ₁) = some true :=
    evalBool_gaussJordanUExpr_of_branchCondition (gaussJordanBranchCondition_permAugMatrix σ₁)
  rw [hEq, evalBool_gaussJordanUExpr_eq_some_true_iff] at h1
  exact Equiv.Perm.ext (congrFun (gaussJordanBranchCondition_unique (permAugMatrix σ₁)
    (gaussJordanBranchCondition_permAugMatrix σ₁) h1))
/-- Distinct `(σ, i)` pairs produce syntactically distinct output expressions
`gaussJordanWExpr σ i`. -/
theorem gaussJordanWExpr_injective {σ₁ σ₂ : Equiv.Perm (Fin n)} {i₁ i₂ : Fin n}
    (hEq : gaussJordanWExpr σ₁ i₁ = gaussJordanWExpr σ₂ i₂) : σ₁ = σ₂ ∧ i₁ = i₂ := by
  classical
  have hperm : σ₁ = σ₂ := by
    by_contra hne
    let S : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ σ₁ r ≠ σ₂ r)
    have hS : S.Nonempty := by
      obtain ⟨r, hr⟩ : ∃ r : Fin n, σ₁ r ≠ σ₂ r := by
        by_contra hall; push Not at hall; exact hne (Equiv.Perm.ext hall)
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
    let r₀ : Fin n := S.min' hS
    have hr₀_ne : σ₁ r₀ ≠ σ₂ r₀ := (Finset.mem_filter.mp (S.min'_mem hS)).2
    have hagree : ∀ r : Fin n, r.val < r₀.val → σ₁ r = σ₂ r := by
      intro r hr
      by_contra hr_ne
      exact absurd (Finset.min'_le S r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_ne⟩))
        (not_le_of_gt hr)
    have hpiv_lt : ∀ r : Fin n, r.val < r₀.val →
        gaussJordanPivotAt (permAugMatrix σ₁) σ₂ r ≠ 0 := by
      intro r hr
      change gaussJordanStepsAux (permAugMatrix σ₁) σ₂ r.val (Nat.le_of_lt r.isLt) r
          (Fin.castSucc (σ₂ r)) ≠ 0
      rw [gaussJordanStepsAux_congr (permAugMatrix σ₁) σ₂ σ₁ r.val (Nat.le_of_lt r.isLt)
          (fun s hs ↦ (hagree s (lt_trans hs hr)).symm),
        gaussJordanStepsAux_permAugMatrix σ₁ r.val (Nat.le_of_lt r.isLt), ← hagree r hr]
      simp
    have hpiv_zero : gaussJordanPivotAt (permAugMatrix σ₁) σ₂ r₀ = 0 := by
      change gaussJordanStepsAux (permAugMatrix σ₁) σ₂ r₀.val (Nat.le_of_lt r₀.isLt) r₀
          (Fin.castSucc (σ₂ r₀)) = 0
      rw [gaussJordanStepsAux_congr (permAugMatrix σ₁) σ₂ σ₁ r₀.val (Nat.le_of_lt r₀.isLt)
          (fun s hs ↦ (hagree s hs).symm),
        gaussJordanStepsAux_permAugMatrix σ₁ r₀.val (Nat.le_of_lt r₀.isLt)]
      simp [hr₀_ne.symm]
    have hnone :
        evalReal (augMatrixInterp (permAugMatrix σ₁)) (gaussJordanWExpr σ₂ i₂) = none :=
      evalReal_gaussJordanExprAux_none_of_zero_pivot (permAugMatrix σ₁) σ₂ r₀ hpiv_lt
        hpiv_zero n le_rfl r₀.isLt (σ₂.symm i₂) (Fin.last n)
    have hsome : evalReal (augMatrixInterp (permAugMatrix σ₁)) (gaussJordanWExpr σ₁ i₁) =
        some (gaussJordanStepsAux (permAugMatrix σ₁) σ₁ n le_rfl (σ₁.symm i₁) (Fin.last n)) :=
      evalReal_gaussJordanExprAux (permAugMatrix σ₁) σ₁ n le_rfl
        (fun r _ ↦ gaussJordanBranchCondition_pivot_ne_zero (permAugMatrix σ₁) σ₁
          (gaussJordanBranchCondition_permAugMatrix σ₁) r)
        (σ₁.symm i₁) (Fin.last n)
    rw [hEq, hnone] at hsome
    cases hsome
  refine ⟨hperm, ?_⟩
  subst hperm
  have hleft : leftmostVar (gaussJordanWExpr σ₁ i₁) = leftmostVar (gaussJordanWExpr σ₁ i₂) :=
    congrArg leftmostVar hEq
  rw [gaussJordanWExpr, gaussJordanWExpr, leftmostVar_gaussJordanExprAux,
    leftmostVar_gaussJordanExprAux] at hleft
  have hpair : (σ₁.symm i₁, Fin.last n) = (σ₁.symm i₂, Fin.last n) := Option.some.inj hleft
  exact σ₁.symm.injective (Prod.mk.inj hpair).1
/-- No logical condition expression `gaussJordanUExpr τ` can equal an output expression
`gaussJordanWExpr σ i`. -/
theorem gaussJordanUExpr_ne_gaussJordanWExpr (τ σ : Equiv.Perm (Fin n)) (i : Fin n) :
    gaussJordanUExpr τ ≠ gaussJordanWExpr σ i := fun hEq ↦
  (hEq ▸ isRealExpr_gaussJordanWExpr σ i).not_isBoolExpr (isBoolExpr_gaussJordanUExpr τ)

/-- Leaf list obtained by splitting top-level `.and` conjunctions of a `QExpr`. -/
def andLeaves {B : Type*} : QExpr B → List (QExpr B)
  | .binary .and l r => andLeaves l ++ andLeaves r | e => [e]
private theorem andLeaves_props {B : Type*} (t : QExpr B) :
    (∀ e ∈ andLeaves t, nestingLevel e ≤ nestingLevel t) ∧
    (∀ x y, x ∈ andLeaves t → y ∈ andLeaves t → x ≠ y → nestingLevel x + 1 ≤ nestingLevel t) := by
  cases t with
  | binary op l r => cases op with
    | and =>
        have ⟨hl1, _⟩ := andLeaves_props l; have ⟨hr1, _⟩ := andLeaves_props r
        refine ⟨fun e he ↦ ?_, fun x y hx _ _ ↦ ?_⟩ <;>
          [rcases List.mem_append.mp he with h | h; rcases List.mem_append.mp hx with h | h] <;>
          [have := hl1 _ h; have := hr1 _ h; have := hl1 _ h; have := hr1 _ h] <;>
          (simp only [nestingLevel_binary]; omega)
    | _ => simp only [andLeaves, List.mem_singleton]; exact ⟨fun _ h ↦ h ▸ le_rfl,
        fun _ _ hx hy hxy ↦ absurd (hx.trans hy.symm) hxy⟩
  | _ => simp only [andLeaves, List.mem_singleton]; exact ⟨fun _ h ↦ h ▸ le_rfl,
      fun _ _ hx hy hxy ↦ absurd (hx.trans hy.symm) hxy⟩
/-- Counterexample at $n = 2$, $\sigma = \mathrm{id}$ showing that retaining $j = 0$ in $L_{j_2}$
yields clauses of levels $1, 4, 4$ whose `doublingChain` and any `.and`-tree have level $\ge 6 >
5 = 3 \cdot 2 - 1$. -/
theorem lemma3_unreduced_Lj_counterexample :
    let σ : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
    let c0 : QExpr (Fin 2 × Fin 3) := .binary .ne (gaussJordanExprAux σ 0 (by omega) 0 0) (.const 0)
    let c1 : QExpr (Fin 2 × Fin 3) := .binary .eq (gaussJordanExprAux σ 1 (by omega) 1 0) (.const 0)
    let c2 : QExpr (Fin 2 × Fin 3) := .binary .ne (gaussJordanExprAux σ 1 (by omega) 1 1) (.const 0)
    nestingLevel (doublingChain .and (.boolConst true) [c0, c1, c2]) = 6 ∧
      nestingLevel (gaussJordanUExpr σ) = 5 ∧
      ∀ t : QExpr (Fin 2 × Fin 3),
        c0 ∈ andLeaves t → c1 ∈ andLeaves t → c2 ∈ andLeaves t → 6 ≤ nestingLevel t := by
  intro σ c0 c1 c2
  have ⟨hc1, hc2⟩ : nestingLevel c1 = 4 ∧ nestingLevel c2 = 4 := by decide
  have h10 : c1 ≠ c0 := fun h ↦ by injection h with _ l; cases l
  have h20 : c2 ≠ c0 := fun h ↦ by injection h with _ l; cases l
  have h12 : c1 ≠ c2 := fun h ↦ by injection h with o; cases o
  refine ⟨by decide, by decide, fun t hm0 hm1 hm2 ↦ ?_⟩
  cases t with
  | binary op l r => cases op with
    | and => simp only [nestingLevel_binary]
             rcases List.mem_append.mp hm0 with h0 | h0 <;>
               rcases List.mem_append.mp hm1 with h1 | h1 <;>
               rcases List.mem_append.mp hm2 with h2 | h2 <;>
               first | (have := (andLeaves_props _).2 _ _ h1 h0 h10; omega) |
                 (have := (andLeaves_props _).2 _ _ h2 h0 h20; omega) |
                 (have := (andLeaves_props _).2 _ _ h1 h2 h12; omega)
    | _ => exact absurd ((List.mem_singleton.mp hm1).trans (List.mem_singleton.mp hm0).symm) h10
  | _ => exact absurd ((List.mem_singleton.mp hm1).trans (List.mem_singleton.mp hm0).symm) h10

end

end Papers.arxiv_2207_11915

end
