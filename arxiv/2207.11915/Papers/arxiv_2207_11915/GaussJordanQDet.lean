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
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2207_11915.GaussJordan
public import Papers.arxiv_2207_11915.QParallelismResource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Gauss--Jordan Method: $Q$-Determinant Representation and Parallelism Resource

Formalizes the finite-conditional $Q$-determinant representation and parallelism-resource analysis
of Subsection 3.2 of Valentina N. Aleeva and Rifkhat Zh. Aleev,
*"Parallelism Resource of Numerical Algorithms. Version 1"* (`arXiv:2207.11915v1`), under standard
Lean axioms:

* The parameterless ($k = 0$, `ParamTuple.empty`) finite-conditional $Q$-determinant
  `gaussJordanQDetRep n` (`\label{qd:G}`), its realizability (`\label{l:realG}`), syntactic
  well-typedness (`isWellTyped_gaussJordanQDetRep`), and semantic evaluation
  (`evalReal_gaussJordanQDetRep`), plus unique branch existence, evaluation, and solution
  correctness whenever $\det A \ne 0$ (`evalReal_gaussJordanQDetRep_of_det_ne_zero`).
* Algorithm height $D_{\mathcal{G}} = 3n$ and Proposition 2 (`\label{p:G}`) width lower bound
  $P_{\mathcal{G}} \ge \frac{3}{2}(n + 1)!$ ($n \ge 2$) for list width `algWidthUC`, active
  width `algWidthActive`, expression-deduplicated width `algWidthUCDedup`, and active
  deduplicated width `algWidthActiveDedup`, packaged in `gaussJordan_parallelism_resource`.
* Clarification at $n = 2$ (`algOpWidthUC_gaussJordanQDetRep_two`): Proposition 2's
  $\frac{3}{2}(n + 1)!$ bound holds for list and expression-deduplicated widths (`algWidthUC`,
  `algWidthUCDedup`) matching Eq. `(\ref{P})`, whereas cross-expression subexpression deduplication
  (`algOpWidthUC`) merges shared level-1 divisions across branches and outputs, yielding exact
  width `7 < 9 = (3 / 2) * 3!`.
* Maximal-magnitude column-pivoting variant $\mathcal{B}$ (`gaussJordanMaxPivotQDetRep`,
  $D_{\mathcal{B}} = 3n$).

## Main declarations

* `Papers.«arxiv-2207.11915».gaussJordanQDetRep`,
  `Papers.«arxiv-2207.11915».isRealizable_gaussJordanQDetRep`,
  `Papers.«arxiv-2207.11915».isWellTyped_gaussJordanQDetRep`,
  `Papers.«arxiv-2207.11915».evalReal_gaussJordanQDetRep`,
  `Papers.«arxiv-2207.11915».evalReal_gaussJordanQDetRep_of_det_ne_zero`:
  parameterless $Q$-determinant representation, realizability, well-typedness, and semantics.
* `Papers.«arxiv-2207.11915».algHeight_gaussJordanQDetRep`,
  `Papers.«arxiv-2207.11915».algWidthUC_gaussJordanQDetRep_ge`,
  `Papers.«arxiv-2207.11915».algWidthUCDedup_gaussJordanQDetRep_ge`,
  `Papers.«arxiv-2207.11915».algWidthActiveDedup_gaussJordanQDetRep_ge`,
  `Papers.«arxiv-2207.11915».gaussJordan_parallelism_resource`:
  height $D_{\mathcal{G}} = 3n$ and width lower bound $P_{\mathcal{G}} \ge \frac{3}{2}(n + 1)!$.
* `Papers.«arxiv-2207.11915».algOpWidthUC_gaussJordanQDetRep_two`,
  `Papers.«arxiv-2207.11915».algOpWidthUC_gaussJordanQDetRep_two_lt`:
  exact subexpression-deduplicated width `7 < 9` at $n = 2$.
* `Papers.«arxiv-2207.11915».gaussJordanMaxPivotQDetRep`,
  `Papers.«arxiv-2207.11915».isRealizable_gaussJordanMaxPivotQDetRep`,
  `Papers.«arxiv-2207.11915».algHeight_gaussJordanMaxPivotQDetRep`,
  `Papers.«arxiv-2207.11915».isWellTyped_gaussJordanMaxPivotQDetRep`:
  maximal-magnitude pivoting variant $\mathcal{B}$.

## Source correspondence

* Section 3, Subsection 3.2 (`\label{qd:G}`, `\label{l:realG}`, `\label{p:G}`, and the Remark
  on $\mathcal{B}$, lines 834–1013 of `AleevaAleevV1.tex`).
-/

public section

namespace Papers.arxiv_2207_11915

open scoped BigOperators

section
variable {n : ℕ}

private theorem card_fin_lt (b : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter (fun r : Fin n ↦ r.val < b)).card = b := by
  conv_rhs => rw [← Finset.card_range b]
  exact Finset.card_bij (fun r _ ↦ r.val)
    (fun _ hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2) (fun _ _ _ _ h ↦ Fin.ext h)
    fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩

private theorem doublingStep_opsAtLevel_one_sum {B : Type*} :
    ∀ {xs : List (QExpr B)}, (∀ z ∈ xs, 1 ≤ nestingLevel z) →
      (∀ w ∈ doublingStep .and xs, 1 ≤ nestingLevel w) ∧
      ((doublingStep .and xs).map (opsAtLevel 1)).sum = (xs.map (opsAtLevel 1)).sum
  | [], _ => by simp
  | [_], h => ⟨fun w hw ↦ (List.mem_singleton.mp hw) ▸ h _ List.mem_cons_self, rfl⟩
  | x :: y :: rest, h => by
      have ⟨ihL, ihS⟩ := doublingStep_opsAtLevel_one_sum
        (fun z hz ↦ h z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz)))
      have hx := h x List.mem_cons_self
      have hne : 1 ≠ max (nestingLevel x) (nestingLevel y) + 1 := by omega
      refine ⟨fun w hw ↦ ?_, by simp only [doublingStep_pair_cons, List.map_cons, List.sum_cons,
        opsAtLevel_binary, hne, ↓reduceIte, add_zero, ihS, add_assoc]⟩
      rcases List.mem_cons.mp hw with rfl | hw' <;> [simp [nestingLevel_binary]; exact ihL w hw']
private theorem activeClauses_level_ge_one (σ : Equiv.Perm (Fin n)) :
    ∀ (k : ℕ) (hk : k < n),
      ∀ z ∈ stagedClauseAccum (gaussJordanStepClauses σ) k hk, 1 ≤ nestingLevel z
  | 0, hk, _, hz => by have := nestingLevel_mem_gaussJordanStepClauses σ ⟨0, hk⟩ hz; omega
  | k + 1, hk, z, hz => by
      rcases List.mem_append.mp hz with hp | hs
      · have h1 := (doublingStep_opsAtLevel_one_sum
          (activeClauses_level_ge_one σ k (Nat.lt_of_succ_lt hk))).1
        exact (doublingStep_opsAtLevel_one_sum (doublingStep_opsAtLevel_one_sum h1).1).1 z hp
      · have := nestingLevel_mem_gaussJordanStepClauses σ ⟨k + 1, hk⟩ hs; omega
private theorem activeClauses_opsAtLevel_one_sum_ge (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    ∀ (k : ℕ) (hk : k < n), (σ ⟨0, hn⟩).val + 1 ≤
      ((stagedClauseAccum (gaussJordanStepClauses σ) k hk).map (opsAtLevel 1)).sum
  | 0, hk => by
      rw [stagedClauseAccum_zero, gaussJordanStepClauses_def]; dsimp only
      simp_rw [gaussJordanExprAux_zero]
      rw [List.map_append, List.sum_append, List.map_map]
      have hones (xs : List (Fin n)) : (xs.map ((opsAtLevel 1) ∘ fun j ↦
          (.binary .eq (.var (⟨0, hk⟩, Fin.castSucc j)) (.const 0) :
            QExpr (Fin n × Fin (n + 1))))).sum = xs.length := by
        induction xs <;> simp [Function.comp_def, *]; omega
      have hnd : (unelimLeftCols σ ⟨0, hk⟩).Nodup := (List.nodup_finRange n).filter _
      have hset : (unelimLeftCols σ ⟨0, hk⟩).toFinset =
          Finset.univ.filter (fun j : Fin n ↦ j.val < (σ ⟨0, hn⟩).val) := by
        ext j; simp [mem_unelimLeftCols]
      rw [hones, ← List.toFinset_card_of_nodup hnd, hset,
        card_fin_lt _ (Nat.le_of_lt (σ ⟨0, hn⟩).isLt)]; simp
  | k + 1, hk => by
      rw [stagedClauseAccum_succ, doublingStep3_def, List.map_append, List.sum_append]
      have h0 := activeClauses_level_ge_one σ k (Nat.lt_of_succ_lt hk)
      have h1 := (doublingStep_opsAtLevel_one_sum h0).1
      have h2 := (doublingStep_opsAtLevel_one_sum h1).1
      rw [(doublingStep_opsAtLevel_one_sum h2).2, (doublingStep_opsAtLevel_one_sum h1).2,
        (doublingStep_opsAtLevel_one_sum h0).2]
      have := activeClauses_opsAtLevel_one_sum_ge hn σ k (Nat.lt_of_succ_lt hk); omega
/-- For $n \ge 1$, `gaussJordanUExpr σ` has at least $\sigma(0) + 1$ level-$1$ operations. -/
theorem opsAtLevel_one_gaussJordanUExpr_ge (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (σ ⟨0, hn⟩).val + 1 ≤ opsAtLevel 1 (gaussJordanUExpr σ) := by
  rw [gaussJordanUExpr_of_pos hn, gaussJordanActiveClauses_def]
  rw [opsAtLevel_doublingChain_of_le_nestingLevel .and (.boolConst true)
    (stagedClauseAccum_ne_nil (gaussJordanStepClauses_ne_nil σ) (n - 1) (by omega))
    (activeClauses_level_ge_one σ (n - 1) (by omega))]
  exact activeClauses_opsAtLevel_one_sum_ge hn σ (n - 1) (by omega)

/-- Canonical duplicate-free enumeration of $\mathrm{Equiv.Perm}(\mathrm{Fin}\ n)$. -/
noncomputable def gaussJordanPermList (n : ℕ) : List (Equiv.Perm (Fin n)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).toList
@[simp] theorem length_gaussJordanPermList (n : ℕ) :
    (gaussJordanPermList n).length = Nat.factorial n := by
  rw [gaussJordanPermList, Finset.length_toList, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
/-- Duplicate-freeness of `gaussJordanPermList n`. -/
theorem nodup_gaussJordanPermList (n : ℕ) : (gaussJordanPermList n).Nodup := Finset.nodup_toList _
@[simp] theorem mem_gaussJordanPermList (σ : Equiv.Perm (Fin n)) :
    σ ∈ gaussJordanPermList n := Finset.mem_toList.mpr (Finset.mem_univ σ)
/-- Finite-conditional $Q$-determinant over `gaussJordanPermList n` with branch family `u`. -/
noncomputable def gaussJordanPermCondQDetRep
    (u : Equiv.Perm (Fin n) → QExpr (Fin n × Fin (n + 1))) :
    QDeterminantRep 0 n (Fin n × Fin (n + 1)) where
  part := AlgorithmPartition.pureCond n; uncondTerms := fun _ _ ↦ none
  condLength := fun _ _ ↦ (gaussJordanPermList n).length
  condTerms := fun i p ↦ match (gaussJordanPermList n)[p]? with
    | some σ => (fun _ ↦ some (u σ), fun _ ↦ some (gaussJordanWExpr σ i))
    | none => (fun _ ↦ none, fun _ ↦ none)
  infTerms := fun _ _ ↦ (fun _ ↦ none, fun _ ↦ none)
/-- Finite-conditional $Q$-determinant representation of $\mathcal{G}$. -/
noncomputable def gaussJordanQDetRep (n : ℕ) : QDeterminantRep 0 n (Fin n × Fin (n + 1)) :=
  gaussJordanPermCondQDetRep gaussJordanUExpr
/-- Realizability of `gaussJordanQDetRep n` ($I = \emptyset$). -/
theorem isRealizable_gaussJordanQDetRep (n : ℕ) : IsRealizable (gaussJordanQDetRep n) :=
  isRealizable_of_I_empty rfl
/-- Syntactic well-typedness of any permutation-indexed finite-conditional $Q$-determinant
`gaussJordanPermCondQDetRep u` whose branch guards `u σ` are boolean expressions. -/
theorem isWellTyped_gaussJordanPermCondQDetRep
    (u : Equiv.Perm (Fin n) → QExpr (Fin n × Fin (n + 1))) (hu : ∀ σ, (u σ).IsBoolExpr) :
    (gaussJordanPermCondQDetRep u).IsWellTyped where
  uncondReal _ hi := by change _ ∈ (∅ : Finset (Fin n)) at hi; simp at hi
  condLogical i _ _ j _ w hw := by
    dsimp only [gaussJordanPermCondQDetRep] at hw
    cases hget : (gaussJordanPermList n)[j]? with
    | none => simp [hget] at hw
    | some σ => simp only [hget, Option.some.injEq] at hw; exact hw ▸ hu σ
  condReal i _ _ j _ w hw := by
    dsimp only [gaussJordanPermCondQDetRep] at hw
    cases hget : (gaussJordanPermList n)[j]? with
    | none => simp [hget] at hw
    | some σ =>
        simp only [hget, Option.some.injEq] at hw; exact hw ▸ isRealExpr_gaussJordanWExpr σ i
  infLogical _ hi := by change _ ∈ (∅ : Finset (Fin n)) at hi; simp at hi
  infReal _ hi := by change _ ∈ (∅ : Finset (Fin n)) at hi; simp at hi
/-- Syntactic well-typedness of `gaussJordanQDetRep n`. -/
theorem isWellTyped_gaussJordanQDetRep (n : ℕ) : (gaussJordanQDetRep n).IsWellTyped :=
  isWellTyped_gaussJordanPermCondQDetRep gaussJordanUExpr isBoolExpr_gaussJordanUExpr
/-- End-to-end semantic evaluation of `gaussJordanQDetRep n` on `augMatrixOfSystem A b` when
`gaussJordanBranchCondition (augMatrixOfSystem A b) σ` holds. -/
theorem evalReal_gaussJordanQDetRep (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (hBranch : gaussJordanBranchCondition (augMatrixOfSystem A b) σ)
    (i : Fin n) :
    (gaussJordanQDetRep n).evalReal ParamTuple.empty (augMatrixInterp (augMatrixOfSystem A b)) i =
      some (gaussJordanSolution A b σ i) := by
  have hiC : i ∈ (gaussJordanQDetRep n).part.C := Finset.mem_univ i
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (mem_gaussJordanPermList σ)
  let j₀ : Fin ((gaussJordanQDetRep n).condLength i ParamTuple.empty) := ⟨idx, hidx⟩
  have hq : (gaussJordanPermList n)[idx]? = some σ :=
    (List.getElem?_eq_getElem hidx).trans (congrArg some hget)
  refine (gaussJordanQDetRep n).evalReal_of_mem_C_of_unique ParamTuple.empty
    (augMatrixInterp (augMatrixOfSystem A b)) hiC j₀ ?_ ?_ ?_
  · dsimp only [gaussJordanQDetRep, gaussJordanPermCondQDetRep]; rw [hq]
    exact evalBool_gaussJordanUExpr_of_branchCondition hBranch
  · dsimp only [gaussJordanQDetRep, gaussJordanPermCondQDetRep]; rw [hq]
    exact evalReal_gaussJordanWExpr A b σ
      (gaussJordanBranchCondition_pivot_ne_zero (augMatrixOfSystem A b) σ hBranch) i
  · intro j hj
    have hjlt : j.val < (gaussJordanPermList n).length := j.isLt
    let τ := (gaussJordanPermList n)[j.val]'hjlt
    have hqj : (gaussJordanPermList n)[j.val]? = some τ := List.getElem?_eq_getElem hjlt
    have hne : τ ≠ σ := fun hEq ↦ hj (Fin.ext
      ((nodup_gaussJordanPermList n).getElem_inj_iff.mp (hEq.trans hget.symm)))
    dsimp only [gaussJordanQDetRep, gaussJordanPermCondQDetRep]; rw [hqj]
    exact evalBool_gaussJordanUExpr_ne_some_true_of_ne hBranch hne

/-- Whenever $\det A \ne 0$, there exists a unique permutation $\sigma \in S_n$ satisfying
`gaussJordanBranchCondition (augMatrixOfSystem A b) σ`, and `gaussJordanQDetRep n` evaluates on
`augMatrixOfSystem A b` to the unique solution `gaussJordanSolution A b σ` of $A \vec{x} = \vec{b}$.
-/
theorem evalReal_gaussJordanQDetRep_of_det_ne_zero
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (hDet : A.det ≠ 0) :
    ∃! σ : Equiv.Perm (Fin n),
      gaussJordanBranchCondition (augMatrixOfSystem A b) σ ∧
      (∀ i : Fin n,
        (gaussJordanQDetRep n).evalReal ParamTuple.empty
          (augMatrixInterp (augMatrixOfSystem A b)) i =
          some (gaussJordanSolution A b σ i)) ∧
      Matrix.mulVec A (gaussJordanSolution A b σ) = b := by
  obtain ⟨σ, hBranch, hUniq⟩ := exists_gaussJordanBranchCondition_of_det_ne_zero A b hDet
  refine ⟨σ, ⟨hBranch, fun i ↦ evalReal_gaussJordanQDetRep A b σ hBranch i,
    gaussJordanSolution_mulVec A b σ
      (gaussJordanBranchCondition_pivot_ne_zero (augMatrixOfSystem A b) σ hBranch)⟩,
    fun τ hτ ↦ hUniq τ hτ.1⟩

private theorem finiteExprsUC_permCondQDetRep
    (u : Equiv.Perm (Fin n) → QExpr (Fin n × Fin (n + 1))) :
    finiteExprsUC (gaussJordanPermCondQDetRep u) ParamTuple.empty =
      (List.finRange n).flatMap fun i ↦
        (gaussJordanPermList n).flatMap fun σ ↦ [u σ, gaussJordanWExpr σ i] := by
  have hrng (xs : List (Equiv.Perm (Fin n)))
      (g : Equiv.Perm (Fin n) → List (QExpr (Fin n × Fin (n + 1)))) :
      (List.range xs.length).flatMap (fun p ↦ Option.elim xs[p]? [] g) = xs.flatMap g := by
    induction xs with | nil => rfl | cons x _ ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      exact congrArg (g x ++ ·) ih
  change ((List.finRange n).filter (· ∈ (∅ : Finset (Fin n)))).filterMap (fun _ ↦ none) ++
      ((List.finRange n).filter (· ∈ (Finset.univ : Finset (Fin n)))).flatMap (fun i ↦
        (List.range (gaussJordanPermList n).length).flatMap fun p ↦
          (((gaussJordanPermCondQDetRep u).condTerms i p).1 ParamTuple.empty).toList ++
            (((gaussJordanPermCondQDetRep u).condTerms i p).2 ParamTuple.empty).toList) = _
  rw [show (List.finRange n).filter (· ∈ (∅ : Finset (Fin n))) = [] by simp,
    show (List.finRange n).filter (· ∈ (Finset.univ : Finset (Fin n))) = List.finRange n by simp]
  simp only [List.filterMap_nil, List.nil_append]; congr 1; funext i
  rw [← hrng (gaussJordanPermList n)]; congr 1; funext p
  dsimp only [gaussJordanPermCondQDetRep]
  cases (gaussJordanPermList n)[p]? <;> rfl
private theorem algHeight_permCondQDetRep (hn : 2 ≤ n)
    (u : Equiv.Perm (Fin n) → QExpr (Fin n × Fin (n + 1)))
    (hu : ∀ σ, nestingLevel (u σ) ≤ 3 * n - 1) (stopIdx : Fin n → ℕ) :
    algHeight (gaussJordanPermCondQDetRep u) ParamTuple.empty stopIdx = 3 * n := by
  rw [algHeight_of_I_empty _ _ _ rfl, finiteExprsUC_permCondQDetRep]
  refine le_antisymm ?_ ?_
  · rw [maxNestingLevelOfExprs_le_iff]; intro w hw
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with ⟨_, _, _, rfl | rfl⟩ <;>
      [exact le_trans (hu _) (by omega); exact nestingLevel_gaussJordanWExpr_le _ _]
  · rw [← nestingLevel_gaussJordanWExpr_eq_three_mul hn (Equiv.refl _) ⟨0, by omega⟩ rfl]
    exact nestingLevel_le_maxNestingLevelOfExprs (by
      simp only [List.mem_flatMap, List.mem_finRange, mem_gaussJordanPermList, List.mem_cons,
        List.not_mem_nil, or_false, true_and]; exact ⟨⟨0, by omega⟩, Equiv.refl _, Or.inr rfl⟩)
/-- For $n \ge 2$, the algorithm height $D_{\mathcal{G}}$ of `gaussJordanQDetRep n` equals $3n$. -/
theorem algHeight_gaussJordanQDetRep (hn : 2 ≤ n) (stopIdx : Fin n → ℕ) :
    algHeight (gaussJordanQDetRep n) ParamTuple.empty stopIdx = 3 * n :=
  algHeight_permCondQDetRep hn _ (nestingLevel_gaussJordanUExpr_le hn) stopIdx

/-- Closed-form level-$1$ operation sum $\sum_{k=1}^n (k + n + 1)(n - 1)!$ on $W(n)$. -/
def gaussJordanLevel1Ops (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, (k + n + 1) * Nat.factorial (n - 1)
/-- Exact identity $2 \sum_{k=1}^n (k + n + 1)(n - 1)! = 3 (n + 1)!$ for $n \ge 1$. -/
theorem two_mul_gaussJordanLevel1Ops (hn : 1 ≤ n) :
    2 * gaussJordanLevel1Ops n = 3 * Nat.factorial (n + 1) := by
  have hid (m : ℕ) : 2 * (∑ k ∈ Finset.Icc 1 m, k) = m * (m + 1) := by
    induction m with | zero => rfl | succ m ih =>
        rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]; linarith
  have hsplit : ∑ k ∈ Finset.Icc 1 n, (k + n + 1) =
      (∑ k ∈ Finset.Icc 1 n, k) + ∑ _k ∈ Finset.Icc 1 n, (n + 1) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at hsplit
  have hsum : 2 * (∑ k ∈ Finset.Icc 1 n, (k + n + 1)) = 3 * (n + 1) * n := by linarith [hid n]
  rcases n with _ | m; · omega
  · unfold gaussJordanLevel1Ops; rw [← Finset.sum_mul, ← mul_assoc, hsum]
    simp only [Nat.add_sub_cancel, Nat.factorial_succ]; ring
/-- Real-cast identity $(\mathrm{gaussJordanLevel1Ops}\ n : \mathbb{R}) = \frac{3}{2}(n + 1)!$. -/
theorem gaussJordanLevel1Ops_cast_real (hn : 1 ≤ n) :
    (gaussJordanLevel1Ops n : ℝ) = (3 / 2 : ℝ) * (Nat.factorial (n + 1) : ℝ) := by
  have h : (2 * gaussJordanLevel1Ops n : ℝ) = (3 * Nat.factorial (n + 1) : ℕ) := by
    exact_mod_cast two_mul_gaussJordanLevel1Ops hn
  push_cast at h; linarith

private theorem list_flatMap_map_sum {α β : Type*} (xs : List α) (g : α → List β) (f : β → ℕ) :
    ((xs.flatMap g).map f).sum = (xs.map (fun x ↦ ((g x).map f).sum)).sum := by
  induction xs <;> simp [List.flatMap_cons, *]
private theorem sum_map_of_nodup_univ {α : Type*} [Fintype α] {xs : List α}
    (hnd : xs.Nodup) (hmem : ∀ a : α, a ∈ xs) (f : α → ℕ) : (xs.map f).sum = ∑ a : α, f a := by
  classical
  have hset : xs.toFinset = Finset.univ := by ext a; simp [hmem a]
  rw [← List.sum_toFinset f hnd, hset]
private theorem sum_perm_eval_eq_gaussJordanLevel1Ops (hn : 0 < n) :
    (∑ σ : Equiv.Perm (Fin n), ((σ ⟨0, hn⟩).val + 1 + n + 1)) = gaussJordanLevel1Ops n := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hcardEq (d : Fin n) : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i₀ = d)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i₀ = i₀)).card :=
    Finset.card_bij (fun σ _ ↦ Equiv.swap d i₀ * σ)
      (fun _ h ↦ by simp_all [Equiv.Perm.mul_apply]) (fun _ _ _ _ ↦ mul_left_cancel)
      (fun τ h ↦ ⟨Equiv.swap d i₀ * τ, by simp_all [Equiv.Perm.mul_apply],
        by simp [← mul_assoc]⟩)
  have hfibCard (c : Fin n) : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i₀ = c)).card =
      Nat.factorial (n - 1) := by
    have htot := Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) ↦ σ i₀)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hcardEq, Finset.sum_const,
      smul_eq_mul] at htot
    rcases n with _ | m; · omega
    · rw [Nat.factorial_succ] at htot; rw [hcardEq c, Nat.add_sub_cancel]
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) htot.symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) ↦ σ i₀)
    (fun _ _ ↦ Finset.mem_univ _), Finset.sum_congr rfl fun c _ ↦ by
    rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2],
      Finset.sum_const, hfibCard c, smul_eq_mul, mul_comm]]
  exact Finset.sum_bij (fun (c : Fin n) _ ↦ c.val + 1)
    (fun c _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
      by have := Finset.mem_Icc.mp hk; dsimp; omega⟩) (fun _ _ ↦ rfl)
/-- For $n \ge 2$, `finiteExprsUC (gaussJordanQDetRep n) ParamTuple.empty` has at least
`gaussJordanLevel1Ops n` level-$1$ operations. -/
theorem opsAtLevelSum_one_gaussJordanQDetRep_ge (hn : 2 ≤ n) :
    gaussJordanLevel1Ops n ≤
      opsAtLevelSum 1 (finiteExprsUC (gaussJordanQDetRep n) ParamTuple.empty) := by
  have hpos : 0 < n := by omega
  change gaussJordanLevel1Ops n ≤
    ((finiteExprsUC (gaussJordanPermCondQDetRep gaussJordanUExpr) ParamTuple.empty).map
      (opsAtLevel 1)).sum
  rw [finiteExprsUC_permCondQDetRep, list_flatMap_map_sum]
  simp_rw [list_flatMap_map_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, sum_map_of_nodup_univ (nodup_gaussJordanPermList n) mem_gaussJordanPermList]
  rw [sum_map_of_nodup_univ (List.nodup_finRange n) List.mem_finRange, Finset.sum_comm,
    ← sum_perm_eval_eq_gaussJordanLevel1Ops hpos]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hu := Nat.mul_le_mul (by omega : 1 ≤ n) (opsAtLevel_one_gaussJordanUExpr_ge hpos σ)
  have hw := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    opsAtLevel_one_gaussJordanWExpr_ge_two hn σ i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul] at hu hw
  omega
private theorem exists_nodup_sublist_gaussJordanQDetRep_opsAtLevelSum_ge (hn : 2 ≤ n) :
    ∃ xs : List (QExpr (Fin n × Fin (n + 1))),
      xs.Nodup ∧ (∀ w ∈ xs, w ∈ finiteExprsUC (gaussJordanQDetRep n) ParamTuple.empty) ∧
        gaussJordanLevel1Ops n ≤ opsAtLevelSum 1 xs := by
  have hpos : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hpos⟩
  let us : List (QExpr (Fin n × Fin (n + 1))) := (gaussJordanPermList n).map gaussJordanUExpr
  let ws : List (QExpr (Fin n × Fin (n + 1))) := (gaussJordanPermList n).flatMap fun σ ↦
    (List.finRange n).map fun i ↦ gaussJordanWExpr σ i
  refine ⟨us ++ ws, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨(nodup_gaussJordanPermList n).map gaussJordanUExpr_injective, ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun σ _ ↦ (List.nodup_finRange n).map
          (fun _ _ h ↦ (gaussJordanWExpr_injective h).2), ?_⟩
      refine (nodup_gaussJordanPermList n).pairwise_of_forall_ne fun σ₁ _ σ₂ _ hne ↦ ?_
      intro w hw1 hw2
      rcases List.mem_map.mp hw1 with ⟨i₁, _, rfl⟩
      rcases List.mem_map.mp hw2 with ⟨i₂, _, hEq⟩
      exact hne (gaussJordanWExpr_injective hEq.symm).1
    · intro a ha b hb
      rcases List.mem_map.mp ha with ⟨τ, _, rfl⟩
      rcases List.mem_flatMap.mp hb with ⟨σ, _, hb'⟩
      rcases List.mem_map.mp hb' with ⟨i, _, rfl⟩
      exact gaussJordanUExpr_ne_gaussJordanWExpr τ σ i
  · intro w hw
    change w ∈ finiteExprsUC (gaussJordanPermCondQDetRep gaussJordanUExpr) ParamTuple.empty
    rw [finiteExprsUC_permCondQDetRep]
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false, us, ws] at hw ⊢
    rcases hw with ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, i, _, rfl⟩
    · exact ⟨i₀, σ, hσ, Or.inl rfl⟩
    · exact ⟨i, σ, hσ, Or.inr rfl⟩
  · change gaussJordanLevel1Ops n ≤ ((us ++ ws).map (opsAtLevel 1)).sum
    rw [List.map_append, List.sum_append]
    have hus : (us.map (opsAtLevel 1)).sum =
        ∑ σ : Equiv.Perm (Fin n), opsAtLevel 1 (gaussJordanUExpr σ) := by
      dsimp only [us]; rw [List.map_map]
      exact sum_map_of_nodup_univ (nodup_gaussJordanPermList n) mem_gaussJordanPermList _
    have hws : (ws.map (opsAtLevel 1)).sum =
        ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, opsAtLevel 1 (gaussJordanWExpr σ i) := by
      dsimp only [ws]
      rw [list_flatMap_map_sum,
        sum_map_of_nodup_univ (nodup_gaussJordanPermList n) mem_gaussJordanPermList]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [List.map_map]
      exact sum_map_of_nodup_univ (List.nodup_finRange n) List.mem_finRange _
    rw [hus, hws, ← Finset.sum_add_distrib, ← sum_perm_eval_eq_gaussJordanLevel1Ops hpos]
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    have hu := opsAtLevel_one_gaussJordanUExpr_ge hpos σ
    have hw := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      opsAtLevel_one_gaussJordanWExpr_ge_two hn σ i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hw
    omega
/-- For $n \ge 2$, the algorithm width $P_{\mathcal{G}}$ of `gaussJordanQDetRep n` satisfies
$P_{\mathcal{G}} \ge \frac{3}{2}(n + 1)!$. -/
theorem algWidthUC_gaussJordanQDetRep_ge (hn : 2 ≤ n) :
    (3 / 2 : ℝ) * (Nat.factorial (n + 1) : ℝ) ≤
      (algWidthUC (gaussJordanQDetRep n) ParamTuple.empty : ℝ) := by
  rw [← gaussJordanLevel1Ops_cast_real (by omega)]
  have hD :
      maxNestingLevelOfExprs (finiteExprsUC (gaussJordanQDetRep n) ParamTuple.empty) = 3 * n :=
    (algHeight_of_I_empty (gaussJordanQDetRep n) ParamTuple.empty (fun _ ↦ 0) rfl).symm.trans
      (algHeight_gaussJordanQDetRep hn (fun _ ↦ 0))
  exact_mod_cast le_trans (opsAtLevelSum_one_gaussJordanQDetRep_ge hn)
    (hD ▸ opsAtLevelSum_le_algWidthOfExprs _ (le_refl 1) (by omega : 1 ≤ 3 * n))
/-- For $n \ge 2$, the expression-deduplicated unconditional algorithm width
`algWidthUCDedup (gaussJordanQDetRep n) ParamTuple.empty` satisfies
$P_{\mathcal{G}} \ge \frac{3}{2}(n + 1)!$. -/
theorem algWidthUCDedup_gaussJordanQDetRep_ge (hn : 2 ≤ n) :
    (3 / 2 : ℝ) * (Nat.factorial (n + 1) : ℝ) ≤
      (algWidthUCDedup (gaussJordanQDetRep n) ParamTuple.empty : ℝ) := by
  rw [← gaussJordanLevel1Ops_cast_real (by omega)]
  obtain ⟨xs, hnd, hsub, hsum⟩ := exists_nodup_sublist_gaussJordanQDetRep_opsAtLevelSum_ge hn
  have hD :
      1 ≤ maxNestingLevelOfExprs (finiteExprsUC (gaussJordanQDetRep n) ParamTuple.empty) := by
    rw [← algHeight_of_I_empty (gaussJordanQDetRep n) ParamTuple.empty (fun _ ↦ 0) rfl,
      algHeight_gaussJordanQDetRep hn (fun _ ↦ 0)]
    omega
  exact_mod_cast le_trans hsum
    (opsAtLevelSum_le_algWidthOfExprsDedup_of_nodup hnd hsub le_rfl hD)
/-- For $n \ge 2$, the expression-deduplicated active algorithm width
`algWidthActiveDedup (gaussJordanQDetRep n) ParamTuple.empty stopIdx` satisfies
$P_{\mathcal{G}} \ge \frac{3}{2}(n + 1)!$. -/
theorem algWidthActiveDedup_gaussJordanQDetRep_ge (hn : 2 ≤ n) (stopIdx : Fin n → ℕ) :
    (3 / 2 : ℝ) * (Nat.factorial (n + 1) : ℝ) ≤
      (algWidthActiveDedup (gaussJordanQDetRep n) ParamTuple.empty stopIdx : ℝ) := by
  rw [algWidthActiveDedup_of_I_empty _ _ _ rfl]
  exact algWidthUCDedup_gaussJordanQDetRep_ge hn
/-- Complete parallelism resource theorem for `gaussJordanQDetRep n` ($n \ge 2$). -/
theorem gaussJordan_parallelism_resource (hn : 2 ≤ n) (stopIdx : Fin n → ℕ) :
    IsRealizable (gaussJordanQDetRep n) ∧
      algHeight (gaussJordanQDetRep n) ParamTuple.empty stopIdx = 3 * n ∧
      (3 / 2 : ℝ) * (Nat.factorial (n + 1) : ℝ) ≤
        (algWidthUC (gaussJordanQDetRep n) ParamTuple.empty : ℝ) ∧
      (3 / 2 : ℝ) * (Nat.factorial (n + 1) : ℝ) ≤
        (algWidthActive (gaussJordanQDetRep n) ParamTuple.empty stopIdx : ℝ) ∧
      (gaussJordanQDetRep n).IsWellTyped ∧
      (3 / 2 : ℝ) * (Nat.factorial (n + 1) : ℝ) ≤
        (algWidthUCDedup (gaussJordanQDetRep n) ParamTuple.empty : ℝ) ∧
      (3 / 2 : ℝ) * (Nat.factorial (n + 1) : ℝ) ≤
        (algWidthActiveDedup (gaussJordanQDetRep n) ParamTuple.empty stopIdx : ℝ) ∧
      (∀ (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
        gaussJordanBranchCondition (augMatrixOfSystem A b) σ → ∀ i : Fin n,
          (gaussJordanQDetRep n).evalReal ParamTuple.empty
            (augMatrixInterp (augMatrixOfSystem A b)) i =
            some (gaussJordanSolution A b σ i)) ∧
      (∀ (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ), A.det ≠ 0 →
        ∃! σ : Equiv.Perm (Fin n),
          gaussJordanBranchCondition (augMatrixOfSystem A b) σ ∧
          (∀ i : Fin n,
            (gaussJordanQDetRep n).evalReal ParamTuple.empty
              (augMatrixInterp (augMatrixOfSystem A b)) i =
              some (gaussJordanSolution A b σ i)) ∧
          Matrix.mulVec A (gaussJordanSolution A b σ) = b) := by
  have hw := algWidthUC_gaussJordanQDetRep_ge hn
  refine ⟨isRealizable_gaussJordanQDetRep n, algHeight_gaussJordanQDetRep hn stopIdx, hw, ?_,
    isWellTyped_gaussJordanQDetRep n, algWidthUCDedup_gaussJordanQDetRep_ge hn,
    algWidthActiveDedup_gaussJordanQDetRep_ge hn stopIdx,
    fun A b σ hBranch i ↦ evalReal_gaussJordanQDetRep A b σ hBranch i,
    fun A b hDet ↦ evalReal_gaussJordanQDetRep_of_det_ne_zero A b hDet⟩
  rwa [algWidthActive_of_I_empty _ _ _ rfl]

/-! ### Proposition 2 Clarification at $n = 2$ Under Subexpression Deduplication -/

private inductive GJ2Expr : Type
  | const0
  | boolConst (b : Bool)
  | var (b : Fin 2 × Fin 3)
  | paren (w : GJ2Expr)
  | unary (f : UnaryOp) (w : GJ2Expr)
  | binary (g : BinaryOp) (w v : GJ2Expr)
  deriving DecidableEq

private def liftGJ2 : GJ2Expr → QExpr (Fin 2 × Fin 3)
  | .const0 => .const 0
  | .boolConst b => .boolConst b
  | .var b => .var b
  | .paren w => .paren (liftGJ2 w)
  | .unary f w => .unary f (liftGJ2 w)
  | .binary g w v => .binary g (liftGJ2 w) (liftGJ2 v)

private def eraseGJ2 : QExpr (Fin 2 × Fin 3) → GJ2Expr
  | .const _ => .const0
  | .boolConst b => .boolConst b
  | .var b => .var b
  | .paren w => .paren (eraseGJ2 w)
  | .unary f w => .unary f (eraseGJ2 w)
  | .binary g w v => .binary g (eraseGJ2 w) (eraseGJ2 v)

private theorem liftGJ2_injective : Function.Injective liftGJ2 := by
  intro x y h
  induction x generalizing y with
  | const0 => cases y <;> simp [liftGJ2] at h; rfl
  | boolConst b => cases y <;> simp [liftGJ2] at h; simp [h]
  | var b => cases y <;> simp [liftGJ2] at h; simp [h]
  | paren w ih => cases y with
    | paren w' => simp only [liftGJ2, QExpr.paren.injEq] at h; exact congrArg _ (ih h)
    | _ => simp [liftGJ2] at h
  | unary f w ih => cases y with
    | unary f' w' =>
        simp only [liftGJ2, QExpr.unary.injEq] at h
        exact h.1 ▸ congrArg _ (ih h.2)
    | _ => simp [liftGJ2] at h
  | binary g w v ihw ihv => cases y with
    | binary g' w' v' =>
        simp only [liftGJ2, QExpr.binary.injEq] at h
        exact h.1 ▸ congrArg₂ _ (ihw h.2.1) (ihv h.2.2)
    | _ => simp [liftGJ2] at h

private def onlyZeroConst {B : Type*} : QExpr B → Prop
  | .const c => c = 0
  | .boolConst _ | .var _ => True
  | .paren w | .unary _ w => onlyZeroConst w
  | .binary _ w v => onlyZeroConst w ∧ onlyZeroConst v

private theorem liftGJ2_eraseGJ2 {w : QExpr (Fin 2 × Fin 3)} (hw : onlyZeroConst w) :
    liftGJ2 (eraseGJ2 w) = w := by
  induction w with
  | const c => simp [onlyZeroConst] at hw; simp [eraseGJ2, liftGJ2, hw]
  | boolConst _ | var _ => rfl
  | paren w ih => simp [eraseGJ2, liftGJ2, ih hw]
  | unary f w ih => simp [eraseGJ2, liftGJ2, ih hw]
  | binary g w v ihw ihv =>
      simp only [onlyZeroConst] at hw
      simp [eraseGJ2, liftGJ2, ihw hw.1, ihv hw.2]

private theorem onlyZeroConst_opSubexprsAtLevel {B : Type*}
    (r : ℕ) {w : QExpr B} (hw : onlyZeroConst w) :
    ∀ e ∈ opSubexprsAtLevel r w, onlyZeroConst e := by
  induction w with
  | const _ => intro e he; simp at he
  | boolConst _ => intro e he; simp at he
  | var _ => intro e he; simp at he
  | paren w ih => exact ih hw
  | unary f w ih =>
      intro e he
      simp only [opSubexprsAtLevel_unary, List.mem_append] at he
      rcases he with hew | heite
      · exact ih hw e hew
      · split_ifs at heite
        · simp only [List.mem_singleton] at heite; exact heite ▸ hw
        · simp at heite
  | binary g w v ihw ihv =>
      intro e he
      simp only [onlyZeroConst] at hw
      simp only [opSubexprsAtLevel_binary, List.mem_append] at he
      rcases he with (hew | hev) | heite
      · exact ihw hw.1 e hew
      · exact ihv hw.2 e hev
      · split_ifs at heite
        · simp only [List.mem_singleton] at heite; exact heite ▸ hw
        · simp at heite

private theorem onlyZeroConst_gaussJordanExprAux (σ : Equiv.Perm (Fin n)) :
    ∀ (m : ℕ) (hm : m ≤ n) (i : Fin n) (j : Fin (n + 1)),
      onlyZeroConst (gaussJordanExprAux σ m hm i j)
  | 0, _, _, _ => trivial
  | m + 1, hm, i, j => by
      have ih := onlyZeroConst_gaussJordanExprAux σ m (Nat.le_of_succ_le hm)
      rw [gaussJordanExprAux_succ]; dsimp only
      split_ifs
      · exact ⟨ih _ _, ih _ _⟩
      · exact ⟨ih _ _, ⟨⟨ih _ _, ih _ _⟩, ih _ _⟩⟩

private theorem onlyZeroConst_doublingStep {B : Type*} :
    ∀ {xs : List (QExpr B)}, (∀ z ∈ xs, onlyZeroConst z) →
      ∀ w ∈ doublingStep .and xs, onlyZeroConst w
  | [], _, _, hw => by simp at hw
  | [x], hxs, w, hw => by
      simp only [doublingStep_singleton, List.mem_singleton] at hw
      exact hw ▸ hxs _ List.mem_cons_self
  | x :: y :: rest, hxs, w, hw => by
      simp only [doublingStep_pair_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact ⟨hxs x List.mem_cons_self,
          hxs y (List.mem_cons_of_mem x List.mem_cons_self)⟩
      · exact onlyZeroConst_doublingStep
          (fun z hz ↦ hxs z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz))) w hw'

private theorem onlyZeroConst_gaussJordanUExpr (σ : Equiv.Perm (Fin n)) :
    onlyZeroConst (gaussJordanUExpr σ) := by
  have hstep (s : Fin n) : ∀ c ∈ gaussJordanStepClauses σ s, onlyZeroConst c := by
    intro c hc
    rw [gaussJordanStepClauses_def] at hc
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hc
    rcases hc with ⟨_, _, rfl⟩ | rfl
    · exact ⟨onlyZeroConst_gaussJordanExprAux σ _ _ _ _, rfl⟩
    · exact ⟨onlyZeroConst_gaussJordanExprAux σ _ _ _ _, rfl⟩
  have hacc : ∀ (k : ℕ) (hk : k < n),
      ∀ z ∈ stagedClauseAccum (gaussJordanStepClauses σ) k hk, onlyZeroConst z := by
    intro k
    induction k with
    | zero => intro hk z hz; rw [stagedClauseAccum_zero] at hz; exact hstep ⟨0, hk⟩ z hz
    | succ k ih =>
        intro hk z hz
        rw [stagedClauseAccum_succ, doublingStep3_def] at hz
        rcases List.mem_append.mp hz with hp | hs
        · exact onlyZeroConst_doublingStep (onlyZeroConst_doublingStep
            (onlyZeroConst_doublingStep (ih (Nat.lt_of_succ_lt hk)))) z hp
        · exact hstep ⟨k + 1, hk⟩ z hs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [gaussJordanUExpr_of_zero rfl]; exact trivial
  · rw [gaussJordanUExpr_of_pos hn, gaussJordanActiveClauses_def]
    exact doublingChain_of_closed .and (.boolConst true) onlyZeroConst trivial
      (fun hx hy ↦ ⟨hx, hy⟩) (hacc _ _)

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases (by omega : i.val = 0 ∨ i.val = 1) with h | h <;> [left; right] <;> exact Fin.ext h

private theorem perm_fin2_eq (σ : Equiv.Perm (Fin 2)) :
    σ = Equiv.refl (Fin 2) ∨ σ = Equiv.swap (0 : Fin 2) 1 := by
  rcases fin2_cases (σ 0) with h0 | h0 <;> rcases fin2_cases (σ 1) with h1 | h1
  · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  · left; exact Equiv.Perm.ext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp [h0, h1]
  · right; exact Equiv.Perm.ext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp [h0, h1]
  · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)

private def gj2Exprs : List (QExpr (Fin 2 × Fin 3)) :=
  [gaussJordanUExpr (Equiv.refl (Fin 2)),
   gaussJordanWExpr (Equiv.refl (Fin 2)) 0,
   gaussJordanWExpr (Equiv.refl (Fin 2)) 1,
   gaussJordanUExpr (Equiv.swap (0 : Fin 2) 1),
   gaussJordanWExpr (Equiv.swap (0 : Fin 2) 1) 0,
   gaussJordanWExpr (Equiv.swap (0 : Fin 2) 1) 1]

private theorem mem_finiteExprsUC_gj2_iff (w : QExpr (Fin 2 × Fin 3)) :
    w ∈ finiteExprsUC (gaussJordanQDetRep 2) ParamTuple.empty ↔ w ∈ gj2Exprs := by
  change w ∈ finiteExprsUC (gaussJordanPermCondQDetRep gaussJordanUExpr) ParamTuple.empty ↔ _
  rw [finiteExprsUC_permCondQDetRep]
  simp only [List.mem_flatMap, List.mem_finRange, mem_gaussJordanPermList, List.mem_cons,
    List.not_mem_nil, or_false, true_and, gj2Exprs]
  constructor
  · rintro ⟨i, σ, rfl | rfl⟩
    · rcases perm_fin2_eq σ with rfl | rfl <;> simp
    · rcases perm_fin2_eq σ with rfl | rfl <;> rcases fin2_cases i with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, Equiv.refl (Fin 2), Or.inl rfl⟩
    · exact ⟨0, Equiv.refl (Fin 2), Or.inr rfl⟩
    · exact ⟨1, Equiv.refl (Fin 2), Or.inr rfl⟩
    · exact ⟨0, Equiv.swap 0 1, Or.inl rfl⟩
    · exact ⟨0, Equiv.swap 0 1, Or.inr rfl⟩
    · exact ⟨1, Equiv.swap 0 1, Or.inr rfl⟩

private theorem card_opFinsetAtLevel_gj2 (r : ℕ) :
    (opFinsetAtLevel r (finiteExprsUC (gaussJordanQDetRep 2) ParamTuple.empty)).card =
      ((gj2Exprs.flatMap (opSubexprsAtLevel r)).map eraseGJ2).toFinset.card := by
  classical
  have hop : opFinsetAtLevel r (finiteExprsUC (gaussJordanQDetRep 2) ParamTuple.empty) =
      opFinsetAtLevel r gj2Exprs := by
    ext e; simp [mem_opFinsetAtLevel, mem_finiteExprsUC_gj2_iff]
  have hzero : ∀ w ∈ gj2Exprs, onlyZeroConst w := by
    intro w hw
    simp only [gj2Exprs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact onlyZeroConst_gaussJordanUExpr _
    · exact onlyZeroConst_gaussJordanExprAux _ _ _ _ _
    · exact onlyZeroConst_gaussJordanExprAux _ _ _ _ _
    · exact onlyZeroConst_gaussJordanUExpr _
    · exact onlyZeroConst_gaussJordanExprAux _ _ _ _ _
    · exact onlyZeroConst_gaussJordanExprAux _ _ _ _ _
  have himg : opFinsetAtLevel r gj2Exprs =
      ((gj2Exprs.flatMap (opSubexprsAtLevel r)).map eraseGJ2).toFinset.image liftGJ2 := by
    ext e
    simp only [mem_opFinsetAtLevel, Finset.mem_image, List.mem_toFinset, List.mem_map,
      List.mem_flatMap]
    constructor
    · rintro ⟨w, hw, hew⟩
      exact ⟨eraseGJ2 e, ⟨e, ⟨w, hw, hew⟩, rfl⟩,
        liftGJ2_eraseGJ2 (onlyZeroConst_opSubexprsAtLevel r (hzero w hw) e hew)⟩
    · rintro ⟨_, ⟨e', ⟨w, hw, hew⟩, rfl⟩, rfl⟩
      rw [liftGJ2_eraseGJ2 (onlyZeroConst_opSubexprsAtLevel r (hzero w hw) e' hew)]
      exact ⟨w, hw, hew⟩
  rw [hop, himg, Finset.card_image_of_injective _ liftGJ2_injective]

/-- Under subexpression deduplication (`algOpWidthUC`), `gaussJordanQDetRep 2` has exact width `7`
(strictly below `9 = (3 / 2) * 3!`), whereas list width `algWidthUC` and expression-deduplicated
width `algWidthUCDedup` satisfy `≥ (3 / 2) * (n + 1)!` in accordance with Eq. `(\ref{P})`. -/
theorem algOpWidthUC_gaussJordanQDetRep_two :
    algOpWidthUC (gaussJordanQDetRep 2) ParamTuple.empty = 7 := by
  have hD :
      maxNestingLevelOfExprs (finiteExprsUC (gaussJordanQDetRep 2) ParamTuple.empty) = 6 :=
    (algHeight_of_I_empty (gaussJordanQDetRep 2) ParamTuple.empty (fun _ ↦ 0) rfl).symm.trans
      (algHeight_gaussJordanQDetRep (by omega : 2 ≤ 2) (fun _ ↦ 0))
  rw [show algOpWidthUC (gaussJordanQDetRep 2) ParamTuple.empty =
      algOpWidthOfExprs (finiteExprsUC (gaussJordanQDetRep 2) ParamTuple.empty) 6 from hD ▸ rfl]
  refine le_antisymm ?_ ?_
  · rw [algOpWidthOfExprs_le_iff]
    intro r hr1 hr6
    rw [card_opFinsetAtLevel_gj2]
    rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · calc
      7 = (opFinsetAtLevel 1 (finiteExprsUC (gaussJordanQDetRep 2) ParamTuple.empty)).card := by
        rw [card_opFinsetAtLevel_gj2]; decide
      _ ≤ algOpWidthOfExprs (finiteExprsUC (gaussJordanQDetRep 2) ParamTuple.empty) 6 :=
        card_opFinsetAtLevel_le_algOpWidthOfExprs _ (by omega) (by omega)

/-- Strict gap `algOpWidthUC (gaussJordanQDetRep 2) ParamTuple.empty < (3 / 2) * 3!` contrasting
subexpression deduplication (`7`) with Proposition 2's expression-level bound (`9`). -/
theorem algOpWidthUC_gaussJordanQDetRep_two_lt :
    (algOpWidthUC (gaussJordanQDetRep 2) ParamTuple.empty : ℝ) <
      (3 / 2 : ℝ) * (Nat.factorial (2 + 1) : ℝ) := by
  rw [algOpWidthUC_gaussJordanQDetRep_two]
  norm_num [Nat.factorial]

/-! ### Maximal-Magnitude Column-Pivoting Variant $\mathcal{B}$ -/

/-- Maximal-magnitude pivot selection predicate over columns outside `usedCols`. -/
def isMaxAbsInRemainingCols (row : Fin n → ℝ) (usedCols : Finset (Fin n)) (jl : Fin n) : Prop :=
  jl ∉ usedCols ∧ row jl ≠ 0 ∧ ∀ j : Fin n, j ∉ usedCols → |row j| ≤ |row jl|
/-- Existence of a maximal-magnitude pivot column whenever an unused entry is nonzero. -/
theorem exists_isMaxAbsInRemainingCols (row : Fin n → ℝ) (usedCols : Finset (Fin n))
    (hne : ∃ j : Fin n, j ∉ usedCols ∧ row j ≠ 0) :
    ∃ jl : Fin n, isMaxAbsInRemainingCols row usedCols jl := by
  classical
  rcases hne with ⟨j0, hj0_u, hj0_ne⟩
  obtain ⟨jl, hm, hmax⟩ := (Finset.univ.filter (· ∉ usedCols)).exists_max_image (|row ·|)
    ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hj0_u⟩⟩
  exact ⟨jl, (Finset.mem_filter.mp hm).2, abs_pos.mp (lt_of_lt_of_le (abs_pos.mpr hj0_ne)
    (hmax j0 (Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hj0_u⟩))),
    fun j hj ↦ hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩
/-- Uneliminated columns at step $s$ other than $\sigma(s)$. -/
def remOtherCols (σ : Equiv.Perm (Fin n)) (s : Fin n) : List (Fin n) :=
  filterUnelimCols σ s (fun j ↦ decide (j ≠ σ s))
/-- Membership characterization for `remOtherCols`. -/
theorem mem_remOtherCols (σ : Equiv.Perm (Fin n)) (s j : Fin n) :
    j ∈ remOtherCols σ s ↔ j ≠ σ s ∧ ∀ r : Fin n, r.val < s.val → j ≠ σ r := by
  rw [remOtherCols, mem_filterUnelimCols, decide_eq_true_eq]
/-- Maximal-pivoting comparison clauses at step $s$ along $\sigma$. -/
def gaussJordanMaxPivotStepClauses (σ : Equiv.Perm (Fin n)) (s : Fin n) :
    List (QExpr (Fin n × Fin (n + 1))) :=
  let prev := gaussJordanExprAux σ s.val (Nat.le_of_lt s.isLt)
  (remOtherCols σ s).map (fun j ↦ .binary .le (.unary .abs (prev s (Fin.castSucc j)))
      (.unary .abs (prev s (Fin.castSucc (σ s))))) ++
    [.binary .ne (prev s (Fin.castSucc (σ s))) (.const 0)]
/-- Step $s$ of $\mathcal{B}$ generates $n - s$ comparison clauses. -/
theorem length_gaussJordanMaxPivotStepClauses (σ : Equiv.Perm (Fin n)) (s : Fin n) :
    (gaussJordanMaxPivotStepClauses σ s).length = n - s.val := by
  simp only [gaussJordanMaxPivotStepClauses, List.length_append, List.length_map,
    List.length_singleton]
  refine card_unelimCols_insert_eq σ s _ (by simp) fun j ↦ ?_
  rw [mem_filterUnelimCols, decide_eq_true_eq]
  exact ⟨fun h r hr ↦ h.elim (fun heq h' ↦ absurd (congrArg Fin.val (σ.injective
    (heq ▸ h').symm)) (ne_of_lt hr)) fun ⟨_, h'⟩ ↦ h' r hr, fun h ↦
    (eq_or_ne j (σ s)).elim (· ▸ Or.inl rfl) fun hne ↦ Or.inr ⟨hne, h⟩⟩
/-- Every step-$s$ maximal-pivoting comparison clause has nesting level at most $3s + 2$. -/
theorem nestingLevel_mem_gaussJordanMaxPivotStepClauses_le (σ : Equiv.Perm (Fin n)) (s : Fin n)
    {c : QExpr (Fin n × Fin (n + 1))} (hc : c ∈ gaussJordanMaxPivotStepClauses σ s) :
    nestingLevel c ≤ 3 * s.val + 2 := by
  simp only [gaussJordanMaxPivotStepClauses, List.mem_append, List.mem_map,
    List.mem_singleton] at hc
  rcases hc with ⟨j, _, rfl⟩ | rfl <;>
    (simp only [nestingLevel_binary, nestingLevel_unary, nestingLevel_gaussJordanExprAux_self,
      nestingLevel_const]; omega)
/-- Active maximal-pivoting clauses accumulated through step $k < n$. -/
def gaussJordanMaxPivotActiveClauses (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : k < n) :
    List (QExpr (Fin n × Fin (n + 1))) := stagedClauseAccum (gaussJordanMaxPivotStepClauses σ) k hk
/-- Syntactic logical branch condition $u_\sigma^{\mathcal{B}}$ for $\mathcal{B}$. -/
def gaussJordanMaxPivotUExpr (σ : Equiv.Perm (Fin n)) : QExpr (Fin n × Fin (n + 1)) :=
  if hn2 : 2 ≤ n then
    let sLast : Fin n := ⟨n - 1, by omega⟩
    .binary .and (doublingChain .and (.boolConst true)
      (gaussJordanMaxPivotActiveClauses σ (n - 2) (by omega))) (.binary .ne
        (gaussJordanExprAux σ (n - 1) (by omega) sLast (Fin.castSucc (σ sLast))) (.const 0))
  else if hn1 : 1 ≤ n then
    .binary .ne
      (gaussJordanExprAux σ 0 (Nat.zero_le n) ⟨0, hn1⟩ (Fin.castSucc (σ ⟨0, hn1⟩))) (.const 0)
  else .boolConst true
/-- For $n \ge 2$ and every $\sigma \in S_n$, `gaussJordanMaxPivotUExpr σ` has level $3n - 1$. -/
theorem nestingLevel_gaussJordanMaxPivotUExpr_eq (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    nestingLevel (gaussJordanMaxPivotUExpr σ) = 3 * n - 1 := by
  have hk : n - 2 < n := by omega
  have h1 := nestingLevel_doublingChain_le .and (.boolConst true)
    (stagedClauseAccum_ne_nil (fun s ↦ by simp [gaussJordanMaxPivotStepClauses]) (n - 2) hk)
    (stagedClauseAccum_level_le (nestingLevel_mem_gaussJordanMaxPivotStepClauses_le σ) (n - 2) hk)
  have hlen : (stagedClauseAccum (gaussJordanMaxPivotStepClauses σ) (n - 2) hk).length ≤ 4 := by
    rw [stagedClauseAccum_length_eq (length_gaussJordanMaxPivotStepClauses σ)]
    rcases eq_or_lt_of_le hn with rfl | hn3; · decide
    · have := (show n - 1 - 1 = n - 2 by omega) ▸ gaussJordanM_pred_eq_two (n := n - 1) (by omega)
      have := gaussJordanM_le_pred_add_two (n := n) (k := n - 2) (by omega) (by omega); omega
  have hclog := le_trans (Nat.clog_mono_right 2 hlen) (by decide : Nat.clog 2 4 ≤ 2)
  have hlast := nestingLevel_gaussJordanExprAux_self σ ⟨n - 1, by omega⟩
    (Fin.castSucc (σ ⟨n - 1, by omega⟩))
  dsimp only [gaussJordanMaxPivotUExpr, gaussJordanMaxPivotActiveClauses]
  simp only [hn, ↓reduceDIte, nestingLevel_binary, nestingLevel_const]; dsimp only at hlast; omega
/-- Upper bound `nestingLevel (gaussJordanMaxPivotUExpr σ) ≤ 3 * n - 1` for $n \ge 2$. -/
theorem nestingLevel_gaussJordanMaxPivotUExpr_le (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    nestingLevel (gaussJordanMaxPivotUExpr σ) ≤ 3 * n - 1 :=
  le_of_eq (nestingLevel_gaussJordanMaxPivotUExpr_eq hn σ)
/-- Finite-conditional $Q$-determinant representation of $\mathcal{B}$. -/
noncomputable def gaussJordanMaxPivotQDetRep (n : ℕ) : QDeterminantRep 0 n (Fin n × Fin (n + 1)) :=
  gaussJordanPermCondQDetRep gaussJordanMaxPivotUExpr
/-- Realizability of `gaussJordanMaxPivotQDetRep n` ($I = \emptyset$). -/
theorem isRealizable_gaussJordanMaxPivotQDetRep (n : ℕ) :
    IsRealizable (gaussJordanMaxPivotQDetRep n) := isRealizable_of_I_empty rfl
/-- For $n \ge 2$, the algorithm height $D_{\mathcal{B}}$ of `gaussJordanMaxPivotQDetRep n` equals
$3n$. -/
theorem algHeight_gaussJordanMaxPivotQDetRep (hn : 2 ≤ n) (stopIdx : Fin n → ℕ) :
    algHeight (gaussJordanMaxPivotQDetRep n) ParamTuple.empty stopIdx = 3 * n :=
  algHeight_permCondQDetRep hn _ (nestingLevel_gaussJordanMaxPivotUExpr_le hn) stopIdx
/-- Every step-$s$ maximal-pivoting clause in `gaussJordanMaxPivotStepClauses σ s` is
syntactically boolean (`IsBoolExpr`). -/
theorem isBoolExpr_gaussJordanMaxPivotStepClauses (σ : Equiv.Perm (Fin n)) (s : Fin n) :
    ∀ c ∈ gaussJordanMaxPivotStepClauses σ s, c.IsBoolExpr := by
  intro c hc
  simp only [gaussJordanMaxPivotStepClauses, List.mem_append, List.mem_map,
    List.mem_singleton] at hc
  rcases hc with ⟨_, _, rfl⟩ | rfl
  · exact .le (.abs (isRealExpr_gaussJordanExprAux σ s.val (Nat.le_of_lt s.isLt) _ _))
      (.abs (isRealExpr_gaussJordanExprAux σ s.val (Nat.le_of_lt s.isLt) _ _))
  · exact .ne (isRealExpr_gaussJordanExprAux σ s.val (Nat.le_of_lt s.isLt) _ _) (.const 0)
/-- Every maximal-pivoting logical branch condition `gaussJordanMaxPivotUExpr σ` is
syntactically boolean (`IsBoolExpr`). -/
theorem isBoolExpr_gaussJordanMaxPivotUExpr (σ : Equiv.Perm (Fin n)) :
    (gaussJordanMaxPivotUExpr σ).IsBoolExpr := by
  dsimp only [gaussJordanMaxPivotUExpr]
  split_ifs
  · refine .and (isBoolExpr_doublingChain_and (.boolConst true)
      (isBoolExpr_stagedClauseAccum (isBoolExpr_gaussJordanMaxPivotStepClauses σ) _ _))
      (.ne (isRealExpr_gaussJordanExprAux σ _ _ _ _) (.const 0))
  · exact .ne (isRealExpr_gaussJordanExprAux σ _ _ _ _) (.const 0)
  · exact .boolConst true
/-- Syntactic well-typedness of `gaussJordanMaxPivotQDetRep n`. -/
theorem isWellTyped_gaussJordanMaxPivotQDetRep (n : ℕ) :
    (gaussJordanMaxPivotQDetRep n).IsWellTyped :=
  isWellTyped_gaussJordanPermCondQDetRep gaussJordanMaxPivotUExpr
    isBoolExpr_gaussJordanMaxPivotUExpr

end

end Papers.arxiv_2207_11915

end
