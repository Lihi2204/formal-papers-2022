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
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2207_11915.QSystem
public import Papers.arxiv_2207_11915.ScalarProduct
import Mathlib.Tactic

/-!
# Trial Operation of the $Q$-System: Matrix Multiplication, Scalar Product, Maximum, and Quadratics

This module formalizes Subsection 4.3 of Valentina N. Aleeva and Rifkhat Zh. Aleev,
*"Parallelism Resource of Numerical Algorithms. Version 1"* (`arXiv:2207.11915v1`), under standard
Lean axioms:

1. **Dense Matrix Multiplication ($N = \emptyset, k = 0$)**:
   Unconditional $Q$-determinants `matMulDoublingQDet` and `matMulSeqQDet`, well-typedness, real
   evaluation to $\sum_{s} A_{is} B_{sj}$, exact heights $\lceil \log_2 k \rceil + 1$ vs $k$, equal
   widths $P = nmk$ across list, deduplicated, and op-deduplicated measures, and
   `matMulQDet_trial_comparison` ($\Delta P = 0$, $\Delta D < 0$ for $k \ge 4$).
2. **Scalar Product Without Doubling ($k = 1, m = 1$)**:
   Sequential `scalarProductSeqQExpr` and `scalarProductSeqQDetRep`, exact height $n$ and width $n$,
   semantic agreement with `scalarProductQDetRep`, and `scalarProductQDet_trial_comparison`
   ($\Delta P = 0$, $\Delta D < 0$ for $n \ge 4$).
3. **Maximum Element in a Sequence ($k = 0, m = 1$, conditional)**:
   Disjoint exhaustive guards `maxSeqBranchGuard` (strict `<` before $j$, `≤` after $j$),
   conditional $Q$-determinant `maxSeqQDet`, height $0$ for $n = 1$ and $\lceil \log_2(n - 1)
   \rceil + 1$ for $n \ge 2$, and exact maximum evaluation `evalReal_maxSeqQDet`.
4. **Quadratic Equation With and Without Unary Negation ($k = 0, m = 2$, conditional)**:
   `quadEqUnaryNegQDet` and `quadEqNoNegQDet`, syntactic verification `QExpr.usesNoUnaryNeg`,
   root correctness for $a \ne 0$ and $b^2 - 4ac \ge 0$, identical real evaluation, and
   `quadEqQDet_trial_comparison` ($\Delta D = 0$, $\Delta P = 0$).

## Main declarations

- `Papers.«arxiv-2207.11915».MatMulVar`, `matMulEntryProducts`, `matMulDoublingQDet`,
  `matMulSeqQDet`, `evalReal_matMulDoublingQDet`, `evalReal_matMulSeqQDet`,
  `algHeight_matMulDoublingQDet`, `algHeight_matMulSeqQDet`, `matMul_opWidth_eq_nmk`,
  `matMulQDet_trial_comparison`: matrix multiplication $Q$-determinants and trial comparison.
- `Papers.«arxiv-2207.11915».scalarProductSeqQExpr`, `scalarProductSeqQDetRep`,
  `evalReal_scalarProductSeqQDetRep`, `algHeight_scalarProductSeqQDetRep`,
  `scalarProductQDet_trial_comparison`: sequential scalar product and doubling comparison.
- `Papers.«arxiv-2207.11915».maxSeqBranchGuard`, `maxSeqQDet`, `isWellTyped_maxSeqQDet`,
  `isRealizable_maxSeqQDet`, `algHeight_maxSeqQDet_one`, `algHeight_maxSeqQDet`,
  `evalReal_maxSeqQDet`: maximum-element conditional $Q$-determinant.
- `Papers.«arxiv-2207.11915».QuadVar`, `quadDiscrExpr`, `quadCondExpr`,
  `quadEqUnaryNegRootExpr`, `quadEqUnaryNegQDet`, `quadEqNoNegRootExpr`, `quadEqNoNegQDet`,
  `QExpr.usesNoUnaryNeg`, `evalReal_quadEqUnaryNegQDet`, `evalReal_quadEqNoNegQDet_eq`,
  `quadEqQDet_trial_comparison`: quadratic equation $Q$-determinants and trial comparison.

## Source correspondence

- Subsection 4.3 (lines 2840–2921 of `AleevaAleevV1.tex`),
  including the dense matrix multiplication trial comparison (`\label{qmm}`) and all unconditional
  and conditional trial-operation algorithms listed on lines 2850–2877.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_11915

open scoped BigOperators

private theorem opsAtLevelSum_def {B : Type*} (r : ℕ) (exprs : List (QExpr B)) :
    opsAtLevelSum r exprs = (exprs.map (opsAtLevel r)).sum := rfl
private theorem opsAtLevelSumDedup_def {B : Type*} (r : ℕ) (exprs : List (QExpr B)) :
    opsAtLevelSumDedup r exprs = (exprSetFinset exprs).sum (opsAtLevel r) := rfl
private theorem algWidthUC_def {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) :
    algWidthUC A Nbar =
      algWidthOfExprs (finiteExprsUC A Nbar) (maxNestingLevelOfExprs (finiteExprsUC A Nbar)) := rfl
private theorem evalReal_mul_def {B : Type*} (σ : Interp B) (w v : QExpr B) :
    evalReal σ (.binary .mul w v) =
      match evalReal σ w, evalReal σ v with | some x, some y => some (x * y) | _, _ => none := rfl
private theorem evalReal_sub_def {B : Type*} (σ : Interp B) (w v : QExpr B) :
    evalReal σ (.binary .sub w v) =
      match evalReal σ w, evalReal σ v with | some x, some y => some (x - y) | _, _ => none := rfl
private theorem evalReal_div_def {B : Type*} (σ : Interp B) (w v : QExpr B) :
    evalReal σ (.binary .div w v) =
      match evalReal σ w, evalReal σ v with
      | some x, some y => @ite _ (y = 0) (Classical.propDecidable _) none (some (x / y))
      | _, _ => none := rfl
private theorem evalBool_lt_def {B : Type*} (σ : Interp B) (w v : QExpr B) :
    evalBool σ (.binary .lt w v) =
      match evalReal σ w, evalReal σ v with
      | some x, some y => some (@decide (x < y) (Classical.propDecidable _)) | _, _ => none := rfl
private theorem evalBool_le_def {B : Type*} (σ : Interp B) (w v : QExpr B) :
    evalBool σ (.binary .le w v) =
      match evalReal σ w, evalReal σ v with
      | some x, some y => some (@decide (x ≤ y) (Classical.propDecidable _)) | _, _ => none := rfl
private theorem evalBool_ne_def {B : Type*} (σ : Interp B) (w v : QExpr B) :
    evalBool σ (.binary .ne w v) =
      match evalReal σ w, evalReal σ v with
      | some x, some y => some (@decide (x ≠ y) (Classical.propDecidable _)) | _, _ => none := rfl
private theorem evalBool_and_def {B : Type*} (σ : Interp B) (w v : QExpr B) :
    evalBool σ (.binary .and w v) =
      match evalBool σ w, evalBool σ v with
      | some a, some b => some (a && b) | _, _ => none := rfl

private theorem isWellTyped_pureUncond {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (hp : A.part = AlgorithmPartition.pureUncond m)
    (hu : ∀ i, IsRealQTerm (A.uncondTerms i)) : A.IsWellTyped :=
  ⟨fun i _ ↦ hu i,
   fun _ hi ↦ by rw [hp] at hi; exact (Finset.notMem_empty _ hi).elim,
   fun _ hi ↦ by rw [hp] at hi; exact (Finset.notMem_empty _ hi).elim,
   fun _ hi ↦ by rw [hp] at hi; exact (Finset.notMem_empty _ hi).elim,
   fun _ hi ↦ by rw [hp] at hi; exact (Finset.notMem_empty _ hi).elim⟩

private theorem isWellTyped_pureCond {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (hp : A.part = AlgorithmPartition.pureCond m)
    (hl : ∀ i Nbar, ∀ j < A.condLength i Nbar,
      ∀ u, (A.condTerms i j).1 Nbar = some u → u.IsBoolExpr)
    (hr : ∀ i Nbar, ∀ j < A.condLength i Nbar,
      ∀ w, (A.condTerms i j).2 Nbar = some w → w.IsRealExpr) : A.IsWellTyped :=
  ⟨fun _ hi ↦ by rw [hp] at hi; exact (Finset.notMem_empty _ hi).elim,
   fun i _ ↦ hl i, fun i _ ↦ hr i,
   fun _ hi ↦ by rw [hp] at hi; exact (Finset.notMem_empty _ hi).elim,
   fun _ hi ↦ by rw [hp] at hi; exact (Finset.notMem_empty _ hi).elim⟩

private theorem maxNestingLevelOfExprs_eq_of_uniform {B : Type*}
    {exprs : List (QExpr B)} (hne : exprs ≠ []) {D : ℕ}
    (hD : ∀ w ∈ exprs, nestingLevel w = D) : maxNestingLevelOfExprs exprs = D := by
  refine le_antisymm
    ((maxNestingLevelOfExprs_le_iff exprs D).mpr fun w hw ↦ le_of_eq (hD w hw)) ?_
  cases exprs with
  | nil => exact (hne rfl).elim
  | cons w _ =>
    rw [← hD w List.mem_cons_self]; exact nestingLevel_le_maxNestingLevelOfExprs List.mem_cons_self

private theorem list_sum_le_length_mul {ns : List ℕ} {c : ℕ} (h : ∀ x ∈ ns, x ≤ c) :
    ns.sum ≤ ns.length * c := by
  induction ns with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    simp only [List.sum_cons, List.length_cons, Nat.add_one_mul]; omega

private theorem algWidthOfExprs_map_finRange_eq {M k D : ℕ} {B : Type*}
    (hD : 1 ≤ D) (f : Fin M → QExpr B)
    (hOne : ∀ idx : Fin M, opsAtLevel 1 (f idx) = k)
    (hBound : ∀ (r : ℕ), 1 < r → ∀ idx : Fin M, opsAtLevel r (f idx) ≤ k) :
    algWidthOfExprs ((List.finRange M).map f) D = M * k := by
  have hOneSum : opsAtLevelSum 1 ((List.finRange M).map f) = M * k := by
    rw [opsAtLevelSum_def, List.map_map]
    have hfn : (opsAtLevel 1 ∘ f) = fun _ : Fin M ↦ k := funext hOne
    rw [hfn, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  refine le_antisymm ?_ (hOneSum ▸ opsAtLevelSum_le_algWidthOfExprs _ le_rfl hD)
  rw [algWidthOfExprs_le_iff]; intro r hr1 _
  rcases eq_or_lt_of_le hr1 with rfl | h1r
  · exact le_of_eq hOneSum
  · rw [opsAtLevelSum_def, List.map_map]
    have hlen : ((List.finRange M).map (opsAtLevel r ∘ f)).length = M := by simp
    calc ((List.finRange M).map (opsAtLevel r ∘ f)).sum
        ≤ ((List.finRange M).map (opsAtLevel r ∘ f)).length * k :=
          list_sum_le_length_mul fun x hx ↦ by
            simp only [List.mem_map] at hx; rcases hx with ⟨idx, _, rfl⟩; exact hBound r h1r idx
      _ = M * k := by rw [hlen]

private theorem doublingStep_ge_and_flatMap {B : Type*} (g : BinaryOp) {r : ℕ} :
    ∀ {xs : List (QExpr B)}, (∀ z ∈ xs, r ≤ nestingLevel z) →
      (∀ w ∈ doublingStep g xs, r ≤ nestingLevel w) ∧
        (doublingStep g xs).flatMap (opSubexprsAtLevel r) = xs.flatMap (opSubexprsAtLevel r)
  | [], _ => ⟨fun _ hw ↦ (by rw [doublingStep_nil] at hw; cases hw), rfl⟩
  | [x], h => ⟨fun _ hw ↦ by
      rw [doublingStep_singleton, List.mem_singleton] at hw; exact hw ▸ h x List.mem_cons_self, rfl⟩
  | x :: y :: rest, h => by
      have hx := h x List.mem_cons_self
      have hne : r ≠ max (nestingLevel x) (nestingLevel y) + 1 := by omega
      have ih := doublingStep_ge_and_flatMap g fun z hz ↦
        h z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz))
      refine ⟨fun w hw ↦ ?_, by rw [doublingStep_pair_cons, List.flatMap_cons,
        opSubexprsAtLevel_binary, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, List.append_nil,
        List.flatMap_cons, List.flatMap_cons, List.append_assoc, ih.2]⟩
      rw [doublingStep_pair_cons, List.mem_cons] at hw
      rcases hw with rfl | hw' <;> [simp only [nestingLevel_binary]; exact ih.1 w hw']; omega

private theorem doublingChainAux_opSubexprs_of_le {B : Type*} (g : BinaryOp) (d : QExpr B)
    {r : ℕ} : ∀ (fuel : ℕ) {xs : List (QExpr B)}, xs ≠ [] → xs.length ≤ fuel →
    (∀ z ∈ xs, r ≤ nestingLevel z) →
    opSubexprsAtLevel r (doublingChainAux g d fuel xs) = xs.flatMap (opSubexprsAtLevel r)
  | 0, [], h, _, _ => (h rfl).elim
  | 0, _ :: _, _, hf, _ => by simp at hf
  | _ + 1, [_], _, _, _ => by rw [doublingChainAux_singleton]; simp
  | fuel + 1, x :: y :: rest, _, hf, hge => by
      have hlen := doublingStep_length g (x :: y :: rest)
      have hfl : (doublingStep g (x :: y :: rest)).length ≤ fuel := by
        simp only [List.length_cons] at hf hlen; omega
      have hst := doublingStep_ge_and_flatMap g hge
      change opSubexprsAtLevel r (doublingChainAux g d fuel (doublingStep g _)) = _
      rw [doublingChainAux_opSubexprs_of_le g d fuel
        (doublingStep_ne_nil g (by simp)) hfl hst.1, hst.2]

private theorem opSubexprsAtLevel_doublingChain_of_le {B : Type*} (g : BinaryOp) (d : QExpr B)
    {xs : List (QExpr B)} (hne : xs ≠ []) {r : ℕ} (hge : ∀ z ∈ xs, r ≤ nestingLevel z) :
    opSubexprsAtLevel r (doublingChain g d xs) = xs.flatMap (opSubexprsAtLevel r) :=
  doublingChainAux_opSubexprs_of_le g d xs.length hne le_rfl hge

private theorem seqChain_foldl_opSubexprs_of_ge {B : Type*} (g : BinaryOp) {r : ℕ} :
    ∀ (ys : List (QExpr B)) (acc : QExpr B), r ≤ nestingLevel acc →
      (∀ z ∈ ys, r ≤ nestingLevel z) →
      opSubexprsAtLevel r (ys.foldl (fun a y ↦ .binary g a y) acc) =
        opSubexprsAtLevel r acc ++ ys.flatMap (opSubexprsAtLevel r)
  | [], _, _, _ => by simp
  | y :: ys, acc, _, hge => by
      have hnext : r ≤ nestingLevel (.binary g acc y) := by simp only [nestingLevel_binary]; omega
      have hne : r ≠ max (nestingLevel acc) (nestingLevel y) + 1 := by omega
      rw [List.foldl_cons, seqChain_foldl_opSubexprs_of_ge g ys (.binary g acc y) hnext
          (fun z hz ↦ hge z (List.mem_cons_of_mem y hz)), opSubexprsAtLevel_binary,
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim, List.append_nil, List.flatMap_cons,
        List.append_assoc]

private theorem opSubexprsAtLevel_seqChain_of_le {B : Type*} (g : BinaryOp) (d : QExpr B)
    {xs : List (QExpr B)} (hne : xs ≠ []) {r : ℕ} (hge : ∀ z ∈ xs, r ≤ nestingLevel z) :
    opSubexprsAtLevel r (seqChain g d xs) = xs.flatMap (opSubexprsAtLevel r) := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x rest =>
      rw [seqChain_cons, List.flatMap_cons]
      exact seqChain_foldl_opSubexprs_of_ge g rest x (hge x List.mem_cons_self)
        (fun z hz ↦ hge z (List.mem_cons_of_mem x hz))

private theorem le_two_pow_sub_one : ∀ {k : ℕ}, 1 ≤ k → k ≤ 2 ^ (k - 1)
  | 0, hk => absurd hk (by decide)
  | 1, _ => by decide
  | k + 2, _ => by
    have ih : k + 1 ≤ 2 ^ k := le_two_pow_sub_one (k := k + 1) (by omega)
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    change k + 2 ≤ 2 ^ (k + 1); rw [pow_succ]; omega

private theorem le_two_pow_sub_two : ∀ {k : ℕ}, 4 ≤ k → k ≤ 2 ^ (k - 2)
  | 0, hk | 1, hk | 2, hk | 3, hk => absurd hk (by decide)
  | 4, _ => by decide
  | k + 5, _ => by
    have ih : k + 4 ≤ 2 ^ (k + 2) := le_two_pow_sub_two (k := k + 4) (by omega)
    have hpos : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow (k + 2) 2 (by decide)
    change k + 5 ≤ 2 ^ (k + 3); rw [pow_succ]; omega

/-! ### Subsection 4.3.1: Dense Matrix Multiplication $Q$-Determinants ($N = \emptyset$) -/

/-- Input variable set $(i, s) \in \mathrm{Fin}\ n \times \mathrm{Fin}\ k$ (entries $a_{is}$ of
$A$) disjointly unioned with $(s, j) \in \mathrm{Fin}\ k \times \mathrm{Fin}\ m$ (entries $b_{sj}$
of $B$) for dense multiplication of an $n \times k$ matrix by a $k \times m$ matrix. -/
abbrev MatMulVar (n k m : ℕ) : Type := (Fin n × Fin k) ⊕ (Fin k × Fin m)

/-- Row index $i \in \mathrm{Fin}\ n$ decoded from a flattened output entry index
$\mathrm{idx} \in \mathrm{Fin}\ (n \cdot m)$. -/
def matMulRowIdx {n m : ℕ} (idx : Fin (n * m)) : Fin n :=
  ⟨idx.val / m, (Nat.div_lt_iff_lt_mul
    (Nat.pos_of_ne_zero fun h ↦ by have hlt := idx.isLt; simp [h] at hlt)).mpr idx.isLt⟩

/-- Column index $j \in \mathrm{Fin}\ m$ decoded from a flattened output entry index
$\mathrm{idx} \in \mathrm{Fin}\ (n \cdot m)$. -/
def matMulColIdx {n m : ℕ} (idx : Fin (n * m)) : Fin m :=
  ⟨idx.val % m, Nat.mod_lt idx.val
    (Nat.pos_of_ne_zero fun h ↦ by have hlt := idx.isLt; simp [h] at hlt)⟩

/-- List of $k$ pairwise product expressions
$[a_{i,0} \cdot b_{0,j}, \dots, a_{i,k-1} \cdot b_{k-1,j}]$ at nesting level $1$ for output entry
$(i, j)$ of $C = A B$. -/
def matMulEntryProducts (n k m : ℕ) (i : Fin n) (j : Fin m) :
    List (QExpr (MatMulVar n k m)) :=
  (List.finRange k).map fun s ↦ .binary .mul (.var (.inl (i, s))) (.var (.inr (s, j)))

@[simp] theorem length_matMulEntryProducts (n k m : ℕ) (i : Fin n) (j : Fin m) :
    (matMulEntryProducts n k m i j).length = k := by simp [matMulEntryProducts]

/-- Purely unconditional parameterless $Q$-determinant ($k = 0, U = \mathrm{Fin}\ (n \cdot m)$)
of dense multiplication of an $n \times k$ matrix by a $k \times m$ matrix using the doubling
scheme (`doublingChain .add`). -/
def matMulDoublingQDet (n k m : ℕ) : QDeterminantRep 0 (n * m) (MatMulVar n k m) where
  part := AlgorithmPartition.pureUncond (n * m)
  uncondTerms := fun idx _ ↦
    some (doublingChain .add (.const 0)
      (matMulEntryProducts n k m (matMulRowIdx idx) (matMulColIdx idx)))
  condLength := fun _ _ ↦ 0
  condTerms := fun _ _ ↦ (fun _ ↦ none, fun _ ↦ none)
  infTerms := fun _ _ ↦ (fun _ ↦ none, fun _ ↦ none)

/-- Purely unconditional parameterless $Q$-determinant ($k = 0, U = \mathrm{Fin}\ (n \cdot m)$)
of dense multiplication of an $n \times k$ matrix by a $k \times m$ matrix without the doubling
scheme (`seqChain .add`). -/
def matMulSeqQDet (n k m : ℕ) : QDeterminantRep 0 (n * m) (MatMulVar n k m) where
  part := AlgorithmPartition.pureUncond (n * m)
  uncondTerms := fun idx _ ↦
    some (seqChain .add (.const 0)
      (matMulEntryProducts n k m (matMulRowIdx idx) (matMulColIdx idx)))
  condLength := fun _ _ ↦ 0
  condTerms := fun _ _ ↦ (fun _ ↦ none, fun _ ↦ none)
  infTerms := fun _ _ ↦ (fun _ ↦ none, fun _ ↦ none)

/-- Realizability of the doubling-scheme dense matrix multiplication $Q$-determinant. -/
theorem isRealizable_matMulDoublingQDet (n k m : ℕ) :
    IsRealizable (matMulDoublingQDet n k m) := isRealizable_of_I_empty rfl

/-- Realizability of the sequential dense matrix multiplication $Q$-determinant. -/
theorem isRealizable_matMulSeqQDet (n k m : ℕ) :
    IsRealizable (matMulSeqQDet n k m) := isRealizable_of_I_empty rfl

/-- Every product expression in `matMulEntryProducts n k m i j` is syntactically real. -/
theorem isRealExpr_matMulEntryProducts (n k m : ℕ) (i : Fin n) (j : Fin m) :
    ∀ z ∈ matMulEntryProducts n k m i j, z.IsRealExpr := fun _ hz ↦ by
  simp only [matMulEntryProducts, List.mem_map] at hz; rcases hz with ⟨_, _, rfl⟩
  exact .mul (.var _) (.var _)

/-- Syntactic well-typedness of `matMulDoublingQDet n k m`. -/
theorem isWellTyped_matMulDoublingQDet (n k m : ℕ) : (matMulDoublingQDet n k m).IsWellTyped :=
  isWellTyped_pureUncond _ rfl fun idx _ w hw ↦ by
    change some (doublingChain .add (.const 0)
      (matMulEntryProducts n k m (matMulRowIdx idx) (matMulColIdx idx))) = some w at hw; cases hw
    exact isRealExpr_doublingChain_add (.const 0) (isRealExpr_matMulEntryProducts _ _ _ _ _)

/-- Syntactic well-typedness of `matMulSeqQDet n k m`. -/
theorem isWellTyped_matMulSeqQDet (n k m : ℕ) : (matMulSeqQDet n k m).IsWellTyped :=
  isWellTyped_pureUncond _ rfl fun idx _ w hw ↦ by
    change some (seqChain .add (.const 0)
      (matMulEntryProducts n k m (matMulRowIdx idx) (matMulColIdx idx))) = some w at hw; cases hw
    exact isRealExpr_seqChain_add (.const 0) (isRealExpr_matMulEntryProducts _ _ _ _ _)

/-- Variable interpretation encoding real matrices $A \in \mathbb{R}^{n \times k}$ and
$B \in \mathbb{R}^{k \times m}$ on `MatMulVar n k m`. -/
def matMulInterp {n k m : ℕ} (A : Fin n → Fin k → ℝ) (B : Fin k → Fin m → ℝ) :
    Interp (MatMulVar n k m)
  | .inl (i, s) => A i s
  | .inr (s, j) => B s j

/-- Under `matMulInterp A B`, the doubling-scheme $Q$-expression for output entry $(i, j)$
evaluates to the exact matrix product entry $\sum_{s=0}^{k-1} A_{is} B_{sj}$. -/
theorem evalReal_matMulDoublingEntry {n k m : ℕ}
    (A : Fin n → Fin k → ℝ) (B : Fin k → Fin m → ℝ) (i : Fin n) (j : Fin m) :
    evalReal (matMulInterp A B) (doublingChain .add (.const 0) (matMulEntryProducts n k m i j)) =
      some (∑ s : Fin k, A i s * B s j) := by
  unfold matMulEntryProducts
  rw [evalReal_doublingChain_add (matMulInterp A B) (List.finRange k)
    (fun s ↦ .binary .mul (.var (.inl (i, s))) (.var (.inr (s, j)))) (fun s ↦ A i s * B s j)
    (fun s _ ↦ by simp [evalReal_mul_def, matMulInterp]), ← Fin.sum_univ_def]

/-- Sequential-chain real evaluation of matrix product entry $(i, j)$ under `matMulInterp A B`. -/
theorem evalReal_matMulSeqEntry {n k m : ℕ} (A : Fin n → Fin k → ℝ) (B : Fin k → Fin m → ℝ)
    (i : Fin n) (j : Fin m) :
    evalReal (matMulInterp A B) (seqChain .add (.const 0) (matMulEntryProducts n k m i j)) =
      some (∑ s : Fin k, A i s * B s j) := by
  unfold matMulEntryProducts
  rw [evalReal_seqChain_add (matMulInterp A B) (List.finRange k)
    (fun s ↦ .binary .mul (.var (.inl (i, s))) (.var (.inr (s, j)))) (fun s ↦ A i s * B s j)
    (fun s _ ↦ by simp [evalReal_mul_def, matMulInterp]), ← Fin.sum_univ_def]

/-- Real evaluation of `matMulDoublingQDet n k m` at `idx` to entry $(AB)_{ij}$. -/
theorem evalReal_matMulDoublingQDet {n k m : ℕ} (A : Fin n → Fin k → ℝ) (B : Fin k → Fin m → ℝ)
    (idx : Fin (n * m)) :
    (matMulDoublingQDet n k m).evalReal ParamTuple.empty (matMulInterp A B) idx =
      some (∑ s : Fin k, A (matMulRowIdx idx) s * B s (matMulColIdx idx)) := by
  rw [QDeterminantRep.evalReal_of_mem_U _ _ _ (Finset.mem_univ idx : idx ∈ Finset.univ)]
  exact evalReal_matMulDoublingEntry A B (matMulRowIdx idx) (matMulColIdx idx)

/-- Real evaluation of `matMulSeqQDet n k m` at `idx` to entry $(AB)_{ij}$. -/
theorem evalReal_matMulSeqQDet {n k m : ℕ} (A : Fin n → Fin k → ℝ) (B : Fin k → Fin m → ℝ)
    (idx : Fin (n * m)) :
    (matMulSeqQDet n k m).evalReal ParamTuple.empty (matMulInterp A B) idx =
      some (∑ s : Fin k, A (matMulRowIdx idx) s * B s (matMulColIdx idx)) := by
  rw [QDeterminantRep.evalReal_of_mem_U _ _ _ (Finset.mem_univ idx : idx ∈ Finset.univ)]
  exact evalReal_matMulSeqEntry A B (matMulRowIdx idx) (matMulColIdx idx)

/-- Height $D = \lceil \log_2 k \rceil + 1$ of the dense matrix multiplication algorithm for an
$n \times k$ matrix and a $k \times m$ matrix using the doubling scheme. -/
def matMulDoublingHeight (k : ℕ) : ℕ := Nat.clog 2 k + 1

/-- Height $D = k$ of the dense matrix multiplication algorithm for an $n \times k$ matrix and a
$k \times m$ matrix without the doubling scheme. -/
def matMulSeqHeight (k : ℕ) : ℕ := k

/-- Width $P = nmk$ of the dense matrix multiplication algorithm with the doubling scheme. -/
def matMulDoublingWidth (n k m : ℕ) : ℕ := n * m * k

/-- Width $P = nmk$ of the dense matrix multiplication algorithm without the doubling scheme. -/
def matMulSeqWidth (n k m : ℕ) : ℕ := n * m * k

/-- Dense matrix multiplication algorithms with and without the doubling scheme have the same
width $P = nmk$. -/
@[simp, grind =] theorem matMulDoublingWidth_eq_matMulSeqWidth (n k m : ℕ) :
    matMulDoublingWidth n k m = matMulSeqWidth n k m := rfl

private theorem matMulEntryProducts_ne_nil {n k m : ℕ} (hk : 1 ≤ k) (i : Fin n) (j : Fin m) :
    matMulEntryProducts n k m i j ≠ [] := fun h ↦ by
  have hl := congrArg List.length h; rw [length_matMulEntryProducts, List.length_nil] at hl; omega

private theorem nestingLevel_mem_matMulEntryProducts {n k m : ℕ} (i : Fin n) (j : Fin m)
    {z : QExpr (MatMulVar n k m)} (hz : z ∈ matMulEntryProducts n k m i j) :
    nestingLevel z = 1 := by
  simp only [matMulEntryProducts, List.mem_map] at hz; rcases hz with ⟨_, _, rfl⟩; rfl

private theorem opsAtLevel_one_sum_matMulEntryProducts (n k m : ℕ) (i : Fin n) (j : Fin m) :
    ((matMulEntryProducts n k m i j).map (opsAtLevel 1)).sum = k := by
  unfold matMulEntryProducts; rw [List.map_map]
  change ((List.finRange k).map (fun _ ↦ (1 : ℕ))).sum = k; simp

private theorem finiteExprsUC_matMulDoublingQDet (n k m : ℕ) :
    finiteExprsUC (matMulDoublingQDet n k m) ParamTuple.empty =
      (List.finRange (n * m)).map fun idx ↦ doublingChain .add (.const 0)
        (matMulEntryProducts n k m (matMulRowIdx idx) (matMulColIdx idx)) := by
  change (((List.finRange (n * m)).filter (· ∈ (Finset.univ : Finset _))).filterMap
    fun _ ↦ some _) ++ (((List.finRange (n * m)).filter (· ∈ (∅ : Finset _))).flatMap _) = _
  simp

private theorem finiteExprsUC_matMulSeqQDet (n k m : ℕ) :
    finiteExprsUC (matMulSeqQDet n k m) ParamTuple.empty =
      (List.finRange (n * m)).map fun idx ↦ seqChain .add (.const 0)
        (matMulEntryProducts n k m (matMulRowIdx idx) (matMulColIdx idx)) := by
  change (((List.finRange (n * m)).filter (· ∈ (Finset.univ : Finset _))).filterMap
    fun _ ↦ some _) ++ (((List.finRange (n * m)).filter (· ∈ (∅ : Finset _))).flatMap _) = _
  simp

/-- For all matrix dimensions $n, k, m \ge 1$, the algorithm height of `matMulDoublingQDet n k m`
equals `matMulDoublingHeight k` ($= \lceil \log_2 k \rceil + 1$). -/
theorem algHeight_matMulDoublingQDet {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (stopIdx : Fin (n * m) → ℕ) :
    algHeight (matMulDoublingQDet n k m) ParamTuple.empty stopIdx = matMulDoublingHeight k := by
  rw [algHeight_of_I_empty _ ParamTuple.empty stopIdx rfl, finiteExprsUC_matMulDoublingQDet]
  refine maxNestingLevelOfExprs_eq_of_uniform
    (fun h ↦ by have hl := congrArg List.length h; simp at hl; omega) fun w hw ↦ ?_
  simp only [List.mem_map] at hw; rcases hw with ⟨_, _, rfl⟩
  rw [nestingLevel_doublingChain_of_uniform .add (.const 0) (matMulEntryProducts_ne_nil hk _ _)
    (fun _ hz ↦ nestingLevel_mem_matMulEntryProducts _ _ hz),
    length_matMulEntryProducts, matMulDoublingHeight, Nat.add_comm]

/-- For all matrix dimensions $n, k, m \ge 1$, the algorithm height of `matMulSeqQDet n k m`
equals `matMulSeqHeight k` ($= k$). -/
theorem algHeight_matMulSeqQDet {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (stopIdx : Fin (n * m) → ℕ) :
    algHeight (matMulSeqQDet n k m) ParamTuple.empty stopIdx = matMulSeqHeight k := by
  rw [algHeight_of_I_empty _ ParamTuple.empty stopIdx rfl, finiteExprsUC_matMulSeqQDet]
  refine maxNestingLevelOfExprs_eq_of_uniform
    (fun h ↦ by have hl := congrArg List.length h; simp at hl; omega) fun w hw ↦ ?_
  simp only [List.mem_map] at hw; rcases hw with ⟨_, _, rfl⟩
  rw [nestingLevel_seqChain_of_uniform .add (.const 0) (matMulEntryProducts_ne_nil hk _ _)
    (fun _ hz ↦ nestingLevel_mem_matMulEntryProducts _ _ hz),
    length_matMulEntryProducts, matMulSeqHeight]; omega

/-- For all matrix dimensions $n, k, m \ge 1$, the algorithm width of `matMulDoublingQDet n k m`
equals `matMulDoublingWidth n k m` ($= nmk$). -/
theorem algWidthUC_matMulDoublingQDet {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    algWidthUC (matMulDoublingQDet n k m) ParamTuple.empty = matMulDoublingWidth n k m := by
  have hH := algHeight_matMulDoublingQDet hn hk hm (fun _ ↦ 0)
  rw [algHeight_of_I_empty _ ParamTuple.empty _ rfl] at hH
  rw [algWidthUC_def, hH, finiteExprsUC_matMulDoublingQDet, matMulDoublingWidth]
  refine algWidthOfExprs_map_finRange_eq (Nat.succ_pos _) _ (fun idx ↦ ?_) (fun r h1r idx ↦ ?_)
  · rw [opsAtLevel_doublingChain_of_le_nestingLevel .add (.const 0)
      (matMulEntryProducts_ne_nil hk _ _)
      (fun _ hz ↦ le_of_eq (nestingLevel_mem_matMulEntryProducts _ _ hz).symm)]
    exact opsAtLevel_one_sum_matMulEntryProducts n k m (matMulRowIdx idx) (matMulColIdx idx)
  · refine le_trans (opsAtLevel_doublingChain_le_sub_one .add (.const 0)
      (matMulEntryProducts_ne_nil hk _ _) h1r
      (fun _ hz ↦ le_of_eq (nestingLevel_mem_matMulEntryProducts _ _ hz))) ?_
    rw [length_matMulEntryProducts]; exact Nat.sub_le k 1

/-- For all matrix dimensions $n, k, m \ge 1$, the algorithm width of `matMulSeqQDet n k m`
equals `matMulSeqWidth n k m` ($= nmk$). -/
theorem algWidthUC_matMulSeqQDet {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    algWidthUC (matMulSeqQDet n k m) ParamTuple.empty = matMulSeqWidth n k m := by
  have hH := algHeight_matMulSeqQDet hn hk hm (fun _ ↦ 0)
  rw [algHeight_of_I_empty _ ParamTuple.empty _ rfl] at hH
  rw [algWidthUC_def, hH, finiteExprsUC_matMulSeqQDet, matMulSeqWidth]
  refine algWidthOfExprs_map_finRange_eq hk _ (fun idx ↦ ?_) (fun r h1r idx ↦ ?_)
  · rw [opsAtLevel_seqChain_of_le_nestingLevel .add (.const 0) (matMulEntryProducts_ne_nil hk _ _)
      (fun _ hz ↦ le_of_eq (nestingLevel_mem_matMulEntryProducts _ _ hz).symm)]
    exact opsAtLevel_one_sum_matMulEntryProducts n k m (matMulRowIdx idx) (matMulColIdx idx)
  · refine le_trans (opsAtLevel_seqChain_le_sub_one .add (.const 0)
      (matMulEntryProducts_ne_nil hk _ _) h1r
      (fun _ hz ↦ le_of_eq (nestingLevel_mem_matMulEntryProducts _ _ hz))) ?_
    rw [length_matMulEntryProducts]; exact Nat.sub_le k 1

private theorem matMulMulExpr_inj {n k m : ℕ} {idx₁ idx₂ : Fin (n * m)} {s₁ s₂ : Fin k}
    (h : (QExpr.binary .mul (.var (.inl (matMulRowIdx idx₁, s₁)))
        (.var (.inr (s₁, matMulColIdx idx₁))) : QExpr (MatMulVar n k m)) =
      .binary .mul (.var (.inl (matMulRowIdx idx₂, s₂)))
        (.var (.inr (s₂, matMulColIdx idx₂)))) : idx₁ = idx₂ ∧ s₁ = s₂ := by
  injection h with _ hL hR; injection hL with hL'; injection hR with hR'
  injection hL' with hL''; injection hR' with hR''
  have hd : idx₁.val / m = idx₂.val / m := congrArg (fun p ↦ p.1.val) hL''
  have hm : idx₁.val % m = idx₂.val % m := congrArg (fun p ↦ p.2.val) hR''
  refine ⟨Fin.ext ?_, congrArg Prod.snd hL''⟩
  rw [← Nat.div_add_mod idx₁.val m, ← Nat.div_add_mod idx₂.val m, hd, hm]

private theorem nodup_flatMap_finRange_matMul (n k m : ℕ) :
    ((List.finRange (n * m)).flatMap fun idx ↦ (List.finRange k).map fun s ↦
      (QExpr.binary .mul (.var (Sum.inl (matMulRowIdx idx, s)))
        (.var (Sum.inr (s, matMulColIdx idx))) : QExpr (MatMulVar n k m))).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun _ _ ↦ (List.nodup_finRange k).map fun _ _ h ↦ (matMulMulExpr_inj h).2,
    (List.nodup_finRange (n * m)).imp fun hne _ hx₁ hx₂ ↦ ?_⟩
  rw [List.mem_map] at hx₁ hx₂; rcases hx₁ with ⟨_, _, rfl⟩; rcases hx₂ with ⟨_, _, heq⟩
  exact hne (matMulMulExpr_inj heq).1.symm

private theorem matMul_dedup_widths_of {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (A : QDeterminantRep 0 (n * m) (MatMulVar n k m))
    (ch : List (QExpr (MatMulVar n k m)) → QExpr (MatMulVar n k m))
    (hUC : finiteExprsUC A ParamTuple.empty = (List.finRange (n * m)).map fun idx ↦
      ch (matMulEntryProducts n k m (matMulRowIdx idx) (matMulColIdx idx)))
    (hSub1 : ∀ i j, opSubexprsAtLevel 1 (ch (matMulEntryProducts n k m i j)) =
      (matMulEntryProducts n k m i j).flatMap (opSubexprsAtLevel 1))
    (hW : algWidthUC A ParamTuple.empty = n * m * k) :
    algOpWidthUC A ParamTuple.empty = n * m * k ∧
      algWidthUCDedup A ParamTuple.empty = n * m * k := by
  have hPos : 0 < n * m * k := Nat.mul_pos (Nat.mul_pos hn hm) hk
  have hH : 1 ≤ maxNestingLevelOfExprs (finiteExprsUC A ParamTuple.empty) := by
    by_contra h0; simp only [Nat.not_le, Nat.lt_one_iff] at h0
    rw [algWidthUC_def, h0, algWidthOfExprs_zero] at hW; omega
  have hFlat : (finiteExprsUC A ParamTuple.empty).flatMap (opSubexprsAtLevel 1) =
      (List.finRange (n * m)).flatMap fun idx ↦ (List.finRange k).map fun s ↦
        QExpr.binary .mul (.var (Sum.inl (matMulRowIdx idx, s)))
          (.var (Sum.inr (s, matMulColIdx idx))) := by
    rw [hUC, List.flatMap_map]; congr 1; funext idx
    rw [hSub1]; unfold matMulEntryProducts; rw [List.flatMap_map]; exact List.map_eq_flatMap.symm
  have hSum : opsAtLevelSum 1 (finiteExprsUC A ParamTuple.empty) = n * m * k := by
    rw [opsAtLevelSum_def, List.map_congr_left (fun w _ ↦ (length_opSubexprsAtLevel 1 w).symm),
      ← List.length_flatMap, hFlat, List.length_flatMap]
    simp [List.length_map, List.length_finRange, smul_eq_mul]
  have hLower : n * m * k ≤ algOpWidthUC A ParamTuple.empty := by
    rw [← hSum]; change _ ≤ algOpWidthOfExprs _ _
    exact opsAtLevelSum_le_algOpWidthOfExprs_of_nodup
      (hFlat ▸ nodup_flatMap_finRange_matMul n k m) (fun _ hw ↦ hw) le_rfl hH
  have h1 := algOpWidthUC_le_algWidthUCDedup A ParamTuple.empty
  have h2 := algWidthUCDedup_le_algWidthUC A ParamTuple.empty; omega

private theorem matMulDoubling_dedup_widths {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    algOpWidthUC (matMulDoublingQDet n k m) ParamTuple.empty = n * m * k ∧
      algWidthUCDedup (matMulDoublingQDet n k m) ParamTuple.empty = n * m * k :=
  matMul_dedup_widths_of hn hk hm _ _ (finiteExprsUC_matMulDoublingQDet n k m)
    (fun i j ↦ opSubexprsAtLevel_doublingChain_of_le .add (.const 0)
      (matMulEntryProducts_ne_nil hk i j)
      fun _ hz ↦ le_of_eq (nestingLevel_mem_matMulEntryProducts i j hz).symm)
    (algWidthUC_matMulDoublingQDet hn hk hm)

private theorem matMulSeq_dedup_widths {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    algOpWidthUC (matMulSeqQDet n k m) ParamTuple.empty = n * m * k ∧
      algWidthUCDedup (matMulSeqQDet n k m) ParamTuple.empty = n * m * k :=
  matMul_dedup_widths_of hn hk hm _ _ (finiteExprsUC_matMulSeqQDet n k m)
    (fun i j ↦ opSubexprsAtLevel_seqChain_of_le .add (.const 0) (matMulEntryProducts_ne_nil hk i j)
      fun _ hz ↦ le_of_eq (nestingLevel_mem_matMulEntryProducts i j hz).symm)
    (algWidthUC_matMulSeqQDet hn hk hm)

/-- Operation-deduplicated width of `matMulDoublingQDet n k m` equals $nmk$. -/
theorem algOpWidthUC_matMulDoublingQDet {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    algOpWidthUC (matMulDoublingQDet n k m) ParamTuple.empty = matMulDoublingWidth n k m :=
  (matMulDoubling_dedup_widths hn hk hm).1

/-- Expression-deduplicated width of `matMulDoublingQDet n k m` equals $nmk$. -/
theorem algWidthUCDedup_matMulDoublingQDet {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    algWidthUCDedup (matMulDoublingQDet n k m) ParamTuple.empty = matMulDoublingWidth n k m :=
  (matMulDoubling_dedup_widths hn hk hm).2

/-- Operation-deduplicated width of `matMulSeqQDet n k m` equals $nmk$. -/
theorem algOpWidthUC_matMulSeqQDet {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    algOpWidthUC (matMulSeqQDet n k m) ParamTuple.empty = matMulSeqWidth n k m :=
  (matMulSeq_dedup_widths hn hk hm).1

/-- Expression-deduplicated width of `matMulSeqQDet n k m` equals $nmk$. -/
theorem algWidthUCDedup_matMulSeqQDet {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    algWidthUCDedup (matMulSeqQDet n k m) ParamTuple.empty = matMulSeqWidth n k m :=
  (matMulSeq_dedup_widths hn hk hm).2

/-- Full-$W$ op-deduplicated width of `matMulDoublingQDet n k m` equals $nmk$. -/
theorem algOpWidthWN_matMulDoublingQDet {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (stopIdx : Fin (n * m) → ℕ) :
    algOpWidthWN (matMulDoublingQDet n k m) ParamTuple.empty stopIdx =
      matMulDoublingWidth n k m := by
  rw [algOpWidthWN_of_I_empty _ ParamTuple.empty stopIdx rfl]
  exact algOpWidthUC_matMulDoublingQDet hn hk hm

/-- Full-$W$ op-deduplicated width of `matMulSeqQDet n k m` equals $nmk$. -/
theorem algOpWidthWN_matMulSeqQDet {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (stopIdx : Fin (n * m) → ℕ) :
    algOpWidthWN (matMulSeqQDet n k m) ParamTuple.empty stopIdx = matMulSeqWidth n k m := by
  rw [algOpWidthWN_of_I_empty _ ParamTuple.empty stopIdx rfl]
  exact algOpWidthUC_matMulSeqQDet hn hk hm

/-- All op-deduplicated and unconditional widths of both dense matrix multiplication
$Q$-determinants equal $nmk$. -/
theorem matMul_opWidth_eq_nmk {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (stopIdx : Fin (n * m) → ℕ) :
    algOpWidthUC (matMulDoublingQDet n k m) ParamTuple.empty = n * m * k ∧
      algOpWidthWN (matMulDoublingQDet n k m) ParamTuple.empty stopIdx = n * m * k ∧
      algOpWidthUC (matMulSeqQDet n k m) ParamTuple.empty = n * m * k ∧
      algOpWidthWN (matMulSeqQDet n k m) ParamTuple.empty stopIdx = n * m * k :=
  ⟨algOpWidthUC_matMulDoublingQDet hn hk hm, algOpWidthWN_matMulDoublingQDet hn hk hm stopIdx,
    algOpWidthUC_matMulSeqQDet hn hk hm, algOpWidthWN_matMulSeqQDet hn hk hm stopIdx⟩

/-- For every inner dimension $k \ge 1$, the height of dense matrix multiplication with the
doubling scheme is at most the height without the doubling scheme. -/
theorem matMulDoublingHeight_le_matMulSeqHeight {k : ℕ} (hk : 1 ≤ k) :
    matMulDoublingHeight k ≤ matMulSeqHeight k := by
  unfold matMulDoublingHeight matMulSeqHeight
  have hclog := (Nat.clog_le_iff_le_pow (by decide)).mpr (le_two_pow_sub_one hk); omega

/-- For every inner dimension $k \ge 4$, the height of dense matrix multiplication with the
doubling scheme is strictly less than the height without the doubling scheme:
$\lceil \log_2 k \rceil + 1 < k$. -/
theorem matMulDoublingHeight_lt_matMulSeqHeight {k : ℕ} (hk : 4 ≤ k) :
    matMulDoublingHeight k < matMulSeqHeight k := by
  unfold matMulDoublingHeight matMulSeqHeight
  have hclog := (Nat.clog_le_iff_le_pow (by decide)).mpr (le_two_pow_sub_two hk); omega

/-- Trial-operation comparison of dense matrix multiplication with the doubling scheme
($\mathcal{A}$) versus without the doubling scheme ($\mathcal{B}$) over any nonempty finite set $V$
of dimension triples $(n, k, m)$ with $k \ge 4$: $\Delta P = 0$ and $\Delta D < 0$. -/
theorem matMul_trial_comparison (V : Finset (ℕ × ℕ × ℕ)) (hV : V.Nonempty)
    (hk : ∀ p ∈ V, 4 ≤ p.2.1) :
    deltaWidth V V (fun p ↦ (matMulDoublingWidth p.1 p.2.1 p.2.2 : ℤ))
        (fun p ↦ (matMulSeqWidth p.1 p.2.1 p.2.2 : ℤ)) = 0 ∧
      deltaHeight V V (fun p ↦ (matMulDoublingHeight p.2.1 : ℤ))
        (fun p ↦ (matMulSeqHeight p.2.1 : ℤ)) < 0 :=
  ⟨deltaWidth_eq_zero_of_forall_eq V V _ _ (fun _ _ ↦ rfl),
   deltaHeight_lt_zero_of_forall_lt V V _ _ (by simpa using hV) fun p hp ↦ by
     rw [Finset.mem_inter] at hp
     exact_mod_cast matMulDoublingHeight_lt_matMulSeqHeight (hk p hp.1)⟩

/-- End-to-end $Q$-determinant trial-operation comparison between `matMulDoublingQDet` and
`matMulSeqQDet` over any nonempty finite set $V$ of positive dimension triples $(n, k, m)$ with
$n \ge 1$, $k \ge 4$, and $m \ge 1$: $\Delta P = 0$ across all width measures and $\Delta D < 0$ on
`algHeight`. -/
theorem matMulQDet_trial_comparison (V : Finset (ℕ × ℕ × ℕ)) (hV : V.Nonempty)
    (hn : ∀ p ∈ V, 1 ≤ p.1) (hk : ∀ p ∈ V, 4 ≤ p.2.1) (hm : ∀ p ∈ V, 1 ≤ p.2.2) :
    deltaWidth V V
        (fun p ↦ (algWidthUC (matMulDoublingQDet p.1 p.2.1 p.2.2) ParamTuple.empty : ℤ))
        (fun p ↦ (algWidthUC (matMulSeqQDet p.1 p.2.1 p.2.2) ParamTuple.empty : ℤ)) = 0 ∧
      deltaHeight V V
        (fun p ↦ (algHeight (matMulDoublingQDet p.1 p.2.1 p.2.2) ParamTuple.empty (fun _ ↦ 0) :
          ℤ))
        (fun p ↦ (algHeight (matMulSeqQDet p.1 p.2.1 p.2.2) ParamTuple.empty (fun _ ↦ 0) : ℤ)) <
        0 ∧
      deltaWidth V V
        (fun p ↦ (algWidthUCDedup (matMulDoublingQDet p.1 p.2.1 p.2.2) ParamTuple.empty : ℤ))
        (fun p ↦ (algWidthUCDedup (matMulSeqQDet p.1 p.2.1 p.2.2) ParamTuple.empty : ℤ)) = 0 ∧
      deltaWidth V V
        (fun p ↦ (algOpWidthUC (matMulDoublingQDet p.1 p.2.1 p.2.2) ParamTuple.empty : ℤ))
        (fun p ↦ (algOpWidthUC (matMulSeqQDet p.1 p.2.1 p.2.2) ParamTuple.empty : ℤ)) = 0 ∧
      deltaWidth V V
        (fun p ↦ (algOpWidthWN (matMulDoublingQDet p.1 p.2.1 p.2.2)
          ParamTuple.empty (fun _ ↦ 0) : ℤ))
        (fun p ↦ (algOpWidthWN (matMulSeqQDet p.1 p.2.1 p.2.2)
          ParamTuple.empty (fun _ ↦ 0) : ℤ)) = 0 := by
  have hk1 : ∀ p ∈ V, 1 ≤ p.2.1 := fun p hp ↦ le_trans (by decide : 1 ≤ 4) (hk p hp)
  refine ⟨deltaWidth_eq_zero_of_forall_eq V V _ _ fun p hp ↦ ?_,
    deltaHeight_lt_zero_of_forall_lt V V _ _ (by simpa using hV) fun p hp ↦ ?_,
    deltaWidth_eq_zero_of_forall_eq V V _ _ fun p hp ↦ ?_,
    deltaWidth_eq_zero_of_forall_eq V V _ _ fun p hp ↦ ?_,
    deltaWidth_eq_zero_of_forall_eq V V _ _ fun p hp ↦ ?_⟩ <;>
    have h := (Finset.mem_inter.mp hp).1
  · rw [algWidthUC_matMulDoublingQDet (hn p h) (hk1 p h) (hm p h),
      algWidthUC_matMulSeqQDet (hn p h) (hk1 p h) (hm p h)]; rfl
  · rw [algHeight_matMulDoublingQDet (hn p h) (hk1 p h) (hm p h) (fun _ ↦ 0),
      algHeight_matMulSeqQDet (hn p h) (hk1 p h) (hm p h) (fun _ ↦ 0)]
    exact_mod_cast matMulDoublingHeight_lt_matMulSeqHeight (hk p h)
  · rw [algWidthUCDedup_matMulDoublingQDet (hn p h) (hk1 p h) (hm p h),
      algWidthUCDedup_matMulSeqQDet (hn p h) (hk1 p h) (hm p h)]; rfl
  · rw [algOpWidthUC_matMulDoublingQDet (hn p h) (hk1 p h) (hm p h),
      algOpWidthUC_matMulSeqQDet (hn p h) (hk1 p h) (hm p h)]; rfl
  · rw [algOpWidthWN_matMulDoublingQDet (hn p h) (hk1 p h) (hm p h) (fun _ ↦ 0),
      algOpWidthWN_matMulSeqQDet (hn p h) (hk1 p h) (hm p h) (fun _ ↦ 0)]; rfl

/-! ### Subsection 4.3.2: Scalar Product Without Doubling Scheme ($k = 1, m = 1$) -/

/-- Sequential syntactic expression $\sum_{i=0}^{n-1} a_i^1 \cdot a_i^2$ without using the
doubling scheme (`seqChain .add`). -/
def scalarProductSeqQExpr (n : ℕ) : QExpr (Fin 2 × ℕ) :=
  seqChain .add (.const 0)
    ((List.range n).map (fun i ↦ .binary .mul (.var (0, i)) (.var (1, i))))

/-- Parameterized $Q$-determinant representation ($k = 1, m = 1, U = \{0\}$) of the sequential
scalar product algorithm without the doubling scheme. -/
def scalarProductSeqQDetRep : QDeterminantRep 1 1 (Fin 2 × ℕ) where
  part := AlgorithmPartition.pureUncond 1
  uncondTerms := fun _ Nbar ↦ some (scalarProductSeqQExpr (Nbar 0).val)
  condLength := fun _ _ ↦ 0
  condTerms := fun _ _ ↦ (fun _ ↦ none, fun _ ↦ none)
  infTerms := fun _ _ ↦ (fun _ ↦ none, fun _ ↦ none)

@[simp] theorem finiteExprsUC_scalarProductSeqQDetRep (Nbar : ParamTuple 1) :
    finiteExprsUC scalarProductSeqQDetRep Nbar = [scalarProductSeqQExpr (Nbar 0).val] := rfl

/-- Syntactic well-typedness of `scalarProductSeqQDetRep`. -/
theorem isWellTyped_scalarProductSeqQDetRep : scalarProductSeqQDetRep.IsWellTyped :=
  isWellTyped_pureUncond _ rfl fun _ Nbar e he ↦ by
    change some (scalarProductSeqQExpr (Nbar 0).val) = some e at he; cases he
    refine isRealExpr_seqChain_add (.const 0) fun z hz ↦ ?_
    rcases List.mem_map.mp hz with ⟨j, _, rfl⟩; exact .mul (.var (0, j)) (.var (1, j))

/-- Realizability of `scalarProductSeqQDetRep` ($I = \emptyset$). -/
theorem isRealizable_scalarProductSeqQDetRep : IsRealizable scalarProductSeqQDetRep :=
  isRealizable_of_I_empty rfl

private theorem list_range_prod_sum_eq_scalarProduct (n : ℕ) (σ : Interp (Fin 2 × ℕ)) :
    ((List.range n).map (fun i ↦ σ (0, i) * σ (1, i))).sum =
      scalarProduct n (fun i ↦ σ (0, i.val)) (fun i ↦ σ (1, i.val)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, scalarProduct_succ]; simp

/-- Evaluating `scalarProductSeqQExpr n` under $\sigma$ returns the $n$-dimensional scalar
product. -/
theorem evalReal_scalarProductSeqQExpr (n : ℕ) (σ : Interp (Fin 2 × ℕ)) :
    evalReal σ (scalarProductSeqQExpr n) =
      some (scalarProduct n (fun i ↦ σ (0, i.val)) (fun i ↦ σ (1, i.val))) := by
  unfold scalarProductSeqQExpr
  rw [evalReal_seqChain_add σ (List.range n)
    (fun i ↦ .binary .mul (.var (0, i)) (.var (1, i)))
    (fun i ↦ σ (0, i) * σ (1, i)) (fun _ _ ↦ rfl), list_range_prod_sum_eq_scalarProduct]

/-- Semantic evaluation of `scalarProductSeqQDetRep` at parameter $\bar{N}$ under $\sigma$. -/
theorem evalReal_scalarProductSeqQDetRep (Nbar : ParamTuple 1) (σ : Interp (Fin 2 × ℕ)) :
    scalarProductSeqQDetRep.evalReal Nbar σ 0 =
      some (scalarProduct (Nbar 0).val (fun i ↦ σ (0, i.val)) (fun i ↦ σ (1, i.val))) := by
  rw [scalarProductSeqQDetRep.evalReal_of_mem_U Nbar σ (Finset.mem_univ 0)]
  exact evalReal_scalarProductSeqQExpr (Nbar 0).val σ

/-- Sequential and doubling scalar product $Q$-determinants compute the exact same real value. -/
theorem evalReal_scalarProductSeqQDetRep_eq (Nbar : ParamTuple 1) (σ : Interp (Fin 2 × ℕ)) :
    scalarProductSeqQDetRep.evalReal Nbar σ 0 = scalarProductQDetRep.evalReal Nbar σ 0 := by
  rw [evalReal_scalarProductSeqQDetRep, evalReal_scalarProductQDetRep_out]

private theorem scalarProductSeq_operands_ne_nil {n : ℕ} (hn : 1 ≤ n) :
    ((List.range n).map
      (fun i ↦ (.binary .mul (.var (0, i)) (.var (1, i)) : QExpr (Fin 2 × ℕ)))) ≠ [] := by
  simp [Nat.ne_of_gt hn]

/-- For $n \ge 1$, the sequential scalar product expression has nesting level $n$. -/
theorem nestingLevel_scalarProductSeqQExpr {n : ℕ} (hn : 1 ≤ n) :
    nestingLevel (scalarProductSeqQExpr n) = n := by
  unfold scalarProductSeqQExpr
  have h := nestingLevel_seqChain_of_uniform .add (.const 0) (scalarProductSeq_operands_ne_nil hn)
    (b := 1) fun z hz ↦ by rcases List.mem_map.mp hz with ⟨i, _, rfl⟩; rfl
  simp only [List.length_map, List.length_range] at h; omega

/-- Algorithm height of `scalarProductSeqQDetRep` equals $(\bar{N}_0)$. -/
@[simp] theorem algHeight_scalarProductSeqQDetRep (Nbar : ParamTuple 1) (stopIdx : Fin 1 → ℕ) :
    algHeight scalarProductSeqQDetRep Nbar stopIdx = (Nbar 0).val := by
  rw [algHeight_of_I_empty _ _ _ rfl, finiteExprsUC_scalarProductSeqQDetRep,
    maxNestingLevelOfExprs_singleton]
  exact nestingLevel_scalarProductSeqQExpr (Nbar 0).pos

private theorem list_range_ones_sum :
    ∀ m : ℕ, ((List.range m).map (fun _ ↦ (1 : ℕ))).sum = m
  | 0 => rfl
  | m + 1 => by rw [List.range_succ, List.map_append, List.sum_append, list_range_ones_sum m]; simp

/-- For $n \ge 1$, `scalarProductSeqQExpr n` has $n$ multiplications at nesting level $1$. -/
theorem opsAtLevel_one_scalarProductSeqQExpr {n : ℕ} (hn : 1 ≤ n) :
    opsAtLevel 1 (scalarProductSeqQExpr n) = n := by
  unfold scalarProductSeqQExpr
  rw [opsAtLevel_seqChain_of_le_nestingLevel .add (.const 0) (scalarProductSeq_operands_ne_nil hn)
    (fun z hz ↦ by rcases List.mem_map.mp hz with ⟨i, _, rfl⟩; exact le_rfl), List.map_map]
  exact list_range_ones_sum n

/-- For $n \ge 1$ and $r > 1$, `scalarProductSeqQExpr n` has at most $n - 1$ operations at
level $r$. -/
theorem opsAtLevel_gt_one_scalarProductSeqQExpr_le {n r : ℕ} (hn : 1 ≤ n) (hr : 1 < r) :
    opsAtLevel r (scalarProductSeqQExpr n) ≤ n - 1 := by
  unfold scalarProductSeqQExpr
  simpa using opsAtLevel_seqChain_le_sub_one .add (.const 0)
    (scalarProductSeq_operands_ne_nil hn) hr fun z hz ↦ by
      rcases List.mem_map.mp hz with ⟨i, _, rfl⟩; exact le_rfl

/-- For $n \ge 1$ and every $r$, `scalarProductSeqQExpr n` has at most $n$ level-$r$ operations. -/
theorem opsAtLevel_scalarProductSeqQExpr_le {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    opsAtLevel r (scalarProductSeqQExpr n) ≤ n := by
  rcases lt_trichotomy r 1 with hr0 | rfl | hr1
  · have h0 : r = 0 := by omega
    subst h0; simp
  · rw [opsAtLevel_one_scalarProductSeqQExpr hn]
  · exact le_trans (opsAtLevel_gt_one_scalarProductSeqQExpr_le hn hr1) (Nat.sub_le n 1)

/-- Unconditional list-sum width of `scalarProductSeqQDetRep` equals $\bar{N}_0$. -/
@[simp] theorem algWidthUC_scalarProductSeqQDetRep (Nbar : ParamTuple 1) :
    algWidthUC scalarProductSeqQDetRep Nbar = (Nbar 0).val := by
  have hn := (Nbar 0).pos
  rw [algWidthUC_def, finiteExprsUC_scalarProductSeqQDetRep, maxNestingLevelOfExprs_singleton]
  refine le_antisymm ((algWidthOfExprs_le_iff _ _ _).mpr fun r _ _ ↦ by
    rw [opsAtLevelSum_singleton]; exact opsAtLevel_scalarProductSeqQExpr_le hn r) ?_
  have hD : 1 ≤ nestingLevel (scalarProductSeqQExpr (Nbar 0).val) :=
    (nestingLevel_scalarProductSeqQExpr hn).symm ▸ hn
  simpa [opsAtLevel_one_scalarProductSeqQExpr hn] using
    opsAtLevelSum_le_algWidthOfExprs [scalarProductSeqQExpr (Nbar 0).val] le_rfl hD

/-- Expression-deduplicated width of `scalarProductSeqQDetRep` equals $\bar{N}_0$. -/
@[simp] theorem algWidthUCDedup_scalarProductSeqQDetRep (Nbar : ParamTuple 1) :
    algWidthUCDedup scalarProductSeqQDetRep Nbar = (Nbar 0).val := by
  have hn := (Nbar 0).pos
  refine le_antisymm
    (le_trans (algWidthUCDedup_le_algWidthUC _ _) (le_of_eq (algWidthUC_scalarProductSeqQDetRep _)))
    ?_
  have hD : 1 ≤ maxNestingLevelOfExprs (finiteExprsUC scalarProductSeqQDetRep Nbar) := by
    rw [finiteExprsUC_scalarProductSeqQDetRep, maxNestingLevelOfExprs_singleton,
      nestingLevel_scalarProductSeqQExpr hn]; exact hn
  have hle := opsAtLevelSum_le_algWidthOfExprsDedup_of_nodup
    (xs := [scalarProductSeqQExpr (Nbar 0).val])
    (exprs := finiteExprsUC scalarProductSeqQDetRep Nbar)
    (List.nodup_singleton _) (fun _ hw ↦ by simpa using hw) le_rfl hD
  rwa [opsAtLevelSum_singleton, opsAtLevel_one_scalarProductSeqQExpr hn] at hle

/-- Operation-deduplicated unconditional width of `scalarProductSeqQDetRep` equals $\bar{N}_0$. -/
@[simp] theorem algOpWidthUC_scalarProductSeqQDetRep (Nbar : ParamTuple 1) :
    algOpWidthUC scalarProductSeqQDetRep Nbar = (Nbar 0).val := by
  have hn := (Nbar 0).pos
  refine le_antisymm (le_trans (algOpWidthUC_le_algWidthUCDedup _ _)
    (le_of_eq (algWidthUCDedup_scalarProductSeqQDetRep _))) ?_
  let prod : ℕ → QExpr (Fin 2 × ℕ) := fun i ↦ .binary .mul (.var (0, i)) (.var (1, i))
  have hflat : opSubexprsAtLevel 1 (scalarProductSeqQExpr (Nbar 0).val) =
      (List.range (Nbar 0).val).map prod := by
    unfold scalarProductSeqQExpr
    rw [opSubexprsAtLevel_seqChain_of_le .add (.const 0) (scalarProductSeq_operands_ne_nil hn)
      (r := 1) (fun z hz ↦ by rcases List.mem_map.mp hz with ⟨i, _, rfl⟩; exact le_rfl),
      List.flatMap_map]
    change (List.range (Nbar 0).val).flatMap (fun i ↦ [prod i]) = _
    induction List.range (Nbar 0).val <;> simp [*]
  have hInj : Function.Injective prod := fun i j hEq ↦ by
    injection hEq with _ l; injection l with hp; exact (Prod.mk.inj hp).2
  have hnd : ([scalarProductSeqQExpr (Nbar 0).val].flatMap (opSubexprsAtLevel 1)).Nodup := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hflat]
    exact List.nodup_range.map hInj
  have hD : 1 ≤ maxNestingLevelOfExprs (finiteExprsUC scalarProductSeqQDetRep Nbar) := by
    rw [finiteExprsUC_scalarProductSeqQDetRep, maxNestingLevelOfExprs_singleton,
      nestingLevel_scalarProductSeqQExpr hn]; exact hn
  have hle := opsAtLevelSum_le_algOpWidthOfExprs_of_nodup hnd
    (exprs := finiteExprsUC scalarProductSeqQDetRep Nbar)
    (fun _ hw ↦ by simpa using hw) le_rfl hD
  rwa [opsAtLevelSum_singleton, opsAtLevel_one_scalarProductSeqQExpr hn] at hle

/-- Full-$W(\bar{N})$ op-deduplicated width of `scalarProductSeqQDetRep` equals $\bar{N}_0$. -/
@[simp] theorem algOpWidthWN_scalarProductSeqQDetRep (Nbar : ParamTuple 1)
    (stopIdx : Fin 1 → ℕ) :
    algOpWidthWN scalarProductSeqQDetRep Nbar stopIdx = (Nbar 0).val := by
  rw [algOpWidthWN_of_I_empty _ _ _ rfl, algOpWidthUC_scalarProductSeqQDetRep]

/-- Trial-operation comparison of scalar product with the doubling scheme (`scalarProductQDetRep`)
versus without the doubling scheme (`scalarProductSeqQDetRep`) over any nonempty finite set
$V \subseteq \mathbb{N}_+$ with $n \ge 4$: $\Delta P = 0$ across all width measures and
$\Delta D < 0$ on `algHeight`. -/
theorem scalarProductQDet_trial_comparison (V : Finset ℕ+) (hV : V.Nonempty)
    (hn : ∀ n ∈ V, 4 ≤ n.val) :
    deltaWidth V V (fun n ↦ (algWidthUC scalarProductQDetRep (fun _ ↦ n) : ℤ))
        (fun n ↦ (algWidthUC scalarProductSeqQDetRep (fun _ ↦ n) : ℤ)) = 0 ∧
      deltaHeight V V (fun n ↦ (algHeight scalarProductQDetRep (fun _ ↦ n) (fun _ ↦ 0) : ℤ))
        (fun n ↦ (algHeight scalarProductSeqQDetRep (fun _ ↦ n) (fun _ ↦ 0) : ℤ)) < 0 ∧
      deltaWidth V V (fun n ↦ (algWidthUCDedup scalarProductQDetRep (fun _ ↦ n) : ℤ))
        (fun n ↦ (algWidthUCDedup scalarProductSeqQDetRep (fun _ ↦ n) : ℤ)) = 0 ∧
      deltaWidth V V (fun n ↦ (algOpWidthUC scalarProductQDetRep (fun _ ↦ n) : ℤ))
        (fun n ↦ (algOpWidthUC scalarProductSeqQDetRep (fun _ ↦ n) : ℤ)) = 0 ∧
      deltaWidth V V (fun n ↦ (algOpWidthWN scalarProductQDetRep (fun _ ↦ n) (fun _ ↦ 0) : ℤ))
        (fun n ↦ (algOpWidthWN scalarProductSeqQDetRep (fun _ ↦ n) (fun _ ↦ 0) : ℤ)) = 0 := by
  refine ⟨deltaWidth_eq_zero_of_forall_eq V V _ _ fun n _ ↦ by simp,
    deltaHeight_lt_zero_of_forall_lt V V _ _ (by simpa using hV) fun n hnV ↦ ?_,
    deltaWidth_eq_zero_of_forall_eq V V _ _ fun n _ ↦ by simp,
    deltaWidth_eq_zero_of_forall_eq V V _ _ fun n _ ↦ by simp,
    deltaWidth_eq_zero_of_forall_eq V V _ _ fun n _ ↦ by simp⟩
  have hn4 : 4 ≤ n.val := hn n (Finset.mem_inter.mp hnV).1
  have hclog := (Nat.clog_le_iff_le_pow (by decide)).mpr (le_two_pow_sub_two hn4)
  rw [algHeight_scalarProductQDetRep, algHeight_scalarProductSeqQDetRep]
  change (Nat.clog 2 n.val + 1 : ℤ) < (n.val : ℤ); omega

/-! ### Subsection 4.3.3: Maximum Element in a Sequence ($k = 0, m = 1$, conditional) -/

/-- Comparison term for branch $j$ vs element $i \ne j$ in the sequence maximum $Q$-determinant:
strict $x_i < x_j$ for $i < j$ and non-strict $x_i \le x_j$ for $j < i$. -/
def maxSeqCmpExpr {n : ℕ} (j i : Fin n) : QExpr (Fin n) :=
  if i < j then .binary .lt (.var i) (.var j) else .binary .le (.var i) (.var j)

/-- List of $n - 1$ comparison operands for branch $j$ of the maximum-element $Q$-determinant. -/
def maxSeqBranchOperands (n : ℕ) (j : Fin n) : List (QExpr (Fin n)) :=
  ((List.finRange n).filter (fun i ↦ decide (i ≠ j))).map (maxSeqCmpExpr j)

/-- Disjoint exhaustive logical guard `u_j` for branch $j$ of the sequence maximum $Q$-determinant
using balanced conjunctive doubling (`doublingChain .and (.boolConst true)`). -/
def maxSeqBranchGuard (n : ℕ) (j : Fin n) : QExpr (Fin n) :=
  doublingChain .and (.boolConst true) (maxSeqBranchOperands n j)

/-- Conditional parameterless $Q$-determinant (`pureCond 1`, $k = 0$, $m = 1$, $l = n$) finding the
maximum element of a real sequence of length $n$. -/
def maxSeqQDet (n : ℕ) : QDeterminantRep 0 1 (Fin n) where
  part := AlgorithmPartition.pureCond 1
  uncondTerms := fun _ _ ↦ none
  condLength := fun _ _ ↦ n
  condTerms := fun _ j ↦
    (fun _ ↦ if hj : j < n then some (maxSeqBranchGuard n ⟨j, hj⟩) else none,
     fun _ ↦ if hj : j < n then some (.var ⟨j, hj⟩) else none)
  infTerms := fun _ _ ↦ (fun _ ↦ none, fun _ ↦ none)

/-- Realizability of `maxSeqQDet n` ($I = \emptyset$). -/
theorem isRealizable_maxSeqQDet (n : ℕ) : IsRealizable (maxSeqQDet n) :=
  isRealizable_of_I_empty rfl

/-- Syntactic well-typedness of `maxSeqQDet n`. -/
theorem isWellTyped_maxSeqQDet (n : ℕ) : (maxSeqQDet n).IsWellTyped :=
  isWellTyped_pureCond _ rfl
    (fun _ _ j _ u hu ↦ by
      change (if h : j < n then some (maxSeqBranchGuard n ⟨j, h⟩) else none) = some u at hu
      split_ifs at hu; cases hu
      refine isBoolExpr_doublingChain_and (.boolConst true) fun z hz ↦ ?_
      rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
      unfold maxSeqCmpExpr; split_ifs
      · exact .lt (.var i) (.var _)
      · exact .le (.var i) (.var _))
    (fun _ _ j _ w hw ↦ by
      change (if h : j < n then some (.var ⟨j, h⟩) else none) = some w at hw
      split_ifs at hw; cases hw; exact .var _)

private theorem length_maxSeqBranchOperands (n : ℕ) (j : Fin n) :
    (maxSeqBranchOperands n j).length = n - 1 := by
  unfold maxSeqBranchOperands; rw [List.length_map]
  have hnd : ((List.finRange n).filter (fun i ↦ decide (i ≠ j))).Nodup :=
    (List.nodup_finRange n).filter _
  have hset : ((List.finRange n).filter (fun i ↦ decide (i ≠ j))).toFinset =
      Finset.univ.erase j := by ext i; simp [Finset.mem_erase]
  rw [← List.toFinset_card_of_nodup hnd, hset, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_fin]

private theorem mem_finiteExprsUC_maxSeqQDet (n : ℕ) {w : QExpr (Fin n)} :
    w ∈ finiteExprsUC (maxSeqQDet n) ParamTuple.empty ↔
      ∃ j : Fin n, w = maxSeqBranchGuard n j ∨ w = .var j := by
  change w ∈ (([0] : List (Fin 1)).filter (· ∈ (∅ : Finset (Fin 1)))).filterMap (fun _ ↦ none) ++
    (([0] : List (Fin 1)).filter (· ∈ (Finset.univ : Finset (Fin 1)))).flatMap
      (fun _ ↦ (List.range n).flatMap fun j ↦
        (if h : j < n then some (maxSeqBranchGuard n ⟨j, h⟩) else none).toList ++
        (if h : j < n then some (.var ⟨j, h⟩) else none).toList) ↔ _
  simp only [List.filter_cons, Finset.notMem_empty, decide_false, Bool.false_eq_true, ↓reduceIte,
    List.filter_nil, List.filterMap_nil, List.nil_append, Finset.mem_univ, decide_true,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_flatMap, List.mem_range]
  refine ⟨fun ⟨j, hj, hw⟩ ↦ ?_, fun ⟨⟨j, hj⟩, hw⟩ ↦ ⟨j, hj, ?_⟩⟩
  · rw [dite_eq_left hj, dite_eq_left hj] at hw; exact ⟨⟨j, hj⟩, by simpa using hw⟩
  · rw [dite_eq_left hj, dite_eq_left hj]; simpa using hw

/-- For $n = 1$, the maximum-element $Q$-determinant has height $0$ (no comparisons needed). -/
theorem algHeight_maxSeqQDet_one (stopIdx : Fin 1 → ℕ) :
    algHeight (maxSeqQDet 1) ParamTuple.empty stopIdx = 0 := by
  rw [algHeight_of_I_empty _ ParamTuple.empty stopIdx rfl, ← Nat.le_zero,
    maxNestingLevelOfExprs_le_iff]
  rintro w hw; rcases (mem_finiteExprsUC_maxSeqQDet 1).mp hw with ⟨j, rfl | rfl⟩
  · have hlen := length_maxSeqBranchOperands 1 j
    rw [Nat.sub_self, List.length_eq_zero_iff] at hlen; simp [maxSeqBranchGuard, hlen]
  · simp

/-- For $n \ge 2$, the maximum-element $Q$-determinant has height $\lceil \log_2(n - 1) \rceil + 1$.
-/
theorem algHeight_maxSeqQDet {n : ℕ} (hn : 2 ≤ n) (stopIdx : Fin 1 → ℕ) :
    algHeight (maxSeqQDet n) ParamTuple.empty stopIdx = Nat.clog 2 (n - 1) + 1 := by
  rw [algHeight_of_I_empty _ ParamTuple.empty stopIdx rfl]
  have hguard : ∀ j : Fin n, nestingLevel (maxSeqBranchGuard n j) = Nat.clog 2 (n - 1) + 1 :=
    fun j ↦ by
      have hlen := length_maxSeqBranchOperands n j
      have hne : maxSeqBranchOperands n j ≠ [] := fun h ↦ by rw [h, List.length_nil] at hlen; omega
      unfold maxSeqBranchGuard
      rw [nestingLevel_doublingChain_of_uniform .and (.boolConst true) hne (b := 1) fun z hz ↦ by
        rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
        unfold maxSeqCmpExpr; split_ifs <;> rfl, hlen, Nat.add_comm]
  refine le_antisymm ((maxNestingLevelOfExprs_le_iff _ _).mpr fun w hw ↦ ?_) ?_
  · rcases (mem_finiteExprsUC_maxSeqQDet n).mp hw with ⟨j, rfl | rfl⟩
    · exact le_of_eq (hguard j)
    · simp
  · rw [← hguard ⟨0, by omega⟩]
    exact nestingLevel_le_maxNestingLevelOfExprs
      ((mem_finiteExprsUC_maxSeqQDet n).mpr ⟨⟨0, by omega⟩, Or.inl rfl⟩)

private theorem evalBool_maxSeqBranchGuard (n : ℕ) (j : Fin n) (σ : Interp (Fin n)) :
    evalBool σ (maxSeqBranchGuard n j) =
      some (((List.finRange n).filter (fun i ↦ decide (i ≠ j))).all fun i ↦
        if i < j then @decide (σ i < σ j) (Classical.propDecidable _)
        else @decide (σ i ≤ σ j) (Classical.propDecidable _)) := by
  unfold maxSeqBranchGuard maxSeqBranchOperands
  refine evalBool_doublingChain_and σ _ (maxSeqCmpExpr j) _ fun i _ ↦ ?_
  unfold maxSeqCmpExpr; split_ifs <;> simp [evalBool_lt_def, evalBool_le_def]

/-- For every length $n \ge 1$ and real input vector $\sigma : \mathrm{Fin}\ n \to \mathbb{R}$,
`maxSeqQDet n` evaluates to `some` of the exact maximum value $\max_i \sigma(i)$ via the unique
first maximizing branch index. -/
theorem evalReal_maxSeqQDet {n : ℕ} (hn : 1 ≤ n) (σ : Interp (Fin n)) :
    ∃ m : ℝ, (maxSeqQDet n).evalReal ParamTuple.empty σ 0 = some m ∧
      (∀ i : Fin n, σ i ≤ m) ∧ ∃ j : Fin n, σ j = m := by
  classical
  let m : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ σ
  obtain ⟨jMax, _, hjMax⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ σ
  have hex : ∃ k : ℕ, ∃ hk : k < n, σ ⟨k, hk⟩ = m := ⟨jMax.val, jMax.isLt, hjMax.symm⟩
  obtain ⟨hk₀, hm₀⟩ := Nat.find_spec hex
  let j₀ : Fin n := ⟨Nat.find hex, hk₀⟩
  have hle : ∀ i : Fin n, σ i ≤ σ j₀ := fun i ↦ hm₀ ▸ Finset.le_sup' σ (Finset.mem_univ i)
  have hlt_prev : ∀ i : Fin n, i < j₀ → σ i < σ j₀ := fun i hij ↦ by
    have hne : σ i ≠ m := fun heq ↦ Nat.find_min hex hij ⟨i.isLt, heq⟩
    rw [hm₀]; exact lt_of_le_of_ne (Finset.le_sup' σ (Finset.mem_univ i)) hne
  have hcond : ∀ j : Fin n, ((maxSeqQDet n).condTerms 0 j.val).1 ParamTuple.empty =
      some (maxSeqBranchGuard n j) := fun j ↦ dite_eq_left j.isLt
  have hu : UncondQTerm.evalBool ((maxSeqQDet n).condTerms 0 j₀.val).1 ParamTuple.empty σ =
      some true := by
    change (((maxSeqQDet n).condTerms 0 j₀.val).1 ParamTuple.empty).bind (QExpr.evalBool σ) = _
    rw [hcond j₀, Option.bind_some]; change evalBool σ (maxSeqBranchGuard n j₀) = some true
    rw [evalBool_maxSeqBranchGuard]
    simp only [Option.some.injEq, List.all_eq_true, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    intro i _; split_ifs with hij <;>
      [exact decide_eq_true (hlt_prev i hij); exact decide_eq_true (hle i)]
  have hw : UncondQTerm.evalReal ((maxSeqQDet n).condTerms 0 j₀.val).2 ParamTuple.empty σ =
      some (σ j₀) := by
    change (((maxSeqQDet n).condTerms 0 j₀.val).2 ParamTuple.empty).bind (QExpr.evalReal σ) = _
    rw [show ((maxSeqQDet n).condTerms 0 j₀.val).2 ParamTuple.empty =
      some (QExpr.var j₀) from dite_eq_left j₀.isLt]; rfl
  have hother : ∀ j : Fin ((maxSeqQDet n).condLength 0 ParamTuple.empty),
      j ≠ ⟨j₀.val, j₀.isLt⟩ →
      UncondQTerm.evalBool ((maxSeqQDet n).condTerms 0 j.val).1 ParamTuple.empty σ ≠ some true := by
    intro j hj
    let j' : Fin n := ⟨j.val, j.isLt⟩
    have hjne : j' ≠ j₀ := fun hEq ↦ hj (Fin.ext (congrArg Fin.val hEq))
    change (((maxSeqQDet n).condTerms 0 j.val).1 ParamTuple.empty).bind (QExpr.evalBool σ) ≠ _
    rw [hcond j', Option.bind_some]; change evalBool σ (maxSeqBranchGuard n j') ≠ some true
    rw [evalBool_maxSeqBranchGuard, ne_eq, Option.some.injEq, List.all_eq_true]
    intro hall; have hres := hall j₀ (by simp [List.mem_filter, hjne.symm])
    rcases lt_or_gt_of_ne hjne with hj_lt | hj_gt
    · have hnot : ¬ j₀ < j' := not_lt.mpr (le_of_lt hj_lt)
      simp only [hnot, ↓reduceIte, decide_eq_true_eq] at hres
      exact absurd (hlt_prev j' hj_lt) (not_lt.mpr hres)
    · simp only [hj_gt, ↓reduceIte, decide_eq_true_eq] at hres
      exact absurd (hle j') (not_le.mpr hres)
  have hC : (0 : Fin 1) ∈ (maxSeqQDet n).part.C := by
    change (0 : Fin 1) ∈ (AlgorithmPartition.pureCond 1).C; exact Finset.mem_univ 0
  exact ⟨σ j₀, QDeterminantRep.evalReal_of_mem_C_of_unique (maxSeqQDet n) ParamTuple.empty σ hC
    ⟨j₀.val, j₀.isLt⟩ hu hw hother, hle, j₀, rfl⟩

/-! ### Subsection 4.3.4: Quadratic Equation With and Without Unary Negation ($k = 0, m = 2$) -/

/-- Input variables $a, b, c$ of the quadratic equation $a x^2 + b x + c = 0$. -/
inductive QuadVar : Type
  | a | b | c
  deriving DecidableEq, Repr

/-- Discriminant expression $b^2 - 4ac$ (nesting level $3$). -/
def quadDiscrExpr : QExpr QuadVar :=
  .binary .sub (.binary .mul (.var .b) (.var .b))
    (.binary .mul (.binary .mul (.const 4) (.var .a)) (.var .c))

/-- Guard expression $(a \ne 0) \wedge (0 \le b^2 - 4ac)$ (nesting level $5$). -/
def quadCondExpr : QExpr QuadVar :=
  .binary .and (.binary .ne (.var .a) (.const 0)) (.binary .le (.const 0) quadDiscrExpr)

/-- Parametric quadratic root template with a customizable negation expression `negB` for $-b$
(either `.unary .neg (.var .b)` or `.binary .sub (.const 0) (.var .b)`). -/
def quadEqRootExprOf (negB : QExpr QuadVar) (plus : Bool) : QExpr QuadVar :=
  .binary .div
    (.binary (if plus then .add else .sub) negB (.unary .sqrt quadDiscrExpr))
    (.binary .mul (.const 2) (.var .a))

/-- Root expression using unary negation: $(-b \pm \sqrt{b^2 - 4ac}) / (2a)$ (nesting level $6$).
-/
def quadEqUnaryNegRootExpr (plus : Bool) : QExpr QuadVar :=
  quadEqRootExprOf (.unary .neg (.var .b)) plus

/-- Root expression without unary negation: $((0 - b) \pm \sqrt{b^2 - 4ac}) / (2a)$ (nesting level
$6$). -/
def quadEqNoNegRootExpr (plus : Bool) : QExpr QuadVar :=
  quadEqRootExprOf (.binary .sub (.const 0) (.var .b)) plus

/-- Conditional $Q$-determinant (`pureCond 2`, $k = 0$, $m = 2$, $l = 1$) solving
$a x^2 + b x + c = 0$ using unary negation. -/
def quadEqUnaryNegQDet : QDeterminantRep 0 2 QuadVar where
  part := AlgorithmPartition.pureCond 2
  uncondTerms := fun _ _ ↦ none
  condLength := fun _ _ ↦ 1
  condTerms := fun i j ↦
    (fun _ ↦ if j = 0 then some quadCondExpr else none,
     fun _ ↦ if j = 0 then some (quadEqUnaryNegRootExpr (decide (i.val = 1))) else none)
  infTerms := fun _ _ ↦ (fun _ ↦ none, fun _ ↦ none)

/-- Conditional $Q$-determinant (`pureCond 2`, $k = 0$, $m = 2$, $l = 1$) solving
$a x^2 + b x + c = 0$ without using the unary `-` operation. -/
def quadEqNoNegQDet : QDeterminantRep 0 2 QuadVar where
  part := AlgorithmPartition.pureCond 2
  uncondTerms := fun _ _ ↦ none
  condLength := fun _ _ ↦ 1
  condTerms := fun i j ↦
    (fun _ ↦ if j = 0 then some quadCondExpr else none,
     fun _ ↦ if j = 0 then some (quadEqNoNegRootExpr (decide (i.val = 1))) else none)
  infTerms := fun _ _ ↦ (fun _ ↦ none, fun _ ↦ none)

/-- Syntactic predicate verifying that a `QExpr` contains no unary negation `.unary .neg _`. -/
def QExpr.usesNoUnaryNeg {B : Type*} : QExpr B → Bool
  | .const _ | .boolConst _ | .var _ => true
  | .paren w => w.usesNoUnaryNeg
  | .unary .neg _ => false
  | .unary _ w => w.usesNoUnaryNeg
  | .binary _ w v => w.usesNoUnaryNeg && v.usesNoUnaryNeg

@[simp] theorem finiteExprsUC_quadEqUnaryNegQDet (Nbar : ParamTuple 0) :
    finiteExprsUC quadEqUnaryNegQDet Nbar =
      [quadCondExpr, quadEqUnaryNegRootExpr false, quadCondExpr, quadEqUnaryNegRootExpr true] :=
  rfl

@[simp] theorem finiteExprsUC_quadEqNoNegQDet (Nbar : ParamTuple 0) :
    finiteExprsUC quadEqNoNegQDet Nbar =
      [quadCondExpr, quadEqNoNegRootExpr false, quadCondExpr, quadEqNoNegRootExpr true] :=
  rfl

/-- Every expression in `quadEqNoNegQDet` is syntactically free of unary negation. -/
theorem usesNoUnaryNeg_quadEqNoNegQDet :
    ∀ w ∈ finiteExprsUC quadEqNoNegQDet ParamTuple.empty, w.usesNoUnaryNeg = true := by
  intro w hw
  rw [finiteExprsUC_quadEqNoNegQDet] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> decide

/-- Both root expressions of `quadEqUnaryNegQDet` contain a unary negation operation. -/
theorem not_usesNoUnaryNeg_quadEqUnaryNegRootExpr :
    (quadEqUnaryNegRootExpr false).usesNoUnaryNeg = false ∧
      (quadEqUnaryNegRootExpr true).usesNoUnaryNeg = false := by
  decide

/-- Realizability of `quadEqUnaryNegQDet` ($I = \emptyset$). -/
theorem isRealizable_quadEqUnaryNegQDet : IsRealizable quadEqUnaryNegQDet :=
  isRealizable_of_I_empty rfl

/-- Realizability of `quadEqNoNegQDet` ($I = \emptyset$). -/
theorem isRealizable_quadEqNoNegQDet : IsRealizable quadEqNoNegQDet :=
  isRealizable_of_I_empty rfl

private theorem isRealExpr_quadDiscrExpr : quadDiscrExpr.IsRealExpr :=
  .sub (.mul (.var _) (.var _)) (.mul (.mul (.const _) (.var _)) (.var _))

private theorem isBoolExpr_quadCondExpr : quadCondExpr.IsBoolExpr :=
  .and (.ne (.var _) (.const _)) (.le (.const _) isRealExpr_quadDiscrExpr)

private theorem isRealExpr_quadEqRootExprOf {negB : QExpr QuadVar} (hn : negB.IsRealExpr)
    (plus : Bool) : (quadEqRootExprOf negB plus).IsRealExpr := by
  cases plus
  · exact .div (.sub hn (.sqrt isRealExpr_quadDiscrExpr)) (.mul (.const _) (.var _))
  · exact .div (.add hn (.sqrt isRealExpr_quadDiscrExpr)) (.mul (.const _) (.var _))

private theorem isWellTyped_quadEqOf (A : QDeterminantRep 0 2 QuadVar) (negB : QExpr QuadVar)
    (hp : A.part = AlgorithmPartition.pureCond 2) (hl : ∀ i Nbar, A.condLength i Nbar = 1)
    (hneg : negB.IsRealExpr)
    (hc : ∀ i j, (A.condTerms i j).1 = fun _ ↦ if j = 0 then some quadCondExpr else none)
    (hr : ∀ i j, (A.condTerms i j).2 =
      fun _ ↦ if j = 0 then some (quadEqRootExprOf negB (decide (i.val = 1))) else none) :
    A.IsWellTyped :=
  isWellTyped_pureCond _ hp
    (fun i _ j hj u hu ↦ by
      have hj0 : j = 0 := by rw [hl] at hj; omega
      subst hj0; rw [hc] at hu; simp only [↓reduceIte, Option.some.injEq] at hu
      subst hu; exact isBoolExpr_quadCondExpr)
    (fun i _ j hj w hw ↦ by
      have hj0 : j = 0 := by rw [hl] at hj; omega
      subst hj0; rw [hr] at hw; simp only [↓reduceIte, Option.some.injEq] at hw
      subst hw; exact isRealExpr_quadEqRootExprOf hneg _)

/-- Syntactic well-typedness of `quadEqUnaryNegQDet`. -/
theorem isWellTyped_quadEqUnaryNegQDet : quadEqUnaryNegQDet.IsWellTyped :=
  isWellTyped_quadEqOf _ _ rfl (fun _ _ ↦ rfl) (.neg (.var _)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Syntactic well-typedness of `quadEqNoNegQDet`. -/
theorem isWellTyped_quadEqNoNegQDet : quadEqNoNegQDet.IsWellTyped :=
  isWellTyped_quadEqOf _ _ rfl (fun _ _ ↦ rfl) (.sub (.const _) (.var _))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private theorem evalReal_quadDiscrExpr (σ : Interp QuadVar) :
    evalReal σ quadDiscrExpr = some (σ .b ^ 2 - 4 * σ .a * σ .c) := by
  simp only [quadDiscrExpr, evalReal_sub_def, evalReal_mul_def, evalReal_const, evalReal_var]
  congr 1; ring

private theorem evalBool_quadCondExpr (σ : Interp QuadVar) :
    evalBool σ quadCondExpr =
      some (@decide (σ .a ≠ 0) (Classical.propDecidable _) &&
        @decide (0 ≤ σ .b ^ 2 - 4 * σ .a * σ .c) (Classical.propDecidable _)) := by
  simp [quadCondExpr, evalBool_and_def, evalBool_ne_def, evalBool_le_def, evalReal_quadDiscrExpr]

private theorem evalReal_quadEqRootExprOf {negB : QExpr QuadVar} (σ : Interp QuadVar)
    (hneg : evalReal σ negB = some (-σ .b)) (ha : σ .a ≠ 0)
    (hd : 0 ≤ σ .b ^ 2 - 4 * σ .a * σ .c) (plus : Bool) :
    evalReal σ (quadEqRootExprOf negB plus) =
      some (if plus then (-σ .b + Real.sqrt (σ .b ^ 2 - 4 * σ .a * σ .c)) / (2 * σ .a)
        else (-σ .b - Real.sqrt (σ .b ^ 2 - 4 * σ .a * σ .c)) / (2 * σ .a)) := by
  have h2a : 2 * σ .a ≠ 0 := mul_ne_zero (by norm_num) ha
  have hsqrt : evalReal σ (.unary .sqrt quadDiscrExpr) =
      some (Real.sqrt (σ .b ^ 2 - 4 * σ .a * σ .c)) :=
    evalReal_unary_sqrt_of_nonneg (evalReal_quadDiscrExpr σ) hd
  have hden : evalReal σ (.binary .mul (.const 2) (.var .a)) = some (2 * σ .a) := by
    simp [evalReal_mul_def]
  cases plus
  · simp [quadEqRootExprOf, evalReal_div_def, evalReal_sub_def, hneg, hsqrt, hden, h2a]
  · simp [quadEqRootExprOf, evalReal_div_def, evalReal_binary_add, hneg, hsqrt, hden, h2a]

private theorem quad_root_solves (a b c r : ℝ) (ha : a ≠ 0) (hd : 0 ≤ b ^ 2 - 4 * a * c)
    (hr : r = (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) ∨
      r = (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) :
    a * r ^ 2 + b * r + c = 0 := by
  have h2a : 2 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  rcases hr with rfl | rfl <;>
  · field_simp; ring_nf
    rw [show Real.sqrt (b ^ 2 - a * c * 4) = Real.sqrt (b ^ 2 - 4 * a * c) from
      congrArg Real.sqrt (by ring), Real.sq_sqrt hd]; ring

/-- Real evaluation and quadratic root correctness of `quadEqUnaryNegQDet` when $a \ne 0$ and
$b^2 - 4ac \ge 0$. -/
theorem evalReal_quadEqUnaryNegQDet (σ : Interp QuadVar) (ha : σ .a ≠ 0)
    (hd : 0 ≤ σ .b ^ 2 - 4 * σ .a * σ .c) :
    let s := Real.sqrt (σ .b ^ 2 - 4 * σ .a * σ .c)
    let r₀ := (-σ .b - s) / (2 * σ .a)
    let r₁ := (-σ .b + s) / (2 * σ .a)
    quadEqUnaryNegQDet.evalReal ParamTuple.empty σ 0 = some r₀ ∧
      quadEqUnaryNegQDet.evalReal ParamTuple.empty σ 1 = some r₁ ∧
      σ .a * r₀ ^ 2 + σ .b * r₀ + σ .c = 0 ∧
      σ .a * r₁ ^ 2 + σ .b * r₁ + σ .c = 0 := by
  have hu : UncondQTerm.evalBool (fun _ ↦ some quadCondExpr) ParamTuple.empty σ = some true := by
    change evalBool σ quadCondExpr = some true
    rw [evalBool_quadCondExpr, @decide_eq_true _ (Classical.propDecidable _) ha,
      @decide_eq_true _ (Classical.propDecidable _) hd]; rfl
  have hC : ∀ i : Fin 2, i ∈ quadEqUnaryNegQDet.part.C := fun i ↦ by
    change i ∈ (AlgorithmPartition.pureCond 2).C; exact Finset.mem_univ i
  have huniq : ∀ (i : Fin 2) (j : Fin (quadEqUnaryNegQDet.condLength i ParamTuple.empty)),
      j ≠ ⟨0, Nat.zero_lt_one⟩ → False := fun _ j hj ↦
    hj (Fin.ext (by have hlt : j.val < 1 := j.isLt; change j.val = 0; omega))
  refine ⟨QDeterminantRep.evalReal_of_mem_C_of_unique _ _ _ (hC 0) ⟨0, Nat.zero_lt_one⟩ hu
      (by change evalReal σ (quadEqRootExprOf (.unary .neg (.var .b)) false) = _
          exact evalReal_quadEqRootExprOf σ (by simp) ha hd false)
      (fun j hj ↦ (huniq 0 j hj).elim),
    QDeterminantRep.evalReal_of_mem_C_of_unique _ _ _ (hC 1) ⟨0, Nat.zero_lt_one⟩ hu
      (by change evalReal σ (quadEqRootExprOf (.unary .neg (.var .b)) true) = _
          exact evalReal_quadEqRootExprOf σ (by simp) ha hd true)
      (fun j hj ↦ (huniq 1 j hj).elim),
    quad_root_solves _ _ _ _ ha hd (Or.inr rfl), quad_root_solves _ _ _ _ ha hd (Or.inl rfl)⟩

/-- When $a = 0$ or $b^2 - 4ac < 0$, `quadEqUnaryNegQDet` evaluates to `none` for both roots. -/
theorem evalReal_quadEqUnaryNegQDet_none (σ : Interp QuadVar)
    (hfail : σ .a = 0 ∨ σ .b ^ 2 - 4 * σ .a * σ .c < 0) (i : Fin 2) :
    quadEqUnaryNegQDet.evalReal ParamTuple.empty σ i = none := by
  have hu : UncondQTerm.evalBool (quadEqUnaryNegQDet.condTerms i 0).1 ParamTuple.empty σ =
      some false := by
    change evalBool σ quadCondExpr = some false; rw [evalBool_quadCondExpr]
    rcases hfail with ha0 | hneg
    · rw [@decide_eq_false _ (Classical.propDecidable _) (not_not.mpr ha0)]; rfl
    · rw [@decide_eq_false _ (Classical.propDecidable _) (not_le.mpr hneg), Bool.and_false]
  have hC : i ∈ quadEqUnaryNegQDet.part.C := by
    change i ∈ (AlgorithmPartition.pureCond 2).C; exact Finset.mem_univ i
  rw [QDeterminantRep.evalReal_of_mem_C _ _ _ hC]
  change (List.finRange 1).findSome?
    (fun j ↦ CondQTerm.evalBranch (quadEqUnaryNegQDet.condTerms i j.val) ParamTuple.empty σ) = none
  rw [show List.finRange 1 = [0] from rfl]; simp [CondQTerm.evalBranch_of_false _ _ _ hu]

/-- For every interpretation $\sigma$ and output index $i \in \{0, 1\}$, `quadEqNoNegQDet` and
`quadEqUnaryNegQDet` evaluate to the exact same `Option ℝ`. -/
theorem evalReal_quadEqNoNegQDet_eq (σ : Interp QuadVar) (i : Fin 2) :
    quadEqNoNegQDet.evalReal ParamTuple.empty σ i =
      quadEqUnaryNegQDet.evalReal ParamTuple.empty σ i := by
  have hC₁ : i ∈ quadEqNoNegQDet.part.C := by
    change i ∈ (AlgorithmPartition.pureCond 2).C; exact Finset.mem_univ i
  have hC₂ : i ∈ quadEqUnaryNegQDet.part.C := by
    change i ∈ (AlgorithmPartition.pureCond 2).C; exact Finset.mem_univ i
  rw [QDeterminantRep.evalReal_of_mem_C _ _ _ hC₁, QDeterminantRep.evalReal_of_mem_C _ _ _ hC₂]
  let u : UncondQTerm 0 QuadVar := fun _ ↦ some quadCondExpr
  have hbr : CondQTerm.evalBranch (quadEqNoNegQDet.condTerms i 0) ParamTuple.empty σ =
      CondQTerm.evalBranch (quadEqUnaryNegQDet.condTerms i 0) ParamTuple.empty σ := by
    change CondQTerm.evalBranch (u, fun _ ↦ some (quadEqNoNegRootExpr (decide (i.val = 1))))
        ParamTuple.empty σ =
      CondQTerm.evalBranch (u, fun _ ↦ some (quadEqUnaryNegRootExpr (decide (i.val = 1))))
        ParamTuple.empty σ
    cases hu : UncondQTerm.evalBool u ParamTuple.empty σ with
    | none => rw [CondQTerm.evalBranch_eq_none_of_ne_true _ _ _ (by simp [hu]),
        CondQTerm.evalBranch_eq_none_of_ne_true _ _ _ (by simp [hu])]
    | some b => cases b with
      | false => rw [CondQTerm.evalBranch_of_false _ _ _ hu, CondQTerm.evalBranch_of_false _ _ _ hu]
      | true =>
        rw [CondQTerm.evalBranch_of_true _ _ _ hu, CondQTerm.evalBranch_of_true _ _ _ hu]
        change evalReal σ (quadEqNoNegRootExpr (decide (i.val = 1))) =
          evalReal σ (quadEqUnaryNegRootExpr (decide (i.val = 1)))
        have hneg : evalReal σ (.binary .sub (.const 0) (.var .b)) =
            evalReal σ (.unary .neg (.var .b)) := by simp [evalReal_sub_def]
        dsimp only [quadEqNoNegRootExpr, quadEqUnaryNegRootExpr, quadEqRootExprOf]
        cases decide (i.val = 1) <;> simp only [Bool.false_eq_true, ↓reduceIte,
          evalReal_div_def, evalReal_sub_def, evalReal_binary_add, hneg]
  change (List.finRange 1).findSome? (fun j ↦ CondQTerm.evalBranch
      (quadEqNoNegQDet.condTerms i j.val) ParamTuple.empty σ) =
    (List.finRange 1).findSome? (fun j ↦ CondQTerm.evalBranch
      (quadEqUnaryNegQDet.condTerms i j.val) ParamTuple.empty σ)
  rw [show List.finRange 1 = [0] from rfl]
  simp only [List.findSome?_cons, List.findSome?_nil, Fin.val_zero, hbr]

/-- Real evaluation and quadratic root correctness of `quadEqNoNegQDet` when $a \ne 0$ and
$b^2 - 4ac \ge 0$. -/
theorem evalReal_quadEqNoNegQDet (σ : Interp QuadVar) (ha : σ .a ≠ 0)
    (hd : 0 ≤ σ .b ^ 2 - 4 * σ .a * σ .c) :
    let s := Real.sqrt (σ .b ^ 2 - 4 * σ .a * σ .c)
    let r₀ := (-σ .b - s) / (2 * σ .a)
    let r₁ := (-σ .b + s) / (2 * σ .a)
    quadEqNoNegQDet.evalReal ParamTuple.empty σ 0 = some r₀ ∧
      quadEqNoNegQDet.evalReal ParamTuple.empty σ 1 = some r₁ ∧
      σ .a * r₀ ^ 2 + σ .b * r₀ + σ .c = 0 ∧
      σ .a * r₁ ^ 2 + σ .b * r₁ + σ .c = 0 := by
  rw [evalReal_quadEqNoNegQDet_eq σ 0, evalReal_quadEqNoNegQDet_eq σ 1]
  exact evalReal_quadEqUnaryNegQDet σ ha hd

private theorem quad_dedup_metrics_of (negB : QExpr QuadVar) (hnl : nestingLevel negB = 1)
    (ho1 : opsAtLevel 1 negB = 1) (ho_gt : ∀ r, 1 < r → opsAtLevel r negB = 0)
    (hs1 : opSubexprsAtLevel 1 negB = [negB])
    (hne_mulbb : negB ≠ .binary .mul (.var .b) (.var .b))
    (hne_mul4a : negB ≠ .binary .mul (.const 4) (.var .a))
    (hne_mul2a : negB ≠ .binary .mul (.const 2) (.var .a))
    (hne_nea0 : negB ≠ .binary .ne (.var .a) (.const 0)) :
    let exprs := [quadCondExpr, quadEqRootExprOf negB false, quadCondExpr,
      quadEqRootExprOf negB true]
    algWidthOfExprsDedup exprs 6 = 11 ∧ algOpWidthOfExprs exprs 6 = 5 := by
  classical
  let r0 := quadEqRootExprOf negB false; let r1 := quadEqRootExprOf negB true
  let exprs := [quadCondExpr, r0, quadCondExpr, r1]
  have hd_nl : nestingLevel quadDiscrExpr = 3 := by decide
  have hc_nl : nestingLevel quadCondExpr = 5 := by decide
  have hr_nl : ∀ p : Bool, nestingLevel (quadEqRootExprOf negB p) = 6 := fun p ↦ by
    cases p <;> simp [quadEqRootExprOf, hnl, hd_nl]
  have hd_ops : ∀ r, opsAtLevel r quadDiscrExpr =
      if r = 1 then 2 else if r = 2 ∨ r = 3 then 1 else 0 := fun r ↦ by
    rcases lt_or_ge 3 r with hr3 | hr3
    · rw [opsAtLevel_eq_zero_of_gt hr3]; split_ifs <;> omega
    · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> decide
  have hc_ops : ∀ r, opsAtLevel r quadCondExpr =
      if r = 1 then 3 else if 2 ≤ r ∧ r ≤ 5 then 1 else 0 := fun r ↦ by
    rcases lt_or_ge 5 r with hr5 | hr5
    · rw [opsAtLevel_eq_zero_of_gt hr5]; split_ifs <;> omega
    · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have ho_root : ∀ (p : Bool) (r : ℕ), 1 ≤ r → r ≤ 6 →
      opsAtLevel r (quadEqRootExprOf negB p) = if r = 1 then 4 else 1 := fun p r _ _ ↦ by
    have hgt : 1 < r → opsAtLevel r negB = 0 := ho_gt r
    cases p <;> simp only [quadEqRootExprOf, opsAtLevel_binary, opsAtLevel_unary,
      opsAtLevel_const, opsAtLevel_var, nestingLevel_binary, nestingLevel_unary,
      nestingLevel_const, nestingLevel_var, hnl, hd_nl, hd_ops] <;>
    rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ho1, hgt]
  have hne_cr0 : quadCondExpr ≠ r0 := fun h ↦ by
    have := congrArg nestingLevel h; rw [hc_nl, hr_nl false] at this; omega
  have hne_cr1 : quadCondExpr ≠ r1 := fun h ↦ by
    have := congrArg nestingLevel h; rw [hc_nl, hr_nl true] at this; omega
  have hne_r01 : r0 ≠ r1 := fun h ↦ by dsimp [r0, r1, quadEqRootExprOf] at h; cases h
  have hset_exprs : exprSetFinset exprs = {quadCondExpr, r0, r1} := by
    ext w; simp only [exprs, mem_exprSetFinset, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  have hsum_dedup : ∀ r, 1 ≤ r → r ≤ 6 →
      opsAtLevelSumDedup r exprs = if r = 1 then 11 else if r = 6 then 2 else 3 :=
    fun r hr1 hr6 ↦ by
      rw [opsAtLevelSumDedup_def, hset_exprs, Finset.sum_insert (by simp [hne_cr0, hne_cr1]),
        Finset.sum_pair hne_r01]
      dsimp only [r0, r1]; rw [hc_ops, ho_root false r hr1 hr6, ho_root true r hr1 hr6]
      split_ifs <;> omega
  have hWD : algWidthOfExprsDedup exprs 6 = 11 := le_antisymm
    ((algWidthOfExprsDedup_le_iff _ _ _).mpr fun r hr1 hr6 ↦ by
      rw [hsum_dedup r hr1 hr6]; split_ifs <;> omega)
    (by have h1 := opsAtLevelSumDedup_le_algWidthOfExprsDedup exprs (D := 6) (r := 1)
          le_rfl (by decide)
        rwa [hsum_dedup 1 le_rfl (by decide)] at h1)
  let q1a : QExpr QuadVar := .binary .ne (.var .a) (.const 0)
  let q1b : QExpr QuadVar := .binary .mul (.var .b) (.var .b)
  let q1c : QExpr QuadVar := .binary .mul (.const 4) (.var .a)
  let q1d : QExpr QuadVar := .binary .mul (.const 2) (.var .a)
  have hc1 : opSubexprsAtLevel 1 quadCondExpr = [q1a, q1b, q1c] := rfl
  have hd1 : opSubexprsAtLevel 1 quadDiscrExpr = [q1b, q1c] := rfl
  have hr1_sub : ∀ p : Bool, opSubexprsAtLevel 1 (quadEqRootExprOf negB p) =
      [negB, q1b, q1c, q1d] := fun p ↦ by
    cases p <;> simp [quadEqRootExprOf, opSubexprsAtLevel_binary, opSubexprsAtLevel_unary,
      opSubexprsAtLevel_const, opSubexprsAtLevel_var, nestingLevel_binary, nestingLevel_unary,
      nestingLevel_const, nestingLevel_var, hnl, hd_nl, hs1, hd1, q1b, q1c, q1d]
  have hset1 : opFinsetAtLevel 1 exprs = {q1a, q1b, q1c, negB, q1d} := by
    ext x; simp only [mem_opFinsetAtLevel, exprs, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨w, hw, hxw⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases hw with rfl | rfl | rfl | rfl <;>
      · try rw [hc1] at hxw
        try rw [hr1_sub false] at hxw
        try rw [hr1_sub true] at hxw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxw
        rcases hxw with rfl | rfl | rfl | rfl <;> simp
    · rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨quadCondExpr, Or.inl rfl, by rw [hc1]; simp⟩
      · exact ⟨quadCondExpr, Or.inl rfl, by rw [hc1]; simp⟩
      · exact ⟨quadCondExpr, Or.inl rfl, by rw [hc1]; simp⟩
      · exact ⟨r0, Or.inr (Or.inl rfl), by simp [r0, hr1_sub false]⟩
      · exact ⟨r0, Or.inr (Or.inl rfl), by simp [r0, hr1_sub false]⟩
  have h1ab : q1a ≠ q1b := fun h ↦ by dsimp [q1a, q1b] at h; cases h
  have h1ac : q1a ≠ q1c := fun h ↦ by dsimp [q1a, q1c] at h; cases h
  have h1ad : q1a ≠ q1d := fun h ↦ by dsimp [q1a, q1d] at h; cases h
  have h1bc : q1b ≠ q1c := fun h ↦ by injection h with _ h1 _; cases h1
  have h1bd : q1b ≠ q1d := fun h ↦ by injection h with _ h1 _; cases h1
  have h1cd : q1c ≠ q1d := fun h ↦ by
    injection h with _ h1 _; injection h1 with h2; norm_num at h2
  have ha : q1a ∉ ({q1b, q1c, negB, q1d} : Finset _) := by
    simpa [not_or] using ⟨h1ab, h1ac, hne_nea0.symm, h1ad⟩
  have hb : q1b ∉ ({q1c, negB, q1d} : Finset _) := by
    simpa [not_or] using ⟨h1bc, hne_mulbb.symm, h1bd⟩
  have hc : q1c ∉ ({negB, q1d} : Finset _) := by simpa [not_or] using ⟨hne_mul4a.symm, h1cd⟩
  have hcard1 : (opFinsetAtLevel 1 exprs).card = 5 := by
    rw [hset1, Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
      Finset.card_insert_of_notMem hc, Finset.card_pair hne_mul2a]
  have hWO : algOpWidthOfExprs exprs 6 = 5 := le_antisymm
    ((algOpWidthOfExprs_le_iff _ _ _).mpr fun r hr1 hr6 ↦ by
      rcases eq_or_lt_of_le hr1 with rfl | h1r
      · exact le_of_eq hcard1
      · refine le_trans (card_opFinsetAtLevel_le_opsAtLevelSumDedup r exprs) ?_
        rw [hsum_dedup r hr1 hr6]; split_ifs <;> omega)
    (hcard1 ▸ card_opFinsetAtLevel_le_algOpWidthOfExprs exprs le_rfl (by decide))
  exact ⟨hWD, hWO⟩

/-- Algorithm height of `quadEqUnaryNegQDet` equals $6$. -/
theorem algHeight_quadEqUnaryNegQDet (stopIdx : Fin 2 → ℕ) :
    algHeight quadEqUnaryNegQDet ParamTuple.empty stopIdx = 6 := by
  rw [algHeight_of_I_empty _ _ _ rfl]; decide

/-- Algorithm height of `quadEqNoNegQDet` equals $6$. -/
theorem algHeight_quadEqNoNegQDet (stopIdx : Fin 2 → ℕ) :
    algHeight quadEqNoNegQDet ParamTuple.empty stopIdx = 6 := by
  rw [algHeight_of_I_empty _ _ _ rfl]; decide

/-- Trial-operation comparison of the two quadratic equation $Q$-determinants (`quadEqNoNegQDet`
without unary `-` versus `quadEqUnaryNegQDet` with unary `-`): replacing unary `-b` at level $1$
with `0 - b` at level $1$ gives identical parallelism resource characteristics ($\Delta D = 0$ and
$\Delta P = 0$ across list, deduplicated, and op-deduplicated widths). -/
theorem quadEqQDet_trial_comparison (stopIdx : Fin 2 → ℕ) :
    deltaHeightConst
        (algHeight quadEqNoNegQDet ParamTuple.empty stopIdx : ℤ)
        (algHeight quadEqUnaryNegQDet ParamTuple.empty stopIdx : ℤ) = 0 ∧
      deltaWidthConst
        (algWidthUC quadEqNoNegQDet ParamTuple.empty : ℤ)
        (algWidthUC quadEqUnaryNegQDet ParamTuple.empty : ℤ) = 0 ∧
      deltaWidthConst
        (algWidthUCDedup quadEqNoNegQDet ParamTuple.empty : ℤ)
        (algWidthUCDedup quadEqUnaryNegQDet ParamTuple.empty : ℤ) = 0 ∧
      deltaWidthConst
        (algOpWidthUC quadEqNoNegQDet ParamTuple.empty : ℤ)
        (algOpWidthUC quadEqUnaryNegQDet ParamTuple.empty : ℤ) = 0 ∧
      deltaWidthConst
        (algOpWidthWN quadEqNoNegQDet ParamTuple.empty stopIdx : ℤ)
        (algOpWidthWN quadEqUnaryNegQDet ParamTuple.empty stopIdx : ℤ) = 0 := by
  have hm1 := quad_dedup_metrics_of (.unary .neg (.var .b)) rfl rfl
    (fun _ hr ↦ opsAtLevel_eq_zero_of_gt hr) rfl
    (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
  have hm2 := quad_dedup_metrics_of (.binary .sub (.const 0) (.var .b)) rfl rfl
    (fun _ hr ↦ opsAtLevel_eq_zero_of_gt hr) rfl
    (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
  have hH : maxNestingLevelOfExprs (finiteExprsUC quadEqUnaryNegQDet ParamTuple.empty) = 6 ∧
      maxNestingLevelOfExprs (finiteExprsUC quadEqNoNegQDet ParamTuple.empty) = 6 := by decide
  have hW : algWidthUC quadEqUnaryNegQDet ParamTuple.empty = 14 ∧
      algWidthUC quadEqNoNegQDet ParamTuple.empty = 14 := by decide
  have hD1 : algWidthUCDedup quadEqUnaryNegQDet ParamTuple.empty = 11 := by
    change algWidthOfExprsDedup _ (maxNestingLevelOfExprs _) = 11; rw [hH.1]; exact hm1.1
  have hD2 : algWidthUCDedup quadEqNoNegQDet ParamTuple.empty = 11 := by
    change algWidthOfExprsDedup _ (maxNestingLevelOfExprs _) = 11; rw [hH.2]; exact hm2.1
  have hO1 : algOpWidthUC quadEqUnaryNegQDet ParamTuple.empty = 5 := by
    change algOpWidthOfExprs _ (maxNestingLevelOfExprs _) = 5; rw [hH.1]; exact hm1.2
  have hO2 : algOpWidthUC quadEqNoNegQDet ParamTuple.empty = 5 := by
    change algOpWidthOfExprs _ (maxNestingLevelOfExprs _) = 5; rw [hH.2]; exact hm2.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [algHeight_quadEqNoNegQDet, algHeight_quadEqUnaryNegQDet]; rfl
  · rw [hW.2, hW.1]; rfl
  · rw [hD2, hD1]; rfl
  · rw [hO2, hO1]; rfl
  · rw [algOpWidthWN_of_I_empty _ _ _ rfl, algOpWidthWN_of_I_empty _ _ _ rfl, hO2, hO1]; rfl

end Papers.arxiv_2207_11915

end
