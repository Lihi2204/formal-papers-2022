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
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2207_11915.QParallelismResource
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Scalar Product of Vectors: $Q$-Determinant and Parallelism Resource

This module formalizes Subsection 3.1 of Valentina N. Aleeva and Rifkhat Zh. Aleev,
*"Parallelism Resource of Numerical Algorithms. Version 1"* (`arXiv:2207.11915v1`), under standard
Lean axioms: the $n$-dimensional real vector scalar product
$(\vec{a}^1, \vec{a}^2) = \sum_{i=1}^n a_i^1 a_i^2$, its syntactic doubling-scheme expression
`scalarProductQExpr`, its parameterized $Q$-determinant representation `scalarProductQDetRep` with
$N = \{n\}$, semantic evaluation agreement, realizability, and exact algorithm height
$D_{\mathcal{S}} = \lceil \log_2 n \rceil + 1$ and width $P_{\mathcal{S}} = n$.

## Main declarations

* `Papers.«arxiv-2207.11915».scalarProduct`: the $n$-dimensional real scalar product
  $\sum_{i=1}^n a_i^1 a_i^2$ and its algebraic bilinearity, symmetry, and nonnegativity laws.
* `Papers.«arxiv-2207.11915».scalarProductQExpr`, `Papers.«arxiv-2207.11915».scalarProductQDetRep`:
  syntactic doubling-scheme expression and parameterized $Q$-determinant representation of the
  scalar product algorithm $\mathcal{S}$.
* `Papers.«arxiv-2207.11915».evalReal_scalarProductQExpr`,
  `Papers.«arxiv-2207.11915».evalReal_scalarProductQDetRep`,
  `Papers.«arxiv-2207.11915».evalReal_scalarProductQDetRep_out`,
  `Papers.«arxiv-2207.11915».isWellTyped_scalarProductQDetRep`: syntactic well-typedness and
  semantic evaluation of `scalarProductQDetRep` to `scalarProduct`.
* `Papers.«arxiv-2207.11915».isRealizable_scalarProductQDetRep`,
  `Papers.«arxiv-2207.11915».algHeight_scalarProductQDetRep`,
  `Papers.«arxiv-2207.11915».algWidthUC_scalarProductQDetRep`,
  `Papers.«arxiv-2207.11915».algWidthActive_scalarProductQDetRep`,
  `Papers.«arxiv-2207.11915».algWidthUCDedup_scalarProductQDetRep`,
  `Papers.«arxiv-2207.11915».algWidthActiveDedup_scalarProductQDetRep`,
  `Papers.«arxiv-2207.11915».algOpWidthUC_scalarProductQDetRep`,
  `Papers.«arxiv-2207.11915».algOpWidthActive_scalarProductQDetRep`,
  `Papers.«arxiv-2207.11915».algOpWidthWN_scalarProductQDetRep`,
  `Papers.«arxiv-2207.11915».scalarProduct_parallelism_resource`: realizability and exact
  parallelism resource formulas $D_{\mathcal{S}} = \lceil \log_2 n \rceil + 1$ and
  $P_{\mathcal{S}} = n$ across list, expression-deduplicated, and op-deduplicated widths.

## Source correspondence

* Section 3, Subsection 3.1 (`\label{eq:sp}`, `\label{p:s}`, lines 665–700 of
  `AleevaAleevV1.tex`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_11915

open scoped BigOperators

/-! ### Subsection 3.1.1: Algebraic Scalar Product and Syntactic $Q$-Determinant -/

/-- The scalar product $(\vec{a}^1, \vec{a}^2) = \sum_{i=1}^n a_i^1 a_i^2$ of two $n$-dimensional
real vectors. -/
def scalarProduct (n : ℕ) (a1 a2 : Fin n → ℝ) : ℝ := ∑ i : Fin n, a1 i * a2 i

theorem scalarProduct_def (n : ℕ) (a1 a2 : Fin n → ℝ) :
    scalarProduct n a1 a2 = ∑ i : Fin n, a1 i * a2 i := rfl

@[simp, grind =] theorem scalarProduct_zero (a1 a2 : Fin 0 → ℝ) : scalarProduct 0 a1 a2 = 0 := by
  simp [scalarProduct]

/-- Recursive step splitting the $(n + 1)$-dimensional scalar product at the last coordinate. -/
theorem scalarProduct_succ (n : ℕ) (a1 a2 : Fin (n + 1) → ℝ) :
    scalarProduct (n + 1) a1 a2 =
      scalarProduct n (fun i ↦ a1 (Fin.castSucc i)) (fun i ↦ a2 (Fin.castSucc i)) +
        a1 (Fin.last n) * a2 (Fin.last n) := by
  simp [scalarProduct, Fin.sum_univ_castSucc]

/-- Symmetry $(\vec{a}^1, \vec{a}^2) = (\vec{a}^2, \vec{a}^1)$ of the real scalar product. -/
theorem scalarProduct_comm (n : ℕ) (a1 a2 : Fin n → ℝ) :
    scalarProduct n a1 a2 = scalarProduct n a2 a1 := by
  unfold scalarProduct; congr 1; ext i; ring

/-- Additivity of the scalar product in the first vector argument. -/
theorem scalarProduct_add_left (n : ℕ) (a1 a2 a3 : Fin n → ℝ) :
    scalarProduct n (fun i ↦ a1 i + a2 i) a3 =
      scalarProduct n a1 a3 + scalarProduct n a2 a3 := by
  simp [scalarProduct, add_mul, Finset.sum_add_distrib]

/-- Additivity of the scalar product in the second vector argument. -/
theorem scalarProduct_add_right (n : ℕ) (a1 a2 a3 : Fin n → ℝ) :
    scalarProduct n a1 (fun i ↦ a2 i + a3 i) =
      scalarProduct n a1 a2 + scalarProduct n a1 a3 := by
  simp [scalarProduct, mul_add, Finset.sum_add_distrib]

/-- Nonnegativity $(\vec{a}, \vec{a}) \ge 0$ of the Euclidean self-product. -/
theorem scalarProduct_self_nonneg (n : ℕ) (a : Fin n → ℝ) : 0 ≤ scalarProduct n a a :=
  Finset.sum_nonneg (fun i _ ↦ mul_self_nonneg (a i))

/-- Syntactic expression $\sum_{i=0}^{n-1} a_i^1 \cdot a_i^2$ parenthesized via the balanced
doubling scheme over the variable set $\mathrm{Fin}\ 2 \times \mathbb{N}$. -/
def scalarProductQExpr (n : ℕ) : QExpr (Fin 2 × ℕ) :=
  doublingChain .add (.const 0)
    ((List.range n).map (fun i ↦ .binary .mul (.var (0, i)) (.var (1, i))))

/-- Parameterized $Q$-determinant representation of the scalar product algorithm $\mathcal{S}$
with dimension parameter tuple $\bar{N} = (n)$ ($k = 1$, $m = 1$, $U = \{0\}$, $C = I = \emptyset$).
-/
def scalarProductQDetRep : QDeterminantRep 1 1 (Fin 2 × ℕ) where
  part := AlgorithmPartition.pureUncond 1
  uncondTerms := fun _ Nbar ↦ some (scalarProductQExpr (Nbar 0).val)
  condLength := fun _ _ ↦ 0
  condTerms := fun _ _ ↦ (fun _ ↦ none, fun _ ↦ none)
  infTerms := fun _ _ ↦ (fun _ ↦ none, fun _ ↦ none)

@[simp] theorem finiteExprsUC_scalarProductQDetRep (Nbar : ParamTuple 1) :
    finiteExprsUC scalarProductQDetRep Nbar = [scalarProductQExpr (Nbar 0).val] := rfl

private theorem list_range_prod_sum_eq_scalarProduct (n : ℕ) (σ : Interp (Fin 2 × ℕ)) :
    ((List.range n).map (fun i ↦ σ (0, i) * σ (1, i))).sum =
      scalarProduct n (fun i ↦ σ (0, i.val)) (fun i ↦ σ (1, i.val)) := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, scalarProduct_succ]
      simp

/-- Evaluating `scalarProductQExpr n` under any real variable interpretation $\sigma$ yields
`some` of the algebraic scalar product of $(a_0^1, \dots, a_{n-1}^1)$ and
$(a_0^2, \dots, a_{n-1}^2)$. -/
theorem evalReal_scalarProductQExpr (n : ℕ) (σ : Interp (Fin 2 × ℕ)) :
    evalReal σ (scalarProductQExpr n) =
      some (scalarProduct n (fun i ↦ σ (0, i.val)) (fun i ↦ σ (1, i.val))) := by
  unfold scalarProductQExpr
  rw [evalReal_doublingChain_add σ (List.range n)
    (fun i ↦ .binary .mul (.var (0, i)) (.var (1, i)))
    (fun i ↦ σ (0, i) * σ (1, i)) (fun _ _ ↦ rfl)]
  rw [list_range_prod_sum_eq_scalarProduct]

/-- Semantic evaluation of the sole unconditional $Q$-term of `scalarProductQDetRep` at parameter
tuple $\bar{N}$ under $\sigma$ equals `some` of the $(N_0)$-dimensional scalar product. -/
theorem evalReal_scalarProductQDetRep (Nbar : ParamTuple 1) (σ : Interp (Fin 2 × ℕ)) :
    UncondQTerm.evalReal (scalarProductQDetRep.uncondTerms 0) Nbar σ =
      some (scalarProduct (Nbar 0).val (fun i ↦ σ (0, i.val)) (fun i ↦ σ (1, i.val))) :=
  evalReal_scalarProductQExpr (Nbar 0).val σ

/-- End-to-end semantic evaluation of the $Q$-determinant `scalarProductQDetRep` at its output
index `0`. -/
theorem evalReal_scalarProductQDetRep_out (Nbar : ParamTuple 1) (σ : Interp (Fin 2 × ℕ)) :
    scalarProductQDetRep.evalReal Nbar σ 0 =
      some (scalarProduct (Nbar 0).val (fun i ↦ σ (0, i.val)) (fun i ↦ σ (1, i.val))) := by
  rw [scalarProductQDetRep.evalReal_of_mem_U Nbar σ (Finset.mem_univ 0)]
  exact evalReal_scalarProductQDetRep Nbar σ

/-- Syntactic well-typedness of the scalar product $Q$-determinant `scalarProductQDetRep`. -/
theorem isWellTyped_scalarProductQDetRep : scalarProductQDetRep.IsWellTyped where
  uncondReal _ _ _ e he := by
    dsimp [scalarProductQDetRep] at he
    cases he
    refine isRealExpr_doublingChain_add (.const 0) fun z hz ↦ ?_
    rcases List.mem_map.mp hz with ⟨j, _, rfl⟩
    exact .mul (.var (0, j)) (.var (1, j))
  condLogical _ hi := by change _ ∈ (∅ : Finset _) at hi; simp at hi
  condReal _ hi := by change _ ∈ (∅ : Finset _) at hi; simp at hi
  infLogical _ hi := by change _ ∈ (∅ : Finset _) at hi; simp at hi
  infReal _ hi := by change _ ∈ (∅ : Finset _) at hi; simp at hi

/-! ### Subsection 3.1.2: Realizability, Nesting Level, Operation Counts, and Parallelism -/

/-- The $Q$-effective implementation of the scalar product algorithm $\mathcal{S}$ is realizable
because $I = \emptyset$. -/
theorem isRealizable_scalarProductQDetRep : IsRealizable scalarProductQDetRep :=
  isRealizable_of_I_empty rfl

private theorem scalarProduct_operands_ne_nil {n : ℕ} (hn : 1 ≤ n) :
    ((List.range n).map
      (fun i ↦ (.binary .mul (.var (0, i)) (.var (1, i)) : QExpr (Fin 2 × ℕ)))) ≠ [] := by
  simp [Nat.ne_of_gt hn]

/-- For $n \ge 1$, the syntactic doubling-scheme expression `scalarProductQExpr n` has exact
nesting level $\lceil \log_2 n \rceil + 1$. -/
theorem nestingLevel_scalarProductQExpr {n : ℕ} (hn : 1 ≤ n) :
    nestingLevel (scalarProductQExpr n) = Nat.clog 2 n + 1 := by
  unfold scalarProductQExpr
  have h := nestingLevel_doublingChain_of_uniform .add (.const 0)
    (scalarProduct_operands_ne_nil hn) (b := 1) (by
      intro z hz
      rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
      rfl)
  simp only [List.length_map, List.length_range] at h
  omega

/-- Closed-form height $D_{\mathcal{S}}(n) = \lceil \log_2 n \rceil + 1$ of the scalar product
algorithm $\mathcal{S}$ under the doubling scheme. -/
def scalarProductHeight (n : ℕ) : ℕ := Nat.clog 2 n + 1

theorem scalarProductHeight_def (n : ℕ) : scalarProductHeight n = Nat.clog 2 n + 1 := rfl

@[simp] theorem scalarProductHeight_pos (n : ℕ) : 0 < scalarProductHeight n := Nat.succ_pos _

/-- Closed-form width $P_{\mathcal{S}}(n) = n$ of the scalar product algorithm $\mathcal{S}$ under
the doubling scheme. -/
def scalarProductWidth (n : ℕ) : ℕ := n

@[simp, grind =] theorem scalarProductWidth_def (n : ℕ) : scalarProductWidth n = n := rfl

/-- For every parameter tuple $\bar{N}$ and stopping-index assignment `stopIdx`, the algorithm
height $D_{\mathcal{S}}(\bar{N})$ of `scalarProductQDetRep` equals
$\lceil \log_2 \bar{N}_0 \rceil + 1$. -/
@[simp] theorem algHeight_scalarProductQDetRep (Nbar : ParamTuple 1) (stopIdx : Fin 1 → ℕ) :
    algHeight scalarProductQDetRep Nbar stopIdx = Nat.clog 2 (Nbar 0).val + 1 := by
  rw [algHeight_of_I_empty _ _ _ rfl, finiteExprsUC_scalarProductQDetRep,
    maxNestingLevelOfExprs_singleton]
  exact nestingLevel_scalarProductQExpr (Nbar 0).pos

theorem algHeight_scalarProductQDetRep_eq_height (Nbar : ParamTuple 1) (stopIdx : Fin 1 → ℕ) :
    algHeight scalarProductQDetRep Nbar stopIdx = scalarProductHeight (Nbar 0).val :=
  algHeight_scalarProductQDetRep Nbar stopIdx

private theorem list_range_ones_sum :
    ∀ m : ℕ, ((List.range m).map (fun _ ↦ (1 : ℕ))).sum = m
  | 0 => rfl
  | m + 1 => by rw [List.range_succ, List.map_append, List.sum_append, list_range_ones_sum m]; simp

/-- For $n \ge 1$, `scalarProductQExpr n` performs exactly $n$ operations (the $n$ pairwise
multiplications $a_i^1 \cdot a_i^2$) at nesting level $r = 1$. -/
theorem opsAtLevel_one_scalarProductQExpr {n : ℕ} (hn : 1 ≤ n) :
    opsAtLevel 1 (scalarProductQExpr n) = n := by
  unfold scalarProductQExpr
  rw [opsAtLevel_doublingChain_of_le_nestingLevel .add (.const 0)
    (scalarProduct_operands_ne_nil hn) (by
      intro z hz
      rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
      exact le_rfl)]
  rw [List.map_map]
  exact list_range_ones_sum n

/-- For $n \ge 1$ and every nesting level $r > 1$, `scalarProductQExpr n` performs at most $n - 1$
addition operations at level $r$. -/
theorem opsAtLevel_gt_one_scalarProductQExpr_le {n r : ℕ} (hn : 1 ≤ n) (hr : 1 < r) :
    opsAtLevel r (scalarProductQExpr n) ≤ n - 1 := by
  unfold scalarProductQExpr
  have h := opsAtLevel_doublingChain_le_sub_one .add (.const 0)
    (scalarProduct_operands_ne_nil hn) hr (by
      intro z hz
      rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
      exact le_rfl)
  simpa using h

/-- For $n \ge 1$ and every nesting level $r$, `scalarProductQExpr n` has at most $n$ operations
at level $r$. -/
theorem opsAtLevel_scalarProductQExpr_le {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    opsAtLevel r (scalarProductQExpr n) ≤ n := by
  rcases lt_trichotomy r 1 with hr0 | rfl | hr1
  · have h0 : r = 0 := by omega
    subst h0; simp
  · rw [opsAtLevel_one_scalarProductQExpr hn]
  · exact le_trans (opsAtLevel_gt_one_scalarProductQExpr_le hn hr1) (Nat.sub_le n 1)

/-- For every parameter tuple $\bar{N}$, the unconditional algorithm width
$P_{\mathcal{S}}(\bar{N})$ of `scalarProductQDetRep` equals $\bar{N}_0$. -/
@[simp] theorem algWidthUC_scalarProductQDetRep (Nbar : ParamTuple 1) :
    algWidthUC scalarProductQDetRep Nbar = (Nbar 0).val := by
  change algWidthOfExprs (finiteExprsUC scalarProductQDetRep Nbar)
    (maxNestingLevelOfExprs (finiteExprsUC scalarProductQDetRep Nbar)) = (Nbar 0).val
  rw [finiteExprsUC_scalarProductQDetRep, maxNestingLevelOfExprs_singleton]
  have hn : 1 ≤ (Nbar 0).val := (Nbar 0).pos
  apply le_antisymm
  · rw [algWidthOfExprs_le_iff]
    intro r _ _
    rw [opsAtLevelSum_singleton]
    exact opsAtLevel_scalarProductQExpr_le hn r
  · have hD : 1 ≤ nestingLevel (scalarProductQExpr (Nbar 0).val) := by
      rw [nestingLevel_scalarProductQExpr hn]; omega
    have hle := opsAtLevelSum_le_algWidthOfExprs
      [scalarProductQExpr (Nbar 0).val] (le_refl 1) hD
    rwa [opsAtLevelSum_singleton, opsAtLevel_one_scalarProductQExpr hn] at hle

/-- For every parameter tuple $\bar{N}$ and stopping-index assignment `stopIdx`, the active
algorithm width $P_{\mathcal{S}}(\bar{N})$ of `scalarProductQDetRep` equals $\bar{N}_0$. -/
@[simp] theorem algWidthActive_scalarProductQDetRep (Nbar : ParamTuple 1) (stopIdx : Fin 1 → ℕ) :
    algWidthActive scalarProductQDetRep Nbar stopIdx = (Nbar 0).val := by
  rw [algWidthActive_of_I_empty _ _ _ rfl, algWidthUC_scalarProductQDetRep]

/-- For every parameter tuple $\bar{N}$, the deduplicated unconditional algorithm width
`algWidthUCDedup scalarProductQDetRep Nbar` equals $\bar{N}_0$. -/
@[simp] theorem algWidthUCDedup_scalarProductQDetRep (Nbar : ParamTuple 1) :
    algWidthUCDedup scalarProductQDetRep Nbar = (Nbar 0).val := by
  have hn : 1 ≤ (Nbar 0).val := (Nbar 0).pos
  apply le_antisymm
  · exact le_trans (algWidthUCDedup_le_algWidthUC _ _)
      (le_of_eq (algWidthUC_scalarProductQDetRep Nbar))
  · have hD : 1 ≤ maxNestingLevelOfExprs (finiteExprsUC scalarProductQDetRep Nbar) := by
      rw [finiteExprsUC_scalarProductQDetRep, maxNestingLevelOfExprs_singleton,
        nestingLevel_scalarProductQExpr hn]
      omega
    have hle := opsAtLevelSum_le_algWidthOfExprsDedup_of_nodup
      (xs := [scalarProductQExpr (Nbar 0).val]) (exprs := finiteExprsUC scalarProductQDetRep Nbar)
      (List.nodup_singleton _) (fun _ hw ↦ by simpa using hw) le_rfl hD
    rwa [opsAtLevelSum_singleton, opsAtLevel_one_scalarProductQExpr hn] at hle

/-- For every parameter tuple $\bar{N}$ and stopping-index assignment `stopIdx`, the deduplicated
active algorithm width `algWidthActiveDedup scalarProductQDetRep Nbar stopIdx` equals $\bar{N}_0$.
-/
@[simp] theorem algWidthActiveDedup_scalarProductQDetRep (Nbar : ParamTuple 1)
    (stopIdx : Fin 1 → ℕ) :
    algWidthActiveDedup scalarProductQDetRep Nbar stopIdx = (Nbar 0).val := by
  rw [algWidthActiveDedup_of_I_empty _ _ _ rfl, algWidthUCDedup_scalarProductQDetRep]

private theorem doublingStep_nestingLevel_ge {B : Type*} (g : BinaryOp) {r : ℕ} :
    ∀ {xs : List (QExpr B)}, (∀ z ∈ xs, r ≤ nestingLevel z) →
      ∀ w ∈ doublingStep g xs, r ≤ nestingLevel w
  | [], _, _, hw => by simp at hw
  | [x], hge, w, hw => by
      simp only [doublingStep_singleton, List.mem_singleton] at hw
      subst hw; exact hge w List.mem_cons_self
  | x :: y :: rest, hge, w, hw => by
      simp only [doublingStep_pair_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · have hx := hge x List.mem_cons_self; simp only [nestingLevel_binary]; omega
      · exact doublingStep_nestingLevel_ge g
          (fun z hz ↦ hge z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz))) w hw'

private theorem doublingStep_flatMap_opSubexprs_of_le {B : Type*} (g : BinaryOp) {r : ℕ} :
    ∀ {xs : List (QExpr B)}, (∀ z ∈ xs, r ≤ nestingLevel z) →
      (doublingStep g xs).flatMap (opSubexprsAtLevel r) = xs.flatMap (opSubexprsAtLevel r)
  | [], _ | [_], _ => rfl
  | x :: y :: rest, hge => by
      have hx : r ≤ nestingLevel x := hge x List.mem_cons_self
      have hne : r ≠ max (nestingLevel x) (nestingLevel y) + 1 := by omega
      have ih := doublingStep_flatMap_opSubexprs_of_le g
        (fun z hz ↦ hge z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz)))
      simp only [doublingStep_pair_cons, List.flatMap_cons, opSubexprsAtLevel_binary, hne,
        ↓reduceIte, List.append_nil, List.append_assoc, ih]

private theorem doublingChainAux_opSubexprsAtLevel_of_le {B : Type*} (g : BinaryOp)
    (default : QExpr B) {r : ℕ} :
    ∀ (fuel : ℕ) {xs : List (QExpr B)}, xs ≠ [] → xs.length ≤ fuel →
      (∀ z ∈ xs, r ≤ nestingLevel z) →
      opSubexprsAtLevel r (doublingChainAux g default fuel xs) =
        xs.flatMap (opSubexprsAtLevel r)
  | 0, xs, hne, hfuel, _ => by
      cases xs with | nil => exact (hne rfl).elim | cons _ _ => simp at hfuel
  | _ + 1, [_], _, _, _ => by simp [doublingChainAux_singleton]
  | fuel + 1, x :: y :: rest, _, hfuel, hge => by
      have hlen := doublingStep_length g (x :: y :: rest)
      have hfuel' : (doublingStep g (x :: y :: rest)).length ≤ fuel := by
        simp only [List.length_cons] at hfuel hlen; omega
      have ih := doublingChainAux_opSubexprsAtLevel_of_le g default fuel (by simp) hfuel'
        (doublingStep_nestingLevel_ge g hge)
      change opSubexprsAtLevel r
        (doublingChainAux g default fuel (doublingStep g (x :: y :: rest))) = _
      rw [ih, doublingStep_flatMap_opSubexprs_of_le g hge]

private theorem opSubexprsAtLevel_doublingChain_of_le {B : Type*} (g : BinaryOp)
    (default : QExpr B) {xs : List (QExpr B)} (hne : xs ≠ []) {r : ℕ}
    (hge : ∀ z ∈ xs, r ≤ nestingLevel z) :
    opSubexprsAtLevel r (doublingChain g default xs) = xs.flatMap (opSubexprsAtLevel r) :=
  doublingChainAux_opSubexprsAtLevel_of_le g default xs.length hne le_rfl hge

/-- For every parameter tuple $\bar{N}$, the operation-deduplicated unconditional width
`algOpWidthUC scalarProductQDetRep Nbar` equals $\bar{N}_0$. -/
@[simp] theorem algOpWidthUC_scalarProductQDetRep (Nbar : ParamTuple 1) :
    algOpWidthUC scalarProductQDetRep Nbar = (Nbar 0).val := by
  have hn : 1 ≤ (Nbar 0).val := (Nbar 0).pos
  apply le_antisymm
  · exact le_trans (algOpWidthUC_le_algWidthUCDedup _ _)
      (le_of_eq (algWidthUCDedup_scalarProductQDetRep Nbar))
  · let prod : ℕ → QExpr (Fin 2 × ℕ) := fun i ↦ .binary .mul (.var (0, i)) (.var (1, i))
    have hflat : opSubexprsAtLevel 1 (scalarProductQExpr (Nbar 0).val) =
        (List.range (Nbar 0).val).map prod := by
      unfold scalarProductQExpr
      rw [opSubexprsAtLevel_doublingChain_of_le .add (.const 0)
        (scalarProduct_operands_ne_nil hn) (r := 1) (fun z hz ↦ by
          rcases List.mem_map.mp hz with ⟨i, _, rfl⟩; exact le_rfl)]
      rw [List.flatMap_map]
      change (List.range (Nbar 0).val).flatMap (fun i ↦ [prod i]) = _
      induction List.range (Nbar 0).val <;> simp [*]
    have hInj : Function.Injective prod := by
      intro i j hEq
      injection hEq with _ l
      injection l with hp
      exact (Prod.mk.inj hp).2
    have hnd : ([scalarProductQExpr (Nbar 0).val].flatMap (opSubexprsAtLevel 1)).Nodup := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hflat]
      exact List.nodup_range.map hInj
    have hD : 1 ≤ maxNestingLevelOfExprs (finiteExprsUC scalarProductQDetRep Nbar) := by
      rw [finiteExprsUC_scalarProductQDetRep, maxNestingLevelOfExprs_singleton,
        nestingLevel_scalarProductQExpr hn]
      omega
    have hle := opsAtLevelSum_le_algOpWidthOfExprs_of_nodup hnd
      (exprs := finiteExprsUC scalarProductQDetRep Nbar)
      (fun _ hw ↦ by simpa using hw) le_rfl hD
    rwa [opsAtLevelSum_singleton, opsAtLevel_one_scalarProductQExpr hn] at hle

/-- For every parameter tuple $\bar{N}$ and stopping-index assignment `stopIdx`, the
operation-deduplicated active width `algOpWidthActive scalarProductQDetRep Nbar stopIdx` equals
$\bar{N}_0$. -/
@[simp] theorem algOpWidthActive_scalarProductQDetRep (Nbar : ParamTuple 1)
    (stopIdx : Fin 1 → ℕ) :
    algOpWidthActive scalarProductQDetRep Nbar stopIdx = (Nbar 0).val := by
  rw [algOpWidthActive_of_I_empty _ _ _ rfl, algOpWidthUC_scalarProductQDetRep]

/-- For every parameter tuple $\bar{N}$ and stopping-index assignment `stopIdx`, the
full-$W(\bar{N})$ operation-deduplicated width `algOpWidthWN scalarProductQDetRep Nbar stopIdx`
equals $\bar{N}_0$. -/
@[simp] theorem algOpWidthWN_scalarProductQDetRep (Nbar : ParamTuple 1)
    (stopIdx : Fin 1 → ℕ) :
    algOpWidthWN scalarProductQDetRep Nbar stopIdx = (Nbar 0).val := by
  rw [algOpWidthWN_of_I_empty _ _ _ rfl, algOpWidthUC_scalarProductQDetRep]

/-- Complete characterization of the well-typedness, realizability, semantic correctness, height
$D_{\mathcal{S}} = \lceil \log_2 n \rceil + 1$, and width $P_{\mathcal{S}} = n$ (across list,
expression-deduplicated, op-deduplicated, and full-$W(\bar{N})$ widths) of `scalarProductQDetRep`.
-/
theorem scalarProduct_parallelism_resource :
    scalarProductQDetRep.IsWellTyped ∧ IsRealizable scalarProductQDetRep ∧
      ∀ (Nbar : ParamTuple 1) (stopIdx : Fin 1 → ℕ),
        algHeight scalarProductQDetRep Nbar stopIdx = Nat.clog 2 (Nbar 0).val + 1 ∧
          algWidthUC scalarProductQDetRep Nbar = (Nbar 0).val ∧
          algWidthActive scalarProductQDetRep Nbar stopIdx = (Nbar 0).val ∧
          algWidthUCDedup scalarProductQDetRep Nbar = (Nbar 0).val ∧
          algWidthActiveDedup scalarProductQDetRep Nbar stopIdx = (Nbar 0).val ∧
          algOpWidthUC scalarProductQDetRep Nbar = (Nbar 0).val ∧
          algOpWidthActive scalarProductQDetRep Nbar stopIdx = (Nbar 0).val ∧
          algOpWidthWN scalarProductQDetRep Nbar stopIdx = (Nbar 0).val ∧
          ∀ σ : Interp (Fin 2 × ℕ),
            scalarProductQDetRep.evalReal Nbar σ 0 =
              some (scalarProduct (Nbar 0).val
                (fun i ↦ σ (0, i.val)) (fun i ↦ σ (1, i.val))) :=
  ⟨isWellTyped_scalarProductQDetRep, isRealizable_scalarProductQDetRep, fun Nbar stopIdx ↦
    ⟨algHeight_scalarProductQDetRep Nbar stopIdx,
     algWidthUC_scalarProductQDetRep Nbar,
     algWidthActive_scalarProductQDetRep Nbar stopIdx,
     algWidthUCDedup_scalarProductQDetRep Nbar,
     algWidthActiveDedup_scalarProductQDetRep Nbar stopIdx,
     algOpWidthUC_scalarProductQDetRep Nbar,
     algOpWidthActive_scalarProductQDetRep Nbar stopIdx,
     algOpWidthWN_scalarProductQDetRep Nbar stopIdx,
     evalReal_scalarProductQDetRep_out Nbar⟩⟩

@[simp] theorem scalarProductHeight_one : scalarProductHeight 1 = 1 := by decide
@[simp] theorem scalarProductHeight_two : scalarProductHeight 2 = 2 := by decide
@[simp] theorem scalarProductHeight_four : scalarProductHeight 4 = 3 := by decide
@[simp] theorem scalarProductHeight_eight : scalarProductHeight 8 = 4 := by decide

end Papers.arxiv_2207_11915

end
