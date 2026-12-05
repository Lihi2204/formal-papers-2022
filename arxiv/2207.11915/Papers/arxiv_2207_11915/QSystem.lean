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
public import Papers.arxiv_2207_11915.QParallelismResource
import Mathlib.Tactic

/-!
# The $Q$-System: Bounded-Iteration Parallelism Resource and Flowcharts

This module formalizes Subsections 4.1 and 4.2 of Valentina N. Aleeva and Rifkhat Zh. Aleev,
*"Parallelism Resource of Numerical Algorithms. Version 1"* (`arXiv:2207.11915v1`), under standard
Lean axioms (Subsection 4.3 trial-operation $Q$-determinants and comparisons are formalized in
`Papers.«arxiv-2207.11915».QSystemTrial`):

1. **Subsection 4.1 — Theoretical Foundation of the $Q$-System**:
   Bounded-iteration expression sets $W(\bar{L})$ and $W(\bar{N}, \bar{L})$ for algorithms with
   conditional infinite $Q$-terms, bounded-iteration height $D_{\mathcal{A}}(\bar{N}, \bar{L})$ and
   width $P_{\mathcal{A}}(\bar{N}, \bar{L})$, monotonicity in the iteration bound $\bar{L}$,
   independence of $\bar{L}$ when $I = \emptyset$, and the comparison differences $\Delta D$ and
   $\Delta P$ over shared parameter domains $V_{\mathcal{A}} \cap V_{\mathcal{B}}$.
2. **Subsection 4.2 — Software Implementation of the $Q$-System**:
   JSON flowchart vertices, connectors, variable categories, and flowchart structural validity
   (instantiated on the 38-vertex, 45-edge Gauss--Seidel flowchart), the branch exhaustion
   procedure and its termination invariant, the $2 \times 2$ one-iteration Gauss--Seidel
   $Q$-determinant (`pureCond 2`), its well-typedness, evaluation, height, and op-deduplicated
   width, and the level-grouping array of lists data structure whose length equals
   $D_{\mathcal{A}}$ and whose $r$-th list size equals $\sum_{w} O_r^w$.

## Main declarations

- `Papers.«arxiv-2207.11915».boundedInfExprs`, `exprSetWNL`, `exprSetWL`, `algHeightBounded`,
  `algWidthBounded`, `algHeightBounded_mono`, `algWidthBounded_mono`: bounded-iteration expression
  sets $W(\bar{L}), W(\bar{N}, \bar{L})$ and parallelism resource characteristics
  $D_{\mathcal{A}}(\bar{N}, \bar{L}), P_{\mathcal{A}}(\bar{N}, \bar{L})$.
- `Papers.«arxiv-2207.11915».deltaHeight`, `deltaWidth`, `deltaHeight_lt_zero_of_forall_lt`,
  `deltaHeight_eq_zero_of_forall_eq`, `deltaHeight_gt_zero_of_forall_gt`: comparison differences
  $\Delta D, \Delta P$ and pointwise comparison criteria.
- `Papers.«arxiv-2207.11915».FlowchartBlockType`, `FlowchartEdgeType`, `Flowchart`,
  `Flowchart.IsValid`, `fig1GaussSeidelFlowchart`, `fig1GaussSeidelFlowchart_counts`,
  `fig1GaussSeidelFlowchart_isValid`, `nextBranchPrefix`: JSON flowchart representation,
  Gauss--Seidel flowchart validity, and branch exhaustion procedure.
- `Papers.«arxiv-2207.11915».GS2Var`, `gs2X1Expr`, `gs2X2Expr`, `gs2NormExpr`, `gs2CondExpr`,
  `gs2OneIterQDet`, `isWellTyped_gs2OneIterQDet`, `evalReal_gs2OneIterQDet`,
  `algHeightBoundedL_gs2OneIterQDet`, `algWidthBoundedL_gs2OneIterQDet`,
  `algOpWidthWN_gs2OneIterQDet`, `joinLevelArrays`, `exprLevelArray`, `qDetLevelArray`,
  `exprLevelArray_length`, `levelListLength_exprLevelArray`, `qDetLevelArray_length`,
  `levelListLength_qDetLevelArray`: one-iteration $2 \times 2$ Gauss--Seidel $Q$-determinant and
  the level-grouping array of lists.

## Source correspondence

- Subsection 4.1 (`\label{MCQ}`, `\label{WL}`, `\label{WNL}`, `\label{DL}`, `\label{PL}`,
  `\label{DNL}`, `\label{PNL}`, `\label{Delta}`, `\label{VDelta}`, lines 2220–2433 of
  `AleevaAleevV1.tex`): `boundedInfExprs`, `exprSetWNL`,
  `exprSetWL`, `algHeightBounded`, `algWidthBounded`, `algHeightBoundedL`, `algWidthBoundedL`,
  `deltaHeightConst`, `deltaWidthConst`, `deltaHeight`, `deltaWidth`, and comparison theorems.
- Subsection 4.2 (`\label{blocks}`, `\label{creationQdet}`, `\label{WQD}`, Figures 1–2,
  lines 2435–2838): `FlowchartBlockType`, `FlowchartEdgeType`, `FlowchartVarCategory`,
  `FlowchartVertex`, `FlowchartEdge`, `Flowchart`, `Flowchart.IsValid`,
  `fig1GaussSeidelFlowchart`, `fig1GaussSeidelFlowchart_counts`, `nextBranchPrefix`, `GS2Var`,
  `gs2X1Expr`, `gs2X2Expr`, `gs2NormExpr`, `gs2CondExpr`, `gs2OneIterQDet`,
  `isWellTyped_gs2OneIterQDet`, `evalReal_gs2OneIterQDet`, `algHeightBoundedL_gs2OneIterQDet`,
  `algWidthBoundedL_gs2OneIterQDet`, `algOpWidthWN_gs2OneIterQDet`, `joinLevelArrays`,
  `exprLevelArray`, `qDetLevelArray`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_11915

open scoped BigOperators

/-! ### Subsection 4.1: Bounded-Iteration Expression Sets and Parallelism Resource -/

private theorem maxNestingLevelOfExprs_def {B : Type*} (exprs : List (QExpr B)) :
    maxNestingLevelOfExprs exprs = (exprs.map QExpr.nestingLevel).foldl max 0 := rfl
private theorem opsAtLevelSum_def {B : Type*} (r : ℕ) (exprs : List (QExpr B)) :
    opsAtLevelSum r exprs = (exprs.map (QExpr.opsAtLevel r)).sum := rfl
private theorem algWidthOfExprs_def {B : Type*} (exprs : List (QExpr B)) (D : ℕ) :
    algWidthOfExprs exprs D =
      (List.range D).foldl (fun acc r ↦ max acc ((exprs.map (QExpr.opsAtLevel (r + 1))).sum)) 0 :=
  rfl
private theorem algWidthUC_def {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) :
    algWidthUC A Nbar =
      algWidthOfExprs (finiteExprsUC A Nbar) (maxNestingLevelOfExprs (finiteExprsUC A Nbar)) := rfl
private theorem exprSetWN_def {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) :
    exprSetWN A Nbar =
      {w | w ∈ finiteExprsUC A Nbar} ∪
        {w | ∃ i ∈ A.part.I, ∃ j : ℕ,
          (A.infTerms i j).1 Nbar = some w ∨ (A.infTerms i j).2 Nbar = some w} := rfl
private theorem qExpr_nestingLevel_def {B : Type*} (w : QExpr B) :
    w.nestingLevel = nestingLevel w := rfl
private theorem qExpr_opsAtLevel_def {B : Type*} (r : ℕ) (w : QExpr B) :
    w.opsAtLevel r = opsAtLevel r w := rfl

/-- Conditional-infinite branch expressions $u_j^i(\bar{N}), w_j^i(\bar{N})$ for $i \in I$ and
iteration indices $j \in \{0, \dots, \bar{L} - 1\}$ up to the iteration bound $\bar{L}$. -/
def boundedInfExprs {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (Lbar : ℕ) : List (QExpr B) :=
  (List.range Lbar).flatMap fun j ↦
    ((List.finRange m).filter (· ∈ A.part.I)).flatMap fun i ↦
      ((A.infTerms i j).1 Nbar).toList ++ ((A.infTerms i j).2 Nbar).toList

@[simp, grind =] theorem boundedInfExprs_zero {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) : boundedInfExprs A Nbar 0 = [] := rfl

/-- Unfolding one additional iteration step $\bar{L} \mapsto \bar{L} + 1$ appends the branch
expressions at iteration index $\bar{L}$ across all $i \in I$. -/
theorem boundedInfExprs_succ {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (Lbar : ℕ) :
    boundedInfExprs A Nbar (Lbar + 1) =
      boundedInfExprs A Nbar Lbar ++
        ((List.finRange m).filter (· ∈ A.part.I)).flatMap fun i ↦
          ((A.infTerms i Lbar).1 Nbar).toList ++ ((A.infTerms i Lbar).2 Nbar).toList := by
  simp [boundedInfExprs, List.range_succ, List.flatMap_append]

@[simp] theorem boundedInfExprs_of_I_empty {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (Lbar : ℕ) (hI : A.part.I = ∅) :
    boundedInfExprs A Nbar Lbar = [] := by simp [boundedInfExprs, hI]

/-- The bounded-iteration expression list $W(\bar{N}, \bar{L})$ combining the unconditional and
finite-conditional expressions from $U \cup C$ with the first $\bar{L}$ iterations of each
conditional infinite $Q$-term in $I$. -/
def exprSetWNL {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (Lbar : ℕ) : List (QExpr B) :=
  finiteExprsUC A Nbar ++ boundedInfExprs A Nbar Lbar

/-- Parameterless bounded-iteration expression list $W(\bar{L})$ when $N = \emptyset$ ($k = 0$). -/
def exprSetWL {m : ℕ} {B : Type*} (A : QDeterminantRep 0 m B) (Lbar : ℕ) : List (QExpr B) :=
  exprSetWNL A ParamTuple.empty Lbar

@[simp, grind =] theorem exprSetWNL_zero {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) :
    exprSetWNL A Nbar 0 = finiteExprsUC A Nbar := by simp [exprSetWNL]

@[simp] theorem exprSetWNL_of_I_empty {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (Lbar : ℕ) (hI : A.part.I = ∅) :
    exprSetWNL A Nbar Lbar = finiteExprsUC A Nbar := by simp [exprSetWNL, hI]

/-- Every expression in the bounded-iteration set $W(\bar{N}, \bar{L})$ belongs to the full
expression set $W(\bar{N})$. -/
theorem mem_exprSetWN_of_mem_exprSetWNL {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (Lbar : ℕ) {w : QExpr B}
    (hw : w ∈ exprSetWNL A Nbar Lbar) : w ∈ exprSetWN A Nbar := by
  rw [exprSetWN_def]
  simp only [exprSetWNL, List.mem_append] at hw
  rcases hw with hUC | hInf
  · exact Or.inl hUC
  · simp only [boundedInfExprs, List.mem_flatMap, List.mem_range, List.mem_filter,
      List.mem_finRange, true_and, List.mem_append, Option.mem_toList] at hInf
    rcases hInf with ⟨j, _, i, hi, hbranch⟩
    exact Or.inr ⟨i, decide_eq_true_eq.mp hi, j, hbranch⟩

/-- Algorithm height $D_{\mathcal{A}}(\bar{N}, \bar{L}) = \max_{w \in W(\bar{N}, \bar{L})} T^w$
for bounded iteration count $\bar{L}$. -/
def algHeightBounded {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (Lbar : ℕ) : ℕ :=
  maxNestingLevelOfExprs (exprSetWNL A Nbar Lbar)

/-- Parameterless bounded-iteration height $D_{\mathcal{A}}(\bar{L})$ when $N = \emptyset$. -/
def algHeightBoundedL {m : ℕ} {B : Type*} (A : QDeterminantRep 0 m B) (Lbar : ℕ) : ℕ :=
  algHeightBounded A ParamTuple.empty Lbar

/-- Algorithm width
$P_{\mathcal{A}}(\bar{N}, \bar{L}) = \max_{1 \le r \le D_{\mathcal{A}}(\bar{N}, \bar{L})}
\sum_{w \in W(\bar{N}, \bar{L})} O_r^w$ for bounded iteration count $\bar{L}$. -/
def algWidthBounded {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (Lbar : ℕ) : ℕ :=
  algWidthOfExprs (exprSetWNL A Nbar Lbar) (algHeightBounded A Nbar Lbar)

/-- Parameterless bounded-iteration width $P_{\mathcal{A}}(\bar{L})$ when $N = \emptyset$. -/
def algWidthBoundedL {m : ℕ} {B : Type*} (A : QDeterminantRep 0 m B) (Lbar : ℕ) : ℕ :=
  algWidthBounded A ParamTuple.empty Lbar

@[simp] theorem algHeightBounded_of_I_empty {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (Lbar : ℕ) (hI : A.part.I = ∅) :
    algHeightBounded A Nbar Lbar = maxNestingLevelOfExprs (finiteExprsUC A Nbar) := by
  simp [algHeightBounded, hI]

@[simp] theorem algWidthBounded_of_I_empty {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (Lbar : ℕ) (hI : A.part.I = ∅) :
    algWidthBounded A Nbar Lbar = algWidthUC A Nbar := by
  simp [algWidthBounded, algWidthUC_def, hI]

/-- When $I = \emptyset$, the bounded-iteration height and width are independent of $\bar{L}$. -/
theorem algHeightWidthBounded_indep_of_I_empty {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (L1 L2 : ℕ) (hI : A.part.I = ∅) :
    algHeightBounded A Nbar L1 = algHeightBounded A Nbar L2 ∧
      algWidthBounded A Nbar L1 = algWidthBounded A Nbar L2 := by simp [hI]

private theorem foldl_max_init (ns : List ℕ) (a : ℕ) :
    ns.foldl max a = max a (ns.foldl max 0) := by
  induction ns generalizing a with
  | nil => simp
  | cons n ns ih => simp only [List.foldl_cons]; rw [ih (max a n), ih (max 0 n)]; omega

private theorem maxNestingLevelOfExprs_append {B : Type*} (xs ys : List (QExpr B)) :
    maxNestingLevelOfExprs (xs ++ ys) =
      max (maxNestingLevelOfExprs xs) (maxNestingLevelOfExprs ys) := by
  simp only [maxNestingLevelOfExprs_def, List.map_append, List.foldl_append]; rw [foldl_max_init]

private theorem maxNestingLevelOfExprs_le_append_left {B : Type*} (xs ys : List (QExpr B)) :
    maxNestingLevelOfExprs xs ≤ maxNestingLevelOfExprs (xs ++ ys) := by
  rw [maxNestingLevelOfExprs_append]; exact le_max_left _ _

private theorem foldl_max_le_of_pointwise (rs : List ℕ) (f g : ℕ → ℕ) (a b : ℕ)
    (hab : a ≤ b) (hfg : ∀ r ∈ rs, f r ≤ g r) :
    rs.foldl (fun acc r ↦ max acc (f r)) a ≤ rs.foldl (fun acc r ↦ max acc (g r)) b := by
  induction rs generalizing a b with
  | nil => exact hab
  | cons r rs ih =>
    simp only [List.foldl_cons]
    refine ih (max a (f r)) (max b (g r)) ?_ (fun x hx ↦ hfg x (List.mem_cons_of_mem r hx))
    have hr : f r ≤ g r := hfg r List.mem_cons_self; omega

private theorem algWidthOfExprs_mono_height {B : Type*} (exprs : List (QExpr B))
    {D1 D2 : ℕ} (hD : D1 ≤ D2) : algWidthOfExprs exprs D1 ≤ algWidthOfExprs exprs D2 := by
  induction hD with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine le_trans ih ?_
    rw [algWidthOfExprs_def exprs m, algWidthOfExprs_def exprs (m + 1),
      List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact le_max_left _ _

private theorem algWidthOfExprs_le_append_left {B : Type*} (xs ys : List (QExpr B))
    {D1 D2 : ℕ} (hD : D1 ≤ D2) : algWidthOfExprs xs D1 ≤ algWidthOfExprs (xs ++ ys) D2 := by
  refine le_trans ?_ (algWidthOfExprs_mono_height (xs ++ ys) hD)
  rw [algWidthOfExprs_def, algWidthOfExprs_def]
  refine foldl_max_le_of_pointwise (List.range D1)
    (fun r ↦ (xs.map (QExpr.opsAtLevel (r + 1))).sum)
    (fun r ↦ ((xs ++ ys).map (QExpr.opsAtLevel (r + 1))).sum) 0 0 le_rfl ?_
  intro r _; simp [List.map_append, List.sum_append]

/-- Monotonicity of the bounded-iteration height $D_{\mathcal{A}}(\bar{N}, \bar{L})$ in the
iteration bound $\bar{L}$. -/
theorem algHeightBounded_mono {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) {L1 L2 : ℕ} (hL : L1 ≤ L2) :
    algHeightBounded A Nbar L1 ≤ algHeightBounded A Nbar L2 := by
  induction hL with
  | refl => exact le_rfl
  | @step L _ ih =>
    refine le_trans ih ?_; unfold algHeightBounded exprSetWNL
    rw [boundedInfExprs_succ, ← List.append_assoc]; exact maxNestingLevelOfExprs_le_append_left _ _

/-- Monotonicity of the bounded-iteration width $P_{\mathcal{A}}(\bar{N}, \bar{L})$ in the
iteration bound $\bar{L}$. -/
theorem algWidthBounded_mono {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) {L1 L2 : ℕ} (hL : L1 ≤ L2) :
    algWidthBounded A Nbar L1 ≤ algWidthBounded A Nbar L2 := by
  induction hL with
  | refl => exact le_rfl
  | @step L _ ih =>
    refine le_trans ih ?_; have hH := algHeightBounded_mono A Nbar (Nat.le_succ L)
    unfold algWidthBounded exprSetWNL
    rw [boundedInfExprs_succ, ← List.append_assoc]; exact algWidthOfExprs_le_append_left _ _ hH

/-! ### Subsection 4.1.4: Comparing Parallelism Resource Characteristics -/

/-- Parameterless height comparison difference $\Delta D = D_{\mathcal{A}} - D_{\mathcal{B}}$
when $N = \emptyset$ and $I = \emptyset$. -/
def deltaHeightConst (DA DB : ℤ) : ℤ := DA - DB

/-- Parameterless width comparison difference $\Delta P = P_{\mathcal{A}} - P_{\mathcal{B}}$
when $N = \emptyset$ and $I = \emptyset$. -/
def deltaWidthConst (PA PB : ℤ) : ℤ := PA - PB

/-- Total height comparison difference
$\Delta D = \sum_{x \in V_{\mathcal{A}} \cap V_{\mathcal{B}}} (D_{\mathcal{A}}(x) -
D_{\mathcal{B}}(x))$ over a common finite parameter domain. -/
def deltaHeight {α : Type*} [DecidableEq α] (VA VB : Finset α) (DA DB : α → ℤ) : ℤ :=
  ∑ x ∈ VA ∩ VB, (DA x - DB x)

/-- Total width comparison difference
$\Delta P = \sum_{x \in V_{\mathcal{A}} \cap V_{\mathcal{B}}} (P_{\mathcal{A}}(x) -
P_{\mathcal{B}}(x))$ over a common finite parameter domain. -/
def deltaWidth {α : Type*} [DecidableEq α] (VA VB : Finset α) (PA PB : α → ℤ) : ℤ :=
  ∑ x ∈ VA ∩ VB, (PA x - PB x)

@[simp, grind =] theorem deltaHeight_singleton {α : Type*} [DecidableEq α]
    (x : α) (DA DB : α → ℤ) :
    deltaHeight {x} {x} DA DB = deltaHeightConst (DA x) (DB x) := by
  simp [deltaHeight, deltaHeightConst]

@[simp, grind =] theorem deltaWidth_singleton {α : Type*} [DecidableEq α]
    (x : α) (PA PB : α → ℤ) :
    deltaWidth {x} {x} PA PB = deltaWidthConst (PA x) (PB x) := by
  simp [deltaWidth, deltaWidthConst]

@[simp, grind =] theorem deltaHeight_self {α : Type*} [DecidableEq α]
    (VA : Finset α) (DA : α → ℤ) : deltaHeight VA VA DA DA = 0 := by simp [deltaHeight]

@[simp, grind =] theorem deltaWidth_self {α : Type*} [DecidableEq α]
    (VA : Finset α) (PA : α → ℤ) : deltaWidth VA VA PA PA = 0 := by simp [deltaWidth]

/-- Skew-symmetry of the height comparison difference $\Delta D$ under swapping $\mathcal{A}$ and
$\mathcal{B}$. -/
theorem deltaHeight_skew {α : Type*} [DecidableEq α]
    (VA VB : Finset α) (DA DB : α → ℤ) :
    deltaHeight VA VB DA DB = -deltaHeight VB VA DB DA := by
  unfold deltaHeight; rw [Finset.inter_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; ring

/-- Skew-symmetry of the width comparison difference $\Delta P$ under swapping $\mathcal{A}$ and
$\mathcal{B}$. -/
theorem deltaWidth_skew {α : Type*} [DecidableEq α]
    (VA VB : Finset α) (PA PB : α → ℤ) :
    deltaWidth VA VB PA PB = -deltaWidth VB VA PB PA :=
  deltaHeight_skew VA VB PA PB

/-- If $D_{\mathcal{A}}(x) = D_{\mathcal{B}}(x)$ for all
$x \in V_{\mathcal{A}} \cap V_{\mathcal{B}}$, then $\Delta D = 0$. -/
theorem deltaHeight_eq_zero_of_forall_eq {α : Type*} [DecidableEq α]
    (VA VB : Finset α) (DA DB : α → ℤ)
    (hEq : ∀ x ∈ VA ∩ VB, DA x = DB x) : deltaHeight VA VB DA DB = 0 :=
  Finset.sum_eq_zero fun x hx ↦ sub_eq_zero.mpr (hEq x hx)

/-- If $V_{\mathcal{A}} \cap V_{\mathcal{B}} \ne \emptyset$ and
$D_{\mathcal{A}}(x) > D_{\mathcal{B}}(x)$ for all $x \in V_{\mathcal{A}} \cap V_{\mathcal{B}}$,
then $\Delta D > 0$. -/
theorem deltaHeight_gt_zero_of_forall_gt {α : Type*} [DecidableEq α]
    (VA VB : Finset α) (DA DB : α → ℤ)
    (hV : (VA ∩ VB).Nonempty) (hGt : ∀ x ∈ VA ∩ VB, DB x < DA x) :
    0 < deltaHeight VA VB DA DB :=
  Finset.sum_pos (fun x hx ↦ sub_pos.mpr (hGt x hx)) hV

/-- If $V_{\mathcal{A}} \cap V_{\mathcal{B}} \ne \emptyset$ and
$D_{\mathcal{A}}(x) < D_{\mathcal{B}}(x)$ for all $x \in V_{\mathcal{A}} \cap V_{\mathcal{B}}$,
then $\Delta D < 0$. -/
theorem deltaHeight_lt_zero_of_forall_lt {α : Type*} [DecidableEq α]
    (VA VB : Finset α) (DA DB : α → ℤ)
    (hV : (VA ∩ VB).Nonempty) (hLt : ∀ x ∈ VA ∩ VB, DA x < DB x) :
    deltaHeight VA VB DA DB < 0 := by
  rw [deltaHeight_skew, Left.neg_neg_iff]
  refine deltaHeight_gt_zero_of_forall_gt VB VA DB DA (by rwa [Finset.inter_comm]) ?_
  intro x hx; rw [Finset.inter_comm] at hx; exact hLt x hx

/-- If $V_{\mathcal{A}} \cap V_{\mathcal{B}} \ne \emptyset$ and
$P_{\mathcal{A}}(x) < P_{\mathcal{B}}(x)$ for all $x \in V_{\mathcal{A}} \cap V_{\mathcal{B}}$,
then $\Delta P < 0$. -/
theorem deltaWidth_lt_zero_of_forall_lt {α : Type*} [DecidableEq α]
    (VA VB : Finset α) (PA PB : α → ℤ)
    (hV : (VA ∩ VB).Nonempty) (hLt : ∀ x ∈ VA ∩ VB, PA x < PB x) :
    deltaWidth VA VB PA PB < 0 :=
  deltaHeight_lt_zero_of_forall_lt VA VB PA PB hV hLt

/-- If $P_{\mathcal{A}}(x) = P_{\mathcal{B}}(x)$ for all
$x \in V_{\mathcal{A}} \cap V_{\mathcal{B}}$, then $\Delta P = 0$. -/
theorem deltaWidth_eq_zero_of_forall_eq {α : Type*} [DecidableEq α]
    (VA VB : Finset α) (PA PB : α → ℤ)
    (hEq : ∀ x ∈ VA ∩ VB, PA x = PB x) : deltaWidth VA VB PA PB = 0 :=
  deltaHeight_eq_zero_of_forall_eq VA VB PA PB hEq

/-- If $V_{\mathcal{A}} \cap V_{\mathcal{B}} \ne \emptyset$ and
$P_{\mathcal{A}}(x) > P_{\mathcal{B}}(x)$ for all $x \in V_{\mathcal{A}} \cap V_{\mathcal{B}}$,
then $\Delta P > 0$. -/
theorem deltaWidth_gt_zero_of_forall_gt {α : Type*} [DecidableEq α]
    (VA VB : Finset α) (PA PB : α → ℤ)
    (hV : (VA ∩ VB).Nonempty) (hGt : ∀ x ∈ VA ∩ VB, PB x < PA x) :
    0 < deltaWidth VA VB PA PB :=
  deltaHeight_gt_zero_of_forall_gt VA VB PA PB hV hGt

/-- Conversely, if $\Delta D < 0$, then the shared domain $V_{\mathcal{A}} \cap V_{\mathcal{B}}$
contains at least one parameter tuple $x$ where $D_{\mathcal{A}}(x) < D_{\mathcal{B}}(x)$. -/
theorem exists_lt_of_deltaHeight_lt_zero {α : Type*} [DecidableEq α]
    {VA VB : Finset α} {DA DB : α → ℤ} (h : deltaHeight VA VB DA DB < 0) :
    ∃ x ∈ VA ∩ VB, DA x < DB x := by
  by_contra hNot; push Not at hNot
  have hNonneg : 0 ≤ deltaHeight VA VB DA DB :=
    Finset.sum_nonneg fun x hx ↦ sub_nonneg.mpr (hNot x hx)
  omega

/-! ### Subsection 4.2.1: JSON Flowchart Blocks, Connectors, and Branch Exhaustion -/

/-- The six JSON vertex block types in the $Q$-system flowchart subsystem:
`0` = Start, `1` = End, `2` = process, `3` = decision, `4` = Input data, `5` = Output data. -/
inductive FlowchartBlockType : Type
  | start | endBlock | process | decision | inputData | outputData
  deriving DecidableEq, Repr

/-- Numerical JSON `Type` code ($0..5$) of a flowchart block. -/
def FlowchartBlockType.toCode : FlowchartBlockType → ℕ
  | .start => 0 | .endBlock => 1 | .process => 2
  | .decision => 3 | .inputData => 4 | .outputData => 5

/-- Decodes a JSON `Type` integer ($0..5$) into a `FlowchartBlockType`. -/
def FlowchartBlockType.ofCode : ℕ → Option FlowchartBlockType
  | 0 => some .start | 1 => some .endBlock | 2 => some .process
  | 3 => some .decision | 4 => some .inputData | 5 => some .outputData | _ => none

@[simp, grind =] theorem FlowchartBlockType.ofCode_toCode (t : FlowchartBlockType) :
    FlowchartBlockType.ofCode t.toCode = some t := by cases t <;> rfl

/-- The three JSON edge connector types in the $Q$-system flowchart subsystem:
`0` = pass by condition `false`, `1` = pass by condition `true`, `2` = normal connection. -/
inductive FlowchartEdgeType : Type
  | passFalse | passTrue | normal
  deriving DecidableEq, Repr

/-- Numerical JSON `Type` code ($0..2$) of a flowchart edge connector. -/
def FlowchartEdgeType.toCode : FlowchartEdgeType → ℕ
  | .passFalse => 0 | .passTrue => 1 | .normal => 2

/-- Decodes a JSON `Type` integer ($0..2$) into a `FlowchartEdgeType`. -/
def FlowchartEdgeType.ofCode : ℕ → Option FlowchartEdgeType
  | 0 => some .passFalse | 1 => some .passTrue | 2 => some .normal | _ => none

@[simp, grind =] theorem FlowchartEdgeType.ofCode_toCode (t : FlowchartEdgeType) :
    FlowchartEdgeType.ofCode t.toCode = some t := by cases t <;> rfl

/-- The four variable categories in a $Q$-system flowchart:
dimension parameters, input variables, output variables, and internal variables. -/
inductive FlowchartVarCategory : Type
  | dimParam | inputVar | outputVar | internalVar
  deriving DecidableEq, Repr

/-- A vertex block in the JSON description of an algorithm flowchart. -/
structure FlowchartVertex where
  /-- Block identifier `Id`. -/
  id : ℕ
  /-- Block type (`0..5`). -/
  blockType : FlowchartBlockType
  /-- Text content `Content` of the block. -/
  content : String
  deriving DecidableEq, Repr

/-- A directed connector edge in the JSON description of an algorithm flowchart. -/
structure FlowchartEdge where
  /-- Source block identifier `From`. -/
  fromId : ℕ
  /-- Target block identifier `To`. -/
  toId : ℕ
  /-- Connector type (`0..2`). -/
  edgeType : FlowchartEdgeType
  deriving DecidableEq, Repr

/-- A flowchart graph consisting of a list of vertex blocks and a list of connector edges. -/
structure Flowchart where
  /-- Vertex blocks of the flowchart. -/
  vertices : List FlowchartVertex
  /-- Connector edges of the flowchart. -/
  edges : List FlowchartEdge
  deriving DecidableEq, Repr

/-- Number of incoming flowlines into block `vId`. -/
def Flowchart.inDegree (fc : Flowchart) (vId : ℕ) : ℕ :=
  (fc.edges.filter (fun e ↦ e.toId == vId)).length

/-- Number of outgoing flowlines from block `vId`. -/
def Flowchart.outDegree (fc : Flowchart) (vId : ℕ) : ℕ :=
  (fc.edges.filter (fun e ↦ e.fromId == vId)).length

/-- Number of outgoing flowlines of connector type `t` from block `vId`. -/
def Flowchart.outDegreeOfType (fc : Flowchart) (vId : ℕ) (t : FlowchartEdgeType) : ℕ :=
  (fc.edges.filter (fun e ↦ (e.fromId == vId) && decide (e.edgeType = t))).length

/-- Structural validity constraints for a $Q$-system flowchart:
1. There is exactly one `start` block and one `endBlock` block;
2. The `start` block has one outgoing flowline and no incoming flowline;
3. The `endBlock` block has one incoming flowline and no outgoing flowline;
4. Every `decision` block has exactly two outgoing flowlines, one for `passTrue` and one for
   `passFalse`. -/
def Flowchart.IsValid (fc : Flowchart) : Prop :=
  (fc.vertices.filter (fun v ↦ decide (v.blockType = .start))).length = 1 ∧
  (fc.vertices.filter (fun v ↦ decide (v.blockType = .endBlock))).length = 1 ∧
  (∀ v ∈ fc.vertices, v.blockType = .start →
    fc.inDegree v.id = 0 ∧ fc.outDegree v.id = 1) ∧
  (∀ v ∈ fc.vertices, v.blockType = .endBlock →
    fc.inDegree v.id = 1 ∧ fc.outDegree v.id = 0) ∧
  (∀ v ∈ fc.vertices, v.blockType = .decision →
    fc.outDegree v.id = 2 ∧
    fc.outDegreeOfType v.id .passTrue = 1 ∧
    fc.outDegreeOfType v.id .passFalse = 1)

/-- Decidability of `Flowchart.IsValid` for finite JSON flowcharts. -/
instance instDecidableFlowchartIsValid (fc : Flowchart) : Decidable fc.IsValid := by
  unfold Flowchart.IsValid; infer_instance

/-- The 38-vertex, 45-edge JSON flowchart of the Gauss--Seidel method for solving systems of
linear equations. -/
def fig1GaussSeidelFlowchart : Flowchart where
  vertices := [
    ⟨1, .start, "Start"⟩, ⟨2, .inputData, "A[n,n]"⟩, ⟨3, .inputData, "B[n]"⟩,
    ⟨4, .inputData, "x0[n]"⟩, ⟨5, .inputData, "e"⟩, ⟨6, .inputData, "iterations"⟩,
    ⟨7, .process, "it=1"⟩, ⟨8, .process, "i=1"⟩, ⟨9, .decision, "i<=n"⟩,
    ⟨10, .process, "X(i)=x0(i)"⟩, ⟨11, .process, "i=i+1"⟩, ⟨12, .process, "i=1"⟩,
    ⟨13, .decision, "i<=n"⟩, ⟨14, .process, "newX(i)=B(i)"⟩, ⟨15, .process, "j=1"⟩,
    ⟨16, .decision, "j<=n"⟩, ⟨17, .decision, "i!=j"⟩, ⟨18, .decision, "j<i"⟩,
    ⟨19, .process, "D=A(i,j)*newX(j)"⟩, ⟨20, .process, "D=A(i,j)*x(j)"⟩,
    ⟨21, .process, "newX(i)=newX(i)-D"⟩, ⟨22, .process, "j=j+1"⟩,
    ⟨23, .process, "newX(i)=newX(i)/A(i,i)"⟩, ⟨24, .process, "i=i+1"⟩,
    ⟨25, .process, "i=1"⟩, ⟨26, .process, "D=X(i)-newX(i)"⟩, ⟨27, .process, "norm=abs(D)"⟩,
    ⟨28, .process, "x(i)=newX(i)"⟩, ⟨29, .process, "i=i+1"⟩, ⟨30, .decision, "i<=n"⟩,
    ⟨31, .process, "D=X(i)-newX(i)"⟩, ⟨32, .process, "D=abs(D)"⟩,
    ⟨33, .process, "norm=norm+D"⟩, ⟨34, .decision, "norm<e"⟩, ⟨35, .process, "it=it+1"⟩,
    ⟨36, .decision, "it<=iterations"⟩, ⟨37, .outputData, "x[n]"⟩, ⟨38, .endBlock, "End"⟩
  ]
  edges := [
    ⟨1, 2, .normal⟩, ⟨2, 3, .normal⟩, ⟨3, 4, .normal⟩, ⟨4, 5, .normal⟩,
    ⟨5, 6, .normal⟩, ⟨6, 7, .normal⟩, ⟨7, 8, .normal⟩, ⟨8, 9, .normal⟩,
    ⟨9, 10, .passTrue⟩, ⟨9, 12, .passFalse⟩, ⟨10, 11, .normal⟩, ⟨11, 9, .normal⟩,
    ⟨12, 13, .normal⟩, ⟨13, 14, .passTrue⟩, ⟨13, 25, .passFalse⟩, ⟨14, 15, .normal⟩,
    ⟨15, 16, .normal⟩, ⟨16, 17, .passTrue⟩, ⟨16, 23, .passFalse⟩, ⟨17, 18, .passTrue⟩,
    ⟨17, 22, .passFalse⟩, ⟨18, 19, .passTrue⟩, ⟨18, 20, .passFalse⟩, ⟨19, 21, .normal⟩,
    ⟨20, 21, .normal⟩, ⟨21, 22, .normal⟩, ⟨22, 16, .normal⟩, ⟨23, 24, .normal⟩,
    ⟨24, 13, .normal⟩, ⟨25, 26, .normal⟩, ⟨26, 27, .normal⟩, ⟨27, 28, .normal⟩,
    ⟨28, 29, .normal⟩, ⟨29, 30, .normal⟩, ⟨30, 31, .passTrue⟩, ⟨30, 34, .passFalse⟩,
    ⟨31, 32, .normal⟩, ⟨32, 33, .normal⟩, ⟨33, 28, .normal⟩, ⟨34, 37, .passTrue⟩,
    ⟨34, 35, .passFalse⟩, ⟨35, 36, .passTrue⟩, ⟨36, 12, .passTrue⟩, ⟨36, 37, .passFalse⟩,
    ⟨37, 38, .normal⟩
  ]

/-- Vertex and connector counts of `fig1GaussSeidelFlowchart` (38 vertices and 45 edges). -/
@[simp] theorem fig1GaussSeidelFlowchart_counts :
    fig1GaussSeidelFlowchart.vertices.length = 38 ∧
      fig1GaussSeidelFlowchart.edges.length = 45 := by decide

/-- The JSON flowchart of the Gauss--Seidel method satisfies all structural validity conditions
of the $Q$-system. -/
theorem fig1GaussSeidelFlowchart_isValid : fig1GaussSeidelFlowchart.IsValid := by decide

/-- Branch exhaustion transition on a sequence of decision-block exit pairs `(blockId, exitVal)`:
deletes trailing `(id, false)` pairs until the last remaining pair is `(id, true)`, then flips it
to `(id, false)` (returning `none` when all pairs have exit `false`, signaling completion). -/
def nextBranchPrefix : List (ℕ × Bool) → Option (List (ℕ × Bool))
  | [] => none
  | (id, b) :: rest =>
      match nextBranchPrefix rest with
      | some rest' => some ((id, b) :: rest')
      | none => if b then some [(id, false)] else none

@[simp, grind =] theorem nextBranchPrefix_nil : nextBranchPrefix [] = none := rfl

/-- If the last pair in the branch collection has exit value `true` ($1$), `nextBranchPrefix`
changes that last value to `false` ($0$). -/
@[simp, grind =] theorem nextBranchPrefix_append_true (xs : List (ℕ × Bool)) (id : ℕ) :
    nextBranchPrefix (xs ++ [(id, true)]) = some (xs ++ [(id, false)]) := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rcases p with ⟨id0, b0⟩; simp [nextBranchPrefix, ih]

/-- A trailing pair with exit value `false` ($0$) is deleted by `nextBranchPrefix`. -/
@[simp, grind =] theorem nextBranchPrefix_append_false (xs : List (ℕ × Bool)) (id : ℕ) :
    nextBranchPrefix (xs ++ [(id, false)]) = nextBranchPrefix xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rcases p with ⟨id0, b0⟩; simp [nextBranchPrefix, ih]

/-- If `ys` consists entirely of pairs with exit value `false` ($0$), `nextBranchPrefix` deletes
`ys` and flips the preceding `(id, true)` pair to `(id, false)`. -/
theorem nextBranchPrefix_append_true_append_all_false
    (xs ys : List (ℕ × Bool)) (id : ℕ) (hys : ∀ p ∈ ys, p.2 = false) :
    nextBranchPrefix (xs ++ [(id, true)] ++ ys) = some (xs ++ [(id, false)]) := by
  induction ys using List.reverseRecOn with
  | nil => simp
  | append_singleton ys p ih =>
    rcases p with ⟨id1, b1⟩
    have hb1 : b1 = false := hys (id1, b1) (by simp); subst hb1
    rw [← List.append_assoc, nextBranchPrefix_append_false]
    exact ih (fun q hq ↦ hys q (List.mem_append_left _ hq))

/-- All pairs are deleted (`nextBranchPrefix xs = none`, completing flowchart branch exhaustion)
if and only if every pair in `xs` has exit value `false` ($0$). -/
theorem nextBranchPrefix_eq_none_iff (xs : List (ℕ × Bool)) :
    nextBranchPrefix xs = none ↔ ∀ p ∈ xs, p.2 = false := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rcases p with ⟨id, b⟩
    constructor
    · intro h q hq; simp only [nextBranchPrefix] at h
      rcases List.mem_cons.mp hq with rfl | hqxs
      · cases hRest : nextBranchPrefix xs with
        | some _ => rw [hRest] at h; simp at h
        | none => rw [hRest] at h; cases b <;> first | rfl | simp at h
      · cases hRest : nextBranchPrefix xs with
        | some _ => rw [hRest] at h; simp at h
        | none => exact ih.mp hRest q hqxs
    · intro hAll
      have hRest : nextBranchPrefix xs = none :=
        ih.mpr (fun q hq ↦ hAll q (List.mem_cons_of_mem _ hq))
      have hb : b = false := hAll (id, b) List.mem_cons_self
      subst hb; simp [nextBranchPrefix, hRest]

/-- Number of active `true` ($1$) decision exits remaining in a branch trace. -/
def branchTrueCount (xs : List (ℕ × Bool)) : ℕ := (xs.filter (·.2)).length

/-- Each step of `nextBranchPrefix` decreases `branchTrueCount` by $1$, guaranteeing termination
of the branch exhaustion procedure. -/
theorem branchTrueCount_nextBranchPrefix {xs xs' : List (ℕ × Bool)}
    (h : nextBranchPrefix xs = some xs') :
    branchTrueCount xs' + 1 = branchTrueCount xs := by
  induction xs generalizing xs' with
  | nil => simp at h
  | cons p xs ih =>
    rcases p with ⟨id, b⟩; simp only [nextBranchPrefix] at h
    cases hRest : nextBranchPrefix xs with
    | some rest' =>
      rw [hRest] at h; simp only [Option.some.injEq] at h; subst h
      have hIH := ih hRest; cases b <;> simp [branchTrueCount] at hIH ⊢ <;> omega
    | none =>
      rw [hRest] at h
      have hAllFalse : ∀ q ∈ xs, q.2 = false := (nextBranchPrefix_eq_none_iff xs).mp hRest
      have hFilterEmpty : xs.filter (·.2) = [] := by
        rw [List.filter_eq_nil_iff]; intro q hq; simp [hAllFalse q hq]
      cases b with
      | false => simp at h
      | true =>
        simp only [↓reduceIte, Option.some.injEq] at h; subst h
        simp [branchTrueCount, hFilterEmpty]

/-! ### Gauss--Seidel $2 \times 2$ One-Iteration $Q$-Determinant -/

/-- Input variables $A(1,1), A(1,2), A(2,1), A(2,2), B(1), B(2), X0(1), X0(2), e$ of the
one-iteration $2 \times 2$ Gauss--Seidel $Q$-determinant output file. -/
inductive GS2Var : Type
  | A11 | A12 | A21 | A22 | B1 | B2 | X01 | X02 | e
  deriving DecidableEq, Repr

/-- First Gauss--Seidel iterate expression for $X(1)$:
$w_1^1 = (B(1) - A(1, 2) \cdot X0(2)) / A(1, 1)$. -/
def gs2X1Expr : QExpr GS2Var :=
  .binary .div (.binary .sub (.var .B1) (.binary .mul (.var .A12) (.var .X02))) (.var .A11)

/-- First Gauss--Seidel iterate expression for $X(2)$:
$w_1^2 = (B(2) - A(2, 1) \cdot ((B(1) - A(1, 2) \cdot X0(2)) / A(1, 1))) / A(2, 2)$. -/
def gs2X2Expr : QExpr GS2Var :=
  .binary .div (.binary .sub (.var .B2) (.binary .mul (.var .A21) gs2X1Expr)) (.var .A22)

/-- One-iteration $\ell_1$-norm difference expression $|X0(1) - w_1^1| + |X0(2) - w_1^2|$. -/
def gs2NormExpr : QExpr GS2Var :=
  .binary .add
    (.unary .abs (.binary .sub (.var .X01) gs2X1Expr))
    (.unary .abs (.binary .sub (.var .X02) gs2X2Expr))

/-- Logical accuracy condition expression $u_1^1 = u_1^2$:
$(|X0(1) - w_1^1| + |X0(2) - w_1^2|) < e$. -/
def gs2CondExpr : QExpr GS2Var := .binary .lt gs2NormExpr (.var .e)

@[simp] theorem nestingLevel_gs2X1Expr : gs2X1Expr.nestingLevel = 3 := by decide
@[simp] theorem nestingLevel_gs2X2Expr : gs2X2Expr.nestingLevel = 6 := by decide
@[simp] theorem nestingLevel_gs2NormExpr : gs2NormExpr.nestingLevel = 9 := by decide
@[simp] theorem nestingLevel_gs2CondExpr : gs2CondExpr.nestingLevel = 10 := by decide

private theorem evalReal_sub_def {B : Type*} (σ : Interp B) (w v : QExpr B) :
    evalReal σ (.binary .sub w v) =
      match evalReal σ w, evalReal σ v with | some x, some y => some (x - y) | _, _ => none := rfl
private theorem evalReal_mul_def {B : Type*} (σ : Interp B) (w v : QExpr B) :
    evalReal σ (.binary .mul w v) =
      match evalReal σ w, evalReal σ v with | some x, some y => some (x * y) | _, _ => none := rfl
private theorem evalReal_add_def {B : Type*} (σ : Interp B) (w v : QExpr B) :
    evalReal σ (.binary .add w v) =
      match evalReal σ w, evalReal σ v with | some x, some y => some (x + y) | _, _ => none := rfl
private theorem evalReal_div_def {B : Type*} (σ : Interp B) (w v : QExpr B) :
    evalReal σ (.binary .div w v) =
      match evalReal σ w, evalReal σ v with
      | some x, some y => @ite _ (y = 0) (Classical.propDecidable _) none (some (x / y))
      | _, _ => none := rfl
private theorem evalBool_lt_def {B : Type*} (σ : Interp B) (w v : QExpr B) :
    evalBool σ (.binary .lt w v) =
      match evalReal σ w, evalReal σ v with
      | some x, some y => some (@decide (x < y) (Classical.propDecidable _))
      | _, _ => none := rfl

/-- Exact real evaluation of `gs2X1Expr` under any variable interpretation $\sigma$ with
$A(1, 1) \ne 0$. -/
theorem evalReal_gs2X1Expr (σ : Interp GS2Var) (hA11 : σ .A11 ≠ 0) :
    evalReal σ gs2X1Expr = some ((σ .B1 - σ .A12 * σ .X02) / σ .A11) := by
  simp [gs2X1Expr, evalReal_div_def, evalReal_sub_def, evalReal_mul_def, hA11]

/-- Exact real evaluation of `gs2X2Expr` under any variable interpretation $\sigma$ with
$A(1, 1) \ne 0$ and $A(2, 2) \ne 0$. -/
theorem evalReal_gs2X2Expr (σ : Interp GS2Var) (hA11 : σ .A11 ≠ 0) (hA22 : σ .A22 ≠ 0) :
    evalReal σ gs2X2Expr =
      some ((σ .B2 - σ .A21 * ((σ .B1 - σ .A12 * σ .X02) / σ .A11)) / σ .A22) := by
  simp [gs2X2Expr, evalReal_div_def, evalReal_sub_def, evalReal_mul_def,
    evalReal_gs2X1Expr σ hA11, hA22]

/-- Exact boolean evaluation of `gs2CondExpr` under any variable interpretation $\sigma$ with
$A(1, 1) \ne 0$ and $A(2, 2) \ne 0$. -/
theorem evalBool_gs2CondExpr (σ : Interp GS2Var) (hA11 : σ .A11 ≠ 0) (hA22 : σ .A22 ≠ 0) :
    evalBool σ gs2CondExpr =
      some (@decide
        (|σ .X01 - (σ .B1 - σ .A12 * σ .X02) / σ .A11| +
          |σ .X02 - (σ .B2 - σ .A21 * ((σ .B1 - σ .A12 * σ .X02) / σ .A11)) / σ .A22| < σ .e)
        (Classical.propDecidable _)) := by
  simp [gs2CondExpr, gs2NormExpr, evalBool_lt_def, evalReal_add_def,
    evalReal_sub_def, evalReal_gs2X1Expr σ hA11, evalReal_gs2X2Expr σ hA11 hA22]

/-- $Q$-determinant representation of the $\bar{L} = 1$ truncated $2 \times 2$ Gauss--Seidel
method (`AlgorithmPartition.pureCond 2`, matching Figure 2 and Subsection 4.2.1). -/
def gs2OneIterQDet : QDeterminantRep 0 2 GS2Var where
  part := AlgorithmPartition.pureCond 2
  uncondTerms := fun _ _ ↦ none
  condLength := fun _ _ ↦ 1
  condTerms := fun i j ↦
    (fun _ ↦ if j = 0 then some gs2CondExpr else none,
     fun _ ↦ if j = 0 then some (if i.val = 0 then gs2X1Expr else gs2X2Expr) else none)
  infTerms := fun _ _ ↦ (fun _ ↦ none, fun _ ↦ none)

@[simp] theorem finiteExprsUC_gs2OneIterQDet (Nbar : ParamTuple 0) :
    finiteExprsUC gs2OneIterQDet Nbar =
      [gs2CondExpr, gs2X1Expr, gs2CondExpr, gs2X2Expr] := rfl

/-- Realizability of the truncated one-iteration $2 \times 2$ Gauss--Seidel $Q$-determinant. -/
theorem isRealizable_gs2OneIterQDet : IsRealizable gs2OneIterQDet :=
  isRealizable_of_I_empty rfl

/-- For $\bar{L} = 1$, the $2 \times 2$ Gauss--Seidel $Q$-determinant has height
$D(\bar{L}) = 10$. -/
theorem algHeightBoundedL_gs2OneIterQDet : algHeightBoundedL gs2OneIterQDet 1 = 10 := by decide

/-- For $\bar{L} = 2$, the $2 \times 2$ Gauss--Seidel $Q$-determinant still has height $10$,
independent of $\bar{L}$ since $I = \emptyset$. -/
theorem algHeightBoundedL_gs2OneIterQDet_two : algHeightBoundedL gs2OneIterQDet 2 = 10 := by
  decide

/-- For every $\bar{L}$, `algHeightBoundedL gs2OneIterQDet Lbar = 10`. -/
theorem algHeightBoundedL_gs2OneIterQDet_eq (Lbar : ℕ) :
    algHeightBoundedL gs2OneIterQDet Lbar = 10 := by
  change algHeightBounded gs2OneIterQDet ParamTuple.empty Lbar = 10
  rw [algHeightBounded_of_I_empty gs2OneIterQDet ParamTuple.empty Lbar rfl]
  decide

/-- Algorithm height of `gs2OneIterQDet` equals $10$ independently of `stopIdx`. -/
theorem algHeight_gs2OneIterQDet (stopIdx : Fin 2 → ℕ) :
    algHeight gs2OneIterQDet ParamTuple.empty stopIdx = 10 := by
  rw [algHeight_of_I_empty gs2OneIterQDet ParamTuple.empty stopIdx rfl]
  decide

/-- For $\bar{L} = 1$, the list-sum bounded-iteration width of `gs2OneIterQDet` is $6$
(and does not double at $\bar{L} = 2$). -/
theorem algWidthBoundedL_gs2OneIterQDet : algWidthBoundedL gs2OneIterQDet 1 = 6 := by decide

/-- For $\bar{L} = 2$, the list-sum bounded-iteration width of `gs2OneIterQDet` remains $6$. -/
theorem algWidthBoundedL_gs2OneIterQDet_two : algWidthBoundedL gs2OneIterQDet 2 = 6 := by decide

/-- For every $\bar{L}$, `algWidthBoundedL gs2OneIterQDet Lbar = 6`. -/
theorem algWidthBoundedL_gs2OneIterQDet_eq (Lbar : ℕ) :
    algWidthBoundedL gs2OneIterQDet Lbar = 6 := by
  change algWidthBounded gs2OneIterQDet ParamTuple.empty Lbar = 6
  rw [algWidthBounded_of_I_empty gs2OneIterQDet ParamTuple.empty Lbar rfl]
  decide

/-- Unconditional list-sum width `algWidthUC gs2OneIterQDet ParamTuple.empty` equals $6$. -/
theorem algWidthUC_gs2OneIterQDet : algWidthUC gs2OneIterQDet ParamTuple.empty = 6 := by decide

/-- Operation-deduplicated unconditional width `algOpWidthUC gs2OneIterQDet ParamTuple.empty`
equals $2$ (achieved at nesting levels $4$ and $5$). -/
theorem algOpWidthUC_gs2OneIterQDet :
    algOpWidthUC gs2OneIterQDet ParamTuple.empty = 2 := by
  classical
  let e1 : QExpr GS2Var := .binary .mul (.var .A12) (.var .X02)
  let e2 : QExpr GS2Var := .binary .sub (.var .B1) e1
  let e4a : QExpr GS2Var := .binary .sub (.var .X01) gs2X1Expr
  let e4b : QExpr GS2Var := .binary .mul (.var .A21) gs2X1Expr
  let e5a : QExpr GS2Var := .unary .abs e4a
  let e5b : QExpr GS2Var := .binary .sub (.var .B2) e4b
  let e7 : QExpr GS2Var := .binary .sub (.var .X02) gs2X2Expr
  let e8 : QExpr GS2Var := .unary .abs e7
  have hH : maxNestingLevelOfExprs (finiteExprsUC gs2OneIterQDet ParamTuple.empty) = 10 := by
    decide
  change algOpWidthOfExprs (finiteExprsUC gs2OneIterQDet ParamTuple.empty)
    (maxNestingLevelOfExprs (finiteExprsUC gs2OneIterQDet ParamTuple.empty)) = 2
  rw [hH]
  refine le_antisymm ?_ ?_
  · rw [algOpWidthOfExprs_le_iff]
    intro r hr1 hr10
    have hcard1 : ∀ (a : QExpr GS2Var),
        (opFinsetAtLevel r (finiteExprsUC gs2OneIterQDet ParamTuple.empty) ⊆ {a}) →
        (opFinsetAtLevel r (finiteExprsUC gs2OneIterQDet ParamTuple.empty)).card ≤ 2 :=
      fun a hsub ↦ le_trans (Finset.card_le_card hsub) (by simp)
    have hcard2 : ∀ (a b : QExpr GS2Var),
        (opFinsetAtLevel r (finiteExprsUC gs2OneIterQDet ParamTuple.empty) ⊆ {a, b}) →
        (opFinsetAtLevel r (finiteExprsUC gs2OneIterQDet ParamTuple.empty)).card ≤ 2 :=
      fun a b hsub ↦ le_trans (Finset.card_le_card hsub) Finset.card_le_two
    have hmem : ∀ w ∈ finiteExprsUC gs2OneIterQDet ParamTuple.empty,
        w = gs2CondExpr ∨ w = gs2X1Expr ∨ w = gs2X2Expr := by
      intro w hw
      rw [finiteExprsUC_gs2OneIterQDet] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp
    rcases (by omega :
        r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine hcard1 e1 fun x hx ↦ ?_
      rcases mem_opFinsetAtLevel.mp hx with ⟨w, hw, hxw⟩
      rcases hmem w hw with rfl | rfl | rfl
      · have hs : opSubexprsAtLevel 1 gs2CondExpr = [e1, e1] := rfl
        rw [hs] at hxw; simpa using hxw
      · have hs : opSubexprsAtLevel 1 gs2X1Expr = [e1] := rfl
        rw [hs] at hxw; simpa using hxw
      · have hs : opSubexprsAtLevel 1 gs2X2Expr = [e1] := rfl
        rw [hs] at hxw; simpa using hxw
    · refine hcard1 e2 fun x hx ↦ ?_
      rcases mem_opFinsetAtLevel.mp hx with ⟨w, hw, hxw⟩
      rcases hmem w hw with rfl | rfl | rfl
      · have hs : opSubexprsAtLevel 2 gs2CondExpr = [e2, e2] := rfl
        rw [hs] at hxw; simpa using hxw
      · have hs : opSubexprsAtLevel 2 gs2X1Expr = [e2] := rfl
        rw [hs] at hxw; simpa using hxw
      · have hs : opSubexprsAtLevel 2 gs2X2Expr = [e2] := rfl
        rw [hs] at hxw; simpa using hxw
    · refine hcard1 gs2X1Expr fun x hx ↦ ?_
      rcases mem_opFinsetAtLevel.mp hx with ⟨w, hw, hxw⟩
      rcases hmem w hw with rfl | rfl | rfl
      · have hs : opSubexprsAtLevel 3 gs2CondExpr = [gs2X1Expr, gs2X1Expr] := rfl
        rw [hs] at hxw; simpa using hxw
      · have hs : opSubexprsAtLevel 3 gs2X1Expr = [gs2X1Expr] := rfl
        rw [hs] at hxw; simpa using hxw
      · have hs : opSubexprsAtLevel 3 gs2X2Expr = [gs2X1Expr] := rfl
        rw [hs] at hxw; simpa using hxw
    · refine hcard2 e4a e4b fun x hx ↦ ?_
      rcases mem_opFinsetAtLevel.mp hx with ⟨w, hw, hxw⟩
      rcases hmem w hw with rfl | rfl | rfl
      · have hs : opSubexprsAtLevel 4 gs2CondExpr = [e4a, e4b] := rfl
        rw [hs] at hxw; simpa using hxw
      · have hs : opSubexprsAtLevel 4 gs2X1Expr = [] := rfl
        rw [hs] at hxw; cases hxw
      · have hs : opSubexprsAtLevel 4 gs2X2Expr = [e4b] := rfl
        rw [hs] at hxw; simp_all
    · refine hcard2 e5a e5b fun x hx ↦ ?_
      rcases mem_opFinsetAtLevel.mp hx with ⟨w, hw, hxw⟩
      rcases hmem w hw with rfl | rfl | rfl
      · have hs : opSubexprsAtLevel 5 gs2CondExpr = [e5a, e5b] := rfl
        rw [hs] at hxw; simpa using hxw
      · have hs : opSubexprsAtLevel 5 gs2X1Expr = [] := rfl
        rw [hs] at hxw; cases hxw
      · have hs : opSubexprsAtLevel 5 gs2X2Expr = [e5b] := rfl
        rw [hs] at hxw; simp_all
    · refine hcard1 gs2X2Expr fun x hx ↦ ?_
      rcases mem_opFinsetAtLevel.mp hx with ⟨w, hw, hxw⟩
      rcases hmem w hw with rfl | rfl | rfl
      · have hs : opSubexprsAtLevel 6 gs2CondExpr = [gs2X2Expr] := rfl
        rw [hs] at hxw; simpa using hxw
      · have hs : opSubexprsAtLevel 6 gs2X1Expr = [] := rfl
        rw [hs] at hxw; cases hxw
      · have hs : opSubexprsAtLevel 6 gs2X2Expr = [gs2X2Expr] := rfl
        rw [hs] at hxw; simpa using hxw
    · refine hcard1 e7 fun x hx ↦ ?_
      rcases mem_opFinsetAtLevel.mp hx with ⟨w, hw, hxw⟩
      rcases hmem w hw with rfl | rfl | rfl
      · have hs : opSubexprsAtLevel 7 gs2CondExpr = [e7] := rfl
        rw [hs] at hxw; simpa using hxw
      · have hs : opSubexprsAtLevel 7 gs2X1Expr = [] := rfl
        rw [hs] at hxw; cases hxw
      · have hs : opSubexprsAtLevel 7 gs2X2Expr = [] := rfl
        rw [hs] at hxw; cases hxw
    · refine hcard1 e8 fun x hx ↦ ?_
      rcases mem_opFinsetAtLevel.mp hx with ⟨w, hw, hxw⟩
      rcases hmem w hw with rfl | rfl | rfl
      · have hs : opSubexprsAtLevel 8 gs2CondExpr = [e8] := rfl
        rw [hs] at hxw; simpa using hxw
      · have hs : opSubexprsAtLevel 8 gs2X1Expr = [] := rfl
        rw [hs] at hxw; cases hxw
      · have hs : opSubexprsAtLevel 8 gs2X2Expr = [] := rfl
        rw [hs] at hxw; cases hxw
    · refine hcard1 gs2NormExpr fun x hx ↦ ?_
      rcases mem_opFinsetAtLevel.mp hx with ⟨w, hw, hxw⟩
      rcases hmem w hw with rfl | rfl | rfl
      · have hs : opSubexprsAtLevel 9 gs2CondExpr = [gs2NormExpr] := rfl
        rw [hs] at hxw; simpa using hxw
      · have hs : opSubexprsAtLevel 9 gs2X1Expr = [] := rfl
        rw [hs] at hxw; cases hxw
      · have hs : opSubexprsAtLevel 9 gs2X2Expr = [] := rfl
        rw [hs] at hxw; cases hxw
    · refine hcard1 gs2CondExpr fun x hx ↦ ?_
      rcases mem_opFinsetAtLevel.mp hx with ⟨w, hw, hxw⟩
      rcases hmem w hw with rfl | rfl | rfl
      · have hs : opSubexprsAtLevel 10 gs2CondExpr = [gs2CondExpr] := rfl
        rw [hs] at hxw; simpa using hxw
      · have hs : opSubexprsAtLevel 10 gs2X1Expr = [] := rfl
        rw [hs] at hxw; cases hxw
      · have hs : opSubexprsAtLevel 10 gs2X2Expr = [] := rfl
        rw [hs] at hxw; cases hxw
  · have hne : e4a ≠ e4b := by intro h; dsimp [e4a, e4b] at h; cases h
    have hsub : ({e4a, e4b} : Finset (QExpr GS2Var)) ⊆
        opFinsetAtLevel 4 (finiteExprsUC gs2OneIterQDet ParamTuple.empty) := by
      intro x hx
      rw [mem_opFinsetAtLevel]
      refine ⟨gs2CondExpr, by rw [finiteExprsUC_gs2OneIterQDet]; simp, ?_⟩
      have hs : opSubexprsAtLevel 4 gs2CondExpr = [e4a, e4b] := rfl
      rw [hs]
      simpa using hx
    calc 2 = ({e4a, e4b} : Finset (QExpr GS2Var)).card := (Finset.card_pair hne).symm
      _ ≤ (opFinsetAtLevel 4 (finiteExprsUC gs2OneIterQDet ParamTuple.empty)).card :=
        Finset.card_le_card hsub
      _ ≤ algOpWidthOfExprs (finiteExprsUC gs2OneIterQDet ParamTuple.empty) 10 :=
        card_opFinsetAtLevel_le_algOpWidthOfExprs _ (by decide) (by decide)

/-- Full-$W(\bar{N})$ op-deduplicated width `algOpWidthWN gs2OneIterQDet` equals $2$ for every
`stopIdx`. -/
theorem algOpWidthWN_gs2OneIterQDet (stopIdx : Fin 2 → ℕ) :
    algOpWidthWN gs2OneIterQDet ParamTuple.empty stopIdx = 2 := by
  rw [algOpWidthWN_of_I_empty gs2OneIterQDet ParamTuple.empty stopIdx rfl]
  exact algOpWidthUC_gs2OneIterQDet

/-- Full-$W(\bar{N})$ op-deduplicated width `algOpWidthWN gs2OneIterQDet` is at most $6$. -/
theorem algOpWidthWN_gs2OneIterQDet_le (stopIdx : Fin 2 → ℕ) :
    algOpWidthWN gs2OneIterQDet ParamTuple.empty stopIdx ≤ 6 := by
  rw [algOpWidthWN_gs2OneIterQDet]; decide

/-- Syntactic real-expression well-typedness of `gs2X1Expr`. -/
theorem isRealExpr_gs2X1Expr : gs2X1Expr.IsRealExpr :=
  .div (.sub (.var _) (.mul (.var _) (.var _))) (.var _)
/-- Syntactic real-expression well-typedness of `gs2X2Expr`. -/
theorem isRealExpr_gs2X2Expr : gs2X2Expr.IsRealExpr :=
  .div (.sub (.var _) (.mul (.var _) isRealExpr_gs2X1Expr)) (.var _)
/-- Syntactic logical-expression well-typedness of `gs2CondExpr`. -/
theorem isBoolExpr_gs2CondExpr : gs2CondExpr.IsBoolExpr :=
  .lt (.add (.abs (.sub (.var _) isRealExpr_gs2X1Expr))
    (.abs (.sub (.var _) isRealExpr_gs2X2Expr))) (.var _)

/-- Syntactic well-typedness of the $2 \times 2$ Gauss--Seidel $Q$-determinant `gs2OneIterQDet`. -/
theorem isWellTyped_gs2OneIterQDet : gs2OneIterQDet.IsWellTyped where
  uncondReal i hi := by change i ∈ (∅ : Finset (Fin 2)) at hi; simp at hi
  condLogical i _ _ j hj u hu := by
    have hj0 : j = 0 := by change j < 1 at hj; omega
    subst hj0; change some gs2CondExpr = some u at hu; cases hu; exact isBoolExpr_gs2CondExpr
  condReal i _ _ j hj w hw := by
    have hj0 : j = 0 := by change j < 1 at hj; omega
    subst hj0
    change some (if i.val = 0 then gs2X1Expr else gs2X2Expr) = some w at hw
    cases hw; split_ifs <;> [exact isRealExpr_gs2X1Expr; exact isRealExpr_gs2X2Expr]
  infLogical i hi := by change i ∈ (∅ : Finset (Fin 2)) at hi; simp at hi
  infReal i hi := by change i ∈ (∅ : Finset (Fin 2)) at hi; simp at hi

/-- Real evaluation of `gs2OneIterQDet` when diagonal entries are nonzero and accuracy holds. -/
theorem evalReal_gs2OneIterQDet (σ : Interp GS2Var) (hA11 : σ .A11 ≠ 0) (hA22 : σ .A22 ≠ 0)
    (hCond : |σ .X01 - (σ .B1 - σ .A12 * σ .X02) / σ .A11| +
      |σ .X02 - (σ .B2 - σ .A21 * ((σ .B1 - σ .A12 * σ .X02) / σ .A11)) / σ .A22| < σ .e) :
    gs2OneIterQDet.evalReal ParamTuple.empty σ 0 =
        some ((σ .B1 - σ .A12 * σ .X02) / σ .A11) ∧
      gs2OneIterQDet.evalReal ParamTuple.empty σ 1 =
        some ((σ .B2 - σ .A21 * ((σ .B1 - σ .A12 * σ .X02) / σ .A11)) / σ .A22) := by
  have hu : UncondQTerm.evalBool (fun _ ↦ some gs2CondExpr) ParamTuple.empty σ = some true := by
    change evalBool σ gs2CondExpr = some true
    rw [evalBool_gs2CondExpr σ hA11 hA22, @decide_eq_true _ (Classical.propDecidable _) hCond]
  have hC : ∀ i : Fin 2, i ∈ gs2OneIterQDet.part.C := fun i ↦ by
    change i ∈ (AlgorithmPartition.pureCond 2).C; exact Finset.mem_univ i
  let j₀ : Fin (gs2OneIterQDet.condLength 0 ParamTuple.empty) := ⟨0, by decide⟩
  let j₁ : Fin (gs2OneIterQDet.condLength 1 ParamTuple.empty) := ⟨0, by decide⟩
  refine ⟨QDeterminantRep.evalReal_of_mem_C_of_unique _ _ _ (hC 0) j₀ hu
      (evalReal_gs2X1Expr σ hA11) (fun j hj ↦ by
        have hlt : j.val < 1 := j.isLt
        exact (hj (Fin.ext (by change j.val = 0; omega))).elim),
    QDeterminantRep.evalReal_of_mem_C_of_unique _ _ _ (hC 1) j₁ hu
      (evalReal_gs2X2Expr σ hA11 hA22) (fun j hj ↦ by
        have hlt : j.val < 1 := j.isLt
        exact (hj (Fin.ext (by change j.val = 0; omega))).elim)⟩

/-- When diagonal entries are nonzero and the accuracy criterion fails, the truncated
one-iteration Gauss--Seidel $Q$-determinant evaluates to `none`. -/
theorem evalReal_gs2OneIterQDet_of_not_cond (σ : Interp GS2Var)
    (hA11 : σ .A11 ≠ 0) (hA22 : σ .A22 ≠ 0)
    (hNot : ¬ (|σ .X01 - (σ .B1 - σ .A12 * σ .X02) / σ .A11| +
      |σ .X02 - (σ .B2 - σ .A21 * ((σ .B1 - σ .A12 * σ .X02) / σ .A11)) / σ .A22| < σ .e)) :
    gs2OneIterQDet.evalReal ParamTuple.empty σ 0 = none ∧
      gs2OneIterQDet.evalReal ParamTuple.empty σ 1 = none := by
  have hu : evalBool σ gs2CondExpr = some false := by
    rw [evalBool_gs2CondExpr σ hA11 hA22, @decide_eq_false _ (Classical.propDecidable _) hNot]
  have hC : ∀ i : Fin 2, i ∈ gs2OneIterQDet.part.C := fun i ↦ by
    change i ∈ (AlgorithmPartition.pureCond 2).C; exact Finset.mem_univ i
  have hfr : List.finRange 1 = [0] := rfl
  refine ⟨?_, ?_⟩
  · rw [QDeterminantRep.evalReal_of_mem_C _ _ _ (hC 0)]
    have hb : CondQTerm.evalBranch (gs2OneIterQDet.condTerms 0 0) ParamTuple.empty σ = none :=
      CondQTerm.evalBranch_of_false _ _ _ hu
    change (List.finRange 1).findSome?
      (fun j ↦ CondQTerm.evalBranch (gs2OneIterQDet.condTerms 0 j.val) ParamTuple.empty σ) = none
    rw [hfr]; simp [hb]
  · rw [QDeterminantRep.evalReal_of_mem_C _ _ _ (hC 1)]
    have hb : CondQTerm.evalBranch (gs2OneIterQDet.condTerms 1 0) ParamTuple.empty σ = none :=
      CondQTerm.evalBranch_of_false _ _ _ hu
    change (List.finRange 1).findSome?
      (fun j ↦ CondQTerm.evalBranch (gs2OneIterQDet.condTerms 1 j.val) ParamTuple.empty σ) = none
    rw [hfr]; simp [hb]

/-! ### Subsection 4.2.2: Level-Grouping Array of Lists Data Structure -/

/-- Levelwise concatenation of two arrays of operation lists, combining lists of operations that
belong to the same nesting level. -/
def joinLevelArrays {α : Type*} : List (List α) → List (List α) → List (List α)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x ++ y) :: joinLevelArrays xs ys

@[simp, grind =] theorem joinLevelArrays_nil_left {α : Type*} (ys : List (List α)) :
    joinLevelArrays [] ys = ys := rfl
@[simp, grind =] theorem joinLevelArrays_nil_right {α : Type*} (xs : List (List α)) :
    joinLevelArrays xs [] = xs := by cases xs <;> rfl
@[simp, grind =] theorem joinLevelArrays_cons_cons {α : Type*}
    (x y : List α) (xs ys : List (List α)) :
    joinLevelArrays (x :: xs) (y :: ys) = (x ++ y) :: joinLevelArrays xs ys := rfl

/-- The length of `joinLevelArrays xs ys` is the maximum of the lengths of `xs` and `ys`. -/
@[simp, grind =] theorem joinLevelArrays_length {α : Type*} (xs ys : List (List α)) :
    (joinLevelArrays xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons _ _ ih => cases ys <;> simp [ih, Nat.succ_max_succ]

/-- Size of the $k$-th list ($0$-indexed, corresponding to nesting level $r = k + 1$) in an array
of operation lists, or $0$ when $k$ exceeds the array length. -/
def levelListLength {α : Type*} : List (List α) → ℕ → ℕ
  | [], _ => 0
  | l :: _, 0 => l.length
  | _ :: ls, k + 1 => levelListLength ls k

@[simp, grind =] theorem levelListLength_nil {α : Type*} (k : ℕ) :
    levelListLength ([] : List (List α)) k = 0 := rfl
@[simp, grind =] theorem levelListLength_cons_zero {α : Type*} (l : List α) (ls : List (List α)) :
    levelListLength (l :: ls) 0 = l.length := rfl
@[simp, grind =] theorem levelListLength_cons_succ {α : Type*}
    (l : List α) (ls : List (List α)) (k : ℕ) :
    levelListLength (l :: ls) (k + 1) = levelListLength ls k := rfl

/-- Joining two level arrays adds the sizes of their operation lists at every level index $k$. -/
@[simp, grind =] theorem levelListLength_joinLevelArrays {α : Type*}
    (xs ys : List (List α)) (k : ℕ) :
    levelListLength (joinLevelArrays xs ys) k =
      levelListLength xs k + levelListLength ys k := by
  induction xs generalizing ys k with
  | nil => simp
  | cons _ _ ih => cases ys with | nil => simp | cons _ _ => cases k <;> simp [ih]

private theorem levelListLength_append_singleton {α : Type*}
    (arr : List (List α)) (l : List α) (k : ℕ) :
    levelListLength (arr ++ [l]) k =
      levelListLength arr k + (if k = arr.length then l.length else 0) := by
  induction arr generalizing k with
  | nil => cases k <;> simp
  | cons _ _ ih =>
    cases k with
    | zero => simp
    | succ k => simp only [List.cons_append, levelListLength_cons_succ, ih k,
        List.length_cons, Nat.succ_inj]

/-- Transforms an expression $w$ into its level-grouped array of operation lists:
1. For constants and variables, returns the empty array `[]`;
2. For a unary operation $f(w)$, appends `[[Sum.inl f]]` to the array of $w$;
3. For a binary operation $g(w, v)$, joins the arrays of $w$ and $v$ and appends
   `[[Sum.inr g]]`. -/
def exprLevelArray {B : Type*} : QExpr B → List (List (UnaryOp ⊕ BinaryOp))
  | .const _ | .boolConst _ | .var _ => []
  | .paren w => exprLevelArray w
  | .unary f w => exprLevelArray w ++ [[Sum.inl f]]
  | .binary g w v => joinLevelArrays (exprLevelArray w) (exprLevelArray v) ++ [[Sum.inr g]]

/-- The number of lists in `exprLevelArray w` equals the nesting level $T^w$ of $w$. -/
@[simp, grind =] theorem exprLevelArray_length {B : Type*} (w : QExpr B) :
    (exprLevelArray w).length = w.nestingLevel := by
  induction w with
  | const _ | boolConst _ | var _ => rfl
  | paren w ih => exact ih
  | unary f w ih => simp [exprLevelArray, ih]
  | binary g w v ihw ihv => simp [exprLevelArray, ihw, ihv]

/-- For every level index $k \in \mathbb{N}$ (corresponding to nesting level $r = k + 1$), the
size of the $k$-th list in `exprLevelArray w` equals the number of operations $O_{k+1}^w$ at
nesting level $k + 1$ in $w$. -/
theorem levelListLength_exprLevelArray {B : Type*} (w : QExpr B) (k : ℕ) :
    levelListLength (exprLevelArray w) k = w.opsAtLevel (k + 1) := by
  induction w with
  | const _ | boolConst _ | var _ => rfl
  | paren w ih => exact ih
  | unary f w ih =>
    simp only [exprLevelArray, levelListLength_append_singleton, ih, exprLevelArray_length,
      List.length_singleton, qExpr_nestingLevel_def, qExpr_opsAtLevel_def, opsAtLevel_unary,
      Nat.add_right_cancel_iff]
  | binary g w v ihw ihv =>
    simp only [exprLevelArray, levelListLength_append_singleton, levelListLength_joinLevelArrays,
      ihw, ihv, joinLevelArrays_length, exprLevelArray_length, List.length_singleton,
      qExpr_nestingLevel_def, qExpr_opsAtLevel_def, opsAtLevel_binary, Nat.add_right_cancel_iff]

/-- Joins the level-grouped arrays of all expressions in a $Q$-determinant expression list into a
single execution-plan array of operation lists. -/
def qDetLevelArray {B : Type*} : List (QExpr B) → List (List (UnaryOp ⊕ BinaryOp))
  | [] => []
  | w :: ws => joinLevelArrays (exprLevelArray w) (qDetLevelArray ws)

@[simp, grind =] theorem qDetLevelArray_nil {B : Type*} :
    qDetLevelArray ([] : List (QExpr B)) = [] := rfl
@[simp, grind =] theorem qDetLevelArray_cons {B : Type*} (w : QExpr B) (ws : List (QExpr B)) :
    qDetLevelArray (w :: ws) = joinLevelArrays (exprLevelArray w) (qDetLevelArray ws) := rfl

/-- The length of the combined $Q$-determinant level array `qDetLevelArray exprs` equals the
maximum nesting level `maxNestingLevelOfExprs exprs` (i.e., the algorithm height $D_{\mathcal{A}}$
when `exprs` is the $Q$-determinant expression set). -/
theorem qDetLevelArray_length {B : Type*} (exprs : List (QExpr B)) :
    (qDetLevelArray exprs).length = maxNestingLevelOfExprs exprs := by
  induction exprs with
  | nil => rfl
  | cons w ws ih =>
    rw [qDetLevelArray_cons, joinLevelArrays_length, exprLevelArray_length, ih,
      maxNestingLevelOfExprs_def, maxNestingLevelOfExprs_def]
    simp only [List.map_cons, List.foldl_cons]
    rw [foldl_max_init _ (max 0 w.nestingLevel)]; omega

/-- For every level index $k \in \mathbb{N}$ (nesting level $r = k + 1$), the size of the $k$-th
list in `qDetLevelArray exprs` equals the total operation count
`opsAtLevelSum (k + 1) exprs` $= \sum_{w \in \mathrm{exprs}} O_{k+1}^w$. -/
theorem levelListLength_qDetLevelArray {B : Type*} (exprs : List (QExpr B)) (k : ℕ) :
    levelListLength (qDetLevelArray exprs) k = opsAtLevelSum (k + 1) exprs := by
  induction exprs with
  | nil => rfl
  | cons w ws ih =>
    simp [qDetLevelArray_cons, levelListLength_exprLevelArray, ih, opsAtLevelSum_def]

/-- Maximum list size across an array of operation lists. -/
def maxLevelListLength {α : Type*} (arr : List (List α)) : ℕ :=
  (List.range arr.length).foldl (fun acc k ↦ max acc (levelListLength arr k)) 0

/-- For the level-grouped array of a $Q$-determinant expression set `exprs`, the array length is
the algorithm height $D_{\mathcal{A}}$ and the size of the largest list in the array is the
algorithm width $P_{\mathcal{A}}$. -/
theorem qDetLevelArray_height_and_width {B : Type*} (exprs : List (QExpr B)) :
    (qDetLevelArray exprs).length = maxNestingLevelOfExprs exprs ∧
      maxLevelListLength (qDetLevelArray exprs) =
        algWidthOfExprs exprs (maxNestingLevelOfExprs exprs) := by
  refine ⟨qDetLevelArray_length exprs, ?_⟩
  unfold maxLevelListLength
  rw [algWidthOfExprs_def, qDetLevelArray_length]; congr 1; funext acc k
  rw [levelListLength_qDetLevelArray, opsAtLevelSum_def]

end Papers.arxiv_2207_11915

end
