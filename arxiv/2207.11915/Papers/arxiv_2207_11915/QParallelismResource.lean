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
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2207_11915.QDeterminant
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Parallelism Resource ($D_{\mathcal{A}}$ and $P_{\mathcal{A}}$)

This module formalizes Subsection 2.6 of Valentina N. Aleeva and Rifkhat Zh. Aleev,
*"Parallelism Resource of Numerical Algorithms. Version 1"* (`arXiv:2207.11915v1`), under standard
Lean axioms: active expression sets $\widetilde{W}(\bar{N})$, algorithm height $D_{\mathcal{A}}$,
full-$W(\bar{N})$ operation-deduplicated width `algOpWidthWN` (Eqs. `(\ref{P})` and `(\ref{PN})`),
list/expression-deduplicated/active width variants, independence from `stopIdx` when
$I = \emptyset$, and genuine dependence of both height and `algOpWidthWN` on `stopIdx` when
$I \neq \emptyset$.

## Main declarations

* `Papers.«arxiv-2207.11915».activeInfExprs`,
  `Papers.«arxiv-2207.11915».activeExprsWtilde`,
  `Papers.«arxiv-2207.11915».maxNestingLevelOfExprs`,
  `Papers.«arxiv-2207.11915».algHeight`: active sets $\widetilde{W}(\bar{N})$ and height
  $D_{\mathcal{A}}$.
* `Papers.«arxiv-2207.11915».opsAtLevelSum`, `Papers.«arxiv-2207.11915».algWidthOfExprs`,
  `Papers.«arxiv-2207.11915».algWidthUC`, `Papers.«arxiv-2207.11915».algWidthActive`,
  `Papers.«arxiv-2207.11915».algWidthUCDedup`,
  `Papers.«arxiv-2207.11915».algWidthActiveDedup`,
  `Papers.«arxiv-2207.11915».algOpWidthUC`, `Papers.«arxiv-2207.11915».algOpWidthActive`,
  `Papers.«arxiv-2207.11915».algOpWidthWN`: algorithm width $P_{\mathcal{A}}$ over $W(\bar{N})$,
  $W$, and $\widetilde{W}(\bar{N})$.
* `Papers.«arxiv-2207.11915».algHeight_indep_of_stopIdx_of_I_empty`,
  `Papers.«arxiv-2207.11915».algOpWidthWN_indep_of_stopIdx_of_I_empty`,
  `Papers.«arxiv-2207.11915».remark5InterpDepRep`,
  `Papers.«arxiv-2207.11915».remark5_depend_on_stopIdx_when_I_nonempty`,
  `Papers.«arxiv-2207.11915».remark5_interp_selection`: Remark 5 independence and dependence laws.

## Source correspondence

* Section 2, Subsection 2.6 (`\label{ss:pr}`, `\label{D}`, `\label{P}`, `\label{DN}`,
  `\label{PN}`, `\label{rem:DP}`, lines 564–640 of
  `AleevaAleevV1.tex`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_11915

/-! ### Subsection 2.6: Parallelism Resource ($D_{\mathcal{A}}$ and $P_{\mathcal{A}}$) -/

/-- Active expressions $\{u_{j_i}^i(\bar{N}), w_{j_i}^i(\bar{N}) \mid i \in I\}$ at stopping
indices $j_i = \mathrm{stopIdx}(i)$. -/
@[expose] def activeInfExprs {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) : List (QExpr B) :=
  ((List.finRange m).filter (· ∈ A.part.I)).flatMap fun i ↦
    let j := stopIdx i
    ((A.infTerms i j).1 Nbar).toList ++ ((A.infTerms i j).2 Nbar).toList
/-- Finite active expression list $\widetilde{W}(\bar{N})$. -/
@[expose] def activeExprsWtilde {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) : List (QExpr B) :=
  finiteExprsUC A Nbar ++ activeInfExprs A Nbar stopIdx

@[simp] theorem activeInfExprs_of_I_empty {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) (hI : A.part.I = ∅) :
    activeInfExprs A Nbar stopIdx = [] := by simp [activeInfExprs, hI]
/-- When $I = \emptyset$, $\widetilde{W}(\bar{N})$ coincides with `finiteExprsUC A Nbar`. -/
@[simp] theorem activeExprsWtilde_of_I_empty {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) (hI : A.part.I = ∅) :
    activeExprsWtilde A Nbar stopIdx = finiteExprsUC A Nbar := by simp [activeExprsWtilde, hI]

/-- Maximum nesting level $\max_{w \in \mathrm{exprs}} T^w$ across a finite list of expressions. -/
@[expose] def maxNestingLevelOfExprs {B : Type*} (exprs : List (QExpr B)) : ℕ :=
  (exprs.map QExpr.nestingLevel).foldl max 0

@[simp] theorem maxNestingLevelOfExprs_nil {B : Type*} :
    maxNestingLevelOfExprs ([] : List (QExpr B)) = 0 := rfl

@[simp] theorem maxNestingLevelOfExprs_singleton {B : Type*} (w : QExpr B) :
    maxNestingLevelOfExprs [w] = nestingLevel w := Nat.zero_max _

private theorem foldl_max_le_iff (ns : List ℕ) (a M : ℕ) :
    ns.foldl max a ≤ M ↔ a ≤ M ∧ ∀ n ∈ ns, n ≤ M := by
  induction ns generalizing a with
  | nil => simp
  | cons n ns ih =>
      simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨⟨ha, hn⟩, hns⟩ ↦ ⟨ha, hn, hns⟩, fun ⟨ha, hn, hns⟩ ↦ ⟨⟨ha, hn⟩, hns⟩⟩

theorem nestingLevel_le_maxNestingLevelOfExprs {B : Type*} {exprs : List (QExpr B)} {w : QExpr B}
    (hw : w ∈ exprs) : nestingLevel w ≤ maxNestingLevelOfExprs exprs := by
  have h := (foldl_max_le_iff (exprs.map QExpr.nestingLevel) 0
    (maxNestingLevelOfExprs exprs)).mp le_rfl
  exact h.2 (nestingLevel w) (List.mem_map_of_mem hw)

theorem maxNestingLevelOfExprs_le_iff {B : Type*} (exprs : List (QExpr B)) (M : ℕ) :
    maxNestingLevelOfExprs exprs ≤ M ↔ ∀ w ∈ exprs, nestingLevel w ≤ M := by
  unfold maxNestingLevelOfExprs; rw [foldl_max_le_iff]; simp

/-- Algorithm height $D_{\mathcal{A}}(\bar{N})$. -/
@[expose] def algHeight {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) : ℕ :=
  if A.part.I = ∅ then maxNestingLevelOfExprs (finiteExprsUC A Nbar)
  else maxNestingLevelOfExprs (activeExprsWtilde A Nbar stopIdx)

/-- The algorithm height $D_{\mathcal{A}}(\bar{N})$ equals the maximum nesting level over
$\widetilde{W}(\bar{N})$. -/
theorem algHeight_eq_maxNestingLevel_activeExprsWtilde {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) :
    algHeight A Nbar stopIdx = maxNestingLevelOfExprs (activeExprsWtilde A Nbar stopIdx) := by
  unfold algHeight; split_ifs with hI
  · rw [activeExprsWtilde_of_I_empty A Nbar stopIdx hI]
  · rfl

@[simp] theorem algHeight_of_I_empty {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) (hI : A.part.I = ∅) :
    algHeight A Nbar stopIdx = maxNestingLevelOfExprs (finiteExprsUC A Nbar) := by
  simp [algHeight, hI]

/-- Total number of operations $\sum_{w \in \mathrm{exprs}} O_r^w$ at nesting level $r$. -/
@[expose] def opsAtLevelSum {B : Type*} (r : ℕ) (exprs : List (QExpr B)) : ℕ :=
  (exprs.map (QExpr.opsAtLevel r)).sum

@[simp] theorem opsAtLevelSum_nil {B : Type*} (r : ℕ) :
    opsAtLevelSum r ([] : List (QExpr B)) = 0 := rfl

@[simp] theorem opsAtLevelSum_singleton {B : Type*} (r : ℕ) (w : QExpr B) :
    opsAtLevelSum r [w] = opsAtLevel r w := by simp [opsAtLevelSum]

/-- Algorithm width $\max_{1 \le r \le D} \sum_{w \in \mathrm{exprs}} O_r^w$ up to height $D$. -/
@[expose] def algWidthOfExprs {B : Type*} (exprs : List (QExpr B)) (D : ℕ) : ℕ :=
  (List.range D).foldl
    (fun acc r ↦ max acc ((exprs.map (QExpr.opsAtLevel (r + 1))).sum)) 0

@[simp] theorem algWidthOfExprs_zero {B : Type*} (exprs : List (QExpr B)) :
    algWidthOfExprs exprs 0 = 0 := rfl

theorem algWidthOfExprs_le_iff {B : Type*} (exprs : List (QExpr B)) (D M : ℕ) :
    algWidthOfExprs exprs D ≤ M ↔
      ∀ r : ℕ, 1 ≤ r → r ≤ D → opsAtLevelSum r exprs ≤ M := by
  unfold algWidthOfExprs opsAtLevelSum
  have hfold : ∀ (xs : List ℕ) (f : ℕ → ℕ) (a : ℕ),
      xs.foldl (fun acc x ↦ max acc (f x)) a ≤ M ↔ a ≤ M ∧ ∀ x ∈ xs, f x ≤ M := by
    intro xs f a
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih =>
        simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
        exact ⟨fun ⟨⟨ha, hx⟩, hxs⟩ ↦ ⟨ha, hx, hxs⟩, fun ⟨ha, hx, hxs⟩ ↦ ⟨⟨ha, hx⟩, hxs⟩⟩
  rw [hfold]
  simp only [Nat.zero_le, true_and, List.mem_range]
  constructor
  · intro h r hr1 hrD
    have h0 := h (r - 1) (by omega)
    rwa [Nat.sub_add_cancel hr1] at h0
  · intro h r hr
    exact h (r + 1) (Nat.succ_pos r) (by omega)

theorem opsAtLevelSum_le_algWidthOfExprs {B : Type*} (exprs : List (QExpr B)) {D r : ℕ}
    (hr1 : 1 ≤ r) (hrD : r ≤ D) :
    opsAtLevelSum r exprs ≤ algWidthOfExprs exprs D :=
  (algWidthOfExprs_le_iff exprs D (algWidthOfExprs exprs D)).mp le_rfl r hr1 hrD

/-- Algorithm width $P_{\mathcal{A}}(\bar{N})$ for an algorithm with $I = \emptyset$. -/
@[expose] def algWidthUC {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) : ℕ :=
  algWidthOfExprs (finiteExprsUC A Nbar) (maxNestingLevelOfExprs (finiteExprsUC A Nbar))
/-- Algorithm width over the active output set $\widetilde{W}(\bar{N})$. -/
@[expose] def algWidthActive {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) : ℕ :=
  algWidthOfExprs (activeExprsWtilde A Nbar stopIdx) (algHeight A Nbar stopIdx)

/-! ### Expression-Deduplicated, Subexpression-Deduplicated, and Full-$W(\bar{N})$ Widths -/

/-- Deduplicated finite set of expressions corresponding to a list `exprs`. -/
@[expose] noncomputable def exprSetFinset {B : Type*} (exprs : List (QExpr B)) :
    Finset (QExpr B) :=
  @List.toFinset _ (Classical.decEq _) exprs

/-- Deduplicated finite expression set $W(\bar{N})$ for algorithms with $I = \emptyset$. -/
@[expose] noncomputable def finiteExprsUCDedup {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) : Finset (QExpr B) :=
  exprSetFinset (finiteExprsUC A Nbar)

/-- Deduplicated active expression set $\widetilde{W}(\bar{N})$ at stopping indices `stopIdx`. -/
@[expose] noncomputable def activeExprsWtildeDedup {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) :
    Finset (QExpr B) :=
  exprSetFinset (activeExprsWtilde A Nbar stopIdx)

/-- Deduplicated set of distinct operation subexpressions at nesting level `r` across `exprs`. -/
@[expose] noncomputable def opFinsetAtLevel {B : Type*} (r : ℕ) (exprs : List (QExpr B)) :
    Finset (QExpr B) :=
  @List.toFinset _ (Classical.decEq _) (exprs.flatMap (opSubexprsAtLevel r))

@[simp] theorem mem_exprSetFinset {B : Type*} {w : QExpr B} {exprs : List (QExpr B)} :
    w ∈ exprSetFinset exprs ↔ w ∈ exprs :=
  @List.mem_toFinset _ (Classical.decEq _) _ _

@[simp] theorem mem_finiteExprsUCDedup {k m : ℕ} {B : Type*}
    {A : QDeterminantRep k m B} {Nbar : ParamTuple k} {w : QExpr B} :
    w ∈ finiteExprsUCDedup A Nbar ↔ w ∈ finiteExprsUC A Nbar :=
  mem_exprSetFinset

@[simp] theorem mem_activeExprsWtildeDedup {k m : ℕ} {B : Type*}
    {A : QDeterminantRep k m B} {Nbar : ParamTuple k} {stopIdx : Fin m → ℕ} {w : QExpr B} :
    w ∈ activeExprsWtildeDedup A Nbar stopIdx ↔ w ∈ activeExprsWtilde A Nbar stopIdx :=
  mem_exprSetFinset

@[simp] theorem mem_opFinsetAtLevel {B : Type*} {e : QExpr B} {r : ℕ} {exprs : List (QExpr B)} :
    e ∈ opFinsetAtLevel r exprs ↔ ∃ w ∈ exprs, e ∈ opSubexprsAtLevel r w := by
  simp [opFinsetAtLevel, @List.mem_toFinset _ (Classical.decEq _), List.mem_flatMap]

@[simp] theorem activeExprsWtildeDedup_of_I_empty {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) (hI : A.part.I = ∅) :
    activeExprsWtildeDedup A Nbar stopIdx = finiteExprsUCDedup A Nbar := by
  simp [activeExprsWtildeDedup, finiteExprsUCDedup, hI]

/-- Total level-$r$ operations $\sum_{w \in W} O_r^w$ summed over the deduplicated expression set
`exprSetFinset exprs` (matching Eq. `(\ref{P})` / `(\ref{PN})` without duplicate expressions). -/
@[expose] noncomputable def opsAtLevelSumDedup {B : Type*} (r : ℕ) (exprs : List (QExpr B)) : ℕ :=
  (exprSetFinset exprs).sum (QExpr.opsAtLevel r)

@[simp] theorem opsAtLevelSumDedup_nil {B : Type*} (r : ℕ) :
    opsAtLevelSumDedup r ([] : List (QExpr B)) = 0 := by
  simp [opsAtLevelSumDedup, exprSetFinset]

@[simp] theorem opsAtLevelSumDedup_singleton {B : Type*} (r : ℕ) (w : QExpr B) :
    opsAtLevelSumDedup r [w] = opsAtLevel r w := by
  have heq : exprSetFinset [w] = ({w} : Finset (QExpr B)) := by
    ext x; simp
  simp [opsAtLevelSumDedup, heq]

/-- Deduplicated algorithm width $\max_{1 \le r \le D} \sum_{w \in W} O_r^w$ over the set of
expressions `exprSetFinset exprs` up to height `D`. -/
@[expose] noncomputable def algWidthOfExprsDedup {B : Type*} (exprs : List (QExpr B))
    (D : ℕ) : ℕ :=
  (List.range D).foldl (fun acc r ↦ max acc (opsAtLevelSumDedup (r + 1) exprs)) 0

/-- Deduplicated algorithm width $P_{\mathcal{A}}(\bar{N})$ over `finiteExprsUCDedup A Nbar`. -/
@[expose] noncomputable def algWidthUCDedup {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) : ℕ :=
  algWidthOfExprsDedup (finiteExprsUC A Nbar) (maxNestingLevelOfExprs (finiteExprsUC A Nbar))

/-- Deduplicated algorithm width over `activeExprsWtildeDedup`. -/
@[expose] noncomputable def algWidthActiveDedup {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) : ℕ :=
  algWidthOfExprsDedup (activeExprsWtilde A Nbar stopIdx) (algHeight A Nbar stopIdx)

/-- Subexpression-deduplicated width $\max_{1 \le r \le D} |\bigcup_{w} \mathrm{Ops}_r(w)|$
where identical subexpressions across $W$ are computed at most once. -/
@[expose] noncomputable def algOpWidthOfExprs {B : Type*} (exprs : List (QExpr B)) (D : ℕ) : ℕ :=
  (List.range D).foldl (fun acc r ↦ max acc (opFinsetAtLevel (r + 1) exprs).card) 0

/-- Subexpression-deduplicated algorithm width over `finiteExprsUC A Nbar`. -/
@[expose] noncomputable def algOpWidthUC {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) : ℕ :=
  algOpWidthOfExprs (finiteExprsUC A Nbar) (maxNestingLevelOfExprs (finiteExprsUC A Nbar))

/-- Subexpression-deduplicated algorithm width over `activeExprsWtilde A Nbar stopIdx`. -/
@[expose] noncomputable def algOpWidthActive {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) : ℕ :=
  algOpWidthOfExprs (activeExprsWtilde A Nbar stopIdx) (algHeight A Nbar stopIdx)

/-- Operation-deduplicated algorithm width $P_{\mathcal{A}}(\bar{N})$ over the full expression
set $W(\bar{N})$ (`opSetAtLevel A Nbar r`) up to height `algHeight A Nbar stopIdx` (Eqs.
`(\ref{P})`/`(\ref{PN})` under subexpression deduplication). -/
@[expose] noncomputable def algOpWidthWN {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) : ℕ :=
  (List.range (algHeight A Nbar stopIdx)).foldl
    (fun acc r ↦ max acc (opSetAtLevel A Nbar (r + 1)).ncard) 0

theorem algOpWidthWN_def {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) :
    algOpWidthWN A Nbar stopIdx =
      (List.range (algHeight A Nbar stopIdx)).foldl
        (fun acc r ↦ max acc (opSetAtLevel A Nbar (r + 1)).ncard) 0 := rfl

private theorem foldl_max_range_le_iff (f : ℕ → ℕ) (D M : ℕ) :
    (List.range D).foldl (fun acc r ↦ max acc (f (r + 1))) 0 ≤ M ↔
      ∀ r : ℕ, 1 ≤ r → r ≤ D → f r ≤ M := by
  have hfold : ∀ (xs : List ℕ) (a : ℕ),
      xs.foldl (fun acc x ↦ max acc (f (x + 1))) a ≤ M ↔
        a ≤ M ∧ ∀ x ∈ xs, f (x + 1) ≤ M := by
    intro xs a
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih =>
        simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
        exact ⟨fun ⟨⟨ha, hx⟩, hxs⟩ ↦ ⟨ha, hx, hxs⟩, fun ⟨ha, hx, hxs⟩ ↦ ⟨⟨ha, hx⟩, hxs⟩⟩
  rw [hfold]
  simp only [Nat.zero_le, true_and, List.mem_range]
  constructor
  · intro h r hr1 hrD
    have h0 := h (r - 1) (by omega)
    rwa [Nat.sub_add_cancel hr1] at h0
  · intro h r hr
    exact h (r + 1) (Nat.succ_pos r) (by omega)

private theorem foldl_max_range_mono {f g : ℕ → ℕ} (hfg : ∀ r, f r ≤ g r) (D : ℕ) :
    (List.range D).foldl (fun acc r ↦ max acc (f (r + 1))) 0 ≤
      (List.range D).foldl (fun acc r ↦ max acc (g (r + 1))) 0 := by
  rw [foldl_max_range_le_iff]
  intro r hr1 hrD
  exact le_trans (hfg r)
    ((foldl_max_range_le_iff g D _).mp le_rfl r hr1 hrD)

theorem algWidthOfExprsDedup_le_iff {B : Type*} (exprs : List (QExpr B)) (D M : ℕ) :
    algWidthOfExprsDedup exprs D ≤ M ↔
      ∀ r : ℕ, 1 ≤ r → r ≤ D → opsAtLevelSumDedup r exprs ≤ M :=
  foldl_max_range_le_iff (fun r ↦ opsAtLevelSumDedup r exprs) D M

theorem opsAtLevelSumDedup_le_algWidthOfExprsDedup {B : Type*} (exprs : List (QExpr B))
    {D r : ℕ} (hr1 : 1 ≤ r) (hrD : r ≤ D) :
    opsAtLevelSumDedup r exprs ≤ algWidthOfExprsDedup exprs D :=
  (algWidthOfExprsDedup_le_iff exprs D (algWidthOfExprsDedup exprs D)).mp le_rfl r hr1 hrD

theorem algOpWidthOfExprs_le_iff {B : Type*} (exprs : List (QExpr B)) (D M : ℕ) :
    algOpWidthOfExprs exprs D ≤ M ↔
      ∀ r : ℕ, 1 ≤ r → r ≤ D → (opFinsetAtLevel r exprs).card ≤ M :=
  foldl_max_range_le_iff (fun r ↦ (opFinsetAtLevel r exprs).card) D M

theorem card_opFinsetAtLevel_le_algOpWidthOfExprs {B : Type*} (exprs : List (QExpr B))
    {D r : ℕ} (hr1 : 1 ≤ r) (hrD : r ≤ D) :
    (opFinsetAtLevel r exprs).card ≤ algOpWidthOfExprs exprs D :=
  (algOpWidthOfExprs_le_iff exprs D (algOpWidthOfExprs exprs D)).mp le_rfl r hr1 hrD

theorem algOpWidthWN_le_iff {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) (M : ℕ) :
    algOpWidthWN A Nbar stopIdx ≤ M ↔
      ∀ r : ℕ, 1 ≤ r → r ≤ algHeight A Nbar stopIdx → (opSetAtLevel A Nbar r).ncard ≤ M :=
  foldl_max_range_le_iff (fun r ↦ (opSetAtLevel A Nbar r).ncard) (algHeight A Nbar stopIdx) M

theorem ncard_opSetAtLevel_le_algOpWidthWN {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ)
    {r : ℕ} (hr1 : 1 ≤ r) (hrD : r ≤ algHeight A Nbar stopIdx) :
    (opSetAtLevel A Nbar r).ncard ≤ algOpWidthWN A Nbar stopIdx :=
  (algOpWidthWN_le_iff A Nbar stopIdx _).mp le_rfl r hr1 hrD

theorem coe_opFinsetAtLevel_eq_opSetAtLevel_of_I_empty {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (r : ℕ) (hI : A.part.I = ∅) :
    (opFinsetAtLevel r (finiteExprsUC A Nbar) : Set (QExpr B)) = opSetAtLevel A Nbar r := by
  rw [opSetAtLevel_of_I_empty A Nbar r hI]
  ext e
  simp [mem_opFinsetAtLevel]

@[simp] theorem algOpWidthWN_of_I_empty {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) (hI : A.part.I = ∅) :
    algOpWidthWN A Nbar stopIdx = algOpWidthUC A Nbar := by
  unfold algOpWidthWN algOpWidthUC algOpWidthOfExprs
  rw [algHeight_of_I_empty A Nbar stopIdx hI]
  have hfn : ∀ r : ℕ, (opSetAtLevel A Nbar (r + 1)).ncard =
      (opFinsetAtLevel (r + 1) (finiteExprsUC A Nbar)).card := fun r ↦ by
    rw [← coe_opFinsetAtLevel_eq_opSetAtLevel_of_I_empty A Nbar (r + 1) hI, Set.ncard_coe_finset]
  simp_rw [hfn]

private theorem exprSetFinset_cons_of_mem {B : Type*} {w : QExpr B} {ws : List (QExpr B)}
    (hw : w ∈ ws) : exprSetFinset (w :: ws) = exprSetFinset ws := by
  ext x
  simp only [mem_exprSetFinset, List.mem_cons]
  exact ⟨fun hx ↦ hx.elim (fun h ↦ h ▸ hw) id, Or.inr⟩

private theorem opsAtLevelSumDedup_cons_of_not_mem {B : Type*} (r : ℕ)
    {w : QExpr B} {ws : List (QExpr B)} (hw : w ∉ ws) :
    opsAtLevelSumDedup r (w :: ws) = opsAtLevel r w + opsAtLevelSumDedup r ws := by
  classical
  have heq : exprSetFinset (w :: ws) = insert w (exprSetFinset ws) := by
    ext x; simp [Finset.mem_insert, List.mem_cons]
  have hnot : w ∉ exprSetFinset ws := by simpa using hw
  unfold opsAtLevelSumDedup
  rw [heq, Finset.sum_insert hnot]

/-- Distinct level-$r$ operations never exceed the deduplicated expression sum
`opsAtLevelSumDedup r exprs`. -/
theorem card_opFinsetAtLevel_le_opsAtLevelSumDedup {B : Type*} (r : ℕ)
    (exprs : List (QExpr B)) :
    (opFinsetAtLevel r exprs).card ≤ opsAtLevelSumDedup r exprs := by
  classical
  induction exprs with
  | nil => simp [opFinsetAtLevel]
  | cons w ws ih =>
      by_cases hw : w ∈ ws
      · have hop : opFinsetAtLevel r (w :: ws) = opFinsetAtLevel r ws := by
          ext e
          simp only [mem_opFinsetAtLevel, List.mem_cons]
          exact ⟨fun ⟨u, hu, he⟩ ↦ hu.elim (fun h ↦ ⟨w, hw, h ▸ he⟩) (fun h ↦ ⟨u, h, he⟩),
            fun ⟨u, hu, he⟩ ↦ ⟨u, Or.inr hu, he⟩⟩
        rw [hop, opsAtLevelSumDedup, exprSetFinset_cons_of_mem hw]
        exact ih
      · have hsub : opFinsetAtLevel r (w :: ws) ⊆
            (opSubexprsAtLevel r w).toFinset ∪ opFinsetAtLevel r ws := by
          intro e he
          simp only [mem_opFinsetAtLevel, List.mem_cons, Finset.mem_union,
            List.mem_toFinset] at he ⊢
          rcases he with ⟨u, rfl | hu, heu⟩
          · exact Or.inl heu
          · exact Or.inr ⟨u, hu, heu⟩
        calc
          (opFinsetAtLevel r (w :: ws)).card
              ≤ ((opSubexprsAtLevel r w).toFinset ∪ opFinsetAtLevel r ws).card :=
                Finset.card_le_card hsub
          _ ≤ (opSubexprsAtLevel r w).toFinset.card + (opFinsetAtLevel r ws).card :=
                Finset.card_union_le _ _
          _ ≤ (opSubexprsAtLevel r w).length + opsAtLevelSumDedup r ws :=
                Nat.add_le_add (List.toFinset_card_le _) ih
          _ = opsAtLevel r w + opsAtLevelSumDedup r ws := by rw [length_opSubexprsAtLevel]
          _ = opsAtLevelSumDedup r (w :: ws) := (opsAtLevelSumDedup_cons_of_not_mem r hw).symm

/-- Deduplicating expressions into a `Finset` never exceeds the list-based sum `opsAtLevelSum`. -/
theorem opsAtLevelSumDedup_le_opsAtLevelSum {B : Type*} (r : ℕ) (exprs : List (QExpr B)) :
    opsAtLevelSumDedup r exprs ≤ opsAtLevelSum r exprs := by
  induction exprs with
  | nil => simp
  | cons w ws ih =>
      simp only [opsAtLevelSum, List.map_cons, List.sum_cons] at ih ⊢
      by_cases hw : w ∈ ws
      · rw [opsAtLevelSumDedup, exprSetFinset_cons_of_mem hw]
        exact le_trans ih (Nat.le_add_left _ _)
      · rw [opsAtLevelSumDedup_cons_of_not_mem r hw]
        exact Nat.add_le_add_left ih _

/-- When `exprs` has no duplicates, `opsAtLevelSumDedup` coincides with `opsAtLevelSum`. -/
theorem opsAtLevelSumDedup_eq_opsAtLevelSum_of_nodup {B : Type*} (r : ℕ)
    {exprs : List (QExpr B)} (hnd : exprs.Nodup) :
    opsAtLevelSumDedup r exprs = opsAtLevelSum r exprs := by
  simpa [opsAtLevelSumDedup, opsAtLevelSum, exprSetFinset] using
    @List.sum_toFinset _ _ (Classical.decEq _) _ (QExpr.opsAtLevel r) exprs hnd

/-- A duplicate-free sublist `xs` of expressions in `exprs` lower-bounds `opsAtLevelSumDedup`. -/
theorem sum_opsAtLevel_le_opsAtLevelSumDedup_of_nodup {B : Type*}
    {xs exprs : List (QExpr B)} (hnd : xs.Nodup) (hsub : ∀ w ∈ xs, w ∈ exprs) (r : ℕ) :
    opsAtLevelSum r xs ≤ opsAtLevelSumDedup r exprs := by
  rw [← opsAtLevelSumDedup_eq_opsAtLevelSum_of_nodup r hnd]
  unfold opsAtLevelSumDedup
  exact Finset.sum_le_sum_of_subset (fun w hw ↦
    mem_exprSetFinset.mpr (hsub w (mem_exprSetFinset.mp hw)))

/-- A duplicate-free sublist `xs` of expressions in `exprs` lower-bounds `algWidthOfExprsDedup`. -/
theorem opsAtLevelSum_le_algWidthOfExprsDedup_of_nodup {B : Type*}
    {xs exprs : List (QExpr B)} (hnd : xs.Nodup) (hsub : ∀ w ∈ xs, w ∈ exprs)
    {D r : ℕ} (hr1 : 1 ≤ r) (hrD : r ≤ D) :
    opsAtLevelSum r xs ≤ algWidthOfExprsDedup exprs D :=
  le_trans (sum_opsAtLevel_le_opsAtLevelSumDedup_of_nodup hnd hsub r)
    (opsAtLevelSumDedup_le_algWidthOfExprsDedup exprs hr1 hrD)

/-- When `xs` is a sublist of `exprs` whose level-$r$ operation subexpressions are pairwise
distinct, `opsAtLevelSum r xs ≤ (opFinsetAtLevel r exprs).card`. -/
theorem opsAtLevelSum_le_card_opFinsetAtLevel_of_nodup {B : Type*} (r : ℕ)
    {xs exprs : List (QExpr B)} (hnd : (xs.flatMap (opSubexprsAtLevel r)).Nodup)
    (hsub : ∀ w ∈ xs, w ∈ exprs) :
    opsAtLevelSum r xs ≤ (opFinsetAtLevel r exprs).card := by
  classical
  have hcard : (xs.flatMap (opSubexprsAtLevel r)).toFinset.card =
      (xs.flatMap (opSubexprsAtLevel r)).length := List.toFinset_card_of_nodup hnd
  have hlen : (xs.flatMap (opSubexprsAtLevel r)).length = opsAtLevelSum r xs := by
    rw [List.length_flatMap, opsAtLevelSum]
    congr 1
    exact List.map_congr_left (fun w _ ↦ length_opSubexprsAtLevel r w)
  have hfinSub : (xs.flatMap (opSubexprsAtLevel r)).toFinset ⊆ opFinsetAtLevel r exprs := by
    intro e he
    simp only [List.mem_toFinset, List.mem_flatMap] at he
    rcases he with ⟨w, hw, hew⟩
    exact mem_opFinsetAtLevel.mpr ⟨w, hsub w hw, hew⟩
  rw [← hlen, ← hcard]
  exact Finset.card_le_card hfinSub

/-- When `xs` is a sublist of `exprs` whose level-$r$ operation subexpressions are pairwise
distinct and `1 ≤ r ≤ D`, `opsAtLevelSum r xs ≤ algOpWidthOfExprs exprs D`. -/
theorem opsAtLevelSum_le_algOpWidthOfExprs_of_nodup {B : Type*} {r : ℕ}
    {xs exprs : List (QExpr B)} (hnd : (xs.flatMap (opSubexprsAtLevel r)).Nodup)
    (hsub : ∀ w ∈ xs, w ∈ exprs) {D : ℕ} (hr1 : 1 ≤ r) (hrD : r ≤ D) :
    opsAtLevelSum r xs ≤ algOpWidthOfExprs exprs D :=
  le_trans (opsAtLevelSum_le_card_opFinsetAtLevel_of_nodup r hnd hsub)
    (card_opFinsetAtLevel_le_algOpWidthOfExprs exprs hr1 hrD)

/-- `algOpWidthOfExprs ≤ algWidthOfExprsDedup`. -/
theorem algOpWidthOfExprs_le_algWidthOfExprsDedup {B : Type*}
    (exprs : List (QExpr B)) (D : ℕ) :
    algOpWidthOfExprs exprs D ≤ algWidthOfExprsDedup exprs D :=
  foldl_max_range_mono (fun r ↦ card_opFinsetAtLevel_le_opsAtLevelSumDedup r exprs) D

/-- `algWidthOfExprsDedup ≤ algWidthOfExprs`. -/
theorem algWidthOfExprsDedup_le_algWidthOfExprs {B : Type*}
    (exprs : List (QExpr B)) (D : ℕ) :
    algWidthOfExprsDedup exprs D ≤ algWidthOfExprs exprs D :=
  foldl_max_range_mono (fun r ↦ opsAtLevelSumDedup_le_opsAtLevelSum r exprs) D

/-- `algOpWidthUC ≤ algWidthUCDedup`. -/
theorem algOpWidthUC_le_algWidthUCDedup {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) :
    algOpWidthUC A Nbar ≤ algWidthUCDedup A Nbar :=
  algOpWidthOfExprs_le_algWidthOfExprsDedup _ _

/-- `algWidthUCDedup ≤ algWidthUC`. -/
theorem algWidthUCDedup_le_algWidthUC {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) :
    algWidthUCDedup A Nbar ≤ algWidthUC A Nbar :=
  algWidthOfExprsDedup_le_algWidthOfExprs _ _

/-- `algOpWidthActive ≤ algWidthActiveDedup`. -/
theorem algOpWidthActive_le_algWidthActiveDedup {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) :
    algOpWidthActive A Nbar stopIdx ≤ algWidthActiveDedup A Nbar stopIdx :=
  algOpWidthOfExprs_le_algWidthOfExprsDedup _ _

/-- `algWidthActiveDedup ≤ algWidthActive`. -/
theorem algWidthActiveDedup_le_algWidthActive {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) :
    algWidthActiveDedup A Nbar stopIdx ≤ algWidthActive A Nbar stopIdx :=
  algWidthOfExprsDedup_le_algWidthOfExprs _ _

private theorem opSubexprsAtLevel_zero {B : Type*} (w : QExpr B) :
    opSubexprsAtLevel 0 w = [] := by
  rw [← List.length_eq_zero_iff, length_opSubexprsAtLevel, opsAtLevel_zero]

/-- Whenever `A` is realizable at `Nbar`, the active op-deduplicated width is bounded above by the
full-$W(\bar{N})$ width `algOpWidthWN A Nbar stopIdx`. -/
theorem algOpWidthActive_le_algOpWidthWN {k m : ℕ} {B : Type*}
    {A : QDeterminantRep k m B} {Nbar : ParamTuple k}
    (hReal : IsRealizableFor A Nbar) (stopIdx : Fin m → ℕ) :
    algOpWidthActive A Nbar stopIdx ≤ algOpWidthWN A Nbar stopIdx := by
  unfold algOpWidthActive algOpWidthOfExprs algOpWidthWN
  refine foldl_max_range_mono
    (f := fun r ↦ (opFinsetAtLevel r (activeExprsWtilde A Nbar stopIdx)).card)
    (g := fun r ↦ (opSetAtLevel A Nbar r).ncard) (fun r ↦ ?_) (algHeight A Nbar stopIdx)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hflat : (activeExprsWtilde A Nbar stopIdx).flatMap (opSubexprsAtLevel 0) = [] := by
      simp [List.flatMap_eq_nil_iff, opSubexprsAtLevel_zero]
    have hcard : (opFinsetAtLevel 0 (activeExprsWtilde A Nbar stopIdx)).card = 0 := by
      rw [opFinsetAtLevel, hflat]; rfl
    rw [hcard]; exact Nat.zero_le _
  · have hSub : (opFinsetAtLevel r (activeExprsWtilde A Nbar stopIdx) : Set (QExpr B)) ⊆
        opSetAtLevel A Nbar r := by
      intro e he
      rw [Finset.mem_coe, mem_opFinsetAtLevel] at he
      rcases he with ⟨w, hw, hew⟩
      have hwWN : w ∈ exprSetWN A Nbar := by
        unfold activeExprsWtilde at hw
        rcases List.mem_append.mp hw with hUC | hInf
        · exact Or.inl hUC
        · simp only [activeInfExprs, List.mem_flatMap, List.mem_filter,
            decide_eq_true_eq] at hInf
          rcases hInf with ⟨i, ⟨_, hiI⟩, hwbranch⟩
          refine Or.inr ⟨i, hiI, stopIdx i, ?_⟩
          rcases List.mem_append.mp hwbranch with h1 | h2
          · exact Or.inl (Option.mem_toList.mp h1)
          · exact Or.inr (Option.mem_toList.mp h2)
      exact ⟨w, hwWN, hew⟩
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hSub (hReal r hr)

/-! ### Dependence and Independence Properties of $D_{\mathcal{A}}$ and $P_{\mathcal{A}}$ -/

/-- When $I = \emptyset$, $D_{\mathcal{A}}(\bar{N})$ is independent of `stopIdx`. -/
theorem algHeight_indep_of_stopIdx_of_I_empty {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k)
    (stopIdx₁ stopIdx₂ : Fin m → ℕ) (hI : A.part.I = ∅) :
    algHeight A Nbar stopIdx₁ = algHeight A Nbar stopIdx₂ := by simp [hI]
/-- When $I = \emptyset$, the active algorithm width coincides with `algWidthUC A Nbar`. -/
@[simp] theorem algWidthActive_of_I_empty {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) (hI : A.part.I = ∅) :
    algWidthActive A Nbar stopIdx = algWidthUC A Nbar := by simp [algWidthActive, algWidthUC, hI]
/-- When $I = \emptyset$, the deduplicated active width coincides with `algWidthUCDedup A Nbar`. -/
@[simp] theorem algWidthActiveDedup_of_I_empty {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) (hI : A.part.I = ∅) :
    algWidthActiveDedup A Nbar stopIdx = algWidthUCDedup A Nbar := by
  simp [algWidthActiveDedup, algWidthUCDedup, hI]
/-- When $I = \emptyset$, the operation-deduplicated active width coincides with
`algOpWidthUC A Nbar`. -/
@[simp] theorem algOpWidthActive_of_I_empty {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (stopIdx : Fin m → ℕ) (hI : A.part.I = ∅) :
    algOpWidthActive A Nbar stopIdx = algOpWidthUC A Nbar := by
  simp [algOpWidthActive, algOpWidthUC, hI]
/-- When $I = \emptyset$, the active algorithm width is independent of `stopIdx`. -/
theorem algWidthActive_indep_of_stopIdx_of_I_empty {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k)
    (stopIdx₁ stopIdx₂ : Fin m → ℕ) (hI : A.part.I = ∅) :
    algWidthActive A Nbar stopIdx₁ = algWidthActive A Nbar stopIdx₂ := by simp [hI]
/-- When $I = \emptyset$, the full-$W(\bar{N})$ width `algOpWidthWN` is independent of
`stopIdx`. -/
theorem algOpWidthWN_indep_of_stopIdx_of_I_empty {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k)
    (stopIdx₁ stopIdx₂ : Fin m → ℕ) (hI : A.part.I = ∅) :
    algOpWidthWN A Nbar stopIdx₁ = algOpWidthWN A Nbar stopIdx₂ := by simp [hI]

private def remark5U0 : QExpr Unit := .binary .gt (.var ()) (.const 0)
private def remark5W0 : QExpr Unit := .var ()
private def remark5U1 : QExpr Unit := .binary .le (.var ()) (.const 0)
private def remark5A1 : QExpr Unit := .binary .add (.var ()) (.var ())
private def remark5S1 : QExpr Unit := .unary .abs remark5A1
private def remark5S2 : QExpr Unit := .unary .neg remark5A1
private def remark5S3 : QExpr Unit := .binary .mul remark5A1 (.const 2)
private def remark5S4 : QExpr Unit := .binary .add remark5A1 (.const 1)
private def remark5B1 : QExpr Unit := .binary .add remark5S1 remark5S2
private def remark5B2 : QExpr Unit := .binary .add remark5S3 remark5S4
private def remark5W1 : QExpr Unit := .binary .add remark5B1 remark5B2

/-- Concrete well-typed, realizable conditional-infinite $Q$-determinant ($I = \{0\} \ne \emptyset$)
demonstrating that when $I \ne \emptyset$, the selected active branch index depends on the
interpretation $\sigma$, and both $D_{\mathcal{A}}$ and full-$W(\bar{N})$ width
`algOpWidthWN` (as well as active widths) genuinely depend on `stopIdx`. -/
def remark5InterpDepRep : QDeterminantRep 0 1 Unit :=
  ⟨AlgorithmPartition.pureInf 1, fun _ _ ↦ none, fun _ _ ↦ 0,
   fun _ _ ↦ (fun _ ↦ none, fun _ ↦ none),
   fun _ j ↦ (fun _ ↦ if j = 0 then some remark5U0 else some remark5U1,
     fun _ ↦ if j = 0 then some remark5W0 else some remark5W1)⟩

theorem remark5InterpDepRep_isWellTyped : remark5InterpDepRep.IsWellTyped where
  uncondReal i hi := by
    have h := (AlgorithmPartition.pureInf 1).disjoint_UI
    rw [AlgorithmPartition.pureInf_I] at h
    exact (Finset.disjoint_right.mp h (Finset.mem_univ i) hi).elim
  condLogical i hi := by
    have h := (AlgorithmPartition.pureInf 1).disjoint_CI
    rw [AlgorithmPartition.pureInf_I] at h
    exact (Finset.disjoint_right.mp h (Finset.mem_univ i) hi).elim
  condReal i hi := by
    have h := (AlgorithmPartition.pureInf 1).disjoint_CI
    rw [AlgorithmPartition.pureInf_I] at h
    exact (Finset.disjoint_right.mp h (Finset.mem_univ i) hi).elim
  infLogical _ _ j _ u hu := by
    change (if j = 0 then some remark5U0 else some remark5U1) = some u at hu
    split_ifs at hu <;> cases hu
    · exact .gt (.var ()) (.const 0)
    · exact .le (.var ()) (.const 0)
  infReal _ _ j _ w hw := by
    change (if j = 0 then some remark5W0 else some remark5W1) = some w at hw
    split_ifs at hw <;> cases hw
    · exact .var ()
    · exact .add (.add (.abs (.add (.var ()) (.var ()))) (.neg (.add (.var ()) (.var ()))))
        (.add (.mul (.add (.var ()) (.var ())) (.const 2))
          (.add (.add (.var ()) (.var ())) (.const 1)))

theorem remark5InterpDepRep_isRealizable : IsRealizable remark5InterpDepRep := by
  refine isRealizable_of_cond2 ⟨0, Finset.mem_univ 0⟩ (fun r _ ↦ ?_)
  let allOps : List (QExpr Unit) :=
    opSubexprsAtLevel r remark5U0 ++ opSubexprsAtLevel r remark5W0 ++
      opSubexprsAtLevel r remark5U1 ++ opSubexprsAtLevel r remark5W1
  refine allOps.finite_toSet.subset ?_
  rintro e ⟨_, _, j, w, hbranch, he⟩
  change (if j = 0 then some remark5U0 else some remark5U1) = some w ∨
    (if j = 0 then some remark5W0 else some remark5W1) = some w at hbranch
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte, Option.some.injEq] at hbranch
    rcases hbranch with rfl | rfl
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he))
  · simp only [hj, ↓reduceIte, Option.some.injEq] at hbranch
    rcases hbranch with rfl | rfl
    · exact List.mem_append_left _ (List.mem_append_right _ he)
    · exact List.mem_append_right _ he

private theorem remark5_activeExprs_zero :
    activeExprsWtilde remark5InterpDepRep ParamTuple.empty (fun _ ↦ 0) =
      [remark5U0, remark5W0] := by
  change ([] ++ []) ++ (([0] : List (Fin 1)).filter (· ∈ Finset.univ)).flatMap
    (fun _ ↦ [remark5U0, remark5W0]) = _
  simp

private theorem remark5_activeExprs_one :
    activeExprsWtilde remark5InterpDepRep ParamTuple.empty (fun _ ↦ 1) =
      [remark5U1, remark5W1] := by
  change ([] ++ []) ++ (([0] : List (Fin 1)).filter (· ∈ Finset.univ)).flatMap
    (fun _ ↦ [remark5U1, remark5W1]) = _
  simp

private theorem card_remark5_S_finset [DecidableEq (QExpr Unit)] :
    ({remark5S1, remark5S2, remark5S3, remark5S4} : Finset (QExpr Unit)).card = 4 := by
  have h12 : remark5S1 ≠ remark5S2 := fun h ↦ by unfold remark5S1 remark5S2 at h; cases h
  have h13 : remark5S1 ≠ remark5S3 := fun h ↦ by unfold remark5S1 remark5S3 at h; cases h
  have h14 : remark5S1 ≠ remark5S4 := fun h ↦ by unfold remark5S1 remark5S4 at h; cases h
  have h23 : remark5S2 ≠ remark5S3 := fun h ↦ by unfold remark5S2 remark5S3 at h; cases h
  have h24 : remark5S2 ≠ remark5S4 := fun h ↦ by unfold remark5S2 remark5S4 at h; cases h
  have h34 : remark5S3 ≠ remark5S4 := fun h ↦ by unfold remark5S3 remark5S4 at h; cases h
  rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]

theorem remark5_depend_on_stopIdx_when_I_nonempty :
    algHeight remark5InterpDepRep ParamTuple.empty (fun _ ↦ 0) = 1 ∧
      algHeight remark5InterpDepRep ParamTuple.empty (fun _ ↦ 1) = 4 ∧
      algWidthActive remark5InterpDepRep ParamTuple.empty (fun _ ↦ 0) = 1 ∧
      algWidthActive remark5InterpDepRep ParamTuple.empty (fun _ ↦ 1) = 5 := by
  have ht0 : algHeight remark5InterpDepRep ParamTuple.empty (fun _ ↦ 0) = 1 := by
    rw [algHeight_eq_maxNestingLevel_activeExprsWtilde, remark5_activeExprs_zero]; decide
  have ht1 : algHeight remark5InterpDepRep ParamTuple.empty (fun _ ↦ 1) = 4 := by
    rw [algHeight_eq_maxNestingLevel_activeExprsWtilde, remark5_activeExprs_one]; decide
  have hw0 : algWidthActive remark5InterpDepRep ParamTuple.empty (fun _ ↦ 0) = 1 := by
    unfold algWidthActive; rw [ht0, remark5_activeExprs_zero]; decide
  have hw1 : algWidthActive remark5InterpDepRep ParamTuple.empty (fun _ ↦ 1) = 5 := by
    unfold algWidthActive; rw [ht1, remark5_activeExprs_one]; decide
  exact ⟨ht0, ht1, hw0, hw1⟩

private theorem remark5_opSetAtLevel_eq (r : ℕ) :
    opSetAtLevel remark5InterpDepRep ParamTuple.empty r =
      {e | e ∈ opSubexprsAtLevel r remark5U0 ∨ e ∈ opSubexprsAtLevel r remark5W0 ∨
        e ∈ opSubexprsAtLevel r remark5U1 ∨ e ∈ opSubexprsAtLevel r remark5W1} := by
  ext e
  change (∃ w ∈ exprSetWN remark5InterpDepRep ParamTuple.empty, e ∈ opSubexprsAtLevel r w) ↔ _
  have hwn : ∀ w, w ∈ exprSetWN remark5InterpDepRep ParamTuple.empty ↔
      ∃ i ∈ remark5InterpDepRep.part.I, ∃ j : ℕ,
        (remark5InterpDepRep.infTerms i j).1 ParamTuple.empty = some w ∨
          (remark5InterpDepRep.infTerms i j).2 ParamTuple.empty = some w := fun w ↦ by
    change (w ∈ finiteExprsUC remark5InterpDepRep ParamTuple.empty ∨ _) ↔ _
    have hUC : finiteExprsUC remark5InterpDepRep ParamTuple.empty = [] := rfl
    rw [hUC]; simp
  constructor
  · rintro ⟨w, hw, he⟩
    rw [hwn] at hw
    rcases hw with ⟨_, _, j, hbr⟩
    change (if j = 0 then some remark5U0 else some remark5U1) = some w ∨
      (if j = 0 then some remark5W0 else some remark5W1) = some w at hbr
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte, Option.some.injEq] at hbr
      rcases hbr with rfl | rfl
      · exact Or.inl he
      · exact Or.inr (Or.inl he)
    · simp only [hj, ↓reduceIte, Option.some.injEq] at hbr
      rcases hbr with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl he))
      · exact Or.inr (Or.inr (Or.inr he))
  · rintro (he | he | he | he)
    · exact ⟨remark5U0, (hwn _).mpr ⟨0, Finset.mem_univ 0, 0, Or.inl rfl⟩, he⟩
    · exact ⟨remark5W0, (hwn _).mpr ⟨0, Finset.mem_univ 0, 0, Or.inr rfl⟩, he⟩
    · exact ⟨remark5U1, (hwn _).mpr ⟨0, Finset.mem_univ 0, 1, Or.inl rfl⟩, he⟩
    · exact ⟨remark5W1, (hwn _).mpr ⟨0, Finset.mem_univ 0, 1, Or.inr rfl⟩, he⟩

theorem remark5_interp_selection :
    remark5InterpDepRep.evalReal ParamTuple.empty (fun _ ↦ 1) 0 = some 1 ∧
      remark5InterpDepRep.evalReal ParamTuple.empty (fun _ ↦ -2) 0 = some (-3) ∧
      algOpWidthWN remark5InterpDepRep ParamTuple.empty (fun _ ↦ 0) = 3 ∧
      algOpWidthWN remark5InterpDepRep ParamTuple.empty (fun _ ↦ 1) = 4 ∧
      algWidthActiveDedup remark5InterpDepRep ParamTuple.empty (fun _ ↦ 0) = 1 ∧
      algWidthActiveDedup remark5InterpDepRep ParamTuple.empty (fun _ ↦ 1) = 5 ∧
      algOpWidthActive remark5InterpDepRep ParamTuple.empty (fun _ ↦ 0) = 1 ∧
      algOpWidthActive remark5InterpDepRep ParamTuple.empty (fun _ ↦ 1) = 4 := by
  classical
  have h1 : remark5InterpDepRep.evalReal ParamTuple.empty (fun _ ↦ 1) 0 = some 1 := by
    refine remark5InterpDepRep.evalReal_of_mem_I_of_first ParamTuple.empty (fun _ ↦ 1)
      (Finset.mem_univ 0) 0 ?_ (fun j hj ↦ (Nat.not_lt_zero j hj).elim)
    change (match evalBool (fun _ ↦ 1) remark5U0 with
      | some true => evalReal (fun _ ↦ 1) remark5W0 | _ => none) = some 1
    have hu : evalBool (fun _ : Unit ↦ (1 : ℝ)) remark5U0 = some true := by
      change some (@decide ((1 : ℝ) > 0) (Classical.propDecidable _)) = some true
      rw [Option.some.injEq, decide_eq_true_iff]; norm_num
    rw [hu]; rfl
  have hm2 : remark5InterpDepRep.evalReal ParamTuple.empty (fun _ ↦ -2) 0 = some (-3) := by
    refine remark5InterpDepRep.evalReal_of_mem_I_of_first ParamTuple.empty (fun _ ↦ -2)
      (Finset.mem_univ 0) 1 ?_ ?_
    · change (match evalBool (fun _ ↦ -2) remark5U1 with
        | some true => evalReal (fun _ ↦ -2) remark5W1 | _ => none) = some (-3)
      have hu : evalBool (fun _ : Unit ↦ (-2 : ℝ)) remark5U1 = some true := by
        change some (@decide ((-2 : ℝ) ≤ 0) (Classical.propDecidable _)) = some true
        rw [Option.some.injEq, decide_eq_true_iff]; norm_num
      have hw : evalReal (fun _ : Unit ↦ (-2 : ℝ)) remark5W1 = some (-3) := by
        change some ((|-2 + -2| + -(-2 + -2)) + ((-2 + -2) * 2 + (-2 + -2 + 1))) = some (-3)
        norm_num
      rw [hu, hw]
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      change (match evalBool (fun _ ↦ -2) remark5U0 with
        | some true => evalReal (fun _ ↦ -2) remark5W0 | _ => none) = none
      have hu : evalBool (fun _ : Unit ↦ (-2 : ℝ)) remark5U0 = some false := by
        change some (@decide ((-2 : ℝ) > 0) (Classical.propDecidable _)) = some false
        rw [Option.some.injEq, decide_eq_false_iff_not]; norm_num
      rw [hu]
  have hnc1 : (opSetAtLevel remark5InterpDepRep ParamTuple.empty 1).ncard = 3 := by
    have hset : opSetAtLevel remark5InterpDepRep ParamTuple.empty 1 =
        (({remark5U0, remark5U1, remark5A1} : Finset (QExpr Unit)) : Set (QExpr Unit)) := by
      rw [remark5_opSetAtLevel_eq 1]
      ext e
      change (e ∈ opSubexprsAtLevel 1 remark5U0 ∨ e ∈ opSubexprsAtLevel 1 remark5W0 ∨
          e ∈ opSubexprsAtLevel 1 remark5U1 ∨ e ∈ opSubexprsAtLevel 1 remark5W1) ↔
        e ∈ ({remark5U0, remark5U1, remark5A1} : Finset (QExpr Unit))
      have hu0 : opSubexprsAtLevel 1 remark5U0 = [remark5U0] := rfl
      have hw0 : opSubexprsAtLevel 1 remark5W0 = [] := rfl
      have hu1 : opSubexprsAtLevel 1 remark5U1 = [remark5U1] := rfl
      have hw1 : opSubexprsAtLevel 1 remark5W1 = [remark5A1, remark5A1, remark5A1, remark5A1] := rfl
      rw [hu0, hw0, hu1, hw1]
      simp
    rw [hset, Set.ncard_coe_finset]
    have h12 : remark5U0 ≠ remark5U1 := fun h ↦ by unfold remark5U0 remark5U1 at h; cases h
    have h13 : remark5U0 ≠ remark5A1 := fun h ↦ by unfold remark5U0 remark5A1 at h; cases h
    have h23 : remark5U1 ≠ remark5A1 := fun h ↦ by unfold remark5U1 remark5A1 at h; cases h
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hnc2 : (opSetAtLevel remark5InterpDepRep ParamTuple.empty 2).ncard = 4 := by
    have hset : opSetAtLevel remark5InterpDepRep ParamTuple.empty 2 =
        (({remark5S1, remark5S2, remark5S3, remark5S4} : Finset (QExpr Unit)) :
          Set (QExpr Unit)) := by
      rw [remark5_opSetAtLevel_eq 2]
      ext e
      change (e ∈ opSubexprsAtLevel 2 remark5U0 ∨ e ∈ opSubexprsAtLevel 2 remark5W0 ∨
          e ∈ opSubexprsAtLevel 2 remark5U1 ∨ e ∈ opSubexprsAtLevel 2 remark5W1) ↔
        e ∈ ({remark5S1, remark5S2, remark5S3, remark5S4} : Finset (QExpr Unit))
      have hu0 : opSubexprsAtLevel 2 remark5U0 = [] := rfl
      have hw0 : opSubexprsAtLevel 2 remark5W0 = [] := rfl
      have hu1 : opSubexprsAtLevel 2 remark5U1 = [] := rfl
      have hw1 : opSubexprsAtLevel 2 remark5W1 = [remark5S1, remark5S2, remark5S3, remark5S4] := rfl
      rw [hu0, hw0, hu1, hw1]
      simp
    rw [hset, Set.ncard_coe_finset]
    exact card_remark5_S_finset
  have hnc3 : (opSetAtLevel remark5InterpDepRep ParamTuple.empty 3).ncard ≤ 2 := by
    have hset : opSetAtLevel remark5InterpDepRep ParamTuple.empty 3 ⊆
        (({remark5B1, remark5B2} : Finset (QExpr Unit)) : Set (QExpr Unit)) := by
      rw [remark5_opSetAtLevel_eq 3]
      intro e he
      change e ∈ opSubexprsAtLevel 3 remark5U0 ∨ e ∈ opSubexprsAtLevel 3 remark5W0 ∨
        e ∈ opSubexprsAtLevel 3 remark5U1 ∨ e ∈ opSubexprsAtLevel 3 remark5W1 at he
      have hu0 : opSubexprsAtLevel 3 remark5U0 = [] := rfl
      have hw0 : opSubexprsAtLevel 3 remark5W0 = [] := rfl
      have hu1 : opSubexprsAtLevel 3 remark5U1 = [] := rfl
      have hw1 : opSubexprsAtLevel 3 remark5W1 = [remark5B1, remark5B2] := rfl
      rw [hu0, hw0, hu1, hw1] at he
      simpa [Finset.mem_coe] using he
    exact le_trans (Set.ncard_le_ncard hset (Finset.finite_toSet _))
      (by rw [Set.ncard_coe_finset]; exact Finset.card_le_two)
  have hnc4 : (opSetAtLevel remark5InterpDepRep ParamTuple.empty 4).ncard ≤ 1 := by
    have hset : opSetAtLevel remark5InterpDepRep ParamTuple.empty 4 ⊆
        (({remark5W1} : Finset (QExpr Unit)) : Set (QExpr Unit)) := by
      rw [remark5_opSetAtLevel_eq 4]
      intro e he
      change e ∈ opSubexprsAtLevel 4 remark5U0 ∨ e ∈ opSubexprsAtLevel 4 remark5W0 ∨
        e ∈ opSubexprsAtLevel 4 remark5U1 ∨ e ∈ opSubexprsAtLevel 4 remark5W1 at he
      have hu0 : opSubexprsAtLevel 4 remark5U0 = [] := rfl
      have hw0 : opSubexprsAtLevel 4 remark5W0 = [] := rfl
      have hu1 : opSubexprsAtLevel 4 remark5U1 = [] := rfl
      have hw1 : opSubexprsAtLevel 4 remark5W1 = [remark5W1] := rfl
      rw [hu0, hw0, hu1, hw1] at he
      simpa [Finset.mem_coe] using he
    exact le_trans (Set.ncard_le_ncard hset (Finset.finite_toSet _))
      (by rw [Set.ncard_coe_finset, Finset.card_singleton])
  have hwn0 : algOpWidthWN remark5InterpDepRep ParamTuple.empty (fun _ ↦ 0) = 3 := by
    have hH : algHeight remark5InterpDepRep ParamTuple.empty (fun _ ↦ 0) = 1 :=
      remark5_depend_on_stopIdx_when_I_nonempty.1
    apply le_antisymm
    · rw [algOpWidthWN_le_iff, hH]
      intro r hr1 hrD
      have : r = 1 := by omega
      subst this; rw [hnc1]
    · calc 3 = (opSetAtLevel remark5InterpDepRep ParamTuple.empty 1).ncard := hnc1.symm
        _ ≤ algOpWidthWN remark5InterpDepRep ParamTuple.empty (fun _ ↦ 0) :=
          ncard_opSetAtLevel_le_algOpWidthWN _ _ _ le_rfl (by omega)
  have hwn1 : algOpWidthWN remark5InterpDepRep ParamTuple.empty (fun _ ↦ 1) = 4 := by
    have hH : algHeight remark5InterpDepRep ParamTuple.empty (fun _ ↦ 1) = 4 :=
      remark5_depend_on_stopIdx_when_I_nonempty.2.1
    apply le_antisymm
    · rw [algOpWidthWN_le_iff, hH]
      intro r hr1 hr4
      rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl <;> omega
    · calc 4 = (opSetAtLevel remark5InterpDepRep ParamTuple.empty 2).ncard := hnc2.symm
        _ ≤ algOpWidthWN remark5InterpDepRep ParamTuple.empty (fun _ ↦ 1) :=
          ncard_opSetAtLevel_le_algOpWidthWN _ _ _ (by omega) (by omega)
  have hd0 : algWidthActiveDedup remark5InterpDepRep ParamTuple.empty (fun _ ↦ 0) = 1 := by
    have hnd : [remark5U0, remark5W0].Nodup := by
      simp [show remark5U0 ≠ remark5W0 from fun h ↦ by unfold remark5U0 remark5W0 at h; cases h]
    have hsum : ∀ r, opsAtLevelSumDedup r [remark5U0, remark5W0] =
        opsAtLevelSum r [remark5U0, remark5W0] := fun r ↦
      opsAtLevelSumDedup_eq_opsAtLevelSum_of_nodup r hnd
    have hw : algWidthActiveDedup remark5InterpDepRep ParamTuple.empty (fun _ ↦ 0) =
        algWidthActive remark5InterpDepRep ParamTuple.empty (fun _ ↦ 0) := by
      unfold algWidthActiveDedup algWidthOfExprsDedup algWidthActive algWidthOfExprs
      rw [remark5_activeExprs_zero]; simp only [hsum, opsAtLevelSum]
    rw [hw]; exact remark5_depend_on_stopIdx_when_I_nonempty.2.2.1
  have hd1 : algWidthActiveDedup remark5InterpDepRep ParamTuple.empty (fun _ ↦ 1) = 5 := by
    have hnd : [remark5U1, remark5W1].Nodup := by
      simp [show remark5U1 ≠ remark5W1 from fun h ↦ by unfold remark5U1 remark5W1 at h; cases h]
    have hsum : ∀ r, opsAtLevelSumDedup r [remark5U1, remark5W1] =
        opsAtLevelSum r [remark5U1, remark5W1] := fun r ↦
      opsAtLevelSumDedup_eq_opsAtLevelSum_of_nodup r hnd
    have hw : algWidthActiveDedup remark5InterpDepRep ParamTuple.empty (fun _ ↦ 1) =
        algWidthActive remark5InterpDepRep ParamTuple.empty (fun _ ↦ 1) := by
      unfold algWidthActiveDedup algWidthOfExprsDedup algWidthActive algWidthOfExprs
      rw [remark5_activeExprs_one]; simp only [hsum, opsAtLevelSum]
    rw [hw]; exact remark5_depend_on_stopIdx_when_I_nonempty.2.2.2
  have ho0 : algOpWidthActive remark5InterpDepRep ParamTuple.empty (fun _ ↦ 0) = 1 := by
    apply le_antisymm
    · exact le_trans (algOpWidthActive_le_algWidthActiveDedup _ _ _) (le_of_eq hd0)
    · have hnd : ([remark5U0, remark5W0].flatMap (opSubexprsAtLevel 1)).Nodup := by decide
      have hH : algHeight remark5InterpDepRep ParamTuple.empty (fun _ ↦ 0) = 1 :=
        remark5_depend_on_stopIdx_when_I_nonempty.1
      have h1' := opsAtLevelSum_le_algOpWidthOfExprs_of_nodup hnd
        (fun _ hw ↦ hw) (D := 1) le_rfl le_rfl
      have hsum : opsAtLevelSum 1 [remark5U0, remark5W0] = 1 := by decide
      rw [hsum] at h1'
      unfold algOpWidthActive
      rw [hH, remark5_activeExprs_zero]
      exact h1'
  have ho1 : algOpWidthActive remark5InterpDepRep ParamTuple.empty (fun _ ↦ 1) = 4 := by
    have hH : algHeight remark5InterpDepRep ParamTuple.empty (fun _ ↦ 1) = 4 :=
      remark5_depend_on_stopIdx_when_I_nonempty.2.1
    have hc2 : (opFinsetAtLevel 2 [remark5U1, remark5W1]).card = 4 := by
      have hset : opFinsetAtLevel 2 [remark5U1, remark5W1] =
          {remark5S1, remark5S2, remark5S3, remark5S4} := by
        ext e
        simp only [mem_opFinsetAtLevel, List.mem_cons, List.not_mem_nil, or_false,
          Finset.mem_insert, Finset.mem_singleton]
        have hu1 : opSubexprsAtLevel 2 remark5U1 = [] := rfl
        have hw1 : opSubexprsAtLevel 2 remark5W1 =
            [remark5S1, remark5S2, remark5S3, remark5S4] := rfl
        constructor
        · rintro ⟨w, rfl | rfl, he⟩
          · rw [hu1] at he; cases he
          · rw [hw1] at he; simpa using he
        · intro he
          refine ⟨remark5W1, Or.inr rfl, ?_⟩
          rw [hw1]; simpa using he
      rw [hset]
      exact card_remark5_S_finset
    apply le_antisymm
    · calc algOpWidthActive remark5InterpDepRep ParamTuple.empty (fun _ ↦ 1)
          ≤ algOpWidthWN remark5InterpDepRep ParamTuple.empty (fun _ ↦ 1) :=
            algOpWidthActive_le_algOpWidthWN (remark5InterpDepRep_isRealizable ParamTuple.empty) _
        _ = 4 := hwn1
    · unfold algOpWidthActive
      rw [hH, remark5_activeExprs_one]
      calc 4 = (opFinsetAtLevel 2 [remark5U1, remark5W1]).card := hc2.symm
        _ ≤ algOpWidthOfExprs [remark5U1, remark5W1] 4 :=
          card_opFinsetAtLevel_le_algOpWidthOfExprs [remark5U1, remark5W1] (by omega) (by omega)
  exact ⟨h1, hm2, hwn0, hwn1, hd0, hd1, ho0, ho1⟩

end Papers.arxiv_2207_11915

end
