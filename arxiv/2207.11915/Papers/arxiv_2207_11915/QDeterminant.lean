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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2207_11915.QExprChains
import Mathlib.Tactic.Linarith

/-!
# $Q$-Terms, $Q$-Determinant Representations, Realizability, and Theorem 1

This module formalizes Subsections 2.2 through 2.5 of Valentina N. Aleeva and Rifkhat Zh. Aleev,
*"Parallelism Resource of Numerical Algorithms. Version 1"* (`arXiv:2207.11915v1`), under standard
Lean axioms: dimension parameter tuples $\bar{N}$, unconditional/logical/conditional/infinite
$Q$-terms, $Q$-determinant representations, syntactic well-typedness and semantic evaluation,
$Q$-effective implementations, realizability, the non-realizable alternating harmonic series
example, and Theorem 1 (`\label{th:real}`).

## Main declarations

* `Papers.«arxiv-2207.11915».ParamTuple`, `Papers.«arxiv-2207.11915».ParamTuple.empty`,
  `Papers.«arxiv-2207.11915».UncondQTerm`, `Papers.«arxiv-2207.11915».IsLogicalQTerm`,
  `Papers.«arxiv-2207.11915».IsRealQTerm`, `Papers.«arxiv-2207.11915».LogicalQTerm`,
  `Papers.«arxiv-2207.11915».CondQTerm`, `Papers.«arxiv-2207.11915».CondInfQTerm`,
  `Papers.«arxiv-2207.11915».QTerm`: parameter tuples and $Q$-terms.
* `Papers.«arxiv-2207.11915».AlgorithmPartition`, `Papers.«arxiv-2207.11915».QDeterminantRep`,
  `Papers.«arxiv-2207.11915».QDeterminantRep.IsWellTyped`,
  `Papers.«arxiv-2207.11915».QDeterminantRep.toQTerm`,
  `Papers.«arxiv-2207.11915».QDeterminantRep.evalReal`,
  `Papers.«arxiv-2207.11915».finiteExprsUC`, `Papers.«arxiv-2207.11915».exprSetWN`:
  $Q$-determinant representations, well-typedness, semantics, and expression sets $W, W(\bar{N})$.
* `Papers.«arxiv-2207.11915».opSetAtLevel`, `Papers.«arxiv-2207.11915».hasFiniteOpsAtLevel`,
  `Papers.«arxiv-2207.11915».infOpSetAtLevel`, `Papers.«arxiv-2207.11915».hasFiniteInfOpsAtLevel`,
  `Papers.«arxiv-2207.11915».IsRealizableFor`, `Papers.«arxiv-2207.11915».IsRealizable`,
  `Papers.«arxiv-2207.11915».example5HarmonicSeries`,
  `Papers.«arxiv-2207.11915».not_isRealizable_example5HarmonicSeries`,
  `Papers.«arxiv-2207.11915».theorem1_realizable`: realizability and Theorem 1.

## Source correspondence

* Section 2, Subsections 2.2–2.5 (`\label{ss:bmodel}`, `\label{ap}`, `\label{qd}`, `\label{fqd}`,
  `\label{qdd}`, `\label{W}`, `\label{WN}`, `\label{rem:Qef}`, `\label{th:real}`, lines
  227–560 of `AleevaAleevV1.tex`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_11915

/-! ### Subsection 2.2: Parameters, $Q$-Terms, and their Values -/

/-- A $k$-tuple $\bar{N}$ of positive-integer parameter values ($k = 0$ for $N = \emptyset$). -/
abbrev ParamTuple (k : ℕ) := Fin k → ℕ+

/-- Canonical empty parameter tuple for algorithms with $N = \emptyset$ ($k = 0$). -/
def ParamTuple.empty : ParamTuple 0 := Fin.elim0

/-- Constant-$1$ parameter tuple for $k$ dimension parameters. -/
def ParamTuple.ones (k : ℕ) : ParamTuple k := fun _ ↦ 1

/-- Any two empty parameter tuples (`k = 0`) are equal. -/
theorem ParamTuple.eq_of_zero (a b : ParamTuple 0) : a = b := funext (fun i ↦ i.elim0)

/-- An unconditional $Q$-term over $k$ dimension parameters and variable set $B$. -/
abbrev UncondQTerm (k : ℕ) (B : Type*) := ParamTuple k → Option (QExpr B)

/-- Coercion of a parameterless expression $w$ ($N = \emptyset, k = 0$) to an `UncondQTerm`. -/
def UncondQTerm.ofExpr {B : Type*} (w : QExpr B) : UncondQTerm 0 B := fun _ ↦ some w

@[simp] theorem UncondQTerm.ofExpr_apply {B : Type*} (w : QExpr B) (Nbar : ParamTuple 0) :
    UncondQTerm.ofExpr w Nbar = some w := rfl

/-- Real value of an unconditional $Q$-term $w$ at $\bar{N}$ under interpretation $\sigma$. -/
noncomputable def UncondQTerm.evalReal {k : ℕ} {B : Type*}
    (w : UncondQTerm k B) (Nbar : ParamTuple k) (σ : Interp B) : Option ℝ :=
  (w Nbar).bind (QExpr.evalReal σ)
/-- Logical (`Bool`) value of an unconditional $Q$-term $w$ at $\bar{N}$ under $\sigma$. -/
noncomputable def UncondQTerm.evalBool {k : ℕ} {B : Type*}
    (w : UncondQTerm k B) (Nbar : ParamTuple k) (σ : Interp B) : Option Bool :=
  (w Nbar).bind (QExpr.evalBool σ)
/-- Combined real-or-boolean value of an unconditional $Q$-term $w$ at $\bar{N}$ under $\sigma$. -/
noncomputable def UncondQTerm.evalVal {k : ℕ} {B : Type*}
    (w : UncondQTerm k B) (Nbar : ParamTuple k) (σ : Interp B) : Option (ℝ ⊕ Bool) :=
  (w Nbar).bind (QExpr.evalVal σ)
/-- Nesting level partial function $T^w : \{\bar{N}\} \to \mathbb{N}$ of an `UncondQTerm`. -/
def UncondQTerm.nestingLevel {k : ℕ} {B : Type*}
    (w : UncondQTerm k B) (Nbar : ParamTuple k) : Option ℕ := (w Nbar).map QExpr.nestingLevel

@[simp] theorem UncondQTerm.nestingLevel_ofExpr {B : Type*} (w : QExpr B) (Nbar : ParamTuple 0) :
    UncondQTerm.nestingLevel (UncondQTerm.ofExpr w) Nbar = some (QExpr.nestingLevel w) := rfl

/-! ### Example 4: Unconditional $Q$-Terms with $k = 0, 1, 2$ Parameters -/

/-- Parameterless unconditional $Q$-term $b_1 + b_2 \cdot b_3 - b_4$ ($N = \emptyset$). -/
def example4Term1 : UncondQTerm 0 (Fin 4) := UncondQTerm.ofExpr
  (.binary .sub (.binary .add (.var 0) (.binary .mul (.var 1) (.var 2))) (.var 3))

/-- Single-parameter unconditional $Q$-term $|b_1 + b_2 + \dots + b_n|$ ($N = \{n\}$). -/
def example4Term2 : UncondQTerm 1 ℕ := fun Nbar ↦
  some (.unary .abs (doublingChain .add (.const 0) ((List.range (Nbar 0).val).map QExpr.var)))

/-- Two-parameter unconditional $Q$-term with $N = \{n_1, n_2\}$. -/
def example4Term3 : UncondQTerm 2 ℕ := fun Nbar ↦
  let oddEqs := (List.range ((Nbar 0).val + 1)).map
    (fun j ↦ QExpr.binary .eq (.var (1 + 2 * j)) (.const 0))
  let evenFactors := (List.range ((Nbar 1).val + 1)).map (fun j ↦ QExpr.var (2 + 2 * j))
  let prodPos := QExpr.binary .gt (doublingChain .mul (.const 1) evenFactors) (.const 0)
  some (.binary .and (doublingChain .and (.boolConst true) oddEqs) prodPos)

theorem example4_terms_defined :
    (UncondQTerm.nestingLevel example4Term1 ParamTuple.empty = some 3) ∧
      (UncondQTerm.nestingLevel example4Term2 (fun _ ↦ ⟨4, by decide⟩) = some 3) ∧
      (example4Term3 (fun _ ↦ ⟨1, by decide⟩)).isSome = true := by decide

/-! ### Logical, Real, Conditional, and Conditional Infinite $Q$-Terms -/

/-- Any expression evaluating to `some` under `evalReal` is syntactically real (`IsRealExpr`). -/
theorem evalReal_isSome_imp_isRealExpr {B : Type*} {σ : Interp B} {w : QExpr B} :
    (evalReal σ w).isSome → w.IsRealExpr := by
  induction w with
  | const c => intro _; exact .const c
  | boolConst _ => intro h; simp [evalReal] at h
  | var b => intro _; exact .var b
  | paren w ih => intro h; exact .paren (ih h)
  | unary f w ih =>
      intro h
      cases f with
      | neg => simp only [evalReal, Option.isSome_map] at h; exact .neg (ih h)
      | abs => simp only [evalReal, Option.isSome_map] at h; exact .abs (ih h)
      | not => simp [evalReal] at h
      | sqrt =>
          simp only [evalReal] at h
          cases hw : evalReal σ w with
          | none => simp [hw] at h
          | some _ => exact .sqrt (ih (by simp [hw]))
  | binary g w v ihw ihv =>
      intro h
      cases g <;> simp only [evalReal] at h
      · cases hw : evalReal σ w <;> cases hv : evalReal σ v <;> simp [hw, hv] at h
        exact .add (ihw (by simp [hw])) (ihv (by simp [hv]))
      · cases hw : evalReal σ w <;> cases hv : evalReal σ v <;> simp [hw, hv] at h
        exact .sub (ihw (by simp [hw])) (ihv (by simp [hv]))
      · cases hw : evalReal σ w <;> cases hv : evalReal σ v <;> simp [hw, hv] at h
        exact .mul (ihw (by simp [hw])) (ihv (by simp [hv]))
      · cases hw : evalReal σ w <;> cases hv : evalReal σ v <;> simp [hw, hv] at h
        exact .div (ihw (by simp [hw])) (ihv (by simp [hv]))
      all_goals simp at h

/-- Any expression evaluating to `some` under `evalBool` is syntactically boolean (`IsBoolExpr`). -/
theorem evalBool_isSome_imp_isBoolExpr {B : Type*} {σ : Interp B} {w : QExpr B} :
    (evalBool σ w).isSome → w.IsBoolExpr := by
  induction w with
  | const _ => intro h; simp [evalBool] at h
  | boolConst b => intro _; exact .boolConst b
  | var _ => intro h; simp [evalBool] at h
  | paren w ih => intro h; exact .paren (ih h)
  | unary f w ih =>
      intro h
      cases f with
      | neg | abs | sqrt => simp [evalBool] at h
      | not => simp only [evalBool, Option.isSome_map] at h; exact .not (ih h)
  | binary g w v ihw ihv =>
      intro h
      cases g <;> simp only [evalBool] at h
      · simp at h
      · simp at h
      · simp at h
      · simp at h
      · cases hw : evalBool σ w <;> cases hv : evalBool σ v <;> simp [hw, hv] at h
        exact .or (ihw (by simp [hw])) (ihv (by simp [hv]))
      · cases hw : evalBool σ w <;> cases hv : evalBool σ v <;> simp [hw, hv] at h
        exact .and (ihw (by simp [hw])) (ihv (by simp [hv]))
      · cases hw : evalReal σ w <;> cases hv : evalReal σ v <;> simp [hw, hv] at h
        exact .eq (evalReal_isSome_imp_isRealExpr (σ := σ) (by simp [hw]))
          (evalReal_isSome_imp_isRealExpr (σ := σ) (by simp [hv]))
      · cases hw : evalReal σ w <;> cases hv : evalReal σ v <;> simp [hw, hv] at h
        exact .lt (evalReal_isSome_imp_isRealExpr (σ := σ) (by simp [hw]))
          (evalReal_isSome_imp_isRealExpr (σ := σ) (by simp [hv]))
      · cases hw : evalReal σ w <;> cases hv : evalReal σ v <;> simp [hw, hv] at h
        exact .le (evalReal_isSome_imp_isRealExpr (σ := σ) (by simp [hw]))
          (evalReal_isSome_imp_isRealExpr (σ := σ) (by simp [hv]))
      · cases hw : evalReal σ w <;> cases hv : evalReal σ v <;> simp [hw, hv] at h
        exact .gt (evalReal_isSome_imp_isRealExpr (σ := σ) (by simp [hw]))
          (evalReal_isSome_imp_isRealExpr (σ := σ) (by simp [hv]))
      · cases hw : evalReal σ w <;> cases hv : evalReal σ v <;> simp [hw, hv] at h
        exact .ge (evalReal_isSome_imp_isRealExpr (σ := σ) (by simp [hw]))
          (evalReal_isSome_imp_isRealExpr (σ := σ) (by simp [hv]))
      · cases hw : evalReal σ w <;> cases hv : evalReal σ v <;> simp [hw, hv] at h
        exact .ne (evalReal_isSome_imp_isRealExpr (σ := σ) (by simp [hw]))
          (evalReal_isSome_imp_isRealExpr (σ := σ) (by simp [hv]))

/-- A syntactically boolean expression evaluates via `evalBool` under `evalVal`. -/
theorem QExpr.IsBoolExpr.evalVal_eq_map_evalBool {B : Type*} {w : QExpr B}
    (hw : w.IsBoolExpr) (σ : Interp B) : evalVal σ w = (evalBool σ w).map .inr := by
  change (match evalReal σ w with
    | some x => some (Sum.inl x)
    | none => (evalBool σ w).map .inr) = _
  rw [hw.evalReal_eq_none σ]

/-- A syntactically real expression evaluates via `evalReal` under `evalVal`. -/
theorem QExpr.IsRealExpr.evalVal_eq_map_evalReal {B : Type*} {w : QExpr B}
    (hw : w.IsRealExpr) (σ : Interp B) : evalVal σ w = (evalReal σ w).map .inl := by
  change (match evalReal σ w with
    | some x => some (Sum.inl x)
    | none => (evalBool σ w).map .inr) = _
  cases h : evalReal σ w with
  | none => simp [hw.evalBool_eq_none σ]
  | some x => rfl

/-- An unconditional $Q$-term $u$ is logical if every defined specialization $u(\bar{N})$ is a
syntactically well-typed boolean expression (`IsBoolExpr`). -/
def IsLogicalQTerm {k : ℕ} {B : Type*} (u : UncondQTerm k B) : Prop :=
  ∀ Nbar w, u Nbar = some w → w.IsBoolExpr

/-- An unconditional $Q$-term $w$ is real if every defined specialization $w(\bar{N})$ is a
syntactically well-typed real expression (`IsRealExpr`). -/
def IsRealQTerm {k : ℕ} {B : Type*} (w : UncondQTerm k B) : Prop :=
  ∀ Nbar e, w Nbar = some e → e.IsRealExpr

/-- Every logical unconditional $Q$-term returns `none` under `UncondQTerm.evalReal`. -/
theorem IsLogicalQTerm.evalReal_eq_none {k : ℕ} {B : Type*} {u : UncondQTerm k B}
    (hu : IsLogicalQTerm u) (Nbar : ParamTuple k) (σ : Interp B) :
    u.evalReal Nbar σ = none := by
  unfold UncondQTerm.evalReal
  cases h : u Nbar with
  | none => rfl
  | some w => exact (hu Nbar w h).evalReal_eq_none σ

/-- Every real unconditional $Q$-term returns `none` under `UncondQTerm.evalBool`. -/
theorem IsRealQTerm.evalBool_eq_none {k : ℕ} {B : Type*} {w : UncondQTerm k B}
    (hw : IsRealQTerm w) (Nbar : ParamTuple k) (σ : Interp B) :
    w.evalBool Nbar σ = none := by
  unfold UncondQTerm.evalBool
  cases h : w Nbar with
  | none => rfl
  | some e => exact (hw Nbar e h).evalBool_eq_none σ

/-- Bundled unconditional logical $Q$-term. -/
structure LogicalQTerm (k : ℕ) (B : Type*) where
  /-- The underlying unconditional $Q$-term. -/
  term : UncondQTerm k B
  /-- Every defined specialization is a syntactically well-typed logical expression. -/
  isLogical : IsLogicalQTerm term

/-- The constant boolean unconditional $Q$-term is a logical $Q$-term. -/
def LogicalQTerm.constBool (k : ℕ) (B : Type*) (b : Bool) : LogicalQTerm k B :=
  ⟨fun _ ↦ some (.boolConst b), fun _ w hw ↦ by cases hw; exact .boolConst b⟩

@[simp] theorem LogicalQTerm.constBool_term (k : ℕ) (B : Type*) (b : Bool) (Nbar : ParamTuple k) :
    (LogicalQTerm.constBool k B b).term Nbar = some (.boolConst b) := rfl

/-- A conditional $Q$-term $(\widehat{u}, \widehat{w})$ of length $l$. -/
structure CondQTerm (k : ℕ) (B : Type*) where
  /-- Number of conditional branches $l$. -/
  l : ℕ
  /-- Branch pairs $(u_i, w_i)$ for $i \in \{0, \dots, l - 1\}$. -/
  branches : Fin l → UncondQTerm k B × UncondQTerm k B
  /-- Each branch condition $u_i$ is an unconditional logical $Q$-term. -/
  isLogical : ∀ i : Fin l, IsLogicalQTerm (branches i).1

/-- Evaluates a single branch $(u_i, w_i)$ at $\bar{N}$ under $\sigma$. -/
noncomputable def CondQTerm.evalBranch {k : ℕ} {B : Type*}
    (pair : UncondQTerm k B × UncondQTerm k B) (Nbar : ParamTuple k) (σ : Interp B) : Option ℝ :=
  match UncondQTerm.evalBool pair.1 Nbar σ with
  | some true => UncondQTerm.evalReal pair.2 Nbar σ | _ => none

/-- Value of a conditional $Q$-term $(\widehat{u}, \widehat{w})$ at $\bar{N}$ under $\sigma$. -/
noncomputable def CondQTerm.evalReal {k : ℕ} {B : Type*}
    (t : CondQTerm k B) (Nbar : ParamTuple k) (σ : Interp B) : Option ℝ :=
  (List.finRange t.l).findSome? (fun i ↦ CondQTerm.evalBranch (t.branches i) Nbar σ)

@[simp] theorem CondQTerm.evalBranch_of_true {k : ℕ} {B : Type*}
    (pair : UncondQTerm k B × UncondQTerm k B) (Nbar : ParamTuple k) (σ : Interp B)
    (hu : UncondQTerm.evalBool pair.1 Nbar σ = some true) :
    CondQTerm.evalBranch pair Nbar σ = UncondQTerm.evalReal pair.2 Nbar σ := by
  simp [CondQTerm.evalBranch, hu]
@[simp] theorem CondQTerm.evalBranch_of_false {k : ℕ} {B : Type*}
    (pair : UncondQTerm k B × UncondQTerm k B) (Nbar : ParamTuple k) (σ : Interp B)
    (hu : UncondQTerm.evalBool pair.1 Nbar σ = some false) :
    CondQTerm.evalBranch pair Nbar σ = none := by simp [CondQTerm.evalBranch, hu]

theorem CondQTerm.evalBranch_eq_none_of_ne_true {k : ℕ} {B : Type*}
    (pair : UncondQTerm k B × UncondQTerm k B) (Nbar : ParamTuple k) (σ : Interp B)
    (hu : UncondQTerm.evalBool pair.1 Nbar σ ≠ some true) :
    CondQTerm.evalBranch pair Nbar σ = none := by
  unfold CondQTerm.evalBranch
  cases h : UncondQTerm.evalBool pair.1 Nbar σ with
  | none => rfl
  | some b => cases b with | false => rfl | true => exact (hu h).elim

private theorem list_findSome?_finRange_of_first {l : ℕ} (f : Fin l → Option ℝ)
    (i₀ : Fin l) {val : ℝ} (h₀ : f i₀ = some val)
    (hprev : ∀ j : Fin l, j.val < i₀.val → f j = none) :
    (List.finRange l).findSome? f = some val := by
  have hmem : i₀ ∈ List.finRange l := List.mem_finRange i₀
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
  have h1 : ∀ j ∈ l₁, f j = none := by
    intro j hj
    apply hprev j
    have hnd : (List.finRange l).Nodup := List.nodup_finRange l
    have hi_idx : l₁.length < (List.finRange l).length := by
      rw [hl, List.length_append, List.length_cons]; omega
    have hget_i : (List.finRange l)[l₁.length]'hi_idx = i₀ := by
      simp [hl]
    obtain ⟨m, hm, hget_j⟩ := List.getElem_of_mem hj
    have hj_idx : m < (List.finRange l).length := by
      rw [hl, List.length_append, List.length_cons]; omega
    have hget_j' : (List.finRange l)[m]'hj_idx = j := by
      simp [hl, List.getElem_append_left hm, hget_j]
    have hval_j : ((List.finRange l)[m]'hj_idx).val = m := by simp
    have hval_i : ((List.finRange l)[l₁.length]'hi_idx).val = l₁.length := by simp
    rw [← hget_j', ← hget_i, hval_j, hval_i]
    exact hm
  rw [hl, List.findSome?_append]
  have hnone : l₁.findSome? f = none := by
    rw [List.findSome?_eq_none_iff]; exact h1
  simp [hnone, h₀]

/-- When `i₀ : Fin t.l` is the least branch index whose evaluation is `some val`,
`CondQTerm.evalReal` returns `some val`. -/
theorem CondQTerm.evalReal_eq_of_first {k : ℕ} {B : Type*}
    (t : CondQTerm k B) (Nbar : ParamTuple k) (σ : Interp B)
    (i₀ : Fin t.l) {val : ℝ}
    (h₀ : CondQTerm.evalBranch (t.branches i₀) Nbar σ = some val)
    (hprev : ∀ j : Fin t.l, j.val < i₀.val →
      CondQTerm.evalBranch (t.branches j) Nbar σ = none) :
    t.evalReal Nbar σ = some val :=
  list_findSome?_finRange_of_first _ i₀ h₀ hprev

/-- When `i₀ : Fin t.l` is the unique branch whose condition evaluates to `some true` and its body
evaluates to `some val`, `CondQTerm.evalReal` returns `some val`. -/
theorem CondQTerm.evalReal_eq_of_unique {k : ℕ} {B : Type*}
    (t : CondQTerm k B) (Nbar : ParamTuple k) (σ : Interp B)
    (i₀ : Fin t.l) {val : ℝ}
    (hu : UncondQTerm.evalBool (t.branches i₀).1 Nbar σ = some true)
    (hw : UncondQTerm.evalReal (t.branches i₀).2 Nbar σ = some val)
    (hother : ∀ j : Fin t.l, j ≠ i₀ →
      UncondQTerm.evalBool (t.branches j).1 Nbar σ ≠ some true) :
    t.evalReal Nbar σ = some val := by
  refine t.evalReal_eq_of_first Nbar σ i₀ ?_ ?_
  · simp [hu, hw]
  · intro j hj
    exact CondQTerm.evalBranch_eq_none_of_ne_true _ Nbar σ
      (hother j (fun hEq ↦ by subst hEq; exact Nat.lt_irrefl _ hj))

/-- A conditional infinite $Q$-term $(\widehat{u}, \widehat{w})$ indexed by $\mathbb{N}$. -/
structure CondInfQTerm (k : ℕ) (B : Type*) where
  /-- Countable sequence of branch pairs $(u_i, w_i)$ for $i \in \mathbb{N}$. -/
  branches : ℕ → UncondQTerm k B × UncondQTerm k B
  /-- Every branch condition $u_i$ is an unconditional logical $Q$-term. -/
  isLogical : ∀ i : ℕ, IsLogicalQTerm (branches i).1

/-- The finite prefix of length $l$ of a conditional infinite $Q$-term. -/
def CondInfQTerm.prefix {k : ℕ} {B : Type*} (t : CondInfQTerm k B) (l : ℕ) : CondQTerm k B :=
  ⟨l, fun i ↦ t.branches i.val, by intro i; exact t.isLogical i.val⟩

@[simp] theorem CondInfQTerm.prefix_l {k : ℕ} {B : Type*} (t : CondInfQTerm k B) (l : ℕ) :
    (t.prefix l).l = l := rfl

/-- Value of a conditional infinite $Q$-term at active branch index $i_0 \in \mathbb{N}$. -/
noncomputable def CondInfQTerm.evalRealAt {k : ℕ} {B : Type*}
    (t : CondInfQTerm k B) (Nbar : ParamTuple k) (σ : Interp B) (i₀ : ℕ) : Option ℝ :=
  CondQTerm.evalBranch (t.branches i₀) Nbar σ
/-- Value of a conditional infinite $Q$-term at $\bar{N}$ under $\sigma$. -/
noncomputable def CondInfQTerm.evalReal {k : ℕ} {B : Type*}
    (t : CondInfQTerm k B) (Nbar : ParamTuple k) (σ : Interp B) : Option ℝ :=
  @dite _ (∃ i : ℕ, (t.evalRealAt Nbar σ i).isSome) (Classical.propDecidable _)
    (fun h ↦ t.evalRealAt Nbar σ (@Nat.find _ (Classical.decPred _) h)) (fun _ ↦ none)

@[simp] theorem CondInfQTerm.evalRealAt_of_true {k : ℕ} {B : Type*}
    (t : CondInfQTerm k B) (Nbar : ParamTuple k) (σ : Interp B) (i₀ : ℕ)
    (hu : UncondQTerm.evalBool (t.branches i₀).1 Nbar σ = some true) :
    t.evalRealAt Nbar σ i₀ = UncondQTerm.evalReal (t.branches i₀).2 Nbar σ :=
  CondQTerm.evalBranch_of_true (t.branches i₀) Nbar σ hu

private theorem nat_find_eval_eq_of_first (f : ℕ → Option ℝ) (i₀ : ℕ) {val : ℝ}
    (h₀ : f i₀ = some val) (hprev : ∀ j < i₀, f j = none) :
    (@dite _ (∃ i : ℕ, (f i).isSome) (Classical.propDecidable _)
      (fun h ↦ f (@Nat.find _ (Classical.decPred _) h)) (fun _ ↦ none)) = some val := by
  have hex : ∃ i : ℕ, (f i).isSome := ⟨i₀, by simp [h₀]⟩
  rw [@dite_eq_left _ (Classical.propDecidable _) hex]
  have hle : @Nat.find _ (Classical.decPred _) hex ≤ i₀ :=
    @Nat.find_le i₀ (fun i ↦ (f i).isSome = true) (Classical.decPred _) hex (by simp [h₀])
  have hge : i₀ ≤ @Nat.find _ (Classical.decPred _) hex := by
    by_contra hlt
    have hlt' : @Nat.find _ (Classical.decPred _) hex < i₀ := Nat.lt_of_not_ge hlt
    have hspec : (f (@Nat.find _ (Classical.decPred _) hex)).isSome :=
      @Nat.find_spec (fun i ↦ (f i).isSome = true) (Classical.decPred _) hex
    rw [hprev _ hlt'] at hspec
    simp at hspec
  have heq : @Nat.find _ (Classical.decPred _) hex = i₀ := le_antisymm hle hge
  rw [heq, h₀]

/-- When `i₀ : ℕ` is the least branch index whose evaluation is `some val`, `CondInfQTerm.evalReal`
returns `some val`. -/
theorem CondInfQTerm.evalReal_eq_of_first {k : ℕ} {B : Type*}
    (t : CondInfQTerm k B) (Nbar : ParamTuple k) (σ : Interp B)
    (i₀ : ℕ) {val : ℝ} (h₀ : t.evalRealAt Nbar σ i₀ = some val)
    (hprev : ∀ j < i₀, t.evalRealAt Nbar σ j = none) :
    t.evalReal Nbar σ = some val :=
  nat_find_eval_eq_of_first (t.evalRealAt Nbar σ) i₀ h₀ hprev

/-- When `i₀ : ℕ` is the unique branch whose condition evaluates to `some true` and its body
evaluates to `some val`, `CondInfQTerm.evalReal` returns `some val`. -/
theorem CondInfQTerm.evalReal_eq_of_unique {k : ℕ} {B : Type*}
    (t : CondInfQTerm k B) (Nbar : ParamTuple k) (σ : Interp B)
    (i₀ : ℕ) {val : ℝ}
    (hu : UncondQTerm.evalBool (t.branches i₀).1 Nbar σ = some true)
    (hw : UncondQTerm.evalReal (t.branches i₀).2 Nbar σ = some val)
    (hother : ∀ j : ℕ, j ≠ i₀ → UncondQTerm.evalBool (t.branches j).1 Nbar σ ≠ some true) :
    t.evalReal Nbar σ = some val :=
  t.evalReal_eq_of_first Nbar σ i₀ (by simp [evalRealAt, hu, hw])
    (fun j hj ↦ CondQTerm.evalBranch_eq_none_of_ne_true _ Nbar σ (hother j (Nat.ne_of_lt hj)))

/-- Unified $Q$-term type covering unconditional, conditional, and infinite $Q$-terms. -/
inductive QTerm (k : ℕ) (B : Type*) : Type _
  | uncond (w : UncondQTerm k B) | cond (t : CondQTerm k B) | condInf (t : CondInfQTerm k B)

/-- Unified evaluation of a general `QTerm` at $\bar{N}$ under variable interpretation $\sigma$. -/
noncomputable def QTerm.evalReal {k : ℕ} {B : Type*}
    (f : QTerm k B) (Nbar : ParamTuple k) (σ : Interp B) : Option ℝ :=
  match f with
  | .uncond w => UncondQTerm.evalReal w Nbar σ | .cond t => CondQTerm.evalReal t Nbar σ
  | .condInf t => CondInfQTerm.evalReal t Nbar σ

@[simp] theorem QTerm.evalReal_uncond {k : ℕ} {B : Type*}
    (w : UncondQTerm k B) (Nbar : ParamTuple k) (σ : Interp B) :
    (QTerm.uncond w).evalReal Nbar σ = UncondQTerm.evalReal w Nbar σ := rfl
@[simp] theorem QTerm.evalReal_cond {k : ℕ} {B : Type*}
    (t : CondQTerm k B) (Nbar : ParamTuple k) (σ : Interp B) :
    (QTerm.cond t).evalReal Nbar σ = CondQTerm.evalReal t Nbar σ := rfl
@[simp] theorem QTerm.evalReal_condInf {k : ℕ} {B : Type*}
    (t : CondInfQTerm k B) (Nbar : ParamTuple k) (σ : Interp B) :
    (QTerm.condInf t).evalReal Nbar σ = CondInfQTerm.evalReal t Nbar σ := rfl

/-! ### Subsections 2.3–2.4: $Q$-Determinant Representation and $Q$-Effective Implementation -/

/-- Partition of the output index set $M = \{1, \dots, m\}$ (`Fin m`) into pairwise disjoint subsets
$U$ (unconditional), $C$ (finite conditional), and $I$ (conditional infinite). -/
structure AlgorithmPartition (m : ℕ) where
  /-- Indices of outputs given by unconditional $Q$-terms. -/
  U : Finset (Fin m)
  /-- Indices of outputs given by finite conditional $Q$-terms. -/
  C : Finset (Fin m)
  /-- Indices of outputs given by conditional infinite $Q$-terms. -/
  I : Finset (Fin m)
  /-- The subsets $U, C, I$ cover $M$. -/
  cover : U ∪ C ∪ I = Finset.univ
  /-- $U$ and $C$ are disjoint. -/
  disjoint_UC : Disjoint U C
  /-- $U$ and $I$ are disjoint. -/
  disjoint_UI : Disjoint U I
  /-- $C$ and $I$ are disjoint. -/
  disjoint_CI : Disjoint C I

/-- Partition for a purely unconditional algorithm ($U = M, C = \emptyset, I = \emptyset$). -/
def AlgorithmPartition.pureUncond (m : ℕ) : AlgorithmPartition m :=
  ⟨Finset.univ, ∅, ∅, by simp, by simp, by simp, by simp⟩
/-- Partition for a purely finite-conditional algorithm ($U = \emptyset, C = M, I = \emptyset$). -/
def AlgorithmPartition.pureCond (m : ℕ) : AlgorithmPartition m :=
  ⟨∅, Finset.univ, ∅, by simp, by simp, by simp, by simp⟩
/-- Partition for a purely conditional-infinite algorithm ($U = C = \emptyset, I = M$). -/
def AlgorithmPartition.pureInf (m : ℕ) : AlgorithmPartition m :=
  ⟨∅, ∅, Finset.univ, by simp, by simp, by simp, by simp⟩

@[simp] theorem AlgorithmPartition.pureUncond_I (m : ℕ) :
    (AlgorithmPartition.pureUncond m).I = ∅ := rfl
@[simp] theorem AlgorithmPartition.pureCond_I (m : ℕ) :
    (AlgorithmPartition.pureCond m).I = ∅ := rfl
@[simp] theorem AlgorithmPartition.pureInf_I (m : ℕ) :
    (AlgorithmPartition.pureInf m).I = Finset.univ := rfl

/-- Representation of a numerical algorithm $\mathcal{A}$ with $k$ dimension parameters and $m$
outputs in the form of a $Q$-determinant $y_i = f_i$ ($i \in M$) partitioned across $(U, C, I)$. -/
structure QDeterminantRep (k m : ℕ) (B : Type*) where
  /-- Partition $(U, C, I)$ of the output indices `Fin m`. -/
  part : AlgorithmPartition m
  /-- Unconditional $Q$-terms $w^i$ for $i \in U$. -/
  uncondTerms : Fin m → UncondQTerm k B
  /-- Computable branch-count function $l(i, \bar{N})$ for $i \in C$. -/
  condLength : Fin m → ParamTuple k → ℕ
  /-- Conditional branch pairs $(u_j^i, w_j^i)$ for $i \in C$ and $j < l(i, \bar{N})$. -/
  condTerms : Fin m → ℕ → (UncondQTerm k B × UncondQTerm k B)
  /-- Conditional infinite branch pairs $(u_j^i, w_j^i)$ for $i \in I$ and $j \in \mathbb{N}$. -/
  infTerms : Fin m → ℕ → (UncondQTerm k B × UncondQTerm k B)

/-- Syntactic well-typedness of a `QDeterminantRep`: unconditional terms in $U$ are syntactically
real (`IsRealExpr`), and active conditional/infinite branches in $C$ and $I$ pair a syntactic
logical condition (`IsBoolExpr`) with a syntactic real expression (`IsRealExpr`). -/
structure QDeterminantRep.IsWellTyped {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) : Prop where
  /-- Every unconditional $Q$-term ($i \in U$) is syntactically real. -/
  uncondReal : ∀ i ∈ A.part.U, IsRealQTerm (A.uncondTerms i)
  /-- Every active finite-conditional guard ($i \in C, j < l(i, \bar{N})$) is logical. -/
  condLogical : ∀ i ∈ A.part.C, ∀ (Nbar : ParamTuple k), ∀ j < A.condLength i Nbar,
    ∀ u, (A.condTerms i j).1 Nbar = some u → u.IsBoolExpr
  /-- Every active finite-conditional value ($i \in C, j < l(i, \bar{N})$) is real. -/
  condReal : ∀ i ∈ A.part.C, ∀ (Nbar : ParamTuple k), ∀ j < A.condLength i Nbar,
    ∀ w, (A.condTerms i j).2 Nbar = some w → w.IsRealExpr
  /-- Every conditional-infinite branch guard ($i \in I, j \in \mathbb{N}$) is logical. -/
  infLogical : ∀ i ∈ A.part.I, ∀ j : ℕ, IsLogicalQTerm (A.infTerms i j).1
  /-- Every conditional-infinite branch value ($i \in I, j \in \mathbb{N}$) is real. -/
  infReal : ∀ i ∈ A.part.I, ∀ j : ℕ, IsRealQTerm (A.infTerms i j).2

/-- Direct real evaluation of output component `i : Fin m` of a `QDeterminantRep` at parameter
tuple $\bar{N}$ under variable interpretation $\sigma$. -/
noncomputable def QDeterminantRep.evalReal {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (σ : Interp B) (i : Fin m) : Option ℝ :=
  if i ∈ A.part.U then
    UncondQTerm.evalReal (A.uncondTerms i) Nbar σ
  else if i ∈ A.part.C then
    (List.finRange (A.condLength i Nbar)).findSome?
      (fun j ↦ CondQTerm.evalBranch (A.condTerms i j.val) Nbar σ)
  else
    @dite _ (∃ j : ℕ, (CondQTerm.evalBranch (A.infTerms i j) Nbar σ).isSome)
      (Classical.propDecidable _)
      (fun h ↦ CondQTerm.evalBranch
        (A.infTerms i (@Nat.find _ (Classical.decPred _) h)) Nbar σ)
      (fun _ ↦ none)

@[simp] theorem QDeterminantRep.evalReal_of_mem_U {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (σ : Interp B)
    {i : Fin m} (hiU : i ∈ A.part.U) :
    A.evalReal Nbar σ i = UncondQTerm.evalReal (A.uncondTerms i) Nbar σ := by
  simp [QDeterminantRep.evalReal, hiU]

@[simp] theorem QDeterminantRep.evalReal_of_mem_C {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (σ : Interp B)
    {i : Fin m} (hiC : i ∈ A.part.C) :
    A.evalReal Nbar σ i =
      (List.finRange (A.condLength i Nbar)).findSome?
        (fun j ↦ CondQTerm.evalBranch (A.condTerms i j.val) Nbar σ) := by
  have hiU : i ∉ A.part.U := Finset.disjoint_right.mp A.part.disjoint_UC hiC
  simp [QDeterminantRep.evalReal, hiU, hiC]

@[simp] theorem QDeterminantRep.evalReal_of_mem_I {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (σ : Interp B)
    {i : Fin m} (hiI : i ∈ A.part.I) :
    A.evalReal Nbar σ i =
      @dite _ (∃ j : ℕ, (CondQTerm.evalBranch (A.infTerms i j) Nbar σ).isSome)
        (Classical.propDecidable _)
        (fun h ↦ CondQTerm.evalBranch
          (A.infTerms i (@Nat.find _ (Classical.decPred _) h)) Nbar σ)
        (fun _ ↦ none) := by
  have hiU : i ∉ A.part.U := Finset.disjoint_right.mp A.part.disjoint_UI hiI
  have hiC : i ∉ A.part.C := Finset.disjoint_right.mp A.part.disjoint_CI hiI
  simp [QDeterminantRep.evalReal, hiU, hiC]

/-- Evaluates output component `i ∈ C` of a `QDeterminantRep` when `j₀ < condLength i Nbar` is the
unique active branch whose guard evaluates to `some true`. -/
theorem QDeterminantRep.evalReal_of_mem_C_of_unique {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (σ : Interp B)
    {i : Fin m} (hiC : i ∈ A.part.C) (j₀ : Fin (A.condLength i Nbar)) {val : ℝ}
    (hu : UncondQTerm.evalBool (A.condTerms i j₀.val).1 Nbar σ = some true)
    (hw : UncondQTerm.evalReal (A.condTerms i j₀.val).2 Nbar σ = some val)
    (hother : ∀ j : Fin (A.condLength i Nbar), j ≠ j₀ →
      UncondQTerm.evalBool (A.condTerms i j.val).1 Nbar σ ≠ some true) :
    A.evalReal Nbar σ i = some val := by
  rw [A.evalReal_of_mem_C Nbar σ hiC]
  refine list_findSome?_finRange_of_first _ j₀ (by simp [hu, hw]) ?_
  intro j hj
  exact CondQTerm.evalBranch_eq_none_of_ne_true _ Nbar σ
    (hother j (fun hEq ↦ by subst hEq; exact Nat.lt_irrefl _ hj))

/-- Evaluates output component `i ∈ C` of a `QDeterminantRep` when `j₀ < condLength i Nbar` is the
least active branch whose evaluation yields `some val`. -/
theorem QDeterminantRep.evalReal_of_mem_C_of_first {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (σ : Interp B)
    {i : Fin m} (hiC : i ∈ A.part.C) (j₀ : Fin (A.condLength i Nbar)) {val : ℝ}
    (h₀ : CondQTerm.evalBranch (A.condTerms i j₀.val) Nbar σ = some val)
    (hprev : ∀ j : Fin (A.condLength i Nbar), j.val < j₀.val →
      CondQTerm.evalBranch (A.condTerms i j.val) Nbar σ = none) :
    A.evalReal Nbar σ i = some val := by
  rw [A.evalReal_of_mem_C Nbar σ hiC]
  exact list_findSome?_finRange_of_first _ j₀ h₀ hprev

/-- Evaluates output component `i ∈ I` of a `QDeterminantRep` when `j₀ : ℕ` is the least active
branch whose evaluation yields `some val`. -/
theorem QDeterminantRep.evalReal_of_mem_I_of_first {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (σ : Interp B)
    {i : Fin m} (hiI : i ∈ A.part.I) (j₀ : ℕ) {val : ℝ}
    (h₀ : CondQTerm.evalBranch (A.infTerms i j₀) Nbar σ = some val)
    (hprev : ∀ j < j₀, CondQTerm.evalBranch (A.infTerms i j) Nbar σ = none) :
    A.evalReal Nbar σ i = some val := by
  rw [A.evalReal_of_mem_I Nbar σ hiI]
  exact nat_find_eval_eq_of_first (fun j ↦ CondQTerm.evalBranch (A.infTerms i j) Nbar σ)
    j₀ h₀ hprev

/-- Evaluates output component `i ∈ I` of a `QDeterminantRep` when `j₀ : ℕ` is the unique active
branch whose guard evaluates to `some true`. -/
theorem QDeterminantRep.evalReal_of_mem_I_of_unique {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (σ : Interp B)
    {i : Fin m} (hiI : i ∈ A.part.I) (j₀ : ℕ) {val : ℝ}
    (hu : UncondQTerm.evalBool (A.infTerms i j₀).1 Nbar σ = some true)
    (hw : UncondQTerm.evalReal (A.infTerms i j₀).2 Nbar σ = some val)
    (hother : ∀ j : ℕ, j ≠ j₀ →
      UncondQTerm.evalBool (A.infTerms i j).1 Nbar σ ≠ some true) :
    A.evalReal Nbar σ i = some val :=
  A.evalReal_of_mem_I_of_first Nbar σ hiI j₀ (by simp [hu, hw])
    (fun j hj ↦ CondQTerm.evalBranch_eq_none_of_ne_true _ Nbar σ (hother j (Nat.ne_of_lt hj)))

/-- Extracts the `QTerm k B` associated with output `i : Fin m` of a well-typed
`QDeterminantRep` at parameter specialization $\bar{N}$. -/
def QDeterminantRep.toQTerm {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (hwt : A.IsWellTyped)
    (Nbar : ParamTuple k) (i : Fin m) : QTerm k B :=
  if hiU : i ∈ A.part.U then
    .uncond (A.uncondTerms i)
  else if hiC : i ∈ A.part.C then
    .cond ⟨A.condLength i Nbar,
      fun j ↦ (fun _ ↦ (A.condTerms i j.val).1 Nbar, fun _ ↦ (A.condTerms i j.val).2 Nbar),
      fun j _ u hu ↦ hwt.condLogical i hiC Nbar j.val j.isLt u hu⟩
  else
    have hiI : i ∈ A.part.I := by
      have hcov := Finset.ext_iff.mp A.part.cover i
      simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hcov
      rcases hcov with (h | h) | h
      · exact (hiU h).elim
      · exact (hiC h).elim
      · exact h
    .condInf ⟨A.infTerms i, hwt.infLogical i hiI⟩

/-- Evaluating the extracted `QTerm` `A.toQTerm hwt Nbar i` at $\bar{N}$ under $\sigma$ agrees
with `A.evalReal Nbar σ i`. -/
theorem QDeterminantRep.toQTerm_evalReal {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (hwt : A.IsWellTyped)
    (Nbar : ParamTuple k) (σ : Interp B) (i : Fin m) :
    (A.toQTerm hwt Nbar i).evalReal Nbar σ = A.evalReal Nbar σ i := by
  unfold QDeterminantRep.toQTerm QDeterminantRep.evalReal
  by_cases hiU : i ∈ A.part.U
  · simp [hiU]
  · by_cases hiC : i ∈ A.part.C <;> simp [hiU, hiC] <;> rfl

/-- Operation count at nesting level $r$ for an optional expression (`0` when `none`). -/
def opsAtLevelOpt {B : Type*} (r : ℕ) : Option (QExpr B) → ℕ
  | some w => opsAtLevel r w | none => 0

@[simp] theorem opsAtLevelOpt_some {B : Type*} (r : ℕ) (w : QExpr B) :
    opsAtLevelOpt r (some w) = opsAtLevel r w := rfl
@[simp] theorem opsAtLevelOpt_none {B : Type*} (r : ℕ) :
    opsAtLevelOpt r (none : Option (QExpr B)) = 0 := rfl

/-- List of unconditional expressions $\{w^i(\bar{N}) \mid i \in U\}$ at $\bar{N}$. -/
def uncondExprs {k m : ℕ} {B : Type*} (A : QDeterminantRep k m B) (Nbar : ParamTuple k) :
    List (QExpr B) :=
  ((List.finRange m).filter (· ∈ A.part.U)).filterMap (fun i ↦ A.uncondTerms i Nbar)
/-- List of finite-conditional expressions at $\bar{N}$. -/
def condExprs {k m : ℕ} {B : Type*} (A : QDeterminantRep k m B) (Nbar : ParamTuple k) :
    List (QExpr B) :=
  ((List.finRange m).filter (· ∈ A.part.C)).flatMap fun i ↦
    (List.range (A.condLength i Nbar)).flatMap fun j ↦
      ((A.condTerms i j).1 Nbar).toList ++ ((A.condTerms i j).2 Nbar).toList
/-- Combined finite list of expressions from $U$ and $C$ at $\bar{N}$. -/
def finiteExprsUC {k m : ℕ} {B : Type*} (A : QDeterminantRep k m B) (Nbar : ParamTuple k) :
    List (QExpr B) := uncondExprs A Nbar ++ condExprs A Nbar

/-- The full expression set $W(\bar{N})$ of the $Q$-effective implementation of $\mathcal{A}$. -/
def exprSetWN {k m : ℕ} {B : Type*} (A : QDeterminantRep k m B) (Nbar : ParamTuple k) :
    Set (QExpr B) :=
  {w | w ∈ finiteExprsUC A Nbar} ∪
    {w | ∃ i ∈ A.part.I, ∃ j : ℕ,
      (A.infTerms i j).1 Nbar = some w ∨ (A.infTerms i j).2 Nbar = some w}

/-- When $I = \emptyset$, $W(\bar{N})$ reduces to the expressions in `finiteExprsUC A Nbar`. -/
theorem exprSetWN_of_I_empty {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (hI : A.part.I = ∅) :
    exprSetWN A Nbar = {w | w ∈ finiteExprsUC A Nbar} := by simp [exprSetWN, hI]

/-! ### Subsection 2.5: Realizable Implementation, Example 5, and Theorem 1 -/

/-- Set of distinct operation subexpressions occurring at nesting level $r$ across the entire
$Q$-effective expression set $W(\bar{N})$. -/
def opSetAtLevel {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (r : ℕ) : Set (QExpr B) :=
  {e : QExpr B | ∃ w ∈ exprSetWN A Nbar, e ∈ opSubexprsAtLevel r w}

/-- Finiteness of the set of level-$r$ operation subexpressions across $W(\bar{N})$. -/
def hasFiniteOpsAtLevel {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (r : ℕ) : Prop :=
  (opSetAtLevel A Nbar r).Finite

/-- Set of distinct operation subexpressions occurring at nesting level $r$ across all
conditional-infinite branch expressions $u_j^i(\bar{N}), w_j^i(\bar{N})$ ($i \in I, j \in
\mathbb{N}$). -/
def infOpSetAtLevel {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (r : ℕ) : Set (QExpr B) :=
  {e : QExpr B | ∃ i ∈ A.part.I, ∃ j : ℕ, ∃ w : QExpr B,
    ((A.infTerms i j).1 Nbar = some w ∨ (A.infTerms i j).2 Nbar = some w) ∧
      e ∈ opSubexprsAtLevel r w}

/-- Finiteness of the set of level-$r$ operation subexpressions across all infinite branches
$i \in I, j \in \mathbb{N}$. -/
def hasFiniteInfOpsAtLevel {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (r : ℕ) : Prop :=
  (infOpSetAtLevel A Nbar r).Finite

/-- Every level-$r$ operation in $I$ belongs to `opSetAtLevel A Nbar r`. -/
theorem infOpSetAtLevel_subset_opSetAtLevel {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (r : ℕ) :
    infOpSetAtLevel A Nbar r ⊆ opSetAtLevel A Nbar r := by
  rintro e ⟨i, hi, j, w, hbranch, he⟩
  exact ⟨w, Or.inr ⟨i, hi, j, hbranch⟩, he⟩

private theorem opSetAtLevel_eq_uc_union_inf {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (r : ℕ) :
    opSetAtLevel A Nbar r =
      {e : QExpr B | e ∈ (finiteExprsUC A Nbar).flatMap (opSubexprsAtLevel r)} ∪
        infOpSetAtLevel A Nbar r := by
  ext e
  simp only [opSetAtLevel, exprSetWN, Set.mem_ofPred_eq, Set.mem_union,
    List.mem_flatMap, infOpSetAtLevel]
  constructor
  · rintro ⟨w, hUC | ⟨i, hi, j, hbranch⟩, he⟩
    · exact Or.inl ⟨w, hUC, he⟩
    · exact Or.inr ⟨i, hi, j, w, hbranch, he⟩
  · rintro (⟨w, hUC, he⟩ | ⟨i, hi, j, w, hbranch, he⟩)
    · exact ⟨w, Or.inl hUC, he⟩
    · exact ⟨w, Or.inr ⟨i, hi, j, hbranch⟩, he⟩

/-- The finite $U \cup C$ expression list contributes only finitely many level-$r$ operations, so
realizability at $(\bar{N}, r)$ follows whenever `infOpSetAtLevel` is finite. -/
theorem hasFiniteOpsAtLevel_of_hasFiniteInfOpsAtLevel {k m : ℕ} {B : Type*}
    {A : QDeterminantRep k m B} {Nbar : ParamTuple k} {r : ℕ}
    (hInf : hasFiniteInfOpsAtLevel A Nbar r) : hasFiniteOpsAtLevel A Nbar r := by
  unfold hasFiniteOpsAtLevel
  rw [opSetAtLevel_eq_uc_union_inf]
  exact ((finiteExprsUC A Nbar).flatMap (opSubexprsAtLevel r)).finite_toSet.union hInf

/-- When $I = \emptyset$, the set `opSetAtLevel A Nbar r` of level-$r$ operations across
$W(\bar{N})$ reduces to the operations occurring in `finiteExprsUC A Nbar`. -/
theorem opSetAtLevel_of_I_empty {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) (r : ℕ) (hI : A.part.I = ∅) :
    opSetAtLevel A Nbar r =
      {e : QExpr B | e ∈ (finiteExprsUC A Nbar).flatMap (opSubexprsAtLevel r)} := by
  rw [opSetAtLevel_eq_uc_union_inf]
  have hInf : infOpSetAtLevel A Nbar r = ∅ := by
    ext e; simp [infOpSetAtLevel, hI]
  rw [hInf, Set.union_empty]

/-- The $Q$-effective implementation of $\mathcal{A}$ is realizable at $\bar{N}$ iff for every
nesting level $r \ge 1$, the set of level-$r$ operations across $W(\bar{N})$ is finite. -/
def IsRealizableFor {k m : ℕ} {B : Type*}
    (A : QDeterminantRep k m B) (Nbar : ParamTuple k) : Prop :=
  ∀ r ≥ 1, hasFiniteOpsAtLevel A Nbar r
/-- The $Q$-effective implementation of $\mathcal{A}$ is realizable for all $\bar{N}$. -/
def IsRealizable {k m : ℕ} {B : Type*} (A : QDeterminantRep k m B) : Prop :=
  ∀ Nbar : ParamTuple k, IsRealizableFor A Nbar

/-- Partial sum expression $\sum_{t=1}^{j+1} (-1)^t \frac{1}{t}$ for the alternating harmonic
series. -/
def harmonicPartialSumExpr (j : ℕ) : QExpr Unit :=
  doublingChain .add (.const 0) ((List.range (j + 1)).map fun t ↦
    let k : ℕ := t + 1
    .binary .div (.const (if k % 2 = 1 then -1 else 1)) (.const (k : ℝ)))
/-- Accuracy condition $u_j^0 = (\frac{1}{j+2} < \epsilon)$ for the alternating harmonic series. -/
def harmonicCondExpr (j : ℕ) : QExpr Unit :=
  .binary .lt (.binary .div (.const 1) (.const ((j : ℝ) + 2))) (.var ())

@[simp] theorem opsAtLevel_one_harmonicCondExpr (j : ℕ) :
    opsAtLevel 1 (harmonicCondExpr j) = 1 := rfl

/-- $Q$-determinant representation of the alternating harmonic series algorithm ($I = \{0\}$). -/
def example5HarmonicSeries : QDeterminantRep 0 1 Unit :=
  ⟨AlgorithmPartition.pureInf 1, fun _ _ ↦ none, fun _ _ ↦ 0,
   fun _ _ ↦ (fun _ ↦ none, fun _ ↦ none),
   fun _ j ↦ (fun _ ↦ some (harmonicCondExpr j), fun _ ↦ some (harmonicPartialSumExpr j))⟩

/-- The $Q$-effective implementation of the alternating harmonic series algorithm is not
realizable because infinitely many distinct level-1 divisions $\frac{1}{j+2}$ are ready
simultaneously. -/
theorem not_isRealizable_example5HarmonicSeries : ¬ IsRealizable example5HarmonicSeries := by
  intro hReal
  have hFin1 : hasFiniteOpsAtLevel example5HarmonicSeries ParamTuple.empty 1 :=
    hReal ParamTuple.empty 1 (le_refl 1)
  let divAt : ℕ → QExpr Unit := fun j ↦ .binary .div (.const 1) (.const ((j : ℝ) + 2))
  have hInj : Function.Injective divAt := by
    intro j₁ j₂ hEq
    injection hEq with _ _ hR
    injection hR with hRealEq
    have hNat : (j₁ : ℝ) = (j₂ : ℝ) := by linarith
    exact Nat.cast_injective hNat
  have hRange : Set.range divAt ⊆ opSetAtLevel example5HarmonicSeries ParamTuple.empty 1 := by
    intro e he
    apply infOpSetAtLevel_subset_opSetAtLevel
    rcases he with ⟨j, rfl⟩
    refine ⟨0, Finset.mem_univ 0, j, harmonicCondExpr j, Or.inl rfl, ?_⟩
    simp [harmonicCondExpr, divAt]
  exact Set.infinite_range_of_injective hInj (hFin1.subset hRange)

/-- First sufficient condition for realizability: $I = \emptyset$. -/
theorem isRealizable_of_I_empty {k m : ℕ} {B : Type*} {A : QDeterminantRep k m B}
    (hI : A.part.I = ∅) : IsRealizable A := by
  intro Nbar r _
  refine hasFiniteOpsAtLevel_of_hasFiniteInfOpsAtLevel ?_
  unfold hasFiniteInfOpsAtLevel infOpSetAtLevel
  simp [hI]

/-- Second sufficient condition for realizability: $I \ne \emptyset$, $N = \emptyset$ ($k = 0$),
and every nesting level $r \ge 1$ has finitely many operations in $I$. -/
theorem isRealizable_of_cond2 {m : ℕ} {B : Type*} {A : QDeterminantRep 0 m B}
    (hI : A.part.I.Nonempty) (hFin : ∀ r ≥ 1, hasFiniteInfOpsAtLevel A ParamTuple.empty r) :
    IsRealizable A := by
  rcases A.part.I.eq_empty_or_nonempty with hEmpty | _
  · exact (hI.ne_empty hEmpty).elim
  · intro Nbar r hr
    rw [ParamTuple.eq_of_zero Nbar ParamTuple.empty]
    exact hasFiniteOpsAtLevel_of_hasFiniteInfOpsAtLevel (hFin r hr)

/-- Third sufficient condition for realizability: $I \ne \emptyset$, $N \ne \emptyset$ ($k > 0$),
and for every $\bar{N}$ and $r \ge 1$ there are finitely many level-$r$ operations in $I$. -/
theorem isRealizable_of_cond3 {k m : ℕ} {B : Type*} {A : QDeterminantRep k m B}
    (hk : 0 < k) (hI : A.part.I.Nonempty)
    (hFin : ∀ Nbar r, 1 ≤ r → hasFiniteInfOpsAtLevel A Nbar r) : IsRealizable A := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · exact (Nat.lt_irrefl 0 hk).elim
  · rcases A.part.I.eq_empty_or_nonempty with hEmpty | _
    · exact (hI.ne_empty hEmpty).elim
    · intro Nbar r hr
      exact hasFiniteOpsAtLevel_of_hasFiniteInfOpsAtLevel (hFin Nbar r hr)

/-- Theorem 1 (`\label{th:real}`): the $Q$-effective implementation of $\mathcal{A}$ is
realizable whenever: (1) $I = \emptyset$, or (2) $N = \emptyset$ ($k = 0$), $I \ne \emptyset$,
and level-$r$ operations in $I$ are finite for all $r \ge 1$, or (3) $N \ne \emptyset$ ($k > 0$),
$I \ne \emptyset$, and level-$r$ operations in $I$ are finite for all $\bar{N}$ and $r \ge 1$. -/
theorem theorem1_realizable {k m : ℕ} {B : Type*} (A : QDeterminantRep k m B)
    (h : A.part.I = ∅ ∨
      (∃ hk : k = 0, A.part.I.Nonempty ∧
        ∀ r ≥ 1, hasFiniteInfOpsAtLevel A (hk ▸ ParamTuple.empty) r) ∨
      (0 < k ∧ A.part.I.Nonempty ∧
        ∀ Nbar r, 1 ≤ r → hasFiniteInfOpsAtLevel A Nbar r)) :
    IsRealizable A := by
  rcases h with h1 | ⟨hk, hI, hFin⟩ | ⟨hk, hI, hFin⟩
  · exact isRealizable_of_I_empty h1
  · subst hk; exact isRealizable_of_cond2 hI hFin
  · exact isRealizable_of_cond3 hk hI hFin

end Papers.arxiv_2207_11915

end
