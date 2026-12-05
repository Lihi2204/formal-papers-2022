module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Allen Alexander,
   "Formal differential variables and an abstract chain rule", arXiv:2211.04578,
   https://arxiv.org/abs/2211.04578, ACMS Conference Proceedings 2022.
   Original paper copyright (c) 2022 Samuel Allen Alexander, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated, repaired where necessary, and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Union

import Mathlib.Algebra.BigOperators.Fin

/-!
# Differential Calculus Terms: Core Definitions and Basic API

This module defines the variables, formal terms, assignments, semantic evaluation, free variables,
subterms, semantic equivalence, and ordered free variables from Section 5 of Samuel Allen Alexander,
*Formal differential variables and an abstract chain rule* (`arXiv:2211.04578`, `faa.tex:354-558`).

## Main declarations

- `Papers.arxiv_2211_04578.Var`: inductive type of precalculus variables $x_n$ and differential
  variables $dv$, with iterated operator `Var.dPow`, `Var.order`, `Var.baseIndex`,
  `Var.isPrecalc`, and canonical lexicographic `LinearOrder Var`.
- `Papers.arxiv_2211_04578.Term`: inductive grammar of differential terms built from variables,
  real constant symbols, and $n$-ary function applications ($n > 0$), together with arithmetic
  helpers (`Term.app1`, `Term.app2`, `Term.add`, `Term.mul`, `Term.sumList`, `Term.sum`,
  `Term.prodList`, `Term.prod`).
- `Papers.arxiv_2211_04578.Assignment`, `Papers.arxiv_2211_04578.Term.eval`: variable
  assignments $s : \mathscr{V} \to \mathbb{R}$ and term interpretation $T^s$.
- `Papers.arxiv_2211_04578.Term.fv`, `Papers.arxiv_2211_04578.Term.subterms`,
  `Papers.arxiv_2211_04578.Term.SemanticEquiv` (`≡ₜ`), `Papers.arxiv_2211_04578.Term.ofv`:
  free variables, subterm lists, semantic equivalence, and ordered free variables $\mathrm{OFV}(T)$.
-/

public section

namespace Papers.arxiv_2211_04578

/-- Variables of differential calculus: countably infinitely many precalculus variables
`precalc n` ($x_n$) closed inductively under formal differentiation `diff v` ($dv$). -/
inductive Var : Type where
  | precalc : ℕ → Var
  | diff : Var → Var
  deriving DecidableEq, Repr

namespace Var

/-- Iterated formal differential $d^n v$ on variables, with $d^0 v = v$ and
$d^{n+1} v = d(d^n v)$. -/
@[expose] def dPow : ℕ → Var → Var
  | 0, v => v
  | n + 1, v => .diff (dPow n v)

@[simp]
lemma dPow_zero (v : Var) : dPow 0 v = v := rfl

@[simp]
lemma dPow_succ (n : ℕ) (v : Var) : dPow (n + 1) v = .diff (dPow n v) := rfl

/-- Iterated formal differential $d^n v$ adds under composition, $d^{m+n} v = d^m(d^n v)$. -/
lemma dPow_add (m n : ℕ) (v : Var) : dPow (m + n) v = dPow m (dPow n v) := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, ih]

/-- Differential order of a variable (`0` for precalculus variables, `k + 1` for `diff v`). -/
def order : Var → ℕ
  | .precalc _ => 0
  | .diff v => v.order + 1

@[simp]
lemma order_precalc (n : ℕ) : (precalc n).order = 0 := by simp [order]

@[simp]
lemma order_diff (v : Var) : v.diff.order = v.order + 1 := by simp [order]

@[simp]
lemma order_dPow (n : ℕ) (v : Var) : (dPow n v).order = n + v.order := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [dPow_succ, order_diff, ih]
    omega

/-- Underlying precalculus variable index $i$ of $d^n x_i$. -/
def baseIndex : Var → ℕ
  | .precalc n => n
  | .diff v => v.baseIndex

@[simp]
lemma baseIndex_precalc (n : ℕ) : (precalc n).baseIndex = n := by simp [baseIndex]

@[simp]
lemma baseIndex_diff (v : Var) : v.diff.baseIndex = v.baseIndex := by simp [baseIndex]

@[simp]
lemma baseIndex_dPow (n : ℕ) (v : Var) : (dPow n v).baseIndex = v.baseIndex := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Predicate characterizing precalculus variables (those not of the form $dv$). -/
def isPrecalc (v : Var) : Prop := ∃ n : ℕ, v = precalc n

lemma isPrecalc_def (v : Var) : v.isPrecalc ↔ ∃ n : ℕ, v = precalc n := by rw [isPrecalc]

@[simp]
lemma isPrecalc_precalc (n : ℕ) : (precalc n).isPrecalc := ⟨n, rfl⟩

@[simp]
lemma not_isPrecalc_diff (v : Var) : ¬ v.diff.isPrecalc := by
  rintro ⟨n, h⟩
  cases h

lemma isPrecalc_iff_order_eq_zero {v : Var} : v.isPrecalc ↔ v.order = 0 := by
  cases v with
  | precalc n => simp [isPrecalc]
  | diff v => simp [isPrecalc]

/-- Every variable equals $d^m x_i$ for its order $m$ and base index $i$. -/
theorem eq_dPow_precalc (v : Var) : v = dPow v.order (precalc v.baseIndex) := by
  induction v with
  | precalc n => simp
  | diff v ih =>
    conv_lhs => rw [ih]
    simp

/-- Two variables with equal differential order and equal base index are identical. -/
theorem ext_order_baseIndex {v w : Var} (ho : v.order = w.order)
    (hb : v.baseIndex = w.baseIndex) : v = w := by
  rw [eq_dPow_precalc v, eq_dPow_precalc w, ho, hb]

/-- Canonical lexicographic order on `Var` by `(order, baseIndex)`:
$d^n x_i \le d^m x_j \iff n < m \lor (n = m \land i \le j)$. -/
instance instLinearOrderVar : LinearOrder Var where
  le v w := v.order < w.order ∨ (v.order = w.order ∧ v.baseIndex ≤ w.baseIndex)
  lt v w := v.order < w.order ∨ (v.order = w.order ∧ v.baseIndex < w.baseIndex)
  le_refl v := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b c hab hbc := by
    rcases hab with hab | ⟨hab1, hab2⟩ <;> rcases hbc with hbc | ⟨hbc1, hbc2⟩
    · exact Or.inl (hab.trans hbc)
    · exact Or.inl (hbc1 ▸ hab)
    · exact Or.inl (hab1.symm ▸ hbc)
    · exact Or.inr ⟨hab1.trans hbc1, hab2.trans hbc2⟩
  lt_iff_le_not_ge a b := by
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact ⟨Or.inl h, fun hba ↦ by
          rcases hba with hba | ⟨hba1, _⟩ <;> omega⟩
      · exact ⟨Or.inr ⟨h1, h2.le⟩, fun hba ↦ by
          rcases hba with hba | ⟨_, hba2⟩ <;> omega⟩
    · rintro ⟨hab, hnba⟩
      rcases hab with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨h1, lt_of_le_of_ne h2 fun heq ↦ hnba ?_⟩
        exact Or.inr ⟨h1.symm, heq.symm.le⟩
  le_antisymm a b hab hba := by
    rcases hab with h | ⟨h1, h2⟩
    · rcases hba with h' | ⟨h1', _⟩ <;> omega
    · rcases hba with h' | ⟨_, h2'⟩
      · omega
      · exact ext_order_baseIndex h1 (le_antisymm h2 h2')
  le_total a b := by
    rcases lt_trichotomy a.order b.order with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.baseIndex b.baseIndex with hb | hb
      · exact Or.inl (Or.inr ⟨h, hb⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hb⟩)
    · exact Or.inr (Or.inl h)
  toDecidableLE a b := inferInstanceAs (Decidable (_ ∨ _))

lemma le_def (v w : Var) :
    v ≤ w ↔ v.order < w.order ∨ (v.order = w.order ∧ v.baseIndex ≤ w.baseIndex) := by
  change (v.order < w.order ∨ (v.order = w.order ∧ v.baseIndex ≤ w.baseIndex)) ↔ _
  rfl

lemma lt_def (v w : Var) :
    v < w ↔ v.order < w.order ∨ (v.order = w.order ∧ v.baseIndex < w.baseIndex) := by
  change (v.order < w.order ∨ (v.order = w.order ∧ v.baseIndex < w.baseIndex)) ↔ _
  rfl

end Var

/-- Formal terms of differential calculus: variables, real constant symbols $\overline{r}$, and
applications $\overline{f}(U_1, \dots, U_n)$ of $n$-ary functions ($n > 0$). -/
inductive Term : Type where
  | var : Var → Term
  | const : ℝ → Term
  | app : (n : ℕ) → 0 < n → ((Fin n → ℝ) → ℝ) → (Fin n → Term) → Term

/-- Variable assignments $s : \mathscr{V} \to \mathbb{R}$. -/
abbrev Assignment := Var → ℝ

namespace Term

/-- Binary addition function on `Fin 2 → ℝ`. -/
def addFn (x : Fin 2 → ℝ) : ℝ := x 0 + x 1

lemma addFn_def : addFn = fun x : Fin 2 → ℝ ↦ x 0 + x 1 := by
  funext x
  rw [addFn]

/-- Binary multiplication function on `Fin 2 → ℝ`. -/
def mulFn (x : Fin 2 → ℝ) : ℝ := x 0 * x 1

lemma mulFn_def : mulFn = fun x : Fin 2 → ℝ ↦ x 0 * x 1 := by
  funext x
  rw [mulFn]

/-- Unary function-symbol application $\overline{f}(T)$. -/
def app1 (f : ℝ → ℝ) (t : Term) : Term :=
  .app 1 Nat.zero_lt_one (fun x ↦ f (x 0)) (fun _ ↦ t)

lemma app1_def (f : ℝ → ℝ) (t : Term) :
    app1 f t = .app 1 Nat.zero_lt_one (fun x ↦ f (x 0)) (fun _ ↦ t) := by
  rw [app1]

/-- Binary function-symbol application $\overline{f}(T_1, T_2)$. -/
def app2 (f : ℝ → ℝ → ℝ) (t₁ t₂ : Term) : Term :=
  .app 2 Nat.zero_lt_two (fun x ↦ f (x 0) (x 1)) ![t₁, t₂]

lemma app2_def (f : ℝ → ℝ → ℝ) (t₁ t₂ : Term) :
    app2 f t₁ t₂ = .app 2 Nat.zero_lt_two (fun x ↦ f (x 0) (x 1)) ![t₁, t₂] := by
  rw [app2]

/-- Syntactic term addition $T_1 + T_2$. -/
def add (t₁ t₂ : Term) : Term :=
  .app 2 Nat.zero_lt_two addFn ![t₁, t₂]

lemma add_def (t₁ t₂ : Term) :
    add t₁ t₂ = .app 2 Nat.zero_lt_two addFn ![t₁, t₂] := by
  rw [add]

/-- Syntactic term multiplication $T_1 \cdot T_2$. -/
def mul (t₁ t₂ : Term) : Term :=
  .app 2 Nat.zero_lt_two mulFn ![t₁, t₂]

lemma mul_def (t₁ t₂ : Term) :
    mul t₁ t₂ = .app 2 Nat.zero_lt_two mulFn ![t₁, t₂] := by
  rw [mul]

/-- Shorthand for finite summation of a list of terms (returning `const 0` for `[]` and `t` for
`[t]`). -/
def sumList : List Term → Term
  | [] => .const 0
  | [t] => t
  | t :: ts => add t (sumList ts)

@[simp]
lemma sumList_nil : sumList [] = .const 0 := by simp [sumList]

@[simp]
lemma sumList_singleton (t : Term) : sumList [t] = t := by simp [sumList]

@[simp]
lemma sumList_cons_cons (t u : Term) (us : List Term) :
    sumList (t :: u :: us) = add t (sumList (u :: us)) := by simp [sumList]

/-- Shorthand for finite summation $\sum_{i=1}^m T_i$ indexed by `Fin m`. -/
def sum (m : ℕ) (Ts : Fin m → Term) : Term :=
  sumList (List.ofFn Ts)

lemma sum_def (m : ℕ) (Ts : Fin m → Term) : sum m Ts = sumList (List.ofFn Ts) := by
  rw [sum]

/-- Shorthand for finite product of a list of terms (returning `const 1` for `[]` and `t` for
`[t]`). -/
def prodList : List Term → Term
  | [] => .const 1
  | [t] => t
  | t :: ts => mul t (prodList ts)

@[simp]
lemma prodList_nil : prodList [] = .const 1 := by simp [prodList]

@[simp]
lemma prodList_singleton (t : Term) : prodList [t] = t := by simp [prodList]

@[simp]
lemma prodList_cons_cons (t u : Term) (us : List Term) :
    prodList (t :: u :: us) = mul t (prodList (u :: us)) := by simp [prodList]

/-- Shorthand for finite product $\prod_{i=1}^m T_i$ indexed by `Fin m`. -/
def prod (m : ℕ) (Ts : Fin m → Term) : Term :=
  prodList (List.ofFn Ts)

lemma prod_def (m : ℕ) (Ts : Fin m → Term) : prod m Ts = prodList (List.ofFn Ts) := by
  rw [prod]

/-- Interpretation $T^s \in \mathbb{R}$ of a term $T$ under an assignment $s$. -/
noncomputable def eval : Term → Assignment → ℝ
  | .var v, s => s v
  | .const r, _ => r
  | .app _ _ f args, s => f (fun i ↦ eval (args i) s)

@[simp]
lemma eval_var (v : Var) (s : Assignment) : (var v).eval s = s v := by simp [eval]

@[simp]
lemma eval_const (r : ℝ) (s : Assignment) : (const r).eval s = r := by simp [eval]

@[simp]
lemma eval_app (n : ℕ) (hn : 0 < n) (f : (Fin n → ℝ) → ℝ) (args : Fin n → Term)
    (s : Assignment) :
    (app n hn f args).eval s = f (fun i ↦ (args i).eval s) := by
  simp [eval]

@[simp]
lemma eval_app1 (f : ℝ → ℝ) (t : Term) (s : Assignment) :
    (app1 f t).eval s = f (t.eval s) := by
  simp [app1]

@[simp]
lemma eval_app2 (f : ℝ → ℝ → ℝ) (t₁ t₂ : Term) (s : Assignment) :
    (app2 f t₁ t₂).eval s = f (t₁.eval s) (t₂.eval s) := by
  simp [app2]

@[simp]
lemma eval_add (t₁ t₂ : Term) (s : Assignment) :
    (add t₁ t₂).eval s = t₁.eval s + t₂.eval s := by
  simp [add, addFn]

@[simp]
lemma eval_mul (t₁ t₂ : Term) (s : Assignment) :
    (mul t₁ t₂).eval s = t₁.eval s * t₂.eval s := by
  simp [mul, mulFn]

@[simp]
lemma eval_sumList (L : List Term) (s : Assignment) :
    (sumList L).eval s = (L.map (fun t ↦ t.eval s)).sum := by
  induction L with
  | nil => simp [sumList]
  | cons t ts ih =>
    cases ts with
    | nil => simp [sumList]
    | cons u us =>
      change t.eval s + (sumList (u :: us)).eval s = t.eval s + ((u :: us).map (eval · s)).sum
      rw [ih]

@[simp]
lemma eval_sum (m : ℕ) (Ts : Fin m → Term) (s : Assignment) :
    (sum m Ts).eval s = ∑ i : Fin m, (Ts i).eval s := by
  simp [sum, Fin.sum_ofFn]

@[simp]
lemma eval_prodList (L : List Term) (s : Assignment) :
    (prodList L).eval s = (L.map (fun t ↦ t.eval s)).prod := by
  induction L with
  | nil => simp [prodList]
  | cons t ts ih =>
    cases ts with
    | nil => simp [prodList]
    | cons u us =>
      change t.eval s * (prodList (u :: us)).eval s = t.eval s * ((u :: us).map (eval · s)).prod
      rw [ih]

@[simp]
lemma eval_prod (m : ℕ) (Ts : Fin m → Term) (s : Assignment) :
    (prod m Ts).eval s = ∏ i : Fin m, (Ts i).eval s := by
  simp [prod, Fin.prod_ofFn]

/-- Finite set of free variables $\mathrm{FV}(T)$ of a term $T$. -/
def fv : Term → Finset Var
  | .var v => {v}
  | .const _ => ∅
  | .app _ _ _ args => Finset.univ.biUnion fun i ↦ fv (args i)

@[simp]
lemma fv_var (v : Var) : (var v).fv = {v} := by simp [fv]

@[simp]
lemma fv_const (r : ℝ) : (const r).fv = ∅ := by simp [fv]

@[simp]
lemma fv_app (n : ℕ) (hn : 0 < n) (f : (Fin n → ℝ) → ℝ) (args : Fin n → Term) :
    (app n hn f args).fv = Finset.univ.biUnion (fun i ↦ (args i).fv) := by
  simp [fv]

@[simp]
lemma fv_app1 (f : ℝ → ℝ) (t : Term) : (app1 f t).fv = t.fv := by
  simp [app1]

@[simp]
lemma fv_app2 (f : ℝ → ℝ → ℝ) (t₁ t₂ : Term) : (app2 f t₁ t₂).fv = t₁.fv ∪ t₂.fv := by
  ext v
  simp [app2]

@[simp]
lemma fv_add (t₁ t₂ : Term) : (add t₁ t₂).fv = t₁.fv ∪ t₂.fv := by
  ext v
  simp [add]

@[simp]
lemma fv_mul (t₁ t₂ : Term) : (mul t₁ t₂).fv = t₁.fv ∪ t₂.fv := by
  ext v
  simp [mul]

/-- List of all subterms of a term $T$ (including $T$ itself). -/
def subterms : Term → List Term
  | .var v => [.var v]
  | .const r => [.const r]
  | .app n hn f args =>
    (.app n hn f args) :: (List.ofFn fun i ↦ subterms (args i)).flatten

@[simp]
lemma subterms_var (v : Var) : (var v).subterms = [.var v] := by simp [subterms]

@[simp]
lemma subterms_const (r : ℝ) : (const r).subterms = [.const r] := by simp [subterms]

/-- Every term belongs to its own subterm list. -/
lemma self_mem_subterms (T : Term) : T ∈ T.subterms := by
  cases T <;> simp [subterms]

/-- Subterms of an argument are subterms of the function application. -/
lemma mem_subterms_app_of_mem {n : ℕ} {hn : 0 < n} {f : (Fin n → ℝ) → ℝ}
    {args : Fin n → Term} {i : Fin n} {U : Term} (hU : U ∈ (args i).subterms) :
    U ∈ (Term.app n hn f args).subterms := by
  simp only [subterms, List.mem_cons, List.mem_flatten, List.mem_ofFn]
  right
  exact ⟨(args i).subterms, ⟨i, rfl⟩, hU⟩

/-- Characterization of subterms of a function application. -/
lemma mem_subterms_app_iff {n : ℕ} {hn : 0 < n} {f : (Fin n → ℝ) → ℝ}
    {args : Fin n → Term} {U : Term} :
    U ∈ (Term.app n hn f args).subterms ↔
      U = Term.app n hn f args ∨ ∃ i : Fin n, U ∈ (args i).subterms := by
  simp only [subterms, List.mem_cons, List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro (rfl | ⟨L, ⟨i, rfl⟩, hU⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, hU⟩
  · rintro (rfl | ⟨i, hU⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨(args i).subterms, ⟨i, rfl⟩, hU⟩

/-- Semantic equivalence $T \equiv U$: $T^s = U^s$ for every assignment $s$. -/
@[expose] def SemanticEquiv (T U : Term) : Prop := ∀ s : Assignment, T.eval s = U.eval s

@[inherit_doc]
scoped infix:50 " ≡ₜ " => SemanticEquiv

lemma semanticEquiv_def (T U : Term) : (T ≡ₜ U) ↔ ∀ s : Assignment, T.eval s = U.eval s :=
  Iff.rfl

/-- Ordered free variables $\mathrm{OFV}(T)$: the deduplicated list of `T.fv` sorted by the
canonical lexicographic order `(order, baseIndex)` on `Var`. -/
def ofv (T : Term) : List Var :=
  T.fv.sort (· ≤ ·)

lemma ofv_def (T : Term) : T.ofv = T.fv.sort (· ≤ ·) := by rw [ofv]

/-- Ordered free variables contain no duplicates. -/
lemma ofv_nodup (T : Term) : T.ofv.Nodup :=
  T.fv.sort_nodup (· ≤ ·)

@[simp]
lemma mem_ofv_iff (T : Term) (v : Var) : v ∈ T.ofv ↔ v ∈ T.fv :=
  Finset.mem_sort (· ≤ ·)

/-- Ordered free variables are strictly increasing in the canonical order on `Var`. -/
lemma ofv_pairwise_lt (T : Term) : T.ofv.Pairwise (· < ·) := by
  have hle : T.ofv.Pairwise (· ≤ ·) := T.fv.pairwise_sort (· ≤ ·)
  exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
      ((List.pairwise_iff_getElem.mp (ofv_nodup T)) i j hi hj hij))

@[simp]
lemma ofv_eq_nil_iff (T : Term) : T.ofv = [] ↔ T.fv = ∅ := by
  rw [← List.length_eq_zero_iff, ofv_def, Finset.length_sort, Finset.card_eq_zero]

lemma ofv_length_pos_iff (T : Term) : 0 < T.ofv.length ↔ T.fv ≠ ∅ := by
  rw [List.length_pos_iff_ne_nil, ne_eq, ofv_eq_nil_iff]

/-- If `T.fv` is nonempty, `T.ofv` has positive length. -/
lemma ofv_length_pos {T : Term} (h : T.fv ≠ ∅) : 0 < T.ofv.length :=
  (ofv_length_pos_iff T).mpr h

end Term

end Papers.arxiv_2211_04578
