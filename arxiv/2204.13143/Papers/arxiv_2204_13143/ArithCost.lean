module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Miller Hillberg, Erik Krohn, Alex
   Pahlow, "On the Complexity of Half-Guarding Monotone Polygons", arXiv:2204.13143,
   https://arxiv.org/abs/2204.13143. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13143.SlidingAnalysis

/-!
# Real-RAM Arithmetic Cost Model and Geometric Subroutines (`arXiv:2204.13143`)

Defines the Real-RAM arithmetic operation counter `ArithResult` (counting every `+`, `-`,
`*`, `/`, negation, `<`, `≤`, `=`, `min`, `max` on `ℝ`) together with cost-instrumented list
combinators and the geometric Real-RAM subroutines (`evalPLCost`, `rayHeightAtCost`,
`visLowerBoundCost`, `visUpperBoundCost`, `guardEdgeIntervalCost`,
`rightmostContigSeenCost`, `sortRealListCost`) used in `RealRamCost.lean` for Theorem 4.

## Main definitions

* `Papers.arxiv_2204_13143.ArithResult`: value paired with Real-RAM operation count.
* `Papers.arxiv_2204_13143.guardEdgeIntervalCost`, `rightmostContigSeenCost`,
  `sortRealListCost`: instrumented Real-RAM geometric subroutines.

## Main results

* `Papers.arxiv_2204_13143.rightmostContigSeenCost_val`
* `Papers.arxiv_2204_13143.rightmostContigSeenCost_ops_le`
-/

public section

namespace Papers.arxiv_2204_13143

/-! ### Real-RAM Arithmetic Cost Monad and List Combinators -/

/-- Result of a Real-RAM computation returning `val : α` after performing `ops` elementary
real arithmetic operations (`+`, `-`, `*`, `/`, negation) and comparisons (`<`, `≤`, `=`,
`min`, `max`). -/
@[ext]
structure ArithResult (α : Type*) where
  /-- Computed output value. -/
  val : α
  /-- Number of elementary Real-RAM arithmetic/comparison operations executed. -/
  ops : ℕ

namespace ArithResult

/-- Return a value using zero Real-RAM operations. -/
@[expose] def ret {α : Type*} (a : α) : ArithResult α := ⟨a, 0⟩

/-- Sequential composition accumulating Real-RAM operation counts. -/
@[expose] def seq {α β : Type*} (r : ArithResult α) (f : α → ArithResult β) : ArithResult β :=
  let s := f r.val
  ⟨s.val, r.ops + s.ops⟩

@[simp] theorem ret_val {α : Type*} (a : α) : (ret a).val = a := rfl
@[simp] theorem ret_ops {α : Type*} (a : α) : (ret a).ops = 0 := rfl
@[simp] theorem seq_val {α β : Type*} (r : ArithResult α) (f : α → ArithResult β) :
    (seq r f).val = (f r.val).val := rfl
@[simp] theorem seq_ops {α β : Type*} (r : ArithResult α) (f : α → ArithResult β) :
    (seq r f).ops = r.ops + (f r.val).ops := rfl

@[simp] theorem val_ite {α : Type*} (p : Prop) [Decidable p] (a b : ArithResult α) :
    (if p then a else b).val = if p then a.val else b.val := by split_ifs <;> rfl

@[simp] theorem ops_ite {α : Type*} (p : Prop) [Decidable p] (a b : ArithResult α) :
    (if p then a else b).ops = if p then a.ops else b.ops := by split_ifs <;> rfl

/-- Charge one Real-RAM addition. -/
@[expose] noncomputable def rAdd (a b : ℝ) : ArithResult ℝ := ⟨a + b, 1⟩
/-- Charge one Real-RAM subtraction. -/
@[expose] noncomputable def rSub (a b : ℝ) : ArithResult ℝ := ⟨a - b, 1⟩
/-- Charge one Real-RAM multiplication. -/
@[expose] noncomputable def rMul (a b : ℝ) : ArithResult ℝ := ⟨a * b, 1⟩
/-- Charge one Real-RAM division. -/
@[expose] noncomputable def rDiv (a b : ℝ) : ArithResult ℝ := ⟨a / b, 1⟩
/-- Charge one Real-RAM negation. -/
@[expose] noncomputable def rNeg (a : ℝ) : ArithResult ℝ := ⟨-a, 1⟩
/-- Charge one Real-RAM `≤` comparison. -/
@[expose] noncomputable def rLe (a b : ℝ) : ArithResult Bool := ⟨decide (a ≤ b), 1⟩
/-- Charge one Real-RAM `<` comparison. -/
@[expose] noncomputable def rLt (a b : ℝ) : ArithResult Bool := ⟨decide (a < b), 1⟩
/-- Charge one Real-RAM `=` comparison. -/
@[expose] noncomputable def rEq (a b : ℝ) : ArithResult Bool := ⟨decide (a = b), 1⟩
/-- Charge one Real-RAM `min` comparison. -/
@[expose] noncomputable def rMin (a b : ℝ) : ArithResult ℝ := ⟨min a b, 1⟩
/-- Charge one Real-RAM `max` comparison. -/
@[expose] noncomputable def rMax (a b : ℝ) : ArithResult ℝ := ⟨max a b, 1⟩

@[simp] theorem rAdd_val (a b : ℝ) : (rAdd a b).val = a + b := rfl
@[simp] theorem rAdd_ops (a b : ℝ) : (rAdd a b).ops = 1 := rfl
@[simp] theorem rSub_val (a b : ℝ) : (rSub a b).val = a - b := rfl
@[simp] theorem rSub_ops (a b : ℝ) : (rSub a b).ops = 1 := rfl
@[simp] theorem rMul_val (a b : ℝ) : (rMul a b).val = a * b := rfl
@[simp] theorem rMul_ops (a b : ℝ) : (rMul a b).ops = 1 := rfl
@[simp] theorem rDiv_val (a b : ℝ) : (rDiv a b).val = a / b := rfl
@[simp] theorem rDiv_ops (a b : ℝ) : (rDiv a b).ops = 1 := rfl
@[simp] theorem rNeg_val (a : ℝ) : (rNeg a).val = -a := rfl
@[simp] theorem rNeg_ops (a : ℝ) : (rNeg a).ops = 1 := rfl
@[simp] theorem rLe_val (a b : ℝ) : (rLe a b).val = decide (a ≤ b) := rfl
@[simp] theorem rLe_ops (a b : ℝ) : (rLe a b).ops = 1 := rfl
@[simp] theorem rLt_val (a b : ℝ) : (rLt a b).val = decide (a < b) := rfl
@[simp] theorem rLt_ops (a b : ℝ) : (rLt a b).ops = 1 := rfl
@[simp] theorem rEq_val (a b : ℝ) : (rEq a b).val = decide (a = b) := rfl
@[simp] theorem rEq_ops (a b : ℝ) : (rEq a b).ops = 1 := rfl
@[simp] theorem rMin_val (a b : ℝ) : (rMin a b).val = min a b := rfl
@[simp] theorem rMin_ops (a b : ℝ) : (rMin a b).ops = 1 := rfl
@[simp] theorem rMax_val (a b : ℝ) : (rMax a b).val = max a b := rfl
@[simp] theorem rMax_ops (a b : ℝ) : (rMax a b).ops = 1 := rfl

/-- Cost-instrumented left fold over a list. -/
@[expose] def foldl {α β : Type*} (f : β → α → ArithResult β) : List α → β → ArithResult β
  | [], b => ret b
  | a :: tl, b => seq (f b a) (foldl f tl)

/-- Cost-instrumented `List.map`. -/
@[expose] def mapList {α β : Type*} (f : α → ArithResult β) : List α → ArithResult (List β)
  | [] => ret []
  | a :: tl => seq (f a) fun b ↦ seq (mapList f tl) fun bs ↦ ret (b :: bs)

/-- Cost-instrumented `List.flatMap`. -/
@[expose] def flatMapList {α β : Type*} (f : α → ArithResult (List β)) :
    List α → ArithResult (List β)
  | [] => ret []
  | a :: tl => seq (f a) fun bs ↦ seq (flatMapList f tl) fun rest ↦ ret (bs ++ rest)

/-- Cost-instrumented `List.filter`. -/
@[expose] def filterList {α : Type*} (p : α → ArithResult Bool) : List α → ArithResult (List α)
  | [] => ret []
  | a :: tl => seq (p a) fun b ↦ seq (filterList p tl) fun rest ↦
      ret (if b then a :: rest else rest)

/-- Cost-instrumented `List.filterMap`. -/
@[expose] def filterMapList {α β : Type*} (f : α → ArithResult (Option β)) :
    List α → ArithResult (List β)
  | [] => ret []
  | a :: tl => seq (f a) fun ob ↦ seq (filterMapList f tl) fun rest ↦
      ret (match ob with | some b => b :: rest | none => rest)

/-- Cost-instrumented short-circuiting `List.all`. -/
@[expose] def allList {α : Type*} (p : α → ArithResult Bool) : List α → ArithResult Bool
  | [] => ret true
  | a :: tl => seq (p a) fun b ↦ if b then allList p tl else ret false

/-- Cost-instrumented short-circuiting `List.find?`. -/
@[expose] def findList {α : Type*} (p : α → ArithResult Bool) : List α → ArithResult (Option α)
  | [] => ret none
  | a :: tl => seq (p a) fun b ↦ if b then ret (some a) else findList p tl

/-- Cost-instrumented `k`-fold iteration `f^[k] init`. -/
@[expose] def iterate {α : Type*} (f : α → ArithResult α) : ℕ → α → ArithResult α
  | 0, a => ret a
  | k + 1, a => seq (f a) (iterate f k)

theorem foldl_val {α β : Type*} (f : β → α → ArithResult β) (l : List α) (b : β) :
    (foldl f l b).val = l.foldl (fun acc a ↦ (f acc a).val) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a tl ih => simpa [foldl] using ih (f b a).val

theorem foldl_ops_le {α β : Type*} (f : β → α → ArithResult β) (l : List α) (b : β) {M : ℕ}
    (hM : ∀ acc, ∀ a ∈ l, (f acc a).ops ≤ M) :
    (foldl f l b).ops ≤ l.length * M := by
  induction l generalizing b with
  | nil => simp [foldl]
  | cons a tl ih =>
    have h1 := hM b a (by simp)
    have h2 := ih (f b a).val (fun acc x hx ↦ hM acc x (List.mem_cons_of_mem a hx))
    simp only [foldl, seq_ops, List.length_cons]
    nlinarith

theorem mapList_val {α β : Type*} (f : α → ArithResult β) (l : List α) :
    (mapList f l).val = l.map (fun a ↦ (f a).val) := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [mapList, ih]

theorem mapList_ops_le {α β : Type*} (f : α → ArithResult β) (l : List α) {M : ℕ}
    (hM : ∀ a ∈ l, (f a).ops ≤ M) :
    (mapList f l).ops ≤ l.length * M := by
  induction l with
  | nil => simp [mapList]
  | cons a tl ih =>
    have h1 := hM a (by simp)
    have h2 := ih (fun x hx ↦ hM x (List.mem_cons_of_mem a hx))
    simp only [mapList, seq_ops, ret_ops, List.length_cons, add_zero]
    nlinarith

theorem flatMapList_val {α β : Type*} (f : α → ArithResult (List β)) (l : List α) :
    (flatMapList f l).val = l.flatMap (fun a ↦ (f a).val) := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [flatMapList, ih]

theorem flatMapList_ops_le {α β : Type*} (f : α → ArithResult (List β)) (l : List α) {M : ℕ}
    (hM : ∀ a ∈ l, (f a).ops ≤ M) :
    (flatMapList f l).ops ≤ l.length * M := by
  induction l with
  | nil => simp [flatMapList]
  | cons a tl ih =>
    have h1 := hM a (by simp)
    have h2 := ih (fun x hx ↦ hM x (List.mem_cons_of_mem a hx))
    simp only [flatMapList, seq_ops, ret_ops, List.length_cons, add_zero]
    nlinarith

theorem filterList_val {α : Type*} (p : α → ArithResult Bool) (l : List α) :
    (filterList p l).val = l.filter (fun a ↦ (p a).val) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [filterList, seq_val, ret_val, List.filter_cons, ih]

theorem filterList_ops_le {α : Type*} (p : α → ArithResult Bool) (l : List α) {M : ℕ}
    (hM : ∀ a ∈ l, (p a).ops ≤ M) :
    (filterList p l).ops ≤ l.length * M := by
  induction l with
  | nil => simp [filterList]
  | cons a tl ih =>
    have h1 := hM a (by simp)
    have h2 := ih (fun x hx ↦ hM x (List.mem_cons_of_mem a hx))
    simp only [filterList, seq_ops, ret_ops, List.length_cons, add_zero]
    nlinarith

theorem filterMapList_val {α β : Type*} (f : α → ArithResult (Option β)) (l : List α) :
    (filterMapList f l).val = l.filterMap (fun a ↦ (f a).val) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [filterMapList, seq_val, ret_val, List.filterMap_cons, ih]
    cases (f a).val <;> rfl

theorem filterMapList_ops_le {α β : Type*} (f : α → ArithResult (Option β)) (l : List α) {M : ℕ}
    (hM : ∀ a ∈ l, (f a).ops ≤ M) :
    (filterMapList f l).ops ≤ l.length * M := by
  induction l with
  | nil => simp [filterMapList]
  | cons a tl ih =>
    have h1 := hM a (by simp)
    have h2 := ih (fun x hx ↦ hM x (List.mem_cons_of_mem a hx))
    simp only [filterMapList, seq_ops, ret_ops, List.length_cons, add_zero]
    nlinarith

theorem allList_val {α : Type*} (p : α → ArithResult Bool) (l : List α) :
    (allList p l).val = l.all (fun a ↦ (p a).val) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [allList, seq_val, val_ite, ret_val, List.all_cons]
    cases (p a).val <;> simp [ih]

theorem allList_ops_le {α : Type*} (p : α → ArithResult Bool) (l : List α) {M : ℕ}
    (hM : ∀ a ∈ l, (p a).ops ≤ M) :
    (allList p l).ops ≤ l.length * M := by
  induction l with
  | nil => simp [allList]
  | cons a tl ih =>
    have h1 := hM a (by simp)
    have h2 := ih (fun x hx ↦ hM x (List.mem_cons_of_mem a hx))
    simp only [allList, seq_ops, ops_ite, ret_ops, List.length_cons]
    split_ifs <;> nlinarith

theorem findList_val {α : Type*} (p : α → ArithResult Bool) (l : List α) :
    (findList p l).val = l.find? (fun a ↦ (p a).val) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [findList, seq_val, val_ite, ret_val, List.find?_cons]
    cases (p a).val <;> simp [ih]

theorem findList_ops_le {α : Type*} (p : α → ArithResult Bool) (l : List α) {M : ℕ}
    (hM : ∀ a ∈ l, (p a).ops ≤ M) :
    (findList p l).ops ≤ l.length * M := by
  induction l with
  | nil => simp [findList]
  | cons a tl ih =>
    have h1 := hM a (by simp)
    have h2 := ih (fun x hx ↦ hM x (List.mem_cons_of_mem a hx))
    simp only [findList, seq_ops, ops_ite, ret_ops, List.length_cons]
    split_ifs <;> nlinarith

theorem iterate_val {α : Type*} (f : α → ArithResult α) (k : ℕ) (a : α) :
    (iterate f k a).val = (fun x ↦ (f x).val)^[k] a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [iterate, seq_val, Function.iterate_succ_apply]
    exact ih (f a).val

theorem iterate_ops_le {α : Type*} (f : α → ArithResult α) (k : ℕ) (a : α) {M : ℕ}
    (hM : ∀ x, (f x).ops ≤ M) :
    (iterate f k a).ops ≤ k * M := by
  induction k generalizing a with
  | zero => simp [iterate]
  | succ k ih =>
    have h1 := hM a
    have h2 := ih (f a).val
    simp only [iterate, seq_ops]
    nlinarith

end ArithResult

open ArithResult

theorem sum_map_const_nat {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ ↦ c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-! ### Instrumented Real-RAM Geometric Subroutines -/

/-- Instrumented piecewise-linear evaluation matching `evalPL`. -/
noncomputable def evalPLCost : List (ℝ × ℝ) → ℝ → ArithResult ℝ
  | [], _ => ret 0
  | [p], _ => ret p.2
  | p :: q :: rest, x =>
    seq (rLe x q.1) fun hle ↦
      if hle then
        seq (rSub q.2 p.2) fun dy ↦
        seq (rSub x p.1) fun dx ↦
        seq (rSub q.1 p.1) fun denom ↦
        seq (rDiv dx denom) fun t ↦
        seq (rMul dy t) fun prod ↦
        rAdd p.2 prod
      else
        evalPLCost (q :: rest) x

theorem evalPLCost_val (pts : List (ℝ × ℝ)) (x : ℝ) :
    (evalPLCost pts x).val = evalPL pts x := by
  induction pts with
  | nil => rfl
  | cons p tl ih =>
    cases tl with
    | nil => rfl
    | cons q rest =>
      simp only [evalPLCost, evalPLField_cons_cons, seq_val, val_ite, rLe_val, rSub_val, rDiv_val,
        rMul_val, rAdd_val, decide_eq_true_eq]
      split_ifs
      · rfl
      · exact ih

theorem evalPLCost_ops_le (pts : List (ℝ × ℝ)) (x : ℝ) :
    (evalPLCost pts x).ops ≤ 7 * pts.length := by
  induction pts with
  | nil => simp [evalPLCost]
  | cons p tl ih =>
    cases tl with
    | nil => simp [evalPLCost]
    | cons q rest =>
      simp only [evalPLCost, seq_ops, ops_ite, rLe_ops, rSub_ops, rDiv_ops, rMul_ops, rAdd_ops,
        List.length_cons] at ih ⊢
      split_ifs <;> omega

/-- Instrumented ray-height formula matching `rayHeightAt` (6 Real-RAM ops). -/
noncomputable def rayHeightAtCost (xp : ℝ) (q w : ℝ × ℝ) : ArithResult ℝ :=
  seq (rSub q.2 w.2) fun dy ↦
  seq (rSub q.1 xp) fun num ↦
  seq (rSub q.1 w.1) fun den ↦
  seq (rDiv num den) fun frac ↦
  seq (rMul dy frac) fun prod ↦
  rSub q.2 prod

@[simp] theorem rayHeightAtCost_val (xp : ℝ) (q w : ℝ × ℝ) :
    (rayHeightAtCost xp q w).val = rayHeightAt xp q w := by rfl

@[simp] theorem rayHeightAtCost_ops (xp : ℝ) (q w : ℝ × ℝ) :
    (rayHeightAtCost xp q w).ops = 6 := by rfl

/-- Instrumented `visLowerBound`. -/
noncomputable def visLowerBoundCost (C : XMonotoneChains) (xp : ℝ) (q : ℝ × ℝ) : ArithResult ℝ :=
  seq (evalPLCost C.floor xp) fun fl0 ↦
    foldl (fun acc v ↦
      seq (rLt xp v.1) fun c1 ↦
      seq (rLt v.1 q.1) fun c2 ↦
      if c1 && c2 then
        seq (rayHeightAtCost xp q v) fun r ↦ rMax acc r
      else ret acc) C.floor fl0

theorem visLowerBoundCost_val (C : XMonotoneChains) (xp : ℝ) (q : ℝ × ℝ) :
    (visLowerBoundCost C xp q).val = visLowerBound C xp q := by
  unfold visLowerBoundCost; rw [visLowerBound_eq]
  simp only [seq_val, foldl_val, evalPLCost_val]
  congr 1; funext acc v
  simp only [seq_val, val_ite, rLt_val, rMax_val, ret_val, rayHeightAtCost_val, Bool.and_eq_true,
    decide_eq_true_eq]

theorem visLowerBoundCost_ops_le (C : XMonotoneChains) (xp : ℝ) (q : ℝ × ℝ) :
    (visLowerBoundCost C xp q).ops ≤ 16 * C.floor.length := by
  unfold visLowerBoundCost
  simp only [seq_ops]
  refine (Nat.add_le_add (evalPLCost_ops_le C.floor xp)
    (foldl_ops_le _ _ _ (M := 9) fun acc v _ ↦ by
      simp only [seq_ops, ops_ite, rLt_ops, rMax_ops, ret_ops, rayHeightAtCost_ops]
      split_ifs <;> omega)).trans (by omega)

/-- Instrumented `visUpperBound`. -/
noncomputable def visUpperBoundCost (C : XMonotoneChains) (xp : ℝ) (q : ℝ × ℝ) : ArithResult ℝ :=
  seq (evalPLCost C.ceil xp) fun cl0 ↦
    foldl (fun acc u ↦
      seq (rLt xp u.1) fun c1 ↦
      seq (rLt u.1 q.1) fun c2 ↦
      if c1 && c2 then
        seq (rayHeightAtCost xp q u) fun r ↦ rMin acc r
      else ret acc) C.ceil cl0

theorem visUpperBoundCost_val (C : XMonotoneChains) (xp : ℝ) (q : ℝ × ℝ) :
    (visUpperBoundCost C xp q).val = visUpperBound C xp q := by
  unfold visUpperBoundCost; rw [visUpperBound_eq]
  simp only [seq_val, foldl_val, evalPLCost_val]
  congr 1; funext acc u
  simp only [seq_val, val_ite, rLt_val, rMin_val, ret_val, rayHeightAtCost_val, Bool.and_eq_true,
    decide_eq_true_eq]

theorem visUpperBoundCost_ops_le (C : XMonotoneChains) (xp : ℝ) (q : ℝ × ℝ) :
    (visUpperBoundCost C xp q).ops ≤ 16 * C.ceil.length := by
  unfold visUpperBoundCost
  simp only [seq_ops]
  refine (Nat.add_le_add (evalPLCost_ops_le C.ceil xp)
    (foldl_ops_le _ _ _ (M := 9) fun acc u _ ↦ by
      simp only [seq_ops, ops_ite, rLt_ops, rMin_ops, ret_ops, rayHeightAtCost_ops]
      split_ifs <;> omega)).trans (by omega)

/-- Instrumented `edgeSlope` (3 ops). -/
noncomputable def edgeSlopeCost (a b : ℝ × ℝ) : ArithResult ℝ :=
  seq (rSub b.2 a.2) fun dy ↦ seq (rSub b.1 a.1) fun dx ↦ rDiv dy dx

/-- Instrumented `edgeIntercept` (5 ops). -/
noncomputable def edgeInterceptCost (a b : ℝ × ℝ) : ArithResult ℝ :=
  seq (edgeSlopeCost a b) fun m ↦ seq (rMul m a.1) fun ma ↦ rSub a.2 ma

/-- Instrumented `lineCrossDenom` (4 ops). -/
noncomputable def lineCrossDenomCost (w₁ w₂ : ℝ × ℝ) (m : ℝ) : ArithResult ℝ :=
  seq (rSub w₁.2 w₂.2) fun dy ↦
  seq (rSub w₁.1 w₂.1) fun dx ↦
  seq (rMul m dx) fun mdx ↦
  rSub dy mdx

/-- Instrumented `lineCrossNum` (6 ops). -/
noncomputable def lineCrossNumCost (w₁ w₂ : ℝ × ℝ) (c : ℝ) : ArithResult ℝ :=
  seq (rSub w₁.1 w₂.1) fun dx ↦
  seq (rMul c dx) fun cdx ↦
  seq (rMul w₂.1 w₁.2) fun p1 ↦
  seq (rMul w₁.1 w₂.2) fun p2 ↦
  seq (rSub p1 p2) fun det ↦
  rAdd cdx det

/-- Instrumented `lineCrossEdgeX` (11 ops). -/
noncomputable def lineCrossEdgeXCost (w₁ w₂ : ℝ × ℝ) (m c : ℝ) : ArithResult ℝ :=
  seq (lineCrossNumCost w₁ w₂ c) fun num ↦
  seq (lineCrossDenomCost w₁ w₂ m) fun den ↦
  rDiv num den

@[simp] theorem edgeSlopeCost_val (a b : ℝ × ℝ) :
    (edgeSlopeCost a b).val = edgeSlope a b := by rfl
@[simp] theorem edgeSlopeCost_ops (a b : ℝ × ℝ) :
    (edgeSlopeCost a b).ops = 3 := by rfl
@[simp] theorem edgeInterceptCost_val (a b : ℝ × ℝ) :
    (edgeInterceptCost a b).val = edgeIntercept a b := by rfl
@[simp] theorem edgeInterceptCost_ops (a b : ℝ × ℝ) :
    (edgeInterceptCost a b).ops = 5 := by rfl
@[simp] theorem lineCrossDenomCost_val (w₁ w₂ : ℝ × ℝ) (m : ℝ) :
    (lineCrossDenomCost w₁ w₂ m).val = lineCrossDenom w₁ w₂ m := by rfl
@[simp] theorem lineCrossDenomCost_ops (w₁ w₂ : ℝ × ℝ) (m : ℝ) :
    (lineCrossDenomCost w₁ w₂ m).ops = 4 := by rfl
@[simp] theorem lineCrossNumCost_val (w₁ w₂ : ℝ × ℝ) (c : ℝ) :
    (lineCrossNumCost w₁ w₂ c).val = lineCrossNum w₁ w₂ c := by rfl
@[simp] theorem lineCrossNumCost_ops (w₁ w₂ : ℝ × ℝ) (c : ℝ) :
    (lineCrossNumCost w₁ w₂ c).ops = 6 := by rfl
@[simp] theorem lineCrossEdgeXCost_val (w₁ w₂ : ℝ × ℝ) (m c : ℝ) :
    (lineCrossEdgeXCost w₁ w₂ m c).val = lineCrossEdgeX w₁ w₂ m c := by rfl
@[simp] theorem lineCrossEdgeXCost_ops (w₁ w₂ : ℝ × ℝ) (m c : ℝ) :
    (lineCrossEdgeXCost w₁ w₂ m c).ops = 11 := by rfl

/-- Instrumented `tightenLe` (≤ 5 ops). -/
noncomputable def tightenLeCost (lo hi A B : ℝ) : ArithResult (ℝ × ℝ) :=
  seq (rLt 0 A) fun cPos ↦
  if cPos then
    seq (rDiv B A) fun q ↦ seq (rMin hi q) fun hi' ↦ ret (lo, hi')
  else
    seq (rLt A 0) fun cNeg ↦
    if cNeg then
      seq (rDiv B A) fun q ↦ seq (rMax lo q) fun lo' ↦ ret (lo', hi)
    else
      seq (rLe 0 B) fun cB ↦
      if cB then ret (lo, hi)
      else seq (rAdd hi 1) fun hi1 ↦ ret (hi1, hi)

/-- Instrumented `tightenGe` (≤ 7 ops). -/
noncomputable def tightenGeCost (lo hi A B : ℝ) : ArithResult (ℝ × ℝ) :=
  seq (rNeg A) fun nA ↦ seq (rNeg B) fun nB ↦ tightenLeCost lo hi nA nB

theorem tightenLeCost_val (lo hi A B : ℝ) :
    (tightenLeCost lo hi A B).val = tightenLe lo hi A B := by
  unfold tightenLeCost; rw [tightenLe_eq]
  simp only [seq_val, val_ite, rLt_val, rLe_val, rDiv_val, rMin_val, rMax_val, rAdd_val,
    ret_val, decide_eq_true_eq]

theorem tightenLeCost_ops_le (lo hi A B : ℝ) :
    (tightenLeCost lo hi A B).ops ≤ 5 := by
  unfold tightenLeCost
  simp only [seq_ops, ops_ite, rLt_ops, rLe_ops, rDiv_ops, rMin_ops, rMax_ops, rAdd_ops, ret_ops]
  split_ifs <;> omega

theorem tightenGeCost_val (lo hi A B : ℝ) :
    (tightenGeCost lo hi A B).val = tightenGe lo hi A B := by
  unfold tightenGeCost; rw [tightenGe_eq]
  simp only [seq_val, rNeg_val, tightenLeCost_val]

theorem tightenGeCost_ops_le (lo hi A B : ℝ) :
    (tightenGeCost lo hi A B).ops ≤ 7 := by
  unfold tightenGeCost
  simp only [seq_ops, rNeg_ops, rNeg_val]
  have := tightenLeCost_ops_le lo hi (-A) (-B)
  omega

/-- Instrumented `guardEdgeInterval`. -/
noncomputable def guardEdgeIntervalCost (C : XMonotoneChains) (g a b : ℝ × ℝ) :
    ArithResult (ℝ × ℝ) :=
  seq (rLt b.1 g.1) fun c1 ↦
  if c1 then seq (rAdd b.1 1) fun b1 ↦ ret (b1, b.1)
  else
    seq (rEq b.1 g.1) fun c2 ↦
    if c2 then ret (b.1, b.1)
    else
      seq (edgeSlopeCost a b) fun m ↦
      seq (edgeInterceptCost a b) fun c ↦
      seq (rMax a.1 g.1) fun lo0 ↦
      seq (foldl (fun iv v ↦
        seq (rLt g.1 v.1) fun h1 ↦
        seq (rLt v.1 b.1) fun h2 ↦
        if h1 && h2 then
          seq (lineCrossDenomCost v g m) fun A ↦
          seq (lineCrossNumCost v g c) fun B ↦
          seq (rLt v.1 a.1) fun h3 ↦
          if h3 then tightenLeCost iv.1 iv.2 A B
          else
            seq (rLt 0 A) fun h4 ↦
            if h4 then
              seq (rDiv B A) fun q ↦ seq (rMin iv.2 q) fun hi' ↦ ret (iv.1, hi')
            else ret iv
        else ret iv) C.floor (lo0, b.1)) fun iv1 ↦
      foldl (fun iv u ↦
        seq (rLt g.1 u.1) fun h1 ↦
        seq (rLt u.1 b.1) fun h2 ↦
        if h1 && h2 then
          seq (lineCrossDenomCost u g m) fun A ↦
          seq (lineCrossNumCost u g c) fun B ↦
          seq (rLt u.1 a.1) fun h3 ↦
          if h3 then tightenGeCost iv.1 iv.2 A B
          else
            seq (rLt A 0) fun h4 ↦
            if h4 then seq (rMin iv.2 a.1) fun hi' ↦ ret (iv.1, hi')
            else ret iv
        else ret iv) C.ceil iv1

theorem guardEdgeIntervalCost_val (C : XMonotoneChains) (g a b : ℝ × ℝ) :
    (guardEdgeIntervalCost C g a b).val = guardEdgeInterval C g a b := by
  unfold guardEdgeIntervalCost; rw [guardEdgeInterval_eq]
  simp only [seq_val, val_ite, rLt_val, rEq_val, rAdd_val, rMax_val, ret_val, edgeSlopeCost_val,
    edgeInterceptCost_val, foldl_val, decide_eq_true_eq]
  split_ifs
  · rfl
  · rfl
  · congr 1
    · funext iv u
      simp only [seq_val, val_ite, rLt_val, rMin_val, ret_val, lineCrossDenomCost_val,
        lineCrossNumCost_val, tightenGeCost_val, Bool.and_eq_true, decide_eq_true_eq]
    · congr 1; funext iv v
      simp only [seq_val, val_ite, rLt_val, rDiv_val, rMin_val, ret_val, lineCrossDenomCost_val,
        lineCrossNumCost_val, tightenLeCost_val, Bool.and_eq_true, decide_eq_true_eq]

theorem guardEdgeIntervalCost_ops_le (C : XMonotoneChains) (g a b : ℝ × ℝ) :
    (guardEdgeIntervalCost C g a b).ops ≤ 24 * (C.floor.length + C.ceil.length) := by
  have hV : 4 ≤ C.floor.length + C.ceil.length := by
    have := C.floor_two_le; have := C.ceil_two_le; omega
  unfold guardEdgeIntervalCost
  simp only [seq_ops, ops_ite, rLt_ops, rEq_ops, rAdd_ops, rMax_ops, ret_ops, edgeSlopeCost_ops,
    edgeInterceptCost_ops]
  split_ifs
  · omega
  · omega
  · have hstep : ∀ {x y : ℕ}, x ≤ C.floor.length * 20 → y ≤ C.ceil.length * 21 →
        1 + (1 + (3 + (5 + (1 + (x + y))))) ≤ 24 * (C.floor.length + C.ceil.length) := by omega
    refine hstep (foldl_ops_le _ _ _ fun iv v _ ↦ ?_) (foldl_ops_le _ _ _ fun iv u _ ↦ ?_)
    · simp only [seq_ops, ops_ite, rLt_ops, rDiv_ops, rMin_ops, ret_ops,
        lineCrossDenomCost_ops, lineCrossNumCost_ops]
      split_ifs
      · have := tightenLeCost_ops_le iv.1 iv.2 (lineCrossDenomCost v g (edgeSlopeCost a b).val).val
          (lineCrossNumCost v g (edgeInterceptCost a b).val).val
        omega
      · omega
      · omega
      · omega
    · simp only [seq_ops, ops_ite, rLt_ops, rMin_ops, ret_ops,
        lineCrossDenomCost_ops, lineCrossNumCost_ops]
      split_ifs
      · have := tightenGeCost_ops_le iv.1 iv.2 (lineCrossDenomCost u g (edgeSlopeCost a b).val).val
          (lineCrossNumCost u g (edgeInterceptCost a b).val).val
        omega
      · omega
      · omega
      · omega

/-- Instrumented `advanceOnce`. -/
noncomputable def advanceOnceCost (ivs : List (ℝ × ℝ)) (cur : ℝ) : ArithResult ℝ :=
  foldl (fun c iv ↦
    seq (rLe iv.1 c) fun h1 ↦
    seq (rLt c iv.2) fun h2 ↦
    if h1 && h2 then rMax c iv.2 else ret c) ivs cur

theorem advanceOnceCost_val (ivs : List (ℝ × ℝ)) (cur : ℝ) :
    (advanceOnceCost ivs cur).val = advanceOnce ivs cur := by
  unfold advanceOnceCost; rw [advanceOnce_eq]
  rw [foldl_val]
  congr 1; funext c iv
  simp only [seq_val, val_ite, rLe_val, rLt_val, rMax_val, ret_val, Bool.and_eq_true,
    decide_eq_true_eq]

theorem advanceOnceCost_ops_le (ivs : List (ℝ × ℝ)) (cur : ℝ) :
    (advanceOnceCost ivs cur).ops ≤ 3 * ivs.length := by
  unfold advanceOnceCost
  refine (foldl_ops_le _ _ _ (M := 3) fun c iv _ ↦ by
    simp only [seq_ops, ops_ite, rLe_ops, rLt_ops, rMax_ops, ret_ops]
    split_ifs <;> omega).trans (by omega)

/-- Instrumented `advanceAlongIntervals`. -/
noncomputable def advanceAlongIntervalsCost (cur : ℝ) (ivs : List (ℝ × ℝ)) : ArithResult ℝ :=
  iterate (advanceOnceCost ivs) ivs.length cur

theorem advanceAlongIntervalsCost_val (cur : ℝ) (ivs : List (ℝ × ℝ)) :
    (advanceAlongIntervalsCost cur ivs).val = advanceAlongIntervals cur ivs := by
  unfold advanceAlongIntervalsCost; rw [advanceAlongIntervals_eq]
  rw [iterate_val]
  congr 1; funext x; exact advanceOnceCost_val ivs x

theorem advanceAlongIntervalsCost_ops_le (cur : ℝ) (ivs : List (ℝ × ℝ)) :
    (advanceAlongIntervalsCost cur ivs).ops ≤ 3 * ivs.length * ivs.length := by
  unfold advanceAlongIntervalsCost
  have h := iterate_ops_le (advanceOnceCost ivs) ivs.length cur (M := 3 * ivs.length)
    (fun x ↦ advanceOnceCost_ops_le ivs x)
  nlinarith

/-- Instrumented `rightmostContigSeen`. -/
noncomputable def rightmostContigSeenCost (C : XMonotoneChains) (S : List (ℝ × ℝ)) :
    ArithResult ℝ :=
  foldl (fun cur e ↦
    seq (rLt cur e.1.1) fun hlt ↦
    if hlt then ret cur
    else
      seq (mapList (fun g ↦ guardEdgeIntervalCost C g e.1 e.2) S) fun ivs ↦
      advanceAlongIntervalsCost cur ivs) (ceilEdges C) C.xL

theorem rightmostContigSeenCost_val (C : XMonotoneChains) (S : List (ℝ × ℝ)) :
    (rightmostContigSeenCost C S).val = rightmostContigSeen C S := by
  unfold rightmostContigSeenCost; rw [rightmostContigSeen_eq]
  rw [foldl_val]
  congr 1; funext cur e
  simp only [seq_val, val_ite, rLt_val, ret_val, decide_eq_true_eq]
  split_ifs
  · rfl
  · rw [advanceAlongIntervalsCost_val, mapList_val]
    congr 1; apply List.map_congr_left; intro g _
    exact guardEdgeIntervalCost_val C g e.1 e.2

theorem rightmostContigSeenCost_ops_le (C : XMonotoneChains) (S : List (ℝ × ℝ))
    (hS : S.length ≤ C.floor.length + C.ceil.length) :
    (rightmostContigSeenCost C S).ops ≤ 28 * (C.floor.length + C.ceil.length) ^ 3 := by
  set V := C.floor.length + C.ceil.length with hV
  have hV4 : 4 ≤ V := by have := C.floor_two_le; have := C.ceil_two_le; omega
  have he_le : (ceilEdges C).length ≤ V := by rw [length_ceilEdges]; omega
  unfold rightmostContigSeenCost
  refine (foldl_ops_le _ (ceilEdges C) C.xL (M := 28 * V ^ 2) fun cur e _ ↦ by
    simp only [seq_ops, ops_ite, rLt_ops, ret_ops]
    split_ifs
    · nlinarith
    · have hm := mapList_ops_le (fun g ↦ guardEdgeIntervalCost C g e.1 e.2) S (M := 24 * V)
        (fun g _ ↦ by simpa only [← hV] using guardEdgeIntervalCost_ops_le C g e.1 e.2)
      have ha := advanceAlongIntervalsCost_ops_le cur
        (mapList (fun g ↦ guardEdgeIntervalCost C g e.1 e.2) S).val
      have hlen : (mapList (fun g ↦ guardEdgeIntervalCost C g e.1 e.2) S).val.length =
          S.length := by
        rw [mapList_val, List.length_map]
      rw [hlen] at ha
      nlinarith).trans (by
    calc (ceilEdges C).length * (28 * V ^ 2) ≤ V * (28 * V ^ 2) := Nat.mul_le_mul_right _ he_le
      _ = 28 * V ^ 3 := by ring)

/-! ### Instrumented Insertion Sort and `nextGuardY` -/

/-- Instrumented `insertReal`. -/
noncomputable def insertRealCost (x : ℝ) : List ℝ → ArithResult (List ℝ)
  | [] => ret [x]
  | y :: ys =>
    seq (rLe x y) fun hle ↦
    if hle then ret (x :: y :: ys)
    else seq (insertRealCost x ys) fun rest ↦ ret (y :: rest)

theorem insertRealCost_val (x : ℝ) (l : List ℝ) :
    (insertRealCost x l).val = insertReal x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertRealCost, insertReal_cons, seq_val, val_ite, rLe_val, ret_val,
      decide_eq_true_eq]
    split_ifs <;> simp [ih]

theorem insertRealCost_ops_le (x : ℝ) (l : List ℝ) :
    (insertRealCost x l).ops ≤ l.length := by
  induction l with
  | nil => simp [insertRealCost]
  | cons y ys ih =>
    simp only [insertRealCost, seq_ops, ops_ite, rLe_ops, ret_ops, List.length_cons]
    split_ifs <;> omega

/-- Instrumented `sortRealList`. -/
noncomputable def sortRealListCost : List ℝ → ArithResult (List ℝ)
  | [] => ret []
  | x :: xs => seq (sortRealListCost xs) (insertRealCost x)

theorem sortRealListCost_val (l : List ℝ) :
    (sortRealListCost l).val = sortRealList l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sortRealListCost, sortRealList_cons, seq_val, ih, insertRealCost_val]

theorem sortRealListCost_ops_le (l : List ℝ) :
    (sortRealListCost l).ops ≤ l.length ^ 2 := by
  induction l with
  | nil => simp [sortRealListCost]
  | cons x xs ih =>
    simp only [sortRealListCost, seq_ops, List.length_cons]
    have hins := insertRealCost_ops_le x (sortRealListCost xs).val
    have hlen : (sortRealListCost xs).val.length = xs.length := by
      rw [sortRealListCost_val, (sortRealList_perm xs).length_eq]
    rw [hlen] at hins
    have hsq : (xs.length + 1) ^ 2 = xs.length ^ 2 + 2 * xs.length + 1 := by ring
    omega


end Papers.arxiv_2204_13143
