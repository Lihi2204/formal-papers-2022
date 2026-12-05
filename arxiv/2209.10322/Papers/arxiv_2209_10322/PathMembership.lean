module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Brihaye, Sophie Pinchinat, Alexandre
   Terefenko, "Adversarial Formal Semantics of Attack Trees and Related Problems",
   arXiv:2209.10322, https://arxiv.org/abs/2209.10322, DOI:
   https://doi.org/10.4204/EPTCS.370.11. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10322.Encodings
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Theorem `Thm:polytimemem`: Path Membership (`PM ∈ P`)

Bottom-up polynomial-time dynamic programming solving the Path Membership problem `PM`
(Theorem `Thm:polytimemem`, Section 5 of `arXiv:2209.10322`) for both transition systems and
concurrent game arenas:

## Main definitions

* `Papers.arxiv_2209_10322.evalPathDP`: bottom-up `O(|τ| · |π|³)` Boolean DP over `(i, j)`
  subpaths of `π`.
* `Papers.arxiv_2209_10322.PMInstance`, `Papers.arxiv_2209_10322.PM`: transition-system
  Path Membership problem.
* `Papers.arxiv_2209_10322.ArenaPMInstance`, `Papers.arxiv_2209_10322.ArenaPM`: concurrent
  game-arena Path Membership problem.

## Main results

* `Papers.arxiv_2209_10322.evalPathDP_eq_true_iff`,
  `Papers.arxiv_2209_10322.computableInPolyTime_evalPathDP`: exactness and polynomial-time
  computability of `evalPathDP`.
* `Papers.arxiv_2209_10322.PM_mem_P`, `Papers.arxiv_2209_10322.ArenaPM_mem_P`:
  Theorem `Thm:polytimemem` (`PM ∈ P`).
-/

public section

namespace Papers.arxiv_2209_10322

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity

/-! ### Bottom-up polynomial-time DP for path semantics (`Thm:polytimemem`) -/

section PathDP

/-- Flat `m × m` Boolean DP table for a leaf formula `φ` (given as `QBF ℕ`) along path `π`
with state valuations `val`. Entry `i * m + j` records whether `i ≤ j` and `π[j] ⊨ φ`. -/
@[expose]
def leafTable (val : List (List ℕ)) (π : List ℕ) (φ : QBF ℕ) : List Bool :=
  let m := π.length
  (List.range m).flatMap fun i =>
    (List.range m).map fun j =>
      decide (i ≤ j) && evalQBFAtList (val.getD (π.getD j 0) []) φ

/-- Flat `m × m` Boolean DP table for `OR` over child tables `children`. -/
@[expose]
def orTable (m : ℕ) (children : List (List Bool)) : List Bool :=
  (List.range m).flatMap fun i =>
    (List.range m).map fun j =>
      children.any fun T => T.getD (i * m + j) false

/-- Flat `m × m` Boolean DP table for `AND` over child tables `children`. -/
@[expose]
def andTable (m : ℕ) (children : List (List Bool)) : List Bool :=
  (List.range m).flatMap fun i =>
    (List.range m).map fun j =>
      decide (i ≤ j) &&
      (children.any fun T => T.getD (i * m + j) false) &&
      (children.all fun T => (List.range m).any fun r =>
        decide (i ≤ r) && decide (r ≤ j) && T.getD (i * m + r) false)

/-- Binary synchronous concatenation `A ⊙ B` on flat `m × m` Boolean tables. -/
@[expose]
def sandTwo (m : ℕ) (A B : List Bool) : List Bool :=
  (List.range m).flatMap fun i =>
    (List.range m).map fun j =>
      decide (i ≤ j) &&
      (List.range m).any fun r =>
        decide (i ≤ r) && decide (r ≤ j) &&
        A.getD (i * m + r) false && B.getD (r * m + j) false

/-- Flat `m × m` Boolean DP table for `SAND` over child tables `children`. -/
@[expose]
def sandTable (m : ℕ) (children : List (List Bool)) : List Bool :=
  children.tail.foldl (sandTwo m) (children.headD (List.replicate (m * m) false))

/-- One step of the bottom-up DP scan over `τ.tokens.reverse`. -/
@[expose]
def dpStep (val : List (List ℕ)) (π : List ℕ) (stack : List (List Bool)) (tok : ATToken) :
    List (List Bool) :=
  let m := π.length
  if tok.toRep.1.isSome then
    let op := (tok.toRep.1.getD (.or, 0)).1
    let k := (tok.toRep.1.getD (.or, 0)).2
    let children := stack.take (k + 1)
    let rest := stack.drop (k + 1)
    let tbl := match op with
      | .or => orTable m children
      | .and => andTable m children
      | .sand => sandTable m children
    tbl :: rest
  else
    leafTable val π tok.toRep.2 :: stack

/-- Bottom-up dynamic-programming evaluator checking whether a valid path `π` belongs to
`Paths(τ)` under state valuations `val`. -/
@[expose]
def evalPathDP (val : List (List ℕ)) (π : List ℕ) (τ : AttackTree ℕ) : Bool :=
  let m := π.length
  let stack := τ.tokens.reverse.foldl (dpStep val π) []
  (stack.headD []).getD (m - 1) false

/-! ### Correctness of `evalPathDP` -/

private theorem forall₂_exists_left {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab htl ih =>
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, hr⟩ := ih hmem
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

private theorem forall₂_exists_right {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => simp at ha
  | cons hab htl ih =>
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, hr⟩ := ih hmem
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

private theorem length_flatMap_range_map (m : ℕ) (f : ℕ → ℕ → Bool) :
    ((List.range m).flatMap fun i => (List.range m).map fun j => f i j).length = m * m := by
  have h1 : ∀ (l : List ℕ), (l.flatMap fun i => (List.range m).map fun j => f i j).length =
      l.length * m := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih,
        List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [h1, List.length_range]

private theorem getD_flatMap_range_map (m : ℕ) (f : ℕ → ℕ → Bool) {i j : ℕ}
    (hi : i < m) (hj : j < m) :
    ((List.range m).flatMap fun i' => (List.range m).map fun j' => f i' j').getD (i * m + j)
      false = f i j := by
  have haux : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length),
      (l.flatMap fun a => (List.range m).map fun j' => f a j').getD (i * m + j) false =
        f l[i] j := by
    intro l
    induction l with
    | nil => intro _ hi; simp at hi
    | cons a as ih =>
      intro i hi
      cases i with
      | zero =>
        simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp [hj])]
        simp
      | succ i =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        have hlen_a : ((List.range m).map fun j' => f a j').length = m := by simp
        have hidx : (i + 1) * m + j = m + (i * m + j) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hidx, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [hlen_a]; omega), hlen_a, Nat.add_sub_cancel_left]
        rw [← List.getD_eq_getElem?_getD]
        exact ih i (by simpa using hi)
  have := haux (List.range m) i (by simp [hi])
  simpa [List.getElem_range] using this

/-- Semantic `m × m` table specification: `MatchesTable ts π h τ T` holds iff `T` has length
`m * m` and entry `(i, j)` (`i, j < m`) is `true` iff `i ≤ j` and the subslice `π[i..j]` belongs
to `pathSemantics ts τ`. -/
private def MatchesTable {n : ℕ} (ts : TransitionSystem (Fin n) ℕ)
    (π : List ℕ) (h : ∀ s ∈ π, s < n) (τ : AttackTree ℕ) (T : List Bool) : Prop :=
  T.length = π.length * π.length ∧
    ∀ (i j : ℕ), i < π.length → j < π.length →
      (T.getD (i * π.length + j) false = true ↔
        i ≤ j ∧ ((liftPath n π h).drop i).take (j - i + 1) ∈ pathSemantics ts τ)

/-- Semantic subslice helper for synchronous concatenation of two path sets. -/
private theorem subPath_mem_syncConcatSet_iff {n : ℕ} {π : List (Fin n)}
    {L₁ L₂ : Set (List (Fin n))} {i j : ℕ} (hij : i ≤ j) (hj : j < π.length) :
    ((π.drop i).take (j - i + 1)) ∈ syncConcatSet L₁ L₂ ↔
      ∃ r, i ≤ r ∧ r ≤ j ∧
        ((π.drop i).take (r - i + 1)) ∈ L₁ ∧ ((π.drop r).take (j - r + 1)) ∈ L₂ := by
  constructor
  · rintro ⟨u, s, v, hu, hv, heq⟩
    let r := i + u.length
    have hlen_sub : ((π.drop i).take (j - i + 1)).length = j - i + 1 := by
      simp; omega
    have hlen_eq : u.length + 1 + v.length = j - i + 1 := by
      have := congrArg List.length heq
      simp only [hlen_sub, List.length_append, List.length_cons] at this
      omega
    have hir : i ≤ r := Nat.le_add_right i u.length
    have hrj : r ≤ j := by omega
    have hleft : (π.drop i).take (r - i + 1) = u ++ [s] := by
      have h1 : r - i + 1 = u.length + 1 := by omega
      rw [h1]
      have htake := congrArg (List.take (u.length + 1)) heq
      rw [List.take_take, Nat.min_eq_left (by omega)] at htake
      have hsplit : u ++ s :: v = (u ++ [s]) ++ v := by simp
      rw [hsplit, List.take_left' (by simp)] at htake
      exact htake
    have hright : (π.drop r).take (j - r + 1) = s :: v := by
      have hdrop := congrArg (List.drop u.length) heq
      rw [List.drop_take, List.drop_drop, List.drop_left' rfl] at hdrop
      have h1 : j - i + 1 - u.length = j - r + 1 := by omega
      have h2 : i + u.length = r := rfl
      rw [h1, h2] at hdrop
      exact hdrop
    exact ⟨r, hir, hrj, hleft.symm ▸ hu, hright.symm ▸ hv⟩
  · rintro ⟨r, hir, hrj, h1, h2⟩
    have hsplit1 :
        (π.drop i).take (r - i + 1) = (π.drop i).take (r - i) ++ [π[r]'(by omega)] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp [show i + (r - i) = r by omega]
    have hsplit2 :
        (π.drop r).take (j - r + 1) = π[r]'(by omega) :: (π.drop (r + 1)).take (j - r) := by
      have hdr : π.drop r = π[r]'(by omega) :: π.drop (r + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hdr, List.take_succ_cons]
    refine ⟨(π.drop i).take (r - i), π[r]'(by omega), (π.drop (r + 1)).take (j - r),
      hsplit1 ▸ h1, hsplit2 ▸ h2, ?_⟩
    apply List.ext_getElem
    · simp; omega
    · intro k hk₁ hk₂
      simp only [List.getElem_take, List.getElem_drop]
      by_cases hkr : k < r - i
      · rw [List.getElem_append_left (by simp; omega)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        have hlen_l : ((π.drop i).take (r - i)).length = r - i := by simp; omega
        by_cases hkeq : k = r - i
        · subst hkeq
          simp only [hlen_l, Nat.sub_self, List.getElem_cons_zero]
          congr 1; omega
        · have hpos : 0 < k - (r - i) := by omega
          obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
          simp only [hlen_l, ht, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
          congr 1; omega

/-- Prefix characterization on subslices of a list `π`. -/
private theorem prefix_subPath_iff {α : Type*} {π : List α} {i j : ℕ} (hij : i ≤ j)
    {w : List α} (hw : w ≠ []) :
    w <+: (π.drop i).take (j - i + 1) ↔
      ∃ r, i ≤ r ∧ r ≤ j ∧ w = (π.drop i).take (r - i + 1) := by
  constructor
  · intro hpr
    have hpos : 0 < w.length := List.length_pos_iff.mpr hw
    have hle : w.length ≤ j - i + 1 := by
      have := hpr.length_le
      simp only [List.length_take, List.length_drop] at this
      omega
    refine ⟨i + w.length - 1, by omega, by omega, ?_⟩
    obtain ⟨rem, hrem⟩ := hpr
    have htk := congrArg (List.take w.length) hrem
    rw [List.take_left, List.take_take, Nat.min_eq_left (by omega)] at htk
    have hidx : i + w.length - 1 - i + 1 = w.length := by omega
    rw [hidx]
    exact htk
  · rintro ⟨r, hir, hrj, rfl⟩
    have : (π.drop i).take (r - i + 1) = ((π.drop i).take (j - i + 1)).take (r - i + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [this]
    exact List.take_prefix _ _

/-- **Stack invariant for `dpStep`**: scanning `τ.tokens.reverse` pushes a `MatchesTable` for `τ`
onto any initial stack `stack`. -/
private theorem foldl_dpStep_spec (val : List (List ℕ))
    (ts : TransitionSystem (Fin val.length) ℕ)
    (hval : ∀ s : Fin val.length, ts.val s = {p | p ∈ val[s.val]})
    (π : List ℕ) (hbound : ∀ s ∈ π, s < val.length)
    (hpath : ts.IsPath (liftPath val.length π hbound)) (τ : AttackTree ℕ) :
    ∀ stack : List (List Bool),
      ∃ T : List Bool,
        τ.tokens.reverse.foldl (dpStep val π) stack = T :: stack ∧
        MatchesTable ts π hbound τ T := by
  induction τ using AttackTree.induction with
  | leaf φ =>
    intro stack
    refine ⟨leafTable val π φ.toQBF, ?_, ?_, ?_⟩
    · simp [AttackTree.tokens_leaf, dpStep, ATToken.toRep_leaf]
    · exact length_flatMap_range_map π.length _
    · intro i j hi hj
      rw [leafTable, getD_flatMap_range_map π.length _ hi hj, Bool.and_eq_true, decide_eq_true_eq]
      have hgetπ : π.getD j 0 = π[j] := List.getD_eq_getElem _ _ hj
      have hgetv : val.getD π[j] [] = val[π[j]]'(hbound π[j] (List.getElem_mem hj)) :=
        List.getD_eq_getElem _ _ (hbound π[j] (List.getElem_mem hj))
      rw [hgetπ, hgetv, evalQBFAtList_toQBF_iff]
      have hlast_eq : ∀ (hij : i ≤ j)
          (hne_sub : ((liftPath val.length π hbound).drop i).take (j - i + 1) ≠ []),
          (((liftPath val.length π hbound).drop i).take (j - i + 1)).getLast hne_sub =
            ⟨π[j], hbound π[j] (List.getElem_mem hj)⟩ := by
        intro hij hne_sub
        apply Fin.ext
        rw [List.getLast_eq_getElem]
        have hlen_sub :
            (((liftPath val.length π hbound).drop i).take (j - i + 1)).length = j - i + 1 := by
          simp; omega
        have hidx : i + ((((liftPath val.length π hbound).drop i).take (j - i + 1)).length - 1) =
            j := by rw [hlen_sub]; omega
        simp only [List.getElem_take, List.getElem_drop, hidx, getElem_liftPath]
      constructor
      · rintro ⟨hij, hsat⟩
        refine ⟨hij, ?_⟩
        rw [mem_pathSemantics_leaf]
        have hne_sub : ((liftPath val.length π hbound).drop i).take (j - i + 1) ≠ [] := by
          intro he
          have := congrArg List.length he
          simp at this
          omega
        refine ⟨IsStepChain.of_take_drop hpath hne_sub, ?_⟩
        rw [TransitionSystem.satisfies_iff, hlast_eq hij hne_sub, hval]
        exact hsat
      · rintro ⟨hij, hmem⟩
        refine ⟨hij, ?_⟩
        rw [mem_pathSemantics_leaf] at hmem
        have hsat := hmem.2
        rw [TransitionSystem.satisfies_iff, hlast_eq hij hmem.1.ne_nil, hval] at hsat
        exact hsat
  | node op head tail ihh iht =>
    intro stack
    have htail : ∀ (l : List (AttackTree ℕ)),
        (∀ t ∈ l, ∀ st, ∃ T, t.tokens.reverse.foldl (dpStep val π) st = T :: st ∧
          MatchesTable ts π hbound t T) →
        ∀ st, ∃ Ts : List (List Bool),
          ((l.map AttackTree.tokens).flatten).reverse.foldl (dpStep val π) st = Ts ++ st ∧
          List.Forall₂ (MatchesTable ts π hbound) l Ts := by
      intro l
      induction l with
      | nil => intro _ st; exact ⟨[], rfl, List.Forall₂.nil⟩
      | cons t tl ih =>
        intro hl st
        simp only [List.map_cons, List.flatten_cons, List.reverse_append, List.foldl_append]
        obtain ⟨Ts, hTs, hmatTs⟩ := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu)) st
        rw [hTs]
        obtain ⟨T, hT, hmatT⟩ := hl t (List.mem_cons_self ..) (Ts ++ st)
        rw [hT]
        exact ⟨T :: Ts, rfl, List.Forall₂.cons hmatT hmatTs⟩
    obtain ⟨Ts, hTs_fold, hTs_mat⟩ := htail tail iht stack
    obtain ⟨Th, hTh_fold, hTh_mat⟩ := ihh (Ts ++ stack)
    have hlen_Ts : Ts.length = tail.length := hTs_mat.length_eq.symm
    have hfold_children :
        (AttackTree.node op head tail).tokens.reverse.foldl (dpStep val π) stack =
          dpStep val π (Th :: (Ts ++ stack)) (.node op tail.length) := by
      simp only [AttackTree.tokens_node, List.reverse_cons, List.reverse_append, List.foldl_append,
        List.foldl_cons, List.foldl_nil, hTs_fold, hTh_fold]
    have htake_ch : (Th :: (Ts ++ stack)).take (tail.length + 1) = Th :: Ts := by
      simp only [List.take_succ_cons, ← hlen_Ts, List.take_left]
    have hdrop_ch : (Th :: (Ts ++ stack)).drop (tail.length + 1) = stack := by
      simp only [List.drop_succ_cons, ← hlen_Ts, List.drop_left]
    have hall_mat : List.Forall₂ (MatchesTable ts π hbound) (head :: tail) (Th :: Ts) :=
      List.Forall₂.cons hTh_mat hTs_mat
    rw [hfold_children]
    simp only [dpStep, ATToken.toRep_node, Option.isSome_some, ↓reduceIte, Option.getD_some,
      htake_ch, hdrop_ch]
    cases op with
    | or =>
      refine ⟨orTable π.length (Th :: Ts), rfl, length_flatMap_range_map π.length _,
        fun i j hi hj => ?_⟩
      rw [orTable, getD_flatMap_range_map π.length _ hi hj, List.any_eq_true, mem_pathSemantics_or]
      constructor
      · rintro ⟨T, hTmem, hTget⟩
        obtain ⟨t, htmem, hmat⟩ := forall₂_exists_left hall_mat hTmem
        obtain ⟨hij, hsem⟩ := (hmat.2 i j hi hj).mp hTget
        exact ⟨hij, t, htmem, hsem⟩
      · rintro ⟨hij, t, htmem, hsem⟩
        obtain ⟨T, hTmem, hmat⟩ := forall₂_exists_right hall_mat htmem
        exact ⟨T, hTmem, (hmat.2 i j hi hj).mpr ⟨hij, hsem⟩⟩
    | and =>
      refine ⟨andTable π.length (Th :: Ts), rfl, length_flatMap_range_map π.length _,
        fun i j hi hj => ?_⟩
      rw [andTable, getD_flatMap_range_map π.length _ hi hj]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
        List.mem_range, mem_pathSemantics_and]
      constructor
      · rintro ⟨⟨hij, T, hTmem, hTget⟩, hallT⟩
        refine ⟨hij, ?_, ?_⟩
        · obtain ⟨t, htmem, hmat⟩ := forall₂_exists_left hall_mat hTmem
          exact ⟨t, htmem, ((hmat.2 i j hi hj).mp hTget).2⟩
        · intro t htmem
          obtain ⟨T', hT'mem, hmat⟩ := forall₂_exists_right hall_mat htmem
          obtain ⟨r, hrm, ⟨⟨hir, hrj⟩, hrget⟩⟩ := hallT T' hT'mem
          have hrsem := ((hmat.2 i r hi hrm).mp hrget).2
          have hrne := (pathSemantics_subset_paths ts _ hrsem).ne_nil
          exact ⟨_, hrsem, (prefix_subPath_iff hij hrne).mpr ⟨r, hir, hrj, rfl⟩⟩
      · rintro ⟨hij, ⟨t₀, ht₀mem, ht₀sem⟩, hallt⟩
        refine ⟨⟨hij, ?_⟩, ?_⟩
        · obtain ⟨T₀, hT₀mem, hmat⟩ := forall₂_exists_right hall_mat ht₀mem
          exact ⟨T₀, hT₀mem, (hmat.2 i j hi hj).mpr ⟨hij, ht₀sem⟩⟩
        · intro T hTmem
          obtain ⟨t, htmem, hmat⟩ := forall₂_exists_left hall_mat hTmem
          obtain ⟨w', hw'sem, hw'pr⟩ := hallt t htmem
          have hw'ne := (pathSemantics_subset_paths ts _ hw'sem).ne_nil
          obtain ⟨r, hir, hrj, rfl⟩ := (prefix_subPath_iff hij hw'ne).mp hw'pr
          exact ⟨r, by omega, ⟨⟨hir, hrj⟩, (hmat.2 i r hi (by omega)).mpr ⟨hir, hw'sem⟩⟩⟩
    | sand =>
      refine ⟨sandTable π.length (Th :: Ts), rfl, ?_⟩
      simp only [sandTable, List.tail_cons, List.headD_cons]
      have hsand_fold : ∀ (l : List (AttackTree ℕ)) (Bs : List (List Bool)),
          List.Forall₂ (MatchesTable ts π hbound) l Bs →
          ∀ (acc : List Bool) (L : Set (List (Fin val.length))),
            acc.length = π.length * π.length →
            (∀ i j, i < π.length → j < π.length →
              (acc.getD (i * π.length + j) false = true ↔
                i ≤ j ∧ ((liftPath val.length π hbound).drop i).take (j - i + 1) ∈ L)) →
            (Bs.foldl (sandTwo π.length) acc).length = π.length * π.length ∧
            ∀ i j, i < π.length → j < π.length →
              ((Bs.foldl (sandTwo π.length) acc).getD (i * π.length + j) false = true ↔
                i ≤ j ∧ ((liftPath val.length π hbound).drop i).take (j - i + 1) ∈
                  (l.map (pathSemantics ts)).foldl syncConcatSet L) := by
        intro l Bs hfor
        induction hfor with
        | nil => intro acc L hlen hacc; exact ⟨hlen, hacc⟩
        | @cons t B tl Bs' htB _ ih =>
          intro acc L hlen hacc
          simp only [List.map_cons, List.foldl_cons]
          refine ih (sandTwo π.length acc B) (syncConcatSet L (pathSemantics ts t))
            (length_flatMap_range_map π.length _) (fun i j hi hj => ?_)
          rw [sandTwo, getD_flatMap_range_map π.length _ hi hj]
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
          constructor
          · rintro ⟨hij, r, hrm, ⟨⟨⟨hir, hrj⟩, h1⟩, h2⟩⟩
            refine ⟨hij, (subPath_mem_syncConcatSet_iff hij (by simp [hj])).mpr ?_⟩
            exact ⟨r, hir, hrj, ((hacc i r hi hrm).mp h1).2, ((htB.2 r j hrm hj).mp h2).2⟩
          · rintro ⟨hij, hmem⟩
            obtain ⟨r, hir, hrj, h1, h2⟩ :=
              (subPath_mem_syncConcatSet_iff hij (by simp [hj])).mp hmem
            exact ⟨hij, r, by omega, ⟨⟨⟨hir, hrj⟩, (hacc i r hi (by omega)).mpr ⟨hir, h1⟩⟩,
              (htB.2 r j (by omega) hj).mpr ⟨hrj, h2⟩⟩⟩
      have hres := hsand_fold tail Ts hTs_mat Th (pathSemantics ts head) hTh_mat.1 hTh_mat.2
      refine ⟨hres.1, fun i j hi hj => ?_⟩
      simpa only [pathSemantics_sand_eq_foldl] using hres.2 i j hi hj

/-- **Exact semantic correctness of `evalPathDP`**: for any transition system `ts` on
`Fin val.length` with valuation `val`, and any valid path `π` of `ts`, `evalPathDP val π τ = true`
if and only if `π` belongs to `pathSemantics ts τ`. -/
theorem evalPathDP_eq_true_iff (val : List (List ℕ))
    (ts : TransitionSystem (Fin val.length) ℕ)
    (hval : ∀ s : Fin val.length, ts.val s = {p | p ∈ val[s.val]})
    (π : List ℕ) (hbound : ∀ s ∈ π, s < val.length)
    (hpath : ts.IsPath (liftPath val.length π hbound)) (τ : AttackTree ℕ) :
    evalPathDP val π τ = true ↔ liftPath val.length π hbound ∈ pathSemantics ts τ := by
  obtain ⟨T, hfold, hmat⟩ := foldl_dpStep_spec val ts hval π hbound hpath τ []
  have hpos : 0 < π.length := by
    have hne : (liftPath val.length π hbound) ≠ [] := hpath.ne_nil
    have := List.length_pos_iff.mpr hne
    simpa using this
  simp only [evalPathDP, hfold, List.headD_cons]
  have h0 : 0 * π.length + (π.length - 1) = π.length - 1 := by omega
  rw [← h0, hmat.2 0 (π.length - 1) hpos (by omega)]
  have hsub : ((liftPath val.length π hbound).drop 0).take (π.length - 1 - 0 + 1) =
      liftPath val.length π hbound := by
    rw [List.drop_zero, List.take_of_length_le (by simp; omega)]
  rw [hsub]
  simp

/-! ### Polynomial-time computability of `evalPathDP` -/

section PolyTimeDP

open ComputableInPolyTime

/-- `leafTable` is polynomial-time. -/
private theorem computableInPolyTime_leafTable :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × QBF ℕ => leafTable p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) (encList encNat)) encQBF) encBits := by
  set encQ := encPair (encPair (encList (encList encNat)) (encList encNat)) encQBF
  have hlist : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × QBF ℕ => leafTable p.1.1 p.1.2 p.2)
      encQ (encList encBool) := by
    unfold leafTable
    have hval : ComputableInPolyTime
        (fun q : ((List (List ℕ) × List ℕ) × QBF ℕ) × ℕ × ℕ =>
          q.1.1.1.getD (q.1.1.2.getD q.2.2 0) [])
        (encPair encQ (encPair encUnary encUnary)) (encList encNat) :=
      listGetD_binary [] (by fun_prop) (listGetDWithInput (by fun_prop) (by fun_prop) 0)
    have hbody : ComputableInPolyTime
        (fun q : (((List (List ℕ) × List ℕ) × QBF ℕ) × ℕ) × ℕ =>
          decide (q.1.2 ≤ q.2) &&
            evalQBFAtList (q.1.1.1.1.getD (q.1.1.1.2.getD q.2 0) []) q.1.1.2)
        (encPair (encPair encQ encUnary) encUnary) encBool := by
      have harg : ComputableInPolyTime
          (fun q : (((List (List ℕ) × List ℕ) × QBF ℕ) × ℕ) × ℕ =>
            (q.1.1, (q.1.2, q.2)))
          (encPair (encPair encQ encUnary) encUnary)
          (encPair encQ (encPair encUnary encUnary)) := by fun_prop
      have hv := hval.comp harg
      have hq : ComputableInPolyTime
          (fun q : (((List (List ℕ) × List ℕ) × QBF ℕ) × ℕ) × ℕ => q.1.1.2)
          (encPair (encPair encQ encUnary) encUnary) encQBF := by fun_prop
      have hev := computableInPolyTime_evalQBFAtList.comp (hv.prod hq)
      have hle : ComputableInPolyTime
          (fun q : (((List (List ℕ) × List ℕ) × QBF ℕ) × ℕ) × ℕ => decide (q.1.2 ≤ q.2))
          (encPair (encPair encQ encUnary) encUnary) encBool := by fun_prop
      exact bool_and.comp (hle.prod hev)
    refine flatMapWithInput (range.comp (by fun_prop)) ?_
    exact mapWithInput (range.comp (by fun_prop)) hbody
  exact (bits_encList_polyTime encBool).2.comp hlist

/-- `orTable` is polynomial-time. -/
private theorem computableInPolyTime_orTable :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => orTable p.1 p.2)
      (encPair encUnary (encList encBits)) encBits := by
  have hlist : ComputableInPolyTime (fun p : ℕ × List (List Bool) => orTable p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encBool) := by
    unfold orTable
    fun_prop
  exact (bits_encList_polyTime encBool).2.comp hlist

/-- `andTable` is polynomial-time. -/
private theorem computableInPolyTime_andTable :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => andTable p.1 p.2)
      (encPair encUnary (encList encBits)) encBits := by
  have hlist : ComputableInPolyTime (fun p : ℕ × List (List Bool) => andTable p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encBool) := by
    unfold andTable
    fun_prop
  exact (bits_encList_polyTime encBool).2.comp hlist

/-- `sandTwo` is polynomial-time. -/
private theorem computableInPolyTime_sandTwo :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => sandTwo p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits := by
  have hlist : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => sandTwo p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) (encList encBool) := by
    unfold sandTwo
    fun_prop
  exact (bits_encList_polyTime encBool).2.comp hlist

/-- `sandTable` is polynomial-time. -/
private theorem computableInPolyTime_sandTable :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => sandTable p.1 p.2)
      (encPair encUnary (encList encBits)) encBits := by
  set encP := encPair encUnary (encList encBits)
  have hinit : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) => p.2.headD (List.replicate (p.1 * p.1) false))
      encP encBits := by
    have hrep : ComputableInPolyTime
        (fun p : ℕ × List (List Bool) => List.replicate (p.1 * p.1) false)
        encP encBits :=
      (bits_encList_polyTime encBool).2.comp (replicate (by fun_prop) (const false))
    exact listHeadDWithInput (by fun_prop) hrep
  have hB : PolyBounded (fun p : ℕ × List (List Bool) => (encP p).length)
      (fun p => p.1 * p.1 + (encList encBits p.2).length) := by
    have h1 : PolyBounded (fun p : ℕ × List (List Bool) => (encP p).length) (fun p => p.1) :=
      (fst encUnary (encList encBits)).polyBounded
    have h2 : PolyBounded (fun p : ℕ × List (List Bool) => (encP p).length)
        (fun p => (encList encBits p.2).length) :=
      (snd encUnary (encList encBits)).polyBounded_length
    exact (h1.mul h1).add h2
  refine foldlWith (encA := encBits) (encL := encList encBits) (encB := encBits) (encP := encUnary)
    (par := Prod.fst) (list := fun p => p.2.tail) (step := sandTwo)
    (by fun_prop) (by fun_prop) hinit computableInPolyTime_sandTwo hB ?_
  intro p i _
  cases i with
  | zero =>
    simp only [List.take_zero, List.foldl_nil, encBits_apply]
    cases h : p.2 with
    | nil => simp
    | cons hd tl =>
      simp only [List.headD_cons, encList_cons, List.length_append, length_frame, encBits_apply]
      omega
  | succ k =>
    cases htk : p.2.tail.take (k + 1) using List.reverseRecOn with
    | nil =>
      simp only [List.foldl_nil, encBits_apply]
      cases h : p.2 with
      | nil => simp
      | cons hd tl =>
        simp only [List.headD_cons, encList_cons, List.length_append, length_frame, encBits_apply]
        omega
    | append_singleton xs x =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, encBits_apply]
      rw [sandTwo, length_flatMap_range_map]
      omega

/-- One step `dpStep` of the DP scan is polynomial-time. -/
private theorem computableInPolyTime_dpStep :
    ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × List (List Bool)) × ATToken =>
        dpStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encList encNat)) (encList encNat)) (encList encBits))
        encATToken)
      (encList encBits) := by
  set encVP := encPair (encList (encList encNat)) (encList encNat)
  set encQ := encPair (encPair encVP (encList encBits)) encATToken
  have hvp : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × List (List Bool)) × ATToken => p.1.1) encQ encVP :=
    (fst _ _).comp (fst _ _)
  have hst : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × List (List Bool)) × ATToken => p.1.2)
      encQ (encList encBits) := (snd _ _).comp (fst _ _)
  have hrep : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × List (List Bool)) × ATToken => p.2.toRep)
      encQ (encPair (encOption (encPair encAttackOp encUnary)) encQBF) :=
    computableInPolyTime_atToken_toRep.comp (snd _ _)
  have hopt : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × List (List Bool)) × ATToken => p.2.toRep.1)
      encQ (encOption (encPair encAttackOp encUnary)) := (fst _ _).comp hrep
  have hget : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × List (List Bool)) × ATToken =>
        p.2.toRep.1.getD (AttackOp.or, 0))
      encQ (encPair encAttackOp encUnary) :=
    optionGetDWithInput hopt (const (AttackOp.or, 0))
  have hop : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × List (List Bool)) × ATToken =>
        (p.2.toRep.1.getD (.or, 0)).1) encQ encAttackOp := (fst _ _).comp hget
  have hm : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × List (List Bool)) × ATToken => p.1.1.2.length)
      encQ encUnary := (length_list _).comp ((snd _ _).comp hvp)
  have hk : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × List (List Bool)) × ATToken =>
        (p.2.toRep.1.getD (.or, 0)).2 + 1) encQ encUnary :=
    unary_add' ((snd _ _).comp hget) (const 1)
  have hch : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × List (List Bool)) × ATToken =>
        p.1.2.take ((p.2.toRep.1.getD (.or, 0)).2 + 1)) encQ (encList encBits) :=
    listTakeWithInput hst hk
  have hrest : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × List (List Bool)) × ATToken =>
        p.1.2.drop ((p.2.toRep.1.getD (.or, 0)).2 + 1)) encQ (encList encBits) :=
    listDropWithInput hst hk
  have hnodeTbl : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × List (List Bool)) × ATToken =>
        match (p.2.toRep.1.getD (.or, 0)).1 with
        | .or => orTable p.1.1.2.length (p.1.2.take ((p.2.toRep.1.getD (.or, 0)).2 + 1))
        | .and => andTable p.1.1.2.length (p.1.2.take ((p.2.toRep.1.getD (.or, 0)).2 + 1))
        | .sand => sandTable p.1.1.2.length (p.1.2.take ((p.2.toRep.1.getD (.or, 0)).2 + 1)))
      encQ encBits := by
    have hcases := finite_cases (tagEncoding := encAttackOp)
      (branch := fun op (p : ((List (List ℕ) × List ℕ) × List (List Bool)) × ATToken) =>
        match op with
        | .or => orTable p.1.1.2.length (p.1.2.take ((p.2.toRep.1.getD (.or, 0)).2 + 1))
        | .and => andTable p.1.1.2.length (p.1.2.take ((p.2.toRep.1.getD (.or, 0)).2 + 1))
        | .sand => sandTable p.1.1.2.length (p.1.2.take ((p.2.toRep.1.getD (.or, 0)).2 + 1)))
      hop fun op => by
        cases op
        · simpa only [Function.comp_def] using computableInPolyTime_orTable.comp (hm.prod hch)
        · simpa only [Function.comp_def] using computableInPolyTime_andTable.comp (hm.prod hch)
        · simpa only [Function.comp_def] using computableInPolyTime_sandTable.comp (hm.prod hch)
    exact hcases
  have hleafTbl : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × List (List Bool)) × ATToken =>
        leafTable p.1.1.1 p.1.1.2 p.2.toRep.2) encQ encBits := by
    simpa only [Function.comp_def] using
      computableInPolyTime_leafTable.comp (hvp.prod ((snd _ _).comp hrep))
  have hcond : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × List (List Bool)) × ATToken => p.2.toRep.1.isSome)
      encQ encBool := optionIsSome hopt
  unfold dpStep
  exact ite' hcond (cons' hnodeTbl hrest) (cons' hleafTbl hst)

/-- Stack growth bound for `dpStep`: every step adds at most `2 * m * m + 1` bits to the encoded
stack. -/
private theorem length_encList_dpStep_le (val : List (List ℕ)) (π : List ℕ)
    (stack : List (List Bool)) (tok : ATToken) :
    (encList encBits (dpStep val π stack tok)).length ≤
      (encList encBits stack).length + (2 * (π.length * π.length) + 1) := by
  have hdrop_le : ∀ (l : List (List Bool)) (n : ℕ),
      (encList encBits (l.drop n)).length ≤ (encList encBits l).length := by
    intro l n
    induction l generalizing n with
    | nil => simp
    | cons a as ih =>
      cases n with
      | zero => simp
      | succ n =>
        simp only [List.drop_succ_cons, encList_cons, List.length_append]
        exact (ih n).trans (Nat.le_add_left _ _)
  unfold dpStep
  split_ifs with hnode
  · simp only [encList_cons, List.length_append, length_frame, encBits_apply]
    set k := (tok.toRep.1.getD (.or, 0)).2
    cases (tok.toRep.1.getD (.or, 0)).1 with
    | or =>
      rw [orTable, length_flatMap_range_map]
      have := hdrop_le stack (k + 1)
      omega
    | and =>
      rw [andTable, length_flatMap_range_map]
      have := hdrop_le stack (k + 1)
      omega
    | sand =>
      simp only [sandTable]
      cases hst : stack with
      | nil =>
        simp only [List.take_nil, List.drop_nil, List.tail_nil, List.headD_nil, List.foldl_nil,
          List.length_replicate, encList_nil, List.length_nil]
        omega
      | cons hd tl =>
        cases htk_tl : (tl.take k) using List.reverseRecOn with
        | nil =>
          simp only [List.take_succ_cons, List.drop_succ_cons, List.tail_cons, htk_tl,
            List.headD_cons, List.foldl_nil, encList_cons, List.length_append, length_frame,
            encBits_apply]
          have := hdrop_le tl k
          omega
        | append_singleton xs x =>
          simp only [List.take_succ_cons, List.tail_cons, htk_tl, List.foldl_append,
            List.foldl_cons, List.foldl_nil]
          rw [sandTwo, length_flatMap_range_map]
          have := hdrop_le (hd :: tl) (k + 1)
          omega
  · simp only [encList_cons, List.length_append, length_frame, encBits_apply]
    rw [leafTable, length_flatMap_range_map]
    omega

/-- **`evalPathDP` is computable in polynomial time**. -/
theorem computableInPolyTime_evalPathDP :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ × AttackTree ℕ =>
      evalPathDP p.1 p.2.1 p.2.2)
      (encPair (encList (encList encNat)) (encPair (encList encNat) encAttackTree)) encBool := by
  set encIn := encPair (encList (encList encNat)) (encPair (encList encNat) encAttackTree)
  have hval : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ × AttackTree ℕ => p.1)
      encIn (encList (encList encNat)) := fst _ _
  have hπ : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ × AttackTree ℕ => p.2.1)
      encIn (encList encNat) := (fst _ _).comp (snd _ _)
  have hτ : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ × AttackTree ℕ => p.2.2)
      encIn encAttackTree := (snd _ _).comp (snd _ _)
  have hm : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ × AttackTree ℕ => p.2.1.length)
      encIn encUnary := (length_list _).comp hπ
  have hpar : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ × AttackTree ℕ => (p.1, p.2.1))
      encIn (encPair (encList (encList encNat)) (encList encNat)) := hval.prod hπ
  have hrev : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ × AttackTree ℕ => p.2.2.tokens.reverse)
      encIn (encList encATToken) := by
    have htoks : ComputableInPolyTime
        (fun p : List (List ℕ) × List ℕ × AttackTree ℕ => p.2.2.tokens)
        encIn (encList encATToken) := computableInPolyTime_attackTree_tokens.comp hτ
    fun_prop
  have hgrowth : PolyBounded (fun p : List (List ℕ) × List ℕ × AttackTree ℕ => (encIn p).length)
      (fun p => 2 * (p.2.1.length * p.2.1.length) + 1) :=
    ((PolyBounded.const 2).mul (hm.polyBounded.mul hm.polyBounded)).add (.const 1)
  have hfold : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ × AttackTree ℕ =>
        p.2.2.tokens.reverse.foldl (dpStep p.1 p.2.1) []) encIn (encList encBits) := by
    have h := foldlWith_of_bounded_growth (encA := encATToken) (encL := encList encATToken)
      (encB := encList encBits) (encP := encPair (encList (encList encNat)) (encList encNat))
      (par := fun p : List (List ℕ) × List ℕ × AttackTree ℕ => (p.1, p.2.1))
      (list := fun p : List (List ℕ) × List ℕ × AttackTree ℕ => p.2.2.tokens.reverse)
      (init := fun _ => [])
      (step := fun q => dpStep q.1 q.2)
      hpar hrev (const []) computableInPolyTime_dpStep hgrowth
      (fun p st tok _ => length_encList_dpStep_le p.1 p.2.1 st tok)
    exact h
  unfold evalPathDP
  exact bitsGetDWithInput (listHeadDWithInput hfold (const [])) (unary_sub' hm (const 1)) false

end PolyTimeDP

end PathDP

/-! ### Path Membership (`PM` and `ArenaPM`) and Theorem `Thm:polytimemem` -/

section PathMembershipProblem

open ComputableInPolyTime

/-- An instance of the Path Membership problem `PM` over transition systems: a concrete finite
transition system `ts`, an attack tree `tree`, and a candidate path `path`. -/
@[ext]
structure PMInstance : Type where
  /-- Concrete transition system `S`. -/
  ts : ConcreteTS
  /-- Attack tree `τ`. -/
  tree : AttackTree ℕ
  /-- Candidate path `π` (sequence of state indices). -/
  path : List ℕ
  deriving DecidableEq

/-- Standard binary encoding of `PMInstance`. -/
def encPMInstance : PMInstance ↪ List Bool :=
  (⟨fun x => (x.ts, x.tree, x.path), fun a b h => by
    cases a; cases b
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl⟩ : PMInstance ↪ ConcreteTS × AttackTree ℕ × List ℕ).trans
    (encPair encConcreteTS (encPair encAttackTree (encList encNat)))

/-- Explicit formula for `encPMInstance`. -/
theorem encPMInstance_apply (x : PMInstance) :
    encPMInstance x =
      encPair encConcreteTS (encPair encAttackTree (encList encNat)) (x.ts, x.tree, x.path) := by
  rfl

/-- The **Path Membership problem `PM`** (Section 5): `(ts, τ, π) ∈ PM` iff `π` is a valid path
of `ts.toTS` belonging to `Paths_{ts}(τ)`. -/
@[expose]
def PM : Set PMInstance :=
  {x | ∃ hbound : ∀ s ∈ x.path, s < x.ts.val.length,
    liftPath x.ts.val.length x.path hbound ∈ pathSemantics x.ts.toTS x.tree}

/-- Decidable validity check for a path `π` in a concrete transition system `ts`. -/
@[expose]
def isValidTSPath (ts : ConcreteTS) (π : List ℕ) : Bool :=
  !π.isEmpty &&
  (π.all fun s => decide (s < ts.val.length)) &&
  ((List.range (π.length - 1)).all fun i =>
    ts.edges.contains (π.getD i 0, π.getD (i + 1) 0))

/-- `isValidTSPath ts π = true` iff `π` lifts to a valid path of `ts.toTS`. -/
theorem isValidTSPath_eq_true_iff (ts : ConcreteTS) (π : List ℕ) :
    isValidTSPath ts π = true ↔
      ∃ hbound : ∀ s ∈ π, s < ts.val.length,
        ts.toTS.IsPath (liftPath ts.val.length π hbound) := by
  simp only [isValidTSPath, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.mem_range, List.contains_eq_mem, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hne, hbound⟩, hedges⟩
    refine ⟨hbound, (IsStepChain.iff_forall_getElem).mpr ⟨by simp [hne], fun i hi => ?_⟩⟩
    simp only [length_liftPath] at hi
    have hgi := hedges i (by omega)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi] at hgi
    simpa [ConcreteTS.toTS_trans] using hgi
  · rintro ⟨hbound, hpath⟩
    obtain ⟨hne, hsteps⟩ := (IsStepChain.iff_forall_getElem).mp hpath
    have hne' : π ≠ [] := by simpa using hne
    refine ⟨⟨hne', hbound⟩, fun i hi => ?_⟩
    have hst := hsteps i (by simp; omega)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    simpa [ConcreteTS.toTS_trans] using hst

/-- Polynomial-time decider for `PM`. -/
@[expose]
def pmDecide (x : PMInstance) : Bool :=
  isValidTSPath x.ts x.path && evalPathDP x.ts.val x.path x.tree

/-- `pmDecide` decides `PM` exactly. -/
theorem pmDecide_eq_true_iff (x : PMInstance) : pmDecide x = true ↔ x ∈ PM := by
  simp only [pmDecide, Bool.and_eq_true, isValidTSPath_eq_true_iff, PM, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hbound, hpath⟩, hdp⟩
    exact ⟨hbound, (evalPathDP_eq_true_iff x.ts.val x.ts.toTS (fun _ => rfl) x.path hbound
      hpath x.tree).mp hdp⟩
  · rintro ⟨hbound, hsem⟩
    have hpath := pathSemantics_subset_paths x.ts.toTS x.tree hsem
    exact ⟨⟨hbound, hpath⟩, (evalPathDP_eq_true_iff x.ts.val x.ts.toTS (fun _ => rfl) x.path
      hbound hpath x.tree).mpr hsem⟩

private theorem computableInPolyTime_pm_rep :
    ComputableInPolyTime (fun x : PMInstance => (x.ts, x.tree, x.path)) encPMInstance
      (encPair encConcreteTS (encPair encAttackTree (encList encNat))) :=
  of_eq fun _ => rfl

/-- Projecting `PMInstance.ts` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_pm_ts :
    ComputableInPolyTime PMInstance.ts encPMInstance encConcreteTS :=
  (fst _ _).comp computableInPolyTime_pm_rep

/-- Projecting `PMInstance.tree` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_pm_tree :
    ComputableInPolyTime PMInstance.tree encPMInstance encAttackTree :=
  (fst _ _).comp ((snd _ _).comp computableInPolyTime_pm_rep)

/-- Projecting `PMInstance.path` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_pm_path :
    ComputableInPolyTime PMInstance.path encPMInstance (encList encNat) :=
  (snd _ _).comp ((snd _ _).comp computableInPolyTime_pm_rep)

/-- `isValidTSPath` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isValidTSPath :
    ComputableInPolyTime (fun p : ConcreteTS × List ℕ => isValidTSPath p.1 p.2)
      (encPair encConcreteTS (encList encNat)) encBool := by
  set encQ := encPair encConcreteTS (encList encNat)
  have hts : ComputableInPolyTime (fun p : ConcreteTS × List ℕ => p.1)
      encQ encConcreteTS := fst _ _
  have hπ : ComputableInPolyTime (fun p : ConcreteTS × List ℕ => p.2)
      encQ (encList encNat) := snd _ _
  have h1 : ComputableInPolyTime (fun p : ConcreteTS × List ℕ => !p.2.isEmpty) encQ encBool := by
    fun_prop
  have h2 : ComputableInPolyTime
      (fun p : ConcreteTS × List ℕ => p.2.all fun s => decide (s < p.1.val.length))
      encQ encBool := by
    refine allWithInput hπ ?_
    have hs : ComputableInPolyTime (fun q : (ConcreteTS × List ℕ) × ℕ => q.2)
        (encPair encQ encNat) encNat := snd _ _
    have hlen : ComputableInPolyTime (fun q : (ConcreteTS × List ℕ) × ℕ => q.1.1.val.length)
        (encPair encQ encNat) encNat :=
      unary_to_binary.comp
        ((length_list _).comp (computableInPolyTime_concreteTS_val.comp (hts.comp (fst _ _))))
    exact binary_lt' hs hlen
  have h3 : ComputableInPolyTime
      (fun p : ConcreteTS × List ℕ => (List.range (p.2.length - 1)).all fun i =>
        p.1.edges.contains (p.2.getD i 0, p.2.getD (i + 1) 0)) encQ encBool := by
    refine allWithInput (range.comp (unary_sub' ((length_list _).comp hπ) (const 1))) ?_
    have hπq : ComputableInPolyTime (fun q : (ConcreteTS × List ℕ) × ℕ => q.1.2)
        (encPair encQ encUnary) (encList encNat) := hπ.comp (fst _ _)
    have hi : ComputableInPolyTime (fun q : (ConcreteTS × List ℕ) × ℕ => q.2)
        (encPair encQ encUnary) encUnary := snd _ _
    have hedges : ComputableInPolyTime
        (fun q : (ConcreteTS × List ℕ) × ℕ => q.1.1.edges)
        (encPair encQ encUnary) (encList (encPair encNat encNat)) :=
      computableInPolyTime_concreteTS_edges.comp (hts.comp (fst _ _))
    have hp : ComputableInPolyTime
        (fun q : (ConcreteTS × List ℕ) × ℕ => (q.1.2.getD q.2 0, q.1.2.getD (q.2 + 1) 0))
        (encPair encQ encUnary) (encPair encNat encNat) :=
      (listGetDWithInput hπq hi 0).prod (listGetDWithInput hπq (unary_add' hi (const 1)) 0)
    have hmem : ComputableInPolyTime
        (fun q : (ConcreteTS × List ℕ) × ℕ =>
          q.1.1.edges.any fun e => decide (e = (q.1.2.getD q.2 0, q.1.2.getD (q.2 + 1) 0)))
        (encPair encQ encUnary) encBool :=
      anyWithInput hedges (decide_eq' (snd _ _) (hp.comp (fst _ _)))
    convert hmem using 1
    funext q
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true]
    exact ⟨fun hm => ⟨_, hm, rfl⟩, fun ⟨_, hm, he⟩ => he ▸ hm⟩
  unfold isValidTSPath
  exact bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)

/-- `pmDecide` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_pmDecide :
    ComputableInPolyTime pmDecide encPMInstance encBool := by
  unfold pmDecide
  have h1 := computableInPolyTime_isValidTSPath.comp
    (computableInPolyTime_pm_ts.prod computableInPolyTime_pm_path)
  have h2 := computableInPolyTime_evalPathDP.comp
    ((computableInPolyTime_concreteTS_val.comp computableInPolyTime_pm_ts).prod
      (computableInPolyTime_pm_path.prod computableInPolyTime_pm_tree))
  exact bool_and.comp (h1.prod h2)

/-- **Theorem `Thm:polytimemem` (`PM ∈ P`, transition-system formulation)** (`main.tex:899-903`):
the Path Membership problem `PM` is decidable in polynomial time. -/
theorem PM_mem_P : PM ∈ P encPMInstance :=
  ⟨pmDecide, computableInPolyTime_pmDecide, fun x => (pmDecide_eq_true_iff x).symm⟩

/-! ### Game-arena formulation `ArenaPM ∈ P` -/

/-- An instance of the Path Membership problem `PM` over concurrent game arenas: a concrete finite
game arena `arena`, an attack tree `tree`, and a candidate path `path`. -/
@[ext]
structure ArenaPMInstance : Type where
  /-- Concrete concurrent game arena `G`. -/
  arena : ConcreteGameArena
  /-- Attack tree `τ`. -/
  tree : AttackTree ℕ
  /-- Candidate path `π` (sequence of position indices). -/
  path : List ℕ
  deriving DecidableEq

/-- Standard binary encoding of `ArenaPMInstance`. -/
def encArenaPMInstance : ArenaPMInstance ↪ List Bool :=
  (⟨fun x => (x.arena, x.tree, x.path), fun a b h => by
    cases a; cases b
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl⟩ : ArenaPMInstance ↪ ConcreteGameArena × AttackTree ℕ × List ℕ).trans
    (encPair encConcreteGameArena (encPair encAttackTree (encList encNat)))

/-- Explicit formula for `encArenaPMInstance`. -/
theorem encArenaPMInstance_apply (x : ArenaPMInstance) :
    encArenaPMInstance x =
      encPair encConcreteGameArena (encPair encAttackTree (encList encNat))
        (x.arena, x.tree, x.path) := by
  rfl

/-- The **Path Membership problem over game arenas `ArenaPM`** (Section 5):
`(G, τ, π) ∈ ArenaPM` iff `π` is a valid path of `G` belonging to `Paths_G(τ)`. -/
@[expose]
def ArenaPM : Set ArenaPMInstance :=
  {x | ∃ hbound : ∀ s ∈ x.path, s < x.arena.val.length,
    liftPath x.arena.val.length x.path hbound ∈ arenaPathSemantics x.arena.toGameArena x.tree}

/-- Decidable check whether there is a concurrent transition from `u` to `v` in `G`. -/
@[expose]
def hasArenaEdge (G : ConcreteGameArena) (u v : ℕ) : Bool :=
  (List.range (G.numAct₁ + 1)).any fun a₁ =>
    (List.range (G.numAct₂ + 1)).any fun a₂ =>
      decide (G.stepPos u a₁ a₂ = v)

/-- Decidable validity check for a path `π` in a concrete game arena `G`. -/
@[expose]
def isValidArenaPath (G : ConcreteGameArena) (π : List ℕ) : Bool :=
  !π.isEmpty &&
  (π.all fun s => decide (s < G.val.length)) &&
  ((List.range (π.length - 1)).all fun i =>
    hasArenaEdge G (π.getD i 0) (π.getD (i + 1) 0))

/-- `isValidArenaPath G π = true` iff `π` lifts to a valid path of `G.toGameArena`. -/
theorem isValidArenaPath_eq_true_iff (G : ConcreteGameArena) (π : List ℕ) :
    isValidArenaPath G π = true ↔
      ∃ hbound : ∀ s ∈ π, s < G.val.length,
        G.toGameArena.toTransitionSystem.IsPath (liftPath G.val.length π hbound) := by
  simp only [isValidArenaPath, hasArenaEdge, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hne, hbound⟩, hedges⟩
    refine ⟨hbound, (IsStepChain.iff_forall_getElem).mpr ⟨by simp [hne], fun i hi => ?_⟩⟩
    simp only [length_liftPath] at hi
    obtain ⟨a₁, ha₁, a₂, ha₂, hstep⟩ := hedges i (by omega)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi] at hstep
    refine ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, Fin.ext ?_⟩
    simpa [ConcreteGameArena.toGameArena_trans_val, getElem_liftPath] using hstep
  · rintro ⟨hbound, hpath⟩
    obtain ⟨hne, hsteps⟩ := (IsStepChain.iff_forall_getElem).mp hpath
    have hne' : π ≠ [] := by simpa using hne
    refine ⟨⟨hne', hbound⟩, fun i hi => ?_⟩
    obtain ⟨a₁, a₂, hst⟩ := hsteps i (by simp; omega)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    refine ⟨a₁.val, a₁.isLt, a₂.val, a₂.isLt, ?_⟩
    have hval := congrArg Fin.val hst
    simpa [ConcreteGameArena.toGameArena_trans_val, getElem_liftPath] using hval

/-- Polynomial-time decider for `ArenaPM`. -/
@[expose]
def arenaPMDecide (x : ArenaPMInstance) : Bool :=
  isValidArenaPath x.arena x.path && evalPathDP x.arena.val x.path x.tree

/-- `arenaPMDecide` decides `ArenaPM` exactly. -/
theorem arenaPMDecide_eq_true_iff (x : ArenaPMInstance) :
    arenaPMDecide x = true ↔ x ∈ ArenaPM := by
  simp only [arenaPMDecide, Bool.and_eq_true, isValidArenaPath_eq_true_iff, ArenaPM,
    Set.mem_ofPred_eq, mem_arenaPathSemantics]
  constructor
  · rintro ⟨⟨hbound, hpath⟩, hdp⟩
    exact ⟨hbound, (evalPathDP_eq_true_iff x.arena.val x.arena.toGameArena.toTransitionSystem
      (fun _ => rfl) x.path hbound hpath x.tree).mp hdp⟩
  · rintro ⟨hbound, hsem⟩
    have hpath := pathSemantics_subset_paths x.arena.toGameArena.toTransitionSystem x.tree hsem
    exact ⟨⟨hbound, hpath⟩, (evalPathDP_eq_true_iff x.arena.val
      x.arena.toGameArena.toTransitionSystem (fun _ => rfl) x.path hbound hpath x.tree).mpr hsem⟩

/-- `hasArenaEdge` is computable in polynomial time. -/
theorem computableInPolyTime_hasArenaEdge :
    ComputableInPolyTime (fun p : ConcreteGameArena × ℕ × ℕ => hasArenaEdge p.1 p.2.1 p.2.2)
      (encPair encConcreteGameArena (encPair encNat encNat)) encBool := by
  unfold hasArenaEdge
  set encQ := encPair encConcreteGameArena (encPair encNat encNat)
  have hG : ComputableInPolyTime (fun p : ConcreteGameArena × ℕ × ℕ => p.1)
      encQ encConcreteGameArena := fst _ _
  have h1 : ComputableInPolyTime (fun p : ConcreteGameArena × ℕ × ℕ => p.1.numAct₁ + 1)
      encQ encUnary := unary_add' (computableInPolyTime_arena_numAct₁.comp hG) (const 1)
  refine anyWithInput (range.comp h1) ?_
  have h2 : ComputableInPolyTime (fun q : (ConcreteGameArena × ℕ × ℕ) × ℕ => q.1.1.numAct₂ + 1)
      (encPair encQ encUnary) encUnary :=
    unary_add' (computableInPolyTime_arena_numAct₂.comp (hG.comp (fst _ _))) (const 1)
  refine anyWithInput (range.comp h2) ?_
  set encR := encPair (encPair encQ encUnary) encUnary
  have hrG : ComputableInPolyTime
      (fun r : ((ConcreteGameArena × ℕ × ℕ) × ℕ) × ℕ => r.1.1.1)
      encR encConcreteGameArena := hG.comp ((fst _ _).comp (fst _ _))
  have hru : ComputableInPolyTime
      (fun r : ((ConcreteGameArena × ℕ × ℕ) × ℕ) × ℕ => r.1.1.2.1)
      encR encNat := (fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hrv : ComputableInPolyTime
      (fun r : ((ConcreteGameArena × ℕ × ℕ) × ℕ) × ℕ => r.1.1.2.2)
      encR encNat := (snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hra₁ : ComputableInPolyTime
      (fun r : ((ConcreteGameArena × ℕ × ℕ) × ℕ) × ℕ => r.1.2)
      encR encUnary := (snd _ _).comp (fst _ _)
  have hra₂ : ComputableInPolyTime
      (fun r : ((ConcreteGameArena × ℕ × ℕ) × ℕ) × ℕ => r.2)
      encR encUnary := snd _ _
  have hstep : ComputableInPolyTime
      (fun r : ((ConcreteGameArena × ℕ × ℕ) × ℕ) × ℕ => r.1.1.1.stepPos r.1.1.2.1 r.1.2 r.2)
      encR encNat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_stepPos.comp (hrG.prod (hru.prod (hra₁.prod hra₂)))
  exact decide_eq' hstep hrv

/-- `isValidArenaPath` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isValidArenaPath :
    ComputableInPolyTime (fun p : ConcreteGameArena × List ℕ => isValidArenaPath p.1 p.2)
      (encPair encConcreteGameArena (encList encNat)) encBool := by
  set encQ := encPair encConcreteGameArena (encList encNat)
  have hG : ComputableInPolyTime (fun p : ConcreteGameArena × List ℕ => p.1)
      encQ encConcreteGameArena := fst _ _
  have hπ : ComputableInPolyTime (fun p : ConcreteGameArena × List ℕ => p.2)
      encQ (encList encNat) := snd _ _
  have h1 : ComputableInPolyTime (fun p : ConcreteGameArena × List ℕ => !p.2.isEmpty)
      encQ encBool := by fun_prop
  have h2 : ComputableInPolyTime
      (fun p : ConcreteGameArena × List ℕ => p.2.all fun s => decide (s < p.1.val.length))
      encQ encBool := by
    refine allWithInput hπ ?_
    have hs : ComputableInPolyTime (fun q : (ConcreteGameArena × List ℕ) × ℕ => q.2)
        (encPair encQ encNat) encNat := snd _ _
    have hlen : ComputableInPolyTime
        (fun q : (ConcreteGameArena × List ℕ) × ℕ => q.1.1.val.length)
        (encPair encQ encNat) encNat :=
      unary_to_binary.comp
        ((length_list _).comp (computableInPolyTime_arena_val.comp (hG.comp (fst _ _))))
    exact binary_lt' hs hlen
  have h3 : ComputableInPolyTime
      (fun p : ConcreteGameArena × List ℕ => (List.range (p.2.length - 1)).all fun i =>
        hasArenaEdge p.1 (p.2.getD i 0) (p.2.getD (i + 1) 0)) encQ encBool := by
    refine allWithInput (range.comp (unary_sub' ((length_list _).comp hπ) (const 1))) ?_
    have hπq : ComputableInPolyTime (fun q : (ConcreteGameArena × List ℕ) × ℕ => q.1.2)
        (encPair encQ encUnary) (encList encNat) := hπ.comp (fst _ _)
    have hi : ComputableInPolyTime (fun q : (ConcreteGameArena × List ℕ) × ℕ => q.2)
        (encPair encQ encUnary) encUnary := snd _ _
    have harg : ComputableInPolyTime
        (fun q : (ConcreteGameArena × List ℕ) × ℕ =>
          (q.1.1, (q.1.2.getD q.2 0, q.1.2.getD (q.2 + 1) 0)))
        (encPair encQ encUnary) (encPair encConcreteGameArena (encPair encNat encNat)) :=
      (hG.comp (fst _ _)).prod
        ((listGetDWithInput hπq hi 0).prod (listGetDWithInput hπq (unary_add' hi (const 1)) 0))
    exact computableInPolyTime_hasArenaEdge.comp harg
  unfold isValidArenaPath
  exact bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)

/-- `arenaPMDecide` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_arenaPMDecide :
    ComputableInPolyTime arenaPMDecide encArenaPMInstance encBool := by
  have hrep : ComputableInPolyTime (fun x : ArenaPMInstance => (x.arena, x.tree, x.path))
      encArenaPMInstance
      (encPair encConcreteGameArena (encPair encAttackTree (encList encNat))) :=
    of_eq fun _ => rfl
  have ha : ComputableInPolyTime ArenaPMInstance.arena encArenaPMInstance encConcreteGameArena :=
    (fst _ _).comp hrep
  have ht : ComputableInPolyTime ArenaPMInstance.tree encArenaPMInstance encAttackTree :=
    (fst _ _).comp ((snd _ _).comp hrep)
  have hp : ComputableInPolyTime ArenaPMInstance.path encArenaPMInstance (encList encNat) :=
    (snd _ _).comp ((snd _ _).comp hrep)
  unfold arenaPMDecide
  have h1 := computableInPolyTime_isValidArenaPath.comp (ha.prod hp)
  have h2 := computableInPolyTime_evalPathDP.comp
    ((computableInPolyTime_arena_val.comp ha).prod (hp.prod ht))
  exact bool_and.comp (h1.prod h2)

/-- **Theorem `Thm:polytimemem` (`PM ∈ P`, game-arena formulation)** (`main.tex:899-903`):
the Path Membership problem over concurrent game arenas is decidable in polynomial time. -/
theorem ArenaPM_mem_P : ArenaPM ∈ P encArenaPMInstance :=
  ⟨arenaPMDecide, computableInPolyTime_arenaPMDecide, fun x => (arenaPMDecide_eq_true_iff x).symm⟩

end PathMembershipProblem

end Papers.arxiv_2209_10322
