module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastiaan Brand, Thomas Bäck, Alfons
   Laarman, "A Decision Diagram Operation for Reachability", arXiv:2212.03684,
   https://arxiv.org/abs/2212.03684, DOI: https://doi.org/10.1007/978-3-031-27481-7_29. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_03684.Defs
public import Papers.arxiv_2212_03684.SymbolicTS

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.CongrExclamation

/-!
# Decision Diagram Operations and Breadth-First Reachability

This module formalizes decision diagram manipulation operations (`MakeNode`, `Union`, `Inter`,
`Image`), canonical function-to-diagram construction (`ofFun` / `equivFun`), the Shannon
decomposition of `Image`, and the baseline breadth-first search (BFS) reachability algorithm from
Sections 2.3, 2.5, 3.4, and Appendix A (`main.tex:493-539, 584-627, 924-941, 1194-1230`) of
Sebastiaan Brand, Thomas Bäck, and Alfons Laarman,
*A Decision Diagram Operation for Reachability* (`arXiv:2212.03684`).

## Main definitions

- `Papers.arxiv_2212_03684.suffixRel`: relation restricting transitions to suffix coordinates
  `t ≥ k` (equals `R` at `k = 0`).
- `Papers.arxiv_2212_03684.DecisionDiagram.QuasiMDDAt.makeNode`, `union`, `unionFin`, `inter`,
  `image`, `ofFun`, `reachBfs`, `reachBfsSteps`: canonical quasi-reduced MDD operations and BFS.
- `Papers.arxiv_2212_03684.DecisionDiagram.ROMDDAt.makeNode`, `union`, `unionFin`, `inter`,
  `image`, `ofFun`, `reachBfs`, `reachBfsSteps`: canonical Bryant-reduced ROMDD/ROBDD operations
  and BFS.

## Main results

- `Papers.arxiv_2212_03684.DecisionDiagram.QuasiMDD.equivFun`,
  `Papers.arxiv_2212_03684.DecisionDiagram.ROMDD.equivFun`: exact canonical bijections with
  Boolean functions `(Fin n → Fin m) → Bool`.
- `Papers.arxiv_2212_03684.DecisionDiagram.QuasiMDDAt.stateSet_image`,
  `Papers.arxiv_2212_03684.DecisionDiagram.ROMDDAt.stateSet_image`: correctness of symbolic
  `Image` (Eq. 3, `main.tex:599`).
- `Papers.arxiv_2212_03684.DecisionDiagram.QuasiMDDAt.cofactor_image`,
  `Papers.arxiv_2212_03684.DecisionDiagram.ROMDDAt.cofactor_image`: Shannon decomposition of
  `Image` (`main.tex:1215`).
- `Papers.arxiv_2212_03684.DecisionDiagram.QuasiMDDAt.stateSet_reachBfs`,
  `Papers.arxiv_2212_03684.DecisionDiagram.ROMDDAt.stateSet_reachBfs`: correctness of BFS
  reachability (Algorithm A1, `main.tex:930-935, 1205-1210`).
-/

public section

namespace Papers.arxiv_2212_03684

/-! ### Suffix-restricted transition relations -/

/-- Transition relation `R` restricted to transitions that leave all prefix coordinates `t < k`
unchanged. At level `k = 0`, `suffixRel 0 R` is identically `R`. -/
def suffixRel {m n : ℕ} (k : ℕ) (R : (Fin n → Fin m) → (Fin n → Fin m) → Prop)
    (x y : Fin n → Fin m) : Prop :=
  (∀ t : Fin n, t.val < k → x t = y t) ∧ R x y

/-- At level `0`, `suffixRel 0 R` coincides with `R`. -/
@[simp]
theorem suffixRel_zero {m n : ℕ} (R : (Fin n → Fin m) → (Fin n → Fin m) → Prop) :
    suffixRel 0 R = R := by
  funext x y
  apply propext
  simp [suffixRel]

/-- Membership characterization of `suffixRel`. -/
theorem suffixRel_iff {m n k : ℕ} {R : (Fin n → Fin m) → (Fin n → Fin m) → Prop}
    {x y : Fin n → Fin m} :
    suffixRel k R x y ↔ (∀ t : Fin n, t.val < k → x t = y t) ∧ R x y :=
  Iff.rfl

/-- Congruence for `suffixRel` in the underlying relation. -/
theorem suffixRel_congr {m n k : ℕ} {R₁ R₂ : (Fin n → Fin m) → (Fin n → Fin m) → Prop}
    (h : ∀ x y, R₁ x y ↔ R₂ x y) : suffixRel k R₁ = suffixRel k R₂ := by
  funext x y
  apply propext
  simp only [suffixRel_iff, h]

/-- `suffixRel` of the empty relation is the empty relation. -/
@[simp]
theorem suffixRel_bot {m n k : ℕ} :
    suffixRel (m := m) (n := n) k (fun _ _ => False) = fun _ _ => False := by
  funext x y
  apply propext
  simp [suffixRel]

/-- Membership characterization of `relImage` under `suffixRel`. -/
theorem mem_relImage_suffixRel {m n k : ℕ} {S : Set (Fin n → Fin m)}
    {R : (Fin n → Fin m) → (Fin n → Fin m) → Prop} {y : Fin n → Fin m} :
    y ∈ relImage S (suffixRel k R) ↔
      ∃ x ∈ S, (∀ t : Fin n, t.val < k → x t = y t) ∧ R x y := by
  simp only [mem_relImage, suffixRel]

/-- Terminal case 4 at arbitrary level `k ≤ n`: if `S` depends only on coordinates `≥ k` and is
nonempty, then every state is reachable under `suffixRel k (fun _ _ => True)`. -/
theorem reachableStates_suffixRel_top {m n k : ℕ} {S : Set (Fin n → Fin m)}
    (hS_indep : ∀ x y : Fin n → Fin m, (∀ t : Fin n, k ≤ t.val → x t = y t) → (x ∈ S ↔ y ∈ S))
    (hS_ne : S.Nonempty) :
    reachableStates S (suffixRel k (fun _ _ => True)) = Set.univ := by
  ext y
  simp only [mem_reachableStates, Set.mem_univ, iff_true]
  obtain ⟨x₀, hx₀⟩ := hS_ne
  let x : Fin n → Fin m := fun t => if t.val < k then y t else x₀ t
  have hx : x ∈ S := (hS_indep x x₀ (fun t ht => by
    have hnot : ¬ t.val < k := by omega
    simp only [x, hnot, ↓reduceIte])).mpr hx₀
  refine ⟨x, hx, Relation.ReflTransGen.single ⟨fun t ht => ?_, trivial⟩⟩
  simp only [x, ht, ↓reduceIte]

/-- Shared Shannon decomposition step for `relImage` under `suffixRel`: updating coordinate `k` of
the target `y` to `j` decomposes into an existential over coordinate `k` of the source `x`. -/
private theorem mem_relImage_suffixRel_shannon_iff {m n k : ℕ} (hk : k < n)
    (S : Set (Fin n → Fin m)) (R : (Fin n → Fin m) → (Fin n → Fin m) → Prop)
    (y : Fin n → Fin m) (j : Fin m) :
    Function.update y ⟨k, hk⟩ j ∈ relImage S (suffixRel k R) ↔
      ∃ i : Fin m, y ∈ relImage {x | Function.update x ⟨k, hk⟩ i ∈ S}
        (suffixRel (k + 1) fun x z =>
          R (Function.update x ⟨k, hk⟩ i) (Function.update z ⟨k, hk⟩ j)) := by
  simp only [mem_relImage_suffixRel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hxS, hxeq, hxR⟩
    refine ⟨x ⟨k, hk⟩, Function.update x ⟨k, hk⟩ (y ⟨k, hk⟩), ?_, ?_, ?_⟩
    · simpa only [Function.update_idem, Function.update_eq_self] using hxS
    · intro t ht
      by_cases htk : t = ⟨k, hk⟩
      · subst htk; simp
      · simp only [Function.update_of_ne htk]
        have hval : t.val ≠ k := fun h => htk (Fin.ext h)
        have hy := hxeq t (by omega)
        rwa [Function.update_of_ne htk] at hy
    · simpa only [Function.update_idem, Function.update_eq_self] using hxR
  · rintro ⟨i, x', hx'S, hx'eq, hx'R⟩
    refine ⟨Function.update x' ⟨k, hk⟩ i, hx'S, ?_, hx'R⟩
    intro t ht
    have hne : t ≠ ⟨k, hk⟩ := fun heq => by
      have := congrArg Fin.val heq
      dsimp only at this
      omega
    simp only [Function.update_of_ne hne]
    exact hx'eq t (by omega)

namespace DecisionDiagram

/-! ### `QuasiMDDAt` operations: `MakeNode`, `Union`, `Inter`, `Image`, `ofFun`, `BFS` -/

namespace QuasiMDDAt

/-- `MakeNode` for constant-reduced quasi-MDDs (`main.tex:522`): collapses all-`0` children to
`leaf false`, all-`1` children to `leaf true`, and otherwise constructs a branch at level `k`. -/
def makeNode {m n k : ℕ} (hk : k < n) (ch : Fin m → QuasiMDDAt m n (k + 1)) :
    QuasiMDDAt m n k :=
  if hF : ∀ a : Fin m, ch a = leaf false then
    leaf false
  else if hT : ∀ a : Fin m, ch a = leaf true then
    leaf true
  else
    ⟨.branch k (fun a => (ch a).toDiagram), by
      rw [isQuasiReduced_branch_iff]
      refine ⟨rfl, hk, ?_, ?_, fun a => (ch a).quasiReduced⟩
      · by_contra hall
        push Not at hall
        exact hF fun a => QuasiMDDAt.ext (by rw [QuasiMDDAt.toDiagram_leaf]; exact hall a)
      · by_contra hall
        push Not at hall
        exact hT fun a => QuasiMDDAt.ext (by rw [QuasiMDDAt.toDiagram_leaf]; exact hall a)⟩

/-- Evaluating `QuasiMDDAt.makeNode` follows branch `x ⟨k, hk⟩`. -/
@[simp]
theorem eval_makeNode {m n k : ℕ} (hk : k < n)
    (ch : Fin m → QuasiMDDAt m n (k + 1)) (x : Fin n → Fin m) :
    (makeNode hk ch).eval x = (ch (x ⟨k, hk⟩)).eval x := by
  unfold makeNode
  split_ifs with hF hT
  · rw [eval_leaf, hF (x ⟨k, hk⟩), eval_leaf]
  · rw [eval_leaf, hT (x ⟨k, hk⟩), eval_leaf]
  · rw [QuasiMDDAt.eval_eq_toDiagram_eval, QuasiMDDAt.eval_eq_toDiagram_eval]
    exact eval_branch k (fun a => (ch a).toDiagram) x hk

/-- Cofactoring `QuasiMDDAt.makeNode hk ch` at value `a` recovers `ch a`. -/
@[simp]
theorem cofactor_makeNode {m n k : ℕ} [NeZero m] (hk : k < n)
    (ch : Fin m → QuasiMDDAt m n (k + 1)) (a : Fin m) :
    (makeNode hk ch).cofactor a = ch a := by
  apply eq_of_eval_eq
  intro x
  rw [eval_cofactor _ hk a x, eval_makeNode hk ch, Function.update_self]
  exact (ch a).eval_congr_of_level fun t ht => by
    have hne : t ≠ ⟨k, hk⟩ := fun heq => by
      have := congrArg Fin.val heq
      dsimp only at this
      omega
    exact Function.update_of_ne hne a x

/-- Recombining all cofactors of a `QuasiMDDAt` with `makeNode` recovers the original diagram. -/
@[simp]
theorem makeNode_cofactor {m n k : ℕ} [NeZero m] (hk : k < n) (d : QuasiMDDAt m n k) :
    makeNode hk (fun a => d.cofactor a) = d := by
  apply eq_of_eval_eq
  intro x
  rw [eval_makeNode hk, eval_cofactor d hk, Function.update_eq_self]

/-- Constructs the unique canonical `QuasiMDDAt m n k` representing any function
`f : (Fin n → Fin m) → Bool` that depends only on coordinates `≥ k`. -/
def ofFunAt {m n : ℕ} [NeZero m] (f : (Fin n → Fin m) → Bool) :
    (k : ℕ) → QuasiMDDAt m n k
  | k =>
    if hk : k < n then
      makeNode hk fun a =>
        ofFunAt (fun x => f (Function.update x ⟨k, hk⟩ a)) (k + 1)
    else
      leaf (f (fun _ => 0))
termination_by k => n - k

/-- Evaluation of `ofFunAt` agrees with `f` whenever `f` ignores coordinates `< k`. -/
theorem eval_ofFunAt {m n : ℕ} [NeZero m] :
    ∀ (k : ℕ) (f : (Fin n → Fin m) → Bool),
      (∀ x y : Fin n → Fin m, (∀ t : Fin n, k ≤ t.val → x t = y t) → f x = f y) →
        ∀ x : Fin n → Fin m, (ofFunAt f k).eval x = f x
  | k, f, hf, x => by
    rw [ofFunAt]
    split_ifs with hk
    · rw [eval_makeNode hk]
      have hf' : ∀ (a : Fin m) (u v : Fin n → Fin m),
          (∀ t : Fin n, k + 1 ≤ t.val → u t = v t) →
            f (Function.update u ⟨k, hk⟩ a) = f (Function.update v ⟨k, hk⟩ a) := by
        intro a u v huv
        apply hf
        intro t ht
        by_cases htk : t = ⟨k, hk⟩
        · subst htk; simp
        · rw [Function.update_of_ne htk, Function.update_of_ne htk]
          apply huv t
          have hval : t.val ≠ k := fun h => htk (Fin.ext h)
          omega
      rw [eval_ofFunAt (k + 1) _ (hf' (x ⟨k, hk⟩)) x, Function.update_eq_self]
    · rw [eval_leaf]
      apply hf
      intro t ht
      omega
termination_by k => n - k

/-- Constructs the unique canonical `QuasiMDD m n` representing `f : (Fin n → Fin m) → Bool`. -/
def ofFun {m n : ℕ} [NeZero m] (f : (Fin n → Fin m) → Bool) : QuasiMDD m n :=
  ofFunAt f 0

/-- Evaluation of `QuasiMDDAt.ofFun f` equals `f`. -/
@[simp]
theorem eval_ofFun {m n : ℕ} [NeZero m] (f : (Fin n → Fin m) → Bool) (x : Fin n → Fin m) :
    (ofFun f).eval x = f x :=
  eval_ofFunAt 0 f (fun _ _ h => congrArg f (funext fun t => h t (Nat.zero_le _))) x

/-- `stateFinset` of `QuasiMDDAt.ofFun f` is `Finset.univ.filter (fun x => f x = true)`. -/
theorem stateFinset_ofFun {m n : ℕ} [NeZero m] (f : (Fin n → Fin m) → Bool) :
    (ofFun f).stateFinset = Finset.univ.filter (fun x => f x = true) := by
  ext x
  simp only [mem_stateFinset, eval_ofFun, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Canonical bijection between `QuasiMDD m n` and Boolean functions
`(Fin n → Fin m) → Bool` (Sec. 2.2, `main.tex:444-483`). -/
def equivFun (m n : ℕ) [NeZero m] : QuasiMDD m n ≃ ((Fin n → Fin m) → Bool) where
  toFun d := d.eval
  invFun := ofFun
  left_inv d := eq_of_eval_eq (eval_ofFun d.eval)
  right_inv f := funext (eval_ofFun f)

/-- Disjunction / set union `Union(A, B)` of two quasi-reduced MDDs (Sec. 2.3,
`main.tex:512-523`). -/
def union {m n : ℕ} [NeZero m] : {k : ℕ} → QuasiMDDAt m n k → QuasiMDDAt m n k → QuasiMDDAt m n k
  | k, A, B =>
    if A = leaf false then B
    else if B = leaf false then A
    else if A = leaf true then leaf true
    else if B = leaf true then leaf true
    else if hk : k < n then
      makeNode hk (fun a => union (A.cofactor a) (B.cofactor a))
    else
      A
termination_by k _ _ => n - k

/-- Evaluating `A.union B` computes `A.eval x || B.eval x`. -/
@[simp]
theorem eval_union {m n : ℕ} [NeZero m] :
    ∀ {k : ℕ} (A B : QuasiMDDAt m n k) (x : Fin n → Fin m),
      (A.union B).eval x = (A.eval x || B.eval x)
  | k, A, B, x => by
    rw [union]
    split_ifs with hA0 hB0 hA1 hB1 hk
    · rw [hA0, eval_leaf, Bool.false_or]
    · rw [hB0, eval_leaf, Bool.or_false]
    · rw [hA1, eval_leaf, Bool.true_or]
    · rw [hB1, eval_leaf, Bool.or_true]
    · rw [eval_makeNode hk, eval_union (A.cofactor _) (B.cofactor _) x,
        eval_cofactor A hk, eval_cofactor B hk, Function.update_eq_self]
    · obtain ⟨bA, rfl⟩ := eq_leaf_of_ge (by omega) A
      cases bA
      · exact absurd rfl hA0
      · exact absurd rfl hA1
termination_by k _ _ _ => n - k

/-- `Union` computes exact set union `A.stateSet ∪ B.stateSet`. -/
@[simp]
theorem stateSet_union {m n k : ℕ} [NeZero m] (A B : QuasiMDDAt m n k) :
    (A.union B).stateSet = A.stateSet ∪ B.stateSet := by
  ext x
  simp only [mem_stateSet, Set.mem_union, eval_union, Bool.or_eq_true]

/-- `Union` computes exact finset union `A.stateFinset ∪ B.stateFinset`. -/
@[simp]
theorem stateFinset_union {m n k : ℕ} [NeZero m] (A B : QuasiMDDAt m n k) :
    (A.union B).stateFinset = A.stateFinset ∪ B.stateFinset := by
  ext x
  simp only [mem_stateFinset, Finset.mem_union, eval_union, Bool.or_eq_true]

/-- `Union` with `leaf false` on the left is the identity. -/
@[simp]
theorem union_leaf_false_left {m n k : ℕ} [NeZero m] (A : QuasiMDDAt m n k) :
    (leaf false).union A = A :=
  eq_of_eval_eq fun x => by simp

/-- `Union` with `leaf false` on the right is the identity. -/
@[simp]
theorem union_leaf_false_right {m n k : ℕ} [NeZero m] (A : QuasiMDDAt m n k) :
    A.union (leaf false) = A :=
  eq_of_eval_eq fun x => by simp

/-- `A.stateFinset ⊆ (A.union B).stateFinset`. -/
theorem stateFinset_subset_union_left {m n k : ℕ} [NeZero m] (A B : QuasiMDDAt m n k) :
    A.stateFinset ⊆ (A.union B).stateFinset := by
  rw [stateFinset_union]
  exact Finset.subset_union_left

/-- `Fin m`-indexed union of a family of `QuasiMDDAt m n k` diagrams. -/
def unionFin {m n k : ℕ} [NeZero m] (f : Fin m → QuasiMDDAt m n k) : QuasiMDDAt m n k :=
  (List.finRange m).foldl (fun acc i => acc.union (f i)) (leaf false)

/-- Helper: evaluation of `foldl union` over any list of indices. -/
private theorem eval_foldl_union {m n k : ℕ} [NeZero m] (f : Fin m → QuasiMDDAt m n k) :
    ∀ (l : List (Fin m)) (init : QuasiMDDAt m n k) (x : Fin n → Fin m),
      (l.foldl (fun acc i => acc.union (f i)) init).eval x = true ↔
        init.eval x = true ∨ ∃ i ∈ l, (f i).eval x = true
  | [], init, x => by simp
  | a :: l, init, x => by
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    rw [eval_foldl_union f l (init.union (f a)) x, eval_union, Bool.or_eq_true]
    tauto

/-- Evaluating `unionFin f` yields `true` iff some `f i` evaluates to `true`. -/
theorem eval_unionFin_eq_true {m n k : ℕ} [NeZero m] (f : Fin m → QuasiMDDAt m n k)
    (x : Fin n → Fin m) :
    (unionFin f).eval x = true ↔ ∃ i : Fin m, (f i).eval x = true := by
  rw [unionFin, eval_foldl_union]
  simp only [eval_leaf, Bool.false_eq_true, false_or, List.mem_finRange, true_and]

/-- Conjunction / set intersection `Inter(A, B)` of two quasi-reduced MDDs (Sec. 2.3). -/
def inter {m n : ℕ} [NeZero m] : {k : ℕ} → QuasiMDDAt m n k → QuasiMDDAt m n k → QuasiMDDAt m n k
  | k, A, B =>
    if A = leaf false then leaf false
    else if B = leaf false then leaf false
    else if A = leaf true then B
    else if B = leaf true then A
    else if hk : k < n then
      makeNode hk (fun a => inter (A.cofactor a) (B.cofactor a))
    else
      A
termination_by k _ _ => n - k

/-- Evaluating `A.inter B` computes `A.eval x && B.eval x`. -/
@[simp]
theorem eval_inter {m n : ℕ} [NeZero m] :
    ∀ {k : ℕ} (A B : QuasiMDDAt m n k) (x : Fin n → Fin m),
      (A.inter B).eval x = (A.eval x && B.eval x)
  | k, A, B, x => by
    rw [inter]
    split_ifs with hA0 hB0 hA1 hB1 hk
    · rw [hA0, eval_leaf, Bool.false_and]
    · rw [hB0, eval_leaf, Bool.and_false]
    · rw [hA1, eval_leaf, Bool.true_and]
    · rw [hB1, eval_leaf, Bool.and_true]
    · rw [eval_makeNode hk, eval_inter (A.cofactor _) (B.cofactor _) x,
        eval_cofactor A hk, eval_cofactor B hk, Function.update_eq_self]
    · obtain ⟨bA, rfl⟩ := eq_leaf_of_ge (by omega) A
      cases bA
      · exact absurd rfl hA0
      · exact absurd rfl hA1
termination_by k _ _ _ => n - k

/-- `Inter` computes exact set intersection `A.stateSet ∩ B.stateSet`. -/
@[simp]
theorem stateSet_inter {m n k : ℕ} [NeZero m] (A B : QuasiMDDAt m n k) :
    (A.inter B).stateSet = A.stateSet ∩ B.stateSet := by
  ext x
  simp only [mem_stateSet, Set.mem_inter_iff, eval_inter, Bool.and_eq_true]

/-- Symbolic successor-state image operation `Image(S, R)` on quasi-reduced MDDs (Eq. 3,
`main.tex:598-601` & Shannon decomposition `main.tex:1215`). -/
def image {m n : ℕ} [NeZero m] :
    {k : ℕ} → QuasiMDDAt m n k → QuasiMDDAt m (2 * n) (2 * k) → QuasiMDDAt m n k
  | k, S, R =>
    if S = leaf false then leaf false
    else if R = leaf false then leaf false
    else if R = leaf true then leaf true
    else if hk : k < n then
      makeNode hk (fun j => unionFin fun i => image (S.cofactor i) (R.relCofactor i j))
    else
      S
termination_by k _ _ => n - k

/-- Correctness of `QuasiMDDAt.image` at arbitrary level `k ≤ n`:
`y ∈ (S.image R).stateSet ↔ y ∈ relImage S.stateSet (suffixRel k R.toRel)`. -/
theorem stateSet_image_at {m n : ℕ} [NeZero m] :
    ∀ {k : ℕ} (S : QuasiMDDAt m n k) (R : QuasiMDDAt m (2 * n) (2 * k)),
      (S.image R).stateSet = relImage S.stateSet (suffixRel k R.toRel)
  | k, S, R => by
    rw [image]
    split_ifs with hS0 hR0 hR1 hk
    · subst hS0
      simp only [stateSet_leaf_false, relImage_empty]
    · subst hR0
      ext y
      simp only [stateSet_leaf_false, Set.mem_empty_iff_false, mem_relImage_suffixRel,
        toRel_leaf_false, and_false, exists_false]
    · subst hR1
      ext y
      simp only [stateSet_leaf_true, Set.mem_univ, mem_relImage_suffixRel, toRel_leaf_true,
        and_true, true_iff]
      obtain ⟨x₀, hx₀⟩ := (ne_leaf_false_iff_nonempty S).mp hS0
      let x : Fin n → Fin m := fun t => if t.val < k then y t else x₀ t
      refine ⟨x, ?_, fun t ht => by simp only [x, ht, ↓reduceIte]⟩
      rw [mem_stateSet] at hx₀ ⊢
      rw [S.eval_congr_of_level (y := x₀) fun t ht => by
        have hnot : ¬ t.val < k := by omega
        simp only [x, hnot, ↓reduceIte]]
      exact hx₀
    · ext y
      rw [mem_stateSet, eval_makeNode hk, eval_unionFin_eq_true]
      have hsh := mem_relImage_suffixRel_shannon_iff hk S.stateSet R.toRel y (y ⟨k, hk⟩)
      rw [Function.update_eq_self] at hsh
      rw [hsh]
      refine exists_congr fun i => ?_
      have hrec := Set.ext_iff.mp
        (stateSet_image_at (S.cofactor i) (R.relCofactor i (y ⟨k, hk⟩))) y
      rw [mem_stateSet] at hrec
      rw [hrec]
      have hS_eq : (S.cofactor i).stateSet =
          {x | Function.update x ⟨k, hk⟩ i ∈ S.stateSet} := by
        ext x; rw [mem_stateSet, eval_cofactor S hk i x, Set.mem_ofPred_eq, mem_stateSet]
      have hR_eq : (R.relCofactor i (y ⟨k, hk⟩)).toRel = fun x z =>
          R.toRel (Function.update x ⟨k, hk⟩ i)
            (Function.update z ⟨k, hk⟩ (y ⟨k, hk⟩)) := by
        funext x z; exact propext (by rw [toRel_iff, eval_relCofactor R hk, toRel_iff])
      rw [hS_eq, hR_eq]
    · obtain ⟨bR, rfl⟩ := eq_leaf_of_ge (by omega) R
      cases bR
      · exact absurd rfl hR0
      · exact absurd rfl hR1
termination_by k _ _ => n - k

/-- Correctness of `QuasiMDDAt.image` at top level `k = 0` (Eq. 3, `main.tex:599`):
`Image(S, R)` computes `{y | ∃ x ∈ S, R x y}`. -/
theorem stateSet_image {m n : ℕ} [NeZero m] (S : QuasiMDD m n) (R : QuasiMDD m (2 * n)) :
    (S.image R).stateSet = relImage S.stateSet R.toRel := by
  simpa only [suffixRel_zero] using stateSet_image_at S R

/-- **Shannon decomposition of `Image`** (Appendix A, `main.tex:1215`):
`(Image(S, R))[j] = ⋃_{i ∈ Fin m} Image(S[i], R[i][j])`. -/
theorem cofactor_image {m n k : ℕ} [NeZero m] (hk : k < n)
    (S : QuasiMDDAt m n k) (R : QuasiMDDAt m (2 * n) (2 * k)) (j : Fin m) :
    (S.image R).cofactor j = unionFin fun i => (S.cofactor i).image (R.relCofactor i j) := by
  apply eq_of_stateSet_eq
  ext y
  rw [mem_stateSet, eval_cofactor _ hk j y]
  have h1 := Set.ext_iff.mp (stateSet_image_at S R) (Function.update y ⟨k, hk⟩ j)
  rw [mem_stateSet] at h1
  rw [h1, mem_stateSet, eval_unionFin_eq_true,
    mem_relImage_suffixRel_shannon_iff hk S.stateSet R.toRel y j]
  refine exists_congr fun i => ?_
  have h2 := Set.ext_iff.mp (stateSet_image_at (S.cofactor i) (R.relCofactor i j)) y
  rw [mem_stateSet] at h2
  rw [h2]
  have hS_eq : (S.cofactor i).stateSet = {x | Function.update x ⟨k, hk⟩ i ∈ S.stateSet} := by
    ext x; rw [mem_stateSet, eval_cofactor S hk i x, Set.mem_ofPred_eq, mem_stateSet]
  have hR_eq : (R.relCofactor i j).toRel =
      fun x z => R.toRel (Function.update x ⟨k, hk⟩ i) (Function.update z ⟨k, hk⟩ j) := by
    funext x z; exact propext (by rw [toRel_iff, eval_relCofactor R hk, toRel_iff])
  rw [hS_eq, hR_eq]

/-- Single BFS iteration `S ↦ Union(S, Image(S, R))` on `QuasiMDDAt`. -/
def bfsStep {m n k : ℕ} [NeZero m] (R : QuasiMDDAt m (2 * n) (2 * k))
    (S : QuasiMDDAt m n k) : QuasiMDDAt m n k :=
  S.union (S.image R)

/-- Helper: `bfsStep` strictly increases `stateFinset.card` whenever it changes `S`. -/
private theorem bfsStep_card_lt {m n k : ℕ} [NeZero m] (R : QuasiMDDAt m (2 * n) (2 * k))
    (S : QuasiMDDAt m n k) (hne : bfsStep R S ≠ S) :
    S.stateFinset.card < (bfsStep R S).stateFinset.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨stateFinset_subset_union_left S (S.image R), ?_⟩
  intro heq
  exact hne (eq_of_stateFinset_eq heq.symm)

/-- **Algorithm A1 (BFS reachability on MDDs)** (`main.tex:930-935, 1205-1210`):
`while S did not converge do S ← Union(S, Image(S, R)); return S`. -/
def reachBfs {m n k : ℕ} [NeZero m] (S : QuasiMDDAt m n k)
    (R : QuasiMDDAt m (2 * n) (2 * k)) : QuasiMDDAt m n k :=
  fixpointLoop (bfsStep R) (fun d => d.stateFinset.card) (Fintype.card (Fin n → Fin m))
    (fun d => Finset.card_le_univ d.stateFinset) (bfsStep_card_lt R) S

/-- Number of non-trivial BFS iterations executed by `QuasiMDDAt.reachBfs`. -/
def reachBfsSteps {m n k : ℕ} [NeZero m] (S : QuasiMDDAt m n k)
    (R : QuasiMDDAt m (2 * n) (2 * k)) : ℕ :=
  fixpointLoopSteps (bfsStep R) (fun d => d.stateFinset.card) (Fintype.card (Fin n → Fin m))
    (fun d => Finset.card_le_univ d.stateFinset) (bfsStep_card_lt R) S

/-- Correctness of Algorithm A1 (`reachBfs`) at arbitrary level `k ≤ n`: computes
`reachableStates S.stateSet (suffixRel k R.toRel)`. -/
theorem stateSet_reachBfs_at {m n k : ℕ} [NeZero m] (S : QuasiMDDAt m n k)
    (R : QuasiMDDAt m (2 * n) (2 * k)) :
    (S.reachBfs R).stateSet = reachableStates S.stateSet (suffixRel k R.toRel) := by
  apply fixpointLoop_proj_eq (proj := QuasiMDDAt.stateSet)
    (target := reachableStates S.stateSet (suffixRel k R.toRel))
  · exact subset_reachableStates S.stateSet (suffixRel k R.toRel)
  · intro X
    rw [bfsStep, stateSet_union]
    exact Set.subset_union_left
  · intro X hX
    rw [bfsStep, stateSet_union, stateSet_image_at]
    exact Set.union_subset hX
      (Set.Subset.trans (relImage_mono hX) (relImage_reachableStates_subset _ _))
  · intro X hSX hfix
    apply reachableStates_subset_of_closed hSX
    have hsub : (X.image R).stateSet ⊆ X.stateSet := by
      have hu : (X.union (X.image R)).stateSet = X.stateSet := congrArg QuasiMDDAt.stateSet hfix
      rw [stateSet_union] at hu
      exact Set.union_subset_iff.mp hu.subset |>.2
    rwa [stateSet_image_at] at hsub

/-- **Correctness of Algorithm A1 (BFS)** at top level `k = 0` (`main.tex:925, 1199-1210`):
`reachBfs S R` computes `S.R*`, matching the Knaster–Tarski least fixed point. -/
theorem stateSet_reachBfs {m n : ℕ} [NeZero m] (S : QuasiMDD m n) (R : QuasiMDD m (2 * n)) :
    (S.reachBfs R).stateSet = reachableStates S.stateSet R.toRel := by
  simpa only [suffixRel_zero] using stateSet_reachBfs_at S R

end QuasiMDDAt

/-! ### `ROMDDAt` / `ROBDD` operations: `MakeNode`, `Union`, `Inter`, `Image`, `ofFun`, `BFS` -/

namespace ROMDDAt

/-- `MakeNode` for Bryant-reduced ordered MDDs/BDDs (`main.tex:520-521`): if all children are
identical (`∀ a, ch a = ch 0`), returns `ch 0` directly to eliminate redundant nodes; otherwise
constructs a branch node at level `k`. -/
def makeNode {m n k : ℕ} [NeZero m] (hk : k < n) (ch : Fin m → ROMDDAt m n (k + 1)) :
    ROMDDAt m n k :=
  if hEq : ∀ a : Fin m, ch a = ch 0 then
    ⟨(ch 0).toDiagram, (ch 0).ordered.mono_level (Nat.le_succ k), (ch 0).reduced⟩
  else
    ⟨.branch k (fun a => (ch a).toDiagram),
      (ordered_branch_iff n k k _).mpr ⟨le_rfl, hk, fun a => (ch a).ordered⟩,
      (isReduced_branch_iff k _).mpr ⟨by
        by_contra h
        push Not at h
        exact hEq fun a => ROMDDAt.ext (h a 0),
        fun a => (ch a).reduced⟩⟩

/-- Evaluating `ROMDDAt.makeNode` follows branch `x ⟨k, hk⟩`. -/
@[simp]
theorem eval_makeNode {m n k : ℕ} [NeZero m] (hk : k < n)
    (ch : Fin m → ROMDDAt m n (k + 1)) (x : Fin n → Fin m) :
    (makeNode hk ch).eval x = (ch (x ⟨k, hk⟩)).eval x := by
  unfold makeNode
  split_ifs with hEq
  · rw [ROMDDAt.eval_eq_toDiagram_eval, ROMDDAt.eval_eq_toDiagram_eval]
    have h := congrArg (fun d : ROMDDAt m n (k + 1) => d.toDiagram.eval x) (hEq (x ⟨k, hk⟩))
    exact h.symm
  · rw [ROMDDAt.eval_eq_toDiagram_eval, ROMDDAt.eval_eq_toDiagram_eval]
    exact eval_branch k (fun a => (ch a).toDiagram) x hk

/-- Cofactoring `ROMDDAt.makeNode hk ch` at value `a` recovers `ch a`. -/
@[simp]
theorem cofactor_makeNode {m n k : ℕ} [NeZero m] (hk : k < n)
    (ch : Fin m → ROMDDAt m n (k + 1)) (a : Fin m) :
    (makeNode hk ch).cofactor a = ch a := by
  apply eq_of_eval_eq
  intro x
  rw [eval_cofactor _ hk a x, eval_makeNode hk ch, Function.update_self]
  exact (ch a).eval_congr_of_level fun t ht => by
    have hne : t ≠ ⟨k, hk⟩ := fun heq => by
      have := congrArg Fin.val heq
      dsimp only at this
      omega
    exact Function.update_of_ne hne a x

/-- Recombining all cofactors of a `ROMDDAt` with `makeNode` recovers the original diagram. -/
@[simp]
theorem makeNode_cofactor {m n k : ℕ} [NeZero m] (hk : k < n) (d : ROMDDAt m n k) :
    makeNode hk (fun a => d.cofactor a) = d := by
  apply eq_of_eval_eq
  intro x
  rw [eval_makeNode hk, eval_cofactor d hk, Function.update_eq_self]

/-- Constructs the unique canonical `ROMDDAt m n k` representing any function
`f : (Fin n → Fin m) → Bool` that depends only on coordinates `≥ k`. -/
def ofFunAt {m n : ℕ} [NeZero m] (f : (Fin n → Fin m) → Bool) :
    (k : ℕ) → ROMDDAt m n k
  | k =>
    if hk : k < n then
      makeNode hk fun a =>
        ofFunAt (fun x => f (Function.update x ⟨k, hk⟩ a)) (k + 1)
    else
      leaf (f (fun _ => 0))
termination_by k => n - k

/-- Evaluation of `ROMDDAt.ofFunAt` agrees with `f` whenever `f` ignores coordinates `< k`. -/
theorem eval_ofFunAt {m n : ℕ} [NeZero m] :
    ∀ (k : ℕ) (f : (Fin n → Fin m) → Bool),
      (∀ x y : Fin n → Fin m, (∀ t : Fin n, k ≤ t.val → x t = y t) → f x = f y) →
        ∀ x : Fin n → Fin m, (ofFunAt f k).eval x = f x
  | k, f, hf, x => by
    rw [ofFunAt]
    split_ifs with hk
    · rw [eval_makeNode hk]
      have hf' : ∀ (a : Fin m) (u v : Fin n → Fin m),
          (∀ t : Fin n, k + 1 ≤ t.val → u t = v t) →
            f (Function.update u ⟨k, hk⟩ a) = f (Function.update v ⟨k, hk⟩ a) := by
        intro a u v huv
        apply hf
        intro t ht
        by_cases htk : t = ⟨k, hk⟩
        · subst htk; simp
        · rw [Function.update_of_ne htk, Function.update_of_ne htk]
          apply huv t
          have hval : t.val ≠ k := fun h => htk (Fin.ext h)
          omega
      rw [eval_ofFunAt (k + 1) _ (hf' (x ⟨k, hk⟩)) x, Function.update_eq_self]
    · rw [eval_leaf]
      apply hf
      intro t ht
      omega
termination_by k => n - k

/-- Constructs the unique canonical `ROMDD m n` (for `m = 2`, `ROBDD n`) representing
`f : (Fin n → Fin m) → Bool`. -/
def ofFun {m n : ℕ} [NeZero m] (f : (Fin n → Fin m) → Bool) : ROMDD m n :=
  ofFunAt f 0

/-- Evaluation of `ROMDDAt.ofFun f` equals `f`. -/
@[simp]
theorem eval_ofFun {m n : ℕ} [NeZero m] (f : (Fin n → Fin m) → Bool) (x : Fin n → Fin m) :
    (ofFun f).eval x = f x :=
  eval_ofFunAt 0 f (fun _ _ h => congrArg f (funext fun t => h t (Nat.zero_le _))) x

/-- `stateFinset` of `ROMDDAt.ofFun f` is `Finset.univ.filter (fun x => f x = true)`. -/
theorem stateFinset_ofFun {m n : ℕ} [NeZero m] (f : (Fin n → Fin m) → Bool) :
    (ofFun f).stateFinset = Finset.univ.filter (fun x => f x = true) := by
  ext x
  simp only [mem_stateFinset, eval_ofFun, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `stateFinset` of `ROMDDAt.leaf true` is `Finset.univ`. -/
@[simp]
theorem stateFinset_leaf_true {m n k : ℕ} :
    (leaf true : ROMDDAt m n k).stateFinset = Finset.univ := by
  ext x
  simp

/-- **Bryant Canonicity Bijection** (`main.tex:390-393`): exact equivalence between `ROMDD m n`
(in particular `ROBDD n`) and Boolean functions `(Fin n → Fin m) → Bool`. -/
def equivFun (m n : ℕ) [NeZero m] : ROMDD m n ≃ ((Fin n → Fin m) → Bool) where
  toFun d := d.eval
  invFun := ofFun
  left_inv d := eq_of_eval_eq (eval_ofFun d.eval)
  right_inv f := funext (eval_ofFun f)

/-- Disjunction / set union `Union(A, B)` of two reduced ordered MDDs/BDDs (Sec. 2.3,
`main.tex:512-523`). -/
def union {m n : ℕ} [NeZero m] : {k : ℕ} → ROMDDAt m n k → ROMDDAt m n k → ROMDDAt m n k
  | k, A, B =>
    if A = leaf false then B
    else if B = leaf false then A
    else if A = leaf true then leaf true
    else if B = leaf true then leaf true
    else if hk : k < n then
      makeNode hk (fun a => union (A.cofactor a) (B.cofactor a))
    else
      A
termination_by k _ _ => n - k

/-- Evaluating `A.union B` computes `A.eval x || B.eval x`. -/
@[simp]
theorem eval_union {m n : ℕ} [NeZero m] :
    ∀ {k : ℕ} (A B : ROMDDAt m n k) (x : Fin n → Fin m),
      (A.union B).eval x = (A.eval x || B.eval x)
  | k, A, B, x => by
    rw [union]
    split_ifs with hA0 hB0 hA1 hB1 hk
    · rw [hA0, eval_leaf, Bool.false_or]
    · rw [hB0, eval_leaf, Bool.or_false]
    · rw [hA1, eval_leaf, Bool.true_or]
    · rw [hB1, eval_leaf, Bool.or_true]
    · rw [eval_makeNode hk, eval_union (A.cofactor _) (B.cofactor _) x,
        eval_cofactor A hk, eval_cofactor B hk, Function.update_eq_self]
    · obtain ⟨bA, rfl⟩ := eq_leaf_of_ge (by omega) A
      cases bA
      · exact absurd rfl hA0
      · exact absurd rfl hA1
termination_by k _ _ _ => n - k

/-- `Union` computes exact set union `A.stateSet ∪ B.stateSet`. -/
@[simp]
theorem stateSet_union {m n k : ℕ} [NeZero m] (A B : ROMDDAt m n k) :
    (A.union B).stateSet = A.stateSet ∪ B.stateSet := by
  ext x
  simp only [mem_stateSet, Set.mem_union, eval_union, Bool.or_eq_true]

/-- `Union` computes exact finset union `A.stateFinset ∪ B.stateFinset`. -/
@[simp]
theorem stateFinset_union {m n k : ℕ} [NeZero m] (A B : ROMDDAt m n k) :
    (A.union B).stateFinset = A.stateFinset ∪ B.stateFinset := by
  ext x
  simp only [mem_stateFinset, Finset.mem_union, eval_union, Bool.or_eq_true]

/-- `Union` with `leaf false` on the left is the identity. -/
@[simp]
theorem union_leaf_false_left {m n k : ℕ} [NeZero m] (A : ROMDDAt m n k) :
    (leaf false).union A = A :=
  eq_of_eval_eq fun x => by simp

/-- `Union` with `leaf false` on the right is the identity. -/
@[simp]
theorem union_leaf_false_right {m n k : ℕ} [NeZero m] (A : ROMDDAt m n k) :
    A.union (leaf false) = A :=
  eq_of_eval_eq fun x => by simp

/-- `A.stateFinset ⊆ (A.union B).stateFinset`. -/
theorem stateFinset_subset_union_left {m n k : ℕ} [NeZero m] (A B : ROMDDAt m n k) :
    A.stateFinset ⊆ (A.union B).stateFinset := by
  rw [stateFinset_union]
  exact Finset.subset_union_left

/-- `Fin m`-indexed union of a family of `ROMDDAt m n k` diagrams. -/
def unionFin {m n k : ℕ} [NeZero m] (f : Fin m → ROMDDAt m n k) : ROMDDAt m n k :=
  (List.finRange m).foldl (fun acc i => acc.union (f i)) (leaf false)

/-- Helper: evaluation of `foldl union` over any list of indices for `ROMDDAt`. -/
private theorem eval_foldl_union {m n k : ℕ} [NeZero m] (f : Fin m → ROMDDAt m n k) :
    ∀ (l : List (Fin m)) (init : ROMDDAt m n k) (x : Fin n → Fin m),
      (l.foldl (fun acc i => acc.union (f i)) init).eval x = true ↔
        init.eval x = true ∨ ∃ i ∈ l, (f i).eval x = true
  | [], init, x => by simp
  | a :: l, init, x => by
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    rw [eval_foldl_union f l (init.union (f a)) x, eval_union, Bool.or_eq_true]
    tauto

/-- Evaluating `unionFin f` yields `true` iff some `f i` evaluates to `true`. -/
theorem eval_unionFin_eq_true {m n k : ℕ} [NeZero m] (f : Fin m → ROMDDAt m n k)
    (x : Fin n → Fin m) :
    (unionFin f).eval x = true ↔ ∃ i : Fin m, (f i).eval x = true := by
  rw [unionFin, eval_foldl_union]
  simp only [eval_leaf, Bool.false_eq_true, false_or, List.mem_finRange, true_and]

/-- Conjunction / set intersection `Inter(A, B)` of two reduced ordered MDDs/BDDs. -/
def inter {m n : ℕ} [NeZero m] : {k : ℕ} → ROMDDAt m n k → ROMDDAt m n k → ROMDDAt m n k
  | k, A, B =>
    if A = leaf false then leaf false
    else if B = leaf false then leaf false
    else if A = leaf true then B
    else if B = leaf true then A
    else if hk : k < n then
      makeNode hk (fun a => inter (A.cofactor a) (B.cofactor a))
    else
      A
termination_by k _ _ => n - k

/-- Evaluating `A.inter B` computes `A.eval x && B.eval x`. -/
@[simp]
theorem eval_inter {m n : ℕ} [NeZero m] :
    ∀ {k : ℕ} (A B : ROMDDAt m n k) (x : Fin n → Fin m),
      (A.inter B).eval x = (A.eval x && B.eval x)
  | k, A, B, x => by
    rw [inter]
    split_ifs with hA0 hB0 hA1 hB1 hk
    · rw [hA0, eval_leaf, Bool.false_and]
    · rw [hB0, eval_leaf, Bool.and_false]
    · rw [hA1, eval_leaf, Bool.true_and]
    · rw [hB1, eval_leaf, Bool.and_true]
    · rw [eval_makeNode hk, eval_inter (A.cofactor _) (B.cofactor _) x,
        eval_cofactor A hk, eval_cofactor B hk, Function.update_eq_self]
    · obtain ⟨bA, rfl⟩ := eq_leaf_of_ge (by omega) A
      cases bA
      · exact absurd rfl hA0
      · exact absurd rfl hA1
termination_by k _ _ _ => n - k

/-- `Inter` computes exact set intersection `A.stateSet ∩ B.stateSet`. -/
@[simp]
theorem stateSet_inter {m n k : ℕ} [NeZero m] (A B : ROMDDAt m n k) :
    (A.inter B).stateSet = A.stateSet ∩ B.stateSet := by
  ext x
  simp only [mem_stateSet, Set.mem_inter_iff, eval_inter, Bool.and_eq_true]

/-- Symbolic successor-state image operation `Image(S, R)` on reduced ordered MDDs/BDDs (Eq. 3,
`main.tex:598-601`). -/
def image {m n : ℕ} [NeZero m] :
    {k : ℕ} → ROMDDAt m n k → ROMDDAt m (2 * n) (2 * k) → ROMDDAt m n k
  | k, S, R =>
    if S = leaf false then leaf false
    else if R = leaf false then leaf false
    else if R = leaf true then leaf true
    else if hk : k < n then
      makeNode hk (fun j => unionFin fun i => image (S.cofactor i) (R.relCofactor i j))
    else
      S
termination_by k _ _ => n - k

/-- Correctness of `ROMDDAt.image` at arbitrary level `k ≤ n`. -/
theorem stateSet_image_at {m n : ℕ} [NeZero m] :
    ∀ {k : ℕ} (S : ROMDDAt m n k) (R : ROMDDAt m (2 * n) (2 * k)),
      (S.image R).stateSet = relImage S.stateSet (suffixRel k R.toRel)
  | k, S, R => by
    rw [image]
    split_ifs with hS0 hR0 hR1 hk
    · subst hS0
      simp only [stateSet_leaf_false, relImage_empty]
    · subst hR0
      ext y
      simp only [stateSet_leaf_false, Set.mem_empty_iff_false, mem_relImage_suffixRel,
        toRel_leaf_false, and_false, exists_false]
    · subst hR1
      ext y
      simp only [stateSet_leaf_true, Set.mem_univ, mem_relImage_suffixRel, toRel_leaf_true,
        and_true, true_iff]
      obtain ⟨x₀, hx₀⟩ := (ne_leaf_false_iff_nonempty S).mp hS0
      let x : Fin n → Fin m := fun t => if t.val < k then y t else x₀ t
      refine ⟨x, ?_, fun t ht => by simp only [x, ht, ↓reduceIte]⟩
      rw [mem_stateSet] at hx₀ ⊢
      rw [S.eval_congr_of_level (y := x₀) fun t ht => by
        have hnot : ¬ t.val < k := by omega
        simp only [x, hnot, ↓reduceIte]]
      exact hx₀
    · ext y
      rw [mem_stateSet, eval_makeNode hk, eval_unionFin_eq_true]
      have hsh := mem_relImage_suffixRel_shannon_iff hk S.stateSet R.toRel y (y ⟨k, hk⟩)
      rw [Function.update_eq_self] at hsh
      rw [hsh]
      refine exists_congr fun i => ?_
      have hrec := Set.ext_iff.mp
        (stateSet_image_at (S.cofactor i) (R.relCofactor i (y ⟨k, hk⟩))) y
      rw [mem_stateSet] at hrec
      rw [hrec]
      have hS_eq : (S.cofactor i).stateSet =
          {x | Function.update x ⟨k, hk⟩ i ∈ S.stateSet} := by
        ext x; rw [mem_stateSet, eval_cofactor S hk i x, Set.mem_ofPred_eq, mem_stateSet]
      have hR_eq : (R.relCofactor i (y ⟨k, hk⟩)).toRel = fun x z =>
          R.toRel (Function.update x ⟨k, hk⟩ i)
            (Function.update z ⟨k, hk⟩ (y ⟨k, hk⟩)) := by
        funext x z; exact propext (by rw [toRel_iff, eval_relCofactor R hk, toRel_iff])
      rw [hS_eq, hR_eq]
    · obtain ⟨bR, rfl⟩ := eq_leaf_of_ge (by omega) R
      cases bR
      · exact absurd rfl hR0
      · exact absurd rfl hR1
termination_by k _ _ => n - k

/-- Correctness of `ROMDDAt.image` at top level `k = 0` (Eq. 3, `main.tex:599`). -/
theorem stateSet_image {m n : ℕ} [NeZero m] (S : ROMDD m n) (R : ROMDD m (2 * n)) :
    (S.image R).stateSet = relImage S.stateSet R.toRel := by
  simpa only [suffixRel_zero] using stateSet_image_at S R

/-- **Shannon decomposition of `Image`** for reduced ordered MDDs/BDDs (`main.tex:1215`):
`(Image(S, R))[j] = ⋃_{i ∈ Fin m} Image(S[i], R[i][j])`. -/
theorem cofactor_image {m n k : ℕ} [NeZero m] (hk : k < n)
    (S : ROMDDAt m n k) (R : ROMDDAt m (2 * n) (2 * k)) (j : Fin m) :
    (S.image R).cofactor j = unionFin fun i => (S.cofactor i).image (R.relCofactor i j) := by
  apply eq_of_stateSet_eq
  ext y
  rw [mem_stateSet, eval_cofactor _ hk j y]
  have h1 := Set.ext_iff.mp (stateSet_image_at S R) (Function.update y ⟨k, hk⟩ j)
  rw [mem_stateSet] at h1
  rw [h1, mem_stateSet, eval_unionFin_eq_true,
    mem_relImage_suffixRel_shannon_iff hk S.stateSet R.toRel y j]
  refine exists_congr fun i => ?_
  have h2 := Set.ext_iff.mp (stateSet_image_at (S.cofactor i) (R.relCofactor i j)) y
  rw [mem_stateSet] at h2
  rw [h2]
  have hS_eq : (S.cofactor i).stateSet = {x | Function.update x ⟨k, hk⟩ i ∈ S.stateSet} := by
    ext x; rw [mem_stateSet, eval_cofactor S hk i x, Set.mem_ofPred_eq, mem_stateSet]
  have hR_eq : (R.relCofactor i j).toRel =
      fun x z => R.toRel (Function.update x ⟨k, hk⟩ i) (Function.update z ⟨k, hk⟩ j) := by
    funext x z; exact propext (by rw [toRel_iff, eval_relCofactor R hk, toRel_iff])
  rw [hS_eq, hR_eq]

/-- Single BFS iteration `S ↦ Union(S, Image(S, R))` on `ROMDDAt`. -/
def bfsStep {m n k : ℕ} [NeZero m] (R : ROMDDAt m (2 * n) (2 * k))
    (S : ROMDDAt m n k) : ROMDDAt m n k :=
  S.union (S.image R)

/-- Unfolding equation for `ROMDDAt.bfsStep`. -/
theorem bfsStep_eq {m n k : ℕ} [NeZero m] (R : ROMDDAt m (2 * n) (2 * k))
    (S : ROMDDAt m n k) :
    bfsStep R S = S.union (S.image R) := by
  rfl

/-- Helper: `bfsStep` strictly increases `stateFinset.card` whenever it changes `S`. -/
private theorem bfsStep_card_lt {m n k : ℕ} [NeZero m] (R : ROMDDAt m (2 * n) (2 * k))
    (S : ROMDDAt m n k) (hne : bfsStep R S ≠ S) :
    S.stateFinset.card < (bfsStep R S).stateFinset.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨stateFinset_subset_union_left S (S.image R), ?_⟩
  intro heq
  exact hne (eq_of_stateFinset_eq heq.symm)

/-- **Algorithm A1 (BFS reachability on ROMDDs/ROBDDs)** (`main.tex:930-935, 1205-1210`). -/
def reachBfs {m n k : ℕ} [NeZero m] (S : ROMDDAt m n k)
    (R : ROMDDAt m (2 * n) (2 * k)) : ROMDDAt m n k :=
  fixpointLoop (bfsStep R) (fun d => d.stateFinset.card) (Fintype.card (Fin n → Fin m))
    (fun d => Finset.card_le_univ d.stateFinset) (bfsStep_card_lt R) S

/-- Number of non-trivial BFS iterations executed by `ROMDDAt.reachBfs`. -/
def reachBfsSteps {m n k : ℕ} [NeZero m] (S : ROMDDAt m n k)
    (R : ROMDDAt m (2 * n) (2 * k)) : ℕ :=
  fixpointLoopSteps (bfsStep R) (fun d => d.stateFinset.card) (Fintype.card (Fin n → Fin m))
    (fun d => Finset.card_le_univ d.stateFinset) (bfsStep_card_lt R) S

/-- Correctness of Algorithm A1 (`reachBfs`) at arbitrary level `k ≤ n`. -/
theorem stateSet_reachBfs_at {m n k : ℕ} [NeZero m] (S : ROMDDAt m n k)
    (R : ROMDDAt m (2 * n) (2 * k)) :
    (S.reachBfs R).stateSet = reachableStates S.stateSet (suffixRel k R.toRel) := by
  apply fixpointLoop_proj_eq (proj := ROMDDAt.stateSet)
    (target := reachableStates S.stateSet (suffixRel k R.toRel))
  · exact subset_reachableStates S.stateSet (suffixRel k R.toRel)
  · intro X
    rw [bfsStep, stateSet_union]
    exact Set.subset_union_left
  · intro X hX
    rw [bfsStep, stateSet_union, stateSet_image_at]
    exact Set.union_subset hX
      (Set.Subset.trans (relImage_mono hX) (relImage_reachableStates_subset _ _))
  · intro X hSX hfix
    apply reachableStates_subset_of_closed hSX
    have hsub : (X.image R).stateSet ⊆ X.stateSet := by
      have hu : (X.union (X.image R)).stateSet = X.stateSet := congrArg ROMDDAt.stateSet hfix
      rw [stateSet_union] at hu
      exact Set.union_subset_iff.mp hu.subset |>.2
    rwa [stateSet_image_at] at hsub

/-- **Correctness of Algorithm A1 (BFS)** at top level `k = 0` (`main.tex:925, 1199-1210`). -/
theorem stateSet_reachBfs {m n : ℕ} [NeZero m] (S : ROMDD m n) (R : ROMDD m (2 * n)) :
    (S.reachBfs R).stateSet = reachableStates S.stateSet R.toRel := by
  simpa only [suffixRel_zero] using stateSet_reachBfs_at S R

/-- Exact BFS iteration count characterization: if `(bfsStep R)^[j] S` has not converged for any
`j < t` and `(bfsStep R)^[t] S` is fixed, then `S.reachBfsSteps R = t`. -/
theorem reachBfsSteps_eq_of_first_fixed {m n k : ℕ} [NeZero m] (t : ℕ)
    (S : ROMDDAt m n k) (R : ROMDDAt m (2 * n) (2 * k))
    (hne : ∀ j < t, bfsStep R ((bfsStep R)^[j] S) ≠ (bfsStep R)^[j] S)
    (hfix : bfsStep R ((bfsStep R)^[t] S) = (bfsStep R)^[t] S) :
    S.reachBfsSteps R = t :=
  fixpointLoopSteps_eq_of_first_fixed (bfsStep R) (fun d => d.stateFinset.card)
    (Fintype.card (Fin n → Fin m)) (fun d => Finset.card_le_univ d.stateFinset)
    (bfsStep_card_lt R) t S hne hfix

/-- If `(bfsStep R)^[t] S` is already a fixed point, then `S.reachBfsSteps R ≤ t`. -/
theorem reachBfsSteps_le_of_fixed {m n k : ℕ} [NeZero m] (R : ROMDDAt m (2 * n) (2 * k)) :
    ∀ (t : ℕ) (S : ROMDDAt m n k),
      bfsStep R ((bfsStep R)^[t] S) = (bfsStep R)^[t] S → S.reachBfsSteps R ≤ t
  | 0, S, hfix => by
    simp only [Function.iterate_zero, id_eq] at hfix
    rw [reachBfsSteps,
      fixpointLoopSteps_eq_zero_of_fixed (bfsStep R) (fun d => d.stateFinset.card)
        (Fintype.card (Fin n → Fin m)) (fun d => Finset.card_le_univ d.stateFinset)
        (bfsStep_card_lt R) hfix]
  | t + 1, S, hfix => by
    rw [reachBfsSteps, fixpointLoopSteps_unfold]
    split_ifs with h0
    · exact Nat.zero_le _
    · have hrec : (bfsStep R S).reachBfsSteps R ≤ t :=
        reachBfsSteps_le_of_fixed R t (bfsStep R S)
          (by simpa only [Function.iterate_succ_apply] using hfix)
      rw [reachBfsSteps] at hrec
      omega

/-- Iterating `bfsStep R` exactly `S.reachBfsSteps R` times produces a fixed point. -/
theorem bfsStep_iterate_reachBfsSteps_fixed {m n k : ℕ} [NeZero m]
    (S : ROMDDAt m n k) (R : ROMDDAt m (2 * n) (2 * k)) :
    bfsStep R ((bfsStep R)^[S.reachBfsSteps R] S) = (bfsStep R)^[S.reachBfsSteps R] S := by
  have hloop := fixpointLoop_eq_iterate (bfsStep R) (fun d => d.stateFinset.card)
    (Fintype.card (Fin n → Fin m)) (fun d => Finset.card_le_univ d.stateFinset)
    (bfsStep_card_lt R) S
  have hfp := fixpointLoop_isFixedPt (bfsStep R) (fun d => d.stateFinset.card)
    (Fintype.card (Fin n → Fin m)) (fun d => Finset.card_le_univ d.stateFinset)
    (bfsStep_card_lt R) S
  rw [hloop] at hfp
  exact hfp

end ROMDDAt

end DecisionDiagram

end Papers.arxiv_2212_03684
