module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Wang, Ziyang Lu, Zhaojun Lan, Gennian
   Ge, Yiwei Zhang, "Coding schemes for locally balanced constraints", arXiv:2201.12238 (v1),
   https://arxiv.org/abs/2201.12238. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12238.SuffixCoreReduction

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary-Tree Suffix Dynamic Programming and Certificate Verifiers

This module formalizes the `(ℓ - 1)`-bit binary-tree dynamic program `suffixCoreExp`, proves its
exact equivalence with `algorithm1OutDegExp` for all `1 ≤ ℓ` and `ℓ - 1 ≤ m`, and establishes
soundness of fixed-point bitmask certificates and empty-peeling witnesses for Algorithm 1 and
Construction 3 from Wang, Lu, Lan,
Ge, and Zhang (`arXiv:2201.12238v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_12238.BinTree`,
  `Papers.arxiv_2201_12238.revDpStepTree`,
  `Papers.arxiv_2201_12238.revDpIterTree`,
  `Papers.arxiv_2201_12238.suffixCoreExp`,
  `Papers.arxiv_2201_12238.algorithm1OutDegExp_eq_suffixCoreExp`:
  balanced binary-tree DP over `(ℓ - 1)`-bit suffixes and exact equality with
  `algorithm1OutDegExp ℓ δ m`.
- `Papers.arxiv_2201_12238.certTreeOfWords`,
  `Papers.arxiv_2201_12238.checkCertLower`,
  `Papers.arxiv_2201_12238.le_algorithm1OutDegExp_of_cert`,
  `Papers.arxiv_2201_12238.checkPeelEmpty`,
  `Papers.arxiv_2201_12238.algorithm1OutDegExp_le_of_peel_empty`:
  soundness of fixed-point bitmask certificates (lower bounds) and `k`-step empty-peeling witnesses
  (upper bounds) for rapid kernel verification of Table 4 parameters.

## Source correspondence

Corresponds to Section IV (Algorithm 1, Construction 3, and Table 4, lines 256–302) of
`Coding-for-locally-balanced-ISIT.tex`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2201_12238

section SuffixTreeDP

/-- Complete binary tree of height `p` storing `2 ^ p` values with `O(p)` evaluation depth. -/
inductive BinTree (α : Type*) : Type _
  | leaf : α → BinTree α
  | node : BinTree α → BinTree α → BinTree α

/-- Exposed structural equality decision procedure for `BinTree`. -/
@[expose] def binTreeDecEq {α : Type*} [DecidableEq α] : (a b : BinTree α) → Decidable (a = b)
  | .leaf a, .leaf b =>
      if h : a = b then isTrue (by subst h; rfl)
      else isFalse (by intro heq; cases heq; exact h rfl)
  | .node l1 r1, .node l2 r2 =>
      match binTreeDecEq l1 l2, binTreeDecEq r1 r2 with
      | isTrue hl, isTrue hr => isTrue (by subst hl; subst hr; rfl)
      | isFalse hl, _ => isFalse (by intro heq; cases heq; exact hl rfl)
      | _, isFalse hr => isFalse (by intro heq; cases heq; exact hr rfl)
  | .leaf _, .node _ _ => isFalse (by intro h; cases h)
  | .node _ _, .leaf _ => isFalse (by intro h; cases h)

instance instDecidableEqBinTree {α : Type*} [DecidableEq α] : DecidableEq (BinTree α) :=
  binTreeDecEq

/-- Tabulate `f` on `base ..< base + 2 ^ p` as a balanced binary tree of height `p`. -/
@[expose] def ofFnTree {α : Type*} (f : ℕ → α) : ℕ → ℕ → BinTree α
  | 0, base => .leaf (f base)
  | p + 1, base => .node (ofFnTree f p base) (ofFnTree f p (base + 2 ^ p))

/-- Base equation for `ofFnTree`. -/
@[simp]
lemma ofFnTree_zero {α : Type*} (f : ℕ → α) (base : ℕ) :
    ofFnTree f 0 base = .leaf (f base) :=
  rfl

/-- Congruence for `ofFnTree` on `0 ..< 2 ^ p`. -/
lemma ofFnTree_congr {α : Type*} {f g : ℕ → α} :
    ∀ (p base : ℕ), (∀ i < 2 ^ p, f (base + i) = g (base + i)) →
      ofFnTree f p base = ofFnTree g p base
  | 0, base, h => by simp only [ofFnTree]; congr 1; simpa using h 0 (by decide)
  | p + 1, base, h => by
      rw [ofFnTree, ofFnTree]
      congr 1
      · exact ofFnTree_congr p base fun i hi ↦ h i (by rw [Nat.pow_succ']; omega)
      · exact ofFnTree_congr p (base + 2 ^ p) fun i hi ↦ by
          rw [add_assoc]
          exact h (2 ^ p + i) (by rw [Nat.pow_succ']; omega)

/-- Convert a `BinTree Bool` mask to `0`/`1` `BinTree ℕ` indicator leaves. -/
@[expose] def mapBoolToNatTree : BinTree Bool → BinTree ℕ
  | .leaf true => .leaf 1
  | .leaf false => .leaf 0
  | .node l r => .node (mapBoolToNatTree l) (mapBoolToNatTree r)

/-- Leaf evaluation of `mapBoolToNatTree`. -/
lemma mapBoolToNatTree_leaf_eq (b : Bool) :
    mapBoolToNatTree (.leaf b) = .leaf (if b then 1 else 0) := by
  cases b <;> rfl

/-- Node equation for `mapBoolToNatTree`. -/
@[simp]
lemma mapBoolToNatTree_node (l r : BinTree Bool) :
    mapBoolToNatTree (.node l r) = .node (mapBoolToNatTree l) (mapBoolToNatTree r) :=
  rfl

private lemma mapBoolToNatTree_ofFnTree (m : ℕ → Bool) :
    ∀ (p base : ℕ),
      mapBoolToNatTree (ofFnTree m p base) =
        ofFnTree (fun i ↦ if m i = true then 1 else 0) p base
  | 0, base => by cases hm : m base <;> simp [ofFnTree, mapBoolToNatTree, hm]
  | p + 1, base => by
      rw [ofFnTree, mapBoolToNatTree, mapBoolToNatTree_ofFnTree m p base,
        mapBoolToNatTree_ofFnTree m p (base + 2 ^ p), ofFnTree]

/-- Filter a `BinTree Bool` mask by `twoPowS ≤ deg` against a `BinTree ℕ` degree tree. -/
@[expose] def andThresholdTree (twoPowS : ℕ) : BinTree Bool → BinTree ℕ → BinTree Bool
  | .leaf true, .leaf deg => .leaf (decide (twoPowS ≤ deg))
  | .leaf false, .leaf _ => .leaf false
  | .node ml mr, .node dl dr =>
      .node (andThresholdTree twoPowS ml dl) (andThresholdTree twoPowS mr dr)
  | _, _ => .leaf false

/-- Leaf evaluation of `andThresholdTree`. -/
lemma andThresholdTree_leaf_eq (twoPowS : ℕ) (b : Bool) (deg : ℕ) :
    andThresholdTree twoPowS (.leaf b) (.leaf deg) = .leaf (b && decide (twoPowS ≤ deg)) := by
  cases b <;> rfl

/-- Node equation for `andThresholdTree`. -/
@[simp]
lemma andThresholdTree_node (twoPowS : ℕ) (ml mr : BinTree Bool) (dl dr : BinTree ℕ) :
    andThresholdTree twoPowS (.node ml mr) (.node dl dr) =
      .node (andThresholdTree twoPowS ml dl) (andThresholdTree twoPowS mr dr) :=
  rfl

private lemma andThresholdTree_ofFnTree (twoPowS : ℕ) (m : ℕ → Bool) (d : ℕ → ℕ) :
    ∀ (p base : ℕ),
      andThresholdTree twoPowS (ofFnTree m p base) (ofFnTree d p base) =
        ofFnTree (fun σ ↦ m σ && decide (twoPowS ≤ d σ)) p base
  | 0, base => by cases hm : m base <;> simp [ofFnTree, andThresholdTree, hm]
  | p + 1, base => by
      rw [ofFnTree, ofFnTree, andThresholdTree,
        andThresholdTree_ofFnTree twoPowS m d p base,
        andThresholdTree_ofFnTree twoPowS m d p (base + 2 ^ p), ofFnTree]

/-- Existential check over a `BinTree Bool` mask. -/
@[expose] def anyTree : BinTree Bool → Bool
  | .leaf b => b
  | .node l r => anyTree l || anyTree r

/-- Leaf equation for `anyTree`. -/
@[simp]
lemma anyTree_leaf (b : Bool) : anyTree (.leaf b) = b :=
  rfl

/-- Node equation for `anyTree`. -/
@[simp]
lemma anyTree_node (l r : BinTree Bool) : anyTree (.node l r) = (anyTree l || anyTree r) :=
  rfl

private lemma anyTree_ofFnTree (m : ℕ → Bool) :
    ∀ (p base : ℕ), anyTree (ofFnTree m p base) = true ↔ ∃ i < 2 ^ p, m (base + i) = true
  | 0, base => by
      simp only [ofFnTree, anyTree, pow_zero]
      constructor
      · intro h; exact ⟨0, by decide, by simpa using h⟩
      · rintro ⟨i, hi, h⟩
        have hi0 : i = 0 := by omega
        rw [hi0, add_zero] at h
        exact h
  | p + 1, base => by
      rw [ofFnTree, anyTree, Bool.or_eq_true,
        anyTree_ofFnTree m p base, anyTree_ofFnTree m p (base + 2 ^ p), Nat.pow_succ']
      constructor
      · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
        · exact ⟨i, by omega, h⟩
        · exact ⟨2 ^ p + i, by omega, by rwa [← add_assoc]⟩
      · rintro ⟨i, hi, h⟩
        by_cases hlt : i < 2 ^ p
        · exact Or.inl ⟨i, hlt, h⟩
        · exact Or.inr ⟨i - 2 ^ p, by omega, by rwa [add_assoc, Nat.add_sub_cancel' (by omega)]⟩

/-- `O(p)`-depth strict spine evaluation helper for `BinTree Bool`. -/
@[expose] def strictBoolTree : BinTree Bool → BinTree Bool
  | .leaf true => .leaf true
  | .leaf false => .leaf false
  | .node l r =>
      match strictBoolTree l, strictBoolTree r with
      | .leaf b1, .leaf b2 => .node (.leaf b1) (.leaf b2)
      | .leaf b1, .node rl rr => .node (.leaf b1) (.node rl rr)
      | .node ll lr, .leaf b2 => .node (.node ll lr) (.leaf b2)
      | .node ll lr, .node rl rr => .node (.node ll lr) (.node rl rr)

private lemma strictBoolTree_eq : ∀ t : BinTree Bool, strictBoolTree t = t
  | .leaf true => rfl
  | .leaf false => rfl
  | .node l r => by
      unfold strictBoolTree
      rw [strictBoolTree_eq l, strictBoolTree_eq r]
      cases l <;> cases r <;> rfl

/-- Strict evaluation wrapper for `BinTree Bool` with `O(p)` recursion depth. -/
@[expose] def forceBoolTree {α : Type*} (t : BinTree Bool) (k : BinTree Bool → α) : α :=
  match strictBoolTree t with
  | t' => k t'

private lemma forceBoolTree_eq {α : Type*} (t : BinTree Bool) (k : BinTree Bool → α) :
    forceBoolTree t k = k t := by
  dsimp only [forceBoolTree]
  rw [strictBoolTree_eq]

/-- Reify a nibble `0 ..< 16` into a concrete `ℕ` literal to collapse arithmetic thunks. -/
@[expose] def reifyNibble (b : ℕ) : ℕ :=
  if b < 8 then
    if b < 4 then (if b < 2 then (if b == 0 then 0 else 1) else (if b == 2 then 2 else 3))
    else (if b < 6 then (if b == 4 then 4 else 5) else (if b == 6 then 6 else 7))
  else
    if b < 12 then (if b < 10 then (if b == 8 then 8 else 9) else (if b == 10 then 10 else 11))
    else (if b < 14 then (if b == 12 then 12 else 13) else (if b == 14 then 14 else 15))

private lemma reifyNibble_eq (b : ℕ) (hb : b < 16) : reifyNibble b = b := by
  dsimp only [reifyNibble]
  split_ifs <;> simp_all <;> omega

/-- Reify any `x < 65536` into a literal-free sum of `4` nibbles, leaving `x ≥ 65536` unchanged. -/
@[expose] def reifyNat16 (x : ℕ) : ℕ :=
  if x < 65536 then
    reifyNibble (x % 16) + 16 * (reifyNibble ((x / 16) % 16) +
      16 * (reifyNibble ((x / 256) % 16) + 16 * reifyNibble (x / 4096)))
  else x

private lemma reifyNat16_eq (x : ℕ) : reifyNat16 x = x := by
  dsimp only [reifyNat16]
  split_ifs with hx
  · rw [reifyNibble_eq _ (by omega), reifyNibble_eq _ (by omega),
      reifyNibble_eq _ (by omega), reifyNibble_eq _ (by omega)]
    omega
  · rfl

/-- `O(p)`-depth strict spine and leaf reification helper for `BinTree ℕ`. -/
@[expose] def strictNatTree : BinTree ℕ → BinTree ℕ
  | .leaf x => .leaf (reifyNat16 x)
  | .node l r =>
      match strictNatTree l, strictNatTree r with
      | .leaf x1, .leaf x2 => .node (.leaf x1) (.leaf x2)
      | .leaf x1, .node rl rr => .node (.leaf x1) (.node rl rr)
      | .node ll lr, .leaf x2 => .node (.node ll lr) (.leaf x2)
      | .node ll lr, .node rl rr => .node (.node ll lr) (.node rl rr)

private lemma strictNatTree_eq : ∀ t : BinTree ℕ, strictNatTree t = t
  | .leaf x => by simp [strictNatTree, reifyNat16_eq]
  | .node l r => by
      unfold strictNatTree
      rw [strictNatTree_eq l, strictNatTree_eq r]
      cases l <;> cases r <;> rfl

/-- Spine-strict evaluation helper for `BinTree ℕ` across DP iterations. -/
@[expose] def forceNatTree {α : Type*} (t : BinTree ℕ) (k : BinTree ℕ → α) : α :=
  match strictNatTree t with
  | t' => k t'

private lemma forceNatTree_eq {α : Type*} (t : BinTree ℕ) (k : BinTree ℕ → α) :
    forceNatTree t k = k t := by
  dsimp only [forceNatTree]
  rw [strictNatTree_eq]

/-- `O(p)`-depth strict evaluation helper for `BinTree (Bool × Bool)` transition tables. -/
@[expose] def strictWbTree : BinTree (Bool × Bool) → BinTree (Bool × Bool)
  | .leaf (true, true) => .leaf (true, true)
  | .leaf (true, false) => .leaf (true, false)
  | .leaf (false, true) => .leaf (false, true)
  | .leaf (false, false) => .leaf (false, false)
  | .node l r =>
      match strictWbTree l, strictWbTree r with
      | .leaf p1, .leaf p2 => .node (.leaf p1) (.leaf p2)
      | .leaf p1, .node rl rr => .node (.leaf p1) (.node rl rr)
      | .node ll lr, .leaf p2 => .node (.node ll lr) (.leaf p2)
      | .node ll lr, .node rl rr => .node (.node ll lr) (.node rl rr)

private lemma strictWbTree_eq : ∀ t : BinTree (Bool × Bool), strictWbTree t = t
  | .leaf (true, true) => rfl
  | .leaf (true, false) => rfl
  | .leaf (false, true) => rfl
  | .leaf (false, false) => rfl
  | .node l r => by
      unfold strictWbTree
      rw [strictWbTree_eq l, strictWbTree_eq r]
      cases l <;> cases r <;> rfl

/-- Strict evaluation helper for `BinTree (Bool × Bool)` transition tables. -/
@[expose]
def forceWbTree {α : Type*} (t : BinTree (Bool × Bool)) (k : BinTree (Bool × Bool) → α) : α :=
  match strictWbTree t with
  | t' => k t'

private lemma forceWbTree_eq {α : Type*} (t : BinTree (Bool × Bool))
    (k : BinTree (Bool × Bool) → α) : forceWbTree t k = k t := by
  dsimp only [forceWbTree]
  rw [strictWbTree_eq]

/-- Bounded fixed-point iteration on `BinTree Bool` with strict intermediate masks. -/
@[expose] def peelFixBool : ℕ → (BinTree Bool → BinTree Bool) → BinTree Bool → BinTree Bool
  | 0, _, x => x
  | k + 1, f, x =>
      forceBoolTree (f x) fun y ↦
        if y == x then x else peelFixBool k f y

private lemma peelFixBool_eq_iterate (f : BinTree Bool → BinTree Bool) :
    ∀ (k : ℕ) (x : BinTree Bool), f (f^[k] x) = f^[k] x → peelFixBool k f x = f^[k] x
  | 0, _, _ => rfl
  | k + 1, x, hfix => by
      dsimp only [peelFixBool]
      rw [forceBoolTree_eq]
      split_ifs with hy
      · have hy' : f x = x := eq_of_beq hy
        have hconst : ∀ r : ℕ, f^[r] x = x := fun r ↦ by
          induction r with
          | zero => rfl
          | succ r ih => rw [Function.iterate_succ_apply', ih, hy']
        exact (hconst (k + 1)).symm
      · rw [Function.iterate_succ_apply f k x]
        refine peelFixBool_eq_iterate f k (f x) ?_
        rwa [← Function.iterate_succ_apply f k x]

/-- Successor step of `peelFixBool` after collapsing `forceBoolTree`. -/
lemma peelFixBool_succ_eq (f : BinTree Bool → BinTree Bool) (k : ℕ) (x : BinTree Bool) :
    peelFixBool (k + 1) f x = if f x == x then x else peelFixBool k f (f x) := by
  dsimp only [peelFixBool]
  rw [forceBoolTree_eq]

/-- `peelFixBool k f x` equals `f^[r] x` for some `r ≤ k`. -/
lemma peelFixBool_exists_iterate (f : BinTree Bool → BinTree Bool) :
    ∀ (k : ℕ) (x : BinTree Bool), ∃ r ≤ k, peelFixBool k f x = f^[r] x
  | 0, x => ⟨0, le_rfl, rfl⟩
  | k + 1, x => by
      rw [peelFixBool_succ_eq]
      split_ifs with hy
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · rcases peelFixBool_exists_iterate f k (f x) with ⟨r, hr, heq⟩
        exact ⟨r + 1, Nat.succ_le_succ hr, by rwa [Function.iterate_succ_apply]⟩

/-- Largest `s ≤ m` satisfying `P s = true`, or `0` if none exists. -/
@[expose] def findMaxSat (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | s + 1 => if P (s + 1) then s + 1 else findMaxSat P s

private lemma findMaxSat_eq_sup (P : ℕ → Bool) :
    ∀ m : ℕ, findMaxSat P m = (Finset.Icc 0 m).sup fun s ↦ if P s = true then s else 0
  | 0 => by simp [findMaxSat]
  | m + 1 => by
      rw [findMaxSat, findMaxSat_eq_sup P m]
      have hIcc : Finset.Icc 0 (m + 1) = insert (m + 1) (Finset.Icc 0 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sup_insert]
      split_ifs with hP
      · refine le_antisymm le_sup_left (sup_le le_rfl ?_)
        refine Finset.sup_le fun s hs ↦ ?_
        split_ifs
        · exact Nat.le_trans (Finset.mem_Icc.mp hs).2 (Nat.le_succ m)
        · exact Nat.zero_le _
      · simp

/-- Pure `ℕ` local-balance check for a `(p + 1)`-bit window with total Hamming weight `wt`. -/
@[expose] def windowWtBalanced (p δ wt : ℕ) : Bool :=
  let lo := if 2 * δ ≤ p + 1 then (p + 1 - 2 * δ + 1) / 2 else 0
  let hi := (p + 1 + 2 * δ) / 2
  lo ≤ wt && wt ≤ hi

/-- Definitional unfolding of `windowWtBalanced`. -/
lemma windowWtBalanced_def (p δ wt : ℕ) :
    windowWtBalanced p δ wt =
      (decide ((if 2 * δ ≤ p + 1 then (p + 1 - 2 * δ + 1) / 2 else 0) ≤ wt) &&
        decide (wt ≤ (p + 1 + 2 * δ) / 2)) :=
  rfl

private lemma windowWtBalanced_eq_true (p δ wt : ℕ) :
    windowWtBalanced p δ wt = true ↔
      ((p + 1 : ℕ) : ℤ) - 2 * (δ : ℤ) ≤ 2 * (wt : ℤ) ∧
        2 * (wt : ℤ) ≤ ((p + 1 : ℕ) : ℤ) + 2 * (δ : ℤ) := by
  dsimp only [windowWtBalanced]
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  split_ifs <;> omega

/-- Local-balance window check for a `p`-bit word `τ` followed by bit `b`. -/
@[expose] def windowBalancedBool (p δ τ b : ℕ) : Bool :=
  windowWtBalanced p δ (popcountBits p τ + b)

/-- Definitional unfolding of `windowBalancedBool`. -/
lemma windowBalancedBool_def (p δ τ b : ℕ) :
    windowBalancedBool p δ τ b = windowWtBalanced p δ (popcountBits p τ + b) :=
  rfl

/-- Precomputed `(windowBalancedBool p δ σ 0, windowBalancedBool p δ σ 1)` tree for `σ < 2 ^ p`. -/
@[expose] def wbTree (p δ : ℕ) : BinTree (Bool × Bool) :=
  ofFnTree (fun σ ↦ (windowBalancedBool p δ σ 0, windowBalancedBool p δ σ 1)) p 0

/-- Definitional unfolding of `wbTree`. -/
lemma wbTree_def (p δ : ℕ) :
    wbTree p δ =
      ofFnTree (fun σ ↦ (windowBalancedBool p δ σ 0, windowBalancedBool p δ σ 1)) p 0 :=
  rfl

/-- Fused leafwise linear combination of two height-`p` `BinTree ℕ` subtrees guarded by a
height-`(p + 1)` `BinTree (Bool × Bool)` transition table without allocating duplicated leaves. -/
@[expose] def fusedRevDpStep : BinTree (Bool × Bool) → BinTree ℕ → BinTree ℕ → BinTree ℕ
  | .node (.leaf (b00, b01)) (.leaf (b10, b11)), .leaf x0, .leaf x1 =>
      .node
        (.leaf ((if b00 then x0 else 0) + (if b01 then x1 else 0)))
        (.leaf ((if b10 then x0 else 0) + (if b11 then x1 else 0)))
  | .node wl wr, .node l0 r0, .node l1 r1 =>
      .node (fusedRevDpStep wl l0 l1) (fusedRevDpStep wr r0 r1)
  | _, _, _ => .leaf 0

/-- Recursive node step of `fusedRevDpStep`. -/
@[simp]
lemma fusedRevDpStep_node_node (wl wr : BinTree (Bool × Bool)) (l0 r0 l1 r1 : BinTree ℕ) :
    fusedRevDpStep (.node wl wr) (.node l0 r0) (.node l1 r1) =
      .node (fusedRevDpStep wl l0 l1) (fusedRevDpStep wr r0 r1) := by
  rcases wl with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases wr with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

/-- Successor equation for `ofFnTree`. -/
@[simp]
lemma ofFnTree_succ {α : Type*} (f : ℕ → α) (q b : ℕ) :
    ofFnTree f (q + 1) b = .node (ofFnTree f q b) (ofFnTree f q (b + 2 ^ q)) :=
  rfl

private lemma ofFnTree_shift {α : Type*} (f : ℕ → α) :
    ∀ (p base d : ℕ), ofFnTree f p (base + d) = ofFnTree (fun i ↦ f (d + i)) p base
  | 0, base, d => by
      simp only [ofFnTree]
      congr 1
      rw [add_comm]
  | p + 1, base, d => by
      rw [ofFnTree_succ, ofFnTree_succ]
      congr 1
      · exact ofFnTree_shift f p base d
      · have hbase : base + d + 2 ^ p = (base + 2 ^ p) + d := by omega
        rw [hbase, ofFnTree_shift f p (base + 2 ^ p) d]

private lemma fusedRevDpStep_ofFnTree (wbFn : ℕ → Bool × Bool) (f0 f1 : ℕ → ℕ) :
    ∀ (p baseWb baseF : ℕ),
      fusedRevDpStep (ofFnTree wbFn (p + 1) baseWb)
          (ofFnTree f0 p baseF) (ofFnTree f1 p baseF) =
        ofFnTree (fun σ ↦
          (if (wbFn (baseWb + (σ - baseWb))).1 then f0 (baseF + (σ - baseWb) / 2) else 0) +
          (if (wbFn (baseWb + (σ - baseWb))).2 then f1 (baseF + (σ - baseWb) / 2) else 0))
          (p + 1) baseWb
  | 0, baseWb, baseF => by
      simp only [ofFnTree, pow_zero, fusedRevDpStep]
      congr 1
      · congr 1
        have h0 : baseWb - baseWb = 0 := Nat.sub_self _
        rw [h0]
        simp
      · congr 1
        have h1 : baseWb + 1 - baseWb = 1 := by omega
        have hdiv : (1 : ℕ) / 2 = 0 := rfl
        rw [h1, hdiv, add_zero]
  | p + 1, baseWb, baseF => by
      conv_lhs =>
        rw [ofFnTree_succ wbFn (p + 1) baseWb, ofFnTree_succ f0 p baseF,
          ofFnTree_succ f1 p baseF, fusedRevDpStep,
          fusedRevDpStep_ofFnTree wbFn f0 f1 p baseWb baseF,
          fusedRevDpStep_ofFnTree wbFn f0 f1 p (baseWb + 2 ^ (p + 1)) (baseF + 2 ^ p)]
      conv_rhs => rw [ofFnTree_succ _ (p + 1) baseWb]
      refine congrArg₂ BinTree.node ?_ ?_
      · refine ofFnTree_congr (p + 1) baseWb fun i _ ↦ ?_
        rw [show baseWb + i - baseWb = i by omega]
      · refine ofFnTree_congr (p + 1) (baseWb + 2 ^ (p + 1)) fun i _ ↦ ?_
        have hsub1 : baseWb + 2 ^ (p + 1) + i - (baseWb + 2 ^ (p + 1)) = i := by omega
        have hsub2 : baseWb + 2 ^ (p + 1) + i - baseWb = 2 ^ (p + 1) + i := by omega
        have hdiv : (2 ^ (p + 1) + i) / 2 = 2 ^ p + i / 2 := by
          rw [Nat.pow_succ', add_comm (2 * 2 ^ p) i,
            Nat.add_mul_div_left _ _ (by decide), add_comm]
        rw [hsub1, hsub2, hdiv]
        simp only [add_assoc]

/-- Leafwise linear combination for the degenerate `p = 0` case. -/
@[expose] def zipRevDpStepZero : BinTree (Bool × Bool) → BinTree ℕ → BinTree ℕ
  | .leaf (b0, b1), .leaf x => .leaf ((if b0 then x else 0) + (if b1 then x else 0))
  | _, _ => .leaf 0

/-- One backward DP step computing out-degrees for all `2 ^ p` suffixes simultaneously. -/
@[expose] def revDpStepTree : ℕ → BinTree (Bool × Bool) → BinTree ℕ → BinTree ℕ
  | 0, wb, t => zipRevDpStepZero wb t
  | _ + 1, wb, .node tL tR => fusedRevDpStep wb tL tR
  | _ + 1, _, .leaf _ => .leaf 0

/-- Node equation of `revDpStepTree` at positive height `p + 1`. -/
@[simp]
lemma revDpStepTree_succ_node (p : ℕ) (wb : BinTree (Bool × Bool)) (tL tR : BinTree ℕ) :
    revDpStepTree (p + 1) wb (.node tL tR) = fusedRevDpStep wb tL tR :=
  rfl

private lemma revDpStepTree_ofFnTree (p δ : ℕ) (g : ℕ → ℕ) :
    revDpStepTree p (wbTree p δ) (ofFnTree g p 0) =
      ofFnTree (fun σ ↦
        (if windowBalancedBool p δ σ 0 then g (σ / 2) else 0) +
        (if windowBalancedBool p δ σ 1 then
          g (σ / 2 + if p = 0 then 0 else 2 ^ (p - 1)) else 0)) p 0 := by
  cases p with
  | zero => simp [revDpStepTree, wbTree, ofFnTree, zipRevDpStepZero]
  | succ p =>
      rw [wbTree, ofFnTree_succ g p 0, revDpStepTree, ofFnTree_shift g p 0 (2 ^ p),
        fusedRevDpStep_ofFnTree]
      refine ofFnTree_congr (p + 1) 0 fun σ _ ↦ ?_
      simp only [zero_add, Nat.sub_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [add_comm (2 ^ p) (σ / 2)]

/-- Strict `m`-step backward DP evaluator reifying every `4` steps to prevent thunk blowup. -/
@[expose] def revDpIterTree (p : ℕ) (wb : BinTree (Bool × Bool)) : ℕ → BinTree ℕ → BinTree ℕ
  | 0, t => t
  | k + 1, t =>
      let next := revDpStepTree p wb t
      if k % 4 == 0 then forceNatTree next (revDpIterTree p wb k)
      else revDpIterTree p wb k next

/-- `revDpIterTree p wb k t` computes `(revDpStepTree p wb)^[k] t`. -/
lemma revDpIterTree_eq_iterate (p : ℕ) (wb : BinTree (Bool × Bool)) :
    ∀ (k : ℕ) (t : BinTree ℕ), revDpIterTree p wb k t = (revDpStepTree p wb)^[k] t
  | 0, _ => rfl
  | k + 1, t => by
      dsimp only [revDpIterTree]
      split_ifs <;>
        simp [forceNatTree_eq, revDpIterTree_eq_iterate p wb k, Function.iterate_succ_apply]

/-- Fast `(ℓ - 1)`-bit suffix-class DP computation of the maximum out-core exponent `s(m)`. -/
@[expose] def suffixCoreExp (ℓ δ m : ℕ) : ℕ :=
  let p := ℓ - 1
  let n := 2 ^ p
  let initMask := ofFnTree (fun _ ↦ true) p 0
  forceWbTree (wbTree p δ) fun wb ↦
    findMaxSat
      (fun s ↦ anyTree (peelFixBool n
        (fun mask ↦ andThresholdTree (2 ^ s) mask (revDpIterTree p wb m (mapBoolToNatTree mask)))
        initMask))
      m

private def revDpCount (p δ k : ℕ) (g₀ : ℕ → ℕ) (σ : ℕ) : ℕ :=
  ∑ v : Fin k → ZMod 2,
    if Coding.IsLocallyBalanced (p + 1) δ (Fin.append (natToBits p σ) v) then
      g₀ (bitsToNat (suffixWord p (p + k) (Nat.le_add_right p k)
        (Fin.append (natToBits p σ) v)))
    else 0

private lemma revDpCount_zero (p δ : ℕ) (g₀ : ℕ → ℕ) (σ : ℕ) (hσ : σ < 2 ^ p) :
    revDpCount p δ 0 g₀ σ = g₀ σ := by
  rw [revDpCount]
  have huniq : ∀ v : Fin 0 → ZMod 2, v = Fin.elim0 := fun v ↦ Subsingleton.elim v Fin.elim0
  rw [Finset.sum_eq_single Fin.elim0
    (fun v _ hne ↦ False.elim (hne (huniq v)))
    (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
  have hlb : Coding.IsLocallyBalanced (p + 1) δ (Fin.append (natToBits p σ) Fin.elim0) :=
    Coding.isLocallyBalanced_of_lt (Nat.lt_succ_self p) _
  have hsuf : suffixWord p (p + 0) (Nat.le_add_right p 0)
      (Fin.append (natToBits p σ) Fin.elim0) = natToBits p σ := by
    ext j; simp only [suffixWord_apply]
    have hidx : (⟨p + 0 - p + j.1, by omega⟩ : Fin (p + 0)) = Fin.castAdd 0 j := by ext; simp
    rw [hidx, Fin.append_left]
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlb), hsuf, bitsToNat_natToBits p σ hσ]

private def consEquiv (k : ℕ) : ZMod 2 × (Fin k → ZMod 2) ≃ (Fin (k + 1) → ZMod 2) where
  toFun q := Fin.cons q.1 q.2
  invFun v := (v 0, Fin.tail v)
  left_inv _ := Prod.ext rfl (by ext i; rfl)
  right_inv v := Fin.cons_self_tail v

private lemma tail_append_natToBits_cons (p k σ : ℕ) (hσ : σ < 2 ^ (p + 1)) (c : ZMod 2)
    (v : Fin k → ZMod 2) :
    Fin.tail (n := (p + 1) + k)
        (@Fin.append (p + 1) (k + 1) (ZMod 2) (natToBits (p + 1) σ) (Fin.cons c v)) =
      Fin.append (natToBits (p + 1) (σ / 2 + c.val * 2 ^ p)) v := by
  ext r; simp only [Fin.tail]
  by_cases hrp : r.1 < p
  · have hL : (@Fin.append (p + 1) (k + 1) (ZMod 2) (natToBits (p + 1) σ) (Fin.cons c v)) r.succ =
        natToBits (p + 1) σ ⟨r.1 + 1, by omega⟩ := by
      have h1 : (r.succ : Fin ((p + 1) + (k + 1))) =
          Fin.castAdd (k + 1) (⟨r.1 + 1, by omega⟩ : Fin (p + 1)) := by ext; simp
      conv_lhs => rw [h1]; rw [Fin.append_left]
    have hR : Fin.append (natToBits (p + 1) (σ / 2 + c.val * 2 ^ p)) v r =
        natToBits (p + 1) (σ / 2 + c.val * 2 ^ p) ⟨r.1, by omega⟩ := by
      have h2 : r = Fin.castAdd k (⟨r.1, by omega⟩ : Fin (p + 1)) := by ext; simp
      conv_lhs => rw [h2]; rw [Fin.append_left]
    rw [hL, hR]; simp only [natToBits_apply]
    obtain ⟨d, hd⟩ : ∃ d : ℕ, p = r.1 + (d + 1) := ⟨p - r.1 - 1, by omega⟩
    have hpow : 2 ^ p = 2 ^ r.1 * (2 * 2 ^ d) := by
      calc 2 ^ p = 2 ^ (r.1 + (d + 1)) := congr_arg (2 ^ ·) hd
        _ = 2 ^ r.1 * (2 * 2 ^ d) := by rw [pow_add, pow_succ']
    have hpos : 0 < 2 ^ r.1 := by positivity
    have hmul : (σ / 2 + c.val * 2 ^ p) / 2 ^ r.1 =
        (σ / 2) / 2 ^ r.1 + c.val * (2 * 2 ^ d) := by
      have hrew : c.val * 2 ^ p = (c.val * (2 * 2 ^ d)) * 2 ^ r.1 := by rw [hpow]; ring
      rw [hrew, Nat.add_mul_div_right _ _ hpos]
    have hmod : ((σ / 2) / 2 ^ r.1 + c.val * (2 * 2 ^ d)) % 2 =
        ((σ / 2) / 2 ^ r.1) % 2 := by
      have h2 : c.val * (2 * 2 ^ d) = 2 * (c.val * 2 ^ d) := by ring
      rw [h2]; omega
    rw [hmul, hmod, Nat.div_div_eq_div_mul, pow_succ']
  · by_cases hreq : r.1 = p
    · have hL : (@Fin.append (p + 1) (k + 1) (ZMod 2) (natToBits (p + 1) σ) (Fin.cons c v)) r.succ =
          c := by
        have h1 : (r.succ : Fin ((p + 1) + (k + 1))) =
            Fin.natAdd (p + 1) (0 : Fin (k + 1)) := by ext; simp [hreq]
        conv_lhs => rw [h1]; rw [Fin.append_right, Fin.cons_zero]
      have hR : Fin.append (natToBits (p + 1) (σ / 2 + c.val * 2 ^ p)) v r =
          natToBits (p + 1) (σ / 2 + c.val * 2 ^ p) ⟨p, by omega⟩ := by
        have h2 : r = Fin.castAdd k (⟨p, by omega⟩ : Fin (p + 1)) := by ext; simp [hreq]
        conv_lhs => rw [h2]; rw [Fin.append_left]
      rw [hL, hR]; simp only [natToBits_apply]
      have hdiv2 : σ / 2 < 2 ^ p := by rw [Nat.pow_succ'] at hσ; omega
      have hdivp : (σ / 2 + c.val * 2 ^ p) / 2 ^ p = c.val := by
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hdiv2, zero_add]
      have hcval : c.val < 2 := by have h := Coding.zmod_two_val_le_one c; omega
      rw [hdivp, Nat.mod_eq_of_lt hcval, ZMod.natCast_zmod_val]
    · have hr_gt : p + 1 ≤ r.1 := by omega
      have hr_lt : r.1 < (p + 1) + k := r.2
      have hL : (@Fin.append (p + 1) (k + 1) (ZMod 2) (natToBits (p + 1) σ) (Fin.cons c v)) r.succ =
          v ⟨r.1 - (p + 1), by omega⟩ := by
        have h1 : (r.succ : Fin ((p + 1) + (k + 1))) =
            Fin.natAdd (p + 1) (Fin.succ ⟨r.1 - (p + 1), by omega⟩) := by ext; simp; omega
        conv_lhs => rw [h1]; rw [Fin.append_right, Fin.cons_succ]
      have hR : Fin.append (natToBits (p + 1) (σ / 2 + c.val * 2 ^ p)) v r =
          v ⟨r.1 - (p + 1), by omega⟩ := by
        have h2 : r = Fin.natAdd (p + 1) (⟨r.1 - (p + 1), by omega⟩ : Fin k) := by ext; simp; omega
        conv_lhs => rw [h2]; rw [Fin.append_right]
      rw [hL, hR]

private lemma isLocallyBalanced_append_cons_iff (p δ k σ : ℕ) (hσ : σ < 2 ^ (p + 1))
    (c : ZMod 2) (v : Fin k → ZMod 2) :
    Coding.IsLocallyBalanced (p + 2) δ
        (Fin.append (natToBits (p + 1) σ) (Fin.cons c v : Fin (k + 1) → ZMod 2)) ↔
      windowBalancedBool (p + 1) δ σ c.val = true ∧
        Coding.IsLocallyBalanced (p + 2) δ
          (Fin.append (natToBits (p + 1) (σ / 2 + c.val * 2 ^ p)) v) := by
  set W : Fin ((p + 1) + (k + 1)) → ZMod 2 :=
    @Fin.append (p + 1) (k + 1) (ZMod 2) (natToBits (p + 1) σ) (Fin.cons c v)
  rw [← tail_append_natToBits_cons p k σ hσ c v,
    Coding.isLocallyBalanced_iff_two_mul_int, Coding.isLocallyBalanced_iff_two_mul_int,
    windowBalancedBool, windowWtBalanced_eq_true]
  have hwt0 : hammingNorm (Coding.wordSlice W 0 (p + 2) (by omega)) =
      popcountBits (p + 1) σ + c.val := by
    have hpop : popcountBits (p + 1) σ = hammingNorm (natToBits (p + 1) σ) := by
      conv_lhs => rw [← bitsToNat_natToBits (p + 1) σ hσ]
      exact popcountBits_bitsToNat _
    rw [hpop]
    suffices h : (hammingNorm (Coding.wordSlice W 0 (p + 2) (by omega)) : ℤ) =
        (hammingNorm (natToBits (p + 1) σ) : ℤ) + (c.val : ℤ) by omega
    rw [Coding.hammingNorm_eq_sum_ite, Coding.hammingNorm_eq_sum_ite, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcoord : Coding.wordSlice W 0 (p + 2) (by omega) j.castSucc = natToBits (p + 1) σ j := by
        rw [Coding.wordSlice_apply]
        dsimp only [W]
        have hidx : (⟨0 + j.castSucc.1, by omega⟩ : Fin ((p + 1) + (k + 1))) =
            Fin.castAdd (k + 1) j := by ext; simp
        rw [hidx, Fin.append_left]
      rw [hcoord]
    · have hcoord : Coding.wordSlice W 0 (p + 2) (by omega) (Fin.last (p + 1)) = c := by
        rw [Coding.wordSlice_apply]
        dsimp only [W]
        have hidx : (⟨0 + (Fin.last (p + 1)).1, by omega⟩ : Fin ((p + 1) + (k + 1))) =
            Fin.natAdd (p + 1) (0 : Fin (k + 1)) := by ext; simp
        rw [hidx, Fin.append_right, Fin.cons_zero]
      rw [hcoord]
      rcases Coding.zmod_two_eq_zero_or_one c with rfl | rfl
      · simp
      · decide
  have hslice_succ : ∀ i (hi : (i + 1) + (p + 2) ≤ (p + 1) + (k + 1))
      (hi' : i + (p + 2) ≤ (p + 1) + k),
      Coding.wordSlice W (i + 1) (p + 2) hi =
        Coding.wordSlice (Fin.tail (n := (p + 1) + k) W) i (p + 2) hi' := by
    intro i hi hi'
    ext j
    simp only [Coding.wordSlice_apply, Fin.tail]
    congr 1; ext; simp; omega
  constructor
  · intro h
    refine ⟨?_, fun i hi' ↦ ?_⟩
    · have h0 := h 0 (by omega)
      rw [hwt0] at h0
      exact h0
    · have hs := h (i + 1) (by omega)
      rwa [hslice_succ i (by omega) hi'] at hs
  · rintro ⟨h0, htail⟩ i hi
    cases i with
    | zero => rw [hwt0]; exact h0
    | succ i' => rw [hslice_succ i' hi (by omega)]; exact htail i' (by omega)

private lemma revDpCount_succ (p δ k : ℕ) (g₀ : ℕ → ℕ) (σ : ℕ) (hσ : σ < 2 ^ p) :
    revDpCount p δ (k + 1) g₀ σ =
      (if windowBalancedBool p δ σ 0 then revDpCount p δ k g₀ (σ / 2) else 0) +
      (if windowBalancedBool p δ σ 1 then
        revDpCount p δ k g₀ (σ / 2 + if p = 0 then 0 else 2 ^ (p - 1)) else 0) := by
  rw [revDpCount, ← Fintype.sum_equiv (consEquiv k)
    (fun q ↦ if Coding.IsLocallyBalanced (p + 1) δ
        (Fin.append (natToBits p σ) (Fin.cons q.1 q.2 : Fin (k + 1) → ZMod 2)) then
      g₀ (bitsToNat (suffixWord p (p + (k + 1)) (Nat.le_add_right p (k + 1))
        (Fin.append (natToBits p σ) (Fin.cons q.1 q.2 : Fin (k + 1) → ZMod 2)))) else 0)
    _ (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hpair : ∀ F : ZMod 2 → ℕ, (∑ c : ZMod 2, F c) = F 0 + F 1 := fun F ↦ by
    rw [← Finset.sum_pair h01]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext c; rcases Coding.zmod_two_eq_zero_or_one c with rfl | rfl <;> simp
  rw [hpair]
  cases p with
  | zero =>
      have hσ0 : σ = 0 := by omega
      subst hσ0
      simp only [Nat.zero_div, ↓reduceIte, add_zero]
      have hterm0 : ∀ c : ZMod 2,
          (∑ v : Fin k → ZMod 2,
            if Coding.IsLocallyBalanced 1 δ
                (Fin.append (natToBits 0 0) (Fin.cons c v : Fin (k + 1) → ZMod 2)) then
              g₀ (bitsToNat (suffixWord 0 (0 + (k + 1)) (Nat.le_add_right 0 (k + 1))
                (Fin.append (natToBits 0 0) (Fin.cons c v : Fin (k + 1) → ZMod 2)))) else 0) =
          if windowBalancedBool 0 δ 0 c.val = true then
            revDpCount 0 δ k g₀ 0
          else 0 := by
        intro c
        have hlb_c : ∀ v : Fin k → ZMod 2,
            Coding.IsLocallyBalanced 1 δ
              (Fin.append (natToBits 0 0) (Fin.cons c v : Fin (k + 1) → ZMod 2)) ↔
              windowBalancedBool 0 δ 0 c.val = true ∧
                Coding.IsLocallyBalanced 1 δ (Fin.append (natToBits 0 0) v) := by
          intro v
          rw [Coding.isLocallyBalanced_iff_two_mul_int, Coding.isLocallyBalanced_iff_two_mul_int,
            windowBalancedBool, windowWtBalanced_eq_true]
          have hwt0 : hammingNorm (Coding.wordSlice
              (Fin.append (natToBits 0 0) (Fin.cons c v : Fin (k + 1) → ZMod 2))
              0 1 (by omega)) = c.val := by
            suffices h : (hammingNorm (Coding.wordSlice
                (Fin.append (natToBits 0 0) (Fin.cons c v : Fin (k + 1) → ZMod 2))
                0 1 (by omega)) : ℤ) = (c.val : ℤ) by omega
            rw [Coding.hammingNorm_eq_sum_ite, Fin.sum_univ_one]
            simp only [Coding.wordSlice_apply, Fin.val_zero, add_zero]
            have hidx : (⟨0, by omega⟩ : Fin (0 + (k + 1))) = Fin.natAdd 0 0 := by ext; simp
            rw [hidx, Fin.append_right, Fin.cons_zero]
            rcases Coding.zmod_two_eq_zero_or_one c with rfl | rfl
            · simp
            · decide
          constructor
          · intro h
            refine ⟨by simpa [popcountBits_zero, hwt0] using h 0 (by omega), fun i hi ↦ ?_⟩
            have hs := h (i + 1) (by omega)
            have hslice : Coding.wordSlice
                (Fin.append (natToBits 0 0) (Fin.cons c v : Fin (k + 1) → ZMod 2))
                (i + 1) 1 (by omega) =
                Coding.wordSlice (Fin.append (natToBits 0 0) v) i 1 hi := by
              ext j
              simp only [Coding.wordSlice_apply]
              have h1 : (⟨i + 1 + j.1, by omega⟩ : Fin (0 + (k + 1))) =
                  Fin.natAdd 0 ⟨i + 1 + j.1, by omega⟩ := by ext; simp
              have h2 : (⟨i + j.1, by omega⟩ : Fin (0 + k)) =
                  Fin.natAdd 0 ⟨i + j.1, by omega⟩ := by ext; simp
              rw [h1, Fin.append_right, h2, Fin.append_right]
              have hsub : (⟨i + 1 + j.1, by omega⟩ : Fin (k + 1)) =
                  Fin.succ ⟨i + j.1, by omega⟩ := by ext; simp
              rw [hsub, Fin.cons_succ]
            rwa [hslice] at hs
          · rintro ⟨h0, hv⟩ i hi
            cases i with
            | zero => simpa [popcountBits_zero, hwt0] using h0
            | succ i' =>
                have hslice : Coding.wordSlice
                    (Fin.append (natToBits 0 0) (Fin.cons c v : Fin (k + 1) → ZMod 2))
                    (i' + 1) 1 hi =
                    Coding.wordSlice (Fin.append (natToBits 0 0) v) i' 1 (by omega) := by
                  ext j
                  simp only [Coding.wordSlice_apply]
                  have h1 : (⟨i' + 1 + j.1, by omega⟩ : Fin (0 + (k + 1))) =
                      Fin.natAdd 0 ⟨i' + 1 + j.1, by omega⟩ := by ext; simp
                  have h2 : (⟨i' + j.1, by omega⟩ : Fin (0 + k)) =
                      Fin.natAdd 0 ⟨i' + j.1, by omega⟩ := by ext; simp
                  rw [h1, Fin.append_right, h2, Fin.append_right]
                  have hsub : (⟨i' + 1 + j.1, by omega⟩ : Fin (k + 1)) =
                      Fin.succ ⟨i' + j.1, by omega⟩ := by ext; simp
                  rw [hsub, Fin.cons_succ]
                rw [hslice]
                exact hv i' (by omega)
        by_cases hwb : windowBalancedBool 0 δ 0 c.val = true
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hwb), revDpCount]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hsuf0 : bitsToNat (suffixWord 0 (0 + (k + 1)) (Nat.le_add_right 0 (k + 1))
              (Fin.append (natToBits 0 0)
                (Fin.cons c v : Fin (k + 1) → ZMod 2))) = 0 := by
            exact Nat.lt_one_iff.mp (bitsToNat_lt _)
          have hsuf1 : bitsToNat (suffixWord 0 (0 + k) (Nat.le_add_right 0 k)
              (Fin.append (natToBits 0 0) v)) = 0 := by
            exact Nat.lt_one_iff.mp (bitsToNat_lt _)
          rw [hsuf0, hsuf1]
          exact if_congr (by simp [hlb_c v, hwb]) rfl rfl
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hwb h)]
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          rw [ite_eq_right_iff]
          intro hlb
          exact False.elim (hwb ((hlb_c v).mp hlb).1)
      rw [hterm0 0, hterm0 1]
      rfl
  | succ p =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hterm : ∀ c : ZMod 2,
          (∑ v : Fin k → ZMod 2,
            if Coding.IsLocallyBalanced (p + 1 + 1) δ
                (Fin.append (natToBits (p + 1) σ) (Fin.cons c v : Fin (k + 1) → ZMod 2)) then
              g₀ (bitsToNat (suffixWord (p + 1) ((p + 1) + (k + 1))
                (Nat.le_add_right (p + 1) (k + 1))
                (Fin.append (natToBits (p + 1) σ) (Fin.cons c v : Fin (k + 1) → ZMod 2)))) else 0) =
          if windowBalancedBool (p + 1) δ σ c.val = true then
            revDpCount (p + 1) δ k g₀ (σ / 2 + c.val * 2 ^ p)
          else 0 := by
        intro c
        by_cases hwb : windowBalancedBool (p + 1) δ σ c.val = true
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hwb), revDpCount]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hlb := isLocallyBalanced_append_cons_iff p δ k σ hσ c v
          have hsuf : suffixWord (p + 1) ((p + 1) + (k + 1)) (Nat.le_add_right (p + 1) (k + 1))
              (Fin.append (natToBits (p + 1) σ) (Fin.cons c v : Fin (k + 1) → ZMod 2)) =
              suffixWord (p + 1) ((p + 1) + k) (Nat.le_add_right (p + 1) k)
                (Fin.append (natToBits (p + 1) (σ / 2 + c.val * 2 ^ p)) v) := by
            rw [← tail_append_natToBits_cons p k σ hσ c v]
            ext j
            simp only [suffixWord_apply, Fin.tail]
            congr 1; ext; simp; omega
          rw [hsuf]
          exact if_congr (by simpa [hwb] using hlb) rfl rfl
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hwb h)]
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          have hlb := isLocallyBalanced_append_cons_iff p δ k σ hσ c v
          rw [ite_eq_right_iff]
          intro h
          exact False.elim (hwb (hlb.mp h).1)
      rw [hterm 0, hterm 1]
      have hz0 : (0 : ZMod 2).val = 0 := rfl
      have hz1 : (1 : ZMod 2).val = 1 := rfl
      rw [hz0, hz1]
      simp

private lemma revDpCount_eq_abstractSuffixOutDeg (ℓ δ m : ℕ) (hℓ : 1 ≤ ℓ) (hp : ℓ - 1 ≤ m)
    (S : Finset (Fin (ℓ - 1) → ZMod 2)) (σ : ℕ) :
    revDpCount (ℓ - 1) δ m (fun τ ↦ if natToBits (ℓ - 1) τ ∈ S then 1 else 0) σ =
      abstractSuffixOutDeg ℓ δ m hp S (natToBits (ℓ - 1) σ) := by
  have hp1 : (ℓ - 1) + 1 = ℓ := by omega
  have hcard : ((Coding.locallyBalancedWords m ℓ δ).filter fun v ↦
      suffixWord (ℓ - 1) m hp v ∈ S ∧
        Coding.IsLocallyBalanced ℓ δ
          (Fin.append (natToBits (ℓ - 1) σ) (prefixWord (ℓ - 1) m hp v))) =
      Finset.univ.filter fun v : Fin m → ZMod 2 ↦
        Coding.IsLocallyBalanced ℓ δ v ∧
          (suffixWord (ℓ - 1) m hp v ∈ S ∧
            Coding.IsLocallyBalanced ℓ δ
              (Fin.append (natToBits (ℓ - 1) σ) (prefixWord (ℓ - 1) m hp v))) := by
    ext v
    simp only [Finset.mem_filter, Coding.mem_locallyBalancedWords, Finset.mem_univ, true_and]
  rw [revDpCount, abstractSuffixOutDeg_def, hcard, Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hsuf : suffixWord (ℓ - 1) ((ℓ - 1) + m) (Nat.le_add_right (ℓ - 1) m)
      (Fin.append (natToBits (ℓ - 1) σ) v) = suffixWord (ℓ - 1) m hp v := by
    ext j
    simp only [suffixWord_apply]
    have hidx : (⟨(ℓ - 1) + m - (ℓ - 1) + j.1, by omega⟩ : Fin ((ℓ - 1) + m)) =
        Fin.natAdd (ℓ - 1) ⟨m - (ℓ - 1) + j.1, by omega⟩ := by ext; simp; omega
    rw [hidx, Fin.append_right]
  rw [hsuf, natToBits_bitsToNat]
  have hlb : Coding.IsLocallyBalanced ((ℓ - 1) + 1) δ (Fin.append (natToBits (ℓ - 1) σ) v) ↔
      Coding.IsLocallyBalanced ℓ δ v ∧
        Coding.IsLocallyBalanced ℓ δ
          (Fin.append (natToBits (ℓ - 1) σ) (prefixWord (ℓ - 1) m hp v)) := by
    rw [hp1, Coding.isLocallyBalanced_iff_two_mul_int, Coding.isLocallyBalanced_iff_two_mul_int,
      Coding.isLocallyBalanced_iff_two_mul_int]
    constructor
    · intro h
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hs := h ((ℓ - 1) + i) (by omega)
        have hslice : Coding.wordSlice (Fin.append (natToBits (ℓ - 1) σ) v) ((ℓ - 1) + i) ℓ
            (by omega) = Coding.wordSlice v i ℓ hi := by
          ext j
          simp only [Coding.wordSlice_apply]
          have hidx : (⟨(ℓ - 1) + i + j.1, by omega⟩ : Fin ((ℓ - 1) + m)) =
              Fin.natAdd (ℓ - 1) ⟨i + j.1, by omega⟩ := by ext; simp; omega
          rw [hidx, Fin.append_right]
        rwa [hslice] at hs
      · have hs := h i (by omega)
        have hslice : Coding.wordSlice (Fin.append (natToBits (ℓ - 1) σ) v) i ℓ (by omega) =
            Coding.wordSlice (Fin.append (natToBits (ℓ - 1) σ) (prefixWord (ℓ - 1) m hp v))
              i ℓ hi := by
          ext j
          simp only [Coding.wordSlice_apply]
          by_cases hj : i + j.1 < ℓ - 1
          · have h1 : (⟨i + j.1, by omega⟩ : Fin ((ℓ - 1) + m)) =
                Fin.castAdd m ⟨i + j.1, hj⟩ := rfl
            have h2 : (⟨i + j.1, by omega⟩ : Fin ((ℓ - 1) + (ℓ - 1))) =
                Fin.castAdd (ℓ - 1) ⟨i + j.1, hj⟩ := rfl
            rw [h1, Fin.append_left, h2, Fin.append_left]
          · have h1 : (⟨i + j.1, by omega⟩ : Fin ((ℓ - 1) + m)) =
                Fin.natAdd (ℓ - 1) ⟨i + j.1 - (ℓ - 1), by omega⟩ := by ext; simp; omega
            have h2 : (⟨i + j.1, by omega⟩ : Fin ((ℓ - 1) + (ℓ - 1))) =
                Fin.natAdd (ℓ - 1) ⟨i + j.1 - (ℓ - 1), by omega⟩ := by ext; simp; omega
            rw [h1, Fin.append_right, h2, Fin.append_right]
            simp [prefixWord_apply]
        rwa [hslice] at hs
    · rintro ⟨hv, hcross⟩ i hi
      by_cases hip : ℓ - 1 ≤ i
      · have hi' : (i - (ℓ - 1)) + ℓ ≤ m := by omega
        have hslice : Coding.wordSlice (Fin.append (natToBits (ℓ - 1) σ) v) i ℓ hi =
            Coding.wordSlice v (i - (ℓ - 1)) ℓ hi' := by
          ext j
          simp only [Coding.wordSlice_apply]
          have hidx : (⟨i + j.1, by omega⟩ : Fin ((ℓ - 1) + m)) =
              Fin.natAdd (ℓ - 1) ⟨i - (ℓ - 1) + j.1, by omega⟩ := by ext; simp; omega
          rw [hidx, Fin.append_right]
        rw [hslice]
        exact hv (i - (ℓ - 1)) hi'
      · have hi' : i + ℓ ≤ (ℓ - 1) + (ℓ - 1) := by omega
        have hslice : Coding.wordSlice (Fin.append (natToBits (ℓ - 1) σ) v) i ℓ hi =
            Coding.wordSlice (Fin.append (natToBits (ℓ - 1) σ) (prefixWord (ℓ - 1) m hp v))
              i ℓ hi' := by
          ext j
          simp only [Coding.wordSlice_apply]
          by_cases hj : i + j.1 < ℓ - 1
          · have h1 : (⟨i + j.1, by omega⟩ : Fin ((ℓ - 1) + m)) =
                Fin.castAdd m ⟨i + j.1, hj⟩ := rfl
            have h2 : (⟨i + j.1, by omega⟩ : Fin ((ℓ - 1) + (ℓ - 1))) =
                Fin.castAdd (ℓ - 1) ⟨i + j.1, hj⟩ := rfl
            rw [h1, Fin.append_left, h2, Fin.append_left]
          · have h1 : (⟨i + j.1, by omega⟩ : Fin ((ℓ - 1) + m)) =
                Fin.natAdd (ℓ - 1) ⟨i + j.1 - (ℓ - 1), by omega⟩ := by ext; simp; omega
            have h2 : (⟨i + j.1, by omega⟩ : Fin ((ℓ - 1) + (ℓ - 1))) =
                Fin.natAdd (ℓ - 1) ⟨i + j.1 - (ℓ - 1), by omega⟩ := by ext; simp; omega
            rw [h1, Fin.append_right, h2, Fin.append_right]
            simp [prefixWord_apply]
        rw [hslice]
        exact hcross i hi'
  by_cases h0 : Coding.IsLocallyBalanced ((ℓ - 1) + 1) δ (Fin.append (natToBits (ℓ - 1) σ) v)
  · rcases hlb.mp h0 with ⟨h1, h3⟩; simp [h0, h1, h3]
  · have hnot := mt hlb.mpr h0
    by_cases h1 : Coding.IsLocallyBalanced ℓ δ v <;>
      by_cases h3 : Coding.IsLocallyBalanced ℓ δ
        (Fin.append (natToBits (ℓ - 1) σ) (prefixWord (ℓ - 1) m hp v))
    · exact False.elim (hnot ⟨h1, h3⟩)
    · simp [h0, h3]
    · simp [h0, h1]
    · simp [h0, h1]

private lemma revDpIterTree_ofFnTree_eq_abstractSuffixOutDeg (ℓ δ m : ℕ) (hℓ : 1 ≤ ℓ)
    (hm : ℓ - 1 ≤ m) (maskFn : ℕ → Bool) :
    revDpIterTree (ℓ - 1) (wbTree (ℓ - 1) δ) m (mapBoolToNatTree (ofFnTree maskFn (ℓ - 1) 0)) =
      ofFnTree (fun σ ↦
        abstractSuffixOutDeg ℓ δ m hm
          (Finset.univ.filter fun u ↦ maskFn (bitsToNat u) = true)
          (natToBits (ℓ - 1) σ)) (ℓ - 1) 0 := by
  set p := ℓ - 1
  rw [revDpIterTree_eq_iterate, mapBoolToNatTree_ofFnTree]
  let S : Finset (Fin p → ZMod 2) := Finset.univ.filter fun u ↦ maskFn (bitsToNat u) = true
  let g₀ : ℕ → ℕ := fun τ ↦ if maskFn τ = true then 1 else 0
  have hdp : ∀ r : ℕ,
      (revDpStepTree p (wbTree p δ))^[r] (ofFnTree g₀ p 0) =
        ofFnTree (revDpCount p δ r g₀) p 0 := by
    intro r
    induction r with
    | zero =>
        rw [Function.iterate_zero_apply]
        refine ofFnTree_congr p 0 fun σ hσ ↦ ?_
        rw [zero_add]
        exact (revDpCount_zero p δ g₀ σ hσ).symm
    | succ r ihr =>
        rw [Function.iterate_succ_apply', ihr, revDpStepTree_ofFnTree]
        refine ofFnTree_congr p 0 fun σ hσ ↦ ?_
        rw [zero_add]
        exact (revDpCount_succ p δ r g₀ σ hσ).symm
  rw [hdp m]
  refine ofFnTree_congr p 0 fun σ _ ↦ ?_
  rw [zero_add]
  have hg₀ : ∀ τ < 2 ^ p, g₀ τ = if natToBits p τ ∈ S then 1 else 0 := by
    intro τ hτ
    simp [g₀, S, bitsToNat_natToBits p τ hτ]
  have hrev_eq : revDpCount p δ m g₀ σ =
      revDpCount p δ m (fun τ ↦ if natToBits p τ ∈ S then 1 else 0) σ := by
    dsimp only [revDpCount]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hlb : Coding.IsLocallyBalanced (p + 1) δ (Fin.append (natToBits p σ) v)
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlb),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hlb)]
      exact hg₀ _ (bitsToNat_lt _)
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hlb h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hlb h)]
  rw [hrev_eq]
  exact revDpCount_eq_abstractSuffixOutDeg ℓ δ m hℓ hm S σ

/-- Iterating the `BinTree Bool` peeling operator from `allTrue` computes the exact indicator
tree of `(abstractSuffixPeel ℓ δ m s hm)^[k] Finset.univ`. -/
lemma dpPeelStep_iterate_eq_ofFnTree (ℓ δ m s : ℕ) (hℓ : 1 ≤ ℓ) (hm : ℓ - 1 ≤ m) :
    ∀ k : ℕ,
      (fun mask ↦ andThresholdTree (2 ^ s) mask
        (revDpIterTree (ℓ - 1) (wbTree (ℓ - 1) δ) m (mapBoolToNatTree mask)))^[k]
        (ofFnTree (fun _ ↦ true) (ℓ - 1) 0) =
      ofFnTree (fun σ ↦
        decide (natToBits (ℓ - 1) σ ∈ (abstractSuffixPeel ℓ δ m s hm)^[k] Finset.univ))
        (ℓ - 1) 0 := by
  set p := ℓ - 1
  intro k
  induction k with
  | zero =>
      rw [Function.iterate_zero_apply, Function.iterate_zero_apply]
      refine ofFnTree_congr p 0 fun σ _ ↦ ?_
      simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        revDpIterTree_ofFnTree_eq_abstractSuffixOutDeg ℓ δ m hℓ hm,
        andThresholdTree_ofFnTree]
      refine ofFnTree_congr p 0 fun σ _ ↦ ?_
      rw [zero_add]
      have hS_eq :
          (Finset.univ.filter fun u : Fin p → ZMod 2 ↦
            decide (natToBits p (bitsToNat u) ∈
              (abstractSuffixPeel ℓ δ m s hm)^[k] Finset.univ) = true) =
          (abstractSuffixPeel ℓ δ m s hm)^[k] Finset.univ := by
        ext u
        simp [natToBits_bitsToNat]
      rw [hS_eq]
      simp [mem_abstractSuffixPeel]

/-- Exact equivalence between `algorithm1OutDegExp ℓ δ m` and the `(ℓ - 1)`-bit suffix-class DP
computation `suffixCoreExp ℓ δ m` for all `1 ≤ ℓ` and `ℓ - 1 ≤ m`. -/
theorem algorithm1OutDegExp_eq_suffixCoreExp (ℓ δ m : ℕ) (hℓ : 1 ≤ ℓ) (hm : ℓ - 1 ≤ m) :
    algorithm1OutDegExp ℓ δ m = suffixCoreExp ℓ δ m := by
  rw [algorithm1OutDegExp_def, suffixCoreExp, forceWbTree_eq, findMaxSat_eq_sup]
  refine Finset.sup_congr rfl fun s _ ↦ ?_
  set p := ℓ - 1
  set n := 2 ^ p
  set wb := wbTree p δ
  set initMask : BinTree Bool := ofFnTree (fun _ ↦ true) p 0
  set f : BinTree Bool → BinTree Bool :=
    fun mask ↦ andThresholdTree (2 ^ s) mask (revDpIterTree p wb m (mapBoolToNatTree mask))
  have hiter := dpPeelStep_iterate_eq_ofFnTree ℓ δ m s hℓ hm
  have hfix : f (f^[n] initMask) = f^[n] initMask := by
    rw [← Function.iterate_succ_apply' f n initMask, hiter (n + 1), hiter n,
      Function.iterate_succ_apply']
    have hcore := abstractSuffixPeel_abstractSuffixCore_eq ℓ δ m s hm
    rw [abstractSuffixCore_def] at hcore
    rw [hcore]
  rw [peelFixBool_eq_iterate f n initMask hfix]
  have hne_iff :
      anyTree (f^[n] initMask) = true ↔ (outCore ℓ δ m s).Nonempty := by
    rw [outCore_nonempty_iff_abstractSuffixCore_nonempty ℓ δ m s hℓ hm,
      abstractSuffixCore_def, hiter n, anyTree_ofFnTree]
    simp_rw [zero_add, decide_eq_true_eq]
    constructor
    · rintro ⟨σ, _, hmem⟩; exact ⟨natToBits p σ, hmem⟩
    · rintro ⟨σ, hmem⟩; exact ⟨bitsToNat σ, bitsToNat_lt σ, by rwa [natToBits_bitsToNat]⟩
  by_cases hne : (outCore ℓ δ m s).Nonempty
  · have htrue : anyTree (f^[n] initMask) = true := hne_iff.mpr hne
    simp [hne, htrue]
  · have hfalse : ¬ (anyTree (f^[n] initMask) = true) := fun h ↦ hne (hne_iff.mp h)
    simp [hne, hfalse]

/-- Lower-bound theorem from any nonempty fixed point of the `BinTree Bool` peeling operator. -/
theorem le_algorithm1OutDegExp_of_ofFnTree_fix {ℓ δ m s : ℕ} (hℓ : Even ℓ) (hδ : 0 < δ)
    (hℓ1 : 1 ≤ ℓ) (hm : ℓ - 1 ≤ m) (maskFn : ℕ → Bool)
    (hany : anyTree (ofFnTree maskFn (ℓ - 1) 0) = true)
    (hfix : andThresholdTree (2 ^ s) (ofFnTree maskFn (ℓ - 1) 0)
        (revDpIterTree (ℓ - 1) (wbTree (ℓ - 1) δ) m
          (mapBoolToNatTree (ofFnTree maskFn (ℓ - 1) 0))) =
      ofFnTree maskFn (ℓ - 1) 0) :
    s ≤ algorithm1OutDegExp ℓ δ m := by
  set p := ℓ - 1
  rw [anyTree_ofFnTree] at hany
  rw [revDpIterTree_ofFnTree_eq_abstractSuffixOutDeg ℓ δ m hℓ1 hm maskFn,
    andThresholdTree_ofFnTree] at hfix
  let S : Finset (Fin p → ZMod 2) := Finset.univ.filter fun u ↦ maskFn (bitsToNat u) = true
  have hSne : S.Nonempty := by
    rcases hany with ⟨σ, hσ, htrue⟩
    rw [zero_add] at htrue
    exact ⟨natToBits p σ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rwa [bitsToNat_natToBits p σ hσ]⟩⟩
  have hofFn_inj : ∀ {r base : ℕ} {f g : ℕ → Bool},
      ofFnTree f r base = ofFnTree g r base → ∀ i < 2 ^ r, f (base + i) = g (base + i) := by
    intro r
    induction r with
    | zero =>
        intro base f g heq i hi
        have hi0 : i = 0 := by omega
        subst hi0
        rw [add_zero]
        injection heq
    | succ r ihr =>
        intro base f g heq i hi
        injection heq with hL hR
        by_cases hlt : i < 2 ^ r
        · exact ihr hL i hlt
        · have h2 : i - 2 ^ r < 2 ^ r := by rw [Nat.pow_succ'] at hi; omega
          have hr := ihr hR (i - 2 ^ r) h2
          rwa [add_assoc, Nat.add_sub_cancel' (by omega)] at hr
  have hsub : S ⊆ abstractSuffixPeel ℓ δ m s hm S := by
    intro u hu
    have hpt := hofFn_inj hfix (bitsToNat u) (bitsToNat_lt u)
    rw [zero_add, natToBits_bitsToNat] at hpt
    have hmu : maskFn (bitsToNat u) = true := (Finset.mem_filter.mp hu).2
    rw [hmu, Bool.true_and, decide_eq_true_eq] at hpt
    exact (mem_abstractSuffixPeel ℓ δ m s hm S u).mpr ⟨hu, hpt⟩
  rcases liftSuffixSet_nonempty_of_abstractSuffixPeel_sub ℓ δ m s hm S hSne hsub with
    ⟨hLne, hLdeg⟩
  exact (algorithm1OutDegExp_isMax hℓ hδ m).2 s ⟨liftSuffixSet ℓ δ m hm S, hLne, hLdeg⟩

/-- Decode a little-endian `List UInt64` bitmask into a height-`p` `BinTree Bool`. -/
def certTreeOfWords (words : List UInt64) (p : ℕ) : BinTree Bool :=
  ofFnTree (fun σ ↦ ((words.getD (σ / 64) 0 >>> (UInt64.ofNat (σ % 64))) &&& 1) == 1) p 0

/-- One-pass fixed-point certificate check confirming `s ≤ algorithm1OutDegExp ℓ δ m`. -/
def checkCertLower (ℓ δ m s : ℕ) (words : List UInt64) : Bool :=
  let p := ℓ - 1
  forceBoolTree (certTreeOfWords words p) fun cert ↦
    forceWbTree (wbTree p δ) fun wb ↦
      anyTree cert &&
        (andThresholdTree (2 ^ s) cert (revDpIterTree p wb m (mapBoolToNatTree cert)) == cert)

/-- Lower-bound certificate theorem: if `checkCertLower ℓ δ m s words = true`, then
`s ≤ algorithm1OutDegExp ℓ δ m`. -/
theorem le_algorithm1OutDegExp_of_cert {ℓ δ m s : ℕ} (hℓ : Even ℓ) (hδ : 0 < δ)
    (hℓ1 : 1 ≤ ℓ) (hm : ℓ - 1 ≤ m) (words : List UInt64)
    (hcert : checkCertLower ℓ δ m s words = true) :
    s ≤ algorithm1OutDegExp ℓ δ m := by
  dsimp only [checkCertLower] at hcert
  rw [forceBoolTree_eq, forceWbTree_eq, Bool.and_eq_true, beq_iff_eq] at hcert
  exact le_algorithm1OutDegExp_of_ofFnTree_fix hℓ hδ hℓ1 hm _ hcert.1 hcert.2

/-- `k`-step empty-peeling check confirming `outCore ℓ δ m (s + 1) = ∅`. -/
def checkPeelEmpty (ℓ δ m s k : ℕ) : Bool :=
  let p := ℓ - 1
  let initMask := ofFnTree (fun _ ↦ true) p 0
  forceWbTree (wbTree p δ) fun wb ↦
    !(anyTree (peelFixBool k
      (fun mask ↦ andThresholdTree (2 ^ (s + 1)) mask
        (revDpIterTree p wb m (mapBoolToNatTree mask)))
      initMask))

/-- Upper-bound peeling theorem: if `checkPeelEmpty ℓ δ m s k = true` for any step bound `k`,
then `algorithm1OutDegExp ℓ δ m ≤ s`. -/
theorem algorithm1OutDegExp_le_of_peel_empty {ℓ δ m s : ℕ} (hℓ1 : 1 ≤ ℓ) (hm : ℓ - 1 ≤ m)
    (k : ℕ) (hemp : checkPeelEmpty ℓ δ m s k = true) :
    algorithm1OutDegExp ℓ δ m ≤ s := by
  set p := ℓ - 1
  dsimp only [checkPeelEmpty] at hemp
  rw [forceWbTree_eq, Bool.not_eq_true'] at hemp
  let initMask : BinTree Bool := ofFnTree (fun _ ↦ true) p 0
  let f : BinTree Bool → BinTree Bool :=
    fun mask ↦ andThresholdTree (2 ^ (s + 1)) mask
      (revDpIterTree p (wbTree p δ) m (mapBoolToNatTree mask))
  rcases peelFixBool_exists_iterate f k initMask with ⟨r, _, hreq⟩
  rw [hreq, dpPeelStep_iterate_eq_ofFnTree ℓ δ m (s + 1) hℓ1 hm r] at hemp
  have hiter_empty : (abstractSuffixPeel ℓ δ m (s + 1) hm)^[r] Finset.univ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    have hex : anyTree (ofFnTree (fun σ ↦
        decide (natToBits p σ ∈ (abstractSuffixPeel ℓ δ m (s + 1) hm)^[r] Finset.univ)) p 0) =
        true := by
      rw [anyTree_ofFnTree]
      exact ⟨bitsToNat u, bitsToNat_lt u, by simp [natToBits_bitsToNat, hu]⟩
    rw [hemp] at hex
    exact Bool.false_ne_true hex
  have hcore_empty : abstractSuffixCore ℓ δ m (s + 1) hm = ∅ := by
    by_cases hr : r ≤ 2 ^ p
    · obtain ⟨d, hd⟩ : ∃ d, 2 ^ p = r + d := ⟨2 ^ p - r, by omega⟩
      rw [abstractSuffixCore_def, hd]
      have hemp_add : ∀ t : ℕ,
          (abstractSuffixPeel ℓ δ m (s + 1) hm)^[r + t] Finset.univ = ∅ := by
        intro t
        induction t with
        | zero => exact hiter_empty
        | succ t iht =>
            rw [← add_assoc, Function.iterate_succ_apply', iht, abstractSuffixPeel_def]
            simp
      exact hemp_add d
    · obtain ⟨d, hd⟩ : ∃ d, r = 2 ^ p + d := ⟨r - 2 ^ p, by omega⟩
      have h2 : (abstractSuffixPeel ℓ δ m (s + 1) hm)^[2 ^ p + 1] Finset.univ =
          (abstractSuffixPeel ℓ δ m (s + 1) hm)^[2 ^ p] Finset.univ := by
        rw [Function.iterate_succ_apply', ← abstractSuffixCore_def]
        exact abstractSuffixPeel_abstractSuffixCore_eq ℓ δ m (s + 1) hm
      have heq := iterate_add_eq_of_succ_eq (abstractSuffixPeel ℓ δ m (s + 1) hm) h2 d
      rw [← hd, hiter_empty] at heq
      rw [abstractSuffixCore_def]
      exact heq.symm
  rw [algorithm1OutDegExp_def]
  refine Finset.sup_le fun t _ ↦ ?_
  split_ifs with hne
  · by_contra hgt
    have hst : s + 1 ≤ t := by omega
    have hsub : outCore ℓ δ m t ⊆ outCore ℓ δ m (s + 1) := by
      refine subset_outCore_of_minOutDegree_ge ℓ δ m (s + 1) (outCore ℓ δ m t) fun u hu ↦ ?_
      exact le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hst)
        (outCore_minOutDegree_ge ℓ δ m t u hu)
    have hne_s1 : (outCore ℓ δ m (s + 1)).Nonempty := hne.mono hsub
    have habs : (abstractSuffixCore ℓ δ m (s + 1) hm).Nonempty :=
      (outCore_nonempty_iff_abstractSuffixCore_nonempty ℓ δ m (s + 1) hℓ1 hm).mp hne_s1
    rw [hcore_empty] at habs
    exact Finset.not_nonempty_empty habs
  · exact Nat.zero_le s

/-- Direct `peelFixBool` upper-bound theorem without `forceWbTree` wrapper. -/
theorem algorithm1OutDegExp_le_of_peelFixBool_empty {ℓ δ m s : ℕ} (hℓ1 : 1 ≤ ℓ) (hm : ℓ - 1 ≤ m)
    (k : ℕ)
    (hemp : !(anyTree (peelFixBool k
      (fun mask ↦ andThresholdTree (2 ^ (s + 1)) mask
        (revDpIterTree (ℓ - 1) (wbTree (ℓ - 1) δ) m (mapBoolToNatTree mask)))
      (ofFnTree (fun _ ↦ true) (ℓ - 1) 0))) = true) :
    algorithm1OutDegExp ℓ δ m ≤ s := by
  apply algorithm1OutDegExp_le_of_peel_empty hℓ1 hm k
  simpa [checkPeelEmpty, forceWbTree_eq] using hemp

end SuffixTreeDP

end Papers.arxiv_2201_12238
