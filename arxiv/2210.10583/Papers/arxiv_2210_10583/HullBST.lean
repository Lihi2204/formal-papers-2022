module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iiro Kumpulainen, Nikolaj Tatti, "Dense
   subgraphs induced by edge labels", arXiv:2210.10583, https://arxiv.org/abs/2210.10583.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10583.ConvexHull
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Join-Based Balanced Hull BST and Logarithmic Binary Search (`arXiv:2210.10583`)

This module implements the concatenable, height-balanced AVL search tree (`HullBST`) used as the
hull-chain representation inside the Overmars–van Leeuwen (1981) dynamic convex hull structure for
`GreedyOr` (`main.tex:514-573`).

## Main definitions

* `HullPoint`: a rational planar point `(x, y)` tagged with a label identifier `tag : ι`.
* `HullBST`: an AVL-balanced BST ordered strictly by `x`, caching `height`, `minElem`, and
  `maxElem` at every internal node so predecessor/successor access during descent is `O(1)`.
* `HullBST.join`, `HullBST.splitMin`, `HullBST.concat`, `HullBST.splitLe`, `HullBST.splitLt`:
  join-based concatenable-queue primitives with explicit node-visit counters.
* `HullBST.binarySearchHull`: `O(log |H|)` binary search for the optimal point maximizing
  `(m + p.x) / (n + p.y)` over a lower-right hull chain using `invSlope` and `hullBias`
  (`main.tex:560`).

## Main results

* `HullBST.Valid.height_le_two_mul_log`: every valid `HullBST` has height
  `≤ 2 * Nat.log 2 (size + 1)`.
* `HullBST.join_spec`, `HullBST.concat_spec`, `HullBST.splitLe_spec`, `HullBST.splitLt_spec`:
  full functional correctness, AVL validity preservation, and `O(height)` visit bounds.
* `HullBST.binarySearchHull_spec`: proves that `binarySearchHull` returns a globally optimal point
  on the hull chain in `≤ t.height ≤ 2 * Nat.log 2 (t.size + 1)` visits.
-/

public section

namespace Papers.arxiv_2210_10583

/-! ### Tagged Hull Points -/

/-- A rational planar point `(x, y)` tagged with an identifier `tag : ι`. -/
@[ext]
structure HullPoint (ι : Type*) where
  /-- Horizontal coordinate (`m_ℓ`). -/
  x : ℚ
  /-- Vertical coordinate (`n_ℓ`). -/
  y : ℚ
  /-- Associated label identifier. -/
  tag : ι
  deriving DecidableEq

/-- Real planar coordinates `(x, y) : ℝ × ℝ` of a `HullPoint`. -/
@[expose] def HullPoint.toProd {ι : Type*} (p : HullPoint ι) : ℝ × ℝ :=
  ((p.x : ℝ), (p.y : ℝ))

/-- First coordinate projection of `HullPoint.toProd`. -/
@[simp] theorem HullPoint.toProd_fst {ι : Type*} (p : HullPoint ι) : p.toProd.1 = (p.x : ℝ) := rfl

/-- Second coordinate projection of `HullPoint.toProd`. -/
@[simp] theorem HullPoint.toProd_snd {ι : Type*} (p : HullPoint ι) : p.toProd.2 = (p.y : ℝ) := rfl

/-- Rational inverse slope `s(p, q) = (q.x - p.x) / (q.y - p.y)`. -/
@[expose] def invSlopeQ {ι : Type*} (p q : HullPoint ι) : ℚ :=
  (q.x - p.x) / (q.y - p.y)

/-- Rational bias term `b(p, q) = (q.x * p.y - p.x * q.y) / (q.y - p.y)`. -/
@[expose] def hullBiasQ {ι : Type*} (p q : HullPoint ι) : ℚ :=
  (q.x * p.y - p.x * q.y) / (q.y - p.y)

/-- Casting `invSlopeQ` to `ℝ` equals `invSlope` on `toProd`. -/
theorem invSlopeQ_cast {ι : Type*} (p q : HullPoint ι) :
    (invSlopeQ p q : ℝ) = invSlope p.toProd q.toProd := by
  simp [invSlopeQ, invSlope_eq_div]

/-- Casting `hullBiasQ` to `ℝ` equals `hullBias` on `toProd`. -/
theorem hullBiasQ_cast {ι : Type*} (p q : HullPoint ι) :
    (hullBiasQ p q : ℝ) = hullBias p.toProd q.toProd := by
  simp [hullBiasQ, hullBias_eq_div]

/-! ### Height-Balanced Hull BST with Cached Min/Max Endpoints -/

/-- An AVL-balanced BST of `HullPoint ι` ordered strictly by `x`, caching `height`, `minP`, and
`maxP` at every internal node. -/
inductive HullBST (ι : Type*) where
  /-- Empty tree. -/
  | nil : HullBST ι
  /-- Internal node storing point `p`, cached height `h`, subtree min `minP`, subtree max `maxP`,
  and left/right subtrees `l` and `r`. -/
  | node (p : HullPoint ι) (h : ℕ) (minP maxP : HullPoint ι)
      (l r : HullBST ι) : HullBST ι

namespace HullBST

variable {ι : Type*}

/-- Cached height of a `HullBST`. -/
@[expose] def height : HullBST ι → ℕ
  | .nil => 0
  | .node _ h _ _ _ _ => h

/-- Number of nodes stored in a `HullBST`. -/
@[expose] def size : HullBST ι → ℕ
  | .nil => 0
  | .node _ _ _ _ l r => 1 + l.size + r.size

/-- In-order traversal of a `HullBST`. -/
@[expose] def toList : HullBST ι → List (HullPoint ι)
  | .nil => []
  | .node p _ _ _ l r => l.toList ++ [p] ++ r.toList

/-- Cached minimum-`x` element of a `HullBST` in `O(1)`. -/
@[expose] def minElem? : HullBST ι → Option (HullPoint ι)
  | .nil => none
  | .node _ _ minP _ _ _ => some minP

/-- Cached maximum-`x` element of a `HullBST` in `O(1)`. -/
@[expose] def maxElem? : HullBST ι → Option (HullPoint ι)
  | .nil => none
  | .node _ _ _ maxP _ _ => some maxP

/-- Construct a `HullBST` node computing cached height and min/max endpoints in `O(1)`. -/
@[expose] def mkNode (p : HullPoint ι) (l r : HullBST ι) : HullBST ι :=
  .node p (1 + max l.height r.height) (l.minElem?.getD p) (r.maxElem?.getD p) l r

/-- Singleton `HullBST` containing a single point `p`. -/
@[expose] def singleton (p : HullPoint ι) : HullBST ι :=
  mkNode p .nil .nil

@[simp] theorem height_nil : (nil : HullBST ι).height = 0 := rfl
@[simp] theorem height_node (p : HullPoint ι) (h : ℕ) (mi ma : HullPoint ι) (l r : HullBST ι) :
    (node p h mi ma l r).height = h := rfl
@[simp] theorem height_mkNode (p : HullPoint ι) (l r : HullBST ι) :
    (mkNode p l r).height = 1 + max l.height r.height := rfl
@[simp] theorem size_nil : (nil : HullBST ι).size = 0 := rfl
@[simp] theorem size_node (p : HullPoint ι) (h : ℕ) (mi ma : HullPoint ι) (l r : HullBST ι) :
    (node p h mi ma l r).size = 1 + l.size + r.size := rfl
@[simp] theorem toList_nil : (nil : HullBST ι).toList = [] := rfl
@[simp] theorem toList_node (p : HullPoint ι) (h : ℕ) (mi ma : HullPoint ι) (l r : HullBST ι) :
    (node p h mi ma l r).toList = l.toList ++ [p] ++ r.toList := rfl
@[simp] theorem toList_mkNode (p : HullPoint ι) (l r : HullBST ι) :
    (mkNode p l r).toList = l.toList ++ [p] ++ r.toList := rfl
/-- Height of a singleton `HullBST` is `1`. -/
@[simp] theorem height_singleton (p : HullPoint ι) : (singleton p).height = 1 := rfl
@[simp] theorem toList_singleton (p : HullPoint ι) :
    (singleton p).toList = [p] := rfl
@[simp] theorem minElem?_mkNode (p : HullPoint ι) (l r : HullBST ι) :
    (mkNode p l r).minElem? = some (l.minElem?.getD p) := rfl
@[simp] theorem maxElem?_mkNode (p : HullPoint ι) (l r : HullBST ι) :
    (mkNode p l r).maxElem? = some (r.maxElem?.getD p) := rfl

/-- Length of `toList` equals `size`. -/
@[simp]
theorem length_toList (t : HullBST ι) : t.toList.length = t.size := by
  induction t with
  | nil => rfl
  | node p h mi ma l r ihl ihr =>
    simp only [toList_node, size_node, List.length_append, List.length_singleton, ihl, ihr]
    omega

/-- `t = nil` iff `t.toList = []`. -/
theorem toList_eq_nil_iff {t : HullBST ι} : t.toList = [] ↔ t = .nil := by
  cases t <;> simp

/-- Every node's cached height equals `1 + max l.height r.height`. -/
@[expose] def HeightConsistent : HullBST ι → Prop
  | .nil => True
  | .node _ h _ _ l r => h = 1 + max l.height r.height ∧ HeightConsistent l ∧ HeightConsistent r

/-- Every node's left and right subtree heights differ by at most `1`. -/
@[expose] def Balanced : HullBST ι → Prop
  | .nil => True
  | .node _ _ _ _ l r =>
      l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1 ∧ Balanced l ∧ Balanced r

/-- Every node's cached `minP` and `maxP` agree with its subtree endpoints. -/
@[expose] def BoundsConsistent : HullBST ι → Prop
  | .nil => True
  | .node p _ mi ma l r =>
      mi = l.minElem?.getD p ∧ ma = r.maxElem?.getD p ∧
      BoundsConsistent l ∧ BoundsConsistent r

/-- Strict BST ordering by `x`-coordinate. -/
@[expose] def OrderedX : HullBST ι → Prop
  | .nil => True
  | .node p _ _ _ l r =>
      OrderedX l ∧ OrderedX r ∧
      (∀ a ∈ l.toList, a.x < p.x) ∧ (∀ b ∈ r.toList, p.x < b.x)

/-- Full structural invariant of a `HullBST`. -/
@[expose] def Valid (t : HullBST ι) : Prop :=
  HeightConsistent t ∧ Balanced t ∧ BoundsConsistent t ∧ OrderedX t

/-- A valid `HullBST` whose in-order traversal forms a strictly-convex lower-right hull chain. -/
@[expose] def IsHullTree (t : HullBST ι) : Prop :=
  Valid t ∧ IsLowerRightChain (t.toList.map HullPoint.toProd)

/-- The empty tree is valid. -/
theorem valid_nil : Valid (.nil : HullBST ι) := ⟨trivial, trivial, trivial, trivial⟩

/-- Any singleton tree is valid. -/
theorem valid_singleton (p : HullPoint ι) : Valid (singleton p) := by
  refine ⟨⟨rfl, trivial, trivial⟩, ⟨by omega, by omega, trivial, trivial⟩,
    ⟨rfl, rfl, trivial, trivial⟩, ⟨trivial, trivial, fun _ h ↦ ?_, fun _ h ↦ ?_⟩⟩ <;> cases h

/-- Any singleton tree is a valid hull tree. -/
theorem isHullTree_singleton (p : HullPoint ι) : IsHullTree (singleton p) :=
  ⟨valid_singleton p, ⟨List.pairwise_singleton _ _, fun _ hi ↦ by simp at hi⟩⟩

/-- Cached `minElem?` equals `toList.head?` on bounds-consistent trees. -/
theorem BoundsConsistent.minElem?_eq_head? {t : HullBST ι} (hb : BoundsConsistent t) :
    t.minElem? = t.toList.head? := by
  induction t with
  | nil => rfl
  | node p h mi ma l r ihl _ =>
    obtain ⟨rfl, _, hbl, _⟩ := hb
    specialize ihl hbl
    change some (l.minElem?.getD p) = (l.toList ++ [p] ++ r.toList).head?
    rw [ihl]
    cases hl : l.toList with
    | nil => simp
    | cons a as => simp

/-- Cached `maxElem?` equals `toList.getLast?` on bounds-consistent trees. -/
theorem BoundsConsistent.maxElem?_eq_getLast? {t : HullBST ι} (hb : BoundsConsistent t) :
    t.maxElem? = t.toList.getLast? := by
  induction t with
  | nil => rfl
  | node p h mi ma l r _ ihr =>
    obtain ⟨_, rfl, _, hbr⟩ := hb
    specialize ihr hbr
    change some (r.maxElem?.getD p) = (l.toList ++ [p] ++ r.toList).getLast?
    rw [ihr]
    cases hr : r.toList with
    | nil => simp
    | cons b bs =>
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b bs)]
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)]
      rfl

/-- `OrderedX` implies `toList` has strictly increasing `x`-coordinates. -/
theorem OrderedX.pairwise_lt {t : HullBST ι} (ho : OrderedX t) :
    t.toList.Pairwise (fun a b ↦ a.x < b.x) := by
  induction t with
  | nil => exact List.Pairwise.nil
  | node p _ _ _ l r ihl ihr =>
    obtain ⟨hol, hor, hlp, hpr⟩ := ho
    simp only [toList_node]
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨ihl hol, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩, ihr hor, fun a ha b hb ↦ ?_⟩
    · simp only [List.mem_singleton] at hb; subst hb; exact hlp a ha
    · rcases List.mem_append.mp ha with hal | hap
      · exact lt_trans (hlp a hal) (hpr b hb)
      · simp only [List.mem_singleton] at hap; subst hap; exact hpr b hb

/-- Height is `0` iff the tree is `nil` (for height-consistent trees). -/
theorem HeightConsistent.height_eq_zero_iff {t : HullBST ι} (hc : HeightConsistent t) :
    t.height = 0 ↔ t = .nil := by
  cases t with
  | nil => simp
  | node p h mi ma l r =>
    obtain ⟨rfl, _, _⟩ := hc
    simp

/-! ### Fibonacci Height Bound (`height ≤ 2 * log₂(size + 1)`) -/

private theorem fib_step {n m : ℕ} (hnm : n ≤ m + 1) (hmn : m ≤ n + 1) :
    Nat.fib (1 + max n m + 2) ≤ Nat.fib (n + 2) + Nat.fib (m + 2) := by
  wlog hle : m ≤ n generalizing n m
  · simpa only [max_comm, add_comm (Nat.fib (n + 2))] using this hmn hnm (by omega)
  rw [max_eq_left hle, Nat.add_comm 1 n]
  exact Nat.fib_add_two.trans_le ((Nat.add_le_add_right (Nat.fib_mono (by omega)) _).trans_eq
    (Nat.add_comm _ _))

private theorem fib_height_le_size_add_one {t : HullBST ι}
    (hc : HeightConsistent t) (hb : Balanced t) :
    Nat.fib (t.height + 2) ≤ t.size + 1 := by
  induction t with
  | nil => simp
  | node p h mi ma l r ihl ihr =>
    obtain ⟨rfl, hcl, hcr⟩ := hc
    obtain ⟨hlr, hrl, hbl, hbr⟩ := hb
    have h1 := fib_step hlr hrl
    have h2 := Nat.add_le_add (ihl hcl hbl) (ihr hcr hbr)
    simp only [size_node, height_node]
    omega

private theorem two_pow_half_succ_le_fib : ∀ h : ℕ, 2 ^ ((h + 1) / 2) ≤ Nat.fib (h + 2)
  | 0 => by decide
  | 1 => by decide
  | h + 2 => by
    have ih := two_pow_half_succ_le_fib h
    have hmono : Nat.fib (h + 2) ≤ Nat.fib (h + 2 + 1) := Nat.fib_le_fib_succ
    rw [Nat.add_right_comm h 2 1, Nat.add_div_right _ zero_lt_two, pow_succ, Nat.fib_add_two]
    omega

/-- Logarithmic height bound: every valid `HullBST` has height at most
`2 * Nat.log 2 (t.size + 1)`. -/
theorem Valid.height_le_two_mul_log {t : HullBST ι} (ht : Valid t) :
    t.height ≤ 2 * Nat.log 2 (t.size + 1) := by
  have hlog : (t.height + 1) / 2 ≤ Nat.log 2 (t.size + 1) :=
    Nat.le_log_of_pow_le (by decide) <|
      (two_pow_half_succ_le_fib t.height).trans (fib_height_le_size_add_one ht.1 ht.2.1)
  omega

/-! ### Rotations and AVL Rebalancing -/

/-- Single right rotation. -/
@[expose] def rotateRight (p : HullPoint ι) : HullBST ι → HullBST ι → HullBST ι
  | .node lp _ _ _ ll lr, r => mkNode lp ll (mkNode p lr r)
  | .nil, r => mkNode p .nil r

/-- Single left rotation. -/
@[expose] def rotateLeft (p : HullPoint ι) (l : HullBST ι) : HullBST ι → HullBST ι
  | .node rp _ _ _ rl rr => mkNode rp (mkNode p l rl) rr
  | .nil => mkNode p l .nil

/-- Rebalance a node whose children differ in height by at most `2`. -/
@[expose] def balance (p : HullPoint ι) (l r : HullBST ι) : HullBST ι :=
  if l.height > r.height + 1 then
    match l with
    | .node lp _ _ _ ll lr =>
        if ll.height ≥ lr.height then rotateRight p l r
        else rotateRight p (rotateLeft lp ll lr) r
    | .nil => mkNode p l r
  else if r.height > l.height + 1 then
    match r with
    | .node rp _ _ _ rl rr =>
        if rr.height ≥ rl.height then rotateLeft p l r
        else rotateLeft p l (rotateRight rp rl rr)
    | .nil => mkNode p l r
  else mkNode p l r

private theorem mkNode_hc {p : HullPoint ι} {l r : HullBST ι}
    (hl : HeightConsistent l) (hr : HeightConsistent r) :
    HeightConsistent (mkNode p l r) := ⟨rfl, hl, hr⟩

private theorem mkNode_bc {p : HullPoint ι} {l r : HullBST ι}
    (hl : BoundsConsistent l) (hr : BoundsConsistent r) :
    BoundsConsistent (mkNode p l r) := ⟨rfl, rfl, hl, hr⟩

private theorem toList_rotateRight (p : HullPoint ι) (l r : HullBST ι) :
    (rotateRight p l r).toList = l.toList ++ [p] ++ r.toList := by
  cases l with
  | nil => simp [rotateRight]
  | node lp _ _ _ ll lr => simp [rotateRight, List.append_assoc]

private theorem toList_rotateLeft (p : HullPoint ι) (l r : HullBST ι) :
    (rotateLeft p l r).toList = l.toList ++ [p] ++ r.toList := by
  cases r with
  | nil => simp [rotateLeft]
  | node rp _ _ _ rl rr => simp [rotateLeft, List.append_assoc]

/-- `balance` preserves the exact in-order point list. -/
theorem toList_balance (p : HullPoint ι) (l r : HullBST ι) :
    (balance p l r).toList = l.toList ++ [p] ++ r.toList := by
  unfold balance
  split_ifs with h1 h2
  · cases l with
    | nil => simp
    | node lp _ _ _ ll lr =>
      dsimp only; split_ifs
      · exact toList_rotateRight p _ r
      · simp [toList_rotateRight, toList_rotateLeft, List.append_assoc]
  · cases r with
    | nil => simp
    | node rp _ _ _ rl rr =>
      dsimp only; split_ifs
      · exact toList_rotateLeft p l _
      · simp [toList_rotateLeft, toList_rotateRight, List.append_assoc]
  · simp

private theorem orderedX_rotateRight {p : HullPoint ι} {l r : HullBST ι}
    (hl : OrderedX l) (hr : OrderedX r)
    (hlp : ∀ a ∈ l.toList, a.x < p.x) (hpr : ∀ b ∈ r.toList, p.x < b.x) :
    OrderedX (rotateRight p l r) := by
  cases l with
  | nil => exact ⟨hl, hr, hlp, hpr⟩
  | node lp _ _ _ ll lr =>
    obtain ⟨hll, hlr, hll_lp, hlp_lr⟩ := hl
    have hlp_p : lp.x < p.x := hlp lp (by simp)
    refine ⟨hll, ⟨hlr, hr, fun a ha ↦ hlp a (by simp [ha]), hpr⟩, hll_lp, fun b hb ↦ ?_⟩
    simp only [toList_mkNode, List.mem_append, List.mem_singleton] at hb
    rcases hb with (hb | rfl) | hb
    · exact hlp_lr b hb
    · exact hlp_p
    · exact lt_trans hlp_p (hpr b hb)

private theorem orderedX_rotateLeft {p : HullPoint ι} {l r : HullBST ι}
    (hl : OrderedX l) (hr : OrderedX r)
    (hlp : ∀ a ∈ l.toList, a.x < p.x) (hpr : ∀ b ∈ r.toList, p.x < b.x) :
    OrderedX (rotateLeft p l r) := by
  cases r with
  | nil => exact ⟨hl, hr, hlp, hpr⟩
  | node rp _ _ _ rl rr =>
    obtain ⟨hrl, hrr, hrl_rp, hrp_rr⟩ := hr
    have hp_rp : p.x < rp.x := hpr rp (by simp)
    refine ⟨⟨hl, hrl, hlp, fun b hb ↦ hpr b (by simp [hb])⟩, hrr, fun a ha ↦ ?_, hrp_rr⟩
    simp only [toList_mkNode, List.mem_append, List.mem_singleton] at ha
    rcases ha with (ha | rfl) | ha
    · exact lt_trans (hlp a ha) hp_rp
    · exact hp_rp
    · exact hrl_rp a ha

/-- Full contract of `balance`: preserves `Valid`, `toList`, and satisfies tight height bounds. -/
theorem balance_spec (p : HullPoint ι) {l r : HullBST ι} (hl : Valid l) (hr : Valid r)
    (hlp : ∀ a ∈ l.toList, a.x < p.x) (hpr : ∀ b ∈ r.toList, p.x < b.x)
    (hlr : l.height ≤ r.height + 2) (hrl : r.height ≤ l.height + 2) :
    Valid (balance p l r) ∧
      max l.height r.height ≤ (balance p l r).height ∧
      (balance p l r).height ≤ 1 + max l.height r.height ∧
      (l.height ≤ r.height + 1 → r.height ≤ l.height + 1 →
        (balance p l r).height = 1 + max l.height r.height) := by
  obtain ⟨hcl, hbl, hbcl, hol⟩ := hl
  obtain ⟨hcr, hbr, hbcr, hor⟩ := hr
  unfold balance
  split_ifs with h1 h2
  · -- Left-heavy: `l.height = r.height + 2`.
    cases l with
    | nil => simp at h1
    | node lp lh lmi lma ll lr =>
      obtain ⟨hlh, hcll, hclr⟩ := hcl
      obtain ⟨hll_lr, hlr_ll, hbll, hblr⟩ := hbl
      obtain ⟨_, _, hbcll, hbclr⟩ := hbcl
      simp only [height_node] at h1 hlr hrl
      dsimp only
      split_ifs with hll_ge
      · -- Single right rotation.
        have hhc : HeightConsistent (rotateRight p (.node lp lh lmi lma ll lr) r) :=
          mkNode_hc hcll (mkNode_hc hclr hcr)
        have hbc : BoundsConsistent (rotateRight p (.node lp lh lmi lma ll lr) r) :=
          mkNode_bc hbcll (mkNode_bc hbclr hbcr)
        have ho : OrderedX (rotateRight p (.node lp lh lmi lma ll lr) r) :=
          orderedX_rotateRight hol hor hlp hpr
        have hbal : Balanced (rotateRight p (.node lp lh lmi lma ll lr) r) := by
          simp only [rotateRight, mkNode, Balanced, height_node]
          exact ⟨by omega, by omega, hbll, ⟨by omega, by omega, hblr, hbr⟩⟩
        refine ⟨⟨hhc, hbal, hbc, ho⟩, ?_, ?_, fun h _ ↦ by simp only [height_node] at h; omega⟩
        · simp only [rotateRight, height_mkNode, height_node]; omega
        · simp only [rotateRight, height_mkNode, height_node]; omega
      · -- Double rotation: `rotateLeft` on `l`, then `rotateRight`.
        cases lr with
        | nil => simp at hll_ge
        | node lrp lrh lrmi lrma lrl lrr =>
          obtain ⟨hlrh, hclrl, hclrr⟩ := hclr
          obtain ⟨hlrl_lrr, hlrr_lrl, hblrl, hblrr⟩ := hblr
          obtain ⟨_, _, hbclrl, hbclrr⟩ := hbclr
          simp only [height_node] at hlh hll_lr hlr_ll hll_ge
          have hhc : HeightConsistent
              (rotateRight p (rotateLeft lp ll (.node lrp lrh lrmi lrma lrl lrr)) r) :=
            mkNode_hc (mkNode_hc hcll hclrl) (mkNode_hc hclrr hcr)
          have hbc : BoundsConsistent
              (rotateRight p (rotateLeft lp ll (.node lrp lrh lrmi lrma lrl lrr)) r) :=
            mkNode_bc (mkNode_bc hbcll hbclrl) (mkNode_bc hbclrr hbcr)
          have ho : OrderedX
              (rotateRight p (rotateLeft lp ll (.node lrp lrh lrmi lrma lrl lrr)) r) := by
            have hol' : OrderedX (rotateLeft lp ll (.node lrp lrh lrmi lrma lrl lrr)) :=
              orderedX_rotateLeft hol.1 hol.2.1 hol.2.2.1 hol.2.2.2
            exact orderedX_rotateRight hol' hor
              (fun a ha ↦ hlp a (by rw [toList_rotateLeft] at ha; simpa using ha)) hpr
          have hbal : Balanced
              (rotateRight p (rotateLeft lp ll (.node lrp lrh lrmi lrma lrl lrr)) r) := by
            simp only [rotateLeft, rotateRight, mkNode, Balanced, height_node]
            exact ⟨by omega, by omega, ⟨by omega, by omega, hbll, hblrl⟩,
              ⟨by omega, by omega, hblrr, hbr⟩⟩
          refine ⟨⟨hhc, hbal, hbc, ho⟩, ?_, ?_, fun h _ ↦ by simp only [height_node] at h; omega⟩
          · simp only [rotateLeft, rotateRight, mkNode, height_node]; omega
          · simp only [rotateLeft, rotateRight, mkNode, height_node]; omega
  · -- Right-heavy: `r.height = l.height + 2`.
    cases r with
    | nil => simp at h2
    | node rp rh rmi rma rl rr =>
      obtain ⟨hrh, hcrl, hcrr⟩ := hcr
      obtain ⟨hrl_rr, hrr_rl, hbrl, hbrr⟩ := hbr
      obtain ⟨_, _, hbcrl, hbcrr⟩ := hbcr
      simp only [height_node] at h1 h2 hlr hrl
      dsimp only
      split_ifs with hrr_ge
      · -- Single left rotation.
        have hhc : HeightConsistent (rotateLeft p l (.node rp rh rmi rma rl rr)) :=
          mkNode_hc (mkNode_hc hcl hcrl) hcrr
        have hbc : BoundsConsistent (rotateLeft p l (.node rp rh rmi rma rl rr)) :=
          mkNode_bc (mkNode_bc hbcl hbcrl) hbcrr
        have ho : OrderedX (rotateLeft p l (.node rp rh rmi rma rl rr)) :=
          orderedX_rotateLeft hol hor hlp hpr
        have hbal : Balanced (rotateLeft p l (.node rp rh rmi rma rl rr)) := by
          simp only [rotateLeft, mkNode, Balanced, height_node]
          exact ⟨by omega, by omega, ⟨by omega, by omega, hbl, hbrl⟩, hbrr⟩
        refine ⟨⟨hhc, hbal, hbc, ho⟩, ?_, ?_, fun _ h ↦ by simp only [height_node] at h; omega⟩
        · simp only [rotateLeft, height_mkNode, height_node]; omega
        · simp only [rotateLeft, height_mkNode, height_node]; omega
      · -- Double rotation: `rotateRight` on `r`, then `rotateLeft`.
        cases rl with
        | nil => simp at hrr_ge
        | node rlp rlh rlmi rlma rll rlr =>
          obtain ⟨hrlh, hcrll, hcrlr⟩ := hcrl
          obtain ⟨hrll_rlr, hrlr_rll, hbrll, hbrlr⟩ := hbrl
          obtain ⟨_, _, hbcrll, hbcrlr⟩ := hbcrl
          simp only [height_node] at hrh hrl_rr hrr_rl hrr_ge
          have hhc : HeightConsistent
              (rotateLeft p l (rotateRight rp (.node rlp rlh rlmi rlma rll rlr) rr)) :=
            mkNode_hc (mkNode_hc hcl hcrll) (mkNode_hc hcrlr hcrr)
          have hbc : BoundsConsistent
              (rotateLeft p l (rotateRight rp (.node rlp rlh rlmi rlma rll rlr) rr)) :=
            mkNode_bc (mkNode_bc hbcl hbcrll) (mkNode_bc hbcrlr hbcrr)
          have ho : OrderedX
              (rotateLeft p l (rotateRight rp (.node rlp rlh rlmi rlma rll rlr) rr)) := by
            have hor' : OrderedX (rotateRight rp (.node rlp rlh rlmi rlma rll rlr) rr) :=
              orderedX_rotateRight hor.1 hor.2.1 hor.2.2.1 hor.2.2.2
            exact orderedX_rotateLeft hol hor' hlp
              (fun b hb ↦ hpr b (by rw [toList_rotateRight] at hb; simpa using hb))
          have hbal : Balanced
              (rotateLeft p l (rotateRight rp (.node rlp rlh rlmi rlma rll rlr) rr)) := by
            simp only [rotateLeft, rotateRight, mkNode, Balanced, height_node]
            exact ⟨by omega, by omega, ⟨by omega, by omega, hbl, hbrll⟩,
              ⟨by omega, by omega, hbrlr, hbrr⟩⟩
          refine ⟨⟨hhc, hbal, hbc, ho⟩, ?_, ?_, fun _ h ↦ by simp only [height_node] at h; omega⟩
          · simp only [rotateLeft, rotateRight, mkNode, height_node]; omega
          · simp only [rotateLeft, rotateRight, mkNode, height_node]; omega
  · -- Already balanced (`|l.height - r.height| ≤ 1`).
    refine ⟨⟨mkNode_hc hcl hcr, ⟨by omega, by omega, hbl, hbr⟩, mkNode_bc hbcl hbcr,
      ⟨hol, hor, hlp, hpr⟩⟩, ?_, ?_, fun _ _ ↦ rfl⟩
    · simp only [height_mkNode]; omega
    · simp only [height_mkNode]; omega

/-! ### Join, SplitMin, Concat, SplitLe, and SplitLt -/

/-- Auxiliary right-spine join when `l.height > r.height + 1`. -/
@[expose] def joinRight : HullBST ι → HullPoint ι → HullBST ι → HullBST ι
  | .nil, p, r => mkNode p .nil r
  | .node lp _ _ _ ll lr, p, r =>
      if lr.height ≤ r.height + 1 then balance lp ll (mkNode p lr r)
      else balance lp ll (joinRight lr p r)

/-- Node visits of `joinRight`. -/
@[expose] def joinRightVisits : HullBST ι → HullBST ι → ℕ
  | .nil, _ => 1
  | .node _ _ _ _ _ lr, r =>
      if lr.height ≤ r.height + 1 then 1 else 1 + joinRightVisits lr r

/-- Auxiliary left-spine join when `r.height > l.height + 1`. -/
@[expose] def joinLeft (l : HullBST ι) (p : HullPoint ι) : HullBST ι → HullBST ι
  | .nil => mkNode p l .nil
  | .node rp _ _ _ rl rr =>
      if rl.height ≤ l.height + 1 then balance rp (mkNode p l rl) rr
      else balance rp (joinLeft l p rl) rr

/-- Node visits of `joinLeft`. -/
@[expose] def joinLeftVisits (l : HullBST ι) : HullBST ι → ℕ
  | .nil => 1
  | .node _ _ _ _ rl _ =>
      if rl.height ≤ l.height + 1 then 1 else 1 + joinLeftVisits l rl

/-- Join two valid `x`-separated `HullBST`s around a pivot `p` in `O(|l.height - r.height| + 1)`. -/
@[expose] def join (l : HullBST ι) (p : HullPoint ι) (r : HullBST ι) : HullBST ι :=
  if l.height > r.height + 1 then joinRight l p r
  else if r.height > l.height + 1 then joinLeft l p r
  else mkNode p l r

/-- Node visits of `join`. -/
@[expose] def joinVisits (l r : HullBST ι) : ℕ :=
  if l.height > r.height + 1 then joinRightVisits l r
  else if r.height > l.height + 1 then joinLeftVisits l r
  else 1

private theorem joinRight_spec {l r : HullBST ι} (p : HullPoint ι)
    (hl : Valid l) (hr : Valid r)
    (hlp : ∀ a ∈ l.toList, a.x < p.x) (hpr : ∀ b ∈ r.toList, p.x < b.x)
    (hgt : r.height + 1 < l.height) :
    Valid (joinRight l p r) ∧
      (joinRight l p r).toList = l.toList ++ [p] ++ r.toList ∧
      l.height ≤ (joinRight l p r).height ∧
      (joinRight l p r).height ≤ l.height + 1 ∧
      joinRightVisits l r ≤ l.height - r.height := by
  induction l with
  | nil => simp at hgt
  | node lp lh lmi lma ll lr _ ihlr =>
    obtain ⟨⟨rfl, hcll, hclr⟩, ⟨hll_lr, hlr_ll, hbll, hblr⟩,
      ⟨_, _, hbcll, hbclr⟩, ⟨holl, holr, hll_lp, hlp_lr⟩⟩ := hl
    have hllV : Valid ll := ⟨hcll, hbll, hbcll, holl⟩
    have hlrV : Valid lr := ⟨hclr, hblr, hbclr, holr⟩
    have hlp_p : lp.x < p.x := hlp lp (by simp)
    have hlr_p : ∀ a ∈ lr.toList, a.x < p.x := fun a ha ↦ hlp a (by simp [ha])
    simp only [height_node] at hgt
    simp only [joinRight, joinRightVisits, height_node]
    split_ifs with hle
    · have hlr_ge : r.height ≤ lr.height := by omega
      have hmkV : Valid (mkNode p lr r) :=
        ⟨mkNode_hc hclr hr.1, ⟨by omega, by omega, hblr, hr.2.1⟩,
          mkNode_bc hbclr hr.2.2.1, ⟨holr, hr.2.2.2, hlr_p, hpr⟩⟩
      have hlp_mk : ∀ b ∈ (mkNode p lr r).toList, lp.x < b.x := by
        intro b hb
        simp only [toList_mkNode, List.mem_append, List.mem_singleton] at hb
        rcases hb with (hb | rfl) | hb
        · exact hlp_lr b hb
        · exact hlp_p
        · exact lt_trans hlp_p (hpr b hb)
      have hmk_h : (mkNode p lr r).height = 1 + lr.height := by simp only [height_mkNode]; omega
      obtain ⟨hbV, hbLo, hbHi, hbEq⟩ := balance_spec lp hllV hmkV hll_lp hlp_mk
        (by omega) (by omega)
      have hlo : 1 + max ll.height lr.height ≤ (balance lp ll (mkNode p lr r)).height := by
        by_cases hcmp : ll.height ≤ lr.height
        · omega
        · have heq := hbEq (by omega) (by omega)
          omega
      refine ⟨hbV, ?_, hlo, by omega, by omega⟩
      simp [toList_balance, List.append_assoc]
    · push Not at hle
      obtain ⟨hrecV, hrecL, hrecLo, hrecHi, hrecVis⟩ := ihlr hlrV hlr_p hle
      have hlp_rec : ∀ b ∈ (joinRight lr p r).toList, lp.x < b.x := by
        intro b hb
        rw [hrecL] at hb
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with (hb | rfl) | hb
        · exact hlp_lr b hb
        · exact hlp_p
        · exact lt_trans hlp_p (hpr b hb)
      obtain ⟨hbV, hbLo, hbHi, hbEq⟩ := balance_spec lp hllV hrecV hll_lp hlp_rec
        (by omega) (by omega)
      have hlo : 1 + max ll.height lr.height ≤ (balance lp ll (joinRight lr p r)).height := by
        by_cases hcase : (joinRight lr p r).height = lr.height
        · have heq := hbEq (by omega) (by omega); omega
        · by_cases hcmp : ll.height ≤ lr.height
          · omega
          · have heq := hbEq (by omega) (by omega); omega
      refine ⟨hbV, ?_, hlo, by omega, by omega⟩
      simp [toList_balance, hrecL, List.append_assoc]

private theorem joinLeft_spec {l r : HullBST ι} (p : HullPoint ι)
    (hl : Valid l) (hr : Valid r)
    (hlp : ∀ a ∈ l.toList, a.x < p.x) (hpr : ∀ b ∈ r.toList, p.x < b.x)
    (hgt : l.height + 1 < r.height) :
    Valid (joinLeft l p r) ∧
      (joinLeft l p r).toList = l.toList ++ [p] ++ r.toList ∧
      r.height ≤ (joinLeft l p r).height ∧
      (joinLeft l p r).height ≤ r.height + 1 ∧
      joinLeftVisits l r ≤ r.height - l.height := by
  induction r with
  | nil => simp at hgt
  | node rp rh rmi rma rl rr ihrl _ =>
    obtain ⟨⟨rfl, hcrl, hcrr⟩, ⟨hrl_rr, hrr_rl, hbrl, hbrr⟩,
      ⟨_, _, hbcrl, hbcrr⟩, ⟨horl, horr, hrl_rp, hrp_rr⟩⟩ := hr
    have hrlV : Valid rl := ⟨hcrl, hbrl, hbcrl, horl⟩
    have hrrV : Valid rr := ⟨hcrr, hbrr, hbcrr, horr⟩
    have hp_rp : p.x < rp.x := hpr rp (by simp)
    have hp_rl : ∀ b ∈ rl.toList, p.x < b.x := fun b hb ↦ hpr b (by simp [hb])
    simp only [height_node] at hgt
    simp only [joinLeft, joinLeftVisits, height_node]
    split_ifs with hle
    · have hrl_ge : l.height ≤ rl.height := by omega
      have hmkV : Valid (mkNode p l rl) :=
        ⟨mkNode_hc hl.1 hcrl, ⟨by omega, by omega, hl.2.1, hbrl⟩,
          mkNode_bc hl.2.2.1 hbcrl, ⟨hl.2.2.2, horl, hlp, hp_rl⟩⟩
      have hmk_rp : ∀ a ∈ (mkNode p l rl).toList, a.x < rp.x := by
        intro a ha
        simp only [toList_mkNode, List.mem_append, List.mem_singleton] at ha
        rcases ha with (ha | rfl) | ha
        · exact lt_trans (hlp a ha) hp_rp
        · exact hp_rp
        · exact hrl_rp a ha
      have hmk_h : (mkNode p l rl).height = 1 + rl.height := by simp only [height_mkNode]; omega
      obtain ⟨hbV, hbLo, hbHi, hbEq⟩ := balance_spec rp hmkV hrrV hmk_rp hrp_rr
        (by omega) (by omega)
      have hlo : 1 + max rl.height rr.height ≤ (balance rp (mkNode p l rl) rr).height := by
        by_cases hcmp : rr.height ≤ rl.height
        · omega
        · have heq := hbEq (by omega) (by omega); omega
      refine ⟨hbV, ?_, hlo, by omega, by omega⟩
      simp [toList_balance, List.append_assoc]
    · push Not at hle
      obtain ⟨hrecV, hrecL, hrecLo, hrecHi, hrecVis⟩ := ihrl hrlV hp_rl hle
      have hrec_rp : ∀ a ∈ (joinLeft l p rl).toList, a.x < rp.x := by
        intro a ha
        rw [hrecL] at ha
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with (ha | rfl) | ha
        · exact lt_trans (hlp a ha) hp_rp
        · exact hp_rp
        · exact hrl_rp a ha
      obtain ⟨hbV, hbLo, hbHi, hbEq⟩ := balance_spec rp hrecV hrrV hrec_rp hrp_rr
        (by omega) (by omega)
      have hlo : 1 + max rl.height rr.height ≤ (balance rp (joinLeft l p rl) rr).height := by
        by_cases hcase : (joinLeft l p rl).height = rl.height
        · have heq := hbEq (by omega) (by omega); omega
        · by_cases hcmp : rr.height ≤ rl.height
          · omega
          · have heq := hbEq (by omega) (by omega); omega
      refine ⟨hbV, ?_, hlo, by omega, by omega⟩
      simp [toList_balance, hrecL, List.append_assoc]

/-- Full contract of `join`: preserves `Valid`, concatenates `l ++ [p] ++ r`, keeps height in
`[max l.height r.height, max l.height r.height + 1]`, and runs in
`≤ max (l.height - r.height) (r.height - l.height) + 1` visits. -/
theorem join_spec {l r : HullBST ι} (p : HullPoint ι) (hl : Valid l) (hr : Valid r)
    (hlp : ∀ a ∈ l.toList, a.x < p.x) (hpr : ∀ b ∈ r.toList, p.x < b.x) :
    Valid (join l p r) ∧
      (join l p r).toList = l.toList ++ [p] ++ r.toList ∧
      max l.height r.height ≤ (join l p r).height ∧
      (join l p r).height ≤ max l.height r.height + 1 ∧
      joinVisits l r ≤ max (l.height - r.height) (r.height - l.height) + 1 := by
  unfold join joinVisits
  split_ifs with h1 h2
  · obtain ⟨hV, hL, hLo, hHi, hVis⟩ := joinRight_spec p hl hr hlp hpr h1
    exact ⟨hV, hL, by omega, by omega, by omega⟩
  · obtain ⟨hV, hL, hLo, hHi, hVis⟩ := joinLeft_spec p hl hr hlp hpr h2
    exact ⟨hV, hL, by omega, by omega, by omega⟩
  · refine ⟨⟨mkNode_hc hl.1 hr.1, ⟨by omega, by omega, hl.2.1, hr.2.1⟩,
      mkNode_bc hl.2.2.1 hr.2.2.1, ⟨hl.2.2.2, hr.2.2.2, hlp, hpr⟩⟩,
      rfl, by simp, by simp; omega, by omega⟩

/-- Extract the leftmost (minimum-`x`) point from a nonempty node. -/
@[expose] def splitMin (p : HullPoint ι) : HullBST ι → HullBST ι → HullPoint ι × HullBST ι
  | .nil, r => (p, r)
  | .node lp _ _ _ ll lr, r =>
      let res := splitMin lp ll lr
      (res.1, balance p res.2 r)

/-- Node visits of `splitMin`. -/
@[expose] def splitMinVisits : HullBST ι → ℕ
  | .nil => 1
  | .node _ _ _ _ ll _ => 1 + splitMinVisits ll

/-- Full contract of `splitMin`. -/
theorem splitMin_spec {p : HullPoint ι} {h : ℕ} {mi ma : HullPoint ι} {l r : HullBST ι}
    (hv : Valid (.node p h mi ma l r)) :
    let res := splitMin p l r
    Valid res.2 ∧
      res.1 :: res.2.toList = (HullBST.node p h mi ma l r).toList ∧
      (∀ b ∈ res.2.toList, res.1.x < b.x) ∧
      res.2.height ≤ h ∧ h ≤ res.2.height + 1 ∧
      splitMinVisits l ≤ h := by
  induction l generalizing p h mi ma r with
  | nil =>
    obtain ⟨⟨rfl, _, hcr⟩, ⟨hlr, hrl, _, hbr⟩, ⟨_, _, _, hbcr⟩, ⟨_, hor, _, hpr⟩⟩ := hv
    dsimp only [splitMin, splitMinVisits, height_nil] at hlr hrl ⊢
    exact ⟨⟨hcr, hbr, hbcr, hor⟩, rfl, hpr, by omega, by omega, by omega⟩
  | node lp lh lmi lma ll lr ih _ =>
    obtain ⟨⟨rfl, hcl, hcr⟩, ⟨hlr, hrl, hbl, hbr⟩, ⟨_, _, hbcl, hbcr⟩,
      ⟨hol, hor, hlp, hpr⟩⟩ := hv
    have hlV : Valid (.node lp lh lmi lma ll lr) := ⟨hcl, hbl, hbcl, hol⟩
    have hrV : Valid r := ⟨hcr, hbr, hbcr, hor⟩
    obtain ⟨hrecV, hrecL, hrecLt, hrecHi, hrecLo, hrecVis⟩ := ih hlV
    simp only [height_node] at hlr hrl
    dsimp only [splitMin, splitMinVisits, height_node]
    have hrec_p : ∀ a ∈ (splitMin lp ll lr).2.toList, a.x < p.x := fun a ha ↦
      hlp a (by rw [← hrecL]; exact List.mem_cons_of_mem _ ha)
    obtain ⟨hbV, hbLo, hbHi, hbEq⟩ := balance_spec p hrecV hrV hrec_p hpr (by omega) (by omega)
    have hList : (splitMin lp ll lr).1 :: (balance p (splitMin lp ll lr).2 r).toList =
        (node lp lh lmi lma ll lr).toList ++ [p] ++ r.toList := by
      rw [toList_balance, ← hrecL]
      simp [List.append_assoc]
    have hlt_all : ∀ b ∈ (balance p (splitMin lp ll lr).2 r).toList,
        (splitMin lp ll lr).1.x < b.x := by
      intro b hb
      rw [toList_balance] at hb
      have hm_p : (splitMin lp ll lr).1.x < p.x :=
        hlp _ (by rw [← hrecL]; exact List.mem_cons_self ..)
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with (hb | rfl) | hb
      · exact hrecLt b hb
      · exact hm_p
      · exact lt_trans hm_p (hpr b hb)
    have hhi : (balance p (splitMin lp ll lr).2 r).height ≤ 1 + max lh r.height := by omega
    have hlo : 1 + max lh r.height ≤ (balance p (splitMin lp ll lr).2 r).height + 1 := by omega
    exact ⟨hbV, hList, hlt_all, hhi, hlo, by omega⟩

/-- Concatenate two valid strictly `x`-separated `HullBST`s in `O(l.height + r.height + 1)`. -/
@[expose] def concat (l r : HullBST ι) : HullBST ι :=
  match r with
  | .nil => l
  | .node rp _ _ _ rl rr =>
      let res := splitMin rp rl rr
      join l res.1 res.2

/-- Node visits of `concat`. -/
@[expose] def concatVisits (l r : HullBST ι) : ℕ :=
  match r with
  | .nil => 1
  | .node rp _ _ _ rl rr =>
      splitMinVisits rl + joinVisits l (splitMin rp rl rr).2

/-- Full contract of `concat`. -/
theorem concat_spec {l r : HullBST ι} (hl : Valid l) (hr : Valid r)
    (hsep : ∀ a ∈ l.toList, ∀ b ∈ r.toList, a.x < b.x) :
    Valid (concat l r) ∧
      (concat l r).toList = l.toList ++ r.toList ∧
      concatVisits l r ≤ l.height + 2 * r.height + 2 := by
  cases r with
  | nil => exact ⟨hl, by simp [concat], by simp [concatVisits]⟩
  | node rp rh rmi rma rl rr =>
    obtain ⟨hsmV, hsmL, hsmLt, hsmHi, hsmLo, hsmVis⟩ := splitMin_spec hr
    have hl_m : ∀ a ∈ l.toList, a.x < (splitMin rp rl rr).1.x := fun a ha ↦
      hsep a ha _ (by rw [← hsmL]; exact List.mem_cons_self ..)
    obtain ⟨hjV, hjL, _, _, hjVis⟩ := join_spec (splitMin rp rl rr).1 hl hsmV hl_m hsmLt
    refine ⟨hjV, ?_, ?_⟩
    · simp only [concat, hjL, List.append_assoc, List.singleton_append, hsmL]
    · simp only [concatVisits, height_node]; omega

/-- Height upper bound for `concat`: `(concat l r).height ≤ max l.height r.height + 1`. -/
theorem concat_height_le {l r : HullBST ι} (hl : Valid l) (hr : Valid r)
    (hsep : ∀ a ∈ l.toList, ∀ b ∈ r.toList, a.x < b.x) :
    (concat l r).height ≤ max l.height r.height + 1 := by
  cases r with
  | nil => simp [concat]
  | node rp rh rmi rma rl rr =>
    obtain ⟨hsmV, hsmL, hsmLt, hsmHi, _, _⟩ := splitMin_spec hr
    have hl_m : ∀ a ∈ l.toList, a.x < (splitMin rp rl rr).1.x := fun a ha ↦
      hsep a ha _ (by rw [← hsmL]; exact List.mem_cons_self ..)
    obtain ⟨_, _, _, hjHi, _⟩ := join_spec (splitMin rp rl rr).1 hl hsmV hl_m hsmLt
    simp only [concat, height_node]
    omega

/-- Split a `HullBST` into points with `x ≤ x₀` and points with `x > x₀`. -/
@[expose] def splitLe (x₀ : ℚ) : HullBST ι → HullBST ι × HullBST ι
  | .nil => (.nil, .nil)
  | .node p _ _ _ l r =>
      if p.x ≤ x₀ then
        let res := splitLe x₀ r
        (join l p res.1, res.2)
      else
        let res := splitLe x₀ l
        (res.1, join res.2 p r)

/-- Node visits of `splitLe`. -/
@[expose] def splitLeVisits (x₀ : ℚ) : HullBST ι → ℕ
  | .nil => 0
  | .node p _ _ _ l r =>
      if p.x ≤ x₀ then
        1 + splitLeVisits x₀ r + joinVisits l (splitLe x₀ r).1
      else
        1 + splitLeVisits x₀ l + joinVisits (splitLe x₀ l).2 r

/-- Telescoping contract of `splitLe`: preserves `Valid`, partitions `toList` cleanly around `x₀`,
does not increase height, and satisfies `splitLeVisits x₀ t ≤ 5 * t.height`. -/
theorem splitLe_spec (x₀ : ℚ) {t : HullBST ι} (ht : Valid t) :
    let res := splitLe x₀ t
    Valid res.1 ∧ Valid res.2 ∧
      res.1.toList ++ res.2.toList = t.toList ∧
      (∀ a ∈ res.1.toList, a.x ≤ x₀) ∧
      (∀ b ∈ res.2.toList, x₀ < b.x) ∧
      res.1.height ≤ t.height ∧
      res.2.height ≤ t.height ∧
      splitLeVisits x₀ t ≤ 3 * t.height + res.1.height + res.2.height := by
  induction t with
  | nil =>
    refine ⟨valid_nil, valid_nil, rfl, fun _ h ↦ ?_, fun _ h ↦ ?_,
      le_rfl, le_rfl, by simp [splitLeVisits]⟩ <;> cases h
  | node p h mi ma l r ihl ihr =>
    obtain ⟨⟨rfl, hcl, hcr⟩, ⟨hlr, hrl, hbl, hbr⟩, ⟨_, _, hbcl, hbcr⟩,
      ⟨hol, hor, hlp, hpr⟩⟩ := ht
    have hlV : Valid l := ⟨hcl, hbl, hbcl, hol⟩
    have hrV : Valid r := ⟨hcr, hbr, hbcr, hor⟩
    simp only [splitLe, splitLeVisits, height_node]
    split_ifs with hle
    · dsimp only
      obtain ⟨hr1V, hr2V, hrL, hr1Le, hr2Gt, hr1H, hr2H, hrVis⟩ := ihr hrV
      have hp_r1 : ∀ b ∈ (splitLe x₀ r).1.toList, p.x < b.x := fun b hb ↦
        hpr b (by rw [← hrL]; exact List.mem_append_left _ hb)
      obtain ⟨hjV, hjL, hjLo, hjHi, hjVis⟩ := join_spec p hlV hr1V hlp hp_r1
      refine ⟨hjV, hr2V, ?_, ?_, hr2Gt, by omega, by omega, ?_⟩
      · simp [hjL, List.append_assoc, hrL]
      · intro a ha
        rw [hjL] at ha
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with (ha | rfl) | ha
        · exact le_trans (le_of_lt (hlp a ha)) hle
        · exact hle
        · exact hr1Le a ha
      · omega
    · dsimp only
      push Not at hle
      obtain ⟨hl1V, hl2V, hlL, hl1Le, hl2Gt, hl1H, hl2H, hlVis⟩ := ihl hlV
      have hl2_p : ∀ a ∈ (splitLe x₀ l).2.toList, a.x < p.x := fun a ha ↦
        hlp a (by rw [← hlL]; exact List.mem_append_right _ ha)
      obtain ⟨hjV, hjL, hjLo, hjHi, hjVis⟩ := join_spec p hl2V hrV hl2_p hpr
      refine ⟨hl1V, hjV, ?_, hl1Le, ?_, by omega, by omega, ?_⟩
      · simp [hjL, ← List.append_assoc, hlL]
      · intro b hb
        rw [hjL] at hb
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with (hb | rfl) | hb
        · exact hl2Gt b hb
        · exact hle
        · exact lt_trans hle (hpr b hb)
      · omega

/-- Corollary: `splitLe` visits at most `5 * t.height` nodes. -/
theorem splitLeVisits_le (x₀ : ℚ) {t : HullBST ι} (ht : Valid t) :
    splitLeVisits x₀ t ≤ 5 * t.height := by
  have h := splitLe_spec x₀ ht
  omega

/-- Split a `HullBST` into points with `x < x₀` and points with `x ≥ x₀`. -/
@[expose] def splitLt (x₀ : ℚ) : HullBST ι → HullBST ι × HullBST ι
  | .nil => (.nil, .nil)
  | .node p _ _ _ l r =>
      if p.x < x₀ then
        let res := splitLt x₀ r
        (join l p res.1, res.2)
      else
        let res := splitLt x₀ l
        (res.1, join res.2 p r)

/-- Node visits of `splitLt`. -/
@[expose] def splitLtVisits (x₀ : ℚ) : HullBST ι → ℕ
  | .nil => 0
  | .node p _ _ _ l r =>
      if p.x < x₀ then
        1 + splitLtVisits x₀ r + joinVisits l (splitLt x₀ r).1
      else
        1 + splitLtVisits x₀ l + joinVisits (splitLt x₀ l).2 r

/-- Telescoping contract of `splitLt`: preserves `Valid`, partitions `toList` around `x₀`,
does not increase height, and satisfies `splitLtVisits x₀ t ≤ 5 * t.height`. -/
theorem splitLt_spec (x₀ : ℚ) {t : HullBST ι} (ht : Valid t) :
    let res := splitLt x₀ t
    Valid res.1 ∧ Valid res.2 ∧
      res.1.toList ++ res.2.toList = t.toList ∧
      (∀ a ∈ res.1.toList, a.x < x₀) ∧
      (∀ b ∈ res.2.toList, x₀ ≤ b.x) ∧
      res.1.height ≤ t.height ∧
      res.2.height ≤ t.height ∧
      splitLtVisits x₀ t ≤ 3 * t.height + res.1.height + res.2.height := by
  induction t with
  | nil =>
    refine ⟨valid_nil, valid_nil, rfl, fun _ h ↦ ?_, fun _ h ↦ ?_,
      le_rfl, le_rfl, by simp [splitLtVisits]⟩ <;> cases h
  | node p h mi ma l r ihl ihr =>
    obtain ⟨⟨rfl, hcl, hcr⟩, ⟨hlr, hrl, hbl, hbr⟩, ⟨_, _, hbcl, hbcr⟩,
      ⟨hol, hor, hlp, hpr⟩⟩ := ht
    have hlV : Valid l := ⟨hcl, hbl, hbcl, hol⟩
    have hrV : Valid r := ⟨hcr, hbr, hbcr, hor⟩
    simp only [splitLt, splitLtVisits, height_node]
    split_ifs with hlt
    · dsimp only
      obtain ⟨hr1V, hr2V, hrL, hr1Lt, hr2Ge, hr1H, hr2H, hrVis⟩ := ihr hrV
      have hp_r1 : ∀ b ∈ (splitLt x₀ r).1.toList, p.x < b.x := fun b hb ↦
        hpr b (by rw [← hrL]; exact List.mem_append_left _ hb)
      obtain ⟨hjV, hjL, hjLo, hjHi, hjVis⟩ := join_spec p hlV hr1V hlp hp_r1
      refine ⟨hjV, hr2V, ?_, ?_, hr2Ge, by omega, by omega, ?_⟩
      · simp [hjL, List.append_assoc, hrL]
      · intro a ha
        rw [hjL] at ha
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with (ha | rfl) | ha
        · exact lt_trans (hlp a ha) hlt
        · exact hlt
        · exact hr1Lt a ha
      · omega
    · dsimp only
      push Not at hlt
      obtain ⟨hl1V, hl2V, hlL, hl1Lt, hl2Ge, hl1H, hl2H, hlVis⟩ := ihl hlV
      have hl2_p : ∀ a ∈ (splitLt x₀ l).2.toList, a.x < p.x := fun a ha ↦
        hlp a (by rw [← hlL]; exact List.mem_append_right _ ha)
      obtain ⟨hjV, hjL, hjLo, hjHi, hjVis⟩ := join_spec p hl2V hrV hl2_p hpr
      refine ⟨hl1V, hjV, ?_, hl1Lt, ?_, by omega, by omega, ?_⟩
      · simp [hjL, ← List.append_assoc, hlL]
      · intro b hb
        rw [hjL] at hb
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with (hb | rfl) | hb
        · exact hl2Ge b hb
        · exact hlt
        · exact le_trans hlt (le_of_lt (hpr b hb))
      · omega

/-- Corollary: `splitLt` visits at most `5 * t.height` nodes. -/
theorem splitLtVisits_le (x₀ : ℚ) {t : HullBST ι} (ht : Valid t) :
    splitLtVisits x₀ t ≤ 5 * t.height := by
  have h := splitLt_spec x₀ ht
  omega

/-! ### `O(log |H|)` Binary Search Over the Lower-Right Convex Hull (`main.tex:560`) -/

/-- Recursive descent of binary search over a `HullBST`, carrying the immediate predecessor and
successor in the ambient hull list (updated in `O(1)` via cached `maxElem?`/`minElem?`). -/
@[expose] def binarySearchAux (m n : ℚ) (pred succ : Option (HullPoint ι)) :
    HullBST ι → Option (HullPoint ι)
  | .nil => none
  | .node p _ _ _ l r =>
      let pPred := l.maxElem?.or pred
      let pSucc := r.minElem?.or succ
      let goLeft := match pPred with
        | some a => decide (n * invSlopeQ a p + hullBiasQ a p < m)
        | none => false
      if goLeft then
        match l with
        | .nil => some p
        | _ => binarySearchAux m n pred (some p) l
      else
        let goRight := match pSucc with
          | some b => decide (m ≤ n * invSlopeQ p b + hullBiasQ p b)
          | none => false
        if goRight then
          match r with
          | .nil => some p
          | _ => binarySearchAux m n (some p) succ r
        else
          some p

/-- Node visits of `binarySearchAux`. -/
@[expose] def binarySearchAuxVisits (m n : ℚ) (pred succ : Option (HullPoint ι)) :
    HullBST ι → ℕ
  | .nil => 0
  | .node p _ _ _ l r =>
      let pPred := l.maxElem?.or pred
      let pSucc := r.minElem?.or succ
      let goLeft := match pPred with
        | some a => decide (n * invSlopeQ a p + hullBiasQ a p < m)
        | none => false
      if goLeft then
        match l with
        | .nil => 1
        | _ => 1 + binarySearchAuxVisits m n pred (some p) l
      else
        let goRight := match pSucc with
          | some b => decide (m ≤ n * invSlopeQ p b + hullBiasQ p b)
          | none => false
        if goRight then
          match r with
          | .nil => 1
          | _ => 1 + binarySearchAuxVisits m n (some p) succ r
        else
          1

/-- Binary search on a `HullBST` for the point maximizing `(m + p.x) / (n + p.y)`
(`main.tex:560`). -/
@[expose] def binarySearchHull (t : HullBST ι) (m n : ℚ) : Option (HullPoint ι) :=
  binarySearchAux m n none none t

/-- Node visits of `binarySearchHull`. -/
@[expose] def binarySearchHullVisits (t : HullBST ι) (m n : ℚ) : ℕ :=
  binarySearchAuxVisits m n none none t

private theorem binarySearchAuxVisits_le_height (m n : ℚ) (pred succ : Option (HullPoint ι))
    {t : HullBST ι} (hc : HeightConsistent t) :
    binarySearchAuxVisits m n pred succ t ≤ t.height := by
  induction t generalizing pred succ with
  | nil => simp [binarySearchAuxVisits]
  | node p h mi ma l r ihl ihr =>
    obtain ⟨rfl, hcl, hcr⟩ := hc
    simp only [binarySearchAuxVisits, height_node]
    split_ifs
    · cases l with
      | nil => dsimp only; omega
      | node _ _ _ _ _ _ =>
        dsimp only
        exact Nat.add_le_add_left ((ihl pred (some p) hcl).trans (le_max_left _ _)) 1
    · cases r with
      | nil => dsimp only; omega
      | node _ _ _ _ _ _ =>
        dsimp only
        exact Nat.add_le_add_left ((ihr (some p) succ hcr).trans (le_max_right _ _)) 1
    · omega

/-- Visit bound for `binarySearchHull`: at most `t.height ≤ 2 * Nat.log 2 (t.size + 1)`. -/
theorem binarySearchHullVisits_le {t : HullBST ι} (ht : Valid t) (m n : ℚ) :
    binarySearchHullVisits t m n ≤ 2 * Nat.log 2 (t.size + 1) :=
  (binarySearchAuxVisits_le_height m n none none ht.1).trans ht.height_le_two_mul_log

/-- Helper: `Option.or` with `toList.getLast?` tracks the exact predecessor in
`pref ++ t.toList`. -/
private lemma pred_of_sublist {ι : Type*} (pref tL : List (HullPoint ι))
    (pred : Option (HullPoint ι)) (hpred : pred = pref.getLast?) :
    tL.getLast?.or pred = (pref ++ tL).getLast? := by
  cases tL with
  | nil => simp [hpred]
  | cons a as =>
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a as),
      List.getLast?_eq_some_getLast (List.cons_ne_nil a as)]
    rfl

/-- Helper: `Option.or` with `toList.head?` tracks the exact successor in `t.toList ++ suff`. -/
private lemma succ_of_sublist {ι : Type*} (tR suff : List (HullPoint ι))
    (succ : Option (HullPoint ι)) (hsucc : succ = suff.head?) :
    tR.head?.or succ = (tR ++ suff).head? := by
  cases tR with
  | nil => simp [hsucc]
  | cons a as => simp

/-- Helper: descending into `binarySearchAux` on a contiguous interval `pref ++ t.toList ++ suff`
of a lower-right hull chain finds an index `k` inside `[pref.length, pref.length + t.size)` that
satisfies both boundary optimality inequalities. -/
private theorem binarySearchAux_index {L : List (HullPoint ι)} {m n : ℚ}
    {t : HullBST ι} (ht : Valid t) (hne : t ≠ .nil)
    (pref suff : List (HullPoint ι))
    (hL : L = pref ++ t.toList ++ suff)
    (pred succ : Option (HullPoint ι))
    (hpred : pred = pref.getLast?)
    (hsucc : succ = suff.head?)
    -- Left boundary invariant: if `pref` is nonempty, the optimal point is NOT strictly before `t`.
    (hboundL : ∀ a, pred = some a → ∀ b, t.toList.head? = some b →
      (m : ℝ) ≤ (n : ℝ) * invSlope a.toProd b.toProd + hullBias a.toProd b.toProd)
    -- Right boundary invariant: if `suff` is nonempty, the optimal point is NOT strictly after `t`.
    (hboundR : ∀ a, t.toList.getLast? = some a → ∀ b, succ = some b →
      (n : ℝ) * invSlope a.toProd b.toProd + hullBias a.toProd b.toProd ≤ (m : ℝ)) :
    ∃ (k : ℕ) (hk : k < L.length),
      binarySearchAux m n pred succ t = some L[k] ∧
      (∀ (hk0 : 0 < k),
        (m : ℝ) ≤ (n : ℝ) * invSlope (L[k - 1]'(by omega)).toProd L[k].toProd +
          hullBias (L[k - 1]'(by omega)).toProd L[k].toProd) ∧
      (∀ (hk1 : k + 1 < L.length),
        (n : ℝ) * invSlope L[k].toProd (L[k + 1]'hk1).toProd +
          hullBias L[k].toProd (L[k + 1]'hk1).toProd ≤ (m : ℝ)) := by
  induction t generalizing pref suff pred succ with
  | nil => exact absurd rfl hne
  | node p h mi ma l r ihl ihr =>
    obtain ⟨⟨_, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩, ⟨_, _, hbcl, hbcr⟩, ⟨hol, hor, _, _⟩⟩ := ht
    have hlV : Valid l := ⟨hcl, hbl, hbcl, hol⟩
    have hrV : Valid r := ⟨hcr, hbr, hbcr, hor⟩
    have hl_max : l.maxElem? = l.toList.getLast? := hbcl.maxElem?_eq_getLast?
    have hr_min : r.minElem? = r.toList.head? := hbcr.minElem?_eq_head?
    have hL_eq : L = (pref ++ l.toList) ++ [p] ++ (r.toList ++ suff) := by
      simp [hL, List.append_assoc]
    have hpPred_eq : l.maxElem?.or pred = (pref ++ l.toList).getLast? := by
      rw [hl_max]; exact pred_of_sublist pref l.toList pred hpred
    have hpSucc_eq : r.minElem?.or succ = (r.toList ++ suff).head? := by
      rw [hr_min]; exact succ_of_sublist r.toList suff succ hsucc
    -- Helper: if `l = nil`, `t.toList.head? = some p`.
    -- Helper: if `r = nil`, `t.toList.getLast? = some p`.
    simp only [binarySearchAux]
    -- Case split on `goLeft`:
    by_cases hgoL : (match l.maxElem?.or pred with
        | some a => decide (n * invSlopeQ a p + hullBiasQ a p < m)
        | none => false) = true
    · simp only [hgoL, ↓reduceIte]
      -- Extract `a` with `l.maxElem?.or pred = some a` and `n * s(a, p) + b(a, p) < m`.
      cases ha : l.maxElem?.or pred with
      | none => rw [ha] at hgoL; cases hgoL
      | some a =>
        rw [ha, decide_eq_true_eq] at hgoL
        have hgoLR : (n : ℝ) * invSlope a.toProd p.toProd +
            hullBias a.toProd p.toProd < (m : ℝ) := by
          have : ((n * invSlopeQ a p + hullBiasQ a p : ℚ) : ℝ) < (m : ℝ) := Rat.cast_lt.mpr hgoL
          simpa [invSlopeQ_cast, hullBiasQ_cast] using this
        -- `l ≠ nil` (`l = nil` forces `a = pred` and `p = t.toList.head?`, vs. `hboundL`).
        cases l with
        | nil =>
          exfalso
          simp only [maxElem?, Option.none_or] at ha
          have hhead : (node p h mi ma .nil r).toList.head? = some p := by simp
          have hle := hboundL a ha p hhead
          linarith
        | node lp lh lmi lma ll lr =>
          have hl_ne : HullBST.node lp lh lmi lma ll lr ≠ .nil := by simp
          have hl_last : (HullBST.node lp lh lmi lma ll lr).toList.getLast? = some a := by
            cases hgl : (HullBST.node lp lh lmi lma ll lr).toList.getLast? with
            | none =>
              exfalso; exact (toList_eq_nil_iff.not.mpr hl_ne) (List.getLast?_eq_none_iff.mp hgl)
            | some a' =>
              rw [hl_max, hgl] at ha
              simp only [Option.some_or, Option.some.injEq] at ha
              exact congrArg some ha
          have hhead_sub : (HullBST.node lp lh lmi lma ll lr).toList.head? =
              (node p h mi ma (HullBST.node lp lh lmi lma ll lr) r).toList.head? := by
            cases hll : (HullBST.node lp lh lmi lma ll lr).toList with
            | nil => exact absurd (toList_eq_nil_iff.mp hll) hl_ne
            | cons x xs => simp [toList_node, hll]
          exact ihl hlV hl_ne pref (p :: (r.toList ++ suff))
            (by simp [hL, List.append_assoc])
            pred (some p) hpred rfl
            (fun a' ha' b hb ↦ hboundL a' ha' b (hhead_sub ▸ hb))
            (fun a' ha' b hb ↦ by
              simp only [Option.some.injEq] at hb; subst hb
              rw [hl_last] at ha'; simp only [Option.some.injEq] at ha'; subst ha'
              exact le_of_lt hgoLR)
    · have hgoL_f : (match l.maxElem?.or pred with
          | some a => decide (n * invSlopeQ a p + hullBiasQ a p < m)
          | none => false) = false := Bool.eq_false_iff.mpr hgoL
      simp only [hgoL_f, Bool.false_eq_true, ↓reduceIte]
      -- So `pPred` satisfies `m ≤ n * s(a, p) + b(a, p)`!
      have hp_left : ∀ a, l.maxElem?.or pred = some a →
          (m : ℝ) ≤ (n : ℝ) * invSlope a.toProd p.toProd + hullBias a.toProd p.toProd := by
        intro a ha
        rw [ha, decide_eq_false_iff_not, not_lt] at hgoL_f
        have : (m : ℝ) ≤ ((n * invSlopeQ a p + hullBiasQ a p : ℚ) : ℝ) := Rat.cast_le.mpr hgoL_f
        simpa [invSlopeQ_cast, hullBiasQ_cast] using this
      -- Now case split on `goRight`:
      by_cases hgoR : (match r.minElem?.or succ with
          | some b => decide (m ≤ n * invSlopeQ p b + hullBiasQ p b)
          | none => false) = true
      · simp only [hgoR, ↓reduceIte]
        cases hb : r.minElem?.or succ with
        | none => rw [hb] at hgoR; cases hgoR
        | some b =>
          rw [hb, decide_eq_true_eq] at hgoR
          have hgoRR : (m : ℝ) ≤ (n : ℝ) * invSlope p.toProd b.toProd +
              hullBias p.toProd b.toProd := by
            have : (m : ℝ) ≤ ((n * invSlopeQ p b + hullBiasQ p b : ℚ) : ℝ) := Rat.cast_le.mpr hgoR
            simpa [invSlopeQ_cast, hullBiasQ_cast] using this
          cases r with
          | nil =>
            simp only [minElem?, Option.none_or] at hb
            have hlast : (node p h mi ma l .nil).toList.getLast? = some p := by simp
            have hleR := hboundR p hlast b hb
            let k := (pref ++ l.toList).length
            have hk : k < L.length := by rw [hL_eq]; simp [k]
            have hgetk : L[k] = p := by simp [hL_eq, k]
            refine ⟨k, hk, by rw [hgetk], ?_, ?_⟩
            · intro hk0
              have hne_pl : pref ++ l.toList ≠ [] := by
                intro hemp
                have hk_zero : k = 0 := by dsimp only [k]; rw [hemp]; rfl
                omega
              have hget_prev : L[k - 1]'(by omega) = (pref ++ l.toList).getLast hne_pl := by
                have hlt : k - 1 < (pref ++ l.toList).length := by dsimp only [k] at hk0 ⊢; omega
                rw [List.getLast_eq_getElem]
                have hL_assoc : L = (pref ++ l.toList) ++ (p :: suff) := by
                  simp [hL_eq, List.append_assoc]
                have hget_eq : L[k - 1]'(by omega) = ((pref ++ l.toList) ++ (p :: suff))[k - 1]'(by
                    rw [← hL_assoc]; omega) := by congr 1
                rw [hget_eq, List.getElem_append_left hlt]
              have hsome : l.maxElem?.or pred = some (L[k - 1]'(by omega)) := by
                rw [hpPred_eq, List.getLast?_eq_some_getLast hne_pl, hget_prev]
              rw [hgetk]
              exact hp_left _ hsome
            · intro hk1
              have hL_assoc : L = (pref ++ l.toList ++ [p]) ++ suff := by
                simpa [toList_nil] using hL_eq
              have hlenL : (pref ++ l.toList ++ [p]).length = k + 1 := by simp [k]; omega
              have hge : (pref ++ l.toList ++ [p]).length ≤ k + 1 := by omega
              have hsuff_pos : 0 < suff.length := by
                rw [hL_assoc, List.length_append, hlenL] at hk1; omega
              have hsub : L[k + 1]'hk1 = suff[0]'hsuff_pos := by
                have hget_eq : L[k + 1]'hk1 = ((pref ++ l.toList ++ [p]) ++ suff)[k + 1]'(by
                    rw [← hL_assoc]; exact hk1) := by congr 1
                rw [hget_eq, List.getElem_append_right hge]
                congr 1; omega
              have hb_eq : L[k + 1]'hk1 = b := by
                have hhd : suff.head? = some (suff[0]'hsuff_pos) := by
                  simp [List.head?_eq_getElem?]
                rw [hsub]
                rw [← hsucc, hb] at hhd
                exact (Option.some.inj hhd).symm
              rw [hgetk, hb_eq]
              exact hleR
          | node rp rh rmi rma rl rr =>
            have hr_ne : HullBST.node rp rh rmi rma rl rr ≠ .nil := by simp
            have hr_head : (HullBST.node rp rh rmi rma rl rr).toList.head? = some b := by
              cases hhd : (HullBST.node rp rh rmi rma rl rr).toList.head? with
              | none =>
                exfalso; exact (toList_eq_nil_iff.not.mpr hr_ne) (List.head?_eq_none_iff.mp hhd)
              | some b' =>
                rw [hr_min, hhd] at hb
                simp only [Option.some_or, Option.some.injEq] at hb
                exact congrArg some hb
            have hlast_sub : (HullBST.node rp rh rmi rma rl rr).toList.getLast? =
                (node p h mi ma l (HullBST.node rp rh rmi rma rl rr)).toList.getLast? := by
              have hne_rr : (HullBST.node rp rh rmi rma rl rr).toList ≠ [] :=
                toList_eq_nil_iff.not.mpr hr_ne
              symm
              rw [toList_node]
              exact List.getLast?_append_of_ne_nil _ hne_rr
            exact ihr hrV hr_ne (pref ++ l.toList ++ [p]) suff
              (by simp [hL, List.append_assoc])
              (some p) succ (by simp) hsucc
              (fun a' ha' b' hb' ↦ by
                simp only [Option.some.injEq] at ha'; subst ha'
                rw [hr_head] at hb'; simp only [Option.some.injEq] at hb'; subst hb'
                exact hgoRR)
              (fun a' ha' b' hb' ↦ hboundR a' (hlast_sub ▸ ha') b' hb')
      · -- Neither `goLeft` nor `goRight`: `p` satisfies BOTH bounds directly!
        have hgoR_f : (match r.minElem?.or succ with
            | some b => decide (m ≤ n * invSlopeQ p b + hullBiasQ p b)
            | none => false) = false := Bool.eq_false_iff.mpr hgoR
        simp only [hgoR_f, Bool.false_eq_true, ↓reduceIte]
        have hp_right : ∀ b, r.minElem?.or succ = some b →
            (n : ℝ) * invSlope p.toProd b.toProd + hullBias p.toProd b.toProd ≤ (m : ℝ) := by
          intro b hb
          rw [hb, decide_eq_false_iff_not, not_le] at hgoR_f
          have : ((n * invSlopeQ p b + hullBiasQ p b : ℚ) : ℝ) < (m : ℝ) := Rat.cast_lt.mpr hgoR_f
          exact le_of_lt (by simpa [invSlopeQ_cast, hullBiasQ_cast] using this)
        let k := (pref ++ l.toList).length
        have hk : k < L.length := by rw [hL_eq]; simp [k]
        have hgetk : L[k] = p := by simp [hL_eq, k]
        refine ⟨k, hk, by rw [hgetk], ?_, ?_⟩
        · intro hk0
          have hne_pl : pref ++ l.toList ≠ [] := by
            intro hemp
            have hk_zero : k = 0 := by dsimp only [k]; rw [hemp]; rfl
            omega
          have hget_prev : L[k - 1]'(by omega) = (pref ++ l.toList).getLast hne_pl := by
            have hlt : k - 1 < (pref ++ l.toList).length := by dsimp only [k] at hk0 ⊢; omega
            rw [List.getLast_eq_getElem]
            have hL_assoc : L = (pref ++ l.toList) ++ (p :: (r.toList ++ suff)) := by
              simp [hL_eq, List.append_assoc]
            have hget_eq : L[k - 1]'(by omega) =
                ((pref ++ l.toList) ++ (p :: (r.toList ++ suff)))[k - 1]'(by
                  rw [← hL_assoc]; omega) := by congr 1
            rw [hget_eq, List.getElem_append_left hlt]
          have hsome : l.maxElem?.or pred = some (L[k - 1]'(by omega)) := by
            rw [hpPred_eq, List.getLast?_eq_some_getLast hne_pl, hget_prev]
          rw [hgetk]
          exact hp_left _ hsome
        · intro hk1
          have hne_rs : r.toList ++ suff ≠ [] := by
            intro hemp
            rw [hL_eq, hemp] at hk1
            simp [k] at hk1
            omega
          have hget_next : L[k + 1]'hk1 = (r.toList ++ suff).head hne_rs := by
            have hlenL : (pref ++ l.toList ++ [p]).length = k + 1 := by simp [k]; omega
            have hge : (pref ++ l.toList ++ [p]).length ≤ k + 1 := by omega
            have hpos : 0 < (r.toList ++ suff).length := List.length_pos_of_ne_nil hne_rs
            rw [List.head_eq_getElem_zero]
            have hget_eq : L[k + 1]'hk1 =
                ((pref ++ l.toList ++ [p]) ++ (r.toList ++ suff))[k + 1]'(by
                  rw [← hL_eq]; exact hk1) := by congr 1
            rw [hget_eq, List.getElem_append_right hge]
            congr 1; omega
          have hsome : r.minElem?.or succ = some (L[k + 1]'hk1) := by
            rw [hpSucc_eq, List.head?_eq_some_head hne_rs, hget_next]
          rw [hgetk]
          exact hp_right _ hsome

/-- **Optimality of `binarySearchHull` (`main.tex:560`)**: on any nonempty valid lower-right hull
tree `t` with nonnegative `y`-coordinates and `0 < n + p.y` (`n ≥ 0`), `binarySearchHull t m n`
returns `some pStar` with `pStar ∈ t.toList` maximizing `((m : ℝ) + p.x) / ((n : ℝ) + p.y)` over
all `p ∈ t.toList`, in at most `2 * Nat.log 2 (t.size + 1)` visits. -/
theorem binarySearchHull_spec {t : HullBST ι} (ht : IsHullTree t) (hne : t ≠ .nil)
    {m n : ℚ} (hn : (0 : ℝ) ≤ (n : ℝ))
    (hnonneg : ∀ p ∈ t.toList, (0 : ℝ) ≤ (p.y : ℝ))
    (hden : ∀ p ∈ t.toList, (0 : ℝ) < (n : ℝ) + (p.y : ℝ)) :
    ∃ pStar ∈ t.toList,
      binarySearchHull t m n = some pStar ∧
      (∀ p ∈ t.toList,
        ((m : ℝ) + (p.x : ℝ)) / ((n : ℝ) + (p.y : ℝ)) ≤
          ((m : ℝ) + (pStar.x : ℝ)) / ((n : ℝ) + (pStar.y : ℝ))) ∧
      binarySearchHullVisits t m n ≤ 2 * Nat.log 2 (t.size + 1) := by
  obtain ⟨k, hk, hret, hL, hR⟩ := binarySearchAux_index (L := t.toList) ht.1 hne [] []
    (by simp) none none rfl rfl (fun _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h)
  have hopt := isOptimal_of_hull_bounds ht.2 hn
    (fun q hq ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact hnonneg p hp)
    (fun q hq ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact hden p hp)
    (k := k) (by simpa using hk)
    (fun hk0 ↦ by simpa using hL hk0)
    (fun hk1 ↦ by simpa using hR (by simpa using hk1))
  refine ⟨t.toList[k], List.getElem_mem hk, hret, ?_, binarySearchHullVisits_le ht.1 m n⟩
  intro p hp
  have h := hopt p.toProd (List.mem_map_of_mem hp)
  simpa [HullPoint.toProd] using h

end HullBST

end Papers.arxiv_2210_10583
