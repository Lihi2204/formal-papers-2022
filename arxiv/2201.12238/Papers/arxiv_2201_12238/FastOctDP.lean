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

public import Papers.arxiv_2201_12238.SuffixCoreDP

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eight-Lane Unrolled Tree Dynamic Program for Out-Core Verification

This module provides an unrolled `8`-lane leaf representation (`OctNat`, `OctBool`, `HexWb`)
isomorphic to height-`(q + 4)` binary suffix trees (`BinTree`), reducing tree node count by a
factor of `8` for kernel verification of the `4 ≤ ℓ ≤ 14` parameters in Section IV of Wang, Lu,
Lan, Ge, and Zhang (`arXiv:2201.12238v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_12238.OctNat`, `Papers.arxiv_2201_12238.OctBool`,
  `Papers.arxiv_2201_12238.HexWb`:
  `8`-lane count/mask trees and `16`-pair transition tables.
- `Papers.arxiv_2201_12238.octCheckFixLower`,
  `Papers.arxiv_2201_12238.le_algorithm1OutDegExp_of_octFix`:
  certificate-free fixed-point lower-bound verifier from the all-true mask.
- `Papers.arxiv_2201_12238.octCheckCertLower`,
  `Papers.arxiv_2201_12238.le_algorithm1OutDegExp_of_octCert`:
  one-pass `ℕ`-bitmask fixed-point certificate verifier for `ℓ = 14`.
- `Papers.arxiv_2201_12238.octCheckPeelEmpty`,
  `Papers.arxiv_2201_12238.algorithm1OutDegExp_le_of_octPeelEmpty`:
  `k`-step empty-peeling upper-bound verifier.

## Source correspondence

Supports kernel verification of the Section IV (lines 288–302) graph-search
rates in `Coding-for-locally-balanced-ISIT.tex`.
-/

public section

namespace Papers.arxiv_2201_12238

section OctTreeDP

/-- Binary tree whose leaves pack `8` natural-number counters. -/
inductive OctNat : Type
  | leaf : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → OctNat
  | node : OctNat → OctNat → OctNat

/-- Binary tree whose leaves pack `8` Boolean mask bits. -/
inductive OctBool : Type
  | leaf : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → OctBool
  | node : OctBool → OctBool → OctBool

/-- Exposed Boolean equality check on `OctBool`. -/
@[expose] def beqOctBool : OctBool → OctBool → Bool
  | .leaf a0 a1 a2 a3 a4 a5 a6 a7, .leaf b0 b1 b2 b3 b4 b5 b6 b7 =>
      (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) &&
        (a4 == b4) && (a5 == b5) && (a6 == b6) && (a7 == b7)
  | .node l1 r1, .node l2 r2 => beqOctBool l1 l2 && beqOctBool r1 r2
  | _, _ => false

/-- Characterization of `beqOctBool` equivalence with structural equality. -/
lemma beqOctBool_iff : ∀ a b : OctBool, beqOctBool a b = true ↔ a = b
  | .leaf _ _ _ _ _ _ _ _, .leaf _ _ _ _ _ _ _ _ => by
      simp only [beqOctBool, Bool.and_eq_true, beq_iff_eq, OctBool.leaf.injEq]
      exact ⟨fun ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ ↦
          ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩,
        fun ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ ↦
          ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩⟩
  | .node l1 r1, .node l2 r2 => by
      simp only [beqOctBool, Bool.and_eq_true, beqOctBool_iff l1 l2, beqOctBool_iff r1 r2,
        OctBool.node.injEq]
  | .leaf _ _ _ _ _ _ _ _, .node _ _ => by simp [beqOctBool]
  | .node _ _, .leaf _ _ _ _ _ _ _ _ => by simp [beqOctBool]

instance instBEqOctBool : BEq OctBool :=
  ⟨beqOctBool⟩

instance instLawfulBEqOctBool : LawfulBEq OctBool where
  eq_of_beq h := (beqOctBool_iff _ _).mp h
  rfl := (beqOctBool_iff _ _).mpr rfl

instance instDecidableEqOctBool : DecidableEq OctBool :=
  fun a b ↦ decidable_of_bool (beqOctBool a b) (beqOctBool_iff a b)

/-- Binary tree whose leaves pack `16` `(Bool × Bool)` window-balance transition pairs. -/
inductive HexWb : Type
  | leaf :
      Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
      Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
      Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
      Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → HexWb
  | node : HexWb → HexWb → HexWb

/-- Expand an `OctNat` of height `r` into a `BinTree ℕ` of height `r + 3`. -/
def octNatToBin : OctNat → BinTree ℕ
  | .leaf x0 x1 x2 x3 x4 x5 x6 x7 =>
      .node (.node (.node (.leaf x0) (.leaf x1)) (.node (.leaf x2) (.leaf x3)))
            (.node (.node (.leaf x4) (.leaf x5)) (.node (.leaf x6) (.leaf x7)))
  | .node l r => .node (octNatToBin l) (octNatToBin r)

/-- Expand an `OctBool` of height `r` into a `BinTree Bool` of height `r + 3`. -/
def octBoolToBin : OctBool → BinTree Bool
  | .leaf b0 b1 b2 b3 b4 b5 b6 b7 =>
      .node (.node (.node (.leaf b0) (.leaf b1)) (.node (.leaf b2) (.leaf b3)))
            (.node (.node (.leaf b4) (.leaf b5)) (.node (.leaf b6) (.leaf b7)))
  | .node l r => .node (octBoolToBin l) (octBoolToBin r)

/-- Expand a `HexWb` of height `q` into a `BinTree (Bool × Bool)` of height `q + 4`. -/
def hexWbToBin : HexWb → BinTree (Bool × Bool)
  | .leaf u0 v0 u1 v1 u2 v2 u3 v3 u4 v4 u5 v5 u6 v6 u7 v7
          u8 v8 u9 v9 uA vA uB vB uC vC uD vD uE vE uF vF =>
      .node
        (.node
          (.node (.node (.leaf (u0, v0)) (.leaf (u1, v1)))
                 (.node (.leaf (u2, v2)) (.leaf (u3, v3))))
          (.node (.node (.leaf (u4, v4)) (.leaf (u5, v5)))
                 (.node (.leaf (u6, v6)) (.leaf (u7, v7)))))
        (.node
          (.node (.node (.leaf (u8, v8)) (.leaf (u9, v9)))
                 (.node (.leaf (uA, vA)) (.leaf (uB, vB))))
          (.node (.node (.leaf (uC, vC)) (.leaf (uD, vD)))
                 (.node (.leaf (uE, vE)) (.leaf (uF, vF)))))
  | .node l r => .node (hexWbToBin l) (hexWbToBin r)

/-- Exact height predicate on `OctNat`. -/
def OctNat.HasHeight : ℕ → OctNat → Prop
  | 0, .leaf _ _ _ _ _ _ _ _ => True
  | 0, .node _ _ => False
  | _ + 1, .leaf _ _ _ _ _ _ _ _ => False
  | r + 1, .node l1 l2 => OctNat.HasHeight r l1 ∧ OctNat.HasHeight r l2

/-- Exact height predicate on `OctBool`. -/
def OctBool.HasHeight : ℕ → OctBool → Prop
  | 0, .leaf _ _ _ _ _ _ _ _ => True
  | 0, .node _ _ => False
  | _ + 1, .leaf _ _ _ _ _ _ _ _ => False
  | r + 1, .node l1 l2 => OctBool.HasHeight r l1 ∧ OctBool.HasHeight r l2

/-- Exact height predicate on `HexWb`. -/
def HexWb.HasHeight : ℕ → HexWb → Prop
  | 0, .leaf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | 0, .node _ _ => False
  | _ + 1, .leaf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
  | q + 1, .node l1 l2 => HexWb.HasHeight q l1 ∧ HexWb.HasHeight q l2

private lemma octBoolToBin_inj :
    ∀ {r : ℕ} {a b : OctBool},
      OctBool.HasHeight r a → OctBool.HasHeight r b → octBoolToBin a = octBoolToBin b → a = b
  | 0, .leaf _ _ _ _ _ _ _ _, .leaf _ _ _ _ _ _ _ _, _, _, h => by
      simp only [octBoolToBin, BinTree.node.injEq, BinTree.leaf.injEq] at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
      rfl
  | 0, .leaf _ _ _ _ _ _ _ _, .node _ _, _, hb, _ => False.elim hb
  | 0, .node _ _, _, ha, _, _ => False.elim ha
  | _ + 1, .leaf _ _ _ _ _ _ _ _, _, ha, _, _ => False.elim ha
  | _ + 1, .node _ _, .leaf _ _ _ _ _ _ _ _, _, hb, _ => False.elim hb
  | r + 1, .node al ar, .node bl br, ⟨hal, har⟩, ⟨hbl, hbr⟩, h => by
      injection h with hL hR
      rw [octBoolToBin_inj hal hbl hL, octBoolToBin_inj har hbr hR]

private lemma ofFnTree_shift_add {α : Type*} :
    ∀ (p base d : ℕ) (g : ℕ → α),
      ofFnTree g p (base + d) = ofFnTree (fun i ↦ g (d + i)) p base
  | 0, base, d, g => by simp only [ofFnTree_zero, add_comm base d]
  | p + 1, base, d, g => by
      rw [ofFnTree_succ, ofFnTree_succ]
      congr 1
      · exact ofFnTree_shift_add p base d g
      · have hb : base + d + 2 ^ p = (base + 2 ^ p) + d := by omega
        rw [hb, ofFnTree_shift_add p (base + 2 ^ p) d g]

/-- Strict natural-number continuation forcing `x` to a GMP literal in `whnf`. -/
@[expose, inline] def forceNat {α : Type*} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

private lemma forceNat_eq {α : Type*} (x : ℕ) (k : ℕ → α) : forceNat x k = k x := by
  cases x <;> rfl

/-- Strict Boolean continuation forcing `b` to `true` or `false` in `whnf`. -/
@[expose, inline] def forceBool {α : Type*} (b : Bool) (k : Bool → α) : α :=
  match b with
  | true => k true
  | false => k false

private lemma forceBool_eq {α : Type*} (b : Bool) (k : Bool → α) : forceBool b k = k b := by
  cases b <;> rfl

/-- Guarded pair sum matching `fusedRevDpStep` without creating thunks on `false` flags. -/
@[expose, inline] def selAdd (b0 b1 : Bool) (x0 x1 : ℕ) : ℕ :=
  match b0, b1 with
  | false, false => 0
  | true, false => x0
  | false, true => x1
  | true, true => Nat.add x0 x1

private lemma selAdd_eq (b0 b1 : Bool) (x0 x1 : ℕ) :
    selAdd b0 b1 x0 x1 = (if b0 then x0 else 0) + (if b1 then x1 else 0) := by
  cases b0 <;> cases b1 <;> simp [selAdd]

/-- Construct an `OctNat.leaf` strictly after forcing all `8` counters. -/
@[expose, inline] def mkStrictLeaf (x0 x1 x2 x3 x4 x5 x6 x7 : ℕ) : OctNat :=
  forceNat x0 fun c0 ↦ forceNat x1 fun c1 ↦ forceNat x2 fun c2 ↦ forceNat x3 fun c3 ↦
  forceNat x4 fun c4 ↦ forceNat x5 fun c5 ↦ forceNat x6 fun c6 ↦ forceNat x7 fun c7 ↦
    .leaf c0 c1 c2 c3 c4 c5 c6 c7

private lemma mkStrictLeaf_eq (x0 x1 x2 x3 x4 x5 x6 x7 : ℕ) :
    mkStrictLeaf x0 x1 x2 x3 x4 x5 x6 x7 = .leaf x0 x1 x2 x3 x4 x5 x6 x7 := by
  simp only [mkStrictLeaf, forceNat_eq]

/-- `O(r)`-depth strict evaluation helper for `OctBool`. -/
@[expose] def strictOctBool : OctBool → OctBool
  | .leaf b0 b1 b2 b3 b4 b5 b6 b7 =>
      forceBool b0 fun c0 ↦ forceBool b1 fun c1 ↦ forceBool b2 fun c2 ↦ forceBool b3 fun c3 ↦
      forceBool b4 fun c4 ↦ forceBool b5 fun c5 ↦ forceBool b6 fun c6 ↦ forceBool b7 fun c7 ↦
        .leaf c0 c1 c2 c3 c4 c5 c6 c7
  | .node l r =>
      match strictOctBool l, strictOctBool r with
      | .leaf a0 a1 a2 a3 a4 a5 a6 a7, .leaf c0 c1 c2 c3 c4 c5 c6 c7 =>
          .node (.leaf a0 a1 a2 a3 a4 a5 a6 a7) (.leaf c0 c1 c2 c3 c4 c5 c6 c7)
      | .leaf a0 a1 a2 a3 a4 a5 a6 a7, .node rl rr =>
          .node (.leaf a0 a1 a2 a3 a4 a5 a6 a7) (.node rl rr)
      | .node ll lr, .leaf c0 c1 c2 c3 c4 c5 c6 c7 =>
          .node (.node ll lr) (.leaf c0 c1 c2 c3 c4 c5 c6 c7)
      | .node ll lr, .node rl rr => .node (.node ll lr) (.node rl rr)

private lemma strictOctBool_eq : ∀ t : OctBool, strictOctBool t = t
  | .leaf _ _ _ _ _ _ _ _ => by simp only [strictOctBool, forceBool_eq]
  | .node l r => by
      unfold strictOctBool
      rw [strictOctBool_eq l, strictOctBool_eq r]
      cases l <;> cases r <;> rfl

/-- Strict continuation for `OctBool` forcing constructor head after `strictOctBool`. -/
@[expose, inline] def forceOctBool {α : Type*} (t : OctBool) (k : OctBool → α) : α :=
  match strictOctBool t with
  | .leaf b0 b1 b2 b3 b4 b5 b6 b7 => k (.leaf b0 b1 b2 b3 b4 b5 b6 b7)
  | .node l r => k (.node l r)

private lemma forceOctBool_eq {α : Type*} (t : OctBool) (k : OctBool → α) :
    forceOctBool t k = k t := by
  dsimp only [forceOctBool]
  rw [strictOctBool_eq]
  cases t <;> rfl

/-- Convert an `OctBool` mask into `0`/`1` `OctNat` indicators. -/
@[expose] def octFromBool : OctBool → OctNat
  | .leaf b0 b1 b2 b3 b4 b5 b6 b7 =>
      .leaf (if b0 then 1 else 0) (if b1 then 1 else 0)
            (if b2 then 1 else 0) (if b3 then 1 else 0)
            (if b4 then 1 else 0) (if b5 then 1 else 0)
            (if b6 then 1 else 0) (if b7 then 1 else 0)
  | .node l r => .node (octFromBool l) (octFromBool r)

private lemma octNatToBin_octFromBool :
    ∀ m : OctBool, octNatToBin (octFromBool m) = mapBoolToNatTree (octBoolToBin m)
  | .leaf _ _ _ _ _ _ _ _ => by
      simp only [octFromBool, octNatToBin, octBoolToBin, mapBoolToNatTree_node,
        mapBoolToNatTree_leaf_eq]
  | .node l r => by
      simp only [octFromBool, octNatToBin, octBoolToBin, mapBoolToNatTree_node,
        octNatToBin_octFromBool l, octNatToBin_octFromBool r]

private lemma octFromBool_hasHeight :
    ∀ {r : ℕ} {m : OctBool}, OctBool.HasHeight r m → OctNat.HasHeight r (octFromBool m)
  | 0, .leaf _ _ _ _ _ _ _ _, _ => trivial
  | 0, .node _ _, hm => False.elim hm
  | _ + 1, .leaf _ _ _ _ _ _ _ _, hm => False.elim hm
  | _ + 1, .node _ _, ⟨hl, hr⟩ => ⟨octFromBool_hasHeight hl, octFromBool_hasHeight hr⟩

/-- Threshold an `OctBool` mask by `twoPowS ≤ deg` against an `OctNat` degree tree. -/
@[expose] def octThresh (twoPowS : ℕ) : OctBool → OctNat → OctBool
  | .leaf m0 m1 m2 m3 m4 m5 m6 m7, .leaf d0 d1 d2 d3 d4 d5 d6 d7 =>
      .leaf (m0 && decide (twoPowS ≤ d0)) (m1 && decide (twoPowS ≤ d1))
            (m2 && decide (twoPowS ≤ d2)) (m3 && decide (twoPowS ≤ d3))
            (m4 && decide (twoPowS ≤ d4)) (m5 && decide (twoPowS ≤ d5))
            (m6 && decide (twoPowS ≤ d6)) (m7 && decide (twoPowS ≤ d7))
  | .node ml mr, .node dl dr => .node (octThresh twoPowS ml dl) (octThresh twoPowS mr dr)
  | _, _ => .leaf false false false false false false false false

private lemma octBoolToBin_octThresh (twoPowS : ℕ) :
    ∀ {r : ℕ} {m : OctBool} {d : OctNat},
      OctBool.HasHeight r m → OctNat.HasHeight r d →
        OctBool.HasHeight r (octThresh twoPowS m d) ∧
          octBoolToBin (octThresh twoPowS m d) =
            andThresholdTree twoPowS (octBoolToBin m) (octNatToBin d)
  | 0, .leaf _ _ _ _ _ _ _ _, .leaf _ _ _ _ _ _ _ _, _, _ =>
      ⟨trivial, by
        simp only [octThresh, octBoolToBin, octNatToBin, andThresholdTree_node,
          andThresholdTree_leaf_eq]⟩
  | 0, .leaf _ _ _ _ _ _ _ _, .node _ _, _, hd => False.elim hd
  | 0, .node _ _, _, hm, _ => False.elim hm
  | _ + 1, .leaf _ _ _ _ _ _ _ _, _, hm, _ => False.elim hm
  | _ + 1, .node _ _, .leaf _ _ _ _ _ _ _ _, _, hd => False.elim hd
  | _ + 1, .node _ _, .node _ _, ⟨hml, hmr⟩, ⟨hdl, hdr⟩ => by
      rcases octBoolToBin_octThresh twoPowS hml hdl with ⟨h1, e1⟩
      rcases octBoolToBin_octThresh twoPowS hmr hdr with ⟨h2, e2⟩
      exact ⟨⟨h1, h2⟩,
        by simp only [octThresh, octBoolToBin, octNatToBin, andThresholdTree_node, e1, e2]⟩

/-- Existential check over an `OctBool` mask. -/
@[expose] def octAny : OctBool → Bool
  | .leaf m0 m1 m2 m3 m4 m5 m6 m7 => m0 || m1 || m2 || m3 || m4 || m5 || m6 || m7
  | .node l r => octAny l || octAny r

private lemma octAny_eq_anyTree : ∀ m : OctBool, octAny m = anyTree (octBoolToBin m)
  | .leaf _ _ _ _ _ _ _ _ => by
      simp only [octAny, octBoolToBin, anyTree_node, anyTree_leaf, Bool.or_assoc]
  | .node l r => by
      simp only [octAny, octBoolToBin, anyTree_node, octAny_eq_anyTree l, octAny_eq_anyTree r]

/-- Fused strict `8`-lane backward DP transition step matching `fusedRevDpStep`. -/
@[expose] def octStep : HexWb → OctNat → OctNat → OctNat
  | .leaf u0 v0 u1 v1 u2 v2 u3 v3 u4 v4 u5 v5 u6 v6 u7 v7
          u8 v8 u9 v9 uA vA uB vB uC vC uD vD uE vE uF vF,
    .leaf a0 a1 a2 a3 a4 a5 a6 a7,
    .leaf b0 b1 b2 b3 b4 b5 b6 b7 =>
      match mkStrictLeaf
          (selAdd u0 v0 a0 b0) (selAdd u1 v1 a0 b0)
          (selAdd u2 v2 a1 b1) (selAdd u3 v3 a1 b1)
          (selAdd u4 v4 a2 b2) (selAdd u5 v5 a2 b2)
          (selAdd u6 v6 a3 b3) (selAdd u7 v7 a3 b3),
        mkStrictLeaf
          (selAdd u8 v8 a4 b4) (selAdd u9 v9 a4 b4)
          (selAdd uA vA a5 b5) (selAdd uB vB a5 b5)
          (selAdd uC vC a6 b6) (selAdd uD vD a6 b6)
          (selAdd uE vE a7 b7) (selAdd uF vF a7 b7) with
      | .leaf c0 c1 c2 c3 c4 c5 c6 c7, .leaf d0 d1 d2 d3 d4 d5 d6 d7 =>
          .node (.leaf c0 c1 c2 c3 c4 c5 c6 c7) (.leaf d0 d1 d2 d3 d4 d5 d6 d7)
      | l, r => .node l r
  | .node wl wr, .node l0 r0, .node l1 r1 =>
      match octStep wl l0 l1, octStep wr r0 r1 with
      | .leaf a0 a1 a2 a3 a4 a5 a6 a7, r => .node (.leaf a0 a1 a2 a3 a4 a5 a6 a7) r
      | .node ll lr, .leaf b0 b1 b2 b3 b4 b5 b6 b7 =>
          .node (.node ll lr) (.leaf b0 b1 b2 b3 b4 b5 b6 b7)
      | .node ll lr, .node rl rr => .node (.node ll lr) (.node rl rr)
  | _, _, _ => .leaf 0 0 0 0 0 0 0 0

private lemma octStep_node_eq (wl wr : HexWb) (l0 r0 l1 r1 : OctNat) :
    octStep (.node wl wr) (.node l0 r0) (.node l1 r1) =
      .node (octStep wl l0 l1) (octStep wr r0 r1) := by
  conv_lhs => unfold octStep
  cases octStep wl l0 l1 <;> cases octStep wr r0 r1 <;> rfl

private lemma octNatToBin_octStep :
    ∀ {q : ℕ} {wb : HexWb} {l0 l1 : OctNat},
      HexWb.HasHeight q wb → OctNat.HasHeight q l0 → OctNat.HasHeight q l1 →
        OctNat.HasHeight (q + 1) (octStep wb l0 l1) ∧
          octNatToBin (octStep wb l0 l1) =
            fusedRevDpStep (hexWbToBin wb) (octNatToBin l0) (octNatToBin l1)
  | 0, .leaf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      .leaf _ _ _ _ _ _ _ _, .leaf _ _ _ _ _ _ _ _, _, _, _ => by
      simp only [octStep, mkStrictLeaf_eq, selAdd_eq]
      exact ⟨⟨trivial, trivial⟩, rfl⟩
  | 0, .leaf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      .leaf _ _ _ _ _ _ _ _, .node _ _, _, _, h1 => False.elim h1
  | 0, .leaf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      .node _ _, _, _, h0, _ => False.elim h0
  | 0, .node _ _, _, _, hw, _, _ => False.elim hw
  | _ + 1, .leaf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      _, _, hw, _, _ => False.elim hw
  | _ + 1, .node _ _, .leaf _ _ _ _ _ _ _ _, _, _, h0, _ => False.elim h0
  | _ + 1, .node _ _, .node _ _, .leaf _ _ _ _ _ _ _ _, _, _, h1 => False.elim h1
  | _ + 1, .node wl wr, .node l0 r0, .node l1 r1, ⟨hwl, hwr⟩, ⟨h0l, h0r⟩, ⟨h1l, h1r⟩ => by
      rcases octNatToBin_octStep hwl h0l h1l with ⟨hhL, heL⟩
      rcases octNatToBin_octStep hwr h0r h1r with ⟨hhR, heR⟩
      rw [octStep_node_eq]
      exact ⟨⟨hhL, hhR⟩,
        by simp only [octNatToBin, hexWbToBin, fusedRevDpStep_node_node, heL, heR]⟩

/-- `m`-step strict `OctNat` backward DP evaluator. -/
@[expose] def octIter (wb : HexWb) : ℕ → OctNat → OctNat
  | 0, t => t
  | k + 1, .node l r => octIter wb k (octStep wb l r)
  | _ + 1, t => t

private lemma octNatToBin_octIter {q : ℕ} {wb : HexWb} (hwb : HexWb.HasHeight q wb) :
    ∀ (k : ℕ) {t : OctNat}, OctNat.HasHeight (q + 1) t →
      OctNat.HasHeight (q + 1) (octIter wb k t) ∧
        octNatToBin (octIter wb k t) =
          (revDpStepTree (q + 4) (hexWbToBin wb))^[k] (octNatToBin t)
  | 0, _, ht => ⟨ht, rfl⟩
  | _ + 1, .leaf _ _ _ _ _ _ _ _, ht => False.elim ht
  | k + 1, .node l r, ⟨hl, hr⟩ => by
      rcases octNatToBin_octStep hwb hl hr with ⟨hnext, henext⟩
      have hstep : octNatToBin (octStep wb l r) =
          revDpStepTree (q + 4) (hexWbToBin wb) (octNatToBin (.node l r)) := by
        simpa [octNatToBin, revDpStepTree_succ_node (q + 3)] using henext
      dsimp only [octIter]
      rcases octNatToBin_octIter hwb k hnext with ⟨hhk, hek⟩
      exact ⟨hhk, by rw [hek, hstep, ← Function.iterate_succ_apply]⟩

/-- Strict continuation for `HexWb`. -/
@[expose, inline] def forceHexWb {α : Type*} (w : HexWb) (k : HexWb → α) : α :=
  match w with
  | .leaf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 aA aB aC aD aE aF
          b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 bA bB bC bD bE bF =>
      k (.leaf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 aA aB aC aD aE aF
               b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 bA bB bC bD bE bF)
  | .node l r => k (.node l r)

private lemma forceHexWb_eq {α : Type*} (w : HexWb) (k : HexWb → α) : forceHexWb w k = k w := by
  cases w <;> rfl

/-- Construct `HexWb` of height `q` strictly by accumulating Hamming weight `wt`. -/
@[expose] def mkHexWb (lo hi : ℕ) : ℕ → ℕ → HexWb
  | 0, wt =>
      forceBool (decide (lo ≤ wt) && decide (wt ≤ hi)) fun b0 ↦
      forceBool (decide (lo ≤ wt + 1) && decide (wt + 1 ≤ hi)) fun b1 ↦
      forceBool (decide (lo ≤ wt + 2) && decide (wt + 2 ≤ hi)) fun b2 ↦
      forceBool (decide (lo ≤ wt + 3) && decide (wt + 3 ≤ hi)) fun b3 ↦
      forceBool (decide (lo ≤ wt + 4) && decide (wt + 4 ≤ hi)) fun b4 ↦
      forceBool (decide (lo ≤ wt + 5) && decide (wt + 5 ≤ hi)) fun b5 ↦
        .leaf
          b0 b1 b1 b2 b1 b2 b2 b3
          b1 b2 b2 b3 b2 b3 b3 b4
          b1 b2 b2 b3 b2 b3 b3 b4
          b2 b3 b3 b4 b3 b4 b4 b5
  | q + 1, wt =>
      forceNat (wt + 1) fun wt1 ↦
      forceHexWb (mkHexWb lo hi q wt) fun l ↦
      forceHexWb (mkHexWb lo hi q wt1) fun r ↦
        .node l r

private lemma mkHexWb_succ_eq (lo hi q wt : ℕ) :
    mkHexWb lo hi (q + 1) wt = .node (mkHexWb lo hi q wt) (mkHexWb lo hi q (wt + 1)) := by
  conv_lhs => unfold mkHexWb
  rw [forceNat_eq, forceHexWb_eq, forceHexWb_eq]

private lemma mkHexWb_hasHeight (lo hi : ℕ) :
    ∀ (q wt : ℕ), HexWb.HasHeight q (mkHexWb lo hi q wt)
  | 0, _ => by simp only [mkHexWb, forceBool_eq]; trivial
  | q + 1, wt => by
      rw [mkHexWb_succ_eq]
      exact ⟨mkHexWb_hasHeight lo hi q wt, mkHexWb_hasHeight lo hi q (wt + 1)⟩

private def mkBinWb (lo hi : ℕ) : ℕ → ℕ → BinTree (Bool × Bool)
  | 0, wt => .leaf (decide (lo ≤ wt) && decide (wt ≤ hi),
                    decide (lo ≤ wt + 1) && decide (wt + 1 ≤ hi))
  | p + 1, wt => .node (mkBinWb lo hi p wt) (mkBinWb lo hi p (wt + 1))

private lemma hexWbToBin_mkHexWb (lo hi : ℕ) :
    ∀ (q wt : ℕ), hexWbToBin (mkHexWb lo hi q wt) = mkBinWb lo hi (q + 4) wt
  | 0, wt => by simp only [mkHexWb, forceBool_eq, hexWbToBin, mkBinWb, Nat.add_assoc]
  | q + 1, wt => by
      rw [mkHexWb_succ_eq]
      simp only [hexWbToBin, mkBinWb,
        hexWbToBin_mkHexWb lo hi q wt, hexWbToBin_mkHexWb lo hi q (wt + 1)]

private lemma popcountBits_lt_add_pow :
    ∀ (p i : ℕ), i < 2 ^ p →
      popcountBits (p + 1) i = popcountBits p i ∧
        popcountBits (p + 1) (2 ^ p + i) = popcountBits p i + 1
  | 0, i, hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      decide
  | p + 1, i, hi => by
      have hi2 : i / 2 < 2 ^ p := by rw [Nat.pow_succ'] at hi; omega
      rcases popcountBits_lt_add_pow p (i / 2) hi2 with ⟨h0, h1⟩
      refine ⟨by rw [popcountBits_succ, h0, ← popcountBits_succ], ?_⟩
      have hmod : (2 ^ (p + 1) + i) % 2 = i % 2 := by
        rw [Nat.pow_succ', add_comm (2 * 2 ^ p) i, mul_comm 2 (2 ^ p), Nat.add_mul_mod_self_right]
      have hdiv : (2 ^ (p + 1) + i) / 2 = 2 ^ p + i / 2 := by
        rw [Nat.pow_succ', add_comm (2 * 2 ^ p) i, mul_comm 2 (2 ^ p),
          Nat.add_mul_div_right _ _ (by decide), add_comm]
      rw [popcountBits_succ, hmod, hdiv, h1, ← add_assoc, ← popcountBits_succ]

private lemma mkBinWb_eq_ofFnTree (lo hi : ℕ) :
    ∀ (p wt : ℕ),
      mkBinWb lo hi p wt =
        ofFnTree (fun σ ↦
          (decide (lo ≤ wt + popcountBits p σ) && decide (wt + popcountBits p σ ≤ hi),
           decide (lo ≤ wt + popcountBits p σ + 1) && decide (wt + popcountBits p σ + 1 ≤ hi)))
          p 0
  | 0, wt => by simp [mkBinWb, ofFnTree_zero, popcountBits_zero]
  | p + 1, wt => by
      rw [mkBinWb, mkBinWb_eq_ofFnTree lo hi p wt, mkBinWb_eq_ofFnTree lo hi p (wt + 1),
        ofFnTree_succ, ofFnTree_shift_add p 0 (2 ^ p)]
      congr 1
      · refine ofFnTree_congr p 0 fun i hi ↦ ?_
        rw [zero_add, (popcountBits_lt_add_pow p i hi).1]
      · refine ofFnTree_congr p 0 fun i hi ↦ ?_
        rw [zero_add, (popcountBits_lt_add_pow p i hi).2]
        simp only [Nat.add_assoc, Nat.add_comm 1 (popcountBits p i)]

/-- Window-weight lower bound `lo` for `(p + 1, δ)`. -/
@[expose] def wbLo (p δ : ℕ) : ℕ :=
  if 2 * δ ≤ p + 1 then (p + 1 - 2 * δ + 1) / 2 else 0

/-- Window-weight upper bound `hi` for `(p + 1, δ)`. -/
@[expose] def wbHi (p δ : ℕ) : ℕ :=
  (p + 1 + 2 * δ) / 2

private lemma hexWbToBin_mkHexWb_zero (q δ : ℕ) :
    hexWbToBin (mkHexWb (wbLo (q + 4) δ) (wbHi (q + 4) δ) q 0) = wbTree (q + 4) δ := by
  rw [hexWbToBin_mkHexWb, mkBinWb_eq_ofFnTree, wbTree_def]
  refine ofFnTree_congr (q + 4) 0 fun σ _ ↦ ?_
  simp [windowBalancedBool_def, windowWtBalanced_def, wbLo, wbHi]

/-- All-true `OctBool` mask of height `r`. -/
@[expose] def octAllTrue : ℕ → OctBool
  | 0 => .leaf true true true true true true true true
  | r + 1 => let t := octAllTrue r; .node t t

private lemma octAllTrue_spec :
    ∀ r : ℕ, OctBool.HasHeight r (octAllTrue r) ∧
      octBoolToBin (octAllTrue r) = ofFnTree (fun _ ↦ true) (r + 3) 0
  | 0 => ⟨trivial, rfl⟩
  | r + 1 => by
      rcases octAllTrue_spec r with ⟨hh, he⟩
      refine ⟨⟨hh, hh⟩, ?_⟩
      change BinTree.node (octBoolToBin (octAllTrue r)) (octBoolToBin (octAllTrue r)) =
        BinTree.node (ofFnTree (fun _ ↦ true) (r + 3) 0)
          (ofFnTree (fun _ ↦ true) (r + 3) (0 + 2 ^ (r + 3)))
      rw [he, ofFnTree_shift_add (r + 3) 0 (2 ^ (r + 3))]

/-- Compute `2 ^ (2 ^ k)` by `k` strict squarings instead of unary `Nat.pow`. -/
@[expose] def pow2Pow : ℕ → ℕ
  | 0 => 2
  | k + 1 => forceNat (pow2Pow k) fun x ↦ x * x

private lemma pow2Pow_eq : ∀ k : ℕ, pow2Pow k = 2 ^ (2 ^ k)
  | 0 => rfl
  | k + 1 => by
      simp only [pow2Pow, forceNat_eq, pow2Pow_eq k]
      rw [pow_succ', two_mul, pow_add]

/-- Decode a `ℕ` bitmask into an `OctBool` of height `r` without unary `Nat.pow`. -/
@[expose] def octOfNat : ℕ → ℕ → OctBool
  | 0, n =>
      .leaf (decide (n % 2 = 1)) (decide ((n / 2) % 2 = 1))
            (decide ((n / 4) % 2 = 1)) (decide ((n / 8) % 2 = 1))
            (decide ((n / 16) % 2 = 1)) (decide ((n / 32) % 2 = 1))
            (decide ((n / 64) % 2 = 1)) (decide ((n / 128) % 2 = 1))
  | r + 1, n =>
      forceNat (pow2Pow (r + 3)) fun d ↦
        forceNat (n % d) fun nL ↦
        forceNat (n / d) fun nR ↦
          .node (octOfNat r nL) (octOfNat r nR)

private lemma octOfNat_spec :
    ∀ (r n : ℕ), OctBool.HasHeight r (octOfNat r n) ∧
      octBoolToBin (octOfNat r n) =
        ofFnTree (fun σ ↦ decide ((n / 2 ^ σ) % 2 = 1)) (r + 3) 0
  | 0, n => by
      refine ⟨trivial, ?_⟩
      simp only [octOfNat, octBoolToBin, ofFnTree_succ, ofFnTree_zero, zero_add]
      norm_num [Nat.div_one]
  | r + 1, n => by
      dsimp only [octOfNat]
      rw [forceNat_eq, forceNat_eq, forceNat_eq, pow2Pow_eq]
      set K := 2 ^ (r + 3)
      set d := 2 ^ K
      rcases octOfNat_spec r (n % d) with ⟨hhL, heL⟩
      rcases octOfNat_spec r (n / d) with ⟨hhR, heR⟩
      refine ⟨⟨hhL, hhR⟩, ?_⟩
      change BinTree.node (octBoolToBin (octOfNat r (n % d))) (octBoolToBin (octOfNat r (n / d))) =
        BinTree.node (ofFnTree (fun σ ↦ decide ((n / 2 ^ σ) % 2 = 1)) (r + 3) 0)
          (ofFnTree (fun σ ↦ decide ((n / 2 ^ σ) % 2 = 1)) (r + 3) (0 + K))
      rw [heL, heR, ofFnTree_shift_add (r + 3) 0 K]
      congr 1
      · refine ofFnTree_congr (r + 3) 0 fun i hi ↦ ?_
        rw [zero_add]
        obtain ⟨u, hu⟩ : ∃ u : ℕ, K = i + (u + 1) := ⟨K - i - 1, by omega⟩
        have hd_eq : d = 2 ^ i * (2 * 2 ^ u) := by
          calc d = 2 ^ (i + (u + 1)) := congr_arg (2 ^ ·) hu
            _ = 2 ^ i * (2 * 2 ^ u) := by rw [pow_add, pow_succ']
        have hpos : 0 < 2 ^ i := by positivity
        have hn_eq : n = n % d + ((n / d) * (2 * 2 ^ u)) * 2 ^ i := by
          calc n = n % d + d * (n / d) := (Nat.mod_add_div n d).symm
            _ = n % d + ((n / d) * (2 * 2 ^ u)) * 2 ^ i := by rw [hd_eq]; ring
        have hdiv : n / 2 ^ i = (n % d) / 2 ^ i + (n / d) * (2 * 2 ^ u) := by
          conv_lhs => rw [hn_eq]
          exact Nat.add_mul_div_right _ _ hpos
        have hmod : ((n % d) / 2 ^ i + (n / d) * (2 * 2 ^ u)) % 2 = ((n % d) / 2 ^ i) % 2 := by
          have h2 : (n / d) * (2 * 2 ^ u) = ((n / d) * 2 ^ u) * 2 := by ring
          rw [h2, Nat.add_mul_mod_self_right]
        rw [hdiv, hmod]
      · refine ofFnTree_congr (r + 3) 0 fun i _ ↦ ?_
        rw [zero_add, Nat.div_div_eq_div_mul, ← pow_add]

/-- Bounded fixed-point peeling on `OctBool` with strict intermediate masks. -/
@[expose] def octPeelFix : ℕ → (OctBool → OctBool) → OctBool → OctBool
  | 0, _, x => x
  | k + 1, f, x =>
      forceOctBool (f x) fun y ↦
        if y == x then x else octPeelFix k f y

private lemma octPeelFix_spec {r : ℕ} {fOct : OctBool → OctBool}
    {fBin : BinTree Bool → BinTree Bool}
    (hf : ∀ m, OctBool.HasHeight r m →
      OctBool.HasHeight r (fOct m) ∧ octBoolToBin (fOct m) = fBin (octBoolToBin m)) :
    ∀ (k : ℕ) {x : OctBool}, OctBool.HasHeight r x →
      OctBool.HasHeight r (octPeelFix k fOct x) ∧
        octBoolToBin (octPeelFix k fOct x) = peelFixBool k fBin (octBoolToBin x)
  | 0, _, hx => ⟨hx, rfl⟩
  | k + 1, x, hx => by
      dsimp only [octPeelFix]
      rw [forceOctBool_eq, peelFixBool_succ_eq]
      rcases hf x hx with ⟨hfx, hefx⟩
      have hbeq : (fOct x == x) = (fBin (octBoolToBin x) == octBoolToBin x) := by
        by_cases h : fOct x = x
        · have hb : fBin (octBoolToBin x) = octBoolToBin x := by rw [← hefx, h]
          simp [h, hb]
        · have hb : fBin (octBoolToBin x) ≠ octBoolToBin x := fun heq ↦
            h (octBoolToBin_inj hfx hx (hefx.trans heq))
          simp [h, hb]
      rw [hbeq]
      split_ifs
      · exact ⟨hx, rfl⟩
      · rcases octPeelFix_spec hf k hfx with ⟨hhk, hek⟩
        exact ⟨hhk, by rwa [hefx] at hek⟩

/-- Fast `k`-step empty-peeling check on `OctBool` for `ℓ = q + 5`. -/
@[expose] def octCheckPeelEmpty (q δ m s k : ℕ) : Bool :=
  forceHexWb (mkHexWb (wbLo (q + 4) δ) (wbHi (q + 4) δ) q 0) fun wb ↦
  forceNat (2 ^ (s + 1)) fun twoPowS1 ↦
  forceOctBool (octAllTrue (q + 1)) fun m0 ↦
    !(octAny (octPeelFix k
      (fun mask ↦ octThresh twoPowS1 mask (octIter wb m (octFromBool mask))) m0))

/-- Soundness of `octCheckPeelEmpty`: if `octCheckPeelEmpty q δ m s k = true`, then
`algorithm1OutDegExp (q + 5) δ m ≤ s`. -/
theorem algorithm1OutDegExp_le_of_octPeelEmpty {q δ m s : ℕ} (hm : q + 4 ≤ m) (k : ℕ)
    (hemp : octCheckPeelEmpty q δ m s k = true) :
    algorithm1OutDegExp (q + 5) δ m ≤ s := by
  refine algorithm1OutDegExp_le_of_peelFixBool_empty (by omega) hm k ?_
  dsimp only [octCheckPeelEmpty] at hemp
  rw [forceHexWb_eq, forceNat_eq, forceOctBool_eq] at hemp
  set wb := mkHexWb (wbLo (q + 4) δ) (wbHi (q + 4) δ) q 0
  have hwb_h : HexWb.HasHeight q wb := mkHexWb_hasHeight _ _ q 0
  have hwb_eq : hexWbToBin wb = wbTree (q + 4) δ := hexWbToBin_mkHexWb_zero q δ
  let fOct : OctBool → OctBool :=
    fun mask ↦ octThresh (2 ^ (s + 1)) mask (octIter wb m (octFromBool mask))
  let fBin : BinTree Bool → BinTree Bool :=
    fun mask ↦ andThresholdTree (2 ^ (s + 1)) mask
      (revDpIterTree (q + 4) (wbTree (q + 4) δ) m (mapBoolToNatTree mask))
  have hf : ∀ mask, OctBool.HasHeight (q + 1) mask →
      OctBool.HasHeight (q + 1) (fOct mask) ∧
        octBoolToBin (fOct mask) = fBin (octBoolToBin mask) := by
    intro mask hmask
    rcases octNatToBin_octIter hwb_h m (octFromBool_hasHeight hmask) with ⟨hit_h, hit_eq⟩
    rcases octBoolToBin_octThresh (2 ^ (s + 1)) hmask hit_h with ⟨hth_h, hth_eq⟩
    refine ⟨hth_h, ?_⟩
    dsimp only [fOct, fBin]
    rw [hth_eq, hit_eq, hwb_eq, octNatToBin_octFromBool, ← revDpIterTree_eq_iterate]
  rcases octAllTrue_spec (q + 1) with ⟨h0_h, h0_eq⟩
  have hpeel : octBoolToBin (octPeelFix k fOct (octAllTrue (q + 1))) =
      peelFixBool k fBin (ofFnTree (fun _ ↦ true) (q + 4) 0) := by
    have h1 := (octPeelFix_spec hf k h0_h).2
    rwa [h0_eq] at h1
  rw [octAny_eq_anyTree, hpeel] at hemp
  exact hemp

/-- Certificate-free `k`-step fixed-point lower-bound check for `ℓ = q + 5`. -/
@[expose] def octCheckFixLower (q δ m s k : ℕ) : Bool :=
  forceHexWb (mkHexWb (wbLo (q + 4) δ) (wbHi (q + 4) δ) q 0) fun wb ↦
  forceNat (2 ^ s) fun twoPowS ↦
  forceOctBool (octAllTrue (q + 1)) fun m0 ↦
    let step (mask : OctBool) : OctBool :=
      octThresh twoPowS mask (octIter wb m (octFromBool mask))
    forceOctBool (octPeelFix k step m0) fun fix ↦
      octAny fix && (step fix == fix)

/-- Soundness of `octCheckFixLower`: if `octCheckFixLower q δ m s k = true`, then
`s ≤ algorithm1OutDegExp (q + 5) δ m`. -/
theorem le_algorithm1OutDegExp_of_octFix {q δ m s : ℕ} (hℓ : Even (q + 5)) (hδ : 0 < δ)
    (hm : q + 4 ≤ m) (k : ℕ) (hfix : octCheckFixLower q δ m s k = true) :
    s ≤ algorithm1OutDegExp (q + 5) δ m := by
  dsimp only [octCheckFixLower] at hfix
  rw [forceHexWb_eq, forceNat_eq, forceOctBool_eq, forceOctBool_eq,
    Bool.and_eq_true, beq_iff_eq] at hfix
  rcases hfix with ⟨hany, hstep_eq⟩
  set wb := mkHexWb (wbLo (q + 4) δ) (wbHi (q + 4) δ) q 0
  have hwb_h : HexWb.HasHeight q wb := mkHexWb_hasHeight _ _ q 0
  have hwb_eq : hexWbToBin wb = wbTree (q + 4) δ := hexWbToBin_mkHexWb_zero q δ
  let fOct : OctBool → OctBool :=
    fun mask ↦ octThresh (2 ^ s) mask (octIter wb m (octFromBool mask))
  let fBin : BinTree Bool → BinTree Bool :=
    fun mask ↦ andThresholdTree (2 ^ s) mask
      (revDpIterTree (q + 4) (wbTree (q + 4) δ) m (mapBoolToNatTree mask))
  have hf : ∀ mask, OctBool.HasHeight (q + 1) mask →
      OctBool.HasHeight (q + 1) (fOct mask) ∧
        octBoolToBin (fOct mask) = fBin (octBoolToBin mask) := by
    intro mask hmask
    rcases octNatToBin_octIter hwb_h m (octFromBool_hasHeight hmask) with ⟨hit_h, hit_eq⟩
    rcases octBoolToBin_octThresh (2 ^ s) hmask hit_h with ⟨hth_h, hth_eq⟩
    refine ⟨hth_h, ?_⟩
    dsimp only [fOct, fBin]
    rw [hth_eq, hit_eq, hwb_eq, octNatToBin_octFromBool, ← revDpIterTree_eq_iterate]
  rcases octAllTrue_spec (q + 1) with ⟨h0_h, h0_eq⟩
  rcases octPeelFix_spec hf k h0_h with ⟨hfix_h, hfix_bin⟩
  rw [h0_eq] at hfix_bin
  rcases peelFixBool_exists_iterate fBin k (ofFnTree (fun _ ↦ true) (q + 4) 0) with ⟨r, _, hreq⟩
  have hdp := dpPeelStep_iterate_eq_ofFnTree (q + 5) δ m s (by omega) hm r
  have hbin_ofFn : octBoolToBin (octPeelFix k fOct (octAllTrue (q + 1))) =
      ofFnTree (fun σ ↦
        decide (natToBits (q + 4) σ ∈ (abstractSuffixPeel (q + 5) δ m s hm)^[r] Finset.univ))
        (q + 4) 0 := by
    rw [hfix_bin, hreq]
    exact hdp
  rw [octAny_eq_anyTree, hbin_ofFn] at hany
  have hstep_oct : fOct (octPeelFix k fOct (octAllTrue (q + 1))) =
      octPeelFix k fOct (octAllTrue (q + 1)) := hstep_eq
  have hstep_bin : fBin (octBoolToBin (octPeelFix k fOct (octAllTrue (q + 1)))) =
      octBoolToBin (octPeelFix k fOct (octAllTrue (q + 1))) := by
    rw [← (hf _ hfix_h).2, hstep_oct]
  rw [hbin_ofFn] at hstep_bin
  exact le_algorithm1OutDegExp_of_ofFnTree_fix hℓ hδ (by omega) hm _ hany hstep_bin

/-- Pack a little-endian list of `64`-bit limb values into a single natural number. -/
def packWords64 : List ℕ → ℕ
  | [] => 0
  | w :: ws => forceNat (packWords64 ws) fun acc ↦ w + 18446744073709551616 * acc

/-- One-pass `ℕ`-bitmask fixed-point certificate check for `ℓ = q + 5`. -/
@[expose] def octCheckCertLower (q δ m s certNat : ℕ) : Bool :=
  forceHexWb (mkHexWb (wbLo (q + 4) δ) (wbHi (q + 4) δ) q 0) fun wb ↦
  forceNat (2 ^ s) fun twoPowS ↦
  forceNat certNat fun cNat ↦
  forceOctBool (octOfNat (q + 1) cNat) fun cert ↦
    octAny cert &&
      (octThresh twoPowS cert (octIter wb m (octFromBool cert)) == cert)

/-- Soundness of `octCheckCertLower`: if `octCheckCertLower q δ m s certNat = true`, then
`s ≤ algorithm1OutDegExp (q + 5) δ m`. -/
theorem le_algorithm1OutDegExp_of_octCert {q δ m s certNat : ℕ} (hℓ : Even (q + 5)) (hδ : 0 < δ)
    (hm : q + 4 ≤ m) (hcert : octCheckCertLower q δ m s certNat = true) :
    s ≤ algorithm1OutDegExp (q + 5) δ m := by
  dsimp only [octCheckCertLower] at hcert
  rw [forceHexWb_eq, forceNat_eq, forceNat_eq, forceOctBool_eq,
    Bool.and_eq_true, beq_iff_eq] at hcert
  rcases hcert with ⟨hany, hstep_eq⟩
  set wb := mkHexWb (wbLo (q + 4) δ) (wbHi (q + 4) δ) q 0
  have hwb_h : HexWb.HasHeight q wb := mkHexWb_hasHeight _ _ q 0
  have hwb_eq : hexWbToBin wb = wbTree (q + 4) δ := hexWbToBin_mkHexWb_zero q δ
  rcases octOfNat_spec (q + 1) certNat with ⟨hcert_h, hcert_bin⟩
  rcases octNatToBin_octIter hwb_h m (octFromBool_hasHeight hcert_h) with ⟨hit_h, hit_eq⟩
  rcases octBoolToBin_octThresh (2 ^ s) hcert_h hit_h with ⟨_, hth_eq⟩
  rw [octAny_eq_anyTree, hcert_bin] at hany
  have hfix_bin : andThresholdTree (2 ^ s) (octBoolToBin (octOfNat (q + 1) certNat))
      (revDpIterTree (q + 4) (wbTree (q + 4) δ) m
        (mapBoolToNatTree (octBoolToBin (octOfNat (q + 1) certNat)))) =
      octBoolToBin (octOfNat (q + 1) certNat) := by
    rw [revDpIterTree_eq_iterate, ← octNatToBin_octFromBool, ← hwb_eq, ← hit_eq, ← hth_eq, hstep_eq]
  rw [hcert_bin] at hfix_bin
  exact le_algorithm1OutDegExp_of_ofFnTree_fix hℓ hδ (by omega) hm _ hany hfix_bin

end OctTreeDP

end Papers.arxiv_2201_12238
