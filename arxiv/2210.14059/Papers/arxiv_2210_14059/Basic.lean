module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bezuglyi, Palle E. T. Jorgensen,
   "IFS measures on generalized Bratteli diagrams", arXiv:2210.14059,
   https://arxiv.org/abs/2210.14059. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import PaperLib.Dynamics.OrbitEquivalence.BorelEquivalence

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Generalized Bratteli Diagrams, Infinite Path Spaces, and Stationary Branch Maps

Foundational generalized Bratteli diagrams, finite root paths, path-count dimensions, ultrametric
Polish path space, tail equivalence, and stationary shift/inverse-branch primitives from
Sections 2.1 and 2.3 of `arXiv:2210.14059`, formalized under standard Lean axioms.

## Main declarations

- `GenBratteliDiagram`, `StationaryGenBratteli`, `GenBratteliDiagram.incidence`,
  `GenBratteliDiagram.IsZeroOne`: generalized/stationary diagrams, incidence, 0-1 diagrams.
- `GenBratteliDiagram.RootPath`, `GenBratteliDiagram.FinPath`, `GenBratteliDiagram.dim`:
  finite root paths and path-count dimensions.
- `GenBratteliDiagram.PathSpace`, `GenBratteliDiagram.cylinder`, `GenBratteliDiagram.vertCylinder`:
  ultrametric Polish path space, cylinders, Borel `π`-system, local compactness, non-isolation.
- `GenBratteliDiagram.Reaches`, `GenBratteliDiagram.IsIrreducible`, `GenBratteliDiagram.tailSetoid`,
  `GenBratteliDiagram.IsPeriodic`, `GenBratteliDiagram.IsAperiodic`: reachability and tail orbit.
- `StationaryGenBratteli.domEdge`, `StationaryGenBratteli.rangeEdge`, `StationaryGenBratteli.tau`,
  `StationaryGenBratteli.shift`, `natShiftDiagram`, `biasedWalkDiagram`: stationary branch/shift
  maps and concrete `[Nontrivial]` infinite 0-1 witnesses (in `Papers.«arxiv-2210.14059»`).

## Source correspondence

Corresponds to `IFS.tex` Section 2.1 and Section 2.3/2.4 primitives:
`\label{def GBD}` (`GenBratteliDiagram`, `StationaryGenBratteli`, `incidence`, `IsZeroOne`),
`\label{def path space}` (`RootPath`, `PathSpace`, `cylinder`, `isClopen_cylinder`,
`isTopologicalBasis_cylinder`, `instPolishSpacePathSpace`, `instZeroDimensionalSpacePathSpace`,
`locallyCompactSpace_of_finite_outEdges`), `\label{rem prop BD}` / `\label{eq_ x as cylinders}` /
`\label{eq_X_v}` (`iInter_cylinder_prefixPath`, `dist_eq_ite`,
`neBot_nhdsWithin_compl_of_one_lt_card_outEdges`, `dim`, `vertCylinder`),
`\label{def tail}` (`tailSetoid`, `tailOrbit`, `IsPeriodic`, `IsAperiodic`,
`instIsCountableBorelTailSetoid`), `\label{def irreducible}` (`Reaches`, `IsIrreducible`), and
`\label{defn of D_e}`, `\label{defn of R_e}`, `\label{defn of sigma_e}`, `\label{rem contractive}`,
`\label{defn of sigma}`, `\label{checking C-K}`, `\label{eq preimage for sigma}` (`domEdge`,
`rangeEdge`, `tau`, `dist_tau`, `shift`, `domEdge_eq_biUnion_rangeEdge`, `preimageShiftEquiv`,
`natCard_preimage_shift`).
-/

@[expose] public section

open Function MeasureTheory Set
open scoped Topology BigOperators
universe u v
namespace Papers.arxiv_2210_14059

/-! ### 1. Generalized and stationary Bratteli diagrams -/

/-- A generalized Bratteli diagram with countable nonempty vertex type `V` shared across levels,
countable edge types `E i` from level `i` to `i + 1`, finite incoming edge sets at every vertex,
and surjective source and range maps. -/
structure GenBratteliDiagram : Type (max (u + 1) (v + 1)) where
  /-- Common countable vertex type shared across levels. -/ V : Type u
  /-- Edge type at level `i` connecting level `i` to `i + 1`. -/ E : ℕ → Type v
  /-- Countability of `V`. -/ countable_V : Countable V
  /-- Nonemptiness of `V`. -/ nonempty_V : Nonempty V
  /-- Countability of each edge level `E i`. -/ countable_E : ∀ i : ℕ, Countable (E i)
  /-- Source map at level `i`. -/ s : ∀ i : ℕ, E i → V
  /-- Range map at level `i`. -/ r : ∀ i : ℕ, E i → V
  /-- Finiteness of incoming edges at every vertex and level. -/
  finite_inEdges : ∀ (i : ℕ) (v : V), Finite {e : E i // r i e = v}
  /-- Surjectivity of each source map. -/ surjective_s : ∀ i : ℕ, Surjective (s i)
  /-- Surjectivity of each range map. -/ surjective_r : ∀ i : ℕ, Surjective (r i)

namespace GenBratteliDiagram
section Basic
variable (B : GenBratteliDiagram.{u, v})
instance instCountableV : Countable B.V := B.countable_V
instance instNonemptyV : Nonempty B.V := B.nonempty_V
instance instCountableE (i : ℕ) : Countable (B.E i) := B.countable_E i
instance instNonemptyE (i : ℕ) : Nonempty (B.E i) :=
  let ⟨v⟩ := B.nonempty_V; let ⟨e, _⟩ := B.surjective_s i v; ⟨e⟩
/-- Subtype of incoming edges in `B.E i` with range `v`. -/
abbrev inEdges (i : ℕ) (v : B.V) : Type v := {e : B.E i // B.r i e = v}
instance instFiniteInEdges (i : ℕ) (v : B.V) : Finite (B.inEdges i v) := B.finite_inEdges i v
instance instNonemptyInEdges (i : ℕ) (v : B.V) : Nonempty (B.inEdges i v) :=
  let ⟨e, he⟩ := B.surjective_r i v; ⟨⟨e, he⟩⟩
/-- Subtype of outgoing edges in `B.E i` with source `w`. -/
abbrev outEdges (i : ℕ) (w : B.V) : Type v := {e : B.E i // B.s i e = w}
instance instNonemptyOutEdges (i : ℕ) (w : B.V) : Nonempty (B.outEdges i w) :=
  let ⟨e, he⟩ := B.surjective_s i w; ⟨⟨e, he⟩⟩
/-- Incoming degree of vertex `v` at level `i`. -/
noncomputable def inDeg (i : ℕ) (v : B.V) : ℕ := Nat.card (B.inEdges i v)
theorem inDeg_def (i : ℕ) (v : B.V) : B.inDeg i v = Nat.card (B.inEdges i v) := rfl
theorem inDeg_pos (i : ℕ) (v : B.V) : 0 < B.inDeg i v := Nat.card_pos
/-- Entry `(v, w)` of the `i`-th incidence matrix, counting edges from `w` to `v` in `B.E i`. -/
noncomputable def incidence (i : ℕ) (v w : B.V) : ℕ :=
  Nat.card {e : B.E i // B.s i e = w ∧ B.r i e = v}
theorem incidence_def (i : ℕ) (v w : B.V) :
    B.incidence i v w = Nat.card {e : B.E i // B.s i e = w ∧ B.r i e = v} := rfl
instance instFiniteParallelEdges (i : ℕ) (v w : B.V) :
    Finite {e : B.E i // B.s i e = w ∧ B.r i e = v} :=
  Finite.of_injective (fun e ↦ (⟨e.1, e.2.2⟩ : B.inEdges i v)) fun _ _ h ↦
    Subtype.ext (congrArg (fun x : B.inEdges i v ↦ x.1) h)
theorem incidence_pos_iff {i : ℕ} {v w : B.V} :
    0 < B.incidence i v w ↔ ∃ e : B.E i, B.s i e = w ∧ B.r i e = v := by
  rw [incidence_def, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨e, h⟩, _⟩ ↦ ⟨e, h⟩, fun ⟨e, h⟩ ↦ ⟨⟨e, h⟩, inferInstance⟩⟩
theorem incidence_ne_zero_iff {i : ℕ} {v w : B.V} :
    B.incidence i v w ≠ 0 ↔ ∃ e : B.E i, B.s i e = w ∧ B.r i e = v :=
  Nat.pos_iff_ne_zero.symm.trans B.incidence_pos_iff
/-- Each row of the incidence matrix at level `i` has finitely many nonzero entries. -/
theorem finite_support_incidence (i : ℕ) (v : B.V) :
    Finite {w : B.V | B.incidence i v w ≠ 0} :=
  Finite.Set.subset (range fun e : B.inEdges i v ↦ B.s i e.1) fun _ hw ↦
    let ⟨e, hes, her⟩ := B.incidence_ne_zero_iff.1 hw; ⟨⟨e, her⟩, hes⟩
theorem exists_incidence_ne_zero_row (i : ℕ) (v : B.V) : ∃ w : B.V, B.incidence i v w ≠ 0 :=
  let ⟨e, he⟩ := B.surjective_r i v; ⟨B.s i e, B.incidence_ne_zero_iff.2 ⟨e, rfl, he⟩⟩
theorem exists_incidence_ne_zero_col (i : ℕ) (w : B.V) : ∃ v : B.V, B.incidence i v w ≠ 0 :=
  let ⟨e, he⟩ := B.surjective_s i w; ⟨B.r i e, B.incidence_ne_zero_iff.2 ⟨e, he, rfl⟩⟩
/-- Row sum of the `i`-th incidence matrix equals the incoming degree at `v`. -/
theorem finsum_incidence_eq_inDeg (i : ℕ) (v : B.V) :
    ∑ᶠ w : B.V, B.incidence i v w = B.inDeg i v := by
  classical
  have hfin : ({w : B.V | B.incidence i v w ≠ 0} : Set B.V).Finite := B.finite_support_incidence i v
  let S : Finset B.V := hfin.toFinset
  let eqv : B.inEdges i v ≃ Σ w : S, {e : B.E i // B.s i e = w.1 ∧ B.r i e = v} :=
    { toFun := fun e ↦ ⟨⟨B.s i e.1,
          hfin.mem_toFinset.2 (B.incidence_ne_zero_iff.2 ⟨e.1, rfl, e.2⟩)⟩, ⟨e.1, rfl, e.2⟩⟩
      invFun := fun p ↦ ⟨p.2.1, p.2.2.2⟩, left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, hes, _⟩⟩ ↦ by dsimp only at hes; subst hes; rfl }
  rw [finsum_eq_sum_of_support_subset _ fun w hw ↦ hfin.mem_toFinset.2 hw, inDeg_def,
    Nat.card_congr eqv, Nat.card_sigma]
  exact (Finset.sum_coe_sort S fun w ↦ B.incidence i v w).symm
/-- A generalized Bratteli diagram is a 0-1 diagram if every incidence entry is at most `1`. -/
def IsZeroOne : Prop := ∀ (i : ℕ) (w v : B.V), B.incidence i v w ≤ 1
theorem isZeroOne_def : B.IsZeroOne = ∀ (i : ℕ) (w v : B.V), B.incidence i v w ≤ 1 := rfl
@[simp, grind =] theorem isZeroOne_iff :
    B.IsZeroOne ↔ ∀ (i : ℕ) (w v : B.V), B.incidence i v w ≤ 1 := Iff.rfl
/-- A diagram is 0-1 if and only if each edge level embeds via `(s i, r i)`. -/
theorem isZeroOne_iff_injective :
    B.IsZeroOne ↔ ∀ i : ℕ, Injective (fun e : B.E i ↦ (B.s i e, B.r i e)) := by
  constructor
  · intro h i e₁ e₂ heq; obtain ⟨hs, hr⟩ := Prod.mk.inj heq
    have hsub : Subsingleton {e : B.E i // B.s i e = B.s i e₁ ∧ B.r i e = B.r i e₁} :=
      Finite.card_le_one_iff_subsingleton.1 (h i (B.s i e₁) (B.r i e₁))
    exact congrArg Subtype.val (Subsingleton.elim
      (⟨e₁, rfl, rfl⟩ : {e : B.E i // B.s i e = B.s i e₁ ∧ B.r i e = B.r i e₁})
      ⟨e₂, hs.symm, hr.symm⟩)
  · intro hinj i w v; exact Finite.card_le_one_iff_subsingleton.2 ⟨fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦
      Subtype.ext (hinj i (Prod.ext (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm)))⟩
end Basic

/-! ### 2. Finite root paths, path-count dimensions, and reachability -/

/-- A finite directed path of length `n` starting at level `0`. -/
@[ext]
structure RootPath (B : GenBratteliDiagram.{u, v}) (n : ℕ) : Type (max u v) where
  /-- Starting vertex at level `0`. -/ start : B.V
  /-- Edge traversed at step `k : Fin n`. -/ edge : ∀ k : Fin n, B.E k.1
  /-- Compatibility of `start` with the first edge when `0 < n`. -/
  start_eq_src : ∀ h0 : 0 < n, start = B.s 0 (edge ⟨0, h0⟩)
  /-- Consecutive range-source compatibility along the finite path. -/
  tgt_eq_src : ∀ (k : ℕ) (hk : k + 1 < n),
    B.r k (edge ⟨k, Nat.lt_of_succ_lt hk⟩) = B.s (k + 1) (edge ⟨k + 1, hk⟩)

namespace RootPath
section Operations
variable {B : GenBratteliDiagram.{u, v}}

theorem ext_edge {n : ℕ} {p₁ p₂ : B.RootPath n} (hs : p₁.start = p₂.start)
    (he : ∀ k : Fin n, p₁.edge k = p₂.edge k) : p₁ = p₂ := RootPath.ext hs (funext he)
theorem ext_edge_of_pos {n : ℕ} (hn : 0 < n) {p₁ p₂ : B.RootPath n}
    (he : ∀ k : Fin n, p₁.edge k = p₂.edge k) : p₁ = p₂ :=
  ext_edge ((p₁.start_eq_src hn).trans
    ((congrArg (B.s 0) (he ⟨0, hn⟩)).trans (p₂.start_eq_src hn).symm)) he
instance instCountable (B : GenBratteliDiagram.{u, v}) (n : ℕ) : Countable (B.RootPath n) :=
  Function.Injective.countable (α := B.RootPath n) (β := B.V × (∀ k : Fin n, B.E k.1))
    (f := fun p ↦ (p.start, p.edge)) fun _ _ h ↦
      RootPath.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The length-`0` finite path anchored at vertex `v` at level `0`. -/
def nil (B : GenBratteliDiagram.{u, v}) (v : B.V) : B.RootPath 0 where
  start := v; edge k := Fin.elim0 k
  start_eq_src h0 := absurd h0 (Nat.not_lt_zero _); tgt_eq_src _ hk := absurd hk (Nat.not_lt_zero _)
@[simp, grind =] theorem nil_start (B : GenBratteliDiagram.{u, v}) (v : B.V) :
    (nil B v).start = v := rfl
/-- Terminal vertex at level `n` of a finite root path of length `n`. -/
def target : ∀ {n : ℕ}, B.RootPath n → B.V
  | 0, p => p.start | n + 1, p => B.r n (p.edge (Fin.last n))
@[simp, grind =] theorem target_zero (p : B.RootPath 0) : p.target = p.start := rfl
@[simp, grind =] theorem target_succ {n : ℕ} (p : B.RootPath (n + 1)) :
    p.target = B.r n (p.edge (Fin.last n)) := rfl

/-- Prefix of length `m ≤ n` of a finite root path of length `n`. -/
def take {n : ℕ} (m : ℕ) (hmn : m ≤ n) (p : B.RootPath n) : B.RootPath m where
  start := p.start; edge k := p.edge ⟨k.1, Nat.lt_of_lt_of_le k.2 hmn⟩
  start_eq_src h0 := p.start_eq_src (Nat.lt_of_lt_of_le h0 hmn)
  tgt_eq_src k hk := p.tgt_eq_src k (Nat.lt_of_lt_of_le hk hmn)
@[simp, grind =] theorem take_start {m n : ℕ} (hmn : m ≤ n) (p : B.RootPath n) :
    (p.take m hmn).start = p.start := rfl
@[simp, grind =] theorem take_edge {m n : ℕ} (hmn : m ≤ n) (p : B.RootPath n) (k : Fin m) :
    (p.take m hmn).edge k = p.edge ⟨k.1, Nat.lt_of_lt_of_le k.2 hmn⟩ := rfl
@[simp, grind =] theorem take_self {n : ℕ} (p : B.RootPath n) (h : n ≤ n := le_rfl) :
    p.take n h = p := ext_edge rfl fun _ ↦ rfl
@[simp, grind =] theorem take_take {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) (p : B.RootPath n) :
    (p.take m hmn).take l hlm = p.take l (hlm.trans hmn) := ext_edge rfl fun _ ↦ rfl
@[simp, grind =] theorem take_zero {n : ℕ} (p : B.RootPath n) :
    p.take 0 (Nat.zero_le n) = nil B p.start := ext_edge rfl fun k ↦ Fin.elim0 k

/-- Initial prefix of length `n` obtained by dropping the last edge of `p : B.RootPath (n + 1)`. -/
def init {n : ℕ} (p : B.RootPath (n + 1)) : B.RootPath n := p.take n (Nat.le_succ n)
@[simp, grind =] theorem init_start {n : ℕ} (p : B.RootPath (n + 1)) : p.init.start = p.start := rfl
@[simp, grind =] theorem init_edge {n : ℕ} (p : B.RootPath (n + 1)) (k : Fin n) :
    p.init.edge k = p.edge k.castSucc := rfl
@[simp, grind =] theorem init_take {m n : ℕ} (hmn : m ≤ n) (p : B.RootPath (n + 1)) :
    p.init.take m hmn = p.take m (Nat.le_succ_of_le hmn) := rfl
@[simp, grind =] theorem init_target {n : ℕ} (p : B.RootPath (n + 1)) :
    p.init.target = B.s n (p.edge (Fin.last n)) := by
  cases n with
  | zero => exact p.start_eq_src Nat.zero_lt_one
  | succ m => exact p.tgt_eq_src m (Nat.lt_succ_self (m + 1))

/-- Auxiliary edge lookup for `RootPath.snoc` defined structurally without `Eq.rec`. -/
def snocEdge {E : ℕ → Type v} : ∀ {n m : ℕ}, m < n + 1 → (∀ k : Fin n, E k.1) → E n → E m
  | 0, 0, _, _, e => e
  | 0, _ + 1, hm, _, _ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hm))
  | n + 1, 0, _, f, _ => f ⟨0, Nat.zero_lt_succ n⟩
  | _ + 1, _ + 1, hm, f, e =>
    snocEdge (E := fun k ↦ E (k + 1)) (Nat.lt_of_succ_lt_succ hm) (fun j ↦ f j.succ) e
theorem snocEdge_castSucc {E : ℕ → Type v} :
    ∀ {n : ℕ} (f : ∀ k : Fin n, E k.1) (e : E n) (k : Fin n),
      snocEdge (Nat.lt_succ_of_lt k.2) f e = f k
  | 0, _, _, k => Fin.elim0 k | _ + 1, _, _, ⟨0, _⟩ => rfl
  | _ + 1, f, e, ⟨m + 1, hm⟩ =>
    snocEdge_castSucc (E := fun j ↦ E (j + 1)) (fun j ↦ f j.succ) e ⟨m, Nat.lt_of_succ_lt_succ hm⟩
theorem snocEdge_last {E : ℕ → Type v} :
    ∀ {n : ℕ} (f : ∀ k : Fin n, E k.1) (e : E n), snocEdge (Nat.lt_succ_self n) f e = e
  | 0, _, _ => rfl | _ + 1, f, e => snocEdge_last (E := fun j ↦ E (j + 1)) (fun j ↦ f j.succ) e

/-- Append an outgoing edge `e : B.E n` with `p.target = B.s n e` to `p : B.RootPath n`. -/
def snoc {n : ℕ} (p : B.RootPath n) (e : B.E n) (he : p.target = B.s n e) :
    B.RootPath (n + 1) where
  start := p.start; edge k := snocEdge k.2 p.edge e
  start_eq_src _ := by
    cases n with
    | zero => exact he.trans (congrArg (B.s 0) (snocEdge_last p.edge e).symm)
    | succ m => rw [snocEdge_castSucc p.edge e ⟨0, Nat.zero_lt_succ m⟩]
                exact p.start_eq_src (Nat.zero_lt_succ m)
  tgt_eq_src k hk := by
    rcases (Nat.le_of_lt_succ hk).lt_or_eq with hk' | rfl
    · rw [snocEdge_castSucc p.edge e ⟨k, Nat.lt_of_succ_lt hk'⟩,
        snocEdge_castSucc p.edge e ⟨k + 1, hk'⟩]; exact p.tgt_eq_src k hk'
    · rw [snocEdge_castSucc p.edge e (Fin.last k), snocEdge_last p.edge e]; exact he
@[simp, grind =] theorem snoc_start {n : ℕ} (p : B.RootPath n) (e : B.E n)
    (he : p.target = B.s n e) : (p.snoc e he).start = p.start := rfl
@[simp, grind =] theorem snoc_edge_castSucc {n : ℕ} (p : B.RootPath n) (e : B.E n)
    (he : p.target = B.s n e) (k : Fin n) : (p.snoc e he).edge k.castSucc = p.edge k :=
  snocEdge_castSucc p.edge e k
@[simp, grind =] theorem snoc_edge_last {n : ℕ} (p : B.RootPath n) (e : B.E n)
    (he : p.target = B.s n e) : (p.snoc e he).edge (Fin.last n) = e := snocEdge_last p.edge e
@[grind =] theorem snoc_target {n : ℕ} (p : B.RootPath n) (e : B.E n)
    (he : p.target = B.s n e) : (p.snoc e he).target = B.r n e := by
  rw [target_succ, snoc_edge_last]
@[simp, grind =] theorem init_snoc {n : ℕ} (p : B.RootPath n) (e : B.E n)
    (he : p.target = B.s n e) : (p.snoc e he).init = p :=
  ext_edge rfl fun k ↦ snoc_edge_castSucc p e he k
@[simp, grind =] theorem snoc_init_last {n : ℕ} (p : B.RootPath (n + 1)) :
    p.init.snoc (p.edge (Fin.last n)) p.init_target = p :=
  ext_edge rfl fun k ↦ Fin.lastCases (snoc_edge_last _ _ _) (fun j ↦ snoc_edge_castSucc _ _ _ j) k
@[simp, grind =] theorem take_snoc_of_le {m n : ℕ} (hmn : m ≤ n) (p : B.RootPath n) (e : B.E n)
    (he : p.target = B.s n e) : (p.snoc e he).take m (Nat.le_succ_of_le hmn) = p.take m hmn :=
  ext_edge rfl fun k ↦ snoc_edge_castSucc p e he ⟨k.1, Nat.lt_of_lt_of_le k.2 hmn⟩
instance instNonempty (B : GenBratteliDiagram.{u, v}) : ∀ n : ℕ, Nonempty (B.RootPath n)
  | 0 => let ⟨v⟩ := B.nonempty_V; ⟨nil B v⟩
  | n + 1 =>
    let ⟨p⟩ := instNonempty B n; let ⟨e, he⟩ := B.surjective_s n p.target; ⟨p.snoc e he.symm⟩
end Operations
end RootPath

section FinPathAndDim
variable (B : GenBratteliDiagram.{u, v})

/-- Finite root paths of length `n` terminating at vertex `v`. -/
abbrev FinPath (n : ℕ) (v : B.V) : Type (max u v) := {p : B.RootPath n // p.target = v}
noncomputable instance finPathZeroUnique (v : B.V) : Unique (B.FinPath 0 v) where
  default := ⟨RootPath.nil B v, rfl⟩
  uniq p := Subtype.ext (RootPath.ext_edge p.2 fun k ↦ Fin.elim0 k)

/-- Exact recursive decomposition of `B.FinPath (n + 1) v` by its final incoming edge. -/
def finPathSuccEquiv (n : ℕ) (v : B.V) :
    B.FinPath (n + 1) v ≃ Σ e : B.inEdges n v, B.FinPath n (B.s n e.1) where
  toFun p := ⟨⟨p.1.edge (Fin.last n), p.2⟩, ⟨p.1.init, p.1.init_target⟩⟩
  invFun x := ⟨x.2.1.snoc x.1.1 x.2.2, (RootPath.snoc_target x.2.1 x.1.1 x.2.2).trans x.1.2⟩
  left_inv p := Subtype.ext p.1.snoc_init_last
  right_inv x := by
    rcases x with ⟨⟨e, he⟩, ⟨q, hq⟩⟩
    have hcast : ∀ (e' : B.E n) (q' : B.RootPath n) (he' : B.r n e' = v)
        (hq' : q'.target = B.s n e'), e' = e → q' = q →
        (⟨⟨e', he'⟩, ⟨q', hq'⟩⟩ : Σ e : B.inEdges n v, B.FinPath n (B.s n e.1)) =
          ⟨⟨e, he⟩, ⟨q, hq⟩⟩ := by rintro _ _ _ _ rfl rfl; rfl
    exact hcast _ _ _ _ (RootPath.snoc_edge_last q e hq) (RootPath.init_snoc q e hq)
@[simp, grind =] theorem finPathSuccEquiv_apply (n : ℕ) (v : B.V) (p : B.FinPath (n + 1) v) :
    B.finPathSuccEquiv n v p = ⟨⟨p.1.edge (Fin.last n), p.2⟩, ⟨p.1.init, p.1.init_target⟩⟩ := rfl
@[simp, grind =] theorem finPathSuccEquiv_symm_apply (n : ℕ) (v : B.V)
    (x : Σ e : B.inEdges n v, B.FinPath n (B.s n e.1)) :
    (B.finPathSuccEquiv n v).symm x =
      ⟨x.2.1.snoc x.1.1 x.2.2, (RootPath.snoc_target x.2.1 x.1.1 x.2.2).trans x.1.2⟩ := rfl

instance instFiniteFinPath : ∀ (n : ℕ) (v : B.V), Finite (B.FinPath n v)
  | 0, _ => Finite.of_fintype _
  | n + 1, v =>
    have _ (e : B.inEdges n v) : Finite (B.FinPath n (B.s n e.1)) :=
      instFiniteFinPath n (B.s n e.1)
    Finite.of_equiv _ (B.finPathSuccEquiv n v).symm
instance instNonemptyFinPath : ∀ (n : ℕ) (v : B.V), Nonempty (B.FinPath n v)
  | 0, v => ⟨(B.finPathZeroUnique v).default⟩
  | n + 1, v =>
    let ⟨e⟩ := B.instNonemptyInEdges n v; let ⟨q⟩ := instNonemptyFinPath n (B.s n e.1)
    ⟨(B.finPathSuccEquiv n v).symm ⟨e, q⟩⟩

/-- Path-count dimension `H^{(n)}_v = |E(V₀, v)|` of vertex `v` at level `n`. -/
noncomputable def dim (n : ℕ) (v : B.V) : ℕ := Nat.card (B.FinPath n v)
theorem dim_def (n : ℕ) (v : B.V) : B.dim n v = Nat.card (B.FinPath n v) := rfl
@[simp, grind =] theorem dim_zero (v : B.V) : B.dim 0 v = 1 := Nat.card_unique
theorem dim_pos (n : ℕ) (v : B.V) : 0 < B.dim n v := Nat.card_pos
/-- Recursive dimension identity expressed via `finsum` over incoming edges. -/
theorem dim_succ_eq_finsum (n : ℕ) (v : B.V) :
    B.dim (n + 1) v = ∑ᶠ e : B.inEdges n v, B.dim n (B.s n e.1) := by
  let _ : Fintype (B.inEdges n v) := Fintype.ofFinite (B.inEdges n v)
  rw [dim_def, Nat.card_congr (B.finPathSuccEquiv n v), Nat.card_sigma, finsum_eq_sum_of_fintype]
  rfl
theorem dim_succ_eq_sum (n : ℕ) (v : B.V) [Fintype (B.inEdges n v)] :
    B.dim (n + 1) v = ∑ e : B.inEdges n v, B.dim n (B.s n e.1) := by
  rw [B.dim_succ_eq_finsum n v, finsum_eq_sum_of_fintype]
@[simp, grind =] theorem dim_one_eq_inDeg (v : B.V) : B.dim 1 v = B.inDeg 0 v := by
  let _ : Fintype (B.inEdges 0 v) := Fintype.ofFinite (B.inEdges 0 v)
  rw [B.dim_succ_eq_sum 0 v]; simp [inDeg_def, Nat.card_eq_fintype_card]
/-- Recursive dimension identity via the `n`-th incidence matrix. -/
theorem dim_succ_eq_finsum_incidence (n : ℕ) (v : B.V) :
    B.dim (n + 1) v = ∑ᶠ w : B.V, B.incidence n v w * B.dim n w := by
  classical
  have hfin : ({w : B.V | B.incidence n v w ≠ 0} : Set B.V).Finite := B.finite_support_incidence n v
  let S : Finset B.V := hfin.toFinset
  let eqv₂ : B.FinPath (n + 1) v ≃
      Σ w : S, {e : B.E n // B.s n e = w.1 ∧ B.r n e = v} × B.FinPath n w.1 :=
    (B.finPathSuccEquiv n v).trans
      { toFun := fun ⟨e, q⟩ ↦ ⟨⟨B.s n e.1,
            hfin.mem_toFinset.2 (B.incidence_ne_zero_iff.2 ⟨e.1, rfl, e.2⟩)⟩, ⟨e.1, rfl, e.2⟩, q⟩
        invFun := fun ⟨_, e, q⟩ ↦ ⟨⟨e.1, e.2.2⟩, e.2.1.symm ▸ q⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, hes, _⟩, _⟩ ↦ by dsimp only at hes; subst hes; rfl }
  rw [dim_def, Nat.card_congr eqv₂, Nat.card_sigma,
    finsum_eq_sum_of_support_subset _ fun w hw ↦ hfin.mem_toFinset.2 fun h0 ↦ hw (by simp [h0])]
  simp only [Nat.card_prod, ← incidence_def, ← dim_def]
  exact Finset.sum_coe_sort S fun w ↦ B.incidence n v w * B.dim n w
end FinPathAndDim

/-! ### 3. Infinite path space, cylinders, ultrametric, topology, and Borel structure -/

/-- The infinite path space `X_B` of a generalized Bratteli diagram `B`. -/
@[ext]
structure PathSpace (B : GenBratteliDiagram.{u, v}) : Type v where
  /-- Edge traversed at level `n`. -/ edge : ∀ n : ℕ, B.E n
  /-- Consecutive range-source compatibility along the infinite path. -/
  tgt_eq_src : ∀ n : ℕ, B.r n (edge n) = B.s (n + 1) (edge (n + 1))

namespace PathSpace
section Operations
variable {B : GenBratteliDiagram.{u, v}}
theorem edge_injective : Injective (PathSpace.edge : B.PathSpace → ∀ n : ℕ, B.E n) :=
  fun _ _ h ↦ PathSpace.ext h
theorem ext_edge {x y : B.PathSpace} (h : ∀ n : ℕ, x.edge n = y.edge n) : x = y :=
  PathSpace.ext (funext h)
/-- Vertex visited at level `n` by an infinite path `x`. -/
def vert (x : B.PathSpace) : ∀ _ : ℕ, B.V | 0 => B.s 0 (x.edge 0) | n + 1 => B.r n (x.edge n)
@[simp, grind =] theorem vert_zero (x : B.PathSpace) : x.vert 0 = B.s 0 (x.edge 0) := rfl
@[simp, grind =] theorem src_edge (x : B.PathSpace) : ∀ n : ℕ, B.s n (x.edge n) = x.vert n
  | 0 => rfl | n + 1 => (x.tgt_eq_src n).symm
@[simp, grind =] theorem tgt_edge (x : B.PathSpace) (n : ℕ) :
    B.r n (x.edge n) = x.vert (n + 1) := rfl
/-- Initial finite root path of length `n` determined by `x : B.PathSpace`. -/
def prefixPath (x : B.PathSpace) (n : ℕ) : B.RootPath n where
  start := x.vert 0; edge k := x.edge k.1; start_eq_src _ := rfl; tgt_eq_src k _ := x.tgt_eq_src k
@[simp, grind =] theorem prefixPath_start (x : B.PathSpace) (n : ℕ) :
    (x.prefixPath n).start = x.vert 0 := rfl
@[simp, grind =] theorem prefixPath_edge (x : B.PathSpace) (n : ℕ) (k : Fin n) :
    (x.prefixPath n).edge k = x.edge k.1 := rfl
@[simp, grind =] theorem prefixPath_target (x : B.PathSpace) :
    ∀ n : ℕ, (x.prefixPath n).target = x.vert n | 0 => rfl | _ + 1 => rfl
@[simp, grind =] theorem prefixPath_take (x : B.PathSpace) {m n : ℕ} (hmn : m ≤ n) :
    (x.prefixPath n).take m hmn = x.prefixPath m := rfl
@[simp, grind =] theorem prefixPath_init (x : B.PathSpace) (n : ℕ) :
    (x.prefixPath (n + 1)).init = x.prefixPath n := rfl
/-- Initial length-`n` prefix of `x` bundled as `B.FinPath n (x.vert n)`. -/
def finPrefix (x : B.PathSpace) (n : ℕ) : B.FinPath n (x.vert n) :=
  ⟨x.prefixPath n, x.prefixPath_target n⟩
@[simp, grind =] theorem coe_finPrefix (x : B.PathSpace) (n : ℕ) :
    (x.finPrefix n).1 = x.prefixPath n := rfl
/-- Replace the initial length-`n` prefix of `x` with `p : B.FinPath n (x.vert n)`. -/
def replacePrefix (x : B.PathSpace) {n : ℕ} (p : B.FinPath n (x.vert n)) : B.PathSpace where
  edge k := if hk : k < n then p.1.edge ⟨k, hk⟩ else x.edge k
  tgt_eq_src k := by
    by_cases hk1 : k + 1 < n
    · have hk : k < n := Nat.lt_of_succ_lt hk1
      simp only [hk, hk1, ↓reduceDIte]; exact p.1.tgt_eq_src k hk1
    · simp only [hk1, ↓reduceDIte]; by_cases hk : k < n
      · simp only [hk, ↓reduceDIte]; obtain rfl : n = k + 1 := by omega
        exact p.2.trans (x.tgt_eq_src k)
      · simp only [hk, ↓reduceDIte]; exact x.tgt_eq_src k
@[simp, grind =] theorem replacePrefix_edge (x : B.PathSpace) {n : ℕ}
    (p : B.FinPath n (x.vert n)) (k : ℕ) :
    (x.replacePrefix p).edge k = if hk : k < n then p.1.edge ⟨k, hk⟩ else x.edge k := rfl
theorem replacePrefix_edge_of_lt (x : B.PathSpace) {n k : ℕ} (p : B.FinPath n (x.vert n))
    (hk : k < n) : (x.replacePrefix p).edge k = p.1.edge ⟨k, hk⟩ := by simp [hk]
theorem replacePrefix_edge_of_ge (x : B.PathSpace) {n k : ℕ} (p : B.FinPath n (x.vert n))
    (hk : n ≤ k) : (x.replacePrefix p).edge k = x.edge k := by
  have hnk : ¬ k < n := Nat.not_lt.2 hk; simp [hnk]
theorem replacePrefix_vert_of_ge (x : B.PathSpace) {n k : ℕ} (p : B.FinPath n (x.vert n))
    (hk : n ≤ k) : (x.replacePrefix p).vert k = x.vert k := by
  rw [← (x.replacePrefix p).src_edge k, replacePrefix_edge_of_ge x p hk, x.src_edge]
@[simp, grind =] theorem replacePrefix_vert_self (x : B.PathSpace) {n : ℕ}
    (p : B.FinPath n (x.vert n)) : (x.replacePrefix p).vert n = x.vert n :=
  x.replacePrefix_vert_of_ge p le_rfl
@[simp, grind =] theorem replacePrefix_prefixPath (x : B.PathSpace) {n : ℕ}
    (p : B.FinPath n (x.vert n)) : (x.replacePrefix p).prefixPath n = p.1 := by
  refine RootPath.ext_edge ?_ fun k ↦ replacePrefix_edge_of_lt x p k.2
  cases n with
  | zero => exact p.2.symm
  | succ m =>
    change B.s 0 ((x.replacePrefix p).edge 0) = p.1.start
    rw [replacePrefix_edge_of_lt x p (Nat.zero_lt_succ m),
      ← p.1.start_eq_src (Nat.zero_lt_succ m)]
end Operations
end PathSpace

section CylindersTopologyAndMetric
/-- Auxiliary recursive extension of `p : B.RootPath n` to an infinite path. -/
noncomputable def RootPath.extendAux {B : GenBratteliDiagram.{u, v}} {n : ℕ} (p : B.RootPath n) :
    ∀ k : ℕ, {e : B.E k // ∀ hk : k < n, e = p.edge ⟨k, hk⟩}
  | 0 => if h0 : 0 < n then ⟨p.edge ⟨0, h0⟩, fun _ ↦ rfl⟩
    else ⟨(Classical.choice (B.instNonemptyOutEdges 0 p.start)).1, fun hk ↦ absurd hk h0⟩
  | k + 1 => if hk1 : k + 1 < n then ⟨p.edge ⟨k + 1, hk1⟩, fun _ ↦ rfl⟩
    else ⟨(Classical.choice
        (B.instNonemptyOutEdges (k + 1) (B.r k (RootPath.extendAux p k).1))).1,
      fun hk ↦ absurd hk hk1⟩
/-- Extend any finite root path `p : B.RootPath n` to an infinite path in `B.PathSpace`. -/
noncomputable def RootPath.extend {B : GenBratteliDiagram.{u, v}} {n : ℕ} (p : B.RootPath n) :
    B.PathSpace where
  edge k := (p.extendAux k).1
  tgt_eq_src k := by
    dsimp only [RootPath.extendAux]; split_ifs with hk1
    · rw [(p.extendAux k).2 (Nat.lt_of_succ_lt hk1)]; exact p.tgt_eq_src k hk1
    · exact (Classical.choice (B.instNonemptyOutEdges (k + 1) (B.r k (p.extendAux k).1))).2.symm
@[simp, grind =] theorem RootPath.extend_prefixPath {B : GenBratteliDiagram.{u, v}} {n : ℕ}
    (p : B.RootPath n) : p.extend.prefixPath n = p := by
  refine RootPath.ext_edge ?_ fun k ↦ (p.extendAux k.1).2 k.2
  cases n with
  | zero =>
    change B.s 0 (p.extendAux 0).1 = p.start; dsimp only [RootPath.extendAux]
    rw [dite_eq_right (Nat.not_lt_zero 0)]
    exact (Classical.choice (B.instNonemptyOutEdges 0 p.start)).2
  | succ m =>
    change B.s 0 (p.extendAux 0).1 = p.start
    rw [(p.extendAux 0).2 (Nat.zero_lt_succ m), ← p.start_eq_src (Nat.zero_lt_succ m)]
instance instNonemptyPathSpace (B : GenBratteliDiagram.{u, v}) : Nonempty B.PathSpace :=
  let ⟨v⟩ := B.nonempty_V; ⟨(RootPath.nil B v).extend⟩
/-- Cylinder set `[p] = {x ∈ X_B | x.prefixPath n = p}` of `p : B.RootPath n`. -/
def cylinder (B : GenBratteliDiagram.{u, v}) {n : ℕ} (p : B.RootPath n) : Set B.PathSpace :=
  {x | x.prefixPath n = p}
theorem cylinder_def (B : GenBratteliDiagram.{u, v}) {n : ℕ} (p : B.RootPath n) :
    B.cylinder p = {x | x.prefixPath n = p} := rfl
@[simp, grind =] theorem mem_cylinder_iff {B : GenBratteliDiagram.{u, v}} {n : ℕ} {p : B.RootPath n}
    {x : B.PathSpace} : x ∈ B.cylinder p ↔ x.prefixPath n = p := Iff.rfl
theorem exists_mem_cylinder (B : GenBratteliDiagram.{u, v}) {n : ℕ} (p : B.RootPath n) :
    ∃ x : B.PathSpace, x ∈ B.cylinder p := ⟨p.extend, p.extend_prefixPath⟩
theorem nonempty_cylinder (B : GenBratteliDiagram.{u, v}) {n : ℕ} (p : B.RootPath n) :
    (B.cylinder p).Nonempty := B.exists_mem_cylinder p
theorem cylinder_disjoint_of_ne (B : GenBratteliDiagram.{u, v}) {n : ℕ} {p₁ p₂ : B.RootPath n}
    (hne : p₁ ≠ p₂) : Disjoint (B.cylinder p₁) (B.cylinder p₂) :=
  disjoint_left.2 fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
theorem cylinder_subset_cylinder_take (B : GenBratteliDiagram.{u, v}) {m n : ℕ} (hmn : m ≤ n)
    (p : B.RootPath n) : B.cylinder p ⊆ B.cylinder (p.take m hmn) :=
  fun x hx ↦ by rw [mem_cylinder_iff] at hx ⊢; rw [← hx, x.prefixPath_take hmn]
theorem cylinder_inter_eq_of_take_eq (B : GenBratteliDiagram.{u, v}) {m n : ℕ} (hmn : m ≤ n)
    {q : B.RootPath m} {p : B.RootPath n} (h : p.take m hmn = q) :
    B.cylinder q ∩ B.cylinder p = B.cylinder p :=
  inter_eq_right.2 (h ▸ B.cylinder_subset_cylinder_take hmn p)
theorem cylinder_inter_eq_empty_of_take_ne (B : GenBratteliDiagram.{u, v}) {m n : ℕ} (hmn : m ≤ n)
    {q : B.RootPath m} {p : B.RootPath n} (h : p.take m hmn ≠ q) :
    B.cylinder q ∩ B.cylinder p = ∅ :=
  eq_empty_of_forall_notMem fun x ⟨hxq, hxp⟩ ↦
    h (by rw [← mem_cylinder_iff.1 hxp, x.prefixPath_take hmn, mem_cylinder_iff.1 hxq])
/-- Vertex cylinder `X_v^{(n)} = {x ∈ X_B | x.vert n = v}` at level `n` and vertex `v`. -/
def vertCylinder (B : GenBratteliDiagram.{u, v}) (n : ℕ) (v : B.V) : Set B.PathSpace :=
  {x | x.vert n = v}
theorem vertCylinder_def (B : GenBratteliDiagram.{u, v}) (n : ℕ) (v : B.V) :
    B.vertCylinder n v = {x | x.vert n = v} := rfl
@[simp, grind =] theorem mem_vertCylinder_iff {B : GenBratteliDiagram.{u, v}} {n : ℕ} {v : B.V}
    {x : B.PathSpace} : x ∈ B.vertCylinder n v ↔ x.vert n = v := Iff.rfl
@[simp, grind =] theorem cylinder_nil_eq_vertCylinder_zero (B : GenBratteliDiagram.{u, v})
    (v : B.V) : B.cylinder (RootPath.nil B v) = B.vertCylinder 0 v := by
  ext x; exact ⟨fun h ↦ congrArg RootPath.start h, fun h ↦ RootPath.ext_edge h fun k ↦ Fin.elim0 k⟩
theorem vertCylinder_eq_iUnion_finPath (B : GenBratteliDiagram.{u, v}) (n : ℕ) (v : B.V) :
    B.vertCylinder n v = ⋃ p : B.FinPath n v, B.cylinder p.1 := by
  ext x; simp only [mem_vertCylinder_iff, mem_iUnion, mem_cylinder_iff]
  exact ⟨fun hx ↦ ⟨⟨x.prefixPath n, (x.prefixPath_target n).trans hx⟩, rfl⟩,
    fun ⟨p, hp⟩ ↦ (x.prefixPath_target n).symm.trans (hp ▸ p.2)⟩
theorem nonempty_vertCylinder (B : GenBratteliDiagram.{u, v}) (n : ℕ) (v : B.V) :
    (B.vertCylinder n v).Nonempty := by
  obtain ⟨p⟩ := B.instNonemptyFinPath n v; obtain ⟨x, hx⟩ := B.nonempty_cylinder p.1
  exact ⟨x, by rw [mem_vertCylinder_iff, ← x.prefixPath_target n, mem_cylinder_iff.1 hx, p.2]⟩
theorem pairwise_disjoint_vertCylinder (B : GenBratteliDiagram.{u, v}) (n : ℕ) :
    Pairwise (Disjoint on B.vertCylinder n) := fun _ _ hne ↦
  disjoint_left.2 fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
theorem iUnion_vertCylinder_eq_univ (B : GenBratteliDiagram.{u, v}) (n : ℕ) :
    (⋃ v : B.V, B.vertCylinder n v) = univ := eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨x.vert n, rfl⟩
theorem iUnion_cylinder_nil (B : GenBratteliDiagram.{u, v}) :
    (⋃ v : B.V, B.cylinder (RootPath.nil B v)) = univ := by
  simp_rw [cylinder_nil_eq_vertCylinder_zero]; exact B.iUnion_vertCylinder_eq_univ 0
/-- Ultrametric `MetricSpace` structure on `B.PathSpace` with `dist x y = (1 / 2) ^ N`. -/
@[instance_reducible]
noncomputable instance instMetricSpacePathSpace (B : GenBratteliDiagram.{u, v}) :
    MetricSpace B.PathSpace :=
  let _ : TopologicalSpace B.PathSpace :=
    TopologicalSpace.induced PathSpace.edge (@Pi.topologicalSpace ℕ B.E fun _ ↦ ⊥)
  let _ (n : ℕ) : TopologicalSpace (B.E n) := ⊥; let _ (n : ℕ) : DiscreteTopology (B.E n) := ⟨rfl⟩
  let _ : MetricSpace (∀ n : ℕ, B.E n) := PiNat.metricSpace
  (⟨⟨rfl⟩, PathSpace.edge_injective⟩ :
    Topology.IsEmbedding (PathSpace.edge : B.PathSpace → ∀ n, B.E n)).comapMetricSpace
    PathSpace.edge
theorem topologicalSpace_eq_induced (B : GenBratteliDiagram.{u, v}) :
    (inferInstance : TopologicalSpace B.PathSpace) =
      TopologicalSpace.induced PathSpace.edge (@Pi.topologicalSpace ℕ B.E fun _ ↦ ⊥) := rfl
/-- `PathSpace.edge` is a closed embedding into `∀ n, B.E n` with discrete coordinates. -/
theorem isClosedEmbedding_edge (B : GenBratteliDiagram.{u, v}) :
    @Topology.IsClosedEmbedding _ _ inferInstance
      (@Pi.topologicalSpace ℕ B.E fun _ ↦ ⊥) (PathSpace.edge : B.PathSpace → ∀ n, B.E n) := by
  let _ (n : ℕ) : TopologicalSpace (B.E n) := ⊥; have _ (n : ℕ) : DiscreteTopology (B.E n) := ⟨rfl⟩
  refine ⟨⟨⟨rfl⟩, PathSpace.edge_injective⟩, ?_⟩
  have hrange : range (PathSpace.edge (B := B)) =
      ⋂ n : ℕ, (fun y : ∀ k, B.E k ↦ (y n, y (n + 1))) ⁻¹'
        {q : B.E n × B.E (n + 1) | B.r n q.1 = B.s (n + 1) q.2} := by
    ext y; simp only [mem_range, mem_iInter, mem_preimage, mem_ofPred_eq]
    exact ⟨fun ⟨x, hx⟩ n ↦ hx ▸ x.tgt_eq_src n, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  rw [hrange]; exact isClosed_iInter fun n ↦
    (isClosed_discrete _).preimage ((continuous_apply n).prodMk (continuous_apply (n + 1)))
private lemma continuous_edge_apply (B : GenBratteliDiagram.{u, v}) (n : ℕ) :
    @Continuous _ _ inferInstance ⊥ (fun x : B.PathSpace ↦ x.edge n) := by
  let _ (k : ℕ) : TopologicalSpace (B.E k) := ⊥
  exact (continuous_apply n).comp B.isClosedEmbedding_edge.continuous
theorem dist_eq_ite (B : GenBratteliDiagram.{u, v}) (x y : B.PathSpace) :
    dist x y = let _ := Classical.propDecidable
      if x ≠ y then (1 / 2 : ℝ) ^ PiNat.firstDiff x.edge y.edge else 0 := by
  classical
  change (if x.edge ≠ y.edge then (1 / 2 : ℝ) ^ PiNat.firstDiff x.edge y.edge else 0) = _
  simp [PathSpace.edge_injective.ne_iff]
theorem dist_eq_of_ne {B : GenBratteliDiagram.{u, v}} {x y : B.PathSpace} (h : x ≠ y) :
    dist x y = (1 / 2 : ℝ) ^ PiNat.firstDiff x.edge y.edge := by
  classical rw [B.dist_eq_ite x y]; split_ifs; rfl
theorem dist_triangle_nonarch (B : GenBratteliDiagram.{u, v}) (x y z : B.PathSpace) :
    dist x z ≤ max (dist x y) (dist y z) := by
  let _ := PiNat.dist (E := B.E); exact PiNat.dist_triangle_nonarch x.edge y.edge z.edge
theorem dist_le_one (B : GenBratteliDiagram.{u, v}) (x y : B.PathSpace) : dist x y ≤ 1 := by
  let _ := PiNat.dist (E := B.E); exact PiNat.dist_le_one x.edge y.edge
theorem mem_cylinder_iff_dist_le {B : GenBratteliDiagram.{u, v}} {x y : B.PathSpace} {n : ℕ}
    (hn : 0 < n) : y ∈ B.cylinder (x.prefixPath n) ↔ dist y x ≤ (1 / 2 : ℝ) ^ n := by
  let _ := PiNat.dist (E := B.E)
  have hiff : y ∈ B.cylinder (x.prefixPath n) ↔ ∀ i < n, y.edge i = x.edge i := by
    rw [mem_cylinder_iff]
    exact ⟨fun h i hi ↦ congrArg (fun r : B.RootPath n ↦ r.edge ⟨i, hi⟩) h,
      fun h ↦ RootPath.ext_edge_of_pos hn fun k ↦ h k.1 k.2⟩
  rw [hiff]; exact PiNat.mem_cylinder_iff_dist_le
theorem dist_lt_iff_mem_cylinder {B : GenBratteliDiagram.{u, v}} {x y : B.PathSpace} {n : ℕ} :
    dist x y < (1 / 2 : ℝ) ^ n ↔ y ∈ B.cylinder (x.prefixPath (n + 1)) := by
  constructor
  · intro h; rw [mem_cylinder_iff_dist_le (Nat.zero_lt_succ n), dist_comm]
    rcases eq_or_ne x y with rfl | hne; · simp
    rw [dist_eq_of_ne hne] at h ⊢
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) <| by
      by_contra! hle
      exact h.not_ge (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_succ_iff.1 hle))
  · intro hy; rw [mem_cylinder_iff_dist_le (Nat.zero_lt_succ n), dist_comm] at hy
    exact hy.trans_lt (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self n))

/-- Every cylinder set `B.cylinder p` is clopen in `B.PathSpace`. -/
theorem isClopen_cylinder (B : GenBratteliDiagram.{u, v}) {n : ℕ} (p : B.RootPath n) :
    IsClopen (B.cylinder p) := by
  let _ (k : ℕ) : TopologicalSpace (B.E k) := ⊥; have _ (k : ℕ) : DiscreteTopology (B.E k) := ⟨rfl⟩
  have heq : B.cylinder p =
      ((fun x : B.PathSpace ↦ x.edge 0) ⁻¹' {e : B.E 0 | B.s 0 e = p.start}) ∩
        ⋂ k : Fin n, (fun x : B.PathSpace ↦ x.edge k.1) ⁻¹' {p.edge k} := by
    ext x; simp only [mem_cylinder_iff, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_iInter,
      mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨hx ▸ rfl, fun k ↦ hx ▸ rfl⟩, fun ⟨hs, he⟩ ↦ RootPath.ext_edge hs he⟩
  rw [heq]; exact ((isClopen_discrete _).preimage (continuous_edge_apply B 0)).inter
    (isClopen_iInter_of_finite fun k ↦ (isClopen_discrete _).preimage (continuous_edge_apply B k.1))
/-- Every vertex cylinder `B.vertCylinder n v` is clopen in `B.PathSpace`. -/
theorem isClopen_vertCylinder (B : GenBratteliDiagram.{u, v}) (n : ℕ) (v : B.V) :
    IsClopen (B.vertCylinder n v) := by
  rw [B.vertCylinder_eq_iUnion_finPath n v]
  exact isClopen_iUnion_of_finite fun p ↦ B.isClopen_cylinder p.1

/-- Prefix cylinders `B.cylinder (x.prefixPath n)` form a neighborhood basis of `x`. -/
theorem hasBasis_nhds_cylinder (B : GenBratteliDiagram.{u, v}) (x : B.PathSpace) :
    (𝓝 x).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ B.cylinder (x.prefixPath n)) := by
  rw [Filter.hasBasis_iff]; intro U; rw [Metric.mem_nhds_iff]; constructor
  · rintro ⟨ε, hε, hU⟩; obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
    refine ⟨n + 1, trivial, fun y hy ↦ hU ?_⟩
    rw [Metric.mem_ball, dist_comm]; exact (B.dist_lt_iff_mem_cylinder.2 hy).trans hn
  · rintro ⟨n, -, hn⟩; refine ⟨(1 / 2 : ℝ) ^ n, pow_pos (by norm_num) n, fun y hy ↦ hn ?_⟩
    rw [Metric.mem_ball, dist_comm] at hy
    exact B.cylinder_subset_cylinder_take (Nat.le_succ n) (x.prefixPath (n + 1))
      (B.dist_lt_iff_mem_cylinder.1 hy)
/-- Every singleton `{x}` is the countable intersection of its prefix cylinders. -/
theorem iInter_cylinder_prefixPath (B : GenBratteliDiagram.{u, v}) (x : B.PathSpace) :
    (⋂ n : ℕ, B.cylinder (x.prefixPath n)) = {x} := by
  ext y; simp only [mem_iInter, mem_cylinder_iff, mem_singleton_iff]
  exact ⟨fun h ↦ PathSpace.ext_edge fun k ↦
    congrArg (fun r : B.RootPath (k + 1) ↦ r.edge (Fin.last k)) (h (k + 1)),
    fun hy n ↦ hy ▸ rfl⟩
theorem isOpen_iff_forall_exists_cylinder (B : GenBratteliDiagram.{u, v}) {U : Set B.PathSpace} :
    IsOpen U ↔ ∀ x ∈ U, ∃ n : ℕ, B.cylinder (x.prefixPath n) ⊆ U := by
  rw [isOpen_iff_mem_nhds]
  exact forall₂_congr fun x _ ↦ by simpa using (B.hasBasis_nhds_cylinder x).mem_iff
/-- The collection of all cylinder sets forms a topological basis for `B.PathSpace`. -/
theorem isTopologicalBasis_cylinder (B : GenBratteliDiagram.{u, v}) :
    TopologicalSpace.IsTopologicalBasis
      {S : Set B.PathSpace | ∃ (n : ℕ) (p : B.RootPath n), S = B.cylinder p} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun _ ⟨_, p, hp⟩ ↦ hp ▸ (B.isClopen_cylinder p).isOpen) fun x U hx hU ↦ ?_
  obtain ⟨n, hn⟩ := (B.isOpen_iff_forall_exists_cylinder.1 hU) x hx
  exact ⟨B.cylinder (x.prefixPath n), ⟨n, x.prefixPath n, rfl⟩, rfl, hn⟩
theorem dense_iff_forall_cylinder (B : GenBratteliDiagram.{u, v}) {S : Set B.PathSpace} :
    Dense S ↔ ∀ (n : ℕ) (p : B.RootPath n), (S ∩ B.cylinder p).Nonempty := by
  rw [dense_iff_inter_open]
  refine ⟨fun hd n p ↦ inter_comm S _ ▸
    hd (B.cylinder p) (B.isClopen_cylinder p).isOpen (B.nonempty_cylinder p), fun h U hUo ⟨x, hx⟩ ↦
      let ⟨n, hnU⟩ := (B.isOpen_iff_forall_exists_cylinder.1 hUo) x hx
      let ⟨y, hyS, hyC⟩ := h n (x.prefixPath n); ⟨y, hnU hyC, hyS⟩⟩

instance instTotallyDisconnectedSpacePathSpace (B : GenBratteliDiagram.{u, v}) :
    TotallyDisconnectedSpace B.PathSpace := by
  let _ (n : ℕ) : TopologicalSpace (B.E n) := ⊥; have _ (n : ℕ) : DiscreteTopology (B.E n) := ⟨rfl⟩
  exact B.isClosedEmbedding_edge.isEmbedding.isTotallyDisconnected_range.1
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
instance instZeroDimensionalSpacePathSpace (B : GenBratteliDiagram.{u, v}) :
    ZeroDimensionalSpace B.PathSpace :=
  ZeroDimensionalSpace.of_hasBasis fun x ↦ ⟨ℕ, fun _ ↦ True, fun n ↦ B.cylinder (x.prefixPath n),
    fun n _ ↦ B.isClopen_cylinder (x.prefixPath n), B.hasBasis_nhds_cylinder x⟩
instance instSecondCountableTopologyPathSpace (B : GenBratteliDiagram.{u, v}) :
    SecondCountableTopology B.PathSpace := by
  let _ (n : ℕ) : TopologicalSpace (B.E n) := ⊥; have _ (n : ℕ) : DiscreteTopology (B.E n) := ⟨rfl⟩
  have _ (n : ℕ) : SecondCountableTopology (B.E n) :=
    DiscreteTopology.secondCountableTopology_of_countable
  exact B.isClosedEmbedding_edge.isEmbedding.isInducing.secondCountableTopology
instance instCompleteSpacePathSpace (B : GenBratteliDiagram.{u, v}) :
    CompleteSpace B.PathSpace := by
  let _ (n : ℕ) : TopologicalSpace (B.E n) := ⊥; have _ (n : ℕ) : DiscreteTopology (B.E n) := ⟨rfl⟩
  let _ : MetricSpace (∀ n : ℕ, B.E n) := PiNat.metricSpace
  have _ : CompleteSpace (∀ n : ℕ, B.E n) := PiNat.completeSpace
  have hisom : Isometry (PathSpace.edge : B.PathSpace → ∀ n : ℕ, B.E n) :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  rw [@completeSpace_iff_isComplete_range B.PathSpace (∀ n : ℕ, B.E n) _ _
    PathSpace.edge hisom.isUniformInducing]
  exact B.isClosedEmbedding_edge.isClosed_range.isComplete
instance instPolishSpacePathSpace (B : GenBratteliDiagram.{u, v}) : PolishSpace B.PathSpace := by
  let _ (n : ℕ) : TopologicalSpace (B.E n) := ⊥; have _ (n : ℕ) : DiscreteTopology (B.E n) := ⟨rfl⟩
  let _ : MetricSpace (∀ n : ℕ, B.E n) := PiNat.metricSpace
  have _ : CompleteSpace (∀ n : ℕ, B.E n) := PiNat.completeSpace
  have _ (n : ℕ) : SecondCountableTopology (B.E n) :=
    DiscreteTopology.secondCountableTopology_of_countable
  have _ : PolishSpace (∀ n : ℕ, B.E n) := inferInstance
  exact B.isClosedEmbedding_edge.polishSpace

noncomputable instance instMeasurableSpacePathSpace (B : GenBratteliDiagram.{u, v}) :
    MeasurableSpace B.PathSpace := borel B.PathSpace
instance instBorelSpacePathSpace (B : GenBratteliDiagram.{u, v}) : BorelSpace B.PathSpace := ⟨rfl⟩
@[measurability] theorem measurableSet_cylinder (B : GenBratteliDiagram.{u, v}) {n : ℕ}
    (p : B.RootPath n) : MeasurableSet (B.cylinder p) :=
  (B.isClopen_cylinder p).isOpen.measurableSet
@[measurability] theorem measurableSet_vertCylinder (B : GenBratteliDiagram.{u, v}) (n : ℕ)
    (v : B.V) : MeasurableSet (B.vertCylinder n v) :=
  (B.isClopen_vertCylinder n v).isOpen.measurableSet

/-- The `π`-system of cylinder sets together with `∅`, generating the Borel `σ`-algebra. -/
def cylinderPiSystem (B : GenBratteliDiagram.{u, v}) : Set (Set B.PathSpace) :=
  {∅} ∪ {S | ∃ (m : ℕ) (r : B.RootPath m), S = B.cylinder r}
theorem isPiSystem_cylinderPiSystem (B : GenBratteliDiagram.{u, v}) :
    IsPiSystem B.cylinderPiSystem := by
  rintro S₁ (rfl | ⟨m₁, r₁, rfl⟩) S₂ (rfl | ⟨m₂, r₂, rfl⟩) _
  · exact Or.inl (empty_inter _)
  · exact Or.inl (empty_inter _)
  · exact Or.inl (inter_empty _)
  · rcases le_total m₁ m₂ with hle | hle
    · by_cases h : r₂.take m₁ hle = r₁
      · rw [B.cylinder_inter_eq_of_take_eq hle h]; exact Or.inr ⟨m₂, r₂, rfl⟩
      · rw [B.cylinder_inter_eq_empty_of_take_ne hle h]; exact Or.inl rfl
    · rw [inter_comm]; by_cases h : r₁.take m₂ hle = r₂
      · rw [B.cylinder_inter_eq_of_take_eq hle h]; exact Or.inr ⟨m₁, r₁, rfl⟩
      · rw [B.cylinder_inter_eq_empty_of_take_ne hle h]; exact Or.inl rfl
theorem borel_eq_generateFrom_cylinderPiSystem (B : GenBratteliDiagram.{u, v}) :
    (inferInstance : MeasurableSpace B.PathSpace) =
      MeasurableSpace.generateFrom B.cylinderPiSystem := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · change borel B.PathSpace ≤ MeasurableSpace.generateFrom B.cylinderPiSystem
    refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    let Idx := {mr : Σ m : ℕ, B.RootPath m // B.cylinder mr.2 ⊆ U}
    have hUeq : U = ⋃ mr : Idx, B.cylinder mr.1.2 :=
      Subset.antisymm (fun x hx ↦ let ⟨n, hn⟩ := (B.isOpen_iff_forall_exists_cylinder.1 hU) x hx
        mem_iUnion.2 ⟨⟨⟨n, x.prefixPath n⟩, hn⟩, rfl⟩) (iUnion_subset fun mr ↦ mr.2)
    rw [hUeq]; exact @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom B.cylinderPiSystem) _ _
      fun mr ↦ MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨mr.1.1, mr.1.2, rfl⟩)
  · rintro S (rfl | ⟨m, r, rfl⟩); exacts [MeasurableSet.empty, B.measurableSet_cylinder r]

private def reachSet (B : GenBratteliDiagram.{u, v}) (v : B.V) : ℕ → Set B.V
  | 0 => {v} | n + 1 => ⋃ w ∈ reachSet B v n, {u : B.V | ∃ e : B.E n, B.s n e = w ∧ B.r n e = u}
private lemma finite_reachSet (B : GenBratteliDiagram.{u, v})
    (hfin : ∀ (n : ℕ) (w : B.V), Finite (B.outEdges n w)) (v : B.V) :
    ∀ n : ℕ, (B.reachSet v n).Finite
  | 0 => finite_singleton v
  | n + 1 => by
    refine (finite_reachSet B hfin v n).biUnion fun w _ ↦ ?_
    have heq : {u : B.V | ∃ e : B.E n, B.s n e = w ∧ B.r n e = u} =
        range (fun e : B.outEdges n w ↦ B.r n e.1) := by
      ext u; simp only [mem_ofPred_eq, mem_range, Subtype.exists]
      exact ⟨fun ⟨e, hs, hr⟩ ↦ ⟨e, hs, hr⟩, fun ⟨e, hs, hr⟩ ↦ ⟨e, hs, hr⟩⟩
    rw [heq]; have _ : Finite (B.outEdges n w) := hfin n w; exact finite_range _
private lemma mem_reachSet_vert (B : GenBratteliDiagram.{u, v}) {x : B.PathSpace} {v : B.V}
    (hx : x.vert 0 = v) : ∀ n : ℕ, x.vert n ∈ B.reachSet v n
  | 0 => hx ▸ mem_singleton v
  | n + 1 => mem_biUnion (mem_reachSet_vert B hx n) ⟨x.edge n, x.src_edge n, rfl⟩

/-- If every vertex has finitely many outgoing edges at every level, `B.PathSpace` is locally
compact. -/
theorem locallyCompactSpace_of_finite_outEdges (B : GenBratteliDiagram.{u, v})
    (hfin : ∀ (n : ℕ) (w : B.V), Finite (B.outEdges n w)) : LocallyCompactSpace B.PathSpace := by
  refine LocallyCompactSpace.of_hasBasis B.hasBasis_nhds_cylinder fun x n _ ↦ ?_
  let _ (k : ℕ) : TopologicalSpace (B.E k) := ⊥; let v := x.vert 0
  let edgeSet : ∀ k : ℕ, Set (B.E k) := fun k ↦ {e : B.E k | B.s k e ∈ B.reachSet v k}
  have hedgeFin : ∀ k : ℕ, (edgeSet k).Finite := fun k ↦ by
    have heq : edgeSet k = ⋃ w ∈ B.reachSet v k, {e : B.E k | B.s k e = w} := by
      ext e; simp [edgeSet]
    rw [heq]; refine (finite_reachSet B hfin v k).biUnion fun w _ ↦ ?_
    have _ : Finite (B.outEdges k w) := hfin k w; exact Set.toFinite _
  have himg : PathSpace.edge '' B.vertCylinder 0 v = range PathSpace.edge ∩ univ.pi edgeSet :=
    Subset.antisymm (fun _ ⟨y, hy, hyr⟩ ↦ hyr ▸ ⟨mem_range_self y, fun k _ ↦ by
        change B.s k (y.edge k) ∈ B.reachSet v k
        rw [y.src_edge k]; exact mem_reachSet_vert B hy k⟩)
      fun _ ⟨⟨y, hyr⟩, hy⟩ ↦ ⟨y, mem_singleton_iff.1 (by
        have h0 := hy 0 (mem_univ 0); rw [← hyr] at h0; exact h0), hyr⟩
  have hK : IsCompact (B.vertCylinder 0 v) := by
    rw [B.isClosedEmbedding_edge.isEmbedding.isCompact_iff, himg]
    exact (isCompact_univ_pi fun k ↦ (hedgeFin k).isCompact).inter_left
      B.isClosedEmbedding_edge.isClosed_range
  exact hK.of_isClosed_subset (B.isClopen_cylinder (x.prefixPath n)).isClosed fun y hy ↦ by
    rw [mem_vertCylinder_iff, ← y.prefixPath_start n, mem_cylinder_iff.1 hy]; rfl
/-- When the vertex set is infinite, `B.PathSpace` is not compact. -/
theorem not_compactSpace_of_infinite_V (B : GenBratteliDiagram.{u, v}) [Infinite B.V] :
    ¬ CompactSpace B.PathSpace := by
  intro hcomp
  obtain ⟨S, hS⟩ := hcomp.isCompact_univ.elim_finite_subcover (fun v : B.V ↦ B.vertCylinder 0 v)
    (fun v ↦ (B.isClopen_vertCylinder 0 v).isOpen) (by rw [B.iUnion_vertCylinder_eq_univ 0])
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset S; obtain ⟨x, hx⟩ := B.nonempty_vertCylinder 0 v
  have hsub := hS (mem_univ x); simp only [mem_iUnion, exists_prop] at hsub
  obtain ⟨w, hwS, hxw⟩ := hsub; exact hv ((hx.symm.trans hxw) ▸ hwS)
/-- `B.PathSpace` has no isolated points when every vertex has at least two outgoing edges. -/
theorem neBot_nhdsWithin_compl_of_forall_nontrivial_outEdges (B : GenBratteliDiagram.{u, v})
    (hnt : ∀ (n : ℕ) (w : B.V), Nontrivial (B.outEdges n w)) (x : B.PathSpace) :
    (𝓝[≠] x).NeBot := by
  rw [nhdsWithin_neBot]; intro t ht; obtain ⟨n, -, hn⟩ := (B.hasBasis_nhds_cylinder x).mem_iff.1 ht
  have _ : Nontrivial (B.outEdges n (x.vert n)) := hnt n (x.vert n)
  obtain ⟨e, he⟩ := exists_ne (⟨x.edge n, x.src_edge n⟩ : B.outEdges n (x.vert n))
  let p := (x.prefixPath n).snoc e.1 (by rw [x.prefixPath_target, e.2])
  refine ⟨p.extend, hn ?_, fun hyx ↦ he (Subtype.ext ?_)⟩
  · rw [mem_cylinder_iff, ← p.extend.prefixPath_take (Nat.le_succ n), RootPath.extend_prefixPath]
    exact RootPath.init_snoc _ _ _
  · have hyn : p.extend.edge n = e.1 :=
      (congrArg (fun r : B.RootPath (n + 1) ↦ r.edge (Fin.last n)) p.extend_prefixPath).trans
        (RootPath.snoc_edge_last _ _ _)
    rw [← hyn, hyx]
/-- `B.PathSpace` has no isolated points whenever `1 < Nat.card (B.outEdges n w)`. -/
theorem neBot_nhdsWithin_compl_of_one_lt_card_outEdges (B : GenBratteliDiagram.{u, v})
    (hcard : ∀ (n : ℕ) (w : B.V), 1 < Nat.card (B.outEdges n w)) (x : B.PathSpace) :
    (𝓝[≠] x).NeBot :=
  B.neBot_nhdsWithin_compl_of_forall_nontrivial_outEdges (fun n w ↦ by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact (hcard n w).not_ge (Finite.card_le_one_iff_subsingleton.2 hsub)) x
end CylindersTopologyAndMetric

/-! ### 4. Reachability, irreducibility, tail equivalence, and periodicity -/

section ReachabilityAndTail
/-- Downward directed reachability from vertex `v` at level `m` to vertex `w` at level `n`. -/
inductive Reaches (B : GenBratteliDiagram.{u, v}) : ℕ → ℕ → B.V → B.V → Prop where
  | refl {n : ℕ} (v : B.V) : B.Reaches n n v v
  | step {m n : ℕ} {v u : B.V} (h : B.Reaches m n v u) (e : B.E n)
      (he : B.s n e = u) : B.Reaches m (n + 1) v (B.r n e)
variable (B : GenBratteliDiagram.{u, v})
theorem Reaches.le {B : GenBratteliDiagram.{u, v}} {m n : ℕ} {v w : B.V}
    (h : B.Reaches m n v w) : m ≤ n := by
  induction h with | refl => exact le_rfl | step _ _ _ ih => exact Nat.le_succ_of_le ih
theorem Reaches.trans {B : GenBratteliDiagram.{u, v}} {k m n : ℕ} {u v w : B.V}
    (h₁ : B.Reaches k m u v) (h₂ : B.Reaches m n v w) : B.Reaches k n u w := by
  induction h₂ with | refl => exact h₁ | step _ e he ih => exact (ih h₁).step e he
theorem exists_reaches_of_le {m n : ℕ} (hmn : m ≤ n) (v : B.V) : ∃ w : B.V, B.Reaches m n v w := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨v, .refl v⟩
  | succ k _ ih =>
    obtain ⟨u, hu⟩ := ih; obtain ⟨e, he⟩ := B.surjective_s k u; exact ⟨B.r k e, hu.step e he⟩
theorem Reaches.exists_finPath_take_eq {B : GenBratteliDiagram.{u, v}} {m n : ℕ} {v w : B.V}
    (h : B.Reaches m n v w) (p : B.FinPath m v) :
    ∃ q : B.FinPath n w, q.1.take m h.le = p.1 := by
  induction h with
  | refl => exact ⟨p, p.1.take_self⟩
  | step h' e he ih =>
    obtain ⟨q, hq⟩ := ih p; have hqt : q.1.target = B.s _ e := q.2.trans he.symm
    exact ⟨⟨q.1.snoc e hqt, RootPath.snoc_target q.1 e hqt⟩,
      (RootPath.take_snoc_of_le h'.le q.1 e hqt).trans hq⟩
theorem RootPath.reaches_take_target {B : GenBratteliDiagram.{u, v}} :
    ∀ {n : ℕ} (r : B.RootPath n) {m : ℕ} (hmn : m ≤ n), B.Reaches m n (r.take m hmn).target r.target
  | 0, r, m, hmn => by
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn; rw [r.take_self]; exact .refl _
  | k + 1, r, m, hmn => by
    by_cases hm : m = k + 1
    · subst hm; rw [r.take_self]; exact .refl _
    · have hmk : m ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hmn hm)
      have hih := r.init.reaches_take_target hmk; rw [r.init_take hmk] at hih
      exact hih.step (r.edge (Fin.last k)) r.init_target.symm
theorem reaches_iff_exists_finPath {m n : ℕ} {v w : B.V} :
    B.Reaches m n v w ↔
      ∃ (hmn : m ≤ n) (p : B.FinPath m v) (q : B.FinPath n w), q.1.take m hmn = p.1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hmn, p, q, hq⟩ ↦ ?_⟩
  · obtain ⟨p⟩ := B.instNonemptyFinPath m v; obtain ⟨q, hq⟩ := h.exists_finPath_take_eq p
    exact ⟨h.le, p, q, hq⟩
  · have hr := q.1.reaches_take_target hmn; rwa [hq, p.2, q.2] at hr
/-- Irreducibility: every vertex `w` at level `n` reaches every `v` at some level `m > n`. -/
def IsIrreducible : Prop := ∀ (n : ℕ) (w v : B.V), ∃ m > n, B.Reaches n m w v
theorem isIrreducible_def :
    B.IsIrreducible = ∀ (n : ℕ) (w v : B.V), ∃ m > n, B.Reaches n m w v := rfl
@[simp, grind =] theorem isIrreducible_iff :
    B.IsIrreducible ↔ ∀ (n : ℕ) (w v : B.V), ∃ m > n, B.Reaches n m w v := Iff.rfl
/-- Tail equivalence relation on `B.PathSpace`. -/
def tailSetoid : Setoid B.PathSpace where
  r x y := ∃ N : ℕ, ∀ n ≥ N, x.edge n = y.edge n
  iseqv :=
    { refl := fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩, symm := fun ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ (hN n hn).symm⟩
      trans := fun ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦ ⟨max N₁ N₂, fun n hn ↦
        (h₁ n ((le_max_left _ _).trans hn)).trans (h₂ n ((le_max_right _ _).trans hn))⟩ }
@[simp, grind =] theorem tailSetoid_iff {x y : B.PathSpace} :
    B.tailSetoid x y ↔ ∃ N : ℕ, ∀ n ≥ N, x.edge n = y.edge n := Iff.rfl
theorem tailSetoid_replacePrefix (x : B.PathSpace) {n : ℕ} (p : B.FinPath n (x.vert n)) :
    B.tailSetoid x (x.replacePrefix p) := ⟨n, fun _ hk ↦ (x.replacePrefix_edge_of_ge p hk).symm⟩
/-- Tail-equivalence orbit `[x]_R = {y ∈ X_B | (x, y) ∈ R}` of an infinite path `x`. -/
def tailOrbit (x : B.PathSpace) : Set B.PathSpace := {y | B.tailSetoid x y}
theorem tailOrbit_def (x : B.PathSpace) : B.tailOrbit x = {y | B.tailSetoid x y} := rfl
@[simp, grind =] theorem mem_tailOrbit_iff {x y : B.PathSpace} :
    y ∈ B.tailOrbit x ↔ B.tailSetoid x y := Iff.rfl
theorem self_mem_tailOrbit (x : B.PathSpace) : x ∈ B.tailOrbit x := B.tailSetoid.refl x
theorem countable_tailOrbit (x : B.PathSpace) : (B.tailOrbit x).Countable := by
  have heq : B.tailOrbit x =
      ⋃ n : ℕ, range (fun p : B.FinPath n (x.vert n) ↦ x.replacePrefix p) := by
    ext y; simp only [mem_tailOrbit_iff, tailSetoid_iff, mem_iUnion, mem_range]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, p, hp⟩ ↦ hp ▸ B.tailSetoid_replacePrefix x p⟩
    have hv : y.vert n = x.vert n := by rw [← y.src_edge n, ← hn n le_rfl, x.src_edge n]
    let py : B.FinPath n (x.vert n) := ⟨y.prefixPath n, (y.prefixPath_target n).trans hv⟩
    exact ⟨n, py, PathSpace.ext_edge fun k ↦ if hk : k < n then x.replacePrefix_edge_of_lt py hk
      else by rw [x.replacePrefix_edge_of_ge py (Nat.le_of_not_lt hk), hn k (Nat.le_of_not_lt hk)]⟩
  rw [heq]; exact countable_iUnion fun _ ↦ countable_range _
/-- `B.tailSetoid` is a countable Borel equivalence relation on `B.PathSpace`. -/
instance instIsCountableBorelTailSetoid : B.tailSetoid.IsCountableBorel where
  measurableSet_graph := by
    let _ (k : ℕ) : TopologicalSpace (B.E k) := ⊥
    have _ (k : ℕ) : DiscreteTopology (B.E k) := ⟨rfl⟩
    have heq : {q : B.PathSpace × B.PathSpace | B.tailSetoid q.1 q.2} = ⋃ N : ℕ, ⋂ n : ℕ,
        ⋂ (_ : N ≤ n), ⋃ e : B.E n, {x | x.edge n = e} ×ˢ {x | x.edge n = e} := by
      ext ⟨x, y⟩; simp only [mem_ofPred_eq, tailSetoid_iff, mem_iUnion, mem_iInter, mem_prod]
      exact ⟨fun ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ ⟨x.edge n, rfl, (hN n hn).symm⟩⟩,
        fun ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ let ⟨e, hx, hy⟩ := hN n hn; hx.trans hy.symm⟩⟩
    rw [heq]; refine MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun e ↦ ?_
    have ho : IsOpen {x : B.PathSpace | x.edge n = e} :=
      (isOpen_discrete ({e} : Set (B.E n))).preimage (continuous_edge_apply B n)
    exact ho.measurableSet.prod ho.measurableSet
  countable_equivClass := B.countable_tailOrbit
/-- A path `x` is periodic if its tail-equivalence class is finite. -/
def IsPeriodic (x : B.PathSpace) : Prop := (B.tailOrbit x).Finite
theorem isPeriodic_def (x : B.PathSpace) : B.IsPeriodic x = (B.tailOrbit x).Finite := rfl
@[simp, grind =] theorem isPeriodic_iff {x : B.PathSpace} :
    B.IsPeriodic x ↔ (B.tailOrbit x).Finite := Iff.rfl
/-- A generalized Bratteli diagram is aperiodic if no path has a finite tail orbit. -/
def IsAperiodic : Prop := ∀ x : B.PathSpace, ¬ B.IsPeriodic x
theorem isAperiodic_def : B.IsAperiodic = ∀ x : B.PathSpace, ¬ B.IsPeriodic x := rfl
@[simp, grind =] theorem isAperiodic_iff :
    B.IsAperiodic ↔ ∀ x : B.PathSpace, (B.tailOrbit x).Infinite := Iff.rfl
/-- If every vertex at every level has at least two incoming edges, `B` is aperiodic. -/
theorem isAperiodic_of_forall_nontrivial_inEdges
    (hnt : ∀ (n : ℕ) (v : B.V), Nontrivial (B.inEdges n v)) : B.IsAperiodic := by
  intro x
  choose f hf using fun n : ℕ ↦
    let _ : Nontrivial (B.inEdges n (x.vert (n + 1))) := hnt n (x.vert (n + 1))
    exists_ne (⟨x.edge n, x.tgt_edge n⟩ : B.inEdges n (x.vert (n + 1)))
  let y : ℕ → B.PathSpace := fun N ↦
    let q : B.FinPath N (B.s N (f N).1) := Classical.choice (B.instNonemptyFinPath N _)
    x.replacePrefix ⟨q.1.snoc (f N).1 q.2, (RootPath.snoc_target _ _ q.2).trans (f N).2⟩
  refine Set.infinite_of_injective_forall_mem (f := y) (fun M N hMN ↦ ?_) fun N ↦
    B.tailSetoid_replacePrefix x _
  by_contra hne; wlog hlt : M < N generalizing M N
  · exact this N M hMN.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  have h1 : (y M).edge N = x.edge N := PathSpace.replacePrefix_edge_of_ge x _ hlt
  have h2 : (y N).edge N = (f N).1 := by
    dsimp only [y]; rw [PathSpace.replacePrefix_edge_of_lt x _ (Nat.lt_succ_self N)]
    exact RootPath.snoc_edge_last _ (f N).1 (Classical.choice (B.instNonemptyFinPath N _)).2
  exact (hf N) <| Subtype.ext
    ((h1.symm.trans (congrArg (fun z : B.PathSpace ↦ z.edge N) hMN)).trans h2).symm
end ReachabilityAndTail
end GenBratteliDiagram

/-! ### 5. Stationary Bratteli diagrams, shift, and inverse branches -/

/-- A stationary generalized Bratteli diagram with common vertex type `V` and edge type `E`. -/
structure StationaryGenBratteli : Type (max (u + 1) (v + 1)) where
  /-- Common countable vertex type. -/ V : Type u
  /-- Common countable edge type between consecutive levels. -/ E : Type v
  /-- Countability of `V`. -/ countable_V : Countable V
  /-- Nonemptiness of `V`. -/ nonempty_V : Nonempty V
  /-- Countability of `E`. -/ countable_E : Countable E
  /-- Stationary source map. -/ s : E → V
  /-- Stationary range map. -/ r : E → V
  /-- Finiteness of incoming edges at every vertex. -/
  finite_inEdges : ∀ v : V, Finite {e : E // r e = v}
  /-- Surjectivity of `s`. -/ surjective_s : Surjective s
  /-- Surjectivity of `r`. -/ surjective_r : Surjective r

namespace StationaryGenBratteli
section Basic
variable (B : StationaryGenBratteli.{u, v})

instance instCountableV : Countable B.V := B.countable_V
instance instNonemptyV : Nonempty B.V := B.nonempty_V
instance instCountableE : Countable B.E := B.countable_E
instance instFiniteInEdges (v : B.V) : Finite {e : B.E // B.r e = v} := B.finite_inEdges v

/-- View a stationary generalized Bratteli diagram as a `GenBratteliDiagram`. -/
def toGenBratteliDiagram : GenBratteliDiagram.{u, v} where
  V := B.V; E _ := B.E
  countable_V := B.countable_V; nonempty_V := B.nonempty_V; countable_E _ := B.countable_E
  s _ := B.s; r _ := B.r; finite_inEdges _ := B.finite_inEdges
  surjective_s _ := B.surjective_s; surjective_r _ := B.surjective_r
@[simp] theorem toGenBratteliDiagram_V : B.toGenBratteliDiagram.V = B.V := rfl
@[simp] theorem toGenBratteliDiagram_E (i : ℕ) : B.toGenBratteliDiagram.E i = B.E := rfl
@[simp] theorem toGenBratteliDiagram_s (i : ℕ) : B.toGenBratteliDiagram.s i = B.s := rfl
@[simp] theorem toGenBratteliDiagram_r (i : ℕ) : B.toGenBratteliDiagram.r i = B.r := rfl

private lemma reaches_add_left (d : ℕ) {m k : ℕ} {w v : B.toGenBratteliDiagram.V}
    (h : B.toGenBratteliDiagram.Reaches m k w v) :
    B.toGenBratteliDiagram.Reaches (d + m) (d + k) w v := by
  induction h with | refl => exact .refl _ | step _ e he ih => exact ih.step e he

/-- A stationary diagram is irreducible iff every vertex reaches every other from level `0`. -/
theorem isIrreducible_iff_stationary :
    B.toGenBratteliDiagram.IsIrreducible ↔
      ∀ w v : B.V, ∃ k > 0, B.toGenBratteliDiagram.Reaches 0 k w v :=
  ⟨fun hirr w v ↦ hirr 0 w v, fun h n w v ↦
    let ⟨k, hk, hr⟩ := h w v; ⟨n + k, Nat.lt_add_of_pos_right hk, B.reaches_add_left n hr⟩⟩
end Basic

section ShiftAndBranches
variable (B : StationaryGenBratteli.{u, v})

/-- Prepend edge `e` onto a finite root path `p` with `p.start = B.r e`. -/
def cons (e : B.E) {n : ℕ} (p : B.toGenBratteliDiagram.RootPath n) (hp : p.start = B.r e) :
    B.toGenBratteliDiagram.RootPath (n + 1) where
  start := B.s e; edge := Fin.cons e p.edge; start_eq_src _ := rfl
  tgt_eq_src k hk := by
    cases k with
    | zero => change B.r e = B.s (p.edge ⟨0, Nat.lt_of_succ_lt_succ hk⟩)
              exact hp.symm.trans (p.start_eq_src (Nat.lt_of_succ_lt_succ hk))
    | succ j => exact p.tgt_eq_src j (Nat.lt_of_succ_lt_succ hk)
@[simp, grind =] theorem cons_start (e : B.E) {n : ℕ} (p : B.toGenBratteliDiagram.RootPath n)
    (hp : p.start = B.r e) : (B.cons e p hp).start = B.s e := rfl
@[simp, grind =] theorem cons_edge_zero (e : B.E) {n : ℕ}
    (p : B.toGenBratteliDiagram.RootPath n) (hp : p.start = B.r e) :
    (B.cons e p hp).edge 0 = e := rfl
@[simp, grind =] theorem cons_edge_succ (e : B.E) {n : ℕ}
    (p : B.toGenBratteliDiagram.RootPath n) (hp : p.start = B.r e) (k : Fin n) :
    (B.cons e p hp).edge k.succ = p.edge k := rfl

/-- Drop the initial edge of a nonempty finite root path. -/
def tail {n : ℕ} (p : B.toGenBratteliDiagram.RootPath (n + 1)) :
    B.toGenBratteliDiagram.RootPath n where
  start := B.r (p.edge 0); edge := Fin.tail p.edge
  start_eq_src h0 := p.tgt_eq_src 0 (Nat.succ_lt_succ h0)
  tgt_eq_src k hk := p.tgt_eq_src (k + 1) (Nat.succ_lt_succ hk)
@[simp, grind =] theorem tail_start {n : ℕ} (p : B.toGenBratteliDiagram.RootPath (n + 1)) :
    (B.tail p).start = B.r (p.edge 0) := rfl
@[simp, grind =] theorem tail_edge {n : ℕ} (p : B.toGenBratteliDiagram.RootPath (n + 1))
    (k : Fin n) : (B.tail p).edge k = p.edge k.succ := rfl
@[simp, grind =] theorem tail_cons (e : B.E) {n : ℕ} (p : B.toGenBratteliDiagram.RootPath n)
    (hp : p.start = B.r e) : B.tail (B.cons e p hp) = p :=
  GenBratteliDiagram.RootPath.ext_edge hp.symm fun _ ↦ rfl
@[simp, grind =] theorem cons_tail {n : ℕ} (p : B.toGenBratteliDiagram.RootPath (n + 1)) :
    B.cons (p.edge 0) (B.tail p) rfl = p :=
  GenBratteliDiagram.RootPath.ext_edge (p.start_eq_src (Nat.zero_lt_succ n)).symm fun k ↦
    Fin.cases rfl (fun _ ↦ rfl) k

/-- Domain `D_e = {y ∈ X_B | s(y₀) = r(e)}` of the branch `tau e`. -/
def domEdge (e : B.E) : Set B.toGenBratteliDiagram.PathSpace := {y | B.s (y.edge 0) = B.r e}
theorem domEdge_def (e : B.E) : B.domEdge e = {y | B.s (y.edge 0) = B.r e} := rfl
@[simp, grind =] theorem mem_domEdge_iff {e : B.E} {y : B.toGenBratteliDiagram.PathSpace} :
    y ∈ B.domEdge e ↔ B.s (y.edge 0) = B.r e := Iff.rfl
theorem domEdge_eq_vertCylinder_zero (e : B.E) :
    B.domEdge e = B.toGenBratteliDiagram.vertCylinder 0 (B.r e) := rfl
theorem isClopen_domEdge (e : B.E) : IsClopen (B.domEdge e) :=
  B.toGenBratteliDiagram.isClopen_vertCylinder 0 (B.r e)
@[measurability] theorem measurableSet_domEdge (e : B.E) : MeasurableSet (B.domEdge e) :=
  (B.isClopen_domEdge e).isOpen.measurableSet

/-- Range `R_e = {y ∈ X_B | y₀ = e}` of the branch `tau e`. -/
def rangeEdge (e : B.E) : Set B.toGenBratteliDiagram.PathSpace := {y | y.edge 0 = e}
theorem rangeEdge_def (e : B.E) : B.rangeEdge e = {y | y.edge 0 = e} := rfl
@[simp, grind =] theorem mem_rangeEdge_iff {e : B.E} {y : B.toGenBratteliDiagram.PathSpace} :
    y ∈ B.rangeEdge e ↔ y.edge 0 = e := Iff.rfl
theorem rangeEdge_eq_cylinder (e : B.E) :
    B.rangeEdge e = B.toGenBratteliDiagram.cylinder
      (B.cons e (GenBratteliDiagram.RootPath.nil _ (B.r e)) rfl) := by
  ext y; simp only [mem_rangeEdge_iff, GenBratteliDiagram.mem_cylinder_iff]
  exact ⟨fun hy ↦ GenBratteliDiagram.RootPath.ext_edge_of_pos Nat.zero_lt_one fun k ↦
    Fin.eq_zero k ▸ hy, fun hy ↦ congrArg (fun r ↦ r.edge 0) hy⟩
theorem isClopen_rangeEdge (e : B.E) : IsClopen (B.rangeEdge e) := by
  rw [B.rangeEdge_eq_cylinder e]; exact B.toGenBratteliDiagram.isClopen_cylinder _
@[measurability] theorem measurableSet_rangeEdge (e : B.E) : MeasurableSet (B.rangeEdge e) :=
  (B.isClopen_rangeEdge e).isOpen.measurableSet

/-- Inverse branch map `τ_e` prepending `e` on `D_e` and acting as the identity outside `D_e`. -/
noncomputable def tau (e : B.E) (y : B.toGenBratteliDiagram.PathSpace) :
    B.toGenBratteliDiagram.PathSpace := by
  classical
  exact if hy : y ∈ B.domEdge e then
    { edge := fun | 0 => e | n + 1 => y.edge n
      tgt_eq_src := fun | 0 => hy.symm | n + 1 => y.tgt_eq_src n }
  else y
theorem tau_of_notMem_domEdge {e : B.E} {y : B.toGenBratteliDiagram.PathSpace}
    (hy : y ∉ B.domEdge e) : B.tau e y = y := by classical simp [tau, hy]
@[simp, grind =] theorem tau_edge_zero_of_mem {e : B.E} {y : B.toGenBratteliDiagram.PathSpace}
    (hy : y ∈ B.domEdge e) : (B.tau e y).edge 0 = e := by classical simp [tau, hy]
@[simp, grind =] theorem tau_edge_succ_of_mem {e : B.E} {y : B.toGenBratteliDiagram.PathSpace}
    (hy : y ∈ B.domEdge e) (n : ℕ) : (B.tau e y).edge (n + 1) = y.edge n := by
  classical simp [tau, hy]; rfl
theorem tau_mem_rangeEdge {e : B.E} {y : B.toGenBratteliDiagram.PathSpace} (hy : y ∈ B.domEdge e) :
    B.tau e y ∈ B.rangeEdge e := B.tau_edge_zero_of_mem hy

/-- One-sided left shift `σ(x) = (x₁, x₂, ...)` on `X_B`. -/
def shift (x : B.toGenBratteliDiagram.PathSpace) : B.toGenBratteliDiagram.PathSpace where
  edge n := x.edge (n + 1); tgt_eq_src n := x.tgt_eq_src (n + 1)
@[simp, grind =] theorem shift_edge (x : B.toGenBratteliDiagram.PathSpace) (n : ℕ) :
    (B.shift x).edge n = x.edge (n + 1) := rfl
theorem shift_mem_domEdge {e : B.E} {x : B.toGenBratteliDiagram.PathSpace}
    (hx : x ∈ B.rangeEdge e) : B.shift x ∈ B.domEdge e := by
  have hx0 : x.edge 0 = e := hx; have hxt : B.r (x.edge 0) = B.s (x.edge 1) := x.tgt_eq_src 0
  rw [mem_domEdge_iff, shift_edge, ← hxt, hx0]
@[simp, grind =] theorem shift_tau {e : B.E} {y : B.toGenBratteliDiagram.PathSpace}
    (hy : y ∈ B.domEdge e) : B.shift (B.tau e y) = y :=
  GenBratteliDiagram.PathSpace.ext_edge fun n ↦ B.tau_edge_succ_of_mem hy n
@[simp, grind =] theorem tau_shift_of_mem_rangeEdge {e : B.E} {x : B.toGenBratteliDiagram.PathSpace}
    (hx : x ∈ B.rangeEdge e) : B.tau e (B.shift x) = x := by
  refine GenBratteliDiagram.PathSpace.ext_edge fun n ↦ ?_
  have hs : B.shift x ∈ B.domEdge e := B.shift_mem_domEdge hx; have hx0 : x.edge 0 = e := hx
  cases n with
  | zero => rw [B.tau_edge_zero_of_mem hs, hx0]
  | succ k => rw [B.tau_edge_succ_of_mem hs k, shift_edge]
theorem tau_image_domEdge (e : B.E) : B.tau e '' B.domEdge e = B.rangeEdge e := by
  ext x; exact ⟨fun ⟨_, hy, hx⟩ ↦ hx ▸ B.tau_mem_rangeEdge hy,
    fun hx ↦ ⟨B.shift x, B.shift_mem_domEdge hx, B.tau_shift_of_mem_rangeEdge hx⟩⟩
theorem injOn_tau (e : B.E) : Set.InjOn (B.tau e) (B.domEdge e) := fun _ hx _ hy heq ↦ by
  simpa [B.shift_tau hx, B.shift_tau hy] using congrArg B.shift heq

theorem dist_tau {e : B.E} {x y : B.toGenBratteliDiagram.PathSpace} (hx : x ∈ B.domEdge e)
    (hy : y ∈ B.domEdge e) : dist (B.tau e x) (B.tau e y) = (1 / 2 : ℝ) * dist x y := by
  classical rcases eq_or_ne x y with rfl | hne; · simp
  have htau : B.tau e x ≠ B.tau e y := fun h ↦ hne (B.injOn_tau e hx hy h)
  rw [B.toGenBratteliDiagram.dist_eq_of_ne hne, B.toGenBratteliDiagram.dist_eq_of_ne htau]
  have htau_ne := GenBratteliDiagram.PathSpace.edge_injective.ne htau
  have hxy_ne := GenBratteliDiagram.PathSpace.edge_injective.ne hne
  have hfd : PiNat.firstDiff (B.tau e x).edge (B.tau e y).edge =
      PiNat.firstDiff x.edge y.edge + 1 := by
    refine le_antisymm ?_ ?_
    · by_contra! hlt; have heq := PiNat.apply_eq_of_lt_firstDiff hlt
      rw [B.tau_edge_succ_of_mem hx, B.tau_edge_succ_of_mem hy] at heq
      exact PiNat.apply_firstDiff_ne hxy_ne heq
    · have h0 : 0 < PiNat.firstDiff (B.tau e x).edge (B.tau e y).edge :=
        Nat.pos_of_ne_zero fun hz ↦ (PiNat.apply_firstDiff_ne htau_ne)
          (by rw [hz, B.tau_edge_zero_of_mem hx, B.tau_edge_zero_of_mem hy])
      by_contra! hlt; obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      have heq := PiNat.apply_eq_of_lt_firstDiff (show k < PiNat.firstDiff x.edge y.edge by omega)
      exact PiNat.apply_firstDiff_ne htau_ne
        (by rw [hk, B.tau_edge_succ_of_mem hx, B.tau_edge_succ_of_mem hy]; exact heq)
  rw [hfd, pow_succ']
theorem continuous_tau (e : B.E) : Continuous (B.tau e) := by
  rw [continuous_iff_continuousAt]; intro x; rw [Metric.continuousAt_iff]; intro ε hε
  by_cases hx : x ∈ B.domEdge e
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (B.isClopen_domEdge e).isOpen x hx
    refine ⟨min δ ε, lt_min hδ hε, fun {y} hy ↦ ?_⟩
    rw [B.dist_tau (hball (Metric.mem_ball.2 (lt_of_lt_of_le hy (min_le_left _ _)))) hx]
    linarith [lt_of_lt_of_le hy (min_le_right _ _), dist_nonneg (x := y) (y := x)]
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (B.isClopen_domEdge e).compl.isOpen x hx
    refine ⟨min δ ε, lt_min hδ hε, fun {y} hy ↦ ?_⟩
    rw [B.tau_of_notMem_domEdge (hball (Metric.mem_ball.2 (lt_of_lt_of_le hy (min_le_left _ _)))),
      B.tau_of_notMem_domEdge hx]; exact lt_of_lt_of_le hy (min_le_right _ _)
@[fun_prop] theorem measurable_tau (e : B.E) : Measurable (B.tau e) :=
  (B.continuous_tau e).measurable
theorem tau_preimage_cylinder_cons (e : B.E) {n : ℕ} (q : B.toGenBratteliDiagram.RootPath n)
    (hq : q.start = B.r e) :
    B.domEdge e ∩ B.tau e ⁻¹' B.toGenBratteliDiagram.cylinder (B.cons e q hq) =
      B.toGenBratteliDiagram.cylinder q := by
  ext y
  simp only [mem_inter_iff, mem_preimage, GenBratteliDiagram.mem_cylinder_iff, mem_domEdge_iff]
  refine ⟨fun ⟨hy, htau⟩ ↦ GenBratteliDiagram.RootPath.ext_edge (hy.trans hq.symm) fun k ↦ ?_,
    fun hyq ↦ ?_⟩
  · simpa [B.tau_edge_succ_of_mem hy k.1] using
      congrArg (fun r : B.toGenBratteliDiagram.RootPath (n + 1) ↦ r.edge k.succ) htau
  · have hyd : y ∈ B.domEdge e := by
      have hs : (y.prefixPath n).start = B.s (y.edge 0) := rfl; rw [mem_domEdge_iff, ← hs, hyq, hq]
    refine ⟨hyd, GenBratteliDiagram.RootPath.ext_edge_of_pos (Nat.zero_lt_succ n) fun k ↦
      Fin.cases (by simpa using B.tau_edge_zero_of_mem hyd) (fun j ↦ ?_) k⟩
    simpa [B.tau_edge_succ_of_mem hyd j.1] using
      congrArg (fun r : B.toGenBratteliDiagram.RootPath n ↦ r.edge j) hyq
theorem tau_preimage_cylinder_of_eq (e : B.E) {n : ℕ} (p : B.toGenBratteliDiagram.RootPath (n + 1))
    (he : p.edge 0 = e) :
    B.domEdge e ∩ B.tau e ⁻¹' B.toGenBratteliDiagram.cylinder p =
      B.toGenBratteliDiagram.cylinder (B.tail p) := by
  have hq : (B.tail p).start = B.r e := by rw [tail_start, he]
  have hcons : B.cons e (B.tail p) hq = p := by
    refine GenBratteliDiagram.RootPath.ext_edge ?_ fun k ↦ Fin.cases he.symm (fun _ ↦ rfl) k
    rw [cons_start, ← he]; exact (p.start_eq_src (Nat.zero_lt_succ n)).symm
  conv_lhs => rw [← hcons]
  exact B.tau_preimage_cylinder_cons e (B.tail p) hq
theorem tau_preimage_cylinder_of_ne (e : B.E) {n : ℕ} (p : B.toGenBratteliDiagram.RootPath (n + 1))
    (hne : p.edge 0 ≠ e) : B.domEdge e ∩ B.tau e ⁻¹' B.toGenBratteliDiagram.cylinder p = ∅ :=
  eq_empty_of_forall_notMem fun y ⟨hyd, hyc⟩ ↦ hne <| by
    have h0 : (B.tau e y).edge 0 = p.edge 0 :=
      congrArg (fun r : B.toGenBratteliDiagram.RootPath (n + 1) ↦ r.edge 0) hyc
    rw [B.tau_edge_zero_of_mem hyd] at h0; exact h0.symm
theorem tau_preimage_cylinder_nil_of_eq (e : B.E) {v : B.V} (hs : B.s e = v) :
    B.domEdge e ∩ B.tau e ⁻¹'
        B.toGenBratteliDiagram.cylinder (GenBratteliDiagram.RootPath.nil _ v) = B.domEdge e :=
  inter_eq_left.2 fun y hy ↦ GenBratteliDiagram.RootPath.ext_edge
    (by change B.s ((B.tau e y).edge 0) = v; rw [B.tau_edge_zero_of_mem hy, hs]) fun k ↦ Fin.elim0 k
theorem tau_preimage_cylinder_nil_of_ne (e : B.E) {v : B.V} (hne : B.s e ≠ v) :
    B.domEdge e ∩ B.tau e ⁻¹'
        B.toGenBratteliDiagram.cylinder (GenBratteliDiagram.RootPath.nil _ v) = ∅ :=
  eq_empty_of_forall_notMem fun y ⟨hyd, hyc⟩ ↦ hne <| by
    have h0 : B.s ((B.tau e y).edge 0) = v := congrArg GenBratteliDiagram.RootPath.start hyc
    rwa [B.tau_edge_zero_of_mem hyd] at h0
theorem shift_preimage_cylinder {n : ℕ} (q : B.toGenBratteliDiagram.RootPath n) :
    B.shift ⁻¹' B.toGenBratteliDiagram.cylinder q =
      ⋃ e : B.toGenBratteliDiagram.inEdges 0 q.start,
        B.toGenBratteliDiagram.cylinder (B.cons e.1 q e.2.symm) := by
  ext x; simp only [mem_preimage, GenBratteliDiagram.mem_cylinder_iff, mem_iUnion, Subtype.exists]
  constructor
  · intro hx; have hxt : B.r (x.edge 0) = B.s (x.edge 1) := x.tgt_eq_src 0
    have hrx : B.r (x.edge 0) = q.start := by
      have hs : B.s ((B.shift x).edge 0) = q.start := congrArg GenBratteliDiagram.RootPath.start hx
      rwa [shift_edge, ← hxt] at hs
    exact ⟨x.edge 0, hrx, GenBratteliDiagram.RootPath.ext_edge_of_pos (Nat.zero_lt_succ n)
      fun k ↦ Fin.cases rfl (fun j ↦
        congrArg (fun r : B.toGenBratteliDiagram.RootPath n ↦ r.edge j) hx) k⟩
  · rintro ⟨e, he, hxc⟩; refine GenBratteliDiagram.RootPath.ext_edge ?_ fun k ↦
      congrArg (fun r : B.toGenBratteliDiagram.RootPath (n + 1) ↦ r.edge k.succ) hxc
    change B.s (x.edge 1) = q.start; have hxt : B.r (x.edge 0) = B.s (x.edge 1) := x.tgt_eq_src 0
    have h0 : x.edge 0 = e := congrArg (fun r ↦ r.edge 0) hxc
    have he' : B.r e = q.start := he; rw [← hxt, h0, he']
theorem pairwise_disjoint_rangeEdge : Pairwise (Disjoint on B.rangeEdge) := fun _ _ hne ↦
  disjoint_left.2 fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
theorem iUnion_rangeEdge_eq_univ : (⋃ e : B.E, B.rangeEdge e) = univ :=
  eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨x.edge 0, rfl⟩
theorem rangeEdge_partition :
    Pairwise (Disjoint on B.rangeEdge) ∧ (⋃ e : B.E, B.rangeEdge e) = univ :=
  ⟨B.pairwise_disjoint_rangeEdge, B.iUnion_rangeEdge_eq_univ⟩
theorem domEdge_eq_iUnion_rangeEdge (e : B.E) :
    B.domEdge e = ⋃ f : {f : B.E // B.s f = B.r e}, B.rangeEdge f.1 := by
  ext y; simp only [mem_domEdge_iff, mem_iUnion, mem_rangeEdge_iff, Subtype.exists]
  exact ⟨fun hy ↦ ⟨y.edge 0, hy, rfl⟩, fun ⟨_, hf, hy⟩ ↦ hy ▸ hf⟩
theorem domEdge_eq_biUnion_rangeEdge (e : B.E) :
    B.domEdge e = ⋃ f ∈ {f : B.E | B.s f = B.r e}, B.rangeEdge f := by
  ext y; simp only [mem_domEdge_iff, mem_iUnion, mem_ofPred_eq, mem_rangeEdge_iff, exists_prop]
  exact ⟨fun hy ↦ ⟨y.edge 0, hy, rfl⟩, fun ⟨_, hf, hy⟩ ↦ hy ▸ hf⟩
theorem continuous_shift : Continuous B.shift := by
  let _ (k : ℕ) : TopologicalSpace (B.toGenBratteliDiagram.E k) := ⊥
  have _ (k : ℕ) : DiscreteTopology (B.toGenBratteliDiagram.E k) := ⟨rfl⟩
  have hind : Topology.IsInducing (GenBratteliDiagram.PathSpace.edge :
      B.toGenBratteliDiagram.PathSpace → ∀ k, B.toGenBratteliDiagram.E k) :=
    B.toGenBratteliDiagram.isClosedEmbedding_edge.isEmbedding.isInducing
  rw [hind.continuous_iff, continuous_pi_iff]
  exact fun n ↦ (continuous_apply (n + 1)).comp hind.continuous
@[fun_prop] theorem measurable_shift : Measurable B.shift := B.continuous_shift.measurable
theorem surjective_shift : Surjective B.shift := fun y ↦ by
  obtain ⟨e, he⟩ := B.surjective_r (B.s (y.edge 0))
  exact ⟨B.tau e y, B.shift_tau (by rw [mem_domEdge_iff, he])⟩
/-- Equivalence between the `σ`-fiber over `x` and incoming edges to `s(x₀)`. -/
noncomputable def preimageShiftEquiv (x : B.toGenBratteliDiagram.PathSpace) :
    (B.shift ⁻¹' {x}) ≃ B.toGenBratteliDiagram.inEdges 0 (B.s (x.edge 0)) where
  toFun y := ⟨y.1.edge 0, by
    have h0 := congrArg (fun z : B.toGenBratteliDiagram.PathSpace ↦ B.s (z.edge 0))
      (mem_preimage.1 y.2)
    have hyt : B.r (y.1.edge 0) = B.s (y.1.edge 1) := y.1.tgt_eq_src 0
    change B.r (y.1.edge 0) = B.s (x.edge 0); exact hyt.trans h0⟩
  invFun e := ⟨B.tau e.1 x, B.shift_tau e.2.symm⟩
  left_inv y := Subtype.ext <|
    (congrArg (B.tau (y.1.edge 0 : B.E)) (y.2 : B.shift y.1 = x).symm).trans
      (B.tau_shift_of_mem_rangeEdge (e := (y.1.edge 0 : B.E))
        (show y.1 ∈ B.rangeEdge (y.1.edge 0 : B.E) from rfl))
  right_inv e := Subtype.ext (B.tau_edge_zero_of_mem e.2.symm)
theorem finite_preimage_shift (x : B.toGenBratteliDiagram.PathSpace) : Finite (B.shift ⁻¹' {x}) :=
  let _ : Finite (B.toGenBratteliDiagram.inEdges 0 (B.s (x.edge 0))) :=
    B.toGenBratteliDiagram.instFiniteInEdges 0 _
  Finite.of_equiv _ (B.preimageShiftEquiv x).symm
theorem natCard_preimage_shift (x : B.toGenBratteliDiagram.PathSpace) :
    Nat.card (B.shift ⁻¹' {x}) = B.toGenBratteliDiagram.dim 1 (B.s (x.edge 0)) := by
  rw [Nat.card_congr (B.preimageShiftEquiv x),
    B.toGenBratteliDiagram.dim_one_eq_inDeg (B.s (x.edge 0))]; rfl
end ShiftAndBranches
end StationaryGenBratteli

/-! ### 6. Concrete `[Nontrivial]` infinite stationary 0-1 witnesses -/

section Examples
/-- Infinite stationary 0-1 generalized Bratteli diagram on `ℕ` with edges `n → n` and
`n → n + 1` from every vertex `n`. -/
def natShiftDiagram : StationaryGenBratteli where
  V := ℕ; E := ℕ × Bool
  countable_V := inferInstance; nonempty_V := inferInstance; countable_E := inferInstance
  s e := e.1; r e := if e.2 then e.1 + 1 else e.1
  finite_inEdges v := by
    refine Finite.of_injective
      (fun e : {e : ℕ × Bool // (if e.2 then e.1 + 1 else e.1) = v} ↦ ((⟨e.1.1, by
        cases hb : e.1.2 <;> have hp := e.2 <;> simp [hb] at hp <;> omega⟩ : Fin (v + 1)), e.1.2))
      fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦
        have hp := Prod.mk.inj h; Subtype.ext (Prod.ext (congrArg Fin.val hp.1) hp.2)
  surjective_s w := ⟨(w, false), rfl⟩; surjective_r v := ⟨(v, false), rfl⟩
theorem natShiftDiagram_isZeroOne : natShiftDiagram.toGenBratteliDiagram.IsZeroOne := by
  rw [GenBratteliDiagram.isZeroOne_iff_injective]; intro _ ⟨n₁, b₁⟩ ⟨n₂, b₂⟩ h
  obtain ⟨hs, hr⟩ := Prod.mk.inj h
  dsimp only [natShiftDiagram, StationaryGenBratteli.toGenBratteliDiagram] at hs hr
  subst hs; cases b₁ <;> cases b₂ <;> simp_all <;> rfl
instance instInfiniteNatShiftDiagramV : Infinite natShiftDiagram.toGenBratteliDiagram.V :=
  inferInstanceAs (Infinite ℕ)
/-- Constant loop path at vertex `0` in `natShiftDiagram`. -/
def natShiftConstZeroPath : natShiftDiagram.toGenBratteliDiagram.PathSpace where
  edge _ := (0, false); tgt_eq_src _ := rfl
/-- Strictly increasing path `0 → 1 → 2 → ⋯` in `natShiftDiagram`. -/
def natShiftStepPath : natShiftDiagram.toGenBratteliDiagram.PathSpace where
  edge n := (n, true); tgt_eq_src _ := rfl
instance instNontrivialNatShiftDiagramPathSpace :
    Nontrivial natShiftDiagram.toGenBratteliDiagram.PathSpace :=
  ⟨⟨natShiftConstZeroPath, natShiftStepPath, fun h ↦
    Bool.false_ne_true (congrArg (fun x ↦ (x.edge 0).2) h)⟩⟩
private lemma natShift_reaches_le :
    ∀ {m n : ℕ} {w v : natShiftDiagram.toGenBratteliDiagram.V},
      natShiftDiagram.toGenBratteliDiagram.Reaches m n w v → Nat.le w v := by
  intro m n w v h; induction h with
  | refl => exact Nat.le_refl _
  | step _ e he ih =>
    have he' : e.1 = _ := he; change Nat.le _ (if e.2 then e.1 + 1 else e.1)
    cases e.2
    · exact he' ▸ ih
    · exact Nat.le.step (he' ▸ ih)
theorem not_isIrreducible_natShiftDiagram :
    ¬ natShiftDiagram.toGenBratteliDiagram.IsIrreducible := by
  intro hirr; obtain ⟨_, _, hr⟩ := hirr 0 (1 : ℕ) (0 : ℕ)
  exact Nat.not_succ_le_zero 0 (natShift_reaches_le hr)
theorem not_compactSpace_natShiftDiagram :
    ¬ CompactSpace natShiftDiagram.toGenBratteliDiagram.PathSpace :=
  GenBratteliDiagram.not_compactSpace_of_infinite_V _

/-- Edge type for the random-walk generalized Bratteli diagram on `ℕ`. -/
inductive WalkEdge : Type | up (n : ℕ) | down (n : ℕ) | loopZero deriving DecidableEq
/-- Source vertex of a `WalkEdge`. -/
def WalkEdge.src : WalkEdge → ℕ | .up n => n | .down n => n + 1 | .loopZero => 0
/-- Range vertex of a `WalkEdge`. -/
def WalkEdge.tgt : WalkEdge → ℕ | .up n => n + 1 | .down n => n | .loopZero => 0
instance instCountableWalkEdge : Countable WalkEdge :=
  Function.Injective.countable (β := Option (ℕ ⊕ ℕ))
    (f := fun | .up n => some (.inl n) | .down n => some (.inr n) | .loopZero => none)
    fun e₁ e₂ h ↦ by cases e₁ <;> cases e₂ <;> simp_all
/-- Boolean tag distinguishing the two incoming edges at any vertex in `biasedWalkDiagram`. -/
def WalkEdge.inTag : WalkEdge → Bool | .up _ => false | .loopZero => false | .down _ => true
/-- Boolean tag distinguishing the two outgoing edges at any vertex in `biasedWalkDiagram`. -/
def WalkEdge.outTag : WalkEdge → Bool | .up _ => true | .down _ => false | .loopZero => false
theorem WalkEdge.inj_tgt {v : ℕ} {e₁ e₂ : WalkEdge}
    (h₁ : e₁.tgt = v) (h₂ : e₂.tgt = v) (hb : e₁.inTag = e₂.inTag) : e₁ = e₂ := by
  cases e₁ <;> cases e₂ <;> dsimp only [WalkEdge.tgt, WalkEdge.inTag] at h₁ h₂ hb
  all_goals first | rfl | exact Bool.noConfusion hb | exact congrArg WalkEdge.up (by omega) |
    exact congrArg WalkEdge.down (by omega) | exact False.elim (by omega)
theorem WalkEdge.inj_src {w : ℕ} {e₁ e₂ : WalkEdge}
    (h₁ : e₁.src = w) (h₂ : e₂.src = w) (hb : e₁.outTag = e₂.outTag) : e₁ = e₂ := by
  cases e₁ <;> cases e₂ <;> dsimp only [WalkEdge.src, WalkEdge.outTag] at h₁ h₂ hb
  all_goals first | rfl | exact Bool.noConfusion hb | exact congrArg WalkEdge.up (by omega) |
    exact congrArg WalkEdge.down (by omega) | exact False.elim (by omega)

/-- Infinite stationary irreducible 0-1 generalized Bratteli diagram on `ℕ` with edges
`n → n + 1`, `n + 1 → n`, and `0 → 0`. -/
def biasedWalkDiagram : StationaryGenBratteli where
  V := ℕ; E := WalkEdge
  countable_V := inferInstance; nonempty_V := inferInstance; countable_E := inferInstance
  s := WalkEdge.src; r := WalkEdge.tgt
  finite_inEdges _ := Finite.of_injective (β := Bool) (fun e ↦ e.1.inTag)
    fun ⟨_, h₁⟩ ⟨_, h₂⟩ hb ↦ Subtype.ext (WalkEdge.inj_tgt h₁ h₂ hb)
  surjective_s w := ⟨.up w, rfl⟩; surjective_r v := ⟨.down v, rfl⟩
theorem biasedWalkDiagram_isZeroOne : biasedWalkDiagram.toGenBratteliDiagram.IsZeroOne := by
  rw [GenBratteliDiagram.isZeroOne_iff_injective]; intro _ e₁ e₂ h
  obtain ⟨hs, hr⟩ := Prod.mk.inj h
  dsimp only [biasedWalkDiagram, StationaryGenBratteli.toGenBratteliDiagram] at hs hr
  cases e₁ <;> cases e₂ <;> dsimp only [WalkEdge.src, WalkEdge.tgt] at hs hr
  all_goals first | rfl | exact congrArg WalkEdge.up (by omega) |
    exact congrArg WalkEdge.down (by omega) | exact False.elim (by omega)
instance instInfiniteBiasedWalkDiagramV : Infinite biasedWalkDiagram.toGenBratteliDiagram.V :=
  inferInstanceAs (Infinite ℕ)
private lemma biasedWalk_reaches_down (w : ℕ) :
    ∀ k ≤ w, GenBratteliDiagram.Reaches biasedWalkDiagram.toGenBratteliDiagram
      0 k (w : ℕ) ((w - k : ℕ))
  | 0, _ => GenBratteliDiagram.Reaches.refl (B := biasedWalkDiagram.toGenBratteliDiagram) (w : ℕ)
  | k + 1, hk => (biasedWalk_reaches_down w k (Nat.le_of_succ_le hk)).step (.down (w - (k + 1)))
      (by change (w - (k + 1)) + 1 = w - k; omega)
private lemma biasedWalk_reaches_up (m : ℕ) :
    ∀ k : ℕ, GenBratteliDiagram.Reaches biasedWalkDiagram.toGenBratteliDiagram m (m + k) (0 : ℕ) k
  | 0 => GenBratteliDiagram.Reaches.refl (B := biasedWalkDiagram.toGenBratteliDiagram) (0 : ℕ)
  | k + 1 => (biasedWalk_reaches_up m k).step (.up k) rfl
theorem biasedWalkDiagram_isIrreducible : biasedWalkDiagram.toGenBratteliDiagram.IsIrreducible := by
  rw [biasedWalkDiagram.isIrreducible_iff_stationary]
  intro w v; let w' : ℕ := w; let v' : ℕ := v
  have h1 := Nat.sub_self w' ▸ biasedWalk_reaches_down w' w' le_rfl
  exact ⟨w' + 1 + v', by omega, (h1.step .loopZero rfl).trans (biasedWalk_reaches_up (w' + 1) v')⟩
/-- Constant loop path at `0` in `biasedWalkDiagram`. -/
def biasedWalkLoopPath : biasedWalkDiagram.toGenBratteliDiagram.PathSpace where
  edge _ := .loopZero; tgt_eq_src _ := rfl
/-- Strictly ascending path `0 → 1 → 2 → ⋯` in `biasedWalkDiagram`. -/
def biasedWalkUpPath : biasedWalkDiagram.toGenBratteliDiagram.PathSpace where
  edge n := .up n; tgt_eq_src _ := rfl
instance instNontrivialBiasedWalkDiagramPathSpace :
    Nontrivial biasedWalkDiagram.toGenBratteliDiagram.PathSpace :=
  ⟨⟨biasedWalkLoopPath, biasedWalkUpPath, fun h ↦ by cases congrArg (fun x ↦ x.edge 0) h⟩⟩
theorem locallyCompactSpace_biasedWalkDiagram :
    LocallyCompactSpace biasedWalkDiagram.toGenBratteliDiagram.PathSpace := by
  refine GenBratteliDiagram.locallyCompactSpace_of_finite_outEdges _ fun _ w ↦
    Finite.of_injective (β := Bool) (fun e ↦ e.1.outTag) fun ⟨_, h₁⟩ ⟨_, h₂⟩ hb ↦ Subtype.ext ?_
  dsimp only [biasedWalkDiagram, StationaryGenBratteli.toGenBratteliDiagram] at h₁ h₂
  exact WalkEdge.inj_src h₁ h₂ hb
theorem not_compactSpace_biasedWalkDiagram :
    ¬ CompactSpace biasedWalkDiagram.toGenBratteliDiagram.PathSpace :=
  GenBratteliDiagram.not_compactSpace_of_infinite_V _
theorem biasedWalkDiagram_isAperiodic : biasedWalkDiagram.toGenBratteliDiagram.IsAperiodic := by
  refine GenBratteliDiagram.isAperiodic_of_forall_nontrivial_inEdges _ fun _ v ↦ ?_
  let v' : ℕ := v; by_cases hv : v' = 0
  · exact ⟨⟨⟨.down v', rfl⟩, ⟨.loopZero, hv.symm⟩, fun h ↦ by cases congrArg Subtype.val h⟩⟩
  · exact ⟨⟨⟨.down v', rfl⟩, ⟨.up (v' - 1), by change (v' - 1) + 1 = v'; omega⟩,
      fun h ↦ by cases congrArg Subtype.val h⟩⟩
theorem neBot_nhdsWithin_compl_biasedWalkDiagram
    (x : biasedWalkDiagram.toGenBratteliDiagram.PathSpace) : (𝓝[≠] x).NeBot := by
  refine GenBratteliDiagram.neBot_nhdsWithin_compl_of_forall_nontrivial_outEdges _ (fun _ w ↦ ?_) x
  let w' : ℕ := w; by_cases hw : w' = 0
  · exact ⟨⟨⟨.up w', rfl⟩, ⟨.loopZero, hw.symm⟩, fun h ↦ by cases congrArg Subtype.val h⟩⟩
  · exact ⟨⟨⟨.up w', rfl⟩, ⟨.down (w' - 1), by change (w' - 1) + 1 = w'; omega⟩,
      fun h ↦ by cases congrArg Subtype.val h⟩⟩

end Examples
end Papers.arxiv_2210_14059
