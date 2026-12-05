module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aren Martinian, Andrés R. Vindas-Meléndez,
   "On the critical group of hinge graphs", arXiv:2210.01793, https://arxiv.org/abs/2210.01793.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import PaperLib.Combinatorics.ChipFiring.EdgeToggle

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Hinge Graph Carrier, Special Divisors, and Consecutive Chip-Firing

This module formalizes the hinge graph carrier, special degree-zero divisors, and consecutive
chip-firing process for *On the critical group of hinge graphs* (`arXiv:2210.01793v3`, Section 2)
by Aren Martinian and Andrés R. Vindas-Meléndez, proved under standard Lean axioms:

1. **Hinge graph carrier (`HingeVertex`, `hingeGraph`, `sameBaseHingeGraph`)**:
   gluing `n` cycles of lengths `k₀, …, k_{n-1}` along a shared hinge edge between `hingeX` and
   `hingeY`, connectivity, vertex and edge counts, vertex degrees, single-cycle isomorphism
   `hingeGraph ![k] ≃g SimpleGraph.cycleGraph k`, and endpoint-reversal automorphism
   `hingeFlipIso`.
2. **Special degree-zero divisors (`hingeDelta`, `hingeEpsilon`, `hingeEta`, `hingeEtaAdj` and
   bundled `degZeroDivisors` counterparts `hingeDeltaDiv`, `hingeEpsilonDiv`, `hingeEtaDiv`,
   `hingeEtaAdjDiv`)**:
   the shared-edge divisor `δ_{x,y}`, cycle-adjacent divisor `ε_{x,y,i}`, and inter-cycle
   divisors `η_{x,y}` together with degree-zero and difference identities.
3. **Consecutive chip-firing process (`consecutiveFiringVec`,
   `lapMatrix_mulVec_consecutiveFiringVec`, `chipFire_hingeEpsilon_consecutiveFiringVec`,
   `chipFire_hingeEta_consecutiveFiringVec`)**:
   the consecutive firing identity along cycle `i` sending `(k_i - 1) ε_{x,y,i}` to `-δ_{x,y}`
   and annihilating `(k_i - 1) η_{x,y}` across equal-length cycles.

## Main declarations

* `Papers.«arxiv-2210.01793».HingeVertex`, `Papers.«arxiv-2210.01793».hingeGraph`,
  `Papers.«arxiv-2210.01793».sameBaseHingeGraph`, `Papers.«arxiv-2210.01793».hingeGraph_connected`.
* `Papers.«arxiv-2210.01793».hingeGraphOneIsoCycleGraph`, `Papers.«arxiv-2210.01793».hingeFlipIso`.
* `Papers.«arxiv-2210.01793».hingeDelta`, `Papers.«arxiv-2210.01793».hingeEpsilon`,
  `Papers.«arxiv-2210.01793».hingeEta`, `Papers.«arxiv-2210.01793».hingeEtaAdj`,
  `Papers.«arxiv-2210.01793».hingeDeltaDiv`, `Papers.«arxiv-2210.01793».hingeEpsilonDiv`,
  `Papers.«arxiv-2210.01793».hingeEtaDiv`, `Papers.«arxiv-2210.01793».hingeEtaAdjDiv`.
* `Papers.«arxiv-2210.01793».consecutiveFiringVec`,
  `Papers.«arxiv-2210.01793».lapMatrix_mulVec_consecutiveFiringVec`,
  `Papers.«arxiv-2210.01793».chipFire_hingeEpsilon_consecutiveFiringVec`,
  `Papers.«arxiv-2210.01793».chipFire_hingeEta_consecutiveFiringVec`.

## Source correspondence

* Definition 2.6 (`\label{def:hinge}`, `arxiv.tex:265-301`), Figure 1 (`Divisors.pdf`,
  `arxiv.tex:282-287`), and Section 3 Figures 5–8 (`arxiv.tex:504-558`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_01793

open Finset Matrix SimpleGraph

/-! ### 1. Hinge Graph Carrier and Combinatorial Structure -/

/-- Vertex type of the hinge graph glued from `n` cycles of vertex counts `k i`: the two shared
hinge vertices (`Bool`) together with `k i - 2` internal vertices on each cycle `i : Fin n`. -/
abbrev HingeVertex {n : ℕ} (k : Fin n → ℕ) : Type := Bool ⊕ Σ i : Fin n, Fin (k i - 2)

/-- Left shared hinge vertex `x` of a hinge graph. -/
abbrev hingeX {n : ℕ} {k : Fin n → ℕ} : HingeVertex k := Sum.inl false

/-- Right shared hinge vertex `y` of a hinge graph. -/
abbrev hingeY {n : ℕ} {k : Fin n → ℕ} : HingeVertex k := Sum.inl true

/-- The `s`-th internal vertex along the `i`-th cycle of a hinge graph (`0 ≤ s < k i - 2`). -/
abbrev cycleInternal {n : ℕ} {k : Fin n → ℕ} (i : Fin n) (s : Fin (k i - 2)) : HingeVertex k :=
  Sum.inr ⟨i, s⟩

private def hingeAdj {n : ℕ} (k : Fin n → ℕ) : HingeVertex k → HingeVertex k → Prop
  | Sum.inl b₁, Sum.inl b₂ => b₁ ≠ b₂
  | Sum.inl false, Sum.inr ⟨_, s⟩ => s.val = 0
  | Sum.inr ⟨_, s⟩, Sum.inl false => s.val = 0
  | Sum.inl true, Sum.inr ⟨i, s⟩ => s.val + 1 = k i - 2
  | Sum.inr ⟨i, s⟩, Sum.inl true => s.val + 1 = k i - 2
  | Sum.inr ⟨i, s⟩, Sum.inr ⟨j, t⟩ => i = j ∧ (s.val + 1 = t.val ∨ t.val + 1 = s.val)

/-- The hinge graph obtained by gluing `n` cycles of lengths `k i` along the shared edge between
`hingeX` and `hingeY`. -/
def hingeGraph {n : ℕ} (k : Fin n → ℕ) : SimpleGraph (HingeVertex k) where
  Adj := hingeAdj k
  symm := ⟨by
    rintro (b₁ | ⟨i, s⟩) (b₂ | ⟨j, t⟩)
    · exact ne_comm.mp
    · cases b₁ <;> exact id
    · cases b₂ <;> exact id
    · rintro ⟨rfl, hst⟩; exact ⟨rfl, hst.symm⟩⟩
  loopless := ⟨by
    rintro (b | ⟨i, s⟩)
    · exact not_ne_iff.mpr rfl
    · rintro ⟨_, h | h⟩ <;> omega⟩

/-- Hinge graph with `n` identical base cycles of `k` vertices each. -/
abbrev sameBaseHingeGraph (k n : ℕ) : SimpleGraph (HingeVertex (fun _ : Fin n ↦ k)) :=
  hingeGraph (fun _ : Fin n ↦ k)

/-- Adjacency between the two shared hinge vertices reduces to inequality of booleans. -/
@[simp] theorem hingeGraph_adj_inl_inl {n : ℕ} {k : Fin n → ℕ} (b₁ b₂ : Bool) :
    (hingeGraph k).Adj (Sum.inl b₁) (Sum.inl b₂) ↔ b₁ ≠ b₂ := by rfl

/-- The shared vertices `hingeX` and `hingeY` are adjacent in every hinge graph. -/
theorem hingeGraph_adj_hingeX_hingeY {n : ℕ} {k : Fin n → ℕ} :
    (hingeGraph k).Adj (hingeX (k := k)) hingeY := by simp

/-- The shared vertices `hingeY` and `hingeX` are adjacent in every hinge graph. -/
theorem hingeGraph_adj_hingeY_hingeX {n : ℕ} {k : Fin n → ℕ} :
    (hingeGraph k).Adj (hingeY (k := k)) hingeX := by simp

/-- Adjacency between `hingeX` and an internal vertex on cycle `i`. -/
@[simp] theorem hingeGraph_adj_hingeX_inr {n : ℕ} {k : Fin n → ℕ} (i : Fin n)
    (s : Fin (k i - 2)) : (hingeGraph k).Adj hingeX (cycleInternal i s) ↔ s.val = 0 := by rfl

/-- Adjacency between an internal vertex on cycle `i` and `hingeX`. -/
@[simp] theorem hingeGraph_adj_inr_hingeX {n : ℕ} {k : Fin n → ℕ} (i : Fin n)
    (s : Fin (k i - 2)) : (hingeGraph k).Adj (cycleInternal i s) hingeX ↔ s.val = 0 := by rfl

/-- Adjacency between `hingeY` and an internal vertex on cycle `i`. -/
@[simp] theorem hingeGraph_adj_hingeY_inr {n : ℕ} {k : Fin n → ℕ} (i : Fin n)
    (s : Fin (k i - 2)) :
    (hingeGraph k).Adj hingeY (cycleInternal i s) ↔ s.val + 1 = k i - 2 := by rfl

/-- Adjacency between an internal vertex on cycle `i` and `hingeY`. -/
@[simp] theorem hingeGraph_adj_inr_hingeY {n : ℕ} {k : Fin n → ℕ} (i : Fin n)
    (s : Fin (k i - 2)) :
    (hingeGraph k).Adj (cycleInternal i s) hingeY ↔ s.val + 1 = k i - 2 := by rfl

/-- Adjacency between two internal cycle vertices of `hingeGraph k`. -/
@[simp] theorem hingeGraph_adj_inr_inr {n : ℕ} {k : Fin n → ℕ} (i j : Fin n)
    (s : Fin (k i - 2)) (t : Fin (k j - 2)) :
    (hingeGraph k).Adj (cycleInternal i s) (cycleInternal j t) ↔
      i = j ∧ (s.val + 1 = t.val ∨ t.val + 1 = s.val) := by rfl

/-- Decidable adjacency on `hingeGraph k`. -/
scoped instance instDecidableRelHingeGraphAdj {n : ℕ} (k : Fin n → ℕ) :
    DecidableRel (hingeGraph k).Adj
  | Sum.inl b₁, Sum.inl b₂ => decidable_of_iff _ (hingeGraph_adj_inl_inl b₁ b₂).symm
  | Sum.inl false, Sum.inr ⟨i, s⟩ => decidable_of_iff _ (hingeGraph_adj_hingeX_inr i s).symm
  | Sum.inr ⟨i, s⟩, Sum.inl false => decidable_of_iff _ (hingeGraph_adj_inr_hingeX i s).symm
  | Sum.inl true, Sum.inr ⟨i, s⟩ => decidable_of_iff _ (hingeGraph_adj_hingeY_inr i s).symm
  | Sum.inr ⟨i, s⟩, Sum.inl true => decidable_of_iff _ (hingeGraph_adj_inr_hingeY i s).symm
  | Sum.inr ⟨i, s⟩, Sum.inr ⟨j, t⟩ => decidable_of_iff _ (hingeGraph_adj_inr_inr i j s t).symm

private theorem reachable_hingeX_cycleInternal {n : ℕ} (k : Fin n → ℕ) (i : Fin n) :
    ∀ (m : ℕ) (hm : m < k i - 2), (hingeGraph k).Reachable hingeX (cycleInternal i ⟨m, hm⟩)
  | 0, _ => SimpleGraph.Adj.reachable (by simp)
  | m + 1, hm =>
    (reachable_hingeX_cycleInternal k i m (by omega)).trans (SimpleGraph.Adj.reachable (by simp))

/-- Every hinge graph is connected. -/
theorem hingeGraph_connected {n : ℕ} (k : Fin n → ℕ) : (hingeGraph k).Connected := by
  refine (hingeGraph k).connected_iff_exists_forall_reachable.mpr ⟨hingeX, ?_⟩
  rintro ((_ | _) | ⟨i, s⟩)
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable hingeGraph_adj_hingeX_hingeY
  · exact reachable_hingeX_cycleInternal k i s.val s.isLt

/-- Total number of vertices of `hingeGraph k`. -/
theorem card_hingeVertex {n : ℕ} (k : Fin n → ℕ) :
    Fintype.card (HingeVertex k) = 2 + ∑ i : Fin n, (k i - 2) := by
  simp [HingeVertex, Fintype.card_sum, Fintype.card_sigma]

/-- Neighbor finset of `hingeX` when all cycles have length at least `3`. -/
theorem neighborFinset_hingeX {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i) :
    (hingeGraph k).neighborFinset hingeX =
      insert hingeY
        (Finset.univ.image fun i : Fin n ↦ cycleInternal i ⟨0, by have := hk i; omega⟩) := by
  ext v; rcases v with ((_ | _) | ⟨i, s⟩)
  · simp
  · simp
  · simp only [mem_neighborFinset, hingeGraph_adj_hingeX_inr, mem_insert, reduceCtorEq, false_or,
      mem_image, mem_univ, true_and, Sum.inr.injEq, Sigma.mk.inj_iff]
    exact ⟨fun hs ↦ ⟨i, rfl, heq_of_eq (Fin.ext (by dsimp; omega))⟩,
      fun ⟨_, rfl, hs⟩ ↦ (congrArg Fin.val (eq_of_heq hs)).symm⟩

/-- Neighbor finset of `hingeY` when all cycles have length at least `3`. -/
theorem neighborFinset_hingeY {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i) :
    (hingeGraph k).neighborFinset hingeY =
      insert hingeX
        (Finset.univ.image fun i : Fin n ↦ cycleInternal i ⟨k i - 3, by have := hk i; omega⟩) := by
  ext v; rcases v with ((_ | _) | ⟨i, s⟩)
  · simp
  · simp
  · simp only [mem_neighborFinset, hingeGraph_adj_hingeY_inr, mem_insert, reduceCtorEq, false_or,
      mem_image, mem_univ, true_and, Sum.inr.injEq, Sigma.mk.inj_iff]
    have hki := hk i
    refine ⟨fun hs ↦ ⟨i, rfl, heq_of_eq (Fin.ext (by dsimp; omega))⟩, fun ⟨_, rfl, hs⟩ ↦ ?_⟩
    have hval := congrArg Fin.val (eq_of_heq hs); dsimp at hval; omega

private def internalPrev {n : ℕ} {k : Fin n → ℕ} (i : Fin n) (s : Fin (k i - 2)) :
    HingeVertex k :=
  if s.val = 0 then hingeX else cycleInternal i ⟨s.val - 1, by omega⟩

private def internalNext {n : ℕ} {k : Fin n → ℕ} (i : Fin n) (s : Fin (k i - 2)) :
    HingeVertex k :=
  if h : s.val + 1 = k i - 2 then hingeY
  else cycleInternal i ⟨s.val + 1, by have := s.isLt; omega⟩

private theorem internalPrev_ne_internalNext {n : ℕ} {k : Fin n → ℕ} (i : Fin n)
    (s : Fin (k i - 2)) : internalPrev i s ≠ internalNext i s := by
  unfold internalPrev internalNext
  split_ifs with h0 h1 h2
  · simp
  · simp
  · simp
  · simp only [ne_eq, Sum.inr.injEq, Sigma.mk.inj_iff, true_and, heq_eq_eq, Fin.ext_iff]
    omega

private theorem neighborFinset_cycleInternal {n : ℕ} {k : Fin n → ℕ} (i : Fin n)
    (s : Fin (k i - 2)) :
    (hingeGraph k).neighborFinset (cycleInternal i s) = {internalPrev i s, internalNext i s} := by
  ext v; have hs := s.isLt
  rw [mem_neighborFinset, mem_insert, mem_singleton]
  rcases v with ((_ | _) | ⟨j, t⟩)
  · rw [hingeGraph_adj_inr_hingeX]
    by_cases h0 : s.val = 0 <;> by_cases h1 : s.val + 1 = k i - 2 <;>
      simp [internalPrev, internalNext, h0, h1]
  · rw [hingeGraph_adj_inr_hingeY]
    by_cases h0 : s.val = 0 <;> by_cases h1 : s.val + 1 = k i - 2 <;>
      simp [internalPrev, internalNext, h0, h1]
  · rw [hingeGraph_adj_inr_inr]; have ht := t.isLt
    constructor
    · rintro ⟨rfl, hst | hts⟩
      · right; have h1 : ¬ s.val + 1 = k i - 2 := by omega
        simp only [internalNext, h1, ↓reduceDIte]
        congr 2; exact Fin.ext (by dsimp; omega)
      · left; have h0 : ¬ s.val = 0 := by omega
        simp only [internalPrev, h0, ↓reduceIte]
        congr 2; exact Fin.ext (by dsimp; omega)
    · rintro (h | h)
      · by_cases h0 : s.val = 0
        · simp [internalPrev, h0] at h
        · simp only [internalPrev, h0, ↓reduceIte, Sum.inr.injEq, Sigma.mk.inj_iff] at h
          rcases h with ⟨rfl, hfin⟩
          have hval := congrArg Fin.val (eq_of_heq hfin); dsimp at hval
          exact ⟨rfl, Or.inr (by omega)⟩
      · by_cases h1 : s.val + 1 = k i - 2
        · simp [internalNext, h1] at h
        · simp only [internalNext, h1, ↓reduceDIte, Sum.inr.injEq, Sigma.mk.inj_iff] at h
          rcases h with ⟨rfl, hfin⟩
          have hval := congrArg Fin.val (eq_of_heq hfin); dsimp at hval
          exact ⟨rfl, Or.inl (by omega)⟩

/-- Degree of the left shared hinge vertex `hingeX` when all cycles have length at least `3`. -/
theorem degree_hingeX {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i) :
    (hingeGraph k).degree (hingeX (k := k)) = n + 1 := by
  rw [SimpleGraph.degree, neighborFinset_hingeX hk, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun i j h ↦ (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1)]
  simp only [Finset.card_univ, Fintype.card_fin]

/-- Degree of the right shared hinge vertex `hingeY` when all cycles have length at least `3`. -/
theorem degree_hingeY {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i) :
    (hingeGraph k).degree (hingeY (k := k)) = n + 1 := by
  rw [SimpleGraph.degree, neighborFinset_hingeY hk, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun i j h ↦ (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1)]
  simp only [Finset.card_univ, Fintype.card_fin]

/-- Every internal cycle vertex of `hingeGraph k` has degree `2`. -/
theorem degree_cycleInternal {n : ℕ} {k : Fin n → ℕ} (i : Fin n) (s : Fin (k i - 2)) :
    (hingeGraph k).degree (cycleInternal (k := k) i s) = 2 := by
  rw [SimpleGraph.degree, neighborFinset_cycleInternal i s,
    Finset.card_pair (internalPrev_ne_internalNext i s)]

/-- Evaluation of `(hingeGraph k).lapMatrix ℤ *ᵥ r` at an internal vertex `cycleInternal i s`. -/
theorem lapMatrix_mulVec_cycleInternal {n : ℕ} {k : Fin n → ℕ} (r : HingeVertex k → ℤ)
    (i : Fin n) (s : Fin (k i - 2)) :
    ((hingeGraph k).lapMatrix ℤ *ᵥ r) (cycleInternal i s) =
      2 * r (cycleInternal i s) -
        ((if s.val = 0 then r hingeX else r (cycleInternal i ⟨s.val - 1, by omega⟩)) +
          if h : s.val + 1 = k i - 2 then r hingeY
          else r (cycleInternal i ⟨s.val + 1, by have := s.isLt; omega⟩)) := by
  rw [SimpleGraph.lapMatrix_mulVec_apply, degree_cycleInternal,
    neighborFinset_cycleInternal i s, Finset.sum_pair (internalPrev_ne_internalNext i s)]
  simp only [Nat.cast_ofNat, internalPrev, internalNext]
  split_ifs <;> rfl

/-- Total edge count of `hingeGraph k` when all cycles have length at least `3`. -/
theorem card_edgeFinset_hingeGraph {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i) :
    (hingeGraph k).edgeFinset.card = 1 + ∑ i : Fin n, (k i - 1) := by
  have hhand := (hingeGraph k).sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : HingeVertex k, (hingeGraph k).degree v =
      2 * (1 + ∑ i : Fin n, (k i - 1)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sigma]
    change (hingeGraph k).degree hingeY + (hingeGraph k).degree hingeX +
        ∑ i : Fin n, ∑ s : Fin (k i - 2), (hingeGraph k).degree (cycleInternal i s) = _
    rw [degree_hingeY hk, degree_hingeX hk]
    simp only [degree_cycleInternal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    calc
      (n + 1) + (n + 1) + ∑ i : Fin n, (k i - 2) * 2
          = 2 + ∑ i : Fin n, ((k i - 2) * 2 + 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]; omega
      _ = 2 + ∑ i : Fin n, 2 * (k i - 1) := by
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ by have := hk i; omega
      _ = 2 * (1 + ∑ i : Fin n, (k i - 1)) := by rw [← Finset.mul_sum]; omega
  omega

private def hingeOneToFin {k : ℕ} (hk : 3 ≤ k) : HingeVertex ![k] → Fin k
  | Sum.inl false => ⟨0, by omega⟩
  | Sum.inl true => ⟨k - 1, by omega⟩
  | Sum.inr ⟨i, s⟩ =>
    ⟨s.val + 1, by obtain rfl := Subsingleton.elim i 0; have hs : s.val < k - 2 := s.isLt; omega⟩

/-- Single-cycle hinge graph `hingeGraph ![k]` is isomorphic to `SimpleGraph.cycleGraph k` for
`3 ≤ k`. -/
def hingeGraphOneIsoCycleGraph {k : ℕ} (hk : 3 ≤ k) :
    hingeGraph ![k] ≃g SimpleGraph.cycleGraph k where
  toFun := hingeOneToFin hk
  invFun x :=
    if h0 : x.val = 0 then hingeX
    else if h1 : x.val = k - 1 then hingeY
    else cycleInternal 0 ⟨x.val - 1, show x.val - 1 < k - 2 by have := x.isLt; omega⟩
  left_inv := by
    rintro ((_ | _) | ⟨i, s⟩)
    · simp [hingeOneToFin]
    · simp [hingeOneToFin, show k - 1 ≠ 0 by omega]
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      have hs : s.val < k - 2 := s.isLt
      simp only [hingeOneToFin, show s.val + 1 ≠ 0 by omega, show s.val + 1 ≠ k - 1 by omega,
        ↓reduceDIte, add_tsub_cancel_right]
  right_inv x := by
    have hx := x.isLt
    by_cases h0 : x.val = 0
    · simp only [h0, ↓reduceDIte, hingeOneToFin]; exact Fin.ext h0.symm
    · by_cases h1 : x.val = k - 1
      · simp only [h1, show k - 1 ≠ 0 by omega, ↓reduceDIte, hingeOneToFin]; exact Fin.ext h1.symm
      · simp only [h0, h1, ↓reduceDIte, hingeOneToFin]
        exact Fin.ext (show (x.val - 1) + 1 = x.val by omega)
  map_rel_iff' := by
    intro u v; obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
    have sub_val : ∀ a b : Fin (m + 3), (a - b).val =
        if b.val ≤ a.val then a.val - b.val else m + 3 + a.val - b.val := fun a b ↦ by
      have ha := a.isLt; have hb := b.isLt
      change ((m + 3 - b.val) + a.val) % (m + 3) = _
      split_ifs with hba
      · rw [show (m + 3 - b.val) + a.val = (m + 3) + (a.val - b.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · rw [show (m + 3 - b.val) + a.val = m + 3 + a.val - b.val by omega,
          Nat.mod_eq_of_lt (by omega)]
    have hadj_mk : ∀ (a b : ℕ) (ha : a < m + 3) (hb : b < m + 3),
        (SimpleGraph.cycleGraph (m + 3)).Adj ⟨a, ha⟩ ⟨b, hb⟩ ↔
          (if b ≤ a then a - b else m + 3 + a - b) = 1 ∨
            (if a ≤ b then b - a else m + 3 + b - a) = 1 := fun a b _ _ ↦ by
      rw [SimpleGraph.cycleGraph_adj', sub_val, sub_val]
    rcases u with ((_ | _) | ⟨i, s⟩) <;> rcases v with ((_ | _) | ⟨j, t⟩)
    · simp [hingeOneToFin]
    · dsimp only [Equiv.coe_fn_mk, hingeOneToFin]; rw [hadj_mk, hingeGraph_adj_inl_inl]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, iff_true]; split_ifs <;> omega
    · obtain rfl := Subsingleton.elim j 0; have ht : t.val < m + 1 := t.isLt
      dsimp only [Equiv.coe_fn_mk, hingeOneToFin]; rw [hadj_mk]
      change _ ↔ t.val = 0; split_ifs <;> omega
    · dsimp only [Equiv.coe_fn_mk, hingeOneToFin]; rw [hadj_mk, hingeGraph_adj_inl_inl]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, iff_true]; split_ifs <;> omega
    · simp [hingeOneToFin]
    · obtain rfl := Subsingleton.elim j 0; have ht : t.val < m + 1 := t.isLt
      dsimp only [Equiv.coe_fn_mk, hingeOneToFin]; rw [hadj_mk]
      change _ ↔ t.val + 1 = m + 1; split_ifs <;> omega
    · obtain rfl := Subsingleton.elim i 0; have hs : s.val < m + 1 := s.isLt
      dsimp only [Equiv.coe_fn_mk, hingeOneToFin]; rw [hadj_mk]
      change _ ↔ s.val = 0; split_ifs <;> omega
    · obtain rfl := Subsingleton.elim i 0; have hs : s.val < m + 1 := s.isLt
      dsimp only [Equiv.coe_fn_mk, hingeOneToFin]; rw [hadj_mk]
      change _ ↔ s.val + 1 = m + 1; split_ifs <;> omega
    · obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
      have hs : s.val < m + 1 := s.isLt; have ht : t.val < m + 1 := t.isLt
      dsimp only [Equiv.coe_fn_mk, hingeOneToFin]; rw [hadj_mk, hingeGraph_adj_inr_inr]
      simp only [true_and]; split_ifs <;> omega

private def hingeFlipFun {n : ℕ} (k : Fin n → ℕ) : HingeVertex k → HingeVertex k
  | Sum.inl b => Sum.inl (!b)
  | Sum.inr ⟨i, s⟩ => Sum.inr ⟨i, ⟨k i - 3 - s.val, by have := s.isLt; omega⟩⟩

private theorem hingeFlipFun_involutive {n : ℕ} (k : Fin n → ℕ) :
    Function.Involutive (hingeFlipFun k)
  | Sum.inl b => by simp [hingeFlipFun]
  | Sum.inr ⟨i, s⟩ => by
      simp only [hingeFlipFun, Sum.inr.injEq, Sigma.mk.inj_iff, true_and, heq_eq_eq]
      exact Fin.ext (by dsimp; have := s.isLt; omega)

/-- Graph automorphism of `hingeGraph k` swapping `hingeX ↔ hingeY` and reversing every cycle. -/
def hingeFlipIso {n : ℕ} (k : Fin n → ℕ) : hingeGraph k ≃g hingeGraph k where
  toFun := hingeFlipFun k
  invFun := hingeFlipFun k
  left_inv x := hingeFlipFun_involutive k x
  right_inv x := hingeFlipFun_involutive k x
  map_rel_iff' := by
    rintro ((_ | _) | ⟨i, s⟩) ((_ | _) | ⟨j, t⟩) <;> dsimp only [Equiv.coe_fn_mk, hingeFlipFun]
    · simp
    · simp
    · have := t.isLt; simp; omega
    · simp
    · simp
    · have := t.isLt; simp; omega
    · have := s.isLt; simp; omega
    · have := s.isLt; simp; omega
    · have := s.isLt; have := t.isLt
      simp only [hingeGraph_adj_inr_inr]
      constructor <;> (rintro ⟨rfl, h⟩; refine ⟨rfl, ?_⟩; omega)

/-- `hingeFlipIso k` sends `hingeX` to `hingeY`. -/
@[simp] theorem hingeFlipIso_hingeX {n : ℕ} (k : Fin n → ℕ) : hingeFlipIso k hingeX = hingeY := by
  rfl

/-- `hingeFlipIso k` sends `hingeY` to `hingeX`. -/
@[simp] theorem hingeFlipIso_hingeY {n : ℕ} (k : Fin n → ℕ) : hingeFlipIso k hingeY = hingeX := by
  rfl

/-- `hingeFlipIso k` reverses internal cycle indices on each cycle `i`. -/
@[simp] theorem hingeFlipIso_cycleInternal {n : ℕ} (k : Fin n → ℕ) (i : Fin n)
    (s : Fin (k i - 2)) :
    hingeFlipIso k (cycleInternal i s) =
      cycleInternal i ⟨k i - 3 - s.val, by have := s.isLt; omega⟩ := by rfl

/-! ### 2. Special Degree-Zero Divisors -/

/-- The first internal vertex (`s = 0`, adjacent to `hingeX`) on cycle `i` when `3 ≤ k i`. -/
def firstInternal {n : ℕ} {k : Fin n → ℕ} (i : Fin n) (hi : 3 ≤ k i) : HingeVertex k :=
  cycleInternal i ⟨0, by omega⟩

/-- Definitional equation for `firstInternal`. -/
theorem firstInternal_def {n : ℕ} {k : Fin n → ℕ} (i : Fin n) (hi : 3 ≤ k i) :
    firstInternal (k := k) i hi = cycleInternal i ⟨0, by omega⟩ := by rfl

/-- `firstInternal i hi` is distinct from `hingeX`. -/
@[simp] theorem firstInternal_ne_hingeX {n : ℕ} {k : Fin n → ℕ} (i : Fin n) (hi : 3 ≤ k i) :
    firstInternal (k := k) i hi ≠ hingeX := by simp [firstInternal_def]

/-- `hingeX` is distinct from `firstInternal i hi`. -/
@[simp] theorem hingeX_ne_firstInternal {n : ℕ} {k : Fin n → ℕ} (i : Fin n) (hi : 3 ≤ k i) :
    hingeX ≠ firstInternal (k := k) i hi := by simp [firstInternal_def]

/-- `firstInternal i hi` is distinct from `hingeY`. -/
@[simp] theorem firstInternal_ne_hingeY {n : ℕ} {k : Fin n → ℕ} (i : Fin n) (hi : 3 ≤ k i) :
    firstInternal (k := k) i hi ≠ hingeY := by simp [firstInternal_def]

/-- `hingeY` is distinct from `firstInternal i hi`. -/
@[simp] theorem hingeY_ne_firstInternal {n : ℕ} {k : Fin n → ℕ} (i : Fin n) (hi : 3 ≤ k i) :
    hingeY ≠ firstInternal (k := k) i hi := by simp [firstInternal_def]

/-- `firstInternal` is injective in the cycle index `i`. -/
@[simp] theorem firstInternal_inj {n : ℕ} {k : Fin n → ℕ} {i j : Fin n} {hi : 3 ≤ k i}
    {hj : 3 ≤ k j} :
    firstInternal (k := k) i hi = firstInternal (k := k) j hj ↔ i = j := by
  rw [firstInternal_def, firstInternal_def, Sum.inr.injEq, Sigma.mk.inj_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ by subst h; exact ⟨rfl, HEq.rfl⟩⟩

/-- `hingeX` is adjacent to `firstInternal i hi` on every cycle `i`. -/
@[simp] theorem hingeGraph_adj_hingeX_firstInternal {n : ℕ} {k : Fin n → ℕ} (i : Fin n)
    (hi : 3 ≤ k i) : (hingeGraph k).Adj hingeX (firstInternal i hi) := by simp [firstInternal_def]

/-- `firstInternal i hi` is adjacent to `hingeX` on every cycle `i`. -/
@[simp] theorem hingeGraph_adj_firstInternal_hingeX {n : ℕ} {k : Fin n → ℕ} (i : Fin n)
    (hi : 3 ≤ k i) : (hingeGraph k).Adj (firstInternal i hi) hingeX := by simp [firstInternal_def]

/-- Shared-edge divisor `δ_{x,y}` placing `1` at `hingeX` and `-1` at `hingeY`. -/
def hingeDelta {n : ℕ} (k : Fin n → ℕ) : HingeVertex k → ℤ :=
  Pi.single hingeX 1 - Pi.single hingeY 1

/-- Definitional equation for `hingeDelta`. -/
theorem hingeDelta_def {n : ℕ} (k : Fin n → ℕ) :
    hingeDelta k = Pi.single hingeX 1 - Pi.single hingeY 1 := by rfl

/-- Coordinatewise evaluation of `hingeDelta`. -/
@[simp] theorem hingeDelta_apply {n : ℕ} (k : Fin n → ℕ) (v : HingeVertex k) :
    hingeDelta k v = if v = hingeX then 1 else if v = hingeY then -1 else 0 := by
  rw [hingeDelta_def, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
  split_ifs with h1 h2
  · cases h1.symm.trans h2
  · rfl
  · rfl
  · rfl

/-- `hingeDelta k` has degree zero. -/
theorem sum_hingeDelta_eq_zero {n : ℕ} (k : Fin n → ℕ) :
    ∑ v : HingeVertex k, hingeDelta k v = 0 := by
  rw [hingeDelta_def]; simp [Finset.sum_sub_distrib]

/-- Bundled degree-zero shared-edge divisor `δ_{x,y}` in `SimpleGraph.degZeroDivisors`. -/
def hingeDeltaDiv {n : ℕ} (k : Fin n → ℕ) : degZeroDivisors (HingeVertex k) :=
  SimpleGraph.deltaDivisor hingeX hingeY

/-- Underlying function of `hingeDeltaDiv`. -/
@[simp] theorem coe_hingeDeltaDiv {n : ℕ} (k : Fin n → ℕ) :
    ((hingeDeltaDiv k : degZeroDivisors (HingeVertex k)) : HingeVertex k → ℤ) = hingeDelta k := by
  simp [hingeDeltaDiv, hingeDelta_def]

/-- Cycle-adjacent divisor `ε_{x,y,i}` placing `1` at `firstInternal i` and `-1` at `hingeX`. -/
def hingeEpsilon {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (hi : 3 ≤ k i) : HingeVertex k → ℤ :=
  Pi.single (firstInternal i hi) 1 - Pi.single hingeX 1

/-- Definitional equation for `hingeEpsilon`. -/
theorem hingeEpsilon_def {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (hi : 3 ≤ k i) :
    hingeEpsilon k i hi = Pi.single (firstInternal i hi) 1 - Pi.single hingeX 1 := by rfl

/-- Coordinatewise evaluation of `hingeEpsilon`. -/
@[simp] theorem hingeEpsilon_apply {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (hi : 3 ≤ k i)
    (v : HingeVertex k) :
    hingeEpsilon k i hi v =
      if v = firstInternal i hi then 1 else if v = hingeX then -1 else 0 := by
  rw [hingeEpsilon_def, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) (firstInternal_ne_hingeX i hi)
  · rfl
  · rfl
  · rfl

/-- `hingeEpsilon k i hi` has degree zero. -/
theorem sum_hingeEpsilon_eq_zero {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (hi : 3 ≤ k i) :
    ∑ v : HingeVertex k, hingeEpsilon k i hi v = 0 := by
  rw [hingeEpsilon_def]; simp [Finset.sum_sub_distrib]

/-- Bundled degree-zero cycle-adjacent divisor `ε_{x,y,i}` in `SimpleGraph.degZeroDivisors`. -/
def hingeEpsilonDiv {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (hi : 3 ≤ k i) :
    degZeroDivisors (HingeVertex k) :=
  SimpleGraph.deltaDivisor (firstInternal i hi) hingeX

/-- Underlying function of `hingeEpsilonDiv`. -/
@[simp] theorem coe_hingeEpsilonDiv {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (hi : 3 ≤ k i) :
    ((hingeEpsilonDiv k i hi : degZeroDivisors (HingeVertex k)) : HingeVertex k → ℤ) =
      hingeEpsilon k i hi := by
  simp [hingeEpsilonDiv, hingeEpsilon_def]

/-- Inter-cycle divisor `η_{x,y}` placing `1` at `firstInternal i` and `-1` at `firstInternal j`. -/
def hingeEta {n : ℕ} (k : Fin n → ℕ) (i j : Fin n) (hi : 3 ≤ k i) (hj : 3 ≤ k j) :
    HingeVertex k → ℤ :=
  Pi.single (firstInternal i hi) 1 - Pi.single (firstInternal j hj) 1

/-- Definitional equation for `hingeEta`. -/
theorem hingeEta_def {n : ℕ} (k : Fin n → ℕ) (i j : Fin n) (hi : 3 ≤ k i) (hj : 3 ≤ k j) :
    hingeEta k i j hi hj =
      Pi.single (firstInternal i hi) 1 - Pi.single (firstInternal j hj) 1 := by rfl

/-- Coordinatewise evaluation of `hingeEta`. -/
@[simp] theorem hingeEta_apply {n : ℕ} (k : Fin n → ℕ) (i j : Fin n) (hi : 3 ≤ k i) (hj : 3 ≤ k j)
    (v : HingeVertex k) :
    hingeEta k i j hi hj v =
      (if v = firstInternal i hi then 1 else 0) -
        if v = firstInternal j hj then 1 else 0 := by
  rw [hingeEta_def, Pi.sub_apply, Pi.single_apply, Pi.single_apply]

/-- `hingeEta k i j hi hj` has degree zero. -/
theorem sum_hingeEta_eq_zero {n : ℕ} (k : Fin n → ℕ) (i j : Fin n) (hi : 3 ≤ k i)
    (hj : 3 ≤ k j) : ∑ v : HingeVertex k, hingeEta k i j hi hj v = 0 := by
  rw [hingeEta_def]; simp [Finset.sum_sub_distrib]

/-- Bundled degree-zero inter-cycle divisor `η_{x,y}` in `SimpleGraph.degZeroDivisors`. -/
def hingeEtaDiv {n : ℕ} (k : Fin n → ℕ) (i j : Fin n) (hi : 3 ≤ k i) (hj : 3 ≤ k j) :
    degZeroDivisors (HingeVertex k) :=
  SimpleGraph.deltaDivisor (firstInternal i hi) (firstInternal j hj)

/-- Underlying function of `hingeEtaDiv`. -/
@[simp] theorem coe_hingeEtaDiv {n : ℕ} (k : Fin n → ℕ) (i j : Fin n) (hi : 3 ≤ k i)
    (hj : 3 ≤ k j) :
    ((hingeEtaDiv k i j hi hj : degZeroDivisors (HingeVertex k)) : HingeVertex k → ℤ) =
      hingeEta k i j hi hj := by
  simp [hingeEtaDiv, hingeEta_def]

/-- Subtracting two `hingeEpsilon` divisors cancels `hingeX` and yields `hingeEta`. -/
theorem hingeEpsilon_sub_hingeEpsilon_eq_hingeEta {n : ℕ} (k : Fin n → ℕ) (i j : Fin n)
    (hi : 3 ≤ k i) (hj : 3 ≤ k j) :
    hingeEpsilon k i hi - hingeEpsilon k j hj = hingeEta k i j hi hj := by
  rw [hingeEpsilon_def, hingeEpsilon_def, hingeEta_def]; abel

/-- Swapping the two cycle indices negates `hingeEta`. -/
theorem neg_hingeEta {n : ℕ} (k : Fin n → ℕ) (i j : Fin n) (hi : 3 ≤ k i) (hj : 3 ≤ k j) :
    -hingeEta k i j hi hj = hingeEta k j i hj hi := by
  rw [hingeEta_def, hingeEta_def]; abel

/-- Consecutive inter-cycle basis divisor `η_{x,y,r}` between cycles `r` and `r + 1`. -/
def hingeEtaAdj {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 3 ≤ k i) (r : Fin (n - 1)) :
    HingeVertex k → ℤ :=
  hingeEta k ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ (hk _) (hk _)

/-- Definitional equation for `hingeEtaAdj`. -/
theorem hingeEtaAdj_def {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 3 ≤ k i) (r : Fin (n - 1)) :
    hingeEtaAdj k hk r =
      hingeEta k ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ (hk _) (hk _) := by rfl

/-- Coordinatewise evaluation of `hingeEtaAdj`. -/
@[simp] theorem hingeEtaAdj_apply {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 3 ≤ k i) (r : Fin (n - 1))
    (v : HingeVertex k) :
    hingeEtaAdj k hk r v =
      hingeEta k ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ (hk _) (hk _) v := by rfl

/-- `hingeEtaAdj k hk r` has degree zero. -/
theorem sum_hingeEtaAdj_eq_zero {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 3 ≤ k i)
    (r : Fin (n - 1)) : ∑ v : HingeVertex k, hingeEtaAdj k hk r v = 0 := by
  rw [hingeEtaAdj_def, sum_hingeEta_eq_zero]

/-- Bundled degree-zero consecutive inter-cycle basis divisor `η_{x,y,r}`. -/
def hingeEtaAdjDiv {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 3 ≤ k i) (r : Fin (n - 1)) :
    degZeroDivisors (HingeVertex k) :=
  hingeEtaDiv k ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ (hk _) (hk _)

/-- Underlying function of `hingeEtaAdjDiv`. -/
@[simp] theorem coe_hingeEtaAdjDiv {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 3 ≤ k i)
    (r : Fin (n - 1)) :
    ((hingeEtaAdjDiv k hk r : degZeroDivisors (HingeVertex k)) : HingeVertex k → ℤ) =
      hingeEtaAdj k hk r := by
  rw [hingeEtaAdjDiv, coe_hingeEtaDiv, hingeEtaAdj_def]

/-! ### 3. Consecutive Chip-Firing Process -/

/-- Consecutive chip-firing vector along cycle `i`, firing `cycleInternal i s` a total of
`k i - 2 - s` times (`k i - 2, k i - 3, …, 1`) and all other vertices `0` times. -/
def consecutiveFiringVec {n : ℕ} (k : Fin n → ℕ) (i : Fin n) : HingeVertex k → ℤ
  | Sum.inl _ => 0
  | Sum.inr ⟨j, s⟩ => if j = i then (k i - 2 - s.val : ℤ) else 0

/-- Definitional equation for `consecutiveFiringVec`. -/
theorem consecutiveFiringVec_def {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (v : HingeVertex k) :
    consecutiveFiringVec k i v =
      match v with
      | Sum.inl _ => 0
      | Sum.inr ⟨j, s⟩ => if j = i then (k i - 2 - s.val : ℤ) else 0 := by rfl

/-- `consecutiveFiringVec` vanishes at the shared hinge vertices `Sum.inl b`. -/
@[simp] theorem consecutiveFiringVec_inl {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (b : Bool) :
    consecutiveFiringVec k i (Sum.inl b) = 0 := by rfl

/-- Evaluation of `consecutiveFiringVec` on internal cycle vertices. -/
@[simp] theorem consecutiveFiringVec_cycleInternal {n : ℕ} (k : Fin n → ℕ) (i j : Fin n)
    (s : Fin (k j - 2)) :
    consecutiveFiringVec k i (cycleInternal j s) =
      if j = i then (k i - 2 - s.val : ℤ) else 0 := by rfl

/-- Exact action of `(hingeGraph k).lapMatrix ℤ` on `consecutiveFiringVec k i`. -/
theorem lapMatrix_mulVec_consecutiveFiringVec {n : ℕ} (k : Fin n → ℕ) (i : Fin n)
    (hi : 3 ≤ k i) :
    (hingeGraph k).lapMatrix ℤ *ᵥ consecutiveFiringVec k i =
      ((k i : ℤ) - 1) • Pi.single (firstInternal i hi) 1 -
        ((k i : ℤ) - 2) • Pi.single hingeX 1 - Pi.single hingeY 1 := by
  ext w; rw [SimpleGraph.lapMatrix_mulVec_apply]
  rcases w with ((_ | _) | ⟨j, s⟩)
  · change ↑((hingeGraph k).degree hingeX) * consecutiveFiringVec k i hingeX -
        ∑ u ∈ (hingeGraph k).neighborFinset hingeX, consecutiveFiringVec k i u = _
    have hsub : ∑ u ∈ (hingeGraph k).neighborFinset hingeX, consecutiveFiringVec k i u =
        consecutiveFiringVec k i (firstInternal i hi) := by
      refine Finset.sum_eq_single (firstInternal i hi) (fun u hu hne ↦ ?_) (fun hnot ↦ ?_)
      · rw [mem_neighborFinset] at hu
        rcases u with ((_ | _) | ⟨m, t⟩)
        · exact absurd hu (by simp)
        · rfl
        · rw [hingeGraph_adj_hingeX_inr] at hu; rw [consecutiveFiringVec_cycleInternal]
          split_ifs with hmi
          · subst hmi
            have ht : t = ⟨0, by omega⟩ := Fin.ext hu
            exact absurd (by rw [firstInternal_def, ht]) hne
          · rfl
      · exact absurd ((mem_neighborFinset _ _ _).mpr (hingeGraph_adj_hingeX_firstInternal i hi))
          hnot
    rw [hsub, firstInternal_def, consecutiveFiringVec_cycleInternal]; simp
  · change ↑((hingeGraph k).degree hingeY) * consecutiveFiringVec k i hingeY -
        ∑ u ∈ (hingeGraph k).neighborFinset hingeY, consecutiveFiringVec k i u = _
    let lastI : HingeVertex k := cycleInternal i ⟨k i - 3, by omega⟩
    have hsub : ∑ u ∈ (hingeGraph k).neighborFinset hingeY, consecutiveFiringVec k i u =
        consecutiveFiringVec k i lastI := by
      refine Finset.sum_eq_single lastI (fun u hu hne ↦ ?_) (fun hnot ↦ ?_)
      · rw [mem_neighborFinset] at hu
        rcases u with ((_ | _) | ⟨m, t⟩)
        · rfl
        · exact absurd hu (by simp)
        · rw [hingeGraph_adj_hingeY_inr] at hu; rw [consecutiveFiringVec_cycleInternal]
          split_ifs with hmi
          · subst hmi
            have ht : t = ⟨k m - 3, by omega⟩ := Fin.ext (by dsimp; omega)
            exact absurd (by simp [lastI, ht]) hne
          · rfl
      · have hadj : (hingeGraph k).Adj hingeY lastI := by simp [lastI]; omega
        exact absurd ((mem_neighborFinset _ _ _).mpr hadj) hnot
    have hsum : ∑ u ∈ (hingeGraph k).neighborFinset hingeY, consecutiveFiringVec k i u = 1 := by
      rw [hsub]; simp only [lastI, consecutiveFiringVec_cycleInternal, ↓reduceIte]; omega
    rw [hsum]; simp
  · change ↑((hingeGraph k).degree (cycleInternal j s)) *
          consecutiveFiringVec k i (cycleInternal j s) -
        ∑ u ∈ (hingeGraph k).neighborFinset (cycleInternal j s),
          consecutiveFiringVec k i u =
      ((((k i : ℤ) - 1) • (Pi.single (firstInternal i hi) 1 : HingeVertex k → ℤ) -
        ((k i : ℤ) - 2) • (Pi.single hingeX 1 : HingeVertex k → ℤ) -
        (Pi.single hingeY 1 : HingeVertex k → ℤ)) : HingeVertex k → ℤ) (cycleInternal j s)
    rw [degree_cycleInternal, neighborFinset_cycleInternal,
      Finset.sum_pair (internalPrev_ne_internalNext j s)]
    have hs := s.isLt
    by_cases hji : j = i
    · subst hji
      have hnext : consecutiveFiringVec k j (internalNext j s) = (k j : ℤ) - 3 - s.val := by
        unfold internalNext; split_ifs <;> simp <;> omega
      rw [hnext, consecutiveFiringVec_cycleInternal]; simp only [↓reduceIte]
      by_cases hs0 : s.val = 0
      · have hprev : consecutiveFiringVec k j (internalPrev j s) = 0 := by simp [internalPrev, hs0]
        have hfirst : cycleInternal j s = firstInternal j hi := by
          rw [firstInternal_def]; congr 2; exact Fin.ext hs0
        rw [hprev, hfirst, hs0]; simp; ring
      · have hprev : consecutiveFiringVec k j (internalPrev j s) = (k j : ℤ) - 1 - s.val := by
          simp [internalPrev, hs0]; omega
        have hne_first : cycleInternal (k := k) j s ≠ firstInternal j hi := by
          rw [firstInternal_def]; intro h
          exact hs0 (congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2))
        rw [hprev]; simp [Pi.single_eq_of_ne hne_first]; ring
    · have hprev : consecutiveFiringVec k i (internalPrev j s) = 0 := by
        unfold internalPrev; split_ifs <;> simp [hji]
      have hnext : consecutiveFiringVec k i (internalNext j s) = 0 := by
        unfold internalNext; split_ifs <;> simp [hji]
      have hne_first : cycleInternal (k := k) j s ≠ firstInternal i hi := by
        rw [firstInternal_def]; intro h; exact hji (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
      rw [hprev, hnext, consecutiveFiringVec_cycleInternal]
      simp [hji, Pi.single_eq_of_ne hne_first]

/-- Consecutive chip-firing along cycle `i` transforms `(k i - 1) • hingeEpsilon k i hi` into
`-hingeDelta k`. -/
theorem chipFire_hingeEpsilon_consecutiveFiringVec {n : ℕ} (k : Fin n → ℕ) (i : Fin n)
    (hi : 3 ≤ k i) :
    (hingeGraph k).chipFire ((k i - 1 : ℤ) • hingeEpsilon k i hi)
        (consecutiveFiringVec k i) = -hingeDelta k := by
  rw [SimpleGraph.chipFire_def, lapMatrix_mulVec_consecutiveFiringVec k i hi,
    hingeEpsilon_def, hingeDelta_def]
  ext v; simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

/-- Consecutive chip-firing along cycle `i` and opposite consecutive borrowing along cycle `j`
annihilates `(k i - 1) • hingeEta k i j hi hj` whenever `k i = k j`. -/
theorem chipFire_hingeEta_consecutiveFiringVec {n : ℕ} (k : Fin n → ℕ) (i j : Fin n)
    (hi : 3 ≤ k i) (hj : 3 ≤ k j) (hkij : k i = k j) :
    (hingeGraph k).chipFire ((k i - 1 : ℤ) • hingeEta k i j hi hj)
        (consecutiveFiringVec k i - consecutiveFiringVec k j) = 0 := by
  rw [SimpleGraph.chipFire_def, Matrix.mulVec_sub,
    lapMatrix_mulVec_consecutiveFiringVec k i hi,
    lapMatrix_mulVec_consecutiveFiringVec k j hj, hingeEta_def, ← hkij]
  ext v; simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring

end Papers.arxiv_2210_01793
