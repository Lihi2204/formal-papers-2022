module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Liu, Yonglong Li, Pengfei Huang, Paul H.
   Siegel, "Rate-Constrained Shaping Codes for Finite-State Channels With Cost",
   arXiv:2205.03731 (v1), https://arxiv.org/abs/2205.03731v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Noiseless Finite-State Costly Channels (`arXiv:2205.03731v1`, Section II)

This module formalizes Section II of Liu–Li–Huang–Siegel (`arXiv:2205.03731v1`), defining
noiseless finite-state channels with nonnegative edge costs (`CostlyChannel`), edge-sequence and
walk costs, cost-uniform vs. cost-diverse graphs (together with the potential characterization),
cost-0 cycles, the SLC NAND flash memory channel (Example 1, Table I, Fig. 1), and the one-step
cost-enumerator matrix $D(S)$, along with a proof of the missing `w(e_{ij})` factor in the
background Equation (5) of `paper.tex:396`.

## Main declarations

- `CostlyChannel`, `walkCost`, `walkAvgCost`, `IsValidEdgeSeq`, `edgeSeqCost`, `edgeSeqAvgCost`.
- `IsCostUniform`, `IsCostDiverse`, `isCostUniform_iff_exists_potential`, `HasCostZeroCycle`,
  `NoCostZeroCycle`, `exists_walkCost_ge_div_card_of_noCostZeroCycle`.
- `costEnumMatrix`, `flashGraph`, `flashMemoryChannel`, `flashMemoryChannel_noCostZeroCycle`,
  `flashMemoryChannel_isCostDiverse`.
- `literalEq5RHS`, `repairedEq5RHS`, `literalEq5RHS_eq_one`, `flashMemoryChannel_eq5_discrepancy`.

## Source correspondence

- `paper.tex:309-396`: Section II channel model, Example 1
  (Table I, Fig. 1), Equation (3) ($D(S)$), and background Equation (5).

## Formalization Notes

- Background Equation (5) (`paper.tex:396`) omits `w(e_{ij})` inside the sum; `literalEq5RHS`
  evaluates identically to `1` (`flashMemoryChannel_eq5_discrepancy` gives `1` vs true `3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03731

open scoped BigOperators Matrix
open TauCeti

/-- A noiseless finite-state costly channel over a finite vertex type `V`, consisting of a
directed graph `graph : Digraph V` (at most one directed edge per ordered pair `(u, v)`), a
nonnegative edge-cost function `cost : V → V → ℝ`, and irreducibility of `graph`. -/
structure CostlyChannel (V : Type*) [Fintype V] where
  /-- Underlying directed state graph `ℋ = (𝒱, ℰ)`. -/
  graph : Digraph V
  /-- Edge cost `w(e_{ij}) ≥ 0` assigned to ordered pairs `(i, j)`. -/
  cost : V → V → ℝ
  /-- Every edge cost is nonnegative. -/
  cost_nonneg : ∀ u v, 0 ≤ cost u v
  /-- The channel graph is irreducible (strongly connected). -/
  irreducible : (graph.adjMatrix ℝ).IsIrreducible

section WalksAndSequences

variable {V : Type*} [Fintype V] (ch : CostlyChannel V)

/-- Total cost $W(p)$ of a directed walk `p` in `ch.graph`. -/
@[expose] def walkCost {s t : V} (p : ArrowWalk ch.graph.AdjHom s t) : ℝ :=
  (p.arrows.map fun a ↦ ch.cost a.1 a.2.1).sum

lemma walkCost_def {s t : V} (p : ArrowWalk ch.graph.AdjHom s t) :
    walkCost ch p = (p.arrows.map fun a ↦ ch.cost a.1 a.2.1).sum := rfl

@[simp]
lemma walkCost_nil (s : V) : walkCost ch (ArrowWalk.nil s) = 0 := by
  simp [walkCost]

@[simp]
lemma walkCost_cons {s t x : V} (p : ArrowWalk ch.graph.AdjHom s t)
    (e : ch.graph.AdjHom t x) :
    walkCost ch (p.cons e) = walkCost ch p + ch.cost t x := by
  simp [walkCost]

@[simp]
lemma walkCost_comp {s t x : V} (p : ArrowWalk ch.graph.AdjHom s t)
    (q : ArrowWalk ch.graph.AdjHom t x) :
    walkCost ch (p.comp q) = walkCost ch p + walkCost ch q := by
  simp [walkCost, ArrowWalk.arrows_comp, List.sum_append]

lemma walkCost_nonneg {s t : V} (p : ArrowWalk ch.graph.AdjHom s t) :
    0 ≤ walkCost ch p := by
  rw [walkCost_def]
  exact List.sum_nonneg fun x hx ↦ by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact ch.cost_nonneg a.1 a.2.1

private lemma list_sum_eq_zero_iff_of_nonneg :
    ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x) → (l.sum = 0 ↔ ∀ x ∈ l, x = 0)
  | [], _ => by simp
  | a :: l, h => by
    have ha : 0 ≤ a := h a (List.mem_cons_self)
    have hl : ∀ x ∈ l, 0 ≤ x := fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    have hsum_nn : 0 ≤ l.sum := List.sum_nonneg hl
    rw [List.sum_cons, List.forall_mem_cons]
    constructor
    · intro h0
      have ha0 : a = 0 := by linarith
      have hl0 : l.sum = 0 := by linarith
      exact ⟨ha0, (list_sum_eq_zero_iff_of_nonneg l hl).mp hl0⟩
    · rintro ⟨ha0, hl0⟩
      rw [ha0, (list_sum_eq_zero_iff_of_nonneg l hl).mpr hl0, add_zero]

lemma walkCost_eq_zero_iff {s t : V} (p : ArrowWalk ch.graph.AdjHom s t) :
    walkCost ch p = 0 ↔ ∀ a ∈ p.arrows, ch.cost a.1 a.2.1 = 0 := by
  rw [walkCost_def, list_sum_eq_zero_iff_of_nonneg]
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  · intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact ch.cost_nonneg a.1 a.2.1

lemma walkCost_pos_iff {s t : V} (p : ArrowWalk ch.graph.AdjHom s t) :
    0 < walkCost ch p ↔ ∃ a ∈ p.arrows, 0 < ch.cost a.1 a.2.1 := by
  have hnonneg : 0 ≤ walkCost ch p := walkCost_nonneg ch p
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : ∀ a ∈ p.arrows, ch.cost a.1 a.2.1 = 0 := fun a ha ↦
      le_antisymm (hnone a ha) (ch.cost_nonneg a.1 a.2.1)
    linarith [(walkCost_eq_zero_iff ch p).mpr hzero]
  · rintro ⟨a, ha, hpos⟩
    by_contra hle
    have hzero : walkCost ch p = 0 := le_antisymm (not_lt.mp hle) hnonneg
    have ha0 := (walkCost_eq_zero_iff ch p).mp hzero a ha
    linarith

/-- Average cost $A(p) = W(p) / |p|$ of a directed walk `p` (`paper.tex:360-363`). -/
@[expose] def walkAvgCost {s t : V} (p : ArrowWalk ch.graph.AdjHom s t) : ℝ :=
  walkCost ch p / (p.length : ℝ)

lemma walkAvgCost_def {s t : V} (p : ArrowWalk ch.graph.AdjHom s t) :
    walkAvgCost ch p = walkCost ch p / (p.length : ℝ) := rfl

lemma walkAvgCost_nonneg {s t : V} (p : ArrowWalk ch.graph.AdjHom s t) :
    0 ≤ walkAvgCost ch p :=
  div_nonneg (walkCost_nonneg ch p) (Nat.cast_nonneg _)

/-- Predicate that an edge list `es : List (V × V)` is a valid directed edge sequence in
`ch.graph`. -/
def IsValidEdgeSeq (es : List (V × V)) : Prop :=
  (∀ e ∈ es, ch.graph.Adj e.1 e.2) ∧ es.IsChain (fun e₁ e₂ ↦ e₁.2 = e₂.1)

lemma isValidEdgeSeq_def (es : List (V × V)) :
    IsValidEdgeSeq ch es ↔
      (∀ e ∈ es, ch.graph.Adj e.1 e.2) ∧ es.IsChain (fun e₁ e₂ ↦ e₁.2 = e₂.1) := Iff.rfl

/-- Edge list traversed by a directed walk `p`. -/
@[expose] def walkEdges {s t : V} (p : ArrowWalk ch.graph.AdjHom s t) : List (V × V) :=
  p.arrows.map fun a ↦ (a.1, a.2.1)

lemma walkEdges_def {s t : V} (p : ArrowWalk ch.graph.AdjHom s t) :
    walkEdges ch p = p.arrows.map fun a ↦ (a.1, a.2.1) := rfl

@[simp]
lemma walkEdges_nil (s : V) : walkEdges ch (ArrowWalk.nil s) = [] := by
  simp [walkEdges]

@[simp]
lemma walkEdges_cons {s t x : V} (p : ArrowWalk ch.graph.AdjHom s t)
    (e : ch.graph.AdjHom t x) :
    walkEdges ch (p.cons e) = walkEdges ch p ++ [(t, x)] := by
  simp [walkEdges]

@[simp]
lemma walkEdges_comp {s t x : V} (p : ArrowWalk ch.graph.AdjHom s t)
    (q : ArrowWalk ch.graph.AdjHom t x) :
    walkEdges ch (p.comp q) = walkEdges ch p ++ walkEdges ch q := by
  simp [walkEdges, ArrowWalk.arrows_comp]

@[simp]
lemma length_walkEdges {s t : V} (p : ArrowWalk ch.graph.AdjHom s t) :
    (walkEdges ch p).length = p.length := by
  simp [walkEdges]

private lemma walkEdges_head_last_of_pos :
    ∀ {s t : V} (p : ArrowWalk ch.graph.AdjHom s t), 0 < p.length →
      (∀ e ∈ walkEdges ch p, ch.graph.Adj e.1 e.2) ∧
        (walkEdges ch p).IsChain (fun e₁ e₂ ↦ e₁.2 = e₂.1) ∧
        (walkEdges ch p).head?.map Prod.fst = some s ∧
        (walkEdges ch p).getLast?.map Prod.snd = some t := by
  let _ : Quiver V := ⟨ch.graph.AdjHom⟩
  intro s t p
  induction p with
  | nil => intro h; simp at h
  | @cons u t' q e ih =>
    intro _
    cases q with
    | nil => simp [walkEdges, e.down]
    | @cons w _ q' e₁ =>
      have ih' := ih (by simp)
      rcases ih' with ⟨hadj, hchain, hhead, hlast⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro edge hedge
        rw [walkEdges_cons, List.mem_append, List.mem_singleton] at hedge
        exact hedge.elim (hadj edge) (fun h ↦ h ▸ e.down)
      · rw [walkEdges_cons]
        refine hchain.append (List.isChain_singleton _) fun x hx y hy ↦ ?_
        have hy_eq : (u, t') = y := by simpa using hy
        subst hy_eq
        rw [Option.mem_def] at hx
        rw [hx, Option.map_some, Option.some.injEq] at hlast
        exact hlast
      · rw [walkEdges_cons, List.head?_append_of_ne_nil _ (by simp [walkEdges])]
        exact hhead
      · simp [walkEdges]

lemma isValidEdgeSeq_walkEdges {s t : V} (p : ArrowWalk ch.graph.AdjHom s t) :
    IsValidEdgeSeq ch (walkEdges ch p) := by
  let _ : Quiver V := ⟨ch.graph.AdjHom⟩
  cases p with
  | nil => simp [isValidEdgeSeq_def]
  | cons q e =>
    have h := walkEdges_head_last_of_pos ch (q.cons e) (by simp)
    exact ⟨h.1, h.2.1⟩

/-- Total cost $W(e_1^n) = \sum_{i=1}^n w(e_i)$ of an edge sequence (`paper.tex:360-361`). -/
@[expose] def edgeSeqCost (es : List (V × V)) : ℝ :=
  (es.map fun e ↦ ch.cost e.1 e.2).sum

lemma edgeSeqCost_def (es : List (V × V)) :
    edgeSeqCost ch es = (es.map fun e ↦ ch.cost e.1 e.2).sum := rfl

@[simp]
lemma edgeSeqCost_nil : edgeSeqCost ch [] = 0 := by simp [edgeSeqCost]

@[simp]
lemma edgeSeqCost_append (es₁ es₂ : List (V × V)) :
    edgeSeqCost ch (es₁ ++ es₂) = edgeSeqCost ch es₁ + edgeSeqCost ch es₂ := by
  simp [edgeSeqCost, List.sum_append]

lemma edgeSeqCost_walkEdges {s t : V} (p : ArrowWalk ch.graph.AdjHom s t) :
    edgeSeqCost ch (walkEdges ch p) = walkCost ch p := by
  simp [edgeSeqCost, walkEdges, walkCost, List.map_map, Function.comp_def]

/-- Average cost $A(e_1^n) = W(e_1^n) / n$ of an edge sequence (`paper.tex:362-363`). -/
@[expose] def edgeSeqAvgCost (es : List (V × V)) : ℝ :=
  edgeSeqCost ch es / (es.length : ℝ)

lemma edgeSeqAvgCost_def (es : List (V × V)) :
    edgeSeqAvgCost ch es = edgeSeqCost ch es / (es.length : ℝ) := rfl

/-- Edge occurrence count $N_e(e_1^n)$ in a finite edge sequence `es`. -/
@[expose] def countEdgeOcc {W : Type*} [DecidableEq W] (e : W × W) (es : List (W × W)) : ℕ :=
  es.count e

omit [Fintype V] in
lemma countEdgeOcc_def [DecidableEq V] (e : V × V) (es : List (V × V)) :
    countEdgeOcc e es = es.count e := rfl

omit [Fintype V] in
@[simp]
lemma countEdgeOcc_append [DecidableEq V] (e : V × V) (es₁ es₂ : List (V × V)) :
    countEdgeOcc e (es₁ ++ es₂) = countEdgeOcc e es₁ + countEdgeOcc e es₂ := by
  simp [countEdgeOcc, List.count_append]

lemma sum_countEdgeOcc [DecidableEq V] (es : List (V × V)) :
    ∑ e : V × V, countEdgeOcc e es = es.length := by
  induction es with
  | nil => simp [countEdgeOcc]
  | cons a es ih =>
    simp only [countEdgeOcc, List.count_cons, List.length_cons, beq_iff_eq]
    rw [Finset.sum_add_distrib]
    simp only [← countEdgeOcc_def, ih, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma edgeSeqCost_eq_sum_countEdgeOcc [DecidableEq V] (es : List (V × V)) :
    edgeSeqCost ch es = ∑ e : V × V, (countEdgeOcc e es : ℝ) * ch.cost e.1 e.2 := by
  induction es with
  | nil => simp [edgeSeqCost, countEdgeOcc]
  | cons a es ih =>
    simp only [edgeSeqCost, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    have hterm : ∀ e : V × V,
        ((countEdgeOcc e (a :: es) : ℕ) : ℝ) * ch.cost e.1 e.2 =
          (countEdgeOcc e es : ℝ) * ch.cost e.1 e.2 +
            if e = a then ch.cost a.1 a.2 else 0 := fun e ↦ by
      by_cases hea : e = a
      · subst hea; simp [countEdgeOcc, add_mul]
      · simp [countEdgeOcc, hea, Ne.symm hea]
    rw [Finset.sum_congr rfl fun e _ ↦ hterm e, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [add_comm]

end WalksAndSequences

section GraphConnectivityAndCostStructure

variable {V : Type*} [Fintype V] (ch : CostlyChannel V)

private def liftMatrixPath {A : Matrix V V ℝ} (hsupp : ∀ a b, 0 < A a b → ch.graph.Adj a b) :
    ∀ {u v : V}, @Quiver.Path V A.toQuiver u v → ArrowWalk ch.graph.AdjHom u v := by
  let φ : @Prefunctor V A.toQuiver V ⟨ch.graph.AdjHom⟩ :=
    @Prefunctor.mk V A.toQuiver V ⟨ch.graph.AdjHom⟩ id fun {a b} e ↦ PLift.up (hsupp a b e.down)
  intro u v p
  exact @Prefunctor.mapPath V A.toQuiver V ⟨ch.graph.AdjHom⟩ φ u v p

private lemma length_liftMatrixPath {A : Matrix V V ℝ}
    (hsupp : ∀ a b, 0 < A a b → ch.graph.Adj a b) {u v : V} (p : @Quiver.Path V A.toQuiver u v) :
    (liftMatrixPath ch hsupp p).length = @Quiver.Path.length V A.toQuiver u v p := by
  dsimp [liftMatrixPath]
  exact @Prefunctor.length_mapPath V V A.toQuiver ⟨ch.graph.AdjHom⟩ _ u v p

lemma nonempty_arrowWalk (u v : V) : Nonempty (ArrowWalk ch.graph.AdjHom u v) := by
  classical
  have hpos := (Matrix.isIrreducible_iff_exists_pow_pos ch.irreducible.nonneg).mp ch.irreducible u v
  obtain ⟨k, _, hk⟩ := hpos
  obtain ⟨⟨p, _⟩⟩ := (Matrix.pow_apply_pos_iff_nonempty_path ch.irreducible.nonneg k u v).mp hk
  have hsupp : ∀ a b, 0 < ch.graph.adjMatrix ℝ a b → ch.graph.Adj a b := fun a b h ↦ by
    by_contra hn
    rw [Digraph.adjMatrix_apply_of_not_adj hn] at h
    exact lt_irrefl 0 h
  exact ⟨liftMatrixPath ch hsupp p⟩

lemma exists_pos_arrowWalk (u v : V) :
    ∃ p : ArrowWalk ch.graph.AdjHom u v, 1 ≤ p.length := by
  classical
  have hpos := (Matrix.isIrreducible_iff_exists_pow_pos ch.irreducible.nonneg).mp ch.irreducible u v
  obtain ⟨k, hk0, hk⟩ := hpos
  obtain ⟨⟨p, hplen⟩⟩ :=
    (Matrix.pow_apply_pos_iff_nonempty_path ch.irreducible.nonneg k u v).mp hk
  have hsupp : ∀ a b, 0 < ch.graph.adjMatrix ℝ a b → ch.graph.Adj a b := fun a b h ↦ by
    by_contra hn
    rw [Digraph.adjMatrix_apply_of_not_adj hn] at h
    exact lt_irrefl 0 h
  refine ⟨liftMatrixPath ch hsupp p, ?_⟩
  rw [length_liftMatrixPath, hplen]
  exact hk0

/-- A costly channel graph is **cost-uniform** (`paper.tex:722`) if every two equal-length walks
connecting the same pair of vertices have the same cost. -/
def IsCostUniform : Prop :=
  ∀ (u v : V) (p q : ArrowWalk ch.graph.AdjHom u v), p.length = q.length →
    walkCost ch p = walkCost ch q

lemma isCostUniform_def :
    IsCostUniform ch ↔
      ∀ (u v : V) (p q : ArrowWalk ch.graph.AdjHom u v), p.length = q.length →
        walkCost ch p = walkCost ch q := Iff.rfl

/-- A costly channel graph is **cost-diverse** (`paper.tex:722`) if there exist two equal-length
walks connecting the same pair of vertices with different costs. -/
def IsCostDiverse : Prop :=
  ∃ (u v : V) (p q : ArrowWalk ch.graph.AdjHom u v),
    p.length = q.length ∧ walkCost ch p ≠ walkCost ch q

lemma isCostDiverse_def :
    IsCostDiverse ch ↔
      ∃ (u v : V) (p q : ArrowWalk ch.graph.AdjHom u v),
        p.length = q.length ∧ walkCost ch p ≠ walkCost ch q := Iff.rfl

lemma isCostDiverse_iff_not_isCostUniform :
    IsCostDiverse ch ↔ ¬ IsCostUniform ch := by
  simp [IsCostDiverse, IsCostUniform]

private def repeatClosedWalk {v : V} (c : ArrowWalk ch.graph.AdjHom v v) :
    ℕ → ArrowWalk ch.graph.AdjHom v v
  | 0 => ArrowWalk.nil v
  | n + 1 => (repeatClosedWalk c n).comp c

private lemma length_repeatClosedWalk {v : V} (c : ArrowWalk ch.graph.AdjHom v v) (n : ℕ) :
    (repeatClosedWalk ch c n).length = n * c.length := by
  induction n with
  | zero => simp [repeatClosedWalk]
  | succ n ih =>
    simp [repeatClosedWalk, Quiver.Path.length_comp, ih, Nat.succ_mul]

private lemma walkCost_repeatClosedWalk {v : V} (c : ArrowWalk ch.graph.AdjHom v v) (n : ℕ) :
    walkCost ch (repeatClosedWalk ch c n) = (n : ℝ) * walkCost ch c := by
  induction n with
  | zero => simp [repeatClosedWalk]
  | succ n ih =>
    simp only [repeatClosedWalk, walkCost_comp, ih, Nat.cast_succ]
    ring

lemma walkCost_eq_of_potential {μ : V → ℝ} {α : ℝ}
    (hpot : ∀ u v, ch.graph.Adj u v → ch.cost u v = -μ u + μ v - α)
    {s t : V} (p : ArrowWalk ch.graph.AdjHom s t) :
    walkCost ch p = -μ s + μ t - (p.length : ℝ) * α := by
  let _ : Quiver V := ⟨ch.graph.AdjHom⟩
  induction p with
  | nil => simp
  | @cons u v q e ih =>
    simp only [walkCost_cons, Quiver.Path.length_cons, Nat.cast_succ,
      hpot u v e.down, ih]
    ring

/-- Potential characterization of cost-uniformity (`paper.tex:722`): a finite-state costly channel
is cost-uniform iff edge costs take the form $w(e_{ij}) = -\mu_i + \mu_j - \alpha$. -/
theorem isCostUniform_iff_exists_potential [Nonempty V] :
    IsCostUniform ch ↔
      ∃ (μ : V → ℝ) (α : ℝ), ∀ u v, ch.graph.Adj u v → ch.cost u v = -μ u + μ v - α := by
  constructor
  · intro hunif
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨c₀, hc₀_len⟩ := exists_pos_arrowWalk ch v₀ v₀
    let slope : ℝ := walkCost ch c₀ / (c₀.length : ℝ)
    let α : ℝ := -slope
    have hc₀_pos : (0 : ℝ) < c₀.length := Nat.cast_pos.mpr hc₀_len
    have hclosed : ∀ (w : ArrowWalk ch.graph.AdjHom v₀ v₀),
        walkCost ch w = -(w.length : ℝ) * α := fun w ↦ by
      have hlen : (repeatClosedWalk ch w c₀.length).length =
          (repeatClosedWalk ch c₀ w.length).length := by
        simp [length_repeatClosedWalk, Nat.mul_comm]
      have hcost := hunif v₀ v₀ (repeatClosedWalk ch w c₀.length)
        (repeatClosedWalk ch c₀ w.length) hlen
      rw [walkCost_repeatClosedWalk, walkCost_repeatClosedWalk] at hcost
      have heq : (c₀.length : ℝ) * walkCost ch w =
          (c₀.length : ℝ) * ((w.length : ℝ) * slope) := by
        calc (c₀.length : ℝ) * walkCost ch w
            = (w.length : ℝ) * walkCost ch c₀ := hcost
          _ = (c₀.length : ℝ) * ((w.length : ℝ) * (walkCost ch c₀ / (c₀.length : ℝ))) := by
              field_simp [hc₀_pos.ne']
      have hmul := mul_left_cancel₀ hc₀_pos.ne' heq
      rw [hmul]
      simp only [α]
      ring
    have hwalk_indep : ∀ {v : V} (p q : ArrowWalk ch.graph.AdjHom v₀ v),
        walkCost ch p + (p.length : ℝ) * α = walkCost ch q + (q.length : ℝ) * α := by
      intro v p q
      obtain ⟨r⟩ := nonempty_arrowWalk ch v v₀
      have hp := hclosed (p.comp r)
      have hq := hclosed (q.comp r)
      have hlp : (p.comp r).length = p.length + r.length :=
        @Quiver.Path.length_comp V ⟨ch.graph.AdjHom⟩ v₀ v p v₀ r
      have hlq : (q.comp r).length = q.length + r.length :=
        @Quiver.Path.length_comp V ⟨ch.graph.AdjHom⟩ v₀ v q v₀ r
      rw [walkCost_comp, hlp, Nat.cast_add] at hp
      rw [walkCost_comp, hlq, Nat.cast_add] at hq
      linarith
    let μ : V → ℝ := fun v ↦
      let p := (nonempty_arrowWalk ch v₀ v).some
      walkCost ch p + (p.length : ℝ) * α
    refine ⟨μ, α, fun u v huv ↦ ?_⟩
    let p_u := (nonempty_arrowWalk ch v₀ u).some
    let p_v := (nonempty_arrowWalk ch v₀ v).some
    have hind := hwalk_indep (p_u.cons (PLift.up huv)) p_v
    have hcons_len : (p_u.cons (PLift.up huv)).length = p_u.length + 1 := rfl
    rw [walkCost_cons, hcons_len, Nat.cast_succ] at hind
    have hμu : μ u = walkCost ch p_u + (p_u.length : ℝ) * α := rfl
    have hμv : μ v = walkCost ch p_v + (p_v.length : ℝ) * α := rfl
    linarith
  · rintro ⟨μ, α, hpot⟩ u v p q hlen
    rw [walkCost_eq_of_potential ch hpot p, walkCost_eq_of_potential ch hpot q, hlen]

lemma exists_nonpos_potential_of_isCostUniform [Nonempty V] (hunif : IsCostUniform ch) :
    ∃ (μ : V → ℝ) (α : ℝ), α ≤ 0 ∧
      ∀ u v, ch.graph.Adj u v → ch.cost u v = -μ u + μ v - α := by
  obtain ⟨μ, α, hpot⟩ := (isCostUniform_iff_exists_potential ch).mp hunif
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨c₀, hc₀⟩ := exists_pos_arrowWalk ch v₀ v₀
  have hcost := walkCost_eq_of_potential ch hpot c₀
  have hnonneg : 0 ≤ -(c₀.length : ℝ) * α := by
    have := walkCost_nonneg ch c₀
    linarith
  have hc₀_pos : (0 : ℝ) < c₀.length := Nat.cast_pos.mpr hc₀
  have hα : α ≤ 0 := by nlinarith
  exact ⟨μ, α, hα, hpot⟩

/-- A channel contains a **cost-0 cycle** (`paper.tex:785`) if some vertex has a closed walk of
positive length with total cost `0`. -/
def HasCostZeroCycle : Prop :=
  ∃ (v : V) (c : ArrowWalk ch.graph.AdjHom v v), 1 ≤ c.length ∧ walkCost ch c = 0

lemma hasCostZeroCycle_def :
    HasCostZeroCycle ch ↔
      ∃ (v : V) (c : ArrowWalk ch.graph.AdjHom v v), 1 ≤ c.length ∧ walkCost ch c = 0 := Iff.rfl

/-- Absence of any cost-0 cycle in the channel graph. -/
def NoCostZeroCycle : Prop := ¬ HasCostZeroCycle ch

lemma noCostZeroCycle_def : NoCostZeroCycle ch ↔ ¬ HasCostZeroCycle ch := Iff.rfl

lemma hasCostZeroCycle_iff_exists_isCycle :
    HasCostZeroCycle ch ↔
      ∃ (v : V) (c : ArrowWalk ch.graph.AdjHom v v), c.IsCycle ∧ walkCost ch c = 0 := by
  constructor
  · rintro ⟨v, c, hlen, hzero⟩
    obtain ⟨c', hc'_cyc, hc'_sub⟩ := ArrowWalk.exists_isCycle_arrows_subset c hlen
    refine ⟨v, c', hc'_cyc, (walkCost_eq_zero_iff ch c').mpr fun a ha ↦ ?_⟩
    exact (walkCost_eq_zero_iff ch c).mp hzero a (hc'_sub ha)
  · rintro ⟨v, c, hcyc, hzero⟩
    exact ⟨v, c, ((ArrowWalk.isCycle_def c).mp hcyc).1, hzero⟩

private lemma length_vertices_arrowWalk :
    ∀ {s t : V} (p : ArrowWalk ch.graph.AdjHom s t), p.vertices.length = p.length + 1 := by
  let _ : Quiver V := ⟨ch.graph.AdjHom⟩
  intro s t p
  induction p with
  | nil => rfl
  | cons p e ih =>
    rw [ArrowWalk.vertices_cons, List.length_concat]
    exact congrArg Nat.succ ih

private lemma exists_closedWalk_sub_of_not_nodup :
    ∀ {s t : V} (p : ArrowWalk ch.graph.AdjHom s t), ¬ p.vertices.Nodup →
      ∃ (v : V) (q : ArrowWalk ch.graph.AdjHom s t) (c : ArrowWalk ch.graph.AdjHom v v),
        1 ≤ c.length ∧ q.length + c.length = p.length ∧
          walkCost ch p = walkCost ch q + walkCost ch c := by
  let _ : Quiver V := ⟨ch.graph.AdjHom⟩
  intro s t p
  induction p with
  | nil => intro h; simp at h
  | @cons u t' p' e ih =>
    intro h
    by_cases ht : t' ∈ p'.vertices
    · obtain ⟨q₁, c, hp'_eq⟩ :=
        @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨ch.graph.AdjHom⟩ s u p' t' ht
      refine ⟨t', q₁, c.cons e, by simp, ?_, ?_⟩
      · have hlen : p'.length = q₁.length + c.length := by
          rw [hp'_eq]
          exact @Quiver.Path.length_comp V ⟨ch.graph.AdjHom⟩ s t' q₁ u c
        dsimp only [ArrowWalk.length] at hlen ⊢
        change q₁.length + (c.length + 1) = p'.length + 1
        omega
      · rw [walkCost_cons, hp'_eq, walkCost_comp, walkCost_cons]
        ring
    · have hp'_nd : ¬ p'.vertices.Nodup := by
        intro hnd
        apply h
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.nodup_append]
        refine ⟨hnd, List.nodup_singleton t', fun x hx y hy ↦ ?_⟩
        rw [List.mem_singleton] at hy; subst hy
        rintro rfl
        exact ht hx
      obtain ⟨v, q', c, hc_len, hq_len, hq_cost⟩ := ih hp'_nd
      refine ⟨v, q'.cons e, c, hc_len, ?_, ?_⟩
      · rw [show ArrowWalk.length (q'.cons e) = ArrowWalk.length q' + 1 from rfl,
          show ArrowWalk.length (p'.cons e) = ArrowWalk.length p' + 1 from rfl]
        have hlen' : ArrowWalk.length q' + ArrowWalk.length c = ArrowWalk.length p' := hq_len
        omega
      · rw [walkCost_cons, hq_cost, walkCost_cons]
        ring

private lemma exists_closedWalk_sub_of_length_ge_card {s t : V}
    (p : ArrowWalk ch.graph.AdjHom s t) (hlen : Fintype.card V ≤ p.length) :
    ∃ (v : V) (q : ArrowWalk ch.graph.AdjHom s t) (c : ArrowWalk ch.graph.AdjHom v v),
      1 ≤ c.length ∧ c.length ≤ Fintype.card V ∧
        q.length + c.length = p.length ∧
        walkCost ch p = walkCost ch q + walkCost ch c := by
  let _ : Quiver V := ⟨ch.graph.AdjHom⟩
  obtain ⟨u, p₁, p₂, hp_eq, hp₁_len⟩ :=
    @Quiver.Path.exists_eq_comp_of_le_length V ⟨ch.graph.AdjHom⟩ s t p (Fintype.card V) hlen
  have hnot_nd : ¬ p₁.vertices.Nodup := by
    intro hnd
    have hle := hnd.length_le_card
    rw [length_vertices_arrowWalk ch p₁] at hle
    dsimp only [ArrowWalk.length] at hle
    omega
  obtain ⟨v, q₁, c, hc_len, hqc_len, hcost⟩ := exists_closedWalk_sub_of_not_nodup ch p₁ hnot_nd
  have hp_len_eq : p.length = p₁.length + p₂.length := by
    rw [hp_eq]
    exact @Quiver.Path.length_comp V ⟨ch.graph.AdjHom⟩ s u p₁ t p₂
  have hq_len_eq : (q₁.comp p₂).length = q₁.length + p₂.length :=
    @Quiver.Path.length_comp V ⟨ch.graph.AdjHom⟩ s u q₁ t p₂
  dsimp only [ArrowWalk.length] at hp_len_eq hq_len_eq hqc_len hlen hc_len ⊢
  refine ⟨v, q₁.comp p₂, c, hc_len, by omega, by omega, ?_⟩
  rw [hp_eq, walkCost_comp, hcost, walkCost_comp]
  ring

/-- If a finite-state costly channel has no cost-0 cycle, then there exists a positive constant
`cmin > 0` such that every walk `p` of length `L` has cost at least `⌊L / |V|⌋ * cmin`. -/
theorem exists_walkCost_ge_div_card_of_noCostZeroCycle [Nonempty V]
    (hno : NoCostZeroCycle ch) :
    ∃ cmin : ℝ, 0 < cmin ∧ ∀ {s t : V} (p : ArrowWalk ch.graph.AdjHom s t),
      ((p.length / Fintype.card V : ℕ) : ℝ) * cmin ≤ walkCost ch p := by
  classical
  let posEdges : Finset (V × V) :=
    Finset.univ.filter fun e : V × V ↦ ch.graph.Adj e.1 e.2 ∧ 0 < ch.cost e.1 e.2
  have hpos_ne : posEdges.Nonempty := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨c₀, hc₀_len⟩ := exists_pos_arrowWalk ch v₀ v₀
    have hc₀_pos : 0 < walkCost ch c₀ := by
      rcases lt_or_eq_of_le (walkCost_nonneg ch c₀) with hpos | heq
      · exact hpos
      · exact False.elim (hno ⟨v₀, c₀, hc₀_len, heq.symm⟩)
    obtain ⟨a, _, ha_pos⟩ := (walkCost_pos_iff ch c₀).mp hc₀_pos
    have ha_adj : ch.graph.Adj a.1 a.2.1 := a.2.2.down
    exact ⟨(a.1, a.2.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_adj, ha_pos⟩⟩
  let costs : Finset ℝ := posEdges.image fun e ↦ ch.cost e.1 e.2
  have hcosts_ne : costs.Nonempty := hpos_ne.image _
  let cmin : ℝ := costs.min' hcosts_ne
  have hcmin_pos : 0 < cmin := by
    obtain ⟨e, he, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem costs hcosts_ne)
    dsimp only [cmin]
    rw [← hmin]
    exact (Finset.mem_filter.mp he).2.2
  have he_ge : ∀ u v, ch.graph.Adj u v → 0 < ch.cost u v → cmin ≤ ch.cost u v := by
    intro u v huv hpos
    apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hpos⟩, rfl⟩
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
  have hbound : ∀ (n : ℕ) {s t : V} (p : ArrowWalk ch.graph.AdjHom s t), p.length = n →
      ((n / Fintype.card V : ℕ) : ℝ) * cmin ≤ walkCost ch p := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s t p hp_len
      by_cases hlt : n < Fintype.card V
      · rw [Nat.div_eq_of_lt hlt, Nat.cast_zero, zero_mul]
        exact walkCost_nonneg ch p
      · have hle : Fintype.card V ≤ p.length := by omega
        obtain ⟨v, q, c, hc_ge1, hc_le, hql, hcost⟩ :=
          exists_closedWalk_sub_of_length_ge_card ch p hle
        have hq_lt : q.length < n := by omega
        have hih := ih q.length hq_lt q rfl
        have hc_pos : 0 < walkCost ch c := by
          rcases lt_or_eq_of_le (walkCost_nonneg ch c) with hpos | heq
          · exact hpos
          · exact False.elim (hno ⟨v, c, hc_ge1, heq.symm⟩)
        obtain ⟨a, ha_mem, ha_pos⟩ := (walkCost_pos_iff ch c).mp hc_pos
        have ha_ge : cmin ≤ walkCost ch c := by
          have ha_cmin := he_ge a.1 a.2.1 a.2.2.down ha_pos
          have ha_le_sum : ch.cost a.1 a.2.1 ≤ walkCost ch c := by
            rw [walkCost_def]
            exact List.single_le_sum (fun x hx ↦ by
              obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
              exact ch.cost_nonneg b.1 b.2.1) _ (List.mem_map_of_mem ha_mem)
          exact ha_cmin.trans ha_le_sum
        have hdiv : n / Fintype.card V ≤ q.length / Fintype.card V + 1 := by
          have hsub : n - Fintype.card V ≤ q.length := by omega
          have hdiv_sub : (n - Fintype.card V) / Fintype.card V ≤ q.length / Fintype.card V :=
            Nat.div_le_div_right hsub
          have hstep : n / Fintype.card V = (n - Fintype.card V) / Fintype.card V + 1 := by
            rw [Nat.div_eq_sub_div hcard_pos (by omega)]
          omega
        have hdiv_real : ((n / Fintype.card V : ℕ) : ℝ) ≤
            ((q.length / Fintype.card V : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
        calc ((n / Fintype.card V : ℕ) : ℝ) * cmin
            ≤ (((q.length / Fintype.card V : ℕ) : ℝ) + 1) * cmin :=
              mul_le_mul_of_nonneg_right hdiv_real hcmin_pos.le
          _ = ((q.length / Fintype.card V : ℕ) : ℝ) * cmin + cmin := by ring
          _ ≤ walkCost ch q + walkCost ch c := add_le_add hih ha_ge
          _ = walkCost ch p := hcost.symm
  exact ⟨cmin, hcmin_pos, fun p ↦ hbound p.length p rfl⟩

end GraphConnectivityAndCostStructure

section CostEnumeratorMatrix

variable {V : Type*} [Fintype V] (ch : CostlyChannel V)

/-- The one-step cost-enumerator matrix $D(S)$ (`paper.tex:381`, Equation (3)), with entries
$d_{ij}(S) = 2^{-S w(e_{ij})}$ along edges and $0$ otherwise. -/
@[expose] def costEnumMatrix (S : ℝ) : Matrix V V ℝ := by
  classical exact Matrix.of fun i j ↦ if ch.graph.Adj i j then (2 : ℝ) ^ (-S * ch.cost i j) else 0

lemma costEnumMatrix_def (S : ℝ) [DecidableRel ch.graph.Adj] :
    costEnumMatrix ch S =
      Matrix.of fun i j ↦ if ch.graph.Adj i j then (2 : ℝ) ^ (-S * ch.cost i j) else 0 := by
  classical ext i j; simp only [costEnumMatrix, Matrix.of_apply]; split_ifs <;> rfl

@[simp]
lemma costEnumMatrix_apply (S : ℝ) [DecidableRel ch.graph.Adj] (i j : V) :
    costEnumMatrix ch S i j =
      if ch.graph.Adj i j then (2 : ℝ) ^ (-S * ch.cost i j) else 0 := by
  rw [costEnumMatrix_def, Matrix.of_apply]

lemma costEnumMatrix_apply_of_adj {S : ℝ} {i j : V} (h : ch.graph.Adj i j) :
    costEnumMatrix ch S i j = (2 : ℝ) ^ (-S * ch.cost i j) := by
  classical simp [h]

lemma costEnumMatrix_apply_of_not_adj {S : ℝ} {i j : V} (h : ¬ ch.graph.Adj i j) :
    costEnumMatrix ch S i j = 0 := by
  classical simp [h]

lemma costEnumMatrix_nonneg (S : ℝ) (i j : V) : 0 ≤ costEnumMatrix ch S i j := by
  classical
  rw [costEnumMatrix_apply]
  split_ifs
  · positivity
  · rfl

@[simp]
lemma costEnumMatrix_zero : costEnumMatrix ch 0 = ch.graph.adjMatrix ℝ := by
  classical
  ext i j
  simp only [costEnumMatrix_apply, Digraph.adjMatrix_apply, neg_zero, zero_mul, Real.rpow_zero]

lemma costEnumMatrix_isIrreducible (S : ℝ) : (costEnumMatrix ch S).IsIrreducible := by
  classical
  refine ⟨costEnumMatrix_nonneg ch S, fun i j ↦ ?_⟩
  obtain ⟨p, hp_pos⟩ := ch.irreducible.connected i j
  let φ : @Prefunctor V (ch.graph.adjMatrix ℝ).toQuiver V (costEnumMatrix ch S).toQuiver :=
    @Prefunctor.mk V (ch.graph.adjMatrix ℝ).toQuiver V (costEnumMatrix ch S).toQuiver id
      fun {a b} e ↦ PLift.up <| by
        have hadj : ch.graph.Adj a b := by
          have h : 0 < ch.graph.adjMatrix ℝ a b := e.down
          by_contra hnot
          rw [Digraph.adjMatrix_apply_of_not_adj hnot] at h
          exact lt_irrefl 0 h
        change 0 < costEnumMatrix ch S a b
        rw [costEnumMatrix_apply_of_adj ch hadj]
        positivity
  refine ⟨@Prefunctor.mapPath V (ch.graph.adjMatrix ℝ).toQuiver V
    (costEnumMatrix ch S).toQuiver φ i j p, ?_⟩
  rw [@Prefunctor.length_mapPath V V (ch.graph.adjMatrix ℝ).toQuiver
    (costEnumMatrix ch S).toQuiver φ i j p]
  exact hp_pos

private def vecSnoc {V : Type*} {m : ℕ} (w : Fin (m + 1) → V) (v : V) (i : Fin (m + 2)) : V :=
  if h : i.1 < m + 1 then w ⟨i.1, h⟩ else v

private lemma vecSnoc_castSucc {V : Type*} {m : ℕ} (w : Fin (m + 1) → V) (v : V)
    (t : Fin (m + 1)) : vecSnoc w v t.castSucc = w t := by
  simp [vecSnoc, t.isLt]

private lemma vecSnoc_last {V : Type*} {m : ℕ} (w : Fin (m + 1) → V) (v : V) :
    vecSnoc w v (Fin.last (m + 1)) = v := by
  simp [vecSnoc]

private lemma vecSnoc_zero {V : Type*} {m : ℕ} (w : Fin (m + 1) → V) (v : V) :
    vecSnoc w v 0 = w 0 := by
  simp [vecSnoc]

private def vecSnocEquiv (V : Type*) (m : ℕ) :
    (Fin (m + 1) → V) × V ≃ (Fin (m + 2) → V) where
  toFun p := vecSnoc p.1 p.2
  invFun w := (fun t ↦ w t.castSucc, w (Fin.last (m + 1)))
  left_inv := fun ⟨w, v⟩ ↦ Prod.ext (funext fun t ↦ vecSnoc_castSucc w v t) (vecSnoc_last w v)
  right_inv _ := funext fun t ↦ Fin.lastCases (vecSnoc_last _ _)
    (fun t' ↦ vecSnoc_castSucc _ _ t') t

private lemma pow_costEnumMatrix_eq_sum [DecidableEq V] [DecidableRel ch.graph.Adj]
    (S : ℝ) : ∀ (m : ℕ) (u v : V),
    (costEnumMatrix ch S ^ m) u v =
      ∑ w : Fin (m + 1) → V,
        if w 0 = u ∧ w (Fin.last m) = v ∧ ∀ t : Fin m, ch.graph.Adj (w t.castSucc) (w t.succ)
        then (2 : ℝ) ^ (-S * ∑ t : Fin m, ch.cost (w t.castSucc) (w t.succ)) else 0
  | 0, u, v => by
    simp only [pow_zero, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
      symm
      rw [Fintype.sum_eq_single (fun _ : Fin 1 ↦ u)]
      · simp
      · intro w hne
        have hnot : ¬ (w 0 = u ∧ w (Fin.last 0) = u ∧
            ∀ t : Fin 0, ch.graph.Adj (w t.castSucc) (w t.succ)) := by
          intro ⟨hw0, _, _⟩
          apply hne
          ext t
          rw [Fin.eq_zero t, hw0]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (huv h)]
      symm
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hnot : ¬ (w 0 = u ∧ w (Fin.last 0) = v ∧
          ∀ t : Fin 0, ch.graph.Adj (w t.castSucc) (w t.succ)) := fun ⟨hw0, hw1, _⟩ ↦
        huv (by simpa [Fin.last_zero] using hw0.symm.trans hw1)
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]
  | m + 1, u, v => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [pow_costEnumMatrix_eq_sum S m u, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hrhs :
        (∑ w : Fin (m + 2) → V,
          if w 0 = u ∧ w (Fin.last (m + 1)) = v ∧
              ∀ t : Fin (m + 1), ch.graph.Adj (w t.castSucc) (w t.succ)
          then (2 : ℝ) ^ (-S * ∑ t : Fin (m + 1), ch.cost (w t.castSucc) (w t.succ)) else 0) =
        ∑ p : (Fin (m + 1) → V) × V,
          if vecSnoc p.1 p.2 0 = u ∧ vecSnoc p.1 p.2 (Fin.last (m + 1)) = v ∧
              ∀ t : Fin (m + 1),
                ch.graph.Adj (vecSnoc p.1 p.2 t.castSucc) (vecSnoc p.1 p.2 t.succ)
          then (2 : ℝ) ^ (-S * ∑ t : Fin (m + 1),
              ch.cost (vecSnoc p.1 p.2 t.castSucc) (vecSnoc p.1 p.2 t.succ))
          else 0 :=
      (Fintype.sum_equiv (vecSnocEquiv V m) _ _ fun _ ↦ rfl).symm
    rw [hrhs, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hL : (∑ x : V,
        (if w 0 = u ∧ w (Fin.last m) = x ∧ ∀ t : Fin m, ch.graph.Adj (w t.castSucc) (w t.succ)
         then (2 : ℝ) ^ (-S * ∑ t : Fin m, ch.cost (w t.castSucc) (w t.succ)) else 0) *
        costEnumMatrix ch S x v) =
        (if w 0 = u ∧ ch.graph.Adj (w (Fin.last m)) v ∧
            ∀ t : Fin m, ch.graph.Adj (w t.castSucc) (w t.succ)
         then (2 : ℝ) ^ (-S * ((∑ t : Fin m, ch.cost (w t.castSucc) (w t.succ)) +
            ch.cost (w (Fin.last m)) v))
         else 0) := by
      rw [Finset.sum_eq_single (w (Fin.last m))]
      · by_cases hcond : w 0 = u ∧ ∀ t : Fin m, ch.graph.Adj (w t.castSucc) (w t.succ)
        · by_cases hadj : ch.graph.Adj (w (Fin.last m)) v
          · simp [hcond.1, hcond.2, hadj, ← Real.rpow_add zero_lt_two, mul_add]
          · simp [hcond.1, hcond.2, hadj]
        · have h1 : ¬ (w 0 = u ∧ w (Fin.last m) = w (Fin.last m) ∧
              ∀ t : Fin m, ch.graph.Adj (w t.castSucc) (w t.succ)) := fun h ↦ hcond ⟨h.1, h.2.2⟩
          have h2 : ¬ (w 0 = u ∧ ch.graph.Adj (w (Fin.last m)) v ∧
              ∀ t : Fin m, ch.graph.Adj (w t.castSucc) (w t.succ)) := fun h ↦ hcond ⟨h.1, h.2.2⟩
          rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (h1 hp)),
            ite_eq_right_iff.mpr (fun hp ↦ False.elim (h2 hp)), zero_mul]
      · intro x _ hx
        have hnot : ¬ (w 0 = u ∧ w (Fin.last m) = x ∧
            ∀ t : Fin m, ch.graph.Adj (w t.castSucc) (w t.succ)) := fun h ↦ hx h.2.1.symm
        rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (hnot hp)), zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    have hR : (∑ y : V,
        if vecSnoc w y 0 = u ∧ vecSnoc w y (Fin.last (m + 1)) = v ∧
            ∀ t : Fin (m + 1), ch.graph.Adj (vecSnoc w y t.castSucc) (vecSnoc w y t.succ)
        then (2 : ℝ) ^ (-S * ∑ t : Fin (m + 1),
            ch.cost (vecSnoc w y t.castSucc) (vecSnoc w y t.succ))
        else 0) =
        (if w 0 = u ∧ ch.graph.Adj (w (Fin.last m)) v ∧
            ∀ t : Fin m, ch.graph.Adj (w t.castSucc) (w t.succ)
         then (2 : ℝ) ^ (-S * ((∑ t : Fin m, ch.cost (w t.castSucc) (w t.succ)) +
            ch.cost (w (Fin.last m)) v))
         else 0) := by
      rw [Finset.sum_eq_single v]
      · have h0 : vecSnoc w v 0 = w 0 := vecSnoc_zero w v
        have hlast : vecSnoc w v (Fin.last (m + 1)) = v := vecSnoc_last w v
        have hadj_iff : (∀ t : Fin (m + 1),
            ch.graph.Adj (vecSnoc w v t.castSucc) (vecSnoc w v t.succ)) ↔
            (ch.graph.Adj (w (Fin.last m)) v ∧
              ∀ t : Fin m, ch.graph.Adj (w t.castSucc) (w t.succ)) := by
          constructor
          · intro h
            refine ⟨?_, fun t ↦ ?_⟩
            · have h' := h (Fin.last m)
              rw [Fin.succ_last, vecSnoc_last, vecSnoc_castSucc] at h'
              exact h'
            · have h' := h t.castSucc
              change ch.graph.Adj (vecSnoc w v t.castSucc.castSucc)
                (vecSnoc w v t.castSucc.succ) at h'
              rw [Fin.succ_castSucc, vecSnoc_castSucc, vecSnoc_castSucc] at h'
              exact h'
          · rintro ⟨hlast_adj, hprev⟩ t
            refine Fin.lastCases ?_ ?_ t
            · rw [Fin.succ_last, vecSnoc_last, vecSnoc_castSucc]
              exact hlast_adj
            · intro t'
              rw [Fin.succ_castSucc, vecSnoc_castSucc, vecSnoc_castSucc]
              exact hprev t'
        have hcost_eq : (∑ t : Fin (m + 1),
            ch.cost (vecSnoc w v t.castSucc) (vecSnoc w v t.succ)) =
            (∑ t : Fin m, ch.cost (w t.castSucc) (w t.succ)) + ch.cost (w (Fin.last m)) v := by
          rw [Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Fin.succ_castSucc, vecSnoc_castSucc, vecSnoc_castSucc]
          · rw [Fin.succ_last, vecSnoc_last, vecSnoc_castSucc]
        by_cases hcond : w 0 = u ∧ ch.graph.Adj (w (Fin.last m)) v ∧
            ∀ t : Fin m, ch.graph.Adj (w t.castSucc) (w t.succ)
        · have hLHS : vecSnoc w v 0 = u ∧ vecSnoc w v (Fin.last (m + 1)) = v ∧
              ∀ t : Fin (m + 1), ch.graph.Adj (vecSnoc w v t.castSucc) (vecSnoc w v t.succ) :=
            ⟨h0.symm ▸ hcond.1, hlast, hadj_iff.mpr hcond.2⟩
          rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hLHS)),
            ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hcond)), hcost_eq]
        · have hLHS : ¬ (vecSnoc w v 0 = u ∧ vecSnoc w v (Fin.last (m + 1)) = v ∧
              ∀ t : Fin (m + 1), ch.graph.Adj (vecSnoc w v t.castSucc) (vecSnoc w v t.succ)) :=
            fun h ↦ hcond ⟨h0 ▸ h.1, hadj_iff.mp h.2.2⟩
          rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (hLHS hp)),
            ite_eq_right_iff.mpr (fun hp ↦ False.elim (hcond hp))]
      · intro y _ hy
        have hnot : ¬ (vecSnoc w y 0 = u ∧ vecSnoc w y (Fin.last (m + 1)) = v ∧
            ∀ t : Fin (m + 1), ch.graph.Adj (vecSnoc w y t.castSucc) (vecSnoc w y t.succ)) :=
          fun h ↦ hy (by simpa [vecSnoc_last] using h.2.1)
        rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (hnot hp))]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    exact hL.trans hR.symm

private def arrowWalkCast {s₁ s₂ t₁ t₂ : V} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (p : ArrowWalk ch.graph.AdjHom s₁ t₁) : ArrowWalk ch.graph.AdjHom s₂ t₂ :=
  hs ▸ ht ▸ p

private lemma length_arrowWalkCast {s₁ s₂ t₁ t₂ : V} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (p : ArrowWalk ch.graph.AdjHom s₁ t₁) :
    (arrowWalkCast ch hs ht p).length = p.length := by
  subst hs; subst ht; rfl

private lemma walkCost_arrowWalkCast {s₁ s₂ t₁ t₂ : V} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (p : ArrowWalk ch.graph.AdjHom s₁ t₁) :
    walkCost ch (arrowWalkCast ch hs ht p) = walkCost ch p := by
  subst hs; subst ht; rfl

private def finPathToArrowWalk : ∀ (m : ℕ) (w : Fin (m + 1) → V),
    (∀ t : Fin m, ch.graph.Adj (w t.castSucc) (w t.succ)) →
    Σ' (p : ArrowWalk ch.graph.AdjHom (w 0) (w (Fin.last m))),
      p.length = m ∧ walkCost ch p = ∑ t : Fin m, ch.cost (w t.castSucc) (w t.succ)
  | 0, w, _ =>
    ⟨arrowWalkCast ch rfl (congrArg w Fin.last_zero.symm) (ArrowWalk.nil (w 0)),
      by simp [length_arrowWalkCast], by simp [walkCost_arrowWalkCast]⟩
  | m + 1, w, hwadj => by
    let w' : Fin (m + 1) → V := fun t ↦ w t.castSucc
    have hw'adj : ∀ t : Fin m, ch.graph.Adj (w' t.castSucc) (w' t.succ) := fun t ↦
      hwadj t.castSucc
    obtain ⟨p', hp'_len, hp'_cost⟩ := finPathToArrowWalk m w' hw'adj
    have hadj_last : ch.graph.Adj (w' (Fin.last m)) (w (Fin.last (m + 1))) := by
      simpa [w', Fin.succ_last] using hwadj (Fin.last m)
    have hw0 : w' 0 = w 0 := congrArg w Fin.castSucc_zero
    let p : ArrowWalk ch.graph.AdjHom (w 0) (w (Fin.last (m + 1))) :=
      arrowWalkCast ch hw0 rfl (p'.cons (PLift.up hadj_last))
    refine ⟨p, ?_, ?_⟩
    · simp only [p, length_arrowWalkCast]
      change p'.length + 1 = m + 1
      omega
    · simp only [p, walkCost_arrowWalkCast, walkCost_cons, hp'_cost, w']
      rw [Fin.sum_univ_castSucc]
      simp [Fin.succ_last]

/-- Matrix power entry `((D(S))^k) i j` is bounded by `((A)^k) i j * 2^{-S * ⌊k / |V|⌋ * c_min}`
when `S ≥ 0` and no cost-0 cycle exists. -/
lemma pow_costEnumMatrix_entry_le_of_nonneg [DecidableEq V] {S cmin : ℝ} (hS : 0 ≤ S)
    (hcmin : ∀ {u v : V} (p : ArrowWalk ch.graph.AdjHom u v),
      ((p.length / Fintype.card V : ℕ) : ℝ) * cmin ≤ walkCost ch p) :
    ∀ (k : ℕ) (i j : V),
      (costEnumMatrix ch S ^ k) i j ≤
        ((ch.graph.adjMatrix ℝ) ^ k) i j *
          (2 : ℝ) ^ (-S * ((k / Fintype.card V : ℕ) : ℝ) * cmin) := by
  classical
  intro k i j
  have hpow := pow_costEnumMatrix_eq_sum ch S k i j
  have hpow0 := pow_costEnumMatrix_eq_sum ch 0 k i j
  rw [costEnumMatrix_zero] at hpow0
  simp only [neg_zero, zero_mul, Real.rpow_zero] at hpow0
  rw [hpow, hpow0, Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  by_cases hw : w 0 = i ∧ w (Fin.last k) = j ∧
      ∀ t : Fin k, ch.graph.Adj (w t.castSucc) (w t.succ)
  · simp [hw]
    obtain ⟨p, hp_len, hp_cost⟩ := finPathToArrowWalk ch k w hw.2.2
    have hbound := hcmin p
    rw [hp_len, hp_cost] at hbound
    nlinarith
  · simp [hw]

end CostEnumeratorMatrix

section FlashMemoryExample

/-- The 4-state De Bruijn digraph on `Bool × Bool` for Example 1 (`paper.tex:316-356`, Fig. 1). -/
@[expose] def flashGraph : Digraph (Bool × Bool) where
  Adj u v := u.2 = v.1

lemma flashGraph_adj_iff (u v : Bool × Bool) :
    flashGraph.Adj u v ↔ u.2 = v.1 := Iff.rfl

instance : DecidableRel flashGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u.2 = v.1))

/-- Edge costs for the SLC NAND flash memory channel (`paper.tex:321-333`, Table I). -/
@[expose] def flashCost (u v : Bool × Bool) : ℝ :=
  match u, v with
  | (false, false), (false, false) => 1
  | (false, false), (false, true) => 2
  | (false, true), (true, false) => 4
  | (false, true), (true, true) => 4
  | (true, false), (false, false) => 2
  | (true, false), (false, true) => 3
  | (true, true), (true, false) => 4
  | (true, true), (true, true) => 4
  | _, _ => 0

lemma flashCost_nonneg (u v : Bool × Bool) : 0 ≤ flashCost u v := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [flashCost]

lemma one_le_flashCost_of_adj {u v : Bool × Bool} (h : flashGraph.Adj u v) :
    1 ≤ flashCost u v := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
  rw [flashGraph_adj_iff] at h
  cases a <;> cases b <;> cases c <;> cases d <;> simp at h <;> norm_num [flashCost]

lemma flashGraph_irreducible : (flashGraph.adjMatrix ℝ).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (fun i j ↦ by
    simp only [Digraph.adjMatrix_apply]; split_ifs <;> norm_num)]
  intro ⟨a, b⟩ ⟨c, d⟩
  refine ⟨2, by norm_num, ?_⟩
  rw [sq, Matrix.mul_apply]
  have hnonneg : ∀ x : Bool × Bool,
      0 ≤ flashGraph.adjMatrix ℝ (a, b) x * flashGraph.adjMatrix ℝ x (c, d) := fun x ↦ by
    simp only [Digraph.adjMatrix_apply]
    split_ifs <;> norm_num
  refine Finset.sum_pos' (fun x _ ↦ hnonneg x) ⟨(b, c), Finset.mem_univ _, ?_⟩
  have h1 : flashGraph.Adj (a, b) (b, c) := rfl
  have h2 : flashGraph.Adj (b, c) (c, d) := rfl
  rw [Digraph.adjMatrix_apply_of_adj h1, Digraph.adjMatrix_apply_of_adj h2]
  norm_num

/-- **Example 1** (`state::example::flash_memory_channel`, Table I, Fig. 1): the 4-state SLC NAND
flash memory costly channel. -/
@[expose] def flashMemoryChannel : CostlyChannel (Bool × Bool) where
  graph := flashGraph
  cost := flashCost
  cost_nonneg := flashCost_nonneg
  irreducible := flashGraph_irreducible

theorem flashMemoryChannel_noCostZeroCycle :
    NoCostZeroCycle flashMemoryChannel := by
  rintro ⟨v, c, hc_len, hc_zero⟩
  let _ : Quiver (Bool × Bool) := ⟨flashGraph.AdjHom⟩
  cases c with
  | nil => simp at hc_len
  | cons p e =>
    have hge : 1 ≤ walkCost flashMemoryChannel (p.cons e) := by
      rw [walkCost_cons]
      have h1 := walkCost_nonneg flashMemoryChannel p
      have h2 := one_le_flashCost_of_adj e.down
      change 1 ≤ flashMemoryChannel.cost _ _ at h2
      linarith
    linarith

theorem flashMemoryChannel_isCostDiverse :
    IsCostDiverse flashMemoryChannel := by
  let e00 : flashGraph.Adj (false, false) (false, false) := rfl
  let e01 : flashGraph.Adj (false, false) (false, true) := rfl
  let e12 : flashGraph.Adj (false, true) (true, false) := rfl
  let e21 : flashGraph.Adj (true, false) (false, true) := rfl
  let p : ArrowWalk flashGraph.AdjHom (false, false) (false, true) :=
    (((ArrowWalk.nil (false, false)).cons (PLift.up e00)).cons (PLift.up e00)).cons
      (PLift.up e01)
  let q : ArrowWalk flashGraph.AdjHom (false, false) (false, true) :=
    (((ArrowWalk.nil (false, false)).cons (PLift.up e01)).cons (PLift.up e12)).cons
      (PLift.up e21)
  refine ⟨(false, false), (false, true), p, q, rfl, ?_⟩
  simp [p, q, walkCost, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
    flashMemoryChannel, flashCost]
  norm_num

end FlashMemoryExample

section Eq5TypoRefutation

/-- Literal right-hand side of background Equation (5) (`paper.tex:396`), which omits the factor
$w(e_{ij})$ inside the sum. -/
@[expose] def literalEq5RHS {V : Type*} [Fintype V] (ch : CostlyChannel V) (S r : ℝ)
    (P ρ : V → ℝ) : ℝ :=
  (1 / r) * ∑ i : V, ∑ j : V, P i * costEnumMatrix ch S i j * (ρ j / ρ i)

/-- Repaired right-hand side of Equation (5) including $w(e_{ij})$. -/
@[expose] def repairedEq5RHS {V : Type*} [Fintype V] (ch : CostlyChannel V) (S r : ℝ)
    (P ρ : V → ℝ) : ℝ :=
  (1 / r) * ∑ i : V, ∑ j : V, P i * costEnumMatrix ch S i j * (ρ j / ρ i) * ch.cost i j

/-- **Case-1 background Eq (5) check (`paper.tex:396`)**: for any positive Perron root `r ≠ 0`,
positive right eigenvector `ρ` (`D(S) *ᵥ ρ = r • ρ`), and probability vector `P`, the literal Eq (5)
expression evaluates identically to `1`. -/
theorem literalEq5RHS_eq_one {V : Type*} [Fintype V] (ch : CostlyChannel V) {S r : ℝ}
    (hr : r ≠ 0) {P ρ : V → ℝ} (hP : ∑ i : V, P i = 1) (hρ_ne : ∀ i, ρ i ≠ 0)
    (hright : costEnumMatrix ch S *ᵥ ρ = r • ρ) :
    literalEq5RHS ch S r P ρ = 1 := by
  rw [literalEq5RHS]
  have hrow : ∀ i : V,
      ∑ j : V, P i * costEnumMatrix ch S i j * (ρ j / ρ i) = r * P i := fun i ↦ by
    have hi : ∑ j : V, costEnumMatrix ch S i j * ρ j = r * ρ i := by
      have := congr_fun hright i
      simpa [Matrix.mulVec, dotProduct] using this
    calc ∑ j : V, P i * costEnumMatrix ch S i j * (ρ j / ρ i)
        = (P i / ρ i) * ∑ j : V, costEnumMatrix ch S i j * ρ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by
            have := hρ_ne i
            field_simp
      _ = (P i / ρ i) * (r * ρ i) := by rw [hi]
      _ = r * P i := by
          have := hρ_ne i
          field_simp
  simp_rw [hrow, ← Finset.mul_sum, hP, mul_one]
  field_simp [hr]

/-- On `flashMemoryChannel` at `S = 0` (`r = 2`, `ρ = 1`, `P = 1 / 4`), the literal Eq (5) RHS is
`1`, whereas the actual maxentropic average cost `repairedEq5RHS` is `3 ≠ 1`. -/
theorem flashMemoryChannel_eq5_discrepancy :
    let P : (Bool × Bool) → ℝ := fun _ ↦ 1 / 4
    let ρ : (Bool × Bool) → ℝ := fun _ ↦ 1
    costEnumMatrix flashMemoryChannel 0 *ᵥ ρ = (2 : ℝ) • ρ ∧
      literalEq5RHS flashMemoryChannel 0 2 P ρ = 1 ∧
      repairedEq5RHS flashMemoryChannel 0 2 P ρ = 3 := by
  intro P ρ
  have hright : costEnumMatrix flashMemoryChannel 0 *ᵥ ρ = (2 : ℝ) • ρ := by
    ext ⟨a, b⟩
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [Fintype.sum_bool]
    cases a <;> cases b <;>
      simp [costEnumMatrix, flashMemoryChannel, flashGraph, ρ] <;>
      norm_num
  have hlit : literalEq5RHS flashMemoryChannel 0 2 P ρ = 1 :=
    literalEq5RHS_eq_one flashMemoryChannel (by norm_num)
      (by simp [P]) (fun _ ↦ by norm_num) hright
  have hrep : repairedEq5RHS flashMemoryChannel 0 2 P ρ = 3 := by
    rw [repairedEq5RHS]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [costEnumMatrix, flashMemoryChannel, flashGraph, flashCost, P, ρ]
    norm_num
  exact ⟨hright, hlit, hrep⟩

end Eq5TypoRefutation

end Papers.arxiv_2205_03731
