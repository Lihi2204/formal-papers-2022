module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, "Distributed Subgraph
   Finding: Progress and Challenges", arXiv:2203.06597, https://arxiv.org/abs/2203.06597.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Disjointness
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Randomized
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2203_06597.Defs

import CslibFrontier.Foundations.Combinatorics.KovariSosTuran
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Sqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Ω(√n / B)` Deterministic and Randomized Lower Bounds for `4`-Cycle Detection in `CONGEST`

This module formalizes the matching `4`-cycle detection lower bound in `CONGEST` via reduction
from 2-party Set Disjointness on an Erdős `C₄`-free graph with `Θ(n^{3/2})` edges, as presented
in Section 4 (`main.tex:222`) of Keren Censor-Hillel, *Distributed Subgraph Finding: Progress
and Challenges* (`arXiv:2203.06597`).

## Main definitions

- `AffinePlaneVertex`, `erdosC4FreeGraph`: explicit `C₄`-free bipartite point-line incidence
  graph over `ZMod p` on `2 * p²` vertices with `p³` edges (`main.tex:222`).
- `disjointnessGraph`: Alice–Bob reduction graph formed from two input-controlled subgraphs of a
  `C₄`-free base graph `G` joined by a perfect matching (`main.tex:222`).
- `simulateCongestDisjointness`: 2-party `Cslib.Communication.Protocol` simulating an `R`-round
  `CONGEST` protocol with `B`-bit messages across the `|V|` matching edges in depth at most
  `2 * R * |V| * B + 2`.

## Main results

- `erdosC4FreeGraph_free_c4`, `erdosC4FreeGraph_card_edges`: `erdosC4FreeGraph p` is `C₄`-free
  with `p³` edges on `2 * p²` vertices (`Θ(n^{3/2})`).
- `c4Free_card_edges_upper_bound`: matching Turán / Kővári–Sós–Turán upper bound on `C₄`-free
  graphs via `Cslib.kovari_sos_turan` (`main.tex:222`).
- `disjointnessGraph_contains_c4_iff`: `cycleGraph 4 ⊑ disjointnessGraph G idx x y` iff `x` and
  `y` are **not** disjoint (`Cslib.Communication.disjointness x y = false`).
- `not_disjointnessGraph_contains_c4_iff_disjoint`: counterexample to the literal prose negation
  slip at `main.tex:222` (which wrote "if and only if the input strings `x, y` are disjoint"
  rather than "are not disjoint").
- `fourCycle_congest_det_lower_bound`: deterministic `CONGEST` `4`-cycle detection on
  `N = 4 * p²` vertices with `B`-bit messages requires `Nat.sqrt N ≤ 8 * R * B` (`Ω(√N / B)`).
- `fourCycle_congest_rand_lower_bound`: public-coin randomized `CONGEST` `4`-cycle detection
  with error at most `1 / 3` satisfies `p³ ≤ 2¹⁶ * (4 * R * p² * B + 2) + 2¹²` (yielding
  `Ω(√N / B)` via `Cslib.Communication.PublicCoin.le_mul_ecomplexityFun_disjointness_add`).
-/

public section

namespace Papers.arxiv_2203_06597

open SimpleGraph Cslib.Communication

/-! ### Part 1: Explicit Erdős `C₄`-Free Graph with `Θ(n^{3/2})` Edges (`main.tex:222`) -/

/-- Vertex type of the bipartite affine-plane point-line incidence graph over `ZMod p`:
left vertices are points `(x, y) ∈ (ZMod p)²` and right vertices are lines `(a, b) ∈ (ZMod p)²`.
It has `2 * p²` vertices. -/
abbrev AffinePlaneVertex (p : ℕ) : Type :=
  (ZMod p × ZMod p) ⊕ (ZMod p × ZMod p)

/-- Explicit `C₄`-free bipartite point-line incidence graph over `ZMod p` (`main.tex:222`):
point `(x, y)` is adjacent to line `(a, b)` iff `y = a * x + b`. -/
@[expose]
def erdosC4FreeGraph (p : ℕ) : SimpleGraph (AffinePlaneVertex p) where
  Adj u v :=
    match u, v with
    | Sum.inl (x, y), Sum.inr (a, b) => y = a * x + b
    | Sum.inr (a, b), Sum.inl (x, y) => y = a * x + b
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Computable decidability of adjacency in `erdosC4FreeGraph p`. -/
instance instDecidableRelErdosC4FreeGraphAdj (p : ℕ) :
    DecidableRel (erdosC4FreeGraph p).Adj := fun u v ↦ by
  cases u <;> cases v <;> dsimp only [erdosC4FreeGraph] <;> infer_instance

/-- The affine-plane incidence graph over `ZMod p` has `2 * p²` vertices. -/
theorem erdosC4FreeGraph_card_vertices (p : ℕ) [NeZero p] :
    Fintype.card (AffinePlaneVertex p) = 2 * p ^ 2 := by
  simp only [AffinePlaneVertex, Fintype.card_sum, Fintype.card_prod, ZMod.card]
  ring

/-- For every prime `p`, `erdosC4FreeGraph p` contains no `4`-cycle (`main.tex:222`). -/
theorem erdosC4FreeGraph_free_c4 (p : ℕ) [Fact p.Prime] :
    (cycleGraph 4).Free (erdosC4FreeGraph p) := by
  rintro ⟨f⟩
  have h01 : (erdosC4FreeGraph p).Adj (f (0 : Fin 4)) (f (1 : Fin 4)) :=
    f.toHom.map_rel (by decide)
  have h12 : (erdosC4FreeGraph p).Adj (f (1 : Fin 4)) (f (2 : Fin 4)) :=
    f.toHom.map_rel (by decide)
  have h23 : (erdosC4FreeGraph p).Adj (f (2 : Fin 4)) (f (3 : Fin 4)) :=
    f.toHom.map_rel (by decide)
  have h30 : (erdosC4FreeGraph p).Adj (f (3 : Fin 4)) (f (0 : Fin 4)) :=
    f.toHom.map_rel (by decide)
  have hne02 : f (0 : Fin 4) ≠ f (2 : Fin 4) := fun h ↦ absurd (f.injective h) (by decide)
  have hne13 : f (1 : Fin 4) ≠ f (3 : Fin 4) := fun h ↦ absurd (f.injective h) (by decide)
  -- Helper: two distinct points and two distinct lines cannot form a `K_{2,2}` in the affine plane.
  have hno_quad : ∀ (x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ : ZMod p),
      (x₁, y₁) ≠ (x₂, y₂) → (a₁, b₁) ≠ (a₂, b₂) →
      y₁ = a₁ * x₁ + b₁ → y₁ = a₂ * x₁ + b₂ →
      y₂ = a₁ * x₂ + b₁ → y₂ = a₂ * x₂ + b₂ → False := by
    intro x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ hp_ne hl_ne h1 h2 h3 h4
    have hprod : (a₁ - a₂) * (x₁ - x₂) = 0 := by
      have : (a₁ - a₂) * (x₁ - x₂) = (y₁ - y₂) - (y₁ - y₂) := by
        calc (a₁ - a₂) * (x₁ - x₂)
            = (a₁ * x₁ + b₁ - (a₁ * x₂ + b₁)) - (a₂ * x₁ + b₂ - (a₂ * x₂ + b₂)) := by ring
          _ = (y₁ - y₂) - (y₁ - y₂) := by rw [← h1, ← h2, ← h3, ← h4]
      rw [this, sub_self]
    rcases mul_eq_zero.mp hprod with ha | hx
    · have haeq : a₁ = a₂ := sub_eq_zero.mp ha
      subst haeq
      have hbeq : b₁ = b₂ := by
        have : a₁ * x₁ + b₁ = a₁ * x₁ + b₂ := h1.symm.trans h2
        exact add_left_cancel this
      exact hl_ne (Prod.ext rfl hbeq)
    · have hxeq : x₁ = x₂ := sub_eq_zero.mp hx
      subst hxeq
      have hyeq : y₁ = y₂ := h1.trans h3.symm
      exact hp_ne (Prod.ext rfl hyeq)
  have haux : ∀ v0 v1 v2 v3 : AffinePlaneVertex p,
      (erdosC4FreeGraph p).Adj v0 v1 → (erdosC4FreeGraph p).Adj v1 v2 →
      (erdosC4FreeGraph p).Adj v2 v3 → (erdosC4FreeGraph p).Adj v3 v0 →
      v0 ≠ v2 → v1 ≠ v3 → False := by
    intro v0 v1 v2 v3 h01 h12 h23 h30 hne02 hne13
    rcases v0 with ⟨x₁, y₁⟩ | ⟨a₁, b₁⟩
    · rcases v1 with ⟨_, _⟩ | ⟨a₁, b₁⟩
      · exact False.elim h01
      · rcases v2 with ⟨x₂, y₂⟩ | ⟨_, _⟩
        · rcases v3 with ⟨_, _⟩ | ⟨a₂, b₂⟩
          · exact False.elim h23
          · exact hno_quad x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂
              (fun h ↦ hne02 (congrArg Sum.inl h)) (fun h ↦ hne13 (congrArg Sum.inr h))
              h01 h30 h12 h23
        · exact False.elim h12
    · rcases v1 with ⟨x₁, y₁⟩ | ⟨_, _⟩
      · rcases v2 with ⟨_, _⟩ | ⟨a₂, b₂⟩
        · exact False.elim h12
        · rcases v3 with ⟨x₂, y₂⟩ | ⟨_, _⟩
          · exact hno_quad x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂
              (fun h ↦ hne13 (congrArg Sum.inl h)) (fun h ↦ hne02 (congrArg Sum.inr h))
              h01 h12 h30 h23
          · exact False.elim h23
      · exact False.elim h01
  exact haux (f (0 : Fin 4)) (f (1 : Fin 4)) (f (2 : Fin 4)) (f (3 : Fin 4))
    h01 h12 h23 h30 hne02 hne13

/-- For every `p ≥ 1`, `erdosC4FreeGraph p` has exactly `p³` edges (`Θ(n^{3/2})` on `n = 2 * p²`
vertices, `main.tex:222`). -/
theorem erdosC4FreeGraph_card_edges (p : ℕ) [NeZero p] :
    (erdosC4FreeGraph p).edgeFinset.card = p ^ 3 := by
  let φ : ZMod p × ZMod p × ZMod p → Sym2 (AffinePlaneVertex p) :=
    fun t ↦ s(Sum.inl (t.1, t.2.1), Sum.inr (t.2.2, t.2.1 - t.2.2 * t.1))
  have hmem : ∀ t, φ t ∈ (erdosC4FreeGraph p).edgeFinset := by
    rintro ⟨x, y, a⟩
    rw [SimpleGraph.mem_edgeFinset]
    change y = a * x + (y - a * x)
    ring
  have hinj : Function.Injective φ := by
    rintro ⟨x₁, y₁, a₁⟩ ⟨x₂, y₂, a₂⟩ h
    dsimp only [φ] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨hL, hR⟩ | ⟨hbad, _⟩
    · have h1 := Sum.inl.inj hL
      have h2 := Sum.inr.inj hR
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h2 with ⟨rfl, _⟩
      rfl
    · cases hbad
  have hsurj : ∀ e ∈ (erdosC4FreeGraph p).edgeFinset, ∃ t, φ t = e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      cases u with
      | inl pt =>
        cases v with
        | inl _ => exact False.elim he
        | inr ln =>
          rcases pt with ⟨x, y⟩
          rcases ln with ⟨a, b⟩
          change y = a * x + b at he
          refine ⟨(x, y, a), ?_⟩
          have hb : y - a * x = b := by rw [he]; ring
          simp only [φ, hb]
      | inr ln =>
        cases v with
        | inr _ => exact False.elim he
        | inl pt =>
          rcases pt with ⟨x, y⟩
          rcases ln with ⟨a, b⟩
          change y = a * x + b at he
          refine ⟨(x, y, a), ?_⟩
          have hb : y - a * x = b := by rw [he]; ring
          simp only [φ, hb, Sym2.eq_swap]
  have heq : (erdosC4FreeGraph p).edgeFinset = Finset.univ.image φ := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨hsurj e, fun ⟨t, ht⟩ ↦ ht ▸ hmem t⟩
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  simp only [Fintype.card_prod, ZMod.card]
  ring

/-- **Turán / Kővári–Sós–Turán upper bound for `C₄`-free graphs** (`main.tex:222`, via
`Cslib.kovari_sos_turan`): every `C₄`-free graph `G` on `n` vertices satisfies
`n * (2 * |E(G)| - n)² ≤ (n * (n - 1))²` (hence `|E(G)| = O(n^{3/2})`, matching
`erdosC4FreeGraph_card_edges`). -/
theorem c4Free_card_edges_upper_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (cycleGraph 4).Free G) :
    Fintype.card V * (2 * G.edgeFinset.card - Fintype.card V) ^ 2 ≤
      (Fintype.card V * (Fintype.card V - 1)) ^ 2 := by
  classical
  let S : Finset (V × V) := Finset.univ.filter fun p ↦ G.Adj p.1 p.2
  have hS_card : S.card = 2 * G.edgeFinset.card := by
    have hsum : S.card = ∑ u : V, G.degree u := by
      have h1 : S.card = ∑ u : V, (G.neighborFinset u).card := by
        have hbi : S = Finset.univ.biUnion fun u : V ↦
            (G.neighborFinset u).image fun v ↦ (u, v) := by
          ext ⟨u, v⟩
          simp [S, SimpleGraph.mem_neighborFinset]
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          exact Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
        · intro u _ w _ huw
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hpu hpw
          simp only [Finset.mem_image] at hpu hpw
          obtain ⟨_, _, rfl⟩ := hpu
          obtain ⟨_, _, heq⟩ := hpw
          exact huw (Prod.mk.inj heq).1.symm
      rw [h1]
      exact Finset.sum_congr rfl fun u _ ↦ G.card_neighborFinset_eq_degree (v := u)
    rw [hsum, G.sum_degrees_eq_twice_card_edges]
  have hrect : ∀ I J : Finset V, I.card = 2 → J.card = 2 → ¬ I ×ˢ J ⊆ S := by
    intro I J hI hJ hsub
    obtain ⟨u₁, u₂, hu, rfl⟩ := Finset.card_eq_two.mp hI
    obtain ⟨v₁, v₂, hv, rfl⟩ := Finset.card_eq_two.mp hJ
    have h11 : G.Adj u₁ v₁ := (Finset.mem_filter.mp (@hsub (u₁, v₁) (by simp))).2
    have h12 : G.Adj u₁ v₂ := (Finset.mem_filter.mp (@hsub (u₁, v₂) (by simp))).2
    have h21 : G.Adj u₂ v₁ := (Finset.mem_filter.mp (@hsub (u₂, v₁) (by simp))).2
    have h22 : G.Adj u₂ v₂ := (Finset.mem_filter.mp (@hsub (u₂, v₂) (by simp))).2
    have hu₁v₁ : u₁ ≠ v₁ := G.ne_of_adj h11
    have hu₁v₂ : u₁ ≠ v₂ := G.ne_of_adj h12
    have hu₂v₁ : u₂ ≠ v₁ := G.ne_of_adj h21
    have hu₂v₂ : u₂ ≠ v₂ := G.ne_of_adj h22
    -- Construct the `4`-cycle `u₁ - v₁ - u₂ - v₂ - u₁`.
    let f : Fin 4 → V
      | ⟨0, _⟩ => u₁
      | ⟨1, _⟩ => v₁
      | ⟨2, _⟩ => u₂
      | ⟨3, _⟩ => v₂
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [f] at hij
      all_goals first
        | rfl
        | exact absurd hij hu₁v₁
        | exact absurd hij.symm hu₁v₁
        | exact absurd hij hu
        | exact absurd hij.symm hu
        | exact absurd hij hu₁v₂
        | exact absurd hij.symm hu₁v₂
        | exact absurd hij hu₂v₁
        | exact absurd hij.symm hu₂v₁
        | exact absurd hij hv
        | exact absurd hij.symm hv
        | exact absurd hij hu₂v₂
        | exact absurd hij.symm hu₂v₂
    have hmap : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals simp only [cycleGraph_adj] at hij
      all_goals first
        | exact absurd hij (by decide)
        | exact h11
        | exact h11.symm
        | exact h21
        | exact h21.symm
        | exact h22
        | exact h22.symm
        | exact h12
        | exact h12.symm
    exact hfree ⟨⟨⟨f, @hmap⟩, hinj⟩⟩
  have hkst := Cslib.kovari_sos_turan S (s := 2) hrect
  rw [hS_card] at hkst
  have hsub1 : Fintype.card V + 1 - 2 = Fintype.card V - 1 := by omega
  simp only [show 2 - 1 = 1 from rfl, one_mul, hsub1] at hkst
  exact hkst

/-! ### Part 2: Alice–Bob Reduction Graph & Set Disjointness Characterization (`main.tex:222`) -/

/-- The Alice–Bob `CONGEST` reduction graph on `V ⊕ V` (`main.tex:222`):
given a base graph `G : SimpleGraph V` whose edges are indexed by `idx : Fin k ≃ G.edgeFinset`
and two `k`-bit strings `x, y : Cslib.BitString k`:
- Alice's copy (`Sum.inl`) contains the edges `e` of `G` with `x (idx.symm e) = true`,
- Bob's copy (`Sum.inr`) contains the edges `e` of `G` with `y (idx.symm e) = true`, and
- corresponding vertices `Sum.inl u` and `Sum.inr u` are connected by a perfect matching. -/
@[expose]
def disjointnessGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (idx : Fin k ≃ G.edgeFinset)
    (x y : Cslib.BitString k) : SimpleGraph (V ⊕ V) where
  Adj u v :=
    match u, v with
    | Sum.inl a, Sum.inl b =>
        ∃ h : s(a, b) ∈ G.edgeFinset, x (idx.symm ⟨s(a, b), h⟩) = true
    | Sum.inr a, Sum.inr b =>
        ∃ h : s(a, b) ∈ G.edgeFinset, y (idx.symm ⟨s(a, b), h⟩) = true
    | Sum.inl a, Sum.inr b => a = b
    | Sum.inr a, Sum.inl b => a = b
  symm := ⟨fun u v h ↦ by
    cases u with
    | inl a =>
      cases v with
      | inl b =>
        obtain ⟨hm, hx⟩ := h
        have hm' : s(b, a) ∈ G.edgeFinset := by rwa [Sym2.eq_swap]
        have heq : (⟨s(b, a), hm'⟩ : G.edgeFinset) = ⟨s(a, b), hm⟩ := Subtype.ext Sym2.eq_swap
        exact ⟨hm', by rw [heq]; exact hx⟩
      | inr b => exact h.symm
    | inr a =>
      cases v with
      | inl b => exact h.symm
      | inr b =>
        obtain ⟨hm, hy⟩ := h
        have hm' : s(b, a) ∈ G.edgeFinset := by rwa [Sym2.eq_swap]
        have heq : (⟨s(b, a), hm'⟩ : G.edgeFinset) = ⟨s(a, b), hm⟩ := Subtype.ext Sym2.eq_swap
        exact ⟨hm', by rw [heq]; exact hy⟩⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl a =>
      obtain ⟨hm, _⟩ := h
      exact G.loopless.irrefl a ((SimpleGraph.mem_edgeFinset (G := G)).mp hm)
    | inr a =>
      obtain ⟨hm, _⟩ := h
      exact G.loopless.irrefl a ((SimpleGraph.mem_edgeFinset (G := G)).mp hm)⟩

/-- Decidability of adjacency in `disjointnessGraph`. -/
instance instDecidableRelDisjointnessGraphAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (idx : Fin k ≃ G.edgeFinset)
    (x y : Cslib.BitString k) : DecidableRel (disjointnessGraph G idx x y).Adj := fun u v ↦ by
  cases u <;> cases v <;> dsimp only [disjointnessGraph] <;> infer_instance

/-- **Exact `4`-cycle characterization of `disjointnessGraph`** (`main.tex:222`, corrected sign):
when the base graph `G` is `C₄`-free, the combined graph `disjointnessGraph G idx x y` contains
a `4`-cycle **if and only if** `x` and `y` are **not** disjoint
(`Cslib.Communication.disjointness x y = false`). -/
theorem disjointnessGraph_contains_c4_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (cycleGraph 4).Free G)
    {k : ℕ} (idx : Fin k ≃ G.edgeFinset) (x y : Cslib.BitString k) :
    cycleGraph 4 ⊑ disjointnessGraph G idx x y ↔ Cslib.Communication.disjointness x y = false := by
  constructor
  · rintro ⟨f⟩
    have h01 : (disjointnessGraph G idx x y).Adj (f (0 : Fin 4)) (f (1 : Fin 4)) :=
      f.toHom.map_rel (by decide)
    have h12 : (disjointnessGraph G idx x y).Adj (f (1 : Fin 4)) (f (2 : Fin 4)) :=
      f.toHom.map_rel (by decide)
    have h23 : (disjointnessGraph G idx x y).Adj (f (2 : Fin 4)) (f (3 : Fin 4)) :=
      f.toHom.map_rel (by decide)
    have h30 : (disjointnessGraph G idx x y).Adj (f (3 : Fin 4)) (f (0 : Fin 4)) :=
      f.toHom.map_rel (by decide)
    have hne02 : f (0 : Fin 4) ≠ f (2 : Fin 4) := fun h ↦ absurd (f.injective h) (by decide)
    have hne13 : f (1 : Fin 4) ≠ f (3 : Fin 4) := fun h ↦ absurd (f.injective h) (by decide)
    -- Helper: a `4`-cycle in `G` contradicts `hfree`.
    have hno_c4_G : ∀ (a b c d : V),
        G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False := by
      intro a b c d hab hbc hcd hda hac hbd
      have hab_ne := G.ne_of_adj hab
      have hbc_ne := G.ne_of_adj hbc
      have hcd_ne := G.ne_of_adj hcd
      have hda_ne := G.ne_of_adj hda
      let g : Fin 4 → V
        | ⟨0, _⟩ => a
        | ⟨1, _⟩ => b
        | ⟨2, _⟩ => c
        | ⟨3, _⟩ => d
      have hinj : Function.Injective g := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp only [g] at hij
        all_goals first
          | rfl
          | exact absurd hij hab_ne | exact absurd hij.symm hab_ne
          | exact absurd hij hbc_ne | exact absurd hij.symm hbc_ne
          | exact absurd hij hcd_ne | exact absurd hij.symm hcd_ne
          | exact absurd hij hda_ne | exact absurd hij.symm hda_ne
          | exact absurd hij hac | exact absurd hij.symm hac
          | exact absurd hij hbd | exact absurd hij.symm hbd
      have hmap : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (g i) (g j) := by
        intro i j hij
        fin_cases i <;> fin_cases j
        all_goals simp only [cycleGraph_adj] at hij
        all_goals first
          | exact absurd hij (by decide)
          | exact hab | exact hab.symm | exact hbc | exact hbc.symm
          | exact hcd | exact hcd.symm | exact hda | exact hda.symm
      exact hfree ⟨⟨⟨g, @hmap⟩, hinj⟩⟩
    -- Helper: a shared edge `(u, v)` selected by both `x` and `y` implies `disjointness = false`.
    have hboth : ∀ {u v : V} (hm : s(u, v) ∈ G.edgeFinset),
        x (idx.symm ⟨s(u, v), hm⟩) = true →
        y (idx.symm ⟨s(u, v), hm⟩) = true →
        Cslib.Communication.disjointness x y = false := by
      intro u v hm hx hy
      simp only [Cslib.Communication.disjointness, decide_eq_false_iff_not]
      intro hall
      have h0 := hall (idx.symm ⟨s(u, v), hm⟩)
      rw [hx, hy] at h0
      exact Bool.noConfusion h0
    have haux : ∀ v0 v1 v2 v3 : V ⊕ V,
        (disjointnessGraph G idx x y).Adj v0 v1 →
        (disjointnessGraph G idx x y).Adj v1 v2 →
        (disjointnessGraph G idx x y).Adj v2 v3 →
        (disjointnessGraph G idx x y).Adj v3 v0 →
        v0 ≠ v2 → v1 ≠ v3 → Cslib.Communication.disjointness x y = false := by
      intro v0 v1 v2 v3 h01 h12 h23 h30 hne02 hne13
      rcases v0 with v0 | v0 <;> rcases v1 with v1 | v1 <;>
        rcases v2 with v2 | v2 <;> rcases v3 with v3 | v3
      · exact False.elim (hno_c4_G v0 v1 v2 v3
          ((SimpleGraph.mem_edgeFinset (G := G)).mp h01.1)
          ((SimpleGraph.mem_edgeFinset (G := G)).mp h12.1)
          ((SimpleGraph.mem_edgeFinset (G := G)).mp h23.1)
          ((SimpleGraph.mem_edgeFinset (G := G)).mp h30.1)
          (fun h ↦ hne02 (congrArg Sum.inl h)) (fun h ↦ hne13 (congrArg Sum.inl h)))
      · exact False.elim (hne02 (congrArg Sum.inl (h30.symm.trans h23.symm)))
      · exact False.elim (hne13 (congrArg Sum.inl (h12.trans h23)))
      · change v1 = v2 at h12
        change v3 = v0 at h30
        subst h12; subst h30
        obtain ⟨hm, hx⟩ := h01
        obtain ⟨hm', hy⟩ := h23
        have heq : (⟨s(v1, v3), hm'⟩ : G.edgeFinset) = ⟨s(v3, v1), hm⟩ := Subtype.ext Sym2.eq_swap
        rw [heq] at hy
        exact hboth hm hx hy
      · exact False.elim (hne02 (congrArg Sum.inl (h01.trans h12)))
      · exact False.elim (hne02 (congrArg Sum.inl (h01.trans h12)))
      · change v0 = v1 at h01
        change v2 = v3 at h23
        subst h01; subst h23
        obtain ⟨hm, hx⟩ := h30
        obtain ⟨hm', hy⟩ := h12
        have heq : (⟨s(v0, v2), hm'⟩ : G.edgeFinset) = ⟨s(v2, v0), hm⟩ := Subtype.ext Sym2.eq_swap
        rw [heq] at hy
        exact hboth hm hx hy
      · exact False.elim (hne13 (congrArg Sum.inr (h01.symm.trans h30.symm)))
      · exact False.elim (hne13 (congrArg Sum.inl (h01.symm.trans h30.symm)))
      · change v0 = v1 at h01
        change v2 = v3 at h23
        subst h01; subst h23
        obtain ⟨hm, hx⟩ := h12
        obtain ⟨hm', hy⟩ := h30
        have heq : (⟨s(v2, v0), hm'⟩ : G.edgeFinset) = ⟨s(v0, v2), hm⟩ := Subtype.ext Sym2.eq_swap
        rw [heq] at hy
        exact hboth hm hx hy
      · exact False.elim (hne02 (congrArg Sum.inr (h01.trans h12)))
      · exact False.elim (hne02 (congrArg Sum.inr (h01.trans h12)))
      · change v1 = v2 at h12
        change v3 = v0 at h30
        subst h12; subst h30
        obtain ⟨hm, hy⟩ := h01
        obtain ⟨hm', hx⟩ := h23
        have heq : (⟨s(v1, v3), hm'⟩ : G.edgeFinset) = ⟨s(v3, v1), hm⟩ := Subtype.ext Sym2.eq_swap
        rw [heq] at hx
        exact hboth hm hx hy
      · exact False.elim (hne13 (congrArg Sum.inr (h12.trans h23)))
      · exact False.elim (hne02 (congrArg Sum.inr (h30.symm.trans h23.symm)))
      · exact False.elim (hno_c4_G v0 v1 v2 v3
          ((SimpleGraph.mem_edgeFinset (G := G)).mp h01.1)
          ((SimpleGraph.mem_edgeFinset (G := G)).mp h12.1)
          ((SimpleGraph.mem_edgeFinset (G := G)).mp h23.1)
          ((SimpleGraph.mem_edgeFinset (G := G)).mp h30.1)
          (fun h ↦ hne02 (congrArg Sum.inr h)) (fun h ↦ hne13 (congrArg Sum.inr h)))
    exact haux (f (0 : Fin 4)) (f (1 : Fin 4)) (f (2 : Fin 4)) (f (3 : Fin 4))
      h01 h12 h23 h30 hne02 hne13
  · -- Backward: if `disjointness x y = false`, pick `i` with `x i = true ∧ y i = true`.
    intro hndisj
    simp only [Cslib.Communication.disjointness, decide_eq_false_iff_not] at hndisj
    push Not at hndisj
    obtain ⟨i, hi⟩ := hndisj
    have hxy : x i = true ∧ y i = true := by
      cases hx : x i <;> cases hy : y i <;> simp_all
    rcases hidx : idx i with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := (SimpleGraph.mem_edgeFinset (G := G)).mp he
      have huv : u ≠ v := G.ne_of_adj hadj
      have hidx_eq : idx.symm ⟨s(u, v), he⟩ = i := by
        rw [← hidx, Equiv.symm_apply_apply]
      have he_swap : s(v, u) ∈ G.edgeFinset := by rwa [Sym2.eq_swap]
      have hidx_swap : idx.symm ⟨s(v, u), he_swap⟩ = i := by
        have heq : (⟨s(v, u), he_swap⟩ : G.edgeFinset) = ⟨s(u, v), he⟩ := Subtype.ext Sym2.eq_swap
        rw [heq, hidx_eq]
      let f : Fin 4 → V ⊕ V
        | ⟨0, _⟩ => Sum.inl u
        | ⟨1, _⟩ => Sum.inl v
        | ⟨2, _⟩ => Sum.inr v
        | ⟨3, _⟩ => Sum.inr u
      have hinj : Function.Injective f := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp only [f] at hab
        all_goals first
          | rfl
          | exact absurd (Sum.inl.inj hab) huv
          | exact absurd (Sum.inl.inj hab).symm huv
          | exact absurd (Sum.inr.inj hab) huv
          | exact absurd (Sum.inr.inj hab).symm huv
          | cases hab
      have hmap : ∀ a b : Fin 4, (cycleGraph 4).Adj a b →
          (disjointnessGraph G idx x y).Adj (f a) (f b) := by
        intro a b hab
        fin_cases a <;> fin_cases b
        all_goals simp only [cycleGraph_adj] at hab
        all_goals first
          | exact absurd hab (by decide)
          | exact rfl
          | exact ⟨he, by rw [hidx_eq]; exact hxy.1⟩
          | exact ⟨he_swap, by rw [hidx_swap]; exact hxy.1⟩
          | exact ⟨he, by rw [hidx_eq]; exact hxy.2⟩
          | exact ⟨he_swap, by rw [hidx_swap]; exact hxy.2⟩
      exact ⟨⟨⟨f, @hmap⟩, hinj⟩⟩

/-- **Formalization note counterexample (`main.tex:222`)**: the literal prose statement at
`main.tex:222` ("the combined graph contains a 4-cycle if and only if the input strings `x, y`
are disjoint") omits the negation "not". On the `C₄`-free graph `K₂` with disjoint inputs
`x = y = (false)`, `disjointness x y = true` while `disjointnessGraph` contains no `4`-cycle. -/
theorem not_disjointnessGraph_contains_c4_iff_disjoint :
    let G : SimpleGraph (Fin 2) := ⊤
    have hcard : G.edgeFinset.card = 1 := by decide
    let idx : Fin 1 ≃ G.edgeFinset := (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe]; exact hcard)).symm
    (cycleGraph 4).Free G ∧
      ¬ (∀ x y : Cslib.BitString 1,
        cycleGraph 4 ⊑ disjointnessGraph G idx x y ↔
          Cslib.Communication.disjointness x y = true) := by
  intro G hcard idx
  have hfree : (cycleGraph 4).Free G := by
    rintro ⟨c⟩
    have hle := Fintype.card_le_of_injective c c.injective
    simp only [Fintype.card_fin] at hle
    omega
  refine ⟨hfree, fun hall ↦ ?_⟩
  have h0 := hall (fun _ ↦ false) (fun _ ↦ false)
  have hdisj : Cslib.Communication.disjointness (fun _ : Fin 1 ↦ false) (fun _ ↦ false) = true := by
    decide
  have hc4 := h0.mpr hdisj
  have hfalse := (disjointnessGraph_contains_c4_iff G hfree idx _ _).mp hc4
  rw [hdisj] at hfalse
  exact Bool.noConfusion hfalse

/-! ### Part 3: `CONGEST`-to-2-Party Communication Simulation (`main.tex:222`) -/

section Simulation

variable {V S : Type*} [Fintype V] [DecidableEq V] {k B : ℕ}

/-- Alice's local adjacency in `disjointnessGraph G idx x y` on her own vertices `V`, plus the
matching edge to Bob's copy, depends solely on `x`. -/
private def aliceNbrs (G : SimpleGraph V) [DecidableRel G.Adj] (idx : Fin k ≃ G.edgeFinset)
    (x : Cslib.BitString k) (u : V) : Finset (V ⊕ V) :=
  insert (Sum.inr u)
    ((G.neighborFinset u).filter (fun v ↦
      if h : s(u, v) ∈ G.edgeFinset then x (idx.symm ⟨s(u, v), h⟩) = true else false) |>.map
      ⟨Sum.inl, Sum.inl_injective⟩)

/-- Bob's local neighborhood in `disjointnessGraph G idx x y` depends solely on `y`. -/
private def bobNbrs (G : SimpleGraph V) [DecidableRel G.Adj] (idx : Fin k ≃ G.edgeFinset)
    (y : Cslib.BitString k) (u : V) : Finset (V ⊕ V) :=
  insert (Sum.inl u)
    ((G.neighborFinset u).filter (fun v ↦
      if h : s(u, v) ∈ G.edgeFinset then y (idx.symm ⟨s(u, v), h⟩) = true else false) |>.map
      ⟨Sum.inr, Sum.inr_injective⟩)

private theorem aliceNbrs_eq_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (idx : Fin k ≃ G.edgeFinset) (x y : Cslib.BitString k) (u : V) :
    aliceNbrs G idx x u = (disjointnessGraph G idx x y).neighborFinset (Sum.inl u) := by
  ext w
  simp only [aliceNbrs, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
    SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk]
  cases w with
  | inl v =>
    simp only [Sum.inl.injEq, disjointnessGraph, false_or, reduceCtorEq]
    constructor
    · rintro ⟨v', ⟨hadj, hx⟩, rfl⟩
      have hm : s(u, v') ∈ G.edgeFinset := (SimpleGraph.mem_edgeFinset (G := G)).mpr hadj
      simp only [hm, ↓reduceDIte] at hx
      exact ⟨hm, hx⟩
    · rintro ⟨hm, hx⟩
      refine ⟨v, ⟨(SimpleGraph.mem_edgeFinset (G := G)).mp hm, ?_⟩, rfl⟩
      simp only [hm, ↓reduceDIte]
      exact hx
  | inr v =>
    simp only [Sum.inr.injEq, disjointnessGraph, reduceCtorEq, and_false, exists_false, or_false]
    exact eq_comm

private theorem bobNbrs_eq_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (idx : Fin k ≃ G.edgeFinset) (x y : Cslib.BitString k) (u : V) :
    bobNbrs G idx y u = (disjointnessGraph G idx x y).neighborFinset (Sum.inr u) := by
  ext w
  simp only [bobNbrs, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
    SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk]
  cases w with
  | inl v =>
    simp only [Sum.inl.injEq, disjointnessGraph, reduceCtorEq, and_false, exists_false, or_false]
    exact eq_comm
  | inr v =>
    simp only [Sum.inr.injEq, disjointnessGraph, false_or, reduceCtorEq]
    constructor
    · rintro ⟨v', ⟨hadj, hy⟩, rfl⟩
      have hm : s(u, v') ∈ G.edgeFinset := (SimpleGraph.mem_edgeFinset (G := G)).mpr hadj
      simp only [hm, ↓reduceDIte] at hy
      exact ⟨hm, hy⟩
    · rintro ⟨hm, hy⟩
      refine ⟨v, ⟨(SimpleGraph.mem_edgeFinset (G := G)).mp hm, ?_⟩, rfl⟩
      simp only [hm, ↓reduceDIte]
      exact hy

/-- Alice's local simulation of `P.stateCongest` on her side `Sum.inl u`, given only `x` and the
transcript `trB` of cross-matching messages sent from Bob to Alice in previous rounds. -/
private def aliceState (P : NetworkProtocol (V ⊕ V) S (Cslib.BitString B) Bool)
    (G : SimpleGraph V) [DecidableRel G.Adj] (idx : Fin k ≃ G.edgeFinset)
    (x : Cslib.BitString k) (trB : ℕ → V → Cslib.BitString B) : ℕ → V → S
  | 0, u => P.init (Sum.inl u) (aliceNbrs G idx x u)
  | r + 1, u =>
    P.recv r (Sum.inl u) (aliceState P G idx x trB r u) fun w ↦
      match w with
      | Sum.inl v =>
          if h : s(u, v) ∈ G.edgeFinset then
            if x (idx.symm ⟨s(u, v), h⟩) = true then
              some (P.send r (Sum.inl v) (aliceState P G idx x trB r v) (Sum.inl u))
            else none
          else none
      | Sum.inr v => if u = v then some (trB r u) else none

/-- Bob's local simulation of `P.stateCongest` on his side `Sum.inr u`, given only `y` and the
transcript `trA` of cross-matching messages sent from Alice to Bob in previous rounds. -/
private def bobState (P : NetworkProtocol (V ⊕ V) S (Cslib.BitString B) Bool)
    (G : SimpleGraph V) [DecidableRel G.Adj] (idx : Fin k ≃ G.edgeFinset)
    (y : Cslib.BitString k) (trA : ℕ → V → Cslib.BitString B) : ℕ → V → S
  | 0, u => P.init (Sum.inr u) (bobNbrs G idx y u)
  | r + 1, u =>
    P.recv r (Sum.inr u) (bobState P G idx y trA r u) fun w ↦
      match w with
      | Sum.inl v => if u = v then some (trA r u) else none
      | Sum.inr v =>
          if h : s(u, v) ∈ G.edgeFinset then
            if y (idx.symm ⟨s(u, v), h⟩) = true then
              some (P.send r (Sum.inr v) (bobState P G idx y trA r v) (Sum.inr u))
            else none
          else none

private theorem aliceState_eq_stateCongest
    (P : NetworkProtocol (V ⊕ V) S (Cslib.BitString B) Bool)
    (G : SimpleGraph V) [DecidableRel G.Adj] (idx : Fin k ≃ G.edgeFinset)
    (x y : Cslib.BitString k) (trB : ℕ → V → Cslib.BitString B) (r : ℕ)
    (htr : ∀ t < r, ∀ u : V, trB t u =
      P.send t (Sum.inr u) (P.stateCongest (disjointnessGraph G idx x y) t (Sum.inr u))
        (Sum.inl u))
    (u : V) :
    aliceState P G idx x trB r u =
      P.stateCongest (disjointnessGraph G idx x y) r (Sum.inl u) := by
  induction r generalizing u with
  | zero =>
    simp only [aliceState, NetworkProtocol.stateCongest_zero]
    rw [aliceNbrs_eq_neighborFinset G idx x y u]
  | succ r ih =>
    have ihr : ∀ v, aliceState P G idx x trB r v =
        P.stateCongest (disjointnessGraph G idx x y) r (Sum.inl v) :=
      fun v ↦ ih (fun t ht ↦ htr t (Nat.lt_succ_of_lt ht)) v
    rw [aliceState, NetworkProtocol.stateCongest_succ, ihr u]
    congr 1
    funext w
    cases w with
    | inl v =>
      by_cases hm : s(u, v) ∈ G.edgeFinset
      · simp only [hm, ↓reduceDIte]
        by_cases hx : x (idx.symm ⟨s(u, v), hm⟩) = true
        · have hadj : (disjointnessGraph G idx x y).Adj (Sum.inl u) (Sum.inl v) := ⟨hm, hx⟩
          simp only [hx, hadj, ↓reduceIte, ihr v]
        · have hnadj : ¬ (disjointnessGraph G idx x y).Adj (Sum.inl u) (Sum.inl v) := by
            rintro ⟨_, h⟩; exact hx h
          simp only [hx, hnadj, ↓reduceIte, Bool.false_eq_true]
      · have hnadj : ¬ (disjointnessGraph G idx x y).Adj (Sum.inl u) (Sum.inl v) := by
          rintro ⟨h, _⟩; exact hm h
        simp only [hm, ↓reduceDIte, hnadj, ↓reduceIte]
    | inr v =>
      by_cases huv : u = v
      · subst huv
        have hadj : (disjointnessGraph G idx x y).Adj (Sum.inl u) (Sum.inr u) := rfl
        simp only [hadj, ↓reduceIte, htr r (Nat.lt_succ_self r) u]
      · have hnadj : ¬ (disjointnessGraph G idx x y).Adj (Sum.inl u) (Sum.inr v) := huv
        simp only [huv, hnadj, ↓reduceIte]

private theorem bobState_eq_stateCongest
    (P : NetworkProtocol (V ⊕ V) S (Cslib.BitString B) Bool)
    (G : SimpleGraph V) [DecidableRel G.Adj] (idx : Fin k ≃ G.edgeFinset)
    (x y : Cslib.BitString k) (trA : ℕ → V → Cslib.BitString B) (r : ℕ)
    (htr : ∀ t < r, ∀ u : V, trA t u =
      P.send t (Sum.inl u) (P.stateCongest (disjointnessGraph G idx x y) t (Sum.inl u))
        (Sum.inr u))
    (u : V) :
    bobState P G idx y trA r u =
      P.stateCongest (disjointnessGraph G idx x y) r (Sum.inr u) := by
  induction r generalizing u with
  | zero =>
    simp only [bobState, NetworkProtocol.stateCongest_zero]
    rw [bobNbrs_eq_neighborFinset G idx x y u]
  | succ r ih =>
    have ihr : ∀ v, bobState P G idx y trA r v =
        P.stateCongest (disjointnessGraph G idx x y) r (Sum.inr v) :=
      fun v ↦ ih (fun t ht ↦ htr t (Nat.lt_succ_of_lt ht)) v
    rw [bobState, NetworkProtocol.stateCongest_succ, ihr u]
    congr 1
    funext w
    cases w with
    | inl v =>
      by_cases huv : u = v
      · subst huv
        have hadj : (disjointnessGraph G idx x y).Adj (Sum.inr u) (Sum.inl u) := rfl
        simp only [hadj, ↓reduceIte, htr r (Nat.lt_succ_self r) u]
      · have hnadj : ¬ (disjointnessGraph G idx x y).Adj (Sum.inr u) (Sum.inl v) := huv
        simp only [huv, hnadj, ↓reduceIte]
    | inr v =>
      by_cases hm : s(u, v) ∈ G.edgeFinset
      · simp only [hm, ↓reduceDIte]
        by_cases hy : y (idx.symm ⟨s(u, v), hm⟩) = true
        · have hadj : (disjointnessGraph G idx x y).Adj (Sum.inr u) (Sum.inr v) := ⟨hm, hy⟩
          simp only [hy, hadj, ↓reduceIte, ihr v]
        · have hnadj : ¬ (disjointnessGraph G idx x y).Adj (Sum.inr u) (Sum.inr v) := by
            rintro ⟨_, h⟩; exact hy h
          simp only [hy, hnadj, ↓reduceIte, Bool.false_eq_true]
      · have hnadj : ¬ (disjointnessGraph G idx x y).Adj (Sum.inr u) (Sum.inr v) := by
          rintro ⟨h, _⟩; exact hm h
        simp only [hm, ↓reduceDIte, hnadj, ↓reduceIte]

/-- Pack a vector `V → BitString B` into a single `BitString (Fintype.card V * B)`. -/
private noncomputable def packRoundMsgs (f : V → Cslib.BitString B) :
    Cslib.BitString (Fintype.card V * B) :=
  let e := Fintype.equivFin V
  fun i ↦
    let p := finProdFinEquiv.symm i
    f (e.symm p.1) p.2

/-- Unpack `BitString (Fintype.card V * B)` back into `V → BitString B`. -/
private noncomputable def unpackRoundMsgs (bs : Cslib.BitString (Fintype.card V * B)) :
    V → Cslib.BitString B :=
  let e := Fintype.equivFin V
  fun u j ↦ bs (finProdFinEquiv (e u, j))

omit [DecidableEq V] in
private theorem unpackRoundMsgs_packRoundMsgs (f : V → Cslib.BitString B) :
    unpackRoundMsgs (packRoundMsgs f) = f := by
  funext u j
  simp only [unpackRoundMsgs, packRoundMsgs, Equiv.symm_apply_apply]

/-- Recursive 2-party protocol simulating the first `r` rounds of cross-matching messages of
`P` on `disjointnessGraph G idx x y`, returning the transcripts `(trA, trB)`. -/
private noncomputable def simTranscript
    (P : NetworkProtocol (V ⊕ V) S (Cslib.BitString B) Bool)
    (G : SimpleGraph V) [DecidableRel G.Adj] (idx : Fin k ≃ G.edgeFinset) :
    ℕ → Protocol (Cslib.BitString k) (Cslib.BitString k)
      ((ℕ → V → Cslib.BitString B) × (ℕ → V → Cslib.BitString B))
  | 0 => Protocol.output (fun _ _ _ ↦ false, fun _ _ _ ↦ false)
  | r + 1 =>
    (simTranscript P G idx r).bind fun tr ↦
      Protocol.aliceSend (Fintype.card V * B)
        (fun x ↦ packRoundMsgs fun u ↦
          P.send r (Sum.inl u) (aliceState P G idx x tr.2 r u) (Sum.inr u))
        fun msgA ↦
          Protocol.bobSend (Fintype.card V * B)
            (fun y ↦ packRoundMsgs fun u ↦
              P.send r (Sum.inr u) (bobState P G idx y tr.1 r u) (Sum.inl u))
            fun msgB ↦
              Protocol.output
                (fun t ↦ if t = r then unpackRoundMsgs msgA else tr.1 t,
                  fun t ↦ if t = r then unpackRoundMsgs msgB else tr.2 t)

private theorem simTranscript_depth_le
    (P : NetworkProtocol (V ⊕ V) S (Cslib.BitString B) Bool)
    (G : SimpleGraph V) [DecidableRel G.Adj] (idx : Fin k ≃ G.edgeFinset) (r : ℕ) :
    (simTranscript P G idx r).depth ≤ 2 * r * (Fintype.card V * B) := by
  induction r with
  | zero => simp [simTranscript]
  | succ r ih =>
    simp only [simTranscript]
    refine (Protocol.depth_bind_le (d := 2 * (Fintype.card V * B)) fun _ ↦ ?_).trans ?_
    · refine (Protocol.depth_aliceSend_le (d := Fintype.card V * B) fun _ ↦ ?_).trans ?_
      · exact (Protocol.depth_bobSend_le (d := 0) fun _ ↦ by simp [Protocol.depth]).trans (by omega)
      · omega
    · calc (simTranscript P G idx r).depth + 2 * (Fintype.card V * B)
          ≤ 2 * r * (Fintype.card V * B) + 2 * (Fintype.card V * B) := by omega
        _ = 2 * (r + 1) * (Fintype.card V * B) := by ring

private theorem simTranscript_correct
    (P : NetworkProtocol (V ⊕ V) S (Cslib.BitString B) Bool)
    (G : SimpleGraph V) [DecidableRel G.Adj] (idx : Fin k ≃ G.edgeFinset)
    (x y : Cslib.BitString k) (r : ℕ) :
    (∀ t < r, ∀ u : V, ((simTranscript P G idx r).run x y).1 t u =
      P.send t (Sum.inl u) (P.stateCongest (disjointnessGraph G idx x y) t (Sum.inl u))
        (Sum.inr u)) ∧
    (∀ t < r, ∀ u : V, ((simTranscript P G idx r).run x y).2 t u =
      P.send t (Sum.inr u) (P.stateCongest (disjointnessGraph G idx x y) t (Sum.inr u))
        (Sum.inl u)) := by
  induction r with
  | zero => exact ⟨fun _ ht ↦ absurd ht (Nat.not_lt_zero _),
      fun _ ht ↦ absurd ht (Nat.not_lt_zero _)⟩
  | succ r ih =>
    simp only [simTranscript, Protocol.run_bind, Protocol.run_aliceSend, Protocol.run_bobSend,
      Protocol.run_output, unpackRoundMsgs_packRoundMsgs]
    refine ⟨fun t ht u ↦ ?_, fun t ht u ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · have hne : t ≠ r := ne_of_lt hlt
        simp only [hne, ↓reduceIte]
        exact ih.1 t hlt u
      · simp only [↓reduceIte]
        rw [aliceState_eq_stateCongest P G idx x y _ t ih.2 u]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · have hne : t ≠ r := ne_of_lt hlt
        simp only [hne, ↓reduceIte]
        exact ih.2 t hlt u
      · simp only [↓reduceIte]
        rw [bobState_eq_stateCongest P G idx x y _ t ih.1 u]

/-- Full 2-party `Cslib.Communication.Protocol` simulating an `R`-round `CONGEST` protocol `P`
(with `B`-bit messages) on `disjointnessGraph G idx x y` and outputting `true` iff every vertex
of `disjointnessGraph G idx x y` outputs `false` (`main.tex:222`). -/
noncomputable def simulateCongestDisjointness
    (P : NetworkProtocol (V ⊕ V) S (Cslib.BitString B) Bool)
    (G : SimpleGraph V) [DecidableRel G.Adj] (idx : Fin k ≃ G.edgeFinset) (R : ℕ) :
    Protocol (Cslib.BitString k) (Cslib.BitString k) Bool :=
  (simTranscript P G idx R).bind fun tr ↦
    Protocol.alice
      (fun x ↦ decide (∃ u : V, P.output (Sum.inl u) (aliceState P G idx x tr.2 R u) = true))
      (Protocol.bob
        (fun y ↦ decide (∃ u : V, P.output (Sum.inr u) (bobState P G idx y tr.1 R u) = true))
        (Protocol.output true)
        (Protocol.output false))
      (Protocol.output false)

/-- Communication cost of `simulateCongestDisjointness`: at most `2 * R * |V| * B + 2` bits
(`2 * R * |V| * B` bits for the `R` rounds across the `|V|` matching edges plus 2 bits for the
final OR of Alice's and Bob's local outputs). -/
theorem simulateCongestDisjointness_depth_le
    (P : NetworkProtocol (V ⊕ V) S (Cslib.BitString B) Bool)
    (G : SimpleGraph V) [DecidableRel G.Adj] (idx : Fin k ≃ G.edgeFinset) (R : ℕ) :
    (simulateCongestDisjointness P G idx R).depth ≤ 2 * R * Fintype.card V * B + 2 := by
  unfold simulateCongestDisjointness
  refine (Protocol.depth_bind_le (d := 2) fun _ ↦ ?_).trans ?_
  · simp [Protocol.depth]
  · have htr := simTranscript_depth_le P G idx R
    calc (simTranscript P G idx R).depth + 2
        ≤ 2 * R * (Fintype.card V * B) + 2 := by omega
      _ = 2 * R * Fintype.card V * B + 2 := by ring

/-- Exact output behavior of `simulateCongestDisjointness`: it returns `true` iff every node in
`disjointnessGraph G idx x y` outputs `false`. -/
theorem simulateCongestDisjointness_run
    (P : NetworkProtocol (V ⊕ V) S (Cslib.BitString B) Bool)
    (G : SimpleGraph V) [DecidableRel G.Adj] (idx : Fin k ≃ G.edgeFinset) (R : ℕ)
    (x y : Cslib.BitString k) :
    (simulateCongestDisjointness P G idx R).run x y =
      decide (∀ w : V ⊕ V, P.runCongest (disjointnessGraph G idx x y) R w = false) := by
  have htr := simTranscript_correct P G idx x y R
  unfold simulateCongestDisjointness
  simp only [Protocol.run_bind, Protocol.run_alice, Protocol.run_bob, Protocol.run_output]
  have hA : (∃ u : V, P.output (Sum.inl u)
      (aliceState P G idx x ((simTranscript P G idx R).run x y).2 R u) = true) ↔
      ∃ u : V, P.runCongest (disjointnessGraph G idx x y) R (Sum.inl u) = true := by
    constructor <;> rintro ⟨u, hu⟩ <;> refine ⟨u, ?_⟩
    · rw [aliceState_eq_stateCongest P G idx x y _ R htr.2 u] at hu
      exact hu
    · rw [aliceState_eq_stateCongest P G idx x y _ R htr.2 u]
      exact hu
  have hB : (∃ u : V, P.output (Sum.inr u)
      (bobState P G idx y ((simTranscript P G idx R).run x y).1 R u) = true) ↔
      ∃ u : V, P.runCongest (disjointnessGraph G idx x y) R (Sum.inr u) = true := by
    constructor <;> rintro ⟨u, hu⟩ <;> refine ⟨u, ?_⟩
    · rw [bobState_eq_stateCongest P G idx x y _ R htr.1 u] at hu
      exact hu
    · rw [bobState_eq_stateCongest P G idx x y _ R htr.1 u]
      exact hu
  by_cases ha : ∃ u : V, P.output (Sum.inl u)
      (aliceState P G idx x ((simTranscript P G idx R).run x y).2 R u) = true
  · simp only [ha, decide_true, Bool.cond_true]
    symm
    rw [decide_eq_false_iff_not]
    intro hall
    obtain ⟨u, hu⟩ := hA.mp ha
    have hfalse := hall (Sum.inl u)
    rw [hu] at hfalse
    exact Bool.noConfusion hfalse
  · simp only [ha, decide_false, Bool.cond_false]
    by_cases hb : ∃ u : V, P.output (Sum.inr u)
        (bobState P G idx y ((simTranscript P G idx R).run x y).1 R u) = true
    · simp only [hb, decide_true, Bool.cond_true]
      symm
      rw [decide_eq_false_iff_not]
      intro hall
      obtain ⟨u, hu⟩ := hB.mp hb
      have hfalse := hall (Sum.inr u)
      rw [hu] at hfalse
      exact Bool.noConfusion hfalse
    · simp only [hb, decide_false, Bool.cond_false]
      symm
      rw [decide_eq_true_eq]
      intro w
      cases w with
      | inl u =>
        cases hv : P.runCongest (disjointnessGraph G idx x y) R (Sum.inl u)
        · rfl
        · exact absurd (hA.mpr ⟨u, hv⟩) ha
      | inr u =>
        cases hv : P.runCongest (disjointnessGraph G idx x y) R (Sum.inr u)
        · rfl
        · exact absurd (hB.mpr ⟨u, hv⟩) hb

/-- Pointwise equivalence between `simulateCongestDisjointness` computing `disjointness x y` and
`P` solving `4`-cycle detection on `disjointnessGraph G idx x y`. -/
theorem simulateCongestDisjointness_eq_disjointness_iff
    (P : NetworkProtocol (V ⊕ V) S (Cslib.BitString B) Bool)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (cycleGraph 4).Free G)
    (idx : Fin k ≃ G.edgeFinset) (R : ℕ) (x y : Cslib.BitString k) :
    (simulateCongestDisjointness P G idx R).run x y = Cslib.Communication.disjointness x y ↔
      SolvesDetection (cycleGraph 4) (disjointnessGraph G idx x y)
        (P.runCongest (disjointnessGraph G idx x y) R) := by
  rw [simulateCongestDisjointness_run, solvesDetection_iff_exists_eq_true,
    disjointnessGraph_contains_c4_iff G hfree idx x y]
  have hiff : (∀ w, P.runCongest (disjointnessGraph G idx x y) R w = false) ↔
      ¬ ∃ w, P.runCongest (disjointnessGraph G idx x y) R w = true := by
    constructor
    · rintro hall ⟨w, hw⟩
      rw [hall w] at hw
      exact Bool.noConfusion hw
    · intro hne w
      cases hv : P.runCongest (disjointnessGraph G idx x y) R w
      · rfl
      · exact absurd ⟨w, hv⟩ hne
  cases hd : Cslib.Communication.disjointness x y
  · simp only [decide_eq_false_iff_not, hiff, not_not, iff_true]
  · simp only [decide_eq_true_eq, hiff, Bool.true_eq_false, iff_false]

end Simulation

/-! ### Part 4: Deterministic and Randomized `Ω(√N / B)` Lower Bounds (`main.tex:222`) -/

/-- **General deterministic `CONGEST` `4`-cycle lower bound via Set Disjointness** (`main.tex:222`):
for any `C₄`-free graph `G` on `V` with `k > 0` edges, any `R`-round deterministic `CONGEST`
protocol with `B`-bit messages solving `4`-cycle detection on all graphs over `V ⊕ V` satisfies
`k ≤ 2 * R * |V| * B + 1`. -/
theorem fourCycle_congest_det_lower_bound_of_c4Free {V S : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (cycleGraph 4).Free G)
    (hk : 0 < G.edgeFinset.card) (R B : ℕ)
    (P : NetworkProtocol (V ⊕ V) S (Cslib.BitString B) Bool)
    (hsol : ∀ (H : SimpleGraph (V ⊕ V)) [DecidableRel H.Adj],
      SolvesDetection (cycleGraph 4) H (P.runCongest H R)) :
    G.edgeFinset.card ≤ 2 * R * Fintype.card V * B + 1 := by
  classical
  let k := G.edgeFinset.card
  let idx : Fin k ≃ G.edgeFinset :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe G.edgeFinset)).symm
  let q := simulateCongestDisjointness P G idx R
  have hrun : q.run = Cslib.Communication.disjointness := by
    funext x y
    exact (simulateCongestDisjointness_eq_disjointness_iff P G hfree idx R x y).mpr
      (hsol (disjointnessGraph G idx x y))
  have hcomp := Cslib.Communication.ecomplexity_disjointness (n := k) hk
  have hle : Protocol.ecomplexity (fun (x y : Cslib.BitString k) b ↦
      Cslib.Communication.disjointness x y = b) Set.univ Set.univ ≤ q.depth := by
    apply Protocol.ecomplexity_le_depth
    intro x _ y _
    exact (congrFun (congrFun hrun x) y).symm
  rw [hcomp] at hle
  have hdepth : k + 1 ≤ q.depth := by exact_mod_cast hle
  have hbound : q.depth ≤ 2 * R * Fintype.card V * B + 2 :=
    simulateCongestDisjointness_depth_le P G idx R
  omega

/-- **Deterministic `Ω(√N / B)` `CONGEST` lower bound for `4`-cycle detection** (`main.tex:222`):
instantiating `fourCycle_congest_det_lower_bound_of_c4Free` on `erdosC4FreeGraph p` (giving a
`CONGEST` network on `N = 4 * p²` vertices) yields `p³ ≤ 4 * R * p² * B + 1`, hence
`p ≤ 4 * R * B` and `Nat.sqrt N ≤ 8 * R * B` for every prime `p`. For `B = O(log N)`, this gives
`R = Ω(√N / log N)`. -/
theorem fourCycle_congest_det_lower_bound {S : Type*} (p : ℕ) [Fact p.Prime] (R B : ℕ)
    (P : NetworkProtocol (AffinePlaneVertex p ⊕ AffinePlaneVertex p) S (Cslib.BitString B) Bool)
    (hsol : ∀ (H : SimpleGraph (AffinePlaneVertex p ⊕ AffinePlaneVertex p)) [DecidableRel H.Adj],
      SolvesDetection (cycleGraph 4) H (P.runCongest H R)) :
    Nat.sqrt (Fintype.card (AffinePlaneVertex p ⊕ AffinePlaneVertex p)) ≤ 8 * R * B := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hG_edges : (erdosC4FreeGraph p).edgeFinset.card = p ^ 3 := erdosC4FreeGraph_card_edges p
  have hG_verts : Fintype.card (AffinePlaneVertex p) = 2 * p ^ 2 :=
    erdosC4FreeGraph_card_vertices p
  have hk_pos : 0 < (erdosC4FreeGraph p).edgeFinset.card := by
    rw [hG_edges]; positivity
  have hlb := fourCycle_congest_det_lower_bound_of_c4Free (erdosC4FreeGraph p)
    (erdosC4FreeGraph_free_c4 p) hk_pos R B P hsol
  rw [hG_edges, hG_verts] at hlb
  have hp_le : p ≤ 4 * R * B := by
    by_contra hgt
    push Not at hgt
    have h4 : 4 * R * B + 1 ≤ p := hgt
    have hmul : (4 * R * B + 1) * p ^ 2 ≤ p * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) h4
    have hp2_ge : 4 ≤ p ^ 2 := by nlinarith
    have hcalc : 2 * R * (2 * p ^ 2) * B + 1 < (4 * R * B + 1) * p ^ 2 := by nlinarith
    have hp3 : p * p ^ 2 = p ^ 3 := by ring
    omega
  have hN : Fintype.card (AffinePlaneVertex p ⊕ AffinePlaneVertex p) = (2 * p) * (2 * p) := by
    rw [Fintype.card_sum, hG_verts]; ring
  rw [hN, Nat.sqrt_eq]
  linarith

/-- **Randomized `Ω(√N / B)` `CONGEST` lower bound for `4`-cycle detection** (`main.tex:222`):
using `Cslib.Communication.PublicCoin.le_mul_ecomplexityFun_disjointness_add` (the randomized
Set Disjointness lower bound), any public-coin randomized `CONGEST` protocol on
`N = 4 * p²` vertices with `B`-bit messages, worst-case round bound `≤ R`, and error probability
at most `1 / 3` on every graph satisfies `p³ ≤ 2¹⁶ * (4 * R * p² * B + 2) + 2¹²`. In particular,
for every prime `p ≥ 2¹⁷`, `Nat.sqrt N ≤ 2²⁰ * R * B`. -/
theorem fourCycle_congest_rand_lower_bound {S : Type*} (p : ℕ) [Fact p.Prime] (R B : ℕ)
    (μ : PublicCoinCongest (AffinePlaneVertex p ⊕ AffinePlaneVertex p) S Bool B)
    (hrounds : Cslib.Probability.PMF.maxCost (·.rounds) μ ≤ R)
    (hsol : (congestRandomizedCost (AffinePlaneVertex p ⊕ AffinePlaneVertex p) S
      (Cslib.BitString B) Bool).Solves μ (1 / 3) (SolvesDetection (cycleGraph 4)) Set.univ) :
    p ^ 3 ≤ 2 ^ 16 * (4 * R * p ^ 2 * B + 2) + 2 ^ 12 := by
  let G := erdosC4FreeGraph p
  have hG_edges : G.edgeFinset.card = p ^ 3 := erdosC4FreeGraph_card_edges p
  have hG_verts : Fintype.card (AffinePlaneVertex p) = 2 * p ^ 2 :=
    erdosC4FreeGraph_card_vertices p
  let idx : Fin (p ^ 3) ≃ G.edgeFinset :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hG_edges])).symm
  let φ : RoundBoundedProtocol (AffinePlaneVertex p ⊕ AffinePlaneVertex p) S
      (Cslib.BitString B) Bool →
      Protocol (Cslib.BitString (p ^ 3)) (Cslib.BitString (p ^ 3)) Bool :=
    fun P ↦ simulateCongestDisjointness P.protocol G idx P.rounds
  let μ' : PublicCoin (Cslib.BitString (p ^ 3)) (Cslib.BitString (p ^ 3)) Bool := μ.map φ
  -- Step 1: `μ'` solves `disjointness` with error at most `1 / 3`.
  have hsol' : μ'.Solves (1 / 3) (fun x y b ↦ Cslib.Communication.disjointness x y = b)
      Set.univ Set.univ := by
    intro x _ y _
    have hxy := hsol (disjointnessGraph G idx x y) (Set.mem_univ _)
    have heq_err : μ'.errorProb (fun x y b ↦ Cslib.Communication.disjointness x y = b) x y =
        (congestRandomizedCost (AffinePlaneVertex p ⊕ AffinePlaneVertex p) S
          (Cslib.BitString B) Bool).errorProb μ (SolvesDetection (cycleGraph 4))
          (disjointnessGraph G idx x y) := by
      simp only [PublicCoin.errorProb, Cslib.RandomizedCost.errorProb,
        Cslib.Probability.PMF.errorProb, μ', PMF.toOuterMeasure_map_apply]
      congr 2
      ext P
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_iff_not]
      have hcongr : (congestRandomizedCost (AffinePlaneVertex p ⊕ AffinePlaneVertex p) S
          (Cslib.BitString B) Bool).eval P (disjointnessGraph G idx x y) =
          P.protocol.runCongest (disjointnessGraph G idx x y) P.rounds :=
        congestRandomizedCost_eval P (disjointnessGraph G idx x y)
      rw [hcongr, eq_comm]
      exact simulateCongestDisjointness_eq_disjointness_iff P.protocol G
        (erdosC4FreeGraph_free_c4 p) idx P.rounds x y
    rw [heq_err]
    exact hxy
  -- Step 2: Every protocol in the support of `μ'` has depth at most `4 * R * p² * B + 2`.
  have hdepth' : μ'.depth ≤ (4 * R * p ^ 2 * B + 2 : ℕ) := by
    rw [PublicCoin.depth_le_iff]
    intro q hq
    rw [PMF.mem_support_map_iff] at hq
    obtain ⟨P, hP_supp, rfl⟩ := hq
    have hPR : (P.rounds : ℕ∞) ≤ R :=
      (Cslib.Probability.PMF.le_maxCost hP_supp).trans hrounds
    have hPR_nat : P.rounds ≤ R := by exact_mod_cast hPR
    have hbd := simulateCongestDisjointness_depth_le P.protocol G idx P.rounds
    rw [hG_verts] at hbd
    have hle : (φ P).depth ≤ 4 * R * p ^ 2 * B + 2 := by
      have h1 : 2 * P.rounds * (2 * p ^ 2) * B ≤ 2 * R * (2 * p ^ 2) * B := by
        gcongr
      calc (φ P).depth ≤ 2 * P.rounds * (2 * p ^ 2) * B + 2 := hbd
        _ ≤ 2 * R * (2 * p ^ 2) * B + 2 := by omega
        _ = 4 * R * p ^ 2 * B + 2 := by ring
    exact_mod_cast hle
  -- Step 3: Apply CslibFrontier's randomized Set Disjointness lower bound.
  have hecomp_le : PublicCoin.ecomplexityFun (1 / 3)
      (Cslib.Communication.disjointness :
        Cslib.BitString (p ^ 3) → Cslib.BitString (p ^ 3) → Bool) ≤
      (4 * R * p ^ 2 * B + 2 : ℕ) :=
    (PublicCoin.ecomplexity_le_depth hsol').trans hdepth'
  have hdisj_lb := PublicCoin.le_mul_ecomplexityFun_disjointness_add (p ^ 3)
  have hcomb : ((p ^ 3 : ℕ) : ℕ∞) ≤
      (2 ^ 16 * (4 * R * p ^ 2 * B + 2) + 2 ^ 12 : ℕ) := by
    calc ((p ^ 3 : ℕ) : ℕ∞)
        ≤ 2 ^ 16 * PublicCoin.ecomplexityFun (1 / 3)
            (Cslib.Communication.disjointness :
              Cslib.BitString (p ^ 3) → Cslib.BitString (p ^ 3) → Bool) + 2 ^ 12 := hdisj_lb
      _ ≤ 2 ^ 16 * ((4 * R * p ^ 2 * B + 2 : ℕ) : ℕ∞) + 2 ^ 12 := by gcongr
      _ = ((2 ^ 16 * (4 * R * p ^ 2 * B + 2) + 2 ^ 12 : ℕ) : ℕ∞) := by push_cast; rfl
  exact_mod_cast hcomb

end Papers.arxiv_2203_06597
