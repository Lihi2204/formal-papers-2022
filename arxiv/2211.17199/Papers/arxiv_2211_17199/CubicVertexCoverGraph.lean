module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yohai Trabelsi, Abhijin Adiga, Sarit Kraus,
   S. S. Ravi, Daniel J. Rosenkrantz, "Resource Sharing Through Multi-Round Matchings",
   arXiv:2211.17199v1, https://arxiv.org/abs/2211.17199v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import Mathlib.Combinatorics.SimpleGraph.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Cubic Graph Construction for `MVCCubic`

Defines cubic (`3`-regular) graphs (`IsCubicGraph`), the decision problem `MVCCubic` (Minimum
Vertex Cover restricted to cubic graphs), its `NP` membership, and the degree-reducing `P_{2n-1}` +
`J₅` gadget graph `toCubicGraph G`, together with its exact adjacency characterization and proof
that `toCubicGraph G` is `3`-regular whenever `1 ≤ |V(G)|`.

## Main definitions

- `IsCubicGraph`, `isCubicBool`, `MVCCubic`.
- `k4Graph`, `subcubicLen`, `subcubicN`, `subcubicDeg`, `deficiencies`, `gadgetBase`,
  `cubicVertices`, `pathEdges`, `extEdges`, `gadgetEdges`, `toCubicGraph`, `toCubicVertexCover`.

## Main results

- `isCubicBool_eq_true_iff`, `computableInPolyTime_isCubicBool`.
- `MVCCubic_mem_NP`: `MVCCubic ∈ NP encVertexCoverInstance`.
- `isCubicGraph_toCubicGraph`: every vertex of `toCubicGraph G` has exact degree `3`.
-/

public section

namespace Papers.arxiv_2211_17199

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset

private theorem mul_add_div_right {u L t : ℕ} (ht : t < L) : (u * L + t) / L = u := by
  have hL : 0 < L := Nat.zero_lt_of_lt ht
  rw [Nat.mul_comm u L, Nat.mul_add_div hL, Nat.div_eq_of_lt ht, Nat.add_zero]

private theorem mul_add_mod_right {u L t : ℕ} (ht : t < L) : (u * L + t) % L = t := by
  rw [Nat.mul_comm u L, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

/-! ### Cubic graphs and `MVCCubic` -/

/-- A `Graph` is **cubic** (`3`-regular) when every declared vertex has exact degree `3` in the
induced simple graph `G.induced`. -/
def IsCubicGraph (G : Graph) : Prop :=
  G.induced.IsRegularOfDegree 3

theorem isCubicGraph_iff (G : Graph) : IsCubicGraph G ↔ G.induced.IsRegularOfDegree 3 :=
  Iff.rfl

/-- Executable test checking whether every distinct declared vertex of `G` has exact degree `3`. -/
def isCubicBool (G : Graph) : Bool :=
  G.distinctVertices.all fun v =>
    decide ((G.distinctVertices.filter fun w => G.adjBool v w).length = 3)

theorem isCubicBool_eq_true_iff (G : Graph) : isCubicBool G = true ↔ IsCubicGraph G := by
  classical
  have hdeg : ∀ v : {u // u ∈ G.vertices},
      (G.distinctVertices.filter fun w => G.adjBool v.1 w).length = G.induced.degree v := by
    intro v
    have hnd : (G.distinctVertices.filter fun w => G.adjBool v.1 w).Nodup :=
      G.nodup_distinctVertices.filter _
    rw [← List.toFinset_card_of_nodup hnd, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw => ⟨w, ?_⟩) ?_ ?_ ?_
    · exact Graph.mem_distinctVertices.1 (List.mem_filter.1 (List.mem_toFinset.1 hw)).1
    · intro w hw
      have hw' := List.mem_filter.1 (List.mem_toFinset.1 hw)
      rw [SimpleGraph.mem_neighborFinset]
      exact (G.adjBool_eq_true_iff v.1 w).1 hw'.2
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      refine ⟨w.1, List.mem_toFinset.2 (List.mem_filter.2
        ⟨Graph.mem_distinctVertices.2 w.2, (G.adjBool_eq_true_iff v.1 w.1).2 hw⟩), rfl⟩
  simp only [isCubicBool, List.all_eq_true, decide_eq_true_eq, IsCubicGraph,
    SimpleGraph.IsRegularOfDegree]
  constructor
  · intro h v; rw [← hdeg v]; exact h v.1 (Graph.mem_distinctVertices.2 v.2)
  · intro h v hv
    have hv' : v ∈ G.vertices := Graph.mem_distinctVertices.1 hv
    simpa only [hdeg ⟨v, hv'⟩] using h ⟨v, hv'⟩

theorem computableInPolyTime_isCubicBool :
    ComputableInPolyTime isCubicBool encGraph encBool := by
  have hfilt : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.distinctVertices.filter fun w => p.1.adjBool p.2 w)
      (encPair encGraph encNat) (encList encNat) :=
    filterWithInput (by fun_prop) Graph.computableInPolyTime_adjBool
  have hlen : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (p.1.distinctVertices.filter fun w => p.1.adjBool p.2 w).length)
      (encPair encGraph encNat) encUnary :=
    (length_list encNat).comp hfilt
  have hrow : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        decide ((p.1.distinctVertices.filter fun w => p.1.adjBool p.2 w).length = 3))
      (encPair encGraph encNat) encBool :=
    hlen.decide_eq' (const 3)
  exact allWith hrow (by fun_prop : ComputableInPolyTime (fun G : Graph => G) encGraph encGraph)
    (by fun_prop)

/-- **Minimum Vertex Cover on Cubic Graphs (`MVCCubic`)**: instances `(G, k)` where `G` is cubic
(`3`-regular) and has a vertex cover of size `k`. -/
def MVCCubic : Set VertexCoverInstance :=
  {x | x ∈ VertexCover ∧ IsCubicGraph x.graph}

theorem mem_MVCCubic_iff {x : VertexCoverInstance} :
    x ∈ MVCCubic ↔ x ∈ VertexCover ∧ IsCubicGraph x.graph :=
  Iff.rfl

/-- `MVCCubic` belongs to `NP`: verify cubicity deterministically and check the subset certificate
using `VertexCover.verifier`. -/
theorem MVCCubic_mem_NP : MVCCubic ∈ NP encVertexCoverInstance := by
  let ver : VertexCoverInstance × List Bool → Bool := fun y =>
    isCubicBool y.1.graph && VertexCover.verifier y
  refine ⟨Polynomial.X, ver, ?_, ?_⟩
  · exact bool_and'
      (computableInPolyTime_isCubicBool.comp (by fun_prop))
      VertexCover.computableInPolyTime_verifier
  · intro x
    have hvc := VertexCover.isVerifier x
    rw [mem_MVCCubic_iff, hvc]
    constructor
    · rintro ⟨⟨w, hlen, hacc⟩, hcub⟩
      exact ⟨w, hlen, by simp only [ver, (isCubicBool_eq_true_iff x.graph).2 hcub, hacc,
        Bool.and_self]⟩
    · rintro ⟨w, hlen, hacc⟩
      simp only [ver, Bool.and_eq_true] at hacc
      exact ⟨⟨w, hlen, hacc.2⟩, (isCubicBool_eq_true_iff x.graph).1 hacc.1⟩

/-! ### Fixed cubic boundary gadget `K₄` -/

/-- The complete graph `K₄` on `{0, 1, 2, 3}`, used for boundary cases (`n = 0` or `k > n`). -/
def k4Graph : Graph :=
  ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]⟩

theorem isCubicGraph_k4Graph : IsCubicGraph k4Graph :=
  (isCubicBool_eq_true_iff k4Graph).1 (by decide)

theorem k4_three_mem_MVCCubic :
    (⟨k4Graph, 3⟩ : VertexCoverInstance) ∈ MVCCubic := by
  refine ⟨mem_VertexCover_iff_mk.2 ⟨{0, 1, 2}, ?_, ?_, by decide⟩, isCubicGraph_k4Graph⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> decide
  · intro u hu v hv huv
    have hne : u ≠ v := huv.ne
    simp only [k4Graph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | simp

theorem k4_two_not_mem_MVCCubic :
    (⟨k4Graph, 2⟩ : VertexCoverInstance) ∉ MVCCubic := by
  intro h
  obtain ⟨S, hSV, hcov, hcard⟩ := mem_VertexCover_iff_mk.1 h.1
  have hsub : S ⊆ ({0, 1, 2, 3} : Finset ℕ) := by
    intro v hv
    have := hSV v hv
    simp only [k4Graph, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hdiff : (({0, 1, 2, 3} : Finset ℕ) \ S).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub, hcard]; decide
  have hgt : 1 < (({0, 1, 2, 3} : Finset ℕ) \ S).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hgt
  rw [Finset.mem_sdiff] at ha hb
  have hadj : k4Graph.toSimpleGraph.Adj a b := by
    rw [Graph.toSimpleGraph_adj]
    refine ⟨hab, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha.1 with rfl | rfl | rfl | rfl <;> rcases hb.1 with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hab | decide
  have haV : a ∈ k4Graph.vertices := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha.1 with rfl | rfl | rfl | rfl <;> decide
  have hbV : b ∈ k4Graph.vertices := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb.1 with rfl | rfl | rfl | rfl <;> decide
  exact (hcov a haV b hbV hadj).elim ha.2 hb.2

/-! ### Degree-reducing path substitution and `J₅` cubic completion -/

/-- Path length `L = 2n - 1` for each vertex block in the subcubic intermediate graph `G₁`. -/
@[expose] def subcubicLen (G : Graph) : ℕ :=
  2 * G.distinctVertices.length - 1

/-- Total number of vertices `N = n(2n - 1)` in the subcubic intermediate graph `G₁`. -/
@[expose] def subcubicN (G : Graph) : ℕ :=
  G.distinctVertices.length * subcubicLen G

/-- Closed-form degree of vertex `z < subcubicN G` in the subcubic intermediate graph `G₁`. -/
@[expose] def subcubicDeg (G : Graph) (z : ℕ) : ℕ :=
  let L := subcubicLen G
  let V := G.distinctVertices
  if L = 0 then 0
  else
    let u := z / L
    let t := z % L
    (if 0 < t then 1 else 0) +
    (if t + 1 < L then 1 else 0) +
    (if t % 2 = 0 ∧ G.adjBool (V.getD u 0) (V.getD (t / 2) 0) = true then 1 else 0)

/-- List of `(z, c)` pairs indexing the `3 - subcubicDeg G z` copies of `J₅` attached to `z`. -/
@[expose] def deficiencies (G : Graph) : List (ℕ × ℕ) :=
  (List.range (subcubicN G)).flatMap fun z =>
    (List.range (3 - subcubicDeg G z)).map fun c => (z, c)

/-- Base vertex identifier `N + (3z + c) * 5` of the `c`-th `J₅` gadget attached to vertex `z`. -/
@[expose] def gadgetBase (G : Graph) (z c : ℕ) : ℕ :=
  subcubicN G + (3 * z + c) * 5

/-- Vertex list of the cubic graph `G₂`. -/
@[expose] def cubicVertices (G : Graph) : List ℕ :=
  List.range (subcubicN G) ++
    (deficiencies G).flatMap fun p =>
      let b := gadgetBase G p.1 p.2
      [b, b + 1, b + 2, b + 3, b + 4]

/-- Internal path edges of the `n` paths `P_{2n-1}` in `G₁`. -/
@[expose] def pathEdges (G : Graph) : List (ℕ × ℕ) :=
  (List.range G.distinctVertices.length).flatMap fun u =>
    (List.range (subcubicLen G - 1)).map fun t =>
      (u * subcubicLen G + t, u * subcubicLen G + t + 1)

/-- External edges replacing `{V[u], V[v]}` (`u < v`) by `((u, 2v), (v, 2u))`. -/
@[expose] def extEdges (G : Graph) : List (ℕ × ℕ) :=
  (List.range G.distinctVertices.length).flatMap fun u =>
    ((List.range G.distinctVertices.length).filter fun v =>
        decide (u < v) &&
          G.adjBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0)).map fun v =>
      (u * subcubicLen G + 2 * v, v * subcubicLen G + 2 * u)

/-- Attachment and internal edges of all `J₅` degree-completion gadgets in `G₂`. -/
@[expose] def gadgetEdges (G : Graph) : List (ℕ × ℕ) :=
  (deficiencies G).flatMap fun p =>
    let b := gadgetBase G p.1 p.2
    [(p.1, b), (b, b + 1), (b, b + 2), (b + 1, b + 3), (b + 1, b + 4),
     (b + 2, b + 3), (b + 2, b + 4), (b + 3, b + 4)]

/-- The cubic graph `G₂` constructed from `G` (for `1 ≤ G.distinctVertices.length`). -/
@[expose] def toCubicGraph (G : Graph) : Graph :=
  ⟨cubicVertices G, pathEdges G ++ extEdges G ++ gadgetEdges G⟩

/-- The polynomial-time reduction `VertexCover ≤_p MVCCubic`. -/
@[expose] def toCubicVertexCover (x : VertexCoverInstance) : VertexCoverInstance :=
  let n := x.graph.distinctVertices.length
  if n = 0 then
    if x.k = 0 then ⟨k4Graph, 3⟩ else ⟨k4Graph, 2⟩
  else if x.k ≤ n then
    ⟨toCubicGraph x.graph, n * (n - 1) + 3 * (deficiencies x.graph).length + x.k⟩
  else
    ⟨k4Graph, 2⟩

/-! ### Adjacency characterization and `3`-regularity of `toCubicGraph` -/

theorem subcubicDeg_le_three (G : Graph) (z : ℕ) : subcubicDeg G z ≤ 3 := by
  dsimp only [subcubicDeg]
  split_ifs <;> omega

theorem mem_deficiencies_iff (G : Graph) (z c : ℕ) :
    (z, c) ∈ deficiencies G ↔ z < subcubicN G ∧ c < 3 - subcubicDeg G z := by
  simp only [deficiencies, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨z', hz', c', hc', rfl, rfl⟩; exact ⟨hz', hc'⟩
  · rintro ⟨hz, hc⟩; exact ⟨z, hz, c, hc, rfl, rfl⟩

theorem gadgetBase_inj {G : Graph} {z₁ c₁ r₁ z₂ c₂ r₂ : ℕ}
    (hc₁ : c₁ < 3) (hr₁ : r₁ < 5) (hc₂ : c₂ < 3) (hr₂ : r₂ < 5)
    (h : gadgetBase G z₁ c₁ + r₁ = gadgetBase G z₂ c₂ + r₂) :
    z₁ = z₂ ∧ c₁ = c₂ ∧ r₁ = r₂ := by
  unfold gadgetBase at h; omega

theorem mem_cubicVertices_iff (G : Graph) (w : ℕ) :
    w ∈ cubicVertices G ↔
      w < subcubicN G ∨
      ∃ z c r, z < subcubicN G ∧ c < 3 - subcubicDeg G z ∧ r < 5 ∧
        w = gadgetBase G z c + r := by
  simp only [cubicVertices, List.mem_append, List.mem_range, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (hw | ⟨⟨z, c⟩, hp, hw⟩)
    · exact Or.inl hw
    · obtain ⟨hz, hc⟩ := (mem_deficiencies_iff G z c).1 hp
      dsimp only at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨z, c, 0, hz, hc, by omega, by omega⟩
      · exact Or.inr ⟨z, c, 1, hz, hc, by omega, rfl⟩
      · exact Or.inr ⟨z, c, 2, hz, hc, by omega, rfl⟩
      · exact Or.inr ⟨z, c, 3, hz, hc, by omega, rfl⟩
      · exact Or.inr ⟨z, c, 4, hz, hc, by omega, rfl⟩
  · rintro (hw | ⟨z, c, r, hz, hc, hr, rfl⟩)
    · exact Or.inl hw
    · refine Or.inr ⟨(z, c), (mem_deficiencies_iff G z c).2 ⟨hz, hc⟩, ?_⟩
      interval_cases r <;> simp

theorem gadget_not_lt_N (G : Graph) (z c r : ℕ) :
    ¬ gadgetBase G z c + r < subcubicN G := by
  unfold gadgetBase; omega

private theorem pair_mem_pathEdges_iff {G : Graph} (hn : 1 ≤ G.distinctVertices.length)
    {a b : ℕ} :
    (a, b) ∈ pathEdges G ↔
      a < subcubicN G ∧ b < subcubicN G ∧
      a / subcubicLen G = b / subcubicLen G ∧
      a % subcubicLen G + 1 = b % subcubicLen G := by
  set n := G.distinctVertices.length
  set L := subcubicLen G
  have hL : 1 ≤ L := by dsimp only [L, subcubicLen]; omega
  simp only [pathEdges, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨u, hu, t, ht, rfl, rfl⟩
    have ht1 : t < L := by omega
    have ht2 : t + 1 < L := by omega
    refine ⟨by dsimp only [subcubicN]; nlinarith, by dsimp only [subcubicN]; nlinarith, ?_, ?_⟩
    · rw [Nat.add_assoc, mul_add_div_right ht1, mul_add_div_right ht2]
    · rw [Nat.add_assoc, mul_add_mod_right ht1, mul_add_mod_right ht2]
  · rintro ⟨ha, _, hdiv, hmod⟩
    have hu : a / L < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n L ▸ ha)
    have ht : a % L < L - 1 := by have := Nat.mod_lt b hL; omega
    refine ⟨a / L, hu, a % L, ht, ?_, ?_⟩
    · linarith [Nat.div_add_mod a L, Nat.mul_comm (a / L) L]
    · have hb_dm := Nat.div_add_mod b L
      have hdiv' : a / L = b / L := hdiv
      have hmod' : a % L + 1 = b % L := hmod
      rw [← hdiv'] at hb_dm
      linarith [Nat.mul_comm (a / L) L]

private theorem pair_mem_extEdges_iff {G : Graph} (hn : 1 ≤ G.distinctVertices.length)
    {a b : ℕ} :
    (a, b) ∈ extEdges G ↔
      a < subcubicN G ∧ b < subcubicN G ∧
      a / subcubicLen G < b / subcubicLen G ∧
      a % subcubicLen G = 2 * (b / subcubicLen G) ∧
      b % subcubicLen G = 2 * (a / subcubicLen G) ∧
      G.toSimpleGraph.Adj
        (G.distinctVertices.getD (a / subcubicLen G) 0)
        (G.distinctVertices.getD (b / subcubicLen G) 0) := by
  set n := G.distinctVertices.length
  set L := subcubicLen G
  have hL : 1 ≤ L := by dsimp only [L, subcubicLen]; omega
  simp only [extEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, huv, hadj⟩, rfl, rfl⟩
    have h2v : 2 * v < L := by dsimp only [L, subcubicLen]; omega
    have h2u : 2 * u < L := by dsimp only [L, subcubicLen]; omega
    have hdu := mul_add_div_right (u := u) h2v
    have hmu := mul_add_mod_right (u := u) h2v
    have hdv := mul_add_div_right (u := v) h2u
    have hmv := mul_add_mod_right (u := v) h2u
    refine ⟨by dsimp only [subcubicN]; nlinarith, by dsimp only [subcubicN]; nlinarith,
      by rwa [hdu, hdv], by rw [hmu, hdv], by rw [hmv, hdu], by rwa [hdu, hdv]⟩
  · rintro ⟨ha, hb, hlt, hma, hmb, hadj⟩
    have hu : a / L < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n L ▸ ha)
    have hv : b / L < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n L ▸ hb)
    refine ⟨a / L, hu, b / L, ⟨hv, hlt, hadj⟩, ?_, ?_⟩
    · have hma' : a % L = 2 * (b / L) := hma
      linarith [Nat.div_add_mod a L, Nat.mul_comm (a / L) L]
    · have hmb' : b % L = 2 * (a / L) := hmb
      linarith [Nat.div_add_mod b L, Nat.mul_comm (b / L) L]

private theorem pair_mem_gadgetEdges_iff {G : Graph} {a b : ℕ} :
    (a, b) ∈ gadgetEdges G ↔
      ∃ z c, z < subcubicN G ∧ c < 3 - subcubicDeg G z ∧
        let g := gadgetBase G z c
        (a = z ∧ b = g) ∨
        (a = g ∧ b = g + 1) ∨ (a = g ∧ b = g + 2) ∨
        (a = g + 1 ∧ b = g + 3) ∨ (a = g + 1 ∧ b = g + 4) ∨
        (a = g + 2 ∧ b = g + 3) ∨ (a = g + 2 ∧ b = g + 4) ∨
        (a = g + 3 ∧ b = g + 4) := by
  simp only [gadgetEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨z, c⟩, hp, h⟩
    obtain ⟨hz, hc⟩ := (mem_deficiencies_iff G z c).1 hp
    exact ⟨z, c, hz, hc, h⟩
  · rintro ⟨z, c, hz, hc, h⟩
    exact ⟨(z, c), (mem_deficiencies_iff G z c).2 ⟨hz, hc⟩, h⟩

theorem subcubic_adj_iff {G : Graph} (hn : 1 ≤ G.distinctVertices.length)
    {a b : ℕ} (ha : a < subcubicN G) (hb : b < subcubicN G) :
    (toCubicGraph G).toSimpleGraph.Adj a b ↔
      (a / subcubicLen G = b / subcubicLen G ∧
        (a % subcubicLen G + 1 = b % subcubicLen G ∨
          b % subcubicLen G + 1 = a % subcubicLen G)) ∨
      (a / subcubicLen G ≠ b / subcubicLen G ∧
        a % subcubicLen G = 2 * (b / subcubicLen G) ∧
        b % subcubicLen G = 2 * (a / subcubicLen G) ∧
        G.toSimpleGraph.Adj
          (G.distinctVertices.getD (a / subcubicLen G) 0)
          (G.distinctVertices.getD (b / subcubicLen G) 0)) := by
  rw [Graph.toSimpleGraph_adj]
  simp only [toCubicGraph, List.mem_append, pair_mem_pathEdges_iff hn, pair_mem_extEdges_iff hn,
    pair_mem_gadgetEdges_iff]
  have hnog : ∀ x y, x < subcubicN G → y < subcubicN G →
      ¬ ∃ z c, z < subcubicN G ∧ c < 3 - subcubicDeg G z ∧
        let g := gadgetBase G z c
        (x = z ∧ y = g) ∨ (x = g ∧ y = g + 1) ∨ (x = g ∧ y = g + 2) ∨
        (x = g + 1 ∧ y = g + 3) ∨ (x = g + 1 ∧ y = g + 4) ∨
        (x = g + 2 ∧ y = g + 3) ∨ (x = g + 2 ∧ y = g + 4) ∨
        (x = g + 3 ∧ y = g + 4) := by
    intro x y hx hy ⟨z, c, _, _, h⟩
    have hg : subcubicN G ≤ gadgetBase G z c := Nat.le_add_right _ _
    rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  constructor
  · rintro ⟨_, (((⟨_, _, hd, hm⟩ | ⟨_, _, hlt, hma, hmb, hadj⟩) | hg) |
      ((⟨_, _, hd, hm⟩ | ⟨_, _, hlt, hmb, hma, hadj⟩) | hg))⟩
    · exact Or.inl ⟨hd, Or.inl hm⟩
    · exact Or.inr ⟨Nat.ne_of_lt hlt, hma, hmb, hadj⟩
    · exact absurd hg (hnog a b ha hb)
    · exact Or.inl ⟨hd.symm, Or.inr hm⟩
    · exact Or.inr ⟨Nat.ne_of_gt hlt, hma, hmb, hadj.symm⟩
    · exact absurd hg (hnog b a hb ha)
  · rintro (⟨hd, hm | hm⟩ | ⟨hne, hma, hmb, hadj⟩)
    · refine ⟨fun h => by subst h; omega, Or.inl (Or.inl (Or.inl ⟨ha, hb, hd, hm⟩))⟩
    · refine ⟨fun h => by subst h; omega, Or.inr (Or.inl (Or.inl ⟨hb, ha, hd.symm, hm⟩))⟩
    · refine ⟨fun h => by subst h; exact hne rfl, ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (Or.inl (Or.inr ⟨ha, hb, hlt, hma, hmb, hadj⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨hb, ha, hgt, hmb, hma, hadj.symm⟩))

theorem subcubic_gadget_adj_iff {G : Graph} (hn : 1 ≤ G.distinctVertices.length)
    {a z c r : ℕ} (ha : a < subcubicN G) (hz : z < subcubicN G)
    (hc : c < 3 - subcubicDeg G z) (hr : r < 5) :
    (toCubicGraph G).toSimpleGraph.Adj a (gadgetBase G z c + r) ↔ a = z ∧ r = 0 := by
  rw [Graph.toSimpleGraph_adj]
  simp only [toCubicGraph, List.mem_append, pair_mem_pathEdges_iff hn, pair_mem_extEdges_iff hn,
    pair_mem_gadgetEdges_iff]
  have hge := gadget_not_lt_N G z c r
  constructor
  · rintro ⟨_, (((⟨_, hb, _⟩ | ⟨_, hb, _⟩) | ⟨z', c', hz', hc', h⟩) |
      ((⟨hb, _⟩ | ⟨hb, _⟩) | ⟨z', c', hz', hc', h⟩))⟩
    · exact absurd hb hge
    · exact absurd hb hge
    · rcases h with ⟨ha_eq, heq⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ |
        ⟨heq, _⟩ | ⟨heq, _⟩
      · have h0 : gadgetBase G z c + r = gadgetBase G z' c' + 0 := by omega
        obtain ⟨hz_eq, _, hr_eq⟩ := gadgetBase_inj (by omega) hr (by omega) (by omega) h0
        exact ⟨ha_eq.trans hz_eq.symm, hr_eq⟩
      all_goals (exfalso; unfold gadgetBase at heq; omega)
    · exact absurd hb hge
    · exact absurd hb hge
    · rcases h with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ |
        ⟨_, heq⟩ | ⟨_, heq⟩ <;> (exfalso; unfold gadgetBase at heq; omega)
  · rintro ⟨ha_eq, rfl⟩
    subst ha_eq
    refine ⟨fun h => by unfold gadgetBase at h; omega,
      Or.inl (Or.inr ⟨a, c, ha, hc, Or.inl ⟨rfl, by omega⟩⟩)⟩

/-- Internal adjacency relation on the `5`-vertex degree-completion gadget `J₅`. -/
@[expose] def j5Adj (r₁ r₂ : ℕ) : Prop :=
  (r₁ = 0 ∧ (r₂ = 1 ∨ r₂ = 2)) ∨
  (r₁ = 1 ∧ (r₂ = 0 ∨ r₂ = 3 ∨ r₂ = 4)) ∨
  (r₁ = 2 ∧ (r₂ = 0 ∨ r₂ = 3 ∨ r₂ = 4)) ∨
  (r₁ = 3 ∧ (r₂ = 1 ∨ r₂ = 2 ∨ r₂ = 4)) ∨
  (r₁ = 4 ∧ (r₂ = 1 ∨ r₂ = 2 ∨ r₂ = 3))

private theorem gadget_pair_step {G : Graph} {z₁ c₁ r₁ z₂ c₂ r₂ z' c' k₁ k₂ : ℕ}
    (hc₁ : c₁ < 3) (hr₁ : r₁ < 5) (hc₂ : c₂ < 3) (hr₂ : r₂ < 5) (hc' : c' < 3)
    (hk₁ : k₁ < 5) (hk₂ : k₂ < 5)
    (h1 : gadgetBase G z₁ c₁ + r₁ = gadgetBase G z' c' + k₁)
    (h2 : gadgetBase G z₂ c₂ + r₂ = gadgetBase G z' c' + k₂) :
    z₁ = z₂ ∧ c₁ = c₂ ∧ r₁ = k₁ ∧ r₂ = k₂ := by
  obtain ⟨hz1, hc1, hr1⟩ := gadgetBase_inj hc₁ hr₁ hc' hk₁ h1
  obtain ⟨hz2, hc2, hr2⟩ := gadgetBase_inj hc₂ hr₂ hc' hk₂ h2
  exact ⟨hz1.trans hz2.symm, hc1.trans hc2.symm, hr1, hr2⟩

theorem gadget_gadget_adj_iff {G : Graph} (hn : 1 ≤ G.distinctVertices.length)
    {z₁ c₁ r₁ z₂ c₂ r₂ : ℕ}
    (hz₁ : z₁ < subcubicN G) (hc₁ : c₁ < 3 - subcubicDeg G z₁) (hr₁ : r₁ < 5)
    (hz₂ : z₂ < subcubicN G) (hc₂ : c₂ < 3 - subcubicDeg G z₂) (hr₂ : r₂ < 5) :
    (toCubicGraph G).toSimpleGraph.Adj (gadgetBase G z₁ c₁ + r₁) (gadgetBase G z₂ c₂ + r₂) ↔
      z₁ = z₂ ∧ c₁ = c₂ ∧ j5Adj r₁ r₂ := by
  rw [Graph.toSimpleGraph_adj]
  simp only [toCubicGraph, List.mem_append, pair_mem_pathEdges_iff hn, pair_mem_extEdges_iff hn,
    pair_mem_gadgetEdges_iff]
  have hge₁ := gadget_not_lt_N G z₁ c₁ r₁
  have hge₂ := gadget_not_lt_N G z₂ c₂ r₂
  have hc₁' : c₁ < 3 := by omega
  have hc₂' : c₂ < 3 := by omega
  constructor
  · rintro ⟨_, (((⟨h1, _⟩ | ⟨h1, _⟩) | ⟨z', c', hz', hc', h⟩) |
      ((⟨h2, _⟩ | ⟨h2, _⟩) | ⟨z', c', hz', hc', h⟩))⟩
    · exact absurd h1 hge₁
    · exact absurd h1 hge₁
    · have hc'' : c' < 3 := by omega
      rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso; unfold gadgetBase at h1; omega
      · obtain ⟨hz, hc, rfl, rfl⟩ := gadget_pair_step hc₁' hr₁ hc₂' hr₂ hc''
          (by omega : 0 < 5) (by omega : 1 < 5) (by omega) h2; exact ⟨hz, hc, by simp [j5Adj]⟩
      · obtain ⟨hz, hc, rfl, rfl⟩ := gadget_pair_step hc₁' hr₁ hc₂' hr₂ hc''
          (by omega : 0 < 5) (by omega : 2 < 5) (by omega) h2; exact ⟨hz, hc, by simp [j5Adj]⟩
      · obtain ⟨hz, hc, rfl, rfl⟩ := gadget_pair_step hc₁' hr₁ hc₂' hr₂ hc''
          (by omega : 1 < 5) (by omega : 3 < 5) h1 h2; exact ⟨hz, hc, by simp [j5Adj]⟩
      · obtain ⟨hz, hc, rfl, rfl⟩ := gadget_pair_step hc₁' hr₁ hc₂' hr₂ hc''
          (by omega : 1 < 5) (by omega : 4 < 5) h1 h2; exact ⟨hz, hc, by simp [j5Adj]⟩
      · obtain ⟨hz, hc, rfl, rfl⟩ := gadget_pair_step hc₁' hr₁ hc₂' hr₂ hc''
          (by omega : 2 < 5) (by omega : 3 < 5) h1 h2; exact ⟨hz, hc, by simp [j5Adj]⟩
      · obtain ⟨hz, hc, rfl, rfl⟩ := gadget_pair_step hc₁' hr₁ hc₂' hr₂ hc''
          (by omega : 2 < 5) (by omega : 4 < 5) h1 h2; exact ⟨hz, hc, by simp [j5Adj]⟩
      · obtain ⟨hz, hc, rfl, rfl⟩ := gadget_pair_step hc₁' hr₁ hc₂' hr₂ hc''
          (by omega : 3 < 5) (by omega : 4 < 5) h1 h2; exact ⟨hz, hc, by simp [j5Adj]⟩
    · exact absurd h2 hge₂
    · exact absurd h2 hge₂
    · have hc'' : c' < 3 := by omega
      rcases h with ⟨h2, _⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ |
        ⟨h2, h1⟩ | ⟨h2, h1⟩
      · exfalso; unfold gadgetBase at h2; omega
      · obtain ⟨hz, hc, rfl, rfl⟩ := gadget_pair_step hc₂' hr₂ hc₁' hr₁ hc''
          (by omega : 0 < 5) (by omega : 1 < 5) (by omega) h1
        exact ⟨hz.symm, hc.symm, by simp [j5Adj]⟩
      · obtain ⟨hz, hc, rfl, rfl⟩ := gadget_pair_step hc₂' hr₂ hc₁' hr₁ hc''
          (by omega : 0 < 5) (by omega : 2 < 5) (by omega) h1
        exact ⟨hz.symm, hc.symm, by simp [j5Adj]⟩
      · obtain ⟨hz, hc, rfl, rfl⟩ := gadget_pair_step hc₂' hr₂ hc₁' hr₁ hc''
          (by omega : 1 < 5) (by omega : 3 < 5) h2 h1
        exact ⟨hz.symm, hc.symm, by simp [j5Adj]⟩
      · obtain ⟨hz, hc, rfl, rfl⟩ := gadget_pair_step hc₂' hr₂ hc₁' hr₁ hc''
          (by omega : 1 < 5) (by omega : 4 < 5) h2 h1
        exact ⟨hz.symm, hc.symm, by simp [j5Adj]⟩
      · obtain ⟨hz, hc, rfl, rfl⟩ := gadget_pair_step hc₂' hr₂ hc₁' hr₁ hc''
          (by omega : 2 < 5) (by omega : 3 < 5) h2 h1
        exact ⟨hz.symm, hc.symm, by simp [j5Adj]⟩
      · obtain ⟨hz, hc, rfl, rfl⟩ := gadget_pair_step hc₂' hr₂ hc₁' hr₁ hc''
          (by omega : 2 < 5) (by omega : 4 < 5) h2 h1
        exact ⟨hz.symm, hc.symm, by simp [j5Adj]⟩
      · obtain ⟨hz, hc, rfl, rfl⟩ := gadget_pair_step hc₂' hr₂ hc₁' hr₁ hc''
          (by omega : 3 < 5) (by omega : 4 < 5) h2 h1
        exact ⟨hz.symm, hc.symm, by simp [j5Adj]⟩
  · rintro ⟨rfl, rfl, hr⟩
    refine ⟨fun h => by unfold j5Adj at hr; omega, ?_⟩
    rcases hr with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
        ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
    · exact Or.inl (Or.inr ⟨z₁, c₁, hz₁, hc₁, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩)
    · exact Or.inl (Or.inr ⟨z₁, c₁, hz₁, hc₁, Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))⟩)
    · exact Or.inr (Or.inr ⟨z₁, c₁, hz₁, hc₁, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩)
    · exact Or.inl (Or.inr ⟨z₁, c₁, hz₁, hc₁, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩)
    · exact Or.inl (Or.inr ⟨z₁, c₁, hz₁, hc₁,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩)
    · exact Or.inr (Or.inr ⟨z₁, c₁, hz₁, hc₁, Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))⟩)
    · exact Or.inl (Or.inr ⟨z₁, c₁, hz₁, hc₁,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩)
    · exact Or.inl (Or.inr ⟨z₁, c₁, hz₁, hc₁,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩)
    · exact Or.inr (Or.inr ⟨z₁, c₁, hz₁, hc₁, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩)
    · exact Or.inr (Or.inr ⟨z₁, c₁, hz₁, hc₁,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩)
    · exact Or.inl (Or.inr ⟨z₁, c₁, hz₁, hc₁,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))⟩)
    · exact Or.inr (Or.inr ⟨z₁, c₁, hz₁, hc₁,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩)
    · exact Or.inr (Or.inr ⟨z₁, c₁, hz₁, hc₁,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩)
    · exact Or.inr (Or.inr ⟨z₁, c₁, hz₁, hc₁,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))⟩)

private theorem gadget_vertex_degree_three {G : Graph} (hn : 1 ≤ G.distinctVertices.length)
    {z c r : ℕ} (hz : z < subcubicN G) (hc : c < 3 - subcubicDeg G z) (hr : r < 5)
    (v : {u // u ∈ (toCubicGraph G).vertices}) (hvEq : v.1 = gadgetBase G z c + r) :
    ((toCubicGraph G).induced.neighborFinset v).card = 3 := by
  classical
  set g := gadgetBase G z c
  have hgMem : ∀ r' < 5, g + r' ∈ (toCubicGraph G).vertices := fun r' hr' =>
    (mem_cubicVertices_iff G _).2 (Or.inr ⟨z, c, r', hz, hc, hr', rfl⟩)
  have hzMem : z ∈ (toCubicGraph G).vertices := (mem_cubicVertices_iff G _).2 (Or.inl hz)
  have hcard3 : ∀ a b d : ℕ, a ≠ b → a ≠ d → b ≠ d → ({a, b, d} : Finset ℕ).card = 3 := by
    intro a b d hab had hbd
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [hab, had, hbd]
  have hcount : ∀ S : Finset ℕ, S.card = 3 →
      (∀ x ∈ S, ∃ hx : x ∈ (toCubicGraph G).vertices, (toCubicGraph G).toSimpleGraph.Adj v.1 x) →
      (∀ w : {x // x ∈ (toCubicGraph G).vertices}, (toCubicGraph G).toSimpleGraph.Adj v.1 w.1 →
        w.1 ∈ S) →
      ((toCubicGraph G).induced.neighborFinset v).card = 3 := by
    intro S hSc hSadj hsub
    rw [← hSc]
    refine Finset.card_bij (fun w _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact hsub w hw
    · intro x hx
      obtain ⟨hxV, hadj⟩ := hSadj x hx
      refine ⟨⟨x, hxV⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hadj
  have hinner : ∀ a b d : ℕ, a < 5 → b < 5 → d < 5 → a ≠ b → a ≠ d → b ≠ d → r ≠ 0 →
      (∀ r' < 5, j5Adj r r' ↔ r' = a ∨ r' = b ∨ r' = d) →
      ((toCubicGraph G).induced.neighborFinset v).card = 3 := by
    intro a b d ha hb hd hab had hbd hr0 hiff
    refine hcount {g + a, g + b, g + d} (hcard3 _ _ _ (by omega) (by omega) (by omega)) ?_ ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨hgMem a ha, by
          rw [hvEq, gadget_gadget_adj_iff hn hz hc hr hz hc ha]
          exact ⟨rfl, rfl, (hiff a ha).2 (Or.inl rfl)⟩⟩
      · exact ⟨hgMem b hb, by
          rw [hvEq, gadget_gadget_adj_iff hn hz hc hr hz hc hb]
          exact ⟨rfl, rfl, (hiff b hb).2 (Or.inr (Or.inl rfl))⟩⟩
      · exact ⟨hgMem d hd, by
          rw [hvEq, gadget_gadget_adj_iff hn hz hc hr hz hc hd]
          exact ⟨rfl, rfl, (hiff d hd).2 (Or.inr (Or.inr rfl))⟩⟩
    · intro w hadj
      rcases (mem_cubicVertices_iff G w.1).1 w.2 with hwN | ⟨z', c', r', hz', hc', hr', hwEq⟩
      · rw [hvEq, SimpleGraph.adj_comm, subcubic_gadget_adj_iff hn hwN hz hc hr] at hadj
        exact absurd hadj.2 hr0
      · rw [hvEq, hwEq, gadget_gadget_adj_iff hn hz hc hr hz' hc' hr'] at hadj
        rcases hadj with ⟨rfl, rfl, hj⟩
        have hcases := (hiff r' hr').1 hj
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hcases with rfl | rfl | rfl
        · exact Or.inl hwEq
        · exact Or.inr (Or.inl hwEq)
        · exact Or.inr (Or.inr hwEq)
  interval_cases r
  · refine hcount {z, g + 1, g + 2}
      (hcard3 _ _ _ (by unfold g gadgetBase; omega) (by unfold g gadgetBase; omega) (by omega))
      ?_ ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨hzMem, by
          rw [hvEq, SimpleGraph.adj_comm, subcubic_gadget_adj_iff hn hz hz hc (by omega)]
          exact ⟨rfl, rfl⟩⟩
      · exact ⟨hgMem 1 (by omega), by
          rw [hvEq, gadget_gadget_adj_iff hn hz hc (by omega) hz hc (by omega)]; simp [j5Adj]⟩
      · exact ⟨hgMem 2 (by omega), by
          rw [hvEq, gadget_gadget_adj_iff hn hz hc (by omega) hz hc (by omega)]; simp [j5Adj]⟩
    · intro w hadj
      rcases (mem_cubicVertices_iff G w.1).1 w.2 with hwN | ⟨z', c', r', hz', hc', hr', hwEq⟩
      · rw [hvEq, SimpleGraph.adj_comm, subcubic_gadget_adj_iff hn hwN hz hc (by omega)] at hadj
        simp [hadj.1]
      · rw [hvEq, hwEq, gadget_gadget_adj_iff hn hz hc (by omega) hz' hc' hr'] at hadj
        rcases hadj with ⟨rfl, rfl, hj⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hj with ⟨_, rfl | rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · exact Or.inr (Or.inl hwEq)
        · exact Or.inr (Or.inr hwEq)
        all_goals omega
  · exact hinner 0 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      fun r' _ => by simp [j5Adj]
  · exact hinner 0 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      fun r' _ => by simp [j5Adj]
  · exact hinner 1 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      fun r' _ => by simp [j5Adj]
  · exact hinner 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      fun r' _ => by simp [j5Adj]

/-- Every vertex of `toCubicGraph G` (when `1 ≤ |V(G)|`) has exact degree `3`. -/
theorem isCubicGraph_toCubicGraph {G : Graph} (hn : 1 ≤ G.distinctVertices.length) :
    IsCubicGraph (toCubicGraph G) := by
  classical
  set n := G.distinctVertices.length
  set L := subcubicLen G
  set N := subcubicN G
  have hL : 1 ≤ L := by dsimp only [L, subcubicLen]; omega
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases (mem_cubicVertices_iff G v.1).1 v.2 with hvN | ⟨z, c, r, hz, hc, hr, hvEq⟩
  · set u := v.1 / L
    set t := v.1 % L
    have hu : u < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n L ▸ hvN)
    have ht : t < L := Nat.mod_lt _ hL
    have hv_decomp : u * L + t = v.1 := by
      have hdm := Nat.div_add_mod v.1 L
      have hmc := Nat.mul_comm (v.1 / L) L
      change v.1 / L * L + v.1 % L = v.1
      linarith
    have hdeg_le : subcubicDeg G v.1 ≤ 3 := subcubicDeg_le_three G v.1
    let sLo := (toCubicGraph G).induced.neighborFinset v |>.filter fun w => w.1 < N
    let sHi := (toCubicGraph G).induced.neighborFinset v |>.filter fun w => ¬ w.1 < N
    have hsplit : ((toCubicGraph G).induced.neighborFinset v).card = sLo.card + sHi.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hcardHi : sHi.card = 3 - subcubicDeg G v.1 := by
      rw [← Fintype.card_fin (3 - subcubicDeg G v.1)]
      refine Finset.card_bij
        (fun w hw => (⟨((w.1 - N) / 5) % 3, ?_⟩ : Fin (3 - subcubicDeg G v.1))) ?_ ?_ ?_
      · have hw' := Finset.mem_filter.1 hw
        rcases (mem_cubicVertices_iff G w.1).1 w.2 with hlt | ⟨z', c', r', hz', hc', hr', hwEq⟩
        · exact absurd hlt hw'.2
        · have hadj := hw'.1
          rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj, hwEq,
            subcubic_gadget_adj_iff hn hvN hz' hc' hr'] at hadj
          rcases hadj with ⟨rfl, rfl⟩
          have hcalc : ((gadgetBase G v.1 c' + 0 - N) / 5) % 3 = c' := by unfold gadgetBase; omega
          simpa only [hwEq, hcalc] using hc'
      · intro _ _; exact Finset.mem_univ _
      · intro w₁ hw₁ w₂ hw₂ hfeq
        have h1 := Finset.mem_filter.1 hw₁; have h2 := Finset.mem_filter.1 hw₂
        rcases (mem_cubicVertices_iff G w₁.1).1 w₁.2 with hlt | ⟨z₁, c₁, r₁, hz₁, hc₁, hr₁, hw₁Eq⟩
        · exact absurd hlt h1.2
        rcases (mem_cubicVertices_iff G w₂.1).1 w₂.2 with hlt | ⟨z₂, c₂, r₂, hz₂, hc₂, hr₂, hw₂Eq⟩
        · exact absurd hlt h2.2
        have hadj₁ := h1.1; have hadj₂ := h2.1
        rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj, hw₁Eq,
          subcubic_gadget_adj_iff hn hvN hz₁ hc₁ hr₁] at hadj₁
        rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj, hw₂Eq,
          subcubic_gadget_adj_iff hn hvN hz₂ hc₂ hr₂] at hadj₂
        rcases hadj₁ with ⟨rfl, rfl⟩; rcases hadj₂ with ⟨rfl, rfl⟩
        have hval : ((w₁.1 - N) / 5) % 3 = ((w₂.1 - N) / 5) % 3 := congrArg Fin.val hfeq
        have hc1_eq : ((gadgetBase G v.1 c₁ + 0 - N) / 5) % 3 = c₁ := by unfold gadgetBase; omega
        have hc2_eq : ((gadgetBase G v.1 c₂ + 0 - N) / 5) % 3 = c₂ := by unfold gadgetBase; omega
        rw [hw₁Eq, hw₂Eq, hc1_eq, hc2_eq] at hval
        exact Subtype.ext (by rw [hw₁Eq, hw₂Eq, hval])
      · intro c' _
        have hgMem : gadgetBase G v.1 c'.1 ∈ (toCubicGraph G).vertices :=
          (mem_cubicVertices_iff G _).2 (Or.inr ⟨v.1, c'.1, 0, hvN, c'.2, by omega, by omega⟩)
        refine ⟨⟨gadgetBase G v.1 c'.1, hgMem⟩, Finset.mem_filter.2 ⟨?_, ?_⟩, ?_⟩
        · rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj]
          change (toCubicGraph G).toSimpleGraph.Adj v.1 (gadgetBase G v.1 c'.1 + 0)
          rw [subcubic_gadget_adj_iff hn hvN hvN c'.2 (by omega)]; exact ⟨rfl, rfl⟩
        · exact gadget_not_lt_N G v.1 c'.1 0
        · apply Fin.ext
          change ((gadgetBase G v.1 c'.1 - N) / 5) % 3 = c'.1
          have := c'.2
          unfold gadgetBase; omega
    let sPrev : Finset ℕ := if 0 < t then {v.1 - 1} else ∅
    let sNext : Finset ℕ := if t + 1 < L then {v.1 + 1} else ∅
    let sExt : Finset ℕ :=
      if t % 2 = 0 ∧ G.adjBool (G.distinctVertices.getD u 0)
          (G.distinctVertices.getD (t / 2) 0) = true then
        {(t / 2) * L + 2 * u}
      else ∅
    have hdisjPN : Disjoint sPrev sNext := by
      simp only [sPrev, sNext]
      split_ifs <;> simp
    have hne_ext : ∀ w, w / L = u →
        G.adjBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD (t / 2) 0) = true →
        w ≠ (t / 2) * L + 2 * u := by
      intro w hdw hadjB heq
      have hadj := (G.adjBool_eq_true_iff _ _).1 hadjB
      have h2u : 2 * u < L := by dsimp only [L, subcubicLen]; omega
      have hdivR : ((t / 2) * L + 2 * u) / L = t / 2 := mul_add_div_right h2u
      exact hadj.ne (by rw [← hdw, heq, hdivR])
    have hdisjPE : Disjoint (sPrev ∪ sNext) sExt := by
      rw [Finset.disjoint_left]
      intro w hwPN hwE
      simp only [sExt] at hwE
      split_ifs at hwE with hE
      · simp only [Finset.mem_singleton] at hwE
        have hdw : w / L = u := by
          simp only [Finset.mem_union, sPrev, sNext] at hwPN
          rcases hwPN with hP | hN
          · split_ifs at hP with ht0
            · simp only [Finset.mem_singleton] at hP
              rw [hP, show v.1 - 1 = u * L + (t - 1) by omega]
              exact mul_add_div_right (by omega)
            · exact absurd hP (Finset.notMem_empty _)
          · split_ifs at hN with ht1
            · simp only [Finset.mem_singleton] at hN
              rw [hN, show v.1 + 1 = u * L + (t + 1) by omega]
              exact mul_add_div_right ht1
            · exact absurd hN (Finset.notMem_empty _)
        exact hne_ext w hdw hE.2 hwE
      · exact Finset.notMem_empty _ hwE
    have hcardLo : sLo.card = subcubicDeg G v.1 := by
      have hcardU : ((sPrev ∪ sNext) ∪ sExt).card = subcubicDeg G v.1 := by
        rw [Finset.card_union_of_disjoint hdisjPE, Finset.card_union_of_disjoint hdisjPN]
        dsimp only [subcubicDeg, sPrev, sNext, sExt, u, t]
        have hL0 : L ≠ 0 := by omega
        rw [ite_eq_right_iff.2 fun h => absurd h hL0]
        split_ifs <;> simp
      rw [← hcardU]
      refine Finset.card_bij (fun w _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro w hw
        have hw' := Finset.mem_filter.1 hw
        have hadj := hw'.1
        rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj,
          subcubic_adj_iff hn hvN hw'.2] at hadj
        have hL_sub : subcubicLen G = L := rfl
        have hu_sub : v.1 / L = u := rfl
        have ht_sub : v.1 % L = t := rfl
        rw [hL_sub, hu_sub, ht_sub] at hadj
        simp only [Finset.mem_union, sPrev, sNext, sExt]
        rcases hadj with ⟨hdiv, hm | hm⟩ | ⟨hne, hma, hmb, hadjG⟩
        · have ht1 : t + 1 < L := by have := Nat.mod_lt w.1 hL; omega
          have hwEq : w.1 = v.1 + 1 := by
            have hdm := Nat.div_add_mod w.1 L
            rw [← hdiv] at hdm
            linarith [Nat.mul_comm u L]
          exact Or.inl (Or.inr (by simp [ht1, hwEq]))
        · have ht0 : 0 < t := by omega
          have hwEq : w.1 = v.1 - 1 := by
            have hdm := Nat.div_add_mod w.1 L
            rw [← hdiv] at hdm
            have := Nat.mul_comm u L
            omega
          exact Or.inl (Or.inl (by simp [ht0, hwEq]))
        · have heven : t % 2 = 0 := by omega
          have hdivW : w.1 / L = t / 2 := by omega
          have hadjB : G.adjBool (G.distinctVertices.getD u 0)
              (G.distinctVertices.getD (t / 2) 0) = true := by
            rw [Graph.adjBool_eq_true_iff, ← hdivW]; exact hadjG
          have hwEq : w.1 = (t / 2) * L + 2 * u := by
            have hdm := Nat.div_add_mod w.1 L
            rw [hdivW, hmb] at hdm
            linarith [Nat.mul_comm (t / 2) L]
          exact Or.inr (by simp only [heven, hadjB, and_self, ↓reduceIte, hwEq,
            Finset.mem_singleton])
      · intro x hx
        simp only [Finset.mem_union, sPrev, sNext, sExt] at hx
        rcases hx with (hx | hx) | hx
        · split_ifs at hx with ht0
          · simp only [Finset.mem_singleton] at hx; subst hx
            have hxN : v.1 - 1 < N := by omega
            refine ⟨⟨v.1 - 1, (mem_cubicVertices_iff G _).2 (Or.inl hxN)⟩,
              Finset.mem_filter.2 ⟨?_, hxN⟩, rfl⟩
            rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj, subcubic_adj_iff hn hvN hxN]
            have hdecomp : v.1 - 1 = u * L + (t - 1) := by omega
            exact Or.inl ⟨(hdecomp ▸ mul_add_div_right (by omega)).symm,
              Or.inr (by rw [hdecomp, mul_add_mod_right (by omega)]; change t - 1 + 1 = t; omega)⟩
          · exact absurd hx (Finset.notMem_empty _)
        · split_ifs at hx with ht1
          · simp only [Finset.mem_singleton] at hx; subst hx
            have hxN : v.1 + 1 < N := by dsimp only [N, subcubicN]; nlinarith
            refine ⟨⟨v.1 + 1, (mem_cubicVertices_iff G _).2 (Or.inl hxN)⟩,
              Finset.mem_filter.2 ⟨?_, hxN⟩, rfl⟩
            rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj, subcubic_adj_iff hn hvN hxN]
            have hdecomp : v.1 + 1 = u * L + (t + 1) := by omega
            exact Or.inl ⟨(hdecomp ▸ mul_add_div_right ht1).symm,
              Or.inl (by rw [hdecomp, mul_add_mod_right ht1])⟩
          · exact absurd hx (Finset.notMem_empty _)
        · split_ifs at hx with hE
          · simp only [Finset.mem_singleton] at hx; subst hx
            have ht2_lt : t / 2 < n := by dsimp only [L, subcubicLen] at ht; omega
            have h2u_lt : 2 * u < L := by dsimp only [L, subcubicLen]; omega
            have hxN : (t / 2) * L + 2 * u < N := by dsimp only [N, subcubicN]; nlinarith
            refine ⟨⟨(t / 2) * L + 2 * u, (mem_cubicVertices_iff G _).2 (Or.inl hxN)⟩,
              Finset.mem_filter.2 ⟨?_, hxN⟩, rfl⟩
            rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj, subcubic_adj_iff hn hvN hxN]
            have hdiv' := mul_add_div_right (u := t / 2) h2u_lt
            have hmod' := mul_add_mod_right (u := t / 2) h2u_lt
            have hadjG := (G.adjBool_eq_true_iff _ _).1 hE.2
            have hne : u ≠ t / 2 := fun h => hadjG.ne (by rw [h])
            exact Or.inr ⟨by rw [hdiv']; exact hne, by rw [hdiv']; change t = 2 * (t / 2); omega,
              hmod', by rw [hdiv']; exact hadjG⟩
          · exact absurd hx (Finset.notMem_empty _)
    omega
  · exact gadget_vertex_degree_three hn hz hc hr v hvEq

end Papers.arxiv_2211_17199
