module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Computing Optimal Linear Diagrams", arXiv:2206.08631, https://arxiv.org/abs/2206.08631.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian
public import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT
public import CslibFrontier.Computability.Complexity.Reduction
public import Mathlib.Combinatorics.SimpleGraph.Finite
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
# Cubic Hamiltonian Path Problem and 3-Regular Gadget Construction

This module defines `CubicHamPath` (Hamiltonian path on 3-regular simple graphs with unspecified
endpoints, cited in `arXiv:2206.08631`, Section 3), proves `CubicHamPath ∈ NP`, and constructs
the polynomial-time reduction `toCubicGraph : CNF ℕ → Cslib.Complexity.Graph` from
`Cslib.Complexity.PositiveOneInExactThreeSAT` to `CubicHamPath`.

## Main definitions

- `CubicHamPath`: 3-regular simple graphs admitting a Hamiltonian path on their declared vertices.
- `k4Graph`, `cubicNoGraph`: 4-vertex 3-regular yes-instance and 16-vertex 3-regular no-instance.
- `vS`, `vCapS`, `vT`, `vCapT`, `vJO`, `vJI`, `vCL`, `vXOR`: injective vertex labels of the
  3-regular gadget graph.
- `toCubicGraph`: polynomial-time map turning any `CNF ℕ` formula into a 3-regular simple graph.

## Main results

- `mem_CubicHamPath_iff`: list-chain characterization of `CubicHamPath`.
- `CubicHamPath.mem_NP`: `CubicHamPath ∈ NP encGraph`.
- `computableInPolyTime_toCubicGraph`: `toCubicGraph` is computable in polynomial time.
- `k4Graph_mem_CubicHamPath`, `cubicNoGraph_notMem_CubicHamPath`: soundness of the boundary
  instances.
-/

public section

namespace Papers.arxiv_2206_08631

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### The `CubicHamPath` language and `NP` membership -/

/-- Undirected simple 3-regular graphs on their declared vertices admitting a Hamiltonian path
between some pair of vertices (`arXiv:2206.08631`, Section 3). -/
@[expose] def CubicHamPath : Set Graph :=
  {G | G.induced.IsRegularOfDegree 3 ∧
    ∃ (u v : {x // x ∈ G.vertices}) (p : G.induced.Walk u v), p.IsHamiltonian}

/-- Executable check that every distinct declared vertex of `G` has degree 3 in `G.induced`. -/
@[expose] def isCubicGraphBool (G : Graph) : Bool :=
  G.distinctVertices.all fun u ↦ decide (G.distinctVertices.countP (fun v ↦ G.adjBool u v) = 3)

/-- The degree of a declared vertex `u` in `G.induced` equals the count of adjacent vertices in
`G.distinctVertices`. -/
theorem induced_degree_eq_countP (G : Graph) (u : {x // x ∈ G.vertices}) :
    G.induced.degree u = G.distinctVertices.countP (fun v ↦ G.adjBool u.1 v) := by
  classical
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
  have h1 : (Finset.univ.filter fun w : {x // x ∈ G.vertices} ↦ G.induced.Adj u w).card =
      (G.distinctVertices.filter fun v ↦ G.adjBool u.1 v).length := by
    rw [← List.toFinset_card_of_nodup (G.nodup_distinctVertices.filter _)]
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Graph.induced_adj] at hw
      simp only [List.mem_toFinset, List.mem_filter, Graph.mem_distinctVertices,
        Graph.adjBool_eq_true_iff]
      exact ⟨w.2, hw⟩
    · intro w₁ _ w₂ _ heq; exact Subtype.ext heq
    · intro v hv
      simp only [List.mem_toFinset, List.mem_filter, Graph.mem_distinctVertices,
        Graph.adjBool_eq_true_iff] at hv
      exact ⟨⟨v, hv.1⟩, by simp [hv.2], rfl⟩
  rw [List.countP_eq_length_filter]
  convert h1 using 2
  ext w
  simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_filter, Finset.mem_univ,
    true_and]

/-- `isCubicGraphBool G = true` if and only if `G.induced.IsRegularOfDegree 3`. -/
theorem isCubicGraphBool_eq_true_iff (G : Graph) :
    isCubicGraphBool G = true ↔ G.induced.IsRegularOfDegree 3 := by
  simp only [isCubicGraphBool, List.all_eq_true, decide_eq_true_eq, SimpleGraph.IsRegularOfDegree]
  constructor
  · intro h u
    rw [induced_degree_eq_countP]
    exact h u.1 (Graph.mem_distinctVertices.2 u.2)
  · intro h u hu
    rw [← induced_degree_eq_countP G ⟨u, Graph.mem_distinctVertices.1 hu⟩]
    exact h ⟨u, Graph.mem_distinctVertices.1 hu⟩

/-- List-chain characterization of `CubicHamPath`: `G ∈ CubicHamPath` iff `G.induced` is 3-regular
and there is a nonempty duplicate-free list `p` of all declared vertices whose consecutive entries
are adjacent in `G.toSimpleGraph`. -/
theorem mem_CubicHamPath_iff {G : Graph} :
    G ∈ CubicHamPath ↔
      G.induced.IsRegularOfDegree 3 ∧
      ∃ p : List ℕ, p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ G.vertices) ∧ p ≠ [] ∧
        p.IsChain G.toSimpleGraph.Adj := by
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨u, v, p, hp⟩
    have hmem : (⟨G, u.1, v.1⟩ : PathInstance) ∈ HamPath := ⟨u.2, v.2, p, hp⟩
    obtain ⟨q, hqnd, hqcov, hqhead, -, hqch⟩ := mem_HamPath_iff.1 hmem
    exact ⟨q, hqnd, hqcov, by rintro rfl; simp at hqhead, hqch⟩
  · rintro ⟨p, hpnd, hpcov, hpne, hpch⟩
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hpne
    have hlast : (a :: l).getLast? = some ((a :: l).getLast (List.cons_ne_nil _ _)) :=
      List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)
    have hmem : (⟨G, a, (a :: l).getLast (List.cons_ne_nil _ _)⟩ : PathInstance) ∈ HamPath :=
      mem_HamPath_iff.2 ⟨a :: l, hpnd, hpcov, rfl, hlast, hpch⟩
    obtain ⟨hs, ht, w, hw⟩ := hmem
    exact ⟨⟨a, hs⟩, ⟨(a :: l).getLast (List.cons_ne_nil _ _), ht⟩, w, hw⟩

/-- Polynomial-time computability of `isCubicGraphBool`. -/
@[fun_prop]
theorem computableInPolyTime_isCubicGraphBool :
    ComputableInPolyTime isCubicGraphBool encGraph encBool := by
  unfold isCubicGraphBool
  refine allWithInput Graph.computableInPolyTime_distinctVertices ?_
  have hcnt : ComputableInPolyTime
      (fun p : Graph × ℕ ↦ p.1.distinctVertices.countP (fun v ↦ p.1.adjBool p.2 v))
      (encPair encGraph encNat) encUnary := by
    refine countPWithInput (encA := encNat) (by fun_prop) ?_
    have hG : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1)
        (encPair (encPair encGraph encNat) encNat) encGraph := by fun_prop
    have hu : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.2)
        (encPair (encPair encGraph encNat) encNat) encNat := by fun_prop
    have hv : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.2)
        (encPair (encPair encGraph encNat) encNat) encNat := by fun_prop
    exact Graph.computableInPolyTime_adjBool_comp hG hu hv
  exact beq hcnt (const 3)

namespace CubicHamPath

/-- Verifier for `CubicHamPath`: check 3-regularity and verify a decoded ordering of all declared
vertices is a nonempty chain of adjacent vertices. -/
@[expose] def verifier : Graph × List Bool → Bool :=
  Graph.verifyOrdering (fun G ↦ G.vertices) fun G p ↦
    isCubicGraphBool G && decide (p ≠ []) && Graph.chainBool G.adjBool p

/-- `CubicHamPath.verifier` verifies `CubicHamPath` with quadratic certificate length. -/
theorem isVerifier : IsVerifier encGraph (Polynomial.X ^ 2) verifier CubicHamPath := by
  have hset : CubicHamPath =
      {G | ∃ p : List ℕ, p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ G.vertices) ∧
        (G.induced.IsRegularOfDegree 3 ∧ p ≠ [] ∧ p.IsChain G.toSimpleGraph.Adj)} := by
    ext G
    rw [mem_CubicHamPath_iff]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hreg, p, h1, h2, h3, h4⟩; exact ⟨p, h1, h2, hreg, h3, h4⟩
    · rintro ⟨p, h1, h2, hreg, h3, h4⟩; exact ⟨hreg, p, h1, h2, h3, h4⟩
  rw [hset]
  refine Graph.isVerifier_verifyOrdering
    (V := fun G : Graph ↦ G.vertices)
    (P := fun G p ↦ G.induced.IsRegularOfDegree 3 ∧ p ≠ [] ∧ p.IsChain G.toSimpleGraph.Adj)
    Graph.length_vertices_le_encGraph fun G p ↦ ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, isCubicGraphBool_eq_true_iff,
    Graph.chainBool_eq_true_iff (Graph.adjBool_eq_true_iff G), and_assoc]

/-- `CubicHamPath.verifier` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_verifier :
    ComputableInPolyTime verifier (encPair encGraph encBits) encBool := by
  have hproj : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × ℕ ↦ ((q.1.1.1, q.1.2), q.2))
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat)
      (encPair (encPair encGraph encNat) encNat) := by
    fun_prop
  refine Graph.computableInPolyTime_verifyOrdering (by fun_prop)
    (bool_and' (bool_and' (computableInPolyTime_isCubicGraphBool.comp (fst _ _)) ?_)
      (Graph.computableInPolyTime_chainBool
        (Graph.computableInPolyTime_adjBool.comp hproj) (snd _ _)))
  simpa only [Function.comp_def, _root_.decide_not] using
    bool_not.comp ((snd _ _).decide_eq' (const []))

/-- `CubicHamPath` belongs to `NP`. -/
theorem mem_NP : CubicHamPath ∈ NP encGraph :=
  ⟨Polynomial.X ^ 2, verifier, computableInPolyTime_verifier, isVerifier⟩

end CubicHamPath

/-! ### Boundary 3-regular instances (`K₄` yes-instance and 16-vertex no-instance) -/

/-- Complete graph `K₄` on `{0, 1, 2, 3}`: a 3-regular yes-instance of `CubicHamPath`. -/
@[expose] def k4Graph : Graph :=
  ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]⟩

/-- Helper to build a 5-vertex forced-endpoint cap rooted at `a` with extra vertices `b..e`. -/
@[expose] def cap5Edges (a b c d e : ℕ) : List (ℕ × ℕ) :=
  [(a, b), (a, c), (b, d), (b, e), (c, d), (c, e), (d, e)]

/-- A 16-vertex 3-regular graph with no Hamiltonian path: central vertex `0` joined by bridges to
three disjoint 5-vertex caps `{1..5}`, `{6..10}`, `{11..15}`. -/
@[expose] def cubicNoGraph : Graph :=
  ⟨List.range 16,
    [(0, 1), (0, 6), (0, 11)] ++
      cap5Edges 1 2 3 4 5 ++ cap5Edges 6 7 8 9 10 ++ cap5Edges 11 12 13 14 15⟩

/-- `k4Graph` belongs to `CubicHamPath`. -/
theorem k4Graph_mem_CubicHamPath : k4Graph ∈ CubicHamPath := by
  rw [mem_CubicHamPath_iff]
  refine ⟨(isCubicGraphBool_eq_true_iff k4Graph).1 (by decide), [0, 1, 2, 3], by decide, ?_,
    by decide, ?_⟩
  · intro v; simp [k4Graph]
  · simp [Graph.toSimpleGraph_adj, k4Graph]

/-- `cubicNoGraph` is 3-regular. -/
theorem cubicNoGraph_isRegular : cubicNoGraph.induced.IsRegularOfDegree 3 :=
  (isCubicGraphBool_eq_true_iff cubicNoGraph).1 (by decide)

/-- General bridge-forcing lemma on a list Hamiltonian path: if `S` is a set of vertices with at
least 2 elements, `p` is a duplicate-free list covering `S` and at least one vertex outside `S`,
and at most one vertex `anchor ∈ S` has any edge in `p` to a vertex outside `S`, then `p` must
start or end inside `S`. -/
theorem endpoint_in_of_single_exit {p : List ℕ} {R : ℕ → ℕ → Prop} (hnd : p.Nodup)
    (hch : p.IsChain R) (hsym : ∀ u v, R u v → R v u) {S : ℕ → Prop}
    {anchor : ℕ}
    (hexit : ∀ u v, R u v → S u → ¬S v → u = anchor)
    (hS2 : ∃ x y, x ∈ p ∧ y ∈ p ∧ x ≠ y ∧ S x ∧ S y)
    (hout : ∃ z, z ∈ p ∧ ¬S z) :
    (∃ a, p.head? = some a ∧ S a) ∨ (∃ b, p.getLast? = some b ∧ S b) := by
  classical
  by_contra hnone
  push Not at hnone
  obtain ⟨hhead, hlast⟩ := hnone
  -- Every time `p` enters or leaves `S`, the boundary vertex in `S` must be `anchor`.
  -- Let `i_min` and `i_max` be the smallest and largest positions in `p` lying in `S`.
  obtain ⟨x, y, hx, hy, hxy, hSx, hSy⟩ := hS2
  have hpne : p ≠ [] := by rintro rfl; simp at hx
  have h0_out : ¬S (p[0]'(List.length_pos_iff.2 hpne)) := by
    intro hS0
    exact hhead _ (by rw [List.head?_eq_some_head hpne, List.head_eq_getElem]) hS0
  have hlast_out : ¬S (p[p.length - 1]'(by have := List.length_pos_iff.2 hpne; omega)) := by
    intro hSL
    exact hlast _ (by
      rw [List.getLast?_eq_some_getLast hpne, List.getLast_eq_getElem]) hSL
  -- Find the first index `i` with `S p[i]` and the last index `j` with `S p[j]`.
  let Sidx : Finset (Fin p.length) := Finset.univ.filter fun k ↦ S p[k.val]
  have hSidx_card : 2 ≤ Sidx.card := by
    obtain ⟨ix, hix, hx_eq⟩ := List.getElem_of_mem hx
    obtain ⟨iy, hiy, hy_eq⟩ := List.getElem_of_mem hy
    have hne_fin : (⟨ix, hix⟩ : Fin p.length) ≠ ⟨iy, hiy⟩ := fun h ↦ by
      have : ix = iy := congrArg Fin.val h
      subst this; exact hxy (hx_eq.symm.trans hy_eq)
    have hsub : ({⟨ix, hix⟩, ⟨iy, hiy⟩} : Finset (Fin p.length)) ⊆ Sidx := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [Sidx, hx_eq, hy_eq, hSx, hSy]
    have := Finset.card_le_card hsub
    simpa [hne_fin] using this
  have hSidx_ne : Sidx.Nonempty := Finset.card_pos.1 (by omega)
  let imin := Sidx.min' hSidx_ne
  let imax := Sidx.max' hSidx_ne
  have himin_mem : S p[imin.val] := (Finset.mem_filter.1 (Finset.min'_mem Sidx hSidx_ne)).2
  have himax_mem : S p[imax.val] := (Finset.mem_filter.1 (Finset.max'_mem Sidx hSidx_ne)).2
  have himin_ne_imax : imin ≠ imax := by
    intro heq
    have hle1 : Sidx.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb ↦ by
      have h1 : imin ≤ a := Finset.min'_le Sidx a ha
      have h2 : a ≤ imax := Finset.le_max' Sidx a ha
      have h3 : imin ≤ b := Finset.min'_le Sidx b hb
      have h4 : b ≤ imax := Finset.le_max' Sidx b hb
      rw [heq] at h1 h3
      exact (le_antisymm h2 h1).trans (le_antisymm h4 h3).symm
    omega
  have himin_pos : 0 < imin.val := by
    by_contra h0
    have heq0 : imin.val = 0 := by omega
    have : p[imin.val] = p[0]'(List.length_pos_iff.2 hpne) := by simp [heq0]
    exact h0_out (this ▸ himin_mem)
  have himax_lt : imax.val + 1 < p.length := by
    by_contra hge
    have heql : imax.val = p.length - 1 := by omega
    have : p[imax.val] = p[p.length - 1]'(by have := List.length_pos_iff.2 hpne; omega) := by
      simp [heql]
    exact hlast_out (this ▸ himax_mem)
  -- `p[imin - 1] ∉ S` and `p[imin] ∈ S`, so `p[imin] = anchor`.
  have hprev_out : ¬S (p[imin.val - 1]'(by omega)) := by
    intro hSprev
    have hmem_prev : (⟨imin.val - 1, by omega⟩ : Fin p.length) ∈ Sidx := by simp [Sidx, hSprev]
    have hle := Finset.min'_le Sidx ⟨imin.val - 1, by omega⟩ hmem_prev
    have := Fin.le_def.1 hle
    dsimp at this; omega
  have hR_in : R (p[imin.val - 1]'(by omega)) p[imin.val] := by
    have := List.isChain_iff_getElem.1 hch (imin.val - 1) (by omega)
    have hidx : imin.val - 1 + 1 = imin.val := by omega
    simpa [hidx] using this
  have himin_eq : p[imin.val] = anchor := hexit _ _ (hsym _ _ hR_in) himin_mem hprev_out
  -- `p[imax] ∈ S` and `p[imax + 1] ∉ S`, so `p[imax] = anchor`.
  have hnext_out : ¬S (p[imax.val + 1]'himax_lt) := by
    intro hSnext
    have hmem_next : (⟨imax.val + 1, himax_lt⟩ : Fin p.length) ∈ Sidx := by simp [Sidx, hSnext]
    have hle := Finset.le_max' Sidx ⟨imax.val + 1, himax_lt⟩ hmem_next
    have := Fin.le_def.1 hle
    dsimp at this; omega
  have hR_out : R p[imax.val] (p[imax.val + 1]'himax_lt) :=
    List.isChain_iff_getElem.1 hch imax.val himax_lt
  have himax_eq : p[imax.val] = anchor := hexit _ _ hR_out himax_mem hnext_out
  have hget_eq : p[imin.val]'imin.isLt = p[imax.val]'imax.isLt := himin_eq.trans himax_eq.symm
  have hval_eq : imin.val = imax.val := (List.Nodup.getElem_inj_iff hnd).1 hget_eq
  exact himin_ne_imax (Fin.ext hval_eq)

/-- `cubicNoGraph` has no Hamiltonian path (pigeonhole principle on its three bridge-separated
5-vertex caps). -/
theorem cubicNoGraph_notMem_CubicHamPath : cubicNoGraph ∉ CubicHamPath := by
  rw [mem_CubicHamPath_iff]
  rintro ⟨_, p, hnd, hcov, _, hch⟩
  have hmem_lt : ∀ v < 16, v ∈ p := fun v hv ↦ (hcov v).2 (by simp [cubicNoGraph, hv])
  have hcap : ∀ (a : ℕ), (a = 1 ∨ a = 6 ∨ a = 11) →
      (∃ x, p.head? = some x ∧ a ≤ x ∧ x < a + 5) ∨
      (∃ y, p.getLast? = some y ∧ a ≤ y ∧ y < a + 5) := by
    intro a ha
    refine endpoint_in_of_single_exit hnd hch (fun _ _ h ↦ h.symm)
      (S := fun u ↦ a ≤ u ∧ u < a + 5) (anchor := a) ?_ ?_ ?_
    · intro u v hadj hu hv
      have hmemE : (u, v) ∈ cubicNoGraph.edges ∨ (v, u) ∈ cubicNoGraph.edges :=
        (Graph.toSimpleGraph_adj.1 hadj).2
      simp only [cubicNoGraph, cap5Edges, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, Prod.mk.injEq] at hmemE
      rcases ha with rfl | rfl | rfl <;> omega
    · exact ⟨a, a + 1, hmem_lt a (by omega), hmem_lt (a + 1) (by omega), by omega,
        by omega, by omega⟩
    · exact ⟨0, hmem_lt 0 (by omega), by omega⟩
  have h1 := hcap 1 (Or.inl rfl)
  have h6 := hcap 6 (Or.inr (Or.inl rfl))
  have h11 := hcap 11 (Or.inr (Or.inr rfl))
  rcases h1 with ⟨x1, hx1, hb1⟩ | ⟨y1, hy1, hb1⟩ <;>
  rcases h6 with ⟨x6, hx6, hb6⟩ | ⟨y6, hy6, hb6⟩ <;>
  rcases h11 with ⟨x11, hx11, hb11⟩ | ⟨y11, hy11, hb11⟩ <;>
  simp_all <;> omega

/-! ### Vertex encoding and flat gadget graph construction from `PositiveOneInExactThreeSAT` -/

/-- Endpoint `S` of the variable-clause chain. -/
@[expose] def vS : ℕ := 0

/-- Four cap vertices attached to `S` (`r ∈ {0, 1, 2, 3}`). -/
@[expose] def vCapS (r : ℕ) : ℕ := 1 + r

/-- Endpoint `T` of the variable-clause chain. -/
@[expose] def vT : ℕ := 5

/-- Four cap vertices attached to `T` (`r ∈ {0, 1, 2, 3}`). -/
@[expose] def vCapT (r : ℕ) : ℕ := 6 + r

/-- Left junction `JO p` of pearl `p`. -/
@[expose] def vJO (p : ℕ) : ℕ := 10 + 4 * p

/-- Right junction `JI p` of pearl `p`. -/
@[expose] def vJI (p : ℕ) : ℕ := 10 + 4 * p + 1

/-- Vertex `r ∈ {0, …, 5}` of the 6-vertex `2-in-3` gadget for clause `ci`. -/
@[expose] def vCL (ci r : ℕ) : ℕ := 10 + 4 * (6 * ci + r) + 2

/-- Vertex `loc ∈ {0, …, 17}` of the 18-vertex 3-regular XOR gadget `xorId`. -/
@[expose] def vXOR (xorId loc : ℕ) : ℕ := 10 + 4 * (18 * xorId + loc) + 3

/-- Clause-XOR identifier for clause `ci`, slot `si ∈ {0, 1, 2}` (even). -/
@[expose] def clauseXorId (ci si : ℕ) : ℕ := 2 * (3 * ci + si)

/-- Consistency-XOR identifier between pearl `p` and pearl `p + 1` (odd). -/
@[expose] def consXorId (p : ℕ) : ℕ := 2 * p + 1

/-- Internal edges of a 4-vertex `K₄ - e` chain between external endpoints `u` and `v`, using
vertices `a, b, c, d`. -/
@[expose] def k4eChainEdges (u a b c d v : ℕ) : List (ℕ × ℕ) :=
  [(u, a), (b, v), (a, c), (a, d), (b, c), (b, d), (c, d)]

/-- Vertices of the 18-vertex 3-regular XOR gadget `xorId`. -/
@[expose] def xorVertices (xorId : ℕ) : List ℕ :=
  (List.range 18).map (vXOR xorId)

/-- Internal edges of the 18-vertex 3-regular XOR gadget `xorId`:
- `0 = i0`, `1 = o0`, `2 = i1`, `3 = o1`, `4 = i2`, `5 = o2`
- `6..9` = `K₄ - e` chain between `i0` and `o0`
- `10..13` = `K₄ - e` chain between `i1` and `o1`
- `14..17` = `K₄ - e` chain between `i2` and `o2`
- Cross edges `(o0, i1)`, `(o1, i2)`, `(o2, i1)`, `(o1, i0)`. -/
@[expose] def xorEdges (xorId : ℕ) : List (ℕ × ℕ) :=
  k4eChainEdges (vXOR xorId 0) (vXOR xorId 6) (vXOR xorId 7) (vXOR xorId 8) (vXOR xorId 9)
    (vXOR xorId 1) ++
  k4eChainEdges (vXOR xorId 2) (vXOR xorId 10) (vXOR xorId 11) (vXOR xorId 12) (vXOR xorId 13)
    (vXOR xorId 3) ++
  k4eChainEdges (vXOR xorId 4) (vXOR xorId 14) (vXOR xorId 15) (vXOR xorId 16) (vXOR xorId 17)
    (vXOR xorId 5) ++
  [(vXOR xorId 1, vXOR xorId 2), (vXOR xorId 3, vXOR xorId 4),
   (vXOR xorId 5, vXOR xorId 2), (vXOR xorId 3, vXOR xorId 0)]

/-- Plain internal edges of the 6-vertex `2-in-3` clause gadget for clause `ci`. -/
@[expose] def clausePlainEdges (ci : ℕ) : List (ℕ × ℕ) :=
  [(vCL ci 0, vCL ci 1), (vCL ci 1, vCL ci 2), (vCL ci 1, vCL ci 3),
   (vCL ci 2, vCL ci 5), (vCL ci 3, vCL ci 5)]

/-- Clause port vertex (`0`, `2`, or `3`) attached to slot `si ∈ {0, 1, 2}` of clause `ci`. -/
@[expose] def clausePortVert (ci si : ℕ) : ℕ :=
  if si = 0 then vCL ci 0 else if si = 1 then vCL ci 2 else vCL ci 3

/-- All literal occurrences `(ci, si)` of variable `v` in formula `φ` (where clauses have width 3).
-/
@[expose] def varOccs (φ : CNF ℕ) (v : ℕ) : List (ℕ × ℕ) :=
  ((List.range φ.length).flatMap fun ci ↦ [0, 1, 2].map fun si ↦ (ci, si)).filter fun p ↦
    decide (((φ.getD p.1 []).getD p.2 (0, true)).1 = v)

/-- Pearl descriptor `(ci, si, hasPrev, hasNext)`:
- `(ci, si)` is the clause and slot index of this occurrence;
- `hasPrev = true` iff this is not the first occurrence of its variable;
- `hasNext = true` iff this is not the last occurrence of its variable. -/
abbrev PearlDesc : Type := (ℕ × ℕ) × (Bool × Bool)

/-- Flat list of all pearls across `φ.distinctVars`, in variable-grouped order. -/
@[expose] def pearlList (φ : CNF ℕ) : List PearlDesc :=
  φ.distinctVars.flatMap fun v ↦
    let occs := varOccs φ v
    occs.zipIdx.map fun q ↦ (q.1, (decide (0 < q.2), decide (q.2 + 1 < occs.length)))

/-- Vertices of the 3-regular gadget graph built from a nonempty well-formed
`PositiveOneInExactThreeSAT` formula `φ`. -/
@[expose] def validCubicVertices (φ : CNF ℕ) : List ℕ :=
  let ps := pearlList φ
  List.range 10 ++
    (List.range ps.length).flatMap (fun p ↦ [vJO p, vJI p]) ++
    (List.range φ.length).flatMap (fun ci ↦ (List.range 6).map (vCL ci)) ++
    (List.range φ.length).flatMap (fun ci ↦ [0, 1, 2].flatMap fun si ↦
      xorVertices (clauseXorId ci si)) ++
    ps.zipIdx.flatMap fun q ↦ if q.1.2.2 then xorVertices (consXorId q.2) else []

/-- Edges emitted for a single clause `ci` (its 6-vertex gadget, 3 clause-XOR gadgets, and side-2
attachments). -/
@[expose] def clauseBlockEdges (ci : ℕ) : List (ℕ × ℕ) :=
  clausePlainEdges ci ++
    ([0, 1, 2].flatMap fun si ↦
      let xid := clauseXorId ci si
      xorEdges xid ++ [(clausePortVert ci si, vXOR xid 4), (vXOR xid 1, vCL ci 4)])

/-- Bridge edge entering pearl `p` (`vS` when `p = 0`, else `vJI (p - 1)`). -/
@[expose] def pearlPrevBridge (qp : PearlDesc × ℕ) : ℕ × ℕ :=
  (if qp.2 = 0 then vS else vJI (qp.2 - 1), vJO qp.2)

/-- TRUE-rail edges of an indexed pearl `(q, p)`. -/
@[expose] def pearlTrueEdges (qp : PearlDesc × ℕ) : List (ℕ × ℕ) :=
  let cxid := clauseXorId qp.1.1.1 qp.1.1.2
  if qp.1.2.1 then
    let vxprev := consXorId (qp.2 - 1)
    [(vJO qp.2, vXOR vxprev 0), (vXOR vxprev 5, vXOR cxid 0), (vXOR cxid 5, vJI qp.2)]
  else
    [(vJO qp.2, vXOR cxid 0), (vXOR cxid 5, vJI qp.2)]

/-- FALSE-rail edges (plus consistency XOR internals when `hasNext`) of an indexed pearl. -/
@[expose] def pearlFalseEdges (qp : PearlDesc × ℕ) : List (ℕ × ℕ) :=
  if qp.1.2.2 then
    let vxcur := consXorId qp.2
    xorEdges vxcur ++ [(vJO qp.2, vXOR vxcur 4), (vXOR vxcur 1, vJI qp.2)]
  else
    [(vJO qp.2, vJI qp.2)]

/-- Edges emitted for a single indexed pearl `(q, p)` (bridge in, TRUE rail, FALSE rail, and
consistency XOR internals when `hasNext = true`). -/
@[expose] def pearlBlockEdges (qp : PearlDesc × ℕ) : List (ℕ × ℕ) :=
  pearlPrevBridge qp :: (pearlTrueEdges qp ++ pearlFalseEdges qp)

/-- Edges of the 3-regular gadget graph built from a nonempty well-formed
`PositiveOneInExactThreeSAT` formula `φ`. -/
@[expose] def validCubicEdges (φ : CNF ℕ) : List (ℕ × ℕ) :=
  let ps := pearlList φ
  let M := φ.length
  cap5Edges vS (vCapS 0) (vCapS 1) (vCapS 2) (vCapS 3) ++
  cap5Edges vT (vCapT 0) (vCapT 1) (vCapT 2) (vCapT 3) ++
  (List.range M).flatMap clauseBlockEdges ++
  ps.zipIdx.flatMap pearlBlockEdges ++
  [(vJI (ps.length - 1), vCL 0 0)] ++
  (List.range (M - 1)).map (fun ci ↦ (vCL ci 5, vCL (ci + 1) 0)) ++
  [(vCL (M - 1) 5, vT)]

/-- Syntax predicate for `PositiveOneInExactThreeSAT`. -/
@[expose] def posExactThreeCheck (φ : CNF ℕ) : Bool :=
  OneSAT.positiveCheck φ && φ.all OneSAT.exactClauseCheck

theorem posExactThreeCheck_eq_true_iff (φ : CNF ℕ) :
    posExactThreeCheck φ = true ↔
      (∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup) ∧
      OneSAT.positiveCheck φ = true := by
  simp only [posExactThreeCheck, Bool.and_eq_true, List.all_eq_true, OneSAT.exactClauseCheck_iff,
    and_comm]

/-- Total polynomial-time reduction `toCubicGraph : CNF ℕ → Graph` from
`PositiveOneInExactThreeSAT` to `CubicHamPath`. -/
@[expose] def toCubicGraph (φ : CNF ℕ) : Graph :=
  if posExactThreeCheck φ then
    if φ.isEmpty then k4Graph
    else ⟨validCubicVertices φ, validCubicEdges φ⟩
  else cubicNoGraph

/-! ### Polynomial-time computability of `toCubicGraph` -/

private theorem computableInPolyTime_posExactThreeCheck :
    ComputableInPolyTime posExactThreeCheck encCNF encBool := by
  unfold posExactThreeCheck OneSAT.positiveCheck
  have h1 : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.all fun c ↦ c.all Prod.snd) encCNF encBool := by
    refine allWithInput (encA := encClause encNat) id' ?_
    refine allWithInput (encA := encPair encNat encBool) (snd _ _) ?_
    exact (snd encNat encBool).comp (snd _ _)
  have h2 : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.all OneSAT.exactClauseCheck)
      encCNF encBool := by
    refine allWithInput (encA := encClause encNat) id' ?_
    exact OneSAT.computableInPolyTime_exactClauseCheck.comp (snd _ _)
  exact bool_and' h1 h2

private theorem computableInPolyTime_varOccs :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ varOccs p.1 p.2)
      (encPair encCNF encNat) (encList (encPair encUnary encUnary)) := by
  unfold varOccs
  have hall : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦
        (List.range p.1.length).flatMap fun ci ↦ [0, 1, 2].map fun si ↦ (ci, si))
      (encPair encCNF encNat) (encList (encPair encUnary encUnary)) := by
    refine flatMapWithInput (encA := encUnary) (encB := encPair encUnary encUnary)
      (range.comp ((length_list (encClause encNat)).comp (fst _ _))) ?_
    exact mapConst [0, 1, 2] fun si _ ↦ (snd _ _).prod (const si)
  refine filterWithInput hall ?_
  have hcl : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × (ℕ × ℕ) ↦ q.1.1.getD q.2.1 [])
      (encPair (encPair encCNF encNat) (encPair encUnary encUnary)) (encClause encNat) :=
    listGetDWithInput (by fun_prop) (by fun_prop) []
  have hlit : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × (ℕ × ℕ) ↦ (q.1.1.getD q.2.1 []).getD q.2.2 (0, true))
      (encPair (encPair encCNF encNat) (encPair encUnary encUnary)) (encPair encNat encBool) :=
    listGetDWithInput hcl (by fun_prop) (0, true)
  exact ((fst encNat encBool).comp hlit).decide_eq' (by fun_prop)

/-- Encoding of `PearlDesc` with unary clause/slot indices and booleans. -/
private abbrev encPearlDesc : PearlDesc ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encBool encBool)

private theorem computableInPolyTime_pearlList :
    ComputableInPolyTime pearlList encCNF (encList encPearlDesc) := by
  unfold pearlList
  refine flatMapWithInput (encA := encNat) (encB := encPearlDesc)
    SAT.computableInPolyTime_distinctVars ?_
  have hz : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (varOccs p.1 p.2).zipIdx)
      (encPair encCNF encNat) (encList (encPair (encPair encUnary encUnary) encUnary)) :=
    (zipIdx (encPair encUnary encUnary)).comp computableInPolyTime_varOccs
  refine mapWithInput hz ?_
  let encQ := encPair (encPair encCNF encNat) (encPair (encPair encUnary encUnary) encUnary)
  have hidx : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × ((ℕ × ℕ) × ℕ) ↦ q.2.2) encQ encUnary := by fun_prop
  have hlen : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × ((ℕ × ℕ) × ℕ) ↦ (varOccs q.1.1 q.1.2).length) encQ encUnary :=
    (length_list (encPair encUnary encUnary)).comp
      (computableInPolyTime_varOccs.comp (fst _ _))
  have hpos : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × ((ℕ × ℕ) × ℕ) ↦ decide (0 < q.2.2)) encQ encBool :=
    unary_lt.comp ((const 0).prod hidx)
  have hlt : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × ((ℕ × ℕ) × ℕ) ↦ decide (q.2.2 + 1 < (varOccs q.1.1 q.1.2).length))
      encQ encBool :=
    unary_lt.comp ((unary_add.comp (hidx.prod (const 1))).prod hlen)
  have hfst : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × ((ℕ × ℕ) × ℕ) ↦ q.2.1) encQ (encPair encUnary encUnary) := by
    fun_prop
  exact hfst.prod (hpos.prod hlt)

private theorem computableInPolyTime_vXOR_bin {γ : Type} {enc : γ ↪ List Bool}
    {xid loc : γ → ℕ} (hx : ComputableInPolyTime xid enc encUnary)
    (hl : ComputableInPolyTime loc enc encUnary) :
    ComputableInPolyTime (fun x ↦ vXOR (xid x) (loc x)) enc encNat := by
  have hu : ComputableInPolyTime (fun x ↦ vXOR (xid x) (loc x)) enc encUnary := by
    unfold vXOR
    have h1 : ComputableInPolyTime (fun x ↦ 18 * xid x + loc x) enc encUnary :=
      unary_add.comp ((unary_mul.comp ((const 18).prod hx)).prod hl)
    have h2 : ComputableInPolyTime (fun x ↦ 10 + 4 * (18 * xid x + loc x)) enc encUnary :=
      unary_add.comp ((const 10).prod (unary_mul.comp ((const 4).prod h1)))
    exact unary_add.comp (h2.prod (const 3))
  exact unary_to_binary.comp hu

private theorem computableInPolyTime_vCL_bin {γ : Type} {enc : γ ↪ List Bool}
    {ci r : γ → ℕ} (hc : ComputableInPolyTime ci enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x ↦ vCL (ci x) (r x)) enc encNat := by
  have hu : ComputableInPolyTime (fun x ↦ vCL (ci x) (r x)) enc encUnary := by
    unfold vCL
    have h1 : ComputableInPolyTime (fun x ↦ 6 * ci x + r x) enc encUnary :=
      unary_add.comp ((unary_mul.comp ((const 6).prod hc)).prod hr)
    have h2 : ComputableInPolyTime (fun x ↦ 10 + 4 * (6 * ci x + r x)) enc encUnary :=
      unary_add.comp ((const 10).prod (unary_mul.comp ((const 4).prod h1)))
    exact unary_add.comp (h2.prod (const 2))
  exact unary_to_binary.comp hu

private theorem computableInPolyTime_vJO_bin {γ : Type} {enc : γ ↪ List Bool}
    {p : γ → ℕ} (hp : ComputableInPolyTime p enc encUnary) :
    ComputableInPolyTime (fun x ↦ vJO (p x)) enc encNat := by
  have hu : ComputableInPolyTime (fun x ↦ vJO (p x)) enc encUnary := by
    unfold vJO
    exact unary_add.comp ((const 10).prod (unary_mul.comp ((const 4).prod hp)))
  exact unary_to_binary.comp hu

private theorem computableInPolyTime_vJI_bin {γ : Type} {enc : γ ↪ List Bool}
    {p : γ → ℕ} (hp : ComputableInPolyTime p enc encUnary) :
    ComputableInPolyTime (fun x ↦ vJI (p x)) enc encNat := by
  have hu : ComputableInPolyTime (fun x ↦ vJI (p x)) enc encUnary := by
    unfold vJI
    exact unary_add.comp
      ((unary_add.comp ((const 10).prod (unary_mul.comp ((const 4).prod hp)))).prod (const 1))
  exact unary_to_binary.comp hu

private theorem computableInPolyTime_xorVertices {γ : Type} {enc : γ ↪ List Bool}
    {xid : γ → ℕ} (hx : ComputableInPolyTime xid enc encUnary) :
    ComputableInPolyTime (fun x ↦ xorVertices (xid x)) enc (encList encNat) := by
  unfold xorVertices
  exact mapWithInput (const (List.range 18))
    (computableInPolyTime_vXOR_bin (hx.comp (fst _ _)) (snd _ _))

private theorem computableInPolyTime_xorEdges {γ : Type} {enc : γ ↪ List Bool}
    {xid : γ → ℕ} (hx : ComputableInPolyTime xid enc encUnary) :
    ComputableInPolyTime (fun x ↦ xorEdges (xid x)) enc (encList (encPair encNat encNat)) := by
  have heq : (fun x ↦ xorEdges (xid x)) = fun x ↦
      ([(0, 6), (7, 1), (6, 8), (6, 9), (7, 8), (7, 9), (8, 9),
        (2, 10), (11, 3), (10, 12), (10, 13), (11, 12), (11, 13), (12, 13),
        (4, 14), (15, 5), (14, 16), (14, 17), (15, 16), (15, 17), (16, 17),
        (1, 2), (3, 4), (5, 2), (3, 0)] : List (ℕ × ℕ)).map fun p ↦
          (vXOR (xid x) p.1, vXOR (xid x) p.2) := by
    funext x
    simp [xorEdges, k4eChainEdges]
  rw [heq]
  exact mapConst _ fun p _ ↦
    (computableInPolyTime_vXOR_bin hx (const p.1)).prod
      (computableInPolyTime_vXOR_bin hx (const p.2))

private theorem computableInPolyTime_validCubicVertices :
    ComputableInPolyTime validCubicVertices encCNF (encList encNat) := by
  unfold validCubicVertices
  have h1 : ComputableInPolyTime (fun _ : CNF ℕ ↦ List.range 10) encCNF (encList encNat) :=
    const (List.range 10)
  have h2 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range (pearlList φ).length).flatMap fun p ↦ [vJO p, vJI p])
      encCNF (encList encNat) := by
    refine flatMapWithInput (encA := encUnary) (encB := encNat)
      (range.comp ((length_list encPearlDesc).comp computableInPolyTime_pearlList)) ?_
    have hjo := computableInPolyTime_vJO_bin (snd encCNF encUnary)
    have hji := computableInPolyTime_vJI_bin (snd encCNF encUnary)
    exact (cons encNat).comp (hjo.prod ((cons encNat).comp (hji.prod (const []))))
  have h3 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.length).flatMap fun ci ↦ (List.range 6).map (vCL ci))
      encCNF (encList encNat) := by
    refine flatMapWithInput (encA := encUnary) (encB := encNat)
      (range.comp (length_list (encClause encNat))) ?_
    have hci : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ ↦ q.1.2)
        (encPair (encPair encCNF encUnary) encUnary) encUnary :=
      (snd encCNF encUnary).comp (fst _ _)
    have hr : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ ↦ q.2)
        (encPair (encPair encCNF encUnary) encUnary) encUnary := snd _ _
    exact mapWithInput (const (List.range 6)) (computableInPolyTime_vCL_bin hci hr)
  have h4 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.length).flatMap fun ci ↦
        [0, 1, 2].flatMap fun si ↦ xorVertices (clauseXorId ci si))
      encCNF (encList encNat) := by
    refine flatMapWithInput (encA := encUnary) (encB := encNat)
      (range.comp (length_list (encClause encNat))) ?_
    refine flatMapWithInput (encA := encUnary) (encB := encNat) (const [0, 1, 2]) ?_
    have hci : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ ↦ q.1.2)
        (encPair (encPair encCNF encUnary) encUnary) encUnary :=
      (snd encCNF encUnary).comp (fst _ _)
    have hsi : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ ↦ q.2)
        (encPair (encPair encCNF encUnary) encUnary) encUnary := snd _ _
    refine computableInPolyTime_xorVertices ?_
    unfold clauseXorId
    exact unary_mul.comp ((const 2).prod
      (unary_add.comp ((unary_mul.comp ((const 3).prod hci)).prod hsi)))
  have h5 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (pearlList φ).zipIdx.flatMap fun q ↦
        if q.1.2.2 then xorVertices (consXorId q.2) else [])
      encCNF (encList encNat) := by
    refine flatMapWithInput (encA := encPair encPearlDesc encUnary) (encB := encNat)
      ((zipIdx encPearlDesc).comp computableInPolyTime_pearlList) ?_
    have hcond : ComputableInPolyTime (fun x : CNF ℕ × (PearlDesc × ℕ) ↦ x.2.1.2.2)
        (encPair encCNF (encPair encPearlDesc encUnary)) encBool := by fun_prop
    have hp : ComputableInPolyTime (fun x : CNF ℕ × (PearlDesc × ℕ) ↦ x.2.2)
        (encPair encCNF (encPair encPearlDesc encUnary)) encUnary := by fun_prop
    have hcons : ComputableInPolyTime (fun x : CNF ℕ × (PearlDesc × ℕ) ↦ consXorId x.2.2)
        (encPair encCNF (encPair encPearlDesc encUnary)) encUnary := by
      unfold consXorId
      exact unary_add.comp ((unary_mul.comp ((const 2).prod hp)).prod (const 1))
    exact ite' hcond (computableInPolyTime_xorVertices hcons) (const [])
  have h12 := (listAppend encNat).comp (h1.prod h2)
  have h123 := (listAppend encNat).comp (h12.prod h3)
  have h1234 := (listAppend encNat).comp (h123.prod h4)
  exact (listAppend encNat).comp (h1234.prod h5)

private theorem computableInPolyTime_clauseBlockEdges :
    ComputableInPolyTime clauseBlockEdges encUnary (encList (encPair encNat encNat)) := by
  let encE := encPair encNat encNat
  unfold clauseBlockEdges
  have hplain : ComputableInPolyTime clausePlainEdges encUnary (encList encE) := by
    have heq : clausePlainEdges = fun ci ↦
        ([(0, 1), (1, 2), (1, 3), (2, 5), (3, 5)] : List (ℕ × ℕ)).map fun ab ↦
          (vCL ci ab.1, vCL ci ab.2) := by
      funext ci; simp [clausePlainEdges]
    rw [heq]
    exact mapConst _ fun ab _ ↦
      (computableInPolyTime_vCL_bin id' (const ab.1)).prod
        (computableInPolyTime_vCL_bin id' (const ab.2))
  have hslots : ComputableInPolyTime
      (fun ci : ℕ ↦ [0, 1, 2].flatMap fun si ↦
        xorEdges (clauseXorId ci si) ++
          [(clausePortVert ci si, vXOR (clauseXorId ci si) 4),
           (vXOR (clauseXorId ci si) 1, vCL ci 4)])
      encUnary (encList encE) := by
    refine flatMapWithInput (encA := encUnary) (encB := encE) (const [0, 1, 2]) ?_
    have hci : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) (encPair encUnary encUnary) encUnary :=
      fst _ _
    have hsi : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) (encPair encUnary encUnary) encUnary :=
      snd _ _
    have hxid : ComputableInPolyTime (fun p : ℕ × ℕ ↦ clauseXorId p.1 p.2)
        (encPair encUnary encUnary) encUnary := by
      unfold clauseXorId
      exact unary_mul.comp ((const 2).prod
        (unary_add.comp ((unary_mul.comp ((const 3).prod hci)).prod hsi)))
    have hport : ComputableInPolyTime (fun p : ℕ × ℕ ↦ clausePortVert p.1 p.2)
        (encPair encUnary encUnary) encNat := by
      have heq : (fun p : ℕ × ℕ ↦ clausePortVert p.1 p.2) = fun p ↦
          if (p.2 == 0) = true then vCL p.1 0
          else if (p.2 == 1) = true then vCL p.1 2 else vCL p.1 3 := by
        funext p; simp [clausePortVert]
      rw [heq]
      exact ite' (beq hsi (const 0)) (computableInPolyTime_vCL_bin hci (const 0))
        (ite' (beq hsi (const 1)) (computableInPolyTime_vCL_bin hci (const 2))
          (computableInPolyTime_vCL_bin hci (const 3)))
    have he1 := hport.prod (computableInPolyTime_vXOR_bin hxid (const 4))
    have he2 := (computableInPolyTime_vXOR_bin hxid (const 1)).prod
      (computableInPolyTime_vCL_bin hci (const 4))
    exact (computableInPolyTime_xorEdges hxid).listAppend' (he1.cons' (he2.cons' (const [])))
  exact hplain.listAppend' hslots

private theorem computableInPolyTime_pearlPrevBridge :
    ComputableInPolyTime pearlPrevBridge (encPair encPearlDesc encUnary)
      (encPair encNat encNat) := by
  let encQ := encPair encPearlDesc encUnary
  have hp : ComputableInPolyTime (fun x : PearlDesc × ℕ ↦ x.2) encQ encUnary := snd _ _
  have hpm1 : ComputableInPolyTime (fun x : PearlDesc × ℕ ↦ x.2 - 1) encQ encUnary :=
    unary_sub.comp (hp.prod (const 1))
  have hfst : ComputableInPolyTime
      (fun x : PearlDesc × ℕ ↦ if x.2 = 0 then vS else vJI (x.2 - 1)) encQ encNat := by
    have heq : (fun x : PearlDesc × ℕ ↦ if x.2 = 0 then vS else vJI (x.2 - 1)) =
        fun x ↦ if (x.2 == 0) = true then vS else vJI (x.2 - 1) := by
      funext x; simp
    rw [heq]
    exact ite' (beq hp (const 0)) (const vS) (computableInPolyTime_vJI_bin hpm1)
  exact hfst.prod (computableInPolyTime_vJO_bin hp)

private theorem computableInPolyTime_pearlTrueEdges :
    ComputableInPolyTime pearlTrueEdges (encPair encPearlDesc encUnary)
      (encList (encPair encNat encNat)) := by
  let encQ := encPair encPearlDesc encUnary
  have hci : ComputableInPolyTime (fun x : PearlDesc × ℕ ↦ x.1.1.1) encQ encUnary :=
    (fst encUnary encUnary).comp ((fst _ _).comp (fst _ _))
  have hsi : ComputableInPolyTime (fun x : PearlDesc × ℕ ↦ x.1.1.2) encQ encUnary :=
    (snd encUnary encUnary).comp ((fst _ _).comp (fst _ _))
  have hprev : ComputableInPolyTime (fun x : PearlDesc × ℕ ↦ x.1.2.1) encQ encBool :=
    (fst encBool encBool).comp ((snd _ _).comp (fst _ _))
  have hp : ComputableInPolyTime (fun x : PearlDesc × ℕ ↦ x.2) encQ encUnary := snd _ _
  have hpm1 : ComputableInPolyTime (fun x : PearlDesc × ℕ ↦ x.2 - 1) encQ encUnary :=
    unary_sub.comp (hp.prod (const 1))
  have hcxid : ComputableInPolyTime (fun x : PearlDesc × ℕ ↦ clauseXorId x.1.1.1 x.1.1.2)
      encQ encUnary := by
    unfold clauseXorId
    exact unary_mul.comp ((const 2).prod
      (unary_add.comp ((unary_mul.comp ((const 3).prod hci)).prod hsi)))
  have hvxprev : ComputableInPolyTime (fun x : PearlDesc × ℕ ↦ consXorId (x.2 - 1))
      encQ encUnary := by
    unfold consXorId
    exact unary_add.comp ((unary_mul.comp ((const 2).prod hpm1)).prod (const 1))
  have hjo := computableInPolyTime_vJO_bin hp
  have hji := computableInPolyTime_vJI_bin hp
  have ha1 := hjo.prod (computableInPolyTime_vXOR_bin hvxprev (const 0))
  have ha2 := (computableInPolyTime_vXOR_bin hvxprev (const 5)).prod
    (computableInPolyTime_vXOR_bin hcxid (const 0))
  have ha3 := (computableInPolyTime_vXOR_bin hcxid (const 5)).prod hji
  have hb1 := hjo.prod (computableInPolyTime_vXOR_bin hcxid (const 0))
  exact ite' hprev (ha1.cons' (ha2.cons' (ha3.cons' (const [])))) (hb1.cons' (ha3.cons' (const [])))

private theorem computableInPolyTime_pearlFalseEdges :
    ComputableInPolyTime pearlFalseEdges (encPair encPearlDesc encUnary)
      (encList (encPair encNat encNat)) := by
  let encQ := encPair encPearlDesc encUnary
  have hnext : ComputableInPolyTime (fun x : PearlDesc × ℕ ↦ x.1.2.2) encQ encBool :=
    (snd encBool encBool).comp ((snd _ _).comp (fst _ _))
  have hp : ComputableInPolyTime (fun x : PearlDesc × ℕ ↦ x.2) encQ encUnary := snd _ _
  have hvxcur : ComputableInPolyTime (fun x : PearlDesc × ℕ ↦ consXorId x.2) encQ encUnary := by
    unfold consXorId
    exact unary_add.comp ((unary_mul.comp ((const 2).prod hp)).prod (const 1))
  have hjo := computableInPolyTime_vJO_bin hp
  have hji := computableInPolyTime_vJI_bin hp
  have hf1 := hjo.prod (computableInPolyTime_vXOR_bin hvxcur (const 4))
  have hf2 := (computableInPolyTime_vXOR_bin hvxcur (const 1)).prod hji
  exact ite' hnext
    ((computableInPolyTime_xorEdges hvxcur).listAppend' (hf1.cons' (hf2.cons' (const []))))
    ((hjo.prod hji).cons' (const []))

private theorem computableInPolyTime_pearlBlockEdges :
    ComputableInPolyTime pearlBlockEdges (encPair encPearlDesc encUnary)
      (encList (encPair encNat encNat)) := by
  unfold pearlBlockEdges
  exact computableInPolyTime_pearlPrevBridge.cons'
    (computableInPolyTime_pearlTrueEdges.listAppend' computableInPolyTime_pearlFalseEdges)

private theorem computableInPolyTime_validCubicEdges :
    ComputableInPolyTime validCubicEdges encCNF (encList (encPair encNat encNat)) := by
  unfold validCubicEdges
  let encE := encPair encNat encNat
  have hcaps : ComputableInPolyTime
      (fun _ : CNF ℕ ↦
        cap5Edges vS (vCapS 0) (vCapS 1) (vCapS 2) (vCapS 3) ++
        cap5Edges vT (vCapT 0) (vCapT 1) (vCapT 2) (vCapT 3))
      encCNF (encList encE) := const _
  have hclauses : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.length).flatMap clauseBlockEdges)
      encCNF (encList encE) :=
    flatMapWithInput (encA := encUnary) (encB := encE)
      (range.comp (length_list (encClause encNat)))
      (computableInPolyTime_clauseBlockEdges.comp (snd _ _))
  have hpearls : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (pearlList φ).zipIdx.flatMap pearlBlockEdges)
      encCNF (encList encE) :=
    flatMapWithInput (encA := encPair encPearlDesc encUnary) (encB := encE)
      ((zipIdx encPearlDesc).comp computableInPolyTime_pearlList)
      (computableInPolyTime_pearlBlockEdges.comp (snd _ _))
  have htail1 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ [(vJI ((pearlList φ).length - 1), vCL 0 0)])
      encCNF (encList encE) := by
    have hp_last : ComputableInPolyTime (fun φ : CNF ℕ ↦ (pearlList φ).length - 1)
        encCNF encUnary :=
      unary_sub.comp
        (((length_list encPearlDesc).comp computableInPolyTime_pearlList).prod (const 1))
    exact ((computableInPolyTime_vJI_bin hp_last).prod (const (vCL 0 0))).cons' (const [])
  have htail2 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range (φ.length - 1)).map fun ci ↦ (vCL ci 5, vCL (ci + 1) 0))
      encCNF (encList encE) := by
    refine mapWithInput
      (range.comp (unary_sub.comp ((length_list (encClause encNat)).prod (const 1)))) ?_
    exact (computableInPolyTime_vCL_bin (snd _ _) (const 5)).prod
      (computableInPolyTime_vCL_bin (unary_add.comp ((snd _ _).prod (const 1))) (const 0))
  have htail3 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ [(vCL (φ.length - 1) 5, vT)])
      encCNF (encList encE) := by
    have hm1 : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length - 1) encCNF encUnary :=
      unary_sub.comp ((length_list (encClause encNat)).prod (const 1))
    exact ((computableInPolyTime_vCL_bin hm1 (const 5)).prod (const vT)).cons' (const [])
  exact ((((hcaps.listAppend' hclauses).listAppend' hpearls).listAppend' htail1).listAppend'
    htail2).listAppend' htail3

/-- The reduction `toCubicGraph : CNF ℕ → Graph` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_toCubicGraph :
    ComputableInPolyTime toCubicGraph encCNF encGraph := by
  unfold toCubicGraph
  refine ite' computableInPolyTime_posExactThreeCheck
    (ite' (listIsEmpty' (encClause encNat)) (const k4Graph)
      (encGraph_mk_polyTime computableInPolyTime_validCubicVertices
        computableInPolyTime_validCubicEdges))
    (const cubicNoGraph)

/-! ### Semantic API: vertex-class ranges, residues, injectivity, and disjointness -/

theorem clauseXorId_inj {c1 s1 c2 s2 : ℕ} (hs1 : s1 < 3) (hs2 : s2 < 3)
    (h : clauseXorId c1 s1 = clauseXorId c2 s2) : c1 = c2 ∧ s1 = s2 := by
  unfold clauseXorId at h; omega

theorem consXorId_inj {p1 p2 : ℕ} (h : consXorId p1 = consXorId p2) : p1 = p2 := by
  unfold consXorId at h; omega

theorem clauseXorId_ne_consXorId (ci si p : ℕ) : clauseXorId ci si ≠ consXorId p := by
  unfold clauseXorId consXorId; omega

theorem vCapS_inj {r1 r2 : ℕ} (h : vCapS r1 = vCapS r2) : r1 = r2 := by
  unfold vCapS at h; omega

theorem vCapT_inj {r1 r2 : ℕ} (h : vCapT r1 = vCapT r2) : r1 = r2 := by
  unfold vCapT at h; omega

theorem vJO_inj {p1 p2 : ℕ} (h : vJO p1 = vJO p2) : p1 = p2 := by
  unfold vJO at h; omega

theorem vJI_inj {p1 p2 : ℕ} (h : vJI p1 = vJI p2) : p1 = p2 := by
  unfold vJI at h; omega

theorem vCL_inj {c1 r1 c2 r2 : ℕ} (hr1 : r1 < 6) (hr2 : r2 < 6)
    (h : vCL c1 r1 = vCL c2 r2) : c1 = c2 ∧ r1 = r2 := by
  unfold vCL at h; omega

theorem vCL_ne_of_ne_slot {ci r1 r2 : ℕ} (h1 : r1 < 6) (h2 : r2 < 6) (hne : r1 ≠ r2) :
    vCL ci r1 ≠ vCL ci r2 := fun h ↦ hne (vCL_inj h1 h2 h).2

theorem vCL_ne_of_ne_clause {c1 r1 c2 r2 : ℕ} (h1 : r1 < 6) (h2 : r2 < 6) (hne : c1 ≠ c2) :
    vCL c1 r1 ≠ vCL c2 r2 := fun h ↦ hne (vCL_inj h1 h2 h).1

theorem vCapS_ne_of_ne {r1 r2 : ℕ} (hne : r1 ≠ r2) : vCapS r1 ≠ vCapS r2 :=
  fun h ↦ hne (vCapS_inj h)

theorem vCapT_ne_of_ne {r1 r2 : ℕ} (hne : r1 ≠ r2) : vCapT r1 ≠ vCapT r2 :=
  fun h ↦ hne (vCapT_inj h)

theorem vXOR_inj {x1 l1 x2 l2 : ℕ} (hl1 : l1 < 18) (hl2 : l2 < 18)
    (h : vXOR x1 l1 = vXOR x2 l2) : x1 = x2 ∧ l1 = l2 := by
  unfold vXOR at h; omega

theorem vS_lt_five : vS < 5 := by unfold vS; omega
theorem vS_lt_ten : vS < 10 := by unfold vS; omega
theorem lt_five_iff_capS (u : ℕ) :
    u < 5 ↔ u = vS ∨ u = vCapS 0 ∨ u = vCapS 1 ∨ u = vCapS 2 ∨ u = vCapS 3 := by
  unfold vS vCapS; omega
theorem mem_five_ten_iff_capT (u : ℕ) :
    (5 ≤ u ∧ u < 10) ↔ u = vT ∨ u = vCapT 0 ∨ u = vCapT 1 ∨ u = vCapT 2 ∨ u = vCapT 3 := by
  unfold vT vCapT; omega
theorem vCapS_ge_one (r : ℕ) : 1 ≤ vCapS r := by unfold vCapS; omega
theorem vCapS_lt_five {r : ℕ} (hr : r < 4) : vCapS r < 5 := by unfold vCapS; omega
theorem vCapS_lt_ten {r : ℕ} (hr : r < 4) : vCapS r < 10 := by unfold vCapS; omega
theorem vT_ge_five : 5 ≤ vT := by unfold vT; omega
theorem vT_lt_ten : vT < 10 := by unfold vT; omega
theorem vCapT_ge_six (r : ℕ) : 6 ≤ vCapT r := by unfold vCapT; omega
theorem vCapT_lt_ten {r : ℕ} (hr : r < 4) : vCapT r < 10 := by unfold vCapT; omega
theorem vJO_ge_ten (p : ℕ) : 10 ≤ vJO p := by unfold vJO; omega
theorem vJI_ge_ten (p : ℕ) : 10 ≤ vJI p := by unfold vJI; omega
theorem vCL_ge_ten (ci r : ℕ) : 10 ≤ vCL ci r := by unfold vCL; omega
theorem vXOR_ge_ten (x l : ℕ) : 10 ≤ vXOR x l := by unfold vXOR; omega

theorem vJO_mod4 (p : ℕ) : (vJO p - 10) % 4 = 0 := by unfold vJO; omega
theorem vJI_mod4 (p : ℕ) : (vJI p - 10) % 4 = 1 := by unfold vJI; omega
theorem vCL_mod4 (ci r : ℕ) : (vCL ci r - 10) % 4 = 2 := by unfold vCL; omega
theorem vXOR_mod4 (x l : ℕ) : (vXOR x l - 10) % 4 = 3 := by unfold vXOR; omega

theorem vS_ne_vCapS (r : ℕ) : vS ≠ vCapS r := by unfold vS vCapS; omega
theorem vS_ne_vT : vS ≠ vT := by unfold vS vT; omega
theorem vS_ne_vCapT (r : ℕ) : vS ≠ vCapT r := by unfold vS vCapT; omega
theorem vS_ne_vJO (p : ℕ) : vS ≠ vJO p := by unfold vS vJO; omega
theorem vS_ne_vJI (p : ℕ) : vS ≠ vJI p := by unfold vS vJI; omega
theorem vS_ne_vCL (ci r : ℕ) : vS ≠ vCL ci r := by unfold vS vCL; omega
theorem vS_ne_vXOR (x l : ℕ) : vS ≠ vXOR x l := by unfold vS vXOR; omega
theorem vCapS_ne_vT {r : ℕ} (hr : r < 4) : vCapS r ≠ vT := by unfold vCapS vT; omega
theorem vCapS_ne_vCapT {r1 : ℕ} (hr1 : r1 < 4) (r2 : ℕ) : vCapS r1 ≠ vCapT r2 := by
  unfold vCapS vCapT; omega
theorem vCapS_ne_vJO {r : ℕ} (hr : r < 4) (p : ℕ) : vCapS r ≠ vJO p := by unfold vCapS vJO; omega
theorem vCapS_ne_vJI {r : ℕ} (hr : r < 4) (p : ℕ) : vCapS r ≠ vJI p := by unfold vCapS vJI; omega
theorem vCapS_ne_vCL {r : ℕ} (hr : r < 4) (ci s : ℕ) : vCapS r ≠ vCL ci s := by
  unfold vCapS vCL; omega
theorem vCapS_ne_vXOR {r : ℕ} (hr : r < 4) (x l : ℕ) : vCapS r ≠ vXOR x l := by
  unfold vCapS vXOR; omega
theorem vT_ne_vCapT (r : ℕ) : vT ≠ vCapT r := by unfold vT vCapT; omega
theorem vT_ne_vJO (p : ℕ) : vT ≠ vJO p := by unfold vT vJO; omega
theorem vT_ne_vJI (p : ℕ) : vT ≠ vJI p := by unfold vT vJI; omega
theorem vT_ne_vCL (ci r : ℕ) : vT ≠ vCL ci r := by unfold vT vCL; omega
theorem vT_ne_vXOR (x l : ℕ) : vT ≠ vXOR x l := by unfold vT vXOR; omega
theorem vCapT_ne_vJO {r : ℕ} (hr : r < 4) (p : ℕ) : vCapT r ≠ vJO p := by unfold vCapT vJO; omega
theorem vCapT_ne_vJI {r : ℕ} (hr : r < 4) (p : ℕ) : vCapT r ≠ vJI p := by unfold vCapT vJI; omega
theorem vCapT_ne_vCL {r : ℕ} (hr : r < 4) (ci s : ℕ) : vCapT r ≠ vCL ci s := by
  unfold vCapT vCL; omega
theorem vCapT_ne_vXOR {r : ℕ} (hr : r < 4) (x l : ℕ) : vCapT r ≠ vXOR x l := by
  unfold vCapT vXOR; omega
theorem vJO_ne_vJI (p1 p2 : ℕ) : vJO p1 ≠ vJI p2 := by unfold vJO vJI; omega
theorem vJO_ne_vCL (p ci r : ℕ) : vJO p ≠ vCL ci r := by unfold vJO vCL; omega
theorem vJO_ne_vXOR (p x l : ℕ) : vJO p ≠ vXOR x l := by unfold vJO vXOR; omega
theorem vJI_ne_vCL (p ci r : ℕ) : vJI p ≠ vCL ci r := by unfold vJI vCL; omega
theorem vJI_ne_vXOR (p x l : ℕ) : vJI p ≠ vXOR x l := by unfold vJI vXOR; omega
theorem vCL_ne_vXOR (ci r x l : ℕ) : vCL ci r ≠ vXOR x l := by unfold vCL vXOR; omega

@[simp] theorem clausePortVert_zero (ci : ℕ) : clausePortVert ci 0 = vCL ci 0 := rfl
@[simp] theorem clausePortVert_one (ci : ℕ) : clausePortVert ci 1 = vCL ci 2 := rfl
@[simp] theorem clausePortVert_two (ci : ℕ) : clausePortVert ci 2 = vCL ci 3 := rfl

theorem clausePortVert_cases (ci si : ℕ) :
    clausePortVert ci si = vCL ci 0 ∨ clausePortVert ci si = vCL ci 2 ∨
    clausePortVert ci si = vCL ci 3 := by
  unfold clausePortVert; split_ifs <;> simp

theorem clausePortVert_ge_ten (ci si : ℕ) : 10 ≤ clausePortVert ci si := by
  rcases clausePortVert_cases ci si with h | h | h <;> rw [h] <;> exact vCL_ge_ten _ _

theorem clausePortVert_mod4 (ci si : ℕ) : (clausePortVert ci si - 10) % 4 = 2 := by
  rcases clausePortVert_cases ci si with h | h | h <;> rw [h] <;> exact vCL_mod4 _ _

theorem clausePortVert_ne_vXOR (ci si x l : ℕ) : clausePortVert ci si ≠ vXOR x l := by
  rcases clausePortVert_cases ci si with h | h | h <;> rw [h] <;> exact vCL_ne_vXOR _ _ _ _

theorem clausePortVert_ne_vJO (ci si p : ℕ) : clausePortVert ci si ≠ vJO p := by
  rcases clausePortVert_cases ci si with h | h | h <;> rw [h] <;> exact (vJO_ne_vCL _ _ _).symm

theorem clausePortVert_ne_vJI (ci si p : ℕ) : clausePortVert ci si ≠ vJI p := by
  rcases clausePortVert_cases ci si with h | h | h <;> rw [h] <;> exact (vJI_ne_vCL _ _ _).symm

/-! ### Semantic API: vertex-list, edge-list, and `toCubicGraph` characterizations -/

theorem mem_cap5Edges_iff {a b c d f : ℕ} {e : ℕ × ℕ} :
    e ∈ cap5Edges a b c d f ↔
      e = (a, b) ∨ e = (a, c) ∨ e = (b, d) ∨ e = (b, f) ∨ e = (c, d) ∨ e = (c, f) ∨ e = (d, f) := by
  simp [cap5Edges]

theorem mem_cap5S_lt5 {x y : ℕ}
    (h : (x, y) ∈ cap5Edges vS (vCapS 0) (vCapS 1) (vCapS 2) (vCapS 3)) :
    x < 5 ∧ y < 5 := by
  simp only [cap5Edges, vS, vCapS, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  omega

theorem mem_cap5T_bounds {x y : ℕ}
    (h : (x, y) ∈ cap5Edges vT (vCapT 0) (vCapT 1) (vCapT 2) (vCapT 3)) :
    5 ≤ x ∧ x < 10 ∧ 5 ≤ y ∧ y < 10 := by
  simp only [cap5Edges, vT, vCapT, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  omega

theorem mem_cap5S_vS_iff {w : ℕ} :
    ((vS, w) ∈ cap5Edges vS (vCapS 0) (vCapS 1) (vCapS 2) (vCapS 3) ∨
     (w, vS) ∈ cap5Edges vS (vCapS 0) (vCapS 1) (vCapS 2) (vCapS 3)) ↔
      w = vCapS 0 ∨ w = vCapS 1 := by
  simp [cap5Edges, vS, vCapS]

theorem mem_cap5S_vCapS_iff {r w : ℕ} (hr : r < 4) :
    ((vCapS r, w) ∈ cap5Edges vS (vCapS 0) (vCapS 1) (vCapS 2) (vCapS 3) ∨
     (w, vCapS r) ∈ cap5Edges vS (vCapS 0) (vCapS 1) (vCapS 2) (vCapS 3)) ↔
      (r = 0 ∧ (w = vS ∨ w = vCapS 2 ∨ w = vCapS 3)) ∨
      (r = 1 ∧ (w = vS ∨ w = vCapS 2 ∨ w = vCapS 3)) ∨
      (r = 2 ∧ (w = vCapS 0 ∨ w = vCapS 1 ∨ w = vCapS 3)) ∨
      (r = 3 ∧ (w = vCapS 0 ∨ w = vCapS 1 ∨ w = vCapS 2)) := by
  simp only [cap5Edges, vS, vCapS, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  omega

theorem mem_cap5T_vT_iff {w : ℕ} :
    ((vT, w) ∈ cap5Edges vT (vCapT 0) (vCapT 1) (vCapT 2) (vCapT 3) ∨
     (w, vT) ∈ cap5Edges vT (vCapT 0) (vCapT 1) (vCapT 2) (vCapT 3)) ↔
      w = vCapT 0 ∨ w = vCapT 1 := by
  simp [cap5Edges, vT, vCapT]

theorem mem_cap5T_vCapT_iff {r w : ℕ} (hr : r < 4) :
    ((vCapT r, w) ∈ cap5Edges vT (vCapT 0) (vCapT 1) (vCapT 2) (vCapT 3) ∨
     (w, vCapT r) ∈ cap5Edges vT (vCapT 0) (vCapT 1) (vCapT 2) (vCapT 3)) ↔
      (r = 0 ∧ (w = vT ∨ w = vCapT 2 ∨ w = vCapT 3)) ∨
      (r = 1 ∧ (w = vT ∨ w = vCapT 2 ∨ w = vCapT 3)) ∨
      (r = 2 ∧ (w = vCapT 0 ∨ w = vCapT 1 ∨ w = vCapT 3)) ∨
      (r = 3 ∧ (w = vCapT 0 ∨ w = vCapT 1 ∨ w = vCapT 2)) := by
  simp only [cap5Edges, vT, vCapT, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  omega

theorem mem_clausePlainEdges_iff {ci : ℕ} {e : ℕ × ℕ} :
    e ∈ clausePlainEdges ci ↔
      e = (vCL ci 0, vCL ci 1) ∨ e = (vCL ci 1, vCL ci 2) ∨ e = (vCL ci 1, vCL ci 3) ∨
      e = (vCL ci 2, vCL ci 5) ∨ e = (vCL ci 3, vCL ci 5) := by
  simp [clausePlainEdges]

theorem mem_clauseBlockEdges_iff {ci x y : ℕ} :
    (x, y) ∈ clauseBlockEdges ci ↔
      ((x = vCL ci 0 ∧ y = vCL ci 1) ∨ (x = vCL ci 1 ∧ y = vCL ci 2) ∨
       (x = vCL ci 1 ∧ y = vCL ci 3) ∨ (x = vCL ci 2 ∧ y = vCL ci 5) ∨
       (x = vCL ci 3 ∧ y = vCL ci 5)) ∨
      (∃ si < 3,
        (x, y) ∈ xorEdges (clauseXorId ci si) ∨
        (x = clausePortVert ci si ∧ y = vXOR (clauseXorId ci si) 4) ∨
        (x = vXOR (clauseXorId ci si) 1 ∧ y = vCL ci 4)) := by
  simp only [clauseBlockEdges, clausePlainEdges, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq, List.mem_flatMap]
  constructor
  · rintro (hplain | ⟨si, hsi, hmem⟩)
    · exact Or.inl hplain
    · refine Or.inr ⟨si, by omega, ?_⟩
      rcases hmem with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
  · rintro (hplain | ⟨si, hsi, hmem⟩)
    · exact Or.inl hplain
    · refine Or.inr ⟨si, by omega, ?_⟩
      rcases hmem with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)

theorem mem_pearlBlockEdges_iff {q : PearlDesc} {p x y : ℕ} :
    (x, y) ∈ pearlBlockEdges (q, p) ↔
      (x = (if p = 0 then vS else vJI (p - 1)) ∧ y = vJO p) ∨
      (q.2.1 = true ∧
        ((x = vJO p ∧ y = vXOR (consXorId (p - 1)) 0) ∨
         (x = vXOR (consXorId (p - 1)) 5 ∧ y = vXOR (clauseXorId q.1.1 q.1.2) 0) ∨
         (x = vXOR (clauseXorId q.1.1 q.1.2) 5 ∧ y = vJI p))) ∨
      (q.2.1 = false ∧
        ((x = vJO p ∧ y = vXOR (clauseXorId q.1.1 q.1.2) 0) ∨
         (x = vXOR (clauseXorId q.1.1 q.1.2) 5 ∧ y = vJI p))) ∨
      (q.2.2 = true ∧
        ((x, y) ∈ xorEdges (consXorId p) ∨
         (x = vJO p ∧ y = vXOR (consXorId p) 4) ∨
         (x = vXOR (consXorId p) 1 ∧ y = vJI p))) ∨
      (q.2.2 = false ∧ x = vJO p ∧ y = vJI p) := by
  simp only [pearlBlockEdges, pearlPrevBridge, pearlTrueEdges, pearlFalseEdges,
    List.mem_cons, List.mem_append, Prod.mk.injEq]
  constructor
  · rintro (h1 | (h2 | h3))
    · exact Or.inl h1
    · cases hq1 : q.2.1
      · simp only [hq1, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at h2
        exact Or.inr (Or.inr (Or.inl ⟨rfl, h2⟩))
      · simp only [hq1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
        exact Or.inr (Or.inl ⟨rfl, h2⟩)
    · cases hq2 : q.2.2
      · simp only [hq2, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at h3
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h3⟩)))
      · simp only [hq2, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at h3
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rcases h3 with h | h | h <;> simp [h]⟩)))
  · rintro (h1 | ⟨hq1, h2⟩ | ⟨hq1, h2⟩ | ⟨hq2, h3⟩ | ⟨hq2, h3⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl (by simp [hq1, h2]))
    · exact Or.inr (Or.inl (by simp [hq1, h2]))
    · refine Or.inr (Or.inr ?_)
      simp only [hq2, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq]
      rcases h3 with h | h | h <;> simp [h]
    · exact Or.inr (Or.inr (by simp [hq2, h3]))

theorem mem_xorVertices_iff {xid u : ℕ} :
    u ∈ xorVertices xid ↔ ∃ loc < 18, u = vXOR xid loc := by
  simp only [xorVertices, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨loc, hloc, rfl⟩; exact ⟨loc, hloc, rfl⟩
  · rintro ⟨loc, hloc, rfl⟩; exact ⟨loc, hloc, rfl⟩

theorem mem_validCubicVertices_iff {φ : CNF ℕ} {u : ℕ} :
    u ∈ validCubicVertices φ ↔
      u < 10 ∨
      (∃ p < (pearlList φ).length, u = vJO p ∨ u = vJI p) ∨
      (∃ ci < φ.length, ∃ r < 6, u = vCL ci r) ∨
      (∃ ci < φ.length, ∃ si < 3, ∃ loc < 18, u = vXOR (clauseXorId ci si) loc) ∨
      (∃ (p : ℕ) (hp : p < (pearlList φ).length), ((pearlList φ)[p]'hp).2.2 = true ∧
        ∃ loc < 18, u = vXOR (consXorId p) loc) := by
  simp only [validCubicVertices, List.mem_append, List.mem_range, List.mem_flatMap,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false, mem_xorVertices_iff,
    List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ((((h1 | ⟨p, hp, h2⟩) | ⟨ci, hci, r, hr, rfl⟩) |
      ⟨ci, hci, si, hsi, loc, hloc, rfl⟩) | ⟨x, hget, hmem⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨p, hp, by rcases h2 with rfl | rfl <;> simp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ci, hci, r, hr, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ci, hci, si, by omega, loc, hloc, rfl⟩)))
    · obtain ⟨q, p⟩ := x
      cases hq2 : q.2.2
      · simp [hq2] at hmem
      · obtain ⟨loc, hloc, rfl⟩ := mem_xorVertices_iff.1 (by simpa [hq2] using hmem)
        obtain ⟨hp', hqeq⟩ := List.getElem?_eq_some_iff.1 hget
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp', by rw [hqeq, hq2], loc, hloc, rfl⟩)))
  · rintro (h1 | ⟨p, hp, h2⟩ | ⟨ci, hci, r, hr, rfl⟩ |
      ⟨ci, hci, si, hsi, loc, hloc, rfl⟩ | ⟨p, hp, hnext, loc, hloc, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨p, hp, by rcases h2 with rfl | rfl <;> simp⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨ci, hci, r, hr, rfl⟩))
    · exact Or.inl (Or.inr ⟨ci, hci, si, by omega, loc, hloc, rfl⟩)
    · refine Or.inr ⟨((pearlList φ)[p]'hp, p), ?_, ?_⟩
      · simp [List.getElem?_eq_getElem hp]
      · simp only [hnext, ↓reduceIte, mem_xorVertices_iff]
        exact ⟨loc, hloc, rfl⟩

theorem mem_validCubicEdges_iff {φ : CNF ℕ} {e : ℕ × ℕ} :
    e ∈ validCubicEdges φ ↔
      e ∈ cap5Edges vS (vCapS 0) (vCapS 1) (vCapS 2) (vCapS 3) ∨
      e ∈ cap5Edges vT (vCapT 0) (vCapT 1) (vCapT 2) (vCapT 3) ∨
      (∃ ci < φ.length, e ∈ clauseBlockEdges ci) ∨
      (∃ (p : ℕ) (hp : p < (pearlList φ).length),
        e ∈ pearlBlockEdges ((pearlList φ)[p]'hp, p)) ∨
      e = (vJI ((pearlList φ).length - 1), vCL 0 0) ∨
      (∃ ci < φ.length - 1, e = (vCL ci 5, vCL (ci + 1) 0)) ∨
      e = (vCL (φ.length - 1) 5, vT) := by
  simp only [validCubicEdges, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ((((((h1 | h2) | h3) | ⟨x, hget, h4⟩) | h5) | ⟨ci, hci, rfl⟩) | h7)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · obtain ⟨q, p⟩ := x
      obtain ⟨hp, hqeq⟩ := List.getElem?_eq_some_iff.1 hget
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, hqeq.symm ▸ h4⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ci, hci, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))
  · rintro (h1 | h2 | h3 | ⟨p, hp, h4⟩ | h5 | ⟨ci, hci, rfl⟩ | h7)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))
    · refine Or.inl (Or.inl (Or.inl (Or.inr ⟨((pearlList φ)[p]'hp, p), ?_, h4⟩)))
      simp [List.getElem?_eq_getElem hp]
    · exact Or.inl (Or.inl (Or.inr h5))
    · exact Or.inl (Or.inr ⟨ci, hci, rfl⟩)
    · exact Or.inr h7

theorem toCubicGraph_of_invalid {φ : CNF ℕ} (h : posExactThreeCheck φ = false) :
    toCubicGraph φ = cubicNoGraph := by
  simp [toCubicGraph, h]

theorem toCubicGraph_nil : toCubicGraph [] = k4Graph := rfl

theorem toCubicGraph_of_wellFormed {φ : CNF ℕ} (hcheck : posExactThreeCheck φ = true)
    (hne : φ ≠ []) : toCubicGraph φ = ⟨validCubicVertices φ, validCubicEdges φ⟩ := by
  have hem : φ.isEmpty = false := List.isEmpty_eq_false_iff.2 hne
  simp [toCubicGraph, hcheck, hem]

end Papers.arxiv_2206_08631
