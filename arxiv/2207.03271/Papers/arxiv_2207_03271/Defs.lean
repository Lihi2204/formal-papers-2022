module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Ni, Lele Liu, Liying Kang, "Spectral
   Turán-Type Problems on Cancellative Hypergraphs", arXiv:2207.03271,
   https://arxiv.org/abs/2207.03271, DOI: https://doi.org/10.37236/12345. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.CompleteTripartiteHypergraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries and Vertex-Switching Properties of Cancellative Hypergraphs

Foundational definitions, preliminary lemmas, and general cancellative hypergraph properties from
Sections 1, 2, and Subsection 3.1 of Zhenyu Ni, Lele Liu, and Liying Kang, *Spectral Turán-Type
Problems on Cancellative Hypergraphs* (`arXiv:2207.03271`,
`main.tex`), proved under standard Lean axioms.

## Source correspondence

- `main.tex` Section 1 (`L122–158`): `cancellativeForbiddenFamily`,
  `isCancellative_iff_isFree_cancellativeForbiddenFamily` (on canonical
  `TauCeti.UniformHypergraph.IsFree`), `isCancellative_iff_union_cancel`.
- `main.tex` Section 2 (`\label{sec:preliminaries}`, `L180–242`): `linkHypergraph`,
  `neighborFinset`, `eigenequation` (`\eqref{eq:eigenequation}`), `lem_equivalent`,
  `lem_equivalent_abs`, `counterexample_lem_equivalent_signed`.
- `main.tex` Subsection 3.1 (`L249–332`): `lem_union_triangle_free`, `transferHypergraph`
  (`L263–268`),
  `lem_transfer_cancellative`,
  `lem_complete_tripartite_pSpectralRadius`,
  `spectralExtremalCancellative`, `edgeProd`, `vecSupport`, `vecMin`, `vecMax` (`L327–332`).
-/

public section

namespace Papers.arxiv_2207_03271

open Finset TauCeti TauCeti.UniformHypergraph
open scoped symmDiff

/-! ### Section 1: Forbidden Family `{F_4, F_5}` and Cancellative Characterizations -/

/-- The forbidden 3-uniform hypergraph family `{F_4, F_5}` characterizing cancellativity,
represented on canonical `TauCeti.UniformHypergraph.IsFree` / `turanNumber` sigma pairs. -/
def cancellativeForbiddenFamily : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m)) :=
  {⟨4, tetrahedronMinus3⟩, ⟨5, generalizedTriangle⟩}

/-- Definitional unfolding of `cancellativeForbiddenFamily`. -/
theorem cancellativeForbiddenFamily_def :
    cancellativeForbiddenFamily = {⟨4, tetrahedronMinus3⟩, ⟨5, generalizedTriangle⟩} := by rfl

/-- A 3-uniform hypergraph is cancellative if and only if it is `{F_4, F_5}`-free
(`G.IsFree cancellativeForbiddenFamily`). -/
theorem isCancellative_iff_isFree_cancellativeForbiddenFamily {V : Type*} [DecidableEq V]
    (G : UniformHypergraph 3 V) :
    G.IsCancellative ↔ G.IsFree cancellativeForbiddenFamily := by
  rw [isCancellative_iff_not_embeds, isFree_iff, cancellativeForbiddenFamily_def,
    Set.forall_mem_insert, Set.forall_mem_singleton, and_comm]

/-- Union-cancellation characterization: `G` is cancellative iff `A ∪ B = A ∪ C → B = C` for all
hyperedges `A, B, C ∈ G.edges`. -/
theorem isCancellative_iff_union_cancel {V : Type*} [DecidableEq V] (G : UniformHypergraph 3 V) :
    G.IsCancellative ↔
      ∀ A ∈ G.edges, ∀ B ∈ G.edges, ∀ C ∈ G.edges, A ∪ B = A ∪ C → B = C := by
  rw [isCancellative_iff]
  refine ⟨fun hcan A hA B hB C hC hU ↦ ?_, fun hU B hB C hC A hA hne hsub ↦ hne ?_⟩
  · by_contra hne; refine hcan B hB C hC A hA hne fun x hx ↦ ?_
    rcases mem_symmDiff.mp hx with ⟨hxB, hxC⟩ | ⟨hxC, hxB⟩
    · exact (mem_union.mp (hU ▸ mem_union_right A hxB)).resolve_right hxC
    · exact (mem_union.mp (hU.symm ▸ mem_union_right A hxC)).resolve_right hxB
  · refine hU A hA B hB C hC (ext fun x ↦ ?_); simp only [mem_union]
    refine ⟨fun hx ↦ hx.elim Or.inl fun hxB ↦ ?_, fun hx ↦ hx.elim Or.inl fun hxC ↦ ?_⟩
    · exact if hxC : x ∈ C then Or.inr hxC
        else Or.inl (hsub (mem_symmDiff.mpr (Or.inl ⟨hxB, hxC⟩)))
    · exact if hxB : x ∈ B then Or.inr hxB
        else Or.inl (hsub (mem_symmDiff.mpr (Or.inr ⟨hxC, hxB⟩)))

/-! ### Section 2: Link Hypergraphs, Neighborhoods, Vector Helpers, and Vertex Equivalence -/

section LinkAndNeighborhood
variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- The link `r`-uniform hypergraph `L_G(v)` of `v` in an `(r + 1)`-uniform hypergraph `G`. -/
def linkHypergraph (G : UniformHypergraph (r + 1) V) (v : V) : UniformHypergraph r V where
  edges := (G.incEdges v).image (·.erase v)
  edge_card S hS := by
    rcases mem_image.mp hS with ⟨e, he, rfl⟩; rcases mem_incEdges_iff.mp he with ⟨heG, hve⟩
    rw [card_erase_of_mem hve, G.edge_card e heG, Nat.add_sub_cancel]
/-- The hyperedge finset of `linkHypergraph G v` is `(G.incEdges v).image (·.erase v)`. -/
theorem linkHypergraph_edges_def (G : UniformHypergraph (r + 1) V) (v : V) :
    (linkHypergraph G v).edges = (G.incEdges v).image (·.erase v) := by rfl

/-- `S ∈ (linkHypergraph G v).edges` iff `#S = r` and `insert v S ∈ G.edges`. -/
@[simp, grind =] theorem mem_linkHypergraph_edges_iff {G : UniformHypergraph (r + 1) V} {v : V}
    {S : Finset V} : S ∈ (linkHypergraph G v).edges ↔ #S = r ∧ insert v S ∈ G.edges := by
  rw [linkHypergraph_edges_def, mem_image]; refine ⟨?_, fun ⟨hcard, hins⟩ ↦ ?_⟩
  · rintro ⟨e, he, rfl⟩; rcases mem_incEdges_iff.mp he with ⟨heG, hve⟩
    rw [card_erase_of_mem hve, G.edge_card e heG, Nat.add_sub_cancel, insert_erase hve]
    exact ⟨rfl, heG⟩
  · have hvS : v ∉ S := fun hv ↦ by
      have h1 := G.edge_card (insert v S) hins; rw [insert_eq_of_mem hv, hcard] at h1; omega
    exact ⟨insert v S, mem_incEdges_iff.mpr ⟨hins, mem_insert_self v S⟩, erase_insert hvS⟩

/-- The hyperedge count `#(linkHypergraph G v).edges` equals `G.degree v`. -/
@[simp] theorem card_linkHypergraph_edges (G : UniformHypergraph (r + 1) V) (v : V) :
    #(linkHypergraph G v).edges = G.degree v := by
  rw [linkHypergraph_edges_def, degree_def]
  refine card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦ ?_
  rw [← insert_erase (mem_incEdges_iff.mp he₁).2, ← insert_erase (mem_incEdges_iff.mp he₂).2, hEq]

/-- Pair membership in `linkHypergraph G v` matches adjacency in `G.linkGraph v`. -/
theorem pair_mem_linkHypergraph_edges_iff {G : UniformHypergraph 3 V} {v a b : V} :
    ({a, b} : Finset V) ∈ (linkHypergraph G v).edges ↔ (G.linkGraph v).Adj a b := by
  rw [mem_linkHypergraph_edges_iff, linkGraph_adj]
  exact ⟨fun ⟨hc, hi⟩ ↦ ⟨fun h ↦ by subst h; simp at hc, hi⟩, fun ⟨hab, hi⟩ ↦ ⟨card_pair hab, hi⟩⟩

/-- Bridge between `(G.linkGraph v).edgeFinset` and `(linkHypergraph G v).edges`. -/
theorem mem_linkGraph_edgeFinset_iff_toFinset_mem_linkHypergraph [Fintype V]
    (G : UniformHypergraph 3 V) (v : V) [DecidableRel (G.linkGraph v).Adj] (s : Sym2 V) :
    s ∈ (G.linkGraph v).edgeFinset ↔ s.toFinset ∈ (linkHypergraph G v).edges := by
  induction s using Sym2.ind with | _ a b =>
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.toFinset_mk_eq,
    pair_mem_linkHypergraph_edges_iff]

/-- The shadow neighborhood finset `N_G(v)` of a vertex `v` in `G`. -/
def neighborFinset [Fintype V] (G : UniformHypergraph r V) (v : V) : Finset V :=
  univ.filter fun w ↦ v ≠ w ∧ ∃ e ∈ G.edges, ({v, w} : Finset V) ⊆ e
/-- Definitional unfolding of `neighborFinset`. -/
theorem neighborFinset_def [Fintype V] (G : UniformHypergraph r V) (v : V) :
    neighborFinset G v =
      univ.filter fun w ↦ v ≠ w ∧ ∃ e ∈ G.edges, ({v, w} : Finset V) ⊆ e := by rfl
/-- Membership in `neighborFinset G v` is adjacency to `v` in `G.shadowGraph`. -/
@[simp, grind =]
theorem mem_neighborFinset_iff [Fintype V] {G : UniformHypergraph r V} {v w : V} :
    w ∈ neighborFinset G v ↔ G.shadowGraph.Adj v w := by
  rw [neighborFinset_def, mem_filter, shadowGraph_adj]; simp
/-- A vertex `v` never belongs to `neighborFinset G v`. -/
theorem notMem_neighborFinset_self [Fintype V] (G : UniformHypergraph r V) (v : V) :
    v ∉ neighborFinset G v := by simp

end LinkAndNeighborhood

section VectorHelpers

/-- Subset entry product `x(S) = ∏ i ∈ S, x i`. -/
def edgeProd {V : Type*} (x : V → ℝ) (S : Finset V) : ℝ := ∏ i ∈ S, x i
/-- Definitional unfolding of `edgeProd`. -/
theorem edgeProd_def {V : Type*} : edgeProd (V := V) = fun x S ↦ ∏ i ∈ S, x i := by rfl
/-- Evaluation of `edgeProd x S`. -/
@[simp, grind =] theorem edgeProd_apply {V : Type*} (x : V → ℝ) (S : Finset V) :
    edgeProd x S = ∏ i ∈ S, x i := by rfl
/-- Rewriting `G.polyForm x` via `edgeProd`. -/
theorem polyForm_eq_sum_edgeProd {r : ℕ} {V : Type*} (G : UniformHypergraph r V) (x : V → ℝ) :
    G.polyForm x = (r : ℝ) * ∑ e ∈ G.edges, edgeProd x e := by simp [polyForm_def]

/-- Support finset `{i : V | x i ≠ 0}` of `x : V → ℝ`. -/
noncomputable def vecSupport {V : Type*} [Fintype V] (x : V → ℝ) : Finset V :=
  @Finset.filter V (fun i ↦ x i ≠ 0) (Classical.decPred _) univ
/-- Definitional unfolding of `vecSupport`. -/
theorem vecSupport_def {V : Type*} [Fintype V] (x : V → ℝ) :
    vecSupport x = @Finset.filter V (fun i ↦ x i ≠ 0) (Classical.decPred _) univ := by rfl
/-- Membership characterization for `vecSupport x`. -/
@[simp, grind =] theorem mem_vecSupport_iff {V : Type*} [Fintype V] {x : V → ℝ} {i : V} :
    i ∈ vecSupport x ↔ x i ≠ 0 := by rw [vecSupport_def, @Finset.mem_filter]; simp
/-- Compatibility of `vecSupport x` with `univ.filter (fun i ↦ x i ≠ 0)`. -/
theorem vecSupport_eq_filter {V : Type*} [Fintype V] (x : V → ℝ)
    [DecidablePred fun i ↦ x i ≠ 0] :
    vecSupport x = univ.filter fun i ↦ x i ≠ 0 := by ext i; simp

section MinMax
variable {V : Type*} [Fintype V] [Nonempty V]

/-- Minimum coordinate magnitude `x_{min} = min_{i ∈ V} |x i|`. -/
def vecMin (x : V → ℝ) : ℝ := univ.inf' univ_nonempty fun i ↦ |x i|
/-- Definitional unfolding of `vecMin`. -/
theorem vecMin_def (x : V → ℝ) : vecMin x = univ.inf' univ_nonempty fun i ↦ |x i| := by rfl
/-- Maximum coordinate magnitude `x_{max} = max_{i ∈ V} |x i|`. -/
def vecMax (x : V → ℝ) : ℝ := univ.sup' univ_nonempty fun i ↦ |x i|
/-- Definitional unfolding of `vecMax`. -/
theorem vecMax_def (x : V → ℝ) : vecMax x = univ.sup' univ_nonempty fun i ↦ |x i| := by rfl
/-- Nonnegativity of `vecMin x`. -/
@[simp] theorem vecMin_nonneg (x : V → ℝ) : 0 ≤ vecMin x := by
  rw [vecMin_def, le_inf'_iff]; exact fun i _ ↦ abs_nonneg (x i)
/-- Every `|x i|` is at least `vecMin x`. -/
theorem vecMin_le_abs (x : V → ℝ) (i : V) : vecMin x ≤ |x i| := by
  rw [vecMin_def]; exact inf'_le _ (mem_univ i)
/-- Every `|x i|` is at most `vecMax x`. -/
theorem abs_le_vecMax (x : V → ℝ) (i : V) : |x i| ≤ vecMax x := by
  rw [vecMax_def]; exact le_sup' (fun j ↦ |x j|) (mem_univ i)
/-- Nonnegativity of `vecMax x`. -/
@[simp] theorem vecMax_nonneg (x : V → ℝ) : 0 ≤ vecMax x :=
  let ⟨i⟩ := ‹Nonempty V›; (abs_nonneg (x i)).trans (abs_le_vecMax x i)
/-- On a nonempty finite vertex type, `vecMin x ≤ vecMax x`. -/
theorem vecMin_le_vecMax (x : V → ℝ) : vecMin x ≤ vecMax x :=
  let ⟨i⟩ := ‹Nonempty V›; (vecMin_le_abs x i).trans (abs_le_vecMax x i)
/-- Attainment of `vecMin x` at some vertex `u : V`. -/
theorem exists_eq_vecMin (x : V → ℝ) : ∃ u : V, |x u| = vecMin x := by
  rw [vecMin_def]; obtain ⟨u, _, hu⟩ := exists_mem_eq_inf' univ_nonempty fun i : V ↦ |x i|
  exact ⟨u, hu.symm⟩
/-- Attainment of `vecMax x` at some vertex `v : V`. -/
theorem exists_eq_vecMax (x : V → ℝ) : ∃ v : V, |x v| = vecMax x := by
  rw [vecMax_def]; obtain ⟨v, _, hv⟩ := exists_mem_eq_sup' univ_nonempty fun i : V ↦ |x i|
  exact ⟨v, hv.symm⟩
/-- For nonnegative `x`, `vecMin x ≤ x i`. -/
theorem vecMin_le {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (i : V) : vecMin x ≤ x i :=
  (vecMin_le_abs x i).trans_eq (abs_of_nonneg (hx i))
/-- For nonnegative `x`, `x i ≤ vecMax x`. -/
theorem le_vecMax {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (i : V) : x i ≤ vecMax x :=
  (abs_of_nonneg (hx i)).symm.trans_le (abs_le_vecMax x i)
/-- Attainment of `vecMin x` by `x u` for nonnegative `x`. -/
theorem exists_eq_vecMin_of_nonneg {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) : ∃ u : V, x u = vecMin x := by
  obtain ⟨u, hu⟩ := exists_eq_vecMin x; exact ⟨u, (abs_of_nonneg (hx u)).symm.trans hu⟩
/-- Attainment of `vecMax x` by `x v` for nonnegative `x`. -/
theorem exists_eq_vecMax_of_nonneg {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) : ∃ v : V, x v = vecMax x := by
  obtain ⟨v, hv⟩ := exists_eq_vecMax x; exact ⟨v, (abs_of_nonneg (hx v)).symm.trans hv⟩

end MinMax
end VectorHelpers

section EigenequationAndEquivalence
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- First-order Lagrange eigenequation for `x ∈ lpSphereNonneg p V` at `0 < x i`. -/
theorem eigenequation {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : 1 ≤ p)
    {G : UniformHypergraph r V} {x : V → ℝ} (hx : x ∈ lpSphereNonneg p V)
    (heig : G.IsPEigenvector p x) {i : V} (hxi : 0 < x i) :
    G.pSpectralRadius p * x i ^ (p - 1) = ∑ e ∈ G.incEdges i, edgeProd x (e.erase i) := by
  simpa using G.eigenequation_of_isPEigenvector_nonneg hr (zero_lt_one.trans_le hp) hx.1 heig hxi

/-- Unconditional degree-weighted eigenequation valid for all `i : V` (`1 ≤ r`, `1 ≤ p`). -/
theorem sum_incEdges_edgeProd_eq {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : 1 ≤ p)
    {G : UniformHypergraph r V} {x : V → ℝ} (hx : x ∈ lpSphereNonneg p V)
    (heig : G.IsPEigenvector p x) (i : V) :
    ∑ e ∈ G.incEdges i, edgeProd x e = G.pSpectralRadius p * x i ^ p := by
  rcases eq_or_lt_of_le (hx.1 i) with hzero | hpos
  · rw [sum_eq_zero fun e he ↦ (edgeProd_apply x e).trans
      (prod_eq_zero (mem_incEdges_iff.mp he).2 hzero.symm),
      ← hzero, Real.zero_rpow (zero_lt_one.trans_le hp).ne', mul_zero]
  · have hmul : ∀ e ∈ G.incEdges i, edgeProd x e = x i * edgeProd x (e.erase i) := fun e he ↦ by
      simp only [edgeProd_apply]; exact (mul_prod_erase e x (mem_incEdges_iff.mp he).2).symm
    rw [sum_congr rfl hmul, ← mul_sum, ← eigenequation hr hp hx heig hpos]
    have hpow : x i * x i ^ (p - 1) = x i ^ p := by
      rw [← Real.rpow_one_add' hpos.le (by linarith)]; ring_nf
    calc x i * (G.pSpectralRadius p * x i ^ (p - 1))
        = G.pSpectralRadius p * (x i * x i ^ (p - 1)) := by ring
      _ = G.pSpectralRadius p * x i ^ p := by rw [hpow]

/-- Lower bound `G.pSpectralRadius p * x i ^ (p - 1) ≤ ∑ e ∈ G.incEdges i, edgeProd x (e.erase i)`
valid for all `i : V` when `1 ≤ r` and `1 < p`. -/
theorem le_sum_incEdges_edgeProd_erase {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : 1 < p)
    {G : UniformHypergraph r V} {x : V → ℝ} (hx : x ∈ lpSphereNonneg p V)
    (heig : G.IsPEigenvector p x) (i : V) :
    G.pSpectralRadius p * x i ^ (p - 1) ≤ ∑ e ∈ G.incEdges i, edgeProd x (e.erase i) := by
  rcases eq_or_lt_of_le (hx.1 i) with hzero | hpos
  · rw [← hzero, Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero]
    exact sum_nonneg fun _ _ ↦ prod_nonneg fun w _ ↦ hx.1 w
  · exact (eigenequation hr hp.le hx heig hpos).le

/-- Summing `edgeProd x (e.erase i)` over `G.incEdges i` equals summing `edgeProd x s.toFinset`
over `(G.linkGraph i).edgeFinset`. -/
theorem sum_incEdges_edgeProd_erase_eq_sum_linkGraph (G : UniformHypergraph 3 V) (x : V → ℝ)
    (i : V) [DecidableRel (G.linkGraph i).Adj] :
    ∑ e ∈ G.incEdges i, edgeProd x (e.erase i) =
      ∑ s ∈ (G.linkGraph i).edgeFinset, edgeProd x s.toFinset := by
  have h1 : ∑ e ∈ G.incEdges i, edgeProd x (e.erase i) =
      ∑ S ∈ (linkHypergraph G i).edges, edgeProd x S := by
    rw [linkHypergraph_edges_def, sum_image]; intro e₁ he₁ e₂ he₂ hEq; dsimp only at hEq
    rw [← insert_erase (mem_incEdges_iff.mp he₁).2,
      ← insert_erase (mem_incEdges_iff.mp he₂).2, hEq]
  rw [h1]; symm
  refine sum_bij (fun s _ ↦ s.toFinset)
    (fun s hs ↦ (mem_linkGraph_edgeFinset_iff_toFinset_mem_linkHypergraph G i s).mp hs)
    (fun s₁ _ s₂ _ h ↦ Sym2.ext fun w ↦ by simp [← Sym2.mem_toFinset, h])
    (fun S hS ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨a, b, _, rfl⟩ := card_eq_two.mp (mem_linkHypergraph_edges_iff.mp hS).1
  exact ⟨s(a, b), (mem_linkGraph_edgeFinset_iff_toFinset_mem_linkHypergraph G i s(a, b)).mpr
    (by simpa [Sym2.toFinset_mk_eq] using hS), Sym2.toFinset_mk_eq⟩

/-- Link-graph form of the Lagrange eigenequation for a 3-uniform hypergraph `G` (`1 ≤ p`). -/
theorem eigenequation_three {p : ℝ} (hp : 1 ≤ p) {G : UniformHypergraph 3 V} {x : V → ℝ}
    (hx : x ∈ lpSphereNonneg p V) (heig : G.IsPEigenvector p x) {i : V} (hxi : 0 < x i)
    [DecidableRel (G.linkGraph i).Adj] :
    G.pSpectralRadius p * x i ^ (p - 1) =
      ∑ s ∈ (G.linkGraph i).edgeFinset, edgeProd x s.toFinset := by
  rw [eigenequation (by decide) hp hx heig hxi, sum_incEdges_edgeProd_erase_eq_sum_linkGraph]

/-- Vertex-equivalence symmetry on `lpSphereNonneg p V` (`1 ≤ r`, `1 < p`, `G.edges.Nonempty`). -/
theorem lem_equivalent {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : 1 < p) {G : UniformHypergraph r V}
    (hne : G.edges.Nonempty) {u v : V} (huv : G.AreEquivalent u v) {x : V → ℝ}
    (hx : x ∈ lpSphereNonneg p V) (heig : G.IsPEigenvector p x) : x u = x v :=
  G.eq_of_areEquivalent_of_isPEigenvector_nonneg hr hp hne huv hx.1 heig

/-- Signed-sphere vertex-equivalence symmetry (`1 ≤ r`, `1 < p`, `G.edges.Nonempty`). -/
theorem lem_equivalent_abs {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : 1 < p) {G : UniformHypergraph r V}
    (hne : G.edges.Nonempty) {u v : V} (huv : G.AreEquivalent u v) {x : V → ℝ}
    (heig : G.IsPEigenvector p x) : |x u| = |x v| := by
  let y : V → ℝ := fun w ↦ |x w|
  have hy_mem : y ∈ lpSphereNonneg p V := abs_mem_lpSphereNonneg_of_mem_lpSphere heig.1
  exact lem_equivalent hr hp hne huv hy_mem ⟨lpSphereNonneg_subset_lpSphere p V hy_mem,
    le_antisymm (G.polyForm_le_pSpectralRadius (zero_lt_one.trans hp)
      (lpSphereNonneg_subset_lpSphere p V hy_mem))
      (heig.2.symm.trans_le (G.polyForm_le_polyForm_abs x))⟩

end EigenequationAndEquivalence

/-- Counterexample showing signed eigenvectors in `lpSphere p V` need not satisfy `x u = x v` for
equivalent vertices when `p > 1` (`G = balancedTripartite3 3`, `p = 2`). -/
theorem counterexample_lem_equivalent_signed :
    ∃ (G : UniformHypergraph 3 (Fin 3)) (x : Fin 3 → ℝ),
      G = balancedTripartite3 3 ∧ G.IsCancellative ∧ G.edges.Nonempty ∧
      G.AreEquivalent 0 2 ∧ x ∈ lpSphere 2 (Fin 3) ∧
      G.IsPEigenvector 2 x ∧ x 0 ≠ x 2 := by
  let G : UniformHypergraph 3 (Fin 3) := balancedTripartite3 3
  let c : ℝ := ((3 : ℝ)⁻¹).sqrt; let x : Fin 3 → ℝ := ![-c, -c, c]
  have hx0 : x 0 = -c := rfl; have hx1 : x 1 = -c := rfl; have hx2 : x 2 = c := rfl
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hc_sq : c ^ 2 = (3 : ℝ)⁻¹ := Real.sq_sqrt (by norm_num)
  have hG_edges : G.edges = {{0, 1, 2}} := by
    ext e; rw [mem_singleton]; refine ⟨fun he ↦ eq_of_subset_of_card_le
      (fun w _ ↦ by fin_cases w <;> simp) (by rw [G.edge_card e he]; decide), fun h ↦ ?_⟩
    subst h; rw [mem_balancedTripartite3_edges_iff]; decide
  have hx_sphere : x ∈ lpSphere 2 (Fin 3) := by
    rw [mem_lpSphere_iff, Fin.sum_univ_three, hx0, hx1, hx2, abs_neg, abs_of_pos hc_pos,
      Real.rpow_two, hc_sq]; norm_num
  have hpoly : G.polyForm x = c := by
    rw [polyForm_def, hG_edges, sum_singleton, prod_insert (by decide), prod_insert (by decide),
      prod_singleton, hx0, hx1, hx2]; push_cast
    rw [show (3 : ℝ) * (-c * (-c * c)) = 3 * c ^ 2 * c by ring, hc_sq]; ring
  have hrad : G.pSpectralRadius 2 = c := by
    rw [(isCompleteTripartite3_balancedTripartite3 3).pSpectralRadius_eq (by norm_num),
      card_edges_balancedTripartite3, balancedTripartiteCount_def]; norm_num
    rw [← Real.sqrt_eq_rpow, show (27 : ℝ) = 9 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have h3 : Real.sqrt 3 * c = 1 := by dsimp [c]; rw [← Real.sqrt_mul (by norm_num)]; norm_num
    nlinarith [h3, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  refine ⟨G, x, rfl, isCancellative_balancedTripartite3 3,
    by rw [hG_edges]; exact singleton_nonempty _, ?_, hx_sphere,
    ⟨hx_sphere, hpoly.trans hrad.symm⟩, by rw [hx0, hx2]; linarith⟩
  intro e he; rw [hG_edges, mem_singleton] at he ⊢; subst he; decide

/-! ### Subsection 3.1: Link Disjointness, Vertex Switching, and Spectral Extremal Family -/

section SwitchingAndSubsection31
variable {V : Type*} [DecidableEq V]

/-- Adjacent vertices in `G.shadowGraph` of a cancellative 3-graph `G` have edge-disjoint link
graphs `G.linkGraph u` and `G.linkGraph v`. -/
theorem lem_union_triangle_free [Fintype V] {G : UniformHypergraph 3 V} (hG : G.IsCancellative)
    {u v : V} (hadj : G.shadowGraph.Adj u v)
    [DecidableRel (G.linkGraph u).Adj] [DecidableRel (G.linkGraph v).Adj] :
    Disjoint (G.linkGraph u).edgeFinset (G.linkGraph v).edgeFinset := by
  refine Finset.disjoint_left.mpr fun s hsu hsv ↦ ?_
  induction s using Sym2.ind with | _ a b =>
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hsu hsv
  have hua : u ≠ a := fun h ↦ G.not_linkGraph_adj_self_left u b (h ▸ hsu)
  have hub : u ≠ b := fun h ↦ G.not_linkGraph_adj_self_right u a (h ▸ hsu)
  rcases shadowGraph_adj.mp hadj with ⟨huv, e₁, he₁, hsub₁⟩
  refine (isCancellative_iff.mp hG) {u, a, b} hsu.2 {v, a, b} hsv.2 e₁ he₁ (fun hEq ↦ ?_) ?_
  · have hm : u ∈ ({v, a, b} : Finset V) := hEq ▸ by simp
    simp [huv, hua, hub] at hm
  · intro x hx; rcases mem_symmDiff.mp hx with ⟨hxu, hxv⟩ | ⟨hxv, hxu⟩ <;>
      simp only [mem_insert, mem_singleton] at hxu hxv
    · rcases hxu with rfl | rfl | rfl <;> [exact hsub₁ (by simp); tauto; tauto]
    · rcases hxv with rfl | rfl | rfl <;> [exact hsub₁ (by simp); tauto; tauto]

/-- The vertex-switching 3-graph `T_v^u(G)`: deletes hyperedges incident to `v` and copies each
`e ∈ G.incEdges u \ G.incEdges v` onto `v` as `insert v (e.erase u)`. -/
def transferHypergraph (G : UniformHypergraph 3 V) (v u : V) : UniformHypergraph 3 V where
  edges := (G.edges \ G.incEdges v) ∪
    (G.incEdges u \ G.incEdges v).image fun e ↦ insert v (e.erase u)
  edge_card e' he' := by
    rcases mem_union.mp he' with hkeep | hcopy
    · exact G.edge_card e' (mem_sdiff.mp hkeep).1
    · rcases mem_image.mp hcopy with ⟨e, he, rfl⟩
      rcases mem_sdiff.mp he with ⟨heu, hev⟩; rcases mem_incEdges_iff.mp heu with ⟨heG, hue⟩
      have hv_er : v ∉ e.erase u := fun hv ↦
        hev (mem_incEdges_iff.mpr ⟨heG, mem_of_mem_erase hv⟩)
      rw [card_insert_of_notMem hv_er, card_erase_of_mem hue, G.edge_card e heG]
/-- Definitional formula for `(transferHypergraph G v u).edges`. -/
theorem transferHypergraph_edges_def (G : UniformHypergraph 3 V) (v u : V) :
    (transferHypergraph G v u).edges =
      (G.edges \ G.incEdges v) ∪
        (G.incEdges u \ G.incEdges v).image fun e ↦ insert v (e.erase u) := by rfl

/-- Membership characterization for `(transferHypergraph G v u).edges` for all `v, u : V`. -/
@[simp, grind =]
theorem mem_transferHypergraph_edges_iff {G : UniformHypergraph 3 V} {v u : V} {e : Finset V} :
    e ∈ (transferHypergraph G v u).edges ↔
      (e ∈ G.edges ∧ v ∉ e) ∨ (v ∈ e ∧ u ∉ e ∧ insert u (e.erase v) ∈ G.edges) := by
  rw [transferHypergraph_edges_def, mem_union, mem_sdiff, mem_incEdges_iff, mem_image]
  refine ⟨?_, ?_⟩
  · rintro (⟨heG, hnv⟩ | ⟨f, hf, rfl⟩)
    · exact Or.inl ⟨heG, fun hv ↦ hnv ⟨heG, hv⟩⟩
    · rcases mem_sdiff.mp hf with ⟨hfu, hnfv⟩; rcases mem_incEdges_iff.mp hfu with ⟨hfG, huf⟩
      have hvf : v ∉ f := fun hv ↦ hnfv (mem_incEdges_iff.mpr ⟨hfG, hv⟩)
      refine Or.inr ⟨mem_insert_self v _, fun hu_mem ↦ ?_, ?_⟩
      · rcases mem_insert.mp hu_mem with rfl | hu_er
        exacts [hvf huf, notMem_erase u f hu_er]
      · rw [erase_insert fun hv ↦ hvf (mem_of_mem_erase hv), insert_erase huf]; exact hfG
  · rintro (⟨heG, hv⟩ | ⟨hve, hue, hins⟩)
    · exact Or.inl ⟨heG, fun ⟨_, hv'⟩ ↦ hv hv'⟩
    · refine Or.inr ⟨insert u (e.erase v), mem_sdiff.mpr
        ⟨mem_incEdges_iff.mpr ⟨hins, mem_insert_self u _⟩, ?_⟩,
        by rw [erase_insert fun hu ↦ hue (mem_of_mem_erase hu), insert_erase hve]⟩
      rw [mem_incEdges_iff]; rintro ⟨_, hv_ins⟩
      rcases mem_insert.mp hv_ins with rfl | hv_er
      exacts [hue hve, notMem_erase v e hv_er]

/-- When `v = u`, `transferHypergraph G v v` deletes all hyperedges containing `v`. -/
theorem transferHypergraph_self_edges (G : UniformHypergraph 3 V) (v : V) :
    (transferHypergraph G v v).edges = G.edges.filter (v ∉ ·) := by
  ext e; simp only [mem_transferHypergraph_edges_iff, mem_filter]; tauto

private lemma not_both_mem_transfer {G : UniformHypergraph 3 V} {v u : V} {e : Finset V}
    (he : e ∈ (transferHypergraph G v u).edges) : ¬ (v ∈ e ∧ u ∈ e) := by
  rcases mem_transferHypergraph_edges_iff.mp he with ⟨_, hv⟩ | ⟨_, hu, _⟩ <;> tauto

/-- In `transferHypergraph G v u`, `v` and `u` are non-adjacent in `shadowGraph`. -/
theorem not_shadowGraph_adj_transferHypergraph (G : UniformHypergraph 3 V) (v u : V) :
    ¬ (transferHypergraph G v u).shadowGraph.Adj v u := by
  rw [shadowGraph_adj]; rintro ⟨_, e, he, hsub⟩
  exact not_both_mem_transfer he ⟨hsub (by simp), hsub (by simp)⟩

/-- When `v ≠ u` and `¬ G.shadowGraph.Adj v u`, `(transferHypergraph G v u).linkGraph v =
G.linkGraph u`. -/
theorem linkGraph_transferHypergraph_left {G : UniformHypergraph 3 V} {v u : V} (hvu : v ≠ u)
    (hnadj : ¬ G.shadowGraph.Adj v u) :
    (transferHypergraph G v u).linkGraph v = G.linkGraph u := by
  ext a b; refine ⟨fun h ↦ ?_, fun ⟨hab, heu⟩ ↦ ?_⟩
  · have hva : v ≠ a := fun hv ↦
      (transferHypergraph G v u).not_linkGraph_adj_self_left v b (hv ▸ h)
    have hvb : v ≠ b := fun hv ↦
      (transferHypergraph G v u).not_linkGraph_adj_self_right v a (hv ▸ h)
    rcases linkGraph_adj.mp h with ⟨hab, hmem⟩
    rcases mem_transferHypergraph_edges_iff.mp hmem with ⟨_, hv⟩ | ⟨_, _, hins⟩
    · exact absurd (by simp : v ∈ ({v, a, b} : Finset V)) hv
    · rw [erase_insert (by simp [hva, hvb])] at hins; exact ⟨hab, hins⟩
  · have hadj_u : (G.linkGraph u).Adj a b := ⟨hab, heu⟩
    have hua : u ≠ a := fun h ↦ G.not_linkGraph_adj_self_left u b (h ▸ hadj_u)
    have hub : u ≠ b := fun h ↦ G.not_linkGraph_adj_self_right u a (h ▸ hadj_u)
    have hv_uab : v ∉ ({u, a, b} : Finset V) := fun hv ↦
      hnadj (shadowGraph_adj.mpr ⟨hvu, {u, a, b}, heu, fun w hw ↦ by
        rcases mem_insert.mp hw with rfl | hw'
        · exact hv
        · rw [mem_singleton.mp hw']; simp⟩)
    exact linkGraph_adj.mpr ⟨hab, mem_transferHypergraph_edges_iff.mpr
      (Or.inr ⟨by simp, by simp [hvu.symm, hua, hub],
        by rwa [erase_insert fun hv ↦ hv_uab (mem_insert_of_mem hv)]⟩)⟩

/-- When `v ≠ u` and `¬ G.shadowGraph.Adj v u`, `(transferHypergraph G v u).linkGraph u =
G.linkGraph u`. -/
theorem linkGraph_transferHypergraph_right {G : UniformHypergraph 3 V} {v u : V} (hvu : v ≠ u)
    (hnadj : ¬ G.shadowGraph.Adj v u) :
    (transferHypergraph G v u).linkGraph u = G.linkGraph u := by
  ext a b; rw [linkGraph_adj, linkGraph_adj, mem_transferHypergraph_edges_iff]
  refine ⟨fun ⟨hab, hmem⟩ ↦ ⟨hab, ?_⟩, fun ⟨hab, heu⟩ ↦ ⟨hab, Or.inl ⟨heu, ?_⟩⟩⟩
  · rcases hmem with ⟨heG, _⟩ | ⟨_, hu, _⟩
    exacts [heG, absurd (by simp : u ∈ ({u, a, b} : Finset V)) hu]
  · exact fun hv ↦ hnadj (shadowGraph_adj.mpr ⟨hvu, {u, a, b}, heu, fun w hw ↦ by
      rcases mem_insert.mp hw with rfl | hw'
      · exact hv
      · rw [mem_singleton.mp hw']; simp⟩)

/-- When `v ≠ u` and `¬ G.shadowGraph.Adj v u`, `v` and `u` share the same link graph in
`transferHypergraph G v u`. -/
theorem linkGraph_transferHypergraph_eq {G : UniformHypergraph 3 V} {v u : V} (hvu : v ≠ u)
    (hnadj : ¬ G.shadowGraph.Adj v u) :
    (transferHypergraph G v u).linkGraph v = (transferHypergraph G v u).linkGraph u := by
  rw [linkGraph_transferHypergraph_left hvu hnadj, linkGraph_transferHypergraph_right hvu hnadj]

private lemma linkGraph_adj_transfer_left {G : UniformHypergraph 3 V}
    {v u x y b : V} (hxv : x ≠ v) (hyv : y ≠ v) (hxy : G.linkGraph x = G.linkGraph y)
    (hvb : v ≠ b) (hu_not : u ∉ ({x, v, b} : Finset V))
    (hins : insert u (({x, v, b} : Finset V).erase v) ∈ G.edges) :
    ((transferHypergraph G v u).linkGraph y).Adj v b := by
  have hvu : v ≠ u := fun h ↦ hu_not (by simp [h])
  have hub : u ≠ b := fun h ↦ hu_not (by simp [h])
  rw [show ({x, v, b} : Finset V) = insert v {x, b} by ext w; simp; tauto,
    erase_insert (by simp [hxv.symm, hvb])] at hins
  have hy_ub : (G.linkGraph y).Adj u b :=
    hxy ▸ ⟨hub, by convert hins using 1; ext w; simp; tauto⟩
  have hyu : y ≠ u := fun h ↦ G.not_linkGraph_adj_self_left y b (h ▸ hy_ub)
  refine linkGraph_adj.mpr ⟨hvb, mem_transferHypergraph_edges_iff.mpr (Or.inr
    ⟨by simp, by simp [hyu.symm, hvu.symm, hub], ?_⟩)⟩
  rw [show ({y, v, b} : Finset V) = insert v {y, b} by ext w; simp; tauto,
    erase_insert (by simp [hyv.symm, hvb])]
  convert hy_ub.2 using 1; ext w; simp; tauto

private lemma linkGraph_adj_transfer_imp {G : UniformHypergraph 3 V}
    {v u x y a b : V} (hxv : x ≠ v) (hyv : y ≠ v) (hxy : G.linkGraph x = G.linkGraph y)
    (hab : ((transferHypergraph G v u).linkGraph x).Adj a b) :
    ((transferHypergraph G v u).linkGraph y).Adj a b := by
  rcases linkGraph_adj.mp hab with ⟨hne_ab, hmem⟩
  rcases mem_transferHypergraph_edges_iff.mp hmem with ⟨heG, hv_not⟩ | ⟨hv_in, hu_not, hins⟩
  · have hy_adj : (G.linkGraph y).Adj a b := hxy ▸ ⟨hne_ab, heG⟩
    refine linkGraph_adj.mpr ⟨hne_ab, ?_⟩
    refine mem_transferHypergraph_edges_iff.mpr (Or.inl ⟨hy_adj.2, ?_⟩)
    simp only [mem_insert, mem_singleton] at hv_not ⊢; push Not at hv_not ⊢
    exact ⟨hyv.symm, hv_not.2⟩
  · simp only [mem_insert, mem_singleton] at hv_in; rcases hv_in with rfl | rfl | rfl
    · exact absurd rfl hxv
    · exact linkGraph_adj_transfer_left hxv hyv hxy hne_ab hu_not hins
    · rw [show ({x, a, v} : Finset V) = {x, v, a} by ext w; simp; tauto] at hu_not hins
      exact (linkGraph_adj_transfer_left hxv hyv hxy hne_ab.symm hu_not hins).symm

/-- Preservation of equal link graphs under `transferHypergraph G v u` for `x ≠ v` and `y ≠ v`. -/
theorem linkGraph_eq_transferHypergraph_of_linkGraph_eq {G : UniformHypergraph 3 V}
    {v u x y : V} (hxv : x ≠ v) (hyv : y ≠ v) (hxy : G.linkGraph x = G.linkGraph y) :
    (transferHypergraph G v u).linkGraph x = (transferHypergraph G v u).linkGraph y := by
  ext a b; exact ⟨linkGraph_adj_transfer_imp hxv hyv hxy,
    linkGraph_adj_transfer_imp hyv hxv hxy.symm⟩

/-- When `v ≠ u` and `¬ G.shadowGraph.Adj v u`, `G.incEdges u \ G.incEdges v = G.incEdges u`. -/
theorem sdiff_incEdges_eq_of_not_adj {r : ℕ} {G : UniformHypergraph r V} {v u : V} (hvu : v ≠ u)
    (hnadj : ¬ G.shadowGraph.Adj v u) : G.incEdges u \ G.incEdges v = G.incEdges u := by
  rw [Finset.sdiff_eq_self_iff_disjoint]
  refine Finset.disjoint_left.mpr fun e heu hev ↦ hnadj ?_
  exact shadowGraph_adj.mpr ⟨hvu, e, (mem_incEdges_iff.mp heu).1, fun w hw ↦ by
    rcases mem_insert.mp hw with rfl | hw'
    · exact (mem_incEdges_iff.mp hev).2
    · rw [mem_singleton.mp hw']; exact (mem_incEdges_iff.mp heu).2⟩

/-- Polynomial-form identity for `transferHypergraph G v u`. -/
theorem polyForm_transferHypergraph (G : UniformHypergraph 3 V) (v u : V) (x : V → ℝ) :
    (transferHypergraph G v u).polyForm x =
      G.polyForm x - 3 * (∑ e ∈ G.incEdges v, edgeProd x e) +
        3 * (∑ e ∈ G.incEdges u \ G.incEdges v, edgeProd x (e.erase u) * x v) := by
  set A := G.edges \ G.incEdges v
  set B := (G.incEdges u \ G.incEdges v).image fun e ↦ insert v (e.erase u)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun e heA heB ↦ by
    rcases mem_image.mp heB with ⟨_, _, rfl⟩
    exact (mem_sdiff.mp heA).2 (mem_incEdges_iff.mpr ⟨(mem_sdiff.mp heA).1, mem_insert_self v _⟩)
  have hsumA : ∑ e ∈ A, edgeProd x e =
      (∑ e ∈ G.edges, edgeProd x e) - ∑ e ∈ G.incEdges v, edgeProd x e := by
    linarith [sum_sdiff_eq_sub (fun e he ↦ (mem_incEdges_iff.mp he).1 : G.incEdges v ⊆ G.edges)
      (f := edgeProd x)]
  have hsumB : ∑ e' ∈ B, edgeProd x e' =
      ∑ e ∈ G.incEdges u \ G.incEdges v, edgeProd x (e.erase u) * x v := by
    rw [sum_image]
    · refine sum_congr rfl fun e he ↦ ?_; rcases mem_sdiff.mp he with ⟨heu, hev⟩
      have hv_er : v ∉ e.erase u := fun hv ↦
        hev (mem_incEdges_iff.mpr ⟨(mem_incEdges_iff.mp heu).1, mem_of_mem_erase hv⟩)
      simp only [edgeProd_apply, prod_insert hv_er]; ring
    · intro e₁ he₁ e₂ he₂ hEq
      rcases mem_sdiff.mp he₁ with ⟨he₁u, he₁v⟩; rcases mem_sdiff.mp he₂ with ⟨he₂u, he₂v⟩
      have hv₁ : v ∉ e₁.erase u := fun hv ↦
        he₁v (mem_incEdges_iff.mpr ⟨(mem_incEdges_iff.mp he₁u).1, mem_of_mem_erase hv⟩)
      have hv₂ : v ∉ e₂.erase u := fun hv ↦
        he₂v (mem_incEdges_iff.mpr ⟨(mem_incEdges_iff.mp he₂u).1, mem_of_mem_erase hv⟩)
      have her : e₁.erase u = e₂.erase u := by
        have := congrArg (·.erase v) hEq; rwa [erase_insert hv₁, erase_insert hv₂] at this
      rw [← insert_erase (mem_incEdges_iff.mp he₁u).2,
        ← insert_erase (mem_incEdges_iff.mp he₂u).2, her]
  rw [polyForm_eq_sum_edgeProd, polyForm_eq_sum_edgeProd, transferHypergraph_edges_def,
    sum_union hdisj, hsumA, hsumB]; ring

/-- Simplified polynomial-form identity for `transferHypergraph G v u` when `v ≠ u` and
`¬ G.shadowGraph.Adj v u`. -/
theorem polyForm_transferHypergraph_of_not_adj (G : UniformHypergraph 3 V) {v u : V}
    (hvu : v ≠ u) (hnadj : ¬ G.shadowGraph.Adj v u) (x : V → ℝ) :
    (transferHypergraph G v u).polyForm x =
      G.polyForm x - 3 * (∑ e ∈ G.incEdges v, edgeProd x e) +
        3 * (∑ e ∈ G.incEdges u, edgeProd x (e.erase u) * x v) := by
  rw [polyForm_transferHypergraph, sdiff_incEdges_eq_of_not_adj hvu hnadj]

/-- Vertex switching preserves cancellativity for all `v, u : V`. -/
theorem lem_transfer_cancellative {G : UniformHypergraph 3 V} (hG : G.IsCancellative)
    (v u : V) : (transferHypergraph G v u).IsCancellative := by
  rw [isCancellative_iff]; intro e₁ he₁ e₂ he₂ e₃ he₃ hne hsub
  let π : V → V := fun w ↦ if w = v then u else w
  have himg_eq : ∀ {e : Finset V}, e ∈ (transferHypergraph G v u).edges →
      e.image π = if v ∈ e then insert u (e.erase v) else e := fun {e} _ ↦ by
    by_cases hve : v ∈ e
    · simp only [hve, ↓reduceIte]; conv_lhs => rw [← insert_erase hve, image_insert]
      have hid : (e.erase v).image π = e.erase v :=
        (image_congr fun w hw ↦ by simp [π, (mem_erase.mp hw).1]).trans image_id
      simp [π, hid]
    · simp only [hve, ↓reduceIte]
      exact (image_congr fun w hw ↦ by simp [π, show w ≠ v from fun h ↦ hve (h ▸ hw)]).trans
        image_id
  have himg_mem : ∀ {e : Finset V}, e ∈ (transferHypergraph G v u).edges →
      e.image π ∈ G.edges := fun {e} he ↦ by
    rw [himg_eq he]
    rcases mem_transferHypergraph_edges_iff.mp he with ⟨heG, hv⟩ | ⟨hv, _, hins⟩ <;> simp [*]
  have hsub' : (e₁.image π) ∆ (e₂.image π) ⊆ e₃.image π := fun z hz ↦ by
    rcases mem_symmDiff.mp hz with ⟨hz₁, hz₂⟩ | ⟨hz₂, hz₁⟩
    · rcases mem_image.mp hz₁ with ⟨w, hw₁, rfl⟩
      exact mem_image_of_mem π (hsub (mem_symmDiff.mpr
        (Or.inl ⟨hw₁, fun hw ↦ hz₂ (mem_image_of_mem π hw)⟩)))
    · rcases mem_image.mp hz₂ with ⟨w, hw₂, rfl⟩
      exact mem_image_of_mem π (hsub (mem_symmDiff.mpr
        (Or.inr ⟨hw₂, fun hw ↦ hz₁ (mem_image_of_mem π hw)⟩)))
  have hmixed : ∀ {a b : Finset V}, a ∈ (transferHypergraph G v u).edges → v ∈ a → v ∉ b →
      a ∆ b ⊆ e₃ → insert u (a.erase v) = b → False := fun {a b} ha hva hvb hab hEq ↦
    not_both_mem_transfer he₃
      ⟨hab (mem_symmDiff.mpr (Or.inl ⟨hva, hvb⟩)),
        hab (mem_symmDiff.mpr (Or.inr ⟨hEq ▸ mem_insert_self u _,
          fun hu ↦ not_both_mem_transfer ha ⟨hva, hu⟩⟩))⟩
  have hne' : e₁.image π ≠ e₂.image π := fun hEq ↦ by
    rw [himg_eq he₁, himg_eq he₂] at hEq
    by_cases hv₁ : v ∈ e₁ <;> by_cases hv₂ : v ∈ e₂ <;> simp only [hv₁, hv₂, ↓reduceIte] at hEq
    · have hu₁ : u ∉ e₁.erase v := fun hu ↦ not_both_mem_transfer he₁ ⟨hv₁, mem_of_mem_erase hu⟩
      have hu₂ : u ∉ e₂.erase v := fun hu ↦ not_both_mem_transfer he₂ ⟨hv₂, mem_of_mem_erase hu⟩
      have her : e₁.erase v = e₂.erase v := by
        have := congrArg (·.erase u) hEq; rwa [erase_insert hu₁, erase_insert hu₂] at this
      exact hne (by rw [← insert_erase hv₁, ← insert_erase hv₂, her])
    · exact hmixed he₁ hv₁ hv₂ hsub hEq
    · exact hmixed he₂ hv₂ hv₁ (symmDiff_comm e₂ e₁ ▸ hsub) hEq.symm
    · exact hne hEq
  exact (isCancellative_iff.mp hG) (e₁.image π) (himg_mem he₁) (e₂.image π) (himg_mem he₂)
    (e₃.image π) (himg_mem he₃) hne' hsub'

/-- Exact `p`-spectral radius formula for complete 3-partite 3-graphs (`1 < p`). -/
theorem lem_complete_tripartite_pSpectralRadius {p : ℝ} (hp : 1 < p) [Fintype V]
    {G : UniformHypergraph 3 V} (hG : G.IsCompleteTripartite3) :
    G.pSpectralRadius p = ((27 : ℝ) * (#G.edges : ℝ)) ^ (1 - 1 / p) / 9 :=
  hG.pSpectralRadius_eq hp

end SwitchingAndSubsection31

/-- Exact `p`-spectral radius of `balancedTripartite3 n` (`1 < p`). -/
theorem pSpectralRadius_balancedTripartite3 {p : ℝ} (hp : 1 < p) (n : ℕ) :
    (balancedTripartite3 n).pSpectralRadius p =
      ((27 : ℝ) * (balancedTripartiteCount n : ℝ)) ^ (1 - 1 / p) / 9 := by
  rw [lem_complete_tripartite_pSpectralRadius hp (isCompleteTripartite3_balancedTripartite3 n),
    card_edges_balancedTripartite3]

/-- The spectral extremal family `Ex_{sp}(n, {F_4, F_5})` of cancellative 3-graphs on `Fin n`
maximizing `pSpectralRadius p`. -/
def spectralExtremalCancellative (p : ℝ) (n : ℕ) : Set (UniformHypergraph 3 (Fin n)) :=
  {G | G.IsCancellative ∧
    ∀ H : UniformHypergraph 3 (Fin n), H.IsCancellative →
      H.pSpectralRadius p ≤ G.pSpectralRadius p}
/-- Definitional unfolding of `spectralExtremalCancellative`. -/
theorem spectralExtremalCancellative_def (p : ℝ) (n : ℕ) :
    spectralExtremalCancellative p n =
      {G | G.IsCancellative ∧
        ∀ H : UniformHypergraph 3 (Fin n), H.IsCancellative →
          H.pSpectralRadius p ≤ G.pSpectralRadius p} := by rfl
/-- Membership characterization for `spectralExtremalCancellative p n`. -/
@[simp, grind =] theorem mem_spectralExtremalCancellative_iff {p : ℝ} {n : ℕ}
    {G : UniformHypergraph 3 (Fin n)} :
    G ∈ spectralExtremalCancellative p n ↔
      G.IsCancellative ∧
        ∀ H : UniformHypergraph 3 (Fin n), H.IsCancellative →
          H.pSpectralRadius p ≤ G.pSpectralRadius p := by rfl

/-- The spectral extremal family `spectralExtremalCancellative p n` is nonempty for all `p, n`. -/
theorem exists_mem_spectralExtremalCancellative (p : ℝ) (n : ℕ) :
    (spectralExtremalCancellative p n).Nonempty := by
  have : Finite (UniformHypergraph 3 (Fin n)) :=
    Finite.of_injective (fun H : UniformHypergraph 3 (Fin n) ↦ H.edges) fun _ _ ↦
      UniformHypergraph.ext
  let C : Set (UniformHypergraph 3 (Fin n)) := {H | H.IsCancellative}
  have hC_fin : C.Finite := Set.toFinite C
  obtain ⟨G, hGC, hmax⟩ := hC_fin.toFinset.exists_max_image (fun H ↦ H.pSpectralRadius p)
    (hC_fin.toFinset_nonempty.mpr ⟨balancedTripartite3 n, isCancellative_balancedTripartite3 n⟩)
  exact ⟨G, mem_spectralExtremalCancellative_iff.mpr
    ⟨hC_fin.mem_toFinset.mp hGC, fun H hHC ↦ hmax H (hC_fin.mem_toFinset.mpr hHC)⟩⟩

end Papers.arxiv_2207_03271
