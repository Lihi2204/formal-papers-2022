module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Michael Krivelevich, Wojciech
   Samotij, "Largest subgraph from a hereditary property in a random graph", arXiv:2210.12754,
   https://arxiv.org/abs/2210.12754, DOI: https://doi.org/10.1016/j.disc.2023.113480. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Probability.ConditionalProbability

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import PaperLib.Probability.Concentration.BoundedDifferences
import PaperLib.Probability.Percolation.BernoulliProduct
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Independence.Integration
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Edge-Induced Subgraph Copy Concentration and Double-Counting API

This module formalizes **Lemma 2.4** (`\label{l23}`, `exher8.tex` lines 237–269) of Alon,
Krivelevich, and Samotij, *"Largest subgraph from a hereditary property in a random graph"*
(`arXiv:2210.12754`), together with the deterministic induced-copy double-counting identities
invoked in equations `(2)`–`(4)` (`\eqref{e22}`–`\eqref{e24}`, `exher8.tex` lines 276–309):

1. **Induced copy carriers and deterministic double-counting**:
   `inducedSubgraphCopies`, `inducedCopyCount`, `inducedCopyCountThrough`, global edge-incidence
   double-counting `sum_inducedCopyCountThrough_eq_mul`, subgraph edge-incidence double-counting
   `sum_subgraph_inducedCopyCountThrough_eq`, and induced-subgraph restriction identities
   `induce_verts_le_coe_of_le_of_isInduced`, `ncard_edgeSet_induce_verts_eq_inter`, and
   `inducedSubgraph_inter_iso_induce`.
2. **Conditional expectation given a fixed edge**:
   `expectedInducedCopiesGivenEdge` and edge-symmetric `expectedInducedCopiesThrough`,
   unconditional `G ⊔ fromEdgeSet {e}` expectation formula
   `expectedInducedCopiesGivenEdge_eq_integral_sup`, permutation symmetry
   `expectedInducedCopiesGivenEdge_eq`, and strict positivity
   `expectedInducedCopiesThrough_pos_of_edgeSet_nonempty`.
3. **Lemma 2.4 (`tendsto_binomialRandom_inducedCopyCountThrough`)**:
   via McDiarmid's bounded-differences inequality over edge-indicator product coordinates and a
   union bound over all potential edges of `SimpleGraph (Fin n)`, with high probability every edge
   of `G(Fin n, p)` lies in between `(1 - ε) μ` and `(1 + ε) μ` induced copies of `H`.
-/

public section

namespace Papers.arxiv_2210_12754

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset ProbabilityTheory SimpleGraph

/-! ### 1. Induced Copy Carriers and Deterministic Double-Counting Identities -/

/-- Collection of induced subgraphs of `G` isomorphic to `H` (`\mathcal{H}` in
`exher8.tex:276`). -/
noncomputable def inducedSubgraphCopies {V W : Type*} [Fintype V] (G : SimpleGraph V)
    (H : SimpleGraph W) : Finset G.Subgraph := by
  classical
  exact Finset.univ.filter fun G' : G.Subgraph ↦ G'.IsInduced ∧ Nonempty (H ≃g G'.coe)

/-- Definitional unfolding of `inducedSubgraphCopies`. -/
theorem inducedSubgraphCopies_def {V W : Type*} [Fintype V] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    inducedSubgraphCopies G H =
      (by classical exact Finset.univ.filter fun G' : G.Subgraph ↦
        G'.IsInduced ∧ Nonempty (H ≃g G'.coe)) := by
  rfl

/-- Membership in `inducedSubgraphCopies G H` iff `G'` is induced in `G` and `H ≃g G'.coe`. -/
@[simp, grind =]
theorem mem_inducedSubgraphCopies {V W : Type*} [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph W} {G' : G.Subgraph} :
    G' ∈ inducedSubgraphCopies G H ↔ G'.IsInduced ∧ Nonempty (H ≃g G'.coe) := by
  classical
  simp [inducedSubgraphCopies]

/-- Total number of induced copies of `H` in `G` (`|\mathcal{H}|` in `exher8.tex:276`). -/
noncomputable def inducedCopyCount {V W : Type*} [Fintype V] (G : SimpleGraph V)
    (H : SimpleGraph W) : ℕ :=
  #(inducedSubgraphCopies G H)

/-- Definitional unfolding of `inducedCopyCount`. -/
theorem inducedCopyCount_def {V W : Type*} [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W) :
    inducedCopyCount G H = #(inducedSubgraphCopies G H) := by
  rfl

/-- Number of induced copies of `H` in `G` whose edge set contains `e` (`X_e` in
`exher8.tex:250`). -/
noncomputable def inducedCopyCountThrough {V W : Type*} [Fintype V] (G : SimpleGraph V)
    (H : SimpleGraph W) (e : Sym2 V) : ℕ := by
  classical
  exact #((inducedSubgraphCopies G H).filter fun G' ↦ e ∈ G'.edgeSet)

/-- Definitional unfolding of `inducedCopyCountThrough`. -/
theorem inducedCopyCountThrough_def {V W : Type*} [Fintype V] (G : SimpleGraph V)
    (H : SimpleGraph W) (e : Sym2 V) :
    inducedCopyCountThrough G H e =
      (by classical exact #((inducedSubgraphCopies G H).filter fun G' ↦ e ∈ G'.edgeSet)) := by
  rfl

private lemma ncard_edgeSet_eq_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) : G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
  have himg : Sym2.map φ '' G₁.edgeSet = G₂.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    constructor
    · rintro ⟨d, hd, hmap⟩
      induction d using Sym2.ind with | _ a b =>
      have hab : G₂.Adj (φ a) (φ b) := φ.map_rel_iff.mpr hd
      have heq : s(φ a, φ b) = s(u, v) := hmap
      rw [← heq]
      exact hab
    · intro huv
      refine ⟨s(φ.symm u, φ.symm v), ?_, by simp⟩
      exact φ.symm.map_rel_iff.mpr huv
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective φ.injective)]

private lemma ncard_edgeSet_subgraph_coe {V : Type*} {G : SimpleGraph V} (G' : G.Subgraph) :
    G'.coe.edgeSet.ncard = G'.edgeSet.ncard := by
  rw [← G'.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

/-- Summing `inducedCopyCountThrough G H e` over all edges `e ∈ G.edgeFinset` counts each induced
copy of `H` in `G` with multiplicity `H.edgeSet.ncard` (used in `\eqref{e24}`,
`exher8.tex:306-309`). -/
theorem sum_inducedCopyCountThrough_eq_mul {V W : Type*} [Fintype V] [Finite W]
    (G : SimpleGraph V) [Fintype G.edgeSet] (H : SimpleGraph W) :
    (∑ e ∈ G.edgeFinset, inducedCopyCountThrough G H e) =
      inducedCopyCount G H * H.edgeSet.ncard := by
  classical
  have hWfin : H.edgeSet.Finite := Set.toFinite H.edgeSet
  have hfun : ∀ e : Sym2 V, inducedCopyCountThrough G H e =
      ∑ G' ∈ inducedSubgraphCopies G H, if e ∈ G'.edgeSet then 1 else 0 := fun e ↦ by
    rw [inducedCopyCountThrough_def, Finset.card_filter]
  simp_rw [hfun]
  rw [Finset.sum_comm]
  have hinner : ∀ G' ∈ inducedSubgraphCopies G H,
      (∑ e ∈ G.edgeFinset, if e ∈ G'.edgeSet then 1 else 0) = H.edgeSet.ncard := by
    intro G' hG'
    obtain ⟨_, ⟨φ⟩⟩ := mem_inducedSubgraphCopies.mp hG'
    rw [← Finset.card_filter]
    have hcoe : ((G.edgeFinset.filter (· ∈ G'.edgeSet) : Finset (Sym2 V)) : Set (Sym2 V)) =
        G'.edgeSet := by
      ext e
      simp only [Finset.mem_coe, Finset.mem_filter, mem_edgeFinset, and_iff_right_iff_imp]
      exact fun he ↦ G'.edgeSet_subset he
    rw [← Set.ncard_coe_finset, hcoe, ← ncard_edgeSet_subgraph_coe G',
      ← ncard_edgeSet_eq_of_iso φ, Set.ncard_eq_toFinset_card _ hWfin,
      ← Set.ncard_eq_toFinset_card _ hWfin]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, inducedCopyCount_def]

/-- Double-counting the incidence set `S = {(e, H_i) | e ∈ E(G') ∩ E(H_i)}` for any subgraph
`G' ≤ G` (`\eqref{e22}`–`\eqref{e23}`, `exher8.tex:283-303`). -/
theorem sum_subgraph_inducedCopyCountThrough_eq {V W : Type*} [Fintype V]
    (G G' : SimpleGraph V) [Fintype G'.edgeSet] (hG' : G' ≤ G) (H : SimpleGraph W) :
    (∑ e ∈ G'.edgeFinset, inducedCopyCountThrough G H e) =
      ∑ H_i ∈ inducedSubgraphCopies G H, (G'.edgeSet ∩ H_i.edgeSet).ncard := by
  classical
  have hfun : ∀ e : Sym2 V, inducedCopyCountThrough G H e =
      ∑ H_i ∈ inducedSubgraphCopies G H, if e ∈ H_i.edgeSet then 1 else 0 := fun e ↦ by
    rw [inducedCopyCountThrough_def, Finset.card_filter]
  simp_rw [hfun]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H_i _ ↦ ?_
  rw [← Finset.card_filter]
  have hsub : G'.edgeSet ∩ H_i.edgeSet ⊆ G.edgeSet :=
    Set.inter_subset_left.trans (SimpleGraph.edgeSet_mono hG')
  have hfin : (G'.edgeSet ∩ H_i.edgeSet).Finite := (Set.toFinite G.edgeSet).subset hsub
  have hcoe : ((G'.edgeFinset.filter (· ∈ H_i.edgeSet) : Finset (Sym2 V)) : Set (Sym2 V)) =
      G'.edgeSet ∩ H_i.edgeSet := by
    ext e
    simp [mem_edgeFinset]
  rw [← Set.ncard_coe_finset, hcoe, Set.ncard_eq_toFinset_card _ hfin,
    ← Set.ncard_eq_toFinset_card _ hfin]

/-- For `G' ≤ G` and an induced subgraph `H_i` of `G`, the induced graph `G'.induce H_i.verts` is
a spanning subgraph of `H_i.coe` (`exher8.tex:298-303`). -/
theorem induce_verts_le_coe_of_le_of_isInduced {V : Type*} {G G' : SimpleGraph V}
    (hG' : G' ≤ G) {H_i : G.Subgraph} (hHi : H_i.IsInduced) :
    G'.induce H_i.verts ≤ H_i.coe :=
  fun u v huv ↦ hHi u.2 v.2 (hG' huv)

/-- For `G' ≤ G` and an induced subgraph `H_i` of `G`, the edge count of `G'.induce H_i.verts`
equals `(G'.edgeSet ∩ H_i.edgeSet).ncard` (`exher8.tex:298-303`). -/
theorem ncard_edgeSet_induce_verts_eq_inter {V : Type*} {G G' : SimpleGraph V}
    (hG' : G' ≤ G) {H_i : G.Subgraph} (hHi : H_i.IsInduced) :
    (G'.induce H_i.verts).edgeSet.ncard = (G'.edgeSet ∩ H_i.edgeSet).ncard := by
  have himg : Sym2.map ((↑) : H_i.verts → V) '' (G'.induce H_i.verts).edgeSet =
      G'.edgeSet ∩ H_i.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    constructor
    · rintro ⟨d, hd, hmap⟩
      induction d using Sym2.ind with | _ a b =>
      have hab : G'.Adj a.1 b.1 := hd
      have hHi_ab : H_i.Adj a.1 b.1 := hHi a.2 b.2 (hG' hab)
      have heq : s(a.1, b.1) = s(u, v) := hmap
      rw [← heq]
      exact ⟨hab, hHi_ab⟩
    · rintro ⟨hG'uv, hHi_uv⟩
      have hu : u ∈ H_i.verts := H_i.edge_vert hHi_uv
      have hv : v ∈ H_i.verts := H_i.edge_vert hHi_uv.symm
      exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hG'uv, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

/-- Existential packaging of `induce_verts_le_coe_of_le_of_isInduced` and
`ncard_edgeSet_induce_verts_eq_inter`: `(V(H_i), E(G') ∩ E(H_i))` is a subgraph of `H_i.coe`
isomorphic to the induced subgraph `G'.induce H_i.verts` (`exher8.tex:298-303`). -/
theorem inducedSubgraph_inter_iso_induce {V : Type*} {G G' : SimpleGraph V}
    (hG' : G' ≤ G) {H_i : G.Subgraph} (hHi : H_i.IsInduced) :
    ∃ K : SimpleGraph H_i.verts,
      K ≤ H_i.coe ∧ Nonempty (K ≃g G'.induce H_i.verts) ∧
        K.edgeSet.ncard = (G'.edgeSet ∩ H_i.edgeSet).ncard :=
  ⟨G'.induce H_i.verts, induce_verts_le_coe_of_le_of_isInduced hG' hHi,
    ⟨SimpleGraph.Iso.refl⟩, ncard_edgeSet_induce_verts_eq_inter hG' hHi⟩

/-! ### 2. Vertex-Subset Bijection and Permutation Equivariance -/

private def induceTopIso {V : Type*} (G : SimpleGraph V) (S : Set V) :
    G.induce S ≃g ((⊤ : G.Subgraph).induce S).coe where
  toEquiv := Equiv.refl S
  map_rel_iff' := fun {a b} ↦ ⟨fun h ↦ h.2.2, fun h ↦ ⟨a.2, b.2, h⟩⟩

private lemma isInduced_induce_top {V : Type*} (G : SimpleGraph V) (S : Set V) :
    ((⊤ : G.Subgraph).induce S).IsInduced :=
  fun _ ha _ hb hab ↦ ⟨ha, hb, hab⟩

private theorem inducedCopyCountThrough_eq_card_powersetCard {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) {e : Sym2 V}
    (he : e ∈ G.edgeSet) :
    inducedCopyCountThrough G H e =
      (by classical exact
        #(((Finset.univ : Finset V).powersetCard (Nat.card W)).filter fun U : Finset V ↦
          (∀ v ∈ e, v ∈ U) ∧ Nonempty (H ≃g G.induce (U : Set V)))) := by
  classical
  rw [inducedCopyCountThrough_def]
  symm
  refine Finset.card_bij (fun U _ ↦ (⊤ : G.Subgraph).induce (U : Set V)) ?_ ?_ ?_
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hU
    rcases hU with ⟨_, hve, ⟨φ⟩⟩
    rw [Finset.mem_filter, mem_inducedSubgraphCopies]
    refine ⟨⟨isInduced_induce_top G (U : Set V), ⟨φ.trans (induceTopIso G (U : Set V))⟩⟩, ?_⟩
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := he
    exact ⟨hve u (Sym2.mem_mk_left u v), hve v (Sym2.mem_mk_right u v), huv⟩
  · intro U₁ _ U₂ _ hEq
    have hverts : (U₁ : Set V) = (U₂ : Set V) := congrArg Subgraph.verts hEq
    exact Finset.coe_inj.mp hverts
  · intro G' hG'
    rw [Finset.mem_filter, mem_inducedSubgraphCopies] at hG'
    rcases hG' with ⟨⟨hInd, ⟨φ⟩⟩, heG'⟩
    let U : Finset V := G'.verts.toFinset
    have hUcoe : (U : Set V) = G'.verts := Set.coe_toFinset G'.verts
    have hcard : #U = Nat.card W := by
      rw [← Set.ncard_coe_finset, hUcoe, ← Nat.card_coe_set_eq,
        Nat.card_congr φ.toEquiv.symm]
    have hve : ∀ v ∈ e, v ∈ U := fun v hv ↦
      (Set.mem_toFinset).mpr (G'.mem_verts_of_mem_edge heG' hv)
    let ψ : G'.coe ≃g G.induce (U : Set V) :=
      { toFun := fun x ↦ ⟨x.1, (Set.mem_toFinset).mpr x.2⟩
        invFun := fun y ↦ ⟨y.1, (Set.mem_toFinset).mp y.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := fun {a b} ↦ hInd.adj.symm }
    refine ⟨U, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨hcard, hve, ⟨φ.trans ψ⟩⟩
    · rw [hUcoe, hInd.induce_top_verts]

private theorem inducedCopyCountThrough_eq_card_of_ext {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) {e : Sym2 V} (he : e ∈ G.edgeSet)
    (S : Finset (Finset V))
    (hS : ∀ U : Finset V, U ∈ S ↔
      #U = Nat.card W ∧ (∀ v ∈ e, v ∈ U) ∧ Nonempty (H ≃g G.induce (U : Set V))) :
    inducedCopyCountThrough G H e = #S := by
  rw [inducedCopyCountThrough_eq_card_powersetCard G H he]
  congr 1
  ext U
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, hS U]

private def comapIso {V₁ V₂ : Type*} (σ : V₁ ≃ V₂) (G : SimpleGraph V₂) :
    G.comap σ ≃g G where
  toEquiv := σ
  map_rel_iff' := Iff.rfl

private theorem inducedCopyCountThrough_comap_equiv {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂]
    (σ : V₁ ≃ V₂) (G : SimpleGraph V₂) (H : SimpleGraph W) (e : Sym2 V₁) :
    inducedCopyCountThrough (G.comap σ) H e = inducedCopyCountThrough G H (Sym2.map σ e) := by
  classical
  rw [inducedCopyCountThrough_def, inducedCopyCountThrough_def]
  let f : G.comap σ ≃g G := comapIso σ G
  refine Finset.card_bij (fun K _ ↦ K.map f.toHom) ?_ ?_ ?_
  · intro K hK
    rw [Finset.mem_filter, mem_inducedSubgraphCopies] at hK ⊢
    rcases hK with ⟨⟨hInd, ⟨φ⟩⟩, heK⟩
    have hcoeIso : K.coe ≃g (K.map f.toHom).coe := f.toCopy.isoSubgraphMap K
    refine ⟨⟨(Subgraph.isInduced_map_iso f).mpr hInd, ⟨φ.trans hcoeIso⟩⟩, ?_⟩
    rw [Subgraph.edgeSet_map]
    exact ⟨e, heK, rfl⟩
  · intro K₁ _ K₂ _ hEq
    have hinv : ∀ K : (G.comap σ).Subgraph, (K.map f.toHom).map f.symm.toHom = K := fun K ↦ by
      rw [← Subgraph.map_comp]
      have hcomp : f.symm.toHom.comp f.toHom = Hom.id := by ext x; exact σ.symm_apply_apply x
      rw [hcomp, Subgraph.map_id]
    calc
      K₁ = (K₁.map f.toHom).map f.symm.toHom := (hinv K₁).symm
      _ = (K₂.map f.toHom).map f.symm.toHom := by rw [hEq]
      _ = K₂ := hinv K₂
  · intro K' hK'
    rw [Finset.mem_filter, mem_inducedSubgraphCopies] at hK'
    rcases hK' with ⟨⟨hInd', ⟨φ'⟩⟩, heK'⟩
    let K : (G.comap σ).Subgraph := K'.map f.symm.toHom
    have hmapK : K.map f.toHom = K' := by
      dsimp only [K]
      rw [← Subgraph.map_comp]
      have hcomp : f.toHom.comp f.symm.toHom = Hom.id := by ext x; exact σ.apply_symm_apply x
      rw [hcomp, Subgraph.map_id]
    have hcoeIso : K'.coe ≃g K.coe := f.symm.toCopy.isoSubgraphMap K'
    refine ⟨K, ?_, hmapK⟩
    rw [Finset.mem_filter, mem_inducedSubgraphCopies]
    refine ⟨⟨(Subgraph.isInduced_map_iso f.symm).mpr hInd', ⟨φ'.trans hcoeIso⟩⟩, ?_⟩
    dsimp only [K]
    rw [Subgraph.edgeSet_map]
    refine ⟨Sym2.map σ e, heK', ?_⟩
    induction e using Sym2.ind with | _ a b =>
    change s(σ.symm (σ a), σ.symm (σ b)) = s(a, b)
    simp

private theorem inducedCopyCountThrough_eq_zero_of_not_nonempty_edgeSet {V W : Type*} [Fintype V]
    (G : SimpleGraph V) {H : SimpleGraph W} (hH : ¬ H.edgeSet.Nonempty) (e : Sym2 V) :
    inducedCopyCountThrough G H e = 0 := by
  classical
  rw [inducedCopyCountThrough_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro G' hG' he
  obtain ⟨_, ⟨φ⟩⟩ := mem_inducedSubgraphCopies.mp hG'
  induction e using Sym2.ind with | _ u v =>
  have huv : G'.Adj u v := he
  have hu : u ∈ G'.verts := G'.edge_vert huv
  have hv : v ∈ G'.verts := G'.edge_vert huv.symm
  have hcoe : G'.coe.Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
  have hHadj : H.Adj (φ.symm ⟨u, hu⟩) (φ.symm ⟨v, hv⟩) := φ.symm.map_rel_iff.mpr hcoe
  exact hH ⟨s(φ.symm ⟨u, hu⟩, φ.symm ⟨v, hv⟩), hHadj⟩

/-! ### 3. Conditional Expectation Given an Edge (`\mu = c(H, n, p)`) -/

/-- Expected number of induced copies of `H` in `G(Fin n, p)` containing a given pair `e`,
conditioned on `{G | e ∈ G.edgeSet}` (`exher8.tex:241-242, 248-253`). -/
noncomputable def expectedInducedCopiesGivenEdge {W : Type*} (H : SimpleGraph W) (n : ℕ)
    (p : unitInterval) (e : Sym2 (Fin n)) : ℝ :=
  ∫ G, (inducedCopyCountThrough G H e : ℝ) ∂
    ((G(Fin n, p))[|{G : SimpleGraph (Fin n) | e ∈ G.edgeSet}])

/-- Definitional unfolding of `expectedInducedCopiesGivenEdge`. -/
theorem expectedInducedCopiesGivenEdge_def {W : Type*} (H : SimpleGraph W) (n : ℕ)
    (p : unitInterval) (e : Sym2 (Fin n)) :
    expectedInducedCopiesGivenEdge H n p e =
      ∫ G, (inducedCopyCountThrough G H e : ℝ) ∂
        ((G(Fin n, p))[|{G : SimpleGraph (Fin n) | e ∈ G.edgeSet}]) := by
  rfl

/-- Canonical edge-independent conditional expectation `c(H, n, p)` of induced copies of `H`
containing a fixed edge in `G(Fin n, p)` (`exher8.tex:241-242`). -/
noncomputable def expectedInducedCopiesThrough {W : Type*} (H : SimpleGraph W) (n : ℕ)
    (p : unitInterval) : ℝ :=
  if h : 2 ≤ n then expectedInducedCopiesGivenEdge H n p s(⟨0, by omega⟩, ⟨1, by omega⟩) else 0

/-- Definitional unfolding of `expectedInducedCopiesThrough`. -/
theorem expectedInducedCopiesThrough_def {W : Type*} (H : SimpleGraph W) (n : ℕ)
    (p : unitInterval) :
    expectedInducedCopiesThrough H n p =
      if h : 2 ≤ n then
        expectedInducedCopiesGivenEdge H n p s(⟨0, by omega⟩, ⟨1, by omega⟩)
      else 0 := by
  rfl

private noncomputable def graphOfConfig {V : Type*} (ω : Sym2 V → Bool) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {d : Sym2 V | ω d = true}

private lemma measurable_graphOfConfig (V : Type*) : Measurable (graphOfConfig (V := V)) :=
  SimpleGraph.measurable_fromEdgeSet.comp (trueSetMeasurableEquiv (Sym2 V)).measurable

private lemma fromEdgeSet_inter_diagSet_compl {V : Type*} (S : Set (Sym2 V)) :
    SimpleGraph.fromEdgeSet (S ∩ Sym2.diagSetᶜ) = SimpleGraph.fromEdgeSet S := by
  ext u v
  simp [SimpleGraph.fromEdgeSet_adj]

private lemma map_graphOfConfig_bernoulliHomMeasure (V : Type*) [Countable V] (p : unitInterval) :
    (bernoulliHomMeasure (Sym2 V) p).map graphOfConfig = G(V, p) := by
  have hm1 : Measurable (trueSetMeasurableEquiv (Sym2 V)) :=
    (trueSetMeasurableEquiv (Sym2 V)).measurable
  have hm2 : Measurable (fun S : Set (Sym2 V) ↦ S ∩ Sym2.diagSetᶜ) :=
    ProbabilityTheory.measurable_inter_const _
  have hcomp : graphOfConfig (V := V) =
      SimpleGraph.fromEdgeSet ∘ (fun S : Set (Sym2 V) ↦ S ∩ Sym2.diagSetᶜ) ∘
        trueSetMeasurableEquiv (Sym2 V) := by
    ext ω u v
    change (graphOfConfig ω).Adj u v ↔
      (SimpleGraph.fromEdgeSet ({d : Sym2 V | ω d = true} ∩ Sym2.diagSetᶜ)).Adj u v
    rw [fromEdgeSet_inter_diagSet_compl]
    rfl
  rw [hcomp, ← Measure.map_map SimpleGraph.measurable_fromEdgeSet (hm2.comp hm1),
    ← Measure.map_map hm2 hm1, map_trueSetMeasurableEquiv_bernoulliHomMeasure,
    ProbabilityTheory.map_inter_setBernoulli, Set.univ_inter,
    ← SimpleGraph.binomialRandom_eq_map]

private lemma graphOfConfig_sup_singleton {V : Type*} (ω : Sym2 V → Bool) {e : Sym2 V}
    (he : ¬ e.IsDiag) :
    graphOfConfig ω ⊔ SimpleGraph.fromEdgeSet {e} = graphOfConfig (setCoord ω e true) := by
  ext u v
  simp only [SimpleGraph.sup_adj, graphOfConfig, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  by_cases hse : s(u, v) = e
  · subst hse
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
    simp [huv]
  · rw [setCoord_of_ne ω true hse]
    simp [hse]

private lemma mem_edgeSet_graphOfConfig_iff {V : Type*} (ω : Sym2 V → Bool) {e : Sym2 V}
    (he : ¬ e.IsDiag) :
    e ∈ (graphOfConfig ω).edgeSet ↔ ω e = true := by
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
  simp [graphOfConfig, huv]

private lemma binomialRandom_mem_edgeSet {V : Type*} [Countable V] (p : unitInterval)
    {e : Sym2 V} (he : ¬ e.IsDiag) :
    G(V, p) {G : SimpleGraph V | e ∈ G.edgeSet} = (unitInterval.toNNReal p : ℝ≥0∞) := by
  have hdisj : ({e} : Set (Sym2 V)) \ Sym2.diagSet = {e} := by
    ext x
    simp +contextual [he]
  have hle : {G : SimpleGraph V | e ∈ G.edgeSet} = {G | SimpleGraph.fromEdgeSet {e} ≤ G} := by
    ext G
    simp [SimpleGraph.fromEdgeSet_le, hdisj]
  have hfin : (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 V))).edgeSet.Finite := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact (Set.finite_singleton e).sdiff
  rw [hle, SimpleGraph.binomialRandom_le p hfin, SimpleGraph.edgeSet_fromEdgeSet, hdisj,
    Set.ncard_singleton, pow_one]

/-- When `0 < p` and `¬ e.IsDiag`, conditioning `G(Fin n, p)` on `e ∈ G.edgeSet` replaces the edge
coordinate `e` by `true` while leaving all other edge coordinates independent, yielding the
unconditional expectation of `inducedCopyCountThrough (G ⊔ fromEdgeSet {e}) H e`
(`exher8.tex:248-251`). -/
theorem expectedInducedCopiesGivenEdge_eq_integral_sup {W : Type*} (H : SimpleGraph W) {n : ℕ}
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) :
    expectedInducedCopiesGivenEdge H n p e =
      ∫ G, (inducedCopyCountThrough (G ⊔ SimpleGraph.fromEdgeSet {e}) H e : ℝ) ∂G(Fin n, p) := by
  let E : Set (SimpleGraph (Fin n)) := {G | e ∈ G.edgeSet}
  have hmE : MeasurableSet E := (Set.toFinite E).measurableSet
  let φ : SimpleGraph (Fin n) → ℝ := fun G ↦ (inducedCopyCountThrough G H e : ℝ)
  let ψ : SimpleGraph (Fin n) → ℝ :=
    fun G ↦ (inducedCopyCountThrough (G ⊔ SimpleGraph.fromEdgeSet {e}) H e : ℝ)
  rw [expectedInducedCopiesGivenEdge_def, ProbabilityTheory.cond, integral_smul_measure,
    ← integral_indicator hmE, binomialRandom_mem_edgeSet p he, ENNReal.toReal_inv,
    ENNReal.coe_toReal, unitInterval.coe_toNNReal, smul_eq_mul]
  let μ := bernoulliHomMeasure (Sym2 (Fin n)) p
  rw [← map_graphOfConfig_bernoulliHomMeasure (Fin n) p,
    integral_map (measurable_graphOfConfig (Fin n)).aemeasurable
      (measurable_of_countable (E.indicator φ)).aestronglyMeasurable,
    integral_map (measurable_graphOfConfig (Fin n)).aemeasurable
      (measurable_of_countable ψ).aestronglyMeasurable]
  let S : Set (Sym2 (Fin n)) := {e}
  let g₁ : (S → Bool) → ℝ := fun z ↦ if z ⟨e, Set.mem_singleton e⟩ then 1 else 0
  let g₂ : ((Sᶜ : Set (Sym2 (Fin n))) → Bool) → ℝ :=
    fun z ↦ (inducedCopyCountThrough
      (graphOfConfig (joinSetConfig S (fun _ ↦ true, z))) H e : ℝ)
  have hg₂_eq : ∀ ω : Sym2 (Fin n) → Bool,
      g₂ ((Sᶜ : Set (Sym2 (Fin n))).domRestrict ω) = ψ (graphOfConfig ω) := by
    intro ω
    dsimp only [g₂, ψ]
    rw [graphOfConfig_sup_singleton ω he]
    congr 3
    ext d
    by_cases hd : d ∈ S
    · have hde : d = e := Set.mem_singleton_iff.mp hd
      subst hde
      simp [joinSetConfig_of_mem S _ hd]
    · have hde : d ≠ e := hd
      rw [joinSetConfig_of_notMem S _ hd, setCoord_of_ne ω true hde]
      rfl
  have hprod_eq : ∀ ω : Sym2 (Fin n) → Bool,
      E.indicator φ (graphOfConfig ω) =
        g₁ (S.domRestrict ω) * g₂ ((Sᶜ : Set (Sym2 (Fin n))).domRestrict ω) := by
    intro ω
    rw [hg₂_eq ω]
    by_cases hω : ω e = true
    · have hmem : graphOfConfig ω ∈ E := (mem_edgeSet_graphOfConfig_iff ω he).mpr hω
      have hsup : graphOfConfig ω ⊔ SimpleGraph.fromEdgeSet {e} = graphOfConfig ω := by
        rw [graphOfConfig_sup_singleton ω he]
        congr 1
        rw [← hω, setCoord_self]
      simp only [Set.indicator_of_mem hmem, g₁, Set.domRestrict_apply, hω, ↓reduceIte, one_mul,
        φ, ψ, hsup]
    · have hnotMem : graphOfConfig ω ∉ E :=
        mt (mem_edgeSet_graphOfConfig_iff ω he).mp hω
      simp [Set.indicator_of_notMem hnotMem, g₁, hω]
  simp_rw [hprod_eq, ← hg₂_eq]
  have hind : IndepFun (fun ω : Sym2 (Fin n) → Bool ↦ S.domRestrict ω)
      (fun ω : Sym2 (Fin n) → Bool ↦ (Sᶜ : Set (Sym2 (Fin n))).domRestrict ω) μ :=
    indepFun_domRestrict_bernoulliProdMeasure (fun _ ↦ p) disjoint_compl_right
  have hmS : Measurable (fun ω : Sym2 (Fin n) → Bool ↦ S.domRestrict ω) :=
    Measurable.of_eval fun i : S ↦ measurable_pi_apply (i : Sym2 (Fin n))
  have hmSc : Measurable
      (fun ω : Sym2 (Fin n) → Bool ↦ (Sᶜ : Set (Sym2 (Fin n))).domRestrict ω) :=
    Measurable.of_eval fun i : (Sᶜ : Set (Sym2 (Fin n))) ↦ measurable_pi_apply (i : Sym2 (Fin n))
  have hmg₁ : Measurable g₁ := fun _ _ ↦ by
    rw [measurableSpace_pi_bool_eq_top]
    trivial
  have hmg₂ : Measurable g₂ := fun _ _ ↦ by
    rw [measurableSpace_pi_bool_eq_top]
    trivial
  rw [hind.integral_fun_comp_mul_comp hmS.aemeasurable hmSc.aemeasurable
    hmg₁.aestronglyMeasurable hmg₂.aestronglyMeasurable]
  have hg₁_int : ∫ ω, g₁ (S.domRestrict ω) ∂μ = (p : ℝ) := by
    have hind_eq : (fun ω : Sym2 (Fin n) → Bool ↦ g₁ (S.domRestrict ω)) =
        {ω : Sym2 (Fin n) → Bool | ω e = true}.indicator (1 : (Sym2 (Fin n) → Bool) → ℝ) := by
      ext ω
      by_cases hω : ω e = true <;> simp [g₁, hω]
    have hm_ev : MeasurableSet {ω : Sym2 (Fin n) → Bool | ω e = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply e)
    rw [hind_eq, integral_indicator_one hm_ev]
    exact bernoulliProdMeasure_real_eval_true (fun _ ↦ p) e
  rw [hg₁_int, inv_mul_cancel_left₀ hp0.ne']

private def swapPairPerm {α : Type*} [DecidableEq α] (a₀ b₀ u v : α) : Equiv.Perm α :=
  (Equiv.swap a₀ u).trans (Equiv.swap (Equiv.swap a₀ u b₀) v)

private lemma swapPairPerm_fst {α : Type*} [DecidableEq α] {a₀ b₀ u v : α} (hab : a₀ ≠ b₀)
    (huv : u ≠ v) :
    swapPairPerm a₀ b₀ u v a₀ = u := by
  dsimp only [swapPairPerm, Equiv.trans_apply]
  rw [Equiv.swap_apply_left]
  have hub₁ : u ≠ Equiv.swap a₀ u b₀ := by
    intro heq
    have hl : Equiv.swap a₀ u a₀ = u := Equiv.swap_apply_left a₀ u
    exact hab ((Equiv.swap a₀ u).injective (hl.trans heq))
  exact Equiv.swap_apply_of_ne_of_ne hub₁ huv

private lemma swapPairPerm_snd {α : Type*} [DecidableEq α] (a₀ b₀ u v : α) :
    swapPairPerm a₀ b₀ u v b₀ = v := by
  dsimp only [swapPairPerm, Equiv.trans_apply]
  exact Equiv.swap_apply_left _ _

/-- Symmetry of `expectedInducedCopiesGivenEdge`: for every non-diagonal pair `e : Sym2 (Fin n)`,
`expectedInducedCopiesGivenEdge H n p e = expectedInducedCopiesThrough H n p`
(`exher8.tex:241-242, 248-251`). -/
theorem expectedInducedCopiesGivenEdge_eq {W : Type*} (H : SimpleGraph W) {n : ℕ}
    (p : unitInterval) {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) :
    expectedInducedCopiesGivenEdge H n p e = expectedInducedCopiesThrough H n p := by
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
  have hn2 : 2 ≤ n := by
    have hval : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
    omega
  let a₀ : Fin n := ⟨0, by omega⟩
  let b₀ : Fin n := ⟨1, by omega⟩
  have hab₀ : a₀ ≠ b₀ := by simp [a₀, b₀]
  let e₀ : Sym2 (Fin n) := s(a₀, b₀)
  have he₀ : ¬ e₀.IsDiag := Sym2.mk_isDiag_iff.not.mpr hab₀
  rw [expectedInducedCopiesThrough_def, dite_eq_left hn2]
  rcases eq_or_lt_of_le p.2.1 with hp0 | hp0
  · have hpz : p = 0 := Subtype.ext hp0.symm
    subst hpz
    have hzero : ∀ {d : Sym2 (Fin n)}, ¬ d.IsDiag →
        expectedInducedCopiesGivenEdge H n 0 d = 0 := by
      intro d _
      have hmeas0 : G(Fin n, 0) {G : SimpleGraph (Fin n) | d ∈ G.edgeSet} = 0 := by
        rw [SimpleGraph.binomialRandom_zero]
        simp
      rw [expectedInducedCopiesGivenEdge_def,
        ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hmeas0, integral_zero_measure]
    rw [hzero he, hzero he₀]
  · rw [expectedInducedCopiesGivenEdge_eq_integral_sup H hp0 he,
      expectedInducedCopiesGivenEdge_eq_integral_sup H hp0 he₀]
    let σ : Equiv.Perm (Fin n) := swapPairPerm a₀ b₀ u v
    have hσe : Sym2.map σ e₀ = s(u, v) := by
      change s(σ a₀, σ b₀) = s(u, v)
      rw [swapPairPerm_fst hab₀ huv, swapPairPerm_snd a₀ b₀ u v]
    have hmp : MeasurePreserving (SimpleGraph.measurableEquivCongr σ.symm)
        G(Fin n, p) G(Fin n, p) :=
      SimpleGraph.measurePreserving_comap_binomialRandom σ p
    rw [← hmp.integral_comp'
      (fun G ↦ (inducedCopyCountThrough (G ⊔ SimpleGraph.fromEdgeSet {e₀}) H e₀ : ℝ))]
    refine integral_congr_ae (ae_of_all _ fun G ↦ ?_)
    have hcomap_sup : G.comap σ ⊔ SimpleGraph.fromEdgeSet {e₀} =
        (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).comap σ := by
      ext x y
      simp only [SimpleGraph.sup_adj, SimpleGraph.comap_adj, SimpleGraph.fromEdgeSet_adj,
        Set.mem_singleton_iff, σ.injective.ne_iff]
      have hmap_eq : s(σ x, σ y) = s(u, v) ↔ s(x, y) = e₀ := by
        change Sym2.map σ s(x, y) = s(u, v) ↔ s(x, y) = e₀
        rw [← hσe, (Sym2.map.injective σ.injective).eq_iff]
      rw [hmap_eq]
    dsimp only [SimpleGraph.measurableEquivCongr_apply, Equiv.symm_symm]
    rw [hcomap_sup, inducedCopyCountThrough_comap_equiv σ _ H e₀, hσe]

private lemma two_le_natCard_of_edgeSet_nonempty {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.edgeSet.Nonempty) : 2 ≤ Nat.card W := by
  obtain ⟨e, he⟩ := hH
  induction e using Sym2.ind with | _ w₀ w₁ =>
  have hw : w₀ ≠ w₁ := H.ne_of_adj he
  have hcard : ({w₀, w₁} : Set W).ncard = 2 := Set.ncard_pair hw
  have hle : ({w₀, w₁} : Set W).ncard ≤ (Set.univ : Set W).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  rwa [hcard, Set.ncard_univ] at hle

private lemma card_powersetCard_filter_subset {V : Type*} [Fintype V] [DecidableEq V]
    (T : Finset V) (h : ℕ) (hT : #T ≤ h) :
    #(((Finset.univ : Finset V).powersetCard h).filter (fun U ↦ T ⊆ U)) =
      (Fintype.card V - #T).choose (h - #T) := by
  have hcompl : #(Finset.univ \ T : Finset V) = Fintype.card V - #T := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ]
  rw [← hcompl, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun U _ ↦ U \ T) ?_ ?_ ?_
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hU ⊢
    exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ U) subset_rfl,
      by rw [Finset.card_sdiff_of_subset hU.2, hU.1]⟩
  · intro U₁ hU₁ U₂ hU₂ hEq
    simp only [Finset.mem_filter] at hU₁ hU₂
    calc
      U₁ = U₁ \ T ∪ T := (Finset.sdiff_union_of_subset hU₁.2).symm
      _ = U₂ \ T ∪ T := by rw [hEq]
      _ = U₂ := Finset.sdiff_union_of_subset hU₂.2
  · intro S hS
    simp only [Finset.mem_powersetCard] at hS
    have hdisj : Disjoint S T :=
      Disjoint.mono_left hS.1 Finset.sdiff_disjoint
    refine ⟨S ∪ T, ?_, Finset.union_sdiff_cancel_right hdisj⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨?_, Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint hdisj, hS.2]
    omega

private lemma edgeSet_ncard_le_card_choose_two_on {V : Type*} (U : Finset V)
    {K : SimpleGraph V} (hK : ∀ ⦃a b⦄, K.Adj a b → a ∈ U ∧ b ∈ U) :
    K.edgeSet.ncard ≤ (#U).choose 2 := by
  classical
  let off : Finset (Sym2 V) := U.offDiag.image Sym2.mk.uncurry
  have hsub : K.edgeSet ⊆ (off : Set (Sym2 V)) := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have hab : K.Adj a b := he
    obtain ⟨ha, hb⟩ := hK hab
    simp only [off, Finset.mem_coe, Finset.mem_image, Finset.mem_offDiag, Prod.exists,
      Function.uncurry_apply_pair]
    exact ⟨a, b, ⟨ha, hb, K.ne_of_adj hab⟩, rfl⟩
  calc
    K.edgeSet.ncard ≤ (off : Set (Sym2 V)).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet off)
    _ = #off := Set.ncard_coe_finset off
    _ = (#U).choose 2 := Sym2.card_image_offDiag U

private theorem expectedInducedCopiesThrough_ge_choose_mul {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : H.edgeSet.Nonempty) {n : ℕ} (hn : Nat.card W ≤ n)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) :
    (((n - 2).choose (Nat.card W - 2) : ℝ) *
      ((p : ℝ) * (1 - (p : ℝ))) ^ ((Nat.card W).choose 2)) ≤
      expectedInducedCopiesThrough H n p := by
  classical
  set h : ℕ := Nat.card W
  have hh2 : 2 ≤ h := two_le_natCard_of_edgeSet_nonempty hH
  have hn2 : 2 ≤ n := hh2.trans hn
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  have hv₀₁ : v₀ ≠ v₁ := by simp [v₀, v₁]
  let e₀ : Sym2 (Fin n) := s(v₀, v₁)
  have he₀ : ¬ e₀.IsDiag := Sym2.mk_isDiag_iff.not.mpr hv₀₁
  rw [expectedInducedCopiesThrough_def, dite_eq_left hn2,
    expectedInducedCopiesGivenEdge_eq_integral_sup H hp0 he₀]
  let T₀ : Finset (Fin n) := {v₀, v₁}
  have hT₀_card : #T₀ = 2 := Finset.card_pair hv₀₁
  let 𝒰 : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard h).filter (fun U ↦ T₀ ⊆ U)
  have h𝒰_card : #𝒰 = (n - 2).choose (h - 2) := by
    have hc := card_powersetCard_filter_subset T₀ h (by omega)
    simpa only [Fintype.card_fin, hT₀_card] using hc
  let A : Finset (Fin n) → Set (SimpleGraph (Fin n)) := fun U ↦
    {G : SimpleGraph (Fin n) |
      Nonempty (H ≃g (G ⊔ SimpleGraph.fromEdgeSet {e₀}).induce (U : Set (Fin n)))}
  have hfun : (fun G : SimpleGraph (Fin n) ↦
        (inducedCopyCountThrough (G ⊔ SimpleGraph.fromEdgeSet {e₀}) H e₀ : ℝ)) =
      fun G ↦ ∑ U ∈ 𝒰, (A U).indicator (1 : SimpleGraph (Fin n) → ℝ) G := by
    ext G
    have he_mem : e₀ ∈ (G ⊔ SimpleGraph.fromEdgeSet {e₀}).edgeSet := by
      simp [e₀, hv₀₁]
    have hcard_eq : inducedCopyCountThrough (G ⊔ SimpleGraph.fromEdgeSet {e₀}) H e₀ =
        #(𝒰.filter (fun U ↦ G ∈ A U)) := by
      refine inducedCopyCountThrough_eq_card_of_ext _ H he_mem (𝒰.filter (fun U ↦ G ∈ A U))
        fun U ↦ ?_
      simp only [Finset.mem_filter, 𝒰, Finset.mem_powersetCard, Finset.subset_univ, true_and, A,
        Set.mem_ofPred_eq, T₀, e₀, h]
      refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, ?_, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, ?_⟩, h3⟩⟩
      · intro x hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact h2 (Finset.mem_insert_self v₀ {v₁})
        · exact h2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁))
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h2 v₀ (Sym2.mem_mk_left v₀ v₁)
        · rw [Finset.mem_singleton.mp hx']
          exact h2 v₁ (Sym2.mem_mk_right v₀ v₁)
    rw [hcard_eq, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    by_cases hG : G ∈ A U <;> simp [hG]
  rw [hfun, ProbabilityTheory.integral_sum_indicator_one G(Fin n, p) 𝒰 A
    (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  obtain ⟨eH, heH⟩ := hH
  induction eH using Sym2.ind with | _ w₀ w₁ =>
  have hw₀₁ : w₀ ≠ w₁ := H.ne_of_adj heH
  have hterm : ∀ U ∈ 𝒰,
      ((p : ℝ) * (1 - (p : ℝ))) ^ (h.choose 2) ≤ (G(Fin n, p)).real (A U) := by
    intro U hU
    simp only [𝒰, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hU
    rcases hU with ⟨hUcard, hT₀U⟩
    have hv₀U : v₀ ∈ (U : Set (Fin n)) := hT₀U (Finset.mem_insert_self v₀ {v₁})
    have hv₁U : v₁ ∈ (U : Set (Fin n)) :=
      hT₀U (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁))
    cases nonempty_fintype W
    have hcard_eq : Fintype.card W = Fintype.card (U : Set (Fin n)) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq, Set.ncard_coe_finset, hUcard]
    let ψ₀ : W ≃ (U : Set (Fin n)) := Fintype.equivOfCardEq hcard_eq
    have hψw : ψ₀ w₀ ≠ ψ₀ w₁ := ψ₀.injective.ne hw₀₁
    have hu₀₁ : (⟨v₀, hv₀U⟩ : (U : Set (Fin n))) ≠ ⟨v₁, hv₁U⟩ :=
      fun hEq ↦ hv₀₁ (congrArg Subtype.val hEq)
    let ψ : W ≃ (U : Set (Fin n)) := ψ₀.trans (swapPairPerm (ψ₀ w₀) (ψ₀ w₁) ⟨v₀, hv₀U⟩ ⟨v₁, hv₁U⟩)
    have hψ₀ : ψ w₀ = ⟨v₀, hv₀U⟩ := swapPairPerm_fst hψw hu₀₁
    have hψ₁ : ψ w₁ = ⟨v₁, hv₁U⟩ := swapPairPerm_snd (ψ₀ w₀) (ψ₀ w₁) ⟨v₀, hv₀U⟩ ⟨v₁, hv₁U⟩
    let HU : SimpleGraph (U : Set (Fin n)) := H.comap ψ.symm
    have hHU_iso : H ≃g HU :=
      { toEquiv := ψ
        map_rel_iff' := fun {a b} ↦ by simp [HU] }
    have hHU_e₀ : HU.Adj ⟨v₀, hv₀U⟩ ⟨v₁, hv₁U⟩ := by
      change H.Adj (ψ.symm ⟨v₀, hv₀U⟩) (ψ.symm ⟨v₁, hv₁U⟩)
      have hs0 : ψ.symm ⟨v₀, hv₀U⟩ = w₀ := ψ.symm_apply_eq.mpr hψ₀.symm
      have hs1 : ψ.symm ⟨v₁, hv₁U⟩ = w₁ := ψ.symm_apply_eq.mpr hψ₁.symm
      rwa [hs0, hs1]
    let H₁ : SimpleGraph (Fin n) :=
      SimpleGraph.mk
        (fun a b ↦ ∃ (ha : a ∈ (U : Set (Fin n))) (hb : b ∈ (U : Set (Fin n))),
          HU.Adj ⟨a, ha⟩ ⟨b, hb⟩ ∧ s(a, b) ≠ e₀)
        ⟨by
          rintro a b ⟨ha, hb, hadj, hne⟩
          exact ⟨hb, ha, hadj.symm, by rwa [Sym2.eq_swap]⟩⟩
        ⟨by
          rintro a ⟨ha, _, hadj, _⟩
          exact HU.loopless.irrefl ⟨a, ha⟩ hadj⟩
    let H₂ : SimpleGraph (Fin n) :=
      SimpleGraph.mk
        (fun a b ↦ ∃ (ha : a ∈ (U : Set (Fin n))) (hb : b ∈ (U : Set (Fin n))),
          a ≠ b ∧ ¬ HU.Adj ⟨a, ha⟩ ⟨b, hb⟩)
        ⟨by
          rintro a b ⟨ha, hb, hab, hnadj⟩
          exact ⟨hb, ha, hab.symm, fun h' ↦ hnadj h'.symm⟩⟩
        ⟨by
          rintro _ ⟨_, _, hab, _⟩
          exact hab rfl⟩
    have hdisj : Disjoint H₁.edgeSet H₂.edgeSet := by
      rw [Set.disjoint_left]
      intro d hd₁ hd₂
      induction d using Sym2.ind with | _ a b =>
      obtain ⟨ha, hb, hadj, _⟩ := hd₁
      obtain ⟨_, _, _, hnadj⟩ := hd₂
      exact hnadj hadj
    have hsub : {G : SimpleGraph (Fin n) | H₁ ≤ G ∧ Disjoint H₂.edgeSet G.edgeSet} ⊆ A U := by
      rintro G ⟨hle₁, hdisj₂⟩
      have hind_eq : (G ⊔ SimpleGraph.fromEdgeSet {e₀}).induce (U : Set (Fin n)) = HU := by
        ext ⟨a, ha⟩ ⟨b, hb⟩
        simp only [SimpleGraph.induce_adj, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
          Set.mem_singleton_iff]
        by_cases hab : a = b
        · subst hab
          exact ⟨fun h ↦ False.elim (h.elim (G.loopless.irrefl a) (fun h' ↦ h'.2 rfl)),
            fun h ↦ False.elim (HU.loopless.irrefl ⟨a, ha⟩ h)⟩
        · by_cases hse : s(a, b) = e₀
          · have hadj_e₀ : HU.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
              have hpair : (a = v₀ ∧ b = v₁) ∨ (a = v₁ ∧ b = v₀) := Sym2.eq_iff.mp hse
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hHU_e₀
              · exact hHU_e₀.symm
            exact ⟨fun _ ↦ hadj_e₀, fun _ ↦ Or.inr ⟨hse, hab⟩⟩
          · refine ⟨fun hG ↦ ?_, fun hHU ↦ Or.inl (hle₁ ⟨ha, hb, hHU, hse⟩)⟩
            rcases hG with hGab | ⟨hse', _⟩
            · by_contra hnHU
              have hmem₂ : s(a, b) ∈ H₂.edgeSet := ⟨ha, hb, hab, hnHU⟩
              exact Set.disjoint_left.mp hdisj₂ hmem₂ hGab
            · exact absurd hse' hse
      rw [Set.mem_ofPred_eq, hind_eq]
      exact ⟨hHU_iso⟩
    have hH₁_le : H₁.edgeSet.ncard ≤ h.choose 2 := by
      rw [← hUcard]
      refine edgeSet_ncard_le_card_choose_two_on U ?_
      rintro _ _ ⟨ha, hb, _, _⟩
      exact ⟨ha, hb⟩
    have hH₂_le : H₂.edgeSet.ncard ≤ h.choose 2 := by
      rw [← hUcard]
      refine edgeSet_ncard_le_card_choose_two_on U ?_
      rintro _ _ ⟨ha, hb, _, _⟩
      exact ⟨ha, hb⟩
    calc
      ((p : ℝ) * (1 - (p : ℝ))) ^ (h.choose 2)
        = (p : ℝ) ^ (h.choose 2) * (1 - (p : ℝ)) ^ (h.choose 2) := mul_pow _ _ _
      _ ≤ (p : ℝ) ^ H₁.edgeSet.ncard * (1 - (p : ℝ)) ^ H₂.edgeSet.ncard := by
          refine mul_le_mul (pow_le_pow_of_le_one hp0.le p.2.2 hH₁_le)
            (pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2) (by linarith) hH₂_le)
            (pow_nonneg (sub_nonneg.mpr p.2.2) _) (pow_nonneg hp0.le _)
      _ = (G(Fin n, p)).real {G : SimpleGraph (Fin n) | H₁ ≤ G ∧ Disjoint H₂.edgeSet G.edgeSet} :=
          (SimpleGraph.binomialRandom_real_le_inter_disjoint p (Set.toFinite _) (Set.toFinite _)
            hdisj).symm
      _ ≤ (G(Fin n, p)).real (A U) := measureReal_mono hsub (measure_ne_top _ _)
  calc
    (((n - 2).choose (h - 2) : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) ^ (h.choose 2))
      = ∑ _ ∈ 𝒰, ((p : ℝ) * (1 - (p : ℝ))) ^ (h.choose 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, h𝒰_card]
    _ ≤ ∑ U ∈ 𝒰, (G(Fin n, p)).real (A U) :=
          Finset.sum_le_sum hterm

/-- When `H` has at least one edge, `0 < p < 1`, and `Nat.card W ≤ n`, the expected number
`expectedInducedCopiesThrough H n p` of induced copies of `H` through a fixed edge is strictly
positive (`exher8.tex:251-253, 279`). -/
theorem expectedInducedCopiesThrough_pos_of_edgeSet_nonempty {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : H.edgeSet.Nonempty) {n : ℕ} (hn : Nat.card W ≤ n)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    0 < expectedInducedCopiesThrough H n p := by
  have hh2 : 2 ≤ Nat.card W := two_le_natCard_of_edgeSet_nonempty hH
  have hchoose : 0 < (n - 2).choose (Nat.card W - 2) := Nat.choose_pos (by omega)
  have hsub : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  refine lt_of_lt_of_le ?_ (expectedInducedCopiesThrough_ge_choose_mul hH hn hp0)
  positivity

/-! ### 4. Edge-Exposure Concentration: Proof of Lemma 2.4 -/

private theorem inducedCopyCountThrough_eq_one_of_card_le_two {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : H.edgeSet.Nonempty) (hW : Nat.card W ≤ 2) {n : ℕ}
    (G : SimpleGraph (Fin n)) {e : Sym2 (Fin n)} (he : e ∈ G.edgeSet) :
    inducedCopyCountThrough G H e = 1 := by
  classical
  have hh2 : 2 ≤ Nat.card W := two_le_natCard_of_edgeSet_nonempty hH
  have hW2 : Nat.card W = 2 := le_antisymm hW hh2
  obtain ⟨eH, heH⟩ := hH
  induction eH using Sym2.ind with | _ w₀ w₁ =>
  have hw_adj : H.Adj w₀ w₁ := heH
  have hw₀₁ : w₀ ≠ w₁ := H.ne_of_adj hw_adj
  have hW_univ : ({w₀, w₁} : Set W) = Set.univ := by
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
    rw [Set.ncard_univ, hW2, Set.ncard_pair hw₀₁]
  induction e using Sym2.ind with | _ u v =>
  have huv_adj : G.Adj u v := he
  have huv : u ≠ v := G.ne_of_adj huv_adj
  let U₀ : Finset (Fin n) := {u, v}
  rw [inducedCopyCountThrough_eq_card_of_ext G H he {U₀} ?_, Finset.card_singleton]
  intro U
  rw [Finset.mem_singleton, hW2]
  refine ⟨fun hEq ↦ ?_, fun ⟨hcard, hmem, _⟩ ↦ ?_⟩
  · subst hEq
    refine ⟨Finset.card_pair huv, fun x hx ↦ ?_, ?_⟩
    · rcases Sym2.mem_iff.mp hx with hx' | hx' <;> simp [U₀, hx']
    · have huU : u ∈ (U₀ : Set (Fin n)) := by simp [U₀]
      have hvU : v ∈ (U₀ : Set (Fin n)) := by simp [U₀]
      have hW_cases : ∀ w : W, w = w₀ ∨ w = w₁ := fun w ↦ by
        have hw : w ∈ ({w₀, w₁} : Set W) := hW_univ.symm ▸ Set.mem_univ w
        simpa using hw
      let φ : W ≃ (U₀ : Set (Fin n)) :=
        { toFun := fun w ↦ if w = w₀ then ⟨u, huU⟩ else ⟨v, hvU⟩
          invFun := fun z ↦ if z.1 = u then w₀ else w₁
          left_inv := fun w ↦ by
            rcases hW_cases w with hw | hw
            · simp [hw]
            · simp [hw, hw₀₁.symm, huv.symm]
          right_inv := fun z ↦ by
            apply Subtype.ext
            have hz' : z.1 = u ∨ z.1 = v := by simpa [U₀] using z.2
            rcases hz' with hz1 | hz1
            · simp [hz1]
            · simp [hz1, huv.symm, hw₀₁.symm] }
      refine ⟨{ toEquiv := φ, map_rel_iff' := ?_ }⟩
      intro a b
      rcases hW_cases a with ha | ha <;> rcases hW_cases b with hb | hb <;> rw [ha, hb]
      · simp [φ]
      · simp [φ, hw₀₁.symm, huv_adj, hw_adj]
      · simp [φ, hw₀₁.symm, huv_adj.symm, hw_adj.symm]
      · simp [φ, hw₀₁.symm]
  · have hsub : U₀ ⊆ U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hx' | hx'
      · rw [hx']
        exact hmem u (Sym2.mem_mk_left u v)
      · rw [Finset.mem_singleton.mp hx']
        exact hmem v (Sym2.mem_mk_right u v)
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair huv])).symm

private def sym2Finset {V : Type*} [Fintype V] [DecidableEq V] (e : Sym2 V) : Finset V :=
  Finset.univ.filter (· ∈ e)

@[simp]
private lemma mem_sym2Finset {V : Type*} [Fintype V] [DecidableEq V] {e : Sym2 V} {v : V} :
    v ∈ sym2Finset e ↔ v ∈ e := by
  simp [sym2Finset]

private lemma sym2Finset_mk {V : Type*} [Fintype V] [DecidableEq V] (a b : V) :
    sym2Finset s(a, b) = {a, b} := by
  ext x
  simp [Sym2.mem_iff]

private lemma card_sym2Finset_of_not_isDiag {V : Type*} [Fintype V] [DecidableEq V] {e : Sym2 V}
    (he : ¬ e.IsDiag) : #(sym2Finset e) = 2 := by
  induction e using Sym2.ind with | _ a b =>
  have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp he
  rw [sym2Finset_mk a b, Finset.card_pair hab]

private lemma card_union_sym2Finset_eq_three_or_four {V : Type*} [Fintype V] [DecidableEq V]
    {e d : Sym2 V} (he : ¬ e.IsDiag) (hd : ¬ d.IsDiag) (hde : d ≠ e) :
    #(sym2Finset e ∪ sym2Finset d) = 3 ∨ #(sym2Finset e ∪ sym2Finset d) = 4 := by
  have hce : #(sym2Finset e) = 2 := card_sym2Finset_of_not_isDiag he
  have hcd : #(sym2Finset d) = 2 := card_sym2Finset_of_not_isDiag hd
  have hle4 : #(sym2Finset e ∪ sym2Finset d) ≤ 4 := by
    calc
      #(sym2Finset e ∪ sym2Finset d) ≤ #(sym2Finset e) + #(sym2Finset d) :=
        Finset.card_union_le _ _
      _ = 4 := by omega
  have hgt2 : 2 < #(sym2Finset e ∪ sym2Finset d) := by
    by_contra hle2
    push Not at hle2
    have heq₁ : sym2Finset e = sym2Finset e ∪ sym2Finset d :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    have heq₂ : sym2Finset d = sym2Finset e ∪ sym2Finset d :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
    have hset : sym2Finset d = sym2Finset e := heq₂.trans heq₁.symm
    apply hde
    ext x
    simpa only [mem_sym2Finset] using Finset.ext_iff.mp hset x
  omega

private lemma abs_card_filter_sub_le {α : Type*} (S : Finset α) (Q₁ Q₂ R : α → Prop)
    [DecidablePred Q₁] [DecidablePred Q₂] [DecidablePred R]
    (heq : ∀ x ∈ S, ¬ R x → (Q₁ x ↔ Q₂ x)) :
    |(#(S.filter Q₁) : ℝ) - (#(S.filter Q₂) : ℝ)| ≤ (#(S.filter R) : ℝ) := by
  have hsplit₁ : #(S.filter Q₁) =
      #((S.filter Q₁).filter R) + #((S.filter Q₁).filter (fun x ↦ ¬ R x)) :=
    (Finset.card_filter_add_card_filter_not R).symm
  have hsplit₂ : #(S.filter Q₂) =
      #((S.filter Q₂).filter R) + #((S.filter Q₂).filter (fun x ↦ ¬ R x)) :=
    (Finset.card_filter_add_card_filter_not R).symm
  have hcompl_eq : (S.filter Q₁).filter (fun x ↦ ¬ R x) =
      (S.filter Q₂).filter (fun x ↦ ¬ R x) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hxS, hx₁⟩, hnx⟩ ↦ ⟨⟨hxS, (heq x hxS hnx).mp hx₁⟩, hnx⟩,
      fun ⟨⟨hxS, hx₂⟩, hnx⟩ ↦ ⟨⟨hxS, (heq x hxS hnx).mpr hx₂⟩, hnx⟩⟩
  have hle₁ : #((S.filter Q₁).filter R) ≤ #(S.filter R) :=
    Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1.1, hx.2⟩
  have hle₂ : #((S.filter Q₂).filter R) ≤ #(S.filter R) :=
    Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1.1, hx.2⟩
  have h1r : (#((S.filter Q₁).filter R) : ℝ) ≤ (#(S.filter R) : ℝ) := Nat.cast_le.mpr hle₁
  have h2r : (#((S.filter Q₂).filter R) : ℝ) ≤ (#(S.filter R) : ℝ) := Nat.cast_le.mpr hle₂
  have h1nn : (0 : ℝ) ≤ (#((S.filter Q₁).filter R) : ℝ) := Nat.cast_nonneg _
  have h2nn : (0 : ℝ) ≤ (#((S.filter Q₂).filter R) : ℝ) := Nat.cast_nonneg _
  rw [hsplit₁, hsplit₂, hcompl_eq, Nat.cast_add, Nat.cast_add, add_sub_add_right_eq_sub, abs_le]
  constructor <;> linarith

private lemma choose_le_pow (m k : ℕ) : m.choose k ≤ m ^ k := by
  have hpos : 0 < k.factorial := Nat.factorial_pos k
  calc
    m.choose k ≤ k.factorial * m.choose k := Nat.le_mul_of_pos_left _ hpos
    _ = m.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose m k).symm
    _ ≤ m ^ k := Nat.descFactorial_le_pow m k

private def edgeDiffBound (n h : ℕ) (e d : Sym2 (Fin n)) : ℝ :=
  if d.IsDiag ∨ d = e then 0
  else if #(sym2Finset e ∪ sym2Finset d) = 3 then (n : ℝ) ^ (h - 3)
  else if 4 ≤ h then (n : ℝ) ^ (h - 4)
  else 0

private theorem hasBoundedDifferences_edgeInducedCopies {W : Type*}
    (H : SimpleGraph W) (hh3 : 3 ≤ Nat.card W) {n : ℕ} {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) :
    HasBoundedDifferences
      (fun ω : Sym2 (Fin n) → Bool ↦
        (inducedCopyCountThrough (graphOfConfig ω ⊔ SimpleGraph.fromEdgeSet {e}) H e : ℝ))
      (edgeDiffBound n (Nat.card W) e) := by
  classical
  set h : ℕ := Nat.card W
  rw [hasBoundedDifferences_iff]
  intro d ω ω' hωω'
  by_cases htriv : d.IsDiag ∨ d = e
  · have hgraph : graphOfConfig ω ⊔ SimpleGraph.fromEdgeSet {e} =
        graphOfConfig ω' ⊔ SimpleGraph.fromEdgeSet {e} := by
      ext a b
      simp only [SimpleGraph.sup_adj, graphOfConfig, SimpleGraph.fromEdgeSet_adj,
        Set.mem_ofPred_eq, Set.mem_singleton_iff]
      by_cases hab : a = b
      · simp [hab]
      · by_cases hse : s(a, b) = e
        · simp [hse, hab]
        · have hsne : s(a, b) ≠ d := by
            rcases htriv with hdiag | rfl
            · intro hEq
              rw [← hEq] at hdiag
              exact hab (Sym2.mk_isDiag_iff.mp hdiag)
            · exact hse
          rw [hωω' s(a, b) hsne]
    simp [edgeDiffBound, htriv, hgraph]
  · push Not at htriv
    rcases htriv with ⟨hd, hde⟩
    have he_mem : ∀ ξ : Sym2 (Fin n) → Bool,
        e ∈ (graphOfConfig ξ ⊔ SimpleGraph.fromEdgeSet {e}).edgeSet := fun _ ↦ by
      induction e using Sym2.ind with | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      simp [huv]
    let 𝒰_e : Finset (Finset (Fin n)) :=
      ((Finset.univ : Finset (Fin n)).powersetCard h).filter (fun U ↦ sym2Finset e ⊆ U)
    let P : (Sym2 (Fin n) → Bool) → Finset (Fin n) → Prop := fun ξ U ↦
      Nonempty (H ≃g (graphOfConfig ξ ⊔ SimpleGraph.fromEdgeSet {e}).induce (U : Set (Fin n)))
    have hcard_eq : ∀ ξ : Sym2 (Fin n) → Bool,
        inducedCopyCountThrough (graphOfConfig ξ ⊔ SimpleGraph.fromEdgeSet {e}) H e =
          #(𝒰_e.filter (P ξ)) := fun ξ ↦ by
      refine inducedCopyCountThrough_eq_card_of_ext _ H (he_mem ξ) (𝒰_e.filter (P ξ)) fun U ↦ ?_
      simp only [Finset.mem_filter, 𝒰_e, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        P, h]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun v hv ↦ h2 (mem_sym2Finset.mpr hv), h3⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, Finset.subset_iff.mpr fun v hv ↦ h2 v (mem_sym2Finset.mp hv)⟩,
          h3⟩⟩
    rw [hcard_eq ω, hcard_eq ω']
    have hagree : ∀ U ∈ 𝒰_e, ¬ (sym2Finset d ⊆ U) → (P ω U ↔ P ω' U) := by
      intro U _ hnsub
      obtain ⟨x, hxd, hxU⟩ := Finset.not_subset.mp hnsub
      have hind_eq : (graphOfConfig ω ⊔ SimpleGraph.fromEdgeSet {e}).induce (U : Set (Fin n)) =
          (graphOfConfig ω' ⊔ SimpleGraph.fromEdgeSet {e}).induce (U : Set (Fin n)) := by
        ext ⟨a, ha⟩ ⟨b, hb⟩
        simp only [SimpleGraph.induce_adj, SimpleGraph.sup_adj, graphOfConfig,
          SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        have hsne : s(a, b) ≠ d := by
          intro hEq
          have hxab : x ∈ s(a, b) := hEq ▸ (mem_sym2Finset.mp hxd)
          rcases Sym2.mem_iff.mp hxab with rfl | rfl
          · exact hxU ha
          · exact hxU hb
        rw [hωω' s(a, b) hsne]
      dsimp only [P]
      rw [hind_eq]
    have hdiff := abs_card_filter_sub_le 𝒰_e (P ω) (P ω') (fun U ↦ sym2Finset d ⊆ U) hagree
    have hfilt_union : 𝒰_e.filter (fun U ↦ sym2Finset d ⊆ U) =
        ((Finset.univ : Finset (Fin n)).powersetCard h).filter
          (fun U ↦ sym2Finset e ∪ sym2Finset d ⊆ U) := by
      ext U
      simp only [Finset.mem_filter, 𝒰_e, Finset.union_subset_iff, and_assoc]
    rw [hfilt_union] at hdiff
    refine hdiff.trans ?_
    let T : Finset (Fin n) := sym2Finset e ∪ sym2Finset d
    change (#(((Finset.univ : Finset (Fin n)).powersetCard h).filter (fun U ↦ T ⊆ U)) : ℝ) ≤
      edgeDiffBound n h e d
    have h34 : #T = 3 ∨ #T = 4 := card_union_sym2Finset_eq_three_or_four he hd hde
    have hntriv : ¬ (d.IsDiag ∨ d = e) := by simp [hd, hde]
    rcases h34 with hT3 | hT4
    · rw [card_powersetCard_filter_subset T h (by omega), Fintype.card_fin, hT3,
        edgeDiffBound, ite_eq_right hntriv, ite_eq_left hT3]
      have hnat : (n - 3).choose (h - 3) ≤ n ^ (h - 3) :=
        (Nat.choose_le_choose (h - 3) (Nat.sub_le n 3)).trans (choose_le_pow n (h - 3))
      exact_mod_cast hnat
    · rw [edgeDiffBound, ite_eq_right hntriv, ite_eq_right (by omega : ¬ #T = 3)]
      split_ifs with hh4
      · rw [card_powersetCard_filter_subset T h (by omega), Fintype.card_fin, hT4]
        have hnat : (n - 4).choose (h - 4) ≤ n ^ (h - 4) :=
          (Nat.choose_le_choose (h - 4) (Nat.sub_le n 4)).trans (choose_le_pow n (h - 4))
        exact_mod_cast hnat
      · have hempty : ((Finset.univ : Finset (Fin n)).powersetCard h).filter (fun U ↦ T ⊆ U) =
            ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro U hU hTU
          have hUcard : #U = h := (Finset.mem_powersetCard.mp hU).2
          have hle : #T ≤ #U := Finset.card_le_card hTU
          omega
        simp [hempty]

private lemma card_filter_incident_le_two_mul {n : ℕ} {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) :
    #((Finset.univ : Finset (Sym2 (Fin n))).filter
        (fun d ↦ ¬ (d.IsDiag ∨ d = e) ∧ #(sym2Finset e ∪ sym2Finset d) = 3)) ≤ 2 * n := by
  induction e using Sym2.ind with | _ u₀ v₀ =>
  have huv : u₀ ≠ v₀ := Sym2.mk_isDiag_iff.not.mp he
  let S₁ : Finset (Sym2 (Fin n)) := (Finset.univ : Finset (Fin n)).image (fun w ↦ s(u₀, w))
  let S₂ : Finset (Sym2 (Fin n)) := (Finset.univ : Finset (Fin n)).image (fun w ↦ s(v₀, w))
  have hsub : ((Finset.univ : Finset (Sym2 (Fin n))).filter
      (fun d ↦ ¬ (d.IsDiag ∨ d = s(u₀, v₀)) ∧ #(sym2Finset s(u₀, v₀) ∪ sym2Finset d) = 3)) ⊆
      S₁ ∪ S₂ := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hd
    rcases hd with ⟨⟨hd_diag, _⟩, hcard3⟩
    induction d using Sym2.ind with | _ a b =>
    have hndisj : ¬ Disjoint (sym2Finset s(u₀, v₀)) (sym2Finset s(a, b)) := by
      intro hdisj
      rw [Finset.card_union_of_disjoint hdisj,
        card_sym2Finset_of_not_isDiag (Sym2.mk_isDiag_iff.not.mpr huv),
        card_sym2Finset_of_not_isDiag hd_diag] at hcard3
      omega
    obtain ⟨z, hze, hzd⟩ := Finset.not_disjoint_iff.mp hndisj
    rw [mem_sym2Finset] at hze hzd
    rw [Finset.mem_union]
    rcases Sym2.mem_iff.mp hze with rfl | rfl
    · left
      rcases Sym2.mem_iff.mp hzd with rfl | rfl
      · exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
      · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, Sym2.eq_swap⟩
    · right
      rcases Sym2.mem_iff.mp hzd with rfl | rfl
      · exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
      · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, Sym2.eq_swap⟩
  calc
    #((Finset.univ : Finset (Sym2 (Fin n))).filter
        (fun d ↦ ¬ (d.IsDiag ∨ d = s(u₀, v₀)) ∧ #(sym2Finset s(u₀, v₀) ∪ sym2Finset d) = 3))
      ≤ #(S₁ ∪ S₂) := Finset.card_le_card hsub
    _ ≤ #S₁ + #S₂ := Finset.card_union_le _ _
    _ ≤ #(Finset.univ : Finset (Fin n)) + #(Finset.univ : Finset (Fin n)) :=
        add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * n := by simp [two_mul]

private lemma card_sym2_le_sq {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Sym2 (Fin n)) ≤ n ^ 2 := by
  rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel]
  have hle : (n + 1) * n ≤ 2 * n ^ 2 := by nlinarith
  omega

private theorem sum_sq_edgeDiffBound_le {h n : ℕ} (hh3 : 3 ≤ h) (hn1 : 1 ≤ n)
    {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) :
    (∑ d : Sym2 (Fin n), (edgeDiffBound n h e d) ^ 2) ≤ 3 * (n : ℝ) ^ (2 * h - 5) := by
  let A₁ : Finset (Sym2 (Fin n)) := Finset.univ.filter
    (fun d ↦ ¬ (d.IsDiag ∨ d = e) ∧ #(sym2Finset e ∪ sym2Finset d) = 3)
  let A₂ : Finset (Sym2 (Fin n)) := Finset.univ.filter
    (fun d ↦ ¬ (d.IsDiag ∨ d = e) ∧ #(sym2Finset e ∪ sym2Finset d) ≠ 3)
  have hpoint : ∀ d : Sym2 (Fin n), (edgeDiffBound n h e d) ^ 2 ≤
      (if d ∈ A₁ then ((n : ℝ) ^ (h - 3)) ^ 2 else 0) +
      (if d ∈ A₂ then (if 4 ≤ h then ((n : ℝ) ^ (h - 4)) ^ 2 else 0) else 0) := by
    intro d
    by_cases htriv : d.IsDiag ∨ d = e
    · have hd1 : d ∉ A₁ := fun hmem ↦ (Finset.mem_filter.mp hmem).2.1 htriv
      have hd2 : d ∉ A₂ := fun hmem ↦ (Finset.mem_filter.mp hmem).2.1 htriv
      rw [edgeDiffBound, ite_eq_left htriv, ite_eq_right hd1, ite_eq_right hd2]
      norm_num
    · by_cases hc3 : #(sym2Finset e ∪ sym2Finset d) = 3
      · have hd1 : d ∈ A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ d, htriv, hc3⟩
        have hd2 : d ∉ A₂ := fun hmem ↦ (Finset.mem_filter.mp hmem).2.2 hc3
        rw [edgeDiffBound, ite_eq_right htriv, ite_eq_left hc3, ite_eq_left hd1,
          ite_eq_right hd2, add_zero]
      · have hd1 : d ∉ A₁ := fun hmem ↦ hc3 (Finset.mem_filter.mp hmem).2.2
        have hd2 : d ∈ A₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ d, htriv, hc3⟩
        rw [edgeDiffBound, ite_eq_right htriv, ite_eq_right hc3, ite_eq_right hd1,
          ite_eq_left hd2, zero_add]
        split_ifs <;> simp
  have hsum₁ : (∑ d : Sym2 (Fin n), if d ∈ A₁ then ((n : ℝ) ^ (h - 3)) ^ 2 else 0) ≤
      2 * (n : ℝ) ^ (2 * h - 5) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
    have hcard : (#A₁ : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast card_filter_incident_le_two_mul he
    calc
      (#A₁ : ℝ) * ((n : ℝ) ^ (h - 3)) ^ 2
        ≤ (2 * (n : ℝ)) * ((n : ℝ) ^ (h - 3)) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = 2 * ((n : ℝ) * (n : ℝ) ^ (2 * (h - 3))) := by
          rw [← pow_mul, mul_comm (h - 3) 2]
          ring
      _ = 2 * (n : ℝ) ^ (2 * h - 5) := by
          rw [← pow_succ']
          congr 2
          omega
  have hsum₂ : (∑ d : Sym2 (Fin n),
      if d ∈ A₂ then (if 4 ≤ h then ((n : ℝ) ^ (h - 4)) ^ 2 else 0) else 0) ≤
      (n : ℝ) ^ (2 * h - 5) := by
    by_cases hh4 : 4 ≤ h
    · simp only [ite_eq_left hh4]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul]
      have hcardA₂ : (#A₂ : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h1 : #A₂ ≤ Fintype.card (Sym2 (Fin n)) := Finset.card_le_univ A₂
        exact_mod_cast h1.trans (card_sym2_le_sq hn1)
      have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hexp_le : 2 * h - 6 ≤ 2 * h - 5 := by omega
      calc
        (#A₂ : ℝ) * ((n : ℝ) ^ (h - 4)) ^ 2
          ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ (h - 4)) ^ 2 :=
            mul_le_mul_of_nonneg_right hcardA₂ (sq_nonneg _)
        _ = (n : ℝ) ^ (2 * h - 6) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
        _ ≤ (n : ℝ) ^ (2 * h - 5) := pow_le_pow_right₀ hn1r hexp_le
    · simp only [ite_eq_right hh4, ite_self, Finset.sum_const_zero]
      positivity
  calc
    (∑ d : Sym2 (Fin n), (edgeDiffBound n h e d) ^ 2)
      ≤ ∑ d : Sym2 (Fin n),
          ((if d ∈ A₁ then ((n : ℝ) ^ (h - 3)) ^ 2 else 0) +
           (if d ∈ A₂ then (if 4 ≤ h then ((n : ℝ) ^ (h - 4)) ^ 2 else 0) else 0)) :=
        Finset.sum_le_sum fun d _ ↦ hpoint d
    _ = (∑ d : Sym2 (Fin n), if d ∈ A₁ then ((n : ℝ) ^ (h - 3)) ^ 2 else 0) +
        (∑ d : Sym2 (Fin n),
          if d ∈ A₂ then (if 4 ≤ h then ((n : ℝ) ^ (h - 4)) ^ 2 else 0) else 0) :=
        Finset.sum_add_distrib
    _ ≤ 2 * (n : ℝ) ^ (2 * h - 5) + (n : ℝ) ^ (2 * h - 5) := add_le_add hsum₁ hsum₂
    _ = 3 * (n : ℝ) ^ (2 * h - 5) := by ring

private lemma sub_pow_le_descFactorial : ∀ m k : ℕ, (m - k) ^ k ≤ m.descFactorial k
  | _, 0 => by simp
  | m, k + 1 => by
      rw [pow_succ, Nat.descFactorial_succ, mul_comm (m - k)]
      have h1 : m - (k + 1) ≤ m - k := Nat.sub_le_sub_left (Nat.le_succ k) m
      have h2 : (m - (k + 1)) ^ k ≤ m.descFactorial k :=
        (Nat.pow_le_pow_left h1 k).trans (sub_pow_le_descFactorial m k)
      exact Nat.mul_le_mul h2 h1

private lemma sub_pow_le_factorial_mul_choose (m k : ℕ) :
    (m - k) ^ k ≤ k.factorial * m.choose k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact sub_pow_le_descFactorial m k

private theorem expectedInducedCopiesThrough_ge_const_mul_pow {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : H.edgeSet.Nonempty) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, 2 * Nat.card W ≤ n →
      c₁ * (n : ℝ) ^ (Nat.card W - 2) ≤ expectedInducedCopiesThrough H n p := by
  set h : ℕ := Nat.card W
  have hh2 : 2 ≤ h := two_le_natCard_of_edgeSet_nonempty hH
  let q : ℝ := ((p : ℝ) * (1 - (p : ℝ))) ^ (h.choose 2)
  have hq : 0 < q := by
    have hsub : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    positivity
  let denom : ℝ := (2 : ℝ) ^ (h - 2) * ((h - 2).factorial : ℝ)
  have hdenom : 0 < denom := by
    have hfac : (0 : ℝ) < ((h - 2).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (h - 2))
    positivity
  refine ⟨q / denom, div_pos hq hdenom, fun n hn ↦ ?_⟩
  have hnh : h ≤ n := by omega
  have hchoose_nat : (n - h) ^ (h - 2) ≤ (h - 2).factorial * (n - 2).choose (h - 2) := by
    have hsub_eq : (n - 2) - (h - 2) = n - h := by omega
    simpa only [hsub_eq] using sub_pow_le_factorial_mul_choose (n - 2) (h - 2)
  have hhalf_le : (n : ℝ) / 2 ≤ ((n - h : ℕ) : ℝ) := by
    have h2 : n ≤ 2 * (n - h) := by omega
    have h2r : (n : ℝ) ≤ 2 * ((n - h : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hpow_le : (n : ℝ) ^ (h - 2) / denom ≤ ((n - 2).choose (h - 2) : ℝ) := by
    have hfac_pos : (0 : ℝ) < ((h - 2).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (h - 2))
    have hdiv_eq : (n : ℝ) ^ (h - 2) / denom =
        ((n : ℝ) / 2) ^ (h - 2) / ((h - 2).factorial : ℝ) := by
      dsimp only [denom]
      rw [div_pow, div_div]
    rw [hdiv_eq, div_le_iff₀ hfac_pos, mul_comm]
    calc
      ((n : ℝ) / 2) ^ (h - 2) ≤ (((n - h : ℕ) : ℝ)) ^ (h - 2) :=
        pow_le_pow_left₀ (by positivity) hhalf_le (h - 2)
      _ ≤ (((h - 2).factorial * (n - 2).choose (h - 2) : ℕ) : ℝ) := by exact_mod_cast hchoose_nat
      _ = ((h - 2).factorial : ℝ) * ((n - 2).choose (h - 2) : ℝ) := by push_cast; rfl
  calc
    (q / denom) * (n : ℝ) ^ (h - 2)
      = ((n : ℝ) ^ (h - 2) / denom) * q := by ring
    _ ≤ ((n - 2).choose (h - 2) : ℝ) * q := mul_le_mul_of_nonneg_right hpow_le hq.le
    _ ≤ expectedInducedCopiesThrough H n p :=
        expectedInducedCopiesThrough_ge_choose_mul hH hnh hp0

/-- **Lemma 2.4** (`\label{l23}`, `exher8.tex:237-269`): for any fixed finite simple graph `H`,
any `ε > 0`, and any `p ∈ (0, 1)`, with high probability in `G(Fin n, p)` as `n → ∞`, every edge
`e` of `G` belongs to at least `(1 - ε) * expectedInducedCopiesThrough H n p` and at most
`(1 + ε) * expectedInducedCopiesThrough H n p` induced copies of `H` in `G`. -/
theorem tendsto_binomialRandom_inducedCopyCountThrough {W : Type*} [Finite W] (H : SimpleGraph W)
    {ε : ℝ} (hε : 0 < ε) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) | ∀ e ∈ G.edgeSet,
          (1 - ε) * expectedInducedCopiesThrough H n p ≤ (inducedCopyCountThrough G H e : ℝ) ∧
          (inducedCopyCountThrough G H e : ℝ) ≤ (1 + ε) * expectedInducedCopiesThrough H n p})
      Filter.atTop (nhds 1) := by
  let Good : ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n) | ∀ e ∈ G.edgeSet,
      (1 - ε) * expectedInducedCopiesThrough H n p ≤ (inducedCopyCountThrough G H e : ℝ) ∧
      (inducedCopyCountThrough G H e : ℝ) ≤ (1 + ε) * expectedInducedCopiesThrough H n p}
  change Filter.Tendsto (fun n : ℕ ↦ (G(Fin n, p)).real (Good n)) Filter.atTop (nhds 1)
  by_cases hH : H.edgeSet.Nonempty
  · by_cases hh3 : 3 ≤ Nat.card W
    · obtain ⟨c₁, hc₁, hμ_lb⟩ := expectedInducedCopiesThrough_ge_const_mul_pow hH hp0 hp1
      set h : ℕ := Nat.card W
      let c₂ : ℝ := 2 * (ε * c₁) ^ 2 / 3
      have hc₂ : 0 < c₂ := by positivity
      have hbad_le : ∀ n : ℕ, 2 * h ≤ n →
          (G(Fin n, p)).real (Good n)ᶜ ≤ 2 * ((n : ℝ) ^ 2 * Real.exp (-c₂ * (n : ℝ))) := by
        intro n hn
        classical
        have hn1 : 1 ≤ n := by omega
        set μ_n : ℝ := expectedInducedCopiesThrough H n p
        have hμ_ge : c₁ * (n : ℝ) ^ (h - 2) ≤ μ_n := hμ_lb n hn
        have hμ_pos : 0 < μ_n :=
          lt_of_lt_of_le (by positivity) hμ_ge
        let ν : Sym2 (Fin n) → Measure Bool := fun _ ↦ bernoulliMeasure true false p
        have hpi_eq : Measure.pi ν = bernoulliHomMeasure (Sym2 (Fin n)) p := by
          rw [bernoulliHomMeasure_def, bernoulliProdMeasure_eq_pi]
        have hmap_pi : (Measure.pi ν).map graphOfConfig = G(Fin n, p) := by
          rw [hpi_eq, map_graphOfConfig_bernoulliHomMeasure]
        have hmGoodc : MeasurableSet (Good n)ᶜ := (Set.toFinite _).measurableSet
        rw [← hmap_pi, measureReal_def,
          Measure.map_apply (measurable_graphOfConfig (Fin n)) hmGoodc, ← measureReal_def]
        let f : Sym2 (Fin n) → (Sym2 (Fin n) → Bool) → ℝ := fun e ω ↦
          (inducedCopyCountThrough (graphOfConfig ω ⊔ SimpleGraph.fromEdgeSet {e}) H e : ℝ)
        let U_n : Finset (Sym2 (Fin n)) := Finset.univ.filter (¬ ·.IsDiag)
        have hpre_sub : graphOfConfig ⁻¹' (Good n)ᶜ ⊆
            ⋃ e ∈ U_n, {ω : Sym2 (Fin n) → Bool | ε * μ_n ≤ |f e ω - μ_n|} := by
          intro ω hω
          simp only [Set.mem_preimage, Set.mem_compl_iff, Good, Set.mem_ofPred_eq,
            not_forall] at hω
          obtain ⟨e, he_mem, hbad⟩ := hω
          have he_nd : ¬ e.IsDiag := (graphOfConfig ω).not_isDiag_of_mem_edgeSet he_mem
          have hωe : ω e = true := (mem_edgeSet_graphOfConfig_iff ω he_nd).mp he_mem
          have hsup : graphOfConfig ω ⊔ SimpleGraph.fromEdgeSet {e} = graphOfConfig ω := by
            rw [graphOfConfig_sup_singleton ω he_nd]
            congr 1
            rw [← hωe, setCoord_self]
          refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_nd⟩) ?_
          simp only [Set.mem_ofPred_eq, f, hsup]
          rw [le_abs]
          rcases not_and_or.mp hbad with hlt | hgt
          · right; linarith
          · left; linarith
        have htail : ∀ e ∈ U_n,
            (Measure.pi ν).real {ω : Sym2 (Fin n) → Bool | ε * μ_n ≤ |f e ω - μ_n|} ≤
              2 * Real.exp (-c₂ * (n : ℝ)) := by
          intro e heU
          have he_nd : ¬ e.IsDiag := (Finset.mem_filter.mp heU).2
          have hf_meas : Measurable (f e) := fun _ _ ↦ by
            rw [measurableSpace_pi_bool_eq_top]
            trivial
          have hbd : HasBoundedDifferences (f e) (edgeDiffBound n h e) :=
            hasBoundedDifferences_edgeInducedCopies H hh3 he_nd
          have hInt : (∫ y, f e y ∂Measure.pi ν) = μ_n := by
            have h1 : μ_n = expectedInducedCopiesGivenEdge H n p e :=
              (expectedInducedCopiesGivenEdge_eq H p he_nd).symm
            rw [h1, expectedInducedCopiesGivenEdge_eq_integral_sup H hp0 he_nd, ← hmap_pi,
              integral_map (measurable_graphOfConfig (Fin n)).aemeasurable
                (measurable_of_countable _).aestronglyMeasurable]
          rw [← hInt]
          by_cases hsum0 : (∑ d : Sym2 (Fin n), (edgeDiffBound n h e d) ^ 2) = 0
          · rw [hbd.measureReal_abs_sub_integral_ge_eq_zero ν hsum0
              (by rw [hInt]; exact mul_pos hε hμ_pos)]
            positivity
          · refine (hbd.measureReal_abs_sub_integral_ge_le ν hf_meas
              (by rw [hInt]; exact mul_nonneg hε.le hμ_pos.le)).trans ?_
            rw [hInt]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            have hsum_nn : 0 ≤ ∑ d : Sym2 (Fin n), (edgeDiffBound n h e d) ^ 2 :=
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            have hsum_pos : 0 < ∑ d : Sym2 (Fin n), (edgeDiffBound n h e d) ^ 2 :=
              lt_of_le_of_ne hsum_nn (Ne.symm hsum0)
            have hsum_ub : (∑ d : Sym2 (Fin n), (edgeDiffBound n h e d) ^ 2) ≤
                3 * (n : ℝ) ^ (2 * h - 5) :=
              sum_sq_edgeDiffBound_le hh3 hn1 he_nd
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
            have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (2 * h - 5) := pow_pos hn_pos _
            have hsq_lb : (ε * c₁) ^ 2 * (n : ℝ) ^ (2 * h - 4) ≤ (ε * μ_n) ^ 2 := by
              have hmul : ε * (c₁ * (n : ℝ) ^ (h - 2)) ≤ ε * μ_n :=
                mul_le_mul_of_nonneg_left hμ_ge hε.le
              have hsq : (ε * (c₁ * (n : ℝ) ^ (h - 2))) ^ 2 ≤ (ε * μ_n) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hmul 2
              refine le_trans ?_ hsq
              have hexp : 2 * h - 4 = 2 * (h - 2) := by omega
              rw [hexp, pow_mul']
              exact le_of_eq (by ring)
            have hpow_split : (n : ℝ) ^ (2 * h - 4) = (n : ℝ) ^ (2 * h - 5) * (n : ℝ) := by
              have hexp : 2 * h - 4 = (2 * h - 5) + 1 := by omega
              rw [hexp, pow_succ]
            have hquot_lb : c₂ * (n : ℝ) ≤
                2 * (ε * μ_n) ^ 2 / (∑ d : Sym2 (Fin n), (edgeDiffBound n h e d) ^ 2) := by
              calc
                c₂ * (n : ℝ)
                  = 2 * ((ε * c₁) ^ 2 * ((n : ℝ) ^ (2 * h - 5) * (n : ℝ))) /
                      (3 * (n : ℝ) ^ (2 * h - 5)) := by
                      dsimp only [c₂]
                      field_simp [hpow_pos.ne']
                _ = 2 * ((ε * c₁) ^ 2 * (n : ℝ) ^ (2 * h - 4)) /
                      (3 * (n : ℝ) ^ (2 * h - 5)) := by rw [hpow_split]
                _ ≤ 2 * (ε * μ_n) ^ 2 / (3 * (n : ℝ) ^ (2 * h - 5)) :=
                    div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hsq_lb (by norm_num)) (by positivity)
                _ ≤ 2 * (ε * μ_n) ^ 2 / (∑ d : Sym2 (Fin n), (edgeDiffBound n h e d) ^ 2) :=
                    div_le_div_of_nonneg_left (by positivity) hsum_pos hsum_ub
            have hneg : -2 * (ε * μ_n) ^ 2 /
                (∑ d : Sym2 (Fin n), (edgeDiffBound n h e d) ^ 2) =
                -(2 * (ε * μ_n) ^ 2 /
                  (∑ d : Sym2 (Fin n), (edgeDiffBound n h e d) ^ 2)) := by ring
            rw [hneg]
            linarith
        have hcard_Un : (#U_n : ℝ) ≤ (n : ℝ) ^ 2 := by
          have h1 : #U_n ≤ Fintype.card (Sym2 (Fin n)) := Finset.card_le_univ U_n
          exact_mod_cast h1.trans (card_sym2_le_sq hn1)
        calc
          (Measure.pi ν).real (graphOfConfig ⁻¹' (Good n)ᶜ)
            ≤ (Measure.pi ν).real
                (⋃ e ∈ U_n, {ω : Sym2 (Fin n) → Bool | ε * μ_n ≤ |f e ω - μ_n|}) :=
              measureReal_mono hpre_sub (measure_ne_top _ _)
          _ ≤ ∑ e ∈ U_n,
                (Measure.pi ν).real {ω : Sym2 (Fin n) → Bool | ε * μ_n ≤ |f e ω - μ_n|} :=
              measureReal_biUnion_finset_le U_n _
          _ ≤ ∑ _ ∈ U_n, 2 * Real.exp (-c₂ * (n : ℝ)) := Finset.sum_le_sum htail
          _ = (#U_n : ℝ) * (2 * Real.exp (-c₂ * (n : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) ^ 2 * (2 * Real.exp (-c₂ * (n : ℝ))) :=
              mul_le_mul_of_nonneg_right hcard_Un (by positivity)
          _ = 2 * ((n : ℝ) ^ 2 * Real.exp (-c₂ * (n : ℝ))) := by ring
      have hdecay : Filter.Tendsto
          (fun n : ℕ ↦ 2 * ((n : ℝ) ^ 2 * Real.exp (-c₂ * (n : ℝ))))
          Filter.atTop (nhds 0) := by
        simpa using ((Real.summable_pow_mul_exp_neg_nat_mul 2 hc₂).tendsto_atTop_zero).const_mul 2
      have hbad_zero : Filter.Tendsto (fun n : ℕ ↦ (G(Fin n, p)).real (Good n)ᶜ)
          Filter.atTop (nhds 0) :=
        squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
          (Filter.eventually_atTop.mpr ⟨2 * h, hbad_le⟩) hdecay
      have hgood_eq : (fun n : ℕ ↦ (G(Fin n, p)).real (Good n)) =
          fun n : ℕ ↦ 1 - (G(Fin n, p)).real (Good n)ᶜ := by
        ext n
        rw [probReal_compl_eq_one_sub (Set.toFinite (Good n)).measurableSet]
        ring
      rw [hgood_eq]
      simpa using tendsto_const_nhds.sub hbad_zero
    · push Not at hh3
      have hW2 : Nat.card W ≤ 2 := by omega
      have hev : (fun n : ℕ ↦ (G(Fin n, p)).real (Good n)) =ᶠ[Filter.atTop] fun _ ↦ (1 : ℝ) := by
        refine Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
        have hμ1 : expectedInducedCopiesThrough H n p = 1 := by
          let e₀ : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
          have he₀ : ¬ e₀.IsDiag := Sym2.mk_isDiag_iff.not.mpr (by simp)
          rw [expectedInducedCopiesThrough_def, dite_eq_left hn,
            expectedInducedCopiesGivenEdge_eq_integral_sup H hp0 he₀]
          have hconst1 : (fun G : SimpleGraph (Fin n) ↦
              (inducedCopyCountThrough (G ⊔ SimpleGraph.fromEdgeSet {e₀}) H e₀ : ℝ)) =
              fun _ ↦ (1 : ℝ) := by
            ext G
            have he_mem : e₀ ∈ (G ⊔ SimpleGraph.fromEdgeSet {e₀}).edgeSet := by
              have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
              simp [e₀, h01]
            rw [inducedCopyCountThrough_eq_one_of_card_le_two hH hW2 _ he_mem, Nat.cast_one]
          rw [hconst1, integral_const, probReal_univ, one_smul]
        have huniv : Good n = Set.univ := by
          ext G
          simp only [Good, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          intro e he
          rw [hμ1, inducedCopyCountThrough_eq_one_of_card_le_two hH hW2 G he, Nat.cast_one]
          constructor <;> linarith
        dsimp only
        rw [huniv, probReal_univ]
      exact hev.tendsto
  · have hμ0 : ∀ n : ℕ, expectedInducedCopiesThrough H n p = 0 := by
      intro n
      rw [expectedInducedCopiesThrough_def]
      split_ifs with hn
      · rw [expectedInducedCopiesGivenEdge_def]
        simp [inducedCopyCountThrough_eq_zero_of_not_nonempty_edgeSet _ hH]
      · rfl
    have huniv : ∀ n : ℕ, Good n = Set.univ := by
      intro n
      ext G
      simp [Good, hμ0 n, inducedCopyCountThrough_eq_zero_of_not_nonempty_edgeSet _ hH]
    simp_rw [huniv, probReal_univ]
    exact tendsto_const_nhds

end Papers.arxiv_2210_12754
