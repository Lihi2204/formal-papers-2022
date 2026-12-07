module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Hudson LaFayette, "The
   $t$-Tone Chromatic Number of Classes of Sparse Graphs", arXiv:2212.00610v2,
   https://arxiv.org/abs/2212.00610. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import Mathlib.Combinatorics.SimpleGraph.Girth

import PaperLib.Combinatorics.StructuralDecomposition.PlanarFaces
import PaperLib.Topology.Path.Arc
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic
import TauCeti.Topology.ConnectedComponents

/-!
# Girth-Dependent Edge and Maximum Average Degree Bounds for Planar Graphs

Establishes the Euler-formula girth edge bound `(g - 2) * |E(G)| + g ≤ g * |V(G)|` and the
corresponding strict maximum average degree bound `mad(G) < 2 * g / (g - 2)` for finite
topologically planar simple graphs of girth at least `g ≥ 3`, specializing to `mad(G) < 12 / 5`
when `12 ≤ G.egirth` as used in the proof of the girth-12 planar case.

## Main declarations

* `Papers.arxiv_2212_00610.IsTopologicallyPlanar.girth_edge_bound`: for any nonempty finite
  topologically planar graph `G` with `(g : ℕ∞) ≤ G.egirth` (`3 ≤ g`),
  `(g - 2) * G.edgeSet.ncard + g ≤ g * Nat.card V`.
* `Papers.arxiv_2212_00610.IsTopologicallyPlanar.maxAverageDegree_lt_of_girth`: for any finite
  topologically planar graph `G` with `(g : ℕ∞) ≤ G.egirth` (`3 ≤ g`),
  `G.maxAverageDegree < (2 * (g : ℝ)) / ((g : ℝ) - 2)`.
* `Papers.arxiv_2212_00610.IsTopologicallyPlanar.maxAverageDegree_lt_twelve_fifths`: for any
  finite topologically planar graph `G` with `(12 : ℕ∞) ≤ G.egirth`, `G.maxAverageDegree < 12 / 5`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00610v2`,
`\label{thm:mad}` / `\label{thm: 2-tone coloring girth 12 graphs}`): the planar girth-12
maximum-average-degree bound `mad(G) < 2 * 12 / (12 - 2) = 12 / 5` cited in the proof of
Theorem 3.5.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2212_00610

open SimpleGraph Topology

section PlanarGirthBounds

variable {V : Type*}

private lemma bridgeless_girth_edge_bound [Finite V] {G : SimpleGraph V} {g : ℕ}
    (hg : 3 ≤ g) (hG : G.IsTopologicallyPlanar) (hconn : G.Connected)
    (hnot_acyc : ¬ G.IsAcyclic) (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (heg : (g : ℕ∞) ≤ G.egirth) :
    (g - 2) * G.edgeSet.ncard + 2 * g ≤ g * Nat.card V := by
  classical
  obtain ⟨ν, γ, hD⟩ := isTopologicallyPlanar_iff.mp hG
  let D := planarDrawingSet G ν γ
  have hD_closed : IsClosed D := isCompact_planarDrawingSet.isClosed
  have hF_fin : Finite (ConnectedComponents ↥Dᶜ) := hD.finite_connectedComponents_compl
  have hEuler :
      Nat.card V + Nat.card (ConnectedComponents ↥Dᶜ) = G.edgeSet.ncard + 2 := by
    have h1 : Nat.card V + Nat.card (ConnectedComponents ↥Dᶜ) =
        G.edgeSet.ncard + 1 + Nat.card G.ConnectedComponent := hD.euler_formula
    have hc : Nat.card G.ConnectedComponent = 1 :=
      SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn
    omega
  have hV_le_E : Nat.card V ≤ G.edgeSet.ncard := by
    have h1 := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_coe_set_eq] at h1
    by_contra hlt
    have hEq : Nat.card G.edgeSet + 1 = Nat.card V := by
      rw [Nat.card_coe_set_eq]
      omega
    exact hnot_acyc
      ((SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hEq⟩).isAcyclic)
  have hF_ge_two : 2 ≤ Nat.card (ConnectedComponents ↥Dᶜ) := by omega
  let _ : Fintype (ConnectedComponents ↥Dᶜ) := Fintype.ofFinite _
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  let Inc : ConnectedComponents ↥Dᶜ → G.edgeSet → Prop :=
    fun f e ↦ (edgeInterior γ e.1 ∩ frontier (faceSet D f)).Nonempty
  have hedge_deg : ∀ e : G.edgeSet,
      (Finset.univ.filter fun f ↦ Inc f e).card = 2 := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨f₁, f₂, hne, _, hinc⟩ := hD.cycle_edge_faces he (hbr s(u, v) he)
    have hset : (Finset.univ.filter fun f ↦ Inc f ⟨s(u, v), he⟩) = {f₁, f₂} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Inc]
      exact hinc f
    rw [hset, Finset.card_pair hne]
  have hface_cycle : ∀ f : ConnectedComponents ↥Dᶜ,
      ∃ (H : SimpleGraph V) (_ : H ≤ G) (v : V) (c : H.Walk v v),
        c.IsCycle ∧
          c.length ≤ (Finset.univ.filter fun e : G.edgeSet ↦ Inc f e).card := by
    intro f
    let Ef : Set (Sym2 V) := {e | ∃ he : e ∈ G.edgeSet, Inc f ⟨e, he⟩}
    let H : SimpleGraph V := G.deleteEdges (G.edgeSet \ Ef)
    have hH_le : H ≤ G := deleteEdges_le _
    have hH_edges : H.edgeSet = Ef := by
      rw [edgeSet_deleteEdges]
      refine sdiff_sdiff_eq_self fun e ⟨he, _⟩ ↦ he
    let γH : ∀ ⦃a b : V⦄, H.Adj a b → _root_.Path (ν a) (ν b) :=
      fun _ _ h' ↦ γ (hH_le h')
    have hDH : H.IsPlanarDrawing ν γH := hD.mono hH_le
    have hfr_sub : frontier (faceSet D f) ⊆ planarDrawingSet H ν γH := by
      intro z hz
      have hzD : z ∈ D := frontier_faceSet_subset hD_closed f hz
      rw [mem_planarDrawingSet_iff] at hzD ⊢
      rcases hzD with hv | ⟨a, b, hab, hz_ab⟩
      · exact Or.inl hv
      · by_cases hza : z = ν a
        · exact Or.inl ⟨a, hza.symm⟩
        · by_cases hzb : z = ν b
          · exact Or.inl ⟨b, hzb.symm⟩
          · have hzioo : z ∈ γ hab '' Set.Ioo (0 : unitInterval) 1 := by
              rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
                (hD.injective_arc hab)]
              exact ⟨hz_ab, fun hm ↦ hm.elim hza hzb⟩
            have hinc_ab : Inc f ⟨s(a, b), hab⟩ :=
              ⟨z, (hD.edgeInterior_mk hab).symm ▸ hzioo, hz⟩
            have hH_adj : H.Adj a b := by
              change s(a, b) ∈ H.edgeSet
              rw [hH_edges]
              exact ⟨hab, hinc_ab⟩
            exact Or.inr ⟨a, b, hH_adj, hz_ab⟩
    have hH_not_acyc : ¬ H.IsAcyclic := by
      intro hacyc
      have hH_euler := hDH.euler_formula
      have hH_forest := hacyc.ncard_edgeSet_add_card_connectedComponent
      have hFH_one :
          Nat.card (ConnectedComponents ↥(planarDrawingSet H ν γH)ᶜ) = 1 := by
        omega
      have hFH_sub : Subsingleton (ConnectedComponents ↥(planarDrawingSet H ν γH)ᶜ) :=
        (Nat.card_eq_one_iff_unique.mp hFH_one).1
      obtain ⟨f', hf'⟩ : ∃ f' : ConnectedComponents ↥Dᶜ, f' ≠ f := by
        have hnt : Nontrivial (ConnectedComponents ↥Dᶜ) := by
          rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]
          omega
        exact exists_ne f
      obtain ⟨x, hx⟩ := nonempty_faceSet f
      obtain ⟨y, hy⟩ := nonempty_faceSet f'
      have hcompl_sub : Dᶜ ⊆ (planarDrawingSet H ν γH)ᶜ :=
        Set.compl_subset_compl.mpr (planarDrawingSet_mono hH_le)
      have hxH : x ∈ (planarDrawingSet H ν γH)ᶜ := hcompl_sub (faceSet_subset_compl f hx)
      have hyH : y ∈ (planarDrawingSet H ν γH)ᶜ := hcompl_sub (faceSet_subset_compl f' hy)
      have hcomp_eq : connectedComponentIn (planarDrawingSet H ν γH)ᶜ x =
          connectedComponentIn (planarDrawingSet H ν γH)ᶜ y :=
        (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hxH hyH).mp
          (Subsingleton.elim _ _)
      have hy_in_comp : y ∈ connectedComponentIn (planarDrawingSet H ν γH)ᶜ x :=
        hcomp_eq ▸ mem_connectedComponentIn hyH
      have hcomp_sub_f :
          connectedComponentIn (planarDrawingSet H ν γH)ᶜ x ⊆ faceSet D f := by
        refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
          (isOpen_faceSet hD_closed f) ⟨x, mem_connectedComponentIn hxH, hx⟩ ?_
        intro z ⟨hzcl, hzcomp⟩
        rw [closure_eq_self_union_frontier] at hzcl
        rcases hzcl with hzf | hzfr
        · exact hzf
        · exact (connectedComponentIn_subset _ _ hzcomp (hfr_sub hzfr)).elim
      have hy_in_f : y ∈ faceSet D f := hcomp_sub_f hy_in_comp
      obtain ⟨xf, hxf, rfl, hfeq⟩ := exists_faceSet_eq_connectedComponentIn f
      obtain ⟨xf', hxf', rfl, hf'eq⟩ := exists_faceSet_eq_connectedComponentIn f'
      rw [hfeq] at hy_in_f
      rw [hf'eq] at hy
      exact hf' (faceSet_injective (by
        rw [hfeq, hf'eq]
        exact (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy_in_f).symm))
    obtain ⟨v, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hH_not_acyc
    refine ⟨H, hH_le, v, c, hc, ?_⟩
    have hcard_c : c.edges.toFinset.card = c.length := by
      rw [List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
    rw [← hcard_c]
    have hsub_fin : c.edges.toFinset ⊆
        (Finset.univ.filter fun e : G.edgeSet ↦ Inc f e).image Subtype.val := by
      intro e he
      rw [List.mem_toFinset] at he
      have heH : e ∈ H.edgeSet := c.edges_subset_edgeSet he
      rw [hH_edges] at heH
      obtain ⟨heG, hinc⟩ := heH
      exact Finset.mem_image.mpr
        ⟨⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, rfl⟩
    exact (Finset.card_le_card hsub_fin).trans Finset.card_image_le
  have hdouble :
      ∑ f : ConnectedComponents ↥Dᶜ,
          (Finset.univ.filter fun e : G.edgeSet ↦ Inc f e).card =
        2 * G.edgeSet.ncard := by
    have hcomm :
        ∑ f : ConnectedComponents ↥Dᶜ,
            (Finset.univ.filter fun e : G.edgeSet ↦ Inc f e).card =
          ∑ e : G.edgeSet,
            (Finset.univ.filter fun f : ConnectedComponents ↥Dᶜ ↦ Inc f e).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hcomm]
    simp only [hedge_deg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsum :
      ∑ _f : ConnectedComponents ↥Dᶜ, g ≤
        ∑ f : ConnectedComponents ↥Dᶜ,
          (Finset.univ.filter fun e : G.edgeSet ↦ Inc f e).card := by
    refine Finset.sum_le_sum fun f _ ↦ ?_
    obtain ⟨H, hH_le, _, c, hc, hle⟩ := hface_cycle f
    have hgc : (g : ℕ∞) ≤ (c.length : ℕ∞) :=
      heg.trans ((egirth_anti hH_le).trans hc.egirth_le_length)
    exact (Nat.cast_le.mp hgc).trans hle
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    hdouble, mul_comm] at hsum
  have hg_split : (g - 2) + 2 = g := by omega
  have hmul : g * Nat.card V + g * Nat.card (ConnectedComponents ↥Dᶜ) =
      (g - 2) * G.edgeSet.ncard + 2 * G.edgeSet.ncard + 2 * g := by
    calc
      g * Nat.card V + g * Nat.card (ConnectedComponents ↥Dᶜ)
          = g * (Nat.card V + Nat.card (ConnectedComponents ↥Dᶜ)) := by ring
      _ = g * (G.edgeSet.ncard + 2) := by rw [hEuler]
      _ = ((g - 2) + 2) * G.edgeSet.ncard + 2 * g := by rw [hg_split]; ring
      _ = (g - 2) * G.edgeSet.ncard + 2 * G.edgeSet.ncard + 2 * g := by ring
  omega

private lemma ncard_edgeSet_partition [Finite V] {H : SimpleGraph V} {S : Set V}
    (hS : ∀ ⦃a b : V⦄, H.Adj a b → (a ∈ S ↔ b ∈ S)) :
    H.edgeSet.ncard = (H.induce S).edgeSet.ncard + (H.induce Sᶜ).edgeSet.ncard := by
  let ES : Set (Sym2 V) := {e ∈ H.edgeSet | ∀ x ∈ e, x ∈ S}
  let ESc : Set (Sym2 V) := {e ∈ H.edgeSet | ∀ x ∈ e, x ∈ Sᶜ}
  have hunion : ES ∪ ESc = H.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_union, Set.mem_ofPred_eq, mem_edgeSet, Sym2.mem_iff,
      Set.mem_compl_iff, ES, ESc]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hab
      by_cases ha : a ∈ S
      · left
        exact ⟨hab, fun x hx ↦ hx.elim (fun h ↦ h ▸ ha) fun h ↦ h ▸ (hS hab).mp ha⟩
      · right
        exact ⟨hab, fun x hx ↦
          hx.elim (fun h ↦ h ▸ ha) fun h hb ↦ ha ((hS hab).mpr (h ▸ hb))⟩
  have hdisj : Disjoint ES ESc := by
    refine Set.disjoint_left.mpr fun e h1 h2 ↦ ?_
    induction e using Sym2.ind with | _ a b =>
    exact h2.2 a (Sym2.mem_mk_left a b) (h1.2 a (Sym2.mem_mk_left a b))
  have hcard_eq : ∀ (T : Set V), (H.induce T).edgeSet.ncard =
      ({e ∈ H.edgeSet | ∀ x ∈ e, x ∈ T} : Set (Sym2 V)).ncard := by
    intro T
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    let f : (H.induce T).edgeSet → {e ∈ H.edgeSet | ∀ x ∈ e, x ∈ T} := fun ⟨e, he⟩ ↦
      ⟨Sym2.map Subtype.val e, by
        induction e using Sym2.ind with | _ a b =>
        refine ⟨he, fun x hx ↦ ?_⟩
        obtain ⟨y, _, rfl⟩ := Sym2.mem_map.mp hx
        exact y.2⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun ⟨e₁, _⟩ ⟨e₂, _⟩ hEq ↦ Subtype.ext ?_, fun ⟨e, heH, heT⟩ ↦ ?_⟩
      · exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hEq)
      · induction e using Sym2.ind with | _ a b =>
        have ha : a ∈ T := heT a (Sym2.mem_mk_left a b)
        have hb : b ∈ T := heT b (Sym2.mem_mk_right a b)
        exact ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), heH⟩, rfl⟩
    exact Nat.card_congr (Equiv.ofBijective f hf_bij)
  rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite ES) (Set.toFinite ESc),
    hcard_eq S, hcard_eq Sᶜ]

private lemma induce_egirth_ge {G : SimpleGraph V} {g : ℕ} (heg : (g : ℕ∞) ≤ G.egirth)
    (T : Set V) : (g : ℕ∞) ≤ (G.induce T).egirth :=
  heg.trans (SimpleGraph.IsContained.egirth_le ⟨(SimpleGraph.Embedding.induce T).toCopy⟩)

private lemma girth_edge_bound_aux :
    ∀ (n : ℕ) {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V} {g : ℕ},
      Nat.card V = n → 3 ≤ g → G.IsTopologicallyPlanar → (g : ℕ∞) ≤ G.egirth →
      (g - 2) * G.edgeSet.ncard + g ≤ g * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ hneV G g hcard hg hG heg
    by_cases hacyc : G.IsAcyclic
    · have hV_pos : 1 ≤ n := hcard ▸ Nat.card_pos
      have hforest : G.edgeSet.ncard + 1 ≤ n :=
        hcard ▸ hacyc.ncard_edgeSet_add_one_le_card
      have hmul : (g - 2) * G.edgeSet.ncard ≤ (g - 2) * (n - 1) :=
        Nat.mul_le_mul_left (g - 2) (by omega)
      have htree : (g - 2) * (n - 1) + g ≤ g * n := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        obtain ⟨k, rfl⟩ : ∃ k, g = k + 3 := ⟨g - 3, by omega⟩
        rw [show k + 3 - 2 = k + 1 by omega, show m + 1 - 1 = m by omega]
        have hkm : (k + 1) * m ≤ (k + 3) * m := Nat.mul_le_mul_right m (by omega)
        linarith
      omega
    · have hsplit : ∀ (S : Set V) (k : ℕ), S.Nonempty → Sᶜ.Nonempty → k ≤ 1 →
          G.edgeSet.ncard = (G.induce S).edgeSet.ncard + (G.induce Sᶜ).edgeSet.ncard + k →
          (g - 2) * G.edgeSet.ncard + g ≤ g * n := by
        intro S k hSne hScne hk hedge
        have hsumV : Nat.card S + Nat.card (Sᶜ : Set V) = n := by
          rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← hcard]
          exact Set.ncard_add_ncard_compl S
        have hS_pos : 0 < Nat.card S := by
          rw [Nat.card_coe_set_eq]
          exact (Set.ncard_pos (Set.toFinite S)).mpr hSne
        have hSc_pos : 0 < Nat.card (Sᶜ : Set V) := by
          rw [Nat.card_coe_set_eq]
          exact (Set.ncard_pos (Set.toFinite Sᶜ)).mpr hScne
        have : Nonempty S := hSne.to_subtype
        have : Nonempty (Sᶜ : Set V) := hScne.to_subtype
        have hS_lt : Nat.card S < n := by omega
        have hSc_lt : Nat.card (Sᶜ : Set V) < n := by omega
        have ihS := ih (Nat.card S) hS_lt rfl hg (hG.induce S) (induce_egirth_ge heg S)
        have ihSc :=
          ih (Nat.card (Sᶜ : Set V)) hSc_lt rfl hg (hG.induce Sᶜ) (induce_egirth_ge heg Sᶜ)
        have hmul_k : (g - 2) * k ≤ g - 2 := by
          calc
            (g - 2) * k ≤ (g - 2) * 1 := Nat.mul_le_mul_left (g - 2) hk
            _ = g - 2 := mul_one _
        have hcomb : (g - 2) * G.edgeSet.ncard + 2 * g =
            ((g - 2) * (G.induce S).edgeSet.ncard + g) +
              ((g - 2) * (G.induce Sᶜ).edgeSet.ncard + g) + (g - 2) * k := by
          rw [hedge]
          ring
        have hrhs : g * n = g * Nat.card S + g * Nat.card (Sᶜ : Set V) := by
          rw [← hsumV]
          ring
        omega
      by_cases hconn : G.Connected
      · by_cases hbr : ∃ e ∈ G.edgeSet, G.IsBridge e
        · obtain ⟨e, he, hbe⟩ := hbr
          induction e using Sym2.ind with | _ u v =>
          let H := G.deleteEdges {s(u, v)}
          let S : Set V := {w : V | H.Reachable u w}
          have hnot_reach : ¬ H.Reachable u v := (isBridge_iff (G := G)).mp hbe
          have hS_closed : ∀ ⦃a b : V⦄, H.Adj a b → (a ∈ S ↔ b ∈ S) := fun a b hab ↦
            ⟨fun ha ↦ ha.trans hab.reachable, fun hb ↦ hb.trans hab.symm.reachable⟩
          have hHS : H.induce S = G.induce S := by
            ext ⟨a, ha⟩ ⟨b, hb⟩
            simp only [induce_adj, H, deleteEdges_adj, Set.mem_singleton_iff,
              and_iff_left_iff_imp]
            intro _ heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnot_reach hb
            · exact hnot_reach ha
          have hHSc : H.induce Sᶜ = G.induce Sᶜ := by
            ext ⟨a, ha⟩ ⟨b, hb⟩
            simp only [induce_adj, H, deleteEdges_adj, Set.mem_singleton_iff,
              and_iff_left_iff_imp]
            intro _ heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ha (SimpleGraph.Reachable.refl _)
            · exact hb (SimpleGraph.Reachable.refl _)
          have hedge : G.edgeSet.ncard =
              (G.induce S).edgeSet.ncard + (G.induce Sᶜ).edgeSet.ncard + 1 := by
            have h1 : H.edgeSet = G.edgeSet \ {s(u, v)} := edgeSet_deleteEdges {s(u, v)}
            have h2 := Set.ncard_sdiff_singleton_add_one he (Set.toFinite G.edgeSet)
            rw [← h1, ncard_edgeSet_partition hS_closed, hHS, hHSc] at h2
            exact h2.symm
          exact hsplit S 1 ⟨u, SimpleGraph.Reachable.refl u⟩ ⟨v, hnot_reach⟩ le_rfl hedge
        · push Not at hbr
          have hres := bridgeless_girth_edge_bound hg hG hconn hacyc hbr heg
          rw [hcard] at hres
          omega
      · obtain ⟨v₀⟩ := hneV
        let S : Set V := {w : V | G.Reachable v₀ w}
        have hScne : Sᶜ.Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
          refine hconn (@SimpleGraph.Connected.mk _ G (fun a b ↦ ?_) ⟨v₀⟩)
          have ha : G.Reachable v₀ a := by
            change a ∈ S
            rw [hempty]
            trivial
          have hb : G.Reachable v₀ b := by
            change b ∈ S
            rw [hempty]
            trivial
          exact ha.symm.trans hb
        have hS_closed : ∀ ⦃a b : V⦄, G.Adj a b → (a ∈ S ↔ b ∈ S) := fun a b hab ↦
          ⟨fun ha ↦ ha.trans hab.reachable, fun hb ↦ hb.trans hab.symm.reachable⟩
        have hedge : G.edgeSet.ncard =
            (G.induce S).edgeSet.ncard + (G.induce Sᶜ).edgeSet.ncard + 0 := by
          rw [add_zero]
          exact ncard_edgeSet_partition hS_closed
        exact hsplit S 0 ⟨v₀, SimpleGraph.Reachable.refl v₀⟩ hScne (Nat.zero_le 1) hedge

/-- **Planar Girth Edge Bound**: every nonempty finite topologically planar graph `G` with
`(g : ℕ∞) ≤ G.egirth` and `3 ≤ g` satisfies `(g - 2) * |E(G)| + g ≤ g * |V(G)|`. -/
theorem IsTopologicallyPlanar.girth_edge_bound [Finite V] [Nonempty V] {G : SimpleGraph V}
    {g : ℕ} (hg : 3 ≤ g) (hG : G.IsTopologicallyPlanar) (heg : (g : ℕ∞) ≤ G.egirth) :
    (g - 2) * G.edgeSet.ncard + g ≤ g * Nat.card V :=
  girth_edge_bound_aux (Nat.card V) rfl hg hG heg

/-- **Planar Girth Maximum Average Degree Bound**: every finite topologically planar graph `G`
with `(g : ℕ∞) ≤ G.egirth` and `3 ≤ g` satisfies `G.maxAverageDegree < 2 * g / (g - 2)`. -/
theorem IsTopologicallyPlanar.maxAverageDegree_lt_of_girth [Fintype V] {G : SimpleGraph V}
    {g : ℕ} (hg : 3 ≤ g) (hG : G.IsTopologicallyPlanar) (heg : (g : ℕ∞) ≤ G.egirth) :
    G.maxAverageDegree < (2 * (g : ℝ)) / ((g : ℝ) - 2) := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hg2_pos : (0 : ℝ) < (g : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  cases isEmpty_or_nonempty V
  · rw [G.maxAverageDegree_eq_zero_of_isEmpty]
    exact div_pos (mul_pos zero_lt_two hg_pos) hg2_pos
  · classical
    rw [G.maxAverageDegree_lt_iff]
    intro S hS
    have : Nonempty (S : Set V) := hS.coe_sort
    have hbound := IsTopologicallyPlanar.girth_edge_bound hg (hG.induce (S : Set V))
      (induce_egirth_ge heg (S : Set V))
    rw [← (G.induce (S : Set V)).coe_edgeFinset, Set.ncard_coe_finset, Nat.card_coe_set_eq,
      Set.ncard_coe_finset] at hbound
    have hcast :
        ((g : ℝ) - 2) * (#(G.induce (S : Set V)).edgeFinset : ℝ) + (g : ℝ) ≤
          (g : ℝ) * (#S : ℝ) := by
      have hcast' :
          (((g - 2 : ℕ) : ℝ)) * (#(G.induce (S : Set V)).edgeFinset : ℝ) + (g : ℝ) ≤
            (g : ℝ) * (#S : ℝ) := by
        exact_mod_cast hbound
      rwa [Nat.cast_sub (by omega : 2 ≤ g), Nat.cast_ofNat] at hcast'
    have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
    rw [G.inducedAverageDegree_eq_two_mul_card_edgeFinset_div S, div_lt_div_iff₀ hS_pos hg2_pos]
    linarith

/-- **Planar Girth-12 Maximum Average Degree Bound**: every finite topologically planar graph `G`
with girth at least `12` (`(12 : ℕ∞) ≤ G.egirth`) satisfies `G.maxAverageDegree < 12 / 5`. -/
theorem IsTopologicallyPlanar.maxAverageDegree_lt_twelve_fifths [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (heg : (12 : ℕ∞) ≤ G.egirth) :
    G.maxAverageDegree < 12 / 5 :=
  lt_of_lt_of_eq (IsTopologicallyPlanar.maxAverageDegree_lt_of_girth (by decide) hG heg)
    (by norm_num)

end PlanarGirthBounds

end Papers.arxiv_2212_00610
