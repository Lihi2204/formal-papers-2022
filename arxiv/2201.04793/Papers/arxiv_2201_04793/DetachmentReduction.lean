module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Bahmanian, "Ryser's Theorem for
   $\rho$-latin Rectangles", arXiv:2201.04793, https://arxiv.org/abs/2201.04793. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_04793.AuxGraphs

import PaperLib.Combinatorics.SimpleGraph.MultigraphDetachment.EquitableSplit
import Mathlib.Data.Fintype.Sigma

/-!
# Theorem 2.2 and the Detachment Reduction

Formalizes Theorem 2.2 (existence of $\rho$-latin squares via equitable two-vertex detachment) and
the Section 4 detachment reduction showing that an $r \times s$ $\rho$-latin rectangle can be
completed to an $n \times n$ $\rho$-latin square if and only if condition `(colorcon3)`
(`HasAuxSubgraph`) holds, from Amin Bahmanian's "Ryser's Theorem for $\rho$-latin Rectangles"
(`arXiv:2201.04793`, 2022-01-13).

## Main declarations

- `Papers.arxiv_2201_04793.exists_rhoLatinSquare`: Theorem 2.2,
  existence of a $\rho$-latin square of order $n$ for every valid multiplicity vector $\rho$.
- `Papers.arxiv_2201_04793.canCompleteRhoLatinFin_iff_hasAuxSubgraph`: Section 4 equivalence
  between $\rho$-latin rectangle completion and `HasAuxSubgraph`.

## Source correspondence

`Ryser_s_Theorem_and_Latinized_Rectangles.tex` (`arXiv:2201.04793`):
- Section 2, Theorem  (lines 182–187): `exists_rhoLatinSquare`.
- Section 4 (lines 343–423): `canCompleteRhoLatinFin_iff_hasAuxSubgraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_04793

open LatinSquare
open PaperLib.Nat (IsApproxDiv isApproxDiv_iff isApproxDiv_le_one_of_le)
open PaperLib.Graph (colorSubgraph colorSubgraph_isLink_iff colorSubgraph_isSpanningSubgraph
  finite_edgeSet_colorSubgraph mem_edgeSet_colorSubgraph_iff)
open scoped Graph

/-! ### Private detachment, coloring, and biadjacency utilities -/

section DetachmentHelpers

private lemma eq_one_of_isApproxDiv_self {x p : ℕ} (hp : 0 < p) (h : IsApproxDiv x p p) :
    x = 1 := by
  rw [isApproxDiv_iff] at h
  have h1 : p / p = 1 := Nat.div_self hp
  have h2 : (p + p - 1) / p = 1 := by
    rw [show p + p - 1 = p + (p - 1) by omega, Nat.add_div_left _ hp, Nat.div_eq_of_lt (by omega)]
  omega

private lemma eq_of_le_of_sum_eq {ι : Type*} [Fintype ι] {f g : ι → ℕ}
    (hle : ∀ i, f i ≤ g i) (hsum : ∑ i, f i = ∑ i, g i) (i : ι) : f i = g i :=
  (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun x _ ↦ hle x).mp hsum i (Finset.mem_univ i)

private lemma ncard_biUnion_finset {ι β : Type*} (s : Finset ι) (f : ι → Set β)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfs : (⋃ i ∈ s, f i).Finite :=
      s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hd : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hd hfa hfs,
      ih (hdisj.subset (by simp)) (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))]

private lemma exists_coloring_of_sum_eq {k N : ℕ} (m : Fin k → ℕ)
    (hsum : ∑ ℓ : Fin k, m ℓ = N) :
    ∃ f : Fin N → Fin k,
      ∀ ℓ : Fin k, (Finset.univ.filter fun t : Fin N ↦ f t = ℓ).card = m ℓ := by
  classical
  let S := Σ ℓ : Fin k, Fin (m ℓ)
  let e : Fin N ≃ S := Fintype.equivOfCardEq (by simp [S, Fintype.card_sigma, hsum])
  refine ⟨fun t ↦ (e t).1, fun ℓ ↦ ?_⟩
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (m ℓ))))
    (fun t ht ↦ cast (congrArg (fun a ↦ Fin (m a)) (Finset.mem_filter.mp ht).2) (e t).2)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans (by simp)
  · intro t₁ ht₁ t₂ ht₂ hcast
    have h1 : (e t₁).1 = ℓ := (Finset.mem_filter.mp ht₁).2
    have h2 : (e t₂).1 = ℓ := (Finset.mem_filter.mp ht₂).2
    apply e.injective
    apply Sigma.ext (h1.trans h2.symm)
    exact (heq_of_eqRec_eq (by rw [h1]) rfl).trans
      ((heq_of_eq hcast).trans (heq_of_eqRec_eq (by rw [h2]) rfl).symm)
  · intro x _
    refine ⟨e.symm ⟨ℓ, x⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
    have he : e (e.symm ⟨ℓ, x⟩) = ⟨ℓ, x⟩ := e.apply_symm_apply _
    exact eq_of_heq ((cast_heq _ _).trans (by rw [he]))

private def biadjColoring {X Y : Type*} {k : ℕ} (A : Matrix X Y ℕ)
    (col : ∀ x y, Fin (A x y) → Fin k) : E(Graph.ofBiadjMatrix A) → Fin k :=
  fun e ↦ col e.1.1 e.1.2.1 ⟨e.1.2.2, (Graph.mem_edgeSet_ofBiadjMatrix_iff A e.1).mp e.2⟩

private lemma edgeMultiplicity_colorSubgraph_biadjColoring {X Y : Type*} {k : ℕ}
    (A : Matrix X Y ℕ) (col : ∀ x y, Fin (A x y) → Fin k) (x : X) (y : Y) (ℓ : Fin k) :
    (colorSubgraph (Graph.ofBiadjMatrix A) (biadjColoring A col) ℓ).edgeMultiplicity
        (.inl x) (.inr y) =
      (Finset.univ.filter fun t : Fin (A x y) ↦ col x y t = ℓ).card := by
  classical
  rw [Graph.edgeMultiplicity_def]
  let S : Finset (Fin (A x y)) := Finset.univ.filter fun t : Fin (A x y) ↦ col x y t = ℓ
  let φ : Fin (A x y) → X × Y × ℕ := fun t ↦ (x, y, t.1)
  have hset :
      (colorSubgraph (Graph.ofBiadjMatrix A) (biadjColoring A col) ℓ).linkEdgeSet
        (.inl x) (.inr y) = φ '' (S : Set (Fin (A x y))) := by
    ext e
    simp only [Graph.mem_linkEdgeSet_iff, colorSubgraph_isLink_iff,
      Graph.isLink_ofBiadjMatrix_iff, biadjColoring, Set.mem_image, Finset.mem_coe, S,
      Finset.mem_filter, Finset.mem_univ, true_and, φ]
    constructor
    · rintro ⟨⟨hlt, ⟨hx, hy⟩ | ⟨habs, _⟩⟩, hcol⟩
      · rcases e with ⟨ex, ey, ek⟩
        have hxe : ex = x := (Sum.inl.inj hx).symm
        have hye : ey = y := (Sum.inr.inj hy).symm
        subst hxe; subst hye; exact ⟨⟨ek, hlt⟩, hcol, rfl⟩
      · cases habs
    · rintro ⟨t, hcol, rfl⟩; exact ⟨⟨t.2, Or.inl ⟨rfl, rfl⟩⟩, hcol⟩
  rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦ Fin.ext (Prod.mk.inj (Prod.mk.inj h).2).2),
    Set.ncard_coe_finset]

private lemma ncard_edgeSet_of_isSpanningSubgraph_ofBiadjMatrix {X Y : Type*} [Fintype X]
    [Fintype Y] {A : Matrix X Y ℕ} {H : Graph (X ⊕ Y) (X × Y × ℕ)}
    (hH : H ≤s Graph.ofBiadjMatrix A) :
    E(H).ncard = ∑ x : X, ∑ y : Y, H.edgeMultiplicity (.inl x) (.inr y) := by
  classical
  have hfinH : E(H).Finite := (Graph.finite_edgeSet_ofBiadjMatrix A).subset hH.le.edgeSet_mono
  have hEq : E(H) = ⋃ p ∈ (Finset.univ : Finset (X × Y)), H.linkEdgeSet (.inl p.1) (.inr p.2) := by
    ext e
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Graph.mem_linkEdgeSet_iff]
    refine ⟨fun he ↦ ?_, fun ⟨_, hp⟩ ↦ hp.edge_mem⟩
    obtain ⟨u, v, huv⟩ := H.exists_isLink_of_mem_edgeSet he
    have hG := (Graph.isLink_ofBiadjMatrix_iff A e u v).mp (huv.mono hH.le)
    rcases hG.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(e.1, e.2.1), huv⟩
    · exact ⟨(e.1, e.2.1), huv.symm⟩
  have hdisj : ((Finset.univ : Finset (X × Y)) : Set (X × Y)).PairwiseDisjoint
      (fun p ↦ H.linkEdgeSet (.inl p.1) (.inr p.2)) := by
    intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro e he₁ he₂
    have h1 := ((Graph.mem_linkEdgeSet_iff H _ _ e).mp he₁).mono hH.le
    have h2 := ((Graph.mem_linkEdgeSet_iff H _ _ e).mp he₂).mono hH.le
    rw [Graph.isLink_ofBiadjMatrix_iff] at h1 h2
    rcases h1.2 with ⟨hx1, hy1⟩ | ⟨habs, _⟩
    · rcases h2.2 with ⟨hx2, hy2⟩ | ⟨habs, _⟩
      · exact hne (Prod.ext ((Sum.inl.inj hx1).trans (Sum.inl.inj hx2).symm)
          ((Sum.inr.inj hy1).trans (Sum.inr.inj hy2).symm))
      · cases habs
    · cases habs
  rw [hEq, ncard_biUnion_finset _ _ hdisj (fun p _ ↦ Graph.finite_linkEdgeSet hfinH _ _)]
  simp_rw [← Graph.edgeMultiplicity_def]
  exact Fintype.sum_prod_type _

private lemma degree_colorSubgraph_biadjColoring_inl {X Y : Type*} [Finite X] [Fintype Y] {k : ℕ}
    (A : Matrix X Y ℕ) (col : ∀ x y, Fin (A x y) → Fin k) (x : X) (ℓ : Fin k) :
    (colorSubgraph (Graph.ofBiadjMatrix A) (biadjColoring A col) ℓ).degree (.inl x) =
      ∑ y : Y, (Finset.univ.filter fun t : Fin (A x y) ↦ col x y t = ℓ).card := by
  rw [degree_of_isSpanningSubgraph_ofBiadjMatrix_inl (colorSubgraph_isSpanningSubgraph _ _ _)]
  exact Finset.sum_congr rfl fun y _ ↦ edgeMultiplicity_colorSubgraph_biadjColoring A col x y ℓ

private lemma degree_colorSubgraph_biadjColoring_inr {X Y : Type*} [Fintype X] [Finite Y] {k : ℕ}
    (A : Matrix X Y ℕ) (col : ∀ x y, Fin (A x y) → Fin k) (y : Y) (ℓ : Fin k) :
    (colorSubgraph (Graph.ofBiadjMatrix A) (biadjColoring A col) ℓ).degree (.inr y) =
      ∑ x : X, (Finset.univ.filter fun t : Fin (A x y) ↦ col x y t = ℓ).card := by
  rw [degree_of_isSpanningSubgraph_ofBiadjMatrix_inr (colorSubgraph_isSpanningSubgraph _ _ _)]
  exact Finset.sum_congr rfl fun x _ ↦ edgeMultiplicity_colorSubgraph_biadjColoring A col x y ℓ

private lemma ncard_edgeSet_colorSubgraph_biadjColoring {X Y : Type*} [Fintype X] [Fintype Y]
    {k : ℕ} (A : Matrix X Y ℕ) (col : ∀ x y, Fin (A x y) → Fin k) (ℓ : Fin k) :
    E(colorSubgraph (Graph.ofBiadjMatrix A) (biadjColoring A col) ℓ).ncard =
      ∑ x : X, ∑ y : Y, (Finset.univ.filter fun t : Fin (A x y) ↦ col x y t = ℓ).card := by
  rw [ncard_edgeSet_of_isSpanningSubgraph_ofBiadjMatrix
    (colorSubgraph_isSpanningSubgraph _ _ _)]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    edgeMultiplicity_colorSubgraph_biadjColoring A col x y ℓ

private noncomputable def uniqueLinkEdge {α β : Type*} (F : Graph α β) (u v : α)
    (h : F.edgeMultiplicity u v = 1) : β :=
  (Set.ncard_eq_one.mp (Graph.edgeMultiplicity_def F u v ▸ h)).choose

private lemma uniqueLinkEdge_isLink {α β : Type*} (F : Graph α β) (u v : α)
    (h : F.edgeMultiplicity u v = 1) : F.IsLink (uniqueLinkEdge F u v h) u v := by
  have hspec : F.linkEdgeSet u v = {uniqueLinkEdge F u v h} :=
    (Set.ncard_eq_one.mp (Graph.edgeMultiplicity_def F u v ▸ h)).choose_spec
  exact (Graph.mem_linkEdgeSet_iff F u v _).mp (hspec.symm ▸ Set.mem_singleton _)

private noncomputable def uniqueLinkColor {α β κ : Type*} (F : Graph α β) (c' : E(F) → κ)
    (u v : α) (h : F.edgeMultiplicity u v = 1) : κ :=
  c' ⟨uniqueLinkEdge F u v h, (uniqueLinkEdge_isLink F u v h).edge_mem⟩

private lemma eq_of_degree_colorSubgraph_le_one {α β κ : Type*} {F : Graph α β} [Finite E(F)]
    {c' : E(F) → κ} {u v₁ v₂ : α} {e₁ e₂ : β} {ℓ : κ}
    (hdeg : (colorSubgraph F c' ℓ).degree u ≤ 1)
    (h₁ : F.IsLink e₁ u v₁) (h₂ : F.IsLink e₂ u v₂)
    (hc₁ : c' ⟨e₁, h₁.edge_mem⟩ = ℓ) (hc₂ : c' ⟨e₂, h₂.edge_mem⟩ = ℓ) : v₁ = v₂ := by
  by_contra hne
  have hene : e₁ ≠ e₂ := fun heq ↦
    Set.disjoint_left.mp (Graph.disjoint_linkEdgeSet_of_ne_right F u hne)
      ((Graph.mem_linkEdgeSet_iff F u v₁ e₁).mpr h₁)
      ((Graph.mem_linkEdgeSet_iff F u v₂ e₁).mpr (heq ▸ h₂))
  have hsub : ({e₁, e₂} : Set β) ⊆ (colorSubgraph F c' ℓ).incidenceSet u := by
    intro e he; rcases he with rfl | rfl
    · exact ((colorSubgraph_isLink_iff F c' ℓ e u v₁).mpr ⟨h₁, hc₁⟩).inc_left
    · exact ((colorSubgraph_isLink_iff F c' ℓ e u v₂).mpr ⟨h₂, hc₂⟩).inc_left
  have : Finite E(colorSubgraph F c' ℓ) := (finite_edgeSet_colorSubgraph F c' ℓ).to_subtype
  have hfinInc : ((colorSubgraph F c' ℓ).incidenceSet u).Finite :=
    (finite_edgeSet_colorSubgraph F c' ℓ).subset fun _ h ↦ h.edge_mem
  have hcard : 2 ≤ ((colorSubgraph F c' ℓ).incidenceSet u).ncard :=
    (Set.ncard_pair hene).symm.le.trans (Set.ncard_le_ncard hsub hfinInc)
  have hdeg_ge : ((colorSubgraph F c' ℓ).incidenceSet u).ncard ≤
      (colorSubgraph F c' ℓ).degree u := by
    rw [Graph.degree_eq_ncard_add_ncard_of_finite]; omega
  omega

private lemma degree_colorSubgraph_pos_of_isLink {α β κ : Type*} {F : Graph α β} [Finite E(F)]
    {c' : E(F) → κ} {u v : α} {e : β} {ℓ : κ}
    (hlink : F.IsLink e u v) (hc : c' ⟨e, hlink.edge_mem⟩ = ℓ) :
    1 ≤ (colorSubgraph F c' ℓ).degree u := by
  have : Finite E(colorSubgraph F c' ℓ) := (finite_edgeSet_colorSubgraph F c' ℓ).to_subtype
  have hfinInc : ((colorSubgraph F c' ℓ).incidenceSet u).Finite :=
    (finite_edgeSet_colorSubgraph F c' ℓ).subset fun _ h ↦ h.edge_mem
  have hinc : e ∈ (colorSubgraph F c' ℓ).incidenceSet u :=
    ((colorSubgraph_isLink_iff F c' ℓ e u v).mpr ⟨hlink, hc⟩).inc_left
  have hpos : 0 < ((colorSubgraph F c' ℓ).incidenceSet u).ncard :=
    (Set.ncard_pos hfinInc).mpr ⟨e, hinc⟩
  rw [Graph.degree_eq_ncard_add_ncard_of_finite]; omega

private lemma card_le_ncard_of_inj_mem {ι β : Type*} (s : Finset ι) (T : Set β) (hT : T.Finite)
    (f : ∀ x ∈ s, β) (hmap : ∀ x (hx : x ∈ s), f x hx ∈ T)
    (hinj : ∀ x₁ (hx₁ : x₁ ∈ s) x₂ (hx₂ : x₂ ∈ s), f x₁ hx₁ = f x₂ hx₂ → x₁ = x₂) :
    s.card ≤ T.ncard := by
  classical
  let s' : Finset β := s.attach.image fun x ↦ f x.1 x.2
  have hsub : (s' : Set β) ⊆ T := by
    intro b hb
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    exact hmap x.1 x.2
  have hcard : s.card = s'.card := by
    rw [← Finset.card_attach (s := s)]
    exact (Finset.card_image_of_injective _ fun x₁ x₂ h ↦
      Subtype.ext (hinj x₁.1 x₁.2 x₂.1 x₂.2 h)).symm
  rw [hcard, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub hT

private lemma canComplete_of_detachment_fill {α β : Type*} {r s n k : ℕ}
    (hr : r ≤ n) (hs : s ≤ n) {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k}
    (hρ : IsRhoMultiplicity n ρ) (hL : IsRhoLatinRect ρ L)
    (F : Graph α β) [Finite E(F)] (c' : E(F) → Fin k) (rowV colV : Fin n → α)
    (hrowV_inj : ∀ i₁ i₂ (j : Fin n),
      ¬ (i₁.1 < r ∧ j.1 < s) → ¬ (i₂.1 < r ∧ j.1 < s) → rowV i₁ = rowV i₂ → i₁ = i₂)
    (hcolV_inj : ∀ (i : Fin n) j₁ j₂,
      ¬ (i.1 < r ∧ j₁.1 < s) → ¬ (i.1 < r ∧ j₂.1 < s) → colV j₁ = colV j₂ → j₁ = j₂)
    (hpair_inj : ∀ (i₁ j₁ i₂ j₂ : Fin n),
      ¬ (i₁.1 < r ∧ j₁.1 < s) → ¬ (i₂.1 < r ∧ j₂.1 < s) →
      rowV i₁ = rowV i₂ → colV j₁ = colV j₂ → i₁ = i₂ ∧ j₁ = j₂)
    (hdisj : ∀ (i₁ j₁ i₂ j₂ : Fin n),
      ¬ (i₁.1 < r ∧ j₁.1 < s) → ¬ (i₂.1 < r ∧ j₂.1 < s) → rowV i₁ ≠ colV j₂)
    (hmult : ∀ (i j : Fin n), ¬ (i.1 < r ∧ j.1 < s) → F.edgeMultiplicity (rowV i) (colV j) = 1)
    (hdeg_row : ∀ (i j : Fin n) (ℓ : Fin k),
      ¬ (i.1 < r ∧ j.1 < s) → (colorSubgraph F c' ℓ).degree (rowV i) ≤ 1)
    (hdeg_col : ∀ (i j : Fin n) (ℓ : Fin k),
      ¬ (i.1 < r ∧ j.1 < s) → (colorSubgraph F c' ℓ).degree (colV j) ≤ 1)
    (hrow_miss : ∀ (i : Fin r) (j : Fin n) (ℓ : Fin k), ¬ j.1 < s →
      1 ≤ (colorSubgraph F c' ℓ).degree (rowV (Fin.castLE hr i)) → ∀ j₀ : Fin s, L i j₀ ≠ ℓ)
    (hcol_miss : ∀ (i : Fin n) (j : Fin s) (ℓ : Fin k), ¬ i.1 < r →
      1 ≤ (colorSubgraph F c' ℓ).degree (colV (Fin.castLE hs j)) → ∀ i₀ : Fin r, L i₀ j ≠ ℓ)
    (hncard : ∀ ℓ : Fin k, E(colorSubgraph F c' ℓ).ncard = ρ ℓ - symbolOcc L ℓ) :
    CanCompleteRhoLatinFin hr hs ρ L := by
  let L' : Fin n → Fin n → Fin k := fun i j ↦
    if h : i.1 < r ∧ j.1 < s then L ⟨i.1, h.1⟩ ⟨j.1, h.2⟩
    else uniqueLinkColor F c' (rowV i) (colV j) (hmult i j h)
  rw [canCompleteRhoLatinFin_iff]
  refine ⟨L', isRhoLatinSquare_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩, fun i j ↦ by simp [L', i.2, j.2]⟩
  · intro i j₁ j₂ hij
    by_cases h1 : i.1 < r ∧ j₁.1 < s <;> by_cases h2 : i.1 < r ∧ j₂.1 < s
    · dsimp only [L'] at hij
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at hij
      exact Fin.ext (congrArg (fun x : Fin s ↦ x.1)
        (hL.isLatinRectangle.row_injective ⟨i.1, h1.1⟩ hij))
    · exfalso
      dsimp only [L'] at hij
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)] at hij
      have hpos : 1 ≤ (colorSubgraph F c'
          (uniqueLinkColor F c' (rowV i) (colV j₂) (hmult i j₂ h2))).degree (rowV i) :=
        degree_colorSubgraph_pos_of_isLink (c' := c')
          (uniqueLinkEdge_isLink F (rowV i) (colV j₂) (hmult i j₂ h2)) rfl
      have hri : Fin.castLE hr ⟨i.1, h1.1⟩ = i := Fin.ext rfl
      have hpos' : 1 ≤ (colorSubgraph F c'
          (uniqueLinkColor F c' (rowV i) (colV j₂) (hmult i j₂ h2))).degree
          (rowV (Fin.castLE hr ⟨i.1, h1.1⟩)) := by rwa [hri]
      exact hrow_miss ⟨i.1, h1.1⟩ j₂ _ (fun hj2 ↦ h2 ⟨h1.1, hj2⟩) hpos' ⟨j₁.1, h1.2⟩ hij
    · exfalso
      dsimp only [L'] at hij
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)] at hij
      have hpos : 1 ≤ (colorSubgraph F c'
          (uniqueLinkColor F c' (rowV i) (colV j₁) (hmult i j₁ h1))).degree (rowV i) :=
        degree_colorSubgraph_pos_of_isLink (c' := c')
          (uniqueLinkEdge_isLink F (rowV i) (colV j₁) (hmult i j₁ h1)) rfl
      have hri : Fin.castLE hr ⟨i.1, h2.1⟩ = i := Fin.ext rfl
      have hpos' : 1 ≤ (colorSubgraph F c'
          (uniqueLinkColor F c' (rowV i) (colV j₁) (hmult i j₁ h1))).degree
          (rowV (Fin.castLE hr ⟨i.1, h2.1⟩)) := by rwa [hri]
      exact hrow_miss ⟨i.1, h2.1⟩ j₁ _ (fun hj1 ↦ h1 ⟨h2.1, hj1⟩) hpos' ⟨j₂.1, h2.2⟩ hij.symm
    · have hL'1 : L' i j₁ = uniqueLinkColor F c' (rowV i) (colV j₁) (hmult i j₁ h1) := by
        dsimp only [L']; rw [dite_eq_right_of_eq_false (eq_false h1)]
      have hL'2 : L' i j₂ = uniqueLinkColor F c' (rowV i) (colV j₂) (hmult i j₂ h2) := by
        dsimp only [L']; rw [dite_eq_right_of_eq_false (eq_false h2)]
      exact hcolV_inj i j₁ j₂ h1 h2 (eq_of_degree_colorSubgraph_le_one
        (hdeg_row i j₁ (L' i j₁) h1) (uniqueLinkEdge_isLink F _ _ (hmult i j₁ h1))
        (uniqueLinkEdge_isLink F _ _ (hmult i j₂ h2)) hL'1.symm
        (hL'2.symm.trans hij.symm))
  · intro j i₁ i₂ hij
    by_cases h1 : i₁.1 < r ∧ j.1 < s <;> by_cases h2 : i₂.1 < r ∧ j.1 < s
    · dsimp only [L'] at hij
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at hij
      exact Fin.ext (congrArg (fun x : Fin r ↦ x.1)
        (hL.isLatinRectangle.col_injective ⟨j.1, h1.2⟩ hij))
    · exfalso
      dsimp only [L'] at hij
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)] at hij
      have hpos : 1 ≤ (colorSubgraph F c'
          (uniqueLinkColor F c' (rowV i₂) (colV j) (hmult i₂ j h2))).degree (colV j) :=
        degree_colorSubgraph_pos_of_isLink (c' := c')
          (uniqueLinkEdge_isLink F (rowV i₂) (colV j) (hmult i₂ j h2)).symm rfl
      have hcj : Fin.castLE hs ⟨j.1, h1.2⟩ = j := Fin.ext rfl
      have hpos' : 1 ≤ (colorSubgraph F c'
          (uniqueLinkColor F c' (rowV i₂) (colV j) (hmult i₂ j h2))).degree
          (colV (Fin.castLE hs ⟨j.1, h1.2⟩)) := by rwa [hcj]
      exact hcol_miss i₂ ⟨j.1, h1.2⟩ _ (fun hi2 ↦ h2 ⟨hi2, h1.2⟩) hpos' ⟨i₁.1, h1.1⟩ hij
    · exfalso
      dsimp only [L'] at hij
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)] at hij
      have hpos : 1 ≤ (colorSubgraph F c'
          (uniqueLinkColor F c' (rowV i₁) (colV j) (hmult i₁ j h1))).degree (colV j) :=
        degree_colorSubgraph_pos_of_isLink (c' := c')
          (uniqueLinkEdge_isLink F (rowV i₁) (colV j) (hmult i₁ j h1)).symm rfl
      have hcj : Fin.castLE hs ⟨j.1, h2.2⟩ = j := Fin.ext rfl
      have hpos' : 1 ≤ (colorSubgraph F c'
          (uniqueLinkColor F c' (rowV i₁) (colV j) (hmult i₁ j h1))).degree
          (colV (Fin.castLE hs ⟨j.1, h2.2⟩)) := by rwa [hcj]
      exact hcol_miss i₁ ⟨j.1, h2.2⟩ _ (fun hi1 ↦ h1 ⟨hi1, h2.2⟩) hpos' ⟨i₂.1, h2.1⟩ hij.symm
    · have hL'1 : L' i₁ j = uniqueLinkColor F c' (rowV i₁) (colV j) (hmult i₁ j h1) := by
        dsimp only [L']; rw [dite_eq_right_of_eq_false (eq_false h1)]
      have hL'2 : L' i₂ j = uniqueLinkColor F c' (rowV i₂) (colV j) (hmult i₂ j h2) := by
        dsimp only [L']; rw [dite_eq_right_of_eq_false (eq_false h2)]
      exact hrowV_inj i₁ i₂ j h1 h2 (eq_of_degree_colorSubgraph_le_one
        (hdeg_col i₁ j (L' i₁ j) h1) (uniqueLinkEdge_isLink F _ _ (hmult i₁ j h1)).symm
        (uniqueLinkEdge_isLink F _ _ (hmult i₂ j h2)).symm hL'1.symm
        (hL'2.symm.trans hij.symm))
  · have hle : ∀ ℓ : Fin k, symbolOcc L' ℓ ≤ ρ ℓ := by
      intro ℓ
      let S := (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ L' p.1 p.2 = ℓ
      let S₁ := S.filter fun p ↦ p.1.1 < r ∧ p.2.1 < s
      let S₂ := S.filter fun p ↦ ¬ (p.1.1 < r ∧ p.2.1 < s)
      have hsplit : symbolOcc L' ℓ = S₁.card + S₂.card := by
        have hsum := Finset.sum_filter_add_sum_filter_not S
          (fun p : Fin n × Fin n ↦ p.1.1 < r ∧ p.2.1 < s) (fun _ ↦ (1 : ℕ))
        simpa [symbolOcc_def, subrectSymbolCount_def, S, S₁, S₂] using hsum.symm
      have hS₁ : S₁.card = symbolOcc L ℓ := by
        rw [symbolOcc_def, subrectSymbolCount_def]
        refine Finset.card_bij (fun p hp ↦ (⟨p.1.1, (Finset.mem_filter.mp hp).2.1⟩,
          ⟨p.2.1, (Finset.mem_filter.mp hp).2.2⟩)) ?_ ?_ ?_
        · intro p hp
          obtain ⟨hpS, hpr⟩ := Finset.mem_filter.mp hp
          have hLp := (Finset.mem_filter.mp hpS).2
          dsimp only [L'] at hLp; rw [dite_eq_left_of_eq_true (eq_true hpr)] at hLp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLp⟩
        · intro _ _ _ _ hf
          exact Prod.ext (Fin.ext (congrArg (fun q : Fin r × Fin s ↦ q.1.1) hf))
            (Fin.ext (congrArg (fun q : Fin r × Fin s ↦ q.2.1) hf))
        · intro q hq
          refine ⟨(Fin.castLE hr q.1, Fin.castLE hs q.2), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simp [L', q.1.2, q.2.2, (Finset.mem_filter.mp hq).2]⟩, q.1.2, q.2.2⟩,
            Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
      have hS₂ : S₂.card ≤ ρ ℓ - symbolOcc L ℓ := by
        rw [← hncard ℓ]
        have hfinT : E(colorSubgraph F c' ℓ).Finite := finite_edgeSet_colorSubgraph F c' ℓ
        refine card_le_ncard_of_inj_mem S₂ E(colorSubgraph F c' ℓ) hfinT
          (fun p hp ↦ uniqueLinkEdge F (rowV p.1) (colV p.2)
            (hmult p.1 p.2 (Finset.mem_filter.mp hp).2)) ?_ ?_
        · intro p hp
          obtain ⟨hpS, hnot⟩ := Finset.mem_filter.mp hp
          have hLp := (Finset.mem_filter.mp hpS).2
          dsimp only [L'] at hLp; rw [dite_eq_right_of_eq_false (eq_false hnot)] at hLp
          exact (mem_edgeSet_colorSubgraph_iff F c' ℓ _).mpr
            ⟨(uniqueLinkEdge_isLink F _ _ (hmult p.1 p.2 hnot)).edge_mem, hLp⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have hnot₁ := (Finset.mem_filter.mp hp₁).2
          have hnot₂ := (Finset.mem_filter.mp hp₂).2
          have h1 := uniqueLinkEdge_isLink F _ _ (hmult p₁.1 p₁.2 hnot₁)
          have h2 := heq ▸ uniqueLinkEdge_isLink F _ _ (hmult p₂.1 p₂.2 hnot₂)
          rcases h1.eq_and_eq_or_eq_and_eq h2 with ⟨h11, h22⟩ | ⟨habs, _⟩
          · obtain ⟨hi, hj⟩ := hpair_inj p₁.1 p₁.2 p₂.1 p₂.2 hnot₁ hnot₂ h11 h22
            exact Prod.ext hi hj
          · exact False.elim (hdisj p₁.1 p₁.2 p₂.1 p₂.2 hnot₁ hnot₂ habs)
      have hocc := hL.symbolOcc_le_rho ℓ
      omega
    exact eq_of_le_of_sum_eq hle (by rw [sum_symbolOcc_eq_mul, hρ.sum_eq]; simp [sq])

end DetachmentHelpers

/-! ### Part 1: Theorem 2.2 (`rholatconstthm`) -/

section Theorem22

/-- Theorem 2.2 (`rholatconstthm`): for every `n, k` and valid multiplicity vector `ρ : Fin k → ℕ`
with `1 ≤ ρ ℓ ≤ n ≤ k` and `∑ ℓ, ρ ℓ = n ^ 2`, there exists a `ρ`-latin square of order `n`. -/
theorem exists_rhoLatinSquare {n k : ℕ} {ρ : Fin k → ℕ} (hρ : IsRhoMultiplicity n ρ) :
    ∃ L : Fin n → Fin n → Fin k, IsRhoLatinSquare ρ L := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun i _ ↦ Fin.elim0 i, ⟨⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩, fun ℓ ↦ ?_⟩⟩
    have := hρ.one_le ℓ; have := hρ.le_n ℓ; omega
  · let A : Matrix Unit Unit ℕ := Matrix.of fun _ _ ↦ n ^ 2
    let G := Graph.ofBiadjMatrix A
    obtain ⟨f, hf⟩ := exists_coloring_of_sum_eq ρ hρ.sum_eq
    let col : ∀ x y : Unit, Fin (A x y) → Fin k := fun _ _ ↦ f
    let c : E(G) → Fin k := biadjColoring A col
    have : G.Loopless := Graph.ofBiadjMatrix_loopless A
    have : Finite V(G) := Subtype.finite
    have hG_finE : Finite E(G) := (Graph.finite_edgeSet_ofBiadjMatrix A).to_subtype
    let a : V(G) := ⟨.inl (), (Graph.vertexSet_ofBiadjMatrix A).symm ▸ Set.mem_univ _⟩
    let b : V(G) := ⟨.inr (), (Graph.vertexSet_ofBiadjMatrix A).symm ▸ Set.mem_univ _⟩
    have hab : a ≠ b := fun h ↦ Sum.inl_ne_inr (congrArg Subtype.val h)
    obtain ⟨F, c', _, _, hEF, _, _, hcolor_a, hcolor_b, _, _, hmult_ab, _, _, hncard⟩ :=
      PaperLib.Graph.exists_twoVertex_detachment G c a b hab hn hn
    have : Finite E(F) := hEF ▸ hG_finE
    have hG_deg_a : ∀ ℓ, (colorSubgraph G c ℓ).degree a.1 = ρ ℓ := fun ℓ ↦
      (degree_colorSubgraph_biadjColoring_inl A col () ℓ).trans (by
        simp only [Fintype.sum_unique]; exact hf ℓ)
    have hG_deg_b : ∀ ℓ, (colorSubgraph G c ℓ).degree b.1 = ρ ℓ := fun ℓ ↦
      (degree_colorSubgraph_biadjColoring_inr A col () ℓ).trans (by
        simp only [Fintype.sum_unique]; exact hf ℓ)
    have hG_ncard : ∀ ℓ, E(colorSubgraph G c ℓ).ncard = ρ ℓ := fun ℓ ↦
      (ncard_edgeSet_colorSubgraph_biadjColoring A col ℓ).trans (by
        simp only [Fintype.sum_unique]; exact hf ℓ)
    let L₀ : Fin 0 → Fin 0 → Fin k := fun i _ ↦ Fin.elim0 i
    have hL₀ : IsRhoLatinRect ρ L₀ := ⟨⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩,
      fun _ ↦ Nat.zero_le _⟩
    have hocc₀ : ∀ ℓ, symbolOcc L₀ ℓ = 0 := fun _ ↦ by simp [symbolOcc_def, subrectSymbolCount_def]
    have hcan := canComplete_of_detachment_fill (Nat.zero_le n) (Nat.zero_le n) hρ hL₀ F c'
      (fun i ↦ .inr (.inl i)) (fun j ↦ .inr (.inr j))
      (fun _ _ _ _ _ h ↦ Sum.inl.inj (Sum.inr.inj h))
      (fun _ _ _ _ _ h ↦ Sum.inr.inj (Sum.inr.inj h))
      (fun _ _ _ _ _ _ h1 h2 ↦ ⟨Sum.inl.inj (Sum.inr.inj h1), Sum.inr.inj (Sum.inr.inj h2)⟩)
      (fun _ _ _ _ _ _ h ↦ by cases Sum.inr.inj h)
      (fun i j _ ↦ by
        have h := hmult_ab i j
        have hGab : G.edgeMultiplicity a.1 b.1 = n * n := by simp [G, a, b, A, sq]
        rw [hGab] at h; exact eq_one_of_isApproxDiv_self (Nat.mul_pos hn hn) h)
      (fun i _ ℓ _ ↦ by
        have h := hcolor_a i ℓ; rw [hG_deg_a] at h
        exact isApproxDiv_le_one_of_le hn (hρ.le_n ℓ) h)
      (fun _ j ℓ _ ↦ by
        have h := hcolor_b j ℓ; rw [hG_deg_b] at h
        exact isApproxDiv_le_one_of_le hn (hρ.le_n ℓ) h)
      (fun i ↦ Fin.elim0 i) (fun _ j ↦ Fin.elim0 j)
      (fun ℓ ↦ by rw [hncard ℓ, hG_ncard ℓ, hocc₀ ℓ, Nat.sub_zero])
    rw [canCompleteRhoLatinFin_iff] at hcan
    obtain ⟨L, hL, _⟩ := hcan
    exact ⟨L, hL⟩

end Theorem22

/-! ### Part 2: Section 4 Detachment Reduction -/

section DetachmentReduction

private lemma symbolOcc_transpose {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq κ]
    (L : R → C → κ) (ℓ : κ) : symbolOcc (fun j i ↦ L i j) ℓ = symbolOcc L ℓ := by
  rw [symbolOcc_def, symbolOcc_def, subrectSymbolCount_def, subrectSymbolCount_def]
  exact Finset.card_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    (fun q hq ↦ ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hq).2⟩, rfl⟩)

private lemma row_block_props {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k} {L' : Fin n → Fin n → Fin k}
    (hL' : IsRhoLatinSquare ρ L')
    (hExt : ∀ (i : Fin r) (j : Fin s), L' (Fin.castLE hr i) (Fin.castLE hs j) = L i j) :
    let A : Matrix (Fin r) (Fin k) ℕ := Matrix.of fun i ℓ ↦
      if ∃ j : Fin (n - s), L' (Fin.castLE hr i) ⟨s + j.1, by omega⟩ = ℓ then 1 else 0
    (∀ i ℓ, A i ℓ ≤ auxRowAdj L i ℓ) ∧
    (∀ i : Fin r, ∑ ℓ : Fin k, A i ℓ = n - s) ∧
    (∀ ℓ : Fin k, ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
      fun p ↦ L' p.1 p.2 = ℓ ∧ p.1.1 < r ∧ p.2.1 < s).card = symbolOcc L ℓ) ∧
    (∀ ℓ : Fin k, ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
      fun p ↦ L' p.1 p.2 = ℓ ∧ p.1.1 < r ∧ s ≤ p.2.1).card = ∑ i : Fin r, A i ℓ) ∧
    (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ + r ≤ (∑ i : Fin r, A i ℓ) + n) := by
  classical
  intro A
  have htl_card : ∀ ℓ : Fin k,
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
        fun p ↦ L' p.1 p.2 = ℓ ∧ p.1.1 < r ∧ p.2.1 < s).card = symbolOcc L ℓ := by
    intro ℓ; rw [symbolOcc_def, subrectSymbolCount_def]
    refine Finset.card_bij (fun p hp ↦ (⟨p.1.1, (Finset.mem_filter.mp hp).2.2.1⟩,
      ⟨p.2.1, (Finset.mem_filter.mp hp).2.2.2⟩)) ?_ ?_ ?_
    · intro p hp; obtain ⟨_, hLp, hpr, hps⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hExt ⟨p.1.1, hpr⟩ ⟨p.2.1, hps⟩).symm.trans hLp⟩
    · intro _ _ _ _ hf
      exact Prod.ext (Fin.ext (congrArg (fun q : Fin r × Fin s ↦ q.1.1) hf))
        (Fin.ext (congrArg (fun q : Fin r × Fin s ↦ q.2.1) hf))
    · intro q hq
      exact ⟨(Fin.castLE hr q.1, Fin.castLE hs q.2), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hExt q.1 q.2).trans (Finset.mem_filter.mp hq).2, q.1.2, q.2.2⟩,
        Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
  have hrow_card : ∀ ℓ : Fin k,
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
        fun p ↦ L' p.1 p.2 = ℓ ∧ p.1.1 < r ∧ s ≤ p.2.1).card = ∑ i : Fin r, A i ℓ := by
    intro ℓ
    have hsumA : ∑ i : Fin r, A i ℓ = (Finset.univ.filter fun i : Fin r ↦
        ∃ j : Fin (n - s), L' (Fin.castLE hr i) ⟨s + j.1, by omega⟩ = ℓ).card := by
      simp only [A, Matrix.of_apply]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsumA]
    refine Finset.card_bij (fun p hp ↦ ⟨p.1.1, (Finset.mem_filter.mp hp).2.2.1⟩) ?_ ?_ ?_
    · intro p hp; obtain ⟨_, hLp, hpr, hps⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.2.1 - s, by omega⟩, ?_⟩
      have h1 : Fin.castLE hr ⟨p.1.1, hpr⟩ = p.1 := Fin.ext rfl
      have h2 : (⟨s + (p.2.1 - s), by omega⟩ : Fin n) = p.2 := Fin.ext (by dsimp; omega)
      rw [h1, h2, hLp]
    · intro p₁ hp₁ p₂ hp₂ hf
      have hp1 : p₁.1 = p₂.1 := Fin.ext (congrArg (fun x : Fin r ↦ x.1) hf)
      exact Prod.ext hp1 (hL'.isLatinRectangle.row_injective p₁.1
        ((Finset.mem_filter.mp hp₁).2.1.trans (hp1 ▸ (Finset.mem_filter.mp hp₂).2.1).symm))
    · intro i hi; obtain ⟨_, j, hj⟩ := Finset.mem_filter.mp hi
      exact ⟨(Fin.castLE hr i, ⟨s + j.1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, i.2, by dsimp; omega⟩, Fin.ext rfl⟩
  refine ⟨?_, ?_, htl_card, hrow_card, ?_⟩
  · intro i ℓ
    simp only [A, Matrix.of_apply, auxRowAdj_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      obtain ⟨j', hj'⟩ := h1; push Not at h2; obtain ⟨j, hj⟩ := h2
      have hv := congrArg Fin.val (hL'.isLatinRectangle.row_injective
        (Fin.castLE hr i) ((hExt i j).trans (hj.trans hj'.symm)))
      dsimp at hv; omega
    · exact Nat.zero_le _
    · exact le_rfl
  · intro i
    have hsumA : ∑ ℓ : Fin k, A i ℓ = (Finset.univ.filter fun ℓ : Fin k ↦
        ∃ j : Fin (n - s), L' (Fin.castLE hr i) ⟨s + j.1, by omega⟩ = ℓ).card := by
      simp only [A, Matrix.of_apply]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter fun ℓ : Fin k ↦
        ∃ j : Fin (n - s), L' (Fin.castLE hr i) ⟨s + j.1, by omega⟩ = ℓ) =
        Finset.univ.image (fun j : Fin (n - s) ↦ L' (Fin.castLE hr i) ⟨s + j.1, by omega⟩) := by
      ext ℓ; simp
    have hinj : Function.Injective
        (fun j : Fin (n - s) ↦ L' (Fin.castLE hr i) ⟨s + j.1, by omega⟩) := fun j₁ j₂ h ↦ by
      have hv := congrArg Fin.val (hL'.isLatinRectangle.row_injective (Fin.castLE hr i) h)
      dsimp at hv; exact Fin.ext (by omega)
    rw [hsumA, hfilt, Finset.card_image_of_injective _ hinj]; simp
  · intro ℓ
    let U : Finset (Fin n × Fin n) := Finset.univ ×ˢ Finset.univ
    let S := U.filter fun p ↦ L' p.1 p.2 = ℓ
    let S₀ := U.filter fun p ↦ L' p.1 p.2 = ℓ ∧ p.1.1 < r ∧ p.2.1 < s
    let S₁ := U.filter fun p ↦ L' p.1 p.2 = ℓ ∧ p.1.1 < r ∧ s ≤ p.2.1
    let Sbot := U.filter fun p ↦ L' p.1 p.2 = ℓ ∧ r ≤ p.1.1
    have hsub : S ⊆ (S₀ ∪ S₁) ∪ Sbot := by
      intro p hp; have hLp := (Finset.mem_filter.mp hp).2
      by_cases hpr : p.1.1 < r
      · by_cases hps : p.2.1 < s
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLp, hpr, hps⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLp, hpr, by omega⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLp, by omega⟩)
    have hbot : Sbot.card ≤ n - r := by
      have hcard_tail : (Finset.univ.filter fun i : Fin n ↦ r ≤ i.1).card = n - r := by
        refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (n - r))))
          (fun i hi ↦ ⟨i.1 - r, by
            have := (Finset.mem_filter.mp hi).2; have := i.2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ heq ↦ by
            have h1 := (Finset.mem_filter.mp hi₁).2
            have h2 := (Finset.mem_filter.mp hi₂).2
            have hv := congrArg (fun x : Fin (n - r) ↦ x.1) heq
            dsimp at hv; exact Fin.ext (by omega))
          (fun j _ ↦ ⟨⟨r + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)).trans (by simp)
      rw [← hcard_tail]
      refine Finset.card_le_card_of_injOn Prod.fst (fun p hp ↦
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2.2⟩)) (fun p₁ hp₁ p₂ hp₂ hf ↦ ?_)
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2.1
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2.1
      exact Prod.ext hf (hL'.isLatinRectangle.row_injective p₁.1 (h1.trans (hf ▸ h2).symm))
    have hcard : S.card ≤ S₀.card + S₁.card + Sbot.card :=
      (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hS : S.card = ρ ℓ := hL'.symbolOcc_eq ℓ
    have h0 : S₀.card = symbolOcc L ℓ := htl_card ℓ
    have h1 : S₁.card = ∑ i : Fin r, A i ℓ := hrow_card ℓ
    omega

private lemma canComplete_to_hasAuxSubgraph {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k}
    (hcan : CanCompleteRhoLatinFin hr hs ρ L) : HasAuxSubgraph r s n k ρ L := by
  classical
  rw [canCompleteRhoLatinFin_iff] at hcan
  obtain ⟨L', hL', hExt⟩ := hcan
  rw [hasAuxSubgraph_iff_exists_matrices]
  let A₁ : Matrix (Fin r) (Fin k) ℕ := Matrix.of fun i ℓ ↦
    if ∃ j : Fin (n - s), L' (Fin.castLE hr i) ⟨s + j.1, by omega⟩ = ℓ then 1 else 0
  let A₂ : Matrix (Fin s) (Fin k) ℕ := Matrix.of fun j ℓ ↦
    if ∃ i : Fin (n - r), L' ⟨r + i.1, by omega⟩ (Fin.castLE hs j) = ℓ then 1 else 0
  obtain ⟨hA₁_le, hA₁_row, htl_card, hrow_card, hlow₁⟩ := row_block_props hr hs hL' hExt
  have hL'T : IsRhoLatinSquare ρ (fun j i ↦ L' i j) :=
    ⟨⟨hL'.isLatinRectangle.2, hL'.isLatinRectangle.1⟩,
      fun ℓ ↦ (symbolOcc_transpose L' ℓ).trans (hL'.symbolOcc_eq ℓ)⟩
  obtain ⟨hA₂_le, hA₂_row, _, hcol_cardT, hlow₂T⟩ :=
    row_block_props hs hr hL'T (fun j i ↦ hExt i j)
  refine ⟨A₁, A₂, hA₁_le,
    fun j ℓ ↦ by simpa [A₂, auxRowAdj_apply, auxColAdj_apply] using hA₂_le j ℓ,
    hA₁_row, hA₂_row, ?_, hlow₁, fun ℓ ↦ ?_⟩
  · intro ℓ
    let U : Finset (Fin n × Fin n) := Finset.univ ×ˢ Finset.univ
    let S₀ := U.filter fun p ↦ L' p.1 p.2 = ℓ ∧ p.1.1 < r ∧ p.2.1 < s
    let S₁ := U.filter fun p ↦ L' p.1 p.2 = ℓ ∧ p.1.1 < r ∧ s ≤ p.2.1
    let S₂ := U.filter fun p ↦ L' p.1 p.2 = ℓ ∧ r ≤ p.1.1 ∧ p.2.1 < s
    let S := U.filter fun p ↦ L' p.1 p.2 = ℓ
    have hdisj01 : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun p h0 h1 ↦ by
      have := (Finset.mem_filter.mp h0).2.2.2; have := (Finset.mem_filter.mp h1).2.2.2; omega
    have hdisj01_2 : Disjoint (S₀ ∪ S₁) S₂ := Finset.disjoint_left.mpr fun p h01 h2 ↦ by
      have := (Finset.mem_filter.mp h2).2.2.1
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have := (Finset.mem_filter.mp h0).2.2.1; omega
      · have := (Finset.mem_filter.mp h1).2.2.1; omega
    have hsub : (S₀ ∪ S₁) ∪ S₂ ⊆ S := fun p hp ↦ by
      rcases Finset.mem_union.mp hp with h01 | h2
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h0).2.1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2.1⟩
    have hcard : S₀.card + S₁.card + S₂.card ≤ S.card := by
      rw [← Finset.card_union_of_disjoint hdisj01, ← Finset.card_union_of_disjoint hdisj01_2]
      exact Finset.card_le_card hsub
    have hS₂ : S₂.card = ∑ j : Fin s, A₂ j ℓ := by
      rw [← hcol_cardT ℓ]
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ by
          obtain ⟨_, hLp, hpr, hps⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLp, hps, hpr⟩)
        (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        (fun q hq ↦ by
          obtain ⟨_, hLq, hqs, hqr⟩ := Finset.mem_filter.mp hq
          exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLq, hqr, hqs⟩, rfl⟩)
    have hS : S.card = ρ ℓ := hL'.symbolOcc_eq ℓ
    have hS₀ : S₀.card = symbolOcc L ℓ := htl_card ℓ
    have hS₁ : S₁.card = ∑ i : Fin r, A₁ i ℓ := hrow_card ℓ
    omega
  · have h := hlow₂T ℓ
    rw [symbolOcc_transpose] at h
    exact h

private lemma canComplete_of_matrices_fullCols {r n k : ℕ} (hr : r < n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin n → Fin k}
    (hρ : IsRhoMultiplicity n ρ) (hL : IsRhoLatinRect ρ L)
    (A₂ : Matrix (Fin n) (Fin k) ℕ)
    (hA₂_le : ∀ j ℓ, A₂ j ℓ ≤ auxColAdj L j ℓ)
    (hA₂_row : ∀ j : Fin n, ∑ ℓ : Fin k, A₂ j ℓ = n - r)
    (hsum_le : ∀ ℓ : Fin k, ∑ j : Fin n, A₂ j ℓ ≤ ρ ℓ - symbolOcc L ℓ)
    (hlow : ∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) :
    CanCompleteRhoLatinFin hr.le le_rfl ρ L := by
  have hp : 0 < n - r := Nat.sub_pos_of_lt hr
  have hsum_eq : ∀ ℓ : Fin k, ∑ j : Fin n, A₂ j ℓ = ρ ℓ - symbolOcc L ℓ := by
    refine eq_of_le_of_sum_eq hsum_le ?_
    have h1 : ∑ ℓ : Fin k, ∑ j : Fin n, A₂ j ℓ = n * (n - r) := by
      rw [Finset.sum_comm]; simp [hA₂_row]
    have h2 : ∑ ℓ : Fin k, (ρ ℓ - symbolOcc L ℓ) = n * (n - r) := by
      have hadd : (∑ ℓ : Fin k, (ρ ℓ - symbolOcc L ℓ)) + ∑ ℓ : Fin k, symbolOcc L ℓ =
          ∑ ℓ : Fin k, ρ ℓ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ℓ _ ↦ Nat.sub_add_cancel (hL.symbolOcc_le_rho ℓ)
      have hocc : ∑ ℓ : Fin k, symbolOcc L ℓ = r * n := by simpa using sum_symbolOcc_eq_mul L
      rw [hocc, hρ.sum_eq] at hadd
      have hmul : n * (n - r) + r * n = n ^ 2 := by
        rw [Nat.mul_sub_left_distrib, mul_comm r n, Nat.sub_add_cancel
          (Nat.mul_le_mul_left n hr.le), sq]
      omega
    exact h1.trans h2.symm
  let B : Matrix Unit (Fin n) ℕ := Matrix.of fun _ _ ↦ n - r
  let G' := Graph.ofBiadjMatrix B
  choose col₂ hcol₂ using fun j : Fin n ↦ exists_coloring_of_sum_eq (A₂ j) (hA₂_row j)
  let col : ∀ (x : Unit) (j : Fin n), Fin (B x j) → Fin k := fun _ j ↦ col₂ j
  let c : E(G') → Fin k := biadjColoring B col
  have : G'.Loopless := Graph.ofBiadjMatrix_loopless B
  have : Finite V(G') := Subtype.finite
  have hG'_finE : Finite E(G') := (Graph.finite_edgeSet_ofBiadjMatrix B).to_subtype
  let a : V(G') := ⟨.inl (), (Graph.vertexSet_ofBiadjMatrix B).symm ▸ Set.mem_univ _⟩
  obtain ⟨F, c', _, _, hEF, _, _, hcolor_a, hmult_a, _, hcolor_other, hncard⟩ :=
    PaperLib.Graph.exists_oneVertex_detachment G' c a hp
  have : Finite E(F) := hEF ▸ hG'_finE
  let uCol (j : Fin n) : {v : V(G') // v ≠ a} :=
    ⟨⟨.inr j, (Graph.vertexSet_ofBiadjMatrix B).symm ▸ Set.mem_univ _⟩,
      fun h ↦ Sum.inr_ne_inl (congrArg Subtype.val h)⟩
  have hG'_deg_a : ∀ ℓ, (colorSubgraph G' c ℓ).degree a.1 = ρ ℓ - symbolOcc L ℓ := fun ℓ ↦
    (degree_colorSubgraph_biadjColoring_inl B col () ℓ).trans (by
      rw [← hsum_eq ℓ]; refine Finset.sum_congr rfl fun j _ ↦ hcol₂ j ℓ)
  have hG'_deg_col : ∀ j ℓ, (colorSubgraph G' c ℓ).degree (.inr j) = A₂ j ℓ := fun j ℓ ↦
    (degree_colorSubgraph_biadjColoring_inr B col j ℓ).trans (by
      simp only [Fintype.sum_unique]; exact hcol₂ j ℓ)
  have hG'_ncard : ∀ ℓ, E(colorSubgraph G' c ℓ).ncard = ρ ℓ - symbolOcc L ℓ := fun ℓ ↦
    (ncard_edgeSet_colorSubgraph_biadjColoring B col ℓ).trans (by
      simp only [Fintype.sum_unique]; rw [← hsum_eq ℓ]
      refine Finset.sum_congr rfl fun j _ ↦ hcol₂ j ℓ)
  let rowV (i : Fin n) : {v : V(G') // v ≠ a} ⊕ Fin (n - r) :=
    if hi : i.1 < r then .inr ⟨0, hp⟩ else .inr ⟨i.1 - r, by omega⟩
  let colV (j : Fin n) : {v : V(G') // v ≠ a} ⊕ Fin (n - r) := .inl (uCol j)
  have hrow_inj_aux : ∀ i₁ i₂ : Fin n, ¬ i₁.1 < r → ¬ i₂.1 < r → rowV i₁ = rowV i₂ → i₁ = i₂ := by
    intro i₁ i₂ h1 h2 h; simp only [rowV, h1, h2, ↓reduceDIte] at h
    have hv := congrArg (fun x : Fin (n - r) ↦ x.1) (Sum.inr.inj h)
    dsimp at hv; exact Fin.ext (by omega)
  have hcol_inj_aux : Function.Injective colV := fun _ _ h ↦
    Sum.inr.inj (congrArg Subtype.val (congrArg Subtype.val (Sum.inl.inj h)))
  refine canComplete_of_detachment_fill hr.le le_rfl hρ hL F c' rowV colV
    (fun i₁ i₂ j h1 h2 h ↦ hrow_inj_aux i₁ i₂ (fun hi ↦ h1 ⟨hi, j.2⟩) (fun hi ↦ h2 ⟨hi, j.2⟩) h)
    (fun _ _ _ _ _ h ↦ hcol_inj_aux h)
    (fun i₁ j₁ i₂ j₂ h1 h2 hr_eq hc_eq ↦ ⟨hrow_inj_aux i₁ i₂ (fun hi ↦ h1 ⟨hi, j₁.2⟩)
      (fun hi ↦ h2 ⟨hi, j₂.2⟩) hr_eq, hcol_inj_aux hc_eq⟩)
    (fun _ _ _ _ _ _ h ↦ by dsimp [rowV, colV] at h; split_ifs at h)
    (fun i j hnot ↦ by
      have hi : ¬ i.1 < r := fun h ↦ hnot ⟨h, j.2⟩
      simp only [rowV, colV, hi, ↓reduceDIte]
      have h := hmult_a ⟨i.1 - r, by omega⟩ (uCol j)
      have hGa : G'.edgeMultiplicity a.1 (uCol j).1.1 = n - r := by simp [G', a, uCol, B]
      rw [hGa] at h; exact eq_one_of_isApproxDiv_self hp h)
    (fun i j ℓ hnot ↦ by
      have hi : ¬ i.1 < r := fun h ↦ hnot ⟨h, j.2⟩
      simp only [rowV, hi, ↓reduceDIte]
      have h := hcolor_a ⟨i.1 - r, by omega⟩ ℓ; rw [hG'_deg_a] at h
      exact isApproxDiv_le_one_of_le hp (hlow ℓ) h)
    (fun _ j ℓ _ ↦ by
      dsimp [colV]; rw [hcolor_other (uCol j), hG'_deg_col j]
      have hle := hA₂_le j ℓ; rw [auxColAdj_apply] at hle; split_ifs at hle <;> omega)
    (fun _ j _ hj ↦ False.elim (hj j.2))
    (fun _ j ℓ _ hpos ↦ by
      dsimp [colV] at hpos; rw [hcolor_other (uCol j), hG'_deg_col j] at hpos
      have hle := hpos.trans (hA₂_le j ℓ); rw [auxColAdj_apply] at hle
      split_ifs at hle with hmiss
      · exact hmiss
      · omega)
    (fun ℓ ↦ (hncard ℓ).trans (hG'_ncard ℓ))

private lemma canComplete_of_matrices_strict {r s n k : ℕ} (hr : r < n) (hs : s < n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k}
    (hρ : IsRhoMultiplicity n ρ) (hL : IsRhoLatinRect ρ L)
    (A₁ : Matrix (Fin r) (Fin k) ℕ) (A₂ : Matrix (Fin s) (Fin k) ℕ)
    (hA₁_le : ∀ i ℓ, A₁ i ℓ ≤ auxRowAdj L i ℓ)
    (hA₂_le : ∀ j ℓ, A₂ j ℓ ≤ auxColAdj L j ℓ)
    (hA₁_row : ∀ i : Fin r, ∑ ℓ : Fin k, A₁ i ℓ = n - s)
    (hA₂_row : ∀ j : Fin s, ∑ ℓ : Fin k, A₂ j ℓ = n - r)
    (hsum_le : ∀ ℓ : Fin k, (∑ i : Fin r, A₁ i ℓ) + (∑ j : Fin s, A₂ j ℓ) ≤ ρ ℓ - symbolOcc L ℓ)
    (hlow₁ : ∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ + r ≤ (∑ i : Fin r, A₁ i ℓ) + n)
    (hlow₂ : ∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ + s ≤ (∑ j : Fin s, A₂ j ℓ) + n) :
    CanCompleteRhoLatinFin hr.le hs.le ρ L := by
  have hp : 0 < n - r := Nat.sub_pos_of_lt hr
  have hq : 0 < n - s := Nat.sub_pos_of_lt hs
  let m_ab : Fin k → ℕ := fun ℓ ↦
    ρ ℓ - symbolOcc L ℓ - ((∑ i : Fin r, A₁ i ℓ) + (∑ j : Fin s, A₂ j ℓ))
  have hm_ab_sum : ∑ ℓ : Fin k, m_ab ℓ = (n - r) * (n - s) := by
    have hadd : (∑ ℓ : Fin k, m_ab ℓ) + (∑ ℓ : Fin k, ((∑ i : Fin r, A₁ i ℓ) +
        (∑ j : Fin s, A₂ j ℓ))) + ∑ ℓ : Fin k, symbolOcc L ℓ = ∑ ℓ : Fin k, ρ ℓ := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have := hsum_le ℓ; have := hL.symbolOcc_le_rho ℓ; dsimp [m_ab]; omega
    have hA1 : ∑ ℓ : Fin k, ∑ i : Fin r, A₁ i ℓ = r * (n - s) := by
      rw [Finset.sum_comm]; simp [hA₁_row]
    have hA2 : ∑ ℓ : Fin k, ∑ j : Fin s, A₂ j ℓ = s * (n - r) := by
      rw [Finset.sum_comm]; simp [hA₂_row]
    have hocc : ∑ ℓ : Fin k, symbolOcc L ℓ = r * s := by simpa using sum_symbolOcc_eq_mul L
    rw [Finset.sum_add_distrib, hA1, hA2, hocc, hρ.sum_eq] at hadd
    have hid : (n - r) * (n - s) + (r * (n - s) + s * (n - r)) + r * s = n ^ 2 := by
      have h1 : r * (n - s) + r * s = r * n := by rw [← Nat.mul_add, Nat.sub_add_cancel hs.le]
      have h2 : (n - r) * (n - s) + s * (n - r) = (n - r) * n := by
        rw [mul_comm s (n - r), ← Nat.mul_add, Nat.sub_add_cancel hs.le]
      have h3 : (n - r) * n + r * n = n ^ 2 := by rw [← Nat.add_mul, Nat.sub_add_cancel hr.le, sq]
      omega
    omega
  let B : Matrix (Fin r ⊕ Unit) (Fin s ⊕ Unit) ℕ := Matrix.of fun u v ↦
    match u, v with
    | .inl _, .inl _ => 0
    | .inl _, .inr () => n - s
    | .inr (), .inl _ => n - r
    | .inr (), .inr () => (n - r) * (n - s)
  let G' := Graph.ofBiadjMatrix B
  choose col₁ hcol₁ using fun i : Fin r ↦ exists_coloring_of_sum_eq (A₁ i) (hA₁_row i)
  choose col₂ hcol₂ using fun j : Fin s ↦ exists_coloring_of_sum_eq (A₂ j) (hA₂_row j)
  obtain ⟨col_ab, hcol_ab⟩ := exists_coloring_of_sum_eq m_ab hm_ab_sum
  let col : ∀ u v, Fin (B u v) → Fin k := fun u v ↦
    match u, v with
    | .inl _, .inl _ => Fin.elim0
    | .inl i, .inr () => col₁ i
    | .inr (), .inl j => col₂ j
    | .inr (), .inr () => col_ab
  let c : E(G') → Fin k := biadjColoring B col
  have : G'.Loopless := Graph.ofBiadjMatrix_loopless B
  have : Finite V(G') := Subtype.finite
  have hG'_finE : Finite E(G') := (Graph.finite_edgeSet_ofBiadjMatrix B).to_subtype
  let a : V(G') := ⟨.inl (.inr ()), (Graph.vertexSet_ofBiadjMatrix B).symm ▸ Set.mem_univ _⟩
  let b : V(G') := ⟨.inr (.inr ()), (Graph.vertexSet_ofBiadjMatrix B).symm ▸ Set.mem_univ _⟩
  have hab : a ≠ b := fun h ↦ Sum.inl_ne_inr (congrArg Subtype.val h)
  obtain ⟨F, c', _, _, hEF, _, _, hcolor_a, hcolor_b, hmult_a, hmult_b, hmult_ab, _,
    hcolor_other, hncard⟩ := PaperLib.Graph.exists_twoVertex_detachment G' c a b hab hp hq
  have : Finite E(F) := hEF ▸ hG'_finE
  have hzero : ∀ ℓ : Fin k, (Finset.univ.filter fun t : Fin 0 ↦ t.elim0 = ℓ).card = 0 :=
    fun _ ↦ Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
  have hG'_deg_row : ∀ i ℓ, (colorSubgraph G' c ℓ).degree (.inl (.inl i)) = A₁ i ℓ := fun i ℓ ↦ by
    dsimp only [G', c]
    rw [degree_colorSubgraph_biadjColoring_inl, Fintype.sum_sum_type]
    have h1 : ∀ j : Fin s, (Finset.univ.filter fun t : Fin (B (.inl i) (.inl j)) ↦
        col (.inl i) (.inl j) t = ℓ).card = 0 := fun _ ↦ hzero ℓ
    have h2 : (Finset.univ.filter fun t : Fin (B (.inl i) (.inr ())) ↦
        col (.inl i) (.inr ()) t = ℓ).card = A₁ i ℓ := hcol₁ i ℓ
    simp [h1, h2]
  have hG'_deg_col : ∀ j ℓ, (colorSubgraph G' c ℓ).degree (.inr (.inl j)) = A₂ j ℓ := fun j ℓ ↦ by
    dsimp only [G', c]
    rw [degree_colorSubgraph_biadjColoring_inr, Fintype.sum_sum_type]
    have h1 : ∀ i : Fin r, (Finset.univ.filter fun t : Fin (B (.inl i) (.inl j)) ↦
        col (.inl i) (.inl j) t = ℓ).card = 0 := fun _ ↦ hzero ℓ
    have h2 : (Finset.univ.filter fun t : Fin (B (.inr ()) (.inl j)) ↦
        col (.inr ()) (.inl j) t = ℓ).card = A₂ j ℓ := hcol₂ j ℓ
    simp [h1, h2]
  have hG'_deg_a : ∀ ℓ, (colorSubgraph G' c ℓ).degree a.1 ≤ n - r := fun ℓ ↦ by
    dsimp only [G', a, c]
    rw [degree_colorSubgraph_biadjColoring_inl, Fintype.sum_sum_type]
    have h1 : ∀ j : Fin s, (Finset.univ.filter fun t : Fin (B (.inr ()) (.inl j)) ↦
        col (.inr ()) (.inl j) t = ℓ).card = A₂ j ℓ := fun j ↦ hcol₂ j ℓ
    have h2 : (Finset.univ.filter fun t : Fin (B (.inr ()) (.inr ())) ↦
        col (.inr ()) (.inr ()) t = ℓ).card = m_ab ℓ := hcol_ab ℓ
    simp only [Fintype.sum_unique, h1, h2]
    have := hsum_le ℓ; have := hlow₁ ℓ; dsimp [m_ab]; omega
  have hG'_deg_b : ∀ ℓ, (colorSubgraph G' c ℓ).degree b.1 ≤ n - s := fun ℓ ↦ by
    dsimp only [G', b, c]
    rw [degree_colorSubgraph_biadjColoring_inr, Fintype.sum_sum_type]
    have h1 : ∀ i : Fin r, (Finset.univ.filter fun t : Fin (B (.inl i) (.inr ())) ↦
        col (.inl i) (.inr ()) t = ℓ).card = A₁ i ℓ := fun i ↦ hcol₁ i ℓ
    have h2 : (Finset.univ.filter fun t : Fin (B (.inr ()) (.inr ())) ↦
        col (.inr ()) (.inr ()) t = ℓ).card = m_ab ℓ := hcol_ab ℓ
    simp only [Fintype.sum_unique, h1, h2]
    have := hsum_le ℓ; have := hlow₂ ℓ; dsimp [m_ab]; omega
  have hG'_ncard : ∀ ℓ, E(colorSubgraph G' c ℓ).ncard = ρ ℓ - symbolOcc L ℓ := fun ℓ ↦ by
    dsimp only [G', c]
    rw [ncard_edgeSet_colorSubgraph_biadjColoring, Fintype.sum_sum_type]
    have h0 : ∀ (i : Fin r) (j : Fin s), (Finset.univ.filter fun t : Fin (B (.inl i) (.inl j)) ↦
        col (.inl i) (.inl j) t = ℓ).card = 0 := fun _ _ ↦ hzero ℓ
    have h1 : ∀ i : Fin r, (Finset.univ.filter fun t : Fin (B (.inl i) (.inr ())) ↦
        col (.inl i) (.inr ()) t = ℓ).card = A₁ i ℓ := fun i ↦ hcol₁ i ℓ
    have h2 : ∀ j : Fin s, (Finset.univ.filter fun t : Fin (B (.inr ()) (.inl j)) ↦
        col (.inr ()) (.inl j) t = ℓ).card = A₂ j ℓ := fun j ↦ hcol₂ j ℓ
    have h3 : (Finset.univ.filter fun t : Fin (B (.inr ()) (.inr ())) ↦
        col (.inr ()) (.inr ()) t = ℓ).card = m_ab ℓ := hcol_ab ℓ
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, h0, h1, h2, h3,
      Finset.sum_const_zero, zero_add]
    have := hsum_le ℓ; dsimp [m_ab]; omega
  let uRow (i : Fin r) : {v : V(G') // v ≠ a ∧ v ≠ b} :=
    ⟨⟨.inl (.inl i), (Graph.vertexSet_ofBiadjMatrix B).symm ▸ Set.mem_univ _⟩,
      fun h ↦ Sum.inl_ne_inr (Sum.inl.inj (congrArg Subtype.val h)),
      fun h ↦ Sum.inl_ne_inr (congrArg Subtype.val h)⟩
  let uCol (j : Fin s) : {v : V(G') // v ≠ a ∧ v ≠ b} :=
    ⟨⟨.inr (.inl j), (Graph.vertexSet_ofBiadjMatrix B).symm ▸ Set.mem_univ _⟩,
      fun h ↦ Sum.inr_ne_inl (congrArg Subtype.val h),
      fun h ↦ Sum.inl_ne_inr (Sum.inr.inj (congrArg Subtype.val h))⟩
  let rowV (i : Fin n) : {v : V(G') // v ≠ a ∧ v ≠ b} ⊕ Fin (n - r) ⊕ Fin (n - s) :=
    if hi : i.1 < r then .inl (uRow ⟨i.1, hi⟩) else .inr (.inl ⟨i.1 - r, by omega⟩)
  let colV (j : Fin n) : {v : V(G') // v ≠ a ∧ v ≠ b} ⊕ Fin (n - r) ⊕ Fin (n - s) :=
    if hj : j.1 < s then .inl (uCol ⟨j.1, hj⟩) else .inr (.inr ⟨j.1 - s, by omega⟩)
  have hrowV_inj : Function.Injective rowV := fun i₁ i₂ h ↦ by
    by_cases h1 : i₁.1 < r <;> by_cases h2 : i₂.1 < r <;>
      simp only [rowV, h1, h2, ↓reduceDIte] at h
    · exact Fin.ext (congrArg (fun x : Fin r ↦ x.1)
        (Sum.inl.inj (Sum.inl.inj (congrArg Subtype.val (congrArg Subtype.val (Sum.inl.inj h))))))
    · cases h
    · cases h
    · have hv := congrArg (fun x : Fin (n - r) ↦ x.1) (Sum.inl.inj (Sum.inr.inj h))
      dsimp at hv; exact Fin.ext (by omega)
  have hcolV_inj : Function.Injective colV := fun j₁ j₂ h ↦ by
    by_cases h1 : j₁.1 < s <;> by_cases h2 : j₂.1 < s <;>
      simp only [colV, h1, h2, ↓reduceDIte] at h
    · exact Fin.ext (congrArg (fun x : Fin s ↦ x.1)
        (Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val (congrArg Subtype.val (Sum.inl.inj h))))))
    · cases h
    · cases h
    · have hv := congrArg (fun x : Fin (n - s) ↦ x.1) (Sum.inr.inj (Sum.inr.inj h))
      dsimp at hv; exact Fin.ext (by omega)
  refine canComplete_of_detachment_fill hr.le hs.le hρ hL F c' rowV colV
    (fun _ _ _ _ _ h ↦ hrowV_inj h) (fun _ _ _ _ _ h ↦ hcolV_inj h)
    (fun _ _ _ _ _ _ h1 h2 ↦ ⟨hrowV_inj h1, hcolV_inj h2⟩)
    (fun i₁ _ _ j₂ _ _ h ↦ by
      by_cases h1 : i₁.1 < r <;> by_cases h2 : j₂.1 < s <;>
        simp only [rowV, colV, h1, h2, ↓reduceDIte] at h
      · exact Sum.inl_ne_inr (congrArg Subtype.val (congrArg Subtype.val (Sum.inl.inj h)))
      · cases h
      · cases h
      · cases Sum.inr.inj h)
    (fun i j hnot ↦ by
      dsimp [rowV, colV]
      by_cases hi : i.1 < r <;> by_cases hj : j.1 < s
      · exact False.elim (hnot ⟨hi, hj⟩)
      · simp only [hi, hj, ↓reduceDIte]
        rw [Graph.edgeMultiplicity_symm]
        have h := hmult_b ⟨j.1 - s, by omega⟩ (uRow ⟨i.1, hi⟩)
        have hGb : G'.edgeMultiplicity b.1 (uRow ⟨i.1, hi⟩).1.1 = n - s := by simp [G', b, uRow, B]
        rw [hGb] at h; exact eq_one_of_isApproxDiv_self hq h
      · simp only [hi, hj, ↓reduceDIte]
        have h := hmult_a ⟨i.1 - r, by omega⟩ (uCol ⟨j.1, hj⟩)
        have hGa : G'.edgeMultiplicity a.1 (uCol ⟨j.1, hj⟩).1.1 = n - r := by simp [G', a, uCol, B]
        rw [hGa] at h; exact eq_one_of_isApproxDiv_self hp h
      · simp only [hi, hj, ↓reduceDIte]
        have h := hmult_ab ⟨i.1 - r, by omega⟩ ⟨j.1 - s, by omega⟩
        have hGab : G'.edgeMultiplicity a.1 b.1 = (n - r) * (n - s) := by simp [G', a, b, B]
        rw [hGab] at h; exact eq_one_of_isApproxDiv_self (Nat.mul_pos hp hq) h)
    (fun i _ ℓ _ ↦ by
      dsimp [rowV]; split_ifs with hi
      · rw [hcolor_other (uRow ⟨i.1, hi⟩), hG'_deg_row ⟨i.1, hi⟩ ℓ]
        have hle := hA₁_le ⟨i.1, hi⟩ ℓ; rw [auxRowAdj_apply] at hle; split_ifs at hle <;> omega
      · exact isApproxDiv_le_one_of_le hp (hG'_deg_a ℓ) (hcolor_a ⟨i.1 - r, by omega⟩ ℓ))
    (fun _ j ℓ _ ↦ by
      dsimp [colV]; split_ifs with hj
      · rw [hcolor_other (uCol ⟨j.1, hj⟩), hG'_deg_col ⟨j.1, hj⟩ ℓ]
        have hle := hA₂_le ⟨j.1, hj⟩ ℓ; rw [auxColAdj_apply] at hle; split_ifs at hle <;> omega
      · exact isApproxDiv_le_one_of_le hq (hG'_deg_b ℓ) (hcolor_b ⟨j.1 - s, by omega⟩ ℓ))
    (fun i _ ℓ _ hpos ↦ by
      simp only [rowV, Fin.val_castLE, i.2, ↓reduceDIte, Fin.eta] at hpos
      rw [hcolor_other (uRow i), hG'_deg_row i ℓ] at hpos
      have hle := hpos.trans (hA₁_le i ℓ); rw [auxRowAdj_apply] at hle
      split_ifs at hle with hmiss
      · exact hmiss
      · omega)
    (fun _ j ℓ _ hpos ↦ by
      simp only [colV, Fin.val_castLE, j.2, ↓reduceDIte, Fin.eta] at hpos
      rw [hcolor_other (uCol j), hG'_deg_col j ℓ] at hpos
      have hle := hpos.trans (hA₂_le j ℓ); rw [auxColAdj_apply] at hle
      split_ifs at hle with hmiss
      · exact hmiss
      · omega)
    (fun ℓ ↦ (hncard ℓ).trans (hG'_ncard ℓ))

/-- Main detachment reduction (Section 4): an `r × s` `ρ`-latin rectangle `L` (with `r ≤ n`,
`s ≤ n`) can be completed to an `n × n` `ρ`-latin square if and only if `HasAuxSubgraph r s n k ρ L`
holds. -/
theorem canCompleteRhoLatinFin_iff_hasAuxSubgraph {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k}
    (hρ : IsRhoMultiplicity n ρ) (hL : IsRhoLatinRect ρ L) :
    CanCompleteRhoLatinFin hr hs ρ L ↔ HasAuxSubgraph r s n k ρ L := by
  refine ⟨canComplete_to_hasAuxSubgraph hr hs, fun haux ↦ ?_⟩
  rw [hasAuxSubgraph_iff_exists_matrices] at haux
  obtain ⟨A₁, A₂, hA₁_le, hA₂_le, hA₁_row, hA₂_row, hsum_le, hlow₁, hlow₂⟩ := haux
  rcases hr.eq_or_lt with rfl | hrlt <;> rcases hs.eq_or_lt with rfl | hslt
  · rw [canCompleteRhoLatinFin_iff]
    refine ⟨L, isRhoLatinSquare_iff.mpr ⟨hL.isLatinRectangle, ?_⟩, fun _ _ ↦ rfl⟩
    exact eq_of_le_of_sum_eq hL.symbolOcc_le_rho
      (by rw [sum_symbolOcc_eq_mul, hρ.sum_eq]; simp [sq])
  · let Lt : Fin s → Fin r → Fin k := fun j i ↦ L i j
    have hLT : IsRhoLatinRect ρ Lt := isRhoLatinRect_iff.mpr
      ⟨⟨hL.isLatinRectangle.2, hL.isLatinRectangle.1⟩,
        fun ℓ ↦ by rw [symbolOcc_transpose L ℓ]; exact hL.symbolOcc_le_rho ℓ⟩
    have hA₂_zero : ∀ j ℓ, A₂ j ℓ = 0 := fun j ℓ ↦
      (Finset.sum_eq_zero_iff.mp (by simpa using hA₂_row j)) ℓ (Finset.mem_univ ℓ)
    have hcanT := canComplete_of_matrices_fullCols hslt hρ hLT A₁
      (fun i ℓ ↦ by
        have h := hA₁_le i ℓ; rw [auxRowAdj_apply] at h; rw [auxColAdj_apply]; exact h) hA₁_row
      (fun ℓ ↦ by
        have h := hsum_le ℓ
        simp only [hA₂_zero, Finset.sum_const_zero, add_zero] at h
        rwa [symbolOcc_transpose L ℓ])
      (fun ℓ ↦ by
        have h := hlow₂ ℓ
        simp only [hA₂_zero, Finset.sum_const_zero, zero_add] at h
        rw [symbolOcc_transpose L ℓ]; omega)
    rw [canCompleteRhoLatinFin_iff] at hcanT ⊢
    obtain ⟨L'T, hL'T, hExtT⟩ := hcanT
    exact ⟨fun i j ↦ L'T j i, isRhoLatinSquare_iff.mpr
      ⟨⟨hL'T.isLatinRectangle.2, hL'T.isLatinRectangle.1⟩,
        fun ℓ ↦ (symbolOcc_transpose L'T ℓ).trans (hL'T.symbolOcc_eq ℓ)⟩,
      fun i j ↦ hExtT j i⟩
  · have hA₁_zero : ∀ i ℓ, A₁ i ℓ = 0 := fun i ℓ ↦
      (Finset.sum_eq_zero_iff.mp (by simpa using hA₁_row i)) ℓ (Finset.mem_univ ℓ)
    exact canComplete_of_matrices_fullCols hrlt hρ hL A₂ hA₂_le hA₂_row
      (fun ℓ ↦ by simpa [hA₁_zero] using hsum_le ℓ)
      (fun ℓ ↦ by
        have h := hlow₁ ℓ
        simp only [hA₁_zero, Finset.sum_const_zero, zero_add] at h; omega)
  · exact canComplete_of_matrices_strict hrlt hslt hρ hL A₁ A₂ hA₁_le hA₂_le hA₁_row hA₂_row
      hsum_le hlow₁ hlow₂

end DetachmentReduction

end Papers.arxiv_2201_04793
