module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Łuczak, Joanna Polcyn, Zahra Rahimi,
   "On the restricted size Ramsey number for a pair of cycles", arXiv:2208.08350,
   https://arxiv.org/abs/2208.08350, DOI: https://doi.org/10.1016/j.disc.2024.113891. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Regularity.TwoColorSzemeredi
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2208_08350.Defs
public import Papers.arxiv_2208_08350.RegularityFacts

import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.Hall.Finite

/-!
# Structural Bipartiteness Lemmas for Two-Colorings of Almost-Complete Graphs

This module formalizes Lemmas 4.6 and 4.7 from Section 4 of
Tomasz Łuczak, Joanna Polcyn, and Zahra Rahimi, *On the restricted size Ramsey number for a pair
of cycles* (`arXiv:2208.08350v1`):

- `lemma_reducedColoring_bipartite_of_cliqueFree`: if the edges of an
  `ε`-almost-complete graph `K` on `s ≥ 1 / √ε` vertices (`0 < ε ≤ 10⁻¹ ^ 5`) are covered by
  red `R` and blue `B` so that `R` lacks property `M_{(1 / 2 + 13 * ε) * s}` and `B` is
  triangle-free (`B.CliqueFree 3`), then `B` contains an induced bipartite subgraph on disjoint
  sets `(W₁, W₂)` with `#W₁, #W₂ ≥ (1 / 2 - 13 * √ε) * s`.
- `lemma_reducedColoring_bipartite_of_no_matching`: for `0 < ε ≤ 10⁻¹ ^ 5` and
  sufficiently large `s ≥ s₀`, if neither `R` nor `B` has property `M_{(1 / 2 + 13 * ε) * s}`,
  then at least one color contains an induced bipartite subgraph on disjoint sets `(W₁, W₂)` with
  `#W₁, #W₂ ≥ (1 / 2 - 4 * √ε) * s`. This is proved directly via the Gallai–Edmonds structure
  theorem, Hall's marriage theorem, Dirac's theorem, and Fact 4.5.

## Main declarations

- `Papers.arxiv_2208_08350.lemma_reducedColoring_bipartite_of_cliqueFree`
- `Papers.arxiv_2208_08350.lemma_reducedColoring_bipartite_of_no_matching`

## Source correspondence

- `main.tex` (`arXiv:2208.08350v1`, lines 536–585):
  - Lemma 4.6 (, lines 536–558): `lemma_reducedColoring_bipartite_of_cliqueFree`.
  - Lemma 4.7 (, lines 560–585): `lemma_reducedColoring_bipartite_of_no_matching`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_08350

open Finset SimpleGraph

/-! ### 1. Numerical Bounds, High-Degree Sets, and Graph Helpers -/

section Helpers

private lemma sqrt_lt_0032 {ε : ℝ} (hε : 0 < ε) (hε_ub : ε ≤ 10⁻¹ ^ 5) :
    √ε < 0.0032 := by
  have h1 : ε < (0.0032 : ℝ) ^ 2 := by
    have hpow : (10⁻¹ : ℝ) ^ 5 = 0.00001 := by norm_num
    linarith [hpow]
  have hsqrt : √ε < √((0.0032 : ℝ) ^ 2) := Real.sqrt_lt_sqrt hε.le h1
  rwa [Real.sqrt_sq (by norm_num)] at hsqrt

private lemma thirteen_mul_le_sqrt {ε : ℝ} (hε : 0 < ε) (hε_ub : ε ≤ 10⁻¹ ^ 5) :
    13 * ε ≤ √ε := by
  have hsq : √ε < 0.0032 := sqrt_lt_0032 hε hε_ub
  have h0 : 0 < √ε := Real.sqrt_pos.mpr hε
  have he : ε = √ε * √ε := (Real.mul_self_sqrt hε.le).symm
  nlinarith

private lemma one_le_two_mul_sqrt_mul_card {W : Type*} [Fintype W] {ε : ℝ}
    (hε : 0 < ε) (hs : 1 / √ε ≤ Fintype.card W) :
    1 ≤ 2 * √ε * Fintype.card W := by
  have h1 : 1 ≤ √ε * Fintype.card W := (div_le_iff₀' (Real.sqrt_pos.mpr hε)).mp hs
  linarith

private lemma adj_right_of_partition {W : Type*} {K R B : SimpleGraph W}
    (hpart : ∀ u v, K.Adj u v → R.Adj u v ∨ B.Adj u v)
    {u v : W} (hK : K.Adj u v) (hnR : ¬R.Adj u v) : B.Adj u v :=
  (hpart u v hK).resolve_left hnR

private lemma adj_left_of_partition {W : Type*} {K R B : SimpleGraph W}
    (hpart : ∀ u v, K.Adj u v → R.Adj u v ∨ B.Adj u v)
    {u v : W} (hK : K.Adj u v) (hnB : ¬B.Adj u v) : R.Adj u v :=
  (hpart u v hK).resolve_right hnB

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨j, hj⟩
  · exact .inl rfl
  · exact .inr (hj.trans (congrArg Fin.succ (Subsingleton.elim j 0)))

private lemma not_cliqueFree_three_of_triangle {W : Type*} {H : SimpleGraph W}
    {a b c : W} (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c) :
    ¬H.CliqueFree 3 := by
  classical
  intro hcf
  refine hcf {a, b, c} ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
  · simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hac |
        exact hac.symm | exact hbc | exact hbc.symm
  · rw [card_insert_of_notMem (by simp [H.ne_of_adj hab, H.ne_of_adj hac]),
      card_pair (H.ne_of_adj hbc)]

private noncomputable def highDegSet {W : Type*} [Fintype W]
    (ε : ℝ) (K : SimpleGraph W) [DecidableRel K.Adj] : Finset W :=
  univ.filter fun v : W ↦ (1 - 2 * √ε) * Fintype.card W ≤ K.degree v

private lemma mem_highDegSet_iff {W : Type*} [Fintype W]
    {ε : ℝ} {K : SimpleGraph W} [DecidableRel K.Adj] {v : W} :
    v ∈ highDegSet ε K ↔ (1 - 2 * √ε) * Fintype.card W ≤ (K.degree v : ℝ) := by
  simp [highDegSet]

private lemma card_highDegSet_ge {W : Type*} [Fintype W] [DecidableEq W]
    {ε : ℝ} {K : SimpleGraph W} [DecidableRel K.Adj]
    (hε : 0 < ε) (hs : 1 / √ε ≤ Fintype.card W) (hK : IsAlmostComplete ε K) :
    (1 - √ε) * Fintype.card W ≤ #(highDegSet ε K) := by
  have hbad := fact_almostComplete_degree hε.le (one_le_two_mul_sqrt_mul_card hε hs) hK
  have hsplit : #(highDegSet ε K) +
      #(univ.filter fun v : W ↦ (K.degree v : ℝ) < (1 - 2 * √ε) * Fintype.card W) =
      Fintype.card W := by
    simpa [highDegSet, not_le] using
      card_filter_add_card_filter_not (s := (univ : Finset W))
        (fun v ↦ (1 - 2 * √ε) * Fintype.card W ≤ (K.degree v : ℝ))
  have hsplit_r : (#(highDegSet ε K) : ℝ) + #(univ.filter fun v : W ↦
      (K.degree v : ℝ) < (1 - 2 * √ε) * Fintype.card W) = Fintype.card W := by
    exact_mod_cast hsplit
  linarith

private lemma card_inter_highDegSet_ge {W : Type*} [Fintype W] [DecidableEq W]
    {ε : ℝ} {K : SimpleGraph W} [DecidableRel K.Adj]
    (hε : 0 < ε) (hs : 1 / √ε ≤ Fintype.card W) (hK : IsAlmostComplete ε K) (S : Finset W) :
    (#S : ℝ) - √ε * Fintype.card W ≤ #(S ∩ highDegSet ε K) := by
  have hV_comp : #(univ \ highDegSet ε K) + #(highDegSet ε K) = Fintype.card W := by
    rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ]
  have hbad : (#(univ \ highDegSet ε K) : ℝ) ≤ √ε * Fintype.card W := by
    have hV := card_highDegSet_ge hε hs hK
    have : (#(univ \ highDegSet ε K) : ℝ) + #(highDegSet ε K) = Fintype.card W := by
      exact_mod_cast hV_comp
    linarith
  have hcov : S ⊆ (S ∩ highDegSet ε K) ∪ (univ \ highDegSet ε K) := fun w hw ↦ by
    by_cases hwV : w ∈ highDegSet ε K
    · exact mem_union_left _ (mem_inter.mpr ⟨hw, hwV⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hwV⟩)
  have hle : (#S : ℝ) ≤ #(S ∩ highDegSet ε K) + #(univ \ highDegSet ε K) := by
    exact_mod_cast (card_le_card hcov).trans (card_union_le _ _)
  linarith

private lemma card_compl_neighborFinset_le {W : Type*} [Fintype W] [DecidableEq W]
    {ε : ℝ} {K : SimpleGraph W} [DecidableRel K.Adj] {v : W} (hv : v ∈ highDegSet ε K) :
    (#(univ \ K.neighborFinset v) : ℝ) ≤ 2 * √ε * Fintype.card W := by
  have hv_deg := mem_highDegSet_iff.mp hv
  have hc : #(univ \ K.neighborFinset v) + #(K.neighborFinset v) = Fintype.card W := by
    rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ]
  rw [card_neighborFinset_eq_degree] at hc
  have hcr : (#(univ \ K.neighborFinset v) : ℝ) + K.degree v = Fintype.card W := by
    exact_mod_cast hc
  linarith

private lemma card_neighborFinset_inter_ge {W : Type*} [Fintype W] [DecidableEq W]
    {ε : ℝ} {K : SimpleGraph W} [DecidableRel K.Adj] {v : W} (hv : v ∈ highDegSet ε K)
    (S : Finset W) :
    (#S : ℝ) - 2 * √ε * Fintype.card W ≤ #(K.neighborFinset v ∩ S) := by
  have hcov : S ⊆ (K.neighborFinset v ∩ S) ∪ (univ \ K.neighborFinset v) := fun w hw ↦ by
    rw [mem_union, mem_inter, mem_sdiff]
    by_cases hvw : w ∈ K.neighborFinset v
    · exact .inl ⟨hvw, hw⟩
    · exact .inr ⟨mem_univ _, hvw⟩
  have hle : (#S : ℝ) ≤ #(K.neighborFinset v ∩ S) + #(univ \ K.neighborFinset v) := by
    exact_mod_cast (card_le_card hcov).trans (card_union_le _ _)
  linarith [card_compl_neighborFinset_le hv]

private lemma card_filter_adj_ge {W : Type*} [Fintype W]
    {ε : ℝ} {K R B : SimpleGraph W} [DecidableRel K.Adj]
    (hpart : ∀ u v, K.Adj u v → R.Adj u v ∨ B.Adj u v)
    {v : W} (hv : v ∈ highDegSet ε K) (S : Finset W)
    (hnR : ∀ w ∈ S, ¬R.Adj v w) :
    (#S : ℝ) - 2 * √ε * Fintype.card W ≤
      @Finset.card W (@Finset.filter W (fun w ↦ B.Adj v w) (Classical.decPred _) S) := by
  classical
  have hsub : K.neighborFinset v ∩ S ⊆ S.filter fun w ↦ B.Adj v w := fun w hw ↦ by
    rw [mem_inter, mem_neighborFinset] at hw
    exact mem_filter.mpr ⟨hw.2, adj_right_of_partition hpart hw.1 (hnR w hw.2)⟩
  have hle : (#(K.neighborFinset v ∩ S) : ℝ) ≤ #(S.filter fun w ↦ B.Adj v w) := by
    exact_mod_cast card_le_card hsub
  have hcard_eq : (S.filter fun w ↦ B.Adj v w).card =
      @Finset.card W (@Finset.filter W (fun w ↦ B.Adj v w) (Classical.decPred _) S) := by congr 1
  linarith [card_neighborFinset_inter_ge hv S, hcard_eq]

private lemma exists_common_adj_in {W : Type*} [Fintype W]
    {ε : ℝ} {K R B : SimpleGraph W} [DecidableRel K.Adj]
    (hpart : ∀ u v, K.Adj u v → R.Adj u v ∨ B.Adj u v)
    {u v : W} (hu : u ∈ highDegSet ε K) (hv : v ∈ highDegSet ε K) (S : Finset W)
    (hS : 4 * √ε * Fintype.card W < #S)
    (huR : ∀ w ∈ S, ¬R.Adj u w) (hvR : ∀ w ∈ S, ¬R.Adj v w) :
    ∃ w ∈ S, B.Adj u w ∧ B.Adj v w := by
  classical
  let Nu := S.filter fun w ↦ B.Adj u w
  let Nv := S.filter fun w ↦ B.Adj v w
  have hNu : (#S : ℝ) - 2 * √ε * Fintype.card W ≤ #Nu := by
    simpa [Nu] using card_filter_adj_ge hpart hu S huR
  have hNv : (#S : ℝ) - 2 * √ε * Fintype.card W ≤ #Nv := by
    simpa [Nv] using card_filter_adj_ge hpart hv S hvR
  have hunion : (#(Nu ∪ Nv) : ℝ) ≤ #S := by
    exact_mod_cast card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hinc : (#(Nu ∪ Nv) : ℝ) + #(Nu ∩ Nv) = #Nu + #Nv := by
    exact_mod_cast card_union_add_card_inter Nu Nv
  have hinter_pos : 0 < #(Nu ∩ Nv) := by exact_mod_cast (by linarith : (0 : ℝ) < #(Nu ∩ Nv))
  obtain ⟨w, hw⟩ := card_pos.mp hinter_pos
  rw [mem_inter, mem_filter, mem_filter] at hw
  exact ⟨w, hw.1.1, hw.1.2, hw.2.2⟩

private lemma not_isBipartite_of_not_cliqueFree_three {α : Type*} {H : SimpleGraph α}
    (h : ¬H.CliqueFree 3) : ¬H.IsBipartite := by
  classical
  intro ⟨c⟩
  apply h
  intro t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.mp ht
  have h1 : (c x).val ≠ (c y).val := fun he ↦ c.valid hxy (Fin.ext he)
  have h2 : (c x).val ≠ (c z).val := fun he ↦ c.valid hxz (Fin.ext he)
  have h3 : (c y).val ≠ (c z).val := fun he ↦ c.valid hyz (Fin.ext he)
  have := (c x).isLt; have := (c y).isLt; have := (c z).isLt
  omega

private lemma not_cliqueFree_three_of_strict_dirac {α : Type*} [Fintype α]
    {H : SimpleGraph α} [DecidableRel H.Adj] (hne : Nonempty α)
    (hdirac : ∀ v : α, Fintype.card α < 2 * H.degree v) :
    ¬H.CliqueFree 3 := by
  classical
  obtain ⟨u⟩ := hne
  obtain ⟨v, hv_adj⟩ := (H.degree_pos_iff_exists_adj u).mp (by have := hdirac u; omega)
  have hinter_pos : 0 < #(H.neighborFinset u ∩ H.neighborFinset v) := by
    have hu := hdirac u
    have hv := hdirac v
    have hunion : #(H.neighborFinset u ∪ H.neighborFinset v) ≤ Fintype.card α := card_le_univ _
    have hinc := card_union_add_card_inter (H.neighborFinset u) (H.neighborFinset v)
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hinc
    omega
  obtain ⟨w, hw⟩ := card_pos.mp hinter_pos
  rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
  exact not_cliqueFree_three_of_triangle hv_adj hw.1 hw.2

private lemma hasNonBipartiteMatching_of_induced_hamiltonian {W : Type*} [DecidableEq W]
    {B : SimpleGraph W} {S : Finset W} {t : ℝ}
    (hEven : Even #S)
    (hHam : (B.induce (S : Set W)).IsHamiltonian)
    (hTri : ¬(B.induce (S : Set W)).CliqueFree 3) (ht : t ≤ #S) :
    HasNonBipartiteMatching t B := by
  classical
  let H := B.induce (S : Set W)
  have hcard : Fintype.card (S : Set W) = #S := Fintype.card_coe S
  have hConn : H.Connected := hHam.connected
  obtain ⟨M₀, hPM⟩ := hHam.exists_isPerfectMatching (by rw [hcard]; exact hEven)
  let f : H →g B := ⟨Subtype.val, fun huv ↦ huv⟩
  obtain ⟨x₀⟩ := hConn.nonempty
  let c : B.ConnectedComponent := B.connectedComponentMk (f x₀)
  have hsupp : ∀ x : (S : Set W), f x ∈ c.supp := fun x ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact (hConn x x₀).map f
  have hnb : ¬(B.induce c.supp).IsBipartite := by
    intro ⟨col⟩
    exact not_isBipartite_of_not_cliqueFree_three hTri
      ⟨col.comp ⟨fun x ↦ ⟨f x, hsupp x⟩, fun hxy ↦ f.map_adj hxy⟩⟩
  let M : B.Subgraph := M₀.map f
  have hM_verts : M.verts = (S : Set W) := by
    ext w
    simp only [M, Subgraph.map_verts, hPM.2.verts_eq_univ, Set.image_univ]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hw ↦ ⟨⟨w, hw⟩, rfl⟩⟩
  refine hasNonBipartiteMatching_iff.mpr ⟨c, M, hnb, hPM.1.map f Subtype.val_injective, ?_, ?_⟩
  · rw [hM_verts]; intro w hw; exact hsupp ⟨w, hw⟩
  · rw [hM_verts, Set.ncard_coe_finset]; exact Nat.ceil_le.mpr ht

private noncomputable def compFinset {W : Type*} [Fintype W] (H : SimpleGraph W)
    (c : H.ConnectedComponent) : Finset W := by
  classical exact univ.filter fun v ↦ v ∈ c.supp

private lemma mem_compFinset_iff {W : Type*} [Fintype W] {H : SimpleGraph W}
    {c : H.ConnectedComponent} {v : W} :
    v ∈ compFinset H c ↔ v ∈ c.supp := by
  classical simp [compFinset]

private lemma compFinset_eq_of_mem {W : Type*} [Fintype W] {H : SimpleGraph W}
    {c : H.ConnectedComponent} {v : W} (hv : v ∈ compFinset H c) :
    H.connectedComponentMk v = c :=
  (ConnectedComponent.mem_supp_iff _ _).mp (mem_compFinset_iff.mp hv)

private lemma mem_compFinset_self {W : Type*} [Fintype W] {H : SimpleGraph W} (v : W) :
    v ∈ compFinset H (H.connectedComponentMk v) :=
  mem_compFinset_iff.mpr rfl

private lemma compFinset_adj_closed {W : Type*} [Fintype W] {H : SimpleGraph W}
    {c : H.ConnectedComponent} {u v : W} (hu : u ∈ compFinset H c) (huv : H.Adj u v) :
    v ∈ compFinset H c :=
  mem_compFinset_iff.mpr ((ConnectedComponent.mem_supp_iff _ _).mpr
    ((ConnectedComponent.eq.mpr (Adj.reachable huv.symm)).trans (compFinset_eq_of_mem hu)))

private lemma disjoint_compFinset {W : Type*} [Fintype W] {H : SimpleGraph W}
    {c₁ c₂ : H.ConnectedComponent} (hne : c₁ ≠ c₂) :
    Disjoint (compFinset H c₁) (compFinset H c₂) :=
  Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
    hne ((compFinset_eq_of_mem hv₁).symm.trans (compFinset_eq_of_mem hv₂))

private lemma not_adj_of_compFinset_ne {W : Type*} [Fintype W] {H : SimpleGraph W}
    {c₁ c₂ : H.ConnectedComponent} (hne : c₁ ≠ c₂) {u v : W}
    (hu : u ∈ compFinset H c₁) (hv : v ∈ compFinset H c₂) : ¬H.Adj u v :=
  fun h ↦ Finset.disjoint_left.mp (disjoint_compFinset hne) (compFinset_adj_closed hu h) hv

end Helpers

/-! ### 2. Hall Matching Bipartiteness and Gallai–Edmonds Bridge -/

section HallAndGE

private lemma exists_matching_of_hall_left {W : Type*} [Fintype W] [DecidableEq W]
    {ε : ℝ} {K R B : SimpleGraph W} [DecidableRel K.Adj]
    (hε : 0 < ε) (hε_ub : ε ≤ 10⁻¹ ^ 5)
    (hpart : ∀ u v, K.Adj u v → R.Adj u v ∨ B.Adj u v)
    {X Y : Finset W} (hX : X ⊆ highDegSet ε K) (hY : Y ⊆ highDegSet ε K)
    (hdisj : Disjoint X Y) (hY_lb : (0.266 : ℝ) * Fintype.card W ≤ #Y) (hXY : #X ≤ #Y)
    (hnoR : ∀ x ∈ X, ∀ y ∈ Y, ¬R.Adj x y) :
    ∃ M : B.Subgraph, M.IsMatching ∧ M.verts ⊆ ((X ∪ Y : Finset W) : Set W) ∧
      2 * #X ≤ M.verts.ncard := by
  classical
  have hsqrt : √ε < 0.0032 := sqrt_lt_0032 hε hε_ub
  let t : ↥X → Finset W := fun x ↦ Y.filter fun y ↦ B.Adj x.1 y
  have hhall : ∀ S : Finset ↥X, #S ≤ #(S.biUnion t) := fun S ↦ by
    by_cases hSne : S.Nonempty
    · by_cases hcov : Y ⊆ S.biUnion t
      · have hS_le_X : #S ≤ #X := by
          simpa only [Fintype.card_coe] using card_le_univ S
        exact hS_le_X.trans (hXY.trans (card_le_card hcov))
      · obtain ⟨y, hyY, hy_not⟩ := not_subset.mp hcov
        let S_w : Finset W := S.image Subtype.val
        have hS_sub : S_w ⊆ univ \ K.neighborFinset y := fun x hx ↦ by
          obtain ⟨⟨x', hx'X⟩, hx'S, rfl⟩ := mem_image.mp hx
          refine mem_sdiff.mpr ⟨mem_univ _, fun hKadj ↦ hy_not ?_⟩
          rw [mem_neighborFinset] at hKadj
          refine mem_biUnion.mpr ⟨⟨x', hx'X⟩, hx'S, mem_filter.mpr ⟨hyY, ?_⟩⟩
          exact adj_right_of_partition hpart hKadj.symm (hnoR x' hx'X y hyY)
        have hS_card : (#S : ℝ) ≤ 2 * √ε * Fintype.card W := by
          have h1 : #S = #S_w := (card_image_of_injective S Subtype.val_injective).symm
          have h2 : (#S_w : ℝ) ≤ #(univ \ K.neighborFinset y) :=
            Nat.cast_le.mpr (card_le_card hS_sub)
          linarith [show (#S : ℝ) = #S_w by exact_mod_cast h1,
            card_compl_neighborFinset_le (hY hyY)]
        obtain ⟨x₀, hx₀⟩ := hSne
        have htx := card_filter_adj_ge hpart (hX x₀.2) Y (hnoR x₀.1 x₀.2)
        have htx' : (#Y : ℝ) - 2 * √ε * Fintype.card W ≤ #(t x₀) := by
          simpa [t] using htx
        have h4 : (4 : ℝ) * √ε * Fintype.card W ≤ #Y := by
          have hs_nn : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
          nlinarith
        have htx₀ : (#S : ℝ) ≤ #(t x₀) := by linarith
        exact (Nat.cast_le.mp htx₀).trans (card_le_card (subset_biUnion_of_mem t hx₀))
    · simp [not_nonempty_iff_eq_empty.mp hSne]
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  let Y' : Finset W := univ.image f
  have hY'_sub : Y' ⊆ Y := fun y hy ↦ by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp (hf_mem x)).1
  have hdisj' : Disjoint (X : Set W) (Y' : Set W) :=
    disjoint_coe.mpr (hdisj.mono_right hY'_sub)
  have hf_img : ∀ x : ↥X, f x ∈ (Y' : Set W) := fun x ↦
    mem_coe.mpr (mem_image_of_mem f (mem_univ x))
  let e : ↥X ≃ ↥Y' := Equiv.ofBijective
    (fun x ↦ ⟨f x, hf_img x⟩)
    ⟨fun x₁ x₂ h ↦ hf_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, _, hfx⟩ := mem_image.mp (mem_coe.mp hy)
      exact ⟨x, Subtype.ext hfx⟩⟩
  have hadj : ∀ x : ↥X, B.Adj x.1 (e x).1 := fun x ↦
    (mem_filter.mp (hf_mem x)).2
  obtain ⟨M, hM_verts, hM_match⟩ :=
    Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hdisj' e hadj
  refine ⟨M, hM_match, ?_, ?_⟩
  · rw [hM_verts]
    exact Set.union_subset (coe_subset.mpr subset_union_left)
      (coe_subset.mpr (hY'_sub.trans subset_union_right))
  · have hY'_card : #Y' = #X := by
      rw [← Fintype.card_coe X, ← Fintype.card_coe Y']
      exact (Fintype.card_of_bijective e.bijective).symm
    have hdisj_f : Disjoint X Y' := hdisj.mono_right hY'_sub
    rw [hM_verts, ← coe_union, Set.ncard_coe_finset, card_union_of_disjoint hdisj_f, hY'_card]
    omega

private lemma matching_of_hall_bipartite {W : Type*} [Fintype W] [DecidableEq W]
    {ε : ℝ} {K R B : SimpleGraph W} [DecidableRel K.Adj]
    (hε : 0 < ε) (hε_ub : ε ≤ 10⁻¹ ^ 5) (hs : 1 / √ε ≤ Fintype.card W)
    (hK : IsAlmostComplete ε K)
    (hpart : ∀ u v, K.Adj u v → R.Adj u v ∨ B.Adj u v)
    (hnoR_match : ¬HasNonBipartiteMatching ((1 / 2 + 13 * ε) * Fintype.card W) R)
    (hnoB_match : ¬HasNonBipartiteMatching ((1 / 2 + 13 * ε) * Fintype.card W) B)
    {X Y : Finset W} (hX : X ⊆ highDegSet ε K) (hY : Y ⊆ highDegSet ε K)
    (hdisj : Disjoint X Y)
    (hX_lb : (0.266 : ℝ) * Fintype.card W ≤ #X) (hY_lb : (0.266 : ℝ) * Fintype.card W ≤ #Y)
    (hnoR : ∀ x ∈ X, ∀ y ∈ Y, ¬R.Adj x y) :
    (∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬B.Adj x₁ x₂) ∧
      (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬B.Adj y₁ y₂) ∧
      (#X : ℝ) < (1 / 2 + 13 * ε + 2 * √ε) * Fintype.card W ∧
      (#Y : ℝ) < (1 / 2 + 13 * ε + 2 * √ε) * Fintype.card W := by
  have hsqrt : √ε < 0.0032 := sqrt_lt_0032 hε hε_ub
  have hsqrt_pos : 0 < √ε := Real.sqrt_pos.mpr hε
  have hs_pos : (0 : ℝ) < Fintype.card W := lt_of_lt_of_le (div_pos one_pos hsqrt_pos) hs
  have hX_ne : X.Nonempty := card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (by nlinarith))
  have hM_exists : ∃ M : B.Subgraph, M.IsMatching ∧
      M.verts ⊆ ((X ∪ Y : Finset W) : Set W) ∧ 2 * min #X #Y ≤ M.verts.ncard := by
    rcases le_total #X #Y with hle | hle
    · obtain ⟨M, hM, hsub, hcard⟩ :=
        exists_matching_of_hall_left hε hε_ub hpart hX hY hdisj hY_lb hle hnoR
      exact ⟨M, hM, hsub, by rwa [min_eq_left hle]⟩
    · obtain ⟨M, hM, hsub, hcard⟩ :=
        exists_matching_of_hall_left hε hε_ub hpart hY hX hdisj.symm hX_lb hle
          (fun y hy x hx h ↦ hnoR x hx y hy h.symm)
      refine ⟨M, hM, hsub.trans ?_, by rwa [min_eq_right hle]⟩
      rw [coe_union, coe_union, Set.union_comm]
  obtain ⟨M, hM_match, hM_sub, hM_card⟩ := hM_exists
  obtain ⟨x₀, hx₀⟩ := hX_ne
  let c : B.ConnectedComponent := B.connectedComponentMk x₀
  have h4Y : 4 * √ε * Fintype.card W < #Y := by nlinarith
  have h4X : 4 * √ε * Fintype.card W < #X := by nlinarith
  have hX_c : ∀ x ∈ X, x ∈ c.supp := fun x hx ↦ by
    obtain ⟨y, _, hx₀y, hxy⟩ := exists_common_adj_in hpart (hX hx₀) (hX hx) Y
      h4Y (hnoR x₀ hx₀) (hnoR x hx)
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact (Adj.reachable hxy).trans (Adj.reachable hx₀y.symm)
  have hY_c : ∀ y ∈ Y, y ∈ c.supp := fun y hy ↦ by
    have hex : ∃ x ∈ X, B.Adj y x := by
      classical
      have hY₀ := card_filter_adj_ge hpart (hY hy) X (fun x hx h ↦ hnoR x hx y hy h.symm)
      have h2X : 2 * √ε * Fintype.card W < #X := by nlinarith
      have hpos : 0 < (X.filter fun x ↦ B.Adj y x).card := by
        exact_mod_cast (by linarith [hY₀] :
          (0 : ℝ) < @Finset.card W (@Finset.filter W (fun x ↦ B.Adj y x) (Classical.decPred _) X))
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    obtain ⟨x, hx, hyx⟩ := hex
    have hx_supp := hX_c x hx
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hx_supp ⊢
    exact (Adj.reachable hyx).trans hx_supp
  have hXY_c : ((X ∪ Y : Finset W) : Set W) ⊆ c.supp := fun z hz ↦ by
    rcases mem_union.mp (mem_coe.mp hz) with hzX | hzY; exacts [hX_c z hzX, hY_c z hzY]
  have hceil : ⌈(1 / 2 + 13 * ε) * Fintype.card W⌉₊ ≤ M.verts.ncard := by
    refine le_trans (Nat.ceil_le.mpr ?_) hM_card
    have hmin_r : (0.266 : ℝ) * Fintype.card W ≤ min (#X : ℝ) (#Y : ℝ) := le_min hX_lb hY_lb
    push_cast; nlinarith
  have hbip : (B.induce c.supp).IsBipartite := by
    by_contra hnb
    exact hnoB_match (hasNonBipartiteMatching_iff.mpr
      ⟨c, M, hnb, hM_match, hM_sub.trans hXY_c, hceil⟩)
  have hcf : (B.induce c.supp).CliqueFree 3 := by
    by_contra hnb; exact not_isBipartite_of_not_cliqueFree_three hnb hbip
  have hX_indep : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬B.Adj x₁ x₂ := fun x₁ hx₁ x₂ hx₂ hadj ↦ by
    obtain ⟨y, hy, h1y, h2y⟩ := exists_common_adj_in hpart (hX hx₁) (hX hx₂) Y
      h4Y (hnoR x₁ hx₁) (hnoR x₂ hx₂)
    exact not_cliqueFree_three_of_triangle
      (a := ⟨x₁, hX_c x₁ hx₁⟩) (b := ⟨x₂, hX_c x₂ hx₂⟩) (c := ⟨y, hY_c y hy⟩)
      hadj h1y h2y hcf
  have hY_indep : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬B.Adj y₁ y₂ := fun y₁ hy₁ y₂ hy₂ hadj ↦ by
    obtain ⟨x, hx, h1x, h2x⟩ := exists_common_adj_in hpart (hY hy₁) (hY hy₂) X
      h4X (fun x hx h ↦ hnoR x hx y₁ hy₁ h.symm) (fun x hx h ↦ hnoR x hx y₂ hy₂ h.symm)
    exact not_cliqueFree_three_of_triangle
      (a := ⟨y₁, hY_c y₁ hy₁⟩) (b := ⟨y₂, hY_c y₂ hy₂⟩) (c := ⟨x, hX_c x hx⟩)
      hadj h1x h2x hcf
  have hS_ub : ∀ {S : Finset W}, (∀ u ∈ S, ∀ v ∈ S, ¬B.Adj u v) →
      (#S : ℝ) < (1 / 2 + 13 * ε + 2 * √ε) * Fintype.card W := by
    intro S hS_ind; by_contra! hge
    have h11 : 11 * √ε * Fintype.card W ≤ #S := by nlinarith
    have hm := hasNonBipartiteMatching_of_almostComplete_monochromatic hε hs hK h11
      (fun u v hu hv huv ↦ adj_left_of_partition hpart huv (hS_ind u hu v hv))
    exact hnoR_match (hm.mono_threshold (by linarith))
  exact ⟨hX_indep, hY_indep, hS_ub hX_indep, hS_ub hY_indep⟩

private lemma gallaiEdmonds_nonbipartite_comp_props {W : Type*} [Fintype W]
    {R : SimpleGraph W} {t : ℝ} (hnoR : ¬HasNonBipartiteMatching t R)
    (c : R.ConnectedComponent) (hnb : ¬(R.induce c.supp).IsBipartite) :
    (R.maxMatchedOn (compFinset R c) : ℝ) < t ∧
      #(compFinset R c) + #(R.gallaiEdmondsA (compFinset R c)) =
        R.maxMatchedOn (compFinset R c) + #(R.gallaiEdmondsComps (compFinset R c)) ∧
      ∃ I : Finset W, I ⊆ compFinset R c ∧ #I = #(R.gallaiEdmondsComps (compFinset R c)) ∧
        ∀ u ∈ I, ∀ v ∈ I, ¬R.Adj u v := by
  classical
  let C := compFinset R c
  obtain ⟨m, hm, hmmax⟩ := R.exists_isMatchOn_maxMatchedOn C
  let M : R.Subgraph :=
    { verts := ((C.filter fun v ↦ (m v).isSome) : Set W)
      Adj := fun u v ↦ u ∈ C ∧ m u = some v
      adj_sub := fun huv ↦ (hm.1 _ _ huv.2).2.2
      edge_vert := fun huv ↦ mem_coe.mpr (mem_filter.mpr ⟨huv.1, by simp [huv.2]⟩)
      symm := ⟨fun u v huv ↦ ⟨(hm.1 u v huv.2).2.1, hm.2 u v huv.2⟩⟩ }
  have hM_match : M.IsMatching := by
    intro v hv
    obtain ⟨hvC, hv_some⟩ := mem_filter.mp (mem_coe.mp hv)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv_some
    exact ⟨w, ⟨hvC, hw⟩, fun _ hw' ↦ Option.some.inj (hw'.2.symm.trans hw)⟩
  have hM_sub : M.verts ⊆ c.supp := fun _ hv ↦
    mem_compFinset_iff.mp (mem_filter.mp (mem_coe.mp hv)).1
  have hM_card : M.verts.ncard = R.maxMatchedOn C := by
    change ((C.filter fun v ↦ (m v).isSome) : Set W).ncard = R.maxMatchedOn C
    rw [Set.ncard_coe_finset]
    exact hmmax
  have hmax_lt : R.maxMatchedOn C < ⌈t⌉₊ := by
    by_contra! hge
    exact hnoR (hasNonBipartiteMatching_iff.mpr ⟨c, M, hnb, hM_match, hM_sub, hM_card ▸ hge⟩)
  have hmax_lt_r : (R.maxMatchedOn C : ℝ) < t := Nat.lt_ceil.mp hmax_lt
  obtain ⟨_, hstruct⟩ := R.gallai_edmonds_structure C
  obtain ⟨hCbasic, hCclosed, hCdisj, _⟩ := R.gallaiEdmondsComps_props C
  let rep : { K : Finset W // K ∈ R.gallaiEdmondsComps C } → W := fun K ↦
    (hCbasic K.1 K.2).1.choose
  have hrep_mem : ∀ K : { K : Finset W // K ∈ R.gallaiEdmondsComps C }, rep K ∈ K.1 :=
    fun K ↦ (hCbasic K.1 K.2).1.choose_spec
  have hrep_inj : Function.Injective rep := fun K₁ K₂ heq ↦ by
    by_contra hne
    have hne' : K₁.1 ≠ K₂.1 := fun h ↦ hne (Subtype.ext h)
    exact Finset.disjoint_left.mp (hCdisj K₁.2 K₂.2 hne') (hrep_mem K₁) (heq ▸ hrep_mem K₂)
  let I : Finset W := (R.gallaiEdmondsComps C).attach.image rep
  refine ⟨hmax_lt_r, hstruct, I, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨K, _, rfl⟩ := mem_image.mp hx
    exact R.gallaiEdmondsD_subset C ((hCbasic K.1 K.2).2.1 (hrep_mem K))
  · rw [card_image_of_injective _ hrep_inj, card_attach]
  · intro u hu v hv hadj
    obtain ⟨K₁, _, rfl⟩ := mem_image.mp hu
    obtain ⟨K₂, _, rfl⟩ := mem_image.mp hv
    have hv_K₁ := hCclosed K₁.1 K₁.2 (rep K₁) (hrep_mem K₁) (rep K₂)
      ((hCbasic K₂.1 K₂.2).2.1 (hrep_mem K₂)) hadj
    by_cases heq : K₁ = K₂
    · subst heq; exact R.loopless.irrefl _ hadj
    · have hne' : K₁.1 ≠ K₂.1 := fun h ↦ heq (Subtype.ext h)
      exact Finset.disjoint_left.mp (hCdisj K₁.2 K₂.2 hne') hv_K₁ (hrep_mem K₂)

end HallAndGE

/-! ### 3. Lemma 4.6: Triangle-Free Blue Case -/

section LemmaL1

private lemma indep_lt_11_sqrt_of_cliqueFree {W : Type*} [Fintype W] [DecidableEq W]
    {ε : ℝ} {K R B : SimpleGraph W} [DecidableRel K.Adj]
    (hε : 0 < ε) (hs : 1 / √ε ≤ Fintype.card W) (hK : IsAlmostComplete ε K)
    (hpart : ∀ u v, K.Adj u v → R.Adj u v ∨ B.Adj u v)
    (hBcf : B.CliqueFree 3) {I : Finset W} (hI : ∀ u ∈ I, ∀ v ∈ I, ¬R.Adj u v) :
    (#I : ℝ) < 11 * √ε * Fintype.card W := by
  by_contra! hge
  obtain ⟨I', hI'_sub, _, _, _, hTri, _, _⟩ := fact_almostComplete_hamiltonian hε hs hK hge
  classical
  rw [CliqueFree] at hTri
  push Not at hTri
  obtain ⟨t, ht⟩ := hTri
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
  exact not_cliqueFree_three_of_triangle
    (adj_right_of_partition hpart hab (hI a.1 (hI'_sub a.2) b.1 (hI'_sub b.2)))
    (adj_right_of_partition hpart hac (hI a.1 (hI'_sub a.2) c.1 (hI'_sub c.2)))
    (adj_right_of_partition hpart hbc (hI b.1 (hI'_sub b.2) c.1 (hI'_sub c.2))) hBcf

private lemma card_compFinset_lt_of_cliqueFree {W : Type*} [Fintype W] [DecidableEq W]
    {ε : ℝ} {K R B : SimpleGraph W} [DecidableRel K.Adj]
    (hε : 0 < ε) (hε_ub : ε ≤ 10⁻¹ ^ 5) (hs : 1 / √ε ≤ Fintype.card W)
    (hK : IsAlmostComplete ε K) (hpart : ∀ u v, K.Adj u v → R.Adj u v ∨ B.Adj u v)
    (hnoR : ¬HasNonBipartiteMatching ((1 / 2 + 13 * ε) * Fintype.card W) R)
    (hBcf : B.CliqueFree 3) (c : R.ConnectedComponent) :
    (#(compFinset R c) : ℝ) < (1 / 2 + 12 * √ε) * Fintype.card W := by
  classical
  have hsqrt : √ε < 0.0032 := sqrt_lt_0032 hε hε_ub
  have h13 : 13 * ε ≤ √ε := thirteen_mul_le_sqrt hε hε_ub
  have hsqrt_pos : 0 < √ε := Real.sqrt_pos.mpr hε
  have hs_pos : (0 : ℝ) < Fintype.card W := lt_of_lt_of_le (div_pos one_pos hsqrt_pos) hs
  by_cases hbip : (R.induce c.supp).IsBipartite
  · obtain ⟨col⟩ := hbip
    let C := compFinset R c
    let I₀ := C.filter fun v ↦ ∃ hv : v ∈ c.supp, col ⟨v, hv⟩ = 0
    let I₁ := C.filter fun v ↦ ∃ hv : v ∈ c.supp, col ⟨v, hv⟩ = 1
    have hI₀_ind : ∀ u ∈ I₀, ∀ v ∈ I₀, ¬R.Adj u v := fun u hu v hv hadj ↦ by
      obtain ⟨_, _, hcu⟩ := mem_filter.mp hu
      obtain ⟨_, _, hcv⟩ := mem_filter.mp hv
      exact absurd (hcu.trans hcv.symm) (col.valid hadj)
    have hI₁_ind : ∀ u ∈ I₁, ∀ v ∈ I₁, ¬R.Adj u v := fun u hu v hv hadj ↦ by
      obtain ⟨_, _, hcu⟩ := mem_filter.mp hu
      obtain ⟨_, _, hcv⟩ := mem_filter.mp hv
      exact absurd (hcu.trans hcv.symm) (col.valid hadj)
    have hcov : C ⊆ I₀ ∪ I₁ := fun v hv ↦ by
      have hvs := mem_compFinset_iff.mp hv
      rcases fin2_cases (col ⟨v, hvs⟩) with h0 | h1
      · exact mem_union_left _ (mem_filter.mpr ⟨hv, hvs, h0⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hv, hvs, h1⟩)
    have h0 := indep_lt_11_sqrt_of_cliqueFree hε hs hK hpart hBcf hI₀_ind
    have h1 := indep_lt_11_sqrt_of_cliqueFree hε hs hK hpart hBcf hI₁_ind
    have hle : (#C : ℝ) ≤ #I₀ + #I₁ := by
      exact_mod_cast (card_le_card hcov).trans (card_union_le _ _)
    nlinarith
  · obtain ⟨hmax_lt, hstruct, I, _, hI_card, hI_ind⟩ :=
      gallaiEdmonds_nonbipartite_comp_props hnoR c hbip
    have hI_lt := indep_lt_11_sqrt_of_cliqueFree hε hs hK hpart hBcf hI_ind
    have hle : (#(compFinset R c) : ℝ) ≤ R.maxMatchedOn (compFinset R c) + #I := by
      rw [hI_card]
      exact_mod_cast (show #(compFinset R c) ≤
        R.maxMatchedOn (compFinset R c) + #(R.gallaiEdmondsComps (compFinset R c)) by omega)
    nlinarith

private lemma exists_comp_from_highDeg_seed {W : Type*} [Fintype W] [DecidableEq W]
    {ε : ℝ} {K R B : SimpleGraph W} [DecidableRel K.Adj]
    (hε : 0 < ε) (hε_ub : ε ≤ 10⁻¹ ^ 5) (hs : 1 / √ε ≤ Fintype.card W)
    (hK : IsAlmostComplete ε K) (hpart : ∀ u v, K.Adj u v → R.Adj u v ∨ B.Adj u v)
    (hnoR : ¬HasNonBipartiteMatching ((1 / 2 + 13 * ε) * Fintype.card W) R)
    (hBcf : B.CliqueFree 3) {u : W} (hu : u ∈ highDegSet ε K) :
    ∃ c : R.ConnectedComponent, c ≠ R.connectedComponentMk u ∧
      (1 / 2 - 17 * √ε) * Fintype.card W ≤ #(compFinset R c) := by
  have hsqrt : √ε < 0.0032 := sqrt_lt_0032 hε hε_ub
  have hsqrt_pos : 0 < √ε := Real.sqrt_pos.mpr hε
  have hs_pos : (0 : ℝ) < Fintype.card W := lt_of_lt_of_le (div_pos one_pos hsqrt_pos) hs
  let Cu := compFinset R (R.connectedComponentMk u)
  have hCu_lt := card_compFinset_lt_of_cliqueFree hε hε_ub hs hK hpart hnoR hBcf
    (R.connectedComponentMk u)
  let N := (K.neighborFinset u \ Cu) ∩ highDegSet ε K
  have hN_B : ∀ w ∈ N, B.Adj u w := fun w hw ↦ by
    have hw' := mem_sdiff.mp (mem_inter.mp hw).1
    exact adj_right_of_partition hpart ((mem_neighborFinset K u w).mp hw'.1)
      (fun hR ↦ hw'.2 (compFinset_adj_closed (mem_compFinset_self u) hR))
  have hN_ind_B : ∀ x ∈ N, ∀ y ∈ N, ¬B.Adj x y := fun x hx y hy hBxy ↦
    not_cliqueFree_three_of_triangle (hN_B x hx) (hN_B y hy) hBxy hBcf
  have hN_ge : (1 / 2 - 15 * √ε) * Fintype.card W ≤ #N := by
    have hdeg_u := mem_highDegSet_iff.mp hu
    have h1 : (#(K.neighborFinset u) : ℝ) - #Cu ≤ #(K.neighborFinset u \ Cu) := by
      have hcov : K.neighborFinset u ⊆ (K.neighborFinset u \ Cu) ∪ Cu := fun w hw ↦ by
        by_cases hwC : w ∈ Cu <;> simp [hw, hwC]
      have hle_r : (#(K.neighborFinset u) : ℝ) ≤ #(K.neighborFinset u \ Cu) + #Cu := by
        exact_mod_cast (card_le_card hcov).trans (card_union_le _ _)
      linarith
    rw [card_neighborFinset_eq_degree] at h1
    linarith [card_inter_highDegSet_ge hε hs hK (K.neighborFinset u \ Cu)]
  have hN_11 : 11 * √ε * Fintype.card W ≤ #N := by nlinarith
  obtain ⟨S, hS_sub, hS_ge, _, _, _, hS_conn, _⟩ :=
    fact_almostComplete_hamiltonian hε hs hK hN_11
  obtain ⟨⟨v₀, hv₀⟩⟩ := hS_conn.nonempty
  let c : R.ConnectedComponent := R.connectedComponentMk v₀
  have hS_sub_c : S ⊆ compFinset R c := fun v hv ↦ by
    obtain ⟨p⟩ := hS_conn ⟨v, hv⟩ ⟨v₀, hv₀⟩
    let f : K.induce (S : Set W) →g R := ⟨Subtype.val, fun {a b} hab ↦
      adj_left_of_partition hpart hab (hN_ind_B a.1 (hS_sub a.2) b.1 (hS_sub b.2))⟩
    rw [mem_compFinset_iff, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact (p.map f).reachable
  have hc_ne : c ≠ R.connectedComponentMk u := fun heq ↦
    (mem_sdiff.mp (mem_inter.mp (hS_sub hv₀)).1).2
      (mem_compFinset_iff.mpr (heq ▸ mem_compFinset_iff.mp (hS_sub_c hv₀)))
  have hc_ge : (1 / 2 - 17 * √ε) * Fintype.card W ≤ #(compFinset R c) := by
    have hle : (#S : ℝ) ≤ #(compFinset R c) := Nat.cast_le.mpr (card_le_card hS_sub_c)
    linarith
  exact ⟨c, hc_ne, hc_ge⟩

/-- **Lemma 4.6** (, `main.tex` lines 536–558): if `0 < ε ≤ 10⁻¹ ^ 5`,
`1 / √ε ≤ Fintype.card W`, `K` is `ε`-almost-complete on `W`, every `K`-edge lies in `R` or `B`,
`R` does not have property `M_{(1 / 2 + 13 * ε) * Fintype.card W}`, and `B` is triangle-free,
then `B` contains an induced bipartite subgraph on disjoint sets `(W₁, W₂)` of sizes at least
`(1 / 2 - 13 * √ε) * Fintype.card W`. -/
theorem lemma_reducedColoring_bipartite_of_cliqueFree {W : Type*} [Fintype W] [DecidableEq W]
    {ε : ℝ} {K R B : SimpleGraph W} [DecidableRel K.Adj]
    (hε : 0 < ε) (hε_ub : ε ≤ 10⁻¹ ^ 5) (hs : 1 / √ε ≤ Fintype.card W)
    (hK : IsAlmostComplete ε K)
    (hpart : ∀ u v, K.Adj u v → R.Adj u v ∨ B.Adj u v)
    (hnoR : ¬HasNonBipartiteMatching ((1 / 2 + 13 * ε) * Fintype.card W) R)
    (hBcf : B.CliqueFree 3) :
    ∃ W₁ W₂ : Finset W, Disjoint W₁ W₂ ∧
      (1 / 2 - 13 * √ε) * Fintype.card W ≤ #W₁ ∧
      (1 / 2 - 13 * √ε) * Fintype.card W ≤ #W₂ ∧
      (∀ u ∈ W₁, ∀ v ∈ W₁, ¬B.Adj u v) ∧
      (∀ u ∈ W₂, ∀ v ∈ W₂, ¬B.Adj u v) := by
  have hsqrt : √ε < 0.0032 := sqrt_lt_0032 hε hε_ub
  have hsqrt_pos : 0 < √ε := Real.sqrt_pos.mpr hε
  have hs_pos : (0 : ℝ) < Fintype.card W := lt_of_lt_of_le (div_pos one_pos hsqrt_pos) hs
  have hV₀_ge := card_highDegSet_ge hε hs hK
  have hV₀_ne : (highDegSet ε K).Nonempty :=
    card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (by nlinarith))
  obtain ⟨u₁, hu₁⟩ := hV₀_ne
  obtain ⟨c₂, _, hc₂_ge⟩ :=
    exists_comp_from_highDeg_seed hε hε_ub hs hK hpart hnoR hBcf hu₁
  have hc₂V_ne : (compFinset R c₂ ∩ highDegSet ε K).Nonempty := by
    have h := card_inter_highDegSet_ge hε hs hK (compFinset R c₂)
    exact card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (by nlinarith))
  obtain ⟨u₂, hu₂⟩ := hc₂V_ne
  have hu₂_c₂ := compFinset_eq_of_mem (mem_inter.mp hu₂).1
  obtain ⟨c₁, hc₁_ne', hc₁_ge⟩ := exists_comp_from_highDeg_seed hε hε_ub hs hK hpart hnoR hBcf
    (mem_inter.mp hu₂).2
  have hc₁_ne : c₁ ≠ c₂ := hu₂_c₂ ▸ hc₁_ne'
  let C₁ := compFinset R c₁
  let C₂ := compFinset R c₂
  have hC₁C₂_disj : Disjoint C₁ C₂ := disjoint_compFinset hc₁_ne
  have hV₀_sub : highDegSet ε K ⊆ C₁ ∪ C₂ := by
    intro u₃ hu₃
    by_contra hu₃_not
    let c₃ := R.connectedComponentMk u₃
    have hu₃_C₃ : u₃ ∈ compFinset R c₃ := mem_compFinset_self u₃
    have hc₃₁ : c₃ ≠ c₁ := fun h ↦ hu₃_not (mem_union_left _ (by subst h; exact hu₃_C₃))
    have hc₃₂ : c₃ ≠ c₂ := fun h ↦ hu₃_not (mem_union_right _ (by subst h; exact hu₃_C₃))
    let B₁ := K.neighborFinset u₃ ∩ C₁
    let B₂ := K.neighborFinset u₃ ∩ C₂
    have hB₁_ge : (1 / 2 - 19 * √ε) * Fintype.card W ≤ #B₁ := by
      linarith [card_neighborFinset_inter_ge hu₃ C₁]
    have hB₂_ge : (1 / 2 - 19 * √ε) * Fintype.card W ≤ #B₂ := by
      linarith [card_neighborFinset_inter_ge hu₃ C₂]
    have hB₁V_ne : (B₁ ∩ highDegSet ε K).Nonempty := by
      have h := card_inter_highDegSet_ge hε hs hK B₁
      exact card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (by nlinarith))
    obtain ⟨x, hx⟩ := hB₁V_ne
    have hxB₁ := (mem_inter.mp hx).1
    have hKB₂_pos : 0 < #(K.neighborFinset x ∩ B₂) := by
      have h := card_neighborFinset_inter_ge (mem_inter.mp hx).2 B₂
      exact_mod_cast (by nlinarith : (0 : ℝ) < #(K.neighborFinset x ∩ B₂))
    obtain ⟨y, hy⟩ := card_pos.mp hKB₂_pos
    have hxC₁ := (mem_inter.mp hxB₁).2
    have hyC₂ := (mem_inter.mp (mem_inter.mp hy).2).2
    have hBu₃x := adj_right_of_partition hpart
      ((mem_neighborFinset K u₃ x).mp (mem_inter.mp hxB₁).1)
      (not_adj_of_compFinset_ne hc₃₁ hu₃_C₃ hxC₁)
    have hBu₃y := adj_right_of_partition hpart
      ((mem_neighborFinset K u₃ y).mp (mem_inter.mp (mem_inter.mp hy).2).1)
      (not_adj_of_compFinset_ne hc₃₂ hu₃_C₃ hyC₂)
    have hBxy := adj_right_of_partition hpart
      ((mem_neighborFinset K x y).mp (mem_inter.mp hy).1)
      (not_adj_of_compFinset_ne hc₁_ne hxC₁ hyC₂)
    exact not_cliqueFree_three_of_triangle hBu₃x hBu₃y hBxy hBcf
  let W₁ := C₁ ∩ highDegSet ε K
  let W₂ := C₂ ∩ highDegSet ε K
  have hW_disj : Disjoint W₁ W₂ := hC₁C₂_disj.mono inter_subset_left inter_subset_left
  have hW_union : W₁ ∪ W₂ = highDegSet ε K := by
    ext v; simp only [W₁, W₂, mem_union, mem_inter]
    exact ⟨fun h ↦ h.elim And.right And.right, fun hv ↦
      (mem_union.mp (hV₀_sub hv)).elim (fun h1 ↦ .inl ⟨h1, hv⟩) (fun h2 ↦ .inr ⟨h2, hv⟩)⟩
  have hW_sum_r : (#W₁ : ℝ) + #W₂ = #(highDegSet ε K) := by
    exact_mod_cast (by rw [← card_union_of_disjoint hW_disj, hW_union] :
      #W₁ + #W₂ = #(highDegSet ε K))
  have hC₁_lt := card_compFinset_lt_of_cliqueFree hε hε_ub hs hK hpart hnoR hBcf c₁
  have hC₂_lt := card_compFinset_lt_of_cliqueFree hε hε_ub hs hK hpart hnoR hBcf c₂
  have hW₁_le : (#W₁ : ℝ) ≤ #C₁ := Nat.cast_le.mpr (card_le_card inter_subset_left)
  have hW₂_le : (#W₂ : ℝ) ≤ #C₂ := Nat.cast_le.mpr (card_le_card inter_subset_left)
  have hW₁_ge : (1 / 2 - 13 * √ε) * Fintype.card W ≤ #W₁ := by linarith
  have hW₂_ge : (1 / 2 - 13 * √ε) * Fintype.card W ≤ #W₂ := by linarith
  have hW₁_ind : ∀ u ∈ W₁, ∀ v ∈ W₁, ¬B.Adj u v := fun u hu v hv hBuv ↦ by
    obtain ⟨w, _, huw, hvw⟩ := exists_common_adj_in hpart
      (mem_inter.mp hu).2 (mem_inter.mp hv).2 W₂ (by nlinarith)
      (fun w hw ↦ not_adj_of_compFinset_ne hc₁_ne (mem_inter.mp hu).1 (mem_inter.mp hw).1)
      (fun w hw ↦ not_adj_of_compFinset_ne hc₁_ne (mem_inter.mp hv).1 (mem_inter.mp hw).1)
    exact not_cliqueFree_three_of_triangle hBuv huw hvw hBcf
  have hW₂_ind : ∀ u ∈ W₂, ∀ v ∈ W₂, ¬B.Adj u v := fun u hu v hv hBuv ↦ by
    obtain ⟨w, _, huw, hvw⟩ := exists_common_adj_in hpart
      (mem_inter.mp hu).2 (mem_inter.mp hv).2 W₁ (by nlinarith)
      (fun w hw ↦ not_adj_of_compFinset_ne hc₁_ne.symm (mem_inter.mp hu).1 (mem_inter.mp hw).1)
      (fun w hw ↦ not_adj_of_compFinset_ne hc₁_ne.symm (mem_inter.mp hv).1 (mem_inter.mp hw).1)
    exact not_cliqueFree_three_of_triangle hBuv huw hvw hBcf
  exact ⟨W₁, W₂, hW_disj, hW₁_ge, hW₂_ge, hW₁_ind, hW₂_ind⟩

end LemmaL1

/-! ### 4. Lemma 4.7: General No-Large-Nonbipartite-Matching Case -/

section LemmaL2

private lemma greedy_split_small_comps {W : Type*} [DecidableEq W] {s : ℝ} (hs_pos : 0 < s)
    (U : Finset (Finset W)) (hdisj : (U : Set (Finset W)).PairwiseDisjoint id)
    (hsmall : ∀ P ∈ U, (#P : ℝ) < 0.266 * s)
    (hlarge : (0.266 : ℝ) * s ≤ #(U.biUnion id)) :
    ∃ S ⊆ U, (0.266 : ℝ) * s ≤ #(S.biUnion id) ∧ (#(S.biUnion id) : ℝ) < 0.532 * s := by
  induction U using Finset.induction_on with
  | empty =>
    simp only [biUnion_empty, card_empty, Nat.cast_zero] at hlarge
    linarith
  | @insert P U hP ih =>
    have hdisj_U : (U : Set (Finset W)).PairwiseDisjoint id :=
      hdisj.subset (coe_subset.mpr (subset_insert P U))
    have hsmall_U : ∀ Q ∈ U, (#Q : ℝ) < 0.266 * s := fun Q hQ ↦ hsmall Q (mem_insert_of_mem hQ)
    by_cases hU : (0.266 : ℝ) * s ≤ #(U.biUnion id)
    · obtain ⟨S, hSU, h1, h2⟩ := ih hdisj_U hsmall_U hU
      exact ⟨S, hSU.trans (subset_insert P U), h1, h2⟩
    · have hU_lt : (#(U.biUnion id) : ℝ) < 0.266 * s := lt_of_not_ge hU
      have hP_disj : Disjoint P (U.biUnion id) := Finset.disjoint_left.mpr fun x hxP hxU ↦ by
        obtain ⟨Q, hQU, hxQ⟩ := mem_biUnion.mp hxU
        exact Finset.disjoint_left.mp (hdisj (mem_coe.mpr (mem_insert_self P U))
          (mem_coe.mpr (mem_insert_of_mem hQU)) (fun heq ↦ hP (heq ▸ hQU))) hxP hxQ
      have hcard_eq : #((insert P U).biUnion id) = #P + #(U.biUnion id) := by
        rw [biUnion_insert, id_eq, card_union_of_disjoint hP_disj]
      refine ⟨insert P U, Subset.rfl, hlarge, ?_⟩
      have hP_lt := hsmall P (mem_insert_self P U)
      have hcast : (#((insert P U).biUnion id) : ℝ) = #P + #(U.biUnion id) := by
        exact_mod_cast hcard_eq
      linarith

private lemma reducedColoring_case_small_comps {W : Type*} [Fintype W] [DecidableEq W]
    {ε : ℝ} {K R B : SimpleGraph W} [DecidableRel K.Adj]
    (hε : 0 < ε) (hε_ub : ε ≤ 10⁻¹ ^ 5) (hs : 1 / √ε ≤ Fintype.card W)
    (hK : IsAlmostComplete ε K)
    (hpart : ∀ u v, K.Adj u v → R.Adj u v ∨ B.Adj u v)
    (hnoR : ¬HasNonBipartiteMatching ((1 / 2 + 13 * ε) * Fintype.card W) R)
    (hnoB : ¬HasNonBipartiteMatching ((1 / 2 + 13 * ε) * Fintype.card W) B)
    (hsmall : ∀ c : R.ConnectedComponent, (#(compFinset R c) : ℝ) ≤ 0.73 * Fintype.card W) :
    ∃ W₁ W₂ : Finset W, Disjoint W₁ W₂ ∧
      (1 / 2 - 4 * √ε) * Fintype.card W ≤ #W₁ ∧
      (1 / 2 - 4 * √ε) * Fintype.card W ≤ #W₂ ∧
      (((∀ u ∈ W₁, ∀ v ∈ W₁, ¬R.Adj u v) ∧ (∀ u ∈ W₂, ∀ v ∈ W₂, ¬R.Adj u v)) ∨
       ((∀ u ∈ W₁, ∀ v ∈ W₁, ¬B.Adj u v) ∧ (∀ u ∈ W₂, ∀ v ∈ W₂, ¬B.Adj u v))) := by
  classical
  have hsqrt : √ε < 0.0032 := sqrt_lt_0032 hε hε_ub
  have h13s : 13 * ε * Fintype.card W ≤ √ε * Fintype.card W :=
    mul_le_mul_of_nonneg_right (thirteen_mul_le_sqrt hε hε_ub) (Nat.cast_nonneg _)
  have hsqrt_pos : 0 < √ε := Real.sqrt_pos.mpr hε
  have hs_pos : (0 : ℝ) < Fintype.card W := lt_of_lt_of_le (div_pos one_pos hsqrt_pos) hs
  let V₀ := highDegSet ε K
  have hV₀_ge := card_highDegSet_ge hε hs hK
  have hXY_setup : ∃ X Y : Finset W, X ⊆ V₀ ∧ Y ⊆ V₀ ∧ Disjoint X Y ∧ X ∪ Y = V₀ ∧
      (0.266 : ℝ) * Fintype.card W ≤ #X ∧ (0.266 : ℝ) * Fintype.card W ≤ #Y ∧
      ∀ x ∈ X, ∀ y ∈ Y, ¬R.Adj x y := by
    by_cases hex : ∃ c : R.ConnectedComponent,
        (0.266 : ℝ) * Fintype.card W ≤ #(compFinset R c ∩ V₀)
    · obtain ⟨c, hc⟩ := hex
      let X := compFinset R c ∩ V₀
      let Y := V₀ \ X
      have hX_le : (#X : ℝ) ≤ 0.73 * Fintype.card W :=
        (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (hsmall c)
      have hsum_r : (#X : ℝ) + #Y = #V₀ := by
        exact_mod_cast (by rw [add_comm, card_sdiff_add_card_eq_card inter_subset_right] :
          #X + #Y = #V₀)
      refine ⟨X, Y, inter_subset_right, sdiff_subset, disjoint_sdiff_self_right,
        union_sdiff_of_subset inter_subset_right, hc, by nlinarith, fun x hx y hy hR ↦ ?_⟩
      exact (mem_sdiff.mp hy).2 (mem_inter.mpr ⟨compFinset_adj_closed (mem_inter.mp hx).1 hR,
        sdiff_subset hy⟩)
    · push Not at hex
      let parts : Finset (Finset W) :=
        V₀.image fun v ↦ compFinset R (R.connectedComponentMk v) ∩ V₀
      have hparts_disj : (parts : Set (Finset W)).PairwiseDisjoint id := by
        intro P₁ hP₁ P₂ hP₂ hne
        obtain ⟨v₁, _, rfl⟩ := mem_image.mp (mem_coe.mp hP₁)
        obtain ⟨v₂, _, rfl⟩ := mem_image.mp (mem_coe.mp hP₂)
        have hcne : R.connectedComponentMk v₁ ≠ R.connectedComponentMk v₂ :=
          fun h ↦ hne (by rw [h])
        exact (disjoint_compFinset hcne).mono inter_subset_left inter_subset_left
      have hparts_un : parts.biUnion id = V₀ := by
        ext v; simp only [parts, mem_biUnion, id_eq, mem_image]
        exact ⟨fun ⟨_, ⟨_, _, rfl⟩, hv⟩ ↦ (mem_inter.mp hv).2,
          fun hv ↦ ⟨_, ⟨v, hv, rfl⟩, mem_inter.mpr ⟨mem_compFinset_self v, hv⟩⟩⟩
      have hparts_small : ∀ P ∈ parts, (#P : ℝ) < 0.266 * Fintype.card W := fun P hP ↦ by
        obtain ⟨v, _, rfl⟩ := mem_image.mp hP; exact hex (R.connectedComponentMk v)
      have hV₀_266 : (0.266 : ℝ) * Fintype.card W ≤ #(parts.biUnion id) := by
        rw [hparts_un]; nlinarith
      obtain ⟨S, hS_sub, hS_lb, hS_ub⟩ :=
        greedy_split_small_comps hs_pos parts hparts_disj hparts_small hV₀_266
      let X := S.biUnion id
      let Y := V₀ \ X
      have hX_V₀ : X ⊆ V₀ := by
        rw [← hparts_un]; exact biUnion_subset_biUnion_of_subset_left id hS_sub
      have hsum_r : (#X : ℝ) + #Y = #V₀ := by
        exact_mod_cast (by rw [add_comm, card_sdiff_add_card_eq_card hX_V₀] : #X + #Y = #V₀)
      refine ⟨X, Y, hX_V₀, sdiff_subset, disjoint_sdiff_self_right,
        union_sdiff_of_subset hX_V₀, hS_lb, by nlinarith, fun x hx y hy hR ↦ ?_⟩
      obtain ⟨P, hPS, hxP⟩ := mem_biUnion.mp hx
      obtain ⟨v, _, rfl⟩ := mem_image.mp (hS_sub hPS)
      exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨_, hPS,
        mem_inter.mpr ⟨compFinset_adj_closed (mem_inter.mp hxP).1 hR, sdiff_subset hy⟩⟩)
  obtain ⟨X, Y, hX_V₀, hY_V₀, hdisj, hunion, hX_lb, hY_lb, hnoR_XY⟩ := hXY_setup
  obtain ⟨hX_ind, hY_ind, hX_ub, hY_ub⟩ := matching_of_hall_bipartite hε hε_ub hs hK hpart
    hnoR hnoB hX_V₀ hY_V₀ hdisj hX_lb hY_lb hnoR_XY
  have hsum : (#X : ℝ) + #Y = #V₀ := by
    exact_mod_cast (by rw [← card_union_of_disjoint hdisj, hunion] : #X + #Y = #V₀)
  refine ⟨X, Y, hdisj, ?_, ?_, .inr ⟨hX_ind, hY_ind⟩⟩ <;> linarith

private lemma reducedColoring_case_large_bipartite {W : Type*} [Fintype W] [DecidableEq W]
    {ε : ℝ} {K R B : SimpleGraph W} [DecidableRel K.Adj]
    (hε : 0 < ε) (hε_ub : ε ≤ 10⁻¹ ^ 5) (hs : 1 / √ε ≤ Fintype.card W)
    (hK : IsAlmostComplete ε K)
    (hpart : ∀ u v, K.Adj u v → R.Adj u v ∨ B.Adj u v)
    (hnoB : ¬HasNonBipartiteMatching ((1 / 2 + 13 * ε) * Fintype.card W) B)
    (c₁ : R.ConnectedComponent) (hc₁_gt : (0.73 : ℝ) * Fintype.card W < #(compFinset R c₁))
    (hbip : (R.induce c₁.supp).IsBipartite) :
    ∃ W₁ W₂ : Finset W, Disjoint W₁ W₂ ∧
      (1 / 2 - 4 * √ε) * Fintype.card W ≤ #W₁ ∧
      (1 / 2 - 4 * √ε) * Fintype.card W ≤ #W₂ ∧
      (((∀ u ∈ W₁, ∀ v ∈ W₁, ¬R.Adj u v) ∧ (∀ u ∈ W₂, ∀ v ∈ W₂, ¬R.Adj u v)) ∨
       ((∀ u ∈ W₁, ∀ v ∈ W₁, ¬B.Adj u v) ∧ (∀ u ∈ W₂, ∀ v ∈ W₂, ¬B.Adj u v))) := by
  classical
  have hsqrt : √ε < 0.0032 := sqrt_lt_0032 hε hε_ub
  have h13s : 13 * ε * Fintype.card W ≤ √ε * Fintype.card W :=
    mul_le_mul_of_nonneg_right (thirteen_mul_le_sqrt hε hε_ub) (Nat.cast_nonneg _)
  have hsqrt_pos : 0 < √ε := Real.sqrt_pos.mpr hε
  have hs_pos : (0 : ℝ) < Fintype.card W := lt_of_lt_of_le (div_pos one_pos hsqrt_pos) hs
  obtain ⟨col⟩ := hbip
  let C₁ := compFinset R c₁
  let A₁ := C₁.filter fun v ↦ ∃ hv : v ∈ c₁.supp, col ⟨v, hv⟩ = 0
  let A₂ := C₁.filter fun v ↦ ∃ hv : v ∈ c₁.supp, col ⟨v, hv⟩ = 1
  have hA_ind : ∀ i : Fin 2, ∀ u ∈ C₁.filter (fun v ↦ ∃ hv : v ∈ c₁.supp, col ⟨v, hv⟩ = i),
      ∀ v ∈ C₁.filter (fun v ↦ ∃ hv : v ∈ c₁.supp, col ⟨v, hv⟩ = i), ¬R.Adj u v := by
    intro i u hu v hv hadj
    obtain ⟨_, _, hcu⟩ := mem_filter.mp hu
    obtain ⟨_, _, hcv⟩ := mem_filter.mp hv
    exact absurd (hcu.trans hcv.symm) (col.valid hadj)
  have hA₁_ind : ∀ u ∈ A₁, ∀ v ∈ A₁, ¬R.Adj u v := hA_ind 0
  have hA₂_ind : ∀ u ∈ A₂, ∀ v ∈ A₂, ¬R.Adj u v := hA_ind 1
  have hA_disj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
    obtain ⟨_, _, hc1⟩ := mem_filter.mp hv₁
    obtain ⟨_, _, hc2⟩ := mem_filter.mp hv₂
    exact absurd (hc1.symm.trans hc2) (by decide)
  have hA_un : A₁ ∪ A₂ = C₁ := by
    ext v; simp only [A₁, A₂, mem_union, mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ ?_⟩
    have hvs := mem_compFinset_iff.mp hv
    rcases fin2_cases (col ⟨v, hvs⟩) with h0 | h1
    · exact .inl ⟨hv, hvs, h0⟩
    · exact .inr ⟨hv, hvs, h1⟩
  have hA_sum : (#A₁ : ℝ) + #A₂ = #C₁ := by
    exact_mod_cast (by rw [← card_union_of_disjoint hA_disj, hA_un] : #A₁ + #A₂ = #C₁)
  have hA_ub : ∀ {S : Finset W}, (∀ u ∈ S, ∀ v ∈ S, ¬R.Adj u v) →
      (#S : ℝ) < (1 / 2 + 13 * ε + 2 * √ε) * Fintype.card W := by
    intro S hS_ind; by_contra! hge
    have h11 : 11 * √ε * Fintype.card W ≤ #S := by nlinarith
    have hm := hasNonBipartiteMatching_of_almostComplete_monochromatic hε hs hK h11
      (fun u v hu hv huv ↦ adj_right_of_partition hpart huv (hS_ind u hu v hv))
    exact hnoB (hm.mono_threshold (by linarith))
  have hA₁_ub := hA_ub hA₁_ind
  have hA₂_ub := hA_ub hA₂_ind
  have hA₁_11 : 11 * √ε * Fintype.card W ≤ #A₁ := by nlinarith
  have hA₂_11 : 11 * √ε * Fintype.card W ≤ #A₂ := by nlinarith
  obtain ⟨A₁', hA₁'_sub, hA₁'_ge, _, _, hTri₁, hConn₁, M₁, hPM₁⟩ :=
    fact_almostComplete_hamiltonian hε hs hK hA₁_11
  obtain ⟨A₂', hA₂'_sub, hA₂'_ge, _, _, _, hConn₂, M₂, hPM₂⟩ :=
    fact_almostComplete_hamiltonian hε hs hK hA₂_11
  have hV₀_sub : highDegSet ε K ⊆ C₁ := by
    intro v hv
    by_contra hvC₁
    have hKB₁_pos : 0 < #(K.neighborFinset v ∩ A₁') := by
      have h := card_neighborFinset_inter_ge hv A₁'
      exact_mod_cast (by nlinarith : (0 : ℝ) < #(K.neighborFinset v ∩ A₁'))
    have hKB₂_pos : 0 < #(K.neighborFinset v ∩ A₂') := by
      have h := card_neighborFinset_inter_ge hv A₂'
      exact_mod_cast (by nlinarith : (0 : ℝ) < #(K.neighborFinset v ∩ A₂'))
    obtain ⟨x₁, hx₁⟩ := card_pos.mp hKB₁_pos
    obtain ⟨x₂, hx₂⟩ := card_pos.mp hKB₂_pos
    have hx₁A₁' := (mem_inter.mp hx₁).2
    have hx₂A₂' := (mem_inter.mp hx₂).2
    have hBvx₁ : B.Adj v x₁ := adj_right_of_partition hpart
      ((mem_neighborFinset K v x₁).mp (mem_inter.mp hx₁).1)
      (fun hR ↦ hvC₁ (compFinset_adj_closed (mem_filter.mp (hA₁'_sub hx₁A₁')).1 hR.symm))
    have hBvx₂ : B.Adj v x₂ := adj_right_of_partition hpart
      ((mem_neighborFinset K v x₂).mp (mem_inter.mp hx₂).1)
      (fun hR ↦ hvC₁ (compFinset_adj_closed (mem_filter.mp (hA₂'_sub hx₂A₂')).1 hR.symm))
    let f₁ : K.induce (A₁' : Set W) →g B := ⟨Subtype.val, fun {a b} hab ↦
      adj_right_of_partition hpart hab (hA₁_ind a.1 (hA₁'_sub a.2) b.1 (hA₁'_sub b.2))⟩
    let f₂ : K.induce (A₂' : Set W) →g B := ⟨Subtype.val, fun {a b} hab ↦
      adj_right_of_partition hpart hab (hA₂_ind a.1 (hA₂'_sub a.2) b.1 (hA₂'_sub b.2))⟩
    let c := B.connectedComponentMk v
    have hA₁'_c : ∀ z : (A₁' : Set W), z.1 ∈ c.supp := fun z ↦ by
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact ((hConn₁ z ⟨x₁, hx₁A₁'⟩).map f₁).trans (Adj.reachable hBvx₁.symm)
    have hA₂'_c : ∀ z : (A₂' : Set W), z.1 ∈ c.supp := fun z ↦ by
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact ((hConn₂ z ⟨x₂, hx₂A₂'⟩).map f₂).trans (Adj.reachable hBvx₂.symm)
    have hnb : ¬(B.induce c.supp).IsBipartite := by
      intro ⟨col_c⟩
      exact not_isBipartite_of_not_cliqueFree_three hTri₁
        ⟨col_c.comp ⟨fun z ↦ ⟨z.1, hA₁'_c z⟩, fun {a b} hab ↦ f₁.map_adj hab⟩⟩
    let M₁' := M₁.map f₁
    let M₂' := M₂.map f₂
    have hM₁'_verts : M₁'.verts = (A₁' : Set W) := by
      ext w; simp only [M₁', Subgraph.map_verts, hPM₁.2.verts_eq_univ, Set.image_univ]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hw ↦ ⟨⟨w, hw⟩, rfl⟩⟩
    have hM₂'_verts : M₂'.verts = (A₂' : Set W) := by
      ext w; simp only [M₂', Subgraph.map_verts, hPM₂.2.verts_eq_univ, Set.image_univ]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hw ↦ ⟨⟨w, hw⟩, rfl⟩⟩
    have hM₁'_match := hPM₁.1.map f₁ Subtype.val_injective
    have hM₂'_match := hPM₂.1.map f₂ Subtype.val_injective
    have hdisj_sup : Disjoint M₁'.support M₂'.support := by
      rw [hM₁'_match.support_eq_verts, hM₂'_match.support_eq_verts, hM₁'_verts, hM₂'_verts]
      exact disjoint_coe.mpr (hA_disj.mono hA₁'_sub hA₂'_sub)
    have hM_sub : (M₁' ⊔ M₂').verts ⊆ c.supp := by
      rw [Subgraph.verts_sup, hM₁'_verts, hM₂'_verts]
      rintro w (hw | hw); exacts [hA₁'_c ⟨w, hw⟩, hA₂'_c ⟨w, hw⟩]
    have hM_card : ⌈(1 / 2 + 13 * ε) * Fintype.card W⌉₊ ≤ (M₁' ⊔ M₂').verts.ncard := by
      rw [Subgraph.verts_sup, hM₁'_verts, hM₂'_verts, ← coe_union, Set.ncard_coe_finset,
        card_union_of_disjoint (hA_disj.mono hA₁'_sub hA₂'_sub)]
      exact Nat.ceil_le.mpr (by push_cast; nlinarith)
    exact hnoB (hasNonBipartiteMatching_iff.mpr
      ⟨c, M₁' ⊔ M₂', hnb, hM₁'_match.sup hM₂'_match hdisj_sup, hM_sub, hM_card⟩)
  have hC₁_ge : (1 - √ε) * Fintype.card W ≤ #C₁ :=
    (card_highDegSet_ge hε hs hK).trans (Nat.cast_le.mpr (card_le_card hV₀_sub))
  refine ⟨A₁, A₂, hA_disj, ?_, ?_, .inl ⟨hA₁_ind, hA₂_ind⟩⟩ <;> linarith

private lemma ge_one_part_bound {W : Type*} [DecidableEq W]
    {A C_even V₀ P₁ : Finset W} {K_comps : Finset (Finset W)} {m : ℕ} {s : ℝ}
    (hK_pos : ∀ K ∈ K_comps, 1 ≤ #K)
    (hGE : 2 * #A + #C_even + ∑ K ∈ K_comps, (#K - 1) = m)
    (hm : (m : ℝ) < 0.502 * s) (hP₁_gt : (0.35 : ℝ) * s < #P₁) (h1s : (1 : ℝ) ≤ 0.001 * s)
    (h1 : P₁ = C_even ∩ V₀ ∨ ∃ K₁ ∈ K_comps, P₁ = K₁ ∩ V₀) :
    (#A : ℝ) < 0.077 * s ∧ (#P₁ : ℝ) < 0.503 * s := by
  rcases h1 with rfl | ⟨K₁, hK₁, rfl⟩
  · have hP₁_le : (#(C_even ∩ V₀) : ℝ) ≤ #C_even :=
      Nat.cast_le.mpr (card_le_card inter_subset_left)
    have hGE_r : (2 : ℝ) * #A + #C_even ≤ m := by exact_mod_cast (by omega : 2 * #A + #C_even ≤ m)
    exact ⟨by linarith, by linarith⟩
  · have hP₁_le : (#(K₁ ∩ V₀) : ℝ) ≤ #K₁ := Nat.cast_le.mpr (card_le_card inter_subset_left)
    have hK₁_pos : 1 ≤ #K₁ := hK_pos K₁ hK₁
    have hsum_le : #K₁ - 1 ≤ ∑ K ∈ K_comps, (#K - 1) :=
      single_le_sum (f := fun K ↦ #K - 1) (fun _ _ ↦ Nat.zero_le _) hK₁
    have hGE_r : (2 : ℝ) * #A + (#K₁ - 1 : ℕ) ≤ m := by
      exact_mod_cast (by omega : 2 * #A + (#K₁ - 1) ≤ m)
    rw [Nat.cast_sub hK₁_pos, Nat.cast_one] at hGE_r
    exact ⟨by linarith, by linarith⟩

private lemma ge_two_parts_bound {W : Type*} [DecidableEq W]
    {C_even V₀ P₁ P₂ : Finset W} {K_comps : Finset (Finset W)} {m : ℕ}
    (hK_pos : ∀ K ∈ K_comps, 1 ≤ #K) (hGE : #C_even + ∑ K ∈ K_comps, (#K - 1) ≤ m)
    (hne : P₁ ≠ P₂)
    (h1 : P₁ = C_even ∩ V₀ ∨ ∃ K₁ ∈ K_comps, P₁ = K₁ ∩ V₀)
    (h2 : P₂ = C_even ∩ V₀ ∨ ∃ K₂ ∈ K_comps, P₂ = K₂ ∩ V₀) :
    (#P₁ : ℝ) - 1 + ((#P₂ : ℝ) - 1) ≤ m := by
  have hsingle : ∀ {K₀ : Finset W}, K₀ ∈ K_comps →
      #C_even + (#K₀ - 1) ≤ m ∧ (#(K₀ ∩ V₀) : ℝ) ≤ #K₀ ∧ 1 ≤ #K₀ := fun hK₀ ↦ by
    have hsum := single_le_sum (f := fun K ↦ #K - 1) (fun _ _ ↦ Nat.zero_le _) hK₀
    exact ⟨by omega, Nat.cast_le.mpr (card_le_card inter_subset_left), hK_pos _ hK₀⟩
  have hEv : (#(C_even ∩ V₀) : ℝ) ≤ #C_even := Nat.cast_le.mpr (card_le_card inter_subset_left)
  rcases h1 with rfl | ⟨K₁, hK₁, rfl⟩ <;> rcases h2 with h2eq | ⟨K₂, hK₂, h2eq⟩
  · exact (hne h2eq.symm).elim
  · subst h2eq; obtain ⟨hb, h2', hK₂_pos⟩ := hsingle hK₂
    have hbr : (#C_even : ℝ) + (#K₂ - 1 : ℕ) ≤ m := by exact_mod_cast hb
    rw [Nat.cast_sub hK₂_pos, Nat.cast_one] at hbr; linarith
  · subst h2eq; obtain ⟨hb, h1', hK₁_pos⟩ := hsingle hK₁
    have hbr : ((#K₁ - 1 : ℕ) : ℝ) + #C_even ≤ m := by
      exact_mod_cast (by omega : (#K₁ - 1) + #C_even ≤ m)
    rw [Nat.cast_sub hK₁_pos, Nat.cast_one] at hbr; linarith
  · subst h2eq
    have hK₁₂ : K₁ ≠ K₂ := fun h ↦ hne (by rw [h])
    obtain ⟨_, h1', hK₁_pos⟩ := hsingle hK₁
    obtain ⟨_, h2', hK₂_pos⟩ := hsingle hK₂
    have hpair : (#K₁ - 1) + (#K₂ - 1) ≤ ∑ K ∈ K_comps, (#K - 1) := by
      have h1 := add_sum_erase K_comps (fun K ↦ #K - 1) hK₁
      have h2 := add_sum_erase (K_comps.erase K₁) (fun K ↦ #K - 1)
        (mem_erase.mpr ⟨hK₁₂.symm, hK₂⟩)
      omega
    have hbr : ((#K₁ - 1 : ℕ) : ℝ) + (#K₂ - 1 : ℕ) ≤ m := by exact_mod_cast (by omega : _ ≤ m)
    rw [Nat.cast_sub hK₁_pos, Nat.cast_sub hK₂_pos, Nat.cast_one] at hbr; linarith

private lemma ge_part_classify {W : Type*} [Fintype W] [DecidableEq W]
    {R : SimpleGraph W} {c₁ : R.ConnectedComponent} {V₀ : Finset W}
    (hc₁_gt : (0.73 : ℝ) * Fintype.card W < #(compFinset R c₁))
    {P : Finset W} (hP_ne : P.Nonempty) (hP_gt : (0.35 : ℝ) * Fintype.card W < #P)
    (hP_mem : P ∈ insert ((compFinset R c₁ \ (R.gallaiEdmondsD (compFinset R c₁) ∪
        R.gallaiEdmondsA (compFinset R c₁))) ∩ V₀)
      ((R.gallaiEdmondsComps (compFinset R c₁)).image (· ∩ V₀) ∪
        (univ \ compFinset R c₁).image fun v ↦ compFinset R (R.connectedComponentMk v) ∩ V₀)) :
    P = (compFinset R c₁ \ (R.gallaiEdmondsD (compFinset R c₁) ∪
        R.gallaiEdmondsA (compFinset R c₁))) ∩ V₀ ∨
      ∃ K ∈ R.gallaiEdmondsComps (compFinset R c₁), P = K ∩ V₀ := by
  classical
  rcases mem_insert.mp hP_mem with h0 | h1
  · exact .inl h0
  · rcases mem_union.mp h1 with hKm | hOm
    · obtain ⟨K, hK, hEq⟩ := mem_image.mp hKm
      exact .inr ⟨K, hK, hEq.symm⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hOm
      exfalso
      have hne_c : R.connectedComponentMk v ≠ c₁ := fun heq ↦
        (mem_sdiff.mp hv).2 (mem_compFinset_iff.mpr (heq ▸ rfl))
      have hle_W : #(compFinset R (R.connectedComponentMk v)) + #(compFinset R c₁) ≤
          Fintype.card W := by
        rw [← card_union_of_disjoint (disjoint_compFinset hne_c)]
        exact card_le_univ _
      have hP_le : (#(compFinset R (R.connectedComponentMk v) ∩ V₀) : ℝ) ≤
          #(compFinset R (R.connectedComponentMk v)) :=
        Nat.cast_le.mpr (card_le_card inter_subset_left)
      have hle_W_r : (#(compFinset R (R.connectedComponentMk v)) : ℝ) + #(compFinset R c₁) ≤
          Fintype.card W := by
        exact_mod_cast hle_W
      linarith [hP_ne.card_pos]

private lemma reducedColoring_case_large_nonbipartite {W : Type*} [Fintype W] [DecidableEq W]
    {ε : ℝ} {K R B : SimpleGraph W} [DecidableRel K.Adj]
    (hε : 0 < ε) (hε_ub : ε ≤ 10⁻¹ ^ 5) (hs : 1 / √ε ≤ Fintype.card W)
    (hs1000 : 1000 ≤ Fintype.card W) (hK : IsAlmostComplete ε K)
    (hpart : ∀ u v, K.Adj u v → R.Adj u v ∨ B.Adj u v)
    (hnoR : ¬HasNonBipartiteMatching ((1 / 2 + 13 * ε) * Fintype.card W) R)
    (hnoB : ¬HasNonBipartiteMatching ((1 / 2 + 13 * ε) * Fintype.card W) B)
    (c₁ : R.ConnectedComponent) (hc₁_gt : (0.73 : ℝ) * Fintype.card W < #(compFinset R c₁))
    (hnb : ¬(R.induce c₁.supp).IsBipartite) :
    False := by
  classical
  have hsqrt : √ε < 0.0032 := sqrt_lt_0032 hε hε_ub
  have hsqrt_pos : 0 < √ε := Real.sqrt_pos.mpr hε
  have hs_pos : (0 : ℝ) < Fintype.card W := lt_of_lt_of_le (div_pos one_pos hsqrt_pos) hs
  have h1_le_001s : (1 : ℝ) ≤ 0.001 * Fintype.card W := by
    have : (1000 : ℝ) ≤ Fintype.card W := by exact_mod_cast hs1000
    linarith
  let C₁ := compFinset R c₁
  let D := R.gallaiEdmondsD C₁
  let A := R.gallaiEdmondsA C₁
  let K_comps := R.gallaiEdmondsComps C₁
  let C_even := C₁ \ (D ∪ A)
  obtain ⟨hmax_lt, hstruct, _⟩ := gallaiEdmonds_nonbipartite_comp_props hnoR c₁ hnb
  have hmax_lt_r : (R.maxMatchedOn C₁ : ℝ) < 0.502 * Fintype.card W := by nlinarith
  obtain ⟨hCbasic, hCclosed, hCdisj, hCun⟩ := R.gallaiEdmondsComps_props C₁
  have hD_card : #D = (∑ K ∈ K_comps, (#K - 1)) + #K_comps := by
    have hD_eq : #D = ∑ K ∈ K_comps, #K := by
      rw [show D = (R.gallaiEdmondsComps C₁).biUnion id from hCun.symm, card_biUnion hCdisj]; rfl
    have hadd : ∑ K ∈ K_comps, #K = ∑ K ∈ K_comps, ((#K - 1) + 1) :=
      sum_congr rfl fun K hK ↦ by have := (hCbasic K hK).1.card_pos; omega
    rw [hD_eq, hadd, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  have hC₁_split : #C₁ = #C_even + #D + #A := by
    have hsub : D ∪ A ⊆ C₁ :=
      union_subset (R.gallaiEdmondsD_subset C₁) (R.gallaiEdmondsA_subset C₁)
    have h1 : #C_even + #(D ∪ A) = #C₁ := card_sdiff_add_card_eq_card hsub
    have h2 : #(D ∪ A) = #D + #A :=
      card_union_of_disjoint (R.disjoint_gallaiEdmondsD_gallaiEdmondsA C₁)
    omega
  have hstruct' : #C₁ + #A = R.maxMatchedOn C₁ + #K_comps := hstruct
  have hGE_id : 2 * #A + #C_even + ∑ K ∈ K_comps, (#K - 1) = R.maxMatchedOn C₁ := by omega
  let V₀ := highDegSet ε K
  have hV₀_ge := card_highDegSet_ge hε hs hK
  let W' := V₀ \ A
  let otherComps : Finset (Finset W) :=
    (univ \ C₁).image fun v ↦ compFinset R (R.connectedComponentMk v) ∩ V₀
  let parts : Finset (Finset W) :=
    (insert (C_even ∩ V₀) (K_comps.image (· ∩ V₀) ∪ otherComps)).filter Finset.Nonempty
  have hparts_ne : ∀ P ∈ parts, P.Nonempty := fun P hP ↦ (mem_filter.mp hP).2
  have hparts_sub : ∀ P ∈ parts, P ⊆ W' := fun P hP ↦ by
    rcases mem_insert.mp (mem_filter.mp hP).1 with rfl | hrest
    · exact subset_sdiff.mpr ⟨inter_subset_right,
        Finset.disjoint_left.mpr fun _ hv hvA ↦ (mem_sdiff.mp (mem_inter.mp hv).1).2
          (mem_union_right _ hvA)⟩
    · rcases mem_union.mp hrest with hKm | hOm
      · obtain ⟨K, hK, rfl⟩ := mem_image.mp hKm
        exact subset_sdiff.mpr ⟨inter_subset_right,
          Finset.disjoint_left.mpr fun _ hv hvA ↦
            Finset.disjoint_left.mp (R.disjoint_gallaiEdmondsD_gallaiEdmondsA C₁)
              ((hCbasic K hK).2.1 (mem_inter.mp hv).1) hvA⟩
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp hOm
        exact subset_sdiff.mpr ⟨inter_subset_right,
          Finset.disjoint_left.mpr fun x hx hxA ↦ by
            have hvc : R.connectedComponentMk v = c₁ :=
              (compFinset_eq_of_mem (mem_inter.mp hx).1).symm.trans
                (compFinset_eq_of_mem (R.gallaiEdmondsA_subset C₁ hxA))
            exact (mem_sdiff.mp hv).2 (mem_compFinset_iff.mpr (hvc ▸ rfl))⟩
  have hparts_cov : ∀ v ∈ W', ∃ P ∈ parts, v ∈ P := fun v hv ↦ by
    have hvV := (mem_sdiff.mp hv).1
    have hvnA := (mem_sdiff.mp hv).2
    by_cases hvC₁ : v ∈ C₁
    · by_cases hvD : v ∈ D
      · have hvD' : v ∈ K_comps.biUnion id := hCun.symm ▸ hvD
        obtain ⟨K, hK, hvK⟩ := mem_biUnion.mp hvD'
        exact ⟨K ∩ V₀, mem_filter.mpr
            ⟨mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hK)),
              ⟨v, mem_inter.mpr ⟨hvK, hvV⟩⟩⟩, mem_inter.mpr ⟨hvK, hvV⟩⟩
      · have hv_ev : v ∈ C_even ∩ V₀ :=
          mem_inter.mpr ⟨mem_sdiff.mpr ⟨hvC₁, fun h ↦ (mem_union.mp h).elim hvD hvnA⟩, hvV⟩
        exact ⟨C_even ∩ V₀, mem_filter.mpr ⟨mem_insert_self _ _, ⟨v, hv_ev⟩⟩, hv_ev⟩
    · have hv_o : v ∈ compFinset R (R.connectedComponentMk v) ∩ V₀ :=
        mem_inter.mpr ⟨mem_compFinset_self v, hvV⟩
      exact ⟨_, mem_filter.mpr ⟨mem_insert_of_mem (mem_union_right _
        (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _, hvC₁⟩))), ⟨v, hv_o⟩⟩, hv_o⟩
  have hparts_disj : ∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → Disjoint P Q := by
    intro P hP Q hQ hne
    refine Finset.disjoint_left.mpr fun x hxP hxQ ↦ hne ?_
    have huniq : ∀ R₀ ∈ parts, x ∈ R₀ →
        (x ∈ C_even → R₀ = C_even ∩ V₀) ∧
        (∀ K ∈ K_comps, x ∈ K → R₀ = K ∩ V₀) ∧
        (x ∉ C₁ → R₀ = compFinset R (R.connectedComponentMk x) ∩ V₀) := by
      intro R₀ hR₀ hxR₀
      rcases mem_insert.mp (mem_filter.mp hR₀).1 with rfl | hrest
      · refine ⟨fun _ ↦ rfl, fun K hK hxK ↦ ?_, fun hxC₁ ↦ ?_⟩
        · exact absurd ((hCbasic K hK).2.1 hxK) (fun hxD ↦ (mem_sdiff.mp (mem_inter.mp hxR₀).1).2
            (mem_union_left _ hxD))
        · exact absurd (mem_sdiff.mp (mem_inter.mp hxR₀).1).1 hxC₁
      · rcases mem_union.mp hrest with hKm | hOm
        · obtain ⟨K₀, hK₀, rfl⟩ := mem_image.mp hKm
          refine ⟨fun hx_ev ↦ ?_, fun K hK hxK ↦ ?_, fun hxC₁ ↦ ?_⟩
          · exact absurd ((hCbasic K₀ hK₀).2.1 (mem_inter.mp hxR₀).1)
              (fun hxD ↦ (mem_sdiff.mp hx_ev).2 (mem_union_left _ hxD))
          · by_cases hKK₀ : K = K₀
            · rw [hKK₀]
            · exact absurd (mem_inter.mp hxR₀).1
                (Finset.disjoint_left.mp (hCdisj hK hK₀ hKK₀) hxK)
          · exact absurd (R.gallaiEdmondsD_subset C₁ ((hCbasic K₀ hK₀).2.1
              (mem_inter.mp hxR₀).1)) hxC₁
        · obtain ⟨w, hw, rfl⟩ := mem_image.mp hOm
          have hwc : R.connectedComponentMk x = R.connectedComponentMk w :=
            compFinset_eq_of_mem (mem_inter.mp hxR₀).1
          refine ⟨fun hx_ev ↦ ?_, fun K hK hxK ↦ ?_, fun _ ↦ by rw [hwc]⟩
          · exact absurd (compFinset_eq_of_mem (mem_sdiff.mp hx_ev).1) fun hxc₁ ↦
              (mem_sdiff.mp hw).2 (mem_compFinset_iff.mpr ((hwc.symm.trans hxc₁) ▸ rfl))
          · exact absurd (compFinset_eq_of_mem (R.gallaiEdmondsD_subset C₁
              ((hCbasic K hK).2.1 hxK))) fun hxc₁ ↦
              (mem_sdiff.mp hw).2 (mem_compFinset_iff.mpr ((hwc.symm.trans hxc₁) ▸ rfl))
    obtain ⟨hP1, hP2, hP3⟩ := huniq P hP hxP
    obtain ⟨hQ1, hQ2, hQ3⟩ := huniq Q hQ hxQ
    by_cases hxC₁ : x ∈ C₁
    · by_cases hxD : x ∈ D
      · have hxD' : x ∈ K_comps.biUnion id := by rwa [hCun]
        obtain ⟨K, hK, hxK⟩ := mem_biUnion.mp hxD'
        exact (hP2 K hK hxK).trans (hQ2 K hK hxK).symm
      · have hxA : x ∉ A := fun h ↦ (mem_sdiff.mp (hparts_sub P hP hxP)).2 h
        have hx_ev : x ∈ C_even := mem_sdiff.mpr ⟨hxC₁, fun h ↦ (mem_union.mp h).elim hxD hxA⟩
        exact (hP1 hx_ev).trans (hQ1 hx_ev).symm
    · exact (hP3 hxC₁).trans (hQ3 hxC₁).symm
  have hparts_closed : ∀ P ∈ parts, ∀ u ∈ P, ∀ v ∈ W', R.Adj u v → v ∈ P := by
    intro P hP u hu v hvW' hR
    have hvV := (mem_sdiff.mp hvW').1
    have hvnA := (mem_sdiff.mp hvW').2
    rcases mem_insert.mp (mem_filter.mp hP).1 with rfl | hrest
    · have hu_ev := (mem_inter.mp hu).1
      have hvC₁ := compFinset_adj_closed (mem_sdiff.mp hu_ev).1 hR
      have hvnD : v ∉ D := fun hvD ↦ (mem_sdiff.mp hu_ev).2 (mem_union_right _
        (mem_gallaiEdmondsA.mpr ⟨(mem_sdiff.mp hu_ev).1,
          fun huD ↦ (mem_sdiff.mp hu_ev).2 (mem_union_left _ huD), v, hvD, hR.symm⟩))
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hvC₁, fun h ↦ (mem_union.mp h).elim hvnD hvnA⟩, hvV⟩
    · rcases mem_union.mp hrest with hKm | hOm
      · obtain ⟨K, hK, rfl⟩ := mem_image.mp hKm
        have huD := (hCbasic K hK).2.1 (mem_inter.mp hu).1
        have hvC₁ := compFinset_adj_closed (R.gallaiEdmondsD_subset C₁ huD) hR
        have hvD : v ∈ D := by
          by_contra hvnD; exact hvnA (mem_gallaiEdmondsA.mpr ⟨hvC₁, hvnD, u, huD, hR⟩)
        exact mem_inter.mpr ⟨hCclosed K hK u (mem_inter.mp hu).1 v hvD hR, hvV⟩
      · obtain ⟨w, _, rfl⟩ := mem_image.mp hOm
        exact mem_inter.mpr ⟨compFinset_adj_closed (mem_inter.mp hu).1 hR, hvV⟩
  have hparts_noR : ∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → ∀ u ∈ P, ∀ v ∈ Q, ¬R.Adj u v :=
    fun P hP Q hQ hne u hu v hv hR ↦
      Finset.disjoint_left.mp (hparts_disj P hP Q hQ hne)
        (hparts_closed P hP u hu v (hparts_sub Q hQ hv) hR) hv
  by_cases hsmall : ∀ P ∈ parts, (#P : ℝ) ≤ 0.35 * Fintype.card W
  · have hA_ub : (2 : ℝ) * #A < 0.502 * Fintype.card W := by
      have : (2 : ℝ) * #A ≤ R.maxMatchedOn C₁ := by
        exact_mod_cast (by omega : 2 * #A ≤ R.maxMatchedOn C₁)
      linarith
    have hW'_ge : (0.745 : ℝ) * Fintype.card W ≤ #W' := by
      have hcard_le : #V₀ ≤ #W' + #A := by
        have h1 : V₀ ⊆ W' ∪ A := fun v hv ↦ by by_cases hvA : v ∈ A <;> simp [W', hv, hvA]
        exact (card_le_card h1).trans (card_union_le _ _)
      have hcard_r : (#V₀ : ℝ) ≤ #W' + #A := by exact_mod_cast hcard_le
      nlinarith
    have hW'_ne : W'.Nonempty := card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (by nlinarith))
    have hW''_exists : ∃ W'' ⊆ W', Even #W'' ∧ (#W' : ℝ) - 1 ≤ #W'' := by
      by_cases hev : Even #W'
      · exact ⟨W', Subset.rfl, hev, by linarith⟩
      · obtain ⟨w₀, hw₀⟩ := hW'_ne
        have hpos : 1 ≤ #W' := card_pos.mpr ⟨w₀, hw₀⟩
        have hcard : #(W'.erase w₀) = #W' - 1 := card_erase_of_mem hw₀
        refine ⟨W'.erase w₀, erase_subset _ _, ?_, by rw [hcard, Nat.cast_sub hpos, Nat.cast_one]⟩
        rw [hcard]
        rcases Nat.even_or_odd #W' with h | ⟨k, hk⟩; exacts [(hev h).elim, ⟨k, by omega⟩]
    obtain ⟨W'', hW''_sub, hW''_even, hW''_lb⟩ := hW''_exists
    have hW''_ge : (0.744 : ℝ) * Fintype.card W ≤ #W'' := by linarith
    have hW''_3 : 3 ≤ #W'' := by
      have : (1000 : ℝ) ≤ Fintype.card W := by exact_mod_cast hs1000
      exact_mod_cast (by linarith : (3 : ℝ) ≤ #W'')
    let H := B.induce (W'' : Set W)
    have hcard_H : Fintype.card (W'' : Set W) = #W'' := Fintype.card_coe W''
    have hstrict_dirac : ∀ v : (W'' : Set W), Fintype.card (W'' : Set W) < 2 * H.degree v := by
      rintro ⟨v, hv⟩
      obtain ⟨P, hP, hvP⟩ := hparts_cov v (hW''_sub hv)
      have hvV : v ∈ V₀ := (mem_sdiff.mp (hW''_sub hv)).1
      have hdeg_eq : H.degree ⟨v, hv⟩ = #(W''.filter fun w ↦ B.Adj v w) := by
        rw [← card_neighborFinset_eq_degree]
        refine card_bij (fun w _ ↦ w.1)
          (fun w hw ↦ mem_filter.mpr ⟨w.2, (mem_neighborFinset H ⟨v, hv⟩ w).mp hw⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun w hw ↦ ⟨⟨w, (mem_filter.mp hw).1⟩,
            (mem_neighborFinset H ⟨v, hv⟩ _).mpr (mem_filter.mp hw).2, rfl⟩)
      have hsub_W'' : (W'' \ P) ∩ K.neighborFinset v ⊆ W''.filter fun w ↦ B.Adj v w := by
        intro w hw
        rw [mem_inter, mem_sdiff, mem_neighborFinset] at hw
        obtain ⟨Q, hQ, hwQ⟩ := hparts_cov w (hW''_sub hw.1.1)
        have hPQ : P ≠ Q := fun heq ↦ hw.1.2 (heq ▸ hwQ)
        exact mem_filter.mpr ⟨hw.1.1,
          adj_right_of_partition hpart hw.2 (hparts_noR P hP Q hQ hPQ v hvP w hwQ)⟩
      have hcov_W'' : W'' ⊆ ((W'' \ P) ∩ K.neighborFinset v) ∪ P ∪
          (univ \ K.neighborFinset v) := fun w hw ↦ by
        by_cases hwK : w ∈ K.neighborFinset v
        · by_cases hwP : w ∈ P
          · exact mem_union_left _ (mem_union_right _ hwP)
          · exact mem_union_left _
              (mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hw, hwP⟩, hwK⟩))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hwK⟩)
      have hle_deg : #W'' ≤ H.degree ⟨v, hv⟩ + #P + #(univ \ K.neighborFinset v) := by
        rw [hdeg_eq]
        have h1 := card_le_card hsub_W''
        have h2 := (card_le_card hcov_W'').trans ((card_union_le _ _).trans
          (Nat.add_le_add_right (card_union_le _ _) _))
        omega
      have hle_deg_r : (#W'' : ℝ) ≤ H.degree ⟨v, hv⟩ + #P + #(univ \ K.neighborFinset v) := by
        exact_mod_cast hle_deg
      have hP_ub := hsmall P hP
      have hbad := card_compl_neighborFinset_le hvV
      have hdeg_lb : (#W'' : ℝ) - 0.35 * Fintype.card W - 2 * √ε * Fintype.card W ≤
          H.degree ⟨v, hv⟩ := by linarith
      rw [hcard_H]
      exact_mod_cast (by nlinarith : (#W'' : ℝ) < 2 * H.degree ⟨v, hv⟩)
    have hHam : H.IsHamiltonian := isHamiltonian_of_dirac (by omega) fun v ↦ (hstrict_dirac v).le
    obtain ⟨w₁, hw₁⟩ := card_pos.mp (by omega : 0 < #W'')
    have hTri : ¬H.CliqueFree 3 := not_cliqueFree_three_of_strict_dirac ⟨⟨w₁, hw₁⟩⟩ hstrict_dirac
    have ht : (1 / 2 + 13 * ε) * Fintype.card W ≤ #W'' := by
      have := thirteen_mul_le_sqrt hε hε_ub; nlinarith
    exact hnoB (hasNonBipartiteMatching_of_induced_hamiltonian hW''_even hHam hTri ht)
  · push Not at hsmall
    obtain ⟨P₁, hP₁, hP₁_gt⟩ := hsmall
    have hK_pos : ∀ K ∈ K_comps, 1 ≤ #K := fun K hK ↦ (hCbasic K hK).1.card_pos
    have hP₁_cases := ge_part_classify hc₁_gt (hparts_ne P₁ hP₁) hP₁_gt (mem_filter.mp hP₁).1
    obtain ⟨hA_ub, hP₁_ub⟩ :=
      ge_one_part_bound hK_pos hGE_id hmax_lt_r hP₁_gt h1_le_001s hP₁_cases
    have hW'_ge : (0.919 : ℝ) * Fintype.card W ≤ #W' := by
      have hcard_le : #V₀ ≤ #W' + #A := by
        have h1 : V₀ ⊆ W' ∪ A := fun v hv ↦ by by_cases hvA : v ∈ A <;> simp [W', hv, hvA]
        exact (card_le_card h1).trans (card_union_le _ _)
      have hcard_r : (#V₀ : ℝ) ≤ #W' + #A := by exact_mod_cast hcard_le
      nlinarith
    let Y := W' \ P₁
    have hP₁_W' : P₁ ⊆ W' := hparts_sub P₁ hP₁
    have hY_ge : (0.416 : ℝ) * Fintype.card W ≤ #Y := by
      have hsum_r : (#P₁ : ℝ) + #Y = #W' := by
        exact_mod_cast (by rw [add_comm, card_sdiff_add_card_eq_card hP₁_W'] : #P₁ + #Y = #W')
      linarith
    have hP₁_noR_Y : ∀ u ∈ P₁, ∀ v ∈ Y, ¬R.Adj u v := fun u hu v hv ↦ by
      obtain ⟨P₂, hP₂, hvP₂⟩ := hparts_cov v (sdiff_subset hv)
      have hne : P₁ ≠ P₂ := fun heq ↦ (mem_sdiff.mp hv).2 (heq ▸ hvP₂)
      exact hparts_noR P₁ hP₁ P₂ hP₂ hne u hu v hvP₂
    obtain ⟨_, hY_ind_B, _, _⟩ := matching_of_hall_bipartite hε hε_ub hs hK hpart hnoR hnoB
      (hP₁_W'.trans sdiff_subset) (sdiff_subset.trans sdiff_subset)
      disjoint_sdiff_self_right (by linarith) (by linarith) hP₁_noR_Y
    obtain ⟨y, hy⟩ := card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (by nlinarith : (0 : ℝ) < #Y))
    obtain ⟨P₂, hP₂, hyP₂⟩ := hparts_cov y (sdiff_subset hy)
    have hP₁₂_ne : P₁ ≠ P₂ := fun heq ↦ (mem_sdiff.mp hy).2 (heq ▸ hyP₂)
    have hKy_sub_P₂ : K.neighborFinset y ∩ Y ⊆ P₂ := fun z hz ↦ by
      rw [mem_inter, mem_neighborFinset] at hz
      obtain ⟨Q, hQ, hzQ⟩ := hparts_cov z (sdiff_subset hz.2)
      have hRyz : R.Adj y z := adj_left_of_partition hpart hz.1 (hY_ind_B y hy z hz.2)
      have hPQ : P₂ = Q := by
        by_contra hne; exact hparts_noR P₂ hP₂ Q hQ hne y hyP₂ z hzQ hRyz
      exact hPQ ▸ hzQ
    have hP₂_ge : (0.409 : ℝ) * Fintype.card W ≤ #P₂ := by
      have hyV : y ∈ V₀ := (mem_sdiff.mp (sdiff_subset hy)).1
      have h1 := card_neighborFinset_inter_ge hyV Y
      have h2 : (#(K.neighborFinset y ∩ Y) : ℝ) ≤ #P₂ := Nat.cast_le.mpr (card_le_card hKy_sub_P₂)
      nlinarith
    have hP₂_cases := ge_part_classify hc₁_gt (hparts_ne P₂ hP₂) (by nlinarith)
      (mem_filter.mp hP₂).1
    have hcontra := ge_two_parts_bound hK_pos (by omega : #C_even + ∑ K ∈ K_comps, (#K - 1) ≤
      R.maxMatchedOn C₁) hP₁₂_ne hP₁_cases hP₂_cases
    linarith

/-- **Lemma 4.7** (, `main.tex` lines 560–585): for every `0 < ε ≤ 10⁻¹ ^ 5` there
exists `s₀ : ℕ` such that for any `ε`-almost-complete graph `K` on `s ≥ s₀` vertices whose edges
are covered by `R` and `B`, if neither `R` nor `B` has property
`M_{(1 / 2 + 13 * ε) * s}`, then either `R` or `B` contains an induced bipartite subgraph on
disjoint sets `(W₁, W₂)` with `#W₁, #W₂ ≥ (1 / 2 - 4 * √ε) * s`. -/
theorem lemma_reducedColoring_bipartite_of_no_matching {ε : ℝ} (hε : 0 < ε)
    (hε_ub : ε ≤ 10⁻¹ ^ 5) :
    ∃ s₀ : ℕ, ∀ {W : Type*} [Fintype W] [DecidableEq W]
      {K R B : SimpleGraph W} [DecidableRel K.Adj],
      s₀ ≤ Fintype.card W → IsAlmostComplete ε K →
      (∀ u v, K.Adj u v → R.Adj u v ∨ B.Adj u v) →
      ¬HasNonBipartiteMatching ((1 / 2 + 13 * ε) * Fintype.card W) R →
      ¬HasNonBipartiteMatching ((1 / 2 + 13 * ε) * Fintype.card W) B →
      ∃ W₁ W₂ : Finset W, Disjoint W₁ W₂ ∧
        (1 / 2 - 4 * √ε) * Fintype.card W ≤ #W₁ ∧
        (1 / 2 - 4 * √ε) * Fintype.card W ≤ #W₂ ∧
        (((∀ u ∈ W₁, ∀ v ∈ W₁, ¬R.Adj u v) ∧ (∀ u ∈ W₂, ∀ v ∈ W₂, ¬R.Adj u v)) ∨
         ((∀ u ∈ W₁, ∀ v ∈ W₁, ¬B.Adj u v) ∧ (∀ u ∈ W₂, ∀ v ∈ W₂, ¬B.Adj u v))) := by
  refine ⟨max ⌈1 / √ε⌉₊ 1000, ?_⟩
  intro W _ _ K R B _ hs₀ hK hpart hnoR hnoB
  have hs_ceil : ⌈1 / √ε⌉₊ ≤ Fintype.card W := (le_max_left _ _).trans hs₀
  have hs : 1 / √ε ≤ Fintype.card W := (Nat.le_ceil _).trans (Nat.cast_le.mpr hs_ceil)
  have hs1000 : 1000 ≤ Fintype.card W := (le_max_right _ _).trans hs₀
  by_cases hsmall : ∀ c : R.ConnectedComponent, (#(compFinset R c) : ℝ) ≤ 0.73 * Fintype.card W
  · exact reducedColoring_case_small_comps hε hε_ub hs hK hpart hnoR hnoB hsmall
  · push Not at hsmall
    obtain ⟨c₁, hc₁_gt⟩ := hsmall
    by_cases hbip : (R.induce c₁.supp).IsBipartite
    · exact reducedColoring_case_large_bipartite hε hε_ub hs hK hpart hnoB c₁ hc₁_gt hbip
    · exact (reducedColoring_case_large_nonbipartite hε hε_ub hs hs1000 hK hpart hnoR hnoB
        c₁ hc₁_gt hbip).elim

end LemmaL2

end Papers.arxiv_2208_08350
