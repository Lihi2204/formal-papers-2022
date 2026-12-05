module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, "Odd Colorings of
   Sparse Graphs", arXiv:2201.01455, https://arxiv.org/abs/2201.01455. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01455.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarGirth

import Papers.arxiv_2201_01455.IntroResults
import Papers.arxiv_2201_01455.SubdivisionBounds
import Mathlib.Tactic.Linarith

/-!
# Odd 6-Colorings of Graphs with Maximum Average Degree at Most 3

Formalization of Section 3 (`\label{6coloring-sec}`) of `draft.tex`
on canonical `SimpleGraph` carriers under standard Lean axioms:

1. **Minimal-counterexample reducible structure (`HasSixColorMinimalStructure`)**: elimination of
   `0`-vertices, `1`-vertices, adjacent `2`-vertices, `3`-vertices with a `2`-neighbor,
   `4`-vertices with at least three `2`-neighbors, and `5`-vertices with five `2`-neighbors in
   any minimal non-odd-`6`-colorable graph.
2. **Theorem 2(a) (`\label{6color-thm}`)**: discharging proof that `G.maxAverageDegree < 3`
   implies `G.oddChromaticNumber ≤ 6`, planar girth-`6` corollaries (for both extended girth and
   `ℕ`-valued girth under `IsTopologicallyPlanar` and `IsStraightLinePlanar`), sharpness
   witnesses $K_6^*$ (`maxAverageDegree = 20 / 7 < 3`, `oddChromaticNumber = 6`) and $K_7^*$
   (`maxAverageDegree = 3`, `oddChromaticNumber = 7`), and $\chi_o(\mathcal{G}_3) = 6$.
3. **Corollary (`\label{6color-cor}`)**: if `G.maxAverageDegree ≤ 3` and `G` contains no
   `1`-subdivision $K_7^*$, then `G.oddChromaticNumber ≤ 6`, proved by tightness of the
   discharging inequality, uniform elimination of adjacent `{3, 4, 5}`-vertices, and the
   Brooks-contraction extension lemma on `(2, 6)`-bipartite graphs.

## Main declarations

- `Papers.«arxiv-2201.01455».HasSixColorMinimalStructure`,
  `Papers.«arxiv-2201.01455».hasSixColorMinimalStructure_def`,
  `Papers.«arxiv-2201.01455».hasSixColorMinimalStructure_iff`
- `Papers.«arxiv-2201.01455».oddChromaticNumber_le_six_of_maxAverageDegree_lt_three`
- `Papers.«arxiv-2201.01455».IsTopologicallyPlanar.oddChromaticNumber_le_six_of_six_le_egirth`,
  `Papers.«arxiv-2201.01455».IsTopologicallyPlanar.oddChromaticNumber_le_six_of_six_le_girth`,
  `Papers.«arxiv-2201.01455».IsStraightLinePlanar.oddChromaticNumber_le_six_of_six_le_egirth`,
  `Papers.«arxiv-2201.01455».IsStraightLinePlanar.oddChromaticNumber_le_six_of_six_le_girth`
- `Papers.«arxiv-2201.01455».hasMaxOddChromaticNumberOfMadLt_three_six`,
  `Papers.«arxiv-2201.01455».sixColoring_sharpness_subdividedCompleteGraph_six`,
  `Papers.«arxiv-2201.01455».sixColoring_sharpness_subdividedCompleteGraph_seven`
- `Papers.«arxiv-2201.01455».oddChromaticNumber_le_six_of_maxAverageDegree_le_three_of_free`

## Source correspondence

Formalizes `draft.tex` (`arXiv:2201.01455v1`) lines 64, 135-141,
and Section 3 (lines 443-531: `\label{6color-thm}` and `\label{6color-cor}`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2201_01455

/-! ### 1. Reducible Configurations for Minimal Non-Odd-6-Colorable Graphs -/

section MinimalStructure

/-- Structural conditions satisfied by any minimal non-odd-`6`-colorable graph `G`: minimum
degree at least `2`, no adjacent `2`-vertices, no `3`-vertex with a `2`-neighbor, no `4`-vertex
with at least three `2`-neighbors, and no `5`-vertex with five `2`-neighbors. -/
def HasSixColorMinimalStructure {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  (∀ v : V, 2 ≤ G.degree v) ∧
    (∀ u v : V, G.Adj u v → ¬ (G.degree u = 2 ∧ G.degree v = 2)) ∧
    (∀ v : V, G.degree v = 3 → G.twoNeighborCount v = 0) ∧
    (∀ v : V, G.degree v = 4 → G.twoNeighborCount v ≤ 2) ∧
    (∀ v : V, G.degree v = 5 → G.twoNeighborCount v ≤ 4)

lemma hasSixColorMinimalStructure_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    HasSixColorMinimalStructure G =
      ((∀ v : V, 2 ≤ G.degree v) ∧
        (∀ u v : V, G.Adj u v → ¬ (G.degree u = 2 ∧ G.degree v = 2)) ∧
        (∀ v : V, G.degree v = 3 → G.twoNeighborCount v = 0) ∧
        (∀ v : V, G.degree v = 4 → G.twoNeighborCount v ≤ 2) ∧
        (∀ v : V, G.degree v = 5 → G.twoNeighborCount v ≤ 4)) := by
  unfold HasSixColorMinimalStructure; rfl

@[simp]
theorem hasSixColorMinimalStructure_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    HasSixColorMinimalStructure G ↔
      ((∀ v : V, 2 ≤ G.degree v) ∧
        (∀ u v : V, G.Adj u v → ¬ (G.degree u = 2 ∧ G.degree v = 2)) ∧
        (∀ v : V, G.degree v = 3 → G.twoNeighborCount v = 0) ∧
        (∀ v : V, G.degree v = 4 → G.twoNeighborCount v ≤ 2) ∧
        (∀ v : V, G.degree v = 5 → G.twoNeighborCount v ≤ 4)) := by
  rw [hasSixColorMinimalStructure_def]

private lemma oddColorable_of_induce_compl_star_deg_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {S₂ : Finset V}
    (hS₂_sub : S₂ ⊆ G.twoNeighborFinset v) (hS₂_ne : S₂.Nonempty)
    (hno2 : ∀ a b : V, G.Adj a b → ¬ (G.degree a = 2 ∧ G.degree b = 2))
    (hlt : 2 * (G.degree v - S₂.card) + S₂.card < 6)
    (hsub : (G.induce (((insert v S₂ : Finset V) : Set V)ᶜ)).OddColorable 6) :
    G.OddColorable 6 := by
  obtain ⟨φ, hφ⟩ := SimpleGraph.oddColorable_iff.mp hsub
  have hv_not_S₂ : v ∉ S₂ := fun hv ↦ by
    have hmem := (SimpleGraph.mem_twoNeighborFinset_iff.mp (hS₂_sub hv)).1
    exact G.loopless.irrefl v hmem
  let D : Finset V := insert v S₂
  let A₀ : Finset V := Dᶜ
  have hA₀_coe : (A₀ : Set V) = ((D : Finset V) : Set V)ᶜ := by
    ext z; simp [A₀]
  have hA₀_iff : ∀ z : V, z ∈ A₀ ↔ z ≠ v ∧ z ∉ S₂ := fun z ↦ by
    simp [A₀, D]
  have hφ' : (G.induce (A₀ : Set V)).IsOddColoring (fun y ↦ φ ⟨y.1, hA₀_coe ▸ y.2⟩) := by
    let e : (G.induce (A₀ : Set V)) ≃g (G.induce ((D : Finset V) : Set V)ᶜ) :=
      { toFun := fun y ↦ ⟨y.1, hA₀_coe ▸ y.2⟩
        invFun := fun y ↦ ⟨y.1, hA₀_coe.symm ▸ y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact (e.isOddColoring_iff φ).mpr hφ
  let c₀ : V → Fin 6 := fun x ↦
    if hx : x ∈ A₀ then φ ⟨x, hA₀_coe ▸ hx⟩ else 0
  have hc₀_A₀ : ∀ x (hx : x ∈ A₀), c₀ x = φ ⟨x, hA₀_coe ▸ hx⟩ := fun x hx ↦ by
    simp only [c₀, hx, ↓reduceDIte]
  have hw_spec : ∀ w ∈ S₂, G.Adj w v ∧ G.degree w = 2 := fun w hw ↦ by
    have hmem := SimpleGraph.mem_twoNeighborFinset_iff.mp (hS₂_sub hw)
    exact ⟨hmem.1.symm, hmem.2⟩
  let otherNbr : ∀ (w : V), w ∈ S₂ → V := fun w hw ↦
    G.otherNeighbor (hw_spec w hw).2 (hw_spec w hw).1
  have hother_adj : ∀ w (hw : w ∈ S₂), G.Adj w (otherNbr w hw) := fun w hw ↦
    G.otherNeighbor_adj (hw_spec w hw).2 (hw_spec w hw).1
  have hother_ne_v : ∀ w (hw : w ∈ S₂), otherNbr w hw ≠ v := fun w hw ↦
    G.otherNeighbor_ne (hw_spec w hw).2 (hw_spec w hw).1
  have hother_not_S₂ : ∀ w (hw : w ∈ S₂), otherNbr w hw ∉ S₂ := fun w hw hmem ↦
    hno2 w (otherNbr w hw) (hother_adj w hw) ⟨(hw_spec w hw).2, (hw_spec _ hmem).2⟩
  have hother_A₀ : ∀ w (hw : w ∈ S₂), otherNbr w hw ∈ A₀ := fun w hw ↦
    (hA₀_iff _).mpr ⟨hother_ne_v w hw, hother_not_S₂ w hw⟩
  let N_other : Finset V := G.neighborFinset v \ S₂
  have hN_other_card : N_other.card = G.degree v - S₂.card := by
    have hsub_nbr : S₂ ⊆ G.neighborFinset v := fun w hw ↦
      (G.mem_neighborFinset v w).mpr (hw_spec w hw).1.symm
    rw [Finset.card_sdiff_of_subset hsub_nbr, G.card_neighborFinset_eq_degree]
  let forb1 : Finset (Fin 6) := N_other.image c₀
  let forb2 : Finset (Fin 6) :=
    N_other.image (fun y ↦ SimpleGraph.oddColorWitness (G.neighborFinset y ∩ A₀) c₀ 0)
  let forb3 : Finset (Fin 6) := S₂.attach.image (fun w ↦ c₀ (otherNbr w.1 w.2))
  let forb : Finset (Fin 6) := forb1 ∪ forb2 ∪ forb3
  have hforb_le : forb.card ≤ 2 * (G.degree v - S₂.card) + S₂.card := by
    have h1 : forb1.card ≤ N_other.card := Finset.card_image_le
    have h2 : forb2.card ≤ N_other.card := Finset.card_image_le
    have h3 : forb3.card ≤ S₂.card := Finset.card_image_le.trans (by simp)
    have h12 : (forb1 ∪ forb2).card ≤ forb1.card + forb2.card := Finset.card_union_le forb1 forb2
    have hU : forb.card ≤ (forb1 ∪ forb2).card + forb3.card :=
      Finset.card_union_le (forb1 ∪ forb2) forb3
    rw [hN_other_card] at h1 h2
    omega
  obtain ⟨α, hα_not⟩ := exists_color_notMem_finset forb (lt_of_le_of_lt hforb_le hlt)
  simp only [forb, forb1, forb2, forb3, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
    true_and, Subtype.exists, not_or, not_exists] at hα_not
  rcases hα_not with ⟨⟨hα_nbr, hα_wit⟩, hα_other⟩
  let c₁ := Function.update c₀ v α
  let A := insert v A₀
  have hv_not_A₀ : v ∉ A₀ := fun h ↦ ((hA₀_iff v).mp h).1 rfl
  have hc₁_A₀ : ∀ y ∈ A₀, c₁ y = c₀ y := fun y hy ↦
    Function.update_of_ne (fun h : y = v ↦ hv_not_A₀ (h ▸ hy)) α c₀
  have hmem_A_iff : ∀ z : V, z ∈ A ↔ z ∉ S₂ := fun z ↦ by
    simp only [A, Finset.mem_insert, hA₀_iff]
    exact ⟨fun h ↦ h.elim (fun hzv ↦ hzv ▸ hv_not_S₂) (fun h' ↦ h'.2),
      fun hz ↦ by_cases (fun hzv : z = v ↦ Or.inl hzv) (fun hzv ↦ Or.inr ⟨hzv, hz⟩)⟩
  refine oddColorable_of_extend_degTwo_list (by decide : 5 ≤ 6) S₂.toList A c₁
    S₂.nodup_toList ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_toList] at hw
    exact (hmem_A_iff w).not.mpr (not_not.mpr hw)
  · intro z
    by_cases hz : z ∈ S₂
    · exact Or.inr (Finset.mem_toList.mpr hz)
    · exact Or.inl ((hmem_A_iff z).mpr hz)
  · intro w hw
    exact (hw_spec w (Finset.mem_toList.mp hw)).2
  · intro w hw u hwu
    have hwS₂ := Finset.mem_toList.mp hw
    refine (hmem_A_iff u).mpr fun huS₂ ↦ ?_
    exact hno2 w u hwu ⟨(hw_spec w hwS₂).2, (hw_spec u huS₂).2⟩
  · intro x hx y hy hxy
    have hprop_A₀ : ∀ a ∈ A₀, ∀ b ∈ A₀, G.Adj a b → c₀ a ≠ c₀ b := fun a ha b hb hab ↦ by
      rw [hc₀_A₀ a ha, hc₀_A₀ b hb]
      exact hφ'.isProperColoring (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hab
    rcases Finset.mem_insert.mp hx with rfl | hxA₀ <;>
      rcases Finset.mem_insert.mp hy with rfl | hyA₀
    · exact absurd rfl hxy.ne
    · have hy_N : y ∈ N_other :=
        Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, ((hA₀_iff y).mp hyA₀).2⟩
      rw [show c₁ x = α from Function.update_self _ _ _, hc₁_A₀ y hyA₀]
      exact fun heq ↦ hα_nbr y ⟨hy_N, heq.symm⟩
    · have hx_N : x ∈ N_other :=
        Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y x).mpr hxy.symm, ((hA₀_iff x).mp hxA₀).2⟩
      rw [hc₁_A₀ x hxA₀, show c₁ y = α from Function.update_self _ _ _]
      exact fun heq ↦ hα_nbr x ⟨hx_N, heq⟩
    · rw [hc₁_A₀ x hxA₀, hc₁_A₀ y hyA₀]
      exact hprop_A₀ x hxA₀ y hyA₀ hxy
  · intro w hw a b hwa hwb hab
    have hwS₂ := Finset.mem_toList.mp hw
    have hN : G.neighborFinset w = {v, otherNbr w hwS₂} :=
      G.neighborFinset_eq_pair_otherNeighbor (hw_spec w hwS₂).2 (hw_spec w hwS₂).1
    have ha_mem : a ∈ ({v, otherNbr w hwS₂} : Finset V) :=
      hN ▸ (G.mem_neighborFinset w a).mpr hwa
    have hb_mem : b ∈ ({v, otherNbr w hwS₂} : Finset V) :=
      hN ▸ (G.mem_neighborFinset w b).mpr hwb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
    have hne_vo : c₁ v ≠ c₁ (otherNbr w hwS₂) := by
      rw [show c₁ v = α from Function.update_self _ _ _,
        hc₁_A₀ _ (hother_A₀ w hwS₂)]
      exact fun heq ↦ hα_other w hwS₂ heq.symm
    rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
    · exact absurd rfl hab
    · exact hne_vo
    · exact hne_vo.symm
    · exact absurd rfl hab
  · intro x hx hno
    rcases Finset.mem_insert.mp hx with rfl | hxA₀
    · exfalso
      obtain ⟨w, hw⟩ := hS₂_ne
      exact hno w (Finset.mem_toList.mpr hw) (hw_spec w hw).1.symm
    · refine Or.inr ?_
      have hadmA₀ : AdmitsOddColorOn G A₀ c₀ x :=
        admitsOddColorOn_of_induce hφ' hc₀_A₀ hxA₀
      by_cases hxv : G.Adj x v
      · have hx_N : x ∈ N_other :=
          Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v x).mpr hxv.symm, ((hA₀_iff x).mp hxA₀).2⟩
        have hne_wit : α ≠ SimpleGraph.oddColorWitness (G.neighborFinset x ∩ A₀) c₀ 0 :=
          fun heq ↦ hα_wit x ⟨hx_N, heq.symm⟩
        exact admitsOddColorOn_insert_of_adj_ne_witness hv_not_A₀ hxv hne_wit
      · exact admitsOddColorOn_insert_of_not_adj hv_not_A₀ α hxv hadmA₀

private lemma hasSixColorMinimalStructure_of_minimal {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hnot : ¬ G.OddColorable 6)
    (hmin : ∀ (S : Set V) [Fintype S],
      Fintype.card S < Fintype.card V → (G.induce S).OddColorable 6) :
    HasSixColorMinimalStructure G := by
  classical
  have hge2 : ∀ v : V, 2 ≤ G.degree v := by
    intro v
    by_contra! hlt
    have hlt_card : Fintype.card ↥(({v} : Set V)ᶜ) < Fintype.card V :=
      card_compl_singleton_lt v
    have hsub := hmin ({v}ᶜ : Set V) hlt_card
    interval_cases hd : G.degree v
    · exact hnot (oddColorable_of_induce_compl_singleton_deg_zero (by decide) hd hsub)
    · exact hnot (oddColorable_of_induce_compl_singleton_deg_one (by decide) hd hsub)
  have hno2 : ∀ u v : V, G.Adj u v → ¬ (G.degree u = 2 ∧ G.degree v = 2) := by
    rintro u v huv ⟨hdu, hdv⟩
    have hlt_card : Fintype.card ↥((({u, v} : Finset V) : Set V)ᶜ) < Fintype.card V :=
      card_induce_compl_lt (Finset.insert_nonempty u {v})
    have hsub := hmin ((({u, v} : Finset V) : Set V)ᶜ) hlt_card
    exact hnot (oddColorable_of_induce_compl_pair_adj_deg_two (by decide) huv hdu hdv hsub)
  refine (hasSixColorMinimalStructure_iff).mpr ⟨hge2, hno2, ?_, ?_, ?_⟩
  · intro v hdv
    by_contra hne0
    have hpos : 0 < (G.twoNeighborFinset v).card := by
      rw [← G.twoNeighborCount_def]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hsub_star := hmin (((insert v {w} : Finset V) : Set V)ᶜ)
      (card_induce_compl_lt (Finset.insert_nonempty v {w}))
    exact hnot (oddColorable_of_induce_compl_star_deg_two
      (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w) hno2
      (by rw [hdv, Finset.card_singleton]; decide) hsub_star)
  · intro v hdv
    by_contra! hge3
    rw [G.twoNeighborCount_def] at hge3
    obtain ⟨S₂, hS₂_sub, hS₂_card⟩ := Finset.exists_subset_card_eq hge3
    have hS₂_ne : S₂.Nonempty := Finset.card_pos.mp (by omega)
    have hsub_star := hmin (((insert v S₂ : Finset V) : Set V)ᶜ)
      (card_induce_compl_lt (Finset.insert_nonempty v S₂))
    exact hnot (oddColorable_of_induce_compl_star_deg_two hS₂_sub hS₂_ne hno2
      (by rw [hdv, hS₂_card]; decide) hsub_star)
  · intro v hdv
    by_contra! hge5
    have hle5 : G.twoNeighborCount v ≤ 5 := hdv ▸ G.twoNeighborCount_le_degree v
    have hcard : (G.twoNeighborFinset v).card = 5 := by
      rw [← G.twoNeighborCount_def]
      omega
    have hne : (G.twoNeighborFinset v).Nonempty := Finset.card_pos.mp (by omega)
    have hsub_star := hmin (((insert v (G.twoNeighborFinset v) : Finset V) : Set V)ᶜ)
      (card_induce_compl_lt (Finset.insert_nonempty v _))
    exact hnot (oddColorable_of_induce_compl_star_deg_two Finset.Subset.rfl hne hno2
      (by rw [hdv, hcard]; decide) hsub_star)

end MinimalStructure

/-! ### 2. Discharging, Theorem 2(a), Planar Girth 6, and Sharpness -/

section Theorem2a

private noncomputable def finalCharge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : ℝ :=
  (G.degree v : ℝ) +
    if G.degree v = 2 then (1 : ℝ) else -(1 / 2 : ℝ) * (G.twoNeighborCount v : ℝ)

private lemma sum_twoNeighborCount_eq_sum_deg_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ v : V, G.twoNeighborCount v) = ∑ u : V, if G.degree u = 2 then 2 else 0 := by
  have h1 : (∑ v : V, G.twoNeighborCount v) =
      ∑ v : V, ∑ u : V, if G.Adj v u ∧ G.degree u = 2 then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [G.twoNeighborCount_def, G.twoNeighborFinset_def, Finset.card_filter]
    rw [← Finset.sum_filter (s := Finset.univ) (p := fun u ↦ G.Adj v u ∧ G.degree u = 2)
      (f := fun _ ↦ 1)]
    have hfilt : (Finset.univ.filter fun u : V ↦ G.Adj v u ∧ G.degree u = 2) =
        (G.neighborFinset v).filter (fun u ↦ G.degree u = 2) := by
      ext u
      simp [G.mem_neighborFinset]
    rw [hfilt, Finset.sum_filter]
  have h2 : (∑ v : V, ∑ u : V, if G.Adj v u ∧ G.degree u = 2 then 1 else 0) =
      ∑ u : V, ∑ v : V, if G.Adj u v ∧ G.degree u = 2 then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [G.adj_comm]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : G.degree u = 2
  · simp only [hu, and_true, ↓reduceIte]
    have hcard : (∑ v : V, if G.Adj u v then (1 : ℕ) else 0) = (G.neighborFinset u).card := by
      rw [← Finset.sum_filter (s := Finset.univ) (p := G.Adj u) (f := fun _ ↦ 1)]
      have hfilt : (Finset.univ.filter (G.Adj u)) = G.neighborFinset u := by
        ext v; simp [G.mem_neighborFinset]
      rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hcard, G.card_neighborFinset_eq_degree, hu]
  · simp [hu]

private lemma sum_finalCharge_eq_sum_degrees {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hno2 : ∀ u v : V, G.Adj u v → ¬ (G.degree u = 2 ∧ G.degree v = 2)) :
    (∑ v : V, finalCharge G v) = ∑ v : V, (G.degree v : ℝ) := by
  have h2zero : ∀ v : V, G.degree v = 2 → G.twoNeighborCount v = 0 := by
    intro v hv
    rw [G.twoNeighborCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [SimpleGraph.mem_twoNeighborFinset_iff] at hu
    exact hno2 v u hu.1 ⟨hv, hu.2⟩
  have hterm : ∀ v : V, finalCharge G v =
      (G.degree v : ℝ) +
        ((if G.degree v = 2 then (1 : ℝ) else 0) -
          (1 / 2 : ℝ) * (G.twoNeighborCount v : ℝ)) := by
    intro v
    dsimp only [finalCharge]
    by_cases hv : G.degree v = 2
    · simp [hv, h2zero v hv]
    · simp [hv]
  rw [Finset.sum_congr rfl (fun v _ ↦ hterm v), Finset.sum_add_distrib]
  have hcancel : (∑ v : V, ((if G.degree v = 2 then (1 : ℝ) else 0) -
      (1 / 2 : ℝ) * (G.twoNeighborCount v : ℝ))) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum_cast : (∑ v : V, (G.twoNeighborCount v : ℝ)) =
        ∑ v : V, (if G.degree v = 2 then (2 : ℝ) else 0) := by
      have hnat : ((∑ v : V, G.twoNeighborCount v : ℕ) : ℝ) =
          ((∑ v : V, if G.degree v = 2 then 2 else 0 : ℕ) : ℝ) :=
        congrArg Nat.cast (sum_twoNeighborCount_eq_sum_deg_two G)
      push_cast at hnat
      exact hnat
    rw [hsum_cast]
    have hhalf : (1 / 2 : ℝ) * ∑ v : V, (if G.degree v = 2 then (2 : ℝ) else 0) =
        ∑ v : V, (if G.degree v = 2 then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> norm_num
    linarith
  linarith

private lemma three_le_finalCharge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hmin : HasSixColorMinimalStructure G) (v : V) :
    3 ≤ finalCharge G v := by
  rcases (hasSixColorMinimalStructure_iff.mp hmin) with ⟨hge2, _, hd3, hd4, hd5⟩
  dsimp only [finalCharge]
  have hdv2 := hge2 v
  by_cases h2 : G.degree v = 2
  · simp [h2]; norm_num
  · simp only [h2, ↓reduceIte]
    by_cases h3 : G.degree v = 3
    · have hc := hd3 v h3
      rw [h3, hc]
      norm_num
    · by_cases h4 : G.degree v = 4
      · have hc : (G.twoNeighborCount v : ℝ) ≤ 2 := by exact_mod_cast hd4 v h4
        rw [h4]
        norm_num
        linarith
      · by_cases h5 : G.degree v = 5
        · have hc : (G.twoNeighborCount v : ℝ) ≤ 4 := by exact_mod_cast hd5 v h5
          rw [h5]
          norm_num
          linarith
        · have hge6 : (6 : ℝ) ≤ (G.degree v : ℝ) := by
            exact_mod_cast (by omega : 6 ≤ G.degree v)
          have hle_deg : (G.twoNeighborCount v : ℝ) ≤ (G.degree v : ℝ) := by
            exact_mod_cast G.twoNeighborCount_le_degree v
          linarith

private lemma oddColorable_six_of_maxAverageDegree_lt_three_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V},
      Fintype.card V = n → G.maxAverageDegree < 3 → G.OddColorable 6 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hmad
    cases isEmpty_or_nonempty V
    · exact SimpleGraph.oddColorable_of_isEmpty G 6
    · classical
      by_contra hnot
      have hmin : HasSixColorMinimalStructure G := by
        refine hasSixColorMinimalStructure_of_minimal hnot fun S _ hlt ↦ ?_
        have hlt' : Fintype.card S < n := hcard ▸ hlt
        have hmadS : (G.induce S).maxAverageDegree < 3 :=
          (SimpleGraph.maxAverageDegree_induce_le G S).trans_lt hmad
        exact ih (Fintype.card S) hlt' rfl hmadS
      have hle_sum : (∑ v : V, finalCharge G v) ≤ G.maxAverageDegree * (Fintype.card V : ℝ) := by
        rw [sum_finalCharge_eq_sum_degrees (hasSixColorMinimalStructure_iff.mp hmin).2.1]
        exact G.sum_degrees_le_maxAverageDegree_mul_card
      obtain ⟨v, hv⟩ := exists_le_of_sum_le_mul_card hle_sum
      have h3 := three_le_finalCharge hmin v
      linarith

/-- Every finite simple graph `G` with `G.maxAverageDegree < 3` satisfies
`G.oddChromaticNumber ≤ 6`. -/
theorem oddChromaticNumber_le_six_of_maxAverageDegree_lt_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hmad : G.maxAverageDegree < 3) : G.oddChromaticNumber ≤ 6 :=
  SimpleGraph.oddChromaticNumber_le
    (oddColorable_six_of_maxAverageDegree_lt_three_aux (Fintype.card V) rfl hmad)

/-- Planar girth-`6` corollary (extended girth): every finite topologically planar simple graph
with `(6 : ℕ∞) ≤ G.egirth` has odd chromatic number at most `6`. -/
theorem IsTopologicallyPlanar.oddChromaticNumber_le_six_of_six_le_egirth
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar)
    (hgirth : (6 : ℕ∞) ≤ G.egirth) : G.oddChromaticNumber ≤ 6 := by
  let _ : Fintype V := Fintype.ofFinite V
  have hmad := planar_mad_lt_of_le_egirth hG (by decide) hgirth
  norm_num at hmad
  exact oddChromaticNumber_le_six_of_maxAverageDegree_lt_three hmad

/-- Planar girth-`6` corollary (`ℕ`-valued girth): every finite topologically planar simple graph
with `6 ≤ G.girth` has odd chromatic number at most `6` (note `6 ≤ G.girth` forces `G.girth ≠ 0`
and hence `(6 : ℕ∞) ≤ G.egirth` without an explicit non-acyclicity assumption). -/
theorem IsTopologicallyPlanar.oddChromaticNumber_le_six_of_six_le_girth
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar)
    (hgirth : 6 ≤ G.girth) : G.oddChromaticNumber ≤ 6 :=
  IsTopologicallyPlanar.oddChromaticNumber_le_six_of_six_le_egirth hG
    ((Nat.cast_le.mpr hgirth).trans SimpleGraph.natCast_girth_le_egirth)

/-- Straight-line planar girth-`6` corollary (extended girth): every finite straight-line planar
simple graph with `(6 : ℕ∞) ≤ G.egirth` has odd chromatic number at most `6`. -/
theorem IsStraightLinePlanar.oddChromaticNumber_le_six_of_six_le_egirth
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsStraightLinePlanar)
    (hgirth : (6 : ℕ∞) ≤ G.egirth) : G.oddChromaticNumber ≤ 6 :=
  IsTopologicallyPlanar.oddChromaticNumber_le_six_of_six_le_egirth hG.isTopologicallyPlanar hgirth

/-- Straight-line planar girth-`6` corollary (`ℕ`-valued girth): every finite straight-line planar
simple graph with `6 ≤ G.girth` has odd chromatic number at most `6`. -/
theorem IsStraightLinePlanar.oddChromaticNumber_le_six_of_six_le_girth
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsStraightLinePlanar)
    (hgirth : 6 ≤ G.girth) : G.oddChromaticNumber ≤ 6 :=
  IsTopologicallyPlanar.oddChromaticNumber_le_six_of_six_le_girth hG.isTopologicallyPlanar hgirth

/-- Sharpness of the color bound `6` below average degree `3`: $K_6^*$ satisfies
`maxAverageDegree = 20 / 7 < 3` and `oddChromaticNumber = 6`. -/
theorem sixColoring_sharpness_subdividedCompleteGraph_six :
    (subdividedCompleteGraph 6).maxAverageDegree = 20 / 7 ∧
      (subdividedCompleteGraph 6).maxAverageDegree < 3 ∧
      (subdividedCompleteGraph 6).oddChromaticNumber = 6 := by
  have hmad : (subdividedCompleteGraph 6).maxAverageDegree = 20 / 7 := by
    rw [maxAverageDegree_subdividedCompleteGraph (by decide)]
    norm_num
  refine ⟨hmad, by linarith, oddChromaticNumber_subdividedCompleteGraph (by decide)⟩

/-- Sharpness of the strict maximum-average-degree threshold `< 3`: $K_7^*$ satisfies
`maxAverageDegree = 3` and `oddChromaticNumber = 7`. -/
theorem sixColoring_sharpness_subdividedCompleteGraph_seven :
    (subdividedCompleteGraph 7).maxAverageDegree = 3 ∧
      (subdividedCompleteGraph 7).oddChromaticNumber = 7 := by
  refine ⟨?_, oddChromaticNumber_subdividedCompleteGraph (by decide)⟩
  rw [maxAverageDegree_subdividedCompleteGraph (by decide)]
  norm_num

/-- Extremal odd chromatic number below average degree `3`: $\chi_o(\mathcal{G}_3) = 6$. -/
theorem hasMaxOddChromaticNumberOfMadLt_three_six :
    HasMaxOddChromaticNumberOfMadLt 3 6 := by
  rw [hasMaxOddChromaticNumberOfMadLt_iff]
  refine ⟨?_, ?_⟩
  · have hw := sixColoring_sharpness_subdividedCompleteGraph_six
    rw [← hw.2.2]
    exact oddChromaticNumber_mem_oddChromaticNumberSetOfMadLt hw.2.1
  · intro k hk
    rw [oddChromaticNumberSetOfMadLt_def] at hk
    obtain ⟨n, G, hmad, rfl⟩ := hk
    exact oddChromaticNumber_le_six_of_maxAverageDegree_lt_three hmad

end Theorem2a

/-! ### 3. Corollary `\label{6color-cor}`: $\mathrm{mad}(G) \le 3$ and $K_7^*$-Free -/

section Corollary6Color

private lemma no_adj_deg_three_to_five_of_tight_charge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : HasSixColorMinimalStructure G)
    (htight : ∀ z : V, finalCharge G z = 3)
    (hmin_sub : ∀ (S : Set V) [Fintype S],
      Fintype.card S < Fintype.card V → (G.induce S).OddColorable 6)
    {v w : V} (hvw : G.Adj v w) (hdv3 : 3 ≤ G.degree v) (hdv5 : G.degree v ≤ 5)
    (hdw3 : 3 ≤ G.degree w) (hdw5 : G.degree w ≤ 5) :
    G.OddColorable 6 := by
  classical
  have hno2 := (hasSixColorMinimalStructure_iff.mp hmin).2.1
  have h2cnt_eq : ∀ z : V, 3 ≤ G.degree z → G.twoNeighborCount z = 2 * (G.degree z - 3) := by
    intro z hdz
    have hne2 : G.degree z ≠ 2 := by omega
    have hfc := htight z
    dsimp only [finalCharge] at hfc
    simp only [hne2, ↓reduceIte] at hfc
    have hcast : (G.twoNeighborCount z : ℝ) = 2 * ((G.degree z - 3 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hdz, Nat.cast_ofNat]
      linarith
    exact Nat.cast_injective (R := ℝ) (by push_cast; exact hcast)
  let L₂ : Finset V := G.twoNeighborFinset v ∪ G.twoNeighborFinset w
  let D : Finset V := insert v (insert w L₂)
  let A₀ : Finset V := Dᶜ
  have hvw_ne : v ≠ w := hvw.ne
  have hL₂_deg2 : ∀ z ∈ L₂, G.degree z = 2 := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with hz' | hz' <;>
      exact (SimpleGraph.mem_twoNeighborFinset_iff.mp hz').2
  have hv_not_L₂ : v ∉ L₂ := fun h ↦ by have := hL₂_deg2 v h; omega
  have hw_not_L₂ : w ∉ L₂ := fun h ↦ by have := hL₂_deg2 w h; omega
  have hA₀_coe : (A₀ : Set V) = ((D : Finset V) : Set V)ᶜ := by
    ext z; simp [A₀]
  have hA₀_iff : ∀ z : V, z ∈ A₀ ↔ z ≠ v ∧ z ≠ w ∧ z ∉ L₂ := fun z ↦ by
    simp [A₀, D]
  have hsub := hmin_sub ((D : Finset V) : Set V)ᶜ
    (card_induce_compl_lt (Finset.insert_nonempty v (insert w L₂)))
  obtain ⟨φ, hφ⟩ := SimpleGraph.oddColorable_iff.mp hsub
  have hφ' : (G.induce (A₀ : Set V)).IsOddColoring (fun y ↦ φ ⟨y.1, hA₀_coe ▸ y.2⟩) := by
    let e : (G.induce (A₀ : Set V)) ≃g (G.induce ((D : Finset V) : Set V)ᶜ) :=
      { toFun := fun y ↦ ⟨y.1, hA₀_coe ▸ y.2⟩
        invFun := fun y ↦ ⟨y.1, hA₀_coe.symm ▸ y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact (e.isOddColoring_iff φ).mpr hφ
  let c₀ : V → Fin 6 := fun x ↦ if hx : x ∈ A₀ then φ ⟨x, hA₀_coe ▸ hx⟩ else 0
  have hc₀_A₀ : ∀ x (hx : x ∈ A₀), c₀ x = φ ⟨x, hA₀_coe ▸ hx⟩ := fun x hx ↦ by
    simp only [c₀, hx, ↓reduceDIte]
  have hv_not_A₀ : v ∉ A₀ := fun h ↦ ((hA₀_iff v).mp h).1 rfl
  let N_v_A₀ : Finset V := G.neighborFinset v ∩ A₀
  let N_w_A₀ : Finset V := G.neighborFinset w ∩ A₀
  let L_v' : Finset V := G.twoNeighborFinset v \ G.twoNeighborFinset w
  let L_w' : Finset V := G.twoNeighborFinset w \ G.twoNeighborFinset v
  have hNv_bound : N_v_A₀.card ≤ 5 - G.degree v := by
    have hsub_nbr : insert w (G.twoNeighborFinset v ∪ N_v_A₀) ⊆ G.neighborFinset v := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (G.mem_neighborFinset v x).mpr hvw
      · rcases Finset.mem_union.mp hx' with hx2 | hxA
        · exact (G.mem_neighborFinset v x).mpr (SimpleGraph.mem_twoNeighborFinset_iff.mp hx2).1
        · exact (Finset.mem_inter.mp hxA).1
    have hw_not_un : w ∉ G.twoNeighborFinset v ∪ N_v_A₀ := by
      rw [Finset.mem_union]
      rintro (hw2 | hwA)
      · exact hw_not_L₂ (Finset.mem_union_left _ hw2)
      · exact ((hA₀_iff w).mp (Finset.mem_inter.mp hwA).2).2.1 rfl
    have hdisj : Disjoint (G.twoNeighborFinset v) N_v_A₀ :=
      Finset.disjoint_left.mpr fun x hx2 hxA ↦
        ((hA₀_iff x).mp (Finset.mem_inter.mp hxA).2).2.2 (Finset.mem_union_left _ hx2)
    have hle := Finset.card_le_card hsub_nbr
    rw [Finset.card_insert_of_notMem hw_not_un, Finset.card_union_of_disjoint hdisj,
      G.card_neighborFinset_eq_degree, ← G.twoNeighborCount_def, h2cnt_eq v hdv3] at hle
    omega
  have hNw_bound : N_w_A₀.card ≤ 5 - G.degree w := by
    have hsub_nbr : insert v (G.twoNeighborFinset w ∪ N_w_A₀) ⊆ G.neighborFinset w := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (G.mem_neighborFinset w x).mpr hvw.symm
      · rcases Finset.mem_union.mp hx' with hx2 | hxA
        · exact (G.mem_neighborFinset w x).mpr (SimpleGraph.mem_twoNeighborFinset_iff.mp hx2).1
        · exact (Finset.mem_inter.mp hxA).1
    have hv_not_un : v ∉ G.twoNeighborFinset w ∪ N_w_A₀ := by
      rw [Finset.mem_union]
      rintro (hv2 | hvA)
      · exact hv_not_L₂ (Finset.mem_union_right _ hv2)
      · exact ((hA₀_iff v).mp (Finset.mem_inter.mp hvA).2).1 rfl
    have hdisj : Disjoint (G.twoNeighborFinset w) N_w_A₀ :=
      Finset.disjoint_left.mpr fun x hx2 hxA ↦
        ((hA₀_iff x).mp (Finset.mem_inter.mp hxA).2).2.2 (Finset.mem_union_right _ hx2)
    have hle := Finset.card_le_card hsub_nbr
    rw [Finset.card_insert_of_notMem hv_not_un, Finset.card_union_of_disjoint hdisj,
      G.card_neighborFinset_eq_degree, ← G.twoNeighborCount_def, h2cnt_eq w hdw3] at hle
    omega
  have hLv'_bound : L_v'.card ≤ 2 * (G.degree v - 3) := by
    rw [← h2cnt_eq v hdv3, G.twoNeighborCount_def]
    exact Finset.card_le_card Finset.sdiff_subset
  have hLw'_bound : L_w'.card ≤ 2 * (G.degree w - 3) := by
    rw [← h2cnt_eq w hdw3, G.twoNeighborCount_def]
    exact Finset.card_le_card Finset.sdiff_subset
  have hz_v'_spec : ∀ z ∈ L_v', G.Adj z v ∧ G.degree z = 2 ∧ ¬ G.Adj z w := fun z hz ↦ by
    obtain ⟨hzv, hzw⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hadjv, hdegz⟩ := SimpleGraph.mem_twoNeighborFinset_iff.mp hzv
    exact ⟨hadjv.symm, hdegz,
      fun h ↦ hzw (SimpleGraph.mem_twoNeighborFinset_iff.mpr ⟨h.symm, hdegz⟩)⟩
  have hz_w'_spec : ∀ z ∈ L_w', G.Adj z w ∧ G.degree z = 2 ∧ ¬ G.Adj z v := fun z hz ↦ by
    obtain ⟨hzw, hzv⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hadjw, hdegz⟩ := SimpleGraph.mem_twoNeighborFinset_iff.mp hzw
    exact ⟨hadjw.symm, hdegz,
      fun h ↦ hzv (SimpleGraph.mem_twoNeighborFinset_iff.mpr ⟨h.symm, hdegz⟩)⟩
  let otherV : ∀ z : V, z ∈ L_v' → V := fun z hz ↦
    G.otherNeighbor (hz_v'_spec z hz).2.1 (hz_v'_spec z hz).1
  let otherW : ∀ z : V, z ∈ L_w' → V := fun z hz ↦
    G.otherNeighbor (hz_w'_spec z hz).2.1 (hz_w'_spec z hz).1
  have hotherV_A₀ : ∀ z (hz : z ∈ L_v'), otherV z hz ∈ A₀ := fun z hz ↦ by
    have hadj := G.otherNeighbor_adj (hz_v'_spec z hz).2.1 (hz_v'_spec z hz).1
    have hne_v := G.otherNeighbor_ne (hz_v'_spec z hz).2.1 (hz_v'_spec z hz).1
    have hne_w : otherV z hz ≠ w := fun heq ↦
      (hz_v'_spec z hz).2.2 (heq ▸ hadj)
    have hnot_L₂ : otherV z hz ∉ L₂ := fun hmem ↦
      hno2 z (otherV z hz) hadj ⟨(hz_v'_spec z hz).2.1, hL₂_deg2 _ hmem⟩
    exact (hA₀_iff _).mpr ⟨hne_v, hne_w, hnot_L₂⟩
  have hotherW_A₀ : ∀ z (hz : z ∈ L_w'), otherW z hz ∈ A₀ := fun z hz ↦ by
    have hadj := G.otherNeighbor_adj (hz_w'_spec z hz).2.1 (hz_w'_spec z hz).1
    have hne_w := G.otherNeighbor_ne (hz_w'_spec z hz).2.1 (hz_w'_spec z hz).1
    have hne_v : otherW z hz ≠ v := fun heq ↦
      (hz_w'_spec z hz).2.2 (heq ▸ hadj)
    have hnot_L₂ : otherW z hz ∉ L₂ := fun hmem ↦
      hno2 z (otherW z hz) hadj ⟨(hz_w'_spec z hz).2.1, hL₂_deg2 _ hmem⟩
    exact (hA₀_iff _).mpr ⟨hne_v, hne_w, hnot_L₂⟩
  let forbV1 : Finset (Fin 6) := N_v_A₀.image c₀
  let forbV2 : Finset (Fin 6) :=
    N_v_A₀.image (fun x ↦ SimpleGraph.oddColorWitness (G.neighborFinset x ∩ A₀) c₀ 0)
  let forbV3 : Finset (Fin 6) := L_v'.attach.image (fun z ↦ c₀ (otherV z.1 z.2))
  let forbV : Finset (Fin 6) := forbV1 ∪ forbV2 ∪ forbV3
  have hforbV_lt : forbV.card < 6 := by
    have h1 : forbV1.card ≤ N_v_A₀.card := Finset.card_image_le
    have h2 : forbV2.card ≤ N_v_A₀.card := Finset.card_image_le
    have h3 : forbV3.card ≤ L_v'.card := Finset.card_image_le.trans (by simp)
    have h12 : (forbV1 ∪ forbV2).card ≤ forbV1.card + forbV2.card :=
      Finset.card_union_le forbV1 forbV2
    have hU : forbV.card ≤ (forbV1 ∪ forbV2).card + forbV3.card :=
      Finset.card_union_le (forbV1 ∪ forbV2) forbV3
    omega
  obtain ⟨α, hα_not⟩ := exists_color_notMem_finset forbV hforbV_lt
  simp only [forbV, forbV1, forbV2, forbV3, Finset.mem_union, Finset.mem_image,
    Finset.mem_attach, true_and, Subtype.exists, not_or, not_exists] at hα_not
  rcases hα_not with ⟨⟨hα_nbr, hα_wit⟩, hα_other⟩
  let c₁ := Function.update c₀ v α
  let A₁ := insert v A₀
  have hc₁_A₀ : ∀ y ∈ A₀, c₁ y = c₀ y := fun y hy ↦
    Function.update_of_ne (fun h : y = v ↦ hv_not_A₀ (h ▸ hy)) α c₀
  have hw_not_A₁ : w ∉ A₁ := by
    simp only [A₁, Finset.mem_insert, hA₀_iff, not_or]
    exact ⟨hvw_ne.symm, fun h ↦ h.2.1 rfl⟩
  let forbW0 : Finset (Fin 6) := {α}
  let forbW1 : Finset (Fin 6) := N_w_A₀.image c₁
  let forbW2 : Finset (Fin 6) :=
    N_w_A₀.image (fun x ↦ SimpleGraph.oddColorWitness (G.neighborFinset x ∩ A₁) c₁ 0)
  let forbW3 : Finset (Fin 6) := L_w'.attach.image (fun z ↦ c₁ (otherW z.1 z.2))
  let forbW : Finset (Fin 6) := forbW0 ∪ forbW1 ∪ forbW2 ∪ forbW3
  have hforbW_lt : forbW.card < 6 := by
    have h0 : forbW0.card = 1 := Finset.card_singleton α
    have h1 : forbW1.card ≤ N_w_A₀.card := Finset.card_image_le
    have h2 : forbW2.card ≤ N_w_A₀.card := Finset.card_image_le
    have h3 : forbW3.card ≤ L_w'.card := Finset.card_image_le.trans (by simp)
    have h01 : (forbW0 ∪ forbW1).card ≤ forbW0.card + forbW1.card :=
      Finset.card_union_le forbW0 forbW1
    have h012 : (forbW0 ∪ forbW1 ∪ forbW2).card ≤ (forbW0 ∪ forbW1).card + forbW2.card :=
      Finset.card_union_le (forbW0 ∪ forbW1) forbW2
    have hU : forbW.card ≤ (forbW0 ∪ forbW1 ∪ forbW2).card + forbW3.card :=
      Finset.card_union_le (forbW0 ∪ forbW1 ∪ forbW2) forbW3
    omega
  obtain ⟨β, hβ_not⟩ := exists_color_notMem_finset forbW hforbW_lt
  simp only [forbW, forbW0, forbW1, forbW2, forbW3, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, not_or, not_exists] at hβ_not
  rcases hβ_not with ⟨⟨⟨hβα, hβ_nbr⟩, hβ_wit⟩, hβ_other⟩
  let c₂ := Function.update c₁ w β
  let A₂ := insert w A₁
  have hc₂_A₁ : ∀ y ∈ A₁, c₂ y = c₁ y := fun y hy ↦
    Function.update_of_ne (fun h : y = w ↦ hw_not_A₁ (h ▸ hy)) β c₁
  have hc₂_A₀ : ∀ y ∈ A₀, c₂ y = c₀ y := fun y hy ↦
    (hc₂_A₁ y (Finset.mem_insert_of_mem hy)).trans (hc₁_A₀ y hy)
  have hc₂_v : c₂ v = α :=
    (hc₂_A₁ v (Finset.mem_insert_self v A₀)).trans (Function.update_self _ _ _)
  have hc₂_w : c₂ w = β := Function.update_self _ _ _
  have hmem_A₂_iff : ∀ z : V, z ∈ A₂ ↔ z ∉ L₂ := fun z ↦ by
    simp only [A₂, A₁, Finset.mem_insert, hA₀_iff]
    constructor
    · rintro (rfl | rfl | hz)
      · exact hw_not_L₂
      · exact hv_not_L₂
      · exact hz.2.2
    · intro hz
      by_cases hzw : z = w
      · exact Or.inl hzw
      · by_cases hzv : z = v
        · exact Or.inr (Or.inl hzv)
        · exact Or.inr (Or.inr ⟨hzv, hzw, hz⟩)
  refine oddColorable_of_extend_degTwo_list (by decide : 5 ≤ 6) L₂.toList A₂ c₂
    L₂.nodup_toList ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro z hz
    exact (hmem_A₂_iff z).not.mpr (not_not.mpr (Finset.mem_toList.mp hz))
  · intro z
    by_cases hz : z ∈ L₂
    · exact Or.inr (Finset.mem_toList.mpr hz)
    · exact Or.inl ((hmem_A₂_iff z).mpr hz)
  · intro z hz
    exact hL₂_deg2 z (Finset.mem_toList.mp hz)
  · intro z hz u hzu
    refine (hmem_A₂_iff u).mpr fun huL₂ ↦ ?_
    exact hno2 z u hzu ⟨hL₂_deg2 z (Finset.mem_toList.mp hz), hL₂_deg2 u huL₂⟩
  · intro x hx y hy hxy
    have hprop_A₁ : ∀ a ∈ A₁, ∀ b ∈ A₁, G.Adj a b → c₁ a ≠ c₁ b := by
      have hprop_A₀ : ∀ a ∈ A₀, ∀ b ∈ A₀, G.Adj a b → c₀ a ≠ c₀ b := fun a ha b hb hab ↦ by
        rw [hc₀_A₀ a ha, hc₀_A₀ b hb]
        exact hφ'.isProperColoring (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hab
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haA₀ <;>
        rcases Finset.mem_insert.mp hb with rfl | hbA₀
      · exact absurd rfl hab.ne
      · have hbN : b ∈ N_v_A₀ := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hab, hbA₀⟩
        rw [show c₁ a = α from Function.update_self _ _ _, hc₁_A₀ b hbA₀]
        exact fun heq ↦ hα_nbr b ⟨hbN, heq.symm⟩
      · have haN : a ∈ N_v_A₀ :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr hab.symm, haA₀⟩
        rw [hc₁_A₀ a haA₀, show c₁ b = α from Function.update_self _ _ _]
        exact fun heq ↦ hα_nbr a ⟨haN, heq⟩
      · rw [hc₁_A₀ a haA₀, hc₁_A₀ b hbA₀]
        exact hprop_A₀ a haA₀ b hbA₀ hab
    rcases Finset.mem_insert.mp hx with rfl | hxA₁ <;>
      rcases Finset.mem_insert.mp hy with rfl | hyA₁
    · exact absurd rfl hxy.ne
    · rcases Finset.mem_insert.mp hyA₁ with rfl | hyA₀
      · rw [hc₂_w, hc₂_v]; exact hβα
      · have hyN : y ∈ N_w_A₀ := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hyA₀⟩
        rw [hc₂_w, hc₂_A₁ y hyA₁]
        exact fun heq ↦ hβ_nbr y ⟨hyN, heq.symm⟩
    · rcases Finset.mem_insert.mp hxA₁ with rfl | hxA₀
      · rw [hc₂_v, hc₂_w]; exact Ne.symm hβα
      · have hxN : x ∈ N_w_A₀ :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr hxy.symm, hxA₀⟩
        rw [hc₂_A₁ x hxA₁, hc₂_w]
        exact fun heq ↦ hβ_nbr x ⟨hxN, heq⟩
    · rw [hc₂_A₁ x hxA₁, hc₂_A₁ y hyA₁]
      exact hprop_A₁ x hxA₁ y hyA₁ hxy
  · intro z hz a b hza hzb hab
    have hzL₂ := Finset.mem_toList.mp hz
    by_cases hzv : z ∈ G.twoNeighborFinset v
    · by_cases hzw : z ∈ G.twoNeighborFinset w
      · have hdz := (SimpleGraph.mem_twoNeighborFinset_iff.mp hzv).2
        have hadjv := (SimpleGraph.mem_twoNeighborFinset_iff.mp hzv).1.symm
        have hadjw := (SimpleGraph.mem_twoNeighborFinset_iff.mp hzw).1.symm
        have hN := G.neighborFinset_eq_pair_of_degree_two hdz hadjv hadjw hvw_ne
        have ha_mem : a ∈ ({v, w} : Finset V) := hN ▸ (G.mem_neighborFinset z a).mpr hza
        have hb_mem : b ∈ ({v, w} : Finset V) := hN ▸ (G.mem_neighborFinset z b).mpr hzb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
        rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
        · exact absurd rfl hab
        · rw [hc₂_v, hc₂_w]; exact Ne.symm hβα
        · rw [hc₂_w, hc₂_v]; exact hβα
        · exact absurd rfl hab
      · have hz' : z ∈ L_v' := Finset.mem_sdiff.mpr ⟨hzv, hzw⟩
        have hdz := (hz_v'_spec z hz').2.1
        have hadjv := (hz_v'_spec z hz').1
        have hN := G.neighborFinset_eq_pair_otherNeighbor hdz hadjv
        have ha_mem : a ∈ ({v, otherV z hz'} : Finset V) :=
          hN ▸ (G.mem_neighborFinset z a).mpr hza
        have hb_mem : b ∈ ({v, otherV z hz'} : Finset V) :=
          hN ▸ (G.mem_neighborFinset z b).mpr hzb
        have hne_c : c₂ v ≠ c₂ (otherV z hz') := by
          rw [hc₂_v, hc₂_A₀ _ (hotherV_A₀ z hz')]
          exact fun heq ↦ hα_other z hz' heq.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
        rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
        · exact absurd rfl hab
        · exact hne_c
        · exact hne_c.symm
        · exact absurd rfl hab
    · have hzw : z ∈ G.twoNeighborFinset w :=
        (Finset.mem_union.mp hzL₂).resolve_left hzv
      have hz' : z ∈ L_w' := Finset.mem_sdiff.mpr ⟨hzw, hzv⟩
      have hdz := (hz_w'_spec z hz').2.1
      have hadjw := (hz_w'_spec z hz').1
      have hN := G.neighborFinset_eq_pair_otherNeighbor hdz hadjw
      have ha_mem : a ∈ ({w, otherW z hz'} : Finset V) :=
        hN ▸ (G.mem_neighborFinset z a).mpr hza
      have hb_mem : b ∈ ({w, otherW z hz'} : Finset V) :=
        hN ▸ (G.mem_neighborFinset z b).mpr hzb
      have hne_c : c₂ w ≠ c₂ (otherW z hz') := by
        rw [hc₂_w, hc₂_A₁ _ (Finset.mem_insert_of_mem (hotherW_A₀ z hz'))]
        exact fun heq ↦ hβ_other z hz' heq.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
      rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
      · exact absurd rfl hab
      · exact hne_c
      · exact hne_c.symm
      · exact absurd rfl hab
  · intro x hx hno
    rcases Finset.mem_insert.mp hx with hxw_eq | hxA₁
    · rw [hxw_eq] at hno ⊢
      by_cases hdw4 : G.degree w = 4
      · exfalso
        have hpos : 0 < (G.twoNeighborFinset w).card := by
          rw [← G.twoNeighborCount_def, h2cnt_eq w hdw3, hdw4]
          decide
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
        exact hno z (Finset.mem_toList.mpr (Finset.mem_union_right _ hz))
          (SimpleGraph.mem_twoNeighborFinset_iff.mp hz).1
      · refine Or.inl ?_
        have h35 : G.degree w = 3 ∨ G.degree w = 5 := by omega
        rcases h35 with h | h <;> rw [h] <;> decide
    · rcases Finset.mem_insert.mp hxA₁ with hxv_eq | hxA₀
      · rw [hxv_eq] at hno ⊢
        by_cases hdv4 : G.degree v = 4
        · exfalso
          have hpos : 0 < (G.twoNeighborFinset v).card := by
            rw [← G.twoNeighborCount_def, h2cnt_eq v hdv3, hdv4]
            decide
          obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
          exact hno z (Finset.mem_toList.mpr (Finset.mem_union_left _ hz))
            (SimpleGraph.mem_twoNeighborFinset_iff.mp hz).1
        · refine Or.inl ?_
          have h35 : G.degree v = 3 ∨ G.degree v = 5 := by omega
          rcases h35 with h | h <;> rw [h] <;> decide
      · refine Or.inr ?_
        by_cases hxw : G.Adj x w
        · have hxN : x ∈ N_w_A₀ :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w x).mpr hxw.symm, hxA₀⟩
          have hne_wit : β ≠ SimpleGraph.oddColorWitness (G.neighborFinset x ∩ A₁) c₁ 0 :=
            fun heq ↦ hβ_wit x ⟨hxN, heq.symm⟩
          exact admitsOddColorOn_insert_of_adj_ne_witness hw_not_A₁ hxw hne_wit
        · have hadmA₀ : AdmitsOddColorOn G A₀ c₀ x :=
            admitsOddColorOn_of_induce hφ' hc₀_A₀ hxA₀
          have hadmA₁ : AdmitsOddColorOn G A₁ c₁ x := by
            by_cases hxv : G.Adj x v
            · have hxN : x ∈ N_v_A₀ :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v x).mpr hxv.symm, hxA₀⟩
              have hne_wit : α ≠ SimpleGraph.oddColorWitness (G.neighborFinset x ∩ A₀) c₀ 0 :=
                fun heq ↦ hα_wit x ⟨hxN, heq.symm⟩
              exact admitsOddColorOn_insert_of_adj_ne_witness hv_not_A₀ hxv hne_wit
            · exact admitsOddColorOn_insert_of_not_adj hv_not_A₀ α hxv hadmA₀
          exact admitsOddColorOn_insert_of_not_adj hw_not_A₁ β hxw hadmA₁

private lemma oddColorable_six_of_maxAverageDegree_le_three_of_free_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V},
      Fintype.card V = n → G.maxAverageDegree ≤ 3 →
      (subdividedCompleteGraph 7).Free G → G.OddColorable 6 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hmad hfree
    cases isEmpty_or_nonempty V
    · exact SimpleGraph.oddColorable_of_isEmpty G 6
    · classical
      by_contra hnot
      have hmin_sub : ∀ (S : Set V) [Fintype S],
          Fintype.card S < Fintype.card V → (G.induce S).OddColorable 6 := by
        intro S _ hlt
        exact ih (Fintype.card S) (hcard ▸ hlt) rfl
          ((SimpleGraph.maxAverageDegree_induce_le G S).trans hmad)
          (free_induce_of_free hfree S)
      have hmin : HasSixColorMinimalStructure G :=
        hasSixColorMinimalStructure_of_minimal hnot hmin_sub
      have hno2 := (hasSixColorMinimalStructure_iff.mp hmin).2.1
      have hge2 := (hasSixColorMinimalStructure_iff.mp hmin).1
      have h3_all : ∀ v : V, 3 ≤ finalCharge G v := three_le_finalCharge hmin
      have hsum_le : (∑ v : V, finalCharge G v) ≤ ∑ _v : V, (3 : ℝ) := by
        calc (∑ v : V, finalCharge G v)
            = ∑ v : V, (G.degree v : ℝ) := sum_finalCharge_eq_sum_degrees hno2
          _ ≤ G.maxAverageDegree * (Fintype.card V : ℝ) :=
              G.sum_degrees_le_maxAverageDegree_mul_card
          _ ≤ 3 * (Fintype.card V : ℝ) :=
              mul_le_mul_of_nonneg_right hmad (Nat.cast_nonneg _)
          _ = ∑ _v : V, (3 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      have htight : ∀ v : V, finalCharge G v = 3 := by
        intro v
        by_contra hne
        have hlt : 3 < finalCharge G v := lt_of_le_of_ne (h3_all v) (Ne.symm hne)
        have hstrict : (∑ _u : V, (3 : ℝ)) < ∑ u : V, finalCharge G u :=
          Finset.sum_lt_sum (fun u _ ↦ h3_all u) ⟨v, Finset.mem_univ v, hlt⟩
        linarith
      have hdeg_le6 : ∀ v : V, G.degree v ≤ 6 := by
        intro v
        by_contra! hgt6
        have hne2 : G.degree v ≠ 2 := by omega
        have hfc := htight v
        dsimp only [finalCharge] at hfc
        simp only [hne2, ↓reduceIte] at hfc
        have hle : (G.twoNeighborCount v : ℝ) ≤ (G.degree v : ℝ) := by
          exact_mod_cast G.twoNeighborCount_le_degree v
        have hge7 : (7 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hgt6
        linarith
      have hdeg6_all2 : ∀ v : V, G.degree v = 6 → ∀ u : V, G.Adj v u → G.degree u = 2 := by
        intro v hv6 u huv
        have hfc := htight v
        dsimp only [finalCharge] at hfc
        rw [hv6] at hfc
        norm_num at hfc
        have hc : G.twoNeighborCount v = 6 :=
          Nat.cast_injective (R := ℝ) (by push_cast; linarith)
        have heq_fin : G.twoNeighborFinset v = G.neighborFinset v := by
          refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
          rw [G.card_neighborFinset_eq_degree, hv6, ← G.twoNeighborCount_def, hc]
        have hu_mem : u ∈ G.twoNeighborFinset v := by
          rw [heq_fin]
          exact (G.mem_neighborFinset v u).mpr huv
        exact (SimpleGraph.mem_twoNeighborFinset_iff.mp hu_mem).2
      have hno_345 : ∀ v : V, ¬ (3 ≤ G.degree v ∧ G.degree v ≤ 5) := by
        rintro v ⟨hdv3, hdv5⟩
        have hfc := htight v
        have hne2 : G.degree v ≠ 2 := by omega
        dsimp only [finalCharge] at hfc
        simp only [hne2, ↓reduceIte] at hfc
        have h2cnt : G.twoNeighborCount v = 2 * (G.degree v - 3) := by
          have hcast : (G.twoNeighborCount v : ℝ) = 2 * ((G.degree v - 3 : ℕ) : ℝ) := by
            rw [Nat.cast_sub hdv3, Nat.cast_ofNat]
            linarith
          exact Nat.cast_injective (R := ℝ) (by push_cast; exact hcast)
        have hlt_deg : (G.twoNeighborFinset v).card < (G.neighborFinset v).card := by
          rw [G.card_neighborFinset_eq_degree, ← G.twoNeighborCount_def, h2cnt]
          omega
        obtain ⟨w, hw_nbr, hw_not2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_deg
        have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw_nbr
        have hdw_ne2 : G.degree w ≠ 2 := fun hd2 ↦
          hw_not2 (SimpleGraph.mem_twoNeighborFinset_iff.mpr ⟨hvw, hd2⟩)
        have hdw_ge3 : 3 ≤ G.degree w := by have := hge2 w; omega
        have hdw_le6 := hdeg_le6 w
        by_cases hdw6 : G.degree w = 6
        · have := hdeg6_all2 w hdw6 v hvw.symm
          omega
        · exact hnot (no_adj_deg_three_to_five_of_tight_charge hmin htight hmin_sub hvw hdv3 hdv5
            hdw_ge3 (by omega))
      let A : Finset V := Finset.univ.filter (fun v : V ↦ G.degree v = 2)
      let B : Finset V := Finset.univ.filter (fun v : V ↦ G.degree v = 6)
      have hdeg26 : ∀ v : V, G.degree v = 2 ∨ G.degree v = 6 := fun v ↦ by
        have h1 := hge2 v
        have h2 := hdeg_le6 v
        have h3 := hno_345 v
        omega
      refine hnot (oddColorable_of_bipartite_degTwo_degK_of_subdividedCompleteGraph_free
        (k := 6) (by decide) A B ?_ ?_ ?_ ?_ ?_ ?_ hfree)
      · exact Finset.disjoint_left.mpr fun v hvA hvB ↦ by
          have h2 := (Finset.mem_filter.mp hvA).2
          have h6 := (Finset.mem_filter.mp hvB).2
          omega
      · intro v
        rcases hdeg26 v with h2 | h6
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h6⟩)
      · intro w hw; exact (Finset.mem_filter.mp hw).2
      · intro w hw u hwu
        have hdw2 := (Finset.mem_filter.mp hw).2
        have hdu_ne2 : G.degree u ≠ 2 := fun h ↦ hno2 w u hwu ⟨hdw2, h⟩
        have hdu6 : G.degree u = 6 := (hdeg26 u).resolve_left hdu_ne2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hdu6⟩
      · intro v hv; exact (Finset.mem_filter.mp hv).2
      · intro v hv w hvw
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ w, hdeg6_all2 v (Finset.mem_filter.mp hv).2 w hvw⟩

/-- Every finite simple graph `G` with `G.maxAverageDegree ≤ 3` containing no `1`-subdivision
$K_7^*$ satisfies `G.oddChromaticNumber ≤ 6`. -/
theorem oddChromaticNumber_le_six_of_maxAverageDegree_le_three_of_free {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hmad : G.maxAverageDegree ≤ 3)
    (hfree : (subdividedCompleteGraph 7).Free G) : G.oddChromaticNumber ≤ 6 :=
  SimpleGraph.oddChromaticNumber_le
    (oddColorable_six_of_maxAverageDegree_le_three_of_free_aux (Fintype.card V) rfl hmad hfree)

end Corollary6Color

end Papers.arxiv_2201_01455
