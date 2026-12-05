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
import Papers.arxiv_2201_01455.OddSixColoring
import Mathlib.Tactic.Linarith

/-!
# Odd 5-Colorings of Graphs with Maximum Average Degree Less Than 20/7

Formalization of the odd `5`-coloring upper bound, discharging rules, planar girth-`7`
corollaries, extremal odd chromatic number $\chi_o(\mathcal{G}_{20/7}) = 5$, and combined
`6`-coloring and `5`-coloring sharpness package on canonical `SimpleGraph` carriers under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2201.01455».HasFiveColorMinimalStructure`,
  `Papers.«arxiv-2201.01455».hasFiveColorMinimalStructure_def`,
  `Papers.«arxiv-2201.01455».hasFiveColorMinimalStructure_iff`,
  `Papers.«arxiv-2201.01455».hasFiveColorMinimalStructure_of_minimal`
- `Papers.«arxiv-2201.01455».IsR2Receiver`, `Papers.«arxiv-2201.01455».isR2Receiver_def`,
  `Papers.«arxiv-2201.01455».isR2Receiver_iff`, `Papers.«arxiv-2201.01455».fiveColorSend`,
  `Papers.«arxiv-2201.01455».fiveColorSend_def`, `Papers.«arxiv-2201.01455».finalChargeFive`,
  `Papers.«arxiv-2201.01455».finalChargeFive_def`,
  `Papers.«arxiv-2201.01455».sum_finalChargeFive_eq_sum_degrees`,
  `Papers.«arxiv-2201.01455».twenty_div_seven_le_finalChargeFive`
- `Papers.«arxiv-2201.01455».oddChromaticNumber_le_five_of_maxAverageDegree_lt`
- `Papers.«arxiv-2201.01455».IsTopologicallyPlanar.oddChromaticNumber_le_five_of_seven_le_egirth`,
  `Papers.«arxiv-2201.01455».IsTopologicallyPlanar.oddChromaticNumber_le_five_of_seven_le_girth`,
  `Papers.«arxiv-2201.01455».IsStraightLinePlanar.oddChromaticNumber_le_five_of_seven_le_egirth`,
  `Papers.«arxiv-2201.01455».IsStraightLinePlanar.oddChromaticNumber_le_five_of_seven_le_girth`
- `Papers.«arxiv-2201.01455».fiveColoring_sharpness_subdividedCompleteGraph_five`,
  `Papers.«arxiv-2201.01455».fiveColoring_sharpness_subdividedCompleteGraph_six`,
  `Papers.«arxiv-2201.01455».hasMaxOddChromaticNumberOfMadLt_twenty_div_seven_five`,
  `Papers.«arxiv-2201.01455».six_and_five_coloring_bounds_and_sharpness`

## Source correspondence

Formalizes `draft.tex` (`arXiv:2201.01455v1`) lines 63, 135-141,
and Section 4 (lines 533-613: `\label{5color-thm}`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2201_01455

/-! ### 1. Reducible Configurations for Minimal Non-Odd-5-Colorable Graphs -/

section MinimalStructure

/-- Structural conditions satisfied by any minimal non-odd-`5`-colorable finite simple graph `G`:
minimum degree at least `2`, no adjacent `2`-vertices, every `3`-vertex has at most one neighbor
of degree at most `3`, every `4`-vertex has at most three `2`-neighbors, every `4`-vertex with at
least one `2`-neighbor has a neighbor of degree at least `4`, and no two adjacent `4`-vertices
both have three `2`-neighbors. -/
def HasFiveColorMinimalStructure {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  (∀ v : V, 2 ≤ G.degree v) ∧
    (∀ u v : V, G.Adj u v → ¬ (G.degree u = 2 ∧ G.degree v = 2)) ∧
    (∀ v : V, G.degree v = 3 → #((G.neighborFinset v).filter (fun u ↦ G.degree u ≤ 3)) ≤ 1) ∧
    (∀ v : V, G.degree v = 4 → G.twoNeighborCount v ≤ 3) ∧
    (∀ v : V, G.degree v = 4 → 1 ≤ G.twoNeighborCount v → ∃ u : V, G.Adj v u ∧ 4 ≤ G.degree u) ∧
    (∀ u v : V, G.Adj u v →
      ¬ (G.degree u = 4 ∧ G.twoNeighborCount u = 3 ∧ G.degree v = 4 ∧ G.twoNeighborCount v = 3))

lemma hasFiveColorMinimalStructure_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    HasFiveColorMinimalStructure G =
      ((∀ v : V, 2 ≤ G.degree v) ∧
        (∀ u v : V, G.Adj u v → ¬ (G.degree u = 2 ∧ G.degree v = 2)) ∧
        (∀ v : V, G.degree v = 3 → #((G.neighborFinset v).filter (fun u ↦ G.degree u ≤ 3)) ≤ 1) ∧
        (∀ v : V, G.degree v = 4 → G.twoNeighborCount v ≤ 3) ∧
        (∀ v : V, G.degree v = 4 → 1 ≤ G.twoNeighborCount v →
          ∃ u : V, G.Adj v u ∧ 4 ≤ G.degree u) ∧
        (∀ u v : V, G.Adj u v →
          ¬ (G.degree u = 4 ∧ G.twoNeighborCount u = 3 ∧
            G.degree v = 4 ∧ G.twoNeighborCount v = 3))) := by
  unfold HasFiveColorMinimalStructure; rfl

@[simp]
theorem hasFiveColorMinimalStructure_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    HasFiveColorMinimalStructure G ↔
      ((∀ v : V, 2 ≤ G.degree v) ∧
        (∀ u v : V, G.Adj u v → ¬ (G.degree u = 2 ∧ G.degree v = 2)) ∧
        (∀ v : V, G.degree v = 3 → #((G.neighborFinset v).filter (fun u ↦ G.degree u ≤ 3)) ≤ 1) ∧
        (∀ v : V, G.degree v = 4 → G.twoNeighborCount v ≤ 3) ∧
        (∀ v : V, G.degree v = 4 → 1 ≤ G.twoNeighborCount v →
          ∃ u : V, G.Adj v u ∧ 4 ≤ G.degree u) ∧
        (∀ u v : V, G.Adj u v →
          ¬ (G.degree u = 4 ∧ G.twoNeighborCount u = 3 ∧
            G.degree v = 4 ∧ G.twoNeighborCount v = 3))) := by
  rw [hasFiveColorMinimalStructure_def]

private lemma exists_partial_oddColoring_compl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V}
    (hsub : (G.induce (((D : Finset V) : Set V)ᶜ)).OddColorable 5) :
    ∃ c₀ : V → Fin 5,
      (∀ a ∈ Dᶜ, ∀ b ∈ Dᶜ, G.Adj a b → c₀ a ≠ c₀ b) ∧
      (∀ x ∈ Dᶜ, AdmitsOddColorOn G Dᶜ c₀ x) := by
  obtain ⟨φ, hφ⟩ := SimpleGraph.oddColorable_iff.mp hsub
  let A₀ : Finset V := Dᶜ
  have hA₀_coe : (A₀ : Set V) = ((D : Finset V) : Set V)ᶜ := by ext z; simp [A₀]
  have hφ' : (G.induce (A₀ : Set V)).IsOddColoring (fun y ↦ φ ⟨y.1, hA₀_coe ▸ y.2⟩) := by
    let e : (G.induce (A₀ : Set V)) ≃g (G.induce ((D : Finset V) : Set V)ᶜ) :=
      { toFun := fun y ↦ ⟨y.1, hA₀_coe ▸ y.2⟩
        invFun := fun y ↦ ⟨y.1, hA₀_coe.symm ▸ y.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    exact (e.isOddColoring_iff φ).mpr hφ
  let c₀ : V → Fin 5 := fun x ↦ if hx : x ∈ A₀ then φ ⟨x, hA₀_coe ▸ hx⟩ else 0
  have hc₀_A₀ : ∀ x (hx : x ∈ A₀), c₀ x = φ ⟨x, hA₀_coe ▸ hx⟩ := fun x hx ↦ by
    simp only [c₀, hx, ↓reduceDIte]
  refine ⟨c₀, fun a ha b hb hab ↦ ?_, fun x hx ↦ admitsOddColorOn_of_induce hφ' hc₀_A₀ hx⟩
  rw [hc₀_A₀ a ha, hc₀_A₀ b hb]
  exact hφ'.isProperColoring (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hab

private lemma oddColorable_five_of_induce_compl_star_deg_two {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    (hno2 : ∀ a b : V, G.Adj a b → ¬ (G.degree a = 2 ∧ G.degree b = 2))
    (hodd_or_ne : Odd (G.degree v) ∨ (G.twoNeighborFinset v).Nonempty)
    (hlt : G.degree v +
      #((G.neighborFinset v \ G.twoNeighborFinset v).filter (fun u ↦ ¬ Odd (G.degree u))) < 5)
    (hsub :
      (G.induce (((insert v (G.twoNeighborFinset v) : Finset V) : Set V)ᶜ)).OddColorable 5) :
    G.OddColorable 5 := by
  let N₂ : Finset V := G.twoNeighborFinset v
  let D : Finset V := insert v N₂
  let A₀ : Finset V := Dᶜ
  obtain ⟨c₀, hprop_A₀, hadm_A₀⟩ := exists_partial_oddColoring_compl hsub
  have hv_not_N₂ : v ∉ N₂ := fun hv ↦
    G.loopless.irrefl v (SimpleGraph.mem_twoNeighborFinset_iff.mp hv).1
  have hA₀_iff : ∀ z : V, z ∈ A₀ ↔ z ≠ v ∧ z ∉ N₂ := fun z ↦ by simp [A₀, D]
  have hw_spec : ∀ w ∈ N₂, G.Adj w v ∧ G.degree w = 2 := fun w hw ↦
    ⟨(SimpleGraph.mem_twoNeighborFinset_iff.mp hw).1.symm,
      (SimpleGraph.mem_twoNeighborFinset_iff.mp hw).2⟩
  let otherNbr : ∀ (w : V), w ∈ N₂ → V := fun w hw ↦
    G.otherNeighbor (hw_spec w hw).2 (hw_spec w hw).1
  have hother_A₀ : ∀ w (hw : w ∈ N₂), otherNbr w hw ∈ A₀ := fun w hw ↦
    (hA₀_iff _).mpr ⟨G.otherNeighbor_ne (hw_spec w hw).2 (hw_spec w hw).1, fun hmem ↦
      hno2 w (otherNbr w hw) (G.otherNeighbor_adj (hw_spec w hw).2 (hw_spec w hw).1)
        ⟨(hw_spec w hw).2, (hw_spec _ hmem).2⟩⟩
  let N_other : Finset V := G.neighborFinset v \ N₂
  let N_even : Finset V := N_other.filter (fun u ↦ ¬ Odd (G.degree u))
  have hsub_nbr : N₂ ⊆ G.neighborFinset v := fun w hw ↦
    (G.mem_neighborFinset v w).mpr (hw_spec w hw).1.symm
  have hN_other_card : N_other.card + N₂.card = G.degree v := by
    rw [Finset.card_sdiff_of_subset hsub_nbr, G.card_neighborFinset_eq_degree]
    have hle : N₂.card ≤ G.degree v :=
      G.card_neighborFinset_eq_degree v ▸ Finset.card_le_card hsub_nbr
    omega
  let forb1 : Finset (Fin 5) := N_other.image c₀
  let forb2 : Finset (Fin 5) :=
    N_even.image (fun y ↦ SimpleGraph.oddColorWitness (G.neighborFinset y ∩ A₀) c₀ 0)
  let forb3 : Finset (Fin 5) := N₂.attach.image (fun w ↦ c₀ (otherNbr w.1 w.2))
  let forb : Finset (Fin 5) := forb1 ∪ forb2 ∪ forb3
  have hforb_lt : forb.card < 5 := by
    have h1 : forb1.card ≤ N_other.card := Finset.card_image_le
    have h2 : forb2.card ≤ N_even.card := Finset.card_image_le
    have h3 : forb3.card ≤ N₂.card := Finset.card_image_le.trans (by simp)
    have h12 : (forb1 ∪ forb2).card ≤ forb1.card + forb2.card := Finset.card_union_le _ _
    have hU : forb.card ≤ (forb1 ∪ forb2).card + forb3.card := Finset.card_union_le _ _
    change G.degree v + N_even.card < 5 at hlt
    omega
  obtain ⟨α, hα_not⟩ := exists_color_notMem_finset forb hforb_lt
  simp only [forb, forb1, forb2, forb3, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
    true_and, Subtype.exists, not_or, not_exists] at hα_not
  rcases hα_not with ⟨⟨hα_nbr, hα_wit⟩, hα_other⟩
  let c₁ := Function.update c₀ v α
  let A := insert v A₀
  have hv_not_A₀ : v ∉ A₀ := fun h ↦ ((hA₀_iff v).mp h).1 rfl
  have hc₁_A₀ : ∀ y ∈ A₀, c₁ y = c₀ y := fun y hy ↦
    Function.update_of_ne (fun h : y = v ↦ hv_not_A₀ (h ▸ hy)) α c₀
  have hmem_A_iff : ∀ z : V, z ∈ A ↔ z ∉ N₂ := fun z ↦ by
    simp only [A, Finset.mem_insert, hA₀_iff]
    exact ⟨fun h ↦ h.elim (fun hzv ↦ hzv ▸ hv_not_N₂) (fun h' ↦ h'.2),
      fun hz ↦ by_cases (fun hzv : z = v ↦ Or.inl hzv) (fun hzv ↦ Or.inr ⟨hzv, hz⟩)⟩
  refine oddColorable_of_extend_degTwo_list (by decide : 5 ≤ 5) N₂.toList A c₁
    N₂.nodup_toList ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun w hw ↦ (hmem_A_iff w).not.mpr (not_not.mpr (Finset.mem_toList.mp hw))
  · exact fun z ↦ if hz : z ∈ N₂ then Or.inr (Finset.mem_toList.mpr hz)
      else Or.inl ((hmem_A_iff z).mpr hz)
  · exact fun w hw ↦ (hw_spec w (Finset.mem_toList.mp hw)).2
  · intro w hw u hwu
    exact (hmem_A_iff u).mpr fun huN₂ ↦
      hno2 w u hwu ⟨(hw_spec w (Finset.mem_toList.mp hw)).2, (hw_spec u huN₂).2⟩
  · intro x hx y hy hxy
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
    have hwN₂ := Finset.mem_toList.mp hw
    have hN : G.neighborFinset w = {v, otherNbr w hwN₂} :=
      G.neighborFinset_eq_pair_otherNeighbor (hw_spec w hwN₂).2 (hw_spec w hwN₂).1
    have ha_mem : a ∈ ({v, otherNbr w hwN₂} : Finset V) := hN ▸ (G.mem_neighborFinset w a).mpr hwa
    have hb_mem : b ∈ ({v, otherNbr w hwN₂} : Finset V) := hN ▸ (G.mem_neighborFinset w b).mpr hwb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
    have hne_vo : c₁ v ≠ c₁ (otherNbr w hwN₂) := by
      rw [show c₁ v = α from Function.update_self _ _ _, hc₁_A₀ _ (hother_A₀ w hwN₂)]
      exact fun heq ↦ hα_other w hwN₂ heq.symm
    rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
    · exact absurd rfl hab
    · exact hne_vo
    · exact hne_vo.symm
    · exact absurd rfl hab
  · intro x hx hno
    rcases Finset.mem_insert.mp hx with rfl | hxA₀
    · rcases hodd_or_ne with hodd | ⟨w, hw⟩
      · exact Or.inl hodd
      · exact absurd (hw_spec w hw).1.symm (hno w (Finset.mem_toList.mpr hw))
    · by_cases hodd_x : Odd (G.degree x)
      · exact Or.inl hodd_x
      · refine Or.inr ?_
        by_cases hxv : G.Adj x v
        · have hx_even : x ∈ N_even := Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr
              ⟨(G.mem_neighborFinset v x).mpr hxv.symm, ((hA₀_iff x).mp hxA₀).2⟩, hodd_x⟩
          exact admitsOddColorOn_insert_of_adj_ne_witness hv_not_A₀ hxv
            (fun heq ↦ hα_wit x ⟨hx_even, heq.symm⟩)
        · exact admitsOddColorOn_insert_of_not_adj hv_not_A₀ α hxv (hadm_A₀ x hxA₀)

private lemma oddColorable_five_of_adj_deg_four_twoNeighborCount_three {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V}
    (hno2 : ∀ a b : V, G.Adj a b → ¬ (G.degree a = 2 ∧ G.degree b = 2))
    (hvw : G.Adj v w) (hdv : G.degree v = 4) (h2v : G.twoNeighborCount v = 3)
    (hdw : G.degree w = 4) (h2w : G.twoNeighborCount w = 3)
    (hsub : (G.induce (((insert v (insert w
      (G.twoNeighborFinset v ∪ G.twoNeighborFinset w)) : Finset V) : Set V)ᶜ)).OddColorable 5) :
    G.OddColorable 5 := by
  let L₂ : Finset V := G.twoNeighborFinset v ∪ G.twoNeighborFinset w
  let D : Finset V := insert v (insert w L₂)
  let A₀ : Finset V := Dᶜ
  obtain ⟨c₀, hprop_A₀, hadm_A₀⟩ := exists_partial_oddColoring_compl hsub
  have hvw_ne : v ≠ w := hvw.ne
  have hL₂_deg2 : ∀ z ∈ L₂, G.degree z = 2 := fun z hz ↦
    (Finset.mem_union.mp hz).elim
      (fun h ↦ (SimpleGraph.mem_twoNeighborFinset_iff.mp h).2)
      (fun h ↦ (SimpleGraph.mem_twoNeighborFinset_iff.mp h).2)
  have hv_not_L₂ : v ∉ L₂ := fun h ↦ by have := hL₂_deg2 v h; omega
  have hw_not_L₂ : w ∉ L₂ := fun h ↦ by have := hL₂_deg2 w h; omega
  have hNv_eq : G.neighborFinset v = insert w (G.twoNeighborFinset v) := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · exact (Finset.mem_insert.mp hz).elim (fun h ↦ (G.mem_neighborFinset v z).mpr (h ▸ hvw))
        (fun h ↦ (G.mem_neighborFinset v z).mpr (SimpleGraph.mem_twoNeighborFinset_iff.mp h).1)
    · rw [Finset.card_insert_of_notMem (fun h ↦ hw_not_L₂ (Finset.mem_union_left _ h)),
        G.card_neighborFinset_eq_degree, hdv, ← G.twoNeighborCount_def, h2v]
  have hNw_eq : G.neighborFinset w = insert v (G.twoNeighborFinset w) := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · exact (Finset.mem_insert.mp hz).elim
        (fun h ↦ (G.mem_neighborFinset w z).mpr (h ▸ hvw.symm))
        (fun h ↦ (G.mem_neighborFinset w z).mpr (SimpleGraph.mem_twoNeighborFinset_iff.mp h).1)
    · rw [Finset.card_insert_of_notMem (fun h ↦ hv_not_L₂ (Finset.mem_union_right _ h)),
        G.card_neighborFinset_eq_degree, hdw, ← G.twoNeighborCount_def, h2w]
  have hA₀_iff : ∀ z : V, z ∈ A₀ ↔ z ≠ v ∧ z ≠ w ∧ z ∉ L₂ := fun z ↦ by simp [A₀, D]
  have hv_no_A₀ : ∀ z ∈ A₀, ¬ G.Adj v z := fun z hz hvz ↦ by
    rcases Finset.mem_insert.mp (hNv_eq ▸ (G.mem_neighborFinset v z).mpr hvz) with rfl | hz2
    · exact ((hA₀_iff z).mp hz).2.1 rfl
    · exact ((hA₀_iff z).mp hz).2.2 (Finset.mem_union_left _ hz2)
  have hw_no_A₀ : ∀ z ∈ A₀, ¬ G.Adj w z := fun z hz hwz ↦ by
    rcases Finset.mem_insert.mp (hNw_eq ▸ (G.mem_neighborFinset w z).mpr hwz) with rfl | hz2
    · exact ((hA₀_iff z).mp hz).1 rfl
    · exact ((hA₀_iff z).mp hz).2.2 (Finset.mem_union_right _ hz2)
  have hv_not_A₀ : v ∉ A₀ := fun h ↦ ((hA₀_iff v).mp h).1 rfl
  let L_v' : Finset V := G.twoNeighborFinset v \ G.twoNeighborFinset w
  let L_w' : Finset V := G.twoNeighborFinset w \ G.twoNeighborFinset v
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
    exact (hA₀_iff _).mpr ⟨G.otherNeighbor_ne (hz_v'_spec z hz).2.1 (hz_v'_spec z hz).1,
      fun heq ↦ (hz_v'_spec z hz).2.2 (heq ▸ hadj),
      fun hmem ↦ hno2 z (otherV z hz) hadj ⟨(hz_v'_spec z hz).2.1, hL₂_deg2 _ hmem⟩⟩
  have hotherW_A₀ : ∀ z (hz : z ∈ L_w'), otherW z hz ∈ A₀ := fun z hz ↦ by
    have hadj := G.otherNeighbor_adj (hz_w'_spec z hz).2.1 (hz_w'_spec z hz).1
    exact (hA₀_iff _).mpr ⟨fun heq ↦ (hz_w'_spec z hz).2.2 (heq ▸ hadj),
      G.otherNeighbor_ne (hz_w'_spec z hz).2.1 (hz_w'_spec z hz).1,
      fun hmem ↦ hno2 z (otherW z hz) hadj ⟨(hz_w'_spec z hz).2.1, hL₂_deg2 _ hmem⟩⟩
  let forbV : Finset (Fin 5) := L_v'.attach.image (fun z ↦ c₀ (otherV z.1 z.2))
  have hforbV_lt : forbV.card < 5 := by
    have hle : forbV.card ≤ (G.twoNeighborFinset v).card :=
      Finset.card_image_le.trans ((by simp : L_v'.attach.card ≤ L_v'.card).trans
        (Finset.card_le_card Finset.sdiff_subset))
    rw [← G.twoNeighborCount_def, h2v] at hle; omega
  obtain ⟨α, hα_not⟩ := exists_color_notMem_finset forbV hforbV_lt
  simp only [forbV, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    not_exists] at hα_not
  let c₁ := Function.update c₀ v α
  let A₁ := insert v A₀
  have hc₁_A₀ : ∀ y ∈ A₀, c₁ y = c₀ y := fun y hy ↦
    Function.update_of_ne (fun h : y = v ↦ hv_not_A₀ (h ▸ hy)) α c₀
  have hw_not_A₁ : w ∉ A₁ := by
    simp only [A₁, Finset.mem_insert, hA₀_iff, not_or]
    exact ⟨hvw_ne.symm, fun h ↦ h.2.1 rfl⟩
  let forbW : Finset (Fin 5) := insert α (L_w'.attach.image (fun z ↦ c₁ (otherW z.1 z.2)))
  have hforbW_lt : forbW.card < 5 := by
    have hle1 : forbW.card ≤ 1 + (L_w'.attach.image (fun z ↦ c₁ (otherW z.1 z.2))).card := by
      simpa [Nat.add_comm] using Finset.card_insert_le α _
    have hle2 : (L_w'.attach.image (fun z ↦ c₁ (otherW z.1 z.2))).card ≤
        (G.twoNeighborFinset w).card :=
      Finset.card_image_le.trans ((by simp : L_w'.attach.card ≤ L_w'.card).trans
        (Finset.card_le_card Finset.sdiff_subset))
    rw [← G.twoNeighborCount_def, h2w] at hle2; omega
  obtain ⟨β, hβ_not⟩ := exists_color_notMem_finset forbW hforbW_lt
  simp only [forbW, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists, not_or, not_exists] at hβ_not
  rcases hβ_not with ⟨hβα, hβ_other⟩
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
    refine ⟨fun h ↦ ?_, fun hz ↦ ?_⟩
    · rcases h with rfl | rfl | hz
      · exact hw_not_L₂
      · exact hv_not_L₂
      · exact hz.2.2
    · by_cases hzw : z = w
      · exact Or.inl hzw
      · exact if hzv : z = v then Or.inr (Or.inl hzv) else Or.inr (Or.inr ⟨hzv, hzw, hz⟩)
  refine oddColorable_of_extend_degTwo_list (by decide : 5 ≤ 5) L₂.toList A₂ c₂
    L₂.nodup_toList ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun z hz ↦ (hmem_A₂_iff z).not.mpr (not_not.mpr (Finset.mem_toList.mp hz))
  · exact fun z ↦ if hz : z ∈ L₂ then Or.inr (Finset.mem_toList.mpr hz)
      else Or.inl ((hmem_A₂_iff z).mpr hz)
  · exact fun z hz ↦ hL₂_deg2 z (Finset.mem_toList.mp hz)
  · intro z hz u hzu
    exact (hmem_A₂_iff u).mpr fun huL₂ ↦
      hno2 z u hzu ⟨hL₂_deg2 z (Finset.mem_toList.mp hz), hL₂_deg2 u huL₂⟩
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxA₁ <;>
      rcases Finset.mem_insert.mp hy with rfl | hyA₁
    · exact absurd rfl hxy.ne
    · rcases Finset.mem_insert.mp hyA₁ with rfl | hyA₀
      · rw [hc₂_w, hc₂_v]; exact hβα
      · exact absurd hxy (hw_no_A₀ y hyA₀)
    · rcases Finset.mem_insert.mp hxA₁ with rfl | hxA₀
      · rw [hc₂_v, hc₂_w]; exact Ne.symm hβα
      · exact absurd hxy.symm (hw_no_A₀ x hxA₀)
    · rcases Finset.mem_insert.mp hxA₁ with rfl | hxA₀ <;>
        rcases Finset.mem_insert.mp hyA₁ with rfl | hyA₀
      · exact absurd rfl hxy.ne
      · exact absurd hxy (hv_no_A₀ y hyA₀)
      · exact absurd hxy.symm (hv_no_A₀ x hxA₀)
      · rw [hc₂_A₀ x hxA₀, hc₂_A₀ y hyA₀]
        exact hprop_A₀ x hxA₀ y hyA₀ hxy
  · intro z hz a b hza hzb hab
    have hzL₂ := Finset.mem_toList.mp hz
    by_cases hzv : z ∈ G.twoNeighborFinset v
    · by_cases hzw : z ∈ G.twoNeighborFinset w
      · have hN := G.neighborFinset_eq_pair_of_degree_two
          (SimpleGraph.mem_twoNeighborFinset_iff.mp hzv).2
          (SimpleGraph.mem_twoNeighborFinset_iff.mp hzv).1.symm
          (SimpleGraph.mem_twoNeighborFinset_iff.mp hzw).1.symm hvw_ne
        have ha_mem : a ∈ ({v, w} : Finset V) := hN ▸ (G.mem_neighborFinset z a).mpr hza
        have hb_mem : b ∈ ({v, w} : Finset V) := hN ▸ (G.mem_neighborFinset z b).mpr hzb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
        rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
        · exact absurd rfl hab
        · rw [hc₂_v, hc₂_w]; exact Ne.symm hβα
        · rw [hc₂_w, hc₂_v]; exact hβα
        · exact absurd rfl hab
      · have hz' : z ∈ L_v' := Finset.mem_sdiff.mpr ⟨hzv, hzw⟩
        have hN := G.neighborFinset_eq_pair_otherNeighbor
          (hz_v'_spec z hz').2.1 (hz_v'_spec z hz').1
        have ha_mem : a ∈ ({v, otherV z hz'} : Finset V) :=
          hN ▸ (G.mem_neighborFinset z a).mpr hza
        have hb_mem : b ∈ ({v, otherV z hz'} : Finset V) :=
          hN ▸ (G.mem_neighborFinset z b).mpr hzb
        have hne_c : c₂ v ≠ c₂ (otherV z hz') := by
          rw [hc₂_v, hc₂_A₀ _ (hotherV_A₀ z hz')]
          exact fun heq ↦ hα_not z hz' heq.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
        rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
        · exact absurd rfl hab
        · exact hne_c
        · exact hne_c.symm
        · exact absurd rfl hab
    · have hz' : z ∈ L_w' :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hzL₂).resolve_left hzv, hzv⟩
      have hN := G.neighborFinset_eq_pair_otherNeighbor
        (hz_w'_spec z hz').2.1 (hz_w'_spec z hz').1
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
    rcases Finset.mem_insert.mp hx with rfl | hxA₁
    · exfalso
      obtain ⟨z, hz⟩ := Finset.card_pos.mp
        (by rw [← G.twoNeighborCount_def, h2w]; decide : 0 < (G.twoNeighborFinset x).card)
      exact hno z (Finset.mem_toList.mpr (Finset.mem_union_right _ hz))
        (SimpleGraph.mem_twoNeighborFinset_iff.mp hz).1
    · rcases Finset.mem_insert.mp hxA₁ with rfl | hxA₀
      · exfalso
        obtain ⟨z, hz⟩ := Finset.card_pos.mp
          (by rw [← G.twoNeighborCount_def, h2v]; decide : 0 < (G.twoNeighborFinset x).card)
        exact hno z (Finset.mem_toList.mpr (Finset.mem_union_left _ hz))
          (SimpleGraph.mem_twoNeighborFinset_iff.mp hz).1
      · exact Or.inr (admitsOddColorOn_insert_of_not_adj hw_not_A₁ β
          (fun h ↦ hw_no_A₀ x hxA₀ h.symm)
          (admitsOddColorOn_insert_of_not_adj hv_not_A₀ α
            (fun h ↦ hv_no_A₀ x hxA₀ h.symm) (hadm_A₀ x hxA₀)))

/-- Any finite simple graph `G` that is not odd-`5`-colorable and whose strictly smaller induced
subgraphs are all odd-`5`-colorable satisfies `HasFiveColorMinimalStructure G`. -/
theorem hasFiveColorMinimalStructure_of_minimal {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hnot : ¬ G.OddColorable 5)
    (hmin : ∀ (S : Set V) [Fintype S],
      Fintype.card S < Fintype.card V → (G.induce S).OddColorable 5) :
    HasFiveColorMinimalStructure G := by
  classical
  have hge2 : ∀ v : V, 2 ≤ G.degree v := by
    intro v
    by_contra! hlt
    have hsub := hmin ({v}ᶜ : Set V) (card_compl_singleton_lt v)
    interval_cases hd : G.degree v
    · exact hnot (oddColorable_of_induce_compl_singleton_deg_zero (by decide) hd hsub)
    · exact hnot (oddColorable_of_induce_compl_singleton_deg_one (by decide) hd hsub)
  have hno2 : ∀ u v : V, G.Adj u v → ¬ (G.degree u = 2 ∧ G.degree v = 2) := by
    rintro u v huv ⟨hdu, hdv⟩
    have hsub := hmin ((({u, v} : Finset V) : Set V)ᶜ)
      (card_induce_compl_lt (Finset.insert_nonempty u {v}))
    exact hnot (oddColorable_of_induce_compl_pair_adj_deg_two (by decide) huv hdu hdv hsub)
  have hd3 : ∀ v : V, G.degree v = 3 →
      #((G.neighborFinset v).filter (fun u ↦ G.degree u ≤ 3)) ≤ 1 := by
    intro v hdv
    set F₃ := (G.neighborFinset v).filter (fun u ↦ G.degree u ≤ 3)
    by_contra! hge2_f
    let N_even :=
      (G.neighborFinset v \ G.twoNeighborFinset v).filter (fun u ↦ ¬ Odd (G.degree u))
    have hdisj : Disjoint N_even F₃ := by
      refine Finset.disjoint_left.mpr fun u huE huF ↦ ?_
      obtain ⟨hu_sd, hu_nodd⟩ := Finset.mem_filter.mp huE
      obtain ⟨_, hu_not2⟩ := Finset.mem_sdiff.mp hu_sd
      obtain ⟨hu_nbr, hu_le3⟩ := Finset.mem_filter.mp huF
      have hu_ge2 := hge2 u
      have hu_ne2 : G.degree u ≠ 2 := fun h2 ↦
        hu_not2 (SimpleGraph.mem_twoNeighborFinset_iff.mpr
          ⟨(G.mem_neighborFinset v u).mp hu_nbr, h2⟩)
      have hu3 : G.degree u = 3 := by omega
      exact hu_nodd (hu3 ▸ ⟨1, rfl⟩)
    have hsub_u : N_even ∪ F₃ ⊆ G.neighborFinset v :=
      Finset.union_subset
        ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
        (Finset.filter_subset _ _)
    have hcard_le : N_even.card + F₃.card ≤ 3 := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hdv, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub_u
    have hlt5 : G.degree v + N_even.card < 5 := by
      change 2 ≤ F₃.card at hge2_f
      omega
    have hsub_star := hmin (((insert v (G.twoNeighborFinset v) : Finset V) : Set V)ᶜ)
      (card_induce_compl_lt (Finset.insert_nonempty v _))
    exact hnot (oddColorable_five_of_induce_compl_star_deg_two hno2
      (Or.inl (hdv ▸ ⟨1, rfl⟩)) hlt5 hsub_star)
  have hd4_ex : ∀ v : V, G.degree v = 4 → 1 ≤ G.twoNeighborCount v →
      ∃ u : V, G.Adj v u ∧ 4 ≤ G.degree u := by
    intro v hdv h2cnt
    by_contra! hall_le3
    have hne : (G.twoNeighborFinset v).Nonempty :=
      Finset.card_pos.mp (by rw [← G.twoNeighborCount_def]; omega)
    have hempty :
        ((G.neighborFinset v \ G.twoNeighborFinset v).filter (fun u ↦ ¬ Odd (G.degree u))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨hu_sd, hu_nodd⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu_nbr, hu_not2⟩ := Finset.mem_sdiff.mp hu_sd
      have huv : G.Adj v u := (G.mem_neighborFinset v u).mp hu_nbr
      have hu_ge2 := hge2 u
      have hu_lt4 := hall_le3 u huv
      have hu_ne2 : G.degree u ≠ 2 := fun h2 ↦
        hu_not2 (SimpleGraph.mem_twoNeighborFinset_iff.mpr ⟨huv, h2⟩)
      have hu3 : G.degree u = 3 := by omega
      exact hu_nodd (hu3 ▸ ⟨1, rfl⟩)
    have hsub_star := hmin (((insert v (G.twoNeighborFinset v) : Finset V) : Set V)ᶜ)
      (card_induce_compl_lt (Finset.insert_nonempty v _))
    exact hnot (oddColorable_five_of_induce_compl_star_deg_two hno2 (Or.inr hne)
      (by rw [hempty, Finset.card_empty, hdv]; decide) hsub_star)
  have hd4_le3 : ∀ v : V, G.degree v = 4 → G.twoNeighborCount v ≤ 3 := by
    intro v hdv
    by_contra! hge4
    obtain ⟨u, huv, hu4⟩ := hd4_ex v hdv (by omega)
    have hu_not2 : u ∉ G.twoNeighborFinset v := fun h ↦ by
      have := (SimpleGraph.mem_twoNeighborFinset_iff.mp h).2; omega
    have hsub_s : insert u (G.twoNeighborFinset v) ⊆ G.neighborFinset v := fun z hz ↦
      (Finset.mem_insert.mp hz).elim (fun h ↦ (G.mem_neighborFinset v z).mpr (h ▸ huv))
        (fun h ↦ (G.mem_neighborFinset v z).mpr (SimpleGraph.mem_twoNeighborFinset_iff.mp h).1)
    have hle := Finset.card_le_card hsub_s
    rw [Finset.card_insert_of_notMem hu_not2, G.card_neighborFinset_eq_degree, hdv,
      ← G.twoNeighborCount_def] at hle
    omega
  have hno44 : ∀ u v : V, G.Adj u v →
      ¬ (G.degree u = 4 ∧ G.twoNeighborCount u = 3 ∧
        G.degree v = 4 ∧ G.twoNeighborCount v = 3) := by
    rintro u v huv ⟨hdu, h2u, hdv, h2v⟩
    have hsub := hmin (((insert u (insert v
        (G.twoNeighborFinset u ∪ G.twoNeighborFinset v)) : Finset V) : Set V)ᶜ)
      (card_induce_compl_lt (Finset.insert_nonempty u _))
    exact hnot (oddColorable_five_of_adj_deg_four_twoNeighborCount_three
      hno2 huv hdu h2u hdv h2v hsub)
  exact hasFiveColorMinimalStructure_iff.mpr ⟨hge2, hno2, hd3, hd4_le3, hd4_ex, hno44⟩

end MinimalStructure

/-! ### 2. Discharging Rules `(R1)` and `(R2)` -/

section Discharging

/-- Predicate characterizing vertices that receive charge `1 / 7` from each neighbor of degree at
least `3` under the second discharging rule: `3`-vertices with at least one `2`-neighbor and
`4`-vertices with three `2`-neighbors. -/
def IsR2Receiver {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Prop :=
  (G.degree v = 3 ∧ 1 ≤ G.twoNeighborCount v) ∨ (G.degree v = 4 ∧ G.twoNeighborCount v = 3)

lemma isR2Receiver_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    IsR2Receiver G v =
      ((G.degree v = 3 ∧ 1 ≤ G.twoNeighborCount v) ∨
        (G.degree v = 4 ∧ G.twoNeighborCount v = 3)) := by
  unfold IsR2Receiver; rfl

@[simp]
theorem isR2Receiver_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} :
    IsR2Receiver G v ↔
      (G.degree v = 3 ∧ 1 ≤ G.twoNeighborCount v) ∨
        (G.degree v = 4 ∧ G.twoNeighborCount v = 3) := by
  rw [isR2Receiver_def]

/-- Decidability of `IsR2Receiver G v`. -/
instance instDecidableIsR2Receiver {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : Decidable (IsR2Receiver G v) := by
  rw [isR2Receiver_def]
  infer_instance

/-- Directed charge sent from vertex `x` to vertex `y` for the odd `5`-coloring discharging
argument: `3 / 7` if `x` and `y` are adjacent and `y` has degree `2`, `1 / 7` if `x` and `y` are
adjacent with `G.degree y ≠ 2`, `IsR2Receiver G y`, and `3 ≤ G.degree x`, and `0` otherwise. -/
noncomputable def fiveColorSend {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) : ℝ :=
  if G.Adj x y then
    if G.degree y = 2 then (3 / 7 : ℝ)
    else if IsR2Receiver G y ∧ 3 ≤ G.degree x then (1 / 7 : ℝ)
    else 0
  else 0

lemma fiveColorSend_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) :
    fiveColorSend G x y =
      if G.Adj x y then
        if G.degree y = 2 then (3 / 7 : ℝ)
        else if IsR2Receiver G y ∧ 3 ≤ G.degree x then (1 / 7 : ℝ)
        else 0
      else 0 := by
  unfold fiveColorSend; rfl

/-- Final charge of vertex `v` after starting with initial charge `G.degree v` and applying
`fiveColorSend` across all pairs of vertices. -/
noncomputable def finalChargeFive {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : ℝ :=
  (G.degree v : ℝ) + (∑ u : V, fiveColorSend G u v) - (∑ u : V, fiveColorSend G v u)

lemma finalChargeFive_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    finalChargeFive G v =
      (G.degree v : ℝ) + (∑ u : V, fiveColorSend G u v) - (∑ u : V, fiveColorSend G v u) := by
  unfold finalChargeFive; rfl

/-- Conservation of total charge: the sum of `finalChargeFive G v` over all vertices equals the
sum of vertex degrees. -/
theorem sum_finalChargeFive_eq_sum_degrees {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ v : V, finalChargeFive G v) = ∑ v : V, (G.degree v : ℝ) := by
  simp only [finalChargeFive_def, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun v u ↦ fiveColorSend G u v)]
  linarith

private lemma fiveColorSend_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) : 0 ≤ fiveColorSend G x y := by
  rw [fiveColorSend_def]; split_ifs <;> norm_num

private lemma fiveColorSend_le_three_div_seven {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) : fiveColorSend G x y ≤ 3 / 7 := by
  rw [fiveColorSend_def]; split_ifs <;> norm_num

private lemma fiveColorSend_le_one_div_seven_of_ne_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) {y : V} (hy : G.degree y ≠ 2) : fiveColorSend G x y ≤ 1 / 7 := by
  rw [fiveColorSend_def]
  simp only [hy, ↓reduceIte]
  split_ifs <;> norm_num

private lemma fiveColorSend_eq_zero_of_not_r2 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) {y : V} (hy : G.degree y ≠ 2) (hr2 : ¬ IsR2Receiver G y) :
    fiveColorSend G x y = 0 := by
  rw [fiveColorSend_def]
  simp only [hy, hr2, false_and, ↓reduceIte, ite_self]

private lemma fiveColorSend_eq_one_div_seven_of_r2 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y) (hy : G.degree y ≠ 2)
    (hr2 : IsR2Receiver G y) (hx : 3 ≤ G.degree x) : fiveColorSend G x y = 1 / 7 := by
  rw [fiveColorSend_def]
  simp only [hxy, hy, hr2, hx, and_self, ↓reduceIte]

private lemma sum_fiveColorSend_in {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (∑ u : V, fiveColorSend G u v) = ∑ u ∈ G.neighborFinset v, fiveColorSend G u v := by
  refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_).symm
  have hnadj : ¬ G.Adj u v := fun h ↦ hu ((G.mem_neighborFinset v u).mpr h.symm)
  rw [fiveColorSend_def]; simp [hnadj]

private lemma sum_fiveColorSend_out {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (∑ u : V, fiveColorSend G v u) = ∑ u ∈ G.neighborFinset v, fiveColorSend G v u := by
  refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_).symm
  have hnadj : ¬ G.Adj v u := fun h ↦ hu ((G.mem_neighborFinset v u).mpr h)
  rw [fiveColorSend_def]; simp [hnadj]

private lemma not_isR2Receiver_of_adj_deg_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hmin : HasFiveColorMinimalStructure G) {v u : V}
    (hvu : G.Adj v u) (hv3 : G.degree v = 3) : ¬ IsR2Receiver G u := by
  classical
  rcases hasFiveColorMinimalStructure_iff.mp hmin with ⟨_, _, hd3, _, hd4_ex, _⟩
  rw [isR2Receiver_iff]
  rintro (⟨hu3, h2u⟩ | ⟨hu4, h2u⟩)
  · obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (by rw [← G.twoNeighborCount_def]; omega : 0 < (G.twoNeighborFinset u).card)
    obtain ⟨huw, hw2⟩ := SimpleGraph.mem_twoNeighborFinset_iff.mp hw
    have hvw_ne : v ≠ w := fun h ↦ by rw [h, hw2] at hv3; omega
    have hsub : ({v, w} : Finset V) ⊆
        (G.neighborFinset u).filter (fun z ↦ G.degree z ≤ 3) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzw
      · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u z).mpr hvu.symm, by omega⟩
      · rw [Finset.mem_singleton.mp hzw]
        exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u w).mpr huw, by omega⟩
    have hle1 := hd3 u hu3
    have hge2 := (Finset.card_pair hvw_ne) ▸ Finset.card_le_card hsub
    omega
  · obtain ⟨z, huz, hz4⟩ := hd4_ex u hu4 (by omega)
    have hvz_ne : v ≠ z := fun h ↦ by rw [h] at hv3; omega
    have hv_not2 : v ∉ G.twoNeighborFinset u := fun h ↦ by
      have := (SimpleGraph.mem_twoNeighborFinset_iff.mp h).2; omega
    have hz_not2 : z ∉ G.twoNeighborFinset u := fun h ↦ by
      have := (SimpleGraph.mem_twoNeighborFinset_iff.mp h).2; omega
    have hsub : insert v (insert z (G.twoNeighborFinset u)) ⊆ G.neighborFinset u := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (G.mem_neighborFinset u x).mpr hvu.symm
      · rcases Finset.mem_insert.mp hx' with rfl | hx2
        · exact (G.mem_neighborFinset u x).mpr huz
        · exact (G.mem_neighborFinset u x).mpr (SimpleGraph.mem_twoNeighborFinset_iff.mp hx2).1
    have hle := Finset.card_le_card hsub
    have hv_not_ins : v ∉ insert z (G.twoNeighborFinset u) := by simp [hvz_ne, hv_not2]
    rw [Finset.card_insert_of_notMem hv_not_ins, Finset.card_insert_of_notMem hz_not2,
      G.card_neighborFinset_eq_degree, hu4, ← G.twoNeighborCount_def, h2u] at hle
    omega

/-- Pointwise final-charge lower bound: in any graph `G` satisfying `HasFiveColorMinimalStructure`,
every vertex finishes with charge at least `20 / 7`. -/
theorem twenty_div_seven_le_finalChargeFive {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hmin : HasFiveColorMinimalStructure G) (v : V) :
    (20 / 7 : ℝ) ≤ finalChargeFive G v := by
  classical
  rcases hasFiveColorMinimalStructure_iff.mp hmin with ⟨hge2, hno2, hd3, hd4_le3, hd4_ex, hno44⟩
  rw [finalChargeFive_def, sum_fiveColorSend_in, sum_fiveColorSend_out]
  have hsub2 : G.twoNeighborFinset v ⊆ G.neighborFinset v := fun u hu ↦
    (G.mem_neighborFinset v u).mpr (SimpleGraph.mem_twoNeighborFinset_iff.mp hu).1
  have hout_split : (∑ u ∈ G.neighborFinset v, fiveColorSend G v u) =
      (∑ u ∈ G.neighborFinset v \ G.twoNeighborFinset v, fiveColorSend G v u) +
        (G.twoNeighborCount v : ℝ) * (3 / 7) := by
    rw [← Finset.sum_sdiff hsub2]
    congr 1
    have heq : ∀ u ∈ G.twoNeighborFinset v, fiveColorSend G v u = 3 / 7 := fun u hu ↦ by
      obtain ⟨hvu, hu2⟩ := SimpleGraph.mem_twoNeighborFinset_iff.mp hu
      rw [fiveColorSend_def]; simp [hvu, hu2]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, ← G.twoNeighborCount_def]
  have hin_nonneg : 0 ≤ ∑ u ∈ G.neighborFinset v, fiveColorSend G u v :=
    Finset.sum_nonneg fun u _ ↦ fiveColorSend_nonneg G u v
  have hdv2 := hge2 v
  by_cases hv2 : G.degree v = 2
  · have hin_eq : (∑ u ∈ G.neighborFinset v, fiveColorSend G u v) = 6 / 7 := by
      have heq : ∀ u ∈ G.neighborFinset v, fiveColorSend G u v = 3 / 7 := fun u hu ↦ by
        have huv : G.Adj u v := ((G.mem_neighborFinset v u).mp hu).symm
        rw [fiveColorSend_def]; simp [huv, hv2]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, G.card_neighborFinset_eq_degree, hv2]
      norm_num
    have hout_eq : (∑ u ∈ G.neighborFinset v, fiveColorSend G v u) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
      have hu_ne2 : G.degree u ≠ 2 := fun hu2 ↦ hno2 v u hvu ⟨hv2, hu2⟩
      rw [fiveColorSend_def]; simp [hvu, hu_ne2, hv2]
    rw [hv2, hin_eq, hout_eq]; norm_num
  · by_cases hv3 : G.degree v = 3
    · have hout_rest :
          (∑ u ∈ G.neighborFinset v \ G.twoNeighborFinset v, fiveColorSend G v u) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        obtain ⟨hu_nbr, hu_not2⟩ := Finset.mem_sdiff.mp hu
        have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu_nbr
        have hu_ne2 : G.degree u ≠ 2 := fun hu2 ↦
          hu_not2 (SimpleGraph.mem_twoNeighborFinset_iff.mpr ⟨hvu, hu2⟩)
        exact fiveColorSend_eq_zero_of_not_r2 G v hu_ne2
          (not_isR2Receiver_of_adj_deg_three hmin hvu hv3)
      have h2le1 : G.twoNeighborCount v ≤ 1 := by
        rw [G.twoNeighborCount_def]
        refine (Finset.card_le_card (fun u hu ↦ ?_)).trans (hd3 v hv3)
        obtain ⟨hvu, hu2⟩ := SimpleGraph.mem_twoNeighborFinset_iff.mp hu
        exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr hvu, by omega⟩
      interval_cases h2c : G.twoNeighborCount v
      · rw [hout_split, hout_rest, hv3]; norm_num; linarith
      · have hin_ge : (2 / 7 : ℝ) ≤ ∑ u ∈ G.neighborFinset v, fiveColorSend G u v := by
          have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.sdiff_subset (s := G.neighborFinset v) (t := G.twoNeighborFinset v))
            (fun u _ _ ↦ fiveColorSend_nonneg G u v)
          have heq : ∀ u ∈ G.neighborFinset v \ G.twoNeighborFinset v,
              fiveColorSend G u v = 1 / 7 := fun u hu ↦ by
            obtain ⟨hu_nbr, _⟩ := Finset.mem_sdiff.mp hu
            have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu_nbr
            have hu_ne2 : G.degree u ≠ 2 := fun hu2 ↦
              (Finset.mem_sdiff.mp hu).2 (SimpleGraph.mem_twoNeighborFinset_iff.mpr ⟨hvu, hu2⟩)
            exact fiveColorSend_eq_one_div_seven_of_r2 G hvu.symm (by omega)
              (isR2Receiver_iff.mpr (Or.inl ⟨hv3, by omega⟩)) (by have := hge2 u; omega)
          have hcard : #(G.neighborFinset v \ G.twoNeighborFinset v) = 2 := by
            rw [Finset.card_sdiff_of_subset hsub2, G.card_neighborFinset_eq_degree, hv3,
              ← G.twoNeighborCount_def, h2c]
          rw [Finset.sum_congr rfl heq, Finset.sum_const, hcard] at hle_sum
          norm_num at hle_sum; exact hle_sum
        rw [hout_split, hout_rest, hv3]; norm_num; linarith
    · by_cases hv4 : G.degree v = 4
      · have h2le3 := hd4_le3 v hv4
        by_cases h2le2 : G.twoNeighborCount v ≤ 2
        · have hout_rest :
              (∑ u ∈ G.neighborFinset v \ G.twoNeighborFinset v, fiveColorSend G v u) ≤
                ((4 - G.twoNeighborCount v : ℕ) : ℝ) * (1 / 7) := by
            have hle := Finset.sum_le_sum fun u
                (hu : u ∈ G.neighborFinset v \ G.twoNeighborFinset v) ↦ by
              obtain ⟨hu_nbr, hu_not2⟩ := Finset.mem_sdiff.mp hu
              have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu_nbr
              exact fiveColorSend_le_one_div_seven_of_ne_two G v fun hu2 ↦
                hu_not2 (SimpleGraph.mem_twoNeighborFinset_iff.mpr ⟨hvu, hu2⟩)
            have hcard : #(G.neighborFinset v \ G.twoNeighborFinset v) =
                4 - G.twoNeighborCount v := by
              rw [Finset.card_sdiff_of_subset hsub2, G.card_neighborFinset_eq_degree, hv4,
                ← G.twoNeighborCount_def]
            simpa [Finset.sum_const, nsmul_eq_mul, hcard] using hle
          rw [hout_split, hv4]
          rw [Nat.cast_sub (by omega : G.twoNeighborCount v ≤ 4), Nat.cast_ofNat] at hout_rest
          have h2c_real : (G.twoNeighborCount v : ℝ) ≤ 2 := by exact_mod_cast h2le2
          linarith
        · have h2eq3 : G.twoNeighborCount v = 3 := by omega
          obtain ⟨w, hvw, hw4⟩ := hd4_ex v hv4 (by omega)
          have hw_not2 : w ∉ G.twoNeighborFinset v := fun h ↦ by
            have := (SimpleGraph.mem_twoNeighborFinset_iff.mp h).2; omega
          have hsdiff_eq : G.neighborFinset v \ G.twoNeighborFinset v = {w} := by
            refine (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
              (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v w).mpr hvw, hw_not2⟩)) ?_).symm
            rw [Finset.card_sdiff_of_subset hsub2, G.card_neighborFinset_eq_degree, hv4,
              ← G.twoNeighborCount_def, h2eq3, Finset.card_singleton]
          have hout_w : fiveColorSend G v w = 0 := by
            refine fiveColorSend_eq_zero_of_not_r2 G v (by omega) ?_
            rw [isR2Receiver_iff]
            rintro (⟨hw3, _⟩ | ⟨hw_eq4, hw2_3⟩)
            · omega
            · exact hno44 v w hvw ⟨hv4, h2eq3, hw_eq4, hw2_3⟩
          have hin_ge : (1 / 7 : ℝ) ≤ ∑ u ∈ G.neighborFinset v, fiveColorSend G u v := by
            have hle := Finset.single_le_sum (fun u _ ↦ fiveColorSend_nonneg G u v)
              ((G.mem_neighborFinset v w).mpr hvw)
            have hsend : fiveColorSend G w v = 1 / 7 :=
              fiveColorSend_eq_one_div_seven_of_r2 G hvw.symm (by omega)
                (isR2Receiver_iff.mpr (Or.inr ⟨hv4, h2eq3⟩)) (by omega)
            linarith
          rw [hout_split, hsdiff_eq, Finset.sum_singleton, hout_w, h2eq3, hv4]
          norm_num; linarith
      · have hv_ge5 : (5 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast (by omega : 5 ≤ G.degree v)
        have hout_le : (∑ u ∈ G.neighborFinset v, fiveColorSend G v u) ≤
            (G.degree v : ℝ) * (3 / 7) := by
          have hle := Finset.sum_le_sum fun u (_ : u ∈ G.neighborFinset v) ↦
            fiveColorSend_le_three_div_seven G v u
          simpa [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree] using hle
        linarith

end Discharging

/-! ### 3. Odd 5-Coloring Bound, Planar Girth 7, Sharpness, and Extremal Value -/

section MainResults

private lemma oddColorable_five_of_maxAverageDegree_lt_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V},
      Fintype.card V = n → G.maxAverageDegree < 20 / 7 → G.OddColorable 5 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hmad
    cases isEmpty_or_nonempty V
    · exact SimpleGraph.oddColorable_of_isEmpty G 5
    · classical
      by_contra hnot
      have hmin : HasFiveColorMinimalStructure G :=
        hasFiveColorMinimalStructure_of_minimal hnot fun S _ hlt ↦
          ih (Fintype.card S) (hcard ▸ hlt) rfl
            ((SimpleGraph.maxAverageDegree_induce_le G S).trans_lt hmad)
      have hle_sum : (∑ v : V, finalChargeFive G v) ≤
          G.maxAverageDegree * (Fintype.card V : ℝ) := by
        rw [sum_finalChargeFive_eq_sum_degrees G]
        exact G.sum_degrees_le_maxAverageDegree_mul_card
      obtain ⟨v, hv⟩ := exists_le_of_sum_le_mul_card hle_sum
      have hge := twenty_div_seven_le_finalChargeFive hmin v
      linarith

/-- Every finite simple graph `G` with `G.maxAverageDegree < 20 / 7` satisfies
`G.oddChromaticNumber ≤ 5`. -/
theorem oddChromaticNumber_le_five_of_maxAverageDegree_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hmad : G.maxAverageDegree < 20 / 7) : G.oddChromaticNumber ≤ 5 :=
  SimpleGraph.oddChromaticNumber_le
    (oddColorable_five_of_maxAverageDegree_lt_aux (Fintype.card V) rfl hmad)

/-- Planar girth-`7` corollary (extended girth): every finite topologically planar simple graph
with `(7 : ℕ∞) ≤ G.egirth` has odd chromatic number at most `5`. -/
theorem IsTopologicallyPlanar.oddChromaticNumber_le_five_of_seven_le_egirth
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar)
    (hgirth : (7 : ℕ∞) ≤ G.egirth) : G.oddChromaticNumber ≤ 5 := by
  let _ : Fintype V := Fintype.ofFinite V
  have hmad := planar_mad_lt_of_le_egirth hG (by decide) hgirth
  exact oddChromaticNumber_le_five_of_maxAverageDegree_lt (by linarith)

/-- Planar girth-`7` corollary (`ℕ`-valued girth): every finite topologically planar simple graph
with `7 ≤ G.girth` has odd chromatic number at most `5`. -/
theorem IsTopologicallyPlanar.oddChromaticNumber_le_five_of_seven_le_girth
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar)
    (hgirth : 7 ≤ G.girth) : G.oddChromaticNumber ≤ 5 :=
  IsTopologicallyPlanar.oddChromaticNumber_le_five_of_seven_le_egirth hG
    ((Nat.cast_le.mpr hgirth).trans SimpleGraph.natCast_girth_le_egirth)

/-- Straight-line planar girth-`7` corollary (extended girth): every finite straight-line planar
simple graph with `(7 : ℕ∞) ≤ G.egirth` has odd chromatic number at most `5`. -/
theorem IsStraightLinePlanar.oddChromaticNumber_le_five_of_seven_le_egirth
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsStraightLinePlanar)
    (hgirth : (7 : ℕ∞) ≤ G.egirth) : G.oddChromaticNumber ≤ 5 :=
  IsTopologicallyPlanar.oddChromaticNumber_le_five_of_seven_le_egirth hG.isTopologicallyPlanar
    hgirth

/-- Straight-line planar girth-`7` corollary (`ℕ`-valued girth): every finite straight-line planar
simple graph with `7 ≤ G.girth` has odd chromatic number at most `5`. -/
theorem IsStraightLinePlanar.oddChromaticNumber_le_five_of_seven_le_girth
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsStraightLinePlanar)
    (hgirth : 7 ≤ G.girth) : G.oddChromaticNumber ≤ 5 :=
  IsTopologicallyPlanar.oddChromaticNumber_le_five_of_seven_le_girth hG.isTopologicallyPlanar
    hgirth

/-- Sharpness of the color bound `5` below average degree `20 / 7`: $K_5^*$ satisfies
`maxAverageDegree = 8 / 3 < 20 / 7` and `oddChromaticNumber = 5`. -/
theorem fiveColoring_sharpness_subdividedCompleteGraph_five :
    (subdividedCompleteGraph 5).maxAverageDegree = 8 / 3 ∧
      (subdividedCompleteGraph 5).maxAverageDegree < 20 / 7 ∧
      (subdividedCompleteGraph 5).oddChromaticNumber = 5 := by
  have hmad : (subdividedCompleteGraph 5).maxAverageDegree = 8 / 3 := by
    rw [maxAverageDegree_subdividedCompleteGraph (by decide)]; norm_num
  exact ⟨hmad, by linarith, oddChromaticNumber_subdividedCompleteGraph (by decide)⟩

/-- Sharpness of the strict maximum-average-degree threshold `< 20 / 7`: $K_6^*$ satisfies
`maxAverageDegree = 20 / 7` and `oddChromaticNumber = 6`. -/
theorem fiveColoring_sharpness_subdividedCompleteGraph_six :
    (subdividedCompleteGraph 6).maxAverageDegree = 20 / 7 ∧
      (subdividedCompleteGraph 6).oddChromaticNumber = 6 := by
  refine ⟨?_, oddChromaticNumber_subdividedCompleteGraph (by decide)⟩
  rw [maxAverageDegree_subdividedCompleteGraph (by decide)]; norm_num

/-- Extremal odd chromatic number below average degree `20 / 7`:
$\chi_o(\mathcal{G}_{20/7}) = 5$. -/
theorem hasMaxOddChromaticNumberOfMadLt_twenty_div_seven_five :
    HasMaxOddChromaticNumberOfMadLt (20 / 7) 5 := by
  rw [hasMaxOddChromaticNumberOfMadLt_iff]
  refine ⟨?_, ?_⟩
  · have hw := fiveColoring_sharpness_subdividedCompleteGraph_five
    have hmem := oddChromaticNumber_mem_oddChromaticNumberSetOfMadLt hw.2.1
    rwa [hw.2.2] at hmem
  · intro k hk
    rw [oddChromaticNumberSetOfMadLt_def] at hk
    obtain ⟨n, G, hmad, rfl⟩ := hk
    exact oddChromaticNumber_le_five_of_maxAverageDegree_lt hmad

private lemma exists_fin_graph_eq_subdividedCompleteGraph (n : ℕ) (hn : 3 ≤ n) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
      G.maxAverageDegree = (subdividedCompleteGraph n).maxAverageDegree ∧
        G.oddChromaticNumber = n := by
  let W := SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin n))
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let G' : SimpleGraph (Fin (Fintype.card W)) := (subdividedCompleteGraph n).map e.toEmbedding
  let φ : subdividedCompleteGraph n ≃g G' := SimpleGraph.Iso.map e (subdividedCompleteGraph n)
  exact ⟨Fintype.card W, G', φ.maxAverageDegree_eq.symm,
    φ.oddChromaticNumber_eq.symm.trans (oddChromaticNumber_subdividedCompleteGraph hn)⟩

/-- Combined odd `6`-coloring and `5`-coloring upper bounds at maximum average degree thresholds
`3` and `20 / 7`, together with finite `Fin N` sharpness witnesses showing that neither color
bound can be lowered and neither strict maximum-average-degree inequality can be relaxed to allow
equality. -/
theorem six_and_five_coloring_bounds_and_sharpness.{u} :
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      G.maxAverageDegree < 3 → G.oddChromaticNumber ≤ 6) ∧
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      G.maxAverageDegree < 20 / 7 → G.oddChromaticNumber ≤ 5) ∧
    (∃ (N : ℕ) (G : SimpleGraph (Fin N)),
      G.maxAverageDegree < 3 ∧ G.oddChromaticNumber = 6) ∧
    (∃ (N : ℕ) (G : SimpleGraph (Fin N)),
      G.maxAverageDegree < 20 / 7 ∧ G.oddChromaticNumber = 5) ∧
    (∃ (N : ℕ) (G : SimpleGraph (Fin N)),
      G.maxAverageDegree ≤ 3 ∧ 6 < G.oddChromaticNumber) ∧
    (∃ (N : ℕ) (G : SimpleGraph (Fin N)),
      G.maxAverageDegree ≤ 20 / 7 ∧ 5 < G.oddChromaticNumber) := by
  obtain ⟨N₅, G₅, hmad5, hchi5⟩ := exists_fin_graph_eq_subdividedCompleteGraph 5 (by decide)
  obtain ⟨N₆, G₆, hmad6, hchi6⟩ := exists_fin_graph_eq_subdividedCompleteGraph 6 (by decide)
  obtain ⟨N₇, G₇, hmad7, hchi7⟩ := exists_fin_graph_eq_subdividedCompleteGraph 7 (by decide)
  have hs5 := fiveColoring_sharpness_subdividedCompleteGraph_five
  have hs6 := sixColoring_sharpness_subdividedCompleteGraph_six
  have hs7 := sixColoring_sharpness_subdividedCompleteGraph_seven
  exact ⟨fun V _ G h ↦ oddChromaticNumber_le_six_of_maxAverageDegree_lt_three h,
    fun V _ G h ↦ oddChromaticNumber_le_five_of_maxAverageDegree_lt h,
    ⟨N₆, G₆, hmad6.trans_lt hs6.2.1, hchi6⟩,
    ⟨N₅, G₅, hmad5.trans_lt hs5.2.1, hchi5⟩,
    ⟨N₇, G₇, (hmad7.trans hs7.1).le, by omega⟩,
    ⟨N₆, G₆, (hmad6.trans hs6.1).le, by omega⟩⟩

end MainResults

end Papers.arxiv_2201_01455
