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

import Papers.arxiv_2201_01455.SubdivisionBounds
import Papers.arxiv_2201_01455.OddFiveColoring
import Mathlib.Tactic.Linarith

/-!
# Odd 5-Colorings of $K_6^*$-Free Graphs with Maximum Average Degree at Most 20/7

Formalization of the $K_6^*$-free odd `5`-coloring bound at maximum average degree threshold
`mad(G) ≤ 20 / 7` on canonical `SimpleGraph` carriers under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2201.01455».oddChromaticNumber_le_five_of_maxAverageDegree_le_of_free`

## Source correspondence

Formalizes `draft.tex` (`arXiv:2201.01455v1`) Section 4,
`\label{5color-cor}` (lines 619-637).
-/

public section

open scoped Finset

namespace Papers.arxiv_2201_01455

/-! ### 1. Tight Discharging Consequences at Final Charge `20 / 7` -/

section TightDischarging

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

private lemma degree_le_five_of_tight {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} (htight : finalChargeFive G v = 20 / 7) :
    G.degree v ≤ 5 := by
  by_contra! hge6
  rw [finalChargeFive_def, sum_fiveColorSend_in, sum_fiveColorSend_out] at htight
  have hin_nonneg : 0 ≤ ∑ u ∈ G.neighborFinset v, fiveColorSend G u v :=
    Finset.sum_nonneg fun u _ ↦ fiveColorSend_nonneg G u v
  have hout_le : (∑ u ∈ G.neighborFinset v, fiveColorSend G v u) ≤ (G.degree v : ℝ) * (3 / 7) := by
    have hle := Finset.sum_le_sum fun u (_ : u ∈ G.neighborFinset v) ↦
      fiveColorSend_le_three_div_seven G v u
    simpa [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree] using hle
  have hdv : (6 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hge6
  linarith

private lemma degree_eq_two_of_adj_deg_five_of_tight {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v u : V} (htight : finalChargeFive G v = 20 / 7)
    (hv5 : G.degree v = 5) (hvu : G.Adj v u) : G.degree u = 2 := by
  by_contra hu_ne2
  rw [finalChargeFive_def, sum_fiveColorSend_in, sum_fiveColorSend_out, hv5] at htight
  have hin_nonneg : 0 ≤ ∑ x ∈ G.neighborFinset v, fiveColorSend G x v :=
    Finset.sum_nonneg fun x _ ↦ fiveColorSend_nonneg G x v
  have hout_lt : (∑ x ∈ G.neighborFinset v, fiveColorSend G v x) <
      ∑ _x ∈ G.neighborFinset v, (3 / 7 : ℝ) := by
    refine Finset.sum_lt_sum (fun x _ ↦ fiveColorSend_le_three_div_seven G v x) ?_
    refine ⟨u, (G.mem_neighborFinset v u).mpr hvu, ?_⟩
    exact lt_of_le_of_lt (fiveColorSend_le_one_div_seven_of_ne_two G v hu_ne2) (by norm_num)
  have hsum_const : (∑ _x ∈ G.neighborFinset v, (3 / 7 : ℝ)) = 15 / 7 := by
    rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hv5]
    norm_num
  linarith

private lemma twoNeighborCount_deg_four_of_tight {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hmin : HasFiveColorMinimalStructure G) {v : V}
    (htight : finalChargeFive G v = 20 / 7) (hv4 : G.degree v = 4) :
    G.twoNeighborCount v = 2 ∨ G.twoNeighborCount v = 3 := by
  classical
  have h2le3 := (hasFiveColorMinimalStructure_iff.mp hmin).2.2.2.1 v hv4
  by_contra! hnot
  have h2le1 : G.twoNeighborCount v ≤ 1 := by omega
  rw [finalChargeFive_def, sum_fiveColorSend_in, sum_fiveColorSend_out, hv4] at htight
  have hin_nonneg : 0 ≤ ∑ u ∈ G.neighborFinset v, fiveColorSend G u v :=
    Finset.sum_nonneg fun u _ ↦ fiveColorSend_nonneg G u v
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
  have hout_rest : (∑ u ∈ G.neighborFinset v \ G.twoNeighborFinset v, fiveColorSend G v u) ≤
      ((4 - G.twoNeighborCount v : ℕ) : ℝ) * (1 / 7) := by
    have hle := Finset.sum_le_sum fun u
        (hu : u ∈ G.neighborFinset v \ G.twoNeighborFinset v) ↦ by
      obtain ⟨hu_nbr, hu_not2⟩ := Finset.mem_sdiff.mp hu
      have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu_nbr
      exact fiveColorSend_le_one_div_seven_of_ne_two G v fun hu2 ↦
        hu_not2 (SimpleGraph.mem_twoNeighborFinset_iff.mpr ⟨hvu, hu2⟩)
    have hcard : #(G.neighborFinset v \ G.twoNeighborFinset v) = 4 - G.twoNeighborCount v := by
      rw [Finset.card_sdiff_of_subset hsub2, G.card_neighborFinset_eq_degree, hv4,
        ← G.twoNeighborCount_def]
    simpa [Finset.sum_const, nsmul_eq_mul, hcard] using hle
  rw [Nat.cast_sub (by omega : G.twoNeighborCount v ≤ 4), Nat.cast_ofNat] at hout_rest
  have h2c_real : (G.twoNeighborCount v : ℝ) ≤ 1 := by exact_mod_cast h2le1
  linarith

private lemma isR2Receiver_of_adj_deg_four_twoNeighborCount_two_of_tight {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v u : V}
    (htight : finalChargeFive G v = 20 / 7) (hv4 : G.degree v = 4)
    (hv2 : G.twoNeighborCount v = 2) (hvu : G.Adj v u) (hu_ne2 : G.degree u ≠ 2) :
    IsR2Receiver G u := by
  classical
  by_contra hnot_r2
  rw [finalChargeFive_def, sum_fiveColorSend_in, sum_fiveColorSend_out, hv4] at htight
  have hin_nonneg : 0 ≤ ∑ x ∈ G.neighborFinset v, fiveColorSend G x v :=
    Finset.sum_nonneg fun x _ ↦ fiveColorSend_nonneg G x v
  have hsub2 : G.twoNeighborFinset v ⊆ G.neighborFinset v := fun x hx ↦
    (G.mem_neighborFinset v x).mpr (SimpleGraph.mem_twoNeighborFinset_iff.mp hx).1
  have hout_split : (∑ x ∈ G.neighborFinset v, fiveColorSend G v x) =
      (∑ x ∈ G.neighborFinset v \ G.twoNeighborFinset v, fiveColorSend G v x) +
        (2 : ℝ) * (3 / 7) := by
    rw [← Finset.sum_sdiff hsub2]
    congr 1
    have heq : ∀ x ∈ G.twoNeighborFinset v, fiveColorSend G v x = 3 / 7 := fun x hx ↦ by
      obtain ⟨hvx, hx2⟩ := SimpleGraph.mem_twoNeighborFinset_iff.mp hx
      rw [fiveColorSend_def]; simp [hvx, hx2]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, ← G.twoNeighborCount_def, hv2]
    norm_num
  have hu_rest : u ∈ G.neighborFinset v \ G.twoNeighborFinset v :=
    Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v u).mpr hvu, fun h ↦
      hu_ne2 (SimpleGraph.mem_twoNeighborFinset_iff.mp h).2⟩
  have hout_rest_lt :
      (∑ x ∈ G.neighborFinset v \ G.twoNeighborFinset v, fiveColorSend G v x) <
        ∑ _x ∈ G.neighborFinset v \ G.twoNeighborFinset v, (1 / 7 : ℝ) := by
    refine Finset.sum_lt_sum (fun x hx ↦ ?_) ⟨u, hu_rest, ?_⟩
    · obtain ⟨hx_nbr, hx_not2⟩ := Finset.mem_sdiff.mp hx
      have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp hx_nbr
      exact fiveColorSend_le_one_div_seven_of_ne_two G v fun hx2 ↦
        hx_not2 (SimpleGraph.mem_twoNeighborFinset_iff.mpr ⟨hvx, hx2⟩)
    · rw [fiveColorSend_eq_zero_of_not_r2 G v hu_ne2 hnot_r2]
      norm_num
  have hcard : #(G.neighborFinset v \ G.twoNeighborFinset v) = 2 := by
    rw [Finset.card_sdiff_of_subset hsub2, G.card_neighborFinset_eq_degree, hv4,
      ← G.twoNeighborCount_def, hv2]
  have hsum_const :
      (∑ _x ∈ G.neighborFinset v \ G.twoNeighborFinset v, (1 / 7 : ℝ)) = 2 / 7 := by
    rw [Finset.sum_const, hcard]
    norm_num
  linarith

end TightDischarging

/-! ### 2. Eliminating `(4, 2)`-Vertices in a Tight Minimal Counterexample -/

section FourTwoReduction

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

private lemma extend_coloring_degFour_list {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {S₄ A₀ L₂ : Finset V}
    (hL₂_deg2 : ∀ z ∈ L₂, G.degree z = 2)
    (hS₄_nbr : ∀ w ∈ S₄, G.neighborFinset w = insert v (G.twoNeighborFinset w))
    (hS₄_two_sub : ∀ w ∈ S₄, G.twoNeighborFinset w ⊆ L₂)
    (hS₄_cnt : ∀ w ∈ S₄, G.twoNeighborCount w = 3)
    (hL₂_disj : Disjoint L₂ (A₀ ∪ insert v S₄)) :
    ∀ (M : List V) (B : Finset V) (c : V → Fin 5),
      M.Nodup →
      (∀ w ∈ M, w ∈ S₄) →
      (∀ w ∈ M, w ∉ B) →
      A₀ ⊆ B →
      v ∈ B →
      B ⊆ A₀ ∪ insert v S₄ →
      (∀ u ∈ A₀ ∪ insert v S₄, u ∈ B ∨ u ∈ M) →
      (∀ x ∈ B, ∀ y ∈ B, G.Adj x y → c x ≠ c y) →
      (∀ z ∈ L₂, ∀ a ∈ B, ∀ b ∈ B, G.Adj z a → G.Adj z b → a ≠ b → c a ≠ c b) →
      ∃ c' : V → Fin 5,
        (∀ x ∈ A₀ ∪ insert v S₄, ∀ y ∈ A₀ ∪ insert v S₄, G.Adj x y → c' x ≠ c' y) ∧
        (∀ z ∈ L₂, ∀ a ∈ A₀ ∪ insert v S₄, ∀ b ∈ A₀ ∪ insert v S₄,
          G.Adj z a → G.Adj z b → a ≠ b → c' a ≠ c' b) ∧
        (∀ y ∈ A₀, c' y = c y) := by
  intro M
  induction M with
  | nil =>
    intro B c _ _ _ _ _ hB_sub hcov hprop hsep
    have hB_eq : B = A₀ ∪ insert v S₄ := by
      refine Finset.Subset.antisymm hB_sub fun u hu ↦ ?_
      exact (hcov u hu).resolve_right List.not_mem_nil
    subst hB_eq
    exact ⟨c, hprop, hsep, fun _ _ ↦ rfl⟩
  | cons w tail ih =>
    intro B c hnd hsubM hdisjM hA₀B hvB hB_sub hcov hprop hsep
    have hwS₄ : w ∈ S₄ := hsubM w List.mem_cons_self
    have hwB : w ∉ B := hdisjM w List.mem_cons_self
    have hvw_ne : v ≠ w := fun h ↦ hwB (h ▸ hvB)
    have hw_not_A₀ : w ∉ A₀ := fun h ↦ hwB (hA₀B h)
    let N₂w := G.twoNeighborFinset w
    have hzw_spec : ∀ z ∈ N₂w, G.Adj z w ∧ G.degree z = 2 := fun z hz ↦
      ⟨(SimpleGraph.mem_twoNeighborFinset_iff.mp hz).1.symm,
        (SimpleGraph.mem_twoNeighborFinset_iff.mp hz).2⟩
    let other : ∀ z : V, z ∈ N₂w → V := fun z hz ↦
      G.otherNeighbor (hzw_spec z hz).2 (hzw_spec z hz).1
    let forb : Finset (Fin 5) :=
      insert (c v) (N₂w.attach.image fun z ↦ c (other z.1 z.2))
    have hforb_lt : forb.card < 5 := by
      have hle1 : forb.card ≤ 1 + (N₂w.attach.image fun z ↦ c (other z.1 z.2)).card := by
        simpa [Nat.add_comm] using Finset.card_insert_le (c v) _
      have hle2 : (N₂w.attach.image fun z ↦ c (other z.1 z.2)).card ≤ N₂w.card :=
        Finset.card_image_le.trans (by simp)
      have hcard3 : N₂w.card = 3 := by rw [← G.twoNeighborCount_def, hS₄_cnt w hwS₄]
      omega
    obtain ⟨β, hβ_not⟩ := exists_color_notMem_finset forb hforb_lt
    simp only [forb, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, not_or, not_exists] at hβ_not
    rcases hβ_not with ⟨hβv, hβ_other⟩
    let c' := Function.update c w β
    let B' := insert w B
    have hc'_w : c' w = β := Function.update_self _ _ _
    have hc'_B : ∀ y ∈ B, c' y = c y := fun y hy ↦
      Function.update_of_ne (fun h : y = w ↦ hwB (h ▸ hy)) β c
    have hw_not_tail : w ∉ tail := (List.nodup_cons.mp hnd).1
    have hdisj_tail : ∀ u ∈ tail, u ∉ B' := fun u hu hmem ↦ by
      rcases Finset.mem_insert.mp hmem with rfl | huB
      · exact hw_not_tail hu
      · exact hdisjM u (List.mem_cons_of_mem w hu) huB
    have hB'_sub : B' ⊆ A₀ ∪ insert v S₄ :=
      Finset.insert_subset_iff.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_insert_of_mem hwS₄), hB_sub⟩
    have hcov' : ∀ u ∈ A₀ ∪ insert v S₄, u ∈ B' ∨ u ∈ tail := fun u hu ↦ by
      rcases hcov u hu with huB | huM
      · exact Or.inl (Finset.mem_insert_of_mem huB)
      · rcases List.mem_cons.mp huM with rfl | hut
        · exact Or.inl (Finset.mem_insert_self u B)
        · exact Or.inr hut
    have hprop' : ∀ x ∈ B', ∀ y ∈ B', G.Adj x y → c' x ≠ c' y := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxB <;>
        rcases Finset.mem_insert.mp hy with rfl | hyB
      · exact absurd rfl hxy.ne
      · have hy_mem : y ∈ insert v N₂w :=
          (hS₄_nbr x hwS₄) ▸ (G.mem_neighborFinset x y).mpr hxy
        rcases Finset.mem_insert.mp hy_mem with rfl | hyN₂
        · rw [hc'_w, hc'_B y hvB]
          exact hβv
        · have hyL₂ : y ∈ L₂ := hS₄_two_sub x hwS₄ hyN₂
          exact absurd hyL₂ (Finset.disjoint_right.mp hL₂_disj (hB_sub hyB))
      · have hx_mem : x ∈ insert v N₂w :=
          (hS₄_nbr y hwS₄) ▸ (G.mem_neighborFinset y x).mpr hxy.symm
        rcases Finset.mem_insert.mp hx_mem with rfl | hxN₂
        · rw [hc'_B x hvB, hc'_w]
          exact Ne.symm hβv
        · have hxL₂ : x ∈ L₂ := hS₄_two_sub y hwS₄ hxN₂
          exact absurd hxL₂ (Finset.disjoint_right.mp hL₂_disj (hB_sub hxB))
      · rw [hc'_B x hxB, hc'_B y hyB]
        exact hprop x hxB y hyB hxy
    have hsep' : ∀ z ∈ L₂, ∀ a ∈ B', ∀ b ∈ B',
        G.Adj z a → G.Adj z b → a ≠ b → c' a ≠ c' b := by
      intro z hz a ha b hb hza hzb hab
      rcases Finset.mem_insert.mp ha with rfl | haB <;>
        rcases Finset.mem_insert.mp hb with rfl | hbB
      · exact absurd rfl hab
      · have hzN₂ : z ∈ N₂w :=
          SimpleGraph.mem_twoNeighborFinset_iff.mpr ⟨hza.symm, hL₂_deg2 z hz⟩
        have hb_eq : b = other z hzN₂ :=
          (G.otherNeighbor_eq_of_adj (hzw_spec z hzN₂).2 (hzw_spec z hzN₂).1 hzb hab.symm).symm
        rw [hc'_w, hc'_B b hbB, hb_eq]
        exact fun heq ↦ hβ_other z hzN₂ heq.symm
      · have hzN₂ : z ∈ N₂w :=
          SimpleGraph.mem_twoNeighborFinset_iff.mpr ⟨hzb.symm, hL₂_deg2 z hz⟩
        have ha_eq : a = other z hzN₂ :=
          (G.otherNeighbor_eq_of_adj (hzw_spec z hzN₂).2 (hzw_spec z hzN₂).1 hza hab).symm
        rw [hc'_B a haB, hc'_w, ha_eq]
        exact fun heq ↦ hβ_other z hzN₂ heq
      · rw [hc'_B a haB, hc'_B b hbB]
        exact hsep z hz a haB b hbB hza hzb hab
    obtain ⟨c'', hprop'', hsep'', hagree''⟩ := ih B' c' (List.nodup_cons.mp hnd).2
      (fun u hu ↦ hsubM u (List.mem_cons_of_mem w hu)) hdisj_tail
      (hA₀B.trans (Finset.subset_insert w B)) (Finset.mem_insert_of_mem hvB)
      hB'_sub hcov' hprop' hsep'
    exact ⟨c'', hprop'', hsep'', fun y hy ↦ (hagree'' y hy).trans (hc'_B y (hA₀B hy))⟩

private lemma oddColorable_five_of_deg_four_twoNeighborCount_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmin : HasFiveColorMinimalStructure G)
    (htight : ∀ x : V, finalChargeFive G x = 20 / 7)
    {v : V} (hv4 : G.degree v = 4) (hv2 : G.twoNeighborCount v = 2)
    (hsub : ∀ (S : Set V) [Fintype S],
      Fintype.card S < Fintype.card V → (G.induce S).OddColorable 5) :
    G.OddColorable 5 := by
  classical
  have hno2 := (hasFiveColorMinimalStructure_iff.mp hmin).2.1
  have hd4_ex := (hasFiveColorMinimalStructure_iff.mp hmin).2.2.2.2.1
  let N_rest : Finset V := G.neighborFinset v \ G.twoNeighborFinset v
  let S₄ : Finset V := N_rest.filter (fun u ↦ G.degree u = 4)
  let R₃ : Finset V := N_rest \ S₄
  let D₄ : Finset V := insert v S₄
  let L₂ : Finset V := G.twoNeighborFinset v ∪ S₄.biUnion G.twoNeighborFinset
  let D : Finset V := D₄ ∪ L₂
  let A₀ : Finset V := Dᶜ
  have hR2_nbr : ∀ u ∈ N_rest, IsR2Receiver G u := fun u hu ↦ by
    obtain ⟨hu_nbr, hu_not2⟩ := Finset.mem_sdiff.mp hu
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu_nbr
    have hu_ne2 : G.degree u ≠ 2 := fun hu2 ↦
      hu_not2 (SimpleGraph.mem_twoNeighborFinset_iff.mpr ⟨hvu, hu2⟩)
    exact isR2Receiver_of_adj_deg_four_twoNeighborCount_two_of_tight (htight v) hv4 hv2 hvu hu_ne2
  have hS₄_ne : S₄.Nonempty := by
    obtain ⟨u, hvu, hu4⟩ := hd4_ex v hv4 (by omega)
    have hu_not2 : u ∉ G.twoNeighborFinset v := fun h ↦ by
      have := (SimpleGraph.mem_twoNeighborFinset_iff.mp h).2; omega
    have hu_rest : u ∈ N_rest := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v u).mpr hvu, hu_not2⟩
    have hu_r2 := isR2Receiver_iff.mp (hR2_nbr u hu_rest)
    have hu_eq4 : G.degree u = 4 := by rcases hu_r2 with ⟨h3, _⟩ | ⟨h4, _⟩ <;> [omega; exact h4]
    exact ⟨u, Finset.mem_filter.mpr ⟨hu_rest, hu_eq4⟩⟩
  have hR₃_deg3 : ∀ u ∈ R₃, G.degree u = 3 := fun u hu ↦ by
    obtain ⟨hu_rest, hu_not4⟩ := Finset.mem_sdiff.mp hu
    have hu_ne4 : G.degree u ≠ 4 := fun h4 ↦
      hu_not4 (Finset.mem_filter.mpr ⟨hu_rest, h4⟩)
    rcases isR2Receiver_iff.mp (hR2_nbr u hu_rest) with ⟨h3, _⟩ | ⟨h4, _⟩
    · exact h3
    · exact absurd h4 hu_ne4
  have hR₃_card : R₃.card ≤ 1 := by
    have hsub_nbr : G.twoNeighborFinset v ⊆ G.neighborFinset v := fun u hu ↦
      (G.mem_neighborFinset v u).mpr (SimpleGraph.mem_twoNeighborFinset_iff.mp hu).1
    have hN_rest_card : N_rest.card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub_nbr, G.card_neighborFinset_eq_degree, hv4,
        ← G.twoNeighborCount_def, hv2]
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun u ↦ G.degree u = 4)
      N_rest)
    have hS₄_pos : 1 ≤ S₄.card := hS₄_ne.card_pos
    change R₃.card + S₄.card = N_rest.card at hsum
    omega
  have hS₄_prop : ∀ w ∈ S₄, G.degree w = 4 ∧ G.twoNeighborCount w = 3 ∧
      G.neighborFinset w = insert v (G.twoNeighborFinset w) := by
    intro w hw
    obtain ⟨hw_rest, hw4⟩ := Finset.mem_filter.mp hw
    have hw_r2 := isR2Receiver_iff.mp (hR2_nbr w hw_rest)
    have hw23 : G.twoNeighborCount w = 3 := by
      rcases hw_r2 with ⟨h3, _⟩ | ⟨_, h23⟩ <;> [omega; exact h23]
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_sdiff.mp hw_rest).1
    have hv_not2 : v ∉ G.twoNeighborFinset w := fun h ↦ by
      have := (SimpleGraph.mem_twoNeighborFinset_iff.mp h).2; omega
    have hN_eq : G.neighborFinset w = insert v (G.twoNeighborFinset w) := by
      refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
      · exact (Finset.mem_insert.mp hz).elim (fun h ↦ (G.mem_neighborFinset w z).mpr (h ▸ hvw.symm))
          (fun h ↦ (G.mem_neighborFinset w z).mpr (SimpleGraph.mem_twoNeighborFinset_iff.mp h).1)
      · rw [Finset.card_insert_of_notMem hv_not2, G.card_neighborFinset_eq_degree, hw4,
          ← G.twoNeighborCount_def, hw23]
    exact ⟨hw4, hw23, hN_eq⟩
  have hL₂_deg2 : ∀ z ∈ L₂, G.degree z = 2 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzv | hzs
    · exact (SimpleGraph.mem_twoNeighborFinset_iff.mp hzv).2
    · obtain ⟨w, _, hzw⟩ := Finset.mem_biUnion.mp hzs
      exact (SimpleGraph.mem_twoNeighborFinset_iff.mp hzw).2
  have hD_ne : D.Nonempty := ⟨v, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
  obtain ⟨c₀, hprop_A₀, hadm_A₀⟩ := exists_partial_oddColoring_compl
    (hsub (((D : Finset V) : Set V)ᶜ) (card_induce_compl_lt hD_ne))
  have hA₀_iff : ∀ z : V, z ∈ A₀ ↔ z ∉ D₄ ∧ z ∉ L₂ := fun z ↦ by
    simp [A₀, D]
  have hdisj_L₂ : Disjoint L₂ (A₀ ∪ D₄) := by
    refine Finset.disjoint_left.mpr fun z hzL₂ hzAD ↦ ?_
    rcases Finset.mem_union.mp hzAD with hzA₀ | hzD₄
    · exact ((hA₀_iff z).mp hzA₀).2 hzL₂
    · have hz2 := hL₂_deg2 z hzL₂
      rcases Finset.mem_insert.mp hzD₄ with rfl | hzS₄
      · omega
      · have := (hS₄_prop z hzS₄).1; omega
  let N₂v := G.twoNeighborFinset v
  have hzv_spec : ∀ z ∈ N₂v, G.Adj z v ∧ G.degree z = 2 := fun z hz ↦
    ⟨(SimpleGraph.mem_twoNeighborFinset_iff.mp hz).1.symm,
      (SimpleGraph.mem_twoNeighborFinset_iff.mp hz).2⟩
  let otherV : ∀ z : V, z ∈ N₂v → V := fun z hz ↦
    G.otherNeighbor (hzv_spec z hz).2 (hzv_spec z hz).1
  let forbV : Finset (Fin 5) :=
    R₃.image c₀ ∪ N₂v.attach.image (fun z ↦ c₀ (otherV z.1 z.2))
  have hforbV_lt : forbV.card < 5 := by
    have h1 : (R₃.image c₀).card ≤ R₃.card := Finset.card_image_le
    have h2 : (N₂v.attach.image (fun z ↦ c₀ (otherV z.1 z.2))).card ≤ N₂v.card :=
      Finset.card_image_le.trans (by simp)
    have hU : forbV.card ≤ (R₃.image c₀).card +
        (N₂v.attach.image (fun z ↦ c₀ (otherV z.1 z.2))).card := Finset.card_union_le _ _
    have hN₂v_card : N₂v.card = 2 := by rw [← G.twoNeighborCount_def, hv2]
    omega
  obtain ⟨α, hα_not⟩ := exists_color_notMem_finset forbV hforbV_lt
  simp only [forbV, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists, not_or, not_exists] at hα_not
  rcases hα_not with ⟨hα_R₃, hα_other⟩
  let c₁ := Function.update c₀ v α
  let B₀ := insert v A₀
  have hc₁_v : c₁ v = α := Function.update_self _ _ _
  have hv_not_A₀ : v ∉ A₀ := fun h ↦ ((hA₀_iff v).mp h).1 (Finset.mem_insert_self v S₄)
  have hc₁_A₀ : ∀ y ∈ A₀, c₁ y = c₀ y := fun y hy ↦
    Function.update_of_ne (fun h : y = v ↦ hv_not_A₀ (h ▸ hy)) α c₀
  have hprop_B₀ : ∀ x ∈ B₀, ∀ y ∈ B₀, G.Adj x y → c₁ x ≠ c₁ y := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxA₀ <;>
      rcases Finset.mem_insert.mp hy with rfl | hyA₀
    · exact absurd rfl hxy.ne
    · have hy_not_L₂ : y ∉ L₂ := ((hA₀_iff y).mp hyA₀).2
      have hy_not_D₄ : y ∉ D₄ := ((hA₀_iff y).mp hyA₀).1
      have hy_R₃ : y ∈ R₃ := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset x y).mpr hxy, fun h ↦ hy_not_L₂ (Finset.mem_union_left _ h)⟩,
        fun h ↦ hy_not_D₄ (Finset.mem_insert_of_mem h)⟩
      rw [hc₁_v, hc₁_A₀ y hyA₀]
      exact fun heq ↦ hα_R₃ y ⟨hy_R₃, heq.symm⟩
    · have hx_not_L₂ : x ∉ L₂ := ((hA₀_iff x).mp hxA₀).2
      have hx_not_D₄ : x ∉ D₄ := ((hA₀_iff x).mp hxA₀).1
      have hx_R₃ : x ∈ R₃ := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset y x).mpr hxy.symm, fun h ↦ hx_not_L₂ (Finset.mem_union_left _ h)⟩,
        fun h ↦ hx_not_D₄ (Finset.mem_insert_of_mem h)⟩
      rw [hc₁_A₀ x hxA₀, hc₁_v]
      exact fun heq ↦ hα_R₃ x ⟨hx_R₃, heq⟩
    · rw [hc₁_A₀ x hxA₀, hc₁_A₀ y hyA₀]
      exact hprop_A₀ x hxA₀ y hyA₀ hxy
  have hsep_B₀ : ∀ z ∈ L₂, ∀ a ∈ B₀, ∀ b ∈ B₀,
      G.Adj z a → G.Adj z b → a ≠ b → c₁ a ≠ c₁ b := by
    intro z hz a ha b hb hza hzb hab
    rcases Finset.mem_insert.mp ha with rfl | haA₀ <;>
      rcases Finset.mem_insert.mp hb with rfl | hbA₀
    · exact absurd rfl hab
    · have hzN₂ : z ∈ N₂v :=
        SimpleGraph.mem_twoNeighborFinset_iff.mpr ⟨hza.symm, hL₂_deg2 z hz⟩
      have hb_eq : b = otherV z hzN₂ :=
        (G.otherNeighbor_eq_of_adj (hzv_spec z hzN₂).2 (hzv_spec z hzN₂).1 hzb hab.symm).symm
      rw [hc₁_v, hc₁_A₀ b hbA₀, hb_eq]
      exact fun heq ↦ hα_other z hzN₂ heq.symm
    · have hzN₂ : z ∈ N₂v :=
        SimpleGraph.mem_twoNeighborFinset_iff.mpr ⟨hzb.symm, hL₂_deg2 z hz⟩
      have ha_eq : a = otherV z hzN₂ :=
        (G.otherNeighbor_eq_of_adj (hzv_spec z hzN₂).2 (hzv_spec z hzN₂).1 hza hab).symm
      rw [hc₁_A₀ a haA₀, hc₁_v, ha_eq]
      exact fun heq ↦ hα_other z hzN₂ heq
    · exfalso
      have hex_u : ∃ u ∈ D₄, G.Adj z u := by
        rcases Finset.mem_union.mp hz with hzv | hzs
        · exact ⟨v, Finset.mem_insert_self v S₄,
            (SimpleGraph.mem_twoNeighborFinset_iff.mp hzv).1.symm⟩
        · obtain ⟨w, hwS₄, hzw⟩ := Finset.mem_biUnion.mp hzs
          exact ⟨w, Finset.mem_insert_of_mem hwS₄,
            (SimpleGraph.mem_twoNeighborFinset_iff.mp hzw).1.symm⟩
      obtain ⟨u, huD₄, hzu⟩ := hex_u
      have hN : G.neighborFinset z = {a, b} :=
        G.neighborFinset_eq_pair_of_degree_two (hL₂_deg2 z hz) hza hzb hab
      have hu_mem : u ∈ ({a, b} : Finset V) := hN ▸ (G.mem_neighborFinset z u).mpr hzu
      rcases Finset.mem_insert.mp hu_mem with rfl | hu_b
      · exact ((hA₀_iff u).mp haA₀).1 huD₄
      · rw [Finset.mem_singleton.mp hu_b] at huD₄
        exact ((hA₀_iff b).mp hbA₀).1 huD₄
  have hv_not_S₄ : v ∉ S₄ := fun h ↦
    G.loopless.irrefl v (G.mem_neighborFinset v v |>.mp (Finset.mem_sdiff.mp
      (Finset.mem_filter.mp h).1).1)
  have hS₄_two_sub : ∀ w ∈ S₄, G.twoNeighborFinset w ⊆ L₂ := fun w hw ↦
    (Finset.subset_biUnion_of_mem G.twoNeighborFinset hw).trans Finset.subset_union_right
  obtain ⟨c_final, hprop_fin, hsep_fin, hagree_fin⟩ :=
    extend_coloring_degFour_list hL₂_deg2 (fun w hw ↦ (hS₄_prop w hw).2.2)
      hS₄_two_sub (fun w hw ↦ (hS₄_prop w hw).2.1) hdisj_L₂
      S₄.toList B₀ c₁ S₄.nodup_toList
      (fun w hw ↦ Finset.mem_toList.mp hw)
      (fun w hw hmem ↦ (Finset.mem_insert.mp hmem).elim
        (fun h ↦ hv_not_S₄ (h ▸ Finset.mem_toList.mp hw))
        (fun h ↦ ((hA₀_iff w).mp h).1 (Finset.mem_insert_of_mem (Finset.mem_toList.mp hw))))
      (Finset.subset_insert v A₀)
      (Finset.mem_insert_self v A₀)
      (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_insert_self v S₄), Finset.subset_union_left⟩)
      (fun u hu ↦ by
        rcases Finset.mem_union.mp hu with huA₀ | huD₄
        · exact Or.inl (Finset.mem_insert_of_mem huA₀)
        · rcases Finset.mem_insert.mp huD₄ with rfl | huS₄
          · exact Or.inl (Finset.mem_insert_self u A₀)
          · exact Or.inr (Finset.mem_toList.mpr huS₄))
      hprop_B₀ hsep_B₀
  let A_fin := A₀ ∪ D₄
  have hmem_A_fin : ∀ z : V, z ∈ A_fin ↔ z ∉ L₂ := fun z ↦ by
    simp only [A_fin, Finset.mem_union, hA₀_iff]
    exact ⟨fun h ↦ h.elim (fun h' ↦ h'.2) fun hzD₄ hzL₂ ↦
        Finset.disjoint_left.mp hdisj_L₂ hzL₂ (Finset.mem_union_right _ hzD₄),
      fun hz ↦ by_cases (fun hzD₄ : z ∈ D₄ ↦ Or.inr hzD₄) (fun hzD₄ ↦ Or.inl ⟨hzD₄, hz⟩)⟩
  refine oddColorable_of_extend_degTwo_list (by decide : 5 ≤ 5) L₂.toList A_fin c_final
    L₂.nodup_toList ?_ ?_ ?_ ?_ hprop_fin ?_ ?_
  · exact fun w hw ↦ (hmem_A_fin w).not.mpr (not_not.mpr (Finset.mem_toList.mp hw))
  · exact fun z ↦ if hz : z ∈ L₂ then Or.inr (Finset.mem_toList.mpr hz)
      else Or.inl ((hmem_A_fin z).mpr hz)
  · exact fun w hw ↦ hL₂_deg2 w (Finset.mem_toList.mp hw)
  · intro w hw u hwu
    exact (hmem_A_fin u).mpr fun huL₂ ↦
      hno2 w u hwu ⟨hL₂_deg2 w (Finset.mem_toList.mp hw), hL₂_deg2 u huL₂⟩
  · intro z hz a b hza hzb hab
    have hzL₂ := Finset.mem_toList.mp hz
    have ha_A : a ∈ A_fin := (hmem_A_fin a).mpr fun haL₂ ↦
      hno2 z a hza ⟨hL₂_deg2 z hzL₂, hL₂_deg2 a haL₂⟩
    have hb_A : b ∈ A_fin := (hmem_A_fin b).mpr fun hbL₂ ↦
      hno2 z b hzb ⟨hL₂_deg2 z hzL₂, hL₂_deg2 b hbL₂⟩
    exact hsep_fin z hzL₂ a ha_A b hb_A hza hzb hab
  · intro x hx hno
    rcases Finset.mem_union.mp hx with hxA₀ | hxD₄
    · by_cases hxv : G.Adj x v
      · have hx_not_L₂ : x ∉ L₂ := ((hA₀_iff x).mp hxA₀).2
        have hx_not_D₄ : x ∉ D₄ := ((hA₀_iff x).mp hxA₀).1
        have hx_R₃ : x ∈ R₃ := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
          ⟨(G.mem_neighborFinset v x).mpr hxv.symm, fun h ↦ hx_not_L₂ (Finset.mem_union_left _ h)⟩,
          fun h ↦ hx_not_D₄ (Finset.mem_insert_of_mem h)⟩
        exact Or.inl (by rw [hR₃_deg3 x hx_R₃]; exact ⟨1, rfl⟩)
      · refine Or.inr ?_
        have hx_no_S₄ : ∀ w ∈ S₄, ¬ G.Adj x w := fun w hw hxw ↦ by
          have hx_nbr : x ∈ insert v (G.twoNeighborFinset w) :=
            (hS₄_prop w hw).2.2 ▸ (G.mem_neighborFinset w x).mpr hxw.symm
          rcases Finset.mem_insert.mp hx_nbr with rfl | hx2
          · exact ((hA₀_iff x).mp hxA₀).1 (Finset.mem_insert_self _ S₄)
          · exact ((hA₀_iff x).mp hxA₀).2 (hS₄_two_sub w hw hx2)
        have hinter : G.neighborFinset x ∩ A_fin = G.neighborFinset x ∩ A₀ := by
          ext y
          simp only [A_fin, Finset.mem_inter, Finset.mem_union, G.mem_neighborFinset]
          refine and_congr_right fun hxy ↦ ⟨fun hy ↦ hy.elim id fun hyD₄ ↦ ?_, Or.inl⟩
          rcases Finset.mem_insert.mp hyD₄ with rfl | hyS₄
          · exact absurd hxy hxv
          · exact absurd hxy (hx_no_S₄ y hyS₄)
        rw [admitsOddColorOn_iff, hinter]
        intro hne
        obtain ⟨γ, hγ⟩ := (admitsOddColorOn_iff.mp (hadm_A₀ x hxA₀)) hne
        refine ⟨γ, ?_⟩
        have hcol : SimpleGraph.colorClassSubFinset (G.neighborFinset x ∩ A₀) c_final γ =
            SimpleGraph.colorClassSubFinset (G.neighborFinset x ∩ A₀) c₀ γ := by
          ext y
          simp only [SimpleGraph.mem_colorClassSubFinset_iff, Finset.mem_inter]
          exact and_congr_right fun ⟨_, hyA₀⟩ ↦ by rw [hagree_fin y hyA₀, hc₁_A₀ y hyA₀]
        rwa [hcol]
    · exfalso
      rcases Finset.mem_insert.mp hxD₄ with rfl | hxS₄
      · obtain ⟨z, hz⟩ := Finset.card_pos.mp
          (by rw [← G.twoNeighborCount_def, hv2]; decide : 0 < (G.twoNeighborFinset x).card)
        exact hno z (Finset.mem_toList.mpr (Finset.mem_union_left _ hz))
          (SimpleGraph.mem_twoNeighborFinset_iff.mp hz).1
      · obtain ⟨z, hz⟩ := Finset.card_pos.mp
          (by rw [← G.twoNeighborCount_def, (hS₄_prop x hxS₄).2.1]; decide :
            0 < (G.twoNeighborFinset x).card)
        exact hno z (Finset.mem_toList.mpr (hS₄_two_sub x hxS₄ hz))
          (SimpleGraph.mem_twoNeighborFinset_iff.mp hz).1

end FourTwoReduction

/-! ### 3. Main $K_6^*$-Free Odd 5-Coloring Corollary -/

section MainResult

private lemma oddColorable_five_of_maxAverageDegree_le_of_free_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V},
      Fintype.card V = n → G.maxAverageDegree ≤ 20 / 7 →
      (subdividedCompleteGraph 6).Free G → G.OddColorable 5 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hmad hfree
    cases isEmpty_or_nonempty V
    · exact SimpleGraph.oddColorable_of_isEmpty G 5
    · classical
      by_contra hnot
      have hmin_sub : ∀ (S : Set V) [Fintype S],
          Fintype.card S < Fintype.card V → (G.induce S).OddColorable 5 := fun S _ hlt ↦
        ih (Fintype.card S) (hcard ▸ hlt) rfl
          ((SimpleGraph.maxAverageDegree_induce_le G S).trans hmad)
          (free_induce_of_free hfree S)
      have hmin : HasFiveColorMinimalStructure G :=
        hasFiveColorMinimalStructure_of_minimal hnot hmin_sub
      rcases hasFiveColorMinimalStructure_iff.mp hmin with
        ⟨hge2, hno2, hd3, _, hd4_ex, hno44⟩
      have h20_all : ∀ v : V, (20 / 7 : ℝ) ≤ finalChargeFive G v :=
        twenty_div_seven_le_finalChargeFive hmin
      have hsum_le : (∑ v : V, finalChargeFive G v) ≤ ∑ _v : V, (20 / 7 : ℝ) := by
        calc (∑ v : V, finalChargeFive G v)
            = ∑ v : V, (G.degree v : ℝ) := sum_finalChargeFive_eq_sum_degrees G
          _ ≤ G.maxAverageDegree * (Fintype.card V : ℝ) :=
              G.sum_degrees_le_maxAverageDegree_mul_card
          _ ≤ (20 / 7 : ℝ) * (Fintype.card V : ℝ) :=
              mul_le_mul_of_nonneg_right hmad (Nat.cast_nonneg _)
          _ = ∑ _v : V, (20 / 7 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      have htight : ∀ v : V, finalChargeFive G v = 20 / 7 := by
        intro v
        by_contra hne
        have hlt : 20 / 7 < finalChargeFive G v := lt_of_le_of_ne (h20_all v) (Ne.symm hne)
        have hstrict : (∑ _u : V, (20 / 7 : ℝ)) < ∑ u : V, finalChargeFive G u :=
          Finset.sum_lt_sum (fun u _ ↦ h20_all u) ⟨v, Finset.mem_univ v, hlt⟩
        linarith
      have hdeg_le5 : ∀ v : V, G.degree v ≤ 5 := fun v ↦
        degree_le_five_of_tight (htight v)
      have hdeg5_all2 : ∀ v : V, G.degree v = 5 → ∀ u : V, G.Adj v u → G.degree u = 2 :=
        fun v hv5 u huv ↦ degree_eq_two_of_adj_deg_five_of_tight (htight v) hv5 huv
      have hno42 : ∀ v : V, ¬ (G.degree v = 4 ∧ G.twoNeighborCount v = 2) := by
        rintro v ⟨hv4, hv2⟩
        exact hnot (oddColorable_five_of_deg_four_twoNeighborCount_two
          hmin htight hv4 hv2 hmin_sub)
      have hno4 : ∀ v : V, G.degree v ≠ 4 := by
        intro v hv4
        have h2v : G.twoNeighborCount v = 3 :=
          (twoNeighborCount_deg_four_of_tight hmin (htight v) hv4).resolve_left
            fun h2 ↦ hno42 v ⟨hv4, h2⟩
        obtain ⟨w, hvw, hw4⟩ := hd4_ex v hv4 (by omega)
        have hw_le5 := hdeg_le5 w
        have hw_ne5 : G.degree w ≠ 5 := fun hw5 ↦ by
          have := hdeg5_all2 w hw5 v hvw.symm; omega
        have hw4_eq : G.degree w = 4 := by omega
        have h2w : G.twoNeighborCount w = 3 :=
          (twoNeighborCount_deg_four_of_tight hmin (htight w) hw4_eq).resolve_left
            fun h2 ↦ hno42 w ⟨hw4_eq, h2⟩
        exact hno44 v w hvw ⟨hv4, h2v, hw4_eq, h2w⟩
      have hno3 : ∀ v : V, G.degree v ≠ 3 := by
        intro v hv3
        have hsub_le3 : G.neighborFinset v ⊆
            (G.neighborFinset v).filter (fun u ↦ G.degree u ≤ 3) := by
          intro u hu
          have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
          have hu_le5 := hdeg_le5 u
          have hu_ne4 := hno4 u
          have hu_ne5 : G.degree u ≠ 5 := fun hu5 ↦ by
            have := hdeg5_all2 u hu5 v hvu.symm; omega
          exact Finset.mem_filter.mpr ⟨hu, by omega⟩
        have hle1 := hd3 v hv3
        have hge3 := Finset.card_le_card hsub_le3
        rw [G.card_neighborFinset_eq_degree, hv3] at hge3
        omega
      have hdeg25 : ∀ v : V, G.degree v = 2 ∨ G.degree v = 5 := fun v ↦ by
        have h1 := hge2 v
        have h2 := hdeg_le5 v
        have h3 := hno3 v
        have h4 := hno4 v
        omega
      let A : Finset V := Finset.univ.filter (fun v : V ↦ G.degree v = 2)
      let B : Finset V := Finset.univ.filter (fun v : V ↦ G.degree v = 5)
      refine hnot (oddColorable_of_bipartite_degTwo_degK_of_subdividedCompleteGraph_free
        (k := 5) (by decide) A B ?_ ?_ ?_ ?_ ?_ ?_ hfree)
      · exact Finset.disjoint_left.mpr fun v hvA hvB ↦ by
          have h2 := (Finset.mem_filter.mp hvA).2
          have h5 := (Finset.mem_filter.mp hvB).2
          omega
      · intro v
        rcases hdeg25 v with h2 | h5
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h5⟩)
      · intro w hw; exact (Finset.mem_filter.mp hw).2
      · intro w hw u hwu
        have hdw2 := (Finset.mem_filter.mp hw).2
        have hdu_ne2 : G.degree u ≠ 2 := fun h ↦ hno2 w u hwu ⟨hdw2, h⟩
        have hdu5 : G.degree u = 5 := (hdeg25 u).resolve_left hdu_ne2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hdu5⟩
      · intro v hv; exact (Finset.mem_filter.mp hv).2
      · intro v hv w hvw
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ w, hdeg5_all2 v (Finset.mem_filter.mp hv).2 w hvw⟩

/-- Every finite simple graph `G` with `G.maxAverageDegree ≤ 20 / 7` containing no `1`-subdivision
$K_6^*$ satisfies `G.oddChromaticNumber ≤ 5`. -/
theorem oddChromaticNumber_le_five_of_maxAverageDegree_le_of_free {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hmad : G.maxAverageDegree ≤ 20 / 7)
    (hfree : (subdividedCompleteGraph 6).Free G) : G.oddChromaticNumber ≤ 5 :=
  SimpleGraph.oddChromaticNumber_le
    (oddColorable_five_of_maxAverageDegree_le_of_free_aux (Fintype.card V) rfl hmad hfree)

end MainResult

end Papers.arxiv_2201_01455
