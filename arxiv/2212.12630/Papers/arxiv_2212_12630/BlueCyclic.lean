module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lachlan Ge, Yasiru Jayasooriya, Alex Qiu, Michael Sun, Victor Yuan, "Study of Exoo's lower bound
for Ramsey number R(5,5)", arXiv:2212.12630 (2022), https://arxiv.org/abs/2212.12630. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_12630.Defs

import Papers.arxiv_2212_12630.CyclicStructure
import Papers.arxiv_2212_12630.SymmetryAndStandard

/-!
# Absence of Blue $K_5$'s in $\mathrm{Cyclic}(43)$

This module proves that the blue graph `cyclic43Blue` of Exoo's 43-vertex circulant colouring
$\mathrm{Cyclic}(43)$ contains no 5-clique, following the five-case analysis of standard blue
5-cliques according to which vertex in `{4, 5, 6, 7, 9}` appears in the clique.

## Main declarations

- `not_standard_blueK5_of_four_mem`: no standard blue 5-clique contains `4`.
- `not_standard_blueK5_of_five_mem`: no standard blue 5-clique contains `5` without `4`.
- `not_standard_blueK5_of_six_mem`: no standard blue 5-clique contains `6` without `4, 5`.
- `not_standard_blueK5_of_seven_mem`: no standard blue 5-clique contains `7` without `4, 5, 6`.
- `not_standard_blueK5_of_nine_mem`: no standard blue 5-clique contains `9` without `4, 5, 6, 7`.
- `not_isStandardClique_cyclic43Blue`: $\mathrm{Cyclic}(43)$ admits no standard blue 5-clique.
- `cyclic43Blue_cliqueFree_five`: `cyclic43Blue.CliqueFree 5`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (Checking blue $K_5$'s in
$\mathrm{Cyclic}(43)$):
- Case 1 (`a = 4`): `not_standard_blueK5_of_four_mem`.
- Case 2 (`a = 5`, `4 ∉ s`): `not_standard_blueK5_of_five_mem`.
- Case 3 (`a = 6`, `4, 5 ∉ s`): `not_standard_blueK5_of_six_mem`.
- Case 4 (`a = 7`, `4, 5, 6 ∉ s`): `not_standard_blueK5_of_seven_mem`.
- Case 5 (`a = 9`, `4, 5, 6, 7 ∉ s`): `not_standard_blueK5_of_nine_mem`.
- Exhaustion of standard blue $K_5$'s and clique-freeness of `cyclic43Blue`:
  `not_isStandardClique_cyclic43Blue`, `cyclic43Blue_cliqueFree_five`.
-/

public section

namespace Papers.arxiv_2212_12630

/-! ### Helper Lemmas for Standard Blue 5-Cliques -/

private lemma standard_witness_mem_cases {s : Finset (ZMod 43)}
    (hs : IsStandardClique cyclic43Blue s) :
    ∃ a ∈ s, a ∈ ({4, 5, 6, 7, 9} : Finset (ZMod 43)) ∧
      ∀ u ∈ s, ∀ v ∈ s, u ≠ v → (a - 1).val ≤ ZMod.cyclicDist u v := by
  rcases (isStandardClique_def cyclic43Blue s).mp hs with
    ⟨hclique, h1, a, ha, ha1, ha8, hmin⟩
  have hne : (1 : ZMod 43) ≠ a := by
    intro h
    subst h
    simp at ha1
  have hadj : cyclic43Blue.Adj 1 a := hclique.1 h1 ha hne
  have hcand : ∀ x : ZMod 43,
      1 ≤ (x - 1).val → (x - 1).val ≤ 8 → cyclic43Blue.Adj 1 x →
        x ∈ ({4, 5, 6, 7, 9} : Finset (ZMod 43)) := by
    decide
  exact ⟨a, ha, hcand a ha1 ha8 hadj, hmin⟩

private lemma min_dist_of_isStandardClique {s : Finset (ZMod 43)}
    (hs : IsStandardClique cyclic43Blue s) {d : ℕ}
    (hd : ∀ w ∈ ({4, 5, 6, 7, 9} : Finset (ZMod 43)), w ∈ s → d ≤ (w - 1).val) :
    ∀ u ∈ s, ∀ v ∈ s, u ≠ v → d ≤ ZMod.cyclicDist u v := by
  obtain ⟨a, ha, ha_mem, hmin⟩ := standard_witness_mem_cases hs
  intro u hu v hv huv
  exact le_trans (hd a ha_mem ha) (hmin u hu v hv huv)

private lemma erase_two_isNClique_three {s : Finset (ZMod 43)}
    (hs : cyclic43Blue.IsNClique 5 s) {a : ZMod 43} (h1 : (1 : ZMod 43) ∈ s)
    (ha : a ∈ s) (hne : a ≠ 1) (K : Finset (ZMod 43))
    (hK : ∀ x : ZMod 43, cyclic43Blue.Adj 1 x → cyclic43Blue.Adj a x → x ∈ K) :
    cyclic43Blue.IsNClique 3 ((s.erase 1).erase a) ∧ (s.erase 1).erase a ⊆ K := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    exact hs.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)) hxy
  · have ha' : a ∈ s.erase 1 := Finset.mem_erase.mpr ⟨hne, ha⟩
    rw [Finset.card_erase_of_mem ha', Finset.card_erase_of_mem h1, hs.2]
  · intro x hx
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    rcases hx with ⟨hxa, hx1, hxs⟩
    exact hK x (hs.1 h1 hxs (Ne.symm hx1)) (hs.1 ha hxs (Ne.symm hxa))

private lemma erase_two_isNClique_three_dist {s : Finset (ZMod 43)}
    (hs : IsStandardClique cyclic43Blue s) {a : ZMod 43} (ha : a ∈ s) (hne : a ≠ 1)
    {d : ℕ} (hd : ∀ w ∈ ({4, 5, 6, 7, 9} : Finset (ZMod 43)), w ∈ s → d ≤ (w - 1).val)
    (R : Finset (ZMod 43))
    (hR : ∀ x : ZMod 43, cyclic43Blue.Adj 1 x → cyclic43Blue.Adj a x →
      d ≤ ZMod.cyclicDist 1 x → d ≤ ZMod.cyclicDist a x → x ∈ R) :
    cyclic43Blue.IsNClique 3 ((s.erase 1).erase a) ∧ (s.erase 1).erase a ⊆ R := by
  rcases (isStandardClique_def cyclic43Blue s).mp hs with ⟨hclique, h1, _⟩
  have hmin := min_dist_of_isStandardClique hs hd
  refine ⟨(erase_two_isNClique_three hclique h1 ha hne Finset.univ (fun _ _ _ ↦
    Finset.mem_univ _)).1, ?_⟩
  intro x hx
  rw [Finset.mem_erase, Finset.mem_erase] at hx
  rcases hx with ⟨hxa, hx1, hxs⟩
  exact hR x (hclique.1 h1 hxs (Ne.symm hx1)) (hclique.1 ha hxs (Ne.symm hxa))
    (hmin 1 h1 x hxs (Ne.symm hx1)) (hmin a ha x hxs (Ne.symm hxa))

private lemma not_isNClique_three_of_symm {a : ZMod 43} {L M : Finset (ZMod 43)}
    (hLM : AreSetsSymmetricAbout 1 a L M) (hdisj : Disjoint L M)
    {t : Finset (ZMod 43)} (ht : cyclic43Blue.IsNClique 3 t) (ht_sub : t ⊆ L ∪ M)
    (hno : ∀ t' : Finset (ZMod 43),
      cyclic43Blue.IsNClique 3 t' → t' ⊆ L ∪ M → 2 ≤ (t' ∩ L).card → False) :
    False := by
  have hunion : t = (t ∩ L) ∪ (t ∩ M) := by
    rw [← Finset.inter_union_distrib_left]
    exact (Finset.inter_eq_left.mpr ht_sub).symm
  have hcard_sum : (t ∩ L).card + (t ∩ M).card = 3 := by
    have hdisj' : Disjoint (t ∩ L) (t ∩ M) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_union_of_disjoint hdisj', ← hunion, ht.2]
  rcases Nat.lt_or_ge (t ∩ L).card 2 with hL_lt | hL
  · have hM : 2 ≤ (t ∩ M).card := by omega
    let f := edgeSymm (1 : ZMod 43) a
    let t' := t.image f
    have hf_inj : Function.Injective f := edgeSymm_injective 1 a
    have hLM_img : L.image f = M := (areSetsSymmetricAbout_def 1 a L M).mp hLM
    have hML_img : M.image f = L := by
      ext x
      rw [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [← hLM_img, Finset.mem_image] at hy
        rcases hy with ⟨z, hz, rfl⟩
        change edgeSymm 1 a (edgeSymm 1 a z) ∈ L
        rw [edgeSymm_edgeSymm]
        exact hz
      · intro hx
        refine ⟨f x, ?_, edgeSymm_edgeSymm 1 a x⟩
        rw [← hLM_img]
        exact Finset.mem_image_of_mem f hx
    have ht'_clique : cyclic43Blue.IsNClique 3 t' := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
        have huv : u ≠ v := fun h ↦ hxy (congrArg f h)
        exact (cyclic43Blue_adj_edgeSymm 1 a u v).mpr (ht.1 hu hv huv)
      · rw [Finset.card_image_of_injective t hf_inj, ht.2]
    have ht'_sub : t' ⊆ L ∪ M := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_union.mp (ht_sub hu) with huL | huM
      · exact Finset.mem_union_right L (hLM_img ▸ Finset.mem_image_of_mem f huL)
      · exact Finset.mem_union_left M (hML_img ▸ Finset.mem_image_of_mem f huM)
    have ht'_L : 2 ≤ (t' ∩ L).card := by
      have himg_sub : (t ∩ M).image f ⊆ t' ∩ L := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        rw [Finset.mem_inter] at hu
        exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem f hu.1,
          hML_img ▸ Finset.mem_image_of_mem f hu.2⟩
      have hcard_img : ((t ∩ M).image f).card = (t ∩ M).card :=
        Finset.card_image_of_injective _ hf_inj
      exact le_trans hM (hcard_img ▸ Finset.card_le_card himg_sub)
    exact hno t' ht'_clique ht'_sub ht'_L
  · exact hno t ht ht_sub hL

private lemma no_common_blue_pair {K t : Finset (ZMod 43)}
    (ht : cyclic43Blue.IsNClique 3 t) (ht_sub : t ⊆ K) {p q : ZMod 43}
    (hp : p ∈ t) (hq : q ∈ t) (hpq : p ≠ q)
    (hnone : ∀ w ∈ K, ¬ (cyclic43Blue.Adj p w ∧ cyclic43Blue.Adj q w)) : False := by
  have hq' : q ∈ t.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hcard : ((t.erase p).erase q).card = 1 := by
    rw [Finset.card_erase_of_mem hq', Finset.card_erase_of_mem hp, ht.2]
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((t.erase p).erase q).card)
  rw [Finset.mem_erase, Finset.mem_erase] at hw
  rcases hw with ⟨hwq, hwp, hwt⟩
  exact hnone w (ht_sub hwt) ⟨ht.1 hp hwt (Ne.symm hwp), ht.1 hq hwt (Ne.symm hwq)⟩

private lemma not_isNClique_three_of_subset_two_nonadj {t : Finset (ZMod 43)}
    (ht : cyclic43Blue.IsNClique 3 t) {x₁ x₂ y₁ y₂ : ZMod 43}
    (ht_sub : t ⊆ {x₁, x₂, y₁, y₂})
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (hnox : ¬ cyclic43Blue.Adj x₁ x₂) (hnoy : ¬ cyclic43Blue.Adj y₁ y₂) : False := by
  have card_le_one : ∀ a b : ZMod 43, a ≠ b → ¬ cyclic43Blue.Adj a b →
      (t ∩ {a, b}).card ≤ 1 := by
    intro a b hab hno
    by_contra hgt
    have h1 : 1 < (t ∩ {a, b}).card := Nat.lt_of_not_ge hgt
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with ⟨hut, rfl | rfl⟩ <;> rcases hv with ⟨hvt, rfl | rfl⟩
    · exact huv rfl
    · exact hno (ht.1 hut hvt huv)
    · exact hno (ht.1 hvt hut huv.symm)
    · exact huv rfl
  have hsub_union : t ⊆ (t ∩ {x₁, x₂}) ∪ (t ∩ {y₁, y₂}) := by
    intro z hz
    have hzm := ht_sub hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    rcases hzm with rfl | rfl | rfl | rfl
    · left; exact ⟨hz, Or.inl rfl⟩
    · left; exact ⟨hz, Or.inr rfl⟩
    · right; exact ⟨hz, Or.inl rfl⟩
    · right; exact ⟨hz, Or.inr rfl⟩
  have hcard := Finset.card_le_card hsub_union
  have hcard_union := Finset.card_union_le (t ∩ {x₁, x₂}) (t ∩ {y₁, y₂})
  have hx1 := card_le_one x₁ x₂ hx hnox
  have hy1 := card_le_one y₁ y₂ hy hnoy
  have ht3 : t.card = 3 := ht.2
  omega

/-! ### Five-Case Analysis of Standard Blue $K_5$'s in `Cyclic(43)` -/

/-- No standard blue 5-clique in $\mathrm{Cyclic}(43)$ contains vertex `4`. -/
theorem not_standard_blueK5_of_four_mem {s : Finset (ZMod 43)}
    (hs : IsStandardClique cyclic43Blue s) (h4 : (4 : ZMod 43) ∈ s) : False := by
  rcases (isStandardClique_def cyclic43Blue s).mp hs with ⟨hclique, h1, _⟩
  let L : Finset (ZMod 43) := {7, 9, 10, 12}
  let M : Finset (ZMod 43) := {36, 38, 39, 41}
  have hK : ∀ x : ZMod 43, cyclic43Blue.Adj 1 x → cyclic43Blue.Adj 4 x → x ∈ L ∪ M := by
    decide
  obtain ⟨ht_clique, ht_sub⟩ :=
    erase_two_isNClique_three hclique h1 h4 (by decide) (L ∪ M) hK
  have hsymm : AreSetsSymmetricAbout 1 4 L M := by
    rw [areSetsSymmetricAbout_def]
    decide
  have hdisj : Disjoint L M := by decide
  refine not_isNClique_three_of_symm hsymm hdisj ht_clique ht_sub ?_
  intro t' ht' ht'_sub hL
  by_cases h7 : (7 : ZMod 43) ∈ t'
  · have h7nb : ∀ x ∈ L ∪ M, x ≠ 7 → cyclic43Blue.Adj 7 x →
        x ∈ ({10, 12, 39, 41} : Finset (ZMod 43)) := by
      decide
    have h7no : ∀ u ∈ ({10, 12, 39, 41} : Finset (ZMod 43)),
        ∀ v ∈ ({10, 12, 39, 41} : Finset (ZMod 43)), u ≠ v → ¬ cyclic43Blue.Adj u v := by
      decide
    have hcard : (t'.erase 7).card = 2 := by
      rw [Finset.card_erase_of_mem h7, ht'.2]
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (t'.erase 7).card)
    rw [Finset.mem_erase] at hu hv
    exact h7no u (h7nb u (ht'_sub hu.2) hu.1 (ht'.1 h7 hu.2 (Ne.symm hu.1)))
      v (h7nb v (ht'_sub hv.2) hv.1 (ht'.1 h7 hv.2 (Ne.symm hv.1))) huv
      (ht'.1 hu.2 hv.2 huv)
  · by_cases h9 : (9 : ZMod 43) ∈ t'
    · have h9nb : ∀ x ∈ L ∪ M, x ≠ 9 → cyclic43Blue.Adj 9 x →
          x ∈ ({12, 41} : Finset (ZMod 43)) := by
        decide
      have herase_sub : t'.erase 9 ⊆ ({12, 41} : Finset (ZMod 43)) := by
        intro x hx
        rw [Finset.mem_erase] at hx
        exact h9nb x (ht'_sub hx.2) hx.1 (ht'.1 h9 hx.2 (Ne.symm hx.1))
      have herase_eq : t'.erase 9 = {12, 41} := by
        refine Finset.eq_of_subset_of_card_le herase_sub ?_
        rw [Finset.card_erase_of_mem h9, ht'.2]
        decide
      have h12 : (12 : ZMod 43) ∈ t' :=
        Finset.mem_of_mem_erase (by rw [herase_eq]; decide)
      have h41 : (41 : ZMod 43) ∈ t' :=
        Finset.mem_of_mem_erase (by rw [herase_eq]; decide)
      exact (by decide : ¬ cyclic43Blue.Adj 12 41) (ht'.1 h12 h41 (by decide))
    · have hsubL : t' ∩ L ⊆ ({10, 12} : Finset (ZMod 43)) := by
        intro x hx
        rw [Finset.mem_inter] at hx
        have hmem := hx.2
        simp only [L, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact absurd hx.1 h7
        · exact absurd hx.1 h9
        · simp
        · simp
      have heqL : t' ∩ L = {10, 12} := by
        refine Finset.eq_of_subset_of_card_le hsubL ?_
        exact le_trans (by decide) hL
      have h10 : (10 : ZMod 43) ∈ t' :=
        (Finset.mem_inter.mp (by rw [heqL]; decide)).1
      have h12 : (12 : ZMod 43) ∈ t' :=
        (Finset.mem_inter.mp (by rw [heqL]; decide)).1
      exact (by decide : ¬ cyclic43Blue.Adj 10 12) (ht'.1 h10 h12 (by decide))

/-- No standard blue 5-clique in $\mathrm{Cyclic}(43)$ contains vertex `5` while omitting `4`. -/
theorem not_standard_blueK5_of_five_mem {s : Finset (ZMod 43)}
    (hs : IsStandardClique cyclic43Blue s) (h5 : (5 : ZMod 43) ∈ s)
    (h4 : (4 : ZMod 43) ∉ s) : False := by
  let L : Finset (ZMod 43) := {9, 10, 16, 20}
  let M : Finset (ZMod 43) := {29, 33, 39, 40}
  have hd : ∀ w ∈ ({4, 5, 6, 7, 9} : Finset (ZMod 43)), w ∈ s → 4 ≤ (w - 1).val := by
    intro w hw hws
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact absurd hws h4
    · decide
    · decide
    · decide
    · decide
  have hR : ∀ x : ZMod 43, cyclic43Blue.Adj 1 x → cyclic43Blue.Adj 5 x →
      4 ≤ ZMod.cyclicDist 1 x → 4 ≤ ZMod.cyclicDist 5 x → x ∈ L ∪ M := by
    decide
  obtain ⟨ht_clique, ht_sub⟩ :=
    erase_two_isNClique_three_dist hs h5 (by decide) hd (L ∪ M) hR
  have hsymm : AreSetsSymmetricAbout 1 5 L M := by
    rw [areSetsSymmetricAbout_def]
    decide
  have hdisj : Disjoint L M := by decide
  refine not_isNClique_three_of_symm hsymm hdisj ht_clique ht_sub ?_
  intro t' ht' ht'_sub hL
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (t' ∩ L).card)
  rw [Finset.mem_inter] at hu hv
  have hpair : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → cyclic43Blue.Adj x y →
      (x = 10 ∧ y = 16) ∨ (x = 16 ∧ y = 10) ∨
      (x = 9 ∧ y = 20) ∨ (x = 20 ∧ y = 9) ∨
      (x = 16 ∧ y = 20) ∨ (x = 20 ∧ y = 16) := by
    decide
  have hno10_16 : ∀ w ∈ L ∪ M, ¬ (cyclic43Blue.Adj 10 w ∧ cyclic43Blue.Adj 16 w) := by decide
  have hno9_20 : ∀ w ∈ L ∪ M, ¬ (cyclic43Blue.Adj 9 w ∧ cyclic43Blue.Adj 20 w) := by decide
  have hno16_20 : ∀ w ∈ L ∪ M, ¬ (cyclic43Blue.Adj 16 w ∧ cyclic43Blue.Adj 20 w) := by decide
  rcases hpair u hu.2 v hv.2 huv (ht'.1 hu.1 hv.1 huv) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact no_common_blue_pair ht' ht'_sub hu.1 hv.1 huv hno10_16
  · exact no_common_blue_pair ht' ht'_sub hv.1 hu.1 huv.symm hno10_16
  · exact no_common_blue_pair ht' ht'_sub hu.1 hv.1 huv hno9_20
  · exact no_common_blue_pair ht' ht'_sub hv.1 hu.1 huv.symm hno9_20
  · exact no_common_blue_pair ht' ht'_sub hu.1 hv.1 huv hno16_20
  · exact no_common_blue_pair ht' ht'_sub hv.1 hu.1 huv.symm hno16_20

/-- No standard blue 5-clique in $\mathrm{Cyclic}(43)$ contains vertex `6` while omitting `4` and
`5`. -/
theorem not_standard_blueK5_of_six_mem {s : Finset (ZMod 43)}
    (hs : IsStandardClique cyclic43Blue s) (h6 : (6 : ZMod 43) ∈ s)
    (h4 : (4 : ZMod 43) ∉ s) (h5 : (5 : ZMod 43) ∉ s) : False := by
  have hd : ∀ w ∈ ({4, 5, 6, 7, 9} : Finset (ZMod 43)), w ∈ s → 5 ≤ (w - 1).val := by
    intro w hw hws
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact absurd hws h4
    · exact absurd hws h5
    · decide
    · decide
    · decide
  have hR : ∀ x : ZMod 43, cyclic43Blue.Adj 1 x → cyclic43Blue.Adj 6 x →
      5 ≤ ZMod.cyclicDist 1 x → 5 ≤ ZMod.cyclicDist 6 x →
        x ∈ ({12, 25, 38} : Finset (ZMod 43)) := by
    decide
  obtain ⟨ht_clique, ht_sub⟩ :=
    erase_two_isNClique_three_dist hs h6 (by decide) hd {12, 25, 38} hR
  have ht_eq : (s.erase 1).erase 6 = {12, 25, 38} := by
    refine Finset.eq_of_subset_of_card_le ht_sub ?_
    rw [ht_clique.2]
    decide
  have h12 : (12 : ZMod 43) ∈ (s.erase 1).erase 6 := ht_eq.symm ▸ by decide
  have h25 : (25 : ZMod 43) ∈ (s.erase 1).erase 6 := ht_eq.symm ▸ by decide
  exact (by decide : ¬ cyclic43Blue.Adj 12 25) (ht_clique.1 h12 h25 (by decide))

/-- No standard blue 5-clique in $\mathrm{Cyclic}(43)$ contains vertex `7` while omitting `4`, `5`,
and `6`. -/
theorem not_standard_blueK5_of_seven_mem {s : Finset (ZMod 43)}
    (hs : IsStandardClique cyclic43Blue s) (h7 : (7 : ZMod 43) ∈ s)
    (h4 : (4 : ZMod 43) ∉ s) (h5 : (5 : ZMod 43) ∉ s)
    (h6 : (6 : ZMod 43) ∉ s) : False := by
  have hd : ∀ w ∈ ({4, 5, 6, 7, 9} : Finset (ZMod 43)), w ∈ s → 6 ≤ (w - 1).val := by
    intro w hw hws
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact absurd hws h4
    · exact absurd hws h5
    · exact absurd hws h6
    · decide
    · decide
  have hR : ∀ x : ZMod 43, cyclic43Blue.Adj 1 x → cyclic43Blue.Adj 7 x →
      6 ≤ ZMod.cyclicDist 1 x → 6 ≤ ZMod.cyclicDist 7 x →
        x ∈ ({16, 18, 33, 35} : Finset (ZMod 43)) := by
    decide
  obtain ⟨ht_clique, ht_sub⟩ :=
    erase_two_isNClique_three_dist hs h7 (by decide) hd {16, 18, 33, 35} hR
  exact not_isNClique_three_of_subset_two_nonadj ht_clique ht_sub
    (by decide) (by decide) (by decide) (by decide)

/-- No standard blue 5-clique in $\mathrm{Cyclic}(43)$ contains vertex `9` while omitting `4`, `5`,
`6`, and `7`. -/
theorem not_standard_blueK5_of_nine_mem {s : Finset (ZMod 43)}
    (hs : IsStandardClique cyclic43Blue s) (h9 : (9 : ZMod 43) ∈ s)
    (h4 : (4 : ZMod 43) ∉ s) (h5 : (5 : ZMod 43) ∉ s)
    (h6 : (6 : ZMod 43) ∉ s) (h7 : (7 : ZMod 43) ∉ s) : False := by
  have hd : ∀ w ∈ ({4, 5, 6, 7, 9} : Finset (ZMod 43)), w ∈ s → 8 ≤ (w - 1).val := by
    intro w hw hws
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact absurd hws h4
    · exact absurd hws h5
    · exact absurd hws h6
    · exact absurd hws h7
    · decide
  have hR : ∀ x : ZMod 43, cyclic43Blue.Adj 1 x → cyclic43Blue.Adj 9 x →
      8 ≤ ZMod.cyclicDist 1 x → 8 ≤ ZMod.cyclicDist 9 x →
        x ∈ ({18, 20, 33, 35} : Finset (ZMod 43)) := by
    decide
  obtain ⟨ht_clique, ht_sub⟩ :=
    erase_two_isNClique_three_dist hs h9 (by decide) hd {18, 20, 33, 35} hR
  exact not_isNClique_three_of_subset_two_nonadj ht_clique ht_sub
    (by decide) (by decide) (by decide) (by decide)

/-- There are no standard blue 5-cliques in $\mathrm{Cyclic}(43)$. -/
theorem not_isStandardClique_cyclic43Blue (s : Finset (ZMod 43)) :
    ¬ IsStandardClique cyclic43Blue s := by
  intro hs
  obtain ⟨a, ha, ha_mem, _⟩ := standard_witness_mem_cases hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
  by_cases h4 : (4 : ZMod 43) ∈ s
  · exact not_standard_blueK5_of_four_mem hs h4
  · by_cases h5 : (5 : ZMod 43) ∈ s
    · exact not_standard_blueK5_of_five_mem hs h5 h4
    · by_cases h6 : (6 : ZMod 43) ∈ s
      · exact not_standard_blueK5_of_six_mem hs h6 h4 h5
      · by_cases h7 : (7 : ZMod 43) ∈ s
        · exact not_standard_blueK5_of_seven_mem hs h7 h4 h5 h6
        · have h9 : (9 : ZMod 43) ∈ s := by
            rcases ha_mem with rfl | rfl | rfl | rfl | rfl
            · exact absurd ha h4
            · exact absurd ha h5
            · exact absurd ha h6
            · exact absurd ha h7
            · exact ha
          exact not_standard_blueK5_of_nine_mem hs h9 h4 h5 h6 h7

/-- The blue graph `cyclic43Blue` of $\mathrm{Cyclic}(43)$ contains no 5-clique. -/
theorem cyclic43Blue_cliqueFree_five : cyclic43Blue.CliqueFree 5 := by
  intro s hs
  obtain ⟨d, hd⟩ := exists_standard_of_isNClique_five cyclic43Blue_adj_add_right hs
  exact not_isStandardClique_cyclic43Blue (s.image (· + d)) hd

end Papers.arxiv_2212_12630
