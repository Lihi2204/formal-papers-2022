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
import Mathlib.Tactic.Abel

/-!
# Elimination of Blue $K_5$'s Using Colour-Changed Edges in Exoo's Graph

This module formalizes Section 5 (`Checking blue K_5's in Exoo(42)`) of `arXiv:2212.12630`, proving
that none of the 16 colour-changed edges from $\mathrm{Cyclic}(43)$ to $\mathrm{Exoo}(42)$ can
belong
to a blue $K_5$ in $\mathrm{Exoo}(42)$ (and, for the 15 consecutive colour-changed edges, not even
in $\mathrm{Exoo}(43)$ with vertex `0` retained). Consequently, every blue $K_5$ in
$\mathrm{Exoo}(43)$ either is already a blue $K_5$ in $\mathrm{Cyclic}(43)$ or contains
`{0, 11, 32}`, and every blue $K_5$ in $\mathrm{Exoo}(42)$ must already be a blue $K_5$ in
$\mathrm{Cyclic}(43)$.

## Main declarations

- **Common blue neighbours for consecutive colour-changed edges**:
  `exoo43Blue_adj_consecFlip`, `filter_exoo43Blue_consec`,
  `no_colorChange_in_commonBlueNeighborsConsec`, and
  `exoo43Blue_adj_iff_cyclic43Blue_of_mem_commonBlueNeighborsConsec`.
- **Exclusion of consecutive colour-changed edges from blue $K_5$'s**:
  `not_isNClique_exoo43Blue_of_consecFlip`, `not_isNClique_exoo42Blue_of_consecFlip`, and
  `not_isNClique_exoo42Blue_edge_four_five`.
- **Counterexample when flipping `s(0, 1)`**:
  `isNClique_exoo43Blue_flip_zero_one`.
- **Exclusion of the edge `s(11, 32)` from blue $K_5$'s**:
  `commonBlueNeighbors1132`, `commonBlueNeighbors1132_def`, `card_commonBlueNeighbors1132`,
  `filter_exoo43Blue_11_32`, `areSetsSymmetricAbout_11_32`,
  `no_colorChange_in_commonBlueNeighbors1132`,
  `exoo43Blue_adj_iff_cyclic43Blue_of_mem_commonBlueNeighbors1132`,
  `not_isNClique_exoo43Blue_11_32_of_zero_notMem`, and `not_isNClique_exoo42Blue_edge_11_32`.
- **Reduction to `cyclic43Blue`**:
  `isNClique_exoo43Blue_image_of_exoo42Blue`, `isNClique_exoo43Blue_imp_cyclic_or_zero_11_32`,
  and `isNClique_exoo42Blue_imp_cyclic43Blue`.
-/

public section

namespace Papers.arxiv_2212_12630

/-! ### 1. Lifting Cliques from `exoo42Blue` to `exoo43Blue` -/

section LiftCliques

/-- Any `n`-clique in `exoo42Blue` maps under `Subtype.val` to an `n`-clique in `exoo43Blue`. -/
theorem isNClique_exoo43Blue_image_of_exoo42Blue {n : ℕ}
    {s : Finset { v : ZMod 43 // v ≠ 0 }} (hs : exoo42Blue.IsNClique n s) :
    exoo43Blue.IsNClique n (s.image Subtype.val) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h ↦ hne (congrArg Subtype.val h)
    exact (exoo42Blue_adj_iff u v).mp (hs.1 hu hv huv)
  · rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact hs.2

private lemma zero_notMem_image_subtypeVal (s : Finset { v : ZMod 43 // v ≠ 0 }) :
    (0 : ZMod 43) ∉ s.image Subtype.val := by
  rw [Finset.mem_image]
  rintro ⟨v, _, hv0⟩
  exact v.2 hv0

end LiftCliques

/-! ### 2. Consecutive Colour-Changed Edges (`\label{8vertices}`, `\label{blueconsec}`) -/

section ConsecutiveColorChanges

private lemma not_exoo43Blue_adj_add_two (x : ZMod 43) : ¬ exoo43Blue.Adj x (x + 2) := by
  have hall : ∀ y : ZMod 43, ¬ exoo43Blue.Adj y (y + 2) := by decide
  exact hall x

private lemma eq_add_or_sub_one_of_mem_colorChangeEdges {x y : ZMod 43}
    (hx11 : x ≠ 11) (hx32 : x ≠ 32) (hce : s(x, y) ∈ colorChangeEdges) :
    y = x + 1 ∨ y = x - 1 := by
  rw [colorChangeEdges_def, Finset.mem_insert, Finset.mem_image] at hce
  rcases hce with h11 | ⟨c, _, hceq⟩
  · rw [Sym2.eq_iff] at h11
    rcases h11 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact absurd rfl hx11
    · exact absurd rfl hx32
  · rw [Sym2.eq_iff] at hceq
    rcases hceq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · right
      abel

private lemma mem_commonBlueNeighborsConsec_iff_sub (a u : ZMod 43) :
    u ∈ commonBlueNeighborsConsec a ↔ u - a ∈ commonBlueNeighborsConsec 0 := by
  have ha := Finset.ext_iff.mp (filter_cyclic43Blue_consec a) u
  have h0 := Finset.ext_iff.mp (filter_cyclic43Blue_consec 0) (u - a)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha h0
  have h1 : cyclic43Blue.Adj a u ↔ cyclic43Blue.Adj 0 (u - a) := by
    have h := cyclic43Blue_adj_add_right a u (-a)
    simpa [sub_eq_add_neg] using h.symm
  have h2 : cyclic43Blue.Adj (a + 1) u ↔ cyclic43Blue.Adj 1 (u - a) := by
    have h := cyclic43Blue_adj_add_right (a + 1) u (-a)
    have hleft : a + 1 + -a = 1 := by abel
    rw [hleft, ← sub_eq_add_neg] at h
    exact h.symm
  rw [zero_add] at h0
  rw [← ha, ← h0, h1, h2]

/-- Every consecutive colour-changed edge `s(a, a + 1)` with `a ∈ consecFlipStarts` is an edge of
`exoo43Blue`. -/
theorem exoo43Blue_adj_consecFlip : ∀ a ∈ consecFlipStarts, exoo43Blue.Adj a (a + 1) := by
  intro a ha
  rw [exoo43Blue_adj_iff, colorChangeEdges_def, Finset.mem_insert, Finset.mem_image]
  exact Or.inr (Or.inr ⟨a, ha, rfl⟩)

/-- For every consecutive colour-changed edge start `a ∈ consecFlipStarts`, the vertices forming
blue edges in `exoo43Blue` with both `a` and `a + 1` are precisely `commonBlueNeighborsConsec a`.
-/
theorem filter_exoo43Blue_consec {a : ZMod 43} (ha : a ∈ consecFlipStarts) :
    Finset.univ.filter (fun b ↦ exoo43Blue.Adj a b ∧ exoo43Blue.Adj (a + 1) b) =
      commonBlueNeighborsConsec a := by
  have hne : ∀ x ∈ consecFlipStarts, x ≠ 11 ∧ x ≠ 32 ∧ x + 1 ≠ 11 ∧ x + 1 ≠ 32 := by decide
  obtain ⟨ha11, ha32, ha1_11, ha1_32⟩ := hne a ha
  rw [← filter_cyclic43Blue_consec a]
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hab, ha1b⟩
    rcases (exoo43Blue_adj_iff a b).mp hab with hcab | hce_ab
    · rcases (exoo43Blue_adj_iff (a + 1) b).mp ha1b with hca1b | hce_a1b
      · exact ⟨hcab, hca1b⟩
      · exfalso
        rcases eq_add_or_sub_one_of_mem_colorChangeEdges ha1_11 ha1_32 hce_a1b with rfl | hb
        · have h2 : (a + 1) + 1 = a + 2 := by abel
          rw [h2] at hab
          exact not_exoo43Blue_adj_add_two a hab
        · have hba : b = a := by rw [hb]; abel
          subst hba
          exact hab.ne rfl
    · exfalso
      rcases eq_add_or_sub_one_of_mem_colorChangeEdges ha11 ha32 hce_ab with rfl | rfl
      · exact ha1b.ne rfl
      · have hsub : a + 1 = (a - 1) + 2 := by abel
        rw [hsub] at ha1b
        exact not_exoo43Blue_adj_add_two (a - 1) ha1b.symm
  · rintro ⟨hcab, hca1b⟩
    exact ⟨(exoo43Blue_adj_iff a b).mpr (Or.inl hcab),
      (exoo43Blue_adj_iff (a + 1) b).mpr (Or.inl hca1b)⟩

/-- For every `a ∈ consecFlipStarts`, no pair of vertices in `commonBlueNeighborsConsec a` is a
colour-changed edge. -/
theorem no_colorChange_in_commonBlueNeighborsConsec {a : ZMod 43} (ha : a ∈ consecFlipStarts)
    {u v : ZMod 43} (hu : u ∈ commonBlueNeighborsConsec a)
    (hv : v ∈ commonBlueNeighborsConsec a) : s(u, v) ∉ colorChangeEdges := by
  intro hce
  rw [colorChangeEdges_def, Finset.mem_insert, Finset.mem_image] at hce
  have hu0 : u - a ∈ commonBlueNeighborsConsec 0 :=
    (mem_commonBlueNeighborsConsec_iff_sub a u).mp hu
  have hv0 : v - a ∈ commonBlueNeighborsConsec 0 :=
    (mem_commonBlueNeighborsConsec_iff_sub a v).mp hv
  rcases hce with h11 | ⟨c, hc, hceq⟩
  · have hdist11 : ZMod.cyclicDist u v = 21 := by
      rw [Sym2.eq_iff] at h11
      rcases h11 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hle : ∀ x ∈ commonBlueNeighborsConsec 0, ∀ y ∈ commonBlueNeighborsConsec 0,
        ZMod.cyclicDist x y ≤ 17 := by decide
    have hsub : ZMod.cyclicDist (u - a) (v - a) = ZMod.cyclicDist u v :=
      ZMod.cyclicDist_sub_right u v a
    have h17 := hle (u - a) hu0 (v - a) hv0
    omega
  · have hc0 : c - a ∈ commonBlueNeighborsConsec 0 ∧
        (c - a) + 1 ∈ commonBlueNeighborsConsec 0 := by
      rw [Sym2.eq_iff] at hceq
      rcases hceq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨hu0, ?_⟩
        have h : c + 1 - a = (c - a) + 1 := by abel
        simpa [h] using hv0
      · refine ⟨hv0, ?_⟩
        have h : c + 1 - a = (c - a) + 1 := by abel
        simpa [h] using hu0
    have hconsec0 : ∀ x ∈ commonBlueNeighborsConsec 0,
        x + 1 ∈ commonBlueNeighborsConsec 0 → x ∈ ({4, 5, 38, 39} : Finset (ZMod 43)) := by
      decide
    have hmem := hconsec0 (c - a) hc0.1 hc0.2
    have hdisj : ∀ x ∈ consecFlipStarts,
        x + 4 ∉ consecFlipStarts ∧ x + 5 ∉ consecFlipStarts ∧
          x + 38 ∉ consecFlipStarts ∧ x + 39 ∉ consecFlipStarts := by
      decide
    obtain ⟨h4, h5, h38, h39⟩ := hdisj a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · have : c = a + 4 := eq_add_of_sub_eq' h
      exact h4 (this ▸ hc)
    · have : c = a + 5 := eq_add_of_sub_eq' h
      exact h5 (this ▸ hc)
    · have : c = a + 38 := eq_add_of_sub_eq' h
      exact h38 (this ▸ hc)
    · have : c = a + 39 := eq_add_of_sub_eq' h
      exact h39 (this ▸ hc)

/-- Inside `commonBlueNeighborsConsec a` (for `a ∈ consecFlipStarts`), adjacency in `exoo43Blue`
coincides with adjacency in `cyclic43Blue`. -/
theorem exoo43Blue_adj_iff_cyclic43Blue_of_mem_commonBlueNeighborsConsec {a : ZMod 43}
    (ha : a ∈ consecFlipStarts) {u v : ZMod 43} (hu : u ∈ commonBlueNeighborsConsec a)
    (hv : v ∈ commonBlueNeighborsConsec a) : exoo43Blue.Adj u v ↔ cyclic43Blue.Adj u v := by
  rw [exoo43Blue_adj_iff]
  exact or_iff_left (no_colorChange_in_commonBlueNeighborsConsec ha hu hv)

private lemma card_inter_le_one_of_no_adj {G : SimpleGraph (ZMod 43)}
    {t B : Finset (ZMod 43)} (ht : G.IsClique t)
    (hno : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ G.Adj x y) : (t ∩ B).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hne
  rw [Finset.mem_inter] at hx hy
  exact hno x hx.2 y hy.2 hne (ht hx.1 hy.1 hne)

private lemma not_isNClique_cyclic43Blue_three_of_subset_commonBlueNeighborsConsec_zero
    {t : Finset (ZMod 43)} (ht_sub : t ⊆ commonBlueNeighborsConsec 0)
    (ht : cyclic43Blue.IsNClique 3 t) : False := by
  let L0 : Finset (ZMod 43) := {4, 5, 6}
  let M0 : Finset (ZMod 43) := {38, 39, 40}
  have hcover : commonBlueNeighborsConsec 0 ⊆ insert 9 (insert 35 (L0 ∪ M0)) := by decide
  have hnoL : ∀ x ∈ L0, ∀ y ∈ L0, x ≠ y → ¬ cyclic43Blue.Adj x y := by decide
  have hnoM : ∀ x ∈ M0, ∀ y ∈ M0, x ≠ y → ¬ cyclic43Blue.Adj x y := by decide
  have h9M : ∀ y ∈ M0, ¬ cyclic43Blue.Adj 9 y := by decide
  have hL35 : ∀ x ∈ L0, ¬ cyclic43Blue.Adj x 35 := by decide
  have h9_notin_M : (9 : ZMod 43) ∉ M0 := by decide
  have h35_notin_L : (35 : ZMod 43) ∉ L0 := by decide
  have hL_le1 : (t ∩ L0).card ≤ 1 := card_inter_le_one_of_no_adj ht.1 hnoL
  have hM_le1 : (t ∩ M0).card ≤ 1 := card_inter_le_one_of_no_adj ht.1 hnoM
  have h9_disj : (9 : ZMod 43) ∈ t → t ∩ M0 = ∅ := by
    intro h9
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rw [Finset.mem_inter] at hy
    have hne : (9 : ZMod 43) ≠ y := fun h ↦ h9_notin_M (h ▸ hy.2)
    exact h9M y hy.2 (ht.1 h9 hy.1 hne)
  have h35_disj : (35 : ZMod 43) ∈ t → t ∩ L0 = ∅ := by
    intro h35
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_inter] at hx
    have hne : x ≠ 35 := fun h ↦ h35_notin_L (h ▸ hx.2)
    exact hL35 x hx.2 (ht.1 hx.1 h35 hne)
  have hboth : (9 : ZMod 43) ∈ t → (35 : ZMod 43) ∈ t → False := by
    intro h9 h35
    have hdisjM : t ∩ M0 = ∅ := h9_disj h9
    have hdisjL : t ∩ L0 = ∅ := h35_disj h35
    have hsub : t ⊆ {9, 35} := by
      intro z hz
      have hzc := hcover (ht_sub hz)
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hzc ⊢
      rcases hzc with rfl | rfl | hzL | hzM
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (Finset.mem_inter.mpr ⟨hz, hzL⟩) (by rw [hdisjL]; simp)
      · exact absurd (Finset.mem_inter.mpr ⟨hz, hzM⟩) (by rw [hdisjM]; simp)
    have hcard : t.card ≤ 2 :=
      le_trans (Finset.card_le_card hsub) (by decide)
    have ht3 := ht.2
    omega
  by_cases h9 : (9 : ZMod 43) ∈ t
  · have h35 : (35 : ZMod 43) ∉ t := fun h ↦ hboth h9 h
    have hdisjM : t ∩ M0 = ∅ := h9_disj h9
    have hsub : t ⊆ insert 9 L0 := by
      intro z hz
      have hzc := hcover (ht_sub hz)
      simp only [Finset.mem_insert, Finset.mem_union] at hzc ⊢
      rcases hzc with rfl | rfl | hzL | hzM
      · exact Or.inl rfl
      · exact absurd hz h35
      · exact Or.inr hzL
      · exact absurd (Finset.mem_inter.mpr ⟨hz, hzM⟩) (by rw [hdisjM]; simp)
    have herase : t.erase 9 ⊆ t ∩ L0 := by
      intro z hz
      rw [Finset.mem_erase] at hz
      exact Finset.mem_inter.mpr ⟨hz.2, Finset.mem_of_mem_insert_of_ne (hsub hz.2) hz.1⟩
    have hcard : (t.erase 9).card ≤ 1 := le_trans (Finset.card_le_card herase) hL_le1
    rw [Finset.card_erase_of_mem h9, ht.2] at hcard
    omega
  · by_cases h35 : (35 : ZMod 43) ∈ t
    · have hdisjL : t ∩ L0 = ∅ := h35_disj h35
      have hsub : t ⊆ insert 35 M0 := by
        intro z hz
        have hzc := hcover (ht_sub hz)
        simp only [Finset.mem_insert, Finset.mem_union] at hzc ⊢
        rcases hzc with rfl | rfl | hzL | hzM
        · exact absurd hz h9
        · exact Or.inl rfl
        · exact absurd (Finset.mem_inter.mpr ⟨hz, hzL⟩) (by rw [hdisjL]; simp)
        · exact Or.inr hzM
      have herase : t.erase 35 ⊆ t ∩ M0 := by
        intro z hz
        rw [Finset.mem_erase] at hz
        exact Finset.mem_inter.mpr ⟨hz.2, Finset.mem_of_mem_insert_of_ne (hsub hz.2) hz.1⟩
      have hcard : (t.erase 35).card ≤ 1 := le_trans (Finset.card_le_card herase) hM_le1
      rw [Finset.card_erase_of_mem h35, ht.2] at hcard
      omega
    · have hsub : t ⊆ (t ∩ L0) ∪ (t ∩ M0) := by
        intro z hz
        have hzc := hcover (ht_sub hz)
        simp only [Finset.mem_insert, Finset.mem_union] at hzc
        rcases hzc with rfl | rfl | hzL | hzM
        · exact absurd hz h9
        · exact absurd hz h35
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hzL⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, hzM⟩)
      have hcard : t.card ≤ (t ∩ L0).card + (t ∩ M0).card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      rw [ht.2] at hcard
      omega

/-- No consecutive colour-changed edge `s(a, a + 1)` with `a ∈ consecFlipStarts` can belong to
a 5-clique in `exoo43Blue`. -/
theorem not_isNClique_exoo43Blue_of_consecFlip {a : ZMod 43} (ha : a ∈ consecFlipStarts)
    {s : Finset (ZMod 43)} (hs : exoo43Blue.IsNClique 5 s) (ha_mem : a ∈ s)
    (ha1_mem : a + 1 ∈ s) : False := by
  let t : Finset (ZMod 43) := (s.erase a).erase (a + 1)
  have ha_ne : a + 1 ≠ a := by
    intro h
    have h01 : a + 1 = a + 0 := by simpa using h
    exact absurd (add_left_cancel h01) (by decide)
  have ha1_erase : a + 1 ∈ s.erase a := Finset.mem_erase.mpr ⟨ha_ne, ha1_mem⟩
  have ht_card : t.card = 3 := by
    dsimp [t]
    rw [Finset.card_erase_of_mem ha1_erase, Finset.card_erase_of_mem ha_mem, hs.2]
  have ht_sub : t ⊆ commonBlueNeighborsConsec a := by
    intro b hb
    have hb_erase : b ∈ s.erase a := (Finset.mem_erase.mp hb).2
    have hba1 : b ≠ a + 1 := (Finset.mem_erase.mp hb).1
    have hba : b ≠ a := (Finset.mem_erase.mp hb_erase).1
    have hbs : b ∈ s := (Finset.mem_erase.mp hb_erase).2
    have hadj_a : exoo43Blue.Adj a b := hs.1 ha_mem hbs hba.symm
    have hadj_a1 : exoo43Blue.Adj (a + 1) b := hs.1 ha1_mem hbs hba1.symm
    have hmem := Finset.ext_iff.mp (filter_exoo43Blue_consec ha) b
    exact hmem.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hadj_a, hadj_a1⟩)
  have ht_clique : cyclic43Blue.IsNClique 3 t := by
    refine ⟨?_, ht_card⟩
    intro u hu v hv huv
    have hus : u ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
    have hvs : v ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
    exact (exoo43Blue_adj_iff_cyclic43Blue_of_mem_commonBlueNeighborsConsec
      ha (ht_sub hu) (ht_sub hv)).mp (hs.1 hus hvs huv)
  let t0 : Finset (ZMod 43) := t.image (· - a)
  have ht0_sub : t0 ⊆ commonBlueNeighborsConsec 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    exact (mem_commonBlueNeighborsConsec_iff_sub a u).mp (ht_sub hu)
  have ht0_clique : cyclic43Blue.IsNClique 3 t0 := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h ↦ hxy (congrArg (· - a) h)
      have h1 : cyclic43Blue.Adj u v := ht_clique.1 hu hv huv
      simpa [sub_eq_add_neg] using (cyclic43Blue_adj_add_right u v (-a)).mpr h1
    · rw [Finset.card_image_of_injective _ (fun x y h ↦ sub_left_inj.mp h)]
      exact ht_clique.2
  exact not_isNClique_cyclic43Blue_three_of_subset_commonBlueNeighborsConsec_zero
    ht0_sub ht0_clique

/-- No consecutive colour-changed edge `s(a, a + 1)` with `a ∈ consecFlipStarts` can belong to
a 5-clique in `exoo42Blue`. -/
theorem not_isNClique_exoo42Blue_of_consecFlip {a : ZMod 43} (ha : a ∈ consecFlipStarts)
    {s : Finset { v : ZMod 43 // v ≠ 0 }} (hs : exoo42Blue.IsNClique 5 s)
    (ha_mem : a ∈ s.image Subtype.val) (ha1_mem : a + 1 ∈ s.image Subtype.val) : False :=
  not_isNClique_exoo43Blue_of_consecFlip ha (isNClique_exoo43Blue_image_of_exoo42Blue hs)
    ha_mem ha1_mem

/-- Example: the blue edge `s(4, 5)` is not part of any 5-clique in `exoo42Blue`. -/
theorem not_isNClique_exoo42Blue_edge_four_five {s : Finset { v : ZMod 43 // v ≠ 0 }}
    (hs : exoo42Blue.IsNClique 5 s) (h4 : (4 : ZMod 43) ∈ s.image Subtype.val)
    (h5 : (5 : ZMod 43) ∈ s.image Subtype.val) : False := by
  have h41 : (4 : ZMod 43) + 1 = 5 := by decide
  exact not_isNClique_exoo42Blue_of_consecFlip (a := 4) (by decide) hs h4 (h41.symm ▸ h5)

end ConsecutiveColorChanges

/-! ### 3. Remark on Flipping `s(0, 1)` -/

section FlipZeroOneRemark

private lemma isNClique_exoo43Blue_flip_zero_one_aux (S : Finset (ZMod 43))
    (hcard : S.card = 5)
    (hadj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      exoo43Blue.Adj u v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) :
    (exoo43Blue ⊔ SimpleGraph.fromEdgeSet ({s(0, 1)} : Set (Sym2 (ZMod 43)))).IsNClique 5 S := by
  refine ⟨?_, hcard⟩
  intro u hu v hv huv
  rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
  rcases hadj u hu v hv huv with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨rfl, huv⟩
  · exact Or.inr ⟨Sym2.eq_swap, huv⟩

/-- If `s(0, 1)` were also flipped to blue in `exoo43Blue`, then both `{0, 1, 4, 5, 39}` and
`{0, 1, 4, 5, 9}` would form blue 5-cliques. -/
theorem isNClique_exoo43Blue_flip_zero_one :
    let G := exoo43Blue ⊔ SimpleGraph.fromEdgeSet ({s(0, 1)} : Set (Sym2 (ZMod 43)));
    G.IsNClique 5 ({0, 1, 4, 5, 39} : Finset (ZMod 43)) ∧
      G.IsNClique 5 ({0, 1, 4, 5, 9} : Finset (ZMod 43)) := by
  refine ⟨isNClique_exoo43Blue_flip_zero_one_aux _ (by decide) (by decide),
    isNClique_exoo43Blue_flip_zero_one_aux _ (by decide) (by decide)⟩

end FlipZeroOneRemark

/-! ### 4. The Edge `s(11, 32)` (`\label{blue1132}`) and Section 5 Reduction -/

section Edge1132AndReduction

/-- The eight nonzero vertices in `ZMod 43` forming blue edges with both `11` and `32` in
`exoo43Blue`. -/
@[expose] def commonBlueNeighbors1132 : Finset (ZMod 43) :=
  {6, 8, 15, 17, 26, 28, 35, 37}

/-- Unfolding lemma for `commonBlueNeighbors1132`. -/
lemma commonBlueNeighbors1132_def :
    commonBlueNeighbors1132 = {6, 8, 15, 17, 26, 28, 35, 37} :=
  rfl

/-- There are 8 nonzero common blue neighbours of `11` and `32`. -/
theorem card_commonBlueNeighbors1132 : commonBlueNeighbors1132.card = 8 := by
  decide

/-- In `exoo43Blue`, the vertices adjacent to both `11` and `32` are `0` together with the eight
vertices in `commonBlueNeighbors1132`. -/
theorem filter_exoo43Blue_11_32 :
    Finset.univ.filter (fun b ↦ exoo43Blue.Adj 11 b ∧ exoo43Blue.Adj 32 b) =
      insert 0 commonBlueNeighbors1132 := by
  decide

/-- The two 4-element halves `{6, 8, 15, 17}` and `{26, 28, 35, 37}` of
`commonBlueNeighbors1132` are symmetric about the edge `(11, 32)`. -/
theorem areSetsSymmetricAbout_11_32 :
    AreSetsSymmetricAbout 11 32 {6, 8, 15, 17} {26, 28, 35, 37} := by
  rw [areSetsSymmetricAbout_def]
  decide

/-- No pair of vertices in `commonBlueNeighbors1132` belongs to `colorChangeEdges`. -/
theorem no_colorChange_in_commonBlueNeighbors1132 {u v : ZMod 43}
    (hu : u ∈ commonBlueNeighbors1132) (hv : v ∈ commonBlueNeighbors1132) :
    s(u, v) ∉ colorChangeEdges := by
  have hall : ∀ x ∈ commonBlueNeighbors1132, ∀ y ∈ commonBlueNeighbors1132,
      s(x, y) ∉ colorChangeEdges := by
    decide
  exact hall u hu v hv

/-- Inside `commonBlueNeighbors1132`, adjacency in `exoo43Blue` coincides with adjacency in
`cyclic43Blue`. -/
theorem exoo43Blue_adj_iff_cyclic43Blue_of_mem_commonBlueNeighbors1132 {u v : ZMod 43}
    (hu : u ∈ commonBlueNeighbors1132) (hv : v ∈ commonBlueNeighbors1132) :
    exoo43Blue.Adj u v ↔ cyclic43Blue.Adj u v := by
  rw [exoo43Blue_adj_iff]
  exact or_iff_left (no_colorChange_in_commonBlueNeighbors1132 hu hv)

private lemma not_card_inter_L_ge_two {t : Finset (ZMod 43)}
    (ht_sub : t ⊆ commonBlueNeighbors1132) (ht : cyclic43Blue.IsNClique 3 t)
    (hL : 2 ≤ (t ∩ ({6, 8, 15, 17} : Finset (ZMod 43))).card) : False := by
  let L : Finset (ZMod 43) := {6, 8, 15, 17}
  let L1 : Finset (ZMod 43) := {6, 8}
  let L2 : Finset (ZMod 43) := {15, 17}
  let M : Finset (ZMod 43) := {26, 28, 35, 37}
  have hcov : commonBlueNeighbors1132 ⊆ L ∪ M := by decide
  have hLcov : L ⊆ L1 ∪ L2 := by decide
  have hnoL1 : ∀ x ∈ L1, ∀ y ∈ L1, x ≠ y → ¬ cyclic43Blue.Adj x y := by decide
  have hnoL2 : ∀ x ∈ L2, ∀ y ∈ L2, x ≠ y → ¬ cyclic43Blue.Adj x y := by decide
  have h6M : ∀ m ∈ M, ¬ cyclic43Blue.Adj 6 m := by decide
  have h8M : ∀ m ∈ M, ¬ cyclic43Blue.Adj 8 m := by decide
  have h6_notin_M : (6 : ZMod 43) ∉ M := by decide
  have h8_notin_M : (8 : ZMod 43) ∉ M := by decide
  have hL1_le1 : (t ∩ L1).card ≤ 1 := card_inter_le_one_of_no_adj ht.1 hnoL1
  have hL2_le1 : (t ∩ L2).card ≤ 1 := card_inter_le_one_of_no_adj ht.1 hnoL2
  have hL_le2_if_disjM : t ∩ M = ∅ → False := by
    intro hdisjM
    have hsub : t ⊆ (t ∩ L1) ∪ (t ∩ L2) := by
      intro z hz
      have hzc := hcov (ht_sub hz)
      rw [Finset.mem_union] at hzc
      rcases hzc with hzL | hzM
      · rcases Finset.mem_union.mp (hLcov hzL) with hzL1 | hzL2
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hzL1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, hzL2⟩)
      · exact absurd (Finset.mem_inter.mpr ⟨hz, hzM⟩) (by rw [hdisjM]; simp)
    have hcard : t.card ≤ (t ∩ L1).card + (t ∩ L2).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    rw [ht.2] at hcard
    omega
  by_cases h6 : (6 : ZMod 43) ∈ t
  · apply hL_le2_if_disjM
    rw [Finset.eq_empty_iff_forall_notMem]
    intro m hm
    rw [Finset.mem_inter] at hm
    have hne : (6 : ZMod 43) ≠ m := fun h ↦ h6_notin_M (h ▸ hm.2)
    exact h6M m hm.2 (ht.1 h6 hm.1 hne)
  · by_cases h8 : (8 : ZMod 43) ∈ t
    · apply hL_le2_if_disjM
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      rw [Finset.mem_inter] at hm
      have hne : (8 : ZMod 43) ≠ m := fun h ↦ h8_notin_M (h ▸ hm.2)
      exact h8M m hm.2 (ht.1 h8 hm.1 hne)
    · have hsub : t ∩ L ⊆ t ∩ L2 := by
        intro z hz
        rw [Finset.mem_inter] at hz ⊢
        refine ⟨hz.1, ?_⟩
        rcases Finset.mem_union.mp (hLcov hz.2) with hzL1 | hzL2
        · simp only [L1, Finset.mem_insert, Finset.mem_singleton] at hzL1
          rcases hzL1 with rfl | rfl
          · exact absurd hz.1 h6
          · exact absurd hz.1 h8
        · exact hzL2
      have hcard : (t ∩ L).card ≤ 1 := le_trans (Finset.card_le_card hsub) hL2_le1
      change 2 ≤ (t ∩ L).card at hL
      omega

/-- Any 5-clique in `exoo43Blue` containing both `11` and `32` must also contain `0`. -/
theorem not_isNClique_exoo43Blue_11_32_of_zero_notMem {s : Finset (ZMod 43)}
    (hs : exoo43Blue.IsNClique 5 s) (h11 : (11 : ZMod 43) ∈ s) (h32 : (32 : ZMod 43) ∈ s)
    (h0 : (0 : ZMod 43) ∉ s) : False := by
  let t : Finset (ZMod 43) := (s.erase 11).erase 32
  have h11_ne_32 : (32 : ZMod 43) ≠ 11 := by decide
  have h32_erase : (32 : ZMod 43) ∈ s.erase 11 := Finset.mem_erase.mpr ⟨h11_ne_32, h32⟩
  have ht_card : t.card = 3 := by
    dsimp [t]
    rw [Finset.card_erase_of_mem h32_erase, Finset.card_erase_of_mem h11, hs.2]
  have ht_sub : t ⊆ commonBlueNeighbors1132 := by
    intro b hb
    have hb_erase : b ∈ s.erase 11 := (Finset.mem_erase.mp hb).2
    have hb32 : b ≠ 32 := (Finset.mem_erase.mp hb).1
    have hb11 : b ≠ 11 := (Finset.mem_erase.mp hb_erase).1
    have hbs : b ∈ s := (Finset.mem_erase.mp hb_erase).2
    have hadj11 : exoo43Blue.Adj 11 b := hs.1 h11 hbs hb11.symm
    have hadj32 : exoo43Blue.Adj 32 b := hs.1 h32 hbs hb32.symm
    have hmem := Finset.ext_iff.mp filter_exoo43Blue_11_32 b
    have hmem' := hmem.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hadj11, hadj32⟩)
    have hb0 : b ≠ 0 := fun h ↦ h0 (h ▸ hbs)
    exact Finset.mem_of_mem_insert_of_ne hmem' hb0
  have ht_clique : cyclic43Blue.IsNClique 3 t := by
    refine ⟨?_, ht_card⟩
    intro u hu v hv huv
    have hus : u ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
    have hvs : v ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
    exact (exoo43Blue_adj_iff_cyclic43Blue_of_mem_commonBlueNeighbors1132
      (ht_sub hu) (ht_sub hv)).mp (hs.1 hus hvs huv)
  let L : Finset (ZMod 43) := {6, 8, 15, 17}
  let M : Finset (ZMod 43) := {26, 28, 35, 37}
  have hcov : commonBlueNeighbors1132 ⊆ L ∪ M := by decide
  have hsum : (t ∩ L).card + (t ∩ M).card = 3 := by
    have hunion : t = (t ∩ L) ∪ (t ∩ M) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hz
        rcases Finset.mem_union.mp (hcov (ht_sub hz)) with hzL | hzM
        · exact Or.inl ⟨hz, hzL⟩
        · exact Or.inr ⟨hz, hzM⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hdisj : Disjoint (t ∩ L) (t ∩ M) := by
      have hLM : Disjoint L M := by decide
      exact hLM.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_union_of_disjoint hdisj, ← hunion, ht_card]
  by_cases hL : 2 ≤ (t ∩ L).card
  · exact not_card_inter_L_ge_two ht_sub ht_clique hL
  · have hM : 2 ≤ (t ∩ M).card := by omega
    let tneg : Finset (ZMod 43) := t.image (- ·)
    have hneg_mem : commonBlueNeighbors1132.image (- ·) = commonBlueNeighbors1132 := by decide
    have hM_neg : M.image (- ·) = L := by decide
    have htneg_sub : tneg ⊆ commonBlueNeighbors1132 := by
      rw [← hneg_mem]
      exact Finset.image_subset_image ht_sub
    have htneg_clique : cyclic43Blue.IsNClique 3 tneg := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
        have huv : u ≠ v := fun h ↦ hxy (congrArg (- ·) h)
        exact (cyclic43Blue_adj_neg u v).mpr (ht_clique.1 hu hv huv)
      · rw [Finset.card_image_of_injective _ neg_injective]
        exact ht_clique.2
    have hsub_neg : (t ∩ M).image (- ·) ⊆ tneg ∩ L := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rw [Finset.mem_inter] at hu
      refine Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hu.1, ?_⟩
      rw [← hM_neg]
      exact Finset.mem_image_of_mem _ hu.2
    have hLneg : 2 ≤ (tneg ∩ L).card := by
      calc 2 ≤ (t ∩ M).card := hM
        _ = ((t ∩ M).image (- ·)).card :=
          (Finset.card_image_of_injective _ neg_injective).symm
        _ ≤ (tneg ∩ L).card := Finset.card_le_card hsub_neg
    exact not_card_inter_L_ge_two htneg_sub htneg_clique hLneg

/-- The blue edge `s(11, 32)` is not part of any 5-clique in `exoo42Blue`. -/
theorem not_isNClique_exoo42Blue_edge_11_32 {s : Finset { v : ZMod 43 // v ≠ 0 }}
    (hs : exoo42Blue.IsNClique 5 s) (h11 : (11 : ZMod 43) ∈ s.image Subtype.val)
    (h32 : (32 : ZMod 43) ∈ s.image Subtype.val) : False :=
  not_isNClique_exoo43Blue_11_32_of_zero_notMem (isNClique_exoo43Blue_image_of_exoo42Blue hs)
    h11 h32 (zero_notMem_image_subtypeVal s)

/-- Every 5-clique in `exoo43Blue` is either already a 5-clique in `cyclic43Blue` or contains
all three vertices `0`, `11`, and `32`. -/
theorem isNClique_exoo43Blue_imp_cyclic_or_zero_11_32 {s : Finset (ZMod 43)}
    (hs : exoo43Blue.IsNClique 5 s) :
    cyclic43Blue.IsNClique 5 s ∨
      ((0 : ZMod 43) ∈ s ∧ (11 : ZMod 43) ∈ s ∧ (32 : ZMod 43) ∈ s) := by
  by_cases hcyc : cyclic43Blue.IsNClique 5 s
  · exact Or.inl hcyc
  · right
    have hnot_clique : ¬ cyclic43Blue.IsClique s := fun hc ↦ hcyc ⟨hc, hs.2⟩
    simp only [SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe, not_forall,
      exists_prop] at hnot_clique
    rcases hnot_clique with ⟨u, hu, v, hv, huv, hnot_adj⟩
    have hadj_exoo : exoo43Blue.Adj u v := hs.1 hu hv huv
    have hce : s(u, v) ∈ colorChangeEdges :=
      ((exoo43Blue_adj_iff u v).mp hadj_exoo).resolve_left hnot_adj
    rw [colorChangeEdges_def, Finset.mem_insert, Finset.mem_image] at hce
    rcases hce with h11 | ⟨a, ha, hceq⟩
    · have h11_mem : (11 : ZMod 43) ∈ s ∧ (32 : ZMod 43) ∈ s := by
        rw [Sym2.eq_iff] at h11
        rcases h11 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hu, hv⟩
        · exact ⟨hv, hu⟩
      by_cases h0 : (0 : ZMod 43) ∈ s
      · exact ⟨h0, h11_mem.1, h11_mem.2⟩
      · exact absurd h0 (fun h0' ↦
          not_isNClique_exoo43Blue_11_32_of_zero_notMem hs h11_mem.1 h11_mem.2 h0')
    · exfalso
      rw [Sym2.eq_iff] at hceq
      rcases hceq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact not_isNClique_exoo43Blue_of_consecFlip ha hs hu hv
      · exact not_isNClique_exoo43Blue_of_consecFlip ha hs hv hu

/-- Every 5-clique in `exoo42Blue` maps under `Subtype.val` to a 5-clique in `cyclic43Blue`. -/
theorem isNClique_exoo42Blue_imp_cyclic43Blue {s : Finset { v : ZMod 43 // v ≠ 0 }}
    (hs : exoo42Blue.IsNClique 5 s) : cyclic43Blue.IsNClique 5 (s.image Subtype.val) := by
  rcases isNClique_exoo43Blue_imp_cyclic_or_zero_11_32
    (isNClique_exoo43Blue_image_of_exoo42Blue hs) with hcyc | ⟨h0, _, _⟩
  · exact hcyc
  · exact absurd h0 (zero_notMem_image_subtypeVal s)

end Edge1132AndReduction

end Papers.arxiv_2212_12630
