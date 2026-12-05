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

import Mathlib.Tactic.Abel

/-!
# Standard Red $K_5$ Case Analysis in $\mathrm{Cyclic}(43)$

This module formalizes the three standard red $K_5$ case-analysis lemmas of Section 3 of
`arXiv:2212.12630` (`main.tex:344-548`) on `ZMod 43` using `ZMod.cyclicDist`.

## Main declarations

- `Papers.«arxiv-2212.12630».standard_redK5_of_two_mem`: any standard red $K_5$ in `cyclic43Red`
  containing `2` is `cyclicRedK5 1`, `cyclicRedK5 0`, or `cyclicRedK5 22`.
- `Papers.«arxiv-2212.12630».not_standard_redK5_of_three_mem_two_notMem`: no standard red $K_5$ in
  `cyclic43Red` contains `3` while omitting `2`.
- `Papers.«arxiv-2212.12630».red_neighbor_one_range_le_8`: any red neighbour `a` of `1` in
  `cyclic43Red` with `1 ≤ (a - 1).val ≤ 8` equals `2`, `3`, or `8`.
- `Papers.«arxiv-2212.12630».not_standard_redK5_of_eight_mem`: no standard red $K_5$ in
  `cyclic43Red` contains `8` while omitting `2` and `3`.

## Source correspondence

Corresponds to Section 3 of `main.tex` (lines 344–548):
- `\label{no12red}`: `standard_redK5_of_two_mem`.
- `\label{no13red}`: `not_standard_redK5_of_three_mem_two_notMem`.
- `\label{no18red}`: `red_neighbor_one_range_le_8`, `not_standard_redK5_of_eight_mem`.
-/

public section

namespace Papers.arxiv_2212_12630

/-! ### Common Symmetry and Cardinality Helpers -/

private lemma edgeSymm_injective (a b : ZMod 43) : Function.Injective (edgeSymm a b) := by
  intro u v h
  rw [edgeSymm_def, edgeSymm_def] at h
  calc
    u = a + b - (a + b - u) := by abel
    _ = a + b - (a + b - v) := by rw [h]
    _ = v := by abel

private lemma edgeSymm_edgeSymm (a b u : ZMod 43) : edgeSymm a b (edgeSymm a b u) = u := by
  rw [edgeSymm_def, edgeSymm_def]
  abel

private lemma cyclicDist_edgeSymm (a b u v : ZMod 43) :
    ZMod.cyclicDist (edgeSymm a b u) (edgeSymm a b v) = ZMod.cyclicDist u v := by
  rw [edgeSymm_def, edgeSymm_def]
  have h1 : a + b - u = -u + (a + b) := by abel
  have h2 : a + b - v = -v + (a + b) := by abel
  rw [h1, h2, ZMod.cyclicDist_add_right, ZMod.cyclicDist_neg_neg]

private lemma cyclic43Red_adj_edgeSymm (a b u v : ZMod 43) :
    cyclic43Red.Adj (edgeSymm a b u) (edgeSymm a b v) ↔ cyclic43Red.Adj u v := by
  rw [cyclic43Red_adj_iff, cyclic43Red_adj_iff, cyclicDist_edgeSymm]

private lemma isNClique_image_edgeSymm (a b : ZMod 43) {s : Finset (ZMod 43)}
    (hs : cyclic43Red.IsNClique 5 s) :
    cyclic43Red.IsNClique 5 (s.image (edgeSymm a b)) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    exact (cyclic43Red_adj_edgeSymm a b u v).mpr
      (hs.1 hu hv fun h ↦ hne (congrArg (edgeSymm a b) h))
  · rw [Finset.card_image_of_injective _ (edgeSymm_injective a b)]
    exact hs.2

private lemma pair_subset {a b : ZMod 43} {s : Finset (ZMod 43)}
    (ha : a ∈ s) (hb : b ∈ s) : ({a, b} : Finset (ZMod 43)) ⊆ s := by
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

private lemma triple_subset {a b c : ZMod 43} {s : Finset (ZMod 43)}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : ({a, b, c} : Finset (ZMod 43)) ⊆ s := by
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

private lemma card_sdiff_eq_of_subset_eq (k : ℕ) {s t : Finset (ZMod 43)}
    (ht : t ⊆ s) (hs : s.card = 5) (hkt : t.card = k) : (s \ t).card = 5 - k := by
  have hsum := Finset.card_sdiff_add_card_eq_card ht
  omega

private lemma no_redK5_of_sdiff_subset_indep {s : Finset (ZMod 43)} (t U : Finset (ZMod 43))
    (hc : cyclic43Red.IsNClique 5 s) (ht : t ⊆ s) (hkt : t.card = 3)
    (hsub : s \ t ⊆ U)
    (hno : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ cyclic43Red.Adj u v) : False := by
  have hcard : (s \ t).card = 2 := card_sdiff_eq_of_subset_eq 3 ht hc.2 hkt
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (s \ t).card)
  exact hno u (hsub hu) v (hsub hv) huv
    (hc.1 (Finset.sdiff_subset hu) (Finset.sdiff_subset hv) huv)

private lemma card_inter_add_of_sdiff_partition {s A P Q : Finset (ZMod 43)}
    (hdisj : Disjoint P Q) (hAP : Disjoint A P) (hAQ : Disjoint A Q)
    (hpart : s \ A ⊆ P ∪ Q) :
    (s ∩ P).card + (s ∩ Q).card = (s \ A).card := by
  have hP : s ∩ P = (s \ A) ∩ P := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun ⟨hx, hp⟩ ↦ ⟨⟨hx, fun ha ↦ Finset.disjoint_left.mp hAP ha hp⟩, hp⟩,
      fun ⟨⟨hx, _⟩, hp⟩ ↦ ⟨hx, hp⟩⟩
  have hQ : s ∩ Q = (s \ A) ∩ Q := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun ⟨hx, hq⟩ ↦ ⟨⟨hx, fun ha ↦ Finset.disjoint_left.mp hAQ ha hq⟩, hq⟩,
      fun ⟨⟨hx, _⟩, hq⟩ ↦ ⟨hx, hq⟩⟩
  rw [hP, hQ, ← Finset.card_union_of_disjoint
    (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right),
    ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hpart]

/-! ### Lemma 3.1: Standard Red $K_5$'s Containing `2` -/

private def commonRed12 : Finset (ZMod 43) :=
  {0, 3, 14, 15, 22, 23, 24, 31, 32}

private lemma mem_commonRed12_of_adj {x : ZMod 43}
    (h1 : cyclic43Red.Adj 1 x) (h2 : cyclic43Red.Adj 2 x) : x ∈ commonRed12 :=
  (by decide : ∀ y : ZMod 43,
    cyclic43Red.Adj 1 y → cyclic43Red.Adj 2 y → y ∈ commonRed12) x h1 h2

private lemma redK5_12_case1 {s : Finset (ZMod 43)} (hc : cyclic43Red.IsNClique 5 s)
    (h1 : (1 : ZMod 43) ∈ s) (h2 : (2 : ZMod 43) ∈ s) (h3 : (3 : ZMod 43) ∈ s) :
    s = cyclicRedK5 1 := by
  have hS3 : ∀ x ∈ commonRed12, cyclic43Red.Adj 3 x →
      x ∈ ({15, 23, 24, 32} : Finset (ZMod 43)) := by decide
  have hsub : ∀ x ∈ s, x ≠ 1 → x ≠ 2 → x ≠ 3 →
      x ∈ ({15, 23, 24, 32} : Finset (ZMod 43)) := fun x hx hx1 hx2 hx3 ↦
    hS3 x (mem_commonRed12_of_adj (hc.1 h1 hx (Ne.symm hx1)) (hc.1 h2 hx (Ne.symm hx2)))
      (hc.1 h3 hx (Ne.symm hx3))
  by_cases h23 : (23 : ZMod 43) ∈ s
  · have h23_adj : ∀ x ∈ ({15, 24, 32} : Finset (ZMod 43)),
        cyclic43Red.Adj 23 x → x = 24 := by decide
    have hs_sub : s ⊆ cyclicRedK5 1 := by
      intro x hx
      by_cases hx1 : x = 1; · subst hx1; decide
      by_cases hx2 : x = 2; · subst hx2; decide
      by_cases hx3 : x = 3; · subst hx3; decide
      by_cases hx23 : x = 23; · subst hx23; decide
      have hx_rem : x ∈ ({15, 24, 32} : Finset (ZMod 43)) := by
        simpa [hx23] using hsub x hx hx1 hx2 hx3
      have h24 : x = 24 := h23_adj x hx_rem (hc.1 h23 hx (Ne.symm hx23))
      subst h24; decide
    exact Finset.eq_of_subset_of_card_le hs_sub (by rw [hc.2]; decide)
  · have ht_sub : s \ {1, 2, 3} ⊆ ({15, 24, 32} : Finset (ZMod 43)) := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      have hx_not : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 3 := by simpa using hx.2
      have hx23 : x ≠ 23 := fun h ↦ h23 (h ▸ hx.1)
      simpa [hx23] using hsub x hx.1 hx_not.1 hx_not.2.1 hx_not.2.2
    by_cases h24 : (24 : ZMod 43) ∈ s
    · have h12324 : ({1, 2, 3, 24} : Finset (ZMod 43)) ⊆ s := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hcard1 := card_sdiff_eq_of_subset_eq 4 h12324 hc.2 (by decide)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (s \ {1, 2, 3, 24}).card)
      rw [Finset.mem_sdiff] at hy
      have hy_not : y ≠ 1 ∧ y ≠ 2 ∧ y ≠ 3 ∧ y ≠ 24 := by simpa using hy.2
      have hy_pair : y ∈ ({15, 32} : Finset (ZMod 43)) := by
        have := ht_sub (Finset.mem_sdiff.mpr ⟨hy.1, by simp [hy_not.1, hy_not.2.1, hy_not.2.2.1]⟩)
        simpa [hy_not.2.2.2] using this
      have hno24 : ∀ z ∈ ({15, 32} : Finset (ZMod 43)), ¬ cyclic43Red.Adj 24 z := by decide
      exact absurd (hc.1 h24 hy.1 (Ne.symm hy_not.2.2.2)) (hno24 y hy_pair)
    · refine False.elim (no_redK5_of_sdiff_subset_indep {1, 2, 3} {15, 32} hc
        (triple_subset h1 h2 h3) (by decide) ?_ (by decide))
      intro x hx
      have hx24 : x ≠ 24 := fun h ↦ h24 (h ▸ (Finset.mem_sdiff.mp hx).1)
      simpa [hx24] using ht_sub hx

private lemma redK5_12_case2 {s : Finset (ZMod 43)} (hc : cyclic43Red.IsNClique 5 s)
    (h1 : (1 : ZMod 43) ∈ s) (h2 : (2 : ZMod 43) ∈ s) (h14 : (14 : ZMod 43) ∈ s) : False := by
  have hS14 : ∀ x ∈ commonRed12, cyclic43Red.Adj 14 x →
      x ∈ ({0, 15, 24, 32} : Finset (ZMod 43)) := by decide
  refine no_redK5_of_sdiff_subset_indep {1, 2, 14} {0, 15, 24, 32} hc
    (triple_subset h1 h2 h14) (by decide) ?_ (by decide)
  intro x hx
  rw [Finset.mem_sdiff] at hx
  have hx_not : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 14 := by simpa using hx.2
  exact hS14 x (mem_commonRed12_of_adj (hc.1 h1 hx.1 (Ne.symm hx_not.1))
    (hc.1 h2 hx.1 (Ne.symm hx_not.2.1))) (hc.1 h14 hx.1 (Ne.symm hx_not.2.2))

private lemma redK5_12_case3 {s : Finset (ZMod 43)} (hc : cyclic43Red.IsNClique 5 s)
    (h1 : (1 : ZMod 43) ∈ s) (h2 : (2 : ZMod 43) ∈ s) (h15 : (15 : ZMod 43) ∈ s) : False := by
  have hS15 : ∀ x ∈ commonRed12, cyclic43Red.Adj 15 x →
      x ∈ ({3, 14, 22, 31} : Finset (ZMod 43)) := by decide
  refine no_redK5_of_sdiff_subset_indep {1, 2, 15} {3, 14, 22, 31} hc
    (triple_subset h1 h2 h15) (by decide) ?_ (by decide)
  intro x hx
  rw [Finset.mem_sdiff] at hx
  have hx_not : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 15 := by simpa using hx.2
  exact hS15 x (mem_commonRed12_of_adj (hc.1 h1 hx.1 (Ne.symm hx_not.1))
    (hc.1 h2 hx.1 (Ne.symm hx_not.2.1))) (hc.1 h15 hx.1 (Ne.symm hx_not.2.2))

private lemma redK5_12_case4 {s : Finset (ZMod 43)} (hc : cyclic43Red.IsNClique 5 s)
    (h1 : (1 : ZMod 43) ∈ s) (h2 : (2 : ZMod 43) ∈ s) (h22 : (22 : ZMod 43) ∈ s) :
    s = cyclicRedK5 0 ∨ s = cyclicRedK5 22 := by
  have hS22 : ∀ x ∈ commonRed12, cyclic43Red.Adj 22 x →
      x ∈ ({0, 15, 23, 24, 32} : Finset (ZMod 43)) := by decide
  have hsub : ∀ x ∈ s, x ≠ 1 → x ≠ 2 → x ≠ 22 →
      x ∈ ({0, 15, 23, 24, 32} : Finset (ZMod 43)) := fun x hx hx1 hx2 hx22 ↦
    hS22 x (mem_commonRed12_of_adj (hc.1 h1 hx (Ne.symm hx1)) (hc.1 h2 hx (Ne.symm hx2)))
      (hc.1 h22 hx (Ne.symm hx22))
  by_cases h0 : (0 : ZMod 43) ∈ s
  · left
    have h0_adj : ∀ x ∈ ({15, 23, 24, 32} : Finset (ZMod 43)),
        cyclic43Red.Adj 0 x → x = 23 := by decide
    have hs_sub : s ⊆ cyclicRedK5 0 := by
      intro x hx
      by_cases hx1 : x = 1; · subst hx1; decide
      by_cases hx2 : x = 2; · subst hx2; decide
      by_cases hx22 : x = 22; · subst hx22; decide
      by_cases hx0 : x = 0; · subst hx0; decide
      have hx_rem : x ∈ ({15, 23, 24, 32} : Finset (ZMod 43)) := by
        simpa [hx0] using hsub x hx hx1 hx2 hx22
      have h23 : x = 23 := h0_adj x hx_rem (hc.1 h0 hx (Ne.symm hx0))
      subst h23; decide
    exact Finset.eq_of_subset_of_card_le hs_sub (by rw [hc.2]; decide)
  · right
    by_cases h23 : (23 : ZMod 43) ∈ s
    · have h23_adj : ∀ x ∈ ({15, 24, 32} : Finset (ZMod 43)),
          cyclic43Red.Adj 23 x → x = 24 := by decide
      have hs_sub : s ⊆ cyclicRedK5 22 := by
        intro x hx
        by_cases hx1 : x = 1; · subst hx1; decide
        by_cases hx2 : x = 2; · subst hx2; decide
        by_cases hx22 : x = 22; · subst hx22; decide
        by_cases hx23 : x = 23; · subst hx23; decide
        have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
        have hx_rem : x ∈ ({15, 24, 32} : Finset (ZMod 43)) := by
          simpa [hx0, hx23] using hsub x hx hx1 hx2 hx22
        have h24 : x = 24 := h23_adj x hx_rem (hc.1 h23 hx (Ne.symm hx23))
        subst h24; decide
      exact Finset.eq_of_subset_of_card_le hs_sub (by rw [hc.2]; decide)
    · refine False.elim (no_redK5_of_sdiff_subset_indep {1, 2, 22} {15, 24, 32} hc
        (triple_subset h1 h2 h22) (by decide) ?_ (by decide))
      intro x hx
      rw [Finset.mem_sdiff] at hx
      have hx_not : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 22 := by simpa using hx.2
      have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx.1)
      have hx23 : x ≠ 23 := fun h ↦ h23 (h ▸ hx.1)
      simpa [hx0, hx23] using hsub x hx.1 hx_not.1 hx_not.2.1 hx_not.2.2

private lemma redK5_12_case5 {s : Finset (ZMod 43)} (hc : cyclic43Red.IsNClique 5 s)
    (h1 : (1 : ZMod 43) ∈ s) (h2 : (2 : ZMod 43) ∈ s) (h23 : (23 : ZMod 43) ∈ s)
    (hn3 : (3 : ZMod 43) ∉ s) (hn22 : (22 : ZMod 43) ∉ s) : False := by
  have hS23 : ∀ x ∈ commonRed12, cyclic43Red.Adj 23 x →
      x ∈ ({0, 3, 22, 24} : Finset (ZMod 43)) := by decide
  refine no_redK5_of_sdiff_subset_indep {1, 2, 23} {0, 24} hc
    (triple_subset h1 h2 h23) (by decide) ?_ (by decide)
  intro x hx
  rw [Finset.mem_sdiff] at hx
  have hx_not : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 23 := by simpa using hx.2
  have hx3 : x ≠ 3 := fun h ↦ hn3 (h ▸ hx.1)
  have hx22 : x ≠ 22 := fun h ↦ hn22 (h ▸ hx.1)
  have hx_rem := hS23 x (mem_commonRed12_of_adj (hc.1 h1 hx.1 (Ne.symm hx_not.1))
    (hc.1 h2 hx.1 (Ne.symm hx_not.2.1))) (hc.1 h23 hx.1 (Ne.symm hx_not.2.2))
  simpa [hx3, hx22] using hx_rem

private lemma redK5_12_cases1to5 {s : Finset (ZMod 43)} (hc : cyclic43Red.IsNClique 5 s)
    (h1 : (1 : ZMod 43) ∈ s) (h2 : (2 : ZMod 43) ∈ s)
    (hmem : (3 : ZMod 43) ∈ s ∨ (14 : ZMod 43) ∈ s ∨ (15 : ZMod 43) ∈ s ∨
      (22 : ZMod 43) ∈ s ∨ (23 : ZMod 43) ∈ s) :
    s = cyclicRedK5 1 ∨ s = cyclicRedK5 0 ∨ s = cyclicRedK5 22 := by
  rcases hmem with h3 | h14 | h15 | h22 | h23
  · exact Or.inl (redK5_12_case1 hc h1 h2 h3)
  · exact False.elim (redK5_12_case2 hc h1 h2 h14)
  · exact False.elim (redK5_12_case3 hc h1 h2 h15)
  · rcases redK5_12_case4 hc h1 h2 h22 with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · by_cases h3 : (3 : ZMod 43) ∈ s
    · exact Or.inl (redK5_12_case1 hc h1 h2 h3)
    · by_cases h22 : (22 : ZMod 43) ∈ s
      · rcases redK5_12_case4 hc h1 h2 h22 with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact False.elim (redK5_12_case5 hc h1 h2 h23 h3 h22)

/-- Any standard red $K_5$ in `cyclic43Red` that contains vertex `2` is one of `cyclicRedK5 1`,
`cyclicRedK5 0`, or `cyclicRedK5 22`. -/
theorem standard_redK5_of_two_mem {s : Finset (ZMod 43)} (hs : IsStandardClique cyclic43Red s)
    (h2 : (2 : ZMod 43) ∈ s) :
    s = cyclicRedK5 1 ∨ s = cyclicRedK5 0 ∨ s = cyclicRedK5 22 := by
  rw [isStandardClique_def] at hs
  obtain ⟨hc, h1, _⟩ := hs
  have hcard : 0 < (s \ {1, 2}).card := by
    have hcard_eq := card_sdiff_eq_of_subset_eq 2 (pair_subset h1 h2) hc.2 (by decide)
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
  rw [Finset.mem_sdiff] at hx
  have hx_not : x ≠ 1 ∧ x ≠ 2 := by simpa using hx.2
  have hxS := mem_commonRed12_of_adj (hc.1 h1 hx.1 (Ne.symm hx_not.1))
    (hc.1 h2 hx.1 (Ne.symm hx_not.2))
  have hsplit : x ∈ ({3, 14, 15, 22, 23} : Finset (ZMod 43)) ∨
      x ∈ ({0, 24, 31, 32} : Finset (ZMod 43)) :=
    (by decide : ∀ y ∈ commonRed12, y ∈ ({3, 14, 15, 22, 23} : Finset (ZMod 43)) ∨
      y ∈ ({0, 24, 31, 32} : Finset (ZMod 43))) x hxS
  rcases hsplit with hx15 | hx6
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx15
    rcases hx15 with rfl | rfl | rfl | rfl | rfl <;>
      exact redK5_12_cases1to5 hc h1 h2 (by simp [hx.1])
  · let s' : Finset (ZMod 43) := s.image (edgeSymm 1 2)
    have hc' : cyclic43Red.IsNClique 5 s' := isNClique_image_edgeSymm 1 2 hc
    have h1' : (1 : ZMod 43) ∈ s' := Finset.mem_image.mpr ⟨2, h2, by decide⟩
    have h2' : (2 : ZMod 43) ∈ s' := Finset.mem_image.mpr ⟨1, h1, by decide⟩
    have hmem' : (3 : ZMod 43) ∈ s' ∨ (14 : ZMod 43) ∈ s' ∨ (15 : ZMod 43) ∈ s' ∨
        (22 : ZMod 43) ∈ s' ∨ (23 : ZMod 43) ∈ s' := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx6
      rcases hx6 with rfl | rfl | rfl | rfl
      · exact Or.inl (Finset.mem_image.mpr ⟨0, hx.1, by decide⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image.mpr ⟨24, hx.1, by decide⟩))))
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_image.mpr ⟨31, hx.1, by decide⟩)))
      · exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨32, hx.1, by decide⟩))
    have hres' := redK5_12_cases1to5 hc' h1' h2' hmem'
    have hs_eq : s = s'.image (edgeSymm 1 2) := by
      ext y
      simp only [s', Finset.mem_image]
      refine ⟨fun hy ↦ ⟨edgeSymm 1 2 y, ⟨y, hy, rfl⟩, edgeSymm_edgeSymm 1 2 y⟩, ?_⟩
      rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [edgeSymm_edgeSymm]
      exact hz
    rw [hs_eq]
    have himg1 : (cyclicRedK5 1).image (edgeSymm 1 2) = cyclicRedK5 0 := by decide
    have himg0 : (cyclicRedK5 0).image (edgeSymm 1 2) = cyclicRedK5 1 := by decide
    have himg22 : (cyclicRedK5 22).image (edgeSymm 1 2) = cyclicRedK5 22 := by decide
    rcases hres' with h | h | h
    · rw [h, himg1]; exact Or.inr (Or.inl rfl)
    · rw [h, himg0]; exact Or.inl rfl
    · rw [h, himg22]; exact Or.inr (Or.inr rfl)

/-! ### Lemma 3.2: No Standard Red $K_5$ Contains `3` Without `2` -/

private def red13OddPart : Finset (ZMod 43) :=
  {13, 15, 17, 19, 21, 23}

private def red13EvenPart : Finset (ZMod 43) :=
  {24, 26, 28, 30, 32, 34}

private lemma red13_card_parts {s : Finset (ZMod 43)} (hc : cyclic43Red.IsNClique 5 s)
    (h1 : (1 : ZMod 43) ∈ s) (h3 : (3 : ZMod 43) ∈ s) (h2 : (2 : ZMod 43) ∉ s) :
    (s ∩ red13OddPart).card + (s ∩ red13EvenPart).card = 3 := by
  have hmem : ∀ y : ZMod 43, cyclic43Red.Adj 1 y → cyclic43Red.Adj 3 y → y ≠ 2 →
      y ∈ red13OddPart ∨ y ∈ red13EvenPart := by decide
  have hs_part : s \ {1, 3} ⊆ red13OddPart ∪ red13EvenPart := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hx_not : x ≠ 1 ∧ x ≠ 3 := by simpa using hx.2
    rw [Finset.mem_union]
    exact hmem x (hc.1 h1 hx.1 (Ne.symm hx_not.1)) (hc.1 h3 hx.1 (Ne.symm hx_not.2))
      fun h ↦ h2 (h ▸ hx.1)
  rw [card_inter_add_of_sdiff_partition (by decide) (by decide) (by decide) hs_part,
    card_sdiff_eq_of_subset_eq 2 (pair_subset h1 h3) hc.2 (by decide)]

private lemma red13OddPart_pair_step {a b : ZMod 43}
    (ha : a ∈ red13OddPart) (hb : b ∈ red13OddPart) (hab : a ≠ b)
    (hadj : cyclic43Red.Adj a b) :
    a.val + 2 = b.val ∨ b.val + 2 = a.val ∨
      (a.val = 13 ∧ b.val = 23) ∨ (a.val = 23 ∧ b.val = 13) :=
  (by decide : ∀ x ∈ red13OddPart, ∀ y ∈ red13OddPart, x ≠ y → cyclic43Red.Adj x y →
    x.val + 2 = y.val ∨ y.val + 2 = x.val ∨
      (x.val = 13 ∧ y.val = 23) ∨ (x.val = 23 ∧ y.val = 13)) a ha b hb hab hadj

private lemma not_redK5_13_two_in_oddPart {s : Finset (ZMod 43)}
    (hc : cyclic43Red.IsNClique 5 s) (h1 : (1 : ZMod 43) ∈ s) (h3 : (3 : ZMod 43) ∈ s)
    (h2 : (2 : ZMod 43) ∉ s) (hodd : 2 ≤ (s ∩ red13OddPart).card) : False := by
  have hsum := red13_card_parts hc h1 h3 h2
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (s ∩ red13OddPart).card)
  rw [Finset.mem_inter] at ha hb
  have hstep_ab := red13OddPart_pair_step ha.2 hb.2 hab (hc.1 ha.1 hb.1 hab)
  by_cases hodd3 : 3 ≤ (s ∩ red13OddPart).card
  · have hsub_c : ((s ∩ red13OddPart) \ {a, b}).card ≥ 1 := by
      have hsdiff := Finset.card_sdiff_add_card_eq_card
        (pair_subset (Finset.mem_inter.mpr ha) (Finset.mem_inter.mpr hb))
      have hc2 : ({a, b} : Finset (ZMod 43)).card = 2 := Finset.card_pair hab
      omega
    obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp (by omega : 0 < ((s ∩ red13OddPart) \ {a, b}).card)
    rw [Finset.mem_sdiff, Finset.mem_inter] at hc_mem
    have hca : c ≠ a := fun h ↦ hc_mem.2 (by simp [h])
    have hcb : c ≠ b := fun h ↦ hc_mem.2 (by simp [h])
    have hstep_ac := red13OddPart_pair_step ha.2 hc_mem.1.2 hca.symm (hc.1 ha.1 hc_mem.1.1 hca.symm)
    have hstep_bc := red13OddPart_pair_step hb.2 hc_mem.1.2 hcb.symm (hc.1 hb.1 hc_mem.1.1 hcb.symm)
    have hne_val : a.val ≠ b.val ∧ a.val ≠ c.val ∧ b.val ≠ c.val :=
      ⟨fun h ↦ hab (ZMod.val_injective 43 h),
       fun h ↦ hca.symm (ZMod.val_injective 43 h),
       fun h ↦ hcb.symm (ZMod.val_injective 43 h)⟩
    omega
  · obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp (by omega : 0 < (s ∩ red13EvenPart).card)
    rw [Finset.mem_inter] at hc_mem
    have h_diff : ∀ x ∈ red13OddPart, ∀ y ∈ red13EvenPart, cyclic43Red.Adj x y →
        x.val < y.val ∧ (y.val - x.val) ∈ ({1, 7, 13, 21} : Finset ℕ) := by decide
    have hdisj : Disjoint red13OddPart red13EvenPart := by decide
    have hac : a ≠ c := fun h ↦ Finset.disjoint_left.mp hdisj ha.2 (h ▸ hc_mem.2)
    have hbc : b ≠ c := fun h ↦ Finset.disjoint_left.mp hdisj hb.2 (h ▸ hc_mem.2)
    obtain ⟨hlt_a, hd_a⟩ := h_diff a ha.2 c hc_mem.2 (hc.1 ha.1 hc_mem.1 hac)
    obtain ⟨hlt_b, hd_b⟩ := h_diff b hb.2 c hc_mem.2 (hc.1 hb.1 hc_mem.1 hbc)
    have hno_odd_diff : ∀ d1 ∈ ({1, 7, 13, 21} : Finset ℕ), ∀ d2 ∈ ({1, 7, 13, 21} : Finset ℕ),
        d1 ≠ d2 + 2 ∧ d1 ≠ d2 + 10 := by decide
    have h12 := hno_odd_diff (c.val - a.val) hd_a (c.val - b.val) hd_b
    have h21 := hno_odd_diff (c.val - b.val) hd_b (c.val - a.val) hd_a
    omega

/-- No standard red $K_5$ in `cyclic43Red` contains vertex `3` without containing vertex `2`. -/
theorem not_standard_redK5_of_three_mem_two_notMem {s : Finset (ZMod 43)}
    (hs : IsStandardClique cyclic43Red s) (h3 : (3 : ZMod 43) ∈ s) (h2 : (2 : ZMod 43) ∉ s) :
    False := by
  rw [isStandardClique_def] at hs
  obtain ⟨hc, h1, _⟩ := hs
  have hsum := red13_card_parts hc h1 h3 h2
  by_cases hodd : 2 ≤ (s ∩ red13OddPart).card
  · exact not_redK5_13_two_in_oddPart hc h1 h3 h2 hodd
  · have heven : 2 ≤ (s ∩ red13EvenPart).card := by omega
    let s' : Finset (ZMod 43) := s.image (edgeSymm 1 3)
    have hc' := isNClique_image_edgeSymm 1 3 hc
    have h1' : (1 : ZMod 43) ∈ s' := Finset.mem_image.mpr ⟨3, h3, by decide⟩
    have h3' : (3 : ZMod 43) ∈ s' := Finset.mem_image.mpr ⟨1, h1, by decide⟩
    have h2' : (2 : ZMod 43) ∉ s' := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hy_eq⟩
      have hsym : edgeSymm 1 3 (edgeSymm 1 3 y) = edgeSymm 1 3 2 := congrArg (edgeSymm 1 3) hy_eq
      rw [edgeSymm_edgeSymm] at hsym
      exact h2 ((hsym.trans (by decide : edgeSymm 1 3 2 = 2)) ▸ hy)
    have himg_even : red13EvenPart.image (edgeSymm 1 3) = red13OddPart := by decide
    have hsub_odd : (s ∩ red13EvenPart).image (edgeSymm 1 3) ⊆ s' ∩ red13OddPart := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rw [Finset.mem_inter] at hy ⊢
      exact ⟨Finset.mem_image_of_mem _ hy.1, himg_even ▸ Finset.mem_image_of_mem _ hy.2⟩
    have hodd' : 2 ≤ (s' ∩ red13OddPart).card := by
      calc
        2 ≤ (s ∩ red13EvenPart).card := heven
        _ = ((s ∩ red13EvenPart).image (edgeSymm 1 3)).card :=
            (Finset.card_image_of_injective _ (edgeSymm_injective 1 3)).symm
        _ ≤ (s' ∩ red13OddPart).card := Finset.card_le_card hsub_odd
    exact not_redK5_13_two_in_oddPart hc' h1' h3' h2' hodd'

/-! ### Lemma 3.3: No Standard Red $K_5$ Contains `8` Without `2` or `3` -/

private def commonRed18 : Finset (ZMod 43) :=
  {15, 21, 22, 24, 26, 28, 30, 31, 37}

private def red18Left : Finset (ZMod 43) :=
  {15, 21, 22, 24}

private def red18Right : Finset (ZMod 43) :=
  {28, 30, 31, 37}

private lemma mem_commonRed18_of_adj {x : ZMod 43}
    (h1 : cyclic43Red.Adj 1 x) (h8 : cyclic43Red.Adj 8 x) : x ∈ commonRed18 :=
  (by decide : ∀ y : ZMod 43,
    cyclic43Red.Adj 1 y → cyclic43Red.Adj 8 y → y ∈ commonRed18) x h1 h8

private lemma not_redK5_18_two_in_left {s : Finset (ZMod 43)}
    (hc : cyclic43Red.IsNClique 5 s)
    (hmin7 : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → 7 ≤ ZMod.cyclicDist u v)
    (hleft : 2 ≤ (s ∩ red18Left).card)
    (hright : ∃ c ∈ red18Right, c ∈ s) : False := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (s ∩ red18Left).card)
  rw [Finset.mem_inter] at ha hb
  have hpair : ∀ x ∈ red18Left, ∀ y ∈ red18Left, x ≠ y →
      7 ≤ ZMod.cyclicDist x y → cyclic43Red.Adj x y →
        (x = 15 ∧ y = 22) ∨ (x = 22 ∧ y = 15) := by decide
  have h22 : (22 : ZMod 43) ∈ s := by
    rcases hpair a ha.2 b hb.2 hab (hmin7 a ha.1 b hb.1 hab) (hc.1 ha.1 hb.1 hab) with
      ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hb.1
    · exact ha.1
  obtain ⟨c, hc_right, hc_s⟩ := hright
  have h22_right : ∀ z ∈ red18Right, ¬ cyclic43Red.Adj 22 z := by decide
  have h22_ne : (22 : ZMod 43) ≠ c := fun h ↦ absurd (h ▸ hc_right) (by decide)
  exact h22_right c hc_right (hc.1 h22 hc_s h22_ne)

private lemma card_inter_le_two_of_pair {s : Finset (ZMod 43)} (t p : Finset (ZMod 43))
    (hc : cyclic43Red.IsNClique 5 s)
    (hmin7 : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → 7 ≤ ZMod.cyclicDist u v)
    (hp : p.card ≤ 2)
    (hpair : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → 7 ≤ ZMod.cyclicDist x y → cyclic43Red.Adj x y → x ∈ p) :
    (s ∩ t).card ≤ 2 := by
  by_cases hlt : (s ∩ t).card ≤ 1
  · omega
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (s ∩ t).card)
    have hsub : s ∩ t ⊆ p := by
      intro x hx
      have hx' := Finset.mem_inter.mp hx
      by_cases hxa : x = a
      · subst hxa
        have hb' := Finset.mem_inter.mp hb
        exact hpair x hx'.2 b hb'.2 hab (hmin7 x hx'.1 b hb'.1 hab) (hc.1 hx'.1 hb'.1 hab)
      · have ha' := Finset.mem_inter.mp ha
        exact hpair x hx'.2 a ha'.2 hxa (hmin7 x hx'.1 a ha'.1 hxa) (hc.1 hx'.1 ha'.1 hxa)
    exact le_trans (Finset.card_le_card hsub) hp

private lemma not_redK5_18_minDist7 {s : Finset (ZMod 43)}
    (hc : cyclic43Red.IsNClique 5 s) (h1 : (1 : ZMod 43) ∈ s) (h8 : (8 : ZMod 43) ∈ s)
    (hmin7 : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → 7 ≤ ZMod.cyclicDist u v) : False := by
  have hs_in_18 : s \ {1, 8} ⊆ commonRed18 := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hx_not : x ≠ 1 ∧ x ≠ 8 := by simpa using hx.2
    exact mem_commonRed18_of_adj (hc.1 h1 hx.1 (Ne.symm hx_not.1))
      (hc.1 h8 hx.1 (Ne.symm hx_not.2))
  have hn26 : (26 : ZMod 43) ∉ s := by
    intro h26
    have hcard2 := card_sdiff_eq_of_subset_eq 3 (triple_subset h1 h8 h26) hc.2 (by decide)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (s \ {1, 8, 26}).card)
    rw [Finset.mem_sdiff] at hx
    have hx_not : x ≠ 1 ∧ x ≠ 8 ∧ x ≠ 26 := by simpa using hx.2
    have hx_rem : x ∈ s \ {1, 8} := Finset.mem_sdiff.mpr ⟨hx.1, by simp [hx_not.1, hx_not.2.1]⟩
    have h26_no : ∀ y ∈ commonRed18, y ≠ 26 → 7 ≤ ZMod.cyclicDist 26 y →
        ¬ cyclic43Red.Adj 26 y := by decide
    exact h26_no x (hs_in_18 hx_rem) hx_not.2.2
      (hmin7 26 h26 x hx.1 (Ne.symm hx_not.2.2)) (hc.1 h26 hx.1 (Ne.symm hx_not.2.2))
  have hs_lr : s \ {1, 8} ⊆ red18Left ∪ red18Right := by
    intro x hx
    have hx26 : x ≠ 26 := fun h ↦ hn26 (h ▸ (Finset.mem_sdiff.mp hx).1)
    exact (by decide : ∀ y ∈ commonRed18, y ≠ 26 → y ∈ red18Left ∪ red18Right)
      x (hs_in_18 hx) hx26
  have hsum_lr : (s ∩ red18Left).card + (s ∩ red18Right).card = 3 := by
    rw [card_inter_add_of_sdiff_partition (by decide) (by decide) (by decide) hs_lr,
      card_sdiff_eq_of_subset_eq 2 (pair_subset h1 h8) hc.2 (by decide)]
  have hleft_le2 := card_inter_le_two_of_pair red18Left {15, 22} hc hmin7 (by decide) (by decide)
  have hright_le2 := card_inter_le_two_of_pair red18Right {30, 37} hc hmin7 (by decide) (by decide)
  by_cases hleft : 2 ≤ (s ∩ red18Left).card
  · obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp (by omega : 0 < (s ∩ red18Right).card)
    rw [Finset.mem_inter] at hc_mem
    exact not_redK5_18_two_in_left hc hmin7 hleft ⟨c, hc_mem.2, hc_mem.1⟩
  · have hright2 : 2 ≤ (s ∩ red18Right).card := by omega
    let s' : Finset (ZMod 43) := s.image (edgeSymm 1 8)
    have hc' := isNClique_image_edgeSymm 1 8 hc
    have hmin7' : ∀ u ∈ s', ∀ v ∈ s', u ≠ v → 7 ≤ ZMod.cyclicDist u v := by
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨v0, hv0, rfl⟩
      rw [cyclicDist_edgeSymm]
      exact hmin7 u0 hu0 v0 hv0 fun h ↦ huv (congrArg (edgeSymm 1 8) h)
    have himg_right : red18Right.image (edgeSymm 1 8) = red18Left := by decide
    have himg_left : red18Left.image (edgeSymm 1 8) = red18Right := by decide
    have hsub_left : (s ∩ red18Right).image (edgeSymm 1 8) ⊆ s' ∩ red18Left := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rw [Finset.mem_inter] at hy ⊢
      exact ⟨Finset.mem_image_of_mem _ hy.1, himg_right ▸ Finset.mem_image_of_mem _ hy.2⟩
    have hleft' : 2 ≤ (s' ∩ red18Left).card := by
      calc
        2 ≤ (s ∩ red18Right).card := hright2
        _ = ((s ∩ red18Right).image (edgeSymm 1 8)).card :=
            (Finset.card_image_of_injective _ (edgeSymm_injective 1 8)).symm
        _ ≤ (s' ∩ red18Left).card := Finset.card_le_card hsub_left
    obtain ⟨c0, hc0⟩ := Finset.card_pos.mp (by omega : 0 < (s ∩ red18Left).card)
    rw [Finset.mem_inter] at hc0
    exact not_redK5_18_two_in_left hc' hmin7' hleft'
      ⟨edgeSymm 1 8 c0, himg_left ▸ Finset.mem_image_of_mem _ hc0.2,
        Finset.mem_image_of_mem _ hc0.1⟩

/-- Any red neighbour `a` of `1` in `cyclic43Red` with `1 ≤ (a - 1).val ≤ 8` is `2`, `3`, or `8`. -/
theorem red_neighbor_one_range_le_8 {a : ZMod 43} (ha : cyclic43Red.Adj 1 a)
    (h1 : 1 ≤ (a - 1).val) (h8 : (a - 1).val ≤ 8) :
    a = 2 ∨ a = 3 ∨ a = 8 :=
  (by decide : ∀ x : ZMod 43, cyclic43Red.Adj 1 x → 1 ≤ (x - 1).val → (x - 1).val ≤ 8 →
    x = 2 ∨ x = 3 ∨ x = 8) a ha h1 h8

/-- No standard red $K_5$ in `cyclic43Red` contains vertex `8` while omitting vertices `2` and
`3`. -/
theorem not_standard_redK5_of_eight_mem {s : Finset (ZMod 43)}
    (hs : IsStandardClique cyclic43Red s) (h8 : (8 : ZMod 43) ∈ s)
    (h2 : (2 : ZMod 43) ∉ s) (h3 : (3 : ZMod 43) ∉ s) : False := by
  rw [isStandardClique_def] at hs
  obtain ⟨hc, h1, a, ha, ha1, ha8, hmin⟩ := hs
  have ha_ne1 : a ≠ 1 := by
    intro h; subst h; simp at ha1
  have ha_eq8 : a = 8 := by
    rcases red_neighbor_one_range_le_8 (hc.1 h1 ha ha_ne1.symm) ha1 ha8 with rfl | rfl | rfl
    · exact absurd ha h2
    · exact absurd ha h3
    · rfl
  subst ha_eq8
  rw [(by decide : ((8 : ZMod 43) - 1).val = 7)] at hmin
  exact not_redK5_18_minDist7 hc h1 h8 hmin

end Papers.arxiv_2212_12630
