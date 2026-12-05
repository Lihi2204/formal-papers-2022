/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanting Zhang, Zhenzhen Lou, "Maxima of the
   Q-index: Graphs with no K1,t-minor", arXiv:2202.09569, https://arxiv.org/abs/2202.09569, DOI:
   https://doi.org/10.1016/j.laa.2022.08.004. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09569.LargeOrderLemmas

/-!
# Large-Order Structure (`A₁₀`, `A₁₁`): Lemmas 3.7, 3.8, and 3.9

This module introduces the refinement `A₁ = A₁₀ ⊔ A₁₁` (`nearApexA10`, `nearApexA11`) and proves
**Lemmas 3.7, 3.8, and 3.9** of Zhang–Lou (`arXiv:2202.09569`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_09569.nearApexA10`, `Papers.arxiv_2202_09569.nearApexA11`
- `Papers.arxiv_2202_09569.isClique_nearApexA10` (**Lemma 3.7**, `lem::3.7`)
- `Papers.arxiv_2202_09569.card_filter_not_adj_nearApexA11_eq_one` (**Lemma 3.7**, `lem::3.7`)
- `Papers.arxiv_2202_09569.card_nearApexA11_le_two` (**Lemma 3.8**, `lem::3.8`)
- `Papers.arxiv_2202_09569.le_eigenvector_unique_nonNbr_of_mem_nearApexA10`
  (**Lemma 3.9**, `lem::3.9`)

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.09569`):
- `A₁₀`, `A₁₁` (`main.tex:550`): `nearApexA10`, `nearApexA11`.
- `lem::3.7` (`main.tex:552-568`): `isClique_nearApexA10`,
  `card_filter_not_adj_nearApexA11_eq_one`.
- `lem::3.8` (`main.tex:570-623`): `card_nearApexA11_le_two`.
- `lem::3.9` (`main.tex:625-641`): `le_eigenvector_unique_nonNbr_of_mem_nearApexA10`.

## Formalization Notes

None for the declarations in this file.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2202_09569

open SimpleGraph

/-! ### 1. Refinement `A₁ = A₁₀ ⊔ A₁₁` and Degree Identities -/

section NearApexRefinement

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `A₁₀ = {v ∈ A₁ | d_A(v) = t - 3}`: vertices in `A₁` missing exactly one other vertex of
`N_G(u)`. -/
def nearApexA10 (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (u : V) : Finset V :=
  (nearApexA1 G t u).filter fun v ↦ ((G.neighborFinset u).filter (G.Adj v)).card = t - 3

lemma nearApexA10_def (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (u : V) :
    nearApexA10 G t u =
      (nearApexA1 G t u).filter fun v ↦ ((G.neighborFinset u).filter (G.Adj v)).card = t - 3 := by
  unfold nearApexA10; rfl

@[simp]
lemma mem_nearApexA10 {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {u v : V} :
    v ∈ nearApexA10 G t u ↔
      v ∈ nearApexA1 G t u ∧ ((G.neighborFinset u).filter (G.Adj v)).card = t - 3 := by
  rw [nearApexA10_def, Finset.mem_filter]

/-- `A₁₁ = A₁ \ A₁₀`: vertices in `A₁` missing at least two other vertices of `N_G(u)`. -/
def nearApexA11 (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (u : V) : Finset V :=
  nearApexA1 G t u \ nearApexA10 G t u

lemma nearApexA11_def (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (u : V) :
    nearApexA11 G t u = nearApexA1 G t u \ nearApexA10 G t u := by
  unfold nearApexA11; rfl

@[simp]
lemma mem_nearApexA11 {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {u v : V} :
    v ∈ nearApexA11 G t u ↔
      v ∈ nearApexA1 G t u ∧ ((G.neighborFinset u).filter (G.Adj v)).card ≠ t - 3 := by
  rw [nearApexA11_def, Finset.mem_sdiff, mem_nearApexA10]
  tauto

lemma disjoint_nearApexA10_nearApexA11 (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (u : V) :
    Disjoint (nearApexA10 G t u) (nearApexA11 G t u) := by
  rw [Finset.disjoint_left]
  intro v hv0 hv1
  exact (mem_nearApexA11.mp hv1).2 (mem_nearApexA10.mp hv0).2

lemma nearApexA10_union_nearApexA11 (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (u : V) :
    nearApexA10 G t u ∪ nearApexA11 G t u = nearApexA1 G t u := by
  ext v
  simp only [Finset.mem_union, mem_nearApexA10, mem_nearApexA11]
  tauto

lemma card_nearApexA10_add_card_nearApexA11 (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (u : V) :
    (nearApexA10 G t u).card + (nearApexA11 G t u).card = (nearApexA1 G t u).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_nearApexA10_nearApexA11 G t u),
    nearApexA10_union_nearApexA11]

/-- Every `v ∈ nearApexA11 G t u` (`|N_G(u)| = t - 1`) forces `4 ≤ t` and satisfies
`G.degree v ≤ t - 2`. -/
lemma four_le_and_degree_le_sub_two_of_mem_nearApexA11 {t : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hfree : IsStarMinorFree t G) {u v : V}
    (huA : (G.neighborFinset u).card = t - 1) (hv : v ∈ nearApexA11 G t u) :
    4 ≤ t ∧ G.degree v ≤ t - 2 := by
  rw [mem_nearApexA11] at hv
  have hvA : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr (mem_nearApexA1.mp hv.1).1
  have h1 := degree_mem_A_eq hvA
  have h2 := card_filter_adj_le_sub_three_of_mem_nearApexA1 huA hv.1
  have h3 := card_neighborFinset_inter_outerVerts_le_one_of_mem_A hfree huA hvA
  have hne := hv.2
  have ht4 : 4 ≤ t := by omega
  exact ⟨ht4, by omega⟩

end NearApexRefinement

/-! ### 2. Lemma 3.7, Lemma 3.8, and Lemma 3.9 -/

section Lemmas37To39

/-- **Lemma 3.7 (part 1)** (`lem::3.7`, `main.tex:552-566`): for `t ≥ 3`, `n ≥ t + 2`, if
`3 ≤ |A₁|`, then `G[A₁₀]` is a clique. -/
theorem isClique_nearApexA10 {V : Type*} [Fintype V] [DecidableEq V] {t n : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 2 ≤ n)
    (hcard : Fintype.card V = n) (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    {u : V} (hu_max : ∀ v, x v ≤ x u) (hA1_ge3 : 3 ≤ (nearApexA1 G t u).card) :
    G.IsClique (nearApexA10 G t u : Set V) := by
  classical
  have huA := card_neighborFinset_perronMax_eq ht (by omega) hcard hfree hmax hx_pos hx_eig hu_max
  obtain ⟨h2_sec, _⟩ := two_le_card_secondNbrs ht hn hcard hconn hfree hmax hx_pos hx_eig hu_max
  intro v₁ hv₁ v₂ hv₂ hne
  by_contra hnv12
  simp only [Finset.mem_coe, mem_nearApexA10] at hv₁ hv₂
  have hv₁A : v₁ ∈ G.neighborFinset u := (G.mem_neighborFinset u v₁).mpr (mem_nearApexA1.mp hv₁.1).1
  have hv₂A : v₂ ∈ G.neighborFinset u := (G.mem_neighborFinset u v₂).mpr (mem_nearApexA1.mp hv₂.1).1
  have hfv₁ := adj_all_erase_of_filter_card_eq_sub_three huA hv₁A hv₂A hne.symm hnv12 hv₁.2
  have hfv₂ := adj_all_erase_of_filter_card_eq_sub_three huA hv₂A hv₁A hne
    (fun h ↦ hnv12 h.symm) hv₂.2
  have hv₁_dB := card_neighborFinset_inter_outerVerts_eq_one_of_mem_nearApexA1
    ht hn hcard hconn hfree hmax hx_pos hx_eig hu_max hv₁.1
  have hv₂_dB := card_neighborFinset_inter_outerVerts_eq_one_of_mem_nearApexA1
    ht hn hcard hconn hfree hmax hx_pos hx_eig hu_max hv₂.1
  obtain ⟨w₁, hw₁_eq⟩ := Finset.card_eq_one.mp hv₁_dB
  obtain ⟨w₂, hw₂_eq⟩ := Finset.card_eq_one.mp hv₂_dB
  have hw₁_in : w₁ ∈ G.neighborFinset v₁ ∩ outerVerts G u := hw₁_eq ▸ Finset.mem_singleton_self w₁
  have hw₂_in : w₂ ∈ G.neighborFinset v₂ ∩ outerVerts G u := hw₂_eq ▸ Finset.mem_singleton_self w₂
  have hv₁w₁ : G.Adj v₁ w₁ := (G.mem_neighborFinset v₁ w₁).mp (Finset.mem_inter.mp hw₁_in).1
  have hw₁B : w₁ ∈ outerVerts G u := (Finset.mem_inter.mp hw₁_in).2
  have hv₂w₂ : G.Adj v₂ w₂ := (G.mem_neighborFinset v₂ w₂).mp (Finset.mem_inter.mp hw₂_in).1
  have hw₂B : w₂ ∈ outerVerts G u := (Finset.mem_inter.mp hw₂_in).2
  have hv₂_mem_er : v₂ ∈ (nearApexA1 G t u).erase v₁ := Finset.mem_erase.mpr ⟨hne.symm, hv₂.1⟩
  have hcard_er2 : (((nearApexA1 G t u).erase v₁).erase v₂).card = (nearApexA1 G t u).card - 2 := by
    rw [Finset.card_erase_of_mem hv₂_mem_er, Finset.card_erase_of_mem hv₁.1]
    omega
  obtain ⟨v₃, hv₃_mem⟩ := Finset.card_pos.mp (by omega :
    0 < (((nearApexA1 G t u).erase v₁).erase v₂).card)
  have hv₃_ne2 : v₃ ≠ v₂ := (Finset.mem_erase.mp hv₃_mem).1
  have hv₃_ne1 : v₃ ≠ v₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv₃_mem).2).1
  have hv₃A1 : v₃ ∈ nearApexA1 G t u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv₃_mem).2).2
  have hv₃A : v₃ ∈ G.neighborFinset u := (G.mem_neighborFinset u v₃).mpr (mem_nearApexA1.mp hv₃A1).1
  have hv₃_dB := card_neighborFinset_inter_outerVerts_eq_one_of_mem_nearApexA1
    ht hn hcard hconn hfree hmax hx_pos hx_eig hu_max hv₃A1
  obtain ⟨w₃, hw₃_eq⟩ := Finset.card_eq_one.mp hv₃_dB
  have hw₃_in : w₃ ∈ G.neighborFinset v₃ ∩ outerVerts G u := hw₃_eq ▸ Finset.mem_singleton_self w₃
  have hv₃w₃ : G.Adj v₃ w₃ := (G.mem_neighborFinset v₃ w₃).mp (Finset.mem_inter.mp hw₃_in).1
  have hw₃B : w₃ ∈ outerVerts G u := (Finset.mem_inter.mp hw₃_in).2
  have hv₁v₃ : G.Adj v₁ v₃ := by
    have hmem : v₃ ∈ ((G.neighborFinset u).erase v₁).erase v₂ :=
      Finset.mem_erase.mpr ⟨hv₃_ne2, Finset.mem_erase.mpr ⟨hv₃_ne1, hv₃A⟩⟩
    rw [← hfv₁, Finset.mem_filter] at hmem; exact hmem.2
  have hv₂v₃ : G.Adj v₂ v₃ := by
    have hmem : v₃ ∈ ((G.neighborFinset u).erase v₂).erase v₁ :=
      Finset.mem_erase.mpr ⟨hv₃_ne1, Finset.mem_erase.mpr ⟨hv₃_ne2, hv₃A⟩⟩
    rw [← hfv₂, Finset.mem_filter] at hmem; exact hmem.2
  have cover_with : ∀ {a b w_a w_b : V}, a ∈ ({v₁, v₂} : Finset V) →
      a ∈ G.neighborFinset u → b ∈ G.neighborFinset u → a ≠ b → G.Adj a b →
      w_a ∈ outerVerts G u → w_b ∈ outerVerts G u → w_a ≠ w_b →
      G.Adj a w_a → G.Adj b w_b →
      ((a = v₁ ∧ (∀ y ∈ ((G.neighborFinset u).erase v₁).erase v₂, G.Adj v₁ y) ∧ G.Adj v₂ b) ∨
       (a = v₂ ∧ (∀ y ∈ ((G.neighborFinset u).erase v₂).erase v₁, G.Adj v₂ y) ∧ G.Adj v₁ b)) →
      False := by
    intro a b w_a w_b _ haA _ hne_ab hab hwa hwb hw_ne hawa hbwb hcases
    refine false_of_double_star_cover hfree huA ⟨a, haA⟩ hwa hwb hw_ne hab fun y hy ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_union, mem_neighborFinset] at hy ⊢
    rcases hy with hyu | hywa | hywb | hyA
    · rw [hyu]; exact Or.inl ((G.mem_neighborFinset u a).mp haA).symm
    · rw [hywa]; exact Or.inl hawa
    · rw [hywb]; exact Or.inr hbwb
    · rcases hcases with ⟨ha_eq, hadj_a, hv₂b⟩ | ⟨ha_eq, hadj_a, hv₁b⟩
      · by_cases hy1 : y = v₁
        · rw [hy1, ← ha_eq]; exact Or.inr hab.symm
        · by_cases hy2 : y = v₂
          · rw [hy2]; exact Or.inr hv₂b.symm
          · exact Or.inl (ha_eq ▸ hadj_a y (Finset.mem_erase.mpr ⟨hy2, Finset.mem_erase.mpr
              ⟨hy1, (G.mem_neighborFinset u y).mpr hyA⟩⟩))
      · by_cases hy2 : y = v₂
        · rw [hy2, ← ha_eq]; exact Or.inr hab.symm
        · by_cases hy1 : y = v₁
          · rw [hy1]; exact Or.inr hv₁b.symm
          · exact Or.inl (ha_eq ▸ hadj_a y (Finset.mem_erase.mpr ⟨hy1, Finset.mem_erase.mpr
              ⟨hy2, (G.mem_neighborFinset u y).mpr hyA⟩⟩))
  have hadj_er₁ : ∀ y ∈ ((G.neighborFinset u).erase v₁).erase v₂, G.Adj v₁ y := fun y hy ↦ by
    rw [← hfv₁, Finset.mem_filter] at hy; exact hy.2
  have hadj_er₂ : ∀ y ∈ ((G.neighborFinset u).erase v₂).erase v₁, G.Adj v₂ y := fun y hy ↦ by
    rw [← hfv₂, Finset.mem_filter] at hy; exact hy.2
  by_cases hw13 : w₁ = w₃
  · subst hw13
    by_cases hw12 : w₁ = w₂
    · subst hw12
      obtain ⟨w₄, hw₄_mem, hw₄_ne⟩ := Finset.exists_mem_ne h2_sec w₁
      obtain ⟨hw₄B, v₄, hv₄A, hv₄w₄⟩ := mem_secondNbrs.mp hw₄_mem
      have hv₄_ne1 : v₄ ≠ v₁ := fun h ↦ by
        have : w₄ ∈ G.neighborFinset v₁ ∩ outerVerts G u :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₁ w₄).mpr (h ▸ hv₄w₄), hw₄B⟩
        rw [hw₁_eq, Finset.mem_singleton] at this; exact hw₄_ne this
      have hv₄_ne2 : v₄ ≠ v₂ := fun h ↦ by
        have : w₄ ∈ G.neighborFinset v₂ ∩ outerVerts G u :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₂ w₄).mpr (h ▸ hv₄w₄), hw₄B⟩
        rw [hw₂_eq, Finset.mem_singleton] at this; exact hw₄_ne this
      have hv₁v₄ : G.Adj v₁ v₄ := hadj_er₁ v₄
        (Finset.mem_erase.mpr ⟨hv₄_ne2, Finset.mem_erase.mpr ⟨hv₄_ne1, hv₄A⟩⟩)
      have hv₂v₄ : G.Adj v₂ v₄ := hadj_er₂ v₄
        (Finset.mem_erase.mpr ⟨hv₄_ne1, Finset.mem_erase.mpr ⟨hv₄_ne2, hv₄A⟩⟩)
      exact cover_with (Finset.mem_insert_self _ _) hv₁A hv₄A hv₄_ne1.symm hv₁v₄
        hw₁B hw₄B hw₄_ne.symm hv₁w₁ hv₄w₄ (Or.inl ⟨rfl, hadj_er₁, hv₂v₄⟩)
    · exact cover_with (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        hv₂A hv₃A hv₃_ne2.symm hv₂v₃ hw₂B hw₃B (Ne.symm hw12) hv₂w₂ hv₃w₃
        (Or.inr ⟨rfl, hadj_er₂, hv₁v₃⟩)
  · exact cover_with (Finset.mem_insert_self _ _) hv₁A hv₃A hv₃_ne1.symm hv₁v₃
      hw₁B hw₃B hw13 hv₁w₁ hv₃w₃ (Or.inl ⟨rfl, hadj_er₁, hv₂v₃⟩)

/-- **Lemma 3.7 (part 2)** (`lem::3.7`, `main.tex:553, 566`): for `t ≥ 3`, `n ≥ t + 2`, if
`3 ≤ |A₁|`, then every `v ∈ A₁₀` has a unique non-neighbor in `A₁₁` (which is also its unique
non-neighbor in `A \ {v}`). -/
theorem card_filter_not_adj_nearApexA11_eq_one {V : Type*} [Fintype V] [DecidableEq V] {t n : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 2 ≤ n)
    (hcard : Fintype.card V = n) (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    {u : V} (hu_max : ∀ v, x v ≤ x u) (hA1_ge3 : 3 ≤ (nearApexA1 G t u).card)
    {v : V} (hv : v ∈ nearApexA10 G t u) :
    ((nearApexA11 G t u).filter fun y ↦ ¬ G.Adj v y).card = 1 ∧
      ∀ y ∈ (nearApexA11 G t u).filter (fun y ↦ ¬ G.Adj v y),
        (G.neighborFinset u).filter (G.Adj v) = ((G.neighborFinset u).erase v).erase y := by
  classical
  have huA := card_neighborFinset_perronMax_eq ht (by omega) hcard hfree hmax hx_pos hx_eig hu_max
  have hclq := isClique_nearApexA10 ht hn hcard hconn hfree hmax hx_pos hx_eig hu_max hA1_ge3
  have hv_mem := mem_nearApexA10.mp hv
  have hvA : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr (mem_nearApexA1.mp hv_mem.1).1
  let S := (G.neighborFinset u).erase v \ (G.neighborFinset u).filter (G.Adj v)
  have hsub : (G.neighborFinset u).filter (G.Adj v) ⊆ (G.neighborFinset u).erase v := fun y hy ↦
    Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hy).2).symm,
      (Finset.mem_filter.mp hy).1⟩
  have hS_card : S.card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem hvA, huA, hv_mem.2]; omega
  have hS_eq : (nearApexA11 G t u).filter (fun y ↦ ¬ G.Adj v y) = S := by
    ext y
    simp only [S, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, mem_nearApexA11]
    constructor
    · rintro ⟨⟨hy1, _⟩, hnv⟩
      have hyA : y ∈ G.neighborFinset u :=
        (G.mem_neighborFinset u y).mpr (mem_nearApexA1.mp hy1).1
      have hyv : y ≠ v := fun h ↦ by
        subst h; exact absurd hv_mem.2 ‹_›
      exact ⟨⟨hyv, hyA⟩, fun ⟨_, hvy⟩ ↦ hnv hvy⟩
    · rintro ⟨⟨hyv, hyA⟩, hnot⟩
      have hnv : ¬ G.Adj v y := fun h ↦ hnot ⟨hyA, h⟩
      have hyA1 : y ∈ nearApexA1 G t u := by
        rw [mem_nearApexA1]
        refine ⟨(G.mem_neighborFinset u y).mp hyA, fun heq ↦ hnv ?_⟩
        exact (adj_of_mem_nearApexA0 huA (mem_nearApexA0.mpr
          ⟨(G.mem_neighborFinset u y).mp hyA, heq⟩) hvA hyv.symm).symm
      have hy_not10 : y ∉ nearApexA10 G t u := fun hy10 ↦ hnv (hclq hv hy10 hyv.symm)
      rw [mem_nearApexA10] at hy_not10
      exact ⟨⟨hyA1, fun h ↦ hy_not10 ⟨hyA1, h⟩⟩, hnv⟩
  refine ⟨hS_eq ▸ hS_card, fun y hy ↦ ?_⟩
  rw [hS_eq] at hy
  have hy_in := Finset.mem_sdiff.mp hy
  have hyv : y ≠ v := (Finset.mem_erase.mp hy_in.1).1
  have hyA : y ∈ G.neighborFinset u := (Finset.mem_erase.mp hy_in.1).2
  have hnv : ¬ G.Adj v y := fun h ↦ hy_in.2 (Finset.mem_filter.mpr ⟨hyA, h⟩)
  exact adj_all_erase_of_filter_card_eq_sub_three huA hvA hyA hyv hnv hv_mem.2

/-- **Lemma 3.8** (`lem::3.8`, `main.tex:570-623`): for `t ≥ 3`, `n ≥ t + 2`, any connected
`n`-vertex `K_{1,t}`-minor-free Q-index maximizer `G` and Perron-maximum vertex `u*` satisfy
`|A₁₁| ≤ 2`. -/
theorem card_nearApexA11_le_two {V : Type*} [Fintype V] [DecidableEq V] {t n : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 2 ≤ n)
    (hcard : Fintype.card V = n) (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    {u : V} (hu_max : ∀ v, x v ≤ x u) :
    (nearApexA11 G t u).card ≤ 2 := by
  classical
  by_contra! hge3
  have huA := card_neighborFinset_perronMax_eq ht (by omega) hcard hfree hmax hx_pos hx_eig hu_max
  obtain ⟨a_any, ha_any⟩ := Finset.card_pos.mp (by omega : 0 < (nearApexA11 G t u).card)
  have ⟨ht4, _⟩ := four_le_and_degree_le_sub_two_of_mem_nearApexA11 hfree huA ha_any
  have hA11_sub_A1 : nearApexA11 G t u ⊆ nearApexA1 G t u := Finset.sdiff_subset
  have hA1_ge3 : 3 ≤ (nearApexA1 G t u).card := by
    have := Finset.card_le_card hA11_sub_A1
    omega
  have hA11_deg : ∀ v ∈ nearApexA11 G t u, G.degree v ≤ t - 2 := fun v hv ↦
    (four_le_and_degree_le_sub_two_of_mem_nearApexA11 hfree huA hv).2
  have hA11_sub_A : nearApexA11 G t u ⊆ G.neighborFinset u := fun v hv ↦
    (G.mem_neighborFinset u v).mpr (mem_nearApexA1.mp (hA11_sub_A1 hv)).1
  obtain ⟨z, hz_max, hz_deg⟩ := exists_merrisMax_degree_eq ht (by omega) hcard hconn hfree hmax
  have hlt_mer := lt_merrisVertexBound_of_extremal ht hn hcard hconn hmax hz_max
  have contra_of_two : ∀ {a b : V}, a ∈ nearApexA11 G t u → b ∈ nearApexA11 G t u →
      a ≠ b → G.Adj z a → G.Adj z b → False := fun ha hb hab hza hzb ↦
    merrisVertexBound_lt_contradiction_two ht hfree hz_deg hlt_mer hab hza hzb
      (hA11_deg _ ha) (hA11_deg _ hb)
  rcases mem_apex_trichotomy G u z with hzu | hzA | hzB
  · obtain ⟨a, ha, b, hb, hab⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (nearApexA11 G t u).card)
    exact contra_of_two ha hb hab (hzu ▸ (G.mem_neighborFinset u a).mp (hA11_sub_A ha))
      (hzu ▸ (G.mem_neighborFinset u b).mp (hA11_sub_A hb))
  · by_cases hzA0 : z ∈ nearApexA0 G t u
    · obtain ⟨a, ha, b, hb, hab⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (nearApexA11 G t u).card)
      have ha_ne : a ≠ z := fun h ↦ Finset.disjoint_left.mp
        (disjoint_nearApexA0_nearApexA1 G t u) hzA0 (h ▸ hA11_sub_A1 ha)
      have hb_ne : b ≠ z := fun h ↦ Finset.disjoint_left.mp
        (disjoint_nearApexA0_nearApexA1 G t u) hzA0 (h ▸ hA11_sub_A1 hb)
      exact contra_of_two ha hb hab
        (adj_of_mem_nearApexA0 huA hzA0 (hA11_sub_A ha) ha_ne)
        (adj_of_mem_nearApexA0 huA hzA0 (hA11_sub_A hb) hb_ne)
    · by_cases hz10 : z ∈ nearApexA10 G t u
      · obtain ⟨h1_non, _⟩ := card_filter_not_adj_nearApexA11_eq_one ht hn hcard hconn hfree hmax
          hx_pos hx_eig hu_max hA1_ge3 hz10
        let Adj11 := (nearApexA11 G t u).filter (fun y ↦ G.Adj z y)
        have hpart : Adj11.card + ((nearApexA11 G t u).filter (fun y ↦ ¬ G.Adj z y)).card =
            (nearApexA11 G t u).card :=
          Finset.card_filter_add_card_filter_not (fun y ↦ G.Adj z y)
        rw [h1_non] at hpart
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < Adj11.card)
        rw [Finset.mem_filter] at ha hb
        exact contra_of_two ha.1 hb.1 hab ha.2 hb.2
      · have hz11 : z ∈ nearApexA11 G t u := by
          rw [mem_nearApexA11]
          refine ⟨by rw [nearApexA1_def, Finset.mem_sdiff]; exact ⟨hzA, hzA0⟩, fun h ↦ hz10 ?_⟩
          rw [mem_nearApexA10]
          exact ⟨by rw [nearApexA1_def, Finset.mem_sdiff]; exact ⟨hzA, hzA0⟩, h⟩
        have := hA11_deg z hz11
        omega
  · have hz_sec : z ∈ secondNbrs G u := by
      by_contra hz_not
      have := degree_outerVert_le_two_of_notMem_secondNbrs hconn hfree huA hzB hz_not
      omega
    have hz_B1 := (card_neighborFinset_inter_outerVerts_le_two hconn hfree huA hzB).2 hz_sec
    have hz_sub : G.neighborFinset z ⊆
        (G.neighborFinset z ∩ G.neighborFinset u) ∪ (G.neighborFinset z ∩ outerVerts G u) := by
      intro y hy
      rcases mem_apex_trichotomy G u y with hyu | hyA | hyB
      · exact absurd (hyu ▸ (G.mem_neighborFinset z y).mp hy).symm (mem_outerVerts.mp hzB).2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyA⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, hyB⟩)
    have hcard_un := (Finset.card_le_card hz_sub).trans (Finset.card_union_le _ _)
    rw [card_neighborFinset_eq_degree, hz_deg] at hcard_un
    have hmiss : (G.neighborFinset u \ (G.neighborFinset z ∩ G.neighborFinset u)).card ≤ 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, huA]; omega
    let Adj11 := nearApexA11 G t u ∩ (G.neighborFinset z ∩ G.neighborFinset u)
    have hsub_sdiff : nearApexA11 G t u \ Adj11 ⊆
        G.neighborFinset u \ (G.neighborFinset z ∩ G.neighborFinset u) := fun y hy ↦ by
      rw [Finset.mem_sdiff] at hy ⊢
      exact ⟨hA11_sub_A hy.1, fun h ↦ hy.2 (Finset.mem_inter.mpr ⟨hy.1, h⟩)⟩
    have hcard_Adj11 : 2 ≤ Adj11.card := by
      have hle1 := (Finset.card_le_card hsub_sdiff).trans hmiss
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_left] at hle1
      dsimp only [Adj11] at hle1 ⊢
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < Adj11.card)
    simp only [Adj11, Finset.mem_inter, mem_neighborFinset] at ha hb
    exact contra_of_two ha.1 hb.1 hab ha.2.1 hb.2.1

/-- **Lemma 3.9** (`lem::3.9`, `main.tex:625-641`): if `v₀ ∈ A₁₀` is adjacent to `w₀ ∈ B` and misses
`v_non ∈ A \ {v₀}`, then `x w₀ ≤ x v_non`. -/
theorem le_eigenvector_unique_nonNbr_of_mem_nearApexA10 {V : Type*} [Fintype V] [DecidableEq V]
    {t n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 2 ≤ n)
    (hcard : Fintype.card V = n) (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    {u : V} (hu_max : ∀ v, x v ≤ x u) {v₀ w₀ v_non : V}
    (hv₀ : v₀ ∈ nearApexA10 G t u) (hw₀ : w₀ ∈ outerVerts G u) (hvw₀ : G.Adj v₀ w₀)
    (hv_nonA : v_non ∈ G.neighborFinset u) (hv_ne : v_non ≠ v₀) (hnv : ¬ G.Adj v₀ v_non) :
    x w₀ ≤ x v_non := by
  classical
  have huA := card_neighborFinset_perronMax_eq ht (by omega) hcard hfree hmax hx_pos hx_eig hu_max
  have hv₀_mem := mem_nearApexA10.mp hv₀
  have hv₀A : v₀ ∈ G.neighborFinset u :=
    (G.mem_neighborFinset u v₀).mpr (mem_nearApexA1.mp hv₀_mem.1).1
  have hv₀_dB := card_neighborFinset_inter_outerVerts_eq_one_of_mem_nearApexA1
    ht hn hcard hconn hfree hmax hx_pos hx_eig hu_max hv₀_mem.1
  have hw₀_inter : G.neighborFinset v₀ ∩ outerVerts G u = {w₀} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₀ w₀).mpr hvw₀, hw₀⟩))
      (by rw [hv₀_dB, Finset.card_singleton])).symm
  have hfilter := adj_all_erase_of_filter_card_eq_sub_three huA hv₀A hv_nonA hv_ne hnv hv₀_mem.2
  let S := ((G.neighborFinset u).erase v₀).erase v_non
  have hNu_eq : G.neighborFinset u = insert v₀ (insert v_non S) := by
    ext y; simp only [S, Finset.mem_insert, Finset.mem_erase]
    refine ⟨fun hy ↦ ?_, by rintro (rfl | rfl | ⟨_, _, h⟩) <;> assumption⟩
    by_cases hy0 : y = v₀
    · exact Or.inl hy0
    · by_cases hyn : y = v_non
      · exact Or.inr (Or.inl hyn)
      · exact Or.inr (Or.inr ⟨hyn, hy0, hy⟩)
  have hNv₀_eq : G.neighborFinset v₀ = insert u (insert w₀ S) := by
    ext y; simp only [S, Finset.mem_insert, Finset.mem_erase, mem_neighborFinset]
    constructor
    · intro hy0
      rcases mem_apex_trichotomy G u y with rfl | hyA | hyB
      · exact Or.inl rfl
      · have hy_f : y ∈ (G.neighborFinset u).filter (G.Adj v₀) := Finset.mem_filter.mpr ⟨hyA, hy0⟩
        rw [hfilter, Finset.mem_erase, Finset.mem_erase] at hy_f
        exact Or.inr (Or.inr ⟨hy_f.1, hy_f.2.1, (G.mem_neighborFinset u y).mp hy_f.2.2⟩)
      · have hy_in : y ∈ G.neighborFinset v₀ ∩ outerVerts G u :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₀ y).mpr hy0, hyB⟩
        rw [hw₀_inter, Finset.mem_singleton] at hy_in
        exact Or.inr (Or.inl hy_in)
    · rintro (hyu | rfl | ⟨hyn, hy0, hyA⟩)
      · exact hyu ▸ ((G.mem_neighborFinset u v₀).mp hv₀A).symm
      · exact hvw₀
      · have hy_f : y ∈ ((G.neighborFinset u).erase v₀).erase v_non :=
          Finset.mem_erase.mpr ⟨hyn, Finset.mem_erase.mpr
            ⟨hy0, (G.mem_neighborFinset u y).mpr hyA⟩⟩
        rw [← hfilter, Finset.mem_filter] at hy_f
        exact hy_f.2
  have hdu : G.degree u = t - 1 := by rw [← card_neighborFinset_eq_degree, huA]
  have hdv₀ : G.degree v₀ = t - 1 := by
    have := degree_mem_A_eq hv₀A; rw [hv₀_mem.2, hv₀_dB] at this; omega
  have hq_gt := two_mul_sub_three_lt_signlessLapSpectralRadius ht (by omega) hcard hmax
  have hq_t2 : (t : ℝ) - 2 < G.signlessLapSpectralRadius := by
    have : (3 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
    linarith
  have hw₀_not_S : w₀ ∉ S := fun h ↦
    (mem_outerVerts.mp hw₀).2 ((G.mem_neighborFinset u w₀).mp (Finset.mem_erase.mp
      (Finset.mem_erase.mp h).2).2)
  have hu_not_S : u ∉ insert w₀ S := fun h ↦ by
    rcases Finset.mem_insert.mp h with huw | huS
    · exact (mem_outerVerts.mp hw₀).1 huw.symm
    · exact G.notMem_neighborFinset_self u (Finset.mem_erase.mp (Finset.mem_erase.mp huS).2).2
  exact eig_diff_le_of_max (by omega) hx_eig hq_t2 (hu_max v₀) hdu hdv₀
    (by simp [S, hv_ne.symm]) (by simp [S]) hu_not_S hw₀_not_S hNu_eq hNv₀_eq

end Lemmas37To39

end Papers.arxiv_2202_09569
