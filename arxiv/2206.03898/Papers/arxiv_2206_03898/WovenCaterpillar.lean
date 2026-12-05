module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simona Boyadzhiyska, Dennis Clemens,
   Pranshu Gupta, Jonathan Rollin, "Ramsey Equivalence for Asymmetric Pairs of Graphs",
   arXiv:2206.03898, https://arxiv.org/abs/2206.03898, DOI: https://doi.org/10.1137/23m1558239.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2206_03898.Defs

import PaperLib.Combinatorics.Caterpillar.Parameterized
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Papers.arxiv_2206_03898.StarClique
import Papers.arxiv_2206_03898.WovenProp

/-!
# Suitable Caterpillars and Main Ramsey Equivalence Theorems

This module formalizes the `2(s + 1)^2`-wovenness of `s`-suitable caterpillars
(`paper.tex:623-675`) and Theorem 1.6 (`\label{thm:StarCaterpillar}`,
`\label{thm:equivalentpairs}`, `paper.tex:216-222`) of Simona Boyadzhiyska, Dennis Clemens,
Pranshu Gupta, and Jonathan Rollin, *Ramsey equivalence for asymmetric pairs of graphs*
(`arXiv:2206.03898`, DOI `10.1137/23m1558239`, CC BY 4.0), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2206.03898».suitableCaterpillar_isKWoven`: every `s`-suitable caterpillar is
  `2(s + 1)^2`-woven.
- `Papers.«arxiv-2206.03898».thm_starCaterpillar`: Theorem 1.6(b) (`\label{thm:StarCaterpillar}`):
  for every star with at least two edges or suitable caterpillar `T`, `a ≥ 1`, `b ≥ 2`, and
  sufficiently large `t`, `(T, K_t) ~ (T, K_t · a K_b)`.
- `Papers.«arxiv-2206.03898».thm_equivalentPairs`: Theorem 1.6 (`\label{thm:equivalentpairs}`),
  bundling parts (a) and (b).

## Source correspondence

- `paper.tex:623-675`: `suitableCaterpillar_isKWoven`.
- `paper.tex:219-220` (`\label{thm:StarCaterpillar}`): `thm_starCaterpillar`.
- `paper.tex:216-222` (`\label{thm:equivalentpairs}`): `thm_equivalentPairs`.

-/

public section

namespace Papers.arxiv_2206_03898

open SimpleGraph

/-! ### 1. k-Wovenness of Suitable Caterpillars -/

section CaterpillarWoven

private lemma caterpillarGraph_three_adj_iff {s s' : ℕ}
    {x y : Fin 3 ⊕ (Σ i : Fin 3, Fin ((![s, s', s] : Fin 3 → ℕ) i))} :
    (caterpillarGraph (![s, s', s] : Fin 3 → ℕ)).Adj x y ↔
      ((x = .inl 0 ∧ y = .inl 1) ∨ (x = .inl 1 ∧ y = .inl 0) ∨
       (x = .inl 1 ∧ y = .inl 2) ∨ (x = .inl 2 ∧ y = .inl 1)) ∨
      (∃ i k, (x = .inl i ∧ y = .inr ⟨i, k⟩) ∨ (x = .inr ⟨i, k⟩ ∧ y = .inl i)) := by
  rcases x with i | ⟨i, k₁⟩ <;> rcases y with j | ⟨j, k₂⟩
  · rw [caterpillarGraph_adj_inl_inl]
    fin_cases i <;> fin_cases j <;> simp [pathGraph_adj]
  · rw [caterpillarGraph_adj_inl_inr]
    refine ⟨fun h ↦ by cases h; exact Or.inr ⟨_, k₂, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    rintro (h | ⟨i', k', ⟨h1, h2⟩ | ⟨h1, _⟩⟩)
    · simp at h
    · cases h1; cases h2; rfl
    · simp at h1
  · rw [caterpillarGraph_adj_inr_inl]
    refine ⟨fun h ↦ by cases h; exact Or.inr ⟨_, k₁, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
    rintro (h | ⟨i', k', ⟨h1, _⟩ | ⟨h1, h2⟩⟩)
    · simp at h
    · simp at h1
    · cases h2; cases h1; rfl
  · simp [caterpillarGraph_adj_inr_inr]

private lemma caterpillarGraph_three_degree_le_of_leaf_nb {s s' : ℕ}
    {V : Type*} [Finite V] {F : SimpleGraph V} {u v : V} (huv : F.Adj u v)
    (hnoF' : ¬ (caterpillarGraph (![s, s', s] : Fin 3 → ℕ) ⊑ F.deleteEdges {s(u, v)}))
    (f : (caterpillarGraph (![s, s', s] : Fin 3 → ℕ)).Copy F)
    (hall : ∃ x y, (caterpillarGraph (![s, s', s] : Fin 3 → ℕ)).Adj x y ∧
      s(f x, f y) = s(u, v))
    {w₀ : Fin 3 ⊕ (Σ i : Fin 3, Fin ((![s, s', s] : Fin 3 → ℕ) i))}
    (hw₀_leaf : (caterpillarGraph (![s, s', s] : Fin 3 → ℕ)).IsLeaf w₀)
    (hfw₀ : f w₀ = u) :
    ((F.deleteEdges {s(u, v)}).neighborSet v).ncard ≤ 1 + 2 * s + s' := by
  classical
  have := Fintype.ofFinite V
  let p : Fin 3 → ℕ := ![s, s', s]
  let T₀ := caterpillarGraph p
  let F' := F.deleteEdges {s(u, v)}
  obtain ⟨z₀, hz₀⟩ := hw₀_leaf.nonempty_neighborSet
  have hz₀_eq : ∀ z, T₀.Adj w₀ z → z = z₀ := fun z hz ↦ hw₀_leaf.eq_of_adj hz hz₀
  have hfz₀ : f z₀ = v := by
    have hstep : ∀ a b, T₀.Adj a b → u = f a → s(f a, f b) = s(u, v) → f z₀ = v := by
      intro a b hab hfa heq
      have haw : a = w₀ := f.injective (hfa.symm.trans hfw₀.symm)
      subst haw
      have hbz : b = z₀ := hz₀_eq b hab
      subst hbz; rw [hfw₀] at heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact (huv.ne h1).elim
    obtain ⟨x, y, hxy, heq⟩ := hall
    rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left u v : u ∈ s(f x, f y)) with hfx | hfy
    · exact hstep x y hxy hfx heq
    · exact hstep y x hxy.symm hfy (Sym2.eq_swap.trans heq)
  by_contra! hgt
  rw [← F'.coe_neighborFinset, Set.ncard_coe_finset] at hgt
  let usedOther : Finset V := (Finset.univ.erase w₀).image f
  have hcard_used : usedOther.card = 2 + 2 * s + s' := by
    have hinj : Function.Injective (fun x ↦ f x) := f.injective
    dsimp only [usedOther]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, card_caterpillarGraph_vertex]
    simp [Fin.sum_univ_three]; omega
  have hv_mem_used : v ∈ usedOther := Finset.mem_image.mpr
    ⟨z₀, Finset.mem_erase.mpr ⟨T₀.ne_of_adj hz₀.symm, Finset.mem_univ _⟩, hfz₀⟩
  have hex : (F'.neighborFinset v \ usedOther).Nonempty := by
    have hsub : F'.neighborFinset v ∩ usedOther ⊆ usedOther.erase v := fun x hx ↦ by
      rw [Finset.mem_inter] at hx
      exact Finset.mem_erase.mpr ⟨fun h ↦
        F'.loopless.irrefl v ((F'.mem_neighborFinset v v).mp (h ▸ hx.1)), hx.2⟩
    have hinter_le : (F'.neighborFinset v ∩ usedOther).card ≤ 1 + 2 * s + s' := by
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv_mem_used, hcard_used] at this; omega
    have := Finset.card_sdiff_add_card_inter (F'.neighborFinset v) usedOther
    exact Finset.card_pos.mp (by omega)
  obtain ⟨w, hw⟩ := hex
  obtain ⟨hw_nb, hw_not⟩ := Finset.mem_sdiff.mp hw
  have hw_F' : F'.Adj v w := (F'.mem_neighborFinset v w).mp hw_nb
  let f' : Fin 3 ⊕ (Σ i : Fin 3, Fin (p i)) → V := fun x ↦ if x = w₀ then w else f x
  have hf'_inj : Function.Injective f' := by
    intro x y hxy; dsimp only [f'] at hxy; split_ifs at hxy with hx hy hy
    · rw [hx, hy]
    · exact (hw_not (Finset.mem_image.mpr
        ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩, hxy.symm⟩)).elim
    · exact (hw_not (Finset.mem_image.mpr
        ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, hxy⟩)).elim
    · exact f.injective hxy
  have hf'_adj : ∀ {x y}, T₀.Adj x y → F'.Adj (f' x) (f' y) := by
    intro x y hxy; dsimp only [f']; split_ifs with hx hy hy
    · rw [hx, hy] at hxy; exact (T₀.loopless.irrefl w₀ hxy).elim
    · subst hx; rw [hz₀_eq y hxy, hfz₀]; exact hw_F'.symm
    · subst hy; rw [hz₀_eq x hxy.symm, hfz₀]; exact hw_F'
    · refine deleteEdges_adj.mpr ⟨f.toHom.map_adj hxy, fun heq ↦ ?_⟩
      rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left _ _ : u ∈ s(f x, f y)) with h1 | h1
      · exact hx (f.injective (h1.symm.trans hfw₀.symm))
      · exact hy (f.injective (h1.symm.trans hfw₀.symm))
  exact hnoF' ⟨⟨⟨f', hf'_adj⟩, hf'_inj⟩⟩

private lemma copy_caterpillar_from_parts {s s' : ℕ} {V : Type*} {F' : SimpleGraph V}
    {a₀ b₀ c₀ : V} (hab : F'.Adj a₀ b₀) (hbc : F'.Adj b₀ c₀) (hac : a₀ ≠ c₀)
    {Xa Xb Xc : Finset V}
    (hXa_card : Xa.card = s) (hXb_card : Xb.card = s') (hXc_card : Xc.card = s)
    (hXa_adj : ∀ z ∈ Xa, F'.Adj a₀ z) (hXb_adj : ∀ z ∈ Xb, F'.Adj b₀ z)
    (hXc_adj : ∀ z ∈ Xc, F'.Adj c₀ z)
    (hXa_disj : a₀ ∉ Xa ∧ b₀ ∉ Xa ∧ c₀ ∉ Xa)
    (hXb_disj : a₀ ∉ Xb ∧ b₀ ∉ Xb ∧ c₀ ∉ Xb)
    (hXc_disj : a₀ ∉ Xc ∧ b₀ ∉ Xc ∧ c₀ ∉ Xc)
    (hdisj_ab : Disjoint Xa Xb) (hdisj_ac : Disjoint Xa Xc) (hdisj_bc : Disjoint Xb Xc) :
    caterpillarGraph (![s, s', s] : Fin 3 → ℕ) ⊑ F' := by
  let p : Fin 3 → ℕ := ![s, s', s]
  let eqA : Fin (p 0) ≃ Xa := (Finset.equivFinOfCardEq hXa_card).symm
  let eqB : Fin (p 1) ≃ Xb := (Finset.equivFinOfCardEq hXb_card).symm
  let eqC : Fin (p 2) ≃ Xc := (Finset.equivFinOfCardEq hXc_card).symm
  let spine : Fin 3 → V := ![a₀, b₀, c₀]
  have hspine_inj : Function.Injective spine := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [spine] at hij
    exacts [rfl, (hab.ne hij).elim, (hac hij).elim, (hab.ne hij.symm).elim, rfl,
      (hbc.ne hij).elim, (hac hij.symm).elim, (hbc.ne hij.symm).elim, rfl]
  let f : Fin 3 ⊕ (Σ i : Fin 3, Fin (p i)) → V
    | .inl i => spine i
    | .inr ⟨0, k⟩ => (eqA k).1
    | .inr ⟨1, k⟩ => (eqB k).1
    | .inr ⟨2, k⟩ => (eqC k).1
  have hsp_ne : ∀ (i j : Fin 3) (k : Fin (p j)), f (.inl i) ≠ f (.inr ⟨j, k⟩) := by
    intro i j k heq
    fin_cases j <;> fin_cases i <;> dsimp [f, spine] at heq
    · exact hXa_disj.1 (heq ▸ (eqA k).2)
    · exact hXa_disj.2.1 (heq ▸ (eqA k).2)
    · exact hXa_disj.2.2 (heq ▸ (eqA k).2)
    · exact hXb_disj.1 (heq ▸ (eqB k).2)
    · exact hXb_disj.2.1 (heq ▸ (eqB k).2)
    · exact hXb_disj.2.2 (heq ▸ (eqB k).2)
    · exact hXc_disj.1 (heq ▸ (eqC k).2)
    · exact hXc_disj.2.1 (heq ▸ (eqC k).2)
    · exact hXc_disj.2.2 (heq ▸ (eqC k).2)
  have hf_inj : Function.Injective f := by
    rintro (i | ⟨i, k₁⟩) (j | ⟨j, k₂⟩) heq
    · exact congrArg Sum.inl (hspine_inj heq)
    · exact (hsp_ne i j k₂ heq).elim
    · exact (hsp_ne j i k₁ heq.symm).elim
    · have hij : i = j := by
        fin_cases i <;> fin_cases j <;> dsimp [f] at heq
        · rfl
        · exact (Finset.disjoint_left.mp hdisj_ab (eqA k₁).2 (heq ▸ (eqB k₂).2)).elim
        · exact (Finset.disjoint_left.mp hdisj_ac (eqA k₁).2 (heq ▸ (eqC k₂).2)).elim
        · exact (Finset.disjoint_left.mp hdisj_ab (eqA k₂).2 (heq.symm ▸ (eqB k₁).2)).elim
        · rfl
        · exact (Finset.disjoint_left.mp hdisj_bc (eqB k₁).2 (heq ▸ (eqC k₂).2)).elim
        · exact (Finset.disjoint_left.mp hdisj_ac (eqA k₂).2 (heq.symm ▸ (eqC k₁).2)).elim
        · exact (Finset.disjoint_left.mp hdisj_bc (eqB k₂).2 (heq.symm ▸ (eqC k₁).2)).elim
        · rfl
      subst hij
      fin_cases i
      · rw [eqA.injective (Subtype.ext heq)]
      · rw [eqB.injective (Subtype.ext heq)]
      · rw [eqC.injective (Subtype.ext heq)]
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro x y hxy; rw [caterpillarGraph_three_adj_iff] at hxy
  rcases hxy with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      ⟨i, k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hab
  · exact hab.symm
  · exact hbc
  · exact hbc.symm
  · fin_cases i
    · exact hXa_adj _ (eqA k).2
    · exact hXb_adj _ (eqB k).2
    · exact hXc_adj _ (eqC k).2
  · fin_cases i
    · exact (hXa_adj _ (eqA k).2).symm
    · exact (hXb_adj _ (eqB k).2).symm
    · exact (hXc_adj _ (eqC k).2).symm

private lemma caterpillar_nu_bound {s s' : ℕ} (hs : 1 ≤ s) (hs' : s' < s)
    {V : Type*} [Fintype V] {F' : SimpleGraph V} [DecidableRel F'.Adj]
    (hnoF' : ¬ (caterpillarGraph (![s, s', s] : Fin 3 → ℕ) ⊑ F')) (u : V) :
    ((F'.neighborFinset u).filter fun w ↦ s + 1 ≤ F'.degree w).card ≤ 2 * (s + 1) ^ 2 := by
  classical
  let k := 2 * (s + 1) ^ 2
  let Nu := (F'.neighborFinset u).filter fun w ↦ s + 1 ≤ F'.degree w
  by_contra! hk_lt
  have hNu_sub : Nu ⊆ F'.neighborFinset u := Finset.filter_subset _ _
  have hdeg_u : k + 1 ≤ F'.degree u := by
    rw [← F'.card_neighborFinset_eq_degree]; exact hk_lt.trans_le (Finset.card_le_card hNu_sub)
  have hL_ex : ∀ w ∈ Nu, ∃ L₀ : Finset V, L₀ ⊆ (F'.neighborFinset w).erase u ∧ L₀.card = s := by
    intro w hw
    have hw_deg : s + 1 ≤ F'.degree w := (Finset.mem_filter.mp hw).2
    rw [← F'.card_neighborFinset_eq_degree] at hw_deg
    have := Finset.pred_card_le_card_erase (s := F'.neighborFinset w) (a := u)
    exact Finset.exists_subset_card_eq (by omega)
  let L : V → Finset V := fun w ↦ if hw : w ∈ Nu then (hL_ex w hw).choose else ∅
  have hL_spec : ∀ w ∈ Nu, L w ⊆ (F'.neighborFinset w).erase u ∧ (L w).card = s := fun w hw ↦ by
    dsimp only [L]; split_ifs; exact (hL_ex w hw).choose_spec
  let S : V → Finset V := fun w ↦ insert w (L w)
  have hw_nL : ∀ w ∈ Nu, w ∉ L w := fun w hw h ↦ F'.loopless.irrefl w
    ((F'.mem_neighborFinset w w).mp (Finset.mem_of_mem_erase ((hL_spec w hw).1 h)))
  have hS_card : ∀ w ∈ Nu, (S w).card = s + 1 := fun w hw ↦ by
    rw [Finset.card_insert_of_notMem (hw_nL w hw), (hL_spec w hw).2]
  have hu_nS : ∀ w ∈ Nu, u ∉ S w := fun w hw hmem ↦ by
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · exact F'.loopless.irrefl u ((F'.mem_neighborFinset u u).mp (hNu_sub hw))
    · exact (Finset.mem_erase.mp ((hL_spec w hw).1 hmem)).1 rfl
  have hS_inter : ∀ w₁ ∈ Nu, ∀ w₂ ∈ Nu, w₁ ≠ w₂ → (S w₁ ∩ S w₂).Nonempty := by
    intro w₁ hw₁ w₂ hw₂ hne; by_contra hdisj_empty
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hdisj_empty
    let avail := F'.neighborFinset u \ (S w₁ ∪ S w₂)
    have havail_card : s' ≤ avail.card := by
      have hsub1 := Finset.card_le_card_sdiff_add_card
        (s := F'.neighborFinset u) (t := S w₁ ∪ S w₂)
      have hsub2 : (S w₁ ∪ S w₂).card ≤ 2 * (s + 1) := by
        calc (S w₁ ∪ S w₂).card ≤ (S w₁).card + (S w₂).card := Finset.card_union_le _ _
          _ = 2 * (s + 1) := by rw [hS_card w₁ hw₁, hS_card w₂ hw₂]; ring
      rw [← F'.card_neighborFinset_eq_degree] at hdeg_u
      have hk_ge : 2 * (s + 1) + s ≤ k + 1 := by dsimp only [k]; nlinarith
      dsimp only [avail]; omega
    obtain ⟨Xb, hXb_sub, hXb_card⟩ := Finset.exists_subset_card_eq havail_card
    have hXb_nS1 : ∀ z ∈ Xb, z ∉ S w₁ := fun z hz hz1 ↦
      (Finset.mem_sdiff.mp (hXb_sub hz)).2 (Finset.mem_union_left _ hz1)
    have hXb_nS2 : ∀ z ∈ Xb, z ∉ S w₂ := fun z hz hz2 ↦
      (Finset.mem_sdiff.mp (hXb_sub hz)).2 (Finset.mem_union_right _ hz2)
    exact hnoF' (copy_caterpillar_from_parts
      ((F'.mem_neighborFinset u w₁).mp (hNu_sub hw₁)).symm
      ((F'.mem_neighborFinset u w₂).mp (hNu_sub hw₂)) hne
      (hL_spec w₁ hw₁).2 hXb_card (hL_spec w₂ hw₂).2
      (fun z hz ↦ (F'.mem_neighborFinset w₁ z).mp
        (Finset.mem_of_mem_erase ((hL_spec w₁ hw₁).1 hz)))
      (fun z hz ↦ (F'.mem_neighborFinset u z).mp (Finset.mem_sdiff.mp (hXb_sub hz)).1)
      (fun z hz ↦ (F'.mem_neighborFinset w₂ z).mp
        (Finset.mem_of_mem_erase ((hL_spec w₂ hw₂).1 hz)))
      ⟨hw_nL w₁ hw₁, fun h ↦ hu_nS w₁ hw₁ (Finset.mem_insert_of_mem h),
        fun h ↦ Finset.disjoint_right.mp hdisj_empty
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem h)⟩
      ⟨fun h ↦ hXb_nS1 w₁ h (Finset.mem_insert_self _ _),
        fun h ↦ F'.loopless.irrefl u
          ((F'.mem_neighborFinset u u).mp (Finset.mem_sdiff.mp (hXb_sub h)).1),
        fun h ↦ hXb_nS2 w₂ h (Finset.mem_insert_self _ _)⟩
      ⟨fun h ↦ Finset.disjoint_left.mp hdisj_empty
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem h),
        fun h ↦ hu_nS w₂ hw₂ (Finset.mem_insert_of_mem h), hw_nL w₂ hw₂⟩
      (Finset.disjoint_right.mpr fun z hz hz1 ↦ hXb_nS1 z hz (Finset.mem_insert_of_mem hz1))
      (Finset.disjoint_left.mpr fun x h1 h2 ↦ Finset.disjoint_left.mp hdisj_empty
        (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2))
      (Finset.disjoint_left.mpr fun z hz hz2 ↦ hXb_nS2 z hz (Finset.mem_insert_of_mem hz2)))
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hk_lt)
  have hcov_Sw₀ : Nu.erase w₀ ⊆ (S w₀).biUnion fun x ↦ (Nu.erase w₀).filter fun w ↦ x ∈ S w := by
    intro w hw
    obtain ⟨x, hx⟩ := hS_inter w₀ hw₀ w (Finset.mem_of_mem_erase hw)
      (Finset.mem_erase.mp hw).1.symm
    rw [Finset.mem_inter] at hx
    exact Finset.mem_biUnion.mpr ⟨x, hx.1, Finset.mem_filter.mpr ⟨hw, hx.2⟩⟩
  have hsum_ge : k ≤ ∑ x ∈ S w₀, ((Nu.erase w₀).filter fun w ↦ x ∈ S w).card := by
    have h1 : k ≤ (Nu.erase w₀).card := by
      rw [Finset.card_erase_of_mem hw₀]; exact Nat.le_pred_of_lt hk_lt
    exact h1.trans ((Finset.card_le_card hcov_Sw₀).trans Finset.card_biUnion_le)
  have hex_x : ∃ x ∈ S w₀, 2 * (s + 1) ≤ ((Nu.erase w₀).filter fun w ↦ x ∈ S w).card := by
    by_contra! hlt
    have hsum_le : ∑ x ∈ S w₀, ((Nu.erase w₀).filter fun w ↦ x ∈ S w).card ≤
        (s + 1) * (2 * (s + 1) - 1) := by
      calc ∑ x ∈ S w₀, ((Nu.erase w₀).filter fun w ↦ x ∈ S w).card
          ≤ ∑ _x ∈ S w₀, (2 * (s + 1) - 1) :=
            Finset.sum_le_sum fun x hx ↦ Nat.le_pred_of_lt (hlt x hx)
        _ = (s + 1) * (2 * (s + 1) - 1) := by simp [hS_card w₀ hw₀]
    have hlt_k : (s + 1) * (2 * (s + 1) - 1) < k := by
      have h1 : 2 * (s + 1) - 1 < 2 * (s + 1) := Nat.sub_lt (by positivity) Nat.one_pos
      calc (s + 1) * (2 * (s + 1) - 1) < (s + 1) * (2 * (s + 1)) :=
            Nat.mul_lt_mul_of_pos_left h1 (Nat.succ_pos s)
        _ = k := by dsimp only [k]; ring
    omega
  obtain ⟨x, hx_Sw₀, hx_cnt⟩ := hex_x
  have hxu : x ≠ u := fun h ↦ hu_nS w₀ hw₀ (h ▸ hx_Sw₀)
  let X := (Nu.filter fun w ↦ x ∈ S w).erase x
  have hX_card : 2 * s + 1 ≤ X.card := by
    have hsub : ((Nu.erase w₀).filter fun w ↦ x ∈ S w).erase x ⊆ X := fun w hw ↦ by
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
      obtain ⟨hw_e, hxw⟩ := Finset.mem_filter.mp hmem
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hw_e, hxw⟩⟩
    have := Finset.pred_card_le_card_erase (s := (Nu.erase w₀).filter fun w ↦ x ∈ S w) (a := x)
    exact (by omega : 2 * s + 1 ≤ ((Nu.erase w₀).filter fun w ↦ x ∈ S w).card - 1).trans
      (this.trans (Finset.card_le_card hsub))
  have hX_prop : ∀ w ∈ X, w ∈ Nu ∧ w ≠ x ∧ F'.Adj w x := fun w hw ↦ by
    obtain ⟨hwx, hmem⟩ := Finset.mem_erase.mp hw
    obtain ⟨hwNu, hxSw⟩ := Finset.mem_filter.mp hmem
    have hxLw : x ∈ L w := (Finset.mem_insert.mp hxSw).resolve_left hwx.symm
    exact ⟨hwNu, hwx, (F'.mem_neighborFinset w x).mp
      (Finset.mem_of_mem_erase ((hL_spec w hwNu).1 hxLw))⟩
  obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  obtain ⟨hc₁_Nu, _, hc₁_adj⟩ := hX_prop c₁ hc₁
  have hX1_avail : s' ≤ (((F'.neighborFinset c₁).erase u).erase x).card := by
    have hc₁_deg : s + 1 ≤ F'.degree c₁ := (Finset.mem_filter.mp hc₁_Nu).2
    rw [← F'.card_neighborFinset_eq_degree] at hc₁_deg
    have h1 := Finset.pred_card_le_card_erase (s := F'.neighborFinset c₁) (a := u)
    have h2 := Finset.pred_card_le_card_erase (s := (F'.neighborFinset c₁).erase u) (a := x)
    omega
  obtain ⟨X₁, hX₁_sub, hX₁_card⟩ := Finset.exists_subset_card_eq hX1_avail
  have hX2_avail : s ≤ ((X.erase c₁) \ X₁).card := by
    have h1 := Finset.pred_card_le_card_erase (s := X) (a := c₁)
    have h2 := Finset.card_le_card_sdiff_add_card (s := X.erase c₁) (t := X₁); omega
  obtain ⟨X₂, hX₂_sub, hX₂_card⟩ := Finset.exists_subset_card_eq hX2_avail
  have hX3_avail : s ≤ (F'.neighborFinset u \ (insert x (insert c₁ (X₁ ∪ X₂)))).card := by
    rw [← F'.card_neighborFinset_eq_degree] at hdeg_u
    have hsub1 := Finset.card_le_card_sdiff_add_card
      (s := F'.neighborFinset u) (t := insert x (insert c₁ (X₁ ∪ X₂)))
    have hsub2 : (insert x (insert c₁ (X₁ ∪ X₂))).card ≤ 2 + s' + s := by
      calc (insert x (insert c₁ (X₁ ∪ X₂))).card
          ≤ (insert c₁ (X₁ ∪ X₂)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ((X₁ ∪ X₂).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ (X₁.card + X₂.card + 1) + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) 1) 1
        _ = 2 + s' + s := by rw [hX₁_card, hX₂_card]; ring
    have hk_ge : 2 + s' + s + s ≤ k + 1 := by dsimp only [k]; nlinarith
    omega
  obtain ⟨X₃, hX₃_sub, hX₃_card⟩ := Finset.exists_subset_card_eq hX3_avail
  exact hnoF' (copy_caterpillar_from_parts
    hc₁_adj.symm ((F'.mem_neighborFinset u c₁).mp (hNu_sub hc₁_Nu)).symm hxu
    hX₂_card hX₁_card hX₃_card
    (fun z hz ↦ (hX_prop z (Finset.mem_of_mem_erase
      (Finset.mem_sdiff.mp (hX₂_sub hz)).1)).2.2.symm)
    (fun z hz ↦ (F'.mem_neighborFinset c₁ z).mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hX₁_sub hz))))
    (fun z hz ↦ (F'.mem_neighborFinset u z).mp (Finset.mem_sdiff.mp (hX₃_sub hz)).1)
    ⟨fun h ↦ (hX_prop _ (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hX₂_sub h)).1)).2.1 rfl,
      fun h ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hX₂_sub h)).1).1 rfl,
      fun h ↦ F'.loopless.irrefl u ((F'.mem_neighborFinset u u).mp
        (hNu_sub (hX_prop u (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hX₂_sub h)).1)).1))⟩
    ⟨fun h ↦ (Finset.mem_erase.mp (hX₁_sub h)).1 rfl,
      fun h ↦ F'.loopless.irrefl c₁ ((F'.mem_neighborFinset c₁ c₁).mp
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hX₁_sub h)))),
      fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hX₁_sub h))).1 rfl⟩
    ⟨fun h ↦ (Finset.mem_sdiff.mp (hX₃_sub h)).2 (Finset.mem_insert_self _ _),
      fun h ↦ (Finset.mem_sdiff.mp (hX₃_sub h)).2
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
      fun h ↦ F'.loopless.irrefl u
        ((F'.mem_neighborFinset u u).mp (Finset.mem_sdiff.mp (hX₃_sub h)).1)⟩
    (Finset.disjoint_left.mpr fun z hz2 hz1 ↦ (Finset.mem_sdiff.mp (hX₂_sub hz2)).2 hz1)
    (Finset.disjoint_right.mpr fun z hz3 hz2 ↦ (Finset.mem_sdiff.mp (hX₃_sub hz3)).2
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz2))))
    (Finset.disjoint_right.mpr fun z hz3 hz1 ↦ (Finset.mem_sdiff.mp (hX₃_sub hz3)).2
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz1)))))

private lemma caterpillar_isKWoven {s s' : ℕ} (hs : 1 ≤ s) (hs' : s' < s) :
    IsKWoven (caterpillarGraph (![s, s', s] : Fin 3 → ℕ)) (2 * (s + 1) ^ 2) := by
  classical
  rw [isKWoven_def]
  intro V _ F u v huv hall
  have := Fintype.ofFinite V
  let p : Fin 3 → ℕ := ![s, s', s]
  let T₀ := caterpillarGraph p
  let F' := F.deleteEdges {s(u, v)}
  let k := 2 * (s + 1) ^ 2
  have hnoF' : ¬ (T₀ ⊑ F') := by
    rintro ⟨g⟩
    obtain ⟨x, y, hxy, heq⟩ := hall ((Copy.ofLE F' F (F.deleteEdges_le _)).comp g)
    exact (deleteEdges_adj.mp (g.toHom.map_adj hxy)).2 heq
  have hk_bound : 1 + 2 * s + s' ≤ k := by dsimp only [k]; nlinarith
  have hleaf_case : ∀ (u' v' : V), F.Adj u' v' → s(u', v') = s(u, v) →
      (∃ (f : T₀.Copy F) (w₀ : Fin 3 ⊕ (Σ i : Fin 3, Fin (p i))), T₀.IsLeaf w₀ ∧ f w₀ = u') →
      ∃ Y : Set (Sym2 V), Y ⊆ F.edgeSet \ {s(u, v)} ∧ (∀ e ∈ Y, u' ∈ e ∨ v' ∈ e) ∧
        {e ∈ Y | u' ∈ e}.ncard ≤ k ∧ {e ∈ Y | v' ∈ e}.ncard ≤ k ∧
        ∀ f : T₀.Copy F, ∃ x y, T₀.Adj x y ∧ s(f x, f y) ∈ Y := by
    intro u' v' huv' hpair ⟨f₀, w₀, hw₀, hfu'⟩
    have hdeg_le : ∀ z w : V, F.Adj z w → s(z, w) = s(u, v) →
        (∃ (f : T₀.Copy F) (z₀ : Fin 3 ⊕ (Σ i : Fin 3, Fin (p i))), T₀.IsLeaf z₀ ∧ f z₀ = z) →
        F'.degree w ≤ k := by
      rintro z w hzw hzw_eq ⟨f, z₀, hz₀, hfz⟩
      have hFz : F' = F.deleteEdges {s(z, w)} := by rw [hzw_eq]
      have hnc := (caterpillarGraph_three_degree_le_of_leaf_nb hzw (hFz ▸ hnoF')
        f (by simpa [hzw_eq] using hall f) hz₀ hfz).trans hk_bound
      rw [← hFz, ← F'.coe_neighborFinset, Set.ncard_coe_finset,
        F'.card_neighborFinset_eq_degree] at hnc
      exact hnc
    have hdeg_v' : F'.degree v' ≤ k := hdeg_le u' v' huv' hpair ⟨f₀, w₀, hw₀, hfu'⟩
    have hsub_inc : ∀ z : V, (F'.incidenceFinset z : Set (Sym2 V)) ⊆ F.edgeSet \ {s(u, v)} := by
      intro z e he
      rw [Finset.mem_coe, F'.mem_incidenceFinset] at he
      exact (edgeSet_deleteEdges {s(u, v)}).symm ▸ he.1
    have hnot_other : ∀ z w : V, F.Adj z w → s(z, w) = s(u, v) →
        ∀ e ∈ (F'.incidenceFinset w : Set (Sym2 V)), z ∉ e := by
      intro z w hzw hzw_eq e he hze
      rw [Finset.mem_coe, F'.mem_incidenceFinset] at he
      have hpair_e : e = s(z, w) := by
        induction e using Sym2.inductionOn with | hf a b =>
        rcases Sym2.mem_iff.mp hze with rfl | rfl <;>
          rcases Sym2.mem_iff.mp he.2 with h2 | h2
        · exact (hzw.ne h2.symm).elim
        · rw [h2]
        · rw [h2, Sym2.eq_swap]
        · exact (hzw.ne h2.symm).elim
      have hmem := he.1
      rw [hpair_e, hzw_eq, F'.mem_edgeSet, deleteEdges_adj] at hmem; exact hmem.2 rfl
    by_cases hcov_v' : ∀ f : T₀.Copy F, ∃ x y, T₀.Adj x y ∧
        s(f x, f y) ∈ (F'.incidenceFinset v' : Set (Sym2 V))
    · refine ⟨(F'.incidenceFinset v' : Set (Sym2 V)), hsub_inc v',
        fun e he ↦ Or.inr ((F'.mem_incidenceFinset.mp he).2), ?_, ?_, hcov_v'⟩
      · have hemp : {e ∈ (F'.incidenceFinset v' : Set (Sym2 V)) | u' ∈ e} = ∅ := by
          ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          exact fun he hue ↦ hnot_other u' v' huv' hpair e he hue
        rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
      · refine (Set.ncard_le_ncard (Set.sep_subset _ _) (Set.toFinite _)).trans ?_
        rw [Set.ncard_coe_finset, F'.card_incidenceFinset_eq_degree]; exact hdeg_v'
    · push Not at hcov_v'
      obtain ⟨f₁, hf₁⟩ := hcov_v'
      obtain ⟨x, y, hxy, heq⟩ := hall f₁
      have hv'_mem : v' ∈ s(f₁ x, f₁ y) := heq ▸ hpair ▸ Sym2.mem_mk_right _ _
      have hex_leaf : ∃ z₀, T₀.IsLeaf z₀ ∧ f₁ z₀ = v' := by
        wlog hfx : f₁ x = v' generalizing x y
        · have hfy : f₁ y = v' := by
            rcases Sym2.mem_iff.mp hv'_mem with h | h
            · exact (hfx h.symm).elim
            · exact h.symm
          exact this y x hxy.symm (Sym2.eq_swap.trans heq) (Sym2.eq_swap ▸ hv'_mem) hfy
        refine ⟨x, ⟨y, hxy, fun z hxz ↦ ?_⟩, hfx⟩
        have hfy : f₁ y = u' := by
          have hsym : s(v', f₁ y) = s(u', v') := calc
            s(v', f₁ y) = s(f₁ x, f₁ y) := by rw [hfx]
            _ = s(u, v) := heq
            _ = s(u', v') := hpair.symm
          rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (huv'.ne.symm h1).elim
          · exact h2
        by_contra hzy
        have hfz : f₁ z ≠ u' := fun hequ ↦ hzy (f₁.injective (hequ.trans hfy.symm))
        have hadj_F' : F'.Adj (f₁ x) (f₁ z) := by
          rw [deleteEdges_adj]; refine ⟨f₁.toHom.map_adj hxz, fun heq' ↦ ?_⟩
          have hum : u' ∈ s(f₁ x, f₁ z) := by rw [heq', ← hpair]; exact Sym2.mem_mk_left u' v'
          rcases Sym2.mem_iff.mp hum with h1 | h1
          · exact huv'.ne (h1.trans hfx)
          · exact hfz h1.symm
        exact hf₁ x z hxz (F'.mem_incidenceFinset.mpr ⟨F'.mem_edgeSet.mpr hadj_F',
          hfx ▸ Sym2.mem_mk_left _ _⟩)
      obtain ⟨z₀, hz₀, hfz₀⟩ := hex_leaf
      have hdeg_u' : F'.degree u' ≤ k :=
        hdeg_le v' u' huv'.symm (Sym2.eq_swap.trans hpair) ⟨f₁, z₀, hz₀, hfz₀⟩
      refine ⟨(F'.incidenceFinset u' : Set (Sym2 V)) ∪ (F'.incidenceFinset v' : Set (Sym2 V)),
        Set.union_subset (hsub_inc u') (hsub_inc v'), ?_, ?_, ?_, ?_⟩
      · rintro e (he | he)
        · exact Or.inl (F'.mem_incidenceFinset.mp he).2
        · exact Or.inr (F'.mem_incidenceFinset.mp he).2
      · refine (Set.ncard_le_ncard (by
          rintro e ⟨he | he, hue⟩; · exact he
          · exact (hnot_other u' v' huv' hpair e he hue).elim) (Set.toFinite _)).trans ?_
        rw [Set.ncard_coe_finset, F'.card_incidenceFinset_eq_degree]; exact hdeg_u'
      · refine (Set.ncard_le_ncard (by
          rintro e ⟨he | he, hve⟩
          · exact (hnot_other v' u' huv'.symm (Sym2.eq_swap.trans hpair) e he hve).elim
          · exact he) (Set.toFinite _)).trans ?_
        rw [Set.ncard_coe_finset, F'.card_incidenceFinset_eq_degree]; exact hdeg_v'
      · intro f; obtain ⟨x, y, hxy, heq⟩ := hall f
        have hother : ∃ z, (T₀.Adj x z ∧ z ≠ y) ∨ (T₀.Adj y z ∧ z ≠ x) := by
          by_contra! hno
          have hx_leaf : T₀.IsLeaf x := ⟨y, hxy, fun z hz ↦ (hno z).1 hz⟩
          have hy_leaf : T₀.IsLeaf y := ⟨x, hxy.symm, fun z hz ↦ (hno z).2 hz⟩
          have hcard3 : 3 ≤ Nat.card (Fin 3 ⊕ (Σ i : Fin 3, Fin (p i))) := by
            rw [Nat.card_eq_fintype_card, card_caterpillarGraph_vertex]; omega
          exact (isTree_caterpillarGraph p (by omega)).connected.not_adj_of_isLeaf_of_isLeaf
            hcard3 hx_leaf hy_leaf hxy
        have hstep_other : ∀ {a b z : Fin 3 ⊕ (Σ i : Fin 3, Fin (p i))},
            T₀.Adj a b → s(f a, f b) = s(u, v) → T₀.Adj a z → z ≠ b →
            ∃ a₀ b₀, T₀.Adj a₀ b₀ ∧
              s(f a₀, f b₀) ∈ (F'.incidenceFinset u' : Set (Sym2 V)) ∪
                (F'.incidenceFinset v' : Set (Sym2 V)) := by
          intro a b z hab hfab haz hzb
          have hfa_uv : f a = u' ∨ f a = v' :=
            Sym2.mem_iff.mp (hpair ▸ hfab ▸ Sym2.mem_mk_left _ _)
          have hfz_not : s(f a, f z) ≠ s(u, v) := fun hp' ↦ by
            rw [← hfab, Sym2.eq_iff] at hp'
            rcases hp' with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hzb (f.injective h2)
            · exact T₀.ne_of_adj hab (f.injective h1)
          have hadj_F' : F'.Adj (f a) (f z) := deleteEdges_adj.mpr ⟨f.toHom.map_adj haz, hfz_not⟩
          refine ⟨a, z, haz, ?_⟩
          rcases hfa_uv with h1 | h1
          · exact Or.inl (F'.mem_incidenceFinset.mpr
              ⟨F'.mem_edgeSet.mpr hadj_F', h1 ▸ Sym2.mem_mk_left _ _⟩)
          · exact Or.inr (F'.mem_incidenceFinset.mpr
              ⟨F'.mem_edgeSet.mpr hadj_F', h1 ▸ Sym2.mem_mk_left _ _⟩)
        rcases hother with ⟨z, ⟨hxz, hzy⟩ | ⟨hyz, hzx⟩⟩
        · exact hstep_other hxy heq hxz hzy
        · exact hstep_other hxy.symm (Sym2.eq_swap.trans heq) hyz hzx
  by_cases hleaf : ∃ (f : T₀.Copy F) (w₀ : Fin 3 ⊕ (Σ i : Fin 3, Fin (p i))),
      T₀.IsLeaf w₀ ∧ (f w₀ = u ∨ f w₀ = v)
  · obtain ⟨f₀, w₀, hw₀, hfu | hfv⟩ := hleaf
    · exact hleaf_case u v huv rfl ⟨f₀, w₀, hw₀, hfu⟩
    · obtain ⟨Y, h1, h2, h3, h4, h5⟩ := hleaf_case v u huv.symm Sym2.eq_swap ⟨f₀, w₀, hw₀, hfv⟩
      exact ⟨Y, h1, fun e he ↦ (h2 e he).symm, h4, h3, h5⟩
  · push Not at hleaf
    let Nu := (F'.neighborFinset u).filter fun w ↦ s + 1 ≤ F'.degree w
    let Nv := (F'.neighborFinset v).filter fun w ↦ s + 1 ≤ F'.degree w
    let Yu : Set (Sym2 V) := {e | ∃ w ∈ Nu, e = s(u, w)}
    let Yv : Set (Sym2 V) := {e | ∃ w ∈ Nv, e = s(v, w)}
    have hY_ncard : ∀ {a : V} {Na : Finset V}, Na.card ≤ k →
        ({e | ∃ w ∈ Na, e = s(a, w)} : Set (Sym2 V)).ncard ≤ k := fun {a Na} hle ↦ by
      have heq : ({e | ∃ w ∈ Na, e = s(a, w)} : Set (Sym2 V)) =
          (Na.image fun w ↦ s(a, w) : Set (Sym2 V)) := by ext e; simp [eq_comm]
      rw [heq, Set.ncard_coe_finset]; exact Finset.card_image_le.trans hle
    refine ⟨Yu ∪ Yv, ?_, ?_, ?_, ?_, ?_⟩
    · rintro e (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · have hadj := (F'.mem_neighborFinset u w).mp (Finset.filter_subset _ _ hw)
        rw [← F'.mem_edgeSet, edgeSet_deleteEdges] at hadj; exact hadj
      · have hadj := (F'.mem_neighborFinset v w).mp (Finset.filter_subset _ _ hw)
        rw [← F'.mem_edgeSet, edgeSet_deleteEdges] at hadj; exact hadj
    · rintro e (⟨w, _, rfl⟩ | ⟨w, _, rfl⟩) <;>
        [exact Or.inl (Sym2.mem_mk_left _ _); exact Or.inr (Sym2.mem_mk_left _ _)]
    · refine (Set.ncard_le_ncard (by
        rintro e ⟨⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, hue⟩
        · exact ⟨w, hw, rfl⟩
        · have hadjF' := (F'.mem_neighborFinset v w).mp (Finset.filter_subset _ _ hw)
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · exact (huv.ne rfl).elim
          · exact ((deleteEdges_adj.mp hadjF').2 Sym2.eq_swap).elim) (Set.toFinite _)).trans
        (hY_ncard (caterpillar_nu_bound hs hs' hnoF' u))
    · refine (Set.ncard_le_ncard (by
        rintro e ⟨⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, hve⟩
        · have hadjF' := (F'.mem_neighborFinset u w).mp (Finset.filter_subset _ _ hw)
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · exact (huv.ne rfl).elim
          · exact ((deleteEdges_adj.mp hadjF').2 rfl).elim
        · exact ⟨w, hw, rfl⟩) (Set.toFinite _)).trans
        (hY_ncard (caterpillar_nu_bound hs hs' hnoF' v))
    · intro f; obtain ⟨x, y, hxy, heq⟩ := hall f
      have hnx_leaf : ¬ T₀.IsLeaf x := fun h ↦ by
        rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left _ _ : f x ∈ s(u, v)) with h1 | h1
        · exact (hleaf f x h).1 h1
        · exact (hleaf f x h).2 h1
      have hny_leaf : ¬ T₀.IsLeaf y := fun h ↦ by
        rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_right _ _ : f y ∈ s(u, v)) with h1 | h1
        · exact (hleaf f y h).1 h1
        · exact (hleaf f y h).2 h1
      have hxy_spine : (x = .inl 0 ∧ y = .inl 1) ∨ (x = .inl 1 ∧ y = .inl 0) ∨
          (x = .inl 1 ∧ y = .inl 2) ∨ (x = .inl 2 ∧ y = .inl 1) := by
        rw [caterpillarGraph_three_adj_iff] at hxy
        rcases hxy with h | ⟨i, k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact h
        · exact (hny_leaf (isLeaf_caterpillarGraph_inr p i k)).elim
        · exact (hnx_leaf (isLeaf_caterpillarGraph_inr p i k)).elim
      have hend : ∃ c₀ : Fin 3 ⊕ (Σ i : Fin 3, Fin (p i)),
          c₀ ≠ x ∧ c₀ ≠ y ∧ (c₀ = .inl 0 ∨ c₀ = .inl 2) ∧ T₀.Adj (.inl 1) c₀ := by
        rcases hxy_spine with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨.inl 2, by simp, by simp, Or.inr rfl,
            caterpillarGraph_adj_inl_inl.mpr (pathGraph_adj.mpr (by omega))⟩
        · exact ⟨.inl 2, by simp, by simp, Or.inr rfl,
            caterpillarGraph_adj_inl_inl.mpr (pathGraph_adj.mpr (by omega))⟩
        · exact ⟨.inl 0, by simp, by simp, Or.inl rfl,
            caterpillarGraph_adj_inl_inl.mpr (pathGraph_adj.mpr (by omega))⟩
        · exact ⟨.inl 0, by simp, by simp, Or.inl rfl,
            caterpillarGraph_adj_inl_inl.mpr (pathGraph_adj.mpr (by omega))⟩
      obtain ⟨c₀, hc₀x, hc₀y, hc₀_ep, h1c₀⟩ := hend
      have hf1_uv : f (.inl 1) = u ∨ f (.inl 1) = v := by
        rcases hxy_spine with ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩ <;>
          first | exact Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_right _ _)
                | exact Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left _ _)
      have hfc₀_not : f c₀ ≠ u ∧ f c₀ ≠ v := by
        rcases Sym2.eq_iff.mp heq with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
        · exact ⟨fun h ↦ hc₀x (f.injective (h.trans hxu.symm)),
            fun h ↦ hc₀y (f.injective (h.trans hyv.symm))⟩
        · exact ⟨fun h ↦ hc₀y (f.injective (h.trans hyu.symm)),
            fun h ↦ hc₀x (f.injective (h.trans hxv.symm))⟩
      have hadj_F' : F'.Adj (f (.inl 1)) (f c₀) := by
        rw [deleteEdges_adj]; refine ⟨f.toHom.map_adj h1c₀, fun hpair ↦ ?_⟩
        rcases hf1_uv with h1u | h1v
        · rcases Sym2.mem_iff.mp (hpair ▸ Sym2.mem_mk_right _ _ : v ∈ s(f (.inl 1), f c₀)) with
            h | h
          · exact huv.ne.symm (h.trans h1u)
          · exact hfc₀_not.2 h.symm
        · rcases Sym2.mem_iff.mp (hpair ▸ Sym2.mem_mk_left _ _ : u ∈ s(f (.inl 1), f c₀)) with
            h | h
          · exact huv.ne (h.trans h1v)
          · exact hfc₀_not.1 h.symm
      have hdeg_c₀ : s + 1 ≤ F'.degree (f c₀) := by
        let gNb : T₀.neighborFinset c₀ → F'.neighborFinset (f c₀) := fun z ↦
          ⟨f z.1, (F'.mem_neighborFinset _ _).mpr (deleteEdges_adj.mpr
            ⟨f.toHom.map_adj ((T₀.mem_neighborFinset c₀ z.1).mp z.2), fun hpair ↦ by
              rcases Sym2.mem_iff.mp (hpair ▸ Sym2.mem_mk_left _ _ : f c₀ ∈ s(u, v)) with h | h
              · exact hfc₀_not.1 h
              · exact hfc₀_not.2 h⟩)⟩
        have hle := Fintype.card_le_of_injective gNb
          (fun z₁ z₂ h ↦ Subtype.ext (f.injective (congrArg Subtype.val h)))
        rw [Fintype.card_coe, Fintype.card_coe, T₀.card_neighborFinset_eq_degree,
          F'.card_neighborFinset_eq_degree] at hle
        have hT₀deg : T₀.degree c₀ = s + 1 := by
          rcases hc₀_ep with rfl | rfl
          · change (caterpillarGraph p).degree (.inl 0) = s + 1
            rw [degree_caterpillarGraph_inl_of_endpoint p (by omega) (Or.inl rfl)]; rfl
          · change (caterpillarGraph p).degree (.inl 2) = s + 1
            rw [degree_caterpillarGraph_inl_of_endpoint p (by omega) (Or.inr rfl)]; rfl
        omega
      refine ⟨.inl 1, c₀, h1c₀, ?_⟩
      rcases hf1_uv with h1u | h1v
      · exact Or.inl ⟨f c₀, Finset.mem_filter.mpr ⟨(F'.mem_neighborFinset _ _).mpr
          (h1u ▸ hadj_F'), hdeg_c₀⟩, by rw [h1u]⟩
      · exact Or.inr ⟨f c₀, Finset.mem_filter.mpr ⟨(F'.mem_neighborFinset _ _).mpr
          (h1v ▸ hadj_F'), hdeg_c₀⟩, by rw [h1v]⟩

/-- Every `s`-suitable caterpillar is `2(s + 1)^2`-woven (`paper.tex:623-675`). -/
theorem suitableCaterpillar_isKWoven {W : Type*} [Finite W] {T : SimpleGraph W} {s : ℕ}
    (hT : IsSuitableCaterpillarFor T s) :
    IsKWoven T (2 * (s + 1) ^ 2) := by
  obtain ⟨hs, s', hs', ⟨e⟩⟩ := isSuitableCaterpillarFor_iff_exists_iso_caterpillarGraph.mp hT
  exact isKWoven_of_iso e.symm (caterpillar_isKWoven hs hs')

end CaterpillarWoven

/-! ### 2. Main Equivalence Theorems (`thm:StarCaterpillar` and `thm:equivalentpairs`) -/

section MainTheorems

/-- **Theorem 1.6(b)** (`\label{thm:StarCaterpillar}`, `paper.tex:219-220`): If `a ≥ 1`, `b ≥ 2`,
and `T` is either a star with at least two edges or a suitable caterpillar, then for every
sufficiently large `t`, `(T, K_t)` and `(T, K_t · a K_b)` are Ramsey equivalent. -/
theorem thm_starCaterpillar {W : Type*} [Finite W] {T : SimpleGraph W} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hT : (∃ s : ℕ, 2 ≤ s ∧ Nonempty (T ≃g starGraph (0 : Fin (s + 1)))) ∨
      IsSuitableCaterpillar T) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      AreRamseyEquiv T (⊤ : SimpleGraph (Fin t)) T (cliqueAttachedCliques t a b) := by
  rcases hT with ⟨s, hs, ⟨e⟩⟩ | hTcat
  · have hkw : IsKWoven T 1 := isKWoven_of_iso e.symm (starGraph_isKWoven hs)
    refine ⟨4 * 1 + 2 * (edgeRamseyNumber₂ T (⊤ : SimpleGraph (Fin (b - 1))) +
      (a - 1) * (b - 1)) + (a - 1), fun t ht ↦ prop_woven hkw ha hb ht⟩
  · rw [isSuitableCaterpillar_def] at hTcat
    obtain ⟨s, hTs⟩ := hTcat
    have hkw : IsKWoven T (2 * (s + 1) ^ 2) := suitableCaterpillar_isKWoven hTs
    refine ⟨4 * (2 * (s + 1) ^ 2) + 2 * (edgeRamseyNumber₂ T (⊤ : SimpleGraph (Fin (b - 1))) +
      (a - 1) * (b - 1)) + (a - 1), fun t ht ↦ prop_woven hkw ha hb ht⟩

/-- **Theorem 1.6** (`\label{thm:equivalentpairs}`, `paper.tex:216-222`):
(a) For all `s ≥ 2` and `t ≥ 3`, `(K_{1, s}, K_t) ~ (K_{1, s}, K_t · K_2)`.
(b) For all `a ≥ 1`, `b ≥ 2`, and every star with at least two edges or suitable caterpillar `T`,
`(T, K_t) ~ (T, K_t · a K_b)` for all sufficiently large `t`. -/
theorem thm_equivalentPairs :
    (∀ {s t : ℕ}, 2 ≤ s → 3 ≤ t →
      AreRamseyEquiv (starGraph (0 : Fin (s + 1))) (⊤ : SimpleGraph (Fin t))
        (starGraph (0 : Fin (s + 1))) (cliqueAttachedCliques t 1 2)) ∧
    (∀ {W : Type*} [Finite W] {T : SimpleGraph W} {a b : ℕ},
      1 ≤ a → 2 ≤ b →
      ((∃ s : ℕ, 2 ≤ s ∧ Nonempty (T ≃g starGraph (0 : Fin (s + 1)))) ∨
        IsSuitableCaterpillar T) →
      ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
        AreRamseyEquiv T (⊤ : SimpleGraph (Fin t)) T (cliqueAttachedCliques t a b)) :=
  ⟨fun hs ht ↦ thm_starClique hs ht, fun ha hb hT ↦ thm_starCaterpillar ha hb hT⟩

end MainTheorems

end Papers.arxiv_2206_03898
