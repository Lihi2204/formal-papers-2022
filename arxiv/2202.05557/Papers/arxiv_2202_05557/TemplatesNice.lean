/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Scott, Paul Seymour, "Polynomial
   bounds for chromatic number. V. Excluding a tree of radius two and a complete multipartite
   graph", arXiv:2202.05557v1, https://arxiv.org/abs/2202.05557, DOI:
   https://doi.org/10.1016/j.jctb.2023.10.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05557.Defs
public import Papers.arxiv_2202_05557.RamseyBound
public import Papers.arxiv_2202_05557.TemplatesBasic

/-!
# 6-Nice, 7-Nice, and 8-Nice Template Sequence Reductions

This module establishes the upper three structural and chromatic-number reductions for template
sequences in induced-$H_s$-free graphs with bounded complete equipartite subgraph number
$\tau_{d+1}(G) < t$ (`arXiv:2202.05557v1`):

- `sixNice`: every 5-nice $(w, t)$-template sequence is 6-nice.
- `sevenNice`: every 6-nice $(w, t)$-template sequence is 7-nice.
- `eightNice` and `eightNice_chromaticNumber`: if every 8-nice
  $(w, t)$-template sequence is $k$-colorable (resp. has chromatic number at most $k$), then every
  7-nice $(w, t)$-template sequence is $(120 d w s (d t)^{5 s} k)$-colorable (resp. has chromatic
  number at most $120 d w s (d t)^{5 s} k$).

All proofs rely exclusively on standard Lean axioms.

## Main declarations

- `sixNice`
- `sevenNice`
- `eightNice`
- `eightNice_chromaticNumber`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.05557v1`, Section 4):
- : `sixNice`.
- : `sevenNice`.
- : `eightNice`, `eightNice_chromaticNumber`.

## Formalization notes

In the proof of , the digraph edge condition is formalized as "at least $(dt)^s$
neighbors" in accordance with the definition of 7-niceness and the subsequent observation in the
proof.
-/

public section

namespace Papers.arxiv_2202_05557

open scoped SimpleGraph

/-! ### 1. Private Helpers for Induced $H_s$ Embeddings and Independent Index Extraction -/

section Helpers

private lemma ncard_mem_and_eq_card_filter {α : Type*} (A : Finset α) (p : α → Prop)
    [DecidablePred p] :
    ({u : α | u ∈ A ∧ p u} : Set α).ncard = (A.filter p).card := by
  have h : ({u : α | u ∈ A ∧ p u} : Set α) = ((A.filter p : Finset α) : Set α) := by
    ext u
    simp
  rw [h, Set.ncard_coe_finset]

private lemma ncard_coe_and_eq_card_filter {α : Type*} (A : Finset α) (p : α → Prop)
    [DecidablePred p] :
    {u ∈ (A : Set α) | p u}.ncard = (A.filter p).card := by
  have h : {u ∈ (A : Set α) | p u} = ((A.filter p : Finset α) : Set α) := by
    ext u
    simp
  rw [h, Set.ncard_coe_finset]

/-- Convert a finset-valued leaf witness `(r, a, Y)` into an induced embedding of
`SimpleGraph.radiusTwoTree s s`. -/
private lemma radiusTwoTree_isIndContained_of_finset_witness {V : Type*} {G : SimpleGraph V}
    {s : ℕ} (hs : 2 ≤ s) (r : V) (a : Fin s → V) (Y : Fin s → Finset V)
    (ha_adj : ∀ k, G.Adj r (a k))
    (ha_indep : ∀ k₁ k₂, k₁ ≠ k₂ → ¬ G.Adj (a k₁) (a k₂))
    (hY_card : ∀ k, (Y k).card = s)
    (hY_not_adj_r : ∀ k, ∀ y ∈ Y k, ¬ G.Adj r y)
    (haY_adj : ∀ k, ∀ y ∈ Y k, G.Adj (a k) y)
    (haY_not_adj : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ y ∈ Y k₂, ¬ G.Adj (a k₁) y)
    (hY_same_indep : ∀ k, ∀ y₁ ∈ Y k, ∀ y₂ ∈ Y k, ¬ G.Adj y₁ y₂)
    (hY_cross_indep : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ y₁ ∈ Y k₁, ∀ y₂ ∈ Y k₂, ¬ G.Adj y₁ y₂) :
    SimpleGraph.radiusTwoTree s s ⊴ G := by
  let e : (k : Fin s) → {x // x ∈ Y k} ≃ Fin s :=
    fun k ↦ Fintype.equivFinOfCardEq (by simpa using hY_card k)
  let b : Fin s → Fin s → V := fun k l ↦ ((e k).symm l).1
  have hb_mem : ∀ k l, b k l ∈ Y k := fun k l ↦ ((e k).symm l).2
  refine radiusTwoTree_isIndContained_of_witness hs r a b ha_adj ha_indep
    (fun k l ↦ hY_not_adj_r k (b k l) (hb_mem k l)) ?_
    (fun k ↦ Subtype.val_injective.comp (e k).symm.injective) ?_
  · intro k₁ k₂ l
    refine ⟨fun hadj ↦ by_contra fun hne ↦ haY_not_adj k₁ k₂ hne (b k₂ l) (hb_mem k₂ l) hadj, ?_⟩
    rintro rfl
    exact haY_adj k₁ (b k₁ l) (hb_mem k₁ l)
  · intro k₁ k₂ l₁ l₂
    by_cases hne : k₁ = k₂
    · subst hne
      exact hY_same_indep k₁ (b k₁ l₁) (hb_mem k₁ l₁) (b k₁ l₂) (hb_mem k₁ l₂)
    · exact hY_cross_indep k₁ k₂ hne (b k₁ l₁) (hb_mem k₁ l₁) (b k₂ l₂) (hb_mem k₂ l₂)

/-- Given an injective map `a` from a finset `I` of size at least `(d * t) ^ s` into a finite
graph `G` with `completeEquipartiteNum G (d + 1) < t`, extract `s` distinct indices whose images
under `a` are pairwise nonadjacent in `G`. -/
private lemma exists_fin_indep_indices {V : Type*} [Finite V]
    {G : SimpleGraph V} {d t s : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ t)
    (htau : completeEquipartiteNum G (d + 1) < t)
    {I : Finset ℤ} (hI : (d * t) ^ s ≤ I.card)
    (a : ℤ → V) (hinj : Set.InjOn a (I : Set ℤ)) :
    ∃ idx : Fin s → ℤ, (∀ k, idx k ∈ I) ∧ Function.Injective idx ∧
      ∀ k₁ k₂, k₁ ≠ k₂ → ¬ G.Adj (a (idx k₁)) (a (idx k₂)) := by
  classical
  have hcf : G.CliqueFree ((d + 1) * t) :=
    cliqueFree_of_completeEquipartiteNum_lt (by omega) htau
  have hcard : (d * t) ^ s ≤ (I.image a).card := by
    rw [Finset.card_image_of_injOn hinj]
    exact hI
  obtain ⟨T, hTsub, hTindep⟩ :=
    exists_indepSet_subset_of_cliqueFree_mul_pow G (I.image a) hd ht hcf hcard
  let J : Finset ℤ := I.filter (fun i ↦ a i ∈ T)
  have hJimg : J.image a = T := by
    ext x
    simp only [Finset.mem_image, J, Finset.mem_filter]
    refine ⟨fun ⟨_, ⟨_, hx⟩, h⟩ ↦ h ▸ hx, fun hx ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hTsub hx)
    exact ⟨i, ⟨hi, hx⟩, rfl⟩
  have hJcard : J.card = s := by
    rw [← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _)), hJimg,
      hTindep.card_eq]
  let e : {i // i ∈ J} ≃ Fin s := Fintype.equivFinOfCardEq (by simpa using hJcard)
  let idx : Fin s → ℤ := fun k ↦ (e.symm k).1
  have hidx_J : ∀ k, idx k ∈ J := fun k ↦ (e.symm k).2
  have hidx_I : ∀ k, idx k ∈ I := fun k ↦ (Finset.mem_filter.mp (hidx_J k)).1
  have hidx_T : ∀ k, a (idx k) ∈ T := fun k ↦ (Finset.mem_filter.mp (hidx_J k)).2
  have hidx_inj : Function.Injective idx := Subtype.val_injective.comp e.symm.injective
  refine ⟨idx, hidx_I, hidx_inj, fun k₁ k₂ hne ↦ ?_⟩
  have hane : a (idx k₁) ≠ a (idx k₂) :=
    fun heq ↦ hne (hidx_inj (hinj (hidx_I k₁) (hidx_I k₂) heq))
  exact hTindep.isIndepSet (hidx_T k₁) (hidx_T k₂) hane

/-- In a 6-nice template sequence (with `1 ≤ d` and `1 ≤ t`), every vertex `v ∈ S.vertexSet` has
neighbors in `(S.tpl i).verts` (with `v ∉ (S.tpl i).verts`) for fewer than `3 * (d * t) ^ (2 * s)`
indices `i ∈ S.indices`. -/
private lemma card_nbr_templates_lt_three_mul {V : Type*} {G : SimpleGraph V}
    {s d w t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    {S : TemplateSeq G s d w t} (h6 : S.Is6Nice) {v : V} (hv : v ∈ S.vertexSet)
    [DecidablePred (fun i ↦ v ∉ (S.tpl i).verts ∧ ∃ u ∈ (S.tpl i).verts, G.Adj v u)] :
    (S.indices.filter (fun i ↦ v ∉ (S.tpl i).verts ∧
      ∃ u ∈ (S.tpl i).verts, G.Adj v u)).card < 3 * (d * t) ^ (2 * s) := by
  have hdt1 : 1 ≤ d * t := le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul hd ht)
  have hpow : (d * t) ^ s ≤ (d * t) ^ (2 * s) := Nat.pow_le_pow_right hdt1 (by omega)
  have hlt := ((TemplateSeq.is6Nice_iff S).mp h6).2 v hv
  rw [ncard_coe_and_eq_card_filter] at hlt
  omega

end Helpers

/-! ### 2. 5-Nice Implies 6-Nice -/

section SixNice

/-- **5-nice implies 6-nice.** On a finite induced-$H_s$-free graph `G` with
`completeEquipartiteNum G (d + 1) < t`, under `2 ≤ s`, `2 ≤ d`, and `1 ≤ t`, every 5-nice
`(w, t)`-template sequence in `G` is 6-nice. -/
theorem sixNice {V : Type*} [Finite V] {G : SimpleGraph V}
    {s d t w : ℕ} (hs : 2 ≤ s) (hd : 2 ≤ d) (ht : 1 ≤ t)
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (htau : completeEquipartiteNum G (d + 1) < t)
    {S : TemplateSeq G s d w t} (h5 : S.Is5Nice) :
    S.Is6Nice := by
  classical
  have h4 : S.Is4Nice := h5.is4Nice
  rw [TemplateSeq.is6Nice_iff]
  refine ⟨h5, fun v hv ↦ ?_⟩
  by_contra hge
  push Not at hge
  rw [ncard_coe_and_eq_card_filter] at hge
  set I₀ := S.indices.filter (fun i ↦ v ∉ (S.tpl i).verts ∧
    ∃ u ∈ (S.tpl i).verts, G.Adj v u)
  set I_core := S.indices.filter (fun i ↦ v ∉ (S.tpl i).verts ∧
    ∃ u ∈ (S.tpl i).core.verts, G.Adj v u)
  let I₁ : Finset ℤ := I₀ \ I_core
  have hIcore_lt : I_core.card < (d * t) ^ s := by
    rw [← ncard_coe_and_eq_card_filter]
    exact ((TemplateSeq.is4Nice_iff S).mp h4).2 v hv
  have hI₁_card : 2 * (d * t) ^ (2 * s) ≤ I₁.card := by
    have hsdiff : I₀.card - I_core.card ≤ I₁.card := Finset.le_card_sdiff I_core I₀
    omega
  have hI₁_prop : ∀ i ∈ I₁,
      i ∈ S.indices ∧ v ∉ (S.tpl i).verts ∧
        (∃ u ∈ (S.tpl i).verts, G.Adj v u) ∧
        (∀ u ∈ (S.tpl i).core.verts, ¬ G.Adj v u) := by
    intro i hi
    have hi' := Finset.mem_sdiff.mp hi
    have hmem := Finset.mem_filter.mp hi'.1
    refine ⟨hmem.1, hmem.2.1, hmem.2.2, fun u hu hadj ↦ ?_⟩
    exact hi'.2 (Finset.mem_filter.mpr ⟨hmem.1, hmem.2.1, u, hu, hadj⟩)
  let a : ℤ → V := fun i ↦
    if hi : i ∈ I₁ then Classical.choose (hI₁_prop i hi).2.2.1 else v
  have ha_prop : ∀ i ∈ I₁,
      a i ∈ (S.tpl i).verts ∧ G.Adj v (a i) ∧ a i ∉ (S.tpl i).core.verts := by
    intro i hi
    have hspec : a i ∈ (S.tpl i).verts ∧ G.Adj v (a i) := by
      simp only [a, hi, ↓reduceDIte]
      exact Classical.choose_spec (hI₁_prop i hi).2.2.1
    exact ⟨hspec.1, hspec.2, fun hcore ↦ (hI₁_prop i hi).2.2.2 (a i) hcore hspec.2⟩
  have hdt1 : 1 ≤ d * t := le_trans (by omega : 1 ≤ 2 * 1) (Nat.mul_le_mul hd ht)
  have hdt_s : 1 ≤ (d * t) ^ s := Nat.one_le_pow s (d * t) hdt1
  let D : Digraph ℤ := ⟨fun i j ↦ ∃ u ∈ (S.tpl j).core.verts, G.Adj (a i) u⟩
  have hout : ∀ i ∈ I₁,
      {j ∈ (I₁ : Set ℤ) | j ≠ i ∧ D.Adj i j}.ncard ≤ (d * t) ^ s - 1 := by
    intro i hi
    rw [ncard_coe_and_eq_card_filter]
    have h4_ai := ((TemplateSeq.is4Nice_iff S).mp h4).2 (a i)
      (S.verts_subset_vertexSet (hI₁_prop i hi).1 (ha_prop i hi).1)
    rw [ncard_coe_and_eq_card_filter] at h4_ai
    refine Nat.le_sub_one_of_lt (lt_of_le_of_lt (Finset.card_le_card ?_) h4_ai)
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨(hI₁_prop j hj'.1).1, ?_, hj'.2.2⟩
    exact S.not_mem_verts_of_ne (hI₁_prop j hj'.1).1 (hI₁_prop i hi).1 hj'.2.1 (ha_prop i hi).1
  obtain ⟨I₂, hI₂sub, hI₁_le, hI₂_ind⟩ := exists_indep_subset_of_digraph_outDegree_le hout
  have hI₂_card : (d * t) ^ s ≤ I₂.card := by
    have hfac : 2 * ((d * t) ^ s - 1) + 1 ≤ 2 * (d * t) ^ s := by omega
    have hmul : 2 * (d * t) ^ s * (d * t) ^ s ≤ 2 * (d * t) ^ s * I₂.card := by
      calc 2 * (d * t) ^ s * (d * t) ^ s
          = 2 * ((d * t) ^ s * (d * t) ^ s) := mul_assoc _ _ _
        _ = 2 * (d * t) ^ (s + s) := by rw [← pow_add]
        _ = 2 * (d * t) ^ (2 * s) := by rw [← two_mul]
        _ ≤ I₁.card := hI₁_card
        _ ≤ (2 * ((d * t) ^ s - 1) + 1) * I₂.card := hI₁_le
        _ ≤ 2 * (d * t) ^ s * I₂.card := Nat.mul_le_mul_right _ hfac
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have ha_inj : Set.InjOn a (I₂ : Set ℤ) := fun i hi j hj heq ↦
    S.eq_of_mem_verts (hI₁_prop i (hI₂sub hi)).1 (hI₁_prop j (hI₂sub hj)).1
      (ha_prop i (hI₂sub hi)).1 (heq ▸ (ha_prop j (hI₂sub hj)).1)
  obtain ⟨idx, hidx_I₂, hidx_inj, ha_indep⟩ :=
    exists_fin_indep_indices hd ht htau hI₂_card a ha_inj
  have hAY_ex : ∀ k : Fin s, ∃ p : Finset V × Finset V,
      p.1 ∈ (S.tpl (idx k)).core.parts ∧
        p.2 ⊆ p.1.filter (G.Adj (a (idx k))) ∧ p.2.card = s := by
    intro k
    have hk₁ : idx k ∈ I₁ := hI₂sub (hidx_I₂ k)
    obtain ⟨A, hA, hAnbr⟩ := (S.tpl (idx k)).many_neighbors (a (idx k))
      (ha_prop (idx k) hk₁).1 (ha_prop (idx k) hk₁).2.2
    rw [ncard_mem_and_eq_card_filter] at hAnbr
    have hst : s ≤ s * t ^ (s - 1) :=
      Nat.le_mul_of_pos_right s (Nat.one_le_pow (s - 1) t ht)
    obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq (hst.trans hAnbr)
    exact ⟨(A, Y), hA, hYsub, hYcard⟩
  let AY : Fin s → Finset V × Finset V := fun k ↦ Classical.choose (hAY_ex k)
  have hAY : ∀ k, (AY k).1 ∈ (S.tpl (idx k)).core.parts ∧
      (AY k).2 ⊆ (AY k).1.filter (G.Adj (a (idx k))) ∧ (AY k).2.card = s :=
    fun k ↦ Classical.choose_spec (hAY_ex k)
  have hY_mem_part : ∀ k, ∀ y ∈ (AY k).2, y ∈ (AY k).1 :=
    fun k y hy ↦ (Finset.mem_filter.mp ((hAY k).2.1 hy)).1
  have hY_mem_core : ∀ k, ∀ y ∈ (AY k).2, y ∈ (S.tpl (idx k)).core.verts :=
    fun k y hy ↦ (S.tpl (idx k)).core.mem_verts.mpr ⟨(AY k).1, (hAY k).1, hY_mem_part k y hy⟩
  refine hG (radiusTwoTree_isIndContained_of_finset_witness hs v
    (fun k ↦ a (idx k)) (fun k ↦ (AY k).2)
    (fun k ↦ (ha_prop (idx k) (hI₂sub (hidx_I₂ k))).2.1)
    ha_indep
    (fun k ↦ (hAY k).2.2)
    (fun k y hy ↦ (hI₁_prop (idx k) (hI₂sub (hidx_I₂ k))).2.2.2 y (hY_mem_core k y hy))
    (fun k y hy ↦ (Finset.mem_filter.mp ((hAY k).2.1 hy)).2)
    (fun k₁ k₂ hne y hy hadj ↦ hI₂_ind (idx k₁) (hidx_I₂ k₁) (idx k₂) (hidx_I₂ k₂)
      (hidx_inj.ne hne) ⟨y, hY_mem_core k₂ y hy, hadj⟩)
    (fun k y₁ hy₁ y₂ hy₂ ↦ (S.tpl (idx k)).isStable.not_adj_of_mem_same_part (hAY k).1
      (hY_mem_part k y₁ hy₁) (hY_mem_part k y₂ hy₂))
    (fun k₁ k₂ hne y₁ hy₁ y₂ hy₂ ↦ ((TemplateSeq.is5Nice_iff S).mp h5).2
      (idx k₁) (hI₁_prop (idx k₁) (hI₂sub (hidx_I₂ k₁))).1
      (idx k₂) (hI₁_prop (idx k₂) (hI₂sub (hidx_I₂ k₂))).1
      (hidx_inj.ne hne) y₁ (hY_mem_core k₁ y₁ hy₁) y₂ (hY_mem_core k₂ y₂ hy₂)))

end SixNice

/-! ### 3. 6-Nice Implies 7-Nice -/

section SevenNice

/-- **6-nice implies 7-nice.** On a finite induced-$H_s$-free graph `G` with
`completeEquipartiteNum G (d + 1) < t`, under `2 ≤ s`, `2 ≤ d`, `1 ≤ t`, and `1 ≤ w`, every
6-nice `(w, t)`-template sequence in `G` is 7-nice. -/
theorem sevenNice {V : Type*} [Finite V] {G : SimpleGraph V}
    {s d t w : ℕ} (hs : 2 ≤ s) (hd : 2 ≤ d) (ht : 1 ≤ t) (hw : 1 ≤ w)
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (htau : completeEquipartiteNum G (d + 1) < t)
    {S : TemplateSeq G s d w t} (h6 : S.Is6Nice) :
    S.Is7Nice := by
  classical
  rw [TemplateSeq.is7Nice_iff]
  refine ⟨h6, fun h hh ↦ ?_⟩
  by_contra hge
  push Not at hge
  simp_rw [ncard_mem_and_eq_card_filter] at hge
  rw [ncard_coe_and_eq_card_filter] at hge
  set I₁ := S.indices.filter (fun j ↦ j ≠ h ∧
    ∃ v ∈ (S.tpl h).verts, (d * t) ^ s ≤ ((S.tpl j).verts.filter (G.Adj v)).card)
  have hdt1 : 1 ≤ d * t := le_trans (by omega : 1 ≤ 2 * 1) (Nat.mul_le_mul hd ht)
  have hdt_s : 1 ≤ (d * t) ^ s := Nat.one_le_pow s (d * t) hdt1
  have hdt_2s : 1 ≤ (d * t) ^ (2 * s) := Nat.one_le_pow (2 * s) (d * t) hdt1
  have hdt_3s : 1 ≤ (d * t) ^ (3 * s) := Nat.one_le_pow (3 * s) (d * t) hdt1
  have hdw_pos : 0 < d * w := Nat.mul_pos (by omega) (by omega)
  have hcore_ne : (S.tpl h).core.verts.Nonempty :=
    Finset.card_pos.mp (by rw [(S.tpl h).core.card_verts]; exact hdw_pos)
  let v₀ : V := hcore_ne.choose
  let a : ℤ → V := fun i ↦
    if hi : i ∈ I₁ then Classical.choose (Finset.mem_filter.mp hi).2.2 else v₀
  have ha_prop : ∀ i ∈ I₁,
      i ∈ S.indices ∧ i ≠ h ∧ a i ∈ (S.tpl h).verts ∧
        (d * t) ^ s ≤ ((S.tpl i).verts.filter (G.Adj (a i))).card := by
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hspec : a i ∈ (S.tpl h).verts ∧
        (d * t) ^ s ≤ ((S.tpl i).verts.filter (G.Adj (a i))).card := by
      simp only [a, hi, ↓reduceDIte]
      exact Classical.choose_spec hi'.2.2
    exact ⟨hi'.1, hi'.2.1, hspec.1, hspec.2⟩
  -- Step 1: Digraph on `I₁` forbidding edges from `a i` to `(S.tpl j).verts` for `i ≠ j`.
  let D : Digraph ℤ := ⟨fun i j ↦ ∃ u ∈ (S.tpl j).verts, G.Adj (a i) u⟩
  have hout₁ : ∀ i ∈ I₁,
      {j ∈ (I₁ : Set ℤ) | j ≠ i ∧ D.Adj i j}.ncard ≤ 3 * (d * t) ^ (2 * s) - 1 := by
    intro i hi
    rw [ncard_coe_and_eq_card_filter]
    refine Nat.le_sub_one_of_lt (lt_of_le_of_lt (Finset.card_le_card ?_)
      (card_nbr_templates_lt_three_mul (by omega) ht h6
        (S.verts_subset_vertexSet hh (ha_prop i hi).2.2.1)))
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    have hjprop := ha_prop j hj'.1
    refine Finset.mem_filter.mpr ⟨hjprop.1, ?_, hj'.2.2⟩
    exact S.not_mem_verts_of_ne hjprop.1 hh hjprop.2.1 (ha_prop i hi).2.2.1
  obtain ⟨I₂, hI₂sub, hI₁_le, hI₂_ind⟩ := exists_indep_subset_of_digraph_outDegree_le hout₁
  have hI₂_card : 10 * d * w * s * (d * t) ^ (3 * s) ≤ I₂.card := by
    have hfac : 2 * (3 * (d * t) ^ (2 * s) - 1) + 1 ≤ 6 * (d * t) ^ (2 * s) := by omega
    have hmul : 6 * (d * t) ^ (2 * s) * (10 * d * w * s * (d * t) ^ (3 * s)) ≤
        6 * (d * t) ^ (2 * s) * I₂.card := by
      calc 6 * (d * t) ^ (2 * s) * (10 * d * w * s * (d * t) ^ (3 * s))
          = 60 * d * w * s * ((d * t) ^ (2 * s) * (d * t) ^ (3 * s)) := by ring
        _ = 60 * d * w * s * (d * t) ^ (2 * s + 3 * s) := by rw [← pow_add]
        _ = 60 * d * w * s * (d * t) ^ (5 * s) := by rw [show 2 * s + 3 * s = 5 * s by omega]
        _ ≤ I₁.card := hge
        _ ≤ (2 * (3 * (d * t) ^ (2 * s) - 1) + 1) * I₂.card := hI₁_le
        _ ≤ 6 * (d * t) ^ (2 * s) * I₂.card := Nat.mul_le_mul_right _ hfac
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have ha_inj : Set.InjOn a (I₂ : Set ℤ) := by
    intro i hi j hj heq
    by_contra hne
    have hpos : 0 < ((S.tpl j).verts.filter (G.Adj (a j))).card :=
      lt_of_lt_of_le (by omega) (ha_prop j (hI₂sub hj)).2.2.2
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have hu' := Finset.mem_filter.mp hu
    exact hI₂_ind i hi j hj hne ⟨u, hu'.1, heq.symm ▸ hu'.2⟩
  -- Step 2: Remove indices where `a i` lies in `(S.tpl h).core.verts`.
  let I_core : Finset ℤ := I₂.filter (fun i ↦ a i ∈ (S.tpl h).core.verts)
  let I₃ : Finset ℤ := I₂ \ I_core
  have hIcore_le : I_core.card ≤ d * w := by
    have himg : I_core.image a ⊆ (S.tpl h).core.verts := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hi).2
    calc I_core.card = (I_core.image a).card :=
          (Finset.card_image_of_injOn (ha_inj.mono (Finset.filter_subset _ _))).symm
      _ ≤ (S.tpl h).core.verts.card := Finset.card_le_card himg
      _ = d * w := (S.tpl h).core.card_verts
  have hI₃_card : 9 * d * w * s * (d * t) ^ (3 * s) ≤ I₃.card := by
    have hsdt : 1 ≤ s * (d * t) ^ (3 * s) :=
      le_trans (by omega : 1 ≤ 2 * 1) (Nat.mul_le_mul hs hdt_3s)
    have hdw_le : d * w ≤ d * w * s * (d * t) ^ (3 * s) := by
      calc d * w = d * w * 1 := (mul_one _).symm
        _ ≤ d * w * (s * (d * t) ^ (3 * s)) := Nat.mul_le_mul_left _ hsdt
        _ = d * w * s * (d * t) ^ (3 * s) := by ring
    have hsplit : 10 * d * w * s * (d * t) ^ (3 * s) =
        9 * d * w * s * (d * t) ^ (3 * s) + d * w * s * (d * t) ^ (3 * s) := by ring
    have hsdiff : I₂.card - I_core.card ≤ I₃.card := Finset.le_card_sdiff I_core I₂
    omega
  -- Step 3: Pigeonhole over `c ∈ (S.tpl h).core.verts` adjacent to `a i`.
  have hI₃_cover : I₃ ⊆ (S.tpl h).core.verts.biUnion
      (fun c ↦ I₃.filter (fun i ↦ G.Adj c (a i))) := by
    intro i hi
    have hi' := Finset.mem_sdiff.mp hi
    have hi₂ : i ∈ I₂ := hi'.1
    have hnotcore : a i ∉ (S.tpl h).core.verts :=
      fun hc ↦ hi'.2 (Finset.mem_filter.mpr ⟨hi₂, hc⟩)
    obtain ⟨A, hA, hAnbr⟩ := (S.tpl h).many_neighbors (a i)
      (ha_prop i (hI₂sub hi₂)).2.2.1 hnotcore
    rw [ncard_mem_and_eq_card_filter] at hAnbr
    have hpos : 0 < (A.filter (G.Adj (a i))).card :=
      lt_of_lt_of_le (Nat.mul_pos (by omega) (Nat.one_le_pow (s - 1) t ht)) hAnbr
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    have hc' := Finset.mem_filter.mp hc
    exact Finset.mem_biUnion.mpr ⟨c, (S.tpl h).core.mem_verts.mpr ⟨A, hA, hc'.1⟩,
      Finset.mem_filter.mpr ⟨hi, hc'.2.symm⟩⟩
  obtain ⟨c, hc_core, hc_max⟩ := Finset.exists_max_image (S.tpl h).core.verts
    (fun x ↦ (I₃.filter (fun i ↦ G.Adj x (a i))).card) hcore_ne
  let I₄ : Finset ℤ := I₃.filter (fun i ↦ G.Adj c (a i))
  have hI₄_card : 9 * s * (d * t) ^ (3 * s) ≤ I₄.card := by
    have hmul : d * w * (9 * s * (d * t) ^ (3 * s)) ≤ d * w * I₄.card := by
      calc d * w * (9 * s * (d * t) ^ (3 * s))
          = 9 * d * w * s * (d * t) ^ (3 * s) := by ring
        _ ≤ I₃.card := hI₃_card
        _ ≤ ((S.tpl h).core.verts.biUnion
              (fun x ↦ I₃.filter (fun i ↦ G.Adj x (a i)))).card := Finset.card_le_card hI₃_cover
        _ ≤ ∑ x ∈ (S.tpl h).core.verts,
              (I₃.filter (fun i ↦ G.Adj x (a i))).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ (S.tpl h).core.verts, I₄.card :=
              Finset.sum_le_sum fun x hx ↦ hc_max x hx
        _ = (S.tpl h).core.verts.card * I₄.card := by simp
        _ = d * w * I₄.card := by rw [(S.tpl h).core.card_verts]
    exact Nat.le_of_mul_le_mul_left hmul hdw_pos
  -- Step 4: Remove indices `i ∈ I₄` where `c` has a neighbor in `(S.tpl i).verts`.
  have hc_verts : c ∈ (S.tpl h).verts := (S.tpl h).core_subset hc_core
  let I_cbad : Finset ℤ := I₄.filter (fun i ↦ ∃ u ∈ (S.tpl i).verts, G.Adj c u)
  let I₅ : Finset ℤ := I₄ \ I_cbad
  have hIcbad_lt : I_cbad.card < 3 * (d * t) ^ (2 * s) := by
    have hsub : I_cbad ⊆ S.indices.filter (fun i ↦ c ∉ (S.tpl i).verts ∧
        ∃ u ∈ (S.tpl i).verts, G.Adj c u) := by
      intro i hi
      have hi' := Finset.mem_filter.mp hi
      have hi₁ : i ∈ I₁ := hI₂sub (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi'.1).1).1
      have hiprop := ha_prop i hi₁
      refine Finset.mem_filter.mpr ⟨hiprop.1, ?_, hi'.2⟩
      exact S.not_mem_verts_of_ne hiprop.1 hh hiprop.2.1 hc_verts
    exact lt_of_le_of_lt (Finset.card_le_card hsub)
      (card_nbr_templates_lt_three_mul (by omega) ht h6 (S.verts_subset_vertexSet hh hc_verts))
  have hI₅_card : 6 * s * (d * t) ^ (3 * s) ≤ I₅.card := by
    have hpow23 : (d * t) ^ (2 * s) ≤ (d * t) ^ (3 * s) := Nat.pow_le_pow_right hdt1 (by omega)
    have h3le : 3 * (d * t) ^ (2 * s) ≤ 3 * s * (d * t) ^ (3 * s) := by
      calc 3 * (d * t) ^ (2 * s) = 3 * 1 * (d * t) ^ (2 * s) := by ring
        _ ≤ 3 * s * (d * t) ^ (3 * s) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) hpow23
    have hsplit : 9 * s * (d * t) ^ (3 * s) =
        6 * s * (d * t) ^ (3 * s) + 3 * s * (d * t) ^ (3 * s) := by ring
    have hsdiff : I₄.card - I_cbad.card ≤ I₅.card := Finset.le_card_sdiff I_cbad I₄
    omega
  have hI₅_sub_I₄ : I₅ ⊆ I₄ := Finset.sdiff_subset
  have hI₅_sub_I₂ : I₅ ⊆ I₂ := fun i hi ↦
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hI₅_sub_I₄ hi)).1).1
  have hI₅_sub_I₁ : I₅ ⊆ I₁ := fun i hi ↦ hI₂sub (hI₅_sub_I₂ hi)
  -- Step 5: Extract an `s`-independent set `Y i ⊆ (S.tpl i).verts` of neighbors of `a i`.
  have hcf : G.CliqueFree ((d + 1) * t) :=
    cliqueFree_of_completeEquipartiteNum_lt (by omega) htau
  have hY_ex : ∀ i ∈ I₅, ∃ Yi ⊆ (S.tpl i).verts.filter (G.Adj (a i)), G.IsNIndepSet s Yi :=
    fun i hi ↦ exists_indepSet_subset_of_cliqueFree_mul_pow G
      ((S.tpl i).verts.filter (G.Adj (a i))) hd ht hcf (ha_prop i (hI₅_sub_I₁ hi)).2.2.2
  let Y : ℤ → Finset V := fun i ↦ if hi : i ∈ I₅ then Classical.choose (hY_ex i hi) else ∅
  have hY_prop : ∀ i ∈ I₅,
      Y i ⊆ (S.tpl i).verts ∧ (∀ y ∈ Y i, G.Adj (a i) y) ∧ G.IsNIndepSet s (Y i) := by
    intro i hi
    have hspec : Y i ⊆ (S.tpl i).verts.filter (G.Adj (a i)) ∧ G.IsNIndepSet s (Y i) := by
      simp only [Y, hi, ↓reduceDIte]
      exact Classical.choose_spec (hY_ex i hi)
    exact ⟨fun y hy ↦ (Finset.mem_filter.mp (hspec.1 hy)).1,
      fun y hy ↦ (Finset.mem_filter.mp (hspec.1 hy)).2, hspec.2⟩
  -- Step 6: Second digraph `D'` on `I₅` forbidding edges between `Y i` and `Y j`.
  let D' : Digraph ℤ := ⟨fun i j ↦ ∃ u ∈ Y i, ∃ v ∈ Y j, G.Adj u v⟩
  have hout₂ : ∀ i ∈ I₅,
      {j ∈ (I₅ : Set ℤ) | j ≠ i ∧ D'.Adj i j}.ncard ≤ 3 * s * (d * t) ^ (2 * s) - 1 := by
    intro i hi
    rw [ncard_coe_and_eq_card_filter]
    let f (u : V) : Finset ℤ :=
      S.indices.filter (fun j ↦ u ∉ (S.tpl j).verts ∧ ∃ v ∈ (S.tpl j).verts, G.Adj u v)
    have hsub : I₅.filter (fun j ↦ j ≠ i ∧ D'.Adj i j) ⊆ (Y i).biUnion f := by
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      obtain ⟨u, hu, v, hv, hadj⟩ := hj'.2.2
      have hu_verts : u ∈ (S.tpl i).verts := (hY_prop i hi).1 hu
      have hv_verts : v ∈ (S.tpl j).verts := (hY_prop j hj'.1).1 hv
      refine Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr
        ⟨(ha_prop j (hI₅_sub_I₁ hj'.1)).1, ?_, v, hv_verts, hadj⟩⟩
      exact S.not_mem_verts_of_ne (ha_prop j (hI₅_sub_I₁ hj'.1)).1
        (ha_prop i (hI₅_sub_I₁ hi)).1 hj'.2.1 hu_verts
    have hmul_le : s * (3 * (d * t) ^ (2 * s) - 1) ≤ 3 * s * (d * t) ^ (2 * s) - 1 := by
      have hadd : s * (3 * (d * t) ^ (2 * s) - 1) + s = 3 * s * (d * t) ^ (2 * s) := by
        calc s * (3 * (d * t) ^ (2 * s) - 1) + s
            = s * (3 * (d * t) ^ (2 * s) - 1 + 1) := (Nat.mul_add_one _ _).symm
          _ = s * (3 * (d * t) ^ (2 * s)) := by rw [Nat.sub_add_cancel (by omega)]
          _ = 3 * s * (d * t) ^ (2 * s) := by ring
      omega
    calc (I₅.filter (fun j ↦ j ≠ i ∧ D'.Adj i j)).card
        ≤ ((Y i).biUnion f).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ Y i, (f u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Y i, (3 * (d * t) ^ (2 * s) - 1) := by
            refine Finset.sum_le_sum fun u hu ↦ Nat.le_sub_one_of_lt ?_
            exact card_nbr_templates_lt_three_mul (by omega) ht h6
              (S.verts_subset_vertexSet (ha_prop i (hI₅_sub_I₁ hi)).1 ((hY_prop i hi).1 hu))
      _ = (Y i).card * (3 * (d * t) ^ (2 * s) - 1) := by simp
      _ = s * (3 * (d * t) ^ (2 * s) - 1) := by rw [(hY_prop i hi).2.2.card_eq]
      _ ≤ 3 * s * (d * t) ^ (2 * s) - 1 := hmul_le
  obtain ⟨I₆, hI₆sub, hI₅_le, hI₆_ind⟩ := exists_indep_subset_of_digraph_outDegree_le hout₂
  have hI₆_card : (d * t) ^ s ≤ I₆.card := by
    have hpos_m : 1 ≤ 3 * s * (d * t) ^ (2 * s) :=
      le_trans (by omega : 1 ≤ 3 * 2 * 1)
        (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hs) hdt_2s)
    have hfac : 2 * (3 * s * (d * t) ^ (2 * s) - 1) + 1 ≤ 6 * s * (d * t) ^ (2 * s) := by
      have h6eq : 6 * s * (d * t) ^ (2 * s) = 2 * (3 * s * (d * t) ^ (2 * s)) := by ring
      omega
    have hmul : 6 * s * (d * t) ^ (2 * s) * (d * t) ^ s ≤
        6 * s * (d * t) ^ (2 * s) * I₆.card := by
      calc 6 * s * (d * t) ^ (2 * s) * (d * t) ^ s
          = 6 * s * ((d * t) ^ (2 * s) * (d * t) ^ s) := mul_assoc _ _ _
        _ = 6 * s * (d * t) ^ (2 * s + s) := by rw [← pow_add]
        _ = 6 * s * (d * t) ^ (3 * s) := by rw [show 2 * s + s = 3 * s by omega]
        _ ≤ I₅.card := hI₅_card
        _ ≤ (2 * (3 * s * (d * t) ^ (2 * s) - 1) + 1) * I₆.card := hI₅_le
        _ ≤ 6 * s * (d * t) ^ (2 * s) * I₆.card := Nat.mul_le_mul_right _ hfac
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  -- Step 7: Extract `s` indices with pairwise nonadjacent `a i` and build induced `H_s`.
  have hI₆_sub_I₂ : I₆ ⊆ I₂ := fun i hi ↦ hI₅_sub_I₂ (hI₆sub hi)
  obtain ⟨idx, hidx_I₆, hidx_inj, ha_indep⟩ :=
    exists_fin_indep_indices hd ht htau hI₆_card a (ha_inj.mono hI₆_sub_I₂)
  refine hG (radiusTwoTree_isIndContained_of_finset_witness hs c
    (fun k ↦ a (idx k)) (fun k ↦ Y (idx k))
    (fun k ↦ (Finset.mem_filter.mp (hI₅_sub_I₄ (hI₆sub (hidx_I₆ k)))).2)
    ha_indep
    (fun k ↦ (hY_prop (idx k) (hI₆sub (hidx_I₆ k))).2.2.card_eq)
    (fun k y hy hadj ↦
      (Finset.mem_sdiff.mp (hI₆sub (hidx_I₆ k))).2
        (Finset.mem_filter.mpr ⟨hI₅_sub_I₄ (hI₆sub (hidx_I₆ k)),
          y, (hY_prop (idx k) (hI₆sub (hidx_I₆ k))).1 hy, hadj⟩))
    (fun k y hy ↦ (hY_prop (idx k) (hI₆sub (hidx_I₆ k))).2.1 y hy)
    (fun k₁ k₂ hne y hy hadj ↦ hI₂_ind (idx k₁) (hI₆_sub_I₂ (hidx_I₆ k₁))
      (idx k₂) (hI₆_sub_I₂ (hidx_I₆ k₂)) (hidx_inj.ne hne)
      ⟨y, (hY_prop (idx k₂) (hI₆sub (hidx_I₆ k₂))).1 hy, hadj⟩)
    (fun k y₁ hy₁ y₂ hy₂ hadj ↦ (hY_prop (idx k) (hI₆sub (hidx_I₆ k))).2.2.isIndepSet
      hy₁ hy₂ hadj.ne hadj)
    (fun k₁ k₂ hne y₁ hy₁ y₂ hy₂ hadj ↦ hI₆_ind (idx k₁) (hidx_I₆ k₁)
      (idx k₂) (hidx_I₆ k₂) (hidx_inj.ne hne) ⟨y₁, hy₁, y₂, hy₂, hadj⟩))

end SevenNice

/-! ### 4. 7-Nice to 8-Nice Reduction -/

section EightNice

/-- **7-nice to 8-nice reduction.** For `1 ≤ s`, `1 ≤ d`, `1 ≤ t`, `1 ≤ w`, if
every 8-nice `(w, t)`-template sequence in `G` is `k`-colorable, then every 7-nice
`(w, t)`-template sequence in `G` is `(120 * d * w * s * (d * t) ^ (5 * s) * k)`-colorable. -/
theorem eightNice {V : Type*} {G : SimpleGraph V}
    {s d t w k : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) (ht : 1 ≤ t) (hw : 1 ≤ w)
    (h8 : ∀ S' : TemplateSeq G s d w t, S'.Is8Nice → S'.support.Colorable k)
    {S : TemplateSeq G s d w t} (h7 : S.Is7Nice) :
    S.support.Colorable (120 * d * w * s * (d * t) ^ (5 * s) * k) := by
  classical
  have hdt1 : 1 ≤ d * t := le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul hd ht)
  have hdt_s : 1 ≤ (d * t) ^ s := Nat.one_le_pow s (d * t) hdt1
  have hdt_5s : 1 ≤ (d * t) ^ (5 * s) := Nat.one_le_pow (5 * s) (d * t) hdt1
  set m := 60 * d * w * s * (d * t) ^ (5 * s)
  have hm_pos : 1 ≤ m := by
    have h1 : 1 ≤ 60 * d := le_trans (by omega : 1 ≤ 60 * 1) (Nat.mul_le_mul_left 60 hd)
    have h2 : 1 ≤ 60 * d * w := le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul h1 hw)
    have h3 : 1 ≤ 60 * d * w * s := le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul h2 hs)
    exact le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul h3 hdt_5s)
  let D : Digraph ℤ :=
    ⟨fun i j ↦ ∃ v ∈ (S.tpl i).verts, (d * t) ^ s ≤ ((S.tpl j).verts.filter (G.Adj v)).card⟩
  have hout : ∀ i ∈ S.indices,
      {j ∈ (S.indices : Set ℤ) | j ≠ i ∧ D.Adj i j}.ncard ≤ m - 1 := by
    intro i hi
    rw [ncard_coe_and_eq_card_filter]
    have h7i := ((TemplateSeq.is7Nice_iff S).mp h7).2 i hi
    simp_rw [ncard_mem_and_eq_card_filter] at h7i
    rw [ncard_coe_and_eq_card_filter] at h7i
    refine Nat.le_sub_one_of_lt (lt_of_le_of_lt (Finset.card_le_card ?_) h7i)
    intro j hj
    exact Finset.mem_filter.mpr (Finset.mem_filter.mp hj)
  obtain ⟨J, hJsub, _, hJcov, hJind⟩ := exists_indep_cover_of_digraph_outDegree_le hout
  have hcol := S.colorable_of_cover_restrict hJsub hJcov fun c ↦ by
    apply h8 (S.restrict (hJsub c))
    rw [TemplateSeq.is8Nice_iff]
    refine ⟨h7.restrict (hJsub c), fun i hi v hv ↦ ?_⟩
    simp only [TemplateSeq.restrict_indices, TemplateSeq.restrict_tpl] at hi hv ⊢
    have hnc : {u : V | u ∈ (S.restrict (hJsub c)).vertexSet ∧
        u ∉ (S.tpl i).verts ∧ G.Adj v u}.ncard =
        (((S.restrict (hJsub c)).vertexSet \ (S.tpl i).verts).filter (G.Adj v)).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext u
      simp [and_assoc]
    rw [hnc]
    let J_nbr : Finset ℤ := (J c).filter (fun j ↦ j ≠ i ∧ ∃ u ∈ (S.tpl j).verts, G.Adj v u)
    have hsub : ((S.restrict (hJsub c)).vertexSet \ (S.tpl i).verts).filter (G.Adj v) ⊆
        J_nbr.biUnion (fun j ↦ (S.tpl j).verts.filter (G.Adj v)) := by
      intro u hu
      have hu' := Finset.mem_filter.mp hu
      have hu_sdiff := Finset.mem_sdiff.mp hu'.1
      obtain ⟨j, hj, huj⟩ := TemplateSeq.mem_vertexSet.mp hu_sdiff.1
      simp only [TemplateSeq.restrict_indices, TemplateSeq.restrict_tpl] at hj huj
      have hjne : j ≠ i := fun heq ↦ hu_sdiff.2 (heq ▸ huj)
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hjne, u, huj, hu'.2⟩,
        Finset.mem_filter.mpr ⟨huj, hu'.2⟩⟩
    have hJnbr_lt : J_nbr.card < 3 * (d * t) ^ (2 * s) := by
      have hsub' : J_nbr ⊆ S.indices.filter (fun j ↦ v ∉ (S.tpl j).verts ∧
          ∃ u ∈ (S.tpl j).verts, G.Adj v u) := by
        intro j hj
        have hj' := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr ⟨hJsub c hj'.1, ?_, hj'.2.2⟩
        exact S.not_mem_verts_of_ne (hJsub c hj'.1) (hJsub c hi) hj'.2.1 hv
      exact lt_of_le_of_lt (Finset.card_le_card hsub')
        (card_nbr_templates_lt_three_mul hd ht h7.is6Nice
          (S.verts_subset_vertexSet (hJsub c hi) hv))
    calc (((S.restrict (hJsub c)).vertexSet \ (S.tpl i).verts).filter (G.Adj v)).card
        ≤ (J_nbr.biUnion (fun j ↦ (S.tpl j).verts.filter (G.Adj v))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j ∈ J_nbr, ((S.tpl j).verts.filter (G.Adj v)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ J_nbr, (d * t) ^ s := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj' := Finset.mem_filter.mp hj
            by_contra hgt
            push Not at hgt
            exact hJind c i hi j hj'.1 hj'.2.1.symm ⟨v, hv, hgt.le⟩
      _ = J_nbr.card * (d * t) ^ s := by simp
      _ < 3 * (d * t) ^ (2 * s) * (d * t) ^ s :=
          Nat.mul_lt_mul_of_pos_right hJnbr_lt (by omega)
      _ = 3 * ((d * t) ^ (2 * s) * (d * t) ^ s) := mul_assoc _ _ _
      _ = 3 * (d * t) ^ (2 * s + s) := by rw [← pow_add]
      _ = 3 * (d * t) ^ (3 * s) := by rw [show 2 * s + s = 3 * s by omega]
  have hle : 2 * (m - 1) + 1 ≤ 120 * d * w * s * (d * t) ^ (5 * s) := by
    have h2m : 120 * d * w * s * (d * t) ^ (5 * s) = 2 * m := by ring
    omega
  exact hcol.mono (Nat.mul_le_mul_right k hle)

/-- Chromatic-number form of `eightNice`. -/
theorem eightNice_chromaticNumber {V : Type*} {G : SimpleGraph V}
    {s d t w k : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) (ht : 1 ≤ t) (hw : 1 ≤ w)
    (h8 : ∀ S' : TemplateSeq G s d w t, S'.Is8Nice → S'.chromaticNumber ≤ k)
    {S : TemplateSeq G s d w t} (h7 : S.Is7Nice) :
    S.chromaticNumber ≤ (120 * d * w * s * (d * t) ^ (5 * s) * k : ℕ) :=
  (S.chromaticNumber_le_iff_colorable _).mpr
    (eightNice hs hd ht hw
      (fun S' hS' ↦ (S'.chromaticNumber_le_iff_colorable k).mp (h8 S' hS')) h7)

end EightNice

end Papers.arxiv_2202_05557
