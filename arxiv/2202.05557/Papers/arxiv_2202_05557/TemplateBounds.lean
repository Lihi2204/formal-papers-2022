/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Scott, Paul Seymour, "Polynomial
   bounds for chromatic number. V. Excluding a tree of radius two and a complete multipartite
   graph", arXiv:2202.05557v2, https://arxiv.org/abs/2202.05557, DOI:
   https://doi.org/10.1016/j.jctb.2023.10.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05557.Defs
public import Papers.arxiv_2202_05557.Cores
public import Papers.arxiv_2202_05557.TemplatesBasic

/-!
# Greedy 1-Nice Template Construction and 8-Nice Chromatic Bound

This module proves the entry and exit theorems of the template reduction chain from Section 4 of
Alex Scott and Paul Seymour, *Polynomial bounds for chromatic number. V. Excluding a tree of
radius two and a complete multipartite graph* (`arXiv:2202.05557v2`,
`main.tex`):

- `oneNice`: reduces bounding the chromatic number of `G` to bounding the
  chromatic number of all 1-nice `(w, t)`-template sequences in `G`, via a maximal greedy
  template sequence, `core_in_subset`, and digraph coloring.
- `eightNiceBound`: bounds the chromatic number of every 8-nice
  `(w, t)`-template sequence verbatim by splitting its support into intra-template edges (colored
  via `colourdense_tight`) and inter-template edges (colored via the 8-nice degree bound
  `3 * (d * t) ^ (3 * s)`).

All proofs rely exclusively on standard Lean axioms.

## Source correspondence

- : `oneNice`, `oneNice_chromaticNumber`.
- : `eightNiceBound`, `eightNiceBound_chromaticNumber`.

## Formalization notes

In the proof of  (`main.tex` lines 835–849), the source's intermediate line
845 cites  with factor `w ^ (2 * s)` before transcribing `w ^ (2 * s - 1)`
in the theorem statement (line 839) and final product line (line 848). Using `colourdense_tight`
from `Cores.lean` (which establishes the sharper `w ^ (2 * s - 1)` bound directly),
`eightNiceBound` and `eightNiceBound_chromaticNumber` prove the stated bound of
 verbatim.
-/

public section

namespace Papers.arxiv_2202_05557

open scoped SimpleGraph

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

/-! ### 1. Reduction to 1-Nice Template Sequences -/

section OneNice

/-- Claim (1) in the proof of : if `completeEquipartiteNum G (d + 1) < t`, then for
any `(w, d)`-core `C` (`1 ≤ d`, `1 ≤ w`), fewer than `t` vertices outside `C.verts` have fewer
than `w / t` non-neighbors in every part of `C`. -/
private lemma card_few_nonneighbors_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d t w : ℕ}
    (ht : completeEquipartiteNum G (d + 1) < t) (hd : 1 ≤ d) (hw : 1 ≤ w)
    (C : G.CompleteEquipartiteSubgraph d w) :
    (Finset.univ.filter (fun v ↦ v ∉ C.verts ∧
      ∀ A ∈ C.parts, (A.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)).card < w / t)).card < t := by
  classical
  have ht1 : 1 ≤ t := by omega
  let Q := Finset.univ.filter (fun v ↦ v ∉ C.verts ∧
    ∀ A ∈ C.parts, (A.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)).card < w / t)
  by_contra hge
  push Not at hge
  obtain ⟨T, hTQ, hTcard⟩ := Finset.exists_subset_card_eq hge
  have hT_nonempty : T.Nonempty := Finset.card_pos.mp (by omega)
  have hT_not_core : ∀ v ∈ T, v ∉ C.verts := fun v hv ↦ (Finset.mem_filter.mp (hTQ hv)).2.1
  have hT_few : ∀ v ∈ T, ∀ A ∈ C.parts,
      (A.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)).card < w / t :=
    fun v hv ↦ (Finset.mem_filter.mp (hTQ hv)).2.2
  have hCparts : C.parts.card = d := C.card_parts.resolve_right (by omega)
  have hq_pos : 1 ≤ w / t := by
    obtain ⟨v₀, hv₀⟩ := hT_nonempty
    obtain ⟨A₀, hA₀⟩ := Finset.card_pos.mp (by omega : 0 < C.parts.card)
    have hlt := hT_few v₀ hv₀ A₀ hA₀
    omega
  have hexists_part : ∀ A ∈ C.parts,
      ∃ B ⊆ A, B.card = t ∧ ∀ u ∈ B, ∀ v ∈ T, G.Adj u v := by
    intro A hA
    let bad := T.biUnion (fun v ↦ A.filter (fun u ↦ ¬ G.Adj v u))
    have hbad_card : bad.card ≤ t * (w / t - 1) := by
      calc bad.card
          ≤ ∑ v ∈ T, (A.filter (fun u ↦ ¬ G.Adj v u)).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ T, (w / t - 1) := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have hfilt : A.filter (fun u ↦ ¬ G.Adj v u) =
                A.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u) := by
              refine Finset.filter_congr fun u hu ↦ ?_
              have huv : u ≠ v := fun heq ↦
                hT_not_core v hv (C.mem_verts.mpr ⟨A, hA, heq ▸ hu⟩)
              simp [huv]
            rw [hfilt]
            have hlt := hT_few v hv A hA
            omega
        _ = T.card * (w / t - 1) := by simp
        _ = t * (w / t - 1) := by rw [hTcard]
    have hmul_le : t * (w / t - 1) + t ≤ w := by
      have hdiv : t * (w / t) ≤ w := Nat.mul_div_le w t
      have hsub : t * (w / t - 1) + t = t * (w / t) := by
        calc t * (w / t - 1) + t = t * (w / t - 1 + 1) := by ring
          _ = t * (w / t) := by rw [Nat.sub_add_cancel hq_pos]
      omega
    have hgood_card : t ≤ (A \ bad).card := by
      have hle := Finset.card_sdiff_add_card_inter A bad
      have hint : (A ∩ bad).card ≤ bad.card := Finset.card_le_card Finset.inter_subset_right
      have hAcard : A.card = w := C.card_mem_parts hA
      omega
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hgood_card
    refine ⟨B, hBsub.trans Finset.sdiff_subset, hBcard, fun u hu v hv ↦ ?_⟩
    have hu' := Finset.mem_sdiff.mp (hBsub hu)
    by_contra hna
    exact hu'.2 (Finset.mem_biUnion.mpr
      ⟨v, hv, Finset.mem_filter.mpr ⟨hu'.1, fun h ↦ hna h.symm⟩⟩)
  let pickB : Finset V → Finset V := fun A ↦
    if h : A ∈ C.parts then (hexists_part A h).choose else ∅
  have hpickB : ∀ A ∈ C.parts,
      pickB A ⊆ A ∧ (pickB A).card = t ∧ ∀ u ∈ pickB A, ∀ v ∈ T, G.Adj u v := by
    intro A hA
    simp only [pickB, hA, ↓reduceDIte]
    exact (hexists_part A hA).choose_spec
  have hT_not_mem : T ∉ C.parts.image pickB := by
    intro hmem
    obtain ⟨A, hA, hTA⟩ := Finset.mem_image.mp hmem
    obtain ⟨v, hv⟩ := hT_nonempty
    have hvA : v ∈ A := (hpickB A hA).1 (hTA ▸ hv)
    exact hT_not_core v hv (C.mem_verts.mpr ⟨A, hA, hvA⟩)
  have hpickB_inj : Set.InjOn pickB (C.parts : Set (Finset V)) := by
    intro A₁ hA₁ A₂ hA₂ heq
    by_contra hne
    obtain ⟨u, hu⟩ := Finset.card_pos.mp
      (by rw [(hpickB A₁ hA₁).2.1]; omega : 0 < (pickB A₁).card)
    exact Finset.disjoint_left.mp (C.disjoint hA₁ hA₂ hne)
      ((hpickB A₁ hA₁).1 hu) ((hpickB A₂ hA₂).1 (heq ▸ hu))
  let K : G.CompleteEquipartiteSubgraph (d + 1) t :=
    { parts := insert T (C.parts.image pickB)
      card_parts := Or.inl <| by
        rw [Finset.card_insert_of_notMem hT_not_mem,
          Finset.card_image_of_injOn hpickB_inj, hCparts]
      card_mem_parts := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact hTcard
        · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hp'
          exact (hpickB A hA).2.1
      isCompleteBetween := by
        intro p₁ hp₁ p₂ hp₂ hne u hu v hv
        rcases Finset.mem_insert.mp hp₁ with rfl | hp₁' <;>
          rcases Finset.mem_insert.mp hp₂ with rfl | hp₂'
        · exact (hne rfl).elim
        · obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hp₂'
          exact ((hpickB A₂ hA₂).2.2 v hv u hu).symm
        · obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hp₁'
          exact (hpickB A₁ hA₁).2.2 u hu v hv
        · obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hp₁'
          obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hp₂'
          have hAne : A₁ ≠ A₂ := fun h ↦ hne (h ▸ rfl)
          exact C.isCompleteBetween hA₁ hA₂ hAne
            ((hpickB A₁ hA₁).1 hu) ((hpickB A₂ hA₂).1 hv) }
  have hsub : SimpleGraph.completeEquipartiteGraph (d + 1) t ⊑ G :=
    SimpleGraph.completeEquipartiteGraph_isContained_iff.mpr ⟨K⟩
  exact (completeEquipartiteNum_lt_iff (Nat.succ_pos d)).mp ht hsub

/-- Coloring `G` by combining a coloring of `G.induce Uᶜ` and a coloring of `G.induce U`. -/
private lemma colorable_of_induce_compl_and_induce {V : Type*} {G : SimpleGraph V}
    {U : Set V} {c₁ c₂ : ℕ}
    (h₁ : (G.induce Uᶜ).Colorable c₁) (h₂ : (G.induce U).Colorable c₂) :
    G.Colorable (c₁ + c₂) := by
  classical
  obtain ⟨col₁⟩ := h₁
  obtain ⟨col₂⟩ := h₂
  let col : G.Coloring (Fin c₁ ⊕ Fin c₂) :=
    SimpleGraph.Coloring.mk
      (fun v ↦ if hv : v ∈ U then Sum.inr (col₂ ⟨v, hv⟩) else Sum.inl (col₁ ⟨v, hv⟩))
      fun {u v} hadj heq ↦ by
        by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
        · simp only [hu, hv, ↓reduceDIte, Sum.inr.injEq] at heq
          have hadjU : (G.induce U).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
          exact col₂.valid hadjU heq
        · simp [hu, hv] at heq
        · simp [hu, hv] at heq
        · simp only [hu, hv, ↓reduceDIte, Sum.inl.injEq] at heq
          have hadjUc : (G.induce Uᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
          exact col₁.valid hadjUc heq
  simpa [Fintype.card_sum] using col.colorable

/-- Extending a greedy `(w, t)`-template sequence by one new stable `(w, d)`-core disjoint from its
current vertex set strictly increases the vertex set cardinality while preserving the greedy
maximality invariant. -/
private lemma exists_maximal_templateSeq_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s d w t : ℕ} (hd : 1 ≤ d) (hw : 1 ≤ w) :
    ∀ m : ℕ, ∀ S : TemplateSeq G s d w t,
      (Finset.univ \ S.vertexSet).card ≤ m →
      (∀ i ∈ S.indices, ∀ v ∉ S.vertexSet,
        (∀ A ∈ (S.tpl i).core.parts,
          ({u : V | u ∈ A ∧ G.Adj v u} : Set V).ncard < s * t ^ (s - 1)) ∨
        (∀ A ∈ (S.tpl i).core.parts,
          ({u : V | u ∈ A ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard < w / t)) →
      ∃ S' : TemplateSeq G s d w t,
        ¬ ∃ C : G.CompleteEquipartiteSubgraph d w,
          IsStableCore G w d C ∧ ∀ p ∈ C.parts, (p : Set V) ⊆ (S'.vertexSet : Set V)ᶜ := by
  classical
  intro m
  induction m with
  | zero =>
    intro S hm _
    refine ⟨S, ?_⟩
    rintro ⟨C, _, hCsub⟩
    have hcard_pos : 0 < C.verts.card := by
      rw [C.card_verts]
      exact Nat.mul_pos hd hw
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard_pos
    obtain ⟨p, hp, hvp⟩ := C.mem_verts.mp hv
    have hv_not : v ∉ S.vertexSet := hCsub p hp hvp
    have hmem : v ∈ Finset.univ \ S.vertexSet := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not⟩
    have hzero : (Finset.univ \ S.vertexSet).card = 0 := Nat.eq_zero_of_le_zero hm
    exact Finset.notMem_empty v (Finset.card_eq_zero.mp hzero ▸ hmem)
  | succ m ih =>
    intro S hm hmax
    by_cases hex : ∃ C : G.CompleteEquipartiteSubgraph d w,
        IsStableCore G w d C ∧ ∀ p ∈ C.parts, (p : Set V) ⊆ (S.vertexSet : Set V)ᶜ
    · obtain ⟨C, hCstable, hCsub⟩ := hex
      let P : Finset V :=
        C.verts ∪ (Finset.univ \ S.vertexSet).filter (fun v ↦
          (∃ A ∈ C.parts, s * t ^ (s - 1) ≤ (A.filter (G.Adj v)).card) ∧
          (∃ A ∈ C.parts, w / t ≤ (A.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)).card))
      have hC_disj : Disjoint C.verts S.vertexSet := by
        refine Finset.disjoint_left.mpr fun v hvC hvS ↦ ?_
        obtain ⟨p, hp, hvp⟩ := C.mem_verts.mp hvC
        exact hCsub p hp hvp hvS
      have hP_disj : Disjoint P S.vertexSet := by
        refine Finset.disjoint_union_left.mpr ⟨hC_disj, ?_⟩
        refine Finset.disjoint_left.mpr fun v hv hvS ↦ ?_
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 hvS
      let Tnew : Template G s d w t :=
        { core := C
          isStable := hCstable
          verts := P
          core_subset := Finset.subset_union_left
          many_neighbors := fun v hv hvC ↦ by
            have hv' := (Finset.mem_union.mp hv).resolve_left hvC
            obtain ⟨A, hA, hdeg⟩ := (Finset.mem_filter.mp hv').2.1
            exact ⟨A, hA, by rwa [ncard_mem_and_eq_card_filter]⟩
          many_nonneighbors := fun v hv hvC ↦ by
            have hv' := (Finset.mem_union.mp hv).resolve_left hvC
            obtain ⟨A, hA, hnon⟩ := (Finset.mem_filter.mp hv').2.2
            exact ⟨A, hA, by rwa [ncard_mem_and_eq_card_filter]⟩ }
      let idx : ℤ := if h : S.indices.Nonempty then S.indices.max' h + 1 else 0
      have hlt_idx : ∀ i ∈ S.indices, i < idx := by
        intro i hi
        have hne : S.indices.Nonempty := ⟨i, hi⟩
        simp only [idx, hne, ↓reduceDIte]
        exact Int.lt_add_one_of_le (Finset.le_max' S.indices i hi)
      have hidx_not_mem : idx ∉ S.indices := fun h ↦ lt_irrefl idx (hlt_idx idx h)
      let S' : TemplateSeq G s d w t :=
        { indices := insert idx S.indices
          tpl := fun j ↦ if j = idx then Tnew else S.tpl j
          pairwiseDisjoint := by
            intro i hi j hj hne
            rcases Finset.mem_insert.mp hi with rfl | hi' <;>
              rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact (hne rfl).elim
            · have hjne : j ≠ idx := fun h ↦ hidx_not_mem (h ▸ hj')
              dsimp only [Function.onFun]
              simp only [↓reduceIte, hjne]
              exact hP_disj.mono_right (S.verts_subset_vertexSet hj')
            · have hine : i ≠ idx := fun h ↦ hidx_not_mem (h ▸ hi')
              dsimp only [Function.onFun]
              simp only [hine, ↓reduceIte]
              exact (hP_disj.mono_right (S.verts_subset_vertexSet hi')).symm
            · have hine : i ≠ idx := fun h ↦ hidx_not_mem (h ▸ hi')
              have hjne : j ≠ idx := fun h ↦ hidx_not_mem (h ▸ hj')
              dsimp only [Function.onFun]
              simp only [hine, hjne, ↓reduceIte]
              exact S.pairwiseDisjoint hi' hj' hne
          ordered := by
            intro i hi j hj hij v hv
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · rcases Finset.mem_insert.mp hj with rfl | hj'
              · exact (lt_irrefl idx hij).elim
              · exact (not_lt_of_gt (hlt_idx j hj') hij).elim
            · have hine : i ≠ idx := fun h ↦ hidx_not_mem (h ▸ hi')
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · simp only [hine, ↓reduceIte] at hv ⊢
                exact hmax i hi' v (Finset.disjoint_left.mp hP_disj hv)
              · have hjne : j ≠ idx := fun h ↦ hidx_not_mem (h ▸ hj')
                simp only [hine, hjne, ↓reduceIte] at hv ⊢
                exact S.ordered i hi' j hj' hij v hv }
      have hS'_verts : S'.vertexSet = P ∪ S.vertexSet := by
        ext v
        simp only [TemplateSeq.mem_vertexSet, Finset.mem_union]
        constructor
        · rintro ⟨j, hj, hvj⟩
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact Or.inl (by simpa [S', Tnew] using hvj)
          · have hjne : j ≠ idx := fun h ↦ hidx_not_mem (h ▸ hj')
            exact Or.inr ⟨j, hj', by simpa [S', hjne] using hvj⟩
        · rintro (hvP | ⟨j, hj', hvj⟩)
          · exact ⟨idx, Finset.mem_insert_self idx S.indices, by simpa [S', Tnew] using hvP⟩
          · have hjne : j ≠ idx := fun h ↦ hidx_not_mem (h ▸ hj')
            exact ⟨j, Finset.mem_insert_of_mem hj', by simpa [S', hjne] using hvj⟩
      have hm' : (Finset.univ \ S'.vertexSet).card ≤ m := by
        have hPpos : 0 < P.card := by
          have hCpos : 0 < C.verts.card := by
            rw [C.card_verts]
            exact Nat.mul_pos hd hw
          exact lt_of_lt_of_le hCpos (Finset.card_le_card Finset.subset_union_left)
        have hsub : Finset.univ \ S'.vertexSet ⊂ Finset.univ \ S.vertexSet := by
          rw [Finset.ssubset_iff_of_subset]
          · obtain ⟨v, hvP⟩ := Finset.card_pos.mp hPpos
            refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,
              Finset.disjoint_left.mp hP_disj hvP⟩, ?_⟩
            intro hv
            exact (Finset.mem_sdiff.mp hv).2 (hS'_verts ▸ Finset.mem_union_left _ hvP)
          · intro v hv
            rw [Finset.mem_sdiff] at hv ⊢
            exact ⟨hv.1, fun hvS ↦ hv.2 (hS'_verts ▸ Finset.mem_union_right _ hvS)⟩
        have hlt := Finset.card_lt_card hsub
        omega
      have hmax' : ∀ i ∈ S'.indices, ∀ v ∉ S'.vertexSet,
          (∀ A ∈ (S'.tpl i).core.parts,
            ({u : V | u ∈ A ∧ G.Adj v u} : Set V).ncard < s * t ^ (s - 1)) ∨
          (∀ A ∈ (S'.tpl i).core.parts,
            ({u : V | u ∈ A ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard < w / t) := by
        intro i hi v hv
        have hv_notP : v ∉ P := fun h ↦ hv (hS'_verts ▸ Finset.mem_union_left _ h)
        have hv_notS : v ∉ S.vertexSet := fun h ↦ hv (hS'_verts ▸ Finset.mem_union_right _ h)
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · simp only [S', ↓reduceIte, Tnew]
          have hnot_filt :
              ¬ ((∃ A ∈ C.parts, s * t ^ (s - 1) ≤ (A.filter (G.Adj v)).card) ∧
                 (∃ A ∈ C.parts, w / t ≤ (A.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)).card)) := by
            intro hcond
            exact hv_notP (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_notS⟩, hcond⟩))
          by_cases h1 : ∃ A ∈ C.parts, s * t ^ (s - 1) ≤ (A.filter (G.Adj v)).card
          · right
            intro A hA
            rw [ncard_mem_and_eq_card_filter]
            by_contra hge
            push Not at hge
            exact hnot_filt ⟨h1, A, hA, hge⟩
          · left
            push Not at h1
            intro A hA
            rw [ncard_mem_and_eq_card_filter]
            exact h1 A hA
        · have hine : i ≠ idx := fun h ↦ hidx_not_mem (h ▸ hi')
          simp only [S', hine, ↓reduceIte]
          exact hmax i hi' v hv_notS
      exact ih S' hm' hmax'
    · exact ⟨S, hex⟩

/-- **Reduction to 1-nice template sequences.** Under `HypothesisA`, if `G` is a
finite induced-$H_s$-free graph with `completeEquipartiteNum G (d + 1) < t`, `1 ≤ w`, and every
1-nice `(w, t)`-template sequence in `G` has `k`-colorable support, then `G` is
`(hA.bound ((s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1)) * w) + 2 * k * t)`-colorable. -/
theorem oneNice {V : Type*} [Finite V] {G : SimpleGraph V}
    {s d t w k : ℕ} {f : Polynomial ℤ}
    (hA : HypothesisA s d f)
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (ht : completeEquipartiteNum G (d + 1) < t) (hw : 1 ≤ w)
    (h1 : ∀ S : TemplateSeq G s d w t, S.Is1Nice → S.support.Colorable k) :
    G.Colorable
      (hA.bound ((s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1)) * w) + 2 * k * t) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hd := hA.hd
  have ht1 : 1 ≤ t := by omega
  let cRest : ℕ := hA.bound ((s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1)) * w)
  by_cases hex0 : ∃ C : G.CompleteEquipartiteSubgraph d w, IsStableCore G w d C
  · obtain ⟨C₀, hC₀⟩ := hex0
    let T₀ : Template G s d w t :=
      { core := C₀
        isStable := hC₀
        verts := C₀.verts
        core_subset := Finset.Subset.refl _
        many_neighbors := fun _ hv hvnot ↦ (hvnot hv).elim
        many_nonneighbors := fun _ hv hvnot ↦ (hvnot hv).elim }
    let S₀ : TemplateSeq G s d w t :=
      { indices := ∅
        tpl := fun _ ↦ T₀
        pairwiseDisjoint := by simp
        ordered := by simp }
    obtain ⟨S, hS_no_core⟩ := exists_maximal_templateSeq_aux (by omega : 1 ≤ d) hw
      (Finset.univ \ S₀.vertexSet).card S₀ le_rfl (by simp [S₀])
    have hcol_rest : (G.induce (S.vertexSet : Set V)ᶜ).Colorable cRest := by
      by_contra hnc
      exact hS_no_core (core_in_subset hA hG ht hw hnc)
    -- Color `S.support` by decomposing `S.indices` into `2 * (t - 1) + 1` digraph-independent
    -- subsets, each inducing a 1-nice template sequence.
    let D : Digraph ℤ :=
      ⟨fun i j ↦ ∃ v ∈ (S.tpl j).verts,
        ∀ A ∈ (S.tpl i).core.parts,
          ({u : V | u ∈ A ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard < w / t⟩
    have hout : ∀ i ∈ S.indices,
        {j ∈ (S.indices : Set ℤ) | j ≠ i ∧ D.Adj i j}.ncard ≤ t - 1 := by
      intro i hi
      rw [ncard_coe_and_eq_card_filter]
      let F := S.indices.filter (fun j ↦ j ≠ i ∧ D.Adj i j)
      let Q := Finset.univ.filter (fun v ↦ v ∉ (S.tpl i).core.verts ∧
        ∀ A ∈ (S.tpl i).core.parts,
          (A.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)).card < w / t)
      have hFQ : F.card ≤ Q.card := by
        let wit : ℤ → V := fun j ↦
          if h : j ∈ F then (Finset.mem_filter.mp h).2.2.choose else
            (Classical.choice (Finset.card_pos.mp (by rw [C₀.card_verts]; nlinarith) :
              C₀.verts.Nonempty).to_subtype).1
        have hwit : ∀ j ∈ F, wit j ∈ (S.tpl j).verts ∧
            ∀ A ∈ (S.tpl i).core.parts,
              (A.filter (fun u ↦ u ≠ wit j ∧ ¬ G.Adj (wit j) u)).card < w / t := by
          intro j hj
          simp only [wit, hj, ↓reduceDIte]
          have hspec := (Finset.mem_filter.mp hj).2.2.choose_spec
          refine ⟨hspec.1, fun A hA ↦ ?_⟩
          have hlt := hspec.2 A hA
          rwa [ncard_mem_and_eq_card_filter] at hlt
        refine Finset.card_le_card_of_injOn wit ?_ ?_
        · intro j hj
          have hjF := Finset.mem_filter.mp hj
          have hjne : j ≠ i := hjF.2.1
          have hwv := hwit j hj
          have hnotC : wit j ∉ (S.tpl i).core.verts :=
            S.not_mem_coreVerts_of_ne hi hjF.1 hjne.symm hwv.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotC, hwv.2⟩
        · intro j₁ hj₁ j₂ hj₂ heq
          have hj₁S := (Finset.mem_filter.mp hj₁).1
          have hj₂S := (Finset.mem_filter.mp hj₂).1
          exact S.eq_of_mem_verts hj₁S hj₂S (hwit j₁ hj₁).1 (heq ▸ (hwit j₂ hj₂).1)
      have hQlt : Q.card < t :=
        card_few_nonneighbors_lt ht (by omega : 1 ≤ d) hw (S.tpl i).core
      change F.card ≤ t - 1
      omega
    obtain ⟨J, hJsub, _, hJcov, hJind⟩ := exists_indep_cover_of_digraph_outDegree_le hout
    have hcol_J : ∀ c, (S.restrict (hJsub c)).support.Colorable k := by
      intro c
      refine h1 (S.restrict (hJsub c)) ?_
      rw [TemplateSeq.is1Nice_iff]
      intro i hi v hv hv_not_core
      obtain ⟨j, hj, hvj⟩ := TemplateSeq.mem_vertexSet.mp hv
      simp only [TemplateSeq.restrict_indices, TemplateSeq.restrict_tpl] at hi hj hvj hv_not_core ⊢
      by_cases hji : j = i
      · subst hji
        exact (S.tpl j).many_nonneighbors v hvj hv_not_core
      · have hnotD : ¬ D.Adj i j := hJind c i hi j hj (Ne.symm hji)
        by_contra hno
        push Not at hno
        exact hnotD ⟨v, hvj, hno⟩
    have hcol_S : S.support.Colorable (2 * k * t) := by
      have hcol' := S.colorable_of_cover_restrict hJsub hJcov hcol_J
      have hle : (2 * (t - 1) + 1) * k ≤ 2 * k * t := by
        have h1' : 2 * (t - 1) + 1 ≤ 2 * t := by omega
        calc (2 * (t - 1) + 1) * k ≤ (2 * t) * k := Nat.mul_le_mul_right k h1'
          _ = 2 * k * t := by ring
      exact hcol'.mono hle
    rw [TemplateSeq.support_def] at hcol_S
    exact colorable_of_induce_compl_and_induce hcol_rest hcol_S
  · have hcol_univ : (G.induce (Set.univ : Set V)).Colorable cRest := by
      by_contra hnc
      obtain ⟨C, hC, _⟩ := core_in_subset hA hG ht hw hnc
      exact hex0 ⟨C, hC⟩
    obtain ⟨col⟩ := hcol_univ
    have hcolG : G.Colorable cRest :=
      ⟨SimpleGraph.Coloring.mk (fun v ↦ col ⟨v, Set.mem_univ v⟩)
        fun hadj ↦ col.valid hadj⟩
    exact hcolG.mono (Nat.le_add_right cRest (2 * k * t))

/-- Chromatic-number formulation of `oneNice`. -/
theorem oneNice_chromaticNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    {s d t w k : ℕ} {f : Polynomial ℤ}
    (hA : HypothesisA s d f)
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (ht : completeEquipartiteNum G (d + 1) < t) (hw : 1 ≤ w)
    (h1 : ∀ S : TemplateSeq G s d w t, S.Is1Nice → S.chromaticNumber ≤ k) :
    G.chromaticNumber ≤
      ((hA.bound ((s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1)) * w) + 2 * k * t : ℕ) :
        ℕ∞) := by
  refine SimpleGraph.chromaticNumber_le_iff_colorable.mpr (oneNice hA hG ht hw ?_)
  intro S hS
  exact (S.chromaticNumber_le_iff_colorable k).mp (h1 S hS)

end OneNice

/-! ### 2. Chromatic Bound for 8-Nice Template Sequences -/

section EightNiceBound

/-- Each individual `(w, t)`-template `T` in a finite induced-$H_s$-free graph with
`completeEquipartiteNum G (d + 1) < t` is colorable with the `colourdense_tight` bound. -/
private lemma template_colorable {V : Type*} [Finite V] {G : SimpleGraph V}
    {s d t w : ℕ} {f : Polynomial ℤ}
    (hA : HypothesisA s d f)
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (ht : completeEquipartiteNum G (d + 1) < t) (hw : 1 ≤ w)
    (T : Template G s d w t) :
    (G.induce (T.verts : Set V)).Colorable
      (s * d ^ 2 * w ^ (2 * s - 1) *
        (hA.bound t + 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s))) := by
  classical
  have hs := hA.hs
  have hd := hA.hd
  have ht1 : 1 ≤ t := by omega
  by_cases hsmall : w < s * t ^ (s - 1)
  · have hverts_eq : T.verts = T.core.verts := by
      refine Finset.Subset.antisymm ?_ T.core_subset
      intro v hv
      by_contra hvC
      obtain ⟨A, hA_part, hnbr⟩ := T.many_neighbors v hv hvC
      rw [ncard_mem_and_eq_card_filter] at hnbr
      have hle : (A.filter (G.Adj v)).card ≤ w :=
        (Finset.card_filter_le A (G.Adj v)).trans (T.core.card_mem_parts hA_part).le
      omega
    rw [hverts_eq]
    have hcol := T.isStable.colorable_verts
    have hd_le : d ≤ s * d ^ 2 * w ^ (2 * s - 1) *
        (hA.bound t + 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s)) := by
      have h1 : 1 ≤ w ^ (2 * s - 1) := Nat.one_le_pow (2 * s - 1) w hw
      have h2 : 1 ≤ hA.bound t := ht1.trans (hA.le_bound ht1)
      have h3 : 1 ≤ hA.bound t + 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s) := by omega
      have h4 : d ≤ s * d ^ 2 := by nlinarith
      have h5 : 1 ≤ w ^ (2 * s - 1) *
          (hA.bound t + 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s)) := Nat.mul_pos h1 h3
      calc d = d * 1 := (mul_one d).symm
        _ ≤ (s * d ^ 2) * (w ^ (2 * s - 1) *
              (hA.bound t + 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s))) :=
            Nat.mul_le_mul h4 h5
        _ = s * d ^ 2 * w ^ (2 * s - 1) *
              (hA.bound t + 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s)) := by ring
    exact hcol.mono hd_le
  · push Not at hsmall
    have hP_nbr : ∀ v ∈ T.verts, ∃ A ∈ T.core.parts,
        t ^ (s - 1) ≤ ({a : V | a ∈ A ∧ G.Adj v a} : Set V).ncard := by
      intro v hv
      by_cases hvC : v ∈ T.core.verts
      · obtain ⟨A₀, hA₀, hvA₀⟩ := T.core.mem_verts.mp hvC
        obtain ⟨A, hA_part, hAne, _⟩ := T.isStable.exists_other_part hd hw A₀
        refine ⟨A, hA_part, ?_⟩
        rw [ncard_mem_and_eq_card_filter]
        have hfilt : A.filter (G.Adj v) = A :=
          Finset.filter_true_of_mem fun u hu ↦
            T.core.isCompleteBetween hA₀ hA_part hAne.symm hvA₀ hu
        rw [hfilt, T.core.card_mem_parts hA_part]
        nlinarith [Nat.one_le_pow (s - 1) t ht1]
      · obtain ⟨A, hA_part, hnbr⟩ := T.many_neighbors v hv hvC
        exact ⟨A, hA_part, by nlinarith⟩
    exact colourdense_tight hA hG ht hw T.isStable hP_nbr

/-- **Chromatic bound for 8-nice template sequences.** Under `HypothesisA`,
every 8-nice `(w, t)`-template sequence in a finite induced-$H_s$-free graph with
`completeEquipartiteNum G (d + 1) < t` (`1 ≤ w`) has
`(3 * s * d ^ (3 * s + 2) * w ^ (2 * s - 1) * t ^ (3 * s) * (hA.bound t + 2 ^ (s ^ (2 * d + 2)) *
t ^ (d * s + s ^ 2 + s)))`-colorable support. -/
theorem eightNiceBound {V : Type*} [Finite V] {G : SimpleGraph V}
    {s d t w : ℕ} {f : Polynomial ℤ}
    (hA : HypothesisA s d f)
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (ht : completeEquipartiteNum G (d + 1) < t) (hw : 1 ≤ w)
    {S : TemplateSeq G s d w t} (h8 : S.Is8Nice) :
    S.support.Colorable
      (3 * s * d ^ (3 * s + 2) * w ^ (2 * s - 1) * t ^ (3 * s) *
        (hA.bound t + 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s))) := by
  classical
  let c₁ : ℕ := s * d ^ 2 * w ^ (2 * s - 1) *
    (hA.bound t + 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s))
  let c₂ : ℕ := 3 * (d * t) ^ (3 * s)
  let U := (S.vertexSet : Set V)
  let G₁ : SimpleGraph U :=
    { Adj := fun u v ↦ G.Adj u.1 v.1 ∧
        ∃ i ∈ S.indices, u.1 ∈ (S.tpl i).verts ∧ v.1 ∈ (S.tpl i).verts
      symm := ⟨fun _ _ ⟨hadj, i, hi, hu, hv⟩ ↦ ⟨hadj.symm, i, hi, hv, hu⟩⟩
      loopless := ⟨fun u ⟨hadj, _⟩ ↦ G.loopless.irrefl u.1 hadj⟩ }
  let G₂ : SimpleGraph U :=
    { Adj := fun u v ↦ G.Adj u.1 v.1 ∧
        ∀ i ∈ S.indices, ¬ (u.1 ∈ (S.tpl i).verts ∧ v.1 ∈ (S.tpl i).verts)
      symm := ⟨fun _ _ ⟨hadj, hno⟩ ↦ ⟨hadj.symm, fun i hi ⟨hv, hu⟩ ↦ hno i hi ⟨hu, hv⟩⟩⟩
      loopless := ⟨fun u ⟨hadj, _⟩ ↦ G.loopless.irrefl u.1 hadj⟩ }
  have hsup : S.support ≤ G₁ ⊔ G₂ := by
    intro u v hadj
    rw [TemplateSeq.support_def] at hadj
    by_cases hsame : ∃ i ∈ S.indices, u.1 ∈ (S.tpl i).verts ∧ v.1 ∈ (S.tpl i).verts
    · exact Or.inl ⟨hadj, hsame⟩
    · push Not at hsame
      exact Or.inr ⟨hadj, fun i hi ⟨hu, hv⟩ ↦ hsame i hi hu hv⟩
  have hcol₁ : G₁.Colorable c₁ := by
    have htpl : ∀ i : ℤ, (G.induce ((S.tpl i).verts : Set V)).Colorable c₁ := fun i ↦
      template_colorable hA hG ht hw (S.tpl i)
    let col_i : ∀ i : ℤ, (G.induce ((S.tpl i).verts : Set V)).Coloring (Fin c₁) :=
      fun i ↦ Classical.choice (htpl i)
    let idxOf : U → ℤ := fun u ↦ (TemplateSeq.mem_vertexSet.mp u.2).choose
    have hidxOf_mem : ∀ u : U, idxOf u ∈ S.indices :=
      fun u ↦ (TemplateSeq.mem_vertexSet.mp u.2).choose_spec.1
    have hidxOf_verts : ∀ u : U, u.1 ∈ (S.tpl (idxOf u)).verts :=
      fun u ↦ (TemplateSeq.mem_vertexSet.mp u.2).choose_spec.2
    refine ⟨SimpleGraph.Coloring.mk
      (fun u ↦ col_i (idxOf u) ⟨u.1, hidxOf_verts u⟩) fun {u v} hadj heq ↦ ?_⟩
    obtain ⟨hGadj, j, hj, huj, hvj⟩ := hadj
    have hiu : idxOf u = j := S.eq_of_mem_verts (hidxOf_mem u) hj (hidxOf_verts u) huj
    have hiv : idxOf v = j := S.eq_of_mem_verts (hidxOf_mem v) hj (hidxOf_verts v) hvj
    have hcol_u : col_i (idxOf u) ⟨u.1, hidxOf_verts u⟩ = col_i j ⟨u.1, huj⟩ := by
      cases hiu; rfl
    have hcol_v : col_i (idxOf v) ⟨v.1, hidxOf_verts v⟩ = col_i j ⟨v.1, hvj⟩ := by
      cases hiv; rfl
    have hadj_j : (G.induce ((S.tpl j).verts : Set V)).Adj ⟨u.1, huj⟩ ⟨v.1, hvj⟩ := hGadj
    exact (col_i j).valid hadj_j (hcol_u.symm.trans (heq.trans hcol_v))
  have hcol₂ : G₂.Colorable c₂ := by
    refine SimpleGraph.colorable_of_forall_natCard_neighborSet_lt fun u ↦ ?_
    obtain ⟨i, hi, hui⟩ := TemplateSeq.mem_vertexSet.mp u.2
    let nbrs : Finset V := (S.vertexSet \ (S.tpl i).verts).filter (G.Adj u.1)
    have hle : Nat.card (G₂.neighborSet u) ≤ nbrs.card := by
      have hinj : Function.Injective (fun v : G₂.neighborSet u ↦
          (⟨v.1.1, by
            have hvadj : G₂.Adj u v.1 := v.2
            refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨v.1.2, ?_⟩, hvadj.1⟩
            intro hvi
            exact hvadj.2 i hi ⟨hui, hvi⟩⟩ : {x // x ∈ nbrs})) := by
        intro v₁ v₂ h
        have hv_eq : v₁.1.1 = v₂.1.1 := by simpa only [Subtype.mk.injEq] using h
        exact Subtype.ext (Subtype.ext hv_eq)
      have hcard := Nat.card_le_card_of_injective _ hinj
      simpa [Nat.card_coe_set_eq] using hcard
    have hnbrs_eq : ({x : V | x ∈ S.vertexSet ∧ x ∉ (S.tpl i).verts ∧ G.Adj u.1 x} : Set V) =
        (nbrs : Set V) := by
      ext x
      simp [nbrs, and_assoc]
    have h8u := ((TemplateSeq.is8Nice_iff S).mp h8).2 i hi u.1 hui
    rw [hnbrs_eq, Set.ncard_coe_finset] at h8u
    exact lt_of_le_of_lt hle h8u
  have hmul : c₁ * c₂ =
      3 * s * d ^ (3 * s + 2) * w ^ (2 * s - 1) * t ^ (3 * s) *
        (hA.bound t + 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s)) := by
    dsimp [c₁, c₂]
    ring
  exact hmul ▸ (colorable_sup hcol₁ hcol₂).mono_left hsup

/-- Chromatic-number formulation of `eightNiceBound`. -/
theorem eightNiceBound_chromaticNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    {s d t w : ℕ} {f : Polynomial ℤ}
    (hA : HypothesisA s d f)
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (ht : completeEquipartiteNum G (d + 1) < t) (hw : 1 ≤ w)
    {S : TemplateSeq G s d w t} (h8 : S.Is8Nice) :
    S.chromaticNumber ≤
      ((3 * s * d ^ (3 * s + 2) * w ^ (2 * s - 1) * t ^ (3 * s) *
        (hA.bound t + 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s)) : ℕ) : ℕ∞) :=
  (S.chromaticNumber_le_iff_colorable _).mpr (eightNiceBound hA hG ht hw h8)

end EightNiceBound

end Papers.arxiv_2202_05557
