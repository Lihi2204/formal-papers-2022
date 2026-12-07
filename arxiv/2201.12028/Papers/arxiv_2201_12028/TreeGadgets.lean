module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Zhou, Xuding Zhu, "Multiple
   DP-coloring of planar graphs without 3-cycles and normally adjacent 4-cycles",
   arXiv:2201.12028v1, https://arxiv.org/abs/2201.12028, DOI:
   https://doi.org/10.1007/s00373-022-02575-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12028.StronglyExtendable
public import Mathlib.Data.Fin.VecNotation

/-!
# Reusable Cover-Reduction Helpers and Tree-Like Gadgets (Lemma 3.6, Corollaries 3.7–3.8)

Formalization of reusable DP-cover reduction lemmas (deleting a `0`-target vertex, pre-coloring
colors avoiding neighbors of designated vertices, deleting an edge while removing cross-matched
colors, and coloring an induced subset first) together with Lemma 3.6,
Corollary 3.7, and Corollary 3.8 of Zhou–Zhu,
proved in unified `(a, b)` (`7 * b ≤ 2 * a`) and `(7 * m, 2 * m)` forms under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2201_12028.isMultiDpColorable_of_target_zero`: deleting a vertex with `g u = 0`.
* `Papers.arxiv_2201_12028.isMultiDpColorable_of_choose_avoid_finset`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_of_choose_avoid_nbr`: pre-coloring a vertex `u`
  with `s` colors avoiding neighbors of a finset `W` (or single neighbor `w`).
* `Papers.arxiv_2201_12028.isMultiDpColorable_of_deleteEdge_avoid`: deleting an edge `s(u, w)`
  while removing colors in `ℋ.list u` matched to `ℋ.list w`.
* `Papers.arxiv_2201_12028.isMultiDpColorable_of_color_subset`: coloring an induced subgraph `S`
  first and reducing neighbor list sizes on `Sᶜ`.
* `Papers.arxiv_2201_12028.lem4p1Graph`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_lem4p1`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_lem4p1_3m`: Lemma 3.6.
* `Papers.arxiv_2201_12028.cor4p3pLeftGraph`,
  `Papers.arxiv_2201_12028.cor4p3pRightGraph`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_cor4p3pLeft`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_cor4p3pRight`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_cor4p3pLeft_3m`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_cor4p3pRight_3m`: Corollary 3.7.
* `Papers.arxiv_2201_12028.cor4p3p3pLeftGraph`,
  `Papers.arxiv_2201_12028.cor4p3p3pRightGraph`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_cor4p3p3pLeft`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_cor4p3p3pRight`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_cor4p3p3pLeft_3m`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_cor4p3p3pRight_3m`: Corollary 3.8.

## Source correspondence

Corresponds to `2021-10-16.tex`:
* Lemma 3.6: lines 595–603 and `4p1.png`.
* Corollary 3.7: lines 611–620 and `4p3p.png`.
* Corollary 3.8: lines 627–645 and `4p3p3p.png`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph

/-! ### Reusable Cover-Reduction Helpers -/

section CoverReductionHelpers

private lemma card_matched_filter_le {V C : Type*} {G : SimpleGraph V}
    (ℋ : DpCover G C) {u v : V} (huv : G.Adj u v)
    {A B : Finset C} (hA : A ⊆ ℋ.list u) (hB : B ⊆ ℋ.list v) :
    (by classical exact (B.filter fun y ↦ ∃ x ∈ A, ℋ.graph.Adj x y).card) ≤ A.card := by
  classical
  refine Finset.card_le_card_of_injOn
    (fun y ↦ if hy : ∃ x ∈ A, ℋ.graph.Adj x y then hy.choose else y) ?_ ?_
  · intro y hy
    have hex : ∃ x ∈ A, ℋ.graph.Adj x y := (Finset.mem_filter.mp hy).2
    simpa [hex] using hex.choose_spec.1
  · intro y₁ hy₁ y₂ hy₂ heq
    have h₁ := Finset.mem_filter.mp hy₁
    have h₂ := Finset.mem_filter.mp hy₂
    simp only [h₁.2, h₂.2, ↓reduceDIte] at heq
    exact ℋ.matching_between huv (hA h₁.2.choose_spec.1) (hB h₁.1) (hB h₂.1)
      h₁.2.choose_spec.2 (heq ▸ h₂.2.choose_spec.2)

private lemma card_subcover_eq_of_forall_notMem {V C : Type*} {G : SimpleGraph V}
    (ℋ : DpCover G C) (K : Set C) {v : V} (hv : ∀ y ∈ ℋ.list v, y ∉ K) :
    ((ℋ.subcover K).list v).card = (ℋ.list v).card :=
  Finset.card_bij (fun y _ ↦ y.1) (fun _ hy ↦ DpCover.mem_subcover_list_iff.mp hy)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun c hc ↦ ⟨⟨c, hv c hc⟩, DpCover.mem_subcover_list_iff.mpr hc, rfl⟩)

/-- Deleting a vertex `u` with target multiplicity `g u = 0` preserves `(f, g)`-DP-colorability.
-/
theorem isMultiDpColorable_of_target_zero {V : Type*} [Finite V] {G : SimpleGraph V}
    {u : V} {f g : V → ℕ} (hgu : g u = 0)
    (hInd : (G.induce ({u}ᶜ : Set V)).IsMultiDpColorable (fun v ↦ f v.1) (fun v ↦ g v.1)) :
    G.IsMultiDpColorable f g := by
  classical
  intro C ℋ hf
  obtain ⟨ψ, hψ⟩ := DpCover.isColorable_iff_exists_isVertexColoring.mp
    (hInd (ℋ.induce ({u}ᶜ : Set V)) (hf.induce ({u}ᶜ : Set V)))
  let φ : V → Finset C := fun v ↦
    if hv : v = u then ∅ else (ψ ⟨v, hv⟩).map ⟨Subtype.val, Subtype.val_injective⟩
  refine DpCover.IsVertexColoring.toIsColorable (φ := φ) ⟨fun v ↦ ?_, fun v ↦ ?_, ?_⟩
  · by_cases hv : v = u
    · simp [φ, hv]
    · simp only [φ, hv, ↓reduceDIte]
      intro c hc
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hc
      exact DpCover.mem_induce_list_iff.mp (hψ.1 ⟨v, hv⟩ hy)
  · by_cases hv : v = u
    · simp [φ, hv, hgu]
    · simp [φ, hv, hψ.2.1 ⟨v, hv⟩]
  · intro a b hab x hx y hy
    by_cases ha : a = u
    · simp [φ, ha] at hx
    · by_cases hb : b = u
      · simp [φ, hb] at hy
      · simp only [φ, ha, hb, ↓reduceDIte, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
        obtain ⟨x', hx', rfl⟩ := hx
        obtain ⟨y', hy', rfl⟩ := hy
        exact hψ.2.2 (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hab x' hx' y' hy'

/-- Pre-coloring `u` with an `s`-subset of `ℋ.list u` avoiding `ℋ.graph`-neighbors of `ℋ.list w`
for all `w ∈ W` reduces `(f, g)`-DP-colorability of `G` to `(f', g')`-DP-colorability of `G`,
leaving `f w` unchanged for `w ∈ W` and dropping `g u`, `f u`, and `f v` (`v ∉ W, G.Adj u v`) by
`s`. -/
theorem isMultiDpColorable_of_choose_avoid_finset {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {W : Finset V} (huW : u ∉ W)
    {s : ℕ} {f g f' g' : V → ℕ} (hs_g : s ≤ g u) (hs_f : s ≤ f u - ∑ w ∈ W, f w)
    (hf' : ∀ v : V, f' v ≤
      if v = u then f u - s else if v ∉ W ∧ G.Adj u v then f v - s else f v)
    (hg' : ∀ v : V, (if v = u then g u - s else g v) ≤ g' v)
    (hred : G.IsMultiDpColorable f' g') :
    G.IsMultiDpColorable f g := by
  classical
  have := Fintype.ofFinite V
  intro C ℋ hf
  let B : V → Finset C := fun w ↦ (ℋ.list u).filter fun x ↦ ∃ y ∈ ℋ.list w, ℋ.graph.Adj x y
  have hB_le : ∀ w ∈ W, (B w).card ≤ f w := fun w hw ↦ by
    by_cases hadj : G.Adj u w
    · have hcard := card_matched_filter_le ℋ hadj.symm (Finset.Subset.rfl : ℋ.list w ⊆ ℋ.list w)
        (Finset.Subset.rfl : ℋ.list u ⊆ ℋ.list u)
      have hEq : (ℋ.list u).filter (fun x ↦ ∃ y ∈ ℋ.list w, ℋ.graph.Adj y x) = B w := by
        ext x; simp [B, SimpleGraph.adj_comm]
      rw [hEq, hf w] at hcard; exact hcard
    · have hEmpty : B w = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
        obtain ⟨hxu, y, hyw, hxy⟩ := Finset.mem_filter.mp hx
        rcases ℋ.adj_imp hxy hxu hyw with rfl | hG
        · exact huW hw
        · exact hadj hG
      rw [hEmpty, Finset.card_empty]; exact Nat.zero_le _
  let blocked := W.biUnion B
  have hblocked_le : blocked.card ≤ ∑ w ∈ W, f w :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum hB_le)
  have hunblocked_ge : s ≤ (ℋ.list u \ blocked).card := by
    have h1 := Finset.card_le_card_sdiff_add_card (s := ℋ.list u) (t := blocked)
    rw [hf u] at h1; omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hunblocked_ge
  have hS_list : S ⊆ ℋ.list u := hS_sub.trans Finset.sdiff_subset
  let A : V → Finset C := fun v ↦ if v = u then S else ∅
  have hA_sub : ∀ v, A v ⊆ ℋ.list v := fun v ↦ by
    dsimp only [A]; split_ifs with hv
    · exact hv ▸ hS_list
    · exact Finset.empty_subset _
  let K := crossBlockSet ℋ A
  let ℋ' := ℋ.subcover K
  have hlist_ge : ∀ v : V, f' v ≤ (ℋ'.list v).card := by
    intro v
    refine (hf' v).trans ?_
    by_cases hvu : v = u
    · subst v
      simp only [↓reduceIte]
      have hcard := card_subcover_crossBlockSet_on_ge ℋ A hA_sub ({u} : Set V)
        (fun w hw ↦ by simp [A, show w ≠ u from hw]) u
      rw [hf u] at hcard
      have hsum0 : ∑ w ∈ (G.neighborFinset u).filter (· ∈ ({u} : Set V)), (A w).card = 0 := by
        have hEmp : (G.neighborFinset u).filter (· ∈ ({u} : Set V)) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun w hw ↦ by
            obtain ⟨hadj, hwu⟩ := Finset.mem_filter.mp hw
            rw [Set.mem_singleton_iff] at hwu
            exact G.loopless.irrefl u (hwu ▸ (mem_neighborFinset G u w).mp hadj)
        rw [hEmp, Finset.sum_empty]
      simp only [Set.mem_singleton_iff] at hsum0
      simpa [A, hsum0, hS_card] using hcard
    · simp only [hvu, ↓reduceIte]
      by_cases hcond : v ∉ W ∧ G.Adj u v
      · simp only [hcond]
        have hcard := card_subcover_crossBlockSet_on_ge ℋ A hA_sub ({u} : Set V)
          (fun w hw ↦ by simp [A, show w ≠ u from hw]) v
        rw [hf v] at hcard
        have hsum_le : ∑ w ∈ (G.neighborFinset v).filter (· ∈ ({u} : Set V)), (A w).card ≤ s := by
          have hsub : (G.neighborFinset v).filter (· ∈ ({u} : Set V)) ⊆ {u} := fun w hw ↦
            Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp (Finset.mem_filter.mp hw).2)
          refine (Finset.sum_le_sum_of_subset hsub).trans ?_
          simp [A, hS_card]
        have hv_not : v ∉ ({u} : Set V) := hvu
        simp only [hv_not, ↓reduceIte, zero_add] at hcard
        exact (Nat.sub_le_sub_left hsum_le (f v)).trans hcard
      · simp only [hcond, ↓reduceIte]
        rw [← hf v]
        refine le_of_eq (card_subcover_eq_of_forall_notMem ℋ K fun y hy hyK ↦ ?_).symm
        have hpart : ℋ.partOf y = v := DpCover.partOf_eq_iff.mpr hy
        rcases mem_crossBlockSet_iff.mp hyK with hyA | ⟨w, _, x, hxA, hxy⟩
        · simp [A, hpart, hvu] at hyA
        · by_cases hwu : w = u
          · subst hwu
            have hxS : x ∈ S := by simpa [A] using hxA
            have hx_not : x ∉ blocked := (Finset.mem_sdiff.mp (hS_sub hxS)).2
            rcases ℋ.adj_imp hxy (hS_list hxS) hy with rfl | hG
            · exact hvu rfl
            · exact hcond ⟨fun hvW ↦ hx_not (Finset.mem_biUnion.mpr
                ⟨v, hvW, Finset.mem_filter.mpr ⟨hS_list hxS, y, hy, hxy⟩⟩), hG⟩
          · simp [A, hwu] at hxA
  let g₀ : V → ℕ := fun v ↦ if v = u then g u - s else g v
  have hred1 : G.IsMultiDpColorable f' g₀ := IsMultiDpColorable.mono_right hg' hred
  have hred2 : G.IsMultiDpColorable (fun v ↦ (ℋ'.list v).card) g₀ :=
    IsMultiDpColorable.mono_left hlist_ge hred1
  have hcol' : ℋ'.IsColorable g₀ := hred2 ℋ' (fun _ ↦ rfl)
  obtain ⟨ψ', hψ'⟩ := DpCover.isColorable_iff_exists_isVertexColoring.mp hcol'
  let lift : V → Finset C := fun v ↦ (ψ' v).map ⟨Subtype.val, Subtype.val_injective⟩
  let φ : V → Finset C := fun v ↦ A v ∪ lift v
  have hdisj : ∀ v, Disjoint (A v) (lift v) := fun v ↦ Finset.disjoint_left.mpr fun c hcA hcl ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hcl
    exact y.2 (mem_crossBlockSet_iff.mpr
      (Or.inl ((DpCover.partOf_eq_iff.mpr (hA_sub v hcA)) ▸ hcA)))
  have hpart_mem : ∀ {w y'}, y' ∈ ψ' w → ℋ.partOf y'.1 = w := fun hy' ↦
    DpCover.partOf_eq_iff.mpr (DpCover.mem_subcover_list_iff.mp (hψ'.1 _ hy'))
  refine DpCover.IsVertexColoring.toIsColorable (φ := φ)
    (DpCover.isVertexColoring_iff.mpr ⟨fun v ↦ Finset.union_subset (hA_sub v) fun c hc ↦ ?_,
      fun v ↦ ?_, fun a b hab x hx y hy ↦ ?_⟩)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hc
    exact DpCover.mem_subcover_list_iff.mp (hψ'.1 v hy)
  · rw [Finset.card_union_of_disjoint (hdisj v)]
    simp only [lift, Finset.card_map, hψ'.2.1 v]
    by_cases hvu : v = u
    · subst hvu; simp [A, g₀, hS_card, Nat.add_sub_cancel' hs_g]
    · simp [A, g₀, hvu]
  · rcases Finset.mem_union.mp hx with hxA | hxL <;> rcases Finset.mem_union.mp hy with hyA | hyL
    · have hau : a = u := by_contra fun h ↦ by simp [A, h] at hxA
      have hbu : b = u := by_contra fun h ↦ by simp [A, h] at hyA
      exact absurd (hau.trans hbu.symm) hab.ne
    · obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hyL
      exact fun hxy ↦ y'.2 (mem_crossBlockSet_iff.mpr (Or.inr
        ⟨a, hpart_mem hy' ▸ hab.ne.symm, x, hxA, hxy⟩))
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hxL
      exact fun hxy ↦ x'.2 (mem_crossBlockSet_iff.mpr (Or.inr
        ⟨b, hpart_mem hx' ▸ hab.ne, y, hyA, hxy.symm⟩))
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hxL
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hyL
      exact hψ'.2.2 hab x' hx' y' hy'

/-- Pre-coloring `u` with an `s`-subset of `ℋ.list u` avoiding `ℋ.graph`-neighbors of `ℋ.list w`
reduces `(f, g)`-DP-colorability of `G` to `(f', g')`-DP-colorability of `G`, leaving `f w`
unchanged and dropping `g u`, `f u`, and `f v` (`v ≠ w, G.Adj u v`) by `s`. -/
theorem isMultiDpColorable_of_choose_avoid_nbr {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} (huw : u ≠ w)
    {s : ℕ} {f g f' g' : V → ℕ} (hs_g : s ≤ g u) (hs_f : s ≤ f u - f w)
    (hf' : ∀ v : V, f' v ≤
      if v = u then f u - s else if v ≠ w ∧ G.Adj u v then f v - s else f v)
    (hg' : ∀ v : V, (if v = u then g u - s else g v) ≤ g' v)
    (hred : G.IsMultiDpColorable f' g') :
    G.IsMultiDpColorable f g :=
  isMultiDpColorable_of_choose_avoid_finset (W := {w}) (Finset.notMem_singleton.mpr huw)
    hs_g (by simpa using hs_f) (fun v ↦ by simpa using hf' v) hg' hred

/-- Deleting an edge `s(u, w)` while removing from `ℋ.list u` all colors matched to `ℋ.list w`
reduces `(f, g)`-DP-colorability of `G` to `(f', g)`-DP-colorability of `G.deleteEdges {s(u, w)}`
whenever `f' u ≤ f u - f w` and `f' v ≤ f v` for `v ≠ u`. -/
theorem isMultiDpColorable_of_deleteEdge_avoid {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u w : V} (huw : u ≠ w) {f f' g : V → ℕ}
    (hf' : ∀ v : V, f' v ≤ if v = u then f u - f w else f v)
    (hdel : (G.deleteEdges {s(u, w)}).IsMultiDpColorable f' g) :
    G.IsMultiDpColorable f g := by
  classical
  intro C ℋ hf
  let K : Set C := {c : C | c ∈ ℋ.list u ∧ ∃ x ∈ ℋ.list w, ℋ.graph.Adj x c}
  let ℋ' := (ℋ.deleteEdges {s(u, w)}).subcover K
  have hlist_ge : ∀ v : V, f' v ≤ (ℋ'.list v).card := by
    intro v
    refine (hf' v).trans ?_
    by_cases hvu : v = u
    · subst v
      simp only [↓reduceIte]
      let M : Finset C := (ℋ.list u).filter fun c ↦ ∃ x ∈ ℋ.list w, ℋ.graph.Adj x c
      have hM_le : M.card ≤ f w := by
        by_cases hadj : G.Adj w u
        · simpa [M, hf w] using card_matched_filter_le ℋ hadj
            (Finset.Subset.rfl : ℋ.list w ⊆ ℋ.list w) (Finset.Subset.rfl : ℋ.list u ⊆ ℋ.list u)
        · have hEmpty : M = ∅ := Finset.eq_empty_of_forall_notMem fun c hc ↦ by
            obtain ⟨hcu, x, hxw, hxc⟩ := Finset.mem_filter.mp hc
            rcases ℋ.adj_imp hxc hxw hcu with rfl | hG
            · exact huw rfl
            · exact hadj hG
          rw [hEmpty, Finset.card_empty]; exact Nat.zero_le _
      have hbij : (ℋ'.list u).card = ((ℋ.list u) \ M).card :=
        Finset.card_bij (fun y _ ↦ y.1)
          (fun y hy ↦ by
            have hyu := DpCover.mem_subcover_list_iff.mp hy
            exact Finset.mem_sdiff.mpr ⟨hyu, fun hyM ↦ y.2 ⟨hyu, (Finset.mem_filter.mp hyM).2⟩⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun c hc ↦ by
            obtain ⟨hcu, hcM⟩ := Finset.mem_sdiff.mp hc
            exact ⟨⟨c, fun ⟨_, hex⟩ ↦ hcM (Finset.mem_filter.mpr ⟨hcu, hex⟩)⟩,
              DpCover.mem_subcover_list_iff.mpr hcu, rfl⟩)
      rw [hbij, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hf u]
      exact Nat.sub_le_sub_left hM_le (f u)
    · simp only [hvu, ↓reduceIte, ← hf v]
      exact le_of_eq (card_subcover_eq_of_forall_notMem (ℋ.deleteEdges {s(u, w)}) K
        fun y hy hyK ↦ Finset.disjoint_left.mp (ℋ.pairwise_disjoint hvu) hy hyK.1).symm
  obtain ⟨S', hS'⟩ := (hdel.mono_left hlist_ge) ℋ' (fun _ ↦ rfl)
  rw [DpCover.isColoring_iff] at hS'
  let S : Finset C := S'.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨S, DpCover.isColoring_iff.mpr ⟨fun x hx y hy hxy ↦ ?_, fun v ↦ ?_⟩⟩
  · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    by_contra hnot
    have hpart_ne : ℋ.partOf x'.1 ≠ ℋ.partOf y'.1 := fun heq ↦
      hnot ⟨ℋ.partOf x'.1, ℋ.mem_list_partOf _, heq ▸ ℋ.mem_list_partOf _⟩
    have hnadj' : ¬ ℋ'.graph.Adj x' y' := fun hadj' ↦ by
      obtain ⟨v, hxv, hyv⟩ := hS'.1 x' hx' y' hy' hadj'
      exact hpart_ne ((DpCover.partOf_eq_iff.mpr (DpCover.mem_subcover_list_iff.mp hxv)).trans
        (DpCover.partOf_eq_iff.mpr (DpCover.mem_subcover_list_iff.mp hyv)).symm)
    rw [DpCover.subcover_adj, DpCover.deleteEdges_adj_iff] at hnadj'
    push Not at hnadj'
    obtain ⟨a, b, hxa, hyb, hab, he⟩ := hnadj' hxy
    rw [Set.mem_singleton_iff] at he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact x'.2 ⟨hxa, y'.1, hyb, hxy.symm⟩
    · exact y'.2 ⟨hyb, x'.1, hxa, hxy⟩
  · have hEq : S ∩ ℋ.list v =
        (S' ∩ ℋ'.list v).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext c
      simp only [S, Finset.mem_inter, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hav⟩
        exact ⟨a, ⟨ha, DpCover.mem_subcover_list_iff.mpr (by simpa [ℋ'] using hav)⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hav⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, by simpa [ℋ'] using DpCover.mem_subcover_list_iff.mp hav⟩
    rw [hEq, Finset.card_map, hS'.2 v]

/-- Coloring an induced subgraph `G[S]` first and subtracting neighbor target sizes on `S` from
the lists on `Sᶜ` reduces `(f, g)`-DP-colorability of `G` to `G[S]` and `G[Sᶜ]`. -/
theorem isMultiDpColorable_of_color_subset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)] {f g : V → ℕ} {f' : ↥Sᶜ → ℕ}
    (hf' : ∀ v : ↥Sᶜ, f' v ≤ f v.1 - ∑ u ∈ (G.neighborFinset v.1).filter (· ∈ S), g u)
    (hS : (G.induce S).IsMultiDpColorable (fun u ↦ f u.1) (fun u ↦ g u.1))
    (hSc : (G.induce Sᶜ).IsMultiDpColorable f' (fun u ↦ g u.1)) :
    G.IsMultiDpColorable f g := by
  classical
  intro C ℋ hf
  obtain ⟨ψS, hψS⟩ := DpCover.isColorable_iff_exists_isVertexColoring.mp
    (hS (ℋ.induce S) (hf.induce S))
  let A := ofInduceColoring ℋ S ψS
  have hA : IsPartialColoring ℋ S g A := IsPartialColoring.of_induce_isVertexColoring hψS
  let ℋ' := (ℋ.subcover (crossBlockSet ℋ A)).induce Sᶜ
  have hlist_ge : ∀ v : ↥Sᶜ, f' v ≤ (ℋ'.list v).card := fun v ↦ by
    refine (hf' v).trans ?_
    rw [DpCover.card_induce_list]
    have hcard := card_subcover_crossBlockSet_on_ge ℋ A hA.subset S
      (fun w hw ↦ hA.eq_empty_of_notMem hw) v.1
    have hv_not : v.1 ∉ S := v.2
    have hsum : ∑ u ∈ (G.neighborFinset v.1).filter (· ∈ S), (A u).card =
        ∑ u ∈ (G.neighborFinset v.1).filter (· ∈ S), g u :=
      Finset.sum_congr rfl fun u hu ↦ hA.card_eq (Finset.mem_filter.mp hu).2
    simpa only [hf v.1, hv_not, ↓reduceIte, zero_add, hsum] using hcard
  obtain ⟨ψSc, hψSc⟩ := DpCover.isColorable_iff_exists_isVertexColoring.mp
    ((hSc.mono_left hlist_ge) ℋ' (fun _ ↦ rfl))
  exact (isVertexColoring_of_subcover_crossBlockSet_induce (Set.union_compl_self S)
    disjoint_compl_right hA.subset (fun w hw ↦ hA.eq_empty_of_notMem hw)
    (fun w hw ↦ hA.card_eq hw) (fun u v hu hv huv x hx y hy ↦ hA.not_adj hu hv huv hx hy)
    hψSc).toIsColorable

end CoverReductionHelpers

/-! ### Lemma 3.6: Five-Vertex Gadget (`lem-4p+1`) -/

section Lemma36

/-- Five-vertex graph from Figure 2, with edges `0–1, 1–2, 2–3, 2–4`. -/
def lem4p1Graph : SimpleGraph (Fin 5) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(2, 4)
  symm := ⟨fun u v h ↦ by rw [Sym2.eq_swap (a := v) (b := u)]; exact h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

@[simp] theorem lem4p1Graph_adj (u v : Fin 5) :
    lem4p1Graph.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(2, 4) :=
  Iff.rfl

instance instDecidableRelLem4p1GraphAdj : DecidableRel lem4p1Graph.Adj :=
  fun u v ↦ decidable_of_iff _ (lem4p1Graph_adj u v).symm

/-- Lemma 3.6, unified `(a, b)` form: for `7 * b ≤ 2 * a`, `lem4p1Graph` is
`(![a - 2 * b, a - b, 2 * b, a - 2 * b, b], ![b, b, b, b, (b + 1) / 2])`-DP-colorable. -/
theorem isMultiDpColorable_lem4p1 {a b : ℕ} (hab : 7 * b ≤ 2 * a) :
    lem4p1Graph.IsMultiDpColorable
      ![a - 2 * b, a - b, 2 * b, a - 2 * b, b]
      ![b, b, b, b, (b + 1) / 2] := by
  classical
  let f : Fin 5 → ℕ := ![a - 2 * b, a - b, 2 * b, a - 2 * b, b]
  let g : Fin 5 → ℕ := ![b, b, b, b, (b + 1) / 2]
  let k : ℕ := (b + 1) / 2
  intro C ℋ hcov
  refine (isMultiDpColorable_of_threePath_reduce (G := lem4p1Graph)
    (v₁ := 3) (v₂ := 2) (v₃ := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (k := k)
    (f := f) (g := g) (by simp [g]; omega) (by simp [g, k])
    (fun v ↦ by fin_cases v <;> simp [f, g] <;> omega) (by simp [f, k]; omega) ?_) ℋ hcov
  let f₁ := threePathReduceListSize lem4p1Graph 3 2 4 k f
  let g₁ := threePathReduceTargetSize 3 4 k g
  have hg4 : g₁ 4 = 0 := by simp [g₁, g, k]
  intro C₁ ℋ₁ hcov₁
  refine (isMultiDpColorable_of_target_zero (G := lem4p1Graph) (f := f₁) (g := g₁)
    (u := 4) hg4 ?_) ℋ₁ hcov₁
  let G₁ := lem4p1Graph.induce ({4}ᶜ : Set (Fin 5))
  let v₀ : ({4}ᶜ : Set (Fin 5)) := ⟨0, by decide⟩
  let v₁ : ({4}ᶜ : Set (Fin 5)) := ⟨1, by decide⟩
  let v₂ : ({4}ᶜ : Set (Fin 5)) := ⟨2, by decide⟩
  let v₃ : ({4}ᶜ : Set (Fin 5)) := ⟨3, by decide⟩
  let X : Set ({4}ᶜ : Set (Fin 5)) := {v₂}
  let V₁ : Set ({4}ᶜ : Set (Fin 5)) := {v₀, v₁, v₂}
  let V₂ : Set ({4}ᶜ : Set (Fin 5)) := {v₂, v₃}
  let h : ({4}ᶜ : Set (Fin 5)) → ℕ := fun u ↦ if u.1 = 0 ∨ u.1 = 2 then b / 2 else 0
  have hsep : IsCutSeparation G₁ X V₁ V₂ := by
    refine IsCutSeparation.of_not_adj_sdiff ?_ ?_ fun u v hu hv hadj ↦ ?_
    · ext x; rcases x with ⟨x, hx⟩; fin_cases x <;> simp [V₁, V₂, v₀, v₁, v₂, v₃] at hx ⊢
    · ext x; rcases x with ⟨x, hx⟩; fin_cases x <;> simp [X, V₁, V₂, v₀, v₁, v₂, v₃] at hx ⊢
    · rcases hu with ⟨hu₁, huX⟩; rcases hv with ⟨hv₂, hvX⟩
      rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
      fin_cases u <;> fin_cases v <;>
        simp [X, V₁, V₂, v₀, v₁, v₂, v₃] at hu hu₁ huX hv hv₂ hvX <;>
        exact absurd hadj (by simp [G₁])
  have hf₁0 : f₁ 0 = a - 2 * b := by simp [f₁, f, threePathReduceListSize_def, lem4p1Graph_adj]
  have hf₁1 : f₁ 1 = a - b := by simp [f₁, f, threePathReduceListSize_def, lem4p1Graph_adj]
  have hf₁2 : f₁ 2 = 2 * b - k := by simp [f₁, f]
  have hf₁3 : f₁ 3 = a - 2 * b - k := by
    dsimp only [f₁]
    rw [threePathReduceListSize_left (by decide) (by decide) (by decide)]
    simp [f]
  have hg₁0 : g₁ 0 = b := by simp [g₁, g]
  have hg₁1 : g₁ 1 = b := by simp [g₁, g]
  have hg₁2 : g₁ 2 = b := by simp [g₁, g]
  have hg₁3 : g₁ 3 = b - k := by simp [g₁, g]
  have hSE_path : StronglyExtendable (G₁.induce V₁) (Subtype.val ⁻¹' ({v₀, v₂} : Set _))
      (fun u ↦ f₁ u.1.1) (fun u ↦ g₁ u.1.1) (fun u ↦ h u.1) :=
    stronglyExtendable_induce_threePath (G := G₁) (v₁ := v₀) (v₂ := v₁) (v₃ := v₂)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (f := fun u ↦ f₁ u.1) (g := fun u ↦ g₁ u.1) (h := h) (p := b / 2)
      (by simp [h, v₀]) (by simp [h, v₁]) (by simp [h, v₂])
      (by simp [g₁, g, v₀]; omega) (by simp [g₁, g, v₂]; omega)
      (fun u hu ↦ by
        rcases hu with rfl | rfl | rfl
        · simp [v₀, hf₁0, hg₁0]; omega
        · simp [v₁, hf₁1, hg₁1]; omega
        · simp [v₂, hf₁2, hg₁2, k]; omega)
      (by simp [v₀, v₁, v₂, hf₁0, hf₁1, hf₁2, k]; omega)
      (by simp [v₀, v₁, v₂, hf₁1, hg₁0, hg₁1, hg₁2]; omega)
  have hSE : StronglyExtendable (G₁.induce V₁) (Subtype.val ⁻¹' X)
      (fun u ↦ f₁ u.1.1) (fun u ↦ g₁ u.1.1) (fun u ↦ h u.1) :=
    stronglyExtendable_subset (X := Subtype.val ⁻¹' ({v₀, v₂} : Set _))
      (X' := Subtype.val ⁻¹' X) (fun _ hx ↦ Or.inr hx)
      (fun u hu v hv hadj ↦ by
        have hu' : u.1 = v₂ := hu
        rcases hv with ⟨hv02, hv2⟩
        rcases hv02 with hv0 | hv2'
        · have hne : G₁.Adj v₂ v₀ := by
            change G₁.Adj u.1 v.1 at hadj
            rw [hu', hv0] at hadj
            exact hadj
          revert hne; decide
        · exact absurd hv2' hv2)
      hSE_path
  intro C₂ ℋ₂ hcov₂
  refine (stronglyExtendable_cut_dpColorable hsep
    (fun v hv ↦ by rcases hv with rfl; simp [h, g₁, g, v₂]; omega) hSE ?_) ℋ₂ hcov₂
  let f₂ := fun u : V₂ ↦ cutReducedListSize G₁ X V₂ (fun w ↦ f₁ w.1) h u.1
  let g₂ := fun u : V₂ ↦ cutReducedTargetSize X (fun w ↦ g₁ w.1) h u.1
  let mid : V₂ := ⟨v₂, by simp [V₂]⟩
  intro C₃ ℋ₃ hcov₃
  refine (IsMultiDpColorable.cons_vertex_of_safe (v₀ := mid) (f := f₂) (g := g₂) ?_ ?_) ℋ₃ hcov₃
  · have : Subsingleton ({mid}ᶜ : Set V₂) := ⟨fun ⟨⟨a, ha⟩, hna⟩ ⟨⟨c, hc⟩, hnc⟩ ↦ by
      have ha3 : a = v₃ := by
        rcases ha with rfl | rfl
        · exact absurd rfl hna
        · rfl
      have hc3 : c = v₃ := by
        rcases hc with rfl | rfl
        · exact absurd rfl hnc
        · rfl
      subst ha3 hc3; rfl⟩
    intro C₄ ℋ₄ hcov₄
    exact (IsMultiDpColorable.of_subsingleton _ fun ⟨⟨w, hw⟩, hnw⟩ ↦ by
      have hw3 : w = v₃ := by
        rcases hw with rfl | rfl
        · exact absurd rfl hnw
        · rfl
      subst hw3
      have hnb : (G₁.neighborFinset v₃).filter (· ∈ X) = {v₂} := by
        ext x; rcases x with ⟨x, hx⟩
        fin_cases x <;> simp [X, v₂, v₃, G₁, mem_neighborFinset]
      have hv3X : v₃ ∉ X := by simp [X, v₂, v₃]
      simp only [f₂, g₂, cutReducedListSize_of_mem (by simp [V₂] : v₃ ∈ V₂),
        cutReducedTargetSize_of_notMem hv3X, hv3X, ↓reduceIte, zero_add, hnb,
        Finset.sum_singleton]
      simp [v₃, hf₁3, hg₁3, h, v₂, k]; omega) ℋ₄ hcov₄
  · have hnb : ((G₁.induce V₂).neighborFinset mid) = {⟨v₃, by simp [V₂]⟩} := by
      ext ⟨y, hy⟩
      rw [mem_neighborFinset, Finset.mem_singleton]
      rcases hy with rfl | rfl
      · simp [mid, v₂, v₃, Subtype.ext_iff]
      · simp [mid, G₁, v₂, v₃]
    have hnb₁ : (G₁.neighborFinset v₂).filter (· ∈ X) = ∅ := by
      ext x; rcases x with ⟨x, hx⟩
      fin_cases x <;> simp [X, v₂, G₁, mem_neighborFinset]
    rw [hnb, Finset.sum_singleton]
    have hv2X : v₂ ∈ X := by simp [X]
    have hv3X : v₃ ∉ X := by simp [X, v₂, v₃]
    simp only [f₂, g₂, mid, cutReducedListSize_of_mem (by simp [V₂] : v₂ ∈ V₂),
      cutReducedTargetSize_of_mem hv2X, cutReducedTargetSize_of_notMem hv3X, hv2X, ↓reduceIte,
      hnb₁, Finset.sum_empty, add_zero]
    simp [hf₁2, hg₁2, hg₁3, h, v₂, v₃, k]; omega

/-- Lemma 3.6, `(7 * m, 2 * m)` specialization. -/
theorem isMultiDpColorable_lem4p1_3m (m : ℕ) :
    lem4p1Graph.IsMultiDpColorable
      ![3 * m, 5 * m, 4 * m, 3 * m, 2 * m]
      ![2 * m, 2 * m, 2 * m, 2 * m, m] := by
  have hf : (![3 * m, 5 * m, 4 * m, 3 * m, 2 * m] : Fin 5 → ℕ) =
      ![7 * m - 2 * (2 * m), 7 * m - 2 * m, 2 * (2 * m), 7 * m - 2 * (2 * m), 2 * m] := by
    funext i; fin_cases i <;> simp <;> omega
  have hg : (![2 * m, 2 * m, 2 * m, 2 * m, m] : Fin 5 → ℕ) =
      ![2 * m, 2 * m, 2 * m, 2 * m, (2 * m + 1) / 2] := by
    funext i; fin_cases i <;> simp; omega
  rw [hf, hg]
  intro C ℋ hcov
  exact isMultiDpColorable_lem4p1 (a := 7 * m) (b := 2 * m) (by omega) ℋ hcov

end Lemma36

/-! ### Corollary 3.7: Seven-Vertex Tree Gadgets (`cor-4p+3p`) -/

section Corollary37

/-- Seven-vertex left graph from Figure 3, with edges
`0–1, 1–2, 2–3, 2–4, 4–5, 5–6`. -/
def cor4p3pLeftGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(2, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 6)
  symm := ⟨fun u v h ↦ by rw [Sym2.eq_swap (a := v) (b := u)]; exact h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

@[simp] theorem cor4p3pLeftGraph_adj (u v : Fin 7) :
    cor4p3pLeftGraph.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
        s(u, v) = s(2, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 6) :=
  Iff.rfl

instance instDecidableRelCor4p3pLeftGraphAdj : DecidableRel cor4p3pLeftGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (cor4p3pLeftGraph_adj u v).symm

/-- Seven-vertex right graph from Figure 3, with edges
`0–1, 1–2, 2–3, 2–4, 4–5, 4–6`. -/
def cor4p3pRightGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(2, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(4, 6)
  symm := ⟨fun u v h ↦ by rw [Sym2.eq_swap (a := v) (b := u)]; exact h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

@[simp] theorem cor4p3pRightGraph_adj (u v : Fin 7) :
    cor4p3pRightGraph.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
        s(u, v) = s(2, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(4, 6) :=
  Iff.rfl

instance instDecidableRelCor4p3pRightGraphAdj : DecidableRel cor4p3pRightGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (cor4p3pRightGraph_adj u v).symm

private lemma fin5_cases (i : Fin 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  revert i; decide

private def isoLem4p1Cor4p3pLeft :
    lem4p1Graph ≃g cor4p3pLeftGraph.induce ({0, 1, 2, 3, 4} : Set (Fin 7)) where
  toFun i := ⟨i.castLE (by decide), by fin_cases i <;> simp⟩
  invFun u := ⟨u.1.1, by
    rcases u with ⟨u, hu⟩
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)
  map_rel_iff' {x y} := by
    change cor4p3pLeftGraph.Adj (x.castLE (by decide)) (y.castLE (by decide)) ↔
      lem4p1Graph.Adj x y
    revert x y; decide

private def isoLem4p1Cor4p3pRight :
    lem4p1Graph ≃g (cor4p3pRightGraph.induce ({6}ᶜ : Set (Fin 7))).induce
      ({⟨5, by decide⟩}ᶜ : Set ({6}ᶜ : Set (Fin 7))) where
  toFun i := ⟨⟨i.castLE (by decide), by
    intro h
    have hi : (i.castLE (by decide) : Fin 7).1 < 5 := i.isLt
    have h6 : (i.castLE (by decide) : Fin 7).1 = 6 := congrArg Fin.val h
    omega⟩, by
    intro h
    have hi : (i.castLE (by decide) : Fin 7).1 < 5 := i.isLt
    have h5 : (i.castLE (by decide) : Fin 7).1 = 5 := congrArg Fin.val (congrArg Subtype.val h)
    omega⟩
  invFun u := ⟨u.1.1.1, by
    have h1 : u.1.1.1 ≠ 6 := fun h ↦ u.1.2 (Fin.ext h)
    have h2 : u.1.1.1 ≠ 5 := fun h ↦ u.2 (Subtype.ext (Fin.ext h))
    have h3 : u.1.1.1 < 7 := u.1.1.isLt
    omega⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext (Fin.ext rfl))
  map_rel_iff' {x y} := by
    change cor4p3pRightGraph.Adj (x.castLE (by decide)) (y.castLE (by decide)) ↔
      lem4p1Graph.Adj x y
    revert x y; decide

/-- Corollary 3.7, left graph in unified `(a, b)` form. -/
theorem isMultiDpColorable_cor4p3pLeft {a b : ℕ} (hab : 7 * b ≤ 2 * a) :
    cor4p3pLeftGraph.IsMultiDpColorable
      ![a - 2 * b, a - b, a - b, a - 2 * b, a - 2 * b, a - b, a - 2 * b]
      (fun _ ↦ b) := by
  classical
  let f : Fin 7 → ℕ := ![a - 2 * b, a - b, a - b, a - 2 * b, a - 2 * b, a - b, a - 2 * b]
  let g : Fin 7 → ℕ := fun _ ↦ b
  let X : Set (Fin 7) := {4}
  let V₁ : Set (Fin 7) := {4, 5, 6}
  let V₂ : Set (Fin 7) := {0, 1, 2, 3, 4}
  let h : Fin 7 → ℕ := fun v ↦ if v = 4 ∨ v = 6 then b / 2 else 0
  have hsep : IsCutSeparation cor4p3pLeftGraph X V₁ V₂ := by
    refine IsCutSeparation.of_not_adj_sdiff ?_ ?_ fun u v hu hv hadj ↦ ?_
    · ext x; fin_cases x <;> simp [V₁, V₂]
    · ext x; fin_cases x <;> simp [X, V₁, V₂]
    · rcases hu with ⟨hu₁, huX⟩; rcases hv with ⟨hv₂, hvX⟩
      fin_cases u <;> fin_cases v <;> simp [X, V₁, V₂] at hu₁ huX hv₂ hvX <;>
        exact absurd hadj (by decide)
  have hSE_path : StronglyExtendable (cor4p3pLeftGraph.induce V₁)
      (Subtype.val ⁻¹' ({4, 6} : Set (Fin 7))) (fun u ↦ f u.1) (fun u ↦ g u.1) (fun u ↦ h u.1) :=
    stronglyExtendable_induce_threePath_mid_one (G := cor4p3pLeftGraph)
      (v₁ := (4 : Fin 7)) (v₂ := 5) (v₃ := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hab
      (by simp [f]) (by simp [f]) (by simp [f]) (by simp [g]) (by simp [g]) (by simp [g])
      (by simp [h]) (by simp [h]) (by simp [h])
  have hSE : StronglyExtendable (cor4p3pLeftGraph.induce V₁) (Subtype.val ⁻¹' X)
      (fun u ↦ f u.1) (fun u ↦ g u.1) (fun u ↦ h u.1) :=
    stronglyExtendable_subset (X := Subtype.val ⁻¹' ({4, 6} : Set (Fin 7)))
      (X' := Subtype.val ⁻¹' X) (fun _ hx ↦ Or.inl hx)
      (fun u hu v hv hadj ↦ by
        have hu' : u.1 = 4 := hu
        rcases hv with ⟨hv46, hv4⟩
        rcases hv46 with hv4' | hv6
        · exact absurd hv4' hv4
        · have hne : cor4p3pLeftGraph.Adj 4 6 := by
            change cor4p3pLeftGraph.Adj u.1 v.1 at hadj
            rw [hu', hv6] at hadj
            exact hadj
          revert hne; decide)
      hSE_path
  intro C ℋ hcov
  refine (stronglyExtendable_cut_dpColorable hsep
    (fun v hv ↦ by rcases hv with rfl; simp [h, g]; omega) hSE ?_) ℋ hcov
  let e : lem4p1Graph ≃g cor4p3pLeftGraph.induce V₂ := isoLem4p1Cor4p3pLeft
  have hlem : (cor4p3pLeftGraph.induce V₂).IsMultiDpColorable
      (![a - 2 * b, a - b, 2 * b, a - 2 * b, b] ∘ e.symm)
      (![b, b, b, b, (b + 1) / 2] ∘ e.symm) :=
    (SimpleGraph.Iso.isMultiDpColorable_iff e.symm).mpr (isMultiDpColorable_lem4p1 hab)
  have hf_le : ∀ u : V₂,
      (![a - 2 * b, a - b, 2 * b, a - 2 * b, b] ∘ e.symm) u ≤
        cutReducedListSize cor4p3pLeftGraph X V₂ f h u.1 := fun u ↦ by
    obtain ⟨i, rfl⟩ := e.surjective u
    change ![a - 2 * b, a - b, 2 * b, a - 2 * b, b] (e.symm (e i)) ≤
      cutReducedListSize cor4p3pLeftGraph X V₂ f h (e i).1
    rw [e.symm_apply_apply, cutReducedListSize_of_mem (e i).2]
    have hsub : (cor4p3pLeftGraph.neighborFinset (e i).1).filter (· ∈ X) ⊆
        if i = 2 then {4} else ∅ := by
      intro w hw
      obtain ⟨hadj, hwX⟩ := Finset.mem_filter.mp hw
      rw [mem_neighborFinset] at hadj; rw [Set.mem_singleton_iff] at hwX; subst hwX
      rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
      · exact absurd hadj (by simp [show (e 0).1 = 0 from Fin.ext rfl])
      · exact absurd hadj (by simp [show (e 1).1 = 1 from Fin.ext rfl])
      · simp
      · exact absurd hadj (by simp [show (e 3).1 = 3 from Fin.ext rfl])
      · exact absurd hadj (by simp [show (e 4).1 = 4 from Fin.ext rfl])
    have hsum : ∑ w ∈ (cor4p3pLeftGraph.neighborFinset (e i).1).filter (· ∈ X), h w ≤
        if i = 2 then b / 2 else 0 := by
      refine (Finset.sum_le_sum_of_subset hsub).trans ?_
      split_ifs
      · simp [h]
      · simp
    refine le_trans ?_ (Nat.sub_le_sub_left (Nat.add_le_add_left hsum _) (f (e i).1))
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · simp [show (e 0).1 = 0 from Fin.ext rfl, X, f]
    · simp [show (e 1).1 = 1 from Fin.ext rfl, X, f]
    · simp [show (e 2).1 = 2 from Fin.ext rfl, X, f]; omega
    · simp [show (e 3).1 = 3 from Fin.ext rfl, X, f]
    · simp [show (e 4).1 = 4 from Fin.ext rfl, X, f, h]; omega
  have hg_eq : (![b, b, b, b, (b + 1) / 2] ∘ e.symm) =
      (fun u : V₂ ↦ cutReducedTargetSize X g h u.1) := by
    funext u
    obtain ⟨i, rfl⟩ := e.surjective u
    change ![b, b, b, b, (b + 1) / 2] (e.symm (e i)) = cutReducedTargetSize X g h (e i).1
    rw [e.symm_apply_apply]
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · simp [show (e 0).1 = 0 from Fin.ext rfl, X, g]
    · simp [show (e 1).1 = 1 from Fin.ext rfl, X, g]
    · simp [show (e 2).1 = 2 from Fin.ext rfl, X, g]
    · simp [show (e 3).1 = 3 from Fin.ext rfl, X, g]
    · simp [show (e 4).1 = 4 from Fin.ext rfl, X, g, h]; omega
  intro C₁ ℋ₁ hcov₁
  rw [← hg_eq]
  exact hlem.mono_left hf_le ℋ₁ hcov₁

/-- Corollary 3.7, right graph in unified `(a, b)` form. -/
theorem isMultiDpColorable_cor4p3pRight {a b : ℕ} (hab : 7 * b ≤ 2 * a) :
    cor4p3pRightGraph.IsMultiDpColorable
      ![a - 2 * b, a - b, a - b, a - 2 * b, a - b, a - 2 * b, a - 2 * b]
      (fun _ ↦ b) := by
  classical
  let f : Fin 7 → ℕ := ![a - 2 * b, a - b, a - b, a - 2 * b, a - b, a - 2 * b, a - 2 * b]
  let f₁ : Fin 7 → ℕ :=
    ![a - 2 * b, a - b, a - b - b / 2, a - 2 * b, a - b - b / 2, a - 2 * b, a - 2 * b - b / 2]
  let g₁ : Fin 7 → ℕ := ![b, b, b, b, (b + 1) / 2, b, b]
  intro C ℋ hcov
  refine (isMultiDpColorable_of_choose_avoid_nbr (G := cor4p3pRightGraph)
    (u := 4) (w := 5) (by decide)
    (s := b / 2) (f := f) (g := fun _ ↦ b) (f' := f₁) (g' := g₁)
    (by omega) (by simp [f]; omega)
    (fun v ↦ by fin_cases v <;> simp [f, f₁, cor4p3pRightGraph_adj])
    (fun v ↦ by fin_cases v <;> simp [g₁]; omega) ?_) ℋ hcov
  let f₂ : ↥({6} : Set (Fin 7))ᶜ → ℕ :=
    fun v ↦ if v.1 = 4 then a - 2 * b - b / 2 else f₁ v.1
  intro C₁ ℋ₁ hcov₁
  refine (isMultiDpColorable_of_color_subset (G := cor4p3pRightGraph)
    (S := ({6} : Set (Fin 7))) (f := f₁) (g := g₁) (f' := f₂)
    (fun ⟨v, hv⟩ ↦ ?_) ?_ ?_) ℋ₁ hcov₁
  · have hnb : (cor4p3pRightGraph.neighborFinset v).filter (· ∈ ({6} : Set (Fin 7))) ⊆ {6} :=
      fun w hw ↦ Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp (Finset.mem_filter.mp hw).2)
    have hsum : ∑ u ∈ (cor4p3pRightGraph.neighborFinset v).filter (· ∈ ({6} : Set (Fin 7))),
        g₁ u ≤ if v = 4 then b else 0 := by
      by_cases hv4 : v = 4
      · subst hv4
        refine (Finset.sum_le_sum_of_subset hnb).trans ?_
        simp [g₁]
      · have hEmp : (cor4p3pRightGraph.neighborFinset v).filter (· ∈ ({6} : Set (Fin 7))) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun w hw ↦ by
            obtain ⟨hadj, hw6⟩ := Finset.mem_filter.mp hw
            rw [Set.mem_singleton_iff] at hw6; subst hw6
            have hadj' := (mem_neighborFinset cor4p3pRightGraph v 6).mp hadj
            fin_cases v <;> simp [cor4p3pRightGraph_adj] at hv hv4 hadj'
        rw [hEmp, Finset.sum_empty]; simp [hv4]
    refine le_trans ?_ (Nat.sub_le_sub_left hsum (f₁ v))
    fin_cases v <;> simp [f₂, f₁]; omega
  · have : Subsingleton ({6} : Set (Fin 7)) :=
      ⟨fun ⟨a, ha⟩ ⟨c, hc⟩ ↦ Subtype.ext (ha.trans hc.symm)⟩
    intro C₂ ℋ₂ hcov₂
    exact (IsMultiDpColorable.of_subsingleton _ fun ⟨v, hv⟩ ↦ by
      rw [Set.mem_singleton_iff] at hv; subst hv; simp [f₁, g₁]; omega) ℋ₂ hcov₂
  · let G₂ := cor4p3pRightGraph.induce ({6}ᶜ : Set (Fin 7))
    let g₂ : ({6}ᶜ : Set (Fin 7)) → ℕ := fun v ↦ g₁ v.1
    let v5 : ({6}ᶜ : Set (Fin 7)) := ⟨5, by decide⟩
    intro C₂ ℋ₂ hcov₂
    refine (IsMultiDpColorable.cons_vertex_of_safe (G := G₂) (v₀ := v5)
      (f := f₂) (g := g₂) ?_ ?_) ℋ₂ hcov₂
    · let e : lem4p1Graph ≃g G₂.induce ({v5}ᶜ : Set ({6}ᶜ : Set (Fin 7))) :=
        isoLem4p1Cor4p3pRight
      have hlem : (G₂.induce ({v5}ᶜ : Set ({6}ᶜ : Set (Fin 7)))).IsMultiDpColorable
          (![a - 2 * b, a - b, 2 * b, a - 2 * b, b] ∘ e.symm)
          (![b, b, b, b, (b + 1) / 2] ∘ e.symm) :=
        (SimpleGraph.Iso.isMultiDpColorable_iff e.symm).mpr (isMultiDpColorable_lem4p1 hab)
      have hf_le : ∀ u : ({v5}ᶜ : Set ({6}ᶜ : Set (Fin 7))),
          (![a - 2 * b, a - b, 2 * b, a - 2 * b, b] ∘ e.symm) u ≤ f₂ u.1 := by
        intro u
        obtain ⟨i, rfl⟩ := e.surjective u
        change ![a - 2 * b, a - b, 2 * b, a - 2 * b, b] (e.symm (e i)) ≤ f₂ (e i).1
        rw [e.symm_apply_apply]
        rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
        · simp [show (e 0).1.1 = 0 from Fin.ext rfl, f₂, f₁]
        · simp [show (e 1).1.1 = 1 from Fin.ext rfl, f₂, f₁]
        · simp [show (e 2).1.1 = 2 from Fin.ext rfl, f₂, f₁]; omega
        · simp [show (e 3).1.1 = 3 from Fin.ext rfl, f₂, f₁]
        · simp [show (e 4).1.1 = 4 from Fin.ext rfl, f₂, f₁]; omega
      have hg_eq : (![b, b, b, b, (b + 1) / 2] ∘ e.symm) = (fun u ↦ g₂ u.1) := by
        funext u
        obtain ⟨i, rfl⟩ := e.surjective u
        change ![b, b, b, b, (b + 1) / 2] (e.symm (e i)) = g₂ (e i).1
        rw [e.symm_apply_apply]
        rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> rfl
      intro C₃ ℋ₃ hcov₃
      rw [← hg_eq]
      exact hlem.mono_left hf_le ℋ₃ hcov₃
    · have hnb : G₂.neighborFinset v5 = {⟨4, by decide⟩} := by
        ext ⟨x, hx⟩
        fin_cases x <;>
          simp [v5, G₂, mem_neighborFinset, cor4p3pRightGraph_adj] at hx ⊢
      rw [hnb, Finset.sum_singleton]
      simp [f₂, f₁, g₂, g₁, v5]; omega

/-- Corollary 3.7, left graph `(7 * m, 2 * m)` specialization. -/
theorem isMultiDpColorable_cor4p3pLeft_3m (m : ℕ) :
    cor4p3pLeftGraph.IsMultiDpColorable
      ![3 * m, 5 * m, 5 * m, 3 * m, 3 * m, 5 * m, 3 * m] (fun _ ↦ 2 * m) := by
  have hf : (![3 * m, 5 * m, 5 * m, 3 * m, 3 * m, 5 * m, 3 * m] : Fin 7 → ℕ) =
      ![7 * m - 2 * (2 * m), 7 * m - 2 * m, 7 * m - 2 * m, 7 * m - 2 * (2 * m),
        7 * m - 2 * (2 * m), 7 * m - 2 * m, 7 * m - 2 * (2 * m)] := by
    funext i; fin_cases i <;> simp <;> omega
  rw [hf]
  intro C ℋ hcov
  exact isMultiDpColorable_cor4p3pLeft (a := 7 * m) (b := 2 * m) (by omega) ℋ hcov

/-- Corollary 3.7, right graph `(7 * m, 2 * m)` specialization. -/
theorem isMultiDpColorable_cor4p3pRight_3m (m : ℕ) :
    cor4p3pRightGraph.IsMultiDpColorable
      ![3 * m, 5 * m, 5 * m, 3 * m, 5 * m, 3 * m, 3 * m] (fun _ ↦ 2 * m) := by
  have hf : (![3 * m, 5 * m, 5 * m, 3 * m, 5 * m, 3 * m, 3 * m] : Fin 7 → ℕ) =
      ![7 * m - 2 * (2 * m), 7 * m - 2 * m, 7 * m - 2 * m, 7 * m - 2 * (2 * m),
        7 * m - 2 * m, 7 * m - 2 * (2 * m), 7 * m - 2 * (2 * m)] := by
    funext i; fin_cases i <;> simp <;> omega
  rw [hf]
  intro C ℋ hcov
  exact isMultiDpColorable_cor4p3pRight (a := 7 * m) (b := 2 * m) (by omega) ℋ hcov

end Corollary37

/-! ### Corollary 3.8: Ten-Vertex Gadgets (`cor-4p+3p+3p`) -/

section Corollary38

/-- Ten-vertex left graph from Figure 4, with edges
`0–1, 1–2, 2–3, 2–4, 3–7, 4–5, 4–7, 5–6, 7–8, 7–9`. -/
def cor4p3p3pLeftGraph : SimpleGraph (Fin 10) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(2, 4) ∨
      s(u, v) = s(3, 7) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(4, 7) ∨ s(u, v) = s(5, 6) ∨
      s(u, v) = s(7, 8) ∨ s(u, v) = s(7, 9)
  symm := ⟨fun u v h ↦ by rw [Sym2.eq_swap (a := v) (b := u)]; exact h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

@[simp] theorem cor4p3p3pLeftGraph_adj (u v : Fin 10) :
    cor4p3p3pLeftGraph.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(2, 4) ∨
        s(u, v) = s(3, 7) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(4, 7) ∨ s(u, v) = s(5, 6) ∨
        s(u, v) = s(7, 8) ∨ s(u, v) = s(7, 9) :=
  Iff.rfl

instance instDecidableRelCor4p3p3pLeftGraphAdj : DecidableRel cor4p3p3pLeftGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (cor4p3p3pLeftGraph_adj u v).symm

/-- Ten-vertex right graph from Figure 4, with edges
`0–1, 1–2, 2–3, 2–4, 3–7, 4–5, 4–6, 4–7, 7–8, 7–9`. -/
def cor4p3p3pRightGraph : SimpleGraph (Fin 10) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(2, 4) ∨
      s(u, v) = s(3, 7) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(4, 6) ∨ s(u, v) = s(4, 7) ∨
      s(u, v) = s(7, 8) ∨ s(u, v) = s(7, 9)
  symm := ⟨fun u v h ↦ by rw [Sym2.eq_swap (a := v) (b := u)]; exact h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

@[simp] theorem cor4p3p3pRightGraph_adj (u v : Fin 10) :
    cor4p3p3pRightGraph.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(2, 4) ∨
        s(u, v) = s(3, 7) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(4, 6) ∨ s(u, v) = s(4, 7) ∨
        s(u, v) = s(7, 8) ∨ s(u, v) = s(7, 9) :=
  Iff.rfl

instance instDecidableRelCor4p3p3pRightGraphAdj : DecidableRel cor4p3p3pRightGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (cor4p3p3pRightGraph_adj u v).symm

private lemma lt_seven_of_notMem_789 {v : Fin 10} (hv : v ∉ ({7, 8, 9} : Set (Fin 10))) :
    v.1 < 7 := by
  have h7 : v.1 ≠ 7 := fun h ↦ hv (by simp [Fin.ext_iff, h])
  have h8 : v.1 ≠ 8 := fun h ↦ hv (by simp [Fin.ext_iff, h])
  have h9 : v.1 ≠ 9 := fun h ↦ hv (by simp [Fin.ext_iff, h])
  omega

private lemma cor4p3p3pLeft_del73_nbr_789 {v : Fin 10}
    (hv : v ∉ ({7, 8, 9} : Set (Fin 10))) :
    ((cor4p3p3pLeftGraph.deleteEdges {s(7, 3)}).neighborFinset v).filter
      (· ∈ ({7, 8, 9} : Set (Fin 10))) ⊆ if v = 4 then {7} else ∅ := by
  intro w hw
  obtain ⟨hadj, hwS⟩ := Finset.mem_filter.mp hw
  rw [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff] at hadj
  rcases hadj with ⟨hG, hne⟩
  rcases hwS with rfl | rfl | rfl
  · have hv7 : v = 3 ∨ v = 4 ∨ v = 8 ∨ v = 9 := by revert v hG; decide
    rcases hv7 with rfl | rfl | rfl | rfl
    · exact absurd Sym2.eq_swap hne
    · simp
    · exact absurd (Or.inr (Or.inl rfl)) hv
    · exact absurd (Or.inr (Or.inr rfl)) hv
  · have hv8 : v = 7 := by revert v hG; decide
    exact absurd (hv8 ▸ Or.inl rfl) hv
  · have hv9 : v = 7 := by revert v hG; decide
    exact absurd (hv9 ▸ Or.inl rfl) hv

private lemma cor4p3p3pRight_del73_nbr_789 {v : Fin 10}
    (hv : v ∉ ({7, 8, 9} : Set (Fin 10))) :
    ((cor4p3p3pRightGraph.deleteEdges {s(7, 3)}).neighborFinset v).filter
      (· ∈ ({7, 8, 9} : Set (Fin 10))) ⊆ if v = 4 then {7} else ∅ := by
  intro w hw
  obtain ⟨hadj, hwS⟩ := Finset.mem_filter.mp hw
  rw [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff] at hadj
  rcases hadj with ⟨hG, hne⟩
  rcases hwS with rfl | rfl | rfl
  · have hv7 : v = 3 ∨ v = 4 ∨ v = 8 ∨ v = 9 := by revert v hG; decide
    rcases hv7 with rfl | rfl | rfl | rfl
    · exact absurd Sym2.eq_swap hne
    · simp
    · exact absurd (Or.inr (Or.inl rfl)) hv
    · exact absurd (Or.inr (Or.inr rfl)) hv
  · have hv8 : v = 7 := by revert v hG; decide
    exact absurd (hv8 ▸ Or.inl rfl) hv
  · have hv9 : v = 7 := by revert v hG; decide
    exact absurd (hv9 ▸ Or.inl rfl) hv

private def isoPath3Cor4p3p3pLeft :
    pathGraph 3 ≃g
      (cor4p3p3pLeftGraph.deleteEdges {s(7, 3)}).induce ({7, 8, 9} : Set (Fin 10)) where
  toFun i := if i = 0 then ⟨8, by simp⟩ else if i = 1 then ⟨7, by simp⟩ else ⟨9, by simp⟩
  invFun u := if u.1 = 8 then 0 else if u.1 = 7 then 1 else 2
  left_inv i := by fin_cases i <;> decide
  right_inv u := by rcases u with ⟨u, rfl | rfl | rfl⟩ <;> rfl
  map_rel_iff' {x y} := by
    simp only [induce_adj, deleteEdges_adj, Set.mem_singleton_iff]
    revert x y; decide

private def isoCor4p3pLeftCor4p3p3pLeft :
    cor4p3pLeftGraph ≃g
      (cor4p3p3pLeftGraph.deleteEdges {s(7, 3)}).induce ({7, 8, 9} : Set (Fin 10))ᶜ where
  toFun i := ⟨i.castLE (by decide), by
    intro h
    have hi : (i.castLE (by decide) : Fin 10).1 < 7 := i.isLt
    rcases h with h7 | h8 | h9 <;>
      [have : (i.castLE (by decide) : Fin 10).1 = 7 := congrArg Fin.val h7;
       have : (i.castLE (by decide) : Fin 10).1 = 8 := congrArg Fin.val h8;
       have : (i.castLE (by decide) : Fin 10).1 = 9 := congrArg Fin.val h9] <;> omega⟩
  invFun u := ⟨u.1.1, lt_seven_of_notMem_789 u.2⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)
  map_rel_iff' {x y} := by
    simp only [induce_adj, deleteEdges_adj, Set.mem_singleton_iff]
    change cor4p3p3pLeftGraph.Adj (x.castLE (by decide)) (y.castLE (by decide)) ∧
      s(x.castLE (by decide), y.castLE (by decide)) ≠ s(7, 3) ↔ cor4p3pLeftGraph.Adj x y
    revert x y; decide

private def isoPath3Cor4p3p3pRight :
    pathGraph 3 ≃g
      (cor4p3p3pRightGraph.deleteEdges {s(7, 3)}).induce ({7, 8, 9} : Set (Fin 10)) where
  toFun i := if i = 0 then ⟨8, by simp⟩ else if i = 1 then ⟨7, by simp⟩ else ⟨9, by simp⟩
  invFun u := if u.1 = 8 then 0 else if u.1 = 7 then 1 else 2
  left_inv i := by fin_cases i <;> decide
  right_inv u := by rcases u with ⟨u, rfl | rfl | rfl⟩ <;> rfl
  map_rel_iff' {x y} := by
    simp only [induce_adj, deleteEdges_adj, Set.mem_singleton_iff]
    revert x y; decide

private def isoCor4p3pRightCor4p3p3pRight :
    cor4p3pRightGraph ≃g
      (cor4p3p3pRightGraph.deleteEdges {s(7, 3)}).induce ({7, 8, 9} : Set (Fin 10))ᶜ where
  toFun i := ⟨i.castLE (by decide), by
    intro h
    have hi : (i.castLE (by decide) : Fin 10).1 < 7 := i.isLt
    rcases h with h7 | h8 | h9 <;>
      [have : (i.castLE (by decide) : Fin 10).1 = 7 := congrArg Fin.val h7;
       have : (i.castLE (by decide) : Fin 10).1 = 8 := congrArg Fin.val h8;
       have : (i.castLE (by decide) : Fin 10).1 = 9 := congrArg Fin.val h9] <;> omega⟩
  invFun u := ⟨u.1.1, lt_seven_of_notMem_789 u.2⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)
  map_rel_iff' {x y} := by
    simp only [induce_adj, deleteEdges_adj, Set.mem_singleton_iff]
    change cor4p3p3pRightGraph.Adj (x.castLE (by decide)) (y.castLE (by decide)) ∧
      s(x.castLE (by decide), y.castLE (by decide)) ≠ s(7, 3) ↔ cor4p3pRightGraph.Adj x y
    revert x y; decide

/-- Corollary 3.8, left graph in unified `(a, b)` form. -/
theorem isMultiDpColorable_cor4p3p3pLeft {a b : ℕ} (hab : 7 * b ≤ 2 * a) :
    cor4p3p3pLeftGraph.IsMultiDpColorable
      ![a - 2 * b, a - b, a - b, a - 2 * b, a - b, a - b, a - 2 * b, a, a - 2 * b, a - 2 * b]
      (fun _ ↦ b) := by
  classical
  let f : Fin 10 → ℕ :=
    ![a - 2 * b, a - b, a - b, a - 2 * b, a - b, a - b, a - 2 * b, a, a - 2 * b, a - 2 * b]
  let f₁ : Fin 10 → ℕ :=
    ![a - 2 * b, a - b, a - b, a - 2 * b, a - b, a - b, a - 2 * b, 2 * b, a - 2 * b, a - 2 * b]
  intro C ℋ hcov
  refine (isMultiDpColorable_of_deleteEdge_avoid (G := cor4p3p3pLeftGraph)
    (u := 7) (w := 3) (by decide) (f := f) (g := fun _ ↦ b) (f' := f₁)
    (fun v ↦ by fin_cases v <;> simp [f, f₁]; omega) ?_) ℋ hcov
  let G' := cor4p3p3pLeftGraph.deleteEdges {s(7, 3)}
  let S : Set (Fin 10) := {7, 8, 9}
  let f₂ : ↥Sᶜ → ℕ :=
    fun v ↦ ![a - 2 * b, a - b, a - b, a - 2 * b, a - 2 * b, a - b, a - 2 * b]
      ⟨v.1.1, lt_seven_of_notMem_789 v.2⟩
  intro C₁ ℋ₁ hcov₁
  refine (isMultiDpColorable_of_color_subset (G := G')
    S (f := f₁) (g := fun _ ↦ b) (f' := f₂) (fun ⟨v, hv⟩ ↦ ?_) ?_ ?_) ℋ₁ hcov₁
  · have hsum : ∑ u ∈ (G'.neighborFinset v).filter (· ∈ S), b ≤ if v = 4 then b else 0 := by
      refine (Finset.sum_le_sum_of_subset (cor4p3p3pLeft_del73_nbr_789 hv)).trans ?_
      split_ifs <;> simp
    refine le_trans ?_ (Nat.sub_le_sub_left hsum (f₁ v))
    obtain ⟨k, rfl⟩ : ∃ k : Fin 7, v = k.castLE (by decide) :=
      ⟨⟨v.1, lt_seven_of_notMem_789 hv⟩, Fin.ext rfl⟩
    fin_cases k <;> simp [f₂, f₁]; omega
  · let e₁ : pathGraph 3 ≃g G'.induce S := isoPath3Cor4p3p3pLeft
    have h3 : (G'.induce S).IsMultiDpColorable
        (![a - 2 * b, 2 * b, a - 2 * b] ∘ e₁.symm) (![b, b, b] ∘ e₁.symm) :=
      (SimpleGraph.Iso.isMultiDpColorable_iff e₁.symm).mpr
        (stronglyExtendable_threePath_mid_two hab).isMultiDpColorable
    have hf_eq : (![a - 2 * b, 2 * b, a - 2 * b] ∘ e₁.symm) = (fun u : S ↦ f₁ u.1) := by
      funext u; obtain ⟨i, rfl⟩ := e₁.surjective u
      change ![a - 2 * b, 2 * b, a - 2 * b] (e₁.symm (e₁ i)) = f₁ (e₁ i).1
      rw [e₁.symm_apply_apply]
      fin_cases i <;> rfl
    have hg_eq : (![b, b, b] ∘ e₁.symm) = (fun _ : S ↦ b) := by
      funext u; obtain ⟨i, rfl⟩ := e₁.surjective u
      change ![b, b, b] (e₁.symm (e₁ i)) = b
      rw [e₁.symm_apply_apply]
      fin_cases i <;> rfl
    intro C₂ ℋ₂ hcov₂
    rw [← hg_eq]
    rw [← hf_eq] at hcov₂
    exact h3 ℋ₂ hcov₂
  · let e₂ : cor4p3pLeftGraph ≃g G'.induce Sᶜ := isoCor4p3pLeftCor4p3p3pLeft
    have hL : (G'.induce Sᶜ).IsMultiDpColorable
        (![a - 2 * b, a - b, a - b, a - 2 * b, a - 2 * b, a - b, a - 2 * b] ∘ e₂.symm)
        ((fun _ ↦ b) ∘ e₂.symm) :=
      (SimpleGraph.Iso.isMultiDpColorable_iff e₂.symm).mpr (isMultiDpColorable_cor4p3pLeft hab)
    have hf_eq :
        (![a - 2 * b, a - b, a - b, a - 2 * b, a - 2 * b, a - b, a - 2 * b] ∘ e₂.symm) = f₂ := by
      funext u; obtain ⟨i, rfl⟩ := e₂.surjective u
      change ![a - 2 * b, a - b, a - b, a - 2 * b, a - 2 * b, a - b, a - 2 * b]
        (e₂.symm (e₂ i)) = f₂ (e₂ i)
      rw [e₂.symm_apply_apply]
      fin_cases i <;> rfl
    intro C₂ ℋ₂ hcov₂
    rw [← hf_eq] at hcov₂
    exact hL ℋ₂ hcov₂

/-- Corollary 3.8, right graph in unified `(a, b)` form. -/
theorem isMultiDpColorable_cor4p3p3pRight {a b : ℕ} (hab : 7 * b ≤ 2 * a) :
    cor4p3p3pRightGraph.IsMultiDpColorable
      ![a - 2 * b, a - b, a - b, a - 2 * b, a, a - 2 * b, a - 2 * b, a, a - 2 * b, a - 2 * b]
      (fun _ ↦ b) := by
  classical
  let f : Fin 10 → ℕ :=
    ![a - 2 * b, a - b, a - b, a - 2 * b, a, a - 2 * b, a - 2 * b, a, a - 2 * b, a - 2 * b]
  let f₁ : Fin 10 → ℕ :=
    ![a - 2 * b, a - b, a - b, a - 2 * b, a, a - 2 * b, a - 2 * b, 2 * b, a - 2 * b, a - 2 * b]
  intro C ℋ hcov
  refine (isMultiDpColorable_of_deleteEdge_avoid (G := cor4p3p3pRightGraph)
    (u := 7) (w := 3) (by decide) (f := f) (g := fun _ ↦ b) (f' := f₁)
    (fun v ↦ by fin_cases v <;> simp [f, f₁]; omega) ?_) ℋ hcov
  let G' := cor4p3p3pRightGraph.deleteEdges {s(7, 3)}
  let S : Set (Fin 10) := {7, 8, 9}
  let f₂ : ↥Sᶜ → ℕ :=
    fun v ↦ ![a - 2 * b, a - b, a - b, a - 2 * b, a - b, a - 2 * b, a - 2 * b]
      ⟨v.1.1, lt_seven_of_notMem_789 v.2⟩
  intro C₁ ℋ₁ hcov₁
  refine (isMultiDpColorable_of_color_subset (G := G')
    S (f := f₁) (g := fun _ ↦ b) (f' := f₂) (fun ⟨v, hv⟩ ↦ ?_) ?_ ?_) ℋ₁ hcov₁
  · have hsum : ∑ u ∈ (G'.neighborFinset v).filter (· ∈ S), b ≤ if v = 4 then b else 0 := by
      refine (Finset.sum_le_sum_of_subset (cor4p3p3pRight_del73_nbr_789 hv)).trans ?_
      split_ifs <;> simp
    refine le_trans ?_ (Nat.sub_le_sub_left hsum (f₁ v))
    obtain ⟨k, rfl⟩ : ∃ k : Fin 7, v = k.castLE (by decide) :=
      ⟨⟨v.1, lt_seven_of_notMem_789 hv⟩, Fin.ext rfl⟩
    fin_cases k <;> simp [f₂, f₁]
  · let e₁ : pathGraph 3 ≃g G'.induce S := isoPath3Cor4p3p3pRight
    have h3 : (G'.induce S).IsMultiDpColorable
        (![a - 2 * b, 2 * b, a - 2 * b] ∘ e₁.symm) (![b, b, b] ∘ e₁.symm) :=
      (SimpleGraph.Iso.isMultiDpColorable_iff e₁.symm).mpr
        (stronglyExtendable_threePath_mid_two hab).isMultiDpColorable
    have hf_eq : (![a - 2 * b, 2 * b, a - 2 * b] ∘ e₁.symm) = (fun u : S ↦ f₁ u.1) := by
      funext u; obtain ⟨i, rfl⟩ := e₁.surjective u
      change ![a - 2 * b, 2 * b, a - 2 * b] (e₁.symm (e₁ i)) = f₁ (e₁ i).1
      rw [e₁.symm_apply_apply]
      fin_cases i <;> rfl
    have hg_eq : (![b, b, b] ∘ e₁.symm) = (fun _ : S ↦ b) := by
      funext u; obtain ⟨i, rfl⟩ := e₁.surjective u
      change ![b, b, b] (e₁.symm (e₁ i)) = b
      rw [e₁.symm_apply_apply]
      fin_cases i <;> rfl
    intro C₂ ℋ₂ hcov₂
    rw [← hg_eq]
    rw [← hf_eq] at hcov₂
    exact h3 ℋ₂ hcov₂
  · let e₂ : cor4p3pRightGraph ≃g G'.induce Sᶜ := isoCor4p3pRightCor4p3p3pRight
    have hR : (G'.induce Sᶜ).IsMultiDpColorable
        (![a - 2 * b, a - b, a - b, a - 2 * b, a - b, a - 2 * b, a - 2 * b] ∘ e₂.symm)
        ((fun _ ↦ b) ∘ e₂.symm) :=
      (SimpleGraph.Iso.isMultiDpColorable_iff e₂.symm).mpr (isMultiDpColorable_cor4p3pRight hab)
    have hf_eq :
        (![a - 2 * b, a - b, a - b, a - 2 * b, a - b, a - 2 * b, a - 2 * b] ∘ e₂.symm) = f₂ := by
      funext u; obtain ⟨i, rfl⟩ := e₂.surjective u
      change ![a - 2 * b, a - b, a - b, a - 2 * b, a - b, a - 2 * b, a - 2 * b]
        (e₂.symm (e₂ i)) = f₂ (e₂ i)
      rw [e₂.symm_apply_apply]
      fin_cases i <;> rfl
    intro C₂ ℋ₂ hcov₂
    rw [← hf_eq] at hcov₂
    exact hR ℋ₂ hcov₂

/-- Corollary 3.8, left graph `(7 * m, 2 * m)` specialization. -/
theorem isMultiDpColorable_cor4p3p3pLeft_3m (m : ℕ) :
    cor4p3p3pLeftGraph.IsMultiDpColorable
      ![3 * m, 5 * m, 5 * m, 3 * m, 5 * m, 5 * m, 3 * m, 7 * m, 3 * m, 3 * m]
      (fun _ ↦ 2 * m) := by
  have hf : (![3 * m, 5 * m, 5 * m, 3 * m, 5 * m, 5 * m, 3 * m, 7 * m, 3 * m, 3 * m] :
      Fin 10 → ℕ) =
      ![7 * m - 2 * (2 * m), 7 * m - 2 * m, 7 * m - 2 * m, 7 * m - 2 * (2 * m),
        7 * m - 2 * m, 7 * m - 2 * m, 7 * m - 2 * (2 * m), 7 * m,
        7 * m - 2 * (2 * m), 7 * m - 2 * (2 * m)] := by
    funext i; fin_cases i <;> simp <;> omega
  rw [hf]
  intro C ℋ hcov
  exact isMultiDpColorable_cor4p3p3pLeft (a := 7 * m) (b := 2 * m) (by omega) ℋ hcov

/-- Corollary 3.8, right graph `(7 * m, 2 * m)` specialization. -/
theorem isMultiDpColorable_cor4p3p3pRight_3m (m : ℕ) :
    cor4p3p3pRightGraph.IsMultiDpColorable
      ![3 * m, 5 * m, 5 * m, 3 * m, 7 * m, 3 * m, 3 * m, 7 * m, 3 * m, 3 * m]
      (fun _ ↦ 2 * m) := by
  have hf : (![3 * m, 5 * m, 5 * m, 3 * m, 7 * m, 3 * m, 3 * m, 7 * m, 3 * m, 3 * m] :
      Fin 10 → ℕ) =
      ![7 * m - 2 * (2 * m), 7 * m - 2 * m, 7 * m - 2 * m, 7 * m - 2 * (2 * m),
        7 * m, 7 * m - 2 * (2 * m), 7 * m - 2 * (2 * m), 7 * m,
        7 * m - 2 * (2 * m), 7 * m - 2 * (2 * m)] := by
    funext i; fin_cases i <;> simp <;> omega
  rw [hf]
  intro C ℋ hcov
  exact isMultiDpColorable_cor4p3p3pRight (a := 7 * m) (b := 2 * m) (by omega) ℋ hcov

end Corollary38

end Papers.arxiv_2201_12028
