module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Paul
   Youssef, "Online 2-stage Stable Matching", arXiv:2207.02057,
   https://arxiv.org/abs/2207.02057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2207_02057.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum

/-!
# Difference graph, coherence of matched persons, and cycle/path structure

Formalizes Section 3 (`main.tex:300-321, 356-385`) of E. Bampis, B. Escoffier, and P. Youssef,
*Online 2-stage Stable Matching* (`arXiv:2207.02057`):

* **Difference graph** (`main.tex:300-302`): `differenceGraph M M'` on `Fin m ⊕ Fin n` with edge
  set `M △ M'`.
* **Property 2** (, `main.tex:311-313`): matched men at stage 1 remain
  matched at stage 2 (`matched_man_persists`), and stage-1 unmatched women remain unmatched at
  stage 2 (`unmatched_woman_persists`).
* **Lemma 2** (, `main.tex:358-370`): on regular instances, every cycle
  component of `G(M₁, M₂)` is either Type I or Type II, and every path component has both
  extremal edges in `M₂` with every internal man strictly preferring `M₂` and every internal
  woman strictly preferring `M₁`.
-/

public section

namespace Papers.arxiv_2207_02057

open Cslib.Algorithms.Lean.StableMatching

/-! ### Difference graph (`main.tex:300-302`) -/

/-- Definition (Difference graph, `main.tex:300-302`): the bipartite `SimpleGraph` on
`Fin m ⊕ Fin n` whose edges are the symmetric difference `M △ M'` of two matchings `M` and `M'`. -/
@[expose] def differenceGraph {m n : ℕ} (M M' : PartialMatching m n) :
    SimpleGraph (Fin m ⊕ Fin n) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inr w => (M u = some w) ≠ (M' u = some w)
    | Sum.inr w, Sum.inl u => (M u = some w) ≠ (M' u = some w)
    | _, _ => False
  symm := ⟨by rintro (u | w) (u' | w') h <;> exact h⟩
  loopless := ⟨by rintro (u | w) h <;> exact h⟩

instance {m n : ℕ} (M M' : PartialMatching m n) :
    DecidableRel (differenceGraph M M').Adj := fun x y => by
  cases x <;> cases y <;> dsimp [differenceGraph] <;> infer_instance

theorem differenceGraph_adj_inl_inr {m n : ℕ} (M M' : PartialMatching m n)
    (u : Fin m) (w : Fin n) :
    (differenceGraph M M').Adj (Sum.inl u) (Sum.inr w) ↔
      (u, w) ∈ symmDiff (matchingEdges M) (matchingEdges M') := by
  simp only [differenceGraph, Finset.mem_symmDiff, mem_matchingEdges]
  by_cases h1 : M u = some w <;> by_cases h2 : M' u = some w <;> simp [h1, h2]

theorem differenceGraph_adj_inr_inl {m n : ℕ} (M M' : PartialMatching m n)
    (w : Fin n) (u : Fin m) :
    (differenceGraph M M').Adj (Sum.inr w) (Sum.inl u) ↔
      (u, w) ∈ symmDiff (matchingEdges M) (matchingEdges M') := by
  rw [SimpleGraph.adj_comm, differenceGraph_adj_inl_inr]

/-- Every vertex in `differenceGraph M M'` has degree at most `2` (at most one `M`-neighbor and
at most one `M'`-neighbor). -/
theorem differenceGraph_degree_le_two {m n : ℕ} (M M' : PartialMatching m n)
    (x : Fin m ⊕ Fin n) : (differenceGraph M M').degree x ≤ 2 := by
  classical
  cases x with
  | inl u =>
    let S : Finset (Fin m ⊕ Fin n) :=
      (M u).toFinset.image Sum.inr ∪ (M' u).toFinset.image Sum.inr
    have hsub : (differenceGraph M M').neighborFinset (Sum.inl u) ⊆ S := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      cases y with
      | inl u' => exact False.elim hy
      | inr w =>
        have hsym := (differenceGraph_adj_inl_inr M M' u w).1 hy
        rw [Finset.mem_symmDiff] at hsym
        rcases hsym with h | h
        · exact Finset.mem_union_left _ (Finset.mem_image.2
            ⟨w, Option.mem_toFinset.2 (mem_matchingEdges.1 h.1), rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.2
            ⟨w, Option.mem_toFinset.2 (mem_matchingEdges.1 h.1), rfl⟩)
    calc (differenceGraph M M').degree (Sum.inl u)
        = ((differenceGraph M M').neighborFinset (Sum.inl u)).card := rfl
      _ ≤ S.card := Finset.card_le_card hsub
      _ ≤ ((M u).toFinset.image Sum.inr).card + ((M' u).toFinset.image Sum.inr).card :=
          Finset.card_union_le _ _
      _ ≤ (M u).toFinset.card + (M' u).toFinset.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 1 + 1 := Nat.add_le_add (by cases M u <;> simp) (by cases M' u <;> simp)
      _ = 2 := rfl
  | inr w =>
    let S : Finset (Fin m ⊕ Fin n) :=
      (M.symm w).toFinset.image Sum.inl ∪ (M'.symm w).toFinset.image Sum.inl
    have hsub : (differenceGraph M M').neighborFinset (Sum.inr w) ⊆ S := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      cases y with
      | inr w' => exact False.elim hy
      | inl u =>
        have hsym := (differenceGraph_adj_inr_inl M M' w u).1 hy
        rw [Finset.mem_symmDiff] at hsym
        rcases hsym with h | h
        · exact Finset.mem_union_left _ (Finset.mem_image.2
            ⟨u, Option.mem_toFinset.2 (M.eq_some_iff.2 (mem_matchingEdges.1 h.1)), rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.2
            ⟨u, Option.mem_toFinset.2 (M'.eq_some_iff.2 (mem_matchingEdges.1 h.1)), rfl⟩)
    calc (differenceGraph M M').degree (Sum.inr w)
        = ((differenceGraph M M').neighborFinset (Sum.inr w)).card := rfl
      _ ≤ S.card := Finset.card_le_card hsub
      _ ≤ ((M.symm w).toFinset.image Sum.inl).card + ((M'.symm w).toFinset.image Sum.inl).card :=
          Finset.card_union_le _ _
      _ ≤ (M.symm w).toFinset.card + (M'.symm w).toFinset.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 1 + 1 := Nat.add_le_add (by cases M.symm w <;> simp) (by cases M'.symm w <;> simp)
      _ = 2 := rfl

/-- Exact degree of a man vertex in `differenceGraph M M'` when `M' u` is `some w'`. -/
theorem differenceGraph_degree_inl_of_isSome {m n : ℕ} (M M' : PartialMatching m n)
    {u : Fin m} {w' : Fin n} (hM' : M' u = some w') :
    ((differenceGraph M M').degree (Sum.inl u) = 0 ↔ M u = some w') ∧
    ((differenceGraph M M').degree (Sum.inl u) = 1 ↔ M u = none) ∧
    ((differenceGraph M M').degree (Sum.inl u) = 2 ↔
      ∃ w, M u = some w ∧ w ≠ w') := by
  classical
  cases hM : M u with
  | none =>
    have hnf : (differenceGraph M M').neighborFinset (Sum.inl u) = {Sum.inr w'} := by
      ext y
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      cases y with
      | inl u' => simp [differenceGraph]
      | inr w => simp [differenceGraph, hM, hM', eq_comm]
    have hdeg : (differenceGraph M M').degree (Sum.inl u) = 1 := by
      rw [SimpleGraph.degree, hnf, Finset.card_singleton]
    simp [hdeg]
  | some w =>
    by_cases hww : w = w'
    · subst hww
      have hnf : (differenceGraph M M').neighborFinset (Sum.inl u) = ∅ := by
        ext y
        rw [SimpleGraph.mem_neighborFinset]
        cases y with
        | inl u' => simp [differenceGraph]
        | inr w₁ => simp [differenceGraph, hM, hM']
      have hdeg : (differenceGraph M M').degree (Sum.inl u) = 0 := by
        rw [SimpleGraph.degree, hnf, Finset.card_empty]
      simp [hdeg]
    · have hnf : (differenceGraph M M').neighborFinset (Sum.inl u) = {Sum.inr w, Sum.inr w'} := by
        ext y
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        cases y with
        | inl u' => simp [differenceGraph]
        | inr w₁ =>
          simp only [differenceGraph, hM, hM', Option.some.injEq, ne_eq, Sum.inr.injEq]
          by_cases h1 : w = w₁ <;> by_cases h2 : w' = w₁
          · exact absurd (h1.trans h2.symm) hww
          · simp [h1, h2, eq_comm]
          · simp [h1, h2, eq_comm]
          · simp [h1, h2, eq_comm]
      have hdeg : (differenceGraph M M').degree (Sum.inl u) = 2 := by
        rw [SimpleGraph.degree, hnf, Finset.card_pair (fun h => hww (Sum.inr.inj h))]
      simp [hdeg, hww]

/-- Exact degree of a woman vertex in `differenceGraph M M'` when `M'.symm w` is `some u'`. -/
theorem differenceGraph_degree_inr_of_isSome {m n : ℕ} (M M' : PartialMatching m n)
    {w : Fin n} {u' : Fin m} (hM' : M'.symm w = some u') :
    ((differenceGraph M M').degree (Sum.inr w) = 0 ↔ M.symm w = some u') ∧
    ((differenceGraph M M').degree (Sum.inr w) = 1 ↔ M.symm w = none) ∧
    ((differenceGraph M M').degree (Sum.inr w) = 2 ↔
      ∃ u, M.symm w = some u ∧ u ≠ u') := by
  classical
  cases hM : M.symm w with
  | none =>
    have hnf : (differenceGraph M M').neighborFinset (Sum.inr w) = {Sum.inl u'} := by
      ext y
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      cases y with
      | inr w' => simp [differenceGraph]
      | inl u =>
        simp only [differenceGraph, ← M.eq_some_iff, ← M'.eq_some_iff, hM, hM',
          Sum.inl.injEq, Option.some.injEq, reduceCtorEq, ne_eq]
        simp [eq_comm]
    have hdeg : (differenceGraph M M').degree (Sum.inr w) = 1 := by
      rw [SimpleGraph.degree, hnf, Finset.card_singleton]
    simp [hdeg]
  | some u =>
    by_cases huu : u = u'
    · subst huu
      have hnf : (differenceGraph M M').neighborFinset (Sum.inr w) = ∅ := by
        ext y
        rw [SimpleGraph.mem_neighborFinset]
        cases y with
        | inr w' => simp [differenceGraph]
        | inl u₁ =>
          simp [differenceGraph, ← M.eq_some_iff, ← M'.eq_some_iff, hM, hM']
      have hdeg : (differenceGraph M M').degree (Sum.inr w) = 0 := by
        rw [SimpleGraph.degree, hnf, Finset.card_empty]
      simp [hdeg]
    · have hnf : (differenceGraph M M').neighborFinset (Sum.inr w) = {Sum.inl u, Sum.inl u'} := by
        ext y
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        cases y with
        | inr w' => simp [differenceGraph]
        | inl u₁ =>
          simp only [differenceGraph, ← M.eq_some_iff, ← M'.eq_some_iff, hM, hM',
            Option.some.injEq, ne_eq, Sum.inl.injEq]
          by_cases h1 : u = u₁ <;> by_cases h2 : u' = u₁
          · exact absurd (h1.trans h2.symm) huu
          · simp [h1, h2, eq_comm]
          · simp [h1, h2, eq_comm]
          · simp [h1, h2, eq_comm]
      have hdeg : (differenceGraph M M').degree (Sum.inr w) = 2 := by
        rw [SimpleGraph.degree, hnf, Finset.card_pair (fun h => huu (Sum.inl.inj h))]
      simp [hdeg, huu]

/-! ### Property 2: Coherence of matched persons (, `main.tex:311-321`) -/

/-- Property 2, Part 1 (, `main.tex:311-313`): for `M₁ ∈ Δ₁` and `M₂ ∈ Δ₂`
in a `2-A-SMP` instance, if a man is matched in `M₁` then he is matched in `M₂`. -/
theorem matched_man_persists {m n : ℕ} (I : TwoStageArrivalInstance m n)
    {M₁ M₂ : PartialMatching m n} (hM₁ : I.IsStage1Stable M₁) (hM₂ : I.IsStage2Stable M₂)
    {u : Fin m} (hu : (M₁ u).isSome) : (M₂ u).isSome := by
  classical
  have hM₂' : I.stage2.IsStable M₂ := (I.isStage2Stable_iff M₂).1 hM₂
  have hdom₁ := ((I.prefs.isStable_restrict_iff M₁).1 hM₁).1
  have hnb₁ := ((I.prefs.isStable_restrict_iff M₁).1 hM₁).2
  -- Consider men `x` matched in `M₁` who strictly prefer `M₁ x` to `M₂ x` (including unmatched).
  let S : Finset (Fin m) := Finset.univ.filter fun x =>
    (M₁ x).isSome ∧ I.stage2.propRank x (M₁ x) < I.stage2.propRank x (M₂ x)
  have hstep : ∀ x ∈ S, ∃ w u',
      M₁ x = some w ∧ w ∈ I.W₁ ∧ M₂.symm w = some u' ∧
      I.prefs.womenRank w u' < I.prefs.womenRank w x ∧ u' ∈ S := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hx.1
    have hwW₁ : w ∈ I.W₁ := (hdom₁ x w hw).2
    have hlt₂ : I.stage2.propRank x (some w) < I.stage2.propRank x (M₂ x) := hw ▸ hx.2
    -- By stability of `M₂`, `w` must be matched in `M₂` to some `u'` she strictly prefers to `x`.
    cases hM₂w : M₂.symm w with
    | none =>
      exfalso
      refine hM₂'.2 x w ⟨hlt₂, ?_⟩
      rw [hM₂w, I.stage2.recvRank_some_lt_none_iff]
      exact I.prefs.mem_toIncomplete_recvPref w x
    | some u' =>
      have hw_pref : I.prefs.womenRank w u' < I.prefs.womenRank w x := by
        by_contra hnot
        have hle : I.prefs.womenRank w x ≤ I.prefs.womenRank w u' := not_lt.1 hnot
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hxu' : x = u' := I.prefs.womenRank_injective w heq
          rw [hxu', M₂.eq_some_iff.1 hM₂w] at hlt₂
          exact lt_irrefl _ hlt₂
        · refine hM₂'.2 x w ⟨hlt₂, ?_⟩
          rw [hM₂w, I.stage2_recvRank_some, I.stage2_recvRank_some]
          exact hlt
      -- By stability of `M₁` on `(U, W₁)`, `u'` must be matched in `M₁` to some `w'` he prefers
      -- to `w = M₂ u'`.
      cases hM₁u' : M₁ u' with
      | none =>
        exfalso
        exact hnb₁ u' (Finset.mem_univ u') w hwW₁
          ⟨Or.inl hM₁u', Or.inr ⟨x, M₁.eq_some_iff.2 hw, hw_pref⟩⟩
      | some w' =>
        have hu'_pref : I.prefs.menRank u' w' < I.prefs.menRank u' w := by
          by_contra hnot
          have hle : I.prefs.menRank u' w ≤ I.prefs.menRank u' w' := not_lt.1 hnot
          rcases eq_or_lt_of_le hle with heq | hlt
          · have hww' : w = w' := I.prefs.menRank_injective u' heq
            have hxu' : x = u' := M₁.inj hw (hww' ▸ hM₁u')
            exact lt_irrefl _ (hxu' ▸ hw_pref)
          · exact hnb₁ u' (Finset.mem_univ u') w hwW₁
              ⟨Or.inr ⟨w', hM₁u', hlt⟩, Or.inr ⟨x, M₁.eq_some_iff.2 hw, hw_pref⟩⟩
        refine ⟨w, u', hw, hwW₁, hM₂w, hw_pref, ?_⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by simp [hM₁u'], ?_⟩
        rw [hM₁u', M₂.eq_some_iff.1 hM₂w, I.stage2_propRank_some, I.stage2_propRank_some]
        exact hu'_pref
  -- Define `f : S → S` by `x ↦ M₂⁻¹(M₁ x)`. It is injective on finite `S`, hence surjective!
  let f : {x // x ∈ S} → {x // x ∈ S} := fun ⟨x, hx⟩ =>
    let w := (M₁ x).get (Finset.mem_filter.1 hx).2.1
    have hw_eq : M₁ x = some w := (Option.some_get _).symm
    let h := hstep x hx
    ⟨h.choose_spec.choose, h.choose_spec.choose_spec.2.2.2.2⟩
  have hf_rel : ∀ a : {x // x ∈ S},
      ∃ w, M₁ a.1 = some w ∧ M₂.symm w = some (f a).1 := by
    intro ⟨x, hx⟩
    have h := hstep x hx
    exact ⟨h.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.2.1⟩
  have hf_inj : Function.Injective f := by
    intro a b hEq
    obtain ⟨wa, hM₁a, hM₂a⟩ := hf_rel a
    obtain ⟨wb, hM₁b, hM₂b⟩ := hf_rel b
    have hwa_wb : wa = wb := M₂.symm.inj hM₂a (hEq ▸ hM₂b)
    exact Subtype.ext (M₁.inj hM₁a (hwa_wb ▸ hM₁b))
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.1 hf_inj
  -- Now if `M₂ u = none`, then `u ∈ S`, so `u = f a` for some `a`, implying `M₂ u` is `some`!
  by_contra hnone
  rw [Option.not_isSome_iff_eq_none] at hnone
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hu
  have huS : u ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hu, ?_⟩
    rw [hw, hnone, I.stage2_propRank_some, I.stage2_propRank_none]
    exact (I.prefs.menRank u w).isLt
  obtain ⟨a, ha⟩ := hf_surj ⟨u, huS⟩
  obtain ⟨wa, _, hM₂a⟩ := hf_rel a
  have hM₂u : M₂ u = some wa := M₂.eq_some_iff.1 (by simpa [ha] using hM₂a)
  simp [hnone] at hM₂u

/-- Property 2, Part 2 (, `main.tex:311-313`): for `M₁ ∈ Δ₁` and `M₂ ∈ Δ₂`
in a `2-A-SMP` instance, if a stage-1 woman `w ∈ W₁` is unmatched in `M₁` then she is unmatched
in `M₂`. -/
theorem unmatched_woman_persists {m n : ℕ} (I : TwoStageArrivalInstance m n)
    {M₁ M₂ : PartialMatching m n} (hM₁ : I.IsStage1Stable M₁) (hM₂ : I.IsStage2Stable M₂)
    {w : Fin n} (hwW₁ : w ∈ I.W₁) (hw : M₁.symm w = none) : M₂.symm w = none := by
  classical
  have hM₂' : I.stage2.IsStable M₂ := (I.isStage2Stable_iff M₂).1 hM₂
  have hdom₁ := ((I.prefs.isStable_restrict_iff M₁).1 hM₁).1
  have hnb₁ := ((I.prefs.isStable_restrict_iff M₁).1 hM₁).2
  -- Consider stage-1 women `y ∈ W₁` matched in `M₂` who strictly prefer `M₂⁻¹ y` to `M₁⁻¹ y`.
  let T : Finset (Fin n) := I.W₁.filter fun y =>
    (M₂.symm y).isSome ∧ I.stage1.recvRank y (M₂.symm y) < I.stage1.recvRank y (M₁.symm y)
  have hstep : ∀ y ∈ T, ∃ u y',
      M₂.symm y = some u ∧ M₁ u = some y' ∧ y' ∈ T := by
    intro y hy
    simp only [T, Finset.mem_filter] at hy
    obtain ⟨hyW₁, hy_some, hlt₁⟩ := hy
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hy_some
    -- By stability of `M₁`, `u` must be matched in `M₁` to some `y' ∈ W₁` he prefers to `y`.
    cases hM₁u : M₁ u with
    | none =>
      exfalso
      refine hM₁.2 u y ⟨?_, hu ▸ hlt₁⟩
      rw [hM₁u, I.stage1.propRank_some_lt_none_iff]
      exact (I.prefs.mem_restrict_propPref_iff u y).2 ⟨Finset.mem_univ u, hyW₁⟩
    | some y' =>
      have hy'W₁ : y' ∈ I.W₁ := (hdom₁ u y' hM₁u).2
      have hu_pref : I.prefs.menRank u y' < I.prefs.menRank u y := by
        by_contra hnot
        have hle : I.prefs.menRank u y ≤ I.prefs.menRank u y' := not_lt.1 hnot
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hyy' : y = y' := I.prefs.menRank_injective u heq
          have hM₁y : M₁.symm y = some u := M₁.eq_some_iff.2 (hyy' ▸ hM₁u)
          rw [hu, hM₁y] at hlt₁
          exact lt_irrefl _ hlt₁
        · refine hM₁.2 u y ⟨?_, hu ▸ hlt₁⟩
          rw [hM₁u, I.stage1_propRank_lt_iff hyW₁ hy'W₁]
          exact hlt
      -- By stability of `M₂`, `y'` must be matched in `M₂` to some `u'` she prefers to `u`.
      cases hM₂y' : M₂.symm y' with
      | none =>
        exfalso
        refine hM₂'.2 u y' ⟨?_, ?_⟩
        · rw [M₂.eq_some_iff.1 hu, I.stage2_propRank_some, I.stage2_propRank_some]
          exact hu_pref
        · rw [hM₂y', I.stage2.recvRank_some_lt_none_iff]
          exact I.prefs.mem_toIncomplete_recvPref y' u
      | some u' =>
        have hy'_pref : I.prefs.womenRank y' u' < I.prefs.womenRank y' u := by
          by_contra hnot
          have hle : I.prefs.womenRank y' u ≤ I.prefs.womenRank y' u' := not_lt.1 hnot
          rcases eq_or_lt_of_le hle with heq | hlt
          · have huu' : u = u' := I.prefs.womenRank_injective y' heq
            have hyy' : y = y' := Option.some.inj
              ((M₂.eq_some_iff.1 hu).symm.trans (huu' ▸ M₂.eq_some_iff.1 hM₂y'))
            exact lt_irrefl _ (hyy' ▸ hu_pref)
          · refine hM₂'.2 u y' ⟨?_, ?_⟩
            · rw [M₂.eq_some_iff.1 hu, I.stage2_propRank_some, I.stage2_propRank_some]
              exact hu_pref
            · rw [hM₂y', I.stage2_recvRank_some, I.stage2_recvRank_some]
              exact hlt
        refine ⟨u, y', hu, hM₁u, ?_⟩
        simp only [T, Finset.mem_filter]
        refine ⟨hy'W₁, by simp [hM₂y'], ?_⟩
        rw [hM₂y', M₁.eq_some_iff.2 hM₁u, I.stage1_recvRank_lt_iff hy'W₁]
        exact hy'_pref
  let g : {y // y ∈ T} → {y // y ∈ T} := fun ⟨y, hy⟩ =>
    let h := hstep y hy
    ⟨h.choose_spec.choose, h.choose_spec.choose_spec.2.2⟩
  have hg_rel : ∀ a : {y // y ∈ T},
      ∃ u, M₂.symm a.1 = some u ∧ M₁ u = some (g a).1 := by
    intro ⟨y, hy⟩
    have h := hstep y hy
    exact ⟨h.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1⟩
  have hg_inj : Function.Injective g := by
    intro a b hEq
    obtain ⟨ua, hM₂a, hM₁a⟩ := hg_rel a
    obtain ⟨ub, hM₂b, hM₁b⟩ := hg_rel b
    have hua_ub : ua = ub := M₁.inj hM₁a (hEq ▸ hM₁b)
    exact Subtype.ext (M₂.symm.inj hM₂a (hua_ub ▸ hM₂b))
  have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.1 hg_inj
  by_contra hne
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hne
  have hwT : w ∈ T := by
    simp only [T, Finset.mem_filter]
    refine ⟨hwW₁, by simp [hu], ?_⟩
    rw [hu, hw, I.stage1.recvRank_some_lt_none_iff]
    exact (I.prefs.mem_restrict_recvPref_iff w u).2 ⟨hwW₁, Finset.mem_univ u⟩
  obtain ⟨a, ha⟩ := hg_surj ⟨w, hwT⟩
  obtain ⟨ua, _, hM₁a⟩ := hg_rel a
  have hM₁w : M₁.symm w = some ua := M₁.eq_some_iff.2 (by simpa [ha] using hM₁a)
  simp [hw] at hM₁w

/-! ### Lemma 2: Cycles and paths in the difference graph -/

/-- The set of men matched in both `M₁` and `M₂` who strictly prefer their `M₁`-partner to their
`M₂`-partner (which equals the set of men in Type II cycles of `G(M₁, M₂)`). -/
@[expose] def typeIIMen {m n : ℕ} (I : CompleteInstance m n)
    (M₁ M₂ : PartialMatching m n) : Finset (Fin m) :=
  Finset.univ.filter fun u =>
    ∃ w₁ w₂, M₁ u = some w₁ ∧ M₂ u = some w₂ ∧ I.menRank u w₁ < I.menRank u w₂

/-- The set of women matched in both `M₁` and `M₂` who strictly prefer their `M₂`-partner to
their `M₁`-partner (which equals the set of women in Type II cycles of `G(M₁, M₂)`). -/
@[expose] def typeIIWomen {m n : ℕ} (I : CompleteInstance m n)
    (M₁ M₂ : PartialMatching m n) : Finset (Fin n) :=
  Finset.univ.filter fun w =>
    ∃ u₁ u₂, M₁.symm w = some u₁ ∧ M₂.symm w = some u₂ ∧ I.womenRank w u₂ < I.womenRank w u₁

theorem mem_typeIIMen {m n : ℕ} {I : CompleteInstance m n} {M₁ M₂ : PartialMatching m n}
    {u : Fin m} :
    u ∈ typeIIMen I M₁ M₂ ↔
      ∃ w₁ w₂, M₁ u = some w₁ ∧ M₂ u = some w₂ ∧ I.menRank u w₁ < I.menRank u w₂ := by
  simp [typeIIMen]

theorem mem_typeIIWomen {m n : ℕ} {I : CompleteInstance m n} {M₁ M₂ : PartialMatching m n}
    {w : Fin n} :
    w ∈ typeIIWomen I M₁ M₂ ↔
      ∃ u₁ u₂, M₁.symm w = some u₁ ∧ M₂.symm w = some u₂ ∧
        I.womenRank w u₂ < I.womenRank w u₁ := by
  simp [typeIIWomen]

/-- Key propagation step for Type II cycles: if man `u ∈ typeIIMen`, his `M₁`-partner `w` belongs
to `typeIIWomen`, and `w`'s `M₂`-partner `u'` belongs to `typeIIMen`. -/
theorem typeII_step_man {m n : ℕ} (I : TwoStageArrivalInstance m n)
    {M₁ M₂ : PartialMatching m n} (hM₁ : I.IsStage1Stable M₁) (hM₂ : I.IsStage2Stable M₂)
    {u : Fin m} (hu : u ∈ typeIIMen I.prefs M₁ M₂) :
    ∃ w u', M₁ u = some w ∧ M₂.symm w = some u' ∧
      w ∈ typeIIWomen I.prefs M₁ M₂ ∧ u' ∈ typeIIMen I.prefs M₁ M₂ := by
  have hM₂' := (I.isStage2Stable_iff M₂).1 hM₂
  have hdom₁ := ((I.prefs.isStable_restrict_iff M₁).1 hM₁).1
  have hnb₁ := ((I.prefs.isStable_restrict_iff M₁).1 hM₁).2
  obtain ⟨w, w₂, hM₁u, hM₂u, hlt⟩ := mem_typeIIMen.1 hu
  have hwW₁ : w ∈ I.W₁ := (hdom₁ u w hM₁u).2
  cases hM₂w : M₂.symm w with
  | none =>
    exfalso
    refine hM₂'.2 u w ⟨?_, ?_⟩
    · rw [hM₂u, I.stage2_propRank_some, I.stage2_propRank_some]
      exact hlt
    · rw [hM₂w, I.stage2.recvRank_some_lt_none_iff]
      exact I.prefs.mem_toIncomplete_recvPref w u
  | some u' =>
    have hw_pref : I.prefs.womenRank w u' < I.prefs.womenRank w u := by
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.1 hnot) with heq | hltw
      · have huu' : u = u' := I.prefs.womenRank_injective w heq
        have hww₂ : w = w₂ := Option.some.inj ((M₂.eq_some_iff.1 (huu' ▸ hM₂w)).symm.trans hM₂u)
        exact lt_irrefl _ (hww₂ ▸ hlt)
      · refine hM₂'.2 u w ⟨?_, ?_⟩
        · rw [hM₂u, I.stage2_propRank_some, I.stage2_propRank_some]
          exact hlt
        · rw [hM₂w, I.stage2_recvRank_some, I.stage2_recvRank_some]
          exact hltw
    cases hM₁u' : M₁ u' with
    | none =>
      exfalso
      exact hnb₁ u' (Finset.mem_univ u') w hwW₁
        ⟨Or.inl hM₁u', Or.inr ⟨u, M₁.eq_some_iff.2 hM₁u, hw_pref⟩⟩
    | some w' =>
      have hu'_pref : I.prefs.menRank u' w' < I.prefs.menRank u' w := by
        by_contra hnot
        rcases eq_or_lt_of_le (not_lt.1 hnot) with heq | hltu'
        · have hww' : w = w' := I.prefs.menRank_injective u' heq
          have huu' : u = u' := M₁.inj hM₁u (hww' ▸ hM₁u')
          exact lt_irrefl _ (huu' ▸ hw_pref)
        · exact hnb₁ u' (Finset.mem_univ u') w hwW₁
            ⟨Or.inr ⟨w', hM₁u', hltu'⟩, Or.inr ⟨u, M₁.eq_some_iff.2 hM₁u, hw_pref⟩⟩
      exact ⟨w, u', hM₁u, hM₂w,
        mem_typeIIWomen.2 ⟨u, u', M₁.eq_some_iff.2 hM₁u, hM₂w, hw_pref⟩,
        mem_typeIIMen.2 ⟨w', w, hM₁u', M₂.eq_some_iff.1 hM₂w, hu'_pref⟩⟩

/-- Key propagation step for Type II cycles from a woman: if `w ∈ typeIIWomen`, her `M₂`-partner
belongs to `typeIIMen`, and her `M₁`-partner belongs to `typeIIMen`. -/
theorem typeII_closed_adj {m n : ℕ} (I : TwoStageArrivalInstance m n)
    {M₁ M₂ : PartialMatching m n} (hM₁ : I.IsStage1Stable M₁) (hM₂ : I.IsStage2Stable M₂) :
    ∀ x y : Fin m ⊕ Fin n, (differenceGraph M₁ M₂).Adj x y →
      (((∃ u, x = Sum.inl u ∧ u ∈ typeIIMen I.prefs M₁ M₂) ∨
        (∃ w, x = Sum.inr w ∧ w ∈ typeIIWomen I.prefs M₁ M₂)) ↔
       ((∃ u, y = Sum.inl u ∧ u ∈ typeIIMen I.prefs M₁ M₂) ∨
        (∃ w, y = Sum.inr w ∧ w ∈ typeIIWomen I.prefs M₁ M₂))) := by
  classical
  -- First show `M₁` and `M₂` map `typeIIMen` bijectively to `typeIIWomen` (and to each other).
  let f : {u // u ∈ typeIIMen I.prefs M₁ M₂} → {u // u ∈ typeIIMen I.prefs M₁ M₂} := fun a =>
    let h := typeII_step_man I hM₁ hM₂ a.2
    ⟨h.choose_spec.choose, h.choose_spec.choose_spec.2.2.2⟩
  have hf_rel : ∀ a : {u // u ∈ typeIIMen I.prefs M₁ M₂},
      ∃ w, M₁ a.1 = some w ∧ M₂.symm w = some (f a).1 ∧ w ∈ typeIIWomen I.prefs M₁ M₂ := by
    intro a
    have h := typeII_step_man I hM₁ hM₂ a.2
    exact ⟨h.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1,
      h.choose_spec.choose_spec.2.2.1⟩
  have hf_inj : Function.Injective f := by
    intro a b hEq
    obtain ⟨wa, h1a, h2a, -⟩ := hf_rel a
    obtain ⟨wb, h1b, h2b, -⟩ := hf_rel b
    exact Subtype.ext (M₁.inj h1a ((M₂.symm.inj h2a (hEq ▸ h2b)) ▸ h1b))
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.1 hf_inj
  -- Helper: every `w ∈ typeIIWomen` has both `M₂.symm w` and `M₁.symm w` in `typeIIMen`.
  have hw_to_u : ∀ w ∈ typeIIWomen I.prefs M₁ M₂,
      ∀ u, (M₁ u = some w ∨ M₂ u = some w) → u ∈ typeIIMen I.prefs M₁ M₂ := by
    intro w hw u hmem
    obtain ⟨u₁, u₂, hM₁w, hM₂w, hw_pref⟩ := mem_typeIIWomen.1 hw
    have hdom₁ := ((I.prefs.isStable_restrict_iff M₁).1 hM₁).1
    have hnb₁ := ((I.prefs.isStable_restrict_iff M₁).1 hM₁).2
    have hwW₁ : w ∈ I.W₁ := (hdom₁ u₁ w (M₁.eq_some_iff.1 hM₁w)).2
    have hu₂_mem : u₂ ∈ typeIIMen I.prefs M₁ M₂ := by
      cases hM₁u₂ : M₁ u₂ with
      | none =>
        exfalso
        exact hnb₁ u₂ (Finset.mem_univ u₂) w hwW₁ ⟨Or.inl hM₁u₂, Or.inr ⟨u₁, hM₁w, hw_pref⟩⟩
      | some w' =>
        have hlt : I.prefs.menRank u₂ w' < I.prefs.menRank u₂ w := by
          by_contra hnot
          rcases eq_or_lt_of_le (not_lt.1 hnot) with heq | hlt'
          · have hww' : w = w' := I.prefs.menRank_injective u₂ heq
            have hu₁₂ : u₁ = u₂ := M₁.inj (M₁.eq_some_iff.1 hM₁w) (hww' ▸ hM₁u₂)
            exact lt_irrefl _ (hu₁₂ ▸ hw_pref)
          · exact hnb₁ u₂ (Finset.mem_univ u₂) w hwW₁
              ⟨Or.inr ⟨w', hM₁u₂, hlt'⟩, Or.inr ⟨u₁, hM₁w, hw_pref⟩⟩
        exact mem_typeIIMen.2 ⟨w', w, hM₁u₂, M₂.eq_some_iff.1 hM₂w, hlt⟩
    rcases hmem with hM₁u | hM₂u
    · obtain ⟨a, ha⟩ := hf_surj ⟨u₂, hu₂_mem⟩
      obtain ⟨wa, h1a, h2a, -⟩ := hf_rel a
      have h2a' : M₂ u₂ = some wa := by
        have hfa : (f a).1 = u₂ := congrArg Subtype.val ha
        exact M₂.eq_some_iff.1 (hfa ▸ h2a)
      have hwa : wa = w := Option.some.inj (h2a'.symm.trans (M₂.eq_some_iff.1 hM₂w))
      have hua : a.1 = u := M₁.inj (hwa ▸ h1a) hM₁u
      exact hua ▸ a.2
    · have huu₂ : u = u₂ := M₂.inj hM₂u (M₂.eq_some_iff.1 hM₂w)
      exact huu₂ ▸ hu₂_mem
  have hu_to_w : ∀ u ∈ typeIIMen I.prefs M₁ M₂,
      ∀ w, (M₁ u = some w ∨ M₂ u = some w) → w ∈ typeIIWomen I.prefs M₁ M₂ := by
    intro u hu w hmem
    rcases hmem with hM₁u | hM₂u
    · obtain ⟨w', _, h1, _, hw', _⟩ := typeII_step_man I hM₁ hM₂ hu
      exact Option.some.inj (hM₁u.symm.trans h1) ▸ hw'
    · obtain ⟨a, ha⟩ := hf_surj ⟨u, hu⟩
      obtain ⟨wa, _, h2a, hwa⟩ := hf_rel a
      have h2a' : M₂ u = some wa := by
        have hfa : (f a).1 = u := congrArg Subtype.val ha
        exact M₂.eq_some_iff.1 (hfa ▸ h2a)
      have hwa_eq : wa = w := Option.some.inj (h2a'.symm.trans hM₂u)
      exact hwa_eq ▸ hwa
  -- Now prove the iff for any adjacent `x, y`.
  intro x y hxy
  cases x with
  | inl u =>
    cases y with
    | inl u' => exact False.elim hxy
    | inr w =>
      have hpair : M₁ u = some w ∨ M₂ u = some w := by
        have hsym := (differenceGraph_adj_inl_inr M₁ M₂ u w).1 hxy
        rw [Finset.mem_symmDiff] at hsym
        rcases hsym with h | h
        · exact Or.inl (mem_matchingEdges.1 h.1)
        · exact Or.inr (mem_matchingEdges.1 h.1)
      simp only [Sum.inl.injEq, exists_eq_left', reduceCtorEq, false_and, exists_false, or_false,
        false_or, Sum.inr.injEq]
      exact ⟨fun hu => hu_to_w u hu w hpair, fun hw => hw_to_u w hw u hpair⟩
  | inr w =>
    cases y with
    | inr w' => exact False.elim hxy
    | inl u =>
      have hpair : M₁ u = some w ∨ M₂ u = some w := by
        have hsym := (differenceGraph_adj_inr_inl M₁ M₂ w u).1 hxy
        rw [Finset.mem_symmDiff] at hsym
        rcases hsym with h | h
        · exact Or.inl (mem_matchingEdges.1 h.1)
        · exact Or.inr (mem_matchingEdges.1 h.1)
      simp only [Sum.inr.injEq, exists_eq_left', reduceCtorEq, false_and, exists_false, false_or,
        or_false, Sum.inl.injEq]
      exact ⟨fun hw => hw_to_u w hw u hpair, fun hu => hu_to_w u hu w hpair⟩

/-- Predicate: vertex `x` lies in the Type II set `typeIIMen ⊕ typeIIWomen`. -/
@[expose] def IsTypeIIVertex {m n : ℕ} (I : CompleteInstance m n)
    (M₁ M₂ : PartialMatching m n) (x : Fin m ⊕ Fin n) : Prop :=
  match x with
  | Sum.inl u => u ∈ typeIIMen I M₁ M₂
  | Sum.inr w => w ∈ typeIIWomen I M₁ M₂

/-- Type II membership is invariant along reachability in `differenceGraph M₁ M₂`. -/
theorem isTypeIIVertex_iff_of_reachable {m n : ℕ} (I : TwoStageArrivalInstance m n)
    {M₁ M₂ : PartialMatching m n} (hM₁ : I.IsStage1Stable M₁) (hM₂ : I.IsStage2Stable M₂)
    {x y : Fin m ⊕ Fin n} (h : (differenceGraph M₁ M₂).Reachable x y) :
    IsTypeIIVertex I.prefs M₁ M₂ x ↔ IsTypeIIVertex I.prefs M₁ M₂ y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Iff.rfl
  | @cons a b c hab _ ih =>
    have hstep := typeII_closed_adj I hM₁ hM₂ a b hab
    have hiff : ∀ z, IsTypeIIVertex I.prefs M₁ M₂ z ↔
        (∃ u, z = Sum.inl u ∧ u ∈ typeIIMen I.prefs M₁ M₂) ∨
        (∃ w, z = Sum.inr w ∧ w ∈ typeIIWomen I.prefs M₁ M₂) := by
      rintro (u | w) <;> simp [IsTypeIIVertex]
    exact ((hiff a).trans (hstep.trans (hiff b).symm)).trans ih

/-- A connected component `C` of `G(M₁, M₂)` is a *cycle component* when every vertex in `C` has
degree `2`. -/
@[expose] def IsCycleComponent {m n : ℕ} {M₁ M₂ : PartialMatching m n}
    (C : (differenceGraph M₁ M₂).ConnectedComponent) : Prop :=
  ∀ x : Fin m ⊕ Fin n, x ∈ C → (differenceGraph M₁ M₂).degree x = 2

/-- A connected component `C` of `G(M₁, M₂)` is a *path (chain) component* when it contains at
least one degree-`1` endpoint vertex. -/
@[expose] def IsPathComponent {m n : ℕ} {M₁ M₂ : PartialMatching m n}
    (C : (differenceGraph M₁ M₂).ConnectedComponent) : Prop :=
  ∃ x : Fin m ⊕ Fin n, x ∈ C ∧ (differenceGraph M₁ M₂).degree x = 1

/-- Type I preference condition (`main.tex:362`): every man in `C` strictly prefers `M₂` to `M₁`,
and every woman in `C` strictly prefers `M₁` to `M₂`. -/
@[expose] def IsTypeIComponent {m n : ℕ} (I : CompleteInstance m n)
    {M₁ M₂ : PartialMatching m n} (C : (differenceGraph M₁ M₂).ConnectedComponent) : Prop :=
  (∀ u : Fin m, Sum.inl u ∈ C →
    ∃ w₁ w₂, M₁ u = some w₁ ∧ M₂ u = some w₂ ∧ I.menRank u w₂ < I.menRank u w₁) ∧
  (∀ w : Fin n, Sum.inr w ∈ C →
    ∃ u₁ u₂, M₁.symm w = some u₁ ∧ M₂.symm w = some u₂ ∧
      I.womenRank w u₁ < I.womenRank w u₂)

/-- Type II preference condition (`main.tex:363`): every man in `C` strictly prefers `M₁` to `M₂`,
and every woman in `C` strictly prefers `M₂` to `M₁`. -/
@[expose] def IsTypeIIComponent {m n : ℕ} (I : CompleteInstance m n)
    {M₁ M₂ : PartialMatching m n} (C : (differenceGraph M₁ M₂).ConnectedComponent) : Prop :=
  (∀ u : Fin m, Sum.inl u ∈ C → u ∈ typeIIMen I M₁ M₂) ∧
  (∀ w : Fin n, Sum.inr w ∈ C → w ∈ typeIIWomen I M₁ M₂)

/-- Every non-isolated connected component of `differenceGraph M₁ M₂` is either a cycle component
(all vertices of degree `2`) or a path component (has a degree-`1` vertex). -/
theorem cycle_or_path_of_nonisolated {m n : ℕ} {M₁ M₂ : PartialMatching m n}
    (C : (differenceGraph M₁ M₂).ConnectedComponent)
    (hnon : ∃ x : Fin m ⊕ Fin n, x ∈ C ∧ 0 < (differenceGraph M₁ M₂).degree x) :
    IsCycleComponent C ∨ IsPathComponent C := by
  by_cases hall : ∀ x, x ∈ C → (differenceGraph M₁ M₂).degree x = 2
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨x, hxC, hxne⟩ := hall
    have hle := differenceGraph_degree_le_two M₁ M₂ x
    have hpos : 0 < (differenceGraph M₁ M₂).degree x := by
      obtain ⟨y, hyC, hypos⟩ := hnon
      by_contra h0
      have hdeg0 : (differenceGraph M₁ M₂).degree x = 0 := by omega
      have hreach : (differenceGraph M₁ M₂).Reachable x y :=
        SimpleGraph.ConnectedComponent.exact (hxC.trans hyC.symm)
      obtain ⟨p⟩ := hreach
      cases p with
      | nil => omega
      | cons hab _ =>
        have hmem : _ ∈ (differenceGraph M₁ M₂).neighborFinset x :=
          (SimpleGraph.mem_neighborFinset _ _ _).2 hab
        have hpos' : 0 < ((differenceGraph M₁ M₂).neighborFinset x).card :=
          Finset.card_pos.2 ⟨_, hmem⟩
        rw [← SimpleGraph.degree, hdeg0] at hpos'
        exact Nat.lt_irrefl 0 hpos'
    exact ⟨x, hxC, by omega⟩

/-- **Lemma 2** (, `main.tex:358-370`): on a regular `2-A-SMP` instance
with `M₁ ∈ Δ₁` and `M₂ ∈ Δ₂`:
1. Every cycle component of `G(M₁, M₂)` is either Type I or Type II (and not both).
2. Every path component of `G(M₁, M₂)` has all extremal edges (incident to degree-1 endpoints)
   in `M₂ \ M₁`, and every internal (degree-2) man strictly prefers his `M₂`-partner to his
   `M₁`-partner while every internal (degree-2) woman strictly prefers her `M₁`-partner to her
   `M₂`-partner. -/
theorem differenceGraph_structure {m n : ℕ} (I : TwoStageArrivalInstance m n)
    (hreg : I.IsRegular) {M₁ M₂ : PartialMatching m n}
    (hM₁ : I.IsStage1Stable M₁) (hM₂ : I.IsStage2Stable M₂) :
    (∀ C : (differenceGraph M₁ M₂).ConnectedComponent, IsCycleComponent C →
      (IsTypeIComponent I.prefs C ∨ IsTypeIIComponent I.prefs C) ∧
      ¬ (IsTypeIComponent I.prefs C ∧ IsTypeIIComponent I.prefs C)) ∧
    (∀ C : (differenceGraph M₁ M₂).ConnectedComponent, IsPathComponent C →
      (∀ x y : Fin m ⊕ Fin n, x ∈ C → (differenceGraph M₁ M₂).degree x = 1 →
        (differenceGraph M₁ M₂).Adj x y →
        match x, y with
        | Sum.inl u, Sum.inr w => M₂ u = some w ∧ M₁ u = none
        | Sum.inr w, Sum.inl u => M₂.symm w = some u ∧ M₁.symm w = none
        | _, _ => False) ∧
      (∀ u : Fin m, Sum.inl u ∈ C → (differenceGraph M₁ M₂).degree (Sum.inl u) = 2 →
        ∃ w₁ w₂, M₁ u = some w₁ ∧ M₂ u = some w₂ ∧ I.prefs.menRank u w₂ < I.prefs.menRank u w₁) ∧
      (∀ w : Fin n, Sum.inr w ∈ C → (differenceGraph M₁ M₂).degree (Sum.inr w) = 2 →
        ∃ u₁ u₂, M₁.symm w = some u₁ ∧ M₂.symm w = some u₂ ∧
          I.prefs.womenRank w u₁ < I.prefs.womenRank w u₂)) := by
  have hmn : m = n := hreg.2.symm
  have hM₂_man : ∀ u : Fin m, (M₂ u).isSome :=
    fun u => I.prefs.isSome_of_isStable_of_le hM₂ (le_of_eq hmn) u
  have hM₂_woman : ∀ w : Fin n, (M₂.symm w).isSome :=
    fun w => I.prefs.isSome_symm_of_isStable_of_le hM₂ (le_of_eq hmn.symm) w
  -- Every Type II vertex has degree 2.
  have hdeg2_of_typeII : ∀ x : Fin m ⊕ Fin n, IsTypeIIVertex I.prefs M₁ M₂ x →
      (differenceGraph M₁ M₂).degree x = 2 := by
    rintro (u | w) hx
    · obtain ⟨w₁, w₂, h1, h2, hlt⟩ := mem_typeIIMen.1 hx
      exact (differenceGraph_degree_inl_of_isSome M₁ M₂ h2).2.2.2
        ⟨w₁, h1, fun heq => lt_irrefl _ (heq ▸ hlt)⟩
    · obtain ⟨u₁, u₂, h1, h2, hlt⟩ := mem_typeIIWomen.1 hx
      exact (differenceGraph_degree_inr_of_isSome M₁ M₂ h2).2.2.2
        ⟨u₁, h1, fun heq => lt_irrefl _ (heq ▸ hlt)⟩
  -- For any degree-2 vertex NOT in Type II, it strictly prefers the Type I direction.
  have htypeI_man : ∀ u : Fin m, (differenceGraph M₁ M₂).degree (Sum.inl u) = 2 →
      ¬ IsTypeIIVertex I.prefs M₁ M₂ (Sum.inl u) →
      ∃ w₁ w₂, M₁ u = some w₁ ∧ M₂ u = some w₂ ∧ I.prefs.menRank u w₂ < I.prefs.menRank u w₁ := by
    intro u hdeg hnot
    obtain ⟨w₂, hw₂⟩ := Option.isSome_iff_exists.1 (hM₂_man u)
    obtain ⟨w₁, hw₁, hne⟩ := (differenceGraph_degree_inl_of_isSome M₁ M₂ hw₂).2.2.1 hdeg
    refine ⟨w₁, w₂, hw₁, hw₂, ?_⟩
    rcases lt_trichotomy (I.prefs.menRank u w₂) (I.prefs.menRank u w₁) with hlt | heq | hgt
    · exact hlt
    · exact absurd (I.prefs.menRank_injective u heq).symm hne
    · exact absurd (mem_typeIIMen.2 ⟨w₁, w₂, hw₁, hw₂, hgt⟩) hnot
  have htypeI_woman : ∀ w : Fin n, (differenceGraph M₁ M₂).degree (Sum.inr w) = 2 →
      ¬ IsTypeIIVertex I.prefs M₁ M₂ (Sum.inr w) →
      ∃ u₁ u₂, M₁.symm w = some u₁ ∧ M₂.symm w = some u₂ ∧
        I.prefs.womenRank w u₁ < I.prefs.womenRank w u₂ := by
    intro w hdeg hnot
    obtain ⟨u₂, hu₂⟩ := Option.isSome_iff_exists.1 (hM₂_woman w)
    obtain ⟨u₁, hu₁, hne⟩ := (differenceGraph_degree_inr_of_isSome M₁ M₂ hu₂).2.2.1 hdeg
    refine ⟨u₁, u₂, hu₁, hu₂, ?_⟩
    rcases lt_trichotomy (I.prefs.womenRank w u₁) (I.prefs.womenRank w u₂) with hlt | heq | hgt
    · exact hlt
    · exact absurd (I.prefs.womenRank_injective w heq) hne
    · exact absurd (mem_typeIIWomen.2 ⟨u₁, u₂, hu₁, hu₂, hgt⟩) hnot
  constructor
  · -- Part 1: Cycle components.
    intro C hC
    obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
    have hx₀_mem : x₀ ∈ C := hx₀
    constructor
    · by_cases hII : IsTypeIIVertex I.prefs M₁ M₂ x₀
      · right
        constructor
        · intro u hu
          have hreach := SimpleGraph.ConnectedComponent.exact (hx₀_mem.trans hu.symm)
          exact (isTypeIIVertex_iff_of_reachable I hM₁ hM₂ hreach).1 hII
        · intro w hw
          have hreach := SimpleGraph.ConnectedComponent.exact (hx₀_mem.trans hw.symm)
          exact (isTypeIIVertex_iff_of_reachable I hM₁ hM₂ hreach).1 hII
      · left
        constructor
        · intro u hu
          have hreach := SimpleGraph.ConnectedComponent.exact (hx₀_mem.trans hu.symm)
          have hnot : ¬ IsTypeIIVertex I.prefs M₁ M₂ (Sum.inl u) :=
            fun h => hII ((isTypeIIVertex_iff_of_reachable I hM₁ hM₂ hreach).2 h)
          exact htypeI_man u (hC _ hu) hnot
        · intro w hw
          have hreach := SimpleGraph.ConnectedComponent.exact (hx₀_mem.trans hw.symm)
          have hnot : ¬ IsTypeIIVertex I.prefs M₁ M₂ (Sum.inr w) :=
            fun h => hII ((isTypeIIVertex_iff_of_reachable I hM₁ hM₂ hreach).2 h)
          exact htypeI_woman w (hC _ hw) hnot
    · rintro ⟨hI, hII⟩
      cases x₀ with
      | inl u =>
        obtain ⟨w₁, w₂, h1, h2, hlt⟩ := hI.1 u hx₀_mem
        obtain ⟨w₁', w₂', h1', h2', hgt⟩ := mem_typeIIMen.1 (hII.1 u hx₀_mem)
        have e1 : w₁ = w₁' := Option.some.inj (h1.symm.trans h1')
        have e2 : w₂ = w₂' := Option.some.inj (h2.symm.trans h2')
        exact lt_asymm hlt (e1 ▸ e2 ▸ hgt)
      | inr w =>
        obtain ⟨u₁, u₂, h1, h2, hlt⟩ := hI.2 w hx₀_mem
        obtain ⟨u₁', u₂', h1', h2', hgt⟩ := mem_typeIIWomen.1 (hII.2 w hx₀_mem)
        have e1 : u₁ = u₁' := Option.some.inj (h1.symm.trans h1')
        have e2 : u₂ = u₂' := Option.some.inj (h2.symm.trans h2')
        exact lt_asymm hlt (e1 ▸ e2 ▸ hgt)
  · -- Part 2: Path components.
    intro C ⟨x₁, hx₁C, hx₁deg⟩
    -- No vertex in `C` can be Type II, since `x₁` has degree 1 ≠ 2.
    have hnoII : ∀ x : Fin m ⊕ Fin n, x ∈ C → ¬ IsTypeIIVertex I.prefs M₁ M₂ x := by
      intro x hxC hII
      have hreach := SimpleGraph.ConnectedComponent.exact (hxC.trans hx₁C.symm)
      have hx₁II := (isTypeIIVertex_iff_of_reachable I hM₁ hM₂ hreach).1 hII
      have := hdeg2_of_typeII x₁ hx₁II
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro x y _ hdeg1 hadj
      cases x with
      | inl u =>
        cases y with
        | inl u' => exact hadj
        | inr w =>
          obtain ⟨w₂, hw₂⟩ := Option.isSome_iff_exists.1 (hM₂_man u)
          have hM₁u : M₁ u = none := (differenceGraph_degree_inl_of_isSome M₁ M₂ hw₂).2.1.1 hdeg1
          have hsym := (differenceGraph_adj_inl_inr M₁ M₂ u w).1 hadj
          rw [Finset.mem_symmDiff] at hsym
          rcases hsym with h | h
          · exact absurd (mem_matchingEdges.1 h.1) (by simp [hM₁u])
          · exact ⟨mem_matchingEdges.1 h.1, hM₁u⟩
      | inr w =>
        cases y with
        | inr w' => exact hadj
        | inl u =>
          obtain ⟨u₂, hu₂⟩ := Option.isSome_iff_exists.1 (hM₂_woman w)
          have hM₁w : M₁.symm w = none :=
            (differenceGraph_degree_inr_of_isSome M₁ M₂ hu₂).2.1.1 hdeg1
          have hsym := (differenceGraph_adj_inr_inl M₁ M₂ w u).1 hadj
          rw [Finset.mem_symmDiff] at hsym
          rcases hsym with h | h
          · exact absurd (M₁.eq_some_iff.2 (mem_matchingEdges.1 h.1)) (by simp [hM₁w])
          · exact ⟨M₂.eq_some_iff.2 (mem_matchingEdges.1 h.1), hM₁w⟩
    · intro u huC hdeg2
      exact htypeI_man u hdeg2 (hnoII _ huC)
    · intro w hwC hdeg2
      exact htypeI_woman w hdeg2 (hnoII _ hwC)

/-- Exact characterization of Type II cycle components: on a regular instance, a man `u` lies in
a Type II cycle component of `G(M₁, M₂)` iff `u ∈ typeIIMen I.prefs M₁ M₂`. -/
theorem mem_typeIICycle_inl_iff {m n : ℕ} (I : TwoStageArrivalInstance m n)
    (hreg : I.IsRegular) {M₁ M₂ : PartialMatching m n}
    (hM₁ : I.IsStage1Stable M₁) (hM₂ : I.IsStage2Stable M₂) (u : Fin m) :
    (IsCycleComponent ((differenceGraph M₁ M₂).connectedComponentMk (Sum.inl u)) ∧
      IsTypeIIComponent I.prefs ((differenceGraph M₁ M₂).connectedComponentMk (Sum.inl u))) ↔
      u ∈ typeIIMen I.prefs M₁ M₂ := by
  have hmn : m = n := hreg.2.symm
  have hM₂_man : ∀ x : Fin m, (M₂ x).isSome :=
    fun x => I.prefs.isSome_of_isStable_of_le hM₂ (le_of_eq hmn) x
  have hM₂_woman : ∀ y : Fin n, (M₂.symm y).isSome :=
    fun y => I.prefs.isSome_symm_of_isStable_of_le hM₂ (le_of_eq hmn.symm) y
  constructor
  · rintro ⟨_, hII⟩
    exact hII.1 u rfl
  · intro hu
    have hreach_II : ∀ x : Fin m ⊕ Fin n,
        x ∈ (differenceGraph M₁ M₂).connectedComponentMk (Sum.inl u) →
        IsTypeIIVertex I.prefs M₁ M₂ x := by
      intro x hx
      have hreach := SimpleGraph.ConnectedComponent.exact hx.symm
      exact (isTypeIIVertex_iff_of_reachable I hM₁ hM₂ hreach).1 hu
    refine ⟨fun x hx => ?_, fun u' hu' => hreach_II _ hu', fun w' hw' => hreach_II _ hw'⟩
    have hxII := hreach_II x hx
    cases x with
    | inl u' =>
      obtain ⟨w₁, w₂, h1, h2, hlt⟩ := mem_typeIIMen.1 hxII
      exact (differenceGraph_degree_inl_of_isSome M₁ M₂ h2).2.2.2
        ⟨w₁, h1, fun heq => lt_irrefl _ (heq ▸ hlt)⟩
    | inr w' =>
      obtain ⟨u₁, u₂, h1, h2, hlt⟩ := mem_typeIIWomen.1 hxII
      exact (differenceGraph_degree_inr_of_isSome M₁ M₂ h2).2.2.2
        ⟨u₁, h1, fun heq => lt_irrefl _ (heq ▸ hlt)⟩

end Papers.arxiv_2207_02057
