/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Bożyk, Oscar Defrain, Karolina
   Okrasa, Michał Pilipczuk, "On digraphs without onion star immersions", arXiv:2211.15477 (v1),
   https://arxiv.org/abs/2211.15477v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15477.SafeCrossing

/-!
# Single-Onion Harvesting

Formalization of the single-onion harvesting lemma (`lem:single-out`) for well-crossing pairs
under standard Lean axioms, building on the shared definitions in
`Papers.arxiv_2211_15477.Defs` and the trimming subclaims in
`Papers.arxiv_2211_15477.SafeCrossing`.

## Main declarations

* `Papers.arxiv_2211_15477.exists_onion_and_wellCrossing_of_card_eq_singleOutBound`:
  explicit-threshold single-onion harvesting lemma (`singleOutBound n`).
* `Papers.arxiv_2211_15477.exists_onion_and_wellCrossing_of_wellCrossing`:
  existential threshold form of `lem:single-out`.

## Source correspondence

Corresponds to `wc-lemma.tex` (lines 27–88 and 172–183):
* `Papers.arxiv_2211_15477.exists_onion_and_wellCrossing_of_card_eq_singleOutBound`,
  `Papers.arxiv_2211_15477.exists_onion_and_wellCrossing_of_wellCrossing`.

## Formalization notes

* In Case 1 of `\label{lem:single-out}` (`wc-lemma.tex`, lines 50 and 66), `d'` is chosen as the
  `<_{P₂}`-smallest crossing in `Q(e' →)` (`A(Q(e' →)) = A(Q[e' →)) \ {e'}` since
  `e' ∉ A(P₂)`), and the detour uses `Q(e', d')`.
* In `\label{cla:paths}` (`wc-lemma.tex`, line 131), trimming `R'` after the last crossing with
  the trimmed paths `p₁, p₂ ∈ Sbar'` (rather than untrimmed `P₁, P₂ ∈ S'`) yields the balanced
  subfamily used in Case 2 of `\label{lem:single-out}`; see
  `Papers.arxiv_2211_15477.SafeCrossing`.
-/

public section

namespace Papers.arxiv_2211_15477

open TauCeti Finset

universe u v

/-! ### Single-Onion Harvesting (`lem:single-out`) -/

section SingleOnion

private lemma mem_arrows_suffixFrom_of_arcLt {V : Type u} {Q : V → V → Type v} {s t : V}
    {q : ArrowWalk Q s t} (hq : q.IsTrail) {e a b : Σ u w, Q u w}
    (he : e ∈ q.arrows) (ha : a ∈ (q.suffixFrom he).arrows) (hab : q.ArcLt a b) :
    b ∈ (q.suffixFrom he).arrows := by
  rw [hq.mem_arrows_suffixFrom_iff he] at ha ⊢
  rcases ha with rfl | hea
  · exact Or.inr hab
  · exact Or.inr (hq.arcLt_trans hea hab)

private lemma subwalkBetween_append_suffixFrom_subset {V : Type u} {Q : V → V → Type v}
    {s t : V} {q : ArrowWalk Q s t} (hq : q.IsTrail) {e a₁ a₂ : Σ u w, Q u w}
    (he : e ∈ q.arrows) (ha₁ : a₁ ∈ (q.suffixFrom he).arrows) (ha₂ : a₂ ∈ (q.suffixFrom he).arrows)
    (hlt : q.ArcLt a₁ a₂) :
    (q.subwalkBetween hq hlt).arrows ++ (q.suffixFrom hlt.mem_right).arrows ⊆
      (q.suffixFrom he).arrows := fun a ha ↦ by
  rw [List.mem_append] at ha
  rcases ha with ha | ha
  · exact mem_arrows_suffixFrom_of_arcLt hq he ha₁
      ((hq.mem_arrows_subwalkBetween_iff hlt).1 ha).1
  · rw [hq.mem_arrows_suffixFrom_iff hlt.mem_right] at ha
    exact ha.elim (fun h ↦ h ▸ ha₂) (mem_arrows_suffixFrom_of_arcLt hq he ha₂)

private lemma isOnionTrails_of_detour {V : Type u} {Q : V → V → Type v} {x s t₁ t₂ : V}
    {p₁ : ArrowWalk Q x t₁} {p₂ : ArrowWalk Q x t₂} {q : ArrowWalk Q s x}
    (hp₁ : p₁.IsTrail) (hp₂ : p₂.IsTrail) (hq_path : q.IsPath)
    (hp₁₂_disj : p₁.arrows.Disjoint p₂.arrows)
    {e₁ e₂ : Σ u w, Q u w} (he₁p : e₁ ∈ p₁.arrows) (he₂p : e₂ ∈ p₂.arrows)
    (hlt : q.ArcLt e₁ e₂)
    (hp₁_disj : (p₁.prefixThrough he₁p).arrows.Disjoint (q.suffixAfter hlt.mem_left).arrows)
    (hp₂_disj : (p₂.prefixBefore he₂p).arrows.Disjoint (q.suffixAfter hlt.mem_left).arrows) :
    IsOnionTrails Q x e₂.1
      ((p₁.prefixThrough he₁p).comp (q.subwalkBetween hq_path.isTrail hlt))
      (p₂.prefixBefore he₂p) (q.suffixFrom hlt.mem_right) := by
  have hq_trail := hq_path.isTrail
  have hsub_sub : (q.subwalkBetween hq_trail hlt).arrows ⊆ (q.suffixAfter hlt.mem_left).arrows :=
    fun a ha ↦ (hq_trail.mem_arrows_suffixAfter_iff hlt.mem_left).2
      ((hq_trail.mem_arrows_subwalkBetween_iff hlt).1 ha).1
  have hqon_sub : (q.suffixFrom hlt.mem_right).arrows ⊆ (q.suffixAfter hlt.mem_left).arrows :=
    fun a ha ↦ by
      rw [hq_trail.mem_arrows_suffixFrom_iff hlt.mem_right] at ha
      exact (hq_trail.mem_arrows_suffixAfter_iff hlt.mem_left).2
        (ha.elim (fun h ↦ h ▸ hlt) fun h ↦ hq_trail.arcLt_trans hlt h)
  rw [isOnionTrails_iff]
  refine ⟨(hq_path.fst_ne_of_mem_arrows hlt.mem_right).symm, ?_, hp₂.prefixBefore he₂p,
    hq_trail.suffixFrom hlt.mem_right, ?_, ?_, fun a ha₁ ha₂ ↦ hp₂_disj ha₁ (hqon_sub ha₂)⟩
  · rw [ArrowWalk.isTrail_comp_iff]
    exact ⟨hp₁.prefixThrough _, hq_trail.subwalkBetween _,
      fun a ha₁ ha₂ ↦ hp₁_disj ha₁ (hsub_sub ha₂)⟩
  · intro a ha₁ ha₂
    rw [ArrowWalk.arrows_comp, List.mem_append] at ha₁
    rcases ha₁ with ha₁ | ha₁
    · exact hp₁₂_disj (ArrowWalk.arrows_prefixThrough_subset _ _ ha₁)
        (ArrowWalk.arrows_prefixBefore_subset _ _ ha₂)
    · exact hp₂_disj ha₂ (hsub_sub ha₁)
  · intro a ha₁ ha₂
    rw [ArrowWalk.arrows_comp, List.mem_append] at ha₁
    rcases ha₁ with ha₁ | ha₁
    · exact hp₁_disj ha₁ (hqon_sub ha₂)
    · exact hq_trail.disjoint_arrows_subwalkBetween_suffixFrom hlt ha₁ ha₂

private lemma exists_wellCrossing_avoiding_tail {V : Type u} {Q : V → V → Type v} {x : V}
    {n : ℕ} {P₀ : Finset (Σ t : V, ArrowWalk Q x t)} {R₀ : Finset (Σ s : V, ArrowWalk Q s x)}
    (h : IsWellCrossingPair Q x P₀ R₀) (hnP : n ≤ P₀.card) (hnR : 2 * n ≤ R₀.card) (y : V) :
    ∃ (P' : Finset (Σ t : V, ArrowWalk Q x t)) (R' : Finset (Σ s : V, ArrowWalk Q s x)),
      P' ⊆ P₀ ∧ R' ⊆ R₀ ∧ IsWellCrossingPair Q x P' R' ∧ P'.card = n ∧ R'.card = n ∧
      ∀ p' ∈ P', ∀ r' ∈ R', ∀ a ∈ p'.2.arrows, a ∈ r'.2.arrows → a.1 ≠ y := by
  classical
  obtain ⟨hP₀_path, _, _, hR₀_disj, _⟩ := (isWellCrossingPair_iff _ _ _ _).1 h
  obtain ⟨P', hP'P₀, hP'_card⟩ := exists_subset_card_eq hnP
  let badArcs := P'.biUnion fun p' ↦ p'.2.arrows.toFinset.filter fun a ↦ a.1 = y
  have hbadArcs_card : badArcs.card ≤ n := by
    calc badArcs.card
      _ ≤ ∑ p' ∈ P', #(p'.2.arrows.toFinset.filter fun a ↦ a.1 = y) := Finset.card_biUnion_le
      _ ≤ ∑ _p' ∈ P', 1 := Finset.sum_le_sum fun p' hp' ↦ card_le_one.2 fun a₁ ha₁ a₂ ha₂ ↦ by
          rw [mem_filter, List.mem_toFinset] at ha₁ ha₂
          exact (hP₀_path p' (hP'P₀ hp')).eq_of_mem_arrows_source_eq ha₁.1 ha₂.1
            (ha₁.2.trans ha₂.2.symm)
      _ = n := by rw [Finset.sum_const, hP'_card, smul_eq_mul, mul_one]
  let badR := R₀.filter fun r ↦ ∃ a ∈ badArcs, a ∈ r.2.arrows
  have hbadR_card : badR.card ≤ n := by
    refine le_trans ?_ hbadArcs_card
    rw [← Finset.card_attach (s := badR)]
    let pick (r : ↥badR) : Σ u w, Q u w := ((mem_filter.1 r.2).2).choose
    have hpick : ∀ r : ↥badR, pick r ∈ badArcs ∧ pick r ∈ r.1.2.arrows :=
      fun r ↦ ((mem_filter.1 r.2).2).choose_spec
    refine Finset.card_le_card_of_injOn pick (fun r _ ↦ mem_coe.2 (hpick r).1)
      fun r₁ _ r₂ _ heq ↦ ?_
    ext1; by_contra hne
    exact hR₀_disj (mem_filter.1 r₁.2).1 (mem_filter.1 r₂.2).1 hne
      (hpick r₁).2 (heq ▸ (hpick r₂).2)
  have hgood_card : n ≤ (R₀ \ badR).card := by
    have hle : badR.card ≤ n := hbadR_card
    have hsd := card_sdiff_of_subset (filter_subset (s := R₀)
      (p := fun r ↦ ∃ a ∈ badArcs, a ∈ r.2.arrows))
    change (R₀ \ badR).card = R₀.card - badR.card at hsd
    omega
  obtain ⟨R', hR'_sub, hR'_card⟩ := exists_subset_card_eq hgood_card
  have hR'R₀ : R' ⊆ R₀ := hR'_sub.trans sdiff_subset
  refine ⟨P', R', hP'P₀, hR'R₀, h.subset hP'P₀ hR'R₀, hP'_card, hR'_card, ?_⟩
  intro p' hp' r' hr' a hap har hay
  apply (mem_sdiff.1 (hR'_sub hr')).2
  exact mem_filter.2 ⟨hR'R₀ hr', a, mem_biUnion.2 ⟨p', hp', mem_filter.2
    ⟨List.mem_toFinset.2 hap, hay⟩⟩, har⟩

private def SingleOutResult {V : Type u} (Q : V → V → Type v) (x : V) (n : ℕ)
    (P : Finset (Σ t : V, ArrowWalk Q x t)) (R : Finset (Σ s : V, ArrowWalk Q s x)) : Prop :=
  ∃ (y : V) (p₁ p₂ : ArrowWalk Q x y) (q : ArrowWalk Q y x)
    (P' : Finset (Σ t : V, ArrowWalk Q x t)) (R' : Finset (Σ s : V, ArrowWalk Q s x)),
    IsOnionTrails Q x y p₁ p₂ q ∧ IsWellCrossingPair Q x P' R' ∧
    P'.card = n ∧ R'.card = n ∧
    (∀ p' ∈ P', ∀ a ∈ p'.2.arrows, ∃ p ∈ P, a ∈ p.2.arrows) ∧
    (∀ r' ∈ R', ∀ a ∈ r'.2.arrows, ∃ r ∈ R, a ∈ r.2.arrows) ∧
    (∀ a ∈ p₁.arrows ++ p₂.arrows ++ q.arrows,
      (∃ p ∈ P, a ∈ p.2.arrows) ∨ (∃ r ∈ R, a ∈ r.2.arrows)) ∧
    (∃ a, (∃ p ∈ P, a ∈ p.2.arrows) ∧ (∃ r ∈ R, a ∈ r.2.arrows) ∧ a.1 = y) ∧
    (∀ p' ∈ P', p'.2.arrows.Disjoint (p₁.arrows ++ p₂.arrows ++ q.arrows)) ∧
    (∀ r' ∈ R', r'.2.arrows.Disjoint (p₁.arrows ++ p₂.arrows ++ q.arrows)) ∧
    (∀ p' ∈ P', ∀ r' ∈ R', ∀ a ∈ p'.2.arrows, a ∈ r'.2.arrows → a.1 ≠ y)

private lemma singleOut_case1 {V : Type u} {Q : V → V → Type v} {x : V} {n : ℕ}
    {P : Finset (Σ t : V, ArrowWalk Q x t)} {R : Finset (Σ s : V, ArrowWalk Q s x)}
    (h : IsWellCrossingPair Q x P R)
    (hP : P.card = singleOutBound n) (hR : R.card = singleOutBound n)
    {q : Σ s : V, ArrowWalk Q s x} (hq : q ∈ R) {e : Σ u w, Q u w} (he : e ∈ q.2.arrows)
    {P_from : Finset (Σ t : V, ArrowWalk Q x t)} (hP_from_sub : P_from ⊆ P)
    (hP_from_card : P_from.card = singleOutThird n + 1)
    (hP_from : ∀ p ∈ P, p ∈ P_from ↔ ¬ p.2.arrows.Disjoint (q.2.suffixFrom he).arrows)
    (h₂ : ∃ p₁ ∈ P_from, ∃ p₂ ∈ P_from, p₁ ≠ p₂ ∧
      (∃ a₁ ∈ p₁.2.arrows, a₁ ∈ (q.2.suffixFrom he).arrows ∧ IsDangerousCrossing R p₁.2 q a₁) ∧
      (∃ a₂ ∈ p₂.2.arrows, a₂ ∈ (q.2.suffixFrom he).arrows ∧ IsDangerousCrossing R p₂.2 q a₂)) :
    SingleOutResult Q x n P R := by
  classical
  obtain ⟨hP_path, hR_path, hP_disj, hR_disj, _⟩ := (isWellCrossingPair_iff _ _ _ _).1 h
  have hq_path := hR_path q hq; have hq_trail := hq_path.isTrail
  obtain ⟨pa, hpa, pb, hpb, hpab, ⟨a₁, ha₁p, ha₁q, ha₁d⟩, ⟨a₂, ha₂p, ha₂q, ha₂d⟩⟩ := h₂
  obtain ⟨-, ha₁_q, -⟩ := (isDangerousCrossing_iff _ _ _ _).1 ha₁d
  obtain ⟨-, ha₂_q, -⟩ := (isDangerousCrossing_iff _ _ _ _).1 ha₂d
  let D := q.2.arrows.toFinset.filter fun a ↦ ∃ p ∈ P, IsDangerousCrossing R p.2 q a
  have ha₁_D : a₁ ∈ D := mem_filter.2 ⟨List.mem_toFinset.2 ha₁_q, pa, hP_from_sub hpa, ha₁d⟩
  obtain ⟨d, ⟨hd_D, hd_max⟩, -⟩ := hq_trail.existsUnique_max_arcLt ⟨a₁, ha₁_D⟩
    fun a ha ↦ List.mem_toFinset.1 (mem_filter.1 ha).1
  rw [mem_filter, List.mem_toFinset] at hd_D
  obtain ⟨hd_q, p₂, hp₂P, hd_dang⟩ := hd_D
  obtain ⟨hd_p₂, -, -⟩ := (isDangerousCrossing_iff _ _ _ _).1 hd_dang
  let D₁ := D.filter fun a ↦ a ∉ p₂.2.arrows
  have hD₁_qBar : ∃ a₀ ∈ D₁, a₀ ∈ (q.2.suffixFrom he).arrows := by
    by_cases hpa2 : pa = p₂
    · refine ⟨a₂, mem_filter.2 ⟨mem_filter.2 ⟨List.mem_toFinset.2 ha₂_q, pb, hP_from_sub hpb,
        ha₂d⟩, fun ha₂_in ↦ hP_disj (hP_from_sub hpb) hp₂P (hpa2 ▸ hpab.symm) ha₂p ha₂_in⟩, ha₂q⟩
    · refine ⟨a₁, mem_filter.2 ⟨ha₁_D, fun ha₁_in ↦
        hP_disj (hP_from_sub hpa) hp₂P hpa2 ha₁p ha₁_in⟩, ha₁q⟩
  obtain ⟨a₀, ha₀D₁, ha₀qBar⟩ := hD₁_qBar
  obtain ⟨e', ⟨he'_D₁, he'_max⟩, -⟩ := hq_trail.existsUnique_max_arcLt ⟨a₀, ha₀D₁⟩
    fun a ha ↦ List.mem_toFinset.1 (mem_filter.1 (mem_filter.1 ha).1).1
  rw [mem_filter, mem_filter, List.mem_toFinset] at he'_D₁
  obtain ⟨⟨he'_q, p₁, hp₁P, he'_dang⟩, he'_np₂⟩ := he'_D₁
  obtain ⟨he'_p₁, -, he'_nsafe⟩ := (isDangerousCrossing_iff _ _ _ _).1 he'_dang
  have hp₁₂ : p₁ ≠ p₂ := by rintro rfl; exact he'_np₂ he'_p₁
  have he'_qBar : e' ∈ (q.2.suffixFrom he).arrows := by
    by_cases heeq : e' = a₀
    · exact heeq ▸ ha₀qBar
    · exact mem_arrows_suffixFrom_of_arcLt hq_trail he ha₀qBar (he'_max a₀ ha₀D₁ (Ne.symm heeq))
  have he'_lt_d : q.2.ArcLt e' d := hd_max e'
    (mem_filter.2 ⟨List.mem_toFinset.2 he'_q, p₁, hp₁P, he'_dang⟩)
    fun heq ↦ he'_np₂ (heq ▸ hd_p₂)
  let C₂ := p₂.2.arrows.toFinset.filter fun a ↦ a ∈ (q.2.suffixAfter he'_q).arrows
  have hd_C₂ : d ∈ C₂ := mem_filter.2
    ⟨List.mem_toFinset.2 hd_p₂, (hq_trail.mem_arrows_suffixAfter_iff he'_q).2 he'_lt_d⟩
  obtain ⟨d', ⟨hd'_C₂, hd'_min⟩, -⟩ := (hP_path p₂ hp₂P).isTrail.existsUnique_min_arcLt ⟨d, hd_C₂⟩
    fun a ha ↦ List.mem_toFinset.1 (mem_filter.1 ha).1
  rw [mem_filter, List.mem_toFinset] at hd'_C₂
  obtain ⟨hd'_p₂, hd'_suf_e'⟩ := hd'_C₂
  have he'_lt_d' : q.2.ArcLt e' d' := (hq_trail.mem_arrows_suffixAfter_iff he'_q).1 hd'_suf_e'
  have hd'_q : d' ∈ q.2.arrows := he'_lt_d'.mem_right
  have hd'_qBar : d' ∈ (q.2.suffixFrom he).arrows :=
    mem_arrows_suffixFrom_of_arcLt hq_trail he he'_qBar he'_lt_d'
  have hd'_dang : IsDangerousCrossing R p₂.2 q d' := by
    by_cases hdd' : d' = d
    · exact hdd' ▸ hd_dang
    · exact hd_dang.anti_arcLt (hP_path p₂ hp₂P).isTrail (hd'_min d hd_C₂ (Ne.symm hdd')) hd'_q
  have hp₁_pre_disj : (p₁.2.prefixThrough he'_p₁).arrows.Disjoint
      (q.2.suffixAfter he'_q).arrows := by
    intro a ha₁ ha₂
    rw [(hP_path p₁ hp₁P).isTrail.mem_arrows_prefixThrough_iff he'_p₁] at ha₁
    have hlt_q : q.2.ArcLt e' a := (hq_trail.mem_arrows_suffixAfter_iff he'_q).1 ha₂
    rcases ha₁ with hlt_p | rfl
    · have ha_safe : IsSafeCrossing R p₁.2 q a := by
        by_contra hns
        have ha_D₁ : a ∈ D₁ := mem_filter.2 ⟨mem_filter.2 ⟨List.mem_toFinset.2 hlt_q.mem_right,
          p₁, hp₁P, (isDangerousCrossing_iff _ _ _ _).2 ⟨hlt_p.mem_left, hlt_q.mem_right, hns⟩⟩,
          fun ha_p₂ ↦ hP_disj hp₁P hp₂P hp₁₂ hlt_p.mem_left ha_p₂⟩
        exact hq_trail.arcLt_asymm hlt_q (he'_max a ha_D₁ (hq_trail.arcLt_ne hlt_q).symm)
      exact he'_nsafe (ha_safe.mono_arcLt (hP_path p₁ hp₁P).isTrail hlt_p he'_q)
    · exact hq_trail.notMem_arrows_suffixAfter he'_q ha₂
  let y := d'.1
  let path₁ := (p₁.2.prefixThrough he'_p₁).comp (q.2.subwalkBetween hq_trail he'_lt_d')
  let path₂ := p₂.2.prefixBefore hd'_p₂
  let q_on := q.2.suffixFrom hd'_q
  have honion := isOnionTrails_of_detour (hP_path p₁ hp₁P).isTrail (hP_path p₂ hp₂P).isTrail hq_path
    (hP_disj hp₁P hp₂P hp₁₂) he'_p₁ hd'_p₂ he'_lt_d' hp₁_pre_disj fun a ha₁ ha₂ ↦ by
      have hlt := ((hP_path p₂ hp₂P).isTrail.mem_arrows_prefixBefore_iff hd'_p₂).1 ha₁
      exact (hP_path p₂ hp₂P).isTrail.arcLt_asymm hlt
        (hd'_min a (mem_filter.2 ⟨List.mem_toFinset.2 hlt.mem_left, ha₂⟩)
          ((hP_path p₂ hp₂P).isTrail.arcLt_ne hlt))
  let P₀ := P \ P_from
  have hP₀_card : n ≤ P₀.card := by
    rw [card_sdiff_of_subset hP_from_sub, hP, singleOutBound_def, hP_from_card]
    have := two_mul_le_singleOutThird n; have := one_le_singleOutThird n; omega
  have hdang_bad_lt : ∀ {t : V} {p : ArrowWalk Q x t} {a : Σ u w, Q u w},
      IsDangerousCrossing R p q a →
      3 * #(R.filter fun r ↦ r ≠ q ∧ ∃ b ∈ r.2.arrows, p.ArcLt b a) < R.card := by
    intro t p a ha; by_contra hle; push Not at hle
    obtain ⟨ha_p, ha_q, ha_nsafe⟩ := (isDangerousCrossing_iff _ _ _ _).1 ha
    exact ha_nsafe
      ((isSafeCrossing_iff _ _ _ _).2 ⟨ha_p, ha_q, _, filter_subset _ _, hle,
        fun r hr ↦ (mem_filter.1 hr).2⟩)
  let R₁_bad := R.filter fun r ↦ r ≠ q ∧ ∃ b ∈ r.2.arrows, p₁.2.ArcLt b e'
  let R₂_bad := R.filter fun r ↦ r ≠ q ∧ ∃ b ∈ r.2.arrows, p₂.2.ArcLt b d'
  have hR₁_lt : 3 * R₁_bad.card < R.card := hdang_bad_lt he'_dang
  have hR₂_lt : 3 * R₂_bad.card < R.card := hdang_bad_lt hd'_dang
  let R₀ := (R.erase q) \ (R₁_bad ∪ R₂_bad)
  have hR₀_sub : R₀ ⊆ R := sdiff_subset.trans (erase_subset _ _)
  have hR₀_card : 2 * n ≤ R₀.card := by
    have hdiff := card_sdiff (s := R₁_bad ∪ R₂_bad) (t := R.erase q)
    have hle_inter : #((R₁_bad ∪ R₂_bad) ∩ R.erase q) ≤ #(R₁_bad ∪ R₂_bad) :=
      card_le_card inter_subset_left
    have hu := card_union_le R₁_bad R₂_bad
    rw [card_erase_of_mem hq, hR, singleOutBound_def] at hdiff
    rw [hR, singleOutBound_def] at hR₁_lt hR₂_lt
    have hle₁ : R₁_bad.card ≤ singleOutThird n - 1 := by omega
    have hle₂ : R₂_bad.card ≤ singleOutThird n - 1 := by omega
    have := two_mul_le_singleOutThird n; have := one_le_singleOutThird n
    change 2 * n ≤ ((R.erase q) \ (R₁_bad ∪ R₂_bad)).card; omega
  obtain ⟨P', R', hP'P₀, hR'R₀, hwc', hP'_card, hR'_card, hno_y⟩ :=
    exists_wellCrossing_avoiding_tail (h.subset sdiff_subset hR₀_sub) hP₀_card hR₀_card y
  have hsub_qBar := subwalkBetween_append_suffixFrom_subset hq_trail he he'_qBar hd'_qBar he'_lt_d'
  have hsub_q : (q.2.subwalkBetween hq_trail he'_lt_d').arrows ++ q_on.arrows ⊆ q.2.arrows :=
    fun a ha ↦ ArrowWalk.arrows_suffixFrom_subset q.2 he (hsub_qBar ha)
  refine ⟨y, path₁, path₂, q_on, P', R', honion, hwc', hP'_card, hR'_card,
    fun p' hp' a ha ↦ ⟨p', sdiff_subset (hP'P₀ hp'), ha⟩,
    fun r' hr' a ha ↦ ⟨r', hR₀_sub (hR'R₀ hr'), ha⟩, ?_,
    ⟨d', ⟨p₂, hp₂P, hd'_p₂⟩, ⟨q, hq, hd'_q⟩, rfl⟩, ?_, ?_, hno_y⟩
  · intro a ha
    simp only [path₁, path₂, q_on, ArrowWalk.arrows_comp, List.mem_append, List.append_assoc] at ha
    rcases ha with ha | ha | ha | ha
    · exact Or.inl ⟨p₁, hp₁P, ArrowWalk.arrows_prefixThrough_subset _ _ ha⟩
    · exact Or.inr ⟨q, hq, hsub_q (List.mem_append_left _ ha)⟩
    · exact Or.inl ⟨p₂, hp₂P, ArrowWalk.arrows_prefixBefore_subset _ _ ha⟩
    · exact Or.inr ⟨q, hq, hsub_q (List.mem_append_right _ ha)⟩
  · intro p' hp' a ha₁ ha₂
    have hp'P := sdiff_subset (hP'P₀ hp'); have hp'_not := (mem_sdiff.1 (hP'P₀ hp')).2
    have hp'_disj_qBar : p'.2.arrows.Disjoint (q.2.suffixFrom he).arrows := by
      by_contra hnd; exact hp'_not ((hP_from p' hp'P).2 hnd)
    have hp₁_from := (hP_from p₁ hp₁P).2 fun hd ↦ hd he'_p₁ he'_qBar
    have hp₂_from := (hP_from p₂ hp₂P).2 fun hd ↦ hd hd'_p₂ hd'_qBar
    simp only [path₁, path₂, q_on, ArrowWalk.arrows_comp, List.mem_append, List.append_assoc] at ha₂
    rcases ha₂ with ha₂ | ha₂ | ha₂ | ha₂
    · exact hP_disj hp'P hp₁P (fun heq ↦ hp'_not (heq ▸ hp₁_from)) ha₁
        (ArrowWalk.arrows_prefixThrough_subset _ _ ha₂)
    · exact hp'_disj_qBar ha₁ (hsub_qBar (List.mem_append_left _ ha₂))
    · exact hP_disj hp'P hp₂P (fun heq ↦ hp'_not (heq ▸ hp₂_from)) ha₁
        (ArrowWalk.arrows_prefixBefore_subset _ _ ha₂)
    · exact hp'_disj_qBar ha₁ (hsub_qBar (List.mem_append_right _ ha₂))
  · intro r' hr' a ha₁ ha₂
    have hr'_sdiff := mem_sdiff.1 (hR'R₀ hr')
    have hr'_ne := (mem_erase.1 hr'_sdiff.1).1; have hr'R := (mem_erase.1 hr'_sdiff.1).2
    simp only [path₁, path₂, q_on, ArrowWalk.arrows_comp, List.mem_append, List.append_assoc] at ha₂
    rcases ha₂ with ha₂ | ha₂ | ha₂ | ha₂
    · rw [(hP_path p₁ hp₁P).isTrail.mem_arrows_prefixThrough_iff he'_p₁] at ha₂
      rcases ha₂ with hlt | rfl
      · exact hr'_sdiff.2 (mem_union_left _ (mem_filter.2 ⟨hr'R, hr'_ne, a, ha₁, hlt⟩))
      · exact hR_disj hr'R hq hr'_ne ha₁ he'_q
    · exact hR_disj hr'R hq hr'_ne ha₁ (hsub_q (List.mem_append_left _ ha₂))
    · rw [(hP_path p₂ hp₂P).isTrail.mem_arrows_prefixBefore_iff hd'_p₂] at ha₂
      exact hr'_sdiff.2 (mem_union_right _ (mem_filter.2 ⟨hr'R, hr'_ne, a, ha₁, ha₂⟩))
    · exact hR_disj hr'R hq hr'_ne ha₁ (hsub_q (List.mem_append_right _ ha₂))

private lemma singleOut_case2_of_arcLt {V : Type u} {Q : V → V → Type v} {x : V} {n : ℕ}
    {P : Finset (Σ t : V, ArrowWalk Q x t)} {R : Finset (Σ s : V, ArrowWalk Q s x)}
    (h : IsWellCrossingPair Q x P R) {q : Σ s : V, ArrowWalk Q s x} (hq : q ∈ R)
    {e : Σ u w, Q u w} (he : e ∈ q.2.arrows) {S : Finset (Σ t : V, ArrowWalk Q x t)} (hSP : S ⊆ P)
    {Sbar' : Finset (Σ t : V, ArrowWalk Q x t)} {R'' : Finset (Σ s : V, ArrowWalk Q s x)}
    (hR'R : R'' ⊆ R) (hq_not : q ∉ R'') (hwcSbar' : IsWellCrossingPair Q x Sbar' R'')
    (horigin : ∀ pBar ∈ Sbar', ∃ p ∈ S, ∃ (ep : Σ u w, Q u w) (hep : ep ∈ p.2.arrows),
      ep ∈ (q.2.suffixFrom he).arrows ∧
      (∀ a ∈ p.2.arrows, a ∈ (q.2.suffixFrom he).arrows → a ≠ ep → p.2.ArcLt ep a) ∧
      pBar = ⟨ep.1, p.2.prefixBefore hep⟩)
    {pBar₁ pBar₂ : Σ t : V, ArrowWalk Q x t}
    (hp₁_mem : pBar₁ ∈ Sbar') (hp₂_mem : pBar₂ ∈ Sbar') (hp₁₂ : pBar₁ ≠ pBar₂)
    {P₀ : Finset (Σ t : V, ArrowWalk Q x t)} {R₀ : Finset (Σ s : V, ArrowWalk Q s x)}
    (hP₀_sub : P₀ ⊆ Sbar') (hwc₀ : IsWellCrossingPair Q x P₀ R₀)
    (hP₀_card : P₀.card = 2 * n) (hR₀_card : R₀.card = 2 * n)
    (hR₀_props : ∀ r₀ ∈ R₀, r₀.2.arrows.Disjoint pBar₁.2.arrows ∧
      r₀.2.arrows.Disjoint pBar₂.2.arrows ∧ ∃ r ∈ R'', r₀.2.arrows ⊆ r.2.arrows)
    {p₁ p₂ : Σ t : V, ArrowWalk Q x t} (hp₁S : p₁ ∈ S) (hp₂S : p₂ ∈ S) (hp₁₂_orig : p₁ ≠ p₂)
    {e₁ e₂ : Σ u w, Q u w} (he₁p : e₁ ∈ p₁.2.arrows) (he₂p : e₂ ∈ p₂.2.arrows)
    (he₁qBar : e₁ ∈ (q.2.suffixFrom he).arrows) (he₂qBar : e₂ ∈ (q.2.suffixFrom he).arrows)
    (hmin₁ : ∀ a ∈ p₁.2.arrows, a ∈ (q.2.suffixFrom he).arrows → a ≠ e₁ → p₁.2.ArcLt e₁ a)
    (hmin₂ : ∀ a ∈ p₂.2.arrows, a ∈ (q.2.suffixFrom he).arrows → a ≠ e₂ → p₂.2.ArcLt e₂ a)
    (heq₁ : pBar₁ = ⟨e₁.1, p₁.2.prefixBefore he₁p⟩)
    (heq₂ : pBar₂ = ⟨e₂.1, p₂.2.prefixBefore he₂p⟩)
    (he₁_lt_e₂ : q.2.ArcLt e₁ e₂) : SingleOutResult Q x n P R := by
  obtain ⟨hP_path, hR_path, hP_disj, hR_disj, _⟩ := (isWellCrossingPair_iff _ _ _ _).1 h
  have hSbar'_disj := ((isWellCrossingPair_iff _ _ _ _).1 hwcSbar').2.2.1
  have hwc₀_cross := ((isWellCrossingPair_iff _ _ _ _).1 hwc₀).2.2.2.2
  have hq_path := hR_path q hq; have hq_trail := hq_path.isTrail
  have he₁_q := he₁_lt_e₂.mem_left; have he₂_q := he₁_lt_e₂.mem_right
  have hp₁_disj_qBar := prefixBefore_disjoint_of_min (hP_path p₁ (hSP hp₁S)).isTrail he₁p hmin₁
  have hp₂_disj_qBar := prefixBefore_disjoint_of_min (hP_path p₂ (hSP hp₂S)).isTrail he₂p hmin₂
  have hbar₁_arrows : pBar₁.2.arrows = (p₁.2.prefixBefore he₁p).arrows := by rw [heq₁]
  have hbar₂_arrows : pBar₂.2.arrows = (p₂.2.prefixBefore he₂p).arrows := by rw [heq₂]
  have hp₁₂_disj := hP_disj (hSP hp₁S) (hSP hp₂S) hp₁₂_orig
  have hsuf_sub : (q.2.suffixAfter he₁_q).arrows ⊆ (q.2.suffixFrom he).arrows := fun a ha ↦
    mem_arrows_suffixFrom_of_arcLt hq_trail he he₁qBar
      ((hq_trail.mem_arrows_suffixAfter_iff he₁_q).1 ha)
  have hp₁_thr_disj : (p₁.2.prefixThrough he₁p).arrows.Disjoint (q.2.suffixAfter he₁_q).arrows := by
    intro a ha₁ ha₂
    rw [ArrowWalk.arrows_prefixThrough, List.mem_append, List.mem_singleton] at ha₁
    rcases ha₁ with h1 | ha₁_eq
    · exact hp₁_disj_qBar h1 (hsuf_sub ha₂)
    · rw [ha₁_eq] at ha₂; exact hq_trail.notMem_arrows_suffixAfter he₁_q ha₂
  let y := e₂.1
  let path₁ := (p₁.2.prefixThrough he₁p).comp (q.2.subwalkBetween hq_trail he₁_lt_e₂)
  let path₂ := p₂.2.prefixBefore he₂p
  let q_on := q.2.suffixFrom he₂_q
  have honion := isOnionTrails_of_detour (hP_path p₁ (hSP hp₁S)).isTrail
    (hP_path p₂ (hSP hp₂S)).isTrail hq_path hp₁₂_disj he₁p he₂p he₁_lt_e₂ hp₁_thr_disj
    fun a ha₁ ha₂ ↦ hp₂_disj_qBar ha₁ (hsuf_sub ha₂)
  obtain ⟨P', R', hP'P₀, hR'R₀, hwc', hP'_card, hR'_card, hno_y⟩ :=
    exists_wellCrossing_avoiding_tail hwc₀ (by omega : n ≤ P₀.card) hR₀_card.ge y
  have hsub_qBar := subwalkBetween_append_suffixFrom_subset hq_trail he he₁qBar he₂qBar he₁_lt_e₂
  have hsub_q : (q.2.subwalkBetween hq_trail he₁_lt_e₂).arrows ++ q_on.arrows ⊆ q.2.arrows :=
    fun a ha ↦ ArrowWalk.arrows_suffixFrom_subset q.2 he (hsub_qBar ha)
  refine ⟨y, path₁, path₂, q_on, P', R', honion, hwc', hP'_card, hR'_card, ?_, ?_, ?_,
    ⟨e₂, ⟨p₂, hSP hp₂S, he₂p⟩, ⟨q, hq, he₂_q⟩, rfl⟩, ?_, ?_, hno_y⟩
  · intro p' hp' a ha
    obtain ⟨p, hpS, ep, hep, -, -, heq_p'⟩ := horigin p' (hP₀_sub (hP'P₀ hp'))
    have harrows : p'.2.arrows = (p.2.prefixBefore hep).arrows := by rw [heq_p']
    exact ⟨p, hSP hpS, ArrowWalk.arrows_prefixBefore_subset _ _ (harrows ▸ ha)⟩
  · intro r' hr' a ha
    obtain ⟨-, -, r, hrR'', hsub_r⟩ := hR₀_props r' (hR'R₀ hr')
    exact ⟨r, hR'R hrR'', hsub_r ha⟩
  · intro a ha
    simp only [path₁, path₂, q_on, ArrowWalk.arrows_comp, ArrowWalk.arrows_prefixThrough,
      List.mem_append, List.mem_singleton, List.append_assoc] at ha
    rcases ha with ha | rfl | ha | ha | ha
    · exact Or.inl ⟨p₁, hSP hp₁S, ArrowWalk.arrows_prefixBefore_subset _ _ ha⟩
    · exact Or.inl ⟨p₁, hSP hp₁S, he₁p⟩
    · exact Or.inr ⟨q, hq, hsub_q (List.mem_append_left _ ha)⟩
    · exact Or.inl ⟨p₂, hSP hp₂S, ArrowWalk.arrows_prefixBefore_subset _ _ ha⟩
    · exact Or.inr ⟨q, hq, hsub_q (List.mem_append_right _ ha)⟩
  · intro p' hp' a ha₁ ha₂
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have := card_eq_zero.1 hP'_card; subst this; exact (notMem_empty _ hp').elim
    obtain ⟨r₀, hr₀⟩ := card_pos.1 (by omega : 0 < R₀.card)
    have hne₁ : p' ≠ pBar₁ := by
      rintro rfl; exact hwc₀_cross p' (hP'P₀ hp') r₀ hr₀ (hR₀_props r₀ hr₀).1.symm
    have hne₂ : p' ≠ pBar₂ := by
      rintro rfl; exact hwc₀_cross p' (hP'P₀ hp') r₀ hr₀ (hR₀_props r₀ hr₀).2.1.symm
    have hp'_mem := hP₀_sub (hP'P₀ hp')
    obtain ⟨p, hpS, ep, hep, -, hmin_p, heq_p'⟩ := horigin p' hp'_mem
    have hp'_disj_qBar : p'.2.arrows.Disjoint (q.2.suffixFrom he).arrows := by
      have ha₁' : p'.2.arrows = (p.2.prefixBefore hep).arrows := by rw [heq_p']
      rw [ha₁']; exact prefixBefore_disjoint_of_min (hP_path p (hSP hpS)).isTrail hep hmin_p
    simp only [path₁, path₂, q_on, ArrowWalk.arrows_comp, ArrowWalk.arrows_prefixThrough,
      List.mem_append, List.mem_singleton, List.append_assoc] at ha₂
    rcases ha₂ with ha₂ | rfl | ha₂ | ha₂ | ha₂
    · exact hSbar'_disj hp'_mem hp₁_mem hne₁ ha₁ (hbar₁_arrows ▸ ha₂)
    · exact hp'_disj_qBar ha₁ he₁qBar
    · exact hp'_disj_qBar ha₁ (hsub_qBar (List.mem_append_left _ ha₂))
    · exact hSbar'_disj hp'_mem hp₂_mem hne₂ ha₁ (hbar₂_arrows ▸ ha₂)
    · exact hp'_disj_qBar ha₁ (hsub_qBar (List.mem_append_right _ ha₂))
  · intro r' hr' a ha₁ ha₂
    obtain ⟨hd₁, hd₂, r, hrR'', hsub_r⟩ := hR₀_props r' (hR'R₀ hr')
    have hr_disj_q := hR_disj (hR'R hrR'') hq (fun heq ↦ hq_not (heq ▸ hrR''))
    simp only [path₁, path₂, q_on, ArrowWalk.arrows_comp, ArrowWalk.arrows_prefixThrough,
      List.mem_append, List.mem_singleton, List.append_assoc] at ha₂
    rcases ha₂ with ha₂ | rfl | ha₂ | ha₂ | ha₂
    · exact hd₁ ha₁ (hbar₁_arrows ▸ ha₂)
    · exact hr_disj_q (hsub_r ha₁) he₁_q
    · exact hr_disj_q (hsub_r ha₁) (hsub_q (List.mem_append_left _ ha₂))
    · exact hd₂ ha₁ (hbar₂_arrows ▸ ha₂)
    · exact hr_disj_q (hsub_r ha₁) (hsub_q (List.mem_append_right _ ha₂))

private lemma singleOut_case2 {V : Type u} {Q : V → V → Type v} {x : V} {n : ℕ}
    {P : Finset (Σ t : V, ArrowWalk Q x t)} {R : Finset (Σ s : V, ArrowWalk Q s x)}
    (h : IsWellCrossingPair Q x P R) (hR : R.card = singleOutBound n)
    {q : Σ s : V, ArrowWalk Q s x} (hq : q ∈ R) {e : Σ u w, Q u w} (he : e ∈ q.2.arrows)
    {P_from : Finset (Σ t : V, ArrowWalk Q x t)} (hP_from_sub : P_from ⊆ P)
    (hP_from_card : P_from.card = singleOutThird n + 1)
    (hP_from : ∀ p ∈ P, p ∈ P_from ↔ ¬ p.2.arrows.Disjoint (q.2.suffixFrom he).arrows)
    (hno2 : ¬ ∃ p₁ ∈ P_from, ∃ p₂ ∈ P_from, p₁ ≠ p₂ ∧
      (∃ a₁ ∈ p₁.2.arrows, a₁ ∈ (q.2.suffixFrom he).arrows ∧ IsDangerousCrossing R p₁.2 q a₁) ∧
      (∃ a₂ ∈ p₂.2.arrows, a₂ ∈ (q.2.suffixFrom he).arrows ∧ IsDangerousCrossing R p₂.2 q a₂)) :
    SingleOutResult Q x n P R := by
  classical
  obtain ⟨hP_path, _, hP_disj, _, _⟩ := (isWellCrossingPair_iff _ _ _ _).1 h
  let S := P_from.filter fun p ↦
    ∀ b ∈ p.2.arrows, b ∈ (q.2.suffixFrom he).arrows → IsSafeCrossing R p.2 q b
  have hbad_le : (P_from \ S).card ≤ 1 := by
    rw [card_le_one]; intro p₁ hp₁ p₂ hp₂; by_contra hne; apply hno2
    rw [mem_sdiff, mem_filter] at hp₁ hp₂
    have ex_dang : ∀ p ∈ P_from,
        ¬ (∀ b ∈ p.2.arrows, b ∈ (q.2.suffixFrom he).arrows → IsSafeCrossing R p.2 q b) →
        ∃ a ∈ p.2.arrows, a ∈ (q.2.suffixFrom he).arrows ∧ IsDangerousCrossing R p.2 q a := by
      intro p _ hnot; push Not at hnot; obtain ⟨a, hap, haqBar, hns⟩ := hnot
      exact ⟨a, hap, haqBar, (isDangerousCrossing_iff _ _ _ _).2
        ⟨hap, ArrowWalk.arrows_suffixFrom_subset q.2 he haqBar, hns⟩⟩
    exact ⟨p₁, hp₁.1, p₂, hp₂.1, hne,
      ex_dang p₁ hp₁.1 (fun h_in ↦ hp₁.2 ⟨hp₁.1, h_in⟩),
      ex_dang p₂ hp₂.1 (fun h_in ↦ hp₂.2 ⟨hp₂.1, h_in⟩)⟩
  have hS_card : singleOutThird n ≤ S.card := by
    have hdiff := card_sdiff_add_card_eq_card (filter_subset (s := P_from)
      (p := fun p ↦ ∀ b ∈ p.2.arrows, b ∈ (q.2.suffixFrom he).arrows → IsSafeCrossing R p.2 q b))
    change (P_from \ S).card + S.card = P_from.card at hdiff; omega
  have hSP : S ⊆ P := (filter_subset _ _).trans hP_from_sub
  obtain ⟨Sbar', R'', hR'R, hq_not, hwcSbar', hSbar'_card, hR''_card, horigin⟩ :=
    exists_wellCrossing_trimmed_safe h hR hq he hSP hS_card fun p hp ↦ by
      rw [mem_filter] at hp
      exact ⟨exists_mem_of_not_disjoint ((hP_from p (hP_from_sub hp.1)).1 hp.1), hp.2⟩
  obtain ⟨pBar₁, pBar₂, P₀, R₀, hp₁_mem, hp₂_mem, hp₁₂, hP₀_sub, hwc₀, hP₀_card, hR₀_card,
      hR₀_props⟩ := exists_pair_trimmed_wellCrossing hwcSbar' hSbar'_card hR''_card
  obtain ⟨p₁, hp₁S, e₁, he₁p, he₁qBar, hmin₁, heq₁⟩ := horigin pBar₁ hp₁_mem
  obtain ⟨p₂, hp₂S, e₂, he₂p, he₂qBar, hmin₂, heq₂⟩ := horigin pBar₂ hp₂_mem
  have he₁_q := ArrowWalk.arrows_suffixFrom_subset q.2 he he₁qBar
  have he₂_q := ArrowWalk.arrows_suffixFrom_subset q.2 he he₂qBar
  have hp₁₂_orig : p₁ ≠ p₂ := by
    rintro rfl
    have he₁₂ : e₁ = e₂ := by
      by_contra hne
      exact (hP_path p₁ (hSP hp₁S)).isTrail.arcLt_asymm
        (hmin₁ e₂ he₂p he₂qBar (Ne.symm hne)) (hmin₂ e₁ he₁p he₁qBar hne)
    apply hp₁₂; subst he₁₂; exact heq₁.trans heq₂.symm
  have he₁₂_ne : e₁ ≠ e₂ := fun heq ↦ hP_disj (hSP hp₁S) (hSP hp₂S) hp₁₂_orig he₁p (heq ▸ he₂p)
  rcases ArrowWalk.arcLt_trichotomous q.2 he₁_q he₂_q with hlt | heq | hlt
  · exact singleOut_case2_of_arcLt h hq he hSP hR'R hq_not hwcSbar' horigin hp₁_mem hp₂_mem
      hp₁₂ hP₀_sub hwc₀ hP₀_card hR₀_card
      (fun r₀ hr₀ ↦
        let ⟨d₁, d₂, r, hr, _, _, _, _, _, hs⟩ := hR₀_props r₀ hr₀; ⟨d₁, d₂, r, hr, hs⟩)
      hp₁S hp₂S hp₁₂_orig he₁p he₂p he₁qBar he₂qBar hmin₁ hmin₂ heq₁ heq₂ hlt
  · exact (he₁₂_ne heq).elim
  · exact singleOut_case2_of_arcLt h hq he hSP hR'R hq_not hwcSbar' horigin hp₂_mem hp₁_mem
      hp₁₂.symm hP₀_sub hwc₀ hP₀_card hR₀_card
      (fun r₀ hr₀ ↦
        let ⟨d₁, d₂, r, hr, _, _, _, _, _, hs⟩ := hR₀_props r₀ hr₀; ⟨d₂, d₁, r, hr, hs⟩)
      hp₂S hp₁S hp₁₂_orig.symm he₂p he₁p he₂qBar he₁qBar hmin₂ hmin₁ heq₂ heq₁ hlt

/-- **Single-onion harvesting lemma (`lem:single-out`)**: any well-crossing pair `(P, R)` rooted at
`x` with `|P| = |R| = singleOutBound n` yields an onion `(p₁, p₂, q)` from `x` to a sink `y`
together with a well-crossing pair `(P', R')` rooted at `x` of size `n` whose paths lie inside the
arcs of `(P, R)`, are arrow-disjoint from the harvested onion, and have no `(P', R')`-crossings
with tail `y`. -/
theorem exists_onion_and_wellCrossing_of_card_eq_singleOutBound
    {V : Type u} {Q : V → V → Type v} {x : V} {n : ℕ}
    {P : Finset (Σ t : V, ArrowWalk Q x t)} {R : Finset (Σ s : V, ArrowWalk Q s x)}
    (h : IsWellCrossingPair Q x P R)
    (hP : P.card = singleOutBound n) (hR : R.card = singleOutBound n) :
    ∃ (y : V) (p₁ p₂ : ArrowWalk Q x y) (q : ArrowWalk Q y x)
      (P' : Finset (Σ t : V, ArrowWalk Q x t)) (R' : Finset (Σ s : V, ArrowWalk Q s x)),
      IsOnionTrails Q x y p₁ p₂ q ∧ IsWellCrossingPair Q x P' R' ∧
      P'.card = n ∧ R'.card = n ∧
      (∀ p' ∈ P', ∀ a ∈ p'.2.arrows, ∃ p ∈ P, a ∈ p.2.arrows) ∧
      (∀ r' ∈ R', ∀ a ∈ r'.2.arrows, ∃ r ∈ R, a ∈ r.2.arrows) ∧
      (∀ a ∈ p₁.arrows ++ p₂.arrows ++ q.arrows,
        (∃ p ∈ P, a ∈ p.2.arrows) ∨ (∃ r ∈ R, a ∈ r.2.arrows)) ∧
      (∃ a, (∃ p ∈ P, a ∈ p.2.arrows) ∧ (∃ r ∈ R, a ∈ r.2.arrows) ∧ a.1 = y) ∧
      (∀ p' ∈ P', p'.2.arrows.Disjoint (p₁.arrows ++ p₂.arrows ++ q.arrows)) ∧
      (∀ r' ∈ R', r'.2.arrows.Disjoint (p₁.arrows ++ p₂.arrows ++ q.arrows)) ∧
      (∀ p' ∈ P', ∀ r' ∈ R', ∀ a ∈ p'.2.arrows, a ∈ r'.2.arrows → a.1 ≠ y) := by
  have hRpos : 0 < R.card := by rw [hR]; have := three_le_singleOutBound n; omega
  obtain ⟨q, hq⟩ := card_pos.1 hRpos
  obtain ⟨e, he, _, P_from, _, hP_from_sub, _, hP_from_card, _, hP_from⟩ :=
    exists_cut_arc_of_isWellCrossingPair h (one_le_singleOutThird n)
      (by rw [hP, singleOutBound_def]) hq
  by_cases htwo : ∃ p₁ ∈ P_from, ∃ p₂ ∈ P_from, p₁ ≠ p₂ ∧
      (∃ a₁ ∈ p₁.2.arrows, a₁ ∈ (q.2.suffixFrom he).arrows ∧ IsDangerousCrossing R p₁.2 q a₁) ∧
      (∃ a₂ ∈ p₂.2.arrows, a₂ ∈ (q.2.suffixFrom he).arrows ∧ IsDangerousCrossing R p₂.2 q a₂)
  · exact singleOut_case1 h hP hR hq he hP_from_sub hP_from_card hP_from htwo
  · exact singleOut_case2 h hR hq he hP_from_sub hP_from_card hP_from htwo

/-- Existential threshold form of `lem:single-out`: there exists `f : ℕ → ℕ` (`1 ≤ f n` for all
`n`) such that any well-crossing pair `(P, R)` of size `f n` admits a harvested onion and a size-`n`
well-crossing pair avoiding its arcs and sink. -/
theorem exists_onion_and_wellCrossing_of_wellCrossing :
    ∃ f : ℕ → ℕ, (∀ n, 1 ≤ f n) ∧
      ∀ {V : Type u} {Q : V → V → Type v} {x : V} {n : ℕ}
        {P : Finset (Σ t : V, ArrowWalk Q x t)} {R : Finset (Σ s : V, ArrowWalk Q s x)},
        IsWellCrossingPair Q x P R → P.card = f n → R.card = f n →
        ∃ (y : V) (p₁ p₂ : ArrowWalk Q x y) (q : ArrowWalk Q y x)
          (P' : Finset (Σ t : V, ArrowWalk Q x t)) (R' : Finset (Σ s : V, ArrowWalk Q s x)),
          IsOnionTrails Q x y p₁ p₂ q ∧ IsWellCrossingPair Q x P' R' ∧
          P'.card = n ∧ R'.card = n ∧
          (∀ p' ∈ P', ∀ a ∈ p'.2.arrows, ∃ p ∈ P, a ∈ p.2.arrows) ∧
          (∀ r' ∈ R', ∀ a ∈ r'.2.arrows, ∃ r ∈ R, a ∈ r.2.arrows) ∧
          (∀ a ∈ p₁.arrows ++ p₂.arrows ++ q.arrows,
            (∃ p ∈ P, a ∈ p.2.arrows) ∨ (∃ r ∈ R, a ∈ r.2.arrows)) ∧
          (∃ a, (∃ p ∈ P, a ∈ p.2.arrows) ∧ (∃ r ∈ R, a ∈ r.2.arrows) ∧ a.1 = y) ∧
          (∀ p' ∈ P', p'.2.arrows.Disjoint (p₁.arrows ++ p₂.arrows ++ q.arrows)) ∧
          (∀ r' ∈ R', r'.2.arrows.Disjoint (p₁.arrows ++ p₂.arrows ++ q.arrows)) ∧
          (∀ p' ∈ P', ∀ r' ∈ R', ∀ a ∈ p'.2.arrows, a ∈ r'.2.arrows → a.1 ≠ y) :=
  ⟨singleOutBound, fun n ↦ le_trans (by decide) (three_le_singleOutBound n),
    fun h hP hR ↦ exists_onion_and_wellCrossing_of_card_eq_singleOutBound h hP hR⟩

end SingleOnion

end Papers.arxiv_2211_15477
