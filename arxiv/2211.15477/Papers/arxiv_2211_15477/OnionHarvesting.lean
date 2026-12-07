/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Bożyk, Oscar Defrain, Karolina
   Okrasa, Michał Pilipczuk, "On digraphs without onion star immersions", arXiv:2211.15477 (v2),
   https://arxiv.org/abs/2211.15477v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15477.SingleOnion
import Papers.arxiv_2211_15477.OnionStar

/-!
# Iterated Onion Harvesting and the Onion Harvesting Lemma

Formalization of iterated out-onion harvesting, reversal-dual in-onion harvesting, and the Onion
Harvesting Lemma:

1. **Threshold bound**: `Papers.arxiv_2211_15477.one_le_onionHarvestingBound`, proving
   `1 ≤ onionHarvestingBound t` (where `onionHarvestingBound` iterates `singleOutBound` `4 * t`
   times starting at `1`).
2. **Multiple out-onion harvesting**: `Papers.arxiv_2211_15477.exists_outOnions_and_wellCrossing`,
   extracting `t` pairwise arrow-disjoint onions with common source `x` and pairwise distinct sinks
   alongside a residual well-crossing pair of size `n` avoiding their arcs and sinks.
3. **Multiple in-onion harvesting**: `Papers.arxiv_2211_15477.exists_inOnions_and_wellCrossing`,
   obtained by arrow reversal on `ReverseHom Q`, extracting `t` pairwise arrow-disjoint onions with
   common sink `x` and pairwise distinct sources alongside a residual well-crossing pair of
   size `n`.
4. **Onion Harvesting Lemma**:
   `Papers.arxiv_2211_15477.hasDirectedImmersion_onionStar_of_wellCrossing` and its existential
   threshold form `Papers.arxiv_2211_15477.exists_onionHarvesting_bound`, assembling a directed
   immersion of `onionStarHom t` from `2 * t` harvested out-onions and `2 * t` harvested
   in-onions.

## Main declarations

* `Papers.arxiv_2211_15477.one_le_onionHarvestingBound`.
* `Papers.arxiv_2211_15477.exists_outOnions_and_wellCrossing`.
* `Papers.arxiv_2211_15477.exists_inOnions_and_wellCrossing`.
* `Papers.arxiv_2211_15477.hasDirectedImmersion_onionStar_of_wellCrossing`,
  `Papers.arxiv_2211_15477.exists_onionHarvesting_bound`.

## Source correspondence

Corresponds to `wc-lemma.tex` (lines 11–16 and 184–220):
* `\label{cor:multiple-out}` (`wc-lemma.tex`, lines 186–199):
  `Papers.arxiv_2211_15477.exists_outOnions_and_wellCrossing`.
* `\label{cor:multiple-in}` (`wc-lemma.tex`, lines 203–211):
  `Papers.arxiv_2211_15477.exists_inOnions_and_wellCrossing`.
* `\label{lem:wc}` (`wc-lemma.tex`, lines 14–16 and 215–219):
  `Papers.arxiv_2211_15477.hasDirectedImmersion_onionStar_of_wellCrossing`,
  `Papers.arxiv_2211_15477.exists_onionHarvesting_bound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_15477

open TauCeti Finset

universe u v

/-! ### 1. Onion-Harvesting Threshold -/

section Threshold

private lemma one_le_iterate_singleOutBound : ∀ k : ℕ, 1 ≤ singleOutBound^[k] 1
  | 0 => le_rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact le_trans (by decide : 1 ≤ 3) (three_le_singleOutBound _)

/-- The onion-harvesting threshold is always at least `1`. -/
theorem one_le_onionHarvestingBound (t : ℕ) : 1 ≤ onionHarvestingBound t := by
  rw [onionHarvestingBound_def]
  exact one_le_iterate_singleOutBound (4 * t)

end Threshold

/-! ### 2. Multiple Out-Onion Harvesting -/

section MultipleOutOnions

private lemma exists_outOnions_aux {V : Type u} {Q : V → V → Type v} {x : V} {n : ℕ} :
    ∀ {t : ℕ} {P : Finset (Σ v : V, ArrowWalk Q x v)} {R : Finset (Σ u : V, ArrowWalk Q u x)},
      IsWellCrossingPair Q x P R →
      P.card = singleOutBound^[t] n → R.card = singleOutBound^[t] n →
      ∃ (y : Fin t → V) (p₁ p₂ : ∀ i, ArrowWalk Q x (y i)) (q : ∀ i, ArrowWalk Q (y i) x)
        (P' : Finset (Σ v : V, ArrowWalk Q x v)) (R' : Finset (Σ u : V, ArrowWalk Q u x)),
        Function.Injective y ∧
        (∀ i, IsOnionTrails Q x (y i) (p₁ i) (p₂ i) (q i)) ∧
        (∀ i₁ i₂, i₁ ≠ i₂ →
          ((p₁ i₁).arrows ++ (p₂ i₁).arrows ++ (q i₁).arrows).Disjoint
            ((p₁ i₂).arrows ++ (p₂ i₂).arrows ++ (q i₂).arrows)) ∧
        IsWellCrossingPair Q x P' R' ∧ P'.card = n ∧ R'.card = n ∧
        (∀ p' ∈ P', ∀ a ∈ p'.2.arrows, ∃ p ∈ P, a ∈ p.2.arrows) ∧
        (∀ r' ∈ R', ∀ a ∈ r'.2.arrows, ∃ r ∈ R, a ∈ r.2.arrows) ∧
        (∀ i, ∀ a ∈ (p₁ i).arrows ++ (p₂ i).arrows ++ (q i).arrows,
          (∃ p ∈ P, a ∈ p.2.arrows) ∨ (∃ r ∈ R, a ∈ r.2.arrows)) ∧
        (∀ i, ∃ a, (∃ p ∈ P, a ∈ p.2.arrows) ∧ (∃ r ∈ R, a ∈ r.2.arrows) ∧ a.1 = y i) ∧
        (∀ i, ∀ p' ∈ P', p'.2.arrows.Disjoint ((p₁ i).arrows ++ (p₂ i).arrows ++ (q i).arrows)) ∧
        (∀ i, ∀ r' ∈ R', r'.2.arrows.Disjoint ((p₁ i).arrows ++ (p₂ i).arrows ++ (q i).arrows)) ∧
        (∀ i, ∀ p' ∈ P', ∀ r' ∈ R', ∀ a ∈ p'.2.arrows, a ∈ r'.2.arrows → a.1 ≠ y i)
  | 0, P, R, h, hP, hR =>
    ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, P, R,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, h, hP, hR,
      fun p hp a ha ↦ ⟨p, hp, ha⟩, fun r hr a ha ↦ ⟨r, hr, ha⟩,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | t + 1, P, R, h, hP, hR => by
    rw [Function.iterate_succ_apply'] at hP hR
    obtain ⟨y₀, p₁₀, p₂₀, q₀, P₁, R₁, hon₀, hwc₁, hP₁_card, hR₁_card, hP₁_sub, hR₁_sub,
        har₀, htail₀, hdisj_P₁₀, hdisj_R₁₀, hno_tail₀⟩ :=
      exists_onion_and_wellCrossing_of_card_eq_singleOutBound h hP hR
    obtain ⟨y', p₁', p₂', q', P', R', hy'_inj, hon', hdisj', hwc', hP'_card, hR'_card,
        hP'_sub, hR'_sub, har', htail', hdisj_P', hdisj_R', hno_tail'⟩ :=
      exists_outOnions_aux hwc₁ hP₁_card hR₁_card
    let y : Fin (t + 1) → V := Fin.cases y₀ y'
    let p₁ : ∀ k, ArrowWalk Q x (y k) := Fin.cases (motive := fun k ↦ ArrowWalk Q x (y k)) p₁₀ p₁'
    let p₂ : ∀ k, ArrowWalk Q x (y k) := Fin.cases (motive := fun k ↦ ArrowWalk Q x (y k)) p₂₀ p₂'
    let q : ∀ k, ArrowWalk Q (y k) x := Fin.cases (motive := fun k ↦ ArrowWalk Q (y k) x) q₀ q'
    have hy₀_ne : ∀ j : Fin t, y₀ ≠ y' j := fun j heq ↦ by
      obtain ⟨a, ⟨p₁_m, hp₁_m, hap₁⟩, ⟨r₁_m, hr₁_m, har₁⟩, ha_eq⟩ := htail' j
      exact hno_tail₀ p₁_m hp₁_m r₁_m hr₁_m a hap₁ har₁ (ha_eq.trans heq.symm)
    have hdisj₀' : ∀ j : Fin t,
        (p₁₀.arrows ++ p₂₀.arrows ++ q₀.arrows).Disjoint
          ((p₁' j).arrows ++ (p₂' j).arrows ++ (q' j).arrows) := fun j a ha₀ ha' ↦ by
      rcases har' j a ha' with ⟨pm, hpm, hapm⟩ | ⟨rm, hrm, harm⟩
      · exact hdisj_P₁₀ pm hpm hapm ha₀
      · exact hdisj_R₁₀ rm hrm harm ha₀
    refine ⟨y, p₁, p₂, q, P', R', ?_, ?_, ?_, hwc', hP'_card, hR'_card, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k₁ k₂; refine Fin.cases ?_ (fun j₁ ↦ ?_) k₁ <;> refine Fin.cases ?_ (fun j₂ ↦ ?_) k₂
      · exact fun _ ↦ rfl
      · exact fun heq ↦ (hy₀_ne j₂ heq).elim
      · exact fun heq ↦ (hy₀_ne j₁ heq.symm).elim
      · exact fun heq ↦ congrArg Fin.succ (hy'_inj heq)
    · exact Fin.cases hon₀ hon'
    · intro k₁ k₂; refine Fin.cases ?_ (fun j₁ ↦ ?_) k₁ <;> refine Fin.cases ?_ (fun j₂ ↦ ?_) k₂
      · exact fun hne ↦ (hne rfl).elim
      · exact fun _ ↦ hdisj₀' j₂
      · exact fun _ ↦ (hdisj₀' j₁).symm
      · exact fun hne ↦ hdisj' j₁ j₂ fun h ↦ hne (congrArg Fin.succ h)
    · intro p' hp' a ha
      obtain ⟨pm, hpm, hapm⟩ := hP'_sub p' hp' a ha
      exact hP₁_sub pm hpm a hapm
    · intro r' hr' a ha
      obtain ⟨rm, hrm, harm⟩ := hR'_sub r' hr' a ha
      exact hR₁_sub rm hrm a harm
    · refine Fin.cases har₀ fun j a ha ↦ ?_
      rcases har' j a ha with ⟨pm, hpm, hapm⟩ | ⟨rm, hrm, harm⟩
      · exact Or.inl (hP₁_sub pm hpm a hapm)
      · exact Or.inr (hR₁_sub rm hrm a harm)
    · refine Fin.cases htail₀ fun j ↦ ?_
      obtain ⟨a, ⟨pm, hpm, hapm⟩, ⟨rm, hrm, harm⟩, ha_eq⟩ := htail' j
      exact ⟨a, hP₁_sub pm hpm a hapm, hR₁_sub rm hrm a harm, ha_eq⟩
    · refine Fin.cases (fun p' hp' a ha₁ ha₂ ↦ ?_) hdisj_P'
      obtain ⟨pm, hpm, hapm⟩ := hP'_sub p' hp' a ha₁
      exact hdisj_P₁₀ pm hpm hapm ha₂
    · refine Fin.cases (fun r' hr' a ha₁ ha₂ ↦ ?_) hdisj_R'
      obtain ⟨rm, hrm, harm⟩ := hR'_sub r' hr' a ha₁
      exact hdisj_R₁₀ rm hrm harm ha₂
    · refine Fin.cases (fun p' hp' r' hr' a hap har ↦ ?_) hno_tail'
      obtain ⟨pm, hpm, hapm⟩ := hP'_sub p' hp' a hap
      obtain ⟨rm, hrm, harm⟩ := hR'_sub r' hr' a har
      exact hno_tail₀ pm hpm rm hrm a hapm harm

/-- Iterated out-onion harvesting: any well-crossing pair `(P, R)` rooted at `x` with
`P.card = R.card = singleOutBound^[t] n` yields `t` pairwise arrow-disjoint onions from `x` to `t`
pairwise distinct sinks `y i`, together with a residual well-crossing pair `(P', R')` of size `n`
whose arcs lie inside `(P, R)`, are arrow-disjoint from all `t` onions, and have no
`(P', R')`-crossings with tail `y i`. -/
theorem exists_outOnions_and_wellCrossing {V : Type u} {Q : V → V → Type v} {x : V} {n t : ℕ}
    {P : Finset (Σ v : V, ArrowWalk Q x v)} {R : Finset (Σ u : V, ArrowWalk Q u x)}
    (h : IsWellCrossingPair Q x P R)
    (hP : P.card = singleOutBound^[t] n) (hR : R.card = singleOutBound^[t] n) :
    ∃ (y : Fin t → V) (p₁ p₂ : ∀ i, ArrowWalk Q x (y i)) (q : ∀ i, ArrowWalk Q (y i) x)
      (P' : Finset (Σ v : V, ArrowWalk Q x v)) (R' : Finset (Σ u : V, ArrowWalk Q u x)),
      Function.Injective y ∧
      (∀ i, IsOnionTrails Q x (y i) (p₁ i) (p₂ i) (q i)) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ →
        ((p₁ i₁).arrows ++ (p₂ i₁).arrows ++ (q i₁).arrows).Disjoint
          ((p₁ i₂).arrows ++ (p₂ i₂).arrows ++ (q i₂).arrows)) ∧
      IsWellCrossingPair Q x P' R' ∧ P'.card = n ∧ R'.card = n ∧
      (∀ p' ∈ P', ∀ a ∈ p'.2.arrows, ∃ p ∈ P, a ∈ p.2.arrows) ∧
      (∀ r' ∈ R', ∀ a ∈ r'.2.arrows, ∃ r ∈ R, a ∈ r.2.arrows) ∧
      (∀ i, ∀ a ∈ (p₁ i).arrows ++ (p₂ i).arrows ++ (q i).arrows,
        (∃ p ∈ P, a ∈ p.2.arrows) ∨ (∃ r ∈ R, a ∈ r.2.arrows)) ∧
      (∀ i, ∀ p' ∈ P', p'.2.arrows.Disjoint ((p₁ i).arrows ++ (p₂ i).arrows ++ (q i).arrows)) ∧
      (∀ i, ∀ r' ∈ R', r'.2.arrows.Disjoint ((p₁ i).arrows ++ (p₂ i).arrows ++ (q i).arrows)) ∧
      (∀ i, ∀ p' ∈ P', ∀ r' ∈ R', ∀ a ∈ p'.2.arrows, a ∈ r'.2.arrows → a.1 ≠ y i) := by
  obtain ⟨y, p₁, p₂, q, P', R', hy, hon, hdisj, hwc', hP', hR', hP'_sub, hR'_sub, har, -,
      hdisj_P', hdisj_R', hno_tail⟩ := exists_outOnions_aux h hP hR
  exact ⟨y, p₁, p₂, q, P', R', hy, hon, hdisj, hwc', hP', hR', hP'_sub, hR'_sub, har,
    hdisj_P', hdisj_R', hno_tail⟩

end MultipleOutOnions

/-! ### 3. Multiple In-Onion Harvesting -/

section MultipleInOnions

private lemma reverseArrow_mem_arrows_reverse_iff {V : Type u} {Q : V → V → Type v} {s t : V}
    (p : ArrowWalk Q s t) (a : Σ u₁ u₂, Q u₁ u₂) :
    reverseArrow (Q := Q) a ∈ p.reverse.arrows ↔ a ∈ p.arrows := by
  rw [ArrowWalk.arrows_reverse, List.mem_reverse,
    List.mem_map_of_injective (reverseArrow (Q := Q)).injective]

private lemma mem_arrows_reverse_iff {V : Type u} {Q : V → V → Type v} {s t : V}
    (w : ArrowWalk (ReverseHom Q) s t) (a : Σ u₁ u₂, Q u₁ u₂) :
    a ∈ w.reverse.arrows ↔ reverseArrow (Q := Q) a ∈ w.arrows := by
  rw [← reverseArrow_mem_arrows_reverse_iff w.reverse a, ArrowWalk.reverse_reverse]

private lemma mem_onion_reverse_iff {V : Type u} {Q : V → V → Type v} {x y : V}
    (p₁ p₂ : ArrowWalk (ReverseHom Q) x y) (q : ArrowWalk (ReverseHom Q) y x)
    (a : Σ u₁ u₂, Q u₁ u₂) :
    a ∈ p₁.reverse.arrows ++ p₂.reverse.arrows ++ q.reverse.arrows ↔
      reverseArrow (Q := Q) a ∈ p₁.arrows ++ p₂.arrows ++ q.arrows := by
  simp only [List.mem_append, mem_arrows_reverse_iff]

/-- Iterated in-onion harvesting: any well-crossing pair `(P, R)` rooted at `x` with
`P.card = R.card = singleOutBound^[t] n` yields `t` pairwise arrow-disjoint onions from `t`
pairwise distinct sources `z j` to `x`, together with a residual well-crossing pair `(P', R')` of
size `n` whose arcs lie inside `(P, R)` and are arrow-disjoint from all `t` onions. -/
theorem exists_inOnions_and_wellCrossing {V : Type u} {Q : V → V → Type v} {x : V} {n t : ℕ}
    {P : Finset (Σ v : V, ArrowWalk Q x v)} {R : Finset (Σ u : V, ArrowWalk Q u x)}
    (h : IsWellCrossingPair Q x P R)
    (hP : P.card = singleOutBound^[t] n) (hR : R.card = singleOutBound^[t] n) :
    ∃ (z : Fin t → V) (p₁ p₂ : ∀ j, ArrowWalk Q (z j) x) (q : ∀ j, ArrowWalk Q x (z j))
      (P' : Finset (Σ v : V, ArrowWalk Q x v)) (R' : Finset (Σ u : V, ArrowWalk Q u x)),
      Function.Injective z ∧
      (∀ j, IsOnionTrails Q (z j) x (p₁ j) (p₂ j) (q j)) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ →
        ((p₁ j₁).arrows ++ (p₂ j₁).arrows ++ (q j₁).arrows).Disjoint
          ((p₁ j₂).arrows ++ (p₂ j₂).arrows ++ (q j₂).arrows)) ∧
      IsWellCrossingPair Q x P' R' ∧ P'.card = n ∧ R'.card = n ∧
      (∀ p' ∈ P', ∀ a ∈ p'.2.arrows, ∃ p ∈ P, a ∈ p.2.arrows) ∧
      (∀ r' ∈ R', ∀ a ∈ r'.2.arrows, ∃ r ∈ R, a ∈ r.2.arrows) ∧
      (∀ j, ∀ a ∈ (p₁ j).arrows ++ (p₂ j).arrows ++ (q j).arrows,
        (∃ p ∈ P, a ∈ p.2.arrows) ∨ (∃ r ∈ R, a ∈ r.2.arrows)) ∧
      (∀ j, ∀ p' ∈ P', p'.2.arrows.Disjoint ((p₁ j).arrows ++ (p₂ j).arrows ++ (q j).arrows)) ∧
      (∀ j, ∀ r' ∈ R', r'.2.arrows.Disjoint ((p₁ j).arrows ++ (p₂ j).arrows ++ (q j).arrows)) := by
  let Prev := R.map (reverseInPath Q x).toEmbedding
  let Rrev := P.map (reverseOutPath Q x).toEmbedding
  have hwc_rev : IsWellCrossingPair (ReverseHom Q) x Prev Rrev :=
    (isWellCrossingPair_reverse_iff P R).2 h
  obtain ⟨z, p₁r, p₂r, qr, P'r, R'r, hz, hon_r, hdisj_r, hwc'_r, hP'r_card, hR'r_card,
      hP'r_sub, hR'r_sub, har_r, hdisj_P'r, hdisj_R'r, -⟩ :=
    exists_outOnions_and_wellCrossing hwc_rev
      (by rw [card_map, hR]) (by rw [card_map, hP])
  let P' := R'r.map (reverseOutPath Q x).symm.toEmbedding
  let R' := P'r.map (reverseInPath Q x).symm.toEmbedding
  have hP'_map : P'.map (reverseOutPath Q x).toEmbedding = R'r := by ext; simp [P']
  have hR'_map : R'.map (reverseInPath Q x).toEmbedding = P'r := by ext; simp [R']
  have hwc' : IsWellCrossingPair Q x P' R' := by
    rw [← isWellCrossingPair_reverse_iff P' R', hR'_map, hP'_map]; exact hwc'_r
  refine ⟨z, fun j ↦ (p₁r j).reverse, fun j ↦ (p₂r j).reverse, fun j ↦ (qr j).reverse,
    P', R', hz, fun j ↦ (hon_r j).reverse, ?_, hwc', by rw [card_map, hR'r_card],
    by rw [card_map, hP'r_card], ?_, ?_, ?_, ?_, ?_⟩
  · intro j₁ j₂ hne a ha₁ ha₂
    rw [mem_onion_reverse_iff] at ha₁ ha₂
    exact hdisj_r j₁ j₂ hne ha₁ ha₂
  · intro p' hp' a ha
    obtain ⟨rr', hrr', rfl⟩ := mem_map.1 hp'
    rw [Equiv.coe_toEmbedding, reverseOutPath_symm_apply, mem_arrows_reverse_iff] at ha
    obtain ⟨rr, hrr, harr⟩ := hR'r_sub rr' hrr' _ ha
    obtain ⟨p, hp, rfl⟩ := mem_map.1 hrr
    rw [Equiv.coe_toEmbedding, reverseOutPath_apply, reverseArrow_mem_arrows_reverse_iff] at harr
    exact ⟨p, hp, harr⟩
  · intro r' hr' a ha
    obtain ⟨pr', hpr', rfl⟩ := mem_map.1 hr'
    rw [Equiv.coe_toEmbedding, reverseInPath_symm_apply, mem_arrows_reverse_iff] at ha
    obtain ⟨pr, hpr, hapr⟩ := hP'r_sub pr' hpr' _ ha
    obtain ⟨r, hr, rfl⟩ := mem_map.1 hpr
    rw [Equiv.coe_toEmbedding, reverseInPath_apply, reverseArrow_mem_arrows_reverse_iff] at hapr
    exact ⟨r, hr, hapr⟩
  · intro j a ha
    rw [mem_onion_reverse_iff] at ha
    rcases har_r j (reverseArrow (Q := Q) a) ha with ⟨pr, hpr, hapr⟩ | ⟨rr, hrr, harr⟩
    · obtain ⟨r, hr, rfl⟩ := mem_map.1 hpr
      rw [Equiv.coe_toEmbedding, reverseInPath_apply, reverseArrow_mem_arrows_reverse_iff] at hapr
      exact Or.inr ⟨r, hr, hapr⟩
    · obtain ⟨p, hp, rfl⟩ := mem_map.1 hrr
      rw [Equiv.coe_toEmbedding, reverseOutPath_apply, reverseArrow_mem_arrows_reverse_iff] at harr
      exact Or.inl ⟨p, hp, harr⟩
  · intro j p' hp' a ha₁ ha₂
    obtain ⟨rr', hrr', rfl⟩ := mem_map.1 hp'
    rw [Equiv.coe_toEmbedding, reverseOutPath_symm_apply, mem_arrows_reverse_iff] at ha₁
    rw [mem_onion_reverse_iff] at ha₂
    exact hdisj_R'r j rr' hrr' ha₁ ha₂
  · intro j r' hr' a ha₁ ha₂
    obtain ⟨pr', hpr', rfl⟩ := mem_map.1 hr'
    rw [Equiv.coe_toEmbedding, reverseInPath_symm_apply, mem_arrows_reverse_iff] at ha₁
    rw [mem_onion_reverse_iff] at ha₂
    exact hdisj_P'r j pr' hpr' ha₁ ha₂

end MultipleInOnions

/-! ### 4. The Onion Harvesting Lemma -/

section OnionHarvesting

private lemma exists_disjoint_subonion_indices {V : Type u} {t : ℕ}
    {y z : Fin (2 * t) → V} (hy : Function.Injective y) (hz : Function.Injective z) :
    ∃ (eI eJ : Fin t → Fin (2 * t)),
      Function.Injective eI ∧ Function.Injective eJ ∧ ∀ i j, y (eI i) ≠ z (eJ j) := by
  classical
  let A : Finset V := univ.image y
  let B : Finset V := univ.image z
  have hA_card : A.card = 2 * t := by rw [card_image_of_injective _ hy, card_fin]
  have hB_card : B.card = 2 * t := by rw [card_image_of_injective _ hz, card_fin]
  let M : Finset V := A ∩ B
  have hM_le : M.card ≤ 2 * t := hA_card ▸ card_le_card inter_subset_left
  have hAB_sdiff : (A \ B).card + M.card = 2 * t :=
    hA_card ▸ card_sdiff_add_card_inter A B
  have hBA_sdiff : (B \ A).card + M.card = 2 * t := by
    rw [← hB_card]; change (B \ A).card + (A ∩ B).card = _
    rw [inter_comm]; exact card_sdiff_add_card_inter B A
  obtain ⟨C₁, hC₁_sub, hC₁_card⟩ := exists_subset_card_eq (Nat.div_le_self M.card 2)
  let C₂ : Finset V := M \ C₁
  have hC₂_card : C₂.card + C₁.card = M.card := card_sdiff_add_card_eq_card hC₁_sub
  let A₁ : Finset V := (A \ B) ∪ C₁
  let B₁ : Finset V := (B \ A) ∪ C₂
  have hA₁_sub : A₁ ⊆ A := union_subset sdiff_subset (hC₁_sub.trans inter_subset_left)
  have hB₁_sub : B₁ ⊆ B := union_subset sdiff_subset (sdiff_subset.trans inter_subset_right)
  have hdisj_A₁ : Disjoint (A \ B) C₁ := disjoint_left.2 fun v hv₁ hv₂ ↦
    (mem_sdiff.1 hv₁).2 (mem_inter.1 (hC₁_sub hv₂)).2
  have hdisj_B₁ : Disjoint (B \ A) C₂ := disjoint_left.2 fun v hv₁ hv₂ ↦
    (mem_sdiff.1 hv₁).2 (mem_inter.1 (mem_sdiff.1 hv₂).1).1
  have hA₁_card : t ≤ A₁.card := by
    have := card_union_of_disjoint hdisj_A₁; change A₁.card = _ at this; omega
  have hB₁_card : t ≤ B₁.card := by
    have := card_union_of_disjoint hdisj_B₁; change B₁.card = _ at this; omega
  have hA₁_B₁_disj : ∀ v ∈ A₁, v ∉ B₁ := fun v hvA hvB ↦ by
    rcases mem_union.1 hvA with hvAB | hvC₁
    · exact (mem_sdiff.1 hvAB).2 (hB₁_sub hvB)
    · rcases mem_union.1 hvB with hvBA | hvC₂
      · exact (mem_sdiff.1 hvBA).2 (hA₁_sub hvA)
      · exact (mem_sdiff.1 hvC₂).2 hvC₁
  let I₀ : Finset (Fin (2 * t)) := univ.filter fun i ↦ y i ∈ A₁
  let J₀ : Finset (Fin (2 * t)) := univ.filter fun j ↦ z j ∈ B₁
  have hI₀_img : I₀.image y = A₁ := subset_antisymm
    (image_subset_iff.2 fun i hi ↦ (mem_filter.1 hi).2) fun v hv ↦ by
      obtain ⟨i, -, rfl⟩ := mem_image.1 (hA₁_sub hv)
      exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ i, hv⟩, rfl⟩
  have hJ₀_img : J₀.image z = B₁ := subset_antisymm
    (image_subset_iff.2 fun j hj ↦ (mem_filter.1 hj).2) fun v hv ↦ by
      obtain ⟨j, -, rfl⟩ := mem_image.1 (hB₁_sub hv)
      exact mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ j, hv⟩, rfl⟩
  have hI₀_card : t ≤ I₀.card := by rwa [← card_image_of_injective I₀ hy, hI₀_img]
  have hJ₀_card : t ≤ J₀.card := by rwa [← card_image_of_injective J₀ hz, hJ₀_img]
  obtain ⟨I, hI_sub, hI_card⟩ := exists_subset_card_eq hI₀_card
  obtain ⟨J, hJ_sub, hJ_card⟩ := exists_subset_card_eq hJ₀_card
  let eqI : Fin t ≃ I := (Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans hI_card)).symm
  let eqJ : Fin t ≃ J := (Fintype.equivFinOfCardEq ((Fintype.card_coe J).trans hJ_card)).symm
  refine ⟨fun i ↦ (eqI i).1, fun j ↦ (eqJ j).1,
    Subtype.val_injective.comp eqI.injective, Subtype.val_injective.comp eqJ.injective,
    fun i j heq ↦ hA₁_B₁_disj (y (eqI i).1) (mem_filter.1 (hI_sub (eqI i).2)).2 ?_⟩
  rw [heq]; exact (mem_filter.1 (hJ_sub (eqJ j).2)).2

/-- **Onion Harvesting Lemma**: if `(P, R)` is a well-crossing pair rooted at `x` in `Q` with
`onionHarvestingBound t ≤ P.card` and `onionHarvestingBound t ≤ R.card`, then `Q` admits a
directed immersion of the `t`-onion star `onionStarHom t`. -/
theorem hasDirectedImmersion_onionStar_of_wellCrossing {V : Type u} {Q : V → V → Type v}
    {x : V} {t : ℕ}
    {P : Finset (Σ v : V, ArrowWalk Q x v)} {R : Finset (Σ u : V, ArrowWalk Q u x)}
    (h : IsWellCrossingPair Q x P R)
    (hP : onionHarvestingBound t ≤ P.card) (hR : onionHarvestingBound t ≤ R.card) :
    HasDirectedImmersion (onionStarHom t) Q := by
  obtain ⟨P₀, hP₀_sub, hP₀_card⟩ := exists_subset_card_eq hP
  obtain ⟨R₀, hR₀_sub, hR₀_card⟩ := exists_subset_card_eq hR
  have hiter : onionHarvestingBound t = singleOutBound^[2 * t] (singleOutBound^[2 * t] 1) := by
    rw [onionHarvestingBound_def, show 4 * t = 2 * t + 2 * t by omega, Function.iterate_add_apply]
  rw [hiter] at hP₀_card hR₀_card
  obtain ⟨y₀, out₁₀, out₂₀, outBack₀, P₁, R₁, hy₀, hout₀, hout₀_disj, hwc₁, hP₁_card, hR₁_card,
      -, -, -, hdisj_P₁, hdisj_R₁, -⟩ :=
    exists_outOnions_and_wellCrossing (h.subset hP₀_sub hR₀_sub) hP₀_card hR₀_card
  obtain ⟨z₀, in₁₀, in₂₀, inBack₀, _, _, hz₀, hin₀, hin₀_disj, -, -, -, -, -, hin_arcs, -, -⟩ :=
    exists_inOnions_and_wellCrossing hwc₁ hP₁_card hR₁_card
  have hout_in₀_disj : ∀ i j : Fin (2 * t),
      ((out₁₀ i).arrows ++ (out₂₀ i).arrows ++ (outBack₀ i).arrows).Disjoint
        ((in₁₀ j).arrows ++ (in₂₀ j).arrows ++ (inBack₀ j).arrows) := fun i j a ha_out ha_in ↦ by
    rcases hin_arcs j a ha_in with ⟨p₁, hp₁, hap₁⟩ | ⟨r₁, hr₁, har₁⟩
    · exact hdisj_P₁ i p₁ hp₁ hap₁ ha_out
    · exact hdisj_R₁ i r₁ hr₁ har₁ ha_out
  obtain ⟨eI, eJ, heI, heJ, hyz⟩ := exists_disjoint_subonion_indices hy₀ hz₀
  exact hasDirectedImmersion_onionStar_of_onions x (fun i ↦ y₀ (eI i)) (fun j ↦ z₀ (eJ j))
    (hy₀.comp heI) (hz₀.comp heJ) hyz
    (fun i ↦ out₁₀ (eI i)) (fun i ↦ out₂₀ (eI i)) (fun i ↦ outBack₀ (eI i))
    (fun j ↦ in₁₀ (eJ j)) (fun j ↦ in₂₀ (eJ j)) (fun j ↦ inBack₀ (eJ j))
    (fun i ↦ hout₀ (eI i)) (fun j ↦ hin₀ (eJ j))
    (fun i₁ i₂ hne ↦ hout₀_disj (eI i₁) (eI i₂) (heI.ne hne))
    (fun j₁ j₂ hne ↦ hin₀_disj (eJ j₁) (eJ j₂) (heJ.ne hne))
    (fun i j ↦ hout_in₀_disj (eI i) (eJ j))

/-- Existential threshold form of the **Onion Harvesting Lemma**: there exists a function
`F : ℕ → ℕ` (`1 ≤ F t` for all `t`) such that any multidigraph containing a well-crossing pair
`(P, R)` with `F t ≤ P.card` and `F t ≤ R.card` admits a directed immersion of `onionStarHom t`. -/
theorem exists_onionHarvesting_bound :
    ∃ F : ℕ → ℕ, (∀ t, 1 ≤ F t) ∧
      ∀ {V : Type u} {Q : V → V → Type v} {x : V} {t : ℕ}
        {P : Finset (Σ v : V, ArrowWalk Q x v)} {R : Finset (Σ u : V, ArrowWalk Q u x)},
        IsWellCrossingPair Q x P R → F t ≤ P.card → F t ≤ R.card →
        HasDirectedImmersion (onionStarHom t) Q :=
  ⟨onionHarvestingBound, one_le_onionHarvestingBound,
    fun h hP hR ↦ hasDirectedImmersion_onionStar_of_wellCrossing h hP hR⟩

end OnionHarvesting

end Papers.arxiv_2211_15477
