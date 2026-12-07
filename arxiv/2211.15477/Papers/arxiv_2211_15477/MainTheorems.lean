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

public import Papers.arxiv_2211_15477.OnionHarvesting

import PaperLib.Combinatorics.Ramsey.BipartiteRamsey
import Papers.arxiv_2211_15477.OnionStar

/-!
# Main Theorems: Path Uncrossing and No-Cut Onion Star Immersions

This module proves the two main theorems on directed onion-star immersions in multidigraphs under
standard Lean axioms:

1. **Threshold monotonicity and iterate growth**:
   `Papers.arxiv_2211_15477.one_le_uncrossingBound`,
   `Papers.arxiv_2211_15477.le_uncrossingBound_right`,
   `Papers.arxiv_2211_15477.le_iterate_uncrossingBound`, and
   `Papers.arxiv_2211_15477.two_le_iterate_uncrossingBound` for the bounds `uncrossingBound` and
   `noCutBound` defined in `Papers.arxiv_2211_15477.Defs`.
2. **Path-family uncrossing lemma (`lem:onion-harvesting`)**:
   `Papers.arxiv_2211_15477.onionStar_or_disjoint_subfamilies_of_card_ge` and its existential
   strict-inequality form `Papers.arxiv_2211_15477.exists_uncrossing_bound_set`, showing via
   Thomason's bipartite Ramsey bound and the Onion Harvesting Lemma that sufficiently large pairwise
   arrow-disjoint simple-path families out of and into `y` yield either a `t`-onion star immersion
   or mutually arrow-disjoint `k`-subfamilies.
3. **Two-way path uncrossing (`thm:onion-harvesting`)**:
   `Papers.arxiv_2211_15477.onionStar_or_arcDisjoint_both_ways_of_hasArcDisjointPaths`,
   `Papers.arxiv_2211_15477.onionStar_or_arcDisjoint_both_ways`, and
   `Papers.arxiv_2211_15477.exists_onionStar_or_arcDisjoint_both_ways`:
   any two distinct vertices with `> uncrossingBound t k` arc-disjoint paths in both directions
   yield either a `t`-onion star immersion or `k` paths from `x` to `y` and `k` paths from `y`
   to `x` that are all `2k` pairwise arrow-disjoint.
4. **No-cut onion star theorem (`thm:no-cut`)**:
   `Papers.arxiv_2211_15477.hasDirectedImmersion_onionStar_of_le_maxArcDisjointPaths` and
   `Papers.arxiv_2211_15477.exists_noCut_onionStar_bound`: any finite multidigraph containing
   `2t + 1` vertices whose distinct pairs are at least `noCutBound t` arc-connected admits a
   `t`-onion star immersion.
5. **Non-vacuity witnesses**: `Papers.arxiv_2211_15477.exists_noCut_witness` and
   `Papers.arxiv_2211_15477.exists_twoWayUncrossing_disjoint_witness`.

## Main declarations

* `Papers.arxiv_2211_15477.one_le_uncrossingBound`,
  `Papers.arxiv_2211_15477.le_uncrossingBound_right`,
  `Papers.arxiv_2211_15477.le_iterate_uncrossingBound`,
  `Papers.arxiv_2211_15477.two_le_iterate_uncrossingBound`.
* `Papers.arxiv_2211_15477.onionStar_or_disjoint_subfamilies_of_card_ge`,
  `Papers.arxiv_2211_15477.exists_uncrossing_bound_set`.
* `Papers.arxiv_2211_15477.onionStar_or_arcDisjoint_both_ways_of_hasArcDisjointPaths`,
  `Papers.arxiv_2211_15477.onionStar_or_arcDisjoint_both_ways`,
  `Papers.arxiv_2211_15477.exists_onionStar_or_arcDisjoint_both_ways`.
* `Papers.arxiv_2211_15477.hasDirectedImmersion_onionStar_of_le_maxArcDisjointPaths`,
  `Papers.arxiv_2211_15477.exists_noCut_onionStar_bound`.
* `Papers.arxiv_2211_15477.exists_noCut_witness`,
  `Papers.arxiv_2211_15477.exists_twoWayUncrossing_disjoint_witness`.

## Source correspondence

Corresponds to `intro.tex` and `proof.tex`:
* `proof.tex`, `\label{lem:onion-harvesting}` (lines 8–28):
  `Papers.arxiv_2211_15477.onionStar_or_disjoint_subfamilies_of_card_ge`,
  `Papers.arxiv_2211_15477.exists_uncrossing_bound_set`.
* `intro.tex`, `\label{thm:onion-harvesting}` (lines 54–61):
  `Papers.arxiv_2211_15477.onionStar_or_arcDisjoint_both_ways_of_hasArcDisjointPaths`,
  `Papers.arxiv_2211_15477.onionStar_or_arcDisjoint_both_ways`,
  `Papers.arxiv_2211_15477.exists_onionStar_or_arcDisjoint_both_ways`.
* `intro.tex`, `\label{thm:no-cut}` (lines 35–38) and `proof.tex` (lines 32–69):
  `Papers.arxiv_2211_15477.hasDirectedImmersion_onionStar_of_le_maxArcDisjointPaths`,
  `Papers.arxiv_2211_15477.exists_noCut_onionStar_bound`.

## Formalization notes

* In `proof.tex`, line 12 states `\label{lem:onion-harvesting}` with
  strict inequalities `|𝒫| > g(t, k)` and `|𝒬| > g(t, k)`, whereas lines 20–25 prove the
  non-strict threshold `g(t, k) = 2^N (N - 1) + 1` and line 58 applies
  `\label{lem:onion-harvesting}` with equality `|𝒫_i| = g(t, k)`. We prove the sharper non-strict
  bound `Papers.arxiv_2211_15477.onionStar_or_disjoint_subfamilies_of_card_ge` directly and
  deduce the strict-inequality statement `Papers.arxiv_2211_15477.exists_uncrossing_bound_set`
  as a corollary.
-/

public section

namespace Papers.arxiv_2211_15477

open TauCeti Finset

universe u v

/-! ### 1. Threshold Bounds -/

section Thresholds

/-- The uncrossing threshold is always at least `1`. -/
theorem one_le_uncrossingBound (t k : ℕ) : 1 ≤ uncrossingBound t k := by
  rw [uncrossingBound_def]
  exact Nat.le_add_left 1 _

/-- The uncrossing threshold is always at least its second argument `k`. -/
theorem le_uncrossingBound_right (t k : ℕ) : k ≤ uncrossingBound t k := by
  rw [uncrossingBound_def]
  set N := max k (onionHarvestingBound t)
  have hN : 1 ≤ N := (one_le_onionHarvestingBound t).trans (le_max_right k _)
  have hkN : k ≤ N := le_max_left k _
  rcases Nat.eq_or_lt_of_le hN with h1 | hgt
  · rw [← h1] at hkN; omega
  · have hpow : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
    have hmul : 2 ^ N ≤ 2 ^ N * (N - 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- Iterating `uncrossingBound t` does not decrease the starting size `k`. -/
theorem le_iterate_uncrossingBound (t m k : ℕ) : k ≤ (uncrossingBound t)^[m] k := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_uncrossingBound_right t _)

/-- Iterating `uncrossingBound t` starting from `2` always stays at least `2`. -/
theorem two_le_iterate_uncrossingBound (t m : ℕ) : 2 ≤ (uncrossingBound t)^[m] 2 :=
  le_iterate_uncrossingBound t m 2

end Thresholds

/-! ### 2. Path-Family Uncrossing (`lem:onion-harvesting`) -/

section PathFamilyUncrossing

/-- **Path-family uncrossing lemma**: given finite families `P` of pairwise arrow-disjoint simple
paths starting at `y` and `R` of pairwise arrow-disjoint simple paths ending at `y`, each of
cardinality at least `uncrossingBound t k`, either `Q` admits a `t`-onion star immersion or `P` and
`R` contain `k`-element subfamilies that are mutually arrow-disjoint. -/
theorem onionStar_or_disjoint_subfamilies_of_card_ge {V : Type u} {Q : V → V → Type v}
    {y : V} {t k : ℕ}
    {P : Finset (Σ v : V, ArrowWalk Q y v)} {R : Finset (Σ u : V, ArrowWalk Q u y)}
    (hP_path : ∀ p ∈ P, p.2.IsPath) (hR_path : ∀ q ∈ R, q.2.IsPath)
    (hP_disj : Set.Pairwise (P : Set (Σ v : V, ArrowWalk Q y v)) fun p₁ p₂ ↦
      p₁.2.arrows.Disjoint p₂.2.arrows)
    (hR_disj : Set.Pairwise (R : Set (Σ u : V, ArrowWalk Q u y)) fun q₁ q₂ ↦
      q₁.2.arrows.Disjoint q₂.2.arrows)
    (hP_card : uncrossingBound t k ≤ P.card) (hR_card : uncrossingBound t k ≤ R.card) :
    HasDirectedImmersion (onionStarHom t) Q ∨
    ∃ P' ⊆ P, ∃ R' ⊆ R, P'.card = k ∧ R'.card = k ∧
      ∀ p ∈ P', ∀ q ∈ R', p.2.arrows.Disjoint q.2.arrows := by
  set N := max k (onionHarvestingBound t)
  have hN_one : 1 ≤ N := (one_le_onionHarvestingBound t).trans (le_max_right k _)
  rw [uncrossingBound_def] at hP_card hR_card
  obtain ⟨P', hP'_sub, R', hR'_sub, hP'_card, hR'_card, hcomp | hanti⟩ :=
    PaperLib.SimpleGraph.exists_complete_or_anticomplete_of_card_ge hN_one
      (fun (p : Σ v : V, ArrowWalk Q y v) (q : Σ u : V, ArrowWalk Q u y) ↦
        ¬ p.2.arrows.Disjoint q.2.arrows) hP_card hR_card
  · refine Or.inl (hasDirectedImmersion_onionStar_of_wellCrossing ?_
      ((le_max_right k _).trans hP'_card.symm.le)
      ((le_max_right k _).trans hR'_card.symm.le))
    rw [isWellCrossingPair_iff]
    exact ⟨fun p hp ↦ hP_path p (hP'_sub hp), fun q hq ↦ hR_path q (hR'_sub hq),
      hP_disj.mono hP'_sub, hR_disj.mono hR'_sub, hcomp⟩
  · obtain ⟨P'', hP''_sub, hP''_card⟩ :=
      Finset.exists_subset_card_eq ((le_max_left k (onionHarvestingBound t)).trans hP'_card.ge)
    obtain ⟨R'', hR''_sub, hR''_card⟩ :=
      Finset.exists_subset_card_eq ((le_max_left k (onionHarvestingBound t)).trans hR'_card.ge)
    refine Or.inr ⟨P'', hP''_sub.trans hP'_sub, R'', hR''_sub.trans hR'_sub,
      hP''_card, hR''_card, fun p hp q hq ↦ ?_⟩
    exact not_not.1 (hanti p (hP''_sub hp) q (hR''_sub hq))

/-- Existential strict-inequality form of path-family uncrossing: there exists `g : ℕ → ℕ → ℕ`
such that whenever `P` and `R` are finite families of pairwise arrow-disjoint simple paths starting
at `y` and ending at `y` with `g t k < P.card` and `g t k < R.card`, either `Q` admits a `t`-onion
star immersion or `P` and `R` contain mutually arrow-disjoint `k`-element subfamilies. -/
theorem exists_uncrossing_bound_set :
    ∃ g : ℕ → ℕ → ℕ,
      ∀ {V : Type u} {Q : V → V → Type v} {y : V} {t k : ℕ}
        {P : Finset (Σ v : V, ArrowWalk Q y v)} {R : Finset (Σ u : V, ArrowWalk Q u y)},
        (∀ p ∈ P, p.2.IsPath) → (∀ q ∈ R, q.2.IsPath) →
        Set.Pairwise (P : Set (Σ v : V, ArrowWalk Q y v))
          (fun p₁ p₂ ↦ p₁.2.arrows.Disjoint p₂.2.arrows) →
        Set.Pairwise (R : Set (Σ u : V, ArrowWalk Q u y))
          (fun q₁ q₂ ↦ q₁.2.arrows.Disjoint q₂.2.arrows) →
        g t k < P.card → g t k < R.card →
        HasDirectedImmersion (onionStarHom t) Q ∨
        ∃ P' ⊆ P, ∃ R' ⊆ R, P'.card = k ∧ R'.card = k ∧
          ∀ p ∈ P', ∀ q ∈ R', p.2.arrows.Disjoint q.2.arrows :=
  ⟨uncrossingBound, fun hP hR hPd hRd hPc hRc ↦
    onionStar_or_disjoint_subfamilies_of_card_ge hP hR hPd hRd hPc.le hRc.le⟩

end PathFamilyUncrossing

/-! ### 3. Two-Way Path Uncrossing (`thm:onion-harvesting`) -/

section TwoWayUncrossing

/-- **Two-way onion harvesting (`HasArcDisjointPaths` form)**: if there exist `uncrossingBound t k`
pairwise arrow-disjoint simple paths from `x` to `y` and `uncrossingBound t k` from `y` to `x`
(`x ≠ y`), then either `Q` admits a `t`-onion star immersion or there exist `k` paths `x → y` and
`k` paths `y → x` that are all `2 * k` pairwise arrow-disjoint. -/
theorem onionStar_or_arcDisjoint_both_ways_of_hasArcDisjointPaths
    {V : Type u} {Q : V → V → Type v} {x y : V} {t k : ℕ} (hxy : x ≠ y)
    (hP : HasArcDisjointPaths Q x y (uncrossingBound t k))
    (hR : HasArcDisjointPaths Q y x (uncrossingBound t k)) :
    HasDirectedImmersion (onionStarHom t) Q ∨
    ∃ (p : Fin k → ArrowWalk Q x y) (q : Fin k → ArrowWalk Q y x),
      (∀ i, (p i).IsPath) ∧ (∀ j, (q j).IsPath) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → (p i₁).arrows.Disjoint (p i₂).arrows) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → (q j₁).arrows.Disjoint (q j₂).arrows) ∧
      (∀ i j, (p i).arrows.Disjoint (q j).arrows) := by
  classical
  obtain ⟨p₀, hp₀_path, hp₀_disj⟩ := (hasArcDisjointPaths_iff _ _ _ _).1 hP
  obtain ⟨q₀, hq₀_path, hq₀_disj⟩ := (hasArcDisjointPaths_iff _ _ _ _).1 hR
  have hp₀_inj : Function.Injective p₀ := injective_of_pairwise_disjoint_arrows hxy hp₀_disj
  have hq₀_inj : Function.Injective q₀ := injective_of_pairwise_disjoint_arrows hxy.symm hq₀_disj
  let fP : Fin (uncrossingBound t k) ↪ Σ v : V, ArrowWalk Q x v :=
    ⟨fun i ↦ ⟨y, p₀ i⟩, fun _ _ heq ↦ hp₀_inj (eq_of_heq (Sigma.mk.inj_iff.1 heq).2)⟩
  let fR : Fin (uncrossingBound t k) ↪ Σ u : V, ArrowWalk Q u x :=
    ⟨fun j ↦ ⟨y, q₀ j⟩, fun _ _ heq ↦ hq₀_inj (eq_of_heq (Sigma.mk.inj_iff.1 heq).2)⟩
  let P : Finset (Σ v : V, ArrowWalk Q x v) := Finset.univ.map fP
  let R : Finset (Σ u : V, ArrowWalk Q u x) := Finset.univ.map fR
  have hP_path : ∀ p ∈ P, p.2.IsPath := fun _ hp ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hp; exact hp₀_path i
  have hR_path : ∀ q ∈ R, q.2.IsPath := fun _ hq ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hq; exact hq₀_path j
  have hP_disj : Set.Pairwise (P : Set (Σ v : V, ArrowWalk Q x v)) fun p₁ p₂ ↦
      p₁.2.arrows.Disjoint p₂.2.arrows := by
    intro a ha b hb hne
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
    exact hp₀_disj fun heq ↦ hne (by subst heq; rfl)
  have hR_disj : Set.Pairwise (R : Set (Σ u : V, ArrowWalk Q u x)) fun q₁ q₂ ↦
      q₁.2.arrows.Disjoint q₂.2.arrows := by
    intro a ha b hb hne
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
    exact hq₀_disj fun heq ↦ hne (by subst heq; rfl)
  have hP_card : uncrossingBound t k ≤ P.card := by simp [P]
  have hR_card : uncrossingBound t k ≤ R.card := by simp [R]
  rcases onionStar_or_disjoint_subfamilies_of_card_ge hP_path hR_path hP_disj hR_disj
      hP_card hR_card with h_imm | ⟨P', hP'_sub, R', hR'_sub, hP'_card, hR'_card, hcross⟩
  · exact Or.inl h_imm
  · let eP : Fin k ≃ P' :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe P').trans hP'_card)).symm
    let eR : Fin k ≃ R' :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe R').trans hR'_card)).symm
    let rP : Fin k → Fin (uncrossingBound t k) := fun i ↦
      (Finset.mem_map.1 (hP'_sub (eP i).2)).choose
    let rR : Fin k → Fin (uncrossingBound t k) := fun j ↦
      (Finset.mem_map.1 (hR'_sub (eR j).2)).choose
    have hrP_eq : ∀ i, fP (rP i) = (eP i).1 := fun i ↦
      (Finset.mem_map.1 (hP'_sub (eP i).2)).choose_spec.2
    have hrR_eq : ∀ j, fR (rR j) = (eR j).1 := fun j ↦
      (Finset.mem_map.1 (hR'_sub (eR j).2)).choose_spec.2
    have hrP_inj : Function.Injective rP := fun i₁ i₂ heq ↦ eP.injective (Subtype.ext <| by
      rw [← hrP_eq i₁, ← hrP_eq i₂, heq])
    have hrR_inj : Function.Injective rR := fun j₁ j₂ heq ↦ eR.injective (Subtype.ext <| by
      rw [← hrR_eq j₁, ← hrR_eq j₂, heq])
    refine Or.inr ⟨fun i ↦ p₀ (rP i), fun j ↦ q₀ (rR j),
      fun i ↦ hp₀_path (rP i), fun j ↦ hq₀_path (rR j),
      fun i₁ i₂ hne ↦ hp₀_disj (hrP_inj.ne hne),
      fun j₁ j₂ hne ↦ hq₀_disj (hrR_inj.ne hne),
      fun i j ↦ ?_⟩
    exact hcross (fP (rP i)) (hrP_eq i ▸ (eP i).2) (fR (rR j)) (hrR_eq j ▸ (eR j).2)

/-- **Two-way onion harvesting (`maxArcDisjointPaths` form)**: if distinct vertices `x ≠ y` in a
finite multidigraph satisfy `uncrossingBound t k ≤ maxArcDisjointPaths Q x y` and
`uncrossingBound t k ≤ maxArcDisjointPaths Q y x`, then either `Q` admits a `t`-onion star
immersion or there exist `2 * k` pairwise arrow-disjoint paths, `k` from `x` to `y` and `k` from
`y` to `x`. -/
theorem onionStar_or_arcDisjoint_both_ways {V : Type u} [Finite V] {Q : V → V → Type v}
    [∀ u w, Finite (Q u w)] {x y : V} {t k : ℕ} (hxy : x ≠ y)
    (hP : uncrossingBound t k ≤ maxArcDisjointPaths Q x y)
    (hR : uncrossingBound t k ≤ maxArcDisjointPaths Q y x) :
    HasDirectedImmersion (onionStarHom t) Q ∨
    ∃ (p : Fin k → ArrowWalk Q x y) (q : Fin k → ArrowWalk Q y x),
      (∀ i, (p i).IsPath) ∧ (∀ j, (q j).IsPath) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → (p i₁).arrows.Disjoint (p i₂).arrows) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → (q j₁).arrows.Disjoint (q j₂).arrows) ∧
      (∀ i j, (p i).arrows.Disjoint (q j).arrows) :=
  onionStar_or_arcDisjoint_both_ways_of_hasArcDisjointPaths hxy
    ((le_maxArcDisjointPaths_iff hxy).1 hP) ((le_maxArcDisjointPaths_iff hxy.symm).1 hR)

/-- Existential strict-inequality form of two-way path uncrossing: there exists
`g : ℕ → ℕ → ℕ` such that whenever distinct vertices `x ≠ y` in a finite multidigraph have
`g t k < maxArcDisjointPaths Q x y` and `g t k < maxArcDisjointPaths Q y x`, either `Q` admits a
`t`-onion star immersion or there exist `k` paths `x → y` and `k` paths `y → x` that are all
`2 * k` pairwise arrow-disjoint. -/
theorem exists_onionStar_or_arcDisjoint_both_ways :
    ∃ g : ℕ → ℕ → ℕ,
      ∀ {V : Type u} [Finite V] {Q : V → V → Type v} [∀ u w, Finite (Q u w)]
        {x y : V} {t k : ℕ}, x ≠ y →
        g t k < maxArcDisjointPaths Q x y → g t k < maxArcDisjointPaths Q y x →
        HasDirectedImmersion (onionStarHom t) Q ∨
        ∃ (p : Fin k → ArrowWalk Q x y) (q : Fin k → ArrowWalk Q y x),
          (∀ i, (p i).IsPath) ∧ (∀ j, (q j).IsPath) ∧
          (∀ i₁ i₂, i₁ ≠ i₂ → (p i₁).arrows.Disjoint (p i₂).arrows) ∧
          (∀ j₁ j₂, j₁ ≠ j₂ → (q j₁).arrows.Disjoint (q j₂).arrows) ∧
          (∀ i j, (p i).arrows.Disjoint (q j).arrows) :=
  ⟨uncrossingBound, fun hxy hP hR ↦
    onionStar_or_arcDisjoint_both_ways hxy hP.le hR.le⟩

end TwoWayUncrossing

/-! ### 4. No-Cut Onion Star Theorem (`thm:no-cut`) -/

section NoCut

private abbrev auxHom {V : Type u} (Q : V → V → Type v) {n : ℕ} (v : Fin n ↪ V) (M : ℕ) :
    Option V → Option V → Type v
  | some a, some b => Q a b
  | none, some a => ULift.{v, 0} (Σ i : Fin n, { _m : Fin M // a = v i })
  | _, _ => PEmpty.{v + 1}

private instance instFiniteAuxHom {V : Type u} (Q : V → V → Type v) [∀ u w, Finite (Q u w)]
    {n : ℕ} (v : Fin n ↪ V) (M : ℕ) : ∀ u w : Option V, Finite (auxHom Q v M u w)
  | none, none | some _, none => Finite.of_fintype PEmpty
  | none, some _ => (Equiv.finite_iff Equiv.ulift).2 inferInstance
  | some a, some b => ‹∀ u w, Finite (Q u w)› a b

private def auxArc {V : Type u} (Q : V → V → Type v) {n : ℕ} (v : Fin n ↪ V) (M : ℕ)
    (i : Fin n) (m : Fin M) : auxHom Q v M none (some (v i)) :=
  ULift.up ⟨i, ⟨m, rfl⟩⟩

private def auxEntryEquiv {V : Type u} (Q : V → V → Type v) {n : ℕ} (v : Fin n ↪ V) (M : ℕ) :
    Fin n × Fin M ≃ Σ w : Option V, auxHom Q v M none w where
  toFun p := ⟨some (v p.1), auxArc Q v M p.1 p.2⟩
  invFun
    | ⟨none, e⟩ => PEmpty.elim e
    | ⟨some _, ULift.up ⟨i, ⟨m, _⟩⟩⟩ => (i, m)
  left_inv _ := rfl
  right_inv
    | ⟨none, e⟩ => PEmpty.elim e
    | ⟨some _, ULift.up ⟨i, ⟨m, h⟩⟩⟩ => by subst h; rfl

private lemma le_maxArcDisjointPaths_auxHom {V : Type u} [Finite V] {Q : V → V → Type v}
    [∀ u w, Finite (Q u w)] {n M : ℕ} {v : Fin n ↪ V} {y : V}
    (hconn : ∀ i, n * M ≤ maxArcDisjointPaths Q (v i) y) :
    n * M ≤ maxArcDisjointPaths (auxHom Q v M) none (some y) := by
  classical
  refine (le_maxArcDisjointPaths_iff_forall_cutSize (Q := auxHom Q v M) (by simp)).2
    fun A hnone hy ↦ ?_
  by_cases hex : ∃ i : Fin n, some (v i) ∈ A
  · obtain ⟨i, hi⟩ := hex
    let A₀ : Finset V := A.preimage some (Option.some_injective V).injOn
    have hi₀ : v i ∈ A₀ := Finset.mem_preimage.2 hi
    have hy₀ : y ∉ A₀ := fun h ↦ hy (Finset.mem_preimage.1 h)
    let f : {a : Σ x z, Q x z // a.1 ∈ A₀ ∧ a.2.1 ∉ A₀} →
        {a : Σ u w, auxHom Q v M u w // a.1 ∈ A ∧ a.2.1 ∉ A} := fun a ↦
      ⟨⟨some a.1.1, some a.1.2.1, a.1.2.2⟩,
        (Finset.mem_preimage (f := some)).1 a.2.1,
        fun h ↦ a.2.2 ((Finset.mem_preimage (f := some)).2 h)⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨x₁, z₁, e₁⟩, _⟩ ⟨⟨x₂, z₂, e₂⟩, _⟩ heq
      obtain ⟨hx, hrest⟩ := Sigma.mk.inj_iff.1 (Subtype.ext_iff.1 heq)
      obtain rfl := Option.some.inj hx
      obtain ⟨hz, he⟩ := Sigma.mk.inj_iff.1 (eq_of_heq hrest)
      obtain rfl := Option.some.inj hz
      obtain rfl := eq_of_heq he
      rfl
    have hcut_le : cutSize Q A₀ ≤ cutSize (auxHom Q v M) A := by
      rw [cutSize_def, cutSize_def]
      exact Nat.card_le_card_of_injective f hf_inj
    exact (hconn i).trans ((maxArcDisjointPaths_le_cutSize hi₀ hy₀).trans hcut_le)
  · push Not at hex
    let g : Fin n × Fin M → {a : Σ u w, auxHom Q v M u w // a.1 ∈ A ∧ a.2.1 ∉ A} :=
      fun p ↦ ⟨⟨none, some (v p.1), auxArc Q v M p.1 p.2⟩, hnone, hex p.1⟩
    have hg_inj : Function.Injective g := by
      intro p₁ p₂ heq
      have h1 : (⟨none, (auxEntryEquiv Q v M p₁).1, (auxEntryEquiv Q v M p₁).2⟩ :
          Σ u w, auxHom Q v M u w) =
          ⟨none, (auxEntryEquiv Q v M p₂).1, (auxEntryEquiv Q v M p₂).2⟩ :=
        Subtype.ext_iff.1 heq
      have h2 : (⟨(auxEntryEquiv Q v M p₁).1, (auxEntryEquiv Q v M p₁).2⟩ :
          Σ w : Option V, auxHom Q v M none w) =
          ⟨(auxEntryEquiv Q v M p₂).1, (auxEntryEquiv Q v M p₂).2⟩ :=
        eq_of_heq (Sigma.mk.inj_iff.1 h1).2
      exact (auxEntryEquiv Q v M).injective h2
    have hcard_prod : Nat.card (Fin n × Fin M) = n * M := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_fin, Fintype.card_fin]
    rw [← hcard_prod, cutSize_def]
    exact Nat.card_le_card_of_injective g hg_inj

private lemma exists_walk_of_auxWalk {V : Type u} {Q : V → V → Type v} {n : ℕ}
    {v : Fin n ↪ V} {M : ℕ} {a : V} :
    ∀ {z : Option V} (p : ArrowWalk (auxHom Q v M) (some a) z),
      none ∉ p.vertices → ∀ {b : V}, z = some b →
      ∃ q : ArrowWalk Q a b,
        q.vertices.map some = p.vertices ∧
        ∀ c ∈ q.arrows, (⟨some c.1, some c.2.1, c.2.2⟩ : Σ x y, auxHom Q v M x y) ∈ p.arrows := by
  intro z p
  induction p with
  | nil =>
    intro _ b hzb
    obtain rfl : a = b := Option.some.inj hzb
    exact ⟨ArrowWalk.nil a, rfl, fun c hc ↦ by simp at hc⟩
  | @cons u z p e ih =>
    change ArrowWalk (auxHom Q v M) (some a) u at p
    change auxHom Q v M u z at e
    intro hnone b hzb
    have hnone_p : none ∉ p.vertices := fun hm ↦ by
      apply hnone
      change none ∈ (p.cons e).vertices
      rw [ArrowWalk.vertices_cons, List.concat_eq_append]
      exact List.mem_append_left _ hm
    cases u with
    | none =>
      exact (hnone_p (@Quiver.Path.end_mem_vertices _ ⟨auxHom Q v M⟩ _ _ p)).elim
    | some u' =>
      obtain rfl : z = some b := hzb
      obtain ⟨q, hqv, hqa⟩ := ih hnone_p rfl
      refine ⟨q.cons e, ?_, fun c hc ↦ ?_⟩
      · change List.map some (q.cons e).vertices = (p.cons e).vertices
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.map_append, List.map_singleton,
          hqv, ArrowWalk.vertices_cons, List.concat_eq_append]
      · change c ∈ (q.cons e).arrows at hc
        change _ ∈ (p.cons e).arrows
        rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hc ⊢
        rcases hc with hc | rfl
        · exact Or.inl (hqa c hc)
        · exact Or.inr rfl

private lemma split_auxWalk {V : Type u} {Q : V → V → Type v} {n : ℕ} {v : Fin n ↪ V}
    {M : ℕ} {y : V} {p : ArrowWalk (auxHom Q v M) none (some y)} (hp : p.IsPath) :
    ∃ (i : Fin n) (m : Fin M) (q : ArrowWalk Q (v i) y),
      q.IsPath ∧
      (⟨none, some (v i), auxArc Q v M i m⟩ : Σ x z, auxHom Q v M x z) ∈ p.arrows ∧
      ∀ a ∈ q.arrows, (⟨some a.1, some a.2.1, a.2.2⟩ : Σ x z, auxHom Q v M x z) ∈ p.arrows := by
  obtain ⟨u, w, e, he_mem, hu, hw⟩ :=
    ArrowWalk.exists_mem_arrows_source_mem_target_notMem p (C := {(none : Option V)}) rfl (by simp)
  change u = none at hu
  subst hu
  obtain ⟨p₁, p₂, rfl⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he_mem
  have hp₁ : p₁ = ArrowWalk.nil none := by
    cases p₁ with
    | nil => rfl
    | cons q₁ e₁ =>
      exact absurd (@Quiver.Path.start_mem_vertices _ ⟨auxHom Q v M⟩ _ _ q₁)
        (hp.of_comp_left.target_notMem_vertices_of_cons)
  have hcomp_eq : p₁.comp (((ArrowWalk.nil none).cons e).comp p₂) =
      ((ArrowWalk.nil none).cons e).comp p₂ := by
    rw [hp₁]; exact @Quiver.Path.nil_comp _ ⟨auxHom Q v M⟩ _ _ _
  rw [hcomp_eq] at hp ⊢
  have hcomp_v : (((ArrowWalk.nil none).cons e).comp p₂).vertices = none :: p₂.vertices :=
    ArrowWalk.vertices_nil_cons_comp e p₂
  rw [ArrowWalk.isPath_def, hcomp_v, List.nodup_cons] at hp
  obtain ⟨hnone, hp₂⟩ := hp
  cases w with
  | none => exact (hw rfl).elim
  | some b =>
    rcases e with ⟨⟨i, m, rfl⟩⟩
    obtain ⟨q, hqv, hqa⟩ := exists_walk_of_auxWalk p₂ hnone rfl
    refine ⟨i, m, q, (ArrowWalk.isPath_def q).2 (List.Nodup.of_map some (hqv.symm ▸ hp₂)), ?_, ?_⟩
    · rw [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
        List.mem_append, List.mem_singleton]
      exact Or.inl rfl
    · intro a ha
      rw [ArrowWalk.arrows_comp, List.mem_append]
      exact Or.inr (hqa a ha)

private lemma extract_incoming_families {V : Type u} [Finite V] {Q : V → V → Type v}
    [∀ u w, Finite (Q u w)] {n M : ℕ} {v : Fin n ↪ V} {y : V} (hv : ∀ i, v i ≠ y)
    (hconn : ∀ i, n * M ≤ maxArcDisjointPaths Q (v i) y) :
    ∃ P : Fin n → Finset (Σ s : V, ArrowWalk Q s y),
      (∀ i, (P i).card = M) ∧
      (∀ i, ∀ p ∈ P i, p.1 = v i ∧ p.2.IsPath) ∧
      (∀ i₁ i₂, ∀ p₁ ∈ P i₁, ∀ p₂ ∈ P i₂, p₁ ≠ p₂ → p₁.2.arrows.Disjoint p₂.2.arrows) := by
  classical
  have hadp : HasArcDisjointPaths (auxHom Q v M) none (some y) (n * M) :=
    (le_maxArcDisjointPaths_iff (by simp : (none : Option V) ≠ some y)).1
      (le_maxArcDisjointPaths_auxHom hconn)
  obtain ⟨P', hP'_path, hP'_disj⟩ := (hasArcDisjointPaths_iff _ _ _ _).1 hadp
  let key (r : Fin (n * M)) : Fin n × Fin M :=
    ((split_auxWalk (hP'_path r)).choose, (split_auxWalk (hP'_path r)).choose_spec.choose)
  let walkOf (r : Fin (n * M)) : ArrowWalk Q (v (key r).1) y :=
    (split_auxWalk (hP'_path r)).choose_spec.choose_spec.choose
  have hwalkOf_path : ∀ r, (walkOf r).IsPath := fun r ↦
    (split_auxWalk (hP'_path r)).choose_spec.choose_spec.choose_spec.1
  have hwalkOf_entry : ∀ r,
      (⟨none, some (v (key r).1), auxArc Q v M (key r).1 (key r).2⟩ :
        Σ x z, auxHom Q v M x z) ∈ (P' r).arrows := fun r ↦
    (split_auxWalk (hP'_path r)).choose_spec.choose_spec.choose_spec.2.1
  have hwalkOf_arrows : ∀ r, ∀ a ∈ (walkOf r).arrows,
      (⟨some a.1, some a.2.1, a.2.2⟩ : Σ x z, auxHom Q v M x z) ∈ (P' r).arrows := fun r ↦
    (split_auxWalk (hP'_path r)).choose_spec.choose_spec.choose_spec.2.2
  have hkey_inj : Function.Injective key := fun r₁ r₂ heq ↦ by
    by_contra hne
    exact hP'_disj hne (hwalkOf_entry r₁) (heq ▸ hwalkOf_entry r₂)
  have hkey_bij : Function.Bijective key :=
    (Fintype.bijective_iff_injective_and_card key).2 ⟨hkey_inj, by simp [Fintype.card_prod]⟩
  let eKey : Fin (n * M) ≃ Fin n × Fin M := Equiv.ofBijective key hkey_bij
  let entryOf (r : Fin (n * M)) : Σ s : V, ArrowWalk Q s y := ⟨v (key r).1, walkOf r⟩
  have hentry_inj : Function.Injective entryOf := fun r₁ r₂ heq ↦ by
    by_contra hne
    have har_eq : (walkOf r₁).arrows = (walkOf r₂).arrows :=
      congrArg (fun p : Σ s : V, ArrowWalk Q s y ↦ p.2.arrows) heq
    obtain ⟨a, ha₁⟩ := List.exists_mem_of_ne_nil _ ((walkOf r₁).arrows_ne_nil (hv (key r₁).1))
    have ha₂ : a ∈ (walkOf r₂).arrows := har_eq ▸ ha₁
    exact hP'_disj hne (hwalkOf_arrows r₁ a ha₁) (hwalkOf_arrows r₂ a ha₂)
  let P (i : Fin n) : Finset (Σ s : V, ArrowWalk Q s y) :=
    Finset.univ.map ⟨fun m : Fin M ↦ entryOf (eKey.symm (i, m)),
      fun m₁ m₂ heq ↦ (Prod.mk.inj (eKey.symm.injective (hentry_inj heq))).2⟩
  refine ⟨P, fun i ↦ by simp [P], fun i p hp ↦ ?_, fun i₁ i₂ p₁ hp₁ p₂ hp₂ hne ↦ ?_⟩
  · obtain ⟨m, _, rfl⟩ := Finset.mem_map.1 hp
    have hki : (key (eKey.symm (i, m))).1 = i :=
      congrArg Prod.fst (eKey.apply_symm_apply (i, m))
    exact ⟨congrArg v hki, hwalkOf_path _⟩
  · obtain ⟨m₁, _, rfl⟩ := Finset.mem_map.1 hp₁
    obtain ⟨m₂, _, rfl⟩ := Finset.mem_map.1 hp₂
    have hrne : eKey.symm (i₁, m₁) ≠ eKey.symm (i₂, m₂) := fun heq ↦
      hne (congrArg entryOf heq)
    intro a ha₁ ha₂
    exact hP'_disj hrne (hwalkOf_arrows _ a ha₁) (hwalkOf_arrows _ a ha₂)

private lemma iterative_uncrossing {V : Type u} {Q : V → V → Type v}
    {n t : ℕ} {y : V} {v : Fin n → V} :
    ∀ (L : List (Fin n × Fin n))
      (P : Fin n → Finset (Σ s : V, ArrowWalk Q s y))
      (R : Fin n → Finset (Σ w : V, ArrowWalk Q y w)),
      (∀ i, (P i).card = (uncrossingBound t)^[L.length] 2) →
      (∀ j, (R j).card = (uncrossingBound t)^[L.length] 2) →
      (∀ i, ∀ p ∈ P i, p.1 = v i ∧ p.2.IsPath) →
      (∀ j, ∀ q ∈ R j, q.1 = v j ∧ q.2.IsPath) →
      (∀ i₁ i₂, ∀ p₁ ∈ P i₁, ∀ p₂ ∈ P i₂, p₁ ≠ p₂ → p₁.2.arrows.Disjoint p₂.2.arrows) →
      (∀ j₁ j₂, ∀ q₁ ∈ R j₁, ∀ q₂ ∈ R j₂, q₁ ≠ q₂ → q₁.2.arrows.Disjoint q₂.2.arrows) →
      HasDirectedImmersion (onionStarHom t) Q ∨
      ∃ (P' : Fin n → Finset (Σ s : V, ArrowWalk Q s y))
        (R' : Fin n → Finset (Σ w : V, ArrowWalk Q y w)),
        (∀ i, P' i ⊆ P i ∧ (P' i).card = 2) ∧
        (∀ j, R' j ⊆ R j ∧ (R' j).card = 2) ∧
        (∀ pair ∈ L, ∀ p ∈ P' pair.1, ∀ q ∈ R' pair.2, p.2.arrows.Disjoint q.2.arrows)
  | [], P, R, hP_card, hR_card, _, _, _, _ =>
    Or.inr ⟨P, R, fun i ↦ ⟨Subset.rfl, hP_card i⟩, fun j ↦ ⟨Subset.rfl, hR_card j⟩,
      fun _ h ↦ by simp at h⟩
  | (i₀, j₀) :: L', P, R, hP_card, hR_card, hP_prop, hR_prop, hP_disj, hR_disj => by
    let k := (uncrossingBound t)^[L'.length] 2
    have hstep_len : (uncrossingBound t)^[((i₀, j₀) :: L').length] 2 = uncrossingBound t k := by
      rw [List.length_cons, Function.iterate_succ_apply']
    have hR_j₀ : uncrossingBound t k ≤ (R j₀).card := (hstep_len ▸ hR_card j₀).ge
    have hP_i₀ : uncrossingBound t k ≤ (P i₀).card := (hstep_len ▸ hP_card i₀).ge
    rcases onionStar_or_disjoint_subfamilies_of_card_ge
        (fun q hq ↦ (hR_prop j₀ q hq).2) (fun p hp ↦ (hP_prop i₀ p hp).2)
        (fun q₁ hq₁ q₂ hq₂ hne ↦ hR_disj j₀ j₀ q₁ hq₁ q₂ hq₂ hne)
        (fun p₁ hp₁ p₂ hp₂ hne ↦ hP_disj i₀ i₀ p₁ hp₁ p₂ hp₂ hne)
        hR_j₀ hP_i₀ with h_imm | ⟨R'', hR''_sub, P'', hP''_sub, hR''_card, hP''_card, hdisj₀⟩
    · exact Or.inl h_imm
    · have hP₁_ex : ∀ i : Fin n, ∃ S ⊆ P i, S.card = k ∧ (i = i₀ → S ⊆ P'') := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; exact ⟨P'', hP''_sub, hP''_card, fun _ ↦ Subset.rfl⟩
        · obtain ⟨S, hS_sub, hS_card⟩ :=
            Finset.exists_subset_card_eq ((le_uncrossingBound_right t k).trans
              (hstep_len ▸ hP_card i).ge)
          exact ⟨S, hS_sub, hS_card, fun h ↦ (hi h).elim⟩
      have hR₁_ex : ∀ j : Fin n, ∃ S ⊆ R j, S.card = k ∧ (j = j₀ → S ⊆ R'') := fun j ↦ by
        by_cases hj : j = j₀
        · subst hj; exact ⟨R'', hR''_sub, hR''_card, fun _ ↦ Subset.rfl⟩
        · obtain ⟨S, hS_sub, hS_card⟩ :=
            Finset.exists_subset_card_eq ((le_uncrossingBound_right t k).trans
              (hstep_len ▸ hR_card j).ge)
          exact ⟨S, hS_sub, hS_card, fun h ↦ (hj h).elim⟩
      let P₁ : Fin n → Finset (Σ s : V, ArrowWalk Q s y) := fun i ↦ (hP₁_ex i).choose
      let R₁ : Fin n → Finset (Σ w : V, ArrowWalk Q y w) := fun j ↦ (hR₁_ex j).choose
      have hP₁_sub : ∀ i, P₁ i ⊆ P i := fun i ↦ (hP₁_ex i).choose_spec.1
      have hR₁_sub : ∀ j, R₁ j ⊆ R j := fun j ↦ (hR₁_ex j).choose_spec.1
      rcases iterative_uncrossing L' P₁ R₁ (fun i ↦ (hP₁_ex i).choose_spec.2.1)
          (fun j ↦ (hR₁_ex j).choose_spec.2.1)
          (fun i p hp ↦ hP_prop i p (hP₁_sub i hp))
          (fun j q hq ↦ hR_prop j q (hR₁_sub j hq))
          (fun i₁ i₂ p₁ hp₁ p₂ hp₂ hne ↦ hP_disj i₁ i₂ p₁ (hP₁_sub i₁ hp₁) p₂ (hP₁_sub i₂ hp₂) hne)
          (fun j₁ j₂ q₁ hq₁ q₂ hq₂ hne ↦ hR_disj j₁ j₂ q₁ (hR₁_sub j₁ hq₁) q₂ (hR₁_sub j₂ hq₂) hne)
        with h_imm | ⟨P', R', hP', hR', hL'⟩
      · exact Or.inl h_imm
      · refine Or.inr ⟨P', R', fun i ↦ ⟨(hP' i).1.trans (hP₁_sub i), (hP' i).2⟩,
          fun j ↦ ⟨(hR' j).1.trans (hR₁_sub j), (hR' j).2⟩, fun pair hpair p hp q hq ↦ ?_⟩
        rw [List.mem_cons] at hpair
        rcases hpair with rfl | hpair
        · exact (hdisj₀ q ((hR₁_ex j₀).choose_spec.2.2 rfl ((hR' j₀).1 hq)) p
            ((hP₁_ex i₀).choose_spec.2.2 rfl ((hP' i₀).1 hp))).symm
        · exact hL' pair hpair p hp q hq

private def castWalkSrc {V : Type u} {Q : V → V → Type v} {s₁ s₂ t : V} (h : s₁ = s₂)
    (p : ArrowWalk Q s₁ t) : ArrowWalk Q s₂ t :=
  h ▸ p

@[simp]
private lemma arrows_castWalkSrc {V : Type u} {Q : V → V → Type v} {s₁ s₂ t : V} (h : s₁ = s₂)
    (p : ArrowWalk Q s₁ t) : (castWalkSrc h p).arrows = p.arrows := by
  subst h; rfl

@[simp]
private lemma isPath_castWalkSrc {V : Type u} {Q : V → V → Type v} {s₁ s₂ t : V} (h : s₁ = s₂)
    (p : ArrowWalk Q s₁ t) : (castWalkSrc h p).IsPath ↔ p.IsPath := by
  subst h; rfl

private def castWalkDst {V : Type u} {Q : V → V → Type v} {s t₁ t₂ : V} (h : t₁ = t₂)
    (p : ArrowWalk Q s t₁) : ArrowWalk Q s t₂ :=
  h ▸ p

@[simp]
private lemma arrows_castWalkDst {V : Type u} {Q : V → V → Type v} {s t₁ t₂ : V} (h : t₁ = t₂)
    (p : ArrowWalk Q s t₁) : (castWalkDst h p).arrows = p.arrows := by
  subst h; rfl

@[simp]
private lemma isPath_castWalkDst {V : Type u} {Q : V → V → Type v} {s t₁ t₂ : V} (h : t₁ = t₂)
    (p : ArrowWalk Q s t₁) : (castWalkDst h p).IsPath ↔ p.IsPath := by
  subst h; rfl

private lemma disjoint_append3 {α : Type*} {a₁ a₂ a₃ b₁ b₂ b₃ : List α}
    (h11 : a₁.Disjoint b₁) (h12 : a₁.Disjoint b₂) (h13 : a₁.Disjoint b₃)
    (h21 : a₂.Disjoint b₁) (h22 : a₂.Disjoint b₂) (h23 : a₂.Disjoint b₃)
    (h31 : a₃.Disjoint b₁) (h32 : a₃.Disjoint b₂) (h33 : a₃.Disjoint b₃) :
    (a₁ ++ a₂ ++ a₃).Disjoint (b₁ ++ b₂ ++ b₃) := by
  intro x hx hy
  simp only [List.mem_append] at hx hy
  rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
  · exact h11 hx hy
  · exact h12 hx hy
  · exact h13 hx hy
  · exact h21 hx hy
  · exact h22 hx hy
  · exact h23 hx hy
  · exact h31 hx hy
  · exact h32 hx hy
  · exact h33 hx hy

private lemma assemble_onionStar_of_uncrossed {V : Type u} {Q : V → V → Type v}
    {t : ℕ} {y : V} {v : Fin (2 * t) → V}
    (hv_inj : Function.Injective v) (hv_ne : ∀ i, v i ≠ y)
    {P' : Fin (2 * t) → Finset (Σ s : V, ArrowWalk Q s y)}
    {R' : Fin (2 * t) → Finset (Σ w : V, ArrowWalk Q y w)}
    (hP'_card : ∀ i, (P' i).card = 2) (hR'_card : ∀ j, (R' j).card = 2)
    (hP'_prop : ∀ i, ∀ p ∈ P' i, p.1 = v i ∧ p.2.IsPath)
    (hR'_prop : ∀ j, ∀ q ∈ R' j, q.1 = v j ∧ q.2.IsPath)
    (hP'_disj : ∀ i₁ i₂, ∀ p₁ ∈ P' i₁, ∀ p₂ ∈ P' i₂, p₁ ≠ p₂ → p₁.2.arrows.Disjoint p₂.2.arrows)
    (hR'_disj : ∀ j₁ j₂, ∀ q₁ ∈ R' j₁, ∀ q₂ ∈ R' j₂, q₁ ≠ q₂ → q₁.2.arrows.Disjoint q₂.2.arrows)
    (huncross : ∀ i j, ∀ p ∈ P' i, ∀ q ∈ R' j, p.2.arrows.Disjoint q.2.arrows) :
    HasDirectedImmersion (onionStarHom t) Q := by
  classical
  let pPair (i : Fin (2 * t)) := Finset.card_eq_two.1 (hP'_card i)
  let qPair (j : Fin (2 * t)) := Finset.card_eq_two.1 (hR'_card j)
  let a₁ (i : Fin (2 * t)) : Σ s : V, ArrowWalk Q s y := (pPair i).choose
  let a₂ (i : Fin (2 * t)) : Σ s : V, ArrowWalk Q s y := (pPair i).choose_spec.choose
  let b₁ (j : Fin (2 * t)) : Σ w : V, ArrowWalk Q y w := (qPair j).choose
  let b₂ (j : Fin (2 * t)) : Σ w : V, ArrowWalk Q y w := (qPair j).choose_spec.choose
  have ha_ne : ∀ i, a₁ i ≠ a₂ i := fun i ↦ (pPair i).choose_spec.choose_spec.1
  have hb_ne : ∀ j, b₁ j ≠ b₂ j := fun j ↦ (qPair j).choose_spec.choose_spec.1
  have ha₁ : ∀ i, a₁ i ∈ P' i := fun i ↦
    (pPair i).choose_spec.choose_spec.2 ▸ Finset.mem_insert_self _ _
  have ha₂ : ∀ i, a₂ i ∈ P' i := fun i ↦
    (pPair i).choose_spec.choose_spec.2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hb₁ : ∀ j, b₁ j ∈ R' j := fun j ↦
    (qPair j).choose_spec.choose_spec.2 ▸ Finset.mem_insert_self _ _
  have hb₂ : ∀ j, b₂ j ∈ R' j := fun j ↦
    (qPair j).choose_spec.choose_spec.2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let p₁ (i : Fin (2 * t)) : ArrowWalk Q (v i) y :=
    castWalkSrc (hP'_prop i (a₁ i) (ha₁ i)).1 (a₁ i).2
  let p₂ (i : Fin (2 * t)) : ArrowWalk Q (v i) y :=
    castWalkSrc (hP'_prop i (a₂ i) (ha₂ i)).1 (a₂ i).2
  let q₁ (j : Fin (2 * t)) : ArrowWalk Q y (v j) :=
    castWalkDst (hR'_prop j (b₁ j) (hb₁ j)).1 (b₁ j).2
  let q₂ (j : Fin (2 * t)) : ArrowWalk Q y (v j) :=
    castWalkDst (hR'_prop j (b₂ j) (hb₂ j)).1 (b₂ j).2
  have hp₁_ar : ∀ i, (p₁ i).arrows = (a₁ i).2.arrows := fun i ↦ arrows_castWalkSrc _ _
  have hp₂_ar : ∀ i, (p₂ i).arrows = (a₂ i).2.arrows := fun i ↦ arrows_castWalkSrc _ _
  have hq₁_ar : ∀ j, (q₁ j).arrows = (b₁ j).2.arrows := fun j ↦ arrows_castWalkDst _ _
  have hq₂_ar : ∀ j, (q₂ j).arrows = (b₂ j).2.arrows := fun j ↦ arrows_castWalkDst _ _
  have hp_diff : ∀ {i₁ i₂ a₁' a₂'},
      i₁ ≠ i₂ → a₁' ∈ P' i₁ → a₂' ∈ P' i₂ → a₁'.2.arrows.Disjoint a₂'.2.arrows := by
    intro i₁ i₂ a₁' a₂' hne h₁ h₂
    have hane : a₁' ≠ a₂' := fun heq ↦ hv_inj.ne hne
      ((hP'_prop i₁ a₁' h₁).1.symm.trans (congrArg Sigma.fst heq |>.trans (hP'_prop i₂ a₂' h₂).1))
    exact hP'_disj i₁ i₂ a₁' h₁ a₂' h₂ hane
  have hq_diff : ∀ {j₁ j₂ b₁' b₂'},
      j₁ ≠ j₂ → b₁' ∈ R' j₁ → b₂' ∈ R' j₂ → b₁'.2.arrows.Disjoint b₂'.2.arrows := by
    intro j₁ j₂ b₁' b₂' hne h₁ h₂
    have hbne : b₁' ≠ b₂' := fun heq ↦ hv_inj.ne hne
      ((hR'_prop j₁ b₁' h₁).1.symm.trans (congrArg Sigma.fst heq |>.trans (hR'_prop j₂ b₂' h₂).1))
    exact hR'_disj j₁ j₂ b₁' h₁ b₂' h₂ hbne
  let idxOut : Fin t → Fin (2 * t) := fun i ↦ ⟨i.val, by omega⟩
  let idxIn : Fin t → Fin (2 * t) := fun j ↦ ⟨t + j.val, by omega⟩
  have hidxOut_inj : Function.Injective idxOut := fun i₁ i₂ h ↦
    Fin.ext (by simpa [idxOut] using congrArg Fin.val h)
  have hidxIn_inj : Function.Injective idxIn := fun j₁ j₂ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [idxIn] at this; omega)
  have hidx_disj : ∀ i j, idxOut i ≠ idxIn j := fun i j h ↦ by
    have := congrArg Fin.val h; dsimp [idxOut, idxIn] at this; omega
  refine hasDirectedImmersion_onionStar_of_onions y
    (fun i ↦ v (idxOut i)) (fun j ↦ v (idxIn j))
    (hv_inj.comp hidxOut_inj) (hv_inj.comp hidxIn_inj)
    (fun i j ↦ hv_inj.ne (hidx_disj i j))
    (fun i ↦ q₁ (idxOut i)) (fun i ↦ q₂ (idxOut i)) (fun i ↦ p₁ (idxOut i))
    (fun j ↦ p₁ (idxIn j)) (fun j ↦ p₂ (idxIn j)) (fun j ↦ q₁ (idxIn j))
    (fun i ↦ ?_) (fun j ↦ ?_) (fun i₁ i₂ hne ↦ ?_) (fun j₁ j₂ hne ↦ ?_) (fun i j ↦ ?_)
  · rw [isOnionTrails_iff, hq₁_ar, hq₂_ar, hp₁_ar]
    exact ⟨(hv_ne (idxOut i)).symm, ((isPath_castWalkDst _ _).2 (hR'_prop _ _ (hb₁ _)).2).isTrail,
      ((isPath_castWalkDst _ _).2 (hR'_prop _ _ (hb₂ _)).2).isTrail,
      ((isPath_castWalkSrc _ _).2 (hP'_prop _ _ (ha₁ _)).2).isTrail,
      hR'_disj _ _ _ (hb₁ _) _ (hb₂ _) (hb_ne _),
      (huncross _ _ _ (ha₁ _) _ (hb₁ _)).symm, (huncross _ _ _ (ha₁ _) _ (hb₂ _)).symm⟩
  · rw [isOnionTrails_iff, hp₁_ar, hp₂_ar, hq₁_ar]
    exact ⟨hv_ne (idxIn j), ((isPath_castWalkSrc _ _).2 (hP'_prop _ _ (ha₁ _)).2).isTrail,
      ((isPath_castWalkSrc _ _).2 (hP'_prop _ _ (ha₂ _)).2).isTrail,
      ((isPath_castWalkDst _ _).2 (hR'_prop _ _ (hb₁ _)).2).isTrail,
      hP'_disj _ _ _ (ha₁ _) _ (ha₂ _) (ha_ne _),
      huncross _ _ _ (ha₁ _) _ (hb₁ _), huncross _ _ _ (ha₂ _) _ (hb₁ _)⟩
  · have hne' : idxOut i₁ ≠ idxOut i₂ := hidxOut_inj.ne hne
    rw [hq₁_ar, hq₂_ar, hp₁_ar, hq₁_ar, hq₂_ar, hp₁_ar]
    exact disjoint_append3
      (hq_diff hne' (hb₁ _) (hb₁ _)) (hq_diff hne' (hb₁ _) (hb₂ _))
      (huncross _ _ _ (ha₁ _) _ (hb₁ _)).symm
      (hq_diff hne' (hb₂ _) (hb₁ _)) (hq_diff hne' (hb₂ _) (hb₂ _))
      (huncross _ _ _ (ha₁ _) _ (hb₂ _)).symm
      (huncross _ _ _ (ha₁ _) _ (hb₁ _)) (huncross _ _ _ (ha₁ _) _ (hb₂ _))
      (hp_diff hne' (ha₁ _) (ha₁ _))
  · have hne' : idxIn j₁ ≠ idxIn j₂ := hidxIn_inj.ne hne
    rw [hp₁_ar, hp₂_ar, hq₁_ar, hp₁_ar, hp₂_ar, hq₁_ar]
    exact disjoint_append3
      (hp_diff hne' (ha₁ _) (ha₁ _)) (hp_diff hne' (ha₁ _) (ha₂ _))
      (huncross _ _ _ (ha₁ _) _ (hb₁ _))
      (hp_diff hne' (ha₂ _) (ha₁ _)) (hp_diff hne' (ha₂ _) (ha₂ _))
      (huncross _ _ _ (ha₂ _) _ (hb₁ _))
      (huncross _ _ _ (ha₁ _) _ (hb₁ _)).symm (huncross _ _ _ (ha₂ _) _ (hb₁ _)).symm
      (hq_diff hne' (hb₁ _) (hb₁ _))
  · have hne' : idxOut i ≠ idxIn j := hidx_disj i j
    rw [hq₁_ar, hq₂_ar, hp₁_ar, hp₁_ar, hp₂_ar, hq₁_ar]
    exact disjoint_append3
      (huncross _ _ _ (ha₁ _) _ (hb₁ _)).symm (huncross _ _ _ (ha₂ _) _ (hb₁ _)).symm
      (hq_diff hne' (hb₁ _) (hb₁ _))
      (huncross _ _ _ (ha₁ _) _ (hb₂ _)).symm (huncross _ _ _ (ha₂ _) _ (hb₂ _)).symm
      (hq_diff hne' (hb₂ _) (hb₁ _))
      (hp_diff hne' (ha₁ _) (ha₁ _)) (hp_diff hne' (ha₁ _) (ha₂ _))
      (huncross _ _ _ (ha₁ _) _ (hb₁ _))

/-- **No-cut onion star theorem (`noCutBound` form)**: if a finite multidigraph contains a vertex
set `X` of cardinality `2 * t + 1` such that every two distinct vertices `x, y ∈ X` satisfy
`noCutBound t ≤ maxArcDisjointPaths Q x y`, then `Q` admits a `t`-onion star immersion. -/
theorem hasDirectedImmersion_onionStar_of_le_maxArcDisjointPaths
    {V : Type u} [Finite V] {Q : V → V → Type v} [∀ u w, Finite (Q u w)]
    {t : ℕ} {X : Finset V} (hX : X.card = 2 * t + 1)
    (hconn : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → noCutBound t ≤ maxArcDisjointPaths Q x y) :
    HasDirectedImmersion (onionStarHom t) Q := by
  classical
  by_cases ht : t = 0
  · subst ht
    obtain ⟨x₀, _⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
    have : Nonempty V := ⟨x₀⟩
    exact hasDirectedImmersion_onionStar_zero Q
  obtain ⟨y, hyX⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
  have hcard_erase : Fintype.card ↥(X.erase y) = 2 * t := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hyX, hX]; omega
  let eX : Fin (2 * t) ≃ ↥(X.erase y) := (Fintype.equivFinOfCardEq hcard_erase).symm
  let v : Fin (2 * t) ↪ V := ⟨fun i ↦ (eX i).1, Subtype.val_injective.comp eX.injective⟩
  have hv_mem : ∀ i, v i ∈ X := fun i ↦ Finset.mem_of_mem_erase (eX i).2
  have hv_ne : ∀ i, v i ≠ y := fun i ↦ (Finset.mem_erase.1 (eX i).2).1
  set M := (uncrossingBound t)^[4 * t ^ 2] 2
  have hnoCut_eq : noCutBound t = 2 * t * M := noCutBound_def t
  obtain ⟨P, hP_card, hP_prop, hP_disj⟩ := extract_incoming_families (Q := Q) (v := v) (y := y)
    hv_ne fun i ↦ hnoCut_eq ▸ hconn (v i) (hv_mem i) y hyX (hv_ne i)
  obtain ⟨Rrev, hRrev_card, hRrev_prop, hRrev_disj⟩ :=
    extract_incoming_families (Q := ReverseHom Q) (v := v) (y := y) hv_ne fun j ↦ by
      rw [maxArcDisjointPaths_reverse]
      exact hnoCut_eq ▸ hconn y hyX (v j) (hv_mem j) (hv_ne j).symm
  let R : Fin (2 * t) → Finset (Σ w : V, ArrowWalk Q y w) :=
    fun j ↦ (Rrev j).map (reverseOutPath Q y).symm.toEmbedding
  have hR_card : ∀ j, (R j).card = M := fun j ↦ by simp [R, hRrev_card j]
  have hR_prop : ∀ j, ∀ q ∈ R j, q.1 = v j ∧ q.2.IsPath := fun j q hq ↦ by
    obtain ⟨qr, hqr, rfl⟩ := Finset.mem_map.1 hq
    rw [Equiv.coe_toEmbedding, reverseOutPath_symm_apply]
    obtain ⟨h1, h2⟩ := hRrev_prop j qr hqr
    exact ⟨h1, (ArrowWalk.isPath_reverse _).2 h2⟩
  have hR_disj : ∀ j₁ j₂, ∀ q₁ ∈ R j₁, ∀ q₂ ∈ R j₂, q₁ ≠ q₂ → q₁.2.arrows.Disjoint q₂.2.arrows :=
    fun j₁ j₂ q₁ hq₁ q₂ hq₂ hne ↦ by
      obtain ⟨qr₁, hqr₁, rfl⟩ := Finset.mem_map.1 hq₁
      obtain ⟨qr₂, hqr₂, rfl⟩ := Finset.mem_map.1 hq₂
      have hqne : qr₁ ≠ qr₂ := fun h ↦ hne (congrArg (reverseOutPath Q y).symm h)
      rw [Equiv.coe_toEmbedding, reverseOutPath_symm_apply, reverseOutPath_symm_apply,
        ArrowWalk.disjoint_arrows_reverse_iff]
      exact hRrev_disj j₁ j₂ qr₁ hqr₁ qr₂ hqr₂ hqne
  let L : List (Fin (2 * t) × Fin (2 * t)) :=
    (Finset.univ : Finset (Fin (2 * t) × Fin (2 * t))).toList
  have hL_len : L.length = 4 * t ^ 2 := by
    simp only [L, Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  rcases iterative_uncrossing L P R (fun i ↦ by rw [hL_len]; exact hP_card i)
      (fun j ↦ by rw [hL_len]; exact hR_card j) hP_prop hR_prop hP_disj hR_disj
    with h_imm | ⟨P', R', hP', hR', huncross⟩
  · exact h_imm
  · exact assemble_onionStar_of_uncrossed v.injective hv_ne
      (fun i ↦ (hP' i).2) (fun j ↦ (hR' j).2)
      (fun i p hp ↦ hP_prop i p ((hP' i).1 hp))
      (fun j q hq ↦ hR_prop j q ((hR' j).1 hq))
      (fun i₁ i₂ p₁ hp₁ p₂ hp₂ hne ↦ hP_disj i₁ i₂ p₁ ((hP' i₁).1 hp₁) p₂ ((hP' i₂).1 hp₂) hne)
      (fun j₁ j₂ q₁ hq₁ q₂ hq₂ hne ↦ hR_disj j₁ j₂ q₁ ((hR' j₁).1 hq₁) q₂ ((hR' j₂).1 hq₂) hne)
      fun i j p hp q hq ↦ huncross (i, j) (Finset.mem_toList.2 (Finset.mem_univ (i, j))) p hp q hq

/-- Existential strict-inequality form of the no-cut onion star theorem: there exists
`f : ℕ → ℕ` such that whenever a finite multidigraph contains a vertex set `X` of cardinality
`2 * t + 1` satisfying `f t < maxArcDisjointPaths Q x y` for all distinct `x, y ∈ X`, it admits
a `t`-onion star immersion. -/
theorem exists_noCut_onionStar_bound :
    ∃ f : ℕ → ℕ,
      ∀ {V : Type u} [Finite V] {Q : V → V → Type v} [∀ u w, Finite (Q u w)]
        {t : ℕ} {X : Finset V},
        X.card = 2 * t + 1 →
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y → f t < maxArcDisjointPaths Q x y) →
        HasDirectedImmersion (onionStarHom t) Q :=
  ⟨noCutBound, fun hX hconn ↦
    hasDirectedImmersion_onionStar_of_le_maxArcDisjointPaths hX
      fun x hx y hy hxy ↦ (hconn x hx y hy hxy).le⟩

end NoCut

/-! ### 5. Nontrivial Non-Vacuity Witnesses -/

section Witnesses

private lemma le_maxArcDisjointPaths_pliftProd {n M : ℕ} {x y : Fin n} (hxy : x ≠ y) :
    M ≤ maxArcDisjointPaths (fun u w : Fin n ↦ PLift (u ≠ w) × Fin M) x y := by
  refine (le_maxArcDisjointPaths_iff hxy).2 ((hasArcDisjointPaths_iff _ _ _ _).2
    ⟨fun i ↦ (ArrowWalk.nil x).cons ⟨PLift.up hxy, i⟩,
      fun i ↦ ?_, fun i₁ i₂ hne a ha₁ ha₂ ↦ ?_⟩)
  · rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons]
    simp [hxy]
  · simp only [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
      List.mem_singleton] at ha₁ ha₂
    obtain ⟨_, hrest⟩ := Sigma.mk.inj_iff.1 (ha₁.symm.trans ha₂)
    obtain ⟨_, he⟩ := Sigma.mk.inj_iff.1 (eq_of_heq hrest)
    exact hne (congrArg Prod.snd (eq_of_heq he))

/-- Non-vacuity witness for `hasDirectedImmersion_onionStar_of_le_maxArcDisjointPaths` at
`t = 1`: the complete loopless multidigraph on `Fin 3` with `noCutBound 1` parallel arcs per
ordered pair satisfies the no-cut hypotheses and immerses `onionStarHom 1`. -/
theorem exists_noCut_witness :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (Q : V → V → Type)
      (_ : ∀ u w, Finite (Q u w)) (X : Finset V),
      IsLoopless Q ∧ X.card = 2 * 1 + 1 ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → noCutBound 1 ≤ maxArcDisjointPaths Q x y) ∧
      HasDirectedImmersion (onionStarHom 1) Q := by
  let Q : Fin 3 → Fin 3 → Type := fun u w ↦ PLift (u ≠ w) × Fin (noCutBound 1)
  have hloopless : IsLoopless Q := (isLoopless_iff Q).2 fun v ↦ ⟨fun ⟨⟨h⟩, _⟩ ↦ h rfl⟩
  have hX : (Finset.univ : Finset (Fin 3)).card = 2 * 1 + 1 := by simp
  have hconn : ∀ x ∈ (Finset.univ : Finset (Fin 3)),
      ∀ y ∈ (Finset.univ : Finset (Fin 3)), x ≠ y →
        noCutBound 1 ≤ maxArcDisjointPaths Q x y := fun _ _ _ _ hxy ↦
    le_maxArcDisjointPaths_pliftProd hxy
  exact ⟨Fin 3, inferInstance, inferInstance, Q, fun _ _ ↦ inferInstance, Finset.univ,
    hloopless, hX, hconn, hasDirectedImmersion_onionStar_of_le_maxArcDisjointPaths hX hconn⟩

/-- Non-vacuity witness for the second disjunct of `onionStar_or_arcDisjoint_both_ways` at
`t = 1, k = 2`: the symmetric loopless multidigraph on `Fin 2` with `uncrossingBound 1 2` parallel
arcs in both directions admits no `1`-onion star immersion (having only `2 < 3` vertices) and
therefore yields `2` pairwise arrow-disjoint paths in each direction. -/
theorem exists_twoWayUncrossing_disjoint_witness :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (Q : V → V → Type)
      (_ : ∀ u w, Finite (Q u w)) (x y : V),
      x ≠ y ∧ IsLoopless Q ∧
      uncrossingBound 1 2 ≤ maxArcDisjointPaths Q x y ∧
      uncrossingBound 1 2 ≤ maxArcDisjointPaths Q y x ∧
      ¬ HasDirectedImmersion (onionStarHom 1) Q ∧
      ∃ (p : Fin 2 → ArrowWalk Q x y) (q : Fin 2 → ArrowWalk Q y x),
        (∀ i, (p i).IsPath) ∧ (∀ j, (q j).IsPath) ∧
        (∀ i₁ i₂, i₁ ≠ i₂ → (p i₁).arrows.Disjoint (p i₂).arrows) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → (q j₁).arrows.Disjoint (q j₂).arrows) ∧
        (∀ i j, (p i).arrows.Disjoint (q j).arrows) := by
  let Q : Fin 2 → Fin 2 → Type := fun u w ↦ PLift (u ≠ w) × Fin (uncrossingBound 1 2)
  have hxy : (0 : Fin 2) ≠ 1 := by decide
  have hloopless : IsLoopless Q := (isLoopless_iff Q).2 fun v ↦ ⟨fun ⟨⟨h⟩, _⟩ ↦ h rfl⟩
  have hP : uncrossingBound 1 2 ≤ maxArcDisjointPaths Q 0 1 := le_maxArcDisjointPaths_pliftProd hxy
  have hR : uncrossingBound 1 2 ≤ maxArcDisjointPaths Q 1 0 :=
    le_maxArcDisjointPaths_pliftProd hxy.symm
  have hnot : ¬ HasDirectedImmersion (onionStarHom 1) Q := fun himm ↦ by
    have hle := himm.card_le
    rw [card_onionStarVertex, Fintype.card_fin] at hle
    omega
  exact ⟨Fin 2, inferInstance, inferInstance, Q, fun _ _ ↦ inferInstance, 0, 1,
    hxy, hloopless, hP, hR, hnot, (onionStar_or_arcDisjoint_both_ways hxy hP hR).resolve_left hnot⟩

end Witnesses

end Papers.arxiv_2211_15477
