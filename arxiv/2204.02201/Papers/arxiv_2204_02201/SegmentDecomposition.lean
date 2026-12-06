module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geyang Wang, Qi Wang, "On the size
   distribution of Levenshtein balls with radius one", arXiv:2204.02201 (2024-02-23 revision),
   https://arxiv.org/abs/2204.02201. Original paper copyright (c) 2022–2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2204_02201.WordsAndSegments

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternating-Segment Sum Identities and Cut Decomposition

This module establishes the combinatorial sum identities and prefix/suffix cut decompositions for
maximal alternating segments of $m$-ary words $\boldsymbol{x} \in \mathbb{Z}_m^n$ from Section 2
and Section 3 of Geyang Wang and Qi Wang, *"On the size distribution of the fixed-length
Levenshtein balls with radius one"* (`arXiv:2204.02201`, 2024-02-23 revision):

1. **Unique enclosing maximal alternating segment (`enclosingAltSeg`, `enclosingAltSeg_spec`)**:
   every alternating subsegment $[p, q]$ of length $q - p + 1 \ge 2$ is contained in a unique
   maximal alternating segment of $\boldsymbol{x}$.
2. **Alternating-segment length sums (`sum_altSegLen_sub_one`, `sumAltSegLen_add_one`,
   `sumAltSegLen_binary`, `sumAltSegLen_eq_add_card_tripleDistinct`)**:
   $\sum_{i=1}^{a(\boldsymbol{x})} (s_i - 1) = \rho(\boldsymbol{x}) - 1$,
   $\sum_{i=1}^{a(\boldsymbol{x})} s_i = n$ for binary words $\boldsymbol{x} \in \mathbb{Z}_2^n$,
   and $\sum_{i=1}^{a(\boldsymbol{x})} s_i = n + \#\mathrm{tripleDistinctFinset}(\boldsymbol{x})$
   for general $m$-ary words.
3. **Length-$\ge 3$ alternating subsegments (`altSubsegments3`, `sum_choose_altSegLen_sub_one`,
   `half_sumAltSegLenSq_sub_three_halves`)**:
   $\sum_{i=1}^{a(\boldsymbol{x})} \binom{s_i - 1}{2} = \#\mathrm{altSubsegments3}(\boldsymbol{x})$,
   giving the quadratic combination
   $-\frac{1}{2}\sum s_i^2 + \frac{3}{2}\sum s_i - a(\boldsymbol{x})
    = -\#\mathrm{altSubsegments3}(\boldsymbol{x})$ appearing in Lemma 2.5 (Sala–Dolecek formula),
   Lemma 3.1, and Lemma 3.4.
4. **Cut decomposition and single-symbol extension (`card_altSubsegments3_of_eq`,
   `card_altSubsegments3_of_ne`, `card_altSubsegments3_snocWord`,
   `card_altSubsegments3_snocWord_add_lastAltLen`, `lastAltLen_snocWord_of_eq`,
   `lastAltLen_snocWord_binary`)**:
   splitting `#(altSubsegments3 y)` across a prefix/suffix cut at index $i$ ($1 \le i < n'$) and
   under single-symbol right extension `snocWord x a`.

## Main declarations

* `Papers.arxiv_2204_02201.enclosingAltSeg`, `Papers.arxiv_2204_02201.enclosingAltSeg_spec`.
* `Papers.arxiv_2204_02201.sum_altSegLen_sub_one`,
  `Papers.arxiv_2204_02201.sumAltSegLen_add_one`,
  `Papers.arxiv_2204_02201.sumAltSegLen_binary`,
  `Papers.arxiv_2204_02201.sumAltSegLen_eq_add_card_tripleDistinct`.
* `Papers.arxiv_2204_02201.altSubsegments3`,
  `Papers.arxiv_2204_02201.sum_choose_altSegLen_sub_one`,
  `Papers.arxiv_2204_02201.half_sumAltSegLenSq_sub_three_halves`.
* `Papers.arxiv_2204_02201.card_altSubsegments3_of_eq`,
  `Papers.arxiv_2204_02201.card_altSubsegments3_of_ne`,
  `Papers.arxiv_2204_02201.card_altSubsegments3_snocWord`,
  `Papers.arxiv_2204_02201.card_altSubsegments3_snocWord_add_lastAltLen`,
  `Papers.arxiv_2204_02201.lastAltLen_snocWord_of_eq`,
  `Papers.arxiv_2204_02201.lastAltLen_snocWord_binary`.

## Source correspondence

* `fllball_arxiv.tex`, Section 2 (lines 112–203) and Section 3
  (Lemmas 3.1 and 3.4, lines 279–320 and 410–463).
-/

public section

namespace Papers.arxiv_2204_02201

open Finset

/-! ### 1. Unique Enclosing Maximal Alternating Segment and Sum Identities -/

/-- The unique maximal alternating segment enclosing a length-$\ge 2$ alternating segment
$[p, q]$ ($p + 1 \le q < n$). -/
@[nolint defsWithUnderscore]
def enclosingAltSeg {m n : ℕ} (x : Word m n) (p : ℕ) : ℕ × ℕ :=
  (altLeftEnd x (p + 1), altRightEnd x p)

theorem enclosingAltSeg_spec {m n : ℕ} {x : Word m n} {p q : ℕ}
    (hpq : p + 1 ≤ q) (hAlt : IsAltSegment x p q) :
    enclosingAltSeg x p ∈ altSegments x ∧
      (enclosingAltSeg x p).1 ≤ p ∧ q ≤ (enclosingAltSeg x p).2 ∧
      ∀ r ∈ altSegments x, (r.1 ≤ p ∧ q ≤ r.2) ↔ r = enclosingAltSeg x p := by
  have hqn : q < n := hAlt.2.1
  have hp1_lt : p + 1 < n := by omega
  have hp_lt : p < n := by omega
  have hp1_alt : IsAltSegment x p (p + 1) := isAltSegment_mono hAlt le_rfl hpq (by omega)
  have hL := isAltSegment_altLeftEnd x hp1_lt
  have hR := isAltSegment_altRightEnd x hp_lt
  have hp_in_L : p ∈ (Finset.range (p + 1 + 1)).filter (fun i ↦ IsAltSegment x i (p + 1)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp1_alt⟩
  rw [hL.2.2, Finset.mem_Ico] at hp_in_L
  have hq_in_R : q ∈ (Finset.Ico p n).filter (fun j ↦ IsAltSegment x p j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hqn⟩, hAlt⟩
  rw [hR.2.2, Finset.mem_Ico] at hq_in_R
  have hLR_alt : IsAltSegment x (altLeftEnd x (p + 1)) (altRightEnd x p) := by
    have h1 := isAltSegment_union_of_overlap hL.1 hR.1 (by omega)
    rwa [min_eq_left (by omega), max_eq_right (by omega)] at h1
  have hLR_max : IsMaxAltSegment x (altLeftEnd x (p + 1)) (altRightEnd x p) := by
    refine ⟨hLR_alt, fun h0 hpred ↦ hL.2.1 h0 ?_, fun hlt hnext ↦ hR.2.1 hlt ?_⟩
    · exact isAltSegment_mono hpred le_rfl (by omega) (by omega)
    · exact isAltSegment_mono hnext (by omega) le_rfl (by omega)
  have hmem : enclosingAltSeg x p ∈ altSegments x :=
    (mem_altSegments_iff x _).mpr hLR_max
  refine ⟨hmem, hp_in_L.1, Nat.lt_succ_iff.mp hq_in_R.2, fun ⟨i, j⟩ hr ↦ ?_⟩
  rw [mem_altSegments_iff] at hr
  dsimp only at hr ⊢
  constructor
  · rintro ⟨hip, hqj⟩
    have hunion := isAltSegment_union_of_overlap hr.1 hLR_alt (by omega)
    have hi_eq : i = altLeftEnd x (p + 1) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hLR_max.2.1 (by omega)
          (isAltSegment_mono hunion (by omega) (le_max_right j _) (by omega))
      · exact hr.2.1 (by omega)
          (isAltSegment_mono hunion (by omega) (le_max_left j _) (by omega))
    have hj_eq : j = altRightEnd x p := by
      have hR_lt : altRightEnd x p < n := hLR_alt.2.1
      have hj_lt : j < n := hr.1.2.1
      have hip_le : i ≤ p := hip
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hr.2.2 (by omega)
          (isAltSegment_mono hunion (min_le_left i _) (by omega) (by omega))
      · exact hLR_max.2.2 (by omega)
          (isAltSegment_mono hunion (min_le_right i _) (by omega) (by omega))
    exact Prod.ext hi_eq hj_eq
  · rintro hEq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨hp_in_L.1, Nat.lt_succ_iff.mp hq_in_R.2⟩

/-- For every word $\boldsymbol{x} \in \mathbb{Z}_m^n$ of length $n \ge 1$,
$\sum_{i=1}^{a(\boldsymbol{x})} (s_i - 1) = \rho(\boldsymbol{x}) - 1$. -/
theorem sum_altSegLen_sub_one {m n : ℕ} (hn : 0 < n) (x : Word m n) :
    ∑ p ∈ altSegments x, (altSegLen p - 1) = numRuns x - 1 := by
  set S₂ := (adjNeFinset x).image Fin.val
  have hruns : numRuns x - 1 = S₂.card := by
    rw [numRuns_eq_one_add_card_adjNe hn x,
      Finset.card_image_of_injective _ Fin.val_injective]
    omega
  rw [hruns]
  have hpart : S₂ = (altSegments x).biUnion (fun r ↦ Finset.Ico r.1 r.2) := by
    ext k
    simp only [S₂, Finset.mem_image, adjNeFinset_def, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro ⟨k', hne, rfl⟩
      have hk1 : k'.1 + 1 < n := by omega
      have hAlt : IsAltSegment x k'.1 (k'.1 + 1) := (isAltSegment_pair hk1).mpr hne
      have hspec := enclosingAltSeg_spec (le_rfl : k'.1 + 1 ≤ k'.1 + 1) hAlt
      exact ⟨enclosingAltSeg x k'.1, hspec.1, hspec.2.1, by omega⟩
    · rintro ⟨⟨i, j⟩, hr, hik, hkj⟩
      rw [mem_altSegments_iff] at hr
      dsimp only at hr hik hkj
      have hjn : j < n := hr.1.2.1
      have hk1 : k + 1 < n := by omega
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      exact hr.1.2.2.1 ⟨k, by omega⟩ ⟨k + 1, hk1⟩ hik hkj rfl
  have hdisj : (altSegments x : Set (ℕ × ℕ)).PairwiseDisjoint (fun r ↦ Finset.Ico r.1 r.2) := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint (Finset.Ico r₁.1 r₁.2) (Finset.Ico r₂.1 r₂.2)
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [Finset.mem_Ico] at hk₁ hk₂
    have hr₁' := (mem_altSegments_iff x r₁).mp hr₁
    have hk1 : k + 1 < n := Nat.lt_of_le_of_lt hk₁.2 hr₁'.1.2.1
    have hAlt : IsAltSegment x k (k + 1) := isAltSegment_mono hr₁'.1 hk₁.1 hk₁.2 (by omega)
    have hspec := enclosingAltSeg_spec (le_rfl : k + 1 ≤ k + 1) hAlt
    have heq₁ : r₁ = enclosingAltSeg x k := (hspec.2.2.2 r₁ hr₁).mp ⟨hk₁.1, hk₁.2⟩
    have heq₂ : r₂ = enclosingAltSeg x k := (hspec.2.2.2 r₂ hr₂).mp ⟨hk₂.1, hk₂.2⟩
    exact hne (heq₁.trans heq₂.symm)
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ hr ↦ ?_
  rw [Nat.card_Ico, altSegLen_mk]
  omega

/-- For every word $\boldsymbol{x} \in \mathbb{Z}_m^n$ of length $n \ge 1$,
$\sum_{i=1}^{a(\boldsymbol{x})} s_i + 1 = \rho(\boldsymbol{x}) + a(\boldsymbol{x})$. -/
theorem sumAltSegLen_add_one {m n : ℕ} (hn : 0 < n) (x : Word m n) :
    sumAltSegLen x + 1 = numRuns x + numAltSegments x := by
  have h1 := sum_altSegLen_sub_one hn x
  have hpos : ∀ p ∈ altSegments x, 1 ≤ altSegLen p := by
    intro ⟨i, j⟩ hp
    have h := ((mem_altSegments_iff x (i, j)).mp hp).1.1
    rw [altSegLen_mk]; omega
  have hsum : ∑ p ∈ altSegments x, altSegLen p =
      (∑ p ∈ altSegments x, (altSegLen p - 1)) + (altSegments x).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have := hpos p hp
    omega
  have hr := one_le_numRuns hn x
  rw [sumAltSegLen_def, hsum, h1, numAltSegments_def]
  omega

/-- **Binary alternating-length sum identity**: for every binary word
$\boldsymbol{x} \in \mathbb{Z}_2^n$, $\sum_{i=1}^{a(\boldsymbol{x})} s_i = n$. -/
theorem sumAltSegLen_binary {n : ℕ} (x : Word 2 n) :
    sumAltSegLen x = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sumAltSegLen_def, altSegments_def]
  · have h1 := sumAltSegLen_add_one hn x
    have h2 := numRuns_add_numAltSegments_binary hn x
    omega

/-- **General $m$-ary alternating-length sum identity**: for $n \ge 1$,
$\sum_{i=1}^{a(\boldsymbol{x})} s_i = n + \#\mathrm{tripleDistinctFinset}(\boldsymbol{x})$. -/
theorem sumAltSegLen_eq_add_card_tripleDistinct {m n : ℕ} (hn : 0 < n) (x : Word m n) :
    sumAltSegLen x = n + (tripleDistinctFinset x).card := by
  have h1 := sumAltSegLen_add_one hn x
  have h2 := numRuns_eq_one_add_card_adjNe hn x
  have h3 := numAltSegments_eq_one_add_cards hn x
  have h4 := card_adjNeFinset_add_card_adjEqFinset x
  omega

/-! ### 2. Length-$\ge 3$ Alternating Subsegments and Quadratic Sum Identity -/

/-- The finite set of all alternating subsegments $[p, q]$ of length $q - p + 1 \ge 3$
($p + 2 \le q < n$) in `x : Word m n`. -/
@[nolint defsWithUnderscore]
def altSubsegments3 {m n : ℕ} (x : Word m n) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter fun pq ↦ pq.1 + 2 ≤ pq.2 ∧ IsAltSegment x pq.1 pq.2

@[simp, grind =]
theorem mem_altSubsegments3_iff {m n : ℕ} (x : Word m n) (pq : ℕ × ℕ) :
    pq ∈ altSubsegments3 x ↔ pq.1 + 2 ≤ pq.2 ∧ IsAltSegment x pq.1 pq.2 := by
  rw [altSubsegments3, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by linarith [h.1, h.2.2.1], h.2.2.1⟩, h⟩⟩

private lemma card_pairs_add_two_le (i d : ℕ) :
    ((Finset.Ico i (i + d + 1) ×ˢ Finset.Ico i (i + d + 1)).filter
      (fun pq ↦ pq.1 + 2 ≤ pq.2)).card = d.choose 2 := by
  induction d with
  | zero =>
    have hempty : ((Finset.Ico i (i + 0 + 1) ×ˢ Finset.Ico i (i + 0 + 1)).filter
        (fun pq ↦ pq.1 + 2 ≤ pq.2)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro pq hpq
      simp only [Finset.mem_product, Finset.mem_Ico] at hpq
      omega
    rw [hempty, Finset.card_empty, Nat.choose_zero_succ]
  | succ d ih =>
    set S_prev := (Finset.Ico i (i + d + 1) ×ˢ Finset.Ico i (i + d + 1)).filter
      (fun pq ↦ pq.1 + 2 ≤ pq.2)
    set S_new := (Finset.Ico i (i + d)).image (fun p ↦ (p, i + d + 1))
    have hsplit :
        ((Finset.Ico i (i + (d + 1) + 1) ×ˢ Finset.Ico i (i + (d + 1) + 1)).filter
          (fun pq ↦ pq.1 + 2 ≤ pq.2)) = S_prev ∪ S_new := by
      ext ⟨p, q⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_union,
        S_prev, S_new, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩, hpq⟩
        by_cases hq_last : q = i + d + 1
        · subst hq_last
          exact Or.inr ⟨p, ⟨hp1, by omega⟩, rfl, rfl⟩
        · exact Or.inl ⟨⟨⟨hp1, by omega⟩, ⟨hq1, by omega⟩⟩, hpq⟩
      · rintro (⟨⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩, hpq⟩ | ⟨p', ⟨hp1, hp2⟩, rfl, rfl⟩)
        · exact ⟨⟨⟨hp1, by omega⟩, ⟨hq1, by omega⟩⟩, hpq⟩
        · exact ⟨⟨⟨hp1, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
    have hdisj : Disjoint S_prev S_new := by
      rw [Finset.disjoint_left]
      intro ⟨p, q⟩ h1 h2
      simp only [S_prev, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h1
      simp only [S_new, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq] at h2
      rcases h2 with ⟨p', _, _, rfl⟩
      omega
    have hcard_new : S_new.card = d := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Nat.card_Ico]
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, hcard_new, Nat.choose_succ_succ,
      Nat.choose_one_right, add_comm]

/-- The sum $\sum_{i=1}^{a(\boldsymbol{x})} \binom{s_i - 1}{2}$ equals the number of alternating
subsegments of length $\ge 3$ in $\boldsymbol{x}$. -/
theorem sum_choose_altSegLen_sub_one {m n : ℕ} (x : Word m n) :
    ∑ p ∈ altSegments x, (altSegLen p - 1).choose 2 = (altSubsegments3 x).card := by
  have hpart :
      altSubsegments3 x =
        (altSegments x).biUnion (fun r ↦
          (Finset.Ico r.1 (r.2 + 1) ×ˢ Finset.Ico r.1 (r.2 + 1)).filter
            (fun pq ↦ pq.1 + 2 ≤ pq.2)) := by
    ext ⟨p, q⟩
    simp only [mem_altSubsegments3_iff, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Ico]
    constructor
    · rintro ⟨hpq, hAlt⟩
      have hspec := enclosingAltSeg_spec (by omega : p + 1 ≤ q) hAlt
      exact ⟨enclosingAltSeg x p, hspec.1,
        ⟨⟨hspec.2.1, by omega⟩, ⟨by omega, by omega⟩⟩, hpq⟩
    · rintro ⟨⟨i, j⟩, hr, ⟨⟨hip, _⟩, ⟨_, hqj⟩⟩, hpq⟩
      rw [mem_altSegments_iff] at hr
      dsimp only at hr hip hqj
      exact ⟨hpq, isAltSegment_mono hr.1 hip (by omega) (by omega)⟩
  have hdisj :
      (altSegments x : Set (ℕ × ℕ)).PairwiseDisjoint (fun r ↦
        (Finset.Ico r.1 (r.2 + 1) ×ˢ Finset.Ico r.1 (r.2 + 1)).filter
          (fun pq ↦ pq.1 + 2 ≤ pq.2)) := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint
      ((Finset.Ico r₁.1 (r₁.2 + 1) ×ˢ Finset.Ico r₁.1 (r₁.2 + 1)).filter
        (fun pq ↦ pq.1 + 2 ≤ pq.2))
      ((Finset.Ico r₂.1 (r₂.2 + 1) ×ˢ Finset.Ico r₂.1 (r₂.2 + 1)).filter
        (fun pq ↦ pq.1 + 2 ≤ pq.2))
    rw [Finset.disjoint_left]
    intro ⟨p, q⟩ h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h₁ h₂
    have hr₁' := (mem_altSegments_iff x r₁).mp hr₁
    have hAlt : IsAltSegment x p q :=
      isAltSegment_mono hr₁'.1 h₁.1.1.1 (by omega) (by omega)
    have hspec := enclosingAltSeg_spec (by omega : p + 1 ≤ q) hAlt
    have heq₁ : r₁ = enclosingAltSeg x p :=
      (hspec.2.2.2 r₁ hr₁).mp ⟨h₁.1.1.1, by omega⟩
    have heq₂ : r₂ = enclosingAltSeg x p :=
      (hspec.2.2.2 r₂ hr₂).mp ⟨h₂.1.1.1, by omega⟩
    exact hne (heq₁.trans heq₂.symm)
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ hr ↦ ?_
  have hij : i ≤ j := ((mem_altSegments_iff x (i, j)).mp hr).1.1
  have hj_eq : j = i + (j - i) := (Nat.add_sub_of_le hij).symm
  have hset : j + 1 = i + (j - i) + 1 := by omega
  have hlen : altSegLen (i, j) - 1 = j - i := by rw [altSegLen_mk]; omega
  rw [hset, card_pairs_add_two_le i (j - i), hlen]

private lemma two_mul_choose_two_add (d : ℕ) : 2 * d.choose 2 + d = d ^ 2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    linarith [ih]

/-- Real-valued identity connecting $\sum_{i=1}^{a(\boldsymbol{x})} s_i^2$,
$\sum_{i=1}^{a(\boldsymbol{x})} s_i$, and $a(\boldsymbol{x})$ to `(altSubsegments3 x).card`:
$-\frac{1}{2}\sum s_i^2 + \frac{3}{2}\sum s_i - a(\boldsymbol{x})
 = -\#\mathrm{altSubsegments3}(\boldsymbol{x})$. -/
theorem half_sumAltSegLenSq_sub_three_halves {m n : ℕ} (x : Word m n) :
    -(1 / 2 : ℝ) * (sumAltSegLenSq x : ℝ) + (3 / 2 : ℝ) * (sumAltSegLen x : ℝ) -
        (numAltSegments x : ℝ) =
      -((altSubsegments3 x).card : ℝ) := by
  rw [← sum_choose_altSegLen_sub_one x, sumAltSegLenSq_def, sumAltSegLen_def, numAltSegments_def,
    Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ hr ↦ ?_
  have hij : i ≤ j := ((mem_altSegments_iff x (i, j)).mp hr).1.1
  set s := altSegLen (i, j)
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hchoose : 2 * (s - 1).choose 2 + 3 * s = s ^ 2 + 2 := by
    have h2 := two_mul_choose_two_add (s - 1)
    obtain ⟨d, hd⟩ : ∃ d, s = d + 1 := ⟨s - 1, by omega⟩
    rw [hd] at h2 ⊢
    simp only [Nat.add_sub_cancel] at h2 ⊢
    linarith
  have hchoose_real :
      (2 : ℝ) * (((s - 1).choose 2 : ℕ) : ℝ) + 3 * (s : ℝ) = (s : ℝ) ^ 2 + 2 := by
    exact_mod_cast hchoose
  linarith

/-! ### 3. Splitting `altSubsegments3` Across a Cut and Under Single-Symbol Extension -/

/-- When $y_{i-1} = y_i$ ($1 \le i < n'$), no alternating segment can cross the boundary between
$i - 1$ and $i$, so `#(altSubsegments3 y)` equals
`#(altSubsegments3 (prefixWord y i)) + #(altSubsegments3 (suffixWord y i))`. -/
theorem card_altSubsegments3_of_eq {m n' : ℕ} (y : Word m n') {i : ℕ}
    (hi_pos : 0 < i) (hi_lt : i < n') (heq : y ⟨i - 1, by omega⟩ = y ⟨i, hi_lt⟩) :
    (altSubsegments3 y).card =
      (altSubsegments3 (prefixWord y i hi_lt.le)).card +
        (altSubsegments3 (suffixWord y i hi_lt.le)).card := by
  set S_pre := altSubsegments3 (prefixWord y i hi_lt.le)
  set S_suf := (altSubsegments3 (suffixWord y i hi_lt.le)).image (fun pq ↦ (i + pq.1, i + pq.2))
  have hsplit : altSubsegments3 y = S_pre ∪ S_suf := by
    ext ⟨p, q⟩
    simp only [mem_altSubsegments3_iff, Finset.mem_union, S_pre, S_suf, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hpq, hAlt⟩
      by_cases hq_lt : q < i
      · left
        exact ⟨hpq, (isAltSegment_prefixWord_iff y hi_lt.le hq_lt).mpr hAlt⟩
      · by_cases hp_ge : i ≤ p
        · right
          refine ⟨(p - i, q - i), ⟨by dsimp; omega, ?_⟩, by omega, by omega⟩
          rw [isAltSegment_suffixWord_iff, Nat.add_sub_of_le hp_ge,
            Nat.add_sub_of_le (by omega)]
          exact hAlt
        · exfalso
          exact hAlt.2.2.1 ⟨i - 1, by omega⟩ ⟨i, hi_lt⟩
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) heq
    · rintro (⟨hpq, hAlt⟩ | ⟨⟨p', q'⟩, ⟨hpq, hAlt⟩, rfl, rfl⟩)
      · exact ⟨hpq, (isAltSegment_prefixWord_iff y hi_lt.le hAlt.2.1).mp hAlt⟩
      · exact ⟨by omega, (isAltSegment_suffixWord_iff y hi_lt.le).mp hAlt⟩
  have hdisj : Disjoint S_pre S_suf := by
    rw [Finset.disjoint_left]
    intro ⟨p, q⟩ h1 h2
    simp only [S_pre, mem_altSubsegments3_iff] at h1
    simp only [S_suf, Finset.mem_image, mem_altSubsegments3_iff, Prod.mk.injEq] at h2
    rcases h2 with ⟨⟨p', q'⟩, _, _, rfl⟩
    have := h1.2.2.1
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  exact Finset.card_image_of_injective _ (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦
    Prod.ext (by linarith [(Prod.mk.inj h).1]) (by linarith [(Prod.mk.inj h).2]))

private lemma fin2_eq_of_ne_of_ne {a b c : Fin 2} (hab : a ≠ b) (hbc : b ≠ c) : a = c := by
  have ha := a.2
  have hb := b.2
  have hc := c.2
  have hab' : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
  have hbc' : b.1 ≠ c.1 := fun h ↦ hbc (Fin.ext h)
  exact Fin.ext (by omega)

/-- When $y_{i-1} \ne y_i$ ($1 \le i < n'$), let $l = i - \mathrm{altLeftEnd}(\boldsymbol{y}, i)$
and $r = \mathrm{altRightEnd}(\boldsymbol{y}, i - 1) + 1 - i$ be the left and right extensions of
the boundary alternating pair $(i - 1, i)$. Then $1 \le l \le t(\boldsymbol{y}_{[1,i]})$,
$1 \le r \le h(\boldsymbol{y}_{[i+1,n']})$ (with $l = t(\boldsymbol{y}_{[1,i]})$ and
$r = h(\boldsymbol{y}_{[i+1,n']})$ whenever $m = 2$), and
$\#\mathrm{altSubsegments3}(\boldsymbol{y}) + 1 =
  \#\mathrm{altSubsegments3}(\boldsymbol{y}_{[1,i]}) +
  \#\mathrm{altSubsegments3}(\boldsymbol{y}_{[i+1,n']}) + l \cdot r$. -/
theorem card_altSubsegments3_of_ne {m n' : ℕ} (y : Word m n') {i : ℕ}
    (hi_pos : 0 < i) (hi_lt : i < n') (hne : y ⟨i - 1, by omega⟩ ≠ y ⟨i, hi_lt⟩) :
    let l := i - altLeftEnd y i
    let r := altRightEnd y (i - 1) + 1 - i
    1 ≤ l ∧ l ≤ lastAltLen (prefixWord y i hi_lt.le) ∧
      1 ≤ r ∧ r ≤ firstAltLen (suffixWord y i hi_lt.le) ∧
      (m = 2 → l = lastAltLen (prefixWord y i hi_lt.le) ∧
        r = firstAltLen (suffixWord y i hi_lt.le)) ∧
      (altSubsegments3 y).card + 1 =
        (altSubsegments3 (prefixWord y i hi_lt.le)).card +
          (altSubsegments3 (suffixWord y i hi_lt.le)).card + l * r := by
  have hi_sub : i - 1 + 1 = i := Nat.sub_add_cancel hi_pos
  have hpair : IsAltSegment y (i - 1) i := by
    have hpair' : IsAltSegment y (i - 1) (i - 1 + 1) :=
      (isAltSegment_pair (x := y) (i := i - 1) (by omega)).mpr
        (by convert hne using 2; ext; dsimp; omega)
    rwa [hi_sub] at hpair'
  have hL := isAltSegment_altLeftEnd y hi_lt
  have hR := isAltSegment_altRightEnd y (by omega : i - 1 < n')
  have hi1_in_L : i - 1 ∈ (Finset.range (i + 1)).filter (fun p ↦ IsAltSegment y p i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpair⟩
  rw [hL.2.2, Finset.mem_Ico] at hi1_in_L
  have hi_in_R : i ∈ (Finset.Ico (i - 1) n').filter (fun q ↦ IsAltSegment y (i - 1) q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hi_lt⟩, hpair⟩
  rw [hR.2.2, Finset.mem_Ico] at hi_in_R
  set L₀ := altLeftEnd y i
  set R₀ := altRightEnd y (i - 1)
  have hL₀_le : L₀ ≤ i - 1 := hi1_in_L.1
  have hR₀_ge : i ≤ R₀ := Nat.lt_succ_iff.mp hi_in_R.2
  have hR₀_lt : R₀ < n' := hR.1.2.1
  have hL_pre : altLeftEnd (prefixWord y i hi_lt.le) (i - 1) ≤ L₀ := by
    have hL_pre_spec := isAltSegment_altLeftEnd (prefixWord y i hi_lt.le) (by omega : i - 1 < i)
    have hAlt_pre : IsAltSegment (prefixWord y i hi_lt.le) L₀ (i - 1) :=
      (isAltSegment_prefixWord_iff y hi_lt.le (by omega)).mpr
        (isAltSegment_mono hL.1 le_rfl (by omega) hL₀_le)
    have hmem : L₀ ∈ (Finset.range (i - 1 + 1)).filter
        (fun p ↦ IsAltSegment (prefixWord y i hi_lt.le) p (i - 1)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hAlt_pre⟩
    rw [hL_pre_spec.2.2, Finset.mem_Ico] at hmem
    exact hmem.1
  have hR_suf : R₀ - i ≤ altRightEnd (suffixWord y i hi_lt.le) 0 := by
    have hR_suf_spec := isAltSegment_altRightEnd (suffixWord y i hi_lt.le) (by omega : 0 < n' - i)
    have hAlt_suf : IsAltSegment (suffixWord y i hi_lt.le) 0 (R₀ - i) := by
      rw [isAltSegment_suffixWord_iff, Nat.add_zero, Nat.add_sub_of_le hR₀_ge]
      exact isAltSegment_mono hR.1 (by omega) le_rfl hR₀_ge
    have hmem : R₀ - i ∈ (Finset.Ico 0 (n' - i)).filter
        (fun q ↦ IsAltSegment (suffixWord y i hi_lt.le) 0 q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hAlt_suf⟩
    rw [hR_suf_spec.2.2, Finset.mem_Ico] at hmem
    omega
  have ht_spec := lastAltLen_spec hi_pos (prefixWord y i hi_lt.le)
  have hh_spec := firstAltLen_spec (Nat.sub_pos_of_lt hi_lt) (suffixWord y i hi_lt.le)
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, fun hm2 ↦ ?_, ?_⟩
  · subst hm2
    have hL_pre_spec := isAltSegment_altLeftEnd (prefixWord y i hi_lt.le) (by omega : i - 1 < i)
    have hR_suf_spec := isAltSegment_altRightEnd (suffixWord y i hi_lt.le) (by omega : 0 < n' - i)
    have hL_ge : L₀ ≤ altLeftEnd (prefixWord y i hi_lt.le) (i - 1) := by
      set L₁ := altLeftEnd (prefixWord y i hi_lt.le) (i - 1)
      have hAlt1 : IsAltSegment y L₁ (i - 1) :=
        (isAltSegment_prefixWord_iff y hi_lt.le (by omega)).mp hL_pre_spec.1
      have hAlt1_ext : IsAltSegment y L₁ i := by
        have hAlt1_ext' : IsAltSegment y L₁ (i - 1 + 1) := by
          rw [isAltSegment_succ_right_iff hAlt1 (by omega)]
          refine ⟨by convert hne using 2; ext; dsimp; omega, fun hlt ↦ ?_⟩
          have hprev_ne : y ⟨i - 1 - 1, by omega⟩ ≠ y ⟨i - 1, by omega⟩ :=
            hAlt1.2.2.1 ⟨i - 1 - 1, by omega⟩ ⟨i - 1, by omega⟩
              (by dsimp; omega) le_rfl (by dsimp; omega)
          have hbc : y ⟨i - 1, by omega⟩ ≠ y ⟨i - 1 + 1, by omega⟩ := by
            convert hne using 2; ext; dsimp; omega
          exact fin2_eq_of_ne_of_ne hprev_ne hbc
        rwa [hi_sub] at hAlt1_ext'
      have hmem : L₁ ∈ (Finset.range (i + 1)).filter (fun p ↦ IsAltSegment y p i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hAlt1_ext⟩
      rw [hL.2.2, Finset.mem_Ico] at hmem
      exact hmem.1
    have hR_le : altRightEnd (suffixWord y i hi_lt.le) 0 ≤ R₀ - i := by
      set R₁ := altRightEnd (suffixWord y i hi_lt.le) 0
      have hR₁_lt : R₁ < n' - i := hR_suf_spec.1.2.1
      have hAlt1 : IsAltSegment y i (i + R₁) := by
        have h := (isAltSegment_suffixWord_iff y hi_lt.le).mp hR_suf_spec.1
        rwa [Nat.add_zero] at h
      have hAlt1_ext : IsAltSegment y (i - 1) (i + R₁) := by
        rw [isAltSegment_pred_left_iff hAlt1 hi_pos]
        refine ⟨hne, fun hlt ↦ ?_⟩
        have hnext_ne : y ⟨i, hi_lt⟩ ≠ y ⟨i + 1, by omega⟩ :=
          hAlt1.2.2.1 ⟨i, hi_lt⟩ ⟨i + 1, by omega⟩ le_rfl (by dsimp; omega) rfl
        exact fin2_eq_of_ne_of_ne hne hnext_ne
      have hmem : i + R₁ ∈ (Finset.Ico (i - 1) n').filter (fun q ↦ IsAltSegment y (i - 1) q) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hAlt1_ext⟩
      rw [hR.2.2, Finset.mem_Ico] at hmem
      omega
    omega
  · set S_pre := altSubsegments3 (prefixWord y i hi_lt.le)
    set S_suf := (altSubsegments3 (suffixWord y i hi_lt.le)).image (fun pq ↦ (i + pq.1, i + pq.2))
    set S_cross := (Finset.Ico L₀ i ×ˢ Finset.Ico i (R₀ + 1)).filter (fun pq ↦ pq.1 + 2 ≤ pq.2)
    have hcross_iff : ∀ p q, (p ≤ i - 1 ∧ i ≤ q ∧ IsAltSegment y p q) ↔
        (L₀ ≤ p ∧ p < i ∧ i ≤ q ∧ q ≤ R₀) := by
      intro p q
      constructor
      · rintro ⟨hp, hq, hAlt⟩
        have hp_in : p ∈ (Finset.range (i + 1)).filter (fun p' ↦ IsAltSegment y p' i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            isAltSegment_mono hAlt le_rfl hq (by omega)⟩
        rw [hL.2.2, Finset.mem_Ico] at hp_in
        have hq_in : q ∈ (Finset.Ico (i - 1) n').filter (fun q' ↦ IsAltSegment y (i - 1) q') :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hAlt.2.1⟩,
            isAltSegment_mono hAlt hp le_rfl (by omega)⟩
        rw [hR.2.2, Finset.mem_Ico] at hq_in
        exact ⟨hp_in.1, by omega, hq, Nat.lt_succ_iff.mp hq_in.2⟩
      · rintro ⟨hp1, hp2, hq1, hq2⟩
        refine ⟨by omega, hq1, ?_⟩
        have h1 : IsAltSegment y p i := isAltSegment_mono hL.1 hp1 le_rfl (by omega)
        have h2 : IsAltSegment y (i - 1) q := isAltSegment_mono hR.1 le_rfl hq2 (by omega)
        have hunion := isAltSegment_union_of_overlap h1 h2 (by omega)
        rwa [min_eq_left (by omega), max_eq_right hq1] at hunion
    have hsplit : altSubsegments3 y = (S_pre ∪ S_suf) ∪ S_cross := by
      ext ⟨p, q⟩
      simp only [mem_altSubsegments3_iff, Finset.mem_union, S_pre, S_suf, Finset.mem_image,
        Prod.mk.injEq, S_cross, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
      constructor
      · rintro ⟨hpq, hAlt⟩
        by_cases hq_lt : q < i
        · left; left
          exact ⟨hpq, (isAltSegment_prefixWord_iff y hi_lt.le hq_lt).mpr hAlt⟩
        · by_cases hp_ge : i ≤ p
          · left; right
            refine ⟨(p - i, q - i), ⟨by dsimp; omega, ?_⟩, by omega, by omega⟩
            rw [isAltSegment_suffixWord_iff, Nat.add_sub_of_le hp_ge,
              Nat.add_sub_of_le (by omega)]
            exact hAlt
          · right
            have hcr := (hcross_iff p q).mp ⟨by omega, by omega, hAlt⟩
            exact ⟨⟨⟨hcr.1, hcr.2.1⟩, ⟨hcr.2.2.1, Nat.lt_succ_of_le hcr.2.2.2⟩⟩, hpq⟩
      · rintro ((⟨hpq, hAlt⟩ | ⟨⟨p', q'⟩, ⟨hpq, hAlt⟩, rfl, rfl⟩) |
            ⟨⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩, hpq⟩)
        · exact ⟨hpq, (isAltSegment_prefixWord_iff y hi_lt.le hAlt.2.1).mp hAlt⟩
        · exact ⟨by omega, (isAltSegment_suffixWord_iff y hi_lt.le).mp hAlt⟩
        · exact ⟨hpq, ((hcross_iff p q).mpr ⟨hp1, hp2, hq1, Nat.lt_succ_iff.mp hq2⟩).2.2⟩
    have hdisj1 : Disjoint S_pre S_suf := by
      rw [Finset.disjoint_left]
      intro ⟨p, q⟩ h1 h2
      simp only [S_pre, mem_altSubsegments3_iff] at h1
      simp only [S_suf, Finset.mem_image, mem_altSubsegments3_iff, Prod.mk.injEq] at h2
      rcases h2 with ⟨⟨p', q'⟩, _, _, rfl⟩
      have := h1.2.2.1
      omega
    have hdisj2 : Disjoint (S_pre ∪ S_suf) S_cross := by
      rw [Finset.disjoint_left]
      intro ⟨p, q⟩ h1 h2
      simp only [S_cross, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h2
      rcases Finset.mem_union.mp h1 with hpre | hsuf
      · simp only [S_pre, mem_altSubsegments3_iff] at hpre
        have := hpre.2.2.1
        omega
      · simp only [S_suf, Finset.mem_image, mem_altSubsegments3_iff, Prod.mk.injEq] at hsuf
        rcases hsuf with ⟨⟨p', q'⟩, _, rfl, _⟩
        omega
    have hcard_suf : S_suf.card = (altSubsegments3 (suffixWord y i hi_lt.le)).card :=
      Finset.card_image_of_injective _ (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦
        Prod.ext (by linarith [(Prod.mk.inj h).1]) (by linarith [(Prod.mk.inj h).2]))
    have hcross_erase :
        S_cross = (Finset.Ico L₀ i ×ˢ Finset.Ico i (R₀ + 1)).erase (i - 1, i) := by
      ext ⟨p, q⟩
      simp only [S_cross, Finset.mem_filter, Finset.mem_erase, Finset.mem_product, Finset.mem_Ico,
        ne_eq, Prod.mk.injEq]
      omega
    have hi_mem_prod : (i - 1, i) ∈ Finset.Ico L₀ i ×ˢ Finset.Ico i (R₀ + 1) := by
      simp only [Finset.mem_product, Finset.mem_Ico]
      omega
    have hcard_cross : S_cross.card + 1 = (i - L₀) * (R₀ + 1 - i) := by
      rw [hcross_erase, Finset.card_erase_add_one hi_mem_prod, Finset.card_product,
        Nat.card_Ico, Nat.card_Ico]
    rw [hsplit, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hcard_suf]
    omega

/-- When appending a symbol `a` equal to the last symbol of `x : Word m (n + 1)`, the last
alternating segment of `snocWord x a` has length $1$. -/
theorem lastAltLen_snocWord_of_eq {m n : ℕ} (x : Word m (n + 1)) (a : Fin m)
    (heq : x (Fin.last n) = a) :
    lastAltLen (snocWord x a) = 1 := by
  have hi_lt : n + 1 < n + 1 + 1 := Nat.lt_succ_self (n + 1)
  have hlast_sym : snocWord x a ⟨n, by omega⟩ = x (Fin.last n) :=
    snocWord_castSucc x a (Fin.last n)
  have hnew_sym : snocWord x a ⟨n + 1, hi_lt⟩ = a :=
    snocWord_last x a
  have htspec := lastAltLen_spec (Nat.succ_pos (n + 1)) (snocWord x a)
  have hL := isAltSegment_altLeftEnd (snocWord x a) hi_lt
  have hnot : ¬ IsAltSegment (snocWord x a) n (n + 1) := by
    rw [isAltSegment_pair hi_lt, hlast_sym, hnew_sym]
    exact not_not.mpr heq
  have hL_gt : n < altLeftEnd (snocWord x a) (n + 1) := by
    by_contra hle
    exact hnot (isAltSegment_mono hL.1 (by omega) le_rfl (by omega))
  have hL_le : altLeftEnd (snocWord x a) (n + 1) ≤ n + 1 := hL.1.1
  have h3 : altLeftEnd (snocWord x a) (n + 1) = n + 2 - lastAltLen (snocWord x a) :=
    htspec.2.2.1
  omega

/-- One-step recurrence for `#(altSubsegments3 (snocWord x a))` when appending a single symbol `a`
to `x : Word m (n + 1)`:
- if `x (Fin.last n) = a`, `#(altSubsegments3 (snocWord x a)) = #(altSubsegments3 x)`;
- if `x (Fin.last n) ≠ a`,
  `#(altSubsegments3 (snocWord x a)) + 2 = #(altSubsegments3 x) + lastAltLen (snocWord x a)`. -/
theorem card_altSubsegments3_snocWord {m n : ℕ} (x : Word m (n + 1)) (a : Fin m) :
    (altSubsegments3 (snocWord x a)).card + (if x (Fin.last n) = a then 0 else 2) =
      (altSubsegments3 x).card +
        (if x (Fin.last n) = a then 0 else lastAltLen (snocWord x a)) := by
  have hi_pos : 0 < n + 1 := Nat.succ_pos n
  have hi_lt : n + 1 < n + 1 + 1 := Nat.lt_succ_self (n + 1)
  have hpre : prefixWord (snocWord x a) (n + 1) hi_lt.le = x :=
    prefixWord_snocWord_self x a
  have hpre_card :
      (altSubsegments3 (prefixWord (snocWord x a) (n + 1) hi_lt.le)).card =
        (altSubsegments3 x).card :=
    congrArg (fun w ↦ (altSubsegments3 w).card) hpre
  have hsuf_empty : (altSubsegments3 (suffixWord (snocWord x a) (n + 1) hi_lt.le)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ⟨p, q⟩ h
    rw [mem_altSubsegments3_iff] at h
    have := h.2.2.1
    omega
  have hlast_sym : snocWord x a ⟨n + 1 - 1, by omega⟩ = x (Fin.last n) :=
    snocWord_castSucc x a (Fin.last n)
  have hnew_sym : snocWord x a ⟨n + 1, hi_lt⟩ = a :=
    snocWord_last x a
  by_cases heq : x (Fin.last n) = a
  · have h := card_altSubsegments3_of_eq (snocWord x a) hi_pos hi_lt
      (by rw [hlast_sym, hnew_sym, heq])
    rw [hpre_card, hsuf_empty] at h
    simp only [heq, ↓reduceIte]
    omega
  · have h := card_altSubsegments3_of_ne (snocWord x a) hi_pos hi_lt
      (by rw [hlast_sym, hnew_sym]; exact heq)
    dsimp only at h
    have hr1 : altRightEnd (snocWord x a) (n + 1 - 1) + 1 - (n + 1) = 1 := by
      have hspec := firstAltLen_spec (by omega : 0 < n + 1 + 1 - (n + 1))
        (suffixWord (snocWord x a) (n + 1) hi_lt.le)
      have := h.2.2.1
      have := h.2.2.2.1
      omega
    have ht_eq : n + 1 - altLeftEnd (snocWord x a) (n + 1) + 1 = lastAltLen (snocWord x a) := by
      have htspec := lastAltLen_spec (Nat.succ_pos (n + 1)) (snocWord x a)
      have h1 := htspec.1
      have h2 := htspec.2.1
      have h3 : altLeftEnd (snocWord x a) (n + 1) = n + 2 - lastAltLen (snocWord x a) :=
        htspec.2.2.1
      omega
    have hEq := h.2.2.2.2.2
    rw [hpre_card, hsuf_empty, hr1, Nat.mul_one] at hEq
    simp only [heq, ↓reduceIte]
    omega

/-- Unified 1-step recurrence valid for all $a \in \mathbb{Z}_m$:
$\#\mathrm{altSubsegments3}(\boldsymbol{x}a) + 1
 + (\text{if } x_{n} = a \text{ then } 0 \text{ else } 1)
 = \#\mathrm{altSubsegments3}(\boldsymbol{x}) + t(\boldsymbol{x}a)$. -/
theorem card_altSubsegments3_snocWord_add_lastAltLen {m n : ℕ} (x : Word m (n + 1)) (a : Fin m) :
    (altSubsegments3 (snocWord x a)).card + 1 + (if x (Fin.last n) = a then 0 else 1) =
      (altSubsegments3 x).card + lastAltLen (snocWord x a) := by
  have h := card_altSubsegments3_snocWord x a
  by_cases heq : x (Fin.last n) = a
  · have ht := lastAltLen_snocWord_of_eq x a heq
    simp only [heq, ↓reduceIte] at h ⊢
    omega
  · simp only [heq, ↓reduceIte] at h ⊢
    omega

/-- One-step recurrence for `lastAltLen (snocWord x a)` in a binary word `x : Word 2 (n + 1)`:
if `x (Fin.last n) = a`, then $t(\boldsymbol{x} a) = 1$;
if `x (Fin.last n) ≠ a`, then $t(\boldsymbol{x} a) = t(\boldsymbol{x}) + 1$. -/
theorem lastAltLen_snocWord_binary {n : ℕ} (x : Word 2 (n + 1)) (a : Fin 2) :
    lastAltLen (snocWord x a) =
      if x (Fin.last n) = a then 1 else lastAltLen x + 1 := by
  by_cases heq : x (Fin.last n) = a
  · simp [heq, lastAltLen_snocWord_of_eq x a heq]
  · simp only [heq, ↓reduceIte]
    have hi_pos : 0 < n + 1 := Nat.succ_pos n
    have hi_lt : n + 1 < n + 1 + 1 := Nat.lt_succ_self (n + 1)
    have hlast_sym : snocWord x a ⟨n + 1 - 1, by omega⟩ = x (Fin.last n) :=
      snocWord_castSucc x a (Fin.last n)
    have hnew_sym : snocWord x a ⟨n + 1, hi_lt⟩ = a :=
      snocWord_last x a
    have h := card_altSubsegments3_of_ne (snocWord x a) hi_pos hi_lt
      (by rw [hlast_sym, hnew_sym]; exact heq)
    dsimp only at h
    have hbin := (h.2.2.2.2.1 rfl).1
    have hpre_last :
        lastAltLen (prefixWord (snocWord x a) (n + 1) hi_lt.le) = lastAltLen x :=
      congrArg lastAltLen (prefixWord_snocWord_self x a)
    rw [hpre_last] at hbin
    have htspec := lastAltLen_spec (Nat.succ_pos (n + 1)) (snocWord x a)
    have h2 := htspec.2.1
    have h3 : altLeftEnd (snocWord x a) (n + 1) = n + 2 - lastAltLen (snocWord x a) :=
      htspec.2.2.1
    omega

end Papers.arxiv_2204_02201
