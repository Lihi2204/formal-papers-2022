module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Spiro, Sam Adriaensen, Sam Mattheus,
   "Incidence-free sets and edge domination in incidence graphs", arXiv:2211.14339,
   https://arxiv.org/abs/2211.14339, DOI: https://doi.org/10.1002/jcd.21925. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.BlockDesign
public import PaperLib.Combinatorics.Configuration.IncidenceStructure
public import PaperLib.Combinatorics.Configuration.LeviGraph
public import PaperLib.Combinatorics.Domination.EdgeDomination
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Chebyshev

/-!
# Symmetric Matchings and Edge Domination of Symmetric Designs

Formalization of Section 5 and Theorem 1.2 of
*Incidence-free sets and edge domination in incidence graphs*
(`arXiv:2211.14339v1`, `main.tex`), on canonical `Configuration`
carriers `(P, L)` and their bipartite Levi incidence graphs `Configuration.leviGraph P L`.

## Main declarations

- `Papers.arxiv_2211_14339.unbiased_marriage_theorem`: Ehrenborg's unbiased marriage theorem
  (Lemma 5.2).
- `Papers.arxiv_2211_14339.card_edges_between_le_kst`,
  `Papers.arxiv_2211_14339.card_edges_between_le_kst_false_at_empty`: Kővári–Sós–Turán edge bound
  between nonempty `S ⊆ P` and `T ⊆ L` under bounded pair-line multiplicity (Lemma 5.3), with
  counterexample at `S = ∅`.
- `Papers.arxiv_2211_14339.card_le_card_neighborBlocks_of_kst`: Hall neighborhood bound from the
  Kővári–Sós–Turán inequality in symmetric designs (Lemma 5.4).
- `Papers.arxiv_2211_14339.card_le_card_neighborBlocks_of_large`: Hall condition for large point
  sets (Corollary 5.5).
- `Papers.arxiv_2211_14339.card_le_card_neighborBlocks_of_medium`: Hall condition for medium
  point sets (Corollary 5.6).
- `Papers.arxiv_2211_14339.card_neighborBlocks_ge_of_small`: neighborhood lower bound for small
  point sets in symmetric designs (Lemma 5.7).
- `Papers.arxiv_2211_14339.exists_perfect_matching_compl_of_symmetric_design`: perfect matching
  in the complement of any equinumerous incidence-free pair in a symmetric design with `100 ≤ k`
  (Proposition 5.1).
- `Papers.arxiv_2211_14339.edgeDominationNumber_eq_card_sub_maxEquinumerousIncidenceFree`:
  `(Configuration.leviGraph P L).edgeDominationNumber = |P| - maxEquinumerousIncidenceFree P L`
  for symmetric designs with `100 ≤ k` (Theorem 1.2).
- `Papers.arxiv_2211_14339.edgeDominationNumber_le_card_sub_of_sis`: edge domination upper bound
  for symmetric incidence structures satisfying density, size, and minimum-degree conditions
  (Theorem 5.8).

## Source correspondence

Corresponds to `main.tex`:
- `\label{ThmMainIntro}` (Theorem 1.2):
  `Papers.arxiv_2211_14339.edgeDominationNumber_eq_card_sub_maxEquinumerousIncidenceFree`.
- `\label{PropHallPair}` (Proposition 5.1):
  `Papers.arxiv_2211_14339.exists_perfect_matching_compl_of_symmetric_design`.
- `\label{LmHallVariant}` (Lemma 5.2): `Papers.arxiv_2211_14339.unbiased_marriage_theorem`.
- Unlabeled Kővári–Sós–Turán lemma (Lemma 5.3, Section 5.1):
  `Papers.arxiv_2211_14339.card_edges_between_le_kst`,
  `Papers.arxiv_2211_14339.card_edges_between_le_kst_false_at_empty`.
- `\label{LemKST}`: `Papers.arxiv_2211_14339.card_le_card_neighborBlocks_of_kst`.
- `\label{CrlLarge}`: `Papers.arxiv_2211_14339.card_le_card_neighborBlocks_of_large`.
- `\label{CrlMedium}`: `Papers.arxiv_2211_14339.card_le_card_neighborBlocks_of_medium`.
- `\label{LmSmall}`: `Papers.arxiv_2211_14339.card_neighborBlocks_ge_of_small`.
- `\label{ThmSISMatching}`: `Papers.arxiv_2211_14339.edgeDominationNumber_le_card_sub_of_sis`.

## Formalization Notes

- In the unlabeled Kővári–Sós–Turán lemma (`main.tex:557-562`, `arXiv:2211.14339v1`), the bound
  `e(S, T) ≤ √lam * (|S| - 1) * √|T| + |T|` requires `S.Nonempty`: at `S = ∅` with
  `1 ≤ |T| < lam` (witnessed by `card_edges_between_le_kst_false_at_empty` on
  `(ZMod 7, FanoComplLine)`), `0 > 1 - √2`. Both `card_edges_between_le_kst` and
  `card_le_card_neighborBlocks_of_kst` (which divides by `|S|`) explicitly require `S.Nonempty`.
-/

@[expose] public section

open Configuration

namespace Papers.arxiv_2211_14339

/-! ### Unbiased marriage theorem and Kővári–Sós–Turán incidence bound -/

section UnbiasedMarriageAndKST

/-- Ehrenborg's unbiased marriage theorem: on finite sets `U` and `W` of equal cardinality, a
bipartite relation satisfying Hall's condition from both sides on subsets of size at most
`⌈|U| / 2⌉` admits a bijection `e : U ≃ W` along the relation. -/
theorem unbiased_marriage_theorem {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {adj : U → W → Prop} [DecidableRel adj]
    (hcard : Fintype.card U = Fintype.card W)
    (hU : ∀ S : Finset U, S.card ≤ (Fintype.card U + 1) / 2 →
      S.card ≤ (S.biUnion fun u ↦ Finset.univ.filter (adj u)).card)
    (hW : ∀ T : Finset W, T.card ≤ (Fintype.card W + 1) / 2 →
      T.card ≤ (T.biUnion fun w ↦ Finset.univ.filter fun u ↦ adj u w).card) :
    ∃ e : U ≃ W, ∀ u, adj u (e u) :=
  SimpleGraph.exists_equiv_of_hall_half hcard hU hW

private lemma card_edges_eq_sum_lineDeg {P L : Type*} [Membership P L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] (S : Finset P) (T : Finset L) :
    ((S ×ˢ T).filter fun x ↦ x.1 ∈ x.2).card =
      ∑ l ∈ T, (S.filter (· ∈ l)).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.card_filter]

private lemma card_edges_eq_sum_pointDeg {P L : Type*} [Membership P L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] (S : Finset P) (T : Finset L) :
    ((S ×ˢ T).filter fun x ↦ x.1 ∈ x.2).card =
      ∑ p ∈ S, (T.filter (p ∈ ·)).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.card_filter]

private lemma sum_lineDeg_mul_pred_le {P L : Type*} [Membership P L] [Finite L]
    {lam : ℕ} (hpair : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → pairLineCount L p₁ p₂ ≤ lam)
    (S : Finset P) (T : Finset L) [∀ p : P, ∀ l : L, Decidable (p ∈ l)] :
    ∑ l ∈ T, (S.filter (· ∈ l)).card * ((S.filter (· ∈ l)).card - 1) ≤
      lam * S.card * (S.card - 1) := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have hdouble :
      ∑ l ∈ T, (S.filter (· ∈ l)).card * ((S.filter (· ∈ l)).card - 1) =
        ∑ p₁ ∈ S, ∑ p₂ ∈ S.erase p₁, (T.filter fun l ↦ p₁ ∈ l ∧ p₂ ∈ l).card := by
    have hL : ∀ l ∈ T,
        (S.filter (· ∈ l)).card * ((S.filter (· ∈ l)).card - 1) =
          ∑ p₁ ∈ S, ∑ p₂ ∈ S.erase p₁, if p₁ ∈ l ∧ p₂ ∈ l then 1 else 0 := fun l _ ↦ by
      have h1 : ∑ p₁ ∈ S, ∑ p₂ ∈ S.erase p₁, (if p₁ ∈ l ∧ p₂ ∈ l then 1 else 0) =
          ∑ p₁ ∈ S.filter (· ∈ l), ((S.erase p₁).filter (· ∈ l)).card := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
        by_cases hp₁ : p₁ ∈ l
        · simp only [hp₁, true_and, ↓reduceIte, Finset.card_filter]
        · simp only [hp₁, false_and, ↓reduceIte, Finset.sum_const_zero]
      rw [h1]
      have hfib : ∀ p₁ ∈ S.filter (· ∈ l),
          ((S.erase p₁).filter (· ∈ l)).card = (S.filter (· ∈ l)).card - 1 := fun p₁ hp₁ ↦ by
        rw [Finset.filter_erase, Finset.card_erase_of_mem hp₁]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [Finset.card_filter]
  rw [hdouble]
  calc ∑ p₁ ∈ S, ∑ p₂ ∈ S.erase p₁, (T.filter fun l ↦ p₁ ∈ l ∧ p₂ ∈ l).card
      ≤ ∑ p₁ ∈ S, ∑ _p₂ ∈ S.erase p₁, lam := by
        refine Finset.sum_le_sum fun p₁ _ ↦ Finset.sum_le_sum fun p₂ hp₂ ↦ ?_
        have hne : p₁ ≠ p₂ := (Finset.mem_erase.mp hp₂).1.symm
        have hsub : (T.filter fun l ↦ p₁ ∈ l ∧ p₂ ∈ l).card ≤
            (Finset.univ.filter fun l : L ↦ p₁ ∈ l ∧ p₂ ∈ l).card :=
          Finset.card_le_card fun l hl ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
            exact hl.2
        have hplc : (Finset.univ.filter fun l : L ↦ p₁ ∈ l ∧ p₂ ∈ l).card =
            pairLineCount L p₁ p₂ := by
          rw [pairLineCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact hsub.trans (hplc.le.trans (hpair hne))
    _ = ∑ p₁ ∈ S, (S.card - 1) * lam := by
        refine Finset.sum_congr rfl fun p₁ hp₁ ↦ ?_
        rw [Finset.sum_const, Finset.card_erase_of_mem hp₁, smul_eq_mul]
    _ = S.card * ((S.card - 1) * lam) := by rw [Finset.sum_const, smul_eq_mul]
    _ = lam * S.card * (S.card - 1) := by ring

/-- Kővári–Sós–Turán edge bound: if every pair of distinct points in `(P, L)` lies on at most
`lam` blocks (`1 ≤ lam`), then for any nonempty point set `S` and block set `T`, the number of
incidences between `S` and `T` is at most `√lam * (|S| - 1) * √|T| + |T|`. -/
theorem card_edges_between_le_kst {P L : Type*} [Membership P L] [Finite L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] {lam : ℕ} (hlam : 1 ≤ lam)
    (hpair : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → pairLineCount L p₁ p₂ ≤ lam)
    {S : Finset P} (hS : S.Nonempty) (T : Finset L) :
    (((S ×ˢ T).filter fun x ↦ x.1 ∈ x.2).card : ℝ) ≤
      Real.sqrt (lam : ℝ) * ((S.card : ℝ) - 1) * Real.sqrt (T.card : ℝ) + (T.card : ℝ) := by
  classical
  set e : ℕ := ((S ×ˢ T).filter fun x ↦ x.1 ∈ x.2).card
  set s : ℕ := S.card
  set t : ℕ := T.card
  have hs1 : 1 ≤ s := Finset.one_le_card.mpr hS
  have he_sum : e = ∑ l ∈ T, (S.filter (· ∈ l)).card := card_edges_eq_sum_lineDeg S T
  by_cases hs : s ≤ 1
  · have het : e ≤ t := by
      rw [he_sum]
      calc ∑ l ∈ T, (S.filter (· ∈ l)).card
          ≤ ∑ _l ∈ T, 1 := Finset.sum_le_sum fun l _ ↦
            (Finset.card_filter_le S (· ∈ l)).trans hs
        _ = t := by simp [t]
    have hs_eq1 : s = 1 := by omega
    have h1 : (e : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr het
    simp only [hs_eq1, Nat.cast_one, sub_self, mul_zero, zero_mul, zero_add]
    exact h1
  · push Not at hs
    by_cases ht0 : t = 0
    · have hT0 : T = ∅ := Finset.card_eq_zero.mp ht0
      have he0 : e = 0 := by simp [e, hT0]
      simp [he0, ht0]
    · by_cases htle : t ≤ lam
      · have he_triv : e ≤ s * t := by
          rw [he_sum]
          calc ∑ l ∈ T, (S.filter (· ∈ l)).card
              ≤ ∑ _l ∈ T, s := Finset.sum_le_sum fun l _ ↦ Finset.card_filter_le S (· ∈ l)
            _ = t * s := by rw [Finset.sum_const, smul_eq_mul]
            _ = s * t := Nat.mul_comm t s
        have hsqrt_ge : (t : ℝ) ≤ Real.sqrt (lam : ℝ) * Real.sqrt (t : ℝ) := by
          have ht_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
          have hle_r : (t : ℝ) ≤ (lam : ℝ) := Nat.cast_le.mpr htle
          calc (t : ℝ) = Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) :=
                (Real.mul_self_sqrt ht_nonneg).symm
            _ ≤ Real.sqrt (lam : ℝ) * Real.sqrt (t : ℝ) :=
                mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle_r) (Real.sqrt_nonneg _)
        have hs1_r : (0 : ℝ) ≤ (s : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
          linarith
        have he_r : (e : ℝ) ≤ (s : ℝ) * (t : ℝ) := by exact_mod_cast he_triv
        nlinarith
      · push Not at htle
        have hcs_nat : e ^ 2 ≤ t * ∑ l ∈ T, (S.filter (· ∈ l)).card ^ 2 := by
          rw [he_sum]
          exact sq_sum_le_card_mul_sum_sq (s := T) (f := fun l ↦ (S.filter (· ∈ l)).card)
        have hdeg_split :
            ∑ l ∈ T, (S.filter (· ∈ l)).card ^ 2 =
              (∑ l ∈ T, (S.filter (· ∈ l)).card * ((S.filter (· ∈ l)).card - 1)) + e := by
          rw [he_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          set d := (S.filter (· ∈ l)).card
          rcases Nat.eq_zero_or_pos d with hd | hd
          · simp [hd]
          · have : d * (d - 1) + d = d * ((d - 1) + 1) := by ring
            rw [this, Nat.sub_add_cancel hd, sq]
        have hpair_sum := sum_lineDeg_mul_pred_le hpair S T
        have hquad_nat : e ^ 2 ≤ t * (lam * s * (s - 1) + e) :=
          hcs_nat.trans (Nat.mul_le_mul_left t (hdeg_split ▸ Nat.add_le_add_right hpair_sum e))
        have hquad : (e : ℝ) ^ 2 - (t : ℝ) * (e : ℝ) ≤
            (lam : ℝ) * (s : ℝ) * ((s : ℝ) - 1) * (t : ℝ) := by
          have hq_r : ((e ^ 2 : ℕ) : ℝ) ≤ ((t * (lam * s * (s - 1) + e) : ℕ) : ℝ) :=
            Nat.cast_le.mpr hquad_nat
          push_cast [Nat.cast_sub hs1] at hq_r
          linarith
        set R : ℝ := Real.sqrt (lam : ℝ) * ((s : ℝ) - 1) * Real.sqrt (t : ℝ) + (t : ℝ)
        by_cases het : (e : ℝ) ≤ (t : ℝ)
        · have hnonneg : 0 ≤ Real.sqrt (lam : ℝ) * ((s : ℝ) - 1) * Real.sqrt (t : ℝ) := by
            have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
            have : (0 : ℝ) ≤ (s : ℝ) - 1 := by linarith
            positivity
          linarith
        · push Not at het
          have hlam_le_sqrt : (lam : ℝ) ≤ Real.sqrt (lam : ℝ) * Real.sqrt (t : ℝ) := by
            have hlam_nonneg : (0 : ℝ) ≤ (lam : ℝ) := Nat.cast_nonneg lam
            have hle_r : (lam : ℝ) ≤ (t : ℝ) := by exact_mod_cast htle.le
            calc (lam : ℝ) = Real.sqrt (lam : ℝ) * Real.sqrt (lam : ℝ) :=
                  (Real.mul_self_sqrt hlam_nonneg).symm
              _ ≤ Real.sqrt (lam : ℝ) * Real.sqrt (t : ℝ) :=
                  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle_r) (Real.sqrt_nonneg _)
          have hsq_lam : Real.sqrt (lam : ℝ) ^ 2 = (lam : ℝ) :=
            Real.sq_sqrt (Nat.cast_nonneg lam)
          have hsq_t : Real.sqrt (t : ℝ) ^ 2 = (t : ℝ) :=
            Real.sq_sqrt (Nat.cast_nonneg t)
          have h2R_sq : (2 * R - (t : ℝ)) ^ 2 =
              4 * (lam : ℝ) * ((s : ℝ) - 1) ^ 2 * (t : ℝ) +
                4 * (t : ℝ) * ((s : ℝ) - 1) * (Real.sqrt (lam : ℝ) * Real.sqrt (t : ℝ)) +
                (t : ℝ) ^ 2 := by
            have h1 : 2 * R - (t : ℝ) =
                2 * Real.sqrt (lam : ℝ) * ((s : ℝ) - 1) * Real.sqrt (t : ℝ) + (t : ℝ) := by
              dsimp [R]; ring
            rw [h1]
            have h2 :
                (2 * Real.sqrt (lam : ℝ) * ((s : ℝ) - 1) * Real.sqrt (t : ℝ) + (t : ℝ)) ^ 2 =
                  4 * Real.sqrt (lam : ℝ) ^ 2 * ((s : ℝ) - 1) ^ 2 * Real.sqrt (t : ℝ) ^ 2 +
                    4 * (t : ℝ) * ((s : ℝ) - 1) * (Real.sqrt (lam : ℝ) * Real.sqrt (t : ℝ)) +
                    (t : ℝ) ^ 2 := by ring
            rw [h2, hsq_lam, hsq_t]
          have hdiff_nonneg : 0 ≤ (2 * R - (t : ℝ)) ^ 2 - (2 * (e : ℝ) - (t : ℝ)) ^ 2 := by
            have h2e_le : (2 * (e : ℝ) - (t : ℝ)) ^ 2 ≤
                4 * (lam : ℝ) * (s : ℝ) * ((s : ℝ) - 1) * (t : ℝ) + (t : ℝ) ^ 2 := by nlinarith
            have hs_sub_nonneg : (0 : ℝ) ≤ (s : ℝ) - 1 := by
              have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
              linarith
            have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
            have hgap : 4 * (lam : ℝ) * (s : ℝ) * ((s : ℝ) - 1) * (t : ℝ) + (t : ℝ) ^ 2 ≤
                (2 * R - (t : ℝ)) ^ 2 := by
              rw [h2R_sq]
              have hprod : 0 ≤ 4 * ((s : ℝ) - 1) * (t : ℝ) *
                  (Real.sqrt (lam : ℝ) * Real.sqrt (t : ℝ) - (lam : ℝ)) :=
                mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs_sub_nonneg) ht_nonneg)
                  (sub_nonneg.mpr hlam_le_sqrt)
              linarith
            linarith
          have h2R_nonneg : 0 ≤ 2 * R - (t : ℝ) := by
            have hs_sub_nonneg : (0 : ℝ) ≤ (s : ℝ) - 1 := by
              have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
              linarith
            have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
            have : 0 ≤ Real.sqrt (lam : ℝ) * ((s : ℝ) - 1) * Real.sqrt (t : ℝ) := by positivity
            dsimp [R]; linarith
          nlinarith

/-- On the complement of the cyclic Fano plane `(ZMod 7, Configuration.FanoComplLine)`, a
symmetric `(7, 4, 2)`-design (`lam = 2 ≥ 1`), the unguarded Kővári–Sós–Turán inequality with
real subtraction `(|S| : ℝ) - 1` fails at `S = ∅` and `T = {⟨0⟩}` since `0 > 1 - √2`. -/
theorem card_edges_between_le_kst_false_at_empty :
    (∀ {p₁ p₂ : ZMod 7}, p₁ ≠ p₂ → pairLineCount FanoComplLine p₁ p₂ ≤ 2) ∧
      ¬ ((((∅ : Finset (ZMod 7)) ×ˢ ({⟨0⟩} : Finset FanoComplLine)).filter
          fun x ↦ x.1 ∈ x.2).card : ℝ) ≤
        Real.sqrt (2 : ℝ) * (((∅ : Finset (ZMod 7)).card : ℝ) - 1) *
          Real.sqrt (({⟨0⟩} : Finset FanoComplLine).card : ℝ) +
          (({⟨0⟩} : Finset FanoComplLine).card : ℝ) := by
  refine ⟨fun hne ↦ ?_, ?_⟩
  · exact (IsPairwiseBalanced.pairLineCount_eq (P := ZMod 7) (L := FanoComplLine)
      (m := 2) hne).le
  · norm_num

end UnbiasedMarriageAndKST

/-! ### Kővári–Sós–Turán Hall criteria and small-set neighborhood bounds -/

section HallCriteria

private lemma card_blocks_through_point_eq_k {P L : Type*} [Membership P L] [Fintype L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] {v k lam : ℕ} [IsSymmetricIncidenceType P L v k lam]
    (p : P) : (Finset.univ.filter fun l : L ↦ p ∈ l).card = k := by
  have ht : IsTactical P L k k := IsIncidenceType.isTactical (v := v) (b := v) (lam := lam)
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← lineCount]
  exact ht.lineCount_eq p

private lemma card_le_card_neighborBlocks_of_kst_sis {P L : Type*} [Membership P L]
    [Fintype L] [DecidableEq L] {v k lam : ℕ} [IsSymmetricIncidenceType P L v k lam]
    {X : Finset P} {Y : Finset L} (hXY_card : X.card = Y.card)
    {S : Finset P} (hS_pos : 0 < S.card)
    (hkst : Real.sqrt ((lam : ℝ) * ((S.card : ℝ) + (X.card : ℝ))) ≤
      (k : ℝ) - 1 - (X.card : ℝ) / (S.card : ℝ)) :
    S.card ≤ ((blocksIntersecting L S) \ Y).card := by
  classical
  set T : Finset L := blocksIntersecting L S
  by_cases hT : S.card + X.card ≤ T.card
  · have hsub : T.card - Y.card ≤ (T \ Y).card := by
      have h1 : T.card ≤ (T \ Y).card + Y.card := by
        calc T.card = (T \ Y).card + (T ∩ Y).card := (Finset.card_sdiff_add_card_inter T Y).symm
          _ ≤ (T \ Y).card + Y.card :=
            Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _
      omega
    omega
  · push Not at hT
    exfalso
    have hlam : 1 ≤ lam :=
      IsIncidenceType.lam_pos (P := P) (L := L) (v := v) (b := v) (k := k) (r := k)
    have hpair : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → pairLineCount L p₁ p₂ ≤ lam :=
      fun hne ↦ IsIncidenceType.pairLineCount_le (v := v) (b := v) (k := k) (r := k) hne
    have hedge_eq : ((S ×ˢ T).filter fun x ↦ x.1 ∈ x.2).card = k * S.card := by
      rw [card_edges_eq_sum_pointDeg S T]
      have hfib : ∀ p ∈ S, (T.filter (p ∈ ·)).card = k := fun p hp ↦ by
        have heq : T.filter (p ∈ ·) = Finset.univ.filter (p ∈ ·) := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp, T,
            mem_blocksIntersecting]
          exact fun hpl ↦ ⟨p, hp, hpl⟩
        rw [heq, card_blocks_through_point_eq_k (v := v) (k := k) (lam := lam) p]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    have hkst_bound := card_edges_between_le_kst hlam hpair (Finset.card_pos.mp hS_pos) T
    rw [hedge_eq, Nat.cast_mul] at hkst_bound
    have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos
    have hS_sub_lt : (S.card : ℝ) - 1 < (S.card : ℝ) := by linarith
    have hT_lt : (T.card : ℝ) < (S.card : ℝ) + (X.card : ℝ) := by exact_mod_cast hT
    have hsqrt_T_le : Real.sqrt (T.card : ℝ) ≤ Real.sqrt ((S.card : ℝ) + (X.card : ℝ)) :=
      Real.sqrt_le_sqrt hT_lt.le
    have hterm1 : Real.sqrt (lam : ℝ) * ((S.card : ℝ) - 1) * Real.sqrt (T.card : ℝ) ≤
        Real.sqrt (lam : ℝ) * (S.card : ℝ) * Real.sqrt ((S.card : ℝ) + (X.card : ℝ)) := by
      have h1 : Real.sqrt (lam : ℝ) * ((S.card : ℝ) - 1) ≤
          Real.sqrt (lam : ℝ) * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_left hS_sub_lt.le (Real.sqrt_nonneg _)
      have h2 : 0 ≤ Real.sqrt (lam : ℝ) * (S.card : ℝ) := by positivity
      calc Real.sqrt (lam : ℝ) * ((S.card : ℝ) - 1) * Real.sqrt (T.card : ℝ)
          ≤ Real.sqrt (lam : ℝ) * (S.card : ℝ) * Real.sqrt (T.card : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (lam : ℝ) * (S.card : ℝ) * Real.sqrt ((S.card : ℝ) + (X.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_T_le h2
    have hstrict : (k : ℝ) * (S.card : ℝ) <
        Real.sqrt (lam : ℝ) * (S.card : ℝ) * Real.sqrt ((S.card : ℝ) + (X.card : ℝ)) +
          ((S.card : ℝ) + (X.card : ℝ)) := by linarith
    have hdiv : (k : ℝ) <
        Real.sqrt ((lam : ℝ) * ((S.card : ℝ) + (X.card : ℝ))) + 1 +
          (X.card : ℝ) / (S.card : ℝ) := by
      have hmul : Real.sqrt ((lam : ℝ) * ((S.card : ℝ) + (X.card : ℝ))) =
          Real.sqrt (lam : ℝ) * Real.sqrt ((S.card : ℝ) + (X.card : ℝ)) :=
        Real.sqrt_mul (Nat.cast_nonneg lam) _
      rw [hmul]
      have hlt' : (k : ℝ) * (S.card : ℝ) <
          (Real.sqrt (lam : ℝ) * Real.sqrt ((S.card : ℝ) + (X.card : ℝ)) + 1 +
            (X.card : ℝ) / (S.card : ℝ)) * (S.card : ℝ) := by
        have : (Real.sqrt (lam : ℝ) * Real.sqrt ((S.card : ℝ) + (X.card : ℝ)) + 1 +
            (X.card : ℝ) / (S.card : ℝ)) * (S.card : ℝ) =
            Real.sqrt (lam : ℝ) * (S.card : ℝ) * Real.sqrt ((S.card : ℝ) + (X.card : ℝ)) +
              ((S.card : ℝ) + (X.card : ℝ)) := by
          field_simp [hS_pos_r.ne']
          ring
        linarith
      exact lt_of_mul_lt_mul_right hlt' hS_pos_r.le
    linarith

/-- Hall condition for large point sets in a symmetric incidence structure of type `(v, k, lam)`:
if `2 ≤ k` and `|X| ≤ |S| ≤ (k - 2)^2 / lam - |X|`, then `|S| ≤ |(blocksIntersecting L S) \ Y|`. -/
theorem card_le_card_neighborBlocks_of_large {P L : Type*} [Membership P L]
    [Fintype L] [DecidableEq L] {v k lam : ℕ} [IsSymmetricIncidenceType P L v k lam]
    (hk : 2 ≤ k) {X : Finset P} {Y : Finset L} (hXY : X.card = Y.card)
    {S : Finset P} (hS_ge : (X.card : ℝ) ≤ (S.card : ℝ))
    (hS_le : (S.card : ℝ) ≤ ((k : ℝ) - 2) ^ 2 / (lam : ℝ) - (X.card : ℝ)) :
    S.card ≤ ((blocksIntersecting L S) \ Y).card := by
  rcases Nat.eq_zero_or_pos S.card with h0 | hS_pos
  · simp [h0]
  · refine card_le_card_neighborBlocks_of_kst_sis (v := v) (k := k) (lam := lam) hXY hS_pos ?_
    have hlam : 1 ≤ lam :=
      IsIncidenceType.lam_pos (P := P) (L := L) (v := v) (b := v) (k := k) (r := k)
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr (by omega)
    have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos
    have hdiv_le : (X.card : ℝ) / (S.card : ℝ) ≤ 1 := (div_le_one hS_pos_r).mpr hS_ge
    have hk2_nonneg : (0 : ℝ) ≤ (k : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hprod : (lam : ℝ) * ((S.card : ℝ) + (X.card : ℝ)) ≤ ((k : ℝ) - 2) ^ 2 := by
      have h1 : (S.card : ℝ) + (X.card : ℝ) ≤ ((k : ℝ) - 2) ^ 2 / (lam : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hlam_pos.le
      rwa [mul_div_cancel₀ _ hlam_pos.ne'] at h2
    calc Real.sqrt ((lam : ℝ) * ((S.card : ℝ) + (X.card : ℝ)))
        ≤ Real.sqrt (((k : ℝ) - 2) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = (k : ℝ) - 2 := Real.sqrt_sq hk2_nonneg
      _ ≤ (k : ℝ) - 1 - (X.card : ℝ) / (S.card : ℝ) := by linarith

/-- Hall condition for medium point sets in a symmetric incidence structure of type `(v, k, lam)`:
if `100 ≤ k`, `|X| ≤ k^2 / (10 * lam)`, and `2 * |X| / k ≤ |S| ≤ |X|`, then
`|S| ≤ |(blocksIntersecting L S) \ Y|`. -/
theorem card_le_card_neighborBlocks_of_medium {P L : Type*} [Membership P L]
    [Fintype L] [DecidableEq L] {v k lam : ℕ} [IsSymmetricIncidenceType P L v k lam]
    (hk : 100 ≤ k) {X : Finset P} {Y : Finset L} (hXY : X.card = Y.card)
    (hX : (X.card : ℝ) ≤ (k : ℝ) ^ 2 / (10 * (lam : ℝ)))
    {S : Finset P} (hS_ge : 2 * (X.card : ℝ) / (k : ℝ) ≤ (S.card : ℝ))
    (hS_le : (S.card : ℝ) ≤ (X.card : ℝ)) :
    S.card ≤ ((blocksIntersecting L S) \ Y).card := by
  rcases Nat.eq_zero_or_pos S.card with h0 | hS_pos
  · simp [h0]
  · refine card_le_card_neighborBlocks_of_kst_sis (v := v) (k := k) (lam := lam) hXY hS_pos ?_
    have hlam : 1 ≤ lam :=
      IsIncidenceType.lam_pos (P := P) (L := L) (v := v) (b := v) (k := k) (r := k)
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_r : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos
    have hdiv_le : (X.card : ℝ) / (S.card : ℝ) ≤ (k : ℝ) / 2 := by
      rw [div_le_div_iff₀ hS_pos_r (by norm_num : (0 : ℝ) < 2)]
      have h1 := mul_le_mul_of_nonneg_right hS_ge hk_pos.le
      rw [div_mul_cancel₀ _ hk_pos.ne'] at h1
      linarith
    have hrhs_ge : (k : ℝ) / 2 - 1 ≤ (k : ℝ) - 1 - (X.card : ℝ) / (S.card : ℝ) := by linarith
    have hhalf_nonneg : (0 : ℝ) ≤ (k : ℝ) / 2 - 1 := by linarith
    have hlam_X : (lam : ℝ) * (X.card : ℝ) ≤ (k : ℝ) ^ 2 / 10 := by
      have h1 := mul_le_mul_of_nonneg_left hX hlam_pos.le
      have h2 : (lam : ℝ) * ((k : ℝ) ^ 2 / (10 * (lam : ℝ))) = (k : ℝ) ^ 2 / 10 := by
        field_simp [hlam_pos.ne']
      linarith
    have hprod : (lam : ℝ) * ((S.card : ℝ) + (X.card : ℝ)) ≤ ((k : ℝ) / 2 - 1) ^ 2 := by
      have h1 : (lam : ℝ) * ((S.card : ℝ) + (X.card : ℝ)) ≤ 2 * ((lam : ℝ) * (X.card : ℝ)) := by
        nlinarith
      have h2 : (k : ℝ) ^ 2 / 5 ≤ ((k : ℝ) / 2 - 1) ^ 2 := by nlinarith
      linarith
    calc Real.sqrt ((lam : ℝ) * ((S.card : ℝ) + (X.card : ℝ)))
        ≤ Real.sqrt (((k : ℝ) / 2 - 1) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = (k : ℝ) / 2 - 1 := Real.sqrt_sq hhalf_nonneg
      _ ≤ (k : ℝ) - 1 - (X.card : ℝ) / (S.card : ℝ) := hrhs_ge

private lemma card_neighborBlocks_ge_of_min_degree {P L : Type*} [Membership P L]
    [Fintype L] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    {lam : ℕ} (hpair : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → pairLineCount L p₁ p₂ ≤ lam)
    {Y : Finset L} {S : Finset P} {d : ℝ}
    (hdeg : ∀ p ∈ S, d ≤ ((Finset.univ.filter fun l : L ↦ l ∉ Y ∧ p ∈ l).card : ℝ))
    {s : ℕ} (hs : s ≤ S.card) :
    d * (s : ℝ) - (lam : ℝ) * (s.choose 2 : ℝ) ≤ (((blocksIntersecting L S) \ Y).card : ℝ) := by
  classical
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hs
  set T' : Finset L := (blocksIntersecting L S') \ Y
  have hT'sub : T' ⊆ (blocksIntersecting L S) \ Y :=
    Finset.sdiff_subset_sdiff (blocksIntersecting_mono hS'sub) (Finset.Subset.refl Y)
  have hcard_mono : (T'.card : ℝ) ≤ (((blocksIntersecting L S) \ Y).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hT'sub)
  have hinc_exc :
      2 * (∑ l ∈ T', (S'.filter (· ∈ l)).card) ≤
        2 * T'.card + ∑ l ∈ T', (S'.filter (· ∈ l)).card * ((S'.filter (· ∈ l)).card - 1) := by
    have hpt : ∀ l ∈ T',
        2 * (S'.filter (· ∈ l)).card ≤
          2 + (S'.filter (· ∈ l)).card * ((S'.filter (· ∈ l)).card - 1) := fun l hl ↦ by
      have hl' := Finset.mem_sdiff.mp hl
      obtain ⟨p, hpS', hpl⟩ := mem_blocksIntersecting.mp hl'.1
      have hdpos : 1 ≤ (S'.filter (· ∈ l)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS', hpl⟩⟩
      generalize (S'.filter (· ∈ l)).card = m at hdpos ⊢
      rcases eq_or_lt_of_le hdpos with rfl | hm2
      · omega
      · obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
        have hsub : r + 2 - 1 = r + 1 := by omega
        rw [hsub]
        have hstep : 0 ≤ (r + 1) * r := Nat.zero_le _
        have hident : 2 * (r + 2) + (r + 1) * r = 2 + (r + 2) * (r + 1) := by ring
        omega
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm T'.card 2,
      ← Finset.mul_sum] at hsum
    exact hsum
  have hsum_deg :
      ∑ l ∈ T', (S'.filter (· ∈ l)).card =
        ∑ p ∈ S', (Finset.univ.filter fun l : L ↦ l ∉ Y ∧ p ∈ l).card := by
    rw [← card_edges_eq_sum_lineDeg S' T', card_edges_eq_sum_pointDeg]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    congr 1; ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, T', Finset.mem_sdiff,
      mem_blocksIntersecting]
    exact ⟨fun ⟨⟨_, hlY⟩, hpl⟩ ↦ ⟨hlY, hpl⟩, fun ⟨hlY, hpl⟩ ↦ ⟨⟨⟨p, hp, hpl⟩, hlY⟩, hpl⟩⟩
  have hpair_le := sum_lineDeg_mul_pred_le hpair S' T'
  rw [hS'card] at hpair_le
  have hchoose : 2 * s.choose 2 = s * (s - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
  have hdeg_sum : d * (s : ℝ) ≤
      ((∑ p ∈ S', (Finset.univ.filter fun l : L ↦ l ∉ Y ∧ p ∈ l).card : ℕ) : ℝ) := by
    push_cast
    calc d * (s : ℝ) = ∑ _p ∈ S', d := by
          rw [Finset.sum_const, hS'card, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ S', ((Finset.univ.filter fun l : L ↦ l ∉ Y ∧ p ∈ l).card : ℝ) :=
          Finset.sum_le_sum fun p hp ↦ hdeg p (hS'sub hp)
  have hnat_ineq :
      2 * (∑ p ∈ S', (Finset.univ.filter fun l : L ↦ l ∉ Y ∧ p ∈ l).card) ≤
        2 * T'.card + lam * (2 * s.choose 2) := by
    rw [← hsum_deg, hchoose]
    calc 2 * ∑ l ∈ T', (S'.filter (· ∈ l)).card
        ≤ 2 * T'.card + ∑ l ∈ T', (S'.filter (· ∈ l)).card * ((S'.filter (· ∈ l)).card - 1) :=
          hinc_exc
      _ ≤ 2 * T'.card + lam * s * (s - 1) := Nat.add_le_add_left hpair_le _
      _ = 2 * T'.card + lam * (s * (s - 1)) := by ring
  have hr_ineq :
      2 * ((∑ p ∈ S', (Finset.univ.filter fun l : L ↦ l ∉ Y ∧ p ∈ l).card : ℕ) : ℝ) ≤
        2 * (T'.card : ℝ) + (lam : ℝ) * (2 * (s.choose 2 : ℝ)) := by
    exact_mod_cast hnat_ineq
  linarith

private lemma point_deg_ge_of_symmetric_design {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    {k lam : ℕ} [IsBlockDesign P L k lam]
    (hP : 2 ≤ Fintype.card P) (hlam : 1 ≤ lam)
    {X : Finset P} {Y : Finset L} (hif : IsIncidenceFree P L (X : Set P) (Y : Set L))
    {p : P} (hp : p ∉ X) :
    (lam : ℝ) * (X.card : ℝ) / (k : ℝ) ≤
      ((Finset.univ.filter fun l : L ↦ l ∉ Y ∧ p ∈ l).card : ℝ) := by
  classical
  set Np : Finset L := Finset.univ.filter fun l : L ↦ l ∉ Y ∧ p ∈ l
  have hk_pos : 0 < k := by
    have := IsBlockDesign.two_le_of_two_le_card (P := P) (L := L) (k := k) (m := lam)
      (by rwa [Nat.card_eq_fintype_card]) hlam
    omega
  have hcount : lam * X.card ≤ k * Np.card := by
    have hleft : lam * X.card = ((X ×ˢ Np).filter fun x ↦ x.1 ∈ x.2).card := by
      rw [card_edges_eq_sum_pointDeg]
      have hfib : ∀ q ∈ X, (Np.filter (q ∈ ·)).card = lam := fun q hq ↦ by
        have hne : q ≠ p := fun h ↦ hp (h ▸ hq)
        have heq : Np.filter (q ∈ ·) = Finset.univ.filter fun l : L ↦ q ∈ l ∧ p ∈ l := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Np]
          refine ⟨fun ⟨⟨_, hpl⟩, hql⟩ ↦ ⟨hql, hpl⟩, fun ⟨hql, hpl⟩ ↦ ⟨⟨?_, hpl⟩, hql⟩⟩
          intro hlY
          exact hif q (Finset.mem_coe.mpr hq) l (Finset.mem_coe.mpr hlY) hql
        rw [heq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← pairLineCount_def]
        exact IsPairwiseBalanced.pairLineCount_eq hne
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    have hright : ((X ×ˢ Np).filter fun x ↦ x.1 ∈ x.2).card ≤ k * Np.card := by
      rw [card_edges_eq_sum_lineDeg]
      have hfib : ∀ l ∈ Np, (X.filter (· ∈ l)).card ≤ k := fun l _ ↦ by
        have hle : (X.filter (· ∈ l)).card ≤ (Finset.univ.filter fun q : P ↦ q ∈ l).card :=
          Finset.card_le_card fun q hq ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            exact hq.2
        have hpc : (Finset.univ.filter fun q : P ↦ q ∈ l).card = k := by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← pointCount]
          exact IsLineRegular.pointCount_eq l
        exact hle.trans hpc.le
      calc ∑ l ∈ Np, (X.filter (· ∈ l)).card
          ≤ ∑ _l ∈ Np, k := Finset.sum_le_sum hfib
        _ = Np.card * k := by rw [Finset.sum_const, smul_eq_mul]
        _ = k * Np.card := Nat.mul_comm _ _
    exact hleft.le.trans hright
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hcount_r : (lam : ℝ) * (X.card : ℝ) ≤ (k : ℝ) * (Np.card : ℝ) := by
    exact_mod_cast hcount
  exact (div_le_iff₀ hk_pos_r).mpr (by linarith)

/-- Small-set neighborhood lower bound in a finite `(k, lam)`-block design: for any
incidence-free pair `(X, Y)`, any `S ⊆ P \ X`, and any `s ≤ |S|`,
`lam * |X| * s / k - lam * s.choose 2 ≤ |(blocksIntersecting L S) \ Y|`. -/
theorem card_neighborBlocks_ge_of_small {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [DecidableEq L] {k lam : ℕ} [IsBlockDesign P L k lam]
    (hP : 2 ≤ Fintype.card P) (hlam : 1 ≤ lam)
    {X : Finset P} {Y : Finset L} (hif : IsIncidenceFree P L (X : Set P) (Y : Set L))
    {S : Finset P} (hSX : Disjoint S X) {s : ℕ} (hs : s ≤ S.card) :
    (lam : ℝ) * (X.card : ℝ) * (s : ℝ) / (k : ℝ) - (lam : ℝ) * (s.choose 2 : ℝ) ≤
      (((blocksIntersecting L S) \ Y).card : ℝ) := by
  classical
  have hpair : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → pairLineCount L p₁ p₂ ≤ lam :=
    fun hne ↦ le_of_eq (IsPairwiseBalanced.pairLineCount_eq hne)
  have hdeg : ∀ p ∈ S, (lam : ℝ) * (X.card : ℝ) / (k : ℝ) ≤
      ((Finset.univ.filter fun l : L ↦ l ∉ Y ∧ p ∈ l).card : ℝ) := fun p hp ↦
    point_deg_ge_of_symmetric_design hP hlam hif (Finset.disjoint_left.mp hSX hp)
  have h := card_neighborBlocks_ge_of_min_degree hpair hdeg hs
  rwa [div_mul_eq_mul_div] at h

end HallCriteria

/-! ### Perfect matchings and edge domination in symmetric designs -/

section SymmetricDesignMatching

private lemma card_points_ge_and_lt_of_nonempty_if {P L : Type*} [Membership P L]
    [Fintype P] {k : ℕ} [IsLineRegular P L k]
    {X : Finset P} {Y : Finset L} (hXY : IsEquinumerousIncidenceFree X Y) (hXpos : 0 < X.card) :
    k < Fintype.card P := by
  classical
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hXpos
  obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp (hXY.2 ▸ hXpos)
  have hPge_k : k ≤ Fintype.card P := by
    have hpc := IsLineRegular.pointCount_eq (P := P) (k := k) l₀
    rw [pointCount, Nat.card_eq_fintype_card] at hpc
    exact hpc ▸ Fintype.card_subtype_le _
  rcases lt_or_eq_of_le hPge_k with hlt | heq
  · exact hlt
  · exfalso
    have hpc := IsLineRegular.pointCount_eq (P := P) (k := k) l₀
    rw [pointCount, Nat.card_eq_fintype_card, heq, Fintype.card_subtype] at hpc
    have hall : Finset.univ.filter (· ∈ l₀) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hpc, Finset.card_univ])
    have hp₀l₀ : p₀ ∈ l₀ := (Finset.mem_filter.mp (hall ▸ Finset.mem_univ p₀)).2
    exact hXY.1 p₀ (Finset.mem_coe.mpr hp₀) l₀ (Finset.mem_coe.mpr hl₀) hp₀l₀

private lemma card_blocksIntersecting_mul_le_of_isBlockDesign {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] {k lam : ℕ} [IsBlockDesign P L k lam]
    (hcard : Fintype.card P = Fintype.card L) (hP : 2 ≤ Fintype.card P) (hlam : 1 ≤ lam)
    (X : Finset P) :
    k ^ 2 * X.card ≤ (blocksIntersecting L X).card * (k + (X.card - 1) * lam) := by
  classical
  have hsym : IsSymmetricConfig P L k :=
    IsBlockDesign.isSymmetricConfig_of_card_eq
      (by simpa only [Nat.card_eq_fintype_card] using hcard)
      (by rwa [Nat.card_eq_fintype_card]) hlam
  set T : Finset L := blocksIntersecting L X
  have hsum1 : ∑ l ∈ T, (X.filter (· ∈ l)).card = k * X.card := by
    rw [← card_edges_eq_sum_lineDeg X T, card_edges_eq_sum_pointDeg X T]
    have hfib : ∀ p ∈ X, (T.filter (p ∈ ·)).card = k := fun p hp ↦ by
      have heq : T.filter (p ∈ ·) = Finset.univ.filter (p ∈ ·) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp, T,
          mem_blocksIntersecting]
        exact fun hpl ↦ ⟨p, hp, hpl⟩
      rw [heq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← lineCount]
      exact hsym.lineCount_eq p
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hpair : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → pairLineCount L p₁ p₂ ≤ lam :=
    fun hne ↦ le_of_eq (IsPairwiseBalanced.pairLineCount_eq hne)
  have hsum2 : ∑ l ∈ T, (X.filter (· ∈ l)).card ^ 2 ≤
      X.card * (k + (X.card - 1) * lam) := by
    have hsplit :
        ∑ l ∈ T, (X.filter (· ∈ l)).card ^ 2 =
          (∑ l ∈ T, (X.filter (· ∈ l)).card * ((X.filter (· ∈ l)).card - 1)) +
            ∑ l ∈ T, (X.filter (· ∈ l)).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      set d := (X.filter (· ∈ l)).card
      rcases Nat.eq_zero_or_pos d with hd | hd
      · simp [hd]
      · have : d * (d - 1) + d = d * ((d - 1) + 1) := by ring
        rw [this, Nat.sub_add_cancel hd, sq]
    rw [hsplit, hsum1]
    have hle := sum_lineDeg_mul_pred_le hpair X T
    have heq : lam * X.card * (X.card - 1) + k * X.card =
        X.card * (k + (X.card - 1) * lam) := by ring
    omega
  have hcs := sq_sum_le_card_mul_sum_sq (s := T) (f := fun l ↦ (X.filter (· ∈ l)).card)
  rw [hsum1] at hcs
  have hmul : (k * X.card) ^ 2 ≤ T.card * (X.card * (k + (X.card - 1) * lam)) :=
    hcs.trans (Nat.mul_le_mul_left T.card hsum2)
  rcases Nat.eq_zero_or_pos X.card with h0 | hpos
  · simp [h0]
  · have hmul' : X.card * (k ^ 2 * X.card) ≤
        X.card * (T.card * (k + (X.card - 1) * lam)) := by
      calc X.card * (k ^ 2 * X.card) = (k * X.card) ^ 2 := by ring
        _ ≤ T.card * (X.card * (k + (X.card - 1) * lam)) := hmul
        _ = X.card * (T.card * (k + (X.card - 1) * lam)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul' hpos

private lemma card_le_sq_div_ten_lam_of_symmetric_design {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] {k lam : ℕ} [IsBlockDesign P L k lam]
    (hcard : Fintype.card P = Fintype.card L) (hlam : 1 ≤ lam) (hk : 100 ≤ k)
    {X : Finset P} {Y : Finset L} (hXY : IsEquinumerousIncidenceFree X Y) :
    (X.card : ℝ) ≤ (k : ℝ) ^ 2 / (10 * (lam : ℝ)) := by
  classical
  rcases Nat.eq_zero_or_pos X.card with h0 | hXpos
  · rw [h0, Nat.cast_zero]; positivity
  · have hk_lt_v : k < Fintype.card P := card_points_ge_and_lt_of_nonempty_if hXY hXpos
    have hP : 2 ≤ Fintype.card P := by omega
    have hparam : k * (k - 1) = (Fintype.card P - 1) * lam := by
      simpa only [Nat.card_eq_fintype_card] using
        IsBlockDesign.mul_pred_eq_card_pred_mul_of_card_eq (P := P) (L := L) (k := k) (m := lam)
          (by simpa only [Nat.card_eq_fintype_card] using hcard)
          (by rwa [Nat.card_eq_fintype_card]) hlam
    have hlam_lt_k : lam < k := by
      have h1 : lam * (k - 1) < (Fintype.card P - 1) * lam := by
        rw [mul_comm lam]; exact Nat.mul_lt_mul_of_pos_right (by omega) hlam
      rw [← hparam] at h1
      exact Nat.lt_of_mul_lt_mul_right h1
    have hbi :=
      card_blocksIntersecting_mul_le_of_isBlockDesign (k := k) (lam := lam) hcard hP hlam X
    have hsub := card_blocksIntersecting_le_sub_of_isIncidenceFree hXY.1
    rw [← hcard, ← hXY.2] at hsub
    have hmain_nat : k ^ 2 * X.card ≤ (Fintype.card P - X.card) * (k + (X.card - 1) * lam) :=
      hbi.trans (Nat.mul_le_mul_right _ hsub)
    have hX_le_v : X.card ≤ Fintype.card P := Finset.card_le_univ X
    have hmain_r : (k : ℝ) ^ 2 * (X.card : ℝ) ≤
        ((Fintype.card P : ℝ) - (X.card : ℝ)) *
          ((k : ℝ) + ((X.card : ℝ) - 1) * (lam : ℝ)) := by
      have hcast : ((k ^ 2 * X.card : ℕ) : ℝ) ≤
          (((Fintype.card P - X.card) * (k + (X.card - 1) * lam) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hmain_nat
      push_cast [Nat.cast_sub hX_le_v, Nat.cast_sub hXpos] at hcast
      exact hcast
    have hparam_r : (k : ℝ) * ((k : ℝ) - 1) = ((Fintype.card P : ℝ) - 1) * (lam : ℝ) := by
      have hcast : ((k * (k - 1) : ℕ) : ℝ) = (((Fintype.card P - 1) * lam : ℕ) : ℝ) :=
        congrArg Nat.cast hparam
      push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ Fintype.card P)]
        at hcast
      exact hcast
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr hlam
    have hlam_le_k : (lam : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hlam_lt_k.le
    have hk_r : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hv_lam : (Fintype.card P : ℝ) * (lam : ℝ) = (k : ℝ) ^ 2 - (k : ℝ) + (lam : ℝ) := by
      linarith
    have hquad :
        ((lam : ℝ) * (X.card : ℝ) + ((k : ℝ) - (lam : ℝ))) ^ 2 ≤
          (k : ℝ) ^ 2 * ((k : ℝ) - (lam : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hmain_r hlam_pos.le
      have h2 : (lam : ℝ) * ((Fintype.card P : ℝ) - (X.card : ℝ)) =
          (k : ℝ) ^ 2 - (k : ℝ) + (lam : ℝ) - (lam : ℝ) * (X.card : ℝ) := by linarith
      have h3 : (lam : ℝ) * ((Fintype.card P : ℝ) - (X.card : ℝ)) *
          ((k : ℝ) + ((X.card : ℝ) - 1) * (lam : ℝ)) =
          ((k : ℝ) ^ 2 - (k : ℝ) + (lam : ℝ) - (lam : ℝ) * (X.card : ℝ)) *
            ((k : ℝ) + ((X.card : ℝ) - 1) * (lam : ℝ)) := by rw [h2]
      have h4 : (lam : ℝ) * ((k : ℝ) ^ 2 * (X.card : ℝ)) ≤
          ((k : ℝ) ^ 2 - (k : ℝ) + (lam : ℝ) - (lam : ℝ) * (X.card : ℝ)) *
            ((k : ℝ) + ((X.card : ℝ) - 1) * (lam : ℝ)) := by
        calc (lam : ℝ) * ((k : ℝ) ^ 2 * (X.card : ℝ))
            ≤ (lam : ℝ) * (((Fintype.card P : ℝ) - (X.card : ℝ)) *
                ((k : ℝ) + ((X.card : ℝ) - 1) * (lam : ℝ))) := h1
          _ = (lam : ℝ) * ((Fintype.card P : ℝ) - (X.card : ℝ)) *
                ((k : ℝ) + ((X.card : ℝ) - 1) * (lam : ℝ)) := by ring
          _ = _ := h3
      have h5 : ((lam : ℝ) * (X.card : ℝ) + ((k : ℝ) - (lam : ℝ))) ^ 2 -
          (k : ℝ) ^ 2 * ((k : ℝ) - (lam : ℝ)) =
          (lam : ℝ) * ((k : ℝ) ^ 2 * (X.card : ℝ)) -
            ((k : ℝ) ^ 2 - (k : ℝ) + (lam : ℝ) - (lam : ℝ) * (X.card : ℝ)) *
              ((k : ℝ) + ((X.card : ℝ) - 1) * (lam : ℝ)) := by ring
      linarith
    have hsq_bound : ((lam : ℝ) * (X.card : ℝ)) ^ 2 ≤ ((k : ℝ) ^ 2 / 10) ^ 2 := by
      have hkl_nonneg : (0 : ℝ) ≤ (k : ℝ) - (lam : ℝ) := by linarith
      have hlamX_nonneg : (0 : ℝ) ≤ (lam : ℝ) * (X.card : ℝ) := by positivity
      have hstep1 : ((lam : ℝ) * (X.card : ℝ)) ^ 2 ≤
          ((lam : ℝ) * (X.card : ℝ) + ((k : ℝ) - (lam : ℝ))) ^ 2 := by nlinarith
      have hstep2 : (k : ℝ) ^ 2 * ((k : ℝ) - (lam : ℝ)) ≤ ((k : ℝ) ^ 2 / 10) ^ 2 := by
        have hk3 : (k : ℝ) ^ 2 * ((k : ℝ) - (lam : ℝ)) ≤ (k : ℝ) ^ 3 := by
          have : 0 ≤ (k : ℝ) ^ 2 * (lam : ℝ) := by positivity
          nlinarith
        have h100 : (k : ℝ) ^ 3 ≤ ((k : ℝ) ^ 2 / 10) ^ 2 := by
          have : ((k : ℝ) ^ 2 / 10) ^ 2 - (k : ℝ) ^ 3 =
              (k : ℝ) ^ 3 * ((k : ℝ) - 100) / 100 := by ring
          have hpos : 0 ≤ (k : ℝ) ^ 3 * ((k : ℝ) - 100) / 100 := by
            have hk100 : 0 ≤ (k : ℝ) - 100 := by linarith
            positivity
          linarith
        exact hk3.trans h100
      exact hstep1.trans (hquad.trans hstep2)
    have hlamX_le : (lam : ℝ) * (X.card : ℝ) ≤ (k : ℝ) ^ 2 / 10 := by
      have hlamX_nonneg : (0 : ℝ) ≤ (lam : ℝ) * (X.card : ℝ) := by positivity
      have hk2_nonneg : (0 : ℝ) ≤ (k : ℝ) ^ 2 / 10 := by positivity
      nlinarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 10 * (lam : ℝ))]
    linarith

private lemma half_compl_le_large_upper_of_sis {v k lam α : ℕ}
    (hlam : 1 ≤ lam) (hlam_le : lam ≤ k) (hk : 100 ≤ k)
    (hv : (v : ℝ) ≤ 9 / 5 * ((k : ℝ) ^ 2 / (lam : ℝ)))
    (hα : (α : ℝ) ≤ (k : ℝ) ^ 2 / (10 * (lam : ℝ))) :
    (((v - α + 1) / 2 : ℕ) : ℝ) ≤ ((k : ℝ) - 2) ^ 2 / (lam : ℝ) - (α : ℝ) := by
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr hlam
  have hlam_le_r : (lam : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hlam_le
  have hk_r : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdiv_le : (((v - α + 1) / 2 : ℕ) : ℝ) ≤ ((v - α + 1 : ℕ) : ℝ) / 2 := by
    have h2 : 2 * ((v - α + 1) / 2) ≤ v - α + 1 := Nat.mul_div_le (v - α + 1) 2
    have h2r : (2 : ℝ) * (((v - α + 1) / 2 : ℕ) : ℝ) ≤ ((v - α + 1 : ℕ) : ℝ) := by
      exact_mod_cast h2
    linarith
  have hα_lam : (α : ℝ) * (lam : ℝ) ≤ (k : ℝ) ^ 2 / 10 := by
    have h1 := mul_le_mul_of_nonneg_right hα hlam_pos.le
    have h2 : (k : ℝ) ^ 2 / (10 * (lam : ℝ)) * (lam : ℝ) = (k : ℝ) ^ 2 / 10 := by
      field_simp [hlam_pos.ne']
    linarith
  rcases le_or_gt α v with hle | hgt
  · have hsub_eq : ((v - α + 1 : ℕ) : ℝ) = (v : ℝ) - (α : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one]
    have hv_lam : (v : ℝ) * (lam : ℝ) ≤ 9 / 5 * (k : ℝ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hv hlam_pos.le
      have h2 : 9 / 5 * ((k : ℝ) ^ 2 / (lam : ℝ)) * (lam : ℝ) = 9 / 5 * (k : ℝ) ^ 2 := by
        field_simp [hlam_pos.ne']
      linarith
    have hkey : ((v : ℝ) - (α : ℝ) + 1) * (lam : ℝ) ≤
        2 * ((k : ℝ) - 2) ^ 2 - 2 * (α : ℝ) * (lam : ℝ) := by
      nlinarith
    have hgoal2 : ((v : ℝ) - (α : ℝ) + 1) / 2 ≤ ((k : ℝ) - 2) ^ 2 / (lam : ℝ) - (α : ℝ) := by
      rw [le_sub_iff_add_le, le_div_iff₀ hlam_pos]
      linarith
    linarith [hdiv_le, hsub_eq, hgoal2]
  · have h0 : (v - α + 1) / 2 = 0 := by
      have : v - α = 0 := Nat.sub_eq_zero_of_le hgt.le
      omega
    rw [h0, Nat.cast_zero, sub_nonneg, le_div_iff₀ hlam_pos]
    nlinarith

private lemma hall_half_side_of_symmetric_design {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [DecidableEq L] {k lam : ℕ} [IsBlockDesign P L k lam]
    (hcard : Fintype.card P = Fintype.card L) (hlam : 1 ≤ lam) (hk : 100 ≤ k)
    {X : Finset P} {Y : Finset L} (hXY : IsEquinumerousIncidenceFree X Y) (hXpos : 0 < X.card)
    {S : Finset P} (hSX : Disjoint S X)
    (hS_half : S.card ≤ (Fintype.card P - X.card + 1) / 2) :
    S.card ≤ ((blocksIntersecting L S) \ Y).card := by
  classical
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hXpos
  have hk_lt_v : k < Fintype.card P := card_points_ge_and_lt_of_nonempty_if hXY hXpos
  have hP : 2 ≤ Fintype.card P := by omega
  have hsis : IsSymmetricIncidenceType P L (Fintype.card P) k lam :=
    IsBlockDesign.isSymmetricIncidenceType hcard hP hlam
  have hparam : k * (k - 1) = (Fintype.card P - 1) * lam := by
    simpa only [Nat.card_eq_fintype_card] using
      IsBlockDesign.mul_pred_eq_card_pred_mul_of_card_eq (P := P) (L := L) (k := k) (m := lam)
        (by simpa only [Nat.card_eq_fintype_card] using hcard)
        (by rwa [Nat.card_eq_fintype_card]) hlam
  have hlam_le_k : lam ≤ k := by
    have h1 : (Fintype.card P - 1) * lam ≥ (k - 1) * lam := Nat.mul_le_mul_right lam (by omega)
    rw [← hparam, mul_comm (k - 1) lam] at h1
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have hv_le : (Fintype.card P : ℝ) ≤ 9 / 5 * ((k : ℝ) ^ 2 / (lam : ℝ)) := by
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr hlam
    have hparam_r : (k : ℝ) * ((k : ℝ) - 1) = ((Fintype.card P : ℝ) - 1) * (lam : ℝ) := by
      have hcast : ((k * (k - 1) : ℕ) : ℝ) = (((Fintype.card P - 1) * lam : ℕ) : ℝ) :=
        congrArg Nat.cast hparam
      push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ Fintype.card P)]
        at hcast
      exact hcast
    have hk_r : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlam_le_r : (lam : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hlam_le_k
    have hmul : (Fintype.card P : ℝ) * (lam : ℝ) ≤ 9 / 5 * (k : ℝ) ^ 2 := by nlinarith
    have : (Fintype.card P : ℝ) ≤ 9 / 5 * (k : ℝ) ^ 2 / (lam : ℝ) :=
      (le_div_iff₀ hlam_pos).mpr hmul
    linarith [mul_div_assoc (9 / 5 : ℝ) ((k : ℝ) ^ 2) (lam : ℝ)]
  have hα : (X.card : ℝ) ≤ (k : ℝ) ^ 2 / (10 * (lam : ℝ)) :=
    card_le_sq_div_ten_lam_of_symmetric_design hcard hlam hk hXY
  have hupper := half_compl_le_large_upper_of_sis hlam hlam_le_k hk hv_le hα
  have hS_upper : (S.card : ℝ) ≤ ((k : ℝ) - 2) ^ 2 / (lam : ℝ) - (X.card : ℝ) :=
    (Nat.cast_le.mpr hS_half).trans hupper
  by_cases hS_large : (X.card : ℝ) ≤ (S.card : ℝ)
  · exact card_le_card_neighborBlocks_of_large (v := Fintype.card P) (k := k) (lam := lam)
      (by omega) hXY.2 hS_large hS_upper
  · push Not at hS_large
    by_cases hS_med : 2 * (X.card : ℝ) / (k : ℝ) ≤ (S.card : ℝ)
    · exact card_le_card_neighborBlocks_of_medium (v := Fintype.card P) (k := k) (lam := lam)
        hk hXY.2 hα hS_med hS_large.le
    · push Not at hS_med
      rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
      · simp [hS0]
      · by_cases hlam2 : 2 ≤ lam
        · have hsm := card_neighborBlocks_ge_of_small (k := k) (lam := lam) hP hlam hXY.1 hSX
            (s := 1) hSpos
          have hchoose1 : (1 : ℕ).choose 2 = 0 := by decide
          rw [hchoose1, Nat.cast_zero, mul_zero, sub_zero, Nat.cast_one, mul_one] at hsm
          have hlam2_r : (2 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam2
          have hk_pos : (0 : ℝ) < (k : ℝ) := by
            have : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          have h2le : 2 * (X.card : ℝ) / (k : ℝ) ≤ (lam : ℝ) * (X.card : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hlam2_r (Nat.cast_nonneg _)) hk_pos.le
          have hreal : (S.card : ℝ) ≤ (((blocksIntersecting L S) \ Y).card : ℝ) :=
            hS_med.le.trans (h2le.trans hsm)
          exact Nat.cast_le.mp hreal
        · have hlam1 : lam = 1 := by omega
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hSpos) with hS1 | hS2
          · obtain ⟨p, hpS⟩ := Finset.card_pos.mp hSpos
            have hpX : p ∉ X := Finset.disjoint_left.mp hSX hpS
            have hne : p ≠ p₀ := fun h ↦ hpX (h ▸ hp₀)
            have hplc : pairLineCount L p p₀ = 1 := by
              rw [IsPairwiseBalanced.pairLineCount_eq (m := lam) hne, hlam1]
            obtain ⟨⟨l, hpl, hp₀l⟩, -⟩ :=
              Nat.card_eq_one_iff_exists.mp (pairLineCount_def L p p₀ ▸ hplc)
            have hlY : l ∉ Y := fun hlY ↦
              hXY.1 p₀ (Finset.mem_coe.mpr hp₀) l (Finset.mem_coe.mpr hlY) hp₀l
            have hmem : l ∈ (blocksIntersecting L S) \ Y :=
              Finset.mem_sdiff.mpr ⟨mem_blocksIntersecting.mpr ⟨p, hpS, hpl⟩, hlY⟩
            have hpos := Finset.card_pos.mpr ⟨l, hmem⟩
            omega
          · have hsm := card_neighborBlocks_ge_of_small (k := k) (lam := lam) hP hlam hXY.1 hSX
              (s := 2) hS2
            have hchoose2 : (2 : ℕ).choose 2 = 1 := by decide
            rw [hchoose2, hlam1, Nat.cast_one, one_mul, mul_one] at hsm
            have hlt_real : (S.card : ℝ) - 1 < (((blocksIntersecting L S) \ Y).card : ℝ) := by
              have hrew : (X.card : ℝ) * (2 : ℕ) / (k : ℝ) = 2 * (X.card : ℝ) / (k : ℝ) := by
                push_cast; ring
              linarith
            by_contra hlt_nat
            push Not at hlt_nat
            have hle_r : (((blocksIntersecting L S) \ Y).card : ℝ) ≤ (S.card : ℝ) - 1 := by
              have hle_n : ((blocksIntersecting L S) \ Y).card + 1 ≤ S.card := hlt_nat
              have hcast : ((((blocksIntersecting L S) \ Y).card + 1 : ℕ) : ℝ) ≤ (S.card : ℝ) :=
                Nat.cast_le.mpr hle_n
              push_cast at hcast
              linarith
            linarith

private lemma biUnion_compl_card_eq {P L : Type*} [Membership P L] [Fintype L]
    [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    (X : Finset P) (Y : Finset L) (S : Finset {p : P // p ∉ X}) :
    (S.biUnion fun u ↦ Finset.univ.filter fun v : {l : L // l ∉ Y} ↦ u.1 ∈ v.1).card =
      ((blocksIntersecting L (S.map (Function.Embedding.subtype _))) \ Y).card := by
  let f : {l : L // l ∉ Y} ↪ L := Function.Embedding.subtype _
  rw [← Finset.card_map f]
  congr 1; ext l
  simp only [Finset.mem_map, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right,
    Finset.mem_sdiff, mem_blocksIntersecting, f]
  constructor
  · rintro ⟨hlY, p, ⟨hpX, hpS⟩, hpl⟩
    exact ⟨⟨p, ⟨hpX, hpS⟩, hpl⟩, hlY⟩
  · rintro ⟨⟨p, ⟨hpX, hpS⟩, hpl⟩, hlY⟩
    exact ⟨hlY, p, ⟨hpX, hpS⟩, hpl⟩

/-- In any finite symmetric `(k, lam)`-block design with `1 ≤ lam` and `100 ≤ k`, for every
equinumerous incidence-free pair `(X, Y)` there is a perfect matching between `P \ X` and `L \ Y`
in the Levi incidence graph. -/
theorem exists_perfect_matching_compl_of_symmetric_design {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] {k lam : ℕ} [IsBlockDesign P L k lam]
    (hcard : Fintype.card P = Fintype.card L) (hlam : 1 ≤ lam) (hk : 100 ≤ k)
    {X : Finset P} {Y : Finset L} (hXY : IsEquinumerousIncidenceFree X Y) :
    ∃ e : {p : P // p ∉ X} ≃ {l : L // l ∉ Y}, ∀ p, p.1 ∈ (e p).1 := by
  classical
  rcases Nat.eq_zero_or_pos X.card with hX0 | hXpos
  · have hXe : X = ∅ := Finset.card_eq_zero.mp hX0
    have hYe : Y = ∅ := Finset.card_eq_zero.mp (hXY.2.symm.trans hX0)
    subst hXe; subst hYe
    rcases isEmpty_or_nonempty P with hP0 | hPne
    · have hL0 : IsEmpty L := by
        rw [← Fintype.card_eq_zero_iff, ← hcard, Fintype.card_eq_zero_iff]; exact hP0
      exact ⟨{ toFun := fun p ↦ isEmptyElim p.1, invFun := fun l ↦ isEmptyElim l.1,
               left_inv := fun p ↦ isEmptyElim p.1, right_inv := fun l ↦ isEmptyElim l.1 },
             fun p ↦ isEmptyElim p.1⟩
    · have hLne : Nonempty L := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos_iff.mpr hPne)
      obtain ⟨l₀⟩ := hLne
      have hPge_k : k ≤ Fintype.card P := by
        have hpc := IsLineRegular.pointCount_eq (P := P) (k := k) l₀
        rw [pointCount, Nat.card_eq_fintype_card] at hpc
        exact hpc ▸ Fintype.card_subtype_le _
      have hP : 2 ≤ Fintype.card P := by omega
      have hsym : IsSymmetricConfig P L k :=
        IsBlockDesign.isSymmetricConfig_of_card_eq
          (by simpa only [Nat.card_eq_fintype_card] using hcard)
          (by rwa [Nat.card_eq_fintype_card]) hlam
      obtain ⟨e₀, he₀⟩ := SimpleGraph.exists_equiv_of_regular_bipartite
        (adj := fun (p : P) (l : L) ↦ p ∈ l) (d := k) (by omega)
        (fun p ↦ by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← lineCount]
          exact hsym.lineCount_eq p)
        (fun l ↦ by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← pointCount]
          exact hsym.pointCount_eq l)
      refine ⟨{ toFun := fun p ↦ ⟨e₀ p.1, by simp⟩
                invFun := fun l ↦ ⟨e₀.symm l.1, by simp⟩
                left_inv := fun p ↦ Subtype.ext (e₀.symm_apply_apply p.1)
                right_inv := fun l ↦ Subtype.ext (e₀.apply_symm_apply l.1) },
              fun p ↦ he₀ p.1⟩
  · have hk_lt_v : k < Fintype.card P := card_points_ge_and_lt_of_nonempty_if hXY hXpos
    have hP : 2 ≤ Fintype.card P := by omega
    have hcardU : Fintype.card {p : P // p ∉ X} = Fintype.card P - X.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hcardW : Fintype.card {l : L // l ∉ Y} = Fintype.card L - Y.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hcardUW : Fintype.card {p : P // p ∉ X} = Fintype.card {l : L // l ∉ Y} := by
      rw [hcardU, hcardW, hcard, hXY.2]
    refine unbiased_marriage_theorem (adj := fun (p : {p : P // p ∉ X}) (l : {l : L // l ∉ Y}) ↦
        p.1 ∈ l.1) hcardUW ?_ ?_
    · intro S hS
      rw [biUnion_compl_card_eq X Y S]
      let S' : Finset P := S.map (Function.Embedding.subtype _)
      have hS'card : S'.card = S.card := Finset.card_map _
      have hS'disj : Disjoint S' X := Finset.disjoint_left.mpr fun p hpS' ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hpS'
        exact u.2
      rw [← hS'card]
      exact hall_half_side_of_symmetric_design hcard hlam hk hXY hXpos hS'disj
        (by rw [hS'card]; rwa [hcardU] at hS)
    · intro T hT
      have hdualDesign : IsBlockDesign (Dual L) (Dual P) k lam :=
        IsBlockDesign.dual_of_card_eq
          (by simpa only [Nat.card_eq_fintype_card] using hcard)
          (by rwa [Nat.card_eq_fintype_card])
          (by rwa [Nat.card_eq_fintype_card]) hlam
      let Yd : Finset (Dual L) := Y.map Dual.toDual.toEmbedding
      let Xd : Finset (Dual P) := X.map Dual.toDual.toEmbedding
      have hYdXd : IsEquinumerousIncidenceFree Yd Xd := by
        refine ⟨?_, by simp [Yd, Xd, hXY.2]⟩
        rw [Finset.coe_map, Finset.coe_map]
        exact hXY.1.dual
      let Td : Finset (Dual L) :=
        T.map ((Function.Embedding.subtype _).trans Dual.toDual.toEmbedding)
      have hTd_card : Td.card = T.card := Finset.card_map _
      have hTd_disj : Disjoint Td Yd := Finset.disjoint_left.mpr fun dl hdlT hdlY ↦ by
        obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hdlT
        obtain ⟨l, hlY, hle⟩ := Finset.mem_map.mp hdlY
        have : l = v.1 := Dual.toDual.injective hle
        exact v.2 (this ▸ hlY)
      have hdualCard : Fintype.card (Dual L) = Fintype.card (Dual P) := by
        simpa [Fintype.card_congr Dual.ofDual] using hcard.symm
      have hTd_half : Td.card ≤ (Fintype.card (Dual L) - Yd.card + 1) / 2 := by
        rw [hTd_card, Fintype.card_congr Dual.ofDual]
        simpa [Yd, hcardW] using hT
      have hhall_dual := hall_half_side_of_symmetric_design hdualCard hlam hk hYdXd
        (by simpa [Yd, hXY.2] using hXpos) hTd_disj hTd_half
      have hbi_eq :
          (T.biUnion fun w ↦ Finset.univ.filter fun u : {p : P // p ∉ X} ↦ u.1 ∈ w.1).card =
            ((blocksIntersecting (Dual P) Td) \ Xd).card := by
        let g : {p : P // p ∉ X} ↪ Dual P :=
          (Function.Embedding.subtype _).trans Dual.toDual.toEmbedding
        rw [← Finset.card_map g]
        congr 1; ext dp
        obtain ⟨p, rfl⟩ : ∃ p : P, Dual.toDual p = dp := ⟨Dual.ofDual dp, Dual.toDual_ofDual dp⟩
        simp only [Finset.mem_map, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.Embedding.trans_apply, Function.Embedding.coe_subtype,
          Equiv.coe_toEmbedding, Subtype.exists, Finset.mem_sdiff, mem_blocksIntersecting, g,
          Td, Xd]
        constructor
        · rintro ⟨p', hp'X, ⟨l, hlY, hlT, hp'l⟩, heq⟩
          obtain rfl : p' = p := Dual.toDual.injective heq
          refine ⟨⟨Dual.toDual l, ⟨l, hlY, hlT, rfl⟩, Dual.mem_toDual.mpr hp'l⟩, ?_⟩
          rintro ⟨q, hqX, hqp⟩
          exact hp'X (Dual.toDual.injective hqp ▸ hqX)
        · rintro ⟨⟨dl, ⟨l, hlY, hlT, rfl⟩, hmem⟩, hnotX⟩
          refine ⟨p, fun hpX ↦ hnotX ⟨p, hpX, rfl⟩, ⟨l, hlY, hlT, Dual.mem_toDual.mp hmem⟩, rfl⟩
      rw [hbi_eq, ← hTd_card]
      exact hhall_dual

/-- Kővári–Sós–Turán Hall criterion in a finite symmetric `(k, lam)`-block design with `1 ≤ lam`
and `100 ≤ k`: for any equinumerous incidence-free pair `(X, Y)` and any nonempty `S ⊆ P \ X`
satisfying `lam * (|S| + |X|) ≤ (k - 1 - |X| / |S|)^2`, we have
`|S| ≤ |(blocksIntersecting L S) \ Y|`. -/
theorem card_le_card_neighborBlocks_of_kst {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [DecidableEq L] {k lam : ℕ} [IsBlockDesign P L k lam]
    (hcard : Fintype.card P = Fintype.card L) (hlam : 1 ≤ lam) (hk : 100 ≤ k)
    {X : Finset P} {Y : Finset L} (hXY : IsEquinumerousIncidenceFree X Y)
    {S : Finset P} (hS : S.Nonempty) (hSX : Disjoint S X)
    (hkst : (lam : ℝ) * ((S.card : ℝ) + (X.card : ℝ)) ≤
      ((k : ℝ) - 1 - (X.card : ℝ) / (S.card : ℝ)) ^ 2) :
    S.card ≤ ((blocksIntersecting L S) \ Y).card := by
  classical
  have hSpos : 0 < S.card := Finset.card_pos.mpr hS
  by_cases hpos_rhs : (0 : ℝ) ≤ (k : ℝ) - 1 - (X.card : ℝ) / (S.card : ℝ)
  · obtain ⟨p₀, _⟩ := hS
    have hLne : Nonempty L :=
      Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos_iff.mpr ⟨p₀⟩)
    obtain ⟨l₀⟩ := hLne
    have hPge_k : k ≤ Fintype.card P := by
      have hpc := IsLineRegular.pointCount_eq (P := P) (k := k) l₀
      rw [pointCount, Nat.card_eq_fintype_card] at hpc
      exact hpc ▸ Fintype.card_subtype_le _
    have hP : 2 ≤ Fintype.card P := by omega
    have hsis : IsSymmetricIncidenceType P L (Fintype.card P) k lam :=
      IsBlockDesign.isSymmetricIncidenceType hcard hP hlam
    have hsqrt : Real.sqrt ((lam : ℝ) * ((S.card : ℝ) + (X.card : ℝ))) ≤
        (k : ℝ) - 1 - (X.card : ℝ) / (S.card : ℝ) := by
      calc Real.sqrt ((lam : ℝ) * ((S.card : ℝ) + (X.card : ℝ)))
          ≤ Real.sqrt (((k : ℝ) - 1 - (X.card : ℝ) / (S.card : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt hkst
        _ = (k : ℝ) - 1 - (X.card : ℝ) / (S.card : ℝ) := Real.sqrt_sq hpos_rhs
    exact card_le_card_neighborBlocks_of_kst_sis (v := Fintype.card P) (k := k) (lam := lam)
      hXY.2 hSpos hsqrt
  · obtain ⟨e, he⟩ := exists_perfect_matching_compl_of_symmetric_design hcard hlam hk hXY
    let g : {p : P // p ∈ S} → {l : L // l ∈ (blocksIntersecting L S) \ Y} := fun p ↦
      ⟨(e ⟨p.1, Finset.disjoint_left.mp hSX p.2⟩).1,
       Finset.mem_sdiff.mpr
         ⟨mem_blocksIntersecting.mpr ⟨p.1, p.2, he ⟨p.1, Finset.disjoint_left.mp hSX p.2⟩⟩,
          (e ⟨p.1, Finset.disjoint_left.mp hSX p.2⟩).2⟩⟩
    have hg_inj : Function.Injective g := fun a b hab ↦ by
      have h1 : (g a).1 = (g b).1 := congrArg Subtype.val hab
      have h2 : (⟨a.1, Finset.disjoint_left.mp hSX a.2⟩ : {p : P // p ∉ X}) =
          ⟨b.1, Finset.disjoint_left.mp hSX b.2⟩ := e.injective (Subtype.ext h1)
      exact Subtype.ext (congrArg (Subtype.val : {p : P // p ∉ X} → P) h2)
    have hle := Fintype.card_le_of_injective g hg_inj
    simpa only [Fintype.card_coe] using hle

private lemma card_sub_maxEquinumerousIncidenceFree_le_edgeDominationNumber {P L : Type*}
    [Membership P L] [Fintype P] [Fintype L] (hcard : Fintype.card P = Fintype.card L) :
    Fintype.card P - maxEquinumerousIncidenceFree P L ≤
      (leviGraph P L).edgeDominationNumber := by
  classical
  obtain ⟨Γ, hΓ, hΓcard⟩ := (leviGraph P L).exists_isEdgeDominatingSet_card_eq_edgeDominationNumber
  let covP : Finset P := Finset.univ.filter fun p : P ↦ ∃ e ∈ Γ, (Sum.inl p : P ⊕ L) ∈ e
  let covL : Finset L := Finset.univ.filter fun l : L ↦ ∃ e ∈ Γ, (Sum.inr l : P ⊕ L) ∈ e
  have hcovP_le : covP.card ≤ Γ.card := by
    have hsub : covP ⊆
        Γ.biUnion fun e ↦ Finset.univ.filter fun p : P ↦ (Sum.inl p : P ⊕ L) ∈ e := by
      intro p hp
      obtain ⟨e, heΓ, hpe⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_biUnion.mpr ⟨e, heΓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpe⟩⟩
    calc covP.card
        ≤ (Γ.biUnion fun e ↦ Finset.univ.filter fun p : P ↦ (Sum.inl p : P ⊕ L) ∈ e).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ e ∈ Γ, (Finset.univ.filter fun p : P ↦ (Sum.inl p : P ⊕ L) ∈ e).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ Γ, 1 := Finset.sum_le_sum fun e he ↦ by
          have hedge : e ∈ (leviGraph P L).edgeSet := hΓ.1 he
          induction e using Sym2.ind with | _ u v =>
          have huv : (leviGraph P L).Adj u v := hedge
          rcases u with p₁ | l₁ <;> rcases v with p₂ | l₂
          · exact False.elim huv
          · refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
              Sum.inl.injEq, reduceCtorEq, or_false] at ha hb
            exact ha.trans hb.symm
          · refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
              Sum.inl.injEq, reduceCtorEq, false_or] at ha hb
            exact ha.trans hb.symm
          · exact False.elim huv
      _ = Γ.card := by simp
  have hcovL_le : covL.card ≤ Γ.card := by
    have hsub : covL ⊆
        Γ.biUnion fun e ↦ Finset.univ.filter fun l : L ↦ (Sum.inr l : P ⊕ L) ∈ e := by
      intro l hl
      obtain ⟨e, heΓ, hle⟩ := (Finset.mem_filter.mp hl).2
      exact Finset.mem_biUnion.mpr ⟨e, heΓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩
    calc covL.card
        ≤ (Γ.biUnion fun e ↦ Finset.univ.filter fun l : L ↦ (Sum.inr l : P ⊕ L) ∈ e).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ e ∈ Γ, (Finset.univ.filter fun l : L ↦ (Sum.inr l : P ⊕ L) ∈ e).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ Γ, 1 := Finset.sum_le_sum fun e he ↦ by
          have hedge : e ∈ (leviGraph P L).edgeSet := hΓ.1 he
          induction e using Sym2.ind with | _ u v =>
          have huv : (leviGraph P L).Adj u v := hedge
          rcases u with p₁ | l₁ <;> rcases v with p₂ | l₂
          · exact False.elim huv
          · refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
              Sum.inr.injEq, reduceCtorEq, false_or] at ha hb
            exact ha.trans hb.symm
          · refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
              Sum.inr.injEq, reduceCtorEq, or_false] at ha hb
            exact ha.trans hb.symm
          · exact False.elim huv
      _ = Γ.card := by simp
  let X₀ : Finset P := covPᶜ
  let Y₀ : Finset L := covLᶜ
  have hif₀ : IsIncidenceFree P L (X₀ : Set P) (Y₀ : Set L) := by
    intro p hp l hl hpl
    have hadj : s(Sum.inl p, Sum.inr l) ∈ (leviGraph P L).edgeSet := hpl
    obtain ⟨e', he', v, hv1, hv2⟩ := hΓ.2 _ hadj
    rcases Sym2.mem_iff.mp hv1 with rfl | rfl
    · have hp_cov : p ∈ covP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', he', hv2⟩
      exact (Finset.mem_compl.mp (Finset.mem_coe.mp hp)) hp_cov
    · have hl_cov : l ∈ covL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', he', hv2⟩
      exact (Finset.mem_compl.mp (Finset.mem_coe.mp hl)) hl_cov
  have hX₀_ge : Fintype.card P - Γ.card ≤ X₀.card := by
    have : X₀.card + covP.card = Fintype.card P := by simp [X₀]
    omega
  have hY₀_ge : Fintype.card P - Γ.card ≤ Y₀.card := by
    have : Y₀.card + covL.card = Fintype.card L := by simp [Y₀]
    omega
  obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq hX₀_ge
  obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hY₀_ge
  have hXY : IsEquinumerousIncidenceFree X Y :=
    ⟨hif₀.mono (Finset.coe_subset.mpr hXsub) (Finset.coe_subset.mpr hYsub),
     hXcard.trans hYcard.symm⟩
  have hle_max : Fintype.card P - Γ.card ≤ maxEquinumerousIncidenceFree P L :=
    hXcard ▸ le_maxEquinumerousIncidenceFree hXY
  omega

private lemma edgeDominationNumber_le_card_sub_of_matching {P L : Type*} [Membership P L]
    [Fintype P] [Finite L] {X : Finset P} {Y : Finset L}
    (hif : IsIncidenceFree P L (X : Set P) (Y : Set L))
    (e : {p : P // p ∉ X} ≃ {l : L // l ∉ Y}) (he : ∀ p, p.1 ∈ (e p).1) :
    (leviGraph P L).edgeDominationNumber ≤ Fintype.card P - X.card := by
  classical
  have : Fintype L := Fintype.ofFinite L
  let S : Finset P := Xᶜ
  let T : Finset L := Yᶜ
  let eS : S ≃ {p : P // p ∉ X} :=
    { toFun := fun p ↦ ⟨p.1, Finset.mem_compl.mp p.2⟩
      invFun := fun p ↦ ⟨p.1, Finset.mem_compl.mpr p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eT : {l : L // l ∉ Y} ≃ T :=
    { toFun := fun l ↦ ⟨l.1, Finset.mem_compl.mpr l.2⟩
      invFun := fun l ↦ ⟨l.1, Finset.mem_compl.mp l.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hle := SimpleGraph.edgeDominationNumber_le_of_bipartite_bijection (G := leviGraph P L)
    (fun _ _ ↦ not_leviGraph_adj_inl_inl) (fun _ _ ↦ not_leviGraph_adj_inr_inr) S T
    (fun p l hadj ↦ by
      by_cases hp : p ∈ X
      · right
        exact Finset.mem_compl.mpr fun hl ↦
          hif p (Finset.mem_coe.mpr hp) l (Finset.mem_coe.mpr hl) hadj
      · left; exact Finset.mem_compl.mpr hp)
    (eS.trans (e.trans eT))
    (fun p ↦ leviGraph_adj_inl_inr.mpr (he (eS p)))
  simpa [S, Finset.card_compl] using hle

/-- For every finite symmetric `(k, lam)`-block design `(P, L)` with `1 ≤ lam` and `100 ≤ k`, the
edge domination number of its Levi incidence graph equals
`|P| - maxEquinumerousIncidenceFree P L`. -/
theorem edgeDominationNumber_eq_card_sub_maxEquinumerousIncidenceFree
    {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    {k lam : ℕ} [IsBlockDesign P L k lam]
    (hcard : Fintype.card P = Fintype.card L) (hlam : 1 ≤ lam) (hk : 100 ≤ k) :
    (leviGraph P L).edgeDominationNumber =
      Fintype.card P - maxEquinumerousIncidenceFree P L := by
  refine le_antisymm ?_ (card_sub_maxEquinumerousIncidenceFree_le_edgeDominationNumber hcard)
  obtain ⟨X, Y, hXY, hXcard⟩ := exists_isEquinumerousIncidenceFree_card_eq P L
  obtain ⟨e, he⟩ := exists_perfect_matching_compl_of_symmetric_design hcard hlam hk hXY
  rw [← hXcard]
  exact edgeDominationNumber_le_card_sub_of_matching hXY.1 e he

end SymmetricDesignMatching

/-! ### Edge domination upper bound for symmetric incidence structures -/

section SISMatching

private lemma hall_half_side_of_sis {P L : Type*} [Membership P L]
    [Fintype L] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    {v k lam : ℕ} [IsSymmetricIncidenceType P L v k lam]
    (hv : (v : ℝ) ≤ 9 / 5 * ((k : ℝ) ^ 2 / (lam : ℝ))) (hk : 100 ≤ k)
    {X : Finset P} {Y : Finset L} (hXY : X.card = Y.card)
    (hX : (X.card : ℝ) ≤ (k : ℝ) ^ 2 / (10 * (lam : ℝ)))
    (hdegP : ∀ p ∉ X, 2 * (X.card : ℝ) / (k : ℝ) ≤
      ((Finset.univ.filter fun l : L ↦ l ∉ Y ∧ p ∈ l).card : ℝ))
    {S : Finset P} (hSX : Disjoint S X)
    (hS_half : S.card ≤ (v - X.card + 1) / 2) :
    S.card ≤ ((blocksIntersecting L S) \ Y).card := by
  classical
  have hlam : 1 ≤ lam :=
    IsIncidenceType.lam_pos (P := P) (L := L) (v := v) (b := v) (k := k) (r := k)
  have hlam_le_k : lam ≤ k := by
    obtain ⟨p₁, p₂, _, heq⟩ := IsIncidenceType.exists_pairLineCount_eq
      (P := P) (L := L) (v := v) (b := v) (k := k) (r := k) (lam := lam)
    have ht : IsTactical P L k k := IsIncidenceType.isTactical (v := v) (b := v) (lam := lam)
    have hle : pairLineCount L p₁ p₂ ≤ lineCount L p₁ := by
      rw [pairLineCount_def, lineCount, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Fintype.card_subtype]
      exact Finset.card_le_card fun l hl ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        exact hl.1
    rw [heq, ht.lineCount_eq p₁] at hle
    exact hle
  have hupper := half_compl_le_large_upper_of_sis hlam hlam_le_k hk hv hX
  have hS_upper : (S.card : ℝ) ≤ ((k : ℝ) - 2) ^ 2 / (lam : ℝ) - (X.card : ℝ) :=
    (Nat.cast_le.mpr hS_half).trans hupper
  by_cases hS_large : (X.card : ℝ) ≤ (S.card : ℝ)
  · exact card_le_card_neighborBlocks_of_large (v := v) (k := k) (lam := lam)
      (by omega) hXY hS_large hS_upper
  · push Not at hS_large
    by_cases hS_med : 2 * (X.card : ℝ) / (k : ℝ) ≤ (S.card : ℝ)
    · exact card_le_card_neighborBlocks_of_medium (v := v) (k := k) (lam := lam)
        hk hXY hX hS_med hS_large.le
    · push Not at hS_med
      rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
      · simp [hS0]
      · have hpair : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → pairLineCount L p₁ p₂ ≤ lam :=
          fun hne ↦ IsIncidenceType.pairLineCount_le (v := v) (b := v) (k := k) (r := k) hne
        have hsm := card_neighborBlocks_ge_of_min_degree hpair (Y := Y) (S := S)
          (d := 2 * (X.card : ℝ) / (k : ℝ))
          (fun p hp ↦ hdegP p (Finset.disjoint_left.mp hSX hp)) (s := 1) hSpos
        have hchoose1 : (1 : ℕ).choose 2 = 0 := by decide
        rw [hchoose1, Nat.cast_zero, mul_zero, sub_zero, Nat.cast_one, mul_one] at hsm
        exact Nat.cast_le.mp (hS_med.le.trans hsm)

/-- Edge domination upper bound for symmetric incidence structures: for a symmetric incidence
structure `(P, L)` of type `(v, k, lam)` with `v ≤ (9/5) * k^2 / lam` and `100 ≤ k`, any
equinumerous incidence-free pair `(X, Y)` with `|X| ≤ k^2 / (10 * lam)` and minimum induced
degree at least `2 * |X| / k` on both sides outside `X ∪ Y` satisfies
`(leviGraph P L).edgeDominationNumber ≤ v - |X|`. -/
theorem edgeDominationNumber_le_card_sub_of_sis
    {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    {v k lam : ℕ} [IsSymmetricIncidenceType P L v k lam]
    (hv : (v : ℝ) ≤ 9 / 5 * ((k : ℝ) ^ 2 / (lam : ℝ)))
    (hk : 100 ≤ k)
    {X : Finset P} {Y : Finset L}
    (hXY : IsEquinumerousIncidenceFree X Y)
    (hX : (X.card : ℝ) ≤ (k : ℝ) ^ 2 / (10 * (lam : ℝ)))
    (hdegP : ∀ p ∉ X, 2 * (X.card : ℝ) / (k : ℝ) ≤
      ((Finset.univ.filter fun l : L ↦ l ∉ Y ∧ p ∈ l).card : ℝ))
    (hdegL : ∀ l ∉ Y, 2 * (X.card : ℝ) / (k : ℝ) ≤
      ((Finset.univ.filter fun p : P ↦ p ∉ X ∧ p ∈ l).card : ℝ)) :
    (leviGraph P L).edgeDominationNumber ≤ v - X.card := by
  classical
  have hPcard : Fintype.card P = v := by
    rw [← Nat.card_eq_fintype_card]
    exact IsIncidenceType.card_points (P := P) (L := L) (v := v) (b := v) (k := k) (r := k)
      (lam := lam)
  have hLcard : Fintype.card L = v := by
    rw [← Nat.card_eq_fintype_card]
    exact IsIncidenceType.card_lines (P := P) (L := L) (v := v) (b := v) (k := k) (r := k)
      (lam := lam)
  have hcardU : Fintype.card {p : P // p ∉ X} = v - X.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hPcard]
  have hcardW : Fintype.card {l : L // l ∉ Y} = v - Y.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hLcard]
  have hcardUW : Fintype.card {p : P // p ∉ X} = Fintype.card {l : L // l ∉ Y} := by
    rw [hcardU, hcardW, hXY.2]
  have hmatch : ∃ e : {p : P // p ∉ X} ≃ {l : L // l ∉ Y}, ∀ p, p.1 ∈ (e p).1 := by
    refine unbiased_marriage_theorem
      (adj := fun (p : {p : P // p ∉ X}) (l : {l : L // l ∉ Y}) ↦ p.1 ∈ l.1) hcardUW ?_ ?_
    · intro S hS
      rw [biUnion_compl_card_eq X Y S]
      let S' : Finset P := S.map (Function.Embedding.subtype _)
      have hS'card : S'.card = S.card := Finset.card_map _
      have hS'disj : Disjoint S' X := Finset.disjoint_left.mpr fun p hpS' ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hpS'
        exact u.2
      rw [← hS'card]
      exact hall_half_side_of_sis (v := v) (k := k) (lam := lam) hv hk hXY.2 hX hdegP hS'disj
        (by rw [hS'card]; rwa [hcardU] at hS)
    · intro T hT
      have hdualSIS : IsSymmetricIncidenceType (Dual L) (Dual P) v k lam :=
        IsSymmetricIncidenceType.dual
      let Yd : Finset (Dual L) := Y.map Dual.toDual.toEmbedding
      let Xd : Finset (Dual P) := X.map Dual.toDual.toEmbedding
      have hYdXd : Yd.card = Xd.card := by simp [Yd, Xd, hXY.2]
      have hYd_bound : (Yd.card : ℝ) ≤ (k : ℝ) ^ 2 / (10 * (lam : ℝ)) := by
        simpa [Yd, hXY.2] using hX
      have hdegDual : ∀ dl ∉ Yd, 2 * (Yd.card : ℝ) / (k : ℝ) ≤
          ((Finset.univ.filter fun dp : Dual P ↦ dp ∉ Xd ∧ dl ∈ dp).card : ℝ) := by
        intro dl hdl
        obtain ⟨l, rfl⟩ : ∃ l : L, Dual.toDual l = dl := ⟨Dual.ofDual dl, Dual.toDual_ofDual dl⟩
        have hlY : l ∉ Y := fun hlY ↦ hdl (Finset.mem_map.mpr ⟨l, hlY, rfl⟩)
        have hcard_eq :
            (Finset.univ.filter fun dp : Dual P ↦ dp ∉ Xd ∧ Dual.toDual l ∈ dp).card =
              (Finset.univ.filter fun p : P ↦ p ∉ X ∧ p ∈ l).card := by
          rw [← Finset.card_map (Dual.toDual : P ≃ Dual P).toEmbedding]
          congr 1; ext dp
          obtain ⟨p, rfl⟩ : ∃ p : P, Dual.toDual p = dp := ⟨Dual.ofDual dp, Dual.toDual_ofDual dp⟩
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · intro hmem
            obtain ⟨hnotX, hpl⟩ := (Finset.mem_filter.mp hmem).2
            refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_, Dual.mem_toDual.mp hpl⟩, rfl⟩
            intro hpX
            exact hnotX (Finset.mem_map.mpr ⟨p, hpX, rfl⟩)
          · rintro ⟨q, hq, hqp⟩
            obtain rfl : q = p := Dual.toDual.injective hqp
            obtain ⟨hqX, hql⟩ := (Finset.mem_filter.mp hq).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Dual.mem_toDual.mpr hql⟩
            intro hmemX
            obtain ⟨r, hrX, hrp⟩ := Finset.mem_map.mp hmemX
            exact hqX (Dual.toDual.injective hrp ▸ hrX)
        rw [hcard_eq]
        simpa [Yd, hXY.2] using hdegL l hlY
      let Td : Finset (Dual L) :=
        T.map ((Function.Embedding.subtype _).trans Dual.toDual.toEmbedding)
      have hTd_card : Td.card = T.card := Finset.card_map _
      have hTd_disj : Disjoint Td Yd := Finset.disjoint_left.mpr fun dl hdlT hdlY ↦ by
        obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hdlT
        obtain ⟨l, hlY, hle⟩ := Finset.mem_map.mp hdlY
        have heq : l = w.1 := Dual.toDual.injective hle
        exact w.2 (heq ▸ hlY)
      have hTd_half : Td.card ≤ (v - Yd.card + 1) / 2 := by
        rw [hTd_card]
        simpa [Yd, hcardW] using hT
      have hhall_dual := hall_half_side_of_sis (v := v) (k := k) (lam := lam)
        hv hk hYdXd hYd_bound hdegDual hTd_disj hTd_half
      have hbi_eq :
          (T.biUnion fun w ↦ Finset.univ.filter fun u : {p : P // p ∉ X} ↦ u.1 ∈ w.1).card =
            ((blocksIntersecting (Dual P) Td) \ Xd).card := by
        let g : {p : P // p ∉ X} ↪ Dual P :=
          (Function.Embedding.subtype _).trans Dual.toDual.toEmbedding
        rw [← Finset.card_map g]
        congr 1; ext dp
        obtain ⟨p, rfl⟩ : ∃ p : P, Dual.toDual p = dp := ⟨Dual.ofDual dp, Dual.toDual_ofDual dp⟩
        simp only [Finset.mem_map, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.Embedding.trans_apply, Function.Embedding.coe_subtype,
          Equiv.coe_toEmbedding, Subtype.exists, Finset.mem_sdiff, mem_blocksIntersecting, g,
          Td, Xd]
        constructor
        · rintro ⟨p', hp'X, ⟨l, hlY, hlT, hp'l⟩, heq⟩
          obtain rfl : p' = p := Dual.toDual.injective heq
          refine ⟨⟨Dual.toDual l, ⟨l, hlY, hlT, rfl⟩, Dual.mem_toDual.mpr hp'l⟩, ?_⟩
          rintro ⟨q, hqX, hqp⟩
          exact hp'X (Dual.toDual.injective hqp ▸ hqX)
        · rintro ⟨⟨dl, ⟨l, hlY, hlT, rfl⟩, hmem⟩, hnotX⟩
          refine ⟨p, fun hpX ↦ hnotX ⟨p, hpX, rfl⟩, ⟨l, hlY, hlT, Dual.mem_toDual.mp hmem⟩, rfl⟩
      rw [hbi_eq, ← hTd_card]
      exact hhall_dual
  obtain ⟨e, he⟩ := hmatch
  rw [← hPcard]
  exact edgeDominationNumber_le_card_sub_of_matching hXY.1 e he

end SISMatching

end Papers.arxiv_2211_14339

end
