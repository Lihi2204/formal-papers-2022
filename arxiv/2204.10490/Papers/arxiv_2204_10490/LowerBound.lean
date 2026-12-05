module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis, "Piercing families of
   convex sets in the plane that avoid a certain subfamily with lines", arXiv:2204.10490v1,
   https://arxiv.org/abs/2204.10490v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2204_10490.CircleGeometry
public import Papers.arxiv_2204_10490.Defs
public import Papers.arxiv_2204_10490.LowerBoundDefs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Lower Bound Proofs for $C(k)$-Free Planar Convex Families

This module completes Section 2 (and the $k = 4$ lower-bound witness from Section 1) of Daniel
McGinnis, "Piercing families of convex sets in the plane that avoid a certain subfamily with lines"
(`arXiv:2204.10490v1`), proving under standard Lean axioms that the chord family
`lowerBoundFamily k`
($k \ge 5$) is $C(k)$-free and $C(k + 1)$-free and cannot be pierced by $\lceil k/2 \rceil - 1$
lines, together with the $k - 1$ general-position singleton construction (establishing both the
$k = 4$ bound for even $k \ge 4$ and $C(k)$-freeness without $C(k - 1)$-freeness for all
$k \ge 4$), and documenting the literal `main.tex:182` counterexample at $k = 5$.

## Main declarations

- `Papers.arxiv_2204_10490.lowerBoundFamily_isCkFree`
- `Papers.arxiv_2204_10490.lowerBoundFamily_isCkFree_succ`
- `Papers.arxiv_2204_10490.lowerBoundFamily_not_isPiercedByLines`
- `Papers.arxiv_2204_10490.evenPointBody`, `Papers.arxiv_2204_10490.evenPointFamily`
- `Papers.arxiv_2204_10490.evenPointFamily_isCkFree`,
  `Papers.arxiv_2204_10490.evenPointFamily_not_isCkFree_pred`,
  `Papers.arxiv_2204_10490.evenPointFamily_not_isPiercedByLines`
- `Papers.arxiv_2204_10490.exists_isCkFree_four_not_isPiercedByLines_one`
- `Papers.arxiv_2204_10490.exists_isCkFree_not_isPiercedByLines`
- `Papers.arxiv_2204_10490.lowerBound_of_forall_isPiercedByLines`
- `Papers.arxiv_2204_10490.literalF3SegFive`,
  `Papers.arxiv_2204_10490.literalF3Five`,
  `Papers.arxiv_2204_10490.literalLowerBoundFamilyFive`,
  `Papers.arxiv_2204_10490.literalLowerBoundFamilyFive_isPiercedByLines_two`

## Source correspondence

- `main.tex:134`: `evenPointFamily_isCkFree`, `evenPointFamily_not_isCkFree_pred`.
- `main.tex:147-154`: `exists_isCkFree_four_not_isPiercedByLines_one`,
  `exists_isCkFree_not_isPiercedByLines`, `lowerBound_of_forall_isPiercedByLines`.
- `main.tex:170`: `evenPointFamily`, `evenPointFamily_isCkFree`,
  `evenPointFamily_not_isPiercedByLines`.
- `main.tex:182, 200-203` (`fig:example`): `literalF3SegFive`, `literalF3Five`,
  `literalLowerBoundFamilyFive`, `literalLowerBoundFamilyFive_isPiercedByLines_two`.
- `main.tex:227-236`: `lowerBoundFamily_isCkFree`,
  `lowerBoundFamily_isCkFree_succ`.
- `main.tex:238-247`: `lowerBoundFamily_not_isPiercedByLines`.

## Formalization notes

- `main.tex:182` (`arXiv:2204.10490v1`): the displayed list for $\mathcal{F}_3$ writes
  $[p_{10}, p_{12}]$ before $[p_{3(k-1)-3}, p_{3(k-1)-1}]$ instead of the step-$3$ progression
  $[p_9, p_{11}]$ (shown in Figure `fig:example` at `main.tex:200-203`). With $[p_{10}, p_{12}]$
  at $k = 5$, the literal family `literalLowerBoundFamilyFive` is pierced by two lines
  (`literalLowerBoundFamilyFive_isPiercedByLines_two`), whereas using the step-$3$ progression
  $[p_{3j+3}, p_{3j+5}]$ (`F3` / `lowerBoundFamily`) yields a family that is not
  $T^{\lceil k/2 \rceil - 1}$ (`lowerBoundFamily_not_isPiercedByLines`).
-/

public section

namespace Papers.arxiv_2204_10490

open Metric Set
open scoped BigOperators

/-! ### 5. Proof of $C(k)$-freeness and $C(k + 1)$-freeness -/

private noncomputable def arcPts (k : ℕ) (s : Fin (3 * (k - 1))) : Finset (Fin (3 * k)) := by
  classical
  exact Finset.univ.filter fun t ↦ configPt k t ∈ cwArc (segStart k s) (segEnd k s)

private lemma disjoint_arcPts_of_disjoint_segSet {k : ℕ} (hk : 5 ≤ k)
    {s₁ s₂ : Fin (3 * (k - 1))} (hdisj : Disjoint (segSet k s₁) (segSet k s₂)) :
    Disjoint (arcPts k s₁) (arcPts k s₂) := by
  classical
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [arcPts, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
  exact not_disjoint_segSet_of_cwArc_inter hk ⟨configPt k t, ht1, ht2⟩ hdisj

private lemma mem_arcPts_of_num_shift {k : ℕ} (hk : 5 ≤ k) (s : Fin (3 * (k - 1)))
    (t : Fin (3 * k)) (n : ℤ)
    (hlo : (segStartNum s.1 : ℤ) ≤ configNum t.1 + 6 * (3 * (k - 1 : ℕ)) * n)
    (hhi : configNum t.1 + 6 * (3 * (k - 1 : ℕ)) * n ≤ (segEndNum k s.1 : ℤ)) :
    t ∈ arcPts k s := by
  classical
  have hpos := six_mul_denom_pos hk
  simp only [arcPts, Finset.mem_filter, Finset.mem_univ, true_and, configPt_def, cwArc_def]
  have hshift : (configNum t.1 : ℝ) / (6 * (3 * (k - 1 : ℕ) : ℝ)) + n =
      ((configNum t.1 + 6 * (3 * (k - 1 : ℕ)) * n : ℤ) : ℝ) /
        (6 * (3 * (k - 1 : ℕ) : ℝ)) := by
    rw [div_add' _ _ _ hpos.ne']
    congr 1
    push_cast
    ring
  refine ⟨configAngle k t + n, ⟨?_, ?_⟩, cwPt_add_int _ _⟩
  · rw [configAngle_eq_div hk t, segStart_def, hshift, div_le_div_iff_of_pos_right hpos]
    exact_mod_cast hlo
  · rw [configAngle_eq_div hk t, segEnd_def, hshift, div_le_div_iff_of_pos_right hpos]
    exact_mod_cast hhi

private lemma card_ge_of_subset {α : Type*} {A B : Finset α} (hsub : A ⊆ B) :
    A.card ≤ B.card :=
  Finset.card_le_card hsub

private lemma configNum_of_ge {t : ℕ} (ht : 6 ≤ t) :
    configNum t = 6 * ((t : ℤ) - 3) := by
  rw [configNum_def]
  split_ifs <;> omega

private lemma four_le_card_arcPts_zero {k : ℕ} (hk : 5 ≤ k) :
    4 ≤ (arcPts k ⟨0, by omega⟩).card := by
  classical
  let S : Finset (Fin (3 * k)) :=
    {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩}
  have hcard : S.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [Fin.ext_iff]
  have hs0 : segStartNum 0 = 1 := by rw [segStartNum_def]; simp
  have he0 : segEndNum k 0 = 11 := by rw [segEndNum_def]; simp
  rw [← hcard]
  apply card_ge_of_subset
  intro t ht
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl <;>
    exact mem_arcPts_of_num_shift hk ⟨0, by omega⟩ _ 0
      (by dsimp only; rw [hs0, configNum_def]; norm_num)
      (by dsimp only; rw [he0, configNum_def]; norm_num)

private lemma four_le_card_arcPts_one {k : ℕ} (hk : 5 ≤ k) :
    4 ≤ (arcPts k ⟨1, by omega⟩).card := by
  classical
  let S : Finset (Fin (3 * k)) :=
    {⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩}
  have hcard : S.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [Fin.ext_iff]
  have hs1 : segStartNum 1 = 7 := by rw [segStartNum_def]; simp
  have he1 : segEndNum k 1 = 18 := by
    rw [segEndNum_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega)]
  rw [← hcard]
  apply card_ge_of_subset
  intro t ht
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl <;>
    exact mem_arcPts_of_num_shift hk ⟨1, by omega⟩ _ 0
      (by dsimp only; rw [hs1, configNum_def]; norm_num)
      (by dsimp only; rw [he1, configNum_def]; norm_num)

private lemma three_le_card_arcPts {k : ℕ} (hk : 5 ≤ k) (s : Fin (3 * (k - 1))) :
    3 ≤ (arcPts k s).card := by
  classical
  have hs_lt : s.1 < 3 * (k - 1) := s.isLt
  by_cases hs0 : s.1 = 0
  · have h : s = ⟨0, by omega⟩ := by ext; omega
    rw [h]; exact le_trans (by omega) (four_le_card_arcPts_zero hk)
  · by_cases hs1 : s.1 = 1
    · have h : s = ⟨1, by omega⟩ := by ext; omega
      rw [h]; exact le_trans (by omega) (four_le_card_arcPts_one hk)
    · by_cases hs2 : s.1 = 2
      · let S : Finset (Fin (3 * k)) := {⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩}
        have hcard : S.card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_singleton] <;> simp [Fin.ext_iff]
        have hst : segStartNum s.1 = 13 := by rw [hs2, segStartNum_def]; simp
        have hend : segEndNum k s.1 = 24 := by
          rw [hs2, segEndNum_def, ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
        have hsub : S ⊆ arcPts k s := by
          intro t ht
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;>
            exact mem_arcPts_of_num_shift hk s _ 0
              (by rw [hst]; dsimp only; rw [configNum_def]; norm_num)
              (by rw [hend]; dsimp only; rw [configNum_def]; norm_num)
        calc 3 = S.card := hcard.symm
          _ ≤ (arcPts k s).card := card_ge_of_subset hsub
      · by_cases hsm2 : s.1 = 3 * (k - 1) - 2
        · let S : Finset (Fin (3 * k)) :=
            {⟨3 * k - 2, by omega⟩, ⟨3 * k - 1, by omega⟩, ⟨0, by omega⟩}
          have hcard : S.card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_singleton] <;>
              (simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)
          have hsub : S ⊆ arcPts k s := by
            intro t ht
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
            have hst : segStartNum s.1 = 6 * (3 * (k - 1) - 2) := by
              rw [hsm2, segStartNum_def]; split_ifs <;> omega
            have hend : segEndNum k s.1 = 6 * (3 * (k - 1)) - 1 := by
              rw [hsm2, segEndNum_def]; split_ifs <;> omega
            rcases ht with rfl | rfl | rfl
            · exact mem_arcPts_of_num_shift hk s _ 0
                (by rw [hst, configNum_def]; dsimp only; split_ifs <;> omega)
                (by rw [hend, configNum_def]; dsimp only; split_ifs <;> omega)
            · exact mem_arcPts_of_num_shift hk s _ 0
                (by rw [hst, configNum_def]; dsimp only; split_ifs <;> omega)
                (by rw [hend, configNum_def]; dsimp only; split_ifs <;> omega)
            · exact mem_arcPts_of_num_shift hk s _ 1
                (by rw [hst, configNum_def]; dsimp only; omega)
                (by rw [hend, configNum_def]; dsimp only; omega)
          calc 3 = S.card := hcard.symm
            _ ≤ (arcPts k s).card := card_ge_of_subset hsub
        · by_cases hsm1 : s.1 = 3 * (k - 1) - 1
          · let S : Finset (Fin (3 * k)) :=
              {⟨3 * k - 1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩}
            have hcard : S.card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_singleton]
              · simp [Fin.ext_iff]
              · simp [Fin.ext_iff]; omega
            have hsub : S ⊆ arcPts k s := by
              intro t ht
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
              have hst : segStartNum s.1 = 6 * (3 * (k - 1) - 1) := by
                rw [hsm1, segStartNum_def]; split_ifs <;> omega
              have hend : segEndNum k s.1 = 6 * (3 * (k - 1)) + 5 := by
                rw [hsm1, segEndNum_def]; split_ifs <;> omega
              rcases ht with rfl | rfl | rfl
              · exact mem_arcPts_of_num_shift hk s _ 0
                  (by rw [hst, configNum_def]; dsimp only; split_ifs <;> omega)
                  (by rw [hend, configNum_def]; dsimp only; split_ifs <;> omega)
              · exact mem_arcPts_of_num_shift hk s _ 1
                  (by rw [hst, configNum_def]; dsimp only; omega)
                  (by rw [hend, configNum_def]; dsimp only; omega)
              · exact mem_arcPts_of_num_shift hk s _ 1
                  (by rw [hst, configNum_def]; dsimp only; omega)
                  (by rw [hend, configNum_def]; dsimp only; omega)
            calc 3 = S.card := hcard.symm
              _ ≤ (arcPts k s).card := card_ge_of_subset hsub
          · let S : Finset (Fin (3 * k)) :=
              {⟨s.1 + 3, by omega⟩, ⟨s.1 + 4, by omega⟩, ⟨s.1 + 5, by omega⟩}
            have hcard : S.card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_singleton] <;> simp [Fin.ext_iff]
            have hsub : S ⊆ arcPts k s := by
              intro t ht
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
              have hs_ge3 : 3 ≤ s.1 := by omega
              have hst : segStartNum s.1 = 6 * s.1 := by
                rw [segStartNum_def]; split_ifs; omega
              have hend : segEndNum k s.1 = 6 * s.1 + 12 := by
                rw [segEndNum_def]; split_ifs; omega
              rcases ht with rfl | rfl | rfl <;>
                exact mem_arcPts_of_num_shift hk s _ 0
                  (by rw [hst]; dsimp only; rw [configNum_of_ge (by omega)]; omega)
                  (by rw [hend]; dsimp only; rw [configNum_of_ge (by omega)]; omega)
            calc 3 = S.card := hcard.symm
              _ ≤ (arcPts k s).card := card_ge_of_subset hsub

private lemma four_le_card_arcPts_of_mem_three {k : ℕ} (hk : 5 ≤ k)
    {s : Fin (3 * (k - 1))} (hmem : (⟨3, by omega⟩ : Fin (3 * k)) ∈ arcPts k s) :
    4 ≤ (arcPts k s).card := by
  classical
  let D : ℝ := 6 * (3 * (k - 1 : ℕ) : ℝ)
  have hD_pos : 0 < D := six_mul_denom_pos hk
  have hD_ge : 72 ≤ D := by
    dsimp [D]
    have hk4 : (4 : ℝ) ≤ (k - 1 : ℕ) := by exact_mod_cast (by omega : 4 ≤ k - 1)
    linarith
  simp only [arcPts, Finset.mem_filter, Finset.mem_univ, true_and, configPt_def, cwArc_def]
    at hmem
  obtain ⟨θ, ⟨hθ1, hθ2⟩, hθeq⟩ := hmem
  obtain ⟨m, hm⟩ := cwPt_eq_iff.mp hθeq.symm
  have h3 : configAngle k ⟨3, by omega⟩ = 7 / D := by
    dsimp [D]
    rw [configAngle_eq_div hk, configNum_def]
    dsimp only
    norm_num
  rw [h3] at hm
  have hDθ_eq : D * θ = 7 + D * m := by
    have hθ : θ = 7 / D + m := by linarith
    rw [hθ, mul_add, mul_div_cancel₀ _ hD_pos.ne']
  have hDθ_lo : 1 ≤ D * θ := by
    have h1 : (1 : ℝ) ≤ segStartNum s.1 := by exact_mod_cast (segStartNum_bounds s).1
    have h2 : (segStartNum s.1 : ℝ) ≤ D * θ := by
      rw [segStart_def] at hθ1
      have := (div_le_iff₀ hD_pos).mp hθ1
      dsimp [D]
      linarith [mul_comm θ (6 * (3 * (k - 1 : ℕ) : ℝ))]
    linarith
  have hDθ_hi : D * θ ≤ D + 5 := by
    have h1 : (segEndNum k s.1 : ℝ) ≤ D + 5 := by
      dsimp [D]
      exact_mod_cast (segEndNum_bounds s).2.2.2
    have h2 : D * θ ≤ (segEndNum k s.1 : ℝ) := by
      rw [segEnd_def] at hθ2
      have := (le_div_iff₀ hD_pos).mp hθ2
      dsimp [D]
      linarith [mul_comm θ (6 * (3 * (k - 1 : ℕ) : ℝ))]
    linarith
  have hm_gt : (-1 : ℝ) < m := by nlinarith
  have hm_lt : (m : ℝ) < 1 := by nlinarith
  have hm0 : m = 0 := by
    have h1 : -1 < m := by exact_mod_cast hm_gt
    have h2 : m < 1 := by exact_mod_cast hm_lt
    omega
  subst hm0
  simp only [Int.cast_zero, mul_zero, add_zero] at hDθ_eq
  have hs_le : segStartNum s.1 ≤ 7 := by
    have h2 : (segStartNum s.1 : ℝ) ≤ D * θ := by
      rw [segStart_def] at hθ1
      have := (div_le_iff₀ hD_pos).mp hθ1
      dsimp [D]
      linarith [mul_comm θ (6 * (3 * (k - 1 : ℕ) : ℝ))]
    rw [hDθ_eq] at h2
    exact_mod_cast h2
  have hs01 : s.1 = 0 ∨ s.1 = 1 := by
    have := (segStartNum_bounds s).2.1
    omega
  rcases hs01 with hs0 | hs1
  · have hs_eq : s = ⟨0, by omega⟩ := by ext; omega
    rw [hs_eq]; exact four_le_card_arcPts_zero hk
  · have hs_eq : s = ⟨1, by omega⟩ := by ext; omega
    rw [hs_eq]; exact four_le_card_arcPts_one hk

/-- For every `5 ≤ k`, `lowerBoundFamilySets k` is $C(k)$-free. -/
theorem lowerBoundFamily_isCkFree (k : ℕ) (hk : 5 ≤ k) :
    IsCkFree k (lowerBoundFamilySets k) := by
  classical
  rw [isCkFree_def]
  rintro ⟨G, hG, hCk⟩
  have hpw := hCk.pairwise_disjoint
  rw [lowerBoundFamilySets_eq_range_segSet hk] at hG
  choose idx hidx using fun i ↦ hG i
  have hdisj_arc : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun i ↦ arcPts k (idx i)) := by
    intro i _ j _ hij
    apply disjoint_arcPts_of_disjoint_segSet hk
    rw [hidx i, hidx j]
    exact hpw hij
  let U : Finset (Fin (3 * k)) := Finset.univ.biUnion (fun i ↦ arcPts k (idx i))
  have hU_card : U.card = ∑ i : Fin k, (arcPts k (idx i)).card :=
    Finset.card_biUnion hdisj_arc
  have hU_le : U.card ≤ 3 * k := by
    calc U.card ≤ (Finset.univ : Finset (Fin (3 * k))).card := Finset.card_le_card (by simp)
      _ = 3 * k := by simp
  have hsum_ge : 3 * k ≤ ∑ i : Fin k, (arcPts k (idx i)).card := by
    calc 3 * k = ∑ _i : Fin k, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ i : Fin k, (arcPts k (idx i)).card :=
        Finset.sum_le_sum fun i _ ↦ three_le_card_arcPts hk (idx i)
  have hU_eq_univ : U = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ U) (by simp; omega)
  have hmem3 : (⟨3, by omega⟩ : Fin (3 * k)) ∈ U := by
    rw [hU_eq_univ]; exact Finset.mem_univ _
  rw [Finset.mem_biUnion] at hmem3
  obtain ⟨i₀, -, hi₀⟩ := hmem3
  have hi₀_card : 4 ≤ (arcPts k (idx i₀)).card :=
    four_le_card_arcPts_of_mem_three hk hi₀
  have hsum_gt : 3 * k + 1 ≤ ∑ i : Fin k, (arcPts k (idx i)).card := by
    have hsplit := (Finset.add_sum_erase Finset.univ
      (fun i ↦ (arcPts k (idx i)).card) (Finset.mem_univ i₀)).symm
    have hrest : 3 * (k - 1) ≤ ∑ i ∈ Finset.univ.erase i₀, (arcPts k (idx i)).card := by
      have hcard_er : (Finset.univ.erase i₀).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      calc 3 * (k - 1) = ∑ _i ∈ Finset.univ.erase i₀, 3 := by
            rw [Finset.sum_const, hcard_er, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ i ∈ Finset.univ.erase i₀, (arcPts k (idx i)).card :=
            Finset.sum_le_sum fun i _ ↦ three_le_card_arcPts hk (idx i)
    omega
  omega

/-- For every `5 ≤ k`, `lowerBoundFamilySets k` is also $C(k + 1)$-free. -/
theorem lowerBoundFamily_isCkFree_succ (k : ℕ) (hk : 5 ≤ k) :
    IsCkFree (k + 1) (lowerBoundFamilySets k) := by
  classical
  rw [isCkFree_def]
  rintro ⟨G, hG, hCk⟩
  have hpw := hCk.pairwise_disjoint
  rw [lowerBoundFamilySets_eq_range_segSet hk] at hG
  choose idx hidx using fun i ↦ hG i
  have hdisj_arc : ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint
      (fun i ↦ arcPts k (idx i)) := by
    intro i _ j _ hij
    apply disjoint_arcPts_of_disjoint_segSet hk
    rw [hidx i, hidx j]
    exact hpw hij
  let U : Finset (Fin (3 * k)) := Finset.univ.biUnion (fun i ↦ arcPts k (idx i))
  have hU_card : U.card = ∑ i : Fin (k + 1), (arcPts k (idx i)).card :=
    Finset.card_biUnion hdisj_arc
  have hU_le : U.card ≤ 3 * k := by
    calc U.card ≤ (Finset.univ : Finset (Fin (3 * k))).card := Finset.card_le_card (by simp)
      _ = 3 * k := by simp
  have hsum_ge : 3 * (k + 1) ≤ ∑ i : Fin (k + 1), (arcPts k (idx i)).card := by
    calc 3 * (k + 1) = ∑ _i : Fin (k + 1), 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ i : Fin (k + 1), (arcPts k (idx i)).card :=
        Finset.sum_le_sum fun i _ ↦ three_le_card_arcPts hk (idx i)
  omega

/-! ### 6. Proof that `lowerBoundFamilySets k` is not $T^{\lceil k/2 \rceil - 1}$ -/

private noncomputable def coveringArcs (k : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    Finset (Fin (3 * (k - 1))) := by
  classical
  exact Finset.univ.filter fun s ↦ z ∈ cwArc (segStart k s) (segEnd k s)

private lemma mem_coveringArcs_scaled_cases {k : ℕ} (hk : 5 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Ico (1 / (6 * (3 * (k - 1 : ℕ) : ℝ))) (1 / (6 * (3 * (k - 1 : ℕ) : ℝ)) + 1))
    {s : Fin (3 * (k - 1))} (hs : s ∈ coveringArcs k (cwPt θ)) :
    ((segStartNum s.1 : ℝ) ≤ 6 * (3 * (k - 1 : ℕ) : ℝ) * θ ∧
        6 * (3 * (k - 1 : ℕ) : ℝ) * θ ≤ (segEndNum k s.1 : ℝ)) ∨
      (6 * (3 * (k - 1 : ℕ) : ℝ) * θ ≤ 5 ∧ s.1 = 3 * (k - 1) - 1) := by
  classical
  have hpos := six_mul_denom_pos hk
  simp only [coveringArcs, Finset.mem_filter, Finset.mem_univ, true_and, cwArc_def] at hs
  obtain ⟨φ, ⟨hφ1, hφ2⟩, hφeq⟩ := hs
  let D : ℝ := 6 * (3 * (k - 1 : ℕ) : ℝ)
  have hD_pos : 0 < D := hpos
  have hx_lo : 1 ≤ D * θ := by
    have := (div_le_iff₀ hD_pos).mp hθ.1
    linarith [mul_comm θ D]
  have hx_hi : D * θ < D + 1 := by
    have h1 : θ < (1 + D) / D := by
      rw [add_div, div_self hD_pos.ne']
      exact hθ.2
    have := (lt_div_iff₀ hD_pos).mp h1
    linarith [mul_comm θ D]
  have hφ_lo : (segStartNum s.1 : ℝ) ≤ D * φ := by
    rw [segStart_def] at hφ1
    have := (div_le_iff₀ hD_pos).mp hφ1
    linarith [mul_comm φ D]
  have hφ_hi : D * φ ≤ (segEndNum k s.1 : ℝ) := by
    rw [segEnd_def] at hφ2
    have := (le_div_iff₀ hD_pos).mp hφ2
    linarith [mul_comm φ D]
  obtain ⟨m, hm⟩ := cwPt_eq_iff.mp hφeq.symm
  have hφ_rel' : D * φ = D * θ + D * m := by
    have h1 : φ = θ + m := by linarith
    rw [h1]; ring
  have hs_lo : (1 : ℝ) ≤ segStartNum s.1 := by exact_mod_cast (segStartNum_bounds s).1
  have he_hi : (segEndNum k s.1 : ℝ) ≤ D + 5 := by
    have := (segEndNum_bounds s).2.2.2
    dsimp [D]
    exact_mod_cast this
  have hD_ge : 72 ≤ D := by
    dsimp [D]
    have hk4 : (4 : ℝ) ≤ (k - 1 : ℕ) := by exact_mod_cast (by omega : 4 ≤ k - 1)
    linarith
  have hm_gt : (-1 : ℝ) < m := by nlinarith
  have hm_lt : (m : ℝ) < 2 := by nlinarith
  have hm01 : m = 0 ∨ m = 1 := by
    have h1 : -1 < m := by exact_mod_cast hm_gt
    have h2 : m < 2 := by exact_mod_cast hm_lt
    omega
  rcases hm01 with rfl | rfl
  · left
    simp only [Int.cast_zero, mul_zero, add_zero] at hφ_rel'
    exact ⟨by linarith, by linarith⟩
  · right
    simp only [Int.cast_one, mul_one] at hφ_rel'
    refine ⟨by linarith, ?_⟩
    by_contra hne
    have hs_lt : s.1 < 3 * (k - 1) - 1 := by omega
    have hend_le : segEndNum k s.1 ≤ 6 * (3 * (k - 1)) - 1 := by
      rw [segEndNum_def]; split_ifs <;> omega
    have hend_cast : (segEndNum k s.1 : ℝ) ≤ D - 1 := by
      dsimp [D]
      have h1 : ((6 * (3 * (k - 1)) - 1 : ℕ) : ℝ) = 6 * (3 * (k - 1 : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast; ring
      rw [← h1]
      exact_mod_cast hend_le
    linarith

private lemma card_coveringArcs_le_three_and_eq_pBase {k : ℕ} (hk : 5 ≤ k)
    {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (coveringArcs k z).card ≤ 3 ∧
      (3 ≤ (coveringArcs k z).card → ∃ i ∈ Icc 4 (3 * (k - 1)), z = pBase k i) := by
  classical
  let D : ℝ := 6 * (3 * (k - 1 : ℕ) : ℝ)
  have hD_pos : 0 < D := six_mul_denom_pos hk
  obtain ⟨θ, hθ, rfl⟩ := exists_cwPt_mem_Ico_of_mem_sphere (1 / D) hz
  let x : ℝ := D * θ
  have hx_lo : 1 ≤ x := by
    have := (div_le_iff₀ hD_pos).mp hθ.1
    dsimp [x]; linarith [mul_comm θ D]
  have hx_hi : x < D + 1 := by
    have h1 : θ < (1 + D) / D := by rw [add_div, div_self hD_pos.ne']; exact hθ.2
    have := (lt_div_iff₀ hD_pos).mp h1
    dsimp [x]; linarith [mul_comm θ D]
  by_cases hx5 : x ≤ 5
  · have hsub : coveringArcs k (cwPt θ) ⊆ {⟨0, by omega⟩, ⟨3 * (k - 1) - 1, by omega⟩} := by
      intro s hs
      rcases mem_coveringArcs_scaled_cases hk hθ hs with ⟨h1, _⟩ | ⟨_, hs_eq⟩
      · have hs_le : (6 * s.1 : ℝ) ≤ segStartNum s.1 := by
          exact_mod_cast (segStartNum_bounds s).2.1
        have hs0_real : (6 * s.1 : ℝ) ≤ 5 := le_trans hs_le (le_trans h1 hx5)
        have hs0 : s.1 = 0 := by
          have : 6 * s.1 ≤ 5 := by exact_mod_cast hs0_real
          omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        left; ext; exact hs0
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        right; ext; exact hs_eq
    have hle2 : (coveringArcs k (cwPt θ)).card ≤ 2 :=
      le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    exact ⟨le_trans hle2 (by omega), fun h3 ↦ absurd h3 (by omega)⟩
  · push Not at hx5
    have hno_wrap : ∀ s ∈ coveringArcs k (cwPt θ),
        (segStartNum s.1 : ℝ) ≤ x ∧ x ≤ (segEndNum k s.1 : ℝ) := fun s hs ↦ by
      rcases mem_coveringArcs_scaled_cases hk hθ hs with h | ⟨h5, _⟩
      · exact h
      · exfalso; linarith
    have hs_window : ∀ s ∈ coveringArcs k (cwPt θ),
        (6 * s.1 : ℝ) ≤ x ∧ x ≤ (6 * s.1 + 12 : ℝ) := fun s hs ↦ by
      obtain ⟨h1, h2⟩ := hno_wrap s hs
      have hb1 : (6 * s.1 : ℝ) ≤ segStartNum s.1 := by
        exact_mod_cast (segStartNum_bounds s).2.1
      have hb2 : (segEndNum k s.1 : ℝ) ≤ (6 * s.1 + 12 : ℝ) := by
        exact_mod_cast (segEndNum_bounds s).2.2.1
      exact ⟨le_trans hb1 h1, le_trans h2 hb2⟩
    let jz : ℤ := ⌊x / 6⌋
    have hjz_nonneg : 0 ≤ jz := Int.floor_nonneg.mpr (by linarith)
    let j : ℕ := jz.toNat
    have hj_cast : (j : ℤ) = jz := Int.toNat_of_nonneg hjz_nonneg
    have hj_lo : (6 * j : ℝ) ≤ x := by
      have h1 : (jz : ℝ) ≤ x / 6 := Int.floor_le (x / 6)
      have h2 : (j : ℝ) = (jz : ℝ) := by exact_mod_cast hj_cast
      linarith
    have hj_hi : x < (6 * (j + 1) : ℝ) := by
      have h1 : x / 6 < (jz : ℝ) + 1 := Int.lt_floor_add_one (x / 6)
      have h2 : (j : ℝ) = (jz : ℝ) := by exact_mod_cast hj_cast
      linarith
    have hj_le_m : j ≤ 3 * (k - 1) := by
      have hlt : (6 * j : ℝ) < 6 * (3 * (k - 1 : ℕ) : ℝ) + 1 := lt_of_le_of_lt hj_lo hx_hi
      have hnat : 6 * j < 6 * (3 * (k - 1)) + 1 := by exact_mod_cast hlt
      omega
    rcases lt_or_eq_of_le hj_lo with hstrict | hx_eq
    · have hsub : coveringArcs k (cwPt θ) ⊆
          (Finset.univ.filter fun s : Fin (3 * (k - 1)) ↦ s.1 = j - 1 ∨ s.1 = j) := by
        intro s hs
        obtain ⟨hw1, hw2⟩ := hs_window s hs
        have h1 : 6 * s.1 < 6 * (j + 1) := by exact_mod_cast lt_of_le_of_lt hw1 hj_hi
        have h2 : 6 * j < 6 * s.1 + 12 := by exact_mod_cast lt_of_lt_of_le hstrict hw2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hle2 : (coveringArcs k (cwPt θ)).card ≤ 2 := by
        refine le_trans (Finset.card_le_card hsub) ?_
        by_cases hjlt : j < 3 * (k - 1)
        · have hsub2 : (Finset.univ.filter fun s : Fin (3 * (k - 1)) ↦ s.1 = j - 1 ∨ s.1 = j) ⊆
              {⟨j - 1, by omega⟩, ⟨j, hjlt⟩} := by
            intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton] at hs ⊢
            rcases hs with h | h
            · left; ext; exact h
            · right; ext; exact h
          exact le_trans (Finset.card_le_card hsub2) (Finset.card_insert_le _ _)
        · have hsub1 :
              (Finset.univ.filter fun s : Fin (3 * (k - 1)) ↦ s.1 = j - 1 ∨ s.1 = j) ⊆
                {⟨j - 1, by omega⟩} := by
            intro s hs
            have hs_lt : s.1 < 3 * (k - 1) := s.isLt
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hs ⊢
            apply Fin.ext
            dsimp only
            omega
          exact le_trans (Finset.card_le_card hsub1) (by simp)
      exact ⟨le_trans hle2 (by omega), fun h3 ↦ absurd h3 (by omega)⟩
    · have hj_pos : 1 ≤ j := by
        have : (5 : ℝ) < 6 * j := by linarith
        have hnat : 5 < 6 * j := by exact_mod_cast this
        omega
      by_cases hj1 : j = 1
      · have hsub : coveringArcs k (cwPt θ) ⊆ {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          intro s hs
          obtain ⟨hw1, _⟩ := hs_window s hs
          rw [← hx_eq, hj1] at hw1
          have hnat : 6 * s.1 ≤ 6 := by exact_mod_cast hw1
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases (by omega : s.1 = 0 ∨ s.1 = 1) with h0 | h1
          · left; ext; exact h0
          · right; ext; exact h1
        have hle2 : (coveringArcs k (cwPt θ)).card ≤ 2 :=
          le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
        exact ⟨le_trans hle2 (by omega), fun h3 ↦ absurd h3 (by omega)⟩
      · by_cases hj2 : j = 2
        · have hsub : coveringArcs k (cwPt θ) ⊆ {⟨1, by omega⟩, ⟨2, by omega⟩} := by
            intro s hs
            obtain ⟨h1, h2⟩ := hno_wrap s hs
            obtain ⟨hw1, _⟩ := hs_window s hs
            rw [← hx_eq, hj2] at h1 h2 hw1
            have hnat1 : 6 * s.1 ≤ 12 := by exact_mod_cast hw1
            have hs_ne0 : s.1 ≠ 0 := by
              intro h0
              rw [h0] at h2
              have he0 : segEndNum k 0 = 11 := by rw [segEndNum_def]; simp
              rw [he0] at h2
              norm_num at h2
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases (by omega : s.1 = 1 ∨ s.1 = 2) with hs1 | hs2
            · left; ext; exact hs1
            · right; ext; exact hs2
          have hle2 : (coveringArcs k (cwPt θ)).card ≤ 2 :=
            le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
          exact ⟨le_trans hle2 (by omega), fun h3 ↦ absurd h3 (by omega)⟩
        · by_cases hjm : j = 3 * (k - 1)
          · have hsub : coveringArcs k (cwPt θ) ⊆ {⟨3 * (k - 1) - 1, by omega⟩} := by
              intro s hs
              obtain ⟨_, h2⟩ := hno_wrap s hs
              obtain ⟨_, hw2⟩ := hs_window s hs
              rw [← hx_eq, hjm] at h2 hw2
              have hnat2 : 6 * (3 * (k - 1)) ≤ 6 * s.1 + 12 := by exact_mod_cast hw2
              have hs_lt : s.1 < 3 * (k - 1) := s.isLt
              have hs_nem2 : s.1 ≠ 3 * (k - 1) - 2 := by
                intro hm2
                have hend : segEndNum k s.1 = 6 * (3 * (k - 1)) - 1 := by
                  rw [hm2, segEndNum_def]; split_ifs <;> omega
                rw [hend] at h2
                have hbad : 6 * (3 * (k - 1)) ≤ 6 * (3 * (k - 1)) - 1 := by exact_mod_cast h2
                omega
              simp only [Finset.mem_singleton]
              apply Fin.ext
              dsimp only
              omega
            have hle1 : (coveringArcs k (cwPt θ)).card ≤ 1 :=
              le_trans (Finset.card_le_card hsub) (by simp)
            exact ⟨le_trans hle1 (by omega), fun h3 ↦ absurd h3 (by omega)⟩
          · have hj3 : 3 ≤ j := by omega
            have hjlt : j < 3 * (k - 1) := by omega
            have hsub : coveringArcs k (cwPt θ) ⊆
                {⟨j - 2, by omega⟩, ⟨j - 1, by omega⟩, ⟨j, hjlt⟩} := by
              intro s hs
              obtain ⟨hw1, hw2⟩ := hs_window s hs
              rw [← hx_eq] at hw1 hw2
              have hn1 : 6 * s.1 ≤ 6 * j := by exact_mod_cast hw1
              have hn2 : 6 * j ≤ 6 * s.1 + 12 := by exact_mod_cast hw2
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases (by omega : s.1 = j - 2 ∨ s.1 = j - 1 ∨ s.1 = j) with h | h | h
              · left; ext; exact h
              · right; left; ext; exact h
              · right; right; ext; exact h
            have hle3 : (coveringArcs k (cwPt θ)).card ≤ 3 := by
              refine le_trans (Finset.card_le_card hsub) ?_
              exact le_trans (Finset.card_insert_le _ _)
                (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
            refine ⟨hle3, fun _ ↦ ⟨j + 1, ⟨by omega, by omega⟩, ?_⟩⟩
            have hθ_eq : θ = ((6 * j : ℕ) : ℝ) / D := by
              have : D * θ = (6 * j : ℝ) := hx_eq.symm
              rw [eq_div_iff hD_pos.ne', mul_comm]
              simpa using this
            rw [hθ_eq]
            simpa using cwPt_div_eq_pBase hk (i := j + 1)

private lemma notMem_cwArc_zero_pBase {k : ℕ} (hk : 5 ≤ k) {i : ℕ}
    (hi : i ∈ Icc 4 (3 * (k - 1))) :
    pBase k i ∉ cwArc (segStart k ⟨0, by omega⟩) (segEnd k ⟨0, by omega⟩) := by
  intro hmem
  rcases hi with ⟨hi4, him⟩
  let D : ℝ := 6 * (3 * (k - 1 : ℕ) : ℝ)
  have hD_pos : 0 < D := six_mul_denom_pos hk
  have hden : (3 * (k - 1 : ℕ) : ℝ) ≠ 0 := by linarith
  let θ : ℝ := baseAngle k i
  have hθ_def : θ = ((i - 1 : ℕ) : ℝ) / (3 * (k - 1 : ℕ) : ℝ) := baseAngle_def k i
  have hθ_Ico : θ ∈ Ico (1 / D) (1 / D + 1) := by
    rw [hθ_def]
    dsimp [D]
    refine ⟨?_, ?_⟩
    · rw [div_le_div_iff₀ hD_pos (by linarith)]
      have hi3 : (3 : ℝ) ≤ (i - 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ i - 1)
      nlinarith
    · have hlt1 : ((i - 1 : ℕ) : ℝ) / (3 * (k - 1 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one (by linarith)]
        exact_mod_cast (by omega : i - 1 < 3 * (k - 1))
      have hpos1 : 0 < 1 / (6 * (3 * (k - 1 : ℕ) : ℝ)) := one_div_pos.mpr hD_pos
      linarith
  have hs0 : (⟨0, by omega⟩ : Fin (3 * (k - 1))) ∈ coveringArcs k (cwPt θ) := by
    classical
    simp only [coveringArcs, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [θ, pBase_def] using hmem
  have hx_val : D * θ = 6 * ((i - 1 : ℕ) : ℝ) := by
    rw [hθ_def]
    dsimp [D]
    rw [mul_assoc, mul_div_cancel₀ _ hden]
  have hx_ge : 18 ≤ D * θ := by
    rw [hx_val]
    have : (3 : ℝ) ≤ (i - 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ i - 1)
    linarith
  rcases mem_coveringArcs_scaled_cases hk hθ_Ico hs0 with ⟨_, hhi⟩ | ⟨h5, _⟩
  · have he0 : segEndNum k 0 = 11 := by rw [segEndNum_def]; simp
    simp only [he0] at hhi
    norm_num at hhi
    linarith
  · linarith

private lemma card_coveringArcs_le_two_of_mem_cwArc_zero {k : ℕ} (hk : 5 ≤ k)
    {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ cwArc (segStart k ⟨0, by omega⟩) (segEnd k ⟨0, by omega⟩)) :
    (coveringArcs k z).card ≤ 2 := by
  have hz_sph : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [cwArc_def] at hz
    rcases hz with ⟨θ, -, rfl⟩
    exact cwPt_mem_sphere θ
  obtain ⟨hle3, heq3⟩ := card_coveringArcs_le_three_and_eq_pBase hk hz_sph
  by_contra hgt
  push Not at hgt
  obtain ⟨i, hi, rfl⟩ := heq3 hgt
  exact notMem_cwArc_zero_pBase hk hi hz

private noncomputable def piercedSegs (k : ℕ)
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Finset (Fin (3 * (k - 1))) := by
  classical
  exact Finset.univ.filter fun s ↦ (segSet k s ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty

private lemma card_piercedSegs_le_six {k : ℕ} (hk : 5 ≤ k)
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hL : IsLine L) :
    (piercedSegs k L).card ≤ 6 := by
  classical
  let S := (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  by_cases hS0 : S = ∅
  · have hemp : piercedSegs k L = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      simp only [piercedSegs, Finset.mem_filter, Finset.mem_univ, true_and, segSet_def] at hs
      obtain ⟨θ, -, hθL⟩ := line_inter_cwArc_of_inter_segment (segStart_lt_segEnd hk s).le hL hs
      have hmem : cwPt θ ∈ S := ⟨hθL, cwPt_mem_sphere θ⟩
      rw [hS0] at hmem
      exact hmem
    simp [hemp]
  · obtain ⟨z₁, hz₁S⟩ := Set.nonempty_iff_ne_empty.mpr hS0
    by_cases hS1 : S \ {z₁} = ∅
    · have hsub : piercedSegs k L ⊆ coveringArcs k z₁ := by
        intro s hs
        simp only [piercedSegs, Finset.mem_filter, Finset.mem_univ, true_and, segSet_def] at hs
        obtain ⟨θ, hθ, hθL⟩ := line_inter_cwArc_of_inter_segment (segStart_lt_segEnd hk s).le hL hs
        have hmem : cwPt θ ∈ S := ⟨hθL, cwPt_mem_sphere θ⟩
        have heq : cwPt θ = z₁ := by
          by_contra hne
          have hd : cwPt θ ∈ S \ {z₁} := ⟨hmem, by simpa using hne⟩
          rw [hS1] at hd; exact hd
        simp only [coveringArcs, Finset.mem_filter, Finset.mem_univ, true_and, cwArc_def]
        exact ⟨θ, hθ, heq⟩
      exact le_trans (Finset.card_le_card hsub)
        (le_trans (card_coveringArcs_le_three_and_eq_pBase hk hz₁S.2).1 (by omega))
    · obtain ⟨z₂, hz₂S, hz₂_ne⟩ := Set.nonempty_iff_ne_empty.mpr hS1
      have hz₁₂ : z₂ ≠ z₁ := by simpa using hz₂_ne
      obtain ⟨a, b, hab⟩ := line_inter_sphere_subset_pair hL
      have hS_pair : S ⊆ {z₁, z₂} := by
        intro w hw
        have hwab := hab hw
        have hz1ab := hab hz₁S
        have hz2ab := hab hz₂S
        simp only [mem_insert_iff, mem_singleton_iff] at hwab hz1ab hz2ab ⊢
        rcases hz1ab with rfl | rfl <;> rcases hz2ab with rfl | rfl
        · exact absurd rfl hz₁₂
        · exact hwab
        · exact hwab.symm
        · exact absurd rfl hz₁₂
      have hsub : piercedSegs k L ⊆ coveringArcs k z₁ ∪ coveringArcs k z₂ := by
        intro s hs
        simp only [piercedSegs, Finset.mem_filter, Finset.mem_univ, true_and, segSet_def] at hs
        obtain ⟨θ, hθ, hθL⟩ := line_inter_cwArc_of_inter_segment (segStart_lt_segEnd hk s).le hL hs
        have hmem := hS_pair ⟨hθL, cwPt_mem_sphere θ⟩
        simp only [mem_insert_iff, mem_singleton_iff] at hmem
        rw [Finset.mem_union]
        rcases hmem with h1 | h2
        · left
          simp only [coveringArcs, Finset.mem_filter, Finset.mem_univ, true_and, cwArc_def]
          exact ⟨θ, hθ, h1⟩
        · right
          simp only [coveringArcs, Finset.mem_filter, Finset.mem_univ, true_and, cwArc_def]
          exact ⟨θ, hθ, h2⟩
      calc (piercedSegs k L).card
          ≤ (coveringArcs k z₁ ∪ coveringArcs k z₂).card := Finset.card_le_card hsub
        _ ≤ (coveringArcs k z₁).card + (coveringArcs k z₂).card := Finset.card_union_le _ _
        _ ≤ 3 + 3 := Nat.add_le_add
            (card_coveringArcs_le_three_and_eq_pBase hk hz₁S.2).1
            (card_coveringArcs_le_three_and_eq_pBase hk hz₂S.2).1
        _ = 6 := rfl

private lemma card_piercedSegs_le_five_of_zero {k : ℕ} (hk : 5 ≤ k)
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hL : IsLine L)
    (h0 : (⟨0, by omega⟩ : Fin (3 * (k - 1))) ∈ piercedSegs k L) :
    (piercedSegs k L).card ≤ 5 := by
  classical
  let s₀ : Fin (3 * (k - 1)) := ⟨0, by omega⟩
  have hs₀ : (segment ℝ (cwPt (segStart k s₀)) (cwPt (segEnd k s₀)) ∩
      (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
    simpa [piercedSegs, segSet_def] using h0
  obtain ⟨θ₀, hθ₀, hθ₀L⟩ := line_inter_cwArc_of_inter_segment (segStart_lt_segEnd hk s₀).le hL hs₀
  let z₁ := cwPt θ₀
  have hz₁_arc : z₁ ∈ cwArc (segStart k s₀) (segEnd k s₀) := by
    rw [cwArc_def]
    exact ⟨θ₀, hθ₀, rfl⟩
  have hz₁_card : (coveringArcs k z₁).card ≤ 2 :=
    card_coveringArcs_le_two_of_mem_cwArc_zero hk hz₁_arc
  let S := (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hz₁S : z₁ ∈ S := ⟨hθ₀L, cwPt_mem_sphere θ₀⟩
  by_cases hS1 : S \ {z₁} = ∅
  · have hsub : piercedSegs k L ⊆ coveringArcs k z₁ := by
      intro s hs
      simp only [piercedSegs, Finset.mem_filter, Finset.mem_univ, true_and, segSet_def] at hs
      obtain ⟨θ, hθ, hθL⟩ := line_inter_cwArc_of_inter_segment (segStart_lt_segEnd hk s).le hL hs
      have hmem : cwPt θ ∈ S := ⟨hθL, cwPt_mem_sphere θ⟩
      have heq : cwPt θ = z₁ := by
        by_contra hne
        have hd : cwPt θ ∈ S \ {z₁} := ⟨hmem, by simpa using hne⟩
        rw [hS1] at hd; exact hd
      simp only [coveringArcs, Finset.mem_filter, Finset.mem_univ, true_and, cwArc_def]
      exact ⟨θ, hθ, heq⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans hz₁_card (by omega))
  · obtain ⟨z₂, hz₂S, hz₂_ne⟩ := Set.nonempty_iff_ne_empty.mpr hS1
    have hz₁₂ : z₂ ≠ z₁ := by simpa using hz₂_ne
    obtain ⟨a, b, hab⟩ := line_inter_sphere_subset_pair hL
    have hS_pair : S ⊆ {z₁, z₂} := by
      intro w hw
      have hwab := hab hw
      have hz1ab := hab hz₁S
      have hz2ab := hab hz₂S
      simp only [mem_insert_iff, mem_singleton_iff] at hwab hz1ab hz2ab ⊢
      rcases hz1ab with rfl | rfl <;> rcases hz2ab with rfl | rfl
      · exact absurd rfl hz₁₂
      · exact hwab
      · exact hwab.symm
      · exact absurd rfl hz₁₂
    have hsub : piercedSegs k L ⊆ coveringArcs k z₁ ∪ coveringArcs k z₂ := by
      intro s hs
      simp only [piercedSegs, Finset.mem_filter, Finset.mem_univ, true_and, segSet_def] at hs
      obtain ⟨θ, hθ, hθL⟩ := line_inter_cwArc_of_inter_segment (segStart_lt_segEnd hk s).le hL hs
      have hmem := hS_pair ⟨hθL, cwPt_mem_sphere θ⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hmem
      rw [Finset.mem_union]
      rcases hmem with h1 | h2
      · left
        simp only [coveringArcs, Finset.mem_filter, Finset.mem_univ, true_and, cwArc_def]
        exact ⟨θ, hθ, h1⟩
      · right
        simp only [coveringArcs, Finset.mem_filter, Finset.mem_univ, true_and, cwArc_def]
        exact ⟨θ, hθ, h2⟩
    calc (piercedSegs k L).card
        ≤ (coveringArcs k z₁ ∪ coveringArcs k z₂).card := Finset.card_le_card hsub
      _ ≤ (coveringArcs k z₁).card + (coveringArcs k z₂).card := Finset.card_union_le _ _
      _ ≤ 2 + 3 := Nat.add_le_add hz₁_card (card_coveringArcs_le_three_and_eq_pBase hk hz₂S.2).1
      _ = 5 := rfl

/-- For every `5 ≤ k`, `lowerBoundFamilySets k` cannot be pierced by `⌈k / 2⌉ - 1` lines. -/
theorem lowerBoundFamily_not_isPiercedByLines (k : ℕ) (hk : 5 ≤ k) :
    ¬ IsPiercedByLines (Nat.ceil ((k : ℝ) / 2) - 1) (lowerBoundFamilySets k) := by
  classical
  set a := Nat.ceil ((k : ℝ) / 2) - 1
  rw [isPiercedByLines_iff]
  rintro ⟨L, hL, hpierce⟩
  rw [lowerBoundFamilySets_eq_range_segSet hk] at hpierce
  obtain ⟨i₀, x₀, hx₀1, hx₀2⟩ := hpierce (segSet k ⟨0, by omega⟩) ⟨⟨0, by omega⟩, rfl⟩
  have ha_pos : 1 ≤ a := by
    have : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at i₀; exact i₀.elim0
    omega
  have hcover : (Finset.univ : Finset (Fin (3 * (k - 1)))) ⊆
      Finset.univ.biUnion (fun i : Fin a ↦ piercedSegs k (L i)) := by
    intro s _
    obtain ⟨i, x, hx1, hx2⟩ := hpierce (segSet k s) ⟨s, rfl⟩
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i,
      by simp only [piercedSegs, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨x, hx1, hx2⟩⟩
  have hsum_ge : 3 * (k - 1) ≤ ∑ i : Fin a, (piercedSegs k (L i)).card := by
    calc 3 * (k - 1) = (Finset.univ : Finset (Fin (3 * (k - 1)))).card := by simp
      _ ≤ (Finset.univ.biUnion (fun i : Fin a ↦ piercedSegs k (L i))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ i : Fin a, (piercedSegs k (L i)).card := Finset.card_biUnion_le
  have hi₀_mem : (⟨0, by omega⟩ : Fin (3 * (k - 1))) ∈ piercedSegs k (L i₀) := by
    simp only [piercedSegs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x₀, hx₀1, hx₀2⟩
  have hi₀_le5 : (piercedSegs k (L i₀)).card ≤ 5 :=
    card_piercedSegs_le_five_of_zero hk (hL i₀) hi₀_mem
  have hsum_le : ∑ i : Fin a, (piercedSegs k (L i)).card ≤ 5 + 6 * (a - 1) := by
    rw [← Finset.add_sum_erase Finset.univ (fun i : Fin a ↦ (piercedSegs k (L i)).card)
      (Finset.mem_univ i₀)]
    have hcard_er : (Finset.univ.erase i₀).card = a - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, (piercedSegs k (L i)).card ≤ 6 * (a - 1) := by
      calc ∑ i ∈ Finset.univ.erase i₀, (piercedSegs k (L i)).card
          ≤ ∑ _i ∈ Finset.univ.erase i₀, 6 :=
            Finset.sum_le_sum fun i _ ↦ card_piercedSegs_le_six hk (hL i)
        _ = 6 * (a - 1) := by rw [Finset.sum_const, hcard_er, smul_eq_mul, Nat.mul_comm]
    omega
  have hceil_lt : (Nat.ceil ((k : ℝ) / 2) : ℝ) < (k : ℝ) / 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h2ceil : 2 * Nat.ceil ((k : ℝ) / 2) ≤ k + 1 := by
    have hlt : (2 * Nat.ceil ((k : ℝ) / 2) : ℝ) < (k + 2 : ℝ) := by linarith
    have hnat : 2 * Nat.ceil ((k : ℝ) / 2) < k + 2 := by exact_mod_cast hlt
    omega
  omega

/-! ### 7. General-position singletons for even $k$, $k = 4$, and lower bound on $L(k)$ -/

/-- The `i`-th singleton convex body on the unit circle among `k - 1` equidistant points. -/
noncomputable def evenPointBody (k : ℕ) (i : Fin (k - 1)) :
    ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
  singletonConvexBody (circlePt ((i.1 : ℝ) / (k - 1 : ℕ)))

/-- The family of `k - 1` unit-circle singleton convex bodies in general position. -/
noncomputable def evenPointFamily (k : ℕ) : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))) :=
  Set.range (evenPointBody k)

/-- Definitional unfolding of `evenPointFamily`. -/
lemma evenPointFamily_def (k : ℕ) :
    evenPointFamily k = Set.range (evenPointBody k) := by rfl

private lemma evenPointSet_injective {k : ℕ} (hk : 4 ≤ k) :
    Function.Injective
      (fun i : Fin (k - 1) ↦ (evenPointBody k i : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro i j hij
  have hpt : circlePt ((i.1 : ℝ) / (k - 1 : ℕ)) = circlePt ((j.1 : ℝ) / (k - 1 : ℕ)) := by
    have hmem : circlePt ((i.1 : ℝ) / (k - 1 : ℕ)) ∈
        ({circlePt ((j.1 : ℝ) / (k - 1 : ℕ))} : Set (EuclideanSpace ℝ (Fin 2))) := by
      simpa [evenPointBody] using Set.ext_iff.mp hij (circlePt ((i.1 : ℝ) / (k - 1 : ℕ))) |>.mp
        (by simp [evenPointBody])
    simpa using hmem
  have hden : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hIco : ∀ r : Fin (k - 1), (r.1 : ℝ) / (k - 1 : ℕ) ∈ Ico (0 : ℝ) 1 := fun r ↦
    ⟨div_nonneg (Nat.cast_nonneg _) hden.le,
      (div_lt_one hden).mpr (by exact_mod_cast r.isLt)⟩
  have heq := circlePt_injOn_Ico 0 (by simpa using hIco i) (by simpa using hIco j) hpt
  have hnum : (i.1 : ℝ) = (j.1 : ℝ) := (div_left_inj₀ hden.ne').mp heq
  ext
  exact_mod_cast hnum

/-- For every `4 ≤ k`, `evenPointFamily k` has only `k - 1` sets and is therefore $C(k)$-free. -/
theorem evenPointFamily_isCkFree (k : ℕ) (hk : 4 ≤ k) :
    IsCkFree k ((↑) '' evenPointFamily k) := by
  rw [isCkFree_def]
  rintro ⟨F, hF, hCk⟩
  have hinj : Function.Injective F := ((isCk_of_four_le_iff hk F).mp hCk).1
  have hchoose : ∀ r : Fin k, ∃ i : Fin (k - 1),
      F r = (evenPointBody k i : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro r
    rcases hF r with ⟨K, ⟨i, rfl⟩, hK⟩
    exact ⟨i, hK.symm⟩
  choose idx hidx using hchoose
  have hidx_inj : Function.Injective idx := by
    intro r₁ r₂ hr
    apply hinj
    rw [hidx r₁, hidx r₂, hr]
  have hle := Fintype.card_le_of_injective idx hidx_inj
  simp only [Fintype.card_fin] at hle
  omega

/-- For even `4 ≤ k`, `evenPointFamily k` is not pierced by `⌈k / 2⌉ - 1` lines. -/
theorem evenPointFamily_not_isPiercedByLines (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ¬ IsPiercedByLines (Nat.ceil ((k : ℝ) / 2) - 1) ((↑) '' evenPointFamily k) := by
  classical
  rcases heven with ⟨q, rfl⟩
  have hq : 2 ≤ q := by omega
  have hceil : Nat.ceil (((q + q : ℕ) : ℝ) / 2) = q := by
    have hdiv : ((q + q : ℕ) : ℝ) / 2 = (q : ℝ) := by push_cast; ring
    rw [hdiv, Nat.ceil_natCast]
  rw [hceil, isPiercedByLines_iff]
  rintro ⟨L, hL, hpierce⟩
  let hit : Fin (q - 1) → Finset (Fin (q + q - 1)) := fun j ↦
    Finset.univ.filter fun i ↦ circlePt ((i.1 : ℝ) / (q + q - 1 : ℕ)) ∈ L j
  have hhit_le : ∀ j : Fin (q - 1), (hit j).card ≤ 2 := by
    intro j
    obtain ⟨a, b, hab⟩ := line_inter_sphere_subset_pair (hL j)
    let P : Finset (EuclideanSpace ℝ (Fin 2)) := {a, b}
    let pt : Fin (q + q - 1) → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ circlePt ((i.1 : ℝ) / (q + q - 1 : ℕ))
    have hpt_inj : Function.Injective pt := by
      intro i₁ i₂ h
      exact evenPointSet_injective hk (by simp [evenPointBody, pt, h])
    have himg : (hit j).image pt ⊆ P := by
      intro z hz
      rw [Finset.mem_image] at hz
      rcases hz with ⟨i, hi, rfl⟩
      simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hmem := hab ⟨hi, circlePt_mem_sphere _⟩
      simpa [P] using hmem
    calc (hit j).card = ((hit j).image pt).card :=
          (Finset.card_image_of_injective _ hpt_inj).symm
      _ ≤ P.card := Finset.card_le_card himg
      _ ≤ 2 := Finset.card_insert_le a {b}
  have hcover : (Finset.univ : Finset (Fin (q + q - 1))) ⊆ Finset.univ.biUnion hit := by
    intro i _
    obtain ⟨j, x, hx1, hx2⟩ := hpierce (evenPointBody (q + q) i)
      ⟨evenPointBody (q + q) i, ⟨i, rfl⟩, rfl⟩
    have hxeq : x = circlePt ((i.1 : ℝ) / (q + q - 1 : ℕ)) := by
      simpa [evenPointBody] using hx1
    have hxL : circlePt ((i.1 : ℝ) / (q + q - 1 : ℕ)) ∈ L j := hxeq ▸ SetLike.mem_coe.mp hx2
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxL⟩⟩
  have hsum : q + q - 1 ≤ 2 * (q - 1) := by
    calc q + q - 1 = (Finset.univ : Finset (Fin (q + q - 1))).card := by simp
      _ ≤ (Finset.univ.biUnion hit).card := Finset.card_le_card hcover
      _ ≤ ∑ j : Fin (q - 1), (hit j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin (q - 1), 2 := Finset.sum_le_sum fun j _ ↦ hhit_le j
      _ = 2 * (q - 1) := by simp [Nat.mul_comm]
  omega

/-- Explicit finite nonempty $C(4)$-free family of planar convex bodies that has no single-line
transversal. -/
theorem exists_isCkFree_four_not_isPiercedByLines_one :
    ∃ ℱ : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))),
      ℱ.Finite ∧ ℱ.Nonempty ∧ IsCkFree 4 ((↑) '' ℱ) ∧ ¬ IsPiercedByLines 1 ((↑) '' ℱ) := by
  refine ⟨evenPointFamily 4, Set.finite_range _,
    ⟨evenPointBody 4 ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩,
    evenPointFamily_isCkFree 4 le_rfl, ?_⟩
  have hnot := evenPointFamily_not_isPiercedByLines 4 le_rfl ⟨2, rfl⟩
  have hceil : Nat.ceil (((4 : ℕ) : ℝ) / 2) - 1 = 1 := by
    rw [show ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  rwa [hceil] at hnot

/-- For every `4 ≤ k`, there exists a finite nonempty $C(k)$-free family of planar convex bodies
that is not pierced by `⌈k / 2⌉ - 1` lines. -/
theorem exists_isCkFree_not_isPiercedByLines (k : ℕ) (hk : 4 ≤ k) :
    ∃ ℱ : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))),
      ℱ.Finite ∧ ℱ.Nonempty ∧ IsCkFree k ((↑) '' ℱ) ∧
        ¬ IsPiercedByLines (Nat.ceil ((k : ℝ) / 2) - 1) ((↑) '' ℱ) := by
  rcases eq_or_lt_of_le hk with rfl | hk5
  · obtain ⟨ℱ, hfin, hne, hfree, hnot⟩ := exists_isCkFree_four_not_isPiercedByLines_one
    have hceil : Nat.ceil (((4 : ℕ) : ℝ) / 2) - 1 = 1 := by
      rw [show ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
    exact ⟨ℱ, hfin, hne, hfree, by rwa [hceil]⟩
  · refine ⟨lowerBoundFamily k, lowerBoundFamily_finite k, ?_, ?_, ?_⟩
    · rw [lowerBoundFamily_eq_range_segBody hk5]
      exact ⟨segBody k ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩
    · rw [← lowerBoundFamilySets_def]
      exact lowerBoundFamily_isCkFree k hk5
    · rw [← lowerBoundFamilySets_def]
      exact lowerBoundFamily_not_isPiercedByLines k hk5

/-- Lower bound on any uniform piercing count: for `4 ≤ k`, if every $C(k)$-free family of planar
convex bodies can be pierced by `n` lines, then `⌈k / 2⌉ ≤ n`. -/
theorem lowerBound_of_forall_isPiercedByLines {k n : ℕ} (hk : 4 ≤ k)
    (hn : ∀ ℱ : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))),
      IsCkFree k ((↑) '' ℱ) → IsPiercedByLines n ((↑) '' ℱ)) :
    Nat.ceil ((k : ℝ) / 2) ≤ n := by
  by_contra hlt
  push Not at hlt
  have hceil_pos : 0 < Nat.ceil ((k : ℝ) / 2) := Nat.ceil_pos.mpr (by positivity)
  have hn_le : n ≤ Nat.ceil ((k : ℝ) / 2) - 1 := by omega
  obtain ⟨ℱ, -, -, hfree, hnot⟩ := exists_isCkFree_not_isPiercedByLines k hk
  exact hnot ((hn ℱ hfree).of_le hn_le)

private lemma coe_evenPointBody (k : ℕ) (i : Fin (k - 1)) :
    (evenPointBody k i : Set (EuclideanSpace ℝ (Fin 2))) =
      {circlePt ((i.1 : ℝ) / (k - 1 : ℕ))} := by
  rw [evenPointBody, coe_singletonConvexBody]

private lemma evenPoint_k4_not_isTightTriple :
    ¬ IsTightTriple
      (evenPointBody 4 ⟨0, by omega⟩ : Set (EuclideanSpace ℝ (Fin 2)))
      (evenPointBody 4 ⟨1, by omega⟩ : Set (EuclideanSpace ℝ (Fin 2)))
      (evenPointBody 4 ⟨2, by omega⟩ : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_evenPointBody, coe_evenPointBody, coe_evenPointBody, isTightTriple_def]
  set a : EuclideanSpace ℝ (Fin 2) := circlePt (((0 : ℕ) : ℝ) / (4 - 1 : ℕ))
  set b : EuclideanSpace ℝ (Fin 2) := circlePt (((1 : ℕ) : ℝ) / (4 - 1 : ℕ))
  set c : EuclideanSpace ℝ (Fin 2) := circlePt (((2 : ℕ) : ℝ) / (4 - 1 : ℕ))
  rintro ⟨p, ⟨hpab, hpbc⟩, hpca⟩
  have hseg : ∀ x y : EuclideanSpace ℝ (Fin 2),
      convexHull ℝ ({x} ∪ {y}) ⊆ segment ℝ x y := fun x y ↦
    convexHull_min (Set.union_subset
      (Set.singleton_subset_iff.mpr (left_mem_segment ℝ x y))
      (Set.singleton_subset_iff.mpr (right_mem_segment ℝ x y))) (convex_segment x y)
  have hpab' : p ∈ segment ℝ a b := hseg a b hpab
  have hpbc' : p ∈ segment ℝ b c := hseg b c hpbc
  have hpca' : p ∈ segment ℝ c a := hseg c a hpca
  rw [segment_eq_image'] at hpab' hpbc' hpca'
  obtain ⟨t, _, hpt⟩ := hpab'
  obtain ⟨s, _, hps⟩ := hpbc'
  have hcross0 : EuclideanGeometry.planarCross (b - a) (p - a) = 0 := by
    have hsub : p - a = t • (b - a) := by
      rw [← hpt]
      module
    rw [hsub, EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_self,
      mul_zero]
  have hcross1 : EuclideanGeometry.planarCross (b - a) (p - a) =
      s * EuclideanGeometry.planarCross (b - a) (c - a) := by
    have hsub : p - a = (1 - s) • (b - a) + s • (c - a) := by
      rw [← hps]
      module
    rw [hsub, EuclideanGeometry.planarCross_add_right, EuclideanGeometry.planarCross_smul_right,
      EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_self,
      mul_zero, zero_add]
  have ha0 : a = circlePt 0 := by
    dsimp [a]
    norm_num
  have hb1 : b = circlePt (1 / 3) := by
    dsimp [b]
    norm_num
  have hc2 : c = circlePt (2 / 3) := by
    dsimp [c]
  have hc_left : 0 < EuclideanGeometry.planarCross (b - a) (c - a) := by
    rw [ha0, hb1, hc2]
    exact mem_openLeftHalf_iff.mp (circlePt_mem_openLeftHalf
      (α := 0) (β := 1 / 3) (γ := 2 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hs0 : s = 0 :=
    (mul_eq_zero.mp (hcross1.symm.trans hcross0)).resolve_right hc_left.ne'
  have hpb : p = b := by
    rw [← hps, hs0]
    simp
  rw [hpb] at hpca'
  obtain ⟨u, _, hbu⟩ := hpca'
  have hcross2 : EuclideanGeometry.planarCross (a - c) (b - c) = 0 := by
    have hsub : b - c = u • (a - c) := by
      rw [← hbu]
      module
    rw [hsub, EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_self,
      mul_zero]
  have ha1 : a = circlePt 1 := by
    rw [ha0, ← circlePt_add_one 0, zero_add]
  have hb4 : b = circlePt (4 / 3) := by
    rw [hb1, ← circlePt_add_one (1 / 3)]
    norm_num
  have hb_left : 0 < EuclideanGeometry.planarCross (a - c) (b - c) := by
    rw [ha1, hb4, hc2]
    exact mem_openLeftHalf_iff.mp (circlePt_mem_openLeftHalf
      (α := 2 / 3) (β := 1) (γ := 4 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  linarith

private lemma evenPoint_seg_disjoint_of_lt {m : ℕ} [NeZero m] (hm : 4 ≤ m) {i j : Fin m}
    (hij_lt : i.1 < j.1)
    (hij : Disjoint ({i, i + 1} : Finset (Fin m)) ({j, j + 1} : Finset (Fin m))) :
    Disjoint
      (segment ℝ (circlePt ((i.1 : ℝ) / (m : ℝ)))
        (circlePt (((i.1 + 1 : ℕ) : ℝ) / (m : ℝ))))
      (segment ℝ (circlePt ((j.1 : ℝ) / (m : ℝ)))
        (circlePt (((j.1 + 1 : ℕ) : ℝ) / (m : ℝ)))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hi1_lt_j : i.1 + 1 < j.1 := by
    have hij_ne : i + 1 ≠ j := fun h ↦
      Finset.disjoint_left.mp hij
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self (i + 1)))
        (h ▸ Finset.mem_insert_self j {j + 1})
    have hi1_val : (i + 1).1 = i.1 + 1 := by
      rw [← cyclicSucc_eq_add_one (by omega : 2 ≤ m), cyclicSucc_val,
        Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    have hj_lt : j.1 < m := j.isLt
    by_contra hle
    have heq : i.1 + 1 = j.1 := by omega
    exact hij_ne (Fin.ext (hi1_val.trans heq))
  have hj1_lt_im : j.1 + 1 < i.1 + m := by
    have hj_lt : j.1 < m := j.isLt
    rcases lt_or_eq_of_le (by omega : j.1 + 1 ≤ m) with hlt | heq
    · omega
    · have hj1_ne : j + 1 ≠ i := fun h ↦
        Finset.disjoint_left.mp hij (h ▸ Finset.mem_insert_self i {i + 1})
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self (j + 1)))
      have hj1_val : (j + 1).1 = 0 := by
        rw [← cyclicSucc_eq_add_one (by omega : 2 ≤ m), cyclicSucc_val, heq, Nat.mod_self]
      have hi0 : i.1 ≠ 0 := fun h ↦
        hj1_ne (Fin.ext (hj1_val.trans h.symm))
      omega
  have h1 : (i.1 : ℝ) / (m : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) / (m : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega : i.1 ≤ i.1 + 1)) hm_pos.le
  have h2 : ((i.1 + 1 : ℕ) : ℝ) / (m : ℝ) < (j.1 : ℝ) / (m : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hi1_lt_j) hm_pos
  have h3 : (j.1 : ℝ) / (m : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) / (m : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j.1 ≤ j.1 + 1)) hm_pos.le
  have h4 : ((j.1 + 1 : ℕ) : ℝ) / (m : ℝ) < (i.1 : ℝ) / (m : ℝ) + 1 := by
    rw [div_add_one hm_pos.ne']
    have hsum : (i.1 : ℝ) + (m : ℝ) = ((i.1 + m : ℕ) : ℝ) := by push_cast; ring
    rw [hsum]
    exact div_lt_div_of_pos_right (by exact_mod_cast hj1_lt_im) hm_pos
  exact disjoint_segment_of_cyclic h1 h2 h3 h4

/-- For every `4 ≤ k`, `evenPointFamily k` is not $C(k - 1)$-free (`main.tex:134`): together with
`evenPointFamily_isCkFree`, this yields a $C(k)$-free family that is not $C(k - 1)$-free. -/
theorem evenPointFamily_not_isCkFree_pred (k : ℕ) (hk : 4 ≤ k) :
    ¬ IsCkFree (k - 1) ((↑) '' evenPointFamily k) := by
  rw [isCkFree_def]
  push Not
  refine ⟨fun i ↦ (evenPointBody k i : Set (EuclideanSpace ℝ (Fin 2))),
    fun i ↦ ⟨evenPointBody k i, ⟨i, rfl⟩, rfl⟩, ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk5
  · change IsCk 3 fun i : Fin 3 ↦ (evenPointBody 4 i : Set (EuclideanSpace ℝ (Fin 2)))
    rw [isCk_three_iff]
    refine ⟨evenPointSet_injective hk, fun i j hij ↦ ?_, evenPoint_k4_not_isTightTriple⟩
    dsimp only
    rw [coe_evenPointBody, coe_evenPointBody, Set.disjoint_singleton]
    intro hpt
    apply hij
    apply evenPointSet_injective hk
    dsimp only
    rw [coe_evenPointBody, coe_evenPointBody, hpt]
  · have hm4 : 4 ≤ k - 1 := by omega
    have : NeZero (k - 1) := ⟨by omega⟩
    rw [isCk_of_four_le_iff_add hm4]
    refine ⟨evenPointSet_injective hk, fun i j hij ↦ ?_⟩
    have hsucc_pt : ∀ r : Fin (k - 1),
        circlePt (((r + 1).1 : ℝ) / (k - 1 : ℕ)) =
          circlePt (((r.1 + 1 : ℕ) : ℝ) / (k - 1 : ℕ)) := fun r ↦ by
      have hr_lt : r.1 < k - 1 := r.isLt
      rcases lt_or_eq_of_le (by omega : r.1 + 1 ≤ k - 1) with hlt | heq
      · have hval : (r + 1).1 = r.1 + 1 := by
          rw [← cyclicSucc_eq_add_one (by omega : 2 ≤ k - 1), cyclicSucc_val,
            Nat.mod_eq_of_lt hlt]
        rw [hval]
      · have hval : (r + 1).1 = 0 := by
          rw [← cyclicSucc_eq_add_one (by omega : 2 ≤ k - 1), cyclicSucc_val, heq, Nat.mod_self]
        have hden : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hval, Nat.cast_zero, zero_div, heq, div_self hden, ← circlePt_add_one 0, zero_add]
    have hsub_seg : ∀ r : Fin (k - 1),
        convexHull ℝ ((evenPointBody k r : Set (EuclideanSpace ℝ (Fin 2))) ∪
          (evenPointBody k (r + 1) : Set (EuclideanSpace ℝ (Fin 2)))) ⊆
          segment ℝ (circlePt ((r.1 : ℝ) / (k - 1 : ℕ)))
            (circlePt (((r.1 + 1 : ℕ) : ℝ) / (k - 1 : ℕ))) := fun r ↦ by
      rw [coe_evenPointBody, coe_evenPointBody, hsucc_pt r]
      exact convexHull_min (Set.union_subset
        (Set.singleton_subset_iff.mpr (left_mem_segment ℝ _ _))
        (Set.singleton_subset_iff.mpr (right_mem_segment ℝ _ _))) (convex_segment _ _)
    have hij_ne : i ≠ j := fun h ↦
      Finset.disjoint_left.mp hij (Finset.mem_insert_self i {i + 1})
        (h ▸ Finset.mem_insert_self j {j + 1})
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
    · exact (evenPoint_seg_disjoint_of_lt hm4 hlt hij).mono (hsub_seg i) (hsub_seg j)
    · exact (evenPoint_seg_disjoint_of_lt hm4 hgt hij.symm).symm.mono (hsub_seg i) (hsub_seg j)

/-! ### 8. Literal `main.tex:182` $[p_{10}, p_{12}]$ counterexample at $k = 5$ -/

/-- The `j`-th segment of the literal `main.tex:182` third family $\mathcal{F}_3$ at `k = 5`,
which prints $[p_{10}, p_{12}]$ instead of $[p_9, p_{11}]$. -/
noncomputable def literalF3SegFive (j : Fin 4) : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
  if j.1 = 0 then segmentConvexBody (pRight 5 3) (pBase 5 5)
  else if j.1 = 1 then segmentConvexBody (pBase 5 6) (pBase 5 8)
  else if j.1 = 2 then segmentConvexBody (pBase 5 10) (pBase 5 12)
  else segmentConvexBody (pBase 5 12) (pLeft 5 2)

/-- Definitional unfolding of `literalF3SegFive`. -/
lemma literalF3SegFive_def (j : Fin 4) :
    literalF3SegFive j =
      if j.1 = 0 then segmentConvexBody (pRight 5 3) (pBase 5 5)
      else if j.1 = 1 then segmentConvexBody (pBase 5 6) (pBase 5 8)
      else if j.1 = 2 then segmentConvexBody (pBase 5 10) (pBase 5 12)
      else segmentConvexBody (pBase 5 12) (pLeft 5 2) := by
  rfl

/-- The literal `main.tex:182` third chord family $\mathcal{F}_3$ at `k = 5`. -/
noncomputable def literalF3Five : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))) :=
  Set.range literalF3SegFive

/-- Definitional unfolding of `literalF3Five`. -/
lemma literalF3Five_def : literalF3Five = Set.range literalF3SegFive := by
  rfl

/-- The literal `main.tex:182` lower-bound family $\mathcal{F}_1 \cup \mathcal{F}_2 \cup
\mathcal{F}_3$ at `k = 5` using `[p_{10}, p_{12}]`. -/
noncomputable def literalLowerBoundFamilyFive :
    Set (ConvexBody (EuclideanSpace ℝ (Fin 2))) :=
  F1 5 ∪ F2 5 ∪ literalF3Five

/-- Definitional unfolding of `literalLowerBoundFamilyFive`. -/
lemma literalLowerBoundFamilyFive_def :
    literalLowerBoundFamilyFive = F1 5 ∪ F2 5 ∪ literalF3Five := by
  rfl

private lemma cwPt_segment_inter_of_cyclic {α₁ α₂ β₁ β₂ : ℝ}
    (h1 : α₁ < α₂) (h2 : α₂ < β₁) (h3 : β₁ < β₂) (h4 : β₂ < α₁ + 1) :
    ∃ O, O ∈ segment ℝ (cwPt α₁) (cwPt β₁) ∧ O ∈ segment ℝ (cwPt α₂) (cwPt β₂) := by
  obtain ⟨O, ⟨hO1, hO2⟩, -⟩ := exists_mem_openSegment_inter_of_cyclic
    (α₁ := -β₂) (α₂ := -β₁) (β₁ := -α₂) (β₂ := -α₁)
    (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨O, ?_, ?_⟩
  · rw [cwPt_def, cwPt_def, segment_symm]
    exact openSegment_subset_segment ℝ _ _ hO2
  · rw [cwPt_def, cwPt_def, segment_symm]
    exact openSegment_subset_segment ℝ _ _ hO1

private lemma pBase_five_eq (i : ℕ) :
    pBase 5 i = cwPt ((6 * ((i - 1 : ℕ) : ℝ)) / 72) := by
  rw [pBase_def, baseAngle_def]
  congr 1
  norm_num
  ring

private lemma pLeft_five_eq (i : ℕ) :
    pLeft 5 i = cwPt ((6 * ((i - 1 : ℕ) : ℝ) - 1) / 72) := by
  rw [pLeft_def, baseAngle_def, perturbEps_def]
  congr 1
  norm_num
  ring

private lemma pRight_five_eq (i : ℕ) :
    pRight 5 i = cwPt ((6 * ((i - 1 : ℕ) : ℝ) + 1) / 72) := by
  rw [pRight_def, baseAngle_def, perturbEps_def]
  congr 1
  norm_num
  ring

/-- The literal `main.tex:182` family at `k = 5` (with `[p_{10}, p_{12}]` before
`[p_{3(k-1)-3}, p_{3(k-1)-1}]`) is pierced by `⌈5 / 2⌉ - 1 = 2` lines: the line through
`p_5` and `p_{12}` and the line through `p_3^\ell` and `p_8`. -/
theorem literalLowerBoundFamilyFive_isPiercedByLines_two :
    IsPiercedByLines (Nat.ceil ((5 : ℝ) / 2) - 1)
      ((↑) '' literalLowerBoundFamilyFive) := by
  have hceil : Nat.ceil ((5 : ℝ) / 2) - 1 = 2 := by
    have h1 : 2 < Nat.ceil ((5 : ℝ) / 2) := Nat.lt_ceil.mpr (by norm_num)
    have h2 : Nat.ceil ((5 : ℝ) / 2) ≤ 3 := Nat.ceil_le.mpr (by norm_num)
    omega
  rw [hceil, isPiercedByLines_iff]
  let L₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := lineThrough (pBase 5 5) (pBase 5 12)
  let L₁ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := lineThrough (pLeft 5 3) (pBase 5 8)
  have hL₀ : IsLine L₀ := by
    refine isLine_lineThrough fun heq ↦ ?_
    rw [pBase_five_eq, pBase_five_eq] at heq
    have hinj := cwPt_injOn_Ico 0
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ heq
    norm_num at hinj
  have hL₁ : IsLine L₁ := by
    refine isLine_lineThrough fun heq ↦ ?_
    rw [pLeft_five_eq, pBase_five_eq] at heq
    have hinj := cwPt_injOn_Ico 0
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ heq
    norm_num at hinj
  have hp4 : pBase 5 4 = cwPt (18 / 72) := by rw [pBase_five_eq]; norm_num
  have hp5 : pBase 5 5 = cwPt (24 / 72) := by rw [pBase_five_eq]; norm_num
  have hp6 : pBase 5 6 = cwPt (30 / 72) := by rw [pBase_five_eq]; norm_num
  have hp7 : pBase 5 7 = cwPt (36 / 72) := by rw [pBase_five_eq]; norm_num
  have hp8 : pBase 5 8 = cwPt (42 / 72) := by rw [pBase_five_eq]; norm_num
  have hp9 : pBase 5 9 = cwPt (48 / 72) := by rw [pBase_five_eq]; norm_num
  have hp11 : pBase 5 11 = cwPt (60 / 72) := by rw [pBase_five_eq]; norm_num
  have hp12 : pBase 5 12 = cwPt (66 / 72) := by rw [pBase_five_eq]; norm_num
  have hpL1 : pLeft 5 1 = cwPt (71 / 72) := by
    rw [pLeft_five_eq, ← cwPt_add_one]; norm_num
  have hpL3 : pLeft 5 3 = cwPt (11 / 72) := by rw [pLeft_five_eq]; norm_num
  have hpR2 : pRight 5 2 = cwPt (7 / 72) := by rw [pRight_five_eq]; norm_num
  refine ⟨![L₀, L₁], fun i ↦ by fin_cases i <;> [exact hL₀; exact hL₁], ?_⟩
  rintro _ ⟨K, hK, rfl⟩
  rw [literalLowerBoundFamilyFive_def] at hK
  rcases hK with (h1 | h2) | h3
  · rw [F1_def] at h1
    rcases h1 with ⟨j, rfl⟩
    fin_cases j
    · rw [F1Seg_def]
      simp only [↓reduceIte, coe_segmentConvexBody]
      refine ⟨1, pLeft 5 3, right_mem_segment ℝ _ _, ?_⟩
      simpa [L₁] using left_mem_lineThrough (pLeft 5 3) (pBase 5 8)
    · rw [F1Seg_def]
      simp only [Nat.one_ne_zero, ↓reduceIte, coe_segmentConvexBody]
      obtain ⟨O, hO1, hO2⟩ := cwPt_segment_inter_of_cyclic
        (α₁ := 18 / 72) (α₂ := 24 / 72) (β₁ := 30 / 72) (β₂ := 66 / 72)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨0, O, ?_, segment_subset_lineThrough _ _ ?_⟩
      · rw [hp4, hp6]; exact hO1
      · rw [hp5, hp12]; exact hO2
    · rw [F1Seg_def]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, coe_segmentConvexBody]
      obtain ⟨O, hO1, hO2⟩ := cwPt_segment_inter_of_cyclic
        (α₁ := 11 / 72) (α₂ := 36 / 72) (β₁ := 42 / 72) (β₂ := 48 / 72)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨1, O, ?_, segment_subset_lineThrough _ _ ?_⟩
      · rw [hp7, hp9]; exact hO2
      · rw [hpL3, hp8]; exact hO1
    · rw [F1Seg_def]
      simp only [Nat.reduceEqDiff, ↓reduceIte, coe_segmentConvexBody]
      refine ⟨0, pBase 5 12, right_mem_segment ℝ _ _, ?_⟩
      simpa [L₀] using right_mem_lineThrough (pBase 5 5) (pBase 5 12)
  · rw [F2_def] at h2
    rcases h2 with ⟨j, rfl⟩
    fin_cases j
    · rw [F2Seg_def]
      simp only [↓reduceIte, coe_segmentConvexBody]
      obtain ⟨O, hO1, hO2⟩ := cwPt_segment_inter_of_cyclic
        (α₁ := 7 / 72) (α₂ := 11 / 72) (β₁ := 18 / 72) (β₂ := 42 / 72)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨1, O, ?_, segment_subset_lineThrough _ _ ?_⟩
      · rw [hpR2, hp4]; exact hO1
      · rw [hpL3, hp8]; exact hO2
    · rw [F2Seg_def]
      simp only [Nat.one_ne_zero, ↓reduceIte, Nat.reduceSub, Nat.one_lt_ofNat,
        coe_segmentConvexBody]
      refine ⟨0, pBase 5 5, left_mem_segment ℝ _ _, ?_⟩
      simpa [L₀] using left_mem_lineThrough (pBase 5 5) (pBase 5 12)
    · rw [F2Seg_def]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub, Nat.lt_add_one,
        coe_segmentConvexBody]
      refine ⟨1, pBase 5 8, left_mem_segment ℝ _ _, ?_⟩
      simpa [L₁] using right_mem_lineThrough (pLeft 5 3) (pBase 5 8)
    · rw [F2Seg_def]
      simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.reduceSub, lt_self_iff_false,
        coe_segmentConvexBody]
      obtain ⟨O, hO1, hO2⟩ := cwPt_segment_inter_of_cyclic
        (α₁ := 24 / 72) (α₂ := 60 / 72) (β₁ := 66 / 72) (β₂ := 71 / 72)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨0, O, ?_, segment_subset_lineThrough _ _ ?_⟩
      · rw [hp11, hpL1]; exact hO2
      · rw [hp5, hp12]; exact hO1
  · rw [literalF3Five_def] at h3
    rcases h3 with ⟨j, rfl⟩
    fin_cases j
    · rw [literalF3SegFive_def]
      simp only [↓reduceIte, coe_segmentConvexBody]
      refine ⟨0, pBase 5 5, right_mem_segment ℝ _ _, ?_⟩
      simpa [L₀] using left_mem_lineThrough (pBase 5 5) (pBase 5 12)
    · rw [literalF3SegFive_def]
      simp only [Nat.one_ne_zero, ↓reduceIte, coe_segmentConvexBody]
      refine ⟨1, pBase 5 8, right_mem_segment ℝ _ _, ?_⟩
      simpa [L₁] using right_mem_lineThrough (pLeft 5 3) (pBase 5 8)
    · rw [literalF3SegFive_def]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, coe_segmentConvexBody]
      refine ⟨0, pBase 5 12, right_mem_segment ℝ _ _, ?_⟩
      simpa [L₀] using right_mem_lineThrough (pBase 5 5) (pBase 5 12)
    · rw [literalF3SegFive_def]
      simp only [Nat.reduceEqDiff, ↓reduceIte, coe_segmentConvexBody]
      refine ⟨0, pBase 5 12, left_mem_segment ℝ _ _, ?_⟩
      simpa [L₀] using right_mem_lineThrough (pBase 5 5) (pBase 5 12)

end Papers.arxiv_2204_10490
