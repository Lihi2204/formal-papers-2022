module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sviatlana Kniahnitskaya, Michele Ortiz,
   Olivia Ramirez, Katharine Shultis, Hays Whitlatch, "Counting Power Domination Sets in
   Complete m-ary Trees", arXiv:2201.09111, https://arxiv.org/abs/2201.09111. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09111.MainTheorem

import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Worked Example ($N(2, 2, 4) = 33$), Figure 2 Characterization, and Complexity Analysis

Formalizes Section 2's concrete worked example (`Example 1`, Figure 2) and computational complexity
argument from Kniahnitskaya, Ortiz, Ramirez, Shultis, and Whitlatch (`arXiv:2201.09111`):

1. **Worked Example (`Example 1`)**: proves the five explicit bracket evaluations at
   $(m, h) = (2, 1)$ and $k \in \{3, 4\}$ (`11`, `4`, `6`, `12`, `0`), recovers
   `(completeMaryTree 2 2).powerDomCount 4 = 33`, and verifies the concrete random-subset
   probability `33 / 35`.
2. **Figure 2 complement characterization**: defines the two non-power-dominating 4-element
   subsets `fig2BadSet 0` and `fig2BadSet 1` of `completeMaryTree 2 2` (root plus one complete
   height-1 branch), proves via `ZerosPersist` and height-1 classifications that
   `powerDominatingSetsOfCard (completeMaryTree 2 2) 4 = Finset.univ.powersetCard 4 \
   {fig2BadSet 0, fig2BadSet 1}`, giving `7.choose 4 - 2 = 33`.
3. **Constructive evaluators and complexity analysis**: proves the constructive partition
   enumeration `partitionList` matches `Nat.Partition.exactPartsCount` with recursion tree size
   `partitionRecSteps k m ≤ Fintype.card (CompleteMaryVert 2 k) = 2 ^ (k + 1) - 1 < 2 ^ (k + 1)`,
   establishes the exact bijection between `monotonePairFinset m l k` and bounded-part partition
   pairs enumerated by `partitionList` (`card_monotonePairFinset_eq_partitionList`), derives the
   exponential term-count bound `(monotonePairFinset m l k).card ≤ (k + 1) * 2 ^ k` from
   `Fintype.card (Nat.Partition n) ≤ 2 ^ (n - 1)`, exhibits computable dynamic-programming
   evaluators `helpCountComp`, `exitCountComp`, `bracketSumComp`, and `powerDomCountComp` proved
   equal to `helpCount`, `exitCount`, `bracketSum`, and `(completeMaryTree m h).powerDomCount`, and
   bounds both the at-most-`2 * m + 1` bracket calls in Theorem 1 and the $2^{O(k)}$ cost of
   evaluating `bracketEvalAlgCost` and `powerDomRecAlgCost`.

## Main declarations

- **Example 1**: `Papers.arxiv_2201_09111.bracketSum_one_eq_monotonePairSum`,
  `Papers.arxiv_2201_09111.bracketSum_two_one_zero_four`,
  `Papers.arxiv_2201_09111.bracketSum_two_one_one_four`,
  `Papers.arxiv_2201_09111.bracketSum_two_one_zero_three`,
  `Papers.arxiv_2201_09111.bracketSum_two_one_one_three`,
  `Papers.arxiv_2201_09111.bracketSum_two_one_two_three`,
  `Papers.arxiv_2201_09111.powerDomCount_completeMaryTree_two_two_four`,
  `Papers.arxiv_2201_09111.prob_completeMaryTree_two_two_four`.
- **Figure 2**: `Papers.arxiv_2201_09111.fig2BadSet`,
  `Papers.arxiv_2201_09111.fig2BadSet_card`,
  `Papers.arxiv_2201_09111.fig2BadSet_zero_ne_one`,
  `Papers.arxiv_2201_09111.not_isPowerDominatingSet_fig2BadSet`,
  `Papers.arxiv_2201_09111.powerDominatingSetsOfCard_completeMaryTree_two_two_four`,
  `Papers.arxiv_2201_09111.powerDomCount_completeMaryTree_two_two_four_via_complement`.
- **Partitions and Complexity**: `Papers.arxiv_2201_09111.partitionList`,
  `Papers.arxiv_2201_09111.length_partitionList_eq_exactPartsCount`,
  `Papers.arxiv_2201_09111.partitionRecSteps`,
  `Papers.arxiv_2201_09111.partitionRecSteps_le_card_completeMaryVert`,
  `Papers.arxiv_2201_09111.partitionRecSteps_lt_two_pow`,
  `Papers.arxiv_2201_09111.card_partition_le_two_pow_pred`,
  `Papers.arxiv_2201_09111.card_partition_le_two_pow`,
  `Papers.arxiv_2201_09111.card_monotonePairFinset_eq_partitionList`,
  `Papers.arxiv_2201_09111.card_monotonePairFinset_le`,
  `Papers.arxiv_2201_09111.helpCountComp`,
  `Papers.arxiv_2201_09111.exitCountComp`,
  `Papers.arxiv_2201_09111.bracketSumComp`,
  `Papers.arxiv_2201_09111.powerDomCountComp`,
  `Papers.arxiv_2201_09111.helpCountComp_eq`,
  `Papers.arxiv_2201_09111.exitCountComp_eq`,
  `Papers.arxiv_2201_09111.bracketSumComp_eq`,
  `Papers.arxiv_2201_09111.powerDomCountComp_eq`,
  `Papers.arxiv_2201_09111.powerDomBracketCalls`,
  `Papers.arxiv_2201_09111.powerDomBracketCalls_le`,
  `Papers.arxiv_2201_09111.bracketEvalAlgCost`,
  `Papers.arxiv_2201_09111.bracketEvalAlgCost_two_zero_three_lt_one_three`,
  `Papers.arxiv_2201_09111.bracketEvalAlgCost_le_exp`,
  `Papers.arxiv_2201_09111.powerDomRecAlgCost`,
  `Papers.arxiv_2201_09111.powerDomRecAlgCost_le_exp`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2201.09111`, Section 2,
lines 470–555):
- Example 1 numerical calculation (lines 470–515): `bracketSum_two_one_*`,
  `powerDomCount_completeMaryTree_two_two_four`, `prob_completeMaryTree_two_two_four`.
- Figure 2 two non-power-dominating 4-element subsets (lines 516–549): `fig2BadSet`,
  `not_isPowerDominatingSet_fig2BadSet`,
  `powerDominatingSetsOfCard_completeMaryTree_two_two_four`,
  `powerDomCount_completeMaryTree_two_two_four_via_complement`.
- Complexity remarks (lines 551–555): `partitionList`,
  `length_partitionList_eq_exactPartsCount`, `partitionRecSteps`,
  `partitionRecSteps_le_card_completeMaryVert`, `partitionRecSteps_lt_two_pow`,
  `card_partition_le_two_pow_pred`, `card_monotonePairFinset_eq_partitionList`,
  `card_monotonePairFinset_le`, `powerDomCountComp`, `powerDomCountComp_eq`,
  `powerDomBracketCalls_le`, `bracketEvalAlgCost_le_exp`, `powerDomRecAlgCost_le_exp`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2201_09111

open SimpleGraph MeasureTheory

/-! ### 1. Example 1: Numerical Evaluation of $N(2, 2, 4) = 33$ -/

section ExampleOne

/-- At height `1`, `bracketSum m 1 l k` reduces to `monotonePairSum` with explicit closed-form
height-`1` weights when `2 ≤ m`. -/
theorem bracketSum_one_eq_monotonePairSum (m : ℕ) (hm : 2 ≤ m) (l : ℕ) (k : ℤ) :
    bracketSum m 1 l k =
      monotonePairSum (fun j : ℤ ↦ if j = (m : ℤ) - 1 then m else 0)
        (fun j : ℤ ↦ if j = m then m + 1 else chooseInt m (j - 1)) m l k := by
  have hH : helpCount m 1 = fun j : ℤ ↦ if j = (m : ℤ) - 1 then m else 0 :=
    funext (helpCount_one m hm)
  have hE : exitCount m 1 = fun j : ℤ ↦ if j = m then m + 1 else chooseInt m (j - 1) :=
    funext (exitCount_one m hm)
  rw [bracketSum_def, hH, hE]

/-- Example 1, summand 1: $\langle \mathcal{H}^0 \oplus \mathcal{E}^2 \rangle_{2,1}^4 = 11$. -/
theorem bracketSum_two_one_zero_four : bracketSum 2 1 0 4 = 11 := by
  rw [bracketSum_one_eq_monotonePairSum 2 (by decide)]
  decide

/-- Example 1, summand 2: $\langle \mathcal{H}^1 \oplus \mathcal{E}^1 \rangle_{2,1}^4 = 4$. -/
theorem bracketSum_two_one_one_four : bracketSum 2 1 1 4 = 4 := by
  rw [bracketSum_one_eq_monotonePairSum 2 (by decide)]
  decide

/-- Example 1, summand 3: $\langle \mathcal{H}^0 \oplus \mathcal{E}^2 \rangle_{2,1}^3 = 6$. -/
theorem bracketSum_two_one_zero_three : bracketSum 2 1 0 3 = 6 := by
  rw [bracketSum_one_eq_monotonePairSum 2 (by decide)]
  decide

/-- Example 1, summand 4: $\langle \mathcal{H}^1 \oplus \mathcal{E}^1 \rangle_{2,1}^3 = 12$. -/
theorem bracketSum_two_one_one_three : bracketSum 2 1 1 3 = 12 := by
  rw [bracketSum_one_eq_monotonePairSum 2 (by decide)]
  decide

/-- Example 1, summand 5: $\langle \mathcal{H}^2 \oplus \mathcal{E}^0 \rangle_{2,1}^3 = 0$. -/
theorem bracketSum_two_one_two_three : bracketSum 2 1 2 3 = 0 := by
  rw [bracketSum_one_eq_monotonePairSum 2 (by decide)]
  decide

/-- Example 1: $N(2, 2, 4) = 11 + 4 + 6 + 12 + 0 = 33$. -/
theorem powerDomCount_completeMaryTree_two_two_four :
    (completeMaryTree 2 2).powerDomCount 4 = 33 := by
  rw [powerDomCount_completeMaryTree_even 2 (by decide) (by decide) (by decide) 4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [bracketSum_two_one_zero_four, bracketSum_two_one_one_four,
    bracketSum_two_one_zero_three, bracketSum_two_one_one_three, bracketSum_two_one_two_three]

/-- Probability Corollary evaluated at $(m, h, k) = (2, 2, 4)$: a uniformly random $4$-vertex
subset of $T_{2,2}$ power-dominates with probability `33 / 35`. -/
theorem prob_completeMaryTree_two_two_four :
    (Measure.uniformOfFinset ((Finset.univ : Finset (CompleteMaryVert 2 2)).powersetCard 4)).real
        {S : Finset (CompleteMaryVert 2 2) |
          (completeMaryTree 2 2).IsPowerDominatingSet (S : Set (CompleteMaryVert 2 2))} =
      (33 : ℝ) / 35 := by
  rw [uniformOfFinset_isPowerDominatingSet_completeMaryTree_real (by decide) 2 4,
    powerDomCount_completeMaryTree_two_two_four]
  norm_num [Nat.choose]

end ExampleOne

/-! ### 2. Figure 2: Complement Characterization of $4$-Element Subsets of $T_{2,2}$ -/

section FigureTwo

/-- The two `4`-element subsets of `completeMaryTree 2 2` shown in Figure 2, consisting of the
root `r` and all three vertices of branch `i : Fin 2` (`{r, r_i, q_{i,0}, q_{i,1}}`). -/
def fig2BadSet (i : Fin 2) : Finset (CompleteMaryVert 2 2) :=
  { completeMaryRoot 2 2,
    completeMaryChild i (completeMaryRoot 2 1),
    completeMaryChild i (completeMaryChild 0 (completeMaryRoot 2 0)),
    completeMaryChild i (completeMaryChild 1 (completeMaryRoot 2 0)) }

/-- Each Figure 2 subset has cardinality `4`. -/
theorem fig2BadSet_card (i : Fin 2) : (fig2BadSet i).card = 4 := by
  fin_cases i <;> decide

/-- The two Figure 2 subsets are distinct. -/
theorem fig2BadSet_zero_ne_one : fig2BadSet 0 ≠ fig2BadSet 1 := by
  decide

private lemma other_fin2_ne (i : Fin 2) : (⟨1 - i.1, by omega⟩ : Fin 2) ≠ i := by
  fin_cases i <;> decide

private lemma not_isTypeI_or_isTypeII_two_one_empty :
    ¬ IsTypeI 2 1 (∅ : Set (Option (CompleteMaryVert 2 1))) ∧
      ¬ IsTypeII 2 1 (∅ : Set (Option (CompleteMaryVert 2 1))) := by
  rw [isTypeI_one_iff 2 (by decide) (by simp), isTypeII_one_iff 2 (by decide) (by simp)]
  refine ⟨?_, ?_⟩
  · push Not
    exact ⟨by simp, ⟨0, by decide⟩, by simp⟩
  · rintro ⟨_, i, _, huniq⟩
    have h0 := huniq 0 (by simp)
    have h1 := huniq 1 (by simp)
    exact Fin.zero_ne_one (h0.trans h1.symm)

private lemma branch_fig2BadSet_other_eq_empty (i : Fin 2) :
    (finsetCompleteMarySuccEquiv 2 1 (fig2BadSet i)).2 ⟨1 - i.1, by omega⟩ = ∅ := by
  have hne : (⟨1 - i.1, by omega⟩ : Fin 2) ≠ i := other_fin2_ne i
  ext v
  simp only [mem_finsetCompleteMarySuccEquiv_snd, Finset.notMem_empty, iff_false]
  intro hv
  simp only [fig2BadSet, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with h | h | h | h
  · exact completeMaryChild_ne_root _ _ h
  · exact hne (completeMaryChild_inj.mp h).1
  · exact hne (completeMaryChild_inj.mp h).1
  · exact hne (completeMaryChild_inj.mp h).1

/-- Neither Figure 2 subset `fig2BadSet i` is a power dominating set of `completeMaryTree 2 2`,
because its complementary branch receives `∅` (which is Type 0 on `extCompleteMaryTree 2 1`). -/
theorem not_isPowerDominatingSet_fig2BadSet (i : Fin 2) :
    ¬ (completeMaryTree 2 2).IsPowerDominatingSet
        (fig2BadSet i : Set (CompleteMaryVert 2 2)) := by
  intro hS
  have hbr := isTypeI_or_isTypeII_branch_of_complete 2 1 hS ⟨1 - i.1, by omega⟩
  rw [branch_fig2BadSet_other_eq_empty i] at hbr
  have hcoe : ((finsetOptionSomeEquiv 2 1 (∅ : Finset (CompleteMaryVert 2 1))).1 :
      Set (Option (CompleteMaryVert 2 1))) = ∅ := by
    simp [coe_finsetOptionSomeEquiv]
  rw [hcoe] at hbr
  exact hbr.elim not_isTypeI_or_isTypeII_two_one_empty.1 not_isTypeI_or_isTypeII_two_one_empty.2

private lemma two_one_vert_cases (v : CompleteMaryVert 2 1) :
    v = completeMaryRoot 2 1 ∨
      v = completeMaryChild 0 (completeMaryRoot 2 0) ∨
      v = completeMaryChild 1 (completeMaryRoot 2 0) := by
  rcases v with _ | ⟨j, w⟩
  · exact Or.inl rfl
  · cases w
    fin_cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private lemma isTypeI_of_two_le_card_two_one {T : Finset (CompleteMaryVert 2 1)}
    (hcard : 2 ≤ T.card) :
    IsTypeI 2 1 ((finsetOptionSomeEquiv 2 1 T).1 : Set (Option (CompleteMaryVert 2 1))) := by
  rw [isTypeI_one_iff 2 (by decide) (none_notMem_finsetOptionSomeEquiv 2 1 T)]
  by_cases hroot : completeMaryRoot 2 1 ∈ T
  · exact Or.inl (by simp [hroot])
  · right
    intro i
    simp only [Finset.mem_coe, mem_finsetOptionSomeEquiv]
    by_contra hi
    have hsub : T ⊆ {completeMaryChild ⟨1 - i.1, by omega⟩ (completeMaryRoot 2 0)} := by
      intro v hv
      rw [Finset.mem_singleton]
      rcases two_one_vert_cases v with rfl | h0 | h1
      · exact absurd hv hroot
      · fin_cases i
        · exact absurd (h0 ▸ hv) hi
        · exact h0
      · fin_cases i
        · exact h1
        · exact absurd (h1 ▸ hv) hi
    have hle : T.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    omega

private lemma isTypeI_or_isTypeII_of_nonempty_two_one {T : Finset (CompleteMaryVert 2 1)}
    (hne : T.Nonempty) :
    IsTypeI 2 1 ((finsetOptionSomeEquiv 2 1 T).1 : Set (Option (CompleteMaryVert 2 1))) ∨
      IsTypeII 2 1 ((finsetOptionSomeEquiv 2 1 T).1 : Set (Option (CompleteMaryVert 2 1))) := by
  rcases le_or_gt 2 T.card with hge | hlt
  · exact Or.inl (isTypeI_of_two_le_card_two_one hge)
  · have hc1 : T.card = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hne.card_pos
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
    rcases two_one_vert_cases v with rfl | rfl | rfl
    · left
      rw [isTypeI_one_iff 2 (by decide) (none_notMem_finsetOptionSomeEquiv 2 1 _)]
      exact Or.inl (by simp)
    · right
      rw [isTypeII_one_iff 2 (by decide) (none_notMem_finsetOptionSomeEquiv 2 1 _)]
      refine ⟨by simp, 1, by simp, fun j hj ↦ ?_⟩
      fin_cases j
      · exfalso; apply hj; simp
      · rfl
    · right
      rw [isTypeII_one_iff 2 (by decide) (none_notMem_finsetOptionSomeEquiv 2 1 _)]
      refine ⟨by simp, 0, by simp, fun j hj ↦ ?_⟩
      fin_cases j
      · rfl
      · exfalso; apply hj; simp

private lemma card_completeMaryVert_two_one : Fintype.card (CompleteMaryVert 2 1) = 3 := by
  rw [card_completeMaryVert_two]
  decide

private lemma eq_fig2BadSet_of_root_mem_branch_eq_empty
    {S : Finset (CompleteMaryVert 2 2)} (hcard : S.card = 4)
    (hroot : completeMaryRoot 2 2 ∈ S) {i j : Fin 2} (hij : i ≠ j)
    (hemp : (finsetCompleteMarySuccEquiv 2 1 S).2 i = ∅) :
    S = fig2BadSet j := by
  have hS := card_finsetCompleteMarySuccEquiv 2 1 S
  have hfst : (finsetCompleteMarySuccEquiv 2 1 S).1 = true := by simp [hroot]
  have hsum : ∑ x : Fin 2, ((finsetCompleteMarySuccEquiv 2 1 S).2 x).card =
      ((finsetCompleteMarySuccEquiv 2 1 S).2 i).card +
        ((finsetCompleteMarySuccEquiv 2 1 S).2 j).card :=
    Fintype.sum_eq_add i j hij fun x hx ↦ False.elim (by
      have h1 : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      have h2 : x.1 ≠ i.1 := fun h ↦ hx.1 (Fin.ext h)
      have h3 : x.1 ≠ j.1 := fun h ↦ hx.2 (Fin.ext h)
      omega)
  rw [hcard, hfst, hsum, hemp, Finset.card_empty] at hS
  simp only [↓reduceIte] at hS
  have hj_eq : ((finsetCompleteMarySuccEquiv 2 1 S).2 j).card = 3 := by omega
  have hj_univ : (finsetCompleteMarySuccEquiv 2 1 S).2 j = Finset.univ :=
    Finset.eq_univ_of_card _ (hj_eq.trans card_completeMaryVert_two_one.symm)
  have hmemj : ∀ v : CompleteMaryVert 2 1, completeMaryChild j v ∈ S := fun v ↦ by
    rw [← mem_finsetCompleteMarySuccEquiv_snd, hj_univ]
    exact Finset.mem_univ v
  have hsub : fig2BadSet j ⊆ S := by
    intro x hx
    simp only [fig2BadSet, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hroot
    · exact hmemj _
    · exact hmemj _
    · exact hmemj _
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, fig2BadSet_card])).symm

/-- Figure 2 characterization: the `4`-element power dominating sets of `completeMaryTree 2 2` are
precisely all `4`-element vertex subsets except `fig2BadSet 0` and `fig2BadSet 1`. -/
theorem powerDominatingSetsOfCard_completeMaryTree_two_two_four :
    (completeMaryTree 2 2).powerDominatingSetsOfCard 4 =
      (Finset.univ : Finset (CompleteMaryVert 2 2)).powersetCard 4 \
        {fig2BadSet 0, fig2BadSet 1} := by
  ext S
  simp only [mem_powerDominatingSetsOfCard, Finset.mem_sdiff, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hS, hcard⟩
    refine ⟨hcard, fun h ↦ h.elim ?_ ?_⟩
    · rintro rfl; exact not_isPowerDominatingSet_fig2BadSet 0 hS
    · rintro rfl; exact not_isPowerDominatingSet_fig2BadSet 1 hS
  · rintro ⟨hcard, hbad⟩
    refine ⟨?_, hcard⟩
    let p := finsetCompleteMarySuccEquiv 2 1 S
    have hp_card : S.card = (if p.1 then 1 else 0) + ∑ i : Fin 2, (p.2 i).card :=
      card_finsetCompleteMarySuccEquiv 2 1 S
    have h0_le : (p.2 0).card ≤ 3 :=
      (Finset.card_le_univ _).trans_eq card_completeMaryVert_two_one
    have h1_le : (p.2 1).card ≤ 3 :=
      (Finset.card_le_univ _).trans_eq card_completeMaryVert_two_one
    rw [hcard, Fin.sum_univ_two] at hp_card
    by_cases hroot : completeMaryRoot 2 2 ∈ S
    · have h0_ne : (p.2 0).Nonempty := by
        by_contra h0
        rw [Finset.not_nonempty_iff_eq_empty] at h0
        exact hbad (Or.inr (eq_fig2BadSet_of_root_mem_branch_eq_empty hcard hroot
          (by decide) h0))
      have h1_ne : (p.2 1).Nonempty := by
        by_contra h1
        rw [Finset.not_nonempty_iff_eq_empty] at h1
        exact hbad (Or.inl (eq_fig2BadSet_of_root_mem_branch_eq_empty hcard hroot
          (by decide) h1))
      refine isPowerDominatingSet_completeSucc_of_root_mem hroot fun i ↦ ?_
      have hi_ne : (p.2 i).Nonempty := by fin_cases i <;> assumption
      have hbranch := isTypeI_or_isTypeII_of_nonempty_two_one hi_ne
      have hcoe : insert none ((marySubtreeEmbed 2 1 i) ⁻¹' (S : Set (CompleteMaryVert 2 2))) =
          insert none ((finsetOptionSomeEquiv 2 1 (p.2 i)).1 :
            Set (Option (CompleteMaryVert 2 1))) := by
        rw [coe_finsetOptionSomeEquiv_finsetCompleteMarySuccEquiv_snd]
        ext x; cases x <;> simp
      rw [hcoe]
      exact hbranch.elim IsTypeI.isPowerDominatingSet_insert IsTypeII.isPowerDominatingSet_insert
    · have hp1 : p.1 = false := by simp [p, hroot]
      rw [hp1] at hp_card
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hp_card
      have h0_ne : (p.2 0).Nonempty := Finset.card_pos.mp (by omega)
      have h1_ne : (p.2 1).Nonempty := Finset.card_pos.mp (by omega)
      have htwo : 2 ≤ (p.2 0).card ∨ 2 ≤ (p.2 1).card := by omega
      have hcoe_br : ∀ i : Fin 2,
          (marySubtreeEmbed 2 1 i) ⁻¹' (S : Set (CompleteMaryVert 2 2)) =
            ((finsetOptionSomeEquiv 2 1 (p.2 i)).1 : Set (Option (CompleteMaryVert 2 1))) :=
        fun i ↦ by
          rw [coe_finsetOptionSomeEquiv_finsetCompleteMarySuccEquiv_snd]
          ext x; cases x with | none => simp [hroot] | some v => simp
      obtain ⟨k₀, hk₀_card⟩ : ∃ k₀ : Fin 2, 2 ≤ (p.2 k₀).card :=
        htwo.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)
      have hk₀_I : IsTypeI 2 1 ((marySubtreeEmbed 2 1 k₀) ⁻¹' (S : Set _)) := by
        rw [hcoe_br k₀]
        exact isTypeI_of_two_le_card_two_one hk₀_card
      refine isPowerDominatingSet_completeSucc_of_root_notMem_of_exists_typeI hk₀_I fun i ↦ ?_
      have hi_ne : (p.2 i).Nonempty := by fin_cases i <;> assumption
      rw [hcoe_br i]
      rcases isTypeI_or_isTypeII_of_nonempty_two_one hi_ne with hiI | hiII
      · exact Or.inl hiI
      · exact Or.inr ⟨hiII, mem_powerDomClosure_root_of_isTypeII_odd (by decide) (by decide) hiII⟩

/-- Complement count verification for Figure 2: `N(2, 2, 4) = Nat.choose 7 4 - 2 = 33`. -/
theorem powerDomCount_completeMaryTree_two_two_four_via_complement :
    (completeMaryTree 2 2).powerDomCount 4 = (7 : ℕ).choose 4 - 2 := by
  have hsub : ({fig2BadSet 0, fig2BadSet 1} : Finset (Finset (CompleteMaryVert 2 2))) ⊆
      (Finset.univ : Finset (CompleteMaryVert 2 2)).powersetCard 4 := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl <;>
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, fig2BadSet_card _⟩
  rw [powerDomCount_def, powerDominatingSetsOfCard_completeMaryTree_two_two_four,
    Finset.card_sdiff_of_subset hsub, Finset.card_powersetCard, Finset.card_univ,
    card_completeMaryVert_two_two, Finset.card_pair fig2BadSet_zero_ne_one]

end FigureTwo

/-! ### 3. Constructive Evaluators, Partition Tree Bound, and $2^{O(k)}$ Complexity -/

section Complexity

/-- Constructive partition list generator implementing the recurrence
$p(k, m) = p(k - 1, m - 1) + p(k - m, m)$ via the two-branch recursion tree: prepending `1` to
partitions of `k - 1` into `m - 1` parts, and incrementing every part of partitions of `k - m` into
`m` parts. -/
def partitionList : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | _ + 1, 0 => []
  | k + 1, m + 1 =>
    if k + 1 < m + 1 then []
    else
      (partitionList k m).map (1 :: ·) ++
        (partitionList (k + 1 - (m + 1)) (m + 1)).map (List.map (· + 1))

/-- The number of partitions generated by `partitionList k m` equals
`Nat.Partition.exactPartsCount m k`. -/
theorem length_partitionList_eq_exactPartsCount :
    ∀ k m : ℕ, (partitionList k m).length = Nat.Partition.exactPartsCount m k
  | 0, 0 => by simp [partitionList, Nat.Partition.exactPartsCount_zero_right]
  | 0, m + 1 => by simp [partitionList, Nat.Partition.exactPartsCount_zero_right]
  | k + 1, 0 => by simp [partitionList, Nat.Partition.exactPartsCount_zero_left]
  | k + 1, m + 1 => by
    rw [partitionList]
    split_ifs with hlt
    · simp only [List.length_nil]
      exact (Nat.Partition.exactPartsCount_eq_zero_of_lt hlt).symm
    · have hk_pos : 1 ≤ k + 1 := Nat.succ_pos k
      have hm_pos : 1 ≤ m + 1 := Nat.succ_pos m
      have hrec := exactPartsCount_recurrence hm_pos hk_pos
      simp only [Nat.add_sub_cancel] at hrec
      rw [List.length_append, List.length_map, List.length_map,
        length_partitionList_eq_exactPartsCount k m,
        length_partitionList_eq_exactPartsCount (k + 1 - (m + 1)) (m + 1), hrec]

/-- Recursive node/iteration count of the constructive partition recurrence tree for `(k, m)`. -/
def partitionRecSteps : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | k + 1, m + 1 =>
    if k + 1 < m + 1 then 1
    else 1 + partitionRecSteps k m + partitionRecSteps (k + 1 - (m + 1)) (m + 1)

/-- Each partition recursion tree of target sum `k` visits at most `2 ^ (k + 1) - 1 =
Fintype.card (CompleteMaryVert 2 k)` nodes. -/
theorem partitionRecSteps_le_card_completeMaryVert :
    ∀ k m : ℕ, partitionRecSteps k m ≤ Fintype.card (CompleteMaryVert 2 k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m
    rw [card_completeMaryVert_two]
    cases k with
    | zero =>
      rw [partitionRecSteps]
      decide
    | succ k' =>
      cases m with
      | zero =>
        rw [partitionRecSteps]
        have h2 : 2 ≤ 2 ^ (k' + 1 + 1) := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (k' + 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      | succ m' =>
        rw [partitionRecSteps]
        split_ifs with hlt
        · have h2 : 2 ≤ 2 ^ (k' + 1 + 1) := by
            calc 2 = 2 ^ 1 := (pow_one 2).symm
              _ ≤ 2 ^ (k' + 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        · have ih1 := ih k' (Nat.lt_succ_self k') m'
          have hsub_lt : k' + 1 - (m' + 1) < k' + 1 := by omega
          have ih2 := ih (k' + 1 - (m' + 1)) hsub_lt (m' + 1)
          rw [card_completeMaryVert_two] at ih1 ih2
          have hpow : 2 ^ (k' + 1 - (m' + 1) + 1) ≤ 2 ^ (k' + 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have hpos1 : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_pow _ _ (by decide)
          have hpos2 : 1 ≤ 2 ^ (k' + 1 - (m' + 1) + 1) := Nat.one_le_pow _ _ (by decide)
          have hpow_succ : 2 ^ (k' + 1 + 1) = 2 * 2 ^ (k' + 1) := by ring
          omega

/-- Strict upper bound `partitionRecSteps k m < 2 ^ (k + 1)` matching Section 2. -/
theorem partitionRecSteps_lt_two_pow (k m : ℕ) :
    partitionRecSteps k m < 2 ^ (k + 1) := by
  have hle := partitionRecSteps_le_card_completeMaryVert k m
  rw [card_completeMaryVert_two] at hle
  have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  omega

mutual

/-- Computable Type II counter matching `helpCount m h k` for `2 ≤ m`. -/
def helpCountComp (m : ℕ) : ℕ → ℤ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | h + 1, k =>
    if Odd (h + 1) then bracketSumComp m h 1 k else bracketSumComp m h m k

/-- Computable Type I counter matching `exitCount m h k` for `2 ≤ m`. -/
def exitCountComp (m : ℕ) : ℕ → ℤ → ℕ
  | 0, k => if k = 1 then 1 else 0
  | h + 1, k =>
    if Odd (h + 1) then
      bracketSumComp m h 0 k +
        ∑ l ∈ Finset.range (m + 1), bracketSumComp m h l (k - 1)
    else
      (∑ l ∈ Finset.range m, bracketSumComp m h l k) +
        ∑ l ∈ Finset.range (m + 1), bracketSumComp m h l (k - 1)

/-- Computable bracket sum evaluator matching `bracketSum m h l k` for `2 ≤ m`. -/
def bracketSumComp (m h l : ℕ) (k : ℤ) : ℕ :=
  monotonePairSum (helpCountComp m h) (exitCountComp m h) m l k

end

/-- Computable counter matching `(completeMaryTree m h).powerDomCount k` for `2 ≤ m` and
`1 ≤ h` (and also `h = 0`). -/
def powerDomCountComp (m h k : ℕ) : ℕ :=
  if h = 0 then
    if k = 1 then 1 else 0
  else if Even h then
    (∑ l ∈ Finset.range m, bracketSumComp m (h - 1) l (k : ℤ)) +
      ∑ l ∈ Finset.range (m + 1), bracketSumComp m (h - 1) l ((k : ℤ) - 1)
  else
    (∑ l ∈ Finset.range 2, bracketSumComp m (h - 1) l (k : ℤ)) +
      ∑ l ∈ Finset.range (m + 1), bracketSumComp m (h - 1) l ((k : ℤ) - 1)

private theorem counts_comp_eq (m : ℕ) (hm : 2 ≤ m) :
    ∀ h : ℕ, (∀ k : ℤ, helpCountComp m h k = helpCount m h k) ∧
      (∀ k : ℤ, exitCountComp m h k = exitCount m h k)
  | 0 => ⟨fun k ↦ by rw [helpCountComp, helpCount_zero],
      fun k ↦ by rw [exitCountComp, exitCount_zero]⟩
  | h + 1 => by
    obtain ⟨ihH, ihE⟩ := counts_comp_eq m hm h
    have hbr : ∀ l k, bracketSumComp m h l k = bracketSum m h l k := fun l k ↦ by
      rw [bracketSumComp, bracketSum_def]
      congr 1
      · exact funext ihH
      · exact funext ihE
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [helpCountComp, helpCount_recurrence m hm (Nat.succ_pos h),
        show h.succ - 1 = h from rfl]
      split_ifs <;> exact hbr _ k
    · rw [exitCountComp, exitCount_recurrence m hm (Nat.succ_pos h),
        show h.succ - 1 = h from rfl]
      split_ifs
      · rw [hbr 0 k]
        congr 1
        exact Finset.sum_congr rfl fun l _ ↦ hbr l (k - 1)
      · congr 1
        · exact Finset.sum_congr rfl fun l _ ↦ hbr l k
        · exact Finset.sum_congr rfl fun l _ ↦ hbr l (k - 1)

/-- Correctness of `helpCountComp`: agrees with `helpCount m h k` whenever `2 ≤ m`. -/
theorem helpCountComp_eq (m : ℕ) (hm : 2 ≤ m) (h : ℕ) (k : ℤ) :
    helpCountComp m h k = helpCount m h k :=
  (counts_comp_eq m hm h).1 k

/-- Correctness of `exitCountComp`: agrees with `exitCount m h k` whenever `2 ≤ m`. -/
theorem exitCountComp_eq (m : ℕ) (hm : 2 ≤ m) (h : ℕ) (k : ℤ) :
    exitCountComp m h k = exitCount m h k :=
  (counts_comp_eq m hm h).2 k

/-- Correctness of `bracketSumComp`: agrees with `bracketSum m h l k` whenever `2 ≤ m`. -/
theorem bracketSumComp_eq (m : ℕ) (hm : 2 ≤ m) (h l : ℕ) (k : ℤ) :
    bracketSumComp m h l k = bracketSum m h l k := by
  rw [bracketSumComp, bracketSum_def]
  congr 1
  · exact funext (helpCountComp_eq m hm h)
  · exact funext (exitCountComp_eq m hm h)

/-- Correctness of `powerDomCountComp`: agrees with `(completeMaryTree m h).powerDomCount k`
whenever `2 ≤ m` and `1 ≤ h`. -/
theorem powerDomCountComp_eq (m : ℕ) (hm : 2 ≤ m) {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    powerDomCountComp m h k = (completeMaryTree m h).powerDomCount k := by
  have hh0 : h ≠ 0 := Nat.ne_of_gt hh
  rw [powerDomCountComp, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hh0),
    powerDomCount_completeMaryTree m hm hh k]
  split_ifs <;> congr 1 <;>
    exact Finset.sum_congr rfl fun l _ ↦ bracketSumComp_eq m hm (h - 1) l _

/-- Number of bracket evaluations used by the Theorem 1 formula for `N(m, h, k)`:
`2 * m + 1` when `h` is even, and `2 + (m + 1) = m + 3` when `h` is odd. -/
def powerDomBracketCalls (m h : ℕ) : ℕ :=
  if Even h then m + (m + 1) else 2 + (m + 1)

/-- For `2 ≤ m`, Theorem 1 requires at most `2 * m + 1` bracket evaluations. -/
theorem powerDomBracketCalls_le (m : ℕ) (hm : 2 ≤ m) (h : ℕ) :
    powerDomBracketCalls m h ≤ 2 * m + 1 := by
  rw [powerDomBracketCalls]
  split_ifs <;> omega

/-- Total number of integer partitions of `n` is at most `2 ^ (n - 1)`, proved via the surjective
map from compositions `Nat.Partition.ofComposition_surj`. -/
theorem card_partition_le_two_pow_pred (n : ℕ) :
    Fintype.card (Nat.Partition n) ≤ 2 ^ (n - 1) :=
  (Fintype.card_le_of_surjective (Nat.Partition.ofComposition n)
    Nat.Partition.ofComposition_surj).trans_eq (composition_card n)

/-- Total number of integer partitions of `n` is at most `2 ^ n`. -/
theorem card_partition_le_two_pow (n : ℕ) : Fintype.card (Nat.Partition n) ≤ 2 ^ n :=
  (card_partition_le_two_pow_pred n).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1))

private def monotoneTupleFinset (r i : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r ↦ Finset.range (i + 1)).filter
    fun a ↦ Monotone a ∧ ∑ x, a x = i

private lemma mem_monotoneTupleFinset {r i : ℕ} {a : Fin r → ℕ} :
    a ∈ monotoneTupleFinset r i ↔ (∀ x, a x ≤ i) ∧ Monotone a ∧ ∑ x, a x = i := by
  simp [monotoneTupleFinset]

private lemma fin_val_map_eq_list_ofFn {r : ℕ} (a : Fin r → ℕ) :
    (List.ofFn a : Multiset ℕ) = Finset.univ.val.map a := by
  have hfin : (List.finRange r : Multiset (Fin r)) = Finset.univ.val := by
    refine Multiset.ext.mpr fun j ↦ ?_
    have hnd₁ : (List.finRange r : Multiset (Fin r)).Nodup :=
      Multiset.coe_nodup.mpr (List.nodup_finRange r)
    have hnd₂ : (Finset.univ : Finset (Fin r)).val.Nodup := Finset.univ.nodup
    rw [Multiset.count_eq_one_of_mem hnd₁ (Multiset.mem_coe.mpr (List.mem_finRange j)),
      Multiset.count_eq_one_of_mem hnd₂ (Finset.mem_univ j)]
  rw [List.ofFn_eq_map, ← Multiset.map_coe, hfin]

private lemma card_monotoneTupleFinset_eq_sum_exactPartsCount (r i : ℕ) :
    (monotoneTupleFinset r i).card =
      ∑ j ∈ Finset.range (r + 1), Nat.Partition.exactPartsCount j i := by
  classical
  let P : Finset (Nat.Partition i) := Finset.univ.filter fun p : Nat.Partition i ↦ p.parts.card ≤ r
  have hmaps : Set.MapsTo (fun p : Nat.Partition i ↦ p.parts.card) (P : Set (Nat.Partition i))
      (Finset.range (r + 1)) := fun p hp ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hp.2))
  have hPsum : P.card = ∑ j ∈ Finset.range (r + 1), Nat.Partition.exactPartsCount j i := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.Partition.exactPartsCount_def]
    congr 1
    ext p
    have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hj_le, h⟩⟩
  rw [← hPsum]
  refine Finset.card_bij
    (fun a ha ↦
      ⟨(Finset.univ.val.map a).filter (0 < ·),
        fun hb ↦ (Multiset.mem_filter.mp hb).2,
        by
          have hadd := Multiset.filter_add_not (0 < ·) (Finset.univ.val.map a)
          have hzero : ((Finset.univ.val.map a).filter fun x ↦ ¬ 0 < x).sum = 0 :=
            Multiset.sum_eq_zero fun x hx ↦ by
              have := (Multiset.mem_filter.mp hx).2; omega
          have hsum : (Finset.univ.val.map a).sum = i :=
            (mem_monotoneTupleFinset.mp ha).2.2
          have htot := congrArg Multiset.sum hadd
          rw [Multiset.sum_add, hzero, add_zero, hsum] at htot
          exact htot⟩)
    (fun a _ ↦ ?_) (fun a₁ ha₁ a₂ ha₂ hEq ↦ ?_) (fun p hp ↦ ?_)
  · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (by simp)
  · have hfilt : (Finset.univ.val.map a₁).filter (0 < ·) =
        (Finset.univ.val.map a₂).filter (0 < ·) := congrArg Nat.Partition.parts hEq
    have hfilt_card : ((Finset.univ.val.map a₁).filter (0 < ·)).card =
        ((Finset.univ.val.map a₂).filter (0 < ·)).card := congrArg Multiset.card hfilt
    have hcard_not : ((Finset.univ.val.map a₁).filter fun x ↦ ¬ 0 < x).card =
        ((Finset.univ.val.map a₂).filter fun x ↦ ¬ 0 < x).card := by
      have h1 := congrArg Multiset.card (Multiset.filter_add_not (0 < ·) (Finset.univ.val.map a₁))
      have h2 := congrArg Multiset.card (Multiset.filter_add_not (0 < ·) (Finset.univ.val.map a₂))
      simp only [Multiset.card_add, Multiset.card_map, Finset.card_val, Finset.card_univ,
        Fintype.card_fin] at h1 h2
      omega
    have hnot_eq : ((Finset.univ.val.map a₁).filter fun x ↦ ¬ 0 < x) =
        ((Finset.univ.val.map a₂).filter fun x ↦ ¬ 0 < x) := by
      have hrep₁ : ((Finset.univ.val.map a₁).filter fun x ↦ ¬ 0 < x) =
          Multiset.replicate ((Finset.univ.val.map a₁).filter fun x ↦ ¬ 0 < x).card 0 :=
        Multiset.eq_replicate_card.mpr fun x hx ↦ by
          have := (Multiset.mem_filter.mp hx).2; omega
      have hrep₂ : ((Finset.univ.val.map a₂).filter fun x ↦ ¬ 0 < x) =
          Multiset.replicate ((Finset.univ.val.map a₂).filter fun x ↦ ¬ 0 < x).card 0 :=
        Multiset.eq_replicate_card.mpr fun x hx ↦ by
          have := (Multiset.mem_filter.mp hx).2; omega
      rw [hrep₁, hrep₂, hcard_not]
    have hms : Finset.univ.val.map a₁ = Finset.univ.val.map a₂ := by
      rw [← Multiset.filter_add_not (0 < ·) (Finset.univ.val.map a₁),
        ← Multiset.filter_add_not (0 < ·) (Finset.univ.val.map a₂), hfilt, hnot_eq]
    apply List.ofFn_injective
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂)
      (List.sortedLE_ofFn_iff.mpr (mem_monotoneTupleFinset.mp ha₁).2.1).pairwise
      (List.sortedLE_ofFn_iff.mpr (mem_monotoneTupleFinset.mp ha₂).2.1).pairwise ?_
    rw [← Multiset.coe_eq_coe, fin_val_map_eq_list_ofFn, fin_val_map_eq_list_ofFn, hms]
  · have hp_le : p.parts.card ≤ r := (Finset.mem_filter.mp hp).2
    let L : List ℕ := p.parts.sort (· ≤ ·)
    have hLlen : L.length = p.parts.card := Multiset.length_sort _
    let a : Fin r → ℕ := fun idx ↦
      if h : idx.1 < r - L.length then 0 else L[idx.1 - (r - L.length)]'(by omega)
    have ha_list : List.ofFn a = List.replicate (r - L.length) 0 ++ L := by
      refine List.ext_getElem (by simp [hLlen]; omega) fun j hj₁ hj₂ ↦ ?_
      rw [List.getElem_ofFn]
      by_cases hj : j < r - L.length
      · simp [a, hj, List.getElem_append_left]
      · have hj' : r - L.length ≤ j := Nat.le_of_not_lt hj
        have hlen_rep : (List.replicate (r - L.length) 0).length ≤ j := by
          simpa using hj'
        rw [List.getElem_append_right hlen_rep]
        simp [a, hj]
    have ha_map : Finset.univ.val.map a = Multiset.replicate (r - L.length) 0 + p.parts := by
      rw [← fin_val_map_eq_list_ofFn, ha_list, ← Multiset.coe_add, Multiset.coe_replicate,
        Multiset.sort_eq]
    have ha_sum : ∑ x : Fin r, a x = i := by
      change (Finset.univ.val.map a).sum = i
      rw [ha_map, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_zero, zero_add,
        p.parts_sum]
    have ha_le : ∀ x : Fin r, a x ≤ i := fun x ↦ by
      rw [← ha_sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
    have ha_mono : Monotone a := fun x₁ x₂ hx ↦ by
      dsimp only [a]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact Nat.zero_le _
      · exfalso; omega
      · have hpw : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort p.parts (· ≤ ·)
        have hlt : x₁.1 - (r - L.length) ≤ x₂.1 - (r - L.length) := by omega
        rcases hlt.eq_or_lt with heq | hlt'
        · simp [heq]
        · exact List.pairwise_iff_getElem.mp hpw _ _ _ _ hlt'
    refine ⟨a, mem_monotoneTupleFinset.mpr ⟨ha_le, ha_mono, ha_sum⟩, ?_⟩
    refine Nat.Partition.ext ?_
    change (Finset.univ.val.map a).filter (0 < ·) = p.parts
    have hrep_filt : (Multiset.replicate (r - L.length) 0).filter (0 < ·) = 0 :=
      Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
        obtain ⟨hx_rep, hx_pos⟩ := Multiset.mem_filter.mp hx
        obtain rfl := (Multiset.mem_replicate.mp hx_rep).2
        omega
    rw [ha_map, Multiset.filter_add, hrep_filt, zero_add]
    exact Multiset.filter_eq_self.mpr fun x hx ↦ p.parts_pos hx

private lemma card_monotonePairFinset_eq_sum (m l k : ℕ) :
    (monotonePairFinset m l k).card =
      ∑ i ∈ Finset.range (k + 1),
        (monotoneTupleFinset l i).card * (monotoneTupleFinset (m - l) (k - i)).card := by
  classical
  let S : Finset ((i : ℕ) × (Fin l → ℕ) × (Fin (m - l) → ℕ)) :=
    (Finset.range (k + 1)).sigma fun i ↦
      monotoneTupleFinset l i ×ˢ monotoneTupleFinset (m - l) (k - i)
  have hS : S.card = ∑ i ∈ Finset.range (k + 1),
      (monotoneTupleFinset l i).card * (monotoneTupleFinset (m - l) (k - i)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.card_product _ _
  rw [← hS]
  refine (Finset.card_bij (fun s _ ↦ s.2) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ hEq ↦ ?_)
    (fun ab hab ↦ ?_)).symm
  · rcases s with ⟨i, a, b⟩
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_monotoneTupleFinset,
      mem_monotoneTupleFinset] at hs
    rcases hs with ⟨hi, ⟨ha_le, ha_m, ha_s⟩, ⟨hb_le, hb_m, hb_s⟩⟩
    exact mem_monotonePairFinset.mpr ⟨fun x ↦ (ha_le x).trans (by omega),
      fun y ↦ (hb_le y).trans (by omega), ha_m, hb_m, by omega⟩
  · have hsum1 : s₁.1 = ∑ x, s₁.2.1 x :=
      (mem_monotoneTupleFinset.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hs₁).2).1).2.2.symm
    have hsum2 : s₂.1 = ∑ x, s₂.2.1 x :=
      (mem_monotoneTupleFinset.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hs₂).2).1).2.2.symm
    exact Sigma.ext (by rw [hsum1, hsum2, hEq]) (heq_of_eq hEq)
  · rcases ab with ⟨a, b⟩
    obtain ⟨_, _, ha_m, hb_m, hsum⟩ := mem_monotonePairFinset.mp hab
    dsimp only at hsum
    let i := ∑ x, a x
    have hi_le : i ≤ k := by omega
    have ha_in : a ∈ monotoneTupleFinset l i :=
      mem_monotoneTupleFinset.mpr
        ⟨fun x ↦ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x), ha_m, rfl⟩
    have hb_sum : ∑ y, b y = k - i := by omega
    have hb_in : b ∈ monotoneTupleFinset (m - l) (k - i) :=
      mem_monotoneTupleFinset.mpr
        ⟨fun y ↦ hb_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y),
          hb_m, hb_sum⟩
    exact ⟨⟨i, a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le),
      Finset.mem_product.mpr ⟨ha_in, hb_in⟩⟩, rfl⟩

/-- Exact correspondence between the bracket index set `monotonePairFinset m l k` and pairs of
partitions enumerated by `partitionList`. -/
theorem card_monotonePairFinset_eq_partitionList (m l k : ℕ) :
    (monotonePairFinset m l k).card =
      ∑ i ∈ Finset.range (k + 1),
        (∑ j₁ ∈ Finset.range (l + 1), (partitionList i j₁).length) *
          (∑ j₂ ∈ Finset.range (m - l + 1), (partitionList (k - i) j₂).length) := by
  rw [card_monotonePairFinset_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_monotoneTupleFinset_eq_sum_exactPartsCount l i,
    card_monotoneTupleFinset_eq_sum_exactPartsCount (m - l) (k - i)]
  congr 1 <;>
    exact Finset.sum_congr rfl fun j _ ↦ (length_partitionList_eq_exactPartsCount _ j).symm

/-- Proved exponential upper bound on the number of summand pairs in `monotonePairFinset m l k`:
`(monotonePairFinset m l k).card ≤ (k + 1) * 2 ^ k`. -/
theorem card_monotonePairFinset_le (m l k : ℕ) :
    (monotonePairFinset m l k).card ≤ (k + 1) * 2 ^ k := by
  have htuple : ∀ r p : ℕ, (monotoneTupleFinset r p).card ≤ 2 ^ p := fun r p ↦ by
    rw [card_monotoneTupleFinset_eq_sum_exactPartsCount]
    have hsum_le : ∑ j ∈ Finset.range (r + 1), Nat.Partition.exactPartsCount j p ≤
        Fintype.card (Nat.Partition p) := by
      have hcard_le : (Finset.univ.filter fun q : Nat.Partition p ↦ q.parts.card ≤ r).card ≤
          Fintype.card (Nat.Partition p) := by
        rw [← Nat.Partition.restrictedCount_Icc_one_eq_card_parts_le]
        exact Nat.Partition.restrictedCount_le_card_partition _ p
      have hmaps : Set.MapsTo (fun q : Nat.Partition p ↦ q.parts.card)
          ((Finset.univ.filter fun q : Nat.Partition p ↦ q.parts.card ≤ r) : Set (Nat.Partition p))
          (Finset.range (r + 1)) := fun q hq ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hq
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hq.2))
      have hfib : (Finset.univ.filter fun q : Nat.Partition p ↦ q.parts.card ≤ r).card =
          ∑ j ∈ Finset.range (r + 1), Nat.Partition.exactPartsCount j p := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Nat.Partition.exactPartsCount_def]
        congr 1
        ext q
        have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hj_le, h⟩⟩
      exact hfib ▸ hcard_le
    exact hsum_le.trans (card_partition_le_two_pow p)
  rw [card_monotonePairFinset_eq_sum]
  calc ∑ i ∈ Finset.range (k + 1),
          (monotoneTupleFinset l i).card * (monotoneTupleFinset (m - l) (k - i)).card
      ≤ ∑ i ∈ Finset.range (k + 1), 2 ^ i * 2 ^ (k - i) := by
        refine Finset.sum_le_sum fun i _ ↦
          Nat.mul_le_mul (htuple l i) (htuple (m - l) (k - i))
    _ = ∑ _ ∈ Finset.range (k + 1), 2 ^ k := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [← pow_add, Nat.add_sub_cancel' hik]
    _ = (k + 1) * 2 ^ k := by simp [Finset.sum_const, smul_eq_mul]

/-- Operation-count model matching Section 2's partition-tree evaluation of a single bracket
$\langle \mathcal{H}^\ell \oplus \mathcal{E}^{m-\ell} \rangle_{m,h}^k$ given height-`h` tables:
constructing the trees of partitions of `k - i` (`0 ≤ i ≤ k`) into `j ≤ m` parts via
`partitionRecSteps`, plus `m + 2 * k + 3` arithmetic steps per actual bracket summand pair in
`monotonePairFinset m l k` (which matches the partition-pair count from `partitionList`). -/
def bracketEvalAlgCost (m l k : ℕ) : ℕ :=
  (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (m + 1), partitionRecSteps (k - i) j) +
    (m + 2 * k + 3) * (monotonePairFinset m l k).card

/-- Non-constancy witness for `bracketEvalAlgCost`: at `(m, k) = (2, 3)`, `l = 0` sums `2` pairs
while `l = 1` sums `4` pairs, yielding strictly greater evaluation cost at `l = 1`. -/
theorem bracketEvalAlgCost_two_zero_three_lt_one_three :
    bracketEvalAlgCost 2 0 3 < bracketEvalAlgCost 2 1 3 := by
  rw [bracketEvalAlgCost, bracketEvalAlgCost]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by decide) (by decide)) _

private lemma add_one_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ n ih =>
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ']
    omega

private lemma add_one_sq_le_four_mul_two_pow : ∀ k : ℕ, (k + 1) ^ 2 ≤ 4 * 2 ^ k
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n + 3 => by
    have ih := add_one_sq_le_four_mul_two_pow (n + 2)
    have hstep : (n + 3 + 1) ^ 2 ≤ 2 * (n + 2 + 1) ^ 2 := by
      calc (n + 3 + 1) ^ 2 ≤ (n + 3 + 1) ^ 2 + (n ^ 2 + 4 * n + 2) := Nat.le_add_right _ _
        _ = 2 * (n + 2 + 1) ^ 2 := by ring
    calc (n + 3 + 1) ^ 2 ≤ 2 * (n + 2 + 1) ^ 2 := hstep
      _ ≤ 2 * (4 * 2 ^ (n + 2)) := Nat.mul_le_mul_left 2 ih
      _ = 4 * 2 ^ (n + 3) := by rw [pow_succ']; ring

/-- Single-bracket algorithmic cost is bounded by `2^{O(k)}` with explicit linear exponent in `k`
and linear factor in `m`: `bracketEvalAlgCost m l k ≤ 4 * (m + 1) * 4 ^ (k + 1)`. -/
theorem bracketEvalAlgCost_le_exp (m l k : ℕ) :
    bracketEvalAlgCost m l k ≤ 4 * (m + 1) * 4 ^ (k + 1) := by
  have hpart :
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (m + 1), partitionRecSteps (k - i) j ≤
        (k + 1) * (m + 1) * 2 ^ (k + 1) := by
    calc ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (m + 1), partitionRecSteps (k - i) j
        ≤ ∑ _ ∈ Finset.range (k + 1), ∑ _ ∈ Finset.range (m + 1), 2 ^ (k + 1) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          exact (partitionRecSteps_lt_two_pow (k - i) j).le.trans
            (Nat.pow_le_pow_right (by decide) (by omega))
      _ = (k + 1) * (m + 1) * 2 ^ (k + 1) := by
          simp [Finset.sum_const, smul_eq_mul]; ring
  have hk_le : k + 1 ≤ 2 ^ k := add_one_le_two_pow k
  have hk_sq : (k + 1) ^ 2 ≤ 4 * 2 ^ k := add_one_sq_le_four_mul_two_pow k
  have h4 : 4 ^ (k + 1) = 4 * (2 ^ k * 2 ^ k) := by
    calc 4 ^ (k + 1) = 4 * 4 ^ k := pow_succ' 4 k
      _ = 4 * (2 * 2) ^ k := rfl
      _ = 4 * (2 ^ k * 2 ^ k) := by rw [mul_pow]
  have h4' : 4 ^ (k + 1) = 2 ^ (k + 1) * 2 ^ (k + 1) := by
    calc 4 ^ (k + 1) = (2 * 2) ^ (k + 1) := rfl
      _ = 2 ^ (k + 1) * 2 ^ (k + 1) := mul_pow 2 2 (k + 1)
  have hterm1 : (k + 1) * (m + 1) * 2 ^ (k + 1) ≤ (m + 1) * 4 ^ (k + 1) := by
    have hpow_le : (k + 1) * 2 ^ (k + 1) ≤ 4 ^ (k + 1) := by
      rw [h4']
      exact Nat.mul_le_mul_right _ (hk_le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)))
    calc (k + 1) * (m + 1) * 2 ^ (k + 1) = (m + 1) * ((k + 1) * 2 ^ (k + 1)) := by ring
      _ ≤ (m + 1) * 4 ^ (k + 1) := Nat.mul_le_mul_left _ hpow_le
  have hk2_le : m + 2 * k + 3 ≤ 3 * (m + 1) * (k + 1) := by nlinarith
  have hterm2 : (m + 2 * k + 3) * (monotonePairFinset m l k).card ≤
      3 * (m + 1) * 4 ^ (k + 1) := by
    calc (m + 2 * k + 3) * (monotonePairFinset m l k).card
        ≤ (m + 2 * k + 3) * ((k + 1) * 2 ^ k) :=
          Nat.mul_le_mul_left _ (card_monotonePairFinset_le m l k)
      _ = (m + 2 * k + 3) * (k + 1) * 2 ^ k := by ring
      _ ≤ (3 * (m + 1) * (k + 1)) * (k + 1) * 2 ^ k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk2_le)
      _ = 3 * (m + 1) * ((k + 1) ^ 2 * 2 ^ k) := by ring
      _ ≤ 3 * (m + 1) * (4 * 2 ^ k * 2 ^ k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk_sq)
      _ = 3 * (m + 1) * 4 ^ (k + 1) := by rw [h4]; ring
  rw [bracketEvalAlgCost]
  exact (Nat.add_le_add (hpart.trans hterm1) hterm2).trans_eq (by ring)

/-- Combined single-stage operation count of Theorem 1's formula for `N(m, h, k)` given
height-`(h - 1)` tables: summing the costs of all bracket evaluations in Theorem 1 (`l < m` or
`l < 2` at `k`, and `l ≤ m` at `k - 1`) plus one addition per call. -/
def powerDomRecAlgCost (m h k : ℕ) : ℕ :=
  if Even h then
    (∑ l ∈ Finset.range m, (bracketEvalAlgCost m l k + 1)) +
      ∑ l ∈ Finset.range (m + 1), (bracketEvalAlgCost m l (k - 1) + 1)
  else
    (∑ l ∈ Finset.range 2, (bracketEvalAlgCost m l k + 1)) +
      ∑ l ∈ Finset.range (m + 1), (bracketEvalAlgCost m l (k - 1) + 1)

/-- Theorem 1 evaluates `N(m, h, k)` from height-`(h - 1)` bracket tables in $2^{O(k)}$
operations (with explicit linear exponent `2 * (k + 1)` and polynomial `m`-dependence). -/
theorem powerDomRecAlgCost_le_exp (m : ℕ) (hm : 2 ≤ m) (h k : ℕ) :
    powerDomRecAlgCost m h k ≤ 5 * (2 * m + 1) * (m + 1) * 4 ^ (k + 1) := by
  have h4pos : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  have hmpos : 1 ≤ m + 1 := Nat.succ_pos m
  have hbound : ∀ l k' : ℕ, k' ≤ k →
      bracketEvalAlgCost m l k' + 1 ≤ 5 * (m + 1) * 4 ^ (k + 1) := fun l k' hk' ↦ by
    have hbr := bracketEvalAlgCost_le_exp m l k'
    have hpow : 4 ^ (k' + 1) ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : bracketEvalAlgCost m l k' ≤ 4 * (m + 1) * 4 ^ (k + 1) :=
      hbr.trans (Nat.mul_le_mul_left _ hpow)
    nlinarith
  have hsum_le : ∀ n k' : ℕ, k' ≤ k →
      ∑ l ∈ Finset.range n, (bracketEvalAlgCost m l k' + 1) ≤ n * (5 * (m + 1) * 4 ^ (k + 1)) :=
    fun n k' hk' ↦ by
      calc ∑ l ∈ Finset.range n, (bracketEvalAlgCost m l k' + 1)
          ≤ ∑ _ ∈ Finset.range n, (5 * (m + 1) * 4 ^ (k + 1)) :=
            Finset.sum_le_sum fun l _ ↦ hbound l k' hk'
        _ = n * (5 * (m + 1) * 4 ^ (k + 1)) := by simp [Finset.sum_const, smul_eq_mul]
  rw [powerDomRecAlgCost]
  split_ifs
  · calc (∑ l ∈ Finset.range m, (bracketEvalAlgCost m l k + 1)) +
          ∑ l ∈ Finset.range (m + 1), (bracketEvalAlgCost m l (k - 1) + 1)
        ≤ m * (5 * (m + 1) * 4 ^ (k + 1)) + (m + 1) * (5 * (m + 1) * 4 ^ (k + 1)) :=
          Nat.add_le_add (hsum_le m k le_rfl) (hsum_le (m + 1) (k - 1) (Nat.sub_le k 1))
      _ = 5 * (2 * m + 1) * (m + 1) * 4 ^ (k + 1) := by ring
  · have h2m : 2 + (m + 1) ≤ 2 * m + 1 := by omega
    calc (∑ l ∈ Finset.range 2, (bracketEvalAlgCost m l k + 1)) +
          ∑ l ∈ Finset.range (m + 1), (bracketEvalAlgCost m l (k - 1) + 1)
        ≤ 2 * (5 * (m + 1) * 4 ^ (k + 1)) + (m + 1) * (5 * (m + 1) * 4 ^ (k + 1)) :=
          Nat.add_le_add (hsum_le 2 k le_rfl) (hsum_le (m + 1) (k - 1) (Nat.sub_le k 1))
      _ = (2 + (m + 1)) * (5 * (m + 1) * 4 ^ (k + 1)) := by ring
      _ ≤ (2 * m + 1) * (5 * (m + 1) * 4 ^ (k + 1)) := Nat.mul_le_mul_right _ h2m
      _ = 5 * (2 * m + 1) * (m + 1) * 4 ^ (k + 1) := by ring

end Complexity

end Papers.arxiv_2201_09111
