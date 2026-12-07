module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Jiang, Mohamed Seif, Ravi Tandon, Ming
   Li, "Answering Count Queries for Genomic Data with Perfect Privacy", arXiv:2202.01806 (v2),
   https://arxiv.org/abs/2202.01806, DOI: https://doi.org/10.1109/TIFS.2023.3288812. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01806.LocalIllustrativeExample
public import Papers.arxiv_2202_01806.MarkovPrior
public import Papers.arxiv_2202_01806.MarkovExampleMarginals

/-!
# Joint Non-Vacuity Witnesses for Illustrative Local Privacy Examples

Formalization of the joint non-vacuity witnesses evaluating Theorems 1 and 2 on the 4-position
illustrative genomic setup and symmetric first-order Markov priors from `arXiv:2202.01806v2`
(Section IV-A, Figure 2 , and Section V-B):

- `witness_case1_intermediate`: Case 1 ($\mathcal{S} \cap \mathcal{L} = \emptyset$) with
  $\phi = 1 / 2$ and uniform $p_0$, giving $0 < R < 1$ and $P_{e, 1} = 1 / 72 < 23 / 72 = P_{e, 2}$.
- `skewedPriorAT`, `witness_case2_low_mismatch`: Case 2 ($\mathcal{S} \cap \mathcal{L} = \{1\}$)
  low-mismatch regime ($\mathcal{E} = 5 / 12 \le 1 / 2$) with $P_{e, 1} = 5 / 336 < 35 / 48$.
- `witness_case2_high_mismatch_markov`, `witness_case2_high_mismatch_iid`: Case 2 high-mismatch
  regime ($\mathcal{E} = 3 / 4 > 1 / 2$) for $\phi = 1 / 2$ and the i.i.d. uniform $\phi = 1 / 4$
  case ($P_{e, 1} = P_{e, 2} = 1 / 16$).
- `skewedPriorA80`, `witness_skewed_mech2_beats_mech1`: skewed prior ($p_0(A) = 4 / 5$,
  $v_{\mathcal{L}} = (A, A)$, $\phi = 3 / 4$) where $\mathcal{M}_2$ strictly outperforms
  $\mathcal{M}_1$ ($P_{e, 2} = 69 / 185 < 11 / 23 = P_{e, 1}$).

## Source correspondence

- `main.tex`: Section IV-A (`main.tex:305-363`, Figure 2
  , `example.eps`), Corollary 1 (`main.tex:371-373`), and Section V-B
  (`main.tex:597-606`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2202_01806

local instance instNonemptyGenomicBaseExamples : Nonempty GenomicBase := ⟨.A⟩

/-! ### Joint Non-Vacuity Witnesses -/

section JointNonVacuityWitnesses

/-! #### Witness 1: Case 1 Intermediate Correlation ($\phi = 1 / 2$, Uniform $p_0$) -/

private lemma case1_uniform_half_cond (u : nonSensitiveQueryLocs exampleQueryLocs
      exampleCase1SensitiveLocs → GenomicBase)
    (w : exampleCase1SensitiveLocs → GenomicBase) :
    condBlockProb
        (genomicMarkovPrior 3 (PMF.uniformFintype GenomicBase) (1 / 2)
          (by norm_num) (by norm_num))
        (nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs)
        exampleCase1SensitiveLocs u w =
      genomicMarkovTransition (1 / 2) (u ⟨0, mem_ns1_0⟩) (u ⟨1, mem_ns1_1⟩) *
        genomicMarkovTransition (1 / 2) (u ⟨1, mem_ns1_1⟩) (w ⟨2, mem_s1_2⟩) := by
  rw [condBlockProb_def, toReal_jointMarginalPMF_markov4_case1,
    blockProb_markov4_case1_S_uniform]
  simp only [PMF.uniformFintype_apply, card_genomicBase]
  have hTpos : genomicMarkovTransition (1 / 2) (w ⟨2, mem_s1_2⟩) (w ⟨3, mem_s1_3⟩) ≠ 0 := by
    rw [genomicMarkovTransition_def]; split_ifs <;> norm_num
  have hu : (((4 : ℕ) : ℝ≥0∞)⁻¹).toReal = 1 / 4 := by norm_num
  rw [hu]
  field_simp [hTpos]

private lemma case1_uniform_half_minCond (u : nonSensitiveQueryLocs exampleQueryLocs
      exampleCase1SensitiveLocs → GenomicBase) :
    minCondBlockProb
        (genomicMarkovPrior 3 (PMF.uniformFintype GenomicBase) (1 / 2)
          (by norm_num) (by norm_num))
        (nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs)
        exampleCase1SensitiveLocs u =
      genomicMarkovTransition (1 / 2) (u ⟨0, mem_ns1_0⟩) (u ⟨1, mem_ns1_1⟩) * (1 / 6) := by
  let P := genomicMarkovPrior 3 (PMF.uniformFintype GenomicBase) (1 / 2)
    (by norm_num) (by norm_num)
  have hT0 : 0 ≤ genomicMarkovTransition (1 / 2) (u ⟨0, mem_ns1_0⟩) (u ⟨1, mem_ns1_1⟩) :=
    genomicMarkovTransition_nonneg (by norm_num) (by norm_num) _ _
  have hle : ∀ w : exampleCase1SensitiveLocs → GenomicBase,
      genomicMarkovTransition (1 / 2) (u ⟨0, mem_ns1_0⟩) (u ⟨1, mem_ns1_1⟩) * (1 / 6) ≤
        condBlockProb P (nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs)
          exampleCase1SensitiveLocs u w := by
    intro w
    rw [case1_uniform_half_cond]
    refine mul_le_mul_of_nonneg_left ?_ hT0
    rw [genomicMarkovTransition_def]
    split_ifs <;> norm_num
  let b₀ : GenomicBase := if u ⟨1, mem_ns1_1⟩ = .A then .T else .A
  let w₀ : exampleCase1SensitiveLocs → GenomicBase := s1Equiv.symm (b₀, .A)
  have hw₀_supp : marginalPMF P exampleCase1SensitiveLocs w₀ ≠ 0 := by
    refine marginalPMF_ne_zero_of_blockProb_pos P ?_
    rw [blockProb_markov4_case1_S_uniform]
    have hpos : 0 < genomicMarkovTransition (1 / 2) (w₀ ⟨2, mem_s1_2⟩) (w₀ ⟨3, mem_s1_3⟩) := by
      rw [genomicMarkovTransition_def]; split_ifs <;> norm_num
    positivity
  have hne : u ⟨1, mem_ns1_1⟩ ≠ w₀ ⟨2, mem_s1_2⟩ := by
    dsimp [w₀]
    rw [s1Equiv_symm_two]
    dsimp [b₀]
    split_ifs with h
    · rw [h]; decide
    · exact h
  have hw₀_val :
      condBlockProb P (nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs)
          exampleCase1SensitiveLocs u w₀ =
        genomicMarkovTransition (1 / 2) (u ⟨0, mem_ns1_0⟩) (u ⟨1, mem_ns1_1⟩) * (1 / 6) := by
    rw [case1_uniform_half_cond, genomicMarkovTransition_of_ne (1 / 2) hne]
    norm_num
  refine le_antisymm ((minCondBlockProb_le_of_ne_zero P _ _ u hw₀_supp).trans_eq hw₀_val) ?_
  rw [minCondBlockProb_def, Finset.le_inf'_iff]
  exact fun w _ ↦ hle w

/-- Joint non-vacuity witness for Case 1 (`S ∩ L = ∅`) with intermediate Markov correlation
$\phi = 1 / 2$ and uniform $p_0$: $0 < R < 1$, both mechanisms are locally perfectly private,
and $0 < P_{e, 1} = 1 / 72 < 23 / 72 = P_{e, 2} < 1$. -/
theorem witness_case1_intermediate :
    let P := genomicMarkovPrior 3 (PMF.uniformFintype GenomicBase) (1 / 2)
      (by norm_num) (by norm_num)
    let L := exampleQueryLocs
    let S := exampleCase1SensitiveLocs
    let v := exampleRef
    overlapMismatchProb P L S v = 0 ∧
      0 < dependenceRatio P L S (restrictRefNonSensitive L S v) (fun _ ↦ .T) ∧
      dependenceRatio P L S (restrictRefNonSensitive L S v) (fun _ ↦ .T) < 1 ∧
      IsLocallyPerfectlyPrivate P S (localMech1 P L S v) ∧
      IsLocallyPerfectlyPrivate P S (localMech2 P L S v) ∧
      localErrorProb P L v (localMech1 P L S v) = 1 / 72 ∧
      localErrorProb P L v (localMech2 P L S v) = 23 / 72 ∧
      0 < localErrorProb P L v (localMech1 P L S v) ∧
      localErrorProb P L v (localMech1 P L S v) < localErrorProb P L v (localMech2 P L S v) ∧
      localErrorProb P L v (localMech2 P L S v) < 1 := by
  intro P L S v
  have hE : overlapMismatchProb P L S v = 0 := overlapMismatchProb_exampleCase1 P
  have hE_le : overlapMismatchProb P L S v ≤ 1 / 2 := by rw [hE]; norm_num
  have hu0 : restrictRefNonSensitive L S v ⟨0, mem_ns1_0⟩ = .A := by
    simp [L, v, restrictRefNonSensitive_apply]
  have hu1 : restrictRefNonSensitive L S v ⟨1, mem_ns1_1⟩ = .T := by
    simp [L, v, restrictRefNonSensitive_apply]
  have hR : dependenceRatio P L S (restrictRefNonSensitive L S v) (fun _ ↦ .T) = 1 / 3 := by
    rw [dependenceRatio_def, case1_uniform_half_minCond, case1_uniform_half_cond, hu0, hu1]
    have hAT : genomicMarkovTransition (1 / 2) .A .T = 1 / 6 := by
      rw [genomicMarkovTransition_of_ne (1 / 2) (by decide)]
      norm_num
    have hTT : genomicMarkovTransition (1 / 2) .T .T = 1 / 2 :=
      genomicMarkovTransition_self (1 / 2) .T
    change (genomicMarkovTransition (1 / 2) .A .T * (1 / 6)) /
        (genomicMarkovTransition (1 / 2) .A .T * genomicMarkovTransition (1 / 2) .T .T) = 1 / 3
    rw [hAT, hTT]
    norm_num
  have hblock : blockProb P L v = 1 / 24 := by
    rw [blockProb_markov4_pair01]
    have hp0 :
        (PMF.uniformFintype GenomicBase (v ⟨0, mem_exampleQueryLocs_0⟩)).toReal = 1 / 4 := by
      simp [PMF.uniformFintype_apply, card_genomicBase]
    have hAT :
        genomicMarkovTransition (1 / 2)
          (v ⟨0, mem_exampleQueryLocs_0⟩) (v ⟨1, mem_exampleQueryLocs_1⟩) = 1 / 6 := by
      simp only [v, exampleRef_zero, exampleRef_one]
      rw [genomicMarkovTransition_of_ne (1 / 2) (by decide)]
      norm_num
    rw [hp0, hAT]
    norm_num
  have hmin_v : minCondBlockProb P (nonSensitiveQueryLocs L S) S (restrictRefNonSensitive L S v) =
      1 / 36 := by
    rw [case1_uniform_half_minCond, hu0, hu1, genomicMarkovTransition_of_ne (1 / 2) (by decide)]
    norm_num
  have hsum_all :
      ∑ u : nonSensitiveQueryLocs L S → GenomicBase,
        minCondBlockProb P (nonSensitiveQueryLocs L S) S u = 2 / 3 := by
    rw [Fintype.sum_equiv ns1Equiv
      (fun u ↦ minCondBlockProb P (nonSensitiveQueryLocs L S) S u)
      (fun p ↦ minCondBlockProb P (nonSensitiveQueryLocs L S) S (ns1Equiv.symm p))
      (fun u ↦ by simp)]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ a b : GenomicBase,
        minCondBlockProb P (nonSensitiveQueryLocs L S) S (ns1Equiv.symm (a, b)) =
          genomicMarkovTransition (1 / 2) a b * (1 / 6) := fun a b ↦ by
      rw [case1_uniform_half_minCond]
      simp only [ns1Equiv_symm_zero, ns1Equiv_symm_one]
    simp_rw [hterm, ← Finset.sum_mul, sum_genomicMarkovTransition, Finset.sum_const,
      Finset.card_univ, card_genomicBase, nsmul_eq_mul]
    norm_num
  have hsum_erase :
      ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v),
        minCondBlockProb P (nonSensitiveQueryLocs L S) S u = 23 / 36 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun u ↦ minCondBlockProb P (nonSensitiveQueryLocs L S) S u)
      (Finset.mem_univ (restrictRefNonSensitive L S v))
    linarith [hsum_all, hmin_v]
  have hPe1 : localErrorProb P L v (localMech1 P L S v) = 1 / 72 := by
    rw [localErrorProb_localMech1_le_half P L S v hE_le, hblock, hE, hmin_v]
    norm_num
  have hPe2 : localErrorProb P L v (localMech2 P L S v) = 23 / 72 := by
    rw [localErrorProb_localMech2_le_half P L S v hE_le, hblock, hsum_erase]
    norm_num
  refine ⟨hE, ?_, ?_, localMech1_isLocallyPerfectlyPrivate P L S v,
    localMech2_isLocallyPerfectlyPrivate P L S v, hPe1, hPe2, ?_, ?_, ?_⟩
  · rw [hR]; norm_num
  · rw [hR]; norm_num
  · rw [hPe1]; norm_num
  · rw [hPe1, hPe2]; norm_num
  · rw [hPe2]; norm_num

/-! #### Witness 2: Case 2 Low Mismatch ($\mathcal{E} \le 1 / 2$) -/

/-- Skewed initial nucleotide distribution with $p_0(A) = 1 / 4$, $p_0(T) = 3 / 4$,
and $p_0(G) = p_0(C) = 0$. -/
def skewedPriorAT : PMF GenomicBase :=
  genomicBasePMF (1 / 4) (3 / 4) 0 0 (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)

/-- Joint non-vacuity witness for Case 2 (`S ∩ L = {1}`) in the low-mismatch regime
($0 < \mathcal{E} = 5 / 12 \le 1 / 2$): both mechanisms are locally perfectly private and satisfy
$0 < P_{e, 1} = 5 / 336 < 35 / 48 = P_{e, 2} < 1$. -/
theorem witness_case2_low_mismatch :
    let P := genomicMarkovPrior 3 skewedPriorAT (3 / 4) (by norm_num) (by norm_num)
    let L := exampleQueryLocs
    let S := exampleCase2SensitiveLocs
    let v := exampleRef
    0 < overlapMismatchProb P L S v ∧
      overlapMismatchProb P L S v ≤ 1 / 2 ∧
      0 < dependenceRatio P L S (restrictRefNonSensitive L S v) (fun _ ↦ .A) ∧
      dependenceRatio P L S (restrictRefNonSensitive L S v) (fun _ ↦ .A) < 1 ∧
      IsLocallyPerfectlyPrivate P S (localMech1 P L S v) ∧
      IsLocallyPerfectlyPrivate P S (localMech2 P L S v) ∧
      localErrorProb P L v (localMech1 P L S v) = 5 / 336 ∧
      localErrorProb P L v (localMech2 P L S v) = 35 / 48 ∧
      0 < localErrorProb P L v (localMech1 P L S v) ∧
      localErrorProb P L v (localMech1 P L S v) < localErrorProb P L v (localMech2 P L S v) ∧
      localErrorProb P L v (localMech2 P L S v) < 1 := by
  intro P L S v
  have hE : overlapMismatchProb P L S v = 5 / 12 := by
    rw [overlapMismatchProb_exampleCase2, blockProb_markov4_singleton1, sum_genomicBase]
    simp only [skewedPriorAT, toReal_genomicBasePMF_apply, genomicMarkovTransition_def]
    norm_num
  have hE_le : overlapMismatchProb P L S v ≤ 1 / 2 := by rw [hE]; norm_num
  have hcond_eval : ∀ (a b : GenomicBase),
      condBlockProb P (nonSensitiveQueryLocs L S) S
          (ns2Equiv.symm a) (s2Equiv.symm (b, .A)) =
        ((skewedPriorAT a).toReal * genomicMarkovTransition (3 / 4) a b) /
          ∑ c : GenomicBase,
            (skewedPriorAT c).toReal * genomicMarkovTransition (3 / 4) c b := by
    intro a b
    rw [case2_condBlockProb_eq skewedPriorAT (by norm_num) (by norm_num)]
    simp only [ns2Equiv_symm_apply, s2Equiv_symm_one]
  have hcond_coord : ∀ u w,
      condBlockProb P (nonSensitiveQueryLocs L S) S u w =
        ((skewedPriorAT (u ⟨0, mem_ns2_0⟩)).toReal *
            genomicMarkovTransition (3 / 4) (u ⟨0, mem_ns2_0⟩) (w ⟨1, mem_s2_1⟩)) /
          ∑ c : GenomicBase,
            (skewedPriorAT c).toReal *
              genomicMarkovTransition (3 / 4) c (w ⟨1, mem_s2_1⟩) :=
    fun u w ↦ case2_condBlockProb_eq skewedPriorAT (by norm_num) (by norm_num) u w
  have hmin_A :
      minCondBlockProb P (nonSensitiveQueryLocs L S) S (ns2Equiv.symm .A) = 1 / 28 := by
    have hle : ∀ w : S → GenomicBase,
        1 / 28 ≤ condBlockProb P (nonSensitiveQueryLocs L S) S (ns2Equiv.symm .A) w := by
      intro w
      rw [hcond_coord, sum_genomicBase, ns2Equiv_symm_apply]
      cases hwb : w ⟨1, mem_s2_1⟩ <;>
        simp [skewedPriorAT, genomicMarkovTransition_def] <;> norm_num
    have hwT :
        condBlockProb P (nonSensitiveQueryLocs L S) S
            (ns2Equiv.symm .A) (s2Equiv.symm (.T, .A)) = 1 / 28 := by
      rw [hcond_eval, sum_genomicBase]
      simp [skewedPriorAT, genomicMarkovTransition_def]; norm_num
    refine le_antisymm
      ((minCondBlockProb_le_of_ne_zero P _ S _
        (case2_all_supported skewedPriorAT (by norm_num) (by norm_num) _)).trans_eq hwT) ?_
    rw [minCondBlockProb_def, Finset.le_inf'_iff]
    exact fun w _ ↦ hle w
  have hmin_T :
      minCondBlockProb P (nonSensitiveQueryLocs L S) S (ns2Equiv.symm .T) = 1 / 4 := by
    have hle : ∀ w : S → GenomicBase,
        1 / 4 ≤ condBlockProb P (nonSensitiveQueryLocs L S) S (ns2Equiv.symm .T) w := by
      intro w
      rw [hcond_coord, sum_genomicBase, ns2Equiv_symm_apply]
      cases hwb : w ⟨1, mem_s2_1⟩ <;>
        simp [skewedPriorAT, genomicMarkovTransition_def] <;> norm_num
    have hwA :
        condBlockProb P (nonSensitiveQueryLocs L S) S
            (ns2Equiv.symm .T) (s2Equiv.symm (.A, .A)) = 1 / 4 := by
      rw [hcond_eval, sum_genomicBase]
      simp [skewedPriorAT, genomicMarkovTransition_def]; norm_num
    refine le_antisymm
      ((minCondBlockProb_le_of_ne_zero P _ S _
        (case2_all_supported skewedPriorAT (by norm_num) (by norm_num) _)).trans_eq hwA) ?_
    rw [minCondBlockProb_def, Finset.le_inf'_iff]
    exact fun w _ ↦ hle w
  have hmin_G :
      minCondBlockProb P (nonSensitiveQueryLocs L S) S (ns2Equiv.symm .G) = 0 := by
    refine minCondBlockProb_eq_zero_of_condBlockProb_eq_zero P _ S _
      (case2_all_supported skewedPriorAT (by norm_num) (by norm_num)
        (s2Equiv.symm (.A, .A))) ?_
    rw [hcond_eval]; simp [skewedPriorAT]
  have hmin_C :
      minCondBlockProb P (nonSensitiveQueryLocs L S) S (ns2Equiv.symm .C) = 0 := by
    refine minCondBlockProb_eq_zero_of_condBlockProb_eq_zero P _ S _
      (case2_all_supported skewedPriorAT (by norm_num) (by norm_num)
        (s2Equiv.symm (.A, .A))) ?_
    rw [hcond_eval]; simp [skewedPriorAT]
  have hu_eq : restrictRefNonSensitive L S v = ns2Equiv.symm .A := by
    funext ⟨i, hi⟩
    have hi0 := mem_ns2_eq hi
    subst hi0
    simp [L, S, v, restrictRefNonSensitive_apply]
  have hR : dependenceRatio P L S (restrictRefNonSensitive L S v) (fun _ ↦ .A) = 1 / 21 := by
    rw [dependenceRatio_def, hu_eq, hmin_A, hcond_coord, sum_genomicBase, ns2Equiv_symm_apply]
    simp [skewedPriorAT, genomicMarkovTransition_def]
    norm_num
  have hblock : blockProb P L v = 1 / 48 := by
    rw [blockProb_markov4_pair01]
    simp only [v, exampleRef_zero, exampleRef_one, skewedPriorAT, toReal_genomicBasePMF_apply,
      genomicMarkovTransition_def]
    norm_num
  have hsum_all :
      ∑ u : nonSensitiveQueryLocs L S → GenomicBase,
        minCondBlockProb P (nonSensitiveQueryLocs L S) S u = 2 / 7 := by
    rw [Fintype.sum_equiv ns2Equiv
      (fun u ↦ minCondBlockProb P (nonSensitiveQueryLocs L S) S u)
      (fun a ↦ minCondBlockProb P (nonSensitiveQueryLocs L S) S (ns2Equiv.symm a))
      (fun u ↦ by simp)]
    rw [sum_genomicBase, hmin_A, hmin_T, hmin_G, hmin_C]
    norm_num
  have hmin_v : minCondBlockProb P (nonSensitiveQueryLocs L S) S (restrictRefNonSensitive L S v) =
      1 / 28 := by
    rw [hu_eq, hmin_A]
  have hsum_erase :
      ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v),
        minCondBlockProb P (nonSensitiveQueryLocs L S) S u = 1 / 4 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun u ↦ minCondBlockProb P (nonSensitiveQueryLocs L S) S u)
      (Finset.mem_univ (restrictRefNonSensitive L S v))
    linarith [hsum_all, hmin_v]
  have hPe1 : localErrorProb P L v (localMech1 P L S v) = 5 / 336 := by
    rw [localErrorProb_localMech1_le_half P L S v hE_le, hblock, hE, hmin_v]
    norm_num
  have hPe2 : localErrorProb P L v (localMech2 P L S v) = 35 / 48 := by
    rw [localErrorProb_localMech2_le_half P L S v hE_le, hblock, hsum_erase]
    norm_num
  refine ⟨by rw [hE]; norm_num, hE_le, by rw [hR]; norm_num, by rw [hR]; norm_num,
    localMech1_isLocallyPerfectlyPrivate P L S v, localMech2_isLocallyPerfectlyPrivate P L S v,
    hPe1, hPe2, by rw [hPe1]; norm_num, by rw [hPe1, hPe2]; norm_num, by rw [hPe2]; norm_num⟩

/-! #### Witness 3: Case 2 High Mismatch ($\mathcal{E} > 1 / 2$) -/

private lemma case2_uniform_cond (φ : ℝ) (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (u : nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs → GenomicBase)
    (w : exampleCase2SensitiveLocs → GenomicBase) :
    condBlockProb
        (genomicMarkovPrior 3 (PMF.uniformFintype GenomicBase) φ hφ0.le hφ1.le)
        (nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs)
        exampleCase2SensitiveLocs u w =
      genomicMarkovTransition φ (u ⟨0, mem_ns2_0⟩) (w ⟨1, mem_s2_1⟩) := by
  rw [case2_condBlockProb_eq (PMF.uniformFintype GenomicBase) hφ0 hφ1]
  have hden :
      ∑ a : GenomicBase,
          (PMF.uniformFintype GenomicBase a).toReal *
            genomicMarkovTransition φ a (w ⟨1, mem_s2_1⟩) = 1 / 4 := by
    simp only [PMF.uniformFintype_apply, card_genomicBase]
    have hu : (((4 : ℕ) : ℝ≥0∞)⁻¹).toReal = 1 / 4 := by norm_num
    simp_rw [hu, genomicMarkovTransition_comm φ _ (w ⟨1, mem_s2_1⟩), ← Finset.mul_sum,
      sum_genomicMarkovTransition, mul_one]
  rw [hden]
  simp only [PMF.uniformFintype_apply, card_genomicBase]
  have hu : (((4 : ℕ) : ℝ≥0∞)⁻¹).toReal = 1 / 4 := by norm_num
  rw [hu]
  ring

private lemma case2_uniform_half_minCond
    (u : nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs → GenomicBase) :
    minCondBlockProb
        (genomicMarkovPrior 3 (PMF.uniformFintype GenomicBase) (1 / 2)
          (by norm_num) (by norm_num))
        (nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs)
        exampleCase2SensitiveLocs u = 1 / 6 := by
  let P := genomicMarkovPrior 3 (PMF.uniformFintype GenomicBase) (1 / 2)
    (by norm_num) (by norm_num)
  have hle : ∀ w : exampleCase2SensitiveLocs → GenomicBase,
      1 / 6 ≤ condBlockProb P (nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs)
        exampleCase2SensitiveLocs u w := by
    intro w
    rw [case2_uniform_cond (1 / 2) (by norm_num) (by norm_num)]
    rw [genomicMarkovTransition_def]; split_ifs <;> norm_num
  let b₀ : GenomicBase := if u ⟨0, mem_ns2_0⟩ = .A then .T else .A
  let w₀ : exampleCase2SensitiveLocs → GenomicBase := s2Equiv.symm (b₀, .A)
  have hne : u ⟨0, mem_ns2_0⟩ ≠ w₀ ⟨1, mem_s2_1⟩ := by
    dsimp [w₀]
    rw [s2Equiv_symm_one]
    dsimp [b₀]; split_ifs with h
    · rw [h]; decide
    · exact h
  have hw₀ :
      condBlockProb P (nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs)
          exampleCase2SensitiveLocs u w₀ = 1 / 6 := by
    rw [case2_uniform_cond (1 / 2) (by norm_num) (by norm_num),
      genomicMarkovTransition_of_ne (1 / 2) hne]
    norm_num
  refine le_antisymm
    ((minCondBlockProb_le_of_ne_zero P _ _ u
      (case2_all_supported (PMF.uniformFintype GenomicBase)
        (by norm_num) (by norm_num) w₀)).trans_eq hw₀) ?_
  rw [minCondBlockProb_def, Finset.le_inf'_iff]
  exact fun w _ ↦ hle w

/-- Joint non-vacuity witness for Case 2 (`S ∩ L = {1}`) in the high-mismatch regime
($\mathcal{E} = 3 / 4 > 1 / 2$) with uniform $p_0$ and $\phi = 1 / 2$: both mechanisms are
locally perfectly private with $0 < P_{e, 1} = 1 / 24 < 3 / 8 = P_{e, 2} < 1$. -/
theorem witness_case2_high_mismatch_markov :
    let P := genomicMarkovPrior 3 (PMF.uniformFintype GenomicBase) (1 / 2)
      (by norm_num) (by norm_num)
    let L := exampleQueryLocs
    let S := exampleCase2SensitiveLocs
    let v := exampleRef
    overlapMismatchProb P L S v = 3 / 4 ∧
      1 / 2 < overlapMismatchProb P L S v ∧
      IsLocallyPerfectlyPrivate P S (localMech1 P L S v) ∧
      IsLocallyPerfectlyPrivate P S (localMech2 P L S v) ∧
      localErrorProb P L v (localMech1 P L S v) = 1 / 24 ∧
      localErrorProb P L v (localMech2 P L S v) = 3 / 8 ∧
      0 < localErrorProb P L v (localMech1 P L S v) ∧
      localErrorProb P L v (localMech1 P L S v) < localErrorProb P L v (localMech2 P L S v) ∧
      localErrorProb P L v (localMech2 P L S v) < 1 := by
  intro P L S v
  have hE : overlapMismatchProb P L S v = 3 / 4 := by
    rw [overlapMismatchProb_exampleCase2, blockProb_markov4_singleton1]
    simp only [PMF.uniformFintype_apply, card_genomicBase]
    have hu : (((4 : ℕ) : ℝ≥0∞)⁻¹).toReal = 1 / 4 := by norm_num
    simp_rw [hu, genomicMarkovTransition_comm (1 / 2) _ .T, ← Finset.mul_sum,
      sum_genomicMarkovTransition, mul_one]
    norm_num
  have hE_gt : 1 / 2 < overlapMismatchProb P L S v := by rw [hE]; norm_num
  have hblock : blockProb P L v = 1 / 24 := by
    rw [blockProb_markov4_pair01]
    have hp0 :
        (PMF.uniformFintype GenomicBase (v ⟨0, mem_exampleQueryLocs_0⟩)).toReal = 1 / 4 := by
      simp [PMF.uniformFintype_apply, card_genomicBase]
    have hAT :
        genomicMarkovTransition (1 / 2)
          (v ⟨0, mem_exampleQueryLocs_0⟩) (v ⟨1, mem_exampleQueryLocs_1⟩) = 1 / 6 := by
      simp only [v, exampleRef_zero, exampleRef_one]
      rw [genomicMarkovTransition_of_ne (1 / 2) (by decide)]
      norm_num
    rw [hp0, hAT]
    norm_num
  have hPe1 : localErrorProb P L v (localMech1 P L S v) = 1 / 24 := by
    rw [localErrorProb_localMech1_gt_half P L S v hE_gt, hblock]
  have hmin_q : ∀ u : nonSensitiveQueryLocs L S → GenomicBase,
      minCondBlockProb P (nonSensitiveQueryLocs L S) S u = 1 / 6 :=
    fun u ↦ case2_uniform_half_minCond u
  have hsum_erase :
      ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v),
        minCondBlockProb P (nonSensitiveQueryLocs L S) S u = 1 / 2 := by
    simp_rw [hmin_q, Finset.sum_const]
    have hcard : (Finset.univ.erase (restrictRefNonSensitive L S v)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_congr ns2Equiv, card_genomicBase]
    rw [hcard, nsmul_eq_mul]
    norm_num
  have hPe2 : localErrorProb P L v (localMech2 P L S v) = 3 / 8 := by
    rw [localErrorProb_localMech2_gt_half P L S v hE_gt, hblock, hsum_erase, hE, hmin_q]
    norm_num
  refine ⟨hE, hE_gt, localMech1_isLocallyPerfectlyPrivate P L S v,
    localMech2_isLocallyPerfectlyPrivate P L S v, hPe1, hPe2,
    by rw [hPe1]; norm_num, by rw [hPe1, hPe2]; norm_num, by rw [hPe2]; norm_num⟩

/-- Joint non-vacuity witness for Case 2 (`S ∩ L = {1}`) in the i.i.d. uniform high-mismatch
regime ($\phi = 1 / 4$, uniform $p_0$): $\mathcal{E} = 3 / 4 > 1 / 2$, both mechanisms are
locally perfectly private, and $P_{e, 1} = P_{e, 2} = \lambda = 1 / 16$. -/
theorem witness_case2_high_mismatch_iid :
    let P := genomicMarkovPrior 3 (PMF.uniformFintype GenomicBase) (1 / 4)
      (by norm_num) (by norm_num)
    let L := exampleQueryLocs
    let S := exampleCase2SensitiveLocs
    let v := exampleRef
    overlapMismatchProb P L S v = 3 / 4 ∧
      1 / 2 < overlapMismatchProb P L S v ∧
      IsLocallyPerfectlyPrivate P S (localMech1 P L S v) ∧
      IsLocallyPerfectlyPrivate P S (localMech2 P L S v) ∧
      localErrorProb P L v (localMech1 P L S v) = 1 / 16 ∧
      localErrorProb P L v (localMech2 P L S v) = 1 / 16 ∧
      0 < localErrorProb P L v (localMech1 P L S v) ∧
      localErrorProb P L v (localMech1 P L S v) < 1 := by
  intro P L S v
  have hE : overlapMismatchProb P L S v = 3 / 4 := by
    rw [overlapMismatchProb_exampleCase2, blockProb_markov4_singleton1]
    simp only [PMF.uniformFintype_apply, card_genomicBase, genomicMarkovTransition_quarter]
    norm_num
  have hE_gt : 1 / 2 < overlapMismatchProb P L S v := by rw [hE]; norm_num
  have hblock : blockProb P L v = 1 / 16 := by
    rw [blockProb_markov4_pair01]
    simp only [PMF.uniformFintype_apply, card_genomicBase, genomicMarkovTransition_quarter]
    norm_num
  have hmin_q : ∀ u : nonSensitiveQueryLocs L S → GenomicBase,
      minCondBlockProb P (nonSensitiveQueryLocs L S) S u = 1 / 4 := by
    intro u
    have hc : ∀ w : S → GenomicBase,
        condBlockProb P (nonSensitiveQueryLocs L S) S u w = 1 / 4 := fun w ↦ by
      rw [case2_uniform_cond (1 / 4) (by norm_num) (by norm_num), genomicMarkovTransition_quarter]
    have hw₀ : marginalPMF P S (s2Equiv.symm (.A, .A)) ≠ 0 :=
      case2_all_supported (PMF.uniformFintype GenomicBase) (by norm_num) (by norm_num) _
    refine le_antisymm ((minCondBlockProb_le_of_ne_zero P _ S u hw₀).trans_eq (hc _)) ?_
    rw [minCondBlockProb_def, Finset.le_inf'_iff]
    exact fun w _ ↦ (hc w).ge
  have hPe1 : localErrorProb P L v (localMech1 P L S v) = 1 / 16 := by
    rw [localErrorProb_localMech1_gt_half P L S v hE_gt, hblock]
  have hsum_erase :
      ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v),
        minCondBlockProb P (nonSensitiveQueryLocs L S) S u = 3 / 4 := by
    simp_rw [hmin_q, Finset.sum_const]
    have hcard : (Finset.univ.erase (restrictRefNonSensitive L S v)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_congr ns2Equiv, card_genomicBase]
    rw [hcard, nsmul_eq_mul]
    norm_num
  have hPe2 : localErrorProb P L v (localMech2 P L S v) = 1 / 16 := by
    rw [localErrorProb_localMech2_gt_half P L S v hE_gt, hblock, hsum_erase, hE, hmin_q]
    norm_num
  refine ⟨hE, hE_gt, localMech1_isLocallyPerfectlyPrivate P L S v,
    localMech2_isLocallyPerfectlyPrivate P L S v, hPe1, hPe2,
    by rw [hPe1]; norm_num, by rw [hPe1]; norm_num⟩

/-! #### Witness 4: Skewed Prior ($P_{X_1}(A) = 4 / 5$, $v = (A, A)$) Where
$\mathcal{M}_2$ Beats $\mathcal{M}_1$ -/

/-- Skewed initial nucleotide distribution with $p_0(A) = 4 / 5$ and $1 / 15$ on
$\{T, G, C\}$. -/
def skewedPriorA80 : PMF GenomicBase :=
  genomicBasePMF (4 / 5) (1 / 15) (1 / 15) (1 / 15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Joint non-vacuity witness for a skewed prior with $p_0(A) = 4 / 5$,
$v_{\mathcal{L}} = (A, A)$, and $\phi = 3 / 4$: both mechanisms are locally perfectly private,
$\mathcal{E} = 23 / 60 \le 1 / 2$, and $\mathcal{M}_2$ strictly outperforms $\mathcal{M}_1$ with
$0 < P_{e, 2} = 69 / 185 < 11 / 23 = P_{e, 1} < 1$. -/
theorem witness_skewed_mech2_beats_mech1 :
    let p₀ := skewedPriorA80
    let P := genomicMarkovPrior 3 p₀ (3 / 4) (by norm_num) (by norm_num)
    let L := exampleQueryLocs
    let S := exampleCase2SensitiveLocs
    let v := exampleRefAA
    (p₀ .A).toReal = 4 / 5 ∧
      0 < overlapMismatchProb P L S v ∧
      overlapMismatchProb P L S v ≤ 1 / 2 ∧
      IsLocallyPerfectlyPrivate P S (localMech1 P L S v) ∧
      IsLocallyPerfectlyPrivate P S (localMech2 P L S v) ∧
      localErrorProb P L v (localMech2 P L S v) = 69 / 185 ∧
      localErrorProb P L v (localMech1 P L S v) = 11 / 23 ∧
      0 < localErrorProb P L v (localMech2 P L S v) ∧
      localErrorProb P L v (localMech2 P L S v) < localErrorProb P L v (localMech1 P L S v) ∧
      localErrorProb P L v (localMech1 P L S v) < 1 := by
  intro p₀ P L S v
  have hpA : (p₀ .A).toReal = 4 / 5 := by
    simp [p₀, skewedPriorA80]
  have hE : overlapMismatchProb P L S v = 23 / 60 := by
    rw [overlapMismatchProb_exampleCase2_refAA, blockProb_markov4_singleton1, sum_genomicBase]
    simp only [p₀, skewedPriorA80, toReal_genomicBasePMF_apply, genomicMarkovTransition_def]
    norm_num
  have hE_le : overlapMismatchProb P L S v ≤ 1 / 2 := by rw [hE]; norm_num
  have hcond_eval : ∀ (a b : GenomicBase),
      condBlockProb P (nonSensitiveQueryLocs L S) S
          (ns2Equiv.symm a) (s2Equiv.symm (b, .A)) =
        ((p₀ a).toReal * genomicMarkovTransition (3 / 4) a b) /
          ∑ c : GenomicBase, (p₀ c).toReal * genomicMarkovTransition (3 / 4) c b := by
    intro a b
    rw [case2_condBlockProb_eq p₀ (by norm_num) (by norm_num)]
    simp only [ns2Equiv_symm_apply, s2Equiv_symm_one]
  have hcond_coord : ∀ u w,
      condBlockProb P (nonSensitiveQueryLocs L S) S u w =
        ((p₀ (u ⟨0, mem_ns2_0⟩)).toReal *
            genomicMarkovTransition (3 / 4) (u ⟨0, mem_ns2_0⟩) (w ⟨1, mem_s2_1⟩)) /
          ∑ c : GenomicBase,
            (p₀ c).toReal * genomicMarkovTransition (3 / 4) c (w ⟨1, mem_s2_1⟩) :=
    fun u w ↦ case2_condBlockProb_eq p₀ (by norm_num) (by norm_num) u w
  have hmin_A :
      minCondBlockProb P (nonSensitiveQueryLocs L S) S (ns2Equiv.symm .A) = 12 / 23 := by
    have hle : ∀ w : S → GenomicBase,
        12 / 23 ≤ condBlockProb P (nonSensitiveQueryLocs L S) S (ns2Equiv.symm .A) w := by
      intro w
      rw [hcond_coord, sum_genomicBase, ns2Equiv_symm_apply]
      cases hwb : w ⟨1, mem_s2_1⟩ <;>
        simp [p₀, skewedPriorA80, genomicMarkovTransition_def] <;> norm_num
    have hwT :
        condBlockProb P (nonSensitiveQueryLocs L S) S
            (ns2Equiv.symm .A) (s2Equiv.symm (.T, .A)) = 12 / 23 := by
      rw [hcond_eval, sum_genomicBase]
      simp [p₀, skewedPriorA80, genomicMarkovTransition_def]; norm_num
    refine le_antisymm
      ((minCondBlockProb_le_of_ne_zero P _ S _
        (case2_all_supported p₀ (by norm_num) (by norm_num) _)).trans_eq hwT) ?_
    rw [minCondBlockProb_def, Finset.le_inf'_iff]
    exact fun w _ ↦ hle w
  have hmin_off : ∀ a : GenomicBase, a ≠ .A →
      minCondBlockProb P (nonSensitiveQueryLocs L S) S (ns2Equiv.symm a) = 1 / 111 := by
    intro a ha
    have hle : ∀ w : S → GenomicBase,
        1 / 111 ≤ condBlockProb P (nonSensitiveQueryLocs L S) S (ns2Equiv.symm a) w := by
      intro w
      rw [hcond_coord, sum_genomicBase, ns2Equiv_symm_apply]
      cases a
      · exact absurd rfl ha
      · cases w ⟨1, mem_s2_1⟩ <;>
          simp [p₀, skewedPriorA80, genomicMarkovTransition_def] <;> norm_num
      · cases w ⟨1, mem_s2_1⟩ <;>
          simp [p₀, skewedPriorA80, genomicMarkovTransition_def] <;> norm_num
      · cases w ⟨1, mem_s2_1⟩ <;>
          simp [p₀, skewedPriorA80, genomicMarkovTransition_def] <;> norm_num
    have hwA :
        condBlockProb P (nonSensitiveQueryLocs L S) S
            (ns2Equiv.symm a) (s2Equiv.symm (.A, .A)) = 1 / 111 := by
      rw [hcond_eval, sum_genomicBase]
      cases a
      · exact absurd rfl ha
      · simp [p₀, skewedPriorA80, genomicMarkovTransition_def]; norm_num
      · simp [p₀, skewedPriorA80, genomicMarkovTransition_def]; norm_num
      · simp [p₀, skewedPriorA80, genomicMarkovTransition_def]; norm_num
    refine le_antisymm
      ((minCondBlockProb_le_of_ne_zero P _ S _
        (case2_all_supported p₀ (by norm_num) (by norm_num) _)).trans_eq hwA) ?_
    rw [minCondBlockProb_def, Finset.le_inf'_iff]
    exact fun w _ ↦ hle w
  have hu_eq : restrictRefNonSensitive L S v = ns2Equiv.symm .A := by
    funext ⟨i, hi⟩
    have hi0 := mem_ns2_eq hi
    subst hi0
    simp [L, S, v, restrictRefNonSensitive_apply]
  have hblock : blockProb P L v = 3 / 5 := by
    rw [blockProb_markov4_pair01]
    simp only [v, exampleRefAA_apply, p₀, skewedPriorA80, toReal_genomicBasePMF_apply,
      genomicMarkovTransition_def]
    norm_num
  have hmin_v : minCondBlockProb P (nonSensitiveQueryLocs L S) S (restrictRefNonSensitive L S v) =
      12 / 23 := by
    rw [hu_eq, hmin_A]
  have hsum_all :
      ∑ u : nonSensitiveQueryLocs L S → GenomicBase,
        minCondBlockProb P (nonSensitiveQueryLocs L S) S u = 12 / 23 + 1 / 37 := by
    rw [Fintype.sum_equiv ns2Equiv
      (fun u ↦ minCondBlockProb P (nonSensitiveQueryLocs L S) S u)
      (fun a ↦ minCondBlockProb P (nonSensitiveQueryLocs L S) S (ns2Equiv.symm a))
      (fun u ↦ by simp)]
    rw [sum_genomicBase, hmin_A, hmin_off .T (by decide), hmin_off .G (by decide),
      hmin_off .C (by decide)]
    norm_num
  have hsum_erase :
      ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v),
        minCondBlockProb P (nonSensitiveQueryLocs L S) S u = 1 / 37 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun u ↦ minCondBlockProb P (nonSensitiveQueryLocs L S) S u)
      (Finset.mem_univ (restrictRefNonSensitive L S v))
    linarith [hsum_all, hmin_v]
  have hPe2 : localErrorProb P L v (localMech2 P L S v) = 69 / 185 := by
    rw [localErrorProb_localMech2_le_half P L S v hE_le, hblock, hsum_erase]
    norm_num
  have hPe1 : localErrorProb P L v (localMech1 P L S v) = 11 / 23 := by
    rw [localErrorProb_localMech1_le_half P L S v hE_le, hblock, hE, hmin_v]
    norm_num
  refine ⟨hpA, by rw [hE]; norm_num, hE_le,
    localMech1_isLocallyPerfectlyPrivate P L S v, localMech2_isLocallyPerfectlyPrivate P L S v,
    hPe2, hPe1, by rw [hPe2]; norm_num, by rw [hPe2, hPe1]; norm_num, by rw [hPe1]; norm_num⟩

end JointNonVacuityWitnesses

end Papers.arxiv_2202_01806
end
end
