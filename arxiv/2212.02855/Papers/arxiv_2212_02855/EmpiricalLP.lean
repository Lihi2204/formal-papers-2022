module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xilin Zhang and Wang Chi Cheung,
   "Online Resource Allocation for Reusable Resources", arXiv:2212.02855 (v1, iMWU_v7.tex),
   https://arxiv.org/abs/2212.02855.
   Original paper copyright (c) 2022 Xilin Zhang and Wang Chi Cheung, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2212_02855.AppendixBridges
public import Papers.arxiv_2212_02855.LPBenchmarks
public import Papers.arxiv_2212_02855.SamplePathBridges

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Empirical Linear Program Concentration (`lem:emp`)

This module formalizes the empirical LP concentration bounds (`lem:emp`) of Zhang and Cheung
(`arXiv:2212.02855v1`, Section 4.2, Appendix C.3):

- `AllocationInstance.lem_emp_lower`:
  `\Pr(\hat{\lambda}_*^{(q)} - \epsilon_C^{(q)} > \lambda_*) \le \delta`.
- `AllocationInstance.lem_emp_upper`: repaired scale-free upper bound
  `\Pr(\lambda_* > (1 + \epsilon_A^{(q)}) \hat{\lambda}_*^{(q)} + \epsilon_B^{(q)}) \le 2\delta`
  for arbitrary `wMax ≥ 0`.
- `AllocationInstance.lem_emp_upper_of_wMax_le_one`: specialization to the paper's additive bound
  when `wMax ≤ 1`.
- `AllocationInstance.goodEmpEvent`, `AllocationInstance.measurableSet_goodEmpEvent`, and
  `AllocationInstance.prob_goodEmpEvent` (`≥ 1 - 3 * δ`).

## Source correspondence

- `iMWU_v7.tex` (`arXiv:2212.02855v1`):
  - Section 4.2 (`lines 563–571`): empirical LP concentration bounds.
  - Appendix C.3 (`lines 880–936`): proof via LP duality and
    multiplicative Chernoff bounds.

## Formalization Notes

- Erratum 1 (`lem:emp`, `iMWU_v7.tex` line 568 and proof line 887): the published upper bound
  claims `\hat{\lambda}_*^{(q)} ≤ \hat{\lambda}_*^{(q)} + \epsilon_A^{(q)} + \epsilon_B^{(q)}`
  (and even replacing the LHS with `\lambda_*` requires `w_{\max} \le 1`); the general
  scale-free inequality proved here is
  `\lambda_* \le (1 + \epsilon_A^{(q)}) \hat{\lambda}_*^{(q)} + \epsilon_B^{(q)}`.
  See `EmpiricalCounterexample.lean` and `README.md#formalization-notes` for the `w_{\max} = 10^7`
  counterexample.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2212_02855

namespace AllocationInstance

section AuxiliaryMeasureHelpers

private lemma measureReal_iUnion_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] [Fintype ι] (E : ι → Set Ω) :
    μ.real (⋃ i : ι, E i) ≤ ∑ i : ι, μ.real (E i) := by
  have h1 : μ (⋃ i : ι, E i) ≤ ∑ i : ι, μ (E i) := by
    calc
      μ (⋃ i : ι, E i) ≤ ∑' i : ι, μ (E i) := measure_iUnion_le E
      _ = ∑ i : ι, μ (E i) := tsum_fintype _
  have htop : ∀ i ∈ (Finset.univ : Finset ι), μ (E i) ≠ ⊤ := fun i _ ↦ measure_ne_top μ (E i)
  calc
    μ.real (⋃ i : ι, E i) ≤ (∑ i : ι, μ (E i)).toReal :=
      ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr htop) h1
    _ = ∑ i : ι, μ.real (E i) := ENNReal.toReal_sum htop

private lemma measureReal_compl_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    {p : ℝ} (hp : μ.real Aᶜ ≤ p) : 1 - p ≤ μ.real A := by
  rw [measureReal_compl hA, probReal_univ] at hp; linarith

end AuxiliaryMeasureHelpers

section EmpiricalLP

private lemma phaseHalf_real_eq_half_phaseStart {I_r I_c J K : Type*}
    (inst : AllocationInstance I_r I_c J K) (q : ℕ) :
    (inst.phaseHalf q : ℝ) = (inst.phaseStart q : ℝ) / 2 := by
  have h2 := inst.two_mul_phaseHalf q
  have h2r : (2 : ℝ) * (inst.phaseHalf q : ℝ) = (inst.phaseStart q : ℝ) := by exact_mod_cast h2
  linarith

private lemma measurable_hatLambdaStar_sub_epsC_le {I_r I_c J K : Type*} [Fintype I_r]
    [Nonempty I_r] [Fintype J] [Fintype K] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (inst : AllocationInstance I_r I_c J K) (δ : ℝ) (q : ℕ) :
    MeasurableSet[historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)]
      {ω : SamplePath I_r I_c J K | inst.hatLambdaStar q ω - inst.epsC δ q ≤ inst.lpSVal} :=
  ((inst.measurable_hatLambdaStar q).sub_const _) measurableSet_Iic

private lemma measurable_lpSVal_le_scaled_hatLambdaStar {I_r I_c J K : Type*} [Fintype I_r]
    [Nonempty I_r] [Fintype I_c] [Nonempty I_c] [Fintype J] [Fintype K] [MeasurableSpace J]
    [DiscreteMeasurableSpace J] (inst : AllocationInstance I_r I_c J K) (δ : ℝ) (q : ℕ) :
    MeasurableSet[historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)]
      {ω : SamplePath I_r I_c J K |
        inst.lpSVal ≤ (1 + inst.epsA δ q) * inst.hatLambdaStar q ω + inst.epsB δ q} :=
  ((measurable_const.mul (inst.measurable_hatLambdaStar q)).add_const _) measurableSet_Ici

/-- **Lemma `lem:emp` lower bound (`iMWU_v7.tex`, lines 567, 907–936)**:
For every `0 < δ ≤ 1` and every phase `q : ℕ`,
`\Pr(\hat{\lambda}_*^{(q)} - \epsilon_C^{(q)} > \lambda_*) \le \delta`. -/
theorem lem_emp_lower {I_r I_c J K : Type*} [Fintype I_r] [Nonempty I_r] [Finite I_c]
    [Fintype J] [Fintype K] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (inst : AllocationInstance I_r I_c J K) [hreg : inst.IsRegular]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q : ℕ) :
    inst.pathMeasure.real
      {ω : SamplePath I_r I_c J K | inst.lpSVal < inst.hatLambdaStar q ω - inst.epsC δ q} ≤ δ := by
  let : Fintype I_c := Fintype.ofFinite I_c
  by_cases hcap : inst.epsC δ q = inst.wMax
  · have hemp : {ω : SamplePath I_r I_c J K |
        inst.lpSVal < inst.hatLambdaStar q ω - inst.epsC δ q} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [hcap]
      linarith [inst.hatLambdaStar_le_wMax q ω, inst.lpSVal_nonneg]
    rw [hemp, measureReal_empty]; exact hδ0.le
  · obtain ⟨α, β, ρ, hd, _hρ, hβ, hobj⟩ := inst.exists_lpSDual_optimal
    let s : Finset ℕ := Finset.Ico (inst.phaseHalf q) (inst.phaseStart q)
    let N : ℕ := inst.phaseHalf q
    have hNpos : 0 < N := inst.one_le_phaseHalf q
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hcard : s.card = N := by
      have h2 := inst.two_mul_phaseHalf q
      simp [s, N, Nat.card_Ico]; omega
    let X : ℕ → SamplePath I_r I_c J K → ℝ := fun t ω ↦ β (arrivalRV t ω)
    have h_indep : iIndepFun X inst.pathMeasure := inst.iIndepFun_comp_arrivalRV β
    have hX : ∀ t ∈ s, AEMeasurable (X t) inst.pathMeasure := fun t _ ↦
      ((Measurable.of_discrete (f := β)).comp (measurable_arrivalRV t)).aemeasurable
    have h_mem : ∀ t ∈ s, ∀ᵐ ω ∂inst.pathMeasure, X t ω ∈ Set.Icc 0 inst.wMax := fun t _ ↦
      ae_of_all _ fun ω ↦ hβ (arrivalRV t ω)
    have htail := prop_multi_Chernoff_upper h_indep hX hreg.wMax_nonneg h_mem hδ0 hδ1
    let pβ : ℝ := ∑ j : J, (inst.arrivalProb j).toReal * β j
    have hpβ_nn : 0 ≤ pβ := Finset.sum_nonneg fun j _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hβ j).1
    have hpβ_le : pβ ≤ inst.wMax := by
      calc
        pβ ≤ ∑ j : J, (inst.arrivalProb j).toReal * inst.wMax :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hβ j).2 ENNReal.toReal_nonneg
        _ = inst.wMax := by rw [← Finset.sum_mul, inst.arrivalProb.sum_toReal_eq_one, one_mul]
    have hμ : ∑ t ∈ s, inst.pathMeasure[X t] = (N : ℝ) * pβ := by
      have hterm : ∀ t ∈ s, inst.pathMeasure[X t] = pβ := fun t _ ↦
        inst.integral_comp_arrivalRV t β
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
    have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
    have hepsC_eq : inst.epsC δ q =
        2 * inst.wMax * (Real.sqrt (2 * Real.log (1 / δ) / (inst.phaseStart q : ℝ)) +
          2 * Real.log (1 / δ) / (inst.phaseStart q : ℝ)) := by
      rw [epsC_def] at hcap ⊢
      exact min_eq_left (lt_of_not_ge fun hle ↦ hcap (min_eq_right hle)).le
    have hdiv_eq : 2 * Real.log (1 / δ) / (inst.phaseStart q : ℝ) = Real.log (1 / δ) / (N : ℝ) := by
      rw [show (N : ℝ) = (inst.phaseStart q : ℝ) / 2 from inst.phaseHalf_real_eq_half_phaseStart q]
      ring
    have hsub : {ω : SamplePath I_r I_c J K |
          inst.lpSVal < inst.hatLambdaStar q ω - inst.epsC δ q} ⊆
        {ω | (∑ t ∈ s, inst.pathMeasure[X t]) +
            2 * Real.sqrt (inst.wMax * (∑ t ∈ s, inst.pathMeasure[X t]) * Real.log (1 / δ)) +
            2 * inst.wMax * Real.log (1 / δ) < ∑ t ∈ s, X t ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      obtain ⟨yHat, hyHat, hyHat_obj⟩ := inst.exists_lpRS_optimal (inst.empiricalDist q ω)
      have hhat_le : inst.hatLambdaStar q ω ≤
          ∑ j : J, inst.empiricalDist q ω j * β j + ∑ i : I_c, inst.capacity i * α i := by
        rw [hatLambdaStar_def, ← hyHat_obj, ← lpRSDualObj_def inst (inst.empiricalDist q ω) α β]
        exact inst.lpRSObj_le_lpRSDualObj (inst.empiricalDist_nonneg q ω) hyHat hd
      have hdual_eq : inst.lpSVal = pβ + ∑ i : I_c, inst.capacity i * α i := by
        rw [← hobj, lpSDualObj_eq_lpRSDualObj, lpRSDualObj_def]
      have hdiff : pβ + inst.epsC δ q < ∑ j : J, inst.empiricalDist q ω j * β j := by linarith
      have hmul := mul_lt_mul_of_pos_left hdiff hNr
      rw [mul_add, inst.sum_empiricalDist_mul_eq q ω β, hepsC_eq, hdiv_eq] at hmul
      have hsqrt_eq : (N : ℝ) * (2 * inst.wMax * Real.sqrt (Real.log (1 / δ) / (N : ℝ))) =
          2 * Real.sqrt (inst.wMax * ((N : ℝ) * inst.wMax) * Real.log (1 / δ)) := by
        have hsq : Real.sqrt ((N : ℝ) ^ 2) = (N : ℝ) := Real.sqrt_sq hNr.le
        calc
          (N : ℝ) * (2 * inst.wMax * Real.sqrt (Real.log (1 / δ) / (N : ℝ)))
            = 2 * (inst.wMax * (Real.sqrt ((N : ℝ) ^ 2) *
                Real.sqrt (Real.log (1 / δ) / (N : ℝ)))) := by rw [hsq]; ring
          _ = 2 * (Real.sqrt (inst.wMax ^ 2) *
                Real.sqrt ((N : ℝ) ^ 2 * (Real.log (1 / δ) / (N : ℝ)))) := by
              rw [Real.sqrt_sq hreg.wMax_nonneg, ← Real.sqrt_mul (sq_nonneg _)]
          _ = 2 * Real.sqrt (inst.wMax ^ 2 * ((N : ℝ) ^ 2 * (Real.log (1 / δ) / (N : ℝ)))) := by
              rw [← Real.sqrt_mul (sq_nonneg _)]
          _ = 2 * Real.sqrt (inst.wMax * ((N : ℝ) * inst.wMax) * Real.log (1 / δ)) := by
              congr 2; field_simp [hNr.ne']
      have hlin_eq : (N : ℝ) * (2 * inst.wMax * (Real.log (1 / δ) / (N : ℝ))) =
          2 * inst.wMax * Real.log (1 / δ) := by field_simp [hNr.ne']
      have hbound : 2 * Real.sqrt (inst.wMax * ((N : ℝ) * pβ) * Real.log (1 / δ)) ≤
          2 * Real.sqrt (inst.wMax * ((N : ℝ) * inst.wMax) * Real.log (1 / δ)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpβ_le hNr.le) hreg.wMax_nonneg)
          hlog)) (by norm_num)
      rw [mul_add, mul_add, hsqrt_eq, hlin_eq] at hmul
      rw [hμ]
      linarith
    exact (measureReal_mono hsub).trans htail

section UpperAndGoodEmp

variable {I_r I_c J K : Type*} [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Nonempty I_c]
  [Fintype J] [Fintype K] [MeasurableSpace J] [DiscreteMeasurableSpace J]
  (inst : AllocationInstance I_r I_c J K)

/-- **Lemma `lem:emp` repaired upper bound (`iMWU_v7.tex`, lines 568, 880–906)**:
For every `0 < δ ≤ 1` and every phase `q : ℕ`,
`\Pr(\lambda_* > (1 + \epsilon_A^{(q)}) \hat{\lambda}_*^{(q)} + \epsilon_B^{(q)}) \le 2\delta`.
This multiplicative form holds at arbitrary `wMax ≥ 0` without assuming `wMax ≤ 1`. -/
theorem lem_emp_upper [hreg : inst.IsRegular] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q : ℕ) :
    inst.pathMeasure.real
      {ω : SamplePath I_r I_c J K |
        (1 + inst.epsA δ q) * inst.hatLambdaStar q ω + inst.epsB δ q < inst.lpSVal} ≤ 2 * δ := by
  obtain ⟨y, hy, hy_obj⟩ := inst.exists_lpS_optimal
  let s : Finset ℕ := Finset.Ico (inst.phaseHalf q) (inst.phaseStart q)
  let N : ℕ := inst.phaseHalf q
  have hNpos : 0 < N := inst.one_le_phaseHalf q
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hcard : s.card = N := by
    have h2 := inst.two_mul_phaseHalf q
    simp [s, N, Nat.card_Ico]; omega
  let δc : ℝ := δ / (Fintype.card I_c : ℝ)
  have hIc_pos : (0 : ℝ) < Fintype.card I_c := Nat.cast_pos.mpr Fintype.card_pos
  have hIc_ge1 : (1 : ℝ) ≤ Fintype.card I_c := by exact_mod_cast Fintype.card_pos (α := I_c)
  have hδc0 : 0 < δc := div_pos hδ0 hIc_pos
  have hδc1 : δc ≤ 1 := (div_le_one hIc_pos).mpr (hδ1.trans hIc_ge1)
  have hlogc : 0 ≤ Real.log ((Fintype.card I_c : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (hδ1.trans hIc_ge1))
  have hlogc_eq : Real.log (1 / δc) = Real.log ((Fintype.card I_c : ℝ) / δ) := by
    dsimp only [δc]; rw [one_div_div]
  let g : I_c → J → ℝ := fun i j ↦ ∑ k : K, inst.expectedVolume i j k * y j k
  let Ec : I_c → Set (SamplePath I_r I_c J K) := fun i ↦
    {ω | (∑ t ∈ s, inst.pathMeasure[fun ω' ↦ g i (arrivalRV t ω')]) +
      2 * Real.sqrt (inst.gamma * (∑ t ∈ s, inst.pathMeasure[fun ω' ↦ g i (arrivalRV t ω')]) *
        Real.log (1 / δc)) +
      2 * inst.gamma * Real.log (1 / δc) < ∑ t ∈ s, g i (arrivalRV t ω)}
  have hEc_le : ∀ i : I_c, inst.pathMeasure.real (Ec i) ≤ δc := fun i ↦ by
    refine prop_multi_Chernoff_upper (inst.iIndepFun_comp_arrivalRV (g i))
      (fun t _ ↦ ((Measurable.of_discrete (f := g i)).comp (measurable_arrivalRV t)).aemeasurable)
      inst.gamma_nonneg (fun t _ ↦ ae_of_all _ fun ω ↦ ?_) hδc0 hδc1
    refine ⟨Finset.sum_nonneg fun k _ ↦
      mul_nonneg (inst.expectedVolume_nonneg i _ k) (hy.1 _ k), ?_⟩
    calc
      g i (arrivalRV t ω) ≤ ∑ k : K, inst.gamma * y (arrivalRV t ω) k :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (inst.expectedVolume_le_gamma i _ k) (hy.1 _ k)
      _ = inst.gamma * ∑ k : K, y (arrivalRV t ω) k := (Finset.mul_sum _ _ _).symm
      _ ≤ inst.gamma * 1 := mul_le_mul_of_nonneg_left (hy.2.1 _) inst.gamma_nonneg
      _ = inst.gamma := mul_one _
  let δr : ℝ := δ / (Fintype.card I_r : ℝ)
  have hIr_pos : (0 : ℝ) < Fintype.card I_r := Nat.cast_pos.mpr Fintype.card_pos
  have hIr_ge1 : (1 : ℝ) ≤ Fintype.card I_r := by exact_mod_cast Fintype.card_pos (α := I_r)
  have hδr0 : 0 < δr := div_pos hδ0 hIr_pos
  have hδr1 : δr ≤ 1 := (div_le_one hIr_pos).mpr (hδ1.trans hIr_ge1)
  have hlogr : 0 ≤ Real.log ((Fintype.card I_r : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (hδ1.trans hIr_ge1))
  have hlogr_eq : Real.log (1 / δr) = Real.log ((Fintype.card I_r : ℝ) / δ) := by
    dsimp only [δr]; rw [one_div_div]
  let h : I_r → J → ℝ := fun i j ↦ ∑ k : K, inst.expectedReward i j k * y j k
  let Er : I_r → Set (SamplePath I_r I_c J K) := fun i ↦
    {ω | ∑ t ∈ s, h i (arrivalRV t ω) <
      (∑ t ∈ s, inst.pathMeasure[fun ω' ↦ h i (arrivalRV t ω')]) -
        Real.sqrt (2 * inst.wMax * (∑ t ∈ s, inst.pathMeasure[fun ω' ↦ h i (arrivalRV t ω')]) *
          Real.log (1 / δr))}
  have hEr_le : ∀ i : I_r, inst.pathMeasure.real (Er i) ≤ δr := fun i ↦ by
    refine prop_multi_Chernoff_lower (inst.iIndepFun_comp_arrivalRV (h i))
      (fun t _ ↦ ((Measurable.of_discrete (f := h i)).comp (measurable_arrivalRV t)).aemeasurable)
      hreg.wMax_nonneg (fun t _ ↦ ae_of_all _ fun ω ↦ ?_) hδr0 hδr1
    refine ⟨Finset.sum_nonneg fun k _ ↦
      mul_nonneg (inst.expectedReward_nonneg i _ k) (hy.1 _ k), ?_⟩
    calc
      h i (arrivalRV t ω) ≤ ∑ k : K, inst.wMax * y (arrivalRV t ω) k :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (inst.expectedReward_le_wMax i _ k) (hy.1 _ k)
      _ = inst.wMax * ∑ k : K, y (arrivalRV t ω) k := (Finset.mul_sum _ _ _).symm
      _ ≤ inst.wMax * 1 := mul_le_mul_of_nonneg_left (hy.2.1 _) hreg.wMax_nonneg
      _ = inst.wMax := mul_one _
  have hsub : {ω : SamplePath I_r I_c J K |
        (1 + inst.epsA δ q) * inst.hatLambdaStar q ω + inst.epsB δ q < inst.lpSVal} ⊆
      (⋃ i : I_c, Ec i) ∪ (⋃ i : I_r, Er i) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨hnotc, hnotr⟩ := hnot
    have hεA_nn : 0 ≤ inst.epsA δ q := inst.epsA_nonneg hδ0 hδ1 q
    have h1εA_pos : 0 < 1 + inst.epsA δ q := by linarith
    let yHat : J → K → ℝ := fun j k ↦ y j k / (1 + inst.epsA δ q)
    have hyHat_feas : inst.IsLPRSFeasible (inst.empiricalDist q ω) yHat := by
      refine ⟨fun j k ↦ div_nonneg (hy.1 j k) h1εA_pos.le, fun j ↦ ?_, fun i ↦ ?_⟩
      · rw [← Finset.sum_div]
        exact (div_le_one h1εA_pos).mpr ((hy.2.1 j).trans (by linarith))
      · have hnotci : ¬ ω ∈ Ec i := hnotc i
        simp only [Ec, Set.mem_ofPred_eq, not_lt] at hnotci
        have hsum_mean : ∑ t ∈ s, inst.pathMeasure[fun ω' ↦ g i (arrivalRV t ω')] =
            (N : ℝ) * ∑ j : J, (inst.arrivalProb j).toReal * g i j := by
          have hterm : ∀ t ∈ s, inst.pathMeasure[fun ω' ↦ g i (arrivalRV t ω')] =
              ∑ j : J, (inst.arrivalProb j).toReal * g i j := fun t _ ↦
            inst.integral_comp_arrivalRV t (g i)
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
        have hmean_le : ∑ j : J, (inst.arrivalProb j).toReal * g i j ≤ inst.capacity i := by
          have := hy.2.2 i
          simpa [g, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using this
        have hμ_le : ∑ t ∈ s, inst.pathMeasure[fun ω' ↦ g i (arrivalRV t ω')] ≤
            (N : ℝ) * inst.capacity i := by
          rw [hsum_mean]; exact mul_le_mul_of_nonneg_left hmean_le hNr.le
        have hci_pos : 0 < inst.capacity i := hreg.capacity_pos i
        have hμ_nn : 0 ≤ ∑ t ∈ s, inst.pathMeasure[fun ω' ↦ g i (arrivalRV t ω')] := by
          rw [hsum_mean]; exact mul_nonneg hNr.le (Finset.sum_nonneg fun j _ ↦
            mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun k _ ↦
              mul_nonneg (inst.expectedVolume_nonneg i j k) (hy.1 j k)))
        have hsum_emp : ∑ t ∈ s, g i (arrivalRV t ω) ≤
            (N : ℝ) * inst.capacity i * (1 + inst.epsA δ q) := by
          have h1 : ∑ t ∈ s, g i (arrivalRV t ω) ≤ (N : ℝ) * inst.capacity i +
              2 * Real.sqrt (inst.gamma * ((N : ℝ) * inst.capacity i) *
                Real.log ((Fintype.card I_c : ℝ) / δ)) +
              2 * inst.gamma * Real.log ((Fintype.card I_c : ℝ) / δ) := by
            rw [← hlogc_eq]
            refine hnotci.trans (add_le_add (add_le_add hμ_le ?_) le_rfl)
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hμ_le inst.gamma_nonneg) (hlogc_eq ▸ hlogc))) (by norm_num)
          have hsqrt_eq : 2 * Real.sqrt (inst.gamma * ((N : ℝ) * inst.capacity i) *
                Real.log ((Fintype.card I_c : ℝ) / δ)) =
              (N : ℝ) * inst.capacity i * (2 * Real.sqrt (2 * inst.gamma /
                (inst.capacity i * (inst.phaseStart q : ℝ)) *
                  Real.log ((Fintype.card I_c : ℝ) / δ))) := by
            have hNc : (N : ℝ) * inst.capacity i =
                Real.sqrt (((N : ℝ) * inst.capacity i) ^ 2) :=
              (Real.sqrt_sq (mul_nonneg hNr.le hci_pos.le)).symm
            conv_rhs => rw [mul_left_comm, hNc, ← Real.sqrt_mul (sq_nonneg _)]
            congr 2
            rw [show (N : ℝ) = (inst.phaseStart q : ℝ) / 2 from
              inst.phaseHalf_real_eq_half_phaseStart q]
            have hps : (inst.phaseStart q : ℝ) ≠ 0 :=
              (Nat.cast_pos.mpr (inst.phaseStart_pos q)).ne'
            field_simp [hps, hci_pos.ne']
          have hlin_eq : 2 * inst.gamma * Real.log ((Fintype.card I_c : ℝ) / δ) =
              (N : ℝ) * inst.capacity i * (4 * inst.gamma /
                (inst.capacity i * (inst.phaseStart q : ℝ)) *
                  Real.log ((Fintype.card I_c : ℝ) / δ)) := by
            rw [show (N : ℝ) = (inst.phaseStart q : ℝ) / 2 from
              inst.phaseHalf_real_eq_half_phaseStart q]
            have hps : (inst.phaseStart q : ℝ) ≠ 0 :=
              (Nat.cast_pos.mpr (inst.phaseStart_pos q)).ne'
            field_simp [hps, hci_pos.ne']; ring
          have hcmin_le : inst.cMin ≤ inst.capacity i := inst.cMin_le_capacity i
          have hps_pos : (0 : ℝ) < inst.phaseStart q := Nat.cast_pos.mpr (inst.phaseStart_pos q)
          have hterm1 : 2 * Real.sqrt (2 * inst.gamma /
                (inst.capacity i * (inst.phaseStart q : ℝ)) *
                  Real.log ((Fintype.card I_c : ℝ) / δ)) ≤
              2 * Real.sqrt (2 * inst.gamma / (inst.cMin * (inst.phaseStart q : ℝ)) *
                  Real.log ((Fintype.card I_c : ℝ) / δ)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) inst.gamma_nonneg)
                (mul_pos inst.cMin_pos hps_pos) (mul_le_mul_of_nonneg_right hcmin_le hps_pos.le))
              hlogc)) (by norm_num)
          have hterm2 : 4 * inst.gamma / (inst.capacity i * (inst.phaseStart q : ℝ)) *
                Real.log ((Fintype.card I_c : ℝ) / δ) ≤
              4 * inst.gamma / (inst.cMin * (inst.phaseStart q : ℝ)) *
                  Real.log ((Fintype.card I_c : ℝ) / δ) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
              (mul_nonneg (by norm_num) inst.gamma_nonneg) (mul_pos inst.cMin_pos hps_pos)
              (mul_le_mul_of_nonneg_right hcmin_le hps_pos.le)) hlogc
          rw [hsqrt_eq, hlin_eq] at h1
          have h2 : (N : ℝ) * inst.capacity i + (N : ℝ) * inst.capacity i * (2 * Real.sqrt
                (2 * inst.gamma / (inst.capacity i * (inst.phaseStart q : ℝ)) *
                  Real.log ((Fintype.card I_c : ℝ) / δ))) +
              (N : ℝ) * inst.capacity i * (4 * inst.gamma / (inst.capacity i *
                (inst.phaseStart q : ℝ)) * Real.log ((Fintype.card I_c : ℝ) / δ)) ≤
              (N : ℝ) * inst.capacity i * (1 + inst.epsA δ q) := by
            rw [epsA_def]; nlinarith [mul_nonneg hNr.le hci_pos.le]
          exact h1.trans h2
        have hemp_sum : (N : ℝ) * ∑ j : J, ∑ k : K,
            inst.empiricalDist q ω j * inst.expectedVolume i j k * y j k =
            ∑ t ∈ s, g i (arrivalRV t ω) := by
          rw [← inst.sum_empiricalDist_mul_eq q ω (g i)]
          refine congrArg ((N : ℝ) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
          simp only [g, Finset.mul_sum, mul_assoc]
        have hscaled : ∑ j : J, ∑ k : K,
            inst.empiricalDist q ω j * inst.expectedVolume i j k * yHat j k =
            (∑ j : J, ∑ k : K, inst.empiricalDist q ω j * inst.expectedVolume i j k * y j k) /
              (1 + inst.epsA δ q) := by
          simp_rw [yHat, ← mul_div_assoc, ← Finset.sum_div]
        rw [hscaled, div_le_iff₀ h1εA_pos]
        exact le_of_mul_le_mul_left (hemp_sum.symm ▸ (by simpa [mul_assoc] using hsum_emp)) hNr
    have hobj_ge : (inst.lpSVal - inst.epsB δ q) / (1 + inst.epsA δ q) ≤
        inst.lpRSObj (inst.empiricalDist q ω) yHat := by
      rw [lpRSObj_def, Finset.le_inf'_iff Finset.univ_nonempty]
      intro i _
      have hnotri : ¬ ω ∈ Er i := hnotr i
      simp only [Er, Set.mem_ofPred_eq, not_lt] at hnotri
      have hsum_mean : ∑ t ∈ s, inst.pathMeasure[fun ω' ↦ h i (arrivalRV t ω')] =
          (N : ℝ) * ∑ j : J, (inst.arrivalProb j).toReal * h i j := by
        have hterm : ∀ t ∈ s, inst.pathMeasure[fun ω' ↦ h i (arrivalRV t ω')] =
            ∑ j : J, (inst.arrivalProb j).toReal * h i j := fun t _ ↦
          inst.integral_comp_arrivalRV t (h i)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
      have hmean_ge : inst.lpSVal ≤ ∑ j : J, (inst.arrivalProb j).toReal * h i j := by
        rw [← hy_obj, lpSObj_eq_lpRSObj, lpRSObj_def]
        have hi := Finset.inf'_le (inst.lpRSReward (fun j ↦ (inst.arrivalProb j).toReal) y)
          (Finset.mem_univ i)
        refine hi.trans_eq ?_
        simp [lpRSReward_def, h, Finset.mul_sum, mul_assoc]
      have hmean_le : ∑ j : J, (inst.arrivalProb j).toReal * h i j ≤ inst.wMax := by
        calc
          ∑ j : J, (inst.arrivalProb j).toReal * h i j
            ≤ ∑ j : J, (inst.arrivalProb j).toReal * inst.wMax := by
              refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
                ENNReal.toReal_nonneg
              calc
                h i j ≤ ∑ k : K, inst.wMax * y j k := Finset.sum_le_sum fun k _ ↦
                  mul_le_mul_of_nonneg_right (inst.expectedReward_le_wMax i j k) (hy.1 j k)
                _ = inst.wMax * ∑ k : K, y j k := (Finset.mul_sum _ _ _).symm
                _ ≤ inst.wMax * 1 := mul_le_mul_of_nonneg_left (hy.2.1 j) hreg.wMax_nonneg
                _ = inst.wMax := mul_one _
          _ = inst.wMax := by rw [← Finset.sum_mul, inst.arrivalProb.sum_toReal_eq_one, one_mul]
      have hμ_ge : (N : ℝ) * inst.lpSVal ≤
          ∑ t ∈ s, inst.pathMeasure[fun ω' ↦ h i (arrivalRV t ω')] := by
        rw [hsum_mean]; exact mul_le_mul_of_nonneg_left hmean_ge hNr.le
      have hμ_le : ∑ t ∈ s, inst.pathMeasure[fun ω' ↦ h i (arrivalRV t ω')] ≤
          (N : ℝ) * inst.wMax := by
        rw [hsum_mean]; exact mul_le_mul_of_nonneg_left hmean_le hNr.le
      have hsqrt_eq : Real.sqrt (2 * inst.wMax * ((N : ℝ) * inst.wMax) *
            Real.log ((Fintype.card I_r : ℝ) / δ)) = (N : ℝ) * inst.epsB δ q := by
        rw [epsB_def, show (N : ℝ) = (inst.phaseStart q : ℝ) / 2 from
          inst.phaseHalf_real_eq_half_phaseStart q]
        have hsqrtN : Real.sqrt ((inst.phaseStart q : ℝ) ^ 2) = (inst.phaseStart q : ℝ) :=
          Real.sqrt_sq (Nat.cast_nonneg _)
        calc
          Real.sqrt (2 * inst.wMax * ((inst.phaseStart q : ℝ) / 2 * inst.wMax) *
                Real.log ((Fintype.card I_r : ℝ) / δ))
            = Real.sqrt ((inst.wMax ^ 2) *
                ((inst.phaseStart q : ℝ) * Real.log ((Fintype.card I_r : ℝ) / δ))) := by
              congr 1; ring
          _ = inst.wMax * Real.sqrt ((inst.phaseStart q : ℝ) ^ 2 *
                (Real.log ((Fintype.card I_r : ℝ) / δ) / (inst.phaseStart q : ℝ))) := by
              have hps : (inst.phaseStart q : ℝ) ≠ 0 :=
                (Nat.cast_pos.mpr (inst.phaseStart_pos q)).ne'
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hreg.wMax_nonneg]
              congr 2; field_simp [hps]
          _ = (inst.phaseStart q : ℝ) / 2 * (2 * inst.wMax *
                Real.sqrt (Real.log ((Fintype.card I_r : ℝ) / δ) / (inst.phaseStart q : ℝ))) := by
              rw [Real.sqrt_mul (sq_nonneg _), hsqrtN]; ring
      have hsum_ge : (N : ℝ) * (inst.lpSVal - inst.epsB δ q) ≤ ∑ t ∈ s, h i (arrivalRV t ω) := by
        rw [mul_sub, ← hsqrt_eq]
        have h1 : Real.sqrt (2 * inst.wMax *
              (∑ t ∈ s, inst.pathMeasure[fun ω' ↦ h i (arrivalRV t ω')]) * Real.log (1 / δr)) ≤
            Real.sqrt (2 * inst.wMax * ((N : ℝ) * inst.wMax) *
              Real.log ((Fintype.card I_r : ℝ) / δ)) := by
          rw [hlogr_eq]
          exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hμ_le (mul_nonneg (by norm_num) hreg.wMax_nonneg)) hlogr)
        linarith
      have hemp_sum : (N : ℝ) * ∑ j : J, ∑ k : K,
          inst.empiricalDist q ω j * inst.expectedReward i j k * y j k =
          ∑ t ∈ s, h i (arrivalRV t ω) := by
        rw [← inst.sum_empiricalDist_mul_eq q ω (h i)]
        refine congrArg ((N : ℝ) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        simp only [h, Finset.mul_sum, mul_assoc]
      have hreward : inst.lpRSReward (inst.empiricalDist q ω) yHat i =
          (∑ j : J, ∑ k : K, inst.empiricalDist q ω j * inst.expectedReward i j k * y j k) /
            (1 + inst.epsA δ q) := by
        simp_rw [lpRSReward_def, yHat, ← mul_div_assoc, ← Finset.sum_div]
      rw [hreward, div_le_div_iff_of_pos_right h1εA_pos]
      exact le_of_mul_le_mul_left (hemp_sum.symm ▸ hsum_ge) hNr
    have hle : (inst.lpSVal - inst.epsB δ q) / (1 + inst.epsA δ q) ≤ inst.hatLambdaStar q ω :=
      hobj_ge.trans (inst.lpRSObj_le_lpRSVal hyHat_feas)
    rw [div_le_iff₀' h1εA_pos] at hle
    simp only [Set.mem_ofPred_eq] at hω
    linarith
  have h1 : inst.pathMeasure.real
        {ω : SamplePath I_r I_c J K |
          (1 + inst.epsA δ q) * inst.hatLambdaStar q ω + inst.epsB δ q < inst.lpSVal} ≤
      inst.pathMeasure.real ((⋃ i : I_c, Ec i) ∪ (⋃ i : I_r, Er i)) :=
    measureReal_mono hsub
  have h2 := measureReal_union_le (μ := inst.pathMeasure) (⋃ i : I_c, Ec i) (⋃ i : I_r, Er i)
  have h3 := measureReal_iUnion_le inst.pathMeasure Ec
  have h4 := measureReal_iUnion_le inst.pathMeasure Er
  have h5 : ∑ i : I_c, inst.pathMeasure.real (Ec i) ≤ δ :=
    (Finset.sum_le_sum fun i _ ↦ hEc_le i).trans (by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, δc]
      rw [mul_div_cancel₀ _ hIc_pos.ne'])
  have h6 : ∑ i : I_r, inst.pathMeasure.real (Er i) ≤ δ :=
    (Finset.sum_le_sum fun i _ ↦ hEr_le i).trans (by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, δr]
      rw [mul_div_cancel₀ _ hIr_pos.ne'])
  linarith

/-- Under `wMax ≤ 1`, `lem_emp_upper` specializes to the paper's additive bound
`\Pr(\lambda_* > \hat{\lambda}_*^{(q)} + \epsilon_A^{(q)} + \epsilon_B^{(q)}) \le 2\delta`. -/
theorem lem_emp_upper_of_wMax_le_one [inst.IsRegular] (hw : inst.wMax ≤ 1) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q : ℕ) :
    inst.pathMeasure.real
      {ω : SamplePath I_r I_c J K |
        inst.hatLambdaStar q ω + inst.epsA δ q + inst.epsB δ q < inst.lpSVal} ≤ 2 * δ := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans (inst.lem_emp_upper hδ0 hδ1 q)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hhat : inst.hatLambdaStar q ω ≤ 1 := (inst.hatLambdaStar_le_wMax q ω).trans hw
  have hεA : 0 ≤ inst.epsA δ q := inst.epsA_nonneg hδ0 hδ1 q
  nlinarith

/-- High-probability empirical-LP event on phase `q`, `historySigma (inst.phaseStart q)`-measurable
with probability `≥ 1 - 3 * δ`. -/
def goodEmpEvent (δ : ℝ) (q : ℕ) : Set (SamplePath I_r I_c J K) :=
  {ω | inst.hatLambdaStar q ω - inst.epsC δ q ≤ inst.lpSVal} ∩
    {ω | inst.lpSVal ≤ (1 + inst.epsA δ q) * inst.hatLambdaStar q ω + inst.epsB δ q}

theorem measurableSet_goodEmpEvent (δ : ℝ) (q : ℕ) :
    MeasurableSet[historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)]
      (inst.goodEmpEvent δ q) :=
  (inst.measurable_hatLambdaStar_sub_epsC_le δ q).inter
    (inst.measurable_lpSVal_le_scaled_hatLambdaStar δ q)

theorem prob_goodEmpEvent [inst.IsRegular] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q : ℕ) :
    1 - 3 * δ ≤ inst.pathMeasure.real (inst.goodEmpEvent δ q) := by
  have hmeas : MeasurableSet (inst.goodEmpEvent δ q) :=
    historySigma_le (inst.phaseStart q) _ (inst.measurableSet_goodEmpEvent δ q)
  refine measureReal_compl_ge hmeas ?_
  have hc : (inst.goodEmpEvent δ q)ᶜ =
      {ω | inst.lpSVal < inst.hatLambdaStar q ω - inst.epsC δ q} ∪
      {ω | (1 + inst.epsA δ q) * inst.hatLambdaStar q ω + inst.epsB δ q < inst.lpSVal} := by
    ext ω; simp only [Set.mem_compl_iff, goodEmpEvent, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_union, not_and_or, not_le]
  rw [hc]
  exact (measureReal_union_le _ _).trans
    (by linarith [inst.lem_emp_lower hδ0 hδ1 q, inst.lem_emp_upper hδ0 hδ1 q])

end UpperAndGoodEmp

end EmpiricalLP

end AllocationInstance

end Papers.arxiv_2212_02855
