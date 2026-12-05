module

/- Source paper attribution (adapted work):
   Title: A Geometric(1/2) Distribution Associated with Record Breaking
   Authors: Daniel Q. Naiman, Fred Torcaso
   Source: https://arxiv.org/abs/2210.08426 (arXiv:2210.08426, 2022-10-15)
   Copyright: Copyright (c) 2022 Daniel Q. Naiman and Fred Torcaso
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
     https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Provided as-is without warranties per Section 5 of CC BY 4.0.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors is implied. -/

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2210_08426.CellDecompositions
public import Papers.arxiv_2210_08426.CellIntegrals
public import Papers.arxiv_2210_08426.NestedChainSums
public import Papers.arxiv_2210_08426.UniformReduction

import TauCeti.Data.Fin.Tuple.OrderStatistic
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# The Geometric(1/2) Limiting Distribution of Broken Pareto Records

This module completes the formalization of Daniel Q. Naiman and Fred Torcaso, *A Geometric(1/2)
Distribution Associated with Record Breaking* (`arXiv:2210.08426`,
`Manuscript.tex`, lines 1–344), combining Pareto record definitions
(`ParetoRecords`), index-chain cell decompositions (`CellDecompositions`), probability integral
transform (`UniformReduction`), exact `Uniform(0, 1)` cell integrals (`CellIntegrals`), and nested
chain asymptotics (`NestedChainSums`) to prove `P[B_n = k] → 1 / 2 ^ (k + 1)` for every `k : ℕ`,
along with exact finite-`n` formulas for `k = 0` and `k = 1`, setwise convergence to
`Geometric(1/2)`, a concrete `Uniform(0, 1)` product-space joint satisfiability witness, and
compiling counterexamples for every source erratum.

## Main declarations

- **`k = 0` and `k = 1` finite-`n` laws**:
  `Papers.«arxiv-2210.08426».probReal_paretoBrokenCount_eq_zero`,
  `Papers.«arxiv-2210.08426».probReal_paretoBrokenCount_eq_one_and_recordCount_eq_one`,
  `Papers.«arxiv-2210.08426».probReal_paretoBrokenCount_eq_one_and_two_le_recordCount`,
  `Papers.«arxiv-2210.08426».probReal_paretoBrokenCount_eq_one`.
- **General `k ≥ 1` cell probability and main Geometric(1/2) limit theorem**:
  `Papers.«arxiv-2210.08426».probReal_paretoBrokenCount_eq_and_recordCount_ge`,
  `Papers.«arxiv-2210.08426».probReal_paretoBrokenCount_eq_add_nestedChainSum`,
  `Papers.«arxiv-2210.08426».tendsto_probReal_paretoBrokenCount_eq`,
  `Papers.«arxiv-2210.08426».tendsto_probReal_paretoBrokenCount_eq_of_continuous_cdf`,
  `Papers.«arxiv-2210.08426».tendsto_probReal_paretoBrokenCount_eq_geometricMeasure`,
  `Papers.«arxiv-2210.08426».tendsto_probReal_paretoBrokenCount_mem_geometricMeasure`.
- **Intended-domain joint witness and compiled-source discrepancy disproofs**:
  `Papers.«arxiv-2210.08426».uniformInfinitePi_satisfies_paretoHypotheses`,
  `Papers.«arxiv-2210.08426».paretoRecordCount_neg_cast_one_eq_two`,
  `Papers.«arxiv-2210.08426».probReal_paretoBrokenCount_eq_one_ne_printed`,
  `Papers.«arxiv-2210.08426».not_tendstoInMeasure_paretoRecordCount_div_log_zero`,
  `Papers.«arxiv-2210.08426».not_ae_tendsto_paretoRecordCount_div_log_zero`,
  `Papers.«arxiv-2210.08426».probReal_printed_cellEvent_five_three_ne`,
  `Papers.«arxiv-2210.08426».sum_Icc_inv_sub_printed_ne`,
  `Papers.«arxiv-2210.08426».nestedChainSum_three_two_printed_bdry_ne`,
  `Papers.«arxiv-2210.08426».nestedChainSum_three_printed_sign_ne`.

## Source correspondence

Anchored to `Manuscript.tex` (lines 1–344):
- Abstract and Section 1 (lines 30–33, 72–76): `tendsto_probReal_paretoBrokenCount_eq`,
  `tendsto_probReal_paretoBrokenCount_eq_of_continuous_cdf`,
  `tendsto_probReal_paretoBrokenCount_eq_geometricMeasure`,
  `tendsto_probReal_paretoBrokenCount_mem_geometricMeasure`.
- Proof of Theorem, `k = 0` (line 103): `probReal_paretoBrokenCount_eq_zero`,
  `tendsto_probReal_paretoBrokenCount_eq_zero`.
- Proof of Theorem, `k = 1` (lines 105–164):
  `probReal_paretoBrokenCount_eq_one_and_recordCount_eq_one`,
  `probReal_paretoBrokenCount_eq_one_and_two_le_recordCount`,
  `probReal_paretoBrokenCount_eq_one`, `tendsto_probReal_paretoBrokenCount_eq_one`.
- Proof of Theorem, general `k` (lines 166–340):
  `probReal_paretoBrokenCount_eq_and_recordCount_ge`,
  `probReal_paretoBrokenCount_eq_add_nestedChainSum`, `tendsto_probReal_paretoBrokenCount_eq`.

## Formalization notes

See `README.md#formalization-notes` for documented discrepancies in
`Manuscript.tex` (lines 1–344), compiling counterexamples, and
repaired statements.
-/

public section

namespace Papers.arxiv_2210_08426

open Filter Finset Function MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology Papers.arxiv_2210_08426

/-! ### 1. Uniform Measure Injectivity Helper and `k = 0` Case -/

section BaseCases

private noncomputable def prefixExt (n : ℕ) (v : Fin (n + 1) → ℝ) (i : ℕ) : ℝ :=
  if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0

private lemma ae_injOn_prefixExt_uniform (n : ℕ) :
    ∀ᵐ v ∂(Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1),
      Set.InjOn (prefixExt n v) (Set.Iic n) := by
  let ρ : Measure (Fin (n + 1) → ℝ) :=
    Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1
  have hne : ∀ i j : Fin (n + 1), i ≠ j → ∀ᵐ v ∂ρ, v i ≠ v j := by
    intro i j hij
    simpa only [Measure.infinitePi_eq_pi] using
      (TauCeti.Probability.ae_eval_ne_eval_infinitePi
        (fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1) hij)
  have hall : ∀ᵐ v ∂ρ, ∀ i j : Fin (n + 1), i ≠ j → v i ≠ v j := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ (h hij).elim
    · exact (hne i j hij).mono fun _ hv _ ↦ hv
  refine hall.mono fun v hv i hi j hj hij ↦ ?_
  have hi_le : i ≤ n := Set.mem_Iic.mp hi
  have hj_le : j ≤ n := Set.mem_Iic.mp hj
  have hv_eq : v ⟨i, Nat.lt_succ_of_le hi_le⟩ = v ⟨j, Nat.lt_succ_of_le hj_le⟩ := by
    simpa [prefixExt, hi_le, hj_le] using hij
  by_contra hne_ij
  exact hv _ _ (fun h ↦ hne_ij (Fin.mk.inj h)) hv_eq

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For `n ≥ 1` and an i.i.d. atomless real sequence `X`, the probability that zero records are
broken at time `n` is `1 / 2`. -/
theorem probReal_paretoBrokenCount_eq_zero [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = 0} = 1 / 2 := by
  have hset_eq : {ω | paretoBrokenCount (fun i ↦ X i ω) n = 0} =
      {ω | X n ω < X (n - 1) ω} := by
    ext ω; exact paretoBrokenCount_eq_zero_iff (fun i ↦ X i ω) hn
  rw [hset_eq]
  have hne : n ≠ n - 1 := by omega
  let μ : Measure ℝ := P.map (X 0)
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hid 0).aemeasurable_fst).mpr inferInstance
  let f : Ω → ℝ × ℝ := fun ω ↦ (X n ω, X (n - 1) ω)
  let g : Ω → ℝ × ℝ := fun ω ↦ (X (n - 1) ω, X n ω)
  have hf_meas : AEMeasurable f P :=
    (hid n).aemeasurable_fst.prodMk (hid (n - 1)).aemeasurable_fst
  have hg_meas : AEMeasurable g P :=
    (hid (n - 1)).aemeasurable_fst.prodMk (hid n).aemeasurable_fst
  have hf_map : P.map f = μ.prod μ := by
    rw [(hind.indepFun hne).map_prod_eq_prod_map_map
      (hid n).aemeasurable_fst (hid (n - 1)).aemeasurable_fst,
      (hid n).map_eq, (hid (n - 1)).map_eq]
  have hg_map : P.map g = μ.prod μ := by
    rw [(hind.indepFun hne.symm).map_prod_eq_prod_map_map
      (hid (n - 1)).aemeasurable_fst (hid n).aemeasurable_fst,
      (hid (n - 1)).map_eq, (hid n).map_eq]
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  have hT_meas : MeasurableSet T := measurableSet_le measurable_snd measurable_fst
  have hST_disj : Disjoint S T := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    exact not_lt_of_ge (by simpa [T] using hp2) (by simpa [S] using hp1)
  have hST_univ : S ∪ T = Set.univ := by
    ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S, T]
    exact lt_or_ge p.1 p.2
  have hprob_f : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf_meas).mpr inferInstance
  have hsum_one : (P.map f).real S + (P.map f).real T = 1 := by
    rw [← measureReal_union hST_disj hT_meas, hST_univ, probReal_univ]
  have hS_pre : f ⁻¹' S = {ω | X n ω < X (n - 1) ω} := rfl
  have hT_pre : f ⁻¹' T =ᵐ[P] g ⁻¹' S := by
    refine (ae_ne_of_indepFun_noAtoms hind hid hne).mono fun ω hω ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, S, f, g]
    exact ⟨fun h ↦ lt_of_le_of_ne h hω.symm, le_of_lt⟩
  have h_eq : P.real (f ⁻¹' S) = P.real (g ⁻¹' S) := by
    rw [← map_measureReal_apply_of_aemeasurable hf_meas hS_meas,
      ← map_measureReal_apply_of_aemeasurable hg_meas hS_meas, hf_map, hg_map]
  have hT_eq : (P.map f).real T = P.real (g ⁻¹' S) := by
    rw [map_measureReal_apply_of_aemeasurable hf_meas hT_meas]
    exact measureReal_congr hT_pre
  rw [map_measureReal_apply_of_aemeasurable hf_meas hS_meas, hT_eq, ← h_eq, hS_pre] at hsum_one
  linarith

/-- Limiting probability for `k = 0`: `P[B_n = 0] → 1 / 2 ^ (0 + 1)`. -/
theorem tendsto_probReal_paretoBrokenCount_eq_zero [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] :
    Tendsto (fun n ↦ P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = 0})
      atTop (𝓝 (1 / 2 ^ (0 + 1))) := by
  have hev : (fun n ↦ P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = 0}) =ᶠ[atTop]
      fun _ ↦ (1 / 2 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact probReal_paretoBrokenCount_eq_zero hind hid hn
  rw [show (1 / 2 ^ (0 + 1) : ℝ) = 1 / 2 by norm_num]
  exact tendsto_const_nhds.congr' hev.symm

/-! ### 2. Exact `k = 1` Probability Formula and Limit -/

/-- For `n ≥ 1` and an i.i.d. atomless real sequence `X`,
`P[B_n = 1, R_{n - 1} = 1] = 1 / (n * (n + 1))`. -/
theorem probReal_paretoBrokenCount_eq_one_and_recordCount_eq_one [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = 1 ∧
        paretoRecordCount (fun i ↦ X i ω) (n - 1) = 1} =
      ((n : ℝ) * (n + 1))⁻¹ := by
  rw [probReal_paretoBrokenCount_eq_one_and_recordCount_eq_one_eq_pi_uniform hind hid n]
  let ρ : Measure (Fin (n + 1) → ℝ) :=
    Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1
  have hae :
      {v : Fin (n + 1) → ℝ |
          paretoBrokenCount (prefixExt n v) n = 1 ∧
            paretoRecordCount (prefixExt n v) (n - 1) = 1} =ᵐ[ρ]
        {v : Fin (n + 1) → ℝ |
          (∀ j : Fin (n + 1), j.1 < n - 1 → v j < v ⟨n - 1, by omega⟩) ∧
            v ⟨n - 1, by omega⟩ < v (Fin.last n)} := by
    refine (ae_injOn_prefixExt_uniform n).mono fun v hv ↦ ?_
    simp only [Set.mem_ofPred_eq]
    rw [paretoBrokenCount_eq_one_and_recordCount_eq_one_iff hn hv]
    exact ⟨
      fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ by
        simpa [prefixExt, Nat.lt_succ_iff.mp j.2, show n - 1 ≤ n by omega] using h1 j.1 hj,
        by simpa [prefixExt, show n - 1 ≤ n by omega, Fin.last] using h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ by
        have hj_le : j ≤ n := by omega
        simpa [prefixExt, hj_le, show n - 1 ≤ n by omega] using
          h1 ⟨j, Nat.lt_succ_of_le hj_le⟩ hj,
        by simpa [prefixExt, show n - 1 ≤ n by omega, Fin.last] using h2⟩⟩
  change ρ.real {v : Fin (n + 1) → ℝ |
      paretoBrokenCount (prefixExt n v) n = 1 ∧
        paretoRecordCount (prefixExt n v) (n - 1) = 1} = ((n : ℝ) * (n + 1))⁻¹
  rw [measureReal_congr hae]
  exact measureReal_uniform_orderStat_top_two hn

/-- For `n ≥ 2` and an i.i.d. atomless real sequence `X`,
`P[B_n = 1, R_{n - 1} ≥ 2] = ∑_{i=0}^{n-2} ((n - 1 - i) * (n - i) * (n - i + 1))⁻¹`. -/
theorem probReal_paretoBrokenCount_eq_one_and_two_le_recordCount [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] {n : ℕ} (hn : 2 ≤ n) :
    P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = 1 ∧
        2 ≤ paretoRecordCount (fun i ↦ X i ω) (n - 1)} =
      ∑ i ∈ Finset.range (n - 1),
        (((n - 1 - i : ℕ) : ℝ) * (n - i) * (n - i + 1))⁻¹ := by
  rw [probReal_paretoBrokenCount_eq_one_and_two_le_recordCount_eq_pi_uniform hind hid n]
  let ρ : Measure (Fin (n + 1) → ℝ) :=
    Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1
  let cell : ℕ → Set (Fin (n + 1) → ℝ) := fun i ↦
    {v : Fin (n + 1) → ℝ |
      (∀ j ∈ Finset.Ioo i (n - 1), prefixExt n v j < prefixExt n v (n - 1)) ∧
        prefixExt n v (n - 1) < prefixExt n v n ∧ prefixExt n v n < prefixExt n v i}
  have hcell_eq : ∀ (i : ℕ) (_hi : i < n - 1),
      cell i =
        {v : Fin (n + 1) → ℝ |
          (∀ j : Fin (n + 1), i < j.1 → j.1 < n - 1 → v j < v ⟨n - 1, by omega⟩) ∧
          v ⟨n - 1, by omega⟩ < v (Fin.last n) ∧
          v (Fin.last n) < v ⟨i, by omega⟩} := by
    intro i hi
    ext v
    simp only [Set.mem_ofPred_eq, cell, Finset.mem_Ioo]
    exact ⟨
      fun ⟨h1, h2, h3⟩ ↦ ⟨fun j hji hjn ↦ by
        have hj_le : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
        simpa [prefixExt, hj_le, show n - 1 ≤ n by omega] using h1 j.1 ⟨hji, hjn⟩,
        by simpa [prefixExt, show n - 1 ≤ n by omega, Fin.last] using h2,
        by simpa [prefixExt, show i ≤ n by omega, Fin.last] using h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨fun j hj ↦ by
        have hj_le : j ≤ n := by omega
        simpa [prefixExt, hj_le, show n - 1 ≤ n by omega] using
          h1 ⟨j, Nat.lt_succ_of_le hj_le⟩ hj.1 hj.2,
        by simpa [prefixExt, show n - 1 ≤ n by omega, Fin.last] using h2,
        by simpa [prefixExt, show i ≤ n by omega, Fin.last] using h3⟩⟩
  have hcell_meas : ∀ i ∈ Finset.range (n - 1), MeasurableSet (cell i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hcell_eq i hi]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    have hi_le : i ≤ n := by omega
    refine (MeasurableSet.iInter fun j : Fin (n + 1) ↦
        MeasurableSet.iInter fun _ : i < j.1 ↦
          MeasurableSet.iInter fun _ : j.1 < n - 1 ↦
            measurableSet_lt (measurable_pi_apply (X := fun _ : Fin (n + 1) ↦ ℝ) j)
              (measurable_pi_apply (X := fun _ : Fin (n + 1) ↦ ℝ) ⟨n - 1, by omega⟩)).inter
      ((measurableSet_lt (measurable_pi_apply (X := fun _ : Fin (n + 1) ↦ ℝ) ⟨n - 1, by omega⟩)
        (measurable_pi_apply (X := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n))).inter
      (measurableSet_lt (measurable_pi_apply (X := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n))
        (measurable_pi_apply (X := fun _ : Fin (n + 1) ↦ ℝ) ⟨i, Nat.lt_succ_of_le hi_le⟩)))
  have hcell_disj : (Finset.range (n - 1) : Set ℕ).PairwiseDisjoint cell := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    have e1 := eq_paretoRevIndex_one_of_gap_lt hn (by omega : i₁ ≤ n - 2) hv₁.1 hv₁.2.1 hv₁.2.2
    have e2 := eq_paretoRevIndex_one_of_gap_lt hn (by omega : i₂ ≤ n - 2) hv₂.1 hv₂.2.1 hv₂.2.2
    exact hne (e1.trans e2.symm)
  have hae :
      {v : Fin (n + 1) → ℝ |
          paretoBrokenCount (prefixExt n v) n = 1 ∧
            2 ≤ paretoRecordCount (prefixExt n v) (n - 1)} =ᵐ[ρ]
        ⋃ i ∈ Finset.range (n - 1), cell i := by
    refine (ae_injOn_prefixExt_uniform n).mono fun v hv ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    rw [paretoBrokenCount_eq_one_and_two_le_recordCount_iff hn hv]
    exact ⟨fun ⟨i, hi, hgap, h1, h2⟩ ↦ ⟨i, by omega, hgap, h1, h2⟩,
      fun ⟨i, hi, hgap, h1, h2⟩ ↦ ⟨i, by omega, hgap, h1, h2⟩⟩
  change ρ.real {v : Fin (n + 1) → ℝ |
      paretoBrokenCount (prefixExt n v) n = 1 ∧
        2 ≤ paretoRecordCount (prefixExt n v) (n - 1)} = _
  rw [measureReal_congr hae, measureReal_biUnion_finset hcell_disj (fun i hi ↦ hcell_meas i hi)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hcell_eq i (Finset.mem_range.mp hi)]
  exact measureReal_uniform_cellEvent_one hn (by simp only [Finset.mem_range] at hi; omega)

/-- Exact finite-`n` formula for `P[B_n = 1]` (valid for all `n ≥ 1`):
`P[B_n = 1] = 1 / 4 + 1 / (2 * n * (n + 1))`. -/
theorem probReal_paretoBrokenCount_eq_one [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = 1} =
      1 / 4 + (2 * (n : ℝ) * (n + 1))⁻¹ := by
  have hdecomp :
      P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = 1} =
        P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = 1 ∧
            paretoRecordCount (fun i ↦ X i ω) (n - 1) = 1} +
          P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = 1 ∧
            2 ≤ paretoRecordCount (fun i ↦ X i ω) (n - 1)} := by
    rw [probReal_paretoBrokenCount_eq_pi_uniform hind hid n 1,
      probReal_paretoBrokenCount_eq_one_and_recordCount_eq_one_eq_pi_uniform hind hid n,
      probReal_paretoBrokenCount_eq_one_and_two_le_recordCount_eq_pi_uniform hind hid n]
    let ρ : Measure (Fin (n + 1) → ℝ) :=
      Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1
    let A : Set (Fin (n + 1) → ℝ) := {v | paretoBrokenCount (prefixExt n v) n = 1 ∧
        paretoRecordCount (prefixExt n v) (n - 1) = 1}
    let B : Set (Fin (n + 1) → ℝ) := {v | paretoBrokenCount (prefixExt n v) n = 1 ∧
        2 ≤ paretoRecordCount (prefixExt n v) (n - 1)}
    have hB_meas : MeasurableSet B :=
      (measurableSet_paretoBrokenCount_eq n 1).inter
        ((MeasurableSet.of_discrete (s := Set.Ici 2)).preimage
          (measurable_paretoRecordCount n (n - 1)))
    have hdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro v hv1 hv2
      have h1 : paretoRecordCount (prefixExt n v) (n - 1) = 1 := hv1.2
      have h2 : 2 ≤ paretoRecordCount (prefixExt n v) (n - 1) := hv2.2
      omega
    have hunion : A ∪ B = {v | paretoBrokenCount (prefixExt n v) n = 1} := by
      ext v
      simp only [Set.mem_union, Set.mem_ofPred_eq, A, B]
      have hpos := paretoRecordCount_pos (prefixExt n v) (n - 1)
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hB1
        by_cases hR1 : paretoRecordCount (prefixExt n v) (n - 1) = 1
        · exact Or.inl ⟨hB1, hR1⟩
        · exact Or.inr ⟨hB1, by omega⟩
    change ρ.real {v | paretoBrokenCount (prefixExt n v) n = 1} = ρ.real A + ρ.real B
    rw [← hunion, measureReal_union hdisj hB_meas]
  rw [hdecomp, probReal_paretoBrokenCount_eq_one_and_recordCount_eq_one hind hid hn]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hempty :
        {ω | paretoBrokenCount (fun i ↦ X i ω) 1 = 1 ∧
            2 ≤ paretoRecordCount (fun i ↦ X i ω) (1 - 1)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, Nat.sub_self]
      intro _
      exact not_le_of_gt (Nat.lt_succ_of_le (paretoRecordCount_le (fun i ↦ X i ω) 0))
    rw [hempty, measureReal_empty, add_zero]
    norm_num
  · rw [probReal_paretoBrokenCount_eq_one_and_two_le_recordCount hind hid hn2]
    exact inv_mul_add_sum_range_cubicRecip hn

/-- Limiting probability for `k = 1`: `P[B_n = 1] → 1 / 2 ^ (1 + 1)`. -/
theorem tendsto_probReal_paretoBrokenCount_eq_one [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] :
    Tendsto (fun n ↦ P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = 1})
      atTop (𝓝 (1 / 2 ^ (1 + 1))) := by
  have hev : (fun n ↦ P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = 1}) =ᶠ[atTop]
      fun n ↦ 1 / 4 + (2 * (n : ℝ) * (n + 1))⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact probReal_paretoBrokenCount_eq_one hind hid hn
  have hdenom : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * ((n : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_atTop₀
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun n : ℕ ↦ 1 / 4 + (2 * (n : ℝ) * (n + 1))⁻¹) atTop (𝓝 (1 / 4 + 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hdenom)
  rw [show (1 / 2 ^ (1 + 1) : ℝ) = 1 / 4 + 0 by norm_num]
  exact hlim.congr' hev.symm

end BaseCases

/-! ### 3. General `k ≥ 1` Cell Decomposition and Geometric(1/2) Limit Theorem -/

section MainTheorem

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma measureReal_uniform_paretoCellEvent {n k : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n)
    {t : Fin k → ℕ} (ht : t ∈ chainFinset (n - 1) k k) :
    (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {v : Fin (n + 1) → ℝ | paretoCellEvent (prefixExt n v) n k t} =
      (∏ p : Fin k, (((n - 1 : ℕ) : ℝ) - t p)⁻¹) *
        ((((n - 1 : ℕ) : ℝ) - t ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + 1) *
          (((n - 1 : ℕ) : ℝ) - t ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + 2))⁻¹ := by
  let idx : Fin (k + 1) → ℕ := Fin.cases (n - 1) t
  have ht' := mem_chainFinset.mp ht
  have hanti : StrictAnti idx := Fin.strictAnti_iff_succ_lt.mpr fun p ↦ (ht' p).2
  have hlt : idx 0 < n := by change n - 1 < n; omega
  have hn1 : 1 ≤ n := by omega
  have hidx_le : ∀ q : Fin (k + 1), idx q ≤ n := fun q ↦
    ((hanti.antitone (Fin.zero_le q)).trans_lt hlt).le
  have hidx_lt_n : ∀ q : Fin (k + 1), idx q ≤ n - 1 := fun q ↦ by
    simpa [idx] using hanti.antitone (Fin.zero_le q)
  have hset :
      {v : Fin (n + 1) → ℝ | paretoCellEvent (prefixExt n v) n k t} =
        {x : Fin (n + 1) → ℝ |
          (∀ p : Fin k,
            x ⟨idx p.castSucc,
                Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le _)).trans_lt hlt)⟩ <
              x ⟨idx p.succ,
                Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le _)).trans_lt hlt)⟩) ∧
          (∀ p : Fin k, ∀ j : Fin (n + 1), idx p.succ < j.1 → j.1 < idx p.castSucc →
            x j < x ⟨idx p.castSucc,
              Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le _)).trans_lt hlt)⟩) ∧
          x ⟨idx ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt hk Nat.zero_lt_one)⟩,
              Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le _)).trans_lt hlt)⟩ <
            x (Fin.last n) ∧
          x (Fin.last n) <
            x ⟨idx (Fin.last k),
              Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le _)).trans_lt hlt)⟩} := by
    ext v
    simp only [Set.mem_ofPred_eq, paretoCellEvent_iff _ hk hn1]
    have hext : ∀ q : Fin (k + 1),
        prefixExt n v (idx q) = v ⟨idx q, Nat.lt_succ_of_le (hidx_le q)⟩ := fun q ↦ by
      simp only [prefixExt, hidx_le q, ↓reduceDIte]
    have hext_n : prefixExt n v n = v (Fin.last n) := by
      simp only [prefixExt, le_rfl, ↓reduceDIte]; rfl
    change ((∀ p : Fin k, prefixExt n v (idx p.castSucc) < prefixExt n v (idx p.succ)) ∧
        (∀ p : Fin k, ∀ j : ℕ, idx p.succ < j → j < idx p.castSucc →
          prefixExt n v j < prefixExt n v (idx p.castSucc)) ∧
        prefixExt n v (idx ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt hk Nat.zero_lt_one)⟩) <
          prefixExt n v n ∧
        prefixExt n v n < prefixExt n v (idx (Fin.last k))) ↔ _
    simp_rw [hext, hext_n]
    refine ⟨
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, fun p j hlo hhi ↦ ?_, h3, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, fun p j hlo hhi ↦ ?_, h3, h4⟩⟩
    · have hj_le : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
      have hp := h2 p j.1 hlo hhi
      simp only [prefixExt, hj_le, ↓reduceDIte] at hp
      exact hp
    · have hcast := hidx_lt_n p.castSucc
      have hj_le : j ≤ n := by omega
      have hsub := h2 p ⟨j, Nat.lt_succ_of_le hj_le⟩ hlo hhi
      simp only [prefixExt, hj_le, ↓reduceDIte]
      exact hsub
  rw [hset, measureReal_uniform_cellEvent hk hanti hlt]
  have h0 : (idx 0 : ℝ) = ((n - 1 : ℕ) : ℝ) := rfl
  have hlast : idx (Fin.last k) = t ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
    have hsucc : Fin.last k = (⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Fin k).succ := by
      ext; simp [Nat.sub_add_cancel hk]
    dsimp only [idx]
    rw [hsucc, Fin.cases_succ]
  have hprod_eq :
      (∏ p : Fin k, (((n - 1 : ℕ) : ℝ) - t p)⁻¹) =
        (∏ p : Fin (k - 1), ((idx 0 : ℝ) - idx ⟨p.1 + 1, by omega⟩)⁻¹) *
          ((idx 0 : ℝ) - idx (Fin.last k))⁻¹ := by
    have kEq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    rw [← (finCongr kEq).prod_comp (fun p : Fin k ↦ (((n - 1 : ℕ) : ℝ) - t p)⁻¹),
      Fin.prod_univ_castSucc]
    congr 1
    have hlast' : finCongr kEq (Fin.last (k - 1)) =
        ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
      ext; simp
    rw [hlast', hlast, h0]
  rw [hprod_eq, hlast, h0]
  simp only [mul_inv, mul_assoc]

/-- For `k ≥ 1` and `n ≥ k + 1`, the probability `P[B_n = k, R_{n - 1} ≥ k + 1]` equals
`nestedChainSum (n - 1) k k`. -/
theorem probReal_paretoBrokenCount_eq_and_recordCount_ge [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] {n k : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n) :
    P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = k ∧
        k + 1 ≤ paretoRecordCount (fun i ↦ X i ω) (n - 1)} =
      nestedChainSum (n - 1) k k := by
  rw [probReal_paretoBrokenCount_eq_and_recordCount_ge_eq_pi_uniform hind hid n k]
  let ρ : Measure (Fin (n + 1) → ℝ) :=
    Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1
  have hn1 : 1 ≤ n := by omega
  have hae :
      {v : Fin (n + 1) → ℝ |
          paretoBrokenCount (prefixExt n v) n = k ∧
            k + 1 ≤ paretoRecordCount (prefixExt n v) (n - 1)} =ᵐ[ρ]
        ⋃ t ∈ paretoIndexChains n k k,
          {v : Fin (n + 1) → ℝ | paretoCellEvent (prefixExt n v) n k t} := by
    refine (ae_injOn_prefixExt_uniform n).mono fun v hv ↦ ?_
    simpa only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] using
      paretoBrokenCount_eq_and_recordCount_ge_iff hk hn hv
  have hdisj : (paretoIndexChains n k k : Set (Fin k → ℕ)).PairwiseDisjoint
      fun t ↦ {v : Fin (n + 1) → ℝ | paretoCellEvent (prefixExt n v) n k t} :=
    pairwiseDisjoint_setOf_paretoCellEvent_fin n k hk hn1
  have hmeas : ∀ t ∈ paretoIndexChains n k k,
      MeasurableSet {v : Fin (n + 1) → ℝ | paretoCellEvent (prefixExt n v) n k t} :=
    fun t _ ↦ measurableSet_paretoCellEvent n k t
  change ρ.real {v : Fin (n + 1) → ℝ |
      paretoBrokenCount (prefixExt n v) n = k ∧
        k + 1 ≤ paretoRecordCount (prefixExt n v) (n - 1)} = nestedChainSum (n - 1) k k
  rw [measureReal_congr hae, measureReal_biUnion_finset hdisj hmeas]
  have hchains_eq : paretoIndexChains n k k = chainFinset (n - 1) k k := by
    ext t; rw [mem_paretoIndexChains_iff, mem_chainFinset]
  rw [hchains_eq, nestedChainSum_def]
  split_ifs
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  exact measureReal_uniform_paretoCellEvent hk hn ht

/-- Exact decomposition of `P[B_n = k]` for `k ≥ 1` and `n ≥ k + 1` into the small-`R_{n-1}` tail
and `nestedChainSum (n - 1) k k`. -/
theorem probReal_paretoBrokenCount_eq_add_nestedChainSum [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] {n k : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n) :
    P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = k} =
      P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = k ∧
          paretoRecordCount (fun i ↦ X i ω) (n - 1) ≤ k} +
        nestedChainSum (n - 1) k k := by
  rw [← probReal_paretoBrokenCount_eq_and_recordCount_ge hind hid hk hn,
    probReal_paretoBrokenCount_eq_pi_uniform hind hid n k,
    probReal_paretoBrokenCount_eq_and_recordCount_le_eq_pi_uniform hind hid n k,
    probReal_paretoBrokenCount_eq_and_recordCount_ge_eq_pi_uniform hind hid n k]
  let ρ : Measure (Fin (n + 1) → ℝ) :=
    Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1
  let A : Set (Fin (n + 1) → ℝ) := {v | paretoBrokenCount (prefixExt n v) n = k ∧
      paretoRecordCount (prefixExt n v) (n - 1) ≤ k}
  let B : Set (Fin (n + 1) → ℝ) := {v | paretoBrokenCount (prefixExt n v) n = k ∧
      k + 1 ≤ paretoRecordCount (prefixExt n v) (n - 1)}
  have hB_meas : MeasurableSet B :=
    (measurableSet_paretoBrokenCount_eq n k).inter
      ((MeasurableSet.of_discrete (s := Set.Ici (k + 1))).preimage
        (measurable_paretoRecordCount n (n - 1)))
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    exact not_lt_of_ge hv1.2 (Nat.lt_of_succ_le hv2.2)
  have hunion : A ∪ B = {v | paretoBrokenCount (prefixExt n v) n = k} := by
    ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, A, B]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hBk
      by_cases hR : paretoRecordCount (prefixExt n v) (n - 1) ≤ k
      · exact Or.inl ⟨hBk, hR⟩
      · exact Or.inr ⟨hBk, Nat.succ_le_of_lt (not_le.mp hR)⟩
  change ρ.real {v | paretoBrokenCount (prefixExt n v) n = k} = ρ.real A + ρ.real B
  rw [← hunion, measureReal_union hdisj hB_meas]

/-- **Main Theorem (Naiman–Torcaso, `arXiv:2210.08426`)**: for any i.i.d. atomless real random
sequence `X : ℕ → Ω → ℝ` on a probability space `(Ω, P)`, the limiting distribution of the broken
record count `B_n` is `Geometric(1/2)`, i.e., `P[B_n = k] → 1 / 2 ^ (k + 1)` as `n → ∞` for every
`k : ℕ`. -/
theorem tendsto_probReal_paretoBrokenCount_eq [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (k : ℕ) :
    Tendsto (fun n ↦ P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = k})
      atTop (𝓝 (1 / 2 ^ (k + 1))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact tendsto_probReal_paretoBrokenCount_eq_zero hind hid
  · have hadd :
        Tendsto (fun n ↦
            P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = k ∧
              paretoRecordCount (fun i ↦ X i ω) (n - 1) ≤ k} +
            nestedChainSum (n - 1) k k)
          atTop (𝓝 (0 + 1 / 2 ^ (k + 1))) :=
      (tendsto_probReal_paretoBrokenCount_and_recordCount_le hind hid k).add
        (tendsto_nestedChainSum hk)
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    exact (probReal_paretoBrokenCount_eq_add_nestedChainSum hind hid hk hn).symm

/-- Continuous-CDF formulation of the main theorem: assuming `Continuous (cdf (P.map (X 0)))`
explicitly in place of `[NullSingletonClass (P.map (X 0))]`. -/
theorem tendsto_probReal_paretoBrokenCount_eq_of_continuous_cdf [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hcont : Continuous (cdf (P.map (X 0)))) (k : ℕ) :
    Tendsto (fun n ↦ P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = k})
      atTop (𝓝 (1 / 2 ^ (k + 1))) := by
  have hprob : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hid 0).aemeasurable_fst).mpr inferInstance
  have _ : NullSingletonClass (P.map (X 0)) :=
    (continuous_cdf_iff_nullSingletonClass (P.map (X 0))).mp hcont
  exact tendsto_probReal_paretoBrokenCount_eq hind hid k

/-- Pointwise convergence of `P[B_n = k]` to Mathlib's `geometricMeasure ⟨1 / 2, _⟩` at `{k}`. -/
theorem tendsto_probReal_paretoBrokenCount_eq_geometricMeasure [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (k : ℕ) :
    Tendsto (fun n ↦ P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = k})
      atTop (𝓝 ((geometricMeasure (⟨1 / 2, by norm_num⟩ : unitInterval)).real {k})) := by
  have hgeom :
      (geometricMeasure (⟨1 / 2, by norm_num⟩ : unitInterval)).real {k} = 1 / 2 ^ (k + 1) := by
    have hp : (⟨1 / 2, by norm_num⟩ : unitInterval) ≠ 0 := by
      intro h; have := congrArg Subtype.val h; norm_num at this
    rw [geometricMeasure_real_singleton hp k]
    norm_num
    rw [pow_succ, ← one_div, one_div_pow]
    ring
  rw [hgeom]
  exact tendsto_probReal_paretoBrokenCount_eq hind hid k

private lemma probReal_paretoBrokenCount_mem_eq_pi_uniform [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (n : ℕ) (S : Set ℕ) :
    P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n ∈ S} =
      (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {v : Fin (n + 1) → ℝ | paretoBrokenCount (prefixExt n v) n ∈ S} :=
  probReal_paretoBrokenCount_recordCount_mem_eq_pi_uniform hind hid n {p : ℕ × ℕ | p.1 ∈ S}

private lemma probReal_paretoBrokenCount_mem_finset [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (n : ℕ) (F : Finset ℕ) :
    P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n ∈ (F : Set ℕ)} =
      ∑ k ∈ F, P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = k} := by
  let ρ : Measure (Fin (n + 1) → ℝ) :=
    Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1
  have hRHS : ∀ k : ℕ, P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = k} =
      ρ.real {v | paretoBrokenCount (prefixExt n v) n = k} :=
    fun k ↦ probReal_paretoBrokenCount_eq_pi_uniform hind hid n k
  simp_rw [hRHS]
  rw [probReal_paretoBrokenCount_mem_eq_pi_uniform hind hid n (F : Set ℕ)]
  have hunion : {v : Fin (n + 1) → ℝ | paretoBrokenCount (prefixExt n v) n ∈ (F : Set ℕ)} =
      ⋃ k ∈ F, {v : Fin (n + 1) → ℝ | paretoBrokenCount (prefixExt n v) n = k} := by
    ext v; simp
  have hdisj : (F : Set ℕ).PairwiseDisjoint
      fun k ↦ {v : Fin (n + 1) → ℝ | paretoBrokenCount (prefixExt n v) n = k} := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro v hv1 hv2
    exact hne (hv1.symm.trans hv2)
  change ρ.real {v | paretoBrokenCount (prefixExt n v) n ∈ (F : Set ℕ)} =
    ∑ k ∈ F, ρ.real {v | paretoBrokenCount (prefixExt n v) n = k}
  rw [hunion, measureReal_biUnion_finset hdisj fun k _ ↦ measurableSet_paretoBrokenCount_eq n k]

private lemma probReal_paretoBrokenCount_ge_eq_one_sub_sum [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (n K : ℕ) :
    P.real {ω | K + 1 ≤ paretoBrokenCount (fun i ↦ X i ω) n} +
        ∑ k ∈ Finset.range (K + 1),
          P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = k} = 1 := by
  rw [← probReal_paretoBrokenCount_mem_finset hind hid n (Finset.range (K + 1))]
  let ρ : Measure (Fin (n + 1) → ℝ) :=
    Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1
  have hge_rw :
      P.real {ω | K + 1 ≤ paretoBrokenCount (fun i ↦ X i ω) n} =
        ρ.real {v | K + 1 ≤ paretoBrokenCount (prefixExt n v) n} :=
    probReal_paretoBrokenCount_mem_eq_pi_uniform hind hid n {k | K + 1 ≤ k}
  rw [hge_rw,
    probReal_paretoBrokenCount_mem_eq_pi_uniform hind hid n (Finset.range (K + 1) : Set ℕ)]
  let A : Set (Fin (n + 1) → ℝ) := {v | K + 1 ≤ paretoBrokenCount (prefixExt n v) n}
  let B : Set (Fin (n + 1) → ℝ) :=
    {v | paretoBrokenCount (prefixExt n v) n ∈ (Finset.range (K + 1) : Set ℕ)}
  have hB_meas : MeasurableSet B :=
    (MeasurableSet.of_discrete (s := (Finset.range (K + 1) : Set ℕ))).preimage
      (measurable_paretoBrokenCount n n)
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro v hvA hvB
    simp only [A, B, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hvA hvB
    exact not_lt_of_ge hvA hvB
  have hunion : A ∪ B = Set.univ := by
    ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, A, B, Finset.mem_coe,
      Finset.mem_range]
    exact le_or_gt (K + 1) (paretoBrokenCount (prefixExt n v) n)
  change ρ.real A + ρ.real B = 1
  rw [← measureReal_union hdisj hB_meas, hunion, probReal_univ]

private lemma probReal_paretoBrokenCount_mem_split [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (n K : ℕ) (S : Set ℕ) (F : Finset ℕ)
    (hF : ∀ k, k ∈ F ↔ k < K + 1 ∧ k ∈ S) :
    P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n ∈ S} =
      (∑ k ∈ F, P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = k}) +
        P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n ∈ {k | k ∈ S ∧ K + 1 ≤ k}} := by
  let S_tail : Set ℕ := {k | k ∈ S ∧ K + 1 ≤ k}
  rw [← probReal_paretoBrokenCount_mem_finset hind hid n F,
    probReal_paretoBrokenCount_mem_eq_pi_uniform hind hid n S,
    probReal_paretoBrokenCount_mem_eq_pi_uniform hind hid n (F : Set ℕ),
    probReal_paretoBrokenCount_mem_eq_pi_uniform hind hid n S_tail]
  let ρ : Measure (Fin (n + 1) → ℝ) :=
    Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1
  let E1 : Set (Fin (n + 1) → ℝ) := {v | paretoBrokenCount (prefixExt n v) n ∈ (F : Set ℕ)}
  let E2 : Set (Fin (n + 1) → ℝ) := {v | paretoBrokenCount (prefixExt n v) n ∈ S_tail}
  have hE2_meas : MeasurableSet E2 :=
    (MeasurableSet.of_discrete (s := S_tail)).preimage (measurable_paretoBrokenCount n n)
  have hdisj : Disjoint E1 E2 := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    simp only [E1, E2, Set.mem_ofPred_eq, Finset.mem_coe, hF, S_tail] at hv1 hv2
    exact not_lt_of_ge hv2.2 hv1.1
  have hunion : E1 ∪ E2 = {v | paretoBrokenCount (prefixExt n v) n ∈ S} := by
    ext v
    simp only [Set.mem_union, E1, E2, Set.mem_ofPred_eq, Finset.mem_coe, hF, S_tail]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ h2.1),
      fun hvS ↦ (lt_or_ge _ (K + 1)).elim (fun h ↦ Or.inl ⟨h, hvS⟩) (fun h ↦ Or.inr ⟨hvS, h⟩)⟩
  change ρ.real {v | paretoBrokenCount (prefixExt n v) n ∈ S} = ρ.real E1 + ρ.real E2
  rw [← hunion, measureReal_union hdisj hE2_meas]

/-- Setwise (total-variation) convergence: for every subset `S : Set ℕ`,
`P[B_n ∈ S] → geometricMeasure (1/2) S` as `n → ∞`. -/
theorem tendsto_probReal_paretoBrokenCount_mem_geometricMeasure [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (S : Set ℕ) :
    Tendsto (fun n ↦ P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n ∈ S})
      atTop (𝓝 ((geometricMeasure (⟨1 / 2, by norm_num⟩ : unitInterval)).real S)) := by
  classical
  let μg : Measure ℕ := geometricMeasure (⟨1 / 2, by norm_num⟩ : unitInterval)
  have hp : (⟨1 / 2, by norm_num⟩ : unitInterval) ≠ 0 := by
    intro h; have := congrArg Subtype.val h; norm_num at this
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ :=
    exists_pow_lt_of_lt_one (by positivity : 0 < ε / 4) (by norm_num : (1 / 2 : ℝ) < 1)
  have hfin_all :
      ∀ᶠ n in atTop,
        ∀ k : Fin (K + 1),
          |P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = k.1} - μg.real {k.1}| <
            ε / (4 * ((K : ℝ) + 1)) := by
    refine Filter.eventually_all.mpr fun k ↦ ?_
    obtain ⟨Nₖ, hNₖ⟩ := (Metric.tendsto_atTop.mp
      (tendsto_probReal_paretoBrokenCount_eq_geometricMeasure hind hid k.1))
      (ε / (4 * ((K : ℝ) + 1))) (by positivity)
    exact eventually_atTop.mpr ⟨Nₖ, fun n hn ↦ by
      have h' := hNₖ n hn
      rw [Real.dist_eq] at h'
      exact h'⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfin_all
  refine ⟨N, fun n hn ↦ ?_⟩
  let p : ℕ → ℝ := fun k ↦ P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = k}
  let q : ℕ → ℝ := fun k ↦ μg.real {k}
  let F : Finset ℕ := (Finset.range (K + 1)).filter (· ∈ S)
  have hsum_diff : ∑ k ∈ Finset.range (K + 1), |p k - q k| ≤ ε / 4 := by
    calc
      ∑ k ∈ Finset.range (K + 1), |p k - q k|
          = ∑ k : Fin (K + 1), |p k.1 - q k.1| := (Fin.sum_univ_eq_sum_range _ (K + 1)).symm
      _ ≤ ∑ _k : Fin (K + 1), ε / (4 * ((K : ℝ) + 1)) :=
            Finset.sum_le_sum fun k _ ↦ (hN n hn k).le
      _ = ((K + 1 : ℕ) : ℝ) * (ε / (4 * ((K : ℝ) + 1))) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = ε / 4 := by
            push_cast
            have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hK1]
  let S_tail : Set ℕ := {k | k ∈ S ∧ K + 1 ≤ k}
  have hPn_split :
      P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n ∈ S} =
        (∑ k ∈ F, p k) + P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n ∈ S_tail} :=
    probReal_paretoBrokenCount_mem_split hind hid n K S F fun k ↦ by simp [F]
  have hμg_split :
      μg.real S = (∑ k ∈ F, q k) + μg.real (S \ (Finset.range (K + 1) : Set ℕ)) := by
    have hS_split :
        (S ∩ (Finset.range (K + 1) : Set ℕ)) ∪ (S \ (Finset.range (K + 1) : Set ℕ)) = S :=
      Set.inter_union_sdiff S _
    have hS_disj :
        Disjoint (S ∩ (Finset.range (K + 1) : Set ℕ)) (S \ (Finset.range (K + 1) : Set ℕ)) :=
      disjoint_sdiff_self_right.mono_left Set.inter_subset_right
    have hF_eq : S ∩ (Finset.range (K + 1) : Set ℕ) = (F : Set ℕ) := by
      ext k; simp [F, and_comm]
    have hsum_F : μg.real (F : Set ℕ) = ∑ k ∈ F, q k :=
      (MeasureTheory.sum_measureReal_singleton (μ := μg) F).symm
    have hleft : μg.real S =
        μg.real (S ∩ (Finset.range (K + 1) : Set ℕ)) +
          μg.real (S \ (Finset.range (K + 1) : Set ℕ)) := by
      conv_lhs => rw [← hS_split]
      exact measureReal_union hS_disj MeasurableSet.of_discrete
    rw [hleft, hF_eq, hsum_F]
  have htail_q : μg.real (S \ (Finset.range (K + 1) : Set ℕ)) ≤ (1 / 2 : ℝ) ^ (K + 1) := by
    have hsub : S \ (Finset.range (K + 1) : Set ℕ) ⊆ {k : ℕ | K + 1 ≤ k} := fun k hk ↦ by
      simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_range, not_lt, Set.mem_ofPred_eq] at hk ⊢
      exact hk.2
    have hIci := TauCeti.Probability.geometricMeasure_real_Ici hp (K + 1)
    have hhalf : (1 - ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ)) = 1 / 2 := by norm_num
    rw [hhalf] at hIci
    exact (measureReal_mono hsub).trans_eq hIci
  have hsum_q : ∑ k ∈ Finset.range (K + 1), q k = 1 - (1 / 2 : ℝ) ^ (K + 1) := by
    have hF_eq : (Finset.range (K + 1) : Set ℕ) = {k : ℕ | k ≤ K} := by ext k; simp
    rw [MeasureTheory.sum_measureReal_singleton (μ := μg), hF_eq,
      TauCeti.Probability.geometricMeasure_real_Iic hp K]
    norm_num
  have htail_p :
      P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n ∈ S_tail} ≤
        1 - ∑ k ∈ Finset.range (K + 1), p k := by
    have hge_rw :
        P.real {ω | K + 1 ≤ paretoBrokenCount (fun i ↦ X i ω) n} =
          (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1).real
            {v | K + 1 ≤ paretoBrokenCount (prefixExt n v) n} :=
      probReal_paretoBrokenCount_mem_eq_pi_uniform hind hid n {k | K + 1 ≤ k}
    have hmono :
        P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n ∈ S_tail} ≤
          P.real {ω | K + 1 ≤ paretoBrokenCount (fun i ↦ X i ω) n} := by
      rw [probReal_paretoBrokenCount_mem_eq_pi_uniform hind hid n S_tail, hge_rw]
      exact measureReal_mono fun _ h ↦ h.2
    have hge := probReal_paretoBrokenCount_ge_eq_one_sub_sum hind hid n K
    linarith
  have hF_diff : |∑ k ∈ F, p k - ∑ k ∈ F, q k| ≤ ε / 4 := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        abs_nonneg _).trans hsum_diff)
  have hsum_p_diff : |∑ k ∈ Finset.range (K + 1), p k - ∑ k ∈ Finset.range (K + 1), q k| ≤
      ε / 4 := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans hsum_diff
  have htail_p_bound : 1 - ∑ k ∈ Finset.range (K + 1), p k ≤ (1 / 2 : ℝ) ^ (K + 1) + ε / 4 := by
    have h1 : (∑ k ∈ Finset.range (K + 1), q k) - (∑ k ∈ Finset.range (K + 1), p k) ≤ ε / 4 := by
      rw [abs_sub_comm] at hsum_p_diff
      exact (le_abs_self _).trans hsum_p_diff
    linarith [hsum_q]
  have hpow_le : (1 / 2 : ℝ) ^ (K + 1) ≤ (1 / 2 : ℝ) ^ K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ K)
  rw [Real.dist_eq, hPn_split, hμg_split]
  have h1 := abs_add_le (∑ k ∈ F, p k - ∑ k ∈ F, q k)
    (P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n ∈ S_tail} -
      μg.real (S \ (Finset.range (K + 1) : Set ℕ)))
  have h2 := abs_sub (P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n ∈ S_tail})
    (μg.real (S \ (Finset.range (K + 1) : Set ℕ)))
  rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg] at h2
  have hrewrite :
      (∑ k ∈ F, p k + P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n ∈ S_tail}) -
          (∑ k ∈ F, q k + μg.real (S \ (Finset.range (K + 1) : Set ℕ))) =
        (∑ k ∈ F, p k - ∑ k ∈ F, q k) +
          (P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n ∈ S_tail} -
            μg.real (S \ (Finset.range (K + 1) : Set ℕ))) := by ring
  rw [hrewrite]
  linarith

end MainTheorem

/-! ### 4. Intended-Domain Joint Witness and Source Discrepancy Disproofs -/

section WitnessesAndErrata

/-- **Intended-domain joint satisfiability witness**: the canonical infinite product of i.i.d.
`Uniform(0, 1)` random variables on `ℕ → ℝ` simultaneously satisfies every hypothesis of the main
theorem (`IsProbabilityMeasure`, `iIndepFun`, `IdentDistrib`, `NullSingletonClass`, and
`Continuous (cdf _)`), and hence exhibits `P[B_n = k] → 1 / 2 ^ (k + 1)`. -/
theorem uniformInfinitePi_satisfies_paretoHypotheses :
    let P : Measure (ℕ → ℝ) :=
      Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure P ∧ iIndepFun X P ∧ (∀ i, IdentDistrib (X i) (X 0) P P) ∧
      NullSingletonClass (P.map (X 0)) ∧ Continuous (cdf (P.map (X 0))) ∧
      (∀ k : ℕ, Tendsto (fun n ↦ P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = k})
        atTop (𝓝 (1 / 2 ^ (k + 1)))) := by
  let P : Measure (ℕ → ℝ) :=
    Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hprob : IsProbabilityMeasure P := inferInstance
  have hind : iIndepFun X P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1)
  have hid : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    Measure.identDistrib_eval_infinitePi (TauCeti.Probability.uniformMeasure 0 1) i 0
  have hmap : P.map (X 0) = TauCeti.Probability.uniformMeasure 0 1 :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) 0
  have hnull : NullSingletonClass (P.map (X 0)) := by
    rw [hmap]; exact nullSingletonClass_uniformMeasure_zero_one
  have hcont : Continuous (cdf (P.map (X 0))) :=
    (continuous_cdf_iff_nullSingletonClass (P.map (X 0))).mpr hnull
  exact ⟨hprob, hind, hid, hnull, hcont, fun k ↦ tendsto_probReal_paretoBrokenCount_eq hind hid k⟩

/-- **Erratum 1 witness** (`Manuscript.tex` line 41): excluding index `0` in the prose
restatement of `\mathcal{R}_n` leaves `(0, 0)` out of `\mathcal{R}_1` for `x i = -(i : ℝ)`,
giving `1` element rather than `paretoRecordCount x 1 = 2`. -/
theorem paretoRecordCount_neg_cast_one_eq_two :
    let x : ℕ → ℝ := fun i ↦ -(i : ℝ)
    0 ∈ paretoRecordIndices x 1 ∧ paretoRecordCount x 1 = 2 := by
  intro x
  have h0 : 0 ∈ paretoRecordIndices x 1 := by
    rw [mem_paretoRecordIndices_iff]
    refine ⟨by omega, fun j hj0 _ ↦ ?_⟩
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj0
    dsimp only [x]; simp only [CharP.cast_eq_zero, neg_zero]; linarith
  have h1 : 1 ∈ paretoRecordIndices x 1 := last_mem_paretoRecordIndices x 1
  have hidx : paretoRecordIndices x 1 = {0, 1} := by
    ext i; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hi; have hi1 := (paretoRecordIndices_subset_range x 1) hi
      rw [Finset.mem_range] at hi1; omega
    · rintro (rfl | rfl) <;> assumption
  refine ⟨h0, ?_⟩
  rw [paretoRecordCount_eq_card_indices, hidx, Finset.card_pair (by omega)]

/-- **Erratum 2 disproof** (`Manuscript.tex` line 163): for every i.i.d. atomless real sequence `X`
and every `n ≥ 1`, `P[B_n = 1]` disagrees with the printed expression `1 / 4 + 2 / (n * (n + 1))`
(and equals `1 / 4 + 1 / (2 * n * (n + 1))`). -/
theorem probReal_paretoBrokenCount_eq_one_ne_printed {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) [NullSingletonClass (P.map (X 0))]
    {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = 1} ≠
      1 / 4 + 2 / ((n : ℝ) * (n + 1)) := by
  rw [probReal_paretoBrokenCount_eq_one hind hid hn]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  intro heq; field_simp [hn0, hn1] at heq; linarith

/-- **Erratum 3a disproof** (`Manuscript.tex` line 171): `R_n / Real.log n` cannot converge to `0`
in probability (since it converges to `1` in probability). -/
theorem not_tendstoInMeasure_paretoRecordCount_div_log_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) [NullSingletonClass (P.map (X 0))] :
    ¬ TendstoInMeasure P
        (fun n ω ↦ (paretoRecordCount (fun i ↦ X i ω) n : ℝ) / Real.log n)
        atTop (fun _ ↦ (0 : ℝ)) := by
  intro h0
  have h0' := (tendstoInMeasure_iff_norm.mp h0) (1 / 2) (by norm_num)
  have h1' := (tendstoInMeasure_iff_norm.mp (tendstoInMeasure_paretoRecordCount_div_log hind hid))
    (1 / 2) (by norm_num)
  have hsum : Tendsto (fun n ↦
      P {ω | 1 / 2 ≤ ‖(paretoRecordCount (fun i ↦ X i ω) n : ℝ) / Real.log n - 0‖} +
        P {ω | 1 / 2 ≤ ‖(paretoRecordCount (fun i ↦ X i ω) n : ℝ) / Real.log n - 1‖})
      atTop (𝓝 0) := by simpa using h0'.add h1'
  have hzero : Tendsto (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop (𝓝 (0 : ℝ≥0∞)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards with n
    have huniv :
        (Set.univ : Set Ω) ⊆
          {ω | 1 / 2 ≤ ‖(paretoRecordCount (fun i ↦ X i ω) n : ℝ) / Real.log n - 0‖} ∪
            {ω | 1 / 2 ≤ ‖(paretoRecordCount (fun i ↦ X i ω) n : ℝ) / Real.log n - 1‖} := by
      intro ω _; simp only [Set.mem_union, Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs]
      by_cases hlt : |(paretoRecordCount (fun i ↦ X i ω) n : ℝ) / Real.log n| < 1 / 2
      · right
        have h1abs := abs_sub_abs_le_abs_sub (1 : ℝ)
          ((paretoRecordCount (fun i ↦ X i ω) n : ℝ) / Real.log n)
        rw [abs_one, abs_sub_comm] at h1abs; linarith
      · left; exact not_lt.mp hlt
    exact (measure_univ.symm.trans_le (measure_mono huniv)).trans (measure_union_le _ _)
  have h10 := tendsto_nhds_unique tendsto_const_nhds hzero
  norm_num at h10

/-- **Erratum 3b disproof** (`Manuscript.tex` line 171): `R_n / Real.log n` does not converge to
`0` almost surely for any i.i.d. atomless real sequence. -/
theorem not_ae_tendsto_paretoRecordCount_div_log_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) [NullSingletonClass (P.map (X 0))] :
    ¬ (∀ᵐ ω ∂P,
        Tendsto (fun n ↦ (paretoRecordCount (fun i ↦ X i ω) n : ℝ) / Real.log n)
          atTop (𝓝 0)) := by
  intro hae
  apply not_tendstoInMeasure_paretoRecordCount_div_log_zero hind hid
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_) hae
  let φ : (Fin (n + 1) → ℝ) → ℝ := fun v ↦ (paretoRecordCount (prefixExt n v) n : ℝ)
  have hφ : Measurable φ :=
    (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp (measurable_paretoRecordCount n n)
  have hfun : (fun ω ↦ (paretoRecordCount (fun i ↦ X i ω) n : ℝ)) =
      φ ∘ (fun ω (j : Fin (n + 1)) ↦ X j.1 ω) := by
    funext ω; dsimp only [φ, Function.comp_apply]; congr 1
    exact paretoRecordCount_eq_of_lt_iff fun i hi j hj ↦ by simp [prefixExt, hi, hj]
  have hpi : AEMeasurable (fun ω (j : Fin (n + 1)) ↦ X j.1 ω) P :=
    aemeasurable_pi_iff.mpr fun j ↦ (hid j.1).aemeasurable_fst
  have hae_m : AEMeasurable (fun ω ↦ (paretoRecordCount (fun i ↦ X i ω) n : ℝ)) P := by
    rw [hfun]; exact hφ.aemeasurable.comp_aemeasurable hpi
  exact (hae_m.div_const (Real.log n)).aestronglyMeasurable

private lemma uniform_pi_strictMono_five :
    (Measure.pi fun _ : Fin 5 ↦ TauCeti.Probability.uniformMeasure 0 1).real
      {v : Fin 5 → ℝ | StrictMono v} = 1 / 120 := by
  let ρ5 : Measure (Fin 5 → ℝ) :=
    Measure.pi fun _ : Fin 5 ↦ TauCeti.Probability.uniformMeasure 0 1
  have hmono_meas : MeasurableSet {v : Fin 5 → ℝ | StrictMono v} := by
    have heq : {v : Fin 5 → ℝ | StrictMono v} =
        ⋂ i : Fin 4, {v : Fin 5 → ℝ | v i.castSucc < v i.succ} := by
      ext v; simp [Fin.strictMono_iff_lt_succ]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_lt (measurable_pi_apply i.castSucc) (measurable_pi_apply i.succ)
  have hperm_eq : ∀ σ : Equiv.Perm (Fin 5),
      ρ5 {v : Fin 5 → ℝ | StrictMono v} = ρ5 {v : Fin 5 → ℝ | StrictMono (v ∘ σ)} := by
    intro σ
    have hmp : MeasurePreserving (fun v : Fin 5 → ℝ ↦ v ∘ σ) ρ5 ρ5 := by
      convert measurePreserving_piCongrLeft
        (fun _ : Fin 5 ↦ TauCeti.Probability.uniformMeasure 0 1) σ.symm using 1
      funext v i; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    have hpre : (fun v : Fin 5 → ℝ ↦ v ∘ σ) ⁻¹' {v | StrictMono v} =
        {v : Fin 5 → ℝ | StrictMono (v ∘ σ)} := rfl
    rw [← hpre, ← Measure.map_apply hmp.measurable hmono_meas, hmp.map_eq]
  have hdisj :
      ((Finset.univ : Finset (Equiv.Perm (Fin 5))) : Set (Equiv.Perm (Fin 5))).PairwiseDisjoint
        fun σ ↦ {v : Fin 5 → ℝ | StrictMono (v ∘ σ)} := by
    intro σ _ τ _ hστ
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro v hvσ hvτ
    apply hστ
    have heq := Tuple.unique_monotone hvσ.monotone hvτ.monotone
    have hinj : Function.Injective v := hvσ.injective.of_comp_right σ.surjective
    exact DFunLike.ext _ _ fun i ↦ hinj (congrFun heq i)
  have hcover : ∀ᵐ v ∂ρ5, v ∈ ⋃ σ : Equiv.Perm (Fin 5), {v : Fin 5 → ℝ | StrictMono (v ∘ σ)} := by
    have hne : ∀ᵐ v ∂ρ5, ∀ i j : Fin 5, i ≠ j → v i ≠ v j := by
      refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h ↦ (h hij).elim
      · simpa only [Measure.infinitePi_eq_pi] using
          (TauCeti.Probability.ae_eval_ne_eval_infinitePi
            (fun _ : Fin 5 ↦ TauCeti.Probability.uniformMeasure 0 1) hij).mono
            fun _ hv _ ↦ hv
    filter_upwards [hne] with v hv
    refine Set.mem_iUnion.mpr ⟨Tuple.sort v, ?_⟩
    exact (Tuple.monotone_sort v).strictMono_of_injective
      ((Function.injective_iff_pairwise_ne.mpr hv).comp (Tuple.sort v).injective)
  have hsum :
      ∑ σ : Equiv.Perm (Fin 5), ρ5.real {v : Fin 5 → ℝ | StrictMono (v ∘ σ)} = 1 := by
    rw [← measureReal_biUnion_finset hdisj fun σ _ ↦
        hmono_meas.preimage (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i))]
    have hbi : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 5))),
        {v : Fin 5 → ℝ | StrictMono (v ∘ σ)}) =ᵐ[ρ5] Set.univ := by
      filter_upwards [hcover] with v hv; simpa using hv
    rw [measureReal_congr hbi, probReal_univ]
  have hsum_const : (Fintype.card (Equiv.Perm (Fin 5)) : ℝ) *
      ρ5.real {v : Fin 5 → ℝ | StrictMono v} = 1 := by
    calc
      (Fintype.card (Equiv.Perm (Fin 5)) : ℝ) * ρ5.real {v : Fin 5 → ℝ | StrictMono v}
          = ∑ _σ : Equiv.Perm (Fin 5), ρ5.real {v : Fin 5 → ℝ | StrictMono v} := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ σ : Equiv.Perm (Fin 5), ρ5.real {v : Fin 5 → ℝ | StrictMono (v ∘ σ)} := by
              refine Finset.sum_congr rfl fun σ _ ↦ ?_
              rw [measureReal_def, hperm_eq σ, ← measureReal_def]
      _ = 1 := hsum
  rw [Fintype.card_perm, Fintype.card_fin] at hsum_const
  norm_num at hsum_const
  linarith

/-- **Erratum 4 disproof** (`Manuscript.tex` lines 195–199): for `n = 5, k = 3` (`k > 2`) with
chain `(i₀, i₁, i₂, i₃) = (4, 3, 2, 0)`, the true cell event has probability `1 / 240`, whereas
the event literally printed on lines 195–199 (outer `p = 1..k-1`, inner `j = i_{p-1}+1..i_p+1`,
threshold `X_{i_{p-1}-1}`) drops `X₁ < X₂` and has probability `1 / 120 ≠ 1 / 240`. -/
theorem probReal_printed_cellEvent_five_three_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) [NullSingletonClass (P.map (X 0))] :
    let idx : Fin 4 → ℕ := ![4, 3, 2, 0]
    let printedEvent : Ω → Prop := fun ω ↦
      (∀ p : Fin 3, X (idx p.castSucc) ω < X (idx p.succ) ω) ∧
      (∀ p : Fin 2, ∀ j ∈ Finset.Icc (idx p.castSucc.castSucc + 1) (idx p.succ.castSucc + 1),
        X j ω < X (idx p.castSucc.castSucc - 1) ω) ∧
      X (idx 2) ω < X 5 ω ∧ X 5 ω < X (idx 3) ω
    P.real {ω | paretoCellEvent (fun i ↦ X i ω) 5 3 ![3, 2, 0]} = 1 / 240 ∧
      P.real {ω | printedEvent ω} = 1 / 120 ∧
      P.real {ω | printedEvent ω} ≠
        P.real {ω | paretoCellEvent (fun i ↦ X i ω) 5 3 ![3, 2, 0]} := by
  intro idx printedEvent
  let μ : Measure ℝ := P.map (X 0)
  have hprob_μ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hid 0).aemeasurable_fst).mpr inferInstance
  let ρ : Measure (Fin 6 → ℝ) :=
    Measure.pi fun _ : Fin 6 ↦ TauCeti.Probability.uniformMeasure 0 1
  let U : Ω → Fin 6 → ℝ := fun ω j ↦ cdf μ (X j.1 ω)
  have hU_law : HasLaw U ρ P := hasLaw_prefix_cdf_comp_pi_uniformMeasure hind hid 5
  have ht_mem : (![3, 2, 0] : Fin 3 → ℕ) ∈ chainFinset 4 3 3 := by
    rw [mem_chainFinset]; intro p; fin_cases p
    · change 3 - (0 + 1) ≤ 3 ∧ 3 < 4; omega
    · change 3 - (1 + 1) ≤ 2 ∧ 2 < 3; omega
    · change 3 - (2 + 1) ≤ 0 ∧ 0 < 2; omega
  have htrue : P.real {ω | paretoCellEvent (fun i ↦ X i ω) 5 3 ![3, 2, 0]} = 1 / 240 := by
    let Strue : Set (Fin 6 → ℝ) := {v | paretoCellEvent (prefixExt 5 v) 5 3 ![3, 2, 0]}
    have hStrue_meas : MeasurableSet Strue := measurableSet_paretoCellEvent 5 3 ![3, 2, 0]
    have hae_true : {ω | paretoCellEvent (fun i ↦ X i ω) 5 3 ![3, 2, 0]} =ᵐ[P]
        {ω | U ω ∈ Strue} := by
      refine (ae_lt_iff_cdf_comp_lt hind hid).mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq, Strue, paretoCellEvent_iff _ (by decide : 1 ≤ 3)
        (by decide : 1 ≤ 5)]
      have hsub : ∀ i j : ℕ, i ≤ 5 → j ≤ 5 →
          (X i ω < X j ω ↔ prefixExt 5 (U ω) i < prefixExt 5 (U ω) j) := fun i j hi hj ↦ by
        simp only [prefixExt, hi, hj, ↓reduceDIte, U]; exact hω i j
      have hc (y : ℕ → ℝ) :
          ((∀ p : Fin 3, y (Fin.cases 4 (![3, 2, 0] : Fin 3 → ℕ) p.castSucc) <
              y (Fin.cases 4 (![3, 2, 0] : Fin 3 → ℕ) p.succ)) ∧
            (∀ p : Fin 3, ∀ j : ℕ,
              Fin.cases 4 (![3, 2, 0] : Fin 3 → ℕ) p.succ < j →
              j < Fin.cases 4 (![3, 2, 0] : Fin 3 → ℕ) p.castSucc →
              y j < y (Fin.cases 4 (![3, 2, 0] : Fin 3 → ℕ) p.castSucc)) ∧
            y (Fin.cases 4 (![3, 2, 0] : Fin 3 → ℕ) ⟨2, by decide⟩) < y 5 ∧
            y 5 < y (Fin.cases 4 (![3, 2, 0] : Fin 3 → ℕ) (Fin.last 3))) ↔
          (y 4 < y 3 ∧ y 3 < y 2 ∧ y 2 < y 0 ∧ y 1 < y 2 ∧ y 2 < y 5 ∧ y 5 < y 0) := by
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          exact ⟨h1 0, h1 1, h1 2, h2 2 1 (by decide) (by decide), h3, h4⟩
        · rintro ⟨h43, h32, h20, h12, h25, h50⟩
          refine ⟨fun p ↦ ?_, fun p j hj1 hj2 ↦ ?_, h25, h50⟩
          · fin_cases p <;> assumption
          · fin_cases p
            · change 3 < j at hj1; change j < 4 at hj2; omega
            · change 2 < j at hj1; change j < 3 at hj2; omega
            · change 0 < j at hj1; change j < 2 at hj2
              have hj : j = 1 := by omega
              subst hj; exact h12
      rw [hc (fun i ↦ X i ω), hc (prefixExt 5 (U ω))]
      exact and_congr (hsub 4 3 (by decide) (by decide)) <|
        and_congr (hsub 3 2 (by decide) (by decide)) <|
        and_congr (hsub 2 0 (by decide) (by decide)) <|
        and_congr (hsub 1 2 (by decide) (by decide)) <|
        and_congr (hsub 2 5 (by decide) (by decide)) (hsub 5 0 (by decide) (by decide))
    change P.real {ω | paretoCellEvent (fun i ↦ X i ω) 5 3 ![3, 2, 0]} = 1 / 240
    rw [measureReal_congr hae_true]
    change P.real (U ⁻¹' Strue) = 1 / 240
    rw [← map_measureReal_apply_of_aemeasurable hU_law.aemeasurable hStrue_meas, hU_law.map_eq,
      measureReal_uniform_paretoCellEvent (by decide : 1 ≤ 3) (by decide : 4 ≤ 5) ht_mem]
    norm_num [Fin.prod_univ_three]
  have hprinted : P.real {ω | printedEvent ω} = 1 / 120 := by
    have hprinted_simp : ∀ ω, printedEvent ω ↔
        X 4 ω < X 3 ω ∧ X 3 ω < X 2 ω ∧ X 2 ω < X 5 ω ∧ X 5 ω < X 0 ω := by
      intro ω; dsimp only [printedEvent]
      have hvac : ∀ p : Fin 2,
          ∀ j ∈ Finset.Icc (idx p.castSucc.castSucc + 1) (idx p.succ.castSucc + 1),
            X j ω < X (idx p.castSucc.castSucc - 1) ω := by
        intro p j hj; rw [Finset.mem_Icc] at hj; fin_cases p <;> simp [idx] at hj <;> omega
      constructor
      · rintro ⟨h1, _, h3, h4⟩
        exact ⟨h1 0, h1 1, h3, h4⟩
      · rintro ⟨h43, h32, h25, h50⟩
        refine ⟨fun p ↦ ?_, hvac, h25, h50⟩
        fin_cases p
        · exact h43
        · exact h32
        · exact h25.trans h50
    let e : Fin 5 ↪ ℕ := ⟨![4, 3, 2, 5, 0], by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢⟩
    let S5 : Set (Fin 5 → ℝ) := {v | StrictMono v}
    have hS5_meas : MeasurableSet S5 := by
      have heq : S5 = ⋂ i : Fin 4, {v : Fin 5 → ℝ | v i.castSucc < v i.succ} := by
        ext v; simp [S5, Fin.strictMono_iff_lt_succ]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_lt (measurable_pi_apply i.castSucc) (measurable_pi_apply i.succ)
    let V : Ω → Fin 5 → ℝ := fun ω a ↦ cdf μ (X (e a) ω)
    let ρ5 : Measure (Fin 5 → ℝ) :=
      Measure.pi fun _ : Fin 5 ↦ TauCeti.Probability.uniformMeasure 0 1
    have hV_law : HasLaw V ρ5 P :=
      ((iIndepFun_cdf_comp hind).precomp e.injective).hasLaw_pi fun a ↦
        hasLaw_cdf_map_uniformMeasure hid (e a)
    have hae_pr : {ω | printedEvent ω} =ᵐ[P] {ω | V ω ∈ S5} := by
      refine (ae_lt_iff_cdf_comp_lt hind hid).mono fun ω hω ↦ ?_
      change printedEvent ω ↔ (V ω ∈ S5)
      rw [hprinted_simp]
      have hV_iff :
          V ω ∈ S5 ↔ V ω 0 < V ω 1 ∧ V ω 1 < V ω 2 ∧ V ω 2 < V ω 3 ∧ V ω 3 < V ω 4 := by
        simp only [S5, Set.mem_ofPred_eq, Fin.strictMono_iff_lt_succ]
        constructor
        · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
        · rintro ⟨h0, h1, h2, h3⟩ i; fin_cases i <;> assumption
      rw [hV_iff]
      exact and_congr (hω 4 3) <|
        and_congr (hω 3 2) <| and_congr (hω 2 5) (hω 5 0)
    rw [measureReal_congr hae_pr]
    change P.real (V ⁻¹' S5) = 1 / 120
    rw [← map_measureReal_apply_of_aemeasurable hV_law.aemeasurable hS5_meas, hV_law.map_eq]
    exact uniform_pi_strictMono_five
  refine ⟨htrue, hprinted, ?_⟩
  rw [htrue, hprinted]
  norm_num

/-- **Erratum 5 witness** (`Manuscript.tex` line 304): at `i₀ = 3, k = 3, p = 2, i₁ = 2, i₂ = 1`,
the LHS sum equals `1 / 2`, whereas replacing `i₀ - i_{p-1}` by `i₀ - i_p` (`3 - 1 = 2`) makes the
subtracted difference `0 ≠ 1 / 2`. -/
theorem sum_Icc_inv_sub_printed_ne :
    (∑ i2 ∈ Finset.Ico 1 2, ((3 - i2 : ℕ) : ℝ)⁻¹) = 1 / 2 ∧
      (∑ j ∈ Finset.Icc (1 : ℕ) (3 - 3 + 2), (j : ℝ)⁻¹) -
        (∑ j ∈ Finset.Icc (1 : ℕ) (3 - 1), (j : ℝ)⁻¹) = 0 ∧
      (∑ i2 ∈ Finset.Ico 1 2, ((3 - i2 : ℕ) : ℝ)⁻¹) ≠
        (∑ j ∈ Finset.Icc (1 : ℕ) (3 - 3 + 2), (j : ℝ)⁻¹) -
          (∑ j ∈ Finset.Icc (1 : ℕ) (3 - 1), (j : ℝ)⁻¹) := by
  norm_num [Finset.sum_Ico_succ_top, Finset.sum_Icc_succ_top]

/-- **Erratum 6 witness** (`Manuscript.tex` line 326 vs. lines 260 and 291): for `k = 3, i₀ = 3,
j = 1`, the exact intermediate reduction gives `nestedChainSum 3 3 2 = 1 / 24`, whereas using the
`j + 1 = k` boundary denominator `2 * (i₀ + 1) * (i₀ + 2)` yields `7 / 120 ≠ 1 / 24`. -/
theorem nestedChainSum_three_two_printed_bdry_ne :
    nestedChainSum 3 3 2 = 1 / 24 ∧
      (1 / 2 : ℝ) * nestedChainSum 3 3 1 -
          (2 * ((3 + 1 : ℕ) : ℝ) * (3 + 2))⁻¹ *
            (∑ t ∈ chainFinset 3 3 1, ∏ p : Fin 1, ((3 : ℝ) - t p)⁻¹) = 7 / 120 ∧
      nestedChainSum 3 3 2 ≠
        (1 / 2 : ℝ) * nestedChainSum 3 3 1 -
          (2 * ((3 + 1 : ℕ) : ℝ) * (3 + 2))⁻¹ *
            (∑ t ∈ chainFinset 3 3 1, ∏ p : Fin 1, ((3 : ℝ) - t p)⁻¹) := by
  have hc1 : chainFinset 3 3 1 = {![2]} := by
    ext t
    simp only [mem_chainFinset, Fin.forall_fin_one, Fin.val_zero, zero_add, Fin.castSucc_zero,
      Fin.cases_zero, Finset.mem_singleton]
    constructor
    · intro ⟨h1, h2⟩; funext p; rw [Fin.eq_zero p]; change t 0 = 2; omega
    · rintro rfl; simp
  have hc2 : chainFinset 3 3 2 = {![2, 1]} := by
    ext t
    simp only [mem_chainFinset, Fin.forall_fin_two, Fin.val_zero, zero_add, Fin.castSucc_zero,
      Fin.cases_zero, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩
      have hlt : t 1 < t 0 := h1b
      have hge : 1 ≤ t 1 := h1a
      have ht0 : t 0 = 2 := by omega
      have ht1 : t 1 = 1 := by omega
      funext p; fin_cases p <;> simp [ht0, ht1]
    · rintro rfl
      refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  have hsum1 : nestedChainSum 3 3 1 = 1 / 6 := by
    rw [nestedChainSum_succ, hc1, Finset.sum_singleton]; norm_num
  have hprod1 : (∑ t ∈ chainFinset 3 3 1, ∏ p : Fin 1, ((3 : ℝ) - t p)⁻¹) = 1 := by
    rw [hc1, Finset.sum_singleton]; norm_num
  have hsum2 : nestedChainSum 3 3 2 = 1 / 24 := by
    rw [nestedChainSum_succ, hc2, Finset.sum_singleton, Fin.prod_univ_two]; norm_num
  have hbad :
      (1 / 2 : ℝ) * nestedChainSum 3 3 1 -
          (2 * ((3 + 1 : ℕ) : ℝ) * (3 + 2))⁻¹ *
            (∑ t ∈ chainFinset 3 3 1, ∏ p : Fin 1, ((3 : ℝ) - t p)⁻¹) = 7 / 120 := by
    rw [hsum1, hprod1]; norm_num
  refine ⟨hsum2, hbad, ?_⟩
  rw [hsum2, hbad]; norm_num

/-- **Erratum 7 witness** (`Manuscript.tex` line 336): at `k = 3, i₀ = 3`, the exact telescoping
sum `(1 / 2^(3 - 1)) * ∑_{j=1}^1 1 / (j*(j+1)*(j+2))` equals `1 / 24`, whereas the printed `+`
expression evaluates to `1 / 12 ≠ 1 / 24`. -/
theorem nestedChainSum_three_printed_sign_ne :
    (1 / 2 ^ (3 - 1 : ℕ) : ℝ) *
        (∑ j ∈ Finset.Icc (1 : ℕ) (3 - 3 + 1), ((j : ℝ) * (j + 1) * (j + 2))⁻¹) = 1 / 24 ∧
      (1 / 2 ^ (3 - 1 : ℕ) : ℝ) * (1 / 4) +
        (1 / 2 ^ (3 - 1 : ℕ) : ℝ) *
          (2 * ((3 : ℝ) - 3 + 2) * ((3 : ℝ) - 3 + 3))⁻¹ = 1 / 12 ∧
      (1 / 2 ^ (3 - 1 : ℕ) : ℝ) *
          (∑ j ∈ Finset.Icc (1 : ℕ) (3 - 3 + 1), ((j : ℝ) * (j + 1) * (j + 2))⁻¹) ≠
        (1 / 2 ^ (3 - 1 : ℕ) : ℝ) * (1 / 4) +
          (1 / 2 ^ (3 - 1 : ℕ) : ℝ) *
            (2 * ((3 : ℝ) - 3 + 2) * ((3 : ℝ) - 3 + 3))⁻¹ := by
  have hsum :
      ∑ j ∈ Finset.Icc (1 : ℕ) (3 - 3 + 1), ((j : ℝ) * (j + 1) * (j + 2))⁻¹ =
        1 / 4 - (2 * ((1 : ℝ) + 1) * (1 + 2))⁻¹ := by
    simpa using sum_Icc_one_cubicRecip 1
  rw [hsum]
  norm_num

end WitnessesAndErrata

end Papers.arxiv_2210_08426
