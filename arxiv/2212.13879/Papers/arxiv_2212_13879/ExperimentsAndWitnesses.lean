module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Liang, Teng Huang, Yi He, Song Deng,
   Di Wu, and Xin Luo, "Multi-Metric AutoRec for High Dimensional and Sparse User Behavior Data
   Prediction", arXiv:2212.13879 (v1), https://arxiv.org/abs/2212.13879.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2212_13879.AggregationTheorems

import Mathlib.Tactic.FinCases

/-!
# Experimental Benchmarks and End-to-End Multi-Metric AutoRec Witnesses

This module formalizes the benchmark dataset specifications (Table II), train-validate-test split,
comparative benchmark results (Table IV), and an end-to-end non-degenerate four-network AutoRec
ensemble witness for Section 4 of Cheng Liang, Teng Huang, Yi He, Song Deng, Di Wu, and Xin Luo,
*Multi-Metric AutoRec for High Dimensional and Sparse User Behavior Data Prediction*
(`arXiv:2212.13879v1`).

## Main declarations

- **Benchmark dataset properties (`tab:dataset`, Section 4.1)**:
  - `Papers.arxiv_2212_13879.BenchmarkDataset`, `Papers.arxiv_2212_13879.exactDensityPct`,
    `Papers.arxiv_2212_13879.datasetD1`, `Papers.arxiv_2212_13879.datasetD2`,
    `Papers.arxiv_2212_13879.datasetD3`, `Papers.arxiv_2212_13879.datasetD4`,
    `Papers.arxiv_2212_13879.datasetD5`, `Papers.arxiv_2212_13879.benchmarkDataset`
  - `Papers.arxiv_2212_13879.benchmarkDatasets_density_rounding`
  - `Papers.arxiv_2212_13879.trainValTest_partition`
- **Comparative benchmark accuracy (`tab:comparison`, Section 4.2)**:
  - `Papers.arxiv_2212_13879.RecMethod`, `Papers.arxiv_2212_13879.tableRMSE`,
    `Papers.arxiv_2212_13879.tableMAE`
  - `Papers.arxiv_2212_13879.tableMAE_le_tableRMSE`
  - `Papers.arxiv_2212_13879.mma_strictly_beats_autoRec_all_datasets`
  - `Papers.arxiv_2212_13879.mma_strictly_best_on_D2_and_D3`
  - `Papers.arxiv_2212_13879.mma_mean_RMSE_and_MAE_beats_all_competitors`
  - `Papers.arxiv_2212_13879.not_mma_strictly_best_on_D1_D4_D5`
- **End-to-end 4-AutoRec ensemble witness**:
  - `Papers.arxiv_2212_13879.exists_mmaEnsemble_strictly_beats_all_base_models`

## Source correspondence

- `Experiment.tex`:
  - Table II (`\label{tab:dataset}`, lines 4–30): `BenchmarkDataset`, `datasetD1`–`datasetD5`,
    `exactDensityPct`, `benchmarkDatasets_density_rounding`.
  - Section 4.1 (70%-10%-20% division ratio, line 70): `trainValTest_partition`.
  - Table IV (`\label{tab:comparison}`, lines 94–111): `RecMethod`, `tableRMSE`, `tableMAE`,
    `mma_strictly_beats_autoRec_all_datasets`, `mma_strictly_best_on_D2_and_D3`,
    `mma_mean_RMSE_and_MAE_beats_all_competitors`, `not_mma_strictly_best_on_D1_D4_D5`
    (see `README.md#formalization-notes`).
  - Full MMA pipeline witness: `exists_mmaEnsemble_strictly_beats_all_base_models`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13879

/-! ### Benchmark Datasets and Data Split (Table II & Section 4.1) -/

section BenchmarkDatasets

/-- Summary statistics of a user-item rating benchmark dataset: number of users `|M|`, number of
items `|N|`, observed ratings count `H_o`, and reported density percentage. -/
@[ext]
structure BenchmarkDataset where
  /-- Number of users `|M|`. -/
  numUsers : ℕ
  /-- Number of items `|N|`. -/
  numItems : ℕ
  /-- Number of observed entries `H_o`. -/
  numObserved : ℕ
  /-- Reported density percentage `100 * H_o / (|M| * |N|)` rounded to two decimal places. -/
  reportedDensityPct : ℚ

/-- Exact percentage `100 * H_o / (|M| * |N|)` of observed entries in a `BenchmarkDataset`. -/
def exactDensityPct (d : BenchmarkDataset) : ℚ :=
  100 * (d.numObserved : ℚ) / ((d.numUsers * d.numItems : ℕ) : ℚ)

/-- Definitional expansion of `MultiMetricAutoRec.exactDensityPct`. -/
theorem exactDensityPct_def (d : BenchmarkDataset) :
    exactDensityPct d = 100 * (d.numObserved : ℚ) / ((d.numUsers * d.numItems : ℕ) : ℚ) := rfl

/-- Benchmark dataset `D1` (`MovieLens_1M`): `6,040` users, `3,952` items, `1,000,209` observed
entries, and `4.19%` reported density. -/
def datasetD1 : BenchmarkDataset where
  numUsers := 6040
  numItems := 3952
  numObserved := 1000209
  reportedDensityPct := 419 / 100

/-- Benchmark dataset `D2` (`MovieLens_100k`): `943` users, `1,682` items, `100,000` observed
entries, and `6.30%` reported density. -/
def datasetD2 : BenchmarkDataset where
  numUsers := 943
  numItems := 1682
  numObserved := 100000
  reportedDensityPct := 630 / 100

/-- Benchmark dataset `D3` (`MovieLens_HetRec`): `2,113` users, `10,109` items, `855,598` observed
entries, and `4.01%` reported density. -/
def datasetD3 : BenchmarkDataset where
  numUsers := 2113
  numItems := 10109
  numObserved := 855598
  reportedDensityPct := 401 / 100

/-- Benchmark dataset `D4` (`Yahoo`): `15,400` users, `1,000` items, `365,704` observed entries,
and `2.37%` reported density. -/
def datasetD4 : BenchmarkDataset where
  numUsers := 15400
  numItems := 1000
  numObserved := 365704
  reportedDensityPct := 237 / 100

/-- Benchmark dataset `D5` (`Douban`): `3,000` users, `3,000` items, `136,891` observed entries,
and `1.52%` reported density. -/
def datasetD5 : BenchmarkDataset where
  numUsers := 3000
  numItems := 3000
  numObserved := 136891
  reportedDensityPct := 152 / 100

/-- Indexed family of the five benchmark datasets `D1` through `D5`. -/
def benchmarkDataset : Fin 5 → BenchmarkDataset
  | ⟨0, _⟩ => datasetD1
  | ⟨1, _⟩ => datasetD2
  | ⟨2, _⟩ => datasetD3
  | ⟨3, _⟩ => datasetD4
  | ⟨4, _⟩ => datasetD5

/-- Every benchmark dataset `D1` through `D5` has positive matrix size, positive density, and
exact density within `1 / 200` percentage points (`0.005%`) of its reported two-decimal
percentage. -/
theorem benchmarkDatasets_density_rounding :
    ∀ i : Fin 5,
      0 < (benchmarkDataset i).numUsers * (benchmarkDataset i).numItems ∧
      0 < exactDensityPct (benchmarkDataset i) ∧
      |exactDensityPct (benchmarkDataset i) - (benchmarkDataset i).reportedDensityPct| ≤
        1 / 200 := by
  intro i
  fin_cases i <;>
    simp only [benchmarkDataset, datasetD1, datasetD2, datasetD3, datasetD4, datasetD5,
      exactDensityPct_def] <;>
    norm_num

/-- 70%-10%-20% train-validate-test division identity for a rational sample count `H`. -/
theorem trainValTest_partition (H : ℚ) :
    (7 / 10 : ℚ) * H + (1 / 10 : ℚ) * H + (2 / 10 : ℚ) * H = H := by
  ring

end BenchmarkDatasets

/-! ### Comparative Benchmark Results (Table IV & Section 4.2) -/

section ComparativeBenchmarks

/-- The eight recommendation methods compared across the five benchmark datasets. -/
inductive RecMethod
  | mf
  | autoRec
  | nrr
  | sparseFC
  | igmc
  | fml
  | glocalK
  | mma
  deriving DecidableEq

/-- Reported test `RMSE` values across the five benchmark datasets and all eight methods. -/
def tableRMSE : Fin 5 → RecMethod → ℚ
  | ⟨0, _⟩, .mf => 857 / 1000
  | ⟨0, _⟩, .autoRec => 847 / 1000
  | ⟨0, _⟩, .nrr => 881 / 1000
  | ⟨0, _⟩, .sparseFC => 839 / 1000
  | ⟨0, _⟩, .igmc => 867 / 1000
  | ⟨0, _⟩, .fml => 849 / 1000
  | ⟨0, _⟩, .glocalK => 839 / 1000
  | ⟨0, _⟩, .mma => 840 / 1000
  | ⟨1, _⟩, .mf => 913 / 1000
  | ⟨1, _⟩, .autoRec => 897 / 1000
  | ⟨1, _⟩, .nrr => 923 / 1000
  | ⟨1, _⟩, .sparseFC => 899 / 1000
  | ⟨1, _⟩, .igmc => 915 / 1000
  | ⟨1, _⟩, .fml => 904 / 1000
  | ⟨1, _⟩, .glocalK => 892 / 1000
  | ⟨1, _⟩, .mma => 889 / 1000
  | ⟨2, _⟩, .mf => 757 / 1000
  | ⟨2, _⟩, .autoRec => 752 / 1000
  | ⟨2, _⟩, .nrr => 774 / 1000
  | ⟨2, _⟩, .sparseFC => 749 / 1000
  | ⟨2, _⟩, .igmc => 769 / 1000
  | ⟨2, _⟩, .fml => 754 / 1000
  | ⟨2, _⟩, .glocalK => 756 / 1000
  | ⟨2, _⟩, .mma => 744 / 1000
  | ⟨3, _⟩, .mf => 1206 / 1000
  | ⟨3, _⟩, .autoRec => 1172 / 1000
  | ⟨3, _⟩, .nrr => 1227 / 1000
  | ⟨3, _⟩, .sparseFC => 1203 / 1000
  | ⟨3, _⟩, .igmc => 1133 / 1000
  | ⟨3, _⟩, .fml => 1176 / 1000
  | ⟨3, _⟩, .glocalK => 1204 / 1000
  | ⟨3, _⟩, .mma => 1163 / 1000
  | ⟨4, _⟩, .mf => 738 / 1000
  | ⟨4, _⟩, .autoRec => 744 / 1000
  | ⟨4, _⟩, .nrr => 726 / 1000
  | ⟨4, _⟩, .sparseFC => 745 / 1000
  | ⟨4, _⟩, .igmc => 751 / 1000
  | ⟨4, _⟩, .fml => 762 / 1000
  | ⟨4, _⟩, .glocalK => 737 / 1000
  | ⟨4, _⟩, .mma => 740 / 1000

/-- Reported test `MAE` values across the five benchmark datasets and all eight methods. -/
def tableMAE : Fin 5 → RecMethod → ℚ
  | ⟨0, _⟩, .mf => 673 / 1000
  | ⟨0, _⟩, .autoRec => 667 / 1000
  | ⟨0, _⟩, .nrr => 691 / 1000
  | ⟨0, _⟩, .sparseFC => 656 / 1000
  | ⟨0, _⟩, .igmc => 681 / 1000
  | ⟨0, _⟩, .fml => 667 / 1000
  | ⟨0, _⟩, .glocalK => 655 / 1000
  | ⟨0, _⟩, .mma => 656 / 1000
  | ⟨1, _⟩, .mf => 719 / 1000
  | ⟨1, _⟩, .autoRec => 706 / 1000
  | ⟨1, _⟩, .nrr => 725 / 1000
  | ⟨1, _⟩, .sparseFC => 706 / 1000
  | ⟨1, _⟩, .igmc => 722 / 1000
  | ⟨1, _⟩, .fml => 718 / 1000
  | ⟨1, _⟩, .glocalK => 697 / 1000
  | ⟨1, _⟩, .mma => 695 / 1000
  | ⟨2, _⟩, .mf => 572 / 1000
  | ⟨2, _⟩, .autoRec => 569 / 1000
  | ⟨2, _⟩, .nrr => 583 / 1000
  | ⟨2, _⟩, .sparseFC => 567 / 1000
  | ⟨2, _⟩, .igmc => 582 / 1000
  | ⟨2, _⟩, .fml => 573 / 1000
  | ⟨2, _⟩, .glocalK => 573 / 1000
  | ⟨2, _⟩, .mma => 561 / 1000
  | ⟨3, _⟩, .mf => 937 / 1000
  | ⟨3, _⟩, .autoRec => 900 / 1000
  | ⟨3, _⟩, .nrr => 949 / 1000
  | ⟨3, _⟩, .sparseFC => 915 / 1000
  | ⟨3, _⟩, .igmc => 848 / 1000
  | ⟨3, _⟩, .fml => 937 / 1000
  | ⟨3, _⟩, .glocalK => 905 / 1000
  | ⟨3, _⟩, .mma => 879 / 1000
  | ⟨4, _⟩, .mf => 588 / 1000
  | ⟨4, _⟩, .autoRec => 588 / 1000
  | ⟨4, _⟩, .nrr => 573 / 1000
  | ⟨4, _⟩, .sparseFC => 587 / 1000
  | ⟨4, _⟩, .igmc => 594 / 1000
  | ⟨4, _⟩, .fml => 598 / 1000
  | ⟨4, _⟩, .glocalK => 580 / 1000
  | ⟨4, _⟩, .mma => 581 / 1000

/-- Every reported benchmark entry satisfies `tableMAE d m ≤ tableRMSE d m`. -/
theorem tableMAE_le_tableRMSE :
    ∀ (d : Fin 5) (m : RecMethod), tableMAE d m ≤ tableRMSE d m := by
  intro d m
  fin_cases d <;> cases m <;> dsimp only [tableMAE, tableRMSE] <;> norm_num

/-- Across all five benchmark datasets, `MMA` achieves strictly lower reported `RMSE` and
strictly lower reported `MAE` than the single-metric `AutoRec` baseline. -/
theorem mma_strictly_beats_autoRec_all_datasets :
    ∀ d : Fin 5,
      tableRMSE d .mma < tableRMSE d .autoRec ∧ tableMAE d .mma < tableMAE d .autoRec := by
  intro d
  fin_cases d <;> dsimp only [tableRMSE, tableMAE] <;> norm_num

/-- On benchmark datasets `D2` (`MovieLens_100k`) and `D3` (`MovieLens_HetRec`), `MMA` achieves
strictly lower reported `RMSE` and strictly lower reported `MAE` than every one of the seven
competitors. -/
theorem mma_strictly_best_on_D2_and_D3 :
    ∀ d : Fin 5, d = 1 ∨ d = 2 →
      ∀ m : RecMethod, m ≠ .mma →
        tableRMSE d .mma < tableRMSE d m ∧ tableMAE d .mma < tableMAE d m := by
  intro d hd m hm
  rcases hd with rfl | rfl <;> cases m <;>
    first | exact absurd rfl hm | (dsimp only [tableRMSE, tableMAE]; norm_num)

/-- Across all five benchmark datasets, `MMA` achieves the strictly lowest five-dataset mean
reported `RMSE` (`0.8752`) and mean reported `MAE` (`0.6744`) among all eight compared methods. -/
theorem mma_mean_RMSE_and_MAE_beats_all_competitors :
    ∀ m : RecMethod, m ≠ .mma →
      (∑ d : Fin 5, tableRMSE d .mma) / 5 < (∑ d : Fin 5, tableRMSE d m) / 5 ∧
      (∑ d : Fin 5, tableMAE d .mma) / 5 < (∑ d : Fin 5, tableMAE d m) / 5 := by
  intro m hm
  cases m <;>
    first
    | exact absurd rfl hm
    | (simp only [Fin.sum_univ_five, tableRMSE, tableMAE]; norm_num)

/-- On benchmark datasets `D1`, `D4`, and `D5`, specific competitors achieve strictly lower
reported `RMSE` and `MAE` than `MMA` (`Glocal-K` on `D1`, `IGMC` on `D4`, and `NRR` on `D5`). -/
theorem not_mma_strictly_best_on_D1_D4_D5 :
    (tableRMSE 0 .glocalK < tableRMSE 0 .mma ∧ tableMAE 0 .glocalK < tableMAE 0 .mma) ∧
    (tableRMSE 3 .igmc < tableRMSE 3 .mma ∧ tableMAE 3 .igmc < tableMAE 3 .mma) ∧
    (tableRMSE 4 .nrr < tableRMSE 4 .mma ∧ tableMAE 4 .nrr < tableMAE 4 .mma) := by
  dsimp only [tableRMSE, tableMAE]
  norm_num

end ComparativeBenchmarks

/-! ### End-to-End 4-AutoRec Ensemble Performance Improvement Witness -/

section EndToEndWitness

private noncomputable def witnessMatrix3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j k ↦
    if j = 0 ∧ k = 0 then 2
    else if j = 1 ∧ k = 1 then 2
    else if j = 2 ∧ k = 2 then 9 / 4
    else 0

private noncomputable def witnessValMask3 : Matrix (Fin 3) (Fin 3) ℝ :=
  (binaryMaskOfIndicator fun j k ↦ (j = 0 ∧ k = 0) ∨ (j = 1 ∧ k = 1)).1

private noncomputable def witnessTestMask3 : Matrix (Fin 3) (Fin 3) ℝ :=
  (binaryMaskOfIndicator fun j k ↦ j = 2 ∧ k = 2).1

private noncomputable def diagAutoRecNet3 (target : Fin 3 → ℝ) : NeuralNetwork.ANNChain 3 3 :=
  singleHiddenAutoRec
    (Matrix.of fun r i ↦ if r = i then 0 else 1) (fun _ ↦ 0)
    (Matrix.of fun j r ↦ if j = r then 2 * target j else 0) (fun _ ↦ 0)

private noncomputable def witnessBaseTarget3 (t : Fin 4) (k : Fin 3) : ℝ :=
  if t = 0 then (if k = 0 then 3 else if k = 1 then 2 else 3)
  else if t = 1 then (if k = 0 then 1 else if k = 1 then 2 else 1)
  else if t = 2 then (if k = 0 then 2 else if k = 1 then 3 else 3)
  else (if k = 0 then 2 else if k = 1 then 1 else 1)

private noncomputable def witnessBaseNet3 (t : Fin 4) : NeuralNetwork.ANNChain 3 3 :=
  diagAutoRecNet3 (witnessBaseTarget3 t)

private lemma diagAutoRecNet3_diag (target : Fin 3 → ℝ) (k : Fin 3) :
    autoRecReconstruct Real.sigmoid (diagAutoRecNet3 target) witnessMatrix3 k k = target k := by
  simp only [autoRecReconstruct_apply, diagAutoRecNet3, realize_singleHiddenAutoRec_apply]
  fin_cases k <;>
    simp [witnessMatrix3, Real.sigmoid_zero] <;>
    ring

private lemma witnessTestMask3_double_sum (g : ℝ → ℝ) (hg : g 0 = 0)
    (F : Fin 3 → Fin 3 → ℝ) :
    (∑ j : Fin 3, ∑ k : Fin 3, g (F j k * witnessTestMask3 j k)) = g (F 2 2) := by
  have hoff : ∀ j k : Fin 3, ¬ (j = 2 ∧ k = 2) → witnessTestMask3 j k = 0 :=
    fun j k hjk ↦ binaryMaskOfIndicator_eq_zero
      (P := fun j' k' : Fin 3 ↦ j' = 2 ∧ k' = 2) hjk
  have h22 : witnessTestMask3 2 2 = 1 :=
    binaryMaskOfIndicator_eq_one (P := fun j' k' : Fin 3 ↦ j' = 2 ∧ k' = 2) ⟨rfl, rfl⟩
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, hoff 0 0 (by decide), hoff 0 1 (by decide), hoff 0 2 (by decide),
    hoff 1 0 (by decide), hoff 1 1 (by decide), hoff 1 2 (by decide),
    hoff 2 0 (by decide), hoff 2 1 (by decide), h22, mul_zero, hg, add_zero, zero_add, mul_one]

/-- End-to-end non-degenerate `MMA` witness: on a sparse `3 × 3` rating matrix `X` (`‖X‖₀ = 3`)
with disjoint binary validation and test masks `M_val`, `M_test` (`IsBinaryMask M_val`,
`IsBinaryMask M_test`) and four `Real.sigmoid`-activated single-hidden-layer AutoRec networks with
nonzero encoder and decoder weights, all four base models have strictly positive validation loss,
positive ensemble diversity, and the adaptive MMA ensemble achieves strictly lower test `MSE`,
`RMSE`, and `MAE` than every single one of the four base models simultaneously while remaining
strictly positive. -/
theorem exists_mmaEnsemble_strictly_beats_all_base_models :
    ∃ (X M_val M_test : Matrix (Fin 3) (Fin 3) ℝ)
      (nets : Fin 4 → NeuralNetwork.ANNChain 3 3),
      IsBinaryMask M_val ∧
      IsBinaryMask M_test ∧
      (∀ j k, ¬ (M_val j k = 1 ∧ M_test j k = 1)) ∧
      matrixL0Norm X = 3 ∧
      matrixL0Norm M_test = 1 ∧
      let sl : ℕ → Fin 4 → ℝ :=
        fun _ t ↦ separateLoss X (autoRecReconstruct Real.sigmoid (nets t) X) M_val
      let w : Fin 4 → ℝ := ensembleWeight 1 (accumLoss sl 1)
      let preds : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
        fun t ↦ autoRecReconstruct Real.sigmoid (nets t) X
      let ens : Matrix (Fin 3) (Fin 3) ℝ := mmaPrediction w preds
      (∀ t : Fin 4, 0 < sl 1 t) ∧
      0 < ensembleDiversity w preds M_test 1 ∧
      0 < maskedMSE X ens M_test 1 ∧
      0 < maskedRMSE X ens M_test 1 ∧
      0 < maskedMAE X ens M_test 1 ∧
      ∀ t : Fin 4,
        maskedMSE X ens M_test 1 < maskedMSE X (preds t) M_test 1 ∧
        maskedRMSE X ens M_test 1 < maskedRMSE X (preds t) M_test 1 ∧
        maskedMAE X ens M_test 1 < maskedMAE X (preds t) M_test 1 := by
  have hMval : IsBinaryMask witnessValMask3 :=
    (binaryMaskOfIndicator fun j k ↦ (j = 0 ∧ k = 0) ∨ (j = 1 ∧ k = 1)).2
  have hMtest : IsBinaryMask witnessTestMask3 :=
    (binaryMaskOfIndicator fun j k ↦ j = 2 ∧ k = 2).2
  have hdisj : ∀ j k, ¬ (witnessValMask3 j k = 1 ∧ witnessTestMask3 j k = 1) := by
    intro j k ⟨hv, ht⟩
    have hv' : (j = 0 ∧ k = 0) ∨ (j = 1 ∧ k = 1) := by
      by_contra hno
      have h0 := binaryMaskOfIndicator_eq_zero
        (P := fun j' k' : Fin 3 ↦ (j' = 0 ∧ k' = 0) ∨ (j' = 1 ∧ k' = 1)) hno
      change witnessValMask3 j k = 0 at h0
      linarith
    have ht' : j = 2 ∧ k = 2 := by
      by_contra hno
      have h0 := binaryMaskOfIndicator_eq_zero
        (P := fun j' k' : Fin 3 ↦ j' = 2 ∧ k' = 2) hno
      change witnessTestMask3 j k = 0 at h0
      linarith
    rcases hv' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact absurd ht'.1 (by decide)
  have hL0X : matrixL0Norm witnessMatrix3 = 3 := by
    rw [matrixL0Norm_def]
    have hcard :
        (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ witnessMatrix3 p.1 p.2 ≠ 0) =
          {(0, 0), (1, 1), (2, 2)} := by
      ext ⟨j, k⟩
      erw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        Prod.ext_iff, witnessMatrix3, Matrix.of_apply]
      fin_cases j <;> fin_cases k <;> simp
    rw [hcard]
    decide
  have hL0Test : matrixL0Norm witnessTestMask3 = 1 := by
    have hsum := matrixL0Norm_isBinaryMask_eq_sum hMtest
    have h1 := witnessTestMask3_double_sum id rfl (fun _ _ ↦ 1)
    simp only [id_eq, one_mul] at h1
    rw [h1] at hsum
    exact Nat.cast_eq_one.mp hsum
  have hval_off : ∀ j k : Fin 3,
      ¬ ((j = 0 ∧ k = 0) ∨ (j = 1 ∧ k = 1)) → witnessValMask3 j k = 0 :=
    fun j k hjk ↦ binaryMaskOfIndicator_eq_zero
      (P := fun j' k' : Fin 3 ↦ (j' = 0 ∧ k' = 0) ∨ (j' = 1 ∧ k' = 1)) hjk
  have hval00 : witnessValMask3 0 0 = 1 :=
    binaryMaskOfIndicator_eq_one
      (P := fun j' k' : Fin 3 ↦ (j' = 0 ∧ k' = 0) ∨ (j' = 1 ∧ k' = 1)) (Or.inl ⟨rfl, rfl⟩)
  have hval11 : witnessValMask3 1 1 = 1 :=
    binaryMaskOfIndicator_eq_one
      (P := fun j' k' : Fin 3 ↦ (j' = 0 ∧ k' = 0) ∨ (j' = 1 ∧ k' = 1)) (Or.inr ⟨rfl, rfl⟩)
  have htest22 : witnessTestMask3 2 2 = 1 :=
    binaryMaskOfIndicator_eq_one (P := fun j' k' : Fin 3 ↦ j' = 2 ∧ k' = 2) ⟨rfl, rfl⟩
  have hsl_eq : ∀ t : Fin 4,
      separateLoss witnessMatrix3
        (autoRecReconstruct Real.sigmoid (witnessBaseNet3 t) witnessMatrix3)
        witnessValMask3 = Real.sqrt (1 / 3) := by
    intro t
    rw [separateLoss_def, hL0X, maskedL2SqDataLoss_eq_double_sum]
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    rw [hval_off 0 1 (by decide), hval_off 0 2 (by decide),
      hval_off 1 0 (by decide), hval_off 1 2 (by decide),
      hval_off 2 0 (by decide), hval_off 2 1 (by decide), hval_off 2 2 (by decide),
      hval00, hval11]
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      zero_add, mul_one]
    have hx00 : witnessMatrix3 0 0 = 2 := by simp [witnessMatrix3]
    have hx11 : witnessMatrix3 1 1 = 2 := by simp [witnessMatrix3]
    have hr00 : autoRecReconstruct Real.sigmoid (witnessBaseNet3 t) witnessMatrix3 0 0 =
        witnessBaseTarget3 t 0 := diagAutoRecNet3_diag (witnessBaseTarget3 t) 0
    have hr11 : autoRecReconstruct Real.sigmoid (witnessBaseNet3 t) witnessMatrix3 1 1 =
        witnessBaseTarget3 t 1 := diagAutoRecNet3_diag (witnessBaseTarget3 t) 1
    rw [hx00, hx11, hr00, hr11]
    fin_cases t <;> dsimp only [witnessBaseTarget3] <;> norm_num
  refine ⟨witnessMatrix3, witnessValMask3, witnessTestMask3, witnessBaseNet3,
    hMval, hMtest, hdisj, hL0X, hL0Test, ?_⟩
  dsimp only
  set sl : ℕ → Fin 4 → ℝ := fun _ t ↦
    separateLoss witnessMatrix3
      (autoRecReconstruct Real.sigmoid (witnessBaseNet3 t) witnessMatrix3) witnessValMask3
  set w : Fin 4 → ℝ := ensembleWeight 1 (accumLoss sl 1)
  set preds : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun t ↦ autoRecReconstruct Real.sigmoid (witnessBaseNet3 t) witnessMatrix3
  set ens : Matrix (Fin 3) (Fin 3) ℝ := mmaPrediction w preds
  have hw_eq : ∀ t : Fin 4, w t = 1 / 4 := by
    intro t
    have hal : accumLoss sl 1 = fun _ ↦ Real.sqrt (1 / 3) := by
      ext s
      rw [accumLoss_one]
      exact hsl_eq s
    rw [show w t = ensembleWeight 1 (accumLoss sl 1) t from rfl, hal, ensembleWeight_const]
  have hens22 : ens 2 2 = 2 := by
    rw [show ens 2 2 = mmaPrediction w preds 2 2 from rfl, mmaPrediction_apply, Fin.sum_univ_four,
      hw_eq 0, hw_eq 1, hw_eq 2, hw_eq 3]
    have hp0 : preds 0 2 2 = 3 := by
      simpa [preds, witnessBaseNet3, witnessBaseTarget3] using
        diagAutoRecNet3_diag (witnessBaseTarget3 0) 2
    have hp1 : preds 1 2 2 = 1 := by
      simpa [preds, witnessBaseNet3, witnessBaseTarget3] using
        diagAutoRecNet3_diag (witnessBaseTarget3 1) 2
    have hp2 : preds 2 2 2 = 3 := by
      simpa [preds, witnessBaseNet3, witnessBaseTarget3] using
        diagAutoRecNet3_diag (witnessBaseTarget3 2) 2
    have hp3 : preds 3 2 2 = 1 := by
      simpa [preds, witnessBaseNet3, witnessBaseTarget3] using
        diagAutoRecNet3_diag (witnessBaseTarget3 3) 2
    rw [hp0, hp1, hp2, hp3]
    norm_num
  have hdiv : 0 < ensembleDiversity w preds witnessTestMask3 1 := by
    rw [ensembleDiversity_pos_iff (fun t ↦ ensembleWeight_pos 1 (accumLoss sl 1) t)
      (sum_ensembleWeight 1 (accumLoss sl 1)) preds hMtest Nat.one_pos]
    refine ⟨0, 1, 2, 2, htest22, ?_⟩
    have hp0 : preds 0 2 2 = 3 := by
      simpa [preds, witnessBaseNet3, witnessBaseTarget3] using
        diagAutoRecNet3_diag (witnessBaseTarget3 0) 2
    have hp1 : preds 1 2 2 = 1 := by
      simpa [preds, witnessBaseNet3, witnessBaseTarget3] using
        diagAutoRecNet3_diag (witnessBaseTarget3 1) 2
    rw [hp0, hp1]
    norm_num
  have hx22 : witnessMatrix3 2 2 = 9 / 4 := by simp [witnessMatrix3]
  have hens_mse : maskedMSE witnessMatrix3 ens witnessTestMask3 1 = 1 / 16 := by
    rw [maskedMSE_def, maskedL2SqDataLoss_eq_double_sum,
      witnessTestMask3_double_sum (fun x ↦ x ^ 2) (by norm_num), hx22, hens22]
    norm_num
  have hens_rmse : maskedRMSE witnessMatrix3 ens witnessTestMask3 1 = 1 / 4 := by
    rw [maskedRMSE_def, hens_mse,
      show (1 / 16 : ℝ) = (1 / 4) ^ 2 from by norm_num, Real.sqrt_sq (by norm_num)]
  have hens_mae : maskedMAE witnessMatrix3 ens witnessTestMask3 1 = 1 / 4 := by
    rw [maskedMAE_def, maskedL1DataLoss_eq_double_sum,
      witnessTestMask3_double_sum abs abs_zero, hx22, hens22]
    norm_num
  refine ⟨fun t ↦ by rw [hsl_eq t]; positivity, hdiv, by rw [hens_mse]; norm_num,
    by rw [hens_rmse]; norm_num, by rw [hens_mae]; norm_num, fun t ↦ ?_⟩
  have hr22 : preds t 2 2 = witnessBaseTarget3 t 2 :=
    diagAutoRecNet3_diag (witnessBaseTarget3 t) 2
  have hbase_mse : maskedMSE witnessMatrix3 (preds t) witnessTestMask3 1 =
      if t.val % 2 = 0 then 9 / 16 else 25 / 16 := by
    rw [maskedMSE_def, maskedL2SqDataLoss_eq_double_sum,
      witnessTestMask3_double_sum (fun x ↦ x ^ 2) (by norm_num), hx22, hr22]
    fin_cases t <;> dsimp only [witnessBaseTarget3] <;> norm_num
  have hbase_rmse : maskedRMSE witnessMatrix3 (preds t) witnessTestMask3 1 =
      if t.val % 2 = 0 then 3 / 4 else 5 / 4 := by
    rw [maskedRMSE_def, hbase_mse]
    fin_cases t <;> dsimp only <;> split_ifs <;> first
      | omega
      | rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 from by norm_num, Real.sqrt_sq (by norm_num)]
      | rw [show (25 / 16 : ℝ) = (5 / 4) ^ 2 from by norm_num, Real.sqrt_sq (by norm_num)]
  have hbase_mae : maskedMAE witnessMatrix3 (preds t) witnessTestMask3 1 =
      if t.val % 2 = 0 then 3 / 4 else 5 / 4 := by
    rw [maskedMAE_def, maskedL1DataLoss_eq_double_sum,
      witnessTestMask3_double_sum abs abs_zero, hx22, hr22]
    fin_cases t <;> dsimp only [witnessBaseTarget3] <;> norm_num
  rw [hens_mse, hens_rmse, hens_mae, hbase_mse, hbase_rmse, hbase_mae]
  fin_cases t <;> norm_num

end EndToEndWitness

end Papers.arxiv_2212_13879
