# Multi-Metric AutoRec (`arXiv:2212.13879v1`) — Lean 4 Formalization

Formalization in Lean 4 of the mathematical definitions, base variant objectives, self-adaptive
ensemble weighting scheme, evaluation metrics, theoretical error decompositions, and benchmark table
verifications from *Multi-Metric AutoRec for High Dimensional and Sparse User Behavior Data
Prediction* (`arXiv:2212.13879v1`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing the compiled LaTeX source
of Cheng Liang, Teng Huang, Yi He, Song Deng, Di Wu, and Xin Luo,
*Multi-Metric AutoRec for High Dimensional and Sparse User Behavior Data Prediction*
(`arXiv:2212.13879v1`, the source archive).

---

### 1. Self-Adaptive Weight Update Monotonicity Across Iterations

- **Source location**: `The_proposed_MMA_Model.tex`,
  Section 3.2 (`\subsection{Self-Adaptively Ensemble}`), line 58, together with Definitions 1–3
  (Equations (5)–(7), lines 60–77) in `arXiv:2212.13879v1`.
- **Source statement**: Line 58 states:
  > *"The idea means that increase the weight of the $t_{th}$ base model if its \textit{loss}
  > decreases in the $n_{th}$ training iteration or reduce its weight otherwise."*
  Definitions 1–3 define the separate loss $Sl^t(n)$, the accumulative loss
  $Al^t(n) = \sum_{h=1}^n Sl^t(h)$, and the ensemble weight
  $$\varepsilon^t(n) = \frac{e^{-\delta Al^t(n)}}{\sum_{s=1}^4 e^{-\delta Al^s(n)}}.$$
- **Note**: Because $Al^t(n) = Al^t(n-1) + Sl^t(n)$, the softmax weights
  satisfy the exact multiplicative recurrence
  $$\varepsilon^t(n) = \frac{\varepsilon^t(n-1)\, e^{-\delta Sl^t(n)}}{\sum_{s=1}^4 \varepsilon^s(n-1)\, e^{-\delta Sl^s(n)}}.$$
  Consequently, for $\delta > 0$, the weight increases ($\varepsilon^t(n) > \varepsilon^t(n-1)$)
  if and only if $e^{-\delta Sl^t(n)} > \sum_{s=1}^4 \varepsilon^s(n-1)\, e^{-\delta Sl^s(n)}$,
  that is, when model $t$'s separate loss $Sl^t(n)$ at iteration $n$ is strictly smaller than the
  iteration-$n$ softmin-weighted ensemble loss
  $-\frac{1}{\delta} \log \sum_{s=1}^4 \varepsilon^s(n-1)\, e^{-\delta Sl^s(n)}$, rather than when
  $Sl^t(n) < Sl^t(n-1)$. In particular:
  1. A base model's separate loss can strictly decrease ($Sl^t(n) < Sl^t(n-1)$) while its ensemble
     weight strictly decreases ($\varepsilon^t(n) < \varepsilon^t(n-1)$) if the other base models
     achieve smaller losses at iteration $n$.
  2. Conversely, a base model's separate loss can strictly increase ($Sl^t(n-1) < Sl^t(n)$) while
     its ensemble weight strictly increases ($\varepsilon^t(n-1) < \varepsilon^t(n)$) if the other
     base models incur larger losses at iteration $n$.
- **Lean counterexamples**:
  - `Papers.arxiv_2212_13879.exists_loss_decrease_weight_decrease_witness`
    (`Papers/arxiv_2212_13879/AdaptiveEnsemble.lean`): constructs an explicit four-model
    `Real.sigmoid`-activated single-hidden-layer AutoRec trajectory on a sparse matrix `X`
    (`‖X‖₀ = 1`) with binary mask `M` and balance factor `delta = 1` where base model `0`'s
    separate loss strictly decreases from iteration `1` to iteration `2` (`Sl⁰(2) = 1/2 < 1 = Sl⁰(1)`),
    yet its ensemble weight strictly decreases (`ε⁰(2) < 1/4 = ε⁰(1)`).
  - `Papers.arxiv_2212_13879.exists_loss_increase_weight_increase_witness`
    (`Papers/arxiv_2212_13879/AdaptiveEnsemble.lean`): constructs a four-model `Real.sigmoid`
    AutoRec trajectory where base model `0`'s separate loss strictly increases from iteration `1`
    to iteration `2` (`Sl⁰(1) = 0 < 1/2 = Sl⁰(2)`), yet its ensemble weight strictly increases
    (`ε⁰(1) = 1/4 < ε⁰(2)`).
- **Sharp repaired characterization**:
  - `Papers.arxiv_2212_13879.ensembleWeight_succ_eq`: exact step-by-step multiplicative update formula.
  - `Papers.arxiv_2212_13879.ensembleWeight_succ_lt_iff` and
    `Papers.arxiv_2212_13879.ensembleWeight_succ_gt_iff`: necessary and sufficient conditions for strict
    weight increase and strict weight decrease between consecutive iterations.
  - `Papers.arxiv_2212_13879.ensembleWeight_lt_iff`: at any fixed iteration with `0 < delta`,
    cross-model ordering `ε^{t₁}(n) < ε^{t₂}(n) ↔ Al^{t₂}(n) < Al^{t₁}(n)` holds unconditionally.

---

### 2. Comparative Accuracy Summary in Section 4.2 vs. Table IV

- **Source location**: `Experiment.tex`, Section 4.2 (Performance Comparison), line 92, and
  Table IV (lines 94–111) in `arXiv:2212.13879v1`.
- **Source statement**: Line 92 (citing Table IV) states:
  > *"From Table IV we can find that MMA achieves the highest prediction
  > accuracy for missing user data prediction than other models."*
- **Note**: In Table IV, `MMA` achieves strictly lower `RMSE`
  and `MAE` than every one of the seven competitors on `D2` (`MovieLens_100k`: `0.889` / `0.695`)
  and `D3` (`MovieLens_HetRec`: `0.744` / `0.561`), strictly outperforms the single-metric `AutoRec`
  baseline across all five datasets `D1`–`D5`, and achieves the lowest five-dataset mean `RMSE`
  (`0.8752`) and mean `MAE` (`0.6744`). However, on individual datasets `D1`, `D4`, and `D5`,
  specific competitors attain lower reported error than `MMA` in Table IV:
  - On `D1` (`MovieLens_1M`): `Glocal-K` reports `0.839` RMSE / `0.655` MAE and `SparseFC` reports
    `0.839` RMSE / `0.656` MAE, compared to `MMA` at `0.840` RMSE / `0.656` MAE.
  - On `D4` (`Yahoo`): `IGMC` reports `1.133` RMSE / `0.848` MAE, compared to `MMA` at
    `1.163` RMSE / `0.879` MAE.
  - On `D5` (`Douban`): `NRR` reports `0.726` RMSE / `0.573` MAE, `Glocal-K` reports `0.737` RMSE /
    `0.580` MAE, and `MF` reports `0.738` RMSE, compared to `MMA` at `0.740` RMSE / `0.581` MAE.
- **Lean verification and amended statements** (`Papers/arxiv_2212_13879/ExperimentsAndWitnesses.lean`):
  - `Papers.arxiv_2212_13879.not_mma_strictly_best_on_D1_D4_D5`: formal verification of the Table IV
    competitor comparisons on `D1`, `D4`, and `D5`.
  - `Papers.arxiv_2212_13879.mma_strictly_best_on_D2_and_D3`: `MMA` strictly outperforms all seven
    competitors on `D2` and `D3` in both `RMSE` and `MAE`.
  - `Papers.arxiv_2212_13879.mma_strictly_beats_autoRec_all_datasets`: `MMA` strictly outperforms the
    single-metric `AutoRec` baseline across all five datasets `D1`–`D5` in both `RMSE` and `MAE`.
  - `Papers.arxiv_2212_13879.mma_mean_RMSE_and_MAE_beats_all_competitors`: `MMA` achieves strictly lower
    five-dataset mean `RMSE` and mean `MAE` than every competitor in Table IV.

## Source & Attribution

- **Title**: *Multi-Metric AutoRec for High Dimensional and Sparse User Behavior Data Prediction*
- **Authors**: Cheng Liang, Teng Huang, Yi He, Song Deng, Di Wu, Xin Luo
- **Copyright**: Copyright © 2022 Cheng Liang, Teng Huang, Yi He, Song Deng, Di Wu, and Xin Luo
  (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2212.13879](https://arxiv.org/abs/2212.13879)
  (`arXiv:2212.13879v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source preprint and this adapted formalization are provided
  without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 Public License
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This directory contains an AI-generated Lean 4
  formalization and mathematical documentation (`README.md`) adapted from
  `arXiv:2212.13879v1`, translating the paper's base model objective functions, self-adaptive
  ensemble weighting mechanism, evaluation metrics, ensemble error decomposition theorems, and
  benchmark tables into formal Lean 4 definitions and proofs. No endorsement by or affiliation with
  the original authors or copyright holders is implied.

---

## Scope & Verification Summary

- **Axioms**: Every theorem in `Papers/arxiv_2212_13879.lean` and its submodules is proved under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.
- **Scope boundary**: All mathematical definitions, base variant objectives (`MMA-1` through
  `MMA-4`), softmax ensemble weights, balance-factor asymptotics, Krogh–Vedelsby error decomposition,
  Minkowski/convexity bounds, dataset density rounding checks, benchmark table comparisons, and
  explicit `Real.sigmoid` AutoRec witnesses are formalized and proved in Lean. Empirical neural
  network training runs on external datasets (MovieLens, Yahoo, Douban) are outside the scope of a
  theorem prover; their reported Table II dataset specifications and Table IV comparative summary
  metrics are formally verified.

---

## Section-to-Module Correspondence

| Source Section (`arXiv:2212.13879v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3.1, Table I & Eqs. (1)–(4) (`MMA-1`–`MMA-4`) | `BaseModels.lean` | `autoRecReconstruct`, `singleHiddenAutoRec`, `mmaLoss1`–`mmaLoss4`, `mmaVariantLoss`, `mmaVariantLoss_eq_double_sum_add`, `mmaVariantLoss_eq_zero_iff`, `exists_mmaLoss_four_variants_witness` |
| Section 3.2, Definitions 1–3 & Eqs. (5)–(8) | `AdaptiveEnsemble.lean` | `separateLoss`, `accumLoss`, `ensembleWeight`, `ensembleWeight_eq_softmax`, `mmaPrediction`, `ensembleWeight_lt_iff`, `tendsto_ensembleWeight_nhds_zero`, `tendsto_ensembleWeight_atTop_of_unique_min`, `ensembleWeight_succ_eq`, `exists_loss_decrease_weight_decrease_witness` |
| Section 4.1 Eqs. (9)–(10) & Ensemble Analysis | `AggregationTheorems.lean` | `maskedMSE`, `maskedRMSE`, `maskedMAE`, `maskedMAE_le_maskedRMSE`, `ensembleDiversity`, `maskedMSE_mmaPrediction_eq`, `ensembleDiversity_pos_iff`, `maskedMAE_mmaPrediction_le_weighted_avg`, `maskedRMSE_mmaPrediction_le_weighted_avg`, `maskedRMSE_mmaPrediction_lt_of_equal_base_rmse` |
| Section 4.1–4.2, Tables II & IV & Full Pipeline Witness | `ExperimentsAndWitnesses.lean` | `BenchmarkDataset`, `benchmarkDatasets_density_rounding`, `trainValTest_partition`, `RecMethod`, `tableRMSE`, `tableMAE`, `mma_strictly_beats_autoRec_all_datasets`, `mma_strictly_best_on_D2_and_D3`, `mma_mean_RMSE_and_MAE_beats_all_competitors`, `exists_mmaEnsemble_strictly_beats_all_base_models` |
| Umbrella Re-export | `../arxiv_2212_13879.lean` | Re-exports all four modules in namespace `Papers.arxiv_2212_13879` |
| Statement Discrepancies & Witnesses | `## Formalization Notes` | Documents Section 3.2 weight-update non-monotonicity and Section 4.2 Table IV qualification |
