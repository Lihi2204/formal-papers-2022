# A Class of Dissimilarity Semimetrics for Preference Relations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Hiroki Nishimura and Efe A. Ok, *A Class of Dissimilarity Semimetrics for Preference Relations* (`arXiv:2203.04418`, March 8, 2022; DOI `10.1287/moor.2022.0351`, *Mathematics of Operations Research*).

## Source & Attribution

- **Title**: *A Class of Dissimilarity Semimetrics for Preference Relations*
- **Author(s)**: Hiroki Nishimura, Efe A. Ok
- **Copyright**: Copyright © 2024 Hiroki Nishimura, Efe A. Ok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.04418 (`arXiv:2203.04418v1`); DOI: https://doi.org/10.1287/moor.2022.0351; Mathematics of Operations Research (Rank #67)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

Every compiled definition, example, axiom, lemma, proposition, theorem, enumeration formula, and table value in `main.tex` is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms and no `sorry`s.

Where literal statements in the preprint omit boundary hypotheses or contain typographical reversals (in Footnote 4, Examples 3.1 and 3.2, Footnote 8, Proposition 3.5, the second Lemma 5.2, and the uniqueness clause of Theorem 5.1), we prove explicit Lean counterexamples alongside sharp repairs under the exact hypotheses required, and all downstream results are proved in full; see [Formalization Notes](#formalization-notes). (The passing remark in Section 6 mentioning Bourgain's logarithmic-distortion $\ell_2$ embedding theorem at `main.tex:2530-2533` is explicitly noted by the authors as outside the scope of the paper and is not pursued.)

All declarations reside inside `namespace Papers.arxiv_2203_04418` and are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`MeasureTheory.Measure`, `Relation.TransGen`, `Finset.symmDiff`, `Metric.diam`, `Nat.stirlingSecond`, `StrictConvexSpace`, `EuclideanSpace ℝ (Fin d)`, and `Equiv.Perm.kendallDist` from `PaperLib.InformationTheory.RankModulation.KendallMetric`).

## Module Map

| Module | Source Coverage | Main Declarations |
| :--- | :--- | :--- |
| [`Papers.arxiv_2203_04418`](Papers/arxiv_2203_04418/) | Full paper umbrella | Re-exports all seven modules |
| [`Defs`](Papers/arxiv_2203_04418/Defs.lean) | §§2.1–2.3, §§3.1–3.2 | `AcyclicOrder`, preference subclasses, `singleAdd`, `singleDel`, `OneStepPerturb`, `InBetween`, `IsSemimetric`, `topDiffSemimetric`, `topDiffDist`, `topDiffDiam`, `Axiom1`–`Axiom4` |
| [`Perturbations`](Papers/arxiv_2203_04418/Perturbations.lean) | §2.2 Lemma 2.1, §2.3 Ex 2.1, Thm 2.2, Fig 5 | `lemma_2_1`, `lemma_2_1_finset`, `ex21R`, `ex21T`, `theorem_2_2`, `fig5R`–`fig5RStar`, `fig5_inBetween`, `exists_not_isPreorder_inBetween_partialOrders` |
| [`Examples`](Papers/arxiv_2203_04418/Examples.lean) | §1 Ex 1.1–1.2 (Figs 1–2, Fns 3–4), §3.1 Ex 3.1–3.2 (Fn 8) | `ksbDist`, `ksbModifiedDist`, `ex11_*`, `ex12_*`, `ex12_footnote4_counterexample`, `ex12_footnote4_repair`, `ex31_counterexample`, `ex31_repair_partialOrders`, `indPart`, `IsRegularPreorder`, `ex32Footnote8_indPart_eq`, `ex32_counterexample`, `ex32_repair_totalPreorders` |
| [`Characterization`](Papers/arxiv_2203_04418/Characterization.lean) | §§3.2–3.3 | `axiom1_iff_axiom1'`, `lemma_3_3`, `topDiffSemimetric_axiom1`, `topDiffDist_axiom2`, `topDiffSemimetric_axiom3`, `topDiffSemimetric_axiom4`, `lemma_3_4`, `theorem_3_1`, `theorem_3_2` |
| [`FormulasAndKendall`](Papers/arxiv_2203_04418/FormulasAndKendall.lean) | §§3.4–3.6, Prop 3.5 | `topDiffSemimetric_eq_local_sum`, `topDiffDist_linearOrder_eq`, `weightedKendallDist`, `weightedKendallDist_isMetric`, `weightedKendallDist_const_two_eq_kendallDist`, `topDiffDist_eq_weightedKendallDist`, `prop_3_5_uniqueness_counterexample`, `prop_3_5_iff_uniform`, `prop_3_5_metric_iff_pos_uniform` |
| [`Diameter`](Papers/arxiv_2203_04418/Diameter.lean) | §4 (eq. `di1`, Thm 4.1, Table 1) | `topDiffDiam_linearOrdersSet`, `theorem_4_1`, `lowerBound_diam_preordersSet`, `lowerBound_diam_acyclicOrders`, `card_totalPreordersSet`, `card_linearOrdersSet`, `table_1_values` |
| [`ApproximationAndEmbedding`](Papers/arxiv_2203_04418/ApproximationAndEmbedding.lean) | §5 (Ex 5.1, Fn 13, Lemmas 5.2, Thm 5.1), §6 Prop 6.1 | `Ext`, `IsBestTransitiveExt`, `tranAcyclic`, `first_lemma_5_2`, `second_lemma_5_2_counterexample`, `second_lemma_5_2_repair`, `theorem_5_1_optimality`, `theorem_5_1_unique_asym_of_fullSupport`, `theorem_5_1_unique_partialOrder_of_fullSupport`, `proposition_6_1`, `proposition_6_1_isometry`, `proposition_6_1_of_ne_zero`, `proposition_6_1_euclidean` |

## Formalization Notes

Five literal statements in `main.tex` require side conditions or sign corrections (every discrepancy is proved via explicit counterexamples and repaired in Lean 4; see [Formalization Notes](#formalization-notes) for full details):

1. **Footnote 4 (`main.tex:447-448`)**: Example 1.2 reverses the inequality between $D^\mu(\succsim, \succsim_1)$ and $D^\mu(\succsim, \succsim_2)$ (`ex12_footnote4_counterexample`, `ex12_footnote4_repair`).
2. **Examples 3.1 & 3.2 and Footnote 8 (`main.tex:1209-1212`, `1231-1235`, `1251-1255`)**: Metricity on $\mathbb{P}^*(X)$, regular preorders, and $\mathbb{P}_{\mathrm{total}}(X)$ requires full support of $\mu$, and Footnote 8 miscomputes $\mathrm{ind}(\succsim)$ on $\{(0,5), (5,0), (6,1)\}$ (`ex31_counterexample`, `ex31_repair`, `ex32Footnote8_indPart_eq`, `ex32_counterexample`, `ex32_repair`).
3. **Proposition 3.5 (`main.tex:1827-1832`)**: Literal uniqueness of $D$ fails for any positive constant multiple $\mu = c \cdot \#$ (`prop_3_5_uniqueness_counterexample`, `prop_3_5_metric_iff_pos_uniform`).
4. **Second Lemma 5.2 (`main.tex:2403-2406`, duplicate label)**: `InBetween` fails when $\succsim$ is already a preorder (`second_lemma_5_2_counterexample`, `second_lemma_5_2_of_not_isPreorder`, `second_lemma_5_2_repair`).
5. **Theorem 5.1 (`main.tex:2309-2315`)**: Uniqueness of $\mathrm{tran}(\succsim)$ in $\mathrm{Ext}(\succsim)$ fails on $\Delta_X$ even for counting measure $D$, and among partial orders without full support (`theorem_5_1_uniqueness_counterexample_counting`, `theorem_5_1_uniqueness_counterexample_partialOrder`, `theorem_5_1_unique_asym_of_fullSupport`, `theorem_5_1_unique_partialOrder_of_fullSupport`).

This document records literal statement discrepancies found in the source preprint (`main.tex`, `arXiv:2203.04418`, March 8, 2022; DOI `10.1287/moor.2022.0351`) during formalization in Lean 4, together with the verified counterexamples and sharp repairs formalized under standard Lean axioms in `namespace Papers.arxiv_2203_04418`.

### Statement Discrepancies and Sharp Repairs

### 1. Footnote 4 inequality reversal in Example 1.2 (`main.tex:447-448`)

- **Source statement**: In Example 1.2 ($X = \{x_1, x_2, x_3, x_4\}$ with $\succsim$ given by $x_1 \succ x_2 \succ x_3 \succ x_4$, $\succsim_1$ by $x_1 \succ_1 x_4 \succ_1 x_3 \succ_1 x_2$, and $\succsim_2 = \Delta_X$), lines `main.tex:442-443` state $D(\succsim, \succsim_1) = 8 < 17 = D(\succsim, \succsim_2)$, whereas Footnote 4 (`main.tex:447-448`) writes $D^\mu(\succsim, \succsim_1) > D^\mu(\succsim, \succsim_2)$ for every measure $\mu$.
- **Counterexample (`Papers.arxiv_2203_04418.ex12_footnote4_counterexample`)**: For counting measure `Measure.count` on `Fin 4`, `topDiffSemimetric Measure.count ex12R ex12R1 = 8 < 17 = topDiffSemimetric Measure.count ex12R ex12R2`.
- **Sharp repair (`Papers.arxiv_2203_04418.ex12_topDiffSemimetric_eq`, `ex12_footnote4_repair`)**: Exact evaluations yield
  $$D^\mu(\succsim, \succsim_1) = 3\mu(\{x_2\}) + 2\mu(\{x_3\}) + 3\mu(\{x_4\}), \qquad D^\mu(\succsim, \succsim_2) = 4\mu(\{x_2\}) + 6\mu(\{x_3\}) + 7\mu(\{x_4\}),$$
  so $D^\mu(\succsim, \succsim_1) \le D^\mu(\succsim, \succsim_2)$ for every finite measure $\mu$, with strict inequality $D^\mu(\succsim, \succsim_1) < D^\mu(\succsim, \succsim_2)$ whenever $\mu(\{x_2, x_3, x_4\}) > 0$.

### 2. Full-support omission in Examples 3.1 & 3.2 and indifference computation in Footnote 8 (`main.tex:1209-1212`, `1231-1235`, `1251-1255`)

- **Source statement**: Following the mention of full-support positive measures at `main.tex:1204` (while Footnote 6 at `main.tex:1174` allows arbitrary nonnegative measures including $\mu = 0$), Example 3.1 (`main.tex:1209-1212`) and Example 3.2 (`main.tex:1251-1255`) assert that $D^\mu$ is a metric on $\mathbb{P}^*(X)$, on regular preorders, and on $\mathbb{P}_{\mathrm{total}}(X)$ without repeating the full-support condition. Additionally, Footnote 8 (`main.tex:1231-1235`) states that for $X = \{x, y, z\}$ with $x = (0,5)$, $y = (5,0)$, $z = (6,1)$ ordered coordinatewise, $\mathrm{ind}(\succsim) = (X \times X) \setminus \{(y,z), (z,y)\}$.
- **Counterexamples**:
  - `Papers.arxiv_2203_04418.ex31_counterexample`: On `Fin 2`, `μ = Measure.dirac 0` is finite and nonzero, yet `¬ IsMetricOn (partialOrdersSet (Fin 2)) (topDiffSemimetric μ)` because `diagOrder (Fin 2)` and `0 > 1` have distance `0`.
  - `Papers.arxiv_2203_04418.ex32_counterexample`: On `Fin 2`, `μ = Measure.dirac 0` fails `IsMetricOn` both on regular preorders and on `totalPreordersSet (Fin 2)` because `totalIndiffOrder (Fin 2)` and `0 > 1` have distance `0`.
  - `Papers.arxiv_2203_04418.ex32Footnote8_indPart_eq`: For the coordinatewise order `ex32Footnote8R` on `{(0,5), (5,0), (6,1)}`, `z ≻ y` while neither `z ≻ x` nor `x ≻ y` holds, so `indPart ex32Footnote8R = Eq` (`Δ_X`). (The underlying point $\sim \subsetneq \mathrm{ind}(\succsim)$ holds, e.g. on `diagOrder X` for $|X| \ge 2$, proved in `exists_preorder_sym_ne_indPart`.)
- **Sharp repairs (`ex31_repair`, `ex31_repair_partialOrders`, `ex32_repair`, `ex32_repair_totalPreorders`)**: Whenever `μ` has full support (`∀ x : X, 0 < μ.real {x}`), `D^μ` is a metric on all antisymmetric acyclic orders (and `partialOrdersSet X`), on all regular preorders, and on `totalPreordersSet X`, inducing `MetricSpace` instances `partialOrdersMetricSpace` and `totalPreordersMetricSpace`.

### 3. Literal uniqueness of `D` in Proposition 3.5 (`main.tex:1827-1832`)

- **Source statement**: Proposition 3.5 (`main.tex:1827-1832`) asserts that for $|X| \ge 3$, $D$ is the *unique* member of $\{D^\mu\}$ whose restriction to $\mathbb{L}(X)$ is a weighted Kendall metric.
- **Counterexample (`Papers.arxiv_2203_04418.prop_3_5_uniqueness_counterexample`)**: On `Fin 3`, the rescaled counting measure `μ = (2 : ENNReal) • Measure.count` is a finite measure such that `D^μ` is a metric on `linearOrdersSet (Fin 3)` and agrees with the weighted Kendall distance `weightedKendallDist (fun k => 2 * 2 ^ (3 - (k + 1)))` on `linearOrdersSet (Fin 3)`, yet `topDiffSemimetric μ ≠ topDiffDist`.
- **Sharp repairs (`prop_3_5_iff_uniform`, `prop_3_5_metric_iff_pos_uniform`)**: For $|X| \ge 3$ and any finite measure $\mu$, $D^\mu|_{\mathbb{L}(X)}$ equals a weighted Kendall distance $d_\omega$ ($\omega \ge 0$) if and only if $\mu$ is uniform ($\mu(\{x\}) = c \ge 0$ for all $x$), and is a weighted Kendall metric ($\omega > 0$) if and only if $c > 0$.

### 4. Second Lemma 5.2 at already-transitive relations (`main.tex:2403-2406`, duplicate label)

- **Source statement**: The second lemma labeled `Lemma 5.2` (`main.tex:2403-2406`) asserts that for any antisymmetric $\succsim \in \mathbb{A}(X)$ and any $\trianglerighteq \in \mathrm{Ext}(\succsim)$, $\mathrm{tran}(\succsim)$ is in-between $\succsim$ and $\trianglerighteq$.
- **Counterexample (`Papers.arxiv_2203_04418.second_lemma_5_2_counterexample`)**: Because `InBetween` requires $n \ge 1$ one-step perturbations and every one-step perturbation strictly changes the asymmetric part (`OneStepPerturb.asym_ne`), no acyclic order lies strictly in-between itself and another order (`not_inBetween_self`). Taking `R = T = diagOrder X` (which is already transitive, so `tranAcyclic R _ = R`) yields `¬ InBetween (diagOrder X) (tranAcyclic (diagOrder X) _) (diagOrder X)`.
- **Sharp repairs (`second_lemma_5_2_of_not_isPreorder`, `second_lemma_5_2_repair`, `second_lemma_5_2_repair_eq`)**: On any finite type `X`, when `¬ R.IsPreorder`, `InBetween R (tranAcyclic R hanti) T` holds for every `T ∈ Ext R`; unconditionally, `R.IsPreorder ∨ InBetween R (tranAcyclic R hanti) T` (equivalently `tranAcyclic R hanti = R ∨ InBetween R (tranAcyclic R hanti) T`).

### 5. Uniqueness of best transitive extensions in Theorem 5.1 (`main.tex:2309-2315`)

- **Source statement**: Theorem 5.1 (`main.tex:2309-2315`) states that for any positive measure $\mu$ on $X$ and any antisymmetric $\succsim \in \mathbb{A}(X)$, $\mathrm{tran}(\succsim)$ is the *unique* best transitive extension of $\succsim$ in $\mathrm{Ext}(\succsim)$ with respect to $D^\mu$.
- **Counterexamples**:
  - `Papers.arxiv_2203_04418.theorem_5_1_uniqueness_counterexample_counting`: Even under counting measure `D` when `2 ≤ Fintype.card X`, `totalIndiffOrder X` belongs to `Ext (diagOrder X)`, achieves `D(Δ_X, X × X) = 0`, and hence is a best transitive extension of `diagOrder X`, yet `totalIndiffOrder X ≠ tranAcyclic (diagOrder X) _`.
  - `Papers.arxiv_2203_04418.theorem_5_1_uniqueness_counterexample_partialOrder`: Even restricting to partial orders `Ext (diagOrder (Fin 2)) ∩ partialOrdersSet (Fin 2)`, for `μ = Measure.dirac 0` the linear order `0 ≻ 1` differs from `diagOrder (Fin 2)` yet achieves `0` distance and is a best transitive extension.
- **Sharp repairs (`theorem_5_1_optimality`, `theorem_5_1_unique_asym_of_fullSupport`, `theorem_5_1_unique_partialOrder_of_fullSupport`)**: Optimality `IsBestTransitiveExt μ R (tranAcyclic R hanti)` holds for every finite measure $\mu$. When `μ` has full support (`∀ x : X, 0 < μ.real {x}`), every best transitive extension `T ∈ Ext R` shares the same asymmetric part `T.asym = (tranAcyclic R hanti).asym`, and `tranAcyclic R hanti` is the strictly unique best transitive extension within `Ext R ∩ partialOrdersSet X`.

### Minor Proof-Internal Notes

The following localized typographical slips appear inside proofs or notation definitions in `main.tex` without affecting the corresponding theorem statements:

- **Proof of Theorem 2.2 (`main.tex:1045`)**: In the cycle case where $z_k \trianglerighteq z_{k+1(\bmod n)}$ fails, the element belonging to $B$ is $z_{k+1(\bmod n)}$ rather than $z_k$ (`Perturbations.lean` proves Theorem 2.2 cleanly via minimal counterexamples).
- **Proof of Theorem 3.1 (`main.tex:1619-1622`)**: In the verification of Axiom 3 for $\succsim_0 = \succsim \oplus (a, b)$, the pivotal family uses $b \in M(S, \succsim_0)$ instead of $b \in M(S, \succsim)$ (written accurately at `main.tex:1457, 1572`; formalized with $b \in M(S, \succsim)$ in `Characterization.lean`).
- **Adjacent transposition definition (`main.tex:1773, 1799`)**: Prints $\sigma(k+1) = \sigma(k)$ instead of $\sigma(k+1) = k$ (`FormulasAndKendall.lean` uses `Equiv.swap` / `TauCeti.permCoxeterSystem`).
- **Proof of Proposition 6.1 (`main.tex:2515`)**: Prints $D^\mu(\Delta_X, \succsim_0) = 2^{|X|-1}\mu(\{b\})$ instead of $2^{|X|-2}\mu(\{b\})$ (`topDiffSemimetric_diag_singletonAdd` in `ApproximationAndEmbedding.lean` proves the exact exponent $|X|-2$; Proposition 6.1 itself holds unconditionally via the exact $2:1$ ratio $2^{|X|-2} = 2 \cdot 2^{|X|-3}$).
