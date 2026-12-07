# KL Divergence Estimation with Multi-group Attribution

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source of Parikshit Gopalan, Nina Narodytska, Omer Reingold, Vatsal Sharan, and Udi Wieder, *"KL Divergence Estimation with Multi-group Attribution"*, version `arXiv:2202.13576v1` (`main.tex` active `\input` graph).

---

### 1. Binary KL Direction in the $\{0,1\}^2$ Multiaccuracy Gap Example

* **Source location**: `multiacc.tex`, lines 54 and 70 (Theorem 5.3 in `arXiv:2202.13576v1`).
* **Source statement**: For $P = \mathrm{Unif}(\{0,1\}^2)$, $R(00) = R(01) = 1/4$, $R(10) = 0$, $R(11) = 1/2$, the $0$-multiaccurate MaxEnt product distribution $Q^0$ with $Q^0(x_0 = 1) = 1/2$ and $Q^0(x_1 = 1) = 3/4$, and the subcube $C = \{x_0 = 0\}$, the paper observes $R|_C = P|_C = B(1/2)$ and $Q^0|_C = B(3/4)$, and writes
  $$\mathrm{KL}(R|_C \| P|_C) = 0, \qquad \mathrm{KL}(R|_C \| Q^0|_C) = \mathrm{KL}(Q^0|_C \| P|_C) = d(3/4, 1/2),$$
  concluding from $|\mathrm{KL}(R|_C \| P|_C) - \mathrm{KL}(R|_C \| Q^0|_C) - \mathrm{KL}(Q^0|_C \| P|_C)| = 2 \cdot d(3/4, 1/2) \le \beta / R(C)$ that $\beta \ge d(3/4, 1/2)$.
* **Note**: By the definition $d(p, q) = p \log(p/q) + (1 - p) \log((1 - p)/(1 - q))$ (`new_introduction.tex`, Section 1.1), the two conditional divergences on $C$ are not equal:
  $$\mathrm{KL}(Q^0|_C \| P|_C) = d(3/4, 1/2) = \frac{3}{4}\log 3 - \log 2, \qquad \mathrm{KL}(R|_C \| Q^0|_C) = d(1/2, 3/4) = \frac{1}{2}\log\frac{4}{3},$$
  and since $3^5 = 243 < 256 = 2^8$, we have strict inequality $d(3/4, 1/2) < d(1/2, 3/4)$.
* **Impact & Lean formalization**: The theorem's conclusion remains valid and strengthens slightly:
  $$\mathrm{KL}(R|_C \| Q^0|_C) + \mathrm{KL}(Q^0|_C \| P|_C) = d(1/2, 3/4) + d(3/4, 1/2) > 2 \, d(3/4, 1/2),$$
  so $Q^0$ fails $(\alpha, \beta)$ multi-group attribution for every $\beta < \frac{1}{2}(d(1/2, 3/4) + d(3/4, 1/2))$ and in particular for every $\beta < d(3/4, 1/2)$. In `Papers/arxiv_2202_13576/MultiaccuracyGap.lean`:
  * `Papers.arxiv_2202_13576.twoBit_cond_klDivReal_values` proves the exact conditional divergence values $\mathrm{KL}(Q^0|_C \| P|_C) = d(3/4, 1/2)$ and $\mathrm{KL}(R|_C \| Q^0|_C) = d(1/2, 3/4)$;
  * `Papers.arxiv_2202_13576.twoBit_binaryKLReal_lt` proves $d(3/4, 1/2) < d(1/2, 3/4)$;
  * `Papers.arxiv_2202_13576.twoBitMaxEnt_not_approx_attribution` proves the repaired impossibility theorem for all $\alpha \in \mathbb{R}$ and all $\beta < d(3/4, 1/2)$.

---

### 2. Parameter Range on $(t, |\mathcal{X}|)$ in the KL Testing Sample-Complexity Lower Bound

* **Source location**: `arxiv_app.tex`, lines 24–35 (Lemma A.1 in `arXiv:2202.13576v1`).
* **Source statement**: Lemma A.1 states: *"Given any $t > 0$ and a domain $\mathcal{X}$ of size $|\mathcal{X}|$, an algorithm that, given two distributions $P, R$ over $\mathcal{X}$ such that $R(x)/P(x) \le t$, can distinguish whether $\mathrm{KL}(R \| P) = 0$ or $\mathrm{KL}(R \| P) \ge \log(t)/10$ with success probability at least $2/3$ from i.i.d. samples from $P$ and $R$, requires at least $\Omega(\sqrt{|\mathcal{X}|})$ samples."* Its proof forms $P' = (2/t)U + (1 - 2/t)P$ and $R' = (2/t)U + (1 - 2/t)R$, where $U$ is uniform on $\mathcal{X}$ and $P, R$ are uniform on half of $\mathcal{X}$.
* **Note**:
  1. When $0 < t < 2$, the mixture coefficient $1 - 2/t$ in the paper's proof is negative, so $P'$ and $R'$ are signed measures rather than probability distributions; at $t = 2$, $P' = R' = U$ has $\mathrm{KL}(R' \| P') = 0 < \log(2)/10$. Thus the paper's specific $(2/t)U + (1 - 2/t)P$ proof covers $t \ge 3$, whereas the theorem statement holds for all $t > 1$ via a sharp small-$t$ construction (uniform $P$ vs. uniform $R_S$ on random $k$-subsets of size $k = \lceil |\mathcal{X}| / t \rceil$ when $|\mathcal{X}|(t - 1) > 8$, and a 2-value singleton perturbation when $|\mathcal{X}|(t - 1) \le 8$).
  2. When $0 < t < 1$, no pair of probability distributions $(P, R)$ with $R \ll P$ can satisfy $R(x)/P(x) \le t$ for all $x \in \mathcal{X}$ (summing $R(x) \le t P(x)$ yields $1 \le t$), while $\log(t)/10 < 0 \le \mathrm{KL}(R \| P)$ holds for every $(P, R)$, so a $0$-sample constant algorithm satisfies the testing specification with probability $1$. At $t = 1$, $\log(1)/10 = 0$ and $R(x)/P(x) \le 1$ force $R = P$, so the null and alternative hypotheses overlap on $(P, P)$.
  3. When $|\mathcal{X}| = 1$ (and $t > 1$), the only probability distributions on $\mathcal{X}$ satisfy $P = R$ and $\mathrm{KL}(R \| P) = 0 < \log(t)/10$, so a $0$-sample constant algorithm again succeeds with probability $1$, whereas $\Omega(\sqrt{1}) = \Omega(1)$ can require at least $1$ sample depending on the implicit constant.
* **Impact & Lean formalization**: Under the exact sharp domain conditions $|\mathcal{X}| \ge 2$ and $t > 1$, both the randomized and deterministic lower bounds hold with explicit sample bound $m \ge \sqrt{|\mathcal{X}|/12}$:
  * `Papers/arxiv_2202_13576/ImpossibilityBase.lean` defines `Papers.arxiv_2202_13576.sampleLaw`;
  * `Papers/arxiv_2202_13576/ImpossibilitySmallT.lean` proves `Papers.arxiv_2202_13576.kl_testing_randomized_sample_lower_bound_lt_three` for $1 < t < 3$;
  * `Papers/arxiv_2202_13576/Impossibility.lean` combines the $1 < t < 3$ and $t \ge 3$ regimes into `Papers.arxiv_2202_13576.kl_testing_randomized_sample_lower_bound` and `Papers.arxiv_2202_13576.kl_testing_sample_lower_bound` for all $t > 1$ and $|\mathcal{X}| \ge 2$, alongside the boundary counterexamples `kl_testing_counterexample_lt_one` ($0 < t < 1$) and `kl_testing_counterexample_card_one` ($|\mathcal{X}| = 1$).

---

### 3. Placement of Absolute Value in Conditional Statistical Closeness

* **Source location**: `multicalibration.tex`, Eq. (19) (Lemma 4.2, line 20) and line 65 in the proof of Lemma 4.3 in `arXiv:2202.13576v1`.
* **Source statement**: Eq. (19) states
  $$\left|\sum_{i \in [m]} R|_C(S_i) - Q|_C(S_i)\right| \le \frac{2\alpha}{R(C)},$$
  and line 65 in the proof of Lemma 4.3 writes
  $$\left|\mathbb{E}_{s \sim R|_C}[\log(w(s))] - \mathbb{E}_{s \sim Q|_C}[\log(w(s))]\right| \le \left|\sum_{i \in [m]} R|_C(S_i) - Q|_C(S_i)\right| \max_{i \in [m]} |\log(w(S_i))|.$$
* **Note**: Because $\{S_1, \dots, S_m\}$ partitions $\mathcal{X}$ and $R|_C, Q|_C$ are probability distributions whenever $R(C), Q(C) > 0$, we have $\sum_{i \in [m]} (R|_C(S_i) - Q|_C(S_i)) = 1 - 1 = 0$. Thus the literal outer-absolute-value expression vanishes when $Q(C) > 0$, and the $(1, \infty)$-Hölder inequality step on line 65 fails unless the outer absolute value is replaced by the $\ell_1$ (total-variation) sum $\sum_{i \in [m]} |R|_C(S_i) - Q|_C(S_i)|$.
* **Impact & Lean formalization**: The proof of Lemma 4.2 (`multicalibration.tex`, lines 36–39) already establishes the stronger $\ell_1$ bound $\sum_{i \in [m]} |Q|_C(S_i) - R|_C(S_i)| \le \frac{2\alpha}{R(C)}$ as an intermediate step, which directly supplies the input needed for Hölder's inequality in Lemma 4.3 and Theorem 4.1.
  * In `Papers/arxiv_2202_13576/NonVacuity.lean`, `Papers.arxiv_2202_13576.holder_outer_abs_counterexample` constructs a concrete full-support witness on `Bool × Bool` with a $(1/8)$-approximately multicalibrated partition $\mathcal{S}$ and $C_2 = \{x \mid x_2 = \mathrm{true}\}$ ($R(C_2) = 5/8 > 0$, $Q(C_2) = 1/2 > 0$) where $|\sum_i (R|_{C_2}(S_i) - Q|_{C_2}(S_i))| = 0$ while $|\mathbb{E}_{R|_{C_2}}[\log w] - \mathbb{E}_{Q|_{C_2}}[\log w]| = \frac{1}{20}\log 3 > 0$, disproving the literal inequality on line 65;
  * In `Papers/arxiv_2202_13576/Attribution.lean`, `Papers.arxiv_2202_13576.sum_abs_cond_partitionReweighting_sub_le` proves the sharp total-variation bound $\sum_i |R|_C(S_i) - Q|_C(S_i)| \le 2\alpha / R(C)$ (used to prove `Papers.arxiv_2202_13576.abs_cond_pythagorean_partitionReweighting_le` and `Papers.arxiv_2202_13576.isApproxMultiGroupAttribution_partitionReweighting`), and `Papers.arxiv_2202_13576.abs_sum_cond_partitionReweighting_sub_le` also proves the literal outer-absolute-value inequality Eq. (19) (including the edge case $Q(C) = 0$).

---

### 4. Gibbs Primal–Dual Attainment at $\alpha = 0$ and Closure of the Gibbs Family

* **Source location**: `multiacc.tex`, lines 29–38 (Lemma 5.2 in `arXiv:2202.13576v1`).
* **Source statement**: Lemma 5.2 states that $Q^\alpha \in K^\alpha \cap \mathcal{G}$ is the optimal solution to both the MaxEnt primal $\min_{Q \in K^\alpha} \mathrm{KL}(Q \| P)$ and the $\ell_1$-regularized LL-KLIEP dual $\min_{Q \in \mathcal{G}} \mathrm{KL}(R \| Q) + \alpha \ell_1(Q)$.
* **Note**: At $\alpha = 0$, when $R$ assigns zero mass to a constraint set $C \in \mathcal{C}$ (while $P(C) > 0$), the MaxEnt optimum $Q^0$ must assign $Q^0(C) = 0$, which lies in the closure $\overline{\mathcal{G}(P, \mathcal{C})}$ of the Gibbs family rather than in $\mathcal{G}(P, \mathcal{C})$ itself (with $\lambda_C \to -\infty$, as noted in `multiacc.tex`, line 38). When $\alpha > 0$, or when $\alpha = 0$ and $R$ has full support on $\mathcal{X}$, the optimum is attained at a finite Gibbs parameter vector $\lambda \in \mathbb{R}^{\mathcal{C}}$.
* **Impact & Lean formalization**: Across `Papers/arxiv_2202_13576/GibbsDualityBase.lean` and `Papers/arxiv_2202_13576/MultiaccuracyGap.lean` (which re-exports `GibbsDualityBase`):
  * `Papers.arxiv_2202_13576.exists_gibbs_primal_dual_minimizer` proves finite-parameter Gibbs primal–dual attainment for every $a > 0$ and finite constraint family `Cfin`;
  * `Papers.arxiv_2202_13576.exists_gibbs_closure_primal_dual_minimizer_zero` proves the general $a = 0$ duality statement for arbitrary target `R`, constructing $Q^* \in K^0 \cap \overline{\mathcal{G}(P, \mathrm{Cfin})}$ (arbitrarily closely approximated pointwise by distributions in `gibbsFamily P Cfin`) that minimizes $\mathrm{KL}(Q \| P)$ on $K^0$, minimizes $\mathrm{KL}(R \| Q)$ over `gibbsFamily P Cfin`, and satisfies $\mathrm{KL}(R \| P) = \mathrm{KL}(R \| Q^*) + \mathrm{KL}(Q^* \| P)$;
  * `Papers.arxiv_2202_13576.exists_gibbs_primal_dual_minimizer_of_pos_target` proves finite-parameter Gibbs attainment for **all** $a \ge 0$ (including $a = 0$) whenever $R$ charges every point positively;
  * `Papers.arxiv_2202_13576.gibbs_zero_not_attained_counterexample` constructs the concrete `Bool` witness at $a = 0$ where $R$ lacks full support and the unique $0$-multiaccurate optimum $R$ does not lie in `gibbsFamily P Cfin`;
  * `Papers.arxiv_2202_13576.gibbs_optimality_of_complementary_slackness` and `Papers.arxiv_2202_13576.gibbs_weak_duality` hold for all $a \in \mathbb{R}$ (as instantiated for $Q^0$ in `Papers.arxiv_2202_13576.twoBitMaxEnt_is_primal_dual_minimizer`).

## Source & Attribution

- **Title**: *KL Divergence Estimation with Multi-group Attribution*
- **Authors**: Parikshit Gopalan, Nina Narodytska, Omer Reingold, Vatsal Sharan, and Udi Wieder
- **Copyright**: Copyright © 2022 the author(s) (retained under CC BY 4.0)
- **Source**: [arXiv:2202.13576](https://arxiv.org/abs/2202.13576) (formalized version: `arXiv:2202.13576v1`, submitted 2022-02-28)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work and this adaptation are provided without warranties of any kind, express or implied, as set forth in Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2202_13576/*.lean` and `README.md`) is an AI-generated mathematical adaptation of the source preprint `arXiv:2202.13576v1`, translating its definitions, theorems, proofs, and counterexamples into Lean 4 and documenting minor statement discrepancies in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all theoretical definitions, lemmas, theorems, corollaries, and counterexamples in the compiled preprint `arXiv:2202.13576v1` (Sections 1–5 and Appendix A), together with the closed-form KL divergence identity for disjoint-support mixtures from Section 6 (`experiments.tex`, line 124). All results are proved in Lean 4 (`v4.36.0`) using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatic pillars or `sorry` placeholders.

Empirical machine-learning benchmarks, classifier training runs, plots, and numerical tables in Section 6 (`experiments.tex`) and Appendix B (`app-experiments.tex`), as well as cited external algorithmic runtime guarantees (weak agnostic learning and boosting by branching programs), are outside the formal scope.

## Module Overview & Source Correspondence

| Module | Source Sections & Labels (`arXiv:2202.13576v1`) | Main Lean Declarations (`namespace Papers.arxiv_2202_13576`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2202_13576/Defs.lean` | Section 1.1 (ideal & exact multi-group attribution, soundness & improvement), Section 3 ($(\alpha, \beta)$ multi-group attribution, partitions, $\alpha$-approximate multicalibration) | `klDivReal`, `binaryKLReal`, `importanceWeight`, `symmSupNorm`, `symmSupNormReal`, `klDivReal_le_log_symmSupNormReal`, `IsIdealMultiGroupAttribution`, `IsMultiGroupAttribution`, `IsApproxMultiGroupAttribution`, `IsMultiaccurate`, `multiaccuracyPolytope`, `IsPartition`, `partitionReweighting`, `IsApproxMulticalibratedPartition`, `IsMulticalibratedPartition` |
| `Papers/arxiv_2202_13576/Attribution.lean` | Section 1.1 (Lemma 1.1), Section 1.2 (estimators & Lemma 1.4), Section 2 (exact sandwiching), Section 3 (Lemma 3.3), Section 4 (Theorem 4.1, Lemma 4.2 / Eq. (19), Lemma 4.3, Corollary 4.4), Appendix A (Lemma A.2) | `klDiv_eq_binaryKL_add_cond`, `klDivReal_eq_binaryKLReal_add_cond`, `klEstimatorOne`, `klEstimatorTwo`, `klEstimator_tfae`, `partitionReweighting_apply_cell_eq`, `cond_partitionReweighting_eq_cond`, `isMultiaccurate_partitionReweighting`, `sum_abs_cond_partitionReweighting_sub_le`, `abs_sum_cond_partitionReweighting_sub_le`, `abs_cond_pythagorean_partitionReweighting_le`, `isApproxMultiGroupAttribution_partitionReweighting`, `condLogWeightExpectation_sandwich`, `condLogWeightExpectation_exact_sandwich` |
| `Papers/arxiv_2202_13576/GibbsDualityBase.lean` | Section 5 (Gibbs distributions, Lemma 5.2 for $a > 0$) | `gibbsLogPotential`, `gibbsTilt`, `gibbsFamily`, `gibbsL1Norm`, `gibbs_primal_dual_identity`, `gibbs_weak_duality`, `gibbs_optimality_of_complementary_slackness`, `exists_gibbs_primal_dual_minimizer` |
| `Papers/arxiv_2202_13576/MultiaccuracyGap.lean` | Section 5 (Lemma 5.2 at $a = 0$, Theorem 5.3; re-exports `GibbsDualityBase`) | `exists_gibbs_closure_primal_dual_minimizer_zero`, `exists_gibbs_primal_dual_minimizer_of_pos_target`, `gibbs_zero_not_attained_counterexample`, `twoBitUniform`, `twoBitTarget`, `twoBitSubcubes`, `twoBitMaxEnt`, `twoBitMaxEnt_is_primal_dual_minimizer`, `twoBit_cond_klDivReal_values`, `twoBit_binaryKLReal_lt`, `twoBitMaxEnt_not_approx_attribution` |
| `Papers/arxiv_2202_13576/ImpossibilityBase.lean` | Appendix A (sample law definition for Lemma A.1) | `sampleLaw`, `sampleLaw_def`, `isProbabilityMeasure_sampleLaw`, `sampleLaw_real_singleton` |
| `Papers/arxiv_2202_13576/ImpossibilitySmallT.lean` | Appendix A (Lemma A.1, $1 < t < 3$ regime) | `kl_testing_randomized_sample_lower_bound_lt_three` |
| `Papers/arxiv_2202_13576/Impossibility.lean` | Appendix A (Lemma A.1, full $t > 1$, $|\mathcal{X}| \ge 2$ lower bound and boundary witnesses) | `kl_testing_randomized_sample_lower_bound`, `kl_testing_sample_lower_bound`, `kl_testing_counterexample_lt_one`, `kl_testing_counterexample_card_one` |
| `Papers/arxiv_2202_13576/Examples.lean` | Section 6 (`experiments.tex`, line 124) | `weightedMeasure`, `disjointMixtureP`, `disjointMixtureR`, `klDivReal_disjoint_mixture`, `digitParityKL_eq_binaryKLReal` |
| `Papers/arxiv_2202_13576/NonVacuity.lean` | Joint consistency & non-degeneracy witnesses across all attribution, multicalibration, duality, and sample-complexity predicates, plus Hölder counterexample | `nonVacuity_ideal_attribution`, `nonVacuity_exact_attribution`, `nonVacuity_approx_attribution_and_sandwich`, `holder_outer_abs_counterexample`, `nonVacuity_gibbs_duality_and_testing` |
