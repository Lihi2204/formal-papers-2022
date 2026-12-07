# Analyses of Some Structural Properties on a Class of Hierarchical Scale-Free Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of **`arXiv:2203.12361v1`**:

> Jia-Bao Liu, Yan Bao, and Wu-Ting Zheng, *"Analyses of Some Structural Properties on a Class of Hierarchical Scale-free Networks"*, *Fractals* **30**(07), 2250136 (2022), `arXiv:2203.12361v1`, DOI: `10.1142/S0218348X22501365`.

## Formalization Notes

The notes below record mathematical statement and derivation discrepancies encountered while formalizing Jia-Bao Liu, Yan Bao, and Wu-Ting Zheng, *"Analyses of Some Structural Properties on a Class of Hierarchical Scale-free Networks"*, `arXiv:2203.12361v1` (`newscript.tex`, DOI: `10.1142/S0218348X22501365`). Every item below applies to the main text of `newscript.tex` (`arXiv:2203.12361v1`), satisfies all standing assumptions of the paper ($z \in \mathbb{N}$ with $z > 2$, and $t \in \mathbb{N}$ with $t \ge 0$), and is accompanied by a machine-checked counterexample on the canonical graph `Papers.arxiv_2203_12361.hierarchicalNet z t` together with the amended theorem.

---

### 1. Typographical Exponent in the Edge-Density Display (Section 3.2, Equation (5))

- **Source location**: `arXiv:2203.12361v1`, `newscript.tex` lines 181–187, Equation (5), inside the proof of Theorem 3.2 (Section 3.2).
- **Note**: Substituting $N_t = 3 z^t$ (Equation (1)) and $E_t = (2 z + 1) z^t - 2 (z - 1)^{t + 1}$ (Equation (3)) into $\rho = \frac{2 E_t}{N_t (N_t - 1)}$ gives numerator $2 ((2 z + 1) z^t - 2 (z - 1)^{t + 1})$, whereas line 184 prints $(z - 1)^{z + 1}$ in place of $(z - 1)^{t + 1}$. At $(z, t) = (3, 0)$ (where $z = 3 > 2$ and $t = 0 \ge 0$), the initial graph $G_0^3 \simeq K_3$ has edge density $1$, whereas the printed fraction evaluates to $-\frac{25}{3}$.
- **Lean counterexample**: `Papers.arxiv_2203_12361.erratum_rho_printed_exponent_counterexample` (`Papers/arxiv_2203_12361/AverageDegreeAndDensity.lean`).
- **Amended statements**: `Papers.arxiv_2203_12361.graphEdgeDensity_hierarchicalNet` proves the exact identity with exponent $t + 1$ for all $z > 2$ and $t \ge 0$, and `Papers.arxiv_2203_12361.tendsto_graphEdgeDensity_hierarchicalNet` confirms that the Theorem 3.2 conclusion $\lim_{t \to \infty} \rho(G_t^z) = 0$ holds unchanged.

---

### 2. Prefactors, Shifted Hub Degree, and $z = 3$ Exponent Value in Cumulative Degree Distributions (Section 3.3)

- **Source location**: `arXiv:2203.12361v1`, `newscript.tex` lines 194–202 (Theorem 3.3), lines 241–250 (Equation (6)), line 251 (inline numerical evaluation), and lines 254–261 (Equation (7)).
- **Note**:
  1. Equations (6) and (7) compute the role-restricted cumulative fractions
     $$P_{\mathrm{cum}}^{\mathrm{hub}}(K \ge k_i) = \frac{z}{3} \bigl((z - 1)^i\bigr)^{-\frac{\ln z}{\ln(z - 1)}}, \qquad P_{\mathrm{cum}}^{\mathrm{bot}}(K \ge j) = \frac{2}{3} \left(\frac{z - 1}{z}\right)^{j - 2},$$
     where $k_i = \frac{2 (z - 1)^i - 2}{z - 2}$ so $(z - 1)^i = \frac{z - 2}{2} k_i + 1$. While lines 251 and 262 write asymptotic proportionalities $P_{\mathrm{cum}}(k) \propto k^{1 - \gamma}$ and $P_{\mathrm{cum}}(k) \propto \theta^k$, the display in Theorem 3.3 (lines 196–200) writes exact equality (`=`) without the prefactors $\frac{z}{3}$ and $\frac{2}{3 \theta^2}$, writes $k_i^{1 - \gamma}$ in place of $\bigl(\frac{z - 2}{2} k_i + 1\bigr)^{1 - \gamma}$, and combines the hub-restricted and bottom-restricted cumulative fractions into a single piecewise function $P_{\mathrm{cum}}(K \ge k)$. For instance, at $z = 4$, $t = 3$, and $i = 2$ ($k_2 = 8$), the exact cumulative fraction is $\frac{1}{12}$, which differs both from $8^{1 - \gamma}$ and from $\frac{4}{3} \cdot 8^{1 - \gamma}$; at $z = 4$, $t = 3$, and $j = 2$, the bottom cumulative fraction is $\frac{2}{3}$ and the total cumulative fraction is $1$, whereas $\theta^2 = \frac{9}{16}$.
  2. Line 251 states that at $z = 3$ the power-law exponent is $1 + \frac{\ln 3}{\ln 2} \approx 1.69$. Because $2^3 = 8 < 9 = 3^2$, one has $\frac{\ln 3}{\ln 2} > \frac{3}{2}$ and hence $1 + \frac{\ln 3}{\ln 2} > 2.5$ ($\approx 2.585$, whereas $\frac{\ln 6}{\ln 3} = 1 + \frac{\ln 2}{\ln 3} \approx 1.631$).
- **Lean counterexamples**: `Papers.arxiv_2203_12361.erratum_hub_cumul_prefactor_counterexample`, `Papers.arxiv_2203_12361.erratum_bottom_cumul_prefactor_counterexample`, `Papers.arxiv_2203_12361.erratum_gamma_three_gt_five_halves`, `Papers.arxiv_2203_12361.erratum_gamma_three_gt_two`, and `Papers.arxiv_2203_12361.erratum_gamma_three_ne_169` (`Papers/arxiv_2203_12361/DegreeDistribution.lean`).
- **Amended statements**: `Papers.arxiv_2203_12361.totalCumulDegreeDist_hierarchicalNet_eq_add`, `Papers.arxiv_2203_12361.hubCumulDegreeDist_eq`, `Papers.arxiv_2203_12361.hubCumulDegreeDist_eq_affine_rpow`, `Papers.arxiv_2203_12361.hubCumulDegreeDist_eq_prefactor_mul_rpow`, `Papers.arxiv_2203_12361.bottomCumulDegreeDist_eq`, and `Papers.arxiv_2203_12361.bottomCumulDegreeDist_eq_prefactor_mul_pow`.

---

### 3. Neighborhood Edge Counts and Asymptotic Limit of the Clustering Coefficient (Section 3.4)

- **Source location**: `arXiv:2203.12361v1`, `newscript.tex` lines 276–277 (Theorem 3.4), lines 283–289 ($t = 1$ calculation), lines 291–303 (Equation (10)), and line 317 ($z = 3$ limit conclusion).
- **Note**:
  1. In Section 3.4, every vertex $u$ of degree $k > 2$ is assigned local clustering coefficient $\frac{2}{k (k - 1)}$ (corresponding to $n_u = 1$ edge in its open neighborhood), except on line 283 where the $2 (z - 1)$ last-layer bottom vertices at $t = 1$ (degree $3$) are assigned $\frac{2}{3 \times 2} = \frac{1}{3}$ (missing the factor $2$ in the numerator of Equation (8) when $n_u = 2$). In `Papers.arxiv_2203_12361.hierarchicalNet z t`, however:
     - Every hub vertex $u$ of degree $k = \frac{2 (z - 1)^i - 2}{z - 2}$ is adjacent to $k / 2$ disjoint pairs of sibling bottom vertices, so its open neighborhood contains $n_u = k / 2$ edges and $C_u = \frac{k / 2}{k (k - 1) / 2} = \frac{1}{k - 1}$.
     - Every bottom vertex $u$ of degree $k = j$ is adjacent to its sibling bottom vertex together with $j - 1$ hub vertices that are all also adjacent to that sibling bottom vertex, so its open neighborhood induces a star with $n_u = j - 1$ edges and $C_u = \frac{j - 1}{j (j - 1) / 2} = \frac{2}{j}$.
  2. At $t = 1$, the exact average clustering coefficient of $G_1^z$ is
     $$\overline{C}(G_1^z) = \frac{1}{3 z} \left(\frac{1}{2 z - 1} + (z - 1) + \frac{4 (z - 1)}{3} + 2\right),$$
     which equals $\frac{103}{135} \approx 0.7630$ at $z = 3$. By contrast, line 286 evaluates to $\frac{3}{5}$ at $z = 3$, and the rational expression $\frac{5 z + 4}{9 z^2 (2 z - 1)}$ on line 287 evaluates to $\frac{19}{405}$ at $z = 3$ (not even matching line 286).
  3. Equation (10) (lines 298–301) applies $n_u = 1$ across all generations $t$, evaluating to $\frac{3}{5} \ne \frac{103}{135}$ at $(z, t) = (3, 1)$ and converging at $z = 3$ to $\approx 0.527915$, which is the source of the value $\lim_{t \to \infty} \overline{C}_t = 0.5279$ stated in Theorem 3.4 (line 276) and line 317. The true sequence $\overline{C}(G_t^z)$ is strictly decreasing in $t$, satisfies $\overline{C}(G_t^z) \ge \frac{z + 1}{3 z} > \frac{1}{3}$ for all $z > 2$ and $t \ge 0$, and converges as $t \to \infty$ to
     $$L(z) = \frac{z - 1}{3 z} \sum_{m = 0}^{\infty} \frac{1}{z^m \bigl(\frac{2 (z - 1)^{m + 1} - 2}{z - 2} - 1\bigr)} + \frac{4 z}{3 (z - 1)^2} \left(\ln z - \frac{z - 1}{z}\right) > 0.$$
     At $z = 3$, $L(3) = \ln 3 - \frac{2}{3} + \frac{2}{9} \sum_{m = 0}^{\infty} \frac{1}{3^m (2^{m + 2} - 3)} \in (0.671, 0.672)$ ($\approx 0.671220 \ne 0.5279$).
- **Lean counterexamples**: `Papers.arxiv_2203_12361.erratum_clustering_one_line286_ne`, `Papers.arxiv_2203_12361.erratum_clustering_one_algebra_line287_ne`, `Papers.arxiv_2203_12361.erratum_clustering_formula_eq_C_ne`, and `Papers.arxiv_2203_12361.erratum_clustering_three_limit_ne` (`Papers/arxiv_2203_12361/ClusteringCoefficient.lean`).
- **Amended statements**: `Papers.arxiv_2203_12361.vertexClusteringCoeff_hierarchicalNet_of_isHub`, `Papers.arxiv_2203_12361.vertexClusteringCoeff_hierarchicalNet_of_isBottom`, `Papers.arxiv_2203_12361.localClusteringCoeff_hierarchicalNet_one`, `Papers.arxiv_2203_12361.localClusteringCoeff_hierarchicalNet_eq`, `Papers.arxiv_2203_12361.strictAnti_localClusteringCoeff_hierarchicalNet`, `Papers.arxiv_2203_12361.le_localClusteringCoeff_hierarchicalNet`, `Papers.arxiv_2203_12361.exists_pos_lower_bound_localClusteringCoeff`, `Papers.arxiv_2203_12361.tendsto_localClusteringCoeff_hierarchicalNet`, `Papers.arxiv_2203_12361.exists_pos_tendsto_localClusteringCoeff`, and `Papers.arxiv_2203_12361.asymptoticLocalClusteringCoeff_three_bounds`.

---

### 4. Boundary Condition $t \ge 1$ on Intermediate Portal Distance Sums in Lemma 3.5 (Section 3.5)

- **Source location**: `arXiv:2203.12361v1`, `newscript.tex` lines 370–376 and 385, 396 (intermediate formulas for $P_t$, $Q_t$, $\Delta^{t_1^z, t_2^z}$, and $\Delta^{t_2^z, t_3^z}$ inside the proof of Lemma 3.5).
- **Note**: The coupled recurrences $P_{t+1} = (z - 1)(Q_t + N_t) + P_t$ (Equation (15)) and $Q_{t+1} = P_t + N_t + (z - 1) Q_t$ (Equation (16)) have transition matrix $\begin{pmatrix} 1 & z - 1 \\ 1 & z - 1 \end{pmatrix}$ of rank $1$ (singular with eigenvalue $0$). Consequently, the closed forms
  $$P_t = z^{t - 2} (4 z^2 + (6 t - 8) z - 6 t + 6), \qquad Q_t = z^{t - 2} (z^2 + (6 t - 2) z - 6 t + 6)$$
  hold for every $t \ge 1$ (and happen to agree at $t = 0$ when $z = 3$), whereas at $t = 0$ for $z \ge 4$ they differ from the true initial values $P_0 = 2$ and $Q_0 = 1$ (for example, at $z = 4$ and $t = 0$, the formulas give $\frac{19}{8} \ne 2$ and $\frac{7}{8} \ne 1$, and the corresponding formulas for $\Delta^{t_1^z, t_2^z}$ and $\Delta^{t_2^z, t_3^z}$ give $\frac{75}{4} \ne 18$ and $\frac{93}{4} \ne 24$). Because the $t = 0$ discrepancy lies in the nullspace of the linear combination $P_t + (z - 1) Q_t = z^{t - 1} (z^2 + (6 t + 1) z - 6 t)$ (which holds for all $t \ge 0$), it cancels identically inside $\Delta_{t+1} = (z - 1) \Delta^{t_1^z, t_2^z} + \binom{z - 1}{2} \Delta^{t_2^z, t_3^z}$, so Lemma 3.5 and Theorem 3.6 hold as stated for all $t \ge 0$ and $z > 2$.
- **Lean counterexamples**: `Papers.arxiv_2203_12361.sumDistToLargestHub_zero_four_ne_formula`, `Papers.arxiv_2203_12361.sumDistToLastLayerBottom_zero_four_ne_formula`, `Papers.arxiv_2203_12361.blockPairTotalDistanceNat_zero_four_ne_formula`, and `Papers.arxiv_2203_12361.blockPairTotalDistanceNat_ne_zero_four_ne_formula` (`Papers/arxiv_2203_12361/AveragePathLength.lean`).
- **Amended statements**: `Papers.arxiv_2203_12361.cast_sumDistToLargestHub`, `Papers.arxiv_2203_12361.cast_sumDistToLastLayerBottom`, `Papers.arxiv_2203_12361.cast_blockPairTotalDistanceNat_zero_ne`, and `Papers.arxiv_2203_12361.cast_blockPairTotalDistanceNat_ne_zero` (for $1 \le t$), together with unconditional `Papers.arxiv_2203_12361.deltaTotalDistance_hierarchicalNet` and `Papers.arxiv_2203_12361.graphTotalDistance_hierarchicalNet` for all $t \in \mathbb{N}$ and $z > 2$.

---

### 5. Asymptotic Remainder Order $\Theta(t \cdot 3^{-t})$ in Corollary 3.8 (Section 3.5, Equation (23))

- **Source location**: `arXiv:2203.12361v1`, `newscript.tex` lines 462–477, Corollary 3.8 and Equation (23).
- **Note**: For $z = 3$ and $N_t = 3^{t + 1}$, the exact formula $\overline{D_t} = \frac{8 N_t \log_3 N_t - 6}{9 N_t - 9}$ on line 471 expands as
  $$\overline{D_t} - \frac{8 \ln N_t}{9 \ln 3} = \frac{8 (t + 1) \cdot 3^t - 2}{3 (3^{t + 1} - 1)} - \frac{8 (t + 1)}{9} = \frac{8 t + 2}{9 (3^{t + 1} - 1)}.$$
  Because the numerator $8 t + 2$ grows linearly in $t$, the remainder is $\Theta(t \cdot 3^{-t})$ (equivalently $\Theta(N_t^{-1} \ln N_t)$) rather than $O(3^{-t})$ as written in Corollary 3.8 and Equation (23).
- **Lean counterexample**: `Papers.arxiv_2203_12361.not_isBigO_graphAveragePathLength_three_sub_log_zpow_neg` (`Papers/arxiv_2203_12361/AveragePathLength.lean`).
- **Amended statements**: `Papers.arxiv_2203_12361.graphAveragePathLength_hierarchicalNet_three`, `Papers.arxiv_2203_12361.graphAveragePathLength_hierarchicalNet_three_eq_log_card`, `Papers.arxiv_2203_12361.graphAveragePathLength_hierarchicalNet_three_sub_log`, `Papers.arxiv_2203_12361.isBigO_graphAveragePathLength_three_sub_log`, `Papers.arxiv_2203_12361.isTheta_graphAveragePathLength_three_sub_log`, `Papers.arxiv_2203_12361.tendsto_graphAveragePathLength_three_sub_log_nhds_zero`, and `Papers.arxiv_2203_12361.tendsto_graphAveragePathLength_three_div_log_atTop`.

## Source & Attribution

- **Title**: *Analyses of Some Structural Properties on a Class of Hierarchical Scale-free Networks*
- **Authors**: Jia-Bao Liu, Yan Bao, and Wu-Ting Zheng (School of Mathematics and Physics, Anhui Jianzhu University, Hefei 230601, China)
- **Copyright**: Copyright © 2022 Jia-Bao Liu, Yan Bao, and Wu-Ting Zheng, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2203.12361v1 (`arXiv:2203.12361v1`, submitted 23 March 2022); published in *Fractals*, DOI: `10.1142/S0218348X22501365` (https://doi.org/10.1142/S0218348X22501365).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work is licensed under `CC BY 4.0` "as-is" and without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the `CC BY 4.0` legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2203_12361/`, the umbrella file `Papers/arxiv_2203_12361.lean`, and the companion documentation `README.md` constitute an AI-generated formalization adapted from `arXiv:2203.12361v1` by translating its mathematical definitions, structural identities, asymptotic theorems, and repaired statement discrepancies into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

All mathematical definitions, enumerative formulas, recurrences, asymptotic limits, and specializations in Sections 2 and 3 of `arXiv:2203.12361v1` are formalized using **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero `sorry`s** and **zero custom axioms**:

- **Canonical finite-graph carrier**: $G_t^z$ is constructed directly as a `SimpleGraph` (`Papers.arxiv_2203_12361.hierarchicalNet z t`) on the finite vertex type `Papers.arxiv_2203_12361.HierarchicalNetVertex z t := (Fin t → Fin z) × Fin 3` of cardinality $3 z^t$, starting from a complete triangle $G_0^z \simeq K_3$ (`Papers.arxiv_2203_12361.hierarchicalNetZeroIso`) and iterating $z$-fold block embeddings (`Papers.arxiv_2203_12361.hierarchicalBlockEmbed`) together with inter-block edges joining the original largest hub (`Papers.arxiv_2203_12361.largestHub`) to all $2 (z - 1)^t$ last-layer replica bottom vertices (`Papers.arxiv_2203_12361.isLastLayerBottom`).
- **True graph-theoretic invariants**: Vertex degrees use Mathlib's `SimpleGraph.degree`, shortest-path distances use Mathlib's `SimpleGraph.dist`, and local and network-average clustering coefficients reuse `SimpleGraph.vertexClusteringCoeff` and `SimpleGraph.localClusteringCoeff` from `PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient`.
- **Statement discrepancies**: Where printed formulas or numerical approximations in Sections 3.2, 3.3, 3.4, or 3.5 of `arXiv:2203.12361v1` diverge from the exact values on $G_t^z$ under the paper's standing assumptions ($z > 2$ and $t \ge 0$), both a concrete machine-checked counterexample on `Papers.arxiv_2203_12361.hierarchicalNet z t` and the sharp amended theorem are proved; see [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper section (`arXiv:2203.12361v1`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section 2 (Equations (1), (2), (3)) | `Papers/arxiv_2203_12361/Defs.lean` | `Papers.arxiv_2203_12361.HierarchicalNetVertex`, `Papers.arxiv_2203_12361.isHub`, `Papers.arxiv_2203_12361.isBottom`, `Papers.arxiv_2203_12361.isLargestHub`, `Papers.arxiv_2203_12361.largestHub`, `Papers.arxiv_2203_12361.isLastLayerBottom`, `Papers.arxiv_2203_12361.hierarchicalNet`, `Papers.arxiv_2203_12361.hierarchicalNet_adj_iff_exists_split`, `Papers.arxiv_2203_12361.hierarchicalBlockEmbed`, `Papers.arxiv_2203_12361.card_hierarchicalNetVertex` ($N_t = 3 z^t$), `Papers.arxiv_2203_12361.card_edgeFinset_hierarchicalNet_succ` ($E_{t+1} = z E_t + 2 (z - 1)^{t+1}$), `Papers.arxiv_2203_12361.card_edgeFinset_hierarchicalNet` ($E_t = (2 z + 1) z^t - 2 (z - 1)^{t+1}$), `Papers.arxiv_2203_12361.connected_hierarchicalNet`, and general finite-graph functionals `Papers.arxiv_2203_12361.graphMeanDegree`, `Papers.arxiv_2203_12361.graphEdgeDensity`, `Papers.arxiv_2203_12361.graphTotalDistance`, `Papers.arxiv_2203_12361.graphAveragePathLength` |
| Sections 3.1–3.2 (Equations (4), (5)) | `Papers/arxiv_2203_12361/AverageDegreeAndDensity.lean` | `Papers.arxiv_2203_12361.graphMeanDegree_hierarchicalNet`, `Papers.arxiv_2203_12361.graphMeanDegree_hierarchicalNet_eq_km`, `Papers.arxiv_2203_12361.tendsto_graphMeanDegree_hierarchicalNet` ($\langle k_t \rangle \to \frac{4 z + 2}{3}$), `Papers.arxiv_2203_12361.graphEdgeDensity_hierarchicalNet`, `Papers.arxiv_2203_12361.tendsto_graphEdgeDensity_hierarchicalNet` ($\rho(G_t^z) \to 0$), concrete evaluations at $(z, t) = (3, 0), (3, 1)$, and `Papers.arxiv_2203_12361.erratum_rho_printed_exponent_counterexample` |
| Section 3.3 (Table 1, Equations (6), (7)) | `Papers/arxiv_2203_12361/DegreeDistribution.lean` | `Papers.arxiv_2203_12361.degree_hierarchicalNet_of_isHub`, `Papers.arxiv_2203_12361.degree_hierarchicalNet_of_isBottom`, `Papers.arxiv_2203_12361.card_isHub_degree_eq` and `Papers.arxiv_2203_12361.card_isBottom_degree_eq` (Table 1 degree-class counts), `Papers.arxiv_2203_12361.totalCumulDegreeDist`, `Papers.arxiv_2203_12361.hubCumulDegreeDist_eq`, `Papers.arxiv_2203_12361.hubCumulDegreeDist_eq_affine_rpow`, `Papers.arxiv_2203_12361.hubCumulDegreeDist_eq_prefactor_mul_rpow`, `Papers.arxiv_2203_12361.bottomCumulDegreeDist_eq`, `Papers.arxiv_2203_12361.bottomCumulDegreeDist_eq_prefactor_mul_pow`, and discrepancy witnesses `Papers.arxiv_2203_12361.erratum_hub_cumul_prefactor_counterexample`, `Papers.arxiv_2203_12361.erratum_bottom_cumul_prefactor_counterexample`, `Papers.arxiv_2203_12361.erratum_gamma_three_gt_five_halves`, `Papers.arxiv_2203_12361.erratum_gamma_three_ne_169` |
| Section 3.4 (Equations (8), (9), (10)) | `Papers/arxiv_2203_12361/ClusteringCoefficient.lean` | `Papers.arxiv_2203_12361.vertexClusteringCoeff_hierarchicalNet_of_isHub` ($C_u = \frac{1}{k - 1}$), `Papers.arxiv_2203_12361.vertexClusteringCoeff_hierarchicalNet_of_isBottom` ($C_u = \frac{2}{k}$), `Papers.arxiv_2203_12361.localClusteringCoeff_hierarchicalNet_zero`, `Papers.arxiv_2203_12361.localClusteringCoeff_hierarchicalNet_one`, `Papers.arxiv_2203_12361.localClusteringCoeff_hierarchicalNet_eq`, `Papers.arxiv_2203_12361.strictAnti_localClusteringCoeff_hierarchicalNet`, `Papers.arxiv_2203_12361.le_localClusteringCoeff_hierarchicalNet` ($\overline{C}(G_t^z) \ge \frac{z + 1}{3 z} > \frac{1}{3}$), `Papers.arxiv_2203_12361.tendsto_localClusteringCoeff_hierarchicalNet`, `Papers.arxiv_2203_12361.asymptoticLocalClusteringCoeff_three_bounds` ($0.671 < \lim_{t \to \infty} \overline{C}(G_t^3) < 0.672$), and Section 3.4 counterexamples |
| Section 3.5 (Lemma 3.5, Theorems 3.6, 3.7, Corollary 3.8) | `Papers/arxiv_2203_12361/AveragePathLength.lean` | `Papers.arxiv_2203_12361.dist_hierarchicalBlockEmbed`, `Papers.arxiv_2203_12361.dist_hierarchicalBlockEmbed_zero_ne`, `Papers.arxiv_2203_12361.dist_hierarchicalBlockEmbed_ne_zero`, portal distance recurrences and $t \ge 1$ closed forms (`Papers.arxiv_2203_12361.sumDistToLargestHub_succ`, `Papers.arxiv_2203_12361.sumDistToLastLayerBottom_succ`, `Papers.arxiv_2203_12361.cast_sumDistToLargestHub`, `Papers.arxiv_2203_12361.cast_sumDistToLastLayerBottom`), `Papers.arxiv_2203_12361.deltaTotalDistance_hierarchicalNet`, `Papers.arxiv_2203_12361.graphTotalDistance_hierarchicalNet`, `Papers.arxiv_2203_12361.graphAveragePathLength_hierarchicalNet`, `Papers.arxiv_2203_12361.tendsto_graphAveragePathLength_div_atTop` ($\overline{D_t} / t \to \frac{4(z-1)}{z^2}$), `Papers.arxiv_2203_12361.tendsto_graphAveragePathLength_div_log_card_atTop`, and $z = 3$ identities + $\Theta(t \cdot 3^{-t})$ remainder asymptotics (`Papers.arxiv_2203_12361.graphAveragePathLength_hierarchicalNet_three_sub_log`, `Papers.arxiv_2203_12361.not_isBigO_graphAveragePathLength_three_sub_log_zpow_neg`, `Papers.arxiv_2203_12361.isTheta_graphAveragePathLength_three_sub_log`) |

## Verification Commands

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_2203_12361
```
