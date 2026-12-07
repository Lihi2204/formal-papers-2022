# Formalization of `arXiv:2201.05868v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical model, algorithms, gradient identities, asymptotic complexity bounds, and optimization properties in Tan Wang and L. Jeff Hong, *Large-Scale Inventory Optimization: A Recurrent-Neural-Networks-Inspired Simulation Approach* (`arXiv:2201.05868v1`).

## Formalization Notes

- **Paper**: Tan Wang (listed as Tan Wan in arXiv metadata) and L. Jeff Hong, *Large-Scale Inventory Optimization: A Recurrent-Neural-Networks-Inspired Simulation Approach*, `arXiv:2201.05868v1` (`https://arxiv.org/abs/2201.05868`).

The notes below record minor statement and pseudocode discrepancies identified in the compiled LaTeX source (`main.tex`) of `arXiv:2201.05868v1`, together with the corresponding Lean 4 counterexamples and amended formulations proved under standard Lean axioms in `Papers/arxiv_2201_05868/`.

### 1. Transposed BOM Subscript in Equation (4) (`main.tex:230`, )

- **Compiled source**: In Section 2.1 (`main.tex:202, 226`) and Section 4.1 (`main.tex:354`), $a_{ij}$ is defined as the number of units of upstream component $i$ required to produce one unit of downstream item $j$. In Step 3, Equation (4) (`main.tex:230`, ) writes
  $$M_{t,i} = \min_{j,\, a_{i,j} \ne 0} \{ r_{t,j} \} \left( O_{t,i} + O_{t-1,i}^b \right),$$
  taking the minimum over downstream items $j$ with $a_{i,j} \ne 0$ rather than upstream components $j$ with $a_{j,i} \ne 0$. By contrast, Algorithm 1 line 13 (`main.tex:413`, ), Section 5.1.1 (`main.tex:461`), Algorithm 2 line 16 (`main.tex:489`), and Algorithm 3 line 12 (`main.tex:553`) consistently index over upstream components $a_{j,i} \ne 0$.
- **Counterexample and formalization**: On the 3-item acyclic serial BOM `chainBom3` ($0 \to 1 \to 2$ with $a_{0,1} = a_{1,2} = 1$), when component $0$ has zero available inventory ($I_{1,0}^0 = 0$, $r_{1,0} = 0$) while items $1$ and $2$ have $I_{1,1}^0 = I_{1,2}^0 = 2$ and unit orders, literal Equation (4) (`prodQtyVecDownstreamLiteral`) evaluates item $1$'s production using $r_{1,2} = 1$ rather than $r_{1,0} = 0$, driving ending on-hand inventory of component $0$ in Equation (6) (`main.tex:239`) to $-1 < 0$ (`Papers.arxiv_2201_05868.errata_eq4_downstream_index_negative_inventory`). Using the upstream-component index $a_{j,i} \ne 0$ as in Algorithm 1 (`prodQtyVec`) guarantees non-negative ending on-hand inventories $I_{t,k} \ge 0$ for all items and periods (`Papers.arxiv_2201_05868.simRun_inv_nonneg_of_pos`).

### 2. Sign Omission in $\partial r_t / \partial I_t^{\mathrm{need}}$ in Algorithm 3 (`main.tex:548`, ) and Pipeline Arrival Accumulation under Crossing Random Lead Times (`main.tex:409, 414`)

- **Compiled source**:
  1. Section 1 (`main.tex:154`) and Section 5.1.2 (`main.tex:619`) state that the Back-Propagation (BP) procedure (Algorithms 3 and 4) yields the same sample-path gradient $\partial C_T^{\mathrm{sum}} / \partial S$ as Infinitesimal Perturbation Analysis (IPA, Algorithm 2). For $r_{t,i} = \min(I_{t,i}^0 / I_{t,i}^{\mathrm{need}}, 1)$, Algorithm 2 line 15 (`main.tex:486`, ) includes the negative quotient-rule sign on $\partial I_t^{\mathrm{need}} / \partial S$, whereas Algorithm 3 line 8 (`main.tex:548`) records
     $$\frac{\partial r_t}{\partial I_t^{\mathrm{need}}} = \mathrm{diag}\!\left(1_{\{I_t^0 / I_t^{\mathrm{need}} < 1\}}\right) \mathrm{diag}\!\left(\frac{1}{I_t^{\mathrm{need}}}\right) \mathrm{diag}\!\left(\frac{I_t^0}{I_t^{\mathrm{need}}}\right)$$
     without the leading minus sign, and Algorithm 4 lines 14–15 (`main.tex:579-580`) add this term with a positive sign into $\partial C_T^{\mathrm{sum}} / \partial O'_t$.
  2. Under stochastic integer lead times $l_{t,i} \ge 1$ (`main.tex:167, 219, 992`), Algorithm 1 lines 10 and 14 (`main.tex:409, 414`) write assignment $P_{t + l_{t,i}, i} \leftarrow O_{t,i}$ (resp. $M_{t,i}$) rather than additive accumulation when two orders from distinct periods $u_1 \ne u_2$ arrive in the same period $u_1 + l_{u_1, i} = u_2 + l_{u_2, i}$.
- **Counterexample and formalization**:
  1. On the 2-item acyclic BOM `twoStageBom` ($0 \to 1$, $a_{0,1} = 1$) with unit deterministic lead times over $T = 2$ periods at the interior non-degenerate point $S = (5, 4)$, both the Fréchet gradient of $C_2^{\mathrm{sum}}$ and Algorithm 2 (`ipaGradient`) vanish, whereas literal unsigned Algorithm 3 + Algorithm 4 (`bpGradientLiteral`) returns $(0, -4/5) \ne (0, 0)$ (`Papers.arxiv_2201_05868.errata_alg3_unsigned_need_deriv_wrong_gradient`). Restoring the minus sign in $\partial r_t / \partial I_t^{\mathrm{need}}$ (`diagFillDerivINeed`, `bpGradient`) yields exact equality `bpGradient = ipaGradient` across all simulation trajectories (`Papers.arxiv_2201_05868.bpGradient_eq_ipaGradient`).
  2. When random lead times cross ($l_{1,0} = 2$ and $l_{2,0} = 1$, both arriving at $t = 3$), literal overwrite assignment (`overwriteArrivals`) loses the $u = 1$ arrival and violates the Appendix on-order conservation equation (`main.tex:1021`, ) at $t = 4$ (`Papers.arxiv_2201_05868.errata_crossing_leadTimes_overwrite_violates_onOrderQty`), whereas additive arrival accumulation (`tensorizedSimStep`) preserves exact accounting conservation for all lead-time sequences (`Papers.arxiv_2201_05868.simRun_ip_eq_inventoryPositionAccounting`) and agrees with overwrite assignment whenever arrivals do not collide (`NonCrossingLeadTimes`).

### 3. BOM Layer-Depth Factor $n_l$ and Sublinear-Edge Regime in Theorems 1, 2, and 3 (`main.tex:432-435, 504-507, 614-617`)

- **Compiled source**: Theorems 1, 2, and 3 (`main.tex:432-435`, ; `main.tex:504-507`, ; `main.tex:614-617`, ) state that for a general $n$-item inventory system over $T$ periods:
  - Algorithm 1 and the BP algorithm (Algorithms 3–4) have dense complexity $\mathrm{O}(T n^2)$, sparse complexity $\mathrm{O}(T \rho n^2)$, and complexity $\mathrm{O}(T n)$ when Equation (7) ($n \rho \sim \text{constant}$) holds;
  - Algorithm 2 (IPA) has dense complexity $\mathrm{O}(T n^3)$, sparse complexity $\mathrm{O}(T \rho n^3)$, and complexity $\mathrm{O}(T n^2)$ when Equation (7) holds.
  In Section 4.3 (`main.tex:429`), the derivation treats the inner replenishment-order loop (`for l = 1 to n_l - 1`, `main.tex:402-405`, and similarly `for k = 1 to n_l - 1` in `main.tex:471-474, 538-539, 584-590`) as executing once per period rather than $n_l - 1$ times, and the intermediate bounds $\mathrm{O}(T \rho n^2)$ and $\mathrm{O}(T \rho n^3)$ omit the baseline per-period $\Theta(n)$ vector work (resp. $\Theta(n^2)$ diagonal/matrix work) when $\rho = o(1/n)$.
- **Counterexample and formalization**:
  1. On the $n$-stage serial BOM `serialBom n` (`main.tex:280`), Equation (7) holds with $n \rho = 1$, while $n_l = n$ causes the inner loop to execute $n - 1$ times per period, giving $\Theta(T n^3)$ dense and $\Theta(T n^2)$ sparse operations for Algorithms 1 and 3–4, and $\Theta(T n^4)$ dense and $\Theta(T n^3)$ sparse operations for Algorithm 2 (`Papers.arxiv_2201_05868.errata_theorems123_unbounded_layers`).
  2. On the bounded-depth single-edge BOM `singleEdgeBom n` ($n_l = 2$, $m = 1$, $\rho = 1 / (n(n-1))$), $T \rho n^2 = \Theta(T)$ and $T \rho n^3 = \Theta(T n)$ while sparse simulation/BP perform $\Theta(T n)$ operations and sparse IPA performs $\Theta(T n^2)$ operations (`Papers.arxiv_2201_05868.errata_theorems123_sublinear_edges`).
  3. `Complexity.lean` proves both the unrestricted general-depth bounds incorporating $n_l$ and baseline vector terms (`theorem1_general_dense`, `theorem1_general_sparse`, `theorem2_general_dense`, `theorem2_general_sparse`, `theorem3_general_dense`, `theorem3_general_sparse`) and the exact bounds of Theorems 1, 2, and 3 under bounded BOM depth $n_l \le L$ (and $n \rho \ge c > 0$ for the pure $\rho$-form bounds; `theorem1_dense`, `theorem1_sparse`, `theorem1_sparse_const_degree`, `theorem2_dense`, `theorem2_sparse`, `theorem2_sparse_const_degree`, `theorem3_dense`, `theorem3_sparse`, `theorem3_sparse_const_degree`).

## Source & Attribution

- **Title**: *Large-Scale Inventory Optimization: A Recurrent-Neural-Networks-Inspired Simulation Approach*
- **Author(s)**: Tan Wan, L. Jeff Hong (Tan Wang and L. Jeff Hong in `main.tex`)
- **Copyright**: Copyright © 2022 Tan Wan, L. Jeff Hong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.05868 (`arXiv:2201.05868v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Exact formalized scope**: Covers all mathematical constructions, algorithms (Algorithms 1–4), theorems (Theorems 1–3, Remark 2), Section 2.1/3/4/5 derivations, Appendix accounting proof (`eq.IPti-recursive`), and Section 5.2 $L_1$-regularized SSGD, FISTA soft-thresholding, and two-stage re-optimization results in `main.tex` (`arXiv:2201.05868v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatic pillars.
- **Computational benchmarks excluded**: Empirical wall-clock timing runs and Python/TensorFlow GPU tables in Section 6 (`sec:exp`, Tables 1–10 and Figures 6–8) are empirical benchmarks rather than mathematical theorems; the mathematical Kodak/modified supply-chain structures and optimization claims are formalized via the general BOM, gradient, complexity, and two-stage improvement theorems.
- **Statement discrepancies**: Three minor statement/pseudocode discrepancies documented in `## Formalization Notes` are backed by compiling counterexamples in `ErrataCounterexamples.lean`, with amended forms proved alongside the unrestricted bounds.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2201_05868.lean`](Papers/arxiv_2201_05868/) | Top-level re-export umbrella for `Papers.arxiv_2201_05868` |
| [`Defs.lean`](Papers/arxiv_2201_05868/Defs.lean) | BOM matrix, item categories, density $\rho$, average in-degree $\langle k \rangle$, layer count $n_l$, Algorithm 1 (`tensorizedSimRun`), and Appendix definitions |
| [`GradientDefs.lean`](Papers/arxiv_2201_05868/GradientDefs.lean) | Algorithm 2 (`ipaRun`, `ipaGradient`) and Algorithms 3–4 (`bpPart1`, `bpPart2`, `bpGradient`, literal `bpGradientLiteral`) |
| [`SimulationModel.lean`](Papers/arxiv_2201_05868/SimulationModel.lean) | Walk/nilpotency bounds, `iterOrderVec` fixed-point convergence & uniqueness, non-negativity (`0 ≤ I_t`), complementarity, and Appendix identity (`simRun_ip_eq_inventoryPositionAccounting`) |
| [`GradientIPA.lean`](Papers/arxiv_2201_05868/GradientIPA.lean) | Sample-path `HasFDerivAt`/`HasGradientAt` correctness of Algorithm 2 (`hasGradientAt_cumulativeCost_ipaGradient`) and Glasserman unbiasedness (`hasGradientAt_expectedCumulativeCost_ipa`) |
| [`GradientBP.lean`](Papers/arxiv_2201_05868/GradientBP.lean) | Adjoint telescoping proof of `bpGradient_eq_ipaGradient` (`alg:bp-part1`, `alg:bp-part2`, `alg:IPA`) |
| [`Complexity.lean`](Papers/arxiv_2201_05868/Complexity.lean) | Loop-summed dense/sparse operation counts, general-depth bounds, and Theorems 1–3 & Remark 2 (`Asymptotics.IsBigO` / `IsTheta`) |
| [`Optimization.lean`](Papers/arxiv_2201_05868/Optimization.lean) | RNN unfolding & SAA gradient, $L_1$ SSGD (`TauCeti.subdifferential`), FISTA equivalence (`EuclideanSpace.softThreshold`), two-stage sparsity & improvement, and multi-echelon BOM joint non-vacuity |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2201_05868/ErrataCounterexamples.lean) | Genuine-carrier counterexamples for Eq. (4) subscripting, Algorithm 3 sign omission, crossing random lead times, and Theorems 1–3 depth/density hypotheses |
