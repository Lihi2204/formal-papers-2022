# Towards Balanced Three-phase Charging: Phase Optimization in Adaptive Charging Networks (`arxiv-2205.10499`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Zixin Ye, Tongxin Li, and Steven H. Low, *Towards Balanced Three-phase Charging: Phase
> Optimization in Adaptive Charging Networks*, 22nd Power Systems Computation Conference (PSCC
> 2022) (`arXiv:2205.10499v1`).

## Formalization Notes

All references below are to `main.tex` (`arXiv:2205.10499v1`).

### 1. Minor Notational and Indexing Slips in Sections IV–V

1. **Row-sum index in $g_{\mathbf{1}}(P)$ (`main.tex`, Section IV-A, line 606)**:
   The aggregated phase power objective for $P \in \mathbb{R}_+^{3 \times T}$ is written as
   $g_{\mathbf{1}}(P) := -\sum_{i=1}^{N} \sum_{j=1}^{T} P_{(i,j)}$, using the EV count $N$
   in place of the $3$ phase rows (formalized with `Fin 3` in `aggPhaseObj`).
2. **Row-dimension symbol in $M(m, T)$ (`main.tex`, Section V-A, line 671)**:
   The $(m, T)$-selection matrix is written $M(m, T) \in \{0, 1\}^{n \times \binom{T}{m}}$,
   using $n$ in place of the discrete time horizon $T$ (formalized with `Fin T` in
   `selectionMatrix`).
3. **Energy-demand and matrix-index slips in Section V-B (`main.tex`, lines 707, 711, 716, 727–732)**:
   - Lines 707, 711, and 729 write $\Delta_T r_{\max} d_i = D_{(i)}$, where $D_{(i)} = [a_i, d_i,
     e_i]$ is the $i$-th row of $D$, rather than the energy demand entry $D_{(i,3)} = e_i$.
   - Line 716 writes *"for all $i \in \mathcal{T}, j \in \mathcal{N}$"* with swapped indices for
     $A_{(i,j)}$ ($i \in \mathcal{N}, j \in \mathcal{T}$).
   - Lines 727, 729, and 732 write $\sum_{i=0}^{N} D_{(i,3)}$ (and transposed $D_{(3,i)}$ in
     line 732) for the $1$-indexed sum $\sum_{i=1}^{N} D_{(i,3)} = \sum_{i=1}^{N} e_i$.

### 2. Inactive-EV Power Assignment in Equation (10)

1. **Exact source location**:
   `main.tex`, Section V-B, lines 716–725 (proof of Theorem 5.1, Eq. (10)):
   > *"denote the column sum of $X$ as $\mathbf{n} := [n_1, n_2, n_3]^{\top} = \sum^{N}_{i = 1}
   > X^{(i)}$; (2) for all $i \in \mathcal{T}, j \in \mathcal{N}$,
   > $$A_{(i, j)} = \begin{cases} \frac{P^*_{(m, j)}}{n_m} & \text{if } X_{(m, i)} = 1 \text{,
   > where } m \in \{1,2,3\}, \\ 0 & \text{otherwise.} \end{cases}$$
   > ... Thus, $A \in \mathcal{C}_{\mathrm{r}}$."*

2. **Mathematical explanation**:
   Membership $A \in \mathcal{C}_{\mathrm{r}}$ (Eq. (3), line 468) requires
   $0 \le A_{(i,j)} \le r_{\max} E_{(i,j)}$, so $A_{(i,j)} = 0$ whenever EV $i$ is not present at
   time step $j$ ($E_{(i,j)} = 0$). Dividing $P^*_{(m,j)}$ equally among all $n_m = \sum_{i=1}^N
   X_{(m,i)}$ EVs assigned to phase $m$ gives $A_{(i,j)} = P^*_{(m,j)} / n_m > 0$ to an absent
   EV $i$ whenever another EV $i'$ on the same phase $m$ is present ($E_{(i',j)} = 1$) and
   $P^*_{(m,j)} > 0$.

3. **Compiling counterexample and adjusted formulation** (`Papers/arxiv_2205_10499/ZeroLaxityOptimality.lean`):
   - `paperEq17Alloc_not_mem_chargerConstraint`: constructs `errataNetEq17 : ChargingNetwork 2 2`
     ($r_{\max} = 1$, $\Delta_T = 1$, $n_r = 1$, $c_1 = c_2 = 10$, EV $0$ with $[1, 1/2, 1]$,
     EV $1$ with $[2, 1/2, 1]$), which satisfies both `IsPaperZeroLaxity` and
     `IsDiscreteZeroLaxity`. With both EVs assigned to phase $0$ and $P = [[1, 1], [0, 0], [0, 0]]$,
     $(X, P)$ is feasible in `(P2)` with $(M, W) = (I_2, r_{\max} E)$, yet `paperEq17Alloc X P 1 0
     = 1 / 2 > 0 = r_max * E_{1,0}`, so `paperEq17Alloc X P ∉ errataNetEq17.chargerConstraint`.
   - `ChargingNetwork.activePhaseAlloc` and `ChargingNetwork.activePhaseAlloc_spec`: repair Eq. (10)
     by dividing $P_{(m,j)}$ across the active EVs on phase $m$ at step $j$
     ($n_{m,j} = \sum_{i=1}^N X_{(m,i)} E_{(i,j)}$) when $X_{(m,i)} = 1$ and $E_{(i,j)} = 1$, and
     setting $A_{(i,j)} = 0$ otherwise, proving $A \in \mathcal{C}_{\mathrm{r}}$, $X A = P$, and
     $(X, A) \in \mathcal{C}_{\mathrm{soc}}$.

### 3. Discrete vs. Continuous Zero-Laxity Boundary in Theorems 5.1 and 5.2

1. **Exact source locations**:
   - `main.tex`, Section V-B, lines 711–713 (Theorem 5.1):
     > *"Suppose $M = I_T$, $W = Er_{\max}$ and $\Delta_T r_{\max} d_i = D_{(i)}$ for any $i \in
     > \mathcal{N}$. The optimal solution $X$ of the optimization (9a)–(9d) satisfies that $X \in
     > \mathcal{X}^*$."*
   - `main.tex`, Section V-B, lines 728–730 (Theorem 5.2):
     > *"Suppose $\Delta_T r_{\max} d_i = D_{(i)}$ for any $i \in \mathcal{N}$. If $p^*_1 \Delta_T
     > = -\sum^N_{i=0}D_{(i,3)}$, solving the optimization (9a)–(9d) with $M = I_T$, $W =
     > Er_{\max}$ by branch-and-bound attains $p^*_1$."*

2. **Mathematical explanation**:
   By Eq. (1) (lines 439–443), $E_{(i,j)} = 1 \iff a_i \le j \le a_i + d_i$, so
   the number of active discrete time steps $\sum_{j=1}^T E_{(i,j)}$ can strictly exceed $d_i$
   (for instance, $[a_i, d_i, e_i] = [1, 1, 1]$ on $T \ge 2$ gives $E_{(i,1)} = E_{(i,2)} = 1$,
   and $[a_i, d_i, e_i] = [1, 1/3, 1/3]$ gives $E_{(i,1)} = 1 > 1/3 = d_i$). Consequently, the
   literal condition $\Delta_T r_{\max} d_i = e_i$ does **not** imply $\mathcal{C}_{\mathrm{r}} =
   \mathcal{C}_{\mathrm{r}} \cap \mathcal{C}_{\mathrm{d}}$: the relaxation `(P2)` with $(M, W) =
   (I_T, r_{\max} E)$ ignores $\mathcal{C}_{\mathrm{d}}$ and allows an EV to draw up to
   $\Delta_T r_{\max} \sum_{j=1}^T E_{(i,j)} > e_i$ units of energy.

3. **Compiling counterexamples and adjusted formulations** (`Papers/arxiv_2205_10499/ZeroLaxityOptimality.lean`):
   - **Theorem 5.1 counterexample (`counterexampleThm51_not_optimal`)**: on
     `counterexampleNet51 : ChargingNetwork 4 1` ($r_{\max} = 1$, $\Delta_T = 1$, $n_r = 1$,
     $c_1 = c_2 = 1$, EVs $0, 1, 2$ with $[1, 1/3, 1/3]$, EV $3$ with $[1, 0, 0]$),
     `IsPaperZeroLaxity` ($\Delta_T r_{\max} d_i = e_i$) holds for all $i \in \{0, 1, 2, 3\}$.
     Assigning EVs $0, 1$ to phase $0$, EV $2$ to phase $1$, and EV $3$ to phase $2$ gives an
     optimal phase selection $X_{\mathrm{bad}}$ of `(P2)` with $(M, W) = (I_1, r_{\max} E)$
     (attaining $p^*_2 = -1$), yet in `(P1)` EV $3$ has $A_{(3,0)} = 0$ so every feasible $A$ for
     $X_{\mathrm{bad}}$ satisfies $f_{\mathbf{1}}(A) \ge -\sqrt{4/7} > -1$, whereas placing EVs
     $0, 1, 2, 3$ on phases $0, 1, 2, 0$ attains $f_{\mathbf{1}}(A) = -1$, so $X_{\mathrm{bad}}
     \notin \mathcal{X}^*$.
   - **Theorem 5.2 counterexample (`counterexampleThm52_pxaOptVal_ne_optVal`)**: on
     `counterexampleNet52 : ChargingNetwork 1 2` ($r_{\max} = 1$, $\Delta_T = 1$, $n_r = 1$,
     $c_1 = c_2 = 10$, EV $0$ with $[1, 1, 1]$), both `IsPaperZeroLaxity` ($\Delta_T r_{\max} d_0
     = 1 = e_0$) and $p^*_1 \Delta_T = -1 = -e_0$ hold, yet $p^*_2 = -2 \ne -1 = p^*_1$.
   - **Adjusted formulations**: replacing $\Delta_T r_{\max} d_i = e_i$ by the discrete zero-laxity
     condition `ChargingNetwork.IsDiscreteZeroLaxity` ($\Delta_T r_{\max} \sum_{j=1}^T E_{(i,j)}
     \le e_i$) implies $\mathcal{C}_{\mathrm{r}} \subseteq \mathcal{C}_{\mathrm{d}}$
     (`ChargingNetwork.chargerConstraint_subset_demandConstraint`), restores $p^*_2 = p^*_1$
     (`ChargingNetwork.pxaOptVal_P1_eq_optVal`) and $\mathcal{X}^*_{\mathrm{PXA}}(I_T, r_{\max} E)
     = \mathcal{X}^*$ (`ChargingNetwork.pxaOptimalPhaseMatrices_P1_eq_optimalPhaseMatrices`), and
     restores root continuous-relaxation tightness, non-pruning along trajectories to $X^*$, and
     ternary branch-and-bound attainment (`ChargingNetwork.bbRootOptVal_eq_optVal`,
     `ChargingNetwork.bbNodeOptVal_eq_optVal_of_agrees`,
     `ChargingNetwork.iInf_bbLeafOptVal_eq_optVal`).

### 4. Implicit Nonempty-Fleet Assumption in Theorem 3.1

In Section II-A, the EV index set is written $\mathcal{N} := \{1, \ldots, N\}$, implicitly assuming
$N \ge 1$. While existence of optimal solutions (`ChargingNetwork.optimalPairs_nonempty`) holds for
all $N \in \mathbb{N}$, non-uniqueness (`ChargingNetwork.optimalPairs_nontrivial`) requires at least
one EV (`[NeZero N]`), because for $N = 0$ the phase selection set $\mathcal{X}$ and feasible set
are singletons.

## Source & Attribution

- **Title**: *Towards Balanced Three-phase Charging: Phase Optimization in Adaptive Charging Networks*
- **Author(s)**: Zixin Ye, Tongxin Li, Steven H. Low
- **Copyright**: Copyright © 2022 Zixin Ye, Tongxin Li, Steven H. Low (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.10499 (`arXiv:2205.10499v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carrier reuse**: Built directly on canonical `Mathlib` (`Matrix`, `Complex`,
  `Complex.exp`, `Equiv.Perm`, `IsCompact`, `Convex`, `IsMinOn`, `Finset`, `sInf`) and
  `PaperLib` (`ProperCone.secondOrderCone ℂ`) types.
- **Scope**: Formalizes all mathematical models, optimization formulations (`(P1)` and `(P2)`),
  offline PXA and online PXA-MPC state updates, selection-matrix relaxations, zero-laxity
  optimality, and branch-and-bound convergence results in Sections II–V of
  `main.tex` (empirical numerical plots in Section VI are out of
  scope).

## Module Architecture

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_2205_10499.lean` | Public re-export umbrella for `Papers.arxiv_2205_10499`. |
| `Papers/arxiv_2205_10499/ChargingNetworkModel.lean` | ACN parameters `ChargingNetwork`, binary EV presence matrix `presenceMatrix`, phase selection polytope `phaseSelectionSet` (`3^N` cardinality, `S_3` action), charger/demand constraints, Delta-to-Wye phasors `phi1`/`phi2`/`phiStack`, SOCP network constraint bridged to `ProperCone.secondOrderCone ℂ`, Problem `(P1)` (Eqs. (8a)–(8d)), Theorem 3.1 (existence and non-uniqueness), brute-force SOCP decomposition, and `caltechSampleNetwork`. |
| `Papers/arxiv_2205_10499/PhaseRelaxation.lean` | Aggregated phase power objective `aggPhaseObj`, MISOCP phase relaxation `(P2)` (Eqs. (9a)–(9d); `pxaNetworkConstraint`, `pxaFeasiblePairs`, existence and `S_3` non-uniqueness of `(P2)` optima), two-step PXA algorithm (`IsPXAOutcome`), online fixed-`X_old` MISOCP (`pxaFixedOldFeasiblePairs`), and PXA-MPC EV-profile state updates (`mpcEVDemandAt`, `mpcStepDemand`, `mpcDemandTrajectory`, energy conservation). |
| `Papers/arxiv_2205_10499/SelectionMatrices.lean` | Binary `(m, T)`-selection matrices `selectionMatrix`, all-nonempty-subset matrix `allSelectionMatrix` (`M_𝒯`), demand-rate and reduced matrices (`allSelectionRhs`, `tildeSelectionMatrix`, `tildeRelaxationRhs`), feasible-set inclusions `pxaImageSet ⊆ pxaRelaxationP3 ⊆ pxaRelaxationP2 ⊆ pxaRelaxationP1`, and optimal-value inequalities `p₂*(𝒫₁) ≤ p₂*(𝒫₂) ≤ p₂*(𝒫₃) ≤ p₁*`. |
| `Papers/arxiv_2205_10499/ZeroLaxityOptimality.lean` | Discrete zero-laxity condition `IsDiscreteZeroLaxity` (`𝒞_r ⊆ 𝒞_d`), active-phase inverse allocation `activePhaseAlloc`, sharp zero-laxity global optimality (`pxaOptVal_P1_eq_optVal`, `pxaOptimalPhaseMatrices_P1_eq_optimalPhaseMatrices`, repairing Theorem 5.1), ternary branch-and-bound node SOCP relaxations and zero integrality gap (`bbRootOptVal_eq_optVal`, `bbNodeOptVal_eq_optVal_of_agrees`, `iInf_bbLeafOptVal_eq_optVal`, repairing Theorem 5.2), and standing-assumption-compliant formalization notes counterexamples. |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section II-A (Eqs. (1)–(2), lines 432–450): EV profiles `[a_i, d_i, e_i]`, presence matrix `E`, and phase selection polytope `𝒳` | `ChargingNetworkModel.lean` | `ChargingNetwork`, `ChargingNetwork.arrivalTime`, `ChargingNetwork.duration`, `ChargingNetwork.energyDemand`, `ChargingNetwork.presenceMatrix`, `IsPhaseSelection`, `phaseSelectionSet`, `phaseSelectionEquiv`, `ncard_phaseSelectionSet` |
| Section II-B (Eqs. (3)–(7), lines 460–516): charger constraint `𝒞_r`, demand constraint `𝒞_d`, Delta-to-Wye phasor matrices `Φ₁`, `Φ₂`, and SOCP network constraint `𝒞_soc` | `ChargingNetworkModel.lean` | `ChargingNetwork.chargerConstraint`, `ChargingNetwork.demandConstraint`, `phasor30`, `phasorNeg90`, `phasor150`, `phi1`, `phi2`, `phiStack`, `cMaxMatrix`, `ChargingNetwork.networkConstraint`, `ChargingNetwork.mem_networkConstraint_iff_secondOrderCone`, `ChargingNetwork.networkConstraint_permRows` |
| Section II-C (Remark 2.1, Problem `(P1)`, Eqs. (8a)–(8d), lines 518–551): linearly parameterized objectives `f_w`, `f_1`, quick-charge weights, energy price objective, feasible/optimal sets `𝒮`, `𝒮*`, `𝒳*`, `𝒜*`, and optimal value `p₁*` | `ChargingNetworkModel.lean` | `weightedChargingObj`, `chargingObj`, `quickChargeWeights`, `energyPriceObj`, `ChargingNetwork.feasiblePairs`, `ChargingNetwork.feasibleSlice`, `ChargingNetwork.optimalPairs`, `ChargingNetwork.optimalPhaseMatrices`, `ChargingNetwork.optimalChargingMatrices`, `ChargingNetwork.optVal`, `caltechSampleNetwork` |
| Theorem 3.1 (lines 558–562): existence and non-uniqueness of optimal solutions `𝒮*` via Weierstrass extreme value theorem on compact slices `𝒜(X)` and `S_3` row permutations (non-uniqueness uses `[NeZero N]`, i.e., `N ≥ 1`) | `ChargingNetworkModel.lean` | `ChargingNetwork.isCompact_feasibleSlice`, `ChargingNetwork.exists_isMinOn_feasibleSlice`, `ChargingNetwork.optimalPairs_nonempty`, `ChargingNetwork.optimalPairs_permRows`, `ChargingNetwork.optimalPairs_nontrivial` |
| Section III-B (Remark 3.1, lines 567–572): brute-force `SOCP(X)` decomposition over the `3^N` phase assignments in `𝒳` | `ChargingNetworkModel.lean` | `ChargingNetwork.optVal_eq_iInf_slice`, `ncard_phaseSelectionSet` |
| Section IV-A (Problem `(P2)`, Eqs. (9a)–(9d), Algorithm 1, lines 582–628): aggregated phase power objective `g₁(P)`, MISOCP relaxation `(P2)` for general `(M, W)`, existence and `S_3` non-uniqueness of `(P2)` optima, and two-step PXA algorithm | `PhaseRelaxation.lean` | `aggPhaseObj`, `aggPhaseObj_mul`, `ChargingNetwork.pxaNetworkConstraint`, `ChargingNetwork.mem_pxaNetworkConstraint_iff_secondOrderCone`, `ChargingNetwork.pxaFeasiblePairs`, `ChargingNetwork.pxaOptVal`, `ChargingNetwork.pxaOptimalPairs`, `ChargingNetwork.pxaOptimalPairs_nonempty`, `ChargingNetwork.pxaOptimalPairs_nontrivial`, `ChargingNetwork.IsPXAOutcome`, `ChargingNetwork.IsPXAOutcome.feasible`, `ChargingNetwork.exists_isPXAOutcome` |
| Section IV-B (Algorithm 2, lines 631–660): online PXA-MPC subproblem with fixed `X_old` and EV-profile state evolution `D(t)` | `PhaseRelaxation.lean` | `ChargingNetwork.pxaFixedOldFeasiblePairs`, `ChargingNetwork.pxaFixedOldOptimalPairs_nonempty`, `ChargingNetwork.pxaOptVal_le_pxaFixedOldOptVal`, `mpcEVDemandAt`, `mpcStepDemand`, `mpcDemandTrajectory`, `mpcStepDemand_departure_eq`, `mpcStepDemand_nonneg`, `mpc_energy_conservation`, `mpcDemandTrajectory_eq_mpcEVDemandAt` |
| Section V-A (Remark 5.1, lines 668–701): `(m, T)`-selection matrices `M(m, T)`, all-subset matrix `M_𝒯`, demand-rate matrix `V`, `W₃`, reduced matrix `M̃ = [I_T \mid Eᵀ \mid 1]`, `W₂`, feasible-set inclusions `XA(𝒮) ⊆ 𝒫₃ ⊆ 𝒫₂ ⊆ 𝒫₁`, and optimal-value bounds | `SelectionMatrices.lean` | `selectionSubsetEquiv`, `selectionMatrix`, `nonemptySubsetEquiv`, `allSelectionMatrix`, `ChargingNetwork.demandRateMatrix`, `ChargingNetwork.allSelectionRhs`, `ChargingNetwork.tildeSelectionMatrix`, `ChargingNetwork.tildeRelaxationRhs`, `ChargingNetwork.pxaImageSet`, `ChargingNetwork.pxaRelaxationP3`, `ChargingNetwork.pxaRelaxationP2`, `ChargingNetwork.pxaRelaxationP1`, `ChargingNetwork.pxaImageSet_subset_pxaRelaxationP3`, `ChargingNetwork.pxaRelaxationP3_subset_pxaRelaxationP2`, `ChargingNetwork.pxaRelaxationP2_subset_pxaRelaxationP1`, `ChargingNetwork.pxaOptVal_P3_le_optVal`, `ChargingNetwork.pxaOptVal_P1_le_P2`, `ChargingNetwork.pxaOptVal_P2_le_P3` |
| Theorem 5.1 (Eq. (10), lines 711–726): exactness of `(P2)` with `(M, W) = (I_T, r_max E)` and inverse primal reconstruction under zero laxity (see `## Formalization Notes` for the discrete zero-laxity condition `IsDiscreteZeroLaxity` and active-phase allocation) | `ZeroLaxityOptimality.lean` | `ChargingNetwork.IsDiscreteZeroLaxity`, `ChargingNetwork.chargerConstraint_subset_demandConstraint`, `ChargingNetwork.activePhaseAlloc`, `ChargingNetwork.activePhaseAlloc_spec`, `ChargingNetwork.pxaOptVal_P1_eq_optVal`, `ChargingNetwork.activePhaseAlloc_mem_optimalPairs`, `ChargingNetwork.pxaOptimalPhaseMatrices_P1_eq_optimalPhaseMatrices`, `paperEq17Alloc_not_mem_chargerConstraint`, `counterexampleThm51_not_optimal` |
| Theorem 5.2 (lines 728–733): ternary branch-and-bound convergence, zero integrality gap, and non-pruning along optimal trajectories when `p₁* Δ_T = -∑_i e_i` (see `## Formalization Notes` for `IsDiscreteZeroLaxity`) | `ZeroLaxityOptimality.lean` | `continuousPhaseSet`, `ChargingNetwork.bbNodeFeasiblePairs`, `ChargingNetwork.bbNodeOptVal`, `ChargingNetwork.bbNodeOptVal_le_of_refines`, `ChargingNetwork.bbNode_aggPhaseObj_ge_optVal`, `ChargingNetwork.bbNodeOptVal_eq_optVal_of_agrees`, `ChargingNetwork.bbRootOptVal_eq_optVal`, `ChargingNetwork.iInf_bbLeafOptVal_eq_optVal`, `counterexampleThm52_pxaOptVal_ne_optVal` |
