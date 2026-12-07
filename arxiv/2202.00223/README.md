# Characterizing Oscillations in Heterogeneous Populations of Coordinators and Anticoordinators (`arXiv:2202.00223`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Pouria Ramazi and Mohammad Hossein Roohi, *"Characterizing Oscillations in Heterogeneous Populations of Coordinators and Anticoordinators"*, `arXiv:2202.00223v2` (`arXiv:2202.00223`).

All definitions, constructions, lemmas, propositions, theorems, corollaries, and explicit 42-agent benchmark analyses in the compiled preprint (`main.tex`, lines 1–2466) are verified unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero open conjectures.

## Formalization Notes

The notes below record mathematical statement discrepancies and boundary edge cases identified during the Lean 4 formalization of Pouria Ramazi and Mohammad Hossein Roohi, *"Characterizing Oscillations in Heterogeneous Populations of Coordinators and Anticoordinators"*, `arXiv:2202.00223v2` (`main.tex`). Every discrepancy listed below is backed by a compiling counterexample on genuine domain objects (`PayoffMatrix`, `Population`, `State`) satisfying all standing assumptions of the paper, together with the verified sharp theorem.

---

### 1. Section 2 (`main.tex` lines 244–245): In-Range Temper Reduction for $\sigma_j = 0, \gamma_j > 0$

#### Source statement
After deriving the coordinator ($\sigma_j > 0$, $\tau^j \in [0, n - 1]$) and anticoordinator ($\sigma_j < 0$, $\tau^j \in [0, n - 1]$) threshold rules, Section 2 (`main.tex` lines 244–245) asserts:

> *"For the case when $\tau^j \not\in [0,n-1]$ or $\sigma_j = 0$, update rule (1) is equivalent to one of the above two cases. So we assume that every agent in the population has some temper $\tau^j\in[0,n-1]$ and is either a coordinator or an anticoordinator."*

#### Note
When $\sigma_j = 0$ and $\gamma_j > 0$ (e.g., $a_j = b_j = 0$, $c_j = d_j = 1$), the condition $\sigma_j A_j \ge \gamma_j(n-1)$ simplifies to $0 \ge \gamma_j(n-1) > 0$, so the agent plays $\mathtt{B}$ unconditionally for every opponent count $A_j \in \{0, \dots, n - 1\}$. In any population of size $n \ge 2$, every coordinator with in-range temper $\tau \in [0, n - 1]$ plays $\mathtt{A}$ when $A_j = n - 1$, and every anticoordinator with $\tau \in [0, n - 1]$ plays $\mathtt{A}$ when $A_j = 0$. Hence an unconditional $\mathtt{B}$-player requires an out-of-range temper (such as coordinator $\tau = n$ or anticoordinator $\tau = -1$) and cannot be represented inside $[0, n - 1]$. (By contrast, $\sigma_j = 0, \gamma_j \le 0$ unconditionally plays $\mathtt{A}$, which is realized by $\tau = 0 \in [0, n - 1]$, and out-of-range $\sigma_j \neq 0$ tempers clamp cleanly to $\{0, n - 1\}$ except for $\sigma_j > 0, \tau^j > n - 1$ or $\sigma_j < 0, \tau^j < 0$, which again unconditionally play $\mathtt{B}$.)

#### Lean verification
* Counterexamples: `no_in_range_temper_always_B`, `PayoffMatrix.not_payoffB_le_payoffA_of_sigma_zero_of_gamma_pos` (`PayoffBridge.lean`), and `exists_payoffMatrix_sigma_zero_no_in_range_temper` (`ExamplesStabilitySync.lean`).
* Sharp clamping lemmas for the representable cases: `PayoffMatrix.payoffB_le_payoffA_of_sigma_zero_of_gamma_nonpos`, `PayoffMatrix.bestResponse_clamp_zero_of_sigma_pos_of_temper_neg`, `PayoffMatrix.bestResponse_clamp_top_of_sigma_neg_of_temper_gt`, `PayoffMatrix.bestResponse_of_sigma_pos_of_temper_gt`, and `PayoffMatrix.bestResponse_of_sigma_neg_of_temper_neg` (`PayoffBridge.lean`).

---

### 2. Section 4.3, Lemma 5 (`main.tex` line 919): Benchmark Type Index `benchB` vs. `benchC`

#### Source statement
In the statement of Lemma 5 (`main.tex` lines 911–921), assuming $\mathbf{x}(0) \in \mathcal{I}_{\zeta,\delta}$ and $x^{\mathtt{a}}(t) \ge \zeta$ for $t \in \{0, \dots, T\}$, the second displayed conclusion (Equation (20), line 919) writes:
$$x^{\mathtt{b}}(t) \leq \eta' \qquad \forall t \in \{0, \dots, T\}.$$

#### Note
Here $x^{\mathtt{b}}$ (`\o`, `benchB`) is an anticoordinating type index, whereas $\eta'$ (`\ss`, `etaCoordBench`) is a coordinating type benchmark. Along the Section 3 Table 1 periodic trajectory `tab1PeriodicTraj` starting in $\mathcal{I}_{1,1} = \mathcal{I}_{1,5,3,1}$ on `examplePop` (where $\eta' = 3$), $x^{\mathtt{a}}(t) \ge 1$ holds at all $t \ge 0$, yet at $t = 13$ (`tab1State 13 = (4, 0, 0, 1 | 0, 0, 0, 0, 3)`) we have $x_i(13) = 0$ for all $i \in \{2, 3\}$ and $x_4(13) = 1 > 0$, giving $x^{\mathtt{b}}(13) = b + 1 = 5 > 3 = \eta'$. The proof of Lemma 5 (`main.tex` lines 939–951) and Lemma 8 show that the intended index is the coordinating benchmark $x^{\mathtt{c}}(t) \le \eta'$ (`\oo`, `benchC`).

#### Lean verification
* Counterexample: `tab1PeriodicTraj_benchB_at_13` and `not_lem90_literal_benchB` (`ExamplesInvariantSets.lean`).
* Amended theorem: `lem90` (`InvariantBenchmarks.lean`), concluding `benchC (traj t) ≤ etaCoordBench P ζ δ`.

---

### 3. Section 5 (`main.tex` lines 1397, 1485): Omission of $(\zeta, \delta) = (0, 0)$ in $\Delta(0)$ and $\Psi$

#### Source statement
For the 42-agent population in Example 1, Section 5 states at line 1397:
> *"If we set $\zeta = p = 0$, we obtain $\Delta(0) = \{3, 5\}$."*
and at line 1485:
> *"Hence, $\Psi = \{(1,1), (0,3), (0,5)\}$..."*

#### Note
Under the paper's general definition $\tau'_0 = -2$ (`main.tex` line 627) and $\Delta(\zeta) = \{ \delta \in \{0, \dots, b'\} \mid \tau'_\delta + 1 \le \sum_{k=1}^\zeta n_k + \sum_{k=1}^\delta n'_k \le \tau_\zeta + 1 \}$ (Section 4.2, `main.tex` lines 621–625), at $\zeta = 0, \delta = 0$ we have $-2 + 1 = -1 \le 0 \le 42 + 1 = 43$, so $0 \in \Delta(0)$ and $\Delta(0) = \{0, 3, 5\}$. Furthermore, activating from $\mathbf{y}^{0,0} = \mathbf{0}$ yields $\overleftarrow{\mathbf{c}}(\overleftarrow{\mathbf{a}}(\mathbf{y}^{0,0})) = (4,3,1,3 \mid 15,1,10,2,3)$ with total $\mathtt{A}$-count $42 \in (18, 43]$, so $(0, 0) \in \Psi$ (Equation (5)) as well. Computing its derived benchmarks gives $\eta = 5$, $\eta' = 6$, and $\zeta' = 5$. In $\mathcal{I}_{0,0} = \mathcal{I}_{0,5,6,5}$, all five coordinator types are $\mathtt{A}$-fixed ($\zeta' = 5$, $\eta' = b' + 1 = 6$, contributing $\sum_{k=1}^5 n'_k = 31$) while all four anticoordinator types are wandering ($p = 0, q = 5$), so Condition ($\mathfrak{L}$) at $i = 1$ requires $31 + \sum_{k=1}^4 x_k \le \lfloor \tau_1 \rfloor + 1 = 19$, which is impossible for $x_k \ge 0$. Hence $\mathcal{I}_{0,0} = \emptyset$ (vacuously positively invariant). Thus the complete set of acceptable pairs is $\Psi = \{(0, 0), (1, 1), (0, 3), (0, 5)\}$.

#### Lean verification
* Verified in `DeltaSet_examplePop_0`, `benchmarks_examplePop_0_0`, and `PsiSet_examplePop_eq` (`ExamplesInvariantSets.lean`).

---

### 4. Section 6, Proposition 1 & Theorem 2 (`main.tex` lines 1879–1924, 2224–2245)

Three distinct boundary discrepancies affect the literal source statements of Proposition 1 and Theorem 2 under all standing assumptions ($b, b' \ge 2$, strict temper-floor ordering $\lfloor \tau_1 \rfloor > \dots > \lfloor \tau_b \rfloor$, $(\zeta, \eta, \eta', \zeta') = (p, q, q', p') \in \Omega$, $p + p' \ge 1$, $q + q' \le b + b' + 1$, and positive invariance of $\mathcal{I}_{p,q,q',p'}$). Each is refuted independently by a compiling finite-population counterexample in `StabilityErrata.lean`.

#### 4a. Boundary reset $w^{\mathtt{B}}(\mathbf{z}) = q$ at $z_{\mathcal{W}} = n_{\mathcal{W}}$ (sufficiency fails)
At `main.tex` line 1827, $w^{\mathtt{B}}(\mathbf{z})$ is defined to equal $q$ whenever $z_{\mathcal{W}} = n_{\mathcal{W}}$ (all wandering anticoordinators play $\mathtt{A}$). When $z_{\mathcal{W}} = n_{\mathcal{W}}$ and $\mathcal{R}(\mathbf{z})$ is nonempty, resetting $w^{\mathtt{B}}(\mathbf{z}) = q$ makes $[w^{\mathtt{B}}(\mathbf{z}), q) = [q, q) = \emptyset$, so Condition (3) of Proposition 1 and Condition (2) of Theorem 2 hold vacuously even when an index $i \in \mathcal{R}(\mathbf{z})$ lies at or above the uniform index $w^{\mathtt{B}}_{\mathrm{unif}}(\mathbf{z}) = \min\{i \in (p, q) \mid z_i > 0,\ A(\mathbf{z}) > \tau_i\}$. Adding a $\mathtt{B}$-fixed agent can then trigger a wandering anticoordinator (of type $w^{\mathtt{B}}_{\mathrm{unif}}(\mathbf{z})$) to switch to $\mathtt{B}$, destabilizing $\mathcal{I}_{p,q,q',p'}$.
* **Counterexample (`StabilityErrata.lean`)**: `wBCounterPop` ($b=2, b'=2$, $n_1, n_2 = 1, 1$, $n'_1, n'_2 = 4, 2$, $\tau_1, \tau_2 = 9/2, 1$, $\tau'_1, \tau'_2 = 1, 7$), $\mathcal{I}_{0,2,2,1} = \{\mathtt{wBCounterState}\}$ ($z_1, z_2 = 1, 0$, $z'_1, z'_2 = 4, 0$) with $z_{\mathcal{W}} = n_{\mathcal{W}} = 1$, $1 \in \mathcal{R}(\mathbf{z})$, $w^{\mathtt{B}}_{\mathrm{unif}}(\mathbf{z}) = 1 < 2 = w^{\mathtt{B}}(\mathbf{z})$, where adding a $\mathtt{B}$-fixed type-$2$ agent triggers a wandering type-$1$ anticoordinator to switch to $\mathtt{B}$; this satisfies `ThStabilitySourceCond` and `CorStabilitySourceCond` while violating stability (`not_th_stability_source_wB`, `not_th_stability_source_stmt`, `not_cor_stability_source_stmt`).

#### 4b. Boundary reset $v^{\mathtt{A}}(\mathbf{z}) = p$ at $z_{\mathcal{W}} = 0$ (sufficiency fails)
Dually, `main.tex` line 1876 sets $v^{\mathtt{A}}(\mathbf{z}) = p$ when $z_{\mathcal{W}} = 0$ (all wandering anticoordinators play $\mathtt{B}$). This makes $(p, v^{\mathtt{A}}(\mathbf{z})] = (p, p] = \emptyset$, masking indices $i \in \mathcal{L}(\mathbf{z})$ satisfying $i \le v^{\mathtt{A}}_{\mathrm{unif}}(\mathbf{z}) = \max\{i \in (p, q) \mid z_i < n_i,\ A(\mathbf{z}) \le \tau_i + 1\}$.
* **Counterexample (`StabilityErrata.lean`)**: `vACounterPop` ($b=2, b'=2$, $n_1, n_2 = 1, 1$, $n'_1, n'_2 = 2, 4$, $\tau_1, \tau_2 = 6, 5/2$, $\tau'_1, \tau'_2 = 0, 6$), $\mathcal{I}_{1,3,2,1} = \{\mathtt{vACounterState}\}$ ($z_1, z_2 = 1, 0$, $z'_1, z'_2 = 2, 0$) with $z_{\mathcal{W}} = 0$, $2 \in \mathcal{L}(\mathbf{z})$, $v^{\mathtt{A}}(\mathbf{z}) = 1 < 2 = v^{\mathtt{A}}_{\mathrm{unif}}(\mathbf{z})$, satisfying `ThStabilitySourceCond` and `CorStabilitySourceCond` while violating stability (`not_th_stability_source_vA`).

#### 4c. Necessity failure of $\lceil \tau'_{p'} \rceil + 2 \le A(\mathbf{z})$ in Condition (4) of Proposition 1 and Theorem 2
When $p = 0$, $p' = 1$, $q = b + 1$, $n'_1 = 1$, $A(\mathbf{z}) = 1$, and $\mathcal{L}(\mathbf{z}) = \emptyset$, the sole $\mathtt{A}$-player in the population is the single fixed type-$1$ coordinator (with $\tau'_1 = 0$, so $\lceil \tau'_1 \rceil + 2 = 2 > 1 = A(\mathbf{z})$). Perturbing that coordinator from $\mathtt{A}$ to $\mathtt{B}$ reaches $A(\mathbf{x}(0)) = 0$; no second $\mathtt{A}$-player exists to switch to $\mathtt{B}$, and because $\mathcal{L}(\mathbf{z}) = \emptyset$ and all remaining agents see $A = 0$, the next step moves at distance $\le 1$ from $\mathcal{I}$. Hence $\mathcal{I}_{0,b+1,q',1}$ can be Lyapunov stable even though $\lceil \tau'_{p'} \rceil + 2 \le A(\mathbf{z})$ fails.
* **Counterexample (`StabilityErrata.lean`)**: `cond4CounterPop` ($b=2, b'=3$, $n_1, n_2 = 1, 1$, $n'_1, n'_2, n'_3 = 1, 3, 3$, $\tau_1, \tau_2 = 3, 2$, $\tau'_1, \tau'_2, \tau'_3 = 0, 2, 8$) on $\mathcal{I}_{0,3,3,1}$ containing `cond4CounterState` ($z_1, z_2 = 0, 0$, $z'_1, z'_2, z'_3 = 1, 0, 0$) (`isStable_cond4CounterPop`, `not_th_stability_source_cond4`).

#### Adjusted formulation
Replacing `wB` and `vA` by `wBUniform` and `vAUniform` in Conditions (3) and (4) of Proposition 1 (and Condition (2) of Theorem 2), and adjoining the boundary disjunct $p = 0 \land p' = 1 \land q = b + 1 \land n'_1 = 1 \land A(\mathbf{z}) = 1 \land \mathcal{L}(\mathbf{z}) = \emptyset$ to the coordinator lower bound $\lceil \tau'_{p'} \rceil + 2 \le A(\mathbf{z})$, yields exact necessary and sufficient characterizations (`th_stability` and `cor_stability` in `Stability.lean`).

---

### 5. Section 7 (`main.tex` lines 2272–2289): Instability of $\mathcal{I}_{0,2,5,3}$ and Minor Index Slips

#### Source statement
Evaluating Theorem 2 on the second invariant set $\mathcal{I}_{0,2,5,3} = \{\mathbf{z}^1, \mathbf{z}^2, \mathbf{z}^3, \mathbf{z}^4\}$ (the 4 states of Table 2), Section 7 states (`main.tex` lines 2280–2288):
> *"Similarly, the only state that results in a nonempty $\mathcal{R}$ is $\mathbf{z}^3 = (3,0,0,0,0,1,10,2,3)$, yielding $w^{\mathtt{B}}(\mathbf{z}^3) = \min\emptyset = 2$. Hence, $\mathcal{L}(\mathbf{z})\cap(0,0] = \mathcal{R}(\mathbf{z})\cap[2,2) = \emptyset$ for all $\mathbf{z} \in \mathcal{I}_{0,2,5,3}$, implying the stability of $\mathcal{I}_{0,2,5,3}$."*

#### Note
1. **$\mathcal{I}_{0,2,5,3}$ is actually unstable (`main.tex` lines 2280–2288)**:
   - At $\mathbf{z}^3 = \mathrm{tab2State2} = (3,0,0,0 \mid 0,1,10,2,3)$, we have $A(\mathbf{z}^3) = 19 > 18 = \tau_1$ and $z^3_1 = 3 > 0$, so $1$ belongs to the defining set $\{i \in (0, 2) \mid z^3_i > 0 \land \tau_i < A(\mathbf{z}^3)\}$. Thus $w^{\mathtt{B}}(\mathbf{z}^3) = w^{\mathtt{B}}_{\mathrm{unif}}(\mathbf{z}^3) = 1$ (not $\min\emptyset = 2$), and since $\mathcal{R}(\mathbf{z}^3) = \{1\}$, the intersection $\mathcal{R}(\mathbf{z}^3) \cap [w^{\mathtt{B}}(\mathbf{z}^3), 2) = \{1\} \neq \emptyset$.
   - Moreover, $\mathbf{z}^4 = \mathrm{tab2State3} = (3,0,0,0 \mid 0,0,10,2,3)$ also has $\mathcal{R}(\mathbf{z}^4) = \{1\} \neq \emptyset$ (whereas $w^{\mathtt{B}}(\mathbf{z}^4) = 2$ since $A(\mathbf{z}^4) = 18 \not> \tau_1$).
   - Consequently, Theorem 2 predicts instability rather than stability, confirmed directly by perturbing $\mathbf{z}^3$ by $+1$ in coordinator type $5$: starting from $\mathbf{x}(0) = (3,0,0,0 \mid 1,1,10,2,3)$ (`distToSet = 1`, $A(\mathbf{x}(0)) = 20$), activating a type-$1$ $\mathtt{A}$-playing anticoordinator ($A_1 = 19 > 18 = \tau_1$) produces $\mathbf{x}(1) = (2,0,0,0 \mid 1,1,10,2,3)$, which has distance `2` from $\mathcal{I}_{0,2,5,3}$.
2. **Minor prose index notes in Section 7 (`main.tex` lines 2259, 2261)**:
   - At line 2259, the transition $(3,0,0,1 \mid 0,0,0,0,3) \to (3,0,0,2 \mid 0,0,0,0,3)$ increases $x_4$ from $1$ to $2$, so the active agent is a type-$4$ **$\mathtt{B}$-playing** anticoordinator rather than an $\mathtt{A}$-playing anticoordinator.
   - At line 2261, Theorem 2 applies to states $\mathbf{z} \in \mathcal{I}_{1,5,3,1}$, whereas $\mathbf{x}(0) = (3,0,0,1 \mid 0,0,0,0,3) \notin \mathcal{I}_{1,5,3,1}$; the valid in-set witness is the adjacent state $\mathbf{z} = (4,0,0,1 \mid 0,0,0,0,3) \in \mathcal{I}_{1,5,3,1}$, which likewise has $\mathcal{L}(\mathbf{z}) = \{4\}$ and $v^{\mathtt{A}}(\mathbf{z}) = 4$.

#### Lean verification
* `tab2_RSet_and_wB`, `sec7Tab2Perturbed0_dist`, `isStep_sec7Tab2Perturbed0_sec7Tab2Perturbed1`, `sec7Tab2Perturbed1_dist`, `not_isStable_examplePop_0_2_5_3`, `sec7NeighborState_mem`, and `sec7NeighborState_LSet_vA` (`ExamplesStabilitySync.lean`).

---

### 6. Section 8 (`main.tex` lines 2317, 2360): Synchronous vs. Asynchronous Equilibria & $A = 0$ Basin

#### Source statement
At `main.tex` line 2317, Section 8 asserts:
> *"The equilibria of the synchronous and asynchronous dynamics are the same since both require every individual to be satisfied with their strategies."*
and at line 2360, lists the attraction basin of $\mathcal{C}_1 = \{9, 10\}$ under $A(t+1) = F(A(t))$ on `examplePop` as $\Phi_1 = \{1, \dots, 4, 8, \dots, 13\}$.

#### Note
1. **Evenly split coordinator fixed points under $\bm{\beta}$ (`main.tex` line 2317)**:
   When a coordinator type $j$ satisfies $A(\mathbf{x}) = \lceil \tau'_j \rceil$, every type-$j$ $\mathtt{A}$-player sees $A(\mathbf{x}) - 1 < \tau'_j$ (hence switches to $\mathtt{B}$) while every type-$j$ $\mathtt{B}$-player sees $A(\mathbf{x}) \ge \tau'_j$ (hence switches to $\mathtt{A}$). Thus $\beta'_j(\mathbf{x}) = n'_j - x'_j$. Whenever $n'_j = 2k$ is even and $x'_j = k$ splits half-and-half, all type-$j$ agents switch simultaneously in opposite directions, leaving the aggregate state $\mathbf{x}$ fixed ($\bm{\beta}(\mathbf{x}) = \mathbf{x}$) even though $\mathbf{x}$ is not an asynchronous equilibrium. In fact, `examplePop` itself exhibits two such spurious synchronous fixed points: `(4,2,0,0 | 0,0,0,1,3)` ($A = 10$, type-$2$ coordinators split $1$–$1$) and `(4,0,0,0 | 0,0,5,2,3)` ($A = 14$, type-$3$ coordinators split $5$–$5$).
2. **Boundary point $A = 0$ in $\Phi_1$ (`main.tex` line 2360)**:
   Under $F(A)$ for `examplePop`, $F(0) = 11$, $F(11) = 9$, and $9 \leftrightarrow 10$, so $A = 0$ also enters $\mathcal{C}_1 = \{9, 10\}$ (exact basin $\{0, \dots, 4, 8, \dots, 13\}$).

#### Lean verification
* General characterization and minimal counterexample: `isEquilibrium_iff_isSyncEquilibrium_and_ne_ceil`, `isSyncEquilibrium_iff_isEquilibrium_of`, and `syncEquilibrium_not_asyncEquilibrium_counterexample` (`Synchronous.lean`).
* Concrete `examplePop` witness states and complete basin partition: `sec8BetaSpurious0`, `sec8BetaSpurious1`, `examplePop_syncEquilibria_vs_async`, and `syncModTrajA_examplePop_basins` (`ExamplesStabilitySync.lean`).

## Source & Attribution

- **Title**: *Characterizing Oscillations in Heterogeneous Populations of Coordinators and Anticoordinators*
- **Author(s)**: Pouria Ramazi, Mohammad Hossein Roohi
- **Copyright**: Copyright © 2022 Pouria Ramazi, Mohammad Hossein Roohi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.00223 (`arXiv:2202.00223`, formalized version `arXiv:2202.00223v2`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The formalization models a well-mixed population of $n \ge 2$ binary-strategy ($\mathtt{A}/\mathtt{B}$) agents partitioned into $b \ge 1$ anticoordinating types (decreasing tempers $\tau_1 > \dots > \tau_b$) and $b' \ge 1$ coordinating types (increasing tempers $\tau'_1 < \dots < \tau'_{b'}$). Under asynchronous best-response activations, trajectories need not equilibrate and can instead lock into non-trivial positively invariant sets exhibiting perpetual oscillations.

Key results formalized in `namespace Papers.arxiv_2202_00223`:

1. **Population model, payoff-matrix reductions & strategic-form game bridge** (`Model.lean`, `PayoffBridge.lean`):
   - Payoff matrix formulation (`PayoffMatrix`), threshold update rules (`lem_updateRule`, `lem_updateRule2`), positive invariance (`IsPosInvariant`), and minimal positively invariant sets (`IsMinimalPosInvariant`).
   - Exact payoff reduction for $\sigma_j > 0$, $\sigma_j < 0$, and degenerate $\sigma_j = 0$ cases (`PayoffMatrix.bestResponse`, `coordRule`, `antiRule`), plus explicit bisimulation between individual-agent profiles `(AgentId P → Strategy)` (`profileToState`, `profileStep`) and aggregate state transitions (`IsStep`), linked to canonical strategic-form best responses (`GameTheory.IsBestResponse`) and pure Nash equilibria (`GameTheory.IsNashEquilibrium`) via `isEquilibrium_profileToState_iff_isNashEquilibrium`.
2. **Activation sequences & positive invariance** (`Activations.lean`, `InvariantBenchmarks.lean`, `InvariantSets.lean`):
   - Coordinating and anticoordinating sweep operators $\overleftarrow{\mathbf{c}}$, $\overrightarrow{\mathbf{c}}$, $\overleftarrow{\mathbf{a}}$, $\overrightarrow{\mathbf{a}}$, $\overrightarrow{\mathbf{a}}^i$, Lemmas `lem01` and `lem02`, and explicit trajectory realizations (`IsTrajectory`).
   - Acceptable benchmark index set $\Psi$ (`PsiSet`), derived benchmarks $(\zeta, \eta, \eta', \zeta') \in \Omega$, trajectory persistence lemmas (`lem15`, `lem2`, repaired `lem90`, `lem9`, `lem1`, `lem10`, `lem11`, `lem7`, `lem12`, `lem13`, `lem14`), the positive invariance theorem `th1`, and extremal $\mathtt{A}$-player bounds (`cor_exremumNumberOfAPlayers`).
3. **Discrete $L^1$ stability characterization** (`StabilityBase.lean`, `StabilityDefs.lean`, `StabilityBounds.lean`, `Stability.lean`, `StabilityErrata.lean`):
   - Discrete $L^1$ distance (`l1Dist`), set distance (`distToSet`), stability equivalence (`lem_stabilityDefinition`), equality sets $\mathcal{L}(\mathbf{z})$ and $\mathcal{R}(\mathbf{z})$, wandering benchmarks $w^{\mathtt{A}}, w^{\mathtt{B}}, v^{\mathtt{A}}, v^{\mathtt{B}}$ (together with uniform variants `wBUniform`, `vAUniform`), and Stability Lemmas 0–4 (`lem_stability0`, `lem_stability4`, `lem_stability`, `lem_stability2`, `lem_stability3`).
   - Sharp necessary and sufficient stability characterizations (`th_stability`, `cor_stability`), accompanied by compiling counterexamples in `StabilityErrata.lean` establishing exact boundary conditions absent from the literal source statements (`not_th_stability_source_stmt`, `not_cor_stability_source_stmt`).
4. **Synchronous vs. asynchronous dynamics** (`Synchronous.lean`):
   - Synchronous best-response map $\bm{\beta}$ (`syncStep`), exact relationship between synchronous and asynchronous equilibria (`isEquilibrium_iff_isSyncEquilibrium_and_ne_ceil`, `isSyncEquilibrium_iff_isEquilibrium_of`), and the simplified synchronous map $\hat{\bm{\beta}}$ (`syncModStep`) reducing to the 1D recursion $A(t+1) = F(A(t))$ (`eq_synchronousDynamics`).
5. **42-agent flagship example across Sections 3, 5, 7, and 8** (`Examples.lean`, `ExamplesInvariantSets.lean`, `ExamplesStabilitySync.lean`):
   - Complete verification of `examplePop`, the 16-step cyclic trajectory in Table 1 (`tab1PeriodicTraj`), the 4-state minimal positively invariant cycle in Table 2 (`isMinimalPosInvariant_tab2Set`), and the equilibrium `exampleEquil`.
   - Exact characterization `PsiSet examplePop = {(0, 0), (1, 1), (0, 3), (0, 5)}` and the 36-state invariant set `ISetPsi examplePop 1 1`.
   - Stability and instability results of Section 7 (`not_isStable_examplePop_1_5_3_1`, `not_isStable_examplePop_0_2_5_3`, `isStable_examplePop_0_1_6_5`) and full Section 8 attractor/basin classification (`syncModNextA_examplePop`, `syncModTrajA_examplePop_basins`, `syncStep_examplePop_cycles`, `examplePop_syncEquilibria_vs_async`).

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2202_00223` | Umbrella | Re-exports all 14 modules below |
| [`Model.lean`](Papers/arxiv_2202_00223/Model.lean) | Sec. 2, App. | `Strategy`, `PayoffMatrix`, `Population`, `State`, `IsStep`, `IsPosInvariant`, `ISet`, `benchA`–`benchD`, `lem_updateRule`, `lem_updateRule2` |
| [`PayoffBridge.lean`](Papers/arxiv_2202_00223/PayoffBridge.lean) | Sec. 2 | `PayoffMatrix.bestResponse`, `AgentId`, `profileToState`, `profileStep`, `agentUtility`, `isEquilibrium_profileToState_iff_isNashEquilibrium` |
| [`Activations.lean`](Papers/arxiv_2202_00223/Activations.lean) | Sec. 4.1 | `coordRTL`, `coordLTR`, `antiRTL`, `antiLTR`, `antiLTRFrom`, `lem01`, `lem02`, trajectory realizations |
| [`InvariantBenchmarks.lean`](Papers/arxiv_2202_00223/InvariantBenchmarks.lean) | Sec. 4.2–4.3 | `DeltaSet`, `PsiSet`, `ySeed`–`zTilde`, `etaBench`, `etaCoordBench`, `zetaCoordBench`, `ISetPsi`, `lem15`, `lem2`, `lem90`, `lem9` |
| [`InvariantSets.lean`](Papers/arxiv_2202_00223/InvariantSets.lean) | Sec. 4.3–4.4 | `lem1`, `lem10`, `lem11`, `lem7`, `lem12`, `lem13`, `lem14`, `th1`, `cor_exremumNumberOfAPlayers` |
| [`StabilityBase.lean`](Papers/arxiv_2202_00223/StabilityBase.lean) | Sec. 6 | `l1Dist`, `distToSet`, `IsStable`, `lem_stabilityDefinition`, `LSet`, `RSet`, `TauFloorStrictAnti`, `zW`, `nW`, `benchE`, `benchF` |
| [`StabilityDefs.lean`](Papers/arxiv_2202_00223/StabilityDefs.lean) | Sec. 6 | `wBUniform`, `wB`, `wA`, `vB`, `vAUniform`, `vA`, `lem_stability0`, `lem_stability4`, `lem_stability`, `lem_stability2`, `lem_stability3` |
| [`StabilityBounds.lean`](Papers/arxiv_2202_00223/StabilityBounds.lean) | Sec. 6 | Invariance threshold bounds, `LSet_inter_Ioc_wA_eq_empty`, `RSet_inter_Ico_vB_eq_empty`, `th_stability_necessity` |
| [`Stability.lean`](Papers/arxiv_2202_00223/Stability.lean) | Sec. 6 | `th_stability_sufficiency`, sharp `th_stability`, sharp `cor_stability` |
| [`StabilityErrata.lean`](Papers/arxiv_2202_00223/StabilityErrata.lean) | Sec. 6 | `ThStabilitySourceStmt`, `CorStabilitySourceStmt`, `wBCounterPop`, `vACounterPop`, `cond4CounterPop`, negated literal theorems |
| [`Synchronous.lean`](Papers/arxiv_2202_00223/Synchronous.lean) | Sec. 8 | `syncAnti`, `syncCoord`, `syncStep`, `IsSyncEquilibrium`, `isEquilibrium_iff_isSyncEquilibrium_and_ne_ceil`, `syncModStep`, `syncModNextA`, `eq_synchronousDynamics` |
| [`Examples.lean`](Papers/arxiv_2202_00223/Examples.lean) | Sec. 3 | `examplePop`, `tab1State`, `tab1PeriodicTraj`, `tab2State0`–`tab2State3`, `isMinimalPosInvariant_tab2Set`, `exampleEquil` |
| [`ExamplesInvariantSets.lean`](Papers/arxiv_2202_00223/ExamplesInvariantSets.lean) | Sec. 5, 4.3 | `DeltaSet_examplePop_1`, `DeltaSet_examplePop_0`, `benchmarks_examplePop_1_1`, `benchmarks_examplePop_0_0`, `benchmarks_examplePop_0_3`, `benchmarks_examplePop_0_5`, `PsiSet_examplePop_eq`, `not_lem90_literal_benchB` |
| [`ExamplesStabilitySync.lean`](Papers/arxiv_2202_00223/ExamplesStabilitySync.lean) | Sec. 2, 5, 7, 8 | `exists_isMinimalPosInvariant_subset`, `exists_payoffMatrix_sigma_zero_no_in_range_temper`, `not_isStable_examplePop_1_5_3_1`, `not_isStable_examplePop_0_2_5_3`, `isStable_examplePop_0_1_6_5`, `syncModTrajA_examplePop_basins`, `syncStep_examplePop_cycles`, `examplePop_syncEquilibria_vs_async` |

## Formalization Context

Formal verification identified six concrete statement discrepancies and boundary edge cases in `arXiv:2202.00223v2` (in Section 2 payoff reductions, Lemma 5, Section 5 $\Delta(0)/\Psi$, Section 6 Proposition 1 / Theorem 2, Section 7 stability of $\mathcal{I}_{0,2,5,3}$, and Section 8 synchronous vs. asynchronous equilibria). Full details, amended theorem statements, and compiling counterexamples on genuine `Population` instances are documented in `## Formalization Notes`.
