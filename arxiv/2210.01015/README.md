# Robust Set Stability of Logic Dynamical Systems with respect to Uncertain Switching (`arXiv:2210.01015v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Yuqian Guo and Zhitao Li, *"Robust Set Stability of Logic Dynamical Systems with respect to Uncertain Switching"* (`arXiv:2210.01015v1`).

## Formalization Notes

The notes below record two minor mathematical discrepancies found while formalizing Yuqian Guo and Zhitao Li, *"Robust Set Stability of Logic Dynamical Systems with respect to Uncertain Switching"* (`arXiv:2210.01015v1`). Both are formally verified with concrete counterexamples in [Errata.lean](Papers/arxiv_2210_01015/Errata.lean) on the paper's 8-state, 2-mode system from Section 7.1 (Example 1).

---

### 1. Characterization of $\operatorname{Idx}(\mathcal{C}_0)$ in Theorem 3

- **Source location**: `arXiv:2210.01015v1`, Section 5.1, Theorem 3, equation defining $\operatorname{Idx}(\mathcal{C}_0)$.
- **Note**: Theorem 3 characterizes the index set of self-reachable states as
  $$\operatorname{Idx}(\mathcal{C}_0) = \{s \in [1:n] \mid [\mathbf{R}]_{s,s} = 1\},$$
  whereas a state $\boldsymbol{\delta}_n^s$ is self-reachable if and only if $[\mathbf{R}]_{s,s} > 0$ (as stated in Section 3.1 and used in Section 7.1, Example 1, where $\mathcal{C}_0 := \{\boldsymbol{\delta}_8^j \mid [\mathbf{R}]_{j,j} > 0\} = \{\boldsymbol{\delta}_8^3, \boldsymbol{\delta}_8^4, \boldsymbol{\delta}_8^6, \boldsymbol{\delta}_8^7\}$). Because $\mathbf{R} = \sum_{k=1}^n \boldsymbol{\Gamma}^k$ can have positive diagonal entries strictly less than $1$ or greater than $1$, requiring $[\mathbf{R}]_{s,s} = 1$ may omit self-reachable states and make the matrix condition strictly weaker than uniform robust $\mathcal{M}$-stability.
- **Counterexample (`Errata.lean`)**: On the system `example1LDS` ($n = 8$, $m = 2$) with destination set `exampleM` ($\{\boldsymbol{\delta}_8^3, \boldsymbol{\delta}_8^4, \boldsymbol{\delta}_8^6, \boldsymbol{\delta}_8^7, \boldsymbol{\delta}_8^8\}$), the diagonal entries of $\mathbf{R}$ are $0$ on $\{1,2,5,8\}$, $15/16$ on $\{3,4\}$, and $> 1$ on $\{6,7\}$. Hence no state satisfies $[\mathbf{R}]_{s,s} = 1$, so the condition $[\mathbf{R}]_{i,j} = 0$ for all $i \in \operatorname{Idx}(\mathcal{M}^c)$ and all $j$ with $[\mathbf{R}]_{j,j} = 1$ holds (`erratum1_theorem3_unrepaired_holds`), even though `example1LDS` is not uniformly robustly `exampleM`-stable (`example1LDS_not_isUniformlyRobustlyStable`; see `erratum1_theorem3_counterexample`).
- **Formalization**: Replace $[\mathbf{R}]_{s,s} = 1$ with $[\mathbf{R}]_{s,s} > 0$ (`0 < sys.reachMat j j`), formalized and proved as an exact equivalence in `SwitchedLDS.isUniformlyRobustlyStable_iff_reachMat_eq_zero` ([RobustStability.lean](Papers/arxiv_2210_01015/RobustStability.lean)).

---

### 2. Intermediate Trajectory Claim in the Proof of Proposition 7

- **Source location**: `arXiv:2210.01015v1`, Section 7, proof of Proposition 7.
- **Note**: The statement of Proposition 7—that every robustly $\mathcal{M}$-stable LDS is asymptotically $\mathcal{M}$-stable with ratio one—is **true**. However, its proof deduces from robust $\mathcal{M}$-stability ($\forall x_0 \in \Delta_n,\, \forall \sigma \in \mathcal{S},\, \exists T(x_0,\sigma) \in \mathbb{Z}_{\geq 1},\, \forall t > T(x_0,\sigma),\, x(t;x_0,\sigma) \in \mathcal{M}$) that for any $t_1 > T(x_0,\sigma)$,
  $$x_1 := x(t_1; x_0, \sigma) \in I(\mathcal{M}).$$
  Because $T(x_0,\sigma)$ is allowed to depend on the entire future switching sequence $\sigma$, remaining inside $\mathcal{M}$ along one particular tail does not prevent another switching continuation from leaving $\mathcal{M}$, so $x_1$ need not lie in the largest robustly invariant subset $I(\mathcal{M})$.
- **Counterexample (`Errata.lean`)**: On `example1LDS` with destination set `exampleM`, `example1LDS` is robustly `exampleM`-stable (`example1LDS_isRobustlyStable`), and its LRIS is $I(\mathcal{M}) = \{\boldsymbol{\delta}_8^6, \boldsymbol{\delta}_8^7, \boldsymbol{\delta}_8^8\}$ (`example1LDS_lris_eq`). Starting from $x_0 = \boldsymbol{\delta}_8^3$ under the constant switching signal $\sigma(t) \equiv 1$, the trajectory alternates between $\boldsymbol{\delta}_8^4$ and $\boldsymbol{\delta}_8^3$ (`example1LDS_traj_const0`). With $T = 1$, $x(t; x_0, \sigma) \in \mathcal{M}$ for all $t > 1$ (`example1LDS_traj_mem_exampleM`), yet $x(t_1; x_0, \sigma) \notin I(\mathcal{M})$ for every $t_1 > 1$ (`example1LDS_traj_not_mem_lris`; see `erratum2_prop7_proof_step_counterexample`).
- **Formalization**: For any $x_0 \in \Delta_n$, the set $S = \{w \in \Delta_n \mid (x_0 = w \lor x_0 \to^* w) \land \forall z,\, (w = z \lor w \to^* z) \Rightarrow z \in \mathcal{M}\}$ is robustly invariant inside $\mathcal{M}$ (hence $S \subseteq I(\mathcal{M})$), and $S$ is nonempty whenever the system is robustly $\mathcal{M}$-stable because an empty $S$ would yield an infinite chain in $\mathcal{M}^c$, forcing a self-reachable state in $\mathcal{M}^c$ by pigeonhole and contradicting Proposition 2. Thus $x_0$ always has a path to $I(\mathcal{M})$, establishing Proposition 7 via Theorem 6 (`SwitchedLDS.IsRobustlyStable.isAsymptoticallyStableRatioOne` in [LRISAndMainTheorems.lean](Papers/arxiv_2210_01015/LRISAndMainTheorems.lean)).

## Source & Attribution

- **Title**: *Robust Set Stability of Logic Dynamical Systems with respect to Uncertain Switching*
- **Author(s)**: Yuqian Guo, Zhitao Li
- **Copyright**: Copyright © 2022 Yuqian Guo, Zhitao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.01015 (`arXiv:2210.01015v1`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every** theorem, proposition, lemma, corollary, and illustrative example in the compiled text of `arXiv:2210.01015v1` (Sections 2–7), proved completely (`sorry`-free) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no custom axioms or external oracle assumptions.

Two minor discrepancies identified in the source preprint—(1) writing $[\mathbf{R}]_{s,s} = 1$ in place of $[\mathbf{R}]_{s,s} > 0$ in the definition of $\operatorname{Idx}(\mathcal{C}_0)$ in Theorem 3, and (2) an intermediate step in the proof of Proposition 7 claiming trajectories enter $I(\mathcal{M})$ directly under robust $\mathcal{M}$-stability—are amended in the main theorems and documented with formal Lean counterexamples in [Formalization Notes](#formalization-notes).

## Module Overview

| Module | Paper Section | Mathematical Content |
|:--- |:--- |:--- |
| [LogicAlgebra.lean](Papers/arxiv_2210_01015/LogicAlgebra.lean) | Section 2 | Left semi-tensor product (STP), Khatri–Rao product, vector logic domain $\Delta_n$, logic matrices $\mathscr{L}_{n \times m}$, Cheng's structural matrix theorem (Proposition 1) |
| [SwitchedLDS.lean](Papers/arxiv_2210_01015/SwitchedLDS.lean) | Sections 3.1, 5.2 | Switched LDSs, trajectories, robust and uniform robust set stability, reachability, $\boldsymbol{\Gamma}$, $\mathbf{R}$, STG, reachable pattern ratios $\boldsymbol{\gamma}_k$, ratio-one stabilities, robustly invariant sets, LRIS $I(\mathcal{M})$ |
| [RandomSwitchingPLS.lean](Papers/arxiv_2210_01015/RandomSwitchingPLS.lean) | Section 3.2 | Probability distribution vectors ($\boldsymbol{p}^\sigma \succ 0$), PLS transition matrix $\mathbf{P}(\boldsymbol{p}^\sigma) = \mathbf{L} \ltimes \boldsymbol{p}^\sigma$, Markov chain path laws, asymptotical stability in distribution, finite-time stability with probability one |
| [RobustStability.lean](Papers/arxiv_2210_01015/RobustStability.lean) | Sections 4, 5.1 | Reachability, matrix, and STG loop criteria for robust set stability (Proposition 2, Theorems 1–2, Corollary 1) and uniform robust set stability (Proposition 3, repaired Theorem 3, Theorem 4, Corollary 2) |
| [RatioOneMatrix.lean](Papers/arxiv_2210_01015/RatioOneMatrix.lean) | Section 6.1 | $k$-step reachable pattern ratio matrix $\boldsymbol{\Gamma}(k) = \boldsymbol{\Gamma}^k$ (Lemma 3), target Boolean vector criteria (Proposition 4), invariance equivalence (Lemma 4), and finite-state Markov chain entrance/absorption bridges |
| [LRISAndMainTheorems.lean](Papers/arxiv_2210_01015/LRISAndMainTheorems.lean) | Sections 5.2, 6.2, 6.3, 7 | LRIS characterizations of uniform robust set stability (Lemmas 1–2, Theorem 5, Remark 7), equivalences between ratio-one and random-switching stabilities (Propositions 5–6, Theorems 6–7, Corollary 3), and stability implications (Proposition 7) |
| [Examples.lean](Papers/arxiv_2210_01015/Examples.lean) | Section 7.1 | Computable Boolean reachability and LRIS decision procedures and complete verification of Examples 1–3 |
| [Errata.lean](Papers/arxiv_2210_01015/Errata.lean) | Sections 5.1, 7 | Formal Lean counterexamples for the two items in [Formalization Notes](#formalization-notes), non-implication witnesses, and joint-hypothesis non-vacuity witnesses |
