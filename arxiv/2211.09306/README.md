# Formalization of `arXiv:2211.09306v1`

## Formalization Notes

Reference version: Mason Ma, Alisa Ren, Christopher Tyler, Jaydeep Karandikar, Michael Gomez,
Tony Shi, and Tony Schmitz, *Integration of discrete-event dynamics and machining dynamics for
machine tool: modeling, analysis and algorithms*, `arXiv:2211.09306v1`
(`IDM.tex`).

1. **Omitted binary factors $y_{jk}^*$ and $z_{jk}^*$ in displayed proof steps of Lemmas 5.1 and 5.2**
   (`IDM.tex`, lines 717–720 and 828–831):
   - In the proof of Lemma 5.1 (`\label{lemma:linearization_equivalence}`, line 719), the case
     $y_{jk}^* = 1$ writes
     $\sum_{j \in \mathcal{J}} \sum_{i \in \mathcal{I}} h_{ij} x_{ij}^* + \sum_{i \in \mathcal{I}}
     h_{ik} x_{ik}^* \le \sum_{j \in \mathcal{J}} \alpha_{jk}^* + \sum_{i \in \mathcal{I}}
     h_{ik} x_{ik}^* \le d_k$, omitting the binary factor $y_{jk}^*$ inside the sum over $j$
     (when $y_{jk}^* = 1$ holds only for a subset of predecessors $j$, only those terms contribute
     $\sum_i h_{ij} x_{ij}^* \le \alpha_{jk}^*$, while terms with $y_{jk}^* = 0$ satisfy $0 \le
     \alpha_{jk}^*$).
   - Analogously, in the proof of Lemma 5.2 (`\label{lemma:linearization_equivalence2}`, lines
     829–830), the displayed bounds omit the binary factor $z_{jk}^*$ inside
     $\sum_{j \in \mathcal{J}} \sum_{i \in \mathcal{I}} h_{ij} x_{ij}^* z_{jk}^*$.
   - *Formalization status*: Both lemma statements are true as stated under the paper's standing
     assumptions ($0 \le h_{ij} \le M$, ensured on well-posed instances by
     `Papers.arxiv_2211_09306.OrderInstance.totalTimeMatrix_pos` and $M = \max_{i, j} h_{ij}$).
     The formalizations `Papers.arxiv_2211_09306.isOptimalM32_of_isOptimalM32L` and
     `Papers.arxiv_2211_09306.isOptimalM33_of_isOptimalM33L` prove the exact statements via the
     pointwise inequalities $\bigl(\sum_i h_{ij} x_{ij}^*\bigr) y_{jk}^* \le \alpha_{jk}^*$ and
     $\bigl(\sum_i h_{ij} x_{ij}^*\bigr) z_{jk}^* \le \beta_{jk}^*$.

2. **Diagonal variables $y_{kk}$ in Models (M3-2) and (M3-2-L)**
   (`IDM.tex`, lines 607, 650–653, 698–701):
   Section 5.1 (line 607) defines $y_{jk}$ for $j \ne k \in \mathcal{J}$, whereas constraints
   \eqref{cons:M3-2-2} ($j < k$) and \eqref{cons:M3-2-3} ($j \ne k \ne l$) leave the diagonal
   $y_{kk}$ unconstrained while \eqref{cons:M3-2-4} sums over $j \in \mathcal{J}$. As proved in
   `Papers.arxiv_2211_09306.exists_isFeasibleM32_iff_exists_isFeasibleM33`, every feasible speed
   selection $x$ admits a feasible linear ordering with $y_{kk} = 0$, and Lemma 5.1 holds verbatim
   without restricting $y_{kk}$.

## Source & Attribution

- **Title**: *Integration of discrete-event dynamics and machining dynamics for machine tool:
  modeling, analysis and algorithms*
- **Author(s)**: Mason Ma, Alisa Ren, Christopher Tyler, Jaydeep Karandikar, Michael Gomez,
  Tony Shi, and Tony Schmitz
- **Copyright**: Copyright © 2022 Mason Ma, Alisa Ren, Christopher Tyler, Jaydeep Karandikar,
  Michael Gomez, Tony Shi, and Tony Schmitz (retained by the authors under the source license).
- **Source**: [https://arxiv.org/abs/2211.09306](https://arxiv.org/abs/2211.09306)
  (`arXiv:2211.09306v1`, compiled source `IDM.tex`, 2022-11-16).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source preprint is provided under CC BY 4.0 without
  warranties of any kind (see Section 5 of the
  [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2211_09306.lean`,
  `Papers/arxiv_2211_09306/*.lean`, and `README.md`) is an AI-generated formalization
  adapted from the source preprint, translating and formally proving its mathematical models,
  lemmas, and equivalence results in Lean 4. No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Deductive Scope

All mathematical definitions, optimization models, algorithms, remarks, and lemmas in Sections 2–5
of `arXiv:2211.09306v1` are formalized and verified inside `namespace Papers.arxiv_2211_09306`:

- **Sections 2–3**: milling dynamics, Taylor tool-life power law, equivalence with the
  physics-guided logistic regression decision boundary, spindle-speed vs. tool-life trade-off,
  data matrices $\mathbf{T}, \mathbf{P}, \mathbf{Q}, \mathbf{H}$, and the integrated
  learning-based cost function $f_{\mathrm{cost}}(x)$.
- **Section 4**: Model (M1), total unimodularity and equitable row-bicoloring of the block
  assignment constraint matrix $\mathbf{A}$, Hoffman–Kruskal extreme-point integrality and
  integer-hull exactness of (M1-LP), Algorithm 1 (DG) and Lemma 4.1 (exact optimality for (M1) and
  (M1-LP) and exact $18mn + n$ arithmetic operation count), and Model (M2) for
  makespan-constrained optimization (IDM-CM).
- **Section 5**: Models (M3-1), (M3-2), (M3-2-L), (M3-3), and (M3-3-L), Remark 1 (feasibility and
  optimality equivalence of IDM-CD with uniform due dates $d_j = c$ and IDM-CM), full Glover
  linearization equivalence, Lemma 5.1 (optimality equivalence between (M3-2-L) and (M3-2)),
  Lemma 5.2 (optimality equivalence between (M3-3-L) and (M3-3)), full feasibility and optimality
  equivalence across (M3-1), (M3-2), and (M3-3), and concrete intended-domain witnesses using the
  Section 6.1 experimental milling parameters.
- **Unformalized empirical content**: Section 6 (`Computational Experiments`, Tables 1–3) reports
  CPLEX 20.1.0 benchmark runtimes and objective statistics over 100 randomly sampled synthetic
  instances. The fixed single-insert endmill parameter set from Section 6.1 is formalized in
  `Papers.arxiv_2211_09306.paperMachiningParams`, while the empirical solver benchmark tables
  are outside the scope of deductive formalization.

## Module Map

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2211_09306/Model.lean` | Sections 2–3, 6.1 | `MachiningParams`, `OrderInstance`, `taylor_power_law_iff`, `logistic_boundary_iff_taylor`, `taylorToolLife_strictAnti`, `partMachiningTime_strictAnti`, matrices `T, P, Q, H`, `costFunction`, `paperMachiningParams` |
| `Papers/arxiv_2211_09306/CostAndMakespan.lean` | Section 4 | `IsFeasibleM1`, `IsOptimalM1`, `IsFeasibleM1LP`, `IsOptimalM1LP`, `assignmentConstraintMatrix_isTotallyUnimodular`, `assignmentConstraintMatrix_bicoloring`, `m1LPPolyhedron_extremePoints_subset_intPoints`, `m1LPPolyhedron_integerHull_eq`, `dgSolution_isOptimalM1`, `dgSolution_isOptimalM1LP`, `dgOpCount_eq`, `dgOpCount_le`, `IsFeasibleM2`, `IsOptimalM2` |
| `Papers/arxiv_2211_09306/DueDateModels.lean` | Sections 5.1–5.2 | `IsFeasibleM31`, `isFeasibleM2_iff_exists_isFeasibleM31_constDueDate`, `isOptimalM2_iff_exists_isOptimalM31_constDueDate` (Remark 1), `IsFeasibleM32`, `IsFeasibleM32L`, `isGloverLinearized_iff_eq_mul`, `isOptimalM32_of_isOptimalM32L` (Lemma 5.1) |
| `Papers/arxiv_2211_09306/PositionalAndEquivalence.lean` | Section 5.3 | `IsFeasibleM33`, `IsFeasibleM33L`, `isOptimalM33_of_isOptimalM33L` (Lemma 5.2), feasibility and optimality equivalences across `(M3-1)`, `(M3-2)`, `(M3-3)`, `paperTwoOrderInstance_joint_witness`, `paperTwoOrderInstance_strict_sequencing_witness` |
| `Papers/arxiv_2211_09306.lean` | Umbrella | Re-exports all modules of the formalization |
| `## Formalization Notes` | Formalization notes | Formalization notes and statement observations for `arXiv:2211.09306v1` |
