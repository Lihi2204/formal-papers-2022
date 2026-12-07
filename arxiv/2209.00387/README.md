# More on Semipositive Tensor and Tensor Complementarity Problem (`arXiv:2209.00387`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

# Statement Discrepancies and Formalization Notes (`arXiv:2209.00387`)

This file records one statement discrepancy in two cited background theorems of `arXiv:2209.00387` (*More on semipositive tensor and tensor complementarity problem*, by R. Deb and A. K. Das), together with brief formalization notes on notation in Section 3.

## Source & Attribution

- **Title**: *More on semipositive tensor and tensor complementarity problem*
- **Author(s)**: R. Deb, A. K. Das
- **Copyright**: Copyright © 2022 R. Deb, A. K. Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.00387 (`arXiv:2209.00387v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, lemmas, theorems, corollaries, remarks, and explicit tensor examples of **R. Deb and A. K. Das**, *"More on semipositive tensor and tensor complementarity problem"* (`arXiv:2209.00387`, `main.tex`).

Every result is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars or unproven hypotheses. All paper-specific declarations are placed in `namespace Papers.arxiv_2209_00387` and build on the tensor complementarity and hypermatrix foundations in `PaperLib.Optimization.Complementarity.Tensor` and `PaperLib.LinearAlgebra.NonnegativeTensor.Primitivity`.

## Section-to-Module Mapping

| Paper Section (`main.tex`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Sections 1–2 & Definition 3.1 (lines 208–375) | `Papers/arxiv-2209.00387/Preliminaries.lean` | Entrywise real powers (`rpowVec`), diagonal and positive tensors (`IsDiagonalTensor`, `IsPosTensor`, `IsPosDiagonalTensor`), (strictly) semimonotone matrices (`IsSemimonotone`, `IsStrictlySemimonotone`), null vectors (`IsNullVector`), left/right Shao matrix-tensor products (`matMulTensor`, `tensorMulMat`), principal subtensors (`principalSubtensor`, `extendByZero`), TCP feasibility/solvability and `P₀`/`R`/`Q`-(strictly) semipositive classes, row-diagonal factorization (`IsRowDiagonal`, Lemma 2.1), principal subtensor inheritance (Theorem 2.1), TCP unique-solvability and nonempty principal-subtensor equivalences (Theorems 2.2–2.3), and the `r = 2, n = 3` counterexample and universal disproofs (`cyclicCounterexampleTensor`, `not_theorem22_fixed_card`, `not_theorem23_fixed_card`) refuting fixed-cardinality `\|J\| = r` in Theorems 2.2(c)–2.3(c) (see `## Formalization Notes`). |
| Section 3 (lines 369–526) | `Papers/arxiv-2209.00387/MainResults.lean` | Example 3.1 (`example31Tensor`), positive and nonnegative diagonal matrix scaling invariance/preservation (Theorem 3.1, Corollary 3.1) with singular counterexamples (Remark 3.1, Example 3.2: `example32Tensor`, `example32TensorB`, `example32TensorC`), permutation matrix conjugation invariance (Theorem 3.2), nonnegative tensor perturbation (Theorem 3.3), positive null-vector characterization under diagonal perturbations (Theorem 3.4), positive identity-shift characterization (Theorem 3.5), `[0, I]` unit diagonal interval null-vector characterization (Theorem 3.6), row-diagonal majorization matrix equivalence (Theorem 3.7), non-row-diagonal even-order semipositive witness (Example 3.3: `example33Tensor`), and joint non-vacuity witnesses. |
| Umbrella re-export | `Papers/arxiv-2209.00387.lean` | Publicly re-exports `Papers.arxiv_2209_00387.Preliminaries` and `Papers.arxiv_2209_00387.MainResults`. |

## Verification

Build, lint, check module-system boundaries, and verify axioms from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2209_00387'
```

## 1. Fixed Cardinality `|J| = r` in Theorems 2.2(c) and 2.3(c)

- **Source location**: `main.tex` (`arXiv:2209.00387`), Section 2, Theorem 2.2(c) (lines 349–354) and Theorem 2.3(c) (lines 356–361), citing Y. Song and L. Qi, *Tensor complementarity problem and semi-positive tensors*, J. Optim. Theory Appl. 169(3) (2016), 1069–1078.
- **Statement in `main.tex`**:
  - Theorem 2.2 asserts that for $\mathcal{M} \in \mathbb{T}_{r,n}$, (a) $\mathcal{M}$ is a semipositive tensor, (b) $\mathrm{TCP}(q, \mathcal{M})$ has a unique solution for every $q > 0$, and (c) *for every index set $J \subseteq I_n$ with $|J| = r$, the system $\mathcal{M}^J_r u_J^{r-1} < 0$, $u_J \ge 0$ has no solution ($u_J \in \mathbb{R}^r$)* are equivalent.
  - Theorem 2.3 asserts that for $\mathcal{M} \in \mathbb{T}_{r,n}$, (a) $\mathcal{M}$ is a strictly semipositive tensor, (b) $\mathrm{TCP}(q, \mathcal{M})$ has a unique solution for every $q \ge 0$, and (c) *for every index set $J \subseteq I_n$ with $|J| = r$, the system $\mathcal{M}^J_r u_J^{r-1} \le 0$, $u_J \ge 0$, $u_J \neq 0$ has no solution ($u_J \in \mathbb{R}^r$)* are equivalent.
- **Mathematical analysis**: Under the paper's standing assumption $r, n \ge 2$ (`main.tex`, line 251), the equivalences (a) $\iff$ (b) hold as stated, and (a) $\implies$ (c) holds for every nonempty subset $J \subseteq I_n$. However, when $r < n$, restricting condition (c) to subsets of fixed cardinality $|J| = r$ (rather than all nonempty subsets $J \subseteq I_n$ with $1 \le |J| \le n$) is strictly weaker than (a): a tensor of order $r$ and dimension $n > r$ can fail to be semipositive on the full positive orthant $\mathbb{R}^n_{++}$ while every $r$-dimensional principal subtensor is strictly semipositive.
- **Lean counterexample on genuine carriers (`r = 2, n = 3`)**: In `Papers/arxiv-2209.00387/Preliminaries.lean`, `Papers.arxiv_2209_00387.cyclicCounterexampleTensor` represents the order-$2$, dimension-$3$ tensor associated with
  \[
    M = \begin{pmatrix} 1 & -2 & 0 \\ 0 & 1 & -2 \\ -2 & 0 & 1 \end{pmatrix}.
  \]
  At $u = (1, 1, 1)^T > 0$, $Mu = (-1, -1, -1)^T < 0$, so `cyclicCounterexampleTensor` is neither semipositive (`not_isSemipositiveTensor_cyclicCounterexampleTensor`) nor strictly semipositive (`not_isStrictlySemipositiveTensor_cyclicCounterexampleTensor`). Yet every proper principal subtensor—and in particular every principal subtensor with $|J| = 2$—is strictly semipositive (`isStrictlySemipositiveTensor_principalSubtensor_cyclicCounterexampleTensor`), so both $|J| = 2$ systems in Theorem 2.2(c) and Theorem 2.3(c) have no solutions (`cyclicCounterexampleTensor_card_two_no_neg_sol`, `cyclicCounterexampleTensor_card_two_no_nonpos_sol`), refuting the literal universal `(c) → (a)` implications under all standing hypotheses $r, n \ge 2$ (`not_theorem22_fixed_card`, `not_theorem23_fixed_card`).
- **Formalized statement**: Quantifying condition (c) over all nonempty index subsets $J \subseteq I_n$ (`J.Nonempty`) restores the full three-way equivalences (a) $\iff$ (b) $\iff$ (c) for all $r \ge 2$ (`isSemipositiveTensor_tfae`, `isStrictlySemipositiveTensor_tfae`), and bounded cardinality $|J| \le r$ suffices whenever $n \le r$ (`isSemipositiveTensor_iff_forall_card_le_not_exists_neg`, `isStrictlySemipositiveTensor_iff_forall_card_le_not_exists_nonpos`).

## 2. Routine Formalization Notes on Section 3

All theorem statements in Section 3 hold as written. For clarity when reading `Papers/arxiv-2209.00387/MainResults.lean`:

- **Diagonal positivity notation in Theorem 3.4 (`main.tex`, lines 446, 459)**: For a diagonal tensor $\mathcal{D} \in \mathbb{T}_{r,n}$, all off-diagonal entries vanish by definition, so the proof's construction $d_{i\dots i} = -(\mathcal{M}u^{r-1})_i / u_i^{r-1} > 0$ makes clear that $\mathcal{D} > \mathcal{O}$ on diagonal tensors denotes strict positivity of the diagonal entries (`IsPosDiagonalTensor D`; see also `not_exists_isDiagonalTensor_and_isPosTensor`).
- **Lead-in sentence before Theorem 3.5 (`main.tex`, line 462)**: The prose sentence before Theorem 3.5 refers to *"a necessary and sufficient condition for a semipositive tensor to be a strictly semipositive tensor"*, whereas Theorem 3.5 itself (line 465) states and proves a necessary and sufficient condition for an arbitrary tensor $\mathcal{M} \in \mathbb{T}_{r,n}$ to be semipositive (`isSemipositiveTensor_iff_forall_pos_add_smul_idTensor`).
- **Parity hypothesis in Theorems 3.6 and 3.7 (`main.tex`, lines 476, 504)**: Because the defining quantification of (strictly) semipositive tensors restricts to $u \in \mathbb{R}^n_+ \setminus \{0\}$, $u_i > 0 \iff u_i^{r-1} > 0$ holds for every $r \ge 2$ regardless of whether $r$ is even or odd. Both the general $r \ge 2$ equivalences and the positive even-order (`r ≠ 0`, `Even r`) specializations are formalized in `MainResults.lean`.
