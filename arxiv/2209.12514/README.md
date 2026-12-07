# Multidimensional Population Modeling with Transition Structures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Multidimensional population modeling with transition structures*
- **Author**: Amartya Goswami (Department of Mathematics and Applied Mathematics, University of Johannesburg; National Institute for Theoretical and Computational Sciences (NITheCS), South Africa)
- **Copyright**: Copyright © 2022 Amartya Goswami (retained by the author under CC BY 4.0; no explicit copyright notice appears in `main.tex`).
- **Source**: [arXiv:2209.12514v1](https://arxiv.org/abs/2209.12514v1) (`https://arxiv.org/abs/2209.12514`, version `v1`, submitted 2022-09-26; source `main.tex`), *Applicationes Mathematicae* **49**(2) (2022), 165–174.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [canonical license](https://creativecommons.org/licenses/by/4.0/) (`https://creativecommons.org/licenses/by/4.0/`), [full legal code](https://creativecommons.org/licenses/by/4.0/legalcode) (`https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Disclaimer of Warranties**: The source material and this adapted work are provided without warranties of any kind (see Section 5 of CC BY 4.0 at `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2209_12514.lean` and `Papers/arxiv_2209_12514/*.lean`), together with `README.md`, are an AI-generated formalization adapted from the source article: mathematical definitions, theorems, proofs, and dynamical interpretations are translated into Lean 4, and overstated statements are documented with explicit Lean counterexamples and sharp repaired formulations. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

- **Foundational library support**: Entrywise positivity, spectral bounds, Metzler Perron–Frobenius theory, Gantmacher's block-diagonal criterion, Kolmogorov transition matrices, closed/transient state decomposition, Frobenius upper-triangular normal form, zero-eigenspace and algebraic-multiplicity characterizations, and exponential semigroup asymptotics are developed in the `PaperLib.LinearAlgebra.Matrix` leaf modules (`AlgebraicPositivity`, `MetzlerSpectral`, `BlockDiagonal`, `KolmogorovMatrix`, `KolmogorovNormalForm`, `KolmogorovEigenspace`, and `KolmogorovSemigroup`).
- **Paper coverage**: Covers all formal definitions, theorems, corollaries, normal-form decompositions, and population-dynamics interpretations across Sections 1.1, 2.1, 2.2, and 3 of `main.tex`, including closed-class forward confinement and concrete `2 × 2` irreducible and `3 × 3` reducible non-block-diagonal intended-domain witnesses satisfying the full coupled age-structured PDE and asymptotic semigroup behavior simultaneously. Section 4 consists of concluding prose remarks on parameter-dependent transition matrices $C(t)$ and an open question regarding singular transitions as $t \to t_0$.

## Module Structure

| Module | Paper Section(s) | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2209_12514.lean` | Umbrella | Re-exports all submodules under `namespace Papers.arxiv_2209_12514` |
| `Papers/arxiv_2209_12514/Defs.lean` | §1.1, §2 | `mortalityMatrix`, `fertilityMatrix`, `kolmogorovOfRates`, `IsAgeStructuredPopulationSolution`, `IsMigrationTrajectory`, `perronRoot_eq_sSup_norm_spectrum`, positivity and reducibility equivalences (reusing canonical `Matrix.IsEntrywisePos`) |
| `Papers/arxiv_2209_12514/Irreducible.lean` | §2.1 | Theorem 2.5 (strongly connected, `|ι| ≥ 2`, and `A ≠ 0` forms), Theorem 2.7, and repaired + unconditional parts of Corollary 2.6 |
| `Papers/arxiv_2209_12514/Reducible.lean` | §2.2 | Theorems 2.8, 2.10, 2.11, and 2.12, Corollary 2.9, normal form Equations (1)–(2), and repaired Theorem 2.13 |
| `Papers/arxiv_2209_12514/PopulationDynamics.lean` | §1.1, §3.1, §3.2 | Matrix-exponential ODE existence/uniqueness, mass conservation, nonnegativity, stable patch convergence, transient extinction, closed-class confinement, separable PDE solution, and concrete `Fin 2` / `Fin 3` witnesses |
| `Papers/arxiv_2209_12514/Errata.lean` | §2.1, §2.2 | Compiling Lean counterexamples under standard Lean axioms on genuine Metzler/Kolmogorov matrices for the statement divergences below |

## Formalization Notes

Three compiled-text assertions in `main.tex` (`arXiv:2209.12514v1`) require additional structural hypotheses or existentially quantified formulations as stated; each is verified with an explicit Lean counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2209_12514/Errata.lean` and proved in sharp repaired form in `Irreducible.lean` and `Reducible.lean` (with zero downstream claims omitted, since Theorem 2.7 invokes Corollary 2.6 only in the irreducible case and Section 3.2 requires only transient-state extinction and closed-class invariance):

1. **Corollary 2.6(i) (`main.tex:149–163`, `arXiv:2209.12514v1`)**: Without irreducibility, a Metzler matrix—and even a conservative Kolmogorov transition matrix—need not have a strictly positive right eigenvector for $s(A)$. For the `2 × 2` reducible Kolmogorov matrix
   $$C = \begin{bmatrix} 0 & 1 \\ 0 & -1 \end{bmatrix},$$
   we have $s(C) = 0$ and $Cv = 0 \implies v_2 = 0$, so every right `0`-eigenvector vanishes on coordinate $1$ (`Papers.arxiv_2209_12514.erratum_corollary_abc_pos_eigenvector_counterexample`). Corollary 2.6(i)–(iii) holds in full under `A.IsBlockIrreducible` (`Papers.arxiv_2209_12514.metzler_irreducible_spectral`), while every general Metzler matrix on a nonempty finite state space still satisfies $s(A) \in \sigma(A)$, strict dominance, and existence of a nonzero nonnegative right eigenvector $v \ge 0$ (`Papers.arxiv_2209_12514.metzler_general_spectral`, `Papers.arxiv_2209_12514.metzler_spectral_bound`).

2. **Normal-form conditions, Equations (1) and (2) (`main.tex:247–262`, `arXiv:2209.12514v1`)**:
   - In Equation (1) (`main.tex:254`), the intermediate two-block decomposition $\begin{bmatrix} C' & A \\ 0 & T \end{bmatrix}$ need not have both $C'$ and $T$ irreducible in one step, as immediately clarified in `main.tex:255` before passing iteratively to the full Frobenius normal form in Equation (2).
   - A reducible transition matrix may be block-diagonal (for example $C = 0_2$), in which case all transition classes are closed (`numTransient = 0`) and every `2 × 2` upper-triangular block decomposition $\begin{bmatrix} C' & A \\ 0 & T \end{bmatrix}$ has $T = [0]$ with $0 \in \sigma(T)$ rather than $\Re \lambda < 0$ (`erratum_normal_form_block_diag_counterexample`).
   - Even when a transient block is present, a block-diagonal reducible matrix such as
     $$C = \begin{bmatrix} 0 & 0 & 1 \\ 0 & 0 & 0 \\ 0 & 0 & -1 \end{bmatrix}$$
     has closed blocks $\{0\}$ and $\{1\}$ and transient block $\{2\}$ (with $\{1\}$ decoupled from $\{0, 2\}$), so closed block $\{1\}$ receives zero transitions from $\{2\}$ in every normal form (`erratum_normal_form_row_zero_counterexample`).
   - On `main.tex:262`, the index range $(1 \le i \le n)$ in $A_{n_i, n_{m+1}}, \ldots, A_{n_i, n_n}$ is a slip for $(1 \le i \le m)$, as closed-block rows are indexed by $1 \le i \le m$.
   - Under `C.IsBlockReducible` and `¬ C.IsBlockDiagonal`, `reducible_kolmogorov_normal_form` proves both `0 < nf.numTransient` and that every closed block row $a$ ($1 \le a \le m$) receives a strictly positive entry from at least one transient block.

3. **Theorem 2.13 (`main.tex:269–281`, `arXiv:2209.12514v1`)**: When there are $m \ge 2$ closed blocks, the `0`-eigenspace of $C$ has dimension $m$: each restriction $k_i$ ($1 \le i \le m$) is a scalar multiple $c_i v_i$ of the normalized positive Perron vector $v_i$ of $C_{n_i}$, where $c_i \ge 0$ can vanish on some closed blocks while $k \ne 0$ and $k \ge 0$. On the non-block-diagonal reducible Kolmogorov matrix
   $$C = \begin{bmatrix} 0 & 0 & 1 \\ 0 & 0 & 1 \\ 0 & 0 & -2 \end{bmatrix}$$
   (closed states $0, 1$, transient state $2$), $k = (1, 0, 0)$ satisfies $k \ge 0$, $k \ne 0$, $\sum_i k_i = 1$, and $Ck = 0$, yet $k_1 = 0$ on closed state $1$ (`erratum_theorem_800_all_closed_nonzero_counterexample`). `normalForm_zero_eigenspace_and_perronVec` establishes the full `0`-eigenspace characterization, the existence of a nonnegative right Perron vector positive on all closed states and zero on all transient states, and universal closed-state positivity when $m = 1$.

4. **Notation and dimension conventions**:
   - **Section 1.1 (`main.tex:104`)**: The diagonal formula prints $c_{ii} := -\sum_{i=1}^n c_{ji}$ rather than $c_{ii} := -\sum_{j \neq i} c_{ji}$; Section 2 uses zero column sums $\sum_{j=1}^n c_{ji} = 0$, matching `kolmogorovOfRates` and `Matrix.IsKolmogorov`. Likewise $B(a) := [\beta_i(a)]_{1 \le i \le n}$ carries a single state index and multiplies $u(s, t)$ in the renewal integral, so it represents the diagonal fertility matrix $\mathrm{diag}[\beta_i(a)]$ (`fertilityMatrix`).
   - **Definition 2.4 (`main.tex:133–135`) and nonemptiness conventions**: Definition 2.4 defines reducibility via permutation similarity to a `2 × 2` block upper-triangular form with square diagonal blocks; in Lean (`isReducible_iff_fromBlocks`, `isIrreducible_iff_not_fromBlocks`), both square diagonal blocks are explicitly required to be nonempty. Similarly, Theorems 2.5 and 2.8 and Corollary 2.9 assume a nonempty finite state space (`[Nonempty ι]`).
   - **Theorem 2.5 (`main.tex:140–143`)**: Because a `1 × 1` matrix admits no nontrivial `2 × 2` block cut under Definition 2.4, the `1 × 1` zero matrix `[0]` is vacuously `IsBlockIrreducible` and nonnegative, yet has eigenvalue $0$ rather than $> 0$. Theorem 2.5 is therefore proved under strongly-connected irreducibility `Matrix.IsIrreducible` (`perron_frobenius_irreducible`), under block irreducibility with `[Nontrivial ι]` (`perron_frobenius_blockIrreducible`), and for all nonzero block-irreducible nonnegative matrices (`perron_frobenius_blockIrreducible_of_ne_zero`).
