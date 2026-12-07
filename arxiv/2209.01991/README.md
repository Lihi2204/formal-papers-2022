# Bounding the Row Sum Arithmetic Mean by Perron Roots of Row-Permuted Matrices (`arxiv-2209.01991`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

`sorry`-free Lean 4 formalization of:

> Gernot Michael Engel and Sergeĭ Sergeev, *"Bounding the row sum arithmetic mean by Perron roots of
> row-permuted matrices"*, `arXiv:2209.01991v1` (*Linear Algebra and its Applications* 673 (2023),
> 220–232).

Staged source: `main.tex` (`arXiv:2209.01991v1`). All Sections 1–3
results hold verbatim; Section 4 contains three mathematical errata (Algorithm 2 sorting direction,
termination/irreducibility under full indecomposability alone, and the Example 4.4 initial
row-norm calculation), each refuted under standard Lean axioms and replaced by sharp repaired
theorems (see [Formalization Notes](#formalization-notes) below).

## Source & Attribution

- **Title**: *Bounding the row sum arithmetic mean by Perron roots of row-permuted matrices*
- **Author(s)**: Gernot Michael Engel, Sergei Sergeev
- **Copyright**: Copyright © 2022 Gernot Michael Engel, Sergei Sergeev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.01991 (`arXiv:2209.01991v1`); DOI: https://doi.org/10.1016/j.laa.2023.05.014; Linear Algebra and its Applications 673 (2023) 220-232
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers

Built directly on Mathlib's `Matrix ι ι ℝ`, `Matrix.IsIrreducible`, `Equiv.Perm`, `Tuple.sort`,
and `WithLp 2` (`EuclideanSpace ℝ (Fin n)`), `TauCeti`'s irreducible Perron–Frobenius theory
(`TauCeti.LinearAlgebra.Matrix.PerronFrobenius`), and `PaperLib`'s canonical Perron root
`Matrix.perronRoot` and permutation-matrix predicate `Matrix.IsPermutationMatrix`
(`PaperLib.LinearAlgebra.Matrix.PerronReducible`, `PaperLib.LinearAlgebra.Matrix.NonnegCyclic`).
Every paper declaration lives strictly inside `namespace Papers.arxiv_2209_01991`.

## Module Structure & Source Correspondence

- **Umbrella**: `Papers/arxiv_2209_01991.lean` (`Papers.arxiv_2209_01991`)
- **`Papers/arxiv_2209_01991/RowPermuted.lean`** — Section 1 & Section 2 (Lemma 2.1):
  - Definition 1.1 (`Ω(A)`): `Papers.arxiv_2209_01991.rowPermutedSet`, finiteness, row-sum
    invariance, and attainment of `sSup` and `sInf` of `Matrix.perronRoot` over `Ω(A)`.
  - Definition 1.2: `Papers.arxiv_2209_01991.IsPerronEigenvector` (with respect to
    `Matrix.perronRoot`) and existence of unit-sum Perron eigenvectors for entrywise nonnegative
    matrices.
  - Frobenius row-sum bounds (`main.tex:562`):
    `Papers.arxiv_2209_01991.inf'_rowSum_le_perronRoot_and_le_sup'_rowSum`.
  - Proposition 1.3: Collatz–Wielandt bounds
    `Papers.arxiv_2209_01991.le_perronRoot_of_smul_le_mulVec`,
    `Papers.arxiv_2209_01991.perronRoot_le_of_mulVec_le_smul`,
    `Papers.arxiv_2209_01991.lt_perronRoot_of_isIrreducible_of_smul_le_mulVec_of_exists_lt`, and
    `Papers.arxiv_2209_01991.perronRoot_lt_of_isIrreducible_of_mulVec_le_smul_of_exists_lt`.
  - Proposition 1.4:
    `Papers.arxiv_2209_01991.sum_mul_rev_le_sum_mul_perm_and_le_sum_mul`.
  - Lemma 2.1:
    `Papers.arxiv_2209_01991.le_of_isIrreducible_perronRoot_eq_sSup_rowPermutedSet` and
    `Papers.arxiv_2209_01991.ge_of_isIrreducible_perronRoot_eq_sInf_rowPermutedSet`.
- **`Papers/arxiv_2209_01991/RowSumMean.lean`** — Section 2 (Lemma 2.2) & Section 3 (Theorem 3.1):
  - Lemma 2.2:
    `Papers.arxiv_2209_01991.IsPerronEigenvector.rowSum_div_card_le`,
    `Papers.arxiv_2209_01991.IsPerronEigenvector.le_rowSum_div_card`, and
    `Papers.arxiv_2209_01991.IsPerronEigenvector.forall_rowSum_div_card_eq_iff`.
  - Theorem 3.1 (Equation (5)):
    `Papers.arxiv_2209_01991.sInf_perronRoot_rowPermutedSet_le_mean_and_le_sSup`.
- **`Papers/arxiv_2209_01991/EqualityRigidity.lean`** — Section 3 (Theorem 3.2):
  - Theorem 3.2 (equality rigidity for strictly positive matrices):
    `Papers.arxiv_2209_01991.mean_eq_sSup_rowPermutedSet_iff`,
    `Papers.arxiv_2209_01991.mean_eq_sInf_rowPermutedSet_iff`,
    `Papers.arxiv_2209_01991.mean_eq_sSup_rowPermutedSet_tfae`, and
    `Papers.arxiv_2209_01991.mean_eq_sSup_rowPermutedSet_iff_eq_sInf`, plus concrete `Fin 2`
    separation witnesses.
- **`Papers/arxiv_2209_01991/ExtremalCriteria.lean`** — Section 3 (Theorems 3.3 & 3.4) & Section 4
  (Lemmas 4.1 & 4.2, Definition 4.3, row sorting):
  - Theorem 3.3 (Equations (7)–(8)):
    `Papers.arxiv_2209_01991.IsPerronEigenvector.perronRoot_eq_sSup_rowPermutedSet_of_lt_imp_le`
    and
    `Papers.arxiv_2209_01991.IsPerronEigenvector.perronRoot_eq_sInf_rowPermutedSet_of_lt_imp_ge`
    (proved for all entrywise nonnegative matrices, including reducible matrices whose Perron
    eigenvectors have zero entries).
  - Theorem 3.4 (Equations (9)–(10)):
    `Papers.arxiv_2209_01991.perronRoot_eq_sSup_rowPermutedSet_iff_lt_imp_le` and
    `Papers.arxiv_2209_01991.perronRoot_eq_sInf_rowPermutedSet_iff_lt_imp_ge`, plus reducible
    sharpness and irreducible benchmark witnesses.
  - Lemma 4.1:
    `Papers.arxiv_2209_01991.perronRoot_mul_eq_of_isPermutationMatrix`.
  - Lemma 4.2:
    `Papers.arxiv_2209_01991.sSup_and_sInf_perronRoot_rowPermutedSet_mul_eq`.
  - Definition 4.3 & Step 1 row sorting: `Papers.arxiv_2209_01991.IsFullyIndecomposable`,
    `Papers.arxiv_2209_01991.rowSortAsc`, and `Papers.arxiv_2209_01991.rowSortDesc`.
- **`Papers/arxiv_2209_01991/IterativeSteps.lean`** — Section 4 (Algorithm 1 & repaired Algorithm 2
  step semantics and traces):
  - Euclidean row norms (`Papers.arxiv_2209_01991.rowEuclideanNorm`), Step 2 / Step 7
    sorting-permutation existence, transition predicates (`IsMaxIterStep`, `IsMinIterStep`), and
    execution traces (`IsMaxExecTrace`, `IsMinExecTrace`) with existence theorems.
- **`Papers/arxiv_2209_01991/IterativeExtrema.lean`** — Section 4 (validity & finite termination of
  Algorithm 1 and repaired Algorithm 2):
  - Unconditional stopping optimality over all entrywise nonnegative matrices, sharp two-case
    non-terminal step dichotomies under irreducibility, bounded finite termination in at most `n!`
    non-terminal updates (`≤ n! + 1` loop iterations) whenever every row-permuted iterate `Q * C₀`
    is irreducible (and in particular whenever `A > 0`), plus a `Fin 2` strict-separation witness.
- **`Papers/arxiv_2209_01991/IterativeWitnesses.lean`** — Section 4 Errata Counterexamples (Errata 1,
  2a, and 2b):
  - Compiling disproofs of unrepaired Algorithm 2 (`Fin 2`), preservation of irreducibility of
    `Q * rowSortAsc A` / `Q * rowSortDesc A` under `IsFullyIndecomposable` (`Fin 3`), and strict
    single-step increase `ρ(C) < ρ(PC)` for `A > 0` (`Fin 3`).
- **`Papers/arxiv_2209_01991/IterativeTwoCycle.lean`** — Section 4 Erratum 2c Counterexample:
  - Compiling disproof of termination of repaired Algorithm 2 under `IsFullyIndecomposable` alone
    (`Fin 4` infinite `2`-cycle, including an explicit non-terminating `IsMinExecTrace`).
- **`Papers/arxiv_2209_01991/Example44.lean`** — Section 4, Example 4.4 (`5 × 5` matrix):
  - Row-sorted form, verification of the `main.tex:1124` column-sum vs Euclidean-row-norm slip,
    unique Step-2 row-norm sorting permutation, verified 1-swap step from `Q = I` and immediate
    0-swap halting from Step-2 initialization, tight Perron-root enclosure
    `20.9862 < perronRoot example44Output < 20.9864`, strict monotonicity of every Perron eigenvector
    of `P * C₀`, and exact global optimality
    `perronRoot example44Output = sSup (perronRoot '' rowPermutedSet example44Matrix)`.

*(Note: Remark 4.5 at `main.tex:1195–1199` reports empirical loop-count experiments for dimensions
`5` through `200` and states that finding a sharper iteration upper bound remains an open problem;
it makes no formal mathematical claim beyond the proved `n!` bound.)*

## Formalization Notes

- **Algorithm 2 (`main.tex:1022`)** (`arXiv:2209.01991v1`, Steps 6–7 at `main.tex:1033` and `main.tex:1109`): sorting `x` and `P *ᵥ x` in descending order aligns `x` similarly rather than oppositely with `C₀ = rowSortDesc A` and halts immediately at a strictly suboptimal matrix on `A > 0` — disproved in `Papers.arxiv_2209_01991.exists_pos_unrepaired_min_suboptimal_fin_two` (`Papers/arxiv_2209_01991/IterativeWitnesses.lean`), and sharply repaired in `Papers.arxiv_2209_01991.IsMinIterStep`, `Papers.arxiv_2209_01991.perronRoot_rowSortDesc_mul_eq_sInf_of_monotone`, and `Papers.arxiv_2209_01991.exists_isMinExecTrace_and_forall_terminates_of_pos` (see [Erratum 1](#erratum-1-algorithm-2-sorts-the-perron-eigenvector-in-the-wrong-direction) below).
- **Algorithm 1 (`main.tex:999`)** and **Algorithm 2 (`main.tex:1048`)** (Algorithm 1 at `main.tex:1004`, Algorithm 2 at `main.tex:1027`, and `main.tex:1109`, `arXiv:2209.01991v1`): full indecomposability (`IsFullyIndecomposable`) with zeros allowed fails to preserve irreducibility of `Q * C₀`, non-terminal steps on `A > 0` can tie (`ρ(PC) = ρ(C)`), and repaired Algorithm 2 enters an infinite `2`-cycle on a `4 × 4` fully indecomposable matrix — disproved in `Papers.arxiv_2209_01991.exists_isFullyIndecomposable_not_isIrreducible_rowSort_fin_three` (`Papers/arxiv_2209_01991/IterativeWitnesses.lean`), `Papers.arxiv_2209_01991.exists_pos_not_monotone_perronRoot_mul_eq_fin_three` (`Papers/arxiv_2209_01991/IterativeWitnesses.lean`), `Papers.arxiv_2209_01991.exists_isFullyIndecomposable_min_twoCycle_fin_four` (`Papers/arxiv_2209_01991/IterativeTwoCycle.lean`), and `Papers.arxiv_2209_01991.exists_isFullyIndecomposable_nonterminating_isMinExecTrace_fin_four` (`Papers/arxiv_2209_01991/IterativeTwoCycle.lean`), and sharply repaired in `Papers.arxiv_2209_01991.IsMaxExecTrace.exists_le_factorial_eq_one_and_perronRoot_eq_sSup`, `Papers.arxiv_2209_01991.IsMinExecTrace.exists_le_factorial_eq_one_and_perronRoot_eq_sInf`, `Papers.arxiv_2209_01991.exists_isMaxExecTrace_and_forall_terminates_of_pos`, and `Papers.arxiv_2209_01991.exists_isMinExecTrace_and_forall_terminates_of_pos` (`Papers/arxiv_2209_01991/IterativeExtrema.lean`; see [Erratum 2](#erratum-2-failure-of-isfullyindecomposable-to-preserve-irreducibility-of-q-c_0-prevent-single-step-tie-equalities-rhop-c--rhoc-or-guarantee-termination-of-repaired-algorithm-2) below).
- **Example 4.4 (`main.tex:1124`)** (`arXiv:2209.01991v1`): lists column sums `(11, 12, 18, 27, 31)` instead of Euclidean row norms `√(62, 86, 117, 134, 74)` (which are not ascending) — disproved in `Papers.arxiv_2209_01991.sum_sq_rowSortAsc_example44Matrix`, `Papers.arxiv_2209_01991.sum_col_rowSortAsc_example44Matrix`, and `Papers.arxiv_2209_01991.not_monotone_norm_rowSortAsc_example44Matrix` (`Papers/arxiv_2209_01991/Example44.lean`), and sharply repaired in `Papers.arxiv_2209_01991.isPermutationMatrix_and_monotone_norm_example44Matrix_iff`, `Papers.arxiv_2209_01991.perronRoot_example44Output_eq_sSup_rowPermutedSet`, `Papers.arxiv_2209_01991.isMaxIterStep_example44Matrix_from_one`, and `Papers.arxiv_2209_01991.isMaxIterStep_example44Matrix_halts_immediately` (`Papers/arxiv_2209_01991/Example44.lean`; see [Erratum 3](#erratum-3-initial-row-norm-arithmetic-slip-in-example-44) below).

Source: `main.tex` (`arXiv:2209.01991v1`) — Gernot Michael Engel and
Sergeĭ Sergeev, *"Bounding the row sum arithmetic mean by Perron roots of row-permuted matrices"*.

Sections 1–3 (`RowPermuted.lean`, `RowSumMean.lean`, `ExtremalCriteria.lean`) hold verbatim as
stated in the source with zero repair hypotheses. Section 4 (`main.tex:999–1193`,
`arXiv:2209.01991v1`) contains mathematical errors in Algorithm 2, in the
validity/termination argument under full indecomposability (Algorithms 1 and 2),
and in the initial row-norm calculation of Example 4.4. Each item below is documented with its exact
source location, mathematical counterexample, compiling standard-Lean-axioms disproof in
`Papers/arxiv_2209_01991/IterativeWitnesses.lean` / `Example44.lean`, and sharp repaired theorem in
`Papers/arxiv_2209_01991/IterativeSteps.lean` / `IterativeExtrema.lean` / `Example44.lean`.

---

### Erratum 1: Algorithm 2 Sorts the Perron Eigenvector in the Wrong Direction

1. **Source location**: `main.tex` (`arXiv:2209.01991v1`),
   Algorithm 2 (lines 1022–1043, specifically Steps 6–7 on lines 1033–1035: *"if
   the entries of $x$ are not in descending order / Find a permutation matrix $P\in\mathbb{R}_+^{n\times n}$
   so that entries of $Px$ are in descending order"*, together with Step 2 on line 1029 *"Euclidean
   norms of the row sums of $QC$"* and the validity claim on line 1109 *"Algorithm 2 is
   valid for the reasons similar to those explained above for Algorithm 1"*).
2. **Counterexample explanation**: Step 1 of Algorithm 2 places the entries of each row of $A$ in
   **descending** (`Antitone`) order to form $C_0$. Checking whether $x$ is in **descending** order
   and permuting $Px$ into **descending** order in Steps 6–7 aligns the entries of $x$ *similarly*
   rather than *oppositely* with the descending rows of $C = Q C_0$ (matching the maximization
   criterion $x_k < x_j \Rightarrow c_{i,k} \le c_{i,j}$ of Theorem 3.3, Equation (7), instead of
   the minimization criterion $x_k < x_j \Rightarrow c_{i,k} \ge c_{i,j}$ of Theorem 3.3,
   Equation (8)). On the strictly positive (hence fully indecomposable) $2 \times 2$ matrix
   $$A = \begin{pmatrix} 3 & 1 \\ 2 & 1 \end{pmatrix} > 0,$$
   we have $C_0 = \mathrm{rowSortDesc}(A) = A$, strictly descending row Euclidean norms
   ($\sqrt{10} > \sqrt{5}$) and row sums ($4 > 3$) forcing $Q = I$ and $C = A$, and every Perron
   eigenvector $x$ of $A$ satisfies $x_0 > x_1$ (`Antitone x`). Unrepaired Algorithm 2 therefore
   takes the `else` branch $P = I$ on iteration 1 and halts immediately returning $C_0 Q = A$, yet
   $B = \begin{pmatrix} 1 & 3 \\ 2 & 1 \end{pmatrix} \in \Omega(A)$ satisfies
   $\rho(B) < \frac{7}{2} < \rho(A)$, so $\min_{B \in \Omega(A)} \rho(B) < \rho(A)$.
3. **Compiling Lean disproof**:
   - `Papers.arxiv_2209_01991.exists_pos_unrepaired_min_suboptimal_fin_two`
     (`Papers/arxiv_2209_01991/IterativeWitnesses.lean`).
4. **Sharp repaired statements**: Replacing descending (`Antitone`) by ascending (`Monotone`) order
   for $x$ and $Px$ in Steps 6–7 of Algorithm 2 restores opposite alignment between the descending
   rows of $C = Q C_0$ and the ascending vector $Px$:
   - Step & trace definitions (`Papers/arxiv_2209_01991/IterativeSteps.lean`):
     `Papers.arxiv_2209_01991.IsMinIterStep`,
     `Papers.arxiv_2209_01991.IsMinExecTrace`,
     `Papers.arxiv_2209_01991.exists_isMinExecTrace`,
     `Papers.arxiv_2209_01991.exists_isMinExecTrace_antitone_abs_rowSum`.
   - Unconditional stopping optimality for all $A \ge 0$ (and all `IsFullyIndecomposable A`, in
     `Papers/arxiv_2209_01991/IterativeExtrema.lean`):
     `Papers.arxiv_2209_01991.perronRoot_rowSortDesc_mul_eq_sInf_of_monotone`,
     `Papers.arxiv_2209_01991.IsFullyIndecomposable.perronRoot_rowSortDesc_mul_eq_sInf_of_monotone`,
     `Papers.arxiv_2209_01991.IsMinExecTrace.perronRoot_eq_sInf_of_eq_one`.

---

### Erratum 2: Failure of `IsFullyIndecomposable` to Preserve Irreducibility of $Q C_0$, Prevent Single-Step Tie Equalities $\rho(P C) = \rho(C)$, or Guarantee Termination of Repaired Algorithm 2

1. **Source location**: `main.tex` (`arXiv:2209.01991v1`),
   Algorithm 1 input requirement (line 1004), Algorithm 2 input requirement (line 1027), and the
   validity/termination proof (lines 1048–1053 and 1109; contrast Abstract line 528, which states
   that the iterative procedures apply *"when all the entries of $A$ are positive"*).
2. **Counterexample explanations**:
   - **(2a) Reducibility of $Q C_0$ for a fully indecomposable matrix**: Definition 4.3 (lines
     984–986) requires $P A Q$ to be irreducible when all rows share the *same* column permutation
     $Q$, whereas Step 1 sorts each row *independently*. The $3 \times 3$ matrix
     $$A = \begin{pmatrix} 0 & 1 & 1 \\ 1 & 0 & 1 \\ 1 & 1 & 0 \end{pmatrix}$$
     is fully indecomposable (every $P A Q$ has row and column sums equal to $2$ in $\{0,1\}$, so
     $(P A Q)^2 > 0$), yet $\mathrm{rowSortAsc}(A)$ has column $0$ identically zero and
     $\mathrm{rowSortDesc}(A)$ has column $2$ identically zero, making $Q \, \mathrm{rowSortAsc}(A)$
     and $Q \, \mathrm{rowSortDesc}(A)$ **reducible** for every permutation matrix $Q$ (invalidating
     lines 1051–1052's appeal to Proposition 1.3(iii) and Theorem 3.4 on $C = Q C_0$).
   - **(2b) Non-strict step $\rho(P C) = \rho(C)$ even for $A > 0$**: Line 1052 claims that whenever
     $x$ is not in ascending order, $(P C)(P x) \ge \rho(C)(P x)$ holds with at least one strict
     inequality and therefore $\rho(C) < \rho(P C)$. On the strictly positive $3 \times 3$ matrix
     $$A = \begin{pmatrix} 6 & 6 & 6 \\ 1 & 1 & 11 \\ 10 & 10 & 10 \end{pmatrix} > 0,$$
     $C_0 = \mathrm{rowSortAsc}(A) = A$ has strictly ascending squared Euclidean row norms
     ($108 < 123 < 300$, forcing $Q = I$ and $C = A$), every Perron eigenvector $x$ of $A$ satisfies
     $x_1 < x_0 < x_2$ (`¬ Monotone x` since $\rho(A) \ge 21 > 20$), and the unique permutation
     matrix $P \ne I$ sorting $P x$ in ascending order swaps coordinates $0$ and $1$. Because
     columns $0$ and $1$ of $A$ are equal, $A(P x) = A x = \rho(A) x$, hence
     $\rho(P A) = \rho(A)$ rather than $\rho(A) < \rho(P A)$. (However, when $P C$ is irreducible,
     equality forces $P x$ to be a `Monotone` Perron eigenvector of $P C$, so *every* Perron
     eigenvector of $P C$ is `Monotone` and the algorithm halts on the very next iteration!)
   - **(2c) Non-terminating $2$-cycle of repaired Algorithm 2 under `IsFullyIndecomposable` alone**:
     For the $4 \times 4$ fully indecomposable matrix
     $$A = \begin{pmatrix} 0 & 20 & 10 & 1 \\ 10 & 0 & 5 & 5 \\ 0 & 0 & 10 & 1 \\ 1 & 1 & 0 & 0 \end{pmatrix},$$
     $C_0 = \mathrm{rowSortDesc}(A)$ has strictly descending squared Euclidean row norms
     ($501 > 150 > 101 > 2$, forcing $Q_0 = I$). Step 0 uniquely maps $C_0$ via the reversal
     permutation $P_0$ to
     $$C_1 = P_0 C_0 = \begin{pmatrix} 1 & 1 & 0 & 0 \\ 10 & 1 & 0 & 0 \\ 10 & 5 & 5 & 0 \\ 20 & 10 & 1 & 0 \end{pmatrix},$$
     which has $\rho(C_1) = 5$ and Perron eigenvector ray $c \cdot (0, 0, 5, 1)^\top$ (`¬ Monotone`).
     Choosing the valid ascending-sorting permutation matrix $P_1 = (\mathrm{swap}(0,1)\mathrm{swap}(2,3))$
     produces $C_2 = P_1 C_1$ with $\rho(C_2) > 10 > 5 = \rho(C_1)$ and every Perron eigenvector
     $x^{(2)}$ satisfying $x^{(2)}_1 < x^{(2)}_0 < x^{(2)}_3 < x^{(2)}_2$, whose **unique**
     ascending-sorting permutation is again $P_1$. Since $P_1 C_2 = C_1$, repaired Algorithm 2
     oscillates forever in the $2$-cycle $C_1 \to C_2 \to C_1 \to \cdots$ with $P = P_1 \ne I$.
3. **Compiling Lean disproofs** (`Papers/arxiv_2209_01991/IterativeWitnesses.lean` and
   `Papers/arxiv_2209_01991/IterativeTwoCycle.lean`):
   - `Papers.arxiv_2209_01991.exists_isFullyIndecomposable_not_isIrreducible_rowSort_fin_three`
     (`Papers/arxiv_2209_01991/IterativeWitnesses.lean`),
   - `Papers.arxiv_2209_01991.exists_pos_not_monotone_perronRoot_mul_eq_fin_three`
     (`Papers/arxiv_2209_01991/IterativeWitnesses.lean`),
   - `Papers.arxiv_2209_01991.exists_isFullyIndecomposable_min_twoCycle_fin_four`
     (`Papers/arxiv_2209_01991/IterativeTwoCycle.lean`),
   - `Papers.arxiv_2209_01991.exists_isFullyIndecomposable_nonterminating_isMinExecTrace_fin_four`
     (`Papers/arxiv_2209_01991/IterativeTwoCycle.lean`).
4. **Sharp repaired statements** (`Papers/arxiv_2209_01991/IterativeExtrema.lean`):
   - Unconditional stopping optimality (via Theorem 3.3 rather than Theorem 3.4) and Algorithm 1 step
     monotonicity $\rho(C) \le \rho(P C)$ for **all** entrywise nonnegative matrices $A \ge 0$ (and
     hence all `IsFullyIndecomposable A`):
     `Papers.arxiv_2209_01991.perronRoot_rowSortAsc_mul_eq_sSup_of_monotone`,
     `Papers.arxiv_2209_01991.IsFullyIndecomposable.perronRoot_rowSortAsc_mul_eq_sSup_of_monotone`,
     `Papers.arxiv_2209_01991.IsMaxExecTrace.perronRoot_eq_sSup_of_eq_one`,
     `Papers.arxiv_2209_01991.perronRoot_le_perronRoot_mul_of_monotone_mulVec`.
   - Sharp two-case non-terminal step dichotomy under irreducibility (either strict Perron-root
     improvement, or equality $\rho(P C) = \rho(C)$ with *every* Perron eigenvector of $P C$
     `Monotone`, forcing halting on the immediately next iteration):
     `Papers.arxiv_2209_01991.perronRoot_lt_or_eq_and_forall_monotone_rowSortAsc`,
     `Papers.arxiv_2209_01991.ne_one_and_perronRoot_lt_or_eq_rowSortAsc`,
     `Papers.arxiv_2209_01991.perronRoot_lt_or_eq_and_forall_monotone_rowSortDesc`,
     `Papers.arxiv_2209_01991.ne_one_and_perronRoot_lt_or_eq_rowSortDesc`.
   - Bounded finite termination in at most $n!$ non-terminal updates ($\le n! + 1$ loop iterations)
     and global optimality of the output whenever $\forall Q,\; Q.\mathrm{IsPermutationMatrix} \to
     (Q C_0).\mathrm{IsIrreducible}$, and in particular whenever $A > 0$ (matching Abstract line
     528):
     `Papers.arxiv_2209_01991.le_factorial_of_isMaxIterStep_ne_one`,
     `Papers.arxiv_2209_01991.le_factorial_of_isMinIterStep_ne_one`,
     `Papers.arxiv_2209_01991.IsMaxExecTrace.exists_le_factorial_eq_one_and_perronRoot_eq_sSup`,
     `Papers.arxiv_2209_01991.IsMaxExecTrace.exists_le_factorial_eq_one_and_perronRoot_eq_sSup_of_pos`,
     `Papers.arxiv_2209_01991.exists_isMaxExecTrace_and_forall_terminates_of_pos`,
     `Papers.arxiv_2209_01991.IsMinExecTrace.exists_le_factorial_eq_one_and_perronRoot_eq_sInf`,
     `Papers.arxiv_2209_01991.IsMinExecTrace.exists_le_factorial_eq_one_and_perronRoot_eq_sInf_of_pos`,
     `Papers.arxiv_2209_01991.exists_isMinExecTrace_and_forall_terminates_of_pos`.

---

### Erratum 3: Initial Row-Norm Arithmetic Slip in Example 4.4

1. **Source location**: `main.tex` (`arXiv:2209.01991v1`),
   Example 4.4 (line 1124: *"The Euclidian norms of the row sums if $C$ are $11,$ $12,$ $18,$ $27$
   and $31$. Thus initially $Q=I$ and $C=QC_0=C_0$"*).
2. **Counterexample explanation**: For the $5 \times 5$ matrix $A$ in Example 4.4, the ascending
   row-sorted matrix $C_0 = \mathrm{rowSortAsc}(A)$ has **column sums** $(11, 12, 18, 27, 31)$,
   whereas its row sums are $(16, 18, 23, 24, 18)$ and its squared Euclidean row norms are
   $(62, 86, 117, 134, 74)$ — neither of which is in ascending order because row $4$ has norm
   $\sqrt{74} < \sqrt{86}$. Consequently $Q = I$ does *not* place the Euclidean row norms of
   $Q C_0$ in ascending order; rather, the matrix $P$ found on line 1150 is itself the unique
   permutation matrix sorting the Euclidean row norms of $P C_0$ into ascending order
   $(\sqrt{62}, \sqrt{74}, \sqrt{86}, \sqrt{117}, \sqrt{134})$, so both the Step-2-initialized run
   (in 0 swaps) and the $Q = I$-initialized run (in 1 swap) return the same globally optimal matrix
   $C_0 P \in \Omega(A)$ with $\rho(C_0 P) \approx 20.9863$.
3. **Compiling Lean disproof** (`Papers/arxiv_2209_01991/Example44.lean`):
   - `Papers.arxiv_2209_01991.sum_sq_rowSortAsc_example44Matrix`,
   - `Papers.arxiv_2209_01991.sum_col_rowSortAsc_example44Matrix`,
   - `Papers.arxiv_2209_01991.not_monotone_norm_rowSortAsc_example44Matrix`.
4. **Sharp repaired statements** (`Papers/arxiv_2209_01991/Example44.lean`):
   - Unique Euclidean row-norm sorting permutation, verified 1-swap step from $Q = I$, immediate
     0-swap halting from Step-2 initialization, tight Perron-root enclosure
     $20.9862 < \rho(C_0 P) < 20.9864$, strict monotonicity of every Perron eigenvector of $P C_0$,
     and exact global optimality $\rho(C_0 P) = \sup_{B \in \Omega(A)} \rho(B)$:
     `Papers.arxiv_2209_01991.isPermutationMatrix_and_monotone_norm_example44Matrix_iff`,
     `Papers.arxiv_2209_01991.rowSortAsc_example44Matrix_mul_example44Perm`,
     `Papers.arxiv_2209_01991.example44Output_mem_rowPermutedSet`,
     `Papers.arxiv_2209_01991.perronRoot_example44Output_bounds`,
     `Papers.arxiv_2209_01991.strictMono_of_isPerronEigenvector_example44Perm_mul_rowSortAsc`,
     `Papers.arxiv_2209_01991.perronRoot_example44Output_eq_sSup_rowPermutedSet`,
     `Papers.arxiv_2209_01991.isMaxIterStep_example44Matrix_from_one`,
     `Papers.arxiv_2209_01991.isMaxIterStep_example44Matrix_halts_immediately`.
