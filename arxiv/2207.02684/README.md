# Formalization of `arXiv:2207.02684`: *On $\exp(\mathrm{Der}(E))$ of nilpotent evolution algebras*

## Formalization Notes

This document records mathematical discrepancies and convention adjustments identified in the compiled LaTeX source `main.tex` (`arXiv:2207.02684v1`) during Lean 4 formalization, together with the exact formalized statements and counterexamples in `Papers/arxiv_2207_02684/`.

### 1. Section 3, Theorem 1 & Theorem 2 (`main.tex:381` & `main.tex:434`): Omitted Superdiagonal Normalization $a_{i,i+1} = 1$ and Dimension Guard $n \ge 2$

- **Source statement (`main.tex:302`, `main.tex:381`, `main.tex:434`)**: Eq. (2.2) represents a nilpotent evolution algebra $E$ with $\dim(E^2) = n - 1$ in a natural basis $\{\mathbf{e}_i\}_{i=1}^n$ via
  $$\mathbf{e}_i^2 = \sum_{j=i+1}^n a_{ij}\mathbf{e}_j \ (i \le n-1), \qquad \mathbf{e}_n^2 = 0, \qquad a_{i,i+1} \ne 0.$$
  Theorem 1 (Section 3, `main.tex:381`) and Theorem 2 (Section 3, `main.tex:434`) state their explicit last-column matrix normal forms under the hypothesis that $E$ is nilpotent with $\mathrm{rank}(A) = n - 1$ (equivalently `IsUpperMaxNilpMatrix A`), without normalizing $a_{i,i+1} = 1$ and without stating $n \ge 2$.
- **Note**:
  1. **Superdiagonal normalization**: Every nilpotent evolution algebra with $\dim(E^2) = n - 1$ admits a rescaled natural basis with $a_{i,i+1} = 1$ (`IsNormalizedMaxNilpMatrix`, proved in `exists_normalizedMaxNilp_basis_of_isNilpotent_of_finrank_square`), and the diagonal and off-corner vanishing in Theorem 1(i) (Section 3) holds without normalization (`der_diag_eq_zero_of_nonempty`, `der_lastCol_eq_zero_of_nonempty`). However, in a non-normalized basis where $a_{i,i+1} \ne 1$, the last-column derivation relation is $a_{i-1,i} d_{i,n} = (2^{i-1} - 2^{n-1}) \alpha a_{i-1,n}$ (`der_coeff_lastCol_general`), so the unscaled normal-form matrices in Theorem 1(ii) (Section 3) and Theorem 2 (Section 3) fail to be derivations or automorphisms (`not_mem_derivationLieAlgebra_derMatCaseTwo_nonNormalized`, `not_aut_autoMatCaseTwo_nonNormalized`). Accordingly, the full matrix-normal-form characterizations (`mem_derivationLieAlgebra_iff_caseOne`, `mem_derivationLieAlgebra_iff_caseTwo`, `aut_iff_caseOne`, `aut_iff_caseTwo`) are stated in a normalized natural basis (`IsNormalizedMaxNilpMatrix`).
  2. **Dimension guard ($2 \le n$)**: The explicit block/corner matrix forms in Section 3 (Theorem 1 and Theorem 2) and the downstream characterizations in Section 4 (Proposition 5 through Proposition 9) implicitly assume $n \ge 2$. When $n = 1$, the $1$-dimensional zero algebra ($A = 0$) still satisfies $\dim(E^2) = 0 = n - 1$ and has maximal nilindex $2 = 2^{1-1} + 1$, but its $1 \times 1$ matrix representation has no distinct $(1, 1)$ and $(1, n)$ entries. All formalized matrix-normal-form theorems therefore carry the explicit hypothesis `2 ≤ n`.
- **Formalization**:
  - `exists_normalizedMaxNilp_basis_of_isNilpotent_of_finrank_square` (`Preliminaries.lean`) constructs the normalized natural basis (`a_{i,i+1} = 1`).
  - `der_diag_eq_zero_of_nonempty`, `der_lastCol_eq_zero_of_nonempty`, `der_coeff_lastCol_general`, and `not_mem_derivationLieAlgebra_derMatCaseTwo_nonNormalized` (`Derivations.lean`) establish the unnormalized Case (i) vanishing, the general unnormalized last-column relation, and the $n = 3$, $a_{0,1} = 2$ derivation counterexample.
  - `not_aut_autoMatCaseTwo_nonNormalized` (`Automorphisms.lean`) proves the corresponding $n = 3$, $a_{0,1} = 2$ automorphism counterexample.

### 2. Section 4, Theorem 1 (`main.tex:502`; Eq. (4.1) at `main.tex:490`, Eq. (4.2) at `main.tex:494`): Zero Algebra (`A = 0`) Degeneracy

- **Source statement (`main.tex:490`–`main.tex:504`)**: Defines
  $$\gamma := \sup_{1 \le j \le n} \left\{\sum_{i=1}^n |a_{ij}|\right\} \quad (\text{Eq. (4.1)}), \qquad \|\mathbf{x}\|_\gamma = \gamma \max_{1 \le i \le n} \{|x_i|\} \quad (\text{Eq. (4.2)}),$$
  and claims that $(E, \|\cdot\|_\gamma)$ is a Banach algebra for every evolution algebra $E$ with structural matrix $A = (a_{ij})_{i,j=1}^n$ in a natural basis $\{\mathbf{e}_i\}_{i=1}^n$.
- **Note**: When $A = 0$ (which occurs in particular for every $1$-dimensional nilpotent evolution algebra, even of maximal nilindex $2 = 2^{1-1} + 1$, as well as when $n = 0$), we have $\gamma = 0$ (`gammaConst_eq_zero_iff`) and $\|\mathbf{x}\|_\gamma = 0$ for all $\mathbf{x} \in E$ (`gammaConst_eq_zero_of_isNilpotent_fin_one`, `gammaNorm_ofMatrix_zero_fin_one_eq_zero`). Thus $\|\cdot\|_\gamma$ fails positive definiteness when $A = 0$ and defines a ring seminorm (`gammaRingSeminorm`) rather than a norm. Requiring $A \ne 0$ (which holds automatically whenever $n \ge 2$ and $\mathrm{rank}(A) = n - 1$, `gammaConst_pos_of_rank`) ensures $\gamma > 0$ and makes $(E, \|\cdot\|_\gamma)$ a genuine Banach algebra (`gammaRingNorm`, `GammaNormed`).
- **Formalization**:
  - `gammaRingSeminorm` (`NormedAlgebra.lean`) proves submultiplicativity for every finite-dimensional evolution algebra.
  - `gammaRingNorm` (`NormedAlgebra.lean`) proves that `gammaNorm` is a `RingNorm` whenever `structureMatrix b ≠ 0`.
  - `gammaConst_eq_zero_of_isNilpotent_fin_one` and `gammaNorm_ofMatrix_zero_fin_one_eq_zero` (`NormedAlgebra.lean`) record the $n = 1, A = 0$ degeneracy.

### 3. Proposition 5(ii) (`main.tex:550` & `main.tex:572`–`main.tex:587`): Failure over $\mathbb{C}$ when $e^{(2^{n-1}-1)\alpha} = 1$ ($\alpha \ne 0$)

- **Source statement (`main.tex:572`–`main.tex:587`)**: Claims that over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, in Case (ii) ($I_A = \emptyset$), every element of $\exp(\mathrm{Der}(E))$ has the matrix form
  $$\begin{pmatrix} e^\alpha & 0 & \cdots & 0 & \beta \\ 0 & e^{2\alpha} & \cdots & 0 & (e^{2\alpha}-e^{2^{n-1}\alpha})a_{1n} \\ \vdots & \vdots & \ddots & \vdots & \vdots \\ 0 & 0 & \cdots & e^{2^{n-2}\alpha} & (e^{2^{n-2}\alpha}-e^{2^{n-1}\alpha})a_{n-2,n} \\ 0 & 0 & \cdots & 0 & e^{2^{n-1}\alpha} \end{pmatrix}, \qquad \alpha, \beta \in \mathbb{K}.$$
- **Note**: In the proof (Eq. (4.4), `main.tex:631`–`main.tex:643`), computing $e^d$ explicitly (`exp_derMatCaseTwo` in `ExpDer.lean`) yields $(1, n)$-entry
  $$\beta' = \beta \cdot \frac{e^{2^{n-1}\alpha} - e^\alpha}{(2^{n-1} - 1)\alpha} = \beta \, \mathrm{expDerScaleFactor}(n, \alpha)$$
  (with removable-singularity value $\beta$ at $\alpha = 0$).
  - Over $\mathbb{K} = \mathbb{R}$, since $2^{n-1} - 1 \ge 1$ for $n \ge 2$ and $\exp : \mathbb{R} \to \mathbb{R}$ is injective, `expDerScaleFactor n α` is nonzero for every $\alpha \in \mathbb{R}$ (`expDerScaleFactor_real_ne_zero`), so $\beta'$ ranges freely over $\mathbb{R}$ (`mem_expDerSet_iff_caseTwo_real`).
  - Over $\mathbb{K} = \mathbb{C}$ for any $n \ge 3$ ($2^{n-1} - 1 \ge 3$), choosing $\alpha_0 = \frac{2\pi i}{2^{n-1}-1} \ne 0$ gives $e^{(2^{n-1}-1)\alpha_0} = 1$, forcing $\mathrm{expDerScaleFactor}(n, \alpha_0) = 0$ and making the $(1, n)$-entry of $e^d$ vanish for every $\beta \in \mathbb{C}$. Consequently, the matrix with diagonal $(e^{\alpha_0}, e^{2\alpha_0}, \dots, e^{2^{n-1}\alpha_0})$ and $(1, n)$-entry $1$ lies in $\mathrm{Aut}(E)$ (`autOfCaseTwo`) but **not** in $\exp(\mathrm{Der}(E))$ (`not_mem_expDerSet_caseTwo_complex_counterexample`).
- **Formalization**:
  - `mem_expDerSet_iff_caseTwo_rclike` (`ExpDer.lean`) gives the exact characterization over both $\mathbb{R}$ and $\mathbb{C}$: $\varphi \in \exp(\mathrm{Der}(E))$ iff there exist $\alpha, \beta \in \mathbb{K}$ such that the automorphism matrix equals `expDerMatCaseTwo A α (expDerScaleFactor n α * β)`.
  - `mem_expDerSet_iff_caseTwo_real` (`ExpDer.lean`) recovers the unconstrained $(\alpha, \beta) \in \mathbb{R}^2$ parameterization over $\mathbb{R}$.
  - `not_mem_expDerSet_caseTwo_complex_counterexample` (`ExpDer.lean`) provides a formal counterexample to the unconstrained complex parameterization for $n = 3$.

### 4. Theorem 6 (`main.tex:648`–`main.tex:654`; Eqs. (4.5)–(4.8) at `main.tex:678`–`main.tex:721`): Typographical Exponents and Failure of Closure over $\mathbb{C}$ in Case (ii)

- **Source statement & proof (`main.tex:648`–`main.tex:733`)**: Claims $\exp(\mathrm{Der}(E))$ is a normal subgroup of $\mathrm{Aut}(E)$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ in both cases, writing in Eq. (4.6) (`main.tex:690`–`main.tex:693`):
  $$\lambda(\alpha_1,\beta_1,\alpha_2,\beta_2) = \frac{e^{2^{n-1}\alpha_2}(e^{2^{n-1}\alpha_1}-e^{2\alpha_1})}{3\alpha_1}\beta_1 + \frac{e^{2^{n-1}\alpha_1}(e^{2^{n-1}\alpha_2}-e^{2\alpha_2})}{3\alpha_2}\beta_2,$$
  and solving $\beta := \frac{(2^{n-1}-1)\alpha}{e^{2^{n-1}\alpha}-e^\alpha}\lambda(\alpha_1,\beta_1,\alpha_2,\beta_2)$ (`main.tex:698`).
- **Note**:
  1. **Typographical exponents in Eq. (4.6)**: Multiplying two matrices of the form `expDerMatCaseTwo A α₁ β₁` and `expDerMatCaseTwo A α₂ β₂` (`expDerMatCaseTwo_mul` in `GroupStructure.lean`) produces $(1, n)$-entry $\beta_1 e^{2^{n-1}\alpha_2} + \beta_2 e^{\alpha_1}$; when $\beta_k = \frac{e^{2^{n-1}\alpha_k}-e^{\alpha_k}}{(2^{n-1}-1)\alpha_k}\tilde{\beta}_k$, the numerator has $e^{\alpha_k}$ (not $e^{2\alpha_k}$) and the denominator has $(2^{n-1}-1)\alpha_k$ (not $3\alpha_k$, which only matches when $n = 3$), with removable-singularity value $1$ at $\alpha_k = 0$.
  2. **Failure of subgroup closure over $\mathbb{C}$ in Case (ii)**: For $n \ge 3$ over $\mathbb{C}$, solving $\beta := \frac{(2^{n-1}-1)\alpha}{e^{2^{n-1}\alpha}-e^\alpha}\lambda$ divides by $0$ whenever $\alpha = \alpha_1 + \alpha_2 \ne 0$ satisfies $(2^{n-1}-1)\alpha \in 2\pi i\mathbb{Z}$. For $n = 3$, taking $d_1 = d(\pi i / 3, 1)$ and $d_2 = d(\pi i / 3, 0)$ gives $e^{d_1}, e^{d_2} \in \exp(\mathrm{Der}(E))$ whose product $e^{d_1} e^{d_2}$ has $(1, 1)$-entry $e^{2\pi i/3}$ and nonzero $(1, 3)$-entry, so $e^{d_1} e^{d_2} \notin \exp(\mathrm{Der}(E))$ (`not_mul_mem_expDerSet_caseTwo_complex_counterexample`). Thus $\exp(\mathrm{Der}(E))$ is not closed under multiplication over $\mathbb{C}$ when $n \ge 3$ and $I_A = \emptyset$.
- **Formalization**:
  - `expDerSubgroupCaseOne` and `expDerSubgroupCaseOne_normal` (`GroupStructure.lean`) prove $\exp(\mathrm{Der}(E)) \trianglelefteq \mathrm{Aut}(E)$ in Case (i) over both $\mathbb{R}$ and $\mathbb{C}$.
  - `expDerSubgroupCaseTwoReal` and `expDerSubgroupCaseTwoReal_normal` (`GroupStructure.lean`) prove $\exp(\mathrm{Der}(E)) \trianglelefteq \mathrm{Aut}(E)$ in Case (ii) over $\mathbb{R}$.
  - `not_mul_mem_expDerSet_caseTwo_complex_counterexample` (`GroupStructure.lean`) proves that for $n = 3$ over $\mathbb{C}$ in Case (ii), $\exp(\mathrm{Der}(E))$ is not closed under multiplication.

### 5. Example 1 (`main.tex:735`–`main.tex:750`, ODE in Eq. (4.9)): Omitted Basis Vectors, Parameter $\beta$, and Coordinate Index

- **Source statement (`main.tex:747`–`main.tex:748`)**: For the homogeneous ODE $\dot{\mathbf{x}} = D \mathbf{x}$ (Eq. (4.9)) with $D \in \mathrm{Der}(E)$ and $I_A = \emptyset$, Example 1 displays the solution as
  $$\mathbf{x}(t) = \sum_{i=1}^{n-1} e^{2^{i-1}\alpha t} x_i(0) + \left(\frac{e^{2^{n-1}\alpha t} - e^{\alpha t}}{(2^{n-1}-1)\alpha t} + e^{2^{n-1}\alpha t} + \sum_{i=1}^{n-2}(e^{2^i\alpha t} - e^{2^{n-1}\alpha t}) a_{i,n}\right) x_n(0).$$
- **Note**: In `main.tex:747`–`main.tex:748`, the display formula (a) omits the basis vectors $\mathbf{e}_i$ ($1 \le i \le n - 1$) and $\mathbf{e}_n$; (b) omits the derivation's $(1, n)$-parameter $\beta$ and includes a spurious factor of $t$ in the denominator of $\frac{e^{2^{n-1}\alpha t} - e^{\alpha t}}{(2^{n-1}-1)\alpha}\beta$ (since $(tD)_{1,n} = t\beta$, substituting $t\alpha$ and $t\beta$ into Eq. (4.4) cancels $t$ in the denominator); and (c) multiplies that $(1, n)$-entry by $x_n(0)$ instead of $x_1(0)$ (`expAut_smul_derivationEquivCaseTwo_coord`, and `expAut_smul_derivationEquivCaseOne_coord` for Case (i)).
- **Formalization**:
  - `expAut_smul_derivationEquivCaseOne_coord` and `expAut_smul_derivationEquivCaseTwo_coord` (`ExpDer.lean`) establish the exact basis-coordinate trajectories for all scalars $t$ and all parameters $(\alpha, \beta)$ (including the $\alpha = 0$ limit via `expDerScaleFactor n (t * α)`).

### 6. Proposition 7 (`main.tex:767`–`main.tex:780`), Corollary 8 (`main.tex:804`–`main.tex:829`), & Proposition 9 (`main.tex:832`–`main.tex:846`): Fractional Power $\mu_n = \frac{1}{2^{n-1}-1}$ Fails over $\mathbb{C}$

- **Source statement (`main.tex:767`–`main.tex:846`)**: Claims over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ that $\mathrm{Aut}(E) \cong H$, $\exp(\mathrm{Der}(E)) \cong H'$, and $\mathrm{Aut}(E)/\exp(\mathrm{Der}(E)) \cong \mathbb{K}^*/\exp(\mathbb{K})$, using the fractional power $\mu_n = \frac{1}{2^{n-1}-1}$ ($n > 2$) in the proof of Proposition 7 (`main.tex:798`–`main.tex:800`).
- **Note**:
  1. Over $\mathbb{R}$, since $2^{n-1} - 1$ is odd for all $n \ge 2$ (`odd_two_pow_sub_one`), the signed real $(2^{n-1}-1)$-th root `oddRoot (2 ^ (n - 1) - 1)` is a canonical multiplicative bijection $\mathbb{R} \xrightarrow{\sim} \mathbb{R}$, yielding genuine group isomorphisms `autMulEquivH1Real` and `autMulEquivH2Real` (`GroupStructure.lean`).
  2. Over $\mathbb{C}$, $z \mapsto z^{2^{n-1}-1}$ is $(2^{n-1}-1)$-to-$1$ on $\mathbb{C}^\times$ for $n \ge 3$ (no single-valued multiplicative root exists).
     - **Case (i) ($I_A \ne \emptyset$)**: For $n = 5$ with $a_{0,1} = a_{1,2} = a_{2,3} = a_{3,4} = a_{0,3} = 1$, we have $I_A = \{(0, 3)\}$ and $\eta = 2^3 - 2^1 = 6$, so $\gcd(\eta, 2^{5-1} - 1) = \gcd(6, 15) = 3$. Over $\mathbb{C}$, $\mathrm{Aut}(E)$ has a nontrivial central element of order $3$ (corresponding to $\alpha = e^{2\pi i/3}, \beta = 0$, since $\alpha^6 = 1$ and $\alpha^{16} = \alpha$), whereas $H_1 \le \mathrm{GL}_2(\mathbb{C})$ has trivial center; hence $\mathrm{Aut}(E) \not\cong H_1$ (`not_nonempty_autMulEquivH1_complex_counterexample` in `QuotientStructure.lean`).
     - **Case (ii) ($I_A = \emptyset$)**: For $n = 3$ over $\mathbb{C}$, $\mathrm{Aut}(E)$ has a nontrivial central element of order $3$ (corresponding to $\alpha = e^{2\pi i/3}, \beta = 0$), whereas $H_2 \le \mathrm{GL}_2(\mathbb{C})$ has trivial center; hence $\mathrm{Aut}(E) \not\cong H_2$ (`not_nonempty_autMulEquivH2_complex_counterexample` in `QuotientStructure.lean`).
- **Formalization**:
  - `autMulEquivCornerTorsion` and `autMulEquivCorner` (`GroupStructure.lean`) give the exact field-independent corner isomorphisms $\mathrm{Aut}(E) \simeq^* H_{3,\eta}$ and $\mathrm{Aut}(E) \simeq^* H_3$ over any characteristic-zero field $K$ (including both $\mathbb{R}$ and $\mathbb{C}$).
  - `autMulEquivH1Real` and `autMulEquivH2Real` (`GroupStructure.lean`) prove Proposition 7 over $\mathbb{R}$.
  - `expDerSubgroupCaseOne_mulEquiv_H1Prime` (over $\mathbb{R}, \mathbb{C}$) and `expDerSubgroupCaseTwoReal_mulEquiv_H2Prime` (over $\mathbb{R}$) (`QuotientStructure.lean`) prove Corollary 8.
  - `not_nonempty_autMulEquivH1_complex_counterexample` and `not_nonempty_autMulEquivH2_complex_counterexample` (`QuotientStructure.lean`) formally disprove $\mathrm{Aut}(E) \simeq^* H_1$ and $\mathrm{Aut}(E) \simeq^* H_2$ over $\mathbb{C}$.

## Source & Attribution

- **Title**: *On $\exp(Der(E))$ of nilpotent evolution algebras*
- **Author(s)**: Farrukh Mukhamedov, Otabek Khakimov, Izzat Qaralleh
- **Copyright**: Copyright © 2022 Farrukh Mukhamedov, Otabek Khakimov, Izzat Qaralleh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.02684 (`arXiv:2207.02684` `v1`, 2022-07-06; `main.tex`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Several claims in Section 4 of `main.tex` (`arXiv:2207.02684v1`) are stated over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ but fail over $\mathbb{C}$ (see `## Formalization Notes` §§3, 4, 6 for full details and adjusted formulations):

- **Proposition 5(ii) (`main.tex:572–587`, `arXiv:2207.02684v1`)**: Over $\mathbb{C}$ when $I_A = \emptyset$ and $n \ge 3$, the $(1, n)$-entry of $e^d$ is rescaled by `expDerScaleFactor n α` and vanishes when $\alpha = 2\pi i / (2^{n-1} - 1)$; disproved by `Papers.arxiv_2207_02684.not_mem_expDerSet_caseTwo_complex_counterexample` (`ExpDer.lean`), with sharp characterization `Papers.arxiv_2207_02684.mem_expDerSet_iff_caseTwo_rclike` and real-field equivalence `Papers.arxiv_2207_02684.mem_expDerSet_iff_caseTwo_real`.
- **Theorem 6 (`main.tex:648–654`, `arXiv:2207.02684v1`)**: Over $\mathbb{C}$ when $I_A = \emptyset$ and $n \ge 3$, $\exp(\mathrm{Der}(E))$ is not closed under multiplication and hence is not a subgroup of $\mathrm{Aut}(E)$; disproved by `Papers.arxiv_2207_02684.not_mul_mem_expDerSet_caseTwo_complex_counterexample` (`GroupStructure.lean`), while Case (i) over $\mathbb{R}, \mathbb{C}$ (`Papers.arxiv_2207_02684.expDerSubgroupCaseOne_normal`) and Case (ii) over $\mathbb{R}$ (`Papers.arxiv_2207_02684.expDerSubgroupCaseTwoReal_normal`) hold unconditionally.
- **Proposition 7 (`main.tex:767–780`, `arXiv:2207.02684v1`)**: Over $\mathbb{C}$, the fractional power $\mu_n = \frac{1}{2^{n-1}-1}$ is not single-valued and $\mathrm{Aut}(E)$ can have a nontrivial central element of order $3$ while $H_1, H_2$ have trivial center; disproved by `Papers.arxiv_2207_02684.not_nonempty_autMulEquivH1_complex_counterexample` and `Papers.arxiv_2207_02684.not_nonempty_autMulEquivH2_complex_counterexample` (`QuotientStructure.lean`), while both isomorphisms hold over $\mathbb{R}$ (`Papers.arxiv_2207_02684.autMulEquivH1Real`, `Papers.arxiv_2207_02684.autMulEquivH2Real`).
- **Omitted downstream complex Case (ii) claims (strictly dependent on refuted statements disproved in `Papers.arxiv_2207_02684.not_mul_mem_expDerSet_caseTwo_complex_counterexample` and `Papers.arxiv_2207_02684.not_nonempty_autMulEquivH2_complex_counterexample`)**: Corollary 8(ii) (`main.tex:804–829`) and Proposition 9(ii) (`main.tex:842–846`) over $\mathbb{C}$ when $I_A = \emptyset$ (where $\exp(\mathrm{Der}(E))$ is not a subgroup of $\mathrm{Aut}(E)$); both are formalized over $\mathbb{R}$ (`Papers.arxiv_2207_02684.expDerSubgroupCaseTwoReal_mulEquiv_H2Prime`, `Papers.arxiv_2207_02684.quotientExpDer_mulEquiv_unitsModExpReal`), and Corollary 8(i) and Proposition 9(i) are formalized over both $\mathbb{R}$ and $\mathbb{C}$.

## Overview & Canonical Carriers

All declarations live inside `namespace Papers.arxiv_2207_02684` and are stated directly on canonical upstream carriers:

- **Evolution algebras & natural bases**: `EvolutionAlgebra.IsNaturalBasis`, `EvolutionAlgebra.structureMatrix`, `EvolutionAlgebra.OfMatrix`, `EvolutionAlgebra.stdBasis`, `NonAssocAlgebra.mulSubmodule`, `NonAssocAlgebra.lowerPower`, `NonAssocAlgebra.squareSubmodule`, `NonAssocAlgebra.IsNilpotent` (`PaperLib.Algebra.EvolutionAlgebra.Structure`).
- **Derivations & automorphisms**: `TauCeti.derivationLieAlgebra`, `TauCeti.mem_derivationLieAlgebra` (`TauCeti.Algebra.Lie.Derivation.Basic`) and `E ≃ₙₐ[K] E` (`NonAssocAlgEquiv`).
- **Normed algebra & exponential map**: `NormedSpace.exp` (`TauCeti.Analysis.Normed.Operator.Exponential`), `RingNorm` (`Mathlib.Analysis.Normed.Unbundled.RingSeminorm`), and `HasDerivAt` (`Mathlib.Analysis.Calculus.Deriv.Basic`).
- **Matrix groups & quotients**: `Matrix.GeneralLinearGroup (Fin 2) 𝕜` (`Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic`), `Subgroup.Normal`, `MulEquiv` (`≃*`), and `QuotientGroup` (`Mathlib.GroupTheory.QuotientGroup.Basic`).

## Module Structure & Source Correspondence

| Source Reference (`main.tex`) | Lean Module | Key Declarations | Scope & Notes |
|---|---|---|---|
| Section 2, Eq. (2.1) | `Preliminaries.lean` | `mulSubmodule_comm`, `lowerPower_eq_iSup_half`, `finrank_squareSubmodule_eq_rank_structureMatrix` | Commutativity implies `E^k = E⟨k⟩` and `dim(E²) = rank(A)` |
| Section 2, Theorem 1 & Eq. (2.2) | `Preliminaries.lean` | `isNilpotent_iff_exists_strictlyUpperTriangular_fin`, `isUpperMaxNilpMatrix_iff_strictlyUpperTriangular_and_rank`, `isNilpotentOfIndex_two_pow_iff_finrank_square`, `exists_upperMaxNilp_basis_of_isNilpotent_of_finrank_square`, `exists_normalizedMaxNilp_basis_of_isNilpotent_of_finrank_square` | Nilpotency characterization, normalized upper-triangular natural basis (`a_{i,i+1} = 1`), and maximal index `2^{n-1} + 1` iff `dim(E²) = n - 1` |
| Section 3, Eqs. (3.1)–(3.2) | `Preliminaries.lean` | `offSuperdiagSupport`, `etaGcd`, `etaGcd_pos`, `etaGcd_dvd` | Off-superdiagonal support `I_A` and `η = gcd_{(i,j) ∈ I_A}(2^{j-i} - 1)` |
| Section 3, Theorem 1 | `Derivations.lean` | `derMatCaseOne`, `derMatCaseTwo`, `mem_derivationLieAlgebra_iff_caseOne`, `derivationEquivCaseOne`, `mem_derivationLieAlgebra_iff_caseTwo`, `derivationEquivCaseTwo`, `der_coeff_lastCol_general`, `not_mem_derivationLieAlgebra_derMatCaseTwo_nonNormalized` | Complete characterization of `Der(E)` in Case (i) (`I_A ≠ ∅`) and Case (ii) (`I_A = ∅`); see `## Formalization Notes` §1 |
| Section 3, Theorem 2 | `Automorphisms.lean` | `autoMatCaseOne`, `autoMatCaseTwo`, `aut_iff_caseOne`, `autOfCaseOne`, `aut_iff_caseTwo`, `autOfCaseTwo`, `not_aut_autoMatCaseTwo_nonNormalized` | Complete characterization of `Aut(E)` in Case (i) and Case (ii); see `## Formalization Notes` §1 |
| Section 4, Theorem 1 & Eqs. (4.1)–(4.2) | `NormedAlgebra.lean` | `gammaConst`, `gammaNorm`, `gammaRingSeminorm`, `gammaRingNorm`, `GammaNormed`, `gammaNormed_norm_mul_le`, `gammaNorm_ofMatrix_zero_fin_one_eq_zero` | `‖x‖_γ = γ max_i |x_i|` makes `E` a Banach algebra iff `A ≠ 0` (`n ≥ 2` when `dim E² = n - 1`); see `## Formalization Notes` §2 |
| Section 4 (`exp(Der(E))` & ODE) | `NormedAlgebra.lean` | `exp_apply_mul_of_derivation_nonAssoc`, `expAut`, `gammaNormed_exp_eq_expAut`, `expDerSet`, `hasDerivAt_expAut_smul_gammaNormed`, `eq_expAut_smul_of_hasDerivWithinAt_gammaNormed` | `exp(d) ∈ Aut(E)` for `d ∈ Der(E)` and uniqueness `ẋ = d(x) ⟹ x(t) = exp(t d)(x(0))` |
| Section 4, Proposition 5 & Eq. (4.4) | `ExpDer.lean` | `expDerMatCaseOne`, `mem_expDerSet_iff_caseOne`, `expDerScaleFactor`, `expDerMatCaseTwo`, `mem_expDerSet_iff_caseTwo_rclike`, `mem_expDerSet_iff_caseTwo_real`, `not_mem_expDerSet_caseTwo_complex_counterexample` | Exact normal form of `exp(Der(E))`; Case (ii) surjectivity holds over `ℝ` and fails over `ℂ` (`## Formalization Notes` §3) |
| Section 4, Example 1 & Eq. (4.9) | `ExpDer.lean` | `expAut_smul_derivationEquivCaseOne_coord`, `expAut_smul_derivationEquivCaseTwo_coord` | Exact coordinate trajectories of `ẋ = D x` (`## Formalization Notes` §5) |
| Section 4, Theorem 6 (Eqs. (4.5)–(4.8)) & Proposition 7 | `GroupStructure.lean` | `expDerSubgroupCaseOne`, `expDerSubgroupCaseOne_normal`, `expDerSubgroupCaseTwoReal`, `expDerSubgroupCaseTwoReal_normal`, `not_mul_mem_expDerSet_caseTwo_complex_counterexample`, `AutCornerSubgroup`, `AutCornerTorsionSubgroup`, `autMulEquivH1Real`, `autMulEquivH2Real` | `exp(Der(E)) ⊴ Aut(E)` in Case (i) (`ℝ, ℂ`) and Case (ii) (`ℝ`); `Aut(E) ≃* H₁, H₂` over `ℝ` (`## Formalization Notes` §§4, 6) |
| Section 4, Proposition 7 (`ℂ` counterexamples), Corollary 8, & Proposition 9 | `QuotientStructure.lean` | `not_nonempty_autMulEquivH1_complex_counterexample`, `not_nonempty_autMulEquivH2_complex_counterexample`, `expDerSubgroupCaseOne_mulEquiv_H1Prime`, `expDerSubgroupCaseTwoReal_mulEquiv_H2Prime`, `rootsOfUnitySubgroup`, `quotientExpDer_mulEquiv_rootsOfUnity`, `quotientExpDer_mulEquiv_rootsOfUnity_quotientBot`, `expRangeSubgroupReal`, `quotientExpDer_mulEquiv_unitsModExpReal` | Complex counterexamples `Aut(E) ≇ H₁, H₂`, `exp(Der(E)) ≃* H₁', H₂'`, and quotient group isomorphisms (`## Formalization Notes` §6) |
| Non-vacuity witnesses | `Papers/arxiv_2207_02684.lean` | `nonvacuity_caseOne_dim4`, `nonvacuity_caseTwo_dim3` | Explicit `4`-dim (`I_A ≠ ∅`) and `3`-dim (`I_A = ∅`) real nilpotent evolution algebras inhabiting all standing hypotheses |
