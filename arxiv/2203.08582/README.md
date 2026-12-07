# On Some Properties of $\omega$-Uniqueness in Tensor Complementarity Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **A. Dutta, R. Deb, and A. K. Das**, *"On some properties of
$\omega$-uniqueness in tensor complementarity problem"*, `arXiv:2203.08582v1` (2022).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing A. Dutta, R. Deb, and
A. K. Das, *"On some properties of $\omega$-uniqueness in tensor complementarity problem"*,
`arXiv:2203.08582v1` (2022-03-16). Every item below cites the exact compiled location in
`document.tex` (`arXiv:2203.08582v1`), provides a compiling Lean 4 counterexample on canonical
order-4, dimension-2 tensors ($m = 4 \ge 2$, $n = 2 \ge 2$) satisfying all standing assumptions of
the paper, and gives the amended theorem (inside `namespace Papers.arxiv_2203_08582`) proved in
Lean under standard Lean axioms.

---

### 1. Definition 2.12 and Theorem 2.4 (`document.tex`, lines 213–215 and 255–258, `arXiv:2203.08582v1`)

#### Source statement
- **Definition 2.12** (`document.tex`, lines 213–215, citing Huang, Suo, and Wang 2015,
  `arXiv:1509.03088`): defines a strong $P_0$-tensor ($SP_0$-tensor) $\mathcal{A} \in T_{m,n}$ by
  requiring that for any $x \neq y$ in $\mathbb{R}^n$,
  $$\max_{1 \le i \le n} (x_i - y_i)(\mathcal{A} x^{m-1} - \mathcal{A} y^{m-1})_i \ge 0.$$
- **Theorem 2.4** (`document.tex`, lines 255–258, citing Huang, Suo, and Wang 2015): states that if
  $\mathcal{A} \in T_{m,n} \cap SP_0$, then
  $$\mathcal{A} \in R_0 \iff \mathcal{A} \in R \iff \mathcal{A} \in ER \iff \mathcal{A} \in Q.$$

#### Note
In the standard definition of $P_0$-maps (Moré and Rheinboldt 1973) and strong $P_0$-tensors (Huang,
Suo, and Wang 2015, Definition 2.3; cf. Definition 2.8 of $P_0$-tensors on line 197 of
`document.tex`), the maximum is taken over coordinates with $x_i \neq y_i$, i.e., there exists an
index $i \in [n]$ such that $x_i \neq y_i$ and
$(x_i - y_i)(\mathcal{A} x^{m-1} - \mathcal{A} y^{m-1})_i \ge 0$. When the restriction $x_i \neq
y_i$ is omitted in $\max_{1 \le i \le n}$, any pair $(x, y)$ agreeing on at least one coordinate
automatically achieves $(x_i - y_i)(\mathcal{A} x^{m-1} - \mathcal{A} y^{m-1})_i = 0$ at that
coordinate. Consequently, the symmetric diagonal tensor $\mathcal{A} \in S_{4,2} \subseteq T_{4,2}$
with $a_{1111} = -1$, $a_{2222} = 1$, and all other entries $0$ ($\mathcal{A} x^3 = (-x_1^3,
x_2^3)^\top$) satisfies the literal inequality of Definition 2.12 for all $x \neq y \in
\mathbb{R}^2$ and belongs to $R_0$, yet fails to belong to $R$, $ER$, or $Q$ (since
$\mathrm{TCP}((-1, 0)^\top, \mathcal{A})$ requires $-x_1^3 - 1 \ge 0$ with $x_1 \ge 0$ and is
therefore infeasible).

#### Counterexample and Amended Statement in Lean
- **Literal predicate and counterexample** (`Papers/arxiv_2203_08582/Preliminaries.lean`):
  `CubicTensor.IsUnrestrictedSP0Tensor`, `CubicTensor.sp0ErrataCounterexample`, and
  `CubicTensor.isUnrestrictedSP0_isR0_not_isQ_sp0ErrataCounterexample`.
- **Standard $SP_0$ predicate and repaired four-way equivalence**
  (`Papers/arxiv_2203_08582/Preliminaries.lean`):
  `CubicTensor.IsStrongP0Tensor` (requiring $x_i \neq y_i$) and
  `CubicTensor.IsStrongP0Tensor.tfae_r0_r_er_q` (proving `IsR0Tensor ↔ IsRTensor ↔ IsERTensor ↔
  IsQTensor` for all $m \ge 2$).

---

### 2. Theorem 2.5 (`document.tex`, lines 260–262, `arXiv:2203.08582v1`)

#### Source statement
- **Theorem 2.5** (`document.tex`, lines 260–262, citing Chen, Qi, and Song 2018): states that if
  $\mathcal{A} \in T_{m,n}$ is a column sufficient tensor, then $\mathrm{TCP}(q, \mathcal{A})$ has
  a unique zero solution for every $q \ge 0$.

#### Note
In Chen, Qi, and Song (2018, *Column sufficient tensors and tensor complementarity problems*,
Frontiers of Mathematics in China 13(2):255–276), uniqueness of the zero solution holds for every
strictly positive vector $q > 0$ (since every column sufficient tensor is a $P_0$-tensor and hence
semi-positive), whereas uniqueness of the zero solution for all $q \ge 0$ characterizes strictly
semi-positive tensors. On the column sufficient tensor $\mathcal{A} \in T_{4,2}$ from Example 3.3 of
the paper itself (`document.tex`, line 377: $a_{1112} = -2$, $a_{2111} = a_{2222} = 1$, and all
other entries $0$), taking $q = (0, 0)^\top \ge 0$ admits both $x = (0, 0)^\top$ (with $\omega =
(0, 0)^\top$) and $x = (1, 0)^\top \neq 0$ (with $\omega = (0, 1)^\top \neq 0$) as solutions of
$\mathrm{TCP}(0, \mathcal{A})$.

#### Counterexample and Amended Statement in Lean
- **Counterexample at $q = 0 \ge 0$** (`Papers/arxiv_2203_08582/Preliminaries.lean`):
  `CubicTensor.colSufficientNonAdequateTensor` and
  `CubicTensor.isColSufficient_and_nonUnique_nonneg_colSufficientNonAdequateTensor`.
- **Amended theorem under $q > 0$** (`Papers/arxiv_2203_08582/Preliminaries.lean`):
  `CubicTensor.IsColSufficient.eq_zero_of_isTCPSolution_of_pos` and
  `CubicTensor.IsColSufficient.existsUnique_isTCPSolution_of_pos` (proving that $x = 0$ is the
  unique solution of $\mathrm{TCP}(q, \mathcal{A})$ whenever $m \ge 2$, $\mathcal{A}$ is column
  sufficient, and $q_i > 0$ for all $i$).

---

### 3. Witness Vector Note in Example 3.1 (`document.tex`, lines 332–335, `arXiv:2203.08582v1`)

#### Source statement
- **Example 3.1** (`document.tex`, lines 287–336): constructs the column adequate tensor
  $\mathcal{A} \in T_{4,2}$ with $a_{1111} = 2$, $a_{1112} = 1$, $a_{2122} = 4$, $a_{2222} = 2$ (and
  remaining entries $0$), so $\mathcal{A} x^3 = ((2 x_1 + x_2) x_1^2,\; 2(2 x_1 + x_2) x_2^2)^\top$,
  and notes on lines 332–335: *"To show that $\mathcal{A}$ is neither a $P$-tensor nor a $PSD$
  tensor, consider $x = (1, -1.5)^\top$."*

#### Note
Both structural conclusions of Example 3.1 hold: $\mathcal{A}$ is neither a $P$-tensor nor positive
semidefinite. At $x = (1, -1.5)^\top$, one has $\mathcal{A} x^4 = -23 / 8 < 0$ (counterexample to positive
semidefiniteness), whereas the first coordinate product is $x_1 (\mathcal{A} x^3)_1 = 1 / 2 > 0$, so
$x = (1, -1.5)^\top$ does not itself violate the $P$-tensor condition. Any nonzero vector in the
kernel hyperplane $2 x_1 + x_2 = 0$, such as $x = (1, -2)^\top$, satisfies $\mathcal{A} x^3 = 0$ and
therefore refutes the $P$-tensor property.

#### Verification in Lean
- `CubicTensor.not_isPosSemidef_colAdequateNonPNonPsdTensor`,
  `CubicTensor.pos_mul_vecContract_colAdequateNonPNonPsdTensor_three_halves`, and
  `CubicTensor.not_isPTensor_colAdequateNonPNonPsdTensor`
  (`Papers/arxiv_2203_08582/ColumnAdequateTensor.lean`).

## Source & Attribution

- **Title**: On some properties of $\omega$-uniqueness in tensor complementarity problem
- **Authors**: A. Dutta, R. Deb, and A. K. Das
- **Copyright**: Copyright © 2022 A. Dutta, R. Deb, and A. K. Das (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2203.08582 (`arXiv:2203.08582v1`, 2022-03-16)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind as
  set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2203_08582.lean` and
  `Papers/arxiv_2203_08582/*.lean`) and accompanying documentation (`README.md`) are
  an AI-generated formalization adapted from `arXiv:2203.08582v1`, translating its definitions,
  examples, lemmas, and theorems into machine-checked Lean 4 statements and proofs (with minor
  statement adjustments documented in `## Formalization Notes`). No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Mathematical Scope

Every definition, remark, example, lemma, and theorem in Sections 1, 2, and 3 of
`arXiv:2203.08582v1` is formalized inside `namespace Papers.arxiv_2203_08582` and proved in Lean
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms
and no unproved conjecture hypotheses.

Given an order-$m$, dimension-$n$ real tensor $\mathcal{A} \in T_{m,n}$ (modeled as
`CubicTensor m n ℝ := (Fin m → Fin n) → ℝ`) and a vector $q \in \mathbb{R}^n$, the tensor
complementarity problem $\mathrm{TCP}(q, \mathcal{A})$ seeks $x \in \mathbb{R}^n$ and slack vector
$\omega = \mathcal{A} x^{m-1} + q \in \mathbb{R}^n$ satisfying
$$x \ge 0, \qquad \omega = \mathcal{A} x^{m-1} + q \ge 0, \qquad x^\top \omega = 0.$$
The problem $\mathrm{TCP}(q, \mathcal{A})$ has an $\omega$-unique solution if all solution pairs
$(\omega, x)$ share the same slack vector $\omega$.

The formalization establishes:

1. **Column adequate and weak column adequate tensors**:
   - $\mathcal{A}$ is *column adequate* (`Papers.arxiv_2203_08582.CubicTensor.IsColAdequate`) if
     $x_i (\mathcal{A} x^{m-1})_i \le 0$ for all $i \in [n]$ implies $\mathcal{A} x^{m-1} = 0$, and
     *weak column adequate* (`Papers.arxiv_2203_08582.CubicTensor.IsWeakColAdequate`) if
     $x_i^{m-1} (\mathcal{A} x^{m-1})_i \le 0$ for all $i \in [n]$ implies
     $\mathcal{A} x^{m-1} = 0$ (coinciding with column adequacy when $m \ge 2$ is even).
   - Hierarchy inclusions: $P$-tensor $\implies$ column adequate $\implies$ column sufficient
     $\implies P_0$-tensor, and weak column adequate $\implies$ weak $P_0$-tensor, with explicit
     order-3 and order-4 counterexamples showing each converse fails in general.
   - Structural invariances: inheritance by all principal sub-tensors $\mathcal{A}^J_r$, invariance
     under positive-product diagonal scalings $P \mathcal{A} Q$ ($p_i q_i > 0$) via Shao's general
     tensor product, and invariance under permutation congruences $P^\top \mathcal{A} P$.
2. **Modified graded lexicographic order (MGLO) and auxiliary LCP construction**:
   - Construction of $>_{\mathrm{lex}}$, $>_{\mathrm{grlex}}$, and $>_{\mathrm{mglo}}$ on
     $\mathbb{N}^n$, placing the $n$ pure powers $x_1^{m-1} >_{\mathrm{mglo}} \cdots >_{\mathrm{mglo}}
     x_n^{m-1}$ ahead of all mixed degree-$(m-1)$ monomials among the
     $N = \binom{m+n-2}{n-1}$ homogeneous monomials.
   - Factorization $\mathcal{A} x^{m-1} = A y$ for the MGLO monomial lift $y \in \mathbb{R}^N$,
     construction of the padded $N \times N$ auxiliary matrix
     $\bar{A} = \begin{pmatrix} M(\mathcal{A}) & B \\ O & O \end{pmatrix}$ and $\bar{q} = (q, 0)$,
     solution lifting $x \in \mathrm{SOL}(q, \mathcal{A}) \implies y \in \mathrm{SOL}(\bar{q},
     \bar{A})$, and transfer of $w$-uniqueness from $\mathrm{LCP}(\bar{q}, \bar{A})$ to
     $\omega$-uniqueness of $\mathrm{TCP}(q, \mathcal{A})$.
3. **Block adequacy and $\omega$-uniqueness characterizations**:
   - Block characterization: $\bar{A}$ is column adequate if and only if the majorization matrix
     $M(\mathcal{A})$ is column adequate and the mixed-monomial coefficient block $B$ vanishes.
   - Five-way equivalence for even-order tensors ($m \ge 2$ even) with $B = O$:
     (a) $M(\mathcal{A})$ is column adequate $\iff$
     (b) $\bar{A}$ is column adequate $\iff$
     (c) $\mathcal{A}$ is column adequate $\iff$
     (d) $\mathrm{LCP}(\bar{q}, \bar{A})$ has a $w$-unique solution for all $q \in \mathbb{R}^n$
     $\iff$
     (e) $\mathrm{TCP}(q, \mathcal{A})$ has an $\omega$-unique solution for all $q \in \mathbb{R}^n$,
     instantiated on the paper's non-row-diagonal singular order-4 tensor (Example 3.10).
   - Three-way equivalence for even-order row-diagonal tensors: $M(\mathcal{A})$ is column adequate
     $\iff \mathcal{A}$ is column adequate $\iff \mathrm{TCP}(q, \mathcal{A})$ has an
     $\omega$-unique solution for all $q \in \mathbb{R}^n$.

## Module Organization

| Source Section (`arXiv:2203.08582v1`) | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 2 (Defs 2.3, Thm 2.6) | `PaperLib.Optimization.Complementarity.ColumnAdequate` | Column sufficient and column adequate matrices, bordered block adequacy, and Ingleton's LCP $w$-uniqueness theorem |
| Section 2 (Defs 2.4, 2.14–2.15, Exs 2.2–2.3, Thm 2.1) | `Papers/arxiv_2203_08582/MatrixTensorProduct.lean` | Shao's matrix-tensor products, principal sub-tensors, row-diagonal tensors, majorization matrix $M(\mathcal{A})$, and row-diagonal factorization |
| Section 2 (Defs 2.1–2.2) & Section 3.1 (Def 3.3, Ex 3.6) | `Papers/arxiv_2203_08582/MonomialOrder.lean` | Lexicographic, graded lexicographic, and modified graded lexicographic orders, $N = \binom{m+n-2}{n-1}$, MGLO basis, monomial lift $y$, and $\mathcal{A} x^{m-1} = A y$ |
| Section 1 & Section 2 (Defs 2.5–2.13, Rem 2.1, Thms 2.2–2.5) | `Papers/arxiv_2203_08582/Preliminaries.lean` | TCP feasibility/solvability/$\omega$-uniqueness, structured tensor classes, $P$- and strong-$P$-tensor solvability, $SP_0$ four-way equivalence, and column-sufficient zero uniqueness |
| Section 3 (Defs 3.1–3.2, Rems 3.1–3.5, Exs 3.1–3.5, Thms 3.1–3.6) | `Papers/arxiv_2203_08582/ColumnAdequateTensor.lean` | Column adequate and weak column adequate tensors, hierarchy inclusions, sub-tensor inheritance, diagonal and permutation invariances, and separation examples |
| Section 3.1.1 (Thms 3.7–3.8, Exs 3.7–3.9) | `Papers/arxiv_2203_08582/AuxiliaryMatrix.lean` | Square auxiliary matrix $\bar{A}$ and $\bar{q}$, TCP-to-LCP monomial lifting, $w$-uniqueness to $\omega$-uniqueness transfer, and concrete $T_{3,2}$ / $T_{4,2}$ examples |
| Section 3.1.1 (Thms 3.9–3.12, Rem 3.6, Lems 3.1–3.2, Ex 3.10) | `Papers/arxiv_2203_08582/OmegaUniqueness.lean` | Block decomposition of $\bar{A}$, block adequacy criterion, truncation lemma, 5-way $\omega$-uniqueness equivalence for $B = O$, 3-way row-diagonal equivalence, and non-degenerate witnesses |
| Umbrella | `Papers/arxiv_2203_08582.lean` | Re-exports all paper modules |

## Formalization Notes & Notes

All main results in Section 3 hold as stated in `arXiv:2203.08582v1`. In Section 2 (preliminaries
summarizing literature results), two cited conditions require standard literature guards (coordinate
distinctness $x_i \neq y_i$ in Definition 2.12 for Theorem 2.4, and strict positivity $q > 0$ in
Theorem 2.5), alongside a witness-vector note on Example 3.1; see `## Formalization Notes` for details and
Lean counterexamples.
