# Cassini, d'Ocagne, and Vajda Identities for $n$-Step Fibonacci Numbers (`arXiv:2201.06269v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Milan Janjić, *"Cassini, d'Ocagne, and Vajda identities for $n$-step
Fibonacci numbers"*, `arXiv:2201.06269v1`.

## Formalization Notes

The notes below record four statement discrepancies encountered while formalizing Milan Janjić,
*"Cassini, d'Ocagne, and Vajda identities for $n$-step Fibonacci numbers"*, `arXiv:2201.06269v1`
(`main.tex`). Each item cites the exact compiled source location in
`arXiv:2201.06269v1`, explains how the discrepancy arises under the paper's standing assumptions,
points to a compiling Lean counterexample on canonical matrices and positive integer parameters,
and identifies the amended theorem proved under standard Lean axioms.

---

### 1. Final Column Index `r + n - 1` vs `r + n` in Proposition 2

* **Compiled source location (`arXiv:2201.06269v1`)**: `main.tex`,
  Section 1, Proposition 2 (lines 95–97):
  $$M(1, \dots, n - 1, r + n - 1) = F^{(n)}_r \cdot \det A.$$
* **Explanation**: In Section 1 (lines 61–71), the $n \times (n + r)$ matrix $A_{n+r}$ retains its
  final column $i_n = r + n$, and Proposition 1 (equation (2), line 69) factors
  $M(i_1, \dots, i_{n-1}, r + n) = \mathrm{sgn}(M) \det Q_r(j_1, \dots, j_r) \det A$. Specializing
  $i_k = k$ for $k = 1, \dots, n - 1$ (lines 72–73) deletes columns $j = (n, \dots, n + r - 1)$ and
  retains $(1, \dots, n - 1, r + n)$. In Proposition 2, the final retained column is printed as
  $r + n - 1$ instead of $r + n$; for $r \ge 2$, column $r + n - 1$ evaluates to
  $F^{(n)}_{r-1} \det A$ rather than $F^{(n)}_r \det A$. At $n = 2, r = 2$ and $A = I_2$
  ($\det A = 1 \ne 0$), $M(1, 3) = 1$ while $F^{(2)}_2 \det I_2 = 2$.
  *(Note: Proposition 3 on lines 99–104 remains true both for final column $r + n$ and literally
  for column $r + n - 1$, since both sides equal $F^{(n)}_{r-1}$ in the latter case; both forms are
  proved in `Matrix.recurrenceMinor_div_det_eq` and `Matrix.recurrenceMinor_paperCol_div_det_eq`.)*
* **Lean counterexample**: `Matrix.not_generalized_docagne_paper_col`
  (`Papers/arxiv_2201_06269/RecurrenceMinor.lean`).
* **Formalized statement**: `Matrix.generalized_docagne_identity`
  (`Papers/arxiv_2201_06269/RecurrenceMinor.lean`).

---

### 2. One-Step Index Shift Between $\det Q_r$ and the Standard $n$-Step Fibonacci Sequence

* **Compiled source location (`arXiv:2201.06269v1`)**: `main.tex`,
  Section 1 (lines 84–93), Section 2, Proposition 4 (equation (3), lines 124–136), Section 3,
  Proposition 5 (equation (4), lines 164–173), Section 4, Proposition 6 and Corollary 3 (lines
  219–243), and Example 4 (lines 262–281).
* **Explanation**: Section 1 (line 84) defines $F^{(n)}_r = \det Q_r(n, \dots, n + r - 1)$ for
  $r \ge 1$, which satisfies $F^{(n)}_1 = 1, F^{(n)}_2 = 2, \dots, F^{(n)}_n = 2^{n-1}$ (proved in
  `Matrix.janjicDetFib_eq_two_pow`). In Section 2 (lines 112–119), the upper-triangular seed matrix
  $A$ places $i - 1$ zeros before $(F^{(n)}_1, \dots, F^{(n)}_{n - i + 1})$ in row $i$; under the
  $n$-step column-sum recurrence, those $i - 1$ zeros act as zero initial values at indices
  $2 - n, \dots, 0$, generating the standard $n$-step Fibonacci sequence $\tilde{F}^{(n)}$
  (`Int.nStepFib`, with $\tilde{F}^{(n)}_{2-n} = \dots = \tilde{F}^{(n)}_0 = 0$,
  $\tilde{F}^{(n)}_1 = 1$, $\tilde{F}^{(n)}_2 = 1$, ..., $\tilde{F}^{(n)}_{r+1} = F^{(n)}_r$)
  used in Corollary 1 ($F_1 = 1, F_2 = 1, F_3 = 2, \dots$) and Corollary 2 ($T_1 = 1, T_2 = 1,
  T_3 = 2, \dots$, line 146). Evaluated directly on Section 1's sequence $F^{(n)}_r = \det Q_r$
  at strictly positive indices:
  - For $n = 2, r = 2$, the Cassini determinant is
    $\det \begin{pmatrix} 3 & 5 \\ 2 & 3 \end{pmatrix} = -1 \ne (-1)^{(2-1)\cdot 2} = 1$.
  - For $n = 2, r = 2, s = 2$, the d'Ocagne determinant is
    $\det \begin{pmatrix} 3 & 8 \\ 2 & 5 \end{pmatrix} = -1 \ne (-1)^2 F^{(2)}_2 = 2$.
  - For $n = 2, r = 2, p = 2, q = 2$, the Vajda and Catalan determinants equal
    $\det \begin{pmatrix} 2 & 5 \\ 5 & 13 \end{pmatrix} = 1 \ne (-1)^{2+1} (F^{(2)}_2)^2 = -4$.
  - In Example 4 (line 263), the initial list is printed as $T_1 = 1, T_2 = 2, T_3 = 4, T_5 = 7,
    \dots$ (as opposed to $T_1 = 1, T_2 = 1, T_3 = 2, \dots$ in Corollary 2); for the unshifted
    sequence $1, 2, 4, 7, \dots$ at $r = 2, p = 2, q = 2$, Identities 3 and 4 evaluate to
    $-1 \ne -2^2 = -4$, whereas both identities hold for all integers under the standard
    Tribonacci numbering $T_1 = 1, T_2 = 1, T_3 = 2, T_4 = 4, T_5 = 7, \dots$.
* **Lean counterexamples**:
  `Matrix.not_det_nStepCassiniMatrix_janjicDetFib`,
  `Matrix.not_det_nStepCassiniMatrix_detNStepFib_paper`,
  `Matrix.not_det_nStepDocagneMatrix_janjicDetFib`,
  `Matrix.not_det_nStepDocagneMatrix_detNStepFib_paper`
  (`Papers/arxiv_2201_06269/CassiniDocagne.lean`);
  `Matrix.not_det_nStepVajdaMatrix_janjicDetFib`,
  `Matrix.not_det_nStepVajdaMatrix_detNStepFib_paper`,
  `Matrix.not_det_nStepCatalanMatrix_detNStepFib_paper`,
  `Matrix.not_det_janjicDetFib_three_vajda`,
  `Matrix.not_det_janjicDetFib_three_catalan`
  (`Papers/arxiv_2201_06269/VajdaCatalan.lean`).
* **Amended theorems**: Both conventions are formalized in full:
  - Standard $n$-step Fibonacci numbering (`Int.nStepFib`, `Int.tribonacci`):
    `Matrix.det_nStepCassiniMatrix_nStepFib`, `Matrix.det_nStepDocagneMatrix_nStepFib`,
    `Matrix.det_nStepVajdaMatrix_nStepFib`, `Matrix.det_nStepCatalanMatrix_nStepFib`,
    `Matrix.det_tribonacci_vajda`, `Matrix.det_tribonacci_catalan`.
  - Section 1 determinant sequence (`Int.detNStepFib`, agreeing with `Matrix.janjicDetFib` for all
    $r \in \mathbb{N}$ via `Matrix.janjicDetFib_eq_detNStepFib`):
    `Matrix.det_nStepCassiniMatrix_detNStepFib_nat`,
    `Matrix.det_nStepDocagneMatrix_detNStepFib_nat`,
    `Matrix.det_nStepVajdaMatrix_detNStepFib_nat`,
    `Matrix.det_nStepCatalanMatrix_detNStepFib_nat` (and their bilateral `ℤ` forms).

---

### 3. Typographical Subscript `s` in Place of `n` in Corollary 3 (Catalan Matrix)

* **Compiled source location (`arXiv:2201.06269v1`)**: `main.tex`,
  Section 4, Corollary (*Catalan identity for $n$-step Fibonacci numbers*, lines 232–243,
  specifically line 240).
* **Explanation**: Setting $p = q$ in the Vajda matrix (line 227) yields $F^{(n)}_{r+p+n-2}$ in
  the $(n, n - 1)$ entry, but line 240 prints $F^{(n)}_{r+p+s-2}$ with an unbound parameter $s$
  carried over from the column-reversed matrix $C$ in Section 4 (equation (6), line 211). Taking
  $n = 3, r = 2, p = 2$ and $s = 4 \ne n$ on the standard 3-step Fibonacci sequence replaces the
  $(3, 2)$ entry $\tilde{F}^{(3)}_5 = 7$ by $\tilde{F}^{(3)}_6 = 13$ and changes the determinant
  from $-1$ to $-19 \ne -(\tilde{F}^{(3)}_2)^2 = -1$.
* **Lean counterexample**: `Matrix.not_det_nStepCatalanMatrix_unbound_s`
  (`Papers/arxiv_2201_06269/VajdaCatalan.lean`).
* **Formalized statement**: `Matrix.det_nStepCatalanMatrix_nStepFib_nat` and
  `Matrix.det_nStepCatalanMatrix_nStepFib` (`Papers/arxiv_2201_06269/VajdaCatalan.lean`).

---

### 4. Sign Exponent `(-1)^{r-p}` vs `(-1)^{r-p+1}` in Example 3, Identity 2 (Catalan Identity)

* **Compiled source location (`arXiv:2201.06269v1`)**: `main.tex`,
  Section 4, Example 3, Identity 2 (*Catalan identity*, lines 253–258):
  $$\begin{vmatrix} F_{r-p} & F_r \\ F_r & F_{p+r} \end{vmatrix} = (-1)^{r-p} \cdot F_p^2.$$
* **Explanation**: Substituting $r \mapsto r - p$ and $q = p$ into Identity 1
  ($\begin{vmatrix} F_r & F_{p+r} \\ F_{r+q} & F_{p+r+q} \end{vmatrix} = (-1)^{r+1} F_p F_q$,
  lines 246–250) gives exponent $(r - p) + 1$ rather than $r - p$, since the determinant equals
  $F_{r-p} F_{r+p} - F_r^2 = -(F_r^2 - F_{r-p} F_{r+p}) = (-1)^{r-p+1} F_p^2$. For $r = 3$ and
  $p = 1$ ($F_1 = 1, F_2 = 1, F_3 = 2, F_4 = 3$), the determinant is
  $1 \cdot 3 - 2 \cdot 2 = -1$, whereas $(-1)^{3-1} F_1^2 = 1$.
* **Lean counterexample**: `Matrix.not_det_fib_catalan_paper_sign`
  (`Papers/arxiv_2201_06269/VajdaCatalan.lean`).
* **Amended theorems**: `Matrix.det_fib_catalan` and `Matrix.det_intFib_catalan`
  (`Papers/arxiv_2201_06269/VajdaCatalan.lean`).

## Source & Attribution

* **Title**: *Cassini, d'Ocagne, and Vajda identities for $n$-step Fibonacci numbers*
* **Author**: Milan Janjić (Department for Mathematics and Informatics, University of Banja Luka,
  Republic of Srpska, Bosnia and Herzegovina)
* **Copyright**: Copyright © 2022 Milan Janjić (retained under the Creative Commons Attribution
  4.0 International license)
* **Source**: <https://arxiv.org/abs/2201.06269> (formalized version: `arXiv:2201.06269v1`,
  submitted 2022-01-17; primary subject `math.CO`)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary <https://creativecommons.org/licenses/by/4.0/> and full legal code
  <https://creativecommons.org/licenses/by/4.0/legalcode>
* **Disclaimer of Warranties**: The original paper is provided on an "as-is" and "as-available"
  basis without warranties or representations of any kind, as set forth in Section 5 of the
  Creative Commons Attribution 4.0 International Public License
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2201_06269/` (and
  `Papers/arxiv_2201_06269.lean`) together with `README.md` constitute an
  AI-generated formalization adapted and translated into Lean 4 from `arXiv:2201.06269v1`, with
  explicit bilateral integer-index extensions and statement repairs documented in `## Formalization Notes`. No
  endorsement by, or affiliation with, the original author is implied.

## Scope

Every definition, proposition, corollary, example, and numbered determinant identity in the
compiled source `arXiv:2201.06269v1` is formalized and proved in **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`). No external `megatheorem` axioms, open-conjecture
hypotheses, or unformalized sections are used, including a full linear-algebraic proof of the
introductory minor factorization theorem (Proposition 1) cited from Janjić (2012).

Because Section 1 defines $F^{(n)}_r = \det Q_r(n, \dots, n+r-1)$ ($1, 2, 4, \dots, 2^{n-1}$),
whereas the upper-triangular seed matrix in Section 2 and the Fibonacci/Tribonacci corollaries in
Sections 2–4 follow the standard $n$-step Fibonacci indexing
$\tilde{F}^{(n)}_{2-n} = \dots = \tilde{F}^{(n)}_0 = 0, \tilde{F}^{(n)}_1 = 1$ (satisfying
$F^{(n)}_r = \tilde{F}^{(n)}_{r+1}$), this formalization establishes **both** the exact paper-form
identities for `Int.nStepFib` ($\tilde{F}^{(n)}$) and the corresponding one-step shifted identities
for `Int.detNStepFib` / `Matrix.janjicDetFib` ($F^{(n)}$), over all integer indices as well as
natural-number specializations directly on `Nat.fib`. Four minor index and sign discrepancies in
the preprint are documented with compiling counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

All declarations below live inside `namespace Papers.arxiv_2201_06269`.

| Source section (`arXiv:2201.06269v1`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Sequence foundations (`§1`–`§4`) | `Papers/arxiv_2201_06269/NStepFibonacci.lean` | `Int.nStepFib`, `Int.detNStepFib`, `Int.intFib` (`Int.intFib_natCast`), `Int.tribonacci`, `LinearRecurrence.nStepLinearRecurrence`, `Int.isSolution_nStepFib` |
| `§1` Introduction (Propositions 1–3) | `Papers/arxiv_2201_06269/RecurrenceMinor.lean` | `Matrix.recurrenceCoefMatrix` ($P$), `Matrix.card_ones_col_recurrenceCoefMatrix`, `Matrix.recurrenceBlockMatrix` ($A_{n+r}$), `Matrix.minorSign_eq_compl`, `Matrix.recurrenceMinor_retainedCols_eq` (Prop. 1), `Matrix.janjicDetFib` ($F^{(n)}_r = \det Q_r$), `Matrix.janjicDetFib_eq_two_pow`, `Matrix.janjicDetFib_recurrence`, `Matrix.generalized_docagne_identity` (Prop. 2), `Matrix.recurrenceMinor_div_det_eq` and `Matrix.recurrenceMinor_paperCol_div_det_eq` (Prop. 3) |
| `§2` Cassini identity & `§3` d'Ocagne identity | `Papers/arxiv_2201_06269/CassiniDocagne.lean` | `Matrix.janjicDetFib_eq_detNStepFib`, `Matrix.nStepSeedMatrix`, `Matrix.det_nStepCassiniMatrix_nStepFib` and `Matrix.det_nStepCassiniMatrix_detNStepFib` (Prop. 4), `Matrix.det_fib_cassini` (Cor. 1), `Matrix.det_tribonacci_cassini` (Cor. 2), `Matrix.det_nStepDocagneMatrix_nStepFib` and `Matrix.det_nStepDocagneMatrix_detNStepFib` (Prop. 5), `Matrix.det_fib_docagne` (Ex. 1), `Matrix.det_tribonacci_docagne` (Ex. 2) |
| `§4` Vajda and Catalan identities | `Papers/arxiv_2201_06269/VajdaCatalan.lean` | `Matrix.nStepDocagneTransposeMatrix` ($B$), `Matrix.nStepReversedDocagneMatrix` ($C$), `Matrix.det_submatrix_finRev`, `Matrix.det_nStepVajdaMatrix_nStepFib` and `Matrix.det_nStepVajdaMatrix_detNStepFib` (Prop. 6), `Matrix.det_nStepCatalanMatrix_nStepFib` and `Matrix.det_nStepCatalanMatrix_detNStepFib` (Cor. 3), `Matrix.det_fib_vajda` (Id. 1), `Matrix.det_fib_catalan` (Id. 2), `Matrix.det_tribonacci_vajda` (Id. 3), `Matrix.det_tribonacci_catalan` (Id. 4) |
| Top-level export | `Papers/arxiv_2201_06269.lean` | Publicly re-exports all four modules above |

## Building and Verifying

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2201_06269
```
