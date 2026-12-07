# Spectrum of the Transposition Graph (`arXiv:2204.03153v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Spectrum of the Transposition graph* by Elena V. Konstantinova and Artem
Kravchuk (`arXiv:2204.03153v1`), formalized inside `namespace Papers.arxiv_2204_03153` and
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record one typographical note encountered while formalizing Elena V. Konstantinova and
Artem Kravchuk, *"Spectrum of the Transposition graph"*, `arXiv:2204.03153v1`
(`main.tex`, DOI: `https://doi.org/10.1016/j.laa.2022.08.033`),
under standard Lean axioms.

### 1. Theorem 1 (, `main.tex:92-93`) — Unbound Index `i` in `(k - i)!`

- **Compiled source text (`arXiv:2204.03153v1`, `main.tex:92-93`)**:
  > *"The Transposition graph $T_n, n\geqslant 2,$ is an integral graph such that its largest
  > eigenvalue is $\frac{n(n-1)}{2}$ with multiplicity $1$; its second largest eigenvalue is
  > $\frac{n(n-3)}{2}$ with multiplicity $(n-1)^2$; and for any $k, 3\leqslant k \leqslant n$, the
  > value $\frac{n(n-2k+1)}{2}$ is an eigenvalue of $T_n$ with multiplicity at least
  > $\frac{n!}{n(n-k)!(k-i)!}$."*

- **Note**:
  In the denominator of the multiplicity lower bound $\frac{n!}{n(n-k)!(k-i)!}$, the symbol $i$ is
  not bound anywhere in the statement and is a typographical misprint for $1$, i.e.
  $\frac{n!}{n(n-k)!(k-1)!} = \binom{n-1}{k-1}$. In Kalpakis and Yesha (*Networks* **29** (1997),
  69–76, Lemma 3), the hook partition $(n - k + 1, 1^{k-1}) \vdash n$ has irreducible character
  degree $\chi_{(n-k+1, 1^{k-1})}(I_n) = \frac{n!}{n(n-k)!(k-1)!} = \binom{n-1}{k-1}$ by the
  hook-length formula, and therefore contributes
  $\left(\frac{n!}{n(n-k)!(k-1)!}\right)^2 \ge \frac{n!}{n(n-k)!(k-1)!}$ to the multiplicity of
  the eigenvalue $\frac{n(n-2k+1)}{2}$ via Zieschang's multiplicity formula.

- **Counterexample to arbitrary $i$ on the intended domain**:
  For $n = 3 \ge 2$ and $k = 3$ ($3 \le k \le n$), the hook eigenvalue is
  $\frac{3(3 - 6 + 1)}{2} = -3$, which has exact multiplicity $1$ in $T_3$ (achieved solely by the
  sign partition $(1, 1, 1)$ of degree $1$). Evaluating $\frac{n!}{n(n-k)!(k-i)!}$ at $i = 2$ gives
  $\frac{3!}{3 \cdot 0! \cdot 1!} = 2 > 1$. This concrete witness is verified under standard Lean
  axioms in `Papers.arxiv_2204_03153.erratum_kalpakis_yesha_unbound_index_counterexample`
  (`Papers/arxiv_2204_03153/HookSpectrum.lean`).

- **Formalized statement**:
  In `Papers.arxiv_2204_03153.hook_eigenvalue_mem_and_multiplicity_ge` and
  `Papers.arxiv_2204_03153.kalpakis_yesha_transposition_spectrum`
  (`Papers/arxiv_2204_03153/HookSpectrum.lean`), `(k - i)!` is written with the intended factor
  `(k - 1)!`, proving both the sharp squared hook-degree lower bound
  `(n.factorial / (n * (n - k).factorial * (k - 1).factorial)) ^ 2 ≤ mul(...)` and the linear lower
  bound `n.factorial / (n * (n - k).factorial * (k - 1).factorial) ≤ mul(...)` for all $n \ge 2$
  and $3 \le k \le n$.

## Source & Attribution

- **Title**: *Spectrum of the Transposition graph*
- **Author(s)**: Elena V. Konstantinova, Artem Kravchuk
- **Copyright**: Copyright © 2022 Elena V. Konstantinova, Artem Kravchuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.03153 (`arXiv:2204.03153v1`); DOI: https://doi.org/10.1016/j.laa.2022.08.033; *Linear Algebra and its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, corollary, and numbered equation in Sections 1–4 of the compiled source
`main.tex` (`arXiv:2204.03153v1`) is formalized and proved inside
`namespace Papers.arxiv_2204_03153`. Section 5 (*Discussions and further research*) consists of
open questions and computational tables for small $n$ rather than theorem statements. One
typographical misprint in Theorem 1 (, `(k - i)!` for `(k - 1)!`) is documented
with a counterexample in `## Formalization Notes`.

## Module Overview & Source Correspondence

| Module | Contents & Source Labels (`main.tex`) |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2204_03153/Defs.lean) | Transposition graph $T_n$ (`transpositionGraph`), normality, $\binom{n}{2}$-regularity, connectedness, bipartiteness, spectral symmetry, Zieschang's Normal Cayley Graph Spectrum Theorem (`Theorem 3`, , , ), transposition character-ratio formula, partition eigenvalue formula and integrality of $T_n$. |
| [`PartitionBounds.lean`](Papers/arxiv_2204_03153/PartitionBounds.lean) | Dominance monotonicity of partition eigenvalues, last-part quadratic upper bound, Frame–Robinson–Thrall hook-length degree formula, and row-length partition constructor (`mkPartitionOfRowLens`). |
| [`HookSpectrum.lean`](Papers/arxiv_2204_03153/HookSpectrum.lean) | Hook partitions $(n - k + 1, 1^{k-1}) \vdash n$, Specht degrees $\binom{n-1}{k-1} = \frac{n!}{n(n-k)!(k-1)!}$, hook dominance, Kalpakis–Yesha Spectrum Theorem (`Theorem 1`, ), and `T_3` counterexample for the unbound index in `(k - i)!`. |
| [`SmallEigenvalues.lean`](Papers/arxiv_2204_03153/SmallEigenvalues.lean) | Zero-eigenvalue partitions (`Lemma 1`, ), $0 \in \mathrm{Spec}(T_n) \iff n \ne 2$ (`Corollary 1`, ), unit-eigenvalue partitions (`Lemma 2`, `main.tex:177-179`), odd/even $\lambda$-eigenvalue partition families (`Lemma 3`, ; `Lemma 4`, ), and contiguous integer intervals around zero (`Theorem 2`, , , ). |
| [`ThirdFourthEigenvalues.lean`](Papers/arxiv_2204_03153/ThirdFourthEigenvalues.lean) | Partition ordering and hook-length multiplicity for $(n - 2, 2)$ (`Theorem 4`, , , ) and $(n - 2, 1, 1)$ (`Theorem 5`, , , , , , ), plus $n = 6$ sharpness and $T_7$ top-four spectrum checks. |
