# Formalization of `arXiv:2211.06851v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yasmine Fittouhi and Anthony Joseph, *The composition tableau and
reconstruction of the canonical Weierstrass section for parabolic adjoint action in type A*
(`arXiv:2211.06851v1`, DOI: `10.1016/j.jalgebra.2023.04.030`).

## Source & Attribution

- **Title**: *The composition tableau and reconstruction of the canonical Weierstrass section for parabolic adjoint action in type A*
- **Author(s)**: Yasmine Fittouhi, Anthony Joseph
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2211.06851 (`arXiv:2211.06851v1`); DOI: https://doi.org/10.1016/j.jalgebra.2023.04.030; Journal of Algebra
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This package formalizes all definitions, constructions, lemmas, propositions, theorems,
corollaries, worked examples (including the $23 \times 23$ worked example and Figures 1–3 of §8),
and repairable source discrepancies from `main.tex`
(`arXiv:2211.06851v1`). General paper-independent foundations on affine Weierstrass sections,
complex submersion criteria, derived parabolic subgroups, and Benlolo–Sanderson invariants are
provided in `PaperLib` and reused directly.

Four minor repairable discrepancies in the compiled source (Lemma 4.6.1 and worked examples in
§§3.2, 4.9, 5.3.2) are documented with formal counterexamples and sharp repairs under
[Formalization Notes](#formalization-notes) below; all downstream results in the paper hold and
are proved in full under standard Lean axioms.

## Formalization Notes

Every minor statement or example discrepancy below is repairable; all downstream results in
`main.tex` (`arXiv:2211.06851v1`) hold and are proved in full under
standard Lean axioms.

1. **Lemma 4.6.1** (`main.tex:544`, `arXiv:2211.06851v1`):
   - *Compiled statement*: Let $b$ be a right-extremal box occurring in a right-extremal column
     $C_i$ of $\mathscr{D}$ in row $R_j$, with entry $r$. Then in $\mathscr{T}'$, the entry $r$
     occurs in row $R_j$ in all columns to the right of $C_i$.
   - *Discrepancy*: The hypothesis $b \in C_i^L$ (`IsInLowerPart c i b`) is omitted. As noted in
     Remark 3.6 (`main.tex:451`), a staircase left box $b(\mathscr{S}) \in C_i \setminus C_i^L$
     can be right-extremal inside a right-extremal column $C_i$ while moving downward in
     $\mathscr{T}'$.
   - *Formal counterexample*: `Papers.arxiv_2211_06851.comp121_not_flat_without_lowerPart`
     (`Papers/arxiv-2211.06851/StaircaseClassification.lean`) proves that for the composition
     $(1, 2, 1)$, box $b(2) \in C_2 \cap R_1$ is right-extremal in the right-extremal column $C_2$,
     yet in $\mathscr{T}'$ its entry lies in $C_3 \cap R_2$ rather than $C_3 \cap R_1$.
   - *Sharp repair*: `Papers.arxiv_2211_06851.compTableauPrime_eq_some_of_rightExtremal_lowerPart`
     adds the sharp hypothesis `IsInLowerPart c i b`.

2. **Example in §3.2** (`main.tex:309`, `arXiv:2211.06851v1`):
   - *Compiled statement*: For the composition $(2, 2, 1, 1)$, the lines labelled by $\ast$ are
     listed as $\ell_{2,3}, \ell_{5,6}$.
   - *Discrepancy*: Box $b(2) \in C_1 \cap R_2$ is joined by a $\ast$-line to $b(4) \in C_2 \cap R_2$
     (the bottom box of the neighbouring column $C_2$ of equal height $2$), not to
     $b(3) \in C_2 \cap R_1$.
   - *Formal counterexample & repair*: `Papers.arxiv_2211_06851.example2211_not_starLine_2_3` and
     `Papers.arxiv_2211_06851.example2211_starLine_iff`
     (`Papers/arxiv-2211.06851/WorkedExamples.lean`).

3. **Examples in §4.9** (`main.tex:691, 695`, `arXiv:2211.06851v1`):
   - *Compiled statement*: For $(2, 1, 1, 2, 2)$ (`main.tex:691`), the second column staircase is
     written as "$C_4, C_5$"; for $(2, 1, 1, 2, 1)$ (`main.tex:695`), the first column staircase is
     written as "$C_2, C_4$".
   - *Discrepancy*: For $(2, 1, 1, 2, 2)$, columns $C_4$ and $C_5$ both have height $2$, so the
     second column staircase consists solely of $\{C_5\}$ (with left-neighbour box
     $b(6) \in C_4 \cap R_2$). For $(2, 1, 1, 2, 1)$, column $C_2$ has height $1$ with no left
     neighbour of height $1$ (since $c_1 = 2$), so $C_2$ does not belong to any column staircase;
     the first staircase is $\{C_3, C_4\}$.
   - *Formal counterexample & repairs*:
     `Papers.arxiv_2211_06851.example21121_col2_no_leftNeighbour`,
     `Papers.arxiv_2211_06851.example21122_tableau_and_lines`, and
     `Papers.arxiv_2211_06851.example21121_tableau_and_staircases`
     (`Papers/arxiv-2211.06851/WorkedExamples.lean`).

4. **Example in §5.3.2** (`main.tex:799`, `arXiv:2211.06851v1`):
   - *Compiled statement*: For the palindromic composition $(m, m - 1, \ldots, 1, 1, 2, \ldots, m)$,
     after noting that $b(m(m + 1)/2)$ is joined to $C \cap R_{m+1}$, the text writes
     "This translates to $r_{m+1} = 1$."
   - *Discrepancy*: The value of the composition map at row $m + 1$ is $r_{m+1} = m(m + 1)/2$,
     not $1$ (for $m = 2$, $r_3 = b(3) \neq b(1)$).
   - *Formal counterexample & repair*:
     `Papers.arxiv_2211_06851.example2112_compMap_row3_ne_zero` and
     `Papers.arxiv_2211_06851.example2112_palindromic_staircase`
     (`Papers/arxiv-2211.06851/WorkedExamples.lean`).

5. **Lemma 6.4(ii)(a)** (`main.tex:1086`, `arXiv:2211.06851v1`):
   - *Compiled statement*: For $b(t) \in C' \cap R_u$ with preceding column $C$, Case (a) states
     that if the entry $s \in C \cap R_u$ does not occur in $\mathscr{T}(\infty)$ in
     $R_{u+1} \cap C'$, then the left-going $1$-line to $b(t)$ starts at $b(s)$.
   - *Discrepancy*: The statement omits the tacit precondition that $C$ exists
     ($0 < \mathrm{col}(b(t))$) and that $C \cap R_u$ is occupied by an entry $s$ in
     $\mathscr{T}(\infty)$ (compare §6.4(ii)(b), `main.tex:1090`); for example, in $(1, 2, 1)$ box
     $3 \in C_2 \cap R_2$ has empty $C_1 \cap R_2$ in $\mathscr{T}(\infty)$.
   - *Sharp formalization*: `Papers.arxiv_2211_06851.oneLine_to_iff_cases`
     (`Papers/arxiv_2211_06851/LinesAndTableau.lean`) makes explicit both `0 < (colOf c b).val`
     and `compTableauInf c j u = some a`.

## Module Structure

### Shared `PaperLib` Foundations

- `PaperLib/Algebra/Lie/ParabolicAdjoint/WeierstrassSection.lean`: Affine restriction
  homomorphism, `MvPolynomial.IsWeierstrassSection`, invariant nilfibre characterization, and the
  complex submersion criterion for Weierstrass sections and polynomial invariant rings.
- `PaperLib/Algebra/Lie/ParabolicAdjoint/BenloloSanderson.lean`: Parabolic nilradical
  $\mathfrak{m}$, derived parabolic Lie algebra $\mathfrak{p}'$ and subgroup $P' \le GL_n$,
  Benlolo–Sanderson invariants $I_{p,q} \in R[\mathfrak{m}]^{P'}$, homogeneity, and top-submatrix
  determinant evaluation.

### Paper Modules (`Papers/arxiv-2211.06851/`)

Exported by `Papers/arxiv-2211.06851.lean` inside `namespace Papers.arxiv_2211_06851`:

| Module | Sections (`main.tex`) | Key Formalized Results |
| :--- | :--- | :--- |
| `CompositionTableau.lean` | §§2.1, 4.7–4.8 | Diagrams, $\preceq$ order, $\mathscr{T}(\infty)$ algorithm & recurrence, semistandardness (Lemma 4.8), mirror tableau |
| `LinesAndTableau.lean` | §§2.2, 5.10, 6.1–6.5 | Column blocks, slice $e + V$, VS quadruplets, $\ast$-lines (Lemma 6.2), $1$-lines (Lemma 6.4), dotted lines (Lemma 6.5) |
| `PrefixStabilisation.lean` | §§2.3–2.4, 3.1–3.2, 5.2–5.4 | Prefix restriction, Lemma 5.2, `compMap`, stabilisation (Lemma 5.3.2), §5.4 summary, staircase definitions |
| `ColumnStaircases.lean` | §§3.3–3.4, 3.6, 4.1–4.6, 4.9 | Tall rightmost columns (Lemma 3.3), distinct heights (Lemma 3.4), extremality preservation (Lemma 4.3), Cor. 4.4, staircase profiles (Lemma 4.6.2), combinatorial $\mathscr{T}'$ (§4.2) & $\mathscr{T}(\infty) = \mathscr{T}'$ (Prop. 4.9) |
| `StaircaseClassification.lean` | §§3.5–3.7, 4.1, 4.6 | Lower parts (Lemma 3.5.2), replacement chains (Prop. 3.5.3, Def. 3.5.4), classification (Thm. 3.6), Cor. 4.1, Lemma 4.6.1 repair & counterexample, §4.6.3 |
| `WindowLines.lean` | §§5.5–5.6 | Window predicates $R^t[C_p, C_q]$, Corollaries 5.5.1–5.5.3, Corollary 5.6.1, Lemma 5.6.2, adjacent staircases (§5.6.3) |
| `CompositeLines.lean` | §§5.7–5.9 | Disjoint composite line families (Prop. 5.7, Thm. 5.8), restriction of Benlolo–Sanderson invariants to $e + V$ |
| `StandardRichardson.lean` | §5.9 | Standard horizontal Richardson element and trace annihilator codimension bound |
| `ParabolicConjugation.lean` | §5.9 | Constructive block-upper-triangular conjugation from `stdRichardson` to `zOne = e + ι(1)` |
| `WeierstrassReconstruction.lean` | §§1.1–1.4, 5.9 | `isWeierstrassSection_canonical`, `bijective_aeval_bsInvariantGen`, `eCoord_mem_invariantNilfibre`, `orbit_inter_invariantNilfibre_canonical`, `comp121_weierstrass_witness` |
| `WorkedExamples.lean` | §§3.2, 3.6–3.7, 4.9, 5.3.2, 5.6.3, 5.8, §8 | All compiled worked examples (including §8 $23 \times 23$ Figures 1–3) and discrepancy witnesses |
