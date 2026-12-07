# Formalization of *On the irreducible representations of the Jordan triple system of $p \times q$ matrices*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hader A. Elgendy, *On the irreducible representations of the Jordan triple
system of $p \times q$ matrices* (`arXiv:2202.02517`, submitted 2022-02-05, DOI
`10.24330/ieja.1226320`), inside namespace `Papers.arxiv_2202_02517`.

## Formalization Notes

Source version: `arXiv:2202.02517` (submitted 2022-02-05, single compiled file
`Jpqxx2New.tex`).

### 1. Missing factor $G_{1,1}$ in the printed formula of Lemma 3.4

- **Location**: `Jpqxx2New.tex`, Lemma 3.4,
  line 464 (`arXiv:2202.02517`).
- **Note**: The statement of Lemma 3.4 writes the basis element of the center
  $\mathfrak{C}(\mathcal{U}(\mathcal{J}_{\mathbb{F}}))$ as
  $$e_{\mathrm{printed}} = (1 - q)\,G_{1,1} G_{1,j} G_{1,j} + (1 - p)\,G_{1,1} G_{1,1} G_{t,1} G_{t,1}
    + \sum_{i=2}^{p} G_{i,1} G_{i,1} + \sum_{s=1}^{q} G_{1,s} G_{1,s},$$
  omitting one factor of $G_{1,1}$ in the leading term. In the proof immediately following
  (lines 470–472), the sum $\sum_{i=1}^{p+q} A_{i,i}$ is expanded correctly and yields
  $(1 - q)\,G_{1,1} G_{1,1} G_{1,j} G_{1,j}$ as the leading term. Under the isomorphism
  $\widehat{\Theta}: \mathcal{U}(\mathcal{J}_{\mathbb{F}}) \xrightarrow{\sim}
  M_{(p+q) \times (p+q)}(\mathbb{F})$, the cubic term $G_{1,1} G_{1,j} G_{1,j}$ maps to the
  off-diagonal matrix unit $\mathbb{E}_{p+1, 1}$, whereas $G_{1,1} G_{1,1} G_{1,j} G_{1,j}$ maps to
  the diagonal matrix unit $\mathbb{E}_{1, 1}$. Consequently, the $(p+1, 1)$ entry of
  $\widehat{\Theta}(e_{\mathrm{printed}})$ equals $1 - q \neq 0$ for any $q > 1$ over a field of
  characteristic $0$, so $e_{\mathrm{printed}}$ is not central.
- **Formal counterexample**: `Papers.arxiv_2202_02517.printedCenterElem` and
  `Papers.arxiv_2202_02517.printedCenterElem_not_mem_center` in
  `Papers/arxiv_2202_02517/Center.lean` (instantiated concretely on $F = \mathbb{Q}$, $p = 2$,
  $q = 3$ in `Papers.arxiv_2202_02517.printedCenterElem_not_mem_center_rat_2_3`).
- **Amended formalization**: `Papers.arxiv_2202_02517.centerBasisElem` uses the quartic leading
  term $(1 - q)\,G_{0,0} G_{0,0} G_{0,j} G_{0,j}$ (in 0-based indexing) matching line 472 of the
  proof, and `centerBasisElem_eq_envelopeOne`, `centerBasisElem_mem_center`,
  `unique_nonzero_central_idempotent`, `centerBasis`, and `finrank_center` establish the full
  conclusion of Lemma 3.4.

### 2. Omitted irreducibility hypothesis in the statement of Corollary 3.3

- **Location**: `Jpqxx2New.tex`, Corollary 3.3,
  line 429 (and the first sentence of its proof on line 438) (`arXiv:2202.02517`).
- **Note**: Although the Abstract (line 41) and Introduction (line 66) explicitly state that
  $\mathcal{J}_{\mathbb{F}}$ has only one nontrivial **irreducible** representation up to
  equivalence, the printed statement of Corollary 3.3 omits the word "irreducible" and asserts that
  $\mathcal{J}_{\mathbb{F}}$ has only one nontrivial representation up to equivalence. Without
  irreducibility, direct sums of copies of $\Theta$—in particular, $\Theta \oplus \Theta$ on
  $\mathbb{F}^{p+q} \times \mathbb{F}^{p+q}$—are nontrivial representations of
  $\mathcal{J}_{\mathbb{F}}$ of dimension $2(p+q) \neq p+q$, hence inequivalent to $\Theta$.
- **Formal counterexample**: `Papers.arxiv_2202_02517.stdRepDirectSum`,
  `Papers.arxiv_2202_02517.isJordanTripleRep_stdRepDirectSum`,
  `Papers.arxiv_2202_02517.stdRepDirectSum_ne_zero`, and
  `Papers.arxiv_2202_02517.not_repEquiv_stdRepDirectSum_stdRep` in
  `Papers/arxiv_2202_02517/Representations.lean` (instantiated concretely on $F = \mathbb{Q}$,
  $p = 2$, $q = 3$ in `Papers.arxiv_2202_02517.intended_domain_representations_rat_2_3`).
- **Amended formalization**: `Papers.arxiv_2202_02517.isIrreducibleRep_stdRep` proves that
  $\Theta$ is irreducible, and `Papers.arxiv_2202_02517.repEquiv_stdRep_of_isIrreducibleRep`
  proves that every nontrivial irreducible representation of $\mathcal{J}_{\mathbb{F}}$ (on any
  $F$-vector space, without a priori finite-dimensionality) is equivalent to $\Theta$.

## Source & Attribution

- **Title**: *On the irreducible representations of the Jordan triple system of $p \times q$ matrices*
- **Author(s)**: Hader A. Elgendy
- **Copyright**: Copyright © 2022 Hader A. Elgendy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.02517 (`arXiv:2202.02517v2`); DOI: https://doi.org/10.24330/ieja.1226320; arXiv math.RT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, intermediate identities, main theorems, corollaries, and formalization notes counterexamples
  from the compiled source `Jpqxx2New.tex` (`arXiv:2202.02517`) are
  formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
  with zero `sorry`s and no additional axioms.
- Several algebraic results hold in strictly greater generality than stated in the paper and are
  formalized at their natural level of generality:
  - The identity and matrix-isomorphism results (`Identities.lean`, `MatrixUnits.lean`,
    `MatrixIso.lean`, and the ring-level parts of `Center.lean`) hold over any commutative ring `F`
    with `[Invertible (2 : F)]`, and the field-level results (`isSemisimpleRing_universalEnvelope`,
    `isIrreducibleRep_stdRep`, `repEquiv_stdRep_of_isIrreducibleRep`, `finrank_center`) hold over any
    field `F` with `[Invertible (2 : F)]` (which includes every field of characteristic $0$).
  - Every result holds for all $p, q > 1$ without requiring $p \neq q$.
  - `repEquiv_stdRep_of_isIrreducibleRep` establishes equivalence with the standard
    $(p+q)$-dimensional representation for every nontrivial irreducible representation on an
    arbitrary $F$-vector space $V$, without assuming a priori that $V$ is finite-dimensional.
- Two discrepancies between the printed statements and the mathematics of `arXiv:2202.02517`
  (the omitted "irreducible" qualifier in the statement of Corollary 3.3, and a missing $G_{1,1}$
  factor in the printed formula of Lemma 3.4) are amended in the main theorems and accompanied by
  formal counterexamples to the verbatim printed statements; see `## Formalization Notes` for details.

## Modeling Conventions

- Indices are 0-based: the paper's index sets $\Omega_1 = \{1, \dots, p\}$,
  $\Omega_2 = \{1, \dots, q\}$, and $\Omega_3 = \{p+1, \dots, p+q\}$ are represented by
  `Fin p` (embedded via `Fin.castAdd q`), `Fin q`, and `Fin q` (embedded via `Fin.natAdd p`), so
  the distinguished index $1$ corresponds to `0 : Fin p` or `0 : Fin q`, and $p + 1$ corresponds to
  `Fin.natAdd p 0`.
- The universal associative envelope $\mathcal{U}(\mathcal{J}_{\mathbb{F}}) = \mathfrak{F}/I$ is
  constructed as the quotient of the **non-unital** free associative $F$-algebra
  `NonUnitalFreeAlgebra F (Fin p × Fin q)` by the two-sided ideal generated by the Jordan triple
  relations. (The unital free-algebra quotient would have dimension $(p+q)^2 + 1 \cong F \times
  M_{p+q}(F)$ due to the zero Jordan triple homomorphism.) The element $e = \sum_a A_{a,a}$ is then
  proved to be a two-sided multiplicative identity in $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$,
  giving both the non-unital algebra isomorphism `universalEnvelopeEquivMatrix` and the unital
  algebra isomorphism `universalEnvelopeAlgEquivMatrix`.

## Section-to-Module Mapping

| Source section / result (`Jpqxx2New.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (Jordan triple systems, representations, irreducibility, specialty) | `Papers/arxiv_2202_02517/Defs.lean`, `MatrixIso.lean` | `assocTriple`, `rectTriple`, `rectTriple_comm`, `rectTriple_fundamental`, `IsJordanTripleHom`, `IsJordanTripleRep`, `IsInvariantSubspace`, `IsIrreducibleRep`, `RepEquiv`, `IsSpecialJordanTriple`, `isSpecialJordanTriple_rectMatrix` |
| Section 2 (Definitions 2.1–2.2, Notation 2.3, $\mathcal{U}(\mathcal{J}_{\mathbb{F}}) = \mathfrak{F}/I$, universal property) | `Papers/arxiv_2202_02517/Defs.lean` | `rectBasisUnit`, `rectTriple_rectBasisUnit`, `phi`, `relSet`, `relIdeal`, `UniversalEnvelope`, `pi`, `iota`, `gen`, `gen_triple_rel`, `liftNonUnitalAlgHom`, `nonUnitalAlgHom_ext` |
| Section 2.1, Lemma 2.4 (, `(I)`–`(VIII)`) | `Papers/arxiv_2202_02517/Identities.lean` | `gen_cube`, `gen_mul_eq_zero`, `gen_mul_same_row`, `gen_mul_same_col`, `gen_row0_triple_eq_zero`, `gen_col0_triple_eq_zero`, `gen_00_mul_col0_sq`, `gen_col0_sq_mul_00` |
| Section 2.1, Remark 2.5 | `Papers/arxiv_2202_02517/Identities.lean` | `gen_00_mul_col0_sq_indep`, `gen_col0_sq_mul_00_indep`, `gen_row0_sq_mul_00_indep`, `gen_00_mul_row0_sq_indep` |
| Section 2.1, Corollary 2.6 (, `(I)`–`(VIII)`) | `Papers/arxiv_2202_02517/Identities.lean` | `gen_row0_mul_00_sq_mul_row0`, `gen_col0_mul_00_sq_mul_col0`, `gen_row0_mul_row0_sq_mul_00`, `gen_00_sq_mul_row0_sq_mul_00`, `gen_row0_sq_mul_00_sq_mul_row0`, `gen_00_sq_mul_row0_sq_mul_00_mul_col0`, `gen_00_mul_row0_sq_mul_row0`, `gen_col0_mul_00_mul_row0_sq` |
| Section 3, Theorem 3.1 (, matrix units $A_{i,k}$) | `Papers/arxiv_2202_02517/MatrixUnits.lean` | `matUnit`, `matUnit_mul`, `gen_eq_matUnit_add` |
| Section 3, Theorem 3.1 (, isomorphism $\mathcal{U}(\mathcal{J}_{\mathbb{F}}) \cong M_{p+q}(\mathbb{F})$) | `Papers/arxiv_2202_02517/MatrixIso.lean` | `stdMatrixHom`, `toMatrixHom`, `fromMatrixHom`, `universalEnvelopeEquivMatrix`, `envelopeOne`, `envelopeRing`, `envelopeAlgebra`, `universalEnvelopeAlgEquivMatrix` |
| Section 3, Corollary 3.2 (semisimplicity of $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$) | `Papers/arxiv_2202_02517/MatrixIso.lean` | `isSemisimpleRing_universalEnvelope` |
| Section 3, Corollary 3.3 (, uniqueness of nontrivial irreducible representation) | `Papers/arxiv_2202_02517/Representations.lean` | `stdRep`, `isJordanTripleRep_stdRep`, `stdRep_ne_zero`, `isIrreducibleRep_stdRep`, `repEquiv_stdRep_of_isIrreducibleRep`, `stdRepDirectSum`, `not_repEquiv_stdRepDirectSum_stdRep` |
| Section 3, Lemma 3.4 (, center of $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$) | `Papers/arxiv_2202_02517/Center.lean` | `centerBasisElem`, `centerBasisElem_eq_envelopeOne`, `mem_center_iff_exists_smul_envelopeOne`, `unique_nonzero_central_idempotent`, `centerLinearEquiv`, `centerBasis`, `finrank_center`, `printedCenterElem`, `printedCenterElem_not_mem_center` |

## Entrypoint

Import `Papers.arxiv_2202_02517` (`Papers/arxiv_2202_02517.lean`) to access all formalized
definitions, theorems, and counterexamples.
