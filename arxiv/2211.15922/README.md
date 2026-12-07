# Formalization of *The Sheaf Representation of Residuated Lattices* (`arXiv:2211.15922v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Huarong Zhang and Dongsheng Zhao,
*"The Sheaf Representation of Residuated Lattices"*, `arXiv:2211.15922v2`.

## Source & Attribution

- **Title**: *The Sheaf Representation of Residuated Lattices*
- **Authors / Creators**: Huarong Zhang and Dongsheng Zhao
- **Source**: https://arxiv.org/abs/2211.15922 (`arXiv:2211.15922v2`; published in *Electronic Notes
  in Theoretical Informatics and Computer Science*, Volume 2 — Proceedings of ISDT 9, March 21,
  2023, `entics:10399`, DOI: https://doi.org/10.46298/entics.10399; staged source
  `The_sheaf_representations_of_residuated_lattices.tex`)
- **Copyright**: Copyright © 2022–2023 H. Zhang, D. Zhao (retained from the supplied source notice).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the original work is provided
  "as-is" and "as-available", without warranties or representations of any kind.
- **Modifications & Non-Endorsement**: The Lean 4 modules in `Papers/arxiv_2211_15922.lean` and
  `Papers/arxiv_2211_15922/*.lean`, together with this `README.md` and [Formalization Notes](#formalization-notes),
  are an AI-generated formalization adapted from the source paper. Nothing in this adaptation
  constitutes or implies any connection with, sponsorship by, or endorsement by the original
  authors or licensors.

## Scope & Foundational Status

- **Complete coverage under standard Lean axioms**: Every formalizable definition, remark, lemma,
  proposition, corollary, theorem, and example in Sections 2 and 3 of `arXiv:2211.15922v2` is
  formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
  No megatheorems and no open-conjecture assumptions are used; in particular, Cretan–Jeflea's
  quotient residuated lattice lemma (Lemma 2.6) and Zorn prime-filter separation lemma (Lemma 3.15)
  are proved from scratch.
- **Canonical upstream carrier reuse**: Reuses `BoundedCommResiduatedLattice` and its canonical
  instances (`PUnit`, `Bool`, `Prod`, `Pi`, `MVAlgebra.AsResiduatedLattice`,
  `BLAlgebra.toBoundedCommResiduatedLattice`, `BooleanAlgebra.toBoundedCommResiduatedLattice`,
  `HeytingAlgebra.toBoundedCommResiduatedLattice`) from `PaperLib.Logic.ResiduatedIdeal.Basic`,
  as well as `Order.WayBelow` from `PaperLib.Order.Frame.Regular`.
- **Problem 3.19 (open question for future work)**: Section 3 concludes with Problem 3.19 asking for
  which residuated lattices $L$ the canonical representation $\varphi : L \to \Gamma(\mathrm{Spec}(L), E_L)$
  is surjective. In addition to the paper's general injectivity theorem (Theorem 3.18),
  [`CanonicalSheaf.lean`](Papers/arxiv_2211_15922/CanonicalSheaf.lean) proves surjectivity (hence bijectivity) whenever
  $\mathrm{Spec}(L)$ is a subsingleton (covering simple/Archimedean MV-algebras such as $[0, 1]$)
  and for every complemented bounded commutative residuated lattice
  (`canonicalSectionHom_bijective_of_complemented`), in particular every Boolean algebra
  (`canonicalSectionHom_bijective_of_booleanAlgebra`).
- **Formalization notes**: All theorem, proposition, lemma, and corollary statements hold
  unconditionally as stated. Two minor notes — the inclusion of the minimal prime filter $\{1\}$ in
  the five-element lattice of Example 2.16 and an intermediate intersection-image formula in step
  (ii) of the proof of Theorem 3.10 — are documented with compiling witnesses in
  [Formalization Notes](#formalization-notes).

## Module Architecture & Source Correspondence

All paper declarations live inside `namespace Papers.arxiv_2211_15922` (reusing canonical
upstream carriers from `Mathlib` and `PaperLib`), exported through
[`Papers/arxiv_2211_15922.lean`](Papers/arxiv_2211_15922/).

| Module | Source items (`The_sheaf_representations_of_residuated_lattices.tex`) | Key Lean declarations (`Papers.arxiv_2211_15922.*`) |
| :--- | :--- | :--- |
| [`FilterQuotient.lean`](Papers/arxiv_2211_15922/FilterQuotient.lean) | Sec. 2: Defs. 2.1–2.2, Thm. 2.3, Rems. 2.4–2.5, Lem. 2.6, Rem. 2.7; Sec. 3: Def. 3.5 | `ResiduatedLatticeHom`, `ResiduatedLatticeEquiv`, `IsResiduatedFilter`, `isResiduatedFilter_of_one_mem_and_mp`, `ResiduatedFilter`, `ResiduatedFilter.wayBelow_principal_self`, `ResiduatedFilter.principal_inf_principal`, `ResiduatedFilter.Quotient` |
| [`PrimeSpectrum.lean`](Papers/arxiv_2211_15922/PrimeSpectrum.lean) | Sec. 2: Def. 2.8, Lems. 2.9–2.11, Thm. 2.12, Rem. 2.13, Thm. 2.14, Prop. 2.15; Sec. 3: Lems. 3.8 & 3.15, Prop. 3.16, Cor. 3.17 | `exists_topologicalSpace_isTopologicalBasis_iff`, `ResiduatedFilter.IsPrime`, `ResiduatedFilter.isPrime_iff_inf_le`, `PrimeSpectrum`, `PrimeSpectrum.instTopologicalSpace`, `PrimeSpectrum.isTopologicalBasis_range_basicOpen`, `PrimeSpectrum.germsFilter`, `PrimeSpectrum.germsOpen`, `PrimeSpectrum.isOpen_germsOpen`, `ResiduatedFilter.exists_prime_ge_notMem`, `PrimeSpectrum.iInter_coe_eq_singleton_one`, `PrimeSpectrum.iInter_germsFilter_eq_singleton_one` |
| [`SheafSpace.lean`](Papers/arxiv_2211_15922/SheafSpace.lean) | Sec. 3: Defs. 3.1, 3.3, 3.6, Rems. 3.2 & 3.4, Lem. 3.7 | `SheafSpace`, `SheafSpace.Stalk`, `SheafSpace.SectionOver`, `SheafSpace.GlobalSection`, `SheafSpace.evalStalkHom`, `SheafSpace.IsSheafRepresentation`, `SheafRepresentation`, `SheafSpace.constant` |
| [`CanonicalSheaf.lean`](Papers/arxiv_2211_15922/CanonicalSheaf.lean) | Sec. 3: Thms. 3.9–3.10, Prop. 3.11, Cor. 3.12, Prop. 3.13, Thms. 3.14 & 3.18, Prob. 3.19 partial criteria | `EtaleTotal`, `etaleProj`, `etaleBasicOpen`, `isTopologicalBasis_etaleBasis`, `isLocalHomeomorph_etaleProj`, `isTopologicalBasis_etaleFiberBasis`, `continuous_etaleFiberMul`, `canonicalSheafSpace`, `hatSection`, `hatZeroSection`, `hatOneSection`, `canonicalSectionHom`, `canonicalSectionHom_injective`, `isSheafRepresentation_canonicalSectionHom`, `canonicalSheafRepresentation`, `canonicalSectionHom_bijective_of_complemented`, `canonicalSectionHom_bijective_of_booleanAlgebra` |
| [`Examples.lean`](Papers/arxiv_2211_15922/Examples.lean) | Sec. 2: Examples 2.16 & 2.17 + finite non-idempotent Łukasiewicz witnesses | `FiveElemDiamondTop`, `FiveElemDiamondTop.filters_univ`, `FiveElemDiamondTop.primeSpectrum_ne_pair`, `FiveElemDiamondTop.primeSpectrum_eq_triple`, `FourElemDiamond`, `FourElemDiamond.equivBoolProd`, `FourElemDiamond.primeSpectrum_eq_pair`, `ThreeElemLukasiewicz.prod_nonidempotent_nonlinear_two_primes` |

## Intended-Domain Non-Vacuity & Benchmark Verification

- **Uncountable non-idempotent fuzzy-logic algebras** ([`CanonicalSheaf.lean`](Papers/arxiv_2211_15922/CanonicalSheaf.lean)):
  `canonicalSheafRepresentation_unitInterval` and `canonicalSheafRepresentation_prod_unitInterval`
  instantiate the canonical sheaf representation on Chang's standard unit-interval Łukasiewicz
  MV-algebra $[0, 1]$ and its Cartesian square $[0, 1] \times [0, 1]$, verifying uncountability,
  non-idempotent monoidal multiplication ($x \otimes x \neq x$), nontrivial prime spectrum, and
  injectivity (and bijectivity on $[0, 1]$) of $\varphi$.
- **Finite Heyting & non-Heyting residuated lattices** ([`Examples.lean`](Papers/arxiv_2211_15922/Examples.lean)):
  `FiveElemDiamondTop` (Example 2.16), `FourElemDiamond` (Example 2.17, isomorphic to `Bool × Bool`),
  and `ThreeElemLukasiewicz × ThreeElemLukasiewicz` (non-idempotent, non-linearly ordered nine-element
  residuated lattice with two incomparable prime filters and nontrivial germ filters $O(P) \supsetneq \{1\}$).
- **Complemented & Boolean surjectivity** ([`CanonicalSheaf.lean`](Papers/arxiv_2211_15922/CanonicalSheaf.lean)):
  `canonicalSectionHom_bijective_of_complemented` and
  `canonicalSectionHom_bijective_of_booleanAlgebra` prove via compactness of $\mathrm{Spec}(L)$
  (`compactSpace_primeSpectrum`) and clopen partitioning that $\varphi$ is an isomorphism onto
  $\Gamma(\mathrm{Spec}(B), E_B)$ for every complemented bounded commutative residuated lattice and
  every Boolean algebra $B$.

## Formalization Notes

All theorem, proposition, lemma, and corollary statements in Huarong Zhang and Dongsheng Zhao,
*The Sheaf Representation of Residuated Lattices* (`arXiv:2211.15922v2`, *Electronic Notes in
Theoretical Informatics and Computer Science*, Vol. 2, 2023, `entics:10399`,
`The_sheaf_representations_of_residuated_lattices.tex`), hold
unconditionally under the paper's definitions. During formalization we recorded one concrete
statement discrepancy in an illustrative finite example and one minor intermediate step adjustment
inside a true theorem's proof:

### 1. Example 2.16 (`The_sheaf_representations_of_residuated_lattices.tex`, lines 377–378, `arXiv:2211.15922v2`)

- **Source statement**: On the five-element residuated lattice $L = \{0, a, b, c, 1\}$ with
  $0 < a, b < c < 1$ and $a, b$ incomparable (`a \vee b = c < 1`), after listing the five filters
  $\{1\}, \{c, 1\}, \{a, c, 1\}, \{b, c, 1\}, L$, Example 2.16 states:
  *"It is easy to check that the prime filters of $L$ are $\{a, c, 1\}, \{b, c, 1\}$, and
  $O(\{a, c, 1\}) = \{1\}$, $O(\{b, c, 1\}) = \{1\}$."*
- **Discrepancy**: Under Definition 2.8 (`lines 189–191`), a filter $P$ of $L$ is a prime filter if
  $P \neq L$ is proper and $x \vee y \in P$ implies $x \in P$ or $y \in P$ for all $x, y \in L$.
  In $L = \{0, a, b, c, 1\}$, every element of $L \setminus \{1\} = \{0, a, b, c\}$ lies below
  $c < 1$, so $x \vee y = 1$ implies $x = 1$ or $y = 1$. Consequently, the proper filter $\{1\}$ is
  also a prime filter of $L$ (whereas $\{a, c, 1\}$ and $\{b, c, 1\}$ are the two *non-minimal* /
  *maximal* proper prime filters). Note that $\{1\} \in \mathrm{Spec}(L)$ is also required for
  consistency with Lemma 3.15 (applied to $F = \{1\}$ and $c \notin \{1\}$) and Proposition 3.16
  ($\bigcap_{P \in \mathrm{Spec}(L)} P = \{1\}$, since $\{a, c, 1\} \cap \{b, c, 1\} = \{c, 1\} \neq \{1\}$).
- **Lean counterexample & sharp repaired classification** ([`Examples.lean`](Papers/arxiv_2211_15922/Examples.lean)):
  - `Papers.arxiv_2211_15922.FiveElemDiamondTop.filterOne_isPrime`: proves that `{1}` is a
    prime filter of `FiveElemDiamondTop`.
  - `Papers.arxiv_2211_15922.FiveElemDiamondTop.coe_filterA_inter_filterB_ne_singleton_one` and
    `Papers.arxiv_2211_15922.FiveElemDiamondTop.primeSpectrum_ne_pair`: proves on the exact
    five-element residuated lattice of Example 2.16 that `{a, c, 1} ∩ {b, c, 1} ≠ {1}` and
    `Spec(L) ≠ {{a, c, 1}, {b, c, 1}}`.
  - `Papers.arxiv_2211_15922.FiveElemDiamondTop.primeSpectrum_eq_triple` and
    `Papers.arxiv_2211_15922.FiveElemDiamondTop.germsFilter_primeOne`: proves the complete
    three-element prime spectrum classification `Spec(L) = {{1}, {a, c, 1}, {b, c, 1}}` together
    with `O({1}) = {1}`, `O({a, c, 1}) = {1}`, and `O({b, c, 1}) = {1}`.

### 2. Proof of Theorem 3.10, Step (ii) (`The_sheaf_representations_of_residuated_lattices.tex`, line 501, `arXiv:2211.15922v2`)

- **Source proof step**: For $U = D(F, a)$ and a basic open set $D(H, b)$ of $E_L$, line 501 writes
  $\pi_U(U \cap D(H, b)) = D(F) \cap D(H)$.
- **Adjustment**: A point $e \in D(F, a) \cap D(H, b)$ satisfies $e = a_P = b_P$ with
  $P \in D(F) \cap D(H)$, which additionally requires $(a \rightarrow b) \otimes (b \rightarrow a) \in O(P)$,
  i.e., $P \in V((a \rightarrow b) \otimes (b \rightarrow a))$. Thus
  $$\pi(D(F, a) \cap D(H, b)) = D(F) \cap D(H) \cap V((a \rightarrow b) \otimes (b \rightarrow a)).$$
  For instance, when $F = H = L$, $a = 1$, and $b = 0$ on a nontrivial residuated lattice such as
  the two-element Boolean algebra, $D(L, 1) \cap D(L, 0) = \emptyset$ whereas
  $D(L) \cap D(L) = \mathrm{Spec}(L) \neq \emptyset$. Because $V((a \rightarrow b) \otimes (b \rightarrow a))$
  is open in $\mathrm{Spec}(L)$ by Lemma 3.8 (as already used in the proof of Theorem 3.9 on
  line 477), $\pi(D(F, a) \cap D(H, b))$ is still open in $D(F)$, so the statement of Theorem 3.10
  holds without modification.
- **Lean witness & proof** ([`CanonicalSheaf.lean`](Papers/arxiv_2211_15922/CanonicalSheaf.lean)):
  - `Papers.arxiv_2211_15922.exists_etaleProj_image_etaleBasicOpen_inter_ne`: concrete witness
    on `Bool` where
    `etaleProj '' (etaleBasicOpen ⊤ 1 ∩ etaleBasicOpen ⊤ ⊥) ≠ D(⊤) ∩ D(⊤)`.
  - `Papers.arxiv_2211_15922.etaleProj_image_etaleBasicOpen_inter` and
    `Papers.arxiv_2211_15922.isLocalHomeomorph_etaleProj`: proves the exact image formula and
    Theorem 3.10 unconditionally for every bounded commutative residuated lattice `L`.
