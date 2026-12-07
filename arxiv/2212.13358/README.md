# On Radicals of Novikov Algebras (`arXiv:2212.13358v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. S. Panasenko, *"On radicals of Novikov algebras"*, `arXiv:2212.13358v2`
(*Communications in Algebra*, Vol. 52, Issue 1, 2024, 140–147).

## Formalization Notes

All core lemmas, propositions, theorems, corollaries, and examples of A. S. Panasenko, *"On radicals of Novikov algebras"* (`arXiv:2212.13358v2`), are formalized faithfully under the paper's standing assumptions. One secondary classification claim cited inside Section 4 requires a formalization note and counterexample:

### 1. Univariate `A_{p^n}(a, b)` Classification Claim in Odd Prime Characteristic

- **Compiled location**: `main.tex`, Section 4 (*Quasiregular radical*), lines 296 and 304 (`arXiv:2212.13358v2`).
- **Original text**:
  - Line 296 states: *"In \cite{Xu} it is proved that over an algebraically closed field of characteristic $p>2$ every simple Novikov algebra is isomorphic to some $A_{p^n}(a,b)$."*
  - Line 304 (inside the proof of **Theorem 4**) states: *"If $F$ is an algebraically closed field of characteristic $p>2$, then $A\simeq A_{p^n}(a,b)$ for some $n\in\mathbb{N}$, $a, b\in A$."*
- **Note**:
  Even under the standing characteristic hypothesis $\mathrm{char}\,F \neq 2$ and the finite-dimensionality assumption of Theorem 4, not every finite-dimensional simple left Novikov algebra over an algebraically closed field $F$ of odd characteristic $p > 2$ is isomorphic to a univariate divided-power algebra $A_{p^n}(a, b)$ (`LeftNovikovRing.AlbertXu F (p ^ n) a b`). In Xu (1996, *On Simple Novikov Algebras and Their Irreducible Modules*, *J. Algebra* 185, 905–934), the finite-dimensional simple Novikov algebras over an algebraically closed field of characteristic $p > 2$ include multi-variable Gel'fand–Dorfman differential algebras on truncated polynomial rings $F[x_1, \dots, x_k]/(x_1^{p^{n_1}}, \dots, x_k^{p^{n_k}})$ of rank $k \ge 2$ and dimension $p^{n_1 + \dots + n_k}$ that fall outside the single-variable family $A_{p^n}(a, b)$. (In addition, line 296 omits the finite-dimensionality hypothesis, and line 304 has the minor typographic slip $a, b \in A$ in place of $a, b \in F$.)
- **Verified Lean counterexample (`Papers.arxiv_2212_13358.xu_multivariate_counterexample`)**:
  In `Papers/arxiv_2212_13358/Counterexample.lean` (`not_nonempty_equiv_albertXu_truncGD` and `xu_multivariate_counterexample`), over the algebraically closed field $K = \overline{\mathbb{F}_3}$ (`AlgClosedF3 := AlgebraicClosure (ZMod 3)`, of characteristic $p = 3 > 2$, satisfying `(2 : AlgClosedF3) ≠ 0`), we construct the 9-dimensional Gel'fand–Dorfman left Novikov algebra $M = (K[x, y]/(x^3, y^3),\, u \circ v = u \cdot \Delta(v))$ (`GelfandDorfman (truncDeriv AlgClosedF3) 0`) associated with the derivation $\Delta = \partial_x + (x^2 + y)\partial_y$. We prove under standard Lean axioms that:
  1. $M$ is a finite-dimensional ($\dim_K M = 9$) simple left Novikov $K$-algebra (`NonAssocAlgebra.IsSimple` and `IsSimpleRing`) with nonzero multiplication (`isSimple_truncGD`, `isSimpleRing_truncGD`); and
  2. for all $n \in \mathbb{N}$ and all $a, b \in K$, $M$ is **not** isomorphic as a non-unital $K$-algebra to `LeftNovikovRing.AlbertXu K (3 ^ n) a b` (matching dimensions forces $n = 2$, $\mathrm{Ann}_r(M) = K \cdot 1$ rules out $a \neq 0$ where $\mathrm{Ann}_r = 0$, and the left multiplication action of $\mathrm{Ann}_r$ distinguishes $M$ from `AlbertXu K 9 0 b` for both $b = 0$ and $b \neq 0$).
- **Adjusted formulation in Theorem 4 (`main.tex:300`)**:
  The statement of **Theorem 4** itself holds without modification under its stated hypotheses. Rather than reducing simple finite-dimensional algebras in odd prime characteristic to $A_{p^n}(a, b)$, `PaperLib/Algebra/NonAssoc/SimpleNovikov.lean` (`LeftNovikovRing.not_forall_exists_add_eq_mul_of_isSimpleRing`) proves directly—via the finite-dimensional commutative right-multiplication envelope $\mathrm{mulRightSubalgebra}$ and its nilradical quotient—that **no** finite-dimensional simple left Novikov algebra with nonzero multiplication over any algebraically closed field is left quasiregular. `Papers/arxiv_2212_13358/Quasiregular.lean` (`theorem4_isLeftQuasiregular_iff_isSolvable`, `theorem4_isLeftQuasiregular_iff_isSolvable_algClosed_charP`) derives Theorem 4 cleanly under standard Lean axioms.

## Source & Attribution

- **Title**: *On radicals of Novikov algebras*
- **Author(s)**: A. S. Panasenko
- **Copyright**: Copyright © 2023 Panasenko A.S (`\copyright \ 2023 Panasenko A.S`)
- **Source**: https://arxiv.org/abs/2212.13358 (`arXiv:2212.13358v2`); DOI: https://doi.org/10.1080/00927872.2023.2235420; *Communications in Algebra*, Vol. 52, Issue 1, 2024, 140–147
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate propositions, lemmas, theorems, corollaries, examples, and supporting background theories—including the cited theorems of Zel'manov (1987), Shestakov–Zhang (2020), Panasenko (2022), Kurosh–Amitsur, and Zhevlakov et al. (Theorem 8.3)—are **fully formalized under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **no** extra axioms or custom pillar postulates.

Every result of Sections 1–4 in `main.tex` (`arXiv:2212.13358v2`) is verified under the paper's standing assumption $\mathrm{char}\,F \neq 2$ where used (with characteristic-free statements where the hypotheses allow). As documented in `## Formalization Notes`, the secondary classification statement in Section 4 (`main.tex:296, 304`) claiming that every simple finite-dimensional Novikov algebra over an algebraically closed field of odd characteristic $p > 2$ is isomorphic to $A_{p^n}(a, b)$ does not hold as stated, as witnessed by our 9-dimensional simple Gel'fand–Dorfman counterexample over $\overline{\mathbb{F}_3}$; Theorem 4 itself remains true and is proved directly via the Fitting decomposition on right-multiplication operators without invoking that isomorphism reduction.

## Module Architecture

### Paper Modules (`namespace Papers.arxiv_2212_13358`)

- [Papers/arxiv_2212_13358.lean](Papers/arxiv_2212_13358/): Root umbrella module re-exporting all seven paper modules.
- [Defs.lean](Papers/arxiv_2212_13358/Defs.lean): Two-sided algebra ideals `AlgIdeal F A`, subalgebra and quotient left Novikov structures, first/second/third isomorphism theorems, quotient correspondence, and Definitions 1–7 (`subspaceT`, `subspaceP`, `IsSemiprimeAlgebra`, `IsPrimeAlgebra`, `IsAssociativeAlgebra`, `leftAnnihilator`, `heart`, `IsSubdirectlyIrreducible`, `HasIdempotentHeart`, `InClassB`, `IsBIdeal`, `IsRadicalClass`, `IsHereditaryRadical`, `InAndrunakievichClass`, `andrunakievichRadical`, `baerRadical`, `solvableRadical`, left/right/two-sided quasiregularity, and `leftPower`/`IsLeftNilpotent`).
- [PanasenkoIdeals.lean](Papers/arxiv_2212_13358/PanasenkoIdeals.lean): Associator and nucleus identities, ideal property of the nucleus and left annihilators, vanishing of `nucleus A` in non-associative prime Novikov algebras, Panasenko (2022) Lemmas 5 and 6, and hereditariness of semiprimality (Theorem 2) and primeness (Theorem 3) to nonzero ideals.
- [ShestakovZhang.lean](Papers/arxiv_2212_13358/ShestakovZhang.lean): Minimal-ideal dichotomy (`H * H = ⊥` or simple), simplicity of the heart in `InClassB`, the Shestakov–Zhang (2020) equivalence (`IsSolvable ↔ IsRightNilpotent ↔ IsNilpotent (A * A)`), permanence of solvability under ideals/quotients/extensions, and finite-dimensional equality `baerRadical F A = solvableRadical F A`.
- [Semiprime.lean](Papers/arxiv_2212_13358/Semiprime.lean): Section 2 — `idealP` and `idealT` (Lemma 1), non-vanishing of `T(I)` in semiprime algebras (Lemma 2), associator annihilation of `T(I)` (Lemma 3), non-associativity of nonzero ideals in prime non-associative Novikov algebras (Theorem 1), and non-associativity of the heart in `InClassB` (Corollary 1 partial).
- [Andrunakievich.lean](Papers/arxiv_2212_13358/Andrunakievich.lean): Section 3 — Kurosh–Amitsur radicality of `InAndrunakievichClass`, Zhevlakov Theorem 8.3 characterizing hereditary radicals, extension of `ℬ`-ideals from ideals (Proposition 1), invariance of `andrunakievichRadical F ↥I` under ambient multiplication (Proposition 2), heredity of the Andrunakievich radical (Proposition 3), preservation of `InClassB` and the heart on nonzero ideals (Proposition 4), characterization `𝒜(A) = sInf {J | IsBIdeal J}` and subdirect product embedding of `A ⧸ 𝒜(A)` (Theorem 2), and finite-dimensional coincidence `baerRadical F A = andrunakievichRadical F A = solvableRadical F A` (Theorem 3).
- [Quasiregular.lean](Papers/arxiv_2212_13358/Quasiregular.lean): Section 4 — complete Corollary 1 (`corollary1_heart_simple_nonassociative`), the 2-dimensional example `Example1Alg` on `TwoDimAlgebra.StructMatrix.Alg` exhibiting non-radicality of (right) quasiregularity (Example 1), left/right quasiregularity of right/left-nilpotent algebras (Lemma 4), bridge to prime-characteristic divided-power algebras `Example2Alg` (Example 2), coincidence of left quasiregularity and solvability over fields of characteristic zero or algebraically closed fields (`theorem4_isLeftQuasiregular_iff_isSolvable`, `theorem4_isLeftQuasiregular_iff_isSolvable_charZero`, `theorem4_isLeftQuasiregular_iff_isSolvable_algClosed_charP`), identification of `baerRadical F A` as the largest left quasiregular ideal (`baerRadical_eq_sSup_leftQuasiregular_ideals`), and joint non-vacuity witnesses (`nonvacuity_example1_rational`, `nonvacuity_albertXu_prime`).
- [Counterexample.lean](Papers/arxiv_2212_13358/Counterexample.lean): Nine-dimensional simple Gel'fand–Dorfman counterexample `xu_multivariate_counterexample` on `MvPolynomial (Fin 2) K ⧸ truncIdeal K` over `AlgebraicClosure (ZMod 3)` refuting the univariate `A_{p^n}(a, b)` reduction remark.

### Shared Supporting Foundations (`PaperLib`)

- `PaperLib.Algebra.NonAssoc.Novikov`: `LeftNovikovRing`, `LeftNovikovAlgebra`, opposite duality, right-multiplication commutation identities, Zel'manov's unital rigidity (`commRingOfLeftId`), and `GelfandDorfman` algebras.
- `PaperLib.Algebra.NonAssoc.AlbertXu`: Deformed divided-power algebras `LeftNovikovRing.AlbertXu R m a b`, shifted divided-power basis `y_k`, `LeftNovikovAlgebra R` instances for `m = p ^ n` in characteristic `p`, non-associativity, failure of left identity and left quasiregularity of `y_0`, and simplicity criteria.
- `PaperLib.Algebra.NonAssoc.SimpleNovikov`: Commutative right-multiplication envelope `LeftNovikovAlgebra.mulRightSubalgebra`, Fitting idempotent and local-unit theorems, Zel'manov's characteristic-zero theorem (`zelmanov_simple_exists_left_id`, `zelmanov_simple_isField`), characteristic-free non-left-quasiregularity of finite-dimensional simple Novikov algebras over algebraically closed fields (`not_forall_exists_add_eq_mul_of_isSimpleRing`), 1-dimensional base case, and 3-dimensional characteristic-sharpness witness (`zelmanov_charZero_sharp`).
