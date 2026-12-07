# Formalization of arXiv:2204.09474 — *Crossed products of $4$-algebras. Applications*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Mathematical and typographical discrepancies identified in `main.tex`
(G. Militaru, *Crossed products of 4-algebras. Applications*, `arXiv:2204.09474`, DOI
`10.1016/j.jalgebra.2022.10.002`) are documented below with exact source locations, mathematical
explanations, compiling Lean 4 counterexamples satisfying all remaining standing hypotheses of the
paper, and sharp amended theorems proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

---

### 1. Characteristic-$3$ Sharpness of $a^2(ab) = 0$ and Regular $A$-Modules (Section 1, lines 183–188 & Remark 1.3, lines 240–241)

1. **Source location**:
   - `main.tex`, Section 1 (`\selabel{prel}`), lines 183–188, and
     Remark 1.3 (`\relabel{eileberg}`), lines 240–241.
2. **Counterexample explanation**:
   Lines 183–188 explicitly require $\mathrm{char}(k) \neq 2, 3$ for the linearized identity
   $a^2 \cdot (a \cdot b) = 0$, whereas Remark 1.3 (lines 240–241) under the standing hypothesis
   $\mathrm{char}(k) \neq 2$ of line 173 asserts without repeating $\mathrm{char}(k) \neq 3$ that
   every $4$-algebra $A$ is a module over itself via $a \triangleright b := a \cdot b$. Over
   $\mathbb{F}_3$ (where $\mathrm{char}(\mathbb{F}_3) = 3 \neq 2$ and $c^3 - c = 0$ identically),
   the linearized identity $a^2(ab) + b^2(ab) = 0$ does not force $a^2(ab) = 0$. On $E = \mathbb{F}_3^5$
   with basis $e_0, \dots, e_4$ and commutative multiplication $e_0^2 = e_2$, $e_1^2 = -e_2$,
   $e_0 e_1 = e_1 e_0 = e_3$, $e_2 e_3 = e_3 e_2 = e_4$ (all other basis products zero), one has
   $x^2 = (x_0^2 - x_1^2) e_2 + 2 x_0 x_1 e_3 + 2 x_2 x_3 e_4$ and
   $(x^2)^2 = 4(x_0^3 x_1 - x_0 x_1^3) e_4 = 0$ in $\mathbb{F}_3$, so $E$ is a $4$-algebra, yet
   $e_0^2(e_0 e_1) = e_2 e_3 = e_4 \neq 0$, so $E$ is not a module over itself.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2204_09474/Errata.lean` &
   `PaperLib/Algebra/NonAssociative/FourAlgebra/{Basic,Module}.lean`):
   - `Papers.arxiv_2204_09474.isFourAlgebra_char3GuzzoCounterexample_witness`
   - `Papers.arxiv_2204_09474.char3GuzzoCounterexample_not_sq_mul_mul_eq_zero`
   - `Papers.arxiv_2204_09474.char3GuzzoCounterexample_not_self_isModule`
   - `FourAlgebra.char3GuzzoCounterexample_witness_ne_zero`
4. **Sharp amended theorems** (`Papers/arxiv_2204_09474/Errata.lean` & `Preliminaries.lean`):
   Require $2 \in R^\times$ together with $\exists c \in R,\, c^3 - c \in R^\times$ (implied by
   $3 \in R^\times$ via $c = 2$):
   - `Papers.arxiv_2204_09474.guzzo_benh_repaired_of_isUnit_cube_sub`
   - `Papers.arxiv_2204_09474.self_isModule_repaired`
   - `Papers.arxiv_2204_09474.self_isModule_of_isUnit_cube_sub`

---

### 2. Characteristic-$3$ Sharpness of the Split Opposite-Scalar Equations for $\mathcal{CT}(V)$ (Section 3, Proposition 3.4 `\prlabel{cohocflagbb}`, lines 853–865)

1. **Source location**:
   - `main.tex`, Proposition 3.4 (`\prlabel{cohocflagbb}`,
     `\eqlabel{trif}`), lines 853–865 (under the standing assumption $\mathrm{char}(k) \neq 2$ of
     line 173).
2. **Counterexample explanation**:
   Proposition 3.4 states that over any field $k$ with $\mathrm{char}(k) \neq 2$, a triple
   $(\theta, F, \cdot_V)$ lies in $\mathcal{CT}(V)$ (making $V_{(\theta, F, \cdot_V)}$ a
   $4$-algebra) if and only if $F^2 = 0$, $\theta(x) \cdot_V x^2 = \theta(x) \cdot_V F = 0$, and
   $2\theta(x)^2 + x^2 \cdot_V F = 0$. Expanding (CS3) for $a \in k$ yields the cubic polynomial
   $a^2(2\theta(x)^2 + x^2 \cdot_V F) + 2a(x^2 \cdot_V \theta(x)) + 2a^3(\theta(x) \cdot_V F) = 0$.
   Over $\mathbb{F}_3$ ($\mathrm{char}(\mathbb{F}_3) = 3 \neq 2$), $a^3 = a$ for all $a \in \mathbb{F}_3$,
   so the $a$ and $a^3$ terms merge into $2a(x^2 \cdot_V \theta(x) + \theta(x) \cdot_V F) = 0$ and
   need not vanish separately. Taking $V = \mathbb{F}_3^6$ with commutative multiplication
   $e_0^2 = e_1$, $e_1 e_2 = e_3$, $e_4^2 = e_3$, $e_4 e_2 = e_5$, $e_1 e_4 = -e_5$, $F = e_2$, and
   $\theta(x) = x_0 e_4$ gives a $6$-dimensional $4$-algebra $V$ whose $7$-dimensional crossed product
   $V_{(\theta, F, \cdot_V)}$ is a $4$-algebra over $\mathbb{F}_3$, even though
   $\theta(e_0) \cdot_V F = e_5 \neq 0$ and $e_0^2 \cdot_V \theta(e_0) = -e_5 \neq 0$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2204_09474/{Errata,OppositeScalar}.lean`):
   - `Papers.arxiv_2204_09474.f3Witness_isFourAlgebra_erratum`
   - `Papers.arxiv_2204_09474.f3Witness_not_split`
   - `Papers.arxiv_2204_09474.f3Witness_mul_theta_F_ne_zero_erratum`
   - `Papers.arxiv_2204_09474.f3Witness_mul_sq_theta_ne_zero_erratum`
4. **Sharp amended theorems** (`Papers/arxiv_2204_09474/{Errata,OppositeScalar}.lean`):
   - Unconditional sharp polynomial form (for every commutative ring $R$ with $2 \in R^\times$):
     $F^2 = 0$, $2\theta(x)^2 + x^2 \cdot_V F = 0$, $x^2 \cdot_V \theta(x) + \theta(x) \cdot_V F = 0$,
     and $(a^3 - a)(\theta(x) \cdot_V F) = 0$:
     `Papers.arxiv_2204_09474.cohocflagbbRepairedSharp`,
     `Papers.arxiv_2204_09474.crossedSystemsOppositeScalarEquiv`.
   - Split form whenever $\exists c \in R,\, c^3 - c \in R^\times$ (in particular, any field $k$
     with $|k| \ge 4$ or $k$ infinite, i.e. $k \not\cong \mathbb{F}_2, \mathbb{F}_3$):
     `Papers.arxiv_2204_09474.cohocflagbbRepairedSplit`,
     `Papers.arxiv_2204_09474.opposite_scalar_split_of_four_le_card`,
     `Papers.arxiv_2204_09474.opposite_scalar_split_of_infinite`.

---

### 3. Positive-Integer Dimension Restriction $m, n \ge 1$ in $\mathrm{Met}_n^m(\triangleright, f)$ (Example 1.1(3), lines 205–215)

1. **Source location**:
   - `main.tex`, Example 1.1(3) (`\exlabel{dimmici}`), lines 205–215.
2. **Counterexample explanation**:
   Line 205 defines $\mathrm{Met}_n^m(\triangleright, f)$ for two *positive* integers $m$ and $n$,
   producing an algebra of dimension $n + m \ge 2$, and line 214 states that any finite-dimensional
   metabelian $4$-algebra is isomorphic to such an algebra $\mathrm{Met}_n^m(\triangleright, f)$
   (citing `\colabel{metstucture}`). For any $0$- or $1$-dimensional metabelian $4$-algebra, such
   as $E = \mathrm{AbelianAlg}(k^1)$ of dimension $1$, $\dim_k(E) \le 1 < 2 \le n + m$, so $E$ is
   not isomorphic to $\mathrm{Met}_n^m(\triangleright, f)$ with $n, m \ge 1$ (and for any nonzero
   abelian algebra, the canonical quotient by $E' = \{0\}$ gives $n = \dim_k E' = 0$ unless one
   splits off a codimension-$1$ abelian ideal instead).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2204_09474/{Errata,Metabelian}.lean`):
   - `Papers.arxiv_2204_09474.abelianAlg_fin1_isFourAlgebra_isMetabelianAlg`
   - `Papers.arxiv_2204_09474.abelianAlg_fin1_not_exists_pos_metabelianAlg`
   - `Papers.arxiv_2204_09474.not_exists_pos_algEquiv_metabelianAlg_of_finrank_le_one`
4. **Sharp amended theorems** (`Papers/arxiv_2204_09474/{Errata,Metabelian}.lean`):
   - Unconditional classification for all finite-dimensional metabelian $4$-algebras with
     $n = \dim_k E' \ge 0$ and $m = \dim_k(E / E') \ge 0$:
     `Papers.arxiv_2204_09474.metabelian_classification_repaired_nonneg`,
     `Papers.arxiv_2204_09474.exists_algEquiv_metabelianAlg`.
   - Positive-integer $n, m \ge 1$ classification under the sharp dimension hypothesis $\dim_k E \ge 2$:
     `Papers.arxiv_2204_09474.metabelian_classification_repaired_pos`,
     `Papers.arxiv_2204_09474.exists_pos_algEquiv_metabelianAlg`.

---

### 4. Basis Multiplication Typo $e_j \cdot_V e_j$ in Twisted Products (Example 2.3(2), lines 360–366)

1. **Source location**:
   - `main.tex`, Example 2.3(2) (`\exlabel{abelian}`,
     `\eqlabel{twpr222}`), lines 360–366 (line 363). Note that Example 2.6 (`\exlabel{unumic}`,
     `\eqlabel{twpr222bb}`, line 479) repeats the same typographical slip $e_j \cdot_V e_j$, and
     line 484 prints $x \cdot_V F$ without the square on $x$; `codimOneDerived_decomposition` and
     `codimOneDerived_basis_mul` formalize `\exlabel{unumic}` directly with $e_i * e_j$ and
     $(x * x) * F$.
2. **Counterexample explanation**:
   Equation `\eqlabel{twpr222}` prints $e_i \circ e_j := e_j \cdot_V e_j$ instead of $e_i \cdot_V e_j$.
   For any non-trivial multiplication on $V$, such as `singleProdMul ℚ 2` on $\mathbb{Q}^3$ with
   $e_0 \cdot_V e_1 = e_2$ and $e_1 \cdot_V e_1 = 0$,
   $(e_0, 0) \circ (e_1, 0) = (e_2, 0) \neq (0, 0) = (e_1 \cdot_V e_1, 0)$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2204_09474/Errata.lean`):
   - `Papers.arxiv_2204_09474.twisted_product_ei_ej_typo_false`
4. **Sharp amended theorems** (`Papers/arxiv_2204_09474/{Errata,CrossedProduct}.lean`):
   - `Papers.arxiv_2204_09474.twisted_product_ei_ej_repaired`
   - `Papers.arxiv_2204_09474.twistedProduct_basis_mul_fst`

## Source & Attribution

- **Title**: *Crossed products of 4-algebras. Applications*
- **Author(s)**: G. Militaru
- **Copyright**: Copyright © 2023 G. Militaru (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.09474 (`arXiv:2204.09474v2`); DOI: https://doi.org/10.1016/j.jalgebra.2022.10.002; Journal of Algebra (Rank #77)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

- **Source file**: `main.tex`
- **Root module**: `Papers/arxiv_2204_09474.lean` (`Papers.arxiv_2204_09474`)
- **Reusable $4$-algebra modules**: `PaperLib/Algebra/NonAssociative/FourAlgebra/{Basic,IdealQuotient,Module,LowDim}.lean`
- **Axioms & verification**: `0` errors, `0` warnings, `0` `sorry`s; every declaration is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Highlights & Architectural Design

1. **Reusable $4$-Algebra Theory (`PaperLib.Algebra.NonAssociative.FourAlgebra`)**:
   - **`Basic.lean`**: `IsFourAlgebra` mixin, `IsFourAlgMul`, `AbelianAlg`, `LinearMap.BilinAlg` bridge (`isFourAlgebra_bilinAlg_iff`, `bilinAlgMulBilinEquiv`), `mulBilin`, integral and Guzzo–Benh linearization identities, sharp cubic-unit criterion `sq_mul_mul_eq_zero_of_isUnit_cube_sub`, and the $5$-dimensional `ZMod 3` sharpness counterexample `char3GuzzoCounterexampleMul`.
   - **`IdealQuotient.lean`**: square ideal `squareIdeal`, derived subalgebra `derivedSubalgebra`, non-associative quotients and abelianization `quotientSquareIdealEquivAbelian`, `NonAssocAlg.IsMetabelianAlg` and `derivedSeries` characterizations, and a $6$-dimensional non-metabelian $4$-algebra witness over $\mathbb{Q}$.
   - **`Module.lean`**: `IsModule`, `IsRepresentation`, Eilenberg trivial extensions `TrivialExt` (with `IsFourAlgebra (TrivialExt act) ↔ IsModule act` when $2$ is invertible), regular $A$-module criterion and `ZMod 3` sharpness refutation, and the linear semidirect group `LinearSemidirectGroup`.
   - **`LowDim.lean`**: nilpotency index `IsNilpThree`, $1$-dimensional abelianization, $2$-dimensional classification (`A₀`, `A₁`, `A₂`) when $2$ is invertible plus characteristic-$2$ counterexamples `twoDimChar2PerfectStructMatrix` and `twoDimChar2NonNilpStructMatrix`, and the $(2n + 1)$-dimensional commutative Heisenberg $4$-algebras `heisenbergAlg`.
2. **Paper Formalization (`Papers.arxiv_2204_09474`)**:
   - Covers every compiled definition, example, lemma, proposition, theorem, and corollary in Sections 1–3 (`Preliminaries`, `CrossedProduct`, `GaloisGroup`, `GlobalCohomology`, `NonAbelianCohomology`, `ScalarCohomology`, `OppositeScalar`, `Metabelian`).
   - Includes complete explicit matrix/bilinear-form classifications (`singleProdAlg`, `SymZeroMatrix` module structure, `H2Scalar`, `H2Metabelian`, `nonAbelianH2KVEquiv`, `nonAbelianH2AKEquiv`), basis multiplication theorems, and rational nontriviality witnesses.
   - Documents and formalizes all four formalization notes with compiling counterexamples and sharp amended theorems in `Errata.lean` and `## Formalization Notes`.

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2204.09474`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 (`\selabel{prel}`, `\eqlabel{semidirect0}`, `\eqlabel{4algb}`) | `Preliminaries.lean` | `semidirectGroup_mul_eq`, `fourAlgebra_iff`, `guzzoBenh_sq_mul_sq_add_two_mul_sq`, `isMetabelianAlg_iff_derived_abelian` |
| Ex. 1.1(1)–(2) (`\exlabel{dimmici}`) | `Preliminaries.lean`, `LowDim.lean` | `oneDim_fourAlgebra_abelian`, `twoDim_fourAlgebra_classification`, `heisenberg_basis_mul` |
| Ex. 1.1(3) (`\exlabel{dimmici}`) | `Preliminaries.lean`, `Metabelian.lean` | `metabelianMul`, `metabelianAlg`, `metabelianModel_basis_mul`, `exists_algEquiv_metabelianAlg`, `exists_pos_algEquiv_metabelianAlg` |
| Def. 1.2, Rem. 1.3 (`\delabel{module}`, `\relabel{eileberg}`) | `Preliminaries.lean` | `fourAlgModule_iff_representation`, `trivialExt_isFourAlgebra_iff`, `self_isModule_of_isUnit_cube_sub` |
| Def. 2.1, Prop. 2.2 (`\delabel{cdat}`, `\prlabel{crossprod}`) | `CrossedProduct.lean` | `CrossedProduct`, `IsCrossedTriple`, `crossedProduct_isFourAlgebra_iff` |
| Ex. 2.3 (`\exlabel{abelian}`) | `CrossedProduct.lean` | `semidirectProduct_isCrossedTriple_iff`, `twistedProduct_isCrossedTriple_iff`, `twistedProduct_basis_mul_fst`, `abelianKernel_isCrossedTriple_iff`, `trivialAction_isCrossedTriple_iff` |
| Prop. 2.4, Cor. 2.5, Cor. 2.7 (`\prlabel{hocechiv}`–`\colabel{splialg}`) | `CrossedProduct.lean` | `sectionEquiv`, `surjection_crossedProduct_isomorphism`, `twistedProduct_decomposition`, `splitEpimorphism_iff_semidirectProduct` |
| Ex. 2.6 (`\exlabel{unumic}`) | `OppositeScalar.lean` | `oppositeScalarExt_basis_mul`, `codimOneDerived_decomposition`, `codimOneDerived_basis_mul` |
| Lem. 2.8, Cor. 2.9 (`\lelabel{HHH}`, `\colabel{galgr}`) | `GaloisGroup.lean` | `IsStabilizingPair`, `stabilizingHomEquiv`, `crossedEquivOfPair`, `galoisSubgroup`, `galoisEquivSubgroup` |
| Def. 2.10, Thm. 2.11 (`\delabel{echiaa}`, `\thlabel{main1222}`) | `GlobalCohomology.lean` | `IsCohomologous`, `GlobalH2`, `Gext`, `globalH2EquivGext`, `globalH2EquivGextOfSurjective` |
| Cor. 2.12–2.13 (`\colabel{desccompcon}`, `\colabel{cazuabspargere}`) | `NonAbelianCohomology.lean` | `NonAbelianH2`, `globalH2EquivSigma`, `Ext`, `nonAbelianH2EquivExt`, `H2Act`, `nonAbelianH2AbelianEquivSigma` |
| Prop. 3.1, Cor. 3.2, Ex. 3.3 (`\prlabel{cohocflag}`–`\exlabel{calcexp}`) | `ScalarCohomology.lean` | `crossedSystemsScalarEquiv`, `exists_surjective_finrank_ker_eq_one_iff_scalarExt`, `globalH2ScalarEquiv`, `scalarFlagsSingleProdAlgEquiv`, `globalH2SingleProdAlgEquiv` |
| Prop. 3.4, Cor. 3.5 (`\prlabel{cohocflagbb}`, `\colabel{desccompcon2b}`) | `OppositeScalar.lean` | `crossedSystemsOppositeScalarEquiv`, `opposite_scalar_split_of_four_le_card`, `globalH2OppositeScalarDecompEquiv` |
| Cor. 3.6–3.7, Ex. 3.8 (`\colabel{metstucture}`–`\exlabel{calcexpb}`) | `Metabelian.lean` | `isMetabelianAlg_iff_exists_abelian_exact_seq`, `metabelian_structure_iff`, `nonAbelianH2MetabelianEquiv`, `nonAbelianH2KVEquiv`, `codimOne_abelian_ideal_structure`, `nonAbelianH2AKEquiv`, `dimOne_derived_algebra_structure` |
| Formalization notes (4 items) | `Errata.lean`, `## Formalization Notes` | `char3GuzzoCounterexample_not_self_isModule`, `f3Witness_not_split`, `abelianAlg_fin1_not_exists_pos_metabelianAlg`, `twisted_product_ei_ej_typo_false` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/Algebra/NonAssociative/FourAlgebra/Basic.lean` | 542 |
| `PaperLib/Algebra/NonAssociative/FourAlgebra/IdealQuotient.lean` | 481 |
| `PaperLib/Algebra/NonAssociative/FourAlgebra/Module.lean` | 619 |
| `PaperLib/Algebra/NonAssociative/FourAlgebra/LowDim.lean` | 786 |
| `Papers/arxiv_2204_09474.lean` | 93 |
| `Papers/arxiv_2204_09474/Preliminaries.lean` | 515 |
| `Papers/arxiv_2204_09474/CrossedProduct.lean` | 809 |
| `Papers/arxiv_2204_09474/GaloisGroup.lean` | 755 |
| `Papers/arxiv_2204_09474/GlobalCohomology.lean` | 687 |
| `Papers/arxiv_2204_09474/NonAbelianCohomology.lean` | 731 |
| `Papers/arxiv_2204_09474/ScalarCohomology.lean` | 849 |
| `Papers/arxiv_2204_09474/OppositeScalar.lean` | 778 |
| `Papers/arxiv_2204_09474/Metabelian.lean` | 782 |
| `Papers/arxiv_2204_09474/Errata.lean` | 248 |
| **Total** | **8,675** |
