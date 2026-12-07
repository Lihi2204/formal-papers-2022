# Expand-Contract Plasticity in Quasi-Metric Spaces (`arXiv:2207.11513`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Olesia Zavarzina, *"On expand-contract plasticity in quasi-metric spaces"* (`arXiv:2207.11513`, compiled source `Zavarzina_changed.tex`).

## Formalization Notes

Notes on minor typographical conventions in the compiled source `Zavarzina_changed.tex` (`arXiv:2207.11513`):

1. **Shift formula typo (`Zavarzina_changed.tex`, line 163)**:
   In the proof of Theorem , line 163 writes `$F(e^{in})=F(e^{i(n+2)})$` instead of `$F(e^{in})=e^{i(n+2)}$`. As confirmed by the distance computations on lines 170 (`d(F(e^{in}),F(e^{im}))=d(e^{i(n+2)},e^{i(m+2)})`) and 175 (`d(F(e^{i}),F(e^{2i}))=d(e^{3i},e^{4i})`), the intended definition is $F(e^{in}) = e^{i(n+2)}$, which is formalized in `Papers.arxiv_2207_11513.zavarzinaShift`.

2. **Non-expansive vs. non-contractive terminology (`Zavarzina_changed.tex`, lines 96, 134, and 212)**:
   Line 96 defines a map $F : M \to M$ to be *non-expansive* when $d(F(x), F(y)) \le d(x, y)$ for all $x, y \in M$. Theorem  (line 134) and the concluding Question (line 212) use *non-contractive* in the dual sense $d(x, y) \le d(F(x), F(y))$ for all $x, y \in X$ (as verified on lines 164–173). Both predicates are formalized explicitly as `IsNonexpansive` and `IsNoncontractive`, together with their equivalence on bijective maps in `isECSpace_iff_bijective_noncontractive`.

## Source & Attribution

- **Title**: *On expand-contract plasticity in quasi-metric spaces*
- **Author(s)**: Olesia Zavarzina
- **Copyright**: Copyright © 2022 Olesia Zavarzina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.11513 (`arXiv:2207.11513v2`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, cited background theorem (including Naimpally–Piotrowski–Wingler 2006 Theorem 1.1 and Corollary 1.2, and Künzi–Mršević–Reilly–Vamanamurthy 1993 Theorem 3), counterexample construction, main theorem, and corollary in `Zavarzina_changed.tex` is formalized in full and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

- [`Papers/arxiv_2207_11513.lean`](Papers/arxiv_2207_11513/): Top-level entry module exporting the full formalization.
- [`Papers/arxiv_2207_11513/Defs.lean`](Papers/arxiv_2207_11513/Defs.lean): Quasi-metrics, conjugate quasi-metrics, forward open balls, non-expansive/non-contractive/isometric maps, expand-contract plasticity (`IsECSpace`), precompactness, hereditary precompactness, left/right $K$-Cauchy sequences, Naimpally–Piotrowski–Wingler Theorem 1.1 & Corollary 1.2, and Künzi–Mršević–Reilly–Vamanamurthy Theorem 3.
- [`Papers/arxiv_2207_11513/Counterexample.lean`](Papers/arxiv_2207_11513/Counterexample.lean): Construction of $X = \{e^{in}\}_{n=1}^\infty \subset \mathbb{C}$, the asymmetric quasi-metric $d$, proof of hereditary precompactness, and the non-contractive shift $F(e^{in}) = e^{i(n+2)}$ failing to be an isometry (`theorem_examp`).
- [`Papers/arxiv_2207_11513/Plasticity.lean`](Papers/arxiv_2207_11513/Plasticity.lean): Sufficient conditions for expand-contract plasticity in quasi-metric spaces via the symmetrized metric $d_s(x, y) = d(x, y) + d(y, x)$: Main Theorem 2 (`exists_dist_lt_of_isHereditarilyPrecompact_dual`), Corollary 1 (`exists_dist_lt_of_smallBallSymmetry`), Corollary 2 (`exists_dist_lt_of_linearSymmetry`), and the concluding open question (`OpenBijectivePlasticityQuestion`).

## Source Correspondence

| Source Location (`Zavarzina_changed.tex`) | Lean Declaration (`Papers.arxiv_2207_11513.*`) | Summary |
|:--- |:--- |:--- |
| Introduction (lines 79–96) | `IsQuasiMetric`, `conjugateQuasiMetric`, `quasiBall`, `IsNonexpansive`, `IsNoncontractive`, `IsQuasiIsometry` | Quasi-metric spaces, conjugate distance $d^{-1}$, forward open balls, and distance-comparison classes of self-maps |
| Definition 1 (lines 97–99) | `IsECSpace`, `isECSpace_iff_bijective_noncontractive` | Expand-contract plastic quasi-metric spaces (EC-spaces) |
| Theorem (, lines 102–107) | `naimpally_piotrowski_wingler_theorem_1_1`, `naimpally_piotrowski_wingler_corollary_1_2`, `precompact_metric_isECSpace` | Naimpally–Piotrowski–Wingler (2006) Theorem 1.1, Corollary 1.2, and EC-plasticity of totally bounded metric spaces |
| Definition 2 (lines 114–119) | `IsPrecompact`, `IsHereditarilyPrecompact`, `isPrecompact_of_isHereditarilyPrecompact` | Precompactness and hereditary precompactness of quasi-metric spaces |
| Definition 3 & KMRV Thm. 3 (lines 120–125) | `IsLeftKCauchy`, `IsRightKCauchy`, `kunzi_mrsevic_reilly_vamanamurthy_theorem_3` | Left/right $K$-Cauchy sequences and sequential characterization of hereditary precompactness |
| Section 2, Theorem (, lines 133–176) | `UnitCircleExpSet`, `zavarzinaQuasiMetric`, `isQuasiMetric_zavarzinaQuasiMetric`, `isHereditarilyPrecompact_zavarzinaQuasiMetric`, `zavarzinaShift`, `isNoncontractive_zavarzinaShift`, `not_isQuasiIsometry_zavarzinaShift`, `theorem_examp` | Hereditarily precompact quasi-metric space on $\{e^{in}\}_{n=1}^\infty \subset \mathbb{C}$ admitting a non-contractive non-isometric shift |
| Section 2, Theorem (lines 180–188) | `symmetrizedMetric`, `exists_dist_lt_of_isHereditarilyPrecompact_dual`, `isECSpace_of_isHereditarilyPrecompact_dual` | Expand-contract property when both $(X, d)$ and $(X, d^{-1})$ are hereditarily precompact |
| Section 2, Corollary (, lines 190–199) | `exists_dist_lt_of_smallBallSymmetry`, `isECSpace_of_smallBallSymmetry` | Expand-contract property under uniform small-ball symmetry $d(x, y) < \delta \implies d(y, x) < \varepsilon$ |
| Section 2, Corollary (lines 201–207) | `exists_dist_lt_of_linearSymmetry`, `isECSpace_of_linearSymmetry` | Expand-contract property under linear quasi-symmetry $d(x, y) \le C\, d(y, x)$ ($C > 0$) |
| Section 2, Question (lines 210–212) | `OpenBijectivePlasticityQuestion` | Open question on bijective non-contractive self-maps of precompact quasi-metric spaces |
