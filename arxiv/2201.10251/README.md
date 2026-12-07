# A Simple Proof of Bohr's Inequality (`arXiv:2201.10251`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vern I. Paulsen and Dinesh Singh, *A Simple Proof of Bohr's Inequality* (`arXiv:2201.10251`, `2022-01-25`).

## Formalization Notes

Source: Vern I. Paulsen and Dinesh Singh, *A Simple Proof of Bohr's Inequality*, `arXiv:2201.10251` (`2022-01-25`, `main.tex`).

None.

## Source & Attribution

- **Title**: A Simple Proof of Bohr's Inequality
- **Authors**: Vern I. Paulsen (University of Waterloo) and Dinesh Singh (SGT University)
- **Source**: `arXiv:2201.10251v1` ([https://arxiv.org/abs/2201.10251](https://arxiv.org/abs/2201.10251)), `arXiv` math.FA, publication date `2022-01-25` (`main.tex`)
- **Copyright**: Copyright © 2022 Vern I. Paulsen and Dinesh Singh (retained by the authors under the license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is and without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2201_10251.lean`, `Papers/arxiv_2201_10251/*.lean`, and `README.md`) is an AI-generated adaptation translating and proving the definitions, observations, and theorems from `main.tex` in Lean 4.
- **Non-Endorsement**: No endorsement of this formalization by Vern I. Paulsen, Dinesh Singh, or the licensor is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or unproven conjectures.
- **Direct proof of Fisher's closed convex hull theorem**: The closed convex hull property of finite Blaschke products in the unit ball of the disc algebra $A(\mathbb{D})$ (Garnett, *Bounded Analytic Functions*, Ch. V, Corollary 2.4, p. 196), cited in Section 2 of the paper, is proved directly under standard Lean axioms in `PaperLib.Analysis.Complex.BlaschkeHull`.
- **Coverage**: Formalizes the complex disc algebra $A(\mathbb{D})$ (`Complex.DiskAlgebra`), Taylor coefficients `Papers.arxiv_2201_10251.taylorCoeff` and Cauchy product formula, the Bohr majorant $M(f, r)$ (`Papers.arxiv_2201_10251.majorant` and its $\mathbb{R}_{\ge 0}^\infty$ counterpart `Papers.arxiv_2201_10251.ennrealMajorant`), Observations (1)–(2), the single Blaschke factor expansion and majorant bound, the boundary Cauchy integral formula and Lipschitz bound $|M(f, r) - M(g, r)| \le \frac{3}{2}\|f - g\|_\infty$, Bohr's inequality for $0 \le r \le 1/3$, and optimality of $1/3$ via the derivative at $|a| = 1$ and interior maximum attainment on $(1/3, 1)$ (plus partial-sum and $\mathbb{R}_{\ge 0}^\infty$ optimality across all $r > 1/3$).
- **Formalization notes**: None (see `## Formalization Notes`).

## Section-to-Module Mapping

| Source Section | `main.tex` | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Paper entrypoint | Entire paper | `Papers.arxiv_2201_10251` | Re-exports `PaperLib.Analysis.Complex.BlaschkeHull`, `Defs`, and `BohrTheorem` |
| Section 2 (Fisher/Garnett closed convex hull theorem, Ch. V, Cor. 2.4, p. 196) | Line 44 | `PaperLib.Analysis.Complex.BlaschkeHull` | `Complex.blaschkeFactorDA`, `Complex.blaschkeProductDA`, `Complex.finiteBlaschkeDiskAlgebraSet`, `Complex.exists_average_blaschkeFactorDA_sub_algebraMap_lt`, `Complex.closure_convexHull_finiteBlaschkeDiskAlgebraSet`, `Complex.exists_convexCombination_finiteBlaschke_norm_sub_lt` |
| Section 2 (Majorant $M(f, r)$ and Observations (1)–(2)) | Lines 46–50 | `Papers.arxiv_2201_10251.Defs` | `Papers.arxiv_2201_10251.taylorCoeff`, `Papers.arxiv_2201_10251.taylorCoeff_mul`, `Papers.arxiv_2201_10251.majorant`, `Papers.arxiv_2201_10251.ennrealMajorant`, `Papers.arxiv_2201_10251.majorant_add_smul_le`, `Papers.arxiv_2201_10251.ennrealMajorant_add_smul_le`, `Papers.arxiv_2201_10251.majorant_convexCombination_le_one`, `Papers.arxiv_2201_10251.majorant_mul_le`, `Papers.arxiv_2201_10251.ennrealMajorant_mul_le`, `Papers.arxiv_2201_10251.majorant_finset_prod_le` |
| Section 1 (`\begin{thm}`) & Section 3 (Single Blaschke factor, Cauchy integral, density, optimality of `1 / 3`) | Lines 32–36, 52–55 | `Papers.arxiv_2201_10251.BohrTheorem` | `Papers.arxiv_2201_10251.majorant_blaschkeFactorDA`, `Papers.arxiv_2201_10251.majorant_blaschkeFactorDA_le_one`, `Papers.arxiv_2201_10251.majorant_blaschkeProductDA_le_one`, `Papers.arxiv_2201_10251.taylorCoeff_eq_boundary_integral`, `Papers.arxiv_2201_10251.norm_taylorCoeff_sub_le_norm`, `Papers.arxiv_2201_10251.abs_majorant_sub_majorant_le`, `Papers.arxiv_2201_10251.bohr_inequality_unit_ball`, `Papers.arxiv_2201_10251.bohr_inequality`, `Papers.arxiv_2201_10251.ennrealMajorant_le_norm`, `Papers.arxiv_2201_10251.hasDerivAt_blaschkeMajorantProfile_one`, `Papers.arxiv_2201_10251.exists_isMaxOn_blaschkeMajorantProfile`, `Papers.arxiv_2201_10251.bohr_radius_optimal`, `Papers.arxiv_2201_10251.bohr_radius_optimal_ennreal`, `Papers.arxiv_2201_10251.bohr_inequality_iff_le_one_third` |
