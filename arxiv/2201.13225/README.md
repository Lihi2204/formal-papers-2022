# A Note on the Determinant 308 in Proskuryakov's Linear Algebra Book

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Antonio J. Di Scala and Martín Sombra, *"A note on the determinant 308 in Proskuryakov's linear algebra book"* (`arXiv:2201.13225v1`), verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Formalization Notes

The notes below record three typographical discrepancies observed in `Proskuryakov308-2022-01-18.tex` (`arXiv:2201.13225v1`) when formalizing Antonio J. Di Scala and Martín Sombra, *"A note on the determinant 308 in Proskuryakov's linear algebra book"*, together with their sharp mathematical forms and compiling counterexamples in [`Errata.lean`](Papers/arxiv_2201_13225/Errata.lean).

1. **Overall factor in the displayed Hessian matrix `H` (`arXiv:2201.13225v1`, `Proskuryakov308-2022-01-18.tex`, line 171)**:
   - **Printed formula**: The displayed matrix on lines 171–177 writes an overall prefactor $\frac{1}{1+\|z\|^2}$ in front of the matrix whose $(i,j)$-entry is $(1+\|z\|^2)\delta_{ij} - \overline{z}_i z_j$.
   - **Correction**: By differentiating $\log(1+\|z\|^2)$ with respect to $z_i$ and $\overline{z}_j$, the overall prefactor is $\frac{1}{(1+\|z\|^2)^2}$, matching lines 185–186 of the preprint.
   - **Formalization**: `fubiniStudyHermitianMatrix` (`FubiniStudyRicci.lean`) uses the corrected factor `(1 + ‖z‖²) ^ 2` and is proved equal to the mixed Wirtinger derivative in `wirtingerDel_wirtingerDelBar_fubiniStudyPotential`. `preprintDisplayedHermitianMatrix_ne_hessian` (`Errata.lean`) proves that for $n = 1$ and $z = (1)$, the line-171 expression gives $1/2 \neq 1/4 = \partial_0 \partial_{\overline{0}} \log(1 + \|z\|^2)$.

2. **Extra factor in `b_i` in the specialization of Formula (2) (`arXiv:2201.13225v1`, `Proskuryakov308-2022-01-18.tex`, lines 185–187)**:
   - **Printed formula**: Lines 185–187 specialize $\det(H)$ to `P308` via
     $$x_i = \frac{1+\|z\|^2-|z_i|^2}{(1+\|z\|^2)^2}, \quad a_i = \frac{-\overline{z}_i}{(1+\|z\|^2)^2}, \quad b_i = \frac{z_i}{(1+\|z\|^2)^2}.$$
   - **Correction**: In `P308`, off-diagonal entries are $a_i b_j$, so putting $(1+\|z\|^2)^{-2}$ in both $a_i$ and $b_i$ produces off-diagonal entries $-\overline{z}_i z_j (1+\|z\|^2)^{-4}$ instead of $-\overline{z}_i z_j (1+\|z\|^2)^{-2}$. Removing the denominator from $b_i$ (setting $b_i = z_i$) yields the exact matrix $H$ and $\det(H) = (1+\|z\|^2)^{-(n+1)}$.
   - **Formalization**: `fubiniStudyHermitianMatrix_eq_proskuryakovMatrix` and `det_fubiniStudyHermitianMatrix` (`FubiniStudyRicci.lean`) use $b_i = z_i$. `preprintSpecialization_ne_fubiniStudyHermitianMatrix` (`Errata.lean`) shows that at $n = 2$ and $z = (1, 1)$, the printed $b_i$ produces determinant $323/6561 \neq 1/27 = \det H(z)$.

3. **Typographical variable `r + 1` instead of `n + 1` (`arXiv:2201.13225v1`, `Proskuryakov308-2022-01-18.tex`, lines 192 & 194)**:
   - **Printed formula**: Lines 192 and 194 write $\rho_{\mathrm{FS}} = (r+1)\,\omega_{\mathrm{FS}}$ and refer to $r+1$ as the Einstein constant on $\mathbb{P}^n$, although $r$ is not otherwise introduced and line 190 has $(1+\|z\|^2)^{-n-1}$.
   - **Correction**: The Einstein constant is $n + 1$.
   - **Formalization**: `ricciForm_mpullback_affineChart_symm` and `isKahlerEinstein_fubiniStudyKahlerForm` (`FubiniStudyRicci.lean`) prove Einstein constant `(n : ℝ) + 1`, and `not_isKahlerEinstein_of_ne_nat_add_one` (`Errata.lean`) shows that for $n \ge 1$ no scalar $r + 1$ with $r \neq n$ is an Einstein constant for `TauCeti.fubiniStudyKahlerForm n`.

## Source & Attribution

- **Title**: *A note on the determinant 308 in Proskuryakov's linear algebra book*
- **Author(s)**: Antonio J. Di Scala, Martin Sombra
- **Copyright**: Copyright © 2022 Antonio J. Di Scala, Martin Sombra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.13225 (`arXiv:2201.13225v1`); arXiv math.HO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate calculations, and results from `Proskuryakov308-2022-01-18.tex` (`arXiv:2201.13225v1`) are formalized faithfully inside `namespace Papers.arxiv_2201_13225` under standard Lean axioms:

1. **Problem 308 determinant**: Matrix definition (`proskuryakovMatrix`), rank-one decomposition (`proskuryakovMatrix_eq_diagonal_add_col_mul_row`), multilinearity expansion (`det_proskuryakovMatrix_eq_sum`), division-free commutative-ring formula (`det_proskuryakovMatrix`), rational field formula (`det_proskuryakovMatrix_div`), and explicit counterexample showing Proskuryakov's book formula (`proskuryakovBookFormula`) with denominators $x_k$ differs from $\det(M)$ (`det_proskuryakovMatrix_ne_bookFormula`).
2. **Fubini–Study Ricci curvature on $\mathbb{P}^n$**: Local Kähler potential $\log(1 + \|z\|^2)$ (`fubiniStudyPotential`), Wirtinger Hessian computation (`wirtingerDel_wirtingerDelBar_fubiniStudyPotential`), local affine-chart potential identity `((affineChart k).symm)^* ω_FS = i∂∂̄ log(1 + \|z\|^2)` (`mpullback_affineChart_symm_fubiniStudyKahlerForm_eq_realIDelDelBar`), determinant formula $\det H = (1 + \|z\|^2)^{-(n+1)}$ via `det_proskuryakovMatrix_div` (`det_fubiniStudyHermitianMatrix`), local Ricci identity $\rho = (n + 1)\omega$ (`ricciForm_mpullback_affineChart_symm`), and the global Kähler–Einstein property of `ℙ ℂ (Fin (n + 1) → ℂ)` (`isKahlerEinstein_fubiniStudyKahlerForm`).
3. **Preprint discrepancies**: See `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2201_13225/Errata.lean) for compiling counterexamples to three typographical slips in `arXiv:2201.13225v1` (lines 171, 185–187, and 192/194).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`ProskuryakovDeterminant.lean`](Papers/arxiv_2201_13225/ProskuryakovDeterminant.lean) | Problem 308 matrix, multilinearity proof of Formula (2), and book-formula counterexample |
| [`FubiniStudyRicci.lean`](Papers/arxiv_2201_13225/FubiniStudyRicci.lean) | Local Kähler potential, Wirtinger Hessian, determinant via Formula (2), and Kähler–Einstein theorem on $\mathbb{P}^n$ |
| [`Errata.lean`](Papers/arxiv_2201_13225/Errata.lean) | Counterexamples to typographical discrepancies in the Fubini–Study section of `arXiv:2201.13225v1` |
