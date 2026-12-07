# Formalization of *From boxes to polynomials: a story of generalisation* (`arXiv:2203.00223v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 3, `(1, 5)` cell cancellation display (`AkhyarGuoYuan.tex`, lines 1372–1376, `arXiv:2203.00223v1`)**:
   - **Printed expression**: In the intermediate product expanding $\alpha_{15}\alpha_{14}\alpha_{13}\alpha_{12}$ (where $\alpha_{ij} = \frac{1 - q^0 t^{j-i+1}}{1 - q^0 t^{j-i}}$ by line 1304), the second factor $\alpha_{14}$ at line 1373 is printed as $\frac{1 - q^0 t^4}{1 - q^0 t^4}$ (with denominator $1 - q^0 t^4$ rather than $1 - q^0 t^3$), giving the literal printed middle product
     $$\frac{1 - q^0 t^5}{1 - q^0 t^4} \cdot \frac{1 - q^0 t^4}{1 - q^0 t^4} \cdot \frac{1 - q^0 t^3}{1 - q^0 t^2} \cdot \frac{1 - q^0 t^2}{1 - q^0 t^1} = \frac{1 - q^0 t^5}{1 - q^0 t^1}.$$
   - **Discrepancy and counterexample**: Because the denominator $1 - q^0 t^3$ was replaced by $1 - q^0 t^4$, the literal middle product simplifies to $\frac{(1 - q^0 t^5)(1 - q^0 t^3)}{(1 - q^0 t^4)(1 - q^0 t^1)}$, which disagrees with $\frac{1 - q^0 t^5}{1 - q^0 t^1}$. At $(q, t) = (2, 3)$ over $\mathbb{Q}$, the literal printed product evaluates to $1573 / 40 \ne 121$ (`Papers.arxiv_2203_00223.lambda54432_cell_0_4_printed_counterexample` in [EllipticVersion.lean](Papers/arxiv_2203_00223/EllipticVersion.lean)).
   - **Amended formalization**: Using the intended denominator $1 - q^0 t^3$ in $\alpha_{14}$ restores exact telescoping to $\frac{1 - q^0 t^5}{1 - q^0 t^1}$ (`Papers.arxiv_2203_00223.lambda54432_cell_0_4_cancel_witness` in [EllipticVersion.lean](Papers/arxiv_2203_00223/EllipticVersion.lean)), consistent with Figure  and Theorem (Elliptic version).

## Source & Attribution

- **Title**: *From boxes to polynomials: a story of generalisation*
- **Author(s)**: Gypsy Akhyar, Yifan Guo, Lihexuan Yuan
- **Copyright**: Copyright © 2022 Gypsy Akhyar, Yifan Guo, Lihexuan Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.00223 (`arXiv:2203.00223v1`, `2022-02-28`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a `sorry`-free Lean 4 formalization of Akhyar, Guo, and Yuan (*From boxes to polynomials: a story of generalisation*, `arXiv:2203.00223v1`), built entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It covers all theorems, proofs, and worked examples of Sections 0–3 in full arbitrary `(μ, n)` generality, together with the Section 4 specializations scoped as detailed below.

All paper-specific declarations live inside `namespace Papers.arxiv_2203_00223` on top of canonical `YoungDiagram`, `Nat.Partition`, `MvPolynomial`, `QAnalogue`, Schur, Hall–Littlewood, Jack, and Macdonald polynomial carriers from `Mathlib`, `TauCeti`, and `PaperLib`. Sections 5–6 of the preprint (*The becoming of this article* and *Acknowledgements*) consist of historical and acknowledgement prose with no mathematical claims; a printed exponent slip in Section 3 is recorded with a Lean counterexample in `## Formalization Notes`.

### Scope Notes on Section 4 Specializations

- **Arbitrary variable count $n$**: The `q = t` (Schur), `t = 1` (monomial), and minimal-shape $(1^k)$ (elementary) specializations hold in arbitrary dimension `Fin n` over `ℂ` via `TauCeti.IsMacdonaldPoly` and `TauCeti.IsMacdonaldConstPoly`. The principal specialization bridge between `TauCeti.diagramSchurPoly` and the Polynomial/Integer hook-content identities holds for arbitrary Young diagrams `μ` with `μ.colLen 0 ≤ n`, and the `q = t^α`, `t → 1` (`α > 0`, `θ = α⁻¹`) Jack principal specialization limit holds for every partition `lam` with `lam.parts.card ≤ n`.
- **Two-variable closed form**: Full explicit specializations across the entire square—`t = 1` (`msymm`), `q = t` (`schurPoly`), `q = 0` (`TauCeti.hallLittlewoodP`), `t = 0` ($q$-Whittaker), `q → 1` (`e_{λ'}`), and `q = t^α, t → 1` (`TauCeti.jackPolyPart`)—are proved directly on two-row shapes `(a, b)` via `TauCeti.macdonaldPolyFinTwo`.

## Module Map

| Module | Source Coverage | Key Formalized Results |
|:--- |:--- |:--- |
| [Papers/arxiv_2203_00223.lean](Papers/arxiv_2203_00223/) | Barrel export | Re-exports all four formalization modules |
| [IntegerVersion.lean](Papers/arxiv_2203_00223/IntegerVersion.lean) | Sec. 0–1 (`(integer)`, eqs. (A)–(C)) | Concrete diagrams `(6,6,3,2,1)` & `(5,4,4,3,2)`, boundary-path step decomposition, row factorials, `integerVersion_cross_mul`, `integerVersion`, concrete `(5,4,4,3,2)` witness |
| [PolynomialVersion.lean](Papers/arxiv_2203_00223/PolynomialVersion.lean) | Sec. 2 (`(polynomial)`, eq. (D)) | `polynomialVersion_qInt`, `polynomialVersionI`, `t → 1` analytic collapse (`integerVersion_of_polynomialVersion_tendsto`), coarm/coleg/arm/leg identities, `polynomialVersionII` |
| [EllipticVersion.lean](Papers/arxiv_2203_00223/EllipticVersion.lean) | Sec. 3 (`(elliptic)`, eq. (E)) | 4-step combinatorial cancellation (`prod_range_Ico_range_eq_prod_cells`, `cell_elliptic_telescope`, `prod_cells_arm_eq_prod_cells_coarm`), `ellipticVersion`, `q = t` reduction, `(5,4,4,3,2)` witnesses & L1373 counterexample |
| [MacdonaldSquare.lean](Papers/arxiv_2203_00223/MacdonaldSquare.lean) | Sec. 4 (`fig:square3levels`, `fig:square`) | $e_2(x_0,x_1,x_2)$, arbitrary-`n` Schur, `(1^k)` Macdonald, `t = 1`/`q = t`, and Jack limits, plus two-variable `macdonaldPolyFinTwo` square (`t = 1`, `q = t`, `q = 0`, `t = 0`, `q → 1`, and `q = t^\alpha, t → 1`) |

Companion paper-independent library contribution: `PaperLib.Combinatorics.Young.CoarmColeg` (`coarm`, `coleg`, `coarmLength`, `colegLength`, and their content/hook-length identities).
