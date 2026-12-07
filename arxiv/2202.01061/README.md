# A Direct Proof of the 2nd Atiyah-Sutcliffe Conjecture for Convex Quadrilaterals

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mazen Bou Khuzam, *"A Direct Proof of the 2nd Atiyah-Sutcliffe Conjecture for Convex Quadrilaterals"* (`arXiv:2202.01061v1`, `math.MG`, submitted 2021-12-26, announced 2022).

## Overview & Scope

All definitions, intermediate lemmas, propositions, theorems, and corollaries of `arXiv:2202.01061v1` are formalized inside `namespace Papers.arxiv_2202_01061` and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), including an unconditional proof of Bou Khuzam's degree six inequality (`arXiv:2112.11765`) for convex quadrilaterals:

- **Section 1 (`AtiyahDeterminant.lean`)**: Identification $\mathbb{R}^3 \cong \mathbb{R} \times \mathbb{C}$, the Hopf map $h : \mathbb{C}^2 \to \mathbb{R}^3$ (`hopfMap`), quaternionic antipodal map $(z, w) \mapsto (-\overline{w}, \overline{z})$ (`atiyahJ`), explicit right inverse `hopfLift`, Atiyah's normalized lifts `atiyahLift`, symmetric tensor power columns `atiyahColumn` in `Sym[ℂ]^m (Fin 2 → ℂ)`, the Atiyah determinant `atiyahDet`, the $n = 2$ base case `atiyahDet_two`, the three Atiyah--Sutcliffe conjectures `(C1)`–`(C3)`, and the general implications `(C3) ⟹ (C2) ⟹ (C1)`.
- **Section 2 & 24-Permutation Expansion (`PlanarStandardForm.lean`)**: Planar configurations `{0} × ℂ`, Euclidean edge lengths `edgeLen`, unit directions `unitDir`, elementary symmetric tensor coordinates (`symFinTwoBasis_three_repr_tprod`), the standard form $At = P \cdot At_{\mathrm{ang}}$ (`atiyahDet_planar_eq_standard`), the 24-permutation angular sum (`angularDet_eq_sum_perm`), reality of the planar 4-point Atiyah determinant via permutation reversal (`atiyahDet_planar_im_eq_zero`), and full $\mathfrak{S}_4$ vertex-permutation invariance (`atiyahDet_planar_comp_perm`).
- **Section 3 Trigonometric Expansion & Cosine Bounds (`ConvexAngles.lean`)**: 2D orientation `orient2`, oriented angles `vecAngle`, convex quadrilateral predicate `IsConvexQuad` with the 12 interior angles $\alpha_j, \beta_j, \gamma_j$ (Figure 1), Theorem 1 (`angularDet_eq_theorem1`: $At_{\mathrm{ang}} = 24 + 8 S_1 + 2 S_2 + E$), the triangle cosine identity $\cos \alpha + \cos \beta + \cos \gamma = 1 + 4 \sin(\alpha/2)\sin(\beta/2)\sin(\gamma/2)$ (`cos_add_cos_add_cos_of_sum_eq_pi`), Corollary 1 (`corollary1_S1_ge_four`: $S_1 \ge 4$), and Corollary 2 (`corollary2_eight_S1_add_two_S2_ge_forty`: $8 S_1 + 2 S_2 \ge 40$).
- **Section 3 Sine-Product Factorization, Degree Six Inequality & Main Theorem (`BouKhuzamInequality.lean`)**: Area-sine identities for the four sub-triangles $A_{123}, A_{124}, A_{134}, A_{234}$, the six edge/diagonal sine-product identities (`scalarPart_mul_sineTermE`: $P \cdot E = 8(E_{12} + E_{23} + E_{34} + E_{14} - E_{13} - E_{24})$), an unconditional proof of Bou Khuzam's degree six inequality (`bouKhuzam_degree_six_ineq`: $E_{12} + E_{23} + E_{34} + E_{14} - E_{13} - E_{24} \ge 0$), nonnegativity `sineTermE_nonneg` ($E \ge 0$), and the Main Theorem (`atiyahSutcliffeConjecture2_convexQuad`: $\prod_{j < k} 2\|z_k - z_j\| \le \|At(z_0, z_1, z_2, z_3)\|$) together with Atiyah's first conjecture for convex quadrilaterals (`atiyahConjecture1_convexQuad`).
- **Concrete Witnesses & Discrepancy Counterexamples (`ExamplesAndErrata.lean`)**: Non-degenerate convex quadrilateral witnesses (`unitSquareQuad`, `scaledSquareQuad`, `asymmetricTrapezoidQuad`) and formal disproofs of the factor-of-2 and scalar-factor omissions in `main.tex` lines 627–694 (documented in `## Formalization Notes`).

## Module Map

- `Papers/arxiv_2202_01061.lean` — Root umbrella importing all five modules.
- `Papers/arxiv_2202_01061/AtiyahDeterminant.lean` — Hopf lift, symmetric tensor product, Atiyah determinant, and `(C3) ⟹ (C2) ⟹ (C1)`.
- `Papers/arxiv_2202_01061/PlanarStandardForm.lean` — Planar standard form $At = P \cdot At_{\mathrm{ang}}$, 24-permutation expansion, reality, and $\mathfrak{S}_4$ symmetry.
- `Papers/arxiv_2202_01061/ConvexAngles.lean` — Convex quadrilateral interior angles, Theorem 1, triangle cosine identity, Corollary 1, and Corollary 2.
- `Papers/arxiv_2202_01061/BouKhuzamInequality.lean` — Triangle area identities, $P \cdot E = 8(\dots)$, Bou Khuzam's degree six inequality, and the Main Theorem.
- `Papers/arxiv_2202_01061/ExamplesAndErrata.lean` — Concrete convex quadrilateral witnesses and formal discrepancy counterexamples.
- `## Formalization Notes` — Mathematical notes on minor constant-factor discrepancies in the source preprint.

## Formalization Notes

Source: Mazen Bou Khuzam, *"A Direct Proof of the 2nd Atiyah-Sutcliffe Conjecture for Convex Quadrilaterals"*, `arXiv:2202.01061v1` (`main.tex`).

### 1. Omitted Factor of 2 in the Edge/Diagonal Sine-Product Decomposition (`main.tex`, Section 3, lines 633 & 663–688)

- **Compiled statement**: In Section 3 (`main.tex`, line 633), the sine-product terms in $E$ associated with side $z_3 z_4$ are written as
  $$\sin\beta_1 \sin\beta_4 + \sin\beta_1 \sin\gamma_3 + \sin\alpha_2 \sin\alpha_3 + \sin\alpha_2 \sin\gamma_4 - 2\sin\alpha_2 \sin\beta_1,$$
  and multiplying this expression by the scalar part $P = a b c d e f$ is stated on line 663 to equal $4 A_{134} A_{234} c (a + e + d + b - 2f) = 4 E_{34}$ (with analogous coefficients $4 E_{12}, -4 E_{13}, 4 E_{14}, 4 E_{23}, -4 E_{24}$ on lines 671–687).
- **Note**: In Theorem 1 (`main.tex`, lines 540–548), each cosine term $\cos(\theta \pm \phi)$ in the 24-permutation sum appears with coefficient $2$ (from pairing each permutation $(a,b,c,d)$ with its reversal $(d,c,b,a)$), so its sine-product contribution is $\mp 2 \sin\theta \sin\phi$. Consequently, the side-$z_3 z_4$ block in $E$ carries an overall factor of $2$, and multiplying by $P = a b c d e f$ yields $8 E_{34}$ rather than $4 E_{34}$ (and similarly $8 E_{12}, -8 E_{13}, 8 E_{14}, 8 E_{23}, -8 E_{24}$).
- **Counterexample (`ExamplesAndErrata.lean`)**: For the unit square $z_0 = 0, z_1 = 1, z_2 = 1 + i, z_3 = i$ (`unitSquareQuad`, which satisfies `IsConvexQuad`), $P = 2$, the side-$z_3 z_4$ block in $E$ equals $2\sqrt{2}$, and $E_{34} = \sqrt{2}/2$, so $P \cdot (\text{side-}z_3 z_4\text{ block}) = 4\sqrt{2} \ne 2\sqrt{2} = 4 E_{34}$ (`erratum_side34_factor_disproof`).
- **Adjusted formulation (`BouKhuzamInequality.lean`)**: `scalarPart_mul_sineBlockSide_zero` through `scalarPart_mul_sineBlockDiag_one` prove the exact identities with coefficient $\pm 8$. Since $8 > 0$, the sign conclusion $E \ge 0$ is unaffected.

### 2. Omitted Scalar Factor $P$ in the Identity Relating $E$ and $E_{12} + E_{23} + E_{34} + E_{14} - E_{13} - E_{24}$ (`main.tex`, Section 3, lines 627 & 692)

- **Compiled statement**: Lines 627 and 692 state that $E$ itself equals $4(E_{12} + E_{23} + E_{34} + E_{14} - E_{13} - E_{24})$.
- **Note**: Because each term $E_{ij}$ has degree $6$ in the side lengths (a product of two triangle areas and two lengths) whereas $E$ is dimensionless, the exact relation includes the scalar part $P = r_{12} r_{13} r_{14} r_{23} r_{24} r_{34} > 0$ as well as the factor of $8$ from Item 1:
  $$P \cdot E = 8 (E_{12} + E_{23} + E_{34} + E_{14} - E_{13} - E_{24}).$$
- **Counterexamples (`ExamplesAndErrata.lean`)**: On `unitSquareQuad` ($P = 2$), $E = 8$ and $E_{12} + E_{23} + E_{34} + E_{14} - E_{13} - E_{24} = 2$, so $P \cdot E = 16 \ne 8$ (`erratum_scalar_sineTermE_factor_disproof`). On `scaledSquareQuad` of side length $2$ ($P = 128$), $E = 8$ whereas $4(E_{12} + E_{23} + E_{34} + E_{14} - E_{13} - E_{24}) = 512$ (`erratum_unscaled_sineTermE_factor_disproof`).
- **Adjusted formulation (`BouKhuzamInequality.lean`)**: `scalarPart_mul_sineTermE` proves $P \cdot E = 8(E_{12} + E_{23} + E_{34} + E_{14} - E_{13} - E_{24})$, and `sineTermE_nonneg` divides by $P > 0$ (`scalarPart_pos`) to deduce $E \ge 0$.

*Convention on 3D modulus (`AtiyahDeterminant.lean`)*: In general three-dimensional configurations with $n \ge 4$, $At$ can take non-real complex values, so `(C2)` and `(C3)` are stated using the modulus `‖atiyahDet P‖`; in the planar case of Sections 2–3, `atiyahDet` is real (`atiyahDet_planar_im_eq_zero`) and nonnegative for convex quadrilaterals.

## Source & Attribution

- **Title**: *A Direct Proof of the 2nd Atiyah-Sutcliffe Conjecture for Convex Quadrilaterals*
- **Author(s)**: Mazen Bou Khuzam
- **Copyright**: Copyright © 2021–2022 Mazen Bou Khuzam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.01061v1 (`arXiv:2202.01061v1`); arXiv math.MG (submitted 2021-12-26, announced 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
