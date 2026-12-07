# Systems of Difference Equations, Symmetries and Integrability Conditions (`arXiv:2209.00524v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Systems of difference equations, symmetries and integrability conditions*
- **Author(s)**: Louis Brady, Pavlos Xenitidis
- **Copyright**: Copyright © 2022 Louis Brady, Pavlos Xenitidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.00524 (`arXiv:2209.00524v1`); arXiv nlin.SI (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, algebraic and analytical constructions, examples,
symmetries, conservation laws, recursion-operator integrability conditions, and lattice-transpose
correspondences from Louis Brady and Pavlos Xenitidis, *"Systems of difference equations,
symmetries and integrability conditions"* (`arXiv:2209.00524v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

All paper-specific declarations reside inside `namespace Papers.arxiv_2209_00524`, built on top
of reusable pseudo-difference operator carriers in `PaperLib`:

- [`PaperLib/RingTheory/DifferenceRing/PseudoOperator.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/DifferenceRing/PseudoOperator.lean)
  — Formal Taylor (`TaylorDiffOp`) and Laurent (`LaurentDiffOp`) pseudo-difference operators over
  noncommutative coefficient rings with an automorphism $\mathcal{S}$, bilateral inverses
  (`firstOrderInv`) of $\mathcal{S} - \mathrm{I}$ and $\mathrm{Q}_0 + \mathrm{Q}_1\mathcal{S}$,
  local two-term inverse compositions (`localTwoTermInv_mul`), and ring equivalences with
  Mathlib's `SkewLaurentSeries` and `PowerSeries`.
- [`PaperLib/RingTheory/DifferenceRing/PseudoConjugacy.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/DifferenceRing/PseudoConjugacy.lean)
  — Coefficient extraction for conjugacy relations
  $\mathcal{T}(\mathfrak{R}) = \mathcal{B}^{-1}\circ\mathcal{A}\circ\mathfrak{R}\circ
  \mathcal{A}^{-1}\circ\mathcal{B}$ in both the invertible (`LaurentDiffOp` / `TaylorDiffOp`)
  and singular (`localTriple_coeffs`) settings, together with matrix trace conservation laws.

## Module Map (`Papers/arxiv_2209_00524/`)

1. [`Defs.lean`](Papers/arxiv_2209_00524/Defs.lean) — Two-dimensional lattice shifts $\mathcal{S}, \mathcal{T}$, $k$-component
   quadrilateral jet spaces `QuadJet k`, stencil functions `JetFn k β`, generalized symmetries
   `IsSymmetry`, extended symmetries `IsExtendedSymmetry`, conservation laws `IsConservationLaw`,
   and lattice transposition `transposeGrid` / `transposeQuad` / `transposeJet` (Section 2).
2. [`QuadSystems.lean`](Papers/arxiv_2209_00524/QuadSystems.lean) — Quadrilateral Jacobian matrices
   $\mathrm{Q}_{(p,q)}$ (`quadJacobian`), edge-eliminable variable pairs `IsEliminableOnEdge`,
   class $\mathcal{Q}$ systems `InClassQ` (Definition 1, Section 2.2), and non-triviality of
   conservation laws (`IsTrivialConservationLaw`).
3. [`RecursionOperators.lean`](Papers/arxiv_2209_00524/RecursionOperators.lean) — Linearized difference operators
   $\mathcal{A} = \mathrm{Q}_{(0,0)} + \mathrm{Q}_{(1,0)}\mathcal{S}$ and
   $\mathcal{B} = \mathrm{Q}_{(0,1)} + \mathrm{Q}_{(1,1)}\mathcal{S}$ (`quadOpALaurent`,
   `quadOpBLaurent`, `quadOpATaylor`, `quadOpBTaylor`), formal Laurent/Taylor evaluation
   (`evalLaurent`, `evalTaylor`), recursion-operator invariance of symmetries (Theorem 1:
   `recursion_op_maps_symmetries_laurent`, `recursion_op_maps_symmetries_taylor`), integer-power
   conjugacy closure $\mathfrak{R}^\ell$ (Remark 2: `recursion_op_pow_conjugacy_laurent`,
   `recursion_op_pow_conjugacy_taylor`), and formal bilateral inverses (`laurent_shift_sub_one_inv`,
   `taylor_shift_sub_one_inv`, `laurent_invA_mul_B_coeffs`, `laurent_invB_mul_A_coeffs`,
   `taylor_invA_mul_B_coeffs`, `taylor_invB_mul_A_coeffs`, Section 3 & Section 3.1).
4. [`IntegrabilityConditions.lean`](Papers/arxiv_2209_00524/IntegrabilityConditions.lean) — Invertible-Jacobian Laurent and
   Taylor integrability conditions, determinant/logarithmic and trace conservation laws
   (`laurent_first_integrability_cond`, `laurent_log_det_conservation_law`,
   `laurent_second_integrability_cond`, `laurent_trace_conservation_law`,
   `laurent_first_integrability_cond_fwdSymmJac`, `taylor_first_integrability_cond`,
   `taylor_log_det_conservation_law`, `taylor_second_integrability_cond`,
   `taylor_trace_conservation_law`, `taylor_first_integrability_cond_bwdSymmJac`, Section 3.1),
   $1 \times 1$ counterexamples to three printed Taylor typos (`erratum_taylor_log_det_printed_false`,
   `erratum_eq_deteq1T2_printed_false`, `erratum_eq_conlaw2a_printed_false`), and singular-Jacobian
   integrability conditions (`singular_rearranged_laurent_cond`, `singular_rearranged_taylor_cond`,
   `local_two_term_inv_comp_laurent`, `singular_local_triple_laurent_conds`,
   `singular_local_triple_taylor_conds`, Section 3.2).
5. [`Example1KdV.lean`](Papers/arxiv_2209_00524/Example1KdV.lean) — Coupled discrete potential KdV system
   (Section 2.4.1, Section 3.1.1, & Remark 3): invertible Jacobian matrices (`kdvQuad_jacobians`),
   class $\mathcal{Q}$ membership (`kdvQuad_inClassQ`), polynomial and logarithmic conservation laws
   (`kdv_poly_conservationLaw`, `kdv_log_conservationLaw`), first-order symmetries and extended
   master symmetry (`kdv_sym1_isSymmetry`, `kdv_sym1b_isSymmetry`,
   `kdv_masterSym_isExtendedSymmetry`), and $m$-direction transpose (`kdv_sym1M_isSymmetry`).
6. [`Example2NLS.lean`](Papers/arxiv_2209_00524/Example2NLS.lean) — Discrete nonlinear Schrödinger (NLS) quad system
   (Section 2.4.2, Section 3.2.1, & Remark 3): Jacobian matrices and determinant splitting
   (`nlsQuad_jacobian_00_det`, `nlsQuad_jacobian_10_det`, `nlsQuad_jacobian_01_det`,
   `nlsQuad_jacobian_11_det`), class $\mathcal{Q}$ membership (`nlsQuad_inClassQ`), logarithmic
   conservation law (`nls_log_conservationLaw`), first-order generalized symmetry
   (`nls_sym2_isSymmetry`), extended master symmetry (`nls_masterSym_isExtendedSymmetry`), and
   $m$-direction transpose (`nls_sym2M_isSymmetry`).
7. [`Example2NLSIVP.lean`](Papers/arxiv_2209_00524/Example2NLSIVP.lean) — Cross-axes initial value problem (IVP) and
   six-quadrilateral propagation for the discrete NLS system (Figure 2, Section 2.4.2).
8. [`Example3Toda.lean`](Papers/arxiv_2209_00524/Example3Toda.lean) — Discrete Toda quad system (Section 2.4.3 &
   Section 3.2.2): Jacobian matrices, class $\mathcal{Q}$ membership, three-quadrilateral
   elimination (Figure 3), singular inverse compositions $\mathcal{B}^{-1}\circ\mathcal{A}$ and
   $\mathcal{A}^{-1}\circ\mathcal{B}$, and lattice transposition (Remark 3).
9. [`Example3TodaSymm.lean`](Papers/arxiv_2209_00524/Example3TodaSymm.lean) — First- and second-order generalized
   symmetries (`todaSym1`, `todaSym2`, `todaSym3`, `todaSym4`), logarithmic and rational
   conservation laws (`(todaRho1, todaSigma1)`, `(todaVarrho, todaVarsigma)`, `(todaRho2, todaSigma2)`),
   induced $m$-direction symmetries (`todaSym1M`, `todaSym3M`, `todaSym4M`), and regular solution
   witnesses (Section 3.2.2 & Remark 3).
10. [`Example3TodaComm.lean`](Papers/arxiv_2209_00524/Example3TodaComm.lean),
    [`Example3TodaComm13.lean`](Papers/arxiv_2209_00524/Example3TodaComm13.lean),
    [`Example3TodaComm34.lean`](Papers/arxiv_2209_00524/Example3TodaComm34.lean) — Pairwise commutativity `[F, G] = 0` of
    all six pairs among the four discrete Toda generalized symmetries on regular jets (Section 3.2.2).
11. [Formalization Notes](#formalization-notes) — Documentation, counterexamples, and repaired statements for four
    printed typographical slips in `arXiv:2209.00524v1`.

## Scope & Verification

- **Verification**: Every theorem in `Papers/arxiv_2209_00524/` and `PaperLib/RingTheory/DifferenceRing/`
  is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
  `sorry`s and zero custom axioms.
- **Coverage**: Every definition, equation, theorem, proposition, remark, and example in
  `arXiv:2209.00524v1` (written in English) is formalized, including verified counterexamples and
  repairs for the four printed typographical slips logged in [Formalization Notes](#formalization-notes). Note that
  `arXiv:2209.00524v1` itself omits explicit formulas for two third-order Toda symmetries
  referenced in prose at lines 665 and 676 due to expression length.

## Formalization Notes

This section documents typographical discrepancies identified in the compiled LaTeX source
(`main.tex`) of Louis Brady and Pavlos Xenitidis,
*"Systems of difference equations, symmetries and integrability conditions"*
(`arXiv:2209.00524v1`), together with their Lean 4 counterexamples and repaired theorems in
`Papers/arxiv_2209_00524/`.

### 1. Coupled Discrete Potential KdV Jacobian Relation (Section 2.4.1, eq. `(14)`)

- **Source location**: `main.tex`, Section 2.4.1, equation `(14)`
  (, line 235).
- **Printed statement**:
  $$\mathrm{Q}_{(1,0)} = -\mathrm{Q}_{(1,0)} = \begin{pmatrix} 0 & u_{0,0} - u_{1,1} \\ v_{0,0} - v_{1,1} & 0 \end{pmatrix}.$$
- **Discrepancy**: For any non-zero matrix $M$ over $\mathbb{R}$, $M = -M$ does not hold; the
  intended relation between the horizontal and vertical Jacobian matrices of the coupled discrete
  potential KdV system `(13)` is $\mathrm{Q}_{(1,0)} = -\mathrm{Q}_{(0,1)}$
  (equivalently $\mathrm{Q}_{(0,1)} = -\mathrm{Q}_{(1,0)}$).
- **Formalized counterexample & repair**:
  - `Papers.arxiv_2209_00524.kdvQuad_jacobian_10_ne_neg_self` proves
    $\mathrm{Q}_{(1,0)}(U) \neq -\mathrm{Q}_{(1,0)}(U)$ for every $U$ in the regularity domain
    `kdvRegDomain`.
  - `Papers.arxiv_2209_00524.kdvQuad_jacobian_01_eq_neg_10` and `kdvQuad_jacobians` establish the
    repaired antisymmetry $\mathrm{Q}_{(0,1)}(U) = -\mathrm{Q}_{(1,0)}(U)$.

### 2. Taylor Logarithmic Conservation Law (Section 3.1, line 537 following eq. `(35)`)

- **Source location**: `main.tex`, Section 3.1, unnumbered display
  following equation `(35)` (, line 537).
- **Printed statement**:
  $$(\mathcal{T} - 1)\ln\det(\hat{\mathrm{R}}_{-1}) = (\mathcal{S} - 1)\ln\det(\mathrm{G}_0).$$
- **Discrepancy**: Taking $\ln\det$ of the first Taylor integrability condition
  $\mathcal{T}(\hat{\mathrm{R}}_{-1}) = \mathrm{G}_0^{-1}\hat{\mathrm{R}}_{-1}
  \mathcal{S}^{-1}(\mathrm{G}_0)$ yields
  $$(\mathcal{T} - 1)\ln\det(\hat{\mathrm{R}}_{-1}) =
  -(\mathcal{S} - 1)\mathcal{S}^{-1}\ln\det(\mathrm{G}_0),$$
  with a minus sign and $\mathcal{S}^{-1}$ shift relative to the printed right-hand side.
- **Formalized counterexample & repair**:
  - `Papers.arxiv_2209_00524.erratum_taylor_log_det_printed_false` constructs an explicit
    positive invertible $1 \times 1$ lattice system ($\mathrm{Q}_{(0,0)} = \mathrm{Q}_{(1,0)} = (1)$,
    $\mathrm{Q}_{(0,1)}(n, m) = (n^2 + 1)$, $\mathrm{Q}_{(1,1)}(n, m) = ((n + 1)^2 + 1)$) and
    Taylor recursion operator $\mathfrak{R}_T = \hat{\mathrm{R}}_{-1}\mathcal{S}^{-1}$ satisfying
    the recursion conjugacy equation for which the printed conservation law fails at $(1, 0)$.
  - `Papers.arxiv_2209_00524.taylor_log_det_conservation_law` proves the repaired identity
    $(\mathcal{T} - 1)\ln\det(\hat{\mathrm{R}}_{-1}) =
    -(\mathcal{S} - 1)\mathcal{S}^{-1}\ln\det(\mathrm{G}_0)$.

### 3. Second Taylor Integrability Condition (Section 3.1, eq. `(36a)`)

- **Source location**: `main.tex`, Section 3.1, equation `(36a)`
  (, line 543).
- **Printed statement**:
  $$\mathcal{T}(\hat{\mathrm{R}}_0) - \mathrm{G}_0^{-1}\hat{\mathrm{R}}_0\mathrm{G}_0 =
  \mathrm{G}_0^{-1}\hat{\mathrm{R}}_{-1}\mathcal{S}^{-1}(\mathrm{G}_1) -
  \mathrm{G}_0^{-1}\mathrm{G}_1\mathcal{S}\!\left(\mathrm{G}_0^{-1}\hat{\mathrm{R}}_1
  \mathcal{S}^{-1}(\mathrm{G}_1)\right)\mathrm{G}_1^{-1}\mathrm{G}_0.$$
- **Discrepancy**: Equating the $\mathcal{S}^0$ coefficients of
  $\mathcal{T}(\mathfrak{R}_T) = \mathcal{B}_T^{-1}\circ\mathcal{A}\circ\mathfrak{R}_T\circ
  \mathcal{A}_T^{-1}\circ\mathcal{B}$ using $\mathrm{F}_1 =
  -\mathrm{G}_0^{-1}\mathrm{G}_1\mathcal{S}(\mathrm{G}_0^{-1})$ yields $\hat{\mathrm{R}}_{-1}$
  rather than $\hat{\mathrm{R}}_1$ inside the $\mathcal{S}(\cdots)$ factor.
- **Formalized counterexample & repair**:
  - `Papers.arxiv_2209_00524.erratum_eq_deteq1T2_printed_false` constructs an explicit invertible
    $1 \times 1$ lattice system ($\mathrm{Q}_{(0,0)} = \mathrm{Q}_{(1,0)} = \mathrm{Q}_{(0,1)} =
    \mathrm{I}_1$, $\mathrm{Q}_{(1,1)}(n, m) = n^2 + 2$) and Taylor recursion operator
    $\mathfrak{R}_T = \hat{\mathrm{R}}_{-1}\mathcal{S}^{-1} + \hat{\mathrm{R}}_0$
    ($\hat{\mathrm{R}}_1 = 0$) satisfying the recursion conjugacy equation for which the printed
    identity fails at $(0, 0)$.
  - `Papers.arxiv_2209_00524.taylor_second_integrability_cond` proves the repaired identity with
    $\hat{\mathrm{R}}_{-1}$.

### 4. Taylor Trace Conservation Law (Section 3.1, eq. `(37)`)

- **Source location**: `main.tex`, Section 3.1, equation `(37)`
  (, line 552).
- **Printed statement**:
  $$(\mathcal{T} - 1)\mathrm{Tr}(\hat{\mathrm{R}}_0) =
  -(\mathcal{S} - 1)\mathrm{Tr}\!\left(\mathrm{G}_0^{-1}\hat{\mathrm{R}}_{-1}
  \mathcal{S}(\mathrm{G}_1)\right).$$
- **Discrepancy**: Taking the trace of the repaired second Taylor integrability condition `(36a)`
  gives $\mathcal{S}^{-1}(\mathrm{G}_1)$ rather than $\mathcal{S}(\mathrm{G}_1)$ inside the flux
  trace.
- **Formalized counterexample & repair**:
  - `Papers.arxiv_2209_00524.erratum_eq_conlaw2a_printed_false` refutes the printed trace identity
    on the same invertible $1 \times 1$ lattice system at $(0, 0)$.
  - `Papers.arxiv_2209_00524.taylor_trace_conservation_law` proves the repaired conservation law
    with $\mathcal{S}^{-1}(\mathrm{G}_1)$.
