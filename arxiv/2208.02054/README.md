# An Extremal Problem for Odd Univalent Polynomials (`arXiv:2208.02054v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dmitriy Dmitrishin, Daniel Gray, Alexander Stokolos, and Iryna Tarasenko,
*An extremal problem for odd univalent polynomials* (`arXiv:2208.02054v1`, `2022-08-03`).

## Formalization Notes

### Statement and Proof Discrepancies for `arXiv:2208.02054v1`

Formalization notes documenting seven discrepancies observed in the compiled LaTeX source
`Brandt-CMFT_UPDATED.tex` (`arXiv:2208.02054v1`, `2022-08-03`).
All counterexamples and sharp amended theorems below are formalized in
`Papers/arxiv_2208_02054/Errata.lean` inside `namespace Papers.arxiv_2208_02054`.

---

### 1. Proof of Theorem 1 (line 243): Upper bound `γ₁ < 1`

- **Source location**: `Brandt-CMFT_UPDATED.tex`, Section 2, line 243 (`arXiv:2208.02054v1`,
  `2022-08-03`).
- **Note**: After establishing `|(1 - γ₁) / γ₁| ≤ cos(π / (N + 1))`, the proof writes
  `taking into account that 0 < γ₁ < 1`. While `0 < γ₁` holds for every normalized admissible
  polynomial, the upper inequality `γ₁ < 1` does not hold uniformly in either the typically-real
  rotation class or the odd schlicht class.
- **Lean counterexamples**:
  - `Papers.arxiv_2208_02054.erratum_theorem1_gamma1_lt_one_false_at_one`: at `N = 1`, `Polynomial.X`
    satisfies `IsOddSchlichtPoly 1` and `IsOddTypicallyRealRotPoly 1` with `γ₁ = imagEvalAtI
    Polynomial.X = 1`, refuting `imagEvalAtI Polynomial.X < 1`.
  - `Papers.arxiv_2208_02054.erratum_theorem1_gamma1_lt_one_false_at_two`: at `N = 2`, the non-degenerate
    degree-`3` polynomial `F = X - (1 / 3) X^3` satisfies `IsOddSchlichtPoly 2 F` and
    `IsOddTypicallyRealRotPoly 2 F` (`F.natDegree = 3`), yet `γ₁ = imagEvalAtI F = 4 / 3 > 1`.
- **Amended statement (`Papers.arxiv_2208_02054.erratum_theorem1_gamma1_repaired`)**: For every `1 ≤ N`
  and `F` satisfying `IsOddTypicallyRealRotPoly N F`, `0 < imagEvalAtI F` and
  `extremalValue N ≤ imagEvalAtI F` hold unconditionally without assuming `imagEvalAtI F < 1`.

---

### 2. Proof of Statement B (lines 429–446): Swapped parity cases in cosine products

- **Source location**: `Brandt-CMFT_UPDATED.tex`, Section 3.1, lines 429–446
  (`arXiv:2208.02054v1`, `2022-08-03`).
- **Note**: The product formulas cited for `cos((N + 1) t)` and for the quotient
  `cos((N + 1) t) / (cos(2t) - cos(π / (N + 1)))` swap the `Even N` and `Odd N` branches:
  for even `N`, `N + 1` is odd and requires the leading `cos t` factor, whereas for odd `N`,
  `N + 1` is even and has no leading `cos t` factor.
- **Lean counterexamples**:
  - `Papers.arxiv_2208_02054.erratum_statementB_even_prod_false` and
    `Papers.arxiv_2208_02054.erratum_statementB_even_quot_false` (`N = 2, t = π / 3`): both even-`N`
    formulas fail because `cos t = 1 / 2 ≠ 1` is missing.
  - `Papers.arxiv_2208_02054.erratum_statementB_odd_prod_false` and
    `Papers.arxiv_2208_02054.erratum_statementB_odd_quot_false` (`N = 3, t = π / 3`): both odd-`N`
    formulas fail because an extra factor `cos t = 1 / 2` is inserted.
- **Amended statements**: `Papers.arxiv_2208_02054.erratum_statementB_cos_prod_repaired` and
  `Papers.arxiv_2208_02054.erratum_statementB_quot_repaired` establish the parity-matched product and
  quotient identities for all `N` and `t`.

---

### 3. Proof of Statement D, derivative of `v(t)` (line 472): Missing square on outer denominator

- **Source location**: `Brandt-CMFT_UPDATED.tex`, Section 3.2 ("Proof of Statement D"), line 472
  (`arXiv:2208.02054v1`, `2022-08-03`).
- **Note**: The printed formula for `v'(t)` places `sin^2(t) - sin^2(π / (2N + 2))` rather
  than its square `(sin^2(t) - sin^2(π / (2N + 2)))^2` in the outer denominator. (Eq. (9)
  on line 488 cancels the positive outer factor correctly.)
- **Lean counterexample**: `Papers.arxiv_2208_02054.erratum_statementD_deriv_false` proves at
  `N = 3` and `t = π / 3 ∈ (π / 4, π / 2)` that the printed expression differs from
  `deriv (extBoundaryIm 3) (π / 3)` (failing `HasDerivAt`) by a factor of `sin^2(π / 3) -
  sin^2(π / 8) < 1`.
- **Amended statement (`Papers.arxiv_2208_02054.erratum_statementD_deriv_repaired`)**: Restores the
  squared outer denominator `(sin^2 t - sin^2(π / (2N + 2)))^2` in `HasDerivAt (extBoundaryIm N) _ t`
  for all `2 ≤ N` and `t ∈ (π / (N + 1), π / 2)`.

---

### 4. Proof of Statement D, midpoint identity (line 498): `+ 1` instead of `+ 1 / 2`

- **Source location**: `Brandt-CMFT_UPDATED.tex`, Section 3.2 ("Proof of Statement D"), line 498
  (`arXiv:2208.02054v1`, `2022-08-03`).
- **Note**: Evaluating `(sin^2(π / (N + 1)) + sin^2(π / (2N + 2))) / (2 sin^2(π / (2N + 2)))`,
  the manuscript prints `= 2 cos^2(π / (2N + 2)) + 1 ≥ 2` instead of `= 2 cos^2(π / (2N + 2)) + 1 / 2`.
- **Lean counterexample**: `Papers.arxiv_2208_02054.erratum_statementD_midpoint_identity_false` proves at
  `N = 2` that the left-hand side equals `2` while `2 cos^2(π / 6) + 1 = 5 / 2`.
- **Amended statement (`Papers.arxiv_2208_02054.erratum_statementD_midpoint_identity_repaired`)**: Shows
  that the exact quotient equals `2 cos^2(π / (2N + 2)) + 1 / 2` for every `N : ℕ` and satisfies
  `≥ 2` for every `2 ≤ N`.

---

### 5. Proof of Statement D, Case 1 (lines 540–541): Quadratic cosine upper bound

- **Source location**: `Brandt-CMFT_UPDATED.tex`, Section 3.2 ("Proof of Statement D"), lines 540–541
  (`arXiv:2208.02054v1`, `2022-08-03`).
- **Note**: For odd `N ≥ 3` and `τ ∈ (0, π / (2N + 2)]`, the manuscript bounds
  `|cos((N + 1) τ)| (1 + 4 √2 sin^2 τ)` above by `(1 - (N + 1)^2 τ^2 / 2) (1 + 4 √2 τ^2)`.
  However, `cos θ ≥ 1 - θ^2 / 2` rather than `≤`, and for `θ = (N + 1) τ` near `π / 2` the factor
  `1 - θ^2 / 2` becomes negative while the left-hand side is nonnegative.
- **Lean counterexample**: `Papers.arxiv_2208_02054.erratum_statementD_case1_quad_bound_false` exhibits
  `N = 3` (`Odd 3`, `2 ≤ 3`) and `τ = π / 8 ∈ (0, π / 8]`, where the left-hand side is `0` while
  the printed right-hand side is strictly negative.
- **Amended statement (`Papers.arxiv_2208_02054.erratum_statementD_case1_quartic_bound_repaired`)**:
  Replaces `1 - θ^2 / 2` by the valid upper bound `1 - θ^2 / 2 + θ^4 / 24` (`θ = (N + 1) τ`),
  proving both the upper bound on `|cos((N + 1) τ)| (1 + 4 √2 sin^2 τ)` and `≤ 1` for every odd
  `N ≥ 3` and `τ ∈ (0, π / (2N + 2)]`.

---

### 6. Proof of Eq. (14) (line 637): Leading `x^{12}` coefficient

- **Source location**: `Brandt-CMFT_UPDATED.tex`, Section 3.2 ("Proof of Statement D"), line 637
  (`arXiv:2208.02054v1`, `2022-08-03`).
- **Note**: Expanding `(1 - x^2 / 2 + x^4 / 24)^3`, line 637 prints `+ (3 / 13824) x^{12}`
  instead of `(1 / 24)^3 x^{12} = (1 / 13824) x^{12}` (note that line 648 uses the correct
  `1 / 13824`).
- **Lean counterexamples**: `Papers.arxiv_2208_02054.erratum_aux_cube_expansion_false` refutes the printed
  identity for every real `x ≠ 0`, and `Papers.arxiv_2208_02054.erratum_aux_cube_expansion_false_at_pi_div_seven`
  gives the concrete witness `x = π / 7 ∈ (0, π / 7]`.
- **Amended statement (`Papers.arxiv_2208_02054.erratum_aux_cube_expansion_repaired`)**: Verifies the exact
  polynomial expansion with `+ (1 / 13824) x^{12}` for all `x : ℝ`.

---

### 7. Conjecture 2 (line 724): `"degree N"` versus $T$-symmetric order `N`

- **Source location**: `Brandt-CMFT_UPDATED.tex`, Section 4, line 724
  (`arXiv:2208.02054v1`, `2022-08-03`).
- **Note**: Conjecture 2 refers to `"the T-symmetric schlicht polynomial degree N"`, whereas
  the section's optimization setup (line 662) and the proposed sharp values (line 727, e.g.
  `1 / (2 cos^2(π / (2N + 2)))` at `T = 2`) index $T$-symmetric polynomials by order `N`, having
  degree `(N - 1) T + 1` (at most `(N - 1) T + 1`).
- **Lean counterexamples**:
  - `Papers.arxiv_2208_02054.erratum_conjecture2_exact_degree_two_empty`: at `T = 2` and `N = 2`, no
    normalized `2`-symmetric real polynomial has `natDegree = 2`, while `tSymmExtPolynomial 2 2`
    has `natDegree = 3`.
  - `Papers.arxiv_2208_02054.erratum_conjecture2_deg_le_two_not_sharp`: if interpreted as `natDegree ≤ 2`,
    every `F` in `IsTSymmSchlichtPoly 2 M F` equals `Polynomial.X` with Koebe radius `1`, so no
    such polynomial attains `tSymmEvalAtRoot 2 (tSymmExtPolynomial 2 2) = 2 / 3`.
- **Amended statement (`Papers.arxiv_2208_02054.erratum_conjecture2_order_two_repaired` &
  `Papers.arxiv_2208_02054.TSymmKoebeRadiusConjecture`)**: Uses the order-`N` class
  `IsTSymmSchlichtPoly T N F` (degree `(N - 1) T + 1`), and establishes the sharp lower bound
  `2 / 3 ≤ koebeRadius` with attainment by `tSymmExtPolynomial 2 2` at `T = 2, N = 2`.

## Source & Attribution

- **Title**: *An extremal problem for odd univalent polynomials*
- **Authors**: Dmitriy Dmitrishin, Daniel Gray, Alexander Stokolos (printed as *Alex Stokolos* in
  the compiled TeX manuscript), and Iryna Tarasenko
- **Copyright**: Copyright © 2022 the authors, retained under CC BY 4.0 (no explicit copyright
  notice is printed in the compiled TeX manuscript)
- **Source**: [https://arxiv.org/abs/2208.02054v1](https://arxiv.org/abs/2208.02054v1) (`arXiv:2208.02054v1`,
  dated `2022-08-03`, arXiv math.CV (2022); compiled LaTeX source
  `Brandt-CMFT_UPDATED.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is distributed under CC BY 4.0 without warranties
  (see Section 5 of the
  [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)); this formalization
  is likewise provided without warranties.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2208_02054.lean`,
  the modules under `Papers/arxiv_2208_02054/`, and `README.md`) is an AI-generated
  adaptation translated and formalized from the compiled preprint. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All paper-specific definitions, theorems, boundary estimates, univalence proofs, and asymptotic
results from Sections 0–4 of `Brandt-CMFT_UPDATED.tex` (stopping at
`\end{document}`, excluding commented lines and `\iffalse...\fi` blocks) are formalized inside
`namespace Papers.arxiv_2208_02054` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

### Truthful Scope Disclosure

- **Proved main results**: Theorem 1 (sharp lower bound `extremalValue N = 1 / (2 * cos^2(π / (2N + 2)))`
  and uniqueness on `IsOddTypicallyRealRotPoly N` / `IsOddSemidiscRHPPoly N`), Theorem 2 (Eq. (8),
  cleared polynomial and rational closed-form representations of `extPolynomial N`),
  Statements A–D (boundary positivity and piecewise monotonicity of `u(t)` and `v(t)`), Theorem 3
  (univalence `IsOddSchlichtPoly N (extPolynomial N)` for all `1 ≤ N`), Section 1
  optimality (Eq. (3)), the odd Koebe `1/2`-theorem (`ball_half_subset_image_of_isOddSchlichtPoly`
  and `half_le_koebeRadius_of_isOddSchlichtPoly`), and sharp Koebe radii at `N = 1` (`1`) and `N = 2`
  (`2 / 3`).
- **Open conjectures & problem statements (Section 4)**:
  - Conjecture 1 (`Papers.arxiv_2208_02054.TSymmExtremalConjecture`) and Conjecture 2
    (`Papers.arxiv_2208_02054.TSymmKoebeRadiusConjecture`) are open conjectures formalized
    as explicit `Prop` predicates (never assumed as axioms). Their `T = 2` (and `N = 1, 2` Koebe
    radius) cases are proved unconditionally (`tSymmExtremalConjecture_at_two`,
    `koebeRadius_extPolynomial_one`, `koebeRadius_extPolynomial_two`,
    `two_thirds_le_koebeRadius_of_isOddSchlichtPoly_two`), and for `T = 1` the Chebyshev coefficient
    identity (Eq. (2), `tSymmExtCoeff_one`) and boundary evaluation norm (Eq. (1),
    `tSymmEvalAtRoot_one_tSymmExtPolynomial`) are proved unconditionally.
  - Problem 1 (`Papers.arxiv_2208_02054.TSymmAsymptoticProblem`) is formalized as an
    explicit `Prop` predicate: coefficient convergence `tSymmExtCoeff T N s → tSymmKoebeCoeff T s`
    (`tendsto_tSymmExtCoeff`) is proved unconditionally for every `1 ≤ T`, and boundary-norm
    convergence `tSymmEvalAtRoot T (tSymmExtPolynomial T N) → 4^{-1/T}` is proved unconditionally
    for `T = 1` (`tendsto_tSymmEvalAtRoot_one`) and `T = 2` (`tendsto_tSymmEvalAtRoot_two`), while
    general `T ≥ 3` boundary-norm convergence remains open.
  - Figure 1 (numerical plots `021` and `022` for `N = 7, T = 4`) image files are
    absent from the source archive, and univalence of `tSymmExtPolynomial 4 7` is an
    illustrative instance of open Conjecture 1 rather than a proved theorem in the manuscript.
- **Formalization notes**: Seven statement and proof discrepancies verified in the compiled source are documented
  with compiling counterexamples on intended-domain objects and sharp amended theorems in
  [Formalization Notes](#formalization-notes) (`Papers.arxiv_2208_02054.Errata`).

## Section-to-Module Mapping

| Source section / label | Module | Key declarations |
|:--- |:--- |:--- |
| Abstract, Sec. 1 (Eq. (3)) | `Papers/arxiv_2208_02054/Defs.lean` | `oddRealPoly`, `IsNormalizedOddRealPoly`, `IsOddSchlichtPoly`, `imagEvalAtI`, `schlichtMinValue`, `extremalValue`, `extCoeff`, `extPolynomial`, `isOddSchlichtPoly_X`, `isOddSchlichtPoly_X_sub_third_cube` |
| Sec. 2: semidisc / typically real | `Papers/arxiv_2208_02054/Defs.lean` | `IsOddSemidiscRHPPoly`, `IsOddTypicallyRealRotPoly`, `isOddSemidiscRHPPoly_iff_isOddTypicallyRealRotPoly`, `IsOddSchlichtPoly.isOddTypicallyRealRotPoly`, `semidiscMinValue`, `coeff_im_eq_zero_of_mapsTo_semidisc_rhp`, `exists_real_poly_of_mapsTo_semidisc_rhp`, `isOddSemidiscRHPPoly_X_sub_cube` |
| Sec. 2: Eq. (5), Eq. (6), Eq. (7) | `Papers/arxiv_2208_02054/AlternatingTail.lean` | `alternatingTailCoeff`, `alternatingTailCoeff_add_succ`, `oddCosineSum_eq_cos_mul_evenCosineSum`, `oddCosineSum_alternatingTail_lower_bound` |
| Sec. 2: Theorem 1 (Eq. (4)) | `Papers/arxiv_2208_02054/ExtremalProblem.lean` | `oddCosineSum_alternatingTail_eq`, `alternatingTailCoeff_iff_add_succ`, `extremalValue_le_imagEvalAtI_of_isOddTypicallyRealRotPoly`, `eq_extPolynomial_of_isOddTypicallyRealRotPoly_of_imagEvalAtI_eq`, `isOddSemidiscRHPPoly_extPolynomial`, `isLeast_imagEvalAtI_semidisc`, `semidiscMinValue_eq` |
| Sec. 2: Theorem 2 (Eq. (8)) | `Papers/arxiv_2208_02054/ExtremalProblem.lean` | `extDenomPoly`, `extPolynomial_mul_denom_sq_eq_one`, `extPolynomial_mul_denom_sq_eq_two`, `extPolynomial_complex_eval_eq_one`, `extPolynomial_complex_eval_eq_two`, `extDenomPoly_complex_eval_exp_mul_I` |
| Sec. 3: `u(t)`, `v(t)`, Statements A–C | `Papers/arxiv_2208_02054/BoundaryCurve.lean` | `extBoundaryRe`, `extBoundaryIm`, `extBoundaryRe_eq_trig`, `extBoundaryIm_eq_trig`, `extBoundaryIm_pos_of_mem_Ioc`, `extBoundaryRe_strictAntiOn_Ico`, `extBoundaryRe_strictAntiOn`, `extBoundaryRe_lt_of_mem_Ioc` |
| Sec. 3: Statement D (Eq. (9)–(15)), Theorem 3, Sec. 1 (Eq. (3)) | `Papers/arxiv_2208_02054/Univalence.lean` | `hasDerivAt_extBoundaryIm`, `deriv_extBoundaryIm_neg_of_mem_Ioo`, `extBoundaryIm_strictAntiOn`, `isOddSchlichtPoly_extPolynomial`, `isLeast_imagEvalAtI_schlicht`, `schlichtMinValue_eq`, `isOddSchlichtPoly_eq_iff` |
| Abstract & Sec. 4: odd Koebe `1/2`, Eq. (1)–(2), Eq. (16), Conjecture 1, Problem 1, Conjecture 2 | `Papers/arxiv_2208_02054/Discussion.lean` | `ball_half_subset_image_of_isOddSchlichtPoly`, `half_le_koebeRadius_of_isOddSchlichtPoly`, `koebeRadius_extPolynomial_le`, `koebeRadius_extPolynomial_one`, `koebeRadius_extPolynomial_two`, `two_thirds_le_koebeRadius_of_isOddSchlichtPoly_two`, `tSymmRealPoly`, `IsTSymmSchlichtPoly`, `tSymmExtCoeff_one`, `tSymmEvalAtRoot_one_tSymmExtPolynomial`, `TSymmExtremalConjecture`, `tSymmExtremalConjecture_at_two`, `TSymmAsymptoticProblem`, `tendsto_tSymmExtCoeff`, `tendsto_tSymmEvalAtRoot_one`, `tendsto_tSymmEvalAtRoot_two`, `TSymmKoebeRadiusConjecture` |
| Verified source discrepancies | `Papers/arxiv_2208_02054/Errata.lean` | `erratum_*` counterexamples and amended theorems (see [Formalization Notes](#formalization-notes)) |

## Supporting Mathematical Libraries

- `PaperLib.Analysis.OrthogonalPolynomials.ChebyshevIIDeriv`: first-order differential
  recurrence and trigonometric derivative evaluation for Chebyshev polynomials of the second kind.
- `PaperLib.Analysis.SpecialFunctions.TrigProducts`: Gradshteyn–Ryzhik trigonometric product
  factorizations for `sin (2Mt)`, `cos (2rt)`, and `cos ((2r + 1)t)`.
- `PaperLib.Analysis.Fourier.FejerQuadrature`, `PaperLib.Analysis.Fourier.FejerSzaszBound`,
  `PaperLib.Analysis.Fourier.EgervarySzaszUniqueness`: Fejér quadrature nodes, weights, and
  discrete orthogonality; Fejér–Egerváry–Szász cosine bounds; and Egerváry–Szász extremal
  polynomials and uniqueness.
- `PaperLib.Analysis.UnivalentFunctions.TypicallyReal`: Rogosinski typically real holomorphic
  functions, Schwarz reflection, real-coefficient rigidity, and equivalence with odd
  semidisc-to-right-half-plane mappings.
- `PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem`,
  `PaperLib.Analysis.Complex.UnivalentDistortion.KoebeRadius`,
  `PaperLib.Analysis.Complex.UnivalentDistortion.BoundaryUnivalence`,
  `PaperLib.Analysis.Complex.UnivalentDistortion.Distortion`: schlicht functions, unit-circle
  winding numbers, boundary univalence criterion, and the Koebe one-quarter theorem.
