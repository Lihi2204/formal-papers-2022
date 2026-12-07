# Formalization of `arXiv:2212.11949`: Integral Representations for Classical 2-Orthogonal Polynomials

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On a new class of 2-orthogonal polynomials, II : The integral representations*
- **Author(s)**: Khalfa Douak, Pascal Maroni
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2212.11949 (`arXiv:2212.11949`); arXiv math.CA (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization (`Papers.arxiv_2212_11949`, corresponding to `main.tex`, compiled lines 1–1419, `arXiv:2212.11949v2`, submitted 2022-12-22) is verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

All declarations in `Papers/arxiv_2212_11949/` reside inside `namespace Papers.arxiv_2212_11949` and are stated on shared upstream carriers (`Polynomial.IsDOrthogonal`, `Polynomial.IsDualSeq`, `Polynomial.leftMulFunctional`, `Polynomial.distributionalDeriv`, `Polynomial.matMulFunctional`, `Real.airyAi`, `Real.gaussAiry`, `Real.besselI`, `Real.besselK`, `Real.parabolicCylinderD`, `Complex.besselJ`, `Complex.kummerU`, `Real.upperIncompleteGamma`, `TauCeti.lowerIncompleteGamma`, `TauCeti.Real.erf`, `TauCeti.Real.erfc`, and `ordinaryHypergeometric`).

Scope notes across Subsection 4.1 and Remarks:

- **Cases I.1–I.3, II, and Remark 4.1**: Proved for all stated parameter ranges (`I.1` on `ℝ` with Airy heat PDE, `K_{1/3}` identity on `(-α², ∞)` with `J_{±1/3}` on `(-∞, -α²)` per `(2.4)`, and `GAi`/`_3H_n` moments; `I.2` on the 3-ray complex starlike contour with all `(3n + r)`-th moments; `I.3` on the rescaled starlike contour with the cubic decomposition into monic Bateman polynomials `B̂_n^{α,β}` and Bateman–Macdonald weights; `II` on `(0, ∞)` with `ω_α(x) e^{-x-1}`).
- **Cases III.1, III.2, IV.2, VI.1, and VI.2**: Statement and sign/support/convergence discrepancies identified in the source preprint are documented with compiling Lean counterexamples in [Formalization Notes](#formalization-notes), and the corrected integral representations are proved in full (`III.1` generic plus limiting `1 + p + q = 0` and `2 + p + q = 0` on `ℝ`; `III.2` full-line Laguerre for `α ≥ 0`; `IV.2` full-line Hermite for `μ < 0`; `VI.1` generic with `δ₁ δ₀ = -1` and full-line limiting `1 + p + q = 0`, `2 + p + q = 0`; `VI.2` shifted Laguerre on `(0, ∞)` for `-1 < ν < 0, α ≥ 0`). In `VI.1` at `2 + p + q = 0`, the source remarks that half-line Dirac variants are left to the reader; only the full-line `ℝ` bilateral exponential representation is formalized here.
- **Cases IV.1 and V.1**: The formalization proves both the exact ODE residual (when `1/r - α₁ - 2r β₀ ≠ 0` in IV.1 or `(1/s - α₁ - 2s β₀ ≠ 0 ∨ s α₁ ≠ 1)` in V.1) and the origin derivative-jump obstruction showing that the source parabolic-Tricomi candidate `k e^{-r x^2 + x/(2r)} U(α; 1/2; r x^2)` fails distributional Systems `(S₁)` and `(S₂)` for `α > 0`. For all `α > 0`, smooth `C^∞(ℝ)` Weber parabolic-cylinder (`D_{-2α}(√(2r) x)`) weights are constructed in `CaseIVVParabolicCylinder.lean` and proved 2-orthogonal for all `r > 0, α > 0` (IV.1) and all `s > 0, α > 0` (V.1, including the canonical `β₀ = 0, α₁ = 1/s, γ = -1` slice `α = 1/(16 s³)` for every `s > 0`), specializing at `α = 1/2` to the `erfc` weights of `CaseIVVSmoothErfc.lean`.
- **Remark 4.3 `(A-i)/(A-ii)`**: Algebraic coefficient ratio identities and positivity/asymptotic properties of `(n + ρ + 1)/(n + ρ)` are formalized in `LaguerreHermiteCases.lean`.

## Module Map

- [Basic.lean](Papers/arxiv_2212_11949/Basic.lean): Section 1 & Subsection 2.6 — recurrence coefficients (`betaCoeff`, `alphaCoeff`, `gammaCoeff`, `tilde*Coeff`), polynomial sequences (`polySeq`, `derivPolySeq`), dual sequences (`dualSeq`, `derivDualSeq`), 2-orthogonality (`isDOrthogonal_polySeq`, `isDOrthogonal_derivPolySeq`), and null-functional representations (`IsNullFunctionalRep`, `stieltjesNullFn`).
- [FunctionalEquation.lean](Papers/arxiv_2212_11949/FunctionalEquation.lean): Section 3 — finite dual-expansion lemma (`lemma_3_1`), `2 × 2` matrix differential equation (`phiMatrix`, `psiMatrix`, `matrix_diff_eq`, `matrix_diff_eq_dualSeq`), classification into Systems `(S₁)–(S₃)` (`functional_systems_of_isDualSeq`), non-regularity of `u₁` (`not_isQuasiDefinite_dual_one`), and 4 concrete witnesses over `ℚ`.
- [IntegralFunctionals.lean](Papers/arxiv_2212_11949/IntegralFunctionals.lean): Section 4 — adjoint differential operators (`FPoly`, `GPoly`, `FPoly₂`, `FPoly₃`), system uniqueness (`eq_dualSeq_of_system1`, `eq_dualSeq_of_system2`, `eq_dualSeq_of_system3`), and integral/Dirac/starlike functional wrappers (`weightFunctional`, `diracIntegralFunctional`, `starlikeFunctional`).
- [IntegralReduction.lean](Papers/arxiv_2212_11949/IntegralReduction.lean): Section 4 — real-axis, split-at-zero, and half-line Dirac integration-by-parts reductions for Systems `(S₁)` and `(S₂)`.
- [StarlikeSystem3Reduction.lean](Papers/arxiv_2212_11949/StarlikeSystem3Reduction.lean): Section 4 — 3-ray complex starlike contour reduction (`system2_of_starlike`) and System `(S₃)` IBP reductions (`system3_of_split_zero_univ`, `system3_of_smooth_univ`, `system3_of_Ioi_dirac`).
- [AiryCases.lean](Papers/arxiv_2212_11949/AiryCases.lean): Section 2.2 & Subcases I.1–I.3 — Gauss–Airy weights (`airyI1W0`, `airyI1W1`), heat PDE (`heatAiry_pde`), `K_{1/3}` / `J_{±1/3}` identities and domain note (`airyI1W0_eq_besselK`, `airyI1W0_at_neg_sq`, `airyI1W0_eq_besselJ_of_lt`, `airyI1W0_besselK_domain_erratum`), 3-variable Hermite moments (`threeVarHermite0`), 3-ray starlike Airy weights (`airyI2W0`, `airyI2W1`) with all `(3n + r)`-th moments, and rescaled cubic decomposition into monic Bateman polynomials (`monicBatemanPoly`, `polySeq_airyI3_three_mul*`).
- [MacdonaldBesselCases.lean](Papers/arxiv_2212_11949/MacdonaldBesselCases.lean): Section 2.1, Subcase I.3 (Bateman), & Case II — scaled modified Bessel functions (`scaledBesselI`, `scaledBesselK`), Bateman–Macdonald 2-orthogonality (`batemanW0`, `batemanW1`, `isDOrthogonal_monicBatemanPoly`), and Bessel-exponential 2-orthogonality (`caseIIW0`, `caseIIW1`, `caseII_isDOrthogonal`).
- [TricomiHelpers.lean](Papers/arxiv_2212_11949/TricomiHelpers.lean): Section 2.3 & Case III/VI helpers — real Tricomi function `realKummerU`, modified kernels `scriptU`/`scriptV`, ODE/derivatives, origin asymptotics, decay/integrability, and Laplace–Euler hypergeometric evaluation (`integral_exp_neg_mul_realKummerU`).
- [CaseIIITricomi.lean](Papers/arxiv_2212_11949/CaseIIITricomi.lean): Subcase III.1 (`main.tex` ll. 809–1024) — companion-sign counterexample (`caseIII1_tildeK_sign_erratum`), half-line Dirac impossibility (`caseIII1_dirac_Ioi_eq_zero_of_diff_eq`, `caseIII1_dirac_Ioi_ne_dualSeq_zero`), and repaired full-line representations (`caseIII1_isDOrthogonal`, `caseIII1Log_isDOrthogonal`, `caseIII1Exp_isDOrthogonal`).
- [LaguerreHermiteCases.lean](Papers/arxiv_2212_11949/LaguerreHermiteCases.lean): Subcases III.2, IV.2, VI.2, & Remark 4.3 — boundary/support/sign counterexamples (`laguerre_ibp_erratum_zero`, `laguerre_Ioi_dirac_relation_erratum`, `hermite_Ioi_relation_erratum`, `laguerreVI2W1_bad_ode_erratum`, `laguerreVI2W1_bad_integral_erratum`), repaired 2-orthogonal representations (`laguerre_isDOrthogonal`, `hermite_isDOrthogonal`, `laguerreVI2_isDOrthogonal`), and `(A-i)/(A-ii)` ratio properties (`rhoRatioAii`, `tendsto_rhoRatioAii_atTop`).
- [CaseIVVVITricomi.lean](Papers/arxiv_2212_11949/CaseIVVVITricomi.lean): Subcases IV.1 & V.1 — ODE residual and origin derivative-jump counterexamples (`caseIV1_c0_erratum`, `tendsto_deriv_caseIV1PaperW0_zero`, `caseIV1PaperW0_jump_and_system1_erratum`, `caseV1_ode_erratum`, `caseV1PaperW0_system2_erratum`).
- [CaseIVVSmoothErfc.lean](Papers/arxiv_2212_11949/CaseIVVSmoothErfc.lean): Subcases IV.1 & V.1 (`α = 1/2`) — smooth `C^∞(ℝ)` `erfc` weights (`caseIV1SmoothW0`, `caseIV1SmoothW1`, `caseV1SmoothW1`) and 2-orthogonality (`caseIV1Smooth_isDOrthogonal`, `caseV1Smooth_isDOrthogonal`, `caseV1Smooth_half_isDOrthogonal`).
- [CaseIVVParabolicCylinder.lean](Papers/arxiv_2212_11949/CaseIVVParabolicCylinder.lean): Subcases IV.1 & V.1 (general `α > 0`) — smooth `C^∞(ℝ)` Weber parabolic-cylinder weights (`caseIV1PCW0`, `caseIV1PCW1`, `caseV1PCW1`), `α = 1/2` `erfc` specialization (`caseIV1PCW0_one_half`, `caseIV1PCW1_one_half`, `caseV1PCW1_one_half`), and 2-orthogonality (`caseIV1PC_isDOrthogonal`, `caseIV1PC_isDOrthogonal_of_params`, `caseV1PC_isDOrthogonal`, `caseV1PC_canonical_isDOrthogonal` for all `s > 0`).
- [CaseVITricomi.lean](Papers/arxiv_2212_11949/CaseVITricomi.lean): Subcase VI.1 generic (`main.tex` ll. 1220–1312) — `δ₁ δ₀` sign contradiction and hypergeometric series divergence (`caseVI1_delta_sign_erratum`, `caseVI1Paper_divergent_erratum`), plus repaired `δ₁ δ₀ = -1` modified-Tricomi representation (`caseVI1_isDOrthogonal`, `caseVI1_rat_witness`).
- [CaseVILimiting.lean](Papers/arxiv_2212_11949/CaseVILimiting.lean): Subcase VI.1 limiting cases (`main.tex` ll. 1313–1356) — `1 + p + q = 0` Dirac impossibility and divergent series counterexamples (`caseVI1_dirac_Ioi_eq_zero_of_diff_eq`, `caseVI1_paper_dirac_1pq_erratum`) with repaired `ℝ`-logarithmic representation (`caseVI1Log_isDOrthogonal`, `caseVI1Log_rat_witness`), and `2 + p + q = 0` ODE/normalization counterexamples (`caseVI1Exp_paper_erratum`) with repaired bilateral exponential representation (`caseVI1Exp_isDOrthogonal`, `caseVI1Exp_rat_witness`).

### Reusable Library Modules Added

To support shared polynomial and special-function infrastructure cleanly across papers, two paper-independent library leaves were added under standard Lean axioms:

- `PaperLib.Analysis.OrthogonalPolynomials.DOrthogonal`: algebraic polynomial functional calculus (`leftMulFunctional`, `distributionalDeriv`, `matMulFunctional`), dual sequence existence/uniqueness, Maroni's finite dual-expansion lemma, and `Polynomial.IsDOrthogonal` / `Polynomial.isDOrthogonal_iff_X_pow`.
- `PaperLib.Analysis.SpecialFunctions.GaussAiry`: negative-axis bounds, global exponential-moment integrability, half-line `(3n)` / `(3n+1)` moments for `Real.airyAi`, the three-variable Gauss–Airy integral `Real.gaussAiry`, and the bilateral Airy Laplace transform `Real.integral_exp_mul_airyAi`.

## Formalization Notes

This document records mathematical discrepancies encountered when formalizing compiled Section 4 statements and proofs of Khalfa Douak and Pascal Maroni, *On a new class of 2-orthogonal polynomials, II : The integral representations* (`main.tex`, `arXiv:2212.11949`, submitted 2022-12-22). Each item below is accompanied by a compiling Lean 4 counterexample on canonical carriers satisfying the paper's standing assumptions and a repaired formal theorem under standard Lean axioms.

---

### 1. Subcase III.1: Sign of Companion Constants `\tilde{k}_1, \tilde{k}_2`

- **Source location**: `main.tex`, Proposition in Subcase III.1, equation `(4.45)` (ll. 855–859).
- **Discrepancy**: Using `\eta = 2p`, `\Gamma(1 - q) = -q\Gamma(-q)`, and `\Gamma(-p) k_1 = \Gamma(-q) k_2` (`(4.49)`), the companion normalizations `\tilde{k}_1 = k_1 / \eta` and `\tilde{k}_2 = k_2 / \eta` carry an overall minus sign:
  $$\tilde{k}_1 = -\frac{q\Gamma(-q)}{2\Delta(p,q)}, \qquad \tilde{k}_2 = -\frac{q\Gamma(-p)}{2\Delta(p,q)}.$$
  Equation `(4.45)` omits this minus sign in both constants, which negates `w_1` and yields `\langle u_1, X \rangle = -1` instead of `1`.
- **Lean counterexample**: [`Papers.arxiv_2212_11949.caseIII1_tildeK_sign_erratum`](Papers/arxiv_2212_11949/CaseIIITricomi.lean) proves for all `-1 < p < 0`, `-1 < q < 0` with `-2 < p + q < -1` that the un-negated weight equals `-caseIII1W1 p q`, fails the companion differential relation on `(0, ∞)`, maps `X ↦ -1`, and violates both `u_1 = dualSeq (-1) 0 (q - p) (-(p + q)) (2 * q) 1` and the second equation of `(S₁)`.
- **Repaired formulation**: [`caseIII1TildeK1`](Papers/arxiv_2212_11949/CaseIIITricomi.lean), [`caseIII1TildeK2`](Papers/arxiv_2212_11949/CaseIIITricomi.lean), [`caseIII1W1`](Papers/arxiv_2212_11949/CaseIIITricomi.lean), and [`caseIII1_isDOrthogonal`](Papers/arxiv_2212_11949/CaseIIITricomi.lean).

---

### 2. Subcase III.1: Half-Line Dirac Representations in Remark 4.2 and `1 + p + q = 0`

- **Source location**: `main.tex`, Remark 4.2 (ll. 954–966) and limiting case `1 + p + q = 0` (ll. 971–1001, equations `(4.51)–(4.53b)`).
- **Discrepancy**: Both Remark 4.2 (`-2 < p + q < -1`) and the limiting case `1 + p + q = 0` (`q = -1 - p`, `-1 < p < 0`) propose half-line `[0, ∞)` measures `d\mu_0(x) = (k\mathscr{U}(x; p, q) + \lambda_0\delta(x))\,dx` with `k ≠ 0, \lambda_0 ≠ 0`, computing `\lambda_0` by evaluating the boundary condition `(4.53a)` at `f = 1` (`main.tex` l. 996) and leaving Remark 4.2 to the reader. However, because `x\mathscr{U}(x; p, q) → 0` as `x → 0⁺` and `x → +∞` for `-1 < p` and `p + q ≤ -1`, testing the distributional equation `(\phi u_0)'' + (\vartheta u_0)' + \chi u_0 = 0` at `f(x) = X` annihilates the integral boundary terms and yields `\lambda_0(-(p + q)) = 0`. Since `p + q ≤ -1 < 0`, this forces `\lambda_0 = 0`, and testing at `f = 1` then forces `k = 0`.
- **Lean counterexample**: [`Papers.arxiv_2212_11949.caseIII1_dirac_Ioi_eq_zero_of_diff_eq`](Papers/arxiv_2212_11949/CaseIIITricomi.lean) and [`Papers.arxiv_2212_11949.caseIII1_dirac_Ioi_ne_dualSeq_zero`](Papers/arxiv_2212_11949/CaseIIITricomi.lean) establish for all `-1 < p` and `p + q ≤ -1` that any half-line `k\mathscr{U} + \lambda_0\delta_0` solution satisfies `\lambda_0 = 0 ∧ k = 0` and cannot equal `dualSeq (-1) 0 (q - p) (-(p + q)) (2 * q) 0`.
- **Repaired formulation**: Full-line `ℝ` logarithmic-Tricomi weights [`caseIII1LogW0`](Papers/arxiv_2212_11949/CaseIIITricomi.lean), [`caseIII1LogW1`](Papers/arxiv_2212_11949/CaseIIITricomi.lean), and [`caseIII1Log_isDOrthogonal`](Papers/arxiv_2212_11949/CaseIIITricomi.lean) for `-1 < p < 0`, where the `x w_0'(x)` limits cancel symmetrically across `0⁺` and `0⁻` with no Dirac masses.

---

### 3. Subcase III.2: Integration-by-Parts Boundary Term at `\alpha = 0` and Half-Line Support

- **Source location**: `main.tex`, Proposition and proof in Subcase III.2 (ll. 1039–1086, equation `(4.61)`).
- **Discrepancies**:
  1. In `(4.61)` (l. 1069), the `w_0(x) e^{-x}` term from `[t^\alpha e^{-2t}/\Gamma(\alpha+1)]_0^x` drops the lower endpoint `-1` when `\alpha = 0`, and its sign/constant combination yields `\int_0^x w_0'(t)e^{-t}\,dt ≠ w_0(x)e^{-x} + 2^{-1}(1 - \Gamma(1, 2x)/\Gamma(1))` at `\alpha = 0`.
  2. The Proposition (ll. 1039–1045) restricts `w_1` to `x ≥ 0` with Dirac mass `\lambda_1 = -2^{-(\alpha+1)}` and `\lambda_0 = 0`. For `u_0 = \int_0^\infty (\cdot) w_0\,dx` and `u_1 = \int_0^\infty (\cdot) w_1\,dx + \lambda_1\delta_0`, testing the System `(S_3)` relation `\delta_0 u_1' - u_1 = u_0'` (`\delta_0 = 1`) at `f(x) = X` annihilates `\lambda_1 f(0) = 0` while retaining `\int_0^\infty x w_1(x)\,dx` and `-u_1(1)`, leaving an uncompensated discrepancy `(\delta_0 D u_1 - u_1)(X) - (D u_0)(X) = 2^{-(\alpha+1)} ≠ 0` for all `\alpha ≥ 0`.
- **Lean counterexamples**: [`Papers.arxiv_2212_11949.laguerre_ibp_erratum_zero`](Papers/arxiv_2212_11949/LaguerreHermiteCases.lean) and [`Papers.arxiv_2212_11949.laguerre_Ioi_dirac_relation_erratum`](Papers/arxiv_2212_11949/LaguerreHermiteCases.lean).
- **Repaired formulation**: [`laguerreW0`](Papers/arxiv_2212_11949/LaguerreHermiteCases.lean) and [`laguerreW1`](Papers/arxiv_2212_11949/LaguerreHermiteCases.lean) extended to all of `ℝ` (with `w_1(x) = -2^{-(\alpha+1)} e^x` on `(-∞, 0)` and zero Dirac masses), [`laguerre_system3`](Papers/arxiv_2212_11949/LaguerreHermiteCases.lean), and [`laguerre_isDOrthogonal`](Papers/arxiv_2212_11949/LaguerreHermiteCases.lean) for all `\alpha ≥ 0`.

---

### 4. Subcases IV.1 and V.1: Parabolic-Tricomi ODE Residual and Origin Derivative Jump

- **Source location**: `main.tex`, Subcase IV.1 Proposition (ll. 1103–1157, equations `(4.65)–(4.67)`) and Subcase V.1 Proposition (ll. 1204–1216).
- **Discrepancies**:
  1. In Subcase IV.1 (`ll. 1103–1113`), the proposition omits the condition `c_0 = 1/r - \alpha_1 - 2r\beta_0 = 0` used inside its proof (l. 1133), leaving a nonzero ODE residual in `(4.62)` whenever `1/r - \alpha_1 - 2r\beta_0 ≠ 0`. Symmetrically, in Subcase V.1 (`ll. 1204–1211`), the candidate fails `(4.71)` unless both `1/s - \alpha_1 - 2s\beta_0 = 0` and `s\alpha_1 = 1` (forcing `\beta_0 = 0`, `\alpha_1 = 1/s`, `\eta = -1`).
  2. Even when these algebraic constraints hold with `\alpha > 0`, `U(\alpha; 1/2; r x^2)` behaves near `x = 0` as `\frac{\Gamma(1/2)}{\Gamma(\alpha + 1/2)} - \frac{2\sqrt{\pi r}}{\Gamma(\alpha)}|x| + \dots`, producing a symmetric cusp at `x = 0`: the one-sided derivative limits of `w_0 = k e^{-rx^2 + x/(2r)} U(\alpha; 1/2; rx^2)` jump by `L^+ - L^- = -4 k\sqrt{\pi r}/\Gamma(\alpha) ≠ 0`. Consequently, `w_1` is discontinuous at `x = 0` (contradicting l. 1155) and `u_0` fails the distributional equations `(S_1)` (IV.1) and `(S_2)` (V.1) when tested against `f = 1`.
- **Lean counterexamples**: [`Papers.arxiv_2212_11949.caseIV1_c0_erratum`](Papers/arxiv_2212_11949/CaseIVVVITricomi.lean), [`Papers.arxiv_2212_11949.tendsto_deriv_caseIV1PaperW0_zero`](Papers/arxiv_2212_11949/CaseIVVVITricomi.lean), [`Papers.arxiv_2212_11949.caseIV1PaperW0_jump_and_system1_erratum`](Papers/arxiv_2212_11949/CaseIVVVITricomi.lean), [`Papers.arxiv_2212_11949.caseV1_ode_erratum`](Papers/arxiv_2212_11949/CaseIVVVITricomi.lean), and [`Papers.arxiv_2212_11949.caseV1PaperW0_system2_erratum`](Papers/arxiv_2212_11949/CaseIVVVITricomi.lean).
- **Repaired formulation (general `\alpha > 0` and `\alpha = 1/2`)**: Replacing the piecewise `U(\alpha; 1/2; r x^2)` factor by Weber's globally smooth (`C^\infty(\mathbb{R})`) negative-order parabolic cylinder function `e^{-r x^2 / 2} D_{-2\alpha}(\sqrt{2r}\,x)` removes the cusp for **all** `\alpha > 0`. [`CaseIVVParabolicCylinder`](Papers/arxiv_2212_11949/CaseIVVParabolicCylinder.lean) proves [`caseIV1PC_isDOrthogonal`](Papers/arxiv_2212_11949/CaseIVVParabolicCylinder.lean) and [`caseIV1PC_isDOrthogonal_of_params`](Papers/arxiv_2212_11949/CaseIVVParabolicCylinder.lean) for all `r > 0, \alpha > 0` (`IV.1`), [`caseV1PC_isDOrthogonal`](Papers/arxiv_2212_11949/CaseIVVParabolicCylinder.lean) for all `s > 0, \alpha > 0` (`V.1`), and [`caseV1PC_canonical_isDOrthogonal`](Papers/arxiv_2212_11949/CaseIVVParabolicCylinder.lean) for the canonical `\beta_0 = 0, \alpha_1 = 1/s, \gamma = -1` slice (`\alpha = 1/(16 s^3)`) across **all `s > 0`**. At `\alpha = 1/2`, `D_{-1}(\sqrt{2r}\,x) = \sqrt{\pi/2}\,e^{r x^2 / 2}\mathrm{erfc}(\sqrt{r}\,x)`, recovering the `erfc` weights in [`CaseIVVSmoothErfc`](Papers/arxiv_2212_11949/CaseIVVSmoothErfc.lean) ([`caseIV1Smooth_isDOrthogonal`](Papers/arxiv_2212_11949/CaseIVVSmoothErfc.lean), [`caseV1Smooth_isDOrthogonal`](Papers/arxiv_2212_11949/CaseIVVSmoothErfc.lean), [`caseV1Smooth_half_isDOrthogonal`](Papers/arxiv_2212_11949/CaseIVVSmoothErfc.lean)).

---

### 5. Subcase IV.2: Half-Line `w_1` vs Full-Line `w_0` Support Mismatch

- **Source location**: `main.tex`, Proposition in Subcase IV.2 (ll. 1173–1187).
- **Discrepancy**: Pairing `u_0(f) = \int_{-\infty}^{+\infty} f(x) w_0(x)\,dx` (normalized over `ℝ`, with `\int_0^{+\infty} w_0(x)\,dx = 1/2`) with `u_1(f) = \int_0^{+\infty} f(x) w_1(x)\,dx` supported only on `[0, ∞)` violates the `(S_3)` relation `\delta_0 u_1' - u_1 = u_0'` (`\delta_0 = \mu^{-1}`) when tested at `f(x) = X`: the left-hand side evaluates to `-1/2` whereas `(D u_0)(X) = -1`.
- **Lean counterexample**: [`Papers.arxiv_2212_11949.hermite_Ioi_relation_erratum`](Papers/arxiv_2212_11949/LaguerreHermiteCases.lean) for all `\mu < 0`.
- **Repaired formulation**: [`hermiteUnivW1`](Papers/arxiv_2212_11949/LaguerreHermiteCases.lean) defined across all of `ℝ`, [`hermite_system3`](Papers/arxiv_2212_11949/LaguerreHermiteCases.lean), and [`hermite_isDOrthogonal`](Papers/arxiv_2212_11949/LaguerreHermiteCases.lean).

---

### 6. Subcase VI.1: Sign of `\delta_1 \delta_0`, Series Divergence, and Limiting Cases

- **Source location**: `main.tex`, Subcase VI.1 (ll. 1223–1356, Proposition ll. 1236–1249, limiting cases ll. 1317–1355).
- **Discrepancies**:
  1. **Generic case (`\delta_1\delta_0 = 1` vs `\delta_1 < 0 < \delta_0`, ll. 1223–1312)**: Setting `\delta_1\delta_0 = 1` (`s^2 - r^2 = 1`, l. 1223) contradicts `\delta_1 < 0 < \delta_0` (`0 < r` and `-r < s < r`, ll. 1236, 1256), whose product is negative. Conversely, `\delta_1\delta_0 = 1` with `r ≠ 0` forces `1 < \max(\delta_0^2, \delta_1^2)` and exponential growth `e^{\delta_1 x} U(1+q; 2+p+q; 2rx) \to +\infty` as `x \to +\infty` (or symmetrically at `-\infty` when `s < 0`). Moreover, under `0 < s < r` and `r^2 - s^2 = 1` (`\delta_1\delta_0 = -1`), `\delta_0^2 > 1` so the hypergeometric series `{}_2F_1(1, 1+q; 1-p; \delta_0^2)` in `J_1` (l. 1302) diverges.
  2. **Limiting case `1 + p + q = 0` (ll. 1317–1332)**: The series `{}_2F_1(1, -p; 1-p; \delta_0^2)` (l. 1330) likewise diverges for `0 < s < r`, `r^2 - s^2 = 1`, and testing the half-line boundary condition (l. 1325) at `f(x) = X` forces `\lambda_0 = 0` and `k = 0`, contradicting `\lambda_0 = -k / (\beta_0 \Gamma(-p))` whenever `k ≠ 0` and `\beta_0 ≠ 0`.
  3. **Limiting case `2 + p + q = 0` (ll. 1333–1355)**: For `p = q = -1`, `0 < r`, `-r < s < r`, `r^2 - s^2 = 1`, the exponentials `e^{\delta_i x}` satisfy `y'' - 2s y' - y = 0` rather than `w_0'' - 2s w_0' + w_0 = 0` (l. 1335, nonzero residual `2 e^{\delta_i x}`), and setting `c = -1/(2r)` (l. 1355) yields `\int_{-\infty}^{+\infty} w_0(x)\,dx = -1 ≠ 1`.
- **Lean counterexamples**: [`caseVI1_delta_sign_erratum`](Papers/arxiv_2212_11949/CaseVITricomi.lean) and [`caseVI1Paper_divergent_erratum`](Papers/arxiv_2212_11949/CaseVITricomi.lean) (concrete witness at `r = 5/4, s = 3/4, p = q = -3/4`); [`caseVI1_dirac_Ioi_eq_zero_of_diff_eq`](Papers/arxiv_2212_11949/CaseVILimiting.lean), [`caseVI1_dirac_Ioi_ne_dualSeq_zero`](Papers/arxiv_2212_11949/CaseVILimiting.lean), [`caseVI1_paper_dirac_1pq_erratum`](Papers/arxiv_2212_11949/CaseVILimiting.lean) (`r = 5/4, s = 3/4, p = -1/2`); and [`caseVI1Exp_paper_erratum`](Papers/arxiv_2212_11949/CaseVILimiting.lean) (`r = 5/4, s = 3/4`).
- **Repaired formulations**: Using `\delta_1\delta_0 = -1` (`r^2 - s^2 = 1`, `0 < r`, `-r < s < r`) with exponentially damped kernels `e^{-sx}\mathscr{U}(rx; p, q)` and `e^{-sx}\mathscr{V}(rx; q, p)` and convergent Euler-hypergeometric arguments `(r \mp s)/(2r) \in (0, 1)`: [`caseVI1_isDOrthogonal`](Papers/arxiv_2212_11949/CaseVITricomi.lean) and [`caseVI1_rat_witness`](Papers/arxiv_2212_11949/CaseVITricomi.lean); full-line `1 + p + q = 0` weights [`caseVI1Log_isDOrthogonal`](Papers/arxiv_2212_11949/CaseVILimiting.lean) and [`caseVI1Log_rat_witness`](Papers/arxiv_2212_11949/CaseVILimiting.lean); and full-line `2 + p + q = 0` weights with `c = 1/(2r)` [`caseVI1Exp_isDOrthogonal`](Papers/arxiv_2212_11949/CaseVILimiting.lean) and [`caseVI1Exp_rat_witness`](Papers/arxiv_2212_11949/CaseVILimiting.lean).

---

### 7. Subcase VI.2: Sign Before the Incomplete Gamma Term in `w_1`

- **Source location**: `main.tex`, Proposition in Subcase VI.2 (ll. 1370–1376).
- **Discrepancy**: Equation `(4.80)` reads `w_1' - \nu w_1 = \nu w_0'`. Because `\frac{d}{dx}\bigl(e^{\nu x}\gamma(\alpha+1, (\nu+1)x)\bigr) = \nu e^{\nu x}\gamma(\alpha+1, (\nu+1)x) + (\nu+1)^{\alpha+1} x^\alpha e^{-x}`, the companion weight requires a `+` sign before the incomplete gamma term:
  $$w_1(x) = \nu w_0(x) + \frac{\nu^2 e^{\nu x}}{(\nu+1)^{\alpha+1}} \frac{\gamma(\alpha+1, (\nu+1)x)}{\Gamma(\alpha+1)}.$$
  The Proposition writes `-` instead of `+`, producing an ODE residual `(w_1' - \nu w_1 - \nu w_0')(x) = -2\nu^2 w_0(x) ≠ 0` on `(0, ∞)` and nonzero total integral `\int_0^{+\infty} w_1(x)\,dx = 2\nu ≠ 0` (violating `\langle u_1, 1 \rangle = 0`).
- **Lean counterexamples**: [`Papers.arxiv_2212_11949.laguerreVI2W1_bad_ode_erratum`](Papers/arxiv_2212_11949/LaguerreHermiteCases.lean) and [`Papers.arxiv_2212_11949.laguerreVI2W1_bad_integral_erratum`](Papers/arxiv_2212_11949/LaguerreHermiteCases.lean).
- **Repaired formulation**: [`laguerreVI2W1`](Papers/arxiv_2212_11949/LaguerreHermiteCases.lean) (with `+`), [`laguerreVI2_system3`](Papers/arxiv_2212_11949/LaguerreHermiteCases.lean), and [`laguerreVI2_isDOrthogonal`](Papers/arxiv_2212_11949/LaguerreHermiteCases.lean) for all `-1 < \nu < 0` and `\alpha ≥ 0`.

---

### 8. Remark 4.1(b): Real Domain `(-α², ∞)` for the Macdonald `K_{1/3}` Representation

- **Source location**: `main.tex`, Remark 4.1(b) (ll. 733–737), invoking equation `(2.4)` (ll. 230–234).
- **Discrepancy**: Equation `(2.4)` restricts `|\arg z| < 2\pi / 3` for `\mathrm{Ai}(z) = \frac{1}{\pi}\sqrt{z/3} K_{\pm 1/3}(\frac{2}{3} z^{3/2})`. Remark 4.1(b) writes `x \in \mathbb{R}` for `z = x + \alpha^2`, overlooking that for `x \le -\alpha^2` one has `|\arg(x + \alpha^2)| = \pi` (or `z = 0`), leaving the domain of the real modified Bessel function `K_{1/3}` (where `K_{1/3}(0)` diverges and `(-\alpha^2)^{3/2}` leaves `(0, \infty)`).
- **Lean counterexample**: [`Papers.arxiv_2212_11949.airyI1W0_besselK_domain_erratum`](Papers/arxiv_2212_11949/AiryCases.lean) proves for all `x ≤ -α²` that `¬ Real.BesselKIntegrable (1 / 3) (2 / 3 * (x + α²) ^ (3 / 2))` and the totalized real `K_{1/3}` expression vanishes, whereas `0 < airyI1W0 α (-α²)`.
- **Repaired formulation**: [`airyI1W0_eq_besselK`](Papers/arxiv_2212_11949/AiryCases.lean) on the sharp sector-compatible real domain `-α² < x`, complemented by [`airyI1W0_at_neg_sq`](Papers/arxiv_2212_11949/AiryCases.lean) at `x = -α²` and the Bessel `J_{±1/3}` representation [`airyI1W0_eq_besselJ_of_lt`](Papers/arxiv_2212_11949/AiryCases.lean) on `(-∞, -α²)`.
