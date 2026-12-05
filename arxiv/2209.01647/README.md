# Supersymmetry and Convection–Diffusion–Reaction Equations (`arXiv:2209.01647v1`)

Lean 4 formalization of Choon-Lin Ho, *Supersymmetry and Convection–Diffusion–Reaction equations*
(`arXiv:2209.01647v1`).

## Formalization Notes

Notes on typographical and sign discrepancies identified in `main.tex`
(`arXiv:2209.01647v1`, Choon-Lin Ho, *Supersymmetry and Convection-Diffusion-Reaction equations*).

1. **Section 2.2, Case B shape-invariance substitution (`main.tex`, line 271)**:
   - **Printed statement**: When substituting the shape-invariance relation (Eq. (14)) into the
     Case B generalized Riccati equation (Eq. (25)), line 271 prints
     $W_0'(x; a_{n-1}(t))^2 - W_0''(x; a_{n-1}(t)) + \dot{W}_0(x; a_n(t)) + R(a_n(t))$
     with index $a_{n-1}(t)$, whereas Eq. (14) and the subsequent Case B formulas on lines
     276, 280, and 286 require $a_{n+1}(t)$.
   - **Counterexample**: `Papers.arxiv_2209_01647.erratum_caseB_shapeInvariance_counterexample`
     (`Papers/arxiv_2209_01647/WitnessesAndErrata.lean`) shows that for the radial oscillator
     prepotential $W(x; a, t) = x^2/2 - a \ln x + t$ with $a_n(t) = n + 1$ and $R(a) = 4$,
     shape invariance holds at $n = 1, x = 1, t = 1$, yet the literal $a_{n-1}$ expression on the
     right-hand side evaluates to $3 \neq 5$.
   - **Formalization**: `caseBHierarchyPrepotential_isCaseBRiccatiPairOn` and
     `caseBHierarchySol_isCDRSolOn` (`Papers/arxiv_2209_01647/CasesAB.lean`) use the corrected
     $a_{n+1}(t)$ and $a_{n+k}(t)$ shifts.

2. **Section 2.3, Case C worked example partner parameters (`main.tex`, lines 353–356)**:
   - **Printed statement**: Line 353 prints $\omega_1 = a x + a x^2 - \ln(t+C)/2$ and line 354
     prints $S_1 = \ln(t+C)/2 - a t^2$, while also asserting $\omega_1 = W_1 - S_1$ with
     $W_1 = a x$ and $r_1(x, t) = -\dot{S}_1 = -1/(2(t+C)) + a^2$ (line 356).
   - **Counterexample**: `Papers.arxiv_2209_01647.erratum_caseC_example_params_counterexample`
     (`Papers/arxiv_2209_01647/WitnessesAndErrata.lean`) verifies at $a = 1, C = 0, x = 1, t = 2$
     that the literal expressions $\omega_{1,\mathrm{lit}}(x, t) = x + x^2 - \ln t / 2$ and
     $S_{1,\mathrm{lit}}(x, t) = \ln t / 2 - t^2$ violate $W_1 - S_1 = \omega_1$, violate
     $-\partial_t S_1 = -1/(2(t+C)) + a^2$, and fail to yield the Darboux partner Fokker–Planck
     potential $1/(2(t+C))$.
   - **Formalization**: `caseC_ex_omega1` ($\omega_1 = a x + a^2 t - \ln(t+C)/2$) and
     `caseC_ex_S1` ($S_1 = \ln(t+C)/2 - a^2 t$) in `Papers/arxiv_2209_01647/ExamplesCaseC.lean`
     formalize the consistent parameters (`caseC_ex_omega1_eq_sub`, `caseC_ex_aux_darboux`,
     `caseC_ex_reaction1_eq`).

3. **Section 2.3, Case C worked example partner solution sign (`main.tex`, line 360, Eq. (43))**:
   - **Printed statement**: Applying Eq. (36), i.e., $e^{-W_1}(\partial_x - \omega_1')(e^{W_0} P_0)$,
     to $W_0 = 0$, $W_1 = ax$, $\omega_1' = a$, and Eq. (41) evaluates to
     $-(x + 2 a t)/(4\sqrt{\pi(t+C)} t^{3/2}) \exp(-(x^2 + 4 a x t)/(4t))$, whereas Eq. (43)
     omits the overall factor of $-1$.
   - **Counterexample**: `Papers.arxiv_2209_01647.erratum_caseC_partner_sign_counterexample`
     witnesses the sign discrepancy at $a = 0, C = 1, x = 1, t = 1$, and `caseC_ex_partner_eq_neg`
     establishes the exact $-1$ relation everywhere on $\mathbb{R} \times (\max(0, -C), \infty)$.
     Because the CDR equation is linear and homogeneous, Eq. (43) itself remains a valid solution
     (`caseC_ex_P1_isCDRSolOn`).

4. **Section 3, Similarity Schrödinger reduction (`main.tex`, lines 398 and 401, Eq. (49))**:
   - **Printed statement**: Setting $\sigma(z) = 1$, $\tau(z) = \alpha z$, and
     $\rho(z) = -\Phi(z) y(z)$ in Eq. (48), lines 398 and 401 print
     $-y'' + (\Phi + \mu + \sigma) y = 0$ and $V - E \equiv \Phi + \mu + \sigma$, using $\sigma$
     in place of $\alpha$ (whereas line 419 uses $\alpha$).
   - **Counterexample**: `Papers.arxiv_2209_01647.erratum_similarity_ode_sigma_counterexample`
     (`Papers/arxiv_2209_01647/WitnessesAndErrata.lean`) shows at $\alpha = 2, \mu = 0,
     \sigma \equiv 1, \Phi \equiv -2, y \equiv 1$ that `IsSimilarityODESolAt` holds while the
     printed expression evaluates to $-1 \neq 0$.
   - **Formalization**: `isSimilarityODESolAt_schrodinger_iff`,
     `isSimilarityODESolAt_iff_odeSchrodinger`, and `similarityDarbouxPartner_isGeneralCDRSolAt`
     (`Papers/arxiv_2209_01647/CaseCAndSimilarity.lean`) formalize the corrected identity with
     $\Phi + \mu + \alpha$.

### Minor Notation Notes

- In Section 2.1 (`main.tex`, line 222), $D^{(1)} = -\gamma(t)x$ denotes the drift/convection
  coefficient $C(x, t) = -2 W_0'(x, t)$ (`ho_prepotentialConvection_eq`).
- In Section 2.2 (`main.tex`, line 293), "will be be discussed here" is an editorial slip for
  "will not be discussed here".
- In Section 3 (`main.tex`, line 410, Eq. (51)), $\partial_x$ denotes differentiation
  $\partial_z$ with respect to the similarity variable $z$.

## Source & Attribution

- **Title**: *Supersymmetry and Convection-Diffusion-Reaction equations*
- **Author(s)**: Choon-Lin Ho
- **Copyright**: Copyright © 2022 Choon-Lin Ho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.01647 (`arXiv:2209.01647v1`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, transformations, hierarchies, worked examples, and formalization notes counterexamples in the
compiled manuscript `main.tex` (`arXiv:2209.01647v1`) are
formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero extra axioms.

Three typographical discrepancies in `arXiv:2209.01647v1` (affecting the Case B shape-invariance
shift index, the Case C example partner parameters, and the similarity Schrödinger reduction term)
plus one sign-convention discrepancy in the Case C example partner formula are amended in the
formalization and documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

### Supporting Library Extension
- `PaperLib.Analysis.PDE.TimeDependentDarboux`
  (`PaperLib/Analysis/PDE/TimeDependentDarboux.lean`): `(1+1)`-dimensional partial derivative
  calculus (`PDE.spaceDeriv`, `PDE.spaceSecondDeriv`, `PDE.spaceThirdDeriv`, `PDE.timeDeriv`),
  mixed-partial Schwarz commutation, and the time-dependent Darboux (Matveev–Salle) theorem for the
  imaginary-time Schrödinger equation (`PDE.timeDepDarbouxTransform_isImaginaryTimeSchrodingerAt`,
  `PDE.timeDepDarbouxTransform_isImaginaryTimeSchrodingerOn`) with positive and sharpness witnesses.

### Paper Formalization (`Papers.arxiv_2209_01647`)
- `Papers.arxiv_2209_01647.Basic` (`Papers/arxiv_2209_01647/Basic.lean`):
  General CDR (`IsGeneralCDRSolAt` / `IsGeneralCDRSolOn`), unit-diffusion linear CDR
  (`IsCDRSolAt` / `IsCDRSolOn`), and Fokker–Planck (`IsFPESolAt` / `IsFPESolOn`) predicates;
  exponential prepotential ansatz equivalence (`isCDRSolAt_exp_neg_mul_iff`,
  `isImaginaryTimeSchrodingerAt_exp_mul_iff`); general time-dependent Darboux partner CDR theorem
  (`darbouxPartnerCDR_isCDRSolOn`); and Section 4 phase transformation for `x`-independent reactions
  (`isCDRSolAt_exp_mul_iff_isFPESolAt`, `isCDRSolOn_exp_integral_iff_isFPESolOn`).
- `Papers.arxiv_2209_01647.CasesAB` (`Papers/arxiv_2209_01647/CasesAB.lean`):
  Section 2.1 Case A (`r = -2 ∂_x^2 W`) and Section 2.2 Case B (`r = -2 ∂_t W`) Riccati pairs,
  Darboux partner theorems (`caseADarbouxPartner_isCDRSolOn`, `caseBDarbouxPartner_isCDRSolOn`),
  shape invariance (`IsShapeInvariantAt` / `IsShapeInvariantOn`), and iterated SUSY hierarchies
  (`caseAHierarchySol_isCDRSolOn`, `caseBHierarchySol_isCDRSolOn`).
- `Papers.arxiv_2209_01647.CaseCAndSimilarity`
  (`Papers/arxiv_2209_01647/CaseCAndSimilarity.lean`):
  Section 2.3 Case C FPE-to-CDR transformation (`isFPESolAt_exp_mul_iff_isCDRSolAt_caseC`,
  `caseCDarbouxPartner_isCDRSolAt_of_fpe`, `caseCDarbouxPartner_isCDRSolOn_of_darboux`) and
  Section 3 similarity reduction (`similarityVar_scale`, `isGeneralCDRSolAt_similarityProfile_iff`,
  `isSimilarityODESolAt_schrodinger_iff`, `isSimilarityODESolAt_iff_odeSchrodinger`,
  `similarityDarbouxPartner_isGeneralCDRSolAt`).
- `Papers.arxiv_2209_01647.ExamplesCaseA` (`Papers/arxiv_2209_01647/ExamplesCaseA.lean`):
  Section 2.1 harmonic oscillator example (`caseA_ho_P0`, `caseA_ho_P1`, `caseA_ho_P2`,
  `caseA_ho_hierarchy_isCDRSolOn`).
- `Papers.arxiv_2209_01647.ExamplesCaseC` (`Papers/arxiv_2209_01647/ExamplesCaseC.lean`):
  Section 2.3 Case C example (`caseC_ex_PF0_isFPESolOn`, `caseC_ex_P0_isCDRSolOn`,
  `caseC_ex_aux_darboux`, `caseC_ex_P1_isCDRSolOn`).
- `Papers.arxiv_2209_01647.WitnessesAndErrata`
  (`Papers/arxiv_2209_01647/WitnessesAndErrata.lean`):
  Section 2.2 radial oscillator witness (`rad_isShapeInvariantOn`, `rad_hierarchy_one_isCDRSolOn`),
  Section 3 Pöschl–Teller similarity witness (`similarity_poschlTeller_partner_sol`), and four
  compiling formalization notes counterexamples.
- `Papers.arxiv_2209_01647` (`Papers/arxiv_2209_01647.lean`): umbrella export.

## Verification

Verified on `leanprover/lean4:v4.36.0` via:
- `lake build PaperLib.Analysis.PDE.TimeDependentDarboux`
- `lake exe runLinter --no-build PaperLib.Analysis.PDE.TimeDependentDarboux`
- `lake exe module-system Papers.arxiv_2209_01647 PaperLib.Analysis.PDE.TimeDependentDarboux`
- `lake exe axioms --module Papers.arxiv_2209_01647` and `PaperLib.Analysis.PDE.TimeDependentDarboux`
