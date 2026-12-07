# Surfaces of Coordinate Finite Type in the Lorentz–Minkowski 3-Space (`arXiv:2208.12578v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hassan Al-Zoubi, Alev Kelleci, and Tareq Hamadneh, *Surfaces of coordinate finite type in the Lorentz-Minkowski 3-space* (`arXiv:2208.12578v1`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`.

## Source & Attribution

- **Title**: *Surfaces of coordinate finite type in the Lorentz-Minkowski 3-space*
- **Author(s)**: Hassan Al-Zoubi, Alev Kelleci, Tareq Hamadneh
- **Copyright**: Copyright © 2022 Hassan Al-Zoubi, Alev Kelleci, Tareq Hamadneh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.12578 (`arXiv:2208.12578v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Formalized scope**: Every compiled mathematical definition, fundamental form, coordinate Beltrami–Laplace computation (`Δ^{III}`), case-by-case ODE reduction (`Cases I–V`), minimal surface profile integration, quadric characterization, and global classification theorem in `main.tex` (`arXiv:2208.12578v1`), strictly up to `\end{document}` and excluding commented-out text.
- **Canonical ambient geometry**: Parametrizations, moving frames, fundamental forms (`firstFundForm`, `secondFundForm`, `thirdFundForm`), curvatures (`gaussCurv`, `meanCurv`), quadrics (`pseudoSphere`, `pseudoHyperbolicSphere`), and `thirdFundLaplacianVec` are defined on canonical shared carriers from `PaperLib.Geometry.PseudoRiemannian.{MovingFrame,MinkowskiSpace,ParametricHypersurface,ThirdFundamentalForm}`.
- **Regularity & domain conventions**: Profile curves `f, g` (and `k` for `(4.43)`) are formalized as $C^3$ (`ContDiffOn ℝ 3`) on an open interval `(a, b)` with `θ` ranging over a nonempty open interval `J`, subject to pointwise non-parabolicity (`IsNonParabolicOn`, non-degenerate induced metric, unit normal, and $K \neq 0$). Rather than invoking an external theorem for congruence of minimal surfaces of revolution, the formalization directly integrates the minimal ODE in every Type (`TypeI`, `TypeIB`, `TypeII`, `TypeIII`, `TypeIIIGen`) to prove membership in the canonical catenoid (`IsCatenoidFirstKind`–`IsCatenoidFifthKind`) and Enneper (`IsEnneperSecondKind`, `IsEnneperThirdKind`) families.
- **Causal branches & statement discrepancies**: As detailed in `## Formalization Notes` below, the formalization reconciles the source's ambient signature switch (`ds² = -dx² + dy² + dz²` vs `dx² + dy² - dz²`) via `swapCoordEquiv`, covers the companion Type IB parametrization (`main.tex:141`) in full alongside Types I, II, and III, and repairs the causal-branch exclusions in Type II (`f'² - g'² = ±1`) and Type III (`k' > 0` vs `k' < 0`, `g'² - f'² ≠ 0`) with explicit compiling disproofs and counterexamples (`Counterexamples.lean`).

## Formalization Notes

1. **Ambient metric signature convention (`main.tex:83` vs `133–152, 195–724` vs `1891–2084`, `arXiv:2208.12578v1`)**:
   Section 1 (`main.tex:83`) defines Lorentz–Minkowski 3-space $E^3_1$ with metric $ds^2 = -dx^2 + dy^2 + dz^2$, whereas Section 2 (`main.tex:133–152`) and the Type I and Type II calculations in Section 3 (`main.tex:195–724`) compute with $ds^2 = dx^2 + dy^2 - dz^2$ (for example, $G = -f^2$ in `(3.2)` for `(2.1)` and $G = +f^2$ in `(3.60)` for `(2.2)`). Section 3 Type III (`main.tex:1891, 1904`, eq. `(4.43)`) permutes the first and third coordinates relative to `(2.3)` (`main.tex:150`) and computes in $ds^2 = -dx^2 + dy^2 + dz^2$, yielding $E = 4k'(s)$. Both signatures are retained explicitly as `Papers.arxiv_2208_12578.lorentzPPMSign` and `Papers.arxiv_2208_12578.lorentzMPPSign` (`Defs.lean`), intertwined by the linear Lorentz isometry `Papers.arxiv_2208_12578.swapCoordEquiv`, with uniform quadric transfers `swapCoordEquiv_isOnPseudosphere_iff` / `swapCoordEquiv_isOnHyperbolicSpace_iff` and unified embedding `SurfaceOfRevolution.ambientParam` (`Classification.lean`).

2. **Type II Case II `S²₁(0, c)` branch mismatch (`main.tex:486, 578–580, 718–724`, `arXiv:2208.12578v1`)**:
   Eq. `(3.59)` (`main.tex:486`) restricts the Type II surface `(2.2)` to the spacelike profile branch $f'(s)^2 - g'(s)^2 = +1$. On this branch, Case II (`main.tex:569–580`) derives $ff' - gg' = 0$ and claims $g^2 - f^2 = \pm c^2$, concluding that $M^2$ may lie on either $S^2_1(0, c)$ or $H^2(0, c)$; Theorem 2 (`main.tex:718–724`) retains both quadrics while only writing the proof for $+1$. Since $ff' = gg'$ and $f'^2 - g'^2 = 1$ imply $(g^2 - f^2) f'^2 = g^2 \ge 0$ (with $f'^2 = 1 + g'^2 \ge 1 > 0$), $S^2_1(0, c)$ cannot occur on $f'^2 - g'^2 = +1$ (proved under all standing hypotheses in `Papers.arxiv_2208_12578.typeIIPlus_no_pseudosphere`, witnessed by `Papers.arxiv_2208_12578.typeIIPlus_pseudosphere_counterexample`); instead $S^2_1(0, c)$ arises on the complementary timelike profile branch $f'^2 - g'^2 = -1$ (where `Papers.arxiv_2208_12578.typeIIMinus_no_hyperbolic` excludes $H^2(0, c)$). Theorem 2 is proved in full across both signs $f'^2 - g'^2 = \pm 1$ in `Papers.arxiv_2208_12578.typeII_coordFiniteTypeIII_iff`.

3. **Type III spacelike `S²₁(0, c)` branch mismatch (`main.tex:1916, 2062, 2077–2084`, `arXiv:2208.12578v1`)**:
   In Section 3 Type III, `main.tex:1916` assumes the surface `(4.43)` is spacelike ($k'(s) > 0$), yet Case II (`main.tex:2062`) gives $k(s) = \pm c^2/(4s)$ and lists both $S^2_1(0, c)$ ($k = +c^2/(4s)$) and $H^2(0, c)$ ($k = -c^2/(4s)$). For $k(s) = +c^2/(4s)$ ($c \neq 0$), $k'(s) = -c^2/(4s^2) < 0$, which lies on the timelike branch ($E = 4k'(s) < 0$). Under $k' > 0$ (or $0 < g'^2 - f'^2$), only minimal surfaces and $H^2(0, c)$ occur (disproved for $S^2_1(0, c)$ in `Papers.arxiv_2208_12578.typeIII_pos_no_pseudosphere` and `Papers.arxiv_2208_12578.typeIIIGen_spacelike_no_pseudosphere`, witnessed by `Papers.arxiv_2208_12578.typeIII_spacelike_no_pseudosphere_counterexample` and `Papers.arxiv_2208_12578.typeIIIGen_spacelike_no_pseudosphere_counterexample`); $S^2_1(0, c)$ arises on the timelike branch $k' < 0$ (where `Papers.arxiv_2208_12578.typeIIIGen_timelike_no_hyperbolic` excludes $H^2(0, c)$). Theorem 3 is proved in full across both causal branches in `Papers.arxiv_2208_12578.typeIII_coordFiniteTypeIII_iff` and `Papers.arxiv_2208_12578.typeIIIGen_coordFiniteTypeIII_iff`.

4. **Type III eq. `(4.46)` sign and Case I `a < 0` branch (`main.tex:2043, 2055, 2058, 2092`, `arXiv:2208.12578v1`)**:
   Combining `(4.190)` and `(4.220)` yields $(a_{33} + 2) k' s - 2 a_{12} s - \frac{4k'^2}{k''} - a_{33} k = 0$ (with $-2 a_{12} s$ rather than $+2 a_{12} s$ printed in `(4.46)` at `main.tex:2043`; also `main.tex:2058` cites `(3.88)` where `(4.18)` and `(4.45)`–`(4.46)` are meant), proved in `Papers.arxiv_2208_12578.typeIII_matrix_reduce`. In Case I (`main.tex:2055`), the text prints $k = a s^3 + b$ with $a > 0$ only (Enneper's surface of the 2nd kind), whereas the Classification Theorem (`main.tex:2092`) also includes the timelike minimal branch $a < 0$ (Enneper's surface of the 3rd kind), witnessed by `Papers.arxiv_2208_12578.typeIII_enneper_third_kind_counterexample` ($k(s) = -s^3$) and classified in full in `Papers.arxiv_2208_12578.typeIII_minimal_enneper_branches` and `Papers.arxiv_2208_12578.typeIIIGen_minimal_enneper_branches`.

5. **Type II Cases III & V algebraic typos and notational conventions (`main.tex:75, 603, 679–714, 2082, 2094`, `arXiv:2208.12578v1`)**:
   In Type II Case III (`main.tex:603`), `(3.83)` prints $f(1 - \lambda \sin^2 \varphi) = 0$ in place of $f(1 + \lambda \sinh^2 \varphi) = 0$; in Case V (`main.tex:679, 684, 688, 703, 713–714`), several display formulas interchange $\cos$ and $\cosh$ or reverse signs in `(3.99)` and `(3.104)`. The corrected elimination polynomial $\lambda(\lambda-\mu)^2 \cosh^6\varphi + (\lambda-\mu)(-\lambda^2+\lambda\mu+5\lambda+\mu+2)\cosh^4\varphi + (-2\lambda^2+6\lambda\mu+2\lambda+6\mu)\cosh^2\varphi = 0$ still forces a contradiction, proved in `Papers.arxiv_2208_12578.typeIIPlus_casesIII_V_false`. Finally, the Abstract (`main.tex:75`) writes "second fundamental form $III$" where the third fundamental form $III$ is meant, and `main.tex:2082, 2094` denote the Riemannian hyperbolic space $H^2(0, c)$ ($x^2 + y^2 - z^2 = -c^2$) by $\mathbb{H}^2_1(0, c)$.

## Module Map

### Umbrella Module

- `Papers/arxiv_2208_12578.lean` — exports all paper modules under `Papers.arxiv_2208_12578`.

### Shared Geometry & Parametrizations (`Papers/arxiv_2208_12578/`)

- `Defs.lean` — Lorentz–Minkowski signatures (`lorentzPPMSign`, `lorentzMPPSign`), linear Lorentz isometry `swapCoordEquiv`, `SatisfiesMatrixLaplaceIII`, `IsCoordFiniteTypeIII`, `IsNonParabolicOn`, quadric predicates (`IsOnPseudosphere`, `IsOnHyperbolicSpace`), parametrizations and unit normals for Types I, IB, II, `(4.43)` Type III, and general `(2.3)` Type III, canonical catenoid/Enneper sets, and real-analytic trigonometric/hyperbolic/polynomial lemmas.

### Type I & Companion Type IB (`main.tex:136–142, 195–478`)

- `TypeIForms.lean` — first, second, and third fundamental forms, Gaussian/mean curvatures, `typeIR`, and `Δ^{III} x` (`(3.1)`–`(3.14)`).
- `TypeICases.lean` — diagonal matrix reduction `A = diag(λ, μ, λ)` and Cases I–V elimination (`(3.15)`–`(3.57)`).
- `TypeI.lean` — converse directions, Theorem 1 (`typeI_coordFiniteTypeIII_iff`), and minimal integration to `IsCatenoidFifthKind` (`typeI_minimal_isCatenoidFifthKind`).
- `TypeIBSymm.lean` — ambient reflections (`reflXZEquiv`, `negYEquiv`), sign-reduction invariance, branch connectedness (`g'² - f'² = ±1`), and shared Type IB forms.
- `TypeIBForms.lean` — fundamental forms, curvatures, and `Δ^{III} x` on `IB+` (`g'² - f'² = +1`) and `IB-` (`g'² - f'² = -1`).
- `TypeIBPlusCases.lean`, `TypeIBPlus.lean` — Cases I–V, `typeIBPlus_coordFiniteTypeIII_iff_anySign`, and minimal integration to `IsCatenoidSecondKind`.
- `TypeIBMinusCases.lean`, `TypeIBMinus.lean` — Cases I–V, `typeIBMinus_coordFiniteTypeIII_iff_anySign`, and minimal integration to `IsCatenoidFourthKind`.
- `TypeIB.lean` — unified arbitrary-sign Type IB classification (`typeIB_coordFiniteTypeIII_iff`, `typeIB_minimal_catenoid`) and quadric branch exclusions.

### Type II (`main.tex:144–146, 479–724`)

- `TypeIIForms.lean` — fundamental forms, curvatures, and `Δ^{III} x` on both causal branches `f'² - g'² = ±1` (`(3.58)`–`(3.69)`).
- `TypeIIPlus.lean` — Cases I–V on `f'² - g'² = +1`, hyperbolic characterization, disproof `typeIIPlus_no_pseudosphere`, and integration to `IsCatenoidFirstKind`.
- `TypeIIMinus.lean` — Cases I–V on `f'² - g'² = -1`, pseudosphere characterization, hyperbolic exclusion `typeIIMinus_no_hyperbolic`, and integration to `IsCatenoidThirdKind`.
- `TypeII.lean` — reflections (`reflXYEquiv`, `negZEquiv`), arbitrary-sign classification on each branch (`typeIIPlus_coordFiniteTypeIII_iff_anySign`, `typeIIMinus_coordFiniteTypeIII_iff_anySign`), unified Theorem 2 (`typeII_coordFiniteTypeIII_iff`), and `typeII_minimal_catenoid`.

### Type III `(4.43)` and General Type III `(2.3)` (`main.tex:148–152, 1889–2096`)

- `TypeIIIForms.lean` — fundamental forms, curvatures, and `Δ^{III} x` for `(4.43)` under `lorentzMPPSign` across both `k' > 0` and `k' < 0` (`(4.3)`–`(4.8)`).
- `TypeIIICases.lean` — matrix reduction, corrected `(4.46)` (`typeIII_matrix_reduce`), Cases I–V, disproof `typeIII_pos_no_pseudosphere`, and Case II quadrics (`typeIII_caseII_quadric`).
- `TypeIII.lean` — Theorem 3 (`typeIII_coordFiniteTypeIII_iff`) for `(4.43)` across both causal branches and minimal cubic integration (`typeIII_minimal_profile`).
- `TypeIIINormal.lean` — first fundamental form, continuous unit normal characterization, and `C³` inverse-function reparametrization `(u, v, k)` bridging `(2.3)` to `(4.43)` under `swapCoordEquiv`.
- `TypeIIIGenTransfer.lean` — chain-rule and `swapCoordEquiv` transfer of `I`, `II`, `III`, curvatures, `Δ^{III} x`, quadrics, and `SatisfiesMatrixLaplaceIII` from `(2.3)` to `(4.43)`.
- `TypeIIIGen.lean` — global classification on `(a, b)` for `(2.3)` (`typeIIIGen_coordFiniteTypeIII_iff`, `typeIIIGen_coordFiniteTypeIII_iff_normal`), branch exclusions (`typeIIIGen_spacelike_no_pseudosphere`, `typeIIIGen_timelike_no_hyperbolic`), and minimal Enneper 2nd/3rd-kind classification (`typeIIIGen_minimal_enneper`).

### Classification, Witnesses, and Counterexamples

- `Classification.lean` — coordinate-swap quadric transfers, branch geometric corollaries, unified inductive carrier `SurfaceOfRevolution`, and the Classification Theorem (`classification_coordFiniteTypeIII`).
- `Counterexamples.lean` — explicit compiling disproofs on genuine surfaces of revolution for Type II Case II `S²₁(0, c)`, Type III `(4.43)` and `(2.3)` spacelike `S²₁(0, c)`, and Type III minimal 3rd-kind Enneper (`k(s) = -s³`).
- `WitnessesCatenoids.lean` — joint non-vacuity witnesses (`S.IsValid`, `IsCoordFiniteTypeIII`, and target surface) for catenoids of kinds 1 through 5.
- `WitnessesEnneperQuadrics.lean` — joint non-vacuity witnesses for Enneper surfaces of kinds 2 and 3, `S²₁(0, 1)`, and `H²(0, 1)`.

### Upstream Geometric Carriers (`PaperLib`)

- `PaperLib.Geometry.PseudoRiemannian.MovingFrame` — `signedInner`, `IsCausalSignVec`
- `PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace` — `pseudoSphere`, `pseudoHyperbolicSphere`
- `PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface` — `firstFundForm`, `secondFundForm`, `shapeOp`, `gaussCurv`, `meanCurv`, `IsNonDegenerateAt`, `IsUnitNormalAt`, `IsMinimalHypersurfaceOn`
- `PaperLib.Geometry.PseudoRiemannian.ThirdFundamentalForm` — `thirdFundForm`, `coordBeltramiLaplacian`, `thirdFundLaplacian`, `thirdFundLaplacianVec`
