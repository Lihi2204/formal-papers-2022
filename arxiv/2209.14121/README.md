# Triangle Probabilities in Anisotropic Poisson Line Tessellations (`arXiv:2209.14121v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nils Heerten, Julia Krecklenberg, and Christoph Thäle, *"The proportion of triangles in a class of anisotropic Poisson line tessellations"* (`arXiv:2209.14121v1`, submitted 2022-09-28; published in *Journal of Applied Probability*, 2023, DOI: `10.1017/jpr.2023.45`).

All definitions, intermediate calculations, theorems, and corollaries of the paper—together with machine-checked counterexamples for minor intermediate-formula discrepancies documented in `## Formalization Notes`—are formalized in `namespace Papers.arxiv_2209_14121` with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) and zero custom or external axioms.

## Formalization Notes

Formalization notes for Nils Heerten, Julia Krecklenberg, and Christoph Thäle, *"The proportion of triangles in a class of anisotropic Poisson line tessellations"* (`arXiv:2209.14121v1`, `Triangles_Final.tex`). All main results of the paper (`Theorem 1`, `Theorem 2`, `Corollary 3`, the table in Figure 3a, and Miles' isotropic theorem) hold as stated and are proved in full under standard Lean axioms; the items below concern minor typographical discrepancies in intermediate formulas and a cited four-direction formula. Each item is accompanied by a machine-checked counterexample in `Papers/arxiv_2209_14121/ErrataCounterexamples.lean`.

1. **Printed density of $G_{\mathrm{unif}}$ (`Triangles_Final.tex:663`)**
   - *Printed text*: describes $G_{\mathrm{unif}}$ on $[0, \pi)$ as having "constant density $\theta \mapsto \frac{\theta}{\pi}$".
   - *Clarification*: the uniform probability density on $[0, \pi)$ is the constant $\theta \mapsto \frac{1}{\pi}$ (which is used in the very next equation at `Triangles_Final.tex:665`); $\int_0^\pi (\theta/\pi)\,d\theta = \pi/2 \neq 1$.
   - *Formalization*: `Papers.arxiv_2209_14121.uniformDirectionalMeasure` uses density `1 / Real.pi`; `Papers.arxiv_2209_14121.uniform_density_linear_typo_not_prob` verifies $\int_0^\pi (\theta/\pi)\,d\theta = \pi/2 \neq 1$.

2. **Reversed inner integration limits in the isotropic representation (`Triangles_Final.tex:688`)**
   - *Printed display*: writes $\int_0^\pi \int_0^\infty \int_0^{\phi_1-\pi} \dots \, d\phi_2 \, dz_1 \, d\phi_1$ with lower limit $0$ and upper limit $\phi_1 - \pi < 0$.
   - *Clarification*: the intended orientation is $\int_{\phi_1-\pi}^0$, which appears directly in the subsequent displays at `Triangles_Final.tex:705, 709`.
   - *Formalization*: `Papers.arxiv_2209_14121.isotropicDoubleIntegral` integrates over `Ioo (ϕ₁ - Real.pi) 0`; `Papers.arxiv_2209_14121.isotropic_reversed_limits_ne` shows that integrating from `0` to `ϕ₁ - π` yields $-(2 - \pi^2/6) \neq p_3(G_{\mathrm{unif}})$.

3. **Third side length $z_3$ in the side-length equation (Section 3, `Triangles_Final.tex:696`)**
   - *Printed equation*: $z_3 = z_2 \cos\phi_1 - z_1 \frac{\sin\phi_1}{\sin\phi_2}\cos\phi_2$.
   - *Clarification*: horizontal closure $v_1 = v_3 + z_3 (\cos(\phi_0-\pi), \sin(\phi_0-\pi))$ at $\phi_0 = 0$ yields $z_3 = z_1 \cos\phi_1 - z_1 \frac{\sin\phi_1}{\sin\phi_2}\cos\phi_2$ (with $z_1\cos\phi_1$ rather than $z_2\cos\phi_1$), which is the formula actually summed in `Triangles_Final.tex:701` to obtain $z_1 + z_2 + z_3 = z_1 \frac{\sin\phi_2 - \sin\phi_1 - \sin(\phi_1-\phi_2)}{\sin\phi_2}$.
   - *Formalization*: `Papers.arxiv_2209_14121.sideLength₃` uses `z₁ * Real.cos ϕ₁` (`typicalTriangleClosure`, `sideLength_sum_eq`), while `Papers.arxiv_2209_14121.printedSideLength₃_fails_closure` refutes closure for the literal printed formula at $(z_1, \phi_1, \phi_2) = (1, \pi/3, -\pi/6)$.

4. **Sign, $\phi_2$-limit, and Case 2 weight in Section 4.1 (`Triangles_Final.tex:801, 811, 818, 830`)**
   - *Printed text*: (a) `Triangles_Final.tex:801` omits absolute value bars and writes $\sin(\phi_0 - \phi_1)$ instead of $\sin(\phi_1 - \phi_0)$ for $\phi_0 < \phi_1$; (b) `Triangles_Final.tex:811` writes the upper $\phi_2$-limit as $0$ rather than $\phi_0$ (whereas Case 2 at `Triangles_Final.tex:819` has $\phi_2 = 0 \in (\phi_1 - \pi, \phi_0)$); (c) `Triangles_Final.tex:818` lists the $\bmod\;\pi$ representative $\phi_2 = 2\pi/3$ instead of $-\pi/3$; and (d) `Triangles_Final.tex:830` prints the Case 2 weight as $p(1 - p - q)p$ rather than $q(1 - p - q)p = pq(1 - p - q)$ (which is used immediately in `Triangles_Final.tex:832`).
   - *Formalization*: `Papers.arxiv_2209_14121.triangleProbIntegral` (proved equal to the Palm typical-cell probability `Papers.arxiv_2209_14121.triangleProb` in `triangleProb_eq_integral`) uses `Real.sin (ϕ₁ - ϕ₀)` and integrates `ϕ₂` over `Ioo (ϕ₁ - Real.pi) ϕ₀`; `Papers.arxiv_2209_14121.printed_threeDir_jointDensity_neg` and `Papers.arxiv_2209_14121.printed_threeDir_case2_weight_ne` record the concrete sign and weight witnesses.

5. **Angle shift notation in the $\Phi_1$-marginal identity (`Triangles_Final.tex:870, 936`)**
   - *Printed equation*: `Triangles_Final.tex:870` writes $\frac{2k}{\cot(\pi/(2k))} \int_0^{\pi-\phi_1} \sin(\phi_1 - \phi_0)\,G_k(d\phi_0) = \frac{2\Sigma_k(\phi_1)}{\cot(\pi/(2k))}\sin(\phi_1)$ (and `Triangles_Final.tex:936` writes $n$ twice in place of $k$).
   - *Clarification*: the right-hand side corresponds to integrating with respect to the initial angle $\phi_0$ at fixed relative angle $\tilde\phi_1 = \phi_1 - \phi_0$ (where the sine factor $\sin(\tilde\phi_1)$ is constant in $\phi_0$), rather than holding the unshifted angle $\phi_1$ fixed inside $\sin(\phi_1 - \phi_0)$.
   - *Formalization*: `Papers.arxiv_2209_14121.triangleProb_equiDir` proves Theorem 2 directly by reindexing $(\phi_0, \phi_1, \phi_2)$ into $(i, m, j)$; `Papers.arxiv_2209_14121.printed_equiDir_marginal_ne` shows that the literal printed equality fails at $k = 3$, $\phi_1 = \pi/3$ (LHS $= 1$, RHS $= 2$).

6. **Integrand $f_k$ in Section 5 (`Triangles_Final.tex:991-996`)**
   - *Printed definition*: $f_k(\phi_0, \phi_1, \phi_2) := 4 k^2 \tan^2\frac{\pi}{2k} \, T(\phi_0, \phi_1, \phi_2) \, \mathbf{1}\{\phi_0 < \pi - \phi_1, \phi_1 < \phi_2\}$ with $T(\phi_0, \phi_1, \phi_2) = \frac{\sin(\phi_0-\phi_1)\sin\phi_1\sin\phi_2\sin(\phi_1-\phi_2)}{\sin\phi_1+\sin\phi_2+\sin(\phi_1-\phi_2)}$.
   - *Clarification*: matching the $p_3(G_k)$ representation (Section 4.2) upon integrating out $\phi_0$ and matching the isotropic double-integral representation (Section 3) in the weak limit requires omitting the spurious numerator factor $\sin(\phi_0 - \phi_1)$ and using $-\sin(\phi_1 - \phi_2) = \sin(\phi_2 - \phi_1)$ (positive for $0 < \phi_1 < \phi_2 < \pi$) in both numerator and denominator, together with $0 < \phi_1$ and $\phi_2 < \pi$.
   - *Formalization*: `Papers.arxiv_2209_14121.milesIntegrand` implements the corrected kernel `T(ϕ₁, ϕ₂) = sin ϕ₁ sin ϕ₂ (-sin(ϕ₁ - ϕ₂)) / (sin ϕ₁ + sin ϕ₂ - sin(ϕ₁ - ϕ₂))` on `{0 < ϕ₁, ϕ₂ < π, ϕ₀ < π - ϕ₁, ϕ₁ < ϕ₂}`; `Papers.arxiv_2209_14121.printed_milesIntegrand_k3_ne` verifies that integrating the literal printed $f_3$ against $G_3^{\otimes 3}$ gives $\sqrt{3}/6 \neq 2/9 = p_3(G_3)$.

7. **Quoted four-direction formula $p_3(G_4(p, q, r))$ (`Triangles_Final.tex:368-372`, citing Krecklenberg 2022)**
   - *Printed display*: prints a formula for $p_3(G_4(p, q, r))$ with an overall factor of $2p$ outside the sum of three terms ($3qr/\dots + 3\sqrt{2}\,q(1-p-q-r)/\dots + 2r\sqrt{2}(1-p-q-r)/\dots$).
   - *Clarification*: at symmetric weights $p = q = r = 1/4$ (`G_4`), this expression evaluates to $4(5\sqrt{2} - 7)$, matching `Papers.arxiv_2209_14121.triangleProb_fourDir_one_fourth`. For general asymmetric weights, however, the triangles formed exclusively from directions $\{\pi/4, \pi/2, 3\pi/4\}$ carry weight $qr(1-p-q-r)$ independent of $p$, so $p$ does not factor globally (for instance, the printed formula vanishes as $p \to 0^+$ even though triangles remain).
   - *Formalization*: `Papers.arxiv_2209_14121.printedFourDirFormula_ne` proves that `printedFourDirFormula (1/8) (1/4) (1/4) ≠ triangleProb (fourDirMeasure (1/8) (1/4) (1/4))`.

## Source & Attribution

- **Title**: *The proportion of triangles in a class of anisotropic Poisson line tessellations*
- **Author(s)**: Nils Heerten, Julia Krecklenberg, Christoph Thäle
- **Copyright**: Copyright © 2022 Nils Heerten, Julia Krecklenberg, Christoph Thäle (arXiv:2209.14121v1, 2022; *Journal of Applied Probability*, 2023; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.14121v1 (`arXiv:2209.14121v1`, submitted 2022-09-28); DOI: https://doi.org/10.1017/jpr.2023.45; *Journal of Applied Probability* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

- **Canonical carriers**: Planar geometry uses `EuclideanSpace ℝ (Fin 2)` from Mathlib; stationary Poisson line processes use `TauCeti.Probability.IsPoissonRandomMeasure` and `(lineIntensityMeasure γ G).poissonLaw`; weak convergence and the continuous mapping theorem in Section 5 use `MeasureTheory.ProbabilityMeasure` and `PaperLib.Probability.FunctionalLimit.ContinuousMapping`.
- **Palm typical-cell definition and George (1987) stochastic-construction equivalence**: `Papers.arxiv_2209_14121.triangleProb G` is defined directly via the Palm typical-cell distribution `P_Z` (`Eq. (6)` at `Triangles_Final.tex:322, 560-563`): full-dimensional closed tessellation cells of the stationary Poisson line process `(lineIntensityMeasure 1 G).poissonLaw` translated by their `(y, x)`-lexicographic minimum vertex `IsLexMin` over `[0, 1]²`, normalized by expected cell count (`palmTypicalCellProb` in `Tessellation.lean`). Using the deterministic cell–pair and triangle–triple bijections (`TessellationBijections.lean`, `TessellationTriBijections.lean`) and second- and third-order Campbell–Mecke evaluations (`TessellationMeasure.lean`, `TessellationTriMeasure.lean`), `triangleProb_eq_integral` proves `Eq. (6)` equals the triple integral `triangleProbIntegral G`, `palmTriangleProbWithIntensity_eq_triangleProb` proves `γ`-scale invariance directly on the Palm typical-cell definition, and `triangleProb_eq_zero_of_support_two` / `triangleProb_twoDir_eq_zero` prove `p_3(G) = 0` directly from the Palm definition. In `GeorgeTypicalCell.lean`, `georgeThinnedLines` and `georgeTypicalCell` construct George (1987)'s thinned-line random polygon `Δ ∩ ⋂_{L ∈ X''} L⁺` (`Eq. (7)` at `Triangles_Final.tex:656-659`), `georgeTypicalCell_isTriangle_iff` characterizes when it remains a triangle, and `georgeTriangleProb_eq_triangleProb` proves George (1987)'s equivalence `Eq. (7) = Eq. (6)`. All main formulas (`p_3(G) = 0`, `p_3(G_unif)`, `p_3(G_3(p, q))`, `p_3(G_k)`, `p_3(G_4(1/4, 1/4, 1/4))`) evaluate this single Palm typical-cell definition `triangleProb G`.
- **Cited four-direction formula (`G_4(p, q, r)`)**: As detailed in `## Formalization Notes` item 7, the inline formula for `p_3(G_4(p, q, r))` quoted from Krecklenberg (2022) (`Triangles_Final.tex:368-372`) agrees with `triangleProb` at equal weights `(1/4, 1/4, 1/4)` (`triangleProb_fourDir_one_fourth`) and differs for asymmetric weights (`printedFourDirFormula_ne`); no theorems in the paper depend on the asymmetric formula.

## Module Map

| File | Contents |
|:--- |:--- |
| [`LineProcess.lean`](Papers/arxiv_2209_14121/LineProcess.lean) | Planar lines `(θ, d)`, `NonDegenerateDirectionalMeasure`, `IsStationaryPoissonLineProcess`, intersection intensities `λ(θ)` and `λ`, fixed-line marked Poisson point process, and triangle two-side hitting Poisson law (Section 2.1) |
| [`Tessellation.lean`](Papers/arxiv_2209_14121/Tessellation.lean) | Planar tessellation cells `tessellationCells`, `(y, x)`-lexicographic minimum `IsLexMin`, `IsTriangle`, Palm typical-cell distribution `palmTypicalCellProb` (`Eq. (6)`), and `GoodLineConfig` general-position regularity |
| [`TessellationBijections.lean`](Papers/arxiv_2209_14121/TessellationBijections.lean) | Joint measurability of segment-hitting sets and the exact deterministic cell–pair bijection `GoodLineConfig.encard_cells_with_lexMin_eq` over `[0, 1]²` |
| [`TessellationTriBijections.lean`](Papers/arxiv_2209_14121/TessellationTriBijections.lean) | Exact deterministic triangle–triple bijection `GoodLineConfig.encard_triangles_with_lexMin_eq` identifying triangle cells with void-conditioned line triples |
| [`TessellationMeasure.lean`](Papers/arxiv_2209_14121/TessellationMeasure.lean) | Almost sure general position `ae_goodLineConfig`, unit-square `lineInter` area Jacobian, and Mecke evaluation `palmCellDenominator_eq` |
| [`TessellationTriMeasure.lean`](Papers/arxiv_2209_14121/TessellationTriMeasure.lean) | All-sides triangle hitting intensity, three-fold Slivnyak–Mecke evaluation, and `d₂ → z₁` integration `palmCellNumerator_triangle_eq_integral` |
| [`TypicalTriangle.lean`](Papers/arxiv_2209_14121/TypicalTriangle.lean) | Palm typical-cell triangle probability `triangleProb` (`Eq. (6)`), typical triangle geometry and closure, `lowerAngleBound`, `periodicDirectionalMeasure`, `triangleProb_eq_integral`, `γ`-scale invariance, and `p_3(G) = 0` for two-direction measures (Section 2.2) |
| [`GeorgeTypicalCell.lean`](Papers/arxiv_2209_14121/GeorgeTypicalCell.lean) | George (1987) thinned-line stochastic cell `georgeThinnedLines` / `georgeTypicalCell`, `georgeTypicalCell_isTriangle_iff`, and equivalence `georgeTriangleProb_eq_triangleProb` (`Eq. (7) = Eq. (6)`, Section 2.2) |
| [`Isotropic.lean`](Papers/arxiv_2209_14121/Isotropic.lean) | Uniform distribution `G_unif`, double-integral representation (Section 3), and Miles' theorem `p_3(G_unif) = 2 - π² / 6` (Section 3) |
| [`ThreeDirections.lean`](Papers/arxiv_2209_14121/ThreeDirections.lean) | Three-direction distribution `G_3(p, q)`, explicit probability formula, and unique global maximum `2 / 9` at `(1 / 3, 1 / 3)` (Theorem 1, Section 4.1) |
| [`EquiDirections.lean`](Papers/arxiv_2209_14121/EquiDirections.lean) | `k`-equispaced distribution `G_k`, Knapp sine sum, explicit formula for `p_3(G_k)` (Theorem 2, Section 4.2), and exact table values for `k = 3, 4, 5, 6` (Figure 3a) |
| [`Asymptotics.lean`](Papers/arxiv_2209_14121/Asymptotics.lean) | Prefactor asymptotics `(4/k) tan²(π/(2k)) = π² / k³ + O(k⁻⁵)` (`Eq. (15)`), Riemann-sum convergence, and Corollary 3 `lim_{k → ∞} p_3(G_k) = p_3(G_unif)` (Section 4.3) |
| [`WeakConvergence.lean`](Papers/arxiv_2209_14121/WeakConvergence.lean) | Weak convergence `G_k ⇒ G_unif`, product integral representation $f_k$, continuous-mapping convergence, and alternative derivation of Miles' theorem (Section 5) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2209_14121/ErrataCounterexamples.lean) | Counterexamples under standard Lean axioms for all intermediate source discrepancies logged in `## Formalization Notes` and exact evaluation of `G_4(1/4, 1/4, 1/4)` |

## Result Correspondence

| Paper reference | Lean declaration (`Papers.arxiv_2209_14121.*`) |
|:--- |:--- |
| Section 1 & Section 2.2, `Eq. (6)` (`Triangles_Final.tex:322, 560-563`) | `palmTypicalCellProb`, `triangleProb`, `ae_goodLineConfig`, `palmCellDenominator_eq`, `palmCellNumerator_triangle_eq_integral`, `triangleProb_eq_integral` |
| Section 2.2, George (1987) construction `Eq. (7)` & `Eq. (6) = Eq. (7)` (`Triangles_Final.tex:656-659`) | `georgeThinnedLines`, `georgeTypicalCell`, `georgeTypicalCell_isTriangle_iff`, `georgeTriangleProb`, `georgeTriangleProbWithIntensity_eq`, `georgeTriangleProb_eq_triangleProb` |
| Section 1, `γ`-scale invariance (`Triangles_Final.tex:320`) | `palmTriangleProbWithIntensity`, `palmTriangleProbWithIntensity_eq_triangleProb`, `triangleProbWithIntensity`, `triangleProbWithIntensity_eq_triangleProb`, `triangleProb_scale_invariant` |
| Section 1, `p_3(G) = 0` for 2-direction `G` (`Triangles_Final.tex:339`) | `triangleProb_eq_zero_of_support_two`, `triangleProb_twoDir_eq_zero` |
| Miles' isotropic formula (Section 1 / Section 3, Miles 1964) | `miles_triangleProb_uniform`, `triangleProb_uniform_eq_double_integral`, `isotropic_outer_integral_eval` |
| Theorem 1 (Section 1 / Section 4.1, three-direction distribution $G_3(p, q)$) | `triangleProb_threeDir`, `triangleProb_threeDir_one_third`, `triangleProb_threeDir_le_two_ninths`, `triangleProb_threeDir_eq_two_ninths_iff` |
| Theorem 2 (Section 1 / Section 4.2, $k$ equispaced directions) | `triangleProb_equiDir`, `sum_sin_equiDir` |
| Table in Figure 3a (`k = 3, 4, 5, 6`) | `triangleProb_equiDir_three`, `triangleProb_equiDir_four`, `triangleProb_equiDir_five`, `triangleProb_equiDir_six` |
| Corollary 3 (Section 1) & Section 4.3 (`Eq. (15)`, `Eq. (16)`) | `isBigO_four_div_mul_tan_sq`, `tendsto_four_div_mul_tan_sq`, `tendsto_triangleProb_equiDir_integral`, `tendsto_triangleProb_equiDir` |
| Section 2.1 (intersection intensity $\lambda(\theta)$, joint density, and total intensity $\lambda$) | `directionalIntensity_pos`, `jointIntersectionIntensity_pos`, `setIntegral_jointAngleDensity`, `isPoissonRandomMeasure_fixedLineIntersection_marked`, `isPoissonRandomMeasure_fixedLineIntersection`, `hasLaw_triangleTwoSideHittingCount`, `measureReal_zero_triangleTwoSideHitting` |
| Section 2.2 (typical-cell edge-length equations $z_2, z_3, \phi_3$ and void formula) | `typicalTriangleClosure`, `typicalTriangleClosure_general`, `typicalCellFromTriangle_eq_self`, `measureReal_zero_typicalTriangleVoid`, `setIntegral_periodicDirectionalMeasure_abs_sin` |
| Section 5 (alternative proof of Miles' result) | `tendsto_equiDirProbMeasure`, `triangleProb_equiDir_eq_prod_integral`, `tendsto_integral_milesIntegrand`, `pi_sq_mul_integral_milesIntegrand_eq_double_integral`, `tendsto_triangleProb_equiDir_via_weak_convergence`, `miles_triangleProb_uniform_via_weak_convergence` |
| Source discrepancies & `G_4(p, q, r)` | `uniform_density_linear_typo_not_prob`, `isotropic_reversed_limits_ne`, `printedSideLength₃_fails_closure`, `printed_threeDir_jointDensity_neg`, `printed_threeDir_case2_weight_ne`, `printed_equiDir_marginal_ne`, `printed_milesIntegrand_k3_ne`, `triangleProb_fourDir_one_fourth`, `printedFourDirFormula_ne` |
