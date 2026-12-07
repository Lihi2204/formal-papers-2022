# Nonlocal Mean Curvature with Integrable Kernel (`arXiv:2212.01530`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Animesh Biswas, Mikil Foss, and Petronela Radu**,
*Nonlocal Mean Curvature with Integrable Kernel* (`arXiv:2212.01530`).

All theorems, lemmas, remarks, non-vacuity witnesses, and formalization notes counterexamples are formalized
with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2212_01530` and re-exported by
`Papers/arxiv-2212.01530.lean`.

## Formalization Notes

Source file: `Nonlocal_MeanCurvature_Arxiv_withReference.tex`
(*Nonlocal Mean Curvature with Integrable Kernel*, Animesh Biswas, Mikil Foss, Petronela Radu,
`arXiv:2212.01530`).

Four minor statement discrepancies were identified in the compiled LaTeX source. Each is verified by
a formal counterexample under standard Lean axioms in `Papers/arxiv-2212.01530/Errata.lean` and
repaired cleanly in the formalized lemmas and theorems so that all downstream results in Sections
1–5 hold in full.

---

### 1. Hölder exponent formula $\beta = \min\{\alpha - 1, 0\} \ge 0$

- **Source locations**:
  - Theorem 1.1 (`thm:c2beta_bdd`, `Nonlocal_MeanCurvature_Arxiv_withReference.tex:236`)
  - Theorem 1.2 (`thm:c2beta_bdd_2`, `Nonlocal_MeanCurvature_Arxiv_withReference.tex:255`)
  - Theorem 1.3 (`thm:c2beta_bdd_3`, `Nonlocal_MeanCurvature_Arxiv_withReference.tex:264`)
  - Lemma 4.4 (`lem:Figalli 2.1 with jump`, `Nonlocal_MeanCurvature_Arxiv_withReference.tex:624`)
- **Note**: The statements require a $C^{1,\beta}$ boundary with
  $\beta = \min\{\alpha - 1, 0\} \ge 0$. For $\alpha \in (0, 1)$, $\min\{\alpha - 1, 0\} = \alpha - 1 < 0$,
  so no $\beta \ge 0$ satisfies this equation. For $\alpha \ge 1$, the formula forces $\beta = 0$,
  which at $\alpha = 1$ gives $\alpha + \beta = 1$ and fails the integrability exponent
  $\alpha + \beta > 1$ actually required in Lemma 2.1 (`Nonlocal_MeanCurvature_Arxiv_withReference.tex:309`)
  and its Appendix proof (`Nonlocal_MeanCurvature_Arxiv_withReference.tex:856–867`).
- **Formal verification**:
  - `Papers.arxiv_2212_01530.erratum_beta_min_inconsistent`
  - `Papers.arxiv_2212_01530.erratum_beta_min_eq_zero_of_one_le`
  - `Papers.arxiv_2212_01530.erratum_beta_min_sum_at_one`
- **Formalization**: Formalize both natural regimes matching the proof in the Appendix:
  (i) $C^{1,\beta}$ boundary with $\beta > 0$ and $\alpha + \beta > 1$ (valid for all $\alpha > 0$),
  and (ii) $C^1$ boundary (i.e. $\beta = 0$) whenever $\alpha > 1$.

---

### 2. Compact support of $\phi_\varepsilon$ in Lemma 2.1

- **Source location**: Lemma 2.1 (`lem:Figalli 2.1`, `Nonlocal_MeanCurvature_Arxiv_withReference.tex:298–304`).
- **Note**: Lemma 2.1 asks for $\phi_\varepsilon \in C^\infty_c([0, \infty))$ satisfying
  $\phi_\varepsilon(t) = \phi(t)$ for all $t > \varepsilon$, where $\phi$ is the globally
  supported, nonnegative, strictly decreasing profile of Theorem 1.1. Because $\phi'(t) < 0$ and
  $\phi(t) \ge 0$ for all $t > 0$, we have $\phi(t) > 0$ on all of $(0, \infty)$, so no compactly
  supported function can agree with $\phi$ on $(\varepsilon, \infty)$.
- **Formal verification**:
  - `Papers.arxiv_2212_01530.IsGlobalDecreasingKernel.pos`
  - `Papers.arxiv_2212_01530.erratum_lemma_2_1_compact_support_inconsistent`
- **Formalization**: Drop the compact-support requirement on $\phi_\varepsilon$ in Lemma 2.1 and work with
  smooth approximations $\phi_\varepsilon \in C^\infty([0, \infty))$ satisfying the stated decay
  bounds (`IsSmoothKernelApprox`), whose existence is proved in `exists_smoothKernelApprox`.

---

### 3. Strict negative derivative on $(0, \infty)$ versus compact support in $B_r$ in Theorem 1.2

- **Source location**: Theorem 1.2 (`thm:c2beta_bdd_2`, `Nonlocal_MeanCurvature_Arxiv_withReference.tex:254`).
- **Note**: Theorem 1.2 simultaneously assumes that $J(x) = \phi(|x|)$ has compact support
  in $B_r$ (so $\phi(t) = 0$ for $t \ge r$) and that $\phi'(t) < 0$ for all $t > 0$. On $(r, \infty)$
  the profile is identically zero, so $\phi'(t) = 0$ for $t > r$. The Section 3 proof
  (`Nonlocal_MeanCurvature_Arxiv_withReference.tex:391`) already uses the intended condition
  $\phi'(t) < 0$ on $(0, r)$.
- **Formal verification**:
  - `Papers.arxiv_2212_01530.erratum_theorem_1_2_strict_deriv_compact_support_inconsistent`
- **Formalization**: Require $\phi'(t) < 0$ on $(0, r)$ and $\phi(t) = 0$ on $[r, \infty)$
  (`IsCompactSmoothDecreasingKernel`), verified non-vacuous by `isCompactSmoothDecreasingKernel_example`.

---

### 4. Interior directional differentiability in Lemma 4.1

- **Source location**: Lemma 4.1 (`lem:C1differentiability`, `Nonlocal_MeanCurvature_Arxiv_withReference.tex:474–479`).
- **Note**: Lemma 4.1 states that $H^c_\Omega(x) = |\Omega \cap B_r(x)|$ has directional
  derivatives at every $x \in \mathbb{R}^n$. However, the proof
  (`Nonlocal_MeanCurvature_Arxiv_withReference.tex:483–567`) considers only $x \in \partial\Omega$
  and tangential directions $e \in T_x(\partial\Omega)$. At interior points $x \in \Omega$,
  directional differentiability can fail even for a smooth connected ball satisfying the uniform
  $C^1$-graph hypothesis: for $\Omega = B_3(0) \subset \mathbb{R}^1$ and $r = 1$, at $x_0 = 2 \in \Omega$
  we have $H^c_\Omega(2 + t) = 2$ for $t \in (-1, 0]$ and $H^c_\Omega(2 + t) = 2 - t$ for
  $t \in (0, 1)$, so $t \mapsto H^c_\Omega(2 + t)$ is not differentiable at $t = 0$.
- **Formal verification**:
  - `Papers.arxiv_2212_01530.erratum_lemma_4_1_not_differentiable_interior_dim_one`
- **Formalization**: Restrict the statement of Lemma 4.1 to $x \in \partial\Omega$ and prove uniform
  $C^1(\partial\Omega)$ convergence and tangential differentiability on $\partial\Omega$
  (`lemma_4_1_ballVolumeCurvature_c1_convergence`, `lemma_4_1_ballVolumeCurvature_isC1OnFrontier`),
  which is the exact regularity used in Lemma 4.3, Lemma 4.4, and Theorems 1.3–1.4.

## Source & Attribution

- **Title**: *Nonlocal Mean Curvature with Integrable Kernel*
- **Author(s)**: Animesh Biswas, Mikil Foss, Petronela Radu
- **Copyright**: Copyright © 2022 Animesh Biswas, Mikil Foss, Petronela Radu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.01530 (`arXiv:2212.01530v1`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

- **Axioms**: Every declaration in `Papers/arxiv-2212.01530/` is proved under standard Lean axioms
  only (no `sorry`, no external megatheorems, no conjecture hypotheses).
- **Canonical carriers**: Domains live in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), moving-plane
  geometry reuses `HypersurfaceRigidity.{movingHyperplane, movingCap, reflectHyperplane,
  reflectLinear, initialTangentParam, admissibleMovingParams, criticalMovingParam,
  IsInteriorCriticalTangency, IsBoundaryCriticalTangency}` and `IsC1HolderBoundedOpen` from
  `PaperLib.Geometry.HypersurfaceRigidity`, and polar/spherical integration uses
  `TauCeti.MeasureTheory.Constructions.HaarToSphere`.
- **Sign convention**: Following the abstract, equations (1.1) and (1.4), the proof of Theorem 1.1,
  and Section 5 of the paper, we adopt $\tau_\Omega = \chi_{\Omega^c} - \chi_\Omega$
  (`signedIndicator`) uniformly (equation (1.3) writes the opposite sign $\chi_\Omega - \chi_{\Omega^c}$,
  which preserves constant-curvature statements up to negation of the constant).
- **Formalization notes**: Four minor statement discrepancies in the source preprint are formally
  shown not to hold as stated via counterexample in `Papers/arxiv-2212.01530/Errata.lean` and repaired in the
  formalized statements; see `## Formalization Notes`.

## Source-to-Lean Map

| Paper item (`Nonlocal_MeanCurvature_Arxiv_withReference.tex`) | Lean declaration(s) in `Papers.arxiv_2212_01530` |
|:--- |:--- |
| Theorem 1.1 (`thm:c2beta_bdd`, L234–237; §2) | `theorem_1_1_global_c1Holder`, `theorem_1_1_global_of_gt_one` |
| Theorem 1.2 (`thm:c2beta_bdd_2`, L253–256; §3) | `theorem_1_2_compact_smooth_c1Holder`, `theorem_1_2_compact_smooth_of_gt_one`, `theorem_1_2_compact_smooth_equalRadius_c1Holder`, `theorem_1_2_compact_smooth_equalRadius_of_gt_one`, `theorem_1_2_compact_smooth_connected_c1Holder`, `theorem_1_2_compact_smooth_connected_of_gt_one` |
| Theorem 1.3 (`thm:c2beta_bdd_3`, L262–265; §4) | `theorem_1_3_jump_c1Holder`, `theorem_1_3_jump_of_gt_one`, `theorem_1_3_jump_equalRadius_c1Holder`, `theorem_1_3_jump_equalRadius_of_gt_one`, `theorem_1_3_jump_connected_c1Holder`, `theorem_1_3_jump_connected_of_gt_one` |
| Theorem 1.4 (`thm:thm:c2beta_bdd_4`, L274–277; §5) | `theorem_1_4_constant_kernel`, `theorem_1_4_constant_kernel_ballVolume` |
| Lemma 2.1 (`lem:Figalli 2.1`, L297–310; Appendix) | `exists_smoothKernelApprox`, `lemma_2_1_global_c1_convergence`, `lemma_2_1_global_c1_convergence_of_gt_one` |
| Section 3 compact smooth convergence (L391–402) | `exists_compactSmoothKernelApprox`, `section_3_compact_smooth_c1_convergence`, `section_3_compact_smooth_c1_convergence_of_gt_one` |
| Lemma 4.1 (`lem:C1differentiability`, L474–568) | `lemma_4_1_ballVolumeCurvature_c1_convergence`, `lemma_4_1_ballVolumeCurvature_isC1OnFrontier` |
| Remark 4.2 (L570–572) | `remark_4_1_unit_ball_not_differentiable_origin`, `remark_4_1_sphereNormalIntegral_discontinuous` |
| Lemma 4.3 (`lem:C1differentiability_2`, L575–587) | `lemma_4_2_signedBallCurvature_c1_convergence`, `lemma_4_2_signedBallCurvature_isC1OnFrontier`, `lemma_4_2_signedBallCurvature_inner_tangentialGradient` |
| Lemma 4.4 (`lem:Figalli 2.1 with jump`, L621–691) | `exists_jumpStepApprox`, `exists_jumpSmoothProfileApprox`, `lemma_4_3_jump_c1_convergence`, `lemma_4_3_jump_c1_convergence_of_gt_one`, `lemma_4_3_inner_gradient_eq_add`, `lemma_4_3_jump_mollifier_tendsto` |
| Small-diameter constancy (L269–271) | `nonlocalCurvature_indicator_ball_const_of_subset_ball`, `nonlocalCurvature_indicator_ball_const_of_diam_lt` |
| Kernel non-vacuity witnesses (`eq:exam_kernel`, etc.) | `isGlobalDecreasingKernel_exp_div`, `isCompactSmoothDecreasingKernel_example`, `isCompactJumpDecreasingKernel_rpow`, `hasUniformC1GraphBoundary_ball` |

## Module Structure

- `Papers/arxiv-2212.01530.lean` — Umbrella module re-exporting all submodules.
- `Papers/arxiv-2212.01530/Defs.lean` — Core nonlocal curvature definitions, radial kernel classes,
  integrability, reflection identities, and separated ball unions.
- `Papers/arxiv-2212.01530/DomainGeometry.lean` — $C^1$ bounded open domains, outward unit normals,
  uniform $C^1$-graph boundary condition (`HasUniformC1GraphBoundary`), and tangential $C^1$
  regularity (`IsC1OnFrontier`, `TendstoC1OnFrontier`).
- `Papers/arxiv-2212.01530/MovingPlanes.lean` — Moving-plane admissibility, critical hyperplane
  parameter, connected-component decomposition, and Alexandrov tangency dichotomy.
- `Papers/arxiv-2212.01530/SmoothKernelApprox.lean` — Smooth radial kernel approximations and
  $C^1(\mathbb{R}^n)$ gradient representations.
- `Papers/arxiv-2212.01530/FrontierLimit.lean` — Uniform tangential-gradient convergence criterion
  for `TendstoC1OnFrontier`.
- `Papers/arxiv-2212.01530/SmoothRegularity.lean` — Small-ball tangential estimates and uniform
  $C^1(\partial\Omega)$ convergence for globally and compactly supported smooth kernels (Lemma 2.1
  and Section 3).
- `Papers/arxiv-2212.01530/JumpApprox.lean` — Spherical boundary integrals, smooth step/profile
  approximations, and uniform Lipschitz regularity of $F(x, e, \lambda)$ in $\lambda$.
- `Papers/arxiv-2212.01530/JumpRegularity.lean` — Uniform $C^1(\partial\Omega)$ convergence for
  ball-volume, signed-ball, and compact jump kernels (Lemmas 4.1, 4.3, and 4.4).
- `Papers/arxiv-2212.01530/SymmetryToBall.lean` — Barycenter alignment, local-to-clopen symmetry
  propagation, $r$-cluster decomposition, and strict radius monotonicity of ball curvature for
  $n \ge 2$.
- `Papers/arxiv-2212.01530/GlobalAndCompact.lean` — Proofs of Theorems 1.1 and 1.2.
- `Papers/arxiv-2212.01530/JumpTheorem.lean` — Proof of Theorem 1.3.
- `Papers/arxiv-2212.01530/ConstantKernel.lean` — Proof of Theorem 1.4.
- `Papers/arxiv-2212.01530/Errata.lean` — Formal counterexamples for the four formalization notes, Remark 4.2
  examples, small-diameter indicator-kernel constancy, and non-vacuity kernel witnesses.
- `## Formalization Notes` — Summary of the four verified formalization notes and repairs.
