# Formalization of `arXiv:2204.08729v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Rafał Kapica and Radosław Zawiski, *Conditions for asymptotic stability of first order
scalar differential-difference equation with complex coefficients*, `arXiv:2204.08729v2` (2022-10-24),
`Kapica_Zawiski_roots_2022.10.24_arxiv.tex`.

Every discrepancy below is formally verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `Papers/arxiv_2204_08729/Errata.lean`, and the adjusted formulation
is proved alongside all downstream claims in `Papers/arxiv_2204_08729/MainTheorem.lean`.

### 1. Critical Boundary Case $a = 1/\tau$ in Theorem 8

- **Source location**: `Kapica_Zawiski_roots_2022.10.24_arxiv.tex:261-271` (equation (11),
  definition of $\Lambda_{\tau, a}$ for $0 < a \le 1/\tau$),
  `Kapica_Zawiski_roots_2022.10.24_arxiv.tex:309-315` (Theorem 8),
  and proof points 13 (`L515`) and 16 (`L604`).
- **Note**: Theorem 8 states that for $\tau > 0$, $a \in \mathbb{R}$, and
  $\eta \in \mathbb{C}$, every solution of $s - a - \eta e^{-s\tau} = 0$ lies in
  $\mathbb{C} \setminus \mathbb{C}_+$ if and only if $a \le \frac{1}{\tau}$ and
  $\eta \in \overline{\Lambda_{\tau, a}}$, where $\Lambda_{\tau, a}$ for $0 < a \le \frac{1}{\tau}$
  is defined using a threshold $|\eta_\pi| > a$ satisfying
  $\sqrt{|\eta_\pi|^2 - a^2}\tau + \arctan(-\frac{1}{a}\sqrt{|\eta_\pi|^2 - a^2}) = 0$.
  At the critical boundary $a = \frac{1}{\tau}$, the function
  $s \mapsto \tau s + \arctan(-s / a)$ is strictly increasing on $[0, \infty)$ with unique zero at
  $s = 0$, so no $|\eta_\pi| > a$ exists; hence $\Lambda_{\tau, 1/\tau} = \emptyset$ and
  $\overline{\Lambda_{\tau, 1/\tau}} = \emptyset$
  (`Papers.arxiv_2204_08729.stabilityRegion_critical_eq_empty`,
  `Papers.arxiv_2204_08729.closure_stabilityRegion_critical_eq_empty`,
  `Papers.arxiv_2204_08729.lambdaPos_critical_eq_empty`,
  `Papers.arxiv_2204_08729.lambdaPos_unbounded_critical_eq_empty`).
  However, at $(a, \eta) = (\frac{1}{\tau}, -\frac{1}{\tau})$, every root of
  $s - \frac{1}{\tau} + \frac{1}{\tau} e^{-s\tau} = 0$ lies in $\mathbb{C} \setminus \mathbb{C}_+$
  with $s = 0$ on the imaginary axis
  (`Papers.arxiv_2204_08729.critical_eq_has_no_pos_root`,
  `Papers.arxiv_2204_08729.critical_eq_isCharRoot_zero`,
  `Papers.arxiv_2204_08729.critical_eq_witness_one`,
  `Papers.arxiv_2204_08729.repaired_critical_point_nonempty`), which gives a counterexample to the literal
  universal equivalence
  (`Papers.arxiv_2204_08729.not_literal_thm1_at_critical`,
  `Papers.arxiv_2204_08729.not_literal_thm1_at_critical_lambdaPos`,
  `Papers.arxiv_2204_08729.not_literal_thm1`).
- **Formalization**: For $\tau > 0$, $a \in \mathbb{R}$, and $\eta \in \mathbb{C}$, every root of
  $s - a - \eta e^{-s\tau} = 0$ lies in $\mathbb{C} \setminus \mathbb{C}_+$ if and only if either
  $a < \frac{1}{\tau}$ and $\eta \in \overline{\Lambda_{\tau, a}}$, or $a = \frac{1}{\tau}$ and
  $\eta = -\frac{1}{\tau}$
  (`Papers.arxiv_2204_08729.theorem1_repaired`, and strict subcritical equivalence
  `Papers.arxiv_2204_08729.theorem1_lt`). Note that `corollary6_part1` ($\mathbb{C}_-$
  strict stability for $a \le \frac{1}{\tau}$) requires no modification because $s = 0$ is not in
  $\mathbb{C}_-$, matching $\Lambda_{\tau, 1/\tau} = \emptyset$.

### 2. Supercritical Proof-Body Claim at $a > 1/\tau$, $\eta = -a$

- **Source location**: `Kapica_Zawiski_roots_2022.10.24_arxiv.tex:600` (Proof Point 15 of
  Theorem 8).
- **Note**: Proof Point 15 writes for $a > \frac{1}{\tau_0}$: *"if the roots of
  (18) are in $\mathbb{C} \setminus \mathbb{C}_+$ then $\eta = -a$; there is no such $\eta$ that
  the roots of (18) are in $\mathbb{C}_-$."* In fact, for every $\tau > 0$ and $a > \frac{1}{\tau}$,
  the equation $s - a + a e^{-s\tau} = 0$ admits a strictly positive real root $x \in (0, a)$
  (`Papers.arxiv_2204_08729.exists_pos_real_root_of_gt_inv_at_neg`,
  `Papers.arxiv_2204_08729.exists_pos_root_of_gt_inv_at_neg`,
  `Papers.arxiv_2204_08729.not_all_roots_compl_cPlus_of_gt_inv_at_neg`,
  `Papers.arxiv_2204_08729.exists_pos_root_witness_two`). Thus when $a > \frac{1}{\tau}$, no
  $\eta \in \mathbb{C}$ places all roots in $\mathbb{C} \setminus \mathbb{C}_+$ (matching the
  amended statement `Papers.arxiv_2204_08729.theorem1_repaired`).

### 3. Minor Typographical Notes in Proofs

- **Sign typo in proof of Lemma 5**
  (`Kapica_Zawiski_roots_2022.10.24_arxiv.tex:225`): The proof text reads *"for
  $\beta \le \frac{\pi}{2}$ we have $\varphi(r) < 0$ for $r \in [0, \infty)$, i.e. $A = \emptyset$"*,
  omitting the minus sign from the statement's $\beta \le -\frac{\pi}{2}$ (L205). Verified in
  `Papers.arxiv_2204_08729.sublevelSet_eq_empty_of_le_neg_pi_div_two`,
  `Papers.arxiv_2204_08729.zero_mem_sublevelSet_of_nonneg`, and
  `Papers.arxiv_2204_08729.sublevelSet_pi_div_two_nonempty`.
- **Sign notation in proof of Theorem 8** (`Kapica_Zawiski_roots_2022.10.24_arxiv.tex:447`, `L558`,
  `L563`): Proof Points 8 and 13 write $-\arctan(\frac{1}{a}\sqrt{|\eta|^2 - a^2})$ instead of
  $+\arctan(-\frac{1}{a}\sqrt{|\eta|^2 - a^2})$, which is algebraically equivalent by oddness of
  $\arctan$ (`Papers.arxiv_2204_08729.deltaGammaPosPos_eq_sub_arctan`).
- **Missing $a = 1/\tau_0$ case mention in Proof Point 12**
  (`Kapica_Zawiski_roots_2022.10.24_arxiv.tex:497`): Text splits positive $a$ into
  $a \in (0, \frac{1}{\tau_0})$ and $a > \frac{1}{\tau_0}$ without listing $a = \frac{1}{\tau_0}$
  separately; addressed by Section 1 above.

### 4. Implicit Nonzero Dimension and $C^1$ Regularity in Fact 2

- **Nonzero dimension (`[NeZero n]`) in Fact 2(ii)** (`Kapica_Zawiski_roots_2022.10.24_arxiv.tex:130, 150`):
  In `Papers.arxiv_2204_08729.exists_backward_unstable_solution` and
  `Papers.arxiv_2204_08729.fact2_unstable`, the state space dimension $n$ carries `[NeZero n]`
  ($n \ge 1$). In $\mathbb{R}^n$ for differential-difference equations this is implicit; for
  $n = 0$, `EuclideanSpace ℝ (Fin 0)` is trivial (so `IsLyapunovStable` holds unconditionally),
  while the $0 \times 0$ characteristic determinant equals $1 \ne 0$, making the positive-real-part
  spectral hypothesis vacuous (`Papers.arxiv_2204_08729.fact2_unstable_zero_degenerate`,
  `Papers.arxiv_2204_08729.fact2_unstable_zero_counterexample`).
- **$C^1$ regularity (`ContDiffAt ℝ 1`)**: Both `fact2_exponentiallyStable` and `fact2_unstable`
  formalize "smooth (nonlinear) function about $x_0$" (`Kapica_Zawiski_roots_2022.10.24_arxiv.tex:130`)
  as `ContDiffAt ℝ 1` at `(x₀, x₀)`, which is strictly more general and captures the exact regularity
  needed in the proofs.

## Source & Attribution

- **Title**: *Conditions for asymptotic stability of first order scalar differential-difference equation with complex coefficients*
- **Author(s)**: Rafał Kapica, Radosław Zawiski
- **Copyright**: Copyright © 2022 Rafał Kapica, Radosław Zawiski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.08729 (`arXiv:2204.08729v2`, 2022-10-24); DOI: https://doi.org/10.24425/acs.2023.146962; arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes in Lean 4 (`namespace Papers.arxiv_2204_08729`) every compiled definition, construction, lemma, proposition, theorem, corollary, fact, and example from `Kapica_Zawiski_roots_2022.10.24_arxiv.tex` (`arXiv:2204.08729v2`, 2022-10-24).

- **Axioms**: Every theorem in `Papers/arxiv_2204_08729/*.lean` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero new `megatheorem`s, and zero open-conjecture axioms.
- **Fact 2 (Principle of Linearized Stability & Instability)**: Both parts of Fact 2 (equation (5), L149–150)—exponential stability when all characteristic roots lie in $\mathbb{C}_-$ (`fact2_exponentiallyStable`) and Lyapunov instability when all characteristic roots lie in $\mathbb{C}_+$ (`fact2_unstable`)—are proved unconditionally from first principles using the Laplace/Bromwich inversion infrastructure in `PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane`, resolvent bounds, Duhamel's variation-of-constants formula (`duhamel_variation_of_constants`), and a Banach-contraction unstable manifold construction on $(-\infty, 0]$ (`exists_backward_unstable_solution`).
- **Formalization note repaired**: The literal statement of Theorem 8 (L309–315) omits the isolated critical-boundary point $(a, \eta) = (1/\tau, -1/\tau)$ where $\overline{\Lambda_{\tau, 1/\tau}} = \emptyset$ yet all roots lie in $\mathbb{C} \setminus \mathbb{C}_+$ (with $s = 0$), and Proof Point 15 (L600) asserts all roots lie in $\mathbb{C} \setminus \mathbb{C}_+$ at $\eta = -a$ for $a > 1/\tau$ (equation (18)). Both counterexamples are formalized in `Papers/arxiv_2204_08729/Errata.lean` (`not_literal_thm1`, `not_literal_thm1_at_critical`, `exists_pos_real_root_of_gt_inv_at_neg`), and the sharp amended theorem (`theorem1_repaired`) plus all downstream results (`theorem1_lt`, `corollary6_part1`, `corollary6_part2`, Examples 1–4, Proposition 10) are proved unconditionally; see `## Formalization Notes`.
- **Example 3 & Nonlinear Witnesses**: In Section 5.3 (L668–677), the compiled LaTeX defines the linear delayed system $x'(t) = B x(t - 1)$ with the semilinear term $+\mathcal{N}(x(t), x(t-1))$ commented out; `Examples.lean` formalizes both the compiled linear system (`example3_noonburg_unit_delay_stable`) and a semilinear Noonburg-type perturbation (`example3_noonburg_semilinear_stable`), together with concrete nonlinear non-vacuity witnesses for both parts of Fact 2 (`fact2_exponentiallyStable_nonvacuous` and `fact2_unstable_nonvacuous`).
- **Figures**: The illustrative figures in Section 3 (plots of the boundary curves $\gamma_\pm$, stability regions $\Lambda_{\tau, a}$, and auxiliary rays $D_{\eta_0}, D_{\eta_m}$) depict geometric objects whose mathematical definitions and properties are captured analytically in the compiled text.

## Module Map

| Module | Lines | Scope |
| --- | ---: | --- |
| [`Defs.lean`](Papers/arxiv_2204_08729/Defs.lean) | 972 | Half-planes, `charFun`, `characteristicDet`, Definition 1 stability predicates, auxiliary functions, `stabilityRegion` $\Lambda_{\tau,a}$, non-vacuity witnesses |
| [`Errata.lean`](Papers/arxiv_2204_08729/Errata.lean) | 370 | Refutation of literal Theorem 8 at $a = 1/\tau, \eta = -1/\tau$, direct Eq. (11) emptiness, supercritical counterexample for $a > 1/\tau, \eta = -a$, minor proof-typo checks |
| [`Preliminaries.lean`](Papers/arxiv_2204_08729/Preliminaries.lean) | 1190 | Lemma 3, Lemma 5, Corollary 6, argument continuity/symmetry, exact closure characterizations and $\tau$-antitonicity of `stabilityRegion` |
| [`PhaseMismatch.lean`](Papers/arxiv_2204_08729/PhaseMismatch.lean) | 825 | Boundary spirals $\gamma_\pm$, monotone phase-mismatch $\theta_+$, endpoint existence, and one-sided limits for Section 3 |
| [`MainTheorem.lean`](Papers/arxiv_2204_08729/MainTheorem.lean) | 1274 | Sharp amended Theorem 8 (`theorem1_repaired`), strict version `theorem1_lt`, and Corollary 9 (`corollary6_part1`, `corollary6_part2`) |
| [`Fact2Spectrum.lean`](Papers/arxiv_2204_08729/Fact2Spectrum.lean) | 1406 | Partial Jacobians, $C^1$ remainder bounds, resolvent estimates, spectral-gap bounds, root existence (`exists_characteristicDet_eq_zero`), real linear eigenmodes |
| [`Fact2Kernels.lean`](Papers/arxiv_2204_08729/Fact2Kernels.lean) | 1404 | Bromwich inversion, Cauchy strip shifting, second-order resolvent subtraction, `fundMat`, dichotomy `greenKernel`, bounds and jump identities |
| [`Fact2Stable.lean`](Papers/arxiv_2204_08729/Fact2Stable.lean) | 980 | Duhamel formula (`duhamel_variation_of_constants`), bootstrap decay, Fact 2(i) (`fact2_exponentiallyStable`), nonlinear witness |
| [`Fact2Unstable.lean`](Papers/arxiv_2204_08729/Fact2Unstable.lean) | 1122 | Unstable-manifold Banach contraction on $(-\infty, 0]$ (`exists_backward_unstable_solution`), Fubini/FTC verification, Fact 2(ii) (`fact2_unstable`, `fact2_unstable_zero_degenerate`, `fact2_unstable_zero_counterexample`) |
| [`Examples.lean`](Papers/arxiv_2204_08729/Examples.lean) | 710 | Barwell / Cahlon–Schmidt sufficiency, Examples 1–4, Proposition 10, realified $2 \times 2$ mode stability, nonlinear witnesses |

## Source Correspondence

| Paper Item (`Kapica_Zawiski_roots_2022.10.24_arxiv.tex`) | Lean 4 Declarations (`Papers.arxiv_2204_08729`) |
| --- | --- |
| Eq. (2), characteristic equation (L124) | `charFun`, `isCharRoot`, `charFun_conj`, `isCharRoot_conj_iff` |
| Definition 1, exponential stability (L135–137) | `IsEquilibrium`, `IsDDESolution`, `IsDDESolutionOn`, `IsExponentiallyStable`, `IsLyapunovStable`, `IsUnstable`, `isDDESolution_neg_fst_witness`, `isExponentiallyStable_neg_fst_witness`, `isUnstable_fst_witness` |
| Fact 2(i), Eq. (5) (L145–149) | `characteristicMatrix`, `characteristicDet`, `jacobianFst`, `jacobianSnd`, `duhamel_variation_of_constants`, `fact2_exponentiallyStable`, `fact2_exponentiallyStable_nonvacuous` |
| Fact 2(ii) (L150) | `exists_characteristicDet_eq_zero`, `exists_real_linear_mode`, `exists_nontrivial_linear_DDESolution`, `greenKernel`, `exists_backward_unstable_solution`, `fact2_unstable`, `fact2_unstable_zero_degenerate`, `fact2_unstable_zero_counterexample`, `fact2_unstable_nonvacuous` |
| Lemma 3, imaginary shift reduction (L172–185) | `charFun_shift_im`, `isCharRoot_shift_im_iff`, `lemma3_cMinus`, `lemma3_compl_cPlus`, `lemma3_cPlus` |
| Eq. (8), Lemma 5 (L192–226) | `lFun`, `rFun`, `sublevelSet`, `auxPhi`, `lemma4_part1`, `lemma4_part2_iff`, `lemma4_part2_bij`, `sublevelSet_lFun_sub_arctan`, `lemma4_part3`, `sublevelSet_eq_empty_of_le_neg_pi_div_two` |
| Corollary 6, uniqueness of solution (L227–229) | `corollary5_unique_solution` |
| Half-planes & Stability Regions, Eqs. (9)–(11) (L231–271) | `cPlus`, `cMinus`, `piPlus`, `piMinus`, `sPiNeg`, `etaPiNormNeg`, `sPiPos`, `etaPiNormPos`, `lambdaNeg`, `lambdaZero`, `lambdaPos`, `stabilityRegion`, `mem_closure_lambdaNeg_iff`, `mem_closure_lambdaZero_iff`, `mem_closure_lambdaPos_iff`, `stabilityRegion_anti_tau` |
| Theorem 8 (L309–315) & Formalization notes | `gammaPlus`, `gammaMinus`, `thetaPlus`, `theorem1_repaired`, `theorem1_lt`; refutations `argFunNeg_pos_of_pos_of_le_inv`, `lambdaPos_unbounded_critical_eq_empty`, `lambdaPos_critical_eq_empty`, `not_literal_thm1_at_critical`, `not_literal_thm1_at_critical_lambdaPos`, `not_literal_thm1`, `exists_pos_real_root_of_gt_inv_at_neg` |
| Corollary 9 (L608–625) | `corollary6_part1_unconditional`, `corollary6_part1`, `corollary6_part2_unconditional`, `corollary6_part2` |
| Barwell / Cahlon–Schmidt sufficiency (L645) | `barwell_cahlon_schmidt_mem_stabilityRegion`, `barwell_cahlon_schmidt_sufficiency` |
| Example 1 (L647–653) | `example1_stability_iff` |
| Example 2 (L654–663) | `example2_stability` |
| Example 3 (L665–696) | `example3Matrix`, `example3_characteristicDet_eq`, `example3_stability_iff`, `example3_noonburg_unit_delay_stable`, `example3_noonburg_semilinear_stable` |
| Example 4 & Proposition 10 (L697–728) | `proposition7_whole_system_infty_admissibility`, `complexMulMat`, `characteristicDet_complexMulMat_eq`, `example4_mode_exponentiallyStable` |

## Upstream Infrastructure

- `PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane` (`PaperLib/Analysis/LaplaceTransform/BromwichHalfPlane.lean`): half-plane decay predicate `HasHalfPlaneDecay`, Bromwich integral operator `bromwichHalfPlaneReal`, exponential abscissa bounds, continuity, differentiability under the integral sign, and Laplace inversion identity, all under standard Lean axioms.

## Verification

Verified on the frozen repository `HEAD` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `lake build`
- `lake exe runLinter --no-build` across all 10 submodules under `Papers.arxiv_2204_08729`
- `lake exe module-system 'Papers.arxiv_2204_08729'`
- `lake exe axioms --module` across all 10 submodules under `Papers.arxiv_2204_08729`
