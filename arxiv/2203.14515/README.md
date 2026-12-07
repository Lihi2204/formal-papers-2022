# A Measure Model for the Spread of Viral Infections with Mutations (`arXiv:2203.14515v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiaoqian Gong and Benedetto Piccoli, *A measure model for the spread of
viral infections with mutations*, `arXiv:2203.14515v1`, covering all compiled definitions, lemmas,
propositions, theorems, and examples in `7_MDECOV_final_version.tex`.

## Source & Attribution

- **Title**: *A measure model for the spread of viral infections with mutations*
- **Author(s)**: Xiaoqian Gong, Benedetto Piccoli
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2203.14515 (`arXiv:2203.14515v1`); arXiv math.AP (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live strictly in `namespace Papers.arxiv_2203_14515` across the concrete leaf
modules below:

- `Papers/arxiv_2203_14515/Defs.lean`: Core carriers (`Euc`, `TangentEuc`, `IsCompactFiniteMeasure`),
  generalized Wasserstein distance `gWassDist` (backed by `MeasureTheory.genWassersteinDist 1 1 1`),
  velocity operator `velocityGWassOp` (`𝒲^g`), probability vector fields (`IsPVF`,
  `IsSupportSublinear`), measure differential equations (`IsMDESolution`), lattice approximation
  operators (`spaceApprox`, `velApprox`, `lasStep`, `lasInterp`), coupled ODE-MDE solutions
  (`IsODEMDESolution`), Lipschitz semigroups (`IsLipschitzSemigroupWith`,
  `IsLipschitzSemigroupLiteral`), Euler-LAS curves (`eulerLASStep`, `eulerLASInterp`,
  `eulerLASCurve`), and Dirac germs (`DiracGerm`, `IsCompatibleWithDiracGerm`).
- `Papers/arxiv_2203_14515/LatticeApprox.lean`: Lemma 2.5 (`lemma_2_5_spaceApprox`,
  `lemma_2_5_velApprox_counterexample`, `lemma_2_5_velApprox_repaired`) and Lemma 2.7
  (`lemma_2_7_las_support_bound`).
- `Papers/arxiv_2203_14515/BarycenterExample.lean`: Example 2.8 (`barycenter`, `barycenterPVF`) and
  Proposition 2.9 (`prop_2_9_literal_counterexample`, `prop_2_9_repaired`,
  `prop_2_9_dirac_splitting`).
- `Papers/arxiv_2203_14515/QuantileExample.lean`: Example 2.10 (`quantilePVF`,
  `example_2_10_diffeo_solution`, `example_2_10_linear_case`, `example_2_10_pde_counterexample`,
  `example_2_10_continuity_pde`).
- `Papers/arxiv_2203_14515/GWassCompactness.lean`: Generalized Wasserstein integral-Lipschitz
  duality, Prokhorov relative compactness, completeness in `W^g`, and Arzelà–Ascoli uniform
  subsequence extraction in `stateDist`.
- `Papers/arxiv_2203_14515/CoupledBounds.lean`: Uniform Euler-LAS bounds (`lemma_3_6_eulerLAS_bounds`,
  `eulerLASCurve_uniform_bounds`), time Lipschitz continuity (`eulerLASCurve_lipschitz_time`), and
  discrete stability (`eulerLASCurve_stability`).
- `Papers/arxiv_2203_14515/CoupledLimit.lean`: Lemma 3.7 weak-solution limit extraction
  (`lemma_3_7_limit_isODEMDESolution`, `lemma_3_7_exists_subseq_solution`).
- `Papers/arxiv_2203_14515/CoupledExistence.lean`: Theorem 3.4 existence of a Lipschitz semigroup of
  solutions to coupled ODE-MDE systems (`theorem_3_4_repaired`).
- `Papers/arxiv_2203_14515/CoupledErrata.lean`: Counterexamples to the literal printed statements in
  Section 3 (`lemma_3_6_literal_counterexample`, `lemma_3_7_literal_counterexample`,
  `theorem_3_4_blowup_counterexample`, `theorem_3_4_blowup_literal_counterexample`,
  `theorem_3_4_support_bound_counterexample`, `lemma_3_10_missing_inv_h_counterexample`,
  `lemma_3_10_fixed_x0_counterexample`) and nontrivial joint-hypothesis non-vacuity witnesses
  (`exists_ODEMDEAssumptions_nontrivial`, `exists_DiracGerm_and_compatible_semigroup`).
- `Papers/arxiv_2203_14515/CoupledUniqueness.lean`: Repaired Lemma 3.10 (`lemma_3_10_repaired`),
  literal Theorem 3.11 (`theorem_3_11_uniqueness_literal`, `theorem_3_11_uniqueness_literal_zero`),
  and coupled-source Dirac germ uniqueness (`uniqueness_of_coupled_germ_compatible`).
- `Papers/arxiv_2203_14515/QuantileLipschitz.lean`: `𝒲^g`-Lipschitz bound for the quantile PVF
  (`velocityGWassOp_quantilePVF_le`).
- `Papers/arxiv_2203_14515/QuantileUniqueness.lean`: Full-sequence uniform Cauchy convergence and
  semigroup uniqueness for coupled ODE-MDE systems with monotone Lipschitz bounded quantile PVF
  (`eulerLAS_unique_semigroup_quantilePVF`).
- `Papers/arxiv_2203_14515/ViralExamples.lean`: Viral ODE-MDE weak solution definition
  (`IsViralModelSolution`), Section 4 integral-Lipschitz bound counterexample and repair
  (`section_4_beta_bound_typo_counterexample`, `section_4_beta_bound_repaired`), unrestricted-sign
  blow-up counterexample (`prop_4_1_unrestricted_sign_blowup`), Lemma 4.2 total population
  conservation for quantile PVF `V_φ` (`lemma_4_2_mass_conservation`), Example 4.3 classical SIR
  reduction (`example_4_3_classical_sir`), and Example 4.4 symmetric barycenter time-dependent SIR
  reduction (`example_4_4_barycenter_typo_counterexample`, `example_4_4_barycenter_sir`).
- `Papers/arxiv_2203_14515/ViralRescaled.lean`: Positive-source exponential rescaling and box-cutoff
  coupled ODE-MDE system (`viralRescaledG`, `viralRescaledS`, `viralRescaled_assumptions`).
- `Papers/arxiv_2203_14515/ViralBox.lean`: Physical-box invariance along Euler-LAS steps and curves,
  cutoff independence, time-dependent limit support preservation, and un-rescaling back to
  `IsViralModelSolution` (`viralRescaled_eulerLAS_in_box`, `viralRescaled_eulerLAS_traj_bounds`,
  `viralRescaled_eulerLAS_cutoff_indep`, `viralRescaled_limit_in_box`,
  `unrescale_isViralModelSolution`).
- `Papers/arxiv_2203_14515/ViralModel.lean`: Proposition 4.1 (`proposition_4_1`: existence of a
  physical-domain viral Lipschitz semigroup `IsViralLipschitzSemigroup` with Definition 3.3
  time-dependent support bound, mass conservation, uniform Cauchy convergence of cutoff-independent
  rescaled Euler-LAS approximations `viralEulerLASCurve`, and uniqueness of compatible solutions)
  and concrete non-vacuity witness (`proposition_4_1_nonvacuity`).

## Paper-to-Lean Theorem Map

| Paper Item | Source Location (`7_MDECOV_final_version.tex`) | Lean Declaration(s) |
|---|---|---|
| Def. 2.1 (`W^g`) | L285–291 | `gWassDist` (`MeasureTheory.genWassersteinDist 1 1 1`) |
| Def. 2.2 (`𝒲^g`) | L299–310 | `velocityGWassOp`, `velocityGWassOpReal` |
| Def. 2.3 (PVF) | L320–323 | `IsPVF`, `IsSupportSublinear` |
| Def. 2.4 (MDE solution) | L337–347 | `IsMDESolution` |
| Lemma 2.5 (`lem:As`) | L394–400 | `lemma_2_5_spaceApprox`, `lemma_2_5_velApprox_counterexample`, `lemma_2_5_velApprox_repaired` |
| Def. 2.6 (LAS) | L403–424 | `spaceApprox`, `velApprox`, `lasStep`, `lasInterp` |
| Lemma 2.7 (`lem:bound-supp`) | L426–435 | `lemma_2_7_las_support_bound` |
| Example 2.8 (`ex:1`) | L443–460 | `barycenter`, `barycenterPVF` |
| Proposition 2.9 (`prop:Ex1`) | L462–472 | `prop_2_9_literal_counterexample`, `prop_2_9_repaired`, `prop_2_9_dirac_splitting` |
| Example 2.10 (`ex:2`) | L479–499 | `quantilePVF`, `example_2_10_diffeo_solution`, `example_2_10_linear_case`, `example_2_10_pde_counterexample`, `example_2_10_continuity_pde` |
| Defs. 3.1–3.3 (Coupled ODE-MDE & Lipschitz semigroup) | L505–570 | `IsODEMDESolution`, `IsLipschitzSemigroupWith`, `IsLipschitzSemigroupLiteral` |
| Theorem 3.4 (`th:ODE-MDE`) | L577–603 | `theorem_3_4_blowup_counterexample`, `theorem_3_4_support_bound_counterexample`, `theorem_3_4_repaired` |
| Def. 3.5 (`def:Euler-LAS`) | L607–624 | `eulerLASStep`, `eulerLASInterp`, `eulerLASCurve` |
| Lemma 3.6 (`lem_bound`) | L626–669 | `lemma_3_6_literal_counterexample`, `lemma_3_6_eulerLAS_bounds` |
| Lemma 3.7 (Existence of weak solution) | L670–724 | `lemma_3_7_literal_counterexample`, `lemma_3_7_limit_isODEMDESolution`, `lemma_3_7_exists_subseq_solution` |
| Defs. 3.8–3.9 (Dirac germ & compatibility) | L780–797 | `DiracGerm`, `IsCompatibleWithDiracGerm`, `CoupledDiracGerm`, `IsCompatibleWithCoupledGerm` |
| Lemma 3.10 (`lem: uniqueness`) | L803–809 | `lemma_3_10_missing_inv_h_counterexample`, `lemma_3_10_fixed_x0_counterexample`, `lemma_3_10_repaired` |
| Theorem 3.11 (Uniqueness) | L813–849 | `theorem_3_11_uniqueness_literal`, `theorem_3_11_uniqueness_literal_zero`, `uniqueness_of_coupled_germ_compatible` |
| Proposition 4.1 (Viral model well-posedness) | L919–1042 | `prop_4_1_unrestricted_sign_blowup`, `section_4_beta_bound_typo_counterexample`, `section_4_beta_bound_repaired`, `velocityGWassOp_quantilePVF_le`, `proposition_4_1`, `proposition_4_1_nonvacuity` |
| Lemma 4.2 (Mass conservation) | L1044–1055 | `lemma_4_2_mass_conservation` |
| Example 4.3 (Classical SIR) | L1057–1070 | `example_4_3_classical_sir` |
| Example 4.4 (Barycenter time-dependent SIR) | L1072–1085 | `example_4_4_barycenter_typo_counterexample`, `example_4_4_barycenter_sir` |

## Formalization Notes

During formalization of `7_MDECOV_final_version.tex` (`arXiv:2203.14515v1`),
several minor typographical or missing-hypothesis discrepancies were identified in the compiled
preprint. Each is accompanied by a verified counterexample under standard Lean axioms and a sharp
repaired statement with full downstream proofs:

1. **Lemma 2.5, second inequality (`7_MDECOV_final_version.tex:394–400`, `lem:As`)**:
   As printed, the velocity lattice approximation bound
   $W^{T\mathbb{R}^n}(\mathcal{A}^v_N(V[\mu]), V[\mu]) \le \sqrt{n}\,\Delta^v_N$ is stated for an
   arbitrary compactly supported probability measure $\mu \in \mathcal{P}_c(\mathbb{R}^n)$. Because
   $\mathcal{A}^v_N$ sums only over exact spatial grid points $x_i \in \mathbb{Z}^n / N^2 \cap [-N, N]^n$,
   any $\mu$ supported off the spatial lattice (e.g., $\mu = \delta_{\sqrt{2}}$) yields
   $\mathcal{A}^v_N(V[\mu]) = 0$, which fails to be a probability measure (`lemma_2_5_velApprox_counterexample`).
   Requiring $\mathrm{supp}(\mu)$ to lie in the spatial grid (as holds along the LAS recursion after
   applying $\mathcal{A}^x_N$) and $V[\mu]$ to have bounded velocity support restores the exact
   $\sqrt{n}\,\Delta^v_N$ bound (`lemma_2_5_velApprox_repaired`).

2. **Proposition 2.9 (`7_MDECOV_final_version.tex:462–472`, `prop:Ex1`)**:
   The third term of the printed limit formula includes an extraneous factor $1 / \mu_0(\{B(\mu_0)\})$,
   which yields total mass $5/3 \neq 1$ for $\mu_0 = \frac{1}{3}(\delta_{-1} + \delta_0 + \delta_1)$
   (`prop_2_9_literal_counterexample`) and is undefined when $\mu_0(\{B(\mu_0)\}) = 0$. Dropping the
   stray $1 / \mu_0(\{B(\mu_0)\})$ factor recovers the exact LAS limit (`prop_2_9_repaired`) and
   the Dirac splitting formula (`prop_2_9_dirac_splitting`).

3. **Example 2.10 printed PDE (`7_MDECOV_final_version.tex:498`, `ex:2`)**:
   For $g(t, x) = t^{-1} h(x/t)$, the text prints the transport PDE $g_t + (x/t) g_x = 0$, omitting
   the divergence term $(1/t) g$; for $h \equiv 1$ on $t > 0$, $g_t + (x/t) g_x = -1/t^2 \neq 0$
   (`example_2_10_pde_counterexample`). The exact PDE satisfied by $g(t, x) = t^{-1} h(x/t)$ is the
   continuity equation $g_t + (1/t) g + (x/t) g_x = 0$ (`example_2_10_continuity_pde`), matching the
   weak MDE solution verified in `example_2_10_diffeo_solution`.

4. **Section 3: Theorem 3.4, Lemma 3.6, and Lemma 3.7 (`7_MDECOV_final_version.tex:559–561, 577–603, 626–673`)**:
   - **Finite-time ODE blow-up under purely local `(OM:Lip-g)`**: The hypotheses of Theorem 3.4 only
     assume local Lipschitz continuity of $g$ on balls, permitting superlinear ODE growth such as
     $g(x, \mu) = x^2$ with zero velocity and zero source, whose solutions blow up in finite time
     $t = 1/x_0 < T$ for every $T > 0$, refuting the literal statements of Lemma 3.6, Lemma 3.7, and
     Theorem 3.4 (`lemma_3_6_literal_counterexample`, `lemma_3_7_literal_counterexample`,
     `theorem_3_4_blowup_counterexample`, `theorem_3_4_blowup_literal_counterexample`).
   - **Missing source-support radius $\bar{R}$ in `eq:supp-bound-OM`**: The printed support bound
     $B(0, e^{Ct}(R + M + 1))$ omits the uniform source support radius $\bar{R}$ from `(OM:bound-s)`;
     a constant source $s \equiv \delta_{100}$ with $g \equiv 0$ and zero velocity violates the literal
     bound at $R = M = 1$ for sufficiently small $t > 0$ (`theorem_3_4_support_bound_counterexample`).
   - **Minor statement omissions**: Lemma 3.6 omits the horizon condition $\ell \Delta_N \le T$ used in
     its proof (`L644`), and Lemma 3.7 omits passage to a subsequence used in its proof (`L704`).
   - **Sharp repair**: Adding linear growth $\|g(x, \mu)\| \le C_g(1 + \|x\| + |\mu|)$
     (`ODEMDEAssumptions`) and incorporating $\bar{R}$ into the support bound
     (`IsLipschitzSemigroupWith`) restores Lemma 3.6 (`lemma_3_6_eulerLAS_bounds`), Lemma 3.7
     (`lemma_3_7_exists_subseq_solution`), and Theorem 3.4 (`theorem_3_4_repaired`).

5. **Lemma 3.10 (`7_MDECOV_final_version.tex:803–809`, `lem: uniqueness`)**:
   The printed Bressan-type integral inequality omits the factor $1/h$ inside the $\liminf$, making
   the right-hand side identically $0$ even for non-constant curves (`lemma_3_10_missing_inv_h_counterexample`).
   Moreover, even after restoring $1/h$, keeping $x_0$ fixed instead of evolving the coupled state
   $(x(s), \mu(s))$ fails when $s[\mu, x]$ depends on $x$ (`lemma_3_10_fixed_x0_counterexample`).
   Restoring $1/h$ and evolving the coupled state $(x(s), \mu(s))$ yields the sharp inequality
   (`lemma_3_10_repaired`), from which both literal Theorem 3.11 (`theorem_3_11_uniqueness_literal`,
   `theorem_3_11_uniqueness_literal_zero`) and coupled-source Dirac germ uniqueness
   (`uniqueness_of_coupled_germ_compatible`) follow.

6. **Section 4: Proposition 4.1 and Example 4.4 (`7_MDECOV_final_version.tex:919–926, 945, 1024, 1076`)**:
   - **Unrestricted-sign blow-up**: Without the epidemiological sign conditions $N > 0$, $\beta \ge 0$,
     $\nu \ge 0$ on the physical domain $S \ge 0$, $R \ge 0$, $I \in \mathcal{M}_c(\mathbb{R})$, the
     quadratic coupling $-\frac{S}{N}\int \beta\,dI$ admits finite-time blow-up (e.g., $S_0 = -1$,
     $I_0 = \delta_0$, $\beta \equiv -1$, $\nu \equiv 0$ blows up at $t = 1$;
     `prop_4_1_unrestricted_sign_blowup`).
   - **Signed viral source and `(OM:bound-s)` localization (`L919–926, L1024`)**: Definition 3.5
     (`def:Euler-LAS`) defines the Euler-LAS scheme only for nonnegative measure sources
     $s[\mu, x] \in \mathcal{M}(\mathbb{R}^n)$, whereas the viral source $\big(\frac{S}{N}\beta - \nu\big)I$
     is signed whenever $\frac{S}{N}\beta < \nu$ (e.g., $S = 0$, $\nu > 0$); moreover, boundedness of
     $\beta$ and $\nu$ (`L1024`) implies `(OM:bound-s)` only on bounded sets rather than globally.
     On the physical domain ($N > 0$, $S \ge 0$, $R \ge 0$, $\beta \ge 0$, $\nu \ge 0$), Proposition 4.1
     (`proposition_4_1`, `proposition_4_1_nonvacuity`) resolves both points via the exponentially
     rescaled nonnegative-source system $J(t) = e^{M_\nu t} I(t)$, $z(t) = e^{-M_\nu t}$ with box
     cutoff $K \ge \mathrm{viralBoxRadius}$, showing that the un-rescaled approximations
     `viralEulerLASCurve` are cutoff-independent for large $K$ and converge uniformly to a unique
     Euler-LAS-compatible viral Lipschitz semigroup.
   - **Integral-Lipschitz bound typo (`L945`)**: The printed inequality
     $|\int \beta\,dI_1 - \int \beta\,dI_2| \le L(\beta) W^g(I_1, I_2) + M(\beta)$ fails for
     large mass differences (`section_4_beta_bound_typo_counterexample`); the sharp bound is
     $\max(L(\beta), M(\beta))\,W^g(I_1, I_2)$ (`section_4_beta_bound_repaired`).
   - **Example 4.4 integral typo (`L1076`)**: The text prints $\int_\mathbb{R} \beta(\alpha)\,dI(t)(\alpha) = \beta(t)$
     omitting the total-mass factor $m(t) = |I(t)|$ (`example_4_4_barycenter_typo_counterexample`);
     the exact identity is $\int_\mathbb{R} \beta(\alpha)\,dI(t)(\alpha) = \beta(t) m(t)$
     (`example_4_4_barycenter_sir`), which produces the printed time-dependent SIR ODEs (`L1081–1083`).
