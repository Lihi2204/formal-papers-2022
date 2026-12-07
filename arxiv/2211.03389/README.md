# A Role of Potential on $L^2$-Estimates for Some Evolution Equations (`arXiv:2211.03389v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ryo Ikehata, *A role of potential on $L^{2}$-estimates for some evolution equations* (`arXiv:2211.03389v1`, 2022-11-07), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A role of potential on L^{2}-estimates for some evolution equations*
- **Author(s)**: Ryo Ikehata
- **Copyright**: Copyright © 2022 Ryo Ikehata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.03389 (`arXiv:2211.03389v1`, 2022-11-07); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint (`main.tex`, compiled lines 1–617 up to `\end{document}`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization establishes seven of the eight main theorems verbatim (Theorems 1.1, 1.2, 1.3, 1.5, 1.6, 1.7, and 1.8), both sharp repaired formulations of Theorem 1.4, all four intermediate damped-wave multiplier lemmas (Lemmas 3.1–3.4), all four benchmark potential examples (Examples 1–4), and the `L¹`-comparison statements (Remark 1.2) from the compiled source `main.tex` (compiled lines 1–617 up to `\end{document}`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems. Two compiled-source statement discrepancies—unguarded `closure Ω` support in Theorem 1.4 (`main.tex:167–174`) when `volume (frontier Ω) > 0`, and the missing `1 / 2` prefactor in the Section 4 heat-dissipation display (`main.tex:448`)—are refuted as literally written in `BoundaryErrata.lean` and proved under sharp repaired hypotheses in `DampedWave.lean` and `HeatPlate.lean` (see `## Formalization Notes` below):

- **Formalized**:
  - **Shared carriers & solution well-posedness (`Defs.lean`)**: Euclidean spaces `EuclideanSpace ℝ (Fin n)`, bounded continuous potentials `Space n →ᵇ ℝ`, `L²(ℝⁿ)`, Sobolev spaces `H¹(ℝⁿ)` and `H²(ℝⁿ)`, equivalence between measure-theoretic essential support `essSupportL2` and distributional support `Distribution.dsupport (l2Distribution f)`, weighted Cauchy–Schwarz and Young absorption inequalities (`invPotentialIntegral`, `invPotentialNorm`), and global existence and uniqueness on `[0, ∞)` for weak solutions of the wave, damped wave, and biharmonic plate equations (`SecondOrderEvolution`) as well as classical `C([0, ∞); L²) ∩ C¹((0, ∞); L²) ∩ C((0, ∞); H²)` solutions of the parabolic potential heat equation (`PotentialParabolic`).
  - **Undamped potential wave equation (`WavePotential.lean`)**: exact mechanical energy conservation, global uniform-in-time `L²` boundedness (`C = √2`, Theorem 1.1), explicit instantiations for Klein–Gordon (`V(x) = m²`, Example 1), Gaussian (`V(x) = e^{-‖x‖²}`, Example 2), and algebraic (`V(x) = (1 + ‖x‖²)^{-α/2}`, Example 3) potentials, open-set localized `L²` boundedness (Theorem 1.2, in both essential-support and distributional-support forms) with small-ball specialization `B_ε` (Example 4), and an `n = 1` joint non-vacuity witness with a compactly supported potential.
  - **Damped potential wave equation (`DampedWave.lean`)**: unweighted energy dissipation and equipartition bounds (`I₀`, Lemma 3.1), `(1 + s)`-weighted equipartition (Lemma 3.2) and `(1 + t)²`-weighted energy / `(1 + t)`-weighted `L²` reductions (Lemma 3.3), time-primitive elliptic absorption (Lemma 3.4), global algebraic decay `(1 + t)² E(t) = O(1)` and `(1 + t)‖u(t)‖² = O(1)` (Theorem 1.3), the `L¹` bound for `V ∈ L¹(ℝⁿ)` together with its `L²(ℝ) \ L¹(ℝ)` sharpness counterexample (`(1 + |x|)⁻¹`, Remark 1.2), both repaired localized fast-decay theorems for Theorem 1.4 (`dampedWave_fast_decay_localized` assuming `volume (frontier Ω) = 0` with `closure Ω` support, and `dampedWave_fast_decay_open_support` / `dampedWave_fast_decay_open_support_dsupport` for arbitrary open `Ω` with `Ω` support), and a joint intended-domain non-vacuity witness for every `n ≥ 1`.
  - **Heat and biharmonic plate equations (`HeatPlate.lean`)**: instantaneous `L²` norm-squared dissipation `d/dt ‖u(t)‖² = -2(‖∇u(t)‖² + ∫ V|u(t)|²)`, monotonicity of `‖u(t)‖²`, weighted `(1 + t)‖u(t)‖²` decay via unique `H²` lifting of the Bochner time primitive, global and localized `O((1 + t)⁻¹)` `L²` decay for the potential heat equation (Theorems 1.5 and 1.6), full proofs of energy conservation, time-primitive absorption, and global and localized uniform `L²` boundedness (`C = 2`) for the potential plate equation (Theorems 1.7 and 1.8, both stated without proof in the source preprint), and `n = 1` joint non-vacuity witnesses for both equations.
  - **Source discrepancies & counterexamples (`BoundaryErrata.lean`)**: constructive 1D open dense set of measure `≤ 1/2` with positive-measure frontier and a Banach–Steinhaus single-datum counterexample refuting unguarded `closure Ω` support in the localized damped-wave decay theorem (Theorem 1.4), plus Gaussian and smooth `C₀^∞` test-function counterexamples refuting the literal factor-`1` display equation in Section 4 (`main.tex:448`).
- **Commentary remarks outside formal theorem scope**: Informal literature comparisons (Remarks 1.1 and 1.3–1.7, discussing variable damping `a(x) u_t` without explicit constants, Nakao's exponential estimates, Hardy inequalities in exterior domains, D'Ancona–Pierfelice dispersive estimates, Levandosky's plate estimates, and damped plate equations left as a reader's exercise) are bibliographic commentary and do not carry formal theorem statements.

## Formalization Notes

Two compiled statements in `main.tex` (`arXiv:2211.03389v1`) require minor repairs when formalized literally; both are refuted under standard Lean axioms in `Papers/arxiv_2211_03389/BoundaryErrata.lean` and proved under sharp repaired hypotheses in `DampedWave.lean` and `HeatPlate.lean`. All other compiled theorems (Theorems 1.1–1.3 and 1.5–1.8) and intermediate lemmas and estimates (Lemmas 3.1–3.4 and (4.1)) hold on their stated domains and are formalized in full with no omitted downstream results.

### Note 1 — Localized Damped Wave Theorem (Theorem 1.4): Support in $\overline{\Omega}$ Requires Null Frontier or Interior Support

- **Source citation**: `main.tex:167–174` (`arXiv:2211.03389v1`, Theorem 1.4), which assumes $\Omega \subset \mathbb{R}^n$ is open, $V \in BC(\mathbb{R}^n)$ with $V(x) > 0$ on $\Omega$ and $V(x) \ge 0$ on $\mathbb{R}^n$, $\mathrm{supp}(u_1 + u_0) \subset \overline{\Omega}$, and $L_0^2 := \int_\Omega |u_1(x) + u_0(x)|^2 / V(x)\,dx < +\infty$. (Compare the companion localized Theorems 1.2, 1.6, and 1.8 at `main.tex:122`, `main.tex:206`, and `main.tex:250`, which assume $\mathrm{supp}\,u_1 \subset \Omega$ or $\mathrm{supp}\,u_0 \subset \Omega$ rather than $\overline{\Omega}$.)
- **Mathematical observation & counterexample**: Absorbing $(u_1 + u_0, v(t))$ via $L_0^2 = \int_\Omega |u_1 + u_0|^2 / V\,dx$ requires $u_1 + u_0 = 0$ almost everywhere outside $\Omega$. When $\Omega \subset \mathbb{R}^n$ is merely open, $\partial\Omega = \overline{\Omega} \setminus \Omega$ can have positive Lebesgue measure, leaving $u_1 + u_0$ unconstrained on $\partial\Omega$ where $V$ may vanish and $L_0^2 = 0$. On $\mathbb{R}^1$, taking a dense open union of balls $\Omega = \bigcup_{k=0}^\infty B(q_k, 2^{-(k+4)})$ (`errataOpenSet`, $\mathrm{vol}(\Omega) \le 1/2$, $\overline{\Omega} = \mathbb{R}^1$) and $V(x) = \min(\mathrm{dist}(x, \Omega^c), e^{-|x|^2})$ (`errataPotential`), Banach–Steinhaus applied to the closed subspace $\{f \in L^2(\mathbb{R}^1) \mid f = 0\text{ a.e. on }\Omega\}$ yields a single initial datum $(0, u_1)$ with $\mathrm{supp}(u_1 + u_0) \subseteq \overline{\Omega}$ and $L_0^2 = 0$ whose weak solution admits no $C > 0$ satisfying $(1 + t)\|u(t)\|^2 \le C(\|u_0\|^2 + \|u_1\|^2 + \|\nabla u_0\|^2 + L_0^2)$ for all $t \ge 0$.
- **Lean 4 counterexamples (`BoundaryErrata.lean`)**:
  - `Papers.arxiv_2211_03389.errataOpenSet`, `Papers.arxiv_2211_03389.errataPotential`, `Papers.arxiv_2211_03389.volume_frontier_errataOpenSet_ne_zero`
  - `Papers.arxiv_2211_03389.exists_dampedWave_unguarded_closure_counterexample`
  - `Papers.arxiv_2211_03389.not_dampedWave_unguarded_closure_uniform_decay`
  - `Papers.arxiv_2211_03389.not_dampedWave_fast_decay_localized_without_frontier_null`
- **Repaired theorems (`DampedWave.lean`)**:
  1. `Papers.arxiv_2211_03389.dampedWave_fast_decay_localized`: retains `essSupportL2 (u₁ + w1pValueL2 u₀) ⊆ closure Ω` under the additional boundary regularity hypothesis `volume (frontier Ω) = 0`.
  2. `Papers.arxiv_2211_03389.dampedWave_fast_decay_open_support` and `Papers.arxiv_2211_03389.dampedWave_fast_decay_open_support_dsupport`: keep an arbitrary open set `Ω` and replace `closure Ω` by `Ω` (matching Theorems 1.2, 1.6, and 1.8).

### Note 2 — Section 4 Heat-Equation Dissipation Display (`main.tex:448`): Missing Factor $1/2$

- **Source citation**: `main.tex:447–448` (`arXiv:2211.03389v1`, Section 4, proof of Theorems 1.5 and 1.6), which writes $\frac{d}{dt}\|u(t,\cdot)\|^2 + \|\nabla u(t,\cdot)\|^2 + \int_{\mathbb{R}^n} V(x)|u(t,x)|^2\,dx = 0$ for $t > 0$.
- **Mathematical observation & counterexample**: Since $(u_t, u) = \frac{1}{2}\frac{d}{dt}\|u(t,\cdot)\|^2$, integrating $u_t - \Delta u + V(x)u = 0$ against $u$ gives $\frac{1}{2}\frac{d}{dt}\|u(t,\cdot)\|^2 + \|\nabla u(t,\cdot)\|^2 + \int_{\mathbb{R}^n} V(x)|u(t,x)|^2\,dx = 0$, i.e., $\frac{d}{dt}\|u(t,\cdot)\|^2 = -2\bigl(\|\nabla u(t,\cdot)\|^2 + \int_{\mathbb{R}^n} V(x)|u(t,x)|^2\,dx\bigr)$. The display at `main.tex:448` omits the prefactor `1/2` (equivalently factor `2`), so its left-hand side is strictly negative whenever $u(t) \ne 0$ and $V > 0$. Downstream steps (`main.tex:451–457`, (4.1)) only use $\frac{d}{dt}\|u(t,\cdot)\|^2 \le 0$ and hold verbatim.
- **Lean 4 counterexamples (`BoundaryErrata.lean`) & repaired theorem (`HeatPlate.lean`)**:
  - `Papers.arxiv_2211_03389.exists_heat_factor_one_dissipation_counterexample` and `Papers.arxiv_2211_03389.exists_heat_factor_one_dissipation_testFunction_counterexample` construct 1D solutions with $V \equiv 1$ and nonzero initial data (both an $H^2$ Gaussian datum and a smooth compactly supported $C_0^\infty(\mathbb{R}^1)$ test function) where the factor-`1` sum is strictly negative at some $t > 0$.
  - `Papers.arxiv_2211_03389.heat_norm_sq_dissipation` proves the exact identity `d/dt ‖u(t)‖² = -2(‖∇u(t)‖² + ∫ V(x)|u(t,x)|² dx)` for all $t > 0$, yielding `heat_norm_sq_antitoneOn` and `heat_weighted_l2_le`.

## Section-to-Module Map

| Source section | Lean module | Key declarations |
| :--- | :--- | :--- |
| §1 Setup, Notation, Cauchy Problems | `Papers/arxiv_2211_03389/Defs.lean` | `Space`, `BoundedPotential`, `L2Space`, `H1Space`, `H2Space`, `essSupportL2`, `dsupport_l2Distribution_eq`, `invPotentialIntegral`, `invPotentialNorm`, `abs_inner_le_invPotentialIntegral_add_quarter`, `IsWaveWeakSolution`, `IsDampedWaveWeakSolution`, `IsHeatClassicalSolution`, `IsPlateWeakSolution` |
| §1 Theorems 1.1, 1.2, Examples 1–4; §2 Proof | `Papers/arxiv_2211_03389/WavePotential.lean` | `wave_energy_conservation`, `existsUnique_wave_weak_solution`, `waveTimePrimitive_energy_eq`, `wave_l2_bound_global`, `kleinGordon_wave_l2_bound`, `gaussian_wave_l2_bound`, `algebraic_wave_l2_bound`, `wave_l2_bound_localized`, `wave_l2_bound_small_ball`, `smallBall_wave_nonvacuous_dim_one` |
| §1 Theorems 1.3, 1.4, Remark 1.2; §3 Damped waves (Lemmas 3.1–3.4) | `Papers/arxiv_2211_03389/DampedWave.lean` | `existsUnique_dampedWave_weak_solution`, `dampedWave_energy_dissipation`, `dampedWave_norm_and_energy_integral_le`, `dampedWave_weighted_stiffness_and_velocity_le`, `dampedWave_quadratic_energy_and_linear_l2_le`, `dampedWave_integral_l2_sq_le`, `dampedWave_fast_decay_global`, `dampedWave_l1_norm_le_of_integrable_potential`, `exists_dampedWave_finite_K0_not_integrable_l1`, `dampedWave_fast_decay_localized`, `dampedWave_fast_decay_open_support`, `exists_localized_dampedWave_nonvacuous` |
| §1 Theorems 1.5–1.8; §4 Heat equations | `Papers/arxiv_2211_03389/HeatPlate.lean` | `existsUnique_heat_classical_solution`, `heat_norm_sq_dissipation`, `heat_weighted_l2_le`, `heat_timePrimitive_w22_identity`, `heat_l2_decay_global`, `heat_l2_decay_localized`, `plate_energy_conservation`, `existsUnique_plate_weak_solution`, `plate_timePrimitive_energy_eq`, `plate_l2_bound_global`, `plate_l2_bound_localized`, `exists_heat_and_plate_global_nonvacuous_dim1`, `exists_heat_and_plate_localized_nonvacuous_dim1` |
| §1 Theorem 1.4 & §4 heat dissipation discrepancy | `Papers/arxiv_2211_03389/BoundaryErrata.lean` | `errataOpenSet`, `errataPotential`, `exists_dampedWave_unguarded_closure_counterexample`, `not_dampedWave_unguarded_closure_uniform_decay`, `not_dampedWave_fast_decay_localized_without_frontier_null`, `exists_heat_factor_one_dissipation_counterexample`, `exists_heat_factor_one_dissipation_testFunction_counterexample` |
| Umbrella export | `Papers/arxiv_2211_03389.lean` | Re-exports all five paper modules |

## Verification

```bash
lake build \
  PaperLib.Analysis.PDE.SecondOrderEvolution \
  PaperLib.Analysis.PDE.SobolevGreen \
  PaperLib.Analysis.PDE.PotentialParabolic
lake exe runLinter --no-build \
  PaperLib.Analysis.PDE.SecondOrderEvolution \
  PaperLib.Analysis.PDE.SobolevGreen \
  PaperLib.Analysis.PDE.PotentialParabolic
lake env .lake/build/bin/module-system Papers.arxiv_2211_03389 \
  PaperLib.Analysis.PDE.SecondOrderEvolution \
  PaperLib.Analysis.PDE.SobolevGreen \
  PaperLib.Analysis.PDE.PotentialParabolic
```
