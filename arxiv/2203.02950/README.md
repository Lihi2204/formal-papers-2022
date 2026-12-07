# Formalization of `arXiv:2203.02950v1` ($n$-Ejection-Collision Orbits in the RTBP and Hill's Problem)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This file documents mathematical statement discrepancies found while formalizing Tere M-Seara,
Mercè Ollé, Óscar Rodríguez, and Jaume Soler, *"Generalised analytical results on
$n$-ejection-collision orbits in the RTBP. Analysis of bifurcations"*, `arXiv:2203.02950v1` (DOI
`10.1007/s00332-022-09873-y`). All counterexamples, amended bounds, and downstream theorems below
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Vanishing Order-6 Velocity Coefficients in Lemma 5

- **Source location**: Lemma  (`main.tex:1510–1539`) and its proof in
  Appendix  (`main.tex:2520–2573`) of `main.tex`
  (`arXiv:2203.02950v1`).
- **Printed statement**: Equations at `main.tex:1530, 1532` (and `main.tex:2567, 2569`) state that
  the order-$\xi^6$ velocity components of $\bm{\mathcal{H}}\{\bm{0}\}(\pi)$ at $\hat{\mathcal{T}}_0^* = \pi$ are
  $$
  \dot{\mathcal{U}}_6^e(\pi) = -\frac{4(-1)^n\mu\cos\theta_0(2\cos^4\theta_0 - 1)}{n}, \qquad
  \dot{\mathcal{V}}_6^e(\pi) = -\frac{4(-1)^n\mu\sin\theta_0(2\sin^4\theta_0 - 1)}{n}.
  $$
- **Note**: By `main.tex:2551–2553`, the third and fourth components of
  $X^{-1}(\hat{\mathcal{T}})\bm{\mathcal{F}}_1(\bm{\mathcal{U}}_0^e(\hat{\mathcal{T}}))$ at
  order $\xi^6$ are multiples of $24\cos(n\hat{\mathcal{T}})\sin^5(n\hat{\mathcal{T}})$. For
  every positive integer $n \ge 1$, the integral over $[0, \pi]$ vanishes identically:
  $$
  \int_0^\pi 24\cos(n\hat{\mathcal{T}})\sin^5(n\hat{\mathcal{T}})\,d\hat{\mathcal{T}}
  = \left[\frac{4}{n}\sin^6(n\hat{\mathcal{T}})\right]_0^\pi = 0.
  $$
  Since the first two components of $X^{-1}(\hat{\mathcal{T}})\bm{\mathcal{F}}_1(\bm{\mathcal{U}}_0^e(\hat{\mathcal{T}}))$
  have $\sin^6(n\hat{\mathcal{T}})$ (yielding the nonzero position coefficients
  $\mathcal{U}_6^e(\pi), \mathcal{V}_6^e(\pi)$ via $\sin(n\pi) = 0, \cos(n\pi) = (-1)^n$ in the
  position rows of $X(\pi)$), and the velocity rows of $X(\pi)$ couple the third and fourth integral
  components diagonally with $\cos(n\pi) = (-1)^n$ and the first two components with
  $n\sin(n\pi) = 0$, the exact order-$\xi^6$ velocity coefficients are
  $\dot{\mathcal{U}}_6^e(\pi) = \dot{\mathcal{V}}_6^e(\pi) = 0$.
- **Machine-checked refutation**:
  - `Papers.arxiv_2203_02950.lemma5_source_velocity_coeff_eval`
    (`Papers/arxiv_2203_02950/FirstIterationAsymptotics.lean`) evaluates the printed formula for
    $\dot{\mathcal{U}}_6^e(\pi)$ at $\mu = 1/2 \in (0, 1)$, $n = 1$, $\theta_0 = 0$ to $2 \neq 0$.
  - `Papers.arxiv_2203_02950.not_lemma5_source_velocity_coeff`
    (`Papers/arxiv_2203_02950/FirstIterationAsymptotics.lean`) proves under standard Lean axioms
    that no $\xi_1 > 0$ and $C > 0$ exist satisfying the printed velocity estimate of Lemma 5
    at $\mu = 1/2 \in (0, 1)$, $n = 1$, $\theta_0 = 0$.
- **Adjusted formulation and downstream impact**:
  - `Papers.arxiv_2203_02950.abs_pertOpHRTBP_zero_pi_two_le`,
    `abs_pertOpHRTBP_zero_pi_three_le`, `abs_fullEjectionRTBP_pi_two_sub_le`, and
    `abs_fullEjectionRTBP_pi_three_sub_le` (along with the Hill counterparts
    `abs_pertOpHHill_zero_pi_two_le`, `abs_pertOpHHill_zero_pi_three_le`,
    `abs_fullEjectionHill_pi_two_sub_le`, `abs_fullEjectionHill_pi_three_sub_le`) establish the
    sharp $O(\mu |\xi|^8)$ velocity remainder around $0$ (respectively around
    $\dot{\mathcal{U}}_0^e(\pi), \dot{\mathcal{V}}_0^e(\pi)$), while
    `abs_pertOpHRTBP_zero_pi_zero_sub_le` and `abs_pertOpHRTBP_zero_pi_one_sub_le` confirm the
    printed position coefficients $\mathcal{U}_6^e(\pi), \mathcal{V}_6^e(\pi)$.
  - All downstream analytical results (minimum-distance time Lemma 6 at `main.tex:1553–1560`,
    angular-momentum Lemma 7 at `main.tex:1636–1641`, Theorems 1–2, Corollaries 8.1–8.2, and the
    Section 8 periodic continuations) remain completely valid because
    $\mathcal{U}_0^e(\pi) = \mathcal{V}_0^e(\pi) = 0$, so $\dot{\mathcal{U}}_6^e(\pi)$ and
    $\dot{\mathcal{V}}_6^e(\pi)$ drop out of the order-$\xi^6$ inner product and angular momentum
    at $\hat{\mathcal{T}}_0^* = \pi$.

## Source & Attribution

- **Title**: *Generalised analytical results on $n$-ejection-collision orbits in the RTBP. Analysis of bifurcations*
- **Author(s)**: Tere M-Seara, Mercè Ollé, Óscar Rodríguez, Jaume Soler
- **Copyright**: Copyright © 2022 Tere M-Seara, Mercè Ollé, Óscar Rodríguez, Jaume Soler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.02950 (`arXiv:2203.02950`, formalized version `arXiv:2203.02950v1`); DOI: https://doi.org/10.1007/s00332-022-09873-y; arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, lemmas, corollaries, non-vacuity witnesses, and the Lemma 5
counterexample in `Papers.arxiv_2203_02950` (and the supporting planar RTBP, Hill, and
Levi-Civita infrastructure in `PaperLib.Dynamics.NBody`) are proved in Lean 4 (`v4.36.0`)
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom
axioms and zero external `megatheorem`s.

- **Analytical scope covered**:
  - Synodic planar RTBP and Hill equations, Jacobi integrals, Hill regions, time-reversal
    reflection/swap symmetries, planar Levi-Civita regularization, Sundman time reparametrization,
    and bidirectional collision-to-collision trajectory correspondence (`PaperLib.Dynamics.NBody`).
  - Definition of synodic $n$-ejection-collision ($n$-EC) orbits (`defECO`, `main.tex:439–441`) and
    **Lemma 1** (`caraceco`, `main.tex:645–681`): Hill-lobe energy confinement derived directly from
    large Jacobi constants $C \ge 3\mu + 16(1 - \mu)^{2/3}$ / $K \ge 16$ (and $C \ge 3\mu + 144(1-\mu)^{2/3}$ /
    $K \ge 144$), unconstrained scaled characterizations, pure synodic radial-minimum non-collision
    bounds, end-to-end regularized/pushforward EC characterizations, and bidirectional
    `IsRTBP_nEC_Orbit` / `IsHill_nEC_Orbit` equivalences (`SynodicOrbits.lean`).
  - **Theorem 1** (`maintheoremN`, `main.tex:488–496`) and **Theorem 2** (`th:maintheorem2`,
    `main.tex:500–502`): exact existence and uniqueness of four distinct synodic $n$-EC orbits around
    the first primary for every $\mu \in (0, 1)$, $n \ge 1$, and Jacobi constant
    $C = 3\mu + Ln^{2/3}(1-\mu)^{2/3}$ with $L \ge \hat{L} = 10^{12}$ (respectively
    $K \ge \hat{K}(n) = 10^{12} n^{2/3}$), together with their $x$-reflection self-symmetry
    ($m = 0, 2$) and mutual pairing ($m = 1, 3$) and $O(1/L)$ angle localization. Theorem 2 is
    proved rigorously as an immediate consequence of Theorem 1 rather than via the Section 5 formal
    power-series construction.
  - All Section 7 and Appendix A–C analytical lemmas: fundamental matrix $X(\theta_0, \hat{\mathcal{T}})$
    (`le:X`), Duhamel remainder bounds (`lemma_G0i`, `lemma_G1`), Banach contraction fixed-point
    theorems (`Hfitatlema`, `le:LipschitzLema`, `le:fixpont`), repaired first-iteration asymptotics
    at $\hat{\mathcal{T}}_0^* = \pi$ (`le:H0`, `app:Lema5`), minimum-distance return time Lemma 6
    (`main.tex:1553–1560`), angular-momentum Lemma 7 (`main.tex:1636–1641`), four-root counting,
    and interior collision exclusion.
  - **Section 8 Hill problem results**: Corollary 8.1 (`main.tex:1732–1741`), Corollary 8.2
    (`cor:thFort`, `main.tex:1821–1823`), and global $T$-periodic and $2T$-periodic regularized
    and synodic EC continuations at axis-aligned ejection directions (`main.tex:1844–1850`).
- **Formalization note and correspondence notes**:
  - The printed order-$\xi^6$ velocity coefficients $\dot{\mathcal{U}}_6^e(\pi), \dot{\mathcal{V}}_6^e(\pi)$
    in Lemma 5 (`le:H0`, `main.tex:1530, 1532, 2567, 2569`) actually vanish identically (`0`); see
    `## Formalization Notes` for the machine-checked counterexample
    `Papers.arxiv_2203_02950.not_lemma5_source_velocity_coeff`, amended estimates, and why all
    downstream results remain valid.
  - At `main.tex:495`, the family labels are listed in the order $\alpha_n, \gamma_n, \beta_n, \delta_n$
    with increasing $\theta_0$, whereas Section 5 (`main.tex:859–861`) and Section 8
    (`main.tex:1749`, Figure 11) pair the self-$x$-symmetric roots $m = 0, 2$ with $\gamma_n, \alpha_n$
    and the mutually $x$-symmetric pair $m = 1, 3$ with $\delta_n, \beta_n$.
- **Numerical and heuristic sections outside formalization**:
  - Section 5 formal power-series derivation (`\eqref{SistemaSerie}`–`\eqref{Maordre10}`),
    Section 6 (, `main.tex:883–1040`, order-10 truncation and numerical bifurcation
    diagrams in Figures 3–9), and the numerical continuation/bifurcation plots in Section 8
    (Figures 11–15, `main.tex:1761–1875`) are numerical and heuristic explorations containing no
    numbered analytical theorems and are not formalized.

## Main Theorems and Non-Vacuity Witnesses

- `Papers.arxiv_2203_02950.rtbp_uniform_four_nEC_orbits` — **Theorem 1** (`maintheoremN`,
  `main.tex:488–496`).
- `Papers.arxiv_2203_02950.rtbp_perN_four_nEC_orbits` — **Theorem 2** (`th:maintheorem2`,
  `main.tex:500–502`).
- `Papers.arxiv_2203_02950.exists_four_rtbp_oneEC_orbits_half_mass` — Non-vacuity instantiation at
  $\mu = 1/2$, $n = 1$, $L = 10^{12}$.
- `Papers.arxiv_2203_02950.hill_uniform_exactly_four_nEC_orbits` — **Corollary 8.2**
  (`cor:thFort`, `main.tex:1821–1823`).
- `Papers.arxiv_2203_02950.hill_perN_exactly_four_nEC_orbits` — **Corollary 8.1**
  (`main.tex:1732–1741`).
- `Papers.arxiv_2203_02950.exists_four_hill_oneEC_orbits_benchmark` — Hill non-vacuity witness at
  $n = 1$, $K = 10^{12}$.
- `Papers.arxiv_2203_02950.hill_periodic_ec_self_symmetric` and
  `Papers.arxiv_2203_02950.hill_periodic_ec_pair` — Section 8 global $T$-periodic and
  $2T$-periodic Hill EC continuations (`main.tex:1844–1850`).
- `Papers.arxiv_2203_02950.rtbp_ejection_angMom_ne_zero_of_isLocalMin`,
  `Papers.arxiv_2203_02950.hill_ejection_angMom_ne_zero_of_isLocalMin`,
  `Papers.arxiv_2203_02950.IsRTBPLeviCivitaSolutionOn.pushOrbit_isEC_iff_isLocalMin_and_angMom_eq_zero`,
  `Papers.arxiv_2203_02950.IsHillLeviCivitaSolutionOn.pushOrbit_isEC_iff_isLocalMin_and_angMom_eq_zero`,
  `Papers.arxiv_2203_02950.rtbp_synodic_ec_orbit_has_angMom_tendsto_zero`,
  `Papers.arxiv_2203_02950.hill_synodic_ec_orbit_has_angMom_tendsto_zero`,
  `Papers.arxiv_2203_02950.isRTBP_nEC_Orbit_rtbpOrbitFromAngle_iff_angMomFn_eq_zero`, and
  `Papers.arxiv_2203_02950.isHill_nEC_Orbit_hillOrbitFromAngle_iff_angMomFn_eq_zero` — **Lemma 1**
  (`caraceco`, `main.tex:645–681`) physical Hill-lobe energy confinement and bidirectional
  ejection-collision characterizations.
- `Papers.arxiv_2203_02950.not_lemma5_source_velocity_coeff` and
  `Papers.arxiv_2203_02950.lemma5_source_velocity_coeff_eval` — Lemma 5 (`le:H0`) velocity
  counterexample.

## Module Map

### Shared Foundations (`PaperLib/Dynamics/NBody/`)
- `PaperLib/Dynamics/NBody/RestrictedThreeBody.lean` — Synodic planar RTBP and Hill ODEs, Jacobi
  constants, Hill regions, Lagrange/Hill equilibria, and the $\mu \to 1^-$ scaling limit.
- `PaperLib/Dynamics/NBody/LeviCivitaMap.lean` — Planar Levi-Civita squaring map, half-angle
  lifts, Sundman integrability, time-change homeomorphism, and closed-interval $C^2$ extension.
- `PaperLib/Dynamics/NBody/LeviCivitaRegularization.lean` — Regularized RTBP and Hill systems,
  energy conservation, dihedral symmetries, and Hill confinement.
- `PaperLib/Dynamics/NBody/LeviCivitaCorrespondence.lean` — Bidirectional pushforward and lift
  between regularized and synodic collision-to-collision trajectories.

### Paper Modules (`Papers/arxiv_2203_02950.lean` and `Papers/arxiv_2203_02950/`)
- `Papers/arxiv_2203_02950.lean` — Top-level module re-exporting all 24 submodules.
- `DiskBoundLip.lean` — Rationalized radical Taylor bounds and disk bounded-Lipschitz combinators.
- `ScaledPerturbation.lean` — Scaled secondary distance $R_2$ and perturbation expansions $\bm{\mathcal{F}}_1$, $\bm{F}_{1,\mathrm{lead}}$.
- `TorqueIdentity.lean` — Modified angular-momentum torque conservation identity and bounds.
- `ArchPrecession.lean` — Single-arch torque integrals and multi-arch precession separation.
- `RootSymmetryEngine.lean` — Analytical implicit-root, $\sin(4\theta_0)$ four-root counting, and dihedral involution engines.
- `OscillatoryMaxima.lean` — Oscillatory $n$-maxima and global $n$-th collision-time uniqueness criteria.
- `UnperturbedFlow.lean` — Closed-form unperturbed synodic two-body flow and ejection orbits $\bm{\mathcal{U}}_0^e$.
- `UnperturbedVariational.lean` — Linearized system $D\bm{\mathcal{F}}_0$, weighted Banach norm $\|\cdot\|_\chi$, and fundamental matrix $X$ (`le:X`).
- `VariationalBounds.lean` — Fundamental matrix bounds, Duhamel operator, and $\bm{\mathcal{G}}_0$ estimates (`lemma_G0i`).
- `ScaledLeviCivita.lean` — Scaled synodic RTBP/Hill vector fields, ODE solution predicates, and symmetries.
- `ScalingCorrespondence.lean` — Bidirectional equivalence between scaled and regularized Levi-Civita systems.
- `EjectionCollisionCharacterization.lean` — Scaled ODE uniqueness, Hill-lobe energy confinement, and scaled/physical synodic angular-momentum collision characterizations (`caraceco`).
- `FixedPointPerturbation.lean` — Operators $\bm{\mathcal{G}}, \bm{\mathcal{H}}$, Lipschitz bounds (`lemma_G1`, `Hfitatlema`, `le:LipschitzLema`), and Banach fixed point (`le:fixpont`).
- `FirstIterationAsymptotics.lean` — Deck $\pi$-antiperiodicity, co-rotating Lipschitz bounds, amended Lemma 5 (`le:H0`), and Lemma 5 counterexample.
- `RadialAsymptotics.lean` — Radial squared-distance asymptotics and co-rotating angle-Lipschitz bounds.
- `MinimumTimeAsymptotics.lean` — Minimum-distance time $\hat{\mathcal{T}}^*$ (Lemma 6) and oscillatory radial structure.
- `ArchSplitting.lean` — Exact arch-splitting decomposition and perturbed torque integral bounds.
- `AngularMomentumAsymptotics.lean` — Angular-momentum expansion at $\hat{\mathcal{T}}^*$ (Lemma 7) and four-root counting on $[0, \pi)$.
- `InteriorCollisionExclusion.lean` — Terminal collision and interior collision exclusion on $(0, \hat{\mathcal{T}}^*)$.
- `SynodicOrbits.lean` — Synodic $n$-EC predicates (`defECO`), `uniformLHat = 10¹²`, and bidirectional ejection-collision classification.
- `SymmetryPairing.lean` — Involution pairing, open-cone orbit distinctness, and asymmetry proofs.
- `MainTheorems.lean` — Main RTBP Theorems 1 and 2 and non-vacuity witness.
- `PeriodicContinuation.lean` — Interval gluing, global periodic extension, and Levi-Civita symmetry transport.
- `HillCorollaries.lean` — Section 8 Hill Corollaries 8.1 and 8.2, non-vacuity witness, and periodic Hill EC continuation theorems.
