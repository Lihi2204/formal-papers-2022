# Single-Spike Solutions to the 1D Shadow Gierer-Meinhardt Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

* **Authors**: Annalisa Iuorio and Christian Kuehn
* **Title**: *Single-spike solutions to the 1D shadow Gierer-Meinhardt problem*
* **Publication**: *Applied Mathematics Letters* (2022), DOI `10.1016/j.aml.2022.108147`
* **e-Print**: `arXiv:2205.04832v1` (compiled LaTeX source: `Arxiv_IK.tex`)

## Source & Attribution

- **Title**: *Single-spike solutions to the 1D shadow Gierer-Meinhardt problem*
- **Author(s)**: Annalisa Iuorio, Christian Kuehn
- **Copyright**: Copyright © 2022 Annalisa Iuorio, Christian Kuehn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.04832 (`arXiv:2205.04832v1`); DOI: https://doi.org/10.1016/j.aml.2022.108147; arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

Every formalizable theorem, calculation, PDE/ODE verification, and asymptotic statement in Sections
1–3 of the compiled source (`Arxiv_IK.tex`, `arXiv:2205.04832v1`, lines 1–235, strictly excluding
commented-out draft blocks) is proved unconditionally under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

* **Covered results**: Section 1–2 Neumann and whole-line shadow Gierer-Meinhardt PDEs, `n`-D
  radial Laplacian extra term $\frac{n-1}{\rho}u'$ (and its vanishing for $n = 1$), generalized
  hyperbolic ansatz and parameter balancing leading to $u_s(\rho)$ and $u_s(x)$, special $p = 2$
  $\mathrm{sech}^2$ reduction, unimodal regularity and decay at $\pm\infty$, finite-domain Neumann
  boundary asymptotics on $[-L, L]$, Section 3 first-order shooting system, global shooting
  trajectories on $\mathbb{R}$, energy conservation and positivity traps, repaired asymptotic
  uniqueness (including direct uniqueness for Eq. (3)), and Figure 1 (`p = 2, 3, 4`)
  analytical/shooting comparisons.
* **Not modeled**: Section 3 remarks describing Mathematica `NDSolve` (LSODA + Newton) numerical
  simulations used to plot the discrete circle markers in Figure 1 are not simulated as software
  runs; instead, the exact continuous shooting trajectories (`Papers.arxiv_2205_04832.shootU`,
  `Papers.arxiv_2205_04832.shootV`) and analytical comparisons for `p = 2, 3, 4` are proved in
  full.
* **Statement clarifications**: Three literal boundary/uniqueness statements in Sections 1–3 are
  accompanied by explicit Lean counterexamples and proved sharp repairs under
  `## Formalization Notes` below.

## Formalization Notes

Three literal statements in the compiled LaTeX source (`Arxiv_IK.tex`,
`arXiv:2205.04832v1`) fail as written on finite domains or finite intervals, and each is formalized
via an explicit standard-Lean-axioms counterexample together with a proved sharp asymptotic or
rescaled repair (plus standing-hypothesis non-vacuity witnesses such as
`Papers.arxiv_2205_04832.isShadowGMNeumannSol_const_one`,
`Papers.arxiv_2205_04832.isRescaledSpikeODE_const_one`, and
`Papers.arxiv_2205_04832.isSpikeShootingSol_const_one`).

1. **Finite-domain Neumann boundary condition of Eqs. (2) and (12) on `[-L, L]`** (`Arxiv_IK.tex:88–97, 103–107, 168–172`, `arXiv:2205.04832v1`):
   - *Source excerpt*:
     "an explicit expression for inner spike solutions to (1) is only available for $p=2$, where $u(x) = \frac{3}{2}\,\mathrm{sech}^2(\frac{x}{2\varepsilon})$" and "we have that $u(x) = \left(\frac{1+\cosh((1-p)(|x-x^\ast|/\varepsilon))}{1+p}\right)^{\frac{1}{1-p}} =: u_s(x)$."
   - *Mathematical note*: Both `spikeSolX` and `spikeSolP2` solve the elliptic PDE $\varepsilon^2 \Delta u - u + u^p = 0$ and positivity $u > 0$ on all of $\mathbb{R}$ (`Papers.arxiv_2205_04832.isShadowGMWholeLineSol_spikeSolX`, `Papers.arxiv_2205_04832.isShadowGMWholeLineSol_spikeSolP2`, and `Papers.arxiv_2205_04832.IsShadowGMWholeLineSol.on_closedBall_pde_and_pos`). However, `Papers.arxiv_2205_04832.deriv_spikeSolX_eq_zero_iff` shows $u_s'(x) = 0$ iff $x = x^\ast$, so for every $L > 0$ ($-L \neq L$) $u_s'$ cannot vanish at both endpoints $\pm L$.
   - *Counterexamples (`BoundaryAsymptotics.lean`)*: `Papers.arxiv_2205_04832.not_isShadowGMNeumannSol_spikeSolX`, `Papers.arxiv_2205_04832.not_isShadowGMNeumannSol_spikeSolP2`, and `Papers.arxiv_2205_04832.counterexample_boundary_p2` (at $p = 2$, $\varepsilon = 1/10$, $L = 1$, $x^\ast = 0$, proving `deriv (spikeSolP2 (1 / 10)) 1 < 0`).
   - *Repaired theorems (`BoundaryAsymptotics.lean`)*: Sharp exponential bounds (`Papers.arxiv_2205_04832.spikeSolX_le_exp_bound`, `Papers.arxiv_2205_04832.abs_deriv_spikeSolX_le_exp_bound`) and convergence of both Neumann boundary fluxes to $0$ as $L \to +\infty$ and (for $|x^\ast| < L$) as $\varepsilon \to 0^+$ (`Papers.arxiv_2205_04832.tendsto_deriv_spikeSolX_right_atTop`, `Papers.arxiv_2205_04832.tendsto_deriv_spikeSolX_left_atTop`, `Papers.arxiv_2205_04832.tendsto_deriv_spikeSolX_right_eps`, `Papers.arxiv_2205_04832.tendsto_deriv_spikeSolX_left_eps`).

2. **Boundary-spike peak location scaling ($\rho^\ast = L$ vs. $\rho^\ast = L / \varepsilon$)** (`Arxiv_IK.tex:117, 126, 167, 172`, `arXiv:2205.04832v1`):
   - *Source excerpt*:
     "Introducing the rescaled variable $\rho = \frac{x}{\varepsilon}$ ... for boundary spike solutions $\rho^\ast = L$ and $\rho_l = 0$ as $L \to \infty$ ... where $x^\ast = \rho^\ast \varepsilon$."
   - *Mathematical note*: Under $\rho = x / \varepsilon$ and $x^\ast = \rho^\ast \varepsilon$, placing the boundary spike peak at $x^\ast = L$ requires $\rho^\ast = L / \varepsilon$ rather than $\rho^\ast = L$. Setting $\rho^\ast = L$ yields $x^\ast = L\varepsilon \in (0, L)$ for $0 < \varepsilon < 1$ and $L > 0$, giving strictly negative right-boundary derivative $u_s'(L) < 0$.
   - *Counterexamples (`BoundaryAsymptotics.lean`)*: `Papers.arxiv_2205_04832.deriv_spikeSolX_mul_eps_neg`, `Papers.arxiv_2205_04832.not_isShadowGMNeumannSol_spikeSolX_mul_eps`, and `Papers.arxiv_2205_04832.counterexample_boundary_scaling_rescaled` (at $p = 2$, $\varepsilon = 1/10$, $L = 1$).
   - *Repaired theorems (`BoundaryAsymptotics.lean`)*: Exact zero right-boundary Neumann flux under $\rho^\ast = L / \varepsilon$ (`x* = L`) in `Papers.arxiv_2205_04832.deriv_spikeSolX_right_boundary_eq_zero`, `Papers.arxiv_2205_04832.hasDerivWithinAt_spikeSolX_right_boundary`, and `Papers.arxiv_2205_04832.spikeSol_rescaled_boundary_at_peak`, together with exponential decay at $x = 0$ and $x = -L$ (`Papers.arxiv_2205_04832.tendsto_spikeSolX_boundary_origin_atTop`, `Papers.arxiv_2205_04832.tendsto_spikeSolX_boundary_origin_eps`, `Papers.arxiv_2205_04832.tendsto_spikeSolX_boundary_left_atTop`, `Papers.arxiv_2205_04832.tendsto_spikeSolX_boundary_left_eps`, `Papers.arxiv_2205_04832.tendsto_deriv_spikeSolX_boundary_left_atTop`, `Papers.arxiv_2205_04832.tendsto_deriv_spikeSolX_boundary_left_eps`).

3. **Non-uniqueness of shooting trajectories under the finite artificial BC Eq. (15)** (`Arxiv_IK.tex:186–199`, `arXiv:2205.04832v1`):
   - *Source excerpt*:
     "$a \in [u_s(\rho^\ast)-\delta,\,u_s(\rho^\ast)+\delta]$, with $\delta = 0.1$. ... pick the (unique) solution which verifies the artificial boundary condition $u(\rho_l)+v(\rho_l) \leq \eta$, where we fix $\eta = 0.01$."
   - *Mathematical note*: Because Eq. (15) is a strict inequality with $\eta = 0.01 > 0$ at a finite $\rho_l$, whenever $u_s(\rho_l) + u_s'(\rho_l) < \eta$, continuous dependence of Eqs. (13)–(14) on $a$ and Hamiltonian energy trapping on $(0, u_s(\rho^\ast))$ produce an entire open interval $(u_s(\rho^\ast) - \delta', u_s(\rho^\ast))$ of distinct global positive solutions satisfying Eq. (15). Uniqueness holds in the exact asymptotic limits $u(\rho) \to 0$ ($\rho \to \pm\infty$) or $u(\rho) + v(\rho) \to 0$ ($\rho \to +\infty$).
   - *Counterexamples (`ShootingSystem.lean`)*: `Papers.arxiv_2205_04832.exists_interval_shooting_satisfies_artBC` and `Papers.arxiv_2205_04832.not_unique_artBC_at_p2_rho10` (at $p = 2$, $\rho^\ast = 0$, $\delta = 1/10$, $\eta = 1/100$ from the paper, with chosen finite truncation point $\rho_l = 10$).
   - *Repaired uniqueness theorems (`ShootingSystem.lean`)*: `Papers.arxiv_2205_04832.eq_spikeSol_of_tendsto_zero`, `Papers.arxiv_2205_04832.eq_spikeSol_of_isRescaledInnerSpikeSol`, `Papers.arxiv_2205_04832.eq_spikeSol_of_tendsto_zero_atBot`, and `Papers.arxiv_2205_04832.eq_spikeSol_of_tendsto_add_zero`.

## Module Architecture

The formalization lives strictly in `namespace Papers.arxiv_2205_04832`, exported via
`Papers/arxiv_2205_04832.lean`:

1. [`GeneralizedHyperbolic.lean`](Papers/arxiv_2205_04832/GeneralizedHyperbolic.lean) — Generalized hyperbolic functions
   $\cosh_a, \sinh_a$, Pandir–Ulusoy ansatz Eq. (4), far-field decay under
   sign constraints (`line 132`), second-order ODE substitution and rearrangement Eqs. (5)–(6),
   parameter balancing Eqs. (7)–(9), peak amplitude constraint Eq. (10), and parameter-$q$
   cancellation yielding Eq. (11).
2. [`ExplicitSpike.lean`](Papers/arxiv_2205_04832/ExplicitSpike.lean) — Explicit rescaled and original-coordinate profiles
   `spikeSol` (Eq. (11)), `spikeSolX` (Eq. (12)), and `spikeSolP2`
   (Eq. (2)), $C^\infty$ smoothness (`|x - x*|` drops by evenness of $\cosh$), peak
   values, unimodal monotonicity around $\rho^\ast$, whole-line PDE verification on
   `EuclideanSpace ℝ (Fin 1)`, bridge to the planar Hamiltonian ODE library
   `ODE.IsAngularODESol`, and the general $n$-dimensional radial Laplacian formula (`line 126`)
   plus its `n = 1` specialization `laplacian_radial_euclidean_one`.
3. [`BoundaryAsymptotics.lean`](Papers/arxiv_2205_04832/BoundaryAsymptotics.lean) — Canonical finite-domain Neumann BVP
   `IsShadowGMNeumannSol` (Eq. (1)) on $\Omega = [-L, L]$, sharp exponential upper bounds on
   $u_s$ and $u_s'$, finite-domain Neumann refutations for Eqs. (2) and (12),
   repaired exponential boundary-flux convergence as $L \to +\infty$ and $\varepsilon \to 0^+$, and
   analysis of literal boundary-spike scaling ($\rho^\ast = L$) versus repaired boundary scaling
   ($\rho^\ast = L / \varepsilon$).
4. [`ShootingSystem.lean`](Papers/arxiv_2205_04832/ShootingSystem.lean) — First-order planar shooting system
   `IsSpikePlanarODE` / `IsSpikeShootingSol` (Eqs. (13)–(14)), global
   shooting family (`shootCurve`, `shootU`, `shootV`) built from a clamped globally Lipschitz
   vector field via `ODE.globalSolution`, $C^1$ modified potential `clampedEnergyV` yielding a
   global positivity trap on $(0, u_s(\rho^\ast))$, repaired uniqueness under $u(\rho) \to 0$
   ($\rho \to \pm\infty$), direct uniqueness for `IsRescaledInnerSpikeSol`, uniqueness under
   $u(\rho) + v(\rho) \to 0$ ($\rho \to +\infty$), non-uniqueness under finite artificial boundary
   inequality Eq. (15), and Figure 1 peak ordering and shooting witnesses for
   $p \in \{2, 3, 4\}$.

## Section-to-Module Mapping

| Source Location (`Arxiv_IK.tex`) | Mathematical Topic | Lean Declarations (`Papers.arxiv_2205_04832.*`) | Notes |
| :--- | :--- | :--- | :--- |
| Section 1, Eq. (1) (`lines 88–97`) | Shadow GM Neumann BVP on `[-L, L]` | `IsShadowGMNeumannSol`, `isShadowGMNeumannSol_lift_iff`, `isShadowGMNeumannSol_const_one` | Note 1 refutes exact Neumann BCs for `spikeSolX`/`spikeSolP2`; asymptotic limit proved. |
| Section 1, Eq. (2) (`lines 103–107`) | Classical `p = 2` profile `3/2 sech^2(x/(2ε))` | `spikeSolP2`, `isShadowGMWholeLineSol_spikeSolP2`, `not_isShadowGMNeumannSol_spikeSolP2`, `counterexample_boundary_p2` | Exact whole-line PDE solution; exponential Neumann decay on `[-L, L]`. |
| Section 2, Eq. (3) (`lines 117–125`) | Rescaled inner-spike BVP `u'' - u + u^p = 0` | `IsRescaledSpikeODE`, `IsRescaledInnerSpikeSol`, `isRescaledSpikeODE_iff_isAngularODESol`, `isRescaledInnerSpikeSol_spikeSol`, `eq_spikeSol_of_isRescaledInnerSpikeSol` | Connected both to `ODE.IsAngularODESol` and Section 3 uniqueness theorems. |
| Section 2, `line 126` | Higher-`n` radial term `((n-1)/ρ) u'`; boundary scaling `ρ* = L` | `laplacian_lift_fin_one`, `laplacian_radial_euclidean`, `laplacian_radial_euclidean_one`, `deriv_spikeSolX_mul_eps_neg`, `deriv_spikeSolX_right_boundary_eq_zero`, `tendsto_spikeSolX_boundary_origin_atTop` | Radial Laplacian proved for all `n : ℕ` with `n = 1` specialization; Note 2 resolves `ρ* = L` vs `ρ* = L / ε`. |
| Section 2, Eq. (4) (`lines 128–132`) | Generalized hyperbolic ansatz `A / cosh_a^s(ρ)` | `coshGen`, `sinhGen`, `spikeAnsatz`, `coshGen_sq_sub_sinhGen_sq`, `tendsto_spikeAnsatz_atTop`, `tendsto_spikeAnsatz_atBot` | Proves decay under `m > 0`, `q > 0`, `k log a > 0`, `s > 0`. |
| Section 2, Eqs. (5)–(6) (`lines 134–140`) | Direct substitution and factored ODE residual | `hasDerivAt_spikeAnsatz`, `hasSecondDerivAt_spikeAnsatz`, `secondDeriv_sub_add_rpow_spikeAnsatz`, `secondDeriv_sub_add_rpow_spikeAnsatz_rearranged` | Exact algebraic identities for general `(A, a, m, q, k, s)`. |
| Section 2, Eqs. (7)–(9) (`lines 142–157`) | Balancing `s = 2/(p-1)`, `a = e`, `(k, m)` | `spikeAnsatz_balanced_iff`, `spikeAnsatz_forall_ode_iff_km`, `kmA_param_pos_and_m_eq` | Proves bidirectional equivalence for `∀ ρ, u'' - u + u^p = 0`. |
| Section 2, Eqs. (10)–(11) (`lines 158–167`) | Peak condition `u'(ρ*) = 0` and cancellation of `q` | `deriv_spikeAnsatz_eq_zero_iff_A`, `spikeAnsatz_eq_explicit_of_kmA`, `spikeAnsatz_eq_spikeSol`, `spikeSol` | Matches `spikeSol` and shows unimodality (`strictMonoOn_spikeSol`, `strictAntiOn_spikeSol`). |
| Section 2, Eq. (12) (`lines 168–172`) | Original-coordinate formula & `p = 2` reduction | `spikeSolX`, `spikeSolX_eq_spikeSol`, `spikeSolX_two_zero_eq_spikeSolP2`, `isShadowGMWholeLineSol_spikeSolX` | `spikeSolX` is globally `C^∞` and solves the whole-line PDE. |
| Section 3, Step 1 (`lines 179–193`) | First-order system Eqs. (13)–(14) | `IsSpikePlanarODE`, `IsSpikeShootingSol`, `clampedSpikeField`, `shootU`, `shootV`, `isSpikeShootingSol_shoot`, `shoot_at_peak_eq_spikeSol` | Global existence proved via clamped vector field and energy-IVT positivity trap. |
| Section 3, Step 2–3 (`lines 194–199`) | Artificial BC Eq. (15) & shooting selection | `exists_interval_shooting_satisfies_artBC`, `not_unique_artBC_at_p2_rho10`, `eq_spikeSol_of_tendsto_zero`, `eq_spikeSol_of_tendsto_add_zero` | Note 3 refutes uniqueness for finite Eq. (15) and proves asymptotic uniqueness. |
| Section 3, Figure 1 (`lines 202–221`) | Inner & boundary profiles for `p = 2, 3, 4` | `spikeSol_peak_values`, `spikeSol_peak_ordered_fig1`, `fig1_shooting_witnesses` | Proves `u_s(4) < u_s(3) < u_s(2)` and analytical/shooting coincidence for `p = 2, 3, 4`. |
