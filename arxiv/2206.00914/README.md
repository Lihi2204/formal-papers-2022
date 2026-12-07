# Macroscopic Limits of Non-Local Kinetic Descriptions of Vehicular Traffic

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Felisia Angela Chiarello and Andrea Tosin, *Macroscopic limits of non-local kinetic descriptions of vehicular traffic* (`arXiv:2206.00914v2`).

## Source & Attribution

- **Title**: *Macroscopic limits of non-local kinetic descriptions of vehicular traffic*
- **Author(s)**: Felisia Angela Chiarello, Andrea Tosin
- **Copyright**: Copyright © 2022 Felisia Angela Chiarello, Andrea Tosin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.00914 (`arXiv:2206.00914v2`); DOI: https://doi.org/10.3934/krm.2022038; Kinet. Relat. Models, 16(4):540-564, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical results in Sections 2–4 and the concrete model families and analytical identities in Section 5 of `arXiv:2206.00914v2` are formalized and proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or unproven assumptions. Section 5 Monte Carlo simulations and numerical PDE plots (`alg:MC`, `alg:MC2`, Figures 1–12) are outside the scope of theorem formalization, while all analytical formulas and model comparisons in Section 5 (`eq:V1`, `eq:V2`, triangular kernel moments, finite-`ε` momentum balance, and Remark 5.1 reciprocity) are proved. See [Formalization Notes](#formalization-notes) for a minor typographical integration-limit note on `eq:feps-balance.laws-s`.

## Module Overview

- [`Papers/arxiv-2206.00914.lean`](Papers/arxiv_2206_00914/): Top-level umbrella importing all modules below.
- [`Papers/arxiv-2206.00914/Defs.lean`](Papers/arxiv_2206_00914/Defs.lean): Standing assumptions (`ass:B`, `ass:V`, `ass:Psi`), spatial kernel moments (`ℬ₀`, `ℬ₁`), reflected kernel convolution `B̃ * g`, velocity and headway moments, discrete-time particle updates, direct/inverse binary interaction maps, and shared linear change-of-variables and parametric integral differentiation helpers.
- [`Papers/arxiv-2206.00914/OptimalSpeed.lean`](Papers/arxiv_2206_00914/OptimalSpeed.lean): Section 2 optimal speed dynamics—physical consistency (`0 ≤ a ≤ 1`), Povzner strong-to-weak change of variables, collisional invariants (`φ ≡ 1`, `φ(v) = v`), scaled conservation law (`eq:feps-cons.law`), local Maxwellian closure (`eq:local.Maxwellian`), first-order non-local conservation law (`eq:1st_order.non-local`), and Remark 2.3 comparisons (`eq:M2`, `eq:M3`, Sopasakis–Katsoulakis flux).
- [`Papers/arxiv-2206.00914/FollowTheLeader.lean`](Papers/arxiv_2206_00914/FollowTheLeader.lean): Section 3 Follow-the-Leader dynamics—physical consistency (`0 ≤ λ ≤ 1`), strong-to-weak Boltzmann equivalence, and quantitative `O(η²)` spatial Taylor expansion into `ℬ₀ Q_B(f, f) + ℬ₁ Q_B(f, ∂_x f)` (`eq:Q.approx`).
- [`Papers/arxiv-2206.00914/FollowTheLeaderARZ.lean`](Papers/arxiv_2206_00914/FollowTheLeaderARZ.lean): Section 3 collisional invariants, second-moment energy dissipation (`eq:int.v^2Q`), scaled balance laws (`eq:feps-balance.laws`), monokinetic closure, Aw–Rascle–Zhang (ARZ) system (`eq:ARZ`), hyperbolicity, and characteristic speed anisotropy (`≤ u`).
- [`Papers/arxiv-2206.00914/GeneralisedFTLCutoff.lean`](Papers/arxiv_2206_00914/GeneralisedFTLCutoff.lean): Section 4.1 generalised headway-based FTL dynamics—cutoff strong-to-weak change of variables via Rolle's theorem and 1D Jacobian integration, `𝒬 + ℛ` decomposition, exact vanishing for `0 < λ ≤ 1/C`, and small-sensitivity limit `λ → 0⁺` via second-order Lagrange Taylor expansion and dominated convergence.
- [`Papers/arxiv-2206.00914/GeneralisedFTL.lean`](Papers/arxiv_2206_00914/GeneralisedFTL.lean): Section 4.2 `O(η²)` spatial approximation (`eq:Q_tilde.weak`) with `s_*`-dependent Taylor remainder `R₂(s_*)`, headway moments (`eq:int.s^2Q`), scaled headway balance laws on `Ioi (0 : ℝ)`, generalised ARZ system (`eq:generalised_ARZ`), hyperbolicity, and anisotropy (`≤ 𝒱(h)`).
- [`Papers/arxiv-2206.00914/Examples.lean`](Papers/arxiv_2206_00914/Examples.lean): Sections 4 and 5 concrete families (`Ψ_λ(s) = λ s / (1 + λ s^α)^β`, explicit cutoff CoV instantiation `genFTLRefInteraction_integral_mul_cutoff_eq_weak` for `α = β = 1`, triangular kernel `B(y) = (1 - y/η) χ_{[0,η]}(y)` with `ℬ₀ = η/2` and `ℬ₁ = η²/6`, Bando speed `𝒱₁`, headway speed `𝒱₂`), finite-`ε` momentum balance identity derived from the scaled kinetic PDE, non-monokinetic moment witnesses, and the `eq:feps-balance.laws-s` counterexample.
- [`Papers/arxiv-2206.00914/ExampleWitnesses.lean`](Papers/arxiv_2206_00914/ExampleWitnesses.lean): Concrete non-degenerate joint witnesses for `ovScaledMomentumBalance` and `genFTLRefInteraction_integral_mul_cutoff_eq_weak`.
- [`Papers/arxiv-2206.00914/Witnesses.lean`](Papers/arxiv_2206_00914/Witnesses.lean): Joint non-degenerate non-vacuity witnesses instantiating all main Section 2–4 PDE and hydrodynamic-limit theorems.

## Formalization Notes

1. **Integration limits in the scaled headway balance laws (`eq:feps-balance.laws-s`, `CfTa-kinetic_nonlocal.tex:505-516`)**
   - **Source text**: In Section 4 (`sect:gen_FTL`), the headway variable $s$ ranges over $\mathbb{R}_+ = (0, \infty)$ throughout `eq:Q.cutoff`, `eq:Q.cutoff-weak`, `eq:Q_tilde.weak`, and `eq:int.s^2Q` (`CfTa-kinetic_nonlocal.tex:409-502`). In `eq:feps-balance.laws-s` (`CfTa-kinetic_nonlocal.tex:509-511`), the integration limits over $s$ and $s_\ast$ are printed as $\int_0^1$ rather than $\int_{\mathbb{R}_+}$.
   - **Counterexample**: Taking $f(x, s) = \mathbf{1}_{(1, 2]}(s)$ (supported strictly above $s = 1$) gives $\int_{\mathbb{R}_+} f(x, s)\,ds = 1$ and $\int_{\mathbb{R}_+} s f(x, s)\,ds = \frac{3}{2}$, whereas $\int_0^1 f(x, s)\,ds = 0$ and $\int_0^1 s f(x, s)\,ds = 0$. Formalized in `Papers.arxiv_2206_00914.erratum_eq_feps_balance_laws_s_counterexample`.
   - **Resolution**: In `Papers.arxiv_2206_00914.GeneralisedFTL` (`integral_genFTLBoltzmannWeak_one`, `integral_genFTLBoltzmannWeak_id`, `integral_genFTLBoltzmannWeak_correction_id`, `genFTLScaledBalanceLaws`, `generalisedARZ_of_balanceLaws`), all headway moments and balance-law terms are integrated over $\mathbb{R}_+ = (0, \infty)$ (`Set.Ioi (0 : ℝ)`), matching `eq:Q_tilde.weak` and `eq:int.s^2Q`.
