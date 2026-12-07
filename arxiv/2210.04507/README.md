# Formalization of *Prey-Predator Model on Graphs* (`arXiv:2210.04507`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization, verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, of Yuanyang Hu and Chengxia Lei,
*"Prey-Predator Model on Graphs"* (`arXiv:2210.04507`).

## Scope

- **Axioms**: Every theorem in `Papers.arxiv_2210_04507` depends solely on standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`). The Section 2 existence, comparison, and
  positivity arguments that the preprint draws from coupled upper/lower-solution literature (`[HL2]`,
  `arXiv:2209.13327`) are proved directly from `Mathlib` and `TauCeti` ordinary differential
  equation foundations (`TauCeti.Analysis.ODE.GlobalSolution`) without additional axioms.
- **Faithfulness & Refinements**:
  - Whole-graph global existence, uniqueness on `[0, ∞)`, invariant-rectangle bounds `(M₁, M₂)`,
    strict positivity (`\ref{thm20221014}`), constant coexistence steady state `(e, g)`
    (`\eqref{p-1}`), and global uniform convergence `(u₁, u₂) → (e, g)` (`\ref{11}`) are
    formalized directly on `SimpleGraph V` with `[Finite V]`. (Global existence, uniqueness, and
    invariant bounds hold without requiring `G.Connected`, whereas strict positivity and global
    stability assume `G.Connected` and `w > 0`.)
  - For the subgraph Neumann problem (`\eqref{n}`, `\ref{thm20221014-1}`, `\ref{22}`), two
    complementary formulations and three compiling counterexamples (`NeumannCounterexamples.lean`)
    resolve boundary-compatibility, boundary-support, and boundary-integration subtleties documented
    in `## Formalization Notes`:
    1. `IsNeumannInteriorSolution` handles arbitrary nonnegative initial data on `barΩ` (continuous
       on `[0, ∞)` at every interior vertex `x ∈ Ω`, satisfying `normalDeriv = 0` on `∂Ω` for
       `t > 0`) together with interior nonvanishing `u₀|_Ω ≢ 0`, `v₀|_Ω ≢ 0`.
    2. `IsNeumannSolution` handles solutions continuous on `[0, ∞)` across all of `barΩ = Ω ∪ ∂Ω`,
       together with the necessary and sufficient Neumann boundary compatibility condition
       `(∂u₀ / ∂_Ω n) = 0` and `(∂v₀ / ∂_Ω n) = 0` on `∂Ω`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2210_04507.lean](Papers/arxiv_2210_04507/) | Top-level umbrella module exporting all six paper modules |
| [LyapunovAlgebra.lean](Papers/arxiv_2210_04507/LyapunovAlgebra.lean) | Coexistence steady state `(eqPrey, eqPred)`, Volterra energy `volterraEnergy`, reaction dissipation identity, and 1D Barbalat-type vanishing theorem |
| [GraphCalculus.lean](Papers/arxiv_2210_04507/GraphCalculus.lean) | Weighted graph Laplacian `graphLaplacian`, carré du champ `carreDuChamp`, discrete IBP, subgraph boundary/closure operators, discrete Green's identity on `Ω`, and harmonic boundary extension `boundaryExtension` |
| [ParabolicBounds.lean](Papers/arxiv_2210_04507/ParabolicBounds.lean) | Invariant-rectangle bounds (`wholePreyBound`, `wholePredBound`, `neumannPreyBound`, `neumannPredBound`), solution predicates (`IsWholeGraphSolution`, `IsNeumannSolution`, `IsNeumannInteriorSolution`), and abstract parabolic bounds, ODE existence/uniqueness, and positivity propagation |
| [ParabolicSystems.lean](Papers/arxiv_2210_04507/ParabolicSystems.lean) | Global existence, uniqueness, invariant-rectangle bounds, and strict positivity for `t > 0` for the whole-graph (`\ref{thm20221014}`) and subgraph Neumann (`\ref{thm20221014-1}`) systems |
| [GlobalStability.lean](Papers/arxiv_2210_04507/GlobalStability.lean) | Steady-state existence/uniqueness (`\eqref{p-1}`, `\eqref{n-1}`), global uniform stability (`\ref{11}`, `\ref{22}`), and intended-domain joint non-vacuity witness (`intendedDomain_coexistence_witness`) |
| [NeumannCounterexamples.lean](Papers/arxiv_2210_04507/NeumannCounterexamples.lean) | Three compiling counterexamples on `SimpleGraph.pathGraph 3` documenting boundary-compatibility, boundary-support, and boundary-PDE subtleties |

## Paper-to-Lean Correspondence

| Paper reference (`main.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| `\eqref{23}`, `\Delta_V`, `\Delta_\Omega`, `\Gamma`, `\lvert\nabla u\rvert`, `\int_V` (L82–99, L229–239) | `graphLaplacian`, `subgraphLaplacian`, `normalDeriv`, `carreDuChamp`, `gradNorm`, `graphIntegral`, `interiorIntegral`, `closureIntegral` | Weighted finite graphs `SimpleGraph V` with `[Finite V]` |
| Eq. `\eqref{fb}` (L241–243) & discrete Green's identity on `Ω` | `graphIntegral_mul_graphLaplacian_eq_neg`, `interiorIntegral_mul_subgraphLaplacian_eq`, `interiorIntegral_mul_subgraphLaplacian_eq_of_normalDeriv_zero` | Exact boundary term `∫_{∂Ω} u (∂v / ∂_Ω n) dμ` isolated on `Ω` |
| System `\eqref{p}` (L102–106) & Theorem `\ref{thm20221014}` (L134–141) | `IsWholeGraphSolution`, `wholeGraphParabolic_bounds`, `wholeGraphParabolic_existsUnique_and_bounds`, `wholeGraphParabolic_unique`, `wholeGraphParabolic_pos` | Self-contained ODE and comparison proof; existence/bounds do not require `G.Connected` |
| System `\eqref{n}` (L107–113) & Theorem `\ref{thm20221014-1}` (L144–151) | `IsNeumannInteriorSolution`, `IsNeumannSolution`, `neumannParabolic_bounds_interior`, `neumannParabolic_bounds`, `neumannParabolic_existsUnique_interior`, `neumannParabolic_existsUnique_compatible`, `neumannParabolic_pos_interior`, `neumannParabolic_pos_compatible` | Repaired for boundary compatibility and interior support; see `## Formalization Notes` |
| Systems `\eqref{p-1}`, `\eqref{n-1}` & `\eqref{H1}`, `\eqref{e}` (L152–173) | `eqPrey`, `eqPred`, `wholeGraphConstantEquilibrium_steadyState`, `wholeGraphConstantEquilibrium_unique`, `neumannConstantEquilibrium_steadyState`, `neumannConstantEquilibrium_unique` | Positive constant coexistence equilibrium `(e, g)` under `a₁ / c₁ > a₂ / c₂` |
| Energy `E(u₁, u₂)` & `\eqref{c}`, `\eqref{s1}` (L245–268) | `volterraEnergy`, `volterraEnergy_ge_eq`, `hasDerivAt_volterraEnergy`, `lotkaVolterra_reaction_dissipation` | Global minimum at `(e, g)` and quadratic dissipation identity |
| Theorem `\ref{11}` (L175–179, L244–345) | `wholeGraphLyapunov`, `wholeGraphLyapunov_ge`, `tendsto_zero_of_lyapunov_dissipation`, `wholeGraphParabolic_tendsto_eq` | Uniform convergence `(u₁, u₂) → (e, g)` on `V` |
| Theorem `\ref{22}` (L180–184, L347–362) | `neumannInteriorLyapunov`, `neumannLyapunov`, `neumannParabolic_tendsto_eq_interior`, `neumannParabolic_tendsto_eq_compatible` | Energy integrated over `Ω`, propagated to `∂Ω` via `boundaryExtension` |
| Joint intended-domain check | `intendedDomain_coexistence_witness` | Non-degenerate realization on `SimpleGraph.pathGraph 3` (`Ω = {0, 1}`, `∂Ω = {2}`) |

## Formalization Notes

The notes below record mathematical subtleties and minor typographical discrepancies observed while
formalizing Yuanyang Hu and Chengxia Lei, *"Prey-Predator Model on Graphs"* (`arXiv:2210.04507`,
main.tex), together
with the corresponding repaired Lean statements and compiling counterexamples in
[NeumannCounterexamples.lean](Papers/arxiv_2210_04507/NeumannCounterexamples.lean).

### 1. Boundary Compatibility for Globally Continuous Neumann Solutions

- **Location**: System `\eqref{n}` (`main.tex:107-113`), Theorem `\ref{thm20221014-1}`
  (`main.tex:144-151`), Section 2 proof (`main.tex:206-224`).
- **Note**: For `t > 0` and every boundary vertex `z ∈ ∂Ω`, the homogeneous Neumann boundary
  condition `(∂u / ∂_Ω n)(z, t) = 0` uniquely determines `u(z, t)` as the harmonic weighted average
  of `u(·, t)` over its neighbors in `Ω` (`eq_boundaryExtension_iff_normalDeriv_zero` in
  `GraphCalculus.lean`). Consequently, any solution `(u₃, u₄)` that is continuous on `[0, ∞)` at
  all vertices of `barΩ = Ω ∪ ∂Ω` (`IsNeumannSolution`) necessarily satisfies the boundary
  compatibility condition `(∂ũ₀ / ∂_Ω n)(z) = 0` and `(∂ṽ₀ / ∂_Ω n)(z) = 0` for all `z ∈ ∂Ω`
  (`normalDeriv_init_eq_zero_of_isNeumannSolution`). When initial data `(ũ₀, ṽ₀)` violate this
  compatibility condition on `∂Ω`, no globally continuous solution on `barΩ × [0, ∞)` exists; an
  instantaneous jump occurs on `∂Ω` at `t = 0⁺`.
- **Counterexample**: [`erratum_neumann_compat_counterexample`](Papers/arxiv_2210_04507/NeumannCounterexamples.lean) exhibits
  `G = SimpleGraph.pathGraph 3` (`0 - 1 - 2`), `Ω = {0, 1}`, `∂Ω = {2}`, `w ≡ 1`, `μ ≡ 1`,
  `d₁ = d₂ = a₂ = b₁ = b₂ = c₁ = c₂ = 1`, `a₁ = 2`, and nonnegative non-zero initial data
  `u₀ = (2, 1, 0)`, `v₀ = (1, 1, 1)` for which `closureGraph G Ω` is connected yet no
  `IsNeumannSolution` exists.
- **Amended Statements**:
  - For arbitrary nonnegative initial data `(u₀, v₀)` on `barΩ`, unique global existence holds in the
    interior-continuous sense (`IsNeumannInteriorSolution`), where continuity up to `t = 0` is
    required on `Ω` and `normalDeriv = 0` holds on `∂Ω` for `t > 0`
    (`neumannParabolic_existsUnique_interior` in `ParabolicSystems.lean`).
  - Under the Neumann compatibility hypotheses `(∂u₀ / ∂_Ω n) = 0` and `(∂v₀ / ∂_Ω n) = 0` on
    `∂Ω`, unique global existence holds in the globally continuous sense `IsNeumannSolution`
    (`neumannParabolic_existsUnique_compatible`).

### 2. Interior Nonvanishing vs. Boundary-Supported Initial Data

- **Location**: Theorem `\ref{thm20221014-1}` (`main.tex:150`) and Theorem `\ref{22}`
  (`main.tex:183`).
- **Note**: Both theorems state strict positivity for `t > 0` and convergence `(u₃, u₄) → (e, g)`
  as `t → ∞` assuming `ũ₀ ≥, ≢ 0` and `ṽ₀ ≥, ≢ 0` on `barΩ`. If `ũ₀` vanishes identically on `Ω`
  and is supported solely on `∂Ω` (for example in the interior-continuous formulation without
  compatibility), the `t > 0` Neumann boundary condition sets `u₃(z, t)` from `u₃(·, t)|_Ω ≡ 0`,
  forcing `u₃(x, t) = 0` identically for all `t > 0` and `x ∈ barΩ`. Hence neither strict positivity
  nor convergence to `e > 0` holds without assuming nonvanishing on `Ω`.
- **Counterexample**: [`erratum_neumann_boundary_support_counterexample`](Papers/arxiv_2210_04507/NeumannCounterexamples.lean)
  on `SimpleGraph.pathGraph 3` with `Ω = {0, 1}`, `∂Ω = {2}`, `u₀ = (0, 0, 1)`, `v₀ = (1, 1, 1)`
  constructs the unique `IsNeumannInteriorSolution` `(u₃, u₄)` and proves `u₃(x, t) = 0` for all
  `t > 0` and `x ∈ barΩ`, whereas `eqPrey 2 1 1 1 1 1 = 1 / 2 > 0`.
- **Amended Statements**:
  - For `IsNeumannInteriorSolution`, positivity (`neumannParabolic_pos_interior`) and global
    stability (`neumannParabolic_tendsto_eq_interior`) assume `∃ x₀ ∈ Ω, u₀ x₀ ≠ 0` and
    `∃ y₀ ∈ Ω, v₀ y₀ ≠ 0`.
  - Under Neumann compatibility on `∂Ω`, nonvanishing on `barΩ` implies nonvanishing on `Ω`, so
    `neumannParabolic_pos_compatible` and `neumannParabolic_tendsto_eq_compatible` retain the
    hypothesis `∃ x₀ ∈ barΩ, u₀ x₀ ≠ 0`, `∃ y₀ ∈ barΩ, v₀ y₀ ≠ 0`.

### 3. Domain of Integration and Boundary PDE Substitution in Theorem `\ref{22}`

- **Location**: Proof of Theorem `\ref{22}`, Section 3 (`main.tex:347-362`).
- **Note**: The proof defines `\tilde{L}(t) = ∫_{barΩ} E(u₃, u₄) dμ` and
  `\tilde{F}(t) = ∫_{barΩ} [u₃ - e]² dμ` over all of `barΩ = Ω ∪ ∂Ω` and computes `d\tilde{L}/dt`
  and `d\tilde{F}/dt` by substituting the interior parabolic PDE `(u₃)_t = d₁ Δ_Ω u₃ + u₃(a₁ - b₁ u₃ - c₁ u₄)`
  across all of `barΩ`. However, `\eqref{n}` enforces this reaction-diffusion PDE only on `Ω`, while
  enforcing `(∂u_j / ∂_Ω n) = 0` on `∂Ω`. On `∂Ω`, the interior PDE does not hold in general even
  for strictly positive, Neumann-compatible initial data.
- **Counterexample**: [`erratum_neumann_pde_on_boundary_counterexample`](Papers/arxiv_2210_04507/NeumannCounterexamples.lean)
  takes strictly positive compatible initial data `u₀ = (2, 1, 1)`, `v₀ = (1, 1, 1)` on
  `SimpleGraph.pathGraph 3` (`Ω = {0, 1}`, `∂Ω = {2}`) and proves that for every
  `IsNeumannSolution` `(u₃, u₄)`, the interior prey ODE cannot hold at `z = 2 ∈ ∂Ω` for all
  `t > 0` (the boundary Neumann condition and the boundary PDE together force `u₃(0, t) = u₃(1, t)`
  for all `t > 0`, contradicting continuity at `t = 0`).
- **Amended Argument**: In `GlobalStability.lean`, the Lyapunov functional `neumannInteriorLyapunov`
  and squared-deviation functionals `F₁, F₂` are integrated over the interior `Ω` (`interiorIntegral`).
  Applying discrete Green's identity on `Ω` (`interiorIntegral_mul_subgraphLaplacian_eq_of_normalDeriv_zero`
  and `interiorIntegral_one_sub_div_mul_subgraphLaplacian_le`) yields exact dissipation and
  convergence `(u₃, u₄) → (e, g)` on `Ω`; harmonic boundary extension (`tendsto_boundaryExtension_const`)
  then propagates convergence to all boundary vertices `∂Ω`.

### 4. Minor Typographical Items

- In `main.tex:140` and `main.tex:150`, `(u, v)` is written in place of `(u₁, u₂)` and `(u₃, u₄)`,
  respectively.
- In `main.tex:222`, the upper bound in `\eqref{n}` is printed as `(M₁, M₂)` instead of `(M₃, M₄)`.
- In `main.tex:352`, the integrand of the dissipation bound for `d\tilde{L}/dt` prints `(u₁ - e)²` and
  `(u₂ - g)²` instead of `(u₃ - e)²` and `(u₄ - g)²`.

## Source & Attribution

- **Title**: *Prey-Predator models on graphs*
- **Author(s)**: Yuanyang Hu, Chengxia Lei
- **Copyright**: Copyright © 2022 Yuanyang Hu, Chengxia Lei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.04507 (`arXiv:2210.04507v2`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
