# Mathematical modelling of decision cycles in a competitive environment with neutral parties (`arXiv:2212.07029v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms: `propext`, `Classical.choice`, and `Quot.sound`) of the analytical results in Timothy McLennan-Smith, Alexander Kalloniatis, Simon Watt, Zlatko Jovanoski, Harvinder Sidhu, Dale Roberts, and Isaac Towers, *Mathematical modelling of decision cycles in a competitive environment with neutral parties* (`arXiv:2212.07029v2`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified between the printed displays in `arXiv:2212.07029v2` (*Mathematical modelling of decision cycles in a competitive environment with neutral parties*, `main.tex` and the companion `supplement.tex`) and the underlying ODE/algebraic derivations. Each discrepancy has a compiling counterexample theorem inside `Papers.arxiv_2212_07029` and is amended in the corresponding formal definitions and theorems.

---

### 1. Two-Population Jacobian `(1,1)` Sign (`main.tex` §3, line 188)

- **Compiled location**: `main.tex`, Section 3, unnumbered Jacobian display at lines 187–192.
- **Note**: The `(1,1)` entry of the Jacobian of the 3D centroid-reduced system `(P₁, P₂, Δ)` is printed as
  `((2 P₁ - 1) r₁ + (1/2) β₂ P₂ (sin Δ - 2))`,
  whereas the partial derivative of `r₁ P₁ (1 - P₁) - β₂ P₁ P₂ (sin(-Δ) + 2) / 2` with respect to `P₁` is
  `((1 - 2 P₁) r₁ + (1/2) β₂ P₂ (sin Δ - 2))`.
  The eigenvalue formulas printed immediately below on lines 196 and 198 (`λ₁₁ = -r₁` at `FP₁ = (1, 0, Δ*)` and `λ₃₁ = r₁` at `FP₃ = (0, 0, Δ*)`) agree with the corrected sign `(1 - 2 P₁) r₁` and contradict `(2 P₁ - 1) r₁`.
- **Counterexample & repair (`Papers/arxiv-2212.07029/TwoClusterStability.lean`)**:
  `printed_jacobian_entry00_discrepancy` evaluates the exact derivative at the Section 3 benchmark parameters (`r₁ = 3, r₂ = 5/2, β₁ = 2, β₂ = 2, μ = 1/5, γ₁ = γ₂ = 1, φ = 1/5, ψ = 0`), establishing that the true `(0,0)` derivative is `-3` at `FP₁` and `+3` at `FP₃`, whereas the printed expression evaluates to `+3` and `-3` respectively. `simpleReducedJacobian` and `hasFDerivAt_simpleReducedVecField` prove the repaired `(1 - 2 P₁) r₁` Jacobian globally.

---

### 2. Period and Endpoint Inequalities in Two-Population Cosine Stability Bounds (`main.tex` §3, lines 211–215)

- **Compiled location**: `main.tex`, Section 3, `FP₁` and `FP₂` stability conditions (lines 210–215).
- **Note**: To ensure negativity of the phase eigenvalues `λ₁₃ = -γ₁ cos(φ - Δ*)` and `λ₂₃ = -γ₂ cos(ψ + Δ*)` (for `γ₁, γ₂ > 0`), the text prints the `π`-periodic closed-interval inequalities
  `-π/2 + π k ≤ φ - Δ* ≤ π/2 + π k` and `-π/2 + π k ≤ ψ + Δ* ≤ π/2 + π k` (`k ∈ ℤ`).
  However, `cos θ > 0` holds on `2π`-periodic open intervals `(-π/2 + 2π k, π/2 + 2π k)`: odd multiples `k = 2m + 1` yield `cos θ ≤ 0`, and boundary endpoints `±π/2 + 2π k` yield a zero eigenvalue (`λ = 0`), failing Hurwitz stability.
- **Counterexample & repair (`Papers/arxiv-2212.07029/TwoClusterStability.lean`)**:
  `printed_stability_period_pi_discrepancy` exhibits genuine Section 3 `FP₁` equilibria at `k = 1` (`φ = π, μ = 0, Δ* = 0`, eigenvalue `+1`) and at the closed boundary `k = 0` (`φ = π/2, μ = -1, Δ* = 0`, eigenvalue `0`) satisfying all printed inequalities of the `FP₁` stability condition while failing Hurwitz stability. The sharp `2π`-periodic open-interval conditions are established in `cos_pos_iff_exists_int`, `isHurwitzStable_fp₁_iff_exists_int`, and `isHurwitzStable_fp₂_iff_exists_int`.

---

### 3. Index Swap in Two-Population Competition Specialisation (`main.tex` §4.2, display `(4.7)`, line 255)

- **Compiled location**: `main.tex`, Section 4.2, unlabelled display (4.7) at line 255.
- **Note**: In specialising the general Lanchester equation (Section 4.1, `- ∑_j F_{ji} P_j I(O_{T_j}, θ̄_i, θ̄_j)`) to the two-population system (Section 4.2, lines 250–251), the display prints `F_{ji} = (1 - δ_{ij}) β_i P_i`. Because `β₂` is the rate at which `P₂` reduces `P₁` and `β₁` is the rate at which `P₁` reduces `P₂`, the formula matching the two-population resource equations is `F_{ji} = (1 - δ_{ij}) β_j P_i`.
- **Counterexample & repair (`Papers/arxiv-2212.07029/GeneralModel.lean`)**:
  `printed_twoPop_competition_index_discrepancy` (together with `generalLanchesterRHS_twoPop_printed_ne`) proves on `Fin 21 ⊕ Fin 21` with `β = (3, 2)` and `P = (1/2, 1/2)` that substituting `F_{ji} = (1 - δ_{ij}) β_i P_i` disagrees with both `twoPopSyncPop₁RHS` and `twoPopSyncPop₂RHS`, whereas `generalLanchesterRHS_twoPop_zero` and `generalLanchesterRHS_twoPop_one` prove exact agreement under `F_{ji} = (1 - δ_{ij}) β_j P_i`.

---

### 4. Signs, Stress Factors, and Linearisation Block in the Three-Cluster Approximation (`main.tex` §5.3, lines 377–380; `supplement.tex` §1.3, lines 175–178 & 222)

- **Compiled location**: `main.tex`, Section 5.3, Proposition 5.1 (lines 377–380). Companion occurrences appear in `supplement.tex` Section 1.3 (lines 175–178 and the `(1,3)` block of matrix `ℒ` on line 222).
- **Note**:
  1. *(Proposition 5.1 signs and stress factors)*: Compared with the derivation (`supplement.tex` lines 246–249) and the 5D reduced system (`main.tex` lines 397–400), the Proposition 5.1 display prints `- (ξ₁₃ d_T^{(13)} / N₁) sin Δ₂` inside the `H₁` term of `Δ̇₁` (correct sign `+`) and `- H₁ (... + ...)` instead of `- H₂ (... - ...)` on the second line of `Δ̇₁`, while `Δ̇₂` prints `- H₂ (... - ...)` instead of `- H₁ (... + ...)` (matching the `H₁ = 1 - P₂` term from `θ̄̇₁` and `H₂ = 1 - P₁` from `θ̄̇₂`).
  2. *(Supplementary linearisation matrix `(1,3)` block)*: In `supplement.tex` Section 1.3 (line 222), the `(1,3)` off-diagonal block of `ℒ` is printed as `-ξ₁₃ H₁ cos(Δ₁) A^{(13)}`, whereas differentiating the Blue–Green phase coupling `sin(θ_k - θ_i)` around `Δ₂ = θ̄₁ - θ̄₃` gives `-ξ₁₃ H₁ cos(Δ₂) A^{(13)}`.
- **Counterexamples & repairs (`Papers/arxiv-2212.07029/ThreePopulation.lean`)**:
  - `printed_prop_threecluster_discrepancy` exhibits the discrepancy in both `Δ̇₁` and `Δ̇₂` on the concrete `Fin 21` network `threePopCombinedGraph blueTreeGraph greenRingGraph greenRingGraph` at `ξ = 1`, `φ = ψ = 0`, `P = ![1/2, 0, 1/2]`, and `(Δ₁, Δ₂) = (0, π/2)`.
  - `printed_threeClusterLinMatrix_block13_discrepancy` exhibits the `(1,3)` block discrepancy on the same network at `(Sum.inl 0, Sum.inr (Sum.inr 0))`, where the true Fréchet entry is `0` while the printed formula yields `-1`.
  - `hasDerivAt_threeCluster_centroidDiff` and `hasFDerivAt_threePopPhaseRHS_threeCluster` prove the exact amended Proposition 5.1 and `3 × 3` block Fréchet linearisation.

---

### 5. Companion Supplementary Notes (`supplement.tex` §3, lines 344 & 401 — un-included file)

*(Included because `Papers/arxiv-2212.07029/AbsentGreen.lean` formalizes Section 3 of `supplement.tex`.)*

1. **Missing `δ` factor in `F₃` (`supplement.tex` §3, Eq. `(3.6)`, line 344)**:
   The inner bracket inside the radical of `F₃` prints `(r₂ - β₁)` in place of `(r₂ - β₁ δ)`. In `Papers/arxiv-2212.07029/AbsentGreen.lean`, `printed_F3_bracket_sub_F₂` proves the exact algebraic difference `3 α² β₁² r₁² r₂ τ (δ - 1)`, `absentGreen_repaired_F3_bracket_eq_F₂` proves the amended equality, and `printed_F3_missing_delta_discrepancy` witnesses the nonzero cubic residual of the literal printed `FP₃` at the benchmark parameters with `Δ = π/2`.
2. **Period and endpoint inequalities for `E₂` stability (`supplement.tex` §3, line 401)**:
   As in Note #2 above, the cosine positivity condition for `λ₂₃ = -γ₂ cos(ψ + Δ*)` is printed as `-π/2 + π k ≤ ψ + Δ* ≤ π/2 + π k` instead of the `2π`-periodic open interval `-π/2 + 2π k < ψ + Δ* < π/2 + 2π k`. In `Papers/arxiv-2212.07029/AbsentGreen.lean`, `printed_absentGreen_E₂_period_pi_discrepancy` witnesses equilibria at `k = 1` (`Δ* = π`) and `k = 0` (`Δ* = π/2`) violating Hurwitz stability, while `isHurwitzStable_absentGreen_E₂_iff_open_interval` proves the sharp criterion.

## Source & Attribution

- **Title**: *Mathematical modelling of decision cycles in a competitive environment with neutral parties*
- **Author(s)**: Timothy McLennan-Smith, Alexander Kalloniatis, Simon Watt, Zlatko Jovanoski, Harvinder Sidhu, Dale Roberts, Isaac Towers
- **Copyright**: Copyright © 2022 Timothy McLennan-Smith, Alexander Kalloniatis, Simon Watt, Zlatko Jovanoski, Harvinder Sidhu, Dale Roberts, Isaac Towers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.07029 (`arXiv:2212.07029v2`, 2022-12-13); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations reside strictly inside `namespace Papers.arxiv_2212_07029` and depend only on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external `megatheorem` pillars.
- The formalization covers 100% of the mathematical propositions, fixed-point classifications, closed-form ODE and algebraic derivations, Fréchet Taylor linearisations, Jacobian eigenvalue/Hurwitz stability theorems, nonlinear Poincaré–Lyapunov exponential stability results, circular centroid recurrence properties, and stratification/power-feedback formulations in the compiled paper (`main.tex` up to `\end{document}`), together with the derivations in the un-included supplementary file (`supplement.tex`) packaged as supporting modules.
- **Outside formal theorem scope**: Empirical numerical bifurcation continuations (XPPAUT), Monte Carlo basin-of-attraction sweeps, concrete stochastic random-graph simulations (Erdős–Rényi, Watts–Strogatz small-world, and NOLH+Bayesian experimental runs), and statistical Random Forest / quasi-binomial GLM regression tables (Figures 1–6 and Tables 1–2) are numerical/empirical investigations rather than mathematical theorems and are not formalized.
- **Formalization notes repaired and witnessed**: Five statement discrepancies discovered between printed formulas and the underlying ODE/algebraic derivations (Jacobian `(1,1)` sign in §3, `π`-periodic closed-interval stability bounds in §3 and Supplement §3, `(4.7)` index swap in §4.2, Proposition 5.1 sign/stress factors in §5.3 and Supplement §1.3 `(1,3)` block `cos Δ₁`, and missing `δ` factor in Supplement §3 Eq. `(3.6)`) are documented with concrete counterexample theorems in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Key Formalized Results |
|:--- |:--- |:--- |
| [TwoCluster.lean](Papers/arxiv_2212_07029/TwoCluster.lean) | §1, §3.1, Suppl. §1.1–1.2 | Two-population Lanchester–Kuramoto ODE, block matrices bridged to `SimpleGraph.lapMatrix`, Proposition 3.1 centroid reduction & Fréchet linearisation, Proposition 3.2 Weierstrass–Riccati closed-form ODE solution & fixed-point criterion |
| [TwoClusterStability.lean](Papers/arxiv_2212_07029/TwoClusterStability.lean) | §3.2 | 3D centroid-reduced vector field, `FP₁`–`FP₄` fixed points, exact `3 × 3` Fréchet Jacobian, eigenvalues, Hurwitz & nonlinear local exponential stability (`ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable`), Section 3 benchmark witness, Notes #1–#2 |
| [GeneralModel.lean](Papers/arxiv_2212_07029/GeneralModel.lean) | §4.1–4.2 | Sub-population Kuramoto order parameters bridged to `Dynamics.kuramotoOrderParam`, general multi-population hybrid ODE, active vs. non-competing dichotomy, two-population synchronisation feedback, Note #3 |
| [ThreePopulationModel.lean](Papers/arxiv_2212_07029/ThreePopulationModel.lean) | §5.1–5.2 | Concrete `Fin 21` Blue 4-ary tree (`IsTree`), Green 6-regular ring lattice, combined network & block Laplacians bridged to `SimpleGraph.lapMatrix`, non-trophic ecological & Holling rates, dimensional rescaling, full 3-population hybrid ODE |
| [ThreePopulation.lean](Papers/arxiv_2212_07029/ThreePopulation.lean) | §5.3, Suppl. §1.3 | Amended Proposition 5.1 three-cluster centroid reduction, exact Fréchet linearisation, Note #4 counterexamples, 5D reduced system, `FP₁` perpetual instability, Section 5 benchmark witness |
| [DesignAndCentroid.lean](Papers/arxiv_2212_07029/DesignAndCentroid.lean) | §6, Suppl. §2.2 | Power feedback `p(x) = x^n`, normalized Bayesian–NOLH uniform-stratification objective, circular winding number, sequential running circular centroid & unwrapping, boundary-straddling witness |
| [AbsentGreen.lean](Papers/arxiv_2212_07029/AbsentGreen.lean) | Suppl. §3 | Absent/fixed-Green Holling system, fixed-Green rescaling, boundary equilibria `E₁`/`E₂`, interior cubic & complex/real Cardano roots (`Real.cardanoRoot`), `3 × 3` Fréchet Jacobian, perpetual instability of `E₁`, Hurwitz & exponential stability of `E₂`, benchmark witness, Note #5 |

## Verification

Built and checked cleanly against Lean `v4.36.0` via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2212_07029'
lake exe axioms --module 'Papers.arxiv_2212_07029'
```
