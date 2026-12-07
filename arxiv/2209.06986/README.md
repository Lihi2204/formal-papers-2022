# Discrete and Continuous Dynamics of Real 3-Dimensional Nilpotent Polynomial Vector Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:
- Álvaro Castañeda and Salomón Rebollo-Perdomo,
  *Discrete and continuous dynamics of real $3$-dimensional nilpotent polynomial vector fields*,
  `arXiv:2209.06986v1` (2022 preprint), published in *Archiv der Mathematik* (2024), DOI `10.1007/s00013-024-02085-8`.

## Scope

This formalization covers every compiled definition, theorem, proposition, remark, and supporting
construction in `arxiv.tex`:

- **Section 1–2**: Nilpotent polynomial vector fields `F : (Fin 3 → ℝ) → (Fin 3 → ℝ)` of the form
  (1)–(3), the polynomial automorphism `Ψ` and its inverse `Ψ⁻¹`, and the conjugated discrete
  (`G`) and continuous (`Ftilde`) dynamical systems.
- **Theorem 1.1 (`arxiv.tex:213-223`) & Section 3**: Unique fixed point, absence of `2`-cycles, global
  attraction in three iterations when `deg A₁ ≤ 1` (generalizing `deg A₁ = 1`), and existence of
  a non-repelling `3`-cycle when `deg A₁ = 2` (both spectrally via a zero eigenvalue of
  `D(F^[3])` and topologically via arbitrarily close points mapped onto the cycle in three steps).
- **Remark 3.1 (`arxiv.tex:460-463`) & Remark 3.2 (`arxiv.tex:465-468`)**: For linear `P₁` and
  `deg A₁ = 2`, uniqueness of the non-trivial root `s₀ ≠ ν` of `h(s) = 0`, exact multiplier
  `L₂₂ = 4`, an explicit quadratic `P₁` example with a super-attracting `3`-cycle (`L₂₂ = 0`),
  and a rigorous Banach-contraction proof of the existence of a real `5`-cycle for both `Hdisc`
  and `F`.
- **Theorem 1.2 (`arxiv.tex:230-233`) & Section 4**: Polynomial first integral for every system (5),
  and polynomial complete integrability (two functionally independent polynomial first integrals
  whose gradients are linearly independent on a full Lebesgue measure subset of `ℝ³`) when
  `deg A₁ ≤ 1`, covering both `A₃ = 0` and `A₃ ≠ 0`.
- **Definition 4.1 (`arxiv.tex:493-500`) & Proposition 1.3 (`arxiv.tex:237-252`)**: Complete global
  dynamical classification when `deg P₁ = deg P₂ = 1`:
  - Part 1 (`deg A₁ ≤ 1`): every nontrivial trajectory escapes to infinity in forward and backward
    time.
  - Part 2(a) (`deg A₁ = 2`, `μ > 0`): every trajectory escapes to infinity in forward and
    backward time.
  - Part 2(b) (`deg A₁ = 2`, `μ = 0`): existence and uniqueness of the closed flow-invariant
    cuspidal surface `𝒮₀` and two-sided escape on `ℝ³ \ 𝒮₀`.
  - Part 2(c) (`deg A₁ = 2`, `μ < 0`): reduction to system (16) (`x' = y - 1, y' = z, z' = y(y - 2)`),
    exact Picard–Fuchs monotonicity of the Poincaré displacement function `L(c) = 2(J₁(c) - J₀(c))`
    on `(0, 4/3)`, existence and strict uniqueness of the isochronous periodic surface `𝒮_μ` with
    common minimal period `T(c*) / (-μ)^{1/4}`, and two-sided escape on `ℝ³ \ 𝒮_μ`.
- **Section 5**: One-step attraction onto the parabolic surface
  `w = (a₁₂ / (d₂ p_{d₂})) u² + A₃ + a₂₀ / (d₂ p_{d₂})` for the conjugated discrete system `G`.
- **Non-vacuity**: Concrete witnesses demonstrating joint satisfiability of the hypotheses in
  every parameter regime (`nonvacuity_prop_1_3_part1`, `nonvacuity_prop_1_3_part2`).

All proofs depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Generalization from `deg A₁ = 1` to `deg A₁ ≤ 1` (`a₁₂ = 0`)**: In Theorem 1.1(1)
  (`arxiv.tex:220`), Theorem 1.2 (`arxiv.tex:232`), and Proposition 1.3(1) (`arxiv.tex:241`), the
  text states `deg A₁(x) = 1`, whereas the proofs only use `A₁'' ≡ 0` (`a₁₂ = 0`, which also covers
  constant `A₁`). The formalization proves `theorem_1`, `discrete_global_attractor_of_deg_le_one`,
  `theorem_2`, `theorem_2_completely_integrable`, `prop_1_3_part1`, and `proposition_1_3` under
  the weaker condition `S.A₁.natDegree ≤ 1`. (At `arxiv.tex:372`, `a_{21} = 0` is a minor
  subscript slip for `a_{12} = 0`.)
- **Non-repelling `3`-cycle in Theorem 1.1(2) (`arxiv.tex:221, 433-457`)**: At `arxiv.tex:457`,
  the linearization argument analyzes `|L₂₂| < 1` (attractor) and `|L₂₂| > 1` (saddle), leaving
  the neutral boundary `|L₂₂| = 1` unaddressed. Because the Jacobian matrix `M₃` always has a zero
  first column (`DH_three_cycle_props`), `0` is an eigenvalue of `D(F^[3])(q₀)` and `F^[3]`
  collapses points arbitrarily close to `q₀` onto `q₀`. Accordingly, `theorem_1` and
  `discrete_exists_three_cycle_not_repeller` formalize the non-repeller conclusion both spectrally
  (`∃ v ≠ 0, fderiv ℝ (S.F^[3]) q₀ v = 0`) and topologically
  (`∀ ε > 0, ∃ q ≠ q₀, dist q q₀ < ε ∧ S.F^[3] q = q₀`), holding unconditionally for all `L₂₂`.
- **Closed cylindrical formulation of Definition 4.1 (`arxiv.tex:493-500, 679-681`)**:
  Definition 4.1 describes a periodic surface informally as a surface `S ⊂ ℝ³` foliated by periodic
  orbits. Following the level-component construction `𝒮_c ≅ ℝ × 𝕊¹` in `arxiv.tex:679-681`,
  `IsPeriodicSurface` and `IsIsochronousPeriodicSurface` in `Papers/arxiv_2209_06986/Defs.lean`
  require `S` to be a closed subset of `ℝ³` homeomorphic to `ℝ × Circle`, ruling out open
  sub-cylinders `(a, b) × S¹ ⊂ 𝒮_μ` that would otherwise violate uniqueness in Proposition 1.3(2)(c).
- **Rescaling, displacement monotonicity, and `z*` intercept in Section 4.1(2)(c)
  (`arxiv.tex:631-633, 802-822`)**:
  - At `arxiv.tex:631-633`, the printed linear coordinate change `(x, y, z) = (√β X, β(Y - 1), β^{3/2} Z)`
    is the inverse of the transformation carrying system (15) with `μ = -β²` to system (16);
    `PhiVmuToVred` in `Papers/arxiv_2209_06986/PeriodicSurface.lean` uses the forward map
    `(X, Y, Z) ↦ (X / √β, Y / β + 1, Z / β^{3/2})` with time scaling `τ = √β · t`.
  - In `Papers/arxiv_2209_06986/DisplacementMonotonicity.lean`, strict monotonicity
    `deriv dispFun c > 0` on all of `(0, 4/3)` is proved analytically via Picard–Fuchs differential
    identities, replacing the four-arc sketch in `arxiv.tex:802-819` (where `arxiv.tex:819` states
    that `L₄'(c) → 0` as `c → 4/3`).
  - At `arxiv.tex:822`, the quoted interval `(1.6305, 1.6310)` matches the `z`-intercept
    `z* = √(2c*)` on `Σ⁺` (consistent with the initial point `(0, 0, 1.6308)`), whereas the energy
    level `c*` lies in `(2/3, 4/3)` (`dispFun_zero_mem_Ioo_two_thirds`).

## Module Map

All declarations live in `namespace Papers.arxiv_2209_06986` across the following modules:

- `Papers/arxiv_2209_06986/Defs.lean`: `NilpotentVectorField`, `F`, `Psi`, `PsiInv`, `G`,
  `Ftilde`, maximal ODE integral curve conjugation, polynomial first integrals, functional
  independence, escape to infinity, and periodic / isochronous surfaces (Definition 4.1).
- `Papers/arxiv_2209_06986/Discrete.lean`: Theorem 1.1 (`theorem_1`), Remark 3.1
  (`remark_3_1_linear`, `remark_3_1_attracting_example`), and the Section 5 parabolic surface
  (`discrete_reaches_parabolic_surface`).
- `Papers/arxiv_2209_06986/FiveCycle.lean`: Remark 3.2 (`remark_3_2_five_cycle`).
- `Papers/arxiv_2209_06986/Integrability.lean`: Theorem 1.2 (`theorem_2`,
  `theorem_2_integrable`, `theorem_2_completely_integrable`).
- `Papers/arxiv_2209_06986/LinearCaseBasic.lean`: Proposition 1.3 parts 1 (`prop_1_3_part1`),
  2(a) (`prop_1_3_part2a`), and 2(b) (`prop_1_3_part2b`).
- `Papers/arxiv_2209_06986/CubicPotential.lean`: Cubic potential `U(y) = y² - y³/3`, smooth
  roots `y_-(c) < 0 < y_+(c) < 2 < y_3(c) < 3` on `(0, 4/3)`, Abelian integrals `J_k(c), I_k(c)`,
  period `periodFun`, and displacement `dispFun`.
- `Papers/arxiv_2209_06986/ReducedSystem.lean`: Periodic trajectories on the period annulus of
  system (16), cylinder homeomorphism `ℝ × Circle ≃ₜ cylSurface c`, isochronous periodicity iff
  `dispFun c = 0`, and two-sided escape on `cylSurface c` when `dispFun c ≠ 0`.
- `Papers/arxiv_2209_06986/DisplacementMonotonicity.lean`: Picard–Fuchs differential identities,
  strict monotonicity `dispFun' > 0` on `(0, 4/3)`, sign changes, and the unique zero `cStar`.
- `Papers/arxiv_2209_06986/ReducedEscape.lean`: Two-sided escape outside the period annulus
  cylinder for system (16), including `L₀`, `L₂`, the homoclinic loop `Γ`, and supercritical
  levels `c > 4/3`.
- `Papers/arxiv_2209_06986/ReducedUniqueness.lean`: Two-ends topological obstruction and strict
  uniqueness of the periodic surface `cylSurface cStar` for system (16).
- `Papers/arxiv_2209_06986/PeriodicSurface.lean`: Pullback to `V_μ` and `F`, Proposition 1.3
  part 2(c) (`prop_1_3_part2c`), full Proposition 1.3 (`proposition_1_3`), and non-vacuity
  witnesses.

## Source & Attribution

- **Title**: *Discrete and continuous dynamics of real $3$-dimensional nilpotent polynomial vector fields*
- **Author(s)**: Álvaro Castañeda, Salomón Rebollo-Perdomo
- **Copyright**: Copyright © 2022 Álvaro Castañeda, Salomón Rebollo-Perdomo (2022 preprint `arXiv:2209.06986v1`; 2024 journal publication © 2024, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.06986v1 (`arXiv:2209.06986v1`); DOI: https://doi.org/10.1007/s00013-024-02085-8; Archiv der Mathematik (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
