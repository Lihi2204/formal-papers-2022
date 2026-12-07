# Curvilinear Parallelogram Identity and Mean-Value Property (`arXiv:2204.09408`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of V. I. Korzyuk and J. V. Rudzko, *"Curvilinear parallelogram identity and mean-value property for a semilinear hyperbolic equation of second-order"*.

## Source & Attribution

- **Title**: *Curvilinear parallelogram identity and mean-value property for a semilinear hyperbolic equation of second-order*
- **Author(s)**: V. I. Korzyuk, J. V. Rudzko
- **Copyright**: Copyright © 2022 V. I. Korzyuk, J. V. Rudzko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.09408 (`arXiv:2204.09408v2`); DOI: https://doi.org/10.32523/2077-9879-2024-15-2-61-74; Eurasian Mathematical Journal, 2024, vol. 15, no. 2, pp. 61--74
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, constructions, lemmas, theorems, and applications in Sections 2–5 of `char_pal_gen.tex` are formalized inside `namespace Papers.arxiv_2204_09408` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and no custom axioms.
- Section 6 (`Conclusion`, lines 504–506) contains prose summary remarks without new mathematical statements.
- Minor typographical and subscript/variable misprints in the compiled LaTeX source (Eqs. (5.2), (5.3), (5.10), and prose/coordinate-label slips) are documented with explicit Lean counterexamples in [Formalization Notes](#formalization-notes) and [WitnessesAndErrata.lean](Papers/arxiv_2204_09408/WitnessesAndErrata.lean).

## Module Map

| Module | Contents |
| :--- | :--- |
| [../arxiv_2204_09408.lean](Papers/arxiv_2204_09408/) | Public root module re-exporting all 14 components |
| [Defs.lean](Papers/arxiv_2204_09408/Defs.lean) | Partial derivatives on `ℝ × ℝ`, `hyperbolicOp`, characteristics, `IsCharDiffeoOn`, parallelograms (Defs. 1–3), `betaCoeff`, `kernelK`, `kernelKTilde` |
| [Characteristics.lean](Papers/arxiv_2204_09408/Characteristics.lean) | Eq. (2.2) factorizations, parametric ODE identity, nonvanishing Jacobian/β, Remarks 1–2 reparametrization invariance, operator transformation |
| [ParallelogramIdentity.lean](Papers/arxiv_2204_09408/ParallelogramIdentity.lean) | Lemma 3.1 (`lemma_3_1`, Eq. (3.1)), Theorem 4.1 (`theorem_4_1`, `theorem_4_1_closure`, Eq. (4.1)), and Theorem 4.2 (`theorem_4_2`) |
| [PlanarCalculus.lean](Papers/arxiv_2204_09408/PlanarCalculus.lean) | Parametric moving-boundary/rectangle integrals, slice-derivative Fréchet bridge, and series differentiation helpers |
| [QuadrantExtension.lean](Papers/arxiv_2204_09408/QuadrantExtension.lean) | Half-line `C¹`/`C²` Taylor extensions (`extIciOne`, `extIciTwo`) and Hestenes first-quadrant `C¹` reflection (`extFirstQuadOne`) |
| [WaveGoursat.lean](Papers/arxiv_2204_09408/WaveGoursat.lean) | Wave operator package, Sec. 5.1.1 parallelogram identity Eq. (5.1), and Sec. 5.1.2 Goursat problem Eq. (5.2) |
| [WaveMixed.lean](Papers/arxiv_2204_09408/WaveMixed.lean) | Sec. 5.1.3 first mixed problem representations Eqs. (5.4)–(5.5), uniqueness, and matching necessity |
| [WaveMixedRegularity.lean](Papers/arxiv_2204_09408/WaveMixedRegularity.lean) | Sec. 5.1.3 matching sufficiency (`waveMixed_classical_solution`), iff characterization (`waveMixed_matching_iff`), and joint witness |
| [DarbouxGeometry.lean](Papers/arxiv_2204_09408/DarbouxGeometry.lean) | Sec. 5.2 Darboux sector, characteristic sequence `P_i, M_i, N_i`, `darbouxOperator`, convergence, and Eq. (5.7) telescoping |
| [DarbouxLinear.lean](Papers/arxiv_2204_09408/DarbouxLinear.lean) | `extDarbouxOne`, `C²` regularity of `darbouxOperator`, and classical solvability/uniqueness for Eq. (5.8) |
| [DarbouxNonlinear.lean](Papers/arxiv_2204_09408/DarbouxNonlinear.lean) | Sec. 5.2 global existence, `C²` regularity, and uniqueness for the nonlinear Darboux problem Eqs. (5.6)–(5.7) |
| [GoursatLinear.lean](Papers/arxiv_2204_09408/GoursatLinear.lean) | Sec. 5.3 Volterra representation Eq. (5.10), `C¹` global existence, and uniqueness for Eq. (5.9) |
| [GoursatRegularity.lean](Papers/arxiv_2204_09408/GoursatRegularity.lean) | Sec. 5.3 `C²` regularity upgrade (`goursatLinear_c2_regularity`) and global `C²` existence/uniqueness (`goursatLinear_exists_c2_solution`) |
| [WitnessesAndErrata.lean](Papers/arxiv_2204_09408/WitnessesAndErrata.lean) | Non-degenerate curvilinear `A γᵢ ≠ 0` witness, Section 5 joint non-vacuity checks, and literal-typo counterexamples |

## Correspondence with Source Claims

| Paper Item (`char_pal_gen.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Sec. 2: Eq. (2.1), `A u`, hyperbolicity | `hyperbolicOp`, `IsHyperbolicOn`, `IsSemilinearSolution` |
| Sec. 2: Eqs. (2.2)–(2.3), parametric ODE | `IsCharacteristicOn`, `characteristic_quadratic_decomposition_*`, `characteristic_parametric_curve` |
| Sec. 3: Defs. 1–3 (`Π`, vertices, opposite vertices) | `charParallelogram`, `IsCharVertex`, `AreOppositeVertices`, `IsCharDiffeoOn` |
| Sec. 3: Remarks 1–2 (reparametrization invariance) | `charParallelogram_comp_strictMono`, `exists_deriv_eq_zero_of_not_monotone`, `monotone_or_antitone_of_jacobianDet2_ne_zero` |
| Sec. 3: Lemma 3.1, Eq. (3.1), `β, K, K̃` | `betaCoeff`, `kernelK`, `kernelKTilde`, `lemma_3_1` |
| Sec. 4: Theorem 4.1, Eq. (4.1) | `theorem_4_1`, `theorem_4_1_oriented`, `theorem_4_1_closure` |
| Sec. 4: Theorem 4.2 (converse mean-value theorem) | `tendsto_avg_rect_integral`, `tendsto_diffQuot_rect_partialX₁X₂`, `theorem_4_2` |
| Sec. 5.1.1: Wave parallelogram identity, Eq. (5.1) | `wave_parallelogram_identity`, `wave_parallelogram_identity_oriented` |
| Sec. 5.1.2: Wave Goursat problem, Eq. (5.2) | `waveGoursatSol`, `waveGoursat_representation`, `waveGoursat_classical_solution` |
| Sec. 5.1.3: First mixed problem, Eqs. (5.3)–(5.5), matching (L411) | `waveMixedUpperSol`, `waveMixedLowerSol`, `waveMixedSol`, `IsWaveMixedMatching`, `waveMixed_representation`, `waveMixed_unique`, `waveMixed_matching_necessary`, `waveMixed_classical_solution`, `waveMixed_matching_iff` |
| Sec. 5.2: Nonlinear & linear second Darboux, Eqs. (5.6)–(5.8) | `darbouxP`, `darbouxOperator`, `darboux_integral_representation`, `darboux_linear_classical_solution`, `darboux_linear_unique`, `IsDarbouxNonlinearSol`, `darbouxNonlinear_unique`, `darbouxNonlinear_exists_c2_solution` |
| Sec. 5.3: Linear second-order Goursat, Eqs. (5.9)–(5.10) | `IsGoursatClassicalSol`, `SatisfiesGoursatIntEq`, `goursatLinear_representation`, `goursatLinear_exists_c1_solution`, `goursatLinear_unique_pde`, `goursatLinear_c2_regularity`, `goursatLinear_exists_c2_solution` |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2204_09408
lake exe axioms --module Papers.arxiv_2204_09408
```

## Formalization Notes

All references below are to the compiled LaTeX source `char_pal_gen.tex` (`arXiv:2204.09408`, V. I. Korzyuk and J. V. Rudzko, *"Curvilinear parallelogram identity and mean-value property for a semilinear hyperbolic equation of second-order"*, DOI: `10.32523/2077-9879-2024-15-2-61-74`). All listed discrepancies are typographical or variable-indexing slips in the display formulas rather than mathematical errors in the theorems themselves; each substantive formula discrepancy has a formally verified counterexample under standard Lean axioms in [WitnessesAndErrata.lean](Papers/arxiv_2204_09408/WitnessesAndErrata.lean).

### Typographical and Formula Discrepancies

1. **Second boundary condition in Eq. (5.2) (`char_pal_gen.tex:359`, Section 5.1.2)**
   - **Printed text**: `u(x_1, x_2 = a x_1) = \phi^{(1)}(x_1), \quad u(x_1, x_2 = -a x_1) = \phi^{(1)}(x_2), \quad x_1 > 0`.
   - **Intended formulation**: `u(x_1, -a x_1) = \phi^{(2)}(x_1)` for `x_1 > 0`, as confirmed by the hypothesis `\phi^{(2)} \in C^2([0, \infty))` (`char_pal_gen.tex:362`), `\phi^{(1)}(0) = \phi^{(2)}(0)`, and the solution formula (`char_pal_gen.tex:366`).
   - **Lean verification**: `Papers.arxiv_2204_09408.erratum_eq_5_2_boundary_counterexample` (`WitnessesAndErrata.lean`) shows for `a = 1`, `f = 0`, `\phi^{(1)}(t) = t`, `\phi^{(2)} = 0` that the intended Goursat solution `u` satisfies `u(1, -1) = 0 ≠ -1 = \phi^{(1)}(-1)`.

2. **Swapped independent variables in Eq. (5.3) (`char_pal_gen.tex:382–383`, Section 5.1.3)**
   - **Printed text**: `u(0, x_2) = \phi(x_1)`, `\partial_{x_1} u(0, x_2) = \psi(x_2)` (`x_1 > 0`), and `u(x_1, 0) = \mu(x_1)` (`x_2 > 0`).
   - **Intended formulation**: `u(0, x_2) = \phi(x_2)` and `\partial_{x_1} u(0, x_2) = \psi(x_2)` for `x_2 > 0`, together with `u(x_1, 0) = \mu(x_1)` for `x_1 > 0`, matching Figure 3 (`char_pal_gen_wave_firstmixed.eps`) and Eqs. (5.4)–(5.5).
   - **Lean verification**: `Papers.arxiv_2204_09408.erratum_eq_5_3_boundary_counterexample` (`WitnessesAndErrata.lean`) proves that no function `v` can satisfy `∀ x₁ > 0, ∀ x₂ > 0, v (0, x₂) = x₁`, whereas setting `x₁ = 0` in `u(0, x_2) = \phi(x_1)` forces `u(0, 2) = 0 ≠ 2 = \phi(2)` for the explicit solution with `\phi(t) = t`.

3. **Corner subtraction term in Eq. (5.10) (`char_pal_gen.tex:498`, Section 5.3)**
   - **Printed text**: `u(\mathbf{x}) = \phi(x_2) + \psi(x_1) - \psi(x_2^{(0)}) + \dots`.
   - **Intended formulation**: `-\psi(x_1^{(0)})` (equivalently `-\phi(x_2^{(0)})` under the compatibility condition `\phi(x_2^{(0)}) = \psi(x_1^{(0)})` at `char_pal_gen.tex:495`).
   - **Lean verification**: `Papers.arxiv_2204_09408.erratum_eq_5_10_corner_counterexample` (`WitnessesAndErrata.lean`) exhibits `x₁₀ = 1`, `x₂₀ = 2`, `a = b = c = f = 0`, `\phi(x_2) = 0`, `\psi(x_1) = x_1 - 1`, where `u(x_1, x_2) = x_1 - 1` solves Eq. (5.9) and the repaired Eq. (5.10), yet at `(3, 3)` we have `u(3, 3) = 2 ≠ 1 = \phi(3) + \psi(3) - \psi(2) + 0`.

### Minor Notation and Typographical Slips

- **`char_pal_gen.tex:158, 181` (Section 3)**: writes `y_1 = \gamma_1(x_1, x_2), y_1 = \gamma_2(x_1, x_2)` (typographical repeat of `y_1` for `y_2`).
- **`char_pal_gen.tex:195–196, 202` (Lemma 3.1 proof)**: writes `g_1(\mathbf{y}) + g_2(\mathbf{y})` instead of `g_1(y_1) + g_2(y_2)`, evaluates the denominator `2(\dots)` at `(\gamma_1^{-1}(\mathbf{y}), \gamma_2^{-1}(\mathbf{y}))` instead of `\mathbf{z}` inside the `\mathbf{z}`-integral, and prints `\mathfrak{D}(g_1)` for both `j = 1, 2` on line 202.
- **`char_pal_gen.tex:228, 254, 262` (Theorems 4.1–4.2)**: omits vertex letter `D` before the fourth vertex tuple `(\gamma_1^{-1}(l_2, r_1), \gamma_2^{-1}(l_2, r_1))` on lines 228 and 262, and assigns Eq. (4.3) a mismatched internal label `3.3` in the LaTeX source on line 254.
- **`char_pal_gen.tex:429` (Section 5.2)**: writes `M_i := (\beta^{-1} x_2^{(i)}, x_2)`, omitting the superscript `^(i)` on the second coordinate `x_2^{(i)}`.
