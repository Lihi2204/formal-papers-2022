# Symmetries of the Black-Scholes-Merton Equation for European Options (`arXiv:2212.12476v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of L.N. Bakirova, M.A. Shurygina, and V.V. Shurygin, jr., *Symmetries of the Black-Scholes-Merton equation for European options* (`arXiv:2212.12476v1`, 2022-12-03, `math.AP`), covering all definitions, Lie point symmetry classifications, commutator tables, invariant subalgebra reductions, reduced ODEs, and exact special/closed-form solutions in `main.tex`.

All theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero registered `PaperLib` megatheorems, zero conditional `RH`/`GRH` axioms, and zero conjecture hypotheses. All declarations live strictly in `namespace Papers.arxiv_2212_12476` on canonical `Mathlib` and `PaperLib` carriers (`Manifold.ScalarPdeVectorField 3`, `Manifold.ScalarJet3 3`, `Manifold.IsScalarPde3SymmetryOn`, `Complex.kummerM`, `Complex.tricomiU`, `Real.whittakerM`, `Real.whittakerW`, `Real.besselJ`, `Real.besselY`).

## Formalization Context

- **Full coverage**: Every compiled definition, Lie point symmetry, commutator table (Subsections 2.1–2.3), invariant ansatz, reduced ODE, and special/closed-form solution in `main.tex` (`arXiv:2212.12476v1`) is formalized. Note that Subsections 2.2.2, 2.2.3, 2.2.5, and 2.2.6 in the source preprint end at Euler ODE reductions without stating closed-form solutions (all four reductions are formalized), and Subsection 2.3.4 states the reduced constant-coefficient ODE (`recipZeroOde4`), for which `RecipZeroSubalgebras34.lean` additionally states and verifies the explicit exponential solution `recipZeroExpSol`.
- **Minor printed discrepancies (Case 1 repairs)**: Eighteen minor typographical discrepancies in Section 2 of `arXiv:2212.12476v1` are logged in [Formalization Notes](#formalization-notes), refuted via explicit counterexample theorems proved under standard Lean axioms (`ErrataConstRecipNonzero.lean`, `ErrataRecipZero.lean`), and repaired in the reduction modules so every PDE-to-ODE and explicit-solution theorem holds unconditionally.
- **Joint standing-hypothesis non-vacuity**: `Papers.arxiv_2212_12476.bsm_standing_hypotheses_nonvacuous` exhibits an explicit non-degenerate witness (`u(x, y, t) = x`) satisfying all standing parameter constraints (`|ρ| < 1`, `f₀ ≠ 0`, `k ≠ 0`, `β ≠ 0`) and PDE domains across general, constant-volatility, `g ≠ 0`, and `g = 0` regimes.

## Module Map

Root export: [`Papers/arxiv_2212_12476.lean`](Papers/arxiv_2212_12476/)

| Module | Source correspondence (`main.tex`) | Main contents |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2212_12476/Defs.lean) | Sec. 1 (`83–176`) | Coordinates `(x, y, t)` on `Fin 3 → ℝ`, domains (`bsmGeneralDomain`, `bsmReciprocalDomain`, `bsmPositiveTimeDomain`), PDEs (`bsmPde`, `bsmReciprocalPde`), all 10 symmetry vector fields (`bsmX1`–`bsmRecipZeroX5`), smoothness |
| [`ReductionCalculus.lean`](Papers/arxiv_2212_12476/ReductionCalculus.lean) | Sec. 2 (`181–665`) | Coordinate directional derivative (`HasSpatialDerivAt`), jet composition (`bsmReciprocalPde_jet3Ext_mul_comp`), quadratic potential (`quadLogY`), and `actionBase` invariance helpers |
| [`Prolongation.lean`](Papers/arxiv_2212_12476/Prolongation.lean) | Sec. 1 (`83–176`) | 1st/2nd-order Olver prolongation formulas for projectable `u`-affine vector fields and explicit `prolong3Action` evaluations for `bsmPde` and `bsmReciprocalPde` |
| [`SymmetriesGeneralConst.lean`](Papers/arxiv_2212_12476/SymmetriesGeneralConst.lean) | Sec. 1 (`113–137`) | Symmetry proofs for arbitrary smooth `f(y)` (`X₁, X₂, X₃, X_b`) and constant `f(y) = f₀` (`X₄, X₅, X₆`) |
| [`MainTheorem.lean`](Papers/arxiv_2212_12476/MainTheorem.lean) | Sec. 1 (`114–176`) | Symmetry proofs for `f(y) = k / (y - m)` (`g ≠ 0` and `g = 0`), bundled classification `bsm_lie_symmetries_main_theorem`, and `bsm_standing_hypotheses_nonvacuous` |
| [`ConstVolAlgebra.lean`](Papers/arxiv_2212_12476/ConstVolAlgebra.lean) | Subsec. 2.1 (`198–214`) | Complete `6 × 6` Lie bracket table `bsmConstVol_lieBracket_table` (`f = f₀`) |
| [`ConstVolSubalgebra1.lean`](Papers/arxiv_2212_12476/ConstVolSubalgebra1.lean) | Subsec. 2.1.1 (`223–242`) | `{Y₁, Y₂}` ansatz, repaired ODE `constVolReducedOde1`, and Kummer solution `constVolKummerSol` |
| [`ConstVolSubalgebras23.lean`](Papers/arxiv_2212_12476/ConstVolSubalgebras23.lean) | Subsec. 2.1.2–2.1.3 (`244–290`) | `{Y₂, X₄ + k X₃}` and repaired `{Y₂, X₆ - k X₃}` invariant reductions, ODEs, and closed-form solutions |
| [`ConstVolSubalgebras45.lean`](Papers/arxiv_2212_12476/ConstVolSubalgebras45.lean) | Subsec. 2.1.4–2.1.5 (`292–355`) | `{X₅, X₄ + k X₃}` repaired ODE reduction and `{X₅, X₆}` repaired ansatz `constVolPot5`, ODE, and closed-form solution |
| [`RecipNonzeroAlgebra.lean`](Papers/arxiv_2212_12476/RecipNonzeroAlgebra.lean) | Subsec. 2.2 (`371–389`) | Complete `5 × 5` Lie bracket table `bsmRecipNonzero_lieBracket_table` (`f = k/(y-m)`, `g ≠ 0`, repaired `[X₄, X₅]`) |
| [`RecipNonzeroWhittaker.lean`](Papers/arxiv_2212_12476/RecipNonzeroWhittaker.lean) | Subsec. 2.2.1 (`394–419`) | `{X₁ + a X₃, X₂ + b X₃}` reduction and repaired Whittaker solution `recipNonzeroWhittakerSol` |
| [`RecipNonzeroEuler23.lean`](Papers/arxiv_2212_12476/RecipNonzeroEuler23.lean) | Subsec. 2.2.2–2.2.3 (`421–451`) | `{X₁ + a X₃, X₄}` and `{X₂ + b X₃, X₄}` invariant reductions and repaired Euler ODEs |
| [`RecipNonzeroSubalgebra4.lean`](Papers/arxiv_2212_12476/RecipNonzeroSubalgebra4.lean) | Subsec. 2.2.4 (`454–481`) | `{X₂ + b X₃, X₅ + p X₃}` reduction and repaired Bessel solution `recipNonzeroBesselSol` |
| [`RecipNonzeroSubalgebras56.lean`](Papers/arxiv_2212_12476/RecipNonzeroSubalgebras56.lean) | Subsec. 2.2.5–2.2.6 (`483–520`) | `{X₂ + a X₁, X₄}` and `{X₂ + a X₁, X₅}` invariant reductions and repaired Euler ODEs |
| [`RecipZeroAlgebra.lean`](Papers/arxiv_2212_12476/RecipZeroAlgebra.lean) | Subsec. 2.3 (`534–548`) | Complete `5 × 5` Lie bracket table `bsmRecipZero_lieBracket_table` (`f = k/(y-m)`, `g = 0`) |
| [`RecipZeroSubalgebra1.lean`](Papers/arxiv_2212_12476/RecipZeroSubalgebra1.lean) | Subsec. 2.3.1 (`553–574`) | `{X₁ + a X₃, X₂ + b X₃}` invariant reduction and Whittaker solution `recipZeroWhittakerSol` |
| [`RecipZeroSubalgebra2.lean`](Papers/arxiv_2212_12476/RecipZeroSubalgebra2.lean) | Subsec. 2.3.2 (`577–610`) | `{X₂ + b X₃, X₄}` invariant reduction and repaired two-parameter Kummer solution `recipZeroKummerSol` |
| [`RecipZeroSubalgebras34.lean`](Papers/arxiv_2212_12476/RecipZeroSubalgebras34.lean) | Subsec. 2.3.3–2.3.4 (`612–664`) | `{X₂ + b X₃, X₅}` and `{X₄, X₅}` repaired ansatz/ODE reductions, `recipZeroPowerExpSol`, and `recipZeroExpSol` |
| [`ErrataConstRecipNonzero.lean`](Papers/arxiv_2212_12476/ErrataConstRecipNonzero.lean) | Subsec. 2.1–2.2 | Counterexamples (`erratum1_*` through `erratum12_*`) for printed discrepancies 1–12 |
| [`ErrataRecipZero.lean`](Papers/arxiv_2212_12476/ErrataRecipZero.lean) | Subsec. 2.3 | Counterexamples (`erratum13_*` through `erratum17_*`) for printed discrepancies 13–17 |

## Verification

Verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s via scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2212_12476'`, and `lake exe axioms --module 'Papers.arxiv_2212_12476'`.

## Formalization Notes

Source: L.N. Bakirova, M.A. Shurygina, and V.V. Shurygin, jr., *Symmetries of the Black-Scholes-Merton equation for European options*, `arXiv:2212.12476v1` (`main.tex`, 2022-12-03).

All items below are minor typographical discrepancies in the printed formulas of Section 2 (`arXiv:2212.12476v1`) under standing parameter and domain hypotheses (`|ρ| < 1`, `f₀ ≠ 0`, `k ≠ 0`, `β ≠ 0`, `g ≠ 0` or `g = 0`, `0 < x`, `m < y`, `0 < t`, and nonnegative discriminants). Each discrepancy has an explicit counterexample theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2212_12476/ErrataConstRecipNonzero.lean` and `Papers/arxiv_2212_12476/ErrataRecipZero.lean`, while the corresponding amended formulas and all downstream invariant-ansatz, ODE-reduction, and PDE-solution theorems are proved in the main reduction modules. Standing-hypothesis joint non-vacuity is proved in `Papers.arxiv_2212_12476.bsm_standing_hypotheses_nonvacuous`.

---

### Subsection 2.1: Constant Volatility (`f(y) = f₀`)

### 1. Subsection 2.1.1 — Missing `f₀` factor on `w` in the reduced ODE (`main.tex:231`)
- **Printed form**: The coefficient of `w(y)` in the reduced ODE (`main.tex:229-231`) omits the factor `f₀`:
  `((k₂ - 1)(f₀² k₂ + 2 r) + 2 k₁) w(y)`.
- **Amended form**: `f₀ ((k₂ - 1)(f₀² k₂ + 2 r) + 2 k₁) w(y)` (`Papers.arxiv_2212_12476.constVolReducedOde1`).
- **Disproof theorem**: `Papers.arxiv_2212_12476.erratum1_constVol_ode1_missing_f0` (`ErrataConstRecipNonzero.lean`), showing at `f₀ = 2, w = id` that `k₁ = 3` solves `constVolPaperOde1` while violating `bsmPde`, whereas `k₁ = 2` solves `bsmPde` everywhere while `constVolPaperOde1 ... = -2 ≠ 0`.
- **Amended downstream verification**: `bsmPde_constVolAnsatz1_iff`, `constVolKummerSol_solves_reducedOde1`, and `constVolKummerSol_solves_bsmPde` (`ConstVolSubalgebra1.lean`).

### 2. Subsection 2.1.3 — Generator sign in subalgebra `{Y₂, X₆ + k X₃}` (`main.tex:266`)
- **Printed form**: Subsection 2.1.3 (`main.tex:266`) labels the second generator `X₆ + k X₃` while stating the invariant ansatz with `- k e^{-α t} y / (β² f₀)` (`main.tex:270-272`).
- **Amended form**: The generator preserving the invariant ansatz and matching the printed reduced ODE and solution is `X₆ - k X₃`.
- **Disproof theorem**: `Papers.arxiv_2212_12476.erratum2_constVol_subalgebra3_sign` (`ErrataConstRecipNonzero.lean`), proving that `constVolAnsatz3` with `constVolClosedSol3` solves `bsmPde` and is annihilated by `bsmConstX6 - k • bsmX3`, whereas `(bsmConstX6 + k • bsmX3).actionBase` evaluates to `2 u(z) ≠ 0`.
- **Amended downstream verification**: `constVolAnsatz3_invariant`, `bsmPde_constVolAnsatz3_iff`, `constVolClosedSol3_solves_reducedOde3`, and `constVolClosedSol3_solves_bsmPde` (`ConstVolSubalgebras23.lean`).

### 3. Subsection 2.1.4 — Constant term inside the `e^{α t}` bracket (`main.tex:314`)
- **Printed form**: The constant term inside the `4 e^{α t}` coefficient of `w(t)` (`main.tex:314`) ends with `- 1`.
- **Amended form**: The constant term is `+ k f₀³ β ρ³` (`Papers.arxiv_2212_12476.constVolReducedOde4`).
- **Disproof theorem**: `Papers.arxiv_2212_12476.erratum3_constVol_ode4_constant_term` (`ErrataConstRecipNonzero.lean`), constructing the smooth integrating-factor solution `w(t)` of `constVolReducedOde4` on `(-1/4, ∞)` inducing a `bsmPde` solution at `z = ![1, 0, 0]`, while `constVolPaperOde4 ... w 0 = -9/2 ≠ 0`.
- **Amended downstream verification**: `constVolAnsatz4_invariant` and `bsmPde_constVolAnsatz4_iff` (`ConstVolSubalgebras45.lean`).

### 4. Subsection 2.1.5 — Missing denominator in `φ(x, y, t)` (`main.tex:340-345`)
- **Printed form**: The exponent `φ(x, y, t)` (`main.tex:340-344`) omits dividing by `2 β² f₀² (α t - ρ²)` (while `ψ(t)` at `main.tex:337` is exact).
- **Amended form**: Divide `constVolPaperPhi5` by `2 β² f₀² (α t - ρ²)` (`Papers.arxiv_2212_12476.constVolPot5`, compared exactly in `constVolPot5_eq_paperPsi5_add_paperPhi5_div`).
- **Disproof theorem**: `Papers.arxiv_2212_12476.erratum4_constVol_ansatz5_phi_denom` (`ErrataConstRecipNonzero.lean`), proving `constVolPaperAnsatz5` violates `X₅` invariance, `X₆` invariance, and `bsmPde` at `z = ![1, 1, 1]`.
- **Amended downstream verification**: `constVolAnsatz5_invariant`, `bsmPde_constVolAnsatz5_iff`, `constVolClosedSol5_solves_reducedOde5`, and `constVolClosedSol5_solves_bsmPde` (`ConstVolSubalgebras45.lean`).

### 5. Subsection 2.1.5 — Missing factor `t` in `ξ(t)` (`main.tex:353`)
- **Printed form**: The first summand inside `ξ(t)` (`main.tex:353`) reads `α β² (α t - ρ²) ((2 r + f₀²)² - 8 f₀² α)`, omitting the factor `t`.
- **Amended form**: `α β² t (α t - ρ²) ((2 r + f₀²)² - 8 f₀² α)` (`Papers.arxiv_2212_12476.constVolClosedSol5`, matching `constVolReducedOde5`).
- **Disproof theorem**: `Papers.arxiv_2212_12476.erratum5_constVol_sol5_missing_t` (`ErrataConstRecipNonzero.lean`), proving `constVolPaperClosedSol5` fails both `constVolReducedOde5` and `bsmPde` at `z = ![1, 0, 1]`.
- **Amended downstream verification**: `constVolClosedSol5_solves_reducedOde5` and `constVolClosedSol5_solves_bsmPde` (`ConstVolSubalgebras45.lean`).

---

### Subsection 2.2: Reciprocal Volatility (`f(y) = k / (y - m)`, `g ≠ 0`)

### 6. Subsection 2.2 — `X₂` coefficient in `[X₄, X₅]` (`main.tex:388`)
- **Printed form**: The commutator table entry `[X₄, X₅]` (`main.tex:388`) has `(g² ρ k / β + 2 r) X₂`.
- **Amended form**: `(g² ρ k / β + 2 g r) X₂` (`Papers.arxiv_2212_12476.lieBracket_bsmRecipNonzeroX4_bsmRecipNonzeroX5`).
- **Disproof theorem**: `Papers.arxiv_2212_12476.erratum6_recipNonzero_bracket_X4_X5` (`ErrataConstRecipNonzero.lean`), verifying at `g = 3, r = 1, x = 1` that the `∂_x` components differ by `4 ≠ 0`.
- **Amended downstream verification**: `bsmRecipNonzero_lieBracket_table` (`RecipNonzeroAlgebra.lean`).

### 7. Subsection 2.2.1 — Sign in the Whittaker exponent `γ` (`main.tex:412`)
- **Printed form**: `γ = -1/2 + k b ρ / β` (`main.tex:412`).
- **Amended form**: `γ = -1/2 - k b ρ / β` (`Papers.arxiv_2212_12476.recipNonzeroWhittakerSol`).
- **Disproof theorem**: `Papers.arxiv_2212_12476.erratum7_recipNonzero_whittaker_gamma` (`ErrataConstRecipNonzero.lean`), showing `recipNonzeroPaperWhittakerSol` collapses to `2 y` at `κ = 1/2, ν = 0`, giving `recipNonzeroOde1 ... = -2 ≠ 0` and violating `bsmReciprocalPde`.
- **Amended downstream verification**: `recipNonzeroOde1_whittakerSol` and `bsmReciprocalPde_recipNonzeroWhittakerSol` (`RecipNonzeroWhittaker.lean`).

### 8. Subsection 2.2.2 — Swapped `r` and `g` in the `h w'` bracket (`main.tex:432`)
- **Printed form**: The coefficient of `h w'` in the reduced Euler ODE (`main.tex:432`) prints `2 a - g (r + 1)` and `a - g (r + 1)`.
- **Amended form**: `2 a - r (g + 1)` and `a - r (g + 1)` (`Papers.arxiv_2212_12476.recipNonzeroOde2`).
- **Disproof theorem**: `Papers.arxiv_2212_12476.erratum8_recipNonzero_ode2_rg` (`ErrataConstRecipNonzero.lean`), where `w = id` satisfies `recipNonzeroOde2` everywhere and solves `bsmReciprocalPde`, while `recipNonzeroPaperOde2 ... id 1 = 3/4 ≠ 0`.
- **Amended downstream verification**: `bsmReciprocalPde_recipNonzeroAnsatz2` and `bsmReciprocalPde_recipNonzeroAnsatz2_eq_zero` (`RecipNonzeroEuler23.lean`).

### 9. Subsection 2.2.3 — Missing `(b - 1)` factor on `w` (`main.tex:450`)
- **Printed form**: The `w(h)` coefficient in the reduced Euler ODE (`main.tex:450`) omits the overall factor `(b - 1)`.
- **Amended form**: Multiply the entire `w(h)` coefficient by `(b - 1)` (`Papers.arxiv_2212_12476.recipNonzeroOde3`).
- **Disproof theorem**: `Papers.arxiv_2212_12476.erratum9_recipNonzero_ode3_b_sub_one` (`ErrataConstRecipNonzero.lean`), where at `b = 1` the constant function `w = 1` satisfies `recipNonzeroOde3` and `bsmReciprocalPde`, whereas `recipNonzeroPaperOde3 ... 1 1 = 20 ≠ 0`.
- **Amended downstream verification**: `bsmReciprocalPde_recipNonzeroAnsatz3` and `bsmReciprocalPde_recipNonzeroAnsatz3_eq_zero` (`RecipNonzeroEuler23.lean`).

### 10. Subsection 2.2.4 — Radicand in Bessel order `n` (`main.tex:479`)
- **Printed form**: The radicand inside `n` (`main.tex:479`) prints `4 (ρ² - 1) k² b² - 4 k (4 β ρ - k) b + β²`.
- **Amended form**: `4 (ρ² - 1) k² b² + 4 k (k - ρ β) b + β²` (`Papers.arxiv_2212_12476.recipNonzeroBesselSol`).
- **Disproof theorem**: `Papers.arxiv_2212_12476.erratum10_recipNonzero_bessel_order` (`ErrataConstRecipNonzero.lean`), reducing `recipNonzeroPaperBesselSol` at `n = 1/2` to `√(2/π) h sin(√h)`, which gives `recipNonzeroOde4 ... 1 = -16 √(2/π) sin 1 ≠ 0` and violates `bsmReciprocalPde`.
- **Amended downstream verification**: `recipNonzeroOde4_besselSol` and `bsmReciprocalPde_recipNonzeroBesselSol` (`RecipNonzeroSubalgebra4.lean`).

### 11. Subsection 2.2.5 — Constant term inside the `h w'` bracket (`main.tex:495`)
- **Printed form**: The constant term inside the `h w'` bracket of the reduced Euler ODE (`main.tex:495`) reads `2 g β²`.
- **Amended form**: `2 (g - 4 r) β²` (`Papers.arxiv_2212_12476.recipNonzeroOde5`).
- **Disproof theorem**: `Papers.arxiv_2212_12476.erratum11_recipNonzero_ode5_g_sub_4r` (`ErrataConstRecipNonzero.lean`), where `w = id` satisfies `recipNonzeroOde5` and `bsmReciprocalPde`, while `recipNonzeroPaperOde5 ... id 1 = 16 ≠ 0`.
- **Amended downstream verification**: `bsmReciprocalPde_recipNonzeroAnsatz5` and `bsmReciprocalPde_recipNonzeroAnsatz5_eq_zero` (`RecipNonzeroSubalgebras56.lean`).

### 12. Subsection 2.2.6 — Missing factor `2 g² β²` on `w` (`main.tex:519`)
- **Printed form**: The `w(h)` term in the reduced Euler ODE (`main.tex:519`) reads `(g - r)(g - 2 r) w(h)`.
- **Amended form**: `2 g² β² (g - r)(g - 2 r) w(h)` (`Papers.arxiv_2212_12476.recipNonzeroOde6`).
- **Disproof theorem**: `Papers.arxiv_2212_12476.erratum12_recipNonzero_ode6_factor` (`ErrataConstRecipNonzero.lean`), where `w = id` satisfies `recipNonzeroOde6` and `bsmReciprocalPde`, while `recipNonzeroPaperOde6 ... id 1 = -3 ≠ 0`.
- **Amended downstream verification**: `bsmReciprocalPde_recipNonzeroAnsatz6` and `bsmReciprocalPde_recipNonzeroAnsatz6_eq_zero` (`RecipNonzeroSubalgebras56.lean`).

---

### Subsection 2.3: Reciprocal Volatility (`f(y) = k / (y - m)`, `g = 0`)

### 13 & 13b. Subsection 2.3.2 — Radicand in Kummer parameter `γ` and duplicate constant `C₁` (`main.tex:604, 609`)
- **Printed forms**:
  - (`main.tex:609`) The radicand inside `γ` prints `4 (ρ² - 1) k² b² + 4 k (k - 4 ρ β) b + β²`.
  - (`main.tex:604`) Both Kummer basis functions `M` and `U` are multiplied by `C₁`.
- **Amended forms**: Radicand `4 (ρ² - 1) k² b² + 4 k (k - ρ β) b + β²` and two independent integration constants `C₁, C₂` (`Papers.arxiv_2212_12476.recipZeroKummerSol`).
- **Counterexample theorems**:
  - `Papers.arxiv_2212_12476.erratum13_recipZero_kummer_gamma` (`ErrataRecipZero.lean`), evaluating `recipZeroPaperKummerSol` at `(C₁, C₂) = (0, 1)` (`w = √2`, giving `recipZeroOde2 ... = -4 √2 ≠ 0` and violating `bsmReciprocalPde`) as well as the literal `C₁ = 1` combination (`recipZeroOde2 ... < 0`).
  - `Papers.arxiv_2212_12476.erratum13b_recipZero_duplicate_C1` (`ErrataRecipZero.lean`), proving that no scalar choice `C₁ = C₂` can represent the valid `U`-branch solution `recipZeroKummerSol ... 0 1` at `b = 0`.
- **Amended downstream verification**: `recipZeroOde2_kummerSol` and `bsmReciprocalPde_recipZeroKummerSol` (`RecipZeroSubalgebra2.lean`).

### 14. Subsection 2.3.3 — Missing square on `β` in `φ(t, y)` (`main.tex:623`)
- **Printed form**: The first denominator in `φ(t, y)` (`main.tex:623`) reads `2 β t`.
- **Amended form**: `2 β² t` (`Papers.arxiv_2212_12476.recipZeroAnsatz3`).
- **Disproof theorem**: `Papers.arxiv_2212_12476.erratum14_recipZero_ansatz3_phi` (`ErrataRecipZero.lean`), proving `recipZeroPaperAnsatz3` instantiated with the exact solution `w(h) = h^{-1/2}` fails both `bsmRecipZeroX5` invariance and `bsmReciprocalPde` at `z = ![1, 1, 1]`.
- **Amended downstream verification**: `recipZeroAnsatz3_invariant`, `bsmReciprocalPde_recipZeroAnsatz3`, and `bsmReciprocalPde_recipZeroPowerExpSol` (`RecipZeroSubalgebras34.lean`).

### 15. Subsection 2.3.3 — Sign of `ρ β` in the `h² w` bracket (`main.tex:633`)
- **Printed form**: The `h² w` coefficient in the reduced ODE (`main.tex:633`) contains `k (b - 1) - k b ρ² - ρ β`.
- **Amended form**: `k (b - 1) - k b ρ² + ρ β` (`Papers.arxiv_2212_12476.recipZeroOde3`), matching both the PDE substitution and the `+ 4 b k β ρ` term in the indicial quadratic (`main.tex:644`).
- **Disproof theorem**: `Papers.arxiv_2212_12476.erratum15_recipZero_ode3_sign` (`ErrataRecipZero.lean`), where `w(h) = h⁻¹` satisfies `recipZeroOde3` and `bsmReciprocalPde`, while `recipZeroPaperOde3 ... w 1 = -4 ≠ 0`.
- **Amended downstream verification**: `bsmReciprocalPde_recipZeroAnsatz3`, `recipZeroOde3_powerExpSol`, and `bsmReciprocalPde_recipZeroPowerExpSol` (`RecipZeroSubalgebras34.lean`).

### 16. Subsection 2.3.3 — Missing factor `2` in exponential denominator of `w(h)` (`main.tex:639`)
- **Printed form**: The exponential factor in `w(h)` (`main.tex:639`) divides by `β² h`.
- **Amended form**: Divide by `2 β² h` (`Papers.arxiv_2212_12476.recipZeroPowerExpSol`).
- **Disproof theorem**: `Papers.arxiv_2212_12476.erratum16_recipZero_sol3_exp_denom` (`ErrataRecipZero.lean`), showing `recipZeroPaperPowerExpSol` yields `recipZeroOde3 ... 1 = -7 e⁻³ ≠ 0` and `bsmReciprocalPde ... = -7/8 ≠ 0` at `z = ![1, 2, 1]`.
- **Amended downstream verification**: `recipZeroOde3_powerExpSol` and `bsmReciprocalPde_recipZeroPowerExpSol` (`RecipZeroSubalgebras34.lean`).

### 17. Subsection 2.3.4 — Sign of the `w'` term in `{X₄, X₅}` (`main.tex:664`)
- **Printed form**: The reduced ODE (`main.tex:664`) prints `+ k β (k + β ρ - 2 k ρ²) w'`.
- **Amended form**: `- k β (k + β ρ - 2 k ρ²) w'` (`Papers.arxiv_2212_12476.recipZeroOde4`).
- **Disproof theorem**: `Papers.arxiv_2212_12476.erratum17_recipZero_ode4_sign` (`ErrataRecipZero.lean`), where `w(h) = e^{5 h / 6}` solves `recipZeroOde4` everywhere and `bsmReciprocalPde` at `z = ![1, 1, 1]`, whereas `recipZeroPaperOde4 ... w h = (50/3) e^{5/6} ≠ 0`.
- **Amended downstream verification**: `bsmReciprocalPde_recipZeroAnsatz4`, `recipZeroOde4_expSol`, and `bsmReciprocalPde_recipZeroExpSol` (`RecipZeroSubalgebras34.lean`).

## Source & Attribution

- **Title**: *Symmetries of the Black-Scholes-Merton equation for European options*
- **Author(s) / Creator(s)**: Landysh N. Bakirova, Marina A. Shurygina, Vadim V. Shurygin, (published on arXiv as L.N. Bakirova, M.A. Shurygina, V.V. Shurygin, jr.)
- **Copyright**: Copyright © 2022 Landysh N. Bakirova, Marina A. Shurygina, Vadim V. Shurygin, (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.12476 (`arXiv:2212.12476`, pinned version `arXiv:2212.12476v1`, `arXiv math.AP (2022)`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (statements, proofs, and minor typographical repairs translated and formalized in Lean 4). No endorsement by or affiliation with the original authors or copyright holders is implied.
