# Formalization of `arXiv:2202.10213`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A harmonic framework for stepsize selection in gradient methods*
(`arXiv:2202.10213`).

## Source & Attribution

- **Title**: *A harmonic framework for stepsize selection in gradient methods*
- **Author(s)**: Giulia Ferrandi, Michiel E. Hochstenbach, Natasa Krejic
- **Copyright**: Copyright © 2022 Giulia Ferrandi, Michiel E. Hochstenbach, Natasa Krejic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.10213 (`arXiv:2202.10213v2`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All mathematical definitions and proofs in `Papers/arxiv_2202_10213/` compile with zero `sorry`s
strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
custom axioms or external megatheorems.

- **Formalized theoretical content (Sections 1–6)**: Covers all theoretical definitions,
  identities, propositions, lemmas, algorithms, and theorems from Sections 1–6 of `harmstep.tex`,
  including explicit finite-dimensional formal counterexamples and sharp repairs/characterizations
  for three source discrepancies in Section 3.5 (`harmstep.tex:459, 475`), Section 3.6
  (`harmstep.tex:496–499`), and Section 4.3 (`harmstep.tex:691`) (see
  [Formalization Notes](#formalization-notes)), plus explicit `n = 2` intended-domain non-vacuity
  witnesses (`Nonlinear.lean`). For the `ITER` strategy (`Section 3.7`, `harmstep.tex:530–534`,
  which sets `τ₁ = 0`, defines `τ_k = k α_k^{BB2}` for `k ≥ 2`, and states an existential bound
  `∃ ρ > 1` for `k > ρ - 1`—valid at `ρ = 2`—writing `β_k(τ_k)` in prose for inverse stepsize
  `α_k(τ_k)`), `quadTBBInvStep_iterTarget_bounds` and `quadTBBInvStep_iterTarget_bounds_all`
  generalize the bound to any `1 < ρ ≤ k` and all `s ≠ 0`.
- **Algorithm 2 curvature guard (`Nonlinear.lean`)**: In `nonlinTBBState`, Line 8 of Algorithm 2
  (`harmstep.tex:904`, written `s_kᵀ y_k < 0`) is implemented as
  `if 0 < ⟪sk, yk⟫_ℝ then tbbStep sk yk (τ (k + 1)) else altStep sk yk`, routing the degenerate
  boundary `⟪sk, yk⟫_ℝ = 0` to `altStep` alongside `⟪sk, yk⟫_ℝ < 0` to guard zero-division in
  `BB1` and non-SPD average Hessians (`harmstep.tex:887`), without affecting safeguarding or
  global stationarity.
- **Empirical experiments (Section 7)**: Section 7 (`harmstep.tex:919–1164`, including
  `remark2` at `harmstep.tex:1073–1076`, Tables 1–4, and Figures 2–6) consists of numerical
  benchmarks on synthetic quadratic problems (`QP1–QP3`), 65 SuiteSparse matrices, and 26
  unconstrained nonlinear test problems. The stepsize definitions `abbMinStep`, `abbBonThreshold`,
  and `abbBonStep` (`Section 7.1`) are formalized in `Defs.lean`, while empirical
  iteration/evaluation statistics and plots are outside theorem-proving scope (the referenced
  `images/fig*.pdf` files are absent from the bundled LaTeX source archive).

## Canonical Shared Carriers

Statements use canonical shared objects from `Mathlib`, `TauCeti`, and `PaperLib`:

- `EuclideanSpace ℝ (Fin n)` and `InnerProductGeometry.angle` (`Mathlib`) for finite-dimensional
  Euclidean inner products and vector angles.
- `Matrix.PosDef`, `Matrix.IsHermitian`, `LinearMap.IsSymmetric.eigenvalues`,
  `LinearMap.IsSymmetric.eigenvectorBasis`, and `ContinuousLinearMap.rayleighQuotient` (`Mathlib`)
  for SPD Hessians, sorted spectral decompositions, and Rayleigh quotients.
- `Matrix.weightedNorm`, `Matrix.weightedNorm_nonneg`, and `Matrix.weightedNorm_sq_of_posSemidef`
  (`PaperLib.Analysis.Matrix.WeightedNorm`) for SPD-weighted Euclidean norms.
- `Matrix.l2CondNumber`, `Matrix.l2CondNumber_def`, and `Matrix.one_le_l2CondNumber`
  (`PaperLib.Analysis.Matrix.Perturbation`) alongside
  `Matrix.IsHermitian.minEigenvalue`, `Matrix.IsHermitian.maxEigenvalue`,
  `Matrix.IsHermitian.eigenvaluesInc`, `Matrix.rayleighQuotient`, and
  `Matrix.PosDef.l2_opNorm_mul_l2_opNorm_inv` (`PaperLib.Analysis.Matrix.HermitianInverse`,
  `PaperLib.Analysis.Matrix.Interlacing`) for Euclidean condition numbers and spectra.
- `Optimization.bbStepLong`, `Optimization.bbStepShort`, `Optimization.gradStepSeq`,
  `Optimization.bbStepLong_minimizes_secant`, and `Optimization.bbStepShort_minimizes_invSecant`
  (`PaperLib.Optimization.FirstOrder.BarzilaiBorwein`).
- `Optimization.ConvergesRLinearlyTo`, `Optimization.convergesRLinearlyTo_iff_exists_norm_le`,
  `Optimization.convergesRLinearlyTo_of_eventually_le`, `.tendsto`, and `.tendsto_dist_zero`
  (`PaperLib.Optimization.FirstOrder.DiscreteKLRate`) for R-linear convergence.
- `Optimization.quadraticEnergy`, `Optimization.isMinOn_quadraticEnergy_iff_eq`,
  `Optimization.IsSPD`, `Optimization.isSPD_toEuclideanCLM_of_posDef`,
  `Optimization.reducedOp_toEuclideanCLM`, and `Optimization.linearResidual`
  (`PaperLib.Optimization.FirstOrder.SubspaceGradientDescent`).
- `Optimization.windowMax`, `Optimization.nonmonotoneBacktrackExp`,
  `Optimization.nonmonotoneBacktrackStep`, `Optimization.windowMax_add_block_le`,
  `Optimization.windowMax_le_init_add_sum`, and `Optimization.forall_ge_of_sublevel_ge`
  (`PaperLib.Optimization.NonmonotoneLineSearch.Basic`) for Grippo–Lampariello–Lucidi (GLL)
  nonmonotone backtracking.
- `TauCeti.HasLipschitzGrad`, `Optimization.averageHessianMat`,
  `Optimization.averageHessianMat_apply`, `Optimization.gradient_ofLp_eq_add_averageHessianMat_mulVec`,
  and `Optimization.hessianMat` (`PaperLib.Optimization.SelfConcordant.Defs`) for the
  segment-averaged Hessian and `L`-smoothness.

## Module Architecture

| File | Sections | Key Formalized Items |
| :--- | :--- | :--- |
| [Papers/arxiv_2202_10213.lean](Papers/arxiv_2202_10213/) | Root | Re-exports all eight submodules under `Papers.arxiv_2202_10213` |
| [Defs.lean](Papers/arxiv_2202_10213/Defs.lean) | Sec. 1–3, 3.6–3.7, 4, 6, 7.1 | `bb1Step`, `bb2Step`, `tbbStep`, `quadTBBStep`, `harmonicRitz_galerkin_tfae`, `harmonicRitz_pencil_iff`, `harmonicRitzValue_eq_add_target` (Eq. (2)), `sortedEigenvalues`, `lambdaMin`/`lambdaMax`, `l2CondNumber_eq_lambdaMax_div_lambdaMin` (`Matrix.l2CondNumber`), `shiftedCondNumber`, `NotEigenvector`, `convexCombTarget`, `posTarget` (`IBB2 ρ`), `iterTarget` (`ITER`), `abbStep`, `cotTarget` (Eq. (16)), `abbMinStep`, `abbBonStep`, `quadObj`, `quadTBBState` (Algorithm 1) |
| [HarmonicStepsize.lean](Papers/arxiv_2202_10213/HarmonicStepsize.lean) | Sec. 3.1–3.2 | `quadBB1InvStep_div_quadBB2InvStep` & `quadBB2Step_div_quadBB1Step` (Eq. (5)), `prop:beta` (`quadTBBStep_eq_mobius_*`, `quadTBBStep_strictAntiOn_*`, `tendsto_quadTBBStep_atTop`/`atBot`, spectral bounds, `quadTBBStepExt_bijOn`), inverse `α(τ)` counterpart, `hasDerivAt_quadTBBStep_rel_zero`, `isBigO_quadTBBStep_rel_zero`, `isBigO_quadTBBStep_rel_atTop`/`atBot` |
| [SecantRegularization.lean](Papers/arxiv_2202_10213/SecantRegularization.lean) | Sec. 3.4–3.7 | `isMinOn_bb1InvStep_secant` & `isMinOn_bb2InvStep_invSecant` (Eq. (8)), `isMinOn_shifted_secant_tbbInvStep` & `eq_tbbInvStep_of_le_shifted_secant` (`prop:bbsec-shift`), `isMinOn_weighted_secant`, explicit `W ∈ {1, A, A - τ I, τ I - A}` `Matrix.weightedNorm` minimizers (`lemma:min-norm`), unconditional `shiftedCondNumber_monotoneOn_Iio` / `_antitoneOn_Ioi` / `_le_condNumber_*` and non-scalar `shiftedCondNumber_strictMonoOn_Iio` / `_strictAntiOn_Ioi` / `_lt_condNumber_*`, `hasDerivAt_shiftedCondNumber_zero`, `tbbStep_convexCombTarget` (`CON`), `tbbStep_posTarget_eq_affine`, `convexCombStep_bounds`, `quadTBBInvStep_posTarget_eq_and_bounds` (`IBB2 ρ`), `quadTBBInvStep_iterTarget_bounds`, `tendsto_iterTarget_atTop`, `tendsto_quadTBBInvStep_iterTarget_sub_bb1InvStep` (`ITER`, Eq. (15)) |
| [AdaptiveBB.lean](Papers/arxiv_2202_10213/AdaptiveBB.lean) | Sec. 4.1–4.2 | `abbStep_eq_ite_cos_sq`, `sin_angle_map_asymptotic`, `abb_cos_sandwich` & `abb_cos_sandwich_nhds` (`prop:abb-cos`), `quadBB1Step_rel_err_bound` / `_nhds` & `quadBB2Step_rel_err_bound` / `_nhds` (`prop:sens-bb`), `quadTBBStep_rel_err_bound` / `_nhds`, `maxEigWeightedDiff_div_sq_le`, and `tendsto_maxTargetSensitivity_{atTop,atBot,zero}` (Sec. 4.2) |
| [CotangentStep.lean](Papers/arxiv_2202_10213/CotangentStep.lean) | Sec. 4.3 | `cotAngleTarget_strictMonoOn`, `tendsto_cotAngleTarget_*`, `quadTBBStep_cotAngleTarget_strictAntiOn`, `tendsto_quadTBBStep_cotAngleTarget_*`, repaired strict bracketing `quadTBBStep_cotTarget_bounds` |
| [Convergence.lean](Papers/arxiv_2202_10213/Convergence.lean) | Sec. 5 | Spectral decompositions `gradComp` / `errComp`, `SatisfiesConvAssumption` (`assumption`), `tbb_bounds_satisfiesConvAssumption_and_contraction` (`lemma:propertyA`), `gradComp_zero_succ_le` (`lemma:first-component`), `gradComp_succ_le` (`lemma:other-components`), `tbb_quad_rLinear_convergence` (`thm:dai`) via `Optimization.ConvergesRLinearlyTo`, `quadUniqueMin`, `tbb_quad_err_rLinear_convergence`, `tbb_quad_tendsto_uniqueMin` |
| [TargetConvergence.lean](Papers/arxiv_2202_10213/TargetConvergence.lean) | Sec. 3.7, 4.3, 5 | `nonposTarget_satisfiesConvAssumption`, `cotTarget_rLinear_convergence`, `posTarget_rLinear_convergence` (`ρ > 2`, `remark1`), `iterTarget_rLinear_convergence` (`k ≥ 3`), and Algorithm 1 theorems for arbitrary `0 < β₀` (`quadTBBState_rLinear_convergence_of_nonpos`, `quadTBBState_err_rLinear_convergence_of_nonpos`, `quadTBBState_tendsto_uniqueMin_of_nonpos`, `quadTBBState_stopping_eventually`) |
| [Nonlinear.lean](Papers/arxiv_2202_10213/Nonlinear.lean) | Sec. 6, Witnesses | `gradient_sub_eq_matOp_averageHessianMat`, `tbbStep_eq_quadTBBStep_averageHessianMat`, `safeguardStep`, `nonlinWindowRef`, `nonlinArmijoStep`, `nonlinTBBState` (Algorithm 2), `nonlinTBBState_snd_mem_Icc`, `nonlinTBBState_armijo_step`, `nonlinTBBState_sublevel`, `nonlinTBBState_liminf_norm_gradient_eq_zero`, `witness2D_steps_strict_order`, `hasLipschitzGrad_witnessQuad2D`, `averageHessianMat_witnessQuad2D`, `witnessQuadTBBState_props`, `witnessNonlinTBBState_props`, `witness_abb_cos_sandwich_nhds`, `cotTarget_bounds_source_erratum_counterexample`, `convexCombStep_inv_secant_source_erratum_counterexample`, `shiftedCondNumber_source_erratum_counterexample` |

## Formalization Notes

This section records statement discrepancies identified between the compiled LaTeX source
(`harmstep.tex`, `arXiv:2202.10213`, dated 2022-02-21) and its
formalized Lean 4 counterpart in `Papers/arxiv_2202_10213/`. All proofs—including the explicit
counterexamples and sharp repairs below—are verified strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

### 1. Reversed inequality for the cotangent target family (`Section 4.3`, `harmstep.tex:691`)

- **Source statement (`harmstep.tex:691`)**: Immediately after proving that the cotangent target
  `τ_k = -cos^q ∠(s_{k-1}, y_{k-1}) / sin^r ∠(s_{k-1}, y_{k-1})` decreases from `β_k^{BB1}` to
  `β_k^{BB2}` as `∠(s_{k-1}, y_{k-1})` increases on `(0, π/2)`, Section 4.3 remarks:
  *"We point out that in the quadratic case the targets (16) are negative, which implies that the
  corresponding stepsize has the same bounds as `β_k^{CON}` in Section 3.7 (`harmstep.tex:512`):
  `β_k^{BB1} ≤ β_k(τ_k) ≤ β_k^{BB2}`."*
- **Discrepancy**: On a strictly convex quadratic problem (`A` symmetric positive definite) with a
  non-eigenvector step `s`, the BB steps satisfy `0 < β^{BB2}_A(s) < β^{BB1}_A(s)` (Section 3.1,
  Eq. (5)), and in Section 3.7 (`harmstep.tex:512`) the convex combination bounds are stated as
  `β^{BB2} ≤ β^{CON} ≤ β^{BB1}`. In `harmstep.tex:691`, the inequality signs are written in the
  opposite direction (`β_k^{BB1} ≤ β_k(τ_k) ≤ β_k^{BB2}`), which reverses the true ordering.
- **Formal counterexample (`Papers.arxiv_2202_10213.cotTarget_bounds_source_erratum_counterexample`)**:
  In `Papers/arxiv_2202_10213/Nonlinear.lean`, taking `n = 2`, `A = diag(1, 4)` (`A.PosDef`),
  `s = (1, 1)ᵀ` (`NotEigenvector A s`), and `q = r = 1 > 0` yields `cos ∠(s, A s) = 5 / √34`,
  `sin ∠(s, A s) = 3 / √34`, `τ = -5 / 3 < 0`, `β^{BB2}_A(s) = 5 / 17`, `β_A(s, -5 / 3) = 25 / 76`,
  `β^{BB1}_A(s) = 2 / 5`, hence strictly `5 / 17 < 25 / 76 < 2 / 5` and a formal refutation of
  `quadBB1Step A s ≤ quadTBBStep A s (cotTarget s (matOp A s) q r) ∧ quadTBBStep A s (cotTarget s (matOp A s) q r) ≤ quadBB2Step A s`.
- **Sharp repair (`Papers.arxiv_2202_10213.quadTBBStep_cotTarget_bounds`)**:
  In `Papers/arxiv_2202_10213/CotangentStep.lean`, the strict bracketing
  `quadBB2Step A s < quadTBBStep A s (cotTarget s (matOp A s) q r)` and
  `quadTBBStep A s (cotTarget s (matOp A s) q r) < quadBB1Step A s` is proved for every SPD matrix
  `A`, non-eigenvector `s`, and parameters `q, r : ℝ`.

### 2. Unheld inverse-secant minimization remark for `β^{CON}(ζ)` (`Section 3.6`, `harmstep.tex:496–499`)

- **Source statement (`harmstep.tex:496–499`)**: For the Dai–Zhang–Liu convex combination stepsize
  `β_k^{CON}(ζ_k) = ζ_k β_k^{BB1} + (1 - ζ_k) β_k^{BB2}` (`ζ_k ∈ [0, 1]`), Section 3.6 remarks:
  *"Its inverse minimizes a linear combination of secant conditions, i.e.,
  `argmin_α ‖ζ (α s_{k-1} - y_{k-1}) + (1 - ζ) (s_{k-1} - α^{-1} y_{k-1})‖`."*
- **Discrepancy**: Even on a strictly convex quadratic problem (`A` SPD, `y = A s`, `s` a
  non-eigenvector) with `ζ ∈ (0, 1)`, the inverse `(β^{CON}(ζ))⁻¹` does **not** in general minimize
  `α ↦ ‖ζ (α s - y) + (1 - ζ) (s - α⁻¹ y)‖`. (In Dai–Zhang–Liu [2019], the convex combination
  combines the stepsizes directly rather than minimizing the unweighted Euclidean norm of the
  indicated linear combination at `(β^{CON}(ζ))⁻¹`.)
- **Formal counterexample (`Papers.arxiv_2202_10213.convexCombStep_inv_secant_source_erratum_counterexample`)**:
  In `Papers/arxiv_2202_10213/Nonlinear.lean`, taking `n = 2`, `A = diag(1, 4)` (`A.PosDef`),
  `s = (1, 1)ᵀ` (`NotEigenvector A s`), `y = A s = (1, 4)ᵀ`, and `ζ = 1 / 2` gives
  `β^{BB1}_A(s) = 2 / 5`, `β^{BB2}_A(s) = 5 / 17`, `β^{CON}(1 / 2) = 59 / 170`, and
  `α_* = (β^{CON}(1 / 2))⁻¹ = 170 / 59 > 0`, whereas `α = 11 / 4 > 0` strictly reduces the objective
  norm: `‖(1 / 2)(α s - y) + (1 / 2)(s - α⁻¹ y)‖ < ‖(1 / 2)(α_* s - y) + (1 / 2)(s - α_*⁻¹ y)‖`.
- **Valid secant characterization (`tbbStep_convexCombTarget`, `isMinOn_shifted_secant_tbbInvStep`, `isMinOn_weightedNorm_sub_smul_one`)**:
  In `Papers/arxiv_2202_10213/SecantRegularization.lean`, for `ζ ∈ [0, 1)` the realization
  `β^{CON}(ζ) = β(s, y, τ(ζ))` with `τ(ζ) = -(ζ / (1 - ζ)) α^{BB2} ≤ 0` shows that
  `(β^{CON}(ζ))⁻¹` minimizes the **shifted secant norm** `‖s - (α - τ(ζ))⁻¹ (y - τ(ζ) s)‖`
  over `α ≠ τ(ζ)` (`isMinOn_shifted_secant_tbbInvStep`) and, in the SPD quadratic case `y = A s`,
  minimizes the **weighted secant norm** `‖y - α s‖_{A - τ(ζ) I}` over `α ∈ ℝ`
  (`isMinOn_weightedNorm_sub_smul_one`); at `ζ = 1`, `(β^{CON}(1))⁻¹ = α^{BB1}` minimizes
  `‖y - α s‖` (`isMinOn_bb1InvStep_secant`).

### 3. Shifted condition-number monotonicity and scalar-SPD edge cases (`Section 3.5`, `harmstep.tex:459, 475`)

- **Source statements (`harmstep.tex:459, 475`)**:
  - At `harmstep.tex:459`: *"Consider the function `φ: (-∞, 0] → [1, ∞)` given by
    `φ(t) = (λₙ - t)/(λ₁ - t)`. Since this function is strictly monotonically decreasing on the
    domain `(-∞, 0]`, we conclude that `κ(A - τ I) < κ(A)`."*
  - At `harmstep.tex:475`: *"For `τ > λₙ + λ₁`, the condition number of the shifted matrix `A - τ I`
    decreases monotonically"* (and implies `< κ(A)`).
- **Discrepancy**:
  1. For non-scalar SPD `A` (`λ₁ < λₙ`), `φ'(t) = (λₙ - λ₁)/(λ₁ - t)² > 0` for `t < λ₁`, so
     `φ(t) = (λₙ - t)/(λ₁ - t)` is strictly **increasing** on `(-∞, λ₁)` (and on `(-∞, 0]`),
     rather than strictly decreasing as stated at `harmstep.tex:459`. Since `τ < 0` lies to the
     left of `0`, strict increase still implies `φ(τ) < φ(0) = κ(A)` when `λ₁ < λₙ`.
  2. For scalar SPD `A = λ I` (`λ₁ = λₙ`, permitted under the standing SPD hypothesis),
     `κ(A - τ I) ≡ 1 = κ(A)` for all `τ < λ₁` and `τ > λₙ`, so neither strict monotonicity
     (`StrictAntiOn`) nor strict reduction `κ(A - τ I) < κ(A)` (`τ < 0` at `harmstep.tex:459`,
     `τ > λₙ + λ₁` at `harmstep.tex:475`) holds without the non-scalar condition `λ₁ < λₙ`.
- **Formal counterexamples (`Papers.arxiv_2202_10213.shiftedCondNumber_source_erratum_counterexample`)**:
  In `Papers/arxiv_2202_10213/Nonlinear.lean`, taking:
  - `n = 2`, `A = diag(1, 4)` (`A.PosDef`, `λ₁ = 1 < 4 = λₙ`) proves
    `StrictMonoOn (shiftedCondNumber hA) (Set.Iic 0)` and refutes
    `StrictAntiOn (shiftedCondNumber hA) (Set.Iic 0)`; and
  - `m = 1`, `B = I₁ = (1 : Matrix (Fin 1) (Fin 1) ℝ)` (`B.PosDef`, `λ₁ = λₙ = 1`) proves
    `(-1 : ℝ) < 0 ∧ ¬ (shiftedCondNumber hB (-1) < B.l2CondNumber)`,
    `¬ StrictAntiOn (shiftedCondNumber hB) (Set.Iic 0)`,
    `lambdaMax hB + lambdaMin hB < 3 ∧ ¬ (shiftedCondNumber hB 3 < B.l2CondNumber)`, and
    `¬ StrictAntiOn (shiftedCondNumber hB) (Set.Ioi (lambdaMax hB))`.
- **Sharp repairs (`Papers.arxiv_2202_10213.SecantRegularization`)**:
  - *Unconditional (`hA : A.PosDef`, `[NeZero n]`)*: `shiftedCondNumber_monotoneOn_Iio`
    (`MonotoneOn` on `(-∞, λ₁)`), `shiftedCondNumber_le_condNumber_of_nonpos`
    (`κ(A - τ I) ≤ Matrix.l2CondNumber A` for `τ ≤ 0`), `shiftedCondNumber_antitoneOn_Ioi`
    (`AntitoneOn` on `(λₙ, ∞)`), and `shiftedCondNumber_le_condNumber_of_ge_add`
    (`κ(A - τ I) ≤ Matrix.l2CondNumber A` for `λₙ + λ₁ ≤ τ`).
  - *Non-scalar (`λ₁ < λₙ`)*: `shiftedCondNumber_strictMonoOn_Iio` (`StrictMonoOn` on `(-∞, λ₁)`),
    `shiftedCondNumber_lt_condNumber_of_neg` (`κ(A - τ I) < Matrix.l2CondNumber A` for `τ < 0`),
    `shiftedCondNumber_strictAntiOn_Ioi` (`StrictAntiOn` on `(λₙ, ∞)`), and
    `shiftedCondNumber_lt_condNumber_of_gt_add` (`κ(A - τ I) < Matrix.l2CondNumber A` for
    `τ > λₙ + λ₁`).
