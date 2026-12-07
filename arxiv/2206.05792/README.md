# Berezansky–Braverman (`arXiv:2206.05792`) in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Leonid Berezansky and Elena Braverman, *"Exponential stability for a system of second and first order delay differential equations"*, *Applied Mathematics Letters* 132 (2022), paper #108127, under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero open-conjecture axioms.

All formalization declarations reside in `namespace Papers.arxiv_2206_05792` (`Papers/arxiv_2206_05792.lean` and `Papers/arxiv_2206_05792/*.lean`), built on canonical carriers and general reusable theory from `Mathlib`, `TauCeti`, and `PaperLib`.

## Formalization Notes

All discrepancies below are recorded against `main.tex`
(`arXiv:2206.05792`, Berezansky and Braverman, *Applied Mathematics Letters* 132 (2022), #108127).
Each item is a localized Case-1 discrepancy repaired in the formalization, with formal standard-Lean-axiom
counterexamples or adjusted formulations committed in `Papers/arxiv_2206_05792/`.

1. **Strict `t < t_0` supremum in the definition of uniform exponential stability (`main.tex:195`)**
   - *Compiled source*: The uniform exponential stability inequality on `main.tex:195` takes the
     initial-history norm over `t < t_0`:
     `max{|x(t)|, |u(t)|} ≤ M e^{-μ(t - t_0)} sup_{t < t_0} (|φ₁(t)| + |φ₂(t)| + |ψ(t)|)` for `t ≥ t_0`.
   - *Issue*: Modifying `φ₁` only at the endpoint `t = t₀` (for example `φ₁ = 1_{{0}}`, `φ₂ = 0`,
     `ψ = 0` at `t₀ = 0`) leaves `sup_{t < 0} (|φ₁(t)| + |φ₂(t)| + |ψ(t)|) = 0` while the solution
     satisfies `x(0) = 1`, falsifying the bound at `t = 0` for every admissible system (including
     exponentially stable constant-coefficient systems).
   - *Disproof & repair*: Proved under standard Lean axioms in
     `Papers.arxiv_2206_05792.not_isUniformlyExpStableStrictLt_of_isAdmissible` and
     `Papers.arxiv_2206_05792.not_isUniformlyExpStableStrictLt_of_constant_stable_eq`
     (`Papers/arxiv_2206_05792/WellPosedness.lean`). Amended in `initSupNorm` / `IsUniformlyExpStable`
     by taking the supremum over `[t₀ - Δ, t₀]` (`t ≤ t₀`), matching `t ≤ t₀` in `(2.5)` (`main.tex:171`),
     with implication bridge `isUniformlyExpStable_of_strictLt` (`Papers/arxiv_2206_05792/Defs.lean`).

2. **Local absolute continuity of `\dot{u}` under `L^∞` forcing (`main.tex:183`)**
   - *Compiled source*: `main.tex:182–185` defines a solution `(x, u)` of `(2.3)–(2.5)` as having
     "locally absolutely continuous on `[t_0, ∞)` derivatives `\dot{x}` and `\dot{u}`" under
     assumption `(a2)` (`f₁, f₂ ∈ L^∞[t₀, ∞)`).
   - *Issue*: With merely essentially bounded forcing `f₂ ∈ L^∞[t₀, ∞)` (such as `f₂ = 1_{[1, ∞)}` with
     zero coefficients and zero initial data at `t₀ = 0`), the unique Carathéodory solution
     `(x, u) = (0, t ↦ max 0 (t - 1))` exists on `ℝ` and satisfies `\dot{u}(t) = f₂(t)` a.e., whereas
     `\dot{u}` has a unit jump discontinuity at `t = 1` and cannot be locally absolutely continuous
     (or continuous) on `[0, ∞)`. The intended Carathéodory regularity requires `x`, `\dot{x}`, and `u`
     (not `\dot{u}`) to be locally absolutely continuous on `[t₀, ∞)`.
   - *Disproof & repair*: Proved under standard Lean axioms in
     `Papers.arxiv_2206_05792.exists_admissibleForcing_no_locallyAC_deriv_u`
     (`Papers/arxiv_2206_05792/WellPosedness.lean`). Repaired to `ODE.IsLocallyACOnIci u t₀` in
     `IsCoupledDelaySol` (`Papers/arxiv_2206_05792/Defs.lean`).

3. **Strict positivity `X(t, s) > 0` on the diagonal `t = s` in Lemma 1.2 (`main.tex:246`)**
   - *Compiled source*: Lemma 1.2 (`\label{lemma2.3}`, `main.tex:246`) states `$X(t, s) > 0$,
     $t \geq s \geq t_0$` while defining the fundamental function `X(t, s)` with initial value
     `X(s, s) = 0` (`main.tex:233`).
   - *Issue*: Because `X(s, s) = 0`, strict positivity fails on the diagonal `t = s`; strict positivity
     holds on `t > s ≥ t₀`, and nonnegativity `X(t, s) ≥ 0` holds on `t ≥ s ≥ t₀`.
   - *Disproof & repair*: Proved under standard Lean axioms in
     `Papers.arxiv_2206_05792.not_secondOrderFundamentalFun_pos_diagonal` and
     `Papers.arxiv_2206_05792.exists_lemma23_const_not_pos_diagonal`
     (`Papers/arxiv_2206_05792/Theorem31.lean`). Repaired to `t > s ≥ t₀` (`0 < X(t, s)`) and
     `t ≥ s ≥ t₀` (`0 ≤ X(t, s)`) in `lemma23_fundamental_stability` (and in
     `PaperLib/Analysis/ODE/SecondOrderStability.lean`).

4. **Missing `\tau_1` entry in row 2 of the decoupled `5 × 5` matrix (`main.tex:500`)**
   - *Compiled source*: In Remark item 1) (`main.tex:498–504`), the second row of the five-column
     array reads `\left\|\frac{a_2}{a_1}\right\|_{[t_0,\infty)}&0&0&0\\` (4 entries instead of 5),
     omitting `& \tau_1` at column 3 from the `(3.0)` stability matrix (`main.tex:269`).
   - *Repair*: Formalized Remark item 1) with the complete `5 × 5` matrix `stabilityMatrix t₀ eq`
     specialized to `a₃ = 0, b₂ = 0` (having `eq.τ₁` at entry `(1, 2)` in 0-based indexing) and with
     the equivalent `3 × 3` second-order delay-block matrix (`Papers/arxiv_2206_05792/MainTheorem.lean`).

## Source & Attribution

- **Title**: *Exponential stability for a system of second and first order delay differential equations*
- **Author(s)**: Leonid Berezansky, Elena Braverman
- **Copyright**: Copyright © 2022 Leonid Berezansky, Elena Braverman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.05792 (`arXiv:2206.05792v1`); DOI: https://doi.org/10.1016/j.aml.2022.108127; *Applied Mathematics Letters*, Volume 132 (October 2022), paper #108127
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Discrepancy Notes

Every compiled mathematical definition, well-posedness claim, lemma, theorem, corollary, example, and decoupled remark in `main.tex` is formalized in full under standard Lean axioms:

- **Case-1 source discrepancies**: Four localized discrepancies in `main.tex` are logged in `## Formalization Notes` alongside formal standard-Lean-axiom counterexamples/witnesses and adjusted formulations (`t ≤ t₀` initial supremum vs. literal `t < t₀` at `main.tex:195`; `u` locally absolutely continuous vs. literal `\dot{u}` locally absolutely continuous under `L^∞` forcing at `main.tex:183`; `X(t, s) > 0` for `t > s ≥ t₀` vs. literal `t ≥ s ≥ t₀` at `main.tex:246`; and the omitted `τ₁` entry in row 2 of the decoupled `5 × 5` matrix at `main.tex:500`).
- **Numerical check in Example 3.1**: At `main.tex:482`, the paper estimates `r(\tilde{A}) ≈ 0.8443 < 1` numerically (via MATLAB or Wolfram Alpha). The formalization (`perronRoot_example41UpperMatrix_lt_one`) proves `r(\tilde{A}) < 1` exactly using the positive subinvariant weight vector `w = (1, 0.6, 1, 0.6, 0.3)`.
- **Literature pointers in Remark 1)–2)**: `main.tex:509, 512–513` notes that the decoupled second-order criterion coincides with a corollary of `[B, Theorem 1]` and that `σ₁ B₁ < 1` can be improved to `3/2` (`[SB]`). Both Remark consequences derived from Theorem 2.1 (`remark_decoupled_system_uniformExpStable`, `remark_scalar_secondOrder_uniformExpStable`, `remark_scalar_secondOrder_uniformExpStable_fiveByFive`, and `remark_scalar_firstOrder_uniformExpStable`) are formally proved; the passing external literature comparison with `3/2` is outside the theorem chain.

## Compiled Source Correspondence

Note that `main.tex` resets section-numbered `lemma` and `theorem` counters from `1` (`\section{Introduction and Preliminaries}` is Section 1, `\section{The Main Result}` is Section 2, `\section{Example and Discussion}` is Section 3), so compiled PDF numbering differs from internal LaTeX `\label` suffixes (`lemma2.2` compiles as Lemma 1.1, `theorem3.1` as Theorem 2.1, etc.).

| Compiled Item (`main.tex`) | Lean 4 Declaration(s) | File |
|:--- |:--- |:--- |
| System `(2.1)–(2.2)`, assumption `(a1)` (`main.tex:149–160`) | `CoupledDelayEq`, `CoupledDelayEq.IsAdmissible`, `CoupledDelayEq.maxDelay` | `Defs.lean` |
| System `(2.3)–(2.5)`, `(a2)`, Carathéodory solution (`main.tex:161–186`) | `IsAdmissibleInitial`, `initSupNorm`, `IsAdmissibleForcing`, `vel`, `IsCoupledDelaySol` | `Defs.lean` |
| Existence and uniqueness (`main.tex:188`) | `coupledSol`, `isCoupledDelaySol_coupledSol`, `exists_isCoupledDelaySol`, `existsUnique_isCoupledDelaySol` | `WellPosedness.lean` |
| Uniform exponential stability (`main.tex:190–198`) | `IsUniformlyExpStable`, `IsUniformlyExpStableStrictLt`, `isUniformlyExpStable_of_strictLt` | `Defs.lean` |
| Note 1 disproof (`\sup_{t < t_0}`, `main.tex:195`) | `not_isUniformlyExpStableStrictLt_of_isAdmissible`, `not_isUniformlyExpStableStrictLt_of_constant_stable_eq` | `WellPosedness.lean` |
| Note 2 disproof (`\dot{u}` locally AC, `main.tex:183`) | `exists_admissibleForcing_no_locallyAC_deriv_u` | `WellPosedness.lean` |
| **Lemma 1.1** (`\label{lemma2.2}`, Bohl–Perron, `main.tex:216–225`) | `bohlPerron_uniformExpStable` | `BohlPerron.lean` |
| Fundamental function & **Lemma 1.2** (`\label{lemma2.3}`, `(2.8)`, `main.tex:228–250`) | `lemma23_fundamental_stability` (via `ODE.secondOrderFundamentalFun` and `PaperLib.Analysis.ODE.SecondOrderStability`) | `Theorem31.lean` |
| Note 3 disproof (`X(t, s) > 0` at `t = s`, `main.tex:246`) | `not_secondOrderFundamentalFun_pos_diagonal`, `exists_lemma23_const_not_pos_diagonal` | `Theorem31.lean` |
| Matrix `A` (`(3.0)`) & bounds (`main.tex:265–280`) | `stabilityMatrix`, `Theorem31Bounds`, `exists_admissible_theorem31Bounds_perronRoot_lt_one` | `Defs.lean` |
| **Theorem 2.1** (`\label{theorem3.1}`, `(3.1)–(3.12)`, `main.tex:276–379`) | `theorem31_uniformExpStable`, `theorem31_uniformExpStable_of_isNonsingularMMatrix` | `Theorem31.lean` |
| **Corollary 2.2** (`\label{c3.1}`, `(3.13)–(3.14)`, `main.tex:388–429`) | `corollary31_uniformExpStable`, `corollary31_uniformExpStable_undelayed` | `MainTheorem.lean` |
| **Example 3.1** (`(4.1)–(4.2)`, `main.tex:435–486`) | `example41Eq`, `example41UpperMatrix`, `example41Eq_isAdmissible`, `example41Eq_bounds`, `stabilityMatrix_example41Eq_le`, `perronRoot_example41UpperMatrix_lt_one`, `example41Eq_perronRoot_lt_one`, `example41Eq_isUniformlyExpStable` | `Example.lean` |
| **Remark item 1)** (`a₃ = 0, b₂ = 0`, `main.tex:489–509`) | `decoupledStabilityMatrix`, `secondOrderStabilityMatrix`, `IsScalarSecondOrderDelaySol`, `IsScalarSecondOrderUniformlyExpStable`, `remark_decoupled_system_uniformExpStable`, `remark_scalar_secondOrder_uniformExpStable`, `remark_scalar_secondOrder_uniformExpStable_fiveByFive` | `MainTheorem.lean` |
| **Remark item 2)** (`\sigma_1 B_1 < 1`, `main.tex:511–513`) | `IsScalarFirstOrderDelaySol`, `IsScalarFirstOrderUniformlyExpStable`, `remark_scalar_firstOrder_uniformExpStable` | `MainTheorem.lean` |

## Module Map

### Paper Modules (`Papers/arxiv-2206.05792`)
- `Papers/arxiv_2206_05792.lean`: Root export module importing all paper submodules.
- `Papers/arxiv_2206_05792/Defs.lean`: Essential supremum API, system `(2.1)–(2.2)` data and admissibility `(a1)`, initial/forcing admissibility `(a2)`, `vel` and `IsCoupledDelaySol`, repaired and literal uniform exponential stability predicates, stability matrix `(3.0)`, `Theorem31Bounds`, and joint non-vacuity witness.
- `Papers/arxiv_2206_05792/WellPosedness.lean`: A.e. forcing invariance, local Grönwall perturbation stability, global Carathéodory existence and uniqueness via Bielecki contraction and interval stitching, and Case-1 formalization notes counterexamples (`main.tex:195`, `main.tex:183`).
- `Papers/arxiv_2206_05792/BohlPerronBound.lean`: Closed-graph Banach-space uniform boundedness operator estimate (`bp_bounded_of_t₀`) and step-average velocity bound (`bp_xu_vel_bound`).
- `Papers/arxiv_2206_05792/BohlPerronCutoff.lean`: Smooth `C¹` Hermite cutoff perturbations, bounded exponential weight functions, and compact-forcing cutoff extensions.
- `Papers/arxiv_2206_05792/BohlPerron.lean`: Proof of Lemma 1.1 (Bohl–Perron theorem) via weighted tail bounds and `[0, t₀]` Grönwall rebasing.
- `Papers/arxiv_2206_05792/Theorem31.lean`: Proof of Lemma 1.2 (with diagonal formalization note witness), interval `L^∞` estimates `(3.1)–(3.5)`, M-matrix estimate `(3.12)`, and Theorem 2.1 (`theorem31_uniformExpStable`, `theorem31_uniformExpStable_of_isNonsingularMMatrix`).
- `Papers/arxiv_2206_05792/MainTheorem.lean`: Proof of Corollary 2.2 (via explicit `5 × 5` leading principal minors) and Remark items 1)–2) for decoupled second-order and first-order scalar delay equations.
- `Papers/arxiv_2206_05792/Example.lean`: Proof of Example 3.1 (`(4.1)–(4.2)`).
- `## Formalization Notes`: Formal record of the four Case-1 source discrepancies and their standard-Lean-axiom counterexamples/repairs.

### Reusable `PaperLib` Modules Added
- `PaperLib/LinearAlgebra/Matrix/MMatrixMinor.lean`: Fiedler–Pták positive-vector characterization, Kotelyanskii's leading principal minor criterion for Z-matrices, Perron-root leading principal minor equivalence, and non-vacuity/sharpness witnesses.
- `PaperLib/Analysis/ODE/SecondOrderFundamental.lean`: Global Carathéodory well-posedness for damped second-order linear ODEs, Abel–Liouville Wronskian identity, two-parameter fundamental function `X(t, s)`, and Cramer variation-of-parameters formula.
- `PaperLib/Analysis/ODE/SecondOrderStability.lean`: Positivity propagation, cone invariance, stiffness integral bound `∫ X(t, s) b(s) ds ≤ 1`, exponential decay estimates for `X(t, s)` and Cauchy solutions/derivatives, and constant-coefficient/oscillatory witnesses.
