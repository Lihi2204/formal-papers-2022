# Optimal Persistent Monitoring of Mobile Targets in One Dimension (`arXiv:2210.01294v1`)

Lean 4 formalization of *Optimal Persistent Monitoring of Mobile Targets in One Dimension* by Jonas Hall, Sean Andersson, and Christos G. Cassandras (`arXiv:2210.01294v1`).

## Source & Attribution

- **Title**: *Optimal Persistent Monitoring of Mobile Targets in One Dimension*
- **Author(s)**: Jonas Hall, Sean Andersson, Christos G. Cassandras
- **Copyright**: Copyright © 2022 Jonas Hall, Sean Andersson, Christos G. Cassandras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.01294 (`arXiv:2210.01294v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Source Notes

All theoretical definitions, lemmas, propositions, and theorems in Sections II–V of `arXiv:2210.01294v1` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. Section VI presents numerical simulation experiments comparing optimization trajectories on test instances and contains no formal theorems.

## Formalization Notes

Three mathematical details in `arXiv:2210.01294v1` require clarification and sharp repair to hold unconditionally under all standing hypotheses:

1. **Sensing-phase upper bound in Lemma 2 (`sections/optimal_control_characterization.tex:58,62`, `arXiv:2210.01294v1`)**:
   - Lemma 2 (finite-parameter reduction) states that the number of target-sensing phases per agent is bounded by `n = ⌈T / Δmin⌉`, yielding `5 N ⌈T / Δmin⌉` parameters. Under Assumption 1 (target speed and separation), both targets and agents may move at speed up to `1` in opposite directions, so the relative closing speed `|d/dt (ϑ_i(t) - s_j(t))|` is bounded by `2` rather than `1`. Consequently, an agent can cross the separation gap `Δmin` between two targets in time `Δmin / 2`, allowing up to `⌈2 T / Δmin⌉ + 1` distinct target-sensing phases on `[0, T]`.
   - **Counterexample**: Formalized under standard Lean axioms in [`Papers.arxiv_2210_01294.errata_lemma2_count_counterexample`](Papers/arxiv_2210_01294/Defs.lean) with `N = 1`, `M = 2`, `T = 3/5`, `Δmin = 1`, `r₁ = 1`, `ϑ₁(t) = -t`, `ϑ₂(t) = 3 - t`, `s₁(0) = 9/10`, and admissible control `u₁(t) = 1`. All standing assumptions hold and `⌈T / Δmin⌉ = 1`, yet agent `1` senses target `1` at `t = 0` (`|ϑ₁(0) - s₁(0)| = 9/10 < 1`) and senses target `2` at `t = 3/5` (`|ϑ₂(3/5) - s₁(3/5)| = 9/10 < 1`), giving `2 > 1` sensed targets.
   - **Resolution**: [`Papers.arxiv_2210_01294.maxSensingBlocks`](Papers/arxiv_2210_01294/FiniteDimReduction.lean) sets `maxSensingBlocks T Δmin = ⌈2 T / Δmin⌉ + 1` (with `7` parameters per agent block explicitly encoding the two discrete sign modes `γ₁, γ₂ ∈ {-1, 0, 1}` so that the reconstruction map `H` is continuous everywhere on the compact parameter space without requiring non-degeneracy of switching distances), under which Lemma 2, Lemma 3, Theorem 1, and Section IV's containment result all hold unconditionally.

2. **Monotonicity direction in Remark 1 (`sections/problem_formulation.tex:30-33`, `arXiv:2210.01294v1`)**:
   - Remark 1 describes the individual monitoring function `p_{ij}` as "monotonically increasing with the distance between its arguments," whereas Eq. (1) (`p_{ij}(ϑ_i, s_j) = max{0, 1 - |ϑ_i - s_j| / r_j}`) is monotonically non-increasing with distance (monotonically non-decreasing with proximity), which is the monotonicity direction used in the proof of Lemma 1 (`sections/optimal_control_characterization.tex:39`).
   - **Counterexample**: Formalized under standard Lean axioms in [`Papers.arxiv_2210_01294.remark1_monotone_dist_counterexample`](Papers/arxiv_2210_01294/Defs.lean).
   - **Resolution**: Formalized as [`Papers.arxiv_2210_01294.monitoringFun_anti_dist`](Papers/arxiv_2210_01294/Defs.lean) (non-increasing in `|ϑ_i - s_j|`) and [`Papers.arxiv_2210_01294.generalJointMonitoring_mono`](Papers/arxiv_2210_01294/Defs.lean) / [`Papers.arxiv_2210_01294.maxJointMonitoring_mono`](Papers/arxiv_2210_01294/Defs.lean) (coordinatewise monotone non-decreasing joint aggregation).

3. **PI-mode IPA sensitivity equation in Section V (`sections/optimization.tex:56`, `arXiv:2210.01294v1`)**:
   - For the practical PI tracking mode `f_ℓ^{PI}(t) = K_p e_ℓ(t) + K_i ∫_{t̃_ℓ}^t e_ℓ(σ) dσ`, Section V writes `∂ f_k(t) / ∂ s = -(K_p + K_i (t - t̃_ℓ))` as a local factor multiplying `s'(t)` in Eq. (21). Because the integral term depends on the full history `s(θ, σ)` for `σ ∈ [t̃_ℓ(θ), t]`, differentiating the closed-loop Volterra equation with respect to `θ` yields the Volterra integro-differential sensitivity term `-K_i ∫_{t̃_ℓ}^t s'(σ) dσ` (plus the activation-time boundary term `-K_i e_ℓ(t̃_ℓ) t̃'_ℓ`) rather than `-K_i (t - t̃_ℓ) s'(t)`.
   - **Counterexample**: Formalized under standard Lean axioms in [`Papers.arxiv_2210_01294.pi_ipa_volterra_counterexample`](Papers/arxiv_2210_01294/ParamSensitivity.lean) with `K_p = 2`, `K_i = 1`, constant target `ϑ₁(t) = 1`, `t̃_ℓ = 0`, and `θ₀ = 1/4`, where the exact unsaturated closed-loop trajectory `s(θ, τ) = θ (1 - (1 - τ) e^{-τ})` has true sensitivity derivative `d/dt (∂_θ s)(1/4, 1) = e^{-1} ≠ 0`, whereas substituting `∂ f / ∂ s = -(K_p + K_i (t - t̃_ℓ)) = -3` into Eq. (21) yields `0`.
   - **Resolution**: The exact parametric derivative of the PI feedback law and the exact Volterra integro-differential PI-mode sensitivity equation are proved in [`Papers.arxiv_2210_01294.ipa_practical_pi_rhs_hasDerivAt`](Papers/arxiv_2210_01294/ParamSensitivity.lean) and [`Papers.arxiv_2210_01294.ipa_practical_pi_mode_deriv`](Papers/arxiv_2210_01294/ParamSensitivity.lean).

## Module Map

| Module | Source Section | Contents |
| :--- | :--- | :--- |
| [`Papers.arxiv_2210_01294.Defs`](Papers/arxiv_2210_01294/Defs.lean) | Section II, Assumption 1 | Admissible controls, first-order agent trajectories, individual and joint monitoring functions (`Eqs. (1)–(2)`), general and max monotone joint monitoring (`Remark 1`), Skorokhod-reflected uncertainty trajectories (`Eq. (3)`), right-differential characterization and uniqueness, comparison principle, average uncertainty cost `J(u)` (`Eq. (4)`), standing assumptions, and counterexamples (`errata_lemma2_count_counterexample`, `remark1_monotone_dist_counterexample`). |
| [`Papers.arxiv_2210_01294.SingleTargetControl`](Papers/arxiv_2210_01294/SingleTargetControl.lean) | Section III (Lemma 1, Eq. (6)) | Piecewise bang-track-bang control modification over a single-target sensing interval `(t₁, t₂)`, explicit construction of arrival/departure/reflection switching times, pointwise target-distance domination, and cost non-increase `J(u') ≤ J(u)`. |
| [`Papers.arxiv_2210_01294.FiniteDimReduction`](Papers/arxiv_2210_01294/FiniteDimReduction.lean) | Section III (Lemma 2, Lemma 3, Theorem 1) | Separation lower bound `Δmin / 2` between distinct target-sensing events, sharp sensing-phase bound `⌈2 T / Δmin⌉ + 1`, finite-dimensional parameter space `ParamSpace`, compactness of `ParamSpace`, `L¹` continuity of `H = paramToControl`, continuity of the parameterized cost `y ↦ J(H(y))`, and existence of an optimal control policy `u* = H(π*)`. |
| [`Papers.arxiv_2210_01294.Parameterizations`](Papers/arxiv_2210_01294/Parameterizations.lean) | Section IV (Eqs. (12)–(16)) | Convexity and compactness of the probability simplex, optimal velocity-tracking parameterization (`Eq. (12)`) and its representation of three-phase bang-track-bang blocks, and practical saturated anti-windup PI parameterization (`Eqs. (13)–(16)`) with interior continuity and single-stage closed-loop existence/uniqueness via Bielecki contraction. |
| [`Papers.arxiv_2210_01294.ParamSynthesis`](Papers/arxiv_2210_01294/ParamSynthesis.lean) | Section IV (Eqs. (12)–(16)) | Exact stagewise trajectory evaluation for `OptimalParam`, containment of the Theorem 1 optimal control inside `OptimalParam` via single-target simplex vertices, and global multi-stage existence and uniqueness of the closed-loop trajectory across all `L` stages of `PracticalParam`. |
| [`Papers.arxiv_2210_01294.SensitivityIPA`](Papers/arxiv_2210_01294/SensitivityIPA.lean) | Section V (Eqs. (17)–(22)) | Leibniz cost derivative across moving event times with telescopic boundary cancellation and parameterization-independent hybrid IPA state/uncertainty boundary jump, ODE, and reset rules. |
| [`Papers.arxiv_2210_01294.ParamSensitivity`](Papers/arxiv_2210_01294/ParamSensitivity.lean) | Section V (mode-specific IPA) | Mode-specific IPA sensitivity equations and event-time derivatives for both optimal and practical parameterizations, including the exact Volterra PI-mode sensitivity equation (`ipa_practical_pi_mode_deriv`) and counterexample (`pi_ipa_volterra_counterexample`). |
| [`Papers.arxiv_2210_01294.SimplexDescent`](Papers/arxiv_2210_01294/SimplexDescent.lean) | Section V (Quadratic Program (24)–(25)) | Existence, uniqueness, simplex invariance, and variational descent property of the Euclidean simplex-projected steepest-descent direction, plus the unconditional Section V joint-hypothesis witness (`sensitivityIPA_witness`). |
| [`Papers.arxiv_2210_01294`](Papers/arxiv_2210_01294/) | Umbrella | Re-exports all modules of the formalization. |
