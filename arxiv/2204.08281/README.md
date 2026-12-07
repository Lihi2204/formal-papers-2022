# Decision-Dependent Risk Minimization in Geometrically Decaying Dynamic Environments

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, assumptions, algorithms, convergence theorems, sample-complexity bounds, and empirical models in `arXiv:2204.08281v1` (dated 2022-04-08).

## Formalization Notes

The notes below record mathematical statement and constant discrepancies identified in the compiled LaTeX source of `arXiv:2204.08281v1` (dated 2022-04-08) by Mitas Ray, Dmitriy Drusvyatskiy, Maryam Fazel, and Lillian J. Ratliff, together with the repaired Lean 4 statements and standing-assumption-compliant counterexamples proved under standard Lean axioms.

### 1. Lemma 1 (`lem:lemmaparametric`, `prelims.tex:86–90`, `2022aaai_final.tex:202–224`)

- **Printed statement**: Under Assumption 4 (`a:locationscale_main`) with `β`-Lipschitz gradient and `ρ`-Lipschitz Hessian of `(x, z) ↦ ℓ(x, z)`, the performative risk `L(x)` has `G`-Lipschitz gradient and `H`-Lipschitz Hessian with
  `G_paper = √(β² · max{1, ‖A‖²} · (1 + ‖A‖²))` and `H_paper = √(ρ² · max{1, ‖A‖⁴} · (1 + ‖A‖²))`.
- **Note**: In Appendix A (`2022aaai_final.tex:205–223`), the operator norm of the block map `V : u ↦ (u, A u)` satisfies `‖V‖ = √(1 + ‖A‖²)` rather than `max{1, ‖A‖}` (in particular, `‖V‖² = 1 + ‖A‖²` whereas `max{1, ‖A‖²} · (1 + ‖A‖²) < (1 + ‖A‖²)²` for every `A ≠ 0`). Consequently, the sharp chain-rule constants for `∇ L(x) = E[V^* ∇ℓ(x, ζ + A x)]` and `∇² L(x) = E[V^* ∇²ℓ(x, ζ + A x) V]` are `G = β · (1 + ‖A‖²)` and `H = ρ · (1 + ‖A‖²)^(3/2)`.
- **Counterexample and formalization**:
  - Counterexample: `LocationScale.lean` — `exists_counterexample_lemma_parametric` constructs a smooth strongly convex 1D location-scale instance satisfying all standing assumptions (`0 < ξ - 2 γ β`) whose exact gradient and Hessian Lipschitz ratios strictly exceed `G_paper` and `H_paper`.
  - Amended theorem: `LocationScale.lean` — `isSmoothPerformativeRisk_of_isLocationScaleFamily` proves `IsSmoothPerformativeRisk ℓ D (β * (1 + ‖A‖^2)) (ρ * (1 + ‖A‖^2)^(3/2))`.

### 2. Lemma 2 (`lemma:expected_bounded_gradient`, `results_empirical.tex:39–48`, `2022aaai_final.tex:255–318`)

- **Printed statement**: Under Assumptions 1–3 and 5,
  `‖∇ E_{v ~ B}[E_{z ~ p_t}[ℓ(z, x_t + δ v)]] - ∇ L^δ(x_t)‖ ≤ L · (λ^{n_t} W̄(p_0) + λ^{n_t} (4 γ d / (α δ)) · (λ ℓ_* / (1 - λ)²))`.
- **Note**:
  1. Differentiating a `δ`-ball-smoothed risk difference `L_t^δ(x) - L^δ(x)` via the one-point Stokes formula introduces the dimensional prefactor `d / δ` multiplying `L · W_1`; differentiating inside the ball integral (Appendix B.2, `2022aaai_final.tex:262–264`) uses the `L`-Lipschitzness of `ℓ` in `z` instead of `β`-Lipschitzness of `∇_x ℓ` in `z`, and omits the query-dependence of `p_t(v) = λ^{n_t} p_{t-1} + (1 - λ^{n_t}) D(x_t + δ v)`. Even when `D` is constant (so `p_t` is independent of `v`), a high-frequency `O(δ)`-scale oscillation in `ℓ(x, z)` makes `‖∇ L_t^δ - ∇ L^δ‖` scale as `Θ(1/δ) · W_1`, exceeding the printed `O(1) · L · W_1` bound.
  2. In the Wasserstein drift unrolling (`2022aaai_final.tex:294–310`), the sum `∑_{j=t-i}^{t-1}` has `i` terms rather than `i - 1` (dropping the `i = 1` step `‖x_t - x_{t-1}‖`), and consecutive query points `x_{t-1} + δ v_{t-1}` and `x_t + δ v_t` differ by up to `‖x_t - x_{t-1}‖ + 2 δ` rather than `‖x_t - x_{t-1}‖`.
  3. Ensuring `x_t + δ v ∈ X` for `x_t ∈ (1 - δ) X` and `‖v‖ ≤ 1` under Algorithm 1's literal unscaled `(1 - δ) X` projection requires `1 ≤ r` and `0 < δ ≤ 1` (so `(1 - δ) X + δ B ⊆ (1 - δ) X + δ r B ⊆ X`); for `0 < r < 1`, even `0 < δ ≤ r` allows queries to exit `X`. Rescaling the projection set to `(1 - δ / r) X` removes `1 ≤ r` completely for all `r > 0` and `0 < δ ≤ r`.
- **Counterexample and formalization**:
  - Counterexamples: `ZerothOrderCounterexamples.lean` — `exists_counterexample_lemma_expected_bounded_gradient` constructs a 1D smooth strongly convex oscillatory instance (`r = R = 1`, `0 < δ ≤ min r (α / (2 H))`, `δ ≤ 1`, constant `D` so `p_1(v)` is independent of `v`) violating the printed RHS by more than `100×`; `exists_counterexample_zo_dynamic_bias_small_r` constructs a 1D smooth strongly convex instance with `r = R = 1/2 < 1` and `δ = 1/4 ≤ min r (α / (2 H))` showing `1 ≤ r` is sharp under literal `(1 - δ) X` projection.
  - Amended theorems: `ZerothOrder.lean` — `norm_gradient_smoothedEpochRisk_sub_smoothedRisk_le_of_bound` and `zo_dynamic_bias_repaired` prove the sharp bound `(d / δ) * L * λ^{n_t} * (W̄(p_0) + (γ / (1 - λ)) * (4 d ℓ_* / (α δ) + 2 δ))` under `1 ≤ r`, `0 < δ ≤ 1`, and `1 ≤ n_s`; `ZerothOrderRescaled.lean` — `zo_dynamic_bias_rescaled` proves the same sharp bound for all `r > 0` and `0 < δ ≤ r` under `(1 - δ / r) X` rescaling.

### 3. Lemma 8 (`lem:distance_between_opt`, `2022aaai_final.tex:341–379`)

- **Printed statement**: Choosing `δ < min{r, α / H}` yields `‖x^* - x̄^δ‖ ≤ δ ((1 + G / α) ‖x^*‖ + G / α)`, where `x̄^δ = argmin_{x ∈ (1 - δ) X} L^δ(x)`.
- **Note**: When `r > 1` and `1 < δ < min{r, α / H}`, the scaling factor `τ := 1 - δ` is negative. Consequently `(1 - δ) X` reflects `X` across the origin (and need not lie inside `X`), and the normal-cone identity `N_{τ X}(τ x^*) = N_X(x^*)` (`2022aaai_final.tex:357`) fails because negative scaling reverses the cone to `-N_X(x^*)`.
- **Counterexample and formalization**:
  - Counterexample: `ZerothOrderSmoothness.lean` — `exists_counterexample_lemma_distance_between_opt` constructs a 1D smooth strongly convex instance on `[-100, 3]` (`r = 3`, `R = 100`, `δ = 5/2 < min r (α / H)`) where `‖x^* - x̄^δ‖ = 97` exceeds the printed RHS.
  - Amended theorems: `ZerothOrderSmoothness.lean` — `norm_performativeOpt_sub_perturbedOpt_le` proves the exact printed bound under `0 ≤ δ ≤ 1` (with `H δ < α`); `ZerothOrderRescaled.lean` — `norm_performativeOpt_sub_perturbedOptScaled_le` proves `‖x^* - x̄_r^δ‖ ≤ δ (((1 + G / α) / r) ‖x^*‖ + G / α)` on `(1 - δ / r) X` for all `r > 0` and `0 ≤ δ ≤ r` with `H δ < α`.

### 4. Lemma 9 (`lem:technicalconverge`, `2022aaai_final.tex:382–387`)

- **Printed statement**: For `D_t ≥ 0` (`t ≥ 1`), `t_0 ≥ 0`, `a > 0`, and `D_{t+1} ≤ (1 - 2 / (t + t_0)) D_t + a / (t + t_0)²`, the conclusion states `D_t ≤ max{(1 + t_0) D_1, a} / (t + t_0)` for all `t ≥ 1`.
- **Note**: When `t_0 < 1` (in particular `t_0 = 0`, which is the value used in Appendix B.3 for `η_t = 4 / (α t)`), the `t = 1` step gives `1 - 2 / (1 + t_0) < 0` and `D_2 ≤ a / (1 + t_0)²`, which can exceed `a / (2 + t_0)` (e.g. `D_1 = 0`, `D_2 = a`, `t_0 = 0` yields `a > a / 2`).
- **Counterexample and formalization**:
  - Counterexample: `ZerothOrderSmoothness.lean` — `exists_counterexample_lemma_technical_converge` witnesses the failure at `t_0 = 0`, `a = 1`, `t = 2`.
  - Amended theorems: `ZerothOrderSmoothness.lean` — `technical_convergence_of_one_le` proves the printed bound verbatim for `1 ≤ t_0`, and `technical_convergence_repaired` proves `D_t ≤ max{(1 + t_0) D_1, 2 a} / (t + t_0)` for all `0 ≤ t_0`.

### 5. Theorem 1 (`thm:zo_convergence_empirical`, `results_empirical.tex:52–61`, `2022aaai_final.tex:391–446`)

- **Printed statement**: Under Assumptions 1–3 and 5, `δ ≤ min{r, α / (2 H)}`, `η_t = 4 / (α t)`, and the epoch-length bound from Lemma 2,
  `E‖x_t - x^*‖² ≤ max{α² δ² ‖x_1 - x̄^δ‖², 16 d² ℓ_*²} / (t α² δ²) + 2 δ² ((1 + G / α) ‖x^*‖ + G / α)²`.
- **Note**: Theorem 1 inherits (i) the `1 < δ ≤ r` and `0 < r < 1` feasibility issues of Algorithm 1's unscaled `(1 - δ) X` projection and Lemma 8, (ii) the Lemma 2 epoch-length numerator, (iii) the Lemma 9 `t_0 = 0` factor of `2`, (iv) a factor of `2` in `‖x_t - x^*‖² ≤ 2 ‖x_t - x̄^δ‖² + 2 ‖x̄^δ - x^*‖²` (line `2022aaai_final.tex:396` writes `1/2 ‖x_{t+1} - x^*‖² ≤ ‖x_{t+1} - x̄^δ‖² + ‖x̄^δ - x^*‖²` and carries `2` only to the second term), and (v) the one-point estimator variance bound `‖ĝ_t‖² ≤ d² ℓ_*² / δ²` (line `2022aaai_final.tex:411` carries a `1/2` factor on `η_t² E‖ĝ_t‖²`).
- **Counterexample and formalization**:
  - Counterexample: `ZerothOrderCounterexamples.lean` — `exists_counterexample_thm_zo_convergence` verifies that on `ceDecisionSet = [-100, 3]` (`r = 3`, `δ = 5/2 ≤ min r (α / (2 H))`), Algorithm 1 satisfies every printed hypothesis of Theorem 1 yet `E‖x_t - x^*‖²` strictly exceeds the printed RHS.
  - Amended theorems: `ZerothOrder.lean` — `zo_convergence_repaired` proves the sharp bound `2 · max{α² δ² ‖x_1 - x̄^δ‖², 64 d² ℓ_*²} / (t α² δ²) + 2 δ² ((1 + G / α) ‖x^*‖ + G / α)²` for literal `(1 - δ) X` projection under `1 ≤ r`, `0 < δ ≤ 1`, `H δ ≤ α / 2`, `1 ≤ n_t`, and the repaired epoch-length lower bound; `ZerothOrderRescaled.lean` — `zo_convergence_rescaled` removes `1 ≤ r` for **all** `r > 0` and `0 < δ ≤ min r (α / (2 H))` using the `(1 - δ / r) X` projection (`2 δ² (((1 + G / α) / r) ‖x^*‖ + G / α)²`).

### 6. Corollary 1 (`cor:zo_convergence`, `results_empirical.tex:63–68`, `2022aaai_final.tex:448–454`)

- **Printed statement**: Under Theorem 1's assumptions, fixing `ε < 4 r² ((1 + G / α) R + G / α)²` and setting `δ = α √(ε / 4) / ((α + G) R + G)` yields `E‖x_t - x^*‖² ≤ ε` for all `t ≥ max{8 α² ε R², 128 ((α + G) R + G)² ℓ_*² d²} / (α⁴ ε²)`.
- **Note**: In Appendix B.4 (`2022aaai_final.tex:451`), the proof asserts that the upper bound on `ε` implies `δ ≤ α / (2 G)` and `δ < r`, and invokes Theorem 1. When `r > 1` or `H` is large relative to `α / r`, `ε < 4 r² ((1 + G / α) R + G / α)²` permits `δ > 1` (so `(1 - δ) X ⊈ X`), `δ > α / (2 G)`, and `δ > α / (2 H)` (violating Theorem 1's own hypothesis `δ ≤ α / (2 H)`). Furthermore, the numeric constants `8` and `128` inherit the missing factors from Theorem 1 (becoming `16` and `1024`).
- **Counterexample and formalization**:
  - Counterexample: `ZerothOrderCounterexamples.lean` — `exists_counterexample_cor_zo_bound` exhibits a standing-assumption-compliant 1D instance where Corollary 1's `ε` hypothesis holds yet `1 < δ`, `α / (2 G) < δ`, `α / (2 H) < δ`, and `(1 - δ) X ⊈ X`.
  - Amended theorems: `ZerothOrder.lean` — `zo_sample_complexity_repaired` proves `E‖x_t - x^*‖² ≤ ε` under literal `(1 - δ) X` projection with `1 ≤ r`, `0 < ε < 4 ((1 + G / α) R + G / α)²` (ensuring `δ ≤ 1`), explicit `H δ ≤ α / 2`, and `t ≥ max{16 α² ε R², 1024 ((α + G) R + G)² ℓ_*² d²} / (α⁴ ε²)`; `ZerothOrderRescaled.lean` — `zo_sample_complexity_rescaled` removes `1 ≤ r` for all `r > 0` under `(1 - δ / r) X` projection (`0 < ε < 4 r² (((1 + G / α) / r) R + G / α)²`, `δ = α √(ε / 4) / (((α + G) / r) R + G)`).

### 7. Lemma 3 (`lemma:bounded_gradient`, `results_empirical.tex:92–99`, `2022aaai_final.tex:460–505`)

- **Printed statement**: Under Assumptions 1, 2, and 4,
  `‖∇ E_{z ~ p_t}[ℓ(z, x_t)] - ∇ L(x_t)‖² ≤ L² · (λ^n W̄_1(p_0) + λ^n γ η_1 L (1 + ‖A‖) λ / (1 - λ)²)²`.
- **Note**:
  1. Under `StandingAssumptions`, the map `z ↦ ∇_x ℓ(x, z) + (1 - λ^n) A^* ∇_z ℓ(x, z)` is `β √(1 + ‖A‖²)`-Lipschitz (not `L`-Lipschitz), so Kantorovich–Rubinstein applies with `β √(1 + ‖A‖²)` rather than `L`.
  2. The epoch gradient `∇ L_t(x) = E_{z ~ p_t}[∇_x ℓ(x, z) + (1 - λ^n) A^* ∇_z ℓ(x, z)]` carries the prefactor `(1 - λ^n)` on the `A^* ∇_z ℓ` term whereas `∇ L(x) = E_{z ~ D(x)}[∇_x ℓ(x, z) + A^* ∇_z ℓ(x, z)]` has coefficient `1`. This introduces an additional `λ^n ‖A‖ L` bias term even when `p_t = D(x_t)` (so `W_1(p_t, D(x_t)) = 0`).
  3. As in Lemma 2, the Wasserstein drift sum `∑_{j=t-i}^{t-1}` has `i` terms rather than `i - 1`, giving `1 / (1 - λ)²` instead of `λ / (1 - λ)²`.
- **Counterexample and formalization**:
  - Counterexample: `FirstOrderCounterexamples.lean` — `exists_counterexample_lemma_bounded_gradient` constructs a 1D smooth strongly convex location-scale instance where `p_1 = D(x_1)` yet both `‖foExpectedGrad - ∇ L(x_1)‖²` and `‖∇ foEpochRisk - ∇ L(x_1)‖²` strictly exceed the printed RHS.
  - Amended theorems: `FirstOrder.lean` — `norm_foExpectedGrad_sub_gradient_performativeRisk_le` and `norm_gradient_foEpochRisk_sub_le` prove the sharp bound `λ^n (β √(1 + ‖A‖²) (W̄_1(p_0) + γ η_1 L (1 + ‖A‖) / (1 - λ)²) + ‖A‖ L)` (and its `λ^n`-scaled pathwise form).

### 8. Theorem 2 (`thm:fo_convergence`, `results_empirical.tex:120–127`, `2022aaai_final.tex:508–568`)

- **Printed statement**: Under Assumptions 1–4 and 6, for `η ≤ α / (2 G²)` and
  `n ≥ log(L (W̄_1(p_0) + γ η L (1 + ‖A‖) λ / (1 - λ)²) / (√(α η) σ)) / log(1 / λ)`,
  Algorithm 2 satisfies `E‖x_{t+1} - x^*‖² ≤ (1 / (1 + η α)) E‖x_t - x^*‖² + 4 η² σ² / (1 + η α)`.
- **Note**:
  1. Theorem 2 inherits the unamended Lemma 3 bias bound inside its epoch-length lower bound (omitting the `β √(1 + ‖A‖²)` and `‖A‖ L` terms).
  2. In Appendix C.2 (`2022aaai_final.tex:546–560`), absorbing the Young-inequality term `(1 / (2 Δ_1)) ‖x_{t+1} - x_t‖²` into `-1/2 ‖x_{t+1} - x_t‖²` and the smoothness term `η² G² / (2 Δ_1)` into `η α / 2` requires `η ≤ α / (4 G²)` (rather than `α / (2 G²)`) for the printed `4 η² σ² / (1 + η α)` variance coefficient.
- **Counterexample and formalization**:
  - Counterexample: `FirstOrderCounterexamples.lean` — `exists_counterexample_thm_fo_convergence` exhibits a standing-assumption-compliant 1D location-scale instance satisfying `η ≤ α / (2 G²)` and Theorem 2's printed epoch-length bound (`n = 1`) where the one-epoch MSE strictly exceeds the printed RHS.
  - Amended theorems: `FirstOrder.lean` — `fo_convergence_repaired` and `fo_convergence_repaired_of_log_epoch` prove the exact printed contraction inequality under the trajectory-level conditional variance bound `HasFiniteGradVariance` (Assumption 6), `0 < η ≤ α / (4 G²)`, and the repaired epoch-length lower bound (`n ≥ 1` and repaired numerator `β √(1 + ‖A‖²) (W̄_1(p_0) + γ η L (1 + ‖A‖) / (1 - λ)²) + ‖A‖ L`).

### 9. Corollary 2 (`cor:main_fo`, `results_empirical.tex:131–138`)

- **Printed statement**: Running Algorithm 2 in `K = ⌈1 + log_2(2 η_1 σ² / (α ε))⌉` super-epochs with `η_k = (α / (2 G²)) · 2^{-k}`, `T_1 = ⌈(2 / (α η_1)) log(2 R / ε)⌉`, and `T_k = ⌈2 log 4 / (α η_k)⌉` (`k ≥ 2`) achieves final MSE `≤ ε`.
- **Note**: Because Theorem 2's per-epoch variance term carries coefficient `4` (`4 η² σ² / (1 + η α)`) rather than `1`, the fixed point of super-epoch `k` is `4 η_k σ² / α`, which after `K` halvings is `4 η_1 σ² / (α · 2^{K - 1})`. Setting `K = ⌈1 + log_2(2 η_1 σ² / (α ε))⌉` leaves a steady-state error of up to `2 ε` (and can yield `K ≤ 0` when `2 η_1 σ² / (α ε) ≤ 1/2`), whereas `K = max 1 ⌈1 + log_2(16 η_1 σ² / (α ε))⌉` guarantees final MSE `≤ ε`.
- **Counterexample and formalization**:
  - Counterexamples: `FirstOrderCounterexamples.lean` — `exists_counterexample_cor_main_fo` witnesses MSE `> ε` directly on Algorithm 2, and `exists_counterexample_stepDecay_recursion` shows the printed `K` fails even for the exact Theorem 2 contraction recursion.
  - Amended theorems: `FirstOrderSuperEpoch.lean` — `fo_superEpoch_convergence_repaired` and `fo_superEpoch_convergence_concrete` prove final MSE `≤ ε` and the explicit `O((G / α)² log(2 R_0 / ε) + σ² / (α² ε))` total epoch count with `K = max 1 ⌈1 + log_2(16 η_1 σ² / (α ε))⌉`.

## Source & Attribution

- **Title**: *Decision-Dependent Risk Minimization in Geometrically Decaying Dynamic Environments*
- **Author(s)**: Mitas Ray, Dmitriy Drusvyatskiy, Maryam Fazel, Lillian J. Ratliff
- **Copyright**: Copyright © 2022 Mitas Ray, Dmitriy Drusvyatskiy, Maryam Fazel, Lillian J. Ratliff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.08281 (`arXiv:2204.08281v1`, submitted 2022-04-08); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- Every formalizable compiled definition, assumption, lemma, proposition, theorem, corollary, algorithm trajectory law, and empirical model formulation in `arXiv:2204.08281v1` is formalized inside `namespace Papers.arxiv_2204_08281`.
- Where compiled statements in `arXiv:2204.08281v1` require sharpened hypotheses or constants (`lem:lemmaparametric`, `lemma:expected_bounded_gradient`, `lem:distance_between_opt`, `lem:technicalconverge`, `thm:zo_convergence_empirical`, `cor:zo_convergence`, `lemma:bounded_gradient`, `thm:fo_convergence`, and `cor:main_fo`), both the sharp amended theorem and a standing-assumption-compliant counterexample to the printed bound are proved and documented in `## Formalization Notes`.
- Empirical simulation plots and numerical datasets (`experiments.tex` and Appendix D figures) are outside mathematical proof scope; the underlying mathematical models (SFpark quadratic pricing loss, strategic classification best response and regularized logistic loss, and a 2D non-atomic continuous-measure joint witness instantiating both zeroth-order and first-order main theorems) are formalized in `EmpiricalModels.lean`.

## Module Overview

- [`Preliminaries.lean`](Papers/arxiv_2204_08281/Preliminaries.lean): Euclidean metric projection (`projSet`), convex ball-sandwiched decision sets (`IsDecisionSet`), finite-first-moment probability measures (`IsFiniteFirstMomentProb`), `1`-Wasserstein duality (`wasserstein1`, Kantorovich–Rubinstein, vector-valued Lemma 5), performative risk (`performativeRisk`), geometric-decay measure transitions (`transitionStep`, `transitionIter`), standing assumptions (`StandingAssumptions`), mixture dominance (`IsMixtureDominant`), Miller–Perdomo–Zrnic `(ξ - 2 γ β)`-strong convexity (`strongConvexOn_performativeRisk`), unique performative optimum (`performativeOpt`), and `C^2` smoothness (`IsSmoothPerformativeRisk`).
- [`LocationScale.lean`](Papers/arxiv_2204_08281/LocationScale.lean): parametric location-scale families (`IsLocationScaleFamily`, `locationScaleMean`, `locationScaleCov`), mixture dominance and `‖A‖`-Lipschitz Wasserstein continuity, parametric performative gradient (`gradient_performativeRisk_of_isLocationScaleFamily`), sharp amended Lemma 1 (`isSmoothPerformativeRisk_of_isLocationScaleFamily`), and a 1D counterexample to the printed constants of Lemma 1 (`exists_counterexample_lemma_parametric`).
- [`ZerothOrderSmoothness.lean`](Papers/arxiv_2204_08281/ZerothOrderSmoothness.lean): ball-smoothed performative and epoch risks (`smoothedRisk`, `smoothedEpochRisk`), one-point spherical gradient estimator (`zoGradEst`) and unbiasedness (`integral_zoGradEst_eq_gradient_smoothedEpochRisk`), uniform loss boundedness (`IsBoundedLossOn`), Lemmas 6 and 7 (`strongConvexOn_smoothedRisk`, `norm_gradient_smoothedRisk_sub_le`, `norm_gradient_performativeRisk_sub_smoothedRisk_le`), convex normal cone and perturbed minimizer (`perturbedOpt`), sharp amended Lemma 8 (`norm_performativeOpt_sub_perturbedOpt_le`) with counterexample (`exists_counterexample_lemma_distance_between_opt`), and Lemma 9 (`technical_convergence_of_one_le`, `technical_convergence_repaired`) with counterexample (`exists_counterexample_lemma_technical_converge`).
- [`ZerothOrder.lean`](Papers/arxiv_2204_08281/ZerothOrder.lean): constructive Giry-kernel sample-path probability laws (`zoHistSpace`, `zoIter`, `zoDist`, `zoPathLaw`) for Algorithm 1 with literal `(1 - δ) • X` projection, amended Lemma 2 dynamic gradient bias (`zo_dynamic_bias_repaired`), amended Theorem 1 convergence rate (`zo_convergence_repaired`), and amended Corollary 1 finite-sample epoch complexity (`zo_sample_complexity_repaired`).
- [`ZerothOrderRescaled.lean`](Papers/arxiv_2204_08281/ZerothOrderRescaled.lean): arbitrary-`r > 0` companion formalizing Algorithm 1 with Flaxman–Kalai–McMahan `(1 - δ / r) • X` projection (`zoPreIterScaled`, `zoIterScaled`, `zoDistScaled`, `zoPathLawScaled`), rescaled Lemma 8 (`norm_performativeOpt_sub_perturbedOptScaled_le`), and arbitrary-`r > 0` Lemma 2 (`zo_dynamic_bias_rescaled`), Theorem 1 (`zo_convergence_rescaled`), and Corollary 1 (`zo_sample_complexity_rescaled`).
- [`ZerothOrderCounterexamples.lean`](Papers/arxiv_2204_08281/ZerothOrderCounterexamples.lean): standing-assumption-compliant 1D counterexamples to unamended Lemma 2 (`exists_counterexample_lemma_expected_bounded_gradient`), Theorem 1 (`exists_counterexample_thm_zo_convergence`), Corollary 1 (`exists_counterexample_cor_zo_bound`), and literal `(1 - δ) • X` with `0 < r < 1` (`exists_counterexample_zo_dynamic_bias_small_r`).
- [`FirstOrderEstimator.lean`](Papers/arxiv_2204_08281/FirstOrderEstimator.lean): parametric first-order gradient estimator (`foGradEst`), epoch risk (`foEpochRisk`) and unbiasedness (`hasGradientAt_foEpochRisk`), constructive Giry-kernel sample-path probability laws (`foHistSpace`, `foIter`, `foDist`, `foPathLaw`) for Algorithm 2, trajectory-indexed Assumption 6 (`HasFiniteGradVariance`), and Lemma 4 (`sufficient_variance_foGradEst`).
- [`FirstOrder.lean`](Papers/arxiv_2204_08281/FirstOrder.lean): amended Lemma 3 dynamic gradient bias (`norm_foExpectedGrad_sub_gradient_performativeRisk_le`, `norm_gradient_foEpochRisk_sub_le`) and amended Theorem 2 one-epoch mean-squared contraction (`fo_convergence_repaired`, `fo_convergence_repaired_of_log_epoch`).
- [`FirstOrderSuperEpoch.lean`](Papers/arxiv_2204_08281/FirstOrderSuperEpoch.lean): multi-super-epoch step-decay schedules (`superEpochStart`, `superEpochMap`) and amended Corollary 2 convergence and epoch complexity (`fo_superEpoch_convergence_repaired`, `fo_superEpoch_convergence_concrete`).
- [`FirstOrderCounterexamples.lean`](Papers/arxiv_2204_08281/FirstOrderCounterexamples.lean): standing-assumption-compliant 1D counterexamples to unamended Lemma 3 (`exists_counterexample_lemma_bounded_gradient`), Theorem 2 (`exists_counterexample_thm_fo_convergence`), and Corollary 2 (`exists_counterexample_cor_main_fo`, `exists_counterexample_stepDecay_recursion`).
- [`EmpiricalModels.lean`](Papers/arxiv_2204_08281/EmpiricalModels.lean): SFpark dynamic pricing model (`sfparkLoss`, `sfparkDist`, `sfpark_performativeRisk_eq`, `sfpark_isMixtureDominant`, `sfpark_isSmoothPerformativeRisk`, `sfparkBeachSTX`), strategic classification best response and regularized logistic loss (`strategicUtility`, `strategicBestResponse_isMaxOn`, `strategicLogisticLoss`, `strategic_isMixtureDominant`), and a 2D non-atomic continuous-measure witness jointly instantiating both zeroth-order and first-order main theorems (`emp2d_zo_convergence`, `emp2d_zo_sample_complexity`, `emp2d_fo_convergence`, `emp2d_fo_superEpoch_convergence`).
