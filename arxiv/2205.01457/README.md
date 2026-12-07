# Formalization of `arXiv:2205.01457v2` — Efficient Algorithms for Implementing Incremental Proximal-Point Methods

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, module system) formalization of Alex Shtoff, *"Efficient algorithms for implementing incremental proximal-point methods"* (`arXiv:2205.01457v2`), built over canonical `Mathlib`, `TauCeti`, and `PaperLib` interfaces inside `namespace Papers.arxiv_2205_01457` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In addition to all compiled theoretical statements in Sections 2–4 and Appendices A–B of `arXiv:2205.01457v2`, the repository also formalizes the quadratic-model extensions (phase retrieval and factorization machines) from the commented-out `v1` Section 5.

## Formalization Notes

This note documents mathematical discrepancies, qualification hypotheses, and typographical slips observed in Alex Shtoff, *"Efficient algorithms for implementing incremental proximal-point methods"* (`arXiv:2205.01457v2`, plus the commented-out `v1` Section 5 extensions), together with concrete Lean 4 counterexamples and sharp amended formulations proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2205_01457`.

### Substantive Mathematical Notes for Compiled `v2` Statements (Sections 2–4 & Appendices A–B)

1. **Swapped binary cross-entropy cases in logistic regression** (`arXiv:2205.01457v2`, Section 2.1)
   - **Statement in source**: With $\sigma(\mathbf{x}) = (1 + \exp(-\mathbf{a}^T \mathbf{x}))^{-1} = P(y = 1 \mid \mathbf{x})$, the cases display assigns $-\ln(\sigma(\mathbf{x}))$ to $y = -1$ and $-\ln(1 - \sigma(\mathbf{x}))$ to $y = 1$, immediately followed by $f(\mathbf{x}) = \ln(1 + \exp(-y \mathbf{a}^T \mathbf{x}))$.
   - **Counterexample (`Papers.arxiv_2205_01457.exists_swappedBinaryCrossEntropy_ne_softplus`)**: On `Fin 1` with `y = 1` and `a = x = EuclideanSpace.single 0 1`, the swapped cases formula evaluates to `Real.softplus 1 = log(1 + exp 1) ≠ log(1 + exp (-1)) = Real.softplus (-1)`.
   - **Adjusted formulation (`Papers.arxiv_2205_01457.binaryCrossEntropy_eq_softplus`)**: Assigning $-\ln(\sigma(\mathbf{x}))$ (`-Real.log (Real.sigmoid ⟪a, x⟫)`) to $y = 1$ and $-\ln(1 - \sigma(\mathbf{x}))$ to $y = -1$ matches `Real.softplus (-y * ⟪a, x⟫)` for all `y ∈ {-1, 1}`.

2. **Missing relative-interior Slater qualification in Theorem 1** (`arXiv:2205.01457v2`, Section 2.2.1, Theorem 1)
   - **Statement in source**: Assumes only closedness, properness, convexity of $f$, finite primal optimal value $f_{\mathrm{opt}} > -\infty$, and existence of a feasible point $\hat{\mathbf{x}} \in \operatorname{dom}(f)$ with $\mathbf{A}\hat{\mathbf{x}} = \mathbf{b}$, yet asserts strong duality with dual attainment $q(\mathbf{s}^*) = f_{\mathrm{opt}}$.
   - **Counterexample (`Papers.arxiv_2205_01457.exists_thm1_strongDuality_unattained_counterexample`)**: On `EuclideanSpace ℝ (Fin 2)` with `f x = if (x 0)^2 ≤ x 1 then (x 0 : EReal) else ⊤`, `A = Matrix.of ![![0, 1]]`, and `b = 0`, `f` is proper, closed, convex, finite-optimal (`linConstrPrimalVal f A b = 0`), and feasible at `0 ∈ dom(f)`, yet `linConstrDualObj f A b s < 0` for all `s` (taking value `-1 / (4 s₀)` for `s₀ > 0` and at most `-1 + s₀ ≤ -1` for `s₀ ≤ 0`) and attains no maximum.
   - **Adjusted formulation (`Papers.arxiv_2205_01457.strongDuality_attainment`, `Papers.arxiv_2205_01457.strongDuality`, `Papers.arxiv_2205_01457.strongDuality_of_dom_univ`)**: Requiring relative-interior feasibility `∃ xHat ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}, A.toEuclideanLin xHat = b` (automatically satisfied when `dom(f) = Set.univ` in `strongDuality_of_dom_univ`) yields dual attainment and zero duality gap.

3. **Unguarded `a = 0` strong concavity and uniqueness claim for `(CL)`** (`arXiv:2205.01457v2`, Section 2.2.2, Equation (3), and Section 2.2.5 Hinge formula)
   - **Statement in source**: Asserts that $q(s) = -\frac{\eta \|\mathbf{a}\|_2^2}{2} s^2 + (\langle \mathbf{a}, \mathbf{x}_t \rangle + b)s - h^*(s)$ is strongly concave and admits a unique maximizer $s^*$ without assuming $\mathbf{a} \neq \mathbf{0}$ (and writes `max(0, min(1, β / α))` without guarding $\alpha = \eta \|\mathbf{a}\|_2^2 > 0$).
   - **Counterexample (`Papers.arxiv_2205_01457.exists_cvxLin_zero_vector_counterexample`)**: On `Fin 1` with `a = 0`, `xₜ = 0`, `η = 1`: `(i)` for `h₁ z = (Real.relu z : EReal)` and `b₁ = 0`, `cvxLinDual ≡ 0` on `[0, 1]`, failing strong concavity (`∀ μ > 0`), strict concavity, and uniqueness (`0` and `1` are both maximizers); `(ii)` for feasible proper closed convex `h₂ z = if 0 ≤ z then (-Real.sqrt z : EReal) else ⊤` and `b₂ = 0`, `cvxLinDual s = 1 / (4 s)` on `(-∞, 0)` and attains no maximum.
   - **Adjusted formulation (`Papers.arxiv_2205_01457.strongConcaveOn_cvxLinDual`, `Papers.arxiv_2205_01457.existsUnique_isMaxOn_cvxLinDual`, `Papers.arxiv_2205_01457.isMaxOn_cvxLinDual_iff_eq_proximalMap`, `Papers.arxiv_2205_01457.hinge_dual_isMaxOn_iff`)**: States `StrongConcaveOn` with exact modulus `η * ‖a‖ ^ 2` and adds `(ha : a ≠ 0)` (resp. `0 < α`) for dual uniqueness; primal recovery `proximalMap_eq_of_isMaxOn_cvxLinDual` requires no `a ≠ 0` assumption whenever a dual maximizer exists.

4. **Missing relative-interior qualification in regularized `(RCL)` dual attainment** (`arXiv:2205.01457v2`, Section 3.2)
   - **Statement in source**: Invokes Theorem 1 on the split `(RCL)` program to conclude existence of a dual maximizer $s^* \in \operatorname{dom}(h^*)$ without relative-interior qualification.
   - **Counterexample (`Papers.arxiv_2205_01457.exists_regCvxLin_unattained_counterexample`)**: On `Fin 2` with `r x = if (x 0)^2 ≤ x 1 then (x 0 : EReal) else ⊤`, `h = TauCeti.erealIndicator (Set.Iic 0)`, `a = EuclideanSpace.single 1 1`, `xₜ = 0`, `b = 0`, and `η = 1`, primal feasibility holds at `0` with finite minimum `0`, yet `regCvxLinDual < 0` everywhere (`≤ -(s + 2) / (2 s + 3)^2` for `s ≥ 0` and `⊥` for `s < 0`, bounded below by `-1 / (4 s + 2)`) and attains no maximum.
   - **Adjusted formulation (`Papers.arxiv_2205_01457.exists_isMaxOn_regCvxLinDual`, `Papers.arxiv_2205_01457.exists_isMaxOn_regCvxLinDual_of_dom_univ`)**: Adds relative-interior qualification `∃ x₀ ∈ intrinsicInterior ℝ {x | r x ≠ ⊤}, ⟪a, x₀⟫ + b ∈ intrinsicInterior ℝ {z | h z ≠ ⊤}` (dropped automatically for real-valued `h` with `∀ z, h z ≠ ⊤` in `exists_isMaxOn_regCvxLinDual_of_dom_univ`).

5. **Missing relative-interior qualification in mini-batch `(CL-B)` dual attainment** (`arXiv:2205.01457v2`, Section 4.2)
   - **Statement in source**: Invokes Theorem 1 on `(CL-B)` to claim dual attainment without a relative-interior condition on $\operatorname{dom}(h)$.
   - **Counterexample (`Papers.arxiv_2205_01457.exists_miniBatch_unattained_counterexample`)**: For `m = 2, d = 1` with `h z = if 0 ≤ z then (-Real.sqrt z : EReal) else ⊤`, `A = Matrix.of ![![1], ![-1]]`, `b = 0`, `xₜ = 0`, and `η = 1`, `x = 0` is feasible with finite minimum `0`, yet `miniBatchDual h A xₜ b η s = -(1 / 2) * (s 0 - s 1)^2 + 1 / (16 * s 0) + 1 / (16 * s 1) < 0` for `s₀, s₁ < 0` (and `⊥` otherwise), approaching `0` along `(-R, -R)` without attainment.
   - **Adjusted formulation (`Papers.arxiv_2205_01457.exists_isMaxOn_miniBatchDual`, `Papers.arxiv_2205_01457.exists_isMaxOn_miniBatchDual_of_real`)**: Adds relative-interior qualification `∃ xHat, ∀ i, A.toEuclideanLin xHat i + b i ∈ intrinsicInterior ℝ {z | h z ≠ ⊤}` (dropped automatically for all real-valued `h : ℝ → ℝ` in `exists_isMaxOn_miniBatchDual_of_real`).

6. **Missing minus sign in mini-batch `Hinge` dual display** (`arXiv:2205.01457v2`, Section 4.2 prose and Appendix B.3)
   - **Statement in source**: Both the Section 4.2 oracle description and the Appendix B.3 `Hinge` dual display write $\max_{\mathbf{s}} \tfrac{1}{2} \|\mathbf{P}\mathbf{s}\|_2^2 + \mathbf{c}^T\mathbf{s}$ (subject to $0 \le s_i \le 1/m$), omitting the minus sign before $\tfrac{1}{2}\|\mathbf{P}\mathbf{s}\|_2^2$ (whereas the Section 4.1 derivation and the Appendix B.3 `CVXPY` minimization `0.5 * sum_squares(P @ s) - sum(c * s)` carry the correct sign).
   - **Counterexample (`Papers.arxiv_2205_01457.exists_miniBatchHinge_missing_minus_sign_counterexample`)**: For `1 × 1` `A = 1`, `b = 0`, `xₜ = 0`, `η = 1` (`P = 1`, `c = 0`), the positive-sign objective `(1 / 2) ‖P s‖² + ⟪c, s⟫` is uniquely maximized over `[0, 1]` at `s = 1` (producing `x = -1`), whereas `miniBatchHingeDual` is uniquely maximized at `0` and `TauCeti.proximalMap` equals `0 ≠ -1`.
   - **Adjusted formulation (`Papers.arxiv_2205_01457.hinge_miniBatch_attainment_and_recovery`)**: Maximizing `-(1 / 2) ‖P s‖² + ⟪c, s⟫` over `miniBatchBox m` matches `miniBatchDual` and recovers the unique proximal minimizer.

### Notes on Commented-Out `v1` Section 5 Extensions (Absent from Compiled `v2`)

The modules `QuadraticSaddle`, `PhaseRetrieval`, `FMModel`, `FMInverse`, and `DomainWitnesses` formalize the non-linear quadratic-model extensions from `arXiv:2205.01457v1` Section 5, which is commented out in the `v2` source (`proxpt.tex`) and does not appear in the compiled `v2` manuscript. The following notes apply solely to that commented-out `v1` Section 5 text:

1. **Maximum-vs-uniform eigenvalue step-size bound in `v1` Lemma 6(ii)** (commented-out `v1` Section 5.2)
   - **Statement in `v1` source**: Assumes $\eta < \max_i \frac{1}{L |\lambda_i|}$ (written over nonzero eigenvalues) and claims $s \mathbf{A} + \eta^{-1} \mathbf{I} \succ 0$ and convexity of $\mathcal{Q}(\mathbf{x}, s)$ for all $s \in \operatorname{dom}(h^*)$.
   - **Counterexample (`Papers.arxiv_2205_01457.exists_lemma6_max_step_bound_counterexample`)**: On `Fin 2` with `A = diag(-2, 1)`, `L = 1` (`absLoss`), and `η = 3 / 4`, we have `η < max(1/2, 1) = 1`, yet at `s = 1 ∈ [-1, 1]`, `s • A + η⁻¹ • 1 = diag(-2/3, 7/3)` fails positive semidefiniteness and `quadSaddleReal ... s` is non-convex.
   - **Adjusted formulation (`Papers.arxiv_2205_01457.posDef_and_strictConvexOn_of_lipschitz_step_bound`)**: Under the uniform bound `∀ i, η * L * |λ_i| < 1` (equivalently `η < min_i 1 / (L |λ_i|)` over nonzero eigenvalues), `s • A + η⁻¹ • 1` is positive definite and `x ↦ quadSaddleReal ... x s` is strictly convex for every `s ∈ dom(h*)`.

2. **Slice minimization typo `min_s` vs `max_s` in `v1` Lemma 7** (commented-out `v1` Section 5.2)
   - **Statement in `v1` source**: States that $(\mathbf{x}^*, s^*)$ is a saddle point iff $\mathcal{Q}(\mathbf{x}^*, s^*) = \min_{\mathbf{x}} \mathcal{Q}(\mathbf{x}, s^*) = \min_{s \in S} \mathcal{Q}(\mathbf{x}^*, s)$.
   - **Counterexample (`Papers.arxiv_2205_01457.exists_lemma7_min_slice_counterexample`)**: On `Fin 1` with `A = 0`, `b = 1`, `xₜ = 2`, `c = 0`, `η = 1`, `absLoss`, `(xStar = 1, sStar = 1)` is a saddle point of `quadSaddleReal` on `ℝ × [-1, 1]`, yet `sStar = 1` maximizes (and does not minimize) `s ↦ Q xStar s` (`Q 1 (-1) = -1/2 < 3/2 = Q 1 1`).
   - **Adjusted formulation (`Papers.arxiv_2205_01457.isSaddlePointOn_iff_minimax_and_slice_opt`)**: Replaces $\min_{s \in S}$ with $\max_{s \in S}$.

3. **Missing nonemptiness/convexity and empty-sublevel guard in `v1` Lemma 8** (commented-out `v1` Section 5.2)
   - **Statement in `v1` source**: Concludes saddle-point compactness/nonemptiness from compactness of $\{\mathbf{x} : \omega(\mathbf{x}, \bar{s}) \le \gamma\}$ without requiring the sublevel set to be nonempty or $S$ to be nonempty and convex.
   - **Counterexample (`Papers.arxiv_2205_01457.exists_lemma8_empty_sublevel_counterexample`)**: With `ω x s = exp(-x 0)`, `S = [0, 1]`, `sBar = 0`, `γ = 0`, all continuity/convexity/concavity assumptions hold and `{x | ω x 0 ≤ 0} = ∅` is compact, yet the saddle-point set is empty.
   - **Adjusted formulation (`Papers.arxiv_2205_01457.saddlePoint_nonempty_and_isCompact`)**: Adding `S.Nonempty`, `Convex ℝ S`, and `{x | ω x sBar ≤ γ}.Nonempty` makes the saddle-point set nonempty and compact.

4. **Sign discrepancy in matrix-inverse quadratic derivative in `v1` Lemma 9** (commented-out `v1` Section 5.2)
   - **Statement in `v1` source**: The displayed formula writes $\omega'(s) = \tfrac{1}{2} \mathbf{z}^T \mathbf{A} \mathbf{z} - \mathbf{b}^T \mathbf{z}$, contradicting $+\mathbf{b}^T \mathbf{z}$ derived in its own proof.
   - **Counterexample (`Papers.arxiv_2205_01457.exists_lemma9_minus_sign_counterexample`)**: On `Fin 1` with `A = 1`, `a = b = e₀`, `μ = 1`, `s₀ = 0`, `quadInvForm` has derivative `3 / 2 = (1/2) ⟪z, A z⟫ + ⟪b, z⟫`, not `-1 / 2 = (1/2) ⟪z, A z⟫ - ⟪b, z⟫`.
   - **Adjusted formulation (`Papers.arxiv_2205_01457.hasDerivAt_quadInvForm`)**: States and proves $\omega'(s) = \tfrac{1}{2} \mathbf{z}^T \mathbf{A} \mathbf{z} + \mathbf{b}^T \mathbf{z}$.

5. **Unguarded strict concavity and dual uniqueness of `q(s)` in `v1` Section 5.2** (commented-out `v1` Section 5.2)
   - **Statement in `v1` source**: Claims that under the Section 5.2 hypotheses (`h` convex Lipschitz, `A` symmetric, `0 < η`, and `s A + η⁻¹ I ≻ 0` on `dom(h*)`), $q(s) = \min_{\mathbf{x}} \mathcal{Q}(\mathbf{x}, s)$ is strictly concave and has a unique maximizer $s^*$.
   - **Counterexample (`Papers.arxiv_2205_01457.exists_quadDualReal_not_strictConcave_counterexample`)**: On `Fin 1` with `A = 0`, `b = 0`, `xₜ = 0`, `c = 0`, `η = 1`, and `h = absLoss`, all standing hypotheses hold (`s • A + η⁻¹ • 1 = 1` is positive definite across `dom(h*) = [-1, 1]`), yet `quadDualReal ≡ 0` on `[-1, 1]`, violating strict concavity and uniqueness (`-1` and `1` are both maximizers).
   - **Adjusted formulation (`Papers.arxiv_2205_01457.concaveOn_quadDualReal`, `Papers.arxiv_2205_01457.quadPrimalSol_unique_minimizer_of_isMaxOn_quadDualReal`, `Papers.arxiv_2205_01457.strictConcaveOn_quadDualReal_of_strictConvexOn_conj`, `Papers.arxiv_2205_01457.existsUnique_isMaxOn_quadDualReal_of_strictConcaveOn`)**: Establishes `ConcaveOn` in full generality and uniqueness of the primal proximal solution `quadPrimalSol A b xₜ η sStar` even when `sStar` is non-unique, and additionally proves `StrictConcaveOn` and unique dual attainment `∃! sStar` whenever `(h* ·).toReal` is strictly convex on `dom(h*)` (e.g., `Real.softplus`) or `quadDualReal` is strictly concave.

6. **Literal spectral bound in `v1` Lemma 10 and `v1` Lemma 12 singularity** (commented-out `v1` Section 5.5.1 and Section 5.5.2)
   - **Statement in `v1` source**: Claims all eigenvalues of $\tilde{\mathbf{A}} = -y(\mathbf{a}\mathbf{a}^T - \operatorname{diag}(a_i^2))$ satisfy $|\lambda| \le \max(\|\mathbf{a}\|_\infty^2, \|\mathbf{a}\|_2^2 - \|\mathbf{a}\|_\infty^2)$, and assumes $\eta < 1 / \max(\|\mathbf{a}\|_\infty^2, \|\mathbf{a}\|_2^2 - \|\mathbf{a}\|_\infty^2)$ in `v1` Lemma 12. In the proof of `v1` Lemma 10, maximizing over coordinates $i$ replaces $-a_i^2$ by $-\min_i a_i^2$, not $-\|\mathbf{a}\|_\infty^2$.
   - **Counterexamples**:
     - `Papers.arxiv_2205_01457.exists_fmTildeMat_eigenvalue_gt_literal_bound`: For `a = (28, 17, 17)` and `y = -1`, `max(‖a‖_∞², ‖a‖₂² - ‖a‖_∞²) = 784`, whereas `fmTildeMat a (-1)` has eigenvector `(8, 7, 7)` with eigenvalue `833 > 784`.
     - `Papers.arxiv_2205_01457.exists_fm_lemma12_singularity_counterexample`: For `a = (28, 17, 17)`, `y = 1`, `s = 1`, and `η = 1 / 833 < 1 / 784`, the Sherman–Morrison denominator `fmGammaDenom a 1 (1 / 833) 1` vanishes and `s • fmTildeMat a 1 + η⁻¹ • 1` is singular.
   - **Adjusted formulations**:
     - General input bound (`Papers.arxiv_2205_01457.fmSpectralBound`, `fmSpectralBound_eq_max_sup_sub_inf`, `posDef_fmTildeMat_and_fmQuadMat_of_fmSpectralBound`, `fmCTR_recovery_of_fmSpectralBound`): replaces the literal bound by `max_i max(a_i², ‖a‖₂² - a_i²)` (`= max(max_i a_i², ‖a‖₂² - min_i a_i²)`).
     - Binary `{0, 1}` feature-indicator bound (`Papers.arxiv_2205_01457.fmCTR_recovery_of_zero_or_one`): when `a_i ∈ {0, 1}` for all `i`, `(s • fmTildeMat a y + η⁻¹ • 1)` is positive definite and `fmGammaDenom > 0` whenever `η * max 1 (EuclideanSpace.l0Norm a - 1) < 1`, matching the `v1` `nnz(a) - 1` formula.

### Minor Typographical & Presentation Notes (Already Harmonized in Proofs)

- **Section 2.1 (`v2`, APROX bias)**: writes $\phi(\mathbf{x}_t) - \langle \phi(\mathbf{x}_t), \mathbf{x}_t \rangle$ missing $\nabla$ on $\phi$ inside the inner product (formalized with $\langle \nabla \phi(\mathbf{x}_t), \mathbf{x}_t \rangle$ in `aproxModel_eq_relu_comp_affine`).
- **Section 2.1 (`v2`, prox-linear index)**: writes $\mathbf{a} = \nabla g(\mathbf{x})$ instead of $\nabla g(\mathbf{x}_t)$ (formalized at $\mathbf{x}_t$ in `proxLinearModel_eq_comp_affine`).
- **Section 2.2.4 (`v2`, Proposition 1 proof)**: writes $+\ln(1+s)$ where $+\ln(1-s)$ matches Equation (4) and the rest of the proof (`ConjugateLosses.lean`).
- **Section 3.2 (`v2`, non-compact domain prose)**: writes "interior of $\operatorname{dom}(h)$" for "interior of $\operatorname{dom}(h^*)$" (`RegularizedProx.lean`).
- **Section 4 (`v2`, mini-batch index typos)**: uses dummy index $j$ in the summation $\sum_{j \in B} f_i(\mathbf{x})$ (Section 4) and $\sum_{z=1}^m$ (Section 4.1) instead of summing over $i$ (`MiniBatchProx.lean`).
- **Commented-out `v1` Section 5.1.2**: writes the Bernoulli KL formula $y \ln(y/x) + (1-y)\ln((1-y)/(1-x))$ rather than $-y\ln x - (1-y)\ln(1-x)$; both coincide for $y \in \{0, 1\}$ under $0 \ln 0 = 0$ and yield the exact displayed CTR cost (`FMModel.fmCTR_crossEntropy_zero_one`).
- **Commented-out `v1` Sections 5.4 & 5.5.2**: prose writes $\mathbf{p} = \frac{1}{\eta}\mathbf{x}_t + s\mathbf{b}$ instead of $\frac{1}{\eta}\mathbf{x}_t - s\mathbf{b}$; for Phase Retrieval $\mathbf{b} = \mathbf{0}$ so both coincide, and for FM CTR the displayed formulas and code compute $\frac{1}{\eta}\mathbf{x}_t - s\mathbf{b} = \frac{1}{\eta}\mathbf{x}_t + s(y, y\mathbf{a}, \mathbf{0})$ accurately (`PhaseRetrieval.lean`, `FMInverse.lean`).
- **Commented-out `v1` Section 5.5.2 (`v1` Lemma 12 proof)**: intermediate LHS display writes $-y s \operatorname{diag}(\mathbf{a}\mathbf{a}^T)$ instead of $+y s \operatorname{diag}(\mathbf{a}\mathbf{a}^T)$, while the lemma statement and $\mathbf{D}$ have the correct $+y s \operatorname{diag}(\mathbf{a}\mathbf{a}^T)$ (`FMInverse.lean`).

## Source & Attribution

- **Title**: *Efficient algorithms for implementing incremental proximal-point methods*
- **Author(s)**: Alex Shtoff
- **Copyright**: Copyright © 2022 Alex Shtoff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.01457 (`arXiv:2205.01457v2`); arXiv cs.LG (2022; v2 updated 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all theoretical statements, dual reductions, conjugate identities, Cholesky factorization formulas, and regularized and mini-batch specializations in Sections 2–4 and Appendices A–B of `arXiv:2205.01457v2` (`proxpt.tex`), together with the non-linear quadratic-model extensions (Sherman–Morrison/Kronecker linear-system formulas, sparse-feature invariance, phase retrieval, and factorization machines) from the commented-out `v1` Section 5. Numerical runtime measurements and PyTorch/CVXPY software wrapper engineering prose are not mathematical theorems; source formula discrepancies and typographical slips encountered in prose or displays are documented with concrete Lean counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Sections (`proxpt.tex`) | Main Content |
|:--- |:--- |:--- |
| `Papers.arxiv_2205_01457.ConvexDuality` | `v2` Sec 2.2.1–2.2.2 | Linearly constrained Lagrangian strong duality (Theorem 1, `strongDuality`), 1D dual reduction `cvxLinDual`, unique maximizer & primal proximal recovery (`proximalMap_eq_of_isMaxOn_cvxLinDual`, `moreauEnvelope_cvxLin_eq_cvxLinDual`). |
| `Papers.arxiv_2205_01457.ConjugateLosses` | `v2` Sec 2.2.2–2.2.5, Table 1 | Loss definitions (`halfSquaredLoss`, `absLoss`) and Fenchel conjugates & biconjugates for `halfSquaredLoss`, `Real.softplus`, `-Real.binEntropy`, `Real.relu`, and `absLoss`, dyadic bracketing, Proposition 1 (`existsUnique_logisticDual_argmax`). |
| `Papers.arxiv_2205_01457.RegularizedProx` | `v2` Sec 3, Table 2 | Regularized dual `regCvxLinDual` (Proposition 2, `iInf_regCvxLinLagrangian_eq_regCvxLinDual`), Moreau envelope gradient (Proposition 3, `hasGradientAt_moreauEnvelope_toNNReal`, `contDiff_one_moreauEnvelope_toNNReal`), scanning bracket theory, `EuclideanSpace.l1Norm`/`l2SqReg`/`l2NormReg` proximal formulas (`proximalMap_mul_l1Norm`, `proximalMap_l1Norm`). |
| `Papers.arxiv_2205_01457.SingleSampleSpecializations` | `v2` Sec 2.1, Sec 3.2, Appendix A | Closed-form `absLoss` prox, `aproxModel` (`Real.relu`), `proxLinearModel` (incl. `Real.softplus` BCE), regularized `Logistic` & `Hinge` classes, Lasso & SVM prox corollaries, plus historical `v1` `quad_coef` snippet witness (`exists_regCvxLin_code_quad_coef_ne_dual`, already fixed in `v2` `proxpt.tex`). |
| `Papers.arxiv_2205_01457.MiniBatchProx` | `v2` Sec 2.1, Sec 4.1–4.2 | Binary cross-entropy reduction (`binaryCrossEntropy_eq_softplus` via `Real.sigmoid`/`Real.softplus`), `Statistics.quantileLoss` conjugate & closed-form prox, single-sample prox for `halfSquaredLoss`/`Real.softplus`/`Real.relu`, mini-batch dual equivalence, attainment (`exists_isMaxOn_miniBatchDual`), and primal recovery (`proximalMap_and_isMinOn_of_isMaxOn_miniBatchDual`). |
| `Papers.arxiv_2205_01457.MiniBatchClasses` | `v2` Sec 4.2, Appendix B (B.1–B.3) | `(P, c)` dual parameterization (`miniBatchP`, `miniBatchC`, `miniBatchDualReal`), `HalfSquared` SPD Cholesky factorization via `TauCeti.cholesky` (`halfSquared_miniBatch_cholesky_recovery`), `Logistic` (`Real.softplus`/`Real.binEntropy`) strict concavity & interior unique maximizer (`logistic_miniBatch_recovery`), `Hinge` (`Real.relu`) compact box recovery & missing-minus-sign counterexample, and `nonvacuity_miniBatch_fin2`. |
| `Papers.arxiv_2205_01457.QuadraticSaddle` | `v1` Sec 5.2 (commented out in `v2`) | Adjusted formulations of `v1` Lemmas 6–9, dual attainment, strict concavity under strictly convex `h*` (`strictConcaveOn_quadDualReal_of_strictConvexOn_conj`, `existsUnique_isMaxOn_quadDualReal_of_strictConcaveOn`), and unique primal proximal recovery (`quadPrimalSol_unique_minimizer_of_isMaxOn_quadDualReal`). |
| `Papers.arxiv_2205_01457.PhaseRetrieval` | `v1` Sec 5.3–5.4 (commented out in `v2`) | Phase retrieval rank-one quadratic model, eigenvalue dichotomy, `2 * η * ‖a‖^2 < 1` step-size bound, Sherman–Morrison `phaseRetrievalSolveSystem` / `phaseRetrievalDualEval` / `phaseRetrievalDualDeriv`, end-to-end recovery (`phaseRetrieval_dual_attainment_and_recovery`). |
| `Papers.arxiv_2205_01457.FMModel` | `v1` Sec 5.5.1 (commented out in `v2`) | Factorization machine inference & Rendle identity (`fmInference_eq_rendle`), CTR cross-entropy reductions (`Real.sigmoid`, `Real.softplus`), Kronecker block matrix `fmQuadMat`, `v1` Lemma 10 counterexample (`exists_fmTildeMat_eigenvalue_gt_literal_bound`), repaired spectral bound `fmSpectralBound` & `{0, 1}` bound via `EuclideanSpace.l0Norm`. |
| `Papers.arxiv_2205_01457.FMInverse` | `v1` Sec 5.5.2 (commented out in `v2`) | Kronecker identities (`v1` Lemma 11), `v1` Lemma 12 singularity counterexample (`exists_fm_lemma12_singularity_counterexample`), repaired Kronecker–Sherman–Morrison inverse, sparse-support decomposition (`fm_phi_decomposed_sparse`), end-to-end FM CTR recovery (`fmCTR_recovery_of_fmSpectralBound`, `fmCTR_recovery_of_zero_or_one`). |
| `Papers.arxiv_2205_01457.ErrataWitnesses` | `v2` Sec 2–4 & `v1` Sec 5 | Concrete counterexamples for Theorem 1 / Sections 3.2 & 4.2 Slater qualification omissions, Section 2.2.2 `a = 0`, and commented-out `v1` Section 5.2 (`exists_thm1_strongDuality_unattained_counterexample`, `exists_regCvxLin_unattained_counterexample`, `exists_miniBatch_unattained_counterexample`, `exists_cvxLin_zero_vector_counterexample`, `exists_quadDualReal_not_strictConcave_counterexample`, `exists_lemma6_max_step_bound_counterexample`, `exists_lemma7_min_slice_counterexample`, `exists_lemma8_empty_sublevel_counterexample`, `exists_lemma9_minus_sign_counterexample`) plus 2D joint non-vacuity witnesses (`nonvacuity_strongDuality_fin2`, `nonvacuity_regularizedProx_l1_halfSquared_fin2`, `nonvacuity_quadraticSaddle_logistic_fin2`). |
| `Papers.arxiv_2205_01457.DomainWitnesses` | `v1` Sec 5.3–5.5 (commented out in `v2`) | 2D and sparse 3D (`d = 3, k = 2`) joint non-vacuity witnesses `nonvacuity_phaseRetrieval_fin2` and `nonvacuity_fmCTR_fin2`. |

## Canonical Shared Carriers Reused

- **Variational, convex, and statistical carriers (`TauCeti`, `PaperLib`, `Mathlib`)**: `TauCeti.proximalMap`, `TauCeti.moreauYosidaResolvent`, `TauCeti.moreauEnvelope`, `TauCeti.fenchelConjugate`, `TauCeti.subdifferential`, `TauCeti.IsProper`, `TauCeti.erealIndicator`, `PaperLib.Optimization.Convex.FenchelRockafellar`, `PaperLib.Analysis.Variational.MoreauDecomposition`, `PaperLib.Statistics.HighDimensional.SoftThresholding` (`EuclideanSpace.softThreshold`), `PaperLib.Optimization.SparseSphere.Basic` (`EuclideanSpace.l1Norm`, `EuclideanSpace.l0Norm`), `PaperLib.Analysis.Matrix.DissipativeExponential` (`Real.softplus`), `PaperLib.Analysis.Approximation.BarronRidge` (`Real.relu`), `PaperLib.Statistics.QuantileLoss.Basic` (`Statistics.quantileLoss`), `Mathlib.Analysis.SpecialFunctions.Sigmoid` (`Real.sigmoid`), `Mathlib.Analysis.SpecialFunctions.BinaryEntropy` (`Real.binEntropy`).
- **Matrix & linear algebra (`TauCeti`, `PaperLib`, `Mathlib`)**: `TauCeti.cholesky`, `TauCeti.PosDefMatrix`, `TauCeti.PosDiagLowerTriangular`, `PaperLib.LinearAlgebra.Matrix.Woodbury`, `PaperLib.LinearAlgebra.Matrix.Kronecker`, `Matrix.IsHermitian.eigenvalues`, `Matrix.PosDef`, `EuclideanSpace`.

## Refuted & Repaired Claims Summary

All compiled statements in `arXiv:2205.01457v2` (and the commented-out `v1` Section 5 extensions) with mathematical discrepancies admit adjusted formulations under strengthened hypotheses (or sign corrections) consistent with the paper's derivations; each is verified by an explicit zero-`sorry` Lean counterexample and amended theorem (see `## Formalization Notes`):

**Compiled `v2` manuscript (Sections 2–4 & Appendices A–B):**
- Swapped `y = -1` / `y = 1` logistic cross-entropy cases (`exists_swappedBinaryCrossEntropy_ne_softplus`)
- Missing relative-interior Slater qualification in Theorem 1, Section 3.2 regularized attainment, and Section 4.2 mini-batch attainment (`exists_thm1_strongDuality_unattained_counterexample`, `exists_regCvxLin_unattained_counterexample`, `exists_miniBatch_unattained_counterexample`)
- Unguarded `a = 0` strong concavity / uniqueness claim in Section 2.2.2 (`exists_cvxLin_zero_vector_counterexample`)
- Missing minus sign in the Section 4.2 / Appendix B.3 mini-batch `Hinge` dual display (`exists_miniBatchHinge_missing_minus_sign_counterexample`)

**Commented-out `v1` Section 5 extensions (not in compiled `v2`):**
- `max_i` vs `min_i` / uniform eigenvalue step-size bound in `v1` Lemma 6 (`exists_lemma6_max_step_bound_counterexample`)
- `min_s` vs `max_s` dual slice optimality in `v1` Lemma 7 (`exists_lemma7_min_slice_counterexample`)
- Empty sublevel set / nonempty convex `S` omissions in `v1` Lemma 8 (`exists_lemma8_empty_sublevel_counterexample`)
- Sign discrepancy `- bᵀ z` vs `+ bᵀ z` in `v1` Lemma 9 (`exists_lemma9_minus_sign_counterexample`)
- Unguarded strict concavity / dual uniqueness of `q(s)` in `v1` Section 5.2 (`exists_quadDualReal_not_strictConcave_counterexample`)
- Literal eigenvalue bound `max(‖a‖_∞², ‖a‖₂² - ‖a‖_∞²)` in `v1` Lemma 10 and `v1` Lemma 12 (`exists_fmTildeMat_eigenvalue_gt_literal_bound`, `exists_fm_lemma12_singularity_counterexample`)
