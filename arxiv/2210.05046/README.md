# Data-Driven Feedback Linearization using the Koopman Generator (`arXiv:2210.05046v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, and analytical dynamical systems in
Darshan Gadginmath, Vishaal Krishnan, and Fabio Pasqualetti, *"Data-Driven Feedback Linearization
using the Koopman Generator"* (`arXiv:2210.05046v2`).

## Formalization Notes

The notes below record compiled-source statement discrepancies encountered while formalizing
`main_2.tex` (`arXiv:2210.05046v2`), together with the
corresponding counterexamples and amended theorems in `namespace Papers.arxiv_2210_05046`.

### 1. Example 1 distribution rank along the `x₂`-axis (`main_2.tex`, lines 571–580)

- **Source statement**: For `f(x) = [2 x₃², -1, 0]ᵀ` and `g(x) = [-x₁, -2 x₂, x₃ / 2]ᵀ` on `ℝ³`,
  Example 1 states that the distribution `Δ(x) = span {g(x), ad_f g(x)}` (where
  `ad_f g(x) = [-4 x₃², 2, 0]ᵀ`) has rank `2` for all `x ∈ ℝ³`.
- **Statement note**: Along the line `{x ∈ ℝ³ | x₁ = 0 ∧ x₃ = 0}`, one has
  `g(0, x₂, 0) = [0, -2 x₂, 0]ᵀ = -x₂ · ad_f g(0, x₂, 0)`, so `dim Δ(0, x₂, 0) = 1` for every
  `x₂ ∈ ℝ`. The distribution has rank `2` if and only if `x₁ ≠ 0` or `x₃ ≠ 0` (an open dense
  subset of `ℝ³`), while `dim span {ad_f^k g(x) | k ∈ ℕ} ≤ 2 < 3` still holds for all `x ∈ ℝ³`.
- **Counterexample & adjusted formulation** (`Papers/arxiv_2210_05046/KoopmanGenerator.lean`):
  `example1_rank_eq_one_on_x2_axis` and `example1_rank_ne_two_at_e2` prove rank `1 ≠ 2` on the
  `x₂`-axis; `example1_finrank_span_eq_two_iff` proves `finrank Δ(x) = 2 ↔ x₀ ≠ 0 ∨ x₂ ≠ 0`.

### 2. Theorem 3.1 hypotheses for forward existence and local converse (`main_2.tex`, lines 788–799 & Appendix A, lines 1336–1373)

- **Source statement**: Theorem 3.1 states that for an
  `(r - 1)`-dimensional distribution `Δ = span {g, ad_f g, ..., ad_f^{r-2} g}` of `f, g`,
  involutivity of `Δ` is equivalent to the existence of `h ∈ C^r(X)` and `α ∈ C(X)` such that
  `L_{f + g α}` is locally nilpotent with index `r` at `h` and its cyclic subspace is stable with
  respect to `α`.
- **Statement notes**:
  1. *Forward direction (`(i) ⇒ (ii)`)*: As in classical feedback linearization (Isidori,
     *Nonlinear Control Systems*, Proposition 4.1.3; Slotine & Li, *Applied Nonlinear Control*,
     Theorem 6.2), existence of a relative-degree-`r` observable annihilating `Δ` holds locally
     around `x₀` and requires `ad_f^{r-1} g(x₀) ∉ Δ(x₀)` (equivalently, linear independence of
     `{g(x₀), ..., ad_f^{r-1} g(x₀)}`). When `ad_f^{r-1} g ∈ Δ`, every observable annihilating
     `Δ` also satisfies `L_g L_f^{r-1} h = (-1)^{r-1} L_{ad_f^{r-1} g} h = 0`; in particular, for
     `n = 2, r = 2`, `f = 0`, and `g(x) = [1, 0]ᵀ` on `ℝ²`, `Δ = span {g}` is `1`-dimensional
     and involutive everywhere, yet any differentiable observable `h` with `L_g h = 0` satisfies
     `L_{f + g α} h = 0`, precluding nilpotency of index `2`.
  2. *Converse direction (`(ii) ⇒ (i)`), partial relative degree `r < n`*: In Appendix A
     (line 1371), the proof identifies the annihilator of `g` with an `(r - 1)`-dimensional space,
     which holds on cotangent fibers when `r = n` (full-state dimension, Isidori Theorem 4.2.3).
     When `3 ≤ r < n`, a single relative-degree-`r` observable `h` supplies only one annihilating
     differential `dh` for the `(r - 1)`-dimensional distribution `Δ ⊆ ℝ^n`, which does not imply
     involutivity of `Δ`: on `ℝ⁴` with `r = 3`, `f(x) = [x₂, x₃, 0, x₃² / 2]ᵀ`, and
     `g(x) = [0, 0, 1, 0]ᵀ`, `{g, ad_f g, ad_f² g}` has rank `3` everywhere (so `Δ` has constant
     dimension `2`), and `h(x) = x₁` with `α = 0` satisfies condition `(ii)` globally with
     relative degree `3`, whereas `[g, ad_f g](x) = [0, 0, 0, -1]ᵀ ∉ Δ(x)` at every `x ∈ ℝ⁴`.
  3. *Local open-subset nilpotency around `x₀`*: Even when `r = n = 3`, requiring index-`r`
     nilpotency of `L_{f + g α}` only on a single open neighborhood `W` of `x₀` allows `h` to
     vanish identically near `x₀` while attaining nonzero Lie iterates on a separate open region
     (for instance on `U = {x ∈ ℝ³ | x₁ < 1} ∪ {x ∈ ℝ³ | x₁ > 2}` around `x₀ = 0`). Requiring
     index-`r` local nilpotency across nonempty open subsets `V ⊆ W` prevents `dh` from vanishing
     on any open subset near `x₀` and yields the exact local equivalence in full dimension `r = n`.
- **Counterexamples & adjusted formulations** (`Papers/arxiv_2210_05046/KoopmanNilpotency.lean`):
  `forward_koopman_nilpotent_counterexample_zero_drift`,
  `converse_koopman_nilpotent_counterexample_r3_n4`, and
  `converse_koopman_nilpotent_counterexample_single_open` formalize all three counterexamples;
  `exists_nilpotent_koopman_of_involutive` (and `exists_family_nilpotent_koopman_of_involutive`)
  proves the local Frobenius forward theorem for all `1 ≤ r ≤ n`, while
  `involutive_iff_exists_nilpotent_koopman_fullState` proves the full local equivalence in the
  full-state regime `r = dim E` (and `VectorField.isLocallyIntegrableAt_iff_eventually_isInvolutiveOn`
  characterizes involutivity for general rank via `n - r + 1` independent observables).
- **Cyclic stability predicate**: In `involutive_iff_exists_nilpotent_koopman_fullState`, stability
  of the cyclic subspace with respect to `α` is formalized via `IsFeedbackStableCyclicOn`
  (vanishing of `L_g L_f^k h` for `k + 1 < r`) rather than `IsGateauxStableSubspace` directly; the
  equivalence between Gâteaux stability of the affine closed-loop observable map and vanishing of
  the control multiplier `b` is bridged separately on `X₀ →ᵇ ℝ` in
  `isGateauxStableSubspace_closedLoop_bcf_iff`.

### 3. Eq. (4) zero-state discussion and fixed-`K` scope of Theorem 3.2(a) (`main_2.tex`, lines 925 & 1028–1032)

- **Source statements**: Line 925 remarks that `K = 0, G = 0` and an arbitrary nonzero `J`
  minimizes the unconstrained objective in Eq. (4), and
  Theorem 3.2(a) writes `[Gᵀ Jᵀ]` in terms of `K` on the
  right-hand side as the solution to Eq. (4).
- **Statement note**: At `K = 0` and `G = 0`, for any `r ≥ 1`, any state dictionary sequence `D`,
  any step `τ`, and any drift dictionary `θ`, the objective of Eq. (4) reduces to
  `∑_t (u_t · Jᵀ γ(x_t))²` (since `‖B‖₂ = 1`), which attains `0` at `J = 0` and is strictly
  positive whenever `u_t · Jᵀ γ(x_t) ≠ 0`, while `(K, G, J) = (0, 0, 0)` always attains the
  unconstrained joint global minimum `0`. Correspondingly, Eq. (6) in Theorem 3.2(a)
  gives the unique minimum-Euclidean-norm least-squares control parameters `(G, J)` for any fixed
  state-dictionary weight vector `K` (with state-evaluated control dictionaries `Θ(X), Γ(X)`).
- **Counterexample & adjusted formulation** (`Papers/arxiv_2210_05046/DataDriven.lean`):
  `fullStateFiniteDiffCost_zero_at_zero`, `fullStateFiniteDiffCost_zero_KG_eq`, and
  `fullStateFiniteDiffCost_pos_of_exists_mul_ne_zero` prove the general characterization for
  arbitrary `r ≥ 1` and dictionaries, and `fullStateFiniteDiffCost_pos_of_zero_KG_nonzero_J`
  instantiates the nonzero-`J` counterexample on a non-degenerate `r = M = k = N = 2` trajectory
  with `D ≠ 0`, `θ ≠ 0`, `τ = 1 / 10 > 0`, and `J ≠ 0`;
  `fullStateDerivCost_singleStepFullState_le`,
  `existsUnique_fullStateDerivCost_minimizer_minNorm`,
  `existsUnique_fullStateFiniteDiffCost_minimizer_minNorm`, and
  `exact_recovery_singleStepFullState_witness` prove minimum-norm global optimality
  of `singleStepFullState` over `(G, J)` for every fixed `K` and non-degenerate recovery.

### 4. Modified Van der Pol drift-cancellation scaling (`main_2.tex`, lines 1121–1123)

- **Source statement**: For the modified Van der Pol system `\dot{x}_1 = x_2`,
  `\dot{x}_2 = -x_1 + 0.5 (1 - x_1^2) x_2 + (1 - x_2^2) u` (Eq. (8)),
  the full-state feedback linearization subsection (Section IV-A) writes `h(x) = x₁`,
  `α(x) = x₁ - 0.5 (1 - x₁²) x₂`, and `β(x) = (1 - x₂²)⁻¹` as the normal-form feedback
  linearizing transformation.
- **Statement note**: Because the input vector field has second component `g₂(x) = 1 - x₂²`, the
  model-based formula `α(x) = -(L_g L_f h(x))⁻¹ L_f² h(x)` also divides `α(x)` by `1 - x₂²`,
  giving `α(x) = (1 - x₂²)⁻¹ (x₁ - 0.5 (1 - x₁²) x₂)` on `{x ∈ ℝ² | x₂² ≠ 1}`. Without the
  `(1 - x₂²)⁻¹` factor, at `x = (1, 2)` and `v = 0` the closed-loop second coordinate velocity is
  `-4 ≠ 0`.
- **Counterexample & adjusted formulation** (`Papers/arxiv_2210_05046/Testbeds.lean`):
  `vanderPol_unscaled_alpha_not_normalForm` proves the nonzero residual at `x = (1, 2)`, and
  `vanderPol_linearizingAlpha_fst` + `vanderPol_normalForm_fst` prove exact normal-form
  linearization with `(1 - x₂²)⁻¹` scaling on `vanderPolDomain`.

### 5. Multi-input Remark 1 output vector and decoupling matrix (`main_2.tex`, lines 835–858)

- **Source statement**: Remark 1 (*Multiple Inputs*) considers a single scalar observable `h` with
  relative degree `rᵢ` with respect to each of the `m` inputs and `∑ᵢ rᵢ = n`, stating that
  `α ∈ ℝ^m` and `β ∈ ℝ^{m × m}` yield `ż = A_c z + B_c v` with block-diagonal `A_c, B_c`.
- **Statement note**: Multi-input decoupling across `m` channels requires an `m`-component vector
  output `h : Fin m → E → ℝ` with vector relative degree `r : Fin m → ℕ` and an invertible
  `m × m` decoupling matrix `D(x)_{i,j} = L_{g_j} L_f^{r_i - 1} h_i(x)`. With a single scalar
  observable `h`, any two channels sharing the same relative degree produce identical rows in
  `D(x)` (making `det D(x) = 0`), and `m ≥ 2` identical output coordinates cannot simultaneously
  follow independent block-diagonal Brunovsky inputs `B_c v`.
- **Counterexamples & adjusted formulation** (`Papers/arxiv_2210_05046/MultiInput.lean`):
  `not_isUnit_mimoDecouplingMatrix_of_const_output` and `remark1_scalar_output_counterexample`
  disprove the single-scalar-output formulation, while `mimoDecouplingMatrix`,
  `mimo_koopman_subspaces_invariant_and_brunovsky`, and `mimo_koopman_witness_fin2` formalize
  the multi-input extension using vector output `h : Fin m → E → ℝ` with invertible decoupling
  matrix `IsUnit (mimoDecouplingMatrix f G_vf r h x)`.

## Source & Attribution

- **Title**: *Data-Driven Feedback Linearization using the Koopman Generator*
- **Author(s)**: Darshan Gadginmath, Vishaal Krishnan, Fabio Pasqualetti
- **Copyright**: Copyright © 2022 Darshan Gadginmath, Vishaal Krishnan, Fabio Pasqualetti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.05046 (`arXiv:2210.05046v2`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Covers all definitions, lemmas, theorems, remarks, algorithmic gradient
  updates, and analytical testbed models in `main_2.tex`
  (`arXiv:2210.05046v2`), together with the general Frobenius integrability theorem for
  vector-field distributions on finite-dimensional real normed spaces in
  `PaperLib/Analysis/ODE/InvolutiveDistribution.lean`.
- **Empirical boundary**: Numerical trajectory rollouts and empirical loss boxplots in Section IV
  (Figures 1–3) report simulation experiments rather than mathematical theorems and are outside
  formalization scope; every analytical equation and relative-degree/linearization claim in
  Section IV (probabilist's Hermite dictionary polynomials, the modified Van der Pol oscillator
  with nonlinear input gain, and the six-dimensional nonlinear testbed) is formalized.
- **Statement notes**: Five statement-level formalization notes (with compiling counterexamples
  and sharp amended theorems) are recorded in `## Formalization Notes`.

## Module Map

All paper declarations reside in `namespace Papers.arxiv_2210_05046` across the concrete leaf
modules under `Papers/arxiv_2210_05046/`:

| Module | Source correspondence (`main_2.tex`) | Key results |
|:--- |:--- |:--- |
| `PaperLib/Analysis/ODE/InvolutiveDistribution.lean` (`PaperLib`) | Textbook prerequisite (Section II-B, Appendix A) | Frobenius theorem (`VectorField.isLocallyIntegrableAt_iff_eventually_isInvolutiveOn`) and transverse separating first integrals on finite-dimensional real normed spaces |
| `Papers/arxiv_2210_05046/Defs.lean` | Sections II–III foundational definitions | `IsInvariantSubspace`, `IsLocallyNilpotentWithIndex`, `cyclicSubspace`, `IsGateauxStableSubspace`, `IsAutonomousFlowOn`, `lieDeriv`, `koopmanGenOn`, `HasKoopmanGeneratorL2`, `HasRelativeDegreeOn`, `brunovskyA`, `brunovskyB`, `ioflCost`, `fullStateFiniteDiffCost`, `singleStepIOFL`, `singleStepFullState` |
| `Papers/arxiv_2210_05046/KoopmanGenerator.lean` | Subsections II-A & II-B, Lemma 2.1, Example 1 | `lieDeriv_ae_eq_of_hasKoopmanGeneratorL2`, `hasKoopmanGeneratorL2_lieDeriv_of_lipschitzOnWith`, `hasDerivAt_stateTransform_eq_brunovsky`, `isControllable_brunovsky`, `isObservable_brunovsky`, `example1_finrank_span_eq_two_iff`, `example1_hasRelativeDegreeOn_two` |
| `Papers/arxiv_2210_05046/KoopmanNilpotency.lean` | Subsection III-A, Theorem 3.1, Appendix A | `lieDeriv_adVecField_antidiag`, `linearIndependent_domRestrict_lieDeriv_iterate`, `isLocallyNilpotentWithIndex_koopmanGenOn_of_hasRelativeDegreeOn`, `isGateauxStableSubspace_closedLoop_bcf_iff`, `exists_nilpotent_koopman_of_involutive`, `involutive_iff_exists_nilpotent_koopman_fullState` |
| `Papers/arxiv_2210_05046/MultiInput.lean` | Subsection III-A, Remark 1 | `mimoBrunovskyA`, `mimoBrunovskyB`, `isControllable_mimoBrunovsky`, `mimo_koopman_subspaces_invariant_and_brunovsky`, `remark1_scalar_output_counterexample`, `mimo_koopman_witness_fin2` |
| `Papers/arxiv_2210_05046/DataDriven.lean` | Subsection III-B.2, Theorem 3.2, Appendix B | `ioflCost_eq_orthProj_add_leastSquares`, `ioflCost_singleStepIOFL_le`, `existsUnique_ioflCost_minimizer_minNorm`, `fullStateDerivCost_singleStepFullState_le`, `existsUnique_fullStateDerivCost_minimizer_minNorm`, `exact_recovery_singleStepIOFL`, `exact_recovery_singleStepFullState` |
| `Papers/arxiv_2210_05046/IterativeAlgorithm.lean` | Subsection III-B.1, Algorithm 1 (KGFL) | `hasFDerivAt_fullStateDerivCost_K`, `hasFDerivAt_fullStateDerivCost_G`, `hasFDerivAt_fullStateDerivCost_J`, `kgflStep`, `kgflIter`, `kgfl_fixedPoint_iff_grad_eq_zero`, `kgflGradGJ_eq_zero_iff_minimizes` |
| `Papers/arxiv_2210_05046/Testbeds.lean` | Section IV (Hermite basis, Eqs. (8)–(9)) | `hermite_eval_eq_rodrigues`, `hermite_zero_to_four`, `vanderPol_hasRelativeDegreeOn_fst`, `vanderPol_normalForm_fst`, `vanderPol_hasRelativeDegreeOn_half_sq`, `sixDimTestbed_hasRelativeDegreeOn` |
