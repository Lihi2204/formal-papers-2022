# Formalization of `arXiv:2206.11323v2`: Variational Stabilization for the Helmholtz Cauchy Problem

## Source & Attribution

- **Title**: *Analysis and simulation of a variational stabilization for the Helmholtz equation with noisy Cauchy data*
- **Author(s)**: Vo Anh Khoa, Nguyen Dat Thuc, Ajith Gunaratne
- **Copyright**: Copyright © 2022 Vo Anh Khoa, Nguyen Dat Thuc, Ajith Gunaratne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.11323 (`arXiv:2206.11323v2`); DOI: https://doi.org/10.1007/s10543-023-00978-8
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization targets the bundled source `elsarticle-template.tex`
(`arXiv:2206.11323v2`, 1156 compiled lines, 1 Definition and 7 Theorems) entirely under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems. All
Sobolev spaces (`H¹(0, 1)`, `H¹₀(0, 1)`, `H²(0, 1)`, `(H¹(0, 1))'`) and Hilbert bases are built
directly on canonical `Mathlib` and `TauCeti` carriers inside `namespace Papers.arxiv_2206_11323`.

The formalization establishes every sound definition and result in `arXiv:2206.11323v2`:
- Sections 1–2: the Helmholtz Cauchy problem (3)–(5), classical `C²` 2D realizability, the `U + V`
  split, Theorem 1, Theorem 2, the perturbation and stabilized operators `Q = Q₁ + Q₂` and
  `P = Q + 2 ∂²_{yy} + 2 k²`, the exact energy bound (24)
  `‖P u‖² ≤ 4 (log γ)² ‖u_y‖²` (`elsarticle-template.tex:326`), and guarded/sharp versions of
  estimate (22).
- Section 3: Definition 1 and Theorem 3 (repaired for `u₀^ε ∈ H¹₀(0, 1)`), together with the three
  unconditional Lipschitz stability estimates for the regularized weak solution
  (`elsarticle-template.tex:686-690`).
- Section 4: existence, uniqueness, and strong convergence in `ϒ_{x̄} = C([0, x̄]; L²(0, 1))` of
  the iterative linearization scheme of Section 4 (Theorem 7,
  `elsarticle-template.tex:808-814`), along with a counterexample demonstrating that `(x̄, η)`
  cannot both be chosen independently of `σ ≥ 1`.

Because **Theorems 4, 5, and 6** are mathematically false under all standing and local hypotheses
of the paper (due to exponential growth of low-frequency `A₃` modes in the regularized system (20)
masked by the false comparison (23)), this formalization formally **refutes** all claimed
inequalities of Theorems 4–6 under standard Lean axioms, verifies joint non-vacuity of all standing
and local hypotheses, and **omits** the strictly dependent uniform-in-`k` interior error estimate
(63) (`elsarticle-template.tex:706-708`). Section 5 (`elsarticle-template.tex:893-1147`) presents
finite-difference numerical experiments (Figures 1–4) with no formal theorems.

## Refuted Key Results

- **Theorem 4 (estimates (49)–(51), `elsarticle-template.tex:582-590`, `arXiv:2206.11323v2`)**:
  disproved under all standing and local hypotheses by
  `Papers.arxiv_2206_11323.not_theorem_4_mainest1`,
  `Papers.arxiv_2206_11323.not_theorem_4_mainest2`, and
  `Papers.arxiv_2206_11323.not_theorem_4_mainest3` (and shown irreparable for every prefactor
  function `C(ρ, k, M)` by `Papers.arxiv_2206_11323.not_theorem_4_arbitrary_prefactor`), with
  joint non-vacuity of all standing and local hypotheses verified by
  `Papers.arxiv_2206_11323.standing_hypotheses_inhabited`.
- **Theorem 5 (estimates (60)–(62), `elsarticle-template.tex:695-703`, `arXiv:2206.11323v2`)**:
  disproved under all standing and local hypotheses (including `γ = ε^{-α}`, `α ∈ (0, 1]`, and
  `ε ≤ e^{-k/α}`) by `Papers.arxiv_2206_11323.not_theorem_5_interior_convergence`,
  `Papers.arxiv_2206_11323.not_theorem_5_nextest2`, and
  `Papers.arxiv_2206_11323.not_theorem_5_nextest3`. Downstream results not formalized (depend on
  refuted Theorems 4–5): the uniform-in-`k` interior error estimate (63)
  (`elsarticle-template.tex:706-708`).
- **Theorem 6 (the two boundary convergence estimates, `elsarticle-template.tex:711-721`, `arXiv:2206.11323v2`)**:
  disproved under all standing and local hypotheses by
  `Papers.arxiv_2206_11323.not_theorem_6_boundary_convergence` and
  `Papers.arxiv_2206_11323.not_theorem_6_lograte2`.

## Module Structure

- `Papers/arxiv_2206_11323.lean` — root umbrella exporting all modules of `Papers.arxiv_2206_11323`.
- `Papers/arxiv_2206_11323/UnitIntervalBasis.lean` — `L²(0, 1)` carrier (`UnitIntervalL2`),
  Dirichlet sine eigenvalues `μ_j = ((j + 1) π)²`, orthonormal Hilbert basis `dirichletSineBasis`,
  and Parseval/Plancherel identities.
- `Papers/arxiv_2206_11323/Defs.lean` — canonical Sobolev carriers (`H1Unit`, `H01Unit`, `H2Unit`,
  `H1UnitDual`), Fourier index sets (`setA1`, `setA2`, `setA3`, `setB`, `finsetA3`,
  `finsetNotBUnionA3`), operators (`operatorQ1`, `operatorQ2`, `operatorQ`, `operatorP`),
  Cauchy/weak-solution predicates (`IsHelmholtzCauchySol`, `IsAuxiliaryU`, `IsAuxiliaryV`,
  `IsClassical2DHelmholtzSol`, `IsWeakSolution`), and `NoiseCondition`.
- `Papers/arxiv_2206_11323/FourierBasis.lean` — Dirichlet cosine system, counterexample to
  completeness of `{φ_j' / √μ_j}_{j ≥ 1}` (`not_orthogonal_span_eq_bot_dirichletCosineL2`),
  Parseval gradient identity (9) on `H¹₀(0, 1)` (`norm_h01Grad_sq_eq_tsum`),
  second-order Parseval identity on `H² ∩ H¹₀` (`norm_h2SecondDeriv_sq_eq_tsum`), and smooth
  Sobolev eigenmodes.
- `Papers/arxiv_2206_11323/CauchyProblem.lean` — `U + V` split (`helmholtz_add_of_split`),
  resonant counterexample to unconditional well-posedness of auxiliary problem (6)
  (`exists_nontrivial_homogeneous_auxiliaryU`), modal ODE (8) (`ode_fourier_coeff`), Theorem 1
  (`fourier_coeff_eq_cosh_of_mem_A1`, `fourier_coeff_ux_eq_sinh_of_mem_A1`,
  `fourier_coeff_eq_of_mem_A2`, `fourier_coeff_eq_cos_of_mem_A3`, `unique_helmholtzCauchySol`),
  Theorem 2 (`fourier_coeff_relation`), and classical 2D `C²` realization
  (`IsClassical2DHelmholtzSol.toIsHelmholtzCauchySol`).
- `Papers/arxiv_2206_11323/Operators.lean` — spectral summability and action of `Q₁, Q₂, Q, P`,
  exact operator identity `P = Q + 2 ∂²_{yy} + 2 k²` on `H² ∩ H¹₀`
  (`operatorP_eq_Q_add_two_secondDeriv_add_two_k_sq`), guarded bounds for (22)
  (`sum_operatorQ1_sq_finset_le`, `ofReal_norm_operatorQ1_sq_le`, `norm_operatorQ1_sq_le`),
  exact energy bound (24) (`norm_operatorP_sq_le`, `norm_operatorP_le_two_log_mul_grad`),
  and boundedness, symmetry, and negative semi-definiteness of `P` and `Q₂`.
- `Papers/arxiv_2206_11323/WeakSolutionUniqueness.lean` — refutation of literal `u₀^ε ∈ H¹(0, 1)`
  (`not_exists_weakSolution_of_const_one`), Fourier ODE (`weakSolution_fourier_ode`), uniqueness
  (`weakSolution_unique`), and explicit `A₃` mode weak solutions (`isWeakSolution_singleMode_A3`).
- `Papers/arxiv_2206_11323/WeakSolution.lean` — existence and unique existence for Theorem 3 under
  `u₀^ε ∈ H¹₀(0, 1)` via Fourier spectral convergence (`exists_weakSolution`,
  `existsUnique_weakSolution`).
- `Papers/arxiv_2206_11323/Section2Repairs.lean` — refutation and sharp `γ^{-2(1-x)}` repair of
  `L315-318` (`not_sup_exp_relation_bound`, `norm_operatorQ1_sq_le_sharp`), refutation of
  comparison (23) (`not_norm_operatorQ2_sq_le_norm_operatorQ1_sq`), and unconditional Section 3
  Lipschitz stability of `u^ε` in `L²`, `∂_y`, and `∂_x` (`weakSolution_lipschitz_l2`,
  `weakSolution_lipschitz_l2_v2`, `weakSolution_lipschitz_grad_y`, `weakSolution_lipschitz_deriv_x`).
- `Papers/arxiv_2206_11323/ErrorRefutation.lean` — classical 2D `C²` realizability
  (`singleModeA3_classical2D`), joint non-vacuity (`standing_hypotheses_inhabited`), and
  standard-Lean-axioms refutations of Theorems 4, 5, and 6 (`not_theorem_4_mainest1`,
  `not_theorem_4_mainest2`, `not_theorem_4_mainest3`, `not_theorem_4_arbitrary_prefactor`,
  `not_theorem_5_interior_convergence`, `not_theorem_5_nextest2`, `not_theorem_5_nextest3`,
  `not_theorem_6_boundary_convergence`, `not_theorem_6_lograte2`).
- `Papers/arxiv_2206_11323/IterativeDefs.lean` — Section 4 space `UpsilonSpace xbar`, restriction
  and observation maps (`restrictUpsilon`, `h01ValCont`, `h01GradCont`, `operatorPCont`),
  `iterBeta`, and weak-solution predicates `IsIterativeStep` and `IsIterativeSequence` for
  the Section 4 iterative linearization scheme.
- `Papers/arxiv_2206_11323/IterativeModes.lean` — Duhamel trigonometric integral operators and
  recursive modal functions (`iterModeVal`, `iterModeDeriv`, `iterModeSecondDeriv`) with
  derivative identities and uniform modal bounds.
- `Papers/arxiv_2206_11323/IterativeExistence.lean` — spectral partial-sum convergence in
  `C([0, 1]; H¹₀(0, 1))`, `C([0, 1]; L²(0, 1))`, and `L²(0, 1; (H¹(0, 1))')`, establishing global
  existence of the iterative linearization sequence (`exists_iterativeSequence`).
- `Papers/arxiv_2206_11323/IterativeDuhamel.lean` — modal Fourier ODE, Duhamel integral
  representation, uniqueness of iterative steps and sequences (`iterativeStep_fourier_ode`,
  `iterativeStep_fourier_duhamel`, `iterativeStep_unique`, `iterativeSequence_unique`), weak
  solution fixed-point compatibility, and `UpsilonSpace xbar` contraction bounds.
- `Papers/arxiv_2206_11323/IterativeScheme.lean` — Theorem 7 strong convergence and geometric error
  estimates (`convergence_of_linearization`, `convergence_of_linearization_eps`), and proof that
  `x̄` and `η` cannot be chosen uniformly in `σ ≥ 1` (`not_theorem_7_uniform_in_sigma`).

## Source-to-Lean Correspondence

| Source item (`elsarticle-template.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Equations (3)–(5) (L122–132) | `IsHelmholtzCauchySol`, `IsClassical2DHelmholtzSol`, `IsClassical2DHelmholtzSol.toIsHelmholtzCauchySol` | Cauchy problem + classical `C²` bridge |
| Auxiliary systems (6)–(7) (L135–150) | `IsAuxiliaryU`, `IsAuxiliaryV`, `helmholtz_add_of_split`, `exists_nontrivial_homogeneous_auxiliaryU` | Resonant non-uniqueness of (6) at `k = √5 π / 2` |
| Modal ODE (8) (L203–209) | `ode_fourier_coeff` | Modal second-order ODE |
| Cosine system & (9) (L215–218) | `not_orthogonal_span_eq_bot_dirichletCosineL2`, `hasSum_norm_h01Grad_sq`, `norm_h01Grad_sq_eq_tsum` | Incomplete on `L²`; (9) proved on `H¹₀(0, 1)` |
| Theorem 1 (eq. (10), L220–228) | `fourier_coeff_eq_cosh_of_mem_A1`, `fourier_coeff_ux_eq_sinh_of_mem_A1`, `fourier_coeff_eq_of_mem_A2`, `fourier_coeff_eq_cos_of_mem_A3`, `unique_helmholtzCauchySol` | Modal formulas across `A₁, A₂, A₃` + uniqueness |
| Theorem 2 (eq. (15), L262–267) | `fourier_coeff_relation` | Exponential modal identity on `A₁` |
| Noise condition (17) (L277–279) | `NoiseCondition` | `‖u₀^ε - u₀‖_{H¹} ≤ ε` |
| Equation (21), `P = Q + 2 ∂²_{yy} + 2 k²` (L285–307) | `operatorQ1`, `operatorQ2`, `operatorQ`, `operatorP`, `operatorP_eq_Q_add_two_secondDeriv_add_two_k_sq` | Exact operator identity on `H² ∩ H¹₀` |
| Estimate (22) & `L315–318` (L311–318) | `sum_operatorQ1_sq_finset_le`, `ofReal_norm_operatorQ1_sq_le`, `norm_operatorQ1_sq_le`, `not_sup_exp_relation_bound`, `norm_operatorQ1_sq_le_sharp` | Guarded (22), `x = 1` disproof, sharp `γ^{-2(1-x)}` repair |
| Comparison (23) (L319–323) | `not_norm_operatorQ2_sq_le_norm_operatorQ1_sq`, `norm_operatorQ2_apply_le` | Disproved on `A₃` modes; `‖Q₂ v‖ ≤ 2 k² ‖v‖` proved |
| Estimate (24) (L325–327) | `norm_operatorP_sq_le`, `norm_operatorP_le_two_log_mul_grad`, `norm_operatorP_apply_le`, `norm_operatorP_le` | Exact v2 bound `‖P u‖² ≤ 4 (log γ)² ‖u_y‖²` proved verbatim |
| Definition 1 (eq. (25), L337–347) | `IsWeakSolution`, `not_exists_weakSolution_of_const_one`, `weakSolution_fourier_ode` | Literal `H¹` initial datum disproved; `H¹₀` repaired |
| Theorem 3 (L349–351) | `weakSolution_unique`, `exists_weakSolution`, `existsUnique_weakSolution` | Existence & uniqueness for `u₀^ε ∈ H¹₀(0, 1)` |
| Theorem 4 (eqs. (49)–(51), L582–590) | `standing_hypotheses_inhabited`, `not_theorem_4_mainest1`, `not_theorem_4_mainest2`, `not_theorem_4_mainest3`, `not_theorem_4_arbitrary_prefactor` | All three bounds (49)–(51) refuted |
| Lipschitz stability (L686–690) | `weakSolution_lipschitz_l2`, `weakSolution_lipschitz_l2_v2`, `weakSolution_lipschitz_grad_y`, `weakSolution_lipschitz_deriv_x` | Unconditional `L²`, `∂_y`, and `∂_x` Lipschitz stability |
| Theorem 5 (eqs. (60)–(62), L695–703) | `not_theorem_5_interior_convergence`, `not_theorem_5_nextest2`, `not_theorem_5_nextest3` | All three bounds (60)–(62) refuted (eq. (63) omitted) |
| Theorem 6 (L711–721) | `not_theorem_6_boundary_convergence`, `not_theorem_6_lograte2` | Both boundary convergence rates refuted |
| Section 4 iterative scheme & Theorem 7 (L796–814) | `UpsilonSpace`, `IsIterativeStep`, `IsIterativeSequence`, `exists_iterativeSequence`, `iterativeSequence_unique`, `convergence_of_linearization`, `convergence_of_linearization_eps`, `not_theorem_7_uniform_in_sigma` | Existence, uniqueness, strong convergence, and `σ`-dependence of `(x̄, η)` |

## Formalization Notes

This section records mathematical discrepancies identified in the compiled LaTeX source
`elsarticle-template.tex` (`arXiv:2206.11323v2`; published version
DOI `10.1007/s10543-023-00978-8`), together with the formal counterexamples, repairs, and scope
boundaries established under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`Papers.arxiv_2206_11323`.

### Refuted Key Results (Not Repairable)

#### 1. Theorems 4, 5, and 6 (`elsarticle-template.tex:582-590, 695-703, 711-721`)

* **Source claims**:
  * **Theorem 4** (`L582-590`): under `log γ ≥ k`, any `ρ > k`, unique Cauchy solution
    `u ∈ C([0, 1]; H²(0, 1)) ∩ C¹([0, 1]; H¹(0, 1))` bounded by `M > 0`, noisy datum
    `‖u₀^ε - u₀‖_{H¹} ≤ ε`, and unique stabilized weak solution `u^ε`, the paper claims the three
    mixed `L²`–`H¹` error estimates (49)–(51) with right-hand sides proportional to
    `(ε² + γ⁻²) γ^{2x} e^{2ρx}`.
  * **Theorem 5** (`L695-703`): specializing Theorem 4 to `γ = ε^{-α}` with `α ∈ (0, 1]` and
    `ε ≤ e^{-k/α}`, the paper claims interior Hölder convergence estimates (60)–(62) tending to `0`
    as `ε → 0` for `x ∈ (0, 1)`.
  * **Theorem 6** (`L711-721`): building on Theorems 4–5 and the uniform-in-`k` estimate (63), the
    paper claims existence of `x_ε ∈ (0, 1)` with `x_ε → 0` satisfying the two boundary logarithmic
    convergence rates for `‖u^ε(1 - x_ε, ·) - u(1, ·)‖`.
* **Mathematical discrepancy**: On low-frequency modes `j ∈ A₃` (where `μ_{j+1} = (j + 1)² π² < k²`
  and `λ_{j,k} = μ_{j+1} - k² < 0`), the true Cauchy mode oscillates as
  `cos(√(-λ_{j,k}) x) φ_j`, whereas the stabilized operator `P` vanishes on `A₃` so the weak
  solution satisfies `u^ε_{xx} + λ_{j,k} u^ε = 0`, i.e., `u^ε_{xx} = (-λ_{j,k}) u^ε`, and grows
  hyperbolically as `cosh(√(-λ_{j,k}) x) φ_j` completely independently of `γ` and `ε`. Even with
  exact noiseless data (`u₀^ε = u₀`) and arbitrarily small `ε → 0` (so `γ = ε^{-α} → ∞`), the
  discrepancy between `u^ε` and `u` remains strictly bounded below by a positive constant
  independent of `γ` and `ε` at interior points `x = 1/2` (for `L²`, `∂_y`, and `∂_x` norms) and
  at `1 - x_ε` near `x = 1`, while the claimed right-hand sides of (49)–(51), (60)–(62), and the
  two boundary estimates of Theorem 6 converge to `0`.
  In the proof of Theorem 4 (`elsarticle-template.tex:617-622`), this discrepancy enters via the
  false comparison (23) (`L319-323`) and the `x`-independent `Q₁` step (`L315-318`).
* **Formal verification (standard Lean axioms only)**:
  * `Papers.arxiv_2206_11323.standing_hypotheses_inhabited`: non-vacuity witness showing that
    every standing and local hypothesis of Theorems 4 and 5 (parameter conditions,
    `C([0, 1]; H²) ∩ C¹([0, 1]; H¹)` unique Cauchy solution with `M`-bounded norm, `NoiseCondition`
    with `u₀^ε ∈ H¹₀(0, 1)`, and unique weak solution) is jointly satisfiable, backed by `C²` 2D
    classical realizability (`Papers.arxiv_2206_11323.singleModeA3_classical2D`).
  * `Papers.arxiv_2206_11323.not_theorem_4_mainest1`,
    `Papers.arxiv_2206_11323.not_theorem_4_mainest2`,
    `Papers.arxiv_2206_11323.not_theorem_4_mainest3`: disproofs of (49)–(51)
    at `k = 4`, `ρ = 5`, `M = 20`, mode `j = 0 ∈ A₃`, amplitude `1/4`, `u₀^ε = u₀`, `x = 1/2`, and
    large `γ = e^N`, `ε = e^{-N}`.
  * `Papers.arxiv_2206_11323.not_theorem_4_arbitrary_prefactor`: proves irreparability of
    Theorem 4 for every prefactor function `C : ℝ → ℝ → ℝ → ℝ` depending arbitrarily on `ρ`, `k`,
    and `M`.
  * `Papers.arxiv_2206_11323.not_theorem_5_interior_convergence`,
    `Papers.arxiv_2206_11323.not_theorem_5_nextest2`,
    `Papers.arxiv_2206_11323.not_theorem_5_nextest3`: disproofs of (60)–(62)
    of Theorem 5 under `α = 1`, `γ = ε^{-1}`, `ε = e^{-N} ≤ e^{-k/α}`.
  * `Papers.arxiv_2206_11323.not_theorem_6_boundary_convergence`,
    `Papers.arxiv_2206_11323.not_theorem_6_lograte2`: disproofs of both boundary logarithmic
    convergence estimates of Theorem 6 under all standing and local hypotheses.
* **Downstream results not formalized**:
  * The uniform-in-`k` interior error estimate (63) (`elsarticle-template.tex:706-708`),
    which depends directly on refuted Theorem 5.
  * *(Note: the Section 3 Lipschitz stability estimates for `u^ε - v^ε` at
    `elsarticle-template.tex:686-690` do not involve `Q` or the Cauchy solution `u`, and are proved
    unconditionally in `weakSolution_lipschitz_l2`, `weakSolution_lipschitz_l2_v2`,
    `weakSolution_lipschitz_grad_y`, and `weakSolution_lipschitz_deriv_x`.)*

### Repaired Local Discrepancies

#### 2. Well-Posedness of Auxiliary Problem (6) (`elsarticle-template.tex:150`)

* **Source claim**: Citing Lemma 1 of N. H. Tuan, V. A. Khoa, M. N. Minh, T. Tran, *Reconstruction
  of the electric field of the Helmholtz equation in three dimensions*, J. Comput. Appl. Math. 309
  (2017), 56–78, the text asserts unconditionally that auxiliary problem (6) is well-posed in
  `H²(Ω)` for `u₁ ∈ L²(0, 1)`.
* **Discrepancy**: Without excluding resonant wavenumbers `k` satisfying `k² = μ_{j+1} + ((m + 1/2)π)²`,
  the homogeneous problem (6) (`u₁ = 0`) admits nontrivial eigenmodes.
* **Formal counterexample**: `Papers.arxiv_2206_11323.exists_nontrivial_homogeneous_auxiliaryU`
  exhibits `k = √5 π / 2 > 0` and `U(x, y) = sin((π / 2)(1 - x)) φ₁(y) ≠ 0` satisfying
  `IsAuxiliaryU k 0 U Ux`. The superposition reduction `u = U + V` holds whenever solutions to
  (6) and (7) exist (`Papers.arxiv_2206_11323.helmholtz_add_of_split`).

#### 3. Orthonormal Basis Claim for Cosine Derivatives (`elsarticle-template.tex:215`) and Eigenvalue Indexing (`elsarticle-template.tex:201`)

* **Source claim**: Line 215 states that `{φ_j' / √μ_j}_{j ∈ ℕ*}` is an orthonormal basis of
  `L²(0, 1)`, and line 201 prints `0 ≤ μ₀ < μ₁ < ...` before defining `φ_j(y) = √2 sin(j π y)`
  and `μ_j = j² π²` for `j ∈ ℕ*`.
* **Discrepancy & repair**: While `{√2 cos(j π y)}_{j ≥ 1}` is orthonormal
  (`Papers.arxiv_2206_11323.orthonormal_dirichletCosineL2`), it omits the constant mode `1` and is
  therefore incomplete in `L²(0, 1)`
  (`Papers.arxiv_2206_11323.not_orthogonal_span_eq_bot_dirichletCosineL2`). Nevertheless, for
  `u ∈ H¹₀(0, 1)`, `∫₀¹ u_y dy = u(1) - u(0) = 0` kills the `0`-th cosine coefficient, so the
  gradient Parseval identity (9) holds verbatim on `H¹₀(0, 1)`
  (`Papers.arxiv_2206_11323.hasSum_norm_h01Grad_sq`,
  `Papers.arxiv_2206_11323.norm_h01Grad_sq_eq_tsum`).

#### 4. High-Frequency Estimate (22) and `sup_{x ∈ [0, 1]}` Step (`elsarticle-template.tex:311-318`)

* **Source claim**: Estimate (22) (`L311`) sums `λ_{j,k}² e^{2√λ_{j,k}} |⟨u(x,·), φ_j⟩|²` over
  `j ∈ B`, and `L315-318` bounds `sup_{x ∈ [0, 1]} ∑_{j ∈ B} λ_{j,k}² e^{2√λ_{j,k}} |⟨u(x,·), φ_j⟩|²`
  using Theorem 2 (identity (15)), dropping the `(1 - x)` factor in the exponent.
* **Discrepancy & repair**:
  * For general `u ∈ H²(0, 1) ∩ H¹₀(0, 1)`, the exponentially weighted infinite sum at `L311` need
    not converge in `ℝ`; we formalize (22) unconditionally via finite sums
    (`sum_operatorQ1_sq_finset_le`), `ℝ≥0∞` sums (`ofReal_norm_operatorQ1_sq_le`), and a
    summability-guarded `ℝ` inequality (`norm_operatorQ1_sq_le`).
  * Dropping `(1 - x)` inside `sup_{x ∈ [0, 1]}` at `L315-318` makes both `L315-318` and the
    resulting `4 γ⁻²` bound on `‖Q₁ u(1)‖²` false at `x = 1`, refuted at `k = 1`, `γ = exp 4`,
    `j = 1`, `x = 1` in `Papers.arxiv_2206_11323.not_sup_exp_relation_bound`. Retaining `(1 - x)`
    under `u_x(1) ∈ H¹₀(0, 1)` yields the sharp `x`-dependent bound
    `‖Q₁ u(x)‖² ≤ 4 γ^{-2(1-x)} (2 ‖u(1)‖²_{H²} + 2 ‖u_x(1)‖²_{H¹})` in
    `Papers.arxiv_2206_11323.norm_operatorQ1_sq_le_sharp`.

#### 5. Low-Frequency Comparison (23) (`elsarticle-template.tex:319-323`)

* **Source claim**: Under `log γ ≥ k`, comparison (23) claims `‖Q₂ u(x, ·)‖² ≤ ‖Q₁ u(x, ·)‖²` by
  comparing `λ_{i,k} ≥ |λ_{j,k}|` for `i ∈ B` and `j ∈ A₃`.
* **Discrepancy**: Because `A₃` and `B` are disjoint index sets, dominance of eigenvalues on `B`
  over those on `A₃` does not compare the Fourier energies over `A₃` and `B`. Any solution
  supported purely in `A₃` has `Q₁ u = 0` and `Q₂ u ≠ 0`, refuted at `k = 4`, `γ = exp 4`,
  `j = 0 ∈ A₃`, `x = 0` in `Papers.arxiv_2206_11323.not_norm_operatorQ2_sq_le_norm_operatorQ1_sq`.
  The standalone `L²` operator bound `‖Q₂ v‖ ≤ 2 k² ‖v‖` holds in
  `Papers.arxiv_2206_11323.norm_operatorQ2_apply_le`.

#### 6. Initial-Data Space in Definition 1 and Theorem 3 (`elsarticle-template.tex:345, 349-351`)

* **Source claim**: Definition 1 requires `u^ε ∈ C([0, 1]; H¹₀(0, 1))` while
  writing `u^ε(0) = u₀^ε ∈ H¹(0, 1)` at `L345`.
* **Discrepancy & repair**: Because `u^ε(0) ∈ H¹₀(0, 1)`, no weak solution can exist for initial
  data `u₀^ε ∈ H¹(0, 1) \ H¹₀(0, 1)` (`Papers.arxiv_2206_11323.not_exists_weakSolution_of_const_one`,
  witnessed by `constOneH1`). Restricting `u₀^ε ∈ H¹₀(0, 1)` (`h01InclL u0ε`) repairs both
  Definition 1 and Theorem 3 (`Papers.arxiv_2206_11323.exists_weakSolution`,
  `Papers.arxiv_2206_11323.weakSolution_unique`,
  `Papers.arxiv_2206_11323.existsUnique_weakSolution`).

#### 7. Quantifier Order in Theorem 7 (`elsarticle-template.tex:808-814, 862-864`)

* **Source claim**: The statement of Theorem 7 (`L809-813`) writes "there exists a sufficiently
  small `η_ε ∈ (0, 1)` such that for `σ ≥ 1`, ...", placing `∃ η_ε` before `∀ σ ≥ 1`, whereas the
  proof (`L862-864`) chooses `x̄` and `η_γ² = 4 x̄ e^{x̄} γ^{2 σ x̄} log γ < 1` depending on `σ`.
* **Discrepancy & repair**: Fixing `x̄ ∈ (0, 1]` and `η ∈ (0, 1)` independently of `σ ≥ 1` makes the
  first inequality of Theorem 7 fail at `q = 1` as `σ → ∞` whenever `u^{ε, 1} ≠ u^ε` on `[0, x̄]`,
  verified at `k = 1`, `γ = e`, `u₀^ε = φ₀` in
  `Papers.arxiv_2206_11323.not_theorem_7_uniform_in_sigma`. Allowing `(x̄, η)` to depend on `σ`
  (as in the proof) restores all strong convergence claims and geometric error bounds of Theorem 7
  (`Papers.arxiv_2206_11323.convergence_of_linearization`,
  `Papers.arxiv_2206_11323.convergence_of_linearization_eps`), together with global existence
  (`Papers.arxiv_2206_11323.exists_iterativeSequence`) and uniqueness
  (`Papers.arxiv_2206_11323.iterativeSequence_unique`) for every `u₀^ε ∈ H¹₀(0, 1)`.
