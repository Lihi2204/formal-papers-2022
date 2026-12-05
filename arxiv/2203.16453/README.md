# Formalization of *Numerical convergence and stability analysis for a nonlinear mathematical model of prostate cancer*

Formalization in Lean 4 of the mathematical model, front-fixing transformation, Shen–Legendre spectral collocation discretization, modified BDF2 time scheme, and formal refutations of several main convergence and stability claims in Farzaneh Nasresfahani and M. R. Eslahchi, *Numerical convergence and stability analysis for a nonlinear mathematical model of prostate cancer* (`arXiv:2203.16453`).

## Formalization Notes

The notes below record mathematical discrepancies encountered when formalizing Farzaneh Nasresfahani and M. R. Eslahchi, *Numerical convergence and stability analysis for a nonlinear mathematical model of prostate cancer* (`arXiv:2203.16453`, source file `elsarticle-template.tex`). All counterexamples, refutations, non-vacuity witnesses, and repairs below are verified in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Non-quadratic truncation error in the unextrapolated radius scheme (Eqs. (16)–(17))

- **Source location**: `elsarticle-template.tex:234-242` (Eqs. (16)–(17), `arXiv:2203.16453`).
- **Note**: Equation (16) applies the modified BDF2 formula centered at `t_{n+1}` (`v_n(1)` rather than `v_{n+1}(1)` or its second-order linear extrapolation `2 v_n(1) - v_{n-1}(1)`):
  `R_{n+1} = R_n - (R_{n-1} - R_n)/3 + h* v_n(1) - h* E_R^n`,
  and Eq. (17) claims `‖E_R^n‖_∞ < c₃ h²` (and `max{‖E_p^n‖_∞, ‖E_R^n‖_∞} < c₄ h²`). Because `v_n(1) = R'(t_n)` approximates `R'(t_{n+1})` only to order `O(h)` while the BDF2 difference has truncation error `O(h²)`, `|E_R^n|` is `Θ(h)` whenever `R'' ≠ 0`.
- **Counterexample and formalization**:
  - `Papers.arxiv_2203_16453.abs_rTimeTruncationErr_exactR_ge` proves `h / 40 ≤ |rTimeTruncationErr exactR (exactV 1) t h|` on `[0, 1]` for the smooth solution `(exactP, exactV, exactR)` satisfying `standingHypotheses_nonvacuous`.
  - `Papers.arxiv_2203_16453.not_rTimeTruncationErr_quadratic` proves `¬ ∃ c₃ > 0, ∀ M ≥ 2, ∀ n ∈ [1, M), |E_R^n| < c₃ h²`.
  - **Formalization**: Replacing `v_n(1)` with the linear extrapolation `2 v_n(1) - v_{n-1}(1)` defines `rTimeTruncationErrCorrected`, which satisfies the quadratic bound `Papers.arxiv_2203_16453.abs_rTimeTruncationErrCorrected_le` (`|E_R^{n,\mathrm{corr}}| ≤ (B₂ + B₃ / 3) h²`).

### 2. Incompatible zero-initial-value spectral auxiliary polynomial (Lemma 3.1)

- **Source location**: `elsarticle-template.tex:301-320` (Lemma 3.1, `arXiv:2203.16453`).
- **Note**: Lemma 3.1 requires the auxiliary spectral polynomial `p₁^N(ρ, t)` to satisfy `p₁^N(ρ, 0) = 0` for all `ρ ∈ [-1, 1]` while simultaneously converging in `L²(-1, 1)` to the Gauss–Lobatto interpolant `I_N^{0,0} p(·, 0)`: `lim_{N → ∞} ‖I_N^{0,0} p - p₁^N‖_{w^{0,0}}² = 0`. For any exact solution with initial condition `p₀ ≢ 0`, `‖I_N^{0,0} p(·, 0) - p₁^N(·, 0)‖_{w^{0,0}}` stays bounded away from `0` (and in fact equals `√2` on `exactP ≡ 1`). Additionally, the proof of Lemma 3.1 relies on `E_p^{n,*}` inheriting `O(h²)` from Eq. (17) without extrapolating `v_n(1)` in the radius update Eq. (20).
- **Counterexample and formalization**:
  - `Papers.arxiv_2203_16453.not_exists_lemma1_auxPoly` proves that on `(exactP, exactV, exactR)`, `‖I_N^{0,0} exactP(·, 0) - p₁^N(·, 0)‖_{w^{0,0}}² = 2` for every `N`.
  - `Papers.arxiv_2203_16453.not_lemma1` provides a formal counterexample to the full existential auxiliary polynomial statement of Lemma 3.1 on `(exactP, exactV, exactR)`.

### 3. `O(h² + K(N)^{1/2})` fully discrete convergence (Theorem 3.1)

- **Source location**: `elsarticle-template.tex:387-400` (Theorem 3.1, `arXiv:2203.16453`).
- **Note**: Because the fully discrete radius update Eq. (20) (`R_{n+1}^{ap} = R_n^{ap} - (R_{n-1}^{ap} - R_n^{ap})/3 + h* v_n^{ap}(1)`) uses unextrapolated `v_n^{ap}(1)`, it inherits the `O(h)` local truncation error from Section 1 above. Over `M = T / h` steps on `[0, 1]`, these local errors accumulate into an `Ω(1 / M) = Ω(h)` global error in `|R_M^{ap} - R(T)|`, contradicting the claimed `M₃ e^{M₄ T}(h² + K(N)^{1/2})` bound.
- **Formal refutation & omitted dependents**:
  - `Papers.arxiv_2203_16453.exactDiscreteR_isDiscreteTumorSequence` and `Papers.arxiv_2203_16453.discrete_error_lower_bound` construct a concrete discrete trajectory `exactDiscreteR` satisfying the scheme, CFL small-step condition (`exactDiscreteR_cfl_lt_two`), and `1 / (120 * M) ≤ |exactDiscreteR M M - exactR 1|` for all `M ≥ 2`.
  - `Papers.arxiv_2203_16453.not_convergenceTheorem` extends this via arbitrary small step-1 perturbations (`discrete_perturb_propagation`) to prove that no constants `M₃ > 0`, `M₄ > 0`, and `K(N) → 0` can satisfy the inequality of Theorem 3.1 on `(exactP, exactV, exactR)`, even when `p_1^{ap} = exactP(·, h)`.
  - **Omitted downstream claims**: The `L^\infty` induction-closure bound `|p_{n+1}^{ap}(ρ) - p_{n+1}(ρ)| ≤ p*` (Eq. (36), `elsarticle-template.tex:430-433`) and the convergence conclusion at line `434` (plus the unproved induction framing at `291-299`) depend directly on Theorem 3.1 and Eq. (35) and are not formalized.

### 4. Degree-independent $L^\infty \le M_5 L^2$ inverse inequality (Eq. (35))

- **Source location**: `elsarticle-template.tex:426-429` (Eq. (35), `arXiv:2203.16453`).
- **Note**: Equation (35) asserts a single constant `M₅ > 0` independent of polynomial degree `N` satisfying `|u(ρ)| ≤ M₅ ‖u‖_{w^{0,0}}` across discrete approximations. For homogeneous-Neumann polynomials `u_m(ρ) = (1 - ρ²)^{m+2} ∈ neumannPolySubspace (2m + 2)`, `|u_m(0)| = 1` while `‖u_m‖_{w^{0,0}} → 0` as `m → ∞`.
- **Counterexample and formalization**: `Papers.arxiv_2203_16453.not_generalSobolev` proves `¬ ∃ M₅ > 0, ∀ N, ∀ u ∈ neumannPolySubspace N, ∀ ρ ∈ [-1, 1], |u.eval ρ| ≤ M₅ ‖u‖_{w^{0,0}}`.

### 5. `O(h² + ε* + K(N)^{1/2})` perturbed stability (Theorem 4.1)

- **Source location**: `elsarticle-template.tex:453-462` (Theorem 4.1, `arXiv:2203.16453`).
- **Note**: Setting the source perturbations `ε₁ = ε₂ = 0` (`solvesFrontFixed_iff_solvesPerturbed_zero`) and taking `ε* = h² > 0` reduces the claimed `M₃* e^{M₄* T}(h² + ε* + K(N)^{1/2})` bound to the `O(h² + K(N)^{1/2})` bound already refuted by Theorem 3.1.
- **Counterexample and formalization**: `Papers.arxiv_2203_16453.not_stabilityTheorem`.

### 6. Printed velocity boundary value in Numerical Example 1 (`elsarticle-template.tex:507`)

- **Source location**: `elsarticle-template.tex:499, 507` (`arXiv:2203.16453`).
- **Note**: Example 1 states `v(-1, t) = 0` at line `499` and prints the exact formula `v(ρ, t) = -(exp(ρ + 1) + 1) / ((exp(2) + 1)(t + 1)²)` at line `507` (where `x` denotes `ρ`). At `ρ = -1`, `v(-1, t) = -2 / ((exp(2) + 1)(t + 1)²) < 0`.
- **Formal check**: `Papers.arxiv_2203_16453.example1_bc_check` verifies `∂_ρ p(-1, t) = ∂_ρ p(1, t) = 0` together with `v(-1, t) < 0` (contrast `example2_bc_check`, where `v(-1, t) = 0`).

### 7. Non-vacuity and typographical notes

- **Standing-hypothesis non-vacuity**: `Papers.arxiv_2203_16453.standingHypotheses_nonvacuous` proves that the standing parameter bounds `ProstateBiologicalBounds`, the continuous PDE/elliptic/ODE solution predicate `SolvesFrontFixedTumorProblem` with `C^∞` spatial second derivative, and the CFL-admissible discrete trajectory `IsDiscreteTumorSequence` are jointly inhabited by concrete values (`exactP ≡ 1`, `exactV`, `exactR`, `exactDiscreteR`).
- **Minor typographical slips normalized in definitions**:
  - `elsarticle-template.tex:254, 446`: prints `v_n(0) = 0` / `v(0, t) = 0` (left over from `u(0, t) = 0` before front-fixing) instead of `v(-1, t) = 0` as in lines `174, 227, 499`; the formal definitions use `v (-1) t = 0`.
  - `elsarticle-template.tex:271, 273`: writes `α = β = 1` where the Legendre weight is `α = β = 0` (`w^{0,0}`), and omits the square inside the `L²_w` integrability expression; `SpectralBasis.lean` formalizes the standard weighted `L²` space `weightedInner`/`weightedNormSq`.
  - `elsarticle-template.tex:515`: prints `i = 1, 2, ..., N` for the Shen–Legendre basis `b_i`, omitting `b₀` included in Eq. (21) at line `261`; `SpectralBasis.lean` indexes `0 ≤ i ≤ N` (`span_shenNeumannPoly_eq`).
  - `elsarticle-template.tex:507, 628`: uses `x` in place of `ρ` inside the Example 1 and 2 formulas.

## Source & Attribution

- **Title**: *Numerical convergence and stability analysis for a nonlinear mathematical model of prostate cancer*
- **Author(s)**: Farzaneh Nasresfahani, M. R. Eslahchi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2203.16453 (`arXiv:2203.16453`); arXiv math.NA (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean 4 declarations in `Papers/arxiv_2203_16453/` are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom axioms, and zero megatheorems.

**Important scope note (refuted key results)**: During formalization, five mathematical claims in `elsarticle-template.tex` (`arXiv:2203.16453`) — namely the unextrapolated radius truncation bound (Eq. (17)), Lemma 3.1, Theorem 3.1, the degree-independent Sobolev inverse inequality (Eq. (35)), and Theorem 4.1 — were found to be not valid under the stated hypotheses under the paper's standing assumptions. Accordingly:

- All sound definitions, front-fixing chain-rule and Laplacian identities, Shen–Legendre basis and integration-by-parts identities, semi-discrete parabolic PDE truncation bounds, discrete CFL linear-system bijectivity, empirical convergence-order identity, smooth exact solution witness, and numerical-example boundary checks are proved in full.
- Each affected claim is shown not to hold as stated by a theorem inside `namespace Papers.arxiv_2203_16453` under standard Lean axioms, paired with the joint standing-hypothesis non-vacuity witness `Papers.arxiv_2203_16453.standingHypotheses_nonvacuous` (and, for Eq. (17), the sharp linearly extrapolated adjustment `Papers.arxiv_2203_16453.abs_rTimeTruncationErrCorrected_le`).
- Downstream conclusions strictly relying on the refuted convergence and Sobolev bounds are omitted (with zero conditional `(hLemma : ...) → ...` wrappers).
- Numerical Examples 1–3 (`elsarticle-template.tex:490-746`) also report MATLAB 2018a / `PDEPE` empirical tables and plots (`Table 1`–`Table 7`, `Figure 1`–`Figure 14`); only the mathematical definition (Eq. (45)) and exact boundary checks (`example1_bc_check`, `example2_bc_check`) are formalized.

## Refuted Key Results

- Equation (17) (`elsarticle-template.tex:239`, `arXiv:2203.16453`): claims `‖E_R^n‖_∞ < c₃ h²` and `max{‖E_p^n‖_∞, ‖E_R^n‖_∞} < c₄ h²` for the unextrapolated BDF2 radius update Eq. (16) using `v_n(1)`. Disproved by `Papers.arxiv_2203_16453.not_rTimeTruncationErr_quadratic` (with lower bound `Papers.arxiv_2203_16453.abs_rTimeTruncationErr_exactR_ge` and repaired extrapolated bound `Papers.arxiv_2203_16453.abs_rTimeTruncationErrCorrected_le`). See `## Formalization Notes`.
- Lemma 3.1 (`elsarticle-template.tex:301`, `arXiv:2203.16453`): requires the auxiliary spectral polynomial `p₁^N` to satisfy `p₁^N(ρ, 0) = 0` on `[-1, 1]` while `‖I_N^{0,0} p - p₁^N‖_{w^{0,0}} → 0`, which is impossible whenever `p₀ ≢ 0` (witnessed on the smooth solution `exactP ≡ 1`). Disproved by `Papers.arxiv_2203_16453.not_lemma1` and `Papers.arxiv_2203_16453.not_exists_lemma1_auxPoly`. See `## Formalization Notes`.
- Theorem 3.1 (`elsarticle-template.tex:387`, `arXiv:2203.16453`): claims `max_{k ≤ n+1} ξ_k ≤ M₃ e^{M₄ T}(h² + K(N)^{1/2})` with `K(N) → 0`. Disproved by `Papers.arxiv_2203_16453.not_convergenceTheorem`: because Eq. (20) uses unextrapolated `v_n^{ap}(1)`, every matching discrete trajectory incurs an `Ω(1/M)` global error in `R_M^{ap} - R(T)` (`Papers.arxiv_2203_16453.discrete_error_lower_bound`). See `## Formalization Notes`.
- Inequality (35) (`elsarticle-template.tex:427`, `arXiv:2203.16453`): claims a constant `M₅ > 0` independent of `N` satisfying `|u(ρ)| ≤ M₅ ‖u‖_{w^{0,0}}` for discrete/exact differences. Disproved on `neumannPolySubspace` by `Papers.arxiv_2203_16453.not_generalSobolev` using `u_m(ρ) = (1 - ρ²)^{m+2}`. See `## Formalization Notes`.
- Theorem 4.1 (`elsarticle-template.tex:453`, `arXiv:2203.16453`): claims `max_{k ≤ n+1} ξ_k ≤ M₃* e^{M₄* T}(h² + ε* + K(N)^{1/2})` for perturbations `|ε_i| < ε*`. Disproved by `Papers.arxiv_2203_16453.not_stabilityTheorem` by setting `ε₁ = ε₂ = 0` and `ε* = h² > 0`, reducing to `not_convergenceTheorem`. See `## Formalization Notes`.

Downstream results not formalized (depend on refuted Eq. (17), Lemma 3.1, Theorem 3.1, and Eq. (35)): the unproved induction-closure setup at `elsarticle-template.tex:291-299`, the `L^\infty` induction bound `|p_{n+1}^{ap}(ρ) - p_{n+1}(ρ)| ≤ p*` (Eq. (36), `elsarticle-template.tex:430-433`), and the resulting global convergence conclusion at `elsarticle-template.tex:434`.

## Module Map

All formal declarations live inside `namespace Papers.arxiv_2203_16453`:

- [`Papers/arxiv_2203_16453.lean`](Papers/arxiv_2203_16453/): root import module exporting the six submodules below.
- [`Model.lean`](Papers/arxiv_2203_16453/Model.lean): biological parameter rates and `ProstateBiologicalBounds` (`elsarticle-template.tex:180-193`), front-fixing transform `frontFixRho`/`frontFixR` and chain-rule/Laplacian/Neumann lemmas (`155-162`), `SolvesFrontFixedTumorProblem` and `SolvesPerturbedTumorProblem` (`166-179, 438-451`), and the smooth non-vacuous solution `(exactP, exactV, exactR)` (`exactSolution_solvesFrontFixed`).
- [`SpectralBasis.lean`](Papers/arxiv_2203_16453/SpectralBasis.lean): weighted $L^2(-1, 1)$ inner products and norms (`weightedInner`, `weightedNormSq`, `weightedNorm`, `270-278`), Shen–Legendre Neumann basis `shenNeumannPoly` and `span_shenNeumannPoly_eq` (`260-265, 513-516`), projection and Gauss–Lobatto compatibility bridges (`weightedInner_legendreProjIcc_eq`, `gaussLobattoInterp_legendreProjIcc` on `Approximation.legendreProjIcc` and `Quadrature.gaussLobattoInterp`, `280-289`), and integration-by-parts energy identities (`331-345`).
- [`TimeDiscretization.lean`](Papers/arxiv_2203_16453/TimeDiscretization.lean): uniform temporal mesh, modified BDF2 formula `bdf2TimeApprox` and equivalence with `bdf2Derivative` and `vBDF2Diff` (`194-208, 229`), semi-discrete parabolic residual bound `abs_pdeSemiDiscreteErr_le` (`217-233`), refutation `not_rTimeTruncationErr_quadratic` (`234-242`), and linearly extrapolated quadratic repair `abs_rTimeTruncationErrCorrected_le`.
- [`DiscreteScheme.lean`](Papers/arxiv_2203_16453/DiscreteScheme.lean): fully discrete Legendre-collocation operator `discreteEllipticOp` / `discreteEllipticLM`, CFL small-step bijectivity `discreteEllipticLM_bijective_of_small_step`, `existsUnique_isDiscretePStep_of_small_step`, `gStarRhs_eq_gaussLobattoInterp`, boundary velocity recovery `discreteV1_eq_of_elliptic`, `IsDiscreteTumorSequence` (`243-289`), and convergence-order formulas `ConvergesWithOrder` and `empiricalOrderRatio_pow` (`519-526`).
- [`DiscreteTrajectory.lean`](Papers/arxiv_2203_16453/DiscreteTrajectory.lean): refutation of Lemma 3.1 (`not_exists_lemma1_auxPoly`, `not_lemma1`, `301-320`), canonical exact-start discrete trajectory `exactDiscreteR`, `exactDiscreteR_isDiscreteTumorSequence`, CFL-admissibility `exactDiscreteR_cfl_lt_two`, and linear global error lower bound `discrete_error_lower_bound`.
- [`ConvergenceRefutation.lean`](Papers/arxiv_2203_16453/ConvergenceRefutation.lean): stability of step-1 perturbations, refutations `not_convergenceTheorem` (`387-400`), `not_stabilityTheorem` (`453-462`), and `not_generalSobolev` (`426-429`), joint non-vacuity `standingHypotheses_nonvacuous`, and Numerical Examples 1–2 boundary checks (`example1_bc_check`, `example2_bc_check`, `490-508, 626-629`).

Supporting orthogonal-polynomial, Legendre-projection, Gauss–Lobatto–Legendre interpolation, and variable-step BDF2 machinery are imported directly from `PaperLib` and `Mathlib`.
