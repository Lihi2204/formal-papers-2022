# Parallel Type Decomposition Scheme for Quasi-Linear Abstract Hyperbolic Equation (`arXiv:2202.12381v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Source Statement Notes and Discrepancies (`arXiv:2202.12381v1`)

The following discrepancies were identified while formalizing compiled source file
`DRT-Preprint.tex` (`arXiv:2202.12381v1`,
*Parallel Type Decomposition Scheme for Quasi-Linear Abstract Hyperbolic Equation*, N. Dikhaminjia,
J. Rogava, and M. Tsiklauri, 2022) in Lean 4. Every item below is a localized statement or
intermediate-step discrepancy: the main theorems of the paper (**Remark 2.1**, **Theorem 3.1**,
**Result 2.2**, **Theorem 6.1**, and **Result 2**) hold verbatim as formalized in
`Papers/arxiv_2202_12381/`.

Each discrepancy is accompanied by a formal counterexample theorem proved strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and a verified amended formulation.

---

### 1. Inverse-Weight Misprint in Remark 4.4, Formula `(4.3)`

- **Source location**: `DRT-Preprint.tex:445–470`, Remark 4.4, equation `(4.3)`
  (`arXiv:2202.12381v1`).
- **Literal source statement**:
  $$S - L = \tau^2 \sum_{j=1}^m \eta_j^{-1} (I - S_j)(\eta_j^{-1} A_j A^{-1} - I) A L.$$
- **Note**: In the derivation at `DRT-Preprint.tex:457–469`, each summand carries
  `η_j S_j A - A_j S_j = (S_j - I)(\eta_j A - A_j) + (\eta_j A - A_j)` and `∑_{j=1}^m (\eta_j A -
  A_j) = 0`, which equals `τ² ∑_{j=1}^m (I - S_j)(A_j A^{-1} - \eta_j I) A L = τ² ∑_{j=1}^m \eta_j
  (I - S_j)(\eta_j^{-1} A_j A^{-1} - I) A L`. Thus the outer weight factor in `(4.3)` should be
  `\eta_j` rather than `\eta_j^{-1}`. (Downstream Lemma 4.5 `(4.5)` at `DRT-Preprint.tex:578–584`
  nevertheless remains true because `0 < \eta_j < 1` implies `\eta_j \le \eta_j^{-1}`, so the
  constant `c_1` with factor `\eta_j^{-3/2}` is an upper bound.)
- **Formal counterexample**: `Papers.arxiv_2202_12381.not_literal_remark_four_four` in
  `Papers/arxiv_2202_12381/ResolventBounds.lean`, constructed on `ℓ²(ℕ, ℝ)` with unbounded
  self-adjoint diagonal splitting `m = 2`, `d₁(n) = n + 1`, `d₂(n) = 2(n + 1)`, `d = d₁ + d₂`
  (satisfying strict domain separation `D(A) < D(A^{1/2}) < ⊤`), `η = (1/2, 1/2)`, and `τ = 1`:
  evaluated on `e₀ = lp.single 2 0 1`, `(S - L) e₀ = (1/60) e₀` whereas the literal expression with
  `\eta_j^{-1}` evaluates to `(1/15) e₀`.
- **Formalized statement**: `Papers.arxiv_2202_12381.schemeS_sub_schemeL_eq`,
  `Papers.arxiv_2202_12381.schemeS_sub_schemeL_eq'`, and
  `Papers.arxiv_2202_12381.schemeS_sub_schemeL_apply` in
  `Papers/arxiv_2202_12381/ResolventBounds.lean`.

---

### 2. Angle-Index Shift in Intermediate Chebyshev Estimate `(4.20)`

- **Source location**: `DRT-Preprint.tex:652–655`, proof of Lemma 4.6, equation `(4.20)`
  (`arXiv:2202.12381v1`).
- **Literal source statement**: For `x ∈ (-1, 1)` and `θ = arccos x`,
  $$|U_k(x) - x U_{k-1}(x)| \le |\cos((k + 1)\theta)| \le 1.$$
- **Note**: The classical Chebyshev identity is `U_k(x) - x U_{k-1}(x) = T_k(x) = \cos(k\theta)`
  (whereas `x U_k(x) - U_{k-1}(x) = T_{k+1}(x) = \cos((k + 1)\theta)` corresponds to `(4.21)`).
  Consequently the intermediate bound `|U_k(x) - x U_{k-1}(x)| ≤ |\cos((k + 1)\theta)|`
  does not hold in general, though the final uniform bound `|U_k(x) - x U_{k-1}(x)| ≤ 1` and
  Lemma 4.6 `(4.16)` remain true.
- **Formal counterexample**: `Papers.arxiv_2202_12381.not_chebyshevU_sub_mul_le_abs_cos_succ` in
  `Papers/arxiv_2202_12381/Chebyshev.lean`, at `k = 1` and `θ = π / 4` (`x = \cos(π / 4) ∈ (-1, 1)`),
  where `|\cos((1 + 1) π / 4)| = 0 < \sqrt{2} / 2 = |U_1(x) - x U_0(x)|`.
- **Formalized statement**: `Papers.arxiv_2202_12381.chebyshevU_eval_cos_sub_mul_eq_cos`,
  `Papers.arxiv_2202_12381.abs_chebyshevU_sub_mul_eq_abs_cos_arccos`, and
  `Papers.arxiv_2202_12381.abs_chebyshevU_sub_mul_le_one` in
  `Papers/arxiv_2202_12381/Chebyshev.lean`.

---

### 3. Omitted Summation in Discrete Recurrence `(5.16)`

- **Source location**: `DRT-Preprint.tex:932–940`, Section 5, equation `(5.16)`
  (`arXiv:2202.12381v1`).
- **Literal source statement**:
  $$\delta_{k+1} \le c \tau \delta_k + \lambda_k,$$
  where `\delta_k = ‖z_k‖`, `c = ν^{-1/2} a`, and `\lambda_k = ν^{-1/2} ‖Δz₀ / τ‖ + ‖z₀‖ + Θ_k(τ)`.
- **Note**: Substituting `(5.15)` (`DRT-Preprint.tex:918–926`) into the sum
  `∑_{i=1}^k ‖(I - B²)^{-1/2} r_i‖` in `(5.2)` (`DRT-Preprint.tex:765–767`)
  produces the full sum `c \tau ∑_{i=1}^k \delta_i` rather than just the last term `c \tau \delta_k`.
  The immediately following discrete Grönwall deduction at `DRT-Preprint.tex:942–947` uses this
  summation recurrence, so **Theorem 3.1** (`(3.10)`) holds verbatim.
- **Formal counterexample**: `Papers.arxiv_2202_12381.not_literal_deltak_ineq` in
  `Papers/arxiv_2202_12381/SolutionError.lean`, constructed on `ℓ²(ℕ, ℝ)` with unbounded diagonal
  splitting `d₁(n) = n + 1`, `d₂(n) = 2(n + 1)`, `d = 3(n + 1)` (`D(A) < D(A^{1/2}) < ⊤`),
  `η = (1/2, 1/2)`, `T = 4`, `n = 4` (`τ = 1`), `u(t) = t² e₀`, `φ₀ = φ₁ = 0`, globally
  `229982`-Lipschitz `M`, `f(t) = (2 + 3 t²) e₀ + M(u(t))`, and the exact parallel scheme sequence
  `v₀ = v₁ = 0`, `v₂ = 50000 e₀`, `v₃ = 9 e₀`, `v₄ = (24/5 - 39971/3) e₀` (satisfying both
  `(2.5)` initial conditions `v₀ = φ₀`, `v₁ = φ₀ + τ φ₁` and the scheme recurrence `(2.4)`) at
  `k = 3`: here `z₀ = 0`, `z₁ = -e₀`, `z₃ = 0`, `Θ₃(τ) ≤ 10200` (so `c τ ‖z₃‖ = 0` and the literal
  right-hand side is bounded by `10201`), whereas `‖z₄‖ = 200023 / 15 > 10201`.
- **Formalized statement**: `Papers.arxiv_2202_12381.repaired_deltak_ineq` and
  `Papers.arxiv_2202_12381.discrete_sum_gronwall` in
  `Papers/arxiv_2202_12381/SolutionError.lean`.

---

### 4. Omitted Nonlinear Increment Terms in Intermediate Estimates `(6.10)` and `(6.18)`

- **Source location**: `DRT-Preprint.tex:1098–1109` (equation `(6.10)`) and
  `DRT-Preprint.tex:1187–1193` (equation `(6.18)`, `arXiv:2202.12381v1`).
- **Literal source statements**:
  $$\|r_{1,i}\| + \tau^2 \|L r_{2,i}\| \le \tau^2 c_4 \bigl(\|u''(t_i) - u''(t_{i-1})\| + \|f(t_i) - f(t_{i-1})\|\bigr) + \tau^2 \bigl(\|u''(t_{i+1}) - u''(t_i)\| + \|f(t_{i+1}) - f(t_i)\|\bigr),$$
  $$\|R_{k-i}(r_{0,i} - r_{0,i-1})\| \le \tau^2 c_1 \bigl(\|u''(t_i) - u''(t_{i-1})\| + \|f(t_i) - f(t_{i-1})\|\bigr).$$
- **Note**: Substituting the PDE `(2.1)` `A u(t) = f(t) - u''(t) - M(u(t))`
  (`DRT-Preprint.tex:128–130`) into `A[u(t_i) - u(t_{i-1})]` and `A[u(t_{i+1}) - u(t_i)]` yields an
  additional nonlinear increment `M(u(t_i)) - M(u(t_{i-1}))` (and `M(u(t_{i+1})) - M(u(t_i))` in
  `(6.10)`). The final statement of **Theorem 6.1** (`(6.1)`,
  `DRT-Preprint.tex:967–996`) already includes the missing `a c_6 J_i(t_{i-1}, u)` term in
  `\widetilde{\Theta}_k(\tau)` (and the matching `f(t_i) - f(t_{i-1})` term at `L983, L1261`), and is
  proved verbatim in `Papers/arxiv_2202_12381/DerivativeError.lean` via the exact cancellation
  regrouping `phi_regrouped_eq` and summation by parts. (In passing, `(6.13)` at
  `L1143–1144` also prints `a c_4 τ² ‖u(t_i) - v_i‖` where `(6.11)` gives
  `a τ² ‖u(t_i) - v_i‖`, and `L1239` prints `f(t_{i+1}) - f(t_i)` while `L1261` and Theorem 6.1
  state `J_i(t_{i-1}, f)`.)
- **Formal counterexample**: `Papers.arxiv_2202_12381.not_literal_zk2_19_and_zk2_29` in
  `Papers/arxiv_2202_12381/DerivativeError.lean`, constructed on `ℓ²(ℕ, ℝ)` with unbounded diagonal
  splitting `d₁(n) = n + 1`, `d₂(n) = 2(n + 1)`, `d = 3(n + 1)` (`D(A) < D(A^{1/2}) < ⊤`),
  `η = (1/2, 1/2)`, `M(x) = -3 x`, `f = 0`, `u(t) = t e₀`, `φ₀ = 0`, `φ₁ = e₀`, `T = 2`, `n = 2`,
  `k = 1`, `i = 1`: here `u'' = 0` and `f = 0` so both literal right-hand sides vanish, whereas
  `‖r_{1,1}‖ = 1/60 > 0` and `‖R_0 (r_{0,1} - r_{0,0})‖ = 1/60 > 0`.
- **Amended Section 6 derivation**: `Papers.arxiv_2202_12381.phi_regrouped_eq` and
  `Papers.arxiv_2202_12381.theorem_six_one` in `Papers/arxiv_2202_12381/DerivativeError.lean`.

## Source & Attribution

- **Title**: *Parallel Type Decomposition Scheme for Quasi-Linear Abstract Hyperbolic Equation*
- **Author(s)**: Nana Dikhaminjia, Jemal Rogava, Mikheil Tsiklauri
- **Copyright**: Copyright © 2022 Nana Dikhaminjia, Jemal Rogava, Mikheil Tsiklauri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.12381 (`arXiv:2202.12381v1`); DOI: https://doi.org/10.1515/gmj-2022-2176; *Georgian Mathematical Journal*, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This repository formalizes the mathematical definitions, auxiliary operator lemmas, and main convergence theorems of Sections 2–6 of `DRT-Preprint.tex` (`arXiv:2202.12381v1`, submitted/updated `2022-02-19`, published in *Georgian Mathematical Journal*, 2022) in Lean 4 inside `namespace Papers.arxiv_2202_12381`.

- **Main results proved**: **Remark 2.1** (well-posedness of the linear Cauchy problem with `D(A^{1/2})` velocity continuity), **Remark 4.1**, **Lemma 4.2**, **Remark 4.3**, repaired **Remark 4.4**, **Lemma 4.5**, **Lemma 4.6**, **Theorem 3.1**, **Result 2.2**, **Theorem 6.1**, and **Result 2**, together with a joint infinite-dimensional nonlinear witness on `ℓ²(ℕ, ℝ)` (`joint_witness_nonvacuous`).
- **Formalization notes**: Four localized statement/intermediate-step discrepancies in `DRT-Preprint.tex` (formulas `(4.3)`, `(4.20)`, `(5.16)`, and `(6.10)`/`(6.18)`) are refuted by formal `ℓ²(ℕ, ℝ)`/scalar counterexamples and repaired in [Formalization Notes](#formalization-notes). All five main headline results (**Remark 2.1**, **Theorem 3.1**, **Result 2.2**, **Theorem 6.1**, and **Result 2**) hold verbatim as stated.
- **Section 7 (`Numerical Results`)**: Section 7 (`DRT-Preprint.tex:1289–1342`, `Figure01.png`–`Figure03.png`) presents two numerical 2D PDE experiments (`Test 1`, `Test 2`) and convergence plots; these are empirical illustrations with no theorems or proofs to formalize.

---

## Module Map

### Reusable Unbounded-Operator Infrastructure (`PaperLib/Analysis/UnboundedOperator/`)

- `PaperLib/Analysis/UnboundedOperator/PositiveSqrt.lean`: bounded inverse `LinearPMap.posDefInv`, bounded inverse square root `posDefInvSqrt`, unbounded positive self-adjoint square root `posDefSqrt`, closed-graph relative boundedness `compPosDefInv`, Heinz–Kato monotonicity (`posDefSqrt_domain_le_of_form_le`, `norm_posDefSqrt_le_of_form_le`), Kato Theorem VI.2.21 (`posDefInv_antitone`, `ContinuousLinearMap.ringInverse_antitone`), and finite-sum domains/lower bounds.
- `PaperLib/Analysis/UnboundedOperator/DampedResolvent.lean`: damped resolvent `LinearPMap.dampedInv` representing `(I + c • A)⁻¹`, exact inverse `Ring.inverse (1 - dampedInv A c) = c⁻¹ • posDefInv A + 1`, form estimates `norm_invSqrt_one_sub_dampedInv_le`, and square-root commutation/cancellation identities.
- `PaperLib/Analysis/UnboundedOperator/PositiveDiagonal.lean`: bounded/unbounded real-diagonal operators on `lp (fun _ : ι ↦ 𝕜) 2` (`LinearPMap.lpDiagCLM`, `LinearPMap.lpRealDiagOp`) and strict domain separation `D(A) < D(A^{1/2}) < ⊤` (`nat_lpRealDiagOp_strict_domain_separation`).

### Paper Formalization (`Papers/arxiv_2202_12381/`)

- `Papers/arxiv_2202_12381.lean`: root re-export module for `Papers.arxiv_2202_12381`.
- [`Chebyshev.lean`](Papers/arxiv_2202_12381/Chebyshev.lean): two-variable Chebyshev polynomials `twoVarChebyshevU` `(3.6)`–`(3.8)`, operator propagator `chebyshevPropOp` (`R_k`), three-layer explicit formulas, scalar bounds `(4.18)`–`(4.21)` (plus counterexample `not_chebyshevU_sub_mul_le_abs_cos_succ`), and spectral norm estimates `(4.14)`–`(4.17)`.
- [`Defs.lean`](Papers/arxiv_2202_12381/Defs.lean): standing hypotheses (`IsEllipticSplitting`, `IsSchemeWeights`, `IsOpLipschitz`), classical Cauchy solutions `IsClassicalHyperbolicSolution` `(2.1)`–`(2.2)`, parallel decomposition scheme `IsParallelScheme` `(2.4)`–`(2.5)`, resolvents `schemeL`, `schemeSj`, `schemeS`, `schemeB`, `schemeRk`, constants `ν, c, γ₀, γ₁, a_j, c₀..c₇`, error functionals `schemeTheta`, `schemeThetaTilde`, and Chebyshev error representation `error_chebyshev_rep` `(3.9)`.
- [`LinearCauchy.lean`](Papers/arxiv_2202_12381/LinearCauchy.lean): **Remark 2.1** (`remark_two_one`, `linearCauchy_exists`, `linearCauchy_unique`) via Lumer–Phillips contraction semigroup reduction on `(D(A^{1/2}) × H)` and Duhamel formula.
- [`ResolventBounds.lean`](Papers/arxiv_2202_12381/ResolventBounds.lean): **Remark 4.1**, **Lemma 4.2**, **Remark 4.3**, repaired **Remark 4.4** (`schemeS_sub_schemeL_eq`) and counterexample (`not_literal_remark_four_four`), **Lemma 4.5** `(4.4)`–`(4.7)`, **Lemma 4.6** `(4.14)`–`(4.17)`, and Section 5–6 cancellation identities.
- [`SolutionError.lean`](Papers/arxiv_2202_12381/SolutionError.lean): discrete sum Grönwall inequality (`discrete_sum_gronwall`), Section 5 estimates `(5.2)`–`(5.15)`, counterexample (`not_literal_deltak_ineq`) and repair (`repaired_deltak_ineq`) for `(5.16)`, **Theorem 3.1** (`theorem_three_one`), and **Result 2.2** (`result_two_two`).
- [`DerivativeError.lean`](Papers/arxiv_2202_12381/DerivativeError.lean): Section 6 identities `(6.3)`–`(6.5)`, exact summation-by-parts regrouping (`phi_regrouped_eq`), **Theorem 6.1** (`theorem_six_one`), counterexample (`not_literal_zk2_19_and_zk2_29`) to intermediate `(6.10)` and `(6.18)`, and **Result 2** (`result_two`).
- [`Witness.lean`](Papers/arxiv_2202_12381/Witness.lean): infinite-dimensional nonlinear witness on `ℓ²(ℕ, ℝ)` (`joint_witness_nonvacuous`) simultaneously satisfying all five main theorems with strict domain separation `D(A) < D(A^{1/2}) < ⊤`.
- [Formalization Notes](#formalization-notes): detailed documentation of the four verified source discrepancies.

---

## Correspondence with Source Claims (`DRT-Preprint.tex`)

| Source item (`DRT-Preprint.tex`) | Lean declaration(s) in `Papers.arxiv_2202_12381` | Notes |
|:--- |:--- |:--- |
| Cauchy problem `(2.1)`–`(2.2)` (`L128–164`) | `IsClassicalHyperbolicSolution`, `IsOpLipschitz` | `Defs.lean` |
| Remark 2.1 (`L166–174`) | `remark_two_one`, `linearCauchy_exists`, `linearCauchy_unique` | Both `C¹` and `D(A^{1/2})` forcing |
| Splitting `(2.3)` & scheme `(2.4)`–`(2.5)` (`L178–203`) | `IsEllipticSplitting`, `IsSchemeWeights`, `IsParallelScheme`, `parallelScheme_eq` | Equivalence `isParallelSchemeStep_iff_differenceEq` |
| Chebyshev polynomials `(3.6)`–`(3.9)` (`L273–340`) | `twoVarChebyshevU`, `chebyshevOpU`, `chebyshevPropOp`, `error_chebyshev_rep` | `Chebyshev.lean`, `Defs.lean` |
| **Theorem 3.1** `(3.10)` (`L345–374`) | `theorem_three_one` | Proved verbatim (`SolutionError.lean`) |
| **Result 2.2** (`L376–381`) | `result_two_two` | Uniform `O(τ^λ)` rate (`SolutionError.lean`) |
| Remark 4.1, Lemma 4.2 `(4.1)`–`(4.2)`, Remark 4.3 (`L387–443`) | `norm_Aj_apply_le_schemeAjBound`, `norm_posDefSqrt_Aj_le`, `posDefInv_antitone_of_form_le` | `ResolventBounds.lean` |
| Remark 4.4 `(4.3)` (`L445–480`) | `schemeS_sub_schemeL_eq`, `not_literal_remark_four_four` | `\eta_j` repair; counterexample in `## Formalization Notes` |
| Lemma 4.5 `(4.4)`–`(4.7)` (`L482–502`) | `norm_invSqrt_one_sub_schemeS_A_L`, `norm_invSqrt_one_sub_schemeS_S_sub_L`, `norm_invSqrt_one_sub_schemeS_L_A`, `norm_invSqrt_one_sub_schemeS_L` | `ResolventBounds.lean` |
| Lemma 4.6 `(4.14)`–`(4.21)` (`L601–660`) | `norm_schemeB_mul_chebyshevOpU_le`, `norm_chebyshevOpU_schemeB_mul_sqrt_one_sub_sq_le`, `norm_chebyshevOpU_schemeB_sub_mul_le`, `norm_mul_chebyshevOpU_schemeB_sub_le`, `not_chebyshevU_sub_mul_le_abs_cos_succ` | Intermediate `(4.20)` discrepancy in `## Formalization Notes` |
| Section 5 `(5.2)`–`(5.16)` (`L765–955`) | `norm_gridError_le_init_add_sum_invSqrt_r`, `norm_invSqrt_one_sub_schemeS_r_le`, `repaired_deltak_ineq`, `not_literal_deltak_ineq`, `discrete_sum_gronwall` | `(5.16)` sum repair in `## Formalization Notes` |
| **Theorem 6.1** `(6.1)` (`L967–996`) | `theorem_six_one`, `phi_regrouped_eq` | Proved verbatim (`DerivativeError.lean`) |
| Section 6 `(6.10)`, `(6.18)` (`L1100, 1189`) | `not_literal_zk2_19_and_zk2_29` | Discrepancy logged in `## Formalization Notes` |
| **Result 2** `(6.23)` (`L1274–1286`) | `result_two` | Uniform `O(τ^λ)` rate (`DerivativeError.lean`) |
| Joint non-vacuity witness | `joint_witness_nonvacuous`, `witnessA_strict_domain_separation` | `Witness.lean` on `lp (fun _ : ℕ ↦ ℝ) 2` |
