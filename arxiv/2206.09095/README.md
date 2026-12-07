# Exterior Radial Solutions for Fully Nonlinear Elliptic Equations (`arXiv:2206.09095`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source reference: Limei Dai, Jiguang Bao, Bo Wang, *Necessary and sufficient conditions on existence of radial solutions for exterior Dirichlet problem of fully nonlinear elliptic equations*, `arXiv:2206.09095v1` (`main.tex`).

1. **Omitted cone non-degeneracy hypothesis `(1, 0, …, 0) ∉ Γ` (Eq. (1.3), Lemma 2.1, Lemma 2.2, Theorem 1.3; `main.tex` lines 90–92, 128–142)**:
   - **Note**: Eq. (1.3) requires only that the open convex symmetric cone `Γ ⊆ ℝⁿ` satisfy `{λ ∈ ℝⁿ | λⱼ > 0} ⊂ Γ ⊂ {λ ∈ ℝⁿ | ∑ⱼ λⱼ > 0}` without excluding `(1, 0, …, 0) ∈ Γ` (which separates the nonlinear `k`-Hessian cones `Γ_k` for `2 ≤ k ≤ n` from the linear trace cone `Γ₁ = {λ | ∑ⱼ λⱼ > 0}`, corresponding to `Δu = 1`).
   - **Counterexample (`Papers/arxiv_2206_09095/ErrataCounterexamples.lean`)**: For `n ≥ 3`, take `Γ = {λ ∈ ℝⁿ | ∑ⱼ λⱼ > 0}` (`traceCone n`) and `f(λ) = ∑ⱼ λⱼ` (`traceOp n`) with `c_* = 1 / n`. All standing assumptions Eq. (1.3), Eq. (1.4), and Eq. (1.8) hold (`openConvexSymmetricCone_traceCone`, `isEllipticHessianOperator_traceOp`, `hasUnitDiagonalValue_traceOp`), yet:
     - `(1, 0, …, 0) ∈ Γ` has secondary entry `γ = 0 ≤ 0`, contradicting Lemma 2.1 (`oneAndConst_one_zero_mem_traceCone`);
     - for every `γ ∈ ℝ` (including `γ ≤ 0`), `(1 - (n - 1) γ, γ, …, γ) ∈ Γ` solves `f = 1`, contradicting the lower threshold `0 ≤ γ₀ < c_*` in Lemma 2.2 (`traceOp_slice_unbounded_below`);
     - for every `b, c ∈ ℝ` (including arbitrarily negative `c`), the radial function `u(x) = (1 / (2n)) |x|² + c + (b - 1 / (2n) - c) |x|^{2 - n}` is a `Γ₁`-admissible radial solution of `Δu = 1` on `ℝⁿ \ \overline{B₁(0)}` with `u = b` on `∂B₁(0)` and `u(x) = (1 / (2n)) |x|² + c + O(|x|^{2 - n})`, contradicting the lower bound `c ∈ [c₀, +∞)` in Theorem 1.3 (`traceOp_exteriorRadialSolution_all_c`).
   - **Resolution**: Adding the explicit non-degeneracy hypothesis `NonDegenerateCone n Γ` (`(1, 0, …, 0) ∉ Γ`) restores Lemma 2.1, Lemma 2.2, and Theorem 1.3 in full generality.

2. **Lower endpoint `α = γ₀` in Lemma 2.3, Lemma 2.4, and Theorem 1.3 (`main.tex` lines 130, 199, 224)**:
   - **Formalization note**: Lemma 2.3 states the ODE problem `dW/dr = (g(W) - W)/r`, `W(1) = α` (Eqs. (2.11)–(2.12)) for `α > 0`, whereas `g` is defined on `(γ₀, +∞)` (Eq. (2.7)) with `0 ≤ γ₀ < c_*` (and `γ₀ > 0` in general, e.g. for Hessian quotient operators `(σ_k / σ_l)^{1/(k-l)}` with `1 ≤ l < k ≤ n`, `main.tex`, line 95). Because `lim_{w → γ₀⁺} g(w) = +∞`, the separable integral `∫_{γ₀}^γ (g(w) - w)⁻¹ dw` converges at `γ₀`, so the ODE admits a unique global solution `W(r, α)` on `[1, ∞)` with `W(r, α) > γ₀` for all `r > 1` precisely for `α ∈ [γ₀, +∞)`. In particular, `W(1, γ₀) = γ₀` and `W(r, γ₀) > γ₀` for `r > 1`, so `sup_{r ≥ 1} W_r⁻¹(γ₀) = W_1⁻¹(γ₀) = γ₀` (`radialOdeProfile_lower_threshold`) and the threshold constant in Theorem 1.3 is `c₀ = μ(γ₀) + b - c_*/2`.
   - **Counterexample (`Papers/arxiv_2206_09095/HarmonicQuotientCounterexample.lean`)**: For `n ≥ 2`, the harmonic-mean Hessian quotient operator `f(λ) = σ_n(λ) / σ_{n-1}(λ) = (∑ⱼ λⱼ⁻¹)⁻¹` (`harmonicQuotientOp n`) on `Γ_n` (`mongeAmpereCone n`) satisfies all standing assumptions `IsEllipticHessianOperator`, `NonDegenerateCone`, and `HasUnitDiagonalValue` with `c_* = n` (`isEllipticHessianOperator_harmonicQuotientOp`, `hasUnitDiagonalValue_harmonicQuotientOp`), has exact slice threshold `γ₀ = n - 1 ≥ 1 > 0` (`sliceThreshold_harmonicQuotientOp`), and admits no continuous radial ODE solution on `[1, ∞)` with `W(r) > γ₀` for any `α ∈ (0, n - 1)` (`not_exists_isRadialOdeSol_of_lt`, `harmonicQuotientOp_no_radialOdeSol_of_pos_lt`, and concrete witness `α = 1 / 2` in `harmonicQuotientOp_counterexample_half`).

3. **Concavity vs. strict concavity in Lemma 2.2 (Eq. (2.8); `main.tex` lines 178–191)**:
   - **Formalization note**: In the proof of Lemma 2.2, line 178 deduces strict convexity `g''(γ) > 0` (Eq. (2.8)) from concavity of `f` (which yields weak convexity `g''(γ) ≥ 0`, sufficient for `g'(γ) ≥ g'(c_*) = 1 - n` on `(c_*, ∞)` and `g(γ) > (1 - n) γ` on `(γ₀, ∞)`), and line 191 contains a minor typographical slip `= 1 - γ` for `= 1 - n`. Our proof (`convexOn_sliceProfile`, `deriv_sliceProfile_ge_one_sub_n`, `sliceProfile_gt_one_sub_n_mul`) establishes convexity directly from concavity of `f` without assuming strict concavity.

## Source & Attribution

- **Title**: *Necessary and sufficient conditions on existence of radial solutions for exterior Dirichlet problem of fully nonlinear elliptic equations*
- **Author(s)**: Limei Dai, Jiguang Bao, Bo Wang
- **Copyright**: Copyright © 2022 Limei Dai, Jiguang Bao, Bo Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.09095 (`arXiv:2206.09095v1`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization covers all definitions, intermediate lemmas, and main results of `arXiv:2206.09095v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Elliptic Hessian Operators & Symmetric Cones (`Defs.lean`)**: Formalizes the open convex symmetric cone condition Eq. (1.3), the non-degeneracy hypothesis `(1, 0, …, 0) ∉ Γ` excluding the linear trace cone `Γ₁`, the concave symmetric elliptic operator assumptions Eq. (1.4) and diagonal normalization `f(c_*, …, c_*) = 1` (Eq. (1.8)), the admissible radial function space `Φ ⊆ C¹(ℝⁿ \ B₁(0)) ∩ C²(ℝⁿ \ \overline{B₁(0)})`, the exterior Dirichlet problem Eqs. (1.1)–(1.2), the prescribed quadratic asymptotic expansion Eq. (1.9), the separable radial ODE Eqs. (2.11)–(2.12), and the asymptotic mass functional `μ(α) = ∫₁^∞ s (W(s, α) - c_*) ds` (Eq. (1.10)).
- **Implicit Eigenvalue Slice Profile (`ConeProfile.lean`)**: Proves positivity of the unit diagonal value `c_* > 0`, positivity `γ > 0` whenever `(β, γ, …, γ) ∈ Γ` (Lemma 2.1), existence and uniqueness of the lower threshold `γ₀ ∈ [0, c_*)` and implicit profile `β = g(γ)` solving `f(β, γ, …, γ) = 1` on `(γ₀, ∞)` (Lemma 2.2), smoothness `C²`, strict decrease `g'(γ) < 0`, slope `g'(c_*) = 1 - n`, convexity, the trace lower bound `g(γ) > (1 - n) γ`, and blow-up `lim_{γ → γ₀⁺} g(γ) = +∞`.
- **Radial Hessian Reduction (`RadialHessian.lean`)**: Computes the Fréchet derivative, rank-one-plus-scalar Hessian operator, and Hessian eigenvalues `(v''(|x|), v'(|x|)/|x|, …, v'(|x|)/|x|)` (Eq. (2.15)) of radially symmetric functions away from the origin, and proves the two-way equivalence between exterior radial solutions `u ∈ Φ` and radial ODE solutions `W(r) = u'(r)/r` on `[1, ∞)`.
- **Radial ODE Existence, Uniqueness, Monotonicity & Decay (`RadialOde.lean`, `RadialOdeBounds.lean`)**: Constructs the global profile `W(r, α)` for `α ≥ γ₀` via separable primitives on `[γ₀, c_*)` and `(c_*, ∞)` (Lemma 2.3), proves uniqueness on `[1, ∞)`, convergence `lim_{r → ∞} W(r, α) = c_*` (Eq. (2.13)), strict monotonicity in `α`, coercivity `lim_{α → +∞} W(r, α) = +∞` (Eq. (2.20)), and the uniform `O(r^{-n})` convergence rate `|W(r, α) - c_*| ≤ C r^{-n}`.
- **Asymptotic Mass & Main Threshold Theorem (`AsymptoticMass.lean`, `MainTheorem.lean`)**: Proves integrability of `s(W(s, α) - c_*)` on `(1, ∞)` for `n ≥ 3`, the quadratic asymptotic expansion `u(x) = (c_*/2)|x|² + μ(α) + b - c_*/2 + O(|x|^{2-n})` (Eq. (2.21)), continuity, strict monotonicity, and coercivity of `μ(α)` on `[γ₀, ∞)`, the initial-slope characterization `u'(1) ≥ γ₀` (Lemma 2.4), and the main existence, exterior uniqueness, and threshold equivalence `c ∈ [c₀, +∞)` with `c₀ = μ(γ₀) + b - c_*/2` (Theorem 1.3).
- **Monge–Ampère Operator Witness (`MongeAmpereWitness.lean`)**: Formalizes the canonical Monge–Ampère operator `(σ_n^{1/n}, Γ_n)` (`main.tex`, line 95) for all `n ≥ 2` with `c_* = 1`, establishing unconditional non-vacuity of `IsEllipticHessianOperator ∧ NonDegenerateCone ∧ HasUnitDiagonalValue`.
- **Counterexamples for Omitted Non-Degeneracy (`ErrataCounterexamples.lean`)**: Formalizes the linear trace cone `Γ₁ = {λ ∈ ℝⁿ | ∑ᵢ λᵢ > 0}` and `f(λ) = ∑ᵢ λᵢ` (`Δu = 1`), demonstrating why `(1, 0, …, 0) ∉ Γ` is required for Lemma 2.1, Lemma 2.2, and Theorem 1.3.
- **Harmonic-Mean Hessian Quotient Counterexample (`HarmonicQuotientCounterexample.lean`)**: Formalizes the Hessian quotient operator `(σ_n / σ_{n-1}, Γ_n)` (`main.tex`, line 95) for `n ≥ 2` with `c_* = n` and `γ₀ = n - 1 > 0`, demonstrating why Lemma 2.3 requires `α ≥ γ₀` rather than `α > 0`.

## Module Map

- `Papers/arxiv_2206_09095.lean`: Root umbrella module re-exporting all submodules below.
- `Papers/arxiv_2206_09095/Defs.lean`: Core definitions of cones, elliptic Hessian operators, `Φ`, exterior radial solutions, radial ODE solutions, and `μ(α)`.
- `Papers/arxiv_2206_09095/ConeProfile.lean`: Proofs of Lemma 2.1 and Lemma 2.2 and properties of `g(γ)` and `γ₀`.
- `Papers/arxiv_2206_09095/RadialHessian.lean`: Hessian spectrum of radial functions and PDE–ODE equivalence.
- `Papers/arxiv_2206_09095/RadialOde.lean`: Global existence of `W(r, α)` on `[1, ∞)` (Lemma 2.3).
- `Papers/arxiv_2206_09095/RadialOdeBounds.lean`: Uniqueness, `r → ∞` convergence, `α`-monotonicity, `α → +∞` blow-up, and `O(r^{-n})` decay rate (Lemma 2.3 and Lemma 2.4).
- `Papers/arxiv_2206_09095/AsymptoticMass.lean`: Quadratic asymptotic expansion Eq. (1.9) and continuity, strict monotonicity, and range `[μ(γ₀), +∞)` of `μ(α)`.
- `Papers/arxiv_2206_09095/MainTheorem.lean`: Proofs of Lemma 2.4 and Theorem 1.3.
- `Papers/arxiv_2206_09095/MongeAmpereWitness.lean`: Canonical Monge–Ampère operator witness (`n ≥ 2`) establishing non-vacuity of the non-degenerate elliptic Hessian hypotheses.
- `Papers/arxiv_2206_09095/ErrataCounterexamples.lean`: Compiling counterexamples for the `Γ₁` trace-cone case.
- `Papers/arxiv_2206_09095/HarmonicQuotientCounterexample.lean`: Compiling harmonic-mean Hessian quotient counterexample (`σ_n / σ_{n-1}` on `Γ_n`) showing `γ₀ = n - 1 > 0` and necessity of `α ≥ γ₀` in Lemma 2.3.
- `## Formalization Notes`: Mathematical statement discrepancies and formalization notes.
