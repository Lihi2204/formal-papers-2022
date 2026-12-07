# Formalization of `arXiv:2212.10710v1` — Quantum vs Classical Birth and Death Processes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Four source discrepancies in `arXiv:2212.10710v1` were identified, formally refuted under standard Lean axioms with concrete intended-domain witnesses, and paired with sharp amended theorems (see [Formalization Notes](#formalization-notes) for full details):
1. `main.tex:434–444`, `595–619` — missing `ℓ²` weight integrability on infinite-state initial distributions (`charlier_heavyTail_counterexample`).
2. `main.tex:786–789` — missing normalization factor `d₀²` in the damped point-to-point limit `lim_{t→∞} Ψ_ε(x, y; t)` (`finDampedQuantumAmplitude_erratum_counterexample`, `finDampedQuantumAmplitude_erratum_concrete_counterexample`).
3. `main.tex:956–958` — unspecialized `x` in discrete classical boundary formula `\eqref{cpr4d}` (`finDiscreteTransition_cpr4d_erratum_counterexample`, `finDiscreteTransition_cpr4d_concrete_counterexample`).
4. `main.tex:980–984` — incorrect assignment of `ℰ(n) = q⁻ⁿ - 1` and unconditional `2π`-periodicity at `q = 1 / k` to `(8) q`-Hahn (`qHahn_one_half_not_two_pi_periodic`, `qHahn_erratum_concrete_counterexample`, and rational repair `qHahn_rational_periodicity`).

Documented mathematical inaccuracies observed while formalizing Ryu Sasaki, *"Quantum vs classical
birth and death processes; exactly solvable examples"*, `arXiv:2212.10710v1` (`arXiv:2212.10710v1`,
DOI `10.1063/5.0161779`, *J. Math. Phys.* 2025). Each entry cites the exact location in
`main.tex`, records the formal disproof and intended-domain
counterexample under standard Lean axioms, and states the verified adjusted formulation.

1. **Unconditional `ℓ²` / inner-product hypothesis omitted in semi-infinite classical expansion**
   - **Location**: `main.tex:434–444` (`Theorem \ref{theo1}`,
     `\eqref{ctbdsol1}`–`\eqref{cndef}`, `arXiv:2212.10710v1`), and the discrete-time analogue at
     `main.tex:595–619` (`Theorem \ref{theo2}`, `\eqref{ctbdsol2}`, referencing `\eqref{cndef}`).
   - **Mathematical issue**: For an infinite state space `V = ℕ`, the paper writes the expansion
     coefficients `c_n = ∑_{x ∈ V} φ̂_n(x) φ̂_0(x)⁻¹ 𝒫(x; 0)` for every initial probability
     distribution `𝒫(x; 0)` (`𝒫(x; 0) ≥ 0`, `∑_{x ∈ ℕ} 𝒫(x; 0) = 1`) without imposing the
     weighted square-integrability condition `x ↦ 𝒫(x; 0) / φ̂_0(x) ∈ ℓ²(ℕ)`. When `𝒫(x; 0)`
     decays only polynomially while `φ̂_0(x)` decays super-exponentially (e.g. Poisson weights),
     `φ̂_0(x)⁻¹ 𝒫(x; 0)` is neither in `ℓ²(ℕ)` nor paired summably against `φ̂_1(x)`.
   - **Counterexample (`Papers/arxiv_2212_10710/CharlierProcess.lean`)**: For the Charlier process
     at `a = 1` (`B(x) = 1`, `D(x) = x`, stationary Poisson weights `φ̂_0(x)² = e⁻¹ / x!`) and the
     strictly positive normalized probability distribution `heavyTailInit x = 1 / ((x + 1)(x + 2))`
     (`HasSum heavyTailInit 1`), `Papers.arxiv_2212_10710.charlier_heavyTail_counterexample`
     proves that `fun x ↦ heavyTailInit x / charlierHilbertBasis 1 zero_lt_one 0 x` is not in
     `ℓ²(ℕ)` and that the `n = 1` coefficient series `\eqref{cndef}` fails to be summable.
   - **Formalization**: Assuming `Memℓp (fun x ↦ P0 x / phiHat 0 x) 2` alongside `HasSum P0 1`
     yields summability of `\eqref{cndef}` (`natClassicalCoeff_summable`), `ℓ²`-membership of the
     coefficients (`natClassicalCoeff_memℓp`), convergent series `\eqref{ctbdsol1}` and
     `\eqref{ctbdsol2}`, and `t → ∞` / `ℓ → ∞` convergence to `natStationaryDist`
     (`Papers/arxiv_2212_10710/ContinuousEvolution.lean`,
     `Papers/arxiv_2212_10710/DiscreteEvolution.lean`).

2. **Missing normalization factor `d₀²` in damped point-to-point amplitude limit**
   - **Location**: `main.tex:786–789` (Section 4, immediately
     following Theorem 4.1 `\label{theo3}`, `arXiv:2212.10710v1`).
   - **Mathematical issue**: Substituting `φ(z) = δ_{z, y}` and `χ(u) = δ_{u, x}` into the overlap
     limit `∑_{u, z} φ̂_0(u) φ̂_0(z) χ(u)* φ(z)` (`main.tex:784`) yields `φ̂_0(x) φ̂_0(y) =
     d₀² φ₀(x) φ₀(y)` (using `φ̂_0(x) = d₀ φ₀(x)`), whereas `main.tex:788` prints
     `lim_{t→∞} Ψ(x, y; t) = φ₀(x) φ₀(y)` without `d₀²`. (The accompanying squared-modulus limit
     `lim_{t→∞} |Ψ(x, y; t)|² = φ̂_0(x)² φ̂_0(y)² = π(x) π(y)` is true, even though the middle
     printed expression `φ₀(x)² φ₀(y)²` also omits `d₀⁴`.)
   - **Counterexample (`Papers/arxiv_2212_10710/QuantumAverages.lean`)**: For every finite process
     with `1 ≤ N` (`IsFinBirthDeathRates B D`) and every `ε > 0`, `finNormConst0 B D ^ 2 < 1`, so
     at `x = y = 0` (`φ₀(0) = 1`) the damped limit equals `(d₀² : ℂ) ≠ (1 : ℂ)` and its squared
     modulus equals `π(0)² < 1 = φ₀(0)⁴`
     (`Papers.arxiv_2212_10710.finDampedQuantumAmplitude_erratum_counterexample`);
     `finDampedQuantumAmplitude_erratum_concrete_counterexample` gives the `Fin 2` witness
     `B = ![1, 0]`, `D = ![0, 1]`, `ε = 1` with `d₀² = 1 / 2` and `π(0)² = 1 / 4 ≠ 1`.
   - **Formalization**: `finDampedQuantumAmplitude_tendsto` and `natDampedQuantumAmplitude_tendsto`
     prove `Tendsto (Ψ_ε(x, y; ·)) atTop (𝓝 (d₀² φ₀(x) φ₀(y)))`, and
     `finDampedQuantumAmplitude_norm_sq_tendsto` / `natDampedQuantumAmplitude_norm_sq_tendsto`
     prove `Tendsto (|Ψ_ε(x, y; ·)|²) atTop (𝓝 (π(x) π(y)))`.

3. **Unspecialized `x` variable in discrete-time boundary transition formula `\eqref{cpr4d}`**
   - **Location**: `main.tex:956–958` (Section 5.3 `\label{sec:exform}`,
     `\eqref{cpr4d}`, `arXiv:2212.10710v1`).
   - **Mathematical issue**: Specializing `\eqref{cpr3d}` (`𝒫ᵈ(x, 0; ℓ)`) to `x = N` (parallel to
     `\eqref{psiform4d}` and `\eqref{cpr4}`), `\eqref{cpr4d}` prints
     `𝒫ᵈ(x, 0; ℓ) = φ₀(x)² ∑_{n ∈ 𝒳} d_n² (1 - t_S ℰ(n))^ℓ P̌_n(N)`, retaining `x` on the
     left-hand side and in `φ₀(x)²` while evaluating `P̌_n` at `N`.
   - **Counterexample (`Papers/arxiv_2212_10710/ExplicitFormulas.lean`)**: For every finite
     solvable polynomial birth and death process with `1 ≤ N`, evaluating at `x = 0` and `ℓ = 0`
     gives `𝒫ᵈ(0, 0; 0) = 1` whereas `φ₀(0)² ∑_n d_n² P̌_n(N) = 0` by eigenmode completeness
     (`0 ≠ Fin.last N`), proved in
     `Papers.arxiv_2212_10710.finDiscreteTransition_cpr4d_erratum_counterexample` and explicitly
     on `Fin 2` (`N = 1`, Krawtchouk `p = 1 / 2`, `t_S = 1 / 2`) in
     `finDiscreteTransition_cpr4d_concrete_counterexample`.
   - **Formalization**: Substituting `x = Fin.last N` gives the valid boundary formula
     `𝒫ᵈ(N, 0; ℓ) = φ₀(N)² ∑_n d_n² (1 - t_S ℰ(n))^ℓ P̌_n(N)` in
     `finDiscreteTransition_rescale_last_zero_eq_poly`.

4. **Incorrect eigenvalue formula and spurious `2π`-periodicity claim for `(8) q`-Hahn**
   - **Location**: `main.tex:980–984` (Section 5.3 `\label{sec:exform}`,
     `arXiv:2212.10710v1`).
   - **Mathematical issue**: Lines `980–984` state that (7) affine `q`-Krawtchouk, `(8) q`-Hahn,
     and (14) little `q`-Laguerre all have eigenvalues `ℰ(n) = q⁻ⁿ - 1` and therefore all have
     integer eigenvalues and `2π`-periodicity when `q = 1 / k` (`k ∈ ℕ \ {1}`). However, for
     `q`-Hahn (`main.tex:1134`), `ℰ(n) = (q⁻ⁿ - 1)(1 - a b q^{n - 1})` with `0 < a, b < 1`. At
     `q = 1 / 2` and `n = 1`, `ℰ(1) = 1 - a b ∈ (0, 1)`, which is neither `q⁻¹ - 1 = 1` nor an
     integer, so the `q`-Hahn quantum amplitude fails to be `2π`-periodic for all `0 < a, b < 1`.
   - **Counterexample (`Papers/arxiv_2212_10710/BasicHypergeometricExamples.lean`)**: For every
     `1 ≤ N` and all `0 < a, b < 1` at `q = 1 / 2`,
     `Papers.arxiv_2212_10710.qHahn_half_eigenvalue_one_ne_q_inv_sub_one` proves
     `finEigenvalue ... ⟨1, _⟩ = 1 - a * b ∈ (0, 1)`, `qHahn_one_half_not_two_pi_periodic` proves
     `Ψ(0, 0; 2π) ≠ Ψ(0, 0; 0)` at `N = 1` for all `0 < a, b < 1`, and
     `qHahn_erratum_concrete_counterexample` gives the concrete `Fin 2` witness
     `q = a = b = 1 / 2` (`ℰ(1) = 3 / 4`).
   - **Formalization**: When `1 ≤ N`, `q = 1 / k` (`k ≥ 2`), and `a b = u / v` (`v > 0` in `ℕ`),
     `v k^{N - 1} ℰ(n) ∈ ℤ` for all `n : Fin (N + 1)`, so the unscaled `q`-Hahn quantum amplitude
     has exact period `v k^{N - 1} (2π)` with perfect return, and rescaling `(B, D)` by
     `v k^{N - 1}` produces all integer eigenvalues and exact `2π`-periodicity
     (`qHahn_rational_periodicity`).

## Source & Attribution

- **Title**: *Quantum vs classical birth and death processes; exactly solvable examples*
- **Author(s)**: Ryu Sasaki
- **Copyright**: Copyright © 2025 Ryu Sasaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.10710 (`arXiv:2212.10710v1`, pinned to `arXiv:2212.10710v1`); DOI: https://doi.org/10.1063/5.0161779; *Journal of Mathematical Physics* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs were translated and formalized in Lean 4, with four verified errata documented in [Formalization Notes](#formalization-notes) alongside formal counterexamples and sharp repairs. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All declarations in `Papers/arxiv_2212_10710/` live strictly inside `namespace Papers.arxiv_2212_10710`, are exported by [`Papers/arxiv_2212_10710.lean`](Papers/arxiv_2212_10710/), contain zero `sorry` placeholders, and depend only on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all definitions, theorems, explicit propagator formulas, periodicity/return results, spin-chain bridges, and all five explicit solvable examples treated in detail in Section 5.4 of `arXiv:2212.10710v1` (Krawtchouk, Hahn, `q`-Hahn, quantum `q`-Krawtchouk, and Charlier). Consistent with the source paper itself (`main.tex:805–811`, `1016–1028`, where only the data of those five polynomials are explicitly tabulated and the remaining eleven Askey-scheme families are deferred to cited external references), this formalization proves the master polynomial eigensystem, propagator, classical transition, and periodicity theorems generally for arbitrary finite (`Fin (N + 1)`) and semi-infinite (`ℕ`) solvable processes and instantiates them completely for Krawtchouk, Hahn, `q`-Hahn, quantum `q`-Krawtchouk, and Charlier.

## Module Map and Paper Correspondence

| Lean Module | Source Reference (`main.tex`, `arXiv:2212.10710v1`) | Principal Contents |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2212_10710/Defs.lean) | §1–§3 (`\eqref{BDeq}`–`\eqref{Hddef2}`) | Finite (`Fin (N + 1)`) and semi-infinite (`ℕ`) rate conditions, `φ₀`, `L`, `ℋ`, `𝒜`, `ℋ̃`, `finDiffOp`/`natDiffOp`, `d₀`, `π`, `K`, `𝒯`, `ℋᵈ`. |
| [`SpectralBasis.lean`](Papers/arxiv_2212_10710/SpectralBasis.lean) | §4 (`|x⟩`, `‖n⟫`), Appendix A (`\eqref{defPoch}`–`\eqref{defqhypergeom}`) | Vertex and eigenlevel Hilbert kets in `ℓ²(V, ℂ)`, `complexifyLp`, Pochhammer / hypergeometric / basic-hypergeometric series bridges. |
| [`ContinuousProcess.lean`](Papers/arxiv_2212_10710/ContinuousProcess.lean) | §2 | Symmetric tridiagonal spectral theorem for `ℋ`, strictly monotone eigenvalues `finEigenvalue`, orthonormal eigenmodes `finPhiHat`, `finHilbertBasis`, dual modes, polynomial eigensystem uniqueness (`fin_polynomial_eigensystem_eq`). |
| [`ContinuousEvolution.lean`](Papers/arxiv_2212_10710/ContinuousEvolution.lean) | §2, Theorem 2.1 (`\label{theo1}`, `\eqref{ctbdsol1}`–`\eqref{chap}`, `\eqref{piapp}`) | Continuous-time classical semigroup `e^{L t}`, spectral expansions, Chapman–Kolmogorov, probability conservation, `t → ∞` convergence to `π` on `Fin (N + 1)` and `ℕ` (repaired with `ℓ²` initial-data hypothesis). |
| [`DiscreteProcess.lean`](Papers/arxiv_2212_10710/DiscreteProcess.lean) | §3 (`\label{sec:dBD}`, Condition 3.1, `\eqref{eigbound2}`) | Discrete Markov transition `K`, symmetric kernel `𝒯`, discrete Hamiltonian `ℋᵈ`, `0 ≤ ℰᵈ(n) < 2`, `-1 < κ_n ≤ 1`, detailed balance and stationary uniqueness. |
| [`DiscreteEvolution.lean`](Papers/arxiv_2212_10710/DiscreteEvolution.lean) | §3, Theorem 3.2 (`\label{theo2}`, `\eqref{ctbdsol2}`–`\eqref{ltrpr}`, `main.tex:616`), §5.2 (`\eqref{bdts}`–`\eqref{cdErel}`) | Discrete-time classical evolution `K^ℓ` and convergence to `π`, positive `t_S`-rescaling invariance of `φ₀`, `d₀`, `π`, `φ̂`, and proof that unbounded Charlier rates `a + x` exclude discrete-time rescaling. |
| [`QuantumProcess.lean`](Papers/arxiv_2212_10710/QuantumProcess.lean) | §4 (`\label{sec:qBD}`, `\eqref{xcomp}`–`\eqref{psiformd}`, Remark 4.2) | Unitary propagators `e^{-i ℋ t}` and `U = e^{-i ℋᵈ}`, Schrödinger equation, norm preservation, Theorem 4.1 spectral amplitudes `Ψ`, `Ψᵈ`, and Wick-rotation kernel comparing `Ψ` and `𝒫`. |
| [`QuantumAverages.lean`](Papers/arxiv_2212_10710/QuantumAverages.lean) | §4 (`\eqref{psi2}`–`\eqref{taverage2}`, `main.tex:755–789`) | Cosine expansions for `|Ψ|²` and `|Ψᵈ|²`, non-convergence proofs (`t → ∞`, `ℓ → ∞`), continuous/discrete Cesàro averages and symmetry, damped excited states (`ℰ'`), sharp damped limits, and Note 2 counterexamples. |
| [`ClassicalPolynomials.lean`](Papers/arxiv_2212_10710/ClassicalPolynomials.lean) | §5.4.1, §5.4.2 | Krawtchouk and Hahn rates, `φ₀²`, stationary weights, norm constants, hypergeometric evaluations, `x = N` values, difference equations, reflection symmetry (`p = 1 / 2`), and orthogonality. |
| [`CharlierProcess.lean`](Papers/arxiv_2212_10710/CharlierProcess.lean) | §5.4.5 (`\label{Ch}`, `\eqref{CBD}`–`\eqref{charlP}`) | Charlier rates, Poisson stationary measure, `${}_2 F_0` representations, difference equation, complete Hilbert basis `charlierHilbertBasis`, and Note 1 `heavyTailInit` counterexample. |
| [`QHahnProcess.lean`](Papers/arxiv_2212_10710/QHahnProcess.lean) | §5.4.3 (`\label{qHn}`, `\eqref{qHBD}`) | `q`-Hahn rates, basic-hypergeometric `${}_3 φ_2` polynomials, pole-free norm squares `qHahnNormSq`, quadratic `q`-spectrum, boundary `x = N` value, difference equation, and orthogonality. |
| [`QuantumQKrawtchouk.lean`](Papers/arxiv_2212_10710/QuantumQKrawtchouk.lean) | §5.4.4 (`\eqref{qKBD}`) | Quantum `q`-Krawtchouk rates (`p > q⁻ᴺ`), bounded spectrum `1 - qⁿ`, `${}_2 φ_1` polynomials, `q`-Pochhammer reversal identity, difference equation, and orthogonality. |
| [`ExplicitFormulas.lean`](Papers/arxiv_2212_10710/ExplicitFormulas.lean) | §5.1–§5.3 (`\eqref{difeq}`–`\eqref{cpr4d}`, `\eqref{perio1}`, `main.tex:969–1008`) | Master polynomial eigensystem bridges, explicit `Ψ`, `Ψᵈ`, `𝒫`, `𝒫ᵈ` formulas on `Fin (N + 1)` and `ℕ`, Note 3 `\eqref{cpr4d}` counterexample and `x = N` repair, and integer/even/`q = 1/k`/`t_S` periodicity theorems. |
| [`ClassicalExamples.lean`](Papers/arxiv_2212_10710/ClassicalExamples.lean) | §5.4.1 (`1036–1083`), §5.4.2 (`1085–1122`), §5.4.5 (`1220–1249`) | Explicit amplitudes, `0 → N` / `0 → x` formulas, `|Ψ(N, 0; t)|² = (p(1-p))^N 2^{2N} \sin^{2N}(t/2)`, `p = 1/2` perfect state transfer at `(2k+1)π`, Hahn `2π`/`π` periodicity, Charlier `2π`-return, and concrete instantiations. |
| [`BasicHypergeometricExamples.lean`](Papers/arxiv_2212_10710/BasicHypergeometricExamples.lean) | §5.3 (`980–984`, `1000–1007`), §5.4.3 (`1124–1174`), §5.4.4 (`1176–1218`) | `q`-Hahn and quantum `q`-Krawtchouk `0 → N` formulas (pole-free and literal quotient forms), Note 4 (`q = 1 / 2` counterexamples) + sharp rational-parameter repair, `q = 1 / k` rescaled periodicity, and concrete instantiations. |
| [`SpinChain.lean`](Papers/arxiv_2212_10710/SpinChain.lean) | §6 (`\label{sec:comm}`, `main.tex:1264–1305`) | Karlin–McGregor dual recurrence and biorthogonal/moment kernel bridge, sign-gauge positive-off-diagonal Hamiltonian `ℋ'`, Pauli XX/XY spin-chain isomorphism on the single-excitation sector of `(ℂ²)^{⊗(N+1)}`. |
