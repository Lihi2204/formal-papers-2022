# A Stochastic Calculus Approach to the Oracle Separation of BQP and PH (`toc-v018a017`)

> This formalization is of the published version of the paper (DOI `10.4086/toc.2022.v018a017`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Stochastic Calculus Approach to the Oracle Separation of BQP and PH*
- **Author(s)**: Xinyu Wu
- **Copyright**: Copyright © Xinyu Wu (retained under CC BY 3.0).
- **Source**: `toc-v018a017`; DOI: https://doi.org/10.4086/toc.2022.v018a017; Theory of Computing
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Xinyu Wu's stochastic calculus proof of the Raz–Tal oracle separation
between `BQP` and `PH` via the Forrelation problem (*Theory of Computing* 18(17), 2022). For every
`n ≥ 1` (`N = 2^n`), the formalization constructs a `2N`-dimensional continuous filtered Brownian
motion `B_t = (W_t, H_N W_t)` with Forrelation covariance `Φ = [[I_N, H_N], [H_N, I_N]]`, stops it
at `τ = min(ε, inf {t ≥ 0 : ‖B_t‖_∞ ≥ 1/2})` with `ε = 1 / (8 ln(2N))`, applies coordinate-wise
randomized rounding to obtain a discrete distribution `D'` on `BitString (2N)`, and proves:

1. **Quantum 1-query lower bound** (Section 6, Equation (2)): an explicit 1-query quantum algorithm
   in `Cslib.Quantum.run` distinguishes `D'` from the uniform distribution with advantage at least
   `1 / (64 ln(2N))` (together with the 2-query algorithm accepting with probability `φ(x, y)²`).
2. **Classical `AC⁰` upper bound** (Sections 4–5, Equations (1) and (12)): every unbounded fan-in
   Boolean circuit of AND/OR depth `d ≥ 1` and size `m ≥ 2` distinguishes `D'` from uniform with
   `±1`-bias at most `(2 ln(2N) √N)⁻¹ · (32 (1536 ln m)^{d - 1})²`.

All intermediate foundations — multivariate continuous filtered Brownian motion and its existence,
localized `C²` Dynkin's formula, Håstad's multi-switching lemma, and Tal's level-`k` Fourier `L₁`
bound for `AC⁰` circuits — are proved from first principles on standard Lean axioms.

## Module Layout

### Paper Modules (`Papers/toc-v018a017/`)

- [`Papers/toc-v018a017.lean`](Papers/toc_v018a017/): Top-level re-export module.
- [`Defs.lean`](Papers/toc_v018a017/Defs.lean): Normalized Sylvester–Hadamard matrix `H_N`, Forrelation embedding and
  covariance matrix `Φ`, real-valued Forrelation functional `φ(x, y)`, multilinear extensions with
  exact first and second Fréchet derivatives, and capped `L∞`-cube exit stopping times.
- [`BrownianPrelims.lean`](Papers/toc_v018a017/BrownianPrelims.lean): Forrelation Brownian motion construction,
  repaired Proposition 3.5, Theorem 3.6 (Dynkin's formula), Proposition 3.7, and compiling
  counterexamples to the three literal constant typos in Section 3.
- [`FourierReduction.lean`](Papers/toc_v018a017/FourierReduction.lean): Proposition 4.2 (multilinear rounding),
  Lemma 4.3 (centered random restriction identity), Theorem 4.4 (general `(1 - r)⁻² ε γ L` and
  repaired `r = 1/2` `4 ε γ L` bounds), and compiling counterexamples to the two literal constant
  typos in the proof of Theorem 4.4.
- [`ClassicalBound.lean`](Papers/toc_v018a017/ClassicalBound.lean): Theorem 5.1 (Tal's `AC⁰` Fourier `L₁` bound),
  Equation (12) (continuous `B_τ` classical circuit bound), and Equation (1) (rounded discrete
  distribution `D'` classical `AC⁰` bound).
- [`QuantumForrelation.lean`](Papers/toc_v018a017/QuantumForrelation.lean): 1-query and 2-query Quantum Forrelation
  algorithms in `Cslib.Quantum.run`, Proposition 6.1 (`E[φ(B_τ)] ≥ ε / 4`), Equation (2), the
  Main Oracle Separation Theorem `oracle_separation_forrelation_exists`, and the unconditional
  non-degenerate joint witness `nonvacuity_witness_n2`.

### Reusable `PaperLib` Modules

- `PaperLib.Probability.BrownianMotion.Multivariate`: Correlated finite-dimensional continuous
  filtered Brownian motion, coordinate-wise projections, optional stopping for `‖B_τ‖²`, running
  maximum exponential tail bounds, and the cosine-exponential martingale.
- `PaperLib.Probability.BrownianMotion.Existence`: Existence of continuous standard real and
  finite-dimensional filtered Brownian motion via Kolmogorov–Chentsov continuity.
- `PaperLib.Probability.StochasticCalculus.DynkinFormula`: Brownian infinitesimal generator and
  localized Dynkin's formula for `C²` functions along bounded stopped trajectories.
- `PaperLib.Computability.Circuit.RandomRestriction`: Random restriction weights, `PTreeValid`,
  and Håstad's single-formula switching tail bound.
- `PaperLib.Computability.Circuit.MultiSwitching`: Common partial decision tree construction and
  Håstad's multi-switching lemma with binomial depth moments.
- `PaperLib.Computability.Circuit.FourierSpectrum`: Level-`k` Fourier `L₁` norm bounds for
  decision trees, bounded-width DNFs, and unbounded fan-in `AC⁰` circuits (Tal 2017, Theorem 37(3)).

## Claim-by-Claim Fidelity Table

| Source Item | Source Location | Lean Declaration | Module | Status | Key Assumptions / Domain | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| Normalized Hadamard `H_N`, covariance `Φ` | `paper.md` §2.1 | `normalizedHadamard`, `forrelationCovMatrix`, `forrelationCovMatrix_posSemidef` | `Defs.lean` | Proved | `n : ℕ`, `N = 2^n` | Orthogonal symmetric `H_N`, PSD `Φ` |
| Forrelation Brownian motion `B_t` | `paper.md` §2.1, Prop. 2.1 | `forrelationBrownian_isFilteredBrownian`, `exists_continuous_forrelationBrownian` | `BrownianPrelims.lean` | Proved | `n : ℕ` | Constructed unconditionally via `W_t` |
| Proposition 3.5 | `paper.md:133` | `prop_3_5_repaired`, `counterexample_prop_3_5_literal` | `BrownianPrelims.lean` | Repaired + Refuted | Standard `ι`-dim BM, bounded `τ` | Sharp factor `|ι|` (`N`); see Notes |
| Theorem 3.6 / Eq. (5) | `paper.md:149` | `thm_3_6_dynkin_repaired`, `counterexample_thm_3_6_literal_missing_half` | `BrownianPrelims.lean` | Repaired + Refuted | `C²` `f`, bounded stopped path | Sharp factor `1/2`; see Notes |
| Proposition 3.7 | `paper.md:155` | `prop_3_7_one_sided`, `prop_3_7_two_sided_repaired`, `counterexample_prop_3_7_literal` | `BrownianPrelims.lean` | Repaired + Refuted | Standard 1D BM, `a, t > 0` | Sharp factor `2` two-sided; see Notes |
| Multilinear extension & Prop. 4.2 | `paper.md:191` | `multilinearEval`, `prop_4_2_round_eval`, `prop_4_2_rounded_expectation` | `Defs.lean`, `FourierReduction.lean` | Proved | `x ∈ [-1, 1]^ι` | Exact pointwise & distributional identities |
| Eqs. (8)–(9) & Lemma 4.3 | `paper.md:221` | `centeredRestrictWeight`, `lemma_4_3_second_partial` | `FourierReduction.lean` | Proved | `i ≠ j`, `x ∈ ℝ^ι`, `r ∈ ℝ` | At `r = 1/2`: `∂_{ij} f(x) = 4 E[f̂_ρ({i, j})]` |
| Theorem 4.4 | `paper.md:254` | `thm_4_4_general`, `thm_4_4_repaired`, `counterexample_thm_4_4_line280`, `counterexample_thm_4_4_line277` | `FourierReduction.lean` | Repaired + Refuted | `|K_{ij}| ≤ γ`, `L_{1,2}(f_ρ) ≤ L`, `0 ≤ r < 1` | Sharp `4 ε γ L` at `r = 1/2`; see Notes |
| Theorem 5.1 (Tal 2017) | `paper.md:295` | `thm_5_1_tal_recall` | `ClassicalBound.lean` | Proved | Unbounded fan-in depth `d ≥ 1`, size `m ≥ 2` | Proved from first principles in `PaperLib` |
| Equation (12) | `paper.md:312` | `classical_ac0_continuous_advantage_le` | `ClassicalBound.lean` | Proved | `n : ℕ`, `d ≥ 1`, `m ≥ 2`, `ε = (8 ln 2N)⁻¹` | Continuous `B_τ` classical circuit bound |
| Equation (1) | `paper.md:35` | `classical_ac0_rounded_advantage_le`, `classical_ac0_rounded_prob_advantage_le` | `ClassicalBound.lean` | Proved | `n : ℕ`, `d ≥ 1`, `m ≥ 2` | Rounded `D'` `±1`-bias and `0/1`-prob bounds |
| Forrelation quantum algorithms & Eq. (13) | `paper.md:322–330` | `forrelationQueryAlg₁_acceptProb`, `forrelationQueryAlg₂_acceptProb`, `expect_forrelation_uniform` | `QuantumForrelation.lean` | Proved | `n : ℕ`, `Cslib.Quantum.run` | 1-query `(1 + φ)/2` and 2-query `φ²` |
| Proposition 6.1 & Eqs. (14)–(16) | `paper.md:333–375` | `prop_6_1_forrelation_lower_bound` | `QuantumForrelation.lean` | Proved | `n ≥ 1` (`N = 2^n ≥ 2`) | `E[φ(B_τ)] ≥ ε / 4` (holds already for `N ≥ 2`) |
| Equation (2) & Main Separation | `paper.md:40`, §1 | `eq_2_quantum_rounded_advantage_ge`, `oracle_separation_forrelation_exists` | `QuantumForrelation.lean` | Proved | `n ≥ 1` | Unconditional `D'` separating 1-query `BQP` & `AC⁰` |
| Non-vacuity witness | — | `nonvacuity_witness_n2` | `QuantumForrelation.lean` | Proved | `n = 2` (`N = 4`, `2N = 8`) | Explicit depth-2, size-2 circuit + `D'` |

## Formalization Notes

During formal verification of `paper.md` (Theory of Computing 18(17),
2022, `doi:10.4086/toc.2022.v018a017`), four localized constant factors in intermediate statements
and proof displays differed from their exact values; in each case, the paper's main asymptotic
separation (Equations (1)–(2)) holds unconditionally once the exact constants are tracked. Every
discrepancy below is accompanied by a compiling counterexample theorem and its sharp repair, proved
under standard Lean axioms.

1. **Proposition 3.5 (`paper.md:133`) — missing dimension factor `N`**:
   The literal statement writes `E[‖B_τ‖²] = E[τ]` for an `N`-dimensional standard Brownian motion
   (and similarly uses `E[‖x_τ‖²] = E[τ]` in Equation (14), `paper.md:347`, without multiplying
   by `1 / N`), whereas each of the `N` independent coordinates contributes `E[τ]`, giving the
   exact identity `E[‖B_τ‖²] = N · E[τ]`.
   - Counterexample: `Papers.toc_v018a017.counterexample_prop_3_5_literal` (`N = 2`, `τ ≡ 1`,
     giving `E[‖B_τ‖²] = 2 ≠ 1 = E[τ]`).
   - Sharp repair: `Papers.toc_v018a017.prop_3_5_repaired` (`E[‖B_τ‖²] = |ι| · E[τ]`). In
     Proposition 6.1 (`prop_6_1_forrelation_lower_bound`), the factor `N = 2^n` cancels the `1 / N`
     prefactor in `φ(x, y) = (1 / N) ⟨x, H_N y⟩`, recovering the exact identity `E[φ(B_τ)] = E[τ]`.

2. **Theorem 3.6 / Equation (5) (`paper.md:149`) — missing factor `1 / 2` in Dynkin's generator**:
   Equation (5) writes the second-order generator without the factor `1 / 2` (though the factor
   `1 / 2` is present in the subsequent application in Theorem 4.4's proof).
   - Counterexample: `Papers.toc_v018a017.counterexample_thm_3_6_literal_missing_half` (`N = 1`,
     `f(x) = ‖x‖²`, `τ ≡ 1`, giving `E[f(B_τ)] = 1` vs. unhalved generator integral `2`).
   - Sharp repair: `Papers.toc_v018a017.thm_3_6_dynkin_repaired`, using `brownianGenerator K f`
     with the standard factor `1 / 2`.

3. **Proposition 3.7 (`paper.md:155`) — missing factor `2` in the two-sided running-maximum tail**:
   Proposition 3.7 states `Pr[sup_{0 ≤ s ≤ t} |B_s| ≥ a t] ≤ exp(-a² t / 2)` without a factor of
   `2` (whereas Equation (16), `paper.md:371`, includes the factor `2` in `2 exp(-1 / (4ε))`). The
   one-sided bound holds with constant `1`, while the two-sided bound requires constant `2`.
   - Counterexample: `Papers.toc_v018a017.counterexample_prop_3_7_literal` (`a = 1 / 8`, `t = 8`,
     proving `exp(-1 / 16) < 16 / 17 < 24 / 25 < P(∃ s ≤ 8, 1 ≤ |W_s|)` via optional stopping on
     the cosine-exponential martingale `cos(W_t) exp(t / 2)`).
   - Sharp repairs: `Papers.toc_v018a017.prop_3_7_one_sided` (`≤ exp(-a² t / 2)`) and
     `Papers.toc_v018a017.prop_3_7_two_sided_repaired` (`≤ 2 exp(-a² t / 2)`).

4. **Theorem 4.4 (`paper.md:254`, `paper.md:277–283`) — constant `4 ε γ L` vs. literal `2 ε γ L`**:
   In the proof of Theorem 4.4 at box radius `r = 1 / 2`, combining the `1 / 2` generator prefactor,
   the factor `4 = (1 - 1/2)⁻²` from Lemma 4.3 (`∂_{ij} f(x) = 4 E_{ρ ~ R_x}[f̂_ρ({i, j})]`), and
   the factor `2` converting the ordered double sum `∑_{i ≠ j}` to unordered pairs `∑_{|S| = 2}`
   gives `(1 / 2) · 4 · 2 = 4`, yielding the sharp bound `4 ε γ L` (and in general
   `(1 - r)⁻² ε γ L` on `[-r, r]^N`). Both intermediate lines in the paper's proof display
   (`paper.md:277` and `paper.md:280`) drop a factor of `2`.
   - Counterexamples: `Papers.toc_v018a017.counterexample_thm_4_4_line280` (`N = 2`,
     `f(x₁, x₂) = x₁ x₂`, where `∑_{i ≠ j} |f̂({i, j})| = 2 > 1 = ∑_{|S| = 2} |f̂(S)|`) and
     `Papers.toc_v018a017.counterexample_thm_4_4_line277` (`N = 7`, `f = 2 · AND₇ - 1` at
     `x = (1/2, ..., 1/2)`, where `L = 3 / 4` across all restrictions while the generator sum
     `(1 / 2) ∑_{i ≠ j} |∂_{ij} f(x)| = 5103 / 2048 > 3 / 2 = 2 L`).
   - Sharp repairs: `Papers.toc_v018a017.thm_4_4_general` (`≤ (1 - r)⁻² ε γ L`) and
     `Papers.toc_v018a017.thm_4_4_repaired` (`≤ 4 ε γ L` at `r = 1 / 2`), which flows cleanly
     into Equations (1) and (12) (`classical_ac0_continuous_advantage_le` and
     `classical_ac0_rounded_advantage_le`) and the Main Separation Theorem
     `oracle_separation_forrelation_exists`.
