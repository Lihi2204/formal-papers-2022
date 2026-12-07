# Formalization of `arXiv:2203.05017v1`: *Asymmetric Duffing oscillator: jump manifold and border set*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Kyzioł and Andrzej Okniński, *Asymmetric Duffing oscillator: jump manifold and border set*, `arXiv:2203.05017v1` (2022-03-06), published in *Nonlinear Dynamics and Systems Theory* 23 (1) (2023) 46–57, compiled from `Duffing1-2-3-v6b.tex`.

## Formalization Notes

The notes below record verified mathematical statement discrepancies identified while formalizing `Duffing1-2-3-v6b.tex` (`arXiv:2203.05017v1`, Jan Kyzioł and Andrzej Okniński, *Asymmetric Duffing oscillator: jump manifold and border set*), together with compiling Lean 4 counterexamples and amended formulations. Minor notational and caption rounding differences are summarized separately in [`README.md`](README.md).

### 1. Omitted $c_5$ Coefficient in Table 1 (, lines 154–155)

- **Compiled source**: In Section 2, Table 1 (, `Duffing1-2-3-v6b.tex`, lines 154–155) prints the row `$c_6 = -15\gamma^2 F_0$` twice and omits the coefficient `$c_5$` of `$A_0^5$` in the degree-9 polynomial `f(\Omega, A_0; \gamma, \zeta, F, F_0) = \sum_{k=0}^9 c_k A_0^k = 0` (`Eq. (\ref{A0})`).
- **True expression**: Eliminating `A_1^2` from `(\ref{1d})` and `(\ref{1e})` gives
  $$c_5 = 4\gamma\Omega^4 + 16\gamma\zeta^2\Omega^2.$$
- **Compiling witness & repair**: [`Defs.lean`](Papers/arxiv_2203_05017/Defs.lean) formalizes the literal printed polynomial as `table1PrintedPolyA0` and proves `Papers.arxiv_2203_05017.erratum_table1_c5_counterexample` at the positive-parameter steady-state solution `(Ω, A₀, A₁, γ, ζ, F, F₀) = (1, 1, 2, 1, 6, 26, 7)`:
  - `ImplicitSteadyState 1 1 2 1 6 26 7` holds, and the corrected polynomial evaluates to `steadyFn 1 1 1 6 26 7 = 0`;
  - omitting `c₅` yields `(table1PrintedPolyA0 1 1 6 26 7).eval 1 = -580 ≠ 0`.
  `steadyPolyA0` restores `c₅` (`coeff_steadyPolyA0_five`) and recovers the exact equivalence `exists_implicitSteadyState_iff_steadyFn_eq_zero`.

### 2. Inverted Coefficient in Eq. `(\ref{A_0})` (Section 3, lines 221–223)

- **Compiled source**: In Section 3, `Eq. (\ref{A_0})` (`Duffing1-2-3-v6b.tex`, lines 221–223) writes
  $$\frac{1}{45 F^2 \gamma^2} A_0^2 = 16\zeta^2 X^3 + 64\zeta^4 X^2 + (9\gamma F^2 + 80\zeta^6)X + 15\gamma F^2\zeta^2 + 32\zeta^8$$
  with `X = \Omega^2`.
- **True expression**: Eliminating `F_0` via `(\ref{F_0})` from `(\ref{3a})` and `(\ref{3c})` yields `45 F^2 \gamma^2 A_0^2` on the left-hand side (`45 F^2 \gamma^2` was inverted).
- **Compiling witness & repair**: [`SingularPoints.lean`](Papers/arxiv_2203_05017/SingularPoints.lean) proves `Papers.arxiv_2203_05017.erratum_eq_A0_counterexample` at the strictly positive-parameter algebraic solution `(X, A₀, γ, ζ, F, F₀) = (-1/2, 1/2, 4/3, 1, 1, 2/3)` of `(\ref{F_0})`, `(\ref{3a})`, `(\ref{3c})`, and `(\ref{X})` (all of `A₀, γ, ζ, F, F₀ > 0`; `X < 0` is algebraically inherent because `singularQuarticX > 0` for all `X ≥ 0`):
  - `singularA0TrueLHS A₀ γ F = 20 = singularA0RHS X ζ γ F`, whereas `singularA0PrintedLHS A₀ γ F = 1 / 320 ≠ 20`.
  `singularA0True_of_branch` proves the corrected identity `45 F^2 \gamma^2 A_0^2 = \mathrm{RHS}`, and `no_singularPoint_of_ne_zero` confirms that Section 3's final conclusion (no real singular points for `\gamma \ne 0, F \ne 0, F_0 \ne 0`) holds unconditionally.

### 3. Sufficiency of the Projected Jump Manifold `\mathcal{J}_\perp` (, lines 312–315)

- **Compiled source**: In Section 4.1 (`Duffing1-2-3-v6b.tex`, lines 312–315), immediately after defining the projection `\mathcal{J}_\perp(\gamma, \zeta, F, F_0) = \{(\gamma, \zeta, F, F_0) : \exists A_0,\, J(A_0; \gamma, \zeta, F, F_0) = 0\}`, the paper states: *"for any set of parameters `\gamma, \zeta, F, F_0` belonging to `\mathcal{J}_\perp` there is a jump in dynamical system `(\ref{AsymDuffing})`."*
- **True behavior**: Because `J(A_0; \gamma, \zeta, F, F_0)` has odd degree `21` in `A_0` (with leading coefficient `4000\gamma^7\zeta^2` and constant term `8\zeta^2 F_0^7`), every tuple with `\gamma > 0, \zeta \ne 0, F_0 > 0` admits a real root `A_0 < 0` and therefore lies in `\mathcal{J}_\perp` (`mem_jumpManifoldProjected_of_pos`). However, for `\gamma > 0, F \ne 0, F_0 > 0`, physical steady states require `A_0 > 0` and `\gamma A_0^3 < F_0`, and Eq. `(\ref{Sol2})` additionally requires `\Omega^2 \ge 0` (in fact `\Omega^2 > 0`).
- **Compiling witness & repair**: [`JumpProjection.lean`](Papers/arxiv_2203_05017/JumpProjection.lean) proves `Papers.arxiv_2203_05017.erratum_jumpManifoldProjected_counterexample` at the paper's benchmark parameters with `F_0 = 8`, namely `(γ, ζ, F, F₀) = (783/10000, 25/1000, 1/10, 8)`:
  - `(783/10000, 25/1000, 1/10, 8) ∈ jumpManifoldProjected` (via odd-degree root existence),
  - yet `jumpFn A₀ > 0` for all `A₀ ≥ 0` (`no_jumpPoint_benchmark_F0_8`), so zero real jump points (`IsJumpPoint`) and zero physical jump points (`IsPhysicalJumpPoint`) exist.
  `jumpManifoldProjectedPhysical` restricts `\mathcal{J}_\perp` to roots `A_0` where `jumpFreqDen A₀ γ F₀ ≠ 0` and `0 ≤ jumpFreqSq A₀ γ F F₀`, establishing the exact equivalence `mem_jumpManifoldProjectedPhysical_iff_exists_physicalJumpPoint` for `\gamma > 0, F \ne 0, F_0 > 0`.

### 4. Truncated Border-Point Threshold in `(0.0920, 0.7385)` (Subsection 4.1.1, lines 334–339)

- **Compiled source**: In Subsection 4.1.1 (, `Duffing1-2-3-v6b.tex`, lines 334–339), the paper lists the border points rounded to four decimal digits as `F_0^{(1)} = 0`, `F_0^{(2)} = 0.0920`, `F_0^{(3)} = 0.7385`, `F_0^{(4)} = 6.5321` and asserts that for `F_0 \in (0.0920, 0.7385)` there are four vertical tangencies.
- **True behavior**: As computed to six decimal digits in Subsection 4.2 (lines 505–507), the actual critical border points are `F_0^{(2)} \approx 0.092075`, `F_0^{(3)} \approx 0.738510`, and `F_0^{(4)} \approx 6.532092` (certified in [`BorderPoints.lean`](Papers/arxiv_2203_05017/BorderPoints.lean) by `exists_borderPoint_F0_2`, `exists_borderPoint_F0_3`, and `exists_borderPoint_F0_4`). Truncating `0.092075` downward to `0.0920` includes parameters such as `F_0 = 0.09205` strictly below `F_0^{(2)}` that exhibit only **two** vertical tangencies rather than four.
- **Compiling witness & repair**: [`ResponseRegimes.lean`](Papers/arxiv_2203_05017/ResponseRegimes.lean) proves `Papers.arxiv_2203_05017.erratum_four_jumps_band_counterexample` at `F₀ = 9205 / 100000 ∈ (0.0920, 0.7385)` via `benchmark_exact_two_jumps_low_band`, showing that four strictly ordered jump points cannot exist there. The sharp multiplicity classifications `benchmark_exact_two_jumps_low_band`, `benchmark_exact_four_jumps_mid_band`, `benchmark_exact_two_jumps_high_band`, and `benchmark_no_jumps_above_border` hold on `(0, 0.092074]`, `[0.092077, 0.73850]`, `[0.73852, 6.53208]`, and `[6.5321, ∞)`, respectively.

### 5. Truncated Lower Endpoint in the `(0.301, 0.429)` Five-Solution Band (Subsection 4.3, line 616)

- **Compiled source**: In Subsection 4.3 (, `Duffing1-2-3-v6b.tex`, lines 600–604 and 616), after reporting equal-frequency double-tangency crossings at `F_0 = 0.301007` and `F_0 = 0.429166`, the paper concludes: *"for `F_0 \in (0.301, 0.429)` equation `(\ref{A0})` has five solutions."*
- **True behavior**: Truncating `0.301007` downward to `0.301` admits values such as `F_0 = 0.301005` strictly inside `(0.301, 0.429)` yet below the actual lower double-tangency crossing near `0.30100722` (certified in `exists_equal_freq_jumps_near_0_301`). At `F_0 = 0.301005`, Eq. `(\ref{A0})` admits at most three real roots for every real frequency `\Omega`.
- **Compiling witness & repair**: [`SolutionBandCounterexample.lean`](Papers/arxiv_2203_05017/SolutionBandCounterexample.lean) proves `Papers.arxiv_2203_05017.steadyFn_301005_at_most_three_roots` and `Papers.arxiv_2203_05017.erratum_five_steadyStates_band_counterexample`, showing that at `F₀ = 301005 / 1000000` no frequency `Ω : ℝ` admits four or five strictly ordered real roots of `steadyFn`. The sharp amended theorem `Papers.arxiv_2203_05017.exists_five_steadyStates_on_band` in [`SolutionMultiplicity.lean`](Papers/arxiv_2203_05017/SolutionMultiplicity.lean) establishes both existence of `Ω > 0` with five strictly ordered steady-state solutions and exact-five completeness across `[0.301008, 0.429165]`.

## Source & Attribution

- **Title**: *Asymmetric Duffing oscillator: jump manifold and border set*
- **Author(s)**: Jan Kyzioł, Andrzej Okniński
- **Copyright**: Copyright © 2022 Jan Kyzioł, Andrzej Okniński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.05017 (`arXiv:2203.05017`); Nonlinear Dynamics and Systems Theory 23 (1) (2023) 46-57
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems are formalized inside `namespace Papers.arxiv_2203_05017` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using no additional axioms or external axiomatized theorems. They build on Mathlib's polynomial/resultant/calculus library and `PaperLib.Analysis.Real.CardanoCubic` (`Real.signedCbrt`, `Real.cardanoRoot`).

### Scope notes and source discrepancies

1. **Multiplicity regimes in Subsections 4.1.1 and 4.3**: Exact jump-point multiplicity completeness is certified across all non-border parameter bands of Subsection 4.1.1 at `(γ, ζ, F) = (0.0783, 0.025, 0.1)`: exact two lower-lobe jump points on `(0, 0.092074]` (`benchmark_exact_two_jumps_low_band`), exact four jump points (two lower-lobe, two upper-lobe) on `[0.092077, 0.73850]` containing `[0.0921, 0.7385]` (`benchmark_exact_four_jumps_mid_band`), exact two upper-lobe jump points on `[0.73852, 6.53208]` containing `[0.7386, 6.5320]` (`benchmark_exact_two_jumps_high_band`), and zero jump points on `[6.5321, ∞)` (`benchmark_no_jumps_above_border`), complementing the rigorous border-point enclosures in `BorderPoints.lean`. Exact completeness is likewise proved for the four Table 3 jump points at `F₀ = 0.4` (`Table3JumpPoints.lean`), across the five-solution band `[0.301008, 0.429165]` (`SolutionMultiplicity.lean`), and at `(Ω, F₀) = (0.67, 0.4)` and `(0.1, 0.4)` (`SolutionBenchmarks.lean`).
2. **Figures and empirical plots**: The arXiv source directory the source archive includes `Fig1.pdf`, `Fig3.pdf`, `Fig4__2.pdf`, and `Fig5.pdf`–`Fig10.pdf` (commented-out `.eps` drafts in `Duffing1-2-3-v6b.tex` are inactive). All algebraic loci and amplitude-frequency response figures (`Fig1.pdf`, `Fig3.pdf`, `Fig4__2.pdf`, `Fig5.pdf`–`Fig9.pdf`) are represented faithfully on the equational objects (`steadyFn`, `steadyFnA1`, `jumpFn`, `borderSet`) and certified through our regime, border-point, Table 3, and five-solution theorems. `Fig10.pdf` is a numerical time-domain bifurcation diagram of ODE `(1)` illustrating empirical stability branches whose endpoints align with the Table 3 critical frequencies certified in [`Table3JumpPoints.lean`](Papers/arxiv_2203_05017/Table3JumpPoints.lean).
3. **Minor notation and rounding conventions**:
   - Lines 200, 422, and 434 write `\delta^2` / `\delta_*` for the linear damping coefficient `\zeta^2` / `\zeta_*` introduced in Eq. `(AsymDuffing)`; `SingularPoints.lean` uses `ζ` throughout.
   - Figure captions in `Duffing1-2-3-v6b.tex` round `F₀^(2) ≈ 0.092075`, `F₀^(4) ≈ 6.532092`, `0.301007`, and `0.429166` to `0.092`, `6.532`, `0.301`, and `0.429`. Where those rounded endpoints appear in interval multiplicity claims (lines 334–339 and 616), see items 4–5 of `## Formalization Notes`.
4. **Verified mathematical discrepancies**: Five mathematical statement discrepancies in `Duffing1-2-3-v6b.tex` (Table 1 omitting `c₅`, Eq. `(A_0)` inverting `45 F² γ²`, sufficiency of the projected locus `𝒥_⊥` in Section 4.1, the truncated four-jump interval `(0.0920, 0.7385)` in Subsection 4.1.1, and the truncated five-solution interval `(0.301, 0.429)` in Subsection 4.3) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2203_05017/Defs.lean) | Secs. 1–2 (`AsymDuffing`, `1a1b1c`, `1d1e`, `A0`, Table 1, `A1-a`, `A1-b`) | `IsAsymDuffingSol`, `HarmonicBalanceEqs`, `ImplicitSteadyState`, `steadyPolyA0`, `steadyFn`, `cardanoA0`, `steadyFnA1`, `erratum_table1_c5_counterexample` |
| [`SingularPoints.lean`](Papers/arxiv_2203_05017/SingularPoints.lean) | Sec. 3 (`3a3b3c`, `factor`, `F_0`, `X`, `A_0`) | `IsSingularPoint`, `deriv_steadyFn_omega`, `singularF0Branch`, `singularQuarticX`, `no_singularPoint_of_ne_zero`, `erratum_eq_A0_counterexample` |
| [`JumpManifold.lean`](Papers/arxiv_2203_05017/JumpManifold.lean) | Sec. 4.1 (`J1J2`, `Sol1`, Table 2, `Sol2`) | `IsJumpPoint`, `IsPhysicalJumpPoint`, `jumpPolyA0`, `jumpFn`, `jumpFreqSq`, `isJumpPoint_iff_jumpFn_and_sol2` |
| [`JumpProjection.lean`](Papers/arxiv_2203_05017/JumpProjection.lean) | Sec. 4.1 (`Jm`, `Jm_projected`, large-`F₀`) | `jumpManifold`, `jumpManifoldProjected`, `jumpManifoldProjectedPhysical`, `mem_jumpManifoldProjected_of_pos`, `no_jumpPoint_of_large_F0`, `erratum_jumpManifoldProjected_counterexample` |
| [`BorderSets.lean`](Papers/arxiv_2203_05017/BorderSets.lean) | Subsec. 4.2 (`R1`, `R2`, `F₀^(1) = 0`, `F^(1) = 0`) | `jumpResultant`, `borderSet`, `jumpSylvesterMatrix`, `mem_borderSet_iff_exists_complex_multiple_root`, `mem_borderSet_F0_zero`, `mem_borderSet_F_zero` |
| [`BorderPoints.lean`](Papers/arxiv_2203_05017/BorderPoints.lean) | Subsecs. 4.1.1, 4.1.2, 4.2 (`F₀^(2..4)`, `F^(2..4)`, `A₀ ≈ 1.238340`) | `exists_borderPoint_F0_2`, `exists_borderPoint_F0_3`, `exists_borderPoint_F0_4`, `exists_borderPoint_F_2`, `exists_borderPoint_F_3`, `exists_borderPoint_F_4` |
| [`ResponsePhysicality.lean`](Papers/arxiv_2203_05017/ResponsePhysicality.lean) | Subsec. 4.1.1 (positive-branch physicality) | `jumpFreqSq_pos_of_small_damping`, `exists_physicalJumpPoint_of_benchmark_pos_root` |
| [`BernsteinCertificates.lean`](Papers/arxiv_2203_05017/BernsteinCertificates.lean) | Shared 1D/2D Bernstein positivity & root-count calculus | `lEval`, `lEval2D`, `lHomShiftFast`, `lHomShift2DFast`, `lEval_pos_Icc`, `lEval2D_pos_Icc`, `lDeriv1`, `at_most_two_roots_of_convex_dip` |
| [`RegimeCertificates.lean`](Papers/arxiv_2203_05017/RegimeCertificates.lean) | Subsec. 4.1.1 (lobe exclusion & at-most-2 certificates) | `jctRows`, `lowBand_upperLobe_no_jump`, `highBand_lowerLobe_no_jump`, `lowerLobe_at_most_two_jumps`, `upperLobe_at_most_two_jumps` |
| [`ResponseRegimes.lean`](Papers/arxiv_2203_05017/ResponseRegimes.lean) | Subsec. 4.1.1 (exact 2/4/2 multiplicity bands & formalization note) | `benchmark_two_jumps_low_band`, `benchmark_four_jumps_mid_band`, `benchmark_two_jumps_high_band`, `benchmark_exact_two_jumps_low_band`, `benchmark_exact_four_jumps_mid_band`, `benchmark_exact_two_jumps_high_band`, `erratum_four_jumps_band_counterexample` |
| [`NoJumpRegime.lean`](Papers/arxiv_2203_05017/NoJumpRegime.lean) | Subsec. 4.1.1 (`F₀ > F₀^(4)` no-jump regime) | `benchmark_no_jumps_above_border` |
| [`Table3JumpPoints.lean`](Papers/arxiv_2203_05017/Table3JumpPoints.lean) | Subsec. 4.1.1, Table 3 (`F₀ = 0.4`) | `benchmark_table3_four_jumps`, `benchmark_table3_exact_four_jumps` |
| [`SolutionMultiplicity.lean`](Papers/arxiv_2203_05017/SolutionMultiplicity.lean) | Subsec. 4.3 (crossings & exact 5-solution band) | `exists_equal_freq_jumps_near_0_301`, `exists_equal_freq_jumps_near_0_429`, `exists_five_steadyStates_on_band` |
| [`SolutionBandCounterexample.lean`](Papers/arxiv_2203_05017/SolutionBandCounterexample.lean) | Subsec. 4.3 (`F₀ = 0.301005` formalization note witness) | `steadyFn_301005_at_most_three_roots`, `erratum_five_steadyStates_band_counterexample` |
| [`SolutionBenchmarks.lean`](Papers/arxiv_2203_05017/SolutionBenchmarks.lean) | Subsec. 4.3 (`(Ω, F₀) = (0.67, 0.4)` and `(0.1, 0.4)`) | `benchmark_five_steadyStates_at_0_67`, `benchmark_unique_steadyState_at_0_1` |
