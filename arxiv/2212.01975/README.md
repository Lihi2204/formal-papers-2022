# Formalization of `arXiv:2212.01975`: Sojourn Times of Markov Symmetric Processes in Continuous Time

## Source & Attribution

- **Title**: *Sojourn times of Markov symmetric processes in continuous time*
- **Author(s)**: E. A. Pechersky, E. L. Presman, A. A. Yambartsev
- **Copyright**: Copyright © 2022 E. A. Pechersky, E. L. Presman, A. A. Yambartsev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.01975 (`arXiv:2212.01975`, `1DCase_v20_2nd_revision.tex`, 2022-12-04); arXiv math.PR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2212_01975` compile with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom or megatheorem axioms.

The formalization covers every compiled definition, lemma, proposition, theorem, remark, and explicit calculation in `1DCase_v20_2nd_revision.tex` (Sections 2–5 and Appendices 1–3, including Figures 1–3):

- **Section 2 (Model, Stationary Distribution, Embedded Chain)**: Continuous-time Markov generator `birthDeathQ`, detailed balance and uniqueness of `stationaryProb`, harmonic-sum concentration `π^N({1, …, h(N)}) → 1` (`stationary_detailedBalance_and_concentration`, Theorem 2.2), and the embedded discrete-time random walk `embeddedProbMatrix` with invariant distribution `embeddedStationaryProb`.
- **Sections 3 & 4.1 (Scaling and Single-Point LLN)**: Uniformized Markov jump process construction (`birthDeathJumpProcess`), uniform density of scaled step paths in `C[0, T]` (`continuousOn_mem_closure_stepPaths`), and the single-point Law of Large Numbers (`tendsto_singlePoint_lln`, `tendsto_singlePoint_lln_sSup`, Theorem 4.1), including a repaired jump-intensity bound replacing the Section 4.1 remark `𝔼(J^N(T)) ≤ NT` (`birthDeathQ_departureRate_gt_N`).
- **Section 4.2 (Borovkov–Pechersky Theorem & Stationary LLN)**: Self-contained proof of the Borovkov–Pechersky integral-functional convergence theorem (`borovkovPechersky_integral_tendstoInDistribution`, Theorem 4.4), FDD integral convergence (`tendsto_stationary_fdd_integral`, Lemma 4.5), almost-sure càdlàg measurability in `SkorokhodSpace ℝ` (`aemeasurable_toSkorokhodPath`), and the stationary Law of Large Numbers in both integral and `SkorokhodSpace ℝ` forms (`tendstoInDistribution_stationary_integral`, `tendstoInDistribution_stationary_skorokhod`, Theorem 4.3), instantiated on `birthDeathJumpProcess` (`stationary_lln_witness`).
- **Sections 5–5.3 & Appendix 1 (LDP Definitions, Fleming Semigroup, Comparison Principle)**: Local and pathwise LDP definitions (`HasLocalLDP`, `HasPathLDP`, equivalence with `TauCeti.Probability.HasLDP`), uniform convergence of the Fleming generator (`tendsto_uniform_flemingGeneratorN`, `tendsto_uniform_flemingGeneratorN_Icc`), exponential compact containment (`exponentialCompactContainment`), formal counterexamples to the literal Appendix 1 viscosity supersolution and comparison statements (`not_exists_literalViscositySupersolution`, `exists_C1Zero_comparison_counterexample`), and a sharp repaired comparison principle (`repairedComparisonPrinciple`, `repairedComparisonPrinciple_of_locallyLipschitzAtZero`) with non-vacuous witnesses.
- **Sections 5.4–5.5 & Appendices 2–3 (Legendre Duality, Nisio Semigroups, Rate Function, Optimal Paths)**: Exact Fenchel–Young duality and superlinear coercivity (`fenchel_young_lagrangian`, `abs_mul_le_lagrangian_add`), deterministic and relaxed Nisio semigroups, counterexample/repair for Appendix 2 Def 8.1 (`literal_def8_1_abs_typo_counterexample`), full proofs of Feng–Kurtz Conditions 8.9 (1)–(5) and 8.11 (`cond8_9_1`–`cond8_9_5`, `cond8_11`), Tonelli lower semicontinuity and Arzelà–Ascoli sublevel compactness (`isGoodRateFunction_pathRateFunctional`, `isGoodRateFunction_pathRateFunctionalIcc`), explicit identification of `rateFunctional` with the `(5.19)` integral (`rateFunctional_eq_intervalIntegral_paperIntegrand`), solution of the Hamiltonian ODEs across all five boundary regimes (`optimalPath`), global optimality (`optimalPath_le_rateFunctional`), and Figure 2–3 numerical witnesses (`fig2_witnesses`, `fig3_witnesses`).

Note on Section 5.5's prose citation of the general Feng–Kurtz generator-to-LDP theorem (Theorem 6.14 in Feng–Kurtz 2006) and Bermolen et al. (2022, Theorem 3.1): the paper states no formal theorem environment asserting a pathwise LDP for `ξ^N`; all four concrete verification conditions (Steps 1–4) and the explicit good rate function and variational formulas are formally proved here under standard Lean axioms, without formalizing or axiomatizing the external Feng–Kurtz monograph proof bridging abstract Fleming/Nisio semigroups to `HasPathLDP`.

All statement discrepancies between the literal source text and the formalizations are documented with formal counterexamples and repairs in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv-2212.01975.lean`](Papers/arxiv_2212_01975/) | Top-level export module importing all ten submodules |
| [`Defs.lean`](Papers/arxiv_2212_01975/Defs.lean) | Core definitions (`birthDeathQ`, `stationaryProb`, `scaledGen`, `flemingGeneratorN`, `hamiltonian`, `hamiltonianBdry`, `C1Zero`, `lagrangian`, `rateFunctional`) and `@[simp]` / `_def` APIs |
| [`Stationary.lean`](Papers/arxiv_2212_01975/Stationary.lean) | Detailed balance, uniqueness, harmonic concentration (Theorem 2.2), embedded chain (Section 2.2), and `N = 4` witnesses |
| [`SinglePointLLN.lean`](Papers/arxiv_2212_01975/SinglePointLLN.lean) | Canonical CTMC construction, step-path density, single-point LLN (Theorem 4.1), and `§4.1` jump-rate counterexample |
| [`BorovkovPechersky.lean`](Papers/arxiv_2212_01975/BorovkovPechersky.lean) | Borovkov–Pechersky integral-functional convergence theorem (Theorem 4.4) |
| [`SkorokhodPaths.lean`](Papers/arxiv_2212_01975/SkorokhodPaths.lean) | Càdlàg regularity and `AEMeasurable` lifting into `ProbabilityTheory.SkorokhodSpace ℝ` |
| [`StationaryLLN.lean`](Papers/arxiv_2212_01975/StationaryLLN.lean) | FDD integral convergence (Lemma 4.5) and stationary LLN (Theorem 4.3) with witness |
| [`FlemingViscosity.lean`](Papers/arxiv_2212_01975/FlemingViscosity.lean) | LDP definitions (Definitions 5.2 and 5.3), Fleming generator convergence, compact containment, and Appendix 1 comparison disproofs and repair |
| [`ControlAndLegendre.lean`](Papers/arxiv_2212_01975/ControlAndLegendre.lean) | Legendre duality (Section 5.4), Nisio semigroups, Def 8.1 disproof, and Conditions 8.9 & 8.11 |
| [`RateFunctional.lean`](Papers/arxiv_2212_01975/RateFunctional.lean) | Tonelli lower semicontinuity, Arzelà–Ascoli compactness (`IsGoodRateFunction`), and equation (5.19) integrand identity |
| [`HamiltonianPaths.lean`](Papers/arxiv_2212_01975/HamiltonianPaths.lean) | Hamiltonian ODEs, all five Appendix 3 parabolic extremal regimes, global optimality, and Figures 2–3 witnesses |

## Verification

Verified on a single clean commit with zero warnings and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2212_01975'
lake exe axioms --module 'Papers.arxiv_2212_01975'
```

## Formalization Notes

This document records statement discrepancies and typographical issues identified while formalizing E. A. Pechersky, E. L. Presman, and A. A. Yambartsev, *"Sojourn times of Markov symmetric processes in continuous time"* (`arXiv:2212.01975`, `1DCase_v20_2nd_revision.tex`). Every substantive mathematical discrepancy is paired with a formal counterexample and repaired statement inside `namespace Papers.arxiv_2212_01975` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 4.1: Maximal Jump Intensity Remark (`\mathbb{E}(J^N(T)) \le N T`)

- **Source location**: `1DCase_v20_2nd_revision.tex:410-411`, `:419`, and Remark at `:423-425` (`arXiv:2212.01975`).
- **Source statement**: The proof of Theorem 4.1 and the concluding Remark state that `\mathbb{E}(J^N(T)) \le N T` because *"the intensity of the jumps is maximal near the boundary on 1"*, yielding the deviation bound `T / (\varepsilon^2 N)`.
- **Discrepancy**: For every interior state `m \in \{2, \ldots, N - 1\}`, the process jumps both upward and downward at rate `\lambda m` (`1DCase_v20_2nd_revision.tex:248`, `:327`), so the total departure rate is `R_m = 2 \lambda m`, whereas at the upper boundary `m = N` the departure rate is `R_N = \lambda N`. Thus for any `N \ge 3` and `\lambda > 0`, the interior state `m = N - 1` has strictly larger departure rate `2 \lambda (N - 1) > \lambda N` (for instance, at `N = 4, \lambda = 1`, `R_3 = 6 > 4 = R_4`), and the bound `N T` also omits the rate parameter `\lambda`. (In addition, line 396 writes `|\gamma^N - \gamma| < \varepsilon` instead of `\varepsilon / 2`, and Section 4.2 line 500 writes `y \ge x` instead of `y \ge a`.)
- **Formal counterexamples & repair (`SinglePointLLN.lean`)**:
  - `Papers.arxiv_2212_01975.birthDeathQ_departureRate_four` proves `departureRate (birthDeathQ 4 1) 2 = 6 > 4 = departureRate (birthDeathQ 4 1) 3`.
  - `Papers.arxiv_2212_01975.birthDeathQ_departureRate_gt_N` proves `departureRate (birthDeathQ N lam) ⟨N - 1, _⟩ < departureRate (birthDeathQ N lam) ⟨N - 2, _⟩` for all `N \ge 3` and `lam > 0`.
  - The formalization repairs the bound using the true maximal jump rate `2 \lambda N`, proving `probReal_uniformDeviation_init_le` (`32 \lambda T / (\varepsilon^2 N)`) via uniformized coupling and Doob's `L^2` maximal inequality, which establishes Theorem 4.1 (`tendsto_singlePoint_lln` and `tendsto_singlePoint_lln_sSup`) intact.

---

### 2. Section 5: Pathwise LDP Definition (Definition 5.3)

- **Source location**: `1DCase_v20_2nd_revision.tex:564-570` (`arXiv:2212.01975`).
- **Source statement**: Definition 5.3 writes `I : \mathbf{C}_1[0, T] \to (0, \infty]` and takes `\limsup_{T \to \infty} \frac{1}{N} \ln \mathbf{P}(\xi^N(\cdot) \in \mathbb{B})` and `\liminf_{T \to \infty}` over measurable subsets `\mathbb{B} \subseteq \mathbf{C}_1[0, T]`.
- **Discrepancy**:
  1. The rate functional takes the value `0` on law-of-large-numbers paths (as noted at line 540 and in Definition 5.2 at line 548), so its codomain is `[0, \infty]` rather than `(0, \infty]`.
  2. The asymptotic parameter is `N \to \infty` rather than `T \to \infty`.
  3. Because the jump trajectories `\xi^N` lie in `\mathbf{D}[0, T]` rather than `\mathbf{C}_1[0, T]`, measurable sets `\mathbb{B}` and topological closures/interiors are taken on the ambient path space rather than inside `\mathbf{C}_1[0, T]`.
- **Formalization (`FlemingViscosity.lean`)**: `HasPathLDP` uses `[0, \infty]`, `atTop` in `N`, and Borel sets in the ambient path space, proved equivalent to `TauCeti.Probability.HasLDP` in `hasPathLDP_iff_hasLDP`.

---

### 3. Section 5.1: Limiting Operator Formula (5.7)

- **Source location**: `1DCase_v20_2nd_revision.tex:614` (`arXiv:2212.01975`).
- **Source statement**: Prints `\exp\{-\frac{\ed \gamma}{\ed \gamma}(\gamma)\}` in the second exponential of `\mathcal{H}f(\gamma)`.
- **Discrepancy**: Typographical misprint for `-\frac{\ed f}{\ed \gamma}(\gamma)`, as shown by the preceding line and the identification `H(\gamma, \frac{\ed f}{\ed \gamma}(\gamma))` on the right-hand side of the limiting operator formula (5.7).
- **Formalization (`Defs.lean`, `FlemingViscosity.lean`)**: `limitingOp` uses `derivWithin f (Set.Icc 0 1)` in both exponentials, matching `tendsto_uniform_flemingGeneratorN`.

---

### 4. Section 5.4: Swapped Variables and Integration Domain in Legendre Duality and Nisio Semigroup Formulas

- **Source location**: `1DCase_v20_2nd_revision.tex:691`, `:695`, `:700`, `:708`, and `:933` (`arXiv:2212.01975`).
- **Discrepancy**:
  1. The Hamiltonian Legendre formula (line 691) writes `\sup_{\gamma} (\kappa \gamma - L(\gamma, \kappa))` and the Lagrangian Legendre formula (line 695) writes `L(\gamma, \kappa) := \sup_{\kappa} (\kappa \gamma - H(\gamma, \kappa))`, conflating the state variable `\gamma`, velocity variable `u`, and dual momentum variable `\kappa`.
  2. The deterministic Nisio semigroup formula (line 700) defines `\mathbf{W}(t)f(x)` with the subscript `\Ab{\gamma}(0) = \gamma` and integrand evaluation `f(\gamma(t))` rather than `\Ab{\gamma}(0) = x`.
  3. The relaxed Nisio semigroup formula (lines 708 and 933) integrates `L` over `U \times [0, 1]` instead of `U \times [0, t]`.
- **Formalization (`Defs.lean`, `ControlAndLegendre.lean`)**: `lagrangian`, `fenchel_young_lagrangian`, `hamiltonian_eq_sSup_lagrangianReal`, `nisioSemigroup`, and `relaxedNisioSemigroup` separate `(x, u, \kappa)` cleanly and integrate over `U \times [0, t]`.

---

### 5. Appendix 1: Viscosity Supersolutions and Comparison Principle (Definition 5.4, Proposition 5.5)

- **Source location**: `1DCase_v20_2nd_revision.tex:831-895` (`arXiv:2212.01975`).
- **Source statement**: Definition 5.4 defines viscosity sub- and supersolutions of `f(x) - \beta H(x, f'(x)) - h(x) = 0` using all test functions `\phi \in \mathbf{C}_1[0, 1]` and the interior Hamiltonian `H(x, \phi'(x)) = \lambda x (e^{\phi'(x)} + e^{-\phi'(x)} - 2)`. Proposition 5.5 asserts that for all `\beta > 0` and `h \in \mathbf{C}[0, 1]`, any subsolution `u` and supersolution `v` satisfy `u \le v` on `[0, 1]`.
- **Discrepancies**:
  1. **Nonexistence over `\mathbf{C}_1[0, 1]`**: Because `x = 1` uses the two-sided Hamiltonian `H(1, p) = \lambda (e^p + e^{-p} - 2)` rather than the reflected boundary operator `\lambda (e^{-p} - 1)` (cf. line 610) and test functions are not restricted at `1`, choosing linear test functions `\phi(x) = K x` forces the minimum of `v - \phi` near `1`, where `\beta H(x_0, K) \to +\infty` as `K \to \infty`. Consequently, **no bounded literal viscosity supersolution exists** for any `\lambda > 0`, `\beta > 0`, and `h \in \mathbf{C}[0, 1]`.
  2. **Failure of comparison at `x = 0` even over `\mathbf{C}_1^0[0, 1]`**: Even when test functions are restricted to `C1Zero = {\phi \in C^1[0, 1] : \phi'(1) = 0}`, the Hamiltonian vanishes identically at `x = 0` (`H(0, p) = 0`). The argument at lines 881–895 claiming `v(0) > u(0)` does not hold: one can construct explicit bounded sub- and supersolutions (even with `u` continuous on `[0, 1]` and `v` lower semicontinuous) satisfying `v(0) < u(0)`.
- **Formal counterexamples & repair (`FlemingViscosity.lean`)**:
  - `Papers.arxiv_2212_01975.not_exists_literalViscositySupersolution` proves `\neg \exists v, IsLiteralSupersolution lam beta h v` for every `lam > 0`, `beta > 0`, and `h` continuous on `[0, 1]`.
  - `Papers.arxiv_2212_01975.exists_C1Zero_comparison_counterexample` constructs explicit `lam = 1`, `beta = 1`, `h(x) = 10 x`, continuous `u(x) = 1/10 + x(1 + \ln(10/x))` (`u(0) = 1/10`), and LSC `v(x) = 10 \cdot \mathbf{1}_{(0, 1]}(x)` (`v(0) = 0`) satisfying `IsC1ZeroSubsolution` and `IsC1ZeroSupersolution` with `v(0) < u(0)`.
  - `Papers.arxiv_2212_01975.repairedComparisonPrinciple` proves the sharp repaired comparison principle (`u x \le v x` on `[0, 1]`) under the reflected boundary operator `hamiltonianBdry` at `x = 1` and the left-boundary comparison hypothesis `u 0 \le v 0`, while `repairedComparisonPrinciple_of_locallyLipschitzAtZero` shows that one-sided local Lipschitz regularity at `0` enforces `u 0 \le h 0 \le v 0`. Non-vacuous constant and non-constant witnesses are given by `exists_repaired_const_witness` and `exists_repaired_nonconstant_witness`.

---

### 6. Appendix 2: Relaxed Control Equation Definition 8.1

- **Source location**: `1DCase_v20_2nd_revision.tex:917` (`arXiv:2212.01975`).
- **Source statement**: Item 2 of Definition 8.1 writes `f(\mathbf{x}(t)) - f(\mathbf{x}(0)) = \iint_{U \times [0, 1]} |A(f)(\mathbf{x}(s), u)| \, \lambdabar(du \times ds)`.
- **Discrepancy**: Item 2 includes an extraneous absolute value around `A(f)(\mathbf{x}(s), u)` (and integrates over `U \times [0, 1]` rather than `U \times [0, t]`, cf. Feng–Kurtz Definition 8.1 and equation (6.7)/line 902). Taking `x(s) = 1 - s`, `u = -1`, `f = \mathrm{id}`, and `\Lambda = \delta_{-1} \otimes \mathrm{Leb}|_{[0, 1]}` yields `f(x(1)) - f(x(0)) = -1` while `\iint_{U \times [0, 1]} |A(f)| \, d\Lambda = +1`.
- **Formal counterexample & repair (`ControlAndLegendre.lean`)**: `Papers.arxiv_2212_01975.literal_def8_1_abs_typo_counterexample` proves this explicit counterexample, and `SatisfiesRelaxedControlEq` uses the signed integrand `relaxedControlOp f (x p.2) p.1` over `ℝ × [0, t]`.

---

### 7. Appendix 3: Figure 2 and Figure 3 Captions

- **Source location**: `1DCase_v20_2nd_revision.tex:1000` (Figure 2 caption) and `:1006` (Figure 3 caption) (`arXiv:2212.01975`).
- **Discrepancies**:
  1. Figure 2's caption prints `\Ab{\gamma}(2) \in \{01, 0.3, 0.5, 0.9\}` for `\{0.1, 0.3, 0.5, 0.9\}` (both Figure 2's plot and the text at line 997 have `x(2) = 0.1`).
  2. Figure 3's caption prints `\Ab{\gamma}(0) = 0` for `\Ab{\gamma}(0) = 0.5` (and `[0, 1] \times [0, T]` for `[0, T] \times [0, 1]`), whereas Figure 3's plot and the main text at lines 1023, 1032, and 1040 all take `x(0) = 0.5`.
- **Formal verification (`HamiltonianPaths.lean`)**: `fig2_witnesses` and `fig3_witnesses` verify the closed-form parabolic parameters, `[0, 1]`-admissibility, action values, and global optimality for the actual parameter sets `x(0) = 0, x(2) \in \{0.1, 0.3, 0.5, 0.9\}` and `x(0) = 0.5, x(2) \in \{0, 0.3, 0.5, 0.7, 1\}`.
