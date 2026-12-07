# Spectral Actions for $q$-Particles and Their Asymptotics (`arXiv:2210.06395`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Fabio Ciolli and Francesco Fidaleo, *"Spectral actions for $q$-particles and their asymptotics"*, J. Phys. A: Math. Theor. 55 (2022) 424001 (19pp), [`arXiv:2210.06395`](https://arxiv.org/abs/2210.06395), from the compiled LaTeX source `asyquJTPArev.tex` (and figure `fig.png`).

## Source & Attribution

- **Title**: *Spectral actions for q-particles and their asymptotics*
- **Author(s)**: Fabio Ciolli, Francesco Fidaleo
- **Copyright**: Copyright © 2022 Fabio Ciolli, Francesco Fidaleo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.06395 (`arXiv:2210.06395v1`); DOI: https://doi.org/10.1088/1751-8121/ac93ce; J. Phys. A: Math. Theor. 55 (2022) 424001 (19pp) (Rank #164)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All modules in `Papers.arxiv_2210_06395` compile without `sorry` and depend strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All compiled definitions, constructions, propositions, theorems, and corollaries of the paper are formalized faithfully inside `namespace Papers.arxiv_2210_06395` using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- Four source discrepancies (the missing activity prefactor `z` in the 1D massive `q = 0` Jacobi theta formula, divergence of a literal infinite-series reading of `\eqref{berrie}`, failure of root-test boundedness condition `(b)` for Bose-like parameters `0 < z < 1/q`, and failure of the conjectured multi-dimensional massless expansion `\eqref{anzaf}` at `d = 2`) are documented in [Formalization Notes](#formalization-notes), proved false by explicit standard-Lean-axiom disproof theorems, and sharply repaired where applicable.
- Note on `fig.png`: `fig.png` is a numerical semilog plot of $|F^{(n)}(0)|$ for $F_\pm(x) = (2e^x \pm 1)^{-1}$ up to $n \approx 190$ cited in Section 6 (`L874–880`) in support of condition `(b)`. Its mathematical content and the actual unbounded growth $|g^{(2n)}(0)|^{1/(2n)} \to +\infty$ are proved rigorously in `AsymptoticErrata.lean` (`erratum_condition_b_tendsto_atTop`, `erratum_condition_b_fails`).

## Module Map

| Module | Sections / Scope | Key Formalized Results |
| :--- | :--- | :--- |
| [`Papers/arxiv_2210_06395.lean`](Papers/arxiv_2210_06395/) | Root export | Re-exports all 13 modules in `Papers.arxiv_2210_06395` |
| [`Defs.lean`](Papers/arxiv_2210_06395/Defs.lean) | Sec. 2 (`L320–426`) | `planckDist`, `IsAdmissibleActivity`, `qEntropyFunctional`, `fNumber`, `fLandauPotential`, `fEnergy`, `fEntropy`, `solidAngle`, Borel functional calculus, `IsTraceClass`, `IsExpTraceClass`, `eigenMultiplicity`, `minEigenvalue`, `diagUnboundedOp` |
| [`PartitionAndTrace.lean`](Papers/arxiv_2210_06395/PartitionAndTrace.lean) | Sec. 2 (`L401–426`), Sec. 3 | `grandPartitionFunction`, derivative identity `hasDerivAt_neg_div_log_grandPartitionFunction` (Prop. 3), `q → 0` uniform limit `tendstoUniformlyOn_grandPartitionFunction_zero`, lower-bounded Borel calculus identities |
| [`DiracSpectralActions.lean`](Papers/arxiv_2210_06395/DiracSpectralActions.lean) | Sec. 3 (`L429–575`) | `absDirac`, `masslessDiracHamiltonian`, `massiveDiracHamiltonian`, `spectralAction`, `spectralActions_isTraceClass` (Prop. `L552`), non-vacuity witness `witness_satisfies_spectral_hypotheses` |
| [`ContinuumLimit.lean`](Papers/arxiv_2210_06395/ContinuumLimit.lean) | Sec. 4 (`L576–721`) | Continuum `continuumMasslessNumber` / `continuumMassiveNumber` across `q ∈ [-1, 1]`, integrability conditions `integrableOn_massless_critical_iff` / `integrableOn_massive_critical_iff`, Bose–Einstein condensation limits & Remark `(i)` negligibilities |
| [`FiniteVolumeTorus.lean`](Papers/arxiv_2210_06395/FiniteVolumeTorus.lean) | Sec. 5 (`L722–741`) | `torusMasslessHamiltonian`, `torusMassiveHamiltonian`, spectral-action trace-class identities, Proposition `\ref{mssv}` (`torusMassiveNumber_asymptotic`: `o(β^∞)` decay via Poisson summation) |
| [`FiniteVolumeMassless.lean`](Papers/arxiv_2210_06395/FiniteVolumeMassless.lean) | Sec. 5 (`L742–796`) | 1D identity `\eqref{asdt000}` (`torusMasslessNumber_one_eq`), Proposition `\ref{lere}` (`torusMasslessNumber_asymptotic`: $O(\beta^{-(d-1)})$ sharp bound and leading asymptotics) |
| [`OneDimAsymptotics.lean`](Papers/arxiv_2210_06395/OneDimAsymptotics.lean) | Sec. 6 (`L800–881`) | Repaired 1D massive `q = 0` theta identity (`torusMassiveNumber_one_zero_eq_theta`) & `o(β^∞)`, 1D massless `q = 0` Bernoulli series `\eqref{anzze}`, Proposition `\ref{mls}` (`torusMasslessNumber_one_asymptotic`: all-orders Poincaré Euler–Maclaurin expansion) |
| [`SphereThree.lean`](Papers/arxiv_2210_06395/SphereThree.lean) | Sec. 7 (`L886–916`) | Concrete $S^3$ Dirac operator `sphereThreeDiracOp`, abstract `HasSphereThreeDiracSpectrum` characterization, massive $S_R^3$ asymptotic expansion (`sphereThreeMassiveNumber_asymptotic`) |
| [`SphereThreeMassless.lean`](Papers/arxiv_2210_06395/SphereThreeMassless.lean) | Sec. 7 (`L917–968`) | Massless $S_R^3$ decomposition `\eqref{esvarg1}` (`sphereThreeMasslessNumber_eq_diff`), `q = 0` closed form, Proposition `\ref{masswr}` (`\eqref{esvarg101}`, `sphereThreeMasslessNumber_asymptotic`, `spectralAction_sphereThreeDiracOp_massless_asymptotic`) |
| [`ComparisonRemarks.lean`](Papers/arxiv_2210_06395/ComparisonRemarks.lean) | Sec. 8 (`L977–990`) | Ground-state multiplicity positivity, excited/ground-state splitting, leading-term coincidence between finite-volume and continuum spectral actions (`finiteVolume_leading_eq_continuum*`) |
| [`RelativisticMassive.lean`](Papers/arxiv_2210_06395/RelativisticMassive.lean) | Sec. 8 (`L1007–1060`) | `torusRelativisticMassiveHamiltonian`, spectral action identity, Proposition `L1027` (`torusRelativisticMassiveNumber_zero_asymptotic`, `relativisticLatticeSum_asymptotic`, `relativisticLatticeSum_sub_auxIntegral_isLittleO`) |
| [`AsymptoticErrata.lean`](Papers/arxiv_2210_06395/AsymptoticErrata.lean) | Sec. 6 errata disproofs | Explicit disproofs of missing `z` (`L805–807`), literal `\eqref{berrie}` divergence (`L826–831`), and failure of condition `(b)` (`L868, L874`, `fig.png`) |
| [`TwoDimAnsatzErratum.lean`](Papers/arxiv_2210_06395/TwoDimAnsatzErratum.lean) | Sec. 8 (`L993–1005`) | Uniform $O(1)$ bound `torusMasslessNumber_two_zero_sub_leading_bounded` and disproofs `erratum_anzaf_fails_dim_two`, `erratum_anzaf_exact_formula_fails_dim_two` refuting `\eqref{anzaf}` at `d = 2` |

## Formalization Notes

Documented source discrepancies in Fabio Ciolli and Francesco Fidaleo, *"Spectral actions for $q$-particles and their asymptotics"*, J. Phys. A: Math. Theor. 55 (2022) 424001 (`arXiv:2210.06395`, `asyquJTPArev.tex`). All four items are repairable (Case 1): explicit standard-Lean-axiom disproofs and sharp repairs are included in the formalization.

1. **Missing activity factor $z$ in the 1D massive $q = 0$ Jacobi theta identity and asymptotic (`asyquJTPArev.tex:805–807`, `arXiv:2210.06395`)**
   - *Source statement*: The displayed identities at `L805–807` omit the chemical-activity prefactor $z$ from $S_{\mathrm{Number}}(\beta) = z h \sum_{k \in \mathbb{Z}} e^{-\beta h^2 k^2 / (2mL^2)}$ (already normalized with $h$ outside the sum).
   - *Disproof*: `Papers.arxiv_2210_06395.erratum_oneDimMassive_missing_z` and `Papers.arxiv_2210_06395.erratum_oneDimMassive_asymptotic_missing_z` (`AsymptoticErrata.lean`) refute the $z$-omitted identity (at `m = L = h = β = 1, z = 2`, where the actual value is strictly twice the displayed right-hand side) and the $z$-omitted $o(\beta^\infty)$ claim.
   - *Sharp repair*: Restoring the factor $z$ yields the exact theta identity and rapid-decay asymptotic proved in `torusMassiveNumber_one_zero_eq_theta`, `spectralAction_torusMassiveHamiltonian_one_zero`, and `torusMassiveNumber_one_zero_asymptotic` (`OneDimAsymptotics.lean`).

2. **Divergence of a literal infinite series in `\eqref{berrie}` (`asyquJTPArev.tex:826–831`, `arXiv:2210.06395`)**
   - *Source statement*: Proposition `\ref{mls}` displays `\eqref{berrie}` with an infinite sum $\sum_{n=0}^{+\infty} \frac{\zeta(-n) c_n}{n!} \beta^n + o(\beta^\infty)$. While the proof (`L839`, citing Estrada–Kanwal/Estrada–Gracia-Bondía–Várilly Lemma 2.11) establishes an asymptotic expansion, the literal infinite series diverges for every $\beta > 0$ because $\zeta(-(2m+1)) = -B_{2m+2}/(2m+2)$ and $|B_{2m+2}| \asymp 2 (2m+2)! / (2\pi)^{2m+2}$, giving factorial growth of the terms.
   - *Disproof*: `Papers.arxiv_2210_06395.erratum_mls_series_diverges` (`AsymptoticErrata.lean`) proves that at `q = -1, z = c = h = L = 1`, the literal infinite series fails to be summable for every `β > 0`.
   - *Sharp repair*: Proposition `\ref{mls}` holds faithfully as an all-orders Poincaré asymptotic expansion ($\forall N \in \mathbb{N}$, truncated sum at order $N$ with $O(\beta^{N+1})$ remainder), proved in `torusMasslessNumber_one_asymptotic` (`OneDimAsymptotics.lean`), and likewise for `\eqref{esvarg101}` in `sphereThreeMasslessNumber_asymptotic` (`SphereThreeMassless.lean`).

3. **Failure of root-test boundedness condition `(b)` for Bose-like parameters (`asyquJTPArev.tex:868, 874`, `fig.png`, `arXiv:2210.06395`)**
   - *Source statement*: In the discussion of `\eqref{berrie0}`, `L874` suggests that for Bose-like parameters $0 < z < 1/q$, the function $g(x) = (z^{-1} e^{cx h / L} - q)^{-1}$ satisfies condition `(b)`, $\limsup_n |g^{(2n)}(0)|^{1/(2n)} < +\infty$, supported visually by the finite-$n$ numerical log-plot `fig.png`.
   - *Disproof*: Because $g(x)$ is meromorphic with simple poles at $e^{chx/L} = qz$ — in particular on the negative real axis at $x = \frac{L}{ch}\ln(qz) < 0$ (since $0 < qz < 1$, giving finite radius of convergence $\frac{L}{ch}|\ln(qz)|$) — its Taylor coefficients obey $|g^{(2n)}(0)| / (2n)! \gtrsim R^{-2n}$ while the extra factorial $(2n)!$ in $g^{(2n)}(0)$ forces $|g^{(2n)}(0)|^{1/(2n)} \to +\infty$. `Papers.arxiv_2210_06395.erratum_condition_b_tendsto_atTop` and `Papers.arxiv_2210_06395.erratum_condition_b_fails` (`AsymptoticErrata.lean`) establish $|g^{(2n)}(0)|^{1/(2n)} \to +\infty$ and refute condition `(b)` at `q = 1, z = 1/2, c = h = L = 1`.

4. **Absence of subleading $1/\beta^{d-s}$ boundary terms in the conjectured multi-dimensional massless expansion `\eqref{anzaf}` (`asyquJTPArev.tex:995–1001`, `arXiv:2210.06395`)**
   - *Source statement*: Section 8 proposes the ansatz `\eqref{anzaf}` for $d > 1$, whose $s = 1$ subleading term for $d = 2, q = 0, z = c = h = L = 1$ equals $\binom{2}{1} \Omega_1 \big(\int_0^\infty e^{-y}\,dy\big) / \beta = 4/\beta$ (followed by $O(1)$ constant and $\beta$-series terms).
   - *Disproof*: Using unit-square midpoint averaging around $\mathbf{k} \in \mathbb{Z}^2$ (where the quadrant contributions cancel the axis boundary terms to order $O(1)$), `torusMasslessNumber_two_zero_sub_leading_bounded` proves $|S_2(\beta) - 2\pi/\beta^2| \le 198$ uniformly for $\beta \in (0, 1)$, and `Papers.arxiv_2210_06395.erratum_anzaf_fails_dim_two` and `Papers.arxiv_2210_06395.erratum_anzaf_exact_formula_fails_dim_two` (`TwoDimAnsatzErratum.lean`) refute `\eqref{anzaf}` in dimension $d = 2$ for every remainder $R = o(1/\beta)$ and every truncation order $N \in \mathbb{N}$.
