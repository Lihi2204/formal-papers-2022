# Empirical Measure Large Deviations for Reinforced Chains on Finite Spaces (`arXiv:2205.09291v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amarjit Budhiraja and Adam Waterbury, *"Empirical Measure Large Deviations
for Reinforced Chains on Finite Spaces"* (`arXiv:2205.09291v1`, compiled source `ldppath.tex`).

## Formalization Notes

### 1. Omitted `\log` in Displayed Inequalities of Theorem 2 (, `ldppath.tex:212,216`)

- **Compiled location**: `ldppath.tex`, Section 1.3, Theorem 2
  (, lines 209–218; displayed formulas at lines 212 and 216) in
  `arXiv:2205.09291v1`.
- **Statement in source**: The prose of Theorem 2 states that $I : \mathcal{P}(\Delta^o) \to \mathbb{R}_+$
  is a rate function and that $\{L^{n+1}, n \in \mathbb{N}\}$ satisfies a large deviation principle
  (LDP) with rate function $I$, and its proof (lines 219–227) deduces the LDP from the Laplace
  principle (`\cite[Theorem 1.8]{buddupbook}`) together with the Laplace upper and lower bounds
  (Theorems 8 and 9) and compactness of sublevel sets (Section 5). However, the two displayed
  inequalities following *"Namely"* write
  $$\limsup_{n \to \infty} n^{-1} P(L^{n+1} \in F) \le -\inf_{m \in F} I(m), \qquad \liminf_{n \to \infty} n^{-1} P(L^{n+1} \in G) \ge -\inf_{m \in G} I(m),$$
  omitting $\log$ before $P(L^{n+1} \in F)$ and $P(L^{n+1} \in G)$.
- **Counterexample to literal unlogged display**: Since $P(L^{n+1} \in F) \in [0, 1]$, one always
  has $\limsup_{n \to \infty} n^{-1} P(L^{n+1} \in F) = 0$, whereas $-\inf_{m \in F} I(m) < 0$
  whenever $F$ is a closed set disjoint from the zero locus of $I$. Concretely, for $d = 2$ with the
  strictly positive uniform transition matrix $A_{x,y} = 1/2$ (`unifTwoMatrix`, satisfying
  Assumption 1 via `isPosStochasticMatrix_unifTwoMatrix`), the canonical reinforced chain started at
  $x_0 = 0$ (`canonicalReinforcedLaw`), and the nonempty closed singleton $F = \{\delta_0\}$
  (`{diracZeroTwo}`), Remark 4 (`rateFun_eq_relEnt_of_const_rows`) gives $I(\delta_0) = \log 2 > 0$,
  so the unlogged inequality reduces to $0 \le -\log 2$, which is false. This is proved in
  `Papers.arxiv_2205_09291.not_unlogged_closed_upper_bound` (`Papers/arxiv_2205_09291/Main.lean`).
- **Formalized resolution**: Restoring $\log$ matches the prose statement of Theorem 2, standard LDP
  terminology, and the proof via Laplace asymptotics. `Papers.arxiv_2205_09291.reinforcedChain_hasLDP`
  establishes `TauCeti.Probability.IsGoodRateFunction (rateFunENNReal A hA)` and
  `TauCeti.Probability.HasLDP` at speed $n^{-1}$, and
  `Papers.arxiv_2205_09291.reinforcedChain_ldp_upper_closed` and
  `Papers.arxiv_2205_09291.reinforcedChain_ldp_lower_open` state the corresponding closed-set and
  open-set logarithmic inequalities explicitly.

## Source & Attribution

- **Title**: *Empirical Measure Large Deviations for Reinforced Chains on Finite Spaces*
- **Author(s)**: Amarjit Budhiraja, Adam Waterbury
- **Copyright**: Copyright © 2022 Amarjit Budhiraja, Adam Waterbury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.09291 (`arXiv:2205.09291v1`, submitted 2022-05-18; arXiv math.PR (2022))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, construction, example, remark, lemma, and theorem in `ldppath.tex`
(`arXiv:2205.09291v1`) is formalized inside `namespace Papers.arxiv_2205_09291` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero
open-conjecture or preprint hypotheses.

For a finite state space `Fin d` (`[NeZero d]`) and a strictly positive row-stochastic matrix
`A : Matrix (Fin d) (Fin d) ℝ` (`IsPosStochasticMatrix A`), a linearly reinforced chain `(P, X)`
evolves via `P(X_{n+1} = y ∣ X_0, …, X_n) = (L^{n+1} A)_y`, where
`L^{n+1} = (n + 1)⁻¹ ∑_{i=0}^n δ_{X_i}` (`empiricalSeq X n`). Unlike Markovian empirical measures
governed by the Donsker–Varadhan rate function, `{L^{n+1}}` satisfies a Large Deviation Principle
on `ProbabilityMeasure (Fin d)` with an infinite-horizon exponentially discounted control rate
function:

$$I(m) = \inf_{\eta \in \mathcal{U}(m)} \int_0^\infty e^{-s} R\bigl(\eta(s) \parallel K(M(s))\bigr)\,ds, \qquad M(t) = m - \int_0^t \eta(s)\,ds + \int_0^t M(s)\,ds.$$

A minor typographical omission of `\log` in the two displayed inequalities of Theorem 2
(, `ldppath.tex:212,216`) is documented in `## Formalization Notes` alongside the
genuine-carrier counterexample `not_unlogged_closed_upper_bound` and the proved logarithmic LDP
theorems `reinforcedChain_hasLDP`, `reinforcedChain_ldp_upper_closed`, and
`reinforcedChain_ldp_lower_open`.

## Module Map

All declarations are exported through `Papers/arxiv_2205_09291.lean` (`Papers.arxiv_2205_09291`):

| Module | Contents & Source Correspondence (`ldppath.tex`) |
|:--- |:--- |
| `Defs.lean` | Assumption 1 (, `IsPosStochasticMatrix`), `posLowerBound`, transition map `kernelMap`, unique fixed point `stationaryDist`, relative entropy `relEnt`, controlled ODE `SolvesControlEq`, `AdmissibleControls`, and rate function `rateFun` / `rateFunENNReal`. |
| `TimeGrid.lean` | Harmonic interpolation nodes `timeNode`, floor index `timeIndex`, `timeFloor`, density `stepWeight`, Euler–Mascheroni bounds, and Lemma 5. |
| `ReinforcedModel.lean` | `IsReinforcedChain`, `empiricalSeq`, Ionescu–Tulcea path law `canonicalReinforcedLaw` (`isReinforcedChain_canonical`), Example 3 (a)–(c) (`exampleQsdMatrix`, `exampleInterpMatrix`), and Remark 4 (, `rateFun_eq_relEnt_of_const_rows`). |
| `VariationalRep.lean` | Discrete empirical path `discreteEmp`, controlled chains `IsControlledChain`, `FeedbackPolicy`, `controlledPathLaw`, `controlledCost`, and finite-horizon variational representation `variational_rep`. |
| `ControlledPaths.lean` | Piecewise-linear interpolation `interpEmp`, time-reversed trajectory `revInterpEmp`, locally finite action measure `revActionMeasure`, probability measures `gammaMeasure`, `betaMeasure`, `thetaMeasure`, and chain-rule identity `toReal_klDiv_betaMeasure_thetaMeasure`. |
| `RateGoodness.lean` | Section 5: `expNegMeasure`, `discountedControlMeasure`, `discountedKernelMeasure`, optimal control attainment `exists_optimal_control_rateFun`, `lowerSemicontinuous_rateFun`, `isCompact_sublevel_rateFun`, and `isGoodRateFunction_rateFunENNReal`. |
| `LowerEst.lean` | Section 4.1, Steps 1–3: stationary-distribution mixing `SolvesControlEq.mix_stationaryDist`, time-reversed forward solver `revForwardPath`, moving-average mollification `mollifyControl`, grid discretization `piecewiseControl`, and `exists_piecewise_near_optimal_trajectory`. |
| `LowerConstruction.lean` | Section 4.2, Construction 10: `warmupIndex`, `badEvent`, `lowerBoundPolicy`, Chebyshev warm-up WLLN `prob_badEvent_le`, Doob $L^2$ maximal bound `integral_martingaleMaxErr_le`, and discretization overlap set `overlapSet`. |
| `TightnessAndUpper.lean` | Section 2.1, Lemma 6: 5-tuple carrier `LimitSpace`, `controlledTuple`, `controlledTupleLaw`, Ascoli–Arzelà path compactness, tightness `isTightMeasureSet_controlledTuple`, and Prokhorov relative compactness `isCompact_closure_range_controlledTupleLaw`. |
| `Disintegration.lean` | Lebesgue measure `lebNNReal` on `ℝ≥0`, rational-interval uniqueness, and Radon–Nikodym kernel disintegration `actionDisint` for Lemma 7 (a). |
| `UpperMartingale.lean` | Smoothed ramp test functions `rampFun`, `rampProdBCF`, `rampProdCc`, `rampExpProdCc`, and martingale-difference $L^2$ estimate `integral_sq_sub_gammaMeasure_betaMeasure_le`. |
| `LimitChar.lean` | Section 2.1, Lemma 7 (a)–(b): `limitPoint_snd_eq_lebNNReal` and `limitPoint_solvesControlEq`. |
| `LaplaceUpper.lean` | Section 2.1, Lemma 7 (c)–(e) (`limitPoint_gamma_eq_beta`, `limitPoint_gamma_eq_discountedControlMeasure`, `limitPoint_theta_eq_discountedKernelMeasure`, `limitPoint_char`) and Section 3, Theorem 8 (, `laplace_upper_bound`). |
| `LowerBound.lean` | Section 4.2, pathwise shifted Grönwall bound `l1Dist_shiftedInterpEmp_le_of_not_mem_badEvent`, Lemma 11 (, `limsup_expectation_F_le`), Lemma 12 (, `limsup_expectation_relEnt_le`), and Section 4.3, Theorem 9 (, `laplace_lower_bound`). |
| `Main.lean` | Full Laplace principle (`tendsto_laplace_principle`), Bryc variational duality (`brycRate_laplaceDual_eq`), Section 1.3, Theorem 2 (: `reinforcedChain_hasLDP`, `reinforcedChain_ldp_upper_closed`, `reinforcedChain_ldp_lower_open`), statement-discrepancy witness (`not_unlogged_closed_upper_bound`), and state-dependent reinforced witness (`exists_nonIid_reinforcedChain_hasLDP`). |
