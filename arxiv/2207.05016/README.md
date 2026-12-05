# Capacity Management in a Pandemic with Endogenous Patient Choices and Flows (`arXiv:2207.05016v1`)

> **Important Scope & Refutation Notice:** All single-period definitions, decomposition theorems,
> tractability characterizations, and the full preference-order theorem (Sections 2–4), together
> with the sound multi-period carryover, restricted-linearity, and switching-point lemmas of
> Section 5, are formalized under standard Lean axioms. However, the literal multi-period
> extreme-point claims in Section 5.2 — **Lemma `lem: extptperiod2`** (under the paper's exact
> end-of-horizon objective `(eqn: 2periodobjective)`), **Lemma `lem: thefinallemma`**,
> **Proposition `prop: 2periods`**, and **Theorem `thm: nperiods`** — are **false** under the
> paper's standing hypotheses. Explicit counterexamples are formally proved under standard Lean
> axioms in `Papers/arxiv-2207.05016/MultiPeriodDisproof.lean` (see **Refuted Key Results** below
> and [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Capacity Management in a Pandemic with Endogenous Patient Choices and Flows*
- **Author(s)**: Sanyukta Deshpande, Lavanya Marla, Alan Scheller-Wolf, Siddharth Prakash Singh
- **Copyright**: Copyright © 2022 Sanyukta Deshpande, Lavanya Marla, Alan Scheller-Wolf, Siddharth Prakash Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.05016 (`arXiv:2207.05016v1`); arXiv cs.GT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

During formalization of `arxivsubmission.tex` (`arXiv:2207.05016v1`),
we formally refuted four central multi-period extreme-point claims in Section 5.2 under all
standing and local hypotheses of the model, using only standard Lean axioms (with a joint
standing-hypothesis non-vacuity witness
`Papers.arxiv_2207_05016.nonvacuity_disproof_witness`):

- **Lemma 2 (`lem: extptperiod2`, arxivsubmission.tex:1372, under `(eqn: 2periodobjective)` at arxivsubmission.tex:1349, `arXiv:2207.05016v1`)** — refuted by `Papers.arxiv_2207_05016.disproof_literal_extptperiod2`: because `(eqn: 2periodobjective)` adds the end-of-horizon weighted queue and repository penalty `terminalPenalty P2 x2` to the Period-2 flow-weighted cost, allocating capacity in Period 2 can increase the terminal queue term more than it reduces flow cost. We construct well-posed parameters with `Gam2 < (carryoverParams P1 P2 t2 x1).lam` for every feasible Period-1 state `x1` such that no full-capacity Period-2 state (and in particular no single-period optimal Period-2 state and no state in `extPts6to8 ++ extPts9to16`) is two-period optimal. (Under the alternative objective that omits the terminal queue penalty, the positive statement holds and is proved in `Papers.arxiv_2207_05016.lem_extptperiod2_noTerminal`.)
- **Lemma 5 (`lem: thefinallemma`, arxivsubmission.tex:1410, `arXiv:2207.05016v1`) and Proposition 1 (`prop: 2periods`, arxivsubmission.tex:1365, `arXiv:2207.05016v1`)** — refuted by `Papers.arxiv_2207_05016.disproof_lem_thefinallemma_and_prop_2periods`: even when Period-2 capacity is fully utilized, switching points on the interior of a Period-1 combination polytope are not dominated by extreme points. We construct well-posed parameters (`0 < Gam1 < P1.lam`, `0 < Gam2 < (carryoverParams P1 P2 t2 x1).lam` for all feasible `x1`, `0 < t1, t2`) and a strictly interior Period-1 state in Combination 16 paired with a feasible Period-2 state that achieves strictly lower `twoPeriodObj` than every two-period feasible trajectory whose Period-1 state is an extreme point of any linear combination polytope, lies in `extPts6to8 ++ extPts9to16`, or allocates zero capacity.
- **Theorem 5 (`thm: nperiods`, arxivsubmission.tex:1360, proof arxivsubmission.tex:1431, `arXiv:2207.05016v1`)** — refuted by `Papers.arxiv_2207_05016.disproof_thm_nperiods`: instantiating `n = 2` in `MultiPeriodOptimal` via `twoPeriodObj_eq_multiPeriodObj` shows that an optimal `n`-period trajectory need not take extreme-point Period-1 decisions.

Downstream results not formalized (depend on refuted Lemma 2 `lem: extptperiod2`, Lemma 5 `lem: thefinallemma`, Proposition 1 `prop: 2periods`, and Theorem 5 `thm: nperiods`): none beyond these four terminal analytical claims of Section 5.2 (no conditional wrappers are proved for the refuted claims). See [Formalization Notes](#formalization-notes) for full details of both these refutations and seven minor repairable discrepancies in Sections 3–5.

## Scope

Section 6 (*Numerical Results and Insights*, `arxivsubmission.tex:1441-1863`, simulation plots and
example tables) and Section 7 (*Conclusions and Extensions*, `arxivsubmission.tex:1864-1927`,
informal discussion) contain no mathematical theorem statements and are outside the theorem scope.

## Module Map

| Module | Source Reference (`arxivsubmission.tex`) | Contents |
| --- | --- | --- |
| `Papers/arxiv-2207.05016.lean` | Whole paper | Top-level umbrella importing all 13 modules |
| `Papers/arxiv-2207.05016/Defs.lean` | Sec. 2–3, Tables 1–2, Problem (16) | `HospitalParams`, `WellPosed`, `FluidState`, flow-balance equations, M-matrix nonsingularity (`repoMatrixFree`, `repoMatrixAlpha`), 16 `Combination`s, non-vacuity witness |
| `Papers/arxiv-2207.05016/SinglePeriodDecomposition.lean` | Sec. 4.1 (`thm: existence`, `lem: existencelemma`, `lem: Degeneracy`, `lem: 1to5feasible`) | 16-combination partition, relaxed feasibility, compactness/existence, boundary dominance, full-capacity characterization of Combinations 1–5, counterexamples for `(eq: IndicatorLP2)`, `(eq: LPEDextracases)`, and `lem: 1to5feasible` |
| `Papers/arxiv-2207.05016/TractabilityLinear.lean` | Sec. 4.2 (`thm: 9to16space`) | 8D linear encoding of Combinations 9–16, `TauCeti.IsConvexPolyhedron` and `Convex.IsCompactPolyhedron` proofs, equivalence with `FluidState` feasibility |
| `Papers/arxiv-2207.05016/TractabilityExtremePoints.lean` | Sec. 4.2 (`lem: 9to16extremepts`, `tab: simplifiedcombs`) | Enumeration of all 16 nonsingular linear bases (`LinBasis`), affine dependence on inputs/capacity, `Set.extremePoints` bijection, extreme-point attainment |
| `Papers/arxiv-2207.05016/TractabilityNonlinear.lean` | Sec. 4.2 (`thm: 6to8space`, `lem: 6to8extremepts`) | Closed-form extreme points `extPt6`/`extPt7`/`extPt8`, nonconvexity witness (`comb6_nonconvex`), unique candidate optimality for Combinations 6–8 |
| `Papers/arxiv-2207.05016/ExtremeSet.lean` | Sec. 4.2 (`cor: globalobj`) | Reduced polyhedral characterization for Combinations 6–8, extreme set optimality, monotonicity/right-continuity/lower semicontinuity, left-discontinuity sharpness witness (`not_continuousOn_globalOptObj_exists`), piecewise-affine global objective |
| `Papers/arxiv-2207.05016/PreferenceOrderDominance.lean` | Sec. 4.3 (`thm: preference order`) | Shadow-price vector `kappaVec`, within-combination optimal bases, permanent dominance of Combination 9 over 6–8, pairwise basis comparisons |
| `Papers/arxiv-2207.05016/PreferenceOrderThresholds.lean` | Sec. 4.3 (`tab: preforder`, Footnote 3) | `prefRankCovid`, `prefRankNonCovid`, `IsPrefOptimalComb`, exact Covid/Non-Covid clinic-swap symmetry, Group I capacity threshold ordering |
| `Papers/arxiv-2207.05016/PreferenceOrderSlopes.lean` | Sec. 4.3 (`thm: preference order`) | Objective-slope comparisons across basis families and Group I/II domain bridges |
| `Papers/arxiv-2207.05016/PreferenceOrder.lean` | Sec. 4.3 (`thm: preference order`, `tab: preforder`) | Existence of preference-optimal combinations (`exists_isPrefOptimalComb`) and complete monotonicity proofs (`thm_preference_order_covid`, `thm_preference_order_nonCovid`, `thm_preference_order`) |
| `Papers/arxiv-2207.05016/MultiPeriodDefs.lean` | Sec. 5.1 (`lem: 2periodlemma`, `eqn: 2periodobjective`) | Carryover buffers, `carryoverParams`, `TwoPeriodFeasible`/`TwoPeriodOptimal`, `MultiPeriodFeasible`/`MultiPeriodOptimal`, linearity of buffers on Combinations 1–4 and 9–16 (and 6–8 when `β₂ = 0`), nonlinearity witness `c6_bufferS2C_nonlinear_in_gam` |
| `Papers/arxiv-2207.05016/MultiPeriod.lean` | Sec. 5.2 (`lem: extptperiod2` repaired, `lem: linearperiod1`, `lem: candidateoptsolnspd1`) | Repaired Period-2 extreme-point theorem without terminal queue penalty (`lem_extptperiod2_noTerminal`), restricted Period-1 linearity under symmetric/fixed-`P(covid)` hypotheses + asymmetric nonlinearity counterexample (`lem_linearperiod1_asymmetric_nonlinear`), switching-point characterization (`lem_candidateoptsolnspd1`) |
| `Papers/arxiv-2207.05016/MultiPeriodDisproof.lean` | Sec. 5.2 (`lem: extptperiod2`, `lem: thefinallemma`, `prop: 2periods`, `thm: nperiods`) | Standard-Lean-axioms disproofs `disproof_literal_extptperiod2`, `disproof_lem_thefinallemma_and_prop_2periods`, `disproof_thm_nperiods`, and joint non-vacuity witness `nonvacuity_disproof_witness` |

## Formalization Notes

This file records genuine mathematical discrepancies identified in the compiled LaTeX source
`arxivsubmission.tex` of Deshpande, Marla, Scheller-Wolf, and Singh,
*Capacity Management in a Pandemic with Endogenous Patient Choices and Flows* (`arXiv:2207.05016v1`),
when checked under all standing and local hypotheses of the model. Every counterexample and
disproof below is formally proved in Lean 4 under standard Lean axioms only.

---

### Refuted Key Results (Section 5.2)

### 1. Lemma `lem: extptperiod2` (`arxivsubmission.tex:1372-1379`, under `(eqn: 2periodobjective)` at `arxivsubmission.tex:1349-1351`)

- **Source statement**: For an optimal solution `(sol1, sol2)` of the two-period problem with
  objective `(eqn: 2periodobjective)`, `sol2` belongs to the Period-2 single-period extreme-point
  set $\mathcal{E}^2$.
- **Discrepancy**: Equation `(eqn: 2periodobjective)` adds the end-of-horizon weighted queue and
  repository penalty `terminalPenalty P2 x2` to the Period-2 flow-weighted objective. Because
  allocating capacity in Period 2 can increase the steady-state LPED/clinic queues and thereby
  increase `terminalPenalty P2 x2` by more than it reduces flow cost, an optimal Period-2 state
  need not utilize full capacity $\Gamma_2$, need not be single-period optimal, and need not lie
  in $\mathcal{E}^2$.
- **Lean disproof**: `Papers.arxiv_2207_05016.disproof_literal_extptperiod2` (with standing
  non-vacuity witness `Papers.arxiv_2207_05016.nonvacuity_disproof_witness`).
- **Repaired positive variant**: When the terminal queue penalty is omitted from the two-period
  objective (`TwoPeriodNoTerminalOptimal`), Period-2 optimality reduces directly to the
  single-period problem and an optimal Period-2 state in `extPts6to8 ++ extPts9to16` exists;
  proved in `Papers.arxiv_2207_05016.lem_extptperiod2_noTerminal`.

### 2. Lemma `lem: thefinallemma` (`arxivsubmission.tex:1410-1423`) and Proposition `prop: 2periods` (`arxivsubmission.tex:1365-1428`)

- **Source statement**: There is always a two-period optimal solution `(sol1, sol2)` with Period-1
  solution `sol1 ∈ ℰ¹` and Period-2 solution `sol2 ∈ ℰ²` (switching points in $\mathcal{S}^1$ are
  always dominated by extreme points in $\mathcal{E}^1$).
- **Discrepancy**: Even when Period-2 capacity is fully utilized, shifting Period-1 capacity along
  an edge of a Period-1 combination polytope can lower the combined two-period objective up to a
  Period-2 feasibility switching boundary and rise beyond it, making a strictly interior Period-1
  switching point uniquely optimal over all extreme points.
- **Lean disproof**: `Papers.arxiv_2207_05016.disproof_lem_thefinallemma_and_prop_2periods`
  (constructs well-posed parameters with `0 < Gam1 < P1.lam`,
  `0 < Gam2 < (carryoverParams P1 P2 t2 x1).lam` for every feasible `x1`, and `0 < t1, t2`,
  together with a strictly interior Combination-16 Period-1 state `ceP1IntState` paired with
  `ceP2IntState` that achieves strictly lower `twoPeriodObj` than every two-period feasible pair
  whose Period-1 state is an extreme point of any linear combination polytope, lies in
  `extPts6to8 ++ extPts9to16`, or allocates zero capacity; non-vacuity verified in
  `Papers.arxiv_2207_05016.nonvacuity_disproof_witness`).

### 3. Theorem `thm: nperiods` (`arxivsubmission.tex:1360-1362`, proof `1431-1436`)

- **Source statement**: There exists an optimal solution to the $n$-period problem involving only
  extreme points as solutions to all $n$ periods.
- **Discrepancy**: The proof proceeds by induction from the $n = 2$ base case (`prop: 2periods`),
  which is false as shown above.
- **Lean disproof**: `Papers.arxiv_2207_05016.disproof_thm_nperiods` (instantiates `n = 2` in
  `MultiPeriodOptimal` via `twoPeriodObj_eq_multiPeriodObj`, proving no trajectory with an
  extreme-point or zero-capacity Period-1 state is `MultiPeriodOptimal`).

---

### Minor Repairable Discrepancies (Sections 3–5)

### 4. Indicator equation `(eq: IndicatorLP2)` (`arxivsubmission.tex:630`)

- **Source statement**: $(1 - \alpha_2^E)(Q_{2,3}^E - \mu_{2,3}^E \tau_2^E) = 0$.
- **Discrepancy**: Whenever $\alpha_2^E = 0$, $0 < \alpha_3^E < 1$, and $\mu_{2,3}^E > 0$
  (Combinations 9–12), the LPED queue satisfies $Q_{2,3}^E = \mu_{2,3}^E \tau_3^E \neq \mu_{2,3}^E \tau_2^E$
  (since $\tau_2^E < \tau_3^E$), so $(1 - \alpha_2^E)(Q_{2,3}^E - \mu_{2,3}^E \tau_2^E) \neq 0$.
  The intended complementarity condition carries the factor $\alpha_2^E$:
  $\alpha_2^E (1 - \alpha_2^E)(Q_{2,3}^E - \mu_{2,3}^E \tau_2^E) = 0$ (which enforces
  $Q_{2,3}^E = \mu_{2,3}^E \tau_2^E$ precisely when $0 < \alpha_2^E < 1$, i.e., Combinations 6–8).
- **Lean counterexample & repair**: `Papers.arxiv_2207_05016.counterexample_indicatorLP2`,
  `Papers.arxiv_2207_05016.IsFeasible.indLP2_repaired`, and
  `Papers.arxiv_2207_05016.indicatorLP3_holds_of_isFeasible` (`SinglePeriodDecomposition.lean`).

### 5. LPED efficiency ordering `(eq: LPEDextracases)` (`arxivsubmission.tex:638`)

- **Source statement**: $\alpha_2^E < \alpha_3^E$.
- **Discrepancy**: In Combination 1 ($\alpha_2^E = \alpha_3^E = 1$) and Combination 16
  ($\alpha_2^E = \alpha_3^E = 0$), the two efficiencies are equal rather than strictly ordered.
  The valid universal inequality is $\alpha_2^E \le \alpha_3^E$ (strictly ordered in Combinations
  6–15).
- **Lean counterexample & repair**: `Papers.arxiv_2207_05016.counterexample_LPEDextracases`
  (`SinglePeriodDecomposition.lean`) and `Papers.arxiv_2207_05016.IsFeasible.aE_order` (`Defs.lean`).

### 6. Full-capacity proof claims in Lemma `lem: 1to5feasible` (`arxivsubmission.tex:917-926`)

- **Source statement**: The proof asserts that Combinations 1–5 are feasible/optimal only at
  $\Gamma = \lambda$.
- **Discrepancy**: First, because the total capacity constraint is $\sum \mu \le \Gamma$,
  Combinations 1–5 remain feasible (and zero-cost optimal) for every $\Gamma \ge \lambda$, not only
  at $\Gamma = \lambda$. Second, when clinic-to-HPED deterioration satisfies $\delta_{21} > 0$,
  Combinations 2–5 carry positive clinic queues ($Q^C > 0$ or $Q^N > 0$), so their exact total
  capacity utilization is $\lambda + (Q^C + Q^N)\delta_{21} > \lambda$.
- **Lean counterexample & repair**: `Papers.arxiv_2207_05016.counterexample_1to5_discrepancy`,
  `Papers.arxiv_2207_05016.isFeasibleIn_one_to_five`,
  `Papers.arxiv_2207_05016.exists_isOptimal_of_one_to_five`, and
  `Papers.arxiv_2207_05016.not_isFeasibleIn_one_to_five_of_lt_lam`
  (`SinglePeriodDecomposition.lean`).

### 7. Nonlinearity of clinic flow in Theorem 3 (`thm: 6to8space`, `arxivsubmission.tex:1081-1083`)

- **Source statement**: For Combinations 6–8, the feasible regions are nonlinear spaces, *"however,
  the flows and objectives are linear in the inputs."*
- **Discrepancy**: The candidate optimal objective (`extObj678Linear`) and the Combination-8
  extreme-point flows (`extVec8Linear`) are indeed linear in the model inputs, and the extreme-point
  flows of Combinations 6 and 7 are affine in $\Gamma$ whenever $\beta_2 = 0$ or $p = 1$. However,
  whenever $\beta_2 > 0$ and $p < 1$, the Combination-6 extreme-point clinic flow
  `(extPt6 P Gam).muN` is strictly nonlinear in capacity $\Gamma$.
- **Lean counterexample & sharp positive theorems**:
  `Papers.arxiv_2207_05016.extPt6_muN_nonlinear_in_gam`,
  `Papers.arxiv_2207_05016.extObj678Linear`,
  `Papers.arxiv_2207_05016.extVec8Linear` (`TractabilityNonlinear.lean`), and
  `Papers.arxiv_2207_05016.extPt6_stateToVec_affine_of_b2_eq_zero_or_p_eq_one`,
  `Papers.arxiv_2207_05016.extPt7_stateToVec_affine_of_b2_eq_zero_or_p_eq_one`
  (`ExtremeSet.lean`).

### 8. Continuity sharpness in Corollary 1 (`cor: globalobj`, `arxivsubmission.tex:1192-1199`)

- **Source statement**: The global optimal objective is piecewise linear in the model inputs,
  including capacity $\Gamma$.
- **Discrepancy**: The global optimal objective `globalOptObj P` is indeed piecewise affine over
  finitely many convex polyhedral regions (and antitone, lower semicontinuous, and right-continuous
  in $\Gamma$), but when $\delta_{21} > 0$ it can exhibit downward jump discontinuities from the
  left (where a clinic switches to $\alpha = 1$ and discontinuously drops its queue and
  $\delta_{21} Q$ deterioration to $0$). Thus the piecewise-affine decomposition requires half-open
  capacity intervals $[t_j, t_{j+1})$ rather than continuous piecewise linearity.
- **Lean witness & sharp theorems**: `Papers.arxiv_2207_05016.not_continuousOn_globalOptObj_exists`,
  `Papers.arxiv_2207_05016.globalOptObj_lowerSemicontinuousOn`,
  `Papers.arxiv_2207_05016.globalOptObj_rightContinuous`,
  `Papers.arxiv_2207_05016.cor_globalobj_piecewise_affine_cap`, and
  `Papers.arxiv_2207_05016.cor_globalobj_piecewise_affine` (`ExtremeSet.lean`).

### 9. Carryover buffer linearity in Lemma 1 (`lem: 2periodlemma`, `arxivsubmission.tex:1324-1328`)

- **Source statement**: The carryover buffers from Period 1 to Period 2 are continuous and linear
  functions of the decision variables.
- **Discrepancy**: The buffers `bufferS1`, `bufferS2C`, `bufferS2N`, `bufferS3` are indeed linear
  in the decision variables on Combinations 1–4 and 9–16, and on Combinations 6–8 when $\beta_2 = 0$.
  However, in Combination 6 with $\beta_2 > 0$, the proportional split of the LPED $s_2$ queue
  between Covid and Non-Covid patients depends nonlinearly on $H_2^C$, making `bufferS2C`
  nonlinear in $\Gamma$.
- **Lean counterexample & positive theorems**:
  `Papers.arxiv_2207_05016.c6_bufferS2C_nonlinear_in_gam`,
  `Papers.arxiv_2207_05016.buffers_eq_linear_of_comb_one_to_four_or_nine_to_sixteen`, and
  `Papers.arxiv_2207_05016.buffers_eq_linear_six_to_eight_of_b2_eq_zero` (`MultiPeriodDefs.lean`).

### 10. Unstated symmetry / fixed-$P(\text{covid})$ assumption in Lemma 3 (`lem: linearperiod1`, `arxivsubmission.tex:1384-1391`)

- **Source statement**: For every extreme point `sol2` in Period 2, the restricted global objective
  function for Period 1 is linear in the Period-1 decision variables.
- **Discrepancy**: The Period-2 system matrix depends on the effective Period-2 Covid fraction
  $P(\text{covid})^{\mathrm{eff}}$ whenever $\delta_{12} > 0$ or $\delta_{32} > 0$. Because
  $P(\text{covid})^{\mathrm{eff}}$ is a rational (non-constant) function of Period-1 carryovers in
  general, the restricted Period-2 objective (and combined two-period objective) along a fixed
  Period-2 basis can be strictly nonlinear even on a Combination-16 segment of Period 1. Linearity
  holds whenever the Period-2 basis is symmetric across Covid/Non-Covid clinics, or
  $\delta_{12} = \delta_{32} = 0$, or $P(\text{covid})^{\mathrm{eff}}$ is held constant.
- **Lean counterexample & repaired theorems**:
  `Papers.arxiv_2207_05016.lem_linearperiod1_asymmetric_nonlinear`,
  `Papers.arxiv_2207_05016.lem_linearperiod1_symmetric`,
  `Papers.arxiv_2207_05016.lem_linearperiod1_d12_d32_zero`, and
  `Papers.arxiv_2207_05016.lem_linearperiod1_fixed_pc` (`MultiPeriod.lean`).
