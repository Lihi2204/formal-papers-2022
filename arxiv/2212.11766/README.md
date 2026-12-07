# Long Bet Will Lose: Demystifying Seemingly Fair Gambling via Two-Armed Futurity Bandit

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, corollaries,
and illustrative constructions of `arXiv:2212.11766v1`.

## Formalization Notes

- **Title**: *Long bet will lose: demystifying seemingly fair gambling via two-armed Futurity bandit*
- **Authors**: Zengjing Chen, Huaijin Liang, Wei Wang, Xiaodong Yan
- **Source**: https://arxiv.org/abs/2212.11766 (`arXiv:2212.11766v1`)

During formalization of `arXiv:2212.11766v1` under standard Lean axioms, two mathematical
discrepancies in compiled intermediate claims were identified, verified by explicit counterexamples
on the paper's intended carriers under all standing assumptions, and repaired with sharp proved
statements. The paper's main theorems ($R_D = 2 Q S$, $Q > 0$, $S \ge 0$ with $S > 0 \iff p_A \neq
p_B$, and Parrondo's paradox for both deterministic periodic and i.i.d. random strategies) hold as
stated.

---

### 1. Sign Reversal Between Casino Profit and Player Net Gain in Two Intermediate Displays

#### Location in `arXiv:2212.11766v1`

1. Section "Method", Subsection "What is the relationship between different non-random mixing
   strategies?", first unlabelled lemma (`reconstruction.tex`,
   lines 627–632):
   $$R_D \stackrel{\text{lit.}}{=} 2 \left(p^\circ_D - \frac{r}{r+s} p^\circ_A - \frac{s}{r+s} p^\circ_B\right).$$
2. Section "Results", inline formula for the random mixing strategy $C$ following Theorem 1
   (`reconstruction.tex`, lines 289–292):
   $$R_C \stackrel{\text{lit.}}{=} f(p_\gamma (1 - p_A) + (1 - p_\gamma)(1 - p_B)) - p_\gamma f(1 - p_A) - (1 - p_\gamma) f(1 - p_B), \qquad f(z) = \frac{2 z^2}{1 + z}.$$

#### Mathematical analysis

In Section "Results" (, `reconstruction.tex:252-262`), the casino charges $1$ coin per
coup and pays the player mean revenue $\mu^*$, so the casino's expected profit per coup is $1 -
\mu^*$. Under fair single-arm win payouts $u_A = (1 - 2 p^\circ_A) / p_A$ and $u_B = (1 - 2
p^\circ_B) / p_B$, a fraction $r / (r + s)$ of coups play `armA` (contributing single-coup win
payout $(r / (r + s))(1 - 2 p^\circ_A)$) and a fraction $s / (r + s)$ of coups play `armB`
(contributing $(s / (r + s))(1 - 2 p^\circ_B)$), while the $J = 2$ Futurity refund pays $2$ coins
with asymptotic probability $p^\circ_D$. Therefore, the player's asymptotic mean payout per coup is
$$\mu^*_D = 1 - \frac{2 r}{r + s} p^\circ_A - \frac{2 s}{r + s} p^\circ_B + 2 p^\circ_D,$$
and the casino's asymptotic profit expectation per coup $R_D = 1 - \mu^*_D$ is
$$R_D = 2 \left(\frac{r}{r+s} p^\circ_A + \frac{s}{r+s} p^\circ_B - p^\circ_D\right),$$
not $2 (p^\circ_D - \frac{r}{r+s} p^\circ_A - \frac{s}{r+s} p^\circ_B)$. The literal formula in
lines 627–632 equals $\mu^*_D - 1 = -R_D$ (the player's asymptotic net gain per coup). In the next
subsection ("How is the casino's asymptotic profit expectation calculated?"), the two-block
expression $R_{D_1}$ (`reconstruction.tex:664`) and Lemma 3 (,
`reconstruction.tex:665-672`) restore the correct sign, yielding $R_D = 2 Q S \ge 0$, so the sign
slip is localized to lines 627–632.

Similarly, since $2 p^\circ(1 - z) = \frac{2(1 - z) z^2}{1 - z^2} = \frac{2 z^2}{1 + z} = f(z)$ is
strictly convex on $(0, 1)$, Jensen's inequality gives $f(\bar z) < p_\gamma f(1 - p_A) + (1 -
p_\gamma) f(1 - p_B)$ for $\bar z = p_\gamma (1 - p_A) + (1 - p_\gamma)(1 - p_B)$ whenever
$p_\gamma \in (0, 1)$ and $p_A \neq p_B$. Consequently, the casino's asymptotic profit expectation
per coup under the i.i.d. random strategy $C$ is
$$R_C = p_\gamma f(1 - p_A) + (1 - p_\gamma) f(1 - p_B) - f(\bar z) > 0,$$
opposite in sign to the literal expression $f(\bar z) - p_\gamma f(1 - p_A) - (1 - p_\gamma)
f(1 - p_B)$ at lines 291–292.

#### Verified counterexamples and formal repairs

- **Periodic strategy counterexample and player-gain identification**:
  - `Papers.arxiv_2212_11766.literalPeriodicProfitFormula_eq_neg` (`ProfitFormula.lean`): proves
    `literalPeriodicProfitFormula W pA pB = -patternCasinoProfit W pA pB`.
  - `Papers.arxiv_2212_11766.literalPeriodicProfitFormula_counterexample` (`ProfitFormula.lean`):
    for $W = [A, B]$, $p_A = 4/5 \in (0, 1)$, and $p_B = 1/5 \in (0, 1)$, proves
    `literalPeriodicProfitFormula [Arm.armA, Arm.armB] (4 / 5) (1 / 5) = -25 / 126 < 0`,
    contradicting $R_D > 0$.
  - `Papers.arxiv_2212_11766.tendsto_periodic_playerNetProfit_literalFormula`
    (`LongRunProfitability.lean`): proves on `futurityGameMeasure` that the Cesàro average of the
    player's expected net gain `coupPlayerPayout - 1` converges to `literalPeriodicProfitFormula`,
    while `tendsto_periodic_casinoProfit` (`StochasticLimit.lean`) proves that the Cesàro average
    of the casino's expected profit `coupCasinoProfit = 1 - coupPlayerPayout` converges to the
    repaired `patternCasinoProfit`.
- **Random strategy counterexample and formal repair**:
  - `Papers.arxiv_2212_11766.literalRandomStrategyFormula_eq_neg` (`StrictPositivity.lean`):
    proves `literalRandomStrategyFormula pGamma pA pB = -randomStrategyCasinoProfit pGamma pA pB`.
  - `Papers.arxiv_2212_11766.literalRandomStrategyFormula_counterexample`
    (`StrictPositivity.lean`): for $p_\gamma = 1/2$, $p_A = 4/5$, and $p_B = 1/5$, proves
    `literalRandomStrategyFormula (1 / 2) (4 / 5) (1 / 5) = -1 / 18 < 0`.
  - `Papers.arxiv_2212_11766.tendsto_randomStrategy_casinoProfit` (`StochasticLimit.lean`) and
    `Papers.arxiv_2212_11766.randomStrategyCasinoProfit_pos_iff` (`StrictPositivity.lean`):
    prove Cesàro convergence on `randomStrategyMeasure` to `randomStrategyCasinoProfit` and strict
    positivity for all $p_\gamma \in (0, 1)$ and $p_A \neq p_B$ in $(0, 1)$.

---

### 2. Sign-Minimality Sub-Claims in Lemma 4 When Parity Excursions Nest

#### Location in `arXiv:2212.11766v1`

Section "Method", Lemma 4 (, `reconstruction.tex`,
lines 715–721): for $\delta > 1$ and $0 < j < \delta$, if $\eta(i, i + j) < 0$, Lemma 4 asserts
that there exists either $0 < m \le j$ with $m$ odd and $\eta(i, i + m) < 0$ such that
- no $0 < m_0 < m$ and no $0 < n_0 < m$ satisfy $\eta(i, i + m_0) < 0$ or $\eta(i + n_0, i + m) <
  0$,

or $0 \le n < j$ with $j - n$ odd and $\eta(i + n, i + j) < 0$ such that
- no $n < m'_0 < j$ and no $n < n'_0 < j$ satisfy $\eta(i + n, i + m'_0) < 0$ or
  $\eta(i + n'_0, i + j) < 0$.

#### Mathematical analysis

Let $\sigma_k = (-1)^{c_k - k} \in \{\pm 1\}$ denote the vertex parity sign (`negParityStep c k`,
equal to $+1$ when $c_k - k$ is even and $-1$ when $c_k - k$ is odd). Because the number of
positive blocks in $[c_u, c_v]$ is $(c_v - c_u + 1) - (v - u + 1) = (c_v - v) - (c_u - u)$, one has
$\eta(u, v) = \xi(c_u, c_v) < 0$ for $1 \le u \le v$ if and only if $c_v - c_u \not\equiv v - u
\pmod 2$, equivalently $\sigma_u \neq \sigma_v$ (`etaFactor_lt_zero_iff`). In particular, when $m$
is odd, $\eta(i, i + m) < 0$ holds whenever $c_{i+m} - c_i$ is even ($\sigma_i \neq \sigma_{i+m}$),
which occurs both for balanced zero-sum parity excursions ($\sum_{k=i}^{i+m} \sigma_k = 0$ across
the $m + 1$ vertices $k \in \{i, \dots, i + m\}$) and for unbalanced odd-offset intervals where
$\sigma_i \neq \sigma_{i+m}$. Moreover, even on a minimal balanced zero-sum excursion of odd offset
$m \ge 3$ (for example $(\sigma_i, \sigma_{i+1}, \sigma_{i+2}, \sigma_{i+3}) = (+1, +1, -1, -1)$),
interior sub-intervals such as $[i + 1, i + 2]$ or $[i, i + 2]$ have opposite endpoint signs
$\sigma_u \neq \sigma_v$ and therefore satisfy $\eta(u, v) < 0$, providing a counterexample to the literal exclusion of
all interior sub-pairs with $\eta < 0$.

Specifically:
- For $h = 3$, $r = (1, 1, 1)$, $s = (1, 1, 2)$, $p_A = 1/3$, and $p_B = 2/3$, the negative-block
  list in $\{1, \dots, 6\}$ is $[1, 2, 3, 4, 5]$ ($\delta = 5 > 1$). Taking $i = 3$ and
  $j = 4 < 5$ gives $\eta(3, 7) < 0$, yet every odd $m \in \{1, 3\}$ and every $n \in \{1, 3\}$
  ($0 \le n < 4$ with $4 - n$ odd) violates the literal sign-minimality condition
  (`lemma4_literal_counterexample_three`).
- For $h = 4$, $r = (1, 1, 1, 1)$, $s = (1, 1, 1, 2)$, $p_A = 1/3$, and $p_B = 2/3$, the
  negative-block list in $\{1, \dots, 8\}$ is $[1, 2, 3, 4, 5, 6, 7]$ ($\delta = 7 > 1$). Taking
  $i = 4$ and $j = 6 < 7$ gives $\eta(4, 10) < 0$, yet every candidate $m \in \{1, 3, 5\}$ and
  $n \in \{1, 3, 5\}$ violates the literal sign-minimality condition
  (`lemma4_literal_counterexample`).

Replacing raw $\eta < 0$ sub-pair exclusion by minimal zero-sum vertex-parity excursions
(`IsMinimalBalancedNegPair c u v`, requiring $u < v$, $\sum_{k=u}^v \sigma_k = 0$, and
$\sum_{k=u}^w \sigma_k \neq 0$ for all $u \le w < v$) restores unique left/right pairing and both
recursive factorizations used in the paper's proof of $Q > 0$:
$$\eta(i, i + j) = -\lvert\eta(i, i + m)\rvert\,\xi(c_{i+m} + 1, c_{i+j})
  \quad\text{or}\quad
  \eta(i, i + j) = -\xi(c_i, c_{i+n} - 1)\,\lvert\eta(i + n, i + j)\rvert.$$

#### Verified counterexamples and formal repair

- `Papers.arxiv_2212_11766.lemma4_literal_counterexample_three` (`StrictPositivity.lean`):
  explicit counterexample on $h = 3$, $r = (1, 1, 1)$, $s = (1, 1, 2)$, $p_A = 1/3$, $p_B = 2/3$
  ($\delta = 5 > 1$, $i = 3$, $j = 4 < 5$).
- `Papers.arxiv_2212_11766.lemma4_literal_counterexample` (`StrictPositivity.lean`): explicit
  counterexample on $h = 4$, $r = (1, 1, 1, 1)$, $s = (1, 1, 1, 2)$, $p_A = 1/3$, $p_B = 2/3$
  ($\delta = 7 > 1$, $i = 4$, $j = 6 < 7$).
- `Papers.arxiv_2212_11766.IsMinimalBalancedNegPair` (`Defs.lean`) and
  `Papers.arxiv_2212_11766.lemma4_minimal_balanced_negPair`,
  `Papers.arxiv_2212_11766.isMinimalBalancedNegPair_right_unique`,
  `Papers.arxiv_2212_11766.isMinimalBalancedNegPair_left_unique` (`StrictPositivity.lean`):
  prove that whenever $\delta > 1$, $1 \le i$, $0 < j < \delta$, and $\eta(i, i + j) < 0$, either
  there exists $0 < m \le j$ with $m$ odd giving a minimal balanced excursion $(i, i + m)$ with
  $\eta(i, i + m) < 0$ and the fourth factorization, or there exists $0 \le n < j$ with $j - n$ odd
  giving a minimal balanced excursion $(i + n, i + j)$ with $\eta(i + n, i + j) < 0$ and the second
  factorization, with unique minimal endpoints, establishing
  `Papers.arxiv_2212_11766.structureFactorQ_pos` ($Q > 0$).

## Source & Attribution

- **Title**: *Long bet will lose: demystifying seemingly fair gambling via two-armed Futurity bandit*
- **Author(s)**: Zengjing Chen, Huaijin Liang, Wei Wang, Xiaodong Yan
- **Copyright**: Copyright © 2022 Zengjing Chen, Huaijin Liang, Wei Wang, Xiaodong Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.11766 (`arXiv:2212.11766v1`); arXiv q-fin.GN (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

The two-armed $J = 2$ Futurity slot machine charges $1$ coin per coup, offers two arms `armA` and
`armB` with winning probabilities $p_A, p_B \in (0, 1)$ and single-coup winning rewards $u_A, u_B$,
and additionally awards a $2$-coin Futurity refund whenever the player records two consecutive
losses (`failurePointer ω n + 1 = 2` on a losing coup $\omega_n = \mathrm{false}$), resetting the
consecutive-loss counter to $0$ immediately afterward.

When each arm is calibrated to be individually asymptotically fair (`fairWinReward pA`,
`fairWinReward pB`), playing either `armA` alone or `armB` alone yields zero asymptotic expected
profit for both the player and the casino. Solving the non-random mixed-strategy problem posed by
Ethier and Lee for $J = 2$, Chen, Liang, Wang, and Yan prove that under **every** deterministic
periodic strategy `W` that plays both arms at least once per period—as well as under every i.i.d.
random mixing strategy $C$ with parameter $p_\gamma \in (0, 1)$—the casino's Cesàro expected profit
per coup converges to a closed-form limit $R_D = 2 Q S$ (respectively $R_C = p_\gamma f(1 - p_A) +
(1 - p_\gamma) f(1 - p_B) - f(p_\gamma (1 - p_A) + (1 - p_\gamma)(1 - p_B))$, where $f(z) =
2 z^2 / (1 + z)$) that is strictly positive if and only if $p_A \neq p_B$, and zero if and only if
$p_A = p_B$.

## Module Map

All Lean declarations are placed in `namespace Papers.arxiv_2212_11766` and exported by
`Papers/arxiv_2212_11766.lean`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2212_11766/Defs.lean` | Canonical infinite product probability measures (`futurityGameMeasure`, `randomStrategyMeasure`), sample-path failure pointer `failurePointer`, Futurity award events, per-coup payouts and casino profits, periodic and alternating strategies, structure factor `structureFactorQ`, parameter factor `parameterFactorS`, negative-block operators (`xiFactor`, `etaFactor`, `negBlockList`), nested Horner polynomials (`nestedBlockPoly`), and minimal balanced parity excursions (`IsMinimalBalancedNegPair`). |
| `Papers/arxiv_2212_11766/StochasticLimit.lean` | Sample-path reset-at-$2$ renewal characterization of `futurityAwardEvent n` by odd all-loss prefixes or most recent win at lag $2k$ (`mem_futurityAwardEvent_iff_last_win`), exact finite-time Futurity probabilities on `Measure.infinitePi`, single-arm fairness calibration (`singleArmPlayerMeanRevenue_fair`, `tendsto_singleArmA_casinoProfit_zero`, `tendsto_singleArmB_casinoProfit_zero`), and Cesàro convergence under arbitrary periodic and i.i.d. random strategies (`tendsto_periodic_futurityProb`, `tendsto_periodic_casinoProfit`, `tendsto_randomStrategy_casinoProfit`). |
| `Papers/arxiv_2212_11766/StrictPositivity.lean` | Negative-block factorizations, repaired minimal balanced negative-pair theorem (`lemma4_minimal_balanced_negPair`, `isMinimalBalancedNegPair_right_unique`, `isMinimalBalancedNegPair_left_unique`) and counterexamples to the unstrengthened Lemma 4 sub-claims, nested Horner decomposition of $Q$ and proof of $Q > 0$ (`structureFactorQ_pos`), strict convexity of $f(z) = 2 z^2 / (1 + z)$ (`strictConvexOn_futurityConvexFun`), and $S > 0 \iff p_A \neq p_B$ (`parameterFactorS_pos_iff`, `randomStrategyCasinoProfit_pos_iff`). |
| `Papers/arxiv_2212_11766/PatternReduction.lean` | Cyclic rotation invariance of `patternFuturityProb` and `patternCasinoProfit` (`patternFuturityProb_rotate`, `patternCasinoProfit_rotate`), reduction of any mixed pattern `W` to a cyclic rotation of `alternatingPattern h rRun sRun` (`exists_rotate_eq_alternatingPattern`), partial block-merging patterns, and the six-coup round-table equality $p^\circ_{AABABA} = p^\circ_{ABABAA}$ (`patternFuturityProb_example_roundTable`). |
| `Papers/arxiv_2212_11766/ProfitFormula.lean` | Periodic backward recurrence for block Horner polynomials `blockPolyY` (`blockPolyY_periodic`, `blockPolyY_step`), closed-form identity $R_D = 2 Q S$ (`patternCasinoProfit_alternatingPattern`), and two-block specialization (`patternCasinoProfit_twoBlock`). |
| `Papers/arxiv_2212_11766/BlockSwap.lean` | Arm-swap symmetry (`patternCasinoProfit_map_swapArm`), adjacent block-swap profit difference formula (`patternCasinoProfit_sub_swappedLast`), and telescoping coalescing reduction from an arbitrary $2h$-block alternating strategy to $A^r B^s$ (`patternCasinoProfit_alternating_eq_twoBlock_add_sum_coalesced`). |
| `Papers/arxiv_2212_11766/LongRunProfitability.lean` | End-to-end stochastic convergence to $2 Q S$ (`tendsto_alternatingPattern_casinoProfit_eq_two_mul_Q_mul_S`), nonnegativity and strict positivity criteria (`patternCasinoProfit_nonneg`, `patternCasinoProfit_pos_iff`, `patternCasinoProfit_eq_zero_iff`), Parrondo's paradox for periodic and random strategies (`parrondo_paradox_twoArmed_futurity`, `parrondo_paradox_randomStrategy`), sample-path cumulative profit identity (`sum_coupCasinoProfit_eq`), Horner $(0, 1)$ bounds (`nestedBlockPoly_mem_Ioo`), and the ten-block illustrative strategy $\boldsymbol{a} = (2, 1, 2, 2, 1, 2, 1, 2, 2, 1)$. |

## Verification & Scope

- **Axiom footprint**: Every declaration in `Papers.arxiv_2212_11766` is proved under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero
  megatheorems, and zero unproved conjecture or preprint hypotheses.
- **Empirical simulations and qualitative remarks**: Numerical Monte Carlo trajectories, empirical
  slot-machine parameter tables, and simulation plots in Section "Experiment", together with the
  qualitative empirical observation in Section "Method" (`reconstruction.tex:662`) that casino
  profit tends to correlate positively with arm-switching frequency, are empirical/illustrative
  content rather than mathematical theorems; the exact sample-path accounting formula from Section
  "Experiment" (`reconstruction.tex:468`) is proved in `sum_coupCasinoProfit_eq`.
- **Formalization notes**: Two localized mathematical discrepancies in intermediate expressions of
  `arXiv:2212.11766v1` (a reversed subtraction sign between casino profit and player net gain in
  two intermediate displays, and nested-excursion edge cases in the sign-minimality sub-claims of
  Lemma 4) are documented with formal counterexamples and proved repairs in
  `## Formalization Notes`.
