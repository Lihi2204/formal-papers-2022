# On Zero-Sum Two Person Perfect Information Semi-Markov Games (`arXiv:2201.00179v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sagnik Sinha and Kushal Guha Bakshi, *On Zero-Sum Two Person Perfect
Information Semi-Markov Games* (`arXiv:2201.00179v2`, `main.tex`).

## Source & Attribution

- **Title**: *On Zero-Sum Two Person Perfect Information Semi-Markov Games*
- **Author(s)**: S. Sinha, K. G. Bakshi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2201.00179 (`arXiv:2201.00179v2`); arXiv cs.GT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical
  formalization adapted from the source preprint. No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all definitions, strategy classes, algorithms, main theorems, and numerical
  examples of `main.tex` (`arXiv:2201.00179v2`, Sections 1–5) inside
  namespace `Papers.arxiv_2201_00179`:
  - Section 2.1–2.2 (`FiniteSemiMarkovGame`, `AdmissibleTriplet`, `IsPerfectInformation`, strategy
    hierarchy $\Pi_1, \Pi_2, F_1, F_2, F_1^s, F_2^s, \xi_1, \xi_2, \xi_1^{sp}, \xi_2^{sp}$,
    transition matrices $Q(f, g)$, limiting ratio payoff, Cesàro ratio reduction, and
    Ionescu–Tulcea behavioral path measures `behavioralPathMeasure` via `ofSojournMeasures`).
  - Section 3, Theorem 1 and Definition 3 behavioral optimality: both the paper's
    conditional $2 \times 2$ separable-Cesàro proof (`exists_isOptimalPureSemiStationaryPair_of_hasSeparableCesaroLimit`)
    and a full unconditional proof over both pure semi-stationary strategies and all behavioral
    strategies $\Pi_1 \times \Pi_2$ (`exists_isBehavioralOptimalPair_of_isPerfectInformation`,
    `isBehavioralValueVector_of_isPerfectInformation`,
    `exists_isOptimalPureSemiStationaryPair_of_isPerfectInformation`) via Dinkelbach reward
    reduction, discounted Bellman contraction, Blackwell optimality, Laurent resolvent expansion, and
    behavioral trajectory telescoping.
  - Section 4, Lazari–Lozovanu characteristic-polynomial quotient algorithm for computing $Q^*$ and
    Kemeny–Snell Cesàro convergence.
  - Section 5, the 4-state numerical PISMG example (`sectionFivePISMG`), verified for both pure
    payoff matrices and full behavioral optimality.
- **Regularity hypothesis made explicit**: In `main.tex` (lines
  165–166, 181–183, 189, and 219), the limiting ratio average payoff denominators
  $\mathbb{E}_{\pi_1,\pi_2}[\sum_{m=1}^n \bar{\tau}(X_m, A_m, B_m) \mid X_1 = s]$ and
  $[Q^*(f, g)\bar{\tau}(f, g)](s)$ implicitly require strictly positive expected sojourn times.
  `FiniteSemiMarkovGame` (`SemiMarkovGame.lean`) makes this standard semi-Markov regularity
  assumption explicit via `sum_transitionProb_mul_condSojournMean_pos`
  (`0 < Γ.expectedSojourn s i j` for all admissible triplets `(s, i, j)`), matched by
  `FiniteSojournMeasureGame.sojourn_pos` (`BehavioralPath.lean`) and
  `FiniteSemiMarkovGame.ofExpectedSojourn`.
- **Formalization Notes & Discrepancies**: As detailed in [Formalization Notes](#formalization-notes), the paper's proof of Theorem 1
  assumes a separable Cesàro decomposition (line 256) and uses an invalid unweighted-sum step
  (lines 308 and 368), both refuted by explicit Lean 4 counterexamples
  (`threeStateCounterexamplePISMG` and `exists_pos_weights_weighted_sum_pos_unweighted_sum_neg`), and
  Section 5 prints intermediate one-step matrices and altered rational payoff entries (with state 4
  saddle pair `(f₁, g₂)` / `0.9` in place of exact `(f₃, g₂)` / `364/137`). Theorem 1 itself holds
  unconditionally and is proved unconditionally here.

## Module Map

- [`Papers/arxiv_2201_00179.lean`](Papers/arxiv_2201_00179/): Root library import re-exporting all
  ten formalization modules.
- [`ShapleySaddle.lean`](Papers/arxiv_2201_00179/ShapleySaddle.lean): Pure matrix saddle points (`IsPureMatrixSaddlePoint`,
  bridged to `IsSaddlePointOn`, `GameTheory.maximinValue`, and `GameTheory.minimaxValue`),
  $2 \times 2$ submatrix cycle analysis (`HasTwoByTwoSaddlePoint`, `IsStrictCycleCaseOne`,
  `IsStrictCycleCaseTwo`), Shapley's Theorem 2.1
  (`exists_isPureMatrixSaddlePoint_of_forall_hasTwoByTwoSaddlePoint`), separable ratio payoff
  matrices (`separableRatioMatrix`, `cesaroSeparableRatioMatrix`), and weight-dropping
  counterexample (`exists_pos_weights_weighted_sum_pos_unweighted_sum_neg`).
- [`CesaroMatrix.lean`](Papers/arxiv_2201_00179/CesaroMatrix.lean): Four-step Lazari–Lozovanu characteristic-polynomial
  quotient algorithm (`lazariOneMultiplicity`, `lazariQuotientPoly`, `lazariQuotientMatrix`,
  `cesaroLimitMatrix`), row-stochasticity (`isStochasticMatrix_cesaroLimitMatrix`), Kemeny–Snell
  Cesàro convergence (`tendsto_cesaroPartialMatrix`, `tendsto_cesaro_ratio`,
  `liminf_cesaro_ratio_eq`), and uniqueness criterion (`cesaroLimitMatrix_eq_of_mul_eq_of_sub_eq`).
- [`SemiMarkovGame.lean`](Papers/arxiv_2201_00179/SemiMarkovGame.lean): Core game structure (`FiniteSemiMarkovGame`,
  `AdmissibleTriplet`), strategy classes and embeddings, Definition 1 (`IsPerfectInformation`),
  Definition 2 (`transitionMatrix`), stationary ratio payoffs (`limitingRatioPayoff`,
  `cesaroRatioPayoff`), Definition 3 (`IsOptimalPureSemiStationaryPair`), and conditional Theorem 1
  under `HasSeparableCesaroLimit`.
- [`ThreeStateCounterexample.lean`](Papers/arxiv_2201_00179/ThreeStateCounterexample.lean): Concrete 3-state PISMG
  (`threeStateCounterexamplePISMG`) refuting equation (256)
  (`not_hasSeparableCesaroLimit_threeStateCounterexamplePISMG`) and the $2 \times 2$ submatrix claim
  (`isStrictCycleCaseOne_threeStateCounterexamplePISMG`,
  `not_hasTwoByTwoSaddlePoint_threeStateCounterexamplePISMG`), while certifying the full-matrix pure
  saddle point `(threeStatePureI 1 0, threeStatePureII 0)` with value `1`.
- [`BehavioralPath.lean`](Papers/arxiv_2201_00179/BehavioralPath.lean): Sojourn-distribution bridge
  (`FiniteSojournMeasureGame`, `FiniteSemiMarkovGame.ofSojournMeasures`,
  `FiniteSemiMarkovGame.toSojournMeasureGame`), Ionescu–Tulcea path measure
  (`behavioralPathMeasure`),
  coordinate and conditional expectation identities, pure-support nullification, semi-stationary
  collapse, general behavioral payoff (`behavioralPayoff`), and Definition 3 value/optimality over
  $\Pi_1 \times \Pi_2$ (`IsBehavioralValueVector`, `IsBehavioralOptimalPair`).
- [`Example.lean`](Papers/arxiv_2201_00179/Example.lean): Section 5 four-state PISMG (`sectionFivePISMG`), exact Cesàro
  limiting matrices (`sectionFiveCesaroF1`–`sectionFiveCesaroF4`), exact payoff matrices
  (`sectionFiveExactPayoffMatrix`), exact optimal pair `(sectionFiveOptimalI, sectionFiveOptimalII)`
  and value vector `sectionFiveValueVector`, and comparison with printed matrices
  (`printedCesaroF1`, `printedCesaroF2`, `printedMatrixA1`–`printedMatrixA4`).
- [`DiscountedBellman.lean`](Papers/arxiv_2201_00179/DiscountedBellman.lean): Reward rewiring (`withReward`), discounted
  Bellman contraction (`bellmanOp`, `contractingWith_bellmanOp`, `discountedValue`), pure resolvent
  calculus (`pureDiscountedValue`), and discounted saddle pairs (`exists_discounted_saddle_pair`).
- [`BlackwellInterval.lean`](Papers/arxiv_2201_00179/BlackwellInterval.lean): Cesàro deviation matrix
  (`cesaroDeviationMatrix`) and polynomial rational-function Blackwell interval theorem
  (`exists_blackwell_pure_pair`).
- [`LaurentGainBias.lean`](Papers/arxiv_2201_00179/LaurentGainBias.lean): Laurent resolvent expansion near $\beta = 1$
  (`tendsto_pureDiscountedValue_sub_laurent`, `tendsto_one_sub_smul_pureDiscountedValue`) and
  multichain gain–bias optimality certificate (`exists_multichain_pure_pair`).
- [`DinkelbachBehavioral.lean`](Papers/arxiv_2201_00179/DinkelbachBehavioral.lean): Dinkelbach parameterized game
  (`dinkelbachGame`), gain–bias trajectory telescoping (`behavioralPayoff_ge_of_gain_bias`,
  `behavioralPayoff_le_of_gain_bias`), unconditional Theorem 1 over $\Pi_1 \times \Pi_2$ and
  $\xi_1^{sp} \times \xi_2^{sp}$ (`exists_isBehavioralOptimalPair_of_isPerfectInformation`,
  `isBehavioralValueVector_of_isPerfectInformation`,
  `exists_isOptimalPureSemiStationaryPair_of_isPerfectInformation`), and behavioral optimality for
  both concrete examples (`isBehavioralOptimalPair_threeStateCounterexamplePISMG`,
  `isBehavioralOptimalPair_sectionFivePISMG`).
- [Formalization Notes](#formalization-notes): Verified mathematical and typographical discrepancies in
  `arXiv:2201.00179v2`.

## Verification

Verified under Lean `v4.36.0` (`warningAsError = true`, standard Lean axioms) via scoped
`lake build`, scoped `module-system`, `#check @` /
`#print axioms` probes across all public declarations, and standard verification checks.

## Formalization Notes

### Statement and Proof Discrepancies (`arXiv:2201.00179v2`)

Formalization notes for Sagnik Sinha and Kushal Guha Bakshi, *On Zero-Sum Two Person Perfect
Information Semi-Markov Games* (`arXiv:2201.00179v2`,
`main.tex`). All discrepancies below are verified in Lean 4 on
genuine canonical carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Separable Cesàro Formula and $2 \times 2$ Submatrix Claim (`main.tex`, lines 256 and 386)

- **Source passage (`main.tex`, Section 3, proof of Theorem 1
  , lines 256 and 386, `arXiv:2201.00179v2`)**:
  The unnumbered display formula at line 256 expresses the Cesàro limiting transition probabilities
  $q^*(t \mid s, f, g)$ for $t \in S_1$ as $q^*(t \mid s, f_{i.})$ depending only on Player I's
  stationary strategy $f_{i.}$, and $q^*(v \mid s, f, g)$ for $v \in S_2$ as $q^*(v \mid s, g_{.j})$
  depending only on Player II's stationary strategy $g_{.j}$. From that decomposition, lines 259–386
  argue that every $2 \times 2$ submatrix of the pure stationary payoff matrix $A(s)$ admits a pure
  saddle point, concluding Theorem 1 at line 386 via Shapley's Theorem 2.1 (1964).
- **Discrepancy**:
  Although the one-step transition probabilities $q(s' \mid s, f, g)$ of a PISMG decouple by
  state controller, the Cesàro limiting matrix $Q^*(f, g)$ of a general multichain or coupled
  Markov chain depends jointly on both players' actions across $S_1$ and $S_2$ when $|S_1| \ge 2$
  or $|S_2| \ge 2$. Moreover, a $2 \times 2$ submatrix of $A(s)$ varying choices across two
  states of the same player can fail to possess a pure saddle point.
- **Lean 4 counterexample (`Papers/arxiv_2201_00179/ThreeStateCounterexample.lean`)**:
  `Papers.arxiv_2201_00179.threeStateCounterexamplePISMG` is a finite 3-state PISMG
  (`isPerfectInformation_threeStateCounterexamplePISMG`) with $S_1 = \{0, 1\}$, $S_2 = \{2\}$,
  unit expected sojourn times $\bar{\tau} \equiv 1$, deterministic transitions $0, 1 \to 2$ and
  $2 \xrightarrow{j=0} 0$, $2 \xrightarrow{j=1} 1$, and immediate rewards
  $r(0, i, \_) = 2 \cdot \mathbf{1}_{i=1}$, $r(1, i, \_) = 2 \cdot \mathbf{1}_{i=0}$, and
  $r(2, \_, \_) = 0$.
  - `not_hasSeparableCesaroLimit_threeStateCounterexamplePISMG` proves that the separable Cesàro
    formula at line 256 fails, since `cesaroMatrix_threeState_g0` gives $Q^*(f, g_0)_{0, 0} = 1/2$
    whereas `cesaroMatrix_threeState_g1` gives $Q^*(f, g_1)_{0, 0} = 0$.
  - `isStrictCycleCaseOne_threeStateCounterexamplePISMG` and
    `not_hasTwoByTwoSaddlePoint_threeStateCounterexamplePISMG` prove that the $2 \times 2$
    submatrix of `purePayoffMatrix s` on $\{f_{(0,0)}, f_{(1,1)}\} \times \{g_0, g_1\}$ is
    $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, which exhibits Case 1 and has no pure saddle
    point.
- **Resolution**:
  Theorem 1 itself remains true unconditionally for every finite PISMG. In addition to the
  conditional proof assuming `HasSeparableCesaroLimit`
  (`FiniteSemiMarkovGame.exists_isOptimalPureSemiStationaryPair_of_hasSeparableCesaroLimit` in
  `SemiMarkovGame.lean`), `DinkelbachBehavioral.lean` establishes the full unconditional theorem
  over both pure semi-stationary strategies and all behavioral strategies $\Pi_1 \times \Pi_2$
  (`FiniteSemiMarkovGame.exists_isBehavioralOptimalPair_of_isPerfectInformation`,
  `FiniteSemiMarkovGame.isBehavioralValueVector_of_isPerfectInformation`, and
  `FiniteSemiMarkovGame.exists_isOptimalPureSemiStationaryPair_of_isPerfectInformation`) via
  Dinkelbach reduction, discounted Bellman contraction, Blackwell optimality, Laurent resolvent
  expansion, and Ionescu–Tulcea behavioral path telescoping. For the 3-state counterexample, the
  full $4 \times 2$ payoff matrix nonetheless has the pure saddle point $(f_{(1,0)}, g_0)$ with
  value $1$ against all behavioral strategies
  (`exists_isOptimalPureSemiStationaryPair_threeStateCounterexamplePISMG`,
  `isBehavioralOptimalPair_threeStateCounterexamplePISMG`).

### 2. Unweighted Sum Step in Case 1 and Case 2 (`main.tex`, lines 308 and 368)

- **Source passage (`main.tex`, Section 3, lines 308 and 368,
  `arXiv:2201.00179v2`)**:
  In passing from equations (3.5)–(3.8) to (3.9)–(3.10) (Case 1) and from (3.15)–(3.18) to
  (3.19)–(3.20) (Case 2), the text uses $0 < q^*(s' \mid s, a) < 1$ to drop the unequal positive
  products $q^*(t \mid s, \cdot)\,q^*(v \mid s, \cdot)$ and conclude positivity of the unweighted
  sum. (Several subscript typos also appear in the expanded display equations (3.6)–(3.20), e.g.,
  `r(t,.2)` and `\tau(t,.2)`, and the strict interior condition $0 < q^* < 1$ fails on absorbing
  or unreachable states.)
- **Discrepancy and Lean 4 counterexample (`Papers/arxiv_2201_00179/ShapleySaddle.lean`)**:
  Dropping unequal positive weights $q_1, q_2 \in (0, 1)$ from $q_1 x_1 + q_2 x_2 > 0$ does not
  imply $x_1 + x_2 > 0$, as witnessed by
  `Papers.arxiv_2201_00179.exists_pos_weights_weighted_sum_pos_unweighted_sum_neg`
  ($q_1 = 3/4, q_2 = 1/4, x_1 = 1, x_2 = -2$ satisfies $q_1 x_1 + q_2 x_2 = 1/4 > 0$ and
  $x_1 + x_2 = -1 < 0$).
- **Repair**:
  In `Papers/arxiv_2201_00179/ShapleySaddle.lean`, `not_isStrictCycleCaseOne_separableRatioMatrix`
  and `not_isStrictCycleCaseTwo_separableRatioMatrix` directly clear the strictly positive
  denominators $T_1(i) + T_2(j) > 0$ (comparing against $\max / \min$ entries of the $2 \times 2$
  submatrix) without dropping weights or requiring $0 < q^* < 1$, recovering
  `exists_isPureMatrixSaddlePoint_cesaroSeparableRatioMatrix` cleanly.

### 3. Section 5 Cesàro Matrices, Payoff Tables, and State-4 Optimal Strategy (`main.tex`, lines 441–506)

- **Source passage (`main.tex`, Section 5, lines 441–506,
  `arXiv:2201.00179v2`)**:
  For the 4-state PISMG example defined on lines 404–440, lines 441–466 display Cesàro limiting
  matrices $Q^*(f_k, g_l)$, lines 466–506 display the resulting undiscounted payoffs and $4 \times 4$
  payoff matrices $A^1, A^2, A^3, A^4$, and line 506 states the optimal pure semi-stationary
  strategy pair $f^* = (f_3, f_3, f_1, f_1)$, $g^* = (g_3, g_3, g_3, g_2)$ with value vector
  $(2.2985, 2.2985, 2.9, 0.9)$.
- **Discrepancies and Lean 4 witnesses (`Papers/arxiv_2201_00179/Example.lean`)**:
  1. **Printed $Q^*$ matrices (lines 441–466)**:
     - Line 441 prints the label $Q^*(f_1, g_1) = Q^*(f_2, g_1) = Q^*(f_3, g_1) = Q^*(f_4, g_1) =$
       followed by a single matrix (`printedCesaroF1`, intended for $Q^*(f_1, g_j)$ since the matrix
       is independent of $j$), where row 4 is printed as $(1/2, 1/2, 0, 0)$ instead of the exact
       stationary distribution $(1/4, 1/4, 1/2, 0)$ (`sectionFiveCesaroF1`), because state 4 jumps
       with probability $1/2$ to state 1 and $1/2$ to the absorbing state 3
       (`printedCesaroF1_mul_ne_self` proves $Q(f_1, g_1) Q_{\mathrm{printed}}^* \ne Q_{\mathrm{printed}}^*$).
     - The printed matrices for $Q^*(f_2, g_j)$, $Q^*(f_3, g_j)$, and $Q^*(f_4, g_j)$ reproduce the
       one-step transition matrices $Q(f_k, g_j)$ rather than the Cesàro limits
       `sectionFiveCesaroF2`, `sectionFiveCesaroF3`, `sectionFiveCesaroF4`
       (`printedCesaroF2_mul_ne_self` proves $(Q_{\mathrm{printed}}^*)^2 \ne Q_{\mathrm{printed}}^*$;
       exact limits are verified via `cesaroMatrix_sectionFive_f1`–`cesaroMatrix_sectionFive_f4`).
  2. **Printed payoff tables $A^1, A^2, A^4$ and state-4 optimal pair (lines 466–506)**:
     - `purePayoffMatrix_sectionFive_eq` establishes the exact rational payoff tables
       `sectionFiveExactPayoffMatrix`:
       - States 1 and 2 (`s = 0, 1`): rows $f_1, f_2, f_3, f_4$ are constant equal to
         $\frac{21}{10} = 2.1$, $\frac{134}{73} \approx 1.8356$, $\frac{154}{67} \approx 2.2985$, and
         $2$ (`printedMatrixA1_discrepancies` and `printedMatrixA2_discrepancies` contrast these with
         printed `1.8353`, `2.2979`, `2.112`, `2` in `printedMatrixA1` and `printedMatrixA2`).
       - State 3 (`s = 2`): `printedMatrixA3` agrees identically with `sectionFiveExactPayoffMatrix 2`
         (constant rows $(3, 3, 2.9, 2.9)$, saddle pair $(f_1, g_3)$ with value $29/10 = 2.9$).
       - State 4 (`s = 3`): the exact rows are
         $\left(\frac{51}{20}, \frac{51}{20}, \frac{79}{30}, \frac{79}{30}\right)$,
         $\left(\frac{344}{143}, \frac{344}{143}, \frac{180}{71}, \frac{180}{71}\right)$,
         $\left(\frac{364}{137}, \frac{364}{137}, \frac{560}{207}, \frac{560}{207}\right)$, and
         $\left(\frac{5}{2}, \frac{5}{2}, \frac{13}{5}, \frac{13}{5}\right)$, differing from every
         entry of `printedMatrixA4`. For initial state 4, the printed pair `(f₁, g₂)` (printed value
         `0.9`, exact value `51/20 = 2.55`) is strictly dominated by `(f₃, g₂)` (`364/137 ≈ 2.6569`)
         and is not a saddle point of `purePayoffMatrix 3` (`printedMatrixA4_discrepancies`).
  3. **Exact optimal pair and value vector**:
     The exact optimal pure semi-stationary strategies are `sectionFiveOptimalI`
     $= (f_3, f_3, f_1, f_3)$ and `sectionFiveOptimalII` $= (g_3, g_3, g_3, g_2)$ with exact value
     vector `sectionFiveValueVector` $= (154/67, 154/67, 29/10, 364/137)$, verified both on pure
     payoff matrices (`isOptimalPureSemiStationaryPair_sectionFivePISMG` in `Example.lean`) and over
     all behavioral strategies $\Pi_1 \times \Pi_2$ (`isBehavioralOptimalPair_sectionFivePISMG` in
     `DinkelbachBehavioral.lean`).

### 4. Positive Expected-Sojourn Regularity (`main.tex`, lines 165–166, 181–183, 189, 219)

- **Source passage (`main.tex`, Section 2.1–2.2, lines 165–166,
  181–183, 189, 219, `arXiv:2201.00179v2`)**:
  Conditional transition times $\tau_{ij}^{s s'}$ have probability distribution functions
  $P_{ij}^{s s'}$ on $[0, \infty)$ and expected sojourn time
  $\bar{\tau}(s, i, j) = \sum_{s' \in S} q(s' \mid s, i, j)\int_0^\infty t\,dP_{ij}^{s s'}(t)$,
  which serves as the step weight in the denominators of $\phi(s, \pi_1, \pi_2)$ (line 181),
  $\phi(s, f, g)$ (line 189), and $[Q^*(f,g)r(f,g)](s)/[Q^*(f,g)\bar{\tau}(f,g)](s)$ (line 219).
- **Explicit regularity hypothesis in Lean**:
  To keep all cumulative and stationary expected-sojourn denominators strictly positive for all
  $n \ge 1$ and all strategy pairs, `FiniteSemiMarkovGame`
  (`Papers/arxiv_2201_00179/SemiMarkovGame.lean`) makes explicit the standard semi-Markov
  regularity condition
  `sum_transitionProb_mul_condSojournMean_pos : ∀ s i j, 0 < ∑ s' : S, transitionProb s i j s' * condSojournMean s i j s'`
  (`0 < Γ.expectedSojourn s i j`, exposed by `FiniteSemiMarkovGame.expectedSojourn_pos`), matched
  by `FiniteSojournMeasureGame.sojourn_pos` (`BehavioralPath.lean`) and
  `FiniteSemiMarkovGame.ofExpectedSojourn`.
