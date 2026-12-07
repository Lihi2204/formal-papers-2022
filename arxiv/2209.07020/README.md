# Quantification of Market Power Mitigation via Efficient Aggregation of Distributed Energy Resources (`arXiv:2209.07020`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies and minor typographical slips observed in the compiled LaTeX source of `arXiv:2209.07020v1` (*Quantification of Market Power Mitigation via Efficient Aggregation of Distributed Energy Resources*, Zuguang Gao, Khaled Alshehri, and John R. Birge), together with their formal Lean 4 counterexamples and amended statements inside `namespace Papers.arxiv_2209_07020`.

---

### 1. Multiplicity of Positive Fixed Points and Cross-Threshold Generator Deviations in Section IV.B (`CDC22-arXiv.tex:488, 499-530`, equation `eq:yjsn`, Lemma 4, Proposition 4)

#### Source statement

In `arXiv:2209.07020v1` (`CDC22-arXiv.tex:487-489` and Proposition 4, `CDC22-arXiv.tex:511-530`), the symmetric strategic generator output $y_j^{SN}$ without prosumer participation is characterized by the fixed-point relation

$$
y_j^{SN} = \frac{\sum_i \left(\frac{\alpha - b_i}{2 a_i} - C_i\right) \cdot \mathbf{1}_{\{N y_j^{SN} > y^i\}}}{N + 1}, \quad \forall j,
$$

and Proposition 4 states that under Assumption 1, $z_i^{SN}$ and $y_j^{SN}$ optimally solve the prosumer's and generator's problems (`eq:genpsn`).

#### Note

Because the no-participation inverse demand curve $\lambda^{SN}(y)$ (`eq:lambsn`) is piecewise-linear and **convex** decreasing — flattening whenever $y$ crosses an entry threshold $y^i$ and an additional prosumer enters the market — each generator's profit $\lambda^{SN}(y_j + \sum_{j' \ne j} y_{j'}) y_j - \alpha y_j$ is strictly concave within each active-set regime $\{y > 0 : \mathcal{S}(y) = S\}$ but need not be globally concave across thresholds $y^i$. Consequently, under Assumption 1:

1. The fixed-point equation (`eq:yjsn`) can admit **multiple** distinct positive solutions $y^{SN} = N y_j^{SN} > 0$ corresponding to different active prosumer sets.
2. While every positive fixed point $y^{SN}$ satisfies prosumer optimality, system-operator optimality under the linear bid (`bidsn`), KKT optimality, and **regime-preserving** generator optimality (no generator can profitably deviate to any $y_j \ge 0$ keeping $\mathcal{S}(y_j + \sum_{k \ne j} y_k^{SN}) = \mathcal{S}(y^{SN})$), a smaller fixed point need not be a global unilateral best response if a large upward deviation activates high-elasticity prosumers.

#### Formal counterexample and amended theorems

In `Papers/arxiv-2209.07020/NoParticipationStrategic.lean`, `PowerMarket.erratumStrategicNoPartMarket` defines the concrete two-prosumer, two-generator market ($n = 2, N = 2$) with parameters $a = (-1/2, -1/200)$, $b = (1000, 1000)$, $C = (990, 99600)$, and $\alpha = 1$:

- `PowerMarket.erratumStrategicNoPartMarket_isAdmissible` proves that this market satisfies all conditions of Assumption 1 (`y^T = 309 > 0`, $2 a_0 C_0 + b_0 = 10 > \alpha$, $2 a_1 C_1 + b_1 = 4 > \alpha$, $\lambda^S = 204/101 < 1000$, and all strategic no-participation fixed-point prices lie in $(0, 1000)$).
- `PowerMarket.erratumStrategicNoPartMarket_isNoPartFixedPoint_six` and `PowerMarket.erratumStrategicNoPartMarket_isNoPartFixedPoint_twoHundredSix` prove that both $y^{SN} = 6$ ($y_j^{SN} = 3$, activating prosumer $0$ only, price $\lambda^{SN} = 4$) and $y^{SN} = 206$ ($y_j^{SN} = 103$, activating both prosumers, price $\lambda^{SN} = 204/101$) are positive fixed points.
- `PowerMarket.erratumStrategicNoPartMarket_not_nash_six` (bundled in `PowerMarket.erratum_noPartFixedPoint_multiplicity_and_not_nash`) proves that $(3, 3)$ is **not** a Nash equilibrium on $[0, \infty)^2$: generator $0$ earns profit $(4 - 1) \cdot 3 = 9$ at $y_0 = 3$, whereas deviating unilaterally to $y_0 = 153$ yields total supply $156 > y^1 = 6$, clearing price $254 / 101$, and strictly larger profit $(254 / 101 - 1) \cdot 153 = 23409 / 101 > 231 > 9$.

For the positive theory:

- `PowerMarket.exists_isNoPartFixedPoint_pos` proves that every admissible market admits at least one positive fixed point $y^{SN} > 0$.
- `PowerMarket.prop_power2n_prosumer`, `PowerMarket.prop_power2n_so_optimal`, `PowerMarket.prop_power2n_kkt`, `PowerMarket.prop_power2n_welfare_closed`, and `PowerMarket.prop_power2n_generator_regime_optimal` hold for **every** positive fixed point $y^{SN}$.
- `PowerMarket.prop_power2n_generator_nash_of_card_above_alpha_le_one` proves unconditional global Cournot–Nash optimality on $[0, \infty)^N$ whenever at most one prosumer satisfies $2 a_i C_i + b_i > \alpha$ (including the Section VI illustrative example).
- Crucially, Proposition 5 (`PowerMarket.prop_usingsw0`), Figure 3 (`PowerMarket.fig_Thm1`), and Theorem 1 (`PowerMarket.thm_power`, `PowerMarket.thm_power_exists`, and `PowerMarket.erratumStrategicNoPartMarket_thm_power_both_fixedPoints`) hold unconditionally at **every** positive fixed point $y^{SN}$.

---

### 2. Reversed Equilibrium Price Inequality in Section VI Outcome 3 (`example3.tex:11` vs. `CDC22-arXiv.tex:597`)

#### Source statement

In `arXiv:2209.07020v1`, Section VI (`example3.tex:2-12`) considers $n = 2$, $a_1 = a_2 = -0.1$, $b_1 = b_2 = 10$, $C_1 = 10$, $C_2 = 30$, and $\alpha = 5$. Item 3 of the summary list (`example3.tex:11`) writes:

> "3) For $N < \infty$, $\alpha < \lambda^{SN} < \lambda^S$."

By contrast, the right-panel caption of Figure 4 (`CDC22-arXiv.tex:597`, `numerical3`) states:

> "Highest price corresponds to strategic bidding without DER participation, but when DERs are present, the price becomes lower."

#### Note

For these parameters and any $N \ge 1$:

- Under full prosumer participation, $y^T = 10$ and $\sum_{i=1}^2 \frac{1}{-2 a_i} = 10$, giving $\lambda^S = 5 + \frac{1}{N + 1}$.
- Under no prosumer participation, $y^0 = 0$ and $y^1 = 20$, so the unique positive fixed point is $y^{SN} = \frac{15 N}{N + 1} < 15 < 20$, activating only prosumer $1$ ($C_1 = 10$) and giving $\lambda^{SN} = 5 + \frac{3}{N + 1}$.

Hence $5 = \alpha < \lambda^S < \lambda^{SN}$ for every $N \ge 1$: item 3 (`example3.tex:11`) reverses $\lambda^{SN}$ and $\lambda^S$ relative to the true values and the Figure 4 caption.

#### Formal counterexample and amended theorem

In `Papers/arxiv-2209.07020/IllustrativeExample.lean`:

- `PowerMarket.erratum_example3_item3_false` (and the $N = 1$ specialization `PowerMarket.erratum_example3_item3_counterexample_one`) proves $\neg (\lambda^{SN} < \lambda^S)$ for every $0 < N$.
- `PowerMarket.illustrativeMarket_price_order_repaired` and `PowerMarket.illustrativeMarket_alpha_lt_priceStrategicFull_lt_priceStrategicNoPart` prove the true strict hierarchy $5 = \alpha < \lambda^S < \lambda^{SN}$ for every $0 < N$.

---

### 3. Minor Typographical Notes in Compiled Equations

These purely notational typographical slips in `arXiv:2209.07020v1` do not affect the truth of the paper's main propositions once written in consistent notation, and are recorded here for completeness:

- **Stationarity sign in the proof of Proposition 2 (`appendix.tex:78`, `eq:wkkts`)**: The Lagrangian (`appendix.tex:71`) subtracts $\sum_j \tilde{c}_j(y_j)$, and `appendix.tex:87` solves for the positive price $\lambda^S$, but the displayed partial derivative $\partial \mathcal{L} / \partial y_j$ on `appendix.tex:78` omits the leading minus sign on $\tilde{c}_j'(y_j)$. `PowerMarket.IsStrategicFullKKT` (`FullParticipation.lean`) uses the consistent stationarity equation $-\tilde{c}_j'(y_j) + \lambda + \nu_j = 0$.
- **Subscript/superscript notation in Figure 3 (`CDC22-arXiv.tex:584`, `eq:TNSN`)**: Equation (`eq:TNSN`) writes $d_i^{SN}$ in the summation index sets and $z_i^2$ in the first summand, whereas the paper defines the equilibrium purchase as $z_i^{SN}$ (`eq:zsysn`) and the priced-out term is $(-a_i)(z_i^T)^2$. `PowerMarket.fig_Thm1_TNSN` (`WelfareComparison.lean`) states the identity using `zStrategicNoPart` and `(zTruthfulFull i) ^ 2`.

## Source & Attribution

- **Title**: *Quantification of Market Power Mitigation via Efficient Aggregation of Distributed Energy Resources*
- **Author(s)**: Zuguang Gao, Khaled Alshehri, John R. Birge
- **Copyright**: Copyright © 2022 Zuguang Gao, Khaled Alshehri, John R. Birge (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.07020 (`arXiv:2209.07020v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical definitions, lemmas, propositions, main theorem, closed-form social welfare formulas, and illustrative example of `arXiv:2209.07020v1` inside `namespace Papers.arxiv_2209_07020`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms or unproved hypotheses.

- **Equilibrium and game-theoretic carriers**: Generator competition under strategic bidding is formalized directly on the shared `GameTheory.IsBestResponseOn`, `GameTheory.IsNashEquilibriumOn`, and `GameTheory.cournotPayoff` carriers from `PaperLib.Optimization.GameTheory.{Basic,PotentialGame}`, while constrained economic dispatch and aggregate consumption utility problems are stated via `IsMaxOn`, `HasDerivAt`, `HasDerivWithinAt`, `ContinuousOn`, and `Filter.Tendsto` from `Mathlib`.
- **Statement refinements documented in `## Formalization Notes`**:
  1. In Section IV.B (Proposition 4), the piecewise-linear inverse demand curve $\lambda^{SN}(y)$ can admit multiple positive fixed points $y^{SN}$ of the symmetric first-order equation under Assumption 1, and a fixed point satisfies prosumer optimality, system-operator optimality, KKT stationarity, and regime-preserving generator optimality (`PowerMarket.prop_power2n_generator_regime_optimal`), while global Cournot–Nash optimality across entry thresholds requires ruling out profitable regime-switching deviations (shown unconditionally when at most one prosumer has $2 a_i C_i + b_i > \alpha$ in `PowerMarket.prop_power2n_generator_nash_of_card_above_alpha_le_one`, and refuted in general on `PowerMarket.erratumStrategicNoPartMarket`). Crucially, Proposition 5, Figure 3, and Theorem 1 hold unconditionally for **every** positive fixed point $y^{SN}$ (`PowerMarket.thm_power`), and existence of at least one positive fixed point is proved unconditionally under Assumption 1 (`PowerMarket.exists_isNoPartFixedPoint_pos`, `PowerMarket.thm_power_exists`).
  2. In Section VI (`example3.tex:11`, outcome 3), the printed strict inequality $\alpha < \lambda^{SN} < \lambda^S$ for $N < \infty$ reverses $\lambda^S = 5 + 1/(N+1)$ and $\lambda^{SN} = 5 + 3/(N+1)$; the Formalization proves the true price ordering $5 = \alpha < \lambda^S < \lambda^{SN}$ (`PowerMarket.illustrativeMarket_price_order_repaired`, matching the Figure 4 caption) alongside a formal refutation of the reversed order (`PowerMarket.erratum_example3_item3_false`).

## Module Layout

| File | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Basic.lean` | Sections II–V (Assumption 1) | `PowerMarket`, utilities, costs, social welfare, closed-form equilibrium quantities across all four market setups, `IsNoPartFixedPoint`, `IsAdmissible`, and joint non-vacuity witness `exists_isAdmissible_nondegenerate`. |
| `FullParticipation.lean` | Section III (Proposition 1, Lemma 1, Proposition 2, Figure 2) | Full prosumer participation under truthful and strategic generator bidding: prosumer best responses, economic dispatch optimality, KKT characterizations, envelope derivative of $u(C + y)$, linear strategic bid optimality, Cournot–Nash equilibrium, and closed-form welfares $\mathcal{W}^T, \mathcal{W}^S$. |
| `NoParticipationUtility.lean` | Section IV.A & IV.B (Proposition 3, Lemma 2, Lemma 3, Figure 2) | Constrained prosumer purchases $z_i \ge 0$, truthful no-participation optimality and KKT uniqueness, continuous strictly decreasing market-clearing price $\lambda(y)$, variational attainment and differentiability of $u(C + y)$, and entry-threshold equivalence $z_i(y) > 0 \iff y > y^i$. |
| `NoParticipationStrategic.lean` | Section IV.B (Lemma 4, Proposition 4, Figure 2) | Existence of positive fixed points $y^{SN} > 0$, linear strategic generator bids, system-operator dispatch and KKT optimality, closed-form welfare $\mathcal{W}^{SN}$, regime-preserving and single-active-prosumer Cournot–Nash optimality, and `erratumStrategicNoPartMarket`. |
| `WelfareComparison.lean` | Sections II & V (Theorem 1, Proposition 5, Figure 3) | Reference-welfare decompositions in terms of $\mathcal{W}_0$, strategic price-gap identities for $\delta$ and $\delta^N$, explicit welfare gap formulas (Figure 3), and the main welfare comparison and market-power mitigation theorem (`thm_power`, `thm_power_exists`). |
| `IllustrativeExample.lean` | Section VI (`example3.tex`, Figure 4) | Exact closed-form analysis of `illustrativeMarket N` ($n = 2$, $N \ge 1$), global uniqueness of $y^{SN} = 15 N / (N + 1)$, Cournot–Nash verification, $N \to \infty$ limits for social welfares and prices, strict market-power mitigation, and price-ordering verification. |
