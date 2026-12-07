# A Hausdorff Dimension Analysis of Sets with the Product of Consecutive vs Single Partial Quotients in Continued Fractions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mumtaz Hussain, Bixuan Li, and Nikita Shulga, *"A Hausdorff dimension
analysis of sets with the product of consecutive vs single partial quotients in continued
fractions"* (`arXiv:2208.09091v1`).

## Source & Attribution

- **Title**: *A Hausdorff dimension analysis of sets with the product of consecutive vs single partial quotients in continued fractions*
- **Author(s)**: Mumtaz Hussain, Bixuan Li, Nikita Shulga
- **Copyright**: Copyright © 2022 Mumtaz Hussain, Bixuan Li, Nikita Shulga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.09091 (`arXiv:2208.09091v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All numbered definitions, theorems, propositions, lemmas, and corollaries of `arXiv:2208.09091v1`—including
the six-regime classification (Theorem 1.4), the exponential regime (Theorem 1.8), the supporting
consecutive-band theorem (Theorem 1.7), boundary Propositions 1.5 and 1.6, the cited classical
theorems of Wang–Wu (Theorem 1.1), Huang–Wu–Xu (Theorem 1.2), Bakhtawar–Bos–Hussain (Theorem 1.3),
Łuczak (Lemma 2.5), Fan–Liao–Wang–Wu (Lemma 2.6), Bowen–Ruelle (Definition 2.7 and Theorem 2.8),
Li–Wang–Wu–Xu (Proposition 2.9), Hanus–Mauldin–Urbański (Proposition 2.10), and Corollary 2.11—are
formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero custom axioms and zero `sorry`.

One unnumbered background remark in Section 2.3—Property (iii) (real-analyticity of the periodic
pressure function $t \mapsto \mathsf{P}(-t \log |T'|)$ on $[0, d]$, cited from Pollicott)—is not
formalized, as it is not used in the proof of Theorem 2.8 or elsewhere in the paper.

Five minor statement discrepancies identified in `arXiv:2208.09091v1`, each backed by compiling
Lean counterexamples under all standing hypotheses and sharp repaired statements, are documented
under [Formalization Notes](#formalization-notes) below.

## Formalization Notes

All citations below refer to the compiled source of `arXiv:2208.09091v1`
(`main.tex`, submitted 2022-08-18). Each item below is backed by
compiling standard-Lean-axioms counterexamples under the standing hypotheses of the paper together
with sharp repaired statements and all downstream proofs in `namespace Papers.arxiv_2208_09091`:

1. **Index shift in the set-difference notation for $\mathcal{F}(\Phi)$ and
   $\mathcal{F}(\Phi_1, \Phi_2)$** (`main.tex`, lines 489–498 and 529–535, `arXiv:2208.09091v1`):
   - *Note*: The displays define $\mathcal{F}(\Phi_1, \Phi_2)$ (and $\mathcal{F}(\Phi)$) both
     explicitly as
     $$\{x \in [0, 1) : a_n(x) a_{n+1}(x) \ge \Phi_1(n) \text{ for i.m. } n,\; a_{n+1}(x) < \Phi_2(n) \text{ for all large } n\}$$
     and as $\mathcal{E}_2(\Phi_1) \setminus \mathcal{E}_1(\Phi_2)$, where
     $\mathcal{E}_1(\Phi_2) = \{x \in [0, 1) : a_n(x) \ge \Phi_2(n) \text{ for i.m. } n\}$. Because
     the upper-bound clause compares $a_{n+1}(x)$ against $\Phi_2(n)$ rather than $a_n(x)$ against
     $\Phi_2(n)$, the two expressions differ by a one-step index shift.
   - *Counterexamples*: For $\Phi_1(n) = 4^n$ and $\Phi_2(n) = 2^n$ (both $\ge 1$ and tending to
     $\infty$), the irrational point $x = [0; 1, 3, 7, \dots, 2^n - 1, \dots] \in [0, 1)$ satisfies
     $a_n(x) < 2^n$ for all $n \ge 1$ and $a_n(x) a_{n+1}(x) = (2^n - 1)(2^{n+1} - 1) \ge 4^n$
     for all $n \ge 2$, so $x \in \mathcal{E}_2(\Phi_1) \setminus \mathcal{E}_1(\Phi_2)$ whereas
     $\mathcal{F}(\Phi_1, \Phi_2) = \emptyset$
     (`Papers.arxiv_2208_09091.erratum_consecVsSingleSet_ne_sdiff` in
     `Papers/arxiv_2208_09091/Preliminaries.lean`). Similarly, at $\Phi(n) = 2^n$, the same point
     lies in $\mathcal{E}_2(\Phi) \setminus \mathcal{E}_1(\Phi)$ outside $\mathcal{F}(\Phi)$
     (`Papers.arxiv_2208_09091.erratum_sameRateConsecVsSingleSet_ne_sdiff`).
   - *Repaired statements*: `Papers.arxiv_2208_09091.consecVsSingleSet_eq_sdiff` and
     `Papers.arxiv_2208_09091.sameRateConsecVsSingleSet_eq_sdiff`, equating
     `consecVsSingleSet Φ₁ Φ₂` (resp. `sameRateConsecVsSingleSet Φ`) to `consecProductSet Φ₁`
     minus the shifted exceedance set
     $\{x \in [0, 1) : a_{n+1}(x) \ge \Phi_2(n) \text{ for i.m. } n\}$. Throughout the
     formalization, `consecVsSingleSet` and `sameRateConsecVsSingleSet` follow the paper's explicit
     $a_{n+1}(x) < \Phi_2(n)$ condition used in all proofs.

2. **Rational endpoints of order-$n$ cylinders in Proposition 2.3 ($\mathrm{P}_1$) when $a_n = 1$**
   (`main.tex`, lines 770 and 781–790, `arXiv:2208.09091v1`):
   - *Note*: Defining $I_n(a_1, \dots, a_n)$ as the set of $x \in [0, 1)$ whose continued fraction
     expansion begins with $(a_1, \dots, a_n)$, part ($\mathrm{P}_1$) identifies
     $I_n(a_1, \dots, a_n)$ with the half-open interval
     $[p_n / q_n, (p_n + p_{n-1}) / (q_n + q_{n-1}))$ (for $n$ even) or
     $((p_n + p_{n-1}) / (q_n + q_{n-1}), p_n / q_n]$ (for $n$ odd) for arbitrary positive integers
     $a_1, \dots, a_n$. When $a_n = 1$, the endpoint $p_n / q_n$ admits a shorter regular continued
     fraction ending in $a_{n-1} + 1$ (or equals $1 \notin [0, 1)$ when $n = 1$), so
     $p_n / q_n \notin I_n(a_1, \dots, a_n)$ and $I_n(a_1, \dots, a_n)$ is open.
   - *Counterexample*: For $a_k = 1$, `digitCylinder a 1 = Set.Ioo (1 / 2) 1 ≠ Set.Ioc (1 / 2) 1 =
     cylinder a 1`, and at $n = 2$ the rational $p_2 / q_2 = 1 / 2 = [0; 2] \in [0, 1)$ belongs to
     `cylinder a 2` but not to `digitCylinder a 2`
     (`Papers.arxiv_2208_09091.erratum_digitCylinder_ne_cylinder` in
     `Papers/arxiv_2208_09091/Preliminaries.lean`).
   - *Repaired statements*: `Papers.arxiv_2208_09091.digitCylinder_eq_cylinder_of_two_le` (for
     $a_n \ge 2$) and `Papers.arxiv_2208_09091.digitCylinder_eq_openCylinder_of_eq_one` (for
     $a_n = 1$) in `Preliminaries.lean`; the Lebesgue measure and diameter formulas
     (`volume_digitCylinder`, `diam_digitCylinder`) remain valid for all $a_n \ge 1$.

3. **Boundary point $(B_1, B_2) = (1, 1)$ in Theorem 1.4 Case 1** (`main.tex`, lines 574 and 1561,
   `arXiv:2208.09091v1`):
   - *Note*: Case 1 of Theorem 1.4 states that
     $\dim_{\mathrm{H}} \mathcal{F}(\Phi_1, \Phi_2) = s_0$ whenever $B_1^{s_0} \le B_2$ and $B_1$
     is finite, without excluding $(B_1, B_2) = (1, 1)$. At $B_1 = B_2 = 1$, the inequality
     $1^{s_0} = 1 \le 1$ holds and $s_0(1) = 1$, yet polynomial functions $\Phi_1, \Phi_2$ with
     $\Phi_2(n) \Phi_2(n - 1) \le \Phi_1(n)$ yield an empty set of dimension $0$.
   - *Counterexample*: For $\Phi_1(n) = n^4$ and $\Phi_2(n) = n$, both satisfy $\Phi_i(n) \ge 1$
     for $n \ge 1$ and $\Phi_i(n) \to \infty$ with $B_1 = B_2 = 1$, while
     $\mathcal{F}(\Phi_1, \Phi_2) = \emptyset$ and
     $\dim_{\mathrm{H}} \mathcal{F}(\Phi_1, \Phi_2) = 0 \ne 1$
     (`Papers.arxiv_2208_09091.erratum_consecVsSingleSet_empty_at_one_one` in
     `Papers/arxiv_2208_09091/SuperExponential.lean`).
   - *Repaired statements*: Case 1 holds precisely for all $(B_1, B_2) \ne (1, 1)$:
     - for $1 < B_1 < \infty$ and $B_1^{s_0(B_1)} \le B_2 \le \infty$:
       `Papers.arxiv_2208_09091.dimH_consecVsSingleSet_of_rpow_le` and
       `Papers.arxiv_2208_09091.dimH_consecVsSingleSet_of_liminf_expLogRate_and_tendsto_atTop`;
     - for $B_1 = 1 < B_2 \le \infty$:
       `Papers.arxiv_2208_09091.dimH_consecVsSingleSet_of_B1_one_of_one_lt_B2`,
       `Papers.arxiv_2208_09091.dimH_consecVsSingleSet_of_B1_one_of_tendsto_atTop`, and
       `Papers.arxiv_2208_09091.dimH_consecVsSingleSet_classification`
       (`Papers/arxiv_2208_09091/GeneralRegime.lean`).

4. **Lower-bound condition on $A_2$ (and $c_2$ when $A_2 = 1$) in Theorem 1.7** (`main.tex`,
   lines 652–659, `arXiv:2208.09091v1`):
   - *Note*: Theorem 1.7 states
     $\dim_{\mathrm{H}} E(A_1, A_2) = \min\{s_{A_1}, g_{(A_1 A_2), A_1}\}$ under $A_1 > 1$,
     omitting the lower bound $A_2 \ge 1$ (and $c_2 > 1 / 2$ when $A_2 = 1$). When $0 \le A_2 < 1$,
     $2 c_2 A_2^n < 1$ eventually, so $E(A_1, A_2) = \emptyset$ even when $A_1 A_2 > 1$ makes the
     right-hand side strictly larger than $1 / 2$.
   - *Counterexamples*: At $A_1 = 4$, $A_2 = 1 / 2$, $c_1 = c_2 = 1$, one has $A_1 > 1$ and
     $A_1 A_2 = 2 > 1$, so $\min\{s_4, g_{2, 4}\} > 1 / 2 > 0$, whereas
     $E(4, 1 / 2) = \emptyset$ has dimension $0$; similarly, at $A_2 = 1$ and $0 < c_2 \le 1 / 2$,
     the band $[c_2, 2 c_2)$ contains no positive integer and the set is empty
     (`Papers.arxiv_2208_09091.erratum_unitConsecBandSet_lt_one_counterexample`,
     `Papers.arxiv_2208_09091.consecBandSet_eq_empty_of_lt_one`, and
     `Papers.arxiv_2208_09091.consecBandSet_eq_empty_of_eq_one_of_le_half` in
     `Papers/arxiv_2208_09091/SupportingCantor/LowerBound.lean`).
   - *Repaired statements*: `Papers.arxiv_2208_09091.dimH_unitConsecBandSet` (for $A_1 > 1$,
     $A_2 \ge 1$) and `Papers.arxiv_2208_09091.dimH_consecBandSet` (for $c_1, c_2 > 0$,
     $A_1 > 1$, $A_2 \ge 1$, and $A_2 = 1 \implies c_2 > 1 / 2$) in
     `SupportingCantor/LowerBound.lean`.

5. **Gap lower-bound factor in Lemma 3.2** (`main.tex`, lines 1376–1379, `arXiv:2208.09091v1`):
   - *Note*: Lemma 3.2 states that the gap $G_n(a_1, \dots, a_n)$ between
     $J_n(a_1, \dots, a_n)$ and other basic cylinders of order $n$ satisfies
     $G_n(a_1, \dots, a_n) \ge \frac{1}{M} |J_n(a_1, \dots, a_n)|$. Because the allowed digit
     range $\{1, \dots, M\}$ begins at $1$, the cylinder $J_1(1)$ reaches the endpoint $1 / 2$ of
     $I_1(1)$ with zero left margin on the $a_2 = 1$ side, so the separation from its adjacent
     cylinder $J_1(2)$ comes solely from the $J_1(2)$ side and is strictly smaller than
     $|J_1(1)| / M$ for every $M \ge 2$; comparing arbitrary non-burst sibling cylinders across
     $\{1, \dots, M\}$ incurs a cubic factor in $M + 1$.
   - *Counterexamples*: For every $M \ge 2$ at $n = 1$ with $a_2 \in \{1, \dots, M\}$,
     $J_1(1) = (1 / 2, (M + 1) / (M + 2))$ has diameter $M / (2 (M + 2))$ while
     $J_1(2) = (1 / 3, (M + 1) / (2 M + 3))$, giving exact gap
     $G_1(1) = 1 / (2 (2 M + 3)) < 1 / (2 (M + 2)) = |J_1(1)| / M$
     (`Papers.arxiv_2208_09091.erratum_gap_bound_literal_counterexample`,
     `Papers.arxiv_2208_09091.erratum_gap_left_margin_zero_witness`, and
     `Papers.arxiv_2208_09091.erratum_gap_linear_factor_counterexample` in
     `Papers/arxiv_2208_09091/SupportingCantor/Gaps.lean`).
   - *Repaired statements*: Every distinct sibling pair remains strictly separated via
     `Papers.arxiv_2208_09091.le_abs_sub_of_mem_sibling_sparseBasicCylinder`, with uniform
     child-diameter-to-margin bounds
     `Papers.arxiv_2208_09091.diam_child_le_mul_rangeRightMargin_update` (factor
     $2 (M + 1)^2 (V + 1)$ for non-burst slots) and
     `Papers.arxiv_2208_09091.mul_diam_digitCylinderRange_le_margins_of_two_le` (for burst and
     padding slots where $v \ge 2$), which suffice verbatim for the Frostman ball estimate in
     Section 3.5 (`SupportingCantor/LowerBound.lean`).

## Section-to-Module Map

All paper declarations live inside `namespace Papers.arxiv_2208_09091` and are re-exported by
[`Papers/arxiv_2208_09091.lean`](Papers/arxiv_2208_09091/).

| Paper section / result | Lean module | Key declarations |
| :--- | :--- | :--- |
| Sec. 1, 2.1–2.2 (Props. 2.1–2.4) | `Preliminaries.lean` | `singleQuotientSet`, `consecProductSet`, `consecVsSingleSet`, `sameRateConsecVsSingleSet`, `expConsecVsSingleSet`, `consecBandSet`, `consecVsSingleSet_eq_sdiff`, `erratum_consecVsSingleSet_ne_sdiff`, `sameRateConsecVsSingleSet_eq_sdiff`, `erratum_sameRateConsecVsSingleSet_ne_sdiff`, `expLogRate`, `superExpLogRate`, `hausdorffMeasure_limsup_eq_zero_of_summable_diam_rpow`, `ofReal_le_dimH_of_measure_ball_le`, `digitCylinder`, ($\mathrm{P}_1$)–($\mathrm{P}_5$), `gaussMeasure_bounds_volume_Ico`, `lt_of_mem_digitCylinder_of_odd`, `lt_of_mem_digitCylinder_of_even` |
| Sec. 2.2 Lemma 2.5 (Łuczak) & Lemma 2.6 (FLWW) | `PaperLib.Algebra.ContinuedFractions.{BandDimension,LuczakDimension}` | `GenContFract.cfBandSet`, `GenContFract.dimH_cfBandSet`, `GenContFract.superExpSingleSet`, `GenContFract.allSuperExpSingleSet`, `GenContFract.dimH_superExpSingleSet`, `GenContFract.dimH_allSuperExpSingleSet` |
| Sec. 2.3 Def. 2.7 & Thm. 2.8 (Bowen–Ruelle) | `BowenRuelle.lean` | `IsConformalExpandingRepeller`, `periodicPressure`, `IsConformalExpandingRepeller.periodicPressureSum_eq_tsum_periodicPoints`, `periodicPressure_zero_eq_log_card`, `strictAnti_periodicPressure_norm_fderiv`, `IsConformalExpandingRepeller.existsUnique_periodicPressure_eq_zero_mem_Icc`, `periodicPressure_dimH_eq_zero`, `isConformalExpandingRepeller_gaussTwoBranch` |
| Sec. 2.3 Prop. 2.9 (LWWX) & Prop. 2.10 (HMU) | `PaperLib.Algebra.ContinuedFractions.Pressure` | `GenContFract.gaussSubsystemPressure`, `GenContFract.gaussPressure`, `GenContFract.tendsto_gaussSubsystemPressure`, `GenContFract.tendsto_gaussPointwisePartitionSum`, `GenContFract.gaussPressure_eq_iSup_finset`, `GenContFract.tendsto_gaussContinuantSum` |
| Sec. 2.3 Cor. 2.11, Sec. 3–4 critical exponents | `CriticalExponents/{Defs,Limits}.lean` | `singleCritExp`, `prodCritExp`, `mixedCritExp`, `tendsto_singleTruncStageExp`, `tendsto_singleTruncExp`, `tendsto_mixedTruncStageExp`, `tendsto_mixedTruncExp`, `continuousOn_singleCritExp`, `continuousOn_prodCritExp`, `continuousOn_mixedCritExp`, `tendsto_singleCritExp_nhdsGT_one`, `tendsto_singleCritExp_atTop` |
| Sec. 3.1, 4.1–4.2, 5 covering upper bounds | `SupportingCantor/UpperBound.lean` | `dimH_singleQuotientSet_le_of_le_liminf_expLogRate`, `dimH_consecBandSet_le`, `dimH_boundedConsecProductSet_le`, `dimH_consecVsSingleSet_le_mixedCritExp`, `dimH_consecVsSingleSet_le_prodCritExp` |
| Sec. 3.2, 3.5 Lemma 3.1 (Eqs. (3.2)–(3.6)) & Lemma 3.2 | `SupportingCantor/{CantorSet,Gaps}.lean` | `sparseBasicCylinder`, `sparseCantorSet`, `SparseBlockSpace`, `sparseBlockEquiv`, `diam_sparseBasicCylinder_*`, `le_abs_sub_of_mem_sibling_sparseBasicCylinder`, `mem_Icc_of_mem_closedCylinder_of_mem_ball`, `card_sparseBurstRange_children_inter_ball_le` |
| Sec. 3.3–3.6 dual measures $\mu_1, \mu_2$, Frostman estimate, Thm. 1.7 | `SupportingCantor/{ProductMeasure,MassDistribution,LowerBound}.lean` | `sparsePushforwardMeasure`, `sparseDualMeasure`, `sparseDualMeasure_basicCylinder_holder`, `ofReal_le_dimH_sparseCantorSet`, `le_dimH_of_forall_sparseCantorSet_subset`, `dimH_consecBandSet`, `dimH_unitConsecBandSet` |
| Sec. 4.3, Sec. 5 Cases 3–6, Sec. 6.1 $E_1$, Sec. 6.2 Prop. 1.6 | `SuperExponential.lean` | `expConsecVsSingleSet_eq_empty`, `consecVsSingleSet_eq_empty_of_expLogRate`, `consecVsSingleSet_eq_empty_of_superExpLogRate`, `dimH_consecVsSingleSet_of_superExpLogRate_lt`, `dimH_boundarySuperExpSetOne`, `boundarySuperExpSetTwo_eq_empty`, `erratum_consecVsSingleSet_empty_at_one_one` |
| Sec. 4 Thm. 1.8 & Sec. 6.1 Prop. 1.5 | `ExponentialRegime.lean` | `dimH_expConsecVsSingleSet_of_rpow_le`, `dimH_expConsecVsSingleSet_of_rpow_half_lt`, `expConsecVsSingleSet_eq_empty_of_rpow_half_ge`, `dimH_expConsecVsSingleSet`, `dimH_boundaryExpSetTwo`, `prop_boundaryExp` |
| Sec. 1 Thms. 1.1–1.4 & Prop. 1.6 | `GeneralRegime.lean` | `dimH_singleQuotientSet_classification`, `dimH_consecProductSet_classification`, `dimH_sameRateConsecVsSingleSet_classification`, `dimH_consecVsSingleSet_of_rpow_half_lt_and_le_rpow`, `dimH_consecVsSingleSet_of_rpow_le`, `dimH_consecVsSingleSet_of_B1_one_*`, `dimH_consecVsSingleSet_classification`, `prop_boundarySuperExp` |

## Reusable Library Modules

Paper-independent continued-fraction thermodynamic-pressure and band-dimension prerequisites were
formalized in three standalone modules under `PaperLib/Algebra/ContinuedFractions/`:

- `PaperLib.Algebra.ContinuedFractions.Pressure`: Gauss subshifts, Birkhoff sums,
  cylinder variation, subsystem and full-system topological pressure, the Li–Wang–Wu–Xu convergence
  and supremum-removal theorem, the Hanus–Mauldin–Urbański finite-alphabet approximation theorem,
  and the continuant partition-sum formula for geometric potentials.
- `PaperLib.Algebra.ContinuedFractions.BandDimension`: partial-quotient band sets,
  super-exponential partial-quotient sets, and the Fan–Liao–Wang–Wu band Hausdorff dimension
  formula.
- `PaperLib.Algebra.ContinuedFractions.LuczakDimension`: Łuczak's theorem equating
  the Hausdorff dimensions of limsup and uniform super-exponential partial-quotient sets to
  $1 / (b + 1)$, with concrete evaluation and sharpness witnesses.
