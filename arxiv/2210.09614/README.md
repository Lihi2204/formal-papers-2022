# The Popularity Gap (`arXiv:2210.09614v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vsevolod F. Lev and Ilya D. Shkredov, *"The popularity gap"* (`arXiv:2210.09614v1`).

## Formalization Notes

The notes below record three statement and proof discrepancies identified while formalizing Vsevolod F. Lev and Ilya D. Shkredov, *"The popularity gap"* (`arXiv:2210.09614v1`).

### 1. Theorem 1 (`main.tex:120-126` in `arXiv:2210.09614v1`): Prime $p = 2$

- **Source statement**: Theorem 1 is stated for any prime $p$, nonempty $A \subseteq \mathbb{Z}/p\mathbb{Z}$, and $\delta \in (0, 1/3)$ satisfying $|A - A| \le \min\{K|A|, \frac{2}{3}(p + 1)\}$ and $K < |A|^{\delta}$, concluding that there exists $d \ne 0$ in $\mathbb{Z}/p\mathbb{Z}$ with $r_A(d) > 2K^{-1}|A|(1 - 2\delta\ln(2/\delta))$.
- **Note**: The proof (`main.tex:543-572`) invokes Corollary 1, which requires $p \ge 5$, and at $p = 2$ the theorem statement fails. Taking $p = 2$, $A = \mathbb{Z}/2\mathbb{Z}$, $K = 1$, and $\delta = 1/100$, all hypotheses hold ($|A - A| = 2 \le \min\{1 \cdot 2, \frac{2}{3}(2 + 1)\} = 2$ and $1 < 2^{1/100}$), while the unique nonzero element $d = 1 \in \mathbb{Z}/2\mathbb{Z}$ satisfies
  $$r_A(1) = 2 < 4\Big(1 - \frac{1}{50}\ln 200\Big) \approx 3.576.$$
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2210_09614.counterexample_modp_prime_two` in [`Papers/arxiv-2210.09614/CyclicPopularity.lean`](Papers/arxiv_2210_09614/CyclicPopularity.lean).
  - Amended theorem: `Papers.arxiv_2210_09614.exists_nonzero_repCount_gt_zmod` adds `(hp : 3 ≤ p)` (covering $p = 3$, where Cauchy–Davenport forces $|A| \le 1$ so $K < |A|^{\delta}$ is vacuous, as well as all primes $p \ge 5$).

### 2. Theorem 4 (`main.tex:180-188` in `arXiv:2210.09614v1`): Prime $p = 2$

- **Source statement**: Theorem 4 is stated for any prime $p$, nonempty $A \subseteq \mathbb{Z}/p\mathbb{Z}$, integer $k \ge 3$, and $\delta \in (0, 1/(3k))$ satisfying $|A - A| \le \min\{K|A|, \frac{2}{3}(p + 1)\}$ and $K < |A|^{\delta}$, concluding that there exist pairwise distinct nonzero elements $d_1, \dots, d_{k-1} \in \mathbb{Z}/p\mathbb{Z}$ with $R^{(k)}_A(d_1, \dots, d_{k-1}) > 2^{k-1} K^{-(k-1)} |A| (1 - 3\delta k^2 \ln(1 / (k\delta)))$.
- **Note**: For $p = 2$, $A = \mathbb{Z}/2\mathbb{Z}$, $K = 1$, $\delta = 1/10$, and $k = 3$, all hypotheses hold ($\delta = 1/10 < 1/9$, $|A - A| = 2 \le \min\{2, 2\}$, and $1 < 2^{1/10}$), whereas $\mathbb{Z}/2\mathbb{Z}$ has only one nonzero element so $k - 1 = 2$ pairwise distinct nonzero elements do not exist.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2210_09614.counterexample_extD_prime_two` in [`Papers/arxiv-2210.09614/MultidimensionalPopularity.lean`](Papers/arxiv_2210_09614/MultidimensionalPopularity.lean).
  - Amended theorem: `Papers.arxiv_2210_09614.exists_pairwise_distinct_higherRepCount_gt_zmod` adds `(hp : 3 ≤ p)`.

### 3. Proposition 1 (`main.tex:244-250` and `477-481` in `arXiv:2210.09614v1`): Modulo-$p$ Interval Wraparound in the Inductive Slice Step

- **Source statement & proof step**: Proposition 1 states $T^{(k)}_D(A) \le T^{(k)}_{\overline{D}}(\overline{A})$ for any prime $p \ge 5$, integer $k \ge 1$, and nonempty subsets $A, D \subseteq \mathbb{Z}/p\mathbb{Z}$ with $0 \in D = (-D)$. In the inductive step from $k \ge 2$ to $k + 1$ (`main.tex:477-481`), Karamata's inequality is applied to $t(n) = T^{(k)}_{\overline{D}}(\overline{J_n})$ on the majorization from Lev (2001) Theorem 1 to assert the displayed inequality
  $$\sum_{a \in A} T^{(k)}_{\overline{D}}(\overline{A \cap (D + a)}) \le \sum_{a \in \overline{A}} T^{(k)}_{\overline{D}}(\overline{A} \cap (\overline{D} + a)).$$
- **Note**: Karamata's inequality yields the upper bound $\sum_{a \in \overline{A}} t(|\overline{A} \cap (\overline{D} + a)|) = \sum_{a \in \overline{A}} T^{(k)}_{\overline{D}}(\overline{\overline{A} \cap (\overline{D} + a)})$. Identifying $T^{(k)}_{\overline{D}}(\overline{\overline{A} \cap (\overline{D} + a)})$ with $T^{(k)}_{\overline{D}}(\overline{A} \cap (\overline{D} + a))$ requires $\overline{A} \cap (\overline{D} + a)$ to be a single translate of a centered interval for every $a \in \overline{A}$, which holds when $2|A| + |D| \le 2p + 1$. When $2|A| + |D| > 2p + 1$, the two intervals $\overline{A}$ and $\overline{D} + a$ can wrap around modulo $p$ and intersect in two disjoint arcs, causing the displayed inequality at `main.tex:478-479` to fail: taking $p = 7$, $k = 2$, $A = \overline{A} = [-2, 3] \subseteq \mathbb{Z}/7\mathbb{Z}$ ($|A| = 6$), and $D = \overline{D} = [-2, 2] \subseteq \mathbb{Z}/7\mathbb{Z}$ ($|D| = 5$), every hypothesis of Proposition 1 holds while
  $$\sum_{a \in A} T^{(2)}_{\overline{D}}(\overline{A \cap (D + a)}) = 94 > 90 = \sum_{a \in \overline{A}} T^{(2)}_{\overline{D}}(\overline{A} \cap (\overline{D} + a)).$$
- **Counterexample and formalization**:
  - Counterexample to `main.tex:478-479`: `Papers.arxiv_2210_09614.counterexample_intopt_proof_step_wraparound` in [`Papers/arxiv-2210.09614/IntervalExtremal.lean`](Papers/arxiv_2210_09614/IntervalExtremal.lean).
  - Amended statements: `Papers.arxiv_2210_09614.restrictedTupleCount_two_le_centeredInterval` proves $k = 2$ unconditionally, and `Papers.arxiv_2210_09614.restrictedTupleCount_le_centeredInterval` proves Proposition 1 under `(hsum : k ≤ 2 ∨ 2 * A.card + D.card ≤ 2 * p + 1)`. Every downstream application in `arXiv:2210.09614v1` (Corollary 1 and Theorems 1–4) specializes Proposition 1 to $A = D$ with $|D| \le \frac{2}{3}(p + 1)$, where $|D|$ is odd and $3|D| \le 2p + 1$, so all corollaries and main theorems remain unaffected.

## Source & Attribution

- **Title**: *The popularity gap*
- **Author(s)**: Vsevolod F. Lev, Ilya D. Shkredov
- **Copyright**: Copyright © 2022 Vsevolod F. Lev, Ilya D. Shkredov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09614 (`arXiv:2210.09614`, version `arXiv:2210.09614v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the definitions, auxiliary lemmas, claim, proposition, corollary, and main theorems (Claim 1, Lemma 1, Lemma 2, Proposition 1, Lemma 3, Corollary 1, Theorems 1–3, Lemma 4, Theorem 5, Theorem 4, and Theorem 6) of `arXiv:2210.09614v1`. Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external megatheorems.

- **Proposition 1**: proved unconditionally for $k \le 2$ (`restrictedTupleCount_two_le_centeredInterval`) and under `k ≤ 2 ∨ 2 * A.card + D.card ≤ 2 * p + 1` (`restrictedTupleCount_le_centeredInterval`), matching the non-wraparound interval regime where the paper's slice-identification proof step holds (`counterexample_intopt_proof_step_wraparound` shows that the displayed inequality in the proof fails when $2|A| + |D| > 2p + 1$). Because Corollary 1 and all main theorems invoke Proposition 1 solely for $A = D$ with $|D| \le \frac{2}{3}(p + 1)$ (where $|D|$ is odd and $3|D| \le 2p + 1$), Corollary 1 and Theorems 1–6 hold without any additional wraparound restriction.
- **Theorems 1 and 4**: incorporate the prime bound `3 ≤ p` needed at $p = 2$ (`counterexample_modp_prime_two` and `counterexample_extD_prime_two`). See `## Formalization Notes` for details.

## Module Structure

| Source Section | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Sections 1–2 | [`Papers/arxiv-2210.09614/Defs.lean`](Papers/arxiv_2210_09614/Defs.lean) | `repCountAB`, `repCount`, `higherRepCount`, `higherEnergy`, `energyK`, `secondMaxRep`, `restrictedTupleCount`, `centeredIntervalZ`, `centeredIntervalZMod`, `initIntervalZMod`, `sum_higherRepCount`, `higherEnergy_symm`, `energyK_le`, `card_support_higherRepCount_le`, `card_pow_le_restrictedTupleCount_mul_energyK` |
| Sections 1–2 (Claim 1) | [`Papers/arxiv-2210.09614/SidonClaim.lean`](Papers/arxiv_2210_09614/SidonClaim.lean) | `powSidonSet`, `claim_measure0` (Claim 1) |
| Section 3 (Proposition 1) | [`Papers/arxiv-2210.09614/IntervalExtremal.lean`](Papers/arxiv_2210_09614/IntervalExtremal.lean) | `restrictedTupleCount_succ_eq_sum_higherRepCount` (Lemma 1, first identity), `restrictedTupleCount_succ_eq_sum_inter` (Lemma 1, second identity), `convex_higherRepCount_initInterval` (Lemma 2), `weaklySubmajorizedBy_inter_card_centeredInterval`, `restrictedTupleCount_two_le_centeredInterval`, `restrictedTupleCount_le_centeredInterval` (Proposition 1), `counterexample_intopt_proof_step_wraparound` |
| Section 4 (Lemma 3, Corollary 1, Theorems 1–3) | [`Papers/arxiv-2210.09614/CyclicPopularity.lean`](Papers/arxiv_2210_09614/CyclicPopularity.lean) | `restrictedTupleCount_centeredInterval_eq` (Lemma 3), `restrictedTupleCount_self_le` (Corollary 1), `exists_nonzero_repCount_gt_zmod` (Theorem 1), `counterexample_modp_prime_two`, `exists_nonzero_repCount_gt_int` (Theorem 2), `exists_nonzero_repCount_gt_int_Icc` (Theorem 3) |
| Section 5 (Lemma 4, Theorem 5) | [`Papers/arxiv-2210.09614/DenseAbelian.lean`](Papers/arxiv_2210_09614/DenseAbelian.lean) | `restrictedTupleCount_large_subset_le` (Lemma 4), `exists_nonzero_repCount_ge_dense` (Theorem 5) |
| Section 6 (Theorem 4) | [`Papers/arxiv-2210.09614/MultidimensionalPopularity.lean`](Papers/arxiv_2210_09614/MultidimensionalPopularity.lean) | `exists_pairwise_distinct_higherRepCount_gt_zmod` (Theorem 4), `counterexample_extD_prime_two` |
| Section 7 (Theorem 6) | [`Papers/arxiv-2210.09614/ContinuousAutoconvolution.lean`](Papers/arxiv_2210_09614/ContinuousAutoconvolution.lean) | `autoConv`, `higherAutoConv`, `volume_cube_diff_unit`, `integral_pow_le_mul_integral_autoConv_pow`, `sSup_autoConv_div_sq_ge` (Theorem 6) |
| Top-level export | [`Papers/arxiv-2210.09614.lean`](Papers/arxiv_2210_09614/) | Re-exports all seven modules in `namespace Papers.arxiv_2210_09614` |
