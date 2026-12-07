# Formalization of Gavalakis & Kontoyiannis (`arXiv:2204.05033`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the finite de Finetti theorem and method-of-types / Gibbs-conditioning
argument from Section 2 of *Information in probability: Another information-theoretic proof of a
finite de Finetti theorem* (`arXiv:2204.05033v3`, submitted `2022-04-11`), together with explicit
counterexamples for statement and proof discrepancies in the source preprint.

## Source & Attribution

- **Title**: *Information in probability: Another information-theoretic proof of a finite de Finetti theorem*
- **Author(s)**: Lampros Gavalakis, Ioannis Kontoyiannis
- **Copyright**: Copyright © 2022 Lampros Gavalakis, Ioannis Kontoyiannis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.05033v3 (`arXiv:2204.05033v3`, submitted `2022-04-11`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, and counterexamples in `Papers.arxiv_2204_05033` are proved
unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Compiled mathematical scope**: Formalizes Section 2 of `main.tex`:
  Theorem 1 (Eq. (9)), Remarks 1–3, Steps 1–3 and the joint
  convexity reduction (Eqs. (10), (12), and (14)),
  Lemma 1, Lemma 2, and Lemma 3,
  plus a concrete non-i.i.d. finite exchangeable witness (`balancedUrnMeasure 400`,
  `urnCoord 800`, $n = 800$, $k = 2$). Section 1 is a historical survey; the Section 1
  Pinsker constant discrepancy (Eq. (2)) is documented and resolved via the sharp
  natural-log Pinsker inequality (`TauCeti.etvDist_sq_le_two_mul_klDiv`), while the classical
  infinite de Finetti theorem mentioned in Eq. (7) and Remark 3 is already established
  in `TauCeti.Probability.deFinetti` (here we prove the quantitative Pinsker total-variation
  bound and $n \to \infty$ total-variation convergence in `etvDist_prefixLaw_le` and
  `tendsto_etvDist_prefixLaw_atTop`).
- **Source discrepancy repairs**: See [Formalization Notes](#formalization-notes) for four source notes and their
  verified counterexamples in [`Errata.lean`](Papers/arxiv_2204_05033/Errata.lean). Specifically:
  1. Lemma 1 Part 2 (`main.tex:908–909`) is false as stated (`lemma1_part2_cyclic_counterexample`,
     `lemma1_part2_binary_nonexistence`); in the divisible-case proof
     (`klDiv_prefixLaw_le_epsBound_of_dvd`), the existence of a Regime B block type
     $W \in E_k(Q) \cap \mathcal{P}_\ell$ with $D(W \Vert Q^k) \le \delta_{n,k}$ is established
     directly via an expected $\chi^2$-divergence bound (`exists_avgMarginalSet_type_klDiv_le_delta`)
     without altering Theorem 1 or Lemma 2.
  2. Theorem 1 is proved **both** via Section 2's divisible proof assuming `k ∣ n`
     (`klDiv_prefixLaw_le_epsBound_of_dvd`) **and** unconditionally for all
     $1 \le k \le (n/100)^{1/3}$ with the exact empirical mixing measure $\mu_n$ and exact bound
     $\epsilon(n, k)$ (`klDiv_prefixLaw_le_epsBound`), via the Diaconis–Freedman
     Radon–Nikodym bound (`klDiv_prefixLaw_le_sq_div_of_two_mul_le`).

## Paper-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2204_05033`, built on canonical shared
probability, KL-divergence, Shannon-entropy, exchangeability, and method-of-types carriers from
`Mathlib`, `TauCeti`, and `PaperLib`.

| Paper item (`main.tex`) | Lean module | Main Lean declaration(s) |
| :--- | :--- | :--- |
| Parameters $\alpha_{n,k}, \delta_{n,k}, \epsilon(n,k), M$ (Theorem 1 & Lemma 1) | [`Defs.lean`](Papers/arxiv_2204_05033/Defs.lean) | `alphaParam`, `deltaParam`, `epsBound`, `permRadius` |
| Empirical-type law $\mu_n$, mixture $M_{\mu,k}$, $E_k(Q)$, $U_k$, $B_r(Q)$ | [`Defs.lean`](Papers/arxiv_2204_05033/Defs.lean) | `empiricalLaw`, `mixtureIID`, `avgMarginalSet`, `uniformProd`, `divBall` |
| Type-class conditioning (Eq. (10), Subsection 2.1) | [`ExchangeableBlocks.lean`](Papers/arxiv_2204_05033/ExchangeableBlocks.lean) | `condPrefixLaw_eq_uniformOn_finTypeClass`, `condPrefixLaw_eq_condPiUniform_finTypeClass` |
| $k = 1$ identity (Subsection 2.1) | [`ExchangeableBlocks.lean`](Papers/arxiv_2204_05033/ExchangeableBlocks.lean) | `prefixLaw_one_eq_mixtureIID_one`, `klDiv_prefixLaw_one_eq_zero` |
| Block partition & $E_k(Q)$ (Eq. (12), Subsection 2.1) | [`ExchangeableBlocks.lean`](Papers/arxiv_2204_05033/ExchangeableBlocks.lean) | `blockSplitEquiv`, `empiricalMeasure_mem_avgMarginalSet_iff`, `map_eval_zero_uniformOn_avgMarginalSet` |
| Joint convexity chain (Eq. (14), Subsection 2.1) | [`ExchangeableBlocks.lean`](Papers/arxiv_2204_05033/ExchangeableBlocks.lean) | `klDiv_prefixLaw_le_condExp_klDiv` |
| Lemma 1 Part 1 (Subsection 2.1) | [`PermutationApprox.lean`](Papers/arxiv_2204_05033/PermutationApprox.lean) | `permBlocks`, `permBlockType_mem_avgMarginalSet`, `exists_avgMarginalSet_type_max_abs_sub_le` |
| Regime B $\chi^2$/KL repair for Lemma 1 Part 2 | [`PermutationApprox.lean`](Papers/arxiv_2204_05033/PermutationApprox.lean) | `avg_chiSq_permBlockType_le`, `chiSq_bound_le_deltaParam`, `exists_avgMarginalSet_type_klDiv_le_delta` |
| Pythagorean identity on $E_k(Q)$ (Subsection 2.1, proof of Lemma 2) | [`ConditionalLimit.lean`](Papers/arxiv_2204_05033/ConditionalLimit.lean) | `klDiv_uniformProd_eq_add_of_avgMarginalSet`, `klDiv_le_of_avgMarginalSet_mem_divBall` |
| Lemma 3 (Subsection 2.1) | [`ConditionalLimit.lean`](Papers/arxiv_2204_05033/ConditionalLimit.lean) | `klDiv_le_mul_log_of_avgMarginalSet` |
| Lemma 2 (Subsection 2.1) | [`ConditionalLimit.lean`](Papers/arxiv_2204_05033/ConditionalLimit.lean) | `condExp_klDiv_le_epsBound` |
| Theorem 1, divisible case (Section 2, Eq. (9)) | [`MainTheorem.lean`](Papers/arxiv_2204_05033/MainTheorem.lean) | `klDiv_prefixLaw_le_epsBound_of_dvd` |
| Theorem 1, unrestricted (Section 2, Remark 2) | [`MainTheorem.lean`](Papers/arxiv_2204_05033/MainTheorem.lean) | `klDiv_prefixLaw_le_sq_div_of_two_mul_le`, `klDiv_prefixLaw_le_epsBound` |
| TV convergence (Section 2, Remarks 1 & 3) | [`MainTheorem.lean`](Papers/arxiv_2204_05033/MainTheorem.lean) | `etvDist_prefixLaw_le`, `tendsto_epsBound_atTop`, `tendsto_etvDist_prefixLaw_atTop` |
| Non-vacuity witness ($n=800, k=2$, non-i.i.d.) | [`MainTheorem.lean`](Papers/arxiv_2204_05033/MainTheorem.lean) | `balancedUrnMeasure`, `balancedUrnMeasure_400_coord_not_indep`, `klDiv_prefixLaw_balancedUrn_400` |
| Discrepancy counterexamples | [`Errata.lean`](Papers/arxiv_2204_05033/Errata.lean) | `pinsker_paper_constant_counterexample`, `lemma1_part2_cyclic_counterexample`, `lemma1_part2_binary_nonexistence`, `inv_one_sub_pow_le_one_add_mul_counterexample`, `falling_factorial_ratio_two_mul_counterexample` |

## Formalization Notes

All line numbers and references below refer to the compiled LaTeX source
`main.tex`
for `arXiv:2204.05033v3` (submitted `2022-04-11`). All counterexamples and repairs are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Lemma 1 Part 2: Entropy Continuity in Sup-Norm (Subsection 2.1, `main.tex:908–909, 1080–1083`)

**Source statement**: After proving Part 1 of Lemma 1 — existence of $W \in E_k(Q) \cap \mathcal{P}_\ell$
satisfying $\max_{a_1^k \in A^k} |W(a_1^k) - Q^k(a_1^k)| \le M$ — the second part of Lemma 1 states
that for $2 \le k \le \sqrt{\ell}/10$,
$$|H(W) - H(Q^k)| \le -M \log \frac{M}{m^k},$$
citing `[Csiszár–Körner 1981, Lemma 2.7]` (with $M < 1/2$).

**Discrepancy**: Csiszár–Körner's entropy continuity lemma bounds $|H(P) - H(P')|$ in terms of
the total-variation ($\ell_1$) distance $\|P - P'\|_1$, rather than the pointwise sup-norm
$\|W - Q^k\|_\infty \le M$. Passing from $\|W - Q^k\|_\infty \le M$ to $\|W - Q^k\|_1$ introduces
a factor of $m^k$, so the bound $-M \log(M/m^k)$ does not follow from Part 1 and in fact fails
in two stronger forms formalized in [`Errata.lean`](Papers/arxiv_2204_05033/Errata.lean):

1. **Failure of Part 1 $\implies$ Part 2 (`lemma1_part2_cyclic_counterexample`,
   `exists_lemma1_part2_cyclic_counterexample`)**: For $A = \mathrm{Fin}\;4$ ($m = 4$), $k = 4$,
   $\ell = 1600$ ($2 \le 4 \le \sqrt{1600}/10$), uniform $Q = \mathrm{cyclicShiftQ} \in \mathcal{P}_{1600 \cdot 4}$,
   and the cyclic-shift law $W = \mathrm{cyclicShiftW}$ supported uniformly on the $4$ cyclic shifts
   $i \mapsto i + r$ in $(\mathrm{Fin}\;4)^4$, we have $W \in E_4(Q) \cap \mathcal{P}_{1600}$ and
   $\max_a |W(a) - Q^4(a)| \le M(1600, 4)$, yet
   $|H(W) - H(Q^4)| = 6 \log 2 > -M(1600, 4)\log(M(1600, 4) / 4^4)$.
2. **Unconditional nonexistence for large $k$ (`lemma1_part2_binary_nonexistence`)**: Any
   $\ell$-type $W \in \mathcal{P}_\ell$ is supported on at most $\ell$ points, so $H(W) \le \log \ell$
   (`finiteShannonEntropy_le_log_support_card`). Taking $A = \mathrm{Bool}$ ($m = 2$), $k = 30$,
   $\ell = 90000$ ($2 \le 30 \le \sqrt{90000}/10 = 30$), and uniform $Q \in \mathcal{P}_{90000 \cdot 30}$,
   every $\ell$-type $W \in \mathcal{P}_{90000}$ satisfies $H(W) \le \log 90000 < 17 \log 2$ while
   $H(Q^{30}) = 30 \log 2$, so $|H(W) - H(Q^{30})| > 13 \log 2 > -M \log(M / 2^{30})$.

**Resolution in formalization**: Lemma 1 Part 1 is proved as stated
(`exists_avgMarginalSet_type_max_abs_sub_le` in [`PermutationApprox.lean`](Papers/arxiv_2204_05033/PermutationApprox.lean)).
Inside Lemma 2, Lemma 1 Part 2 was only needed in the Regime B range
$2 m^k \log(\ell + 1) < \ell \delta_{n,k}$ to guarantee existence of a type
$W_0 \in E_k(Q) \cap \mathcal{P}_\ell$ with $D(W_0 \Vert Q^k) \le \delta_{n,k}$. We establish this
directly via the expected $\chi^2$ divergence of random-permutation block types
(`avg_chiSq_permBlockType_le`, `chiSq_bound_le_deltaParam`, `klDiv_le_chiSq_of_avgMarginalSet`,
and `exists_avgMarginalSet_type_klDiv_le_delta`), leaving Lemma 2 (`condExp_klDiv_le_epsBound`)
and Theorem 1 (`klDiv_prefixLaw_le_epsBound_of_dvd`) intact with the exact parameters of `main.tex`.

### 2. Intermediate Inequalities in the Proof of Lemma 1 (`main.tex:970, 973`)

**Source statements**: Inside the proof of Lemma 1 (initially under $k \le \ell$ before specializing
to $2 \le k \le \sqrt{\ell}/10$):

- `main.tex:970` states: "$(1 - x)^{-k} \le 1 + k x$ for $x \in [0, 1)$", applied at $x = 1/\ell$.
- `main.tex:973` states the falling-factorial estimate
  $\mathbb{P}(V_1^{2k} = a_1^k * a_1^k) \le Q^k(a_1^k)^2 (1 + 4k/\ell)$ via the same ratio bound.

**Discrepancies**:

- For $k = 2$ and $x = 1/2 \in [0, 1)$, $(1 - 1/2)^{-2} = 4 > 2 = 1 + 2 \cdot (1/2)$
  (`inv_one_sub_pow_le_one_add_mul_counterexample`, `exists_inv_one_sub_pow_gt_one_add_mul`).
- The corresponding falling-factorial prefactor $(\ell k)^{2k} / (\ell k)_{2k} \le 1 + 4k/\ell$ fails
  for general $\ell > k \ge 1$, e.g. at $\ell = 4, k = 3$ where
  $12^6 / (12)_6 = 1728 / 385 > 4 = 1 + 4 \cdot 3 / 4$
  (`falling_factorial_ratio_two_mul_counterexample`, `exists_falling_factorial_ratio_two_mul_gt`).

**Resolution in formalization**: In [`PermutationApprox.lean`](Papers/arxiv_2204_05033/PermutationApprox.lean), when
$M(\ell, k) < 1$ (which already implies $9k < \ell$, `nine_mul_lt_of_permRadius_lt_one`; when
$M(\ell, k) \ge 1$, Lemma 1 Part 1 holds trivially), we prove both
$(\ell k)^k / (\ell k)_k \le 1 + k/\ell$ and $(\ell k)^{2k} / (\ell k)_{2k} \le 1 + 4k/\ell$
rigorously via `pow_div_descFactorial_le_exp` and $e^u \le 1 + 2u$ on $[0, 1/2]$
(`avg_permBlockType_real_singleton_le`, `avg_offdiag_perm_le`).

### 3. Section 1 Natural-Logarithm Pinsker Constant (Section 1, Eq. (2), `main.tex:246–248`)

**Source statement**: `main.tex:181` specifies that throughout the paper $\log$ denotes the
natural logarithm, and `main.tex:246–248` writes Pinsker's inequality (Eq. (2)) as
$$D(\mu \Vert \nu) \ge \frac{1}{2 \log 2} \|\mu - \nu\|_1^2.$$

**Discrepancy**: The constant $1 / (2 \log 2)$ applies to base-2 relative entropy (bits); with
natural logarithms (nats), the sharp constant is $1/2$ (`pinsker_bool_sharp_constant`,
`TauCeti.etvDist_sq_le_two_mul_klDiv`). For $\mu = (3/5, 2/5)$ and $\nu = (1/2, 1/2)$ on
`Bool`, `pinsker_paper_constant_counterexample` proves
$D(\mu \Vert \nu) < \frac{1}{2 \log 2} \|\mu - \nu\|_1^2$.

**Resolution in formalization**: Total-variation bounds in [`MainTheorem.lean`](Papers/arxiv_2204_05033/MainTheorem.lean)
(`etvDist_prefixLaw_le`, `tendsto_etvDist_prefixLaw_atTop`) apply the sharp natural-log Pinsker
inequality `TauCeti.etvDist_sq_le_two_mul_klDiv` ($d_{\mathrm{TV}}(\mu, \nu)^2 \le \frac{1}{2} D(\mu \Vert \nu)$).

### 4. Non-Divisible Lengths $k \nmid n$ in Remark 2 (`main.tex:680–688`)

**Source statement**: Theorem 1 (Section 2, Eq. (9), `main.tex:621–645`) states
$D(P_k \Vert M_{\mu, k}) \le \epsilon(n, k)$ for all $1 \le k \le (n/100)^{1/3}$, where
$\mu = \mu_n$ is the law of $\hat{P}_{X_1^n}$. Remark 2 (`main.tex:680–688`) notes that the
Section 2 proof assumes $k \mid n$ ($n = k\ell$), and suggests reducing the general case by
replacing $n$ with a multiple of $k$ at least $n - k$ to obtain $\epsilon(n-k, k)$ in place of
$\epsilon(n, k)$.

**Discrepancy**: Restricting to a prefix of length $n' = k\lfloor n/k \rfloor$ alters the mixing
measure from $\mu_n = \mathrm{Law}(\hat{P}_{X_1^n})$ to $\mu_{n'} = \mathrm{Law}(\hat{P}_{X_1^{n'}})$
(so the divisible argument bounds $D(P_k \Vert M_{\mu_{n'}, k}) \le \epsilon(n', k)$ rather than
$D(P_k \Vert M_{\mu_n, k})$) and yields the weaker bound $\epsilon(n-k, k)$ instead of $\epsilon(n, k)$.

**Resolution in formalization**: [`MainTheorem.lean`](Papers/arxiv_2204_05033/MainTheorem.lean) formalizes **both**:
1. The paper's Subsection 2.1 divisible proof under `hdvd : k ∣ n`
   (`klDiv_prefixLaw_le_epsBound_of_dvd`).
2. An unconditional proof of the literal unrestricted Theorem 1 statement (`klDiv_prefixLaw_le_epsBound`)
   for all $1 \le k \le (n/100)^{1/3}$ with the exact empirical mixing measure `empiricalLaw P X n`
   ($\mu_n$) and exact upper bound `epsBound |A| n k` ($\epsilon(n, k)$), proved via the
   Diaconis–Freedman Radon–Nikodym KL bound (`klDiv_prefixLaw_le_sq_div_of_two_mul_le`) and the
   elementary bound $k^2 / n \le \epsilon(|A|, n, k)$ (`sq_div_le_epsBound`).
