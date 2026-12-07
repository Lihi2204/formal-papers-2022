# Formalization of `arXiv:2210.14100` — *The Capacity of a Finite Field Matrix Channel*

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two statement-level mathematical discrepancies in the compiled source
`main.tex` (`arXiv:2210.14100`: Simon R. Blackburn and Jessica
Claridge, *The Capacity of a Finite Field Matrix Channel*), together with their compiling Lean 4
counterexamples and amended theorems under standard Lean axioms.

---

### 1. Boundary strictness at $b = 0$ and $b = a$ in Lemma 1 (, equation `\eqref{eqn:general_qbinomial}`)

- **Compiled location**: `main.tex` (`arXiv:2210.14100`), Section 4, Lemma 1 (, lines 244–253) and equation
  `\eqref{eqn:general_qbinomial}` (lines 256–260).
- **Note**: For non-negative integers $a, b$ with $b \le a$ and any prime power
  $q \ge 2$, setting $f(q) = \binom{a}{b}_q / q^{(a-b)b}$, Lemma 1 writes the strict inequalities
  $$1 < f(q) < \frac{1}{\prod_{j=1}^b (1 - q^{-j})} < 4 \qquad \text{and} \qquad q^{(a-b)b} < \binom{a}{b}_q \le q^{(a-b)b + \log_q 4}.$$
  At $b = 0$ (for every $a \ge 0$ and prime power $q \ge 2$), $\binom{a}{0}_q = 1 = q^{(a-0)\cdot 0}$,
  $f(q) = 1$, and $\prod_{j=1}^0 (1 - q^{-j}) = 1$, so $1 < f(q)$,
  $f(q) < \bigl(\prod_{j=1}^0 (1 - q^{-j})\bigr)^{-1}$, and $q^{(a-0)\cdot 0} < \binom{a}{0}_q$ each
  evaluate to $1 < 1$. Similarly, at $b = a \ge 1$, $\binom{a}{a}_q = 1 = q^{(a-a)a}$ and
  $f(q) = 1$, so $1 < f(q)$ and $q^{(a-a)a} < \binom{a}{a}_q$ evaluate to $1 < 1$ (whereas
  $f(q) = 1 < \bigl(\prod_{j=1}^a (1 - q^{-j})\bigr)^{-1} < 4$ holds for $a \ge 1$).
- **Counterexamples in Lean** (`Papers/arxiv_2210_14100/GaussianBinomial.lean`):
  - `Papers.arxiv_2210_14100.not_lem_qbinom_strict_at_zero`
  - `Papers.arxiv_2210_14100.not_lem_qbinom_strict_at_self`
- **Amended theorems in Lean** (`Papers/arxiv_2210_14100/GaussianBinomial.lean`):
  - Interior strict chain on $0 < b < a$: `Papers.arxiv_2210_14100.lem_qbinom_repaired`,
    `Papers.arxiv_2210_14100.lem_qbinom_repaired_real`,
    `Papers.arxiv_2210_14100.eqn_general_qbinomial_repaired`.
  - Upper product strictness on $0 < b \le a$:
    `Papers.arxiv_2210_14100.qBinomRatio_lt_inv_eulerQProd`.
  - Non-strict lower bounds and strict upper $4$-bound across all $0 \le b \le a$:
    `Papers.arxiv_2210_14100.eqn_general_qbinomial_le`,
    `Papers.arxiv_2210_14100.one_le_qBinomRatio`,
    `Papers.arxiv_2210_14100.qBinomRatio_le_inv_eulerQProd`,
    `Papers.arxiv_2210_14100.inv_eulerQProd_lt_four`.

---

### 2. Omitted square exponent in the $\mu + \tau < 2\nu$ branch of Theorem 14

- **Compiled location**: `main.tex` (`arXiv:2210.14100`), Section 7, Theorem 14 (, lines 825–829, and the
  preview sentence on line 588).
- **Note**: For a fixed prime power $q$ and fixed $\nu, \mu, \tau \in (0, 1)$ with
  $\tau \le \min\{\nu, \mu\}$, setting $n = \lfloor \nu \ell \rfloor$, $m = \lfloor \mu \ell \rfloor$,
  and $t = \lfloor \tau \ell \rfloor$, Theorem 14 states that when $\mu + \tau < 2\nu$, the base-$q$
  capacity of the AMMC is
  $$\frac{1}{4}(\mu - \tau)\ell^2 + O(\ell \log_q \ell),$$
  omitting the exponent $2$ on $(\mu - \tau)$. As shown in the proof of Theorem 14 on line 831
  ($\lceil (m - t)/2 \rceil \cdot \lfloor (m - t)/2 \rfloor = (\mu - \tau)^2 \ell^2 / 4 + O(\ell)$,
  matching Section 1 line 164), the true asymptotic capacity for $\mu + \tau < 2\nu$ is
  $\frac{1}{4}(\mu - \tau)^2 \ell^2 + O(\ell \log_q \ell)$. Whenever $\tau < \mu$, we have
  $0 < \mu - \tau < 1$, so the difference between the true capacity and the printed expression has
  leading term $-\frac{1}{4}(\mu - \tau)(1 - (\mu - \tau))\ell^2 = -\Theta(\ell^2)$, which is not
  $O(\ell \log_q \ell)$ as $\ell \to \infty$. In particular, at
  $(q, \nu, \mu, \tau) = (2, 3/4, 1/2, 1/4)$, all standing assumptions hold, the true capacity is
  $\frac{1}{64}\ell^2 + O(\ell \log_2 \ell)$, and the printed expression $\frac{1}{16}\ell^2$
  differs by $\frac{3}{64}\ell^2 \notin O(\ell \log_2 \ell)$.
- **Counterexamples in Lean** (`Papers/arxiv_2210_14100/FixedFieldCapacity.lean`):
  - `Papers.arxiv_2210_14100.not_thm_fixed_q_ammc_unsquared_of_lt` (for every prime power $q$ and
    every $\nu, \mu, \tau \in (0, 1)$ with $\tau \le \min\{\nu, \mu\}$, $\mu + \tau < 2\nu$, and
    $\tau < \mu$)
  - `Papers.arxiv_2210_14100.not_thm_fixed_q_ammc_unsquared_counterexample` (concrete instance at
    $q = 2, \nu = 3/4, \mu = 1/2, \tau = 1/4$)
- **Amended theorems in Lean** (`Papers/arxiv_2210_14100/FixedFieldCapacity.lean`):
  - `Papers.arxiv_2210_14100.thm_fixed_q_ammc_of_lt_two_mul_repaired`
  - `Papers.arxiv_2210_14100.thm_fixed_q_ammc_of_two_mul_le`
  - `Papers.arxiv_2210_14100.thm_fixed_q_ammc_repaired` and
    `Papers.arxiv_2210_14100.thm_fixed_q_ammc_repaired_field`
  - `Papers.arxiv_2210_14100.thm_fixed_q_ammc_unsquared_iff_eq` (showing that under
    $\mu + \tau < 2\nu$, the unsquared formula holds if and only if $\tau = \mu$)

## Source & Attribution

- **Title**: *The Capacity of a Finite Field Matrix Channel*
- **Author(s)**: Simon R. Blackburn, Jessica Claridge
- **Copyright**: Copyright © 2025 Simon R. Blackburn, Jessica Claridge (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.14100 (`arXiv:2210.14100v4`); DOI: https://doi.org/10.1109/tit.2025.3536077; *IEEE Transactions on Information Theory*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Umbrella**: `Papers/arxiv_2210_14100.lean` (`namespace Papers.arxiv_2210_14100`)
- **Scope**: Formalizes every definition, lemma, corollary, theorem, counterexample, and constructive coding scheme in `main.tex` (`arXiv:2210.14100`), reusing canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib.InformationTheory.ChannelCapacity.{Defs,Converse}`, `PaperLib.InformationTheory.RateDistortion.Defs`, `PaperLib.InformationTheory.Entropy.{Shannon,Conditional,SourceCoding,ChannelCapacity}`, `PaperLib.InformationTheory.Coding.SubspaceCode`, and `PaperLib.LinearAlgebra.FiniteDimensional.{GaussianBinomial,GaussianBinomialBounds,SubspaceCount}`). Figure 1 in Section 1 is an introductory 6-node directed random linear network coding (RLNC) diagram over $\mathbb{F}_2$ motivating $Y = A(X + W)$ at $(n, m, k, t) = (6, 6, 3, 2)$, whose $(6, 6, 3, 2)$ parameter regime is included in the proved capacity benchmarks in `LargeFieldCapacity.lean`.

## Module Map (`Papers/arxiv_2210_14100/`)

- `GaussianBinomial.lean`: Prime-power filter `Filter.atTop` on `{q : ℕ // IsPrimePow q}`, canonical finite fields `PrimePowField q`, normalized Gaussian $q$-binomial ratios `qBinomRatio`, finite Euler products `eulerQProd` with universal $1/4$ and $4$ bounds, Lemma 1 with boundary counterexamples and interior repairs, Corollary 2, and Corollary 3.
- `RowSpaceRank.lean`: Matrix row spaces `rowSpace`, left and two-sided $\mathrm{GL}$-orbit characterizations of row space and matrix rank (`rowSpace_eq_iff_exists_gl_mul`, `rank_eq_iff_exists_gl_mul_gl`), and Lemma 4 on exact rank-$k$ matrix counts, finite-$q$ bounds, and base-$q$ logarithmic asymptotics.
- `MatrixChannel.lean`: Canonical AMMC (`ammcChannel`) and $k$-AMMC (`kAmmcChannel`) discrete memoryless channels over arbitrary finite fields, field-isomorphism invariance, the Section 3 counterexample on `SubspaceCode.subspaceDist` (`exists_kAmmcChannel_ne_of_subspaceDist_eq`), Lemma 5 via transitive $\mathrm{GL}_n(F) \times \mathrm{GL}_m(F)$ equivariance, the Section 6 rank-conditioning capacity sandwich, and the discrete quadratic maximizer (`sup_kAmmcAsymptoticFormula_eq_ammcAsymptoticFormula`).
- `PosteriorUniformity.lean`: Exact witness count `ammcWitnessCount`, Lemma 6 on posterior uniformity given $\mathrm{rk}(Y)$ and $\dim(\mathrm{row}(X) \cap \mathrm{row}(Y))$, posterior fiber count `kAmmcFiberCount`, and event-conditioned conditional-entropy sandwich bounds.
- `LargeFieldDimensions.lean`: Lemma 7 on independent subspace-intersection probabilities and Lemma 8 on generic channel dimensions of $Y = A(X + W)$ as $q \to \infty$.
- `CodingScheme.lean`: Explicit Section 8 block-matrix encoder and subspace-intersection decoder (`codingEncode`, `codingDecode`, `codingDecode_gl_mul_add_eq_some`) achieving reliable recovery across all messages as $q \to \infty$ (`tendsto_coding_scheme_success_primePow`).
- `LargeFieldCapacity.lean`: Theorem 9 and Theorem 10 on the $q \to \infty$ capacities of the $k$-AMMC and AMMC (both along prime powers and universally over arbitrary finite fields), together with intended-domain parameter benchmarks.
- `FixedFieldSubspace.lean`: Lemma 11 establishing $1 - \ell^{-7}$ subspace-intersection concentration for fixed $q$ and growing matrix dimensions, together with sequential prefix-row linear-independence bounds.
- `FixedFieldDimensions.lean`: Lemma 12 establishing $> 1 - \ell^{-3}$ joint concentration of $\mathrm{rk}(Y)$, $\dim(\mathrm{row}(X) \cap \mathrm{row}(Y))$, and $\mathrm{rk}(Y) - \dim(\mathrm{row}(X) \cap \mathrm{row}(Y))$.
- `FixedFieldKAmmc.lean`: Theorem 13 together with equations `\eqref{eqn:HX}` and `\eqref{eqn:HXY}` and an intended-domain positive-capacity witness (`exists_thm_qfixed_k_ammc_capacity_positive_witness`).
- `FixedFieldCapacity.lean`: Theorem 14 establishing the fixed-$q$ asymptotic capacity of the AMMC as $\ell \to \infty$ in both regimes $2\nu \le \mu + \tau$ and $\mu + \tau < 2\nu$, together with counterexamples and sharpness characterization for the unsquared exponent slip in the second branch and intended-domain witnesses (`exists_thm_fixed_q_ammc_repaired_witnesses`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module(s) | Key Declarations (`Papers.arxiv_2210_14100`) |
|:--- |:--- |:--- |
| Sec. 1, AMMC model (lines 46–51) | `MatrixChannel.lean` | `ammcChannel`, `ammcChannel_def`, `channelCapacityBase_ammcChannel_equiv` |
| Sec. 3, Subspace distance & $4 \times 4$ $\mathbb{F}_2$ counterexample (lines 200–222) | `MatrixChannel.lean` | `exists_kAmmcChannel_ne_of_subspaceDist_eq` (with `SubspaceCode.subspaceDist`) |
| Sec. 4, Lemma 1 , `\eqref{eqn:general_qbinomial}`–`\eqref{eqn:log_qbinomial}` (lines 244–272) | `GaussianBinomial.lean` | `qBinomRatio`, `eulerQProd`, `lem_qbinom_repaired`, `eqn_general_qbinomial_repaired`, `eqn_general_qbinomial_le`, `not_lem_qbinom_strict_at_zero`, `not_lem_qbinom_strict_at_self`, `tendsto_qBinom_div_pow_primePow`, `tendsto_logb_qBinom_primePow` |
| Sec. 4, Corollary 2  (lines 274–287) | `GaussianBinomial.lean` | `probSpanDimEqMin`, `prod_le_probSpanDimEqMin`, `probSpanDimEqMin_self`, `one_fourth_lt_probSpanDimEqMin_self`, `tendsto_probSpanDimEqMin_primePow` |
| Sec. 4, Corollary 3  (lines 299–312) | `GaussianBinomial.lean` | `qBinom_sub_mul_pow_div_qBinom`, `qBinom_add_sub_mul_pow_div_qBinom`, `tendsto_subspace_count_of_add_le`, `tendsto_subspace_count_of_le_add`, `cor_subspace_count` |
| Sec. 4, Lemma 4  (lines 327–333) | `RowSpaceRank.lean` | `rankMatrixCount`, `rankMatrixCount_eq`, `sub_logb_four_le_logb_rankMatrixCount`, `logb_rankMatrixCount_le_add_logb_four`, `tendsto_logb_rankMatrixCount_primePow` |
| Sec. 5, $k$-AMMC & Lemma 5  (lines 350–359) | `MatrixChannel.lean` | `kAmmcChannel`, `isWeaklySymmetricChannel_kAmmcChannel`, `channelCapacity_kAmmcChannel_eq_uniform`, `channelCapacityBase_kAmmcChannel_eq_uniform` |
| Sec. 5, Lemma 6  (lines 361–393) | `PosteriorUniformity.lean` | `ammcWitnessCount`, `ammcWitnessCount_eq_of_finrank_eq`, `channelJoint_uniform_kAmmcChannel_eq`, `bind_uniform_kAmmcChannel_eq`, `cond_uniform_kAmmcChannel_eq`, `lem_prob_uniform` |
| Sec. 5, Lemma 7  (lines 396–418) | `LargeFieldDimensions.lean` | `probSubspaceInfDimEq`, `lem_subspace_intersection`, `lem_subspace_intersection_int` |
| Sec. 5, Lemma 8  (lines 420–472) | `LargeFieldDimensions.lean` | `probGenericDimensions`, `le_probGenericDimensions`, `lem_generic_dimensions`, `lem_generic_dimensions_int` |
| Sec. 5, Theorem 9  (lines 476–517) | `LargeFieldCapacity.lean` | `tendsto_condEntropyBase_uniform_kAmmcChannel`, `thm_k_ammc_capacity`, `tendsto_channelCapacityBase_kAmmcChannel` |
| Sec. 6, Theorem 10  (lines 524–582) | `MatrixChannel.lean`, `LargeFieldCapacity.lean` | `channelCapacityBase_ammcChannel_le_sup_add_logb`, `sup_kAmmcAsymptoticFormula_eq_ammcAsymptoticFormula`, `thm_ammc_capacity`, `thm_ammc_capacity_of_two_mul_le`, `thm_ammc_capacity_of_lt_two_mul`, `tendsto_channelCapacityBase_ammcChannel` |
| Sec. 7, Lemma 11  (lines 594–637) | `FixedFieldSubspace.lean` | `probQFixedSubspaceInf`, `one_sub_inv_pow_seven_le_probQFixedSubspaceInf`, `lem_qfixed_subspace_intersection` |
| Sec. 7, Lemma 12  (lines 641–714) | `FixedFieldDimensions.lean` | `probQFixedGenericRefined`, `probQFixedGenericDimensions`, `one_sub_inv_pow_three_lt_probQFixedGenericRefined`, `lem_qfixed_generic_dimensions_refined`, `lem_qfixed_generic_dimensions` |
| Sec. 7, Theorem 13  (lines 718–823) | `FixedFieldKAmmc.lean` | `eqn_hx_uniform_kAmmcChannel`, `eqn_hxy_uniform_kAmmcChannel`, `thm_qfixed_k_ammc_capacity_field`, `thm_qfixed_k_ammc_capacity`, `exists_thm_qfixed_k_ammc_capacity_positive_witness` |
| Sec. 7, Theorem 14  (lines 825–832) | `FixedFieldCapacity.lean` | `thm_fixed_q_ammc_repaired_field`, `thm_fixed_q_ammc_of_two_mul_le`, `thm_fixed_q_ammc_of_lt_two_mul_repaired`, `thm_fixed_q_ammc_repaired`, `not_thm_fixed_q_ammc_unsquared_of_lt`, `not_thm_fixed_q_ammc_unsquared_counterexample`, `thm_fixed_q_ammc_unsquared_iff_eq` |
| Sec. 8, Block-matrix coding scheme  (lines 835–875) | `CodingScheme.lean` | `codingDimX`, `codingDimY`, `codingSubspace`, `codingEncode`, `codingDecode`, `codingDecode_gl_mul_add_eq_some`, `probCodingSuccess`, `tendsto_coding_scheme_success_primePow` |
