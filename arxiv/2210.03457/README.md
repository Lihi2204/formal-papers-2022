# Formalization of `arXiv:2210.03457v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Bressoud-Subbarao type weighted partition identities for a generalized divisor function*
- **Author(s)**: Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, Bibekananda Maji
- **Copyright**: Copyright © 2022 Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, Bibekananda Maji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.03457 (`arXiv:2210.03457v1`, submitted 2022-10-07); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This folder formalizes `main.tex` (`arXiv:2210.03457v1`) inside `namespace Papers.arxiv_2210_03457` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical definitions and APIs from `Mathlib`, `TauCeti`, and `PaperLib` (no external megatheorems and no conjecture axioms).

Every theorem, lemma, proposition, corollary, and partition/q-series identity compiled in Sections 1–3 of `main.tex` is proved:

1. **Ramanujan's Entry 4, Kluyver's identity, Uchimura's identity, and Dilcher's binomial identity (Section 1)**:
   - Ramanujan's Entry 4 is proved across its full meromorphic domain $\|q\| < 1$, $1 - c q^n \ne 0$ ($n \ge 1$) against $\sum_{n=1}^\infty c q^n / (1 - c q^n)$ (`tsum_ramanujan_entry4_meromorphic`), together with the geometric-Lambert identity $\sum_{n=1}^\infty c^n q^n / (1 - q^n)$ for $\|c q\| < 1$ (`tsum_ramanujan_entry4`) and Kluyver's $c = 1$ identity (`tsum_kluyver`, ).
   - Dilcher's binomial $q$-series identity is established in both shifted-exponent (`dilcher_binomial_qseries`) and negative-`zpow` (`dilcher_binomial_qseries_zpow`) forms, specializing at $k = 1$ to Uchimura's three-way $q$-series identity (`uchimura_qseries_identity`, ).
   - Uchimura's Bell-polynomial and EGF identities and Dilcher's divisor-convolution formulas $C_1(n), C_2(n), C_3(n), C_4(n)$ are proved (`uchimura_egf_one_eq`, `uchimura_analytic_egf_one_eq`, `uchimuraM_one_eq_completeBellPoly`, `coeff_formalUchimuraM_one`, `sum_distincts_smallestPart_sq_eq_sigma_add_conv`, `sum_distincts_smallestPart_cube_eq`, `sum_distincts_smallestPart_fourth_eq`), together with Dilcher's rational multivariate polynomial theorem (: `tsum_dilcher_eq_aeval_dilcherPoly`, `exists_mvPolynomial_dilcher_qseries`).
2. **Bressoud–Subbarao generalization and generalized Uchimura identities (Sections 2–3)**:
   - The generalized divisor function $\sigma_{z,c}(n) = \sum_{d \mid n} d^z c^d$ (`generalizedDivisorSum`) and the two-variable Bressoud–Subbarao identity are proved via the combinatorial residue-fiber pairing on $\mathcal{D}(n) \cap \mathcal{C}(N)$ (`sum_bressoudSubbaraoSet_neg_one_pow`, `sum_distincts_Icc_smallestPart_shift`, `sum_distincts_generalizedDivisorSum`, `sum_distincts_pow_eq_sigma`, `sum_distincts_smallestPart_eq_card_divisors`, `card_distinctPartSizes_one_eq_sum_distincts`).
   - Note on the alternative remark at `main.tex:469–476`: the unnumbered remark mentioning an alternative analytic proof of  via the Riemann–Liouville fractional derivative $D^z(c^j)$ applied to  is not formalized separately via Gamma-function fractional calculus, since  is proved completely by the paper's primary combinatorial proof and the fractional-derivative arguments in Section 3 are formalized algebraically over $\mathbb{Z}[X]$.
   - The generalized Uchimura identities (, `\label{M_{m,c}}`, ) are proved in formal power-series (`uchimura_egf_eq`), analytic exponential (`uchimura_analytic_egf_eq` for $\|q\| < 1$ and $\|c q\| e^{\|t\|} < 1$), Bell-polynomial (`uchimuraM_eq_completeBellPoly`), and distinct-parts partition expansion (`uchimuraM_eq_tsum_distincts`) forms, with explicit analytic convergence hypotheses `‖q‖ < 1` and `‖c * q‖ < 1`.
3. **Andrews–Garvan–Liang coefficient-transfer identities and $p^{(2)}(n)$ (Sections 2–3)**:
   - The Andrews–Garvan–Liang / Dixit–Maji polynomial identities are proved unconditionally in `PowerSeries ℤ[X]` (`AndrewsGarvanLiang.lean`), yielding additive-group coefficient-transfer master identities (`WeightedPartitions.lean`).
   - For  and , both sharp forms are proved: the literal range $0 \le j \le \nu_d(\pi)$ under `0 < k.re` (`sum_distincts_smallestPart_cpow_mul_pow_eq`, `sum_distincts_smallestPart_cpow_eq`) and for positive integers $0 < k$ over commutative rings (`sum_distincts_smallestPart_pow_mul_pow_eq`, `sum_distincts_smallestPart_pow_eq`), as well as the entire analytic continuation for all $k \in \mathbb{C}$ by filtering to positive bases $j < \ell(\pi)$ (`sum_distincts_smallestPart_cpow_mul_pow_eq_filter_lt`, `sum_distincts_smallestPart_cpow_eq_filter_lt`).
   - Downstream reductions for $k = 1, 2$ and both formulas for $p^{(2)}(n)$ ( /  via `two_mul_card_distinctPartSizes_two_eq`, `card_distinctPartSizes_two_eq_half_divisor_conv`, `card_distinctPartSizes_two_six`;  via `card_distinctPartSizes_two_eq_sum_distincts`) as well as the unconditional interval-sum identity  (`sum_distincts_Icc_cpow_mul_pow_eq`, `sum_distincts_Icc_pow_mul_pow_eq`) are proved in full.

Statement discrepancies found during formalization (, , `main.tex:223`, , and ) are logged with compiling standard-Lean-axioms counterexamples in [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv_2210_03457.lean](Papers/arxiv_2210_03457/): root export module importing all eleven paper modules.
- [CompleteBell.lean](Papers/arxiv_2210_03457/CompleteBell.lean): `bellMultiplicityTuples`, `completeBellMvPoly`, low-order evaluations, binomial recurrence, and formal EGF identity.
- [BressoudSubbaraoSet.lean](Papers/arxiv_2210_03457/BressoudSubbaraoSet.lean): `bressoudSubbaraoSet`, interval characterization, and residue-fiber signed cancellation `sum_bressoudSubbaraoSet_neg_one_pow`.
- [BressoudSubbarao.lean](Papers/arxiv_2210_03457/BressoudSubbarao.lean): `generalizedDivisorSum`, `sum_distincts_Icc_smallestPart_shift`, `sum_distincts_generalizedDivisorSum`, and classical specializations.
- [AndrewsGarvanLiang.lean](Papers/arxiv_2210_03457/AndrewsGarvanLiang.lean): $\mathbb{Z}[X]$ proof of `sum_distincts_pow_smallestPart_sub_one_eq`, `sum_distincts_geom_smallestPart_eq`, and `sum_distincts_Icc_pow_eq`.
- [WeightedPartitions.lean](Papers/arxiv_2210_03457/WeightedPartitions.lean): additive-group coefficient-transfer theorems,  and  (both $\mathrm{Re}(k) > 0$ and entire $j < \ell(\pi)$ continuations), $k = 0$ counterexamples, and $k = 1, 2$ reductions.
- [DivisorIdentities.lean](Papers/arxiv_2210_03457/DivisorIdentities.lean): unconditional  identities, `card_distinctPartSizes_two_eq_sum_distincts`, and the exact $k = 0$ discrepancy formula with $n = 5$ counterexamples.
- [RamanujanEntry4.lean](Papers/arxiv_2210_03457/RamanujanEntry4.lean): `summable_ramanujan_entry4_lhs`, `tsum_ramanujan_entry4_meromorphic`, `tsum_ramanujan_entry4`, `ramanujan_entry4_rhs_not_summable_witness`, and `tsum_kluyver`.
- [DilcherBinomial.lean](Papers/arxiv_2210_03457/DilcherBinomial.lean): `dilcherNestedPartial`, `dilcherNestedSum`, `dilcher_binomial_qseries`, `dilcher_binomial_qseries_zpow`, and `uchimura_qseries_identity`.
- [UchimuraBell.lean](Papers/arxiv_2210_03457/UchimuraBell.lean): `uchimuraM`, `uchimuraK`, Lambert series, finite $q$-Pochhammer telescoping, `uchimuraM_eq_completeBellPoly`, `uchimura_egf_eq`, `uchimura_analytic_egf_eq`, and $c = 1$ specializations.
- [UchimuraPartitions.lean](Papers/arxiv_2210_03457/UchimuraPartitions.lean): `uchimuraM_eq_tsum_distincts`, `formalUchimuraM`, `formalUchimuraM_eq_completeBellPoly`, `coeff_formalUchimuraM_one`, Dilcher $C_2, C_3, C_4$ identities, $p^{(2)}(n)$ divisor-convolution formulas, and `uchimura_coeff_extra_param_counterexample`.
- [DilcherPolynomial.lean](Papers/arxiv_2210_03457/DilcherPolynomial.lean): `risingBinomPoly`, `dilcherPoly`, `tsum_dilcher_eq_aeval_dilcherPoly`, `exists_mvPolynomial_dilcher_qseries`, `uchimura_bell_numerator_typo_witness`, and `uchimura_coeff_extra_param_six_counterexample`.

## Formalization Notes

All counterexample witnesses and repaired theorems referenced below are proved in `namespace Papers.arxiv_2210_03457` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) against `main.tex` (`arXiv:2210.03457v1`).

### 1. Geometric Right-Hand Side Convergence in Ramanujan's Entry 4 (`main.tex:123–126`)

- **Compiled claim**: Equation  (`main.tex:123–126`, `arXiv:2210.03457v1`) states that for $|q| < 1$, $c \in \mathbb{C}$, and $1 - c q^n \ne 0$ ($n \ge 1$),
  $$\sum_{n=1}^{\infty} \frac{(-1)^{n-1} c^n q^{n(n+1)/2}}{(1 - q^n)(c q; q)_n} = \sum_{n=1}^{\infty} \frac{c^n q^n}{1 - q^n}.$$
- **Discrepancy**: On the full stated domain $|q| < 1$ and $1 - c q^n \ne 0$ ($n \ge 1$), the left-hand side converges (`summable_ramanujan_entry4_lhs`) to the meromorphic Lambert series $\sum_{n=1}^\infty c q^n / (1 - c q^n)$ (`tsum_ramanujan_entry4_meromorphic`). However, the terms of the geometric right-hand side satisfy $|c^n q^n / (1 - q^n)| \ge |c q|^n$, so that series diverges whenever $|c q| \ge 1$.
- **Witness**: `Papers.arxiv_2210_03457.ramanujan_entry4_rhs_not_summable_witness` exhibits $(q, c) = (1 / 2, 3)$, where $\lVert q \rVert < 1$, $1 - c q^n \ne 0$ for all $n \ge 1$, the left-hand series is summable, the geometric right-hand series is not summable, and the totalized `tsum` values are unequal.
- **Sharp formalized forms**: `Papers.arxiv_2210_03457.tsum_ramanujan_entry4_meromorphic` and `hasSum_ramanujan_entry4_meromorphic` hold across the full meromorphic domain $\lVert q \rVert < 1$ and $1 - c q^n \ne 0$ ($n \ge 1$); `tsum_ramanujan_entry4` and `hasSum_ramanujan_entry4` establish equality with the geometric right-hand side under the additional condition `hcq : ‖c * q‖ < 1`.

### 2. Numerator Typo in the Complete Bell Polynomial Formula (`main.tex:206`)

- **Compiled claim**: Item (2) of Theorem  (`main.tex:206`, `arXiv:2210.03457v1`) prints an unbound $n!$ in the numerator of the complete exponential Bell polynomial:
  $$Y_m(u_1, u_2, \dots, u_m) = \sum_{\Pi(m)} \frac{n!}{k_1! \cdots k_m!} \left(\frac{u_1}{1!}\right)^{k_1} \cdots \left(\frac{u_m}{m!}\right)^{k_m}.$$
- **Discrepancy**: The numerator should be $m!$, matching the corresponding definition in Theorem  (`main.tex:268`).
- **Witness**: `Papers.arxiv_2210_03457.uchimura_bell_numerator_typo_witness` verifies at $m = 1$, $n = 2$, $q = 1 / 2$ that $\lVert 1 / 2 \rVert < 1$ and $M_1(1 / 2) \ne 2! \cdot K_1(1 / 2)$.
- **Sharp formalized forms**: `Papers.arxiv_2210_03457.completeBellMvPoly` and `completeBellMvPoly_eq_sum_bellMultiplicityTuples` use $m!$, yielding `uchimuraM_one_eq_completeBellPoly` and `uchimuraM_eq_completeBellPoly`.

### 3. Stray $c^{s(\pi)}$ Factor in the Partition Formula for $C_m(n)$ (`main.tex:223`)

- **Compiled claim**: Following  (`main.tex:215–224`, `arXiv:2210.03457v1`), the text defines $C_m(n)$ as the coefficient of $q^n$ in Uchimura's parameter-free series $M_m(q) = \sum_{n=1}^\infty n^m q^n (q^{n+1})_\infty$ (`main.tex:197`) and displays
  $$C_m(n) = \sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} s(\pi)^m c^{s(\pi)}.$$
- **Discrepancy**: The unbound factor $c^{s(\pi)}$ corresponds to the generalized series $M_{m,c}(q)$ (`main.tex:289`), whereas the $q^n$-coefficient of $M_m(q)$ has $c = 1$ (consistent with $C_1(n) = d(n)$ and $C_2, C_3, C_4$ at `main.tex:217–220`).
- **Witnesses**: `Papers.arxiv_2210_03457.uchimura_coeff_extra_param_counterexample` shows that at $n = 1, m = 1, c = 2$ the $c$-weighted sum equals $2 \ne 1 = d(1)$, and `Papers.arxiv_2210_03457.uchimura_coeff_extra_param_six_counterexample` gives a multi-partition witness at $n = 6$ (where $|\mathcal{D}(6)| = 4$) evaluating to $376 \ne 4 = d(6)$.
- **Sharp formalized forms**: `Papers.arxiv_2210_03457.formalUchimuraM` encodes $M_m$ ($c = 1$) and proves `coeff_formalUchimuraM_one` ($C_1(n) = d(n)$) together with `sum_distincts_smallestPart_sq_eq_sigma_add_conv`, `sum_distincts_smallestPart_cube_eq`, and `sum_distincts_smallestPart_fourth_eq`; `uchimuraM_eq_tsum_distincts` records the $c$-weighted partition expansion of $M_{m,c}(q)$.

### 4. Boundary Discrepancy at $k = 0$ in Theorem  and Corollary  (`main.tex:283–296`)

- **Compiled claims**: Theorem  (, `main.tex:283–288`) and Corollary  (, `main.tex:291–296`, `arXiv:2210.03457v1`) state unconditionally for all complex numbers $k \in \mathbb{C}$ (and $c \in \mathbb{C}$) that
  $$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} s(\pi)^k c^{s(\pi)} = \sum_{\pi \in \mathcal{P}(n)} \sum_{j=0}^{\nu_d(\pi)} (-1)^j \binom{\nu_d(\pi)}{j} (\ell(\pi) - j)^k c^{\ell(\pi) - j}.$$
- **Discrepancy**: The proof (`main.tex:546–558`) applies the operator $(c \frac{d}{dc})^k$ for $k > 0$ (which annihilates constant terms $c^0$) and then invokes analytic continuation in $k$. Whenever a partition $\pi \in \mathcal{P}(n)$ satisfies $\ell(\pi) = \nu_d(\pi)$ (that is, every integer in $\{1, \dots, \ell(\pi)\}$ occurs as a part), the $j = \nu_d(\pi)$ summand on the right-hand side has base $\ell(\pi) - j = 0$. The analytic continuation of $0^k$ from $\{k : \mathrm{Re}(k) > 0\}$ to $\mathbb{C}$ is identically $0$, whereas under the standard convention $0^0 = 1$, the literal unfiltered right-hand side at $k = 0$ retains those $j = \ell(\pi)$ terms and differs from the left-hand side by $\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1}$ independently of $c$ (`Papers.arxiv_2210_03457.sum_distincts_pow_smallestPart_sub_unfiltered_zero_eq`).
- **Witnesses**:
  - `Papers.arxiv_2210_03457.d_on_agl_counterexample_at_zero` and `Papers.arxiv_2210_03457.ffw_exponent_zero_counterexample` at $n = 1, k = 0$: left-hand side $1$ vs. unfiltered right-hand side $0$.
  - `Papers.arxiv_2210_03457.d_on_agl_counterexample_five` ($n = 5, k = 0, c = 2$, $|\mathcal{D}(5)| = 3$: left-hand side $26$ vs. unfiltered right-hand side $27$) and `Papers.arxiv_2210_03457.ffw_exponent_zero_counterexample_five` ($n = 5, k = 0, c = 1$: $-1 \ne 0$).
- **Sharp formalized forms**:
  - Over the literal range $0 \le j \le \nu_d(\pi)$ under `0 < k.re` (`sum_distincts_smallestPart_cpow_mul_pow_eq`, `sum_distincts_smallestPart_cpow_eq`) and for positive natural exponents `0 < k` over any commutative ring (`sum_distincts_smallestPart_pow_mul_pow_eq`, `sum_distincts_smallestPart_pow_eq`).
  - Over all $k \in \mathbb{C}$ (the entire analytic continuation) by filtering the inner sum to positive bases $j < \ell(\pi)$ (`sum_distincts_smallestPart_cpow_mul_pow_eq_filter_lt`, `sum_distincts_smallestPart_cpow_eq_filter_lt`).
  - All downstream specializations ($k = 1$, $k = 2$, ) and Theorem  (`sum_distincts_Icc_cpow_mul_pow_eq`, where every summand satisfies $\ell(\pi) - j \ge 1$) hold unconditionally and are proved in full.
