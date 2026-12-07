# On the Improvements of Hardy and Copson Inequalities

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Bikram Das and Atanu Manna, *On the improvements of Hardy and Copson
inequalities* (`arXiv:2209.02612v2`, submitted 2022-09-06, updated 2022-09-24; *Revista de la Real
Academia de Ciencias Exactas, Físicas y Naturales. Serie A. Matemáticas*, **117**(2), Article 92,
DOI `10.1007/s13398-023-01426-6`) from the staged source `main.tex`.

## Formalization Notes

The notes below record mathematical statement and proof-step discrepancies found while formalizing
Bikram Das and Atanu Manna, *On the improvements of Hardy and Copson inequalities*
(`arXiv:2209.02612v2`, submitted 2022-09-06, updated 2022-09-24; staged source `main.tex`).
All line citations refer strictly to active compiled text before `\end{document}` in
`main.tex`.

### 1. Statement-Level Notes

#### 1.1 Proposition 4.1 (`main.tex`, ll. 586–599) — Unconditioned non-absolute type claim

- **Compiled statement**: Proposition 4.1 asserts without any condition on the positive weights
  $\{\gamma_n\}$ and $\{q_n\}$ that $(\Gamma_p, \|\cdot\|_{\Gamma_p})$ is a Banach sequence space
  of non-absolute type (and line 586 writes "$|x| = \{|a_n|\}_{n \ge 1}$ doesn't belong to
  $\Gamma_p$ whenever $x \in \Gamma_p$", whereas $0 \in \Gamma_p$ satisfies $|0| \in \Gamma_p$).
- **Note**: Even under the intended existential reading ($\exists x \in \Gamma_p$ with
  $|x| \notin \Gamma_p$), $\Gamma_p$ can be of absolute type for admissible positive weights. In
  fact, for $1 \le p < \infty$, $\Gamma_p$ is of absolute type if and only if the lower-triangular
  ratio matrix $R_{nk} = (\gamma_n / \gamma_k)^{1/p}$ ($k \le n$) defines a bounded operator on
  $\ell^p$. Taking $\gamma_n = 2^{-(n+1)}$ (`SequenceSpace.twoPowGamma`) and $q_n = 1$ (or any
  positive $q_n$) satisfies all standing assumptions ($\gamma_n > 0$, $q_n > 0$, $1 < p < \infty$),
  yet every $x \in \Gamma_p$ also satisfies $|x| \in \Gamma_p$.
- **Lean counterexample**: `Papers.arxiv_2209_02612.erratum_prop_4_1_twoPow_absolute` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2209_02612/ErrataCounterexamples.lean) and
  `Papers.arxiv_2209_02612.twoPow_gammaSpace_absolute` in [`GammaSpaces.lean`](Papers/arxiv_2209_02612/GammaSpaces.lean).
- **Formalized statement**: `Papers.arxiv_2209_02612.gammaSpace_isAbsolute_iff_ratio`
  characterizes absolute type via `(R ∈ (ℓ^p, ℓ^p))`, while
  `Papers.arxiv_2209_02612.cesaroSpace_non_absolute`,
  `Papers.arxiv_2209_02612.fkpSpace_non_absolute`, and
  `Papers.arxiv_2209_02612.copsonSpace_non_absolute` establish non-absolute type for $X_p$,
  $W_p$, and the Copson space ([`GammaSpaces.lean`](Papers/arxiv_2209_02612/GammaSpaces.lean)).

#### 1.2 Proposition 4.3 (`main.tex`, l. 629) — Inverted Hilbert-space phrasing

- **Compiled statement**: Proposition 4.3 reads *"The space $(\Gamma_p, \|\cdot\|_{\Gamma_p})$ is
  not a Hilbert space except when $p \neq 2$."*
- **Note**: Literally read, *"except when $p \neq 2$"* states the opposite of the intended
  condition *"except when $p = 2$"* (which is what the proof in lines 631–633 establishes).
- **Lean counterexample**: `Papers.arxiv_2209_02612.erratum_prop_4_3_two_is_hilbert` exhibits a
  canonical Hilbert structure on $\Gamma_2$ ($\gamma_n = q_n = 1$), while
  `Papers.arxiv_2209_02612.erratum_prop_4_3_three_not_hilbert` proves that no norm-compatible
  inner product exists on $\Gamma_3$ ($3 \neq 2$) because the parallelogram law fails
  ([`ErrataCounterexamples.lean`](Papers/arxiv_2209_02612/ErrataCounterexamples.lean)).
- **Formalized statement**: `Papers.arxiv_2209_02612.gammaSpace_two_hilbert` and
  `Papers.arxiv_2209_02612.gammaSpace_ne_two_not_hilbert` ([`GammaSpaces.lean`](Papers/arxiv_2209_02612/GammaSpaces.lean)).

#### 1.3 Theorem 4.1 and Eq. (4.4) (`main.tex`, ll. 645–666) — Omitted `1 / q_k` weights

- **Compiled statement**: Theorem 4.1 characterizes the $\beta$-dual (associate space) of $\Gamma_p$
  by
  $$\sup_{n \ge 1} \Bigl\{\sum_{k=1}^{n-1} |\gamma_k^{-1/p}(b_k - b_{k+1})|^q + |\gamma_n^{-1/p} b_n|^q\Bigr\}^{1/q} < \infty,$$
  and the Abel-summation matrix $H$ in Eq. (4.4) (ll. 652–660) uses $b_k - b_{k+1}$ and $b_n$
  without dividing by $q_k$ and $q_{k+1}$ (additionally, line 663 writes $\lim_{k \to \infty} h_{nk}$
  instead of column convergence $\lim_{n \to \infty} h_{nk}$).
- **Note**: When $q_k \neq 1$, $\sum_{k=1}^n a_k b_k$ requires writing
  $a_k b_k = (q_k a_k)(b_k / q_k)$, yielding the entries
  $\gamma_k^{-1/p}(b_k / q_k - b_{k+1} / q_{k+1})$ ($k < n$) and $\gamma_n^{-1/p} (b_n / q_n)$
  ($k = n$). Without the $1 / q_k$ weights, both Eq. (4.4) and both directions of Theorem 4.1
  fail for admissible positive weights $q_k > 0$:
  - For $p = 2$, $\gamma_n = 1$, $q_k = 2^{-k}$, and $b = (1, 1, \dots)$, the unweighted supremum
    equals $1 < \infty$, yet $a_k = \frac{1}{2}$ ($k = 0$), $-\frac{1}{2}$ ($k \ge 1$) lies in
    $\Gamma_2$ while $\sum a_k b_k$ diverges ($b \notin \Gamma_2^\beta$).
  - For $p = 2$, $\gamma_n = 1$, $q_k = k + 1$, and $b_k = k + 1$, $b \in \Gamma_2^\beta$ (since
    $b_k / q_k = 1$), yet the unweighted supremum diverges ($\ge (n + 1)^2 \to \infty$).
- **Lean counterexamples**: `Papers.arxiv_2209_02612.erratum_thm_4_5_abel_counterexample`,
  `Papers.arxiv_2209_02612.erratum_thm_4_5_abel_memGamma_counterexample`,
  `Papers.arxiv_2209_02612.erratum_thm_4_5_forward_counterexample`, and
  `Papers.arxiv_2209_02612.erratum_thm_4_5_converse_counterexample` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2209_02612/ErrataCounterexamples.lean) (and
  `Papers.arxiv_2209_02612.betaDual_unrepaired_counterexample` in
  [`GammaSpaces.lean`](Papers/arxiv_2209_02612/GammaSpaces.lean)).
- **Formalized statement**: `Papers.arxiv_2209_02612.gammaSpace_abel_summation` and
  `Papers.arxiv_2209_02612.gammaSpace_betaDual_iff` ([`GammaSpaces.lean`](Papers/arxiv_2209_02612/GammaSpaces.lean)).

### 2. Proof-Step Discrepancies (Theorems Remain Valid)

#### 2.1 Theorem 2.5 (`main.tex`, ll. 389–413) and Section 3 optimality (`main.tex`, ll. 542–557)

- **Note**: In the optimality proof of Theorem 2.5, the cutoff sequence
  $\gamma_n^N = (2 \log N - \sqrt{\lambda_n} \log n) / \log N$ ($N \le n \le N^2$) takes
  negative values whenever $\lambda_{N^2} > 1$ (even for constant $\lambda_n = 2$), introduces
  endpoint jumps at $n = N$ and $n = N^2 + 1$, and line 404 asserts an inequality in the reversed
  direction when $\lambda_{n-1} < \lambda_n$ (e.g., $\lambda_n = n^2$ at $n = 3$). The analogous
  modified cutoff in Section 3 (ll. 542–557) has the same endpoint jumps and reverses monotonicity
  of $(2n / (n + 1))^{1/4}$ at line 556.
- **Lean witnesses**: `Papers.arxiv_2209_02612.erratum_thm_2_7_proof_cutoff_negative`,
  `Papers.arxiv_2209_02612.erratum_thm_2_7_proof_step_reversed`, and
  `Papers.arxiv_2209_02612.erratum_sec_3_proof_step_reversed` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2209_02612/ErrataCounterexamples.lean).
- **Resolution**: Both optimality statements hold as claimed using the unweighted logarithmic
  cutoff $\gamma_n^N = (2 \log N - \log n) / \log N$ (`Papers.arxiv_2209_02612.weighted_hardy_power_optimal`
  in [`WeightedHardy.lean`](Papers/arxiv_2209_02612/WeightedHardy.lean) and `Papers.arxiv_2209_02612.copson_three_halves_optimal` in
  [`CopsonImprovement.lean`](Papers/arxiv_2209_02612/CopsonImprovement.lean)).

#### 2.2 Proposition 4.4(b) proof (`main.tex`, l. 642)

- **Note**: The strict-inclusion witness sets $q = \{\gamma_1^{-1/p}, \frac{1}{2}\gamma_1^{-1/p}, 0, \dots\}$,
  which violates the standing positivity condition $q_n > 0$ (and causes $\|\cdot\|_{\Gamma_p}$ to
  vanish on nonzero vectors supported beyond index $2$), while the norm bound in the inclusion proof
  omits the constant factor $M^p$.
- **Lean witness**: `Papers.arxiv_2209_02612.erratum_prop_4_4_b_proof_q_zero` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2209_02612/ErrataCounterexamples.lean).
- **Resolution**: The strict inclusion $\ell_\infty \subsetneq \Gamma_p$ holds for all strictly
  positive weights satisfying $\{Q_n \gamma_n^{1/p}\} \in \ell_p$
  (`Papers.arxiv_2209_02612.prop_4_4_b_linfty_ssubset` in [`GammaSpaces.lean`](Papers/arxiv_2209_02612/GammaSpaces.lean)).

#### 2.3 Theorem 4.2(ii) proof (`main.tex`, ll. 682–685)

- **Note**: The dense subset $S$ takes $\mu_k \in \mathbb{Q}$ (requiring $\mathbb{Q}[i]$
  over $\mathbb{C}$), line 684 prints $\sum_{k=1}^n q_k a_k$ instead of $\sum_{k=1}^n q_k \mu_k$
  in the $(n + 1)$-th coordinate of $x - \mu$, and line 685 writes
  $\sum_{k=1}^n \gamma_k q_k |a_k - \mu_k|^p$ instead of the partial-sum norm
  $\sum_{k=1}^n \gamma_k |\sum_{i=1}^k q_i (a_i - \mu_i)|^p$.
- **Lean witness**: `Papers.arxiv_2209_02612.erratum_thm_4_6_ii_proof_norm` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2209_02612/ErrataCounterexamples.lean).
- **Resolution**: Separability holds in full generality over $\mathbb{R}$ and $\mathbb{C}$ for
  $1 \le p < \infty$ (`Papers.arxiv_2209_02612.gammaSpace_separable_space` in [`GammaSpaces.lean`](Papers/arxiv_2209_02612/GammaSpaces.lean)).

### 3. Routine Standing Conventions

- Strict inequalities Eq. (2.5), Corollary 2.4, Theorem 2.5, and Eq. (3.3) hold for nonzero
  sequences (`A ≠ 0`); positivity of $\lambda_n$ is stated explicitly in Remarks 2.1–2.2, and
  Corollary 2.3 uses the $g_0 = 0$ convention at $n = 1$
  (`Papers.arxiv_2209_02612.guptaWeight α β 1 = 1 + 2^α - 2^{α + β}`).
- In Eq. (3.2) (`main.tex`, ll. 459–460), the residual sum writes the $n = 1$ summand with
  $(n / (n - 1))^{1/4}$; since $A_0 = 0$ and $1 - n \tau_n / \sqrt{n} = 0$ at $n = 1$, that term
  vanishes identically and the residual sum starts at $n = 2$ (as in Eq. (3.4), l. 538).
- For Theorem 3.1 (Eq. (3.1)) on general (non-finitely-supported) sequences `{a_n}` with
  $1 < c \le 2$, the infinite-series inequality assumes summability of the right-hand weighted
  gradient energy; although $V_n = \mathrm{copsonWeight}\; c\; n$ becomes negative for large $n$
  when $1 < c < 5/4$, uniform domination $|V_n| \le 2 n / S_n^c$
  (`Papers.arxiv_2209_02612.abs_copsonWeight_le_linear_weight`) and Copson's inequality ensure
  absolute summability of $\sum V_n |A_n|^2$
  (`Papers.arxiv_2209_02612.copson_improved_tsum` in [`CopsonImprovement.lean`](Papers/arxiv_2209_02612/CopsonImprovement.lean)).

## Source & Attribution

- **Title**: *On the improvements of Hardy and Copson inequalities*
- **Author(s)**: Bikram Das, Atanu Manna
- **Copyright**: Copyright © 2022 Bikram Das, Atanu Manna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.02612 (`arXiv:2209.02612v2`, submitted 2022-09-06, updated 2022-09-24); DOI: https://doi.org/10.1007/s13398-023-01426-6; *Revista de la Real Academia de Ciencias Exactas, Físicas y Naturales. Serie A. Matemáticas*, **117**(2), Article 92
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, identities, inequalities, optimality proofs, sequence-space theorems,
and formalization notes counterexamples are proved in Lean under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

The formalization covers:
- **Section 1 Copson prerequisites**: Eq. (1.3) and Eq. (1.10).
- **Section 2 (Generalized Improved Discrete Hardy's Inequality)**: Theorem 2.1,
  Corollaries 2.2, 2.3, and 2.4, Remarks 2.1 and 2.2, and Theorem 2.5.
- **Section 3 (Improvement of Copson's Inequality)**: Theorem 3.1 (Eq. (3.1), Eq. (3.2),
  proved both on `C_c(ℕ₀)` and on general sequences with finite weighted gradient energy),
  Lemmas 3.1–3.4, strict improvement Eq. (3.3), and optimality of $V_n(3/2)$ (Eq. (3.4)).
- **Section 4 (Fundamental Structure of Sequence Space $\Gamma_p$)**: FKP inequality Eq. (4.1),
  the spaces $\Gamma_p$, $X_p$, $W_p$, and the Copson space, Propositions 4.1–4.4, Theorem 4.1
  ($\beta$-duality, Eq. (4.4)), and Theorem 4.2 (Schauder basis expansion and separability).

Three compiled-source statement discrepancies (Propositions 4.1 and 4.3, and Theorem 4.1 /
Eq. (4.4)) and four proof-step discrepancies (Theorem 2.5, Section 3 optimality,
Proposition 4.4(b), and Theorem 4.2(ii)) are documented in `## Formalization Notes` with compiling
Lean counterexamples on canonical carriers and amended statements.

## Module Structure and Source Mapping

| Source Location | Paper Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 1, Eq. (1.3) | Copson weighted inequality (`1 < c ≤ p`) | [`CopsonImprovement.lean`](Papers/arxiv_2209_02612/CopsonImprovement.lean) | `Papers.arxiv_2209_02612.copson_inequality_series` |
| Sec. 1, Eq. (1.10) | Linear-weight Copson inequality (`1 < c ≤ 2`) | [`CopsonImprovement.lean`](Papers/arxiv_2209_02612/CopsonImprovement.lean) | `Papers.arxiv_2209_02612.copson_linear_weight_series` |
| Sec. 2, Thm. 2.1 | Generalized weighted Hardy identity, inequality, optimality | [`WeightedHardy.lean`](Papers/arxiv_2209_02612/WeightedHardy.lean) | `Papers.arxiv_2209_02612.weighted_hardy_remainder_identity_finset`, `Papers.arxiv_2209_02612.weighted_hardy_remainder_identity_finsupp`, `Papers.arxiv_2209_02612.weighted_hardy_inequality_finsupp`, `Papers.arxiv_2209_02612.weighted_hardy_optimal` |
| Sec. 2, Cor. 2.2 | Unweighted Krejčířík et al. specialization (`λ_n = 1`) | [`WeightedHardy.lean`](Papers/arxiv_2209_02612/WeightedHardy.lean) | `Papers.arxiv_2209_02612.krejcirikWeight`, `Papers.arxiv_2209_02612.krejcirik_hardy_inequality_finsupp`, `Papers.arxiv_2209_02612.krejcirik_hardy_optimal` |
| Sec. 2, Cor. 2.3 | Power-weight Gupta specialization (`λ_n = n^{-α}, g_n = n^β`) | [`WeightedHardy.lean`](Papers/arxiv_2209_02612/WeightedHardy.lean) | `Papers.arxiv_2209_02612.guptaWeight`, `Papers.arxiv_2209_02612.gupta_hardy_inequality_finsupp` |
| Sec. 2, Rem. 2.1, Eq. (2.5) | Power-weight strict lower bound (`0 < β < 1`) | [`WeightedHardy.lean`](Papers/arxiv_2209_02612/WeightedHardy.lean) | `Papers.arxiv_2209_02612.weighted_hardy_power_pointwise_gt`, `Papers.arxiv_2209_02612.weighted_hardy_power_strict_chain` |
| Sec. 2, Rem. 2.2 | Square-root potential formula and `1/(8n^2)` bound | [`WeightedHardy.lean`](Papers/arxiv_2209_02612/WeightedHardy.lean) | `Papers.arxiv_2209_02612.weighted_hardy_half_weight_eq`, `Papers.arxiv_2209_02612.weighted_hardy_half_pointwise_gt` |
| Sec. 2, Cor. 2.4 | Keller–Pinchover–Pogorzelski inequality | [`WeightedHardy.lean`](Papers/arxiv_2209_02612/WeightedHardy.lean) | `Papers.arxiv_2209_02612.kppWeight`, `Papers.arxiv_2209_02612.kppWeight_eq_fkpHardyWeight`, `Papers.arxiv_2209_02612.kpp_hardy_strict_chain` |
| Sec. 2, Thm. 2.5 | Power-weight strict inequality and optimality (`0 < β ≤ 1/2`) | [`WeightedHardy.lean`](Papers/arxiv_2209_02612/WeightedHardy.lean) | `Papers.arxiv_2209_02612.weighted_hardy_power_strict_ineq`, `Papers.arxiv_2209_02612.weighted_hardy_power_optimal`, `Papers.arxiv_2209_02612.weighted_hardy_witness_linear` |
| Sec. 3, Thm. 3.1 (Eq. (3.1)) | Improved Copson remainder identity, domination, series bound | [`CopsonImprovement.lean`](Papers/arxiv_2209_02612/CopsonImprovement.lean) | `Papers.arxiv_2209_02612.copson_improved_remainder_identity`, `Papers.arxiv_2209_02612.copson_improved_finset`, `Papers.arxiv_2209_02612.copson_improved_finsupp`, `Papers.arxiv_2209_02612.abs_copsonWeight_le_linear_weight`, `Papers.arxiv_2209_02612.summable_copsonWeight_of_summable_energy`, `Papers.arxiv_2209_02612.copson_improved_tsum` |
| Sec. 3, Lem. 3.1 | Strict decrease of `S_n^{2-c}/n` (`3/2 ≤ c`) | [`CopsonImprovement.lean`](Papers/arxiv_2209_02612/CopsonImprovement.lean) | `Papers.arxiv_2209_02612.copson_ratio_strictAnti` |
| Sec. 3, Lem. 3.2 | Lower bound on `V_n` (`3/2 ≤ c`) | [`CopsonImprovement.lean`](Papers/arxiv_2209_02612/CopsonImprovement.lean) | `Papers.arxiv_2209_02612.copson_weight_gt_of_ge_three_halves` |
| Sec. 3, Lem. 3.3 | Lower bound on `(S_n^{2-c}/n + S_{n+1}^{2-c}/(n+1))/(8n^2)` (`1 < c ≤ 3/2`) | [`CopsonImprovement.lean`](Papers/arxiv_2209_02612/CopsonImprovement.lean) | `Papers.arxiv_2209_02612.copson_lower_bound_le_three_halves` |
| Sec. 3, Lem. 3.4, Eq. (3.3), Opt. | Critical exponent `c = 3/2` improvement & optimality | [`CopsonImprovement.lean`](Papers/arxiv_2209_02612/CopsonImprovement.lean) | `Papers.arxiv_2209_02612.copson_weight_gt_three_halves`, `Papers.arxiv_2209_02612.copson_improved_three_halves_finsupp`, `Papers.arxiv_2209_02612.copson_improved_three_halves_tsum`, `Papers.arxiv_2209_02612.copson_three_halves_optimal`, `Papers.arxiv_2209_02612.copson_improved_witness_unit` |
| Sec. 4, Eq. (4.1) & `CopsonSpace` | FKP `p`-Hardy inequality, `CopsonSpace`, `C^N` and weighted means | [`GammaSpaces.lean`](Papers/arxiv_2209_02612/GammaSpaces.lean) | `Papers.arxiv_2209_02612.fkp_hardy_strict_ineq`, `Papers.arxiv_2209_02612.fkp_hardy_summable_ineq`, `Papers.arxiv_2209_02612.CopsonSpace`, `Papers.arxiv_2209_02612.not_abs_copsonSpace`, `Papers.arxiv_2209_02612.cesaroShift_isTriangleMatrix`, `Papers.arxiv_2209_02612.weightedMean_isTriangleMatrix` |
| Sec. 4, Prop. 4.1 | Banach BK-completeness and absolute/non-absolute type | [`GammaSpaces.lean`](Papers/arxiv_2209_02612/GammaSpaces.lean) | `Papers.arxiv_2209_02612.gammaSpace_complete`, `Papers.arxiv_2209_02612.gammaSpace_isBKSpace`, `Papers.arxiv_2209_02612.cesaroSpace_non_absolute`, `Papers.arxiv_2209_02612.fkpSpace_non_absolute`, `Papers.arxiv_2209_02612.copsonSpace_non_absolute`, `Papers.arxiv_2209_02612.gammaSpace_isAbsolute_iff_ratio`, `Papers.arxiv_2209_02612.twoPow_gammaSpace_absolute` |
| Sec. 4, Prop. 4.2 | Matrix `G`, inverse `G⁻¹`, isometric isomorphism `Γ_p ≃ₗᵢ ℓ^p` | [`GammaSpaces.lean`](Papers/arxiv_2209_02612/GammaSpaces.lean) | `Papers.arxiv_2209_02612.gammaSpace_linear_isometry_lp`, `Papers.arxiv_2209_02612.gammaSpace_matrixTransform_inv`, `Papers.arxiv_2209_02612.norm_gammaSpaceEquivLp` |
| Sec. 4, Prop. 4.3 | Hilbert structure iff `p = 2` (repaired) | [`GammaSpaces.lean`](Papers/arxiv_2209_02612/GammaSpaces.lean) | `Papers.arxiv_2209_02612.gammaSpace_two_hilbert`, `Papers.arxiv_2209_02612.gammaSpace_ne_two_not_hilbert` |
| Sec. 4, Prop. 4.4 | Strict inclusions `ℓ^p ⊊ W_p ⊆ X_p` and `ℓ_∞ ⊊ Γ_p` | [`GammaSpaces.lean`](Papers/arxiv_2209_02612/GammaSpaces.lean) | `Papers.arxiv_2209_02612.prop_4_4_a_inclusions`, `Papers.arxiv_2209_02612.prop_4_4_b_linfty_ssubset` |
| Sec. 4, Thm. 4.1, Eq. (4.4) | Associate space (`β`-dual) of `Γ_p` (repaired with `1/q_k`) | [`GammaSpaces.lean`](Papers/arxiv_2209_02612/GammaSpaces.lean) | `Papers.arxiv_2209_02612.gammaSpace_abel_summation`, `Papers.arxiv_2209_02612.gammaSpace_betaDual_iff` |
| Sec. 4, Thm. 4.2 | Normalized Schauder basis `(u_n)` and separability | [`GammaSpaces.lean`](Papers/arxiv_2209_02612/GammaSpaces.lean) | `Papers.arxiv_2209_02612.gammaSpace_basis_norm_one`, `Papers.arxiv_2209_02612.gammaSpace_basis_seq`, `Papers.arxiv_2209_02612.gammaSpace_basis_hasSum`, `Papers.arxiv_2209_02612.gammaSpace_basis_tendsto`, `Papers.arxiv_2209_02612.gammaSpace_separable_space`, `Papers.arxiv_2209_02612.gammaSpace_witness_cesaro` |
| Secs. 2–4 discrepancies | Counterexamples for formalization notes | [`ErrataCounterexamples.lean`](Papers/arxiv_2209_02612/ErrataCounterexamples.lean) | `Papers.arxiv_2209_02612.erratum_prop_4_1_twoPow_absolute`, `Papers.arxiv_2209_02612.erratum_prop_4_3_*`, `Papers.arxiv_2209_02612.erratum_thm_4_5_*`, `Papers.arxiv_2209_02612.erratum_*_proof_*` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2209_02612
lake exe module-system Papers.arxiv_2209_02612
```
