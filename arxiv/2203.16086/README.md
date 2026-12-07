# Formalization of `arXiv:2203.16086`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Zikang Dong and Bin Wei**, *"A note on the large values of
$|\zeta^{(\ell)}(1+{\rm i}t)|$"* (`arXiv:2203.16086`).

## Formalization Notes

The notes below record statement and intermediate-step discrepancies in the compiled source
`main.tex` (Zikang Dong and Bin Wei, *"A note on the large values of
$|\zeta^{(\ell)}(1+{\rm i}t)|$"*, `arXiv:2203.16086`). All headline claims of the paper (Lemma
`\ref{lm523}`, Proposition `\ref{prop531}`, Lemma `\ref{lm521}`, `\eqref{rateM2M1}`, and Theorem
`\ref{th511}`, together with the $\ell = 0$ specialization) hold as stated and are proved
unconditionally under standard Lean axioms in `Papers/arxiv_2203_16086/`. Four intermediate
equations and proof steps require minor corrections under the paper's standing assumptions; each
has a compiling counterexample and adjusted formulation in `Papers/arxiv_2203_16086/`.

### 1. Omission of $\mathcal{M}_0 = \{1\}$ from the bucket partition (`main.tex:241–244`, `302–304`)

- **Compiled statement**: Lines 241–244 state
  $\mathcal{M} = \bigsqcup_{j=1}^J (\mathcal{M}_j \setminus \mathcal{M}_{j-1})$, and lines 302–304
  rewrite $\mathcal{S}(x; \ell)$ as
  $$\sum_{m \in \mathcal{M}} \sum_{k \mid m} \frac{(\log k)^\ell}{k}
    = \sum_{i=1}^J \sum_{k \in \mathcal{M}_j \setminus \mathcal{M}_{j-1}} \frac{(\log k)^\ell}{k}
      \sum_{\substack{m \in \mathcal{M} \\ k \mid m}} 1$$
  (also with summation index typo $i = 1$ in place of $j = 1$).
- **Note**: For all $x \ge 1$, $b \ge 1$, and $J \ge 1$, we have $\mathcal{M}_0 = \{1\} \subseteq
  \mathcal{M}_1 \subseteq \dots \subseteq \mathcal{M}_J = \mathcal{M}$, so $1 \in \mathcal{M}$
  does not belong to $\bigsqcup_{j=1}^J (\mathcal{M}_j \setminus \mathcal{M}_{j-1})$. For
  $\ell \ge 1$, $(\log 1)^\ell = 0$ causes the missing $k = 1$ term to vanish, whereas at
  $\ell = 0$ (included in Proposition `\ref{prop531}`), $(\log 1)^0 / 1 = 1$ gives a strictly
  missing contribution of $|\mathcal{M}| \ge 1$ on the right-hand side.
- **Counterexample and formalization**: `one_mem_resonatorSet_notMem_bucket_biUnion` and
  `resonatorWeightedSum_zero_ne_bucket_sdiff_sum` in
  `Papers/arxiv_2203_16086/SourceErrata.lean` establish the missing element and $\ell = 0$
  inequality for all $x \ge 1, b \in \mathbb{N}, J \ge 1$. The exact disjoint partition
  $\mathcal{M} = \mathcal{M}_0 \sqcup \bigsqcup_{j=1}^J (\mathcal{M}_j \setminus
  \mathcal{M}_{j-1})$ (`resonatorSet_eq_zero_union_biUnion_bucket_sdiff`) and exact sum identity
  (`resonatorWeightedSum_eq_zero_term_add_bucket_sdiff_sum`) yield the lower bound `≤` used in
  `Papers/arxiv_2203_16086/ResonatorSums.lean`.

### 2. Complement factor set written as $\mathcal{M} \setminus \mathcal{M}_i$ (`main.tex:313–328`)

- **Compiled statement**: Lines 313–318 decompose $m \in \mathcal{M}$ as $m = m_1 m_2$ with
  $m_1 \in \mathcal{M}_i$ and $m_2 \in \mathcal{M} \setminus \mathcal{M}_i$, and line 327 writes
  $$\sum_{m_2 \in \mathcal{M} \setminus \mathcal{M}_i} 1 = \prod_{x^{i/J} < p \le x} b.$$
- **Note**: As a set difference, $\mathcal{M} \setminus \mathcal{M}_i$ contains all
  divisors of $\mathcal{P}$ having at least one prime factor $> x^{i/J}$ (including mixed products
  divisible by primes $\le x^{i/J}$), so $|\mathcal{M} \setminus \mathcal{M}_i| = b^{\pi(x)} -
  b^{\pi(x^{i/J})}$, which disagrees with $\prod_{x^{i/J} < p \le x} b = b^{\pi(x) - \pi(x^{i/J})}$
  whenever $b \ge 2$ and $x \ge 2$.
- **Counterexample and formalization**: `resonatorSet_sdiff_bucket_card_ne_prod` in
  `Papers/arxiv_2203_16086/SourceErrata.lean` verifies at $x = 6 \ge 3$, $b = 2 \ge 1$,
  $J = 2 \ge 1$, $i = 1 \le J$ that $|\mathcal{M} \setminus \mathcal{M}_1| = 6$ whereas
  $\prod_{\sqrt{6} < p \le 6} 2 = 4$. The exact factorization over divisors of
  $P_B = \prod_{p \in \mathcal{P}(x) \setminus A} p^{b-1}$ is proved for arbitrary subsets
  $A \subseteq \mathcal{P}(x)$ in `sum_divisors_mul_card_eq_card_mul_prod`
  (`Papers/arxiv_2203_16086/ResonatorMertens.lean`).

### 3. Placement of $i / J$ in Equation `\eqref{Mi}` (`main.tex:335–338`)

- **Compiled statement**: For all $0 \le i \le J$ (lines 313, 335–338),
  $$\sum_{k \in \mathcal{M}_i} \frac{1}{k} \sum_{\substack{m \in \mathcal{M} \\ k \mid m}} 1
    = \frac{i}{J} |\mathcal{M}| \left\{ 1 + O\left(\frac{\log_2 x}{b} + \frac{J}{\log x}\right)
      \right\} e^\gamma \log x.$$
- **Note**: Because the factor $i / J$ multiplies the entire bracket $\{1 + O(\dots)\}$, at
  $i = 0$ the right-hand side vanishes identically while the left-hand side equals $|\mathcal{M}| \ge 1$.
  In addition, Lemma `\ref{lm523}` (`x ≥ 3`) cannot be invoked directly at $x^{i/J}$ when
  $x^{i/J} < 3$.
- **Counterexample and formalization**: `not_bucket_sum_eq_mul_div_at_zero` in
  `Papers/arxiv_2203_16086/SourceErrata.lean` verifies the $i = 0$ contradiction at $x = 3$,
  $b = 1$, $J = 1$ for every implied error value. Moving $i / J$ onto the main term only and
  bounding the $x^{i/J} < 3$ product directly by $3$ yields the uniform estimate
  `abs_bucket_sum_div_card_sub_le` in `Papers/arxiv_2203_16086/ResonatorSums.lean`, valid for all
  $0 \le i \le J$, $x \ge 3$, $b \ge 1$, $J \ge 1$.

### 4. Riemann-sum step for large $\ell$ (`main.tex:347–362`, `442`)

- **Compiled statement**: Inserting $\frac{1}{J} \sum_{j=1}^J \left(\frac{j-1}{J}\right)^\ell =
  \frac{1}{\ell + 1} + O\left(\frac{1}{J}\right)$ into the bucket lower bound on lines 347–350 is
  used on lines 352–362 to deduce Proposition `\ref{prop531}` uniformly for all $\ell \ge 0$, and
  line 442 invokes Proposition `\ref{prop531}` with $J = \lfloor \frac{1}{2} \log_3 T \rfloor$ for
  all $\ell \le (\log T) / (\log_2 T)$.
- **Note**: Factoring out $\frac{1}{\ell + 1}$ from $\frac{1}{\ell + 1} + O\left(\frac{1}{J}\right)$
  yields $1 + O\left(\frac{\ell + 1}{J}\right)$ rather than $1 + O\left(\frac{1}{J}\right)$. For
  $\ell \gg J \log(\ell + 1)$ (including $J = \lfloor \frac{1}{2} \log_3 T \rfloor$ and
  $\ell = \lfloor \log T / \log_2 T \rfloor$ at line 442), the bucket Riemann sum satisfies
  $\frac{1}{J} \sum_{j=1}^J \left(\frac{j-1}{J}\right)^\ell \le (1 - 1/J)^\ell = o(1 / (\ell + 1))$,
  so the bucket decomposition alone cannot yield the $\frac{e^\gamma}{\ell + 1}$ leading constant.
- **Counterexample and formalization**: `not_exists_riemann_pow_sum_relative_lower` and
  `bucket_riemann_pow_sum_eventually_lt_at_param` in `Papers/arxiv_2203_16086/SourceErrata.lean`
  prove the failure of the uniform relative-error bound and its $o(1 / (\ell + 1))$ decay at
  line 442. Proposition `\ref{prop531}` (`resonatorWeightedSum_div_card_ge`) and Theorem `\ref{th511}`
  (`zetaDerivMax_ge_asymp`) nevertheless remain true as stated by replacing the bucket lower bound
  for large $\ell$ ($\ell \ge 16$ in `ResonatorSums.lean`, $\ell \ge 30$ in `LargeValues.lean`) with
  the squarefree $4$-element prime-powerset lower bound
  `exists_resonatorWeightedSum_div_card_ge_of_powerset` over primes in $(x^{1/2}, x]$.

## Source & Attribution

- **Title**: *A note on the large values of $|\zeta^{(\ell)}(1+{\rm i}t)|$*
- **Author(s)**: Zikang Dong, Bin Wei
- **Copyright**: Copyright © 2022 Zikang Dong, Bin Wei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.16086 (`arXiv:2203.16086v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Every compiled definition, lemma, proposition, theorem, and corollary in
  `main.tex` is formalized in `namespace Papers.arxiv_2203_16086`.
  All main theorem statements hold as written; four intermediate equations and proof steps in
  `main.tex` have minor discrepancies repaired in Lean and documented with counterexamples in
  `## Formalization Notes`. Historical literature comparisons cited in prose (such as
  Yang's earlier bound and Dong--Wei's `[\sqrt{T}, T]` result mentioned in the introductory remark)
  are not re-formalized as separate theorems beyond the paper's stated `\ell = 0` specialization of
  Theorem `\ref{th511}`.

## Module Map

| Module | Source items | Main Lean declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2203_16086/ResonatorMertens.lean` | `\eqref{PM}`, `\eqref{Mj}`, Lemma `\ref{lm523}` | `resonatorPrimes`, `resonatorModulus`, `resonatorSet`, `resonatorBucket`, `resonatorWeightedSum`, `resonatorSet_card`, `sum_divisors_mul_card_eq_card_mul_prod`, `prod_prime_weighted_recip_asymp` |
| `Papers/arxiv_2203_16086/ResonatorSums.lean` | `\eqref{Mi}`, Proposition `\ref{prop531}` | `abs_bucket_sum_div_card_sub_le`, `exists_resonatorWeightedSum_div_card_ge_of_powerset`, `resonatorWeightedSum_div_card_ge` |
| `Papers/arxiv_2203_16086/ResonanceMoments.lean` | $Z^{(\ell)}(T)$, $\phi$, `\eqref{z^(l)}`, `\eqref{qe531}`–`\eqref{qe533}` | `zetaDerivMax`, `resonanceWeight`, `resonanceWeightFourier`, `resonatorParamX`, `resonatorParamB`, `resonatorPoly`, `resonatorMomentOne`, `resonatorMomentTwo`, `dirichletPolyMoment`, `norm_resonatorMomentTwo_div_resonatorMomentOne_le_zetaDerivMax`, `resonatorModulus_le_sqrt`, `resonatorSet_card_le_rpow`, `norm_resonanceWeightFourier_mul_log_div_le`, `abs_resonatorMomentOne_sub_le`, `norm_dirichletPolyMoment_sub_diagonal_le`, `norm_resonatorMomentTwo_sub_dirichletPolyMoment_le` |
| `Papers/arxiv_2203_16086/ZetaDerivativeApprox.lean` | Lemma `\ref{lm521}` | `zetaDirichletApprox`, `norm_neg_one_pow_mul_iteratedDeriv_riemannZeta_sub_sum_le_of_le_half`, `iteratedDeriv_riemannZeta_one_add_I_mul_asymp` |
| `Papers/arxiv_2203_16086/LargeValues.lean` | `\eqref{rateM2M1}`, Theorem `\ref{th511}`, Remark ($\ell = 0$) | `zetaDerivMax_ge_resonatorWeightedSum_div_card_sub`, `zetaDerivMax_ge_asymp`, `forall_eps_eventually_zetaDerivMax_ge`, `zetaDerivMax_zero_ge_asymp` |
| `Papers/arxiv_2203_16086/SourceErrata.lean` | Compiled intermediate discrepancies | `one_mem_resonatorSet_notMem_bucket_biUnion`, `resonatorSet_eq_zero_union_biUnion_bucket_sdiff`, `resonatorWeightedSum_zero_ne_bucket_sdiff_sum`, `resonatorSet_sdiff_bucket_card_ne_prod`, `not_bucket_sum_eq_mul_div_at_zero`, `not_exists_riemann_pow_sum_relative_lower`, `bucket_riemann_pow_sum_eventually_lt_at_param` |
