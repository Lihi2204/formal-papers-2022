# The Exact Probability Law for the Approximated Similarity from the Minhashing Method

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Soumaila Dembele and Gane Samb Lo, *"The exact probability law for the
approximated similarity from the Minhashing method"*, `arXiv:2209.10031v2`, written under
`namespace Papers.arxiv_2209_10031`.

## Formalization Notes

The notes below record verified mathematical statement discrepancies in the compiled source
`main.tex` (`arXiv:2209.10031v2`, staged `SOURCE_LICENSE.txt` dated
`2022-09-20`), together with the compiling Lean 4 counterexamples in [`Errata.lean`](Papers/arxiv_2209_10031/Errata.lean)
and the amended statements proved in [`ConditionalAndUrn.lean`](Papers/arxiv_2209_10031/ConditionalAndUrn.lean),
[`ProbabilisticLaw.lean`](Papers/arxiv_2209_10031/ProbabilisticLaw.lean), and [`GeneralAndMax.lean`](Papers/arxiv_2209_10031/GeneralAndMax.lean).

*(Note: Section 3.I L396–398 highlights that the Jaccard similarity between pairs of sets in a
collection of three or more sets acts as a conditional probability with varying conditioning sets,
so probabilistic union bounds do not directly establish the triangle inequality; the finite
witnesses `sec3I_jaccardDist_triangle_example` and
`sec3I_condProb_varying_conditioning_counterexample` in `Errata.lean` corroborate the authors'
remark alongside the positive Steinhaus metric triangle inequality `jaccardDist_triangle`.)*

---

### 1. Section 3.II — Urn Combinatorics & Moment Formula (Proposition 1, Eqs. (3.1)–(3.2), L417–454)

- **Source location**: `main.tex`, Section 3.II, Proposition 1, Eq. (3.1) at L417, Eq. (3.2) at
  L420–425, and proof lines L439–440, L450, L454.
- **Note**:
  1. Following the French binomial convention $C_N^K = \binom{N}{K}$, Eqs. (3.1) and (3.2) (L417,
     L424, L450) write $C_m^n$ and $C_k^n$ in the denominators instead of $C_n^m = \binom{n}{m}$
     and $C_n^k = \binom{n}{k}$, L440 writes $C_m^k$ instead of $C_n^m$ (after choosing $j$ from
     $k$ and $m - j$ from $n - k$), and L454 writes symmetry of $k$ and $n$ instead of $k$ and
     $m$.
  2. Line L420 introduces Eq. (3.2) as the $p$-th moment for all $p \le 1$, whereas the
     right-hand side in L422–425 writes `j / (2 * (m + k - j))` without raising the ratio to the
     exponent $p$. This agrees with the first moment ($p = 1$), differs at $p = 0$ (where the
     $0$-th moment is $1$), and fails to exist for $p < 0$ whenever $X \cap Y = \emptyset$ occurs
     with positive probability.
- **Lean counterexample**: `Papers.arxiv_2209_10031.sec3II_moment_p_zero_counterexample`
  (`Errata.lean`) exhibits `U₂ = Finset.univ.powersetCard 2` in `Fin 4` (`n = 4`, `k = m = 2`),
  proving `sim02StatedRHS 4 2 2 = 7 / 18 = ∫ xy, jaccardSim xy.1 xy.2 ∂P` while
  `(∫ xy, (jaccardSim xy.1 xy.2) ^ (0 : ℕ) ∂P) = 1 ≠ 7 / 18` and
  `P.real {xy | jaccardSim xy.1 xy.2 = 0} = 1 / 6`.
- **Amended formalization**: `Papers.arxiv_2209_10031.urnIntersection_sym_prob_eq`,
  `Papers.arxiv_2209_10031.urn_expected_jaccardSim_eq` (exact first moment `p = 1`), and
  `Papers.arxiv_2209_10031.urn_higher_moment_jaccardSim_eq` (for every `r : ℕ`, restoring
  `(j : ℝ) ^ r / (2 * ((m : ℝ) + k - j) ^ r)`) in `ConditionalAndUrn.lean`.

---

### 2. Section 3.III — Strong Law of Large Numbers for Empirical Similarity (Theorem 2, L468–475)

- **Source location**: `main.tex`, Section 3.III, Theorem 2, L468–475.
- **Note**: The theorem draws random subsets $S_{1,n} \subseteq S_1$ of size $n(1)$ and
  $S_{2,n} \subseteq S_2$ of size $n(2)$ and states that $sim(S_{1,n}, S_{2,n})$ converges almost
  surely to $sim(S_1, S_2)$ at rate $(n(1) + n(2))^{-1/4}$. Because sampling independently inside
  $S_1$ and $S_2$ ignores the coupling across $S_1 \cup S_2$, even when $S_1 = S_2$ (exact
  similarity $1$), independent subsets of size $n(1) = n(2) = m$ from a set of size $2m$ yield a
  hypergeometric intersection centered at $m / 2$ and similarity concentrating near $1 / 3$ rather
  than $1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2209_10031.sec3III_fixed_sample_m1_counterexample` (`Errata.lean`): on `Fin 2`
    with `S₁ = S₂ = univ` (`jaccardSim = 1`) and `m = 1`, `∫ xy, jaccardSim xy.1 xy.2 ∂P = 1 / 2 ≠ 1`.
  - `Papers.arxiv_2209_10031.sec3III_proportional_subsampling_counterexample` (`Errata.lean`):
    for every `m ≥ 1` on `Fin (2 * m)` with `S₁ = S₂ = univ`, independent uniform `m`-subsets satisfy
    `1 - 4 / (2 * m - 1) ≤ P.real {xy | 2 / 5 ≤ |jaccardSim xy.1 xy.2 - jaccardSim S₁ S₂|}`,
    approaching `1` as `m → ∞`.
- **Amended formalization**: `Papers.arxiv_2209_10031.empiricalCondJaccard_tendsto_ae`,
  `Papers.arxiv_2209_10031.empiricalJaccard_tendsto_ae`,
  `Papers.arxiv_2209_10031.empiricalJaccard_chebyshev_le`, and
  `Papers.arxiv_2209_10031.empiricalJaccard_prob_rate_le` in `ConditionalAndUrn.lean`, drawing
  i.i.d. samples from `S₁ ∪ S₂` (or conditioned on `S₁ ∪ S₂`) and proving almost-sure convergence
  and the `N^(-1/4)` Chebyshev deviation bound `O(N^(-1/2))`.

---

### 3. Section 3.IV.B — Parameter Ordering in Affine Hash Expectation (Theorem 3, Eq. (3.6), L542, L573, L594–597)

- **Source location**: `main.tex`, Section 3.IV.B, hash definition
  at L542 ($Z_\alpha(i) = X_\alpha i + Y_\alpha \bmod n$), $\overline{m}(p, q, \sigma, \ell)$ at
  L573 ($\min \{p + i q \bmod n\}$), and Theorem 3, Eq. (3.6) at L594–597 (and L625).
- **Note**: Defining $Z_\alpha(i) = X_\alpha i + Y_\alpha \bmod n$ (multiplicative factor
  $X_\alpha$, additive shift $Y_\alpha$) while defining $\overline{m}(p, q, \sigma, \ell)$ via
  $p + i q \bmod n$ and summing $\mathbb{P}(X_\alpha = p, Y_\alpha = q)$ over $(p, q) \in B(\ell,
  \ell', \sigma)$ reverses the roles of $(p, q)$ relative to $(X_\alpha, Y_\alpha)$. The literal
  sum in Eq. (3.6) requires evaluating at the swapped probability
  $\mathbb{P}(X_\alpha = q, Y_\alpha = p)$ (or assuming swap symmetry of $(X_\alpha, Y_\alpha)$),
  and relies on $(X_\alpha, Y_\alpha)$ being supported on $\{1, \dots, n\}^2$.
- **Lean counterexample**: `Papers.arxiv_2209_10031.sec3IVB_eq2_parameter_swap_counterexample`
  (`Errata.lean`): for `n = 3`, `S₁ = {0}`, `S₂ = {1}`, uniform `σ`, and deterministic
  `(X₀, Y₀) = (1, 3)`, the actual coordinate-match probability is `0`, while the parameter-swapped
  `BSet` sum evaluates to `1`.
- **Amended formalization**: `Papers.arxiv_2209_10031.matchEvent_affine_prob_eq_general` (all
  laws `Q`), `Papers.arxiv_2209_10031.matchEvent_affine_prob_eq` (with `Q.real {(pq.2, pq.1)}`),
  and `Papers.arxiv_2209_10031.matchEvent_affine_prob_eq_of_swap_symm` (recovering Eq. (3.6)
  under swap symmetry) in `ProbabilisticLaw.lean`.

---

### 4. Section 3.IV.B–C — Shared Row Permutation Conditioning (Theorem 3, Eq. (3.7), L600–605) & Complement Product (Section 3.IV.C, L824–826)

- **Source location**: `main.tex`, Section 3.IV.B, Theorem 3, Eq. (3.7) at L600–605, and Section
  3.IV.C, displayed `simrum` probability formula at L824–826.
- **Note**:
  1. In Eq. (3.7), the coordinates $(U_\ell(\alpha), U_{\ell'}(\alpha))$ are independent
     **conditionally on the shared permutation $\sigma$**, not unconditionally independent. Taking
     products of unconditional marginal probabilities $\mathbb{P}(U_\ell(\alpha) = U_{\ell'}(\alpha))$
     omits the dependence induced by averaging over $\sigma$.
  2. In Section 3.IV.C (L824–826), the stated formula for independent random permutations omits the
     complement factor $\prod_{\alpha \notin C} \mathbb{P}_{Z_\alpha}(t(B)(\ell, \ell')^c)$ on the
     non-matching coordinates. *(Minor typographical indices also appear at L568/L672, writing
     `{1,...,n}` / `D_t` where `{1,...,k}` is intended, and at L664–681 mixing `t`-tuples and
     `t`-element subsets for `B_t`.)*
- **Lean counterexamples**:
  - `Papers.arxiv_2209_10031.sec3IVB_eq3_shared_perm_counterexample` (`Errata.lean`): for
    `n = 4`, `k = 2`, `S₁ = {0}`, `S₂ = {1}`, uniform `σ` on `Equiv.Perm (Fin 4)`, and i.i.d.
    uniform `(X_α, Y_α)` on `{1..4} × {1..4}`, each marginal match probability equals `1 / 3`,
    whereas `P(simRU = 1) = 1 / 8 ≠ (1 / 3) * (1 / 3) = 1 / 9`.
  - `Papers.arxiv_2209_10031.sec3IVC_probaEstimRum_counterexample` (`Errata.lean`): for
    `n = 2`, `k = 2`, `t = 1` (`s = 1 / 2`), `S₁ = {0}`, `S₂ = {0, 1}`, and i.i.d. uniform
    permutations `Z₀, Z₁` on `Equiv.Perm (Fin 2)`, each marginal `P_{Z_α}(t(B)(S₁, S₂))` equals
    `1 / 2` and `P(simRU = 1 / 2) = 1 / 2`, whereas omitting the complement product over `Cᶜ`
    gives `∑_{#C = 1} ∏_{α ∈ C} (1 / 2) = 1`.
- **Amended formalization**: `Papers.arxiv_2209_10031.simrum_cond_binomial`,
  `Papers.arxiv_2209_10031.simrum_prob_eq_averaged_choose`,
  `Papers.arxiv_2209_10031.simrum_prob_eq_averaged_binomial`, and
  `Papers.arxiv_2209_10031.indepPerm_simRU_tB_prob_eq` in `ProbabilisticLaw.lean`.

---

### 5. Section 3.IV.C, Point (b) — Collision Probability Formula (Eq. (3.10), L851–874)

- **Source location**: `main.tex`, Section 3.IV.C, Point (b), Eq. (3.10) at L857–874.
- **Note**: The event $D_n$ that all rows of $\mathcal{Z}$ are pairwise distinct is stated as
  $\mathbb{P}(D_n) = 1 - \sum_{r=1}^k \#(\mathcal{C}_{n,r}) \mathbb{P}_{Z_\alpha}(\mathcal{D}_{i,j})^r
  (1 - \mathbb{P}_{Z_\alpha}(\mathcal{D}_{i,j}))^{k-r}$. Because $\mathcal{C}_{n,r}$ is itself
  random and pairwise collision events overlap across pairs $(i, j)$, subtracting the marginal sum of
  pair-collision probabilities double-counts simultaneous collisions (and the formula leaves $(i, j)$
  unindexed in $p_{i,j}$); in general this yields only a Bonferroni lower bound rather than an
  equality.
- **Lean counterexample**: `Papers.arxiv_2209_10031.sec3IVC_conditionEstimRum_counterexample`
  (`Errata.lean`): for `n = 3`, `k = 1`, and a uniform random map `Fin 3 → Fin 3`, `P(D₃) = 2 / 9`,
  whereas `p_{i,j} = 1 / 3` gives `1 - 3 * (1 / 3) = 0` over unordered pairs and
  `1 - 6 * (1 / 3) = -1` over ordered pairs.
- **Amended formalization**: `Papers.arxiv_2209_10031.prob_disjointRows_pair_eq`,
  `Papers.arxiv_2209_10031.prob_allHashInjectiveEvent_ge`,
  `Papers.arxiv_2209_10031.prob_allRowsDistinctEvent_ge`, and
  `Papers.arxiv_2209_10031.uniformMap_prob_allHashInjectiveEvent_ge` in `GeneralAndMax.lean`.

---

### 6. Section 3.IV.C, Conclusion (c) — Match Probability, CLT Guard, and Confidence Interval Width (L897, L900, L921–929)

- **Source location**: `main.tex`, Section 3.IV.C Conclusion (c),
  L897, L900, L921–923, and L929.
- **Note**:
  1. Lines L897 and L900 state the match probability of a uniform permutation as
     $\#(S_\ell \cap S_{\ell'}) / n$ (and describe the event as placing $1 \in \{\sigma(i): i \in
     I_2\}$), which holds when $S_\ell \cup S_{\ell'} = S$ but differs from
     $sim(S_\ell, S_{\ell'}) = \#(S_\ell \cap S_{\ell'}) / \#(S_\ell \cup S_{\ell'})$ when
     $S_\ell \cup S_{\ell'} \neq S$.
  2. Line L921 states the Gaussian CLT assuming only $sim \neq 0$, omitting the upper boundary
     exclusion $sim < 1$ (at $sim = 1$, $sim(1 - sim) = 0$ and the variance vanishes).
  3. Line L929 writes the 95% confidence interval half-width as
     $1.96 \sqrt{simrum(1 - simrum)} / k$ instead of $1.96 \sqrt{simrum(1 - simrum)} / \sqrt{k}$;
     because $\mathrm{Var}(simrum) = sim(1 - sim)/k$, scaling by $1/k$ shrinks the interval too
     quickly by $\sqrt{k}$ and causes its coverage probability to drop below $0.95$ (and tend to
     $0$).
- **Lean counterexamples**:
  - `Papers.arxiv_2209_10031.sec3IVC_L897_div_n_counterexample` (`Errata.lean`): on `Fin 4` with
    `S₁ = {0, 1}`, `S₂ = {0}`, both `jaccardSim S₁ S₂` and the uniform-permutation match probability
    equal `1 / 2`, whereas `#(S₁ ∩ S₂) / 4 = 1 / 4`.
  - `Papers.arxiv_2209_10031.sec3IVC_L921_sim_one_degenerate` (`Errata.lean`): on `Fin 2` with
    `S₁ = S₂ = {0, 1}`, `jaccardSim S₁ S₂ = 1 ≠ 0`, `sim * (1 - sim) = 0`, and `simRU = 1`
    deterministically.
  - `Papers.arxiv_2209_10031.sec3IVC_L929_ci_width_counterexample` (`Errata.lean`): on `Fin 2` with
    `S₁ = {0}`, `S₂ = {0, 1}` (`sim = 1 / 2`) and any even `k = 2m` (`m ≥ 2`), the actual coverage
    of the `1 / k`-scaled 95% interval is at most `3 / 8 < 0.95` (and equals `3 / 8` for `k = 4`).
- **Amended formalization**: `Papers.arxiv_2209_10031.uniformMeasure_minHashVal_eq_eq_jaccardSim`,
  `Papers.arxiv_2209_10031.uniformPerm_simRU_tendstoInDistribution_gaussian`,
  `Papers.arxiv_2209_10031.uniformPerm_simRU_knownVar_ci_tendsto`, and
  `Papers.arxiv_2209_10031.uniformPerm_simRU_studentized_ci_tendsto` in `ProbabilisticLaw.lean`.

---

### 7. Section 3.IV.D — Global-Minimum Criterion and Total-Probability Bound (L940, L953–957)

- **Source location**: `main.tex`, Section 3.IV.D (General Case),
  L940 and L953–957.
- **Note**:
  1. Line L940 characterizes $U_\ell(\alpha) = U_{\ell'}(\alpha)$ given row injectivity as
     $z_0 \in \{Z_\alpha(i) : i \in I_2\}$ where $z_0$ is the minimum element of the entire
     codomain $\mathcal{Z}$. This holds when $S_\ell \cup S_{\ell'} = S$ (with surjective hash into
     $\mathcal{Z}$), or more generally if $z_0$ is taken to be the minimum over $S_\ell \cup
     S_{\ell'}$; when $S_\ell \cup S_{\ell'} \neq S$, an element outside $S_\ell \cup S_{\ell'}$
     can attain $z_0$ while the signatures still agree at a larger value.
  2. Lines L953–957 write $\mathbb{P}(|simrum - p| > \lambda) = \mathbb{P}_{D_n}(|simrum - p| >
     \lambda \mid D_n)\mathbb{P}(D_n) = \mathbb{P}(D_n)\frac{p(1 - p)}{k \lambda^2}$ and conclude
     that $simrum \to p$ in probability as $k \to \infty$. Conditioning on $D_n$ omits the
     complement term $\mathbb{P}(|simrum - p| > \lambda \mid D_n^c)\mathbb{P}(D_n^c)$ and replaces
     the Chebyshev inequality $\le$ by $=$. Without $\mathbb{P}(D_n) \to 1$, unconditional
     convergence to $p$ does not hold.
- **Lean counterexamples**:
  - `Papers.arxiv_2209_10031.sec3IVD_L940_global_min_counterexample` (`Errata.lean`): on `Fin 3`
    with `S₁ = {0, 1}`, `S₂ = {0}`, and `Z₀ = (1, 2, 0)`, `Z₀` is injective and the MinHash
    signatures agree at `1`, yet `0 ∉ Z₀(S₁ ∩ S₂)`.
  - `Papers.arxiv_2209_10031.sec3IVD_L956_dropped_compl_counterexample` (`Errata.lean`): for
    `n = 2`, `k = 1`, `S₁ = {0}`, `S₂ = {1}`, uniform `Z₀ : Fin 2 → Fin 2`, and `λ = 1 / 2`, we
    have `P(D₂) = 1 / 2` and `p = 0`, giving `P(|simRU - p| > 1 / 2) = 1 / 2` whereas both
    omitted-complement expressions equal `0`.
- **Amended formalization**: `Papers.arxiv_2209_10031.matchEvent_iff_globalMin_in_inter_of_injective`,
  `Papers.arxiv_2209_10031.minHashVal_fin_eq_iff_zero_in_inter_of_injective`,
  `Papers.arxiv_2209_10031.general_cond_matchProb_eq_zero_in_inter`,
  `Papers.arxiv_2209_10031.general_cond_matchCount_hasLaw_binomial`,
  `Papers.arxiv_2209_10031.general_cond_simRU_chebyshev`, and
  `Papers.arxiv_2209_10031.general_total_simRU_chebyshev` in `GeneralAndMax.lean`.

## Source & Attribution

- **Title**: *The exact probability law for the approximated similarity from the Minhashing method*
- **Author(s)**: Soumaila Dembele, Gane Samb Lo
- **Copyright**: Copyright © 2022 Soumaila Dembele, Gane Samb Lo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.10031v2 (`arXiv:2209.10031v2`); DOI: https://doi.org/10.16929/as/2017.1199.100; Afrika Statistika Vol. 12, Issue 1 (Apr 2017), pg(s) 1199-1218
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*Source staging note*: This formalization targets `arXiv:2209.10031v2` (submitted `2022-09-20`,
updated `2022-09-25`) and covers the complete compiled manuscript `main.tex` (L66–L1014).

## Scope

- **Coverage & Repairs**: All formalizable definitions, propositions, theorems, corollaries, and
  remarks in Sections 1–3 of `main.tex` are formalized. Several
  statements in Sections 3.II–3.IV.D contain verified mathematical discrepancies (missing moment
  exponents, subsampling biases, parameter-order/conditioning omissions in affine signatures, union-bound
  equality claims, missing `sim < 1` and `√k` scaling in the CLT/CI, and an omitted `D_nᶜ` term in
  Section 3.IV.D). The main modules formalize the faithful amended theorems, and
  [`Errata.lean`](Papers/arxiv_2209_10031/Errata.lean) / `## Formalization Notes` provide compiling Lean counterexamples for
  the literal statements.

## Module Structure & Source Correspondence

| Module | Paper Sections | Key Definitions & Theorems |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2209_10031/Defs.lean) | Secs. 1, 2, 3.IV.A–B | `jaccardSim`, `modifiedSim`, `rumToRu`, `ruToRum`, `modifiedSim_eq_two_mul_jaccardSim_div`, `reprMatrix`, `gammaSet`, `jaccardSim_eq_reprMatrix_a`, `jaccardSim_eq_reprMatrix_b`, `posModNat`, `affineHash1`, `minHashVal`, `minHashSignature`, `markovFinal`, `markovFinal_eq_minHashVal`, `minHashVal_eq_iff_min_inter_lt_min_symmDiff`, `simRU`, `overlineM`, `BSet` |
| [`ConditionalAndUrn.lean`](Papers/arxiv_2209_10031/ConditionalAndUrn.lean) | Secs. 3.I, 3.II, 3.III | `jaccardSim_eq_cond_prob`, `jaccardDist`, `jaccardDist_triangle`, `cond_symmDiff_le_sum_of_fixed_event`, `exists_cond_subadditivity_failure`, `urnJointOrder`, `urnSymLaw`, `urnIntersection_sym_prob_eq`, `urn_expected_jaccardSim_eq`, `urn_higher_moment_jaccardSim_eq`, `empiricalJaccard`, `empiricalCondJaccard_tendsto_ae`, `empiricalJaccard_tendsto_ae`, `empiricalJaccard_prob_rate_le` |
| [`ProbabilisticLaw.lean`](Papers/arxiv_2209_10031/ProbabilisticLaw.lean) | Secs. 3.IV.B, 3.IV.C | `affineSignature`, `condMatchProb`, `matchEvent_affine_prob_eq`, `matchEvent_affine_prob_eq_of_swap_symm`, `simrum_cond_binomial`, `simrum_prob_eq_averaged_choose`, `simrum_prob_eq_averaged_binomial`, `simRU_abs_sub_le_prob_eq_sum`, `simRU_pow_integral_eq_sum`, `simRU_rpow_integral_eq_sum`, `indepPerm_simRU_prob_eq`, `indepPerm_simRU_tB_prob_eq`, `uniformMeasure_minHashVal_eq_eq_jaccardSim`, `uniformPerm_matchCount_hasLaw_binomial`, `uniformPerm_simRU_prob_eq`, `uniformPerm_simRU_integral`, `uniformPerm_simRU_variance`, `uniformPerm_simRU_chebyshev`, `uniformPerm_simRU_tendstoInDistribution_gaussian`, `uniformPerm_simRU_knownVar_ci_tendsto`, `uniformPerm_simRU_studentized_ci_tendsto` |
| [`GeneralAndMax.lean`](Papers/arxiv_2209_10031/GeneralAndMax.lean) | Secs. 3.IV.C(b), 3.IV.D, 3.IV.E | `allHashInjectiveEvent`, `allRowsDistinctEvent`, `prob_disjointRows_pair_eq`, `prob_allHashInjectiveEvent_ge`, `prob_allRowsDistinctEvent_ge`, `uniformMap_prob_allHashInjectiveEvent_ge`, `matchEvent_iff_globalMin_in_inter_of_injective`, `minHashVal_fin_eq_iff_zero_in_inter_of_injective`, `general_cond_matchProb_eq_zero_in_inter`, `general_cond_matchCount_hasLaw_binomial`, `general_cond_simRU_chebyshev`, `general_total_simRU_chebyshev`, `maxHashVal`, `maxHashSignature`, `simRUMax`, `minHashVal_revPerm_eq_sub_maxHashVal`, `uniformMeasure_maxHashVal_eq_eq_jaccardSim`, `maxHashVal_perm_eq_iff_last_mem_inter`, `uniformPerm_max_matchCount_hasLaw_binomial`, `uniformPerm_max_simRU_integral` |
| [`Errata.lean`](Papers/arxiv_2209_10031/Errata.lean) | Secs. 3.I–3.IV.D witnesses | `sec3I_jaccardDist_triangle_example`, `sec3I_condProb_varying_conditioning_counterexample`, `sec3II_moment_p_zero_counterexample`, `sec3III_fixed_sample_m1_counterexample`, `sec3III_proportional_subsampling_counterexample`, `sec3IVB_eq2_parameter_swap_counterexample`, `sec3IVB_eq3_shared_perm_counterexample`, `sec3IVC_probaEstimRum_counterexample`, `sec3IVC_conditionEstimRum_counterexample`, `sec3IVC_L897_div_n_counterexample`, `sec3IVC_L921_sim_one_degenerate`, `sec3IVC_L929_ci_width_counterexample`, `sec3IVD_L940_global_min_counterexample`, `sec3IVD_L956_dropped_compl_counterexample` |
| [`../arxiv-2209.10031.lean`](Papers/arxiv_2209_10031/) | Umbrella re-export | Re-exports all five submodules above |

## Building & Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2209_10031'
```
