# A Note on the Series' of Ordinal Numbers (`arXiv:2201.07345v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marco Trombetti, *A note on the series' of ordinal numbers* (`arXiv:2201.07345v1`), resolving Wacław Sierpiński's question on the cardinality of rearrangement sum sets of countable-length ordinal series and extending it to injective and arbitrary index maps.

## Formalization Notes

All four numbered results of Marco Trombetti, *A note on the series' of ordinal numbers* (`arXiv:2201.07345v1`, `main.tex`) — Lemma 2.1, Corollary 2.2, Theorem 2.3, and Corollary 2.4 — hold verbatim as stated without any additional or modified hypotheses. During formalization, two intermediate proof-step claims in Section 2 required local adjustments; both are documented below together with compiling counterexamples on canonical `Ordinal` carriers.

---

### 1. Section 2, Proof of Lemma 2.1 (, `main.tex`, lines 179–185)

#### Statement in `arXiv:2201.07345v1`

For $\mathcal{S} = \{\alpha_i\}_{i \in \omega \cdot 2}$ split into $\mathcal{S}_1 = \{\alpha_i\}_{i \in \omega}$ and $\mathcal{S}_2 = \{\alpha_i\}_{\omega \le i < \omega \cdot 2}$, line 179 introduces a bijection $\varphi : \omega \cdot 2 \to \omega \cdot 2$ satisfying $\varphi \circ \varphi = \varphi$, $\varphi(2n) = \omega + 2n$, and $\varphi(\omega \varepsilon + 2n + 1) = \omega \varepsilon + 2n + 1$ ($n \ge 0$, $\varepsilon \in \{0, 1\}$), sets $\mu_1 = \psi(\mathcal{S}_1)$, $\mu_2 = \psi(\mathcal{S}_2)$, and $\mu_3 = \psi(\mathcal{S}_3)$ for $\mathcal{S}_3 = \{\alpha_{\varphi(i)}\}_{i \in \omega \cdot 2}$, and asserts at lines 181–185 that for every bijection $f : \omega \cdot 2 \to \omega \cdot 2$, the remainder $\psi(\mathcal{S}_f)$ (and similarly $\psi(\{\alpha_{f(i)}\}_{i \in \omega})$) belongs to $\{\mu_1, \mu_2, \mu_3\}$.

#### Mathematical note & counterexamples

1. **Involution typo (`line 179`)**: No bijection $\varphi : \omega \cdot 2 \to \omega \cdot 2$ with $\varphi(0) = \omega$ can satisfy $\varphi \circ \varphi = \varphi$, since injectivity of $\varphi$ forces $\varphi = \mathrm{id}$ (`Papers.arxiv_2201_07345.no_bijection_idempotent_zero_to_omega0`). The intended condition is the involution identity $\varphi \circ \varphi = \mathrm{id}_{\omega \cdot 2}$, sending $\omega + 2n \mapsto 2n$ (`Papers.arxiv_2201_07345.lem1Involution`, `Papers.arxiv_2201_07345.lem1Involution_spec`).
2. **Three-value remainder claim (`lines 181–185`)**: Even with the involution $\varphi$, when $A = \{i \ge \omega \mid f(i) < \omega\}$ is infinite, $f(A)$ is an arbitrary infinite subset of $\omega$ rather than a cofinal tail of all indices in $\omega$. Consider `Papers.arxiv_2201_07345.lem1CounterexampleSeries`:
   $$\alpha_{2n} = 1, \qquad \alpha_{2n+1} = \omega, \qquad \alpha_{\omega + 2n} = \omega^3, \qquad \alpha_{\omega + 2n + 1} = \omega^2 \qquad (n \in \mathbb{N}).$$
   Then $\mu_1 = \omega^2$, $\mu_2 = \omega^4$, and $\mu_3 = \omega^3$ (because $\mathcal{S}_3$ has second-half terms alternating between $1$ and $\omega^2$). However, the bijection $f : \omega \cdot 2 \to \omega \cdot 2$ mapping $\omega + n \mapsto 2n$, $2k \mapsto 2k + 1$, and $2n + 1 \mapsto \omega + n$ places only the even indices of $[0, \omega)$ into $[\omega, \omega \cdot 2)$, giving $\alpha_{f(\omega + n)} = \alpha_{2n} = 1$ for all $n$ and hence $\psi(\mathcal{S}_f) = \omega \notin \{\omega^2, \omega^4, \omega^3\}$ (`Papers.arxiv_2201_07345.lem1_remainder_notMem_triple`). More generally, on $\lambda = \omega \cdot 2$ there exists a sequence $\mathcal{S}$ whose remainder set $M(\mathcal{S})$ is countably infinite (`Papers.arxiv_2201_07345.exists_infinite_bijectiveRemainders_omega0_mul_two`).

#### Resolution

In [`Defs.lean`](Papers/arxiv_2201_07345/Defs.lean), `natRemainder_mem_sSup_mul_omega0` discards the finitely many dominant indices of any rearranged $\omega$-tail so that every remaining index is exceeded infinitely often and shows that the tail remainder has the form $\sup_{b \in B} (b \cdot \omega)$ (i.e. `sSup X` for a subset $X \subseteq \{b \cdot \omega \mid b \in \mathrm{range}(\mathcal{S})\}$), while [`OmegaTwoAndOmega.lean`](Papers/arxiv_2201_07345/OmegaTwoAndOmega.lean) separately formalizes line 177's finiteness of $\mathcal{T}_1$ and $\mathcal{T}_2$ (`dominantFirstHalf`, `dominantSecondHalf`, `finite_dominantFirstHalf`, `finite_dominantSecondHalf`). By `Ordinal.countable_sSup_subsets` (every countable set of ordinals has only countably many subset suprema), both the first-half and second-half remainder sets of $\mathcal{S}_f$ are at most countable (`countable_bijectiveRemainders_omega0_mul_two`, `card_bijectiveRemainders_omega0_mul_two_le_aleph0`). Combining this with finite partial sums proves Lemma 2.1 (`countable_bijectiveSums_omega0_mul_two`, `card_bijectiveSums_omega0_mul_two_le_aleph0`) and Corollary 2.2 (`countable_injectiveSums_omega0`) with no change to their statements.

---

### 2. Section 2, Proof of Theorem 2.3 (, `main.tex`, line 208)

#### Statement in `arXiv:2201.07345v1`

In the transfinite induction step of Theorem 2.3 for $\omega < \lambda < \aleph_1$, line 208 decomposes $\lambda$ into blocks $[\lambda_i, \lambda_{i+1})$ ($i \in \omega$) strictly smaller than $\lambda$, sets $\mathcal{S}_i = \{\alpha_j\}_{\lambda_i \le j < \lambda_{i+1}}$, forms the countable disjoint union $\mathcal{U} = \{\beta_i\}_{i \in \omega}$ of the sets $T'(\mathcal{S}_i)$, applies Corollary 2.2 to $\mathcal{U}$, and concludes via the identity $T'(\mathcal{U}) = T'(\mathcal{S})$.

#### Mathematical note & counterexamples

An injection $\varphi : \lambda \to \lambda$ can move elements across the blocks $[\lambda_i, \lambda_{i+1})$, whereas elements of $T'(\mathcal{S}_i)$ arise only from injections $\tau_i : [\lambda_i, \lambda_{i+1}) \to [\lambda_i, \lambda_{i+1})$ within a single block; conversely, an injection $\psi : \omega \to \omega$ into $\mathcal{U}$ can select multiple distinct rearrangement sums from the same block $T'(\mathcal{S}_0)$. On $\lambda = \omega \cdot 2$ split into $\mathcal{S}_0$ on $[0, \omega)$ and $\mathcal{S}_1$ on $[\omega, \omega \cdot 2)$ (with empty remaining blocks), both inclusions between $T'(\mathcal{U})$ and $T'(\mathcal{S})$ can fail regardless of how $\mathcal{U}$ is enumerated (`Papers/arxiv_2201_07345/Errata.lean`):

1. **Failure of $T'(\mathcal{S}) \subseteq T'(\mathcal{U})$ (`Papers.arxiv_2201_07345.theo1_blockUnion_not_superset`)**: Let $\alpha_n = 1$ for $n < \omega$ and $\alpha_{\omega + n} = 0$ for $n < \omega$. Every injection $\tau : \omega \to \omega$ satisfies $\sum_{n < \omega} (\mathcal{S}_0)_{\tau(n)} = \omega$, so $T'(\mathcal{S}_0) = \{\omega\}$, while $T'(\mathcal{S}_1) = \{0\}$. Every $\omega$-sequence $\mathcal{U}$ with values in $\{\omega, 0\}$ has injective sums in $\{0\} \cup [\omega, \infty)$, so $1 \notin T'(\mathcal{U})$. Yet the injection $\varphi : \omega \cdot 2 \to \omega \cdot 2$ sending $0 \mapsto 0$, $n + 1 \mapsto \omega + 2n$, and $\omega + n \mapsto \omega + 2n + 1$ yields $\sum_{j < \omega \cdot 2} \alpha_{\varphi(j)} = 1 \in T'(\mathcal{S})$.
2. **Failure of $T'(\mathcal{U}) \subseteq T'(\mathcal{S})$ (`Papers.arxiv_2201_07345.theo1_blockUnion_not_subset`)**: Let $\alpha_0 = 1$, $\alpha_1 = 2$, and $\alpha_j = 0$ for all $2 \le j < \omega \cdot 2$. Then $\{1, 2, 3\} \subseteq T'(\mathcal{S}_0)$, whereas every injective sum of $\mathcal{S}$ uses each of index $0$ and index $1$ at most once and therefore satisfies $x \le 3$. For any $\omega$-sequence $\mathcal{U}$ whose range contains $T'(\mathcal{S}_0)$ along with infinitely many $0$s (from $T'(\mathcal{S}_1) = \{0\}$ and empty tail blocks), an injection placing $1, 2, 3$ first followed by zeros produces $1 + 2 + 3 = 6 \in T'(\mathcal{U}) \setminus T'(\mathcal{S})$.

#### Resolution

In [`CountableOrdinals.lean`](Papers/arxiv_2201_07345/CountableOrdinals.lean), the transfinite induction is carried out on the stronger invariant `rangeSums μ C` ($\{\sum_{i < \mu} f(i) \mid \forall i,\, f(i) \in C\}$ for any countable set $C$ of ordinals): the $\omega$-step `countable_rangeSums_omega0` follows directly from Corollary 2.2 by repeating every element of $C$ infinitely many times, and at any countable limit ordinal $\lambda$ with cofinal sequence $0 = \gamma_0 \le \gamma_1 \le \cdots < \lambda$ (`Ordinal.sumIio_cofinal`), every $\lambda$-sum with entries in $C$ decomposes into $\omega$-many block sums lying in the countable union $\bigcup_{n \in \mathbb{N}} \mathrm{rangeSums}(\gamma_{n+1} - \gamma_n, C)$ (`countable_rangeSums_of_lt_aleph1_ord`). Applying this with $C = \mathrm{range}(\mathcal{S})$ proves Theorem 2.3 (`countable_injectiveSums`, `card_injectiveSums_le_aleph0`) and Corollary 2.4 (`countable_arbitrarySums`, `card_arbitrarySums_le_aleph0`) verbatim as stated.

## Source & Attribution

- **Title**: *A note on the series' of ordinal numbers*
- **Author(s)**: Marco Trombetti
- **Copyright**: Copyright © 2022 Marco Trombetti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.07345 (`arXiv:2201.07345v1`); arXiv math.LO (2022), submitted 2022-01-07
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, remark witness, lemma, theorem, and corollary in `main.tex` (`arXiv:2201.07345v1`, lines 1–308; lines 220–228 are commented out in the preprint source and excluded) is formalized in `namespace Papers.arxiv_2201_07345` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero open-conjecture hypotheses.

In particular, Sierpiński's cited theorem on the finiteness of bijective rearrangement sums of $\omega$-indexed ordinal series (W. Sierpiński, *Fund. Math.* **36** (1949), 248–253) is proved from scratch under standard Lean axioms in `PaperLib.SetTheory.Ordinal.RearrangementSums` (`Ordinal.finite_iSum_bijective_nat`, `Ordinal.finite_sumIio_omega0_bijective`) on top of the transfinite ordinal sum API in `PaperLib.SetTheory.Ordinal.SeriesSum` (`Ordinal.iSum`, `Ordinal.sumIio`, `Ordinal.sumIco`).

Two intermediate proof-step assertions in Section 2 (`main.tex`, lines 179–185 and line 208) do not hold in full generality as written, although all four numbered results (Lemma 2.1, Corollary 2.2, Theorem 2.3, and Corollary 2.4) hold verbatim as stated without any modified hypotheses; see `## Formalization Notes` for details and links to the formalized counterexamples.

## Mathematical & Module Map

### Shared Prerequisites (`PaperLib`)

- `PaperLib/SetTheory/Ordinal/SeriesSum.lean`: well-ordered transfinite ordinal sums `Ordinal.iSum`, ordinal-interval sums `Ordinal.sumIio` ($\sum_{i < \lambda} \alpha_i$) and `Ordinal.sumIco` ($\sum_{\gamma \le i < \lambda} \alpha_i$), order-isomorphism congruences, order-embedding monotonicity, interval splitting (`Ordinal.sumIio_split`, `Ordinal.sumIco_eq_sumIio_sub`), limit/cofinal continuity (`Ordinal.sumIio_limit`, `Ordinal.sumIio_cofinal`), and $\omega$- and $\omega \cdot 2$-sum decompositions.
- `PaperLib/SetTheory/Ordinal/RearrangementSums.lean`: finite and $\mathbb{N}$-indexed ordinal series API, countability of subset suprema (`Ordinal.countable_sSup_subsets`), Sierpiński's 1949 finiteness theorem (`Ordinal.finite_iSum_bijective_nat`, `Ordinal.finite_iSum_perm_nat`, `Ordinal.finite_sumIio_omega0_bijective`), and parity sharpness (`Ordinal.infinite_iSum_injective_nat_parity`).

### Paper Formalization (`Papers/arxiv_2201_07345/`)

- [`Defs.lean`](Papers/arxiv_2201_07345/Defs.lean): Section 2 invariants (`main.tex`, line 170) for $\mathcal{S} = \{\alpha_i\}_{i < \lambda}$ on `Set.Iio lam → Ordinal.{u}`:
  - `seriesRemainder` ($\psi(\mathcal{S}) = \inf_{\gamma < \lambda} \sum_{\gamma \le i < \lambda} \alpha_i$),
  - `bijectiveSums` ($T(\mathcal{S})$), `injectiveSums` ($T'(\mathcal{S})$), `arbitrarySums` ($T''(\mathcal{S})$),
  - `bijectiveRemainders` ($M(\mathcal{S})$), `injectiveRemainders` ($M'(\mathcal{S})$),
  - inclusions $T(\mathcal{S}) \subseteq T'(\mathcal{S}) \subseteq T''(\mathcal{S})$ (`bijectiveSums_subset_injectiveSums`, `injectiveSums_subset_arbitrarySums`), Sierpiński's finiteness for $\lambda = \omega$ (`finite_bijectiveSums_omega0`), and $\mathbb{N}$-tail stabilization/supremum bounds (`natRemainder_mem_sSup_mul_omega0`).
- [`OmegaTwoAndOmega.lean`](Papers/arxiv_2201_07345/OmegaTwoAndOmega.lean):
  - **Lemma 2.1 (, lines 173–190)**: finiteness of the dominant index sets $\mathcal{T}_1, \mathcal{T}_2$ (`finite_dominantFirstHalf`, `finite_dominantSecondHalf`), countability of $M(\mathcal{S})$ (`countable_bijectiveRemainders_omega0_mul_two`, `card_bijectiveRemainders_omega0_mul_two_le_aleph0`), and countability of $T(\mathcal{S})$ (`countable_bijectiveSums_omega0_mul_two`, `card_bijectiveSums_omega0_mul_two_le_aleph0`) for $\lambda = \omega \cdot 2$.
  - **Corollary 2.2 (, lines 193–200)**: partition into finite-complement and infinite-complement injections, identification $U = M(\mathcal{T})$ (`infiniteComplRemainders_eq_bijectiveRemainders`), countability of $V$ (`countable_finiteComplRemainders`), and countability of $M'(\mathcal{S})$ and $T'(\mathcal{S})$ for $\lambda = \omega$ (`countable_injectiveRemainders_omega0`, `countable_injectiveSums_omega0`, `card_injectiveSums_omega0_le_aleph0`).
- [`CountableOrdinals.lean`](Papers/arxiv_2201_07345/CountableOrdinals.lean):
  - **Theorem 2.3 (, lines 204–209)**: transfinite induction on countable value-set sums `rangeSums` (`countable_rangeSums_omega0`, `countable_rangeSums_of_lt_aleph1_ord`) and countability of $T'(\mathcal{S})$ for $\omega \le \lambda < \aleph_1$ (`countable_injectiveSums`, `card_injectiveSums_le_aleph0`).
  - **Corollary 2.4 (, lines 211–216)**: infinite-repetition series construction $T''(\mathcal{S}) \subseteq T'(\mathcal{S}_1)$ (`arbitrarySums_subset_injectiveSums_repeated`) and countability of $T''(\mathcal{S})$ for $\omega \le \lambda < \aleph_1$ (`countable_arbitrarySums`, `card_arbitrarySums_le_aleph0`), together with the general $\lambda < \aleph_1$ bounds for $T''(\mathcal{S})$ and $T(\mathcal{S})$ (`countable_arbitrarySums_of_lt_aleph1_ord`, `countable_bijectiveSums_of_lt_aleph1_ord`).
  - **Sharpness & non-vacuity**: countably infinite $T(\mathcal{S})$ on $\lambda = \omega \cdot 2$ (`infinite_bijectiveSums_omega0_mul_two_indicator`, `main.tex`, line 160), uncountability of $T(\mathcal{S})$ at $\lambda = \aleph_1$ (`not_countable_bijectiveSums_aleph1_ord`), and joint intended-domain check at $\lambda = \omega^2 + \omega$ (`omega0_sq_add_omega0_bounds`).
- [`RemainderCounterexamples.lean`](Papers/arxiv_2201_07345/RemainderCounterexamples.lean) and [`Errata.lean`](Papers/arxiv_2201_07345/Errata.lean): genuine-carrier counterexamples for the two intermediate proof-step notes recorded in `## Formalization Notes`.
