# Formalization of *Induced subgraphs of zero-divisor graphs* (`arXiv:2207.11741v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`sorry`-free) of:

> G. Arunkumar, Peter J. Cameron, T. Kavaskar, and T. Tamizh Chelvam, *Induced subgraphs of zero-divisor graphs*, Discrete Mathematics **346** (2023), 113580 ([arXiv:2207.11741v1](https://arxiv.org/abs/2207.11741)).

All declarations reside strictly inside `namespace Papers.arxiv_2207_11741`. All sound definitions, lemmas, propositions, theorems, and examples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); the literal claims of Theorem 3.3(a,b) and the $q \ge 3$ lower bound in Theorem 3.4 admit finite counterexamples, which are formalized with compiling disproofs and sharp repaired theorems as documented in `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Induced subgraphs of zero-divisor graphs*
- **Author(s)**: G. Arunkumar, Peter J. Cameron, T. Kavaskar, T. Tamizh Chelvam
- **Copyright**: Copyright © 2022 G. Arunkumar, Peter J. Cameron, T. Kavaskar, T. Tamizh Chelvam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.11741 (`arXiv:2207.11741v1`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carrier & Foundation Reuse

- Builds directly on canonical `Mathlib`, `TauCeti` (`TauCeti.radoGraph`, `SimpleGraph.HasExtensionProperty`), and `PaperLib` (`SimpleGraph.zeroDivisorGraph`, `Ring.nonZeroZeroDivisors`, `SimpleGraph.IsThresholdGraph`, `SimpleGraph.IsSplit`, `SimpleGraph.IsCograph`, `SimpleGraph.twoK2Graph`, `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `BooleanRing` Stone duality) carriers.

## Module Overview

Umbrella entry point: `Papers/arxiv_2207_11741.lean` (`Papers.arxiv_2207_11741`).

| Module | Source Coverage | Key Results |
| :--- | :--- | :--- |
| `IntersectionBoolean.lean` | §1, §2.1, §4 order bounds | Subgraph-freeness and weak/strong/class universality predicates; set-intersection graphs (`setIntersectionGraph`), incident-edge/vertex representation (`isoIntersectionGraph`), and sharp $m + a + b$ ground-set bound; Stone isomorphism (`booleanRingEquivPiZModTwo`); complement-intersection characterization (`exists_booleanRing_zeroDivisorGraph_embedding_iff`), $2^p$ order bound, Boolean zero-divisor universality, and $\mathbb{Z}_2^k$ embeddings. |
| `SquarefreeZMod.lean` | §2.2 | Induced embedding of Boolean power-set zero-divisor graphs into $\Gamma(\mathbb{Z}_n)$ for squarefree $n = p_1 \cdots p_m$ (`embeddingZeroDivisorGraphAsBoolRingProdPrimes`, `nonempty_embedding_zeroDivisorGraph_asBoolRing_icc_zmod`); Chinese Remainder isomorphism (`zmodProdPrimesRingEquiv`); universality of products of distinct finite fields, squarefree $\mathbb{Z}_n$, and finite reduced commutative rings. |
| `LocalUniversal.lean` | §2.3, §4 | Zero-divisor/unit dichotomy and maximal-ideal nilpotency in finite local rings; unified cubic-truncation edge-ideal local ring $R_G = \mathbb{F}_2[X_v] / I_G$ (`localGraphQuotient`), finite local-ring universality (`exists_finite_localRing_zeroDivisorGraph_embedding`), faithful $\mathrm{Aut}(G) \hookrightarrow \mathrm{Aut}_{\mathrm{Ring}}(R_G)$ lift, non-finitely-generated maximal ideal for infinite $V$, and countable local-ring universality via `TauCeti.radoGraph` (`exists_countable_localRing_universal_zeroDivisorGraph`). |
| `ThresholdCore.lean` | §3 (threshold weights & dismantling) | Weight threshold inequalities, complementation (`isThresholdGraph_compl`), forbidden-subgraph necessities (`C₄`, `P₄`, `2K₂`), universal-vertex dismantling (`IsUniversalVertex`), and inductive constructibility (`IsThresholdConstructible`). |
| `ChvatalHammer.lean` | §3 (Chvátal–Hammer & `NSG`) | Nested split graphs (`nestedSplitGraph`, `IsNestedSplitGraph`), the 6-way Chvátal–Hammer equivalence (`tfae_isThresholdGraph`), and threshold-universal (`t`-universal) classes (`IsThresholdUniversalGraphClass`). |
| `PrincipalLocalThreshold.lean` | §3 (principal local & generator criteria) | Nilpotency index (`maximalIdealNilpotencyIndex`) and uniformizer valuation in Artinian principal-maximal local rings; thresholdness (`isThresholdGraph_zeroDivisorGraph_of_isPrincipal_maximalIdeal`) and `t`-universality (`isThresholdUniversalGraphClass_principalLocalZeroDivisorGraphs`) via $\mathbb{Z}/p^{2h+1}\mathbb{Z}$; universality of local-ring zero-divisor graphs (`isUniversalGraphClass_localRingZeroDivisorGraphs`); orthogonal nilpotent generator threshold criteria (`isThresholdGraph_zeroDivisorGraph_of_span_range_sq_mul_eq_zero`, `isThresholdGraph_zeroDivisorGraph_of_span_range_pow_zero_eq_zero`) and 16-element non-principal witness `asymNilpotentQuotient`. |
| `AndersonNaseer.lean` | §3 (`\label{localex}`, Example 1) | Genuine quotient presentation $\mathbb{Z}_4[X_0, X_1, X_2] / M$ (`andersonNaseerQuotient`) of order $32$, local-ring structure, induced $2K_2$ on $\{x, z, x + y, x + y + 2\}$ and induced $P_4$ on $\{x, z + 2, x + z, x + y\}$, and non-thresholdness of $\Gamma(A)$. |
| `ThresholdRingCharacterization.lean` | §3 (`\label{t:threshold}`, non-local classification, obstruction) | Unconditional annihilator necessities `(c)` and `(d)` over arbitrary commutative rings; compiling counterexamples (`ZMod 2 × ZMod 3`) and sharp repairs (`x * y ≠ 0`, idempotent-free / local rings, and general `{0, e}`-idempotent dichotomy) for `(a)` and `(b)`; compiling `q = 2` counterexample (`ZMod 2 × ZMod 2`) and sharp $R \simeq \mathbb{F}_2 \times \mathbb{F}_q$ ($q \ge 2$) characterization of non-local threshold rings; local-ring $x_1 x_2 = 0,\; x_1^2 \neq 0 \neq x_2^2$ obstruction. |
| `DotProductGraph.lean` | §5 | Extended zero-divisor graph `nonzeroZeroDivisorGraph A`, $m$-dimensional and $2$-dimensional dot product graphs (`dotProductGraph`, `twoDimDotProductGraph`), spanning-subgraph inclusions, arbitrary red/green/blue 3-colored $K_{|X|}$ realization in $A^2$ (`exists_commRing_prod_threeColor_realization`), and universality of product zero-divisor graphs, $2$-dimensional dot product graphs, and their edge-difference graphs. |

## Formalization Notes

### Counterexample Disproofs and Sharp Repairs

Every downstream result in Sections 3–5 holds and is formalized without relying on the two literal edge cases below, using the sharp dichotomy `Papers.arxiv_2207_11741.annihilator_le_total_or_idempotent_pair` and the sharp $q \ge 2$ classification `Papers.arxiv_2207_11741.isThresholdGraph_zeroDivisorGraph_iff_exists_field_prod`.

1. **Theorem 3.3(a) and (b) (`\label{t:threshold}`, `main.tex:342-365`, `arXiv:2207.11741v1`) — Orthogonal Idempotent Collision When $xy = 0$**:
   - The paper states that if $\Gamma(R)$ is threshold, then for any two distinct zero-divisors $x, y \in R$: `(a)` $\mathrm{Ann}(x) \cap \mathrm{Ann}(y) \neq \{0\}$ and `(b)` either $\mathrm{Ann}(x) \subseteq \mathrm{Ann}(y)$ or $\mathrm{Ann}(y) \subseteq \mathrm{Ann}(x)$. In the proof (lines 354–365), choosing $0 \neq a \in \mathrm{Ann}(x) \setminus \mathrm{Ann}(y)$ and $0 \neq b \in \mathrm{Ann}(y) \setminus \mathrm{Ann}(x)$ overlooks the possibility $a = y$ and $b = x$ when $xy = 0$, in which case $\{x, a, y, b\} = \{x, y\}$ has only two vertices.
   - Counterexample: in the finite commutative ring $R = \mathbb{Z}_2 \times \mathbb{Z}_3$, $\Gamma(R) \cong K_{1,2}$ is a threshold graph (`Papers.arxiv_2207_11741.isThresholdGraph_zeroDivisorGraph_zmod_two_prod_zmod_three`), yet $x = (1, 0)$ and $y = (0, 1)$ have $\mathrm{Ann}(x) = \{0\} \times \mathbb{Z}_3$ and $\mathrm{Ann}(y) = \mathbb{Z}_2 \times \{0\}$, giving $\mathrm{Ann}(x) \cap \mathrm{Ann}(y) = \{0\}$ and incomparable annihilators (`Papers.arxiv_2207_11741.exists_distinct_annihilator_inf_eq_bot_zmod_two_prod_three`, `Papers.arxiv_2207_11741.not_forall_annihilator_inf_ne_bot_of_isThresholdGraph`, `Papers.arxiv_2207_11741.not_forall_annihilator_le_total_of_isThresholdGraph`).
   - Sharp repairs formalized in `Papers/arxiv_2207_11741/ThresholdRingCharacterization.lean`:
     - Non-adjacent case ($xy \neq 0$) over any commutative ring: `Papers.arxiv_2207_11741.annihilator_le_total_of_mul_ne_zero` and `Papers.arxiv_2207_11741.annihilator_inf_ne_bot_of_mul_ne_zero`.
     - Connected / idempotent-free commutative rings and all local rings: `Papers.arxiv_2207_11741.annihilator_le_total_of_forall_isIdempotentElem`, `Papers.arxiv_2207_11741.annihilator_inf_ne_bot_of_forall_isIdempotentElem`, `Papers.arxiv_2207_11741.annihilator_le_total_of_isLocalRing`, and `Papers.arxiv_2207_11741.annihilator_inf_ne_bot_of_isLocalRing`.
     - General dichotomy over any commutative ring: `Papers.arxiv_2207_11741.annihilator_le_total_or_idempotent_pair`.
     - Parts `(c)` and `(d)` of `\label{t:threshold}` explicitly assume $xy \neq 0$ and hold unconditionally (`Papers.arxiv_2207_11741.isClique_annihilator_of_lt_of_mul_ne_zero`, `Papers.arxiv_2207_11741.mul_eq_zero_of_annihilator_lt_of_mul_ne_zero`).
2. **Theorem 3.4 (`main.tex:379-381`, `arXiv:2207.11741v1`) — Omission of $q = 2$ ($R \cong \mathbb{F}_2 \times \mathbb{F}_2$)**:
   - The paper states that a non-local ring $R$ has threshold $\Gamma(R)$ iff $R \cong \mathbb{F}_2 \times \mathbb{F}_q$ with $q \ge 3$, whereas the proof (lines 395–396) only rules out $|R_1| > 2$ and $|R_2| > 2$ simultaneously, permitting $q = 2$.
   - Counterexample: $R = \mathbb{Z}_2 \times \mathbb{Z}_2$ is nontrivial and non-local (`Papers.arxiv_2207_11741.not_isLocalRing_zmod_two_prod_zmod_two`) with $\Gamma(R) \cong K_2$ threshold (`Papers.arxiv_2207_11741.isThresholdGraph_zeroDivisorGraph_zmod_two_prod_zmod_two`), yet $|R| = 4 < 6 \le |\mathbb{F}_2 \times \mathbb{F}_q|$ for $q \ge 3$ (`Papers.arxiv_2207_11741.isEmpty_zmod_two_prod_zmod_two_ringEquiv_of_three_le_card`, `Papers.arxiv_2207_11741.not_forall_nonlocal_isThresholdGraph_exists_three_le_card_field`).
   - Sharp repairs formalized in `Papers/arxiv_2207_11741/ThresholdRingCharacterization.lean`: `Papers.arxiv_2207_11741.isThresholdGraph_zeroDivisorGraph_iff_exists_field_of_isArtinianRing`, `Papers.arxiv_2207_11741.isThresholdGraph_zeroDivisorGraph_iff_exists_field_prod`, `Papers.arxiv_2207_11741.isThresholdGraph_zeroDivisorGraph_iff_exists_fintype_field_prod` ($2 \le |F|$), and `Papers.arxiv_2207_11741.not_isLocalRing_and_isThresholdGraph_zeroDivisorGraph_iff`. (Note that `[Nontrivial R]` is explicit since Mathlib's `IsLocalRing` extends `Nontrivial`.)
3. **Minor typographical notes (statements hold as written)**:
   - `main.tex:274`: reads "the following three properties are equivalent" before listing four items `(a)`–`(d)`; all four (plus two finite equivalents) are proved in `Papers.arxiv_2207_11741.tfae_isThresholdGraph`.
   - `main.tex:428-453`: the proof display writes $x_n$ ($2 \le j \le n$) instead of $x_k$ ($2 \le j \le k$); the statement (lines 418–419) holds in full generality (`Papers.arxiv_2207_11741.isThresholdGraph_zeroDivisorGraph_of_span_range_pow_zero_eq_zero`).
   - `main.tex:602`: the display writes $(a_1 b_2, a_2 b_2, \dots, a_m b_m)$ with a typo $b_2$ for $b_1$ in the first coordinate; standard coordinatewise product multiplication is used in `Papers/arxiv_2207_11741/DotProductGraph.lean`.
