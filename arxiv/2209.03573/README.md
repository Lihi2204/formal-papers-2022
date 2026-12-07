# Quasi-Random Influences of Boolean Functions (`arXiv:2209.03573v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Quasi-Random Influences of Boolean Functions* by Fan Chung and Nicholas
Sieger (`arXiv:2209.03573v1`, compiled TeX `booleanqr-v1.tex`, lines
1–1277 up to `\end{document}`, excluding uncompiled post-`\end{document}` draft notes).

## Formalization Notes

The notes below record mathematical statement discrepancies and minor typographical inconsistencies
identified in `booleanqr-v1.tex` (`arXiv:2209.03573v1`, Fan Chung
and Nicholas Sieger, *Quasi-Random Influences of Boolean Functions*, 2022-09-08) during
formalization under standard Lean axioms, together with compiling counterexamples and repaired
statements.

### 1. Rainbow Embeddings on $K_{1,2}$ in Figure 3 and Remark 3.1

- **Compiled source**: `\label{figure rainbow Hamming graph example}` (L317–338) and Remark 3.1
  (L478–480).
- **Note**: Remark 3.1 states that for $h(z) = (-1)^{1 - z_0 z_1}$ on
  $\mathbb{F}_2^2$, $4$ of the $12$ possible edge-colorings of $K_{1,2}$ are rainbow embeddings
  in $RHG(1, h)$, and Figure 3 additionally draws color $11$ on edges $\{00, 01\}$ and
  $\{00, 10\}$. Since $h(11) = 1$ whereas $h(01 + 11) = h(10) = -1$ and
  $h(10 + 11) = h(01) = -1$, color $11$ is absent on both edges: edge $\{00, 01\}$ admits colors
  $\{00, 01\}$ and edge $\{00, 10\}$ admits colors $\{00, 10\}$
  (`rainbowHammingGraph_nandBoolTwo_edges`). Thus there are $3$ valid injective edge-colorings
  ($(00, 10)$, $(01, 00)$, and $(01, 10)$, since $(00, 00)$ repeats color $00$) out of $12$,
  giving density $1/4$ rather than $1/3$. In addition, $|\widehat{h}(0)| = |-1/2| = 1/2$
  (`abs_fourierCoeff_nandBoolTwo_zero`), violating $|\widehat{h}(0)| < 1/2$.
- **Lean verification**: `rainbowHammingGraph_nandBoolTwo_edges`,
  `rainbowEmbFixedVert_starOneTwo_nandBoolTwo`, and `abs_fourierCoeff_nandBoolTwo_zero` in
  [GraphModels.lean](Papers/arxiv_2209_03573/GraphModels.lean).

### 2. Zero-Frequency Fourier Bias at Codimension $n - k = 2$ or $n = 2$

- **Compiled source**: Proof of Theorem 3.3 (`\label{thm tower theorem}`, L1020, L1048–1054),
  Lemma 7.2 (`\label{lem gownorm 3 greater than balanced influences}`, L1076–1081), and proof of
  Theorem 4.2 (`\label{thm relation to F2 regularity}`, L1111).
- **Note**: In the proof of Theorem 3.3 (L1020, L1048–1054), requiring only
  that the codimension $n - k \ge 2$ be even yields $|\widehat{f}(0)| = 2^{-(n - k)/2} \le 1/2$
  (and L1054 asserts $INF(d, 0)$). Likewise, Lemma 7.2 (L1076–1081) states that $IP$ satisfies
  $INF(d, 0)$ for every even $n$, and the proof of Theorem 4.2 (L1111) states that every bent
  function satisfies $INF(k, 0)$ for $1 \le k \le n$. When $m = 1$ ($n = 2$, or codimension
  $n - k = 2$ on the $[3, 1, 3]$ binary Hamming code), $|\widehat{IP_1}(0)| = 1/2$, so composing
  $IP_1$ with the $[3, 1, 3]$ binary Hamming parity-check matrix gives $|\widehat{f}(0)| = 1/2$
  (`abs_fourierCoeff_hammingInnerProdFun_one_zero`), failing `HasBalancedInfluences d ε` for
  every $d$ and $\varepsilon$ (`not_hasBalancedInfluences_hammingInnerProdFun_one`).
- **Formalization**: The sharp condition is $m \ge 2$ (equivalently codimension $n - k \ge 4$ even in
  Theorem 3.3, or even $n \ge 4$ in Lemma 7.2 and Theorem 4.2), under which
  `hasExactBalancedInfluences_compParityCheck` in [Constructions.lean](Papers/arxiv_2209_03573/Constructions.lean) and
  `hasExactBalancedInfluences_innerProdBool` in [QuasiRandomProperties.lean](Papers/arxiv_2209_03573/QuasiRandomProperties.lean)
  hold.

### 3. Omitted $u \neq v$ Guard and $2\varepsilon$ Constant in `LSR`, Plus Section 5 Prose Typos

- **Compiled source**: Property 6 (`\label{property local strong regularity}`, L449–454),
  Theorem 5.9 (`\label{thm influence to local strong regularity}`, L836–847), and Section 5 prose
  (L762, L783).
- **Statement discrepancies**:
  1. Property 6 omits the distinctness condition $u \neq v$ (requiring only $|u - v| \le d$),
     even though the proofs at L818, L832, and L840 explicitly restrict to $0 < |u - v| \le d$.
     For $u = v$, the common-neighbor fraction equals $q = 1/2 - \widehat{f}(0)/2$, giving
     $|q - p| = 1/4$ for every Boolean function $f$, so literal `HasUnrestrictedLSR k ε f` fails
     whenever $\varepsilon \le 1/4$ (`not_hasUnrestrictedLSR`).
  2. Theorem 5.9 states $INF(d, 4\varepsilon) \implies LSR(d, \varepsilon)$, whereas the
     autocorrelation identity $(f * f)(u + v) = 1 - 2 I_{u + v}[f]$ gives
     $|(f * f)(u + v)| / 4 = |I_{u + v}[f] - 1/2| / 2$. Consequently $INF(d, 2\varepsilon)$ implies
     $LSR(d, \varepsilon)$ (`HasBalancedInfluences.hasLocalStrongRegularity`) and
     $INF(d, 4\varepsilon)$ implies $LSR(d, 2\varepsilon)$
     (`HasBalancedInfluences.hasLocalStrongRegularity_four`), while $INF(d, 4\varepsilon)$ does not
     imply $LSR(d, \varepsilon)$ (`counterexample_inf_four_eps_not_lsr` at $n = 2$, $d = 1$,
     $\varepsilon = 1/5$ via $\chi_{e_0}$).
  3. Two minor label typos occur in Section 5 theorem statements: L762 prints
     `SD(d, \epsilon / 2^d)` instead of `RF(d, \epsilon / 2^d)` (used as `RF` in L765), and L783
     prints `SD(d, 2\epsilon) \implies RF(d, \epsilon)` instead of `RC(d, 2\epsilon) \implies
     RI(d, \epsilon)` (proved in L786–793).
- **Lean verification**: [AnalyticEquivalence.lean](Papers/arxiv_2209_03573/AnalyticEquivalence.lean).

### 4. Injective Pattern Counting (`DTH`, `RAIN`) and Subdivision Error-Factor Sign

- **Compiled source**: Properties 7–8 (`\label{property local embeddings}`, L460–477) and Section 5 (L852–978).
- **Statement discrepancies**:
  1. Literal injective homomorphism counting (`HasDegTwoHom`) and injective rainbow embedding
     counting (`HasRainbowEmbeddings`) up to $|V(G)| \le 2^{n/2}$ (or arbitrary finite graphs $G$)
     fail on `innerProdBool 2` ($n = 4$), which satisfies `HasExactBalancedInfluences` and
     `HasLocalStrongRegularity` at all ranks: $K_{2, 3}$ has zero injective bipartite homomorphisms
     into $BC(IP_2)$ (`not_hasDegTwoHom_innerProdBool_two`, `not_quasiRandomImplies_lsr_degTwoHom`),
     and $2 K_2$ has injective rainbow embedding density $7/30 \neq 1/4$ in $RHG(2, IP_2)$
     (`rainbowEmbFixedVert_twoDisjointEdges_innerProdBool_two`,
     `not_hasRainbowEmbeddings_innerProdBool_two`, `not_quasiRandomImplies_inf_rainbowEmbeddings`).
  2. In the proof of `DTH → RAIN` (L930, L971–973), the denominator bound writes
     $(5/2 + \widehat{f}(0))^{-|E(G)|}$, whereas the multinomial identity sums to
     $1 + 2q + 2p = 5/2 - 2\widehat{f}(0)$ (`one_add_two_cayleyQ_add_two_cayleyP`). For
     $f = -IP_2$, the ratio $(5/2 + \widehat{f}(0))^{-1}(1 + 2q + 2p)$ equals $4/3 > 1$
     (`subdiv_error_ratio_neg_innerProdBool_two`).
- **Formalization**: Formalized in both the bounded-pattern asymptotic regime (`HasBoundedDegTwoHom`,
  `HasBoundedRainbowEmbeddings`, `asymptoticQREquiv_eight_properties`) and the all-maps regime
  (`HasAllMapsDegTwoHom`, `HasAllMapsRainbowEmbeddings`) using the corrected factor
  $(5/2 - 2\widehat{f}(0))^{-|E(G)|}$ (`HasDegTwoHom.rainbowEmbFixedVert_sub_lt` and
  `HasBoundedDegTwoHom.hasBoundedRainbowEmbeddings` in
  [CombinatorialEquivalence.lean](Papers/arxiv_2209_03573/CombinatorialEquivalence.lean)).

### 5. Quantitative Bounds and Side Conditions in Sections 4 and 7

- **Compiled source**: Theorems 4.2, 4.3, 4.4, and 4.6, Lemma 7.1, and proofs in Section 7
  (L563–636, L1066–1195).
- **Statement discrepancies**:
  1. **Rank guard $d \le n$ (Theorems 4.2–4.3 / Lemma 7.1, L1067)**: `INF(d, ε)` bounds
     `|γ| ≤ d`, so Parseval on $\mathbb{F}_2^n$ controls all coefficients up to $\min(d, n)$; for
     $d > n$ the bound $\sqrt{2^{-d} + 2\varepsilon}$ fails on $IP_2$ at $n = 4$, $d = 6$
     (`counterexample_inf_gt_dim_not_isRRegular`).
  2. **Factor $2\varepsilon$ (Theorem 4.3, L585, L1120)**: `INF(d, ε)` implies
     $(\sqrt{2^{-d} + 2\varepsilon}, d)$ $\mathbb{R}$-regularity (`HasBalancedInfluences.isRRegular_two_mul`)
     rather than $\sqrt{2^{-d} + \varepsilon}$, shown sharp by `threeSetBool` at $n = 3$, $d = 3$,
     $\varepsilon = 9/32$ (`counterexample_thm43_missing_two_eps`).
  3. **Quadratic $U^2$ comparison (Theorem 4.2 & L564, L581, L1109)**: $(\varepsilon, n)$
     $\mathbb{R}$-regularity yields $(\sqrt{\varepsilon}, 1)$ $\mathbb{F}_2$-regularity
     (`IsRRegular.isF2Regular_sqrt`), and `INF(d, ε)` yields $((2^{-d} + 2\varepsilon)^{1/4}, 1)$
     $\mathbb{F}_2$-regularity (`HasBalancedInfluences.isF2Regular_rpow_quarter`); both missing roots
     fail on `innerProdBool 2` (`isRRegular_innerProdBool_two_not_isF2Regular`,
     `counterexample_thm42_missing_fourth_root`).
  4. **Sign and exponent in Theorem 4.4 (`\label{thm relation to Z/2^nZ regularity}`, L604 vs L1168,
     L1184–1194)**: line 604 writes $k = -C_0 \ln(1/\varepsilon)$, which is strictly negative for
     $0 < \varepsilon < 1$ and $C_0 > 0$ (`counterexample_sign_typo_thm44`), and line 1189
     (applying Lemma 7.5 to the dimension-$(n - k)$ expectation in line 1184) writes exponent $k$
     rather than $|\gamma| = n - k$ (`counterexample_fixed_weight_cyclicRegular` shows that
     weight $1$, i.e. $k = n - 1$, yields cyclic Fourier norm $1$ at frequency $2^{n-1}$). Setting
     prefix weight $m = \lceil 16 \ln(1/\varepsilon) \rceil + 2$ yields $\varepsilon$-cyclic
     regularity while failing $(\delta, d)$ $\mathbb{R}$-regularity
     (`isCyclicRegular_prefixOnesVec_and_not_isRRegular`,
     `exists_consts_cyclicRegular_not_isRRegular` in [CyclicRegularity.lean](Papers/arxiv_2209_03573/CyclicRegularity.lean)).
  5. **Baseline term, $1 - \delta$ parameter, and $(1 - \delta)^{n-1}$ exponent in Theorem 4.6
     (L633–636, L1126–1148)**: converting `HasSpectralDiscrepancy d η` into $(\varepsilon, 1 - \delta)$
     small stable influences requires the $2^{-d}$ spectral-mass baseline (yielding
     $\mathrm{Inf}_i^{1 - \delta}[f] < (2^{-d} + \eta)(2 - \delta)^{d - 1}$;
     `counterexample_thm45_missing_two_neg_d` witnesses that `innerProdBool 2` violates
     `HasSmallStableInfluences (1 / 8) (1 / 2)`), uses stability parameter $1 - \delta$
     (`hasSmallStableInfluences_of_hasSpectralDiscrepancy`), and for $\chi_{\mathbf{1}}$
     (`allOnesVec`) gives $\mathrm{Inf}_i^{1 - \delta}[\chi_{\mathbf{1}}] = (1 - \delta)^{n - 1}$
     rather than $(1 - \delta)^n$ (`counterexample_thm45_allOnes_exponent`).
- **Lean verification**: Items 1–3 and 5 in [ExtantRegularity.lean](Papers/arxiv_2209_03573/ExtantRegularity.lean); Item 4 in
  [CyclicRegularity.lean](Papers/arxiv_2209_03573/CyclicRegularity.lean).

### 6. Linear Code Parameters in Example 6.2 and Remark 6.3

- **Compiled source**: Example 6.2 (`\label{ex Hamming code}`, L1004–1014) and Remark 6.3
  (`\label{ex IP and Hamming}`, L1058–1063).
- **Statement discrepancies**:
  1. Example 6.2 calls the displayed $4 \times 8$ parity-check matrix the $[7, 4]$-Hamming code;
     its kernel is actually the $[8, 4, 4]$ extended binary Hamming code (`extendedHamming4x8Code`,
     `hammingMinDist_extendedHamming4x8Code`), while `TauCeti.binaryHammingCode 3` is $[7, 4, 3]$.
  2. Remark 6.3 prints $[2^r, 2^r - r - 1, 3]$ before an $r \times (2^r - 1)$ matrix (actual
     codeword length $2^r - 1$, formalized as `finBinaryHammingCode r`), and writes
     $(f * f)(x) = -1$ on $\mathcal{C}$ and $1$ outside $\mathcal{C}$, whereas $(f * f)(0) = 1$
     (`not_boolConv_self_eq_neg_one_ite`). The actual self-convolution is the $[x \in \mathcal{C}]$
     indicator (`boolConv_hammingInnerProdFun`), matching Section 8 (L1203, L1209).
- **Lean verification**: [Constructions.lean](Papers/arxiv_2209_03573/Constructions.lean).

## Source & Attribution

- **Title**: *Quasi-Random Influences of Boolean Functions*
- **Author(s)**: Fan Chung, Nicholas Sieger
- **Copyright**: Copyright © 2022 Fan Chung, Nicholas Sieger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.03573 (`arXiv:2209.03573v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Open conjecture (conditional theorem)**: Conjecture 8.3 is defined once in
  `PaperLib/Combinatorics/BooleanFunction/CyclicRegularity.lean` as
  `BooleanFunction.LowDegreeImpliesCyclicRegularityConjecture` and bridged to the paper's notation
  by `lowDegreeImpliesCyclicRegularityConjecture_iff`. The conditional implication from spectral
  discrepancy to cyclic regularity is proved in
  `isCyclicRegular_of_hasSpectralDiscrepancy_of_conjecture` under an explicit hypothesis
  `(hconj : BooleanFunction.LowDegreeImpliesCyclicRegularityConjecture)`.
- **Statement discrepancies**: where a definition or quantitative bound in `arXiv:2209.03573v1` has a
  minor misstatement or missing side condition (e.g., `u ≠ v` in `LSR`, bounded-pattern/all-maps
  counting in `DTH` and `RAIN`, `2 ≤ m` for bent inner-product codimension, `d ≤ n` and sharp
  fourth-root/`2ε`/baseline constants in Section 4, and the amended exponent in Theorem 4.4), both
  a compiling counterexample to the literal wording and the amended statement are formalized and
  documented in `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2209_03573.lean](Papers/arxiv_2209_03573/): umbrella module re-exporting all paper
  modules below.
- [Defs.lean](Papers/arxiv_2209_03573/Defs.lean): Walsh–Fourier transform, convolution, directional influences, spectral
  sampling, subcube restrictions, Hamming geometry (`TauCeti.hammingBall`), Figure 1, and bent
  functions (`BooleanFunction.IsBentFunction`).
- [GraphModels.lean](Papers/arxiv_2209_03573/GraphModels.lean): bipartite Cayley graphs $BC(f)$, bipartite homomorphism
  densities on `BipartiteGraph`, edge-colored multigraphs, rainbow Hamming graphs $RHG(k, f)$,
  Figure 2 (`card_edgeFinset_bipartiteCayleyGraph_xorTwo`), and Figure 3 / Remark 3.1.
- [QuasiRandomProperties.lean](Papers/arxiv_2209_03573/QuasiRandomProperties.lean): Section 3 quasi-random properties (`INF`,
  `SD`, `RF`, `RC`, `RI`, `LSR`, `DTH`, `RAIN`), bounded-pattern and all-maps variants, and
  uniform/asymptotic Chung–Graham–Wilson implication and equivalence relations.
- [AnalyticEquivalence.lean](Papers/arxiv_2209_03573/AnalyticEquivalence.lean): analytic equivalence cycle
  `INF ⇔ SD ⇔ RF ⇔ RC ⇔ RI`, `RC → LSR`, `INF → LSR`, and `LSR` counterexamples.
- [CombinatorialEquivalence.lean](Papers/arxiv_2209_03573/CombinatorialEquivalence.lean): `LSR → INF`, injective-vs-all-maps
  total-variation bounds, `LSR →_asymp BoundedDTH`, subgraph multinomial expansion, `DTH → RAIN`,
  `RAIN → INF`, uniform 6-property equivalence (`quasiRandomEquiv_six_properties`), asymptotic
  8-property equivalence (`asymptoticQREquiv_eight_properties`), and literal `DTH`/`RAIN`
  counterexamples.
- [Constructions.lean](Papers/arxiv_2209_03573/Constructions.lean): parity-check bent composition, `[8, 4, 4]` extended
  Hamming matrix and `[2^r - 1, 2^r - 1 - r, 3]` binary Hamming code (`TauCeti.binaryHammingCode`),
  explicit rank-separation family (`exists_quasirandom_rank_separation`), and solutions to the
  Section 8 code-autocorrelation questions (`hasCodeAutocorrelation_iff_exists_bent`).
- [CyclicRegularity.lean](Papers/arxiv_2209_03573/CyclicRegularity.lean): $(\varepsilon, d)$ $\mathbb{R}$-regularity,
  cyclic $\mathbb{Z}/2^n\mathbb{Z}$-regularity, Chung–Graham dyadic parity separation (repaired
  Theorem 4.4, Lemma 7.5), and Conjecture 8.3.
- [ExtantRegularity.lean](Papers/arxiv_2209_03573/ExtantRegularity.lean): Boolean Gowers norms (`AddCommGroup.gowersNorm`),
  $\mathbb{F}_2$-regularity, $U^2$ fourth-moment equivalence, $\|IP_m\|_{U^3} = 1$,
  coordinate-projection lifts (`liftFirstCoords`), $\rho$-stable influences, and Section 4/7
  comparisons with Figure 5 / Figure 6 relations.
- `## Formalization Notes`: detailed account of statement discrepancies in `arXiv:2209.03573v1` and
  the corresponding formal counterexamples and repairs.

Reused library module added for paper-independent cyclic Fourier theory:

- `PaperLib/Combinatorics/BooleanFunction/CyclicRegularity.lean`: binary expansion equivalence
  `BooleanFunction.zmodTwoPowEquivBitVec`, cyclic Fourier transform and regularity, Chung–Graham
  dyadic parity correlation decay, Walsh–Fourier bridges, and
  `BooleanFunction.LowDegreeImpliesCyclicRegularityConjecture`.
