# Exact Results for the Order Picking Time Distribution Under Return Routing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Tim Engels, Ivo Adan, Onno Boxma, Jacques Resing
- **Title**: *Exact results for the order picking time distribution under return routing*
- **Source**: `arXiv:2207.12695v1` (2022-07-26; published in *Operations Research Letters*, DOI `10.1016/j.orl.2023.02.003`, `OR_letters_revisit.tex`)
- **Lean umbrella**: `Papers.arxiv_2207_12695` (`Papers/arxiv_2207_12695.lean`)

## Formalization Notes

The notes below record two statement discrepancies in Section 3.3 of `arXiv:2207.12695v1`
(*Exact results for the order picking time distribution under return routing*, by Tim Engels,
Ivo Adan, Onno Boxma, and Jacques Resing; `OR_letters_revisit.tex`),
together with their amended statements and concrete counterexamples formalized in
`Papers/arxiv_2207_12695/RandomStorage.lean`.

---

### 1. Expected Order Picking Time Under Single-Block Random Storage

- **Source location**: `arXiv:2207.12695v1`, Section 3.3, Note following
  Lemma 3.4 (`OR_letters_revisit.tex`, lines 373–376).
- **Printed statement**:
  $$\mathbb{E}[T] = \frac{2 l k^2}{v \lambda}\Bigl[1 - \exp\Bigl(-\frac{\lambda}{k}\Bigr)\Bigr] + \frac{2 w_a}{v}\Bigl[k - \frac{1 - \exp(-\lambda)}{1 - \exp(-\lambda / k)}\Bigr].$$
- **Note**:
  Under the single-block return-routing model of Section 2 (`\eqref{eq:Ret_Ti}` and
  `\eqref{eq:Ret_T_1}`) and the random storage policy ($p_i = 1 / k$, $F_i(x) = x$ on $[0, 1]$),
  each aisle pick count follows $N_i \sim \mathrm{Poisson}(\lambda / k)$ with expected furthest
  fractional depth
  $$\mathbb{E}[A_i] = \int_0^1 \bigl(1 - \exp(-(\lambda / k)(1 - x))\bigr)\, \mathrm{d}x = 1 - \frac{k}{\lambda}\Bigl[1 - \exp\Bigl(-\frac{\lambda}{k}\Bigr)\Bigr],$$
  and expected total item pick time $\mathbb{E}\bigl[\sum_{m=1}^M P_m\bigr] = \lambda \mathbb{E}[P]$.
  Evaluating $-\left.\frac{\mathrm{d}}{\mathrm{d}s}\right|_{s=0^+} \mathbb{E}[\exp(-s T)]$ (or
  integrating $T$ directly) yields
  $$\mathbb{E}[T] = \lambda \mathbb{E}[P] + \frac{2 l k}{v} - \frac{2 l k^2}{v \lambda}\Bigl[1 - \exp\Bigl(-\frac{\lambda}{k}\Bigr)\Bigr] + \frac{2 w_a}{v}\Bigl[k - \frac{1 - \exp(-\lambda)}{1 - \exp(-\lambda / k)}\Bigr].$$
  In the displayed equation of the Note, the expected item-picking term $\lambda \mathbb{E}[P]$ is
  omitted, and the within-aisle travel term $\frac{2 l k}{v} - \frac{2 l k^2}{v \lambda}[1 - \exp(-\lambda / k)]$
  is written as $+\frac{2 l k^2}{v \lambda}[1 - \exp(-\lambda / k)]$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2207_12695.expected_singleBlockTotalTime_ne_paperNoteFormula_section4`
    disproves the printed formula on the Section 4 single-block benchmark ($k = 15$, $l = 20$,
    $w_a = 2.5$, $v = 0.83$, $\lambda = 10$, $P \sim \mathrm{Exp}(1/5)$) realized on
    `canonicalOrderMeasure`.
  - `Papers.arxiv_2207_12695.expected_singleBlockTotalTime_ne_paperNoteFormula_zeroPickTime`
    disproves the printed formula under the same Section 4 warehouse parameters even when
    $P \equiv 0$ ($\mu_P = \delta_0$, $\mathbb{E}[P] = 0$).
- **Amended statements in Lean**:
  - `Papers.arxiv_2207_12695.expected_singleBlockTotalTime_randomStorage` proves the exact
    expectation formula above for all $k > 0$, $\lambda > 0$, $v \ne 0$, and integrable nonnegative
    pick-time distributions $\mu_P$.
  - `Papers.arxiv_2207_12695.hasDerivWithinAt_lst_singleBlockTotalTime_zero` proves that the
    right-derivative of $s \mapsto \mathbb{E}[\exp(-s T)]$ at $s = 0$ on $[0, \infty)$ equals
    $-\mathbb{E}[T]$.

---

### 2. Parameter Substitution for 2-Block Random Storage

- **Source location**: `arXiv:2207.12695v1`, Section 3.3, paragraph
  following the Note (`OR_letters_revisit.tex`, lines 378–379).
- **Printed statement**:
  States that in the 2-block warehouse under random storage ($p_{i,j} = 1 / (2k)$, $F_{i,j}(x) = x$),
  relation `\eqref{eq:Return_Random}` holds with $\psi_{T_i}(\cdot)$ given by the square of
  expression `\eqref{eq:Return_Random_Ti}` with $k$ replaced by $2k$ and $w_a$ replaced by
  $w_a / 2$.
- **Note**:
  In the 2-block warehouse, the middle cross-aisle divides each aisle of length $l$ into two
  sub-aisles of length $l / 2$. As noted in the proof of Theorem 3.3 (`OR_letters_revisit.tex`,
  line 325), each sub-aisle transform $\psi_{T_{i,j}}(s)$ in `\eqref{eq:Return2_Ti}` corresponds to
  the single-block expression with $(k, w_a, l)$ replaced by $(2k, w_a / 2, l / 2)$. Replacing only
  $k \mapsto 2k$ and $w_a \mapsto w_a / 2$ in `\eqref{eq:Return_Random_Ti}` while leaving $l$
  unchanged yields sub-aisles of length $l$ (doubling the vertical travel terms from $l s / v$ and
  $2 l k s$ to $2 l s / v$ and $4 l k s$), which strictly underestimates
  $\psi_{T_{i,1}}(s)\psi_{T_{i,2}}(s)$ for all $s > 0$ when $k > 0$, $l > 0$, $v > 0$, and
  $\lambda > 0$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2207_12695.twoBlockRandomAisleLST_gt_unscaledLength` proves the strict
    inequality $(\psi^{\text{1-block}}(s; 2k, w_a/2, l))^2 < \psi_{T_{i,1}}(s)\psi_{T_{i,2}}(s)$
    for all $k > 0$, $l > 0$, $v > 0$, $\lambda > 0$, $s > 0$, and nonnegative pick-time probability
    measures $\mu_P$.
  - `Papers.arxiv_2207_12695.twoBlockRandomAisleLST_ne_unscaledLength_section4` specializes
    this refutation to the Section 4 2-block benchmark ($k = 15$, $l = 20$, $w_a = 2.5$,
    $v = 0.83$, $\lambda = 10$, $P \sim \mathrm{Exp}(1/5)$, $s = 1$).
- **Amended statements in Lean**:
  - `Papers.arxiv_2207_12695.twoBlockSubAisleLST_randomStorage_eq_singleBlock` and
    `Papers.arxiv_2207_12695.twoBlockRandomAisleLST_eq_sq` prove that
    $\psi_{T_{i,1}}(s)\psi_{T_{i,2}}(s)$ equals the square of the single-block random-storage aisle
    transform under $(k, w_a, l) \mapsto (2k, w_a / 2, l / 2)$.
  - `Papers.arxiv_2207_12695.lst_twoBlockTotalTime_randomStorage` proves relation
    `\eqref{eq:Return_Random}` for the 2-block warehouse with this squared $(2k, w_a / 2, l / 2)$
    aisle factor.

## Source & Attribution

- **Title**: *Exact results for the order picking time distribution under return routing*
- **Author(s)**: Tim Engels, Ivo Adan, Onno Boxma, Jacques Resing
- **Copyright**: Copyright © 2022 Tim Engels, Ivo Adan, Onno Boxma, Jacques Resing (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.12695 (`arXiv:2207.12695v1`); DOI: https://doi.org/10.1016/j.orl.2023.02.003 (*Operations Research Letters*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This directory contains a Lean 4 formalization of `arXiv:2207.12695v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or unproven assumptions.

The formalization covers all mathematical models, probabilistic derivations, lemmas, theorems,
storage-policy specializations, and concrete warehouse benchmark parameters in Sections 2–4 of
`arXiv:2207.12695v1`:

1. **Measure-theoretic warehouse and arrival model (Section 2)**:
   - General storage policies (`StoragePolicy`) over finite sub-aisle index sets (`Fin k` for
     single-block warehouses and `Fin k × Fin 2` for 2-block warehouses), assigning sub-aisle
     selection probabilities $p_i$ (or $p_{i,j}$) and arbitrary probability distributions on
     $[0, 1]$ (continuous, discrete, or mixed) with conditional CDFs $F_i(x)$ (`StoragePolicy.locCDF`).
   - Poisson order arrival processes (`IsOrderArrivalProcess`) on an arbitrary probability space
     $(\Omega, \mathcal{F}, P)$, together with a concrete product-measure construction
     (`CanonicalOrderSpace`, `canonicalOrderMeasure`, `isOrderArrivalProcess_canonical`).
   - Return-routing sub-aisle counts $N_i$, furthest fractional pick locations $A_i$, rightmost
     active aisle $k^+$ (`furthestAisle`), per-aisle picking time contributions $T_i$, and total
     order picking times $T$ (`singleBlockAisleTime`, `singleBlockTotalTime`, `twoBlockAisleTime`,
     `twoBlockTotalTime`).
2. **Poisson thinning and sub-aisle transforms (Section 3)**:
   - Multinomial conditional count distribution for fixed order sizes
     (`hasLaw_card_filter_subAisle_multinomial`) and mutual independence plus Poisson-thinning joint
     distribution of the full sub-aisle triples $(N_i, A_i, \sum_{m=1}^{N_i} P_m)$ across all
     sub-aisles (`iIndepFun_subAisleTriple`, `hasLaw_subAisleTriple`, `hasLaw_subAisleCount`).
   - Conditional order-statistic CDF $\mathbb{P}(A_i \le x \mid N_i = n) = F_i(x)^n$
     (`cond_furthestPickLoc_le`) and `[0, 1]` Fubini–Stieltjes integration by parts
     (`rvLST_eq_exp_neg_add_integral_cdf`).
3. **Single-block and 2-block return-routing LSTs (Sections 3.1 and 3.2)**:
   - Lemma 3.1 (`prob_furthestAisle_singleBlock`,
     `condLST_singleBlockAisleTime_of_lt_furthestAisle`,
     `condLST_singleBlockAisleTime_of_eq_furthestAisle`,
     `condLST_singleBlockAisleTime_of_eq_furthestAisle_eq_cond_lt`).
   - Theorem 3.2 (`lst_singleBlockTotalTime`) for single-block warehouses and Theorem 3.3
     (`lst_twoBlockTotalTime`) for 2-block warehouses.
4. **Random and class-based storage policies and Section 4 benchmarks (Sections 3.3 and 4)**:
   - Lemma 3.4 (`singleBlockAisleSubLST_randomStorage`, `lst_singleBlockTotalTime_randomStorage`)
     together with explicit evaluations at both removable singularities.
   - Right-derivative of the total order picking time LST at $s = 0$
     (`hasDerivWithinAt_lst_singleBlockTotalTime_zero`), repaired first-moment formula under
     single-block random storage (`expected_singleBlockTotalTime_randomStorage`), and repaired
     2-block random storage parameter scaling (`twoBlockSubAisleLST_randomStorage_eq_singleBlock`,
     `lst_twoBlockTotalTime_randomStorage`); see `## Formalization Notes` for details and counterexamples.
   - General $Q$-class continuous storage layouts (`ClassBasedLayout`), piecewise-linear conditional
     CDFs (`ClassBasedLayout.toStoragePolicy_locCDF_of_mem_Icc`), 2-class formulas
     (`twoClassLayout_prob`, `twoClassLayout_locCDF`), analytical class-by-class integral evaluation
     (`classBased_aisleIntegral_eq_sum`), mirrored 2-block policies (`mirroredTwoBlockPolicy`), and
     concrete instantiations of the Section 4 15-aisle single-block and 2-block benchmarks with
     $P \sim \mathrm{Exp}(1/5)$ (`section4ThreeClassLayout`,
     `lst_singleBlockTotalTime_section4ThreeClass`, `lst_twoBlockTotalTime_section4ThreeClass`).

**Scope note on Section 4**: Section 4's concrete warehouse parameters ($k = 15$, $l = 20$,
$w_a = 2.5$, $v = 0.83$, $\lambda = 10$, $P \sim \mathrm{Exp}(1/5)$, random storage, and $50/30/20\%$
3-class storage) are formalized and proved to satisfy all model hypotheses; the empirical density
curves obtained via Abate–Whitt numerical Fourier-series Laplace inversion (Figure 3) and the
informal commentary on normal approximation are numerical illustrations rather than formal theorems
in the source paper.

## Section-to-Module Mapping

| Paper section / item | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2: storage policies, Poisson arrival model, LSTs | `Papers/arxiv_2207_12695/Model.lean` | `StoragePolicy`, `StoragePolicy.locCDF`, `StoragePolicy.itemLocMeasure`, `IsOrderArrivalProcess`, `canonicalOrderMeasure`, `laplaceStieltjes`, `rvLST` |
| Section 2.1: return routing | `Papers/arxiv_2207_12695/Routing.lean` | `subAisleCount`, `furthestPickLoc`, `subAislePickTimeSum`, `furthestAisle`, `singleBlockAisleTime`, `singleBlockTotalTime`, `twoBlockAisleTime`, `twoBlockTotalTime` |
| Section 3: Poisson thinning & order statistics | `Papers/arxiv_2207_12695/PoissonThinning.lean` | `hasLaw_card_filter_subAisle_multinomial`, `iIndepFun_subAisleTriple`, `hasLaw_subAisleTriple`, `cond_furthestPickLoc_le`, `rvLST_eq_exp_neg_add_integral_cdf` |
| Section 3.1: single-sub-aisle transforms & moments | `Papers/arxiv_2207_12695/SubAisleLST.lean` | `subAisleLSTFormula`, `rvLST_indicator_subAisleCount`, `integral_furthestPickLoc`, `integral_subAislePickTimeSum` |
| Section 3.1: single-block LST | `Papers/arxiv_2207_12695/SingleBlockLST.lean` | `singleBlockAisleSubLST`, `prob_furthestAisle_singleBlock`, `condLST_singleBlockAisleTime_of_lt_furthestAisle`, `condLST_singleBlockAisleTime_of_eq_furthestAisle`, `lst_singleBlockTotalTime`, `integral_singleBlockTotalTime` |
| Section 3.2: 2-block LST | `Papers/arxiv_2207_12695/TwoBlockLST.lean` | `twoBlockSubAisleLST`, `prob_furthestAisle_twoBlock`, `condLST_twoBlockAisleTime_of_lt_furthestAisle`, `condLST_twoBlockAisleTime_of_eq_furthestAisle`, `lst_twoBlockTotalTime` |
| Section 3.3 & Section 4: random storage & first moment | `Papers/arxiv_2207_12695/RandomStorage.lean` | `randomStoragePolicy`, `singleBlockAisleSubLST_randomStorage`, `lst_singleBlockTotalTime_randomStorage`, `hasDerivWithinAt_lst_singleBlockTotalTime_zero`, `expected_singleBlockTotalTime_randomStorage`, `twoBlockRandomStoragePolicy`, `lst_twoBlockTotalTime_randomStorage` |
| Section 3.3 & Section 4: class-based storage & 3-class benchmarks | `Papers/arxiv_2207_12695/ClassBasedStorage.lean` | `ClassBasedLayout`, `ClassBasedLayout.toStoragePolicy_locCDF_of_mem_Icc`, `twoClassLayout_prob`, `twoClassLayout_locCDF`, `classBased_aisleIntegral_eq_sum`, `mirroredTwoBlockPolicy`, `section4ThreeClassLayout` |
