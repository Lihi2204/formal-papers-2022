# Formalization of `arXiv:2202.03166v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer strictly to the compiled text of Ivan Chajda and Helmut Länger, *Filters and
ideals in pseudocomplemented posets*, `arXiv:2202.03166v1`
(`main.tex`). All Lean declaration names below reside in
`namespace Papers.arxiv_2202_03166`.

### 1. Downward/upward directedness vs. downward/upward closure (lines 89–90 and Lemma 1(i), line 108)

- **Compiled source location (`arXiv:2202.03166v1`)**: `main.tex`,
  lines 89–90 and Lemma 1(i) (line 108; invoked in Corollary 2, line 159).
- **Note**: Lines 89–90 remark that every ideal of a poset $\mathbf{P}$ is "down directed"
  and every filter is "up-directed", and Lemma 1(i) states that $I \subseteq P$ is "down-directed"
  if and only if $P \setminus I$ is "up-directed". In the proof of Corollary 2 (line 159), this is
  used to pass between downward closure of $I$ ($x \in I \implies (x] \subseteq I$) and upward
  closure of $P \setminus I$ ($x \in P \setminus I \implies [x) \subseteq P \setminus I$). Under
  the standard order-theoretic definition of downward/upward directedness (`DirectedOn (· ≥ ·)` and
  `DirectedOn (· ≤ ·)`), neither statement holds in general: a poset ideal need not be downward
  directed when $P$ lacks a bottom element, and a downward-directed subset $I$ need not have an
  upward-directed complement $P \setminus I$.
- **Compiling counterexamples**:
  - `exists_poset_ideal_not_directedOn_ge` (`PosetIdealsFilters.lean`): the finite poset
    $\{x \in \mathrm{Bool} \times \mathrm{Bool} \mid x \neq (\mathrm{false}, \mathrm{false})\}$
    has principal ideal $(\top]$ containing both $(\mathrm{true}, \mathrm{false})$ and
    $(\mathrm{false}, \mathrm{true})$ with no common lower bound.
  - `exists_poset_subset_directedOn_ge_not_directedOn_le_compl` (`PosetIdealsFilters.lean`) and
    `fig1_erratum_directedOn_compl` (`Examples.lean`): on `Bool × Bool` (with
    $I = \{(\mathrm{false}, \mathrm{false}), (\mathrm{true}, \mathrm{true})\}$) and on the paper's
    Figure 1 poset `Fig1Poset` (with $I = \{0, 1\}$), $I$ is downward directed (`DirectedOn
    (· ≥ ·) I`) while $P \setminus I$ fails upward directedness (`¬ DirectedOn (· ≤ ·) Iᶜ`).
- **Amended statements**: `isLowerSet_iff_isUpperSet_compl` and
  `forall_Iic_subset_iff_forall_Ici_subset_compl` (`PosetIdealsFilters.lean`) formalize the exact
  complementation equivalence between downward closure of $I$ and upward closure of $Iᶜ$.

### 2. Quantifier domain in the definition of prime filter (line 99)

- **Compiled source location (`arXiv:2202.03166v1`)**: `main.tex`,
  line 99.
- **Note**: Line 99 defines a filter $F$ of $\mathbf{P}$ to be prime if it is proper and
  "$a, b \in F$ and $U(a, b) \subseteq F$ together imply $a \in F$ or $b \in F$" (unlike line 93
  for prime ideals, which writes $a, b \in P$). Quantifying over $a, b \in F$ makes the implication
  vacuously true for every proper filter and contradicts Corollary 3 (lines 164–171) as well as the
  paper's own enumeration of prime filters of Figure 1 on line 226 (which excludes $[b)$).
- **Compiling counterexamples**:
  - `exists_poset_pfilter_proper_forall_mem_upperCone_not_isPrime` (`PosetIdealsFilters.lean`) on
    `Bool × Bool` with $F = [(\mathrm{true}, \mathrm{true}))$.
  - `fig1_erratum_primeFilter_bound_in_F` (`Examples.lean`) on the Figure 1 poset `Fig1Poset` with
    $F = [b)$: $F$ is proper and satisfies the $a, b \in F$ condition trivially, yet
    $P \setminus F = \{0, a, c\}$ is not an ideal and $F$ is not prime.
- **Amended statements**: `PFilter.IsConePrime` (`PosetIdealsFilters.lean`) quantifies over all
  $a, b \in P$, yielding the exact equivalence `PFilter.isConePrime_iff_isPrime` and Corollary 3
  (`PFilter.isConePrime_tfae`, `Ideal.conePrimeComplEquiv`).

### 3. Top-element notation in Example 11 on $\mathbb{N} \cup \{\infty\}$ (lines 298–304)

- **Compiled source location (`arXiv:2202.03166v1`)**: `main.tex`,
  Example 11 (lines 298–304; also $B(\mathbf{P}) = \{0, 1\}$ on line 312).
- **Note**: On $P := \mathbb{N} \cup \{\infty\}$ with its usual total order, lines 298–303
  write $0^* := 1$ (using the paper's standing symbol $1 := 0^*$ for the greatest element of
  $\mathbf{P}$), whereas lines 311–312 simultaneously use $1$ for the natural number $1 \in
  \mathbb{N}$ in $[1)$ and $D(\mathbf{P}) = [1)$ (and line 457 writes the $*$-ideals as $(0]$ and
  $(\infty]$). Under the intended carrier $\mathbb{N} \cup \{\infty\}$, the pseudocomplement of $0$
  must be $\infty$ (`⊤ : WithTop ℕ`), not the natural number $1 \in \mathbb{N}$.
- **Compiling counterexample**: `withTop_nat_printed_compl_not_pseudocomplement` (`Examples.lean`)
  verifies on `WithTop ℕ` that `lowerCone 0 ⊤ = {0}`, `¬ (⊤ ≤ (1 : WithTop ℕ))`,
  `¬ IsPseudocomplement (0 : WithTop ℕ) 1`, and `(1ᶜ)ᶜ = ⊤ ≠ 1`.
- **Amended statements**: `withTop_nat_compl_eq` (`xᶜ = if x = 0 then ⊤ else 0`),
  `withTop_nat_booleanSet` (`booleanSet (WithTop ℕ) = {0, ⊤}`), and `withTop_nat_isStarIdeal_iff`
  (`Examples.lean`).

### 4. Missing primality hypothesis in Corollary 25 (lines 582–588)

- **Compiled source location (`arXiv:2202.03166v1`)**: `main.tex`,
  Corollary 25 (lines 582–588).
- **Note**: Corollary 25 states that a proper filter of a pseudocomplemented poset satisfies
  the $*$-condition if and only if it contains all dense elements, citing Theorem 19(iv)
  (line 508) and Lemma 24 (line 575). Lemma 24 shows that a proper
  filter satisfying the $*$-condition is a *prime* filter containing all dense elements, while
  Theorem 19(iv) establishes the converse assuming that the filter is *prime*. Without primality, a
  proper filter containing all dense elements need not satisfy the $*$-condition.
- **Compiling counterexamples**:
  - `exists_proper_pfilter_denseSet_subset_not_isStarPartition` (`StarCondition.lean`) on
    `Bool × Bool` with $F = [(\mathrm{true}, \mathrm{true}))$.
  - `fig2_erratum_proper_denseSet_subset_not_isStarPartition` (`Examples.lean`) on the Figure 2
    poset `Fig2Poset` with $F = [c) = D(\mathbf{P})$: $[c)$ is proper and contains all dense
    elements, yet neither $a$ nor $a^* = b$ belongs to $[c)$.
- **Amended statements**: `PFilter.IsPrime.isStarPartition_iff_denseSet_subset` (prime filters) and
  `PFilter.IsProper.isStarPartition_iff_isPrime_and_denseSet_subset` (proper filters) in
  `StarCondition.lean`.

### Minor Editorial Notes (Non-Blocking)

The following typographical slips in `arXiv:2202.03166v1` affect only a proof step or example text
and do not alter the stated theorems:
- **Line 256 (proof of Lemma 7)**: "If $e \in P$" should read "If $e \in I$".
- **Line 290 (Example 10)**: "since $c, d \in D(\mathbf{P})$, but $L(c, d) \cap
  D(\mathbf{P}) = \emptyset$" should read $d, e \in D(\mathbf{P})$ and $L(d, e) \cap
  D(\mathbf{P}) = \emptyset$ (witnessed by `fig1_c_notMem_denseSet` and
  `fig1_lowerCone_d_e_inter_denseSet`).
- **Line 406 (proof of Lemma 13(i))**: "$x \in F^*$ for all $x \in P$" should read
  "$x \in F_*$ for all $x \in P$".

## Source & Attribution

- **Title**: Filters and ideals in pseudocomplemented posets
- **Authors**: Ivan Chajda and Helmut Länger
- **Source**: `arXiv:2202.03166v1` ([https://arxiv.org/abs/2202.03166](https://arxiv.org/abs/2202.03166)),
  `main.tex`
- **Copyright**: Copyright © 2022 Ivan Chajda and Helmut Länger (retained under the Creative Commons
  Attribution 4.0 International license)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without
  warranties of any kind, as set out in Section 5 of CC BY 4.0.
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2202_03166/` and
  `Papers/arxiv_2202_03166.lean`, together with `README.md`, constitute an
  AI-generated formalization adapted from the source preprint.
- **Non-Endorsement**: Neither the original authors nor the licensors endorse this adaptation or
  make any claim regarding its correctness.

## Scope

- **Umbrella**: `Papers.arxiv_2202_03166` (`Papers/arxiv_2202_03166.lean`).
- **Statement clarifications**: Where literal source wording omits a standing hypothesis or contains
  a quantifier typo (downward closure vs. `DirectedOn` in Lemma 1(i), the `a, b ∈ F` quantifier typo
  in the prime filter definition, the `0*` notation collision in Example 11 on `ℕ ∪ {∞}`, and the
  omitted primality hypothesis in Corollary 25), the formalized statements carry the sound hypotheses
  while compiling counterexamples on the paper's posets document the exact boundaries in
  `## Formalization Notes`.

## Module Architecture

All declarations are isolated inside `namespace Papers.arxiv_2202_03166`:

| Module | Scope (`main.tex`) |
|:--- |:--- |
| `PosetIdealsFilters.lean` | Lines 79–273: cones `L(a, b)` and `U(a, b)`, ideal/filter cone characterizations and convexity, cone-primality, poset ultrafilters, Lemma 1, Corollaries 2–4, Remark 6, Lemmas 7–8, Corollary 9, and Zorn's-lemma ultrafilter existence. |
| `PseudocomplementedPoset.lean` | Lines 272–501: pseudocomplements and `IsPseudocomplementedPoset`, `HeytingAlgebra` bridge, Boolean and dense elements, `topElem` (`1 := 0*`), basic pseudocomplement calculus, operators `A_*` and `A^*`, Lemma 13, `*`-ideals, Theorem 14, Lemma 15, Lemma 17, Theorem 18, and `IsStarPartition`. |
| `StarCondition.lean` | Lines 502–596: Theorem 19, Corollary 20, Theorem 21, Remark 22, Corollary 23, Lemma 24, amended Corollary 25, and Corollary 26 (Separation Theorem for `*`-ideals). |
| `Examples.lean` | Lines 185–238, 281–379, 456–458, 570, 598–600: full formalization of Figure 1 (`Fig1Poset`), `ℕ ∪ {∞}` (`WithTop ℕ`), and Figure 2 (`Fig2Poset`), together with counterexamples to source discrepancies. |

## Source-to-Lean Correspondence

Since `main.tex` declares a single sequential `theorem` counter without section numbers, the
statement numbers below count sequential `\begin{...}` environments matching the compiled order.
Unqualified names below reside in `Papers.arxiv_2202_03166`.

| Source Item (`main.tex` lines) | Module | Lean Declaration(s) |
|:--- |:--- |:--- |
| Definitions of `(a]`, `[a)`, `L(a, b)`, `U(a, b)` (79–85) | `PosetIdealsFilters.lean` | `Set.Iic`, `Set.Ici`, `lowerCone`, `upperCone` |
| Ideals, filters, convexity, proper/principal/prime, ultrafilters (89–101) | `PosetIdealsFilters.lean` | `isIdeal_iff_upperCone_and_Iic`, `isPFilter_iff_lowerCone_and_Ici`, `Ideal.ordConnected`, `PFilter.ordConnected`, `Ideal.IsConePrime`, `PFilter.IsConePrime`, `PFilter.IsMaximal` |
| Lemma 1 (105–139) | `PosetIdealsFilters.lean` | `isLowerSet_iff_isUpperSet_compl`, `forall_Iic_subset_iff_forall_Ici_subset_compl`, `forall_upperCone_inter_nonempty_iff`, `forall_lowerCone_subset_imp_or_iff` |
| Corollary 2 (143–160) | `PosetIdealsFilters.lean` | `Ideal.isConePrime_tfae`, `Ideal.isConePrime_iff_isPrime`, `Ideal.isPrime_iff_lowerCone_subset` |
| Corollary 3 (164–174) | `PosetIdealsFilters.lean` | `PFilter.isConePrime_tfae`, `PFilter.isConePrime_iff_isPrime`, `PFilter.isPrime_iff_upperCone_subset`, `Ideal.conePrimeComplEquiv` |
| Corollary 4, Separation Theorem (177–183) | `PosetIdealsFilters.lean` | `Ideal.exists_isPrime_le_disjoint`, `Ideal.exists_isConePrime_le_disjoint` |
| Example 5, Fig. 1 (185–230) | `Examples.lean` | `Fig1Poset`, `fig1_not_exists_isLUB_b_c`, `fig1_not_exists_isGLB_d_e`, `fig1_ideal_eq_principal`, `fig1_pfilter_eq_principal`, `fig1_isPrime_principal_ideal_iff`, `fig1_isPrime_principal_pfilter_iff`, `fig1_isMaximal_principal_pfilter_iff`, `fig1_prime_separation_witness` |
| Remark 6 (232–238) | `PosetIdealsFilters.lean`, `Examples.lean` | `le_tfae_Iic_Ici`, `Ideal.orderIsoOfForallIsPrincipal`, `PFilter.orderIsoDualOfForallIsPrincipal`, `fig1_not_isIdeal_inter_principal_d_e`, `fig1_not_isPFilter_inter_principal_b_c` |
| Lemma 7 (242–256) | `PosetIdealsFilters.lean` | `Ideal.forall_isPrincipal_iff_wellFoundedGT` |
| Lemma 8 (260–266) | `PosetIdealsFilters.lean` | `PFilter.forall_isPrincipal_iff_wellFoundedLT` |
| Corollary 9 (268–270) | `PosetIdealsFilters.lean` | `Ideal.isPrincipal_of_finite`, `PFilter.isPrincipal_of_finite` |
| Proper filters with `0`, ultrafilter existence, pseudocomplements, Boolean/dense elements (272–278) | `PosetIdealsFilters.lean`, `PseudocomplementedPoset.lean` | `Order.PFilter.isProper_iff_bot_notMem`, `PFilter.IsProper.exists_le_isMaximal`, `PFilter.exists_isMaximal`, `IsPseudocomplement`, `IsPseudocomplementedPoset`, `IsBooleanElem`, `booleanSet`, `IsDenseElem`, `denseSet` |
| Example 10, Fig. 1 pseudocomplement (281–291) | `Examples.lean` | `instComplFig1Poset`, `instIsPseudocomplementedPosetFig1Poset`, `fig1_booleanSet`, `fig1_denseSet`, `fig1_not_isPFilter_denseSet`, `fig1_not_isPrime_principal_zero_and_a` |
| Example 11, `ℕ ∪ {∞}` (295–315) | `Examples.lean` | `withTop_nat_compl_eq`, `withTopNatFiniteIdeal`, `not_isPrincipal_withTopNatFiniteIdeal`, `withTop_nat_ideal_classification`, `withTop_nat_pfilter_eq_principal`, `withTop_nat_isPrime_ideal_iff`, `withTop_nat_isPrime_pfilter_iff`, `withTop_nat_isMaximal_pfilter_iff`, `withTop_nat_booleanSet`, `withTop_nat_denseSet`, `withTop_nat_isPFilter_denseSet` |
| Example 12, Fig. 2 (319–379) | `Examples.lean` | `Fig2Poset`, `instIsPseudocomplementedPosetFig2Poset`, `fig2_not_exists_isLUB_d_e`, `fig2_not_exists_isGLB_f_g`, `fig2_ideal_eq_principal`, `fig2_pfilter_eq_principal`, `fig2_isPrime_principal_ideal_iff`, `fig2_isPrime_principal_pfilter_iff`, `fig2_isMaximal_principal_pfilter_iff`, `fig2_booleanSet`, `fig2_denseSet`, `fig2_isPFilter_denseSet`, `fig2_prime_separation_witness` |
| Basic pseudocomplemented poset identities and `A_*`, `A^*` (381–390) | `PseudocomplementedPoset.lean` | `compl_anti`, `le_compl_compl`, `compl_compl_compl`, `lowerCone_eq_singleton_bot_tfae`, `topElem`, `le_topElem`, `topElem_compl`, `booleanSet_eq_range_compl`, `booleanSet_inter_denseSet`, `IsDenseElem.mono`, `complPreimage`, `complImage` |
| Lemma 13 (392–412) | `PseudocomplementedPoset.lean` | `Ideal.coe_eq_univ_iff_complPreimage_eq_univ`, `PFilter.coe_eq_univ_iff_complPreimage_eq_univ`, `PFilter.IsProper.disjoint_complPreimage`, `mem_complPreimage_compl_compl_iff`, `complPreimage_mono`, `complPreimage_iUnion`, `complPreimage_iInter` |
| Definition of `*`-ideal & Theorem 14 (416–436) | `PseudocomplementedPoset.lean` | `Ideal.IsStarIdeal`, `Ideal.IsStarIdeal.complImage_complImage_subset`, `Ideal.isPFilter_complPreimage_of_complImage_complImage_subset`, `Ideal.isStarIdeal_of_complImage_complImage_subset` |
| Lemma 15 (440–454) | `PseudocomplementedPoset.lean` | `isIdeal_complPreimage_pfilter`, `PFilter.starIdeal`, `PFilter.isStarIdeal_starIdeal`, `PFilter.starIdeal_principal`, `Ideal.isStarIdeal_principal_compl` |
| Example 16, `*`-ideals in Examples (456–458) | `Examples.lean` | `fig1_isStarIdeal_principal_iff`, `withTop_nat_isStarIdeal_iff`, `fig2_isStarIdeal_principal_iff` |
| Lemma 17 (462–468) | `PseudocomplementedPoset.lean` | `Ideal.IsStarIdeal.disjoint_denseSet_of_isProper`, `Ideal.IsStarIdeal.not_isDenseElem_of_mem_of_isProper` |
| Theorem 18 (472–498) | `PseudocomplementedPoset.lean` | `isBooleanElem_tfae`, `Ideal.isStarIdeal_principal_iff_isBooleanElem`, `denseSet_eq_singleton_topElem_iff` |
| `*`-condition definition & prime invariance (500) | `PseudocomplementedPoset.lean` | `IsStarPartition`, `isStarPartition_compl_iff`, `Ideal.isStarPartition_compl_iff`, `PFilter.isStarPartition_compl_iff` |
| Theorem 19 (502–524) | `StarCondition.lean` | `Ideal.notMem_or_compl_notMem_of_disjoint_denseSet`, `PFilter.IsProper.notMem_or_compl_notMem`, `Ideal.IsPrime.isStarPartition_of_disjoint_denseSet`, `PFilter.IsPrime.isStarPartition_of_denseSet_subset`, `Ideal.disjoint_denseSet_of_isStarPartition`, `PFilter.IsProper.denseSet_subset_of_isStarPartition` |
| Corollary 20 (526–532) | `StarCondition.lean` | `Ideal.IsPrime.isStarPartition_iff_disjoint_denseSet` |
| Theorem 21 (536–556) | `StarCondition.lean` | `PFilter.IsLowerConeDirectedOutside`, `PFilter.IsProper.isMaximal_of_isStarPartition`, `PFilter.isStarPartition_of_isMaximal`, `PFilter.IsMaximal.isStarPartition_of_isLowerConeDirectedOutside` |
| Remark 22 (558–560) | `StarCondition.lean` | `PFilter.isLowerConeDirectedOutside_of_semilatticeInf`, `PFilter.IsProper.isStarPartition_iff_isMaximal_of_semilatticeInf` |
| Corollary 23 & note (562–570) | `StarCondition.lean`, `Examples.lean` | `PFilter.IsPrime.isMaximal_of_denseSet_subset`, `fig1_isMaximal_iff_isPrime_and_denseSet_subset`, `withTop_nat_isMaximal_iff_isPrime_and_denseSet_subset`, `fig2_isMaximal_iff_isPrime_and_denseSet_subset` |
| Lemma 24 (574–580) | `StarCondition.lean` | `PFilter.IsProper.complPreimage_eq_compl_of_isStarPartition`, `PFilter.IsProper.coe_starIdeal_eq_compl_of_isStarPartition`, `PFilter.IsProper.isPrime_of_isStarPartition`, `PFilter.IsProper.isPrime_and_denseSet_subset_and_starIdeal_eq_compl_of_isStarPartition` |
| Corollary 25 (582–588) | `StarCondition.lean` | `PFilter.IsPrime.isStarPartition_iff_denseSet_subset`, `PFilter.IsProper.isStarPartition_iff_isPrime_and_denseSet_subset` |
| Corollary 26, Separation Theorem for `*`-ideals (590–596) | `StarCondition.lean` | `Ideal.exists_isStarIdeal_le_disjoint` |
| Example 27 (598–600) | `Examples.lean` | `fig1_starIdeal_separation_witness` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2202_03166'
```
