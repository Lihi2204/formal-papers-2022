# Formalization of *A counterexample of two Romanov type conjectures* (`arxiv-2205.08511`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Yuchen Ding
- **Publication**: *Comptes Rendus. Mathématique* (2022), DOI `10.5802/crmath.425`
- **arXiv**: `arXiv:2205.08511v2`
- **Staged Source**: `main.tex`
- **Lean Umbrella**: `Papers/arxiv_2205_08511.lean` (`Papers.arxiv_2205_08511`)

## Formalization Notes

None (see `## Formalization Notes`). Note on Equation `(2.9)`: although $b \in \mathscr{B}_j$ may be even (so
$2^a + b$ need not be odd), for all $x \ge 65536$ ($j(x) \ge 2$) the multiplicative order of $2$
modulo $d_j$ satisfies $2 \cdot \mathrm{ord}_{d_j}(2) \le \varphi(d_j) = \varphi(p_j\#)$, so
$S_1(x) \le |\{c \le x \mid \gcd(c, p_j\#) = 1\}|$ holds unconditionally as stated under Section 2's
standing large-$x$ hypothesis (while failing at $x = 16$, $j(16) = 1$, proved in
`not_dingS1_le_card_coprime_primorial_sixteen`).

## Source & Attribution

- **Title**: *A counterexample of two Romanov type conjectures*
- **Author(s)**: Yuchen Ding
- **Copyright**: Copyright © 2022 Yuchen Ding (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.08511 (`arXiv:2205.08511v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Romanov (1934) proved that the set of positive integers of the form $2^a + p$ ($p$ prime) has
positive lower asymptotic density. Generalizing this, Chen (2008, communicated in Pan–Li) posed two
conjectures for arbitrary subsets $\mathscr{A}, \mathscr{B} \subseteq \mathbb{Z}_+$ with counting
functions $A(x) = |A \cap [1, x]|$:

1. **Conjecture 1.1**: If there exists $c > 0$ such that
   $\mathscr{A}(\log x / \log 2)\mathscr{B}(x) > c x$ for all sufficiently large $x$, then
   $\{2^a + b \mid a \in \mathscr{A},\, b \in \mathscr{B}\}$ has positive lower asymptotic density.
2. **Conjecture 1.2**: If there exists $c > 0$ such that
   $\mathscr{A}(\log x / \log 2)\mathscr{B}(x) > c x$ for infinitely many $x$, then
   $\{2^a + b \mid a \in \mathscr{A},\, b \in \mathscr{B}\}$ has positive upper natural density.

Ding constructs a single explicit counterexample refuting both conjectures simultaneously: let
$p_i$ denote the $i$-th odd prime, $d_t = p_1 \cdots p_t$ the $t$-th odd primorial,
$\mathscr{B}_t = \{n \in \mathbb{N} \mid d_t \mid n\} \cap [2^{2^{t^2}}, 2^{2^{(t+1)^2}})$,
$\mathscr{B} = \bigcup_{t=1}^\infty \mathscr{B}_t$, $\mathscr{A} = \mathbb{Z}_+$, and
$\mathscr{C} = 2^{\mathscr{A}} + \mathscr{B}$. Using Chebyshev/PNT bounds on $d_{j(x)}$ together
with Legendre's sieve and Mertens's third theorem, Ding proves that
$\mathscr{A}(\log x / \log 2)\mathscr{B}(x) \gg x \log x / \exp(3\sqrt{\log\log x}\log\log\log x)
> c x$ eventually for every $c > 0$, whereas $\mathscr{C}(x) \ll x (\log \log \log x)^{-1} = o(x)$,
so $\mathscr{C}$ has asymptotic natural density $0$.

## Module Architecture

All declarations in this formalization live strictly inside `namespace Papers.arxiv_2205_08511`:

- `Papers/arxiv_2205_08511/Defs.lean`:
  - Core definitions and unfolding lemmas: `posCount` ($A(x) = |A \cap [1, x]|$), `romanovSumset`
    ($\{2^a + b \mid a \in A,\, b \in B\}$), `ChenConjectureA`, `ChenConjectureB`, `oddPrime` ($p_i$), `oddPrimorial` ($d_t$), `dingTower` ($2^{2^{t^2}}$),
    `dingBlock` ($\mathscr{B}_t$), `dingSetB` ($\mathscr{B}$), `dingSetA` ($\mathscr{A}$),
    `dingSetC` ($\mathscr{C}$), `dingIndex` ($j(x)$), `dingS1`, `dingS2`, and Section 3's open
    question `DingOpenQuestion`.
- `Papers/arxiv_2205_08511/DensityAndConjectures.lean`:
  - Junk-free real-interval cardinality characterization `posCount_eq_ncard_Icc_real`,
    real-cutoff density bridges (`lowerAsymptoticDensity_eq_liminf_posCount_div`,
    `upperNaturalDensity_eq_limsup_posCount_div`, `hasAsymptoticDensity_iff_tendsto_posCount_div`,
    `hasAsymptoticDensity_zero_iff_posCount_isLittleO`), real-vs-integer equivalences
    (`chenConjectureA_iff_nat`, `chenConjectureB_iff_nat_infinite`), subadditive decomposition
    `posCount_dingSetC_le_dingS1_add_dingS2`, and real-ratio characterization
    `dingOpenQuestion_iff_forall_frequently`.
- `Papers/arxiv_2205_08511/DingSetup.lean`:
  - Odd-prime and odd-primorial properties (`oddPrime_eq_nth_odd_prime`,
    `two_mul_oddPrimorial_eq_primorial`, `squarefree_oddPrimorial`), pairwise disjointness and
    nonemptiness of `dingBlock` / `dingSetB`, block-index bracketing `dingIndex_spec`, two-sided
    iterated-logarithm bounds `eventually_dingIndex_bounds`, and square-root bound
    `dingTower_dingIndex_sub_one_lt_sqrt`.
- `Papers/arxiv_2205_08511/LowerBound.lean`:
  - Odd-primorial prime-logarithm sum identity and Chebyshev $\vartheta(p_j) - \log 2$ bridge,
    unconditional PNT upper bound chain on $d_{j(x)}$ (Equation `(2.3)`), explicit two-block and
    asymptotic lower bounds on $\mathscr{B}(x)$ (Equation `(2.4)`), product growth
    $\mathscr{A}(\log x / \log 2)\mathscr{B}(x) > c x$ (Equation `(2.5)`), and proof that
    $\mathscr{B}(x) \ne O(x / \log x)$ (`not_posCount_dingSetB_isBigO_div_log`).
- `Papers/arxiv_2205_08511/UpperBound.lean`:
  - Odd-prime coprimality $\gcd(2^a + b, d_t) = 1$ for $b \in \mathscr{B}_t$, multiplicative-order
    subgroup bound $2 \cdot \mathrm{ord}_{d_j}(2) \le \varphi(p_j\#)$ for $j \ge 2$ ($x \ge 65536$,
    with sharpness counterexample at $x = 16$ in `not_dingS1_le_card_coprime_primorial_sixteen`),
    and Legendre–Möbius identity and upper bound on $S_1(x)$ (Equation `(2.9)`).
- `Papers/arxiv_2205_08511/AsymptoticUpperBound.lean`:
  - Upper estimate for $S_2(x)$ (Equation `(2.10)`), growth bound
    $2^{j(x)} \le \exp(3\sqrt{\log\log x}) \le \sqrt{x}$, and Mertens product bound proving
    $\mathscr{C}(x) \ll x (\log \log \log x)^{-1} = o(x)$ (Equation `(2.11)`) and zero asymptotic,
    lower asymptotic, and upper natural density of `dingSetC`.
- `Papers/arxiv_2205_08511/Counterexample.lean`:
  - Simultaneous counterexample theorem `dingCounterexample_simultaneous`, existential witness
    `exists_simultaneous_counterexample_chenConjectures`, and unconditional disproofs
    `not_chenConjectureA`, `not_chenConjectureB`, `not_chenConjectureA_and_not_chenConjectureB`,
    `not_forall_pos_lowerAsymptoticDensity_of_eventually_nat`, and
    `not_forall_pos_upperNaturalDensity_of_infinite_nat`.
  - Upper bound $\mathscr{B}(x) = O(x / \sqrt{\log \log x})$ and zero asymptotic density of
    `dingSetB`, plus zero-exponent ($\mathbb{Z}_+$ vs $\mathbb{N}$) invariance for both Ding's
    counterexample (`posCount_romanovSumset_univ_dingSetB_isBigO_div_log_log_log`,
    `hasAsymptoticDensity_romanovSumset_univ_dingSetB_zero`) and `DingOpenQuestion`
    (`dingOpenQuestion_iff_univ`).
  - Unconditional resolution of `DingOpenQuestion` in the sparse $o(\log x)$ and finite nonempty
    regimes (`limsup_romanovSumset_div_eq_top_of_isLittleO_log`,
    `limsup_romanovSumset_div_eq_top_of_finite`), non-vacuity witness
    `exists_dingOpenQuestion_hypotheses`, and sharpness of `B.Nonempty`
    (`not_dingOpenQuestion_without_nonempty`).

## Upstream Libraries Reused

- **`Mathlib`**: `Nat.nth`, `Nat.primorial`, `Chebyshev.theta`, `ArithmeticFunction.moebius`,
  `Asymptotics.IsBigO` / `Asymptotics.IsLittleO`, `Filter.liminf` / `Filter.limsup`.
- **`PaperLib` (standard Lean axioms)**: `Dynamics.prefixCardIcc` and
  `Dynamics.upperNaturalDensity` (`PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic`),
  `ProbabilityTheory.lowerAsymptoticDensity` and `ProbabilityTheory.HasAsymptoticDensity`
  (`PaperLib.Combinatorics.Additive.ProgressionDensity`),
  `Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log`
  (`PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT`),
  `EulerProduct.exists_abs_prod_prime_one_sub_one_div_mul_log_sub_le`
  (`PaperLib.NumberTheory.EulerProduct.MertensProduct`), and
  `Nat.sum_divisors_moebiusSieveWeight_mul_primeFactors`
  (`PaperLib.NumberTheory.Sieve.BrunPureSieve`).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2205_08511.ChenConjectureA` and
    `Papers.arxiv_2205_08511.ChenConjectureB` are defined as `Prop` predicates and
    unconditionally disproved (`not_chenConjectureA`, `not_chenConjectureB`).
  - `Papers.arxiv_2205_08511.DingOpenQuestion` (Section 3, lines 180–182) is defined as a `Prop`
    predicate (never assumed as a kernel axiom), with non-vacuity witnessed by
    `exists_dingOpenQuestion_hypotheses` and sparse $o(\log x)$ / finite nonempty cases proved
    unconditionally in `limsup_romanovSumset_div_eq_top_of_isLittleO_log` and
    `limsup_romanovSumset_div_eq_top_of_finite`.
