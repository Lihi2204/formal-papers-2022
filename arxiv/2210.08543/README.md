# One-Dimensional Central Measures on Numberings of Ordered Sets (`arXiv:2210.08543v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. M. Vershik, *One-dimensional central measures on numberings of ordered
sets* (`arXiv:2210.08543v1`), proved entirely **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems. All
declarations live inside `namespace Papers.arxiv_2210_08543`.

## Source & Attribution

- **Title**: *One-dimensional central measures on numberings of ordered sets*
- **Author(s)**: A. Vershik (A. M. Vershik)
- **Copyright**: Copyright © 2022 A. Vershik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.08543 (`arXiv:2210.08543v1`; `main.tex`), arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Formalized results**: Formalizable mathematical definitions, examples, theorems, and proof
  arguments in the compiled text of `main.tex` (before
  `\end{document}`), with explicit statement scoping documented below and in
  `## Formalization Notes`:
  - **Section 1.1**: Finite ideals distributive lattice $\Gamma(P)$, Birkhoff representation bridge,
    minimal infinite ideals, numberings and direct-successor covering steps, graded ideal paths,
    and central measures.
  - **Section 1.2**: Poset of minimal ideals $\operatorname{Min}(P)$, one-dimensional minimal
    ideals $\min_1(P)$, Examples (a) ($\mathbb{N}^2$), (b) (irreducible and general 1D ideals in
    $\mathbb{N}^d$ via $(d-1)$-dimensional Young diagrams), and (c) (finite ideals of cofinal
    chains), as well as one-dimensional numberings (finite and countable chain families, including
    the anti-diagonal numbering of $\mathbb{N}^2$).
  - **Section 1.3**: Chain frequencies, empirical spectra, finite-overlap component reduction onto
    truncated rays, First-Hit decomposition and canonical measure construction, unconditional
    derivation of almost-sure chain spectra `idealChainSpectrum I μ` from `IsIdealCentral` and
    `IsTailErgodic` (`OneDimIdealSpectrum.lean`), and **Theorem 1** (`OneDimTableaux.lean`:
    existence, uniqueness, and exhaustion of one-dimensional ergodic ideal-central measures on
    $\min_1(\mathbb{N}^d)$ with strictly positive, ray-indexed, order-compatible or nondegenerate
    chain spectra, plus the general $d = 2$ planar strip `rectStripIdealFin2 t₁ t₂` specialization
    for unordered row/column spectrum sets `(S₁, S₂)`).
  - **Section 2**: Lattice sequences $R^P$ (and offset generalization), de Finetti partitions
    $\xi_{P^\infty}$ and $\xi_{R^P}$, central and tail-ergodic measures, classical de Finetti
    theorem, Bernoulli positivity on $R^P$ (Step 1), without-replacement Chebyshev bound and
    telescoping finite-fiber lift (Step 2), unconditional derivation of almost-sure empirical
    frequencies `empiricalFreq μ` from `IsOffsetLatticeCentral` / `IsLatticeCentral` and
    `IsTailErgodic` via the polynomial lattice-word lower bound (`LatticeWordLowerBound.lean`),
    exponential hypergeometric tail bound (`HypergeometricTailBound.lean`), and doubling-tower
    Cauchy criterion (`ErgodicFrequencies.lean`), and **Theorem 2** (`LatticeUniqueness.lean`:
    existence, uniqueness, and exhaustion of the absolute on $R^P$ across the positive-Bernoulli
    `AgreesWithOrder` stratum and its pairwise-distinct subcase).
  - **Section 3.2**: Ballot counting on `Fin 2`, proof that the fair `(1 / 2, 1 / 2)` Bernoulli
    measure assigns mass `0` to `latticeSequences (Fin 2)`, Weyl-chamber equivalences for chains,
    construction of Pitman's discrete Brownian meander central measure (`meanderMeasure`) with
    almost-sure empirical frequencies `(1 / 2, 1 / 2)`, proof of tail ergodicity
    (`isTailErgodic_meanderMeasure`), unconditional uniqueness at `λ = 1 / 2`
    (`eq_meanderMeasure_of_isLatticeCentral_isTailErgodic`, `existsUnique_latticeCentral_fairFin2`
    in `BrownianMeanderUniqueness.lean`), complete classification and exhaustion of all ergodic
    lattice-central measures on `Fin 2` (`isLatticeCentral_and_isTailErgodic_fin2_iff`,
    `existsUnique_classification_isLatticeCentral_isTailErgodic_fin2`,
    `eq_meanderMeasure_of_isLatticeCentral_isTailErgodic_of_ne_bernoulli` in
    `BrownianMeanderClassification.lean`), unified classification for `1 / 2 ≤ Λ 1 ≤ 1`
    (`existsUnique_latticeCentral_fin2_ge_half`), and separation from every conditioned Bernoulli
    measure (`meanderMeasure_ne_latticeBernoulliMeasure`).
- **Informal remarks and open problems (Section 1.3 & Sections 3.1, 3.3–3.5)**: The paper's
  deferral of general infinite-poset / arbitrary-multiplicity extensions to a subsequent work
  (`main.tex`, lines 122 and 187–188), general cocycle commentary (Section 3.1), heuristic
  Plancherel/GUE limit discussion (Section 3.3), open problems on multidimensional central measures
  of dimension `3, …, d` (Section 3.4), and open RSK-projection questions (Section 3.5) are prose
  remarks and open questions rather than formal claims.

## Formalization Notes

Notes on statement refinements and counterexamples observed in the compiled source
`main.tex` (`arXiv:2210.08543v1`, text before `\end{document}`),
with compiling Lean 4 counterexamples in `Papers/arxiv_2210_08543/ErrataAndBallot.lean`,
`Papers/arxiv_2210_08543/BrownianMeanderUniqueness.lean`, and
`Papers/arxiv_2210_08543/OneDimTableaux.lean`:

1. **Non-strict inequality in the definition of lattice sequences (`Section 2, main.tex:137`)**:
   - **Compiled statement**: In Section 2 (`main.tex`, lines 135–138), a sequence $\{x_n\} \in P^\infty$
     is defined to be a lattice sequence if for all $a, b \in P$ with $a \succ b$ and all
     $n \in \mathbb{N}$,
     $$\#\{k : k < n,\ x_k = a\} > \#\{k : k < n,\ x_k = b\}.$$
   - **Counterexamples** (`ErrataAndBallot.lean`):
     1. At $n = 0$, both prefix counts equal $0$, so the strict inequality fails on every poset $P$
        containing at least one comparable pair $b < a$ (`not_isStrictLatticeSeqZero_of_lt`).
     2. Even if $n$ is restricted to $n \ge 1$ (`IsStrictLatticeSeqPos`), at $n = 1$ at most one
        element of a 3-element chain $0 < 1 < 2$ can occur once, so
        `prefixCount x 1 0 < prefixCount x 1 1` and `prefixCount x 1 1 < prefixCount x 1 2` cannot
        hold simultaneously; thus no sequence in `Fin 3` satisfies the strict condition for $n \ge 1$
        (`not_isStrictLatticeSeqPos_fin3`).
   - **Formalized repair**: As confirmed by Section 3.2 (`main.tex`, line 202, where the random walk
     stays in the nonnegative half-plane) and by the proof of Theorem 2, the intended condition is
     non-strict: `prefixCount x n b ≤ prefixCount x n a` for all `b < a` and `n : ℕ`. This is
     formalized as `IsLatticeSeq` (and its offset generalization `IsOffsetLatticeSeq`) in
     `LatticeSequences.lean`.

2. **Exhaustion of the absolute and Step 2 bijection on non-linear posets and tied frequencies (`Section 2, Theorem 2, main.tex:166–171, 181–183, 187–188`)**:
   - **Compiled statement**: Theorem 2 (`main.tex`, lines 166–171, 181–183) restricts
     $\Lambda = \{\lambda_p : p \in P\}$ to "pairwise distinct nonnegative frequencies" agreeing with
     the order ($p \succ p' \Rightarrow \lambda_p > \lambda_{p'}$), and states: *"The set of measures
     $\mu_\Lambda$ exhausts the absolute"* and *"we have established a bijection between the ergodic
     central measures on the spaces $R^P$ and $P^\infty$"* (further noting at lines 187–188 that
     *"even in the simplest case of two equal frequencies $1/2, 1/2$, the space $R^P$ is of zero
     Bernoulli measure. However, a more careful analysis shows that the bijection from the proof does
     nevertheless exist"*).
   - **Counterexamples** (`ErrataAndBallot.lean`, `BrownianMeanderUniqueness.lean`):
     1. **Tied frequencies on incomparable elements**: On any poset $P$ containing incomparable
        elements, two incomparable elements can share the same frequency while preserving strict
        monotonicity along every order comparison $b < a$. On the 4-element diamond poset `Bool × Bool`,
        `diamondEqualFreqs` assigns `1 / 10` to `(false, false)`, `1 / 5` to both incomparable elements
        `(false, true)` and `(true, false)`, and `1 / 2` to `(true, true)`. It strictly agrees with
        the partial order (`agreesWithOrder_diamondEqualFreqs`), `diamondCentralMeasure` is a tail
        ergodic lattice-central probability measure on `latticeSequences (Bool × Bool)`, and no
        injective probability vector can produce it (`exists_ergodic_latticeCentral_not_injective_freqs`
        in `ErrataAndBallot.lean`).
     2. **Tied frequencies on comparable elements and failure of the Step 2 lifting bijection**: Even
        relaxing `Function.Injective Λ` to `AgreesWithOrder Λ` (`b < a → Λ b < Λ a`) does **not**
        exhaust all ergodic central measures on `R^P` whenever $P$ has a comparable pair $b < a$, nor
        does Step 2's lifting bijection between ergodic central measures on `R^P` and `P^∞` hold on
        such ties. On `Fin 2` ($0 < 1$), the fair `(1 / 2, 1 / 2)` Bernoulli measure assigns measure `0`
        to `latticeSequences (Fin 2)` (`bernoulliSeqMeasure_latticeSequences_fairFin2_eq_zero` in
        `ErrataAndBallot.lean`), yet Pitman's discrete Brownian meander `meanderMeasure`
        (`BrownianMeander.lean`, `BrownianMeanderUniqueness.lean`) is a tail-ergodic lattice-central
        probability measure on `latticeSequences (Fin 2)` with empirical frequencies `(1 / 2, 1 / 2)`
        (`isLatticeCentral_meanderMeasure`, `isTailErgodic_meanderMeasure`,
        `hasEmpiricalFreqs_meanderMeasure`) and satisfies `meanderMeasure ≠ latticeBernoulliMeasure hΛ`
        for every probability vector `Λ` (`meanderMeasure_ne_latticeBernoulliMeasure` in
        `BrownianMeanderUniqueness.lean`).
   - **Formalized repair**:
     1. Existence, uniqueness, and Bernoulli identification (`eq_offsetLatticeBernoulliMeasure_of_isOffsetLatticeCentral_isTailErgodic`,
        `eq_latticeBernoulliMeasure_of_isLatticeCentral_isTailErgodic`,
        `existsUnique_latticeCentral_of_agreesWithOrder`, `latticeCentral_agreesWithOrder_iff` in
        `LatticeUniqueness.lean`) are proved across the exact positive-Bernoulli stratum
        `AgreesWithOrder (empiricalFreq μ)` (`b < a → empiricalFreq μ b < empiricalFreq μ a`),
        alongside the pairwise-distinct specializations
        (`existsUnique_latticeCentral_of_pairwiseDistinct`, `nondegenerate_latticeCentral_iff`).
     2. Uniqueness, tail ergodicity, and complete classification of all ergodic lattice-central
        measures on `Fin 2` (including the tied comparable boundary `(1 / 2, 1 / 2)`) are proved via
        ballot-reflection counting, dominated convergence, and universal ergodic frequency convergence
        in `BrownianMeanderUniqueness.lean` and `BrownianMeanderClassification.lean`
        (`eq_meanderMeasure_of_isLatticeCentral_isTailErgodic`,
        `eq_meanderMeasure_of_isLatticeCentral_isTailErgodic_of_ne_bernoulli`,
        `isLatticeCentral_and_isTailErgodic_fin2_iff`, `existsUnique_latticeCentral_fairFin2`,
        `existsUnique_latticeCentral_fin2_ge_half`, and
        `existsUnique_classification_isLatticeCentral_isTailErgodic_fin2`).

3. **Unordered nondegenerate spectra and zero frequencies in Theorem 1 (`Section 1.3, Theorem 1, main.tex:118–120`)**:
   - **Compiled statement**: Theorem 1 (`main.tex`, lines 118–120) states literally: *"Every
     nondegenerate finite spectrum (i.e., a finite collection of distinct frequencies) determines a
     unique one-dimensional ergodic central measure with these frequencies."*
   - **Counterexamples** (`OneDimTableaux.lean`):
     1. **Non-uniqueness for unordered finite sets**: Even on the single fixed 1D minimal ideal
        `I := rectStripIdealFin2 1 1 (by decide)` in `Fin 2 → ℕ` (representing the `(1, 1)` planar
        strip of 1 infinite row and 1 infinite column), assigning the unordered nondegenerate set
        `{1 / 3, 2 / 3}` as `(row = 1 / 3, col = 2 / 3)` versus `(row = 2 / 3, col = 1 / 3)` produces
        two distinct ideal-central, tail-ergodic probability measures `μ₁ ≠ μ₂` on `I` realizing the
        same unordered frequency range `{1 / 3, 2 / 3}`
        (`exists_two_idealCentral_of_unordered_spectrum_rectStrip11`).
     2. **Non-existence with a zero frequency**: Allowing a zero frequency in a distinct finite set
        fails existence on `I := rectStripIdealFin2 2 0 (by decide)`: no ideal-central probability
        measure on this 2-row ideal has unordered spectrum `{0, 1}` along `rayChain I`
        (`not_exists_idealCentral_finset_zero_one_rectStrip20`, from
        `not_exists_idealCentral_of_eq_zero`).
   - **Formalized repair**: Theorem 1 holds once the underlying one-dimensional minimal ideal
     `I : MinOneIdealPoset (Fin d → ℕ)` is fixed and the spectrum is given as a strictly positive
     (`∀ c, 0 < lam c`) probability assignment `lam : RayIndex I → ℝ` indexed by the canonical rays of
     `I` and decreasing along the ray order (`Antitone lam`, equivalently `AgreesWithOrder` on
     `(RayIndex I)ᵒᵈ`; `existsUnique_idealCentral_of_nondegenerateSpectrum`,
     `existsUnique_idealCentral_of_agreesWithOrder`, `idealCentral_agreesWithOrder_iff`,
     `nondegenerate_idealCentral_iff`, `eq_idealCentralMeasure_of_isIdealCentral_isTailErgodic`, and
     `eq_idealCentralMeasure_of_isIdealCentral_isTailErgodic_of_nondegenerate` in
     `OneDimTableaux.lean`, where `idealChainSpectrum I μ` is derived unconditionally from
     `IsIdealCentral I.1 μ` and `IsTailErgodic μ`). For `d = 2`, fixing the unordered sets
     `(S₁, S₂)` of `t₁` positive row frequencies and `t₂` positive column frequencies
     (`S₁.sum id + S₂.sum id = 1`) uniquely determines `(lam, μ)` on `rectStripIdealFin2 t₁ t₂ ht`
     (`existsUnique_measure_of_finset_spectrum_rectStripIdealFin2_prod` and its `t₂ = 0` specialization
     `existsUnique_measure_of_finset_spectrum_rectStripIdealFin2`).

## Module Inventory

Root umbrella: `Papers/arxiv_2210_08543.lean`

| Module | Contents & Main Declarations |
| :--- | :--- |
| `PosetIdeals.lean` | `FinLowerSet` distributive lattice & covering steps, Birkhoff representation bridge (`distribLatticeOrderIsoFinLowerSet`), `IsMinimalInfiniteIdeal`, `MinIdealPoset`, `IsOneDimIdeal`, `MinOneIdealPoset`, `IdealNumbering`, `GradedIdealPath`, `IdealNumbering.equivGradedIdealPath` |
| `LatticeSequences.lean` | `prefixCount`, `IsOffsetLatticeSeq`, `IsLatticeSeq`, `offsetLatticeSequences`, `latticeSequences`, `IsOffsetLatticePrefix`, `IsLatticePrefix`, `prefixCyl`, `prefixMultiset`, `shiftTail`, `prependPrefix`, Section 3.2 Weyl-chamber equivalences (`isLatticeSeq_fin2_iff_walk_nonneg`, `isLatticeSeq_fin_iff_weylChamber`) |
| `NatProdIdeals.lean` | Example (a): `rectStripIdeal`, `minIdealPosetNatProdOrderIso`, `isOneDimIdeal_iff_ne_top_of_mem_minIdealPoset_natProd`; `youngDiagramOrderIsoFinLowerSet`; `IsOrderedChainFamily`, `IsOneDimNumbering`, `diagNatProdNumbering`, `isOneDimNumbering_diagNatProdNumbering` |
| `MultidimIdeals.lean` | Example (b): `multidimYoungDiagramOrderIsoFinLowerSet`, `dropCoord`, `insertCoord`, `irredOneDimIdeal`, `irredSupport`, `irredSlice`, `exists_eq_iSup_irredOneDimIdeal_of_isOneDimIdeal`, `irredSupport_unique_of_eq_iSup`, `RayIndex`, `rayChain`, `overlapLowerSet`, `existsUnique_rayChain_of_mem_sdiff_overlap`, `rayProj`, `rayPrefixLen` |
| `CentralMeasures.lean` | de Finetti partitions (`SamePrefixMultiset`, `deFinettiSetoid`, `deFinettiSubsetSetoid`, `prefixFiber`), centrality (`IsSetCentral`, `IsSeqCentral`, `IsOffsetLatticeCentral`, `IsLatticeCentral`, `IsIdealCentral`, `isSetCentral_cond`, `isSeqCentral_iff_exchangeableLaw`), tail ergodicity & classical de Finetti (`tailSigma`, `IsTailErgodic`, `isSeqCentral_and_isTailErgodic_iff_infinitePi`), `HasEmpiricalFreqs`, `AgreesWithOrder`, `HasChainFreq`, `HasChainSpectrum`, `IsNondegenerateSpectrum` |
| `BernoulliPositivity.lean` | `IsProbabilityVector`, `bernoulliPMF`, `bernoulliProbMeasure`, `bernoulliSeqMeasure`, Step 1 positivity (`measure_offsetLatticeSequences_pos`, `measure_latticeSequences_pos`), `offsetLatticeBernoulliMeasure`, `latticeBernoulliMeasure` |
| `HypergeometricExchangeability.lean` | Order/probability necessity (`isProbabilityVector_of_hasEmpiricalFreqs`, `le_of_lt_of_offsetLatticeCentral_hasEmpiricalFreqs`, `agreesWithOrder_of_injective_of_offsetLatticeCentral`), hypergeometric identification (`eq_bernoulliSeqMeasure_of_isSeqCentral_hasEmpiricalFreqs`) |
| `PrefixChebyshevBound.lean` | Without-replacement second-moment bound (`perm_partialSum_sq_le`), safe prefixes, `goodWordsOfCount`, `card_goodInj_lower_bound` |
| `GoodTailLift.lean` | `empFreqSet`, `goodTailEvent`, `iUnion_goodTailEvent_eq`, `wordLift`, `liftMeasure`, cylinder-tail and prefix-exchange identities |
| `FiniteFiberLowerBound.lean` | Uniform positive-fraction bound `exists_good_words_lower_bound` on `goodWordsOfCount k₀ N c` inside `wordsOfCount N c` |
| `LatticeLiftProps.lean` | Telescoping restriction (`liftMeasure_succ_restrict`), total-mass bound (`liftMeasure_univ_le`), `liftMeasure_apply_inter_offsetLattice`, `liftMeasure_apply_compl_empFreqSet`, `liftMeasure_perm_eq` |
| `LatticeWordLowerBound.lean` | Exact $r$-row chain lattice-word formula via Lagrange interpolation (`card_latticePrefix_fin_eq`) and universal polynomial lower bound `card_wordsOfCount_le_poly_mul_card_offsetLatticePrefix` for arbitrary finite posets and monotone offsets |
| `HypergeometricTailBound.lean` | Binomial Hoeffding exponential tail bound (`binom_tail_le_two_exp`), finite-alphabet hypergeometric word-count tail bound (`hypergeom_wordCount_tail_le`), polynomial-exponential summability (`summable_poly_mul_exp_neg_sqrt`), and deterministic doubling-tower Cauchy criterion (`exists_tendsto_of_eventually_pow_diff_le`) |
| `ErgodicFrequencies.lean` | Tail-ergodic `liminf`/`limsup` frequency constancy (`exists_ae_liminf_limsup_prefixCount_div_eq_const`), `IsSeqCentral` empirical frequencies, universal a.s. empirical frequency convergence (`ae_exists_tendsto_prefixCount_div_of_isOffsetLatticeCentral`), and unconditional canonical empirical frequencies (`empiricalFreq`, `hasEmpiricalFreqs_empiricalFreq_of_isOffsetLatticeCentral_isTailErgodic`, `exists_hasEmpiricalFreqs_of_isLatticeCentral_isTailErgodic`) |
| `LatticeUniqueness.lean` | Theorem 2 uniqueness & exhaustion of the absolute: `eq_offsetLatticeBernoulliMeasure_of_isOffsetLatticeCentral_isTailErgodic`, `eq_latticeBernoulliMeasure_of_isLatticeCentral_isTailErgodic`, `eq_latticeBernoulliMeasure_of_isLatticeCentral_isTailErgodic_of_injective`, `existsUnique_offsetLatticeCentral_of_agreesWithOrder`, `existsUnique_latticeCentral_of_agreesWithOrder`, `existsUnique_latticeCentral_of_pairwiseDistinct`, `latticeCentral_agreesWithOrder_iff`, `nondegenerate_latticeCentral_iff` |
| `ErrataAndBallot.lean` | Compiled counterexamples (`not_isStrictLatticeSeqZero_of_lt`, `not_isStrictLatticeSeqPos_fin3`, `diamondCentralMeasure`, `exists_ergodic_latticeCentral_not_injective_freqs`) and Section 3.2 ballot counting (`card_latticePrefix_fin2_count`, `card_latticePrefix_fin2_even`, `bernoulliSeqMeasure_latticeSequences_fairFin2_eq_zero`) |
| `BrownianMeander.lean` | Section 3.2 Pitman discrete Brownian meander central measure (`meanderKernel`, `meanderMeasure`, `meanderMeasure_prefixCyl`, `isLatticeCentral_meanderMeasure`, `hasEmpiricalFreqs_meanderMeasure`) |
| `BrownianMeanderUniqueness.lean` | Section 3.2 uniqueness & ergodicity at `λ = 1 / 2` (`isTailErgodic_meanderMeasure`, `eq_meanderMeasure_of_isLatticeCentral_isTailErgodic`, `existsUnique_latticeCentral_fairFin2`), unified `1 / 2 ≤ Λ 1 ≤ 1` uniqueness (`existsUnique_latticeCentral_fin2_ge_half`), and Bernoulli separation (`meanderMeasure_ne_latticeBernoulliMeasure`) |
| `BrownianMeanderClassification.lean` | Complete Section 3.2 classification and exhaustion of ergodic lattice-central measures on `Fin 2` (`half_le_empiricalFreq_one_of_isLatticeCentral_isTailErgodic`, `eq_meanderMeasure_of_isLatticeCentral_isTailErgodic_of_not_agreesWithOrder`, `eq_meanderMeasure_of_isLatticeCentral_isTailErgodic_of_not_injective`, `eq_meanderMeasure_of_isLatticeCentral_isTailErgodic_of_ne_bernoulli`, `isLatticeCentral_and_isTailErgodic_fin2_iff`, `existsUnique_classification_isLatticeCentral_isTailErgodic_fin2`) |
| `FirstHitPrefixes.lean` | Finite-change invariance (`hasChainFreq_congr_symmDiff_finite`), First-Hit prefix code `FirstHitCode`, `firstHitIdeal`, `firstHitOffset`, `existsUnique_firstHitCode_of_mem_idealNumberingSeq` |
| `IdealTailBijection.lean` | Measurable tail-ray decoding/encoding bijection (`tailRayProj`, `decodeTail`, `encodeSeq`, `hasChainFreq_rayChain_iff_empFreq`, `prependPrefix_mem_idealNumberingSeq_iff`) |
| `IdealTailTransfer.lean` | Finite tail-prefix encoding `encodePrefix`, `exists_encodePrefix_eq_finLowerSet`, centrality & ergodicity transfer (`isOffsetLatticeCentral_map_decodeTail`, `isTailErgodic_map_decodeTail`) |
| `FirstHitWeights.lean` | `firstHitWeight`, `firstHitTotalWeight`, strict positivity & finiteness (`firstHitTotalWeight_pos`, `firstHitTotalWeight_ne_top`) |
| `ValidIdealPrefixes.lean` | `IsValidIdealPrefix`, `encodeTailFromIdeal`, `validIdealPrefix_firstHit_of_overlap_le` |
| `OneDimIdealMeasure.lean` | `idealComponentMeasure`, `idealCentralMeasure`, `isProbabilityMeasure_idealCentralMeasure`, `idealCentralMeasure_prefixCyl_firstHit`, `idealCentralMeasure_cond_map_decodeTail` |
| `IdealMeasureCentrality.lean` | `idealCentralMeasure_prefixCyl_valid_pos`, prefix-swapping proof of `isIdealCentral_idealCentralMeasure` |
| `OneDimIdealSpectrum.lean` | `isTailErgodic_idealCentralMeasure`, `hasChainSpectrum_idealCentralMeasure`, unconditional chain-spectrum derivation (`idealChainSpectrum`, `hasChainSpectrum_idealChainSpectrum_of_isIdealCentral_isTailErgodic`, `exists_hasChainSpectrum_of_isIdealCentral_isTailErgodic`), and necessity bridges (`isProbabilityVector_and_antitone_idealChainSpectrum_of_isIdealCentral_isTailErgodic`, `agreesWithOrder_idealChainSpectrum_of_nondegenerate`, `forall_pos_idealChainSpectrum_of_isIdealCentral_isTailErgodic`) |
| `OneDimTableaux.lean` | Theorem 1 uniqueness & exhaustion (`eq_idealCentralMeasure_of_isIdealCentral_isTailErgodic`, `eq_idealCentralMeasure_of_isIdealCentral_isTailErgodic_of_nondegenerate`, `existsUnique_idealCentral_of_agreesWithOrder`, `existsUnique_idealCentral_of_nondegenerateSpectrum`, `not_exists_idealCentral_of_eq_zero`, `idealCentral_agreesWithOrder_iff`, `nondegenerate_idealCentral_iff`, `existsUnique_idealCentral_of_subsingleton_rayIndex`), literal Theorem 1 counterexamples (`exists_two_idealCentral_of_unordered_spectrum_rectStrip11`, `not_exists_idealCentral_finset_zero_one_rectStrip20`), component reduction (`truncatedRayChain`, `hasChainSpectrum_truncatedRayChain_iff`, `hasChainSpectrum_truncatedRayChain_idealChainSpectrum`), `d = 2` unordered finite-spectrum theorems (`existsUnique_measure_of_finset_spectrum_rectStripIdealFin2_prod`, `existsUnique_measure_of_finset_spectrum_rectStripIdealFin2`), Section 1.2 Example (c) (`chainFamilyFinLowerSetOrderIsoSubIdeal`, `iUnion_rayChain`, `rayIdealOrderIsoSubIdeal`) |
