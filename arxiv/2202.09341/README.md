# Perfect Sampling of Stochastic Matching Models with Reneging (`arXiv:2202.09341v2`)

Formalization in Lean 4 of Thomas Masanet and Pascal Moyal, *"Perfect sampling of stochastic
matching models with reneging"* (`arXiv:2202.09341v2`, Adv. Appl. Probab. 56 (2024) 1307-1339, DOI
`10.1017/apr.2023.62`).

## Source & Attribution

- **Title**: *Perfect sampling of stochastic matching models with reneging*
- **Author(s)**: Thomas Masanet, Pascal Moyal
- **Copyright**: Copyright © 2023 Thomas Masanet, Pascal Moyal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.09341 (`arXiv:2202.09341v2`); DOI: https://doi.org/10.1017/apr.2023.62; Adv. Appl. Probab. 56 (2024) 1307-1339
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Coverage

The formalization covers **all** compiled mathematical definitions, algorithms, intermediate lemmas,
propositions, theorems, corollaries, remarks, and equations across Sections 2–4.5 of
`Perfect_Sample_Matching_R2_2.tex` (including exact strongly
synchronizing word counts for the paw graph and `N(paw, 1) = 8`, `N(paw, 2) = 42` in
Table 1). Minor statement and proof discrepancies uncovered during formalization are resolved via
explicit counterexamples or boundary witnesses and sharp repaired theorems documented under
[Formalization Notes](#formalization-notes) below. Empirical CPU-time, operation-count, and
Monte-Carlo simulation measurements in Tables 1–9 (`Perfect_Sample_Matching_R2_2.tex:1334-1618`,
`1738-1957`, `1981-2000`) are empirical benchmark outputs rather than mathematical claims (aside from
the exact analytical `N(paw, p)` counts noted above, which are formalized).

*(Note on compiled proposition numbering: two intermediate `proposition` blocks in
`Perfect_Sample_Matching_R2_2.tex` at lines 1312 and 1369 are commented out, so the eight compiled
propositions in the paper are numbered Proposition 1 through Proposition 8.)*

## Module Map

All declarations live strictly in `namespace Papers.arxiv_2202_09341` and reuse canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`SimpleGraph`, `Measure.infinitePi`,
`ProbabilityTheory.Kernel`, `TauCeti.Probability.markovChainLaw`, `Kernel.IsPositiveRecurrent`,
`Kernel.IsClosedSet`, `Kernel.communicatingClass`, `IsSmallSetDoeblinMinorized`).

1. [`Papers/arxiv_2202_09341.lean`](Papers/arxiv_2202_09341/) — root umbrella exporting all 11
   leaf modules.
2. [`SRS.lean`](Papers/arxiv_2202_09341/SRS.lean) — Sections 2–3.1: forward recursion `srsStepN` / `srsPath`, hitting
   times (`srsHittingSteps`, `srsHittingTime`), two-sided IID driving measure `twoSidedIID` and
   predicate `IsTwoSidedIID`, Markov kernel `srsKernel` and law equivalence
   `hasLaw_srsStepN_markovChainLaw`, $q$-control (`IsControlledByAt`, `IsControlledBy`), and
   Algorithm 1 (`Algo1Terminates`, `algo1StopIter`, `algo1Output`, `measurable_algo1Output`).
3. [`ControlCFTP.lean`](Papers/arxiv_2202_09341/ControlCFTP.lean) — Sections 3.1–3.2:
   - Theorem 1 (`thm_main`, `thm_main_of_isTwoSidedIID`): a.s. termination of Algorithm 1, unique
     invariant probability measure, and exact stationarity of `algo1Output`.
   - Remark 2 (`tendsto_tvDist_srsKernel_pow_comp_algo1OutputLaw`) and Remark 1
     (`twoSidedIID_srsHittingSteps_lt_top_of_isPositiveRecurrent`).
   - Renovating events (`IsRenovatingEventSeq`, `renovatingEventSeq_of_isControlledByAt`,
     `renovatingEventSeq_of_isControlledBy`) and small-set / Doeblin minorization (`IsSmallSet`,
     `isSmallSet_iff_exists_isSmallSetDoeblinMinorized`,
     `isDoeblinMinorized_srsKernel_pow_of_isControlledBy`).
4. [`FiniteUnichain.lean`](Papers/arxiv_2202_09341/FiniteUnichain.lean) — finite-state unichain Markov kernel bridge over
   `TauCeti.Probability.MarkovChain.{ClosedClass,Invariant,Occupation}` (`IsUnichainKernel`,
   `uniqueClosedClass`, `isPositiveRecurrent_of_mem_uniqueClosedClass`,
   `isUnichainKernel_iff_existsUnique_invariant_probabilityMeasure`,
   `isUnichainKernel_iff_exists_forall_reaches`, `stationary`,
   `ae_tendsto_visitCount_div_markovChainLaw`).
5. [`OrderedControl.lean`](Papers/arxiv_2202_09341/OrderedControl.lean) — Section 3.3: domination `IsDominatedBy`,
   Proposition 1 (`prop_equivord`), and Proposition 2 (`prop_simuord`,
   `prop_simuord_of_isTwoSidedIID`).
6. [`MatchingModel.lean`](Papers/arxiv_2202_09341/MatchingModel.lean) — Sections 4.1–4.2:
   - `MatchingProfile`, `IsAdmissibleMatchingPolicy`, `IsAdmissibleRandMatchingPolicy`,
     `matchingStep`, `matchingRandStep`.
   - Proposition 3 repaired (`ageEntry`, `matchingStep_erases_le_one`, boundary witness
     `r_eq_one_sub_one_eq_zero`).
   - Infinite-server domination (`infServerStep`, `maxPatience`,
     `isDominatedBy_matchingStep_infServerStep`) and Theorem 2 (`thm_perfectmatching_bounded` via
     Algorithm 2, and general integrable `thm_perfectmatching` via `matchingRenovEvent`, Borel–Cantelli,
     and Kolmogorov's 0–1 law). Both `thm_perfectmatching` and `thm_perfectmatching_bounded` are
     stated for deterministic measurable policies `Φ`, while the randomized transition
     `matchingRandStep` is proved measurable and dominated separately.
7. [`DeterministicWords.lean`](Papers/arxiv_2202_09341/DeterministicWords.lean) — Sections 4.3.1–4.3.2:
   - Word-profile dynamics (`emptyBuffer`, `wordStep`, `wordEval`, `IsReachableBuffer`,
     `IsSynchronizingWord`, `IsStronglySynchronizing`, `fcfmWordPolicy`, `lcfmWordPolicy`).
   - Counterexample to literal Theorem 3 for general admissible policies on `(P_4, 3)`
     (`not_thm_sufficient_general_admissible`) and repaired Theorem 3 under
     `IsCompatibleOnlyPolicy` (`wordEval_eq_emptyBuffer_of_isStronglySynchronizing`,
     `thm_sufficient`).
   - `LCFM` synchronizing-word remark (Section 4.3.2): `⌈3p/2⌉` repair
     (`lcfm_replicate_isSynchronizingWord`, `lcfm_replicate_even_isSynchronizingWord`,
     `lcfm_nonStronglySync_isSynchronizingWord_p2`) and `(K_2, p = 1)` counterexample to `⌊3p/2⌋`
     (`not_lcfm_exists_sync_floor_three_halves`).
8. [`FCFMCharacterization.lean`](Papers/arxiv_2202_09341/FCFMCharacterization.lean) — Section 4.3.2:
   - `isValidWordPolicy_fcfm`, `isCompatibleOnlyPolicy_fcfm`, `lemma_one_letter` (Lemma 1),
     counterexample `not_two_le_compatCount_u0`, repaired suffix-compatibility lemmas
     (`one_le_compatCountFrom_u0`, `exists_bridge_step_from`), Corollary 1 (`cor_buffer`), and
     Theorem 4 (`thm_fcfm`).
9. [`Algo3Efficiency.lean`](Papers/arxiv_2202_09341/Algo3Efficiency.lean) — Sections 4.3.3–4.3.4:
   - Last-`2p` arrival SRS `tildeY` / `tildeG`, $q$-control bridge `isControlledBy_wordStep_tildeG`,
     Algorithm 3 (`Algo3Terminates`, `algo3StopIter`, `algo3StartTime`, `algo3Output`), and
     Proposition 4 (`prop_detpatience_algo3`, plus `not_isControlledBy_p4CounterPolicy`).
   - Counterexamples to literal `2p` wait-time bounds in Proposition 5 and Corollary 2
     (`not_prop_saul` on `K_2, p=2`; `not_cor_borneNunif_waitTime` on `K_{1,19}, p=2`), exact
     iteration bound (`cor_borneNunif_iter`), and repaired `4p` wait-time bounds
     (`prop_saul_repaired`, `cor_borneNunif_repaired`).
10. [`CountingAndPaw.lean`](Papers/arxiv_2202_09341/CountingAndPaw.lean) — Section 4.3.4:
    - Traces (`listTrace`, `wordTrace`), `betaCount`, `validTraces`, `traceWeight`, Proposition 6
      (`prop_count1`), the paw graph `pawGraph`, all 16 `traceWeight_paw_*` identities
      (Section 4.3.4), and `stronglySyncCount_pawGraph` (`8` at `p = 1`, `42` at `p = 2`).
11. [`Latency.lean`](Papers/arxiv_2202_09341/Latency.lean) — Section 4.4:
    - Latency `D/GI/∞` queue (`latencyPatience`, `infServerLatencyStep`), Proposition 7 repaired
      (`theolat`, `theolat_from_zero`, counterexample `not_theolat_arbitrary_y`), and Algorithm 2
      with latency (`algo2Latency_terminates`, `thm_perfectmatching_latency`).
    - Latency word-profile (`LatencySlot`, `stripLatency`, `latencyWordStep`, `latencyGraph`,
      `latencyFCFM`), Proposition 8 (`not_theosync_general_admissible`, `theosync_forward`,
      `theosync_converse`, `theosync_fcfm`), and Algorithm 3 (`prop_latency_algo3`).
12. [`LossRate.lean`](Papers/arxiv_2202_09341/LossRate.lean) — Section 4.5:
    - Slot-`0` loss events (`slot0LossPairs`), stationary per-class and total loss rates
      (`stationaryLossRate`, `totalLossRate`), the stationary loss-rate equation (Section 4.5) for
      `FCFM` (`stationaryLossRate_eq_sum_nonadj_fcfm`), compatible-arrival loss witness for `LCFM`
      (`lcfm_slot0_loss_at_adj`), joint kernel `pairKernel` (`isUnichain_pairKernel`,
      `stationary_pairKernel_eq_prod`), and a.s. Cesàro ergodic limits
      (`ae_tendsto_lossFreq_pairKernel`, `ae_tendsto_totalLossFreq_pairKernel`,
      `ae_tendsto_lossFreq_of_isCompatibleOnlyPolicy`).

## Formalization Notes

Every statement and proof discrepancy encountered during formalization is minor and repairable, and
is resolved below with an explicit Lean counterexample or boundary witness alongside the sharp
repaired theorem proved under standard Lean axioms (`Perfect_Sample_Matching_R2_2.tex`, `arXiv:2202.09341v2`):

1. **Algorithm 1 Loop Initialization (Section 3, `Perfect_Sample_Matching_R2_2.tex:243-271`)**
   - *Source statement*: In Algorithm 1 (Section 3, L249-268), the initial loop condition is
     `while Y ∉ {b_1, ..., b_q}`, and the time index `i ← T_up` is assigned only inside the body of
     that `while` loop before the final forward pass `while i < 0`.
   - *Observation*: For an arbitrary starting state `y ∈ {b_1, ..., b_q}`, the outer `while` loop
     terminates immediately without executing its body, leaving `i` uninitialized upon entry to
     `while i < 0` (L266).
   - *Resolution (`Papers.arxiv_2202_09341.SRS`)*: `Algo1HitsAt`, `Algo1Terminates`,
     `algo1StopIter`, and `algo1Output` run the search starting from iteration `r = 0` (`T_up = -1`),
     so the starting time `-2^r` and forward rollout index `i` are always well-defined. Under
     `IsControlledBy`, if `y = b_k`, the state collapses at `t = -1` and transitions across `[-1, 0)`.

2. **Patience Expiration Boundary in Proposition 3 (Section 4.1, `Perfect_Sample_Matching_R2_2.tex:587-600`)**
   - *Source statement*: In the proof of Proposition 3 (L599), the
     construction states that entries *"whose second coordinate is strictly less than `1` at `n` are
     erased from the vector `X_n` ... and the second coordinates of all other couples of `X_n`, if
     any, decrease by `1`"*.
   - *Observation*: By definition of the profile space
     `X = {∅} ∪ ⋃_{q ≥ 1} (ℝ_+^* × V)^q` (L560), every stored entry must have strictly positive
     remaining patience `r > 0`. An entry with `r = 1` is not strictly less than `1`, yet subtracting
     `1` yields `1 - 1 = 0 ∉ ℝ_+^*` (and breaks the empty-state bijection `φ⁻¹({0}) = {∅}` in the
     proof of Theorem 2).
   - *Resolution (`Papers.arxiv_2202_09341.MatchingModel`)*:
     - Boundary witness: `Papers.arxiv_2202_09341.r_eq_one_sub_one_eq_zero` verifies `1 - 1 = 0`
       and `¬ (0 < 1 - 1)`.
     - Sharp formulation: `ageEntry` and `matchingStep_erases_le_one` erase entries with `r ≤ 1`
       (equivalently, retain entries iff `1 < r`, matching the continuous-time reneging rule on `(0, 1]`
       over a unit step). Theorem 2 (`thm_perfectmatching_bounded` and `thm_perfectmatching`) holds
       under this exact transition rule.

3. **Admissible Policies Inspecting Incompatible Slots in Theorem 3 and Proposition 4 (Sections 4.3.2–4.3.3, `Perfect_Sample_Matching_R2_2.tex:780-793`, `1026-1038`)**
   - *Source statement*: Theorem 3 (Section 4.3.2, L780-784) states that in any discrete
     matching model `(G, Φ, μ, p)`, every strongly synchronizing word is synchronizing, where the
     admissibility definition (Definition 6, L575-578) only requires `Φ` to choose a compatible
     match using knowledge of the current buffer state `X(t)`. Proposition 4 (L1026-1038) applies
     Theorem 3 to conclude that `Ỹ` `q`-controls `X̃` and Algorithm 3 samples from its unique
     stationary distribution.
   - *Observation*: The proof of Theorem 3 (L789-791) implicitly assumes that non-adjacent entries
     remaining in the prefix buffer `u'` cannot influence how `Φ` matches letters inside the suffix
     `v`. However, a general admissible policy is allowed to inspect the full buffer, including
     incompatible items, and branch its choice among compatible items on whether an incompatible item
     is present.
   - *Resolution (`Papers.arxiv_2202_09341.DeterministicWords`, `Papers.arxiv_2202_09341.Algo3Efficiency`)*:
     - Counterexample: `Papers.arxiv_2202_09341.not_thm_sufficient_general_admissible` constructs
       `p4Graph = P_4`, `p = 3`, the admissible policy `p4CounterPolicy`
       (`isValidWordPolicy_p4CounterPolicy`), and the strongly synchronizing word
       `p4CounterWord = [0, 0, 3, 0, 0, 1]` (`isStronglySynchronizing_p4CounterWord`), and proves that
       evaluating `p4CounterWord` from the two reachable buffers `emptyBuffer` and
       `wordStep p4CounterPolicy emptyBuffer 2` yields distinct buffers, so `¬ IsSynchronizingWord`.
       In `Algo3Efficiency.lean`, `not_isControlledBy_p4CounterPolicy` shows that `tildeG` fails to
       control `wordStep p4CounterPolicy` over strongly synchronizing words.
     - Sharp repair: `IsCompatibleOnlyPolicy` captures policies whose decision `Φ x v` depends only on
       buffer slots whose entries are adjacent to `v` in `G` (satisfied by `FCFM` via
       `isCompatibleOnlyPolicy_fcfm` and `LCFM` via `isCompatibleOnlyPolicy_lcfm`). Under
       `IsCompatibleOnlyPolicy`, Theorem 3 (`thm_sufficient` and
       `wordEval_eq_emptyBuffer_of_isStronglySynchronizing`), `2p`-window control
       (`isControlledBy_wordStep_tildeG`), and Proposition 4 (`prop_detpatience_algo3`) are all proved.

4. **Compatibility Bound and Index Ordering in Corollary 1 and Theorem 4 (Section 4.3.2, `Perfect_Sample_Matching_R2_2.tex:837-923`)**
   - *Source statement and proof*:
     1. Equation for `x^{i,j}(k)` at `k = p` (L843) writes `0_{2p}` instead of `0_p`.
     2. The proof of Corollary 1 (L861-862) asserts `2 ≤ T(u(0), w_j)`.
     3. The proof of Theorem 4 (L883) defines `j^*` using
        `∃ i ∈ ⟦2p - j; p⟧, w_i - w_j`, and (L906-911) argues that the differing item `a` in
        `u(k^*)` survives to match `w_{j^*}`.
   - *Observations*:
     1. Buffers have length `p`, so at `k = p` the buffer is `0_p` (`emptyBuffer`).
     2. On the complete graph `K_2` with `p = 1`, `w = [0, 1]`, `i = 0`, `j = 1`, we have `w_0 - w_1`,
        yet after feeding `w_1 = [0]` into `x^{0,1}(0) = [0]`, the two `0`s do not match and only a
        single `0` remains in `u(0) = [0]`, so `T(u(0), 1) = 1 < 2`.
     3. Writing `i ∈ ⟦2p - j, p⟧` reverses the index condition `j ≤ p + i` (`i ≥ j - p` in
        0-based indexing) from Definition 9 (strong synchronization, Section 4.3.2), and counting
        total compatible slots `compatCount` across all positions does not ensure the unique
        differing compatible item in `u(k^*)` is still in the buffer at step `j^* - p` (an item at
        slot `m < j^* - p` would expire before `w_{j^*}` arrives).
   - *Resolution (`Papers.arxiv_2202_09341.FCFMCharacterization`)*:
     - Counterexample: `Papers.arxiv_2202_09341.not_two_le_compatCount_u0` formally disproves
       `2 ≤ T(u(0), w_j)` on `(K_2, p = 1, w = [0, 1])`.
     - Sharp repair: `bridgeBuffer` uses length-`p` `emptyBuffer` at `k = p`; `one_le_compatCountFrom_u0`
       establishes `1 ≤ compatCountFrom G (j - p) (u(0)) w[j]` (counting compatible slots at indices
       `≥ j - p`); `exists_bridge_step_from` obtains the step `k^*` for suffix-compatible counts
       `compatCountFrom G (j^* - p)`; and `cor_buffer` and `thm_fcfm` are proved in full.

5. **Dyadic Doubling Factor in Proposition 5 and Corollary 2 (Section 4.3.4, `Perfect_Sample_Matching_R2_2.tex:1051-1085`, `1110-1120`)**
   - *Source statement*: Proposition 5 (L1051-1059) asserts
     `𝔼[-T] ≤ 2p / q^{p,μ}` where `T = -p 2^I` is the starting time of Algorithm 3 (`I ≥ 1`).
     Corollary 2 (L1110-1115) deduces `𝔼[-T] ≤ 2p n^{2p} / N(G, p)` and
     `𝔼[I] ≤ 1 + (2p Log n - Log N(G, p)) / Log 2` for uniform `μ`.
   - *Observation*: In the proof of Proposition 5 (L1077-1085), the condition `2p K^n ≤ p 2^n` is
     equivalent to `-T ≤ p 2^n` whenever `2p K^n` happens to land inside the dyadic interval
     `(p 2^{n-1}, p 2^n]`, which only guarantees `-T < 4p K^1` (when `-T = p 2^n > 2p`, we can have
     `2p K^1 > p 2^{n-1}`, so `-T ≤ 4p K^1`, losing a factor of `2` from dyadic rounding). Even on
     small graphs with `p = 2`, the literal `2p` upper bound fails.
   - *Resolution (`Papers.arxiv_2202_09341.Algo3Efficiency`)*:
     - Counterexamples:
       - `Papers.arxiv_2202_09341.not_prop_saul` disproves `𝔼[-T] ≤ 2p / q^{p,μ}` on `K_2` with
         `p = 2` and `μ {0} = 49/50`, showing `2p / q^{p,μ} < 𝔼[-T]` (`≈ 4.33666 < 4.33887`).
       - `Papers.arxiv_2202_09341.not_cor_borneNunif_waitTime` disproves
         `𝔼[-T] ≤ 2p n^{2p} / N(G, p)` on the star graph `K_{1,19}` (`starGraph19`) with `p = 2` and
         uniform `μ` (`strongSynchroCount_starGraph19`: `N(K_{1,19}, 2) = 130322`,
         `≈ 4.91091 < 4.92253`).
     - Sharp repairs: `prop_saul_repaired` proves `𝔼[-T] ≤ 4p / q^{p,μ}` (via
       `algo3StopIter_integral_le`: `𝔼[I] ≤ 1 - log(q^{p,μ}) / log 2`), `cor_borneNunif_iter` proves
       the exact unchanged iteration bound `𝔼[I] ≤ 1 + (2p log n - log N(G, p)) / log 2`, and
       `cor_borneNunif_repaired` proves `𝔼[-T] ≤ 4p n^{2p} / N(G, p)`.

6. **Standing Trajectory Bound in Proposition 7 (Section 4.4, `Perfect_Sample_Matching_R2_2.tex:1658-1704`)**
   - *Source statement*: Proposition 7 (L1658-1669) states *"For any `n ∈ ℤ`"*
     that `Ŷ_n = 0` iff `∀ k ∈ ⟦1, p⟧, V̂_{n-k} = -1`.
   - *Observation*: The proof of `(ii) ⇒ (i)` explicitly invokes `Ŷ_{n-p} ≤ p + ε - 1` at L1680. That
     bound holds along any trajectory started at `0` (at least `p` steps earlier, or at a stationary
     version), but if the recursion is initialized at `n - p` from an arbitrary state `y > p + ε - 1`,
     `p` consecutive latency arrivals `-1` need not deplete `Ŷ` to `0`.
   - *Resolution (`Papers.arxiv_2202_09341.Latency`)*:
     - Counterexample: `Papers.arxiv_2202_09341.not_theolat_arbitrary_y` takes `p = 1`, `ε = 1/2`,
       and initial state `y = 2 > p + ε - 1` at time `-1` with all latency inputs `none`, giving
       `Ŷ_0 = 1 ≠ 0`.
     - Sharp repairs: `theolat` proves the equivalence for every `y : ℝ≥0` satisfying
       `(y : ℝ) ≤ p + ε - 1`, and `theolat_from_zero` proves the unguarded equivalence along any
       trajectory started from `0` at any time `k ≤ n - p`.

7. **Compatible-Only Policies in Proposition 8 (Section 4.4, `Perfect_Sample_Matching_R2_2.tex:1725-1735`)**
   - *Source statement*: Proposition 8 (L1725-1730) asserts that any strongly
     synchronizing word `w ∈ (V ∪ {-1})^*` is synchronizing in the latency deterministic model
     `(G, Φ, μ, p, γ)` for any admissible policy `Φ` (and conversely for `FCFM`), and L1735 deduces
     Algorithm 3 correctness.
   - *Observation*: As in Theorem 3 (Item 3 above), an arbitrary admissible latency policy may inspect
     incompatible or `.matched`/`.absent` buffer entries when choosing a match, breaking
     synchronization even for strongly synchronizing words.
   - *Resolution (`Papers.arxiv_2202_09341.Latency`)*:
     - Counterexample: `Papers.arxiv_2202_09341.not_theosync_general_admissible` lifts the
       `(P_4, p = 3)` construction (`p4LatencyCounterPolicy`, `p4LatencyCounterWord`) to a valid
       admissible latency policy and strongly synchronizing word that produces distinct stripped
       outputs from two reachable latency buffers.
     - Sharp repairs: `IsCompatibleOnlyLatencyPolicy` restricts `Φ` to depend only on compatible
       `.item` slots; `theosync_forward` proves the forward direction for any compatible-only latency
       policy, `theosync_converse` and `theosync_fcfm` prove the converse and equivalence for
       `latencyFCFM`, and `prop_latency_algo3` establishes unichainness, positive recurrence, and
       Algorithm 3 a.s. termination and stationarity.

8. **Slot-`0` Loss Events Beyond `FCFM` in Section 4.5 (`Perfect_Sample_Matching_R2_2.tex:1964-1976`)**
   - *Source statement*: Section 4.5 (L1964-1976) introduces
     `A_{i,j} = {x ∈ X̃ : x_1 = i}` for `(i, j) ∉ E` and writes the stationary loss-rate equation
     `ρ(i) = ∑_{j ∈ V} π(A_{i,j}) μ(j)` for general models `(G, Φ, μ, p)` (comparing `FCFM` and
     `ML`).
   - *Observation*: Under `FCFM`, an item `i` in the oldest slot `x_1` (the slot about to expire)
     is always matched whenever the incoming arrival `j` satisfies `(i, j) ∈ E`, so `i` is lost from
     slot `0` iff `(i, j) ∉ E`. Under general policies such as `LCFM` or `ML`, however, an arrival `j`
     with `(i, j) ∈ E` can be matched with a younger compatible item at some later slot `k > 0`,
     leaving `i` unmatched so that `x_1 = i` still reneges (`Φ x j ≠ some 0`). Summing only over
     `(i, j) ∉ E` therefore undercounts `ρ(i)` for non-`FCFM` policies such as `LCFM` or `ML`.
   - *Resolution (`Papers.arxiv_2202_09341.LossRate`)*:
     - Witness: `Papers.arxiv_2202_09341.lcfm_slot0_loss_at_adj` proves on `(K_2, p = 2)` under
       `LCFM` (`lcfmWordPolicy`) and uniform `μ` that `K_2.Adj 0 1`, yet at stationary states of `π`
       slot `0` is lost when arrival `1` matches slot `1` (`Φ x 1 ≠ some 0`), giving strictly positive
       excess over the non-adjacent sum.
     - Sharp formulation: `slot0LossPairs Φ i` captures `{ (x, v) | x 0 = some i ∧ Φ x v ≠ some 0 }`
       for any policy `Φ` (`stationaryLossRate_eq_prod_real` and ergodic convergence
       `ae_tendsto_lossFreq_of_isCompatibleOnlyPolicy`), while `slot0LossPairs_fcfm` and
       `stationaryLossRate_eq_sum_nonadj_fcfm` prove that this coincides exactly with
       `∑_{j, ¬ G.Adj i j} π({x | x 0 = some i}) μ({j})` when `Φ = fcfmWordPolicy G p`.

9. **Parity of `LCFM` Synchronizing-Word Length Remark (Section 4.3.2, `Perfect_Sample_Matching_R2_2.tex:926-931`)**
   - *Source statement*: Following Theorem 4, the prose remark at L927–929
     states that *"for the matching policy `LCFM` (Last Come, First Matched), it can be proven that
     there exists synchronizing words of length `⌊3p/2⌋`, so that any suffix of those words that
     would not satisfy the `p`-condition would still be a synchronizing word."*
   - *Observation*: On an odd patience `p = 1` over `K_2` (`⊤ : SimpleGraph (Fin 2)`), `⌊3·1/2⌋ = 1`,
     yet no word of length `1` synchronizes `lcfmWordPolicy`: after feeding `[v₀]`, a buffer `[u]`
     adjacent to `v₀` matches `u` and ends in `emptyBuffer` (`[none]`), whereas `emptyBuffer` ends in
     `[some v₀]`. For general `p`, matching away previously compatible items during the prefix takes
     `⌈p/2⌉ = (p + 1) / 2` steps followed by `p` identical arrivals, giving total length
     `⌈3p/2⌉ = p + (p + 1) / 2` (which equals `⌊3p/2⌋ = 3p/2` when `p` is even, and `⌊3p/2⌋ + 1` when
     `p` is odd).
   - *Resolution (`Papers.arxiv_2202_09341.DeterministicWords`)*:
     - Counterexample: `Papers.arxiv_2202_09341.not_lcfm_exists_sync_floor_three_halves` disproves
       the existence of a synchronizing word of length `⌊3p/2⌋ = 1` on `(K_2, p = 1)` under `LCFM`.
     - Sharp repair and witness:
       - `Papers.arxiv_2202_09341.lcfm_replicate_isSynchronizingWord` proves that for every simple
         graph `G`, every `p : ℕ`, and every vertex `v₀ : V`, the constant word
         `List.replicate (p + (p + 1) / 2) v₀` of length `⌈3p/2⌉` synchronizes `lcfmWordPolicy G p`
         to `fun _ ↦ some v₀`.
       - `Papers.arxiv_2202_09341.lcfm_replicate_even_isSynchronizingWord` specializes this to
         `3 * p / 2` whenever `p % 2 = 0` (`< 2 * p` for `p ≥ 2`).
       - `Papers.arxiv_2202_09341.lcfm_nonStronglySync_isSynchronizingWord_p2` witnesses the remark's
         conclusion on `(K_2, p = 2)`: `[1, 0, 0, 0]` fails `IsStronglySynchronizing` (`w[0] = 1` and
         `w[2] = 0` are adjacent in `K_2`), yet is synchronizing under `LCFM` because its length-`3`
         suffix `[0, 0, 0]` synchronizes `LCFM`.

10. **Deterministic-Policy Signature in Theorem 2 (Section 4.2, `Papers.arxiv_2202_09341.MatchingModel`)**
    - *Formalization choice*: `thm_perfectmatching` and `thm_perfectmatching_bounded` are stated for
      deterministic measurable admissible policies `Φ` (`IsAdmissibleMatchingPolicy`, with transition
      `matchingStep`), while randomized admissible policies (`IsAdmissibleRandMatchingPolicy`, with
      transition `matchingRandStep`) are formalized separately with joint measurability
      (`measurable_uncurry_matchingRandStep`) and infinite-server domination proved alongside the
      deterministic transition.
