# Privacy-Preserving Record Linkage Using Local Sensitive Hash and Private Set Intersection

Lean 4 (`v4.36.0`) formalization of:

> Allon Adir, Ehud Aharoni, Nir Drucker, Eyal Kushnir, Ramy Masalha, Michael Mirkin, Omri Soceanu,
> *Privacy-preserving record linkage using local sensitive hash and private set intersection*,
> `arXiv:2203.14284` (DOI: `10.1007/978-3-031-16815-4_22`).

## Scope & Verification Summary

This package formalizes all mathematical definitions, observations, lemmas, corollaries,
algorithms, cryptographic assumptions, protocol specifications, and theorems from `arXiv:2203.14284`
(`main.tex`), verified unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero new axioms. Section 5
(`sec:expr`) reports empirical software benchmarks rather than mathematical theorems and is
therefore outside formalization scope. For Theorem 1 (`th:pprl`) and Figure 5 (`fig:pprlproto`),
the formalization proves explicit counterexamples to four literal discrepancies against Definition 3
on deduplicated datasets alongside sharp repaired correctness and computational DDH privacy
theorems; see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Privacy-preserving record linkage using local sensitive hash and private set intersection*
- **Author(s)**: Allon Adir, Ehud Aharoni, Nir Drucker, Eyal Kushnir, Ramy Masalha, Michael Mirkin, Omri Soceanu
- **Copyright**: Copyright © 2022 Allon Adir, Ehud Aharoni, Nir Drucker, Eyal Kushnir, Ramy Masalha, Michael Mirkin, Omri Soceanu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.14284 (`arXiv:2203.14284`); DOI: https://doi.org/10.1007/978-3-031-16815-4_22
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Upstream Reuse

Root export module: `Papers/arxiv_2203_14284.lean` (re-exporting all five modules below under
`namespace Papers.arxiv_2203_14284`).

| Module | Paper Sections Covered | Key Upstream Declarations Reused |
|---|---|---|
| `Papers/arxiv_2203_14284/LSH.lean` | §2.1–2.2 (`sec:ER`, `sec:LSH`), Ex. 1–2, Obs. 1–2, App. C (`sec:jaccard`), App. E (Algs. 1–3) | `Cslib.Probability.jaccard`, `Cslib.Probability.jaccard_eq_div`, `Cslib.Probability.minHash`, `Cslib.Probability.collisionProb_minHash`, `Cslib.Probability.orCollisionProb_andHash_minHash`, `Cslib.Probability.sCurve`, `SimpleGraph.IsBipartite` |
| `Papers/arxiv_2203_14284/WeightedMinHash.lean` | App. D (`sec:weights`), Lemma 1 (`lemma_weighted`) | `TauCeti.Probability.uniformMeasure`, `TauCeti.Probability.cdf_uniformMeasure`, `TauCeti.Probability.ae_mem_Ioc_uniformMeasure`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.HasLaw`, `MeasureTheory.Measure.eq_of_cdf` |
| `Papers/arxiv_2203_14284/SecurityAssumptions.lean` | App. A (`app:secdef`: DDH, CDH, OMDH), §2.3 (`fig:dhpsi`: one-side & mutual DH-PSI) | `Cslib.Crypto.PrimeOrderGroupFamily.{DDH,CDH,DiscreteLog,WordCDH}`, `Cslib.Crypto.DecodablePrimeOrderGroupFamily`, `Cslib.Turing.MultiTapeTM.IsOraclePPTOn`, `Cslib.Turing.MultiTapeTM.IsPPTOn` |
| `Papers/arxiv_2203_14284/PPRL.lean` | §3 (`sec:pprl`: Defs. 3–6, Cor. 1), App. C leakage composition, §4.1 (`sec:card`: N-PPRL variants) | `Cslib.Crypto.Game`, `Mathlib.Data.Finset.Card` |
| `Papers/arxiv_2203_14284/LSHPSIProtocol.lean` | §4 (`sec:solution`, Fig. 5, Thm. 1 `th:pprl`): counterexamples, repaired correctness, DDH privacy | `Cslib.Crypto.PrimeOrderGroupFamily.{DDH,multiDDHRealTupleLaw,multiDDHRandomTupleLaw,multiDDHRerandomizeLaw,ddhFixedURerandomizeComp}`, `Cslib.Crypto.Game.Indistinguishable` |

## Formalization Notes

All references below are to the staged source `main.tex`
(`arXiv:2203.14284`).

1. **Theorem 1 (`th:pprl`, `main.tex:617-630`) and Figure 5 (`fig:pprlproto`, `main.tex:560-605`) — four protocol/privacy clarifications with counterexamples and sharp repairs:**
   - **Step 4 permutation indexing (`main.tex:574,597`):** Step 1(b) builds block $i$ from
     $D_s(\pi_s(i))$, whereas Step 4 recovers $D_s(\pi_s^{-1}(i))$. Whenever $\pi_s^2 \neq \mathrm{id}$
     (for instance a 3-cycle on $N_s = 3$ distinct records over `ZMod 7`), literal Step 4 outputs a
     non-matching record (`Papers.arxiv_2203_14284.literal_step4_perm_counterexample`). Using
     consistent indexing $D_s(\pi_s(i))$ restores exact correctness
     (`Papers.arxiv_2203_14284.lshPsi_correct`, `Papers.arxiv_2203_14284.lshPsi_pairOutput_correct`).
   - **Untagged cross-band collisions (`main.tex:387,589`):** Definition LSH applies a single hash
     function $G$ across all $B$ bands and Step 3 checks flat membership in $L_r''$. When band $j$
     of $s$ agrees with band $j' \neq j$ of $r$, literal Step 3 reports a match even though
     `LSHMatch(s, r) = 0` (`Papers.arxiv_2203_14284.literal_step3_crossBand_counterexample`).
     Domain-separating the hash input by band index (`H : Fin B × Sig → G`) eliminates cross-band
     false matches (`Papers.arxiv_2203_14284.lshPsi_correct`,
     `Papers.arxiv_2203_14284.lshPsi_pairOutput_correct`).
   - **Intra-dataset LSH collision leakage (`main.tex:483,580-584,617-628`):** Even on deduplicated
     datasets of distinct records, deterministic DH masking $x \mapsto sk_p \cdot H(x)$ preserves
     equalities between band signatures inside $L_s'$ and $L_r'$ (even when $res = \emptyset$ and
     $B = 1$). A deterministic collision test achieves distinguishing advantage at least $1/2$
     against every simulator given only $N_s$ (for $P_r$'s view) or $(res, N_r)$ (for $P_s$'s view),
     as proved in `Papers.arxiv_2203_14284.literal_senderPrivacy_def3_refuted` (instantiated in
     `Papers.arxiv_2203_14284.literal_senderPrivacy_def3_refuted_witness`) and
     `Papers.arxiv_2203_14284.literal_receiverPrivacy_internalCollision_refuted`. Under
     `PrimeOrderGroupFamily.DDH` in the random oracle model (with strictly nonzero keys
     `(ZMod q)ˣ`), `Papers.arxiv_2203_14284.lshPsi_sender_privacy_of_ddh` proves full Definition 3
     sender privacy when $L_s$ has no internal collisions, while
     `Papers.arxiv_2203_14284.lshPsi_sender_leakagePrivacy_of_ddh` and
     `Papers.arxiv_2203_14284.lshPsi_receiver_leakagePrivacy_of_ddh` prove exact computational
     simulation privacy parameterized by the band-collision/intersection pattern for arbitrary
     datasets.
   - **Multi-band match multiplicity leakage (`main.tex:483,617-628,790`):** For $B \ge 2$, even
     when $N_s = N_r = 1$ (zero internal collisions), $P_s$ learns the exact number $h \in
     \{1, \dots, B\}$ of matching bands (as leveraged in Appendix C.2.1, `main.tex:790`), which
     exceeds the binary `LSHMatch` indicator of Definition 3 and gives advantage at least $1/2$
     against any binary-output simulator
     (`Papers.arxiv_2203_14284.literal_receiverPrivacy_bandCount_refuted`). In the single-band
     collision-free regime ($B = 1$), `Papers.arxiv_2203_14284.lshPsi_receiver_exactPrivacy_of_ddh`
     recovers exact Definition 3 computational receiver privacy from `PrimeOrderGroupFamily.DDH`.
   - **Cryptographic assumption in Theorem 1's proof (`main.tex:625`):** The informal proof invokes
     the discrete-logarithm assumption for pseudorandomness of masked group elements; in the random
     oracle model, distinguishing DH-masked tuples from uniform random elements requires the
     stronger DDH assumption (defined in Appendix A, `main.tex:710-717`), from which all four
     computational privacy theorems above are proved directly.

2. **Corollary 1 (`cor:priv`, `main.tex:487-489`):** The bound $\tau \cdot |res| / N_r$ holds when
   $\tau$ bounds the false-discovery proportion among reported matches (`|falsePositivePairs| ≤
   τ * |reportedMatchPairs|`), matching `main.tex:491`'s discussion that the leakage depends on
   `res`. This is formalized in `Papers.arxiv_2203_14284.corollary_pprl_leakage_bound`.

3. **Section 4.1 N-PPRL (`sec:card`, `main.tex:642-647`):** Intra- and inter-record permutations
   preserve the count of matched sender records
   (`Papers.arxiv_2203_14284.intraInterPerm_preserves_matchedRecordCount`), which coincides with
   Definition 6's matching-pair count $N_{s \cap r}$ under 1-to-1 linkage
   (`Papers.arxiv_2203_14284.matchedRecordCount_eq_nPPRLIdealCount_of_unique`). When a single
   sender record matches multiple receiver records, the matched-sender count strictly undercounts
   $N_{s \cap r}$ (`Papers.arxiv_2203_14284.matchedRecordCount_lt_nPPRLIdealCount_example`).

4. **Appendix D Lemma 1 (`lemma_weighted`, `main.tex:824-828`):** The statement introduces
   $H_1, \dots, H_n$ before defining $Y = \min(H_1, \dots, H_w)$ for a positive integer weight $w$;
   `Papers.arxiv_2203_14284.lemma_weighted` indexes the i.i.d. $\mathrm{Uniform}[0, 1]$ family by
   `Fin w` with `hw : 0 < w`.

## Statement Fidelity Table

| Item | Source Location | Lean Declaration | Module | Status | Hypotheses / Statement Notes | Non-Vacuity / Witness |
|---|---|---|---|---|---|---|
| ER graph & indicators ($Eq, I^\mu_t, G$) | §2.1 `main.tex:317-332` | `eqIndicator`, `similarityIndicator`, `erEdges`, `erBipartiteGraph`, `erBipartiteGraph_isBipartite` | `LSH` | `FAITHFUL` | Exact bipartite graph on `D_s ⊕ D_r` | `erBipartiteGraph_isBipartite` |
| $k$-Shingles & Jaccard index (Eq. 1) | §2.2 `main.tex:344-348` | `shingleList`, `shingles`, `jaccardIndex`, `jaccardIndex_eq_div` | `LSH` | `FAITHFUL` | `jaccardIndex` abbrevs `Cslib.Probability.jaccard` | `example1_jaccard5` |
| Example 1 ($k = 5, 11$ Jaccard) | §2.2 `main.tex:350-367` | `example1_shingles5_card`, `example1_jaccard5`, `example1_jaccard11` | `LSH` | `FAITHFUL` | Exact character-level strings (`19, 18`, `15/22`, `9/16`) | Direct ground theorems |
| Def. Min-Hash | §2.2 `main.tex:371-376` | `minHash`, `minHashOfHash`, `minHashOfHash_perm_eq` | `LSH` | `FAITHFUL` | `minHash` abbrevs `Cslib.Probability.minHash` | `observation_minHash_jaccard` |
| Observation 1 (`obs:mihashjac`) | §2.2 `main.tex:379-382` | `observation_minHash_jaccard`, `observation_minHash_records` | `LSH` | `FAITHFUL` | Direct recall of `Cslib.Probability.collisionProb_minHash` | `lsh_example_nonvacuous` |
| Def. LSH & `LSHMatch` | §2.2 `main.tex:386-410` | `lshBand`, `lshSignature`, `lshSignatureList`, `lshMatch` | `LSH` | `FAITHFUL` | Banded signature vector & match indicator | `lsh_example_nonvacuous` |
| Observation 2 (`eq:P_J`) & Ex. 2 | §2.2 `main.tex:412-423` | `observation_lshMatch_prob`, `lsh_example_nonvacuous` | `LSH` | `FAITHFUL` | Builds on `Cslib.Probability.orCollisionProb_andHash_minHash` for injective `G` | `lsh_example_nonvacuous` ($B=25, R=4$) |
| One-side & mutual DH-PSI (Fig. 3) | §2.3 `main.tex:430-453` | `dhPsiRound1`, `dhPsiRound2`, `dhPsiOutput`, `dhPsi_correct`, `dhPsi_card_eq`, `mutualDhPsi_correct` | `SecurityAssumptions` | `FAITHFUL` | Prime-order group `[Fact q.Prime]`, nonzero keys, `InjOn H (D_s ∪ D_r)` | `dhPsi_nonvacuous` (`ZMod 7`) |
| Definition 3 (PPRL, `def:pprl`) | §3 `main.tex:475-485` | `pprlIdealOutput`, `TwoPartyProtocol`, `PPRLCorrect`, `PPRLPerfectPrivacy`, `IsPPRL` | `PPRL` | `FAITHFUL` | Full correctness and simulation privacy clauses | `pprl_definitions_nonvacuous` |
| Corollary 1 (`cor:priv`) | §3 `main.tex:487-489` | `corollary_pprl_leakage_bound` | `PPRL` | `FAITHFUL` | `D_r.Nonempty`, `InjOn enc D_r`, `|FP| ≤ τ * |reported|` (see Note 2) | `corollary_pprl_leakage_bound_nonvacuous` |
| Definition 4 (Revealing PPRL, `def:rpprl`) | §3 `main.tex:495-508` | `revealingReceiverSet`, `revealingSenderSet`, `IsRevealingPPRL`, `revealingPPRL_decrypt_correct` | `PPRL` | `FAITHFUL` | Includes correctness, privacy, and decryption construction | `pprl_definitions_nonvacuous` |
| Definition 5 (Mutual PPRL, `def:mpprl`) | §3 `main.tex:511-525`, §4.1 `main.tex:640` | `mutualPPRLSenderOutput`, `mutualPPRLReceiverOutput`, `IsMutualPPRL`, `mutualPPRL_from_two_pprl` | `PPRL` | `FAITHFUL` | Includes two-run construction for symmetric indicators | `pprl_definitions_nonvacuous` |
| Definition 6 (N-PPRL, `def:npprl`) | §3 `main.tex:531-541` | `nPPRLIdealCount`, `IsNPPRL` | `PPRL` | `FAITHFUL` | Exact pair-count functionality & privacy | `pprl_definitions_nonvacuous` |
| Theorem 1 (`th:pprl`) & Fig. 5 | §4 `main.tex:560-630` | Counterexamples `literal_step4_perm_counterexample`, `literal_step3_crossBand_counterexample`, `literal_senderPrivacy_def3_refuted`, `literal_receiverPrivacy_internalCollision_refuted`, `literal_receiverPrivacy_bandCount_refuted`; repairs `lshPsi_correct`, `lshPsi_pairOutput_correct`, `lshPsi_sender_privacy_of_ddh`, `lshPsi_sender_leakagePrivacy_of_ddh`, `lshPsi_receiver_leakagePrivacy_of_ddh`, `lshPsi_receiver_exactPrivacy_of_ddh` | `LSHPSIProtocol` | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` | Four literal discrepancies refuted on deduplicated inputs; sharp correctness & ROM DDH privacy proved | `literal_senderPrivacy_def3_refuted_witness`, `lshPsi_correct_nonvacuous` |
| N-PPRL intra/inter permutations | §4.1 `main.tex:642-647` | `IntraInterPerm`, `matchedRecordCount`, `intraInterPerm_preserves_matchedRecordCount`, `section41_flatPerm_ambiguous_example`, `matchedRecordCount_eq_nPPRLIdealCount_of_unique`, `matchedRecordCount_lt_nPPRLIdealCount_example` | `PPRL` | `FAITHFUL` | Distinguishes flat vs. block perms & 1-to-1 vs. many-to-1 (see Note 3) | `section41_flatPerm_ambiguous_example`, `matchedRecordCount_lt_nPPRLIdealCount_example` |
| Defs. DDH, CDH, OMDH | App. A `main.tex:708-734` | `DDH`, `CDH`, `DiscreteLog`, `OMDH`, `ddh_implies_cdh`, `cdh_implies_discreteLog`, `OMDH.wordCDH`, `OMDH.cdh`, `OMDH.discreteLog` | `SecurityAssumptions` | `FAITHFUL` | DDH/CDH/DLog recall `Cslib.Crypto.PrimeOrderGroupFamily`; OMDH proved to imply WordCDH/CDH/DLog | Upstream `PrimeOrderGroupFamily` reductions |
| Appendix C tuning, scoring & composition | App. C `main.tex:751-805` | `sCurve_mono_bands`, `sCurve_antitone_rows`, `jaccardConfidenceInterval`, `confidence_radicand_eq_binomial_var`, `jaccardIndex_eq_inter_div_add_sub`, `jaccard_lsh_composed_leakage_bound` | `LSH`, `PPRL` | `FAITHFUL` | Monotonicity in $B, R$, Eq. `eq:95conf2`, exact Jaccard formula, composed leakage | `jaccardConfidenceInterval_lo_le_hi` |
| Lemma 1 (`lemma_weighted`) | App. D `main.tex:824-838` | `weightedHashTransform`, `minUniform`, `cdf_minUniform`, `cdf_weightedHashTransform`, `lemma_weighted`, `hasLaw_weightedHashTransform` | `WeightedMinHash` | `FAITHFUL` | Full measure-theoretic equality of laws over `TauCeti.Probability.uniformMeasure 0 1` (see Note 4) | `lemma_weighted_nonvacuous` (`Fin 3`) |
| Algorithms 1–3 (`alg:lsh-REC`, `alg:get-shingles`, `alg:lsh-FG`) | App. E `main.tex:846-929` | `FieldGroupSpec`, `FieldGroupEntry`, `buildFieldGroup`, `getWeightedShingles`, `calcH`, `calcH_nonneg`, `calcH_lt_maxVal`, `lshFG` | `LSH` | `FAITHFUL` | Exact `MP = 2^61 - 1`, `maxVal = 2^32`, weighted `CalcH` invariants | `calcH_nonneg`, `calcH_lt_maxVal` |
