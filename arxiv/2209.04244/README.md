# Window Expressions for Stream Data Processing (`arXiv:2209.04244v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of M. Praveen and S. Hitarth, *Window Expressions for Stream Data
Processing* (`arXiv:2209.04244v1`, 2022; later arXiv versions are titled *WEX: Formal Specifications
for Windows in Stream Processing*). All declarations live in `namespace Papers.arxiv_2209_04244` and
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Window Expressions for Stream Data Processing* (`arXiv:2209.04244v1`; later arXiv title: *WEX: Formal Specifications for Windows in Stream Processing*)
- **Author(s)**: M. Praveen, S. Hitarth
- **Copyright**: Copyright © 2022 M. Praveen, S. Hitarth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.04244v1 (`arXiv:2209.04244v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Summary |
| --- | --- |
| `Papers/arxiv_2209_04244/AlphabetTheory.lean` | Alphabet theories, Boolean/tag extensions, relational theories, Demri–D'Souza completion on `(ℚ, <)` vs `(ℤ, <)` |
| `Papers/arxiv_2209_04244/KSLA.lean` | `k`-SLAs, runs, determinism, totality, cleaning, dead states, input specifiers |
| `Papers/arxiv_2209_04244/KSLAClosure.lean` | Determinization, complementation, intersection/union, `k`-concatenation (plus literal counterexample), `k`-Kleene plus |
| `Papers/arxiv_2209_04244/SRE.lean` | Symbolic Regular Expressions and expressive equivalence with `k`-SLAs |
| `Papers/arxiv_2209_04244/SMSO.lean` | S-MSO syntax, block semantics, guard functoriality, word encoding |
| `Papers/arxiv_2209_04244/SMSOEquiv.lean` | Two-way expressive equivalence between S-MSO sentences and `k`-SLAs |
| `Papers/arxiv_2209_04244/WindowExpr.lean` | Guarded S-MSO windows, future-agnosticity, Window Expressions, `i_b = k` counterexample, forward translation |
| `Papers/arxiv_2209_04244/WindowExprToSMSO.lean` | Reverse translations from `WindowExpr` and `OptWindowExpr` to guarded S-MSO |
| `Papers/arxiv_2209_04244/StreamProcessor.lean` | Pane-based stream processor, literal-order counterexample, main loop invariant, correctness, stock-trend example |
| `Papers/arxiv_2209_04244/MemoryBound.lean` | `BoundedMemory`, `UnboundedWSI`, `UnboundedPanes`, Ramsey lemma, atomic-type pumping characterization |
| `Papers/arxiv_2209_04244/MemoryCounterexamples.lean` | Counterexamples for `UnboundedPanes` vs `UnboundedWSI` and the literal Section 6 `⇐` characterization on `(ℚ, <)` |
| `Papers/arxiv_2209_04244/ComputableEncodings.lean` | Arithmetic alphabet theory, `0`-SLA reachability kernel, and `Primcodable` encodings of finite `k`-SLAs, window systems, and S-MSO formulas |
| `Papers/arxiv_2209_04244/Undecidability.lean` | PCP reductions proving undecidability of `k`-SLA non-emptiness, S-MSO satisfiability, and bounded memory (for `k ≥ 1`), plus `k = 0` decidability |

## Formalization Coverage

All compiled definitions, lemmas, theorems, algorithms, and corollaries in `main.tex`
(`arXiv:2209.04244v1`) are formalized. The closing prose remark at `main.tex:1339-1355` (mentioning
decidability of the bounded-memory property under the completion property, explicitly described in
`arXiv:2209.04244v1` as *"beyond the scope of this paper"* with a citation to Demri–D'Souza /
Balbiani–Condotta) is not stated or proved as a formal theorem in `arXiv:2209.04244v1` and is not
formalized here. Undecidability reductions reuse the upstream binary Post's Correspondence Problem
undecidability theorem `Cslib.PostCorrespondence.not_computablePred_solvable_bool` from
`CslibFrontier.Computability.PostCorrespondence.Undecidable`.

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2209_04244.*`) |
| --- | --- |
| Definition 1 (`L286`): Alphabet theory | `AlphabetTheory`, `AlphabetTheory.Satisfiable`, `RelAlphabetTheory` |
| Definition 2 (`L303`): `k`-SLA | `KSLA`, `KSLA.WordRun`, `KSLA.Accepts`, `KSLA.language`, `KSLA.IsDeterministic`, `KSLA.IsTotal`, `KSLA.IsClean` |
| Lemma 1 (`L368`): Determinization | `KSLA.ksla_determinization`, `KSLA.language_determinize`, `KSLA.isDeterministic_determinize` |
| Lemma 2 (`L377`): Complementation | `KSLA.ksla_complementation`, `KSLA.language_complement` |
| Lemma 3 (`L392`): Intersection & Union | `KSLA.language_product`, `KSLA.language_union` |
| Lemma 4 (`L411`): `k`-Concatenation | `KSLA.ksla_concatenation`, `KSLA.language_concat`, `KSLA.ksla_kPlus` (and `KSLA.literal_concat_counterexample`) |
| Definition 3 (`L418`) & SRE–`k`-SLA equiv (`L430–436`) | `SRE`, `SRE.language`, `SRE.language_toKSLA`, `KSLA.language_toSRE`, `sre_iff_ksla_expressive` |
| Definition 4 (`L438`): S-MSO | `SMSOFormula`, `SMSOSentence`, `SMSOFormula.Realize`, `SMSOSentence.language`, `SMSOSentence.Satisfiable` |
| Definition 5 (`L475`) & S-MSO–`k`-SLA equiv (`L473–513`) | `AlphabetTheory.extendBool`, `AlphabetTheory.extendTag`, `SMSOSentence.language_toKSLA`, `KSLA.language_toSMSO`, `smso_iff_ksla_expressive` |
| Theorem 1 (`L515`): Undecidability (`k ≥ 1`) & `k = 0` sharpness | `not_computablePred_ksla_nonempty`, `computablePred_ksla_zero_langNonempty`, `not_computablePred_smso_satisfiable`, `solvable_iff_pcpFinKSLA_langNonempty` |
| Definition 6 (`L565`) & Future-agnosticity (`L579–580`) | `GuardedSMSO`, `GuardedSMSO.RecognizesWindow`, `GuardedSMSO.future_agnostic` |
| Definition 7 (`L592`) & Window Expr–S-MSO equiv (`L588–590`, `L1469–1581`) | `WindowExpr`, `OptWindowExpr`, `guardedSMSO_to_windowExpr`, `windowExpr_to_guardedSMSO`, `guardedSMSO_to_optWindowExpr`, `optWindowExpr_to_guardedSMSO` (and `windowExpr_start_k_counterexample`) |
| Algorithm 1 (`L778`): Skeleton stream processor | `Pane`, `ProcessorState`, `stepProcessor`, `runProcessor`, `emittedAtStep` (and `literal_processor_counterexample`) |
| Lemma 5 (`L888`): Main loop invariant | `main_loop_invariant`, `prefState_runProcessor`, `mem_wsi_sound`, `mem_wsi_complete` |
| Corollary 1 (`L912`): Processor correctness | `processor_correctness`, `wsiCard_le_panes_length` |
| Section 5 Example 3 (`L1017–1030`): Stock trends | `stockTrendPA`, `stockTrendWA`, `stock_trend_example` |
| Definition 8 (`L1106`): Bounded memory & Undecidability (`L1117`) | `KSLA.IsInputSpecifier`, `KSLA.ConformsTo`, `BoundedMemory`, `not_computablePred_boundedMemory` |
| Completion property (`L1129–1149`): `(ℚ, <)` vs `(ℤ, <)` | `RelAlphabetTheory.HasCompletionProperty`, `ratLtTheory_hasCompletionProperty`, `intLtTheory_not_hasCompletionProperty` (and `ratLtTheory_not_hasLiteralCompletionProperty`) |
| Lemma 6 (`L1150`): Memory characterization | `UnboundedWSI`, `UnboundedPanes`, `unboundedPanes_of_unboundedWSI`, `not_boundedMemory_of_unboundedWSI`, `AtomicPumpable`, `unbounded_wsi_iff_atomicPumpable` (and `unbounded_panes_bounded_wsi_example`, `literal_memory_char_counterexample`) |

## Formalization Notes

During formalization of `arXiv:2209.04244v1` (`main.tex`), several statements, side conditions, and
constructions in the compiled source required minor technical refinements or explicit
clarifications to hold unconditionally. Where a literal formulation fails, we proved a compiling
counterexample theorem and then formalized the sharp repaired version along with all downstream
results.

1. **Run length indexing (`main.tex:345-350`, `arXiv:2209.04244v1`)**: The text writes a run on a
   length-`n` word `w = a₀ … a_{n-1}` as a sequence `(q₀, …, q_{n-k-1})`, which contains `n - k`
   states rather than the `n - k + 1` states required for the `n - k` lookback transitions at
   indices `k, …, n - 1`. In `KSLA.WordRun`, a run on `w` (with `|w| ≥ k + 1`) is a sequence of
   `n - k + 1` states `(q₀, …, q_{n-k})` linked by the `n - k` blocks of `blockList k w`.

2. **Literal `k`-concatenation construction when `q₀¹ ∈ F₁` (`main.tex:1434-1443`, `arXiv:2209.04244v1`)**:
   In the proof of Lemma 4 (Appendix A), copying outgoing transitions from `q₀²` onto states in
   `F₁` (`δ(q, q') = δ₂(q₀², q')` for `q ∈ F₁, q' ∈ Q₂`) is unsound whenever `q₀¹ ∈ F₁` (or `F₁`
   has outgoing transitions): because words in a `k`-SLA language have length `≥ k + 1`,
   `q₀¹ ∈ F₁` does not cause `S₁` to accept length-`k` words, yet `S` can jump immediately from
   `q₀¹` into `Q₂` on the first transition without first reading a word in `L(S₁)`.
   `KSLA.literal_concat_counterexample` demonstrates this failure for any nonempty alphabet `α`
   and alphabet theory `𝒜` when `S₁.init ∈ S₁.final`. `KSLA.concat` repairs this via a clean
   tagged disjoint-union construction (`KSLA.language_concat`, `KSLA.ksla_concatenation`).

3. **SRE Kleene star vs. minimum word length `k + 1` (`main.tex:428-429`, `arXiv:2209.04244v1`)**:
   Every `k`-SLA language consists exclusively of words of length `≥ k + 1` (`main.tex:353`), while
   the `n = 0` case of Kleene star `R*` would include length-`k` (or empty) words with no
   transitions. In `SRE.lean` (`SRE.language`, `kPlusLang`), the Kleene operator is interpreted as
   `k`-Kleene plus (`n ≥ 1`, `R⁺`), yielding the exact bidirectional equivalence
   `sre_iff_ksla_expressive`.

4. **Window start boundary `i_b = k` and split position in Appendix B (`main.tex:598-602`, `main.tex:1469-1553`, `arXiv:2209.04244v1`)**:
   Definition 7 defines `(i_b, i_e) ∈ [k, |w| - 1]²` as recognized by `(r, r')` when
   `w[0 : i_b - 1] ∈ L(r)` and `w[i_b - k : i_e] ∈ L(r')`. At `i_b = k`, the prefix `w[0 : k - 1]`
   has length `k < k + 1` and cannot belong to any `k`-SLA/SRE language, so no `WindowExpr` can
   recognize any window with `i_b = k`; moreover, the forward translation proof in Appendix B
   (`main.tex:1490-1504`) splits at transition `t_b` rather than `t_b - 1`, which shifts the prefix
   by one element. `windowExpr_start_k_counterexample` proves that `GuardedSMSO.top` recognizes
   `(k, k)` whereas no `WindowExpr` can recognize `(k, k)`. We prove both the sharp `WindowExpr`
   equivalence on all windows with `k + 1 ≤ i_b` (`guardedSMSO_to_windowExpr`,
   `windowExpr_to_guardedSMSO`) and an exact bidirectional equivalence for all windows
   `(i_b, i_e) ∈ [k, |w| - 1]²` using `OptWindowExpr` (`Option SRE × SRE`, where `none` represents
   the `i_b = k` boundary; `guardedSMSO_to_optWindowExpr`, `optWindowExpr_to_guardedSMSO`).

5. **Step order in Algorithm 1 (`main.tex:812-830`) and lookback prefix in Lemma 5 / Corollary 1 (`main.tex:899`, `main.tex:916`, `arXiv:2209.04244v1`)**:
   In Algorithm 1's main loop, checking `PrefixState ∈ PA.final` and inserting `x + 1` into
   `WindowStartIndices(init_WA)` occur *before* window emission and pane closing/opening, which in
   turn occur *before* the `PrefixState` and `WindowStartIndices` transition updates at the end of
   the loop. When both `PA.init ∈ PA.final` and `WA.init ∈ WA.final`, inserting `x + 1` before
   emitting (without guarding `1 ≤ t`) causes the first iteration (`t = 0`, `x = k - 1`) to emit the
   invalid inverted window `(k, k - 1)`, as proved in `literal_processor_counterexample` (over any
   nonempty alphabet `α` and alphabet theory `𝒜`). In addition, Lemma 5 (`main.tex:899`) requires
   `1 ≤ t` (since only `k < k + 1` symbols have been read at `t = 0`), and both Lemma 5 (item 2)
   and Corollary 1 (`main.tex:916`) omit the `k`-element lookback offset (`w[i + 1 - k : n]` and
   `w[x + 1 - k : y] ∈ L(WA)` with `k ≤ x < y`, rather than `w[i + 1 : n]` and `w[x + 1 : y]`).
   `stepProcessor` performs emission before inserting `x + 1` (and guards the `PA.final` trigger
   by `1 ≤ t`), yielding `main_loop_invariant` (Lemma 5) and `processor_correctness` (Corollary 1)
   for all streams and lookbacks `k : ℕ` (including `k = 0`).

6. **Literal completion property on `(ℚ, <)` (`main.tex:1129-1137`, `arXiv:2209.04244v1`)**:
   The text defines the completion property by quantifying over every satisfiable set of atomic
   formulas `Φ` over `V`, every subset `V' ⊆ V`, and every partial valuation `v' : V' → Σ`
   satisfying `Φ ↾ V'`, requiring an extension `v : V → Σ` satisfying `Φ`
   (`HasLiteralCompletionProperty`). Because `Φ` is not required to be a complete quantifier-free
   atomic type (Demri–D'Souza, 2002), `Φ ↾ V'` can omit constraints implied by `Φ` (for instance,
   `Φ = {x < z, z < y}` has `Φ ↾ {x, y} = ∅`). `ratLtTheory_not_hasLiteralCompletionProperty` proves
   that `(ℚ, <)` does not satisfy `HasLiteralCompletionProperty`. Under the standard
   complete-atomic-type formulation (`RelAlphabetTheory.HasCompletionProperty`), we prove both
   `ratLtTheory_hasCompletionProperty` (that `(ℚ, <)` satisfies completion) and
   `intLtTheory_not_hasCompletionProperty` (that `(ℤ, <)` does not).

7. **Section 6 memory characterization (`main.tex:1150-1178`, `arXiv:2209.04244v1`)**:
   Two distinct issues occur in Lemma 6:
   - *WSI growth vs. pane growth*: The proof equates `¬ BoundedMemory` with unbounded `|WSI|`.
     While `UnboundedWSI` implies both `UnboundedPanes` (`unboundedPanes_of_unboundedWSI`) and
     `¬ BoundedMemory` (`not_boundedMemory_of_unboundedWSI`), the converse fails:
     `unbounded_panes_bounded_wsi_example` constructs, for every `k : ℕ`, a deterministic total
     system over `(ℚ, <)` (with `Infinite ℚ` and `ratLtTheory.HasCompletionProperty (Fin (k + 1))`)
     whose `|WSI|` is at most `1` at every step yet whose pane list grows without bound
     (`UnboundedPanes` and `¬ BoundedMemory`, while both `¬ LiteralPumpable` and
     `¬ AtomicPumpable` hold).
   - *Pumping condition (`⇐` direction)*: The literal pumping condition (`LiteralPumpable`) fixes
     the automaton states of `S`, `PA`, and `WA` on the prefixes `w₁` and `w₁w₂` and enforces
     identical first-`k` transition sequences (`runStates ... (take k)`) on `w₂` and `w₃`
     (condition 5), without requiring the final `k`-element lookback windows of `w₁` and `w₁w₂`
     to realize the same complete atomic type (`atomicType`). `literal_memory_char_counterexample`
     exhibits a concrete deterministic total system `(S, PA, WA)` over `(ℚ, <)` with `k = 3`
     (which satisfies `HasCompletionProperty` and `LiteralPumpable`) that nonetheless satisfies
     `BoundedMemory` with `|WSI| ≤ 7` and `|P| ≤ 8` on every conforming stream.
   - *Sharp repair*: Strengthening the pumping condition to `AtomicPumpable` (requiring matching
     complete atomic types on the `k`-element boundaries so Demri–D'Souza completion can glue
     iterated copies of `w₂`) yields the exact bidirectional characterization
     `unbounded_wsi_iff_atomicPumpable`: `UnboundedWSI ↔ AtomicPumpable`.

8. **Lookback restriction `1 ≤ k` for undecidability (`main.tex:515-532`, `main.tex:1117`, `arXiv:2209.04244v1`)**:
   `not_computablePred_ksla_nonempty`, `not_computablePred_smso_satisfiable`, and
   `not_computablePred_boundedMemory` prove undecidability for every lookback `k ≥ 1`. This side
   condition is necessary and sharp: when `k = 0`, each lookback block depends only on a single
   letter, so `computablePred_ksla_zero_langNonempty` proves that `FinKSLA.LangNonempty (k := 0) 𝒜`
   is computable (`ComputablePred`) over any alphabet theory with computable `𝒜.Satisfiable`.

9. **Finite relational signature (`[Finite sig.Rel]`) in Section 6 (`main.tex:286-294`, `main.tex:1119-1122`, `main.tex:1150-1178`, `arXiv:2209.04244v1`)**:
   In `MemoryBound.lean`, `atomicPumpable_of_unboundedWSI` and `unbounded_wsi_iff_atomicPumpable`
   take `[Finite sig.Rel]` as an explicit typeclass hypothesis so that the collection of atomic
   formulas (`AtomicFormula`) on `Fin (k + 1)` variables—and hence the set of complete atomic types
   (`atomicType`) over `k`-element lookback boundaries—is finite for the pigeonhole/Ramsey
   extraction.

10. **S-MSO free-variable index domain `[k, |w| - 1]` (`main.tex:462-468`, `main.tex:598`, `main.tex:1460-1465`, `arXiv:2209.04244v1`)**:
    Section 2 (`main.tex:463-464`) writes the S-MSO variable range as `[k - 1, |w| - 1]`, whereas
    atomic formulas `[φ](x)` evaluate blocks `w[x - k : x]` of length `k + 1` (so `x = k - 1`
    would refer to left endpoint `-1`, and both Section 3 at `main.tex:598` and Appendix B at
    `main.tex:1460-1465` use the valid lookback positions `[k, |w| - 1]`). In `SMSO.lean`
    (`SMSOFormula.Realize`, `encodeWord`), first- and second-order variables range over
    `Fin (blockList k w).length`, corresponding bijectively (`t ↦ t + k`) to `[k, |w| - 1]`.

11. **Section 5 Example 3 stock-trend query over `(ℚ, <)` (`main.tex:1017-1026`, `arXiv:2209.04244v1`)**:
    `stockTrendPA`, `stockTrendWA`, and `stock_trend_example` formalize the concrete `k = 1`
    stock-market trend example from `main.tex:1017-1026` (`PA = True*`, `WA = (x₀ > x_{-1})`),
    instantiated over the decidable rational order theory `(ℚ, <)` (`ratLtTheory`) in place of the
    abstract reals mentioned in the prose.
