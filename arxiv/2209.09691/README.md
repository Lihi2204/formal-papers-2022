# Formalization of `arXiv:2209.09691v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hao Shi, Zhengyi Jiang, Zhongyi Huang, Bo Bai, and Hanxu Hou, *"Two Piggybacking Codes with Flexible Sub-Packetization to Achieve Lower Repair Bandwidth"* (`arXiv:2209.09691v1`), all placed strictly inside `namespace Papers.arxiv_2209_09691`.

## Formalization Notes

The notes below record mathematical statement discrepancies and typographical formalization notes identified in Hao Shi, Zhengyi Jiang, Zhongyi Huang, Bo Bai, and Hanxu Hou, *"Two Piggybacking Codes with Flexible Sub-Packetization to Achieve Lower Repair Bandwidth"* (`arXiv:2209.09691v1`, `piggyback-v9.tex`), together with the amended Lean statements and compiling counterexamples inside `namespace Papers.arxiv_2209_09691`.

### 1. Section II Lemma 2(ii) & Section III.B: Self-Referential `(m, L) = (r, 1)` Boundary Case

- **Source location**: `piggyback-v9.tex` (`arXiv:2209.09691v1`), Section II, Lemma 2(ii) (, lines 311–312, 332–338) and Section III.B (, lines 395–404).
- **Source statement**: Under the standing assumptions `r = n - k \ge 4`, `2 \le m \le r`, and `1 \le L < m`, Lemma 2(ii) asserts that no parity symbol used in computing `g(\alpha, \beta)` lies in the same parity row as `g(\alpha, \beta)` itself (`y = 0` or `y = r - 1` contradicting `1 \le y \le m - L`). Section III.B uses this claim in Step 2 of parity-node repair to recover `f_{t-k}(\boldsymbol{a}_1), \dots, f_{t-k}(\boldsymbol{a}_{m-L})`.
- **Note**: When `(m, L) = (r, 1)` (which satisfies `2 \le m \le r` and `1 \le L < m` for `r \ge 4`), `m - L = r - 1`, so `y = r - 1 \in \{1, \dots, m - L\}` and `x = \alpha + 1 \in \{1, \dots, r\}` satisfy `x + y - (r - 1) = \alpha + 1`. Consequently, the parity symbol `f_{\alpha+1}(\boldsymbol{a}_{r-1})` in parity node `k + \alpha + 1` is used in computing `g(\alpha, 1)`, which is added to `f_{\alpha+1}(\boldsymbol{a}_r)` in the same failed parity node `k + \alpha + 1`.
- **Counterexample (`Code1.lean`)**: `Papers.arxiv_2209_09691.lemma1_part2_counterexample` constructs an explicit witness at `(n, k, m, L) = (8, 4, 4, 1)` (`r = 4 \ge 4`), `\alpha = 0`, `x = 1`, `y = 2` (`0`-indexed) satisfying both the inclusion condition in `g(1, 1)` and `x = \alpha + 1`.
- **Repair (`Code1.lean`, `ParityRepair1.lean`)**: Adding `m < n - k \lor 2 \le L` restores the non-self-row invariant (`lemma1_part2_repaired`) and enables parity-node linear repair (`parityNode_hasLinearRepair` and `code1_hasLinearRepair`). Note that the algebraic bandwidth formulas `totalRepairBandwidth_eq`, `lemma3_bounds`, and `lemma4_tendsto` in `Bandwidth1.lean` hold for all `1 \le L < m \le n - k` on `nodeRepairBandwidth`, whereas realizing `code1_hasLinearRepair` requires `m < n - k \lor 2 \le L`.
- **Additional indexing note (Section III.B, lines 397, 402)**: Lines 397 and 402 write `g((t - k - 1 + s) \bmod (r - 1), L)` and `f_{(t - k + s) \bmod (r - 1)}(\boldsymbol{a}_{m - L + 1})`, which evaluate to `0` when the dividend is a multiple of `r - 1`; the intended `1`-based indices are `((t - k - 2 + s) \bmod (r - 1)) + 1` and `((t - k - 1 + s) \bmod (r - 1)) + 1`, matching Example 1 (, line 435).

### 2. Section V.C Lemma 6: False `O(k^{-1})` Bounds and Typographical Notation

- **Source location**: `piggyback-v9.tex` (`arXiv:2209.09691v1`), Section V.C, Lemma 6 (, lines 740–746; lines 749–750).
- **Source statement**: When `L \mid k`, Lemma 6 states `\gamma_{min}^{sys} \le \gamma^{sys} \le \gamma_{max}^{sys}` where
  $$\gamma_{min}^{sys} = \frac{L + 1}{2s} + \frac{s^2 - s(L + 1) + \frac{(L + 1)(2L + 1)}{6}}{Ls(r - 1)} + \frac{(r - 1)(L - 3)}{2ksr}, \qquad \gamma_{max}^{sys} = \gamma_{min}^{all} + \frac{L(r - 1)}{4sk^2}.$$
- **Discrepancies**:
  1. Line 745 prints `\gamma_{min}^{all}` as a typographical slip for `\gamma_{min}^{sys}`.
  2. More substantively, the `O(k^{-1})` term `\frac{(r - 1)(L - 3)}{2ksr}` is mathematically inaccurate in both directions. Exact double-counting (`totalData2Bandwidth_eq` and `lemma6_exact_decomp` in `Bandwidth2.lean`) proves that `avgData2BandwidthRatio = gammaBaseSys2 + R / (M k^2 s r) + E / (k^2 s r)`, where the parity-slot remainder variance `R \in [0, L M^2 / 4]` (`M = r(r - 1)`) and the symmetric-closure excess `E = \sum_{u, q} |\widetilde{J}(u, q) \setminus J(u, q)| \in [0, k r(r - 1)/2]`. Hence the true `O(k^{-1})` excess term `E / (k^2 s r)` lies in `[0, \frac{r - 1}{2 s k}]` rather than concentrating around `\frac{(r - 1)(L - 3)}{2ksr}`.
- **Counterexamples (`Bandwidth2.lean`)**:
  - **Upper bound refuted**: `Papers.arxiv_2209_09691.lemma6_paper_counterexample_upper` proves at `(n, k, s, L) = (12, 8, 4, 2)` (Example 5  of the paper, satisfying `L \mid k` and `2 \le s \le r`, `1 \le L < s`) that `gammaMaxSys2Paper 12 8 4 2 = 983 / 1536 < 21 / 32 = 1008 / 1536 = avgData2BandwidthRatio 12 8 4 2`.
  - **Lower bound refuted**: `Papers.arxiv_2209_09691.lemma6_paper_counterexample_lower` proves at `(n, k, s, L) = (57, 49, 8, 7)` (`r = 8`, `L \mid k`) that `M = 56 \mid psSize2` (`R = 0`) and `E \le 672 < 686`, yielding `avgData2BandwidthRatio 57 49 8 7 < gammaMinSys2Paper 57 49 8 7`.
- **Repair (`Bandwidth2.lean`)**: `lemma6_bounds_repaired` proves the sharp bounds `\gamma_\infty^{sys}(L) \le \gamma^{sys} \le \gamma_\infty^{sys}(L) + \frac{L(r - 1)}{4 s k^2} + \frac{r - 1}{2 s k}`, from which the asymptotic convergence `lemma6_tendsto` (`\gamma^{sys} \to \gamma_\infty^{sys}(L)` as `k \to \infty`, `L \mid k`) and unique global minimum `lemma6_global_min` at `L^* = \sqrt{(6s^2 - 6s + 1)/(3r - 1)}` follow cleanly.

### 3. Section III.B: Example 1 Parity-Node Bandwidth Walkthrough (`piggyback-v9.tex`, lines 436–442)

- **Source location**: `piggyback-v9.tex` (`arXiv:2209.09691v1`), Section III.B, lines 436–442.
- **Note**: For `\mathcal{C}_1(11, 6, 4, 2)` (`k = 6, r = 5, m = 4, L = 2`), the prose for Parity 2 states that Step 3 downloads `f_2(\boldsymbol{a}_2), f_3(\boldsymbol{a}_1)` (omitting `f_1(\boldsymbol{a}_1), f_4(\boldsymbol{a}_2), f_5(\boldsymbol{a}_1)` for `g(1, 2)` from Eq. `(2)`, line 285, where `f_5(\boldsymbol{a}_1)` was already obtained in Step 2), and lines 440–442 omit deduplication against column-`3` symbols already computed in Step 1 for Parities 2–5, quoting per-node bandwidths `23, 24, 23, 23` instead of the exact algorithm downloads `24, 22, 21, 23` (Parity 1 is `18` as reported).
- **Lean verification**: `Papers.arxiv_2209_09691.example1_nodeRepairBandwidths` (`Bandwidth2.lean`) verifies the exact per-node algorithm counts `18, 24, 22, 21, 23` on parity nodes `6..10` (summing to `108`, with total single-node repair bandwidth `226` matching `example1_repair_bandwidth` in `Bandwidth1.lean`).

### 4. Section III.C: Lemma 3 Notation and Proof Notes (`piggyback-v9.tex`, lines 446, 453, 474, 494)

- **Source location**: `piggyback-v9.tex` (`arXiv:2209.09691v1`), Section III.C, Lemma 3, lines 446, 453, 474, 494.
- **Discrepancies**:
  1. Line 446 describes the normalizing denominator of `\gamma^{\mathrm{all}}` in prose as `kr`, whereas line 471 and Lemma 3 normalize by `mk` (the total number of systematic data symbols in the `n \times m` array).
  2. Line 474 omits the factor `\frac{1}{2}` in front of the ordered-pair sum `\sum_{\alpha_1 \neq \alpha_2} (n_{\alpha_1,\beta} - n_{\alpha_2,\beta})^2` (while the unordered variance `v_\beta(r - 1 - v_\beta)` in line 488 is exact).
  3. Lines 453 and 494 write `\gamma_{\max}^{\mathrm{all}} = \gamma_{\min}^{\mathrm{all}} + \frac{L(r - 1)^2}{4(k + r)mk}` with `(r - 1)^2` instead of `(r - 1)` in the numerator. Because `r \ge 4` implies `r - 1 \le (r - 1)^2`, the stated inequality `\gamma^{\mathrm{all}} \le \gamma_{\max}^{\mathrm{all}}` remains mathematically true and is proved directly in `lemma3_bounds` (`Bandwidth1.lean`).

### 5. Sections IV–V: Example 5 Formulas, Walkthroughs, and Lemma 7 Proof Typo

- **Section IV (`piggyback-v9.tex`, lines 592, 631–632)**: Line 592 prints `j = 1, 2, \dots, r` instead of `i = 1, 2, \dots, r`. In Example 5, line 631 prints `f_4(\boldsymbol{a}_3^{(\ell)})` instead of `f_3(\boldsymbol{a}_3^{(\ell)})` for `f'_1(\boldsymbol{a}_3^{(\ell)})`, and line 632 prints `f_4(\boldsymbol{a}_2^{(\ell)})` instead of `f_2(\boldsymbol{a}_4^{(\ell)})` for `f'_1(\boldsymbol{a}_4^{(\ell)})` (`Code2.lean` uses the exact cyclic shift formula `(x - i) \bmod r + 1` of Step 2).
- **Section V.A (`piggyback-v9.tex`, lines 669–673, 687)**: General Step 2 prose omits explicitly naming the symmetric-closure partner parity cells `\widetilde{J}(t) \setminus J(t)` (needed to invert `\eqref{eq:trans}`) and surviving data symbols in active piggyback sums, although both are explicitly included in Example 5 (lines 681–691, yielding the reported `80, 80, 80, 80, 90, 86, 86, 90` counts verified in `example2_dataRepairBandwidths` in `DataRepair2.lean`). Line 687 also duplicates `f'_2(\boldsymbol{a}_3^{(4)})` instead of `f'_3(\boldsymbol{a}_2^{(4)})`.
- **Section V.B (`piggyback-v9.tex`, lines 713–733)**: The Example 5 parity walkthrough for `t = k + 1` lists only 6 transformed parity symbols (`\ell = 3, 4`) in the final display, omitting the 6 surviving symbols from `\ell = 1, 2` (`x = 2, 3, 4`) required to reach `s(r - 1) = 12` parity downloads (`32 + 20 + 12 = 64` total, verified in `example2_parityRepairBandwidths` in `ParityRepair2.lean`).
- **Section V.C Lemma 7 proof (`piggyback-v9.tex`, line 767)**: Prose writes `2\sum_{i=1}^L |\Phi_i| r(s - i)` with a spurious factor `2`, while the quotient display in line 770 omits `2` and yields the exact formula `\gamma_{parity} = \frac{2}{r} + \frac{1}{k} - \frac{1}{kr} - \frac{L + 1}{2sr}` proved in `lemma5_parity_bandwidth` (`Bandwidth2.lean`).

## Source & Attribution

- **Title**: *Two Piggybacking Codes with Flexible Sub-Packetization to Achieve Lower Repair Bandwidth*
- **Author(s)**: Hao Shi, Zhengyi Jiang, Zhongyi Huang, Bo Bai, Hanxu Hou
- **Copyright**: Copyright © 2022 Hao Shi, Zhengyi Jiang, Zhongyi Huang, Bo Bai, Hanxu Hou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.09691 (`arXiv:2209.09691v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All modules compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms. The formalization builds directly on canonical `TauCeti` carriers (`TauCeti.LinearCode`, `TauCeti.IsMDS`, `TauCeti.reedSolomonCode`, `TauCeti.LinearArrayCode`, `TauCeti.IsMDSArrayCode`, `TauCeti.HasExactRepair`, `TauCeti.HasLinearRepair`) and Mathlib real analysis, calculus, `Finset`, and `ZMod p` libraries.

Every mathematical construction, theorem, lemma, and concrete example across Sections II–V of `piggyback-v9.tex` (`arXiv:2209.09691v1`) is formalized (the compiled paper shares a single `[theorem]` counter across examples and lemmas, yielding Example 1, Lemma 2, Lemma 3, Lemma 4, Example 5, Lemma 6, and Lemma 7):
- **Section II (`\mathcal{C}_1`) & Lemma 2**: Lemma 2(ii) and Section III.B parity repair exclude the self-referential boundary case `(m, L) = (n - k, 1)`, documented with an explicit counterexample (`lemma1_part2_counterexample`) and amended condition `m < n - k ∨ 2 ≤ L` in `## Formalization Notes`.
- **Section V.C Lemma 6**: The published `O(k^{-1})` term in Lemma 6 is refuted on both bounds (`lemma6_paper_counterexample_upper` at `(12, 8, 4, 2)` and `lemma6_paper_counterexample_lower` at `(57, 49, 8, 7)`), and the sharp bounds are proved in `lemma6_bounds_repaired`.
- **Section VI (Comparison plots)**: Section VI (, Figs. 5–6) plots numerical repair bandwidth comparisons against prior literature codes (`REPB`, `\mathcal{C}_3`, `\mathcal{C}`, `OOP`, `\mathcal{C}_4`, `\mathcal{C}_5`) without stating mathematical theorems; these benchmark figures are outside mathematical theorem scope.

## Module Map

| Module | Source section | Key declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2209_09691/Defs.lean) | Sec. II, IV | `phiSize`, `phiSet`, `phiPartOf`, `phiSize_sum_identity`, `encodeMDS`, `paritySym`, `mdsRecoverLinear`, `offDiagIdx`, `offDiagInv`, `rsBaseCode` |
| [Code1.lean](Papers/arxiv_2209_09691/Code1.lean) | Sec. II | `psTable1`, `protectSym1`, `piggyback1`, `code1Encode`, `code1`, `finrank_code1`, `isMDSArrayCode_code1`, `example1_piggyback_formulas`, `lemma1_part1`, `lemma1_part2_repaired`, `lemma1_part2_counterexample` |
| [Repair1.lean](Papers/arxiv_2209_09691/Repair1.lean) | Sec. III | `hasLinearRepair_of_requests`, `piggyback1Cells`, `sum_piggyback1Cells`, `nodup_row_piggyback1Cells`, `restCells_props_of_nodup` |
| [DataRepair1.lean](Papers/arxiv_2209_09691/DataRepair1.lean) | Sec. III.A | `dataPiggybackIdx`, `dataRepairBandwidth`, `dataNode_hasLinearRepair` |
| [ParityRepair1.lean](Papers/arxiv_2209_09691/ParityRepair1.lean) | Sec. III.B | `parityPiggybackIdx`, `step3Cells`, `parityRepairBandwidth`, `parityNode_hasLinearRepair`, `nodeRepairBandwidth`, `code1_hasLinearRepair` |
| [Bandwidth1.lean](Papers/arxiv_2209_09691/Bandwidth1.lean) | Sec. III.C | `totalRepairBandwidth_eq`, `avgRepairBandwidthRatio`, `gammaMinAll`, `gammaMaxAll`, `lemma3_bounds`, `asymptoticRepairRatio`, `optimalGroupParam`, `lemma4_tendsto`, `lemma4_hasDerivAt`, `lemma4_global_min`, `example1_repair_bandwidth` |
| [Code2.lean](Papers/arxiv_2209_09691/Code2.lean) | Sec. IV | `col2Equiv`, `cyclicShiftEquiv`, `psTable2`, `piggyback2Count`, `piggyback2`, `fPrime2`, `fDoublePrime2`, `code2Encode`, `code2`, `finrank_code2`, `isMDSArrayCode_code2`, `example2_piggyback_formulas`, `isMDSArrayCode_code2_example2` |
| [Repair2.lean](Papers/arxiv_2209_09691/Repair2.lean) | Sec. IV–V | `piggyback2Cells`, `length_piggyback2Cells`, `sum_piggyback2Cells`, `nodup_row_piggyback2Cells`, `data2PiggybackIdx`, `mem_piggyback2Cells_iff` |
| [DataRepair2.lean](Papers/arxiv_2209_09691/DataRepair2.lean) | Sec. V.A | `offDiagSwap`, `data2SlotSet`, `data2ClosureSet`, `data2RepairBandwidth`, `data2Node_hasLinearRepair`, `example2_dataRepairBandwidths` |
| [ParityRepair2.lean](Papers/arxiv_2209_09691/ParityRepair2.lean) | Sec. V.B | `parity2RepairBandwidth`, `node2RepairBandwidth`, `parity2Node_hasLinearRepair`, `code2_hasLinearRepair`, `example2_parityRepairBandwidths`, `example2_rs_hasLinearRepair` |
| [Bandwidth2.lean](Papers/arxiv_2209_09691/Bandwidth2.lean) | Sec. V.C (, Lemma 7), Sec. III.A–B | `totalParity2Bandwidth_eq`, `lemma5_parity_bandwidth`, `totalData2Bandwidth_eq`, `lemma6_exact_decomp`, `lemma6_bounds_repaired`, `lemma6_paper_counterexample_upper`, `lemma6_paper_counterexample_lower`, `lemma6_tendsto`, `lemma6_hasDerivAt`, `lemma6_global_min`, `example2_avgBandwidths`, `example1_nodeRepairBandwidths`, `example1_rs_hasLinearRepair` |

## Joint Non-Vacuity Realizations

Both code families are instantiated over `ZMod p` via `rsBaseCode` (`TauCeti.reedSolomonCode`) simultaneously verifying the `(n, k)` MDS array code property (`TauCeti.IsMDSArrayCode`), exact subspace dimension, and linear exact-repair schemes for all `n` nodes:
- **Example 1 (`\mathcal{C}_1(11, 6, 4, 2)`, )**: `example1_rs_hasLinearRepair` (`11 ≤ p`), verifying `(11, 6)` MDS array property, dimension `24`, per-node repair bandwidths `20, 20, 19, 19, 20, 20` (data) and `18, 24, 22, 21, 23` (parity), summing to `226` (`avgRepairBandwidthRatio = 113 / 132`).
- **Example 5 (`\mathcal{C}_2(12, 8, 16, 2)`, )**: `example2_rs_hasLinearRepair` (`12 ≤ p`), verifying `(12, 8)` MDS array property, dimension `128`, per-node repair bandwidths `80, 80, 80, 80, 90, 86, 86, 90` (data) and `64, 64, 64, 64` (parity), summing to `928` (`avgData2BandwidthRatio = 21 / 32`, `avgParity2BandwidthRatio = 1 / 2`, `avgRepair2BandwidthRatio = 29 / 48`).
