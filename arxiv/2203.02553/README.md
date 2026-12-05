# Optimal Clock Synchronization with Signatures (`arXiv:2203.02553`)

Lean 4 formalization of Christoph Lenzen and Julian Loss, *"Optimal Clock Synchronization with Signatures"* (`arXiv:2203.02553`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem axioms.

## Source & Attribution

- **Title**: *Optimal Clock Synchronization with Signatures*
- **Author(s)**: Christoph Lenzen, Julian Loss
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (\copyrightyear{2018}).
- **Source**: https://arxiv.org/abs/2203.02553 (`arXiv:2203.02553`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2203_02553` and are re-exported by [`Papers/arxiv_2203_02553.lean`](Papers/arxiv_2203_02553/). The formalization builds on `Mathlib` and directly reuses the canonical sorting, trimming, and trimmed-midpoint operators (`Cslib.Distributed.ApproxAgreement.{insertSorted, sortLE, trimmed, midTrim}`) from `CslibFrontier.Computability.Distributed.ApproxAgreement.TrimmedMidpoint`.

| Module | Contents |
| :--- | :--- |
| [`Model.lean`](Papers/arxiv_2203_02553/Model.lean) | Fault thresholds `halfFaultBound` (`⌈n/2⌉ - 1`) and `thirdFaultBound` (`⌈n/3⌉`), honest spread operators (`honestMin`, `honestMax`, `spread`), `HardwareClock ϑ` (with IVT inverse and `driftCap`), `SignatureScheme`, `idealSignatureScheme`, and `IsPulseSyncSchedule` |
| [`ApproximateAgreement.lean`](Papers/arxiv_2203_02553/ApproximateAgreement.lean) | Definition (Crusader Broadcast), Appendix B 2-round Algorithm `CB` (`cbOutput`, `cbOutput_isCrusaderBroadcast`), Definition (Approximate Agreement), Algorithm `APA` (`apaInterval`, `apaMidpoint`), `lemma_removebots`, `lemma_median`, `thm_apa`, and `cor_apa` |
| [`TimedCrusaderBroadcast.lean`](Papers/arxiv_2203_02553/TimedCrusaderBroadcast.lean) | Continuous-time Algorithm `TCB^r` (`TCBExecution`), `lem_correctscb1`, `lemma_rtbound`, `lemma_deltabh` (sharp `honestDelta` and paper `paperDelta` comparison), `lemma_deltabf`, and four boundary counterexamples |
| [`CrusaderPulseSync.lean`](Papers/arxiv_2203_02553/CrusaderPulseSync.lean) | `lemma_apa_sim`, Algorithm `CPS` (`CPSExecution`), `cor_pulses`, `lemma_induction`, repaired `thm_sync` (via real-time drift cancellation and via `sharpDelta`), `cor_sync` for all `1 < ϑ ≤ 1.11`, and the literal `thm:sync` counterexample |
| [`LowerBoundModel.lean`](Papers/arxiv_2203_02553/LowerBoundModel.lean) | Continuous-time protocol model (`DetPulseProtocol`), Property `P` execution triples (`lbClock`, `lbExecHist`), causal message/signature availability (`FaultyMsgCausallyValid`), and `lemma_lbinduction1` |
| [`LowerBound.lean`](Papers/arxiv_2203_02553/LowerBound.lean) | Constructive limit execution triple (`lemma_lbinduction2`), `thm_lb_three_det`, `thm_lb_three_rand`, and general-`P` continuous-time execution semantics (`genExecHist`) |
| [`LowerBoundGeneral.lean`](Papers/arxiv_2203_02553/LowerBoundGeneral.lean) | 3-block simulation reduction (`blockSimProto`, `simHist_eq_genExecHist`), `thm_lb_general_det`, `thm_lb_general_rand` under `(1 - 1 / ϑ) * d ≤ u`, and the `n = 6, f = 2, u = 0` counterexample (`counterexample_thm_lb_n6_u0`) |
| [`Witnesses.lean`](Papers/arxiv_2203_02553/Witnesses.lean) | Unconditional non-degenerate joint-hypothesis witnesses (`witness_cb_apa_n5`, `witness_tcb_cps_n3`, `witness_lb_three_tight`, `witness_lb_general_n6`, `witness_counterexample_n6_u0`) |

## Source-to-Lean Correspondence

Every compiled definition, lemma, theorem, corollary, and algorithm in `main.tex` is formalized in `namespace Papers.arxiv_2203_02553`:

| Source item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Definition (Approximate Agreement) (`main.tex:166-171`) | `IsApproxAgreementExec` | Faithful |
| Corollary `cor:apa` (`main.tex:180-181`, `309`) | `iteratedApaOutput`, `apaRounds`, `cor_apa` | Faithful |
| Definition (Pulse Synchronization) (`main.tex:188-196`) | `IsPulseSyncSchedule` | Faithful |
| Corollary `cor:sync` (`main.tex:197-198`, `474-475`) | `cpsOptSkew`, `cpsOptPeriod`, `cor_sync` | Faithful for all `1 < ϑ ≤ 1.11` (see Notes) |
| Theorem `thm:lb` (`main.tex:209-211`, `540-568`) | `thm_lb_three_det`, `thm_lb_three_rand`, `thm_lb_general_det`, `thm_lb_general_rand` | Faithful for `n = 3`; general `n ≥ 3` under `(1 - 1/ϑ) * d ≤ u` (see Notes) |
| Definition (Crusader Broadcast) (`main.tex:246-250`) | `IsCrusaderBroadcastOutput` | Faithful |
| Appendix B Algorithm `CB` (`main.tex:589-600`) | `CBRushingAdversary`, `cbOutput`, `cbOutput_isCrusaderBroadcast` | Faithful |
| Algorithm `APA` (`main.tex:259-270`) | `apaInterval`, `apaMidpoint` | Faithful |
| Lemma `lemma:removebots` (`main.tex:272-286`) | `lemma_removebots` | Faithful |
| Lemma `lemma:median` (`main.tex:288-296`) | `lemma_median` | Faithful |
| Theorem `thm:apa` (`main.tex:299-308`) | `thm_apa_of_crusader`, `thm_apa` | Faithful |
| Algorithm `TCB^r` (`main.tex:324-336`) | `TCBExecution`, `TCBExecution.outputRecvTime`, `TCBExecution.deltaEst` | Refined boundary conditions (see Notes) |
| Lemma `lem:correctscb1` (`main.tex:339-358`) | `TCBExecution.lem_correctscb1` | Requires closed window and `2 * u ≤ d` (see Notes) |
| Lemma `lemma:rtbound` (`main.tex:361-366`) | `TCBExecution.lemma_rtbound` | Requires `2 * u ≤ d` and no lower echo cutoff (see Notes) |
| Algorithm `CPS` (`main.tex:372-384`) | `CPSExecution` | Faithful |
| Lemma `lemma:deltabh` (`main.tex:386-393`, `604-622`) | `TCBExecution.lemma_deltabh_sharp`, `TCBExecution.lemma_deltabh`, `TCBExecution.lemma_deltabh_paper_of_cond` | Sharp `honestDelta` unconditionally; literal `paperDelta` refined (see Notes) |
| Lemma `lemma:deltabf` / `lem:scb1` (`main.tex:395-408`) | `TCBExecution.lemma_deltabf_sharp`, `TCBExecution.lemma_deltabf` | Faithful under `2 * u ≤ d` |
| Lemma `lemma:apa_sim` (`main.tex:410-427`) | `perturbed_apa_bounds`, `lemma_apa_sim` | Faithful |
| Corollary `cor:pulses` (`main.tex:433-436`, `624-629`) | `CPSExecution.cor_pulses` | Faithful |
| Lemma `lemma:induction` (`main.tex:443-451`, `631-658`) | `CPSExecution.lemma_induction`, `CPSExecution.cps_realtime_step` | Faithful |
| Theorem `thm:sync` (`main.tex:457-473`, `660-683`) | `CPSExecution.thm_sync_via_induction`, `CPSExecution.thm_sync` | Repaired constants (see Notes) |
| Lemma `lemma:lbinduction1` (`main.tex:496-530`) | `FiniteTripleState`, `faultyMsg_causallyValid_of_indist`, `lemma_lbinduction1` | Faithful |
| Lemma `lemma:lbinduction2` (`main.tex:532-536`, `685-701`) | `lbLimitAdv`, `lemma_lbinduction2` | Faithful |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2203.02553`), five boundary or algebraic subtleties surfaced. Each is documented below together with a compiling standard-Lean-axioms counterexample theorem and the corresponding sharp repair used in the formalization.

1. **Acceptance-window right endpoint in Algorithm `TCB^r` (`main.tex:330`)**:
   The pseudocode checks the open interval `(H_v(p_v^r), H_v(p_v^r) + ϑ(d + (ϑ + 1)S))`, whereas the proof of `lem:correctscb1` (`main.tex:347`) yields the non-strict inequality `H_v(t_v) ≤ H_v(p_v^r) + ϑ(d + (ϑ + 1)S)`. Equality is attained when `H_w` runs at rate `1`, `H_v` runs at rate `ϑ`, `p_w - p_v = S`, and delay is `d`; this is verified by `Papers.arxiv_2203_02553.counterexample_tcb_open_right_endpoint`. Using the closed interval `[H_v(p_v^r), H_v(p_v^r) + ϑ(d + (ϑ + 1)S)]` resolves the boundary case with no effect on downstream bounds.

2. **Delay condition `2 * u ≤ d` and echo lower cutoff in `TCB^r` (`main.tex:332-366`)**:
   Waiting until `h + d - 2u` assumes `2 * u ≤ d`. When `d < 2 * u` (e.g., `d = 1, u = 4/5, ϑ = 11/10`), a relayed echo can satisfy `H_v(t_v') < H_v(t_v) + d - 2u` even for an honest dealer (`Papers.arxiv_2203_02553.counterexample_tcb_small_delay_validity`). In addition, restricting echo rejection to the lower-bounded interval `(H_u(p_u^r), H_u(t_u) + d - 2u)` (`main.tex:332`) allows an echo from honest `v` to arrive at `u` before `H_u(p_u^r)` whenever `S > d - u`, violating `lemma:rtbound` (`Papers.arxiv_2203_02553.counterexample_tcb_echo_lower_cutoff`). Requiring `2 * u ≤ d` and rejecting on any valid non-dealer echo arriving before `H_u(t_u) + d - 2u` (without a lower cutoff at `H_u(p_u^r)`) restores both `lem:correctscb1` and `lemma:rtbound` verbatim.

3. **Upper-bound constant in `lemma:deltabh` (`main.tex:388`, `620`)**:
   Line 620 of the paper's proof derives the exact bound `Δ^r_{v,w} ≤ p_w^r - p_v^r + u + (ϑ - 1)d + (ϑ² + ϑ - 2)S` (`honestDelta`), and then compares this against `δ = 2u + (ϑ² - 1)d + 2(ϑ³ - ϑ²)S` (`paperDelta`). For `1 < ϑ < (1 + √17) / 4` (which includes `1 < ϑ ≤ 1.11`) and sufficiently large `S`, the `S`-coefficient `ϑ² + ϑ - 2` exceeds `2(ϑ³ - ϑ²)`; `Papers.arxiv_2203_02553.counterexample_deltabh_paperDelta` witnesses this at `ϑ = 21/20, d = 1, u = 0, S = 10`. We prove the exact line-620 bound `TCBExecution.lemma_deltabh` (`honestDelta`), the unified bound `TCBExecution.lemma_deltabh_sharp` (`sharpDelta`), and `TCBExecution.lemma_deltabh_paper_of_cond` when `honestDelta ≤ paperDelta`.

4. **Algebraic constants in `thm:sync` (`main.tex:461-470`, `660-683`) and full preservation of `cor:sync` (`main.tex:197-198`)**:
   When solving `lemma:induction` for `S` and `T` (`main.tex:461-470`, `663-668`), the factor `2(2ϑ - 1)` on the `S`-term of `δ` was omitted in the denominator `2 - ϑ + ϑ² - ϑ³` (along with typographical differences in the displayed formula for `S` and `T` at lines 463 and 467). At `ϑ = 1.11, d = 1, u = 0`, the literal formulas for `T` and `S` violate the wait-feasibility precondition `T ≥ (ϑ² + ϑ + 1)S + (ϑ + 1)d - 2u` of `cor:pulses` (`Papers.arxiv_2203_02553.counterexample_thm_sync_literal`).
   We formalize both:
   - `CPSExecution.thm_sync_via_induction`, preserving the exact `lemma:induction` proof architecture with the corrected `sharpDelta` inequality; and
   - `CPSExecution.thm_sync` and `cor_sync`, using a sharper real-time drift-cancellation step (`CPSExecution.cps_realtime_step`) for the exact unmodified Algorithm `CPS`: because `H_v` is strictly increasing, sorting `Δ^r_{v,w}` coincides with sorting real reception times `t_{v,w}`, so averaging the rate bounds across `[t_lo, p_v^{r+1}]` and `[t_hi, p_v^{r+1}]` cancels local-clock drift during `TCB^r` identically and yields denominator `5/2 - ϑ - ϑ² > 0` (positive up to `ϑ ≈ 1.158`). This proves **Corollary `cor:sync` (`main.tex:197-198`, `474-475`) for the entire claimed range `1 < ϑ ≤ 1.11`** with explicit `cpsOptSkew` and `cpsOptPeriod` achieving `S ∈ Θ(u + (ϑ - 1)d)`, `T, Pmin ∈ Θ(d)`, and `Pmax ∈ Pmin + Θ(S)`.

5. **General-`n` simulation condition `(1 - 1 / ϑ) * d ≤ u` in `thm:lb` (`main.tex:209-211`, `540`)**:
   For `n = 3, f = 1`, the lower bound `S ≥ 2 * uTilde / 3` (deterministic `thm_lb_three_det`) and `E[S] ≥ 2 * uTilde / 3` (randomized `thm_lb_three_rand`) hold unconditionally for all `0 ≤ u ≤ uTilde ≤ d` (including `u = 0`). For general `n ≥ 3, f = ⌈n / 3⌉`, the 3-block simulation (`main.tex:540`) delivers internal messages within a block using only the simulating node's hardware clock (whose rate ranges over `[1, ϑ]`), producing real internal delays in `[d / ϑ, d]`. These lie within the model's honest-link delay range `[d - u, d]` precisely when `(1 - 1 / ϑ) * d ≤ u`, under which we prove `thm_lb_general_det` and `thm_lb_general_rand` for all `n ≥ 3`. Without a positive lower bound on `u`, the general-`n` claim fails: for `n = 6, f = 2 = ⌈6 / 3⌉, u = 0` (exact honest-link delay `d`) and arbitrary `1 < ϑ`, `0 < uTilde ≤ d`, the deterministic 3rd-PONG protocol `zeroSkewPingPong6` fires every honest pulse `r` at exact real time `2 * (r + 1) * d`, achieving skew `0 < 2 * uTilde / 3` (`Papers.arxiv_2203_02553.counterexample_thm_lb_n6_u0`).
