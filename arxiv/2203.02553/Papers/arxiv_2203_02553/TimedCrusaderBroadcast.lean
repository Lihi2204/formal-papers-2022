module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Lenzen, Julian Loss, "Optimal
   Clock Synchronization with Signatures", arXiv:2203.02553, https://arxiv.org/abs/2203.02553.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_02553.Model

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Timed Crusader Broadcast (`TCB^r`)

This module formalizes Section 3.1 (`fig:tcb`, `lem:correctscb1`, `lemma:rtbound`) and the
estimate-bound lemmas of Section 3.2 (`lemma:deltabh` / `lem:correctscb2`, `lemma:deltabf` /
`lem:scb1`) of Lenzen and Loss, *Optimal Clock Synchronization with Signatures*
(`arXiv:2203.02553`).

We also include compiling counterexample theorems documenting the four subtle boundary/parameter
conditions noted in `README.md` (`## Formalization Notes`):
1. The acceptance window right endpoint in `fig:tcb` is attained with equality by honest dealers.
2. Both `lem:correctscb1` and `lemma:rtbound` require `2 * u ≤ d` (so `d - 2 * u ≥ 0`).
3. Checking echoes only for `h' > H_v(p_v^r)` fails `lemma:rtbound` when `S > d - u`; checking
   all echoes with `h' < h + d - 2 * u` repairs `lemma:rtbound` without weakening `lem:correctscb1`.
4. The upper bound `< p_w^r - p_v^r + δ` in `lemma:deltabh` with the paper's
   `δ = 2u + (ϑ² - 1)d + 2(ϑ³ - ϑ²)S` fails for large `S` when `1 < ϑ < (1 + √17) / 4`; the
   sharp upper bound derived in the paper's proof is `u + (ϑ - 1)d + (ϑ² + ϑ - 2)S`.
-/

public section

namespace Papers.arxiv_2203_02553

/-! ### Error-bound constants `δ` -/

/-- The error-bound constant `δ := 2u + (ϑ² - 1)d + 2(ϑ³ - ϑ²)S` from `main.tex:387`. -/
def paperDelta (ϑ d u S : ℝ) : ℝ :=
  2 * u + (ϑ ^ 2 - 1) * d + 2 * (ϑ ^ 3 - ϑ ^ 2) * S

/-- Sharp honest-dealer estimate error `u + (ϑ - 1)d + (ϑ² + ϑ - 2)S` from `main.tex:620`. -/
def honestDelta (ϑ d u S : ℝ) : ℝ :=
  u + (ϑ - 1) * d + (ϑ ^ 2 + ϑ - 2) * S

/-- Sharp faulty-dealer consistency error `(2/ϑ)u + (ϑ - 1/ϑ)d + (ϑ² - 1)S`. -/
noncomputable def faultyDelta (ϑ d u S : ℝ) : ℝ :=
  (2 / ϑ) * u + (ϑ - 1 / ϑ) * d + (ϑ ^ 2 - 1) * S

/-- Uniform repaired error bound dominating both `honestDelta` and `faultyDelta` for all `ϑ > 1`,
`d ≥ 0`, `u ≥ 0`, `S ≥ 0`. -/
noncomputable def sharpDelta (ϑ d u S : ℝ) : ℝ :=
  2 * u + (ϑ ^ 2 - 1) * d + (ϑ - 1) * max (ϑ + 2) (ϑ ^ 2 + ϑ) * S

/-- `honestDelta ≤ sharpDelta` for `1 < ϑ`, `0 ≤ d`, `0 ≤ u`, `0 ≤ S`. -/
theorem honestDelta_le_sharpDelta {ϑ d u S : ℝ} (hϑ : 1 < ϑ) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hS : 0 ≤ S) : honestDelta ϑ d u S ≤ sharpDelta ϑ d u S := by
  unfold honestDelta sharpDelta
  have h1 : ϑ ^ 2 + ϑ - 2 = (ϑ - 1) * (ϑ + 2) := by ring
  have h2 : ϑ + 2 ≤ max (ϑ + 2) (ϑ ^ 2 + ϑ) := le_max_left _ _
  have h3 : (ϑ - 1) * (ϑ + 2) * S ≤ (ϑ - 1) * max (ϑ + 2) (ϑ ^ 2 + ϑ) * S :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by linarith)) hS
  have h4 : (ϑ - 1) * d ≤ (ϑ ^ 2 - 1) * d :=
    mul_le_mul_of_nonneg_right (by nlinarith) hd
  linarith

/-- `honestDelta` is nonnegative for `1 < ϑ`, `0 ≤ d`, `0 ≤ u`, `0 ≤ S`. -/
theorem honestDelta_nonneg {ϑ d u S : ℝ} (hϑ : 1 < ϑ) (hd : 0 ≤ d) (hu : 0 ≤ u) (hS : 0 ≤ S) :
    0 ≤ honestDelta ϑ d u S := by
  unfold honestDelta
  have h1 : 0 ≤ ϑ ^ 2 + ϑ - 2 := by nlinarith
  nlinarith

/-- `sharpDelta` is nonnegative for `1 < ϑ`, `0 ≤ d`, `0 ≤ u`, `0 ≤ S`. -/
theorem sharpDelta_nonneg {ϑ d u S : ℝ} (hϑ : 1 < ϑ) (hd : 0 ≤ d) (hu : 0 ≤ u) (hS : 0 ≤ S) :
    0 ≤ sharpDelta ϑ d u S :=
  (honestDelta_nonneg hϑ hd hu hS).trans (honestDelta_le_sharpDelta hϑ hd hu hS)

/-- `faultyDelta ≤ sharpDelta` for `1 < ϑ`, `0 ≤ d`, `0 ≤ u`, `0 ≤ S`. -/
theorem faultyDelta_le_sharpDelta {ϑ d u S : ℝ} (hϑ : 1 < ϑ) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hS : 0 ≤ S) : faultyDelta ϑ d u S ≤ sharpDelta ϑ d u S := by
  unfold faultyDelta sharpDelta
  have hϑ_pos : 0 < ϑ := by linarith
  have hu_le : (2 / ϑ) * u ≤ 2 * u := by
    have : 2 / ϑ ≤ 2 := by rw [div_le_iff₀ hϑ_pos]; linarith
    nlinarith
  have hd_le : (ϑ - 1 / ϑ) * d ≤ (ϑ ^ 2 - 1) * d := by
    have : ϑ - 1 / ϑ ≤ ϑ ^ 2 - 1 := by
      have hmul : ϑ * (ϑ - 1 / ϑ) ≤ ϑ * (ϑ ^ 2 - 1) := by
        have h1 : ϑ * (ϑ - 1 / ϑ) = ϑ ^ 2 - 1 := by field_simp
        have hsq : 0 ≤ ϑ ^ 2 - 1 := by nlinarith
        rw [h1]
        nlinarith
      exact le_of_mul_le_mul_left hmul hϑ_pos
    nlinarith
  have hS_le : (ϑ ^ 2 - 1) * S ≤ (ϑ - 1) * max (ϑ + 2) (ϑ ^ 2 + ϑ) * S := by
    have hfac : ϑ ^ 2 - 1 = (ϑ - 1) * (ϑ + 1) := by ring
    have hcmp : ϑ + 1 ≤ max (ϑ + 2) (ϑ ^ 2 + ϑ) :=
      (by linarith : ϑ + 1 ≤ ϑ + 2).trans (le_max_left _ _)
    rw [hfac]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcmp (by linarith)) hS
  linarith

/-! ### Continuous-time execution model for Algorithm `TCB^r` (`main.tex:324-336`) -/

/-- A message transmission event carrying a signature in a `TCB^r` instance. -/
@[ext]
structure TCBMsgEvent (P Sig : Type*) where
  /-- Sender node. -/
  src : P
  /-- Recipient node. -/
  dst : P
  /-- Signature payload carried in the message. -/
  payload : Sig
  /-- Real time when the message is sent. -/
  sendTime : ℝ
  /-- Real time when the message is delivered. -/
  recvTime : ℝ

/-- An execution of Algorithm `TCB^r` (`main.tex:324-336`) with designated dealer `dealer`,
round `r`, hardware clocks `clocks`, PKI `sig`, and pulse times `p` on honest set `H`.

Every message satisfies the network delay bounds `[d - u, d]`, honest dealers send once at
local time `H_dealer(p_dealer^r) + ϑ * S`, signatures of honest dealers are unforgeable
(requiring causal propagation delay `≥ d - u` before any node `x ≠ dealer` can forward them),
and every honest recipient that receives a valid dealer message in its acceptance window
immediately echoes it to all nodes. -/
structure TCBExecution {P PK SK Sig : Type*} (d u ϑ S : ℝ) (H : Finset P)
    (clocks : P → HardwareClock ϑ) (sig : SignatureScheme P ℕ PK SK Sig)
    (dealer : P) (r : ℕ) (p : P → ℝ) where
  /-- Set of all validly-signed `(dealer, r)` message transmissions during this `TCB^r` instance. -/
  messages : Set (TCBMsgEvent P Sig)
  /-- Real time at which an honest dealer sends `⟨r⟩_dealer`
  (equals `(clocks dealer).inv (clocks dealer (p dealer) + ϑ * S)` when `dealer ∈ H`). -/
  dealerSendTime : ℝ
  /-- For each honest node `v`, the earliest reception time `t_v` of a direct message from `dealer`
  falling in the acceptance window `[H_v(p_v^r), H_v(p_v^r) + ϑ * (d + (ϑ + 1) * S)]`,
  or `none` if no such direct message arrives. -/
  firstDirect : P → Option ℝ
  /-- Honest pulse times are nonnegative. -/
  pulse_nonneg : ∀ v ∈ H, 0 ≤ p v
  /-- Every message in `messages` carries a valid signature for `(dealer, r)`, is sent at a
  nonnegative time, and obeys the delay bounds `[d - u, d]`. -/
  msg_valid : ∀ e ∈ messages,
    sig.verify (sig.pk dealer) e.payload r = true ∧
    0 ≤ e.sendTime ∧
    d - u ≤ e.recvTime - e.sendTime ∧
    e.recvTime - e.sendTime ≤ d
  /-- Honest dealer send time specification. -/
  honest_dealer_time : dealer ∈ H →
    0 ≤ dealerSendTime ∧
    clocks dealer dealerSendTime = clocks dealer (p dealer) + ϑ * S
  /-- Honest dealer sends `⟨r⟩_dealer` to every honest node at `dealerSendTime`. -/
  honest_dealer_sends : dealer ∈ H → ∀ v ∈ H,
    ∃ e ∈ messages, e.src = dealer ∧ e.dst = v ∧ e.sendTime = dealerSendTime
  /-- Honest dealer sends no messages other than at `dealerSendTime`. -/
  honest_dealer_unique : dealer ∈ H → ∀ e ∈ messages,
    e.src = dealer → e.sendTime = dealerSendTime
  /-- Unforgeability / causal signature provenance: if `dealer ∈ H`, no node `x ≠ dealer` can
  send a valid signature for `(dealer, r)` before learning it (after delay `≥ d - u`). -/
  unforgeable : dealer ∈ H → ∀ e ∈ messages,
    e.src ≠ dealer → dealerSendTime + (d - u) ≤ e.sendTime
  /-- `firstDirect v` accurately reflects direct messages from `dealer` arriving in the closed
  acceptance window `[H_v(p_v^r), H_v(p_v^r) + ϑ * (d + (ϑ + 1) * S)]`. -/
  firstDirect_some : ∀ v ∈ H, ∀ t : ℝ, firstDirect v = some t →
    (∃ e ∈ messages, e.src = dealer ∧ e.dst = v ∧ e.recvTime = t) ∧
    clocks v (p v) ≤ clocks v t ∧
    clocks v t ≤ clocks v (p v) + ϑ * (d + (ϑ + 1) * S) ∧
    ∀ e ∈ messages, e.src = dealer → e.dst = v →
      clocks v (p v) ≤ clocks v e.recvTime →
      clocks v e.recvTime ≤ clocks v (p v) + ϑ * (d + (ϑ + 1) * S) →
      t ≤ e.recvTime
  /-- If `firstDirect v = none`, no direct message from `dealer` arrives in the window. -/
  firstDirect_none : ∀ v ∈ H, firstDirect v = none →
    ∀ e ∈ messages, e.src = dealer → e.dst = v →
      ¬ (clocks v (p v) ≤ clocks v e.recvTime ∧
         clocks v e.recvTime ≤ clocks v (p v) + ϑ * (d + (ϑ + 1) * S))
  /-- Honest echo rule (`fig:tcb` line 331): whenever a non-dealer honest node `v ∈ H`
  (`v ≠ dealer`) has `firstDirect v = some t`, `v` forwards the valid signature to every honest
  node `w` at real time `t`. -/
  honest_echo : ∀ v ∈ H, v ≠ dealer → ∀ t : ℝ, firstDirect v = some t →
    ∀ w ∈ H, ∃ e ∈ messages, e.src = v ∧ e.dst = w ∧ e.sendTime = t

namespace TCBExecution

variable {P PK SK Sig : Type*} {d u ϑ S : ℝ} {H : Finset P}
  {clocks : P → HardwareClock ϑ} {sig : SignatureScheme P ℕ PK SK Sig}
  {dealer : P} {r : ℕ} {p : P → ℝ}

/-- Real reception time output of `TCB^r` at honest node `v`: `some t_v` if
`firstDirect v = some t_v` and no conflicting echo from `x ≠ dealer` arrives at local time
`< H_v(t_v) + d - 2 * u`; otherwise `none` (`⊥`). -/
noncomputable def outputRecvTime (ex : TCBExecution d u ϑ S H clocks sig dealer r p)
    (v : P) : Option ℝ := by
  classical
  exact match ex.firstDirect v with
  | none => none
  | some t_v =>
    if ∃ e ∈ ex.messages, e.src ≠ dealer ∧ e.dst = v ∧
        clocks v e.recvTime < clocks v t_v + d - 2 * u
      then none
      else some t_v

/-- Local-time output `h_{v, dealer}` of `TCB^r` at node `v` (`main.tex:333`, `378`). -/
noncomputable def outputLocalTime (ex : TCBExecution d u ϑ S H clocks sig dealer r p)
    (v : P) : Option ℝ :=
  (ex.outputRecvTime v).map (clocks v)

/-- Pulse-difference estimate `Δ^r_{v, dealer} = h_{v, dealer} - H_v(p_v^r) - d + u - S`
computed in Algorithm `CPS` (`main.tex:379`). -/
noncomputable def deltaEst (ex : TCBExecution d u ϑ S H clocks sig dealer r p)
    (v : P) : Option ℝ :=
  (ex.outputLocalTime v).map (fun h ↦ h - clocks v (p v) - d + u - S)

/-- Semantic representation of `deltaEst` directly in terms of `outputRecvTime`. -/
theorem deltaEst_eq_map_outputRecvTime (ex : TCBExecution d u ϑ S H clocks sig dealer r p)
    (v : P) :
    ex.deltaEst v =
      (ex.outputRecvTime v).map (fun t ↦ clocks v t - clocks v (p v) - d + u - S) := by
  unfold deltaEst outputLocalTime
  rw [Option.map_map]
  rfl

/-- Local time by which `TCB^r` terminates at node `v` (`main.tex:330`, `333`, `625`). -/
noncomputable def termLocalTime (ex : TCBExecution d u ϑ S H clocks sig dealer r p)
    (v : P) : ℝ :=
  match ex.firstDirect v with
  | none => clocks v (p v) + ϑ * (d + (ϑ + 1) * S)
  | some t_v => clocks v t_v + d - 2 * u

/-- If `firstDirect v = none`, then `outputRecvTime v = none`. -/
theorem outputRecvTime_eq_none_of_firstDirect_none
    (ex : TCBExecution d u ϑ S H clocks sig dealer r p) {v : P}
    (hnone : ex.firstDirect v = none) : ex.outputRecvTime v = none := by
  unfold outputRecvTime
  rw [hnone]

/-- If `outputRecvTime v = some t`, then `firstDirect v = some t`. -/
theorem firstDirect_eq_some_of_outputRecvTime
    (ex : TCBExecution d u ϑ S H clocks sig dealer r p) {v : P} {t : ℝ}
    (ht : ex.outputRecvTime v = some t) : ex.firstDirect v = some t := by
  cases h : ex.firstDirect v with
  | none => simp only [outputRecvTime, h] at ht; cases ht
  | some t₀ =>
    simp only [outputRecvTime, h] at ht
    split_ifs at ht
    rw [Option.some.inj ht]

/-- Every accepted reception time returned by `outputRecvTime` is nonnegative and has local clock
value at most `termLocalTime` (when `0 ≤ u` and `2 * u ≤ d`). -/
theorem outputRecvTime_bounds (ex : TCBExecution d u ϑ S H clocks sig dealer r p)
    (hu : 0 ≤ u) (h2u : 2 * u ≤ d) {v : P} (hv : v ∈ H) {t : ℝ}
    (ht : ex.outputRecvTime v = some t) :
    0 ≤ t ∧ clocks v t ≤ ex.termLocalTime v := by
  have hfd : ex.firstDirect v = some t := ex.firstDirect_eq_some_of_outputRecvTime ht
  obtain ⟨⟨e, he_mem, _, _, he_recv⟩, _⟩ := ex.firstDirect_some v hv t hfd
  have he_val := ex.msg_valid e he_mem
  refine ⟨by linarith, ?_⟩
  simp only [termLocalTime, hfd]
  linarith

/-- Upper bound on the local termination time of `TCB^r` (`main.tex:625`):
`termLocalTime ≤ H_v(p_v^r) + (ϑ + 1) * d - 2 * u + (ϑ² + ϑ) * S` whenever `2 * u ≤ d`. -/
theorem termLocalTime_le (ex : TCBExecution d u ϑ S H clocks sig dealer r p)
    (h2u : 2 * u ≤ d) {v : P} (hv : v ∈ H) :
    ex.termLocalTime v ≤
      clocks v (p v) + (ϑ + 1) * d - 2 * u + (ϑ ^ 2 + ϑ) * S := by
  unfold termLocalTime
  cases hfd : ex.firstDirect v with
  | none => linarith
  | some t_v =>
    have hspec := ex.firstDirect_some v hv t_v hfd
    linarith [hspec.2.2.1]

/-- For an honest dealer `dealer ∈ H`, its send time satisfies
`S ≤ dealerSendTime - p dealer ≤ ϑ * S` (`main.tex:344`). -/
theorem honest_dealer_sendTime_bounds (ex : TCBExecution d u ϑ S H clocks sig dealer r p)
    (hϑ : 1 < ϑ) (hS : 0 ≤ S) (hdH : dealer ∈ H) :
    S ≤ ex.dealerSendTime - p dealer ∧ ex.dealerSendTime - p dealer ≤ ϑ * S := by
  have hp0 : 0 ≤ p dealer := ex.pulse_nonneg dealer hdH
  obtain ⟨ht0, hH⟩ := ex.honest_dealer_time hdH
  have hϑ0 : 0 < ϑ := by linarith
  have hle : p dealer ≤ ex.dealerSendTime :=
    (clocks dealer).le_of_apply_le hp0 ht0 (by linarith [mul_nonneg (le_of_lt hϑ0) hS])
  have hlo := (clocks dealer).rate_lower' hp0 hle
  have hhi := (clocks dealer).rate_upper' hp0 hle
  rw [hH] at hlo hhi
  constructor
  · nlinarith
  · linarith

/-- **Lemma `lem:correctscb1` (`main.tex:339-358`)**: if `‖p^r‖ ≤ S`, `1 < ϑ`, `0 ≤ u`,
`2 * u ≤ d`, `0 ≤ S`, and the dealer is honest (`dealer ∈ H`), then every honest node `v ∈ H`
outputs a non-`⊥` reception time `t_v ∈ [dealerSendTime + d - u, dealerSendTime + d]`
(and local time `h = clocks v t_v`). -/
theorem lem_correctscb1 (ex : TCBExecution d u ϑ S H clocks sig dealer r p)
    {hH : H.Nonempty} (hϑ : 1 < ϑ) (hu : 0 ≤ u) (h2u : 2 * u ≤ d) (hS : 0 ≤ S)
    (hspread : spread H hH p ≤ S) (hdH : dealer ∈ H) {v : P} (hv : v ∈ H) :
    ∃ t_v : ℝ,
      ex.outputRecvTime v = some t_v ∧
      ex.outputLocalTime v = some (clocks v t_v) ∧
      ex.dealerSendTime + (d - u) ≤ t_v ∧
      t_v ≤ ex.dealerSendTime + d ∧
      p v ≤ t_v := by
  classical
  have hϑ0 : 0 < ϑ := by linarith
  have hdu : 0 ≤ d - u := by linarith
  obtain ⟨htw0, _⟩ := ex.honest_dealer_time hdH
  obtain ⟨hS_lo, hS_hi⟩ := ex.honest_dealer_sendTime_bounds hϑ hS hdH
  obtain ⟨e₀, he₀_mem, he₀_src, he₀_dst, he₀_send⟩ := ex.honest_dealer_sends hdH v hv
  have he₀_val := ex.msg_valid e₀ he₀_mem
  have hpv0 : 0 ≤ p v := ex.pulse_nonneg v hv
  have hdiff_lo : p v - p dealer ≤ S := (sub_le_spread H hH p hv hdH).trans hspread
  have hdiff_hi : p dealer - p v ≤ S := (sub_le_spread H hH p hdH hv).trans hspread
  have htw_ge_pv : p v ≤ ex.dealerSendTime := by linarith
  have he₀_ge_tw : ex.dealerSendTime ≤ e₀.recvTime := by linarith [he₀_val.2.2.1]
  have he₀_ge_pv : p v ≤ e₀.recvTime := htw_ge_pv.trans he₀_ge_tw
  -- e₀ arrives inside the acceptance window
  have hwin_lo : clocks v (p v) ≤ clocks v e₀.recvTime :=
    (clocks v).monotoneOn_Ici hpv0 (hpv0.trans he₀_ge_pv) he₀_ge_pv
  have hwin_hi : clocks v e₀.recvTime ≤ clocks v (p v) + ϑ * (d + (ϑ + 1) * S) := by
    have hup := (clocks v).rate_upper' hpv0 he₀_ge_pv
    have htv_le : e₀.recvTime ≤ ex.dealerSendTime + d := by linarith [he₀_val.2.2.2]
    nlinarith
  -- Hence firstDirect v = some t_v
  have hfd_ne : ex.firstDirect v ≠ none := by
    intro hnone
    exact ex.firstDirect_none v hv hnone e₀ he₀_mem he₀_src he₀_dst ⟨hwin_lo, hwin_hi⟩
  obtain ⟨t_v, hfd⟩ := Option.ne_none_iff_exists'.mp hfd_ne
  obtain ⟨⟨e₁, he₁_mem, he₁_src, he₁_dst, he₁_recv⟩, hlo1, hhi1, _⟩ :=
    ex.firstDirect_some v hv t_v hfd
  have he₁_val := ex.msg_valid e₁ he₁_mem
  have he₁_send : e₁.sendTime = ex.dealerSendTime :=
    ex.honest_dealer_unique hdH e₁ he₁_mem he₁_src
  have htv_lo : ex.dealerSendTime + (d - u) ≤ t_v := by linarith [he₁_val.2.2.1]
  have htv_hi : t_v ≤ ex.dealerSendTime + d := by linarith [he₁_val.2.2.2]
  have htv_ge_pv : p v ≤ t_v := by linarith
  have htv0 : 0 ≤ t_v := hpv0.trans htv_ge_pv
  -- No valid echo from x ≠ dealer arrives before local time H_v(t_v) + d - 2u
  have hno_early : ¬ ∃ e ∈ ex.messages, e.src ≠ dealer ∧ e.dst = v ∧
      clocks v e.recvTime < clocks v t_v + d - 2 * u := by
    rintro ⟨e, he_mem, he_src, _, he_lt⟩
    have he_val := ex.msg_valid e he_mem
    have he_unf := ex.unforgeable hdH e he_mem he_src
    have he_recv_lo : ex.dealerSendTime + 2 * (d - u) ≤ e.recvTime := by
      linarith [he_val.2.2.1]
    have htv_le_er : t_v ≤ e.recvTime := by linarith
    have hrate := (clocks v).rate_lower' htv0 htv_le_er
    linarith
  refine ⟨t_v, ?_, ?_, htv_lo, htv_hi, htv_ge_pv⟩
  · simp only [outputRecvTime, hfd, hno_early, ↓reduceIte]
  · simp only [outputLocalTime, outputRecvTime, hfd, hno_early, ↓reduceIte, Option.map_some]

/-- **Lemma `lemma:rtbound` (`main.tex:361-366`)**: if `1 < ϑ`, `0 ≤ u`, `2 * u ≤ d`, and two
honest nodes `u₀, v₀ ∈ H` both output non-`⊥` reception times `t_u, t_v` in `TCB^r` with dealer
`dealer`, then `|t_u - t_v| ≤ (1 - 1 / ϑ) * d + 2 * u / ϑ`. -/
theorem lemma_rtbound (ex : TCBExecution d u ϑ S H clocks sig dealer r p)
    (hϑ : 1 < ϑ) (hu : 0 ≤ u) (h2u : 2 * u ≤ d)
    {u₀ v₀ : P} (hu₀ : u₀ ∈ H) (hv₀ : v₀ ∈ H) {t_u t_v : ℝ}
    (h_out_u : ex.outputRecvTime u₀ = some t_u)
    (h_out_v : ex.outputRecvTime v₀ = some t_v) :
    |t_u - t_v| ≤ (1 - 1 / ϑ) * d + 2 * u / ϑ := by
  classical
  have hϑ0 : 0 < ϑ := by linarith
  -- Case split: honest dealer vs non-honest dealer
  by_cases hdH : dealer ∈ H
  · -- Honest dealer: both t_u and t_v lie in [dealerSendTime + d - u, dealerSendTime + d]
    have hfd_u : ex.firstDirect u₀ = some t_u := by
      cases h : ex.firstDirect u₀ with
      | none => simp only [outputRecvTime, h] at h_out_u; cases h_out_u
      | some t =>
        simp only [outputRecvTime, h] at h_out_u
        split_ifs at h_out_u
        rw [Option.some.inj h_out_u]
    have hfd_v : ex.firstDirect v₀ = some t_v := by
      cases h : ex.firstDirect v₀ with
      | none => simp only [outputRecvTime, h] at h_out_v; cases h_out_v
      | some t =>
        simp only [outputRecvTime, h] at h_out_v
        split_ifs at h_out_v
        rw [Option.some.inj h_out_v]
    obtain ⟨⟨eu, heu_mem, heu_src, _, heu_recv⟩, _⟩ := ex.firstDirect_some u₀ hu₀ t_u hfd_u
    obtain ⟨⟨ev, hev_mem, hev_src, _, hev_recv⟩, _⟩ := ex.firstDirect_some v₀ hv₀ t_v hfd_v
    have heu_s := ex.honest_dealer_unique hdH eu heu_mem heu_src
    have hev_s := ex.honest_dealer_unique hdH ev hev_mem hev_src
    have heu_v := ex.msg_valid eu heu_mem
    have hev_v := ex.msg_valid ev hev_mem
    have habs : |t_u - t_v| ≤ u := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hu_le : u ≤ (1 - 1 / ϑ) * d + 2 * u / ϑ := by
      have hmul : ϑ * u ≤ ϑ * ((1 - 1 / ϑ) * d + 2 * u / ϑ) := by
        have h1 : ϑ * ((1 - 1 / ϑ) * d + 2 * u / ϑ) = (ϑ - 1) * d + 2 * u := by field_simp
        rw [h1]
        nlinarith
      exact le_of_mul_le_mul_left hmul hϑ0
    exact habs.trans hu_le
  · -- Faulty dealer (dealer ∉ H), so u₀ ≠ dealer and v₀ ≠ dealer
    have hu_ne : u₀ ≠ dealer := fun h ↦ hdH (h ▸ hu₀)
    have hv_ne : v₀ ≠ dealer := fun h ↦ hdH (h ▸ hv₀)
    -- Helper proving the one-sided bound t_a - t_b ≤ (1 - 1 / ϑ) * d + 2 * u / ϑ
    have hbound : ∀ {a b : P} {ta tb : ℝ}, a ∈ H → b ∈ H → b ≠ dealer →
        ex.outputRecvTime a = some ta → ex.outputRecvTime b = some tb →
        ta - tb ≤ (1 - 1 / ϑ) * d + 2 * u / ϑ := by
      intro a b ta tb ha hb hb_ne hoa hob
      have hfda : ex.firstDirect a = some ta := by
        cases h : ex.firstDirect a with
        | none => simp only [outputRecvTime, h] at hoa; cases hoa
        | some t =>
          simp only [outputRecvTime, h] at hoa
          split_ifs at hoa
          rw [Option.some.inj hoa]
      have hfdb : ex.firstDirect b = some tb := by
        cases h : ex.firstDirect b with
        | none => simp only [outputRecvTime, h] at hob; cases hob
        | some t =>
          simp only [outputRecvTime, h] at hob
          split_ifs at hob
          rw [Option.some.inj hob]
      have hno_a : ¬ ∃ e ∈ ex.messages, e.src ≠ dealer ∧ e.dst = a ∧
          clocks a e.recvTime < clocks a ta + d - 2 * u := by
        intro hex
        simp only [outputRecvTime, hfda, hex, ↓reduceIte] at hoa
        cases hoa
      obtain ⟨e, he_mem, he_src, he_dst, he_send⟩ := ex.honest_echo b hb hb_ne tb hfdb a ha
      have he_val := ex.msg_valid e he_mem
      have hH_ge : clocks a ta + d - 2 * u ≤ clocks a e.recvTime := by
        by_contra hlt
        push Not at hlt
        exact hno_a ⟨e, he_mem, he_src ▸ hb_ne, he_dst, hlt⟩
      have hta0 : 0 ≤ ta := by
        obtain ⟨⟨ea, hea_mem, _, _, hea_recv⟩, _⟩ := ex.firstDirect_some a ha ta hfda
        have hea_val := ex.msg_valid ea hea_mem
        linarith
      have her0 : 0 ≤ e.recvTime := by linarith [he_val.2.1, he_val.2.2.1]
      have hta_le_er : ta ≤ e.recvTime :=
        (clocks a).le_of_apply_le hta0 her0 (by linarith)
      have hrate := (clocks a).rate_upper' hta0 hta_le_er
      have hdiff_ge : (d - 2 * u) / ϑ ≤ e.recvTime - ta := by
        rw [div_le_iff₀ hϑ0]
        linarith
      have hfinal : ta - tb ≤ d - (d - 2 * u) / ϑ := by linarith [he_val.2.2.2]
      have hrew : d - (d - 2 * u) / ϑ = (1 - 1 / ϑ) * d + 2 * u / ϑ := by field_simp; ring
      linarith
    exact abs_sub_le_iff.mpr
      ⟨hbound hu₀ hv₀ hv_ne h_out_u h_out_v, hbound hv₀ hu₀ hu_ne h_out_v h_out_u⟩

/-- **Real-time reception bounds for honest dealer**: for `v, w ∈ H` and `‖p‖ ≤ S`,
the reception time `t_v` of `w`'s broadcast lies in `[p w + S + d - u, p w + ϑ * S + d]`. -/
theorem honest_recvTime_mem_Icc (ex : TCBExecution d u ϑ S H clocks sig dealer r p)
    {hH : H.Nonempty} (hϑ : 1 < ϑ) (hu : 0 ≤ u) (h2u : 2 * u ≤ d) (hS : 0 ≤ S)
    (hspread : spread H hH p ≤ S) (hdH : dealer ∈ H) {v : P} (hv : v ∈ H) :
    ∃ t_v : ℝ,
      ex.outputRecvTime v = some t_v ∧
      p dealer + S + d - u ≤ t_v ∧
      t_v ≤ p dealer + ϑ * S + d := by
  obtain ⟨t_v, h_out, _, htv_lo, htv_hi, _⟩ :=
    ex.lem_correctscb1 (hH := hH) hϑ hu h2u hS hspread hdH hv
  obtain ⟨hS_lo, hS_hi⟩ := ex.honest_dealer_sendTime_bounds hϑ hS hdH
  exact ⟨t_v, h_out, by linarith, by linarith⟩

/-- **Lemma `lemma:deltabh` / `lem:correctscb2` (`main.tex:388`, `604-622`, sharp form)**:
for `v, dealer ∈ H` with `‖p‖ ≤ S`, `1 < ϑ`, `0 ≤ u`, `2 * u ≤ d`, `0 ≤ S`, the estimate
`Δ^r_{v, dealer}` is non-`⊥` and satisfies
`p dealer - p v ≤ Δ^r_{v, dealer} ≤ p dealer - p v + honestDelta ϑ d u S`. -/
theorem lemma_deltabh (ex : TCBExecution d u ϑ S H clocks sig dealer r p)
    {hH : H.Nonempty} (hϑ : 1 < ϑ) (hu : 0 ≤ u) (h2u : 2 * u ≤ d) (hS : 0 ≤ S)
    (hspread : spread H hH p ≤ S) (hdH : dealer ∈ H) {v : P} (hv : v ∈ H) :
    ∃ Δ : ℝ,
      ex.deltaEst v = some Δ ∧
      p dealer - p v ≤ Δ ∧
      Δ ≤ p dealer - p v + honestDelta ϑ d u S := by
  obtain ⟨t_v, h_out, h_loc, htv_lo, htv_hi, htv_ge_pv⟩ :=
    ex.lem_correctscb1 (hH := hH) hϑ hu h2u hS hspread hdH hv
  obtain ⟨hS_lo, hS_hi⟩ := ex.honest_dealer_sendTime_bounds hϑ hS hdH
  have hpv0 : 0 ≤ p v := ex.pulse_nonneg v hv
  have hlo := (clocks v).rate_lower' hpv0 htv_ge_pv
  have hhi := (clocks v).rate_upper' hpv0 htv_ge_pv
  have hdiff_hi : p dealer - p v ≤ S := (sub_le_spread H hH p hdH hv).trans hspread
  refine ⟨clocks v t_v - clocks v (p v) - d + u - S, ?_, ?_, ?_⟩
  · simp only [deltaEst, h_loc, Option.map_some]
  · linarith
  · unfold honestDelta
    nlinarith

/-- Corollary of `lemma_deltabh`: under `sharpDelta`, `Δ^r_{v, dealer} ∈ [p dealer - p v,
p dealer - p v + sharpDelta ϑ d u S]`. -/
theorem lemma_deltabh_sharp (ex : TCBExecution d u ϑ S H clocks sig dealer r p)
    {hH : H.Nonempty} (hϑ : 1 < ϑ) (hu : 0 ≤ u) (h2u : 2 * u ≤ d) (hS : 0 ≤ S)
    (hspread : spread H hH p ≤ S) (hdH : dealer ∈ H) {v : P} (hv : v ∈ H) :
    ∃ Δ : ℝ,
      ex.deltaEst v = some Δ ∧
      p dealer - p v ≤ Δ ∧
      Δ ≤ p dealer - p v + sharpDelta ϑ d u S := by
  obtain ⟨Δ, hΔ, hlo, hhi⟩ := ex.lemma_deltabh (hH := hH) hϑ hu h2u hS hspread hdH hv
  have hle := honestDelta_le_sharpDelta (d := d) hϑ (by linarith) hu hS
  exact ⟨Δ, hΔ, hlo, by linarith⟩

/-- Corollary of `lemma_deltabh`: the paper's strict inequality `Δ < p dealer - p v + paperDelta`
holds whenever `(ϑ - 1) * (2 + ϑ - 2 * ϑ^2) * S < u + (ϑ^2 - ϑ) * d`. -/
theorem lemma_deltabh_paper_of_cond (ex : TCBExecution d u ϑ S H clocks sig dealer r p)
    {hH : H.Nonempty} (hϑ : 1 < ϑ) (hu : 0 ≤ u) (h2u : 2 * u ≤ d) (hS : 0 ≤ S)
    (hspread : spread H hH p ≤ S) (hdH : dealer ∈ H) {v : P} (hv : v ∈ H)
    (hcond : (ϑ - 1) * (2 + ϑ - 2 * ϑ ^ 2) * S < u + (ϑ ^ 2 - ϑ) * d) :
    ∃ Δ : ℝ,
      ex.deltaEst v = some Δ ∧
      p dealer - p v ≤ Δ ∧
      Δ < p dealer - p v + paperDelta ϑ d u S := by
  obtain ⟨Δ, hΔ, hlo, hhi⟩ := ex.lemma_deltabh (hH := hH) hϑ hu h2u hS hspread hdH hv
  have hcmp : honestDelta ϑ d u S < paperDelta ϑ d u S := by
    unfold honestDelta paperDelta
    nlinarith
  exact ⟨Δ, hΔ, hlo, lt_of_le_of_lt hhi (by linarith)⟩

/-- **Lemma `lemma:deltabf` / `lem:scb1` (`main.tex:395-408`, sharp form)**:
if `v, w ∈ H` both output non-`⊥` estimates `Δ_v, Δ_w` in `TCB^r` with dealer `dealer`, then
`|Δ_v - Δ_w - (p w - p v)| ≤ faultyDelta ϑ d u S`. -/
theorem lemma_deltabf_sharp (ex : TCBExecution d u ϑ S H clocks sig dealer r p)
    (hϑ : 1 < ϑ) (hu : 0 ≤ u) (h2u : 2 * u ≤ d)
    {v w : P} (hv : v ∈ H) (hw : w ∈ H) {Δ_v Δ_w : ℝ}
    (hΔv : ex.deltaEst v = some Δ_v) (hΔw : ex.deltaEst w = some Δ_w) :
    |Δ_v - Δ_w - (p w - p v)| ≤ faultyDelta ϑ d u S := by
  have hϑ0 : 0 < ϑ := by linarith
  -- Extract reception times t_v and t_w
  have hextract : ∀ {x : P} {Δ : ℝ}, x ∈ H → ex.deltaEst x = some Δ →
      ∃ t_x : ℝ, ex.outputRecvTime x = some t_x ∧
        Δ = clocks x t_x - clocks x (p x) - d + u - S ∧
        p x ≤ t_x ∧
        clocks x t_x - clocks x (p x) ≤ ϑ * (d + (ϑ + 1) * S) := by
    intro x Δ hx hΔ
    cases h_out : ex.outputRecvTime x with
    | none =>
      simp only [deltaEst, outputLocalTime, h_out, Option.map_none] at hΔ
      cases hΔ
    | some t_x =>
      simp only [deltaEst, outputLocalTime, h_out, Option.map_some, Option.some.injEq] at hΔ
      have hfd : ex.firstDirect x = some t_x := by
        cases h : ex.firstDirect x with
        | none => simp only [outputRecvTime, h] at h_out; cases h_out
        | some t =>
          simp only [outputRecvTime, h] at h_out
          split_ifs at h_out
          rw [Option.some.inj h_out]
      have hspec := ex.firstDirect_some x hx t_x hfd
      have htx0 : 0 ≤ t_x := by
        obtain ⟨e, he_mem, _, _, he_recv⟩ := hspec.1
        have he_val := ex.msg_valid e he_mem
        linarith
      have hpx_le : p x ≤ t_x :=
        (clocks x).le_of_apply_le (ex.pulse_nonneg x hx) htx0 hspec.2.1
      exact ⟨t_x, rfl, hΔ.symm, hpx_le, by linarith [hspec.2.2.1]⟩
  obtain ⟨t_v, hout_v, hΔv_eq, hpv_le, hwin_v⟩ := hextract hv hΔv
  obtain ⟨t_w, hout_w, hΔw_eq, hpw_le, hwin_w⟩ := hextract hw hΔw
  have hrt := ex.lemma_rtbound hϑ hu h2u hv hw hout_v hout_w
  -- Prove one-sided bound (H_a(t_a) - H_a(p_a)) - (H_b(t_b) - H_b(p_b)) - (p_b - p_a) ≤ faultyDelta
  have honesided : ∀ {a b : P} {ta tb : ℝ}, a ∈ H → b ∈ H →
      p a ≤ ta → p b ≤ tb →
      clocks a ta - clocks a (p a) ≤ ϑ * (d + (ϑ + 1) * S) →
      ta - tb ≤ (1 - 1 / ϑ) * d + 2 * u / ϑ →
      (clocks a ta - clocks a (p a)) - (clocks b tb - clocks b (p b)) - (p b - p a) ≤
        faultyDelta ϑ d u S := by
    intro a b ta tb ha hb hpa hpb hwina htab
    have hlo_b := (clocks b).rate_lower' (ex.pulse_nonneg b hb) hpb
    have hhi_a := (clocks a).rate_upper' (ex.pulse_nonneg a ha) hpa
    -- (H_a(ta) - H_a(pa)) - (ta - pa) ≤ (1 - 1/ϑ) * (H_a(ta) - H_a(pa))
    have hdrift : (clocks a ta - clocks a (p a)) - (ta - p a) ≤
        (1 - 1 / ϑ) * (clocks a ta - clocks a (p a)) := by
      have hmul : ϑ * ((clocks a ta - clocks a (p a)) - (ta - p a)) ≤
          ϑ * ((1 - 1 / ϑ) * (clocks a ta - clocks a (p a))) := by
        have hrew : ϑ * ((1 - 1 / ϑ) * (clocks a ta - clocks a (p a))) =
            (ϑ - 1) * (clocks a ta - clocks a (p a)) := by field_simp
        rw [hrew]
        nlinarith
      exact le_of_mul_le_mul_left hmul hϑ0
    have hdrift_ub : (1 - 1 / ϑ) * (clocks a ta - clocks a (p a)) ≤
        (ϑ - 1) * (d + (ϑ + 1) * S) := by
      have hcoef : 0 ≤ 1 - 1 / ϑ := by
        have : 1 / ϑ ≤ 1 := by rw [div_le_iff₀ hϑ0]; linarith
        linarith
      have h1 : (1 - 1 / ϑ) * (clocks a ta - clocks a (p a)) ≤
          (1 - 1 / ϑ) * (ϑ * (d + (ϑ + 1) * S)) :=
        mul_le_mul_of_nonneg_left hwina hcoef
      have h2 : (1 - 1 / ϑ) * (ϑ * (d + (ϑ + 1) * S)) = (ϑ - 1) * (d + (ϑ + 1) * S) := by
        field_simp
      linarith
    have hsum : (ϑ - 1) * (d + (ϑ + 1) * S) + ((1 - 1 / ϑ) * d + 2 * u / ϑ) =
        faultyDelta ϑ d u S := by
      unfold faultyDelta
      field_simp
      ring
    linarith
  have h1 := honesided hv hw hpv_le hpw_le hwin_v (abs_sub_le_iff.mp hrt).1
  have h2 := honesided hw hv hpw_le hpv_le hwin_w (abs_sub_le_iff.mp hrt).2
  rw [hΔv_eq, hΔw_eq]
  rw [abs_le]
  constructor <;> linarith

/-- **Lemma `lemma:deltabf` / `lem:scb1` (`main.tex:395-408`, literal paper `< paperDelta` form)**:
for `1 < ϑ`, `0 ≤ u`, `2 * u ≤ d`, `0 < d`, `0 ≤ S`,
`|Δ_v - Δ_w - (p w - p v)| < paperDelta ϑ d u S`. -/
theorem lemma_deltabf (ex : TCBExecution d u ϑ S H clocks sig dealer r p)
    (hϑ : 1 < ϑ) (hd : 0 < d) (hu : 0 ≤ u) (h2u : 2 * u ≤ d) (hS : 0 ≤ S)
    {v w : P} (hv : v ∈ H) (hw : w ∈ H) {Δ_v Δ_w : ℝ}
    (hΔv : ex.deltaEst v = some Δ_v) (hΔw : ex.deltaEst w = some Δ_w) :
    |Δ_v - Δ_w - (p w - p v)| < paperDelta ϑ d u S := by
  have hsharp := ex.lemma_deltabf_sharp hϑ hu h2u hv hw hΔv hΔw
  have hϑ0 : 0 < ϑ := by linarith
  have hlt : faultyDelta ϑ d u S < paperDelta ϑ d u S := by
    unfold faultyDelta paperDelta
    have hu_le : (2 / ϑ) * u ≤ 2 * u := by
      have : 2 / ϑ ≤ 2 := by rw [div_le_iff₀ hϑ0]; linarith
      nlinarith
    have hd_lt : (ϑ - 1 / ϑ) * d < (ϑ ^ 2 - 1) * d := by
      have h1 : ϑ - 1 / ϑ < ϑ ^ 2 - 1 := by
        have hmul : ϑ * (ϑ - 1 / ϑ) < ϑ * (ϑ ^ 2 - 1) := by
          have hrew : ϑ * (ϑ - 1 / ϑ) = ϑ ^ 2 - 1 := by field_simp
          have hsq : 0 < ϑ ^ 2 - 1 := by nlinarith
          rw [hrew]
          nlinarith
        exact lt_of_mul_lt_mul_left hmul (le_of_lt hϑ0)
      nlinarith
    have hS_le : (ϑ ^ 2 - 1) * S ≤ 2 * (ϑ ^ 3 - ϑ ^ 2) * S := by
      have hcoef : ϑ ^ 2 - 1 ≤ 2 * (ϑ ^ 3 - ϑ ^ 2) := by
        have hfac : 2 * (ϑ ^ 3 - ϑ ^ 2) - (ϑ ^ 2 - 1) = (ϑ - 1) * (2 * ϑ ^ 2 - ϑ - 1) := by ring
        have hpos : 0 ≤ 2 * ϑ ^ 2 - ϑ - 1 := by nlinarith
        nlinarith
      nlinarith
    linarith
  exact lt_of_le_of_lt hsharp hlt

end TCBExecution

/-! ### Compiling counterexamples for Section 3.1–3.2 boundary conditions -/

/-- **Counterexample 1 (open right endpoint in `fig:tcb`, `main.tex:330`)**:
when `H_w` runs at rate `1`, `H_v` runs at rate `ϑ`, `p_w - p_v = S`, and delay is `d`,
the honest dealer's message arrives at the exact upper boundary
`H_v(t_v) = H_v(p_v) + ϑ * (d + (ϑ + 1) * S)`, which lies outside the open interval
`(H_v(p_v), H_v(p_v) + ϑ * (d + (ϑ + 1) * S))`. -/
theorem counterexample_tcb_open_right_endpoint {ϑ d S : ℝ} (hϑ : 1 < ϑ) :
    let H_w := HardwareClock.identity (le_of_lt hϑ)
    let H_v := HardwareClock.linear 0 ϑ (le_refl 0) (le_of_lt hϑ) (le_refl ϑ)
    let p_v : ℝ := 0
    let p_w : ℝ := S
    let t_w : ℝ := p_w + ϑ * S
    let t_v : ℝ := t_w + d
    H_w t_w = H_w p_w + ϑ * S ∧
      H_v t_v = H_v p_v + ϑ * (d + (ϑ + 1) * S) ∧
      ¬ (H_v t_v < H_v p_v + ϑ * (d + (ϑ + 1) * S)) := by
  intro H_w H_v p_v p_w t_w t_v
  refine ⟨?_, ?_, ?_⟩
  · simp only [H_w, HardwareClock.identity_apply, t_w, p_w]
  · simp only [H_v, HardwareClock.linear_apply, t_v, t_w, p_v, p_w]
    ring
  · simp only [H_v, HardwareClock.linear_apply, t_v, t_w, p_v, p_w, not_lt]
    linarith [show 0 + ϑ * (S + ϑ * S + d) = 0 + ϑ * 0 + ϑ * (d + (ϑ + 1) * S) by ring]

/-- **Counterexample 2 (`d < 2u` breaks `lem:correctscb1`, `main.tex:357`)**:
for `d = 1, u = 4/5, ϑ = 11/10` (`2u > d`), an honest dealer's signature sent at `t_w = 0`,
delivered directly at `t_v = d = 1` and relayed via a third node at `t_v' = 2(d - u) = 2/5`
satisfies `H_v(t_v') < H_v(t_v) + d - 2u` when `H_v` runs at rate `ϑ`, causing `v` to reject
an honest dealer. -/
theorem counterexample_tcb_small_delay_validity :
    let d : ℝ := 1
    let u : ℝ := 4 / 5
    let ϑ : ℝ := 11 / 10
    let H_v := HardwareClock.linear 0 ϑ (le_refl 0) (by norm_num) (le_refl ϑ)
    let t_v : ℝ := d
    let t_v' : ℝ := 2 * (d - u)
    0 ≤ u ∧ u ≤ d ∧ 1 < ϑ ∧
      d - u ≤ t_v - 0 ∧ t_v - 0 ≤ d ∧
      2 * (d - u) ≤ t_v' - 0 ∧
      H_v t_v' < H_v t_v + d - 2 * u := by
  dsimp only
  simp only [HardwareClock.linear_apply]
  norm_num

/-- **Counterexample 3 (echo lower cutoff `H_u(p_u^r)` in `fig:tcb` line 332 breaks
`lemma:rtbound`)**: for `d = 1, u = 0, ϑ = 11/10, S = 2`, if `p_v = 0, p_u = 2`, a faulty dealer
delivers to `v` at `t_v = 1/10` and to `u` at `t_u = 21/10`. Node `v`'s echo arrives at `u` at
`t = 11/10 < p_u`, so `H_u(t) < H_u(p_u)` falls outside `(H_u(p_u), H_u(t_u) + d - 2u)`, yet
`|t_u - t_v| = 2 > (1 - 1/ϑ) * d + 2 * u / ϑ`. -/
theorem counterexample_tcb_echo_lower_cutoff :
    let d : ℝ := 1
    let u : ℝ := 0
    let ϑ : ℝ := 11 / 10
    let S : ℝ := 2
    let H_u := HardwareClock.identity (by norm_num : (1 : ℝ) ≤ ϑ)
    let p_v : ℝ := 0
    let p_u : ℝ := S
    let t_v : ℝ := 1 / 10
    let t_u : ℝ := 21 / 10
    let t_echo : ℝ := t_v + d
    0 ≤ u ∧ 2 * u ≤ d ∧ 1 < ϑ ∧
      p_u - p_v ≤ S ∧
      H_u t_echo < H_u p_u ∧
      (1 - 1 / ϑ) * d + 2 * u / ϑ < |t_u - t_v| := by
  dsimp only
  simp only [HardwareClock.identity_apply]
  norm_num

/-- **Counterexample 4 (`lemma:deltabh` upper bound `< p_w - p_v + paperDelta`,
`main.tex:388`, `620`)**: for `ϑ = 21/20, d = 1, u = 0, S = 10`, with `H_w` at rate `1`,
`H_v` at rate `ϑ`, `p_v = 0`, `p_w = S`, and delay `d`, the honest estimate `Δ^r_{v, w}`
strictly exceeds `p_w - p_v + paperDelta ϑ d u S`. -/
theorem counterexample_deltabh_paperDelta :
    let ϑ : ℝ := 21 / 20
    let d : ℝ := 1
    let u : ℝ := 0
    let S : ℝ := 10
    let H_w := HardwareClock.identity (by norm_num : (1 : ℝ) ≤ ϑ)
    let H_v := HardwareClock.linear 0 ϑ (le_refl 0) (by norm_num) (le_refl ϑ)
    let p_v : ℝ := 0
    let p_w : ℝ := S
    let t_w : ℝ := p_w + ϑ * S
    let t_v : ℝ := t_w + d
    let Δ : ℝ := H_v t_v - H_v p_v - d + u - S
    1 < ϑ ∧ 0 ≤ u ∧ 2 * u ≤ d ∧ 0 ≤ S ∧
      H_w t_w = H_w p_w + ϑ * S ∧
      p_w - p_v + paperDelta ϑ d u S < Δ := by
  dsimp only
  simp only [HardwareClock.identity_apply, HardwareClock.linear_apply, paperDelta]
  norm_num

end Papers.arxiv_2203_02553

end
