module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleixo Sanchez, Alistair Stewart, Fatemeh
   Shirazi, "Bridging Sapling: Private Cross-Chain Transfers", arXiv:2204.10611,
   https://arxiv.org/abs/2204.10611. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zclaim Protocol Collateral Bounds and State Machines

Formalizes the collateralization and fee relations (`eq:collateral_issue`, Section 3.4) and the
abstract Issue and Redeem labeled transition systems (Section 3.5, Algorithms 1–2 `alg:issue`,
`alg:redeem`) from Aleixo Sanchez, Alistair Stewart, and Fatemeh Shirazi,
*Bridging Sapling: Private Cross-Chain Transfers* (`arXiv:2204.10611`, `main.tex:593-783`).

## Main definitions

- `Papers.arxiv_2204_10611.CollateralBounds`: collateral and fee parameter relation
  `i_col ≥ v_max * (1 - f) * σ_std * xr_cap` (`eq:collateral_issue`, `main.tex:596-598`).
- `Papers.arxiv_2204_10611.IssueState`, `IssueOp`, `issueLTS`: the Issue sub-protocol as a
  `Cslib.LTS` (`main.tex:690-760`, `alg:issue`).
- `Papers.arxiv_2204_10611.RedeemState`, `RedeemOp`, `redeemLTS`: the Redeem sub-protocol as a
  `Cslib.LTS` (`main.tex:702-782`, `alg:redeem`).

## Main results

- `Papers.arxiv_2204_10611.CollateralBounds.issue_backed`: any valid Issue request
  `zecLock ≤ vmax` produces `wzecCreate = zecLock * (1 - f)` backed at ratio `≥ σ_std`.
- `Papers.arxiv_2204_10611.redeem_implicit_fee`: in a Redeem request, the vault's obligation
  reduction exceeds the released ZEC by `f * wzecBurn ≥ 0` (`main.tex:652-655`).
- `Papers.arxiv_2204_10611.issueLTS_deterministic`, `redeemLTS_deterministic`: both operational
  transition systems are deterministic (`Cslib.LTS.Deterministic`).
- `Papers.arxiv_2204_10611.issue_algorithm_traces`, `redeem_algorithm_traces`: complete
  multistep executions corresponding to every branch of Algorithms 1 and 2.
-/

public section

namespace Papers.arxiv_2204_10611

open Cslib

/-! ### Collateralization and Fee Relations (Section 3.4) -/

/-- Collateralization parameters and capacity inequality for a Zclaim vault
(`eq:collateral_issue`, `main.tex:596-603`): `iCol ≥ vmax * (1 - fee) * sstd * xrCap`. -/
@[ext]
structure CollateralBounds where
  /-- Maximum amount of ZEC or wZEC allowed per request (`v_max`). -/
  vmax : ℝ
  /-- Fixed transaction fee rate earned by the vault (`f ∈ [0, 1]`). -/
  fee : ℝ
  /-- Standard collateralization ratio (`σ_std ≥ 0`). -/
  sstd : ℝ
  /-- Exchange rate at proof-of-capacity submission (`xr_cap ≥ 0`). -/
  xrCap : ℝ
  /-- Collateral locked by the vault on the issuing chain (`i_col`). -/
  iCol : ℝ
  /-- Nonnegativity of `v_max`. -/
  vmax_nonneg : 0 ≤ vmax
  /-- Fee rate is nonnegative. -/
  fee_nonneg : 0 ≤ fee
  /-- Fee rate is at most `1`. -/
  fee_le_one : fee ≤ 1
  /-- Standard collateralization ratio is nonnegative. -/
  sstd_nonneg : 0 ≤ sstd
  /-- Exchange rate is nonnegative. -/
  xrCap_nonneg : 0 ≤ xrCap
  /-- Proof-of-capacity inequality (`eq:collateral_issue`, `main.tex:597`). -/
  collateral_ge : vmax * (1 - fee) * sstd * xrCap ≤ iCol

attribute [nolint defsWithUnderscore] CollateralBounds.vmax CollateralBounds.fee
  CollateralBounds.sstd CollateralBounds.xrCap CollateralBounds.iCol

/-- Amount of wZEC minted in step 4 of the Issue protocol (`main.tex:624`):
`wZEC_create = ZEC_lock * (1 - f)`. -/
@[nolint defsWithUnderscore]
def issuedAmount (fee zecLock : ℝ) : ℝ :=
  zecLock * (1 - fee)

/-- Amount of ZEC released in step 2 of the Redeem protocol (`main.tex:652`):
`ZEC_release = wZEC_burn * (1 - f)`. -/
@[nolint defsWithUnderscore]
def releasedAmount (fee wzecBurn : ℝ) : ℝ :=
  wzecBurn * (1 - fee)

/-- Under the proof-of-capacity inequality `eq:collateral_issue` (`main.tex:597`), any valid Issue
request `zecLock ≤ vmax` produces `wZEC_create = zecLock * (1 - f)` that is backed by `iCol` at
collateralization ratio at least `σ_std` (`main.tex:596-626`). -/
theorem CollateralBounds.issue_backed (b : CollateralBounds) {zecLock : ℝ}
    (h_le : zecLock ≤ b.vmax) :
    issuedAmount b.fee zecLock * b.sstd * b.xrCap ≤ b.iCol := by
  have h1 : 0 ≤ 1 - b.fee := sub_nonneg.mpr b.fee_le_one
  have h2 : zecLock * (1 - b.fee) ≤ b.vmax * (1 - b.fee) :=
    mul_le_mul_of_nonneg_right h_le h1
  have h3 : zecLock * (1 - b.fee) * b.sstd ≤ b.vmax * (1 - b.fee) * b.sstd :=
    mul_le_mul_of_nonneg_right h2 b.sstd_nonneg
  have h4 : zecLock * (1 - b.fee) * b.sstd * b.xrCap ≤
      b.vmax * (1 - b.fee) * b.sstd * b.xrCap :=
    mul_le_mul_of_nonneg_right h3 b.xrCap_nonneg
  exact h4.trans b.collateral_ge

/-- In the Redeem protocol (`main.tex:652-655`), the vault's ZEC obligation decreases by
`wZEC_burn` while it releases `ZEC_release = wZEC_burn * (1 - f)`, yielding an implicit fee
`wZEC_burn - ZEC_release = f * wZEC_burn ≥ 0`. -/
theorem redeem_implicit_fee {fee wzecBurn : ℝ} (hf : 0 ≤ fee) (hw : 0 ≤ wzecBurn) :
    wzecBurn - releasedAmount fee wzecBurn = fee * wzecBurn ∧
      releasedAmount fee wzecBurn ≤ wzecBurn := by
  refine ⟨?_, ?_⟩
  · unfold releasedAmount
    ring
  · unfold releasedAmount
    nlinarith

/-- Non-degenerate inhabitant of `CollateralBounds` with concrete realistic parameters
(`v_max = 100`, `f = 1/100`, `σ_std = 3/2`, `xr_cap = 2`, `i_col = 300`). -/
theorem collateralBounds_nonvacuity :
    ∃ b : CollateralBounds, 0 < b.vmax ∧ 0 < b.fee ∧ b.fee < 1 ∧ 0 < b.iCol := by
  refine ⟨⟨100, 1 / 100, 3 / 2, 2, 300, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Issue Sub-Protocol LTS (Section 3.5, Algorithm 1 `alg:issue`) -/

/-- Protocol actors in Zclaim (`main.tex:496-504`). -/
inductive Actor where
  /-- Locks ZEC on Zcash to mint wZEC on the issuing chain. -/
  | issuer
  /-- Burns wZEC on the issuing chain to receive ZEC on Zcash. -/
  | redeemer
  /-- Collateralized intermediary safekeeping ZEC and confirming/challenging requests. -/
  | vault
  /-- Protocol-enforced timeout transition on the issuing chain. -/
  | protocolTimeout
  deriving DecidableEq, Repr

attribute [nolint defsWithUnderscore] instDecidableEqActor instReprActor instReprActor.repr

/-- States of the Issue sub-protocol (`main.tex:298-308,690-760`). -/
inductive IssueState where
  /-- `VaultRegistered`: vault has registered collateral with the registry. -/
  | vaultRegistered
  /-- `NotIssuing`: vault submitted a proof of balance without opening for locks. -/
  | notIssuing
  /-- `IssueStart`: vault submitted a proof of capacity and accepts lock requests. -/
  | issueStart
  /-- `AwaitingMint`: issuer received a lock permit (`requestLock`). -/
  | awaitingMint
  /-- `MintTimeout`: issuer failed to submit `mint` within `Δ_mint`. -/
  | mintTimeout
  /-- `AwaitIssueConfirm`: pending `(T^I_mint)` awaits vault confirmation or challenge. -/
  | awaitIssueConfirm
  /-- `IssueConfirmTimeout`: vault failed to confirm/challenge within `Δ_confirmIssue`. -/
  | issueConfirmTimeout
  /-- `IssueChallenged`: vault proved invalid encryption; `(T^I_mint)` voided. -/
  | issueChallenged
  /-- `IssueSuccess`: `(T^I_mint)` confirmed. -/
  | issueSuccess
  deriving DecidableEq, Repr

attribute [nolint defsWithUnderscore] instDecidableEqIssueState instReprIssueState
  instReprIssueState.repr

/-- Operations (labels) of the Issue sub-protocol (`main.tex:690-760`). -/
inductive IssueOp where
  /-- Vault submits proof of balance (`submitPOB`). -/
  | submitPOB
  /-- Vault submits proof of capacity (`submitPOC`). -/
  | submitPOC
  /-- Issuer requests a lock permit (`requestLock`). -/
  | requestLock
  /-- Issuer locks ZEC on Zcash (`lock`). -/
  | lock
  /-- Issuer submits pending mint transaction (`mint`). -/
  | mint
  /-- Issuer misses the `Δ_mint` deadline (`main.tex:613`). -/
  | mintExpire
  /-- Vault proves invalid ciphertext (`challengeIssue`). -/
  | challengeIssue
  /-- Vault confirms receipt of locked ZEC (`confirmIssue`). -/
  | confirmIssue
  /-- Vault misses `Δ_confirmIssue`, auto-confirming `T^I_mint` (`main.tex:628,699`). -/
  | confirmIssueTimeout
  deriving DecidableEq, Repr

attribute [nolint defsWithUnderscore] instDecidableEqIssueOp instReprIssueOp instReprIssueOp.repr

/-- Authorized actor for each Issue operation (`main.tex:688-736`). -/
@[nolint defsWithUnderscore]
def IssueOp.actor : IssueOp → Actor
  | .submitPOB => .vault
  | .submitPOC => .vault
  | .requestLock => .issuer
  | .lock => .issuer
  | .mint => .issuer
  | .mintExpire => .protocolTimeout
  | .challengeIssue => .vault
  | .confirmIssue => .vault
  | .confirmIssueTimeout => .protocolTimeout

/-- Single-step transition relation of the Issue sub-protocol (`main.tex:690-760`). -/
inductive IssueTr : IssueState → IssueOp → IssueState → Prop where
  | submitPOB_registered : IssueTr .vaultRegistered .submitPOB .notIssuing
  | submitPOB_start : IssueTr .issueStart .submitPOB .notIssuing
  | submitPOB_notIssuing : IssueTr .notIssuing .submitPOB .notIssuing
  | submitPOC_registered : IssueTr .vaultRegistered .submitPOC .issueStart
  | submitPOC_start : IssueTr .issueStart .submitPOC .issueStart
  | submitPOC_notIssuing : IssueTr .notIssuing .submitPOC .issueStart
  | requestLock : IssueTr .issueStart .requestLock .awaitingMint
  | lock : IssueTr .awaitingMint .lock .awaitingMint
  | mint : IssueTr .awaitingMint .mint .awaitIssueConfirm
  | mintExpire : IssueTr .awaitingMint .mintExpire .mintTimeout
  | challengeIssue : IssueTr .awaitIssueConfirm .challengeIssue .issueChallenged
  | confirmIssue : IssueTr .awaitIssueConfirm .confirmIssue .issueSuccess
  | confirmIssueTimeout : IssueTr .awaitIssueConfirm .confirmIssueTimeout .issueSuccess

/-- The Issue sub-protocol modeled as a `Cslib.LTS` (`main.tex:690-760`). -/
@[nolint defsWithUnderscore]
def issueLTS : LTS IssueState IssueOp where
  Tr := IssueTr

/-- The Issue sub-protocol LTS is deterministic: every `(state, op)` pair determines at most one
successor state. -/
theorem issueLTS_deterministic : issueLTS.Deterministic := by
  refine ⟨fun s μ s₁ s₂ h₁ h₂ => ?_⟩
  cases h₁ <;> cases h₂ <;> rfl

/-- Terminal states of `issueLTS` are precisely `mintTimeout`, `issueConfirmTimeout`,
`issueChallenged`, and `issueSuccess`. -/
theorem issueLTS_isTerminal_iff (s : IssueState) :
    issueLTS.IsTerminal s ↔
      s = .mintTimeout ∨ s = .issueConfirmTimeout ∨ s = .issueChallenged ∨ s = .issueSuccess := by
  constructor
  · intro hterm
    cases s with
    | vaultRegistered => exact False.elim (hterm .submitPOC .issueStart .submitPOC_registered)
    | notIssuing => exact False.elim (hterm .submitPOC .issueStart .submitPOC_notIssuing)
    | issueStart => exact False.elim (hterm .requestLock .awaitingMint .requestLock)
    | awaitingMint => exact False.elim (hterm .mint .awaitIssueConfirm .mint)
    | awaitIssueConfirm => exact False.elim (hterm .confirmIssue .issueSuccess .confirmIssue)
    | mintTimeout => exact Or.inl rfl
    | issueConfirmTimeout => exact Or.inr (Or.inl rfl)
    | issueChallenged => exact Or.inr (Or.inr (Or.inl rfl))
    | issueSuccess => exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl) μ s' htr <;> cases htr

/-- Complete multistep executions corresponding to every branch of Algorithm 1 (`alg:issue`,
`main.tex:742-760`): (1) confirmed Issue, (2) auto-confirmed on `Δ_confirmIssue` timeout,
(3) voided by `challengeIssue`, and (4) aborted on `Δ_mint` timeout. -/
theorem issue_algorithm_traces :
    issueLTS.MTr .vaultRegistered
        [.submitPOC, .requestLock, .lock, .mint, .confirmIssue] .issueSuccess ∧
      issueLTS.MTr .vaultRegistered
        [.submitPOC, .requestLock, .lock, .mint, .confirmIssueTimeout] .issueSuccess ∧
      issueLTS.MTr .vaultRegistered
        [.submitPOC, .requestLock, .lock, .mint, .challengeIssue] .issueChallenged ∧
      issueLTS.MTr .vaultRegistered
        [.submitPOC, .requestLock, .lock, .mintExpire] .mintTimeout := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact .stepL .submitPOC_registered (.stepL .requestLock (.stepL .lock
      (.stepL .mint (.stepL .confirmIssue .refl))))
  · exact .stepL .submitPOC_registered (.stepL .requestLock (.stepL .lock
      (.stepL .mint (.stepL .confirmIssueTimeout .refl))))
  · exact .stepL .submitPOC_registered (.stepL .requestLock (.stepL .lock
      (.stepL .mint (.stepL .challengeIssue .refl))))
  · exact .stepL .submitPOC_registered (.stepL .requestLock (.stepL .lock
      (.stepL .mintExpire .refl)))

/-- Safety invariant for Algorithm 1 (`alg:issue`, `main.tex:742-760`): any execution reaching
`IssueSuccess` from `VaultRegistered` must include `submitPOC`, `requestLock`, and `mint`. -/
theorem issue_success_requires_setup_and_mint {ops : List IssueOp}
    (h : issueLTS.MTr .vaultRegistered ops .issueSuccess) :
    .submitPOC ∈ ops ∧ .requestLock ∈ ops ∧ .mint ∈ ops := by
  have aux : ∀ s₁ s₂ (l : List IssueOp), issueLTS.MTr s₁ l s₂ → s₂ = .issueSuccess →
      match s₁ with
      | .vaultRegistered | .notIssuing => .submitPOC ∈ l ∧ .requestLock ∈ l ∧ .mint ∈ l
      | .issueStart => .requestLock ∈ l ∧ .mint ∈ l
      | .awaitingMint => .mint ∈ l
      | _ => True := by
    intro s₁ s₂ l hm hs₂
    induction hm with
    | refl =>
      subst hs₂
      trivial
    | stepL htr hrest ih =>
      have ih' := ih hs₂
      cases htr with
      | submitPOB_registered | submitPOB_notIssuing =>
        exact ⟨List.mem_cons_of_mem _ ih'.1, List.mem_cons_of_mem _ ih'.2.1,
          List.mem_cons_of_mem _ ih'.2.2⟩
      | submitPOB_start =>
        exact ⟨List.mem_cons_of_mem _ ih'.2.1, List.mem_cons_of_mem _ ih'.2.2⟩
      | submitPOC_registered | submitPOC_notIssuing =>
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ ih'.1, List.mem_cons_of_mem _ ih'.2⟩
      | submitPOC_start =>
        exact ⟨List.mem_cons_of_mem _ ih'.1, List.mem_cons_of_mem _ ih'.2⟩
      | requestLock =>
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ ih'⟩
      | lock =>
        exact List.mem_cons_of_mem _ ih'
      | mint =>
        exact List.mem_cons_self
      | mintExpire =>
        exfalso
        have ht : issueLTS.IsTerminal .mintTimeout :=
          (issueLTS_isTerminal_iff .mintTimeout).2 (Or.inl rfl)
        cases hrest with
        | refl => cases hs₂
        | stepL htr' _ => exact ht _ _ htr'
      | challengeIssue | confirmIssue | confirmIssueTimeout =>
        trivial
  exact aux .vaultRegistered .issueSuccess ops h rfl

/-! ### Redeem Sub-Protocol LTS (Section 3.5, Algorithm 2 `alg:redeem`) -/

/-- States of the Redeem sub-protocol (`main.tex:300,310-314,702-782`). -/
inductive RedeemState where
  /-- `NotRedeeming`: vault submitted a proof of insolvency and is exempt from redeem requests. -/
  | notRedeeming
  /-- `RedeemStart`: vault is available to accept redeem requests. -/
  | redeemStart
  /-- `AwaitRedeemConfirm`: pending `(T^I_burn)` awaits vault release/confirmation or challenge. -/
  | awaitRedeemConfirm
  /-- `RedeemConfirmTimeout`: vault failed to confirm/challenge within `Δ_confirmRedeem`. -/
  | redeemConfirmTimeout
  /-- `RedeemChallenged`: vault proved invalid ciphertext; `(T^I_burn)` voided. -/
  | redeemChallenged
  /-- `RedeemSuccess`: vault proved note inclusion; `(T^I_burn)` confirmed. -/
  | redeemSuccess
  deriving DecidableEq, Repr

attribute [nolint defsWithUnderscore] instDecidableEqRedeemState instReprRedeemState
  instReprRedeemState.repr

/-- Operations (labels) of the Redeem sub-protocol (`main.tex:702-782`). -/
inductive RedeemOp where
  /-- Vault submits proof of insolvency (`submitPOI`). -/
  | submitPOI
  /-- Redeemer submits pending burn transaction (`burn`). -/
  | burn
  /-- Vault proves invalid ciphertext (`challengeRedeem`). -/
  | challengeRedeem
  /-- Vault releases ZEC on Zcash (`release`). -/
  | release
  /-- Vault submits inclusion proof and confirms burn (`confirmRedeem`). -/
  | confirmRedeem
  /-- Vault misses `Δ_confirmRedeem`; `(T^I_burn)` voided (`main.tex:659,707`). -/
  | confirmRedeemTimeout
  deriving DecidableEq, Repr

attribute [nolint defsWithUnderscore] instDecidableEqRedeemOp instReprRedeemOp
  instReprRedeemOp.repr

/-- Authorized actor for each Redeem operation (`main.tex:702-736`). -/
@[nolint defsWithUnderscore]
def RedeemOp.actor : RedeemOp → Actor
  | .submitPOI => .vault
  | .burn => .redeemer
  | .challengeRedeem => .vault
  | .release => .vault
  | .confirmRedeem => .vault
  | .confirmRedeemTimeout => .protocolTimeout

/-- Single-step transition relation of the Redeem sub-protocol (`main.tex:702-782`). -/
inductive RedeemTr : RedeemState → RedeemOp → RedeemState → Prop where
  | submitPOI_start : RedeemTr .redeemStart .submitPOI .notRedeeming
  | submitPOI_notRedeeming : RedeemTr .notRedeeming .submitPOI .notRedeeming
  | burn : RedeemTr .redeemStart .burn .awaitRedeemConfirm
  | challengeRedeem : RedeemTr .awaitRedeemConfirm .challengeRedeem .redeemChallenged
  | release : RedeemTr .awaitRedeemConfirm .release .awaitRedeemConfirm
  | confirmRedeem : RedeemTr .awaitRedeemConfirm .confirmRedeem .redeemSuccess
  | confirmRedeemTimeout :
      RedeemTr .awaitRedeemConfirm .confirmRedeemTimeout .redeemConfirmTimeout

/-- The Redeem sub-protocol modeled as a `Cslib.LTS` (`main.tex:702-782`). -/
@[nolint defsWithUnderscore]
def redeemLTS : LTS RedeemState RedeemOp where
  Tr := RedeemTr

/-- The Redeem sub-protocol LTS is deterministic. -/
theorem redeemLTS_deterministic : redeemLTS.Deterministic := by
  refine ⟨fun s μ s₁ s₂ h₁ h₂ => ?_⟩
  cases h₁ <;> cases h₂ <;> rfl

/-- Terminal states of `redeemLTS` are precisely `redeemConfirmTimeout`, `redeemChallenged`,
and `redeemSuccess`. -/
theorem redeemLTS_isTerminal_iff (s : RedeemState) :
    redeemLTS.IsTerminal s ↔
      s = .redeemConfirmTimeout ∨ s = .redeemChallenged ∨ s = .redeemSuccess := by
  constructor
  · intro hterm
    cases s with
    | notRedeeming => exact False.elim (hterm .submitPOI .notRedeeming .submitPOI_notRedeeming)
    | redeemStart => exact False.elim (hterm .burn .awaitRedeemConfirm .burn)
    | awaitRedeemConfirm => exact False.elim (hterm .confirmRedeem .redeemSuccess .confirmRedeem)
    | redeemConfirmTimeout => exact Or.inl rfl
    | redeemChallenged => exact Or.inr (Or.inl rfl)
    | redeemSuccess => exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl) μ s' htr <;> cases htr

/-- Complete multistep executions corresponding to every branch of Algorithm 2 (`alg:redeem`,
`main.tex:765-782`): (1) confirmed Redeem, (2) voided on `Δ_confirmRedeem` timeout, and
(3) voided by `challengeRedeem`. -/
theorem redeem_algorithm_traces :
    redeemLTS.MTr .redeemStart [.burn, .release, .confirmRedeem] .redeemSuccess ∧
      redeemLTS.MTr .redeemStart
        [.burn, .release, .confirmRedeemTimeout] .redeemConfirmTimeout ∧
      redeemLTS.MTr .redeemStart [.burn, .challengeRedeem] .redeemChallenged := by
  refine ⟨?_, ?_, ?_⟩
  · exact .stepL .burn (.stepL .release (.stepL .confirmRedeem .refl))
  · exact .stepL .burn (.stepL .release (.stepL .confirmRedeemTimeout .refl))
  · exact .stepL .burn (.stepL .challengeRedeem .refl)

/-- Safety invariant for Algorithm 2 (`alg:redeem`, `main.tex:765-782`): a vault in `NotRedeeming`
(having submitted a proof of insolvency) cannot transition to `RedeemSuccess`, and reaching
`RedeemSuccess` from `RedeemStart` requires both `burn` and `confirmRedeem`. -/
theorem redeem_success_requires_burn_and_confirm {ops : List RedeemOp}
    (h : redeemLTS.MTr .redeemStart ops .redeemSuccess) :
    .burn ∈ ops ∧ .confirmRedeem ∈ ops := by
  have aux : ∀ s₁ s₂ (l : List RedeemOp), redeemLTS.MTr s₁ l s₂ → s₂ = .redeemSuccess →
      match s₁ with
      | .notRedeeming => False
      | .redeemStart => .burn ∈ l ∧ .confirmRedeem ∈ l
      | .awaitRedeemConfirm => .confirmRedeem ∈ l
      | _ => True := by
    intro s₁ s₂ l hm hs₂
    induction hm with
    | refl =>
      subst hs₂
      trivial
    | stepL htr hrest ih =>
      have ih' := ih hs₂
      cases htr with
      | submitPOI_start | submitPOI_notRedeeming =>
        exact False.elim ih'
      | burn =>
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ ih'⟩
      | release =>
        exact List.mem_cons_of_mem _ ih'
      | confirmRedeem =>
        exact List.mem_cons_self
      | challengeRedeem =>
        exfalso
        have ht : redeemLTS.IsTerminal .redeemChallenged :=
          (redeemLTS_isTerminal_iff .redeemChallenged).2 (Or.inr (Or.inl rfl))
        cases hrest with
        | refl => cases hs₂
        | stepL htr' _ => exact ht _ _ htr'
      | confirmRedeemTimeout =>
        exfalso
        have ht : redeemLTS.IsTerminal .redeemConfirmTimeout :=
          (redeemLTS_isTerminal_iff .redeemConfirmTimeout).2 (Or.inl rfl)
        cases hrest with
        | refl => cases hs₂
        | stepL htr' _ => exact ht _ _ htr'
  exact aux .redeemStart .redeemSuccess ops h rfl

end Papers.arxiv_2204_10611

end
