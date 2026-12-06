module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Bakas, Antonis Michalas, "Heal
   the Privacy: Functional Encryption and Privacy-Preserving Analytics", arXiv:2205.03083,
   https://arxiv.org/abs/2205.03083. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Crypto.Negligible
public import Papers.arxiv_2205_03083.ProtocolSecurity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Key Substitution Attack Soundness (Attack 2 and Proposition 2)

This module formalizes Section 7.1 Attack 2 (Key Substitution Attack, `main.tex:559-561`) and
Section 7.2 Proposition 2 (Key Substitution Attack Soundness, `main.tex:588-607`) of *Heal the
Privacy: Functional Encryption and Privacy-Preserving Analytics* (`arXiv:2205.03083`, `main.tex`).
The full `PSFECryptoSuite` specialization with `pk_A` public-key encryption around `sk_f'` in `m₉`
(`ksaPKEGame`, `proposition_KSA`) lives in `Papers.arxiv_2205_03083.KeySubstitutionPKE`.

Both adversarial avenues in the paper's proof are modeled simultaneously in a two-channel
oracle game:
1. Tampering with `m₉` sent from the Master Authority (MA) to the Analyst (**A**), attempting
   to substitute a wrong noisy functional key `sk' ≠ sk_curr`.
2. Tampering with `m₈` sent from the CSP to MA, attempting to alter `L_index`, the function
   description `f`, or both.

## Main definitions

* `Papers.arxiv_2205_03083.KSAOutput`, `KSAAdversary`, `IsKSAAdversaryPPT`, `ksaOracle`,
  `ksaMAAccepts`, `ksaCSPAccepts`, `ksaAccepts`, `ksaGame`: Attack 2 (`main.tex:559-561`).
* `Papers.arxiv_2205_03083.ksaToMAForger`, `ksaToCSPForger`: explicit uniform strict
  oracle-PPT EUF-CMA forgers targeting MA (`m₉`) and CSP (`m₈`).

## Main results

* `Papers.arxiv_2205_03083.ksa_ma_replay_rejected`, `ksa_csp_replay_rejected`,
  `ksa_honest_accepts`: deterministic replay rejection via timestamp freshness and honest
  acceptance on both `m₉` and `m₈`.
* `Papers.arxiv_2205_03083.isOraclePPT_ksaToMAForger`, `isOraclePPT_ksaToCSPForger`:
  strict oracle-PPT preservation of both channel reductions.
* `Papers.arxiv_2205_03083.succProbability_ksaGame_le_add`: exact two-channel union bound.
* `Papers.arxiv_2205_03083.proposition_KSA_wordSig`: Proposition 2 (`main.tex:588-607`) for any
  EUF-CMA word signature scheme `WS`.
-/

public section

namespace Papers.arxiv_2205_03083

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Attack 2: Key Substitution Attack (`main.tex:559-561, 588-607`) -/

/-- Candidate outputs of a Key Substitution Attack adversary (`main.tex:559-607`):
* `.1`: Approach 1 — forged/substituted `m₉` message `((t_MA, sk'), σ_MA)` sent to Analyst **A**;
* `.2`: Approach 2 — forged/substituted `m₈` message `((t_CSP, (L', g)), σ_CSP)` sent to MA. -/
abbrev KSAOutput :=
  ((ℕ × List Bool) × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool)

/-- Encoding of `KSAOutput`. -/
abbrev encKSAOutput : KSAOutput ↪ List Bool :=
  encPair (encPair encKeyMsg encBits) (encPair encKeyReqMsg encBits)

/-- A Key Substitution Attack adversary (`main.tex:559-561, 588-607`) receives
`(n, encPair encBits encBits (pk_MA, pk_CSP))` and observes both channels via
`Bool × Bool` oracle operations:
* `(false, false)`: past `MA → A` message `m₉`;
* `(false, true)`: current intercepted `MA → A` message `m₉` (at most once);
* `(true, false)`: past `CSP → MA` message `m₈`;
* `(true, true)`: current intercepted `CSP → MA` message `m₈` (at most once). -/
abbrev KSAAdversary := ℕ → List Bool → WordOracleComp (Bool × Bool) KSAOutput

/-- Uniform strict oracle-PPT admissibility for a `KSAAdversary`. -/
abbrev IsKSAAdversaryPPT (adv : KSAAdversary) : Prop :=
  IsOraclePPT encKSAOutput adv

/-- Transcript logs for the two channels in Attack 2: `maLog` (`MA → A`, `m₉`) and
`cspLog` (`CSP → MA`, `m₈`). -/
abbrev KSALogs := List (Bool × (ℕ × List Bool)) × List (Bool × (ℕ × (List Bool × List Bool)))

/-- Two-channel oracle for the Key Substitution Attack experiment (`main.tex:588-607`). -/
def ksaOracle (WS : WordSignatureScheme) (skMA skCSP : List Bool)
    (request : (Bool × Bool) × List Bool) : StateT KSALogs ProbComp (List Bool) :=
  fun logs ↦
    if request.1.1 then
      let pair := keyReqMsgDecoder.decode request.2
      if request.1.2 then
        if logs.2.any Prod.fst then
          return ([], logs)
        else do
          let sig ← WS.sign skCSP (encKeyReqMsg pair)
          return (sig, (logs.1, (true, pair) :: logs.2))
      else do
        let sig ← WS.sign skCSP (encKeyReqMsg pair)
        return (sig, (logs.1, (false, pair) :: logs.2))
    else
      let pair := keyMsgDecoder.decode request.2
      if request.1.2 then
        if logs.1.any Prod.fst then
          return ([], logs)
        else do
          let sig ← WS.sign skMA (encKeyMsg pair)
          return (sig, ((true, pair) :: logs.1, logs.2))
      else do
        let sig ← WS.sign skMA (encKeyMsg pair)
        return (sig, ((false, pair) :: logs.1, logs.2))

/-- Approach 1 acceptance (`MA → A` tampering with `m₉`, `main.tex:598, 604`):
replaces the current functional key `sk_f'` with `sk' ≠ sk_curr`, passes Analyst's timestamp
freshness check, and verifies under `pk_MA`. -/
def ksaMAAccepts (WS : WordSignatureScheme) (pkMA : List Bool)
    (maLog : List (Bool × (ℕ × List Bool))) (outMA : (ℕ × List Bool) × List Bool) : Bool :=
  maLog.any Prod.fst &&
    maLog.all (fun p ↦ if p.1 then decide (outMA.1.2 ≠ p.2.2) else decide (outMA.1.1 ≠ p.2.1)) &&
    WS.verify pkMA (encKeyMsg outMA.1) outMA.2

/-- Approach 2 acceptance (`CSP → MA` tampering with `m₈`, `main.tex:599, 606`):
replaces `(L_index, f)` with `(L', g) ≠ (L_curr, f_curr)` (altering `L_index`, `f`, or both),
passes MA's timestamp freshness check, and verifies under `pk_CSP`. -/
def ksaCSPAccepts (WS : WordSignatureScheme) (pkCSP : List Bool)
    (cspLog : List (Bool × (ℕ × (List Bool × List Bool))))
    (outCSP : (ℕ × (List Bool × List Bool)) × List Bool) : Bool :=
  cspLog.any Prod.fst &&
    cspLog.all (fun p ↦ if p.1 then decide (outCSP.1.2 ≠ p.2.2) else decide (outCSP.1.1 ≠ p.2.1)) &&
    WS.verify pkCSP (encKeyReqMsg outCSP.1) outCSP.2

/-- Semantic characterization of `ksaCSPAccepts = true`. -/
theorem ksaCSPAccepts_eq_true_iff (WS : WordSignatureScheme) (pkCSP : List Bool)
    (cspLog : List (Bool × (ℕ × (List Bool × List Bool))))
    (outCSP : (ℕ × (List Bool × List Bool)) × List Bool) :
    ksaCSPAccepts WS pkCSP cspLog outCSP = true ↔
      cspLog.any Prod.fst = true ∧
        cspLog.all (fun p ↦
          if p.1 then decide (outCSP.1.2 ≠ p.2.2) else decide (outCSP.1.1 ≠ p.2.1)) = true ∧
        WS.verify pkCSP (encKeyReqMsg outCSP.1) outCSP.2 = true := by
  simp only [ksaCSPAccepts, Bool.and_eq_true, and_assoc]

/-- Combined Key Substitution Attack winning condition: succeeds if either Approach 1 (`m₉`) or
Approach 2 (`m₈`) succeeds. -/
def ksaAccepts (WS : WordSignatureScheme) (pkMA pkCSP : List Bool)
    (logs : KSALogs) (out : KSAOutput) : Bool :=
  ksaMAAccepts WS pkMA logs.1 out.1 || ksaCSPAccepts WS pkCSP logs.2 out.2

/-- The Key Substitution Attack experiment against independent MA and CSP signature key pairs. -/
def ksaGame (WS : WordSignatureScheme) (adv : KSAAdversary) (n : ℕ) : ProbComp Bool := do
  let maKeys ← WS.keyGen n
  let cspKeys ← WS.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k))
      (ksaOracle WS maKeys.2 cspKeys.2))
    (adv n (encPair encBits encBits (maKeys.1, cspKeys.1)))).run ([], [])
  return ksaAccepts WS maKeys.1 cspKeys.1 out.2 out.1

/-- Deterministic replay rejection on the `MA → A` channel (`m₉`, `main.tex:604`). -/
theorem ksa_ma_replay_rejected (WS : WordSignatureScheme) (pkMA : List Bool)
    (maLog : List (Bool × (ℕ × List Bool))) {tOld : ℕ} {skOld sk' sig' : List Bool}
    (hmem : (false, (tOld, skOld)) ∈ maLog) :
    ksaMAAccepts WS pkMA maLog ((tOld, sk'), sig') = false := by
  unfold ksaMAAccepts
  have hall : maLog.all
      (fun p ↦ if p.1 then decide (sk' ≠ p.2.2) else decide (tOld ≠ p.2.1)) = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    rw [List.all_eq_true] at htrue
    have hc := htrue (false, (tOld, skOld)) hmem
    simp at hc
  simp only [hall, Bool.and_false, Bool.false_and]

/-- Deterministic replay rejection on the `CSP → MA` channel (`m₈`, `main.tex:606`). -/
theorem ksa_csp_replay_rejected (WS : WordSignatureScheme) (pkCSP : List Bool)
    (cspLog : List (Bool × (ℕ × (List Bool × List Bool))))
    {tOld : ℕ} {lfOld lf' : List Bool × List Bool} {sig' : List Bool}
    (hmem : (false, (tOld, lfOld)) ∈ cspLog) :
    ksaCSPAccepts WS pkCSP cspLog ((tOld, lf'), sig') = false := by
  unfold ksaCSPAccepts
  have hall : cspLog.all
      (fun p ↦ if p.1 then decide (lf' ≠ p.2.2) else decide (tOld ≠ p.2.1)) = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    rw [List.all_eq_true] at htrue
    have hc := htrue (false, (tOld, lfOld)) hmem
    simp at hc
  simp only [hall, Bool.and_false, Bool.false_and]

/-- Non-vacuity of the honest verification checks on both `m₉` and `m₈`. -/
theorem ksa_honest_accepts (WS : WordSignatureScheme) {n : ℕ}
    {pkMA skMA pkCSP skCSP : List Bool}
    (hMA : (pkMA, skMA) ∈ (ProbComp.eval (WS.keyGen n)).support)
    (hCSP : (pkCSP, skCSP) ∈ (ProbComp.eval (WS.keyGen n)).support)
    (oldMATs oldCSPTs : List ℕ) {tMA tCSP : ℕ} {skF sigMA sigCSP : List Bool}
    {lf : List Bool × List Bool}
    (hfreshMA : tMA ∉ oldMATs) (hfreshCSP : tCSP ∉ oldCSPTs)
    (hsigMA : sigMA ∈ (ProbComp.eval (WS.sign skMA (encKeyMsg (tMA, skF)))).support)
    (hsigCSP : sigCSP ∈ (ProbComp.eval (WS.sign skCSP (encKeyReqMsg (tCSP, lf)))).support) :
    (!(oldMATs.contains tMA) && WS.verify pkMA (encKeyMsg (tMA, skF)) sigMA = true) ∧
      (!(oldCSPTs.contains tCSP) && WS.verify pkCSP (encKeyReqMsg (tCSP, lf)) sigCSP = true) := by
  have hncMA : oldMATs.contains tMA = false :=
    Bool.eq_false_iff.mpr fun hc ↦ hfreshMA (List.contains_iff_mem.mp hc)
  have hncCSP : oldCSPTs.contains tCSP = false :=
    Bool.eq_false_iff.mpr fun hc ↦ hfreshCSP (List.contains_iff_mem.mp hc)
  refine ⟨?_, ?_⟩
  · rw [hncMA, Bool.not_false, Bool.true_and]
    exact WS.verify_sign n pkMA skMA hMA (encKeyMsg (tMA, skF)) sigMA hsigMA
  · rw [hncCSP, Bool.not_false, Bool.true_and]
    exact WS.verify_sign n pkCSP skCSP hCSP (encKeyReqMsg (tCSP, lf)) sigCSP hsigCSP

/-! ### Explicit Two-Channel Reductions and Proposition 2 (`main.tex:588-607`) -/

/-- Open handler for Approach 1 reduction (`ksaToMAForger`): forwards `MA → A` signing queries
to the external EUF-CMA oracle while simulating `CSP → MA` queries locally with `skCSP`. -/
def ksaMAForwardHandler (WS : WordSignatureScheme) (bound : ℕ → ℕ → ℕ)
    (n : ℕ) (skCSP : List Bool) (request : (Bool × Bool) × List Bool) :
    StateT (Bool × Bool) (WordOracleComp Unit) (List Bool) :=
  fun st ↦
    if request.1.1 then
      let msg := encKeyReqMsg (keyReqMsgDecoder.decode request.2)
      if request.1.2 then
        if st.2 then
          return ([], st)
        else do
          let sig ← List.take (bound n msg.length) <$>
            ProbOracleComp.sample (WS.sign skCSP msg)
          return (sig, (st.1, true))
      else do
        let sig ← List.take (bound n msg.length) <$>
          ProbOracleComp.sample (WS.sign skCSP msg)
        return (sig, st)
    else
      let msg := encKeyMsg (keyMsgDecoder.decode request.2)
      if request.1.2 then
        if st.1 then
          return ([], st)
        else do
          let sig ← List.take (bound n msg.length) <$> ProbOracleComp.query ((), msg)
          return (sig, (true, st.2))
      else do
        let sig ← List.take (bound n msg.length) <$> ProbOracleComp.query ((), msg)
        return (sig, st)

/-- Open handler for Approach 2 reduction (`ksaToCSPForger`): simulates `MA → A` signing
queries locally with `skMA` while forwarding `CSP → MA` queries to the external EUF-CMA oracle. -/
def ksaCSPForwardHandler (WS : WordSignatureScheme) (bound : ℕ → ℕ → ℕ)
    (n : ℕ) (skMA : List Bool) (request : (Bool × Bool) × List Bool) :
    StateT (Bool × Bool) (WordOracleComp Unit) (List Bool) :=
  fun st ↦
    if request.1.1 then
      let msg := encKeyReqMsg (keyReqMsgDecoder.decode request.2)
      if request.1.2 then
        if st.2 then
          return ([], st)
        else do
          let sig ← List.take (bound n msg.length) <$> ProbOracleComp.query ((), msg)
          return (sig, (st.1, true))
      else do
        let sig ← List.take (bound n msg.length) <$> ProbOracleComp.query ((), msg)
        return (sig, st)
    else
      let msg := encKeyMsg (keyMsgDecoder.decode request.2)
      if request.1.2 then
        if st.1 then
          return ([], st)
        else do
          let sig ← List.take (bound n msg.length) <$>
            ProbOracleComp.sample (WS.sign skMA msg)
          return (sig, (true, st.2))
      else do
        let sig ← List.take (bound n msg.length) <$>
          ProbOracleComp.sample (WS.sign skMA msg)
        return (sig, st)

/-- Approach 1 EUF-CMA forger against MA's signing key (`m₉` channel). -/
def ksaToMAForger (WS : WordSignatureScheme) (bound : ℕ → ℕ → ℕ) (adv : KSAAdversary) : Forger :=
  fun n pkMA ↦ do
    let cspKeys ← ProbOracleComp.sample (WS.keyGen n)
    let (out, _) ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun j ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
        (ksaMAForwardHandler WS bound n cspKeys.2))
      (adv n (encPair encBits encBits (pkMA, cspKeys.1)))).run (false, false)
    return (encKeyMsg out.1.1, out.1.2)

/-- Approach 2 EUF-CMA forger against CSP's signing key (`m₈` channel). -/
def ksaToCSPForger (WS : WordSignatureScheme) (bound : ℕ → ℕ → ℕ) (adv : KSAAdversary) : Forger :=
  fun n pkCSP ↦ do
    let maKeys ← ProbOracleComp.sample (WS.keyGen n)
    let (out, _) ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun j ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
        (ksaCSPForwardHandler WS bound n maKeys.2))
      (adv n (encPair encBits encBits (maKeys.1, pkCSP)))).run (false, false)
    return (encKeyReqMsg out.2.1, out.2.2)

private theorem computableInPolyTime_encKeyDecode :
    ComputableInPolyTime (fun w : List Bool ↦ encKeyMsg (keyMsgDecoder.decode w))
      encBits encBits :=
  keyMsgDecoder.computableInPolyTime.encoding_comp

private theorem computableInPolyTime_encKeyReqDecode :
    ComputableInPolyTime (fun w : List Bool ↦ encKeyReqMsg (keyReqMsgDecoder.decode w))
      encBits encBits :=
  keyReqMsgDecoder.computableInPolyTime.encoding_comp

private theorem length_encPair_bool (a b : Bool × Bool) :
    (encPair encBool encBool a).length = (encPair encBool encBool b).length := by
  cases a with | mk a₁ a₂ =>
  cases b with | mk b₁ b₂ =>
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl

private theorem isOraclePPTOn_ksaMAForwardHandler (WS : WordSignatureScheme)
    {bound : ℕ → ℕ → ℕ}
    (hboundPoly : ComputableInPolyTime (fun p : ℕ × ℕ ↦ bound p.1 p.2)
      (encPair encUnary encUnary) encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encPair (encPair (encPair encUnary encBits) (encPair encBits encBits))
        (encPair (encPair (encPair encBool encBool) encBits) (encPair encBool encBool)))
      (encPair encBits (encPair encBool encBool))
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) ×
          (((Bool × Bool) × List Bool) × (Bool × Bool)) ↦
        ksaMAForwardHandler WS bound p.1.1.1 p.1.2.2 p.2.1 p.2.2) := by
  let ECaller := encPair (encPair encUnary encBits) (encPair encBits encBits)
  let EReq := encPair (encPair (encPair encBool encBool) encBits) (encPair encBool encBool)
  let EIn := encPair ECaller EReq
  let ESt := encPair encBool encBool
  have hc := ComputableInPolyTime.fst ECaller EReq
  have hr := ComputableInPolyTime.snd ECaller EReq
  have hmsgCSP : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) ×
          (((Bool × Bool) × List Bool) × (Bool × Bool)) ↦
        encKeyReqMsg (keyReqMsgDecoder.decode p.2.1.2))
      EIn encBits :=
    computableInPolyTime_encKeyReqDecode.comp hr.fst'.snd'
  have hlimCSP : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) ×
          (((Bool × Bool) × List Bool) × (Bool × Bool)) ↦
        bound p.1.1.1 (encKeyReqMsg (keyReqMsgDecoder.decode p.2.1.2)).length)
      EIn encUnary :=
    hboundPoly.comp (hc.fst'.fst'.prod (ComputableInPolyTime.length_bits.comp hmsgCSP))
  have hsignCSP : IsOraclePPTOn (Operation := Unit) EIn encBits
      (fun p ↦ List.take (bound p.1.1.1 (encKeyReqMsg (keyReqMsgDecoder.decode p.2.1.2)).length)
        <$> ProbOracleComp.sample
          (WS.sign p.1.2.2 (encKeyReqMsg (keyReqMsgDecoder.decode p.2.1.2)))) := by
    have hs : IsOraclePPTOn (Operation := Unit) EIn encBits
        (fun p ↦ ProbOracleComp.sample
          (WS.sign p.1.2.2 (encKeyReqMsg (keyReqMsgDecoder.decode p.2.1.2)))) :=
      (WS.isPPTOn_sign_comp hc.snd'.snd' hmsgCSP).isOraclePPTOn
    have htake : ComputableInPolyTime
        (fun r : (((ℕ × List Bool) × (List Bool × List Bool)) ×
            (((Bool × Bool) × List Bool) × (Bool × Bool))) × List Bool ↦
          List.take (bound r.1.1.1.1
            (encKeyReqMsg (keyReqMsgDecoder.decode r.1.2.1.2)).length) r.2)
        (encPair EIn encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.snd EIn encBits)
        (hlimCSP.comp (ComputableInPolyTime.fst EIn encBits))
    exact hs.map_with htake
  have hmsgMA : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) ×
          (((Bool × Bool) × List Bool) × (Bool × Bool)) ↦
        encKeyMsg (keyMsgDecoder.decode p.2.1.2))
      EIn encBits :=
    computableInPolyTime_encKeyDecode.comp hr.fst'.snd'
  have hlimMA : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) ×
          (((Bool × Bool) × List Bool) × (Bool × Bool)) ↦
        bound p.1.1.1 (encKeyMsg (keyMsgDecoder.decode p.2.1.2)).length)
      EIn encUnary :=
    hboundPoly.comp (hc.fst'.fst'.prod (ComputableInPolyTime.length_bits.comp hmsgMA))
  have hqMA := IsOraclePPTOn.query_take (input := EIn) () hmsgMA hlimMA
  have hkeepSt : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × (List Bool × List Bool)) ×
          (((Bool × Bool) × List Bool) × (Bool × Bool))) × List Bool ↦ (r.2, r.1.2.2))
      (encPair EIn encBits) (encPair encBits ESt) :=
    (ComputableInPolyTime.snd EIn encBits).prod
      (hr.snd'.comp (ComputableInPolyTime.fst EIn encBits))
  have hsetCSP : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × (List Bool × List Bool)) ×
          (((Bool × Bool) × List Bool) × (Bool × Bool))) × List Bool ↦ (r.2, (r.1.2.2.1, true)))
      (encPair EIn encBits) (encPair encBits ESt) :=
    (ComputableInPolyTime.snd EIn encBits).prod
      ((hr.snd'.fst'.comp (ComputableInPolyTime.fst EIn encBits)).prod
        (ComputableInPolyTime.const true))
  have hsetMA : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × (List Bool × List Bool)) ×
          (((Bool × Bool) × List Bool) × (Bool × Bool))) × List Bool ↦ (r.2, (true, r.1.2.2.2)))
      (encPair EIn encBits) (encPair encBits ESt) :=
    (ComputableInPolyTime.snd EIn encBits).prod
      ((ComputableInPolyTime.const true).prod
        (hr.snd'.snd'.comp (ComputableInPolyTime.fst EIn encBits)))
  have hnilSt : IsOraclePPTOn (Operation := Unit) EIn (encPair encBits ESt)
      (fun p ↦ return ([], p.2.2)) :=
    ((ComputableInPolyTime.const ([] : List Bool)).prod hr.snd').isOraclePPTOn
  unfold ksaMAForwardHandler
  refine IsOraclePPTOn.cond hr.fst'.fst'.fst' ?_ ?_
  · refine IsOraclePPTOn.cond hr.fst'.fst'.snd' ?_ ?_
    · exact IsOraclePPTOn.cond hr.snd'.snd' hnilSt (by
        simpa [bind_pure_comp] using hsignCSP.map_with
          (f := fun p sig ↦ (sig, (p.2.2.1, true))) hsetCSP)
    · simpa [bind_pure_comp] using hsignCSP.map_with (f := fun p sig ↦ (sig, p.2.2)) hkeepSt
  · refine IsOraclePPTOn.cond hr.fst'.fst'.snd' ?_ ?_
    · exact IsOraclePPTOn.cond hr.snd'.fst' hnilSt (by
        simpa [bind_pure_comp] using hqMA.map_with
          (f := fun p sig ↦ (sig, (true, p.2.2.2))) hsetMA)
    · simpa [bind_pure_comp] using hqMA.map_with (f := fun p sig ↦ (sig, p.2.2)) hkeepSt

private theorem isOraclePPTOn_ksaCSPForwardHandler (WS : WordSignatureScheme)
    {bound : ℕ → ℕ → ℕ}
    (hboundPoly : ComputableInPolyTime (fun p : ℕ × ℕ ↦ bound p.1 p.2)
      (encPair encUnary encUnary) encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encPair (encPair (encPair encUnary encBits) (encPair encBits encBits))
        (encPair (encPair (encPair encBool encBool) encBits) (encPair encBool encBool)))
      (encPair encBits (encPair encBool encBool))
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) ×
          (((Bool × Bool) × List Bool) × (Bool × Bool)) ↦
        ksaCSPForwardHandler WS bound p.1.1.1 p.1.2.2 p.2.1 p.2.2) := by
  let ECaller := encPair (encPair encUnary encBits) (encPair encBits encBits)
  let EReq := encPair (encPair (encPair encBool encBool) encBits) (encPair encBool encBool)
  let EIn := encPair ECaller EReq
  let ESt := encPair encBool encBool
  have hc := ComputableInPolyTime.fst ECaller EReq
  have hr := ComputableInPolyTime.snd ECaller EReq
  have hmsgCSP : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) ×
          (((Bool × Bool) × List Bool) × (Bool × Bool)) ↦
        encKeyReqMsg (keyReqMsgDecoder.decode p.2.1.2))
      EIn encBits :=
    computableInPolyTime_encKeyReqDecode.comp hr.fst'.snd'
  have hlimCSP : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) ×
          (((Bool × Bool) × List Bool) × (Bool × Bool)) ↦
        bound p.1.1.1 (encKeyReqMsg (keyReqMsgDecoder.decode p.2.1.2)).length)
      EIn encUnary :=
    hboundPoly.comp (hc.fst'.fst'.prod (ComputableInPolyTime.length_bits.comp hmsgCSP))
  have hqCSP := IsOraclePPTOn.query_take (input := EIn) () hmsgCSP hlimCSP
  have hmsgMA : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) ×
          (((Bool × Bool) × List Bool) × (Bool × Bool)) ↦
        encKeyMsg (keyMsgDecoder.decode p.2.1.2))
      EIn encBits :=
    computableInPolyTime_encKeyDecode.comp hr.fst'.snd'
  have hlimMA : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) ×
          (((Bool × Bool) × List Bool) × (Bool × Bool)) ↦
        bound p.1.1.1 (encKeyMsg (keyMsgDecoder.decode p.2.1.2)).length)
      EIn encUnary :=
    hboundPoly.comp (hc.fst'.fst'.prod (ComputableInPolyTime.length_bits.comp hmsgMA))
  have hsignMA : IsOraclePPTOn (Operation := Unit) EIn encBits
      (fun p ↦ List.take (bound p.1.1.1 (encKeyMsg (keyMsgDecoder.decode p.2.1.2)).length)
        <$> ProbOracleComp.sample
          (WS.sign p.1.2.2 (encKeyMsg (keyMsgDecoder.decode p.2.1.2)))) := by
    have hs : IsOraclePPTOn (Operation := Unit) EIn encBits
        (fun p ↦ ProbOracleComp.sample
          (WS.sign p.1.2.2 (encKeyMsg (keyMsgDecoder.decode p.2.1.2)))) :=
      (WS.isPPTOn_sign_comp hc.snd'.snd' hmsgMA).isOraclePPTOn
    have htake : ComputableInPolyTime
        (fun r : (((ℕ × List Bool) × (List Bool × List Bool)) ×
            (((Bool × Bool) × List Bool) × (Bool × Bool))) × List Bool ↦
          List.take (bound r.1.1.1.1
            (encKeyMsg (keyMsgDecoder.decode r.1.2.1.2)).length) r.2)
        (encPair EIn encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.snd EIn encBits)
        (hlimMA.comp (ComputableInPolyTime.fst EIn encBits))
    exact hs.map_with htake
  have hkeepSt : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × (List Bool × List Bool)) ×
          (((Bool × Bool) × List Bool) × (Bool × Bool))) × List Bool ↦ (r.2, r.1.2.2))
      (encPair EIn encBits) (encPair encBits ESt) :=
    (ComputableInPolyTime.snd EIn encBits).prod
      (hr.snd'.comp (ComputableInPolyTime.fst EIn encBits))
  have hsetCSP : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × (List Bool × List Bool)) ×
          (((Bool × Bool) × List Bool) × (Bool × Bool))) × List Bool ↦ (r.2, (r.1.2.2.1, true)))
      (encPair EIn encBits) (encPair encBits ESt) :=
    (ComputableInPolyTime.snd EIn encBits).prod
      ((hr.snd'.fst'.comp (ComputableInPolyTime.fst EIn encBits)).prod
        (ComputableInPolyTime.const true))
  have hsetMA : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × (List Bool × List Bool)) ×
          (((Bool × Bool) × List Bool) × (Bool × Bool))) × List Bool ↦ (r.2, (true, r.1.2.2.2)))
      (encPair EIn encBits) (encPair encBits ESt) :=
    (ComputableInPolyTime.snd EIn encBits).prod
      ((ComputableInPolyTime.const true).prod
        (hr.snd'.snd'.comp (ComputableInPolyTime.fst EIn encBits)))
  have hnilSt : IsOraclePPTOn (Operation := Unit) EIn (encPair encBits ESt)
      (fun p ↦ return ([], p.2.2)) :=
    ((ComputableInPolyTime.const ([] : List Bool)).prod hr.snd').isOraclePPTOn
  unfold ksaCSPForwardHandler
  refine IsOraclePPTOn.cond hr.fst'.fst'.fst' ?_ ?_
  · refine IsOraclePPTOn.cond hr.fst'.fst'.snd' ?_ ?_
    · exact IsOraclePPTOn.cond hr.snd'.snd' hnilSt (by
        simpa [bind_pure_comp] using hqCSP.map_with
          (f := fun p sig ↦ (sig, (p.2.2.1, true))) hsetCSP)
    · simpa [bind_pure_comp] using hqCSP.map_with (f := fun p sig ↦ (sig, p.2.2)) hkeepSt
  · refine IsOraclePPTOn.cond hr.fst'.fst'.snd' ?_ ?_
    · exact IsOraclePPTOn.cond hr.snd'.fst' hnilSt (by
        simpa [bind_pure_comp] using hsignMA.map_with
          (f := fun p sig ↦ (sig, (true, p.2.2.2))) hsetMA)
    · simpa [bind_pure_comp] using hsignMA.map_with (f := fun p sig ↦ (sig, p.2.2)) hkeepSt

/-- `ksaToMAForger` preserves uniform strict oracle-PPT admissibility. -/
theorem isOraclePPT_ksaToMAForger (WS : WordSignatureScheme) {bound : ℕ → ℕ → ℕ}
    (hboundPoly : ComputableInPolyTime (fun p : ℕ × ℕ ↦ bound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    {adv : KSAAdversary} (hadv : IsKSAAdversaryPPT adv) :
    IsOraclePPT (encPair encBits encBits) (ksaToMAForger WS bound adv) := by
  change IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) (encPair encBits encBits)
    (fun p : ℕ × List Bool ↦ ksaToMAForger WS bound adv p.1 p.2)
  have hkg : IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) (encPair encBits encBits)
      (fun p : ℕ × List Bool ↦ ProbOracleComp.sample (WS.keyGen p.1)) :=
    (WS.isPPTOn_keyGen_comp (ComputableInPolyTime.fst encUnary encBits)).isOraclePPTOn
  let ECaller := encPair (encPair encUnary encBits) (encPair encBits encBits)
  let ESt := encPair encBool encBool
  have hcfst := ComputableInPolyTime.fst (encPair encUnary encBits) (encPair encBits encBits)
  have hcsnd := ComputableInPolyTime.snd (encPair encUnary encBits) (encPair encBits encBits)
  have hprep : ComputableInPolyTime
      (fun c : (ℕ × List Bool) × (List Bool × List Bool) ↦
        (c.1.1, encPair encBits encBits (c.1.2, c.2.1)))
      ECaller (encPair encUnary encBits) :=
    hcfst.fst'.prod (hcfst.snd'.prod hcsnd.fst').encoding_comp
  have hres : ComputableInPolyTime
      (fun pair : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool ↦
        bound pair.1.1.1 (encKeyMsg (keyMsgDecoder.decode pair.2)).length +
          bound pair.1.1.1 (encKeyReqMsg (keyReqMsgDecoder.decode pair.2)).length)
      (encPair ECaller encBits) encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((hboundPoly.comp (((ComputableInPolyTime.fst ECaller encBits).fst'.fst').prod
        (ComputableInPolyTime.length_bits.comp
          (computableInPolyTime_encKeyDecode.comp
            (ComputableInPolyTime.snd ECaller encBits))))).prod
      (hboundPoly.comp (((ComputableInPolyTime.fst ECaller encBits).fst'.fst').prod
        (ComputableInPolyTime.length_bits.comp
          (computableInPolyTime_encKeyReqDecode.comp
            (ComputableInPolyTime.snd ECaller encBits))))))
  have hrun := hadv.run_interpret_preprocess_open
    (input := ECaller) (operationEncoding := encPair encBool encBool) (stateEncoding := ESt)
    (prepare := fun c ↦ (c.1.1, encPair encBits encBits (c.1.2, c.2.1)))
    (initial := fun _ ↦ (false, false))
    (handler := fun c req st ↦ ksaMAForwardHandler WS bound c.1.1 c.2.2 req st)
    (resources := fun c req ↦
      bound c.1.1 (encKeyMsg (keyMsgDecoder.decode req)).length +
        bound c.1.1 (encKeyReqMsg (keyReqMsgDecoder.decode req)).length)
    hprep (isOraclePPTOn_ksaMAForwardHandler WS hboundPoly)
    (ComputableInPolyTime.const (false, false)) (fun _ _ ↦ True) (fun _ ↦ trivial) hres
    (fun c req st _ result hresult ↦ by
      dsimp only [ksaMAForwardHandler] at hresult
      split_ifs at hresult
      · obtain rfl : result = ([], st) := by simpa using hresult
        exact ⟨trivial, Nat.zero_le _, Nat.le_add_right _ _⟩
      · rw [bind_pure_comp] at hresult
        obtain ⟨sig, hsig, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
        obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
        exact ⟨trivial, (List.length_take_le _ _).trans (Nat.le_add_left _ _),
          by rw [length_encPair_bool _ st]; exact Nat.le_add_right _ _⟩
      · rw [bind_pure_comp] at hresult
        obtain ⟨sig, hsig, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
        obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
        exact ⟨trivial, (List.length_take_le _ _).trans (Nat.le_add_left _ _),
          Nat.le_add_right _ _⟩
      · obtain rfl : result = ([], st) := by simpa using hresult
        exact ⟨trivial, Nat.zero_le _, Nat.le_add_right _ _⟩
      · rw [bind_pure_comp] at hresult
        obtain ⟨sig, hsig, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
        obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
        exact ⟨trivial, (List.length_take_le _ _).trans (Nat.le_add_right _ _),
          by rw [length_encPair_bool _ st]; exact Nat.le_add_right _ _⟩
      · rw [bind_pure_comp] at hresult
        obtain ⟨sig, hsig, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
        obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
        exact ⟨trivial, (List.length_take_le _ _).trans (Nat.le_add_right _ _),
          Nat.le_add_right _ _⟩)
  let EOut := encPair encKSAOutput ESt
  have hpost : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × (List Bool × List Bool)) × (KSAOutput × (Bool × Bool)) ↦
        (encKeyMsg r.2.1.1.1, r.2.1.1.2))
      (encPair ECaller EOut) (encPair encBits encBits) :=
    ((ComputableInPolyTime.snd ECaller EOut).fst'.fst'.fst'.encoding_comp).prod
      (ComputableInPolyTime.snd ECaller EOut).fst'.fst'.snd'
  unfold ksaToMAForger
  exact hkg.bind_with (hrun.bind_with (hpost.isOraclePPTOn (Operation := Unit)))

/-- `ksaToCSPForger` preserves uniform strict oracle-PPT admissibility. -/
theorem isOraclePPT_ksaToCSPForger (WS : WordSignatureScheme) {bound : ℕ → ℕ → ℕ}
    (hboundPoly : ComputableInPolyTime (fun p : ℕ × ℕ ↦ bound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    {adv : KSAAdversary} (hadv : IsKSAAdversaryPPT adv) :
    IsOraclePPT (encPair encBits encBits) (ksaToCSPForger WS bound adv) := by
  change IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) (encPair encBits encBits)
    (fun p : ℕ × List Bool ↦ ksaToCSPForger WS bound adv p.1 p.2)
  have hkg : IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) (encPair encBits encBits)
      (fun p : ℕ × List Bool ↦ ProbOracleComp.sample (WS.keyGen p.1)) :=
    (WS.isPPTOn_keyGen_comp (ComputableInPolyTime.fst encUnary encBits)).isOraclePPTOn
  let ECaller := encPair (encPair encUnary encBits) (encPair encBits encBits)
  let ESt := encPair encBool encBool
  have hcfst := ComputableInPolyTime.fst (encPair encUnary encBits) (encPair encBits encBits)
  have hcsnd := ComputableInPolyTime.snd (encPair encUnary encBits) (encPair encBits encBits)
  have hprep : ComputableInPolyTime
      (fun c : (ℕ × List Bool) × (List Bool × List Bool) ↦
        (c.1.1, encPair encBits encBits (c.2.1, c.1.2)))
      ECaller (encPair encUnary encBits) :=
    hcfst.fst'.prod (hcsnd.fst'.prod hcfst.snd').encoding_comp
  have hres : ComputableInPolyTime
      (fun pair : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool ↦
        bound pair.1.1.1 (encKeyMsg (keyMsgDecoder.decode pair.2)).length +
          bound pair.1.1.1 (encKeyReqMsg (keyReqMsgDecoder.decode pair.2)).length)
      (encPair ECaller encBits) encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((hboundPoly.comp (((ComputableInPolyTime.fst ECaller encBits).fst'.fst').prod
        (ComputableInPolyTime.length_bits.comp
          (computableInPolyTime_encKeyDecode.comp
            (ComputableInPolyTime.snd ECaller encBits))))).prod
      (hboundPoly.comp (((ComputableInPolyTime.fst ECaller encBits).fst'.fst').prod
        (ComputableInPolyTime.length_bits.comp
          (computableInPolyTime_encKeyReqDecode.comp
            (ComputableInPolyTime.snd ECaller encBits))))))
  have hrun := hadv.run_interpret_preprocess_open
    (input := ECaller) (operationEncoding := encPair encBool encBool) (stateEncoding := ESt)
    (prepare := fun c ↦ (c.1.1, encPair encBits encBits (c.2.1, c.1.2)))
    (initial := fun _ ↦ (false, false))
    (handler := fun c req st ↦ ksaCSPForwardHandler WS bound c.1.1 c.2.2 req st)
    (resources := fun c req ↦
      bound c.1.1 (encKeyMsg (keyMsgDecoder.decode req)).length +
        bound c.1.1 (encKeyReqMsg (keyReqMsgDecoder.decode req)).length)
    hprep (isOraclePPTOn_ksaCSPForwardHandler WS hboundPoly)
    (ComputableInPolyTime.const (false, false)) (fun _ _ ↦ True) (fun _ ↦ trivial) hres
    (fun c req st _ result hresult ↦ by
      dsimp only [ksaCSPForwardHandler] at hresult
      split_ifs at hresult
      · obtain rfl : result = ([], st) := by simpa using hresult
        exact ⟨trivial, Nat.zero_le _, Nat.le_add_right _ _⟩
      · rw [bind_pure_comp] at hresult
        obtain ⟨sig, hsig, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
        obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
        exact ⟨trivial, (List.length_take_le _ _).trans (Nat.le_add_left _ _),
          by rw [length_encPair_bool _ st]; exact Nat.le_add_right _ _⟩
      · rw [bind_pure_comp] at hresult
        obtain ⟨sig, hsig, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
        obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
        exact ⟨trivial, (List.length_take_le _ _).trans (Nat.le_add_left _ _),
          Nat.le_add_right _ _⟩
      · obtain rfl : result = ([], st) := by simpa using hresult
        exact ⟨trivial, Nat.zero_le _, Nat.le_add_right _ _⟩
      · rw [bind_pure_comp] at hresult
        obtain ⟨sig, hsig, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
        obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
        exact ⟨trivial, (List.length_take_le _ _).trans (Nat.le_add_right _ _),
          by rw [length_encPair_bool _ st]; exact Nat.le_add_right _ _⟩
      · rw [bind_pure_comp] at hresult
        obtain ⟨sig, hsig, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
        obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
        exact ⟨trivial, (List.length_take_le _ _).trans (Nat.le_add_right _ _),
          Nat.le_add_right _ _⟩)
  let EOut := encPair encKSAOutput ESt
  have hpost : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × (List Bool × List Bool)) × (KSAOutput × (Bool × Bool)) ↦
        (encKeyReqMsg r.2.1.2.1, r.2.1.2.2))
      (encPair ECaller EOut) (encPair encBits encBits) :=
    ((ComputableInPolyTime.snd ECaller EOut).fst'.snd'.fst'.encoding_comp).prod
      (ComputableInPolyTime.snd ECaller EOut).fst'.snd'.snd'
  unfold ksaToCSPForger
  exact hkg.bind_with (hrun.bind_with (hpost.isOraclePPTOn (Operation := Unit)))

private theorem eval_run_ksaMAForwardHandler (WS : WordSignatureScheme)
    {bound : ℕ → ℕ → ℕ} {n : ℕ} {skMA skCSP : List Bool}
    (hboundMA : ∀ msg sig, sig ∈ (ProbComp.eval (WS.sign skMA msg)).support →
      sig.length ≤ bound n msg.length)
    (hboundCSP : ∀ msg sig, sig ∈ (ProbComp.eval (WS.sign skCSP msg)).support →
      sig.length ≤ bound n msg.length)
    {α : Type} (program : WordOracleComp (Bool × Bool) α) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifOracle j))
        (fun q state ↦ ProbComp.eval (WS.signingOracle skMA q state)))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun j ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
          (ksaMAForwardHandler WS bound n skCSP))
        program).run (false, false))).run [] =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifFin j))
          (ksaOracle WS skMA skCSP))
        program).run ([], []))).map
          (fun r ↦ ((r.1, (r.2.1.any Prod.fst, r.2.2.any Prod.fst)),
            r.2.1.map (fun p ↦ encKeyMsg p.2))) := by
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.run_interpret_run_interpret]
  have hsim := ProbOracleComp.run_interpret_map_state
    (oracle := fun (q : (Bool × Bool) × List Bool) (logs : KSALogs) ↦
      ProbComp.eval (ksaOracle WS skMA skCSP q logs))
    (oracle' := fun (q : (Bool × Bool) × List Bool) (state : (Bool × Bool) × List (List Bool)) ↦
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifOracle j))
          (fun q state ↦ ProbComp.eval (WS.signingOracle skMA q state)))
        ((ksaMAForwardHandler WS bound n skCSP q).run state.1)).run state.2).map
          (fun result ↦ (result.1.1, result.1.2, result.2)))
    (represent := fun logs : KSALogs ↦
      ((logs.1.any Prod.fst, logs.2.any Prod.fst), logs.1.map (fun p ↦ encKeyMsg p.2)))
    (step := by
      rintro ⟨⟨isCSP, isCurr⟩, req⟩ ⟨maLog, cspLog⟩
      change PMF.map
          (fun x ↦ (x.1, (x.2.1.any Prod.fst, x.2.2.any Prod.fst),
            x.2.1.map (fun p ↦ encKeyMsg p.2)))
          (ProbComp.eval (ksaOracle WS skMA skCSP ((isCSP, isCurr), req) (maLog, cspLog))) =
        PMF.map (fun result ↦ (result.1.1, result.1.2, result.2))
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifOracle j))
              (fun q state ↦ ProbComp.eval (WS.signingOracle skMA q state)))
            (ksaMAForwardHandler WS bound n skCSP ((isCSP, isCurr), req)
              (maLog.any Prod.fst, cspLog.any Prod.fst))).run
              (maLog.map (fun p ↦ encKeyMsg p.2)))
      cases isCSP <;> cases isCurr
      · simp only [ksaOracle, ksaMAForwardHandler, Bool.false_eq_true, ↓reduceIte,
          OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
          OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
        simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
          SignatureScheme.signingOracleOn, ↓reduceIte, List.any_cons, Bool.false_or, List.map_cons,
          pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun sig hsig ↦ ?_
        rw [List.take_of_length_le (hboundMA _ sig hsig)]
      · cases hcurr : maLog.any Prod.fst
        · simp only [ksaOracle, ksaMAForwardHandler, hcurr, Bool.false_eq_true, ↓reduceIte,
            OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
            OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
          simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
            SignatureScheme.signingOracleOn, ↓reduceIte, List.any_cons, Bool.true_or, List.map_cons,
            pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun sig hsig ↦ ?_
          rw [List.take_of_length_le (hboundMA _ sig hsig)]
        · simp only [ksaOracle, ksaMAForwardHandler, hcurr, Bool.false_eq_true, ↓reduceIte,
            OracleComp.interpret_pure, StateT.run_pure]
          simp only [hcurr, pmf_norm]
      · simp only [ksaOracle, ksaMAForwardHandler, Bool.false_eq_true, ↓reduceIte,
          OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.run_interpret_sample,
          OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
        simp only [List.any_cons, Bool.false_or, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun sig hsig ↦ ?_
        rw [List.take_of_length_le (hboundCSP _ sig hsig)]
      · cases hcurr : cspLog.any Prod.fst
        · simp only [ksaOracle, ksaMAForwardHandler, hcurr, Bool.false_eq_true, ↓reduceIte,
            OracleComp.interpret_bind, OracleComp.interpret_map,
            ProbOracleComp.run_interpret_sample, OracleComp.interpret_pure, StateT.run_bind,
            StateT.run_map, StateT.run_pure]
          simp only [List.any_cons, Bool.true_or, pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun sig hsig ↦ ?_
          rw [List.take_of_length_le (hboundCSP _ sig hsig)]
        · simp only [ksaOracle, ksaMAForwardHandler, hcurr, ↓reduceIte,
            OracleComp.interpret_pure, StateT.run_pure]
          simp only [hcurr, pmf_norm])
    program ([], [])
  rw [show ((([] : List (Bool × (ℕ × List Bool))).any Prod.fst,
      ([] : List (Bool × (ℕ × (List Bool × List Bool)))).any Prod.fst),
      ([] : List (Bool × (ℕ × List Bool))).map (fun p ↦ encKeyMsg p.2)) =
    ((false, false), []) from rfl] at hsim
  rw [← hsim, PMF.map_comp]
  rfl

private theorem eval_run_ksaCSPForwardHandler (WS : WordSignatureScheme)
    {bound : ℕ → ℕ → ℕ} {n : ℕ} {skMA skCSP : List Bool}
    (hboundMA : ∀ msg sig, sig ∈ (ProbComp.eval (WS.sign skMA msg)).support →
      sig.length ≤ bound n msg.length)
    (hboundCSP : ∀ msg sig, sig ∈ (ProbComp.eval (WS.sign skCSP msg)).support →
      sig.length ≤ bound n msg.length)
    {α : Type} (program : WordOracleComp (Bool × Bool) α) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifOracle j))
        (fun q state ↦ ProbComp.eval (WS.signingOracle skCSP q state)))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun j ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
          (ksaCSPForwardHandler WS bound n skMA))
        program).run (false, false))).run [] =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifFin j))
          (ksaOracle WS skMA skCSP))
        program).run ([], []))).map
          (fun r ↦ ((r.1, (r.2.1.any Prod.fst, r.2.2.any Prod.fst)),
            r.2.2.map (fun p ↦ encKeyReqMsg p.2))) := by
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.run_interpret_run_interpret]
  have hsim := ProbOracleComp.run_interpret_map_state
    (oracle := fun (q : (Bool × Bool) × List Bool) (logs : KSALogs) ↦
      ProbComp.eval (ksaOracle WS skMA skCSP q logs))
    (oracle' := fun (q : (Bool × Bool) × List Bool) (state : (Bool × Bool) × List (List Bool)) ↦
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifOracle j))
          (fun q state ↦ ProbComp.eval (WS.signingOracle skCSP q state)))
        ((ksaCSPForwardHandler WS bound n skMA q).run state.1)).run state.2).map
          (fun result ↦ (result.1.1, result.1.2, result.2)))
    (represent := fun logs : KSALogs ↦
      ((logs.1.any Prod.fst, logs.2.any Prod.fst), logs.2.map (fun p ↦ encKeyReqMsg p.2)))
    (step := by
      rintro ⟨⟨isCSP, isCurr⟩, req⟩ ⟨maLog, cspLog⟩
      change PMF.map
          (fun x ↦ (x.1, (x.2.1.any Prod.fst, x.2.2.any Prod.fst),
            x.2.2.map (fun p ↦ encKeyReqMsg p.2)))
          (ProbComp.eval (ksaOracle WS skMA skCSP ((isCSP, isCurr), req) (maLog, cspLog))) =
        PMF.map (fun result ↦ (result.1.1, result.1.2, result.2))
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifOracle j))
              (fun q state ↦ ProbComp.eval (WS.signingOracle skCSP q state)))
            (ksaCSPForwardHandler WS bound n skMA ((isCSP, isCurr), req)
              (maLog.any Prod.fst, cspLog.any Prod.fst))).run
              (cspLog.map (fun p ↦ encKeyReqMsg p.2)))
      cases isCSP <;> cases isCurr
      · simp only [ksaOracle, ksaCSPForwardHandler, Bool.false_eq_true, ↓reduceIte,
          OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.run_interpret_sample,
          OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
        simp only [List.any_cons, Bool.false_or, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun sig hsig ↦ ?_
        rw [List.take_of_length_le (hboundMA _ sig hsig)]
      · cases hcurr : maLog.any Prod.fst
        · simp only [ksaOracle, ksaCSPForwardHandler, hcurr, Bool.false_eq_true, ↓reduceIte,
            OracleComp.interpret_bind, OracleComp.interpret_map,
            ProbOracleComp.run_interpret_sample, OracleComp.interpret_pure, StateT.run_bind,
            StateT.run_map, StateT.run_pure]
          simp only [List.any_cons, Bool.true_or, pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun sig hsig ↦ ?_
          rw [List.take_of_length_le (hboundMA _ sig hsig)]
        · simp only [ksaOracle, ksaCSPForwardHandler, hcurr, Bool.false_eq_true, ↓reduceIte,
            OracleComp.interpret_pure, StateT.run_pure]
          simp only [hcurr, pmf_norm]
      · simp only [ksaOracle, ksaCSPForwardHandler, Bool.false_eq_true, ↓reduceIte,
          OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
          OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
        simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
          SignatureScheme.signingOracleOn, ↓reduceIte, List.any_cons, Bool.false_or, List.map_cons,
          pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun sig hsig ↦ ?_
        rw [List.take_of_length_le (hboundCSP _ sig hsig)]
      · cases hcurr : cspLog.any Prod.fst
        · simp only [ksaOracle, ksaCSPForwardHandler, hcurr, Bool.false_eq_true, ↓reduceIte,
            OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
            OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
          simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
            SignatureScheme.signingOracleOn, ↓reduceIte, List.any_cons, Bool.true_or, List.map_cons,
            pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun sig hsig ↦ ?_
          rw [List.take_of_length_le (hboundCSP _ sig hsig)]
        · simp only [ksaOracle, ksaCSPForwardHandler, hcurr, ↓reduceIte,
            OracleComp.interpret_pure, StateT.run_pure]
          simp only [hcurr, pmf_norm])
    program ([], [])
  rw [show ((([] : List (Bool × (ℕ × List Bool))).any Prod.fst,
      ([] : List (Bool × (ℕ × (List Bool × List Bool)))).any Prod.fst),
      ([] : List (Bool × (ℕ × (List Bool × List Bool)))).map (fun p ↦ encKeyReqMsg p.2)) =
    ((false, false), []) from rfl] at hsim
  rw [← hsim, PMF.map_comp]
  rfl

/-- Two-channel union bound for Proposition 2 (`main.tex:588-607`): any `KSAAdversary` succeeds
against `WS` at most as often as `ksaToMAForger` plus `ksaToCSPForger` win `WS.eufCmaGame`. -/
theorem succProbability_ksaGame_le_add (WS : WordSignatureScheme)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ∀ n, ∀ keys ∈ (ProbComp.eval (WS.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (WS.sign keys.2 msg)).support → sig.length ≤ bound n msg.length)
    (adv : KSAAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval (ksaGame WS adv n)) ≤
      Game.succProbability (ProbComp.eval (WS.eufCmaGame (ksaToMAForger WS bound adv) n)) +
        Game.succProbability (ProbComp.eval (WS.eufCmaGame (ksaToCSPForger WS bound adv) n)) := by
  let runDist (maKeys cspKeys : List Bool × List Bool) :=
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifFin j))
        (ksaOracle WS maKeys.2 cspKeys.2))
      (adv n (encPair encBits encBits (maKeys.1, cspKeys.1)))).run ([], []))
  have hma : ProbComp.eval (WS.eufCmaGame (ksaToMAForger WS bound adv) n) =
      (ProbComp.eval (WS.keyGen n)).bind fun maKeys ↦
        (ProbComp.eval (WS.keyGen n)).bind fun cspKeys ↦
          (runDist maKeys cspKeys).bind fun out ↦
            PMF.pure (!(out.2.1.map (fun p ↦ encKeyMsg p.2)).contains (encKeyMsg out.1.1.1) &&
              WS.verify maKeys.1 (encKeyMsg out.1.1.1) out.1.1.2) := by
    simp only [WordSignatureScheme.eufCmaGame, ksaToMAForger,
      ProbOracleComp.eval_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
      ProbOracleComp.run_interpret_sample, OracleComp.interpret_pure, StateT.run_pure, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun maKeys hMA ↦ ?_
    refine PMF.bind_congr_on_support _ _ _ fun cspKeys hCSP ↦ ?_
    rw [eval_run_ksaMAForwardHandler WS (hbound n maKeys hMA) (hbound n cspKeys hCSP)]
    simp only [pmf_norm]
    rfl
  have hcsp : ProbComp.eval (WS.eufCmaGame (ksaToCSPForger WS bound adv) n) =
      (ProbComp.eval (WS.keyGen n)).bind fun maKeys ↦
        (ProbComp.eval (WS.keyGen n)).bind fun cspKeys ↦
          (runDist maKeys cspKeys).bind fun out ↦
            PMF.pure (!(out.2.2.map (fun p ↦ encKeyReqMsg p.2)).contains (encKeyReqMsg out.1.2.1) &&
              WS.verify cspKeys.1 (encKeyReqMsg out.1.2.1) out.1.2.2) := by
    simp only [WordSignatureScheme.eufCmaGame, ksaToCSPForger,
      ProbOracleComp.eval_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
      ProbOracleComp.run_interpret_sample, OracleComp.interpret_pure, StateT.run_pure, pmf_norm]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun maKeys hMA ↦ ?_
    refine PMF.bind_congr_on_support _ _ _ fun cspKeys hCSP ↦ ?_
    rw [eval_run_ksaCSPForwardHandler WS (hbound n maKeys hMA) (hbound n cspKeys hCSP)]
    simp only [pmf_norm]
    rfl
  have hgame : ProbComp.eval (ksaGame WS adv n) =
      (ProbComp.eval (WS.keyGen n)).bind fun maKeys ↦
        (ProbComp.eval (WS.keyGen n)).bind fun cspKeys ↦
          (runDist maKeys cspKeys).bind fun out ↦
            PMF.pure (ksaAccepts WS maKeys.1 cspKeys.1 out.2 out.1) := by
    simp only [ksaGame, pmf_norm]
    rfl
  have hkey : ProbComp.eval (ksaGame WS adv n) true ≤
      ProbComp.eval (WS.eufCmaGame (ksaToMAForger WS bound adv) n) true +
        ProbComp.eval (WS.eufCmaGame (ksaToCSPForger WS bound adv) n) true := by
    rw [hgame, hma, hcsp]
    refine PMF.bind_apply_le_add_on_support _ true fun maKeys _ ↦ ?_
    refine PMF.bind_apply_le_add_on_support _ true fun cspKeys _ ↦ ?_
    refine PMF.bind_apply_le_add_on_support _ true fun ⟨out, logs⟩ _ ↦ ?_
    dsimp only
    cases hwin : ksaAccepts WS maKeys.1 cspKeys.1 logs out
    · simp
    · unfold ksaAccepts at hwin
      rcases Bool.or_eq_true_iff.mp hwin with hwinMA | hwinCSP
      · unfold ksaMAAccepts at hwinMA
        obtain ⟨h1, hver⟩ := Bool.and_eq_true_iff.mp hwinMA
        obtain ⟨_, hall⟩ := Bool.and_eq_true_iff.mp h1
        have hfresh := not_contains_enc_of_fresh_and_subst encKeyMsg logs.1 out.1.1 hall
        rw [hfresh, Bool.not_false, hver]
        exact le_add_right le_rfl
      · unfold ksaCSPAccepts at hwinCSP
        obtain ⟨h1, hver⟩ := Bool.and_eq_true_iff.mp hwinCSP
        obtain ⟨_, hall⟩ := Bool.and_eq_true_iff.mp h1
        have hfresh := not_contains_enc_of_fresh_and_subst encKeyReqMsg logs.2 out.2.1 hall
        rw [hfresh, Bool.not_false, hver]
        exact le_add_left le_rfl
  unfold Game.succProbability
  refine (ENNReal.toNNReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hkey).trans_eq ?_
  rw [ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]

/-- **Proposition 2 (Key Substitution Attack Soundness,
`main.tex:588-607`)** for any EUF-CMA word signature scheme `WS`: no uniform strict oracle-PPT
adversary observing the `A`/`CSP`/`MA` channels can succeed in a Key Substitution Attack with
non-negligible probability. -/
theorem proposition_KSA_wordSig {WS : WordSignatureScheme} (hWS : WS.EUFCMA)
    (adv : KSAAdversary) (hadv : IsKSAAdversaryPPT adv) :
    Negligible (fun n ↦ Game.succProbability (ProbComp.eval (ksaGame WS adv n))) := by
  obtain ⟨bound, hboundPoly, hbound⟩ := WS.toSignatureScheme.exists_sign_length_bound
  have hma := hWS.negligible (ksaToMAForger WS bound adv)
    (isOraclePPT_ksaToMAForger WS hboundPoly hadv)
  have hcsp := hWS.negligible (ksaToCSPForger WS bound adv)
    (isOraclePPT_ksaToCSPForger WS hboundPoly hadv)
  exact negligible_of_le (hma.add_fun hcsp) (succProbability_ksaGame_le_add WS hbound adv)

attribute [nolint defsWithUnderscore]
  KSAOutput encKSAOutput KSAAdversary IsKSAAdversaryPPT KSALogs
  ksaOracle ksaMAAccepts ksaCSPAccepts ksaAccepts ksaGame
  ksaMAForwardHandler ksaCSPForwardHandler ksaToMAForger ksaToCSPForger

end Papers.arxiv_2205_03083
