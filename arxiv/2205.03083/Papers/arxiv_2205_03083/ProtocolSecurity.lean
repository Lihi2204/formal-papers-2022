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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.Encryption.CCA
public import CslibFrontier.Crypto.Computational.HashAndSign
public import CslibFrontier.Crypto.Computational.Signature
public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# PSFE Cryptographic Setup and Result Substitution Attack Soundness (Proposition 1)

This module formalizes Section 6 (`PSFE.Gen`, authenticated message encodings), Section 7.1
(Attack 1: Result Substitution Attack), and Section 7.2 Proposition 1
(`main.tex:568-586`) of *Heal the Privacy: Functional Encryption
and Privacy-Preserving Analytics* (`arXiv:2205.03083`, `main.tex`).
Proposition 2 (Key Substitution Attack Soundness) is formalized in
`Papers.arxiv_2205_03083.KeySubstitution` and `Papers.arxiv_2205_03083.KeySubstitutionPKE`.

All security proofs are full uniform strict oracle-PPT computational reductions built on
`CslibFrontier.Crypto.Computational.{Signature,WordSignature,HashAndSign,CollisionResistant}`
and `CslibFrontier.Crypto.Computational.Encryption.CCA`.

## Main definitions

* `Papers.arxiv_2205_03083.encResultMsg`, `encKeyMsg`, `encKeyReqMsg`: injective
  polynomial-time encodings (with total decoders) of the authenticated `PSFE.Read` messages
  `m₇ = (t, R)` (CSP → A), `m₉ = (t, sk_f')` (MA → A), and `m₈ = (t, L_index, f)` (CSP → MA).
* `Papers.arxiv_2205_03083.PSFECryptoSuite`, `PSFEEntityKeys`, `psfeGen`: cryptographic
  primitives and four-entity key generation of Section 6 (`main.tex:433-442`).
* `Papers.arxiv_2205_03083.RSAAdversary`, `rsaOracle`, `rsaAccepts`, `rsaGame`: Attack 1
  (Result Substitution Attack, `main.tex:555-557`).

## Main results

* `Papers.arxiv_2205_03083.not_contains_enc_of_fresh_and_subst`: shared freshness and
  substitution lemma turning accepted tampered messages into unqueried EUF-CMA forgeries.
* `Papers.arxiv_2205_03083.rsa_replay_rejected`, `rsa_honest_accepts`: deterministic replay
  rejection via timestamp freshness and honest acceptance for `m₇`.
* `Papers.arxiv_2205_03083.proposition_RSA_wordSig`, `proposition_RSA`: Proposition 1
  (Result Substitution Attack Soundness, `main.tex:568-586`),
  reducing any PPT Result Substitution Attack to EUF-CMA forgery against the CSP signature
  scheme (instantiated via `HashAndSign.scheme` from `S.EUFCMA` and `CollisionResistant H`).
* `Papers.arxiv_2205_03083.rsa_succeeds_of_hash_collision`: sharpness witness showing a
  key-independent hash collision breaks Result Substitution Attack soundness with probability `1`.
-/

public section

namespace Papers.arxiv_2205_03083

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Authenticated Message Encodings and `PSFE.Gen` (`main.tex:433-542`) -/

/-- Framing encoding of a CSP → Analyst result message `(t, R)` (`m₇`, `main.tex:503, 526`). -/
abbrev encResultMsg : ℕ × List Bool ↪ List Bool :=
  encPair encNat encBits

/-- Total polynomial-time decoder for `encResultMsg`. -/
def resultMsgDecoder : Decoder encResultMsg :=
  Decoder.nat.pair Decoder.bits

/-- Framing encoding of an MA → Analyst noisy-key message `(t, sk_f')` (`m₉`, `main.tex:503`). -/
abbrev encKeyMsg : ℕ × List Bool ↪ List Bool :=
  encPair encNat encBits

/-- Total polynomial-time decoder for `encKeyMsg`. -/
def keyMsgDecoder : Decoder encKeyMsg :=
  Decoder.nat.pair Decoder.bits

/-- Framing encoding of a CSP → MA functional-key request `(t, (L_index, f))`
(`m₈`, `main.tex:503, 540`). -/
abbrev encKeyReqMsg : ℕ × (List Bool × List Bool) ↪ List Bool :=
  encPair encNat (encPair encBits encBits)

/-- Total polynomial-time decoder for `encKeyReqMsg`. -/
def keyReqMsgDecoder : Decoder encKeyReqMsg :=
  Decoder.nat.pair (Decoder.bits.pair Decoder.bits)

/-- Cryptographic primitives assumed by `PSFE` in Section 6 (`main.tex:433`):
an IND-CCA2 public-key encryption scheme (with uniform PPT key generation/encryption and
polynomial-time decryption), an EUF-CMA signature scheme `sig`, and a polynomial-time
length-preserving collision-resistant hash family `hash`. -/
structure PSFECryptoSuite where
  /-- IND-CCA2 public-key encryption key generator. -/
  pkeKeyGen : ℕ → ProbComp (List Bool × List Bool)
  /-- IND-CCA2 public-key encryption algorithm. -/
  pkeEncrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)
  /-- IND-CCA2 public-key decryption algorithm. -/
  pkeDecrypt : ℕ → List Bool → List Bool → Option (List Bool)
  /-- Key generation of the PKE scheme is uniformly strict PPT. -/
  pkeKeyGen_ppt : IsPPTOn encUnary (encPair encBits encBits) pkeKeyGen
  /-- Encryption of the PKE scheme is uniformly strict PPT. -/
  pkeEncrypt_ppt : IsPPTOn (encKeyedInput encBits) encBits
    (fun p : ℕ × List Bool × List Bool ↦ pkeEncrypt p.1 p.2.1 p.2.2)
  /-- Decryption of the PKE scheme is computable in plain polynomial time. -/
  pkeDecrypt_polyTime : ComputableInPolyTime
    (fun p : ℕ × List Bool × List Bool ↦ pkeDecrypt p.1 p.2.1 p.2.2)
    (encKeyedInput encBits) (encOption encBits)
  /-- IND-CCA2 security of the public-key encryption scheme. -/
  pkeINDCCA2 : Encryption.WordINDCCA2 pkeKeyGen pkeEncrypt pkeDecrypt
  /-- Underlying fixed-length digital signature scheme. -/
  sig : SignatureScheme
  /-- EUF-CMA security of `sig`. -/
  sigEUFCMA : sig.EUFCMA
  /-- Keyed cryptographic hash family `H`. -/
  hash : List Bool → List Bool → List Bool
  /-- Polynomial-time computability of `hash`. -/
  hashPolyTime : ComputableInPolyTime (fun p : List Bool × List Bool ↦ hash p.1 p.2)
    (encPair encBits encBits) encBits
  /-- Length preservation `|H s msg| = |s|`. -/
  hashLength : ∀ s msg, (hash s msg).length = s.length
  /-- Collision resistance of `hash`. -/
  hashCR : CollisionResistant hash

/-- Uniform strict PPT certificate for `suite.pkeKeyGen` composed with a polynomial-time
parameter map. -/
theorem PSFECryptoSuite.isPPTOn_pkeKeyGen_comp (suite : PSFECryptoSuite) {γ : Type}
    {encIn : γ ↪ List Bool} {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    IsPPTOn encIn (encPair encBits encBits) (fun a ↦ suite.pkeKeyGen (n a)) :=
  suite.pkeKeyGen_ppt.preprocess hn

/-- Uniform strict PPT certificate for `suite.pkeEncrypt` composed with polynomial-time
parameter, key, and message maps. -/
theorem PSFECryptoSuite.isPPTOn_pkeEncrypt_comp (suite : PSFECryptoSuite) {γ : Type}
    {encIn : γ ↪ List Bool} {n : γ → ℕ} {pk msg : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hmsg : ComputableInPolyTime msg encIn encBits) :
    IsPPTOn encIn encBits (fun a ↦ suite.pkeEncrypt (n a) (pk a) (msg a)) :=
  suite.pkeEncrypt_ppt.preprocess (hn.prod (hpk.prod hmsg))

/-- Polynomial-time certificate for `suite.pkeDecrypt` composed with polynomial-time parameter,
secret-key, and ciphertext maps. -/
theorem PSFECryptoSuite.computableInPolyTime_pkeDecrypt_comp (suite : PSFECryptoSuite) {γ : Type}
    {encIn : γ ↪ List Bool} {n : γ → ℕ} {sk ct : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hsk : ComputableInPolyTime sk encIn encBits)
    (hct : ComputableInPolyTime ct encIn encBits) :
    ComputableInPolyTime (fun a ↦ suite.pkeDecrypt (n a) (sk a) (ct a)) encIn
      (encOption encBits) :=
  suite.pkeDecrypt_polyTime.comp (hn.prod (hsk.prod hct))

/-- Polynomial-time ciphertext-length bound for `suite.pkeEncrypt`. -/
theorem PSFECryptoSuite.exists_pkeEncrypt_length_bound (suite : PSFECryptoSuite) :
    ∃ ctBound : ℕ → ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ ctBound p.1 p.2.1 p.2.2)
        (encPair encUnary (encPair encUnary encUnary)) encUnary ∧
      ∀ n pk msg ct, ct ∈ (ProbComp.eval (suite.pkeEncrypt n pk msg)).support →
        ct.length ≤ ctBound n pk.length msg.length := by
  obtain ⟨c, d, hlen⟩ := suite.pkeEncrypt_ppt.length_le
  refine ⟨fun n Lpk Lmsg ↦ c * (2 * n + 2 * Lpk + Lmsg + 3) ^ d, by fun_prop,
    fun n pk msg ct hct ↦ ?_⟩
  have h := hlen (n, pk, msg) ct hct
  simp only [encKeyedInput, length_encPair, encUnary_apply, List.length_replicate,
    encBits_apply] at h
  exact h.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))

/-- The hash-and-sign word signature scheme `σ(H(msg))` induced by a `PSFECryptoSuite`. -/
noncomputable def PSFECryptoSuite.wordSig (suite : PSFECryptoSuite) : WordSignatureScheme :=
  HashAndSign.scheme suite.sig suite.hash suite.hashPolyTime suite.hashLength

/-- The hash-and-sign word signature scheme of a `PSFECryptoSuite` is EUF-CMA secure
(via `Cslib.Crypto.SignatureScheme.EUFCMA.wordEUFCMA_hashAndSign`). -/
theorem PSFECryptoSuite.wordSig_eufCMA (suite : PSFECryptoSuite) :
    suite.wordSig.EUFCMA :=
  suite.sigEUFCMA.wordEUFCMA_hashAndSign suite.hashCR suite.hashPolyTime suite.hashLength

/-- Key material generated by `PSFE.Gen` (`main.tex:435-442`) for the four entities:
Curator (`C`), Analyst (`A`), Cloud Service Provider (`CSP`), and Master Authority (`MA`),
each holding an IND-CCA2 key pair `(pk, sk)` and a signing/verification key pair `(ver, sig)`. -/
@[ext]
structure PSFEEntityKeys : Type where
  /-- Curator PKE key pair. -/
  curatorPKE : List Bool × List Bool
  /-- Curator signing/verification key pair. -/
  curatorSig : List Bool × List Bool
  /-- Analyst PKE key pair. -/
  analystPKE : List Bool × List Bool
  /-- Analyst signing/verification key pair. -/
  analystSig : List Bool × List Bool
  /-- CSP PKE key pair. -/
  cspPKE : List Bool × List Bool
  /-- CSP signing/verification key pair. -/
  cspSig : List Bool × List Bool
  /-- MA PKE key pair. -/
  maPKE : List Bool × List Bool
  /-- MA signing/verification key pair. -/
  maSig : List Bool × List Bool

/-- `PSFE.Gen` (`main.tex:435-442`): independently generate PKE and signature key pairs for
the Curator, Analyst, CSP, and Master Authority at security parameter `n`. -/
noncomputable def psfeGen (suite : PSFECryptoSuite) (n : ℕ) : ProbComp PSFEEntityKeys := do
  let cPKE ← suite.pkeKeyGen n
  let cSig ← suite.wordSig.keyGen n
  let aPKE ← suite.pkeKeyGen n
  let aSig ← suite.wordSig.keyGen n
  let cspPKE ← suite.pkeKeyGen n
  let cspSig ← suite.wordSig.keyGen n
  let maPKE ← suite.pkeKeyGen n
  let maSig ← suite.wordSig.keyGen n
  return {
    curatorPKE := cPKE, curatorSig := cSig,
    analystPKE := aPKE, analystSig := aSig,
    cspPKE := cspPKE, cspSig := cspSig,
    maPKE := maPKE, maSig := maSig }

/-! ### Shared Freshness-to-Unqueried-Forgery Lemma -/

/-- Core freshness-to-unqueried-message lemma shared by Propositions 1 and 2:
given an injective message encoding `enc : (ℕ × α) ↪ List Bool`, if every past entry
`(false, (t, x)) ∈ log` has `t ≠ out.1` (freshness) and every current entry
`(true, (t, x)) ∈ log` has `x ≠ out.2` (substitution), then `enc out` is absent from
`log.map (fun p ↦ enc p.2)`. -/
theorem not_contains_enc_of_fresh_and_subst {α : Type} [DecidableEq α]
    (enc : ℕ × α ↪ List Bool) (log : List (Bool × (ℕ × α))) (out : ℕ × α)
    (hall : log.all (fun p ↦ if p.1 then decide (out.2 ≠ p.2.2) else decide (out.1 ≠ p.2.1)) =
      true) :
    (log.map (fun p ↦ enc p.2)).contains (enc out) = false := by
  rw [Bool.eq_false_iff]
  intro hmem
  have hmem' : enc out ∈ log.map (fun p ↦ enc p.2) := List.contains_iff_mem.mp hmem
  obtain ⟨p, hp, heq⟩ := List.mem_map.mp hmem'
  have hp2 : p.2 = out := enc.injective heq
  rw [List.all_eq_true] at hall
  have hcheck := hall p hp
  cases hb : p.1
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcheck
    exact hcheck (congrArg Prod.fst hp2).symm
  · simp only [hb, ↓reduceIte, decide_eq_true_eq] at hcheck
    exact hcheck (congrArg Prod.snd hp2).symm

/-! ### Attack 1 & Proposition 1: Result Substitution Attack Soundness (`main.tex:555-586`) -/

/-- Output encoding for a Result Substitution Attack adversary outputting `((t', R'), σ')`. -/
abbrev encRSAOutput : (ℕ × List Bool) × List Bool ↪ List Bool :=
  encPair encResultMsg encBits

/-- A Result Substitution Attack adversary (`main.tex:555-557`) receives `(n, pk_CSP)`, observes
the `CSP → A` channel via two oracle modes (`false` = past session logged as old; `true` =
intercepted current session, allowed once), and outputs a substituted message `((t', R'), σ')`. -/
abbrev RSAAdversary := ℕ → List Bool → WordOracleComp Bool ((ℕ × List Bool) × List Bool)

/-- Uniform strict oracle-PPT admissibility for an `RSAAdversary`. -/
abbrev IsRSAAdversaryPPT (adv : RSAAdversary) : Prop :=
  IsOraclePPT encRSAOutput adv

/-- Transcript log of observed `CSP → A` messages: `(isCurrent, (t, R))`. -/
abbrev RSALog := List (Bool × (ℕ × List Bool))

/-- Channel oracle for the Result Substitution Attack experiment (`main.tex:555-586`).
* `request.1 = false`: CSP sends an old-session message `(t, R)` signed under `sk_CSP`, which is
  recorded as an expired past session.
* `request.1 = true`: CSP sends the current intercepted message `(t_curr, R_curr)` (at most once),
  signed under `sk_CSP` and recorded as the active session. -/
def rsaOracle (WS : WordSignatureScheme) (sk : List Bool) (request : Bool × List Bool) :
    StateT RSALog ProbComp (List Bool) :=
  fun log ↦
    let pair := resultMsgDecoder.decode request.2
    if request.1 then
      if log.any Prod.fst then
        return ([], log)
      else do
        let sig ← WS.sign sk (encResultMsg pair)
        return (sig, (true, pair) :: log)
    else do
      let sig ← WS.sign sk (encResultMsg pair)
      return (sig, (false, pair) :: log)

/-- Winning condition for Attack 1 (Result Substitution Attack, `main.tex:555-586`):
1. A current session was intercepted (`log.any Prod.fst`);
2. The adversary's output `((t', R'), σ')` replaces the current result (`R' ≠ R_curr`) and passes
   the Analyst's timestamp freshness check (`t' ≠ t_old` for every past session);
3. The Analyst's signature verification succeeds (`WS.verify pk (encResultMsg (t', R')) σ'`). -/
def rsaAccepts (WS : WordSignatureScheme) (pk : List Bool) (log : RSALog)
    (out : (ℕ × List Bool) × List Bool) : Bool :=
  log.any Prod.fst &&
    log.all (fun p ↦ if p.1 then decide (out.1.2 ≠ p.2.2) else decide (out.1.1 ≠ p.2.1)) &&
    WS.verify pk (encResultMsg out.1) out.2

/-- The Result Substitution Attack experiment against a word signature scheme `WS`. -/
def rsaGame (WS : WordSignatureScheme) (adv : RSAAdversary) (n : ℕ) : ProbComp Bool := do
  let keys ← WS.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k))
      (rsaOracle WS keys.2)) (adv n keys.1)).run []
  return rsaAccepts WS keys.1 out.2 out.1

/-- **Proposition 1, Case 1 (`main.tex:582`)**: replaying any previously observed `CSP → A`
message `(t_old, R_old, σ_old)` fails the Analyst's freshness check deterministically, even
though `σ_old` is a valid CSP signature. -/
theorem rsa_replay_rejected (WS : WordSignatureScheme) (pk : List Bool) (log : RSALog)
    {tOld : ℕ} {rOld r' sig' : List Bool} (hmem : (false, (tOld, rOld)) ∈ log) :
    rsaAccepts WS pk log ((tOld, r'), sig') = false := by
  unfold rsaAccepts
  have hall : log.all (fun p ↦ if p.1 then decide (r' ≠ p.2.2) else decide (tOld ≠ p.2.1)) =
      false := by
    rw [Bool.eq_false_iff]
    intro htrue
    rw [List.all_eq_true] at htrue
    have hc := htrue (false, (tOld, rOld)) hmem
    simp at hc
  simp only [hall, Bool.and_false, Bool.false_and]

/-- Non-vacuity of the Analyst's verification checks on `m₇`: an honestly signed fresh result
message passes both freshness and signature verification whenever `tCurr` is not in the old
timestamp log. -/
theorem rsa_honest_accepts (WS : WordSignatureScheme) {n : ℕ} {pk sk : List Bool}
    (hkeys : (pk, sk) ∈ (ProbComp.eval (WS.keyGen n)).support)
    (oldTs : List ℕ) {tCurr : ℕ} {rCurr sigCurr : List Bool}
    (hfresh : tCurr ∉ oldTs)
    (hsig : sigCurr ∈ (ProbComp.eval (WS.sign sk (encResultMsg (tCurr, rCurr)))).support) :
    !(oldTs.contains tCurr) && WS.verify pk (encResultMsg (tCurr, rCurr)) sigCurr = true := by
  have hnc : oldTs.contains tCurr = false :=
    Bool.eq_false_iff.mpr fun hc ↦ hfresh (List.contains_iff_mem.mp hc)
  rw [hnc, Bool.not_false, Bool.true_and]
  exact WS.verify_sign n pk sk hkeys (encResultMsg (tCurr, rCurr)) sigCurr hsig

/-- Open oracle handler forwarding `RSAAdversary` queries to an external EUF-CMA signing oracle,
retaining only the single-bit state `hasCurr : Bool`. -/
def rsaForwardHandler (bound : ℕ → ℕ → ℕ) (n : ℕ) (request : Bool × List Bool) :
    StateT Bool (WordOracleComp Unit) (List Bool) :=
  fun hasCurr ↦
    let msg := encResultMsg (resultMsgDecoder.decode request.2)
    if request.1 then
      if hasCurr then
        return ([], true)
      else do
        let sig ← List.take (bound n msg.length) <$> ProbOracleComp.query ((), msg)
        return (sig, true)
    else do
      let sig ← List.take (bound n msg.length) <$> ProbOracleComp.query ((), msg)
      return (sig, hasCurr)

/-- Explicit EUF-CMA forger constructed from any `RSAAdversary` (Proposition 1 reduction). -/
def rsaToForger (bound : ℕ → ℕ → ℕ) (adv : RSAAdversary) : Forger :=
  fun n pk ↦ do
    let (out, _) ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun j ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
        (rsaForwardHandler bound n))
      (adv n pk)).run false
    return (encResultMsg out.1, out.2)

private theorem computableInPolyTime_encResultDecode :
    ComputableInPolyTime (fun w : List Bool ↦ encResultMsg (resultMsgDecoder.decode w))
      encBits encBits :=
  resultMsgDecoder.computableInPolyTime.encoding_comp

private theorem isOraclePPTOn_rsaForwardHandler {bound : ℕ → ℕ → ℕ}
    (hboundPoly : ComputableInPolyTime (fun p : ℕ × ℕ ↦ bound p.1 p.2)
      (encPair encUnary encUnary) encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encPair (encPair encUnary encBits) (encPair (encPair encBool encBits) encBool))
      (encPair encBits encBool)
      (fun p : (ℕ × List Bool) × ((Bool × List Bool) × Bool) ↦
        rsaForwardHandler bound p.1.1 p.2.1 p.2.2) := by
  let ECaller := encPair encUnary encBits
  let EReq := encPair (encPair encBool encBits) encBool
  let EIn := encPair ECaller EReq
  have hc := ComputableInPolyTime.fst ECaller EReq
  have hr := ComputableInPolyTime.snd ECaller EReq
  have hmsg : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ((Bool × List Bool) × Bool) ↦
        encResultMsg (resultMsgDecoder.decode p.2.1.2))
      EIn encBits :=
    computableInPolyTime_encResultDecode.comp hr.fst'.snd'
  have hlim : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ((Bool × List Bool) × Bool) ↦
        bound p.1.1 (encResultMsg (resultMsgDecoder.decode p.2.1.2)).length)
      EIn encUnary :=
    hboundPoly.comp (hc.fst'.prod (ComputableInPolyTime.length_bits.comp hmsg))
  have hq := IsOraclePPTOn.query_take (input := EIn) () hmsg hlim
  have hpostTrue : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × ((Bool × List Bool) × Bool)) × List Bool ↦ (r.2, true))
      (encPair EIn encBits) (encPair encBits encBool) :=
    (ComputableInPolyTime.snd EIn encBits).prod (ComputableInPolyTime.const true)
  have hpostKeep : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × ((Bool × List Bool) × Bool)) × List Bool ↦ (r.2, r.1.2.2))
      (encPair EIn encBits) (encPair encBits encBool) :=
    (ComputableInPolyTime.snd EIn encBits).prod
      (hr.snd'.comp (ComputableInPolyTime.fst EIn encBits))
  have hbranchCurr : IsOraclePPTOn (Operation := Unit) EIn (encPair encBits encBool)
      (fun p ↦ if p.2.2 then return ([], true)
        else do
          let sig ← List.take (bound p.1.1 (encResultMsg (resultMsgDecoder.decode p.2.1.2)).length)
            <$> ProbOracleComp.query ((), encResultMsg (resultMsgDecoder.decode p.2.1.2))
          return (sig, true)) :=
    IsOraclePPTOn.cond hr.snd'
      (ComputableInPolyTime.const (([] : List Bool), true)).isOraclePPTOn
      (by simpa [bind_pure_comp] using hq.map_with (f := fun _ sig ↦ (sig, true)) hpostTrue)
  have hbranchOld : IsOraclePPTOn (Operation := Unit) EIn (encPair encBits encBool)
      (fun p ↦ do
        let sig ← List.take (bound p.1.1 (encResultMsg (resultMsgDecoder.decode p.2.1.2)).length)
          <$> ProbOracleComp.query ((), encResultMsg (resultMsgDecoder.decode p.2.1.2))
        return (sig, p.2.2)) := by
    simpa [bind_pure_comp] using hq.map_with (f := fun p sig ↦ (sig, p.2.2)) hpostKeep
  unfold rsaForwardHandler
  exact IsOraclePPTOn.cond hr.fst'.fst' hbranchCurr hbranchOld

/-- `rsaToForger` preserves uniform strict oracle-PPT admissibility. -/
theorem isOraclePPT_rsaToForger {bound : ℕ → ℕ → ℕ}
    (hboundPoly : ComputableInPolyTime (fun p : ℕ × ℕ ↦ bound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    {adv : RSAAdversary} (hadv : IsRSAAdversaryPPT adv) :
    IsOraclePPT (encPair encBits encBits) (rsaToForger bound adv) := by
  change IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) (encPair encBits encBits)
    (fun p : ℕ × List Bool ↦ rsaToForger bound adv p.1 p.2)
  let ECaller := encPair encUnary encBits
  have hres : ComputableInPolyTime
      (fun pair : (ℕ × List Bool) × List Bool ↦
        bound pair.1.1 (encResultMsg (resultMsgDecoder.decode pair.2)).length)
      (encPair ECaller encBits) encUnary :=
    hboundPoly.comp
      (((ComputableInPolyTime.fst ECaller encBits).fst').prod
        (ComputableInPolyTime.length_bits.comp
          (computableInPolyTime_encResultDecode.comp (ComputableInPolyTime.snd ECaller encBits))))
  have hrun := hadv.run_interpret_preprocess_open
    (input := ECaller) (operationEncoding := encBool) (stateEncoding := encBool)
    (prepare := id) (initial := fun _ ↦ false)
    (handler := fun c req st ↦ rsaForwardHandler bound c.1 req st)
    (resources := fun c req ↦ bound c.1 (encResultMsg (resultMsgDecoder.decode req)).length)
    ComputableInPolyTime.id' (isOraclePPTOn_rsaForwardHandler hboundPoly)
    (ComputableInPolyTime.const false) (fun _ _ ↦ True) (fun _ ↦ trivial) hres
    (fun c req st _ result hresult ↦ by
      dsimp only [rsaForwardHandler] at hresult
      split_ifs at hresult
      · obtain rfl : result = ([], true) := by simpa using hresult
        refine ⟨trivial, Nat.zero_le _, ?_⟩
        simp [encBool_apply]
      · rw [bind_pure_comp] at hresult
        obtain ⟨sig, hsig, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
        obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
        refine ⟨trivial, List.length_take_le _ _, ?_⟩
        simp [encBool_apply]
      · rw [bind_pure_comp] at hresult
        obtain ⟨sig, hsig, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
        obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
        refine ⟨trivial, List.length_take_le _ _, ?_⟩
        simp [encBool_apply])
  let EOut := encPair encRSAOutput encBool
  have hpost : ComputableInPolyTime
      (fun r : (ℕ × List Bool) × (((ℕ × List Bool) × List Bool) × Bool) ↦
        (encResultMsg r.2.1.1, r.2.1.2))
      (encPair ECaller EOut) (encPair encBits encBits) :=
    ((ComputableInPolyTime.snd ECaller EOut).fst'.fst'.encoding_comp).prod
      (ComputableInPolyTime.snd ECaller EOut).fst'.snd'
  unfold rsaToForger
  exact hrun.bind_with (hpost.isOraclePPTOn (Operation := Unit))

private theorem eval_run_rsaForwardHandler (WS : WordSignatureScheme)
    {bound : ℕ → ℕ → ℕ} {n : ℕ} {sk : List Bool}
    (hbound : ∀ msg sig, sig ∈ (ProbComp.eval (WS.sign sk msg)).support →
      sig.length ≤ bound n msg.length)
    {α : Type} (program : WordOracleComp Bool α) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifOracle j))
        (fun q state ↦ ProbComp.eval (WS.signingOracle sk q state)))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun j ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
          (rsaForwardHandler bound n))
        program).run false)).run [] =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifFin j))
          (rsaOracle WS sk))
        program).run [])).map
          (fun r ↦ ((r.1, r.2.any Prod.fst), r.2.map (fun p ↦ encResultMsg p.2))) := by
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.run_interpret_run_interpret]
  have hsim := ProbOracleComp.run_interpret_map_state
    (oracle := fun (q : Bool × List Bool) (log : RSALog) ↦
      ProbComp.eval (rsaOracle WS sk q log))
    (oracle' := fun (q : Bool × List Bool) (state : Bool × List (List Bool)) ↦
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifOracle j))
          (fun q state ↦ ProbComp.eval (WS.signingOracle sk q state)))
        ((rsaForwardHandler bound n q).run state.1)).run state.2).map
          (fun result ↦ (result.1.1, result.1.2, result.2)))
    (represent := fun log : RSALog ↦ (log.any Prod.fst, log.map (fun p ↦ encResultMsg p.2)))
    (step := by
      rintro ⟨isCurr, req⟩ log
      change PMF.map (fun x ↦ (x.1, x.2.any Prod.fst, x.2.map (fun p ↦ encResultMsg p.2)))
          (ProbComp.eval (rsaOracle WS sk (isCurr, req) log)) =
        PMF.map (fun result ↦ (result.1.1, result.1.2, result.2))
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifOracle j))
              (fun q state ↦ ProbComp.eval (WS.signingOracle sk q state)))
            (rsaForwardHandler bound n (isCurr, req) (log.any Prod.fst))).run
              (log.map (fun p ↦ encResultMsg p.2)))
      cases isCurr
      · simp only [rsaOracle, rsaForwardHandler, Bool.false_eq_true, ↓reduceIte,
          OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
          OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
        simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
          SignatureScheme.signingOracleOn, ↓reduceIte, List.any_cons, Bool.false_or, List.map_cons,
          pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun sig hsig ↦ ?_
        rw [List.take_of_length_le (hbound _ sig hsig)]
      · cases hcurr : log.any Prod.fst
        · simp only [rsaOracle, rsaForwardHandler, hcurr, Bool.false_eq_true, ↓reduceIte,
            OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
            OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
          simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
            SignatureScheme.signingOracleOn, ↓reduceIte, List.any_cons, Bool.true_or, List.map_cons,
            pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun sig hsig ↦ ?_
          rw [List.take_of_length_le (hbound _ sig hsig)]
        · simp only [rsaOracle, rsaForwardHandler, hcurr, ↓reduceIte,
            OracleComp.interpret_pure, StateT.run_pure]
          simp only [hcurr, pmf_norm])
    program []
  rw [show (([] : RSALog).any Prod.fst, ([] : RSALog).map (fun p ↦ encResultMsg p.2)) =
    (false, []) from rfl] at hsim
  rw [← hsim, PMF.map_comp]
  rfl

/-- Tight pointwise reduction bound for Proposition 1 (`main.tex:568-586`): any `RSAAdversary`
succeeds against `WS` at most as often as `rsaToForger bound adv` wins `WS.eufCmaGame`. -/
theorem succProbability_rsaGame_le_eufCmaGame (WS : WordSignatureScheme)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ∀ n, ∀ keys ∈ (ProbComp.eval (WS.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (WS.sign keys.2 msg)).support → sig.length ≤ bound n msg.length)
    (adv : RSAAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval (rsaGame WS adv n)) ≤
      Game.succProbability (ProbComp.eval (WS.eufCmaGame (rsaToForger bound adv) n)) := by
  apply Game.succProbability_mono
  have hlhs : ProbComp.eval (rsaGame WS adv n) =
      (ProbComp.eval (WS.keyGen n)).bind fun keys ↦
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k))
            (rsaOracle WS keys.2)) (adv n keys.1)).run [])).bind fun r ↦
          PMF.pure (rsaAccepts WS keys.1 r.2 r.1) := by
    simp only [rsaGame, pmf_norm]
  have hrhs : ProbComp.eval (WS.eufCmaGame (rsaToForger bound adv) n) =
      (ProbComp.eval (WS.keyGen n)).bind fun keys ↦
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k))
            (rsaOracle WS keys.2)) (adv n keys.1)).run [])).bind fun r ↦
          PMF.pure (!(r.2.map (fun p ↦ encResultMsg p.2)).contains (encResultMsg r.1.1) &&
            WS.verify keys.1 (encResultMsg r.1.1) r.1.2) := by
    simp only [WordSignatureScheme.eufCmaGame, rsaToForger, ProbOracleComp.eval_run_interpret,
      OracleComp.interpret_bind, StateT.run_bind, OracleComp.interpret_pure, StateT.run_pure,
      pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys ↦ ?_
    rw [eval_run_rsaForwardHandler WS (hbound n keys hkeys) (adv n keys.1)]
    simp only [pmf_norm]
    rw [ProbOracleComp.eval_run_interpret]
  rw [hlhs, hrhs]
  refine PMF.bind_apply_mono_on_support _ true fun keys _ ↦ ?_
  refine PMF.bind_apply_mono_on_support _ true fun ⟨out, log⟩ _ ↦ ?_
  dsimp only
  cases hwin : rsaAccepts WS keys.1 log out
  · simp
  · unfold rsaAccepts at hwin
    obtain ⟨h1, hver⟩ := Bool.and_eq_true_iff.mp hwin
    obtain ⟨_, hall⟩ := Bool.and_eq_true_iff.mp h1
    have hfresh := not_contains_enc_of_fresh_and_subst encResultMsg log out.1 hall
    rw [hfresh, Bool.not_false, Bool.true_and, hver]

/-- **Proposition 1 (Result Substitution Attack Soundness,
`main.tex:568-586`)** for any EUF-CMA word signature scheme `WS`: no uniform strict oracle-PPT
adversary can succeed in a Result Substitution Attack with non-negligible probability. -/
theorem proposition_RSA_wordSig {WS : WordSignatureScheme} (hWS : WS.EUFCMA)
    (adv : RSAAdversary) (hadv : IsRSAAdversaryPPT adv) :
    Negligible (fun n ↦ Game.succProbability (ProbComp.eval (rsaGame WS adv n))) := by
  obtain ⟨bound, hboundPoly, hbound⟩ := WS.toSignatureScheme.exists_sign_length_bound
  exact negligible_of_le
    (hWS.negligible (rsaToForger bound adv) (isOraclePPT_rsaToForger hboundPoly hadv))
    (succProbability_rsaGame_le_eufCmaGame WS hbound adv)

/-- **Proposition 1 (Result Substitution Attack Soundness,
`main.tex:568-586`)** instantiated on the paper's hash-and-sign construction `σ_{CSP}(H(t ‖ R))`:
for any EUF-CMA signature scheme `S` and collision-resistant hash family `H` (or any
`PSFECryptoSuite`), no PPT adversary can succeed in a Result Substitution Attack. -/
theorem proposition_RSA (suite : PSFECryptoSuite)
    (adv : RSAAdversary) (hadv : IsRSAAdversaryPPT adv) :
    Negligible (fun n ↦ Game.succProbability (ProbComp.eval (rsaGame suite.wordSig adv n))) :=
  proposition_RSA_wordSig suite.wordSig_eufCMA adv hadv

/-- Explicit 2-query Result Substitution Attack adversary exploiting a key-independent hash
collision `H s (encResultMsg (t₀, r₀)) = H s (encResultMsg (t₁, r₁))` with `t₁ ≠ t₀` and
`r₁ ≠ r₀`: queries `(t₀, r₀)` as an old session to obtain `σ₀`, intercepts `(t₁, r₀)` as the
current session, and outputs `((t₁, r₁), σ₀)`. -/
def rsaCollisionAdversary (bound : ℕ → ℕ) (t₀ t₁ : ℕ) (r₀ r₁ : List Bool) : RSAAdversary :=
  fun n _ ↦ do
    let sig₀ ← List.take (bound n) <$>
      ProbOracleComp.query (false, encResultMsg (t₀, r₀))
    let _ ← List.take (bound n) <$>
      ProbOracleComp.query (true, encResultMsg (t₁, r₀))
    return ((t₁, r₁), sig₀)

/-- `rsaCollisionAdversary` is uniform strict oracle-PPT. -/
theorem isRSAAdversaryPPT_rsaCollisionAdversary {bound : ℕ → ℕ}
    (hboundPoly : ComputableInPolyTime bound encUnary encUnary)
    (t₀ t₁ : ℕ) (r₀ r₁ : List Bool) :
    IsRSAAdversaryPPT (rsaCollisionAdversary bound t₀ t₁ r₀ r₁) := by
  change IsOraclePPTOn (Operation := Bool) (encPair encUnary encBits) encRSAOutput
    (fun p : ℕ × List Bool ↦ rsaCollisionAdversary bound t₀ t₁ r₀ r₁ p.1 p.2)
  let EIn := encPair encUnary encBits
  have hbn := hboundPoly.comp' (ComputableInPolyTime.fst encUnary encBits)
  have hq₁ := IsOraclePPTOn.query_take (input := EIn) false
    (ComputableInPolyTime.const (encResultMsg (t₀, r₀))) hbn
  let EMid := encPair EIn encBits
  have hbn₂ := hboundPoly.comp' ((ComputableInPolyTime.fst EIn encBits).fst')
  have hq₂ := IsOraclePPTOn.query_take (input := EMid) true
    (ComputableInPolyTime.const (encResultMsg (t₁, r₀))) hbn₂
  have hpost : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × List Bool) × List Bool ↦ ((t₁, r₁), r.1.2))
      (encPair EMid encBits) encRSAOutput :=
    (ComputableInPolyTime.const (t₁, r₁)).prod
      ((ComputableInPolyTime.fst EMid encBits).snd')
  unfold rsaCollisionAdversary
  exact hq₁.bind_with (by
    simpa [bind_pure_comp] using hq₂.map_with (f := fun p _ ↦ ((t₁, r₁), p.2)) hpost)

/-- **Sharpness witness for collision resistance in Proposition 1**: if `H` has a key-independent
collision between `encResultMsg (t₀, r₀)` and `encResultMsg (t₁, r₁)` with `t₁ ≠ t₀` and
`r₁ ≠ r₀`, then `rsaCollisionAdversary` breaks `HashAndSign.scheme S H hH hlen` in `rsaGame`
with probability `1` at every security parameter `n`, even when `S.EUFCMA` holds. -/
theorem rsa_succeeds_of_hash_collision (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool ↦ H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {t₀ t₁ : ℕ} {r₀ r₁ : List Bool} (ht : t₁ ≠ t₀) (hr : r₁ ≠ r₀)
    (hcoll : ∀ s, H s (encResultMsg (t₀, r₀)) = H s (encResultMsg (t₁, r₁))) :
    ∃ adv : RSAAdversary, IsRSAAdversaryPPT adv ∧
      ∀ n, Game.succProbability
        (ProbComp.eval (rsaGame (HashAndSign.scheme S H hH hlen) adv n)) = 1 := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S.exists_sign_length_bound_of_length_eq
  refine ⟨rsaCollisionAdversary bound t₀ t₁ r₀ r₁,
    isRSAAdversaryPPT_rsaCollisionAdversary hboundPoly t₀ t₁ r₀ r₁, fun n ↦ ?_⟩
  have heval : ProbComp.eval
      (rsaGame (HashAndSign.scheme S H hH hlen) (rsaCollisionAdversary bound t₀ t₁ r₀ r₁) n) =
      PMF.pure true := by
    simp only [rsaGame, rsaCollisionAdversary, OracleComp.interpret_bind, OracleComp.interpret_map,
      ProbOracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind, StateT.run_map,
      StateT.run_pure]
    simp only [StateT.run, rsaOracle, resultMsgDecoder.decode_enc, HashAndSign.scheme,
      HashAndSign.keyGen, HashAndSign.sign_encPair, BitString.eval_sampleList, List.any_nil,
      List.any_cons, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pmf_norm]
    refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys ↦ ?_).trans (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ _ fun s hs ↦ ?_).trans (PMF.bind_const _ _)
    have hlen_s : s.length = n := BitString.length_of_mem_support_uniformList hs
    have hlen_d0 : (H s (encResultMsg (t₀, r₀))).length = n := by rw [hlen, hlen_s]
    refine (PMF.bind_congr_on_support _ _ _ fun sig₀ hsig₀ ↦ ?_).trans (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ _ fun sig₁ _ ↦ ?_).trans (PMF.bind_const _ _)
    rw [List.take_of_length_le
      (hbound n keys hkeys (H s (encResultMsg (t₀, r₀))) hlen_d0 sig₀ hsig₀)]
    have hver : S.verify keys.1 (H s (encResultMsg (t₁, r₁))) sig₀ = true :=
      hcoll s ▸ S.verify_sign n keys hkeys (H s (encResultMsg (t₀, r₀))) hlen_d0 sig₀ hsig₀
    simp only [rsaAccepts, HashAndSign.verify_encPair, List.any_cons, List.all_cons, List.all_nil,
      Bool.true_or, Bool.false_eq_true, ↓reduceIte, decide_eq_true ht, decide_eq_true hr, hver,
      Bool.and_true]
  simp [Game.succProbability, heval]

attribute [nolint defsWithUnderscore]
  encResultMsg resultMsgDecoder encKeyMsg keyMsgDecoder encKeyReqMsg keyReqMsgDecoder
  PSFECryptoSuite.pkeKeyGen PSFECryptoSuite.pkeEncrypt PSFECryptoSuite.pkeDecrypt
  PSFECryptoSuite.sig PSFECryptoSuite.hash PSFECryptoSuite.wordSig
  PSFEEntityKeys.curatorPKE PSFEEntityKeys.curatorSig
  PSFEEntityKeys.analystPKE PSFEEntityKeys.analystSig
  PSFEEntityKeys.cspPKE PSFEEntityKeys.cspSig PSFEEntityKeys.maPKE PSFEEntityKeys.maSig
  psfeGen encRSAOutput RSAAdversary IsRSAAdversaryPPT RSALog
  rsaOracle rsaAccepts rsaGame rsaForwardHandler rsaToForger rsaCollisionAdversary

end Papers.arxiv_2205_03083
