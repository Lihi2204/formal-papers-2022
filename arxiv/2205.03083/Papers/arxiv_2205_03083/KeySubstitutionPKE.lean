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
public import Papers.arxiv_2205_03083.KeySubstitution
public import Papers.arxiv_2205_03083.ProtocolSecurity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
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
# Key Substitution Attack Soundness with `pk_A`-Encrypted `m₉`

This module extends `Papers.arxiv_2205_03083.KeySubstitution` by faithfully modeling the
public-key encryption `pk_A(sk_f')` around the noisy functional key in `m₉ = ⟨t₉, pk_A(sk_f'),
σ_{MA}(H(t₉ ‖ sk_f'))⟩` (`main.tex:503, 559-607`), proving `proposition_KSA` against a full
`PSFECryptoSuite`.

## Main definitions

* `Papers.arxiv_2205_03083.ksaPKEOracle`, `ksaPKEMAAccepts`, `ksaPKEAccepts`, `ksaPKEGame`:
  Attack 2 (`main.tex:559-561`) with `pk_A` encryption and `sk_A` decryption on `m₉`.
* `Papers.arxiv_2205_03083.ksaPKEToMAForger`, `ksaPKEToCSPForger`: explicit uniform strict
  oracle-PPT EUF-CMA forgers targeting MA (`m₉`) and CSP (`m₈`).

## Main results

* `Papers.arxiv_2205_03083.ksa_pke_ma_replay_rejected`, `ksa_pke_honest_accepts`:
  deterministic replay rejection via timestamp freshness and honest acceptance on `m₉`.
* `Papers.arxiv_2205_03083.isOraclePPT_ksaPKEToMAForger`,
  `isOraclePPT_ksaPKEToCSPForger`: strict oracle-PPT preservation of both channel reductions.
* `Papers.arxiv_2205_03083.succProbability_ksaPKEGame_le_add`: exact two-channel union bound.
* `Papers.arxiv_2205_03083.proposition_KSA`: Proposition 2 (`main.tex:588-607`) instantiated on
  `PSFECryptoSuite`.
-/

public section

namespace Papers.arxiv_2205_03083

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Two-channel oracle for the Key Substitution Attack with `pk_A`-encrypted functional keys in
`m₉ = ⟨t₉, pk_A(sk_f'), σ_{MA}(H(t₉ ‖ sk_f'))⟩` (`main.tex:503, 588-607`):
* `request.1.1 = true` (`CSP → MA`, `m₈`): returns `σ_CSP` on `encKeyReqMsg (t, (L_index, f))`;
* `request.1.1 = false` (`MA → A`, `m₉`): samples `ct ← pkeEncrypt n pk_A sk_f'` and
  `σ_MA ← sign sk_MA (encKeyMsg (t, sk_f'))`, returning `encPair encBits encBits (ct, σ_MA)`. -/
noncomputable def ksaPKEOracle (suite : PSFECryptoSuite) (n : ℕ) (pkA skMA skCSP : List Bool)
    (request : (Bool × Bool) × List Bool) : StateT KSALogs ProbComp (List Bool) :=
  fun logs ↦
    if request.1.1 then
      let pair := keyReqMsgDecoder.decode request.2
      if request.1.2 then
        if logs.2.any Prod.fst then
          return ([], logs)
        else do
          let sig ← suite.wordSig.sign skCSP (encKeyReqMsg pair)
          return (sig, (logs.1, (true, pair) :: logs.2))
      else do
        let sig ← suite.wordSig.sign skCSP (encKeyReqMsg pair)
        return (sig, (logs.1, (false, pair) :: logs.2))
    else
      let pair := keyMsgDecoder.decode request.2
      if request.1.2 then
        if logs.1.any Prod.fst then
          return ([], logs)
        else do
          let ct ← suite.pkeEncrypt n pkA pair.2
          let sig ← suite.wordSig.sign skMA (encKeyMsg pair)
          return (encPair encBits encBits (ct, sig), ((true, pair) :: logs.1, logs.2))
      else do
        let ct ← suite.pkeEncrypt n pkA pair.2
        let sig ← suite.wordSig.sign skMA (encKeyMsg pair)
        return (encPair encBits encBits (ct, sig), ((false, pair) :: logs.1, logs.2))

/-- Approach 1 acceptance with `sk_A` decryption (`MA → A`, `m₉`, `main.tex:503, 598, 604`):
the Analyst decrypts `ct'` using `sk_A` (`suite.pkeDecrypt`), rejects malformed ciphertexts,
checks timestamp freshness against past sessions and `sk' ≠ sk_curr` against the current
session, and verifies `σ_MA` on `encKeyMsg (t', sk')`. -/
noncomputable def ksaPKEMAAccepts (suite : PSFECryptoSuite) (n : ℕ) (skA pkMA : List Bool)
    (maLog : List (Bool × (ℕ × List Bool))) (outMA : (ℕ × List Bool) × List Bool) : Bool :=
  match suite.pkeDecrypt n skA outMA.1.2 with
  | none => false
  | some sk' =>
    maLog.any Prod.fst &&
      maLog.all (fun p ↦ if p.1 then decide (sk' ≠ p.2.2) else decide (outMA.1.1 ≠ p.2.1)) &&
      suite.wordSig.verify pkMA (encKeyMsg (outMA.1.1, sk')) outMA.2

/-- Combined Key Substitution Attack winning condition with `pk_A` encryption on `m₉`. -/
noncomputable def ksaPKEAccepts (suite : PSFECryptoSuite) (n : ℕ) (skA pkMA pkCSP : List Bool)
    (logs : KSALogs) (out : KSAOutput) : Bool :=
  ksaPKEMAAccepts suite n skA pkMA logs.1 out.1 ||
    ksaCSPAccepts suite.wordSig pkCSP logs.2 out.2

/-- Key Substitution Attack experiment against a full `PSFECryptoSuite` (`main.tex:503, 559-607`),
generating Analyst PKE keys `(pk_A, sk_A)` and MA/CSP signing keys `(pk_MA, sk_MA)`,
`(pk_CSP, sk_CSP)` and encrypting `sk_f'` under `pk_A` in `m₉`. -/
noncomputable def ksaPKEGame (suite : PSFECryptoSuite) (adv : KSAAdversary)
    (n : ℕ) : ProbComp Bool := do
  let aKeys ← suite.pkeKeyGen n
  let maKeys ← suite.wordSig.keyGen n
  let cspKeys ← suite.wordSig.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k))
      (ksaPKEOracle suite n aKeys.1 maKeys.2 cspKeys.2))
    (adv n (encPair encBits (encPair encBits encBits)
      (aKeys.1, (maKeys.1, cspKeys.1))))).run ([], [])
  return ksaPKEAccepts suite n aKeys.2 maKeys.1 cspKeys.1 out.2 out.1

/-- Deterministic replay rejection on the `pk_A`-encrypted `MA → A` channel (`m₉`). -/
theorem ksa_pke_ma_replay_rejected (suite : PSFECryptoSuite) (n : ℕ) (skA pkMA : List Bool)
    (maLog : List (Bool × (ℕ × List Bool))) {tOld : ℕ} {skOld ct' sig' : List Bool}
    (hmem : (false, (tOld, skOld)) ∈ maLog) :
    ksaPKEMAAccepts suite n skA pkMA maLog ((tOld, ct'), sig') = false := by
  unfold ksaPKEMAAccepts
  cases hdec : suite.pkeDecrypt n skA ct' with
  | none => rfl
  | some sk' =>
    have hall : maLog.all (fun p ↦ if p.1 then decide (sk' ≠ p.2.2) else decide (tOld ≠ p.2.1)) =
        false := by
      rw [Bool.eq_false_iff]
      intro htrue
      rw [List.all_eq_true] at htrue
      have hc := htrue (false, (tOld, skOld)) hmem
      simp at hc
    simp only [hall, Bool.and_false, Bool.false_and]

/-- Non-vacuity of the Analyst's decryption, freshness, and signature checks on `m₉` under
correct PKE decryption. -/
theorem ksa_pke_honest_accepts (suite : PSFECryptoSuite) {n : ℕ}
    {skA pkMA skMA : List Bool}
    (hMA : (pkMA, skMA) ∈ (ProbComp.eval (suite.wordSig.keyGen n)).support)
    (oldMATs : List ℕ) {tMA : ℕ} {skF ct sigMA : List Bool}
    (hfreshMA : tMA ∉ oldMATs)
    (hpke : suite.pkeDecrypt n skA ct = some skF)
    (hsigMA : sigMA ∈ (ProbComp.eval (suite.wordSig.sign skMA (encKeyMsg (tMA, skF)))).support) :
    !(oldMATs.contains tMA) &&
      (match suite.pkeDecrypt n skA ct with
        | none => false
        | some sk' => suite.wordSig.verify pkMA (encKeyMsg (tMA, sk')) sigMA) = true := by
  have hnc : oldMATs.contains tMA = false :=
    Bool.eq_false_iff.mpr fun hc ↦ hfreshMA (List.contains_iff_mem.mp hc)
  rw [hnc, Bool.not_false, Bool.true_and, hpke]
  exact suite.wordSig.verify_sign n pkMA skMA hMA (encKeyMsg (tMA, skF)) sigMA hsigMA

/-- Open handler for Approach 1 reduction (`ksaPKEToMAForger`) with `pk_A` encryption on `m₉`. -/
noncomputable def ksaPKEMAForwardHandler (suite : PSFECryptoSuite) (bound : ℕ → ℕ → ℕ)
    (n : ℕ) (pkA skCSP : List Bool) (request : (Bool × Bool) × List Bool) :
    StateT (Bool × Bool) (WordOracleComp Unit) (List Bool) :=
  fun st ↦
    if request.1.1 then
      let msg := encKeyReqMsg (keyReqMsgDecoder.decode request.2)
      if request.1.2 then
        if st.2 then return ([], st)
        else do
          let sig ← List.take (bound n msg.length) <$>
            ProbOracleComp.sample (suite.wordSig.sign skCSP msg)
          return (sig, (st.1, true))
      else do
        let sig ← List.take (bound n msg.length) <$>
          ProbOracleComp.sample (suite.wordSig.sign skCSP msg)
        return (sig, st)
    else
      let pair := keyMsgDecoder.decode request.2
      let msg := encKeyMsg pair
      if request.1.2 then
        if st.1 then return ([], st)
        else do
          let ct ← ProbOracleComp.sample (suite.pkeEncrypt n pkA pair.2)
          let sig ← List.take (bound n msg.length) <$> ProbOracleComp.query ((), msg)
          return (encPair encBits encBits (ct, sig), (true, st.2))
      else do
        let ct ← ProbOracleComp.sample (suite.pkeEncrypt n pkA pair.2)
        let sig ← List.take (bound n msg.length) <$> ProbOracleComp.query ((), msg)
        return (encPair encBits encBits (ct, sig), st)

/-- Open handler for Approach 2 reduction (`ksaPKEToCSPForger`) with `pk_A` encryption on `m₉`. -/
noncomputable def ksaPKECSPForwardHandler (suite : PSFECryptoSuite) (bound : ℕ → ℕ → ℕ)
    (n : ℕ) (pkA skMA : List Bool) (request : (Bool × Bool) × List Bool) :
    StateT (Bool × Bool) (WordOracleComp Unit) (List Bool) :=
  fun st ↦
    if request.1.1 then
      let msg := encKeyReqMsg (keyReqMsgDecoder.decode request.2)
      if request.1.2 then
        if st.2 then return ([], st)
        else do
          let sig ← List.take (bound n msg.length) <$> ProbOracleComp.query ((), msg)
          return (sig, (st.1, true))
      else do
        let sig ← List.take (bound n msg.length) <$> ProbOracleComp.query ((), msg)
        return (sig, st)
    else
      let pair := keyMsgDecoder.decode request.2
      let msg := encKeyMsg pair
      if request.1.2 then
        if st.1 then return ([], st)
        else do
          let ct ← ProbOracleComp.sample (suite.pkeEncrypt n pkA pair.2)
          let sig ← List.take (bound n msg.length) <$>
            ProbOracleComp.sample (suite.wordSig.sign skMA msg)
          return (encPair encBits encBits (ct, sig), (true, st.2))
      else do
        let ct ← ProbOracleComp.sample (suite.pkeEncrypt n pkA pair.2)
        let sig ← List.take (bound n msg.length) <$>
          ProbOracleComp.sample (suite.wordSig.sign skMA msg)
        return (encPair encBits encBits (ct, sig), st)

/-- Approach 1 EUF-CMA forger against MA's signing key (`m₉` channel with `pk_A` encryption),
decrypting `ct'` under the simulated `sk_A` to extract the forged `(t', sk')`. -/
noncomputable def ksaPKEToMAForger (suite : PSFECryptoSuite) (bound : ℕ → ℕ → ℕ)
    (adv : KSAAdversary) : Forger :=
  fun n pkMA ↦ do
    let aKeys ← ProbOracleComp.sample (suite.pkeKeyGen n)
    let cspKeys ← ProbOracleComp.sample (suite.wordSig.keyGen n)
    let (out, _) ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun j ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
        (ksaPKEMAForwardHandler suite bound n aKeys.1 cspKeys.2))
      (adv n (encPair encBits (encPair encBits encBits)
        (aKeys.1, (pkMA, cspKeys.1))))).run (false, false)
    let sk' := (suite.pkeDecrypt n aKeys.2 out.1.1.2).getD []
    return (encKeyMsg (out.1.1.1, sk'), out.1.2)

/-- Approach 2 EUF-CMA forger against CSP's signing key (`m₈` channel with `pk_A` encryption
simulated on `m₉`). -/
noncomputable def ksaPKEToCSPForger (suite : PSFECryptoSuite) (bound : ℕ → ℕ → ℕ)
    (adv : KSAAdversary) : Forger :=
  fun n pkCSP ↦ do
    let aKeys ← ProbOracleComp.sample (suite.pkeKeyGen n)
    let maKeys ← ProbOracleComp.sample (suite.wordSig.keyGen n)
    let (out, _) ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun j ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
        (ksaPKECSPForwardHandler suite bound n aKeys.1 maKeys.2))
      (adv n (encPair encBits (encPair encBits encBits)
        (aKeys.1, (maKeys.1, pkCSP))))).run (false, false)
    return (encKeyReqMsg out.2.1, out.2.2)

private abbrev KSAPKECaller :=
  ((ℕ × List Bool) × (List Bool × List Bool)) × (List Bool × List Bool)

private abbrev encKSAPKECaller : KSAPKECaller ↪ List Bool :=
  encPair (encPair (encPair encUnary encBits) (encPair encBits encBits)) (encPair encBits encBits)

private theorem computableInPolyTime_encKeyDecode' :
    ComputableInPolyTime (fun w : List Bool ↦ encKeyMsg (keyMsgDecoder.decode w))
      encBits encBits :=
  keyMsgDecoder.computableInPolyTime.encoding_comp

private theorem computableInPolyTime_encKeyReqDecode' :
    ComputableInPolyTime (fun w : List Bool ↦ encKeyReqMsg (keyReqMsgDecoder.decode w))
      encBits encBits :=
  keyReqMsgDecoder.computableInPolyTime.encoding_comp

private theorem length_encPair_bool' (a b : Bool × Bool) :
    (encPair encBool encBool a).length = (encPair encBool encBool b).length := by
  simp [encBool_apply]

private theorem isOraclePPTOn_ksaPKEMAForwardHandler (suite : PSFECryptoSuite)
    {bound : ℕ → ℕ → ℕ}
    (hboundPoly : ComputableInPolyTime (fun p : ℕ × ℕ ↦ bound p.1 p.2)
      (encPair encUnary encUnary) encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encPair encKSAPKECaller
        (encPair (encPair (encPair encBool encBool) encBits) (encPair encBool encBool)))
      (encPair encBits (encPair encBool encBool))
      (fun p : KSAPKECaller × (((Bool × Bool) × List Bool) × (Bool × Bool)) ↦
        ksaPKEMAForwardHandler suite bound p.1.1.1.1 p.1.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let EReq := encPair (encPair (encPair encBool encBool) encBits) (encPair encBool encBool)
  let EIn := encPair encKSAPKECaller EReq
  let ESt := encPair encBool encBool
  have hc := ComputableInPolyTime.fst encKSAPKECaller EReq
  have hr := ComputableInPolyTime.snd encKSAPKECaller EReq
  have hmsgCSP : ComputableInPolyTime
      (fun p : KSAPKECaller × (((Bool × Bool) × List Bool) × (Bool × Bool)) ↦
        encKeyReqMsg (keyReqMsgDecoder.decode p.2.1.2))
      EIn encBits :=
    computableInPolyTime_encKeyReqDecode'.comp hr.fst'.snd'
  have hlimCSP : ComputableInPolyTime
      (fun p : KSAPKECaller × (((Bool × Bool) × List Bool) × (Bool × Bool)) ↦
        bound p.1.1.1.1 (encKeyReqMsg (keyReqMsgDecoder.decode p.2.1.2)).length)
      EIn encUnary :=
    hboundPoly.comp (hc.fst'.fst'.fst'.prod (ComputableInPolyTime.length_bits.comp hmsgCSP))
  have hsignCSP : IsOraclePPTOn (Operation := Unit) EIn encBits
      (fun p ↦ List.take (bound p.1.1.1.1 (encKeyReqMsg (keyReqMsgDecoder.decode p.2.1.2)).length)
        <$> ProbOracleComp.sample
          (suite.wordSig.sign p.1.2.2 (encKeyReqMsg (keyReqMsgDecoder.decode p.2.1.2)))) := by
    have hs : IsOraclePPTOn (Operation := Unit) EIn encBits
        (fun p ↦ ProbOracleComp.sample
          (suite.wordSig.sign p.1.2.2 (encKeyReqMsg (keyReqMsgDecoder.decode p.2.1.2)))) :=
      (suite.wordSig.isPPTOn_sign_comp hc.snd'.snd' hmsgCSP).isOraclePPTOn
    have htake : ComputableInPolyTime
        (fun r : (KSAPKECaller × (((Bool × Bool) × List Bool) × (Bool × Bool))) × List Bool ↦
          List.take (bound r.1.1.1.1.1
            (encKeyReqMsg (keyReqMsgDecoder.decode r.1.2.1.2)).length) r.2)
        (encPair EIn encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.snd EIn encBits)
        (hlimCSP.comp (ComputableInPolyTime.fst EIn encBits))
    exact hs.map_with htake
  have hpairMA : ComputableInPolyTime
      (fun p : KSAPKECaller × (((Bool × Bool) × List Bool) × (Bool × Bool)) ↦
        keyMsgDecoder.decode p.2.1.2)
      EIn encKeyMsg :=
    keyMsgDecoder.computableInPolyTime.comp hr.fst'.snd'
  have hmsgMA : ComputableInPolyTime
      (fun p : KSAPKECaller × (((Bool × Bool) × List Bool) × (Bool × Bool)) ↦
        encKeyMsg (keyMsgDecoder.decode p.2.1.2))
      EIn encBits :=
    computableInPolyTime_encKeyDecode'.comp hr.fst'.snd'
  have hct : IsOraclePPTOn (Operation := Unit) EIn encBits
      (fun p ↦ ProbOracleComp.sample
        (suite.pkeEncrypt p.1.1.1.1 p.1.1.2.1 (keyMsgDecoder.decode p.2.1.2).2)) :=
    (suite.isPPTOn_pkeEncrypt_comp hc.fst'.fst'.fst' hc.fst'.snd'.fst'
      hpairMA.snd').isOraclePPTOn
  let EMid := encPair EIn encBits
  have hmfst := ComputableInPolyTime.fst EIn encBits
  have hmsnd := ComputableInPolyTime.snd EIn encBits
  have hqMA : IsOraclePPTOn (Operation := Unit) EMid encBits
      (fun r ↦ List.take (bound r.1.1.1.1.1 (encKeyMsg (keyMsgDecoder.decode r.1.2.1.2)).length)
        <$> ProbOracleComp.query ((), encKeyMsg (keyMsgDecoder.decode r.1.2.1.2))) :=
    IsOraclePPTOn.query_take (input := EMid) ()
      (hmsgMA.comp hmfst)
      (hboundPoly.comp ((hc.fst'.fst'.fst'.comp hmfst).prod
        (ComputableInPolyTime.length_bits.comp (hmsgMA.comp hmfst))))
  have hm9Keep : IsOraclePPTOn (Operation := Unit) EIn (encPair encBits ESt)
      (fun p ↦ do
        let ct ← ProbOracleComp.sample
          (suite.pkeEncrypt p.1.1.1.1 p.1.1.2.1 (keyMsgDecoder.decode p.2.1.2).2)
        let sig ← List.take (bound p.1.1.1.1 (encKeyMsg (keyMsgDecoder.decode p.2.1.2)).length) <$>
          ProbOracleComp.query ((), encKeyMsg (keyMsgDecoder.decode p.2.1.2))
        return (encPair encBits encBits (ct, sig), p.2.2)) :=
    hct.bind_with (by
      have hpost : ComputableInPolyTime
          (fun r : ((KSAPKECaller × (((Bool × Bool) × List Bool) × (Bool × Bool))) × List Bool) ×
              List Bool ↦
            (encPair encBits encBits (r.1.2, r.2), r.1.1.2.2))
          (encPair EMid encBits) (encPair encBits ESt) :=
        ((hmsnd.comp (ComputableInPolyTime.fst EMid encBits)).prod
          (ComputableInPolyTime.snd EMid encBits)).encoding_comp.prod
          (hr.snd'.comp (hmfst.comp (ComputableInPolyTime.fst EMid encBits)))
      simpa [bind_pure_comp] using hqMA.map_with (f := fun r sig ↦
        (encPair encBits encBits (r.2, sig), r.1.2.2)) hpost)
  have hm9Set : IsOraclePPTOn (Operation := Unit) EIn (encPair encBits ESt)
      (fun p ↦ do
        let ct ← ProbOracleComp.sample
          (suite.pkeEncrypt p.1.1.1.1 p.1.1.2.1 (keyMsgDecoder.decode p.2.1.2).2)
        let sig ← List.take (bound p.1.1.1.1 (encKeyMsg (keyMsgDecoder.decode p.2.1.2)).length) <$>
          ProbOracleComp.query ((), encKeyMsg (keyMsgDecoder.decode p.2.1.2))
        return (encPair encBits encBits (ct, sig), (true, p.2.2.2))) :=
    hct.bind_with (by
      have hpost : ComputableInPolyTime
          (fun r : ((KSAPKECaller × (((Bool × Bool) × List Bool) × (Bool × Bool))) × List Bool) ×
              List Bool ↦
            (encPair encBits encBits (r.1.2, r.2), (true, r.1.1.2.2.2)))
          (encPair EMid encBits) (encPair encBits ESt) :=
        ((hmsnd.comp (ComputableInPolyTime.fst EMid encBits)).prod
          (ComputableInPolyTime.snd EMid encBits)).encoding_comp.prod
          ((ComputableInPolyTime.const true).prod
            (hr.snd'.snd'.comp (hmfst.comp (ComputableInPolyTime.fst EMid encBits))))
      simpa [bind_pure_comp] using hqMA.map_with (f := fun r sig ↦
        (encPair encBits encBits (r.2, sig), (true, r.1.2.2.2))) hpost)
  have hkeepSt : ComputableInPolyTime
      (fun r : (KSAPKECaller × (((Bool × Bool) × List Bool) × (Bool × Bool))) × List Bool ↦
        (r.2, r.1.2.2))
      (encPair EIn encBits) (encPair encBits ESt) :=
    (ComputableInPolyTime.snd EIn encBits).prod
      (hr.snd'.comp (ComputableInPolyTime.fst EIn encBits))
  have hsetCSP : ComputableInPolyTime
      (fun r : (KSAPKECaller × (((Bool × Bool) × List Bool) × (Bool × Bool))) × List Bool ↦
        (r.2, (r.1.2.2.1, true)))
      (encPair EIn encBits) (encPair encBits ESt) :=
    (ComputableInPolyTime.snd EIn encBits).prod
      ((hr.snd'.fst'.comp (ComputableInPolyTime.fst EIn encBits)).prod
        (ComputableInPolyTime.const true))
  have hnilSt : IsOraclePPTOn (Operation := Unit) EIn (encPair encBits ESt)
      (fun p ↦ return ([], p.2.2)) :=
    ((ComputableInPolyTime.const ([] : List Bool)).prod hr.snd').isOraclePPTOn
  unfold ksaPKEMAForwardHandler
  refine IsOraclePPTOn.cond hr.fst'.fst'.fst' ?_ ?_
  · refine IsOraclePPTOn.cond hr.fst'.fst'.snd' ?_ ?_
    · exact IsOraclePPTOn.cond hr.snd'.snd' hnilSt (by
        simpa [bind_pure_comp] using hsignCSP.map_with
          (f := fun p sig ↦ (sig, (p.2.2.1, true))) hsetCSP)
    · simpa [bind_pure_comp] using hsignCSP.map_with (f := fun p sig ↦ (sig, p.2.2)) hkeepSt
  · refine IsOraclePPTOn.cond hr.fst'.fst'.snd' ?_ hm9Keep
    exact IsOraclePPTOn.cond hr.snd'.fst' hnilSt hm9Set

private theorem isOraclePPTOn_ksaPKECSPForwardHandler (suite : PSFECryptoSuite)
    {bound : ℕ → ℕ → ℕ}
    (hboundPoly : ComputableInPolyTime (fun p : ℕ × ℕ ↦ bound p.1 p.2)
      (encPair encUnary encUnary) encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encPair encKSAPKECaller
        (encPair (encPair (encPair encBool encBool) encBits) (encPair encBool encBool)))
      (encPair encBits (encPair encBool encBool))
      (fun p : KSAPKECaller × (((Bool × Bool) × List Bool) × (Bool × Bool)) ↦
        ksaPKECSPForwardHandler suite bound p.1.1.1.1 p.1.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let EReq := encPair (encPair (encPair encBool encBool) encBits) (encPair encBool encBool)
  let EIn := encPair encKSAPKECaller EReq
  let ESt := encPair encBool encBool
  have hc := ComputableInPolyTime.fst encKSAPKECaller EReq
  have hr := ComputableInPolyTime.snd encKSAPKECaller EReq
  have hmsgCSP : ComputableInPolyTime
      (fun p : KSAPKECaller × (((Bool × Bool) × List Bool) × (Bool × Bool)) ↦
        encKeyReqMsg (keyReqMsgDecoder.decode p.2.1.2))
      EIn encBits :=
    computableInPolyTime_encKeyReqDecode'.comp hr.fst'.snd'
  have hlimCSP : ComputableInPolyTime
      (fun p : KSAPKECaller × (((Bool × Bool) × List Bool) × (Bool × Bool)) ↦
        bound p.1.1.1.1 (encKeyReqMsg (keyReqMsgDecoder.decode p.2.1.2)).length)
      EIn encUnary :=
    hboundPoly.comp (hc.fst'.fst'.fst'.prod (ComputableInPolyTime.length_bits.comp hmsgCSP))
  have hqCSP := IsOraclePPTOn.query_take (input := EIn) () hmsgCSP hlimCSP
  have hpairMA : ComputableInPolyTime
      (fun p : KSAPKECaller × (((Bool × Bool) × List Bool) × (Bool × Bool)) ↦
        keyMsgDecoder.decode p.2.1.2)
      EIn encKeyMsg :=
    keyMsgDecoder.computableInPolyTime.comp hr.fst'.snd'
  have hmsgMA : ComputableInPolyTime
      (fun p : KSAPKECaller × (((Bool × Bool) × List Bool) × (Bool × Bool)) ↦
        encKeyMsg (keyMsgDecoder.decode p.2.1.2))
      EIn encBits :=
    computableInPolyTime_encKeyDecode'.comp hr.fst'.snd'
  have hct : IsOraclePPTOn (Operation := Unit) EIn encBits
      (fun p ↦ ProbOracleComp.sample
        (suite.pkeEncrypt p.1.1.1.1 p.1.1.2.1 (keyMsgDecoder.decode p.2.1.2).2)) :=
    (suite.isPPTOn_pkeEncrypt_comp hc.fst'.fst'.fst' hc.fst'.snd'.fst'
      hpairMA.snd').isOraclePPTOn
  let EMid := encPair EIn encBits
  have hmfst := ComputableInPolyTime.fst EIn encBits
  have hmsnd := ComputableInPolyTime.snd EIn encBits
  have hsignMA : IsOraclePPTOn (Operation := Unit) EMid encBits
      (fun r ↦ List.take (bound r.1.1.1.1.1 (encKeyMsg (keyMsgDecoder.decode r.1.2.1.2)).length)
        <$> ProbOracleComp.sample
          (suite.wordSig.sign r.1.1.2.2 (encKeyMsg (keyMsgDecoder.decode r.1.2.1.2)))) := by
    have hs : IsOraclePPTOn (Operation := Unit) EMid encBits
        (fun r ↦ ProbOracleComp.sample
          (suite.wordSig.sign r.1.1.2.2 (encKeyMsg (keyMsgDecoder.decode r.1.2.1.2)))) :=
      (suite.wordSig.isPPTOn_sign_comp (hc.snd'.snd'.comp hmfst)
        (hmsgMA.comp hmfst)).isOraclePPTOn
    have htake : ComputableInPolyTime
        (fun q : ((KSAPKECaller × (((Bool × Bool) × List Bool) × (Bool × Bool))) × List Bool) ×
            List Bool ↦
          List.take (bound q.1.1.1.1.1.1
            (encKeyMsg (keyMsgDecoder.decode q.1.1.2.1.2)).length) q.2)
        (encPair EMid encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.snd EMid encBits)
        (hboundPoly.comp
          (((hc.fst'.fst'.fst'.comp hmfst).comp (ComputableInPolyTime.fst EMid encBits)).prod
            (ComputableInPolyTime.length_bits.comp
              ((hmsgMA.comp hmfst).comp (ComputableInPolyTime.fst EMid encBits)))))
    exact hs.map_with htake
  have hm9Keep : IsOraclePPTOn (Operation := Unit) EIn (encPair encBits ESt)
      (fun p ↦ do
        let ct ← ProbOracleComp.sample
          (suite.pkeEncrypt p.1.1.1.1 p.1.1.2.1 (keyMsgDecoder.decode p.2.1.2).2)
        let sig ← List.take (bound p.1.1.1.1 (encKeyMsg (keyMsgDecoder.decode p.2.1.2)).length) <$>
          ProbOracleComp.sample
            (suite.wordSig.sign p.1.2.2 (encKeyMsg (keyMsgDecoder.decode p.2.1.2)))
        return (encPair encBits encBits (ct, sig), p.2.2)) :=
    hct.bind_with (by
      have hpost : ComputableInPolyTime
          (fun r : ((KSAPKECaller × (((Bool × Bool) × List Bool) × (Bool × Bool))) × List Bool) ×
              List Bool ↦
            (encPair encBits encBits (r.1.2, r.2), r.1.1.2.2))
          (encPair EMid encBits) (encPair encBits ESt) :=
        ((hmsnd.comp (ComputableInPolyTime.fst EMid encBits)).prod
          (ComputableInPolyTime.snd EMid encBits)).encoding_comp.prod
          (hr.snd'.comp (hmfst.comp (ComputableInPolyTime.fst EMid encBits)))
      simpa [bind_pure_comp] using hsignMA.map_with (f := fun r sig ↦
        (encPair encBits encBits (r.2, sig), r.1.2.2)) hpost)
  have hm9Set : IsOraclePPTOn (Operation := Unit) EIn (encPair encBits ESt)
      (fun p ↦ do
        let ct ← ProbOracleComp.sample
          (suite.pkeEncrypt p.1.1.1.1 p.1.1.2.1 (keyMsgDecoder.decode p.2.1.2).2)
        let sig ← List.take (bound p.1.1.1.1 (encKeyMsg (keyMsgDecoder.decode p.2.1.2)).length) <$>
          ProbOracleComp.sample
            (suite.wordSig.sign p.1.2.2 (encKeyMsg (keyMsgDecoder.decode p.2.1.2)))
        return (encPair encBits encBits (ct, sig), (true, p.2.2.2))) :=
    hct.bind_with (by
      have hpost : ComputableInPolyTime
          (fun r : ((KSAPKECaller × (((Bool × Bool) × List Bool) × (Bool × Bool))) × List Bool) ×
              List Bool ↦
            (encPair encBits encBits (r.1.2, r.2), (true, r.1.1.2.2.2)))
          (encPair EMid encBits) (encPair encBits ESt) :=
        ((hmsnd.comp (ComputableInPolyTime.fst EMid encBits)).prod
          (ComputableInPolyTime.snd EMid encBits)).encoding_comp.prod
          ((ComputableInPolyTime.const true).prod
            (hr.snd'.snd'.comp (hmfst.comp (ComputableInPolyTime.fst EMid encBits))))
      simpa [bind_pure_comp] using hsignMA.map_with (f := fun r sig ↦
        (encPair encBits encBits (r.2, sig), (true, r.1.2.2.2))) hpost)
  have hkeepSt : ComputableInPolyTime
      (fun r : (KSAPKECaller × (((Bool × Bool) × List Bool) × (Bool × Bool))) × List Bool ↦
        (r.2, r.1.2.2))
      (encPair EIn encBits) (encPair encBits ESt) :=
    (ComputableInPolyTime.snd EIn encBits).prod
      (hr.snd'.comp (ComputableInPolyTime.fst EIn encBits))
  have hsetCSP : ComputableInPolyTime
      (fun r : (KSAPKECaller × (((Bool × Bool) × List Bool) × (Bool × Bool))) × List Bool ↦
        (r.2, (r.1.2.2.1, true)))
      (encPair EIn encBits) (encPair encBits ESt) :=
    (ComputableInPolyTime.snd EIn encBits).prod
      ((hr.snd'.fst'.comp (ComputableInPolyTime.fst EIn encBits)).prod
        (ComputableInPolyTime.const true))
  have hnilSt : IsOraclePPTOn (Operation := Unit) EIn (encPair encBits ESt)
      (fun p ↦ return ([], p.2.2)) :=
    ((ComputableInPolyTime.const ([] : List Bool)).prod hr.snd').isOraclePPTOn
  unfold ksaPKECSPForwardHandler
  refine IsOraclePPTOn.cond hr.fst'.fst'.fst' ?_ ?_
  · refine IsOraclePPTOn.cond hr.fst'.fst'.snd' ?_ ?_
    · exact IsOraclePPTOn.cond hr.snd'.snd' hnilSt (by
        simpa [bind_pure_comp] using hqCSP.map_with
          (f := fun p sig ↦ (sig, (p.2.2.1, true))) hsetCSP)
    · simpa [bind_pure_comp] using hqCSP.map_with (f := fun p sig ↦ (sig, p.2.2)) hkeepSt
  · refine IsOraclePPTOn.cond hr.fst'.fst'.snd' ?_ hm9Keep
    exact IsOraclePPTOn.cond hr.snd'.fst' hnilSt hm9Set

/-- `ksaPKEToMAForger` preserves uniform strict oracle-PPT admissibility. -/
theorem isOraclePPT_ksaPKEToMAForger (suite : PSFECryptoSuite) {bound : ℕ → ℕ → ℕ}
    (hboundPoly : ComputableInPolyTime (fun p : ℕ × ℕ ↦ bound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    {adv : KSAAdversary} (hadv : IsKSAAdversaryPPT adv) :
    IsOraclePPT (encPair encBits encBits) (ksaPKEToMAForger suite bound adv) := by
  change IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) (encPair encBits encBits)
    (fun p : ℕ × List Bool ↦ ksaPKEToMAForger suite bound adv p.1 p.2)
  obtain ⟨ctBound, hctBoundPoly, hctBound⟩ := suite.exists_pkeEncrypt_length_bound
  have hpkg : IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits)
      (encPair encBits encBits)
      (fun p : ℕ × List Bool ↦ ProbOracleComp.sample (suite.pkeKeyGen p.1)) :=
    (suite.isPPTOn_pkeKeyGen_comp (ComputableInPolyTime.fst encUnary encBits)).isOraclePPTOn
  let EMid := encPair (encPair encUnary encBits) (encPair encBits encBits)
  have hwkg : IsOraclePPTOn (Operation := Unit) EMid (encPair encBits encBits)
      (fun p : (ℕ × List Bool) × (List Bool × List Bool) ↦
        ProbOracleComp.sample (suite.wordSig.keyGen p.1.1)) :=
    (suite.wordSig.isPPTOn_keyGen_comp
      ((ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits)
          (encPair encBits encBits)))).isOraclePPTOn
  let ESt := encPair encBool encBool
  have hcfst := ComputableInPolyTime.fst (encPair (encPair encUnary encBits)
    (encPair encBits encBits)) (encPair encBits encBits)
  have hcsnd := ComputableInPolyTime.snd (encPair (encPair encUnary encBits)
    (encPair encBits encBits)) (encPair encBits encBits)
  have hprep : ComputableInPolyTime
      (fun c : KSAPKECaller ↦
        (c.1.1.1, encPair encBits (encPair encBits encBits) (c.1.2.1, (c.1.1.2, c.2.1))))
      encKSAPKECaller (encPair encUnary encBits) :=
    hcfst.fst'.fst'.prod
      (hcfst.snd'.fst'.prod (hcfst.fst'.snd'.prod hcsnd.fst')).encoding_comp
  have hres : ComputableInPolyTime
      (fun pair : KSAPKECaller × List Bool ↦
        ctBound pair.1.1.1.1 pair.1.1.2.1.length (keyMsgDecoder.decode pair.2).2.length +
          ctBound pair.1.1.1.1 pair.1.1.2.1.length (keyMsgDecoder.decode pair.2).2.length +
          bound pair.1.1.1.1 (encKeyMsg (keyMsgDecoder.decode pair.2)).length + 1 +
          bound pair.1.1.1.1 (encKeyReqMsg (keyReqMsgDecoder.decode pair.2)).length)
      (encPair encKSAPKECaller encBits) encUnary := by
    have hp := ComputableInPolyTime.fst encKSAPKECaller encBits
    have hq := ComputableInPolyTime.snd encKSAPKECaller encBits
    have hctb : ComputableInPolyTime
        (fun pair : KSAPKECaller × List Bool ↦
          ctBound pair.1.1.1.1 pair.1.1.2.1.length (keyMsgDecoder.decode pair.2).2.length)
        (encPair encKSAPKECaller encBits) encUnary :=
      hctBoundPoly.comp ((hcfst.fst'.fst'.comp hp).prod
        ((ComputableInPolyTime.length_bits.comp (hcfst.snd'.fst'.comp hp)).prod
          (ComputableInPolyTime.length_bits.comp
            (keyMsgDecoder.computableInPolyTime.comp hq).snd')))
    have hma : ComputableInPolyTime
        (fun pair : KSAPKECaller × List Bool ↦
          bound pair.1.1.1.1 (encKeyMsg (keyMsgDecoder.decode pair.2)).length)
        (encPair encKSAPKECaller encBits) encUnary :=
      hboundPoly.comp ((hcfst.fst'.fst'.comp hp).prod
        (ComputableInPolyTime.length_bits.comp (computableInPolyTime_encKeyDecode'.comp hq)))
    have hcsp : ComputableInPolyTime
        (fun pair : KSAPKECaller × List Bool ↦
          bound pair.1.1.1.1 (encKeyReqMsg (keyReqMsgDecoder.decode pair.2)).length)
        (encPair encKSAPKECaller encBits) encUnary :=
      hboundPoly.comp ((hcfst.fst'.fst'.comp hp).prod
        (ComputableInPolyTime.length_bits.comp (computableInPolyTime_encKeyReqDecode'.comp hq)))
    exact ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_add.comp (hctb.prod hctb)).prod hma)).prod
          (ComputableInPolyTime.const 1))).prod hcsp)
  have hrun := hadv.run_interpret_preprocess_open
    (input := encKSAPKECaller) (operationEncoding := encPair encBool encBool)
    (stateEncoding := ESt)
    (prepare := fun c ↦
      (c.1.1.1, encPair encBits (encPair encBits encBits) (c.1.2.1, (c.1.1.2, c.2.1))))
    (initial := fun _ ↦ (false, false))
    (handler := fun c req st ↦
      ksaPKEMAForwardHandler suite bound c.1.1.1 c.1.2.1 c.2.2 req st)
    (resources := fun c req ↦
      ctBound c.1.1.1 c.1.2.1.length (keyMsgDecoder.decode req).2.length +
        ctBound c.1.1.1 c.1.2.1.length (keyMsgDecoder.decode req).2.length +
        bound c.1.1.1 (encKeyMsg (keyMsgDecoder.decode req)).length + 1 +
        bound c.1.1.1 (encKeyReqMsg (keyReqMsgDecoder.decode req)).length)
    hprep (isOraclePPTOn_ksaPKEMAForwardHandler suite hboundPoly)
    (ComputableInPolyTime.const (false, false)) (fun _ _ ↦ True) (fun _ ↦ trivial) hres
    (fun c req st _ result hresult ↦ by
      dsimp only [ksaPKEMAForwardHandler] at hresult
      split_ifs at hresult
      · obtain rfl : result = ([], st) := by simpa using hresult
        refine ⟨trivial, Nat.zero_le _, ?_⟩
        rw [length_encPair_bool' _ st]
        exact Nat.le_add_right _ _
      · rw [bind_pure_comp] at hresult
        obtain ⟨sig, hsig, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
        obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
        refine ⟨trivial, (List.length_take_le _ _).trans (by omega), ?_⟩
        rw [length_encPair_bool' _ st]
        exact Nat.le_add_right _ _
      · rw [bind_pure_comp] at hresult
        obtain ⟨sig, hsig, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
        obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
        exact ⟨trivial, (List.length_take_le _ _).trans (by omega), Nat.le_add_right _ _⟩
      · obtain rfl : result = ([], st) := by simpa using hresult
        refine ⟨trivial, Nat.zero_le _, ?_⟩
        rw [length_encPair_bool' _ st]
        exact Nat.le_add_right _ _
      · obtain ⟨ct, hct, hres'⟩ := OracleComp.mem_supportWith_bind_iff.mp hresult
        change ct ∈ OracleComp.support (ProbOracleComp.sample _) at hct
        rw [ProbOracleComp.support_sample] at hct
        obtain ⟨sig, hsig, hres''⟩ := OracleComp.mem_supportWith_bind_iff.mp hres'
        obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
        have hpure : result = (encPair encBits encBits (ct,
            List.take (bound c.1.1.1 (encKeyMsg (keyMsgDecoder.decode req.2)).length) raw),
            (true, st.2)) := by
          simpa using hres''
        rw [hpure]
        have hctLen := hctBound c.1.1.1 c.1.2.1 (keyMsgDecoder.decode req.2).2 ct hct
        have hsigLen := List.length_take_le
          (bound c.1.1.1 (encKeyMsg (keyMsgDecoder.decode req.2)).length) raw
        refine ⟨trivial, ?_, ?_⟩
        · rw [length_encPair, encBits_apply, encBits_apply]
          dsimp only
          omega
        · rw [length_encPair_bool' _ st]
          exact Nat.le_add_right _ _
      · obtain ⟨ct, hct, hres'⟩ := OracleComp.mem_supportWith_bind_iff.mp hresult
        change ct ∈ OracleComp.support (ProbOracleComp.sample _) at hct
        rw [ProbOracleComp.support_sample] at hct
        obtain ⟨sig, hsig, hres''⟩ := OracleComp.mem_supportWith_bind_iff.mp hres'
        obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
        have hpure : result = (encPair encBits encBits (ct,
            List.take (bound c.1.1.1 (encKeyMsg (keyMsgDecoder.decode req.2)).length) raw),
            st) := by
          simpa using hres''
        rw [hpure]
        have hctLen := hctBound c.1.1.1 c.1.2.1 (keyMsgDecoder.decode req.2).2 ct hct
        have hsigLen := List.length_take_le
          (bound c.1.1.1 (encKeyMsg (keyMsgDecoder.decode req.2)).length) raw
        refine ⟨trivial, ?_, Nat.le_add_right _ _⟩
        rw [length_encPair, encBits_apply, encBits_apply]
        dsimp only
        omega)
  let EOut := encPair encKSAOutput ESt
  have hdec : ComputableInPolyTime
      (fun r : KSAPKECaller × (KSAOutput × (Bool × Bool)) ↦
        (suite.pkeDecrypt r.1.1.1.1 r.1.1.2.2 r.2.1.1.1.2).getD [])
      (encPair encKSAPKECaller EOut) encBits :=
    (suite.computableInPolyTime_pkeDecrypt_comp
      (hcfst.fst'.fst'.comp (ComputableInPolyTime.fst encKSAPKECaller EOut))
      (hcfst.snd'.snd'.comp (ComputableInPolyTime.fst encKSAPKECaller EOut))
      ((ComputableInPolyTime.snd encKSAPKECaller EOut).fst'.fst'.fst'.snd')).optionGetDWithInput
      (ComputableInPolyTime.const ([] : List Bool))
  have hpost : ComputableInPolyTime
      (fun r : KSAPKECaller × (KSAOutput × (Bool × Bool)) ↦
        (encKeyMsg (r.2.1.1.1.1,
          (suite.pkeDecrypt r.1.1.1.1 r.1.1.2.2 r.2.1.1.1.2).getD []), r.2.1.1.2))
      (encPair encKSAPKECaller EOut) (encPair encBits encBits) :=
    (((ComputableInPolyTime.snd encKSAPKECaller EOut).fst'.fst'.fst'.fst'.prod
        hdec).encoding_comp).prod
      (ComputableInPolyTime.snd encKSAPKECaller EOut).fst'.fst'.snd'
  have hbody : IsOraclePPTOn (Operation := Unit) encKSAPKECaller (encPair encBits encBits)
      (fun c : KSAPKECaller ↦ do
        let (out, _) ← (OracleComp.interpret
          (OracleComp.sumHandler
            (fun j ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
            (ksaPKEMAForwardHandler suite bound c.1.1.1 c.1.2.1 c.2.2))
          (adv c.1.1.1 (encPair encBits (encPair encBits encBits)
            (c.1.2.1, (c.1.1.2, c.2.1))))).run (false, false)
        let sk' := (suite.pkeDecrypt c.1.1.1 c.1.2.2 out.1.1.2).getD []
        return (encKeyMsg (out.1.1.1, sk'), out.1.2)) :=
    hrun.bind_with (hpost.isOraclePPTOn (Operation := Unit))
  unfold ksaPKEToMAForger
  exact hpkg.bind_with (hwkg.bind_with (by simpa [bind_assoc] using hbody))

/-- `ksaPKEToCSPForger` preserves uniform strict oracle-PPT admissibility. -/
theorem isOraclePPT_ksaPKEToCSPForger (suite : PSFECryptoSuite) {bound : ℕ → ℕ → ℕ}
    (hboundPoly : ComputableInPolyTime (fun p : ℕ × ℕ ↦ bound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    {adv : KSAAdversary} (hadv : IsKSAAdversaryPPT adv) :
    IsOraclePPT (encPair encBits encBits) (ksaPKEToCSPForger suite bound adv) := by
  change IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) (encPair encBits encBits)
    (fun p : ℕ × List Bool ↦ ksaPKEToCSPForger suite bound adv p.1 p.2)
  obtain ⟨ctBound, hctBoundPoly, hctBound⟩ := suite.exists_pkeEncrypt_length_bound
  have hpkg : IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits)
      (encPair encBits encBits)
      (fun p : ℕ × List Bool ↦ ProbOracleComp.sample (suite.pkeKeyGen p.1)) :=
    (suite.isPPTOn_pkeKeyGen_comp (ComputableInPolyTime.fst encUnary encBits)).isOraclePPTOn
  let EMid := encPair (encPair encUnary encBits) (encPair encBits encBits)
  have hwkg : IsOraclePPTOn (Operation := Unit) EMid (encPair encBits encBits)
      (fun p : (ℕ × List Bool) × (List Bool × List Bool) ↦
        ProbOracleComp.sample (suite.wordSig.keyGen p.1.1)) :=
    (suite.wordSig.isPPTOn_keyGen_comp
      ((ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits)
          (encPair encBits encBits)))).isOraclePPTOn
  let ESt := encPair encBool encBool
  have hcfst := ComputableInPolyTime.fst (encPair (encPair encUnary encBits)
    (encPair encBits encBits)) (encPair encBits encBits)
  have hcsnd := ComputableInPolyTime.snd (encPair (encPair encUnary encBits)
    (encPair encBits encBits)) (encPair encBits encBits)
  have hprep : ComputableInPolyTime
      (fun c : KSAPKECaller ↦
        (c.1.1.1, encPair encBits (encPair encBits encBits) (c.1.2.1, (c.2.1, c.1.1.2))))
      encKSAPKECaller (encPair encUnary encBits) :=
    hcfst.fst'.fst'.prod
      (hcfst.snd'.fst'.prod (hcsnd.fst'.prod hcfst.fst'.snd')).encoding_comp
  have hres : ComputableInPolyTime
      (fun pair : KSAPKECaller × List Bool ↦
        ctBound pair.1.1.1.1 pair.1.1.2.1.length (keyMsgDecoder.decode pair.2).2.length +
          ctBound pair.1.1.1.1 pair.1.1.2.1.length (keyMsgDecoder.decode pair.2).2.length +
          bound pair.1.1.1.1 (encKeyMsg (keyMsgDecoder.decode pair.2)).length + 1 +
          bound pair.1.1.1.1 (encKeyReqMsg (keyReqMsgDecoder.decode pair.2)).length)
      (encPair encKSAPKECaller encBits) encUnary := by
    have hp := ComputableInPolyTime.fst encKSAPKECaller encBits
    have hq := ComputableInPolyTime.snd encKSAPKECaller encBits
    have hctb : ComputableInPolyTime
        (fun pair : KSAPKECaller × List Bool ↦
          ctBound pair.1.1.1.1 pair.1.1.2.1.length (keyMsgDecoder.decode pair.2).2.length)
        (encPair encKSAPKECaller encBits) encUnary :=
      hctBoundPoly.comp ((hcfst.fst'.fst'.comp hp).prod
        ((ComputableInPolyTime.length_bits.comp (hcfst.snd'.fst'.comp hp)).prod
          (ComputableInPolyTime.length_bits.comp
            (keyMsgDecoder.computableInPolyTime.comp hq).snd')))
    have hma : ComputableInPolyTime
        (fun pair : KSAPKECaller × List Bool ↦
          bound pair.1.1.1.1 (encKeyMsg (keyMsgDecoder.decode pair.2)).length)
        (encPair encKSAPKECaller encBits) encUnary :=
      hboundPoly.comp ((hcfst.fst'.fst'.comp hp).prod
        (ComputableInPolyTime.length_bits.comp (computableInPolyTime_encKeyDecode'.comp hq)))
    have hcsp : ComputableInPolyTime
        (fun pair : KSAPKECaller × List Bool ↦
          bound pair.1.1.1.1 (encKeyReqMsg (keyReqMsgDecoder.decode pair.2)).length)
        (encPair encKSAPKECaller encBits) encUnary :=
      hboundPoly.comp ((hcfst.fst'.fst'.comp hp).prod
        (ComputableInPolyTime.length_bits.comp (computableInPolyTime_encKeyReqDecode'.comp hq)))
    exact ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_add.comp (hctb.prod hctb)).prod hma)).prod
          (ComputableInPolyTime.const 1))).prod hcsp)
  have hrun := hadv.run_interpret_preprocess_open
    (input := encKSAPKECaller) (operationEncoding := encPair encBool encBool)
    (stateEncoding := ESt)
    (prepare := fun c ↦
      (c.1.1.1, encPair encBits (encPair encBits encBits) (c.1.2.1, (c.2.1, c.1.1.2))))
    (initial := fun _ ↦ (false, false))
    (handler := fun c req st ↦
      ksaPKECSPForwardHandler suite bound c.1.1.1 c.1.2.1 c.2.2 req st)
    (resources := fun c req ↦
      ctBound c.1.1.1 c.1.2.1.length (keyMsgDecoder.decode req).2.length +
        ctBound c.1.1.1 c.1.2.1.length (keyMsgDecoder.decode req).2.length +
        bound c.1.1.1 (encKeyMsg (keyMsgDecoder.decode req)).length + 1 +
        bound c.1.1.1 (encKeyReqMsg (keyReqMsgDecoder.decode req)).length)
    hprep (isOraclePPTOn_ksaPKECSPForwardHandler suite hboundPoly)
    (ComputableInPolyTime.const (false, false)) (fun _ _ ↦ True) (fun _ ↦ trivial) hres
    (fun c req st _ result hresult ↦ by
      dsimp only [ksaPKECSPForwardHandler] at hresult
      split_ifs at hresult
      · obtain rfl : result = ([], st) := by simpa using hresult
        refine ⟨trivial, Nat.zero_le _, ?_⟩
        rw [length_encPair_bool' _ st]
        exact Nat.le_add_right _ _
      · rw [bind_pure_comp] at hresult
        obtain ⟨sig, hsig, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
        obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
        refine ⟨trivial, (List.length_take_le _ _).trans (by omega), ?_⟩
        rw [length_encPair_bool' _ st]
        exact Nat.le_add_right _ _
      · rw [bind_pure_comp] at hresult
        obtain ⟨sig, hsig, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
        obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
        exact ⟨trivial, (List.length_take_le _ _).trans (by omega), Nat.le_add_right _ _⟩
      · obtain rfl : result = ([], st) := by simpa using hresult
        refine ⟨trivial, Nat.zero_le _, ?_⟩
        rw [length_encPair_bool' _ st]
        exact Nat.le_add_right _ _
      · obtain ⟨ct, hct, hres'⟩ := OracleComp.mem_supportWith_bind_iff.mp hresult
        change ct ∈ OracleComp.support (ProbOracleComp.sample _) at hct
        rw [ProbOracleComp.support_sample] at hct
        obtain ⟨sig, hsig, hres''⟩ := OracleComp.mem_supportWith_bind_iff.mp hres'
        obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
        have hpure : result = (encPair encBits encBits (ct,
            List.take (bound c.1.1.1 (encKeyMsg (keyMsgDecoder.decode req.2)).length) raw),
            (true, st.2)) := by
          simpa using hres''
        rw [hpure]
        have hctLen := hctBound c.1.1.1 c.1.2.1 (keyMsgDecoder.decode req.2).2 ct hct
        have hsigLen := List.length_take_le
          (bound c.1.1.1 (encKeyMsg (keyMsgDecoder.decode req.2)).length) raw
        refine ⟨trivial, ?_, ?_⟩
        · rw [length_encPair, encBits_apply, encBits_apply]
          dsimp only
          omega
        · rw [length_encPair_bool' _ st]
          exact Nat.le_add_right _ _
      · obtain ⟨ct, hct, hres'⟩ := OracleComp.mem_supportWith_bind_iff.mp hresult
        change ct ∈ OracleComp.support (ProbOracleComp.sample _) at hct
        rw [ProbOracleComp.support_sample] at hct
        obtain ⟨sig, hsig, hres''⟩ := OracleComp.mem_supportWith_bind_iff.mp hres'
        obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
        have hpure : result = (encPair encBits encBits (ct,
            List.take (bound c.1.1.1 (encKeyMsg (keyMsgDecoder.decode req.2)).length) raw),
            st) := by
          simpa using hres''
        rw [hpure]
        have hctLen := hctBound c.1.1.1 c.1.2.1 (keyMsgDecoder.decode req.2).2 ct hct
        have hsigLen := List.length_take_le
          (bound c.1.1.1 (encKeyMsg (keyMsgDecoder.decode req.2)).length) raw
        refine ⟨trivial, ?_, Nat.le_add_right _ _⟩
        rw [length_encPair, encBits_apply, encBits_apply]
        dsimp only
        omega)
  let EOut := encPair encKSAOutput ESt
  have hpost : ComputableInPolyTime
      (fun r : KSAPKECaller × (KSAOutput × (Bool × Bool)) ↦
        (encKeyReqMsg r.2.1.2.1, r.2.1.2.2))
      (encPair encKSAPKECaller EOut) (encPair encBits encBits) :=
    ((ComputableInPolyTime.snd encKSAPKECaller EOut).fst'.snd'.fst'.encoding_comp).prod
      (ComputableInPolyTime.snd encKSAPKECaller EOut).fst'.snd'.snd'
  have hbody : IsOraclePPTOn (Operation := Unit) encKSAPKECaller (encPair encBits encBits)
      (fun c : KSAPKECaller ↦ do
        let (out, _) ← (OracleComp.interpret
          (OracleComp.sumHandler
            (fun j ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
            (ksaPKECSPForwardHandler suite bound c.1.1.1 c.1.2.1 c.2.2))
          (adv c.1.1.1 (encPair encBits (encPair encBits encBits)
            (c.1.2.1, (c.2.1, c.1.1.2))))).run (false, false)
        return (encKeyReqMsg out.2.1, out.2.2)) :=
    hrun.bind_with (hpost.isOraclePPTOn (Operation := Unit))
  unfold ksaPKEToCSPForger
  exact hpkg.bind_with (hwkg.bind_with (by simpa [bind_assoc] using hbody))

private theorem eval_run_ksaPKEMAForwardHandler (suite : PSFECryptoSuite)
    {bound : ℕ → ℕ → ℕ} {n : ℕ} {pkA skMA skCSP : List Bool}
    (hboundMA : ∀ msg sig, sig ∈ (ProbComp.eval (suite.wordSig.sign skMA msg)).support →
      sig.length ≤ bound n msg.length)
    (hboundCSP : ∀ msg sig, sig ∈ (ProbComp.eval (suite.wordSig.sign skCSP msg)).support →
      sig.length ≤ bound n msg.length)
    {α : Type} (program : WordOracleComp (Bool × Bool) α) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifOracle j))
        (fun q state ↦ ProbComp.eval (suite.wordSig.signingOracle skMA q state)))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun j ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
          (ksaPKEMAForwardHandler suite bound n pkA skCSP))
        program).run (false, false))).run [] =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifFin j))
          (ksaPKEOracle suite n pkA skMA skCSP))
        program).run ([], []))).map
          (fun r ↦ ((r.1, (r.2.1.any Prod.fst, r.2.2.any Prod.fst)),
            r.2.1.map (fun p ↦ encKeyMsg p.2))) := by
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.run_interpret_run_interpret]
  have hsim := ProbOracleComp.run_interpret_map_state
    (oracle := fun (q : (Bool × Bool) × List Bool) (logs : KSALogs) ↦
      ProbComp.eval (ksaPKEOracle suite n pkA skMA skCSP q logs))
    (oracle' := fun (q : (Bool × Bool) × List Bool) (state : (Bool × Bool) × List (List Bool)) ↦
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifOracle j))
          (fun q state ↦ ProbComp.eval (suite.wordSig.signingOracle skMA q state)))
        ((ksaPKEMAForwardHandler suite bound n pkA skCSP q).run state.1)).run state.2).map
          (fun result ↦ (result.1.1, result.1.2, result.2)))
    (represent := fun logs : KSALogs ↦
      ((logs.1.any Prod.fst, logs.2.any Prod.fst), logs.1.map (fun p ↦ encKeyMsg p.2)))
    (step := by
      rintro ⟨⟨isCSP, isCurr⟩, req⟩ ⟨maLog, cspLog⟩
      change PMF.map
          (fun x ↦ (x.1, (x.2.1.any Prod.fst, x.2.2.any Prod.fst),
            x.2.1.map (fun p ↦ encKeyMsg p.2)))
          (ProbComp.eval
            (ksaPKEOracle suite n pkA skMA skCSP ((isCSP, isCurr), req) (maLog, cspLog))) =
        PMF.map (fun result ↦ (result.1.1, result.1.2, result.2))
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifOracle j))
              (fun q state ↦ ProbComp.eval (suite.wordSig.signingOracle skMA q state)))
            (ksaPKEMAForwardHandler suite bound n pkA skCSP ((isCSP, isCurr), req)
              (maLog.any Prod.fst, cspLog.any Prod.fst))).run
              (maLog.map (fun p ↦ encKeyMsg p.2)))
      cases isCSP <;> cases isCurr
      · simp only [ksaPKEOracle, ksaPKEMAForwardHandler, Bool.false_eq_true, ↓reduceIte,
          OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.run_interpret_sample,
          ProbOracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind,
          StateT.run_map, StateT.run_pure]
        simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
          SignatureScheme.signingOracleOn, ↓reduceIte, List.any_cons, Bool.false_or, List.map_cons,
          pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun ct _ ↦ ?_
        refine PMF.bind_congr_on_support _ _ _ fun sig hsig ↦ ?_
        rw [List.take_of_length_le (hboundMA _ sig hsig)]
      · cases hcurr : maLog.any Prod.fst
        · simp only [ksaPKEOracle, ksaPKEMAForwardHandler, hcurr, Bool.false_eq_true, ↓reduceIte,
            OracleComp.interpret_bind, OracleComp.interpret_map,
            ProbOracleComp.run_interpret_sample, ProbOracleComp.interpret_query,
            OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
          simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
            SignatureScheme.signingOracleOn, ↓reduceIte, List.any_cons, Bool.true_or,
            List.map_cons, pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun ct _ ↦ ?_
          refine PMF.bind_congr_on_support _ _ _ fun sig hsig ↦ ?_
          rw [List.take_of_length_le (hboundMA _ sig hsig)]
        · simp only [ksaPKEOracle, ksaPKEMAForwardHandler, hcurr, Bool.false_eq_true, ↓reduceIte,
            OracleComp.interpret_pure, StateT.run_pure]
          simp only [hcurr, pmf_norm]
      · simp only [ksaPKEOracle, ksaPKEMAForwardHandler, Bool.false_eq_true, ↓reduceIte,
          OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.run_interpret_sample,
          OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
        simp only [List.any_cons, Bool.false_or, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun sig hsig ↦ ?_
        rw [List.take_of_length_le (hboundCSP _ sig hsig)]
      · cases hcurr : cspLog.any Prod.fst
        · simp only [ksaPKEOracle, ksaPKEMAForwardHandler, hcurr, Bool.false_eq_true, ↓reduceIte,
            OracleComp.interpret_bind, OracleComp.interpret_map,
            ProbOracleComp.run_interpret_sample, OracleComp.interpret_pure, StateT.run_bind,
            StateT.run_map, StateT.run_pure]
          simp only [List.any_cons, Bool.true_or, pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun sig hsig ↦ ?_
          rw [List.take_of_length_le (hboundCSP _ sig hsig)]
        · simp only [ksaPKEOracle, ksaPKEMAForwardHandler, hcurr, ↓reduceIte,
            OracleComp.interpret_pure, StateT.run_pure]
          simp only [hcurr, pmf_norm])
    program ([], [])
  rw [show ((([] : List (Bool × (ℕ × List Bool))).any Prod.fst,
      ([] : List (Bool × (ℕ × (List Bool × List Bool)))).any Prod.fst),
      ([] : List (Bool × (ℕ × List Bool))).map (fun p ↦ encKeyMsg p.2)) =
    ((false, false), []) from rfl] at hsim
  rw [← hsim, PMF.map_comp]
  rfl

private theorem eval_run_ksaPKECSPForwardHandler (suite : PSFECryptoSuite)
    {bound : ℕ → ℕ → ℕ} {n : ℕ} {pkA skMA skCSP : List Bool}
    (hboundMA : ∀ msg sig, sig ∈ (ProbComp.eval (suite.wordSig.sign skMA msg)).support →
      sig.length ≤ bound n msg.length)
    (hboundCSP : ∀ msg sig, sig ∈ (ProbComp.eval (suite.wordSig.sign skCSP msg)).support →
      sig.length ≤ bound n msg.length)
    {α : Type} (program : WordOracleComp (Bool × Bool) α) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifOracle j))
        (fun q state ↦ ProbComp.eval (suite.wordSig.signingOracle skCSP q state)))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun j ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
          (ksaPKECSPForwardHandler suite bound n pkA skMA))
        program).run (false, false))).run [] =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifFin j))
          (ksaPKEOracle suite n pkA skMA skCSP))
        program).run ([], []))).map
          (fun r ↦ ((r.1, (r.2.1.any Prod.fst, r.2.2.any Prod.fst)),
            r.2.2.map (fun p ↦ encKeyReqMsg p.2))) := by
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.run_interpret_run_interpret]
  have hsim := ProbOracleComp.run_interpret_map_state
    (oracle := fun (q : (Bool × Bool) × List Bool) (logs : KSALogs) ↦
      ProbComp.eval (ksaPKEOracle suite n pkA skMA skCSP q logs))
    (oracle' := fun (q : (Bool × Bool) × List Bool) (state : (Bool × Bool) × List (List Bool)) ↦
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifOracle j))
          (fun q state ↦ ProbComp.eval (suite.wordSig.signingOracle skCSP q state)))
        ((ksaPKECSPForwardHandler suite bound n pkA skMA q).run state.1)).run state.2).map
          (fun result ↦ (result.1.1, result.1.2, result.2)))
    (represent := fun logs : KSALogs ↦
      ((logs.1.any Prod.fst, logs.2.any Prod.fst), logs.2.map (fun p ↦ encKeyReqMsg p.2)))
    (step := by
      rintro ⟨⟨isCSP, isCurr⟩, req⟩ ⟨maLog, cspLog⟩
      change PMF.map
          (fun x ↦ (x.1, (x.2.1.any Prod.fst, x.2.2.any Prod.fst),
            x.2.2.map (fun p ↦ encKeyReqMsg p.2)))
          (ProbComp.eval
            (ksaPKEOracle suite n pkA skMA skCSP ((isCSP, isCurr), req) (maLog, cspLog))) =
        PMF.map (fun result ↦ (result.1.1, result.1.2, result.2))
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifOracle j))
              (fun q state ↦ ProbComp.eval (suite.wordSig.signingOracle skCSP q state)))
            (ksaPKECSPForwardHandler suite bound n pkA skMA ((isCSP, isCurr), req)
              (maLog.any Prod.fst, cspLog.any Prod.fst))).run
              (cspLog.map (fun p ↦ encKeyReqMsg p.2)))
      cases isCSP <;> cases isCurr
      · simp only [ksaPKEOracle, ksaPKECSPForwardHandler, Bool.false_eq_true, ↓reduceIte,
          OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.run_interpret_sample,
          OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
        simp only [List.any_cons, Bool.false_or, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun ct _ ↦ ?_
        refine PMF.bind_congr_on_support _ _ _ fun sig hsig ↦ ?_
        rw [List.take_of_length_le (hboundMA _ sig hsig)]
      · cases hcurr : maLog.any Prod.fst
        · simp only [ksaPKEOracle, ksaPKECSPForwardHandler, hcurr, Bool.false_eq_true, ↓reduceIte,
            OracleComp.interpret_bind, OracleComp.interpret_map,
            ProbOracleComp.run_interpret_sample, OracleComp.interpret_pure, StateT.run_bind,
            StateT.run_map, StateT.run_pure]
          simp only [List.any_cons, Bool.true_or, pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun ct _ ↦ ?_
          refine PMF.bind_congr_on_support _ _ _ fun sig hsig ↦ ?_
          rw [List.take_of_length_le (hboundMA _ sig hsig)]
        · simp only [ksaPKEOracle, ksaPKECSPForwardHandler, hcurr, Bool.false_eq_true, ↓reduceIte,
            OracleComp.interpret_pure, StateT.run_pure]
          simp only [hcurr, pmf_norm]
      · simp only [ksaPKEOracle, ksaPKECSPForwardHandler, Bool.false_eq_true, ↓reduceIte,
          OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
          OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
        simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
          SignatureScheme.signingOracleOn, ↓reduceIte, List.any_cons, Bool.false_or, List.map_cons,
          pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun sig hsig ↦ ?_
        rw [List.take_of_length_le (hboundCSP _ sig hsig)]
      · cases hcurr : cspLog.any Prod.fst
        · simp only [ksaPKEOracle, ksaPKECSPForwardHandler, hcurr, Bool.false_eq_true, ↓reduceIte,
            OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
            OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
          simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
            SignatureScheme.signingOracleOn, ↓reduceIte, List.any_cons, Bool.true_or,
            List.map_cons, pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun sig hsig ↦ ?_
          rw [List.take_of_length_le (hboundCSP _ sig hsig)]
        · simp only [ksaPKEOracle, ksaPKECSPForwardHandler, hcurr, ↓reduceIte,
            OracleComp.interpret_pure, StateT.run_pure]
          simp only [hcurr, pmf_norm])
    program ([], [])
  rw [show ((([] : List (Bool × (ℕ × List Bool))).any Prod.fst,
      ([] : List (Bool × (ℕ × (List Bool × List Bool)))).any Prod.fst),
      ([] : List (Bool × (ℕ × (List Bool × List Bool)))).map (fun p ↦ encKeyReqMsg p.2)) =
    ((false, false), []) from rfl] at hsim
  rw [← hsim, PMF.map_comp]
  rfl

/-- Two-channel union bound for Proposition 2 with `pk_A` encryption on `m₉` (`main.tex:503,
588-607`): any `KSAAdversary` succeeds in `ksaPKEGame` at most as often as `ksaPKEToMAForger`
plus `ksaPKEToCSPForger` win `suite.wordSig.eufCmaGame`. -/
theorem succProbability_ksaPKEGame_le_add (suite : PSFECryptoSuite)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ∀ n, ∀ keys ∈ (ProbComp.eval (suite.wordSig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (suite.wordSig.sign keys.2 msg)).support →
        sig.length ≤ bound n msg.length)
    (adv : KSAAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval (ksaPKEGame suite adv n)) ≤
      Game.succProbability
        (ProbComp.eval (suite.wordSig.eufCmaGame (ksaPKEToMAForger suite bound adv) n)) +
      Game.succProbability
        (ProbComp.eval (suite.wordSig.eufCmaGame (ksaPKEToCSPForger suite bound adv) n)) := by
  let runDist (aKeys maKeys cspKeys : List Bool × List Bool) :=
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun j ↦ StateT.lift (ProbComp.unifFin j))
        (ksaPKEOracle suite n aKeys.1 maKeys.2 cspKeys.2))
      (adv n (encPair encBits (encPair encBits encBits)
        (aKeys.1, (maKeys.1, cspKeys.1))))).run ([], []))
  have hma :
      ProbComp.eval (suite.wordSig.eufCmaGame (ksaPKEToMAForger suite bound adv) n) =
        (ProbComp.eval (suite.pkeKeyGen n)).bind fun aKeys ↦
          (ProbComp.eval (suite.wordSig.keyGen n)).bind fun maKeys ↦
            (ProbComp.eval (suite.wordSig.keyGen n)).bind fun cspKeys ↦
              (runDist aKeys maKeys cspKeys).bind fun out ↦
                let sk' := (suite.pkeDecrypt n aKeys.2 out.1.1.1.2).getD []
                PMF.pure (!(out.2.1.map (fun p ↦ encKeyMsg p.2)).contains
                  (encKeyMsg (out.1.1.1.1, sk')) &&
                  suite.wordSig.verify maKeys.1 (encKeyMsg (out.1.1.1.1, sk')) out.1.1.2) := by
    simp only [WordSignatureScheme.eufCmaGame, ksaPKEToMAForger,
      ProbOracleComp.eval_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
      ProbOracleComp.run_interpret_sample, OracleComp.interpret_pure, StateT.run_pure, pmf_norm]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun aKeys _ ↦ ?_
    refine PMF.bind_congr_on_support _ _ _ fun maKeys hMA ↦ ?_
    refine PMF.bind_congr_on_support _ _ _ fun cspKeys hCSP ↦ ?_
    rw [eval_run_ksaPKEMAForwardHandler suite (hbound n maKeys hMA) (hbound n cspKeys hCSP)]
    simp only [pmf_norm]
    rfl
  have hcsp :
      ProbComp.eval (suite.wordSig.eufCmaGame (ksaPKEToCSPForger suite bound adv) n) =
        (ProbComp.eval (suite.pkeKeyGen n)).bind fun aKeys ↦
          (ProbComp.eval (suite.wordSig.keyGen n)).bind fun maKeys ↦
            (ProbComp.eval (suite.wordSig.keyGen n)).bind fun cspKeys ↦
              (runDist aKeys maKeys cspKeys).bind fun out ↦
                PMF.pure (!(out.2.2.map (fun p ↦ encKeyReqMsg p.2)).contains
                  (encKeyReqMsg out.1.2.1) &&
                  suite.wordSig.verify cspKeys.1 (encKeyReqMsg out.1.2.1) out.1.2.2) := by
    simp only [WordSignatureScheme.eufCmaGame, ksaPKEToCSPForger,
      ProbOracleComp.eval_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
      ProbOracleComp.run_interpret_sample, OracleComp.interpret_pure, StateT.run_pure, pmf_norm]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun aKeys _ ↦ ?_
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun maKeys hMA ↦ ?_
    refine PMF.bind_congr_on_support _ _ _ fun cspKeys hCSP ↦ ?_
    rw [eval_run_ksaPKECSPForwardHandler suite (hbound n maKeys hMA) (hbound n cspKeys hCSP)]
    simp only [pmf_norm]
    rfl
  have hgame : ProbComp.eval (ksaPKEGame suite adv n) =
      (ProbComp.eval (suite.pkeKeyGen n)).bind fun aKeys ↦
        (ProbComp.eval (suite.wordSig.keyGen n)).bind fun maKeys ↦
          (ProbComp.eval (suite.wordSig.keyGen n)).bind fun cspKeys ↦
            (runDist aKeys maKeys cspKeys).bind fun out ↦
              PMF.pure (ksaPKEAccepts suite n aKeys.2 maKeys.1 cspKeys.1 out.2 out.1) := by
    simp only [ksaPKEGame, pmf_norm]
    rfl
  have hkey : ProbComp.eval (ksaPKEGame suite adv n) true ≤
      ProbComp.eval (suite.wordSig.eufCmaGame (ksaPKEToMAForger suite bound adv) n) true +
        ProbComp.eval (suite.wordSig.eufCmaGame (ksaPKEToCSPForger suite bound adv) n) true := by
    rw [hgame, hma, hcsp]
    refine PMF.bind_apply_le_add_on_support _ true fun aKeys _ ↦ ?_
    refine PMF.bind_apply_le_add_on_support _ true fun maKeys _ ↦ ?_
    refine PMF.bind_apply_le_add_on_support _ true fun cspKeys _ ↦ ?_
    refine PMF.bind_apply_le_add_on_support _ true fun ⟨out, logs⟩ _ ↦ ?_
    dsimp only
    cases hwin : ksaPKEAccepts suite n aKeys.2 maKeys.1 cspKeys.1 logs out
    · simp
    · unfold ksaPKEAccepts at hwin
      rcases Bool.or_eq_true_iff.mp hwin with hwinMA | hwinCSP
      · unfold ksaPKEMAAccepts at hwinMA
        cases hdec : suite.pkeDecrypt n aKeys.2 out.1.1.2 with
        | none => simp [hdec] at hwinMA
        | some sk' =>
          simp only [hdec] at hwinMA
          obtain ⟨h1, hver⟩ := Bool.and_eq_true_iff.mp hwinMA
          obtain ⟨_, hall⟩ := Bool.and_eq_true_iff.mp h1
          have hfresh := not_contains_enc_of_fresh_and_subst encKeyMsg logs.1 (out.1.1.1, sk') hall
          simp only [Option.getD_some, hfresh, Bool.not_false, hver]
          exact le_add_right le_rfl
      · obtain ⟨_, hall, hver⟩ := (ksaCSPAccepts_eq_true_iff _ _ _ _).mp hwinCSP
        have hfresh := not_contains_enc_of_fresh_and_subst encKeyReqMsg logs.2 out.2.1 hall
        rw [hfresh, Bool.not_false, hver]
        exact le_add_left le_rfl
  unfold Game.succProbability
  refine (ENNReal.toNNReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hkey).trans_eq ?_
  rw [ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]

/-- **Proposition 2 (Key Substitution Attack Soundness,
`main.tex:588-607`)** instantiated on the full `PSFECryptoSuite` (`m₉` encrypted under `pk_A`,
hash-and-sign `σ(H(msg))` with `S.EUFCMA` and `CollisionResistant H`): no uniform strict
oracle-PPT adversary can succeed in a Key Substitution Attack with non-negligible probability. -/
theorem proposition_KSA (suite : PSFECryptoSuite)
    (adv : KSAAdversary) (hadv : IsKSAAdversaryPPT adv) :
    Negligible (fun n ↦ Game.succProbability (ProbComp.eval (ksaPKEGame suite adv n))) := by
  obtain ⟨bound, hboundPoly, hbound⟩ := suite.wordSig.toSignatureScheme.exists_sign_length_bound
  have hma := suite.wordSig_eufCMA.negligible (ksaPKEToMAForger suite bound adv)
    (isOraclePPT_ksaPKEToMAForger suite hboundPoly hadv)
  have hcsp := suite.wordSig_eufCMA.negligible (ksaPKEToCSPForger suite bound adv)
    (isOraclePPT_ksaPKEToCSPForger suite hboundPoly hadv)
  exact negligible_of_le (hma.add_fun hcsp) (succProbability_ksaPKEGame_le_add suite hbound adv)

attribute [nolint defsWithUnderscore]
  ksaPKEOracle ksaPKEMAAccepts ksaPKEAccepts ksaPKEGame
  ksaPKEMAForwardHandler ksaPKECSPForwardHandler ksaPKEToMAForger ksaPKEToCSPForger

end Papers.arxiv_2205_03083
