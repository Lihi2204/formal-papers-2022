module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chintan Patel, Ali Kashif Bashir, Ahmad
   Ali AlZubi, Rutvij H Jhaveri, "EBAKE-SE: A Novel ECC Based Authenticated Key Exchange
   between Industrial IoT Devices using Secure Element", arXiv:2207.13419,
   https://arxiv.org/abs/2207.13419. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Game
public import Papers.arxiv_2207_13419.Defs
import Mathlib.Tactic.Linarith

/-!
# Informal Security Analysis Audit (`arXiv:2207.13419`, Section 6, Propositions 1–8)

This module audits all eight compiled Propositions in Section 6.A (`main.tex:263-327`) of
`arXiv:2207.13419` on both the literal and repaired EBAKE-SE protocol specifications:

- **Proposition 1 (`main.tex:265-268`, Replay Attack)**: Disproof of the literal inverted check
  `ΔT ≤ T* - T` (`prop1_literal_replay_accepted`), sharp proof for expired messages under the
  repaired check `T ≤ T* ∧ T* - T ≤ ΔT` (`prop1_repaired_expired_rejected`), and demonstration of
  within-window replay (`prop1_window_replay_still_accepted`).
- **Proposition 2 (`main.tex:269-273`, MITM Attack — Refuted)**: Uncorrupted active MITM replacing
  unauthenticated `Z^x` in Step 2 (`prop2_refuted_uncorrupted_step2_mitm`) and Step 1
  (`prop2_refuted_uncorrupted_step1_tamper`), plus full active MITM after capturing a third device
  (`prop2_refuted_full_mitm_via_captured_device`).
- **Proposition 3 (`main.tex:275-279`, Impersonation Attack — Refuted)**: Impersonation of `D_x`
  via third-device capture leaking shared `K_dta` and one eavesdropped Step-1 message
  (`prop3_refuted_impersonation_via_third_device`).
- **Proposition 4 (`main.tex:280-284`, Anonymity & Traceability — Refuted)**: Static `Y^x` field
  across all sessions of `(D_x, D_y)` (`prop4_refuted_static_y_field`) and a passive tracking
  distinguisher achieving `Cslib.Crypto.Game.advantage = 1`
  (`prop4_refuted_passive_tracking_advantage_eq_one`).
- **Proposition 5 (`main.tex:307-311`, Secret Leakage — Refuted)**: Deterministic session-key
  recovery from `{K_dta, r_d^x}` and intercepted transcripts (`prop5_refuted_secret_leakage`).
- **Proposition 6 (`main.tex:312-316`, Insider Attack — Refuted)**: TA recovery of `r_d^x` in
  Step 2 (`prop6_refuted_ta_recovers_privKey`), passive insider key recovery
  (`prop6_refuted_passive_insider_recovers_sk`), and single-session active insider key recovery
  (`prop6_refuted_active_insider_single_session`).
- **Proposition 7 (`main.tex:317-321`, Session Key Agreement)**: Literal key mismatch
  (`prop7_literal_key_mismatch`) and tag mismatch (`prop7_literal_step1_step2_tag_mismatch`), plus
  full correctness of the repaired protocol (`prop7_repaired_all_checks_pass`,
  `prop7_repaired_keyExchange_correct`).
- **Proposition 8 (`main.tex:322-327`, Perfect Forward Secrecy — Refuted)**: Past session-key
  recovery from long-term secrets (`prop8_refuted_pfs_long_term_keys`) and from `K_dta` alone
  (`prop8_refuted_pfs_from_kdta_only`).
-/

public section

namespace Papers.arxiv_2207_13419

open Cslib.Crypto

private lemma pmf_map_eq_pure_of_support {α β : Type*} (p : PMF α) (f : α → β) (b₀ : β)
    (hconst : ∀ a ∈ p.support, f a = b₀) : p.map f = PMF.pure b₀ := by
  classical
  ext b
  rw [PMF.map_apply, PMF.pure_apply]
  by_cases hb : b = b₀
  · subst hb
    simp only [↓reduceIte]
    have htsum : (∑' a, if b = f a then p a else 0) = ∑' a, p a := by
      refine tsum_congr fun a ↦ ?_
      by_cases ha : a ∈ p.support
      · simp [hconst a ha]
      · rw [PMF.mem_support_iff, not_not] at ha
        simp [ha]
    rw [htsum, PMF.tsum_coe]
  · simp only [hb, ↓reduceIte]
    rw [tsum_eq_zero_iff]
    intro a
    by_cases ha : a ∈ p.support
    · simp [hconst a ha, hb]
    · rw [PMF.mem_support_iff, not_not] at ha
      simp [ha]

/-! ### Proposition 1: Replay Attack (`main.tex:265-268`) -/

/-- Counterexample to the literal timestamp check `ΔT ≤ T* - T` (`main.tex:249, 251, 253, 255`):
for any positive tolerance `deltaT > 0`, arbitrarily old replayed timestamps
(`tSent + deltaT ≤ tRecv`) are accepted while immediate fresh arrival (`tRecv = tSent`) is
rejected. -/
theorem prop1_literal_replay_accepted (deltaT tSent tRecv : ℕ)
    (hpos : 0 < deltaT) (hold : tSent + deltaT ≤ tRecv) :
    literalFresh deltaT tSent tRecv ∧ ¬ literalFresh deltaT tSent tSent := by
  rw [literalFresh_iff, literalFresh_iff]
  constructor
  · omega
  · simp only [Nat.sub_self, not_le]
    exact hpos

/-- Repaired Proposition 1 (`main.tex:265-268`): under the repaired freshness check
`repairedFresh deltaT tSent tRecv`, every expired replay (`tSent + deltaT < tRecv`) is rejected,
while every timely arrival (`tSent ≤ tRecv ∧ tRecv ≤ tSent + deltaT`) is accepted. -/
theorem prop1_repaired_expired_rejected (deltaT tSent tRecv : ℕ) :
    (tSent + deltaT < tRecv → ¬ repairedFresh deltaT tSent tRecv) ∧
      (tSent ≤ tRecv ∧ tRecv ≤ tSent + deltaT → repairedFresh deltaT tSent tRecv) := by
  simp only [repairedFresh_iff]
  constructor
  · intro hlt ⟨_, hle⟩
    omega
  · intro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩

/-- Even with the repaired timestamp window, because EBAKE-SE maintains no per-session replay cache,
replaying an honest Step-1 message at a second arrival time `t1Replay` inside `[t1, t1 + deltaT]`
still satisfies TA's Step-2 check `taVerifyStep1`. -/
theorem prop1_window_replay_still_accepted {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX : Id) (privX : ZMod q) (kDta : SymKey) (pubY : G) (nx : Nonce) (t1 t1Replay : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support) (hwin : repairedFresh sys.deltaT t1 t1Replay)
    {m1 : Step1Msg lh SymCt AsymCtX}
    (hm1 : m1 ∈ (sys.genStep1 (sys.initDeviceSE idX privX kDta) pubY nx t1).support) :
    sys.taVerifyStep1 kDta m1 t1Replay := by
  have hmem := (sys.mem_support_genStep1_iff _ pubY nx t1 m1).mp hm1
  have hdec := sys.taDecryptW_of_initDeviceSE idX privX kDta pubY nx t1 hk hm1
  rw [sys.taVerifyStep1_iff, hdec, hmem.2.2.2.2, hmem.2.2.2.1, EbakeSystem.initDeviceSE_dp1]
  exact ⟨hwin, rfl⟩

/-! ### Proposition 7: Session Key Agreement (`main.tex:317-321`) -/

/-- Counterexample to literal Proposition 7 (`main.tex:251, 255, 317-321`): in the literal protocol,
`D_x` hashes `(ID_x, N_d^x, T_1, ID_y, N_d^y, T_2, K_dta)` whereas `D_y` hashes
`(ID_y, N_d^y, T_1, ID_x, N_d^x, T_2, K_dta)`, producing distinct session keys whenever `hashSk`
separates those two tuples. -/
theorem prop7_literal_key_mismatch {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY : Id) (nx ny : Nonce) (t1 t2 : ℕ) (kDta : SymKey)
    (hsep : sys.hashSk idX nx t1 idY ny t2 kDta ≠ sys.hashSk idY ny t1 idX nx t2 kDta) :
    sys.literalSessionKeyDx idX idY nx ny t1 t2 kDta ≠
      sys.literalSessionKeyDy idX idY nx ny t1 t2 kDta :=
  hsep

/-- Counterexample to literal Step-1/Step-2 tag matching (`main.tex:247, 249`): `D_x` computes
`P_d^x = hash(DP_1^x, N_d^x, T_1)` while `TA` computes `P_d^x* = hash(DP_1^x, T_1)`, so exact
authentication fails whenever the two hash evaluations differ. -/
theorem prop7_literal_step1_step2_tag_mismatch {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (seX : DeviceSE q lh Id SymKey) (nx : Nonce) (t1 : ℕ)
    (hne : sys.hashPdxLit seX.dp1 nx t1 ≠ sys.hashTag seX.dp1 t1) :
    sys.literalStep1Tag seX nx t1 ≠ sys.literalStep2ExpectedTag seX.dp1 t1 :=
  hne

/-- Repaired Proposition 7 (verification soundness): every honest transcript of repaired EBAKE-SE
satisfies all four verification predicates (`taVerifyStep1`, `dyVerifyStep2`, `taVerifyStep3`,
`dxVerifyStep4`) and lets TA recover `encodePoint Q_d^y`. -/
theorem prop7_repaired_all_checks_pass {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY : Id) (privX privY : ZMod q) (kDta : SymKey) (nx ny : Nonce)
    (t1 t2 t3 t4 t1R t2R t3R t4R : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support)
    (hf1 : repairedFresh sys.deltaT t1 t1R) (hf2 : repairedFresh sys.deltaT t2 t2R)
    (hf3 : repairedFresh sys.deltaT t3 t3R) (hf4 : repairedFresh sys.deltaT t4 t4R)
    {out : KeyExchange.Outcome (EbakeTranscript lh SymCt AsymCtX AsymCtY) (fun _ ↦ BitVec lh)}
    (hout : out ∈
      (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4).support) :
    sys.taVerifyStep1 kDta out.transcript.step1 t1R ∧
      sys.taRecoverPubYCode kDta out.transcript.step1 = sys.encodePoint (privY • sys.basePoint) ∧
      sys.dyVerifyStep2 (sys.initDeviceSE idY privY kDta) out.transcript.step2 t2R ∧
      sys.taVerifyStep3 (sys.initTARecord idX privX kDta) (sys.initTARecord idY privY kDta)
        out.transcript.step3 t3R ∧
      sys.dxVerifyStep4 (sys.initDeviceSE idX privX kDta) out.transcript.step4 t4R := by
  have h := sys.mem_support_honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4 hout
  rcases h with ⟨hm1, hm2, hm3, hm4, _, _⟩
  have h3 := (sys.mem_support_genStep3_iff _ _ idX ny t2 t3 out.transcript.step3).mp hm3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact prop1_window_replay_still_accepted sys idX privX kDta (privY • sys.basePoint)
      nx t1 t1R hk hf1 hm1
  · exact sys.taRecoverPubYCode_of_mem_support_genStep1 idX privX kDta (privY • sys.basePoint)
      nx t1 hk hm1
  · rw [hm2, sys.dyVerifyStep2_iff]
    simp only [EbakeSystem.mkStep2_t2, EbakeSystem.mkStep2_pY, EbakeSystem.initTARecord_dp1,
      EbakeSystem.initDeviceSE_dp1]
    exact ⟨hf2, trivial⟩
  · rw [sys.taVerifyStep3_iff, h3.2.2, h3.2.1]
    simp only [EbakeSystem.initDeviceSE_dp1, EbakeSystem.initDeviceSE_id,
      EbakeSystem.initTARecord_dp1, EbakeSystem.initTARecord_id]
    exact ⟨hf3, trivial⟩
  · rw [hm4, sys.dxVerifyStep4_iff]
    simp only [EbakeSystem.mkStep4_t4, EbakeSystem.mkStep4_pXX, EbakeSystem.mkStep4_zY,
      EbakeSystem.initTARecord_dp1, EbakeSystem.initDeviceSE_dp1]
    exact ⟨hf4, trivial⟩

/-- Repaired Proposition 7 (`main.tex:317-321`): repaired EBAKE-SE satisfies canonical
`Cslib.Crypto.KeyExchange.Correct`, i.e., `out.aliceKey = out.bobKey` on the full support. -/
theorem prop7_repaired_keyExchange_correct {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    [Fintype Nonce] [Nonempty Nonce]
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY : Id) (privX privY : ZMod q) (kDta : SymKey) (t1 t2 t3 t4 : ℕ) :
    (sys.repairedKeyExchange idX idY privX privY kDta t1 t2 t3 t4).Correct := by
  intro n out hout
  rcases (sys.mem_support_repairedKeyExchange_iff idX idY privX privY kDta t1 t2 t3 t4 n out).mp
    hout with ⟨nx, ny, hmem⟩
  have h := sys.mem_support_honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4 hmem
  exact h.2.2.2.2.1.trans h.2.2.2.2.2.symm

/-! ### Proposition 4: Refutation of Anonymity & Traceability (`main.tex:280-284`) -/

/-- Refutation of Proposition 4 (`main.tex:280-284`): in every session initiated by `D_x`
to `D_y`, regardless of the fresh nonces `(nx₁, nx₂)` and timestamps `(t₁, t₂)` and even under
perfectly secret randomized encryption, the public Step-1 field `Y^x = DP_1^x ⊕ encodePoint(Q_d^y)`
is static and identical across sessions (`m1a.y = m1b.y`), refuting `main.tex:282`. -/
theorem prop4_refuted_static_y_field {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (seX : DeviceSE q lh Id SymKey) (pubY : G) (nx₁ nx₂ : Nonce) (t₁ t₂ : ℕ)
    {m1a m1b : Step1Msg lh SymCt AsymCtX}
    (ha : m1a ∈ (sys.genStep1 seX pubY nx₁ t₁).support)
    (hb : m1b ∈ (sys.genStep1 seX pubY nx₂ t₂).support) :
    m1a.y = m1b.y := by
  have hya := ((sys.mem_support_genStep1_iff seX pubY nx₁ t₁ m1a).mp ha).2.1
  have hyb := ((sys.mem_support_genStep1_iff seX pubY nx₂ t₂ m1b).mp hb).2.1
  exact hya.trans hyb.symm

/-- Passive device-tracking distinguisher for Proposition 4: given a reference Step-1 message
`mRef` observed from `(D_x, D_y)`, outputs `true` iff a challenge Step-1 message carries the same
`y` field (`mChal.y = mRef.y`). -/
def passiveTrackingDistinguisher {lh : ℕ} {SymCt AsymCtX : Type}
    (mRef mChal : Step1Msg lh SymCt AsymCtX) : Bool :=
  decide (mChal.y = mRef.y)

/-- Refutation of Proposition 4 (`main.tex:280-284`): whenever two devices `D_x` and `D_z`
have distinct device parameters `DP_1^x ≠ DP_1^z`, the purely passive distinguisher
`passiveTrackingDistinguisher` achieves exact `Cslib.Crypto.Game.advantage = 1` distinguishing a
fresh session of `(D_x, D_y)` from a fresh session of `(D_z, D_y)`. -/
theorem prop4_refuted_passive_tracking_advantage_eq_one {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (seX seZ : DeviceSE q lh Id SymKey) (pubY : G) (nRef nX nZ : Nonce) (tRef tX tZ : ℕ)
    (hdp : seX.dp1 ≠ seZ.dp1)
    {mRef : Step1Msg lh SymCt AsymCtX}
    (hRef : mRef ∈ (sys.genStep1 seX pubY nRef tRef).support) :
    Game.advantage
      ((sys.genStep1 seX pubY nX tX).map (passiveTrackingDistinguisher mRef))
      ((sys.genStep1 seZ pubY nZ tZ).map (passiveTrackingDistinguisher mRef)) = 1 := by
  have hyRef : mRef.y = seX.dp1 ^^^ sys.encodePoint pubY :=
    ((sys.mem_support_genStep1_iff seX pubY nRef tRef mRef).mp hRef).2.1
  have hG1 :
      (sys.genStep1 seX pubY nX tX).map (passiveTrackingDistinguisher mRef) = PMF.pure true := by
    refine pmf_map_eq_pure_of_support _ _ true fun m hm ↦ ?_
    have hym := ((sys.mem_support_genStep1_iff seX pubY nX tX m).mp hm).2.1
    simp only [passiveTrackingDistinguisher, decide_eq_true_eq, hym, hyRef]
  have hG0 :
      (sys.genStep1 seZ pubY nZ tZ).map (passiveTrackingDistinguisher mRef) = PMF.pure false := by
    refine pmf_map_eq_pure_of_support _ _ false fun m hm ↦ ?_
    have hym := ((sys.mem_support_genStep1_iff seZ pubY nZ tZ m).mp hm).2.1
    simp only [passiveTrackingDistinguisher, decide_eq_false_iff_not, hym, hyRef]
    intro heq
    apply hdp
    have hcancel := congrArg (· ^^^ sys.encodePoint pubY) heq.symm
    simpa only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using hcancel
  rw [hG1, hG0, Game.advantage_pure_false]
  simp [Game.succProbability]

/-! ### Proposition 6: Refutation of Insider Attack Security (`main.tex:312-316`) -/

/-- Refutation of Proposition 6 (`main.tex:258, 312-316`): in Step 2 (`main.tex:249`), TA
decrypts `W^x = Enc(K_dta, (ID_d^x, r_d^x))` with `K_dta` and deterministically recovers `D_x`'s
long-term private key `r_d^x`, directly contradicting `main.tex:258, 314`. -/
theorem prop6_refuted_ta_recovers_privKey {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX : Id) (privX : ZMod q) (kDta : SymKey) (pubY : G) (nx : Nonce) (t1 : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support)
    {m1 : Step1Msg lh SymCt AsymCtX}
    (hm1 : m1 ∈ (sys.genStep1 (sys.initDeviceSE idX privX kDta) pubY nx t1).support) :
    (sys.taDecryptW kDta m1).2 = privX := by
  rw [sys.taDecryptW_of_initDeviceSE idX privX kDta pubY nx t1 hk hm1]

/-- Deterministic session-key recovery algorithm used by any party holding `K_dta` (such as a
malicious TA administrator, a post-compromise PFS adversary, a secret-leakage adversary, or a
corrupt-third-device ROR adversary) given an honest session transcript `trXY` and any Step-1
message `m1Y` initiated by `D_y`. -/
def recoverSessionKeyFromKdta {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (kDta : SymKey) (trXY : EbakeTranscript lh SymCt AsymCtX AsymCtY)
    (m1Y : Step1Msg lh SymCt AsymCtX) : Option (BitVec lh) :=
  let (idX, privX) := sys.taDecryptW kDta trXY.step1
  let (_, privY) := sys.taDecryptW kDta m1Y
  match sys.asymEncX.dec privY trXY.step2.zX, sys.asymEncY.dec privX trXY.step4.zY with
  | some (_, _, nx, t1), some (idY, ny, t2) =>
      some (sys.repairedSessionKey idX idY nx ny t1 t2 kDta)
  | _, _ => none

/-- Core deterministic key-recovery theorem: given `K_dta`, an honest transcript `trXY` between
`D_x` and `D_y`, and any Step-1 message `m1Y` initiated by `D_y`, `recoverSessionKeyFromKdta`
recovers the exact session key `SK_xy` with probability `1`. -/
theorem recoverSessionKeyFromKdta_eq_some {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY : Id) (privX privY : ZMod q) (kDta : SymKey)
    (nx ny nYother : Nonce) (pubOther : G) (t1 t2 t3 t4 tYother : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support)
    {out : KeyExchange.Outcome (EbakeTranscript lh SymCt AsymCtX AsymCtY) (fun _ ↦ BitVec lh)}
    (hout : out ∈
      (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4).support)
    {m1Y : Step1Msg lh SymCt AsymCtX}
    (hm1Y : m1Y ∈
      (sys.genStep1 (sys.initDeviceSE idY privY kDta) pubOther nYother tYother).support) :
    recoverSessionKeyFromKdta sys kDta out.transcript m1Y = some out.aliceKey ∧
      out.aliceKey = out.bobKey := by
  have h := sys.mem_support_honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4 hout
  rcases h with ⟨hm1X, hm2, hm3, hm4, halice, hbob⟩
  have hdecWX : sys.taDecryptW kDta out.transcript.step1 = (idX, privX) :=
    sys.taDecryptW_of_initDeviceSE idX privX kDta (privY • sys.basePoint) nx t1 hk hm1X
  have hdecWY : sys.taDecryptW kDta m1Y = (idY, privY) :=
    sys.taDecryptW_of_initDeviceSE idY privY kDta pubOther nYother tYother hk hm1Y
  have hdecX : sys.asymEncX.dec privY out.transcript.step2.zX =
      some (privX • sys.basePoint, idX, nx, t1) := by
    rw [hm2, EbakeSystem.mkStep2_zX]
    exact sys.asymEncX_dec_of_initDeviceSE idX privX privY kDta nx t1 hm1X
  have hdecY : sys.asymEncY.dec privX out.transcript.step4.zY = some (idY, ny, t2) := by
    rw [hm4, EbakeSystem.mkStep4_zY]
    exact sys.asymEncY_dec_of_initDeviceSE idY idX privY privX kDta ny t2 t3 hm3
  constructor
  · dsimp only [recoverSessionKeyFromKdta]
    rw [hdecWX, hdecWY, hdecX, hdecY, halice]
  · exact halice.trans hbob.symm

/-- Refutation of Proposition 6 (`main.tex:312-316`): a passive malicious TA administrator
holding only TA's own stored `K_dta` and observed network transcripts recovers the exact session
key `SK_xy` between `D_x` and `D_y` with probability `1`. -/
theorem prop6_refuted_passive_insider_recovers_sk {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY : Id) (privX privY : ZMod q) (kDta : SymKey)
    (nx ny nYother : Nonce) (pubOther : G) (t1 t2 t3 t4 tYother : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support)
    {out : KeyExchange.Outcome (EbakeTranscript lh SymCt AsymCtX AsymCtY) (fun _ ↦ BitVec lh)}
    (hout : out ∈
      (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4).support)
    {m1Y : Step1Msg lh SymCt AsymCtX}
    (hm1Y : m1Y ∈
      (sys.genStep1 (sys.initDeviceSE idY privY kDta) pubOther nYother tYother).support) :
    recoverSessionKeyFromKdta sys kDta out.transcript m1Y = some out.aliceKey :=
  (recoverSessionKeyFromKdta_eq_some sys idX idY privX privY kDta nx ny nYother pubOther
    t1 t2 t3 t4 tYother hk hout hm1Y).1

/-- Refutation of Proposition 6 (`main.tex:312-316`, single-session active insider): even if
`D_y` has never initiated a session, an active malicious TA substitutes `Z^x` in Step 2 with a
ciphertext encrypting TA's chosen nonce `nTA`, decrypts `W^x` to obtain `r_d^x`, decrypts `D_y`'s
Step-3 ciphertext `Z^y` with `r_d^x` to obtain `N_d^y`, and computes `D_y`'s exact session key. -/
theorem prop6_refuted_active_insider_single_session {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY : Id) (privX privY : ZMod q) (kDta : SymKey)
    (nx nTA ny : Nonce) (t1 t2 t2R t3 : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support) (hf2 : repairedFresh sys.deltaT t2 t2R)
    {m1 : Step1Msg lh SymCt AsymCtX}
    (hm1 : m1 ∈
      (sys.genStep1 (sys.initDeviceSE idX privX kDta) (privY • sys.basePoint) nx t1).support)
    {zFake : AsymCtX}
    (hzFake : zFake ∈
      (sys.asymEncX.enc (privY • sys.basePoint) (privX • sys.basePoint, idX, nTA, t1)).support)
    {m3 : Step3Msg lh AsymCtY}
    (hm3 : m3 ∈ (sys.genStep3 (sys.initDeviceSE idY privY kDta)
      (privX • sys.basePoint) idX ny t2 t3).support) :
    let m2Fake := sys.mkStep2 (sys.initTARecord idY privY kDta) zFake t2
    let (_, rRecovered) := sys.taDecryptW kDta m1
    sys.dyVerifyStep2 (sys.initDeviceSE idY privY kDta) m2Fake t2R ∧
      sys.asymEncX.dec privY m2Fake.zX = some (privX • sys.basePoint, idX, nTA, t1) ∧
      (match sys.asymEncY.dec rRecovered m3.zY with
        | some (idY', ny', t2') =>
            some (sys.repairedSessionKey idX idY' nTA ny' t1 t2' kDta)
        | none => none) =
      some (sys.repairedSessionKey idX idY nTA ny t1 t2 kDta) := by
  have hdecW : sys.taDecryptW kDta m1 = (idX, privX) :=
    sys.taDecryptW_of_initDeviceSE idX privX kDta (privY • sys.basePoint) nx t1 hk hm1
  have hdecY : sys.asymEncY.dec privX m3.zY = some (idY, ny, t2) :=
    sys.asymEncY_dec_of_initDeviceSE idY idX privY privX kDta ny t2 t3 hm3
  have hdecFake : sys.asymEncX.dec privY zFake = some (privX • sys.basePoint, idX, nTA, t1) :=
    sys.asymEncX.correct privY _ zFake hzFake
  refine ⟨?_, ?_, ?_⟩
  · rw [sys.dyVerifyStep2_iff]
    simp only [EbakeSystem.mkStep2_t2, EbakeSystem.mkStep2_pY, EbakeSystem.initTARecord_dp1,
      EbakeSystem.initDeviceSE_dp1]
    exact ⟨hf2, trivial⟩
  · simpa only [EbakeSystem.mkStep2_zX] using hdecFake
  · simp only [hdecW, hdecY]

/-! ### Proposition 8: Refutation of Perfect Forward Secrecy (`main.tex:322-327`) -/

/-- Deterministic past session-key recovery from long-term secrets `(K_dta, r_d^x, r_d^y)` and an
intercepted past transcript `trXY`. -/
def pfsRecoverFromLongTermKeys {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (kDta : SymKey) (privX privY : ZMod q)
    (trXY : EbakeTranscript lh SymCt AsymCtX AsymCtY) : Option (BitVec lh) :=
  match sys.asymEncX.dec privY trXY.step2.zX, sys.asymEncY.dec privX trXY.step4.zY with
  | some (_, idX, nx, t1), some (idY, ny, t2) =>
      some (sys.repairedSessionKey idX idY nx ny t1 t2 kDta)
  | _, _ => none

/-- Refutation of Proposition 8 (`main.tex:322-327`, standard PFS): because EBAKE-SE uses
no ephemeral Diffie–Hellman exchange and encrypts session nonces under static long-term public keys,
post-session compromise of long-term secrets `(K_dta, r_d^x, r_d^y)` deterministically recovers
every past session key `SK_xy` from the intercepted transcript alone. -/
theorem prop8_refuted_pfs_long_term_keys {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY : Id) (privX privY : ZMod q) (kDta : SymKey)
    (nx ny : Nonce) (t1 t2 t3 t4 : ℕ)
    {out : KeyExchange.Outcome (EbakeTranscript lh SymCt AsymCtX AsymCtY) (fun _ ↦ BitVec lh)}
    (hout : out ∈
      (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4).support) :
    pfsRecoverFromLongTermKeys sys kDta privX privY out.transcript = some out.aliceKey := by
  have h := sys.mem_support_honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4 hout
  rcases h with ⟨hm1X, hm2, hm3, hm4, halice, _⟩
  have hdecX : sys.asymEncX.dec privY out.transcript.step2.zX =
      some (privX • sys.basePoint, idX, nx, t1) := by
    rw [hm2, EbakeSystem.mkStep2_zX]
    exact sys.asymEncX_dec_of_initDeviceSE idX privX privY kDta nx t1 hm1X
  have hdecY : sys.asymEncY.dec privX out.transcript.step4.zY = some (idY, ny, t2) := by
    rw [hm4, EbakeSystem.mkStep4_zY]
    exact sys.asymEncY_dec_of_initDeviceSE idY idX privY privX kDta ny t2 t3 hm3
  dsimp only [pfsRecoverFromLongTermKeys]
  rw [hdecX, hdecY, halice]

/-- Refutation of Proposition 8 (`main.tex:322-327`, under `K_dta` compromise alone as
stated verbatim in `main.tex:324`): learning only `K_dta` plus intercepted past transcripts
recovers both device private keys `(r_d^x, r_d^y)`, both nonces `(N_d^x, N_d^y)`, and the exact
past session key `SK_xy`. -/
theorem prop8_refuted_pfs_from_kdta_only {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY : Id) (privX privY : ZMod q) (kDta : SymKey)
    (nx ny nYother : Nonce) (pubOther : G) (t1 t2 t3 t4 tYother : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support)
    {out : KeyExchange.Outcome (EbakeTranscript lh SymCt AsymCtX AsymCtY) (fun _ ↦ BitVec lh)}
    (hout : out ∈
      (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4).support)
    {m1Y : Step1Msg lh SymCt AsymCtX}
    (hm1Y : m1Y ∈
      (sys.genStep1 (sys.initDeviceSE idY privY kDta) pubOther nYother tYother).support) :
    recoverSessionKeyFromKdta sys kDta out.transcript m1Y = some out.aliceKey :=
  (recoverSessionKeyFromKdta_eq_some sys idX idY privX privY kDta nx ny nYother pubOther
    t1 t2 t3 t4 tYother hk hout hm1Y).1

/-! ### Proposition 5: Refutation of Secret Leakage Security (`main.tex:307-311`) -/

/-- Refutation of Proposition 5 (`main.tex:307-311`): under the exact assumption of
`main.tex:309` (challenger reveals `{K_dta, r_d^x}`), decrypting `W^x` recovers `ID_d^x` (refuting
`main.tex:309`), decrypting `Z^y` with `r_d^x` recovers `(ID_d^y, N_d^y)`, and observing one
Step-1 message from `D_y` yields `r_d^y`, `N_d^x`, and the exact session key `SK_xy`. -/
theorem prop5_refuted_secret_leakage {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY : Id) (privX privY : ZMod q) (kDta : SymKey)
    (nx ny nYother : Nonce) (pubOther : G) (t1 t2 t3 t4 tYother : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support)
    {out : KeyExchange.Outcome (EbakeTranscript lh SymCt AsymCtX AsymCtY) (fun _ ↦ BitVec lh)}
    (hout : out ∈
      (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4).support)
    {m1Y : Step1Msg lh SymCt AsymCtX}
    (hm1Y : m1Y ∈
      (sys.genStep1 (sys.initDeviceSE idY privY kDta) pubOther nYother tYother).support) :
    (sys.taDecryptW kDta out.transcript.step1).1 = idX ∧
      sys.asymEncY.dec privX out.transcript.step4.zY = some (idY, ny, t2) ∧
      recoverSessionKeyFromKdta sys kDta out.transcript m1Y = some out.aliceKey := by
  have h := sys.mem_support_honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4 hout
  rcases h with ⟨hm1X, _, hm3, hm4, _, _⟩
  have hdecWX : sys.taDecryptW kDta out.transcript.step1 = (idX, privX) :=
    sys.taDecryptW_of_initDeviceSE idX privX kDta (privY • sys.basePoint) nx t1 hk hm1X
  have hdecY : sys.asymEncY.dec privX out.transcript.step4.zY = some (idY, ny, t2) := by
    rw [hm4, EbakeSystem.mkStep4_zY]
    exact sys.asymEncY_dec_of_initDeviceSE idY idX privY privX kDta ny t2 t3 hm3
  refine ⟨by rw [hdecWX], hdecY, ?_⟩
  exact (recoverSessionKeyFromKdta_eq_some sys idX idY privX privY kDta nx ny nYother pubOther
    t1 t2 t3 t4 tYother hk hout hm1Y).1

/-! ### Propositions 2 & 3: Refutation of MITM and Impersonation (`main.tex:269-279`) -/

/-- Refutation of Proposition 2 (`main.tex:269-273`, uncorrupted active MITM on Step 2):
even with zero compromised devices, tamper-proof SEs, and an honest TA, because TA's Step-2 tag
`P_d^y = hash(DP_1^y, T_2)` (`main.tex:249`) does not bind `Z^x`, an uncorrupted active MITM
adversary replaces `Z^x` with a ciphertext encrypting its own key `Q_c = r_c • P` and nonce `n_c`;
`D_y` accepts Step 2, encrypts `Z^y` under `Q_c`, and the adversary decrypts `Z^y` to recover
`(ID_d^y, N_d^y, T_2)`. -/
theorem prop2_refuted_uncorrupted_step2_mitm {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idY idSpoof : Id) (privY rAdv : ZMod q) (kDta : SymKey)
    (nAdv ny : Nonce) (t1Fake t2 t2R t3 : ℕ) (zOrig : AsymCtX)
    (hf2 : repairedFresh sys.deltaT t2 t2R)
    {zAdv : AsymCtX}
    (hzAdv : zAdv ∈
      (sys.asymEncX.enc (privY • sys.basePoint)
        (rAdv • sys.basePoint, idSpoof, nAdv, t1Fake)).support)
    {m3 : Step3Msg lh AsymCtY}
    (hm3 : m3 ∈ (sys.genStep3 (sys.initDeviceSE idY privY kDta)
      (rAdv • sys.basePoint) idSpoof ny t2 t3).support) :
    let honestM2 := sys.mkStep2 (sys.initTARecord idY privY kDta) zOrig t2
    let tamperedM2 : Step2Msg lh AsymCtX := { honestM2 with zX := zAdv }
    sys.dyVerifyStep2 (sys.initDeviceSE idY privY kDta) tamperedM2 t2R ∧
      sys.asymEncX.dec privY tamperedM2.zX = some (rAdv • sys.basePoint, idSpoof, nAdv, t1Fake) ∧
      sys.asymEncY.dec rAdv m3.zY = some (idY, ny, t2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sys.dyVerifyStep2_iff]
    simp only [EbakeSystem.mkStep2_t2, EbakeSystem.mkStep2_pY, EbakeSystem.initTARecord_dp1,
      EbakeSystem.initDeviceSE_dp1]
    exact ⟨hf2, trivial⟩
  · exact sys.asymEncX.correct privY _ zAdv hzAdv
  · exact sys.asymEncY_dec_of_initDeviceSE idY idSpoof privY rAdv kDta ny t2 t3 hm3

/-- Refutation of Proposition 2 (`main.tex:269-273`, uncorrupted active tampering on Step 1):
because TA's Step-2 check `P_d^x* = hash(DP_1^x*, T_1)` (`main.tex:249`) does not bind `Z^x`, an
uncorrupted adversary can replace `Z^x` in Step 1 with any `zAdv` and TA still accepts. -/
theorem prop2_refuted_uncorrupted_step1_tamper {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX : Id) (privX : ZMod q) (kDta : SymKey) (pubY : G) (nx : Nonce) (t1 t1R : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support) (hf1 : repairedFresh sys.deltaT t1 t1R)
    {m1 : Step1Msg lh SymCt AsymCtX}
    (hm1 : m1 ∈ (sys.genStep1 (sys.initDeviceSE idX privX kDta) pubY nx t1).support)
    (zAdv : AsymCtX) :
    sys.taVerifyStep1 kDta { m1 with zX := zAdv } t1R := by
  have hmem := (sys.mem_support_genStep1_iff _ pubY nx t1 m1).mp hm1
  have hdec := sys.taDecryptW_of_initDeviceSE idX privX kDta pubY nx t1 hk hm1
  rw [sys.taVerifyStep1_iff, sys.taDecryptW_with_zX, hdec, hmem.2.2.2.2, hmem.2.2.2.1,
    EbakeSystem.initDeviceSE_dp1]
  exact ⟨hf1, rfl⟩

/-- Refutation of Proposition 3 (`main.tex:275-279`, Impersonation Attack): under the
paper's Threat Model (`main.tex:149`) and globally shared `K_dta` (`main.tex:241`), capturing any
third device `D_z` yields `K_dta`; eavesdropping one Step-1 message from `D_x` yields
`(ID_d^x, r_d^x)` and `DP_1^x`, allowing the attacker to forge a fresh valid Step-1 message
impersonating `D_x` for any chosen nonce `nFake` and timestamp `tFake` that passes both TA's
Step-2 check and `D_y`'s Step-3 decryption. -/
theorem prop3_refuted_impersonation_via_third_device {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idZ : Id) (privX privY privZ : ZMod q) (kDta : SymKey)
    (nx nFake : Nonce) (pubOrig : G) (tOrig tFake tRecv : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support) (hf : repairedFresh sys.deltaT tFake tRecv)
    {m1Obs : Step1Msg lh SymCt AsymCtX}
    (hm1Obs : m1Obs ∈ (sys.genStep1 (sys.initDeviceSE idX privX kDta) pubOrig nx tOrig).support) :
    let seZ := sys.initDeviceSE idZ privZ kDta
    let (idRec, privRec) := sys.taDecryptW seZ.sharedKey m1Obs
    let forgedSE := sys.initDeviceSE idRec privRec seZ.sharedKey
    ∀ m1Fake ∈ (sys.genStep1 forgedSE (privY • sys.basePoint) nFake tFake).support,
      sys.taVerifyStep1 kDta m1Fake tRecv ∧
        sys.taDecryptW kDta m1Fake = (idX, privX) ∧
        sys.asymEncX.dec privY m1Fake.zX = some (privX • sys.basePoint, idX, nFake, tFake) := by
  intro seZ
  have hkey : seZ.sharedKey = kDta := EbakeSystem.initDeviceSE_sharedKey sys idZ privZ kDta
  have hdecObs : sys.taDecryptW seZ.sharedKey m1Obs = (idX, privX) := by
    rw [hkey]
    exact sys.taDecryptW_of_initDeviceSE idX privX kDta pubOrig nx tOrig hk hm1Obs
  dsimp only
  rw [hdecObs, hkey]
  intro m1Fake hm1Fake
  refine ⟨?_, ?_, ?_⟩
  · exact prop1_window_replay_still_accepted sys idX privX kDta (privY • sys.basePoint)
      nFake tFake tRecv hk hf hm1Fake
  · exact sys.taDecryptW_of_initDeviceSE idX privX kDta (privY • sys.basePoint)
      nFake tFake hk hm1Fake
  · exact sys.asymEncX_dec_of_initDeviceSE idX privX privY kDta nFake tFake hm1Fake

/-- Refutation of Proposition 2 (`main.tex:269-273`, Full Active MITM via third-device
capture): after extracting `K_dta` from a captured third device `D_z` and recovering `(ID_x, r_d^x)`
from one eavesdropped Step-1 message of `D_x`, the attacker impersonates `D_x` with its own nonce
`nFake`, decrypts `D_y`'s Step-3 ciphertext `Z^y` with `r_d^x`, and computes the exact session key
`SK_xy` accepted by `D_y`. -/
theorem prop2_refuted_full_mitm_via_captured_device {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY idZ : Id) (privX privY privZ : ZMod q) (kDta : SymKey)
    (nx nFake ny : Nonce) (pubOrig : G) (tOrig tFake t2 t3 : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support)
    {m1Obs : Step1Msg lh SymCt AsymCtX}
    (hm1Obs : m1Obs ∈ (sys.genStep1 (sys.initDeviceSE idX privX kDta) pubOrig nx tOrig).support)
    {m3 : Step3Msg lh AsymCtY}
    (hm3 : m3 ∈ (sys.genStep3 (sys.initDeviceSE idY privY kDta)
      (privX • sys.basePoint) idX ny t2 t3).support) :
    let seZ := sys.initDeviceSE idZ privZ kDta
    let (idRec, privRec) := sys.taDecryptW seZ.sharedKey m1Obs
    (match sys.asymEncY.dec privRec m3.zY with
      | some (idY', ny', t2') =>
          some (sys.repairedSessionKey idRec idY' nFake ny' tFake t2' seZ.sharedKey)
      | none => none) =
    some (sys.repairedSessionKey idX idY nFake ny tFake t2 kDta) := by
  have hkey : (sys.initDeviceSE idZ privZ kDta).sharedKey = kDta :=
    EbakeSystem.initDeviceSE_sharedKey sys idZ privZ kDta
  have hdecObs : sys.taDecryptW kDta m1Obs = (idX, privX) :=
    sys.taDecryptW_of_initDeviceSE idX privX kDta pubOrig nx tOrig hk hm1Obs
  have hdecY : sys.asymEncY.dec privX m3.zY = some (idY, ny, t2) :=
    sys.asymEncY_dec_of_initDeviceSE idY idX privY privX kDta ny t2 t3 hm3
  dsimp only
  rw [hkey, hdecObs, hdecY]

/-! ### Literal Negated Disproof Theorems for Propositions 2, 3, 4, 5, 6, and 8 -/

/-- Literal negated disproof of Proposition 2 (`main.tex:269-273`): it is false that Step-2
verification authenticates the forwarded ciphertext `Z^x` against an uncorrupted active MITM
adversary replacing `zOrig` with a distinct ciphertext `zAdv`. -/
theorem prop2_not_mitm_secure {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idY idSpoof : Id) (privY rAdv : ZMod q) (kDta : SymKey)
    (nAdv ny : Nonce) (t1Fake t2 t2R t3 : ℕ) (zOrig : AsymCtX)
    (hf2 : repairedFresh sys.deltaT t2 t2R)
    {zAdv : AsymCtX} (hzne : zAdv ≠ zOrig)
    (hzAdv : zAdv ∈
      (sys.asymEncX.enc (privY • sys.basePoint)
        (rAdv • sys.basePoint, idSpoof, nAdv, t1Fake)).support)
    {m3 : Step3Msg lh AsymCtY}
    (hm3 : m3 ∈ (sys.genStep3 (sys.initDeviceSE idY privY kDta)
      (rAdv • sys.basePoint) idSpoof ny t2 t3).support) :
    ¬ (∀ m2 : Step2Msg lh AsymCtX,
        sys.dyVerifyStep2 (sys.initDeviceSE idY privY kDta) m2 t2R → m2.zX = zOrig) := by
  intro hall
  have hmitm := prop2_refuted_uncorrupted_step2_mitm sys idY idSpoof privY rAdv kDta nAdv ny
    t1Fake t2 t2R t3 zOrig hf2 hzAdv hm3
  exact hzne (hall _ hmitm.1)

/-- Literal negated disproof of Proposition 3 (`main.tex:275-279`): under the Threat Model
(`main.tex:149`) and globally shared `K_dta` (`main.tex:241`), it is false that a forged fresh
Step-1 message constructed from a captured third device `D_z` and one observed message from `D_x`
is rejected by TA. -/
theorem prop3_not_impersonation_secure {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idZ : Id) (privX privY privZ : ZMod q) (kDta : SymKey)
    (nx nFake : Nonce) (pubOrig : G) (tOrig tFake tRecv : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support) (hf : repairedFresh sys.deltaT tFake tRecv)
    {m1Obs : Step1Msg lh SymCt AsymCtX}
    (hm1Obs : m1Obs ∈ (sys.genStep1 (sys.initDeviceSE idX privX kDta) pubOrig nx tOrig).support) :
    let seZ := sys.initDeviceSE idZ privZ kDta
    let (idRec, privRec) := sys.taDecryptW seZ.sharedKey m1Obs
    let forgedSE := sys.initDeviceSE idRec privRec seZ.sharedKey
    ¬ (∀ m1Fake ∈ (sys.genStep1 forgedSE (privY • sys.basePoint) nFake tFake).support,
        ¬ sys.taVerifyStep1 kDta m1Fake tRecv) := by
  intro seZ hrej
  obtain ⟨m1Fake, hm1Fake⟩ :=
    (sys.genStep1 (sys.initDeviceSE (sys.taDecryptW seZ.sharedKey m1Obs).1
      (sys.taDecryptW seZ.sharedKey m1Obs).2 seZ.sharedKey)
      (privY • sys.basePoint) nFake tFake).support_nonempty
  have hacc := prop3_refuted_impersonation_via_third_device sys idX idZ privX privY privZ kDta
    nx nFake pubOrig tOrig tFake tRecv hk hf hm1Obs m1Fake hm1Fake
  exact hrej m1Fake hm1Fake hacc.1

/-- Literal negated disproof of Proposition 4 (`main.tex:280-284`): it is false that the passive
tracking distinguishing advantage between fresh sessions of `(D_x, D_y)` and `(D_z, D_y)` is
strictly below `1`. -/
theorem prop4_not_untraceable {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (seX seZ : DeviceSE q lh Id SymKey) (pubY : G) (nRef nX nZ : Nonce) (tRef tX tZ : ℕ)
    (hdp : seX.dp1 ≠ seZ.dp1)
    {mRef : Step1Msg lh SymCt AsymCtX}
    (hRef : mRef ∈ (sys.genStep1 seX pubY nRef tRef).support) :
    ¬ (Game.advantage
        ((sys.genStep1 seX pubY nX tX).map (passiveTrackingDistinguisher mRef))
        ((sys.genStep1 seZ pubY nZ tZ).map (passiveTrackingDistinguisher mRef)) < 1) := by
  rw [prop4_refuted_passive_tracking_advantage_eq_one sys seX seZ pubY nRef nX nZ tRef tX tZ hdp
    hRef]
  exact lt_irrefl 1

/-- Literal negated disproof of Proposition 5 (`main.tex:307-311`): it is false that no recovery
algorithm given `{K_dta, r_d^x}` and intercepted transcripts can compute the session key `SK_xy`. -/
theorem prop5_not_secret_leakage_secure {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY : Id) (privX privY : ZMod q) (kDta : SymKey)
    (nx ny nYother : Nonce) (pubOther : G) (t1 t2 t3 t4 tYother : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support)
    {out : KeyExchange.Outcome (EbakeTranscript lh SymCt AsymCtX AsymCtY) (fun _ ↦ BitVec lh)}
    (hout : out ∈
      (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4).support)
    {m1Y : Step1Msg lh SymCt AsymCtX}
    (hm1Y : m1Y ∈
      (sys.genStep1 (sys.initDeviceSE idY privY kDta) pubOther nYother tYother).support) :
    ¬ (∀ f : SymKey → ZMod q → EbakeTranscript lh SymCt AsymCtX AsymCtY →
          Step1Msg lh SymCt AsymCtX → Option (BitVec lh),
        f kDta privX out.transcript m1Y ≠ some out.aliceKey) := by
  intro hall
  exact hall (fun k _ tr m ↦ recoverSessionKeyFromKdta sys k tr m)
    (prop5_refuted_secret_leakage sys idX idY privX privY kDta nx ny nYother pubOther
      t1 t2 t3 t4 tYother hk hout hm1Y).2.2

/-- Literal negated disproof of Proposition 6 (`main.tex:312-316`): it is false that no malicious
TA administrator holding `K_dta` and observed network transcripts can compute `SK_xy`. -/
theorem prop6_not_insider_secure {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY : Id) (privX privY : ZMod q) (kDta : SymKey)
    (nx ny nYother : Nonce) (pubOther : G) (t1 t2 t3 t4 tYother : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support)
    {out : KeyExchange.Outcome (EbakeTranscript lh SymCt AsymCtX AsymCtY) (fun _ ↦ BitVec lh)}
    (hout : out ∈
      (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4).support)
    {m1Y : Step1Msg lh SymCt AsymCtX}
    (hm1Y : m1Y ∈
      (sys.genStep1 (sys.initDeviceSE idY privY kDta) pubOther nYother tYother).support) :
    ¬ (∀ f : SymKey → EbakeTranscript lh SymCt AsymCtX AsymCtY →
          Step1Msg lh SymCt AsymCtX → Option (BitVec lh),
        f kDta out.transcript m1Y ≠ some out.aliceKey) := by
  intro hall
  exact hall (recoverSessionKeyFromKdta sys)
    (prop6_refuted_passive_insider_recovers_sk sys idX idY privX privY kDta nx ny nYother pubOther
      t1 t2 t3 t4 tYother hk hout hm1Y)

/-- Literal negated disproof of Proposition 8 (`main.tex:322-327`): it is false that past session
keys remain unrecoverable after compromise of long-term credentials `(K_dta, r_d^x, r_d^y)`. -/
theorem prop8_not_perfect_forward_secret {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY : Id) (privX privY : ZMod q) (kDta : SymKey)
    (nx ny : Nonce) (t1 t2 t3 t4 : ℕ)
    {out : KeyExchange.Outcome (EbakeTranscript lh SymCt AsymCtX AsymCtY) (fun _ ↦ BitVec lh)}
    (hout : out ∈
      (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4).support) :
    ¬ (∀ f : SymKey → ZMod q → ZMod q → EbakeTranscript lh SymCt AsymCtX AsymCtY →
          Option (BitVec lh),
        f kDta privX privY out.transcript ≠ some out.aliceKey) := by
  intro hall
  exact hall (pfsRecoverFromLongTermKeys sys)
    (prop8_refuted_pfs_long_term_keys sys idX idY privX privY kDta nx ny t1 t2 t3 t4 hout)

end Papers.arxiv_2207_13419
