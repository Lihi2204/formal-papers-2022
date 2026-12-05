module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chintan Patela, Ali Kashif Bashirb, Ahmad
   Ali AlZubic, Rutvij H Jhaveri, "EBAKE-SE: A Novel ECC Based Authenticated Key Exchange
   between Industrial IoT Devices using Secure Element", arXiv:2207.13419,
   https://arxiv.org/abs/2207.13419. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import CslibFrontier.Crypto.Computational.KeyExchange
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2207_13419.Preliminaries
import Cslib.Probability.PMF

/-!
# Formal Specification of EBAKE-SE (`arXiv:2207.13419`, Section 5)

This module formalizes the EBAKE-SE authentication and key-exchange protocol from Section 5
(`main.tex:231-258`) of `arXiv:2207.13419` on canonical `Mathlib`, `Cslib`, and `CslibFrontier`
carriers:

- **System Initialization (`main.tex:240-241`)**: `EbakeSystem`, `DeviceSE`, and `TARecord`
  recording the elliptic curve group `G`, base point `P`, single shared secret `K_dta`, device
  parameters `DP_1^x = hash(ID_d^x, r_d^x, K_dta)`, and public keys `Q_d^x = r_d^x • P`.
- **Literal Section 5.2 Specification (`main.tex:245-256`)**: Verbatim timestamp inequality
  `ΔT ≤ T* - T`, Step-1/Step-2 tag input mismatch (`hash(DP_1^x, N_d^x, T_1)` vs.
  `hash(DP_1^x, T_1)`), Step-3 `Z^y` encryption under `Q_d^y`, and asymmetric session-key
  input ordering (`literalSessionKeyDy` vs. `literalSessionKeyDx`).
- **Repaired Section 5.2 Specification**: Fixes those five mechanical transcription discrepancies
  while preserving EBAKE-SE's exact cryptographic design (global `K_dta`,
  `W^x = Enc(K_dta, (ID, r))`, static `Y^x = DP_1^x ⊕ Q_d^y`, unauthenticated `Z^x` under
  `P_d^y = hash(DP_1^y, T_2)`, and `SK_xy = hash(ID_x, N_x, T_1, ID_y, N_y, T_2, K_dta)`),
  instantiated as a `Cslib.Crypto.KeyExchange`.
-/

public section

namespace Papers.arxiv_2207_13419

open Cslib.Crypto

/-! ### System Parameters and Initialization (Section 5.1, `main.tex:240-241`) -/

/-- Cryptographic primitives and public parameters for the EBAKE-SE protocol (`main.tex:240-256`).
All primitives are generic and may be arbitrarily secure (including randomized IND-CCA2/perfectly
secret encryption and random-oracle hashes). -/
structure EbakeSystem (G : Type) [AddCommGroup G] (q : ℕ) [Module (ZMod q) G]
    (lh : ℕ) (Id Nonce SymKey SymCt AsymCtX AsymCtY : Type) where
  /-- Elliptic-curve base point `P : G` (`main.tex:241`). -/
  basePoint : G
  /-- Symmetric encryption scheme for `W^x = Enc(K_dta, (ID_d^x, r_d^x))` (`main.tex:247`). -/
  symEnc : Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme (Id × ZMod q) SymKey SymCt
  /-- ECC public-key encryption for `Z^x = Enc(Q_d^y, (Q_d^x, ID_x, N_d^x, T_1))`
  (`main.tex:247`). -/
  asymEncX : EcPublicKeyEnc G q basePoint (G × Id × Nonce × ℕ) AsymCtX
  /-- ECC public-key encryption for `Z^y = Enc(Q, (ID_y, N_d^y, T_2))` (`main.tex:251`). -/
  asymEncY : EcPublicKeyEnc G q basePoint (Id × Nonce × ℕ) AsymCtY
  /-- Serialization of curve points into `BitVec lh` for `Y^x = DP_1^x ⊕ Q_d^y` (`main.tex:247`). -/
  encodePoint : G → BitVec lh
  /-- Device parameter hash `DP_1^x = hash(ID_d^x, r_d^x, K_dta)` (`main.tex:241`). -/
  hashDp : Id → ZMod q → SymKey → BitVec lh
  /-- Literal Step-1 tag `P_d^x = hash(DP_1^x, N_d^x, T_1)` (`main.tex:247`). -/
  hashPdxLit : BitVec lh → Nonce → ℕ → BitVec lh
  /-- Two-argument authentication tag `hash(DP_1, T)` used for `P_d^x*` and `P_d^y`
  (`main.tex:249, 251`). -/
  hashTag : BitVec lh → ℕ → BitVec lh
  /-- Step-3/4 authentication tag `P_d^TA = hash(DP, ID_x, ID_y, T_3)` (`main.tex:251, 253`). -/
  hashPta : BitVec lh → Id → Id → ℕ → BitVec lh
  /-- Step-4/5 authentication tag `P_d^xx = hash(DP_1^x, Z^y, T_4)` (`main.tex:253, 255`). -/
  hashPxx : BitVec lh → AsymCtY → ℕ → BitVec lh
  /-- Session key derivation hash `SK_xy = hash(ID_1, N_1, T_1, ID_2, N_2, T_2, K_dta)`
  (`main.tex:251, 255`). -/
  hashSk : Id → Nonce → ℕ → Id → Nonce → ℕ → SymKey → BitVec lh
  /-- Maximum allowed timestamp delay `ΔT` (`main.tex:249-255`). -/
  deltaT : ℕ

/-- Secret credentials loaded onto the Secure Element (SE) of device `D_x` during System
Initialization (`main.tex:241`): `⟨ID_d^x, r_d^x, K_dta, DP_1^x⟩`. -/
@[ext] structure DeviceSE (q lh : ℕ) (Id SymKey : Type) where
  /-- Unique device identity `ID_d^x`. -/
  id : Id
  /-- Private scalar `r_d^x`. -/
  priv : ZMod q
  /-- System-wide shared secret `K_dta` (`main.tex:241`). -/
  sharedKey : SymKey
  /-- Device parameter `DP_1^x = hash(ID_d^x, r_d^x, K_dta)`. -/
  dp1 : BitVec lh

/-- Secret record stored by the Trusted Authority (TA) for device `D_x` (`main.tex:241`):
`⟨ID_d^x, DP_1^x, K_dta, Q_d^x⟩`. -/
@[ext] structure TARecord (G : Type) (lh : ℕ) (Id SymKey : Type) where
  /-- Device identity `ID_d^x`. -/
  id : Id
  /-- Device parameter `DP_1^x`. -/
  dp1 : BitVec lh
  /-- System-wide shared secret `K_dta`. -/
  sharedKey : SymKey
  /-- Device public key `Q_d^x = r_d^x • P`. -/
  pub : G

/-- Compute the SE record loaded onto device `D_x` (`main.tex:241`). -/
def EbakeSystem.initDeviceSE {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (id : Id) (priv : ZMod q) (kDta : SymKey) : DeviceSE q lh Id SymKey where
  id := id
  priv := priv
  sharedKey := kDta
  dp1 := sys.hashDp id priv kDta

/-- Compute the TA secret-memory record for device `D_x` (`main.tex:241`). -/
def EbakeSystem.initTARecord {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (id : Id) (priv : ZMod q) (kDta : SymKey) : TARecord G lh Id SymKey where
  id := id
  dp1 := sys.hashDp id priv kDta
  sharedKey := kDta
  pub := priv • sys.basePoint

/-- Projection `id` of `initDeviceSE`. -/
@[simp] theorem EbakeSystem.initDeviceSE_id {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (id : Id) (priv : ZMod q) (kDta : SymKey) :
    (sys.initDeviceSE id priv kDta).id = id := by rfl

/-- Projection `priv` of `initDeviceSE`. -/
@[simp] theorem EbakeSystem.initDeviceSE_priv {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (id : Id) (priv : ZMod q) (kDta : SymKey) :
    (sys.initDeviceSE id priv kDta).priv = priv := by rfl

/-- Projection `sharedKey` of `initDeviceSE`. -/
@[simp] theorem EbakeSystem.initDeviceSE_sharedKey {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (id : Id) (priv : ZMod q) (kDta : SymKey) :
    (sys.initDeviceSE id priv kDta).sharedKey = kDta := by rfl

/-- Projection `dp1` of `initDeviceSE`. -/
@[simp] theorem EbakeSystem.initDeviceSE_dp1 {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (id : Id) (priv : ZMod q) (kDta : SymKey) :
    (sys.initDeviceSE id priv kDta).dp1 = sys.hashDp id priv kDta := by rfl

/-- Projection `id` of `initTARecord`. -/
@[simp] theorem EbakeSystem.initTARecord_id {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (id : Id) (priv : ZMod q) (kDta : SymKey) :
    (sys.initTARecord id priv kDta).id = id := by rfl

/-- Projection `dp1` of `initTARecord`. -/
@[simp] theorem EbakeSystem.initTARecord_dp1 {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (id : Id) (priv : ZMod q) (kDta : SymKey) :
    (sys.initTARecord id priv kDta).dp1 = sys.hashDp id priv kDta := by rfl

/-- Projection `sharedKey` of `initTARecord`. -/
@[simp] theorem EbakeSystem.initTARecord_sharedKey {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (id : Id) (priv : ZMod q) (kDta : SymKey) :
    (sys.initTARecord id priv kDta).sharedKey = kDta := by rfl

/-- Projection `pub` of `initTARecord`. -/
@[simp] theorem EbakeSystem.initTARecord_pub {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (id : Id) (priv : ZMod q) (kDta : SymKey) :
    (sys.initTARecord id priv kDta).pub = priv • sys.basePoint := by rfl

/-! ### Literal Section 5.2 Definitions (`main.tex:245-256`) -/

/-- Literal timestamp check written in Steps 2–5 (`main.tex:249, 251, 253, 255`):
`ΔT ≤ T* - T` (with inverted inequality direction). -/
def literalFresh (deltaT tSent tRecv : ℕ) : Prop :=
  deltaT ≤ tRecv - tSent

/-- Characterization of `literalFresh`. -/
theorem literalFresh_iff (deltaT tSent tRecv : ℕ) :
    literalFresh deltaT tSent tRecv ↔ deltaT ≤ tRecv - tSent :=
  Iff.rfl

/-- Repaired timestamp freshness check: `tSent ≤ tRecv ∧ tRecv - tSent ≤ ΔT`. -/
def repairedFresh (deltaT tSent tRecv : ℕ) : Prop :=
  tSent ≤ tRecv ∧ tRecv - tSent ≤ deltaT

/-- Characterization of `repairedFresh`. -/
theorem repairedFresh_iff (deltaT tSent tRecv : ℕ) :
    repairedFresh deltaT tSent tRecv ↔ tSent ≤ tRecv ∧ tRecv - tSent ≤ deltaT :=
  Iff.rfl

/-- Literal Step-1 tag `P_d^x = hash(DP_1^x, N_d^x, T_1)` (`main.tex:247`). -/
abbrev EbakeSystem.literalStep1Tag {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (seX : DeviceSE q lh Id SymKey) (nx : Nonce) (t1 : ℕ) : BitVec lh :=
  sys.hashPdxLit seX.dp1 nx t1

/-- Literal Step-2 expected tag `P_d^x* = hash(DP_1^x*, T_1)` (`main.tex:249`), omitting `N_d^x`. -/
abbrev EbakeSystem.literalStep2ExpectedTag {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (dp1Star : BitVec lh) (t1 : ℕ) : BitVec lh :=
  sys.hashTag dp1Star t1

/-- Literal Step-3 session key formula computed by `D_y` (`main.tex:251`):
`hash(ID_y, N_d^y, T_1, ID_x, N_d^x, T_2, K_dta)`. -/
abbrev EbakeSystem.literalSessionKeyDy {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY : Id) (nx ny : Nonce) (t1 t2 : ℕ) (kDta : SymKey) : BitVec lh :=
  sys.hashSk idY ny t1 idX nx t2 kDta

/-- Literal Step-5 session key formula computed by `D_x` (`main.tex:255`):
`hash(ID_x, N_d^x, T_1, ID_y, N_d^y, T_2, K_dta)`. -/
abbrev EbakeSystem.literalSessionKeyDx {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY : Id) (nx ny : Nonce) (t1 t2 : ℕ) (kDta : SymKey) : BitVec lh :=
  sys.hashSk idX nx t1 idY ny t2 kDta

/-- Canonical session key shared by `D_x` and `D_y` in the repaired protocol
(`hash(ID_x, N_d^x, T_1, ID_y, N_d^y, T_2, K_dta)`). -/
abbrev EbakeSystem.repairedSessionKey {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY : Id) (nx ny : Nonce) (t1 t2 : ℕ) (kDta : SymKey) : BitVec lh :=
  sys.hashSk idX nx t1 idY ny t2 kDta

/-- Literal Step-3 `Z^y` encryption distribution (`main.tex:251`), which encrypts under `Q_d^y`
instead of `Q_d^x`. -/
def EbakeSystem.literalZyDist {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (pubY : G) (idY : Id) (ny : Nonce) (t2 : ℕ) : PMF AsymCtY :=
  sys.asymEncY.enc pubY (idY, ny, t2)

/-! ### Protocol Messages, Verification Checks, and Execution (Section 5.2) -/

/-- Step-1 message sent from `D_x` to `TA`: `⟨ID_T^x = ⟨W^x, Y^x, Z^x⟩, P_d^x, T_1⟩`
(`main.tex:247`). -/
@[ext] structure Step1Msg (lh : ℕ) (SymCt AsymCtX : Type) where
  /-- Symmetric ciphertext `W^x = Enc(K_dta, (ID_d^x, r_d^x))`. -/
  w : SymCt
  /-- XOR mask `Y^x = DP_1^x ⊕ encodePoint(Q_d^y)`. -/
  y : BitVec lh
  /-- Asymmetric ciphertext `Z^x = Enc(Q_d^y, (Q_d^x, ID_x, N_d^x, T_1))`. -/
  zX : AsymCtX
  /-- Authentication tag `P_d^x`. -/
  pX : BitVec lh
  /-- Timestamp `T_1`. -/
  t1 : ℕ

/-- Step-2 message sent from `TA` to `D_y`: `⟨Z^x, P_d^y, T_2⟩` (`main.tex:249`). -/
@[ext] structure Step2Msg (lh : ℕ) (AsymCtX : Type) where
  /-- Forwarded ciphertext `Z^x`. -/
  zX : AsymCtX
  /-- TA authentication tag `P_d^y = hash(DP_1^y, T_2)`. -/
  pY : BitVec lh
  /-- Timestamp `T_2`. -/
  t2 : ℕ

/-- Step-3 message sent from `D_y` to `TA`: `⟨Z^y, P_d^TA, T_3⟩` (`main.tex:251`). -/
@[ext] structure Step3Msg (lh : ℕ) (AsymCtY : Type) where
  /-- Asymmetric ciphertext `Z^y`. -/
  zY : AsymCtY
  /-- Device-to-TA tag `P_d^TA`. -/
  pTA : BitVec lh
  /-- Timestamp `T_3`. -/
  t3 : ℕ

/-- Step-4 message sent from `TA` to `D_x`: `⟨Z^y, P_d^xx, T_4⟩` (with `P_d^xx` included so
Step 5 can verify it, repairing the omission in `main.tex:253`). -/
@[ext] structure Step4Msg (lh : ℕ) (AsymCtY : Type) where
  /-- Forwarded ciphertext `Z^y`. -/
  zY : AsymCtY
  /-- TA-to-`D_x` authentication tag `P_d^xx = hash(DP_1^x, Z^y, T_4)`. -/
  pXX : BitVec lh
  /-- Timestamp `T_4`. -/
  t4 : ℕ

/-- Complete public transcript of one EBAKE-SE mutual-authentication session
(`main.tex:247-255`). -/
@[ext] structure EbakeTranscript (lh : ℕ) (SymCt AsymCtX AsymCtY : Type) where
  /-- Step 1 (`D_x → TA`). -/
  step1 : Step1Msg lh SymCt AsymCtX
  /-- Step 2 (`TA → D_y`). -/
  step2 : Step2Msg lh AsymCtX
  /-- Step 3 (`D_y → TA`). -/
  step3 : Step3Msg lh AsymCtY
  /-- Step 4 (`TA → D_x`). -/
  step4 : Step4Msg lh AsymCtY

/-- Randomized Step-1 message generation by `D_x` targeting peer public key `pubY`
(repaired tag `P_d^x = hash(DP_1^x, T_1)` matching Step 2). -/
noncomputable def EbakeSystem.genStep1 {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (seX : DeviceSE q lh Id SymKey) (pubY : G) (nx : Nonce) (t1 : ℕ) :
    PMF (Step1Msg lh SymCt AsymCtX) :=
  (sys.symEnc.enc seX.sharedKey (seX.id, seX.priv)).bind fun w ↦
    (sys.asymEncX.enc pubY (seX.priv • sys.basePoint, seX.id, nx, t1)).map fun zX ↦
      { w := w
        y := seX.dp1 ^^^ sys.encodePoint pubY
        zX := zX
        pX := sys.hashTag seX.dp1 t1
        t1 := t1 }

/-- Step-2 decryption of `W^x` performed by `TA` using `K_dta` (`main.tex:249`), returning
`(ID_d^x*, r_d^x*)`. -/
def EbakeSystem.taDecryptW {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (kDta : SymKey) (msg1 : Step1Msg lh SymCt AsymCtX) : Id × ZMod q :=
  sys.symEnc.dec kDta msg1.w

/-- Step-2 verification predicate checked by `TA` on `Step1Msg` at arrival time `t1Recv`
(`main.tex:249`, repaired with `repairedFresh` and equality `=`). -/
def EbakeSystem.taVerifyStep1 {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (kDta : SymKey) (msg1 : Step1Msg lh SymCt AsymCtX) (t1Recv : ℕ) : Prop :=
  let (idStar, rStar) := sys.taDecryptW kDta msg1
  let dp1Star := sys.hashDp idStar rStar kDta
  repairedFresh sys.deltaT msg1.t1 t1Recv ∧ sys.hashTag dp1Star msg1.t1 = msg1.pX

/-- Step-2 XOR recovery of `encodePoint(Q_d^y)` performed by `TA`: `DP_1^x* ⊕ Y^x`
(`main.tex:249`). -/
def EbakeSystem.taRecoverPubYCode {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (kDta : SymKey) (msg1 : Step1Msg lh SymCt AsymCtX) : BitVec lh :=
  let (idStar, rStar) := sys.taDecryptW kDta msg1
  sys.hashDp idStar rStar kDta ^^^ msg1.y

/-- Step-2 message constructed by `TA` for target device `D_y` (`main.tex:249`). -/
def EbakeSystem.mkStep2 {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (taY : TARecord G lh Id SymKey) (zX : AsymCtX) (t2 : ℕ) : Step2Msg lh AsymCtX where
  zX := zX
  pY := sys.hashTag taY.dp1 t2
  t2 := t2

/-- Step-3 verification predicate checked by `D_y` on `Step2Msg` at arrival time `t2Recv`
(`main.tex:251`, repaired with `repairedFresh` and equality `=`). Notice `P_d^y = hash(DP_1^y, T_2)`
does not authenticate `zX`. -/
def EbakeSystem.dyVerifyStep2 {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (seY : DeviceSE q lh Id SymKey) (msg2 : Step2Msg lh AsymCtX) (t2Recv : ℕ) : Prop :=
  repairedFresh sys.deltaT msg2.t2 t2Recv ∧ msg2.pY = sys.hashTag seY.dp1 msg2.t2

/-- Randomized Step-3 message generation by `D_y` after decrypting `(pubX, idX, nx, t1)` from `zX`
(repaired: encrypts `Z^y` under `pubX` and authenticates with `seY.dp1`). -/
noncomputable def EbakeSystem.genStep3 {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (seY : DeviceSE q lh Id SymKey) (pubX : G) (idX : Id) (ny : Nonce) (t2 t3 : ℕ) :
    PMF (Step3Msg lh AsymCtY) :=
  (sys.asymEncY.enc pubX (seY.id, ny, t2)).map fun zY ↦
    { zY := zY
      pTA := sys.hashPta seY.dp1 idX seY.id t3
      t3 := t3 }

/-- Step-4 verification predicate checked by `TA` on `Step3Msg` at arrival time `t3Recv`
(`main.tex:253`, repaired using `taY.dp1` and equality `=`). -/
def EbakeSystem.taVerifyStep3 {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (taX taY : TARecord G lh Id SymKey) (msg3 : Step3Msg lh AsymCtY) (t3Recv : ℕ) : Prop :=
  repairedFresh sys.deltaT msg3.t3 t3Recv ∧
    msg3.pTA = sys.hashPta taY.dp1 taX.id taY.id msg3.t3

/-- Step-4 message constructed by `TA` for initiator `D_x` (`main.tex:253`). -/
def EbakeSystem.mkStep4 {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (taX : TARecord G lh Id SymKey) (zY : AsymCtY) (t4 : ℕ) : Step4Msg lh AsymCtY where
  zY := zY
  pXX := sys.hashPxx taX.dp1 zY t4
  t4 := t4

/-- Step-5 verification predicate checked by `D_x` on `Step4Msg` at arrival time `t4Recv`
(`main.tex:255`, repaired with `repairedFresh` and equality `=`). -/
def EbakeSystem.dxVerifyStep4 {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (seX : DeviceSE q lh Id SymKey) (msg4 : Step4Msg lh AsymCtY) (t4Recv : ℕ) : Prop :=
  repairedFresh sys.deltaT msg4.t4 t4Recv ∧
    msg4.pXX = sys.hashPxx seX.dp1 msg4.zY msg4.t4

/-- Complete honest execution distribution of one repaired EBAKE-SE session between `D_x` and `D_y`
with given nonces `(nx, ny)` and timestamps `(t1, t2, t3, t4)`, producing a
`Cslib.Crypto.KeyExchange.Outcome`. -/
noncomputable def EbakeSystem.honestSessionWithNonces {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY : Id) (privX privY : ZMod q) (kDta : SymKey)
    (nx ny : Nonce) (t1 t2 t3 t4 : ℕ) :
    PMF (KeyExchange.Outcome (EbakeTranscript lh SymCt AsymCtX AsymCtY) (fun _ ↦ BitVec lh)) :=
  let seX := sys.initDeviceSE idX privX kDta
  let seY := sys.initDeviceSE idY privY kDta
  let taX := sys.initTARecord idX privX kDta
  let taY := sys.initTARecord idY privY kDta
  (sys.genStep1 seX taY.pub nx t1).bind fun m1 ↦
    let m2 := sys.mkStep2 taY m1.zX t2
    (sys.genStep3 seY taX.pub idX ny t2 t3).map fun m3 ↦
      let m4 := sys.mkStep4 taX m3.zY t4
      let skY :=
        match sys.asymEncX.dec seY.priv m2.zX with
        | some (_, idX', nx', t1') => sys.repairedSessionKey idX' seY.id nx' ny t1' t2 seY.sharedKey
        | none => 0
      let skX :=
        match sys.asymEncY.dec seX.priv m4.zY with
        | some (idY', ny', t2') => sys.repairedSessionKey seX.id idY' nx ny' t1 t2' seX.sharedKey
        | none => 0
      { transcript := { step1 := m1, step2 := m2, step3 := m3, step4 := m4 }
        aliceKey := skX
        bobKey := skY }

/-- Repaired EBAKE-SE packaged as a canonical `Cslib.Crypto.KeyExchange` protocol sampling uniform
nonces `N_d^x, N_d^y` from a finite nonempty nonce space. -/
noncomputable def EbakeSystem.repairedKeyExchange {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    [Fintype Nonce] [Nonempty Nonce]
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY : Id) (privX privY : ZMod q) (kDta : SymKey) (t1 t2 t3 t4 : ℕ) :
    KeyExchange (EbakeTranscript lh SymCt AsymCtX AsymCtY) (fun _ ↦ BitVec lh) where
  execute _ :=
    (Cslib.Probability.PMF.uniformOfFintype Nonce).bind fun nx ↦
      (Cslib.Probability.PMF.uniformOfFintype Nonce).bind fun ny ↦
        sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4

/-! ### Semantic Support & Projection Lemmas -/

/-- Support characterization for `genStep1`: every message in the support has exact `y`, `pX`, `t1`,
and valid ciphertexts `w` and `zX`. -/
theorem EbakeSystem.mem_support_genStep1_iff {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (seX : DeviceSE q lh Id SymKey) (pubY : G) (nx : Nonce) (t1 : ℕ)
    (m1 : Step1Msg lh SymCt AsymCtX) :
    m1 ∈ (sys.genStep1 seX pubY nx t1).support ↔
      m1.w ∈ (sys.symEnc.enc seX.sharedKey (seX.id, seX.priv)).support ∧
      m1.y = seX.dp1 ^^^ sys.encodePoint pubY ∧
      m1.zX ∈ (sys.asymEncX.enc pubY (seX.priv • sys.basePoint, seX.id, nx, t1)).support ∧
      m1.pX = sys.hashTag seX.dp1 t1 ∧
      m1.t1 = t1 := by
  simp only [EbakeSystem.genStep1, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨w, hw, zX, hz, rfl⟩
    exact ⟨hw, rfl, hz, rfl, rfl⟩
  · rintro ⟨hw, hy, hz, hp, ht⟩
    refine ⟨m1.w, hw, m1.zX, hz, ?_⟩
    cases m1
    simp only [Step1Msg.mk.injEq] at hy hp ht ⊢
    exact ⟨trivial, hy.symm, trivial, hp.symm, ht.symm⟩

/-- Support characterization for `genStep3`. -/
theorem EbakeSystem.mem_support_genStep3_iff {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (seY : DeviceSE q lh Id SymKey) (pubX : G) (idX : Id) (ny : Nonce) (t2 t3 : ℕ)
    (m3 : Step3Msg lh AsymCtY) :
    m3 ∈ (sys.genStep3 seY pubX idX ny t2 t3).support ↔
      m3.zY ∈ (sys.asymEncY.enc pubX (seY.id, ny, t2)).support ∧
      m3.pTA = sys.hashPta seY.dp1 idX seY.id t3 ∧
      m3.t3 = t3 := by
  simp only [EbakeSystem.genStep3, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨zY, hz, rfl⟩
    exact ⟨hz, rfl, rfl⟩
  · rintro ⟨hz, hp, ht⟩
    refine ⟨m3.zY, hz, ?_⟩
    cases m3
    simp only [Step3Msg.mk.injEq] at hp ht ⊢
    exact ⟨trivial, hp.symm, ht.symm⟩

/-- Any `Step1Msg` generated by `genStep1` decrypts under `K_dta` to `(seX.id, seX.priv)`. -/
theorem EbakeSystem.taDecryptW_of_mem_support_genStep1 {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (seX : DeviceSE q lh Id SymKey) (pubY : G) (nx : Nonce) (t1 : ℕ)
    (hk : seX.sharedKey ∈ sys.symEnc.gen.support)
    {m1 : Step1Msg lh SymCt AsymCtX} (hm1 : m1 ∈ (sys.genStep1 seX pubY nx t1).support) :
    sys.taDecryptW seX.sharedKey m1 = (seX.id, seX.priv) := by
  have hw := ((sys.mem_support_genStep1_iff seX pubY nx t1 m1).mp hm1).1
  exact sys.symEnc.correct seX.sharedKey hk (seX.id, seX.priv) m1.w hw

/-- Specialized decryption lemma for an initialized device SE: TA's `taDecryptW` recovers
`(idX, privX)`. -/
theorem EbakeSystem.taDecryptW_of_initDeviceSE {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX : Id) (privX : ZMod q) (kDta : SymKey) (pubY : G) (nx : Nonce) (t1 : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support)
    {m1 : Step1Msg lh SymCt AsymCtX}
    (hm1 : m1 ∈ (sys.genStep1 (sys.initDeviceSE idX privX kDta) pubY nx t1).support) :
    sys.taDecryptW kDta m1 = (idX, privX) := by
  have h := sys.taDecryptW_of_mem_support_genStep1 (sys.initDeviceSE idX privX kDta)
    pubY nx t1 hk hm1
  simpa only [EbakeSystem.initDeviceSE_sharedKey, EbakeSystem.initDeviceSE_id,
    EbakeSystem.initDeviceSE_priv] using h

/-- Specialized decryption lemma for `Z^x` in a Step-1 message from an initialized device SE. -/
theorem EbakeSystem.asymEncX_dec_of_initDeviceSE {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX : Id) (privX privY : ZMod q) (kDta : SymKey) (nx : Nonce) (t1 : ℕ)
    {m1 : Step1Msg lh SymCt AsymCtX}
    (hm1 : m1 ∈
      (sys.genStep1 (sys.initDeviceSE idX privX kDta) (privY • sys.basePoint) nx t1).support) :
    sys.asymEncX.dec privY m1.zX = some (privX • sys.basePoint, idX, nx, t1) := by
  have hz := ((sys.mem_support_genStep1_iff _ _ nx t1 m1).mp hm1).2.2.1
  simp only [EbakeSystem.initDeviceSE_priv, EbakeSystem.initDeviceSE_id] at hz
  exact sys.asymEncX.correct privY _ m1.zX hz

/-- Specialized decryption lemma for `Z^y` in a Step-3 message from an initialized device SE. -/
theorem EbakeSystem.asymEncY_dec_of_initDeviceSE {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idY idX : Id) (privY privX : ZMod q) (kDta : SymKey) (ny : Nonce) (t2 t3 : ℕ)
    {m3 : Step3Msg lh AsymCtY}
    (hm3 : m3 ∈ (sys.genStep3 (sys.initDeviceSE idY privY kDta)
      (privX • sys.basePoint) idX ny t2 t3).support) :
    sys.asymEncY.dec privX m3.zY = some (idY, ny, t2) := by
  have hz := ((sys.mem_support_genStep3_iff _ _ idX ny t2 t3 m3).mp hm3).1
  simp only [EbakeSystem.initDeviceSE_id] at hz
  exact sys.asymEncY.correct privX _ m3.zY hz

/-- Any `Step1Msg` generated by `genStep1` recovers `encodePoint pubY` under TA's XOR step. -/
theorem EbakeSystem.taRecoverPubYCode_of_mem_support_genStep1 {G : Type} [AddCommGroup G]
    {q lh : ℕ} [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX : Id) (privX : ZMod q) (kDta : SymKey) (pubY : G) (nx : Nonce) (t1 : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support)
    {m1 : Step1Msg lh SymCt AsymCtX}
    (hm1 : m1 ∈ (sys.genStep1 (sys.initDeviceSE idX privX kDta) pubY nx t1).support) :
    sys.taRecoverPubYCode kDta m1 = sys.encodePoint pubY := by
  have hdec := sys.taDecryptW_of_mem_support_genStep1 (sys.initDeviceSE idX privX kDta)
    pubY nx t1 hk hm1
  simp only [EbakeSystem.initDeviceSE_sharedKey, EbakeSystem.initDeviceSE_id,
    EbakeSystem.initDeviceSE_priv] at hdec
  have hy := ((sys.mem_support_genStep1_iff _ pubY nx t1 m1).mp hm1).2.1
  dsimp only [EbakeSystem.taRecoverPubYCode]
  rw [hdec, hy, EbakeSystem.initDeviceSE_dp1, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Characterization of `taVerifyStep1`. -/
theorem EbakeSystem.taVerifyStep1_iff {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (kDta : SymKey) (msg1 : Step1Msg lh SymCt AsymCtX) (t1Recv : ℕ) :
    sys.taVerifyStep1 kDta msg1 t1Recv ↔
      repairedFresh sys.deltaT msg1.t1 t1Recv ∧
        sys.hashTag (sys.hashDp (sys.taDecryptW kDta msg1).1 (sys.taDecryptW kDta msg1).2 kDta)
          msg1.t1 = msg1.pX := by
  rfl

/-- Characterization of `dyVerifyStep2`. -/
theorem EbakeSystem.dyVerifyStep2_iff {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (seY : DeviceSE q lh Id SymKey) (msg2 : Step2Msg lh AsymCtX) (t2Recv : ℕ) :
    sys.dyVerifyStep2 seY msg2 t2Recv ↔
      repairedFresh sys.deltaT msg2.t2 t2Recv ∧ msg2.pY = sys.hashTag seY.dp1 msg2.t2 := by
  rfl

/-- Characterization of `taVerifyStep3`. -/
theorem EbakeSystem.taVerifyStep3_iff {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (taX taY : TARecord G lh Id SymKey) (msg3 : Step3Msg lh AsymCtY) (t3Recv : ℕ) :
    sys.taVerifyStep3 taX taY msg3 t3Recv ↔
      repairedFresh sys.deltaT msg3.t3 t3Recv ∧
        msg3.pTA = sys.hashPta taY.dp1 taX.id taY.id msg3.t3 := by
  rfl

/-- Characterization of `dxVerifyStep4`. -/
theorem EbakeSystem.dxVerifyStep4_iff {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (seX : DeviceSE q lh Id SymKey) (msg4 : Step4Msg lh AsymCtY) (t4Recv : ℕ) :
    sys.dxVerifyStep4 seX msg4 t4Recv ↔
      repairedFresh sys.deltaT msg4.t4 t4Recv ∧
        msg4.pXX = sys.hashPxx seX.dp1 msg4.zY msg4.t4 := by
  rfl

/-- Projection `zX` of `mkStep2`. -/
@[simp] theorem EbakeSystem.mkStep2_zX {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (taY : TARecord G lh Id SymKey) (zX : AsymCtX) (t2 : ℕ) :
    (sys.mkStep2 taY zX t2).zX = zX := by rfl

/-- Projection `pY` of `mkStep2`. -/
@[simp] theorem EbakeSystem.mkStep2_pY {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (taY : TARecord G lh Id SymKey) (zX : AsymCtX) (t2 : ℕ) :
    (sys.mkStep2 taY zX t2).pY = sys.hashTag taY.dp1 t2 := by rfl

/-- Projection `t2` of `mkStep2`. -/
@[simp] theorem EbakeSystem.mkStep2_t2 {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (taY : TARecord G lh Id SymKey) (zX : AsymCtX) (t2 : ℕ) :
    (sys.mkStep2 taY zX t2).t2 = t2 := by rfl

/-- Projection `zY` of `mkStep4`. -/
@[simp] theorem EbakeSystem.mkStep4_zY {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (taX : TARecord G lh Id SymKey) (zY : AsymCtY) (t4 : ℕ) :
    (sys.mkStep4 taX zY t4).zY = zY := by rfl

/-- Projection `pXX` of `mkStep4`. -/
@[simp] theorem EbakeSystem.mkStep4_pXX {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (taX : TARecord G lh Id SymKey) (zY : AsymCtY) (t4 : ℕ) :
    (sys.mkStep4 taX zY t4).pXX = sys.hashPxx taX.dp1 zY t4 := by rfl

/-- Projection `t4` of `mkStep4`. -/
@[simp] theorem EbakeSystem.mkStep4_t4 {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (taX : TARecord G lh Id SymKey) (zY : AsymCtY) (t4 : ℕ) :
    (sys.mkStep4 taX zY t4).t4 = t4 := by rfl

/-- `taDecryptW` depends only on the `w` field of `Step1Msg`. -/
theorem EbakeSystem.taDecryptW_with_zX {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (kDta : SymKey) (m1 : Step1Msg lh SymCt AsymCtX) (zAdv : AsymCtX) :
    sys.taDecryptW kDta { m1 with zX := zAdv } = sys.taDecryptW kDta m1 := by rfl

/-- Support characterization for `repairedKeyExchange.execute`. -/
theorem EbakeSystem.mem_support_repairedKeyExchange_iff {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    [Fintype Nonce] [Nonempty Nonce]
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY : Id) (privX privY : ZMod q) (kDta : SymKey) (t1 t2 t3 t4 n : ℕ)
    (out : KeyExchange.Outcome (EbakeTranscript lh SymCt AsymCtX AsymCtY) (fun _ ↦ BitVec lh)) :
    out ∈ ((sys.repairedKeyExchange idX idY privX privY kDta t1 t2 t3 t4).execute n).support ↔
      ∃ nx ny : Nonce,
        out ∈ (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4).support := by
  simp only [EbakeSystem.repairedKeyExchange, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨nx, _, ny, _, h⟩
    exact ⟨nx, ny, h⟩
  · rintro ⟨nx, ny, h⟩
    exact ⟨nx, mem_support_uniformOfFintype nx, ny, mem_support_uniformOfFintype ny, h⟩

/-- Support characterization for `honestSessionWithNonces`: every honest outcome has matching
keys `aliceKey = bobKey = repairedSessionKey idX idY nx ny t1 t2 kDta` and decryptable
transcript ciphertexts. -/
theorem EbakeSystem.mem_support_honestSessionWithNonces {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY : Id) (privX privY : ZMod q) (kDta : SymKey)
    (nx ny : Nonce) (t1 t2 t3 t4 : ℕ)
    {out : KeyExchange.Outcome (EbakeTranscript lh SymCt AsymCtX AsymCtY) (fun _ ↦ BitVec lh)}
    (hout : out ∈
      (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4).support) :
    out.transcript.step1 ∈
        (sys.genStep1 (sys.initDeviceSE idX privX kDta)
          (privY • sys.basePoint) nx t1).support ∧
      out.transcript.step2 =
        sys.mkStep2 (sys.initTARecord idY privY kDta) out.transcript.step1.zX t2 ∧
      out.transcript.step3 ∈
        (sys.genStep3 (sys.initDeviceSE idY privY kDta)
          (privX • sys.basePoint) idX ny t2 t3).support ∧
      out.transcript.step4 =
        sys.mkStep4 (sys.initTARecord idX privX kDta) out.transcript.step3.zY t4 ∧
      out.aliceKey = sys.repairedSessionKey idX idY nx ny t1 t2 kDta ∧
      out.bobKey = sys.repairedSessionKey idX idY nx ny t1 t2 kDta := by
  simp only [EbakeSystem.honestSessionWithNonces, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff] at hout
  rcases hout with ⟨m1, hm1, m3, hm3, rfl⟩
  have hzX : m1.zX ∈ (sys.asymEncX.enc (privY • sys.basePoint)
      (privX • sys.basePoint, idX, nx, t1)).support :=
    ((sys.mem_support_genStep1_iff _ _ nx t1 m1).mp hm1).2.2.1
  have hzY : m3.zY ∈ (sys.asymEncY.enc (privX • sys.basePoint) (idY, ny, t2)).support :=
    ((sys.mem_support_genStep3_iff _ _ idX ny t2 t3 m3).mp hm3).1
  have hdecX : sys.asymEncX.dec privY m1.zX = some (privX • sys.basePoint, idX, nx, t1) :=
    sys.asymEncX.correct privY _ m1.zX hzX
  have hdecY : sys.asymEncY.dec privX m3.zY = some (idY, ny, t2) :=
    sys.asymEncY.correct privX _ m3.zY hzY
  refine ⟨hm1, rfl, hm3, rfl, ?_, ?_⟩
  · dsimp only [EbakeSystem.mkStep4, EbakeSystem.initDeviceSE]
    rw [hdecY]
  · dsimp only [EbakeSystem.mkStep2, EbakeSystem.initDeviceSE]
    rw [hdecX]

end Papers.arxiv_2207_13419
