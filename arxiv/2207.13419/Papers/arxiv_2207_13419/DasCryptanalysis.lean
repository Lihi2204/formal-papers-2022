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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2207_13419.Preliminaries

/-!
# Review and Cryptanalysis of Das et al.'s Scheme (`arXiv:2207.13419`, Sections 3–4)

This module formalizes Section 3 (`main.tex:180-204`) and Section 4 (`main.tex:205-230`) of
`arXiv:2207.13419`:

- **Section 3 (Review of Das et al.)**: System setup, device registration, honest authentication
  verification identities (`U_y = c_x • P`, `W_y = z_x • P`), Diffie–Hellman shared-secret
  symmetry (`K_xy = K'_yx`, `B_xy = B'_yx`), and honest session key agreement under consistent
  hash input ordering.
- **Section 4.1 (Identity Theft / Device Tracking, `main.tex:208-215`)**: Formal proof that
  Messages 1 and 2 carry `ID_x` and `ID_y` in plaintext, enabling deterministic identity extraction
  and exact session linking by a passive eavesdropper.
- **Section 4.2 (Device Impersonation after Capture, `main.tex:216-224`)**: Formal disproof of the
  literal `message 1*` in `main.tex:221-222` (which reuses the old `z_x` with fresh `R_c, TS_c`)
  together with a proof that recomputing `z_c` from the captured private key `Pr_x` yields a valid
  impersonation passing both `U_y` and `W_y` checks for arbitrary fresh `(r_c, TS_c)`.
- **Section 4.3 (MITM Attack, `main.tex:225-230`)**: Formal disproof showing that replacing only
  `SKV_xy` in Message 2 while leaving `Pub_y` and `R_y` untouched is rejected by `D_x`'s
  verification whenever the verification hash separates the distinct session keys.
-/

public section

namespace Papers.arxiv_2207_13419

/-! ### Das et al. Protocol Specification (Section 3, `main.tex:180-204`) -/

/-- Public and trusted-authority parameters for Das et al.'s certificate-based ECC authentication
protocol (`main.tex:186`). -/
structure DasParams (G : Type) [AddCommGroup G] (q : ℕ) [Module (ZMod q) G]
    (Id Digest : Type) where
  /-- Base point `P` of order `q` on the elliptic curve (`main.tex:186`). -/
  basePoint : G
  /-- Trusted authority private key `Pr_TA` (`main.tex:186`). -/
  taPriv : ZMod q
  /-- Hash `h(ID_x || A_x)` mapped into scalars `ZMod q` (`main.tex:190`). -/
  hashId : Id → G → ZMod q
  /-- Signature hash `h(A_x || c_x || R_x || Pub_x || TS_x)` mapped into `ZMod q`
  (`main.tex:196`). -/
  hashSig : G → ZMod q → G → G → ℕ → ZMod q
  /-- Session key derivation hash `h(B || K || TS_y || TS_x || ID_x || ID_y)` (`main.tex:197`). -/
  hashSk : G → G → ℕ → ℕ → Id → Id → Digest
  /-- Session key verification hash `h(SK || TS)` (`main.tex:197`). -/
  hashVer : Digest → ℕ → Digest

/-- Trusted authority public key `Pub_TA = Pr_TA • P` (`main.tex:186`). -/
def DasParams.taPub {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G] {Id Digest : Type}
    (sys : DasParams G q Id Digest) : G :=
  sys.taPriv • sys.basePoint

/-- Device credentials loaded into memory during the Das et al. registration phase
(`main.tex:190`). -/
@[ext] structure DasDeviceCreds (G : Type) (q : ℕ) (Id : Type) where
  /-- Device identity `ID_x`. -/
  id : Id
  /-- Device private key `Pr_x`. -/
  priv : ZMod q
  /-- Auxiliary curve point `A_x = (Pr_x + l_x) • P`. -/
  auxPoint : G
  /-- Certificate scalar `c_x = Pr_TA + (Pr_x + l_x) * h(ID_x || A_x)`. -/
  cert : ZMod q
  /-- Device public key `Pub_x = Pr_x • P`. -/
  pub : G

/-- Registration computation by TA for device `ID_x` with private key `Pr_x` and fresh scalar `l_x`
(`main.tex:190`). -/
def DasParams.register {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G] {Id Digest : Type}
    (sys : DasParams G q Id Digest) (id : Id) (priv lx : ZMod q) : DasDeviceCreds G q Id :=
  let aux := (priv + lx) • sys.basePoint
  { id := id
    priv := priv
    auxPoint := aux
    cert := sys.taPriv + (priv + lx) * sys.hashId id aux
    pub := priv • sys.basePoint }

/-- Message 1 sent from `D_x` to `D_y`: `{TS_x, ID_x, c_x, z_x, A_x, Pub_x, R_x}`
(`main.tex:196`). -/
@[ext] structure DasMsg1 (G : Type) (q : ℕ) (Id : Type) where
  /-- Timestamp `TS_x`. -/
  ts : ℕ
  /-- Plaintext identity `ID_x`. -/
  id : Id
  /-- Certificate scalar `c_x`. -/
  cert : ZMod q
  /-- Signature scalar `z_x`. -/
  sig : ZMod q
  /-- Auxiliary point `A_x`. -/
  auxPoint : G
  /-- Public key `Pub_x`. -/
  pub : G
  /-- Ephemeral curve point `R_x = r_x • P`. -/
  ephem : G

/-- Message 2 sent from `D_y` to `D_x`: `{ID_y, TS_y, A_y, c_y, z_y, SKV_xy, Pub_y, R_y}`
(`main.tex:197`). -/
@[ext] structure DasMsg2 (G : Type) (q : ℕ) (Id Digest : Type) where
  /-- Plaintext identity `ID_y`. -/
  id : Id
  /-- Timestamp `TS_y`. -/
  ts : ℕ
  /-- Auxiliary point `A_y`. -/
  auxPoint : G
  /-- Certificate scalar `c_y`. -/
  cert : ZMod q
  /-- Signature scalar `z_y`. -/
  sig : ZMod q
  /-- Session key verifier `SKV_xy = h(SK_xy || TS_y)`. -/
  skv : Digest
  /-- Public key `Pub_y`. -/
  pub : G
  /-- Ephemeral curve point `R_y = r_y • P`. -/
  ephem : G

/-- Honest construction of Message 1 by `D_x` with ephemeral scalar `r_x` and timestamp `TS_x`
(`main.tex:196`). -/
def DasParams.mkMsg1 {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G] {Id Digest : Type}
    (sys : DasParams G q Id Digest) (dev : DasDeviceCreds G q Id) (rx : ZMod q) (ts : ℕ) :
    DasMsg1 G q Id :=
  let rPoint := rx • sys.basePoint
  { ts := ts
    id := dev.id
    cert := dev.cert
    sig := dev.cert + sys.hashSig dev.auxPoint dev.cert rPoint dev.pub ts * (rx + dev.priv)
    auxPoint := dev.auxPoint
    pub := dev.pub
    ephem := rPoint }

/-- Certificate verification `U = Pub_TA + h(ID || A) • A ?= c • P` (`main.tex:197-198`). -/
def DasParams.verifyU {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G] {Id Digest : Type}
    (sys : DasParams G q Id Digest) (id : Id) (auxPoint : G) (cert : ZMod q) : Prop :=
  sys.taPub + sys.hashId id auxPoint • auxPoint = cert • sys.basePoint

/-- Signature verification `W = c • P + h(A || c || R || Pub || TS) • (R + Pub) ?= z • P`
(`main.tex:197-198`). -/
def DasParams.verifyW {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G] {Id Digest : Type}
    (sys : DasParams G q Id Digest) (auxPoint : G) (cert sig : ZMod q) (ephem pub : G)
    (ts : ℕ) : Prop :=
  cert • sys.basePoint + sys.hashSig auxPoint cert ephem pub ts • (ephem + pub) =
    sig • sys.basePoint

/-- Honest session key computed by responder `D_y` (`main.tex:197`). -/
def DasParams.sessionKeyDy {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]
    {Id Digest : Type} (sys : DasParams G q Id Digest) (devY : DasDeviceCreds G q Id)
    (ry : ZMod q) (tsY : ℕ) (msg1 : DasMsg1 G q Id) : Digest :=
  sys.hashSk (ry • msg1.ephem) (devY.priv • msg1.pub) tsY msg1.ts msg1.id devY.id

/-- Honest construction of Message 2 by `D_y` (`main.tex:197`). -/
def DasParams.mkMsg2 {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G] {Id Digest : Type}
    (sys : DasParams G q Id Digest) (devY : DasDeviceCreds G q Id) (ry : ZMod q) (tsY : ℕ)
    (msg1 : DasMsg1 G q Id) : DasMsg2 G q Id Digest :=
  let rPoint := ry • sys.basePoint
  let sk := sys.sessionKeyDy devY ry tsY msg1
  { id := devY.id
    ts := tsY
    auxPoint := devY.auxPoint
    cert := devY.cert
    sig := devY.cert + sys.hashSig devY.auxPoint devY.cert rPoint devY.pub tsY * (ry + devY.priv)
    skv := sys.hashVer sk tsY
    pub := devY.pub
    ephem := rPoint }

/-- Honest session key computed by initiator `D_x` under consistent argument ordering
(`main.tex:198`). -/
def DasParams.sessionKeyDx {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]
    {Id Digest : Type} (sys : DasParams G q Id Digest) (devX : DasDeviceCreds G q Id)
    (rx : ZMod q) (tsX : ℕ) (msg2 : DasMsg2 G q Id Digest) : Digest :=
  sys.hashSk (rx • msg2.ephem) (devX.priv • msg2.pub) msg2.ts tsX devX.id msg2.id

/-- Verifier check performed by `D_x` upon receiving Message 2: `SKV_xy ?= h(SK'_xy || TS_y)`
(`main.tex:198`). -/
def DasParams.verifySkvDx {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]
    {Id Digest : Type} (sys : DasParams G q Id Digest) (devX : DasDeviceCreds G q Id)
    (rx : ZMod q) (tsX : ℕ) (msg2 : DasMsg2 G q Id Digest) : Prop :=
  msg2.skv = sys.hashVer (sys.sessionKeyDx devX rx tsX msg2) msg2.ts

/-! ### Correctness of Das et al.'s Honest Execution (Section 3) -/

/-- A honestly registered device satisfies the certificate verification identity `U_y = c_x • P`
(`main.tex:197`). -/
theorem das_verifyU_honest {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]
    {Id Digest : Type} (sys : DasParams G q Id Digest) (id : Id) (priv lx : ZMod q) :
    let dev := sys.register id priv lx
    sys.verifyU dev.id dev.auxPoint dev.cert := by
  dsimp only [DasParams.register, DasParams.verifyU, DasParams.taPub]
  rw [smul_smul, mul_comm, ← add_smul]

/-- An honest Message 1 satisfies the signature verification identity `W_y = z_x • P`
(`main.tex:197`). -/
theorem das_verifyW_honest {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]
    {Id Digest : Type} (sys : DasParams G q Id Digest) (id : Id) (priv lx rx : ZMod q) (ts : ℕ) :
    let dev := sys.register id priv lx
    let msg1 := sys.mkMsg1 dev rx ts
    sys.verifyW msg1.auxPoint msg1.cert msg1.sig msg1.ephem msg1.pub msg1.ts := by
  dsimp only [DasParams.register, DasParams.mkMsg1, DasParams.verifyW]
  rw [← add_smul, smul_smul, ← add_smul]

/-- Honest execution of Das et al.'s protocol yields identical static and ephemeral Diffie–Hellman
points `K_xy = K'_yx` and `B_xy = B'_yx` and identical session keys `SK_xy = SK'_xy`, passing
`D_x`'s verifier check (`main.tex:197-199`). -/
theorem das_honest_session_key_agreement {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]
    {Id Digest : Type} (sys : DasParams G q Id Digest) (idX idY : Id)
    (privX lX privY lY rx ry : ZMod q) (tsX tsY : ℕ) :
    let devX := sys.register idX privX lX
    let devY := sys.register idY privY lY
    let msg1 := sys.mkMsg1 devX rx tsX
    let msg2 := sys.mkMsg2 devY ry tsY msg1
    sys.sessionKeyDx devX rx tsX msg2 = sys.sessionKeyDy devY ry tsY msg1 ∧
      sys.verifySkvDx devX rx tsX msg2 := by
  dsimp only [DasParams.register, DasParams.mkMsg1, DasParams.mkMsg2,
    DasParams.sessionKeyDx, DasParams.sessionKeyDy, DasParams.verifySkvDx]
  have hB : rx • (ry • sys.basePoint) = ry • (rx • sys.basePoint) :=
    scalar_smul_comm rx ry sys.basePoint
  have hK : privX • (privY • sys.basePoint) = privY • (privX • sys.basePoint) :=
    scalar_smul_comm privX privY sys.basePoint
  rw [hB, hK]
  exact ⟨rfl, rfl⟩

/-! ### Section 4.1: Identity Theft / Device Tracking (`main.tex:208-215`) -/

/-- Section 4.1 (`main.tex:208-215`): Message 1 transmits `ID_x` in plaintext, so a passive
eavesdropper deterministically recovers `ID_x` and links any two sessions of the same device. -/
theorem das_identity_theft_msg1 {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]
    {Id Digest : Type} (sys : DasParams G q Id Digest) (idX₁ idX₂ : Id)
    (priv₁ l₁ priv₂ l₂ rx₁ rx₂ : ZMod q) (ts₁ ts₂ : ℕ) :
    let msg1a := sys.mkMsg1 (sys.register idX₁ priv₁ l₁) rx₁ ts₁
    let msg1b := sys.mkMsg1 (sys.register idX₂ priv₂ l₂) rx₂ ts₂
    msg1a.id = idX₁ ∧ (msg1a.id = msg1b.id ↔ idX₁ = idX₂) := by
  exact ⟨rfl, Iff.rfl⟩

/-- Section 4.1 (`main.tex:213-214`): Message 2 transmits `ID_y` in plaintext, allowing passive
identity extraction and device tracking of `D_y`. -/
theorem das_identity_theft_msg2 {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]
    {Id Digest : Type} (sys : DasParams G q Id Digest) (idY : Id)
    (privY lY ry : ZMod q) (tsY : ℕ) (msg1 : DasMsg1 G q Id) :
    (sys.mkMsg2 (sys.register idY privY lY) ry tsY msg1).id = idY := by
  rfl

/-! ### Section 4.2: Device Impersonation after Physical Capture (`main.tex:216-224`) -/

/-- Literal `message 1*` from `main.tex:221-222`, which substitutes a fresh `(r_c, TS_c)` while
leaving `z_x` unchanged from the captured Message 1. -/
def dasLiteralImpersonationMsg1 {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]
    {Id Digest : Type} (sys : DasParams G q Id Digest) (orig : DasMsg1 G q Id)
    (rc : ZMod q) (tsC : ℕ) : DasMsg1 G q Id :=
  { orig with ts := tsC, ephem := rc • sys.basePoint }

/-- Formalization note on Section 4.2 (`main.tex:221-222`): keeping the old `z_x` unchanged while
replacing `(R_x, TS_x)` with `(R_c, TS_c)` fails `D_y`'s `W_y ?= z_x • P` verification whenever
the signature hash term changes. -/
theorem das_impersonation_literal_fails {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]
    {Id Digest : Type} (sys : DasParams G q Id Digest) (idX : Id) (privX lX rx rc : ZMod q)
    (tsX tsC : ℕ)
    (hdiff :
      let dev := sys.register idX privX lX
      let rX := rx • sys.basePoint
      let rC := rc • sys.basePoint
      sys.hashSig dev.auxPoint dev.cert rC dev.pub tsC • (rC + dev.pub) ≠
        sys.hashSig dev.auxPoint dev.cert rX dev.pub tsX • (rX + dev.pub)) :
    let dev := sys.register idX privX lX
    let orig := sys.mkMsg1 dev rx tsX
    let forged := dasLiteralImpersonationMsg1 sys orig rc tsC
    ¬ sys.verifyW forged.auxPoint forged.cert forged.sig forged.ephem forged.pub forged.ts := by
  intro dev orig forged hverify
  have hhonest : sys.verifyW orig.auxPoint orig.cert orig.sig orig.ephem orig.pub orig.ts :=
    das_verifyW_honest sys idX privX lX rx tsX
  dsimp only [DasParams.verifyW] at hverify hhonest
  have hsig : forged.sig = orig.sig := rfl
  have hcert : forged.cert = orig.cert := rfl
  rw [hsig, hcert] at hverify
  have heq :
      sys.hashSig forged.auxPoint orig.cert forged.ephem forged.pub forged.ts •
          (forged.ephem + forged.pub) =
        sys.hashSig orig.auxPoint orig.cert orig.ephem orig.pub orig.ts •
          (orig.ephem + orig.pub) :=
    add_left_cancel (hverify.trans hhonest.symm)
  exact hdiff heq

/-- Repaired Section 4.2 impersonation attack (`main.tex:219-222`): after extracting
`{ID_x, Pr_x, A_x, c_x, Pub_x}` from captured device `D_x`, an attacker recomputes
`z_c = c_x + h(A_x || c_x || R_c || Pub_x || TS_c) * (r_c + Pr_x)` and forges a valid
`message 1*` passing both `verifyU` and `verifyW` for any fresh `(r_c, TS_c)`. -/
theorem das_impersonation_repaired_succeeds {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]
    {Id Digest : Type} (sys : DasParams G q Id Digest) (idX : Id) (privX lX rc : ZMod q)
    (tsC : ℕ) :
    let captured := sys.register idX privX lX
    let forged := sys.mkMsg1 captured rc tsC
    sys.verifyU forged.id forged.auxPoint forged.cert ∧
      sys.verifyW forged.auxPoint forged.cert forged.sig forged.ephem forged.pub forged.ts :=
  ⟨das_verifyU_honest sys idX privX lX, das_verifyW_honest sys idX privX lX rc tsC⟩

/-! ### Section 4.3: Disproof of Literal MITM Attack (`main.tex:225-230`) -/

/-- Literal tampered Message 2 from Section 4.3 (`main.tex:228-229`), which replaces only
`SKV_xy` with `h_ver(SK_fake || TS_y)` while forwarding `Pub_y`, `R_y`, and all other fields of
Message 2 unchanged. -/
def dasLiteralMitmMsg2 {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G] {Id Digest : Type}
    (sys : DasParams G q Id Digest) (honestMsg2 : DasMsg2 G q Id Digest) (fakeSk : Digest) :
    DasMsg2 G q Id Digest :=
  { honestMsg2 with skv := sys.hashVer fakeSk honestMsg2.ts }

/-- Disproof of the literal Section 4.3 MITM attack (`main.tex:228-229`): because `D_x` recomputes
`B'_yx = r_x • R_y` and `K'_yx = Pr_x • Pub_y` from the unmodified `Pub_y` and `R_y` in Message 2,
replacing only `SKV_xy` with `h(SK_fake || TS_y)` is rejected by `D_x` whenever `hashVer` separates
`fakeSk` from the honest session key. -/
theorem das_mitm_literal_fails {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]
    {Id Digest : Type} (sys : DasParams G q Id Digest) (idX idY : Id)
    (privX lX privY lY rx ry : ZMod q) (tsX tsY : ℕ) (fakeSk : Digest)
    (hsep :
      let devX := sys.register idX privX lX
      let devY := sys.register idY privY lY
      let msg1 := sys.mkMsg1 devX rx tsX
      sys.hashVer fakeSk tsY ≠ sys.hashVer (sys.sessionKeyDy devY ry tsY msg1) tsY) :
    let devX := sys.register idX privX lX
    let devY := sys.register idY privY lY
    let msg1 := sys.mkMsg1 devX rx tsX
    let honestMsg2 := sys.mkMsg2 devY ry tsY msg1
    let tamperedMsg2 := dasLiteralMitmMsg2 sys honestMsg2 fakeSk
    ¬ sys.verifySkvDx devX rx tsX tamperedMsg2 := by
  intro devX devY msg1 honestMsg2 tamperedMsg2 haccept
  have hagree := (das_honest_session_key_agreement sys idX idY privX lX privY lY rx ry tsX tsY).1
  dsimp only [DasParams.verifySkvDx] at haccept
  have hskEq :
      sys.sessionKeyDx devX rx tsX tamperedMsg2 = sys.sessionKeyDx devX rx tsX honestMsg2 := rfl
  have hskv : tamperedMsg2.skv = sys.hashVer fakeSk tsY := rfl
  have hts : tamperedMsg2.ts = tsY := rfl
  rw [hskEq, hskv, hts, hagree] at haccept
  exact hsep haccept

end Papers.arxiv_2207_13419
