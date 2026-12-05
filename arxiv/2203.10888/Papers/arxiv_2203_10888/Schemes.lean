module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asmita Samanta, Arpita Maitra, Shion
   Samadder Chaudhury, "Proposal for Quantum Ciphertext-Policy Attribute-Based Encryption",
   arXiv:2203.10888, https://arxiv.org/abs/2203.10888. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.SpanProgram.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Data.ZMod.Basic
public import PaperLib.InformationTheory.Coding.CSSCode
public import Papers.arxiv_2203_10888.BB84Encoding
public import Papers.arxiv_2203_10888.CSSSecretSharing
public import Papers.arxiv_2203_10888.LSSS

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Semi-Quantum and Fully Quantum QCP-ABE Schemes: Correctness and Access Control

This module formalizes Section 4 (Technical Details) and Section 5.1 (Correctness — Theorems 1 and
2) of Samanta, Maitra, and Samadder Chaudhury, *"Proposal for Quantum Ciphertext-Policy
Attribute-Based Encryption"* (`arXiv:2203.10888`, `main.tex:338-471`).

## Main definitions

* `Papers.arxiv_2203_10888.bitsToNat`, `natToBits`, `bitsToZMod`, `zmodToBits`: lossless binary
  encoding between `Fin m → Bool` and integers `< 2 ^ m` (embedded in `ZMod p` for `2 ^ m ≤ p`).
* `Papers.arxiv_2203_10888.SymCipher`: symmetric encryption/decryption interface modeling AA's
  `AES_{2m}` encrypted share storage (`main.tex:369, 374, 420, 425`).
* `Papers.arxiv_2203_10888.SemiQuantumQCPABE`: Semi-Quantum QCP-ABE scheme using BB84 qubit
  encryption, a deterministic stream cipher / PRG, and an LSSS over `ZMod p` (`main.tex:339-384`).
* `Papers.arxiv_2203_10888.FullyQuantumQCPABE`: Fully Quantum QCP-ABE scheme using BB84 qubit
  encryption, a deterministic stream cipher / PRG, and a binary CSS quantum secret sharing scheme
  (`main.tex:386-434`).

## Main results

* `Papers.arxiv_2203_10888.SemiQuantumQCPABE.theorem_1_semiQuantum_correct` and
  `Papers.arxiv_2203_10888.FullyQuantumQCPABE.theorem_1_fullyQuantum_correct`: **Theorem 1**
  (`main.tex:439-456`), exact correctness of both QCP-ABE schemes for authorized users.
* `Papers.arxiv_2203_10888.SemiQuantumQCPABE.theorem_2_semiQuantum_iff`,
  `Papers.arxiv_2203_10888.SemiQuantumQCPABE.theorem_2_semiQuantum_unauthorized_view_indist`,
  `Papers.arxiv_2203_10888.FullyQuantumQCPABE.theorem_2_fullyQuantum_iff`, and
  `Papers.arxiv_2203_10888.FullyQuantumQCPABE.theorem_2_fullyQuantum_unauthorized_indist`:
  **Theorem 2** (`main.tex:458-471`), a data user can reconstruct the seed and decrypt iff their
  attribute set satisfies the access policy.
* `Papers.arxiv_2203_10888.semiQuantum_nonvacuity_witness` and
  `Papers.arxiv_2203_10888.fullyQuantum_nonvacuity_witness`: concrete non-degenerate intended-
  domain instantiations built from the Section 2.5 LSSS example and the Steane `⟦7, 1, 3⟧` CSS
  code.
-/

public section

namespace Papers.arxiv_2203_10888

open Cslib.Circuits Cslib.Crypto.Protocols.SecretSharing Cslib.Quantum InformationTheory

/-! ### Bit-string to integer and `ZMod p` encoding -/

/-- Interpret an `m`-bit string `B : Fin m → Bool` as a natural number `< 2 ^ m` in little-endian
binary (`main.tex:367`). -/
def bitsToNat {m : ℕ} (B : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if B i then 2 ^ i.1 else 0

/-- Extract the low `m` bits of a natural number `n` (`main.tex:378`). -/
def natToBits (m : ℕ) (n : ℕ) : Fin m → Bool :=
  fun i ↦ n.testBit i.1

/-- `bitsToNat B` is strictly less than `2 ^ m`. -/
theorem bitsToNat_lt : ∀ {m : ℕ} (B : Fin m → Bool), bitsToNat B < 2 ^ m
  | 0, _ => by simp [bitsToNat]
  | m + 1, B => by
      rw [bitsToNat, Fin.sum_univ_castSucc]
      have ih : bitsToNat (fun i : Fin m ↦ B i.castSucc) < 2 ^ m := bitsToNat_lt _
      have hsub :
          (∑ i : Fin m, if B i.castSucc then 2 ^ i.castSucc.1 else 0) =
            bitsToNat (fun i : Fin m ↦ B i.castSucc) := rfl
      rw [hsub]
      simp only [Fin.val_last, pow_succ]
      cases B (Fin.last m) <;> simp <;> omega

/-- Recovering bits from `bitsToNat B` returns `B` identically. -/
theorem natToBits_bitsToNat : ∀ {m : ℕ} (B : Fin m → Bool), natToBits m (bitsToNat B) = B
  | 0, B => by
      ext i
      exact Fin.elim0 i
  | m + 1, B => by
      have ih := natToBits_bitsToNat (fun i : Fin m ↦ B i.castSucc)
      have hlt : bitsToNat (fun i : Fin m ↦ B i.castSucc) < 2 ^ m := bitsToNat_lt _
      have hsum :
          bitsToNat B =
            bitsToNat (fun i : Fin m ↦ B i.castSucc) + if B (Fin.last m) then 2 ^ m else 0 := by
        rw [bitsToNat, Fin.sum_univ_castSucc]
        rfl
      ext i
      induction i using Fin.lastCases with
      | last =>
          simp only [natToBits, Fin.val_last, hsum]
          cases hlast : B (Fin.last m)
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            exact Nat.testBit_lt_two_pow hlt
          · simp only [↓reduceIte, add_comm]
            rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
            rfl
      | cast j =>
          simp only [natToBits, Fin.val_castSucc, hsum]
          have hj : j.1 < m := j.2
          cases hlast : B (Fin.last m)
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            exact congrFun ih j
          · simp only [↓reduceIte]
            have hadd :
                (bitsToNat (fun i : Fin m ↦ B i.castSucc) + 2 ^ m).testBit j.1 =
                  (bitsToNat (fun i : Fin m ↦ B i.castSucc)).testBit j.1 := by
              rw [add_comm, Nat.testBit_two_pow_add_gt hj]
            rw [hadd]
            exact congrFun ih j

/-- `bitsToNat` is injective. -/
theorem bitsToNat_injective {m : ℕ} : Function.Injective (@bitsToNat m) := by
  intro B₁ B₂ h
  have := congrArg (natToBits m) h
  rwa [natToBits_bitsToNat, natToBits_bitsToNat] at this

/-- Embed an `m`-bit string into `ZMod p`. -/
def bitsToZMod {m p : ℕ} (B : Fin m → Bool) : ZMod p :=
  (bitsToNat B : ZMod p)

/-- Decode a `ZMod p` element back into an `m`-bit string via its canonical representative. -/
def zmodToBits (m : ℕ) {p : ℕ} (x : ZMod p) : Fin m → Bool :=
  natToBits m x.val

/-- When `2 ^ m ≤ p`, `zmodToBits m ∘ bitsToZMod` is the identity on `Fin m → Bool`. -/
theorem zmodToBits_bitsToZMod {m p : ℕ} (hp : 2 ^ m ≤ p) (B : Fin m → Bool) :
    zmodToBits m (bitsToZMod (p := p) B) = B := by
  have hlt : bitsToNat B < p := lt_of_lt_of_le (bitsToNat_lt B) hp
  have : NeZero p := ⟨by omega⟩
  rw [zmodToBits, bitsToZMod, ZMod.val_natCast_of_lt hlt, natToBits_bitsToNat]

/-- When `2 ^ m ≤ p`, `bitsToZMod` is injective on `Fin m → Bool`. -/
theorem bitsToZMod_injective {m p : ℕ} (hp : 2 ^ m ≤ p) :
    Function.Injective (bitsToZMod (m := m) (p := p)) := by
  intro B₁ B₂ h
  have := congrArg (zmodToBits m) h
  rwa [zmodToBits_bitsToZMod hp, zmodToBits_bitsToZMod hp] at this

/-! ### Symmetric storage cipher interface (AA's `AES_{2m}` layer) -/

/-- Invertible symmetric cipher interface modeling AA's encryption of the secret share collection
`S` into `es` under master secret key `msk` (`main.tex:369, 374, 420, 425`). -/
@[ext]
structure SymCipher (Key Data Cipher : Type*) where
  /-- Encrypt data `d` under secret key `k`. -/
  enc : Key → Data → Cipher
  /-- Decrypt ciphertext `c` under secret key `k`. -/
  dec : Key → Cipher → Data
  /-- Decryption inverts encryption under the same key. -/
  dec_enc : ∀ k d, dec k (enc k d) = d

/-! ### Semi-Quantum QCP-ABE (`main.tex:339-384`) -/

/-- **Semi-Quantum Ciphertext-Policy Attribute-Based Encryption scheme** (`main.tex:339-384`):
encrypts a `2 ^ m`-bit message using BB84 qubits with basis stream `prg B`, and shares the `m`-bit
seed `B` (embedded into `ZMod p` with `2 ^ m ≤ p`) via a linear secret sharing scheme
`lsss : MonotoneSpanProgram (ZMod p) Attr`, while AA encrypts the share table in cloud storage
with `sym`. -/
structure SemiQuantumQCPABE (m p : ℕ) (Attr Key Cipher : Type*)
    [Fact (Nat.Prime p)] where
  /-- Modulus bound ensuring every `m`-bit integer `< 2 ^ m` embeds injectively into `ZMod p`. -/
  mod_ge : 2 ^ m ≤ p
  /-- Linear secret sharing scheme realizing the access policy `𝒜`. -/
  lsss : MonotoneSpanProgram (ZMod p) Attr
  /-- Deterministic stream cipher / PRG expanding `m`-bit seed `B` to `2 ^ m`-bit basis string
  `B'` (`main.tex:352-353`). -/
  prg : (Fin m → Bool) → (Fin (2 ^ m) → Bool)
  /-- Symmetric cipher (`AES_{2m}`) used by AA to encrypt the share collection `S`
  (`main.tex:369`). -/
  sym : SymCipher Key ((a : Attr) → LinearShare lsss a) Cipher

namespace SemiQuantumQCPABE

variable {m p : ℕ} {Attr Key Cipher : Type*} [Fact (Nat.Prime p)]

/-- Encryption algorithm (`main.tex:348-364`): expands seed `B` via `prg` to basis string `B'`
and encodes each bit `M i` as a BB84 qubit in basis `B' i`. -/
noncomputable def encrypt (S : SemiQuantumQCPABE m p Attr Key Cipher)
    (M : Fin (2 ^ m) → Bool) (B : Fin m → Bool) : Fin (2 ^ m) → EuclideanSpace ℂ Bool :=
  bb84Encrypt M (S.prg B)

/-- Every ciphertext qubit produced by `SemiQuantumQCPABE.encrypt` has unit norm. -/
theorem norm_encrypt (S : SemiQuantumQCPABE m p Attr Key Cipher)
    (M : Fin (2 ^ m) → Bool) (B : Fin m → Bool) (i : Fin (2 ^ m)) :
    ‖S.encrypt M B i‖ = 1 := by
  rw [encrypt]
  exact norm_bb84Encrypt M (S.prg B) i

/-- Key Generation algorithm (`main.tex:365-370`): embeds `B` as an integer in `ZMod p`, generates
LSSS shares for all attributes using randomness `k`, and encrypts the share table under `msk`. -/
def keyGen (S : SemiQuantumQCPABE m p Attr Key Cipher)
    (k : LinearKey S.lsss) (B : Fin m → Bool) (msk : Key) : Cipher :=
  S.sym.enc msk (fun a ↦ linearShare S.lsss k (bitsToZMod B) a)

/-- AA share extraction (`main.tex:374-375`): decrypts `es` with `msk` and extracts the shares for
DU's attribute list `al`. -/
def extractShares (S : SemiQuantumQCPABE m p Attr Key Cipher)
    (msk : Key) (es : Cipher) (al : Finset Attr) :
    (i : al) → LinearShare S.lsss i.1 :=
  fun i ↦ S.sym.dec msk es i.1

/-- DU seed reconstruction (`main.tex:378`): runs LSSS linear reconstruction on `al`'s shares and
converts the recovered integer back to an `m`-bit string. -/
noncomputable def reconstructSeed (S : SemiQuantumQCPABE m p Attr Key Cipher)
    (al : Finset Attr) (shares : (i : al) → LinearShare S.lsss i.1) : Fin m → Bool :=
  zmodToBits m (linearReconstruct S.lsss al shares)

/-- DU decryption distribution (`main.tex:376-382`): reconstructs `B`, expands `B' = prg B`, and
measures each ciphertext qubit in basis `B' i`. -/
noncomputable def decryptPMF (S : SemiQuantumQCPABE m p Attr Key Cipher)
    (C : Fin (2 ^ m) → EuclideanSpace ℂ Bool) (hC : ∀ i, ‖C i‖ = 1)
    (al : Finset Attr) (shares : (i : al) → LinearShare S.lsss i.1) :
    PMF (Fin (2 ^ m) → Bool) :=
  bb84DecryptPMF C hC (S.prg (S.reconstructSeed al shares))

/-- **Theorem 1 (Semi-Quantum Correctness)** (`main.tex:439-452`): for any message `M`, seed `B`,
LSSS randomness `k`, master key `msk`, and authorized attribute list `al`, Semi-Quantum decryption
recovers `M` with probability `1`. -/
theorem theorem_1_semiQuantum_correct (S : SemiQuantumQCPABE m p Attr Key Cipher)
    (M : Fin (2 ^ m) → Bool) (B : Fin m → Bool) (k : LinearKey S.lsss) (msk : Key)
    {al : Finset Attr} (hal : S.lsss.Accepts al) :
    S.decryptPMF (S.encrypt M B) (S.norm_encrypt M B) al
        (S.extractShares msk (S.keyGen k B msk) al) = PMF.pure M := by
  have hshares :
      S.extractShares msk (S.keyGen k B msk) al =
        fun i : al ↦ linearShare S.lsss k (bitsToZMod B) i.1 := by
    ext i r
    simp [extractShares, keyGen, S.sym.dec_enc]
  have hseed : S.reconstructSeed al (S.extractShares msk (S.keyGen k B msk) al) = B := by
    rw [hshares, reconstructSeed, linearReconstruct_linearShare S.lsss k (bitsToZMod B) hal,
      zmodToBits_bitsToZMod S.mod_ge B]
  rw [decryptPMF, hseed]
  simp only [encrypt]
  exact bb84DecryptPMF_encrypt_eq_pure M (S.prg B) (S.prg B) rfl

/-- **Theorem 2 (Semi-Quantum Unauthorized Privacy)** (`main.tex:469-471`): if DU's attribute set
`al` does not satisfy `S.lsss`, then under uniform LSSS randomness the distribution of shares
received by DU is identical for every pair of seeds `B₀, B₁`. -/
theorem theorem_2_semiQuantum_unauthorized_view_indist
    (S : SemiQuantumQCPABE m p Attr Key Cipher) {al : Finset Attr} (hunauth : ¬ S.lsss.Accepts al)
    (B₀ B₁ : Fin m → Bool) :
    (linearUniformAccessScheme S.lsss).viewDist
        (Cslib.Probability.PMF.uniformOfFintype (LinearKey S.lsss)) al (bitsToZMod B₀) =
      (linearUniformAccessScheme S.lsss).viewDist
        (Cslib.Probability.PMF.uniformOfFintype (LinearKey S.lsss)) al (bitsToZMod B₁) :=
  (linearUniformAccessScheme S.lsss).viewDist_eq_of_not_authorized
    (Set.mem_singleton _) (by simpa using hunauth) (bitsToZMod B₀) (bitsToZMod B₁)

/-- **Theorem 2 (Semi-Quantum Access-Control Equivalence)** (`main.tex:458-471`): for `1 ≤ m` and
nonempty key space, an attribute list `al` satisfies the access policy `S.lsss` if and only if
there exists a reconstruction function from `al`'s shares that recovers every seed `B` (and hence
decrypts every message `M` with probability `1`). -/
theorem theorem_2_semiQuantum_iff (S : SemiQuantumQCPABE m p Attr Key Cipher)
    [Nonempty Key] (hm : 1 ≤ m) (al : Finset Attr) :
    S.lsss.Accepts al ↔
      ∃ rec : ((i : al) → LinearShare S.lsss i.1) → (Fin m → Bool),
        ∀ (M : Fin (2 ^ m) → Bool) (B : Fin m → Bool) (k : LinearKey S.lsss) (msk : Key),
          rec (S.extractShares msk (S.keyGen k B msk) al) = B ∧
          bb84DecryptPMF (S.encrypt M B) (S.norm_encrypt M B)
            (S.prg (rec (S.extractShares msk (S.keyGen k B msk) al))) = PMF.pure M := by
  constructor
  · intro hal
    refine ⟨S.reconstructSeed al, fun M B k msk ↦ ?_⟩
    have hshares :
        S.extractShares msk (S.keyGen k B msk) al =
          fun i : al ↦ linearShare S.lsss k (bitsToZMod B) i.1 := by
      ext i r
      simp [extractShares, keyGen, S.sym.dec_enc]
    have hseed : S.reconstructSeed al (S.extractShares msk (S.keyGen k B msk) al) = B := by
      rw [hshares, reconstructSeed, linearReconstruct_linearShare S.lsss k (bitsToZMod B) hal,
        zmodToBits_bitsToZMod S.mod_ge B]
    refine ⟨hseed, ?_⟩
    rw [hseed]
    simp only [encrypt]
    exact bb84DecryptPMF_encrypt_eq_pure M (S.prg B) (S.prg B) rfl
  · rintro ⟨rec, hrec⟩
    by_contra hunauth
    obtain ⟨msk⟩ := ‹Nonempty Key›
    obtain ⟨v, hv0, hv_null⟩ := S.lsss.exists_nullVector_of_not_accepts hunauth
    let B₀ : Fin m → Bool := fun _ ↦ false
    let B₁ : Fin m → Bool := fun _ ↦ true
    have hBne : B₀ ≠ B₁ := by
      intro heq
      have h0 := congrFun heq ⟨0, hm⟩
      simp [B₀, B₁] at h0
    let s₀ : ZMod p := bitsToZMod B₀
    let s₁ : ZMod p := bitsToZMod B₁
    let k₀ : LinearKey S.lsss := 0
    let k₁ : LinearKey S.lsss := fun j ↦ (s₁ - s₀) * v j.succ
    have hsame_shares :
        S.extractShares msk (S.keyGen k₀ B₀ msk) al =
          S.extractShares msk (S.keyGen k₁ B₁ msk) al := by
      ext i r
      simp only [extractShares, keyGen, S.sym.dec_enc, linearShare]
      have hcons : Fin.cons s₀ k₀ + (s₁ - s₀) • v = Fin.cons s₁ k₁ := by
        ext j
        induction j using Fin.cases with
        | zero => simp [hv0]
        | succ t => simp [k₀, k₁, smul_eq_mul]
      have hmul := congrArg (fun u ↦ (Matrix.mulVec (S.lsss.matrix i.1) u) r) hcons
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv_null i.1 i.2, smul_zero, add_zero] at hmul
      exact hmul
    have h0 := (hrec (fun _ ↦ false) B₀ k₀ msk).1
    have h1 := (hrec (fun _ ↦ false) B₁ k₁ msk).1
    rw [hsame_shares, h1] at h0
    exact hBne h0.symm

end SemiQuantumQCPABE

/-! ### Fully Quantum QCP-ABE (`main.tex:386-434`) -/

/-- **Fully Quantum Ciphertext-Policy Attribute-Based Encryption scheme** (`main.tex:386-434`):
encrypts a `2 ^ m`-bit message using BB84 qubits with basis stream `prg B`, and shares each bit
`B i` of the `m`-bit seed as a logical qubit `|B i⟩_L` of a binary CSS quantum error-correcting
code `css`, while AA encrypts the share states in cloud storage with `sym`. -/
structure FullyQuantumQCPABE (m : ℕ) (mX mZ Attr Key Cipher : Type*)
    [Fintype mX] [Fintype mZ] [Fintype Attr] [DecidableEq Attr] where
  /-- Binary CSS code encoding each seed bit `B i` across the attributes `Attr`. -/
  css : CSSCode (ZMod 2) mX mZ Attr
  /-- Nontrivial logical `X` codeword `xBar ∈ css.zCode \ css.xStabilizer`. -/
  xBar : Attr → ZMod 2
  /-- `xBar` lies in `css.zCode`. -/
  xBar_mem_zCode : xBar ∈ css.zCode
  /-- `xBar` does not lie in `css.xStabilizer`. -/
  xBar_not_mem_xStabilizer : xBar ∉ css.xStabilizer
  /-- Deterministic stream cipher / PRG expanding `m`-bit seed `B` to `2 ^ m`-bit basis string
  `B'` (`main.tex:398-399`). -/
  prg : (Fin m → Bool) → (Fin (2 ^ m) → Bool)
  /-- Symmetric cipher (`AES_{2m}`) used by AA to encrypt the share collection `S`
  (`main.tex:420`). -/
  sym : SymCipher Key (Fin m → EuclideanSpace ℂ (Attr → ZMod 2)) Cipher

namespace FullyQuantumQCPABE

variable {m : ℕ} {mX mZ Attr Key Cipher : Type*}
  [Fintype mX] [Fintype mZ] [Fintype Attr] [DecidableEq Attr]

/-- Encryption algorithm (`main.tex:394-410`): identical to the Semi-Quantum BB84 encryption. -/
noncomputable def encrypt (F : FullyQuantumQCPABE m mX mZ Attr Key Cipher)
    (M : Fin (2 ^ m) → Bool) (B : Fin m → Bool) : Fin (2 ^ m) → EuclideanSpace ℂ Bool :=
  bb84Encrypt M (F.prg B)

/-- Every ciphertext qubit produced by `FullyQuantumQCPABE.encrypt` has unit norm. -/
theorem norm_encrypt (F : FullyQuantumQCPABE m mX mZ Attr Key Cipher)
    (M : Fin (2 ^ m) → Bool) (B : Fin m → Bool) (i : Fin (2 ^ m)) :
    ‖F.encrypt M B i‖ = 1 := by
  rw [encrypt]
  exact norm_bb84Encrypt M (F.prg B) i

/-- Key Generation algorithm (`main.tex:411-421`): encodes each bit `B i` as logical CSS state
`|B i⟩_L` and encrypts the `m`-state collection under `msk`. -/
noncomputable def keyGen (F : FullyQuantumQCPABE m mX mZ Attr Key Cipher)
    (B : Fin m → Bool) (msk : Key) : Cipher :=
  F.sym.enc msk (fun i ↦ cssLogicalState F.css F.xBar (B i))

/-- AA quantum share extraction (`main.tex:425-426`): decrypts `es` with `msk` and hands DU the
reduced density matrix on DU's attribute qubits `al` for each of the `m` seed positions. -/
noncomputable def extractReducedShares (F : FullyQuantumQCPABE m mX mZ Attr Key Cipher)
    (msk : Key) (es : Cipher) (al : Finset Attr) :
    Fin m → Matrix (al → ZMod 2) (al → ZMod 2) ℂ :=
  fun i ↦
    partialTraceRight
      ((pureState (F.sym.dec msk es i)).submatrix
        (splitCoordsEquiv al).symm (splitCoordsEquiv al).symm)

/-- Extracting reduced shares from `F.keyGen B msk` yields `cssReducedDensity F.css F.xBar al (B i)`
at every seed position `i`. -/
theorem extractReducedShares_keyGen (F : FullyQuantumQCPABE m mX mZ Attr Key Cipher)
    (B : Fin m → Bool) (msk : Key) (al : Finset Attr) (i : Fin m) :
    F.extractReducedShares msk (F.keyGen B msk) al i =
      cssReducedDensity F.css F.xBar al (B i) := by
  rw [cssReducedDensity_eq_partialTraceRight]
  simp [extractReducedShares, keyGen, F.sym.dec_enc]

/-- Every extracted reduced share from `F.keyGen B msk` is a valid density matrix. -/
theorem isDensityMatrix_extractReducedShares_keyGen
    (F : FullyQuantumQCPABE m mX mZ Attr Key Cipher)
    (B : Fin m → Bool) (msk : Key) (al : Finset Attr) (i : Fin m) :
    IsDensityMatrix (F.extractReducedShares msk (F.keyGen B msk) al i) := by
  rw [extractReducedShares_keyGen]
  exact isDensityMatrix_cssReducedDensity F.css F.xBar al (B i)

/-- Outcome probability of measuring the `m` reduced share states `ρs` using per-position POVMs
`M_rec` and obtaining seed `B_out`. -/
noncomputable def reconstructSeedProb (al : Finset Attr)
    (M_rec : Fin m → POVM Bool (al → ZMod 2))
    (ρs : Fin m → Matrix (al → ZMod 2) (al → ZMod 2) ℂ) (B_out : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, (M_rec i).densityProb (ρs i) (B_out i)

/-- Product distribution over reconstructed `m`-bit seeds obtained by measuring each reduced share
state with `M_rec i` (`main.tex:429`). -/
noncomputable def reconstructSeedPMF (al : Finset Attr)
    (M_rec : Fin m → POVM Bool (al → ZMod 2))
    (ρs : Fin m → Matrix (al → ZMod 2) (al → ZMod 2) ℂ)
    (hρs : ∀ i, IsDensityMatrix (ρs i)) : PMF (Fin m → Bool) :=
  PMF.ofFintype
    (fun B_out ↦ ENNReal.ofReal (reconstructSeedProb al M_rec ρs B_out))
    (by
      have hprod : ∀ B_out : Fin m → Bool,
          ENNReal.ofReal (reconstructSeedProb al M_rec ρs B_out) =
            ∏ i : Fin m, ENNReal.ofReal ((M_rec i).densityProb (ρs i) (B_out i)) := by
        intro B_out
        simp only [reconstructSeedProb]
        exact ENNReal.ofReal_prod_of_nonneg (fun i _ ↦
          POVM.densityProb_nonneg (M_rec i) (hρs i).posSemidef (B_out i))
      simp_rw [hprod]
      have hps := Fintype.prod_sum
        (fun (i : Fin m) (y : Bool) ↦ ENNReal.ofReal ((M_rec i).densityProb (ρs i) y))
      rw [← hps]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
          POVM.densityProb_nonneg (M_rec i) (hρs i).posSemidef _),
        POVM.sum_densityProb, (hρs i).trace_eq_one, Complex.one_re, ENNReal.ofReal_one])

/-- Full DU decryption distribution (`main.tex:427-433`): measures the `m` CSS share states to
reconstruct `B`, expands `B' = prg B`, and measures ciphertext `C` in bases `B'`. -/
noncomputable def decryptPMF (F : FullyQuantumQCPABE m mX mZ Attr Key Cipher)
    (C : Fin (2 ^ m) → EuclideanSpace ℂ Bool) (hC : ∀ i, ‖C i‖ = 1)
    (al : Finset Attr) (M_rec : Fin m → POVM Bool (al → ZMod 2))
    (ρs : Fin m → Matrix (al → ZMod 2) (al → ZMod 2) ℂ)
    (hρs : ∀ i, IsDensityMatrix (ρs i)) : PMF (Fin (2 ^ m) → Bool) :=
  (reconstructSeedPMF al M_rec ρs hρs).bind fun B_rec ↦ bb84DecryptPMF C hC (F.prg B_rec)

/-- **Theorem 1 (Fully Quantum Correctness)** (`main.tex:439-456`): for any authorized attribute
list `al` (supporting a logical `Z` operator `z ∈ F.css.xCode` with `z ⬝ᵥ F.xBar = 1`), measuring
the qubits in `T = supp(z) ⊆ al` in the `Z` basis and XORing recovers `B` and decrypts every
message `M` with probability `1`. -/
theorem theorem_1_fullyQuantum_correct (F : FullyQuantumQCPABE m mX mZ Attr Key Cipher)
    (M : Fin (2 ^ m) → Bool) (B : Fin m → Bool) (msk : Key) {al : Finset Attr}
    {z : Attr → ZMod 2} (hz : z ∈ F.css.xCode) (hsupp : ∀ a, z a ≠ 0 → a ∈ al)
    (hdot : dotProduct z F.xBar = 1) :
    let T := Finset.univ.filter fun a ↦ z a ≠ 0
    have hT : T ⊆ al := fun a ha ↦ hsupp a (Finset.mem_filter.mp ha).2
    F.decryptPMF (F.encrypt M B) (F.norm_encrypt M B) al
      (fun _ ↦ cssXorPOVM T hT)
      (F.extractReducedShares msk (F.keyGen B msk) al)
      (F.isDensityMatrix_extractReducedShares_keyGen B msk al) = PMF.pure M := by
  intro T hT
  have hprob : ∀ (B_out : Fin m → Bool) (i : Fin m),
      (cssXorPOVM T hT).densityProb (F.extractReducedShares msk (F.keyGen B msk) al i) (B_out i) =
        if B_out i = B i then 1 else 0 := fun B_out i ↦ by
    rw [extractReducedShares_keyGen]
    exact cssXorPOVM_densityProb_eq F.css hz hdot hsupp (B i) (B_out i)
  have hseed :
      reconstructSeedPMF al (fun _ ↦ cssXorPOVM T hT)
        (F.extractReducedShares msk (F.keyGen B msk) al)
        (F.isDensityMatrix_extractReducedShares_keyGen B msk al) = PMF.pure B := by
    ext B_out
    simp only [reconstructSeedPMF, PMF.ofFintype_apply, PMF.pure_apply, reconstructSeedProb]
    simp_rw [hprob B_out]
    by_cases hB : B_out = B
    · subst hB
      simp
    · have hex : ∃ i : Fin m, B_out i ≠ B i := by
        by_contra hall
        push Not at hall
        exact hB (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hzero : (∏ i : Fin m, if B_out i = B i then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      rw [hzero, ENNReal.ofReal_zero]
      simp [hB]
  rw [decryptPMF, hseed, PMF.pure_bind]
  simp only [encrypt]
  exact bb84DecryptPMF_encrypt_eq_pure M (F.prg B) (F.prg B) rfl

/-- **Theorem 2 (Fully Quantum Unauthorized Secrecy)** (`main.tex:469-471`): if DU's attribute set
`al` does not satisfy `cssAccessStructure F.css F.xBar`, then DU's reduced quantum share states are
identically equal for every pair of seeds `B₀, B₁`. -/
theorem theorem_2_fullyQuantum_unauthorized_indist
    (F : FullyQuantumQCPABE m mX mZ Attr Key Cipher) {al : Finset Attr}
    (hunauth : ¬ (cssAccessStructure F.css F.xBar).authorized al)
    (B₀ B₁ : Fin m → Bool) (msk : Key) (i : Fin m) :
    F.extractReducedShares msk (F.keyGen B₀ msk) al i =
      F.extractReducedShares msk (F.keyGen B₁ msk) al i := by
  rw [extractReducedShares_keyGen, extractReducedShares_keyGen]
  have heq := cssReducedDensity_eq_of_not_authorized F.css F.xBar hunauth
  cases B₀ i <;> cases B₁ i <;> simp [heq]

/-- **Theorem 2 (Fully Quantum Access-Control Equivalence)** (`main.tex:458-471`): for `1 ≤ m` and
nonempty key space, an attribute list `al` satisfies `cssAccessStructure F.css F.xBar` if and only
if there exists a family of POVMs on the `al`-qubits that recovers every seed `B` and decrypts
every message `M` with probability `1`. -/
theorem theorem_2_fullyQuantum_iff (F : FullyQuantumQCPABE m mX mZ Attr Key Cipher)
    [Nonempty Key] (hm : 1 ≤ m) (al : Finset Attr) :
    (cssAccessStructure F.css F.xBar).authorized al ↔
      ∃ M_rec : Fin m → POVM Bool (al → ZMod 2),
        ∀ (M : Fin (2 ^ m) → Bool) (B : Fin m → Bool) (msk : Key),
          reconstructSeedPMF al M_rec
            (F.extractReducedShares msk (F.keyGen B msk) al)
            (F.isDensityMatrix_extractReducedShares_keyGen B msk al) = PMF.pure B ∧
          F.decryptPMF (F.encrypt M B) (F.norm_encrypt M B) al M_rec
            (F.extractReducedShares msk (F.keyGen B msk) al)
            (F.isDensityMatrix_extractReducedShares_keyGen B msk al) = PMF.pure M := by
  constructor
  · intro hal
    obtain ⟨z, hz, hsupp, hdot⟩ := (cssAccessStructure_authorized_iff F.css F.xBar al).mp hal
    let T := Finset.univ.filter fun a ↦ z a ≠ 0
    have hT : T ⊆ al := fun a ha ↦ hsupp a (Finset.mem_filter.mp ha).2
    refine ⟨fun _ ↦ cssXorPOVM T hT, fun M B msk ↦ ?_⟩
    have hdec := F.theorem_1_fullyQuantum_correct M B msk hz hsupp hdot
    have hprob : ∀ (B_out : Fin m → Bool) (i : Fin m),
        (cssXorPOVM T hT).densityProb (F.extractReducedShares msk (F.keyGen B msk) al i) (B_out i) =
          if B_out i = B i then 1 else 0 := fun B_out i ↦ by
      rw [extractReducedShares_keyGen]
      exact cssXorPOVM_densityProb_eq F.css hz hdot hsupp (B i) (B_out i)
    have hseed :
        reconstructSeedPMF al (fun _ ↦ cssXorPOVM T hT)
          (F.extractReducedShares msk (F.keyGen B msk) al)
          (F.isDensityMatrix_extractReducedShares_keyGen B msk al) = PMF.pure B := by
      ext B_out
      simp only [reconstructSeedPMF, PMF.ofFintype_apply, PMF.pure_apply, reconstructSeedProb]
      simp_rw [hprob B_out]
      by_cases hB : B_out = B
      · subst hB; simp
      · have hex : ∃ i : Fin m, B_out i ≠ B i := by
          by_contra hall
          push Not at hall
          exact hB (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        have hzero : (∏ i : Fin m, if B_out i = B i then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
        rw [hzero, ENNReal.ofReal_zero]
        simp [hB]
    exact ⟨hseed, hdec⟩
  · rintro ⟨M_rec, hM⟩
    by_contra hunauth
    obtain ⟨msk⟩ := ‹Nonempty Key›
    let B₀ : Fin m → Bool := fun _ ↦ false
    let B₁ : Fin m → Bool := fun _ ↦ true
    have hBne : B₀ ≠ B₁ := by
      intro heq
      have h0 := congrFun heq ⟨0, hm⟩
      simp [B₀, B₁] at h0
    have hsame :
        F.extractReducedShares msk (F.keyGen B₀ msk) al =
          F.extractReducedShares msk (F.keyGen B₁ msk) al :=
      funext fun i ↦ F.theorem_2_fullyQuantum_unauthorized_indist hunauth B₀ B₁ msk i
    have hpmf0 := (hM (fun _ ↦ false) B₀ msk).1
    have hpmf1 := (hM (fun _ ↦ false) B₁ msk).1
    have hpure : PMF.pure B₀ = PMF.pure B₁ := by
      rw [← hpmf0, ← hpmf1]
      ext B_out
      simp only [reconstructSeedPMF, PMF.ofFintype_apply, reconstructSeedProb, hsame]
    have hval := congrArg (fun p : PMF (Fin m → Bool) ↦ p B₀) hpure
    simp only [PMF.pure_apply, ↓reduceIte] at hval
    have : B₀ = B₁ := by
      by_contra hne
      simp [hne] at hval
    exact hBne this

end FullyQuantumQCPABE

/-! ### Non-degenerate intended-domain joint-hypothesis witnesses -/

/-- Concrete intended-domain witness for Semi-Quantum QCP-ABE (`m = 2`, `p = 5`, Section 2.5
policy `((A ∧ B) ∨ (C ∧ D)) ∧ E` on `Fin 5`): `{A, B, E}` decrypts every 4-bit message with
probability `1`, while `{A, B, C, D}` is unauthorized with identical share distributions for all
seeds. -/
theorem semiQuantum_nonvacuity_witness :
    let _inst5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ∃ (S : SemiQuantumQCPABE 2 5 (Fin 5) (Fin 16)
        ((a : Fin 5) → LinearShare (exampleMSP (ZMod 5)) a)),
      S.lsss = exampleMSP (ZMod 5) ∧
      S.lsss.Accepts {0, 1, 4} ∧
      ¬ S.lsss.Accepts {0, 1, 2, 3} ∧
      (∀ (M : Fin 4 → Bool) (B : Fin 2 → Bool) (k : LinearKey S.lsss) (msk : Fin 16),
        S.decryptPMF (S.encrypt M B) (S.norm_encrypt M B) {0, 1, 4}
          (S.extractShares msk (S.keyGen k B msk) {0, 1, 4}) = PMF.pure M) := by
  intro _inst5
  let S : SemiQuantumQCPABE 2 5 (Fin 5) (Fin 16)
      ((a : Fin 5) → LinearShare (exampleMSP (ZMod 5)) a) :=
    { mod_ge := by decide
      lsss := exampleMSP (ZMod 5)
      prg := fun B j ↦ xor (B ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩) (j.1 ≥ 2)
      sym := { enc := fun _ d ↦ d, dec := fun _ c ↦ c, dec_enc := fun _ _ ↦ rfl } }
  have h2 : (2 : ZMod 5) ≠ 0 := by decide +revert
  have hauth : (exampleMSP (ZMod 5)).Accepts {0, 1, 4} := by
    rw [exampleMSP_accepts_iff h2]
    decide
  have hunauth : ¬ (exampleMSP (ZMod 5)).Accepts {0, 1, 2, 3} := by
    rw [exampleMSP_accepts_iff h2]
    decide
  refine ⟨S, rfl, hauth, hunauth, fun M B k msk ↦ ?_⟩
  exact S.theorem_1_semiQuantum_correct M B k msk hauth

/-- Concrete intended-domain witness for Fully Quantum QCP-ABE (`m = 2`, Steane `⟦7, 1, 3⟧` CSS
code on `Fin 7`): `{2, 4, 6}` (0-indexed `{1, 3, 5}`) is authorized and decrypts every 4-bit
message with probability `1`, while `{1, 2}` (`{0, 1}`) is unauthorized with zero trace distance
between `|0⟩_L` and `|1⟩_L`. -/
theorem fullyQuantum_nonvacuity_witness :
    ∃ (F : FullyQuantumQCPABE 2 (Fin 3) (Fin 3) (Fin 7) (Fin 16)
        (Fin 2 → EuclideanSpace ℂ (Fin 7 → ZMod 2))),
      F.css = steaneCSSCode ∧
      (cssAccessStructure F.css F.xBar).authorized {1, 3, 5} ∧
      ¬ (cssAccessStructure F.css F.xBar).authorized {0, 1} ∧
      (∃ M_rec : Fin 2 → POVM Bool (({1, 3, 5} : Finset (Fin 7)) → ZMod 2),
        ∀ (M : Fin 4 → Bool) (B : Fin 2 → Bool) (msk : Fin 16),
          F.decryptPMF (F.encrypt M B) (F.norm_encrypt M B) {1, 3, 5} M_rec
            (F.extractReducedShares msk (F.keyGen B msk) {1, 3, 5})
            (F.isDensityMatrix_extractReducedShares_keyGen B msk {1, 3, 5}) = PMF.pure M) := by
  let F : FullyQuantumQCPABE 2 (Fin 3) (Fin 3) (Fin 7) (Fin 16)
      (Fin 2 → EuclideanSpace ℂ (Fin 7 → ZMod 2)) :=
    { css := steaneCSSCode
      xBar := steaneAllOnes
      xBar_mem_zCode := steaneAllOnes_mem_zCode
      xBar_not_mem_xStabilizer := steaneAllOnes_not_mem_xStabilizer
      prg := fun B j ↦ xor (B ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩) (j.1 ≥ 2)
      sym := { enc := fun _ d ↦ d, dec := fun _ c ↦ c, dec_enc := fun _ _ ↦ rfl } }
  have hunauth : ¬ (cssAccessStructure steaneCSSCode steaneAllOnes).authorized {0, 1} :=
    steane_not_authorized_of_card_le_two (by decide)
  obtain ⟨M_rec, hM⟩ :=
    (F.theorem_2_fullyQuantum_iff (by decide) {1, 3, 5}).mp steane_authorized_246
  exact ⟨F, rfl, steane_authorized_246, hunauth, M_rec, fun M B msk ↦ (hM M B msk).2⟩

end Papers.arxiv_2203_10888
