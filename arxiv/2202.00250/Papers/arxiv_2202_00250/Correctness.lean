module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahina, Shwetha U, Poorna, Supriya, Rama
   Moorthy H, Dr. Vasudeva, "Securing the data in cloud using Algebra Homomorphic Encryption
   scheme based on updated Elgamal(AHEE)", arXiv:2202.00250, https://arxiv.org/abs/2202.00250.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00250.Defs
public import CslibFrontier.Crypto.Protocols.PKE.ExplicitCoin
public import CslibFrontier.Crypto.Computational.ElGamal.ExplicitCoin
public import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
public import CslibFrontier.Crypto.Computational.ElGamal

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Module.ZMod

/-!
# Correctness, `E₁` Collapse, Cloud Double-Encryption, and ElGamal Bridges (`arXiv:2202.00250`)

This module establishes the exact correctness and structural properties of the AHEE scheme from
Figure 2 (Steps 1–6, `paper.md:107-125`) and the client-server cloud transfer/retrieval protocol
from Section 4 (`paper.md:129-155`) of `arXiv:2202.00250`:

1. **Exact collapse of `E₁` modulo `p`**: Because `N = p * q`, reducing `E₁(M) = (M + r * p) mod N`
   modulo `p` erases `r * p` identically (`projModP_encryptE1`, `encryptE1Nat_mod_p`). Consequently,
   the full ciphertext `E_g(M)` is completely independent of both the inner randomness `r` and the
   second prime `q` (`encryptEg_indep_r`, `encryptEgNat_indep_q`), collapsing directly to
   multiplicative ElGamal over `GF(p)`.
2. **Decryption correctness (Figure 2, Step 6, `paper.md:120`)**: For all `M, r, k`,
   `D_g(E_g(M)) = M` in `ZMod p`, and in `ℕ` for `M < p` (`decryptDg_encryptEg`,
   `decryptDgNat_encryptEgNat`), with sharpness witness `decryptDgNat_encryptEgNat_wraparound`
   showing wrap-around at `M = p`.
3. **Canonical `CslibFrontier` PKE instantiation**: Wraps AHEE as a
   `Cslib.Crypto.Protocols.ExplicitCoinPKE` and `Cslib.Crypto.PKE`, proving `PKE.Correct` and
   `ExplicitCoinPKE.DeltaCorrect 0`.
4. **Section 4 Cloud Storage Transfer/Retrieval (`paper.md:141-155`)**: Composes AHEE with an
   arbitrary outer server `Cslib.Crypto.PKE` scheme and proves end-to-end correctness
   (`cloudStoragePKE_correct`).
5. **Exact structural bridges to upstream `CslibFrontier` ElGamal**: Connects AHEE on `(ZMod p)ˣ`
   to `Cslib.Crypto.elGamalExplicitCoinPKEWith` and on prime-order Schnorr subgroups to
   `Cslib.Crypto.schnorrGroups.elGamalEncrypt` / `elGamalDecrypt`.

## Main definitions

- `Papers.arxiv_2202_00250.AHEEGroup.explicitCoinPKE`: `ExplicitCoinPKE` model of AHEE.
- `Papers.arxiv_2202_00250.AHEEGroup.uniformExplicitCoinPKE`: uniform-key/coin AHEE PKE.
- `Papers.arxiv_2202_00250.cloudStoragePKE`: Section 4 double-encryption cloud PKE.
- `Papers.arxiv_2202_00250.schnorrAHEEEncryptEg`: AHEE encryption on a Schnorr subgroup.

## Main results

- `Papers.arxiv_2202_00250.AHEEKey.encryptEg_eq_elGamal`: `E_g` collapses to `(g ^ k, y ^ k * M)`.
- `Papers.arxiv_2202_00250.AHEEKey.decryptDg_encryptEg`: exact decryption in `ZMod p`.
- `Papers.arxiv_2202_00250.AHEEKey.decryptDgNat_encryptEgNat`: `ℕ` decryption for `M < p`.
- `Papers.arxiv_2202_00250.AHEEGroup.explicitCoinPKE_correct`: `Cslib.Crypto.PKE.Correct`.
- `Papers.arxiv_2202_00250.cloudStoragePKE_correct`: end-to-end cloud round-trip correctness.
- `Papers.arxiv_2202_00250.schnorrAHEEEncryptEg_eq_elGamal`: exact Schnorr ElGamal identity.
-/

public section

namespace Papers.arxiv_2202_00250

open Cslib Cslib.Crypto Cslib.Crypto.Protocols

/-! ### Collapse of the Inner Layer `E₁` Modulo `p` -/

namespace AHEEGroup

/-- Reducing Step 5.1 encryption `E₁(M) = (M + r * p) mod N` modulo `p` recovers `M mod p`
identically, independent of `r` and `q` (since `p ∣ N = p * q`). -/
@[simp]
theorem projModP_encryptE1 (G : AHEEGroup) (M r : ℤ) :
    G.projModP (G.encryptE1 M r) = (M : ZMod G.p) := by
  rw [G.encryptE1_eq, map_intCast]
  push_cast
  simp

/-- Natural-number form of the `E₁` collapse: `((M + r * p) % (p * q)) % p = M % p`. -/
@[simp]
theorem encryptE1Nat_mod_p (G : AHEEGroup) (M r : ℕ) :
    G.encryptE1Nat M r % G.p = M % G.p := by
  rw [G.encryptE1Nat_eq, G.modulus_eq, Nat.mod_mul_right_mod, Nat.add_mul_mod_self_right]

end AHEEGroup

namespace AHEEKey

/-- Because `E₁(M) ≡ M (mod p)`, AHEE outer encryption `E_g(M)` collapses identically to
multiplicative ElGamal `(g ^ k, y ^ k * M)` in `ZMod p × ZMod p`. -/
theorem encryptEg_eq_elGamal (K : AHEEKey) (M r k : ℤ) :
    K.encryptEg M r k =
      (((K.gUnit ^ k : (ZMod K.p)ˣ) : ZMod K.p),
        ((K.yUnit ^ k : (ZMod K.p)ˣ) : ZMod K.p) * (M : ZMod K.p)) := by
  rw [K.encryptEg_eq, K.projModP_encryptE1]

/-- The outer AHEE ciphertext `E_g(M)` is completely independent of the Step 5.1 randomness `r`. -/
theorem encryptEg_indep_r (K : AHEEKey) (M r₁ r₂ k : ℤ) :
    K.encryptEg M r₁ k = K.encryptEg M r₂ k := by
  rw [K.encryptEg_eq_elGamal M r₁ k, K.encryptEg_eq_elGamal M r₂ k]

/-- Natural-number form of the collapse:
`E_g(M) = (g ^ k % p, (y ^ k * M) % p)`, independent of `r` and `q`. -/
theorem encryptEgNat_eq_elGamal (K : AHEEKey) (M r k : ℕ) :
    K.encryptEgNat M r k = (K.g ^ k % K.p, (K.publicKeyNat ^ k * M) % K.p) := by
  refine Prod.ext (K.encryptEgNat_fst M r k) ?_
  rw [K.encryptEgNat_snd, Nat.mul_mod, K.encryptE1Nat_mod_p, ← Nat.mul_mod]

/-- Natural-number outer encryption `E_g` is completely independent of Step 5.1 randomness `r`. -/
theorem encryptEgNat_indep_r (K : AHEEKey) (M r₁ r₂ k : ℕ) :
    K.encryptEgNat M r₁ k = K.encryptEgNat M r₂ k := by
  rw [K.encryptEgNat_eq_elGamal M r₁ k, K.encryptEgNat_eq_elGamal M r₂ k]

/-- Natural-number outer encryption `E_g` is completely independent of the confidential second
prime `q` (and hence of `N = p * q`). -/
theorem encryptEgNat_indep_q (K₁ K₂ : AHEEKey)
    (hp : K₁.p = K₂.p) (hg : K₁.g = K₂.g) (hx : K₁.x = K₂.x) (M r k : ℕ) :
    K₁.encryptEgNat M r k = K₂.encryptEgNat M r k := by
  rw [K₁.encryptEgNat_eq_elGamal, K₂.encryptEgNat_eq_elGamal, K₁.publicKeyNat_eq,
    K₂.publicKeyNat_eq, hp, hg, hx]

/-! ### Decryption Correctness (Figure 2, Step 6, `paper.md:120`) -/

/-- **Decryption correctness of AHEE in `ZMod p`** (Figure 2, Step 6, `paper.md:120`;
Section 4, `paper.md:131`): for all integer plaintexts `M` and random integers `r, k`,
`D_g(E_g(M)) = M` in `ZMod p`. -/
theorem decryptDg_encryptEg (K : AHEEKey) (M r k : ℤ) :
    K.decryptDg (K.encryptEg M r k) = (M : ZMod K.p) := by
  let _ : Fact K.p.Prime := ⟨K.hp⟩
  rw [encryptEg_eq_elGamal, K.decryptDg_eq]
  have hpow : (((K.gUnit ^ k : (ZMod K.p)ˣ) : ZMod K.p)) ^ K.x =
      ((K.yUnit ^ k : (ZMod K.p)ˣ) : ZMod K.p) := by
    rw [← Units.val_pow_eq_pow_val, K.yUnit_eq, ← zpow_natCast, ← zpow_mul,
      mul_comm k (K.x : ℤ), zpow_mul, zpow_natCast]
  rw [hpow, mul_comm (((K.yUnit ^ k : (ZMod K.p)ˣ) : ZMod K.p)), mul_assoc,
    mul_inv_cancel₀ (Units.ne_zero _), mul_one]

/-- Natural-number decryption recovers `M % p` for every `M, r, k : ℕ`. -/
theorem decryptDgNat_encryptEgNat_mod (K : AHEEKey) (M r k : ℕ) :
    K.decryptDgNat (K.encryptEgNat M r k) = M % K.p := by
  let _ : NeZero K.p := ⟨K.hp.ne_zero⟩
  rw [K.decryptDgNat_eq, K.natCast_encryptEgNat_fst, K.natCast_encryptEgNat_snd,
    K.decryptDg_encryptEg, Int.cast_natCast, ZMod.val_natCast]

/-- **Natural-number decryption correctness** (Figure 2, Step 6, `paper.md:120`):
every plaintext `M < p` is recovered exactly by `D_g(E_g(M)) = M`. -/
theorem decryptDgNat_encryptEgNat (K : AHEEKey) {M : ℕ} (hM : M < K.p) (r k : ℕ) :
    K.decryptDgNat (K.encryptEgNat M r k) = M := by
  rw [K.decryptDgNat_encryptEgNat_mod, Nat.mod_eq_of_lt hM]

/-- Sharpness of the domain bound `M < p`: encrypting `M = p` decrypts to `0 ≠ p`. -/
theorem decryptDgNat_encryptEgNat_wraparound (K : AHEEKey) (r k : ℕ) :
    K.decryptDgNat (K.encryptEgNat K.p r k) = 0 ∧
      K.decryptDgNat (K.encryptEgNat K.p r k) ≠ K.p := by
  rw [K.decryptDgNat_encryptEgNat_mod, Nat.mod_self]
  exact ⟨rfl, K.hp.ne_zero.symm⟩

end AHEEKey

/-! ### Canonical `CslibFrontier` `ExplicitCoinPKE` and `PKE` Instantiation -/

namespace AHEEGroup

/-- AHEE instantiated as a `Cslib.Crypto.Protocols.ExplicitCoinPKE` for a fixed prime-and-root
setup `G`, parameterized by a secret-exponent sampler `keySampler : ProbComp (Fin G.p)` and
an encryption-coin sampler `coinSampler : ProbComp (ℕ × ℕ)` drawing `(r, k)`
(Figure 2, Steps 3–6, `paper.md:111-120`). -/
@[expose]
def explicitCoinPKE (G : AHEEGroup)
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ)) :
    ExplicitCoinPKE (ZMod G.p) (Fin G.p) (ZMod G.p) (ℕ × ℕ) (ZMod G.p × ZMod G.p) where
  keyGen := do
    let x ← keySampler
    return ((G.g : ZMod G.p) ^ x.val, x)
  sampleCoins := coinSampler
  encDet pk m rc :=
    ((G.g : ZMod G.p) ^ rc.2,
      pk ^ rc.2 * G.projModP (G.encryptE1 (m.val : ℤ) (rc.1 : ℤ)))
  dec sk ct := some ((G.withSecret sk.val sk.isLt).decryptDg ct)

/-- Key generation projection of `explicitCoinPKE`. -/
theorem explicitCoinPKE_keyGen (G : AHEEGroup)
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ)) :
    (G.explicitCoinPKE keySampler coinSampler).keyGen =
      (do let x ← keySampler; return ((G.g : ZMod G.p) ^ x.val, x)) := rfl

/-- Coin sampler projection of `explicitCoinPKE`. -/
theorem explicitCoinPKE_sampleCoins (G : AHEEGroup)
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ)) :
    (G.explicitCoinPKE keySampler coinSampler).sampleCoins = coinSampler := rfl

/-- Deterministic encryption projection of `explicitCoinPKE`. -/
theorem explicitCoinPKE_encDet (G : AHEEGroup)
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ))
    (pk m : ZMod G.p) (rc : ℕ × ℕ) :
    (G.explicitCoinPKE keySampler coinSampler).encDet pk m rc =
      ((G.g : ZMod G.p) ^ rc.2,
        pk ^ rc.2 * G.projModP (G.encryptE1 (m.val : ℤ) (rc.1 : ℤ))) := rfl

/-- Decryption projection of `explicitCoinPKE`. -/
theorem explicitCoinPKE_dec (G : AHEEGroup)
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ))
    (sk : Fin G.p) (ct : ZMod G.p × ZMod G.p) :
    (G.explicitCoinPKE keySampler coinSampler).dec sk ct =
      some ((G.withSecret sk.val sk.isLt).decryptDg ct) := rfl

/-- On an honest public key `y = g ^ x`, `explicitCoinPKE.encDet` coincides with
`AHEEKey.encryptEg`. -/
theorem explicitCoinPKE_encDet_eq_encryptEg (G : AHEEGroup)
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ))
    (x : Fin G.p) (m : ZMod G.p) (r k : ℕ) :
    (G.explicitCoinPKE keySampler coinSampler).encDet ((G.g : ZMod G.p) ^ x.val) m (r, k) =
      (G.withSecret x.val x.isLt).encryptEg (m.val : ℤ) (r : ℤ) (k : ℤ) := by
  rw [G.explicitCoinPKE_encDet, (G.withSecret x.val x.isLt).encryptEg_eq,
    (G.withSecret x.val x.isLt).yUnit_eq]
  change ((G.g : ZMod G.p) ^ k,
      ((G.g : ZMod G.p) ^ x.val) ^ k * G.projModP (G.encryptE1 (m.val : ℤ) (r : ℤ))) =
    (((G.gUnit ^ (k : ℤ) : (ZMod G.p)ˣ) : ZMod G.p),
      (((G.gUnit ^ x.val) ^ (k : ℤ) : (ZMod G.p)ˣ) : ZMod G.p) *
        G.projModP (G.encryptE1 (m.val : ℤ) (r : ℤ)))
  rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, G.coe_gUnit]

/-- **Perfect PKE correctness of AHEE** in `Cslib.Crypto.PKE.Correct`, for any key sampler and
any coin sampler. -/
theorem explicitCoinPKE_correct (G : AHEEGroup)
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ)) :
    (G.explicitCoinPKE keySampler coinSampler).toPKE.Correct := by
  let _ : NeZero G.p := ⟨G.hp.ne_zero⟩
  intro keys hkeys m ct hct
  simp only [ExplicitCoinPKE.toPKE, explicitCoinPKE, ExplicitCoinPKE.encrypt,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure,
    Set.mem_singleton_iff] at hkeys hct
  obtain ⟨x, _, rfl⟩ := hkeys
  obtain ⟨⟨r, k⟩, _, rfl⟩ := hct
  change some ((G.withSecret x.val x.isLt).decryptDg
    ((G.explicitCoinPKE keySampler coinSampler).encDet ((G.g : ZMod G.p) ^ x.val) m (r, k))) =
    some m
  rw [G.explicitCoinPKE_encDet_eq_encryptEg, AHEEKey.decryptDg_encryptEg, Int.cast_natCast]
  exact congrArg some (ZMod.natCast_zmod_val m)

/-- **Zero decryption-failure probability (`DeltaCorrect 0`)** of AHEE in
`Cslib.Crypto.Protocols.ExplicitCoinPKE.DeltaCorrect`. -/
theorem explicitCoinPKE_deltaCorrect_zero (G : AHEEGroup) [NeZero G.p]
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ)) :
    (G.explicitCoinPKE keySampler coinSampler).DeltaCorrect 0 := by
  apply ExplicitCoinPKE.deltaCorrect_zero_of_perfect
  intro pk sk hkeys m rc hrc
  have hct : (G.explicitCoinPKE keySampler coinSampler).encDet pk m rc ∈
      (ProbComp.eval ((G.explicitCoinPKE keySampler coinSampler).toPKE.encrypt pk m)).support := by
    simp only [ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff]
    exact ⟨rc, hrc, rfl⟩
  exact G.explicitCoinPKE_correct keySampler coinSampler (pk, sk) hkeys m _ hct

/-- Uniform-key, uniform-coin instantiation of AHEE as an `ExplicitCoinPKE`: samples `x ←$ Fin p`,
`r ←$ Fin q`, and `k ←$ Fin (p - 1)`. -/
@[expose]
noncomputable def uniformExplicitCoinPKE (G : AHEEGroup) :
    ExplicitCoinPKE (ZMod G.p) (Fin G.p) (ZMod G.p) (ℕ × ℕ) (ZMod G.p × ZMod G.p) :=
  let _ : Nonempty (Fin G.p) := ⟨⟨0, G.p_pos⟩⟩
  let _ : Nonempty (Fin G.q) := ⟨⟨0, G.q_pos⟩⟩
  let _ : Nonempty (Fin (G.p - 1)) := ⟨⟨0, G.p_sub_one_pos⟩⟩
  G.explicitCoinPKE (ProbComp.uniform (Fin G.p)) do
    let r ← ProbComp.uniform (Fin G.q)
    let k ← ProbComp.uniform (Fin (G.p - 1))
    return (r.val, k.val)

/-- The uniform AHEE PKE satisfies `Cslib.Crypto.PKE.Correct`. -/
theorem uniformExplicitCoinPKE_correct (G : AHEEGroup) :
    G.uniformExplicitCoinPKE.toPKE.Correct :=
  G.explicitCoinPKE_correct _ _

end AHEEGroup

/-! ### Section 4 Cloud Storage Transfer & Retrieval Protocol (`paper.md:141-155`) -/

/-- **Section 4 Cloud Storage Protocol (`paper.md:141-155`)**: composes client-side AHEE encryption
with an arbitrary outer server encryption scheme `server : PKE SPK SSK (ZMod G.p × ZMod G.p) SCT`.
In the Transfer phase (`encrypt`), the client encrypts `m` with AHEE and then encrypts the
resulting ciphertext `(a, b)` under `server`; in Retrieval (`decrypt`), the client decrypts
with `server` and then applies AHEE decryption `D_g`. -/
@[expose]
def cloudStoragePKE {SPK SSK SCT : Type} (G : AHEEGroup)
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ))
    (server : PKE SPK SSK (ZMod G.p × ZMod G.p) SCT) :
    PKE (ZMod G.p × SPK) (Fin G.p × SSK) (ZMod G.p) SCT where
  keyGen := do
    let aheeKeys ← (G.explicitCoinPKE keySampler coinSampler).toPKE.keyGen
    let serverKeys ← server.keyGen
    return ((aheeKeys.1, serverKeys.1), (aheeKeys.2, serverKeys.2))
  encrypt pk m := do
    let ctAhee ← (G.explicitCoinPKE keySampler coinSampler).toPKE.encrypt pk.1 m
    server.encrypt pk.2 ctAhee
  decrypt sk ct :=
    match server.decrypt sk.2 ct with
    | none => none
    | some ctAhee => (G.explicitCoinPKE keySampler coinSampler).toPKE.decrypt sk.1 ctAhee

/-- Key generation projection of `cloudStoragePKE`. -/
theorem cloudStoragePKE_keyGen {SPK SSK SCT : Type} (G : AHEEGroup)
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ))
    (server : PKE SPK SSK (ZMod G.p × ZMod G.p) SCT) :
    (cloudStoragePKE G keySampler coinSampler server).keyGen =
      (do
        let aheeKeys ← (G.explicitCoinPKE keySampler coinSampler).toPKE.keyGen
        let serverKeys ← server.keyGen
        return ((aheeKeys.1, serverKeys.1), (aheeKeys.2, serverKeys.2))) := rfl

/-- Encryption projection of `cloudStoragePKE`. -/
theorem cloudStoragePKE_encrypt {SPK SSK SCT : Type} (G : AHEEGroup)
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ))
    (server : PKE SPK SSK (ZMod G.p × ZMod G.p) SCT)
    (pk : ZMod G.p × SPK) (m : ZMod G.p) :
    (cloudStoragePKE G keySampler coinSampler server).encrypt pk m =
      (do
        let ctAhee ← (G.explicitCoinPKE keySampler coinSampler).toPKE.encrypt pk.1 m
        server.encrypt pk.2 ctAhee) := rfl

/-- Decryption projection of `cloudStoragePKE`. -/
theorem cloudStoragePKE_decrypt {SPK SSK SCT : Type} (G : AHEEGroup)
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ))
    (server : PKE SPK SSK (ZMod G.p × ZMod G.p) SCT)
    (sk : Fin G.p × SSK) (ct : SCT) :
    (cloudStoragePKE G keySampler coinSampler server).decrypt sk ct =
      match server.decrypt sk.2 ct with
      | none => none
      | some ctAhee => (G.explicitCoinPKE keySampler coinSampler).toPKE.decrypt sk.1 ctAhee := rfl

/-- **End-to-end correctness of the Section 4 Transfer/Retrieval protocol (`paper.md:141-155`)**:
whenever the outer server encryption scheme is correct, transferring a plaintext to the cloud and
retrieving it recovers the original plaintext exactly. -/
theorem cloudStoragePKE_correct {SPK SSK SCT : Type} (G : AHEEGroup)
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ))
    (server : PKE SPK SSK (ZMod G.p × ZMod G.p) SCT) (hserver : server.Correct) :
    (cloudStoragePKE G keySampler coinSampler server).Correct := by
  intro keys hkeys m ct hct
  simp only [cloudStoragePKE, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hkeys hct
  obtain ⟨aheeKeys, haheeKeys, serverKeys, hserverKeys, rfl⟩ := hkeys
  obtain ⟨ctAhee, hctAhee, hct⟩ := hct
  simp only [cloudStoragePKE]
  rw [hserver serverKeys hserverKeys ctAhee ct hct]
  exact G.explicitCoinPKE_correct keySampler coinSampler aheeKeys haheeKeys m ctAhee hctAhee

/-- Deterministic functional form of Section 4 Transfer/Retrieval (`paper.md:141-155`):
for any invertible server encryption/decryption pair `(encS, decS)`, retrieving after transferring
recovers `M` in `ZMod p`. -/
theorem cloudRetrieve_cloudTransfer {CT : Type*} (K : AHEEKey)
    (encS : ZMod K.p × ZMod K.p → CT) (decS : CT → ZMod K.p × ZMod K.p)
    (hinv : ∀ c, decS (encS c) = c) (M r k : ℤ) :
    K.decryptDg (decS (encS (K.encryptEg M r k))) = (M : ZMod K.p) := by
  rw [hinv, K.decryptDg_encryptEg]

/-! ### Exact Structural Bridges to Upstream `CslibFrontier` ElGamal & Schnorr Groups -/

/-- The multiplicative group `(ZMod G.p)ˣ` (written additively) is a `ZMod (G.p - 1)`-module via
Fermat's Little Theorem (`u ^ (p - 1) = 1`). -/
@[instance_reducible]
def AHEEGroup.unitZModModule (G : AHEEGroup) : Module (ZMod (G.p - 1)) (Additive (ZMod G.p)ˣ) :=
  let _ : NeZero (G.p - 1) := ⟨G.p_sub_one_pos.ne'⟩
  AddCommMonoid.zmodModule fun u => Additive.toMul.injective (by
    let _ : Fact G.p.Prime := ⟨G.hp⟩
    rw [toMul_nsmul, toMul_zero]
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact ZMod.pow_card_sub_one_eq_one (Units.ne_zero _))

/-- Upstream `Cslib.Crypto.elGamalExplicitCoinPKEWith` instantiated on `Additive (ZMod G.p)ˣ`
with generator `G.gUnit` and modulus order `G.p - 1`. -/
@[expose]
def AHEEGroup.unitElGamalPKE (G : AHEEGroup) (sample : ProbComp (ZMod (G.p - 1))) :
    ExplicitCoinPKE (Additive (ZMod G.p)ˣ) (ZMod (G.p - 1)) (Additive (ZMod G.p)ˣ)
      (ZMod (G.p - 1)) (Additive (ZMod G.p)ˣ × Additive (ZMod G.p)ˣ) :=
  @elGamalExplicitCoinPKEWith (Additive (ZMod G.p)ˣ) _ (G.p - 1) G.unitZModModule
    (Additive.ofMul G.gUnit) sample

/-- Correctness of `unitElGamalPKE`, recalling `Cslib.Crypto.elGamalExplicitCoinPKEWith_correct`. -/
theorem AHEEGroup.unitElGamalPKE_correct (G : AHEEGroup) (sample : ProbComp (ZMod (G.p - 1))) :
    (G.unitElGamalPKE sample).toPKE.Correct :=
  @elGamalExplicitCoinPKEWith_correct (Additive (ZMod G.p)ˣ) _ (G.p - 1) G.unitZModModule
    (Additive.ofMul G.gUnit) sample

/-- **Exact identification of AHEE on `(ZMod p)ˣ` with upstream multiplicative ElGamal**:
for every unit plaintext `m : (ZMod K.p)ˣ`, secret exponent `K.x`, and coins `(r, k)`, AHEE
encryption `K.encryptEg` coincides componentwise with `Cslib.Crypto.elGamalExplicitCoinPKEWith`
on `Additive (ZMod K.p)ˣ`. -/
theorem AHEEKey.encryptEg_unit_eq_elGamalExplicitCoin (K : AHEEKey)
    (sample : ProbComp (ZMod (K.p - 1))) (m : (ZMod K.p)ˣ) (r k : ℕ) :
    let _ : Module (ZMod (K.p - 1)) (Additive (ZMod K.p)ˣ) := K.unitZModModule
    let pk : Additive (ZMod K.p)ˣ := (K.x : ZMod (K.p - 1)) • Additive.ofMul K.gUnit
    let ct := (K.unitElGamalPKE sample).encDet pk (Additive.ofMul m) (k : ZMod (K.p - 1))
    K.encryptEg ((m : ZMod K.p).val : ℤ) (r : ℤ) (k : ℤ) =
      (((Additive.toMul ct.1 : (ZMod K.p)ˣ) : ZMod K.p),
        ((Additive.toMul ct.2 : (ZMod K.p)ˣ) : ZMod K.p)) := by
  let _ : NeZero K.p := ⟨K.hp.ne_zero⟩
  let _ : Module (ZMod (K.p - 1)) (Additive (ZMod K.p)ˣ) := K.unitZModModule
  dsimp only [AHEEGroup.unitElGamalPKE, elGamalExplicitCoinPKEWith]
  rw [K.encryptEg_eq_elGamal, K.yUnit_eq, Int.cast_natCast, ZMod.natCast_zmod_val,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  simp only [toMul_add, toMul_nsmul, toMul_ofMul, Units.val_mul, Units.val_pow_eq_pow_val,
    zpow_natCast]

/-- Canonical residue in `ZMod d.modulus` of an element of `SchnorrGroup.Carrier d`. -/
@[expose]
def schnorrResidue (d : SchnorrGroup.Desc) (c : SchnorrGroup.Carrier d) : ZMod d.modulus :=
  (((Additive.toMul c : Subgroup.zpowers (SchnorrGroup.generatorUnit d)) :
    (ZMod d.modulus)ˣ) : ZMod d.modulus)

/-- Step 5.1 inner encryption `E₁(M) = (M + r * p) mod (p * q)` applied to a Schnorr subgroup
element `m : SchnorrGroup.Carrier d` with modulus `p = d.modulus`. -/
@[expose]
def schnorrAHEEEncryptE1 (d : SchnorrGroup.Desc) (q : ℕ)
    (m : SchnorrGroup.Carrier d) (r : ℕ) : ℕ :=
  ((schnorrResidue d m).val + r * d.modulus) % (d.modulus * q)

/-- Step 5.2 outer encryption `E_g(M) = (g ^ k mod p, y ^ k * E₁(M) mod p)` applied on a
prime-order Schnorr subgroup `d : SchnorrGroup.Desc`. -/
@[expose]
def schnorrAHEEEncryptEg (d : SchnorrGroup.Desc) (q x : ℕ)
    (m : SchnorrGroup.Carrier d) (r k : ℕ) : ZMod d.modulus × ZMod d.modulus :=
  ((d.generatorResidue : ZMod d.modulus) ^ k,
    ((d.generatorResidue : ZMod d.modulus) ^ x) ^ k *
      (schnorrAHEEEncryptE1 d q m r : ZMod d.modulus))

/-- **Exact bridge between subgroup-restricted AHEE and upstream `schnorrGroups` ElGamal**:
replacing the primitive root of order `p - 1` by a prime-order Schnorr generator `d` makes AHEE's
two-step encryption coincide identically with `Cslib.Crypto.schnorrGroups.elGamalEncrypt d`. -/
theorem schnorrAHEEEncryptEg_eq_elGamal (d : SchnorrGroup.Desc) (q x : ℕ)
    (m : SchnorrGroup.Carrier d) (r k : ℕ) :
    let ct := schnorrGroups.elGamalEncrypt d
      ((x : ZMod d.order) • SchnorrGroup.generator d) m (k : ZMod d.order)
    schnorrAHEEEncryptEg d q x m r k = (schnorrResidue d ct.1, schnorrResidue d ct.2) := by
  have he1 : (schnorrAHEEEncryptE1 d q m r : ZMod d.modulus) = schnorrResidue d m := by
    rw [schnorrAHEEEncryptE1, ← ZMod.natCast_mod, Nat.mod_mul_right_mod,
      Nat.add_mul_mod_self_right, ZMod.natCast_mod, ZMod.natCast_zmod_val]
  have hgen : schnorrResidue d (SchnorrGroup.generator d) =
      (d.generatorResidue : ZMod d.modulus) := by
    rw [schnorrResidue, SchnorrGroup.generator]
    change ((SchnorrGroup.generatorUnit d : (ZMod d.modulus)ˣ) : ZMod d.modulus) = _
    rw [SchnorrGroup.generatorUnit, ZMod.coe_unitOfCoprime]
  have hres_add : ∀ u v : SchnorrGroup.Carrier d,
      schnorrResidue d (u + v) = schnorrResidue d u * schnorrResidue d v := by
    intro u v
    simp only [schnorrResidue, toMul_add, Subgroup.coe_mul, Units.val_mul]
  have hres_nsmul : ∀ (n : ℕ) (u : SchnorrGroup.Carrier d),
      schnorrResidue d (n • u) = schnorrResidue d u ^ n := by
    intro n u
    simp only [schnorrResidue, toMul_nsmul, Subgroup.coe_pow, Units.val_pow_eq_pow_val]
  have hct : schnorrGroups.elGamalEncrypt d
      ((x : ZMod d.order) • SchnorrGroup.generator d) m (k : ZMod d.order) =
      ((k : ZMod d.order) • SchnorrGroup.generator d,
        ((x : ZMod d.order) * (k : ZMod d.order)) • SchnorrGroup.generator d + m) :=
    PrimeOrderGroupFamily.elGamalEncrypt_smul_generator schnorrGroups d
      (x : ZMod d.order) (k : ZMod d.order) m
  dsimp only
  rw [hct, schnorrAHEEEncryptEg, he1, Prod.mk.injEq]
  constructor
  · rw [Nat.cast_smul_eq_nsmul, hres_nsmul, hgen]
  · rw [hres_add, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul, hres_nsmul, hgen, pow_mul]

/-- Decryption of `schnorrAHEEEncryptEg` recovers `schnorrResidue d m`, matching
`Cslib.Crypto.PrimeOrderGroupFamily.elGamalDecrypt_elGamalEncrypt`. -/
theorem schnorrAHEEDecrypt_encryptEg (d : SchnorrGroup.Desc) (q x : ℕ)
    (m : SchnorrGroup.Carrier d) (r k : ℕ) :
    let c := schnorrAHEEEncryptEg d q x m r k
    c.2 * (c.1 ^ x)⁻¹ = schnorrResidue d m := by
  let _ : Fact d.modulus.Prime := ⟨d.2.prime_modulus⟩
  dsimp only
  rw [schnorrAHEEEncryptEg_eq_elGamal]
  let ct : SchnorrGroup.Carrier d × SchnorrGroup.Carrier d :=
    schnorrGroups.elGamalEncrypt d
      ((x : ZMod d.order) • SchnorrGroup.generator d) m (k : ZMod d.order)
  have hdec : ct.2 - (x : ZMod d.order) • ct.1 = m :=
    PrimeOrderGroupFamily.elGamalDecrypt_elGamalEncrypt
      schnorrGroups d (x : ZMod d.order) (k : ZMod d.order) m
  have hres_sub : ∀ u v : SchnorrGroup.Carrier d,
      schnorrResidue d (u - v) = schnorrResidue d u * (schnorrResidue d v)⁻¹ := by
    intro u v
    simp only [schnorrResidue, sub_eq_add_neg, toMul_add, toMul_neg, Subgroup.coe_mul,
      Subgroup.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  have hres_nsmul : ∀ (n : ℕ) (u : SchnorrGroup.Carrier d),
      schnorrResidue d (n • u) = schnorrResidue d u ^ n := by
    intro n u
    simp only [schnorrResidue, toMul_nsmul, Subgroup.coe_pow, Units.val_pow_eq_pow_val]
  have h := congrArg (schnorrResidue d) hdec
  rw [hres_sub, Nat.cast_smul_eq_nsmul, hres_nsmul] at h
  exact h

end Papers.arxiv_2202_00250

end
