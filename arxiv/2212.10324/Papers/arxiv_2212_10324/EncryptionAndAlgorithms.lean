module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Sober, Max Kobelt, Giulia Scaffino,
   Dominik Kaaser, Stefan Schulte, "Distributed Key Generation with Smart Contracts using
   zk-SNARKs", arXiv:2212.10324, https://arxiv.org/abs/2212.10324, DOI:
   https://doi.org/10.1145/3555776.3577677. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2212_10324.FeldmanVSS

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Diffie-Hellman OTP Share Encryption and zk-SNARK Circuits (`arXiv:2212.10324` §3.1, §3.5)

This module formalizes the off-chain share encryption scheme and the two zk-SNARK circuit
programs from Section 3 (`sec:communication`, `sec:share`, `sec:dispute`, `sec:derivation`,
Algorithms 1 and 2, `main.tex:241, 329–407`) of Sober et al., *"Distributed Key Generation with
Smart Contracts using zk-SNARKs"* (`arXiv:2212.10324`).

We reuse `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` and
`EncScheme.perfectlySecret_iff_ciphertextIndist` from `Cslib` to establish perfect secrecy of
the additive finite-field one-time pad used to mask shares (`main.tex:329, 356`).

## Main definitions

- `Papers.arxiv_2212_10324.fieldOTP`: additive one-time pad over a finite field `F`
  (`s_enc = s + k`, `s_dec = s_enc - k`, `main.tex:329, 356`).
- `Papers.arxiv_2212_10324.CircuitPrimitives`: the point-compression and hash functions used
  by Algorithms 1 and 2 (`compress`, `hashCommits`, `hashJustifyPublic`, `hashSharedKey`).
- `Papers.arxiv_2212_10324.evalPubPolyHorner` and `evalPubPolyLoop`: Horner's method for
  evaluating the public commitment polynomial `F(x)` (repaired Alg. 1 `evalpubpoly`,
  `main.tex:367–374`).
- `Papers.arxiv_2212_10324.JustifyStatement`, `JustifyWitness`, `justifyRelation`:
  statement, private witness, and arithmetic relation for Algorithm 1 (`alg:justify`,
  `main.tex:346–365`).
- `Papers.arxiv_2212_10324.DeriveStatement`, `DeriveWitness`, `derivePublicKey`,
  `deriveRelation`: statement, private witness, point summation, and arithmetic relation for
  Algorithm 2 (`alg:derive`, `main.tex:391–407`).

## Main results

- `Papers.arxiv_2212_10324.fieldOTP_perfectlySecret`: perfect secrecy of the finite-field
  additive one-time pad.
- `Papers.arxiv_2212_10324.dhSharedKey_symm` and `decryptShare_encryptShare`: Diffie-Hellman
  key symmetry and exact encryption/decryption round-trip between dealer and recipient.
- `Papers.arxiv_2212_10324.evalPubPolyLoop_eq_evalPubPolyHorner` and
  `Papers.arxiv_2212_10324.evalPubPolyHorner_eq_sum`: Horner's method computes
  `∑ r, x^r • c[r]`, matching `evalPublicPoly` and `f(x) • G`.
- `Papers.arxiv_2212_10324.justify_complete`, `justify_sound_of_matching_inputs`,
  `justify_unsatisfiable_of_invalid_share`, and `justify_sound_of_injective_hash`:
  completeness and soundness of Algorithm 1's dispute-justification circuit.
- `Papers.arxiv_2212_10324.derivePublicKey_eq_sum`, `derivePublicKey_qualified`,
  `derive_complete`, and `derive_sound_of_matching_inputs`: completeness and soundness of
  Algorithm 2's public-key derivation circuit.
- `Papers.arxiv_2212_10324.evalPubPolyLiteral_index_oob`,
  `evalPubPolyLiteral_counterexample`, and `deriveLiteral_counterexample`: formalization-note
  counterexamples witnessing the printed indexing/operation discrepancies in Algorithms 1 and 2.
-/

public section

namespace Papers.arxiv_2212_10324

open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Probability.PMF
open scoped BigOperators

/-! ### 1. Additive Finite-Field One-Time Pad (`main.tex:329, 356`) -/

section FieldOTP

/-- Additive one-time pad over a finite field `F`: encryption masks a share `s` by `s + k` and
decryption recovers `c - k` (`main.tex:329, 356`). -/
noncomputable def fieldOTP (F : Type*) [Field F] [Fintype F] : EncScheme F F F :=
  EncScheme.ofPure (uniformOfFintype F) (fun k m => m + k) (fun k c => c - k) fun k m =>
    add_sub_cancel_right m k

/-- Under a uniform key `k ∈ F`, the ciphertext `m + k` is uniformly distributed on `F`,
independent of the plaintext share `m`. -/
theorem fieldOTP_ciphertextDist_eq_uniform (F : Type*) [Field F] [Fintype F] (m : F) :
    (fieldOTP F).ciphertextDist m = uniformOfFintype F := by
  change (uniformOfFintype F).bind (fun k => PMF.pure (m + k)) = uniformOfFintype F
  have h : (fun k : F => PMF.pure (m + k)) = (PMF.pure ∘ ⇑(Equiv.addLeft m)) := rfl
  rw [h, PMF.bind_pure_comp, uniformOfFintype_map_equiv]

/-- The finite-field additive one-time pad used to mask distributed shares is perfectly secret. -/
theorem fieldOTP_perfectlySecret (F : Type*) [Field F] [Fintype F] :
    (fieldOTP F).PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist (fieldOTP F)).mpr fun m₀ m₁ =>
    (fieldOTP_ciphertextDist_eq_uniform F m₀).trans
      (fieldOTP_ciphertextDist_eq_uniform F m₁).symm

end FieldOTP

/-! ### 2. Circuit Hash Primitives and Diffie-Hellman Share Encryption (`main.tex:241, 329, 362`) -/

/-- Compression and hash primitives invoked inside Algorithms 1 and 2 (`main.tex:353–365, 397`). -/
@[ext]
structure CircuitPrimitives (F E Comp Digest : Type*) where
  /-- Point-list compression applied before hashing (`compress(c)` / `compress(coef)`). -/
  compress : List E → Comp
  /-- Hash of compressed elliptic-curve commitments (`hash(compress(c))`). -/
  hashCommits : Comp → Digest
  /-- Hash combining the commitment digest with the remaining public inputs of Algorithm 1
  (`hash(h_c, pk, pk_d, i, s_enc)`). -/
  hashJustifyPublic : Digest × E × E × F × F → Digest
  /-- Key-derivation hash taking the Diffie-Hellman point and the round-specific commitment
  `c[0] = c_0^i G` (`hash(k, c[0])`). -/
  hashSharedKey : E × E → F

section DiffieHellman

variable {F E Comp Digest : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- Diffie-Hellman round-specific shared key derivation (`alg:justify` `sharedkey`,
`main.tex:329, 362–365`): `hash(sk • pk, c0)`. -/
def CircuitPrimitives.dhSharedKey (prim : CircuitPrimitives F E Comp Digest)
    (sk : F) (pk c0 : E) : F :=
  prim.hashSharedKey (sk • pk, c0)

/-- **Diffie-Hellman Shared Key Symmetry** (`main.tex:241, 329, 362–365`): if `pk₁ = sk₁ • G`
and `pk₂ = sk₂ • G`, both parties derive the exact same round-specific shared key. -/
theorem dhSharedKey_symm (prim : CircuitPrimitives F E Comp Digest)
    (G : E) (sk₁ sk₂ : F) (c0 : E) :
    prim.dhSharedKey sk₁ (sk₂ • G) c0 = prim.dhSharedKey sk₂ (sk₁ • G) c0 := by
  simp only [CircuitPrimitives.dhSharedKey, smul_smul, mul_comm]

/-- Encrypt a plaintext share `s` using the Diffie-Hellman one-time pad (`main.tex:329`). -/
def CircuitPrimitives.encryptShare (prim : CircuitPrimitives F E Comp Digest)
    (skDealer : F) (pkRecip c0 : E) (s : F) : F :=
  s + prim.dhSharedKey skDealer pkRecip c0

/-- Decrypt an encrypted share `sEnc` using the Diffie-Hellman one-time pad
(`main.tex:331, 356`). -/
def CircuitPrimitives.decryptShare (prim : CircuitPrimitives F E Comp Digest)
    (sk : F) (pkOther c0 : E) (sEnc : F) : F :=
  sEnc - prim.dhSharedKey sk pkOther c0

/-- Decryption by the recipient `(skRecip, pkDealer)` recovers the exact share encrypted by
the dealer `(skDealer, pkRecip)` (`main.tex:329–331`). -/
theorem decryptShare_encryptShare (prim : CircuitPrimitives F E Comp Digest)
    (G : E) (skDealer skRecip : F) (c0 : E) (s : F) :
    prim.decryptShare skRecip (skDealer • G) c0
        (prim.encryptShare skDealer (skRecip • G) c0 s) = s := by
  simp only [CircuitPrimitives.decryptShare, CircuitPrimitives.encryptShare,
    dhSharedKey_symm prim G skDealer skRecip c0, add_sub_cancel_right]

/-- Decryption by the dealer itself (as executed inside Algorithm 1 line 356) also recovers the
exact encrypted share. -/
theorem decryptShare_self_encryptShare (prim : CircuitPrimitives F E Comp Digest)
    (skDealer : F) (pkRecip c0 : E) (s : F) :
    prim.decryptShare skDealer pkRecip c0
        (prim.encryptShare skDealer pkRecip c0 s) = s := by
  simp only [CircuitPrimitives.decryptShare, CircuitPrimitives.encryptShare, add_sub_cancel_right]

/-- **Per-Round Key Uniqueness** (`main.tex:329`): when `hashSharedKey` is collision-free
(injective), distinct round-specific constant commitments `c0₁ ≠ c0₂` produce distinct OTP keys
even for the same participant pair. -/
theorem dhSharedKey_ne_of_c0_ne (prim : CircuitPrimitives F E Comp Digest)
    (hinj : Function.Injective prim.hashSharedKey)
    (sk : F) (pk c0₁ c0₂ : E) (hne : c0₁ ≠ c0₂) :
    prim.dhSharedKey sk pk c0₁ ≠ prim.dhSharedKey sk pk c0₂ := by
  intro h
  have hp := hinj h
  exact hne (congrArg Prod.snd hp)

end DiffieHellman

/-! ### 3. Algorithm 1 `evalPubPoly`: Horner Evaluation (`main.tex:367–374`) -/

section HornerEval

variable {F E : Type*} [CommRing F] [AddCommGroup E] [Module F E]

/-- Horner evaluation of the public polynomial `F(x) = ∑ r, x^r • c[r]` over a commitment list
`c`, representing the repaired `evalpubpoly` routine of Algorithm 1 (`main.tex:367–374`). -/
def evalPubPolyHorner (x : F) (c : List E) : E :=
  c.foldr (fun coeff acc => x • acc + coeff) 0

@[simp]
theorem evalPubPolyHorner_nil (x : F) : evalPubPolyHorner (E := E) x [] = 0 := by
  rfl

@[simp]
theorem evalPubPolyHorner_cons (x : F) (a : E) (l : List E) :
    evalPubPolyHorner x (a :: l) = x • evalPubPolyHorner x l + a := by
  rfl

/-- Explicit 0-indexed imperative loop realization of `evalpubpoly` (`main.tex:367–374`):
for `k = 0, ..., len(c) - 1`, update `result ← x • result + c[len(c) - 1 - k]`. -/
def evalPubPolyLoop (x : F) (c : List E) : E :=
  Fin.foldl c.length (fun acc k => x • acc + c[c.length - 1 - k.val]'(by omega)) 0

/-- The imperative 0-indexed loop `evalPubPolyLoop` equals `evalPubPolyHorner`. -/
theorem evalPubPolyLoop_eq_evalPubPolyHorner (x : F) (c : List E) :
    evalPubPolyLoop x c = evalPubPolyHorner x c := by
  induction c with
  | nil => rfl
  | cons a l ih =>
    unfold evalPubPolyLoop
    simp only [List.length_cons]
    rw [Fin.foldl_succ_last]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hstep :
        Fin.foldl l.length
            (fun acc (k : Fin l.length) =>
              x • acc + (a :: l)[l.length + 1 - 1 - k.val]'(by simp)) 0 =
          evalPubPolyLoop x l := by
      unfold evalPubPolyLoop
      congr 1
      funext acc k
      congr 1
      have hidx : l.length + 1 - 1 - k.val = (l.length - 1 - k.val) + 1 := by omega
      simp_rw [hidx]
      rfl
    rw [hstep, ih]
    simp

/-- **Horner Evaluation Correctness** (`main.tex:367–374`): `evalPubPolyHorner x c` equals the
explicit public polynomial sum `∑ r : Fin c.length, x ^ r.val • c[r]`. -/
theorem evalPubPolyHorner_eq_sum (x : F) (c : List E) :
    evalPubPolyHorner x c = ∑ r : Fin c.length, x ^ r.val • c[r] := by
  induction c with
  | nil => simp
  | cons a l ih =>
    rw [evalPubPolyHorner_cons, ih]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, Finset.smul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul, pow_succ']
    rfl

/-- On `List.ofFn C` (`C : Fin (d + 1) → E`), `evalPubPolyHorner` equals `evalPublicPoly C x`. -/
theorem evalPubPolyHorner_ofFn_eq_evalPublicPoly {F' E' : Type*} [Field F'] [AddCommGroup E']
    [Module F' E'] {d : ℕ} (C : Fin (d + 1) → E') (x : F') :
    evalPubPolyHorner x (List.ofFn C) = evalPublicPoly C x := by
  rw [evalPubPolyHorner_eq_sum, evalPublicPoly_eq_sum]
  refine Finset.sum_equiv (finCongr (List.length_ofFn (f := C)))
    (fun _ => by simp) (fun r _ => ?_)
  simp only [Fin.getElem_fin, List.getElem_ofFn, finCongr_apply, Fin.val_cast]
  rfl

/-- Evaluating `evalPubPolyHorner` on Feldman commitments `List.ofFn (feldmanCommitments ...)`
yields `f(x) • G` (`main.tex:208, 358`). -/
theorem evalPubPolyHorner_feldmanCommitments {F' E' : Type*} [Field F'] [AddCommGroup E']
    [Module F' E'] {d : ℕ} (G : E') (secret : F') (tail : Fin d → F') (x : F') :
    evalPubPolyHorner x (List.ofFn (feldmanCommitments G secret tail)) =
      (Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.sharingPolynomial secret
        (Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.tailPolynomial d tail)).eval x •
        G := by
  rw [evalPubPolyHorner_ofFn_eq_evalPublicPoly, evalPublicPoly_feldmanCommitments]

/-- Literal 1-based loop from the printed pseudocode of Algorithm 1 (`main.tex:369–371`), where
`k` runs from `1` to `len(c)` and indexes `len(c) - 1 - k` (defaulting to `0` when negative). -/
def evalPubPolyLiteral (x : F) (c : List E) : E :=
  Fin.foldl c.length
    (fun acc k =>
      let j : ℤ := (c.length : ℤ) - 1 - (k.val + 1 : ℤ)
      let term : E := if hj : 0 ≤ j ∧ j.toNat < c.length then c[j.toNat]'hj.2 else 0
      x • acc + term)
    0

/-- At the final iteration `k = len(c)` of the printed 1-based loop in Algorithm 1
(`main.tex:369–371`), the computed index `len(c) - 1 - k` is `-1` (out of bounds for every
list length). -/
theorem evalPubPolyLiteral_index_oob (n : ℕ) :
    (n : ℤ) - 1 - (n : ℤ) = -1 := by
  omega

/-- Concrete counterexample over `ZMod 7`: the printed 1-based loop `evalPubPolyLiteral` in
Algorithm 1 (`main.tex:369–371`) disagrees with the true public polynomial `evalPublicPoly`
on `c = [1, 2]` at `x = 1` (producing `1` instead of `3`). -/
theorem evalPubPolyLiteral_counterexample :
    evalPubPolyLiteral (1 : ZMod 7) ([1, 2] : List (ZMod 7)) ≠
      evalPubPolyHorner (1 : ZMod 7) ([1, 2] : List (ZMod 7)) := by
  decide

end HornerEval

/-! ### 4. Algorithm 1 `justify` Circuit Specification (`main.tex:346–365`) -/

/-- Public statement passed to the `Justification` verifier contract (`main.tex:340, 351–355`):
a single hash `publicHash` binding all public parameters (constant size, independent of `n`
and `t`). -/
@[ext]
structure JustifyStatement (Digest : Type*) where
  /-- On-chain hash `h = hash(hash(compress(c)), pk, pk_d, i, s_enc)`. -/
  publicHash : Digest

/-- Private witness supplied off-chain by the accused dealer to Algorithm 1
(`main.tex:340, 351`). -/
@[ext]
structure JustifyWitness (F E : Type*) where
  /-- Uncompressed commitment list `c = [c_0 G, ..., c_{t-1} G]`. -/
  commits : List E
  /-- Dealer's secret key `sk`. -/
  sk : F
  /-- Dealer's public key `pk`. -/
  pk : E
  /-- Disputer's public key `pk_d`. -/
  pkDisputer : E
  /-- Evaluation point `i` of the disputer. -/
  evalPoint : F
  /-- Encrypted share `s_enc` distributed to the disputer. -/
  encShare : F

/-- Two-stage hash of the public inputs inside Algorithm 1 (`main.tex:353–354`):
`h_c := hash(compress(c)); return hash(h_c, pk, pk_d, i, s_enc)`. -/
def CircuitPrimitives.justifyPublicHash {F E Comp Digest : Type*}
    (prim : CircuitPrimitives F E Comp Digest)
    (commits : List E) (pk pkDisputer : E) (evalPoint encShare : F) : Digest :=
  prim.hashJustifyPublic
    (prim.hashCommits (prim.compress commits), pk, pkDisputer, evalPoint, encShare)

/-- Expansion of `justifyPublicHash` into its two-stage commitment and public-input hashes. -/
theorem CircuitPrimitives.justifyPublicHash_eq {F E Comp Digest : Type*}
    (prim : CircuitPrimitives F E Comp Digest)
    (commits : List E) (pk pkDisputer : E) (evalPoint encShare : F) :
    prim.justifyPublicHash commits pk pkDisputer evalPoint encShare =
      prim.hashJustifyPublic
        (prim.hashCommits (prim.compress commits), pk, pkDisputer, evalPoint, encShare) := by
  rfl

section JustifyCircuit

variable {F E Comp Digest : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- Arithmetic circuit relation verified by Algorithm 1 (`alg:justify`, `main.tex:351–360`):
1. `commits` is nonempty (so `c[0]` is well-defined in `sharedkey`, `main.tex:364`),
2. `sk • G = pk` (`main.tex:352`),
3. `stmt.publicHash = justifyPublicHash ...` (`main.tex:353–355`),
4. `(s_enc - sharedKey(sk, pk_d, c[0])) • G = evalPubPoly(i, c)` (`main.tex:356–359`). -/
def justifyRelation (prim : CircuitPrimitives F E Comp Digest) (G : E)
    (stmt : JustifyStatement Digest) (w : JustifyWitness F E) : Prop :=
  w.commits ≠ [] ∧
  w.sk • G = w.pk ∧
  stmt.publicHash =
    prim.justifyPublicHash w.commits w.pk w.pkDisputer w.evalPoint w.encShare ∧
  (prim.decryptShare w.sk w.pkDisputer (w.commits.headD 0) w.encShare) • G =
    evalPubPolyHorner w.evalPoint w.commits

/-- Characterization of the Algorithm 1 `justify` arithmetic circuit relation. -/
theorem justifyRelation_iff (prim : CircuitPrimitives F E Comp Digest) (G : E)
    (stmt : JustifyStatement Digest) (w : JustifyWitness F E) :
    justifyRelation prim G stmt w ↔
      w.commits ≠ [] ∧
      w.sk • G = w.pk ∧
      stmt.publicHash =
        prim.justifyPublicHash w.commits w.pk w.pkDisputer w.evalPoint w.encShare ∧
      (prim.decryptShare w.sk w.pkDisputer (w.commits.headD 0) w.encShare) • G =
        evalPubPolyHorner w.evalPoint w.commits := by
  rfl

/-- **Algorithm 1 Completeness** (`main.tex:340–365`): an honest dealer with keypair
`(skDealer, skDealer • G)` who committed to `(secret, tail)` and encrypted the genuine Shamir
share for disputer `j` with public key `pkDisputer` produces a valid witness satisfying
`justifyRelation` for the on-chain hash `h`. -/
theorem justify_complete {Party : Type*} [Fintype Party]
    (prim : CircuitPrimitives F E Comp Digest) (params : Params F Party)
    (G : E) (skDealer : F) (pkDisputer : E) (secret : F) (tail : Randomness params)
    (j : Party) :
    let commits := List.ofFn (feldmanCommitments G secret tail)
    let pkDealer := skDealer • G
    let encShare := prim.encryptShare skDealer pkDisputer (commits.headD 0)
      (share params tail secret j)
    let stmt : JustifyStatement Digest :=
      ⟨prim.justifyPublicHash commits pkDealer pkDisputer (params.point j) encShare⟩
    let wit : JustifyWitness F E :=
      ⟨commits, skDealer, pkDealer, pkDisputer, params.point j, encShare⟩
    justifyRelation prim G stmt wit := by
  intro commits pkDealer encShare stmt wit
  refine ⟨?_, rfl, rfl, ?_⟩
  · simp [wit, commits]
  · change (prim.decryptShare skDealer pkDisputer (commits.headD 0) encShare) • G =
      evalPubPolyHorner (params.point j) commits
    rw [decryptShare_self_encryptShare, evalPubPolyHorner_ofFn_eq_evalPublicPoly]
    exact (feldmanVerify_iff G (feldmanCommitments G secret tail) (params.point j)
      (share params tail secret j)).mp (feldman_verify_complete params G secret tail j)

/-- **Algorithm 1 Soundness (Given Matching Public Inputs)** (`main.tex:340–365`):
when `G ≠ 0`, `pkDealer = skDealer • G`, and `pkDisputer = skDisputer • G`, any witness `w`
satisfying `justifyRelation` whose committed public parameters match the on-chain
`(commits, pkDealer, pkDisputer, evalPoint, encShare)` MUST satisfy:
1. `w.sk = skDealer` (uniqueness of discrete log in the prime-order group), and
2. the disputer's decrypted share `s_dec = decryptShare skDisputer pkDealer c[0] encShare`
   passes Feldman verification `s_dec • G = evalPubPolyHorner evalPoint commits`. -/
theorem justify_sound_of_matching_inputs
    (prim : CircuitPrimitives F E Comp Digest) {G : E} (hG : G ≠ 0)
    (skDealer skDisputer : F) (commits : List E) (evalPoint encShare : F)
    (stmt : JustifyStatement Digest) (w : JustifyWitness F E)
    (hrel : justifyRelation prim G stmt w)
    (hc : w.commits = commits) (hpk : w.pk = skDealer • G)
    (hpkd : w.pkDisputer = skDisputer • G) (hi : w.evalPoint = evalPoint)
    (hs : w.encShare = encShare) :
    w.sk = skDealer ∧
      (prim.decryptShare skDisputer (skDealer • G) (commits.headD 0) encShare) • G =
        evalPubPolyHorner evalPoint commits := by
  rcases hrel with ⟨_, hsk, _, hcheck⟩
  have hskEq : w.sk = skDealer := smul_left_injective F hG (hsk.trans hpk)
  refine ⟨hskEq, ?_⟩
  subst hc hi hs
  rw [hskEq, hpkd] at hcheck
  have hdh :
      prim.decryptShare skDealer (skDisputer • G) (w.commits.headD 0) w.encShare =
        prim.decryptShare skDisputer (skDealer • G) (w.commits.headD 0) w.encShare := by
    simp only [CircuitPrimitives.decryptShare, dhSharedKey_symm prim G skDealer skDisputer]
  rw [← hdh]
  exact hcheck

/-- **Algorithm 1 Soundness Under Collision-Free Hash/Compression** (`main.tex:340–365`):
if `compress`, `hashCommits`, and `hashJustifyPublic` are injective (no hash collision on
the on-chain digest), any witness accepted by `justifyRelation` certifies that the disputer's
decrypted share is valid, proving the dispute was unjustified. -/
theorem justify_sound_of_injective_hash
    (prim : CircuitPrimitives F E Comp Digest) {G : E} (hG : G ≠ 0)
    (hcomp : Function.Injective prim.compress)
    (hhc : Function.Injective prim.hashCommits)
    (hhp : Function.Injective prim.hashJustifyPublic)
    (skDealer skDisputer : F) (commits : List E) (evalPoint encShare : F)
    (w : JustifyWitness F E)
    (hrel : justifyRelation prim G
      ⟨prim.justifyPublicHash commits (skDealer • G) (skDisputer • G) evalPoint encShare⟩ w) :
    (prim.decryptShare skDisputer (skDealer • G) (commits.headD 0) encShare) • G =
      evalPubPolyHorner evalPoint commits := by
  have hhash := hrel.2.2.1
  unfold CircuitPrimitives.justifyPublicHash at hhash
  have htup := hhp hhash.symm
  have hcd : prim.hashCommits (prim.compress w.commits) =
      prim.hashCommits (prim.compress commits) := congrArg Prod.fst htup
  have hc : w.commits = commits := hcomp (hhc hcd)
  have hrest₁ := congrArg Prod.snd htup
  have hpk : w.pk = skDealer • G := congrArg Prod.fst hrest₁
  have hrest₂ := congrArg Prod.snd hrest₁
  have hpkd : w.pkDisputer = skDisputer • G := congrArg Prod.fst hrest₂
  have hrest₃ := congrArg Prod.snd hrest₂
  have hi : w.evalPoint = evalPoint := congrArg Prod.fst hrest₃
  have hs : w.encShare = encShare := congrArg Prod.snd hrest₃
  exact (justify_sound_of_matching_inputs prim hG skDealer skDisputer commits evalPoint encShare
    _ w hrel hc hpk hpkd hi hs).2

/-- **Algorithm 1 Unsatisfiability for Invalid Shares** (`main.tex:336–365`): under
collision-free hash/compression, if the disputer's decrypted share fails Feldman verification,
NO valid justification witness exists. -/
theorem justify_unsatisfiable_of_invalid_share
    (prim : CircuitPrimitives F E Comp Digest) {G : E} (hG : G ≠ 0)
    (hcomp : Function.Injective prim.compress)
    (hhc : Function.Injective prim.hashCommits)
    (hhp : Function.Injective prim.hashJustifyPublic)
    (skDealer skDisputer : F) (commits : List E) (evalPoint encShare : F)
    (hinvalid :
      (prim.decryptShare skDisputer (skDealer • G) (commits.headD 0) encShare) • G ≠
        evalPubPolyHorner evalPoint commits) :
    ¬ ∃ w : JustifyWitness F E,
      justifyRelation prim G
        ⟨prim.justifyPublicHash commits (skDealer • G) (skDisputer • G) evalPoint encShare⟩ w := by
  rintro ⟨w, hw⟩
  exact hinvalid (justify_sound_of_injective_hash prim hG hcomp hhc hhp skDealer skDisputer
    commits evalPoint encShare w hw)

end JustifyCircuit

/-! ### 5. Algorithm 2 `derive` Circuit Specification (`main.tex:379–407`) -/

/-- Public statement verified by the `Key Derivation` contract (`main.tex:385, 396–404`):
the digest `publicHash = hash(compress(coef))` of the contract's stored first commitments and
the submitted distributed public key `pk`. -/
@[ext]
structure DeriveStatement (E Digest : Type*) where
  /-- On-chain hash of the stored first commitments (with excluded parties zeroed out). -/
  publicHash : Digest
  /-- Claimed distributed public key `pk = ∑ c_0^j G`. -/
  pk : E

/-- Private witness supplied to Algorithm 2 (`main.tex:396`): the uncompressed list of stored
first commitments `coef`. -/
@[ext]
structure DeriveWitness (E : Type*) where
  /-- Uncompressed list of first commitments `[c_0^1 G, ..., c_0^n G]` (with excluded entries
  set to `0`, the point at infinity). -/
  coef : List E

section DeriveCircuit

variable {F E Comp Digest : Type*} [AddCommGroup E]

/-- Repaired Algorithm 2 public-key derivation loop (`main.tex:381, 399–403`): sums all elliptic
curve points in `coef` starting from `0` (`Infinity`). -/
def derivePublicKey (coef : List E) : E :=
  coef.foldl (· + ·) 0

private theorem foldl_add_eq_add_sum (init : E) (l : List E) :
    l.foldl (· + ·) init = init + l.sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.sum_cons, ih, add_assoc]

/-- `derivePublicKey coef` equals `coef.sum`, i.e., `∑ k : Fin coef.length, coef[k]`
(`main.tex:381`). -/
theorem derivePublicKey_eq_sum (coef : List E) :
    derivePublicKey coef = ∑ k : Fin coef.length, coef[k] := by
  unfold derivePublicKey
  rw [foldl_add_eq_add_sum, zero_add, List.sum_eq_foldr]
  induction coef with
  | nil => simp
  | cons a t ih =>
    rw [List.foldr_cons]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ, ih]
    simp

/-- When `coef` stores `C j 0` for qualified participants `j ∈ Q` and `0` (`Infinity`) for
excluded participants `j ∉ Q` (`main.tex:319, 383`), `derivePublicKey` produces `dkgPublicKey Q C`.
-/
theorem derivePublicKey_qualified {n d : ℕ}
    (Q : Finset (Fin n)) (C : Fin n → Fin (d + 1) → E) :
    derivePublicKey (List.ofFn (fun j : Fin n => if j ∈ Q then C j 0 else 0)) =
      dkgPublicKey Q C := by
  rw [derivePublicKey_eq_sum, dkgPublicKey_eq_sum]
  have h1 :
      (∑ k : Fin (List.ofFn (fun j : Fin n => if j ∈ Q then C j 0 else 0)).length,
        (List.ofFn (fun j : Fin n => if j ∈ Q then C j 0 else 0))[k]) =
      ∑ j : Fin n, if j ∈ Q then C j 0 else 0 := by
    refine Finset.sum_equiv (finCongr (List.length_ofFn)) (fun _ => by simp) (fun k _ => ?_)
    change (List.ofFn (fun j : Fin n => if j ∈ Q then C j 0 else 0))[k.val] = _
    rw [List.getElem_ofFn]
    rfl
  rw [h1, ← Finset.sum_filter]
  congr 1
  ext j
  simp

/-- Arithmetic circuit relation verified by Algorithm 2 (`alg:derive`, `main.tex:396–404`):
1. `stmt.publicHash = hash(compress(w.coef))`,
2. `stmt.pk = derivePublicKey w.coef`. -/
def deriveRelation (prim : CircuitPrimitives F E Comp Digest)
    (stmt : DeriveStatement E Digest) (w : DeriveWitness E) : Prop :=
  stmt.publicHash = prim.hashCommits (prim.compress w.coef) ∧
  stmt.pk = derivePublicKey w.coef

/-- Characterization of the Algorithm 2 `derive` arithmetic circuit relation. -/
theorem deriveRelation_iff (prim : CircuitPrimitives F E Comp Digest)
    (stmt : DeriveStatement E Digest) (w : DeriveWitness E) :
    deriveRelation prim stmt w ↔
      stmt.publicHash = prim.hashCommits (prim.compress w.coef) ∧
      stmt.pk = derivePublicKey w.coef := by
  rfl

/-- **Algorithm 2 Completeness** (`main.tex:381–404`): given the contract's stored first
commitments `coef`, supplying `w = ⟨coef⟩` and `pk = derivePublicKey coef` satisfies
`deriveRelation`. -/
theorem derive_complete (prim : CircuitPrimitives F E Comp Digest) (coef : List E) :
    deriveRelation prim
      ⟨prim.hashCommits (prim.compress coef), derivePublicKey coef⟩ ⟨coef⟩ := by
  exact ⟨rfl, rfl⟩

/-- **Algorithm 2 Soundness (Given Matching Input List)** (`main.tex:385, 396–404`):
any witness matching the on-chain `coef` certifies `stmt.pk = derivePublicKey coef`. -/
theorem derive_sound_of_matching_inputs (prim : CircuitPrimitives F E Comp Digest)
    (coef : List E) (stmt : DeriveStatement E Digest) (w : DeriveWitness E)
    (hrel : deriveRelation prim stmt w) (hcoef : w.coef = coef) :
    stmt.pk = derivePublicKey coef := by
  rw [hrel.2, hcoef]

/-- **Algorithm 2 Soundness Under Collision-Free Hash/Compression** (`main.tex:385, 396–404`):
when `compress` and `hashCommits` are injective, any witness accepted by `deriveRelation` for
the contract's stored commitment list `coef` proves `pk = derivePublicKey coef`. -/
theorem derive_sound_of_injective_hash (prim : CircuitPrimitives F E Comp Digest)
    (hcomp : Function.Injective prim.compress)
    (hhc : Function.Injective prim.hashCommits)
    (coef : List E) (pk : E) (w : DeriveWitness E)
    (hrel : deriveRelation prim ⟨prim.hashCommits (prim.compress coef), pk⟩ w) :
    pk = derivePublicKey coef := by
  have hcoef : w.coef = coef := hcomp (hhc hrel.1.symm)
  exact derive_sound_of_matching_inputs prim coef _ w hrel hcoef

/-- Literal loop from the printed pseudocode of Algorithm 2 (`main.tex:400–401`), which
repeatedly combines `pk` with the fixed index `coef[i]` instead of the loop variable `k`
(shown here with point addition, isolating the free-index discrepancy; scalar multiplication on
two points is additionally ill-typed in additive curve notation). -/
def deriveLiteralFixedIndex (coef : List E) (i : ℕ) : E :=
  Fin.foldl coef.length (fun acc _ => acc + coef.getD i 0) 0

/-- Concrete counterexample over `ZMod 7`: indexing a fixed `i = 0` inside the loop of
Algorithm 2 (`main.tex:400–401`) computes `2 • coef[0] = 2` on `[1, 3]` instead of the true
public key sum `1 + 3 = 4`. -/
theorem deriveLiteral_counterexample :
    deriveLiteralFixedIndex ([1, 3] : List (ZMod 7)) 0 ≠
      derivePublicKey ([1, 3] : List (ZMod 7)) := by
  decide

end DeriveCircuit

end Papers.arxiv_2212_10324
