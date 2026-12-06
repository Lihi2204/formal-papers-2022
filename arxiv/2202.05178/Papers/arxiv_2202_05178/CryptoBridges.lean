module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Battarbee, Delaram Kahrobaei,
   Siamak F. Shahandashti, "Semidirect Product Key Exchange: the State of Play",
   arXiv:2202.05178v1, https://arxiv.org/abs/2202.05178v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05178.Semidirect
public import Cslib.Algorithms.StatefulProcesses.DiffieHellman.Basic

/-!
# Classical DHKE and ElGamal Protocol Bridges (`Cslib`)

This module connects the algebraic protocols of `Papers.arxiv_2202_05178.Semidirect` to the
upstream Diffie-Hellman key exchange definitions in `Cslib` and formalizes the classical ElGamal
comparison of Section 1.2.3 (`main.tex:34-39`, `78`, `86`):

- `dhke_zmod_correct`: direct recall of
  `Cslib.Algorithms.StatefulProcesses.DiffieHellman.computePublicMessage_computeSharedSecret_eq`
  for modular Diffie-Hellman in `ZMod p`.
- `elGamalPublicKey`, `elGamalEncrypt`, `elGamalDecrypt`, `elGamal_decryption_correct`:
  classical ElGamal public-key encryption over an arbitrary group `G` (`main.tex:78`).
- `mr_id_ne_elGamal`: concrete witness in `(ZMod 7)ˣ` showing that setting `φ = id` in MR
  encryption yields blinding factor `g^(r + n)` rather than ElGamal's `g^(n * r)` (`main.tex:86`).
-/

public section

namespace Papers.arxiv_2202_05178

/-- Modular Diffie-Hellman key agreement over `ZMod p`, recalled directly from
`Cslib.Algorithms.StatefulProcesses.DiffieHellman` (`main.tex:34-39`). -/
theorem dhke_zmod_correct (p : ℕ) (g : ZMod p) (a b : ℕ) :
    Cslib.Algorithms.StatefulProcesses.DiffieHellman.computeSharedSecret p
        (Cslib.Algorithms.StatefulProcesses.DiffieHellman.computePublicMessage p g b) a =
      Cslib.Algorithms.StatefulProcesses.DiffieHellman.computeSharedSecret p
        (Cslib.Algorithms.StatefulProcesses.DiffieHellman.computePublicMessage p g a) b :=
  Cslib.Algorithms.StatefulProcesses.DiffieHellman.computePublicMessage_computeSharedSecret_eq
    p g a b

/-- Public key `g^n` in classical ElGamal encryption over a monoid `G` (`main.tex:78`). -/
def elGamalPublicKey {G : Type*} [Monoid G] (g : G) (n : ℕ) : G :=
  g ^ n

/-- Classical ElGamal encryption of `m ∈ G` under public key `a` and ephemeral exponent `r`:
`(g^r, a^r * m)` (`main.tex:78`). -/
def elGamalEncrypt {G : Type*} [Monoid G] (g a : G) (r : ℕ) (m : G) : G × G :=
  (g ^ r, a ^ r * m)

/-- First component `g^r` of a classical ElGamal ciphertext. -/
@[simp]
theorem elGamalEncrypt_fst {G : Type*} [Monoid G] (g a : G) (r : ℕ) (m : G) :
    (elGamalEncrypt g a r m).1 = g ^ r := by
  rfl

/-- Second component `a^r * m` of a classical ElGamal ciphertext. -/
@[simp]
theorem elGamalEncrypt_snd {G : Type*} [Monoid G] (g a : G) (r : ℕ) (m : G) :
    (elGamalEncrypt g a r m).2 = a ^ r * m := by
  rfl

/-- Classical ElGamal decryption of ciphertext `(c₁, c₂)` using private exponent `n`:
`(c₁^n)⁻¹ * c₂` (`main.tex:78`). -/
def elGamalDecrypt {G : Type*} [Group G] (n : ℕ) (ct : G × G) : G :=
  (ct.1 ^ n)⁻¹ * ct.2

/-- Correctness of classical ElGamal decryption over any group `G` (`main.tex:78`). -/
theorem elGamal_decryption_correct {G : Type*} [Group G] (g : G) (n r : ℕ) (m : G) :
    elGamalDecrypt n (elGamalEncrypt g (elGamalPublicKey g n) r m) = m := by
  unfold elGamalDecrypt elGamalEncrypt elGamalPublicKey
  dsimp only
  rw [← pow_mul, ← pow_mul, mul_comm r n, inv_mul_cancel_left]

/-- Concrete witness showing that the `φ = id` specialization of MR encryption yields blinding
factor `g^(r + n)` which differs from classical ElGamal's `g^(n * r)` (`main.tex:86`):
in `(ZMod 7)ˣ` with `g = 2`, `n = 1`, `r = 2`, `m = 1`, MR produces `(4, 1)` whereas ElGamal
produces `(4, 4)`. -/
theorem mr_id_ne_elGamal :
    let g : (ZMod 7)ˣ := Units.mkOfMulEqOne 2 4 (by decide)
    mrEncrypt g (MonoidHom.id _) (mrPublicKey g (MonoidHom.id _) 1) 2 1 ≠
      elGamalEncrypt g (elGamalPublicKey g 1) 2 1 := by
  intro g h
  rw [mr_id_eq] at h
  have h2 := congrArg (fun p : (ZMod 7)ˣ × (ZMod 7)ˣ ↦ p.2.val) h
  simp only [elGamalEncrypt_snd, elGamalPublicKey, pow_one, mul_one] at h2
  revert h2
  decide

end Papers.arxiv_2202_05178
