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

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Shamir
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Defs

import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shamir Secret Sharing, Feldman's VSS, and Pedersen's DKG (`arXiv:2212.10324` §2.1–2.2)

This module formalizes the cryptographic secret-sharing and distributed key generation
foundations from Section 2 (`sec:background`, `main.tex:193–216`) of Sober et al.,
*"Distributed Key Generation with Smart Contracts using zk-SNARKs"* (`arXiv:2212.10324`).

We reuse the canonical upstream Shamir secret sharing API from
`Cslib.Crypto.Protocols.SecretSharing.Shamir`, its algebraic homomorphisms and unauthorized
coalition uniformity from `CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear`, its
access-structure / zero-mutual-information characterization from
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Shamir`, and the prime-order
cyclic group carrier `Cslib.Crypto.PrimeOrderGroupFamily` from
`CslibFrontier.Crypto.Computational.DiscreteLog`.

## Convention alignment

In `main.tex:195–216`, a threshold-$t$ polynomial has degree at most $t - 1$ ($t$ coefficients
$c_0, \dots, c_{t-1}$), coalitions of size $\ge t$ reconstruct the secret, and coalitions of
size $\le t - 1$ learn nothing. In `Cslib.Crypto.Protocols.SecretSharing.Shamir.Params`,
`params.threshold` denotes the maximum unauthorized coalition size $d = t - 1$, so authorized
coalitions have size $\ge d + 1 = t$ and the sharing polynomial has $d + 1 = t$ coefficients.

## Main definitions

- `Papers.arxiv_2212_10324.polyCoeff`: the `(d + 1)` coefficients `c_0, ..., c_d` of a Shamir
  sharing polynomial (`c_0 = secret`, `c_{r+1} = tail r`).
- `Papers.arxiv_2212_10324.feldmanCommitments`: public coefficient commitments `c_r • G`
  (`main.tex:201`).
- `Papers.arxiv_2212_10324.evalPublicPoly`: public polynomial evaluation
  `F(x) = ∑ r, x^r • C_r` (`main.tex:203–206`).
- `Papers.arxiv_2212_10324.feldmanVerify`: Feldman verification relation `s • G = F(x)`
  (`main.tex:208`).
- `Papers.arxiv_2212_10324.dkgAggSecret`, `dkgAggTail`, `dkgAggShare`, `dkgAggPublicPoly`,
  `dkgPublicKey`: Pedersen DKG aggregated secret, shares, public polynomial `H(x)`, and shared
  public key `H(0)` over a qualified dealer subset `Q` (`main.tex:216`).

## Main results

- `Papers.arxiv_2212_10324.feldman_verify_complete`: honest shares satisfy Feldman
  verification (`main.tex:208`).
- `Papers.arxiv_2212_10324.feldman_verify_iff_eq_share`: for `G ≠ 0`, a share passes Feldman
  verification if and only if it equals the true Shamir share.
- `Papers.arxiv_2212_10324.feldman_reconstruct_smul_eq_commit_zero`: Lagrange reconstruction
  from any authorized coalition of Feldman-verified shares binds to the constant commitment `C 0`,
  without requiring knowledge of discrete logarithms.
- `Papers.arxiv_2212_10324.dkgAggPublicPoly_zero` and
  `Papers.arxiv_2212_10324.dkgPublicKey_eq_aggSecret_smul`: `H(0) = ∑ i ∈ Q, C_i(0)` equals
  `(∑ i ∈ Q, sec i) • G` (`main.tex:216, 381`).
- `Papers.arxiv_2212_10324.dkg_reconstruct_eq_aggSecret` and
  `Papers.arxiv_2212_10324.dkg_reconstruct_smul_eq_publicKey`: any authorized coalition
  reconstructs the distributed private key matching `H(0)`.
- `Papers.arxiv_2212_10324.dkg_unauthorized_view_uniform_of_honest_dealer`: if at least one
  qualified dealer chooses uniform Shamir tail randomness, any unauthorized coalition's view of
  the aggregated DKG shares is uniformly distributed and independent of the aggregated secret.
-/

public section

namespace Papers.arxiv_2212_10324

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-! ### 1. Shamir Secret Sharing Recall (`main.tex:193–198`) -/

section ShamirRecall

variable {F Party : Type*} [Field F] [Fintype Party]

/-- Any authorized coalition (`params.threshold + 1 ≤ s.card`) reconstructs the secret from
its Shamir shares (`main.tex:195–197`). -/
theorem shamir_reconstruct_correct (params : Params F Party)
    (coeffs : Randomness params) (secret : F) {s : Finset Party}
    (hs : authorized params s) :
    reconstruct params s (fun i : s => share params coeffs secret i) = secret :=
  reconstruct_share_eq_secret params coeffs secret hs

/-- Under uniform randomness over a finite field, any unauthorized coalition
(`s.card ≤ params.threshold`) sees uniformly distributed shares independent of the secret
(`main.tex:195`). -/
theorem shamir_unauthorized_uniform [Fintype F] [DecidableEq Party]
    (params : Params F Party) (s : Finset Party) (hs : s.card ≤ params.threshold) (secret : F) :
    (PMF.uniformOfFintype (Randomness params)).map
        (fun coeffs (i : s) => share params coeffs secret i) =
      PMF.uniformOfFintype (s → F) :=
  uniformOfFintype_map_restrict_share params s hs secret

/-- Under uniform randomness over a finite field, an unauthorized coalition's view has zero
mutual information with the secret (`main.tex:195`). -/
theorem shamir_unauthorized_mutualInfo_zero [Fintype F] [Nonempty F]
    (params : Params F Party) {s : Finset Party}
    (hs : ¬ (shamirUniformAccessScheme params).access.authorized s) (secretDist : PMF F) :
    mutualInfo (jointSecretView (PMF.uniformOfFintype (Randomness params))
      (shamirUniformAccessScheme params).share s secretDist) = 0 :=
  shamirUniform_mutualInfo_eq_zero params hs secretDist

end ShamirRecall

/-! ### 2. Feldman's Verifiable Secret Sharing (`main.tex:199–208`) -/

section PolyCoeff

variable {F : Type*}

/-- The `d + 1` coefficients `(c_0, c_1, ..., c_d)` of a Shamir sharing polynomial of degree
at most `d`, where `c_0 = secret` and `c_{r+1} = tail r`. -/
def polyCoeff {d : ℕ} (secret : F) (tail : Fin d → F) : Fin (d + 1) → F :=
  Fin.cons secret tail

@[simp]
theorem polyCoeff_zero {d : ℕ} (secret : F) (tail : Fin d → F) :
    polyCoeff secret tail 0 = secret := by
  rfl

@[simp]
theorem polyCoeff_succ {d : ℕ} (secret : F) (tail : Fin d → F) (r : Fin d) :
    polyCoeff secret tail r.succ = tail r := by
  rfl

end PolyCoeff

section FeldmanVSS

variable {F Party E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- `polyCoeff` matches the polynomial coefficients of `Shamir.Polynomial.sharingPolynomial`. -/
theorem polyCoeff_eq_sharingPolynomial_coeff {d : ℕ} (secret : F) (tail : Fin d → F)
    (r : Fin (d + 1)) :
    polyCoeff secret tail r =
      (Shamir.Polynomial.sharingPolynomial secret
        (Shamir.Polynomial.tailPolynomial d tail)).coeff r.val := by
  refine Fin.cases ?_ ?_ r
  · simp [polyCoeff, Shamir.Polynomial.coeff_zero_sharingPolynomial]
  · intro i
    simp [polyCoeff, Shamir.Polynomial.sharingPolynomial,
      _root_.Polynomial.coeff_X_mul, Shamir.Polynomial.tailPolynomial_coeff]

/-- Evaluation of the Shamir sharing polynomial written as an explicit coefficient sum
`∑ r : Fin (d + 1), c_r * x ^ r`. -/
theorem eval_sharingPolynomial_eq_sum {d : ℕ} (secret : F) (tail : Fin d → F) (x : F) :
    (Shamir.Polynomial.sharingPolynomial secret
        (Shamir.Polynomial.tailPolynomial d tail)).eval x =
      ∑ r : Fin (d + 1), polyCoeff secret tail r * x ^ r.val := by
  have hdeg :
      (Shamir.Polynomial.sharingPolynomial secret
        (Shamir.Polynomial.tailPolynomial d tail)).natDegree ≤ d :=
    Shamir.Polynomial.natDegree_sharingPolynomial_le secret
      (Shamir.Polynomial.tailPolynomial d tail) (Shamir.Polynomial.tailPolynomial_degree_lt d tail)
  rw [_root_.Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [polyCoeff_eq_sharingPolynomial_coeff]

/-- Feldman's public commitments `C_r = c_r • G` to the coefficients of the sharing polynomial
(`main.tex:201`). -/
def feldmanCommitments {d : ℕ} (G : E) (secret : F) (tail : Fin d → F) : Fin (d + 1) → E :=
  fun r => polyCoeff secret tail r • G

theorem feldmanCommitments_apply {d : ℕ} (G : E) (secret : F) (tail : Fin d → F)
    (r : Fin (d + 1)) :
    feldmanCommitments G secret tail r = polyCoeff secret tail r • G := by
  rfl

@[simp]
theorem feldmanCommitments_zero {d : ℕ} (G : E) (secret : F) (tail : Fin d → F) :
    feldmanCommitments G secret tail 0 = secret • G := by
  rfl

/-- Feldman's public polynomial `F(x) = c_0 G + c_1 G x + ... + c_d G x^d`
(`main.tex:203–206`, `eq:pub_poly`). -/
def evalPublicPoly {d : ℕ} (C : Fin (d + 1) → E) (x : F) : E :=
  ∑ r : Fin (d + 1), x ^ r.val • C r

/-- Expansion of `evalPublicPoly` as an explicit finite sum over `Fin (d + 1)`. -/
theorem evalPublicPoly_eq_sum {d : ℕ} (C : Fin (d + 1) → E) (x : F) :
    evalPublicPoly C x = ∑ r : Fin (d + 1), x ^ r.val • C r := by
  rfl

/-- Evaluating `evalPublicPoly` at `0` recovers the constant commitment `C 0`. -/
@[simp]
theorem evalPublicPoly_zero {d : ℕ} (C : Fin (d + 1) → E) :
    evalPublicPoly C (0 : F) = C 0 := by
  unfold evalPublicPoly
  rw [Fin.sum_univ_succ]
  simp

/-- `evalPublicPoly` is additive in the commitment vector. -/
theorem evalPublicPoly_add {d : ℕ} (C₁ C₂ : Fin (d + 1) → E) (x : F) :
    evalPublicPoly (C₁ + C₂) x = evalPublicPoly C₁ x + evalPublicPoly C₂ x := by
  simp only [evalPublicPoly, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- `evalPublicPoly` on the zero commitment vector vanishes identically. -/
@[simp]
theorem evalPublicPoly_zero_commits {d : ℕ} (x : F) :
    evalPublicPoly (0 : Fin (d + 1) → E) x = 0 := by
  simp [evalPublicPoly]

/-- `evalPublicPoly` commutes with finite sums of commitment vectors. -/
theorem evalPublicPoly_sum {ι : Type*} {d : ℕ} (S : Finset ι)
    (C : ι → Fin (d + 1) → E) (x : F) :
    evalPublicPoly (∑ i ∈ S, C i) x = ∑ i ∈ S, evalPublicPoly (C i) x := by
  simp only [evalPublicPoly, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

/-- Evaluating the public polynomial of Feldman commitments equals `f(x) • G`
(`main.tex:208`). -/
theorem evalPublicPoly_feldmanCommitments {d : ℕ} (G : E) (secret : F) (tail : Fin d → F)
    (x : F) :
    evalPublicPoly (feldmanCommitments G secret tail) x =
      (Shamir.Polynomial.sharingPolynomial secret
        (Shamir.Polynomial.tailPolynomial d tail)).eval x • G := by
  rw [eval_sharingPolynomial_eq_sum, Finset.sum_smul]
  unfold evalPublicPoly
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [feldmanCommitments_apply, smul_smul, mul_comm]

/-- Feldman's VSS share verification predicate: `s • G = F(x)` (`main.tex:208`). -/
def feldmanVerify {d : ℕ} (G : E) (C : Fin (d + 1) → E) (x s : F) : Prop :=
  s • G = evalPublicPoly C x

/-- Characterization of the Feldman share verification equation. -/
theorem feldmanVerify_iff {d : ℕ} (G : E) (C : Fin (d + 1) → E) (x s : F) :
    feldmanVerify G C x s ↔ s • G = evalPublicPoly C x := by
  rfl

/-- **Feldman VSS Completeness** (`main.tex:208`): every honestly generated Shamir share
satisfies `s • G = F(x_i)`. -/
theorem feldman_verify_complete [Fintype Party] (params : Params F Party)
    (G : E) (secret : F) (tail : Randomness params) (i : Party) :
    feldmanVerify G (feldmanCommitments G secret tail) (params.point i)
      (share params tail secret i) := by
  rw [feldmanVerify_iff, evalPublicPoly_feldmanCommitments]
  rfl

/-- **Feldman VSS Exact Verification Characterization** (`main.tex:208`): when `G ≠ 0`,
a share `s` verifies against the Feldman commitments of `(secret, tail)` if and only if
`s` equals the true Shamir share `share params tail secret i`. -/
theorem feldman_verify_iff_eq_share [Fintype Party] (params : Params F Party)
    {G : E} (hG : G ≠ 0) (secret : F) (tail : Randomness params) (i : Party) (s : F) :
    feldmanVerify G (feldmanCommitments G secret tail) (params.point i) s ↔
      s = share params tail secret i := by
  unfold feldmanVerify
  rw [evalPublicPoly_feldmanCommitments]
  exact (smul_left_injective F hG).eq_iff

private theorem sum_lagrangeWeightAtZero_mul_pow {ι : Type*} [Fintype ι]
    {x : ι → F} (hx : Function.Injective x) {r : ℕ} (hr : r < Fintype.card ι) :
    ∑ i : ι, x i ^ r * Shamir.Polynomial.lagrangeWeightAtZero x i =
      if r = 0 then (1 : F) else 0 := by
  have hdeg : ((_root_.Polynomial.X : _root_.Polynomial F) ^ r).degree < Fintype.card ι := by
    rw [_root_.Polynomial.degree_X_pow]
    exact_mod_cast hr
  have hrec := Shamir.Polynomial.reconstruct_eq_constantCoeff_of_eval_eq
    (x := x) (p := (_root_.Polynomial.X : _root_.Polynomial F) ^ r) hx hdeg
  rw [Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero] at hrec
  have heval : ∀ i : ι, ((_root_.Polynomial.X : _root_.Polynomial F) ^ r).eval (x i) = x i ^ r :=
    fun i => by simp
  simp_rw [heval] at hrec
  rw [hrec, _root_.Polynomial.constantCoeff_apply, _root_.Polynomial.coeff_X_pow]
  split_ifs with h0 h0'
  · rfl
  · omega
  · omega
  · rfl

/-- **Feldman VSS Commitment-Share Binding**: for *arbitrary* public commitments
`C : Fin (params.threshold + 1) → E` (without assuming discrete logarithms of `C` are known),
if every member of an authorized coalition `s` holds a Feldman-verified share `σ i`, then the
Lagrange-reconstructed secret satisfies `(reconstruct params s σ) • G = C 0`. -/
theorem feldman_reconstruct_smul_eq_commit_zero [Fintype Party] (params : Params F Party)
    (G : E) (C : Fin (params.threshold + 1) → E)
    {s : Finset Party} (hs : authorized params s) (σ : s → F)
    (hver : ∀ i : s, feldmanVerify G C (params.point i) (σ i)) :
    reconstruct params s σ • G = C 0 := by
  change Shamir.Polynomial.reconstruct (fun i : s => params.point i) σ • G = C 0
  rw [Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero, Finset.sum_smul]
  have hterm :
      ∀ i : s,
        (σ i * Shamir.Polynomial.lagrangeWeightAtZero (fun j : s => params.point j) i) • G =
          ∑ r : Fin (params.threshold + 1),
            (params.point i ^ r.val *
              Shamir.Polynomial.lagrangeWeightAtZero (fun j : s => params.point j) i) • C r := by
    intro i
    calc
      (σ i * Shamir.Polynomial.lagrangeWeightAtZero (fun j : s => params.point j) i) • G
          = Shamir.Polynomial.lagrangeWeightAtZero (fun j : s => params.point j) i •
              (σ i • G) := by
            rw [mul_comm, mul_smul]
      _ = Shamir.Polynomial.lagrangeWeightAtZero (fun j : s => params.point j) i •
            evalPublicPoly C (params.point i) := by
            rw [hver i]
      _ = ∑ r : Fin (params.threshold + 1),
            (params.point i ^ r.val *
              Shamir.Polynomial.lagrangeWeightAtZero (fun j : s => params.point j) i) • C r := by
            unfold evalPublicPoly
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [smul_smul, mul_comm]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hcard : params.threshold + 1 ≤ Fintype.card s := by
    rw [Fintype.card_coe]
    exact hs
  have hx : Function.Injective (fun j : s => params.point j) :=
    fun _ _ h => Subtype.ext (params.point_injective h)
  have hcollapse :
      ∀ r : Fin (params.threshold + 1),
        (∑ i : s,
          (params.point i ^ r.val *
            Shamir.Polynomial.lagrangeWeightAtZero (fun j : s => params.point j) i) • C r) =
        if r = 0 then C 0 else 0 := by
    intro r
    rw [← Finset.sum_smul, sum_lagrangeWeightAtZero_mul_pow hx (lt_of_lt_of_le r.isLt hcard)]
    by_cases hr : r.val = 0
    · have hr0 : r = 0 := Fin.ext hr
      simp [hr0]
    · have hr0 : r ≠ 0 := fun h => hr (by simp [h])
      simp [hr, hr0]
  simp_rw [hcollapse]
  simp

end FeldmanVSS

/-! ### 3. Pedersen's Distributed Key Generation (`main.tex:210–216, 381`) -/

section PedersenDKG

variable {F Party E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- Aggregated distributed private key `∑ i ∈ Q, c_0^i` over a qualified dealer set `Q`
(`main.tex:216`). -/
def dkgAggSecret (Q : Finset Party) (sec : Party → F) : F :=
  ∑ i ∈ Q, sec i

/-- Expansion of `dkgAggSecret` as the finite sum of individual dealer secrets over `Q`. -/
theorem dkgAggSecret_eq_sum (Q : Finset Party) (sec : Party → F) :
    dkgAggSecret Q sec = ∑ i ∈ Q, sec i := by
  rfl

/-- Aggregated Shamir tail randomness `∑ i ∈ Q, r_i` over a qualified dealer set `Q`. -/
def dkgAggTail [Fintype Party] (params : Params F Party) (Q : Finset Party)
    (tail : Party → Randomness params) : Randomness params :=
  ∑ i ∈ Q, tail i

/-- Participant `j`'s aggregated share `s_j = ∑ i ∈ Q, s_{ij}` of the distributed private key
(`main.tex:216, 381`). -/
def dkgAggShare (Q : Finset Party) (shares : Party → Party → F) (j : Party) : F :=
  ∑ i ∈ Q, shares i j

/-- Aggregated public polynomial `H(x) = ∑ i ∈ Q, F_i(x)` (`main.tex:216, 320`). -/
def dkgAggPublicPoly {d : ℕ} (Q : Finset Party) (C : Party → Fin (d + 1) → E) (x : F) : E :=
  ∑ i ∈ Q, evalPublicPoly (C i) x

/-- Derived distributed public key `pk = ∑ i ∈ Q, C_i(0)` (`main.tex:216, 320, 381`). -/
def dkgPublicKey {d : ℕ} (Q : Finset Party) (C : Party → Fin (d + 1) → E) : E :=
  ∑ i ∈ Q, C i 0

/-- Expansion of `dkgPublicKey` as the sum of constant commitments over `Q`. -/
theorem dkgPublicKey_eq_sum {d : ℕ} (Q : Finset Party) (C : Party → Fin (d + 1) → E) :
    dkgPublicKey Q C = ∑ i ∈ Q, C i 0 := by
  rfl

/-- Evaluating the aggregated public polynomial `H(x)` at `0` equals the distributed public key
`∑ i ∈ Q, C_i(0)` (`main.tex:216, 320, 381`). -/
theorem dkgAggPublicPoly_zero {d : ℕ} (Q : Finset Party) (C : Party → Fin (d + 1) → E) :
    dkgAggPublicPoly Q C (0 : F) = dkgPublicKey Q C := by
  simp [dkgAggPublicPoly, dkgPublicKey]

/-- `H(x)` equals evaluating the summed commitment vector `∑ i ∈ Q, C i` at `x`. -/
theorem dkgAggPublicPoly_eq_evalPublicPoly_sum {d : ℕ} (Q : Finset Party)
    (C : Party → Fin (d + 1) → E) (x : F) :
    dkgAggPublicPoly Q C x = evalPublicPoly (∑ i ∈ Q, C i) x :=
  (evalPublicPoly_sum Q C x).symm

/-- For honest Feldman commitments `C_i = feldmanCommitments G (sec i) (tail i)`, the derived
distributed public key equals `(∑ i ∈ Q, sec i) • G` (`main.tex:216, 381`). -/
theorem dkgPublicKey_eq_aggSecret_smul {d : ℕ} (G : E) (Q : Finset Party)
    (sec : Party → F) (tail : Party → Fin d → F) :
    dkgPublicKey Q (fun i => feldmanCommitments G (sec i) (tail i)) =
      dkgAggSecret Q sec • G := by
  rw [dkgPublicKey, dkgAggSecret, Finset.sum_smul]
  rfl

/-- If every qualified dealer `i ∈ Q` gave party `j` a Feldman-verified share, then party `j`'s
aggregated share `s_j` verifies against the aggregated public polynomial `H(x_j)`. -/
theorem dkgAggShare_verify {d : ℕ} (G : E) (Q : Finset Party)
    (C : Party → Fin (d + 1) → E) (shares : Party → Party → F) (x : F) (j : Party)
    (hver : ∀ i ∈ Q, feldmanVerify G (C i) x (shares i j)) :
    dkgAggShare Q shares j • G = dkgAggPublicPoly Q C x := by
  rw [dkgAggShare, Finset.sum_smul, dkgAggPublicPoly]
  exact Finset.sum_congr rfl fun i hi => hver i hi

/-- Any authorized coalition reconstructs `dkgAggSecret Q sec` from honest aggregated shares
(`main.tex:216`). -/
theorem dkg_reconstruct_eq_aggSecret [Fintype Party] (params : Params F Party) (Q : Finset Party)
    (sec : Party → F) (tail : Party → Randomness params)
    {s : Finset Party} (hs : authorized params s) :
    reconstruct params s
        (fun j : s => dkgAggShare Q (fun i k => share params (tail i) (sec i) k) j) =
      dkgAggSecret Q sec :=
  reconstruct_share_sum Q params tail sec hs

/-- **Pedersen DKG Public-Private Key Consistency**: for arbitrary commitments `C` of qualified
dealers `Q`, if every `i ∈ Q` gives every `j ∈ s` (for an authorized coalition `s`) a
Feldman-verified share, then Lagrange reconstruction of the aggregated shares produces a secret
whose scalar multiple of `G` equals the derived public key `H(0)` (`main.tex:216, 320, 381`). -/
theorem dkg_reconstruct_smul_eq_publicKey [Fintype Party] (params : Params F Party) (G : E)
    (Q : Finset Party) (C : Party → Fin (params.threshold + 1) → E)
    (shares : Party → Party → F) {s : Finset Party} (hs : authorized params s)
    (hver : ∀ i ∈ Q, ∀ j : s, feldmanVerify G (C i) (params.point j) (shares i j)) :
    reconstruct params s (fun j : s => dkgAggShare Q shares j) • G = dkgPublicKey Q C := by
  rw [← dkgAggPublicPoly_zero (F := F), dkgAggPublicPoly_eq_evalPublicPoly_sum,
    evalPublicPoly_zero]
  have hagg : ∀ j : s,
      feldmanVerify G (∑ i ∈ Q, C i) (params.point j) (dkgAggShare Q shares j) := by
    intro j
    unfold feldmanVerify
    rw [← dkgAggPublicPoly_eq_evalPublicPoly_sum]
    exact dkgAggShare_verify G Q C shares (params.point j) j (fun i hi => hver i hi j)
  exact feldman_reconstruct_smul_eq_commit_zero params G (∑ i ∈ Q, C i) hs
    (fun j : s => dkgAggShare Q shares j) hagg

/-- **DKG Threshold Share Secrecy (Single Honest Dealer)**: if at least one qualified dealer
`h ∈ Q` samples its Shamir tail polynomial uniformly at random over a finite field `F`, then
for any unauthorized coalition `U` (`U.card ≤ params.threshold`) and any fixed shares of the
remaining dealers `i ∈ Q \ {h}`, the distribution of `U`'s aggregated DKG shares is uniform on
`U → F` (and hence independent of `sec h` and of the aggregated distributed secret). -/
theorem dkg_unauthorized_view_uniform_of_honest_dealer [Fintype Party] [Fintype F]
    [DecidableEq Party] (params : Params F Party) (Q : Finset Party) {h : Party} (hh : h ∈ Q)
    (U : Finset Party) (hU : U.card ≤ params.threshold)
    (honestSecret : F) (otherShares : Party → Party → F) :
    (PMF.uniformOfFintype (Randomness params)).map
        (fun r_h (j : U) =>
          dkgAggShare Q
            (fun i k => if i = h then share params r_h honestSecret k else otherShares i k) j) =
      PMF.uniformOfFintype (U → F) := by
  let shift : U → F := fun j => ∑ i ∈ Q.erase h, otherShares i j
  have hfun :
      (fun r_h (j : U) =>
        dkgAggShare Q
          (fun i k => if i = h then share params r_h honestSecret k else otherShares i k) j) =
      (Equiv.addRight shift) ∘
        (fun r_h (j : U) => share params r_h honestSecret j) := by
    funext r_h j
    simp only [Function.comp_apply, Equiv.coe_addRight, Pi.add_apply, dkgAggShare, shift]
    rw [← Finset.add_sum_erase Q _ hh]
    simp only [↓reduceIte, add_right_inj]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [Finset.ne_of_mem_erase hi]
  rw [hfun, ← PMF.map_comp, uniformOfFintype_map_restrict_share params U hU honestSecret,
    PMF.uniformOfFintype_map_equiv]

end PedersenDKG

/-! ### 4. Bridge to `Cslib.Crypto.PrimeOrderGroupFamily` -/

section PrimeOrderGroupBridge

open Cslib.Crypto

/-- Specialization of `feldman_verify_iff_eq_share` to any prime-order cyclic group in a
`Cslib.Crypto.PrimeOrderGroupFamily` (such as elliptic curve prime-order subgroups,
`main.tex:201, 432`). -/
theorem primeOrderGroup_feldman_verify_iff_eq_share
    (F : PrimeOrderGroupFamily) (d : F.Desc) {Party : Type*} [Fintype Party]
    (params : Params (ZMod (F.order d)) Party)
    (secret : ZMod (F.order d)) (tail : Randomness params) (i : Party)
    (s : ZMod (F.order d)) :
    feldmanVerify (F.generator d) (feldmanCommitments (F.generator d) secret tail)
      (params.point i) s ↔ s = share params tail secret i :=
  feldman_verify_iff_eq_share params (F.generator_ne_zero d) secret tail i s

/-- Specialization of `dkg_reconstruct_smul_eq_publicKey` to any `PrimeOrderGroupFamily`. -/
theorem primeOrderGroup_dkg_reconstruct_smul_eq_publicKey
    (F : PrimeOrderGroupFamily) (d : F.Desc) {Party : Type*} [Fintype Party]
    (params : Params (ZMod (F.order d)) Party)
    (Q : Finset Party) (C : Party → Fin (params.threshold + 1) → F.Carrier d)
    (shares : Party → Party → ZMod (F.order d))
    {s : Finset Party} (hs : authorized params s)
    (hver : ∀ i ∈ Q, ∀ j : s,
      feldmanVerify (F.generator d) (C i) (params.point j) (shares i j)) :
    reconstruct params s (fun j : s => dkgAggShare Q shares j) • F.generator d =
      dkgPublicKey Q C :=
  dkg_reconstruct_smul_eq_publicKey params (F.generator d) Q C shares hs hver

end PrimeOrderGroupBridge

end Papers.arxiv_2212_10324
