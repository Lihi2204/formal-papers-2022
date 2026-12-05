module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. K. Sharma, Ritumoni Sarma, Neha Arora,
   Vidya Sagar, "Multisecret-sharing scheme with two-level security and its applications in
   Blockchain", arXiv:2209.03670, https://arxiv.org/abs/2209.03670. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Defs
public import Cslib.Crypto.Protocols.SecretSharing.Scheme
public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.TargetCollisionResistant
public import CslibFrontier.Crypto.Computational.ZeroKnowledge
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Shamir
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries and Two-Level Secret-Sharing Definitions (`arXiv:2209.03670`)

This module formalizes the Section 2 cryptographic preliminaries (`main.tex:130-230`,
reusing canonical `Cslib`, `CslibFrontier`, and `Mathlib` definitions) and the Section 3
constructions of the two-level single-secret and multi-secret sharing schemes over `ZMod p`
(`main.tex:263-418`) from R. K. Sharma, Ritumoni Sarma, Neha Arora, and Vidya Sagar,
*Multisecret-sharing scheme with two-level security and its applications in Blockchain*
(`arXiv:2209.03670`).

## Main definitions

- Section 2 upstream recalls (`main.tex:133-229`): `SecretSharingScheme`,
  `ThresholdAccessStructure`, `PerfectSecretSharing`, `ShamirParams`, `ShamirScheme`,
  `IsOneWayFunction`, `IsCollisionResistantHash`, `IsTargetCollisionResistantHash`,
  `ZeroKnowledgeProof`.
- Section 3.1.1 setup (`main.tex:265-285`): `TwoLevelSetup`, `TwoLevelSetup.toShamirParams`.
- Section 3.1 single-secret two-level scheme (`main.tex:286-350`): `singleSecretPoly`,
  `singleSecretHashPoly`, `singleSecretLevel1Share`, `singleSecretLevel2Share`,
  `recoverPoly`, `recoverSecret`, `verifyLevel1Poly`.
- Section 3.2 multi-secret two-level scheme (`main.tex:362-418`): `MultiSecretSetup`,
  `publicSum`, `alphaCoeff`, `multiSecretPoly`, `multiSecretHashPoly`,
  `multiSecretLevel1Share`, `multiSecretLevel2Share`, `multiSecretRecoverCoords`,
  `multiSecretRecoverMessage`, `combineMessageParity`.
-/

public section

namespace Papers.arxiv_2209_03670

open Polynomial

/-! ### Section 2: Definitions and Preliminaries (`main.tex:130-230`) -/

/-- A secret-sharing scheme (Definition 2.1, `main.tex:133-137`), recalled from `Cslib`. -/
abbrev SecretSharingScheme := Cslib.Crypto.Protocols.SecretSharing.Scheme

/-- A `(t, m)`-threshold access structure authorizing coalitions of size at least `t`
(Definition 2.1, `main.tex:135-136`), recalled from `CslibFrontier`. -/
abbrev ThresholdAccessStructure :=
  Cslib.Crypto.Protocols.SecretSharing.AccessStructure.threshold

/-- Perfect privacy for a secret-sharing scheme: conditioning on any unauthorized coalition's
view leaves the prior on secrets unchanged (Definition 2.2, `main.tex:147-149`), recalled
from `Cslib`. -/
abbrev PerfectSecretSharing :=
  @Cslib.Crypto.Protocols.SecretSharing.Scheme.PerfectlyPrivate

/-- Unbundled view-indistinguishability privacy over an access structure and source class
(Definition 2.2, `main.tex:147-149`), recalled from `CslibFrontier`. -/
abbrev AccessViewIndist :=
  @Cslib.Crypto.Protocols.SecretSharing.ViewIndist

/-- Unbundled posterior privacy over an access structure and source class
(Definition 2.2, `main.tex:147-149`), recalled from `CslibFrontier`. -/
abbrev AccessPosteriorPrivate :=
  @Cslib.Crypto.Protocols.SecretSharing.PosteriorPrivate

/-- Public parameters for Shamir's secret-sharing scheme (`main.tex:138-145`), recalled
from `Cslib`. -/
abbrev ShamirParams := Cslib.Crypto.Protocols.SecretSharing.Shamir.Params

/-- Shamir's finite-field threshold secret-sharing scheme with uniform randomness
(`main.tex:138-145`), recalled from `Cslib`. -/
noncomputable abbrev ShamirScheme := @Cslib.Crypto.Protocols.SecretSharing.Shamir.scheme

/-- Collision-resistant hash function family (Definition 2.3, `main.tex:152-159`), recalled
from `CslibFrontier`. -/
abbrev IsCollisionResistantHash := Cslib.Crypto.CollisionResistant

/-- Target collision-resistant keyed hash family (Definition 2.3, `main.tex:158`), recalled
from `CslibFrontier`. -/
abbrev IsTargetCollisionResistantHash :=
  Cslib.Crypto.KeyedHashFamily.TargetCollisionResistant

/-- Cryptographic one-way function (Definition 2.5, `main.tex:164-166`), recalled from
`CslibFrontier`. -/
abbrev IsOneWayFunction := Cslib.Crypto.OneWay

/-- Interactive zero-knowledge proof system satisfying completeness, soundness, and
zero-knowledge (Definition 2.9, `main.tex:227-229`), recalled from `CslibFrontier`. -/
abbrev ZeroKnowledgeProof := @Cslib.Crypto.ZKProof

/-! ### Section 3.1.1: Common Two-Level Setup (`main.tex:265-285`) -/

/-- Setup parameters for a `(t, m)`-threshold two-level secret-sharing scheme over `ZMod p`
(Section 3.1.1, `main.tex:265-285`): a prime modulus `p`, threshold `1 < t ≤ m`, and `m`
pairwise distinct nonzero public keys `a : Fin m → ZMod p`. -/
@[ext]
structure TwoLevelSetup (p t m : ℕ) where
  /-- Primality of the field modulus `p` (`main.tex:277`). -/
  prime_p : p.Prime
  /-- Threshold lower bound `1 < t` (`main.tex:278`). -/
  one_lt_t : 1 < t
  /-- Threshold upper bound `t ≤ m` (`main.tex:278`). -/
  t_le_m : t ≤ m
  /-- Public key `a_i ∈ 𝔽_p*` assigned to participant `P_i` (`main.tex:282`). -/
  a : Fin m → ZMod p
  /-- Distinct participants receive distinct public keys (`main.tex:282`). -/
  a_injective : Function.Injective a
  /-- Every participant's public key lies in `𝔽_p*`, i.e., is nonzero (`main.tex:282`). -/
  a_nonzero : ∀ i : Fin m, a i ≠ 0

namespace TwoLevelSetup

variable {p t m : ℕ}

/-- The participant count `m` is strictly less than the prime `p`, as `m` distinct nonzero
elements embed into `(ZMod p) \ {0}` of size `p - 1` (`main.tex:279`). -/
theorem m_lt_p (setup : TwoLevelSetup p t m) : m < p := by
  classical
  have : Fact p.Prime := ⟨setup.prime_p⟩
  have hinj : Set.InjOn setup.a (Finset.univ : Finset (Fin m)) :=
    setup.a_injective.injOn
  have hsub : Finset.univ.image setup.a ⊆ (Finset.univ : Finset (ZMod p)).erase 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨setup.a_nonzero i, Finset.mem_univ _⟩
  have hcard : m ≤ p - 1 := by
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = (Finset.univ.image setup.a).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.univ : Finset (ZMod p)).erase 0).card := Finset.card_le_card hsub
      _ = p - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
          Finset.card_univ, ZMod.card p]
  have hp : 0 < p := setup.prime_p.pos
  omega

/-- The threshold `t` is strictly positive. -/
theorem t_pos (setup : TwoLevelSetup p t m) : 0 < t :=
  lt_trans Nat.zero_lt_one setup.one_lt_t

/-- `ZMod p` is nonempty because `p` is prime. -/
theorem zmod_neZero (setup : TwoLevelSetup p t m) : NeZero p :=
  ⟨setup.prime_p.ne_zero⟩

/-- View a `TwoLevelSetup` as `Cslib` `Shamir.Params` with polynomial degree bound
`threshold = t - 1`, so coalitions of size at least `t` are authorized. -/
@[expose] def toShamirParams (setup : TwoLevelSetup p t m) :
    ShamirParams (ZMod p) (Fin m) where
  threshold := t - 1
  threshold_lt_card := by
    rw [Fintype.card_fin]
    have h1 := setup.one_lt_t
    have h2 := setup.t_le_m
    omega
  point := setup.a
  point_injective := setup.a_injective
  point_nonzero := setup.a_nonzero

/-- The underlying `Shamir.Params` threshold field is `t - 1`. -/
@[simp]
theorem toShamirParams_threshold (setup : TwoLevelSetup p t m) :
    setup.toShamirParams.threshold = t - 1 :=
  rfl

/-- The underlying `Shamir.Params` evaluation points coincide with `setup.a`. -/
@[simp]
theorem toShamirParams_point (setup : TwoLevelSetup p t m) :
    setup.toShamirParams.point = setup.a :=
  rfl

/-- Authorization in `setup.toShamirParams` is equivalent to `t ≤ S.card`. -/
theorem toShamirParams_authorized_iff [Fact p.Prime]
    (setup : TwoLevelSetup p t m) (S : Finset (Fin m)) :
    Cslib.Crypto.Protocols.SecretSharing.Shamir.authorized setup.toShamirParams S ↔
      t ≤ S.card := by
  change (t - 1) + 1 ≤ S.card ↔ t ≤ S.card
  have ht := setup.one_lt_t
  omega

end TwoLevelSetup

/-! ### Polynomial Coefficient Construction and Lagrange Recovery -/

/-- The polynomial `∑ j : Fin t, c j * X ^ j` over `ZMod p` determined by `t` coefficients. -/
noncomputable def polyOfCoeffs {p t : ℕ} (c : Fin t → ZMod p) : Polynomial (ZMod p) :=
  ∑ j : Fin t, C (c j) * X ^ (j : ℕ)

/-- The `n`-th coefficient of `polyOfCoeffs c` is `c ⟨n, h⟩` for `n < t` and `0` otherwise. -/
theorem coeff_polyOfCoeffs {p t : ℕ} (c : Fin t → ZMod p) (n : ℕ) :
    (polyOfCoeffs c).coeff n = if h : n < t then c ⟨n, h⟩ else 0 := by
  classical
  have hsum : (polyOfCoeffs c).coeff n = ∑ j : Fin t, (C (c j) * X ^ (j : ℕ)).coeff n := by
    change (lcoeff (ZMod p) n) (∑ j : Fin t, C (c j) * X ^ (j : ℕ)) = _
    rw [map_sum]
    rfl
  rw [hsum]
  simp only [coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro j _ hj
      have hne : n ≠ (j : ℕ) := fun heq => hj (Fin.ext heq.symm)
      simp [hne]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hne : n ≠ (j : ℕ) := fun heq => h (heq ▸ j.isLt)
    simp [hne]

/-- For `j : Fin t`, the `j`-th coefficient of `polyOfCoeffs c` is `c j`. -/
@[simp]
theorem coeff_polyOfCoeffs_fin {p t : ℕ} (c : Fin t → ZMod p) (j : Fin t) :
    (polyOfCoeffs c).coeff j = c j := by
  simp [coeff_polyOfCoeffs, j.isLt]

/-- Evaluation of `polyOfCoeffs c` at `x : ZMod p`. -/
theorem eval_polyOfCoeffs {p t : ℕ} (c : Fin t → ZMod p) (x : ZMod p) :
    (polyOfCoeffs c).eval x = ∑ j : Fin t, c j * x ^ (j : ℕ) := by
  have hsum : (polyOfCoeffs c).eval x = ∑ j : Fin t, (C (c j) * X ^ (j : ℕ)).eval x := by
    change (evalRingHom x) (∑ j : Fin t, C (c j) * X ^ (j : ℕ)) = _
    rw [map_sum]
    rfl
  rw [hsum]
  simp [eval_mul, eval_C, eval_pow, eval_X]

/-- `polyOfCoeffs c` has degree strictly less than `t`. -/
theorem degree_polyOfCoeffs_lt {p t : ℕ} (c : Fin t → ZMod p) :
    (polyOfCoeffs c).degree < t := by
  refine (degree_sum_le Finset.univ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe t)).mpr fun j _ => ?_
  calc (C (c j) * X ^ (j : ℕ)).degree
      ≤ (C (c j)).degree + (X ^ (j : ℕ)).degree := degree_mul_le _ _
    _ ≤ 0 + (j : ℕ) := add_le_add degree_C_le (degree_X_pow_le (j : ℕ))
    _ < t := by
      rw [zero_add]
      exact_mod_cast j.isLt

/-- Lagrange interpolation polynomial from a coalition `S` and its observed share values
(`main.tex:143, 323, 413`). -/
noncomputable def recoverPoly {p t m : ℕ} (setup : TwoLevelSetup p t m)
    (S : Finset (Fin m)) (vals : S → ZMod p) : Polynomial (ZMod p) :=
  let _ : Fact p.Prime := ⟨setup.prime_p⟩
  Lagrange.interpolate S.attach (fun i : S => setup.a i) vals

/-- Recovering the constant term (secret) from a coalition's shares via Lagrange interpolation
(`main.tex:143, 323, 347`). -/
noncomputable def recoverSecret {p t m : ℕ} (setup : TwoLevelSetup p t m)
    (S : Finset (Fin m)) (vals : S → ZMod p) : ZMod p :=
  (recoverPoly setup S vals).constantCoeff

/-- `recoverSecret` is the constant coefficient of the interpolated polynomial `recoverPoly`. -/
theorem recoverSecret_eq_constantCoeff {p t m : ℕ} (setup : TwoLevelSetup p t m)
    (S : Finset (Fin m)) (vals : S → ZMod p) :
    recoverSecret setup S vals = (recoverPoly setup S vals).constantCoeff := by
  rfl

/-- Any polynomial of degree strictly less than `S.card` is recovered identically by
`recoverPoly` from its evaluations on `S`. -/
theorem recoverPoly_eq_of_degree_lt {p t m : ℕ}
    (setup : TwoLevelSetup p t m) (S : Finset (Fin m)) {q : Polynomial (ZMod p)}
    (hq : q.degree < S.card) :
    recoverPoly setup S (fun i : S => q.eval (setup.a i)) = q := by
  classical
  have : Fact p.Prime := ⟨setup.prime_p⟩
  have hinj : Set.InjOn (fun i : S => setup.a i) (S.attach : Finset S) := by
    intro i _ j _ hij
    exact Subtype.ext (setup.a_injective hij)
  have hcard : q.degree < S.attach.card := by
    simpa [Finset.card_attach] using hq
  exact (Lagrange.eq_interpolate hinj hcard).symm

/-- `recoverPoly` evaluates to `vals i` at every participant `i ∈ S`. -/
theorem eval_recoverPoly_at_node {p t m : ℕ}
    (setup : TwoLevelSetup p t m) (S : Finset (Fin m)) (vals : S → ZMod p) (i : S) :
    (recoverPoly setup S vals).eval (setup.a i) = vals i := by
  classical
  have : Fact p.Prime := ⟨setup.prime_p⟩
  have hinj : Set.InjOn (fun j : S => setup.a j) (S.attach : Finset S) := by
    intro u _ v _ huv
    exact Subtype.ext (setup.a_injective huv)
  exact Lagrange.eval_interpolate_at_node vals hinj (Finset.mem_attach S i)

/-- `recoverSecret` agrees with `Cslib`'s `Shamir.reconstruct` on `setup.toShamirParams`. -/
theorem recoverSecret_eq_shamir_reconstruct {p t m : ℕ} [Fact p.Prime]
    (setup : TwoLevelSetup p t m) (S : Finset (Fin m)) (vals : S → ZMod p) :
    recoverSecret setup S vals =
      Cslib.Crypto.Protocols.SecretSharing.Shamir.reconstruct setup.toShamirParams S vals := by
  classical
  let q := recoverPoly setup S vals
  have hinj : Function.Injective (fun i : S => setup.a i) :=
    fun i j hij => Subtype.ext (setup.a_injective hij)
  have hdeg : q.degree < Fintype.card S := by
    have hq : q.degree < (S.attach : Finset S).card := by
      have : Fact p.Prime := ⟨setup.prime_p⟩
      exact Lagrange.degree_interpolate_lt vals
        (fun i _ j _ hij => Subtype.ext (setup.a_injective hij))
    simpa [Finset.card_attach, Fintype.card_coe] using hq
  have hvals : vals = fun i : S => q.eval (setup.a i) := by
    funext i
    exact (eval_recoverPoly_at_node setup S vals i).symm
  have hrec :=
    Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.reconstruct_eq_constantCoeff_of_eval_eq
      (p := q) hinj hdeg
  rw [← hvals] at hrec
  exact hrec.symm

/-! ### Section 3.1: Single-Secret Two-Level Scheme (`main.tex:263-350`) -/

/-- The dealer's secret polynomial `f(x) = s + r_1 x + ... + r_{t-1} x^{t-1}`
(Equation (3.1), `main.tex:289`). -/
noncomputable def singleSecretPoly {p : ℕ} (t : ℕ) (s : ZMod p) (r : Fin (t - 1) → ZMod p) :
    Polynomial (ZMod p) :=
  C s + ∑ j : Fin (t - 1), C (r j) * X ^ ((j : ℕ) + 1)

/-- The dealer's level-1 verification polynomial
`h(x) = H(s) + H(r_1) x + ... + H(r_{t-1}) x^{t-1}` (Equation (3.2), `main.tex:292`). -/
noncomputable def singleSecretHashPoly {p : ℕ} (t : ℕ) (H : ZMod p → ZMod p)
    (s : ZMod p) (r : Fin (t - 1) → ZMod p) : Polynomial (ZMod p) :=
  singleSecretPoly t (H s) (fun j => H (r j))

/-- Level-1 share `h(a_i)` initially distributed to participant `P_i` (`main.tex:294`). -/
noncomputable def singleSecretLevel1Share {p t m : ℕ}
    (setup : TwoLevelSetup p t m) (H : ZMod p → ZMod p)
    (s : ZMod p) (r : Fin (t - 1) → ZMod p) (i : Fin m) : ZMod p :=
  (singleSecretHashPoly t H s r).eval (setup.a i)

/-- Level-2 share `f(a_i)` held by the system and revealed to verified participants
(`main.tex:294, 325`). -/
noncomputable def singleSecretLevel2Share {p t m : ℕ}
    (setup : TwoLevelSetup p t m)
    (s : ZMod p) (r : Fin (t - 1) → ZMod p) (i : Fin m) : ZMod p :=
  (singleSecretPoly t s r).eval (setup.a i)

/-- System level-1 verification predicate: checks whether the polynomial interpolated by
coalition `S` matches the dealer's verification polynomial `h` (`main.tex:339-344`). -/
def verifyLevel1Poly {p t m : ℕ} (setup : TwoLevelSetup p t m)
    (h : Polynomial (ZMod p)) (S : Finset (Fin m)) (submitted : S → ZMod p) : Prop :=
  recoverPoly setup S submitted = h

/-- `verifyLevel1Poly` holds iff `recoverPoly` reproduces `h`. -/
theorem verifyLevel1Poly_iff {p t m : ℕ} (setup : TwoLevelSetup p t m)
    (h : Polynomial (ZMod p)) (S : Finset (Fin m)) (submitted : S → ZMod p) :
    verifyLevel1Poly setup h S submitted ↔ recoverPoly setup S submitted = h := by
  rfl

/-- `singleSecretLevel1Share` evaluates `singleSecretHashPoly` at `setup.a i`. -/
theorem singleSecretLevel1Share_eq_eval {p t m : ℕ}
    (setup : TwoLevelSetup p t m) (H : ZMod p → ZMod p)
    (s : ZMod p) (r : Fin (t - 1) → ZMod p) (i : Fin m) :
    singleSecretLevel1Share setup H s r i = (singleSecretHashPoly t H s r).eval (setup.a i) := by
  rfl

/-- `singleSecretLevel2Share` evaluates `singleSecretPoly` at `setup.a i`. -/
theorem singleSecretLevel2Share_eq_eval {p t m : ℕ}
    (setup : TwoLevelSetup p t m)
    (s : ZMod p) (r : Fin (t - 1) → ZMod p) (i : Fin m) :
    singleSecretLevel2Share setup s r i = (singleSecretPoly t s r).eval (setup.a i) := by
  rfl

/-- Evaluation of `singleSecretPoly t s r` at `x`. -/
theorem eval_singleSecretPoly {p : ℕ} (t : ℕ) (s : ZMod p) (r : Fin (t - 1) → ZMod p)
    (x : ZMod p) :
    (singleSecretPoly t s r).eval x = s + ∑ j : Fin (t - 1), r j * x ^ ((j : ℕ) + 1) := by
  have hsum :
      (∑ j : Fin (t - 1), C (r j) * X ^ ((j : ℕ) + 1)).eval x =
        ∑ j : Fin (t - 1), (C (r j) * X ^ ((j : ℕ) + 1)).eval x := by
    change (evalRingHom x) (∑ j : Fin (t - 1), C (r j) * X ^ ((j : ℕ) + 1)) = _
    rw [map_sum]
    rfl
  rw [singleSecretPoly, eval_add, eval_C, hsum]
  simp [eval_mul, eval_C, eval_pow, eval_X]

/-- Evaluation of `singleSecretHashPoly t H s r` at `x`. -/
theorem eval_singleSecretHashPoly {p : ℕ} (t : ℕ) (H : ZMod p → ZMod p) (s : ZMod p)
    (r : Fin (t - 1) → ZMod p) (x : ZMod p) :
    (singleSecretHashPoly t H s r).eval x =
      H s + ∑ j : Fin (t - 1), H (r j) * x ^ ((j : ℕ) + 1) :=
  eval_singleSecretPoly t (H s) (fun j => H (r j)) x

/-- `singleSecretPoly` coincides with `Cslib`'s `Shamir.Polynomial.sharingPolynomial`. -/
theorem singleSecretPoly_eq_sharingPolynomial {p : ℕ} [Fact p.Prime] (t : ℕ)
    (s : ZMod p) (r : Fin (t - 1) → ZMod p) :
    singleSecretPoly t s r =
      Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.sharingPolynomial s
        (Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.tailPolynomial (t - 1) r) := by
  classical
  ext n
  have hsum (m : ℕ) :
      (∑ j : Fin (t - 1), C (r j) * X ^ ((j : ℕ) + 1)).coeff m =
        ∑ j : Fin (t - 1), (C (r j) * X ^ ((j : ℕ) + 1)).coeff m := by
    change (lcoeff (ZMod p) m) (∑ j : Fin (t - 1), C (r j) * X ^ ((j : ℕ) + 1)) = _
    rw [map_sum]
    rfl
  change (C s + ∑ j : Fin (t - 1), C (r j) * X ^ ((j : ℕ) + 1)).coeff n =
    (C s + X * Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.tailPolynomial
      (t - 1) r).coeff n
  cases n with
  | zero =>
    rw [coeff_add, hsum 0]
    simp [coeff_X_pow]
  | succ k =>
    rw [coeff_add, coeff_C_succ, zero_add, hsum (k + 1), coeff_add, coeff_C_succ, zero_add,
      coeff_X_mul]
    simp only [coeff_C_mul, coeff_X_pow]
    by_cases hk : k < t - 1
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp only [↓reduceIte, mul_one]
        exact (Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.tailPolynomial_coeff
          (t - 1) r ⟨k, hk⟩).symm
      · intro j _ hj
        have hne : k ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
        simp [hne]
      · intro habs
        exact absurd (Finset.mem_univ _) habs
    · have hzero :
          (Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.tailPolynomial (t - 1) r).coeff
            k = 0 := by
        apply Polynomial.coeff_eq_zero_of_degree_lt
        exact lt_of_lt_of_le
          (Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.tailPolynomial_degree_lt
            (t - 1) r)
          (by exact_mod_cast Nat.le_of_not_lt hk)
      rw [hzero]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : k ≠ (j : ℕ) := fun h => hk (h ▸ j.isLt)
      simp [hne]

/-- Constant coefficient of `singleSecretPoly t s r` is `s`. -/
theorem constantCoeff_singleSecretPoly {p : ℕ} (t : ℕ)
    (s : ZMod p) (r : Fin (t - 1) → ZMod p) :
    (singleSecretPoly t s r).constantCoeff = s := by
  rw [constantCoeff_apply, coeff_zero_eq_eval_zero, eval_singleSecretPoly]
  simp

/-- Constant coefficient of `singleSecretHashPoly t H s r` is `H s`. -/
theorem constantCoeff_singleSecretHashPoly {p : ℕ} (t : ℕ)
    (H : ZMod p → ZMod p) (s : ZMod p) (r : Fin (t - 1) → ZMod p) :
    (singleSecretHashPoly t H s r).constantCoeff = H s :=
  constantCoeff_singleSecretPoly t (H s) (fun j => H (r j))

/-- Degree of `singleSecretPoly t s r` is strictly less than `t` when `0 < t`. -/
theorem degree_singleSecretPoly_lt {p : ℕ} {t : ℕ} (ht : 0 < t)
    (s : ZMod p) (r : Fin (t - 1) → ZMod p) :
    (singleSecretPoly t s r).degree < t := by
  unfold singleSecretPoly
  refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · exact degree_C_le.trans_lt (by exact_mod_cast ht)
  · refine (degree_sum_le Finset.univ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe t)).mpr fun j _ => ?_
    calc (C (r j) * X ^ ((j : ℕ) + 1)).degree
        ≤ (C (r j)).degree + (X ^ ((j : ℕ) + 1)).degree := degree_mul_le _ _
      _ ≤ 0 + ((j : ℕ) + 1) := add_le_add degree_C_le (degree_X_pow_le ((j : ℕ) + 1))
      _ < t := by
        rw [zero_add]
        have hj := j.isLt
        exact_mod_cast (by omega : (j : ℕ) + 1 < t)

/-- Degree of `singleSecretHashPoly t H s r` is strictly less than `t` when `0 < t`. -/
theorem degree_singleSecretHashPoly_lt {p : ℕ} {t : ℕ} (ht : 0 < t)
    (H : ZMod p → ZMod p) (s : ZMod p) (r : Fin (t - 1) → ZMod p) :
    (singleSecretHashPoly t H s r).degree < t :=
  degree_singleSecretPoly_lt ht (H s) (fun j => H (r j))

/-- Level-2 shares of the single-secret scheme coincide with `Cslib` `Shamir.share`. -/
theorem singleSecretLevel2Share_eq_shamir_share {p t m : ℕ} [Fact p.Prime]
    (setup : TwoLevelSetup p t m) (s : ZMod p) (r : Fin (t - 1) → ZMod p) (i : Fin m) :
    singleSecretLevel2Share setup s r i =
      Cslib.Crypto.Protocols.SecretSharing.Shamir.share setup.toShamirParams r s i := by
  change (singleSecretPoly t s r).eval (setup.a i) =
    (Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.sharingPolynomial s
      (Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.tailPolynomial (t - 1) r)).eval
        (setup.a i)
  rw [singleSecretPoly_eq_sharingPolynomial]

/-- Level-1 shares of the single-secret scheme coincide with `Cslib` `Shamir.share` applied
to `(H s, H ∘ r)`. -/
theorem singleSecretLevel1Share_eq_shamir_share {p t m : ℕ} [Fact p.Prime]
    (setup : TwoLevelSetup p t m) (H : ZMod p → ZMod p)
    (s : ZMod p) (r : Fin (t - 1) → ZMod p) (i : Fin m) :
    singleSecretLevel1Share setup H s r i =
      Cslib.Crypto.Protocols.SecretSharing.Shamir.share
        setup.toShamirParams (fun j => H (r j)) (H s) i := by
  unfold singleSecretLevel1Share singleSecretHashPoly
  exact singleSecretLevel2Share_eq_shamir_share setup (H s) (fun j => H (r j)) i

/-! ### Section 3.2: Multi-Secret Two-Level Scheme (`main.tex:362-418`) -/

/-- Setup parameters for the Section 3.2 multi-secret two-level sharing scheme over `ZMod p`
(`main.tex:365-367`): extends `TwoLevelSetup p t m` with message length `k` satisfying
`1 < k ≤ t` and `t ≤ m - 1` (so at least one parity coordinate exists beyond `t`). -/
@[ext]
structure MultiSecretSetup (p t m k : ℕ) extends TwoLevelSetup p t m where
  /-- Strictly more than one message coordinate: `1 < k` (`main.tex:366`). -/
  one_lt_k : 1 < k
  /-- Message length bounded by threshold: `k ≤ t` (`main.tex:366`). -/
  k_le_t : k ≤ t
  /-- Strict threshold bound `t < m`, matching `t ≤ m - 1` (`main.tex:366`). -/
  t_lt_m : t < m

namespace MultiSecretSetup

variable {p t m k : ℕ}

/-- Equivalent form `t ≤ m - 1` written in `main.tex:366`. -/
theorem t_le_m_sub_one (setup : MultiSecretSetup p t m k) : t ≤ m - 1 := by
  have := setup.t_lt_m
  omega

/-- The message length `k` is strictly less than the number of participants `m`. -/
theorem k_lt_m (setup : MultiSecretSetup p t m k) : k < m :=
  lt_of_le_of_lt setup.k_le_t setup.t_lt_m

/-- The message length `k` satisfies `k ≤ m`. -/
theorem k_le_m (setup : MultiSecretSetup p t m k) : k ≤ m :=
  le_of_lt setup.k_lt_m

end MultiSecretSetup

/-- Public sum `s̃ = ∑_{i=1}^m s_i` published by the dealer (`main.tex:371, 395`). -/
def publicSum {p m : ℕ} (s : Fin m → ZMod p) : ZMod p :=
  ∑ i : Fin m, s i

/-- `publicSum` equals the finite sum of all coordinates of `s`. -/
theorem publicSum_eq_sum {p m : ℕ} (s : Fin m → ZMod p) :
    publicSum s = ∑ i : Fin m, s i := by
  rfl

/-- Leave-one-out sum `α_i = ∑_{j ≠ i} s_j` (`main.tex:373, 396`). -/
def alphaCoeff {p m : ℕ} (s : Fin m → ZMod p) (i : Fin m) : ZMod p :=
  ∑ j ∈ Finset.univ.erase i, s j

/-- Fundamental identity `α_i + s_i = s̃`. -/
theorem alphaCoeff_add_self {p m : ℕ} (s : Fin m → ZMod p) (i : Fin m) :
    alphaCoeff s i + s i = publicSum s := by
  unfold alphaCoeff publicSum
  exact Finset.sum_erase_add Finset.univ s (Finset.mem_univ i)

/-- Explicit formula `α_i = s̃ - s_i`. -/
theorem alphaCoeff_eq_publicSum_sub {p m : ℕ} (s : Fin m → ZMod p) (i : Fin m) :
    alphaCoeff s i = publicSum s - s i :=
  eq_sub_of_add_eq (alphaCoeff_add_self s i)

/-- Recovery identity `s̃ - α_i = s_i` (`main.tex:417`). -/
theorem publicSum_sub_alphaCoeff {p m : ℕ} (s : Fin m → ZMod p) (i : Fin m) :
    publicSum s - alphaCoeff s i = s i := by
  rw [alphaCoeff_eq_publicSum_sub]
  ring

/-- The dealer's level-2 polynomial `f(x) = α_1 + α_2 x + ... + α_t x^{t-1}`
(Equation (3.3), `main.tex:377`). -/
noncomputable def multiSecretPoly {p m : ℕ} (t : ℕ) (ht : t ≤ m) (s : Fin m → ZMod p) :
    Polynomial (ZMod p) :=
  polyOfCoeffs (fun j : Fin t => alphaCoeff s ⟨j.1, lt_of_lt_of_le j.isLt ht⟩)

/-- The dealer's level-1 verification polynomial
`h(x) = H(α_1) + H(α_2) x + ... + H(α_t) x^{t-1}` (Equation (3.4), `main.tex:380`). -/
noncomputable def multiSecretHashPoly {p m : ℕ} (t : ℕ) (ht : t ≤ m)
    (H : ZMod p → ZMod p) (s : Fin m → ZMod p) : Polynomial (ZMod p) :=
  polyOfCoeffs (fun j : Fin t => H (alphaCoeff s ⟨j.1, lt_of_lt_of_le j.isLt ht⟩))

/-- The `j`-th coefficient of `multiSecretPoly` is `α_j`. -/
@[simp]
theorem coeff_multiSecretPoly {p m : ℕ} (t : ℕ) (ht : t ≤ m) (s : Fin m → ZMod p) (j : Fin t) :
    (multiSecretPoly t ht s).coeff j = alphaCoeff s ⟨j.1, lt_of_lt_of_le j.isLt ht⟩ :=
  coeff_polyOfCoeffs_fin _ j

/-- The `j`-th coefficient of `multiSecretHashPoly` is `H(α_j)`. -/
@[simp]
theorem coeff_multiSecretHashPoly {p m : ℕ} (t : ℕ) (ht : t ≤ m)
    (H : ZMod p → ZMod p) (s : Fin m → ZMod p) (j : Fin t) :
    (multiSecretHashPoly t ht H s).coeff j = H (alphaCoeff s ⟨j.1, lt_of_lt_of_le j.isLt ht⟩) :=
  coeff_polyOfCoeffs_fin _ j

/-- Evaluation of `multiSecretPoly` at `x`. -/
theorem eval_multiSecretPoly {p m : ℕ} (t : ℕ) (ht : t ≤ m) (s : Fin m → ZMod p) (x : ZMod p) :
    (multiSecretPoly t ht s).eval x =
      ∑ j : Fin t, alphaCoeff s ⟨j.1, lt_of_lt_of_le j.isLt ht⟩ * x ^ (j : ℕ) :=
  eval_polyOfCoeffs _ x

/-- Evaluation of `multiSecretHashPoly` at `x`. -/
theorem eval_multiSecretHashPoly {p m : ℕ} (t : ℕ) (ht : t ≤ m)
    (H : ZMod p → ZMod p) (s : Fin m → ZMod p) (x : ZMod p) :
    (multiSecretHashPoly t ht H s).eval x =
      ∑ j : Fin t, H (alphaCoeff s ⟨j.1, lt_of_lt_of_le j.isLt ht⟩) * x ^ (j : ℕ) :=
  eval_polyOfCoeffs _ x

/-- `multiSecretPoly` has degree strictly less than `t`. -/
theorem degree_multiSecretPoly_lt {p m : ℕ} (t : ℕ) (ht : t ≤ m) (s : Fin m → ZMod p) :
    (multiSecretPoly t ht s).degree < t :=
  degree_polyOfCoeffs_lt _

/-- `multiSecretHashPoly` has degree strictly less than `t`. -/
theorem degree_multiSecretHashPoly_lt {p m : ℕ} (t : ℕ) (ht : t ≤ m)
    (H : ZMod p → ZMod p) (s : Fin m → ZMod p) :
    (multiSecretHashPoly t ht H s).degree < t :=
  degree_polyOfCoeffs_lt _

/-- Level-1 share `h(a_i)` distributed to participant `P_i` in the multi-secret scheme
(`main.tex:382`). -/
noncomputable def multiSecretLevel1Share {p t m : ℕ}
    (setup : TwoLevelSetup p t m) (H : ZMod p → ZMod p)
    (s : Fin m → ZMod p) (i : Fin m) : ZMod p :=
  (multiSecretHashPoly t setup.t_le_m H s).eval (setup.a i)

/-- `multiSecretLevel1Share` evaluates `multiSecretHashPoly` at `setup.a i`. -/
theorem multiSecretLevel1Share_eq_eval {p t m : ℕ}
    (setup : TwoLevelSetup p t m) (H : ZMod p → ZMod p)
    (s : Fin m → ZMod p) (i : Fin m) :
    multiSecretLevel1Share setup H s i =
      (multiSecretHashPoly t setup.t_le_m H s).eval (setup.a i) := by
  rfl

/-- Level-2 share `f(a_i)` released after level-1 verification in the multi-secret scheme
(`main.tex:382, 415`). -/
noncomputable def multiSecretLevel2Share {p t m : ℕ}
    (setup : TwoLevelSetup p t m) (s : Fin m → ZMod p) (i : Fin m) : ZMod p :=
  (multiSecretPoly t setup.t_le_m s).eval (setup.a i)

/-- `multiSecretLevel2Share` evaluates `multiSecretPoly` at `setup.a i`. -/
theorem multiSecretLevel2Share_eq_eval {p t m : ℕ}
    (setup : TwoLevelSetup p t m) (s : Fin m → ZMod p) (i : Fin m) :
    multiSecretLevel2Share setup s i =
      (multiSecretPoly t setup.t_le_m s).eval (setup.a i) := by
  rfl

/-- Recovering the first `t` secret coordinates `s_j = s̃ - α_j` from the public sum `s̃` and
coalition `S`'s level-2 shares (`main.tex:417`). -/
noncomputable def multiSecretRecoverCoords {p t m : ℕ}
    (setup : TwoLevelSetup p t m) (sTilde : ZMod p)
    (S : Finset (Fin m)) (vals : S → ZMod p) (j : Fin t) : ZMod p :=
  sTilde - (recoverPoly setup S vals).coeff j

/-- `multiSecretRecoverCoords` subtracts the `j`-th coefficient of `recoverPoly` from `s̃`. -/
theorem multiSecretRecoverCoords_eq {p t m : ℕ}
    (setup : TwoLevelSetup p t m) (sTilde : ZMod p)
    (S : Finset (Fin m)) (vals : S → ZMod p) (j : Fin t) :
    multiSecretRecoverCoords setup sTilde S vals j =
      sTilde - (recoverPoly setup S vals).coeff j := by
  rfl

/-- Recovering the `k`-element secret message `(s_1, ..., s_k)` (`k ≤ t`) from `s̃` and
coalition `S`'s level-2 shares (`main.tex:417, 565`). -/
noncomputable def multiSecretRecoverMessage {p t m k : ℕ}
    (setup : TwoLevelSetup p t m) (hk : k ≤ t) (sTilde : ZMod p)
    (S : Finset (Fin m)) (vals : S → ZMod p) (j : Fin k) : ZMod p :=
  multiSecretRecoverCoords setup sTilde S vals ⟨j.1, lt_of_lt_of_le j.isLt hk⟩

/-- `multiSecretRecoverMessage` reads coordinate `j` from `multiSecretRecoverCoords`. -/
theorem multiSecretRecoverMessage_eq {p t m k : ℕ}
    (setup : TwoLevelSetup p t m) (hk : k ≤ t) (sTilde : ZMod p)
    (S : Finset (Fin m)) (vals : S → ZMod p) (j : Fin k) :
    multiSecretRecoverMessage setup hk sTilde S vals j =
      multiSecretRecoverCoords setup sTilde S vals ⟨j.1, lt_of_lt_of_le j.isLt hk⟩ := by
  rfl

/-- Assemble the `m`-vector `s = (msg_1, ..., msg_k, par_1, ..., par_{m-k})` from `k` message
coordinates and `m - k` parity coordinates (`main.tex:366, 394`). -/
def combineMessageParity {p m k : ℕ} (hk : k ≤ m)
    (msg : Fin k → ZMod p) (par : Fin (m - k) → ZMod p) (i : Fin m) : ZMod p :=
  if h : i.1 < k then msg ⟨i.1, h⟩ else par ⟨i.1 - k, by omega⟩

/-- On message indices `i < k`, `combineMessageParity` returns `msg i`. -/
@[simp]
theorem combineMessageParity_lt {p m k : ℕ} (hk : k ≤ m)
    (msg : Fin k → ZMod p) (par : Fin (m - k) → ZMod p) (j : Fin k) :
    combineMessageParity hk msg par ⟨j.1, lt_of_lt_of_le j.isLt hk⟩ = msg j := by
  simp [combineMessageParity, j.isLt]

/-- On parity indices `k ≤ i`, `combineMessageParity` returns the corresponding entry of `par`. -/
theorem combineMessageParity_ge {p m k : ℕ} (hk : k ≤ m)
    (msg : Fin k → ZMod p) (par : Fin (m - k) → ZMod p) (i : Fin m) (hi : k ≤ i.1) :
    combineMessageParity hk msg par i = par ⟨i.1 - k, by omega⟩ := by
  have hnot : ¬ i.1 < k := Nat.not_lt.mpr hi
  simp [combineMessageParity, hnot]

/-- The public sum splits as the sum of the message coordinates plus the sum of the parity
coordinates. -/
theorem publicSum_combineMessageParity {p m k : ℕ} (hk : k ≤ m)
    (msg : Fin k → ZMod p) (par : Fin (m - k) → ZMod p) :
    publicSum (combineMessageParity hk msg par) =
      (∑ j : Fin k, msg j) + (∑ r : Fin (m - k), par r) := by
  unfold publicSum
  let e : Fin k ⊕ Fin (m - k) ≃ Fin m :=
    (finSumFinEquiv).trans (finCongr (Nat.add_sub_of_le hk))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have heq : e (Sum.inl j) = ⟨j.1, lt_of_lt_of_le j.isLt hk⟩ := by
      ext
      simp [e]
    rw [heq]
    exact combineMessageParity_lt hk msg par j
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hi : k ≤ (e (Sum.inr r)).1 := by
      simp [e]
    rw [combineMessageParity_ge hk msg par (e (Sum.inr r)) hi]
    congr 1
    ext
    simp [e]

end Papers.arxiv_2209_03670
