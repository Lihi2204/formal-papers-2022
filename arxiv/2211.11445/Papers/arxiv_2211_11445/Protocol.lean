module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santosh Kumar Upadhyaya, Srinivas Vivek,
   "Revisiting a Privacy-Preserving Location-based Service Protocol using Edge Computing",
   arXiv:2211.11445, https://arxiv.org/abs/2211.11445, DOI:
   https://doi.org/10.1145/3538969.3544432. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recap of Ma et al.'s Edge-Based Privacy-Preserving LBS Protocol (`arXiv:2211.11445` §2)

Formalizes the protocol components recapped in Section 2 of Upadhyaya and Vivek
(`arXiv:2211.11445`, revisiting Ma et al., INFOCOM-BigSecurity 2019):

* Arithmetic Somewhat Homomorphic Encryption (`SheScheme`, `SheScheme.Correct`) and a concrete
  non-trivial polynomial evaluation witness (`polySheScheme`).
* Moving-average virtual user coordinates `(X_va, Y_va)` (`virtualLocation`, Eqs. (1)–(2)) and
  squared Euclidean distances `sqDist` (Eq. (3)).
* Shifted distance difference `z = 2 ^ l + dₐ - d_b` (`shiftedDiff`, Eqs. (4)–(5)), MSB
  extraction under `dₐ, d_b < 2 ^ l`, and the boundary behavior at `dₐ = 2 ^ l, d_b = 0`.
* Additive masking `w = z + ρ` (Eq. (6)) and modulo-`2 ^ l` reductions `wBar`, `rhoBar`
  (Eqs. (7)–(8)).
* The DGK encrypted-comparison polynomial step `dgkCoeff`, `dgkMaskedCoeff`, `dgkHasZero`
  (Eqs. (9)–(10)), together with its exact characterization for `ε = -1` and `ε = 1`.
-/

public section

namespace Papers.arxiv_2211_11445

open scoped Polynomial

section SheScheme

/-- Abstract arithmetic homomorphic encryption interface supporting encryption, decryption, and
homomorphic addition, negation, subtraction, and multiplication (`arXiv:2211.11445` §2.1). -/
@[ext]
structure SheScheme (R C : Type*) where
  /-- Encrypt a plaintext element. -/
  enc : R → C
  /-- Homomorphic addition of two ciphertexts. -/
  add : C → C → C
  /-- Homomorphic negation of a ciphertext. -/
  neg : C → C
  /-- Homomorphic subtraction of two ciphertexts. -/
  sub : C → C → C
  /-- Homomorphic multiplication of two ciphertexts. -/
  mul : C → C → C
  /-- Decrypt a ciphertext. -/
  dec : C → R

/-- Correctness laws for an arithmetic `SheScheme` over a ring `R` (`arXiv:2211.11445` §2.1). -/
structure SheScheme.Correct {R C : Type*} [Ring R] (S : SheScheme R C) : Prop where
  /-- Decryption recovers the plaintext of a fresh encryption. -/
  dec_enc : ∀ m, S.dec (S.enc m) = m
  /-- Decryption commutes with homomorphic addition. -/
  dec_add : ∀ c₁ c₂, S.dec (S.add c₁ c₂) = S.dec c₁ + S.dec c₂
  /-- Decryption commutes with homomorphic negation. -/
  dec_neg : ∀ c, S.dec (S.neg c) = -S.dec c
  /-- Decryption commutes with homomorphic subtraction. -/
  dec_sub : ∀ c₁ c₂, S.dec (S.sub c₁ c₂) = S.dec c₁ - S.dec c₂
  /-- Decryption commutes with homomorphic multiplication. -/
  dec_mul : ∀ c₁ c₂, S.dec (S.mul c₁ c₂) = S.dec c₁ * S.dec c₂

/-- Concrete non-trivial `SheScheme` over `R[X]`, encrypting `m` as `m + (X - s) * noise` and
decrypting by evaluation at secret `s`. -/
noncomputable def polySheScheme {R : Type*} [CommRing R] (s noise : R) : SheScheme R R[X] where
  enc m := Polynomial.C m + (Polynomial.X - Polynomial.C s) * Polynomial.C noise
  add := (· + ·)
  neg := (-·)
  sub := (· - ·)
  mul := (· * ·)
  dec p := p.eval s

/-- Correctness of `polySheScheme` for every commutative ring `R`, secret `s`, and `noise`. -/
theorem polySheScheme_correct {R : Type*} [CommRing R] (s noise : R) :
    (polySheScheme s noise).Correct where
  dec_enc m := by simp [polySheScheme]
  dec_add c₁ c₂ := by simp [polySheScheme]
  dec_neg c := by simp [polySheScheme]
  dec_sub c₁ c₂ := by simp [polySheScheme]
  dec_mul c₁ c₂ := by simp [polySheScheme]

/-- When `noise ≠ 0`, `polySheScheme` encrypts into non-constant linear polynomials (`coeff 1 ≠ 0`),
so its ciphertext space is genuinely nontrivial. -/
theorem polySheScheme_enc_nontrivial {R : Type*} [CommRing R] (s noise : R) (hnoise : noise ≠ 0)
    (m : R) : ((polySheScheme s noise).enc m).coeff 1 = noise ∧
      ((polySheScheme s noise).enc m).coeff 1 ≠ 0 := by
  have hcoeff : ((polySheScheme s noise).enc m).coeff 1 = noise := by
    simp [polySheScheme, sub_mul]
  exact ⟨hcoeff, by rw [hcoeff]; exact hnoise⟩

/-- Homomorphic squared Euclidean distance computation from encrypted coordinates
(`main.tex:242`). -/
def sqDistCipher {R C : Type*} (S : SheScheme R C) (cx₁ cy₁ cx₂ cy₂ : C) : C :=
  let dx := S.sub cx₁ cx₂
  let dy := S.sub cy₁ cy₂
  S.add (S.mul dx dx) (S.mul dy dy)

/-- Decryption of `sqDistCipher` equals `(x₁ - x₂)^2 + (y₁ - y₂)^2`. -/
theorem dec_sqDistCipher {R C : Type*} [Ring R] {S : SheScheme R C} (hS : S.Correct)
    (cx₁ cy₁ cx₂ cy₂ : C) :
    S.dec (sqDistCipher S cx₁ cy₁ cx₂ cy₂) =
      (S.dec cx₁ - S.dec cx₂) ^ 2 + (S.dec cy₁ - S.dec cy₂) ^ 2 := by
  simp only [sqDistCipher, hS.dec_add, hS.dec_mul, hS.dec_sub, sq]

/-- Homomorphic shifted distance difference computation (`main.tex:255`). -/
def diffShiftCipher {R C : Type*} (S : SheScheme R C) (cTwoPow ca cb : C) : C :=
  S.add cTwoPow (S.add ca (S.neg cb))

/-- Decryption of `diffShiftCipher` equals `2^l + dₐ - d_b`. -/
theorem dec_diffShiftCipher {R C : Type*} [CommRing R] {S : SheScheme R C} (hS : S.Correct)
    (cTwoPow ca cb : C) :
    S.dec (diffShiftCipher S cTwoPow ca cb) = S.dec cTwoPow + S.dec ca - S.dec cb := by
  simp only [diffShiftCipher, hS.dec_add, hS.dec_neg]
  ring

/-- Homomorphic masked shifted difference `⟦w⟧ = ⟦z⟧ + ⟦ρ⟧` (`main.tex:259`). -/
def maskedDiffShiftCipher {R C : Type*} (S : SheScheme R C) (cz crho : C) : C :=
  S.add cz crho

/-- Decryption of `maskedDiffShiftCipher` equals `z + ρ`. -/
theorem dec_maskedDiffShiftCipher {R C : Type*} [Ring R] {S : SheScheme R C} (hS : S.Correct)
    (cz crho : C) :
    S.dec (maskedDiffShiftCipher S cz crho) = S.dec cz + S.dec crho := by
  simp only [maskedDiffShiftCipher, hS.dec_add]

/-- Homomorphic multiplicatively masked distance difference `(⟦dₐ⟧ - ⟦d_b⟧) · ⟦R⟧`
(`main.tex:411`). -/
def scaledDiffCipher {R C : Type*} (S : SheScheme R C) (ca cb cR : C) : C :=
  S.mul (S.sub ca cb) cR

/-- Decryption of `scaledDiffCipher` equals `(dₐ - d_b) * R`. -/
theorem dec_scaledDiffCipher {R C : Type*} [Ring R] {S : SheScheme R C} (hS : S.Correct)
    (ca cb cR : C) :
    S.dec (scaledDiffCipher S ca cb cR) = (S.dec ca - S.dec cb) * S.dec cR := by
  simp only [scaledDiffCipher, hS.dec_mul, hS.dec_sub]

end SheScheme

section MovingAverageAndDistance

/-- Virtual user location computed by the edge node as the `t`-window moving average of historical
locations ending at query index `η` (`main.tex:222-228`). -/
noncomputable def virtualLocation (t : ℕ) (loc : ℤ → EuclideanSpace ℝ (Fin 2)) (η : ℤ) :
    EuclideanSpace ℝ (Fin 2) :=
  (t : ℝ)⁻¹ • ∑ s ∈ Finset.range t, loc (η - s)

/-- Multiplying `virtualLocation` by window size `t > 0` recovers the window sum. -/
theorem smul_virtualLocation {t : ℕ} (ht : 0 < t) (loc : ℤ → EuclideanSpace ℝ (Fin 2))
    (η : ℤ) :
    (t : ℝ) • virtualLocation t loc η = ∑ s ∈ Finset.range t, loc (η - s) := by
  have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  rw [virtualLocation, smul_smul, mul_inv_cancel₀ htR, one_smul]

/-- Congruence of `virtualLocation` when two trajectories agree on the `t`-step window. -/
theorem virtualLocation_congr (t : ℕ) {loc₁ loc₂ : ℤ → EuclideanSpace ℝ (Fin 2)} {η : ℤ}
    (h : ∀ s < t, loc₁ (η - s) = loc₂ (η - s)) :
    virtualLocation t loc₁ η = virtualLocation t loc₂ η := by
  unfold virtualLocation
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  exact h s (Finset.mem_range.mp hs)

/-- `virtualLocation` vanishes whenever the window sum vanishes. -/
theorem virtualLocation_eq_zero_of_sum_eq_zero (t : ℕ) (loc : ℤ → EuclideanSpace ℝ (Fin 2))
    (η : ℤ) (hsum : ∑ s ∈ Finset.range t, loc (η - s) = 0) :
    virtualLocation t loc η = 0 := by
  rw [virtualLocation, hsum, smul_zero]

/-- Coordinate formula for `virtualLocation` matching Equations (1)–(2). -/
theorem virtualLocation_apply {t : ℕ} (ht : 0 < t) (loc : ℤ → EuclideanSpace ℝ (Fin 2))
    (η : ℤ) (i : Fin 2) :
    virtualLocation t loc η i =
      (loc η i + ∑ s ∈ Finset.Ico 1 t, loc (η - s) i) / t := by
  rw [virtualLocation, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  have hsplit : ∑ s ∈ Finset.range t, (loc (η - s)).ofLp i =
      (loc η).ofLp i + ∑ s ∈ Finset.Ico 1 t, (loc (η - s)).ofLp i := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) ht]
    rw [show Finset.Ico 0 1 = ({0} : Finset ℕ) by decide]
    simp
  rw [hsplit, inv_mul_eq_div]

/-- First coordinate `(X_va)` formula matching Equation (1). -/
theorem virtualLocation_apply_zero {t : ℕ} (ht : 0 < t) (loc : ℤ → EuclideanSpace ℝ (Fin 2))
    (η : ℤ) :
    virtualLocation t loc η 0 =
      (loc η 0 + ∑ s ∈ Finset.Ico 1 t, loc (η - s) 0) / t :=
  virtualLocation_apply ht loc η 0

/-- Second coordinate `(Y_va)` formula matching Equation (2). -/
theorem virtualLocation_apply_one {t : ℕ} (ht : 0 < t) (loc : ℤ → EuclideanSpace ℝ (Fin 2))
    (η : ℤ) :
    virtualLocation t loc η 1 =
      (loc η 1 + ∑ s ∈ Finset.Ico 1 t, loc (η - s) 1) / t :=
  virtualLocation_apply ht loc η 1

/-- Squared Euclidean distance in `EuclideanSpace ℝ (Fin 2)` (`main.tex:242`). -/
noncomputable def sqDist (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dist u v ^ 2

/-- Definitional equation for `sqDist` (`dist u v ^ 2`). -/
theorem sqDist_eq_dist_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    sqDist u v = dist u v ^ 2 := by
  rfl

/-- Coordinate expansion of `sqDist`: `(u 0 - v 0)^2 + (u 1 - v 1)^2`. -/
theorem sqDist_eq_coords (u v : EuclideanSpace ℝ (Fin 2)) :
    sqDist u v = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [sqDist, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

end MovingAverageAndDistance

section ComparisonEncoding

/-- Shifted distance difference `z = 2 ^ l + dₐ - d_b` (`main.tex:255`). -/
@[expose] def shiftedDiff (l dₐ d_b : ℕ) : ℕ :=
  2 ^ l + dₐ - d_b

/-- Recovering the signed integer difference `dₐ - d_b` from `shiftedDiff l dₐ d_b` by subtracting
`2 ^ l`, whenever `d_b ≤ 2 ^ l + dₐ`. -/
theorem shiftedDiff_sub_two_pow_int {l dₐ d_b : ℕ} (hbound : d_b ≤ 2 ^ l + dₐ) :
    (shiftedDiff l dₐ d_b : ℤ) - (2 ^ l : ℤ) = (dₐ : ℤ) - (d_b : ℤ) := by
  unfold shiftedDiff
  zify [hbound]
  ring

/-- Modular collision of `shiftedDiff` on the extreme pairs `(0, 1)` and `(2 ^ l - 1, 0)` for
`l ≥ 1`. -/
theorem shiftedDiff_zero_one_mod_eq {l : ℕ} (hl : 1 ≤ l) :
    shiftedDiff l 0 1 % 2 ^ l = shiftedDiff l (2 ^ l - 1) 0 % 2 ^ l := by
  have hpow : 2 ≤ 2 ^ l := Nat.one_lt_two_pow (by omega)
  unfold shiftedDiff
  have h1 : 2 ^ l + 0 - 1 = 2 ^ l - 1 := by omega
  have h2 : 2 ^ l + (2 ^ l - 1) - 0 = (2 ^ l - 1) + 2 ^ l * 1 := by omega
  rw [h1, h2, Nat.add_mul_mod_self_left]

/-- Under the strict upper bound `dₐ, d_b < 2 ^ l`, `shiftedDiff l dₐ d_b` lies in
`[1, 2 ^ (l + 1))`. -/
theorem shiftedDiff_pos_and_lt {l dₐ d_b : ℕ} (ha : dₐ < 2 ^ l) (hb : d_b < 2 ^ l) :
    1 ≤ shiftedDiff l dₐ d_b ∧ shiftedDiff l dₐ d_b < 2 ^ (l + 1) := by
  unfold shiftedDiff
  rw [pow_succ]
  omega

/-- Under the strict bound `dₐ, d_b < 2 ^ l`, the `l`-th bit `z_l` of `z = 2 ^ l + dₐ - d_b` is
`true` (1) iff `d_b ≤ dₐ`, and `false` (0) iff `dₐ < d_b` (`main.tex:257`). -/
theorem testBit_shiftedDiff_eq {l dₐ d_b : ℕ} (ha : dₐ < 2 ^ l) (hb : d_b < 2 ^ l) :
    (shiftedDiff l dₐ d_b).testBit l = decide (d_b ≤ dₐ) := by
  unfold shiftedDiff
  by_cases h : d_b ≤ dₐ
  · have hdiv : (2 ^ l + dₐ - d_b) / 2 ^ l = 1 := by
      rw [show 2 ^ l + dₐ - d_b = (dₐ - d_b) + 2 ^ l * 1 by omega,
        Nat.add_mul_div_left _ _ (pow_pos (by decide) l), Nat.div_eq_of_lt (by omega)]
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, h]
  · have hlt : 2 ^ l + dₐ - d_b < 2 ^ l := by omega
    rw [Nat.testBit_eq_false_of_lt hlt]
    simp [h]

/-- Boundary formalization note (`main.tex:250-257`): allowing equality `m = 2 ^ l` in `2 ^ l ≥ m`
permits `dₐ = 2 ^ l, d_b = 0`, yielding `z = 2 ^ (l + 1)` whose `l`-th bit is `0` despite
`d_b ≤ dₐ`. -/
theorem shiftedDiff_boundary_counterexample :
    let l := 2
    let m := 4
    let dₐ := 4
    let d_b := 0
    m ≤ 2 ^ l ∧ dₐ ≤ m ∧ d_b ≤ m ∧ d_b ≤ dₐ ∧
      shiftedDiff l dₐ d_b = 2 ^ (l + 1) ∧ (shiftedDiff l dₐ d_b).testBit l = false := by
  decide

/-- Additive mask `w = z + ρ` (`main.tex:259`). -/
@[expose] def wValue (z ρ : ℕ) : ℕ :=
  z + ρ

/-- Reduced masked value `w̄ = (z + ρ) mod 2 ^ l` (`main.tex:266`). -/
@[expose] def wBar (l z ρ : ℕ) : ℕ :=
  (z + ρ) % 2 ^ l

/-- Reduced mask `ρ̄ = ρ mod 2 ^ l` (`main.tex:276`). -/
@[expose] def rhoBar (l ρ : ℕ) : ℕ :=
  ρ % 2 ^ l

@[simp]
theorem wBar_lt (l z ρ : ℕ) : wBar l z ρ < 2 ^ l :=
  Nat.mod_lt _ (pow_pos (by decide) l)

@[simp]
theorem rhoBar_lt (l ρ : ℕ) : rhoBar l ρ < 2 ^ l :=
  Nat.mod_lt _ (pow_pos (by decide) l)

end ComparisonEncoding

section DGKComparison

/-- Integer `0`/`1` value of bit `j` of a natural number `n`. -/
def bitInt (n j : ℕ) : ℤ :=
  if n.testBit j then 1 else 0

/-- Integer `0`/`1` XOR of bit `j` of `a` and `b`. -/
def bitXorInt (a b j : ℕ) : ℤ :=
  if a.testBit j != b.testBit j then 1 else 0

/-- Plaintext DGK coefficient `c_j` at bit position `j : Fin l` (`main.tex:289`). -/
def dgkCoeff (l wbar rhobar : ℕ) (ε : ℤ) (j : Fin l) : ℤ :=
  bitInt wbar j - bitInt rhobar j + ε +
    3 * ∑ v ∈ Finset.univ.filter (fun v : Fin l ↦ j.val < v.val), bitXorInt wbar rhobar v

/-- Multiplicatively blinded DGK coefficient `c̄_j = ξ_j · c_j` (`main.tex:293`). -/
def dgkMaskedCoeff (l wbar rhobar : ℕ) (ε : ℤ) (ξ : Fin l → ℤ) (j : Fin l) : ℤ :=
  ξ j * dgkCoeff l wbar rhobar ε j

/-- LBS zero-presence test on the decrypted DGK vector (`main.tex:298`, `subsec:last`). -/
def dgkHasZero (l wbar rhobar : ℕ) (ε : ℤ) (ξ : Fin l → ℤ) : Bool :=
  decide (∃ j : Fin l, dgkMaskedCoeff l wbar rhobar ε ξ j = 0)

private lemma bitInt_sub_bitInt_range (a b j : ℕ) :
    -1 ≤ bitInt a j - bitInt b j ∧ bitInt a j - bitInt b j ≤ 1 := by
  unfold bitInt
  split_ifs <;> omega

private lemma bitXorInt_nonneg (a b j : ℕ) : 0 ≤ bitXorInt a b j := by
  unfold bitXorInt
  split_ifs <;> omega

private lemma bitXorInt_le_one (a b j : ℕ) : bitXorInt a b j ≤ 1 := by
  unfold bitXorInt
  split_ifs <;> omega

private lemma dgkCoeff_bound (l wbar rhobar : ℕ) {ε : ℤ} (hε : -1 ≤ ε ∧ ε ≤ 1) (j : Fin l) :
    -(3 * (l : ℤ) + 2) ≤ dgkCoeff l wbar rhobar ε j ∧
      dgkCoeff l wbar rhobar ε j ≤ 3 * (l : ℤ) + 2 := by
  unfold dgkCoeff
  have hb := bitInt_sub_bitInt_range wbar rhobar j
  have hs0 : 0 ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin l ↦ j.val < v.val),
      bitXorInt wbar rhobar v :=
    Finset.sum_nonneg fun v _ ↦ bitXorInt_nonneg wbar rhobar v
  have hs1 : ∑ v ∈ Finset.univ.filter (fun v : Fin l ↦ j.val < v.val),
      bitXorInt wbar rhobar v ≤ l := by
    calc ∑ v ∈ Finset.univ.filter (fun v : Fin l ↦ j.val < v.val), bitXorInt wbar rhobar v
        ≤ ∑ _v ∈ Finset.univ.filter (fun v : Fin l ↦ j.val < v.val), (1 : ℤ) :=
          Finset.sum_le_sum fun v _ ↦ bitXorInt_le_one wbar rhobar v
      _ ≤ (Finset.univ.filter (fun v : Fin l ↦ j.val < v.val)).card := by simp
      _ ≤ (Finset.univ : Finset (Fin l)).card := by
          exact_mod_cast Finset.card_filter_le Finset.univ (fun v : Fin l ↦ j.val < v.val)
      _ = l := by simp
  omega

/-- Absolute-value bound on `dgkCoeff` when `|ε| ≤ 1`: `|dgkCoeff| ≤ 3 * l + 2` (justifying
equivalence with modulo-`u` zero-testing for any DGK plaintext modulus `u > 3 * l + 2`). -/
theorem abs_dgkCoeff_le (l wbar rhobar : ℕ) {ε : ℤ} (hε : |ε| ≤ 1) (j : Fin l) :
    |dgkCoeff l wbar rhobar ε j| ≤ 3 * (l : ℤ) + 2 :=
  abs_le.mpr (dgkCoeff_bound l wbar rhobar (abs_le.mp hε) j)

private lemma nat_lt_iff_exists_top_diff {l a b : ℕ} (ha : a < 2 ^ l) (hb : b < 2 ^ l) :
    a < b ↔ ∃ j : Fin l, a.testBit j.val = false ∧ b.testBit j.val = true ∧
      ∀ v : Fin l, j.val < v.val → a.testBit v.val = b.testBit v.val := by
  constructor
  · intro hab
    induction l generalizing a b with
    | zero =>
        simp at ha hb
        omega
    | succ l ih =>
        have hdiv : a / 2 < b / 2 ∨ (a / 2 = b / 2 ∧ a % 2 = 0 ∧ b % 2 = 1) := by omega
        rcases hdiv with hlt | ⟨heq, ha0, hb1⟩
        · obtain ⟨j, hja, hjb, htop⟩ := ih (by omega) (by omega) hlt
          refine ⟨j.succ, ?_, ?_, ?_⟩
          · simp [Nat.testBit_succ, hja]
          · simp [Nat.testBit_succ, hjb]
          · intro v hv
            rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
            · simp at hv
            · simp only [Fin.val_succ, Nat.testBit_succ]
              exact htop v' (Nat.succ_lt_succ_iff.mp hv)
        · refine ⟨0, ?_, ?_, ?_⟩
          · simp [Nat.testBit_zero, ha0]
          · simp [Nat.testBit_zero, hb1]
          · intro v hv
            rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
            · simp at hv
            · simp only [Fin.val_succ, Nat.testBit_succ]
              rw [heq]
  · rintro ⟨j, hja, hjb, htop⟩
    have hcoeff : ∀ k, j.val < k → a.testBit k = b.testBit k := by
      intro k hk
      by_cases hkl : k < l
      · exact htop ⟨k, hkl⟩ hk
      · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide)
            (le_of_not_gt hkl))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide)
            (le_of_not_gt hkl)))]
    exact Nat.lt_of_testBit j.val hja hjb hcoeff

private lemma dgkCoeff_pos_of_lt_highDiff {l a b : ℕ} {ε : ℤ} (hε : -1 ≤ ε)
    {j v : Fin l} (hv : v.val < j.val) (hdiff : a.testBit j.val ≠ b.testBit j.val) :
    0 < dgkCoeff l a b ε v := by
  unfold dgkCoeff
  have hb := bitInt_sub_bitInt_range a b v
  have hmem : j ∈ Finset.univ.filter (fun u : Fin l ↦ v.val < u.val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hv
  have h1 : bitXorInt a b j.val = 1 := by
    simp [bitXorInt, hdiff]
  have hsingle : bitXorInt a b j.val ≤
      ∑ u ∈ Finset.univ.filter (fun u : Fin l ↦ v.val < u.val), bitXorInt a b u.val :=
    Finset.single_le_sum (fun u _ ↦ bitXorInt_nonneg a b u.val) hmem
  omega

private lemma dgkCoeff_sum_eq_zero_of_top_match {l a b : ℕ} {j : Fin l}
    (htop : ∀ v : Fin l, j.val < v.val → a.testBit v.val = b.testBit v.val) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin l ↦ j.val < v.val), bitXorInt a b v.val = 0 := by
  apply Finset.sum_eq_zero
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  simp [bitXorInt, htop v hv]

private lemma dgkCoeff_eq_of_eq {l a : ℕ} (ε : ℤ) (j : Fin l) :
    dgkCoeff l a a ε j = ε := by
  have hsum : ∑ v ∈ Finset.univ.filter (fun v : Fin l ↦ j.val < v.val),
      bitXorInt a a v.val = 0 :=
    dgkCoeff_sum_eq_zero_of_top_match fun _ _ ↦ rfl
  unfold dgkCoeff
  rw [hsum]
  ring

private lemma dgkCoeff_ne_zero_of_top_diff {l a b : ℕ} {ε : ℤ} (hε : ε = -1 ∨ ε = 1)
    {k : Fin l} (hka : a.testBit k.val = (ε == 1)) (hkb : b.testBit k.val = (ε != 1))
    (htop : ∀ v : Fin l, k.val < v.val → a.testBit v.val = b.testBit v.val) (j : Fin l) :
    dgkCoeff l a b ε j ≠ 0 := by
  rcases lt_trichotomy j.val k.val with hjlt | hjeq | hjgt
  · have hdiff : a.testBit k.val ≠ b.testBit k.val := by
      rcases hε with rfl | rfl <;> simp [hka, hkb]
    have hpos := dgkCoeff_pos_of_lt_highDiff (ε := ε) (by rcases hε with rfl | rfl <;> omega)
      hjlt hdiff
    omega
  · have hk_eq : j = k := Fin.ext hjeq
    subst hk_eq
    have hsum := dgkCoeff_sum_eq_zero_of_top_match htop
    unfold dgkCoeff
    rw [hsum]
    rcases hε with rfl | rfl <;> simp [bitInt, hka, hkb]
  · have htop' : ∀ v : Fin l, j.val < v.val → a.testBit v.val = b.testBit v.val :=
      fun v hv ↦ htop v (lt_trans hjgt hv)
    have hsum := dgkCoeff_sum_eq_zero_of_top_match htop'
    have heq := htop j hjgt
    unfold dgkCoeff
    rw [hsum]
    rcases hε with rfl | rfl <;> simp [bitInt, heq]

/-- Exact correctness of DGK with `ε = -1` for testing `rhobar < wbar` (`main.tex:298`,
`subsec:last`). -/
theorem exists_dgkCoeff_eq_zero_iff_gt {l wbar rhobar : ℕ}
    (hw : wbar < 2 ^ l) (hr : rhobar < 2 ^ l) :
    (∃ j : Fin l, dgkCoeff l wbar rhobar (-1) j = 0) ↔ rhobar < wbar := by
  constructor
  · rintro ⟨j, hj⟩
    by_contra hle
    rcases eq_or_lt_of_not_gt hle with rfl | hlt
    · rw [dgkCoeff_eq_of_eq] at hj
      omega
    · obtain ⟨k, hwk, hrk, htop⟩ := (nat_lt_iff_exists_top_diff hw hr).mp hlt
      exact dgkCoeff_ne_zero_of_top_diff (Or.inl rfl) (by simpa using hwk)
        (by simpa using hrk) htop j hj
  · intro hlt
    obtain ⟨j, hrj, hwj, htop⟩ := (nat_lt_iff_exists_top_diff hr hw).mp hlt
    refine ⟨j, ?_⟩
    have hsum := dgkCoeff_sum_eq_zero_of_top_match fun v hv ↦ (htop v hv).symm
    have hbit : bitInt wbar j - bitInt rhobar j = 1 := by simp [bitInt, hwj, hrj]
    unfold dgkCoeff
    linarith

/-- Exact characterization of DGK with `ε = 1`: detects `wbar < rhobar`. -/
theorem exists_dgkCoeff_eq_zero_iff_lt {l wbar rhobar : ℕ}
    (hw : wbar < 2 ^ l) (hr : rhobar < 2 ^ l) :
    (∃ j : Fin l, dgkCoeff l wbar rhobar 1 j = 0) ↔ wbar < rhobar := by
  constructor
  · rintro ⟨j, hj⟩
    by_contra hle
    rcases eq_or_lt_of_not_gt hle with heq | hgt
    · subst heq
      rw [dgkCoeff_eq_of_eq] at hj
      omega
    · obtain ⟨k, hrk, hwk, htop⟩ := (nat_lt_iff_exists_top_diff hr hw).mp hgt
      exact dgkCoeff_ne_zero_of_top_diff (Or.inr rfl) (by simpa using hwk)
        (by simpa using hrk) (fun v hv ↦ (htop v hv).symm) j hj
  · intro hlt
    obtain ⟨j, hwj, hrj, htop⟩ := (nat_lt_iff_exists_top_diff hw hr).mp hlt
    refine ⟨j, ?_⟩
    have hsum := dgkCoeff_sum_eq_zero_of_top_match htop
    have hbit : bitInt wbar j - bitInt rhobar j = -1 := by simp [bitInt, hwj, hrj]
    unfold dgkCoeff
    linarith

/-- If `ε = 0` (which `main.tex:286`'s phrase "between `1` and `-1`" technically admits if
interpreted as `[-1, 1]`), then `dgkCoeff` vanishes at the top bit whenever `wbar` and `rhobar`
agree on bit `l - 1`, even when `wbar = rhobar = 0`. -/
theorem dgkCoeff_zero_at_eps_zero_of_top_eq {l wbar rhobar : ℕ} (hl : 0 < l)
    (htop : wbar.testBit (l - 1) = rhobar.testBit (l - 1)) :
    dgkCoeff l wbar rhobar 0 ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩ = 0 := by
  have hfilter : Finset.univ.filter (fun v : Fin l ↦ l - 1 < v.val) = ∅ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_lt]
    omega
  unfold dgkCoeff
  rw [hfilter, Finset.sum_empty]
  simp [bitInt, htop]

/-- Masked DGK zero-detection with `ε = -1` and nonzero blinding multipliers `ξ` decides
`rhobar < wbar` (`main.tex:298`). -/
theorem dgkHasZero_neg_one_iff {l wbar rhobar : ℕ}
    (hw : wbar < 2 ^ l) (hr : rhobar < 2 ^ l) {ξ : Fin l → ℤ} (hξ : ∀ j, ξ j ≠ 0) :
    dgkHasZero l wbar rhobar (-1) ξ = true ↔ rhobar < wbar := by
  unfold dgkHasZero dgkMaskedCoeff
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj⟩
    rw [mul_eq_zero] at hj
    have hj0 : dgkCoeff l wbar rhobar (-1) j = 0 := hj.resolve_left (hξ j)
    exact (exists_dgkCoeff_eq_zero_iff_gt hw hr).mp ⟨j, hj0⟩
  · intro hlt
    obtain ⟨j, hj⟩ := (exists_dgkCoeff_eq_zero_iff_gt hw hr).mpr hlt
    exact ⟨j, by simp [hj]⟩

/-- End-to-end output of Ma et al.'s distance comparison step (`main.tex:255-298`). -/
def maComparisonOutput (l dₐ d_b ρ : ℕ) (ε : ℤ) (ξ : Fin l → ℤ) : Bool :=
  dgkHasZero l (wBar l (shiftedDiff l dₐ d_b) ρ) (rhoBar l ρ) ε ξ

/-- Congruence of `maComparisonOutput` with respect to `wBar`. -/
theorem maComparisonOutput_congr_wBar {l dₐ d_b d'ₐ d'_b ρ : ℕ} (ε : ℤ) (ξ : Fin l → ℤ)
    (hw : wBar l (shiftedDiff l dₐ d_b) ρ = wBar l (shiftedDiff l d'ₐ d'_b) ρ) :
    maComparisonOutput l dₐ d_b ρ ε ξ = maComparisonOutput l d'ₐ d'_b ρ ε ξ := by
  simp only [maComparisonOutput, hw]

/-- With `ε = -1` and nonzero `ξ`, `maComparisonOutput` equals
`decide (rhoBar l ρ < wBar l (shiftedDiff l dₐ d_b) ρ)`. -/
theorem maComparisonOutput_neg_one_eq {l dₐ d_b ρ : ℕ} {ξ : Fin l → ℤ} (hξ : ∀ j, ξ j ≠ 0) :
    maComparisonOutput l dₐ d_b ρ (-1) ξ =
      decide (rhoBar l ρ < wBar l (shiftedDiff l dₐ d_b) ρ) := by
  unfold maComparisonOutput
  apply Bool.eq_iff_iff.mpr
  rw [dgkHasZero_neg_one_iff (wBar_lt l _ ρ) (rhoBar_lt l ρ) hξ, decide_eq_true_eq]

/-- Concrete joint non-vacuity witness for `SheScheme.Correct` and Ma et al.'s homomorphic
distance/difference evaluation using `polySheScheme 7 3` over `ℤ[X]`. -/
theorem she_protocol_joint_witness :
    let S := polySheScheme (7 : ℤ) (3 : ℤ)
    S.Correct ∧
      S.dec (sqDistCipher S (S.enc 4) (S.enc 1) (S.enc 1) (S.enc 1)) = 9 ∧
      S.dec (diffShiftCipher S (S.enc 16) (S.enc 9) (S.enc 4)) = 21 ∧
      S.dec (maskedDiffShiftCipher S (S.enc 21) (S.enc 31)) = 52 ∧
      S.dec (scaledDiffCipher S (S.enc 9) (S.enc 4) (S.enc 101)) = 505 := by
  intro S
  have hS := polySheScheme_correct (7 : ℤ) (3 : ℤ)
  refine ⟨hS, ?_, ?_, ?_, ?_⟩
  · rw [dec_sqDistCipher hS, hS.dec_enc, hS.dec_enc]
    norm_num
  · rw [dec_diffShiftCipher hS, hS.dec_enc, hS.dec_enc, hS.dec_enc]
    norm_num
  · rw [dec_maskedDiffShiftCipher hS, hS.dec_enc, hS.dec_enc]
    norm_num
  · rw [dec_scaledDiffCipher hS, hS.dec_enc, hS.dec_enc, hS.dec_enc]
    norm_num

end DGKComparison

end Papers.arxiv_2211_11445
