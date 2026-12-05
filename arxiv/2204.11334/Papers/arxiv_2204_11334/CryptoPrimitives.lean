module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehong Wang, Dennis Sylvester, Hun-Seok
   Kim, David Blaauw, "Hardware Acceleration for Third-Generation FHE and PSI Based on It",
   arXiv:2204.11334, https://arxiv.org/abs/2204.11334. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11334.Defs
public import CslibFrontier.Crypto.Computational.SIS.Polynomial
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lattice Encryption Primitives and Augmented TFHE Subroutines

Correctness, noise-growth bounds, algebraic identities, and formalization-note counterexamples for
Sections 2.2–2.4 and Appendix A of
*Hardware Acceleration for Third-Generation FHE and PSI Based on It* (`arXiv:2204.11334`).

## Main results

* `lweDecrypt_eq_of_isLWEEnc`, `lweDecrypt_lweEncrypt`: LWE decryption correctness under
  `|e| < q / (2t)` (`eq:LWE`, `main.tex:120-124`).
* `isLWEEnc_add`: additive homomorphism of LWE (`main.tex:175`).
* `nand_msb_encoding`, `nand_literal_text_counterexample`: proof that the MSB of
  `(m₁ + m₂ + 2) mod 4` encodes `NAND(m₁, m₂)` together with a counterexample to the inverted
  case split written in `main.tex:175`.
* `rlweDecrypt_eq_of_isRLWEEnc`, `rlweRingEquiv`: RLWE decryption correctness under
  `|e|_∞ < Q / (2T)` (`eq:RLWE`, `main.tex:130-134`) and canonical identification of
  `Negacyclic (ZMod Q) N` with `AdjoinRoot (X^N + 1)` via `Cslib.Crypto.negacyclicEquiv`.
* `lwePhase_rlweToLWEAt`, `lweDecrypt_rlweToLWE`: RLWE-to-LWE sample extraction (`eq:RLWE2LWE`,
  `main.tex:578-586`).
* `gadgetDecomp_isGadgetDecomp`, `gadgetDecomp_polyNoiseBound`: canonical base-`B` gadget
  decomposition correctness and digit bound.
* `rlweMulRGSWWithDecomp_enc`, `rlweMulRGSW_enc`, `unweighted_rgsw_decomp_counterexample`:
  `RLWE ⊗ RGSW` external-product phase, noise bound, and counterexample showing unweighted
  decomposition (`main.tex:156`) breaks phase cancellation.
* `fhewAccum_enc`: FHEW homomorphic accumulator loop (`sec:backgroundsub3`, `main.tex:177-180`).
* `cmux_enc`, `blindRotate_enc`, `blindRotateBits_enc`: exact phase and noise bounds for `CMUX`
  (`eq:CMUX`), `BlindRotate` (`eq:blindrotate`), and multi-bit binary blind rotation.
* `rlweKeySwitchWithDecomp_enc`, `rlweKeySwitch_enc`, `unweighted_keySwitch_counterexample`:
  RLWE key-switch correctness (`eq:KS`, `main.tex:224-236`) and counterexample for unweighted
  decomposition (`main.tex:232`).
-/

public section

namespace Papers.arxiv_2204_11334

open Cslib

/-! ### Scaled nearest-integer rounding and `scalePoly` algebra -/

/-- Exact rounding recovery: if `T ∣ Q`, `0 < T`, `0 < Q`, and `2 * T * |e| < Q`, then
`ZMod.modulusSwitch T` recovers `m : ZMod T` from `e + m.val * (Q / T) mod Q`. -/
theorem modulusSwitch_add_scale {Q T : ℕ} (hT : 0 < T) (hQ : 0 < Q) (hdiv : T ∣ Q)
    (m : ZMod T) (e : ℤ) (he : 2 * (T : ℤ) * |e| < Q) :
    ZMod.modulusSwitch T ((e : ZMod Q) + ((m.val * (Q / T) : ℕ) : ZMod Q)) = m := by
  have : NeZero T := ⟨hT.ne'⟩
  set Δ : ℕ := Q / T
  have hmulNat : T * Δ = Q := Nat.mul_div_cancel' hdiv
  have hcast :
      (e : ZMod Q) + ((m.val * Δ : ℕ) : ZMod Q) =
        ((e + (m.val : ℤ) * (Δ : ℤ) : ℤ) : ZMod Q) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  rw [hcast, ZMod.modulusSwitch_intCast hQ.ne']
  have hmul : (T : ℚ) * (Δ : ℚ) = (Q : ℚ) := by exact_mod_cast hmulNat
  have hQpos : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hQne : (Q : ℚ) ≠ 0 := hQpos.ne'
  have harg :
      (T : ℚ) / Q * ((e + (m.val : ℤ) * (Δ : ℤ) : ℤ) : ℚ) =
        (T : ℚ) * e / Q + ((m.val : ℤ) : ℚ) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
    nlinarith [hmul]
  rw [harg, round_add_intCast]
  have heQ : 2 * (T : ℚ) * |(e : ℚ)| < (Q : ℚ) := by exact_mod_cast he
  have hlo : -(1 / 2 : ℚ) < (T : ℚ) * (e : ℚ) / (Q : ℚ) := by
    rw [lt_div_iff₀ hQpos]
    have h1 : -(e : ℚ) ≤ |(e : ℚ)| := neg_le_abs _
    have hT0 : (0 : ℚ) ≤ T := by positivity
    nlinarith
  have hhi : (T : ℚ) * (e : ℚ) / (Q : ℚ) < 1 / 2 := by
    rw [div_lt_iff₀ hQpos]
    have h1 : (e : ℚ) ≤ |(e : ℚ)| := le_abs_self _
    have hT0 : (0 : ℚ) ≤ T := by positivity
    nlinarith
  have hround : round ((T : ℚ) * (e : ℚ) / (Q : ℚ)) = 0 := by
    rw [round_eq, Int.floor_eq_zero_iff]
    constructor <;> linarith
  rw [hround, zero_add]
  simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val m

/-- Adding two scaled plaintexts in `ZMod Q` agrees with scaling their sum in `ZMod T`. -/
theorem scale_add_zmod {Q T : ℕ} (hdiv : T ∣ Q) (m₁ m₂ : ZMod T) :
    (((m₁ + m₂).val * (Q / T) : ℕ) : ZMod Q) =
      ((m₁.val * (Q / T) : ℕ) : ZMod Q) + ((m₂.val * (Q / T) : ℕ) : ZMod Q) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [Nat.div_zero]
  have : NeZero T := ⟨hT.ne'⟩
  have hmod : (m₁ + m₂).val = (m₁.val + m₂.val) % T := ZMod.val_add m₁ m₂
  set Δ : ℕ := Q / T
  rw [← Nat.cast_add, ← Nat.add_mul, ZMod.natCast_eq_natCast_iff, hmod, ← Nat.mul_div_cancel' hdiv]
  change ((m₁.val + m₂.val) % T) * Δ % (T * Δ) = (m₁.val + m₂.val) * Δ % (T * Δ)
  rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, Nat.mod_mod]

/-- `scalePoly` preserves zero. -/
theorem scalePoly_zero (Q T N : ℕ) : scalePoly Q T N 0 = 0 := by
  ext i
  simp

/-- `scalePoly` preserves addition when `T ∣ Q`. -/
theorem scalePoly_add {Q T N : ℕ} (hdiv : T ∣ Q) (m₁ m₂ : Negacyclic (ZMod T) N) :
    scalePoly Q T N (m₁ + m₂) = scalePoly Q T N m₁ + scalePoly Q T N m₂ := by
  ext i
  simp only [scalePoly_coeffs, Negacyclic.coeffs_add, Pi.add_apply]
  exact scale_add_zmod hdiv (m₁.coeffs i) (m₂.coeffs i)

/-- `scalePoly` preserves subtraction when `T ∣ Q`. -/
theorem scalePoly_sub {Q T N : ℕ} (hdiv : T ∣ Q) (m₁ m₂ : Negacyclic (ZMod T) N) :
    scalePoly Q T N (m₁ - m₂) = scalePoly Q T N m₁ - scalePoly Q T N m₂ := by
  have h := scalePoly_add (N := N) hdiv (m₁ - m₂) m₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Scalar integer multiplication commutes with scaling from `ZMod T` to `ZMod Q` when `T ∣ Q`. -/
theorem scale_intMul_zmod {Q T : ℕ} (hdiv : T ∣ Q) (c : ℤ) (m : ZMod T) :
    ((((c : ZMod T) * m).val * (Q / T) : ℕ) : ZMod Q) =
      (c : ZMod Q) * ((m.val * (Q / T) : ℕ) : ZMod Q) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [Nat.div_zero]
  have : NeZero T := ⟨hT.ne'⟩
  set Δ : ℕ := Q / T
  have hmul : ((T : ℤ) * (Δ : ℤ)) = (Q : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hdiv
  have hdvdT : (T : ℤ) ∣ (((((c : ZMod T) * m).val : ℕ) : ℤ) - c * (m.val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨k, hk⟩ := hdvdT
  have hdvdQ : (Q : ℤ) ∣
      (((((c : ZMod T) * m).val * Δ : ℕ) : ℤ) - c * ((m.val * Δ : ℕ) : ℤ)) := by
    refine ⟨k, ?_⟩
    calc
      (((((c : ZMod T) * m).val * Δ : ℕ) : ℤ) - c * ((m.val * Δ : ℕ) : ℤ))
          = (((((c : ZMod T) * m).val : ℕ) : ℤ) - c * (m.val : ℤ)) * (Δ : ℤ) := by
              simp only [Nat.cast_mul]; ring
      _ = ((T : ℤ) * k) * (Δ : ℤ) := by rw [hk]
      _ = ((T : ℤ) * (Δ : ℤ)) * k := by ring
      _ = (Q : ℤ) * k := by rw [hmul]
  have hzero : (((((((c : ZMod T) * m).val * Δ : ℕ) : ℤ) -
      c * ((m.val * Δ : ℕ) : ℤ)) : ℤ) : ZMod Q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mpr hdvdQ
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at hzero
  exact sub_eq_zero.mp hzero

/-- Integer polynomial multiplication commutes with `scalePoly` when `T ∣ Q`. -/
theorem scalePoly_mul_left {Q T N : ℕ} (hdiv : T ∣ Q) (p : Negacyclic ℤ N)
    (m : Negacyclic (ZMod T) N) :
    scalePoly Q T N (negacyclicIntCast T N p * m) =
      negacyclicIntCast Q N p * scalePoly Q T N m := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hzero : ∀ q : Negacyclic (ZMod 0) N, scalePoly Q 0 N q = 0 := fun q => by
      ext i; simp [Nat.div_zero]
    rw [hzero, hzero, mul_zero]
  have : NeZero T := ⟨hT.ne'⟩
  have hcompQ : (negacyclicIntCast Q N p).coeffs = (Int.castRingHom (ZMod Q)) ∘ p.coeffs := by
    funext j; simp
  have hcompT : (negacyclicIntCast T N p).coeffs = (Int.castRingHom (ZMod T)) ∘ p.coeffs := by
    funext j; simp
  have hrotQ : ∀ i j : Fin N, rotMatrix (negacyclicIntCast Q N p).coeffs i j =
      ((rotMatrix p.coeffs i j : ℤ) : ZMod Q) := fun i j => by
    rw [hcompQ, ← map_rotMatrix (Int.castRingHom (ZMod Q)) p.coeffs]
    rfl
  have hrotT : ∀ i j : Fin N, rotMatrix (negacyclicIntCast T N p).coeffs i j =
      ((rotMatrix p.coeffs i j : ℤ) : ZMod T) := fun i j => by
    rw [hcompT, ← map_rotMatrix (Int.castRingHom (ZMod T)) p.coeffs]
    rfl
  ext i
  simp only [scalePoly_coeffs, Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct]
  have hsum : ∀ s : Finset (Fin N),
      (((∑ j ∈ s, rotMatrix (negacyclicIntCast T N p).coeffs i j * m.coeffs j).val * (Q / T) : ℕ) :
        ZMod Q) =
      ∑ j ∈ s, rotMatrix (negacyclicIntCast Q N p).coeffs i j *
        (((m.coeffs j).val * (Q / T) : ℕ) : ZMod Q) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, scale_add_zmod hdiv, ih, hrotT, hrotQ,
        scale_intMul_zmod hdiv]
  exact hsum Finset.univ

/-! ### Monomial arithmetic in `Negacyclic R N` -/

/-- `X^0 = 1` in `Negacyclic R N`. -/
theorem monomialX_zero {R : Type*} [Ring R] (N : ℕ) :
    monomialX R N 0 = 1 := by
  ext i
  simp [Nat.zero_mod, Nat.zero_div]

/-- `X^N = -1` in `Negacyclic R N` for `0 < N`. -/
theorem monomialX_N {R : Type*} [Ring R] {N : ℕ} (hN : 0 < N) :
    monomialX R N N = -1 := by
  ext i
  simp only [monomialX_coeffs, Negacyclic.coeffs_neg, Pi.neg_apply, Negacyclic.coeffs_one,
    Nat.mod_self, Nat.div_self hN, pow_one]
  split_ifs <;> simp

/-- `X^(j + N) = -X^j` in `Negacyclic R N` for `0 < N`. -/
theorem monomialX_add_N {R : Type*} [Ring R] {N : ℕ} (hN : 0 < N) (j : ℕ) :
    monomialX R N (j + N) = -monomialX R N j := by
  ext i
  simp only [monomialX_coeffs, Negacyclic.coeffs_neg, Pi.neg_apply, Nat.add_mod_right,
    Nat.add_div_right j hN, pow_succ]
  split_ifs <;> simp

/-- `X^(j + 2N) = X^j` in `Negacyclic R N` for `0 < N`. -/
theorem monomialX_add_two_N {R : Type*} [Ring R] {N : ℕ} (hN : 0 < N) (j : ℕ) :
    monomialX R N (j + 2 * N) = monomialX R N j := by
  rw [show j + 2 * N = j + N + N by omega, monomialX_add_N hN, monomialX_add_N hN, neg_neg]

/-- `monomialX` depends only on `j mod 2N`. -/
theorem monomialX_mod_two_N {R : Type*} [Ring R] {N : ℕ} (hN : 0 < N) (j : ℕ) :
    monomialX R N (j % (2 * N)) = monomialX R N j := by
  have hdiv := (Nat.mod_add_div j (2 * N)).symm
  conv_rhs => rw [hdiv]
  generalize j / (2 * N) = q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show j % (2 * N) + 2 * N * (q + 1) = (j % (2 * N) + 2 * N * q) + 2 * N by ring,
      monomialX_add_two_N hN, ih]

/-- Coefficient formula for multiplying a polynomial `p` by a monomial `X^j` with `j < N`. -/
theorem monomialX_mul_coeffs_of_lt {R : Type*} [Ring R] {N j : ℕ} (hj : j < N)
    (p : Negacyclic R N) (i : Fin N) :
    (monomialX R N j * p).coeffs i =
      if h : j ≤ i.val then p.coeffs ⟨i.val - j, by omega⟩
      else -p.coeffs ⟨N + i.val - j, by omega⟩ := by
  have hmod : j % N = j := Nat.mod_eq_of_lt hj
  have hdiv : j / N = 0 := Nat.div_eq_of_lt hj
  simp only [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct]
  split_ifs with h
  · let k₀ : Fin N := ⟨i.val - j, by omega⟩
    rw [Fintype.sum_eq_single k₀]
    · simp only [rotMatrix, Matrix.of_apply, monomialX_coeffs, hmod, hdiv, pow_zero]
      have hk : k₀.val ≤ i.val := by dsimp [k₀]; omega
      rw [dite_eq_left hk]
      have hsub : i.val - k₀.val = j := by dsimp [k₀]; omega
      simp [hsub, k₀]
    · intro k hk
      simp only [rotMatrix, Matrix.of_apply, monomialX_coeffs, hmod, hdiv, pow_zero]
      split_ifs with h1 h2 h3
      · exfalso; apply hk; ext; dsimp [k₀]; omega
      · simp
      · exfalso; apply hk; ext; dsimp [k₀]; omega
      · simp
  · let k₀ : Fin N := ⟨N + i.val - j, by omega⟩
    rw [Fintype.sum_eq_single k₀]
    · simp only [rotMatrix, Matrix.of_apply, monomialX_coeffs, hmod, hdiv, pow_zero]
      have hk : ¬k₀.val ≤ i.val := by dsimp [k₀]; omega
      rw [dite_eq_right hk]
      have hsub : N + i.val - k₀.val = j := by dsimp [k₀]; omega
      simp [hsub, k₀]
    · intro k hk
      simp only [rotMatrix, Matrix.of_apply, monomialX_coeffs, hmod, hdiv, pow_zero]
      split_ifs with h1 h2 h3
      · exfalso; omega
      · simp
      · exfalso; apply hk; ext; dsimp [k₀]; omega
      · simp

/-- Law of exponents `X^(j₁ + j₂) = X^j₁ * X^j₂` in `Negacyclic R N`. -/
theorem monomialX_add {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N) (j₁ j₂ : ℕ) :
    monomialX R N (j₁ + j₂) = monomialX R N j₁ * monomialX R N j₂ := by
  have hreduce : ∀ r < N, ∀ m, monomialX R N (r + m) = monomialX R N r * monomialX R N m := by
    intro r hr m
    have hm := Nat.mod_add_div m N
    have hmlt : m % N < N := Nat.mod_lt m hN
    ext i
    rw [monomialX_mul_coeffs_of_lt hr]
    simp only [monomialX_coeffs]
    by_cases hri : r ≤ i.val
    · rw [dite_eq_left hri]
      by_cases hmatch : i.val - r = m % N
      · have hEq : r + m = i.val + N * (m / N) := by omega
        have hmod : (r + m) % N = i.val := by
          rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
        have hdiv : (r + m) / N = m / N := by
          rw [hEq, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt i.isLt, zero_add]
        simp [hmatch, hmod, hdiv]
      · have hne : (i : ℕ) ≠ (r + m) % N := by
          intro heq
          apply hmatch
          have h1 : (r + m % N) % N = i.val := by rw [Nat.add_mod_mod, ← heq]
          by_cases hsum : r + m % N < N
          · rw [Nat.mod_eq_of_lt hsum] at h1; omega
          · rw [show r + m % N = (r + m % N - N) + N by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at h1
            omega
        simp [hmatch, hne]
    · rw [dite_eq_right hri]
      by_cases hmatch : N + i.val - r = m % N
      · have hEq : r + m = i.val + N * (m / N + 1) := by
          rw [mul_add, mul_one]; omega
        have hmod : (r + m) % N = i.val := by
          rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
        have hdiv : (r + m) / N = m / N + 1 := by
          rw [hEq, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt i.isLt, zero_add]
        simp [hmatch, hmod, hdiv, pow_succ]
      · have hne : (i : ℕ) ≠ (r + m) % N := by
          intro heq
          apply hmatch
          have h1 : (r + m % N) % N = i.val := by rw [Nat.add_mod_mod, ← heq]
          by_cases hsum : r + m % N < N
          · rw [Nat.mod_eq_of_lt hsum] at h1; omega
          · rw [show r + m % N = (r + m % N - N) + N by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at h1
            omega
        simp [hmatch, hne]
  have hj1 := (Nat.mod_add_div j₁ N).symm
  conv_lhs => rw [hj1]
  conv_rhs => rw [hj1]
  generalize j₁ / N = q
  induction q with
  | zero =>
    simp only [mul_zero, add_zero]
    exact hreduce (j₁ % N) (Nat.mod_lt j₁ hN) j₂
  | succ q ih =>
    rw [show j₁ % N + N * (q + 1) + j₂ = (j₁ % N + N * q + j₂) + N by ring,
      monomialX_add_N hN, ih,
      show j₁ % N + N * (q + 1) = (j₁ % N + N * q) + N by ring,
      monomialX_add_N hN, neg_mul]

/-- `monomialX R N j = (monomialX R N 1) ^ j` for `0 < N`. -/
theorem monomialX_eq_pow {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N) (j : ℕ) :
    monomialX R N j = (monomialX R N 1) ^ j := by
  induction j with
  | zero => rw [pow_zero, monomialX_zero]
  | succ j ih => rw [pow_succ, ← ih, ← monomialX_add hN]

/-- `X^j * X^(-j) = 1` in `Negacyclic R N` for `0 < N`. -/
theorem monomialX_mul_monomialXInv {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N) (j : ℕ) :
    monomialX R N j * monomialXInv R N j = 1 := by
  rw [monomialXInv_eq, ← monomialX_add hN, ← monomialX_mod_two_N hN]
  have hlt : j % (2 * N) < 2 * N := Nat.mod_lt j (by omega)
  have hdiv := Nat.div_add_mod j (2 * N)
  have hEq : j + (2 * N - j % (2 * N)) = 2 * N * (j / (2 * N) + 1) := by
    rw [mul_add, mul_one]; omega
  rw [hEq, Nat.mul_mod_right, monomialX_zero]

/-- `X^(-j) * X^j = 1` in `Negacyclic R N` for `0 < N`. -/
theorem monomialXInv_mul_monomialX {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N) (j : ℕ) :
    monomialXInv R N j * monomialX R N j = 1 := by
  rw [mul_comm, monomialX_mul_monomialXInv hN]

/-- Law of exponents for inverse monomials: `X^(-(j₁ + j₂)) = X^(-j₁) * X^(-j₂)`. -/
theorem monomialXInv_add {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N) (j₁ j₂ : ℕ) :
    monomialXInv R N (j₁ + j₂) = monomialXInv R N j₁ * monomialXInv R N j₂ := by
  have h := congrArg (monomialXInv R N (j₁ + j₂) * ·)
    (show monomialX R N (j₁ + j₂) * (monomialXInv R N j₁ * monomialXInv R N j₂) = 1 by
      rw [monomialX_add hN]
      calc monomialX R N j₁ * monomialX R N j₂ *
            (monomialXInv R N j₁ * monomialXInv R N j₂)
          = (monomialX R N j₁ * monomialXInv R N j₁) *
            (monomialX R N j₂ * monomialXInv R N j₂) := by ring
        _ = 1 * 1 := by rw [monomialX_mul_monomialXInv hN, monomialX_mul_monomialXInv hN]
        _ = 1 := one_mul 1)
  simpa only [mul_one, ← mul_assoc, monomialXInv_mul_monomialX hN, one_mul] using h.symm

/-- `X^(-0) = 1` in `Negacyclic R N` for `0 < N`. -/
theorem monomialXInv_zero {R : Type*} [Ring R] {N : ℕ} (hN : 0 < N) :
    monomialXInv R N 0 = 1 := by
  rw [monomialXInv_eq, Nat.zero_mod, Nat.sub_zero, ← monomialX_mod_two_N hN, Nat.mod_self,
    monomialX_zero]

/-- Rotating a polynomial `p` by `X^(-j)` (`j < N`) places coefficient `p[j]` at index `0`. -/
theorem monomialXInv_mul_coeff_zero {R : Type*} [CommRing R] {N j : ℕ} (hj : j < N)
    (p : Negacyclic R N) :
    (monomialXInv R N j * p).coeffs ⟨0, by omega⟩ = p.coeffs ⟨j, hj⟩ := by
  have hN : 0 < N := by omega
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [monomialXInv_zero hN, one_mul]
  · have hlt2N : j < 2 * N := by omega
    have hinv : monomialXInv R N j = -monomialX R N (N - j) := by
      rw [monomialXInv_eq, Nat.mod_eq_of_lt hlt2N,
        show 2 * N - j = (N - j) + N by omega, monomialX_add_N hN]
    rw [hinv, neg_mul, Negacyclic.coeffs_neg, Pi.neg_apply,
      monomialX_mul_coeffs_of_lt (show N - j < N by omega)]
    have hnot : ¬(N - j ≤ 0) := by omega
    rw [dite_eq_right hnot, neg_neg]
    congr 1
    ext
    dsimp
    omega

/-- Multiplying by `X^j` preserves the infinity-norm noise bound `|e|_∞ ≤ B`. -/
theorem polyNoiseBound_monomialX_mul {N : ℕ} (hN : 0 < N) (j : ℕ) {e : Negacyclic ℤ N} {B : ℕ}
    (he : PolyNoiseBound e B) :
    PolyNoiseBound (monomialX ℤ N j * e) B := by
  have hlt : ∀ r < N, PolyNoiseBound (monomialX ℤ N r * e) B := by
    intro r hr
    rw [polyNoiseBound_iff]
    intro i
    rw [monomialX_mul_coeffs_of_lt hr]
    split_ifs
    · exact (polyNoiseBound_iff.mp he) _
    · rw [abs_neg]; exact (polyNoiseBound_iff.mp he) _
  have hj := (Nat.mod_add_div j N).symm
  rw [hj]
  generalize j / N = q
  induction q with
  | zero =>
    simp only [mul_zero, add_zero]
    exact hlt (j % N) (Nat.mod_lt j hN)
  | succ q ih =>
    rw [show j % N + N * (q + 1) = (j % N + N * q) + N by ring, monomialX_add_N hN, neg_mul]
    exact polyNoiseBound_neg ih

/-- Multiplying by `X^(-j)` preserves the infinity-norm noise bound `|e|_∞ ≤ B`. -/
theorem polyNoiseBound_monomialXInv_mul {N : ℕ} (hN : 0 < N) (j : ℕ) {e : Negacyclic ℤ N} {B : ℕ}
    (he : PolyNoiseBound e B) :
    PolyNoiseBound (monomialXInv ℤ N j * e) B := by
  rw [monomialXInv_eq]
  exact polyNoiseBound_monomialX_mul hN _ he

/-! ### LWE decryption, homomorphism, and homomorphic NAND (Section 2.2.1 & 2.3) -/

/-- LWE decryption correctness (`eq:LWE`, `main.tex:120-124`): any ciphertext satisfying `IsLWEEnc`
with `|e| < q / (2t)` decrypts to `m`. -/
theorem lweDecrypt_eq_of_isLWEEnc {q t n : ℕ} (ht : 0 < t) (hq : 0 < q) (hdiv : t ∣ q)
    {s : Fin n → ZMod q} {m : ZMod t} {e : ℤ} {ct : LWECiphertext q n}
    (hct : IsLWEEnc q t n s m e ct) (he : 2 * (t : ℤ) * |e| < q) :
    lweDecrypt t s ct = m := by
  rw [lweDecrypt_eq, (isLWEEnc_iff ..).mp hct]
  exact modulusSwitch_add_scale ht hq hdiv m e he

/-- Fresh LWE encryption decrypts correctly when `|e| < q / (2t)` (`eq:LWE`). -/
theorem lweDecrypt_lweEncrypt {q t n : ℕ} (ht : 0 < t) (hq : 0 < q) (hdiv : t ∣ q)
    (s a : Fin n → ZMod q) (e : ℤ) (m : ZMod t) (he : 2 * (t : ℤ) * |e| < q) :
    lweDecrypt t s (lweEncrypt q t n s a e m) = m :=
  lweDecrypt_eq_of_isLWEEnc ht hq hdiv (isLWEEnc_lweEncrypt q t n s a e m) he

/-- Additive homomorphism of LWE (`main.tex:175`): `LWE(m₁) + LWE(m₂) = LWE(m₁ + m₂)` with
additive error `e₁ + e₂`. -/
theorem isLWEEnc_add {q t n : ℕ} (hdiv : t ∣ q) {s : Fin n → ZMod q}
    {m₁ m₂ : ZMod t} {e₁ e₂ : ℤ} {ct₁ ct₂ : LWECiphertext q n}
    (h₁ : IsLWEEnc q t n s m₁ e₁ ct₁) (h₂ : IsLWEEnc q t n s m₂ e₂ ct₂) :
    IsLWEEnc q t n s (m₁ + m₂) (e₁ + e₂) (ct₁ + ct₂) := by
  rw [isLWEEnc_iff, lwePhase_add, (isLWEEnc_iff ..).mp h₁, (isLWEEnc_iff ..).mp h₂,
    scale_add_zmod hdiv]
  push_cast
  ring

/-- Homomorphic NAND MSB encoding (`main.tex:175`): for `m₁, m₂ ∈ {0, 1}`, the MSB (high bit) of
`s = (m₁ + m₂ + 2) mod 4` equals `!(m₁ && m₂)`, with `s ∈ {2, 3}` when `NAND = 1` and `s = 0`
when `NAND = 0`. -/
theorem nand_msb_encoding (m₁ m₂ : Bool) :
    ((m₁.toNat + m₂.toNat + 2) % 4) / 2 = (!(m₁ && m₂)).toNat := by
  cases m₁ <;> cases m₂ <;> decide

/-- Formalization Note (`main.tex:175`): counterexample to the inverted mapping written in
Section 2.3 ("If the sum is `2` or `3`, then `NAND(m₁, m₂) = 0`. Otherwise, if the sum is `0`,
then `NAND(m₁, m₂) = 1`"). At `(m₁, m₂) = (false, false)`, the sum mod `4` is `2` while
`NAND(0, 0) = 1 ≠ 0`, and at `(true, true)`, the sum mod `4` is `0` while `NAND(1, 1) = 0 ≠ 1`. -/
theorem nand_literal_text_counterexample :
    ¬(∀ m₁ m₂ : Bool,
      let s := (m₁.toNat + m₂.toNat + 2) % 4
      ((s = 2 ∨ s = 3) → (!(m₁ && m₂)).toNat = 0) ∧
      (s = 0 → (!(m₁ && m₂)).toNat = 1)) := by
  intro h
  have h00 := (h false false).1 (Or.inl rfl)
  exact absurd h00 (by decide)

/-! ### RLWE decryption, polynomial-quotient equivalence, and RLWE-to-LWE (Sec. 2.2.2 & App. A) -/

/-- Canonical `ZMod Q`-algebra isomorphism identifying the RLWE ciphertext ring
`Negacyclic (ZMod Q) N` with Mathlib's quotient `AdjoinRoot (X^N + 1)` (`main.tex:112`). -/
noncomputable def rlweRingEquiv {Q N : ℕ} [Nontrivial (ZMod Q)] (hN : N ≠ 0) :
    Negacyclic (ZMod Q) N ≃ₐ[ZMod Q] AdjoinRoot ((Polynomial.X : Polynomial (ZMod Q)) ^ N + 1) :=
  Cslib.Crypto.negacyclicEquiv hN

/-- RLWE decryption correctness (`eq:RLWE`, `main.tex:130-134`): any RLWE ciphertext satisfying
`IsRLWEEnc` with `|e|_∞ < Q / (2T)` decrypts coefficientwise to `m`. -/
theorem rlweDecrypt_eq_of_isRLWEEnc {Q T N : ℕ} (hT : 0 < T) (hQ : 0 < Q) (hdiv : T ∣ Q)
    {z : Negacyclic (ZMod Q) N} {m : Negacyclic (ZMod T) N} {e : Negacyclic ℤ N}
    {ct : RLWECiphertext Q N} (hct : IsRLWEEnc Q T N z m e ct)
    (he : ∀ i : Fin N, 2 * (T : ℤ) * |e.coeffs i| < Q) :
    rlweDecrypt T z ct = m := by
  ext i
  rw [rlweDecrypt_coeffs, (isRLWEEnc_iff ..).mp hct]
  simp only [Negacyclic.coeffs_add, Pi.add_apply, negacyclicIntCast_coeffs, scalePoly_coeffs]
  exact modulusSwitch_add_scale hT hQ hdiv (m.coeffs i) (e.coeffs i) (he i)

/-- Fresh RLWE encryption decrypts correctly when `|e|_∞ < Q / (2T)` (`eq:RLWE`). -/
theorem rlweDecrypt_rlweEncrypt {Q T N : ℕ} (hT : 0 < T) (hQ : 0 < Q) (hdiv : T ∣ Q)
    (z a : Negacyclic (ZMod Q) N) (e : Negacyclic ℤ N) (m : Negacyclic (ZMod T) N)
    (he : ∀ i : Fin N, 2 * (T : ℤ) * |e.coeffs i| < Q) :
    rlweDecrypt T z (rlweEncrypt Q T N z a e m) = m :=
  rlweDecrypt_eq_of_isRLWEEnc hT hQ hdiv (isRLWEEnc_rlweEncrypt Q T N z a e m) he

/-- RLWE-to-LWE phase identity at arbitrary coefficient index `k : Fin N` (`eq:RLWE2LWE`). -/
theorem lwePhase_rlweToLWEAt {Q N : ℕ} (k : Fin N) (z : Negacyclic (ZMod Q) N)
    (ct : RLWECiphertext Q N) :
    lwePhase z.coeffs (rlweToLWEAt k ct) = (rlwePhase z ct).coeffs k := by
  have ha : (rlweToLWEAt k ct).a = fun i => rotMatrix ct.a.coeffs k i :=
    funext (rlweToLWEAt_a k ct)
  rw [lwePhase_eq, rlwePhase_eq, ha]
  simp only [rlweToLWEAt_b, Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_mul,
    negacyclicMul, Matrix.mulVec]

/-- Explicit coefficient formula of `rlweToLWE` mask vector (`eq:RLWE2LWE`, `main.tex:585`):
`a_LWE[0] = a[0]` and `a_LWE[i] = -a[N - i]` for `1 ≤ i < N`. -/
theorem rlweToLWE_a_eq {Q N : ℕ} (hN : 0 < N) (ct : RLWECiphertext Q N) (i : Fin N) :
    (rlweToLWE hN ct).a i =
      if h : (i : ℕ) = 0 then ct.a.coeffs ⟨0, hN⟩
      else -ct.a.coeffs ⟨N - i.val, by omega⟩ := by
  rw [rlweToLWE_eq, rlweToLWEAt_a, rotMatrix, Matrix.of_apply]
  by_cases hi : i.val = 0
  · have hle : i.val ≤ (⟨0, hN⟩ : Fin N).val := by dsimp; omega
    rw [dite_eq_left hle, dite_eq_left hi]
    congr 1; ext; dsimp; omega
  · have hgt : ¬i.val ≤ (⟨0, hN⟩ : Fin N).val := by dsimp; omega
    rw [dite_eq_right hgt, dite_eq_right hi]
    congr 2

/-- RLWE-to-LWE sample extraction preserves scaled encryption with zero added noise
(`eq:RLWE2LWE`, `main.tex:578-586`). -/
theorem isLWEEnc_rlweToLWEAt {Q T N : ℕ} (k : Fin N) {z : Negacyclic (ZMod Q) N}
    {m : Negacyclic (ZMod T) N} {e : Negacyclic ℤ N} {ct : RLWECiphertext Q N}
    (hct : IsRLWEEnc Q T N z m e ct) :
    IsLWEEnc Q T N z.coeffs (m.coeffs k) (e.coeffs k) (rlweToLWEAt k ct) := by
  rw [isLWEEnc_iff, lwePhase_rlweToLWEAt, (isRLWEEnc_iff ..).mp hct]
  simp

/-- Constant-term RLWE-to-LWE extraction decrypts directly to `m[0]` when `|e[0]| < Q / (2T)`. -/
theorem lweDecrypt_rlweToLWE {Q T N : ℕ} (hN : 0 < N) (hT : 0 < T) (hQ : 0 < Q) (hdiv : T ∣ Q)
    {z : Negacyclic (ZMod Q) N} {m : Negacyclic (ZMod T) N} {e : Negacyclic ℤ N}
    {ct : RLWECiphertext Q N} (hct : IsRLWEEnc Q T N z m e ct)
    (he : 2 * (T : ℤ) * |e.coeffs ⟨0, hN⟩| < Q) :
    lweDecrypt T z.coeffs (rlweToLWE hN ct) = m.coeffs ⟨0, hN⟩ := by
  rw [rlweToLWE_eq]
  exact lweDecrypt_eq_of_isLWEEnc hT hQ hdiv (isLWEEnc_rlweToLWEAt ⟨0, hN⟩ hct) he

/-! ### Base-`B` gadget decomposition correctness -/

private theorem nat_base_decomp_sum (B dc x : ℕ) (hB : 0 < B) :
    ∑ i ∈ Finset.range dc, ((x / B ^ i) % B) * B ^ i = x % B ^ dc := by
  induction dc generalizing x with
  | zero => simp [Nat.mod_one]
  | succ dc ih =>
    rw [Finset.sum_range_succ', pow_zero, Nat.div_one, mul_one]
    have hshift :
        ∑ i ∈ Finset.range dc, ((x / B ^ (i + 1)) % B) * B ^ (i + 1) =
          (∑ i ∈ Finset.range dc, (((x / B) / B ^ i) % B) * B ^ i) * B := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', Nat.div_div_eq_div_mul, mul_comm B (B ^ i), mul_assoc]
    rw [hshift, ih (x / B)]
    have h1 := Nat.div_add_mod x B
    have h2 := Nat.div_add_mod (x / B) (B ^ dc)
    have hlt1 : x % B < B := Nat.mod_lt x hB
    have hlt2 : (x / B) % B ^ dc < B ^ dc := Nat.mod_lt _ (Nat.pow_pos hB)
    have hlt3 : x % B + B * ((x / B) % B ^ dc) < B * B ^ dc := by
      have hstep : (x / B) % B ^ dc + 1 ≤ B ^ dc := hlt2
      calc x % B + B * ((x / B) % B ^ dc)
          < B + B * ((x / B) % B ^ dc) := Nat.add_lt_add_right hlt1 _
        _ = B * ((x / B) % B ^ dc + 1) := by ring
        _ ≤ B * B ^ dc := Nat.mul_le_mul_left B hstep
    have hdecomp : x = (x % B + B * ((x / B) % B ^ dc)) + (B * B ^ dc) * (x / B / B ^ dc) := by
      calc x = B * (x / B) + x % B := h1.symm
        _ = B * (B ^ dc * (x / B / B ^ dc) + (x / B) % B ^ dc) + x % B := by rw [h2]
        _ = (x % B + B * ((x / B) % B ^ dc)) + (B * B ^ dc) * (x / B / B ^ dc) := by ring
    have hmod : x % (B * B ^ dc) = x % B + B * ((x / B) % B ^ dc) := by
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt3]
    rw [pow_succ', hmod]
    ring

/-- Canonical `gadgetDecomp` is a valid base-`B` decomposition whenever `0 < B`, `0 < Q`, and
`Q ≤ B ^ dc`. -/
theorem gadgetDecomp_isGadgetDecomp {Q N B dc : ℕ} (hB : 0 < B) (hQ : 0 < Q)
    (hQle : Q ≤ B ^ dc) (p : Negacyclic (ZMod Q) N) :
    IsGadgetDecomp Q N B dc p (gadgetDecomp Q N B dc p) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  rw [isGadgetDecomp_iff]
  ext j
  rw [Negacyclic.coeffs_sum, Finset.sum_apply]
  have hterm : ∀ i : Fin dc,
      (constPoly N ((B ^ i.val : ℕ) : ZMod Q) *
        negacyclicIntCast Q N (gadgetDecomp Q N B dc p i)).coeffs j =
      ((((p.coeffs j).val / B ^ i.val) % B) * B ^ i.val : ℕ) := by
    intro i
    rw [constPoly_mul_eq_smul, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
      negacyclicIntCast_coeffs, gadgetDecomp_coeffs, Int.cast_natCast, Nat.cast_mul, mul_comm]
  simp_rw [hterm]
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => (((p.coeffs j).val / B ^ i) % B) * B ^ i),
    nat_base_decomp_sum B dc (p.coeffs j).val hB,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt (p.coeffs j)) hQle), ZMod.natCast_zmod_val]

/-- Every digit polynomial of `gadgetDecomp` satisfies `|d[i]|_∞ ≤ B - 1`. -/
theorem gadgetDecomp_polyNoiseBound {Q N B dc : ℕ} (hB : 0 < B) (p : Negacyclic (ZMod Q) N)
    (i : Fin dc) :
    PolyNoiseBound (gadgetDecomp Q N B dc p i) (B - 1) := by
  rw [polyNoiseBound_iff]
  intro j
  rw [gadgetDecomp_coeffs, Nat.abs_cast]
  have hlt : ((p.coeffs j).val / B ^ i.val) % B < B := Nat.mod_lt _ hB
  omega

/-! ### External product `RLWE ⊗ RGSW` (Section 2.2.4, `eq:RLWEtimesRGSW`) -/

/-- Exact phase identity for `RLWE ⊗ RGSW` with arbitrary valid base-`B` decompositions `a', b'`
(`eq:RLWEtimesRGSW`, `main.tex:160-161`). -/
theorem rlwePhase_rlweMulRGSWWithDecomp {Q N B dc : ℕ}
    {z m₂ : Negacyclic (ZMod Q) N} {e₀ e₁ : Fin dc → Negacyclic ℤ N}
    {ct : RLWECiphertext Q N} {C : RGSWCiphertext Q N dc}
    {a' b' : Fin dc → Negacyclic ℤ N}
    (ha' : IsGadgetDecomp Q N B dc ct.a a') (hb' : IsGadgetDecomp Q N B dc ct.b b')
    (hC : IsRGSWEnc Q N B dc z m₂ e₀ e₁ C) :
    rlwePhase z (rlweMulRGSWWithDecomp a' b' C) =
      rlwePhase z ct * m₂ +
        negacyclicIntCast Q N (∑ i : Fin dc, (a' i * e₀ i + b' i * e₁ i)) := by
  obtain ⟨hcol0, hcol1⟩ := (isRGSWEnc_iff ..).mp hC
  have h0 : ∀ i : Fin dc, rlwePhase z (C.col0 i) =
      negacyclicIntCast Q N (e₀ i) + constPoly N ((B ^ i.val : ℕ) : ZMod Q) * (-(z * m₂)) :=
    fun i => (isRLWEEncRaw_iff ..).mp ((isRLWEPrimeEnc_iff ..).mp hcol0 i)
  have h1 : ∀ i : Fin dc, rlwePhase z (C.col1 i) =
      negacyclicIntCast Q N (e₁ i) + constPoly N ((B ^ i.val : ℕ) : ZMod Q) * m₂ :=
    fun i => (isRLWEEncRaw_iff ..).mp ((isRLWEPrimeEnc_iff ..).mp hcol1 i)
  rw [rlweMulRGSWWithDecomp_eq, rlwePhase_add, rlwePhase_sum, rlwePhase_sum]
  simp_rw [rlwePhase_smul, h0, h1, mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsumA :
      ∑ i : Fin dc, negacyclicIntCast Q N (a' i) *
        (constPoly N ((B ^ i.val : ℕ) : ZMod Q) * -(z * m₂)) =
      -(ct.a * z * m₂) := by
    calc ∑ i : Fin dc, negacyclicIntCast Q N (a' i) *
          (constPoly N ((B ^ i.val : ℕ) : ZMod Q) * -(z * m₂))
        = (∑ i : Fin dc, constPoly N ((B ^ i.val : ℕ) : ZMod Q) *
            negacyclicIntCast Q N (a' i)) * -(z * m₂) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ct.a * -(z * m₂) := by rw [(isGadgetDecomp_iff ..).mp ha']
      _ = -(ct.a * z * m₂) := by ring
  have hsumB :
      ∑ i : Fin dc, negacyclicIntCast Q N (b' i) *
        (constPoly N ((B ^ i.val : ℕ) : ZMod Q) * m₂) =
      ct.b * m₂ := by
    calc ∑ i : Fin dc, negacyclicIntCast Q N (b' i) *
          (constPoly N ((B ^ i.val : ℕ) : ZMod Q) * m₂)
        = (∑ i : Fin dc, constPoly N ((B ^ i.val : ℕ) : ZMod Q) *
            negacyclicIntCast Q N (b' i)) * m₂ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ct.b * m₂ := by rw [(isGadgetDecomp_iff ..).mp hb']
  rw [hsumA, hsumB, map_sum]
  simp only [map_add, map_mul, Finset.sum_add_distrib, rlwePhase_eq]
  ring

/-- `RLWE ⊗ RGSW` on unscaled RLWE encryptions (`IsRLWEEncRaw`) with integer plaintext `m₂ : R`:
produces an encryption of `m₁ · m₂` with explicit total noise `e₁ · m₂ + ∑ (a' e₀ + b' e₁)`. -/
theorem rlweMulRGSWWithDecomp_encRaw {Q N B dc : ℕ}
    {z m₁ : Negacyclic (ZMod Q) N} {m₂ e₁ : Negacyclic ℤ N}
    {eC₀ eC₁ : Fin dc → Negacyclic ℤ N} {ct : RLWECiphertext Q N} {C : RGSWCiphertext Q N dc}
    {a' b' : Fin dc → Negacyclic ℤ N}
    (hct : IsRLWEEncRaw Q N z m₁ e₁ ct)
    (ha' : IsGadgetDecomp Q N B dc ct.a a') (hb' : IsGadgetDecomp Q N B dc ct.b b')
    (hC : IsRGSWEnc Q N B dc z (negacyclicIntCast Q N m₂) eC₀ eC₁ C) :
    IsRLWEEncRaw Q N z (m₁ * negacyclicIntCast Q N m₂)
      (e₁ * m₂ + ∑ i : Fin dc, (a' i * eC₀ i + b' i * eC₁ i))
      (rlweMulRGSWWithDecomp a' b' C) := by
  rw [isRLWEEncRaw_iff, rlwePhase_rlweMulRGSWWithDecomp ha' hb' hC, (isRLWEEncRaw_iff ..).mp hct]
  simp only [map_add, map_mul]
  ring

/-- `RLWE ⊗ RGSW` on scaled RLWE encryptions (`IsRLWEEnc`) when `T ∣ Q` and `m₂ ∈ R` is an integer
polynomial: produces an encryption of `m₂ · m₁` in `R_T` with explicit noise
`e₁ · m₂ + ∑ (a' eC₀ + b' eC₁)` (`eq:RLWEtimesRGSW`). -/
theorem rlweMulRGSWWithDecomp_enc {Q T N B dc : ℕ} (hdiv : T ∣ Q)
    {z : Negacyclic (ZMod Q) N} {m₁ : Negacyclic (ZMod T) N} {m₂ e₁ : Negacyclic ℤ N}
    {eC₀ eC₁ : Fin dc → Negacyclic ℤ N} {ct : RLWECiphertext Q N} {C : RGSWCiphertext Q N dc}
    {a' b' : Fin dc → Negacyclic ℤ N}
    (hct : IsRLWEEnc Q T N z m₁ e₁ ct)
    (ha' : IsGadgetDecomp Q N B dc ct.a a') (hb' : IsGadgetDecomp Q N B dc ct.b b')
    (hC : IsRGSWEnc Q N B dc z (negacyclicIntCast Q N m₂) eC₀ eC₁ C) :
    IsRLWEEnc Q T N z (negacyclicIntCast T N m₂ * m₁)
      (e₁ * m₂ + ∑ i : Fin dc, (a' i * eC₀ i + b' i * eC₁ i))
      (rlweMulRGSWWithDecomp a' b' C) := by
  rw [isRLWEEnc_iff, rlwePhase_rlweMulRGSWWithDecomp ha' hb' hC, (isRLWEEnc_iff ..).mp hct,
    scalePoly_mul_left hdiv]
  simp only [map_add, map_mul]
  ring

/-- Canonical `rlweMulRGSW` satisfies `IsRLWEEnc` whenever `0 < B`, `0 < Q`, `Q ≤ B ^ dc`,
and `T ∣ Q`. -/
theorem rlweMulRGSW_enc {Q T N B dc : ℕ} (hB : 0 < B) (hQ : 0 < Q) (hQle : Q ≤ B ^ dc)
    (hdiv : T ∣ Q) {z : Negacyclic (ZMod Q) N} {m₁ : Negacyclic (ZMod T) N}
    {m₂ e₁ : Negacyclic ℤ N} {eC₀ eC₁ : Fin dc → Negacyclic ℤ N}
    {ct : RLWECiphertext Q N} {C : RGSWCiphertext Q N dc}
    (hct : IsRLWEEnc Q T N z m₁ e₁ ct)
    (hC : IsRGSWEnc Q N B dc z (negacyclicIntCast Q N m₂) eC₀ eC₁ C) :
    IsRLWEEnc Q T N z (negacyclicIntCast T N m₂ * m₁)
      (e₁ * m₂ + ∑ i : Fin dc,
        (gadgetDecomp Q N B dc ct.a i * eC₀ i + gadgetDecomp Q N B dc ct.b i * eC₁ i))
      (rlweMulRGSW B ct C) := by
  rw [rlweMulRGSW_eq]
  exact rlweMulRGSWWithDecomp_enc hdiv hct
    (gadgetDecomp_isGadgetDecomp hB hQ hQle ct.a)
    (gadgetDecomp_isGadgetDecomp hB hQ hQle ct.b) hC

/-- Additive gadget noise bound for `rlweMulRGSW`: if every RGSW component error has
`|e|_∞ ≤ E_C`, then the gadget noise sum has `|·|_∞ ≤ 2 * dc * N * (B - 1) * E_C`. -/
theorem polyNoiseBound_rgsw_gadget_sum {Q N B dc E_C : ℕ} (hB : 0 < B)
    (ct : RLWECiphertext Q N) {eC₀ eC₁ : Fin dc → Negacyclic ℤ N}
    (h₀ : ∀ i, PolyNoiseBound (eC₀ i) E_C) (h₁ : ∀ i, PolyNoiseBound (eC₁ i) E_C) :
    PolyNoiseBound
      (∑ i : Fin dc,
        (gadgetDecomp Q N B dc ct.a i * eC₀ i + gadgetDecomp Q N B dc ct.b i * eC₁ i))
      (2 * dc * N * (B - 1) * E_C) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin dc)),
      PolyNoiseBound (gadgetDecomp Q N B dc ct.a i * eC₀ i +
        gadgetDecomp Q N B dc ct.b i * eC₁ i)
        (N * (B - 1) * E_C + N * (B - 1) * E_C) := fun i _ =>
    polyNoiseBound_add
      (polyNoiseBound_mul (gadgetDecomp_polyNoiseBound hB ct.a i) (h₀ i))
      (polyNoiseBound_mul (gadgetDecomp_polyNoiseBound hB ct.b i) (h₁ i))
  have hsum := polyNoiseBound_sum Finset.univ _ _ hterm
  have hbound : ∑ _i : Fin dc, (N * (B - 1) * E_C + N * (B - 1) * E_C) =
      2 * dc * N * (B - 1) * E_C := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rwa [hbound] at hsum

/-- Formalization Note (`main.tex:156`): counterexample showing that an unweighted decomposition
`∑ i, a'[i] = a` and `∑ i, b'[i] = b` (omitting `B_G^i`) violates the `RLWE ⊗ RGSW` phase
identity `eq:RLWEtimesRGSW` even with zero noise (`Q = 16, N = 2, B_G = 2, dc = 2`). -/
theorem unweighted_rgsw_decomp_counterexample :
    ∃ (z m₂ : Negacyclic (ZMod 16) 2) (ct : RLWECiphertext 16 2) (C : RGSWCiphertext 16 2 2)
      (a' b' : Fin 2 → Negacyclic ℤ 2),
      IsRGSWEnc 16 2 2 2 z m₂ (fun _ => 0) (fun _ => 0) C ∧
      (∑ i : Fin 2, negacyclicIntCast 16 2 (a' i) = ct.a) ∧
      (∑ i : Fin 2, negacyclicIntCast 16 2 (b' i) = ct.b) ∧
      rlwePhase z (rlweMulRGSWWithDecomp a' b' C) ≠ rlwePhase z ct * m₂ := by
  let z : Negacyclic (ZMod 16) 2 := 0
  let m₂ : Negacyclic (ZMod 16) 2 := 1
  let ct : RLWECiphertext 16 2 := rlweTrivial 1
  let C : RGSWCiphertext 16 2 2 :=
    ⟨fun i => rlweTrivial (constPoly 2 ((2 ^ i.val : ℕ) : ZMod 16) * -(z * m₂)),
     fun i => rlweTrivial (constPoly 2 ((2 ^ i.val : ℕ) : ZMod 16) * m₂)⟩
  let a' : Fin 2 → Negacyclic ℤ 2 := fun _ => 0
  let b' : Fin 2 → Negacyclic ℤ 2 := fun i => if i.val = 0 then 0 else 1
  refine ⟨z, m₂, ct, C, a', b', ?_, ?_, ?_, ?_⟩
  · rw [isRGSWEnc_iff]
    constructor <;> rw [isRLWEPrimeEnc_iff] <;> intro i <;> rw [isRLWEEncRaw_iff] <;> simp [C]
  · simp [a', ct]
  · simp [b', ct, Fin.sum_univ_two]
  · intro heq
    have hcoeff := congrArg (fun p : Negacyclic (ZMod 16) 2 => p.coeffs ⟨0, by decide⟩) heq
    rw [rlweMulRGSWWithDecomp_eq, rlwePhase_add, rlwePhase_sum, rlwePhase_sum] at hcoeff
    simp only [rlwePhase_smul, Fin.sum_univ_two, a', b', ct, C, z, m₂, rlwePhase_rlweTrivial,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_zero, zero_mul, neg_zero, add_zero,
      zero_add, mul_one, map_zero, map_one, one_mul, ↓reduceIte,
      show ¬((1 : ℕ) = 0) by decide] at hcoeff
    simp only [constPoly_coeffs, Negacyclic.coeffs_one, ↓reduceIte, Nat.cast_ofNat] at hcoeff
    exact absurd hcoeff (by decide)

/-! ### FHEW Homomorphic Accumulator Loop (Section 2.3, `sec:backgroundsub3`) -/

/-- Iterative homomorphic accumulation loop (`main.tex:179`): starting from accumulator `acc`,
repeatedly multiplies by `btKey i` via `rlweMulRGSW` for `i = 0, ..., n - 1`. -/
def fhewAccum {Q N B dc : ℕ} (acc : RLWECiphertext Q N) :
    ∀ {n : ℕ}, (Fin n → RGSWCiphertext Q N dc) → RLWECiphertext Q N
  | 0, _ => acc
  | _ + 1, keys =>
    rlweMulRGSW B (fhewAccum (B := B) acc (fun i => keys i.castSucc)) (keys (Fin.last _))

/-- Correctness of the FHEW homomorphic accumulator loop (`sec:backgroundsub3`, `main.tex:179`):
accumulating RGSW encryptions of `X^(step i)` onto an RLWE encryption of `X^init · testPoly`
yields an RLWE encryption of `X^(init + ∑ i, step i) · testPoly` with explicitly tracked noise
bounded by `E₀ + n * (2 * dc * N * (B - 1) * E_C)`. -/
theorem fhewAccum_enc {Q T N B dc n E₀ E_C : ℕ} (hN : 0 < N) (hB : 0 < B) (hQ : 0 < Q)
    (hQle : Q ≤ B ^ dc) (hdiv : T ∣ Q) {z : Negacyclic (ZMod Q) N}
    {testPoly : Negacyclic (ZMod T) N} {e₀ : Negacyclic ℤ N} {acc : RLWECiphertext Q N}
    (init : ℕ) (step : Fin n → ℕ)
    {keys : Fin n → RGSWCiphertext Q N dc} {eC₀ eC₁ : Fin n → Fin dc → Negacyclic ℤ N}
    (hacc : IsRLWEEnc Q T N z (monomialX (ZMod T) N init * testPoly) e₀ acc)
    (he₀ : PolyNoiseBound e₀ E₀)
    (hkeys : ∀ k : Fin n, IsRGSWEnc Q N B dc z (monomialX (ZMod Q) N (step k)) (eC₀ k) (eC₁ k)
      (keys k))
    (heC₀ : ∀ k i, PolyNoiseBound (eC₀ k i) E_C)
    (heC₁ : ∀ k i, PolyNoiseBound (eC₁ k i) E_C) :
    ∃ e : Negacyclic ℤ N,
      IsRLWEEnc Q T N z (monomialX (ZMod T) N (init + ∑ k : Fin n, step k) * testPoly) e
        (fhewAccum (B := B) acc keys) ∧
      PolyNoiseBound e (E₀ + n * (2 * dc * N * (B - 1) * E_C)) := by
  induction n with
  | zero =>
    refine ⟨e₀, ?_, ?_⟩
    · simpa [fhewAccum] using hacc
    · simpa using he₀
  | succ n ih =>
    obtain ⟨ePrev, hPrev, hePrev⟩ := ih (fun k => step k.castSucc)
      (fun k => hkeys k.castSucc) (fun k => heC₀ k.castSucc) (fun k => heC₁ k.castSucc)
    have hlast : IsRGSWEnc Q N B dc z
        (negacyclicIntCast Q N (monomialX ℤ N (step (Fin.last n))))
        (eC₀ (Fin.last n)) (eC₁ (Fin.last n)) (keys (Fin.last n)) := by
      rw [negacyclicIntCast_monomialX]
      exact hkeys (Fin.last n)
    have hstep := rlweMulRGSW_enc hB hQ hQle hdiv hPrev hlast
    rw [negacyclicIntCast_monomialX, ← mul_assoc, ← monomialX_add hN,
      show step (Fin.last n) + (init + ∑ k : Fin n, step k.castSucc) =
        init + ∑ k : Fin (n + 1), step k by rw [Fin.sum_univ_castSucc]; omega] at hstep
    refine ⟨_, hstep, ?_⟩
    have hrot : PolyNoiseBound (ePrev * monomialX ℤ N (step (Fin.last n)))
        (E₀ + n * (2 * dc * N * (B - 1) * E_C)) := by
      rw [mul_comm]
      exact polyNoiseBound_monomialX_mul hN _ hePrev
    have hgad := polyNoiseBound_rgsw_gadget_sum hB
      (fhewAccum (B := B) acc (fun i => keys i.castSucc))
      (heC₀ (Fin.last n)) (heC₁ (Fin.last n))
    have hcomb := polyNoiseBound_add hrot hgad
    have heq : E₀ + n * (2 * dc * N * (B - 1) * E_C) + 2 * dc * N * (B - 1) * E_C =
        E₀ + (n + 1) * (2 * dc * N * (B - 1) * E_C) := by ring
    rwa [heq] at hcomb

/-! ### CMUX and BlindRotate correctness (Section 2.4.1 & 2.4.2, `eq:CMUX`, `eq:blindrotate`) -/

/-- Exact phase and noise preservation for `CMUX` (`eq:CMUX`, `main.tex:190-195`): for a Boolean
selection bit `sel`, `CMUX(RGSW(sel), RLWE(p₀), RLWE(p₁))` encrypts `if sel then p₁ else p₀`
with noise equal to the selected branch's noise plus the additive gadget noise. -/
theorem cmux_enc {Q T N B dc E_C : ℕ} (hB : 0 < B) (hQ : 0 < Q) (hQle : Q ≤ B ^ dc)
    (hdiv : T ∣ Q) {z : Negacyclic (ZMod Q) N}
    {p₀ p₁ : Negacyclic (ZMod T) N} {e₀ e₁ : Negacyclic ℤ N}
    {ct₀ ct₁ : RLWECiphertext Q N} {C : RGSWCiphertext Q N dc}
    {eC₀ eC₁ : Fin dc → Negacyclic ℤ N} (sel : Bool)
    (h₀ : IsRLWEEnc Q T N z p₀ e₀ ct₀) (h₁ : IsRLWEEnc Q T N z p₁ e₁ ct₁)
    (hC : IsRGSWEnc Q N B dc z (constPoly N (sel.toNat : ZMod Q)) eC₀ eC₁ C)
    (heC₀ : ∀ i, PolyNoiseBound (eC₀ i) E_C) (heC₁ : ∀ i, PolyNoiseBound (eC₁ i) E_C) :
    ∃ eGad : Negacyclic ℤ N,
      IsRLWEEnc Q T N z (if sel then p₁ else p₀)
        ((if sel then e₁ else e₀) + eGad) (cmux B C ct₀ ct₁) ∧
      PolyNoiseBound eGad (2 * dc * N * (B - 1) * E_C) := by
  have hdiff : IsRLWEEnc Q T N z (p₁ - p₀) (e₁ - e₀) (ct₁ - ct₀) := by
    rw [isRLWEEnc_iff, rlwePhase_sub, (isRLWEEnc_iff ..).mp h₁, (isRLWEEnc_iff ..).mp h₀,
      scalePoly_sub hdiv, map_sub]
    ring
  have hC' : IsRGSWEnc Q N B dc z
      (negacyclicIntCast Q N (constPoly N (sel.toNat : ℤ))) eC₀ eC₁ C := by
    rw [negacyclicIntCast_constPoly]
    simpa only [Int.cast_natCast] using hC
  have hmul := rlweMulRGSW_enc hB hQ hQle hdiv hdiff hC'
  let eGad := ∑ i : Fin dc,
    (gadgetDecomp Q N B dc (ct₁ - ct₀).a i * eC₀ i +
     gadgetDecomp Q N B dc (ct₁ - ct₀).b i * eC₁ i)
  refine ⟨eGad, ?_, polyNoiseBound_rgsw_gadget_sum hB (ct₁ - ct₀) heC₀ heC₁⟩
  rw [isRLWEEnc_iff, cmux_eq, rlwePhase_add, (isRLWEEnc_iff ..).mp hmul, (isRLWEEnc_iff ..).mp h₀]
  cases sel
  · simp only [Bool.toNat_false, Nat.cast_zero, constPoly_zero, map_zero, zero_mul, mul_zero,
      zero_add, Bool.false_eq_true, ↓reduceIte, scalePoly_zero, map_add]
    ring
  · simp only [Bool.toNat_true, Nat.cast_one, constPoly_one, map_one, one_mul, mul_one,
      ↓reduceIte, map_add, map_sub]
    rw [scalePoly_sub hdiv]
    ring

/-- Noise-bounded `CMUX` corollary: if both branches satisfy `PolyNoiseBound _ E`, the output
noise is bounded by `E + 2 * dc * N * (B - 1) * E_C`. -/
theorem cmux_enc_bounded {Q T N B dc E E_C : ℕ} (hB : 0 < B) (hQ : 0 < Q) (hQle : Q ≤ B ^ dc)
    (hdiv : T ∣ Q) {z : Negacyclic (ZMod Q) N}
    {p₀ p₁ : Negacyclic (ZMod T) N} {e₀ e₁ : Negacyclic ℤ N}
    {ct₀ ct₁ : RLWECiphertext Q N} {C : RGSWCiphertext Q N dc}
    {eC₀ eC₁ : Fin dc → Negacyclic ℤ N} (sel : Bool)
    (h₀ : IsRLWEEnc Q T N z p₀ e₀ ct₀) (h₁ : IsRLWEEnc Q T N z p₁ e₁ ct₁)
    (he₀ : PolyNoiseBound e₀ E) (he₁ : PolyNoiseBound e₁ E)
    (hC : IsRGSWEnc Q N B dc z (constPoly N (sel.toNat : ZMod Q)) eC₀ eC₁ C)
    (heC₀ : ∀ i, PolyNoiseBound (eC₀ i) E_C) (heC₁ : ∀ i, PolyNoiseBound (eC₁ i) E_C) :
    ∃ e : Negacyclic ℤ N,
      IsRLWEEnc Q T N z (if sel then p₁ else p₀) e (cmux B C ct₀ ct₁) ∧
      PolyNoiseBound e (E + 2 * dc * N * (B - 1) * E_C) := by
  obtain ⟨eGad, hEnc, hGad⟩ := cmux_enc hB hQ hQle hdiv sel h₀ h₁ hC heC₀ heC₁
  refine ⟨(if sel then e₁ else e₀) + eGad, hEnc, ?_⟩
  have hsel : PolyNoiseBound (if sel then e₁ else e₀) E := by cases sel <;> assumption
  exact polyNoiseBound_add hsel hGad

/-- Correctness of `BlindRotate` (`eq:blindrotate`, `main.tex:203-208`): rotates the encrypted
polynomial by `X^(-j)` when `sel = true` and leaves it unchanged when `sel = false`, increasing
the noise bound by at most `2 * dc * N * (B - 1) * E_C`. -/
theorem blindRotate_enc {Q T N B dc E E_C : ℕ} (hN : 0 < N) (hB : 0 < B) (hQ : 0 < Q)
    (hQle : Q ≤ B ^ dc) (hdiv : T ∣ Q) {z : Negacyclic (ZMod Q) N}
    {p : Negacyclic (ZMod T) N} {e : Negacyclic ℤ N}
    {ct : RLWECiphertext Q N} {C : RGSWCiphertext Q N dc}
    {eC₀ eC₁ : Fin dc → Negacyclic ℤ N} (sel : Bool) (j : ℕ)
    (hct : IsRLWEEnc Q T N z p e ct) (he : PolyNoiseBound e E)
    (hC : IsRGSWEnc Q N B dc z (constPoly N (sel.toNat : ZMod Q)) eC₀ eC₁ C)
    (heC₀ : ∀ i, PolyNoiseBound (eC₀ i) E_C) (heC₁ : ∀ i, PolyNoiseBound (eC₁ i) E_C) :
    ∃ e' : Negacyclic ℤ N,
      IsRLWEEnc Q T N z (monomialXInv (ZMod T) N (if sel then j else 0) * p) e'
        (blindRotate B C ct j) ∧
      PolyNoiseBound e' (E + 2 * dc * N * (B - 1) * E_C) := by
  have hrot : IsRLWEEnc Q T N z (monomialXInv (ZMod T) N j * p)
      (monomialXInv ℤ N j * e) (monomialXInv (ZMod Q) N j • ct) := by
    rw [isRLWEEnc_iff, rlwePhase_smul, (isRLWEEnc_iff ..).mp hct, mul_add, map_mul,
      negacyclicIntCast_monomialXInv, ← negacyclicIntCast_monomialXInv T N j,
      scalePoly_mul_left hdiv, negacyclicIntCast_monomialXInv]
  have hrotB : PolyNoiseBound (monomialXInv ℤ N j * e) E :=
    polyNoiseBound_monomialXInv_mul hN j he
  obtain ⟨e', hEnc, hB'⟩ := cmux_enc_bounded hB hQ hQle hdiv sel hct hrot he hrotB hC heC₀ heC₁
  refine ⟨e', ?_, hB'⟩
  rw [blindRotate_eq]
  cases sel
  · simpa [monomialXInv_zero hN] using hEnc
  · simpa using hEnc

/-- Iterative `r`-bit binary blind rotation: applies `BlindRotate` with steps `2^0, ..., 2^(r-1)`
driven by encrypted bits `bits : Fin r → RGSWCiphertext Q N dc` (`sec:backgroundsub4sub3`). -/
def blindRotateBits {Q N dc : ℕ} (B : ℕ) :
    ∀ {r : ℕ}, (Fin r → RGSWCiphertext Q N dc) → RLWECiphertext Q N → RLWECiphertext Q N
  | 0, _, ct => ct
  | r + 1, cs, ct =>
    blindRotate B (cs (Fin.last r)) (blindRotateBits B (fun i => cs i.castSucc) ct) (2 ^ r)

/-- Natural value of an `r`-bit little-endian Boolean vector. -/
def bitsToNat {r : ℕ} (bits : Fin r → Bool) : ℕ :=
  ∑ i : Fin r, (bits i).toNat * 2 ^ i.val

/-- Sum expansion of `bitsToNat`. -/
theorem bitsToNat_eq {r : ℕ} (bits : Fin r → Bool) :
    bitsToNat bits = ∑ i : Fin r, (bits i).toNat * 2 ^ i.val := by
  rfl

/-- `bitsToNat` of an empty bit vector is `0`. -/
@[simp]
theorem bitsToNat_zero (bits : Fin 0 → Bool) : bitsToNat bits = 0 := by
  simp [bitsToNat]

/-- Splitting off the top bit of `bitsToNat`. -/
theorem bitsToNat_succ {r : ℕ} (bits : Fin (r + 1) → Bool) :
    bitsToNat bits = bitsToNat (fun i => bits i.castSucc) + (bits (Fin.last r)).toNat * 2 ^ r := by
  simp [bitsToNat, Fin.sum_univ_castSucc]

/-- `bitsToNat bits < 2 ^ r` for every `r`-bit Boolean vector. -/
theorem bitsToNat_lt {r : ℕ} (bits : Fin r → Bool) : bitsToNat bits < 2 ^ r := by
  induction r with
  | zero => simp [bitsToNat]
  | succ r ih =>
    rw [bitsToNat, Fin.sum_univ_castSucc, pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hprev := ih (fun i => bits i.castSucc)
    have hlast : (bits (Fin.last r)).toNat ≤ 1 := by cases bits (Fin.last r) <;> decide
    have hmul : (bits (Fin.last r)).toNat * 2 ^ r ≤ 1 * 2 ^ r := Nat.mul_le_mul_right _ hlast
    dsimp [bitsToNat] at hprev
    omega

/-- Correctness of `r`-bit `blindRotateBits`: rotates the encrypted polynomial by
`X^(-bitsToNat bits)` with additive noise at most `r * (2 * dc * N * (B - 1) * E_C)`. -/
theorem blindRotateBits_enc {Q T N B dc r E E_C : ℕ} (hN : 0 < N) (hB : 0 < B) (hQ : 0 < Q)
    (hQle : Q ≤ B ^ dc) (hdiv : T ∣ Q) {z : Negacyclic (ZMod Q) N}
    {p : Negacyclic (ZMod T) N} {e : Negacyclic ℤ N} {ct : RLWECiphertext Q N}
    {bits : Fin r → Bool} {cs : Fin r → RGSWCiphertext Q N dc}
    {eC₀ eC₁ : Fin r → Fin dc → Negacyclic ℤ N}
    (hct : IsRLWEEnc Q T N z p e ct) (he : PolyNoiseBound e E)
    (hcs : ∀ i : Fin r,
      IsRGSWEnc Q N B dc z (constPoly N ((bits i).toNat : ZMod Q)) (eC₀ i) (eC₁ i) (cs i))
    (heC₀ : ∀ i j, PolyNoiseBound (eC₀ i j) E_C)
    (heC₁ : ∀ i j, PolyNoiseBound (eC₁ i j) E_C) :
    ∃ e' : Negacyclic ℤ N,
      IsRLWEEnc Q T N z (monomialXInv (ZMod T) N (bitsToNat bits) * p) e'
        (blindRotateBits B cs ct) ∧
      PolyNoiseBound e' (E + r * (2 * dc * N * (B - 1) * E_C)) := by
  induction r with
  | zero =>
    refine ⟨e, ?_, ?_⟩
    · simpa [blindRotateBits, bitsToNat, monomialXInv_zero hN] using hct
    · simpa using he
  | succ r ih =>
    obtain ⟨ePrev, hPrev, hePrev⟩ := ih (bits := fun i => bits i.castSucc)
      (fun i => hcs i.castSucc) (fun i => heC₀ i.castSucc) (fun i => heC₁ i.castSucc)
    obtain ⟨e', hStep, he'⟩ := blindRotate_enc hN hB hQ hQle hdiv (bits (Fin.last r)) (2 ^ r)
      hPrev hePrev (hcs (Fin.last r)) (heC₀ (Fin.last r)) (heC₁ (Fin.last r))
    refine ⟨e', ?_, ?_⟩
    · rw [blindRotateBits]
      have hbit : (if bits (Fin.last r) then 2 ^ r else 0) =
          (bits (Fin.last r)).toNat * 2 ^ r := by cases bits (Fin.last r) <;> simp
      rw [hbit, ← mul_assoc, ← monomialXInv_add hN] at hStep
      have hsum : (bits (Fin.last r)).toNat * 2 ^ r + bitsToNat (fun i => bits i.castSucc) =
          bitsToNat bits := by
        simp only [bitsToNat, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
        omega
      rwa [hsum] at hStep
    · have hEq : E + r * (2 * dc * N * (B - 1) * E_C) + 2 * dc * N * (B - 1) * E_C =
          E + (r + 1) * (2 * dc * N * (B - 1) * E_C) := by ring
      rwa [hEq] at he'

/-! ### RLWE Key Switch (Section 2.4.4, `eq:KSvector`, `eq:KS`) -/

/-- Exact phase identity for `rlweKeySwitchWithDecomp` (`eq:KS`, `main.tex:234`): converts a
ciphertext under secret `z₁` into a ciphertext under secret `z₂` preserving the phase up to the
key-switch noise `-∑ j, a'[j] · e_ks[j]`. -/
theorem rlwePhase_rlweKeySwitchWithDecomp {Q N B_KS dc : ℕ}
    {z₁ z₂ : Negacyclic (ZMod Q) N} {eKS : Fin dc → Negacyclic ℤ N}
    {ksk : RLWEKeySwitchKey Q N dc} {ct : RLWECiphertext Q N}
    {a' : Fin dc → Negacyclic ℤ N}
    (ha' : IsGadgetDecomp Q N B_KS dc ct.a a')
    (hksk : IsRLWEKeySwitchKey Q N B_KS dc z₁ z₂ eKS ksk) :
    rlwePhase z₂ (rlweKeySwitchWithDecomp a' ksk ct) =
      rlwePhase z₁ ct - negacyclicIntCast Q N (∑ j : Fin dc, a' j * eKS j) := by
  have hk : ∀ j : Fin dc, rlwePhase z₂ (ksk j) =
      negacyclicIntCast Q N (eKS j) + constPoly N ((B_KS ^ j.val : ℕ) : ZMod Q) * z₁ :=
    fun j =>
      (isRLWEEncRaw_iff ..).mp
        ((isRLWEPrimeEnc_iff ..).mp ((isRLWEKeySwitchKey_iff ..).mp hksk) j)
  rw [rlweKeySwitchWithDecomp_eq, rlwePhase_sub, rlwePhase_rlweTrivial, rlwePhase_sum]
  simp_rw [rlwePhase_smul, hk, mul_add]
  rw [Finset.sum_add_distrib]
  have hsumZ :
      ∑ j : Fin dc, negacyclicIntCast Q N (a' j) *
        (constPoly N ((B_KS ^ j.val : ℕ) : ZMod Q) * z₁) =
      ct.a * z₁ := by
    calc ∑ j : Fin dc, negacyclicIntCast Q N (a' j) *
          (constPoly N ((B_KS ^ j.val : ℕ) : ZMod Q) * z₁)
        = (∑ j : Fin dc, constPoly N ((B_KS ^ j.val : ℕ) : ZMod Q) *
            negacyclicIntCast Q N (a' j)) * z₁ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ct.a * z₁ := by rw [(isGadgetDecomp_iff ..).mp ha']
  rw [hsumZ, map_sum]
  simp only [map_mul, rlwePhase_eq]
  ring

/-- `rlweKeySwitch` preserves scaled RLWE encryption across a key change `z₁ → z₂` with additive
noise bounded by `dc * N * (B_KS - 1) * E_KS` (`eq:KS`). -/
theorem rlweKeySwitch_enc {Q T N B_KS dc E E_KS : ℕ} (hB : 0 < B_KS) (hQ : 0 < Q)
    (hQle : Q ≤ B_KS ^ dc) {z₁ z₂ : Negacyclic (ZMod Q) N}
    {m : Negacyclic (ZMod T) N} {e : Negacyclic ℤ N} {eKS : Fin dc → Negacyclic ℤ N}
    {ksk : RLWEKeySwitchKey Q N dc} {ct : RLWECiphertext Q N}
    (hct : IsRLWEEnc Q T N z₁ m e ct) (he : PolyNoiseBound e E)
    (hksk : IsRLWEKeySwitchKey Q N B_KS dc z₁ z₂ eKS ksk)
    (heKS : ∀ j, PolyNoiseBound (eKS j) E_KS) :
    ∃ e' : Negacyclic ℤ N,
      IsRLWEEnc Q T N z₂ m e' (rlweKeySwitch B_KS ksk ct) ∧
      PolyNoiseBound e' (E + dc * N * (B_KS - 1) * E_KS) := by
  let eSub := ∑ j : Fin dc, gadgetDecomp Q N B_KS dc ct.a j * eKS j
  refine ⟨e - eSub, ?_, ?_⟩
  · rw [isRLWEEnc_iff, rlweKeySwitch_eq,
      rlwePhase_rlweKeySwitchWithDecomp (gadgetDecomp_isGadgetDecomp hB hQ hQle ct.a) hksk,
      (isRLWEEnc_iff ..).mp hct, map_sub]
    ring
  · have hterm : ∀ j ∈ (Finset.univ : Finset (Fin dc)),
        PolyNoiseBound (gadgetDecomp Q N B_KS dc ct.a j * eKS j) (N * (B_KS - 1) * E_KS) :=
      fun j _ => polyNoiseBound_mul (gadgetDecomp_polyNoiseBound hB ct.a j) (heKS j)
    have hsum := polyNoiseBound_sum Finset.univ _ _ hterm
    have hbound : ∑ _j : Fin dc, N * (B_KS - 1) * E_KS = dc * N * (B_KS - 1) * E_KS := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rw [hbound] at hsum
    exact polyNoiseBound_sub he hsum

/-- `rlweKeySwitch` preserves unscaled RLWE encryption (`IsRLWEEncRaw`) across `z₁ → z₂`. -/
theorem rlweKeySwitch_encRaw {Q N B_KS dc E E_KS : ℕ} (hB : 0 < B_KS) (hQ : 0 < Q)
    (hQle : Q ≤ B_KS ^ dc) {z₁ z₂ m : Negacyclic (ZMod Q) N}
    {e : Negacyclic ℤ N} {eKS : Fin dc → Negacyclic ℤ N}
    {ksk : RLWEKeySwitchKey Q N dc} {ct : RLWECiphertext Q N}
    (hct : IsRLWEEncRaw Q N z₁ m e ct) (he : PolyNoiseBound e E)
    (hksk : IsRLWEKeySwitchKey Q N B_KS dc z₁ z₂ eKS ksk)
    (heKS : ∀ j, PolyNoiseBound (eKS j) E_KS) :
    ∃ e' : Negacyclic ℤ N,
      IsRLWEEncRaw Q N z₂ m e' (rlweKeySwitch B_KS ksk ct) ∧
      PolyNoiseBound e' (E + dc * N * (B_KS - 1) * E_KS) := by
  let eSub := ∑ j : Fin dc, gadgetDecomp Q N B_KS dc ct.a j * eKS j
  refine ⟨e - eSub, ?_, ?_⟩
  · rw [isRLWEEncRaw_iff, rlweKeySwitch_eq,
      rlwePhase_rlweKeySwitchWithDecomp (gadgetDecomp_isGadgetDecomp hB hQ hQle ct.a) hksk,
      (isRLWEEncRaw_iff ..).mp hct, map_sub]
    ring
  · have hterm : ∀ j ∈ (Finset.univ : Finset (Fin dc)),
        PolyNoiseBound (gadgetDecomp Q N B_KS dc ct.a j * eKS j) (N * (B_KS - 1) * E_KS) :=
      fun j _ => polyNoiseBound_mul (gadgetDecomp_polyNoiseBound hB ct.a j) (heKS j)
    have hsum := polyNoiseBound_sum Finset.univ _ _ hterm
    have hbound : ∑ _j : Fin dc, N * (B_KS - 1) * E_KS = dc * N * (B_KS - 1) * E_KS := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rw [hbound] at hsum
    exact polyNoiseBound_sub he hsum

/-- Formalization Note (`main.tex:232`): counterexample showing that an unweighted decomposition
`∑ j, a'[j] = a` (omitting `B_KS^j`) violates the RLWE key-switch phase identity `eq:KS` even
with zero noise (`Q = 16, N = 2, B_KS = 2, dc = 2`). -/
theorem unweighted_keySwitch_counterexample :
    ∃ (z₁ z₂ : Negacyclic (ZMod 16) 2) (ksk : RLWEKeySwitchKey 16 2 2)
      (ct : RLWECiphertext 16 2) (a' : Fin 2 → Negacyclic ℤ 2),
      IsRLWEKeySwitchKey 16 2 2 2 z₁ z₂ (fun _ => 0) ksk ∧
      (∑ j : Fin 2, negacyclicIntCast 16 2 (a' j) = ct.a) ∧
      rlwePhase z₂ (rlweKeySwitchWithDecomp a' ksk ct) ≠ rlwePhase z₁ ct := by
  let z₁ : Negacyclic (ZMod 16) 2 := 1
  let z₂ : Negacyclic (ZMod 16) 2 := 0
  let ksk : RLWEKeySwitchKey 16 2 2 :=
    fun j => rlweTrivial (constPoly 2 ((2 ^ j.val : ℕ) : ZMod 16) * z₁)
  let ct : RLWECiphertext 16 2 := ⟨1, 1⟩
  let a' : Fin 2 → Negacyclic ℤ 2 := fun j => if j.val = 0 then 0 else 1
  refine ⟨z₁, z₂, ksk, ct, a', ?_, ?_, ?_⟩
  · rw [isRLWEKeySwitchKey_iff, isRLWEPrimeEnc_iff]
    intro j
    rw [isRLWEEncRaw_iff]
    simp [ksk]
  · simp [a', ct, Fin.sum_univ_two]
  · intro heq
    have hcoeff := congrArg (fun p : Negacyclic (ZMod 16) 2 => p.coeffs ⟨0, by decide⟩) heq
    rw [rlweKeySwitchWithDecomp_eq, rlwePhase_sub, rlwePhase_rlweTrivial, rlwePhase_sum,
      rlwePhase_eq] at hcoeff
    simp only [rlwePhase_smul, Fin.sum_univ_two, a', ksk, ct, z₁, z₂, rlwePhase_rlweTrivial,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, map_zero, map_one, zero_mul,
      one_mul, zero_add, sub_self, ↓reduceIte, show ¬((1 : ℕ) = 0) by decide] at hcoeff
    simp only [Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_one, constPoly_coeffs,
      Negacyclic.coeffs_zero, Pi.zero_apply, ↓reduceIte, Nat.cast_ofNat] at hcoeff
    exact absurd hcoeff (by decide)

end Papers.arxiv_2204_11334
