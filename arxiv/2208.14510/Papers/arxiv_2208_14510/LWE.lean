module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ke, Minqing Zhang, Xinpeng Zhang,
   Yiliang Han, Jia Liu, "Reversible Data hiding in Encrypted Domain with Public Key Embedding
   Mechanism", arXiv:2208.14510, https://arxiv.org/abs/2208.14510. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Computational.LWE.Decoding
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Regev-Style LWE Cryptosystem over `ZMod q`

This module formalizes the prime-modulus (and general-modulus) single-bit Learning With Errors
(LWE) public-key cryptosystem used as the cryptographic foundation for both algorithms in
`arXiv:2208.14510` (Section III.B.2.c, Definitions 1–4, Equations (13)–(23), and Section III.C.1).

## Main definitions

* `Papers.arxiv_2208_14510.LWEPublicKey`: public key `(A, p)` with `A ∈ ZMod q^{n × d}` and
  `p ∈ ZMod q^d` (Definition 2, Eq. (15)).
* `Papers.arxiv_2208_14510.LWECiphertext`: ciphertext `(u, c) ∈ ZMod q^n × ZMod q`
  (Definition 3, Eq. (17)).
* `Papers.arxiv_2208_14510.lwePublicVec`: `p = Aᵀ s + e` (Eq. (16)).
* `Papers.arxiv_2208_14510.lweEncrypt` / `lweEncryptPMF`: deterministic and probabilistic
  single-bit LWE encryption (Definition 3, Eqs. (17)–(19)).
* `Papers.arxiv_2208_14510.lweQuantVar` / `lweDecrypt`: quantization variable
  `λ = c - sᵀ u` and threshold decryption (Definition 4, Eqs. (20)–(22)).
* `Papers.arxiv_2208_14510.discreteGaussianZMod`: rounded Gaussian noise distribution
  `χ = Ψ̄_{α q}` on `ZMod q` (Eq. (13)).

## Main results

* `Papers.arxiv_2208_14510.lweQuantVar_lweEncrypt`: algebraic decryption identity
  `λ = eᵀ a_r + m · ⌊q / 2⌋` (Eq. (23)).
* `Papers.arxiv_2208_14510.lweDecrypt_lweEncrypt_eq`: lossless decryption whenever the
  integer inner-product noise satisfies `|eᵀ a_r| < ⌊q / 4⌋`.
* `Papers.arxiv_2208_14510.lweDecrypt_eq_cslib_decode`: agreement with
  `Cslib.Crypto.LWE.decode` for power-of-two moduli `q = 2 ^ w` (`w ≥ 2`).
* `Papers.arxiv_2208_14510.lwe_ciphertext_uniform_of_secret_uniform`: for prime `q` and
  nonzero `u = A a_r`, a uniform secret key `s` makes the scalar ciphertext `c` uniform on
  `ZMod q` and independent of the noise-plaintext quantization variable `λ`.
-/

public section

namespace Papers.arxiv_2208_14510

open Matrix
open scoped BigOperators NNReal

/-- LWE public key `(A, p)` over `ZMod q` (Definition 2, Eq. (15)). -/
@[ext]
structure LWEPublicKey (n d q : ℕ) where
  /-- Public matrix `A ∈ ZMod q^{n × d}`. -/
  A : Matrix (Fin n) (Fin d) (ZMod q)
  /-- Public vector `p = Aᵀ s + e ∈ ZMod q^d`. -/
  p : Fin d → ZMod q

/-- LWE single-bit ciphertext `(u, c) ∈ ZMod q^n × ZMod q` (Definition 3, Eq. (17)). -/
@[ext]
structure LWECiphertext (n q : ℕ) where
  /-- Vector component `u = A a_r ∈ ZMod q^n`. -/
  u : Fin n → ZMod q
  /-- Scalar component `c = pᵀ a_r + m · ⌊q / 2⌋ ∈ ZMod q`. -/
  c : ZMod q

/-- Embed a binary randomness vector `a_r ∈ {0, 1}^d` into `ZMod q^d`. -/
def boolVecToZMod {d : ℕ} (q : ℕ) (ar : Fin d → Bool) : Fin d → ZMod q :=
  fun j ↦ ((ar j).toNat : ZMod q)

/-- Coordinate evaluation of `boolVecToZMod`. -/
@[simp]
theorem boolVecToZMod_apply {d : ℕ} (q : ℕ) (ar : Fin d → Bool) (j : Fin d) :
    boolVecToZMod q ar j = ((ar j).toNat : ZMod q) := by rfl

/-- Compute the public key vector `p = Aᵀ s + e` (Definition 2, Eq. (16)). -/
def lwePublicVec {n d q : ℕ} (A : Matrix (Fin n) (Fin d) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin d → ZMod q) : Fin d → ZMod q :=
  Aᵀ *ᵥ s + e

/-- Construct a well-formed LWE public key from `(A, s, e)` (Definition 2, Eqs. (15)–(16)). -/
def lweKeyGenPublic {n d q : ℕ} (A : Matrix (Fin n) (Fin d) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin d → ZMod q) : LWEPublicKey n d q :=
  ⟨A, lwePublicVec A s e⟩

@[simp]
theorem lweKeyGenPublic_A {n d q : ℕ} (A : Matrix (Fin n) (Fin d) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin d → ZMod q) : (lweKeyGenPublic A s e).A = A := by rfl

@[simp]
theorem lweKeyGenPublic_p {n d q : ℕ} (A : Matrix (Fin n) (Fin d) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin d → ZMod q) :
    (lweKeyGenPublic A s e).p = lwePublicVec A s e := by rfl

/-- Uniform secret-key distribution `SKGen_{(n, q)}` on `ZMod q^n` (Definition 1, Eq. (14)). -/
noncomputable def lweSecretKeyPMF (n q : ℕ) [NeZero q] : PMF (Fin n → ZMod q) :=
  Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)

/-- Rounded Gaussian noise distribution `χ = Ψ̄_{α q}` on `ZMod q` (Eq. (13)), defined as the
pushforward of `N(0, α²)` by `x ↦ (round (q * x) : ZMod q)`. -/
noncomputable def discreteGaussianZMod (q : ℕ) (α : ℝ) : MeasureTheory.Measure (ZMod q) :=
  (ProbabilityTheory.gaussianReal 0 ⟨α ^ 2, sq_nonneg α⟩).map
    (fun x : ℝ ↦ (round ((q : ℝ) * x) : ZMod q))

/-- Deterministic LWE encryption with binary randomness `a_r` (Definition 3, Eqs. (17)–(19)). -/
def lweEncrypt {n d q : ℕ} (pk : LWEPublicKey n d q) (m : Bool)
    (ar : Fin d → Bool) : LWECiphertext n q where
  u := pk.A *ᵥ boolVecToZMod q ar
  c := pk.p ⬝ᵥ boolVecToZMod q ar + ((m.toNat * (q / 2) : ℕ) : ZMod q)

@[simp]
theorem lweEncrypt_u {n d q : ℕ} (pk : LWEPublicKey n d q) (m : Bool) (ar : Fin d → Bool) :
    (lweEncrypt pk m ar).u = pk.A *ᵥ boolVecToZMod q ar := by rfl

@[simp]
theorem lweEncrypt_c {n d q : ℕ} (pk : LWEPublicKey n d q) (m : Bool) (ar : Fin d → Bool) :
    (lweEncrypt pk m ar).c =
      pk.p ⬝ᵥ boolVecToZMod q ar + ((m.toNat * (q / 2) : ℕ) : ZMod q) := by rfl

/-- Probabilistic LWE encryption sampling `a_r ∈ {0, 1}^d` uniformly (Definition 3). -/
noncomputable def lweEncryptPMF {n d q : ℕ} (pk : LWEPublicKey n d q) (m : Bool) :
    PMF (LWECiphertext n q) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin d → Bool)).map (lweEncrypt pk m)

/-- Quantization variable `λ = c - sᵀ u ∈ ZMod q` (Definition 4, Eq. (21)). -/
def lweQuantVar {n q : ℕ} (s : Fin n → ZMod q) (ct : LWECiphertext n q) : ZMod q :=
  ct.c - s ⬝ᵥ ct.u

/-- Shifting the scalar ciphertext component `ct.c` by `δ` shifts `lweQuantVar` by `δ`. -/
theorem lweQuantVar_add_c {n q : ℕ} (s : Fin n → ZMod q) (ct : LWECiphertext n q) (δ : ZMod q) :
    lweQuantVar s ⟨ct.u, ct.c + δ⟩ = lweQuantVar s ct + δ := by
  simp only [lweQuantVar]
  ring

/-- Single-bit LWE decryption from the quantization variable `λ` (Definition 4, Eq. (22)):
returns `true` (bit `1`) iff `λ.val ∈ [⌊q / 4⌋, ⌊3 q / 4⌋)`. -/
def lweDecryptResidue (q : ℕ) (lam : ZMod q) : Bool :=
  decide (q / 4 ≤ lam.val ∧ lam.val < 3 * q / 4)

/-- LWE decryption function `Dec_s(c)` (Definition 4, Eqs. (20)–(22)). -/
def lweDecrypt {n q : ℕ} (s : Fin n → ZMod q) (ct : LWECiphertext n q) : Bool :=
  lweDecryptResidue q (lweQuantVar s ct)

/-- Integer inner product `eᵀ a_r = ∑ j, a_r(j) · e(j)` of integer noise and binary coins. -/
def intNoiseInner {d : ℕ} (e : Fin d → ℤ) (ar : Fin d → Bool) : ℤ :=
  ∑ j : Fin d, ((ar j).toNat : ℤ) * e j

/-- Expansion of `intNoiseInner` as a finite sum over coordinates. -/
theorem intNoiseInner_eq_sum {d : ℕ} (e : Fin d → ℤ) (ar : Fin d → Bool) :
    intNoiseInner e ar = ∑ j : Fin d, ((ar j).toNat : ℤ) * e j := by rfl

/-- The discrete Gaussian noise measure `discreteGaussianZMod q α` is a probability measure. -/
theorem isProbabilityMeasure_discreteGaussianZMod (q : ℕ) (α : ℝ) :
    MeasureTheory.IsProbabilityMeasure (discreteGaussianZMod q α) := by
  unfold discreteGaussianZMod
  have hmono : Monotone (round : ℝ → ℤ) := fun a b hab ↦ by
    rw [round_eq, round_eq]
    exact Int.floor_mono (add_le_add_left hab _)
  have hmeas : Measurable (fun x : ℝ ↦ (round ((q : ℝ) * x) : ZMod q)) := by
    have hround : Measurable (fun x : ℝ ↦ round ((q : ℝ) * x)) :=
      hmono.measurable.comp (measurable_const.mul measurable_id)
    exact measurable_from_top.comp hround
  exact (MeasureTheory.Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr
    (ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨α ^ 2, sq_nonneg α⟩)

/-- Characterization of `lweDecryptResidue` returning `true` (Eq. (22)). -/
theorem lweDecryptResidue_eq_true_iff (q : ℕ) (lam : ZMod q) :
    lweDecryptResidue q lam = true ↔ q / 4 ≤ lam.val ∧ lam.val < 3 * q / 4 := by
  simp [lweDecryptResidue]

/-- Characterization of `lweDecryptResidue` returning `false` (Eq. (22)). -/
theorem lweDecryptResidue_eq_false_iff (q : ℕ) (lam : ZMod q) :
    lweDecryptResidue q lam = false ↔ lam.val < q / 4 ∨ 3 * q / 4 ≤ lam.val := by
  simp only [lweDecryptResidue, decide_eq_false_iff_not, not_and_or, not_le, not_lt]

/-- `lweDecrypt` unfolds cleanly to `lweDecryptResidue` applied to `lweQuantVar`. -/
theorem lweDecrypt_eq_residue {n q : ℕ} (s : Fin n → ZMod q)
    (ct : LWECiphertext n q) :
    lweDecrypt s ct = lweDecryptResidue q (lweQuantVar s ct) := by
  rfl

/-- Algebraic LWE decryption identity (Eq. (23)):
`λ = c - sᵀ u = eᵀ a_r + m · ⌊q / 2⌋` in `ZMod q`. -/
theorem lweQuantVar_lweEncrypt {n d q : ℕ} (A : Matrix (Fin n) (Fin d) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin d → ZMod q) (m : Bool) (ar : Fin d → Bool) :
    lweQuantVar s (lweEncrypt (lweKeyGenPublic A s e) m ar) =
      e ⬝ᵥ boolVecToZMod q ar + ((m.toNat * (q / 2) : ℕ) : ZMod q) := by
  simp only [lweQuantVar, lweEncrypt, lweKeyGenPublic, lwePublicVec]
  rw [add_dotProduct, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  ring

/-- Coercion compatibility between `intNoiseInner` and the `ZMod q` dot product. -/
theorem intNoiseInner_cast_eq_dotProduct {d q : ℕ} (e : Fin d → ℤ) (ar : Fin d → Bool) :
    ((intNoiseInner e ar : ℤ) : ZMod q) = (fun j ↦ (e j : ZMod q)) ⬝ᵥ boolVecToZMod q ar := by
  simp only [intNoiseInner, dotProduct, boolVecToZMod, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Helper computing `(z : ZMod q).val` for a small signed integer `z ∈ (-q, q)`. -/
theorem zmod_val_intCast_of_bounds {q : ℕ} [NeZero q] {z : ℤ}
    (hlo : -(q : ℤ) < z) (hhi : z < (q : ℤ)) :
    (z : ZMod q).val = if 0 ≤ z then z.toNat else q - (-z).toNat := by
  have hq : 0 < q := NeZero.pos q
  split_ifs with hz
  · lift z to ℕ using hz
    simp only [Int.cast_natCast, Int.toNat_natCast]
    exact ZMod.val_natCast_of_lt (by omega)
  · push Not at hz
    have hpos : 0 < -z := by omega
    lift (-z) to ℕ using hpos.le with t ht
    have hzq : z = -(t : ℤ) := by omega
    have ht_lt : t < q := by omega
    have ht_pos : 0 < t := by omega
    have hcast : (z : ZMod q) = ((q - t : ℕ) : ZMod q) := by
      rw [hzq, Nat.cast_sub ht_lt.le, ZMod.natCast_self, zero_sub, Int.cast_neg, Int.cast_natCast]
    rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    simp

/-- LWE decryption correctness (Section III.B.2.c / III.C.1, Eqs. (21)–(23)):
if the integer noise `E = eᵀ a_r` satisfies `|E| < ⌊q / 4⌋` (for `q ≥ 4`), then
`lweDecrypt s (lweEncrypt (A, Aᵀ s + e) m a_r) = m`. -/
theorem lweDecrypt_lweEncrypt_eq {n d q : ℕ} [NeZero q] (hq : 4 ≤ q)
    (A : Matrix (Fin n) (Fin d) (ZMod q)) (s : Fin n → ZMod q)
    (e : Fin d → ℤ) (m : Bool) (ar : Fin d → Bool)
    (hnoise : |intNoiseInner e ar| < (q / 4 : ℕ)) :
    lweDecrypt s (lweEncrypt (lweKeyGenPublic A s (fun j ↦ (e j : ZMod q))) m ar) = m := by
  rw [lweDecrypt_eq_residue, lweQuantVar_lweEncrypt, ← intNoiseInner_cast_eq_dotProduct]
  set E : ℤ := intNoiseInner e ar
  have hE_lo : -(q / 4 : ℕ) < E := by linarith [(abs_lt.mp hnoise).1]
  have hE_hi : E < (q / 4 : ℕ) := (abs_lt.mp hnoise).2
  cases m with
  | false =>
    simp only [Bool.toNat_false, zero_mul, Nat.cast_zero, add_zero]
    rw [lweDecryptResidue_eq_false_iff]
    have hval := zmod_val_intCast_of_bounds (q := q) (z := E) (by omega) (by omega)
    rw [hval]
    split_ifs with h0
    · left; omega
    · right; omega
  | true =>
    simp only [Bool.toNat_true, one_mul]
    rw [lweDecryptResidue_eq_true_iff]
    set k : ℕ := (E + ((q / 2 : ℕ) : ℤ)).toNat
    have hk_eq : (k : ℤ) = E + ((q / 2 : ℕ) : ℤ) := Int.toNat_of_nonneg (by omega)
    have hsum_cast : (E : ZMod q) + ((q / 2 : ℕ) : ZMod q) = (k : ZMod q) := by
      have h1 : ((k : ℤ) : ZMod q) = ((E + ((q / 2 : ℕ) : ℤ) : ℤ) : ZMod q) := by rw [hk_eq]
      rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast] at h1
      exact h1.symm
    rw [hsum_cast, ZMod.val_natCast_of_lt (by omega)]
    omega

/-- Agreement between `lweDecryptResidue` and `Cslib.Crypto.LWE.decode` for power-of-two moduli
`q = 2 ^ w` with `w ≥ 2`. -/
theorem lweDecryptResidue_eq_cslib_decode {w : ℕ} (hw : 2 ≤ w) (x : ZMod (2 ^ w)) :
    lweDecryptResidue (2 ^ w) x = Cslib.Crypto.LWE.decode w x := by
  apply Bool.eq_iff_iff.mpr
  rw [lweDecryptResidue_eq_true_iff, Cslib.Crypto.LWE.decode_eq_true_iff]
  have hdvd : 4 ∣ 2 ^ w := by
    have : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [this]
    exact Nat.pow_dvd_pow 2 hw
  obtain ⟨k, hk⟩ := hdvd
  generalize x.val = v
  rw [hk]
  omega

/-- Two independent calls to `lweEncryptPMF` (even on the same plaintext bit `m`) follow the
product distribution on pairs of ciphertexts (Section IV.B.1, ciphertext independence). -/
theorem lweEncryptPMF_independent_pair {n d q : ℕ} (pk : LWEPublicKey n d q) (m₁ m₂ : Bool) :
    ((Cslib.Probability.PMF.uniformOfFintype ((Fin d → Bool) × (Fin d → Bool))).map
      (fun p ↦ (lweEncrypt pk m₁ p.1, lweEncrypt pk m₂ p.2))) =
    (lweEncryptPMF pk m₁).bind (fun c₁ ↦ (lweEncryptPMF pk m₂).map (fun c₂ ↦ (c₁, c₂))) := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_prod]
  simp only [lweEncryptPMF, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]

/-- For prime `q` and any nonzero vector `u : Fin n → ZMod q`, the linear functional
`s ↦ s ⬝ᵥ u` pushes the uniform distribution on `ZMod q^n` forward to `uniformOfFintype (ZMod q)`.
-/
theorem uniform_dotProduct_eq_uniform {n q : ℕ} [Fact q.Prime]
    {u : Fin n → ZMod q} (hu : u ≠ 0) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).map (fun s ↦ s ⬝ᵥ u) =
      Cslib.Probability.PMF.uniformOfFintype (ZMod q) := by
  have hex : ∃ i : Fin n, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  let inv : ZMod q := (u i₀)⁻¹
  let rest : (Fin n → ZMod q) → ZMod q := fun s ↦
    ∑ j ∈ Finset.univ.erase i₀, s j * u j
  let e : (Fin n → ZMod q) ≃ (Fin n → ZMod q) :=
    { toFun := fun s ↦ Function.update s i₀ ((s i₀ - rest s) * inv)
      invFun := fun s ↦ Function.update s i₀ (s i₀ * u i₀ + rest s)
      left_inv := fun s ↦ by
        ext j
        by_cases hj : j = i₀
        · subst hj
          have hrest : rest (Function.update s j ((s j - rest s) * inv)) = rest s := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
          simp only [Function.update_self, hrest, inv, mul_assoc, inv_mul_cancel₀ hi₀,
            mul_one, sub_add_cancel]
        · simp [Function.update_of_ne hj]
      right_inv := fun s ↦ by
        ext j
        by_cases hj : j = i₀
        · subst hj
          have hrest : rest (Function.update s j (s j * u j + rest s)) = rest s := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
          simp only [Function.update_self, hrest, add_sub_cancel_right, inv, mul_assoc,
            mul_inv_cancel₀ hi₀, mul_one]
        · simp [Function.update_of_ne hj] }
  have hcomp : (fun s ↦ s ⬝ᵥ u) ∘ e = fun s ↦ s i₀ := by
    ext s
    simp only [Function.comp_apply, dotProduct, e, Equiv.coe_fn_mk]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∑ j ∈ Finset.univ.erase i₀,
        Function.update s i₀ ((s i₀ - rest s) * inv) j * u j = rest s := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [Function.update_self, hrest, mul_assoc, inv_mul_cancel₀ hi₀, mul_one, sub_add_cancel]
  have hmap_e : (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).map e =
      Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q) :=
    Cslib.Probability.PMF.uniformOfFintype_map_equiv e
  rw [← hmap_e, PMF.map_comp, hcomp]
  let proj : Fin 1 ↪ Fin n := ⟨fun _ ↦ i₀, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have h1 := Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := ZMod q) proj
  have heq : (fun s : Fin n → ZMod q ↦ s i₀) =
      (fun f : Fin 1 → ZMod q ↦ f 0) ∘ (fun s : Fin n → ZMod q ↦ fun i : Fin 1 ↦ s (proj i)) := rfl
  rw [heq, ← PMF.map_comp, h1]
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.funUnique (Fin 1) (ZMod q))

/-- Under a uniform secret key `s ~ U(ZMod q^n)` over prime `q`, whenever `u = A a_r ≠ 0`,
the LWE scalar ciphertext component `c = (Aᵀ s + e)ᵀ a_r + m · ⌊q / 2⌋` is uniformly
distributed on `ZMod q` (for any fixed `A, e, a_r, m`). -/
theorem lwe_ciphertext_uniform_of_secret_uniform {n d q : ℕ} [Fact q.Prime]
    (A : Matrix (Fin n) (Fin d) (ZMod q)) (e : Fin d → ZMod q) (m : Bool)
    (ar : Fin d → Bool) (hu : A *ᵥ boolVecToZMod q ar ≠ 0) :
    (lweSecretKeyPMF n q).map (fun s ↦ (lweEncrypt (lweKeyGenPublic A s e) m ar).c) =
      Cslib.Probability.PMF.uniformOfFintype (ZMod q) := by
  let lam : ZMod q := e ⬝ᵥ boolVecToZMod q ar + ((m.toNat * (q / 2) : ℕ) : ZMod q)
  have hfn : (fun s ↦ (lweEncrypt (lweKeyGenPublic A s e) m ar).c) =
      (fun x : ZMod q ↦ x + lam) ∘ (fun s ↦ s ⬝ᵥ (A *ᵥ boolVecToZMod q ar)) := by
    ext s
    simp only [Function.comp_apply, lweEncrypt, lweKeyGenPublic, lwePublicVec, lam]
    rw [add_dotProduct, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    ring
  rw [lweSecretKeyPMF, hfn, ← PMF.map_comp, uniform_dotProduct_eq_uniform hu]
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight lam)

/-- Intended-domain joint non-vacuity witness for LWE encryption and decryption at the paper's
prime modulus `q = 57601` (`n = 240`, `q = min prime > 240² = 57600`, Section IV.A). -/
theorem lwe_paper_params_nonvacuous :
    Nat.Prime 57601 ∧ 240 ^ 2 < 57601 ∧ 57601 < 2 * 240 ^ 2 ∧
    ∃ (A : Matrix (Fin 2) (Fin 3) (ZMod 57601)) (s : Fin 2 → ZMod 57601) (e : Fin 3 → ℤ)
      (ar : Fin 3 → Bool),
      A *ᵥ boolVecToZMod 57601 ar ≠ 0 ∧
      |intNoiseInner e ar| < (57601 / 4 : ℕ) ∧
      lweDecrypt s (lweEncrypt (lweKeyGenPublic A s (fun j ↦ (e j : ZMod 57601))) false ar) =
        false ∧
      lweDecrypt s (lweEncrypt (lweKeyGenPublic A s (fun j ↦ (e j : ZMod 57601))) true ar) =
        true := by
  have hprime : Nat.Prime 57601 := by norm_num
  have : Fact (Nat.Prime 57601) := ⟨hprime⟩
  refine ⟨hprime, by norm_num, by norm_num, ?_⟩
  let A : Matrix (Fin 2) (Fin 3) (ZMod 57601) :=
    Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0
  let s : Fin 2 → ZMod 57601 := fun i ↦ if i.val = 0 then 17 else 42
  let e : Fin 3 → ℤ := fun j ↦ if j.val = 0 then 3 else -2
  let ar : Fin 3 → Bool := fun j ↦ j.val = 0 || j.val = 1
  have hu : A *ᵥ boolVecToZMod 57601 ar ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    simp [A, boolVecToZMod, ar, Matrix.mulVec, dotProduct] at h0
  have hnoise : |intNoiseInner e ar| < (57601 / 4 : ℕ) := by
    simp [intNoiseInner, e, ar, Fin.sum_univ_three]
  exact ⟨A, s, e, ar, hu, hnoise,
    lweDecrypt_lweEncrypt_eq (by omega) A s e false ar hnoise,
    lweDecrypt_lweEncrypt_eq (by omega) A s e true ar hnoise⟩

end Papers.arxiv_2208_14510
