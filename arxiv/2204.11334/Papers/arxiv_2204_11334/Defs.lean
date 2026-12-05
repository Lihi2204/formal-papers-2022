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

public import CslibFrontier.Foundations.Algebra.Negacyclic
public import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Third-Generation FHE and Homomorphic-LUT PSI

Core algebraic carriers and encryption primitives for
*Hardware Acceleration for Third-Generation FHE and PSI Based on It* (`arXiv:2204.11334`,
Sections 2.1–2.4 and Appendix A).

Polynomials in `R = ℤ[X]/(X^N + 1)` and `R_Q = ℤ_Q[X]/(X^N + 1)` are modeled directly on the
canonical `Cslib.Negacyclic` ring from `CslibFrontier.Foundations.Algebra.Negacyclic`, and
scaled nearest-integer rounding decryption uses `ZMod.modulusSwitch` from
`CslibFrontier.Foundations.Data.ZMod.ModulusSwitch`.

## Main definitions

* `LWECiphertext`, `lwePhase`, `lweEncrypt`, `lweDecrypt`: LWE ciphertexts, phase, encryption,
  and scaled rounding decryption (`eq:LWE`, `main.tex:120-124`).
* `RLWECiphertext`, `rlwePhase`, `rlweEncrypt`, `rlweDecrypt`: RLWE ciphertexts over
  `Cslib.Negacyclic (ZMod Q) N`, with `R_Q`-module structure (`eq:RLWE`, `main.tex:130-134`).
* `rlweToLWEAt`, `rlweToLWE`: RLWE-to-LWE sample extraction (`eq:RLWE2LWE`, `main.tex:578-586`).
* `IsGadgetDecomp`, `gadgetDecomp`: base-`B` gadget decomposition of polynomials in `R_Q`.
* `RLWEPrime`, `RGSWCiphertext`, `rlweMulRGSWWithDecomp`, `rlweMulRGSW`: RGSW ciphertexts and
  the `RLWE ⊗ RGSW` external product (`eq:RGSW`, `eq:RLWEPrime`, `eq:RLWEtimesRGSW`,
  `main.tex:145-164`).
* `cmux`, `monomialX`, `monomialXInv`, `blindRotate`, `rlweKeySwitch`: augmented TFHE
  subroutines (`eq:CMUX`, `eq:blindrotate`, `eq:KSvector`, `eq:KS`, `main.tex:186-236`).
-/

public section

namespace Papers.arxiv_2204_11334

open Cslib

/-! ### Negacyclic ring casts and monomials -/

/-- Coefficientwise integer-to-`ZMod Q` reduction ring homomorphism on `Negacyclic`. -/
def negacyclicIntCast (Q N : ℕ) : Negacyclic ℤ N →+* Negacyclic (ZMod Q) N where
  toFun p := Negacyclic.ofCoeffs fun i => (p.coeffs i : ZMod Q)
  map_one' := by
    ext i
    simp only [Negacyclic.coeffs_one]
    split_ifs <;> simp
  map_mul' a b := by
    ext i
    simp only [Negacyclic.coeffs_mul]
    exact congrFun (map_negacyclicMul (Int.castRingHom (ZMod Q)) a.coeffs b.coeffs) i
  map_zero' := by
    ext i
    simp
  map_add' a b := by
    ext i
    simp

@[simp]
theorem negacyclicIntCast_coeffs (Q N : ℕ) (p : Negacyclic ℤ N) (i : Fin N) :
    (negacyclicIntCast Q N p).coeffs i = (p.coeffs i : ZMod Q) := by
  rfl

/-- Embed a plaintext polynomial in `R_T` into `R_Q` by scaling coefficients by `Q / T`. -/
def scalePoly (Q T N : ℕ) (m : Negacyclic (ZMod T) N) : Negacyclic (ZMod Q) N :=
  Negacyclic.ofCoeffs fun i => (((m.coeffs i).val * (Q / T) : ℕ) : ZMod Q)

@[simp]
theorem scalePoly_coeffs (Q T N : ℕ) (m : Negacyclic (ZMod T) N) (i : Fin N) :
    (scalePoly Q T N m).coeffs i = (((m.coeffs i).val * (Q / T) : ℕ) : ZMod Q) := by
  rfl

/-- Constant polynomial `c` in `Negacyclic R N`. -/
def constPoly {R : Type*} [CommRing R] (N : ℕ) (c : R) : Negacyclic R N :=
  algebraMap R (Negacyclic R N) c

@[simp]
theorem constPoly_coeffs {R : Type*} [CommRing R] (N : ℕ) (c : R) (i : Fin N) :
    (constPoly N c).coeffs i = if (i : ℕ) = 0 then c else 0 := by
  exact Negacyclic.coeffs_algebraMap c i

@[simp]
theorem constPoly_zero {R : Type*} [CommRing R] (N : ℕ) :
    constPoly N (0 : R) = 0 := by
  exact map_zero (algebraMap R (Negacyclic R N))

@[simp]
theorem constPoly_one {R : Type*} [CommRing R] (N : ℕ) :
    constPoly N (1 : R) = 1 := by
  exact map_one (algebraMap R (Negacyclic R N))

@[simp]
theorem constPoly_add {R : Type*} [CommRing R] (N : ℕ) (a b : R) :
    constPoly N (a + b) = constPoly N a + constPoly N b := by
  exact map_add (algebraMap R (Negacyclic R N)) a b

@[simp]
theorem constPoly_sub {R : Type*} [CommRing R] (N : ℕ) (a b : R) :
    constPoly N (a - b) = constPoly N a - constPoly N b := by
  exact map_sub (algebraMap R (Negacyclic R N)) a b

@[simp]
theorem constPoly_neg {R : Type*} [CommRing R] (N : ℕ) (a : R) :
    constPoly N (-a) = -constPoly N a := by
  exact map_neg (algebraMap R (Negacyclic R N)) a

@[simp]
theorem constPoly_mul {R : Type*} [CommRing R] (N : ℕ) (a b : R) :
    constPoly N (a * b) = constPoly N a * constPoly N b := by
  exact map_mul (algebraMap R (Negacyclic R N)) a b

/-- Multiplying by `constPoly N c` is scalar multiplication by `c`. -/
theorem constPoly_mul_eq_smul {R : Type*} [CommRing R] (N : ℕ) (c : R) (p : Negacyclic R N) :
    constPoly N c * p = c • p := by
  exact (Algebra.smul_def c p).symm

/-- Constant polynomial `c` commutes with coefficient reduction `negacyclicIntCast`. -/
theorem negacyclicIntCast_constPoly (Q N : ℕ) (c : ℤ) :
    negacyclicIntCast Q N (constPoly N c) = constPoly N (c : ZMod Q) := by
  ext i
  simp only [negacyclicIntCast_coeffs, constPoly_coeffs]
  split_ifs <;> simp

/-- The monomial `X^j` in `R[X] / (X^N + 1)`, reduced using `X^N = -1`. -/
def monomialX (R : Type*) [Ring R] (N j : ℕ) : Negacyclic R N :=
  Negacyclic.ofCoeffs fun i => if (i : ℕ) = j % N then (-1 : R) ^ (j / N) else 0

@[simp]
theorem monomialX_coeffs (R : Type*) [Ring R] (N j : ℕ) (i : Fin N) :
    (monomialX R N j).coeffs i = if (i : ℕ) = j % N then (-1 : R) ^ (j / N) else 0 := by
  rfl

/-- `negacyclicIntCast` preserves monomials `X^j`. -/
theorem negacyclicIntCast_monomialX (Q N j : ℕ) :
    negacyclicIntCast Q N (monomialX ℤ N j) = monomialX (ZMod Q) N j := by
  ext i
  simp only [negacyclicIntCast_coeffs, monomialX_coeffs]
  split_ifs <;> simp

/-- The inverse monomial `X^(-j)` in `R[X] / (X^N + 1)`, realized as `X^(2N - j mod 2N)`. -/
def monomialXInv (R : Type*) [Ring R] (N j : ℕ) : Negacyclic R N :=
  monomialX R N (2 * N - j % (2 * N))

/-- Explicit expression for `monomialXInv` in terms of `monomialX`. -/
theorem monomialXInv_eq (R : Type*) [Ring R] (N j : ℕ) :
    monomialXInv R N j = monomialX R N (2 * N - j % (2 * N)) := by
  rfl

/-- `negacyclicIntCast` preserves inverse monomials `X^(-j)`. -/
theorem negacyclicIntCast_monomialXInv (Q N j : ℕ) :
    negacyclicIntCast Q N (monomialXInv ℤ N j) = monomialXInv (ZMod Q) N j := by
  simpa only [monomialXInv_eq] using negacyclicIntCast_monomialX Q N (2 * N - j % (2 * N))

/-- Infinity-norm bound `|e|_∞ ≤ B` on an integer polynomial `e ∈ R = ℤ[X]/(X^N + 1)`. -/
def PolyNoiseBound {N : ℕ} (e : Negacyclic ℤ N) (B : ℕ) : Prop :=
  ∀ i : Fin N, |e.coeffs i| ≤ B

/-- Characterization of `PolyNoiseBound` in terms of polynomial coefficients. -/
theorem polyNoiseBound_iff {N : ℕ} {e : Negacyclic ℤ N} {B : ℕ} :
    PolyNoiseBound e B ↔ ∀ i : Fin N, |e.coeffs i| ≤ B := by
  rfl

/-- Zero polynomial satisfies every infinity-norm noise bound. -/
theorem polyNoiseBound_zero {N : ℕ} (B : ℕ) : PolyNoiseBound (0 : Negacyclic ℤ N) B := by
  intro i
  simp

/-- Monotonicity of `PolyNoiseBound` in the upper bound. -/
theorem polyNoiseBound_mono {N : ℕ} {e : Negacyclic ℤ N} {B₁ B₂ : ℕ}
    (h : PolyNoiseBound e B₁) (hB : B₁ ≤ B₂) : PolyNoiseBound e B₂ :=
  fun i => le_trans (h i) (Int.ofNat_le.mpr hB)

/-- Negation preserves the infinity-norm noise bound. -/
theorem polyNoiseBound_neg {N : ℕ} {e : Negacyclic ℤ N} {B : ℕ}
    (h : PolyNoiseBound e B) : PolyNoiseBound (-e) B := by
  intro i
  simpa only [Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg] using h i

/-- Triangle inequality for `PolyNoiseBound` under polynomial addition. -/
theorem polyNoiseBound_add {N : ℕ} {e₁ e₂ : Negacyclic ℤ N} {B₁ B₂ : ℕ}
    (h₁ : PolyNoiseBound e₁ B₁) (h₂ : PolyNoiseBound e₂ B₂) :
    PolyNoiseBound (e₁ + e₂) (B₁ + B₂) := by
  intro i
  calc |(e₁ + e₂).coeffs i|
      = |e₁.coeffs i + e₂.coeffs i| := rfl
    _ ≤ |e₁.coeffs i| + |e₂.coeffs i| := abs_add_le _ _
    _ ≤ (B₁ : ℤ) + (B₂ : ℤ) := add_le_add (h₁ i) (h₂ i)
    _ = ((B₁ + B₂ : ℕ) : ℤ) := by push_cast; rfl

/-- Triangle inequality for `PolyNoiseBound` under polynomial subtraction. -/
theorem polyNoiseBound_sub {N : ℕ} {e₁ e₂ : Negacyclic ℤ N} {B₁ B₂ : ℕ}
    (h₁ : PolyNoiseBound e₁ B₁) (h₂ : PolyNoiseBound e₂ B₂) :
    PolyNoiseBound (e₁ - e₂) (B₁ + B₂) := by
  rw [sub_eq_add_neg]
  exact polyNoiseBound_add h₁ (polyNoiseBound_neg h₂)

/-- Product infinity-norm bound in `R = ℤ[X]/(X^N + 1)`: `|a · b|_∞ ≤ N · B₁ · B₂`. -/
theorem polyNoiseBound_mul {N : ℕ} {a b : Negacyclic ℤ N} {B₁ B₂ : ℕ}
    (ha : PolyNoiseBound a B₁) (hb : PolyNoiseBound b B₂) :
    PolyNoiseBound (a * b) (N * B₁ * B₂) := by
  intro i
  have h := Cslib.abs_negacyclicMul_le ha hb i
  simpa only [Negacyclic.coeffs_mul, Nat.cast_mul] using h

/-- Triangle inequality for `PolyNoiseBound` over finite sums. -/
theorem polyNoiseBound_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Negacyclic ℤ N)
    (B : ι → ℕ) (hf : ∀ x ∈ s, PolyNoiseBound (f x) (B x)) :
    PolyNoiseBound (∑ x ∈ s, f x) (∑ x ∈ s, B x) := by
  intro i
  rw [Negacyclic.coeffs_sum, Finset.sum_apply, Nat.cast_sum]
  exact le_trans (Finset.abs_sum_le_sum_abs _ _)
    (Finset.sum_le_sum fun x hx => hf x hx i)

/-! ### LWE ciphertexts (Section 2.2.1, `eq:LWE`) -/

/-- An LWE ciphertext `[a, b] ∈ ℤ_q^n × ℤ_q` (`eq:LWE`, `main.tex:120-124`). -/
@[ext]
structure LWECiphertext (q n : ℕ) where
  /-- Uniform mask vector `a ∈ ℤ_q^n`. -/
  a : Fin n → ZMod q
  /-- Masked noisy scaled plaintext `b ∈ ℤ_q`. -/
  b : ZMod q

namespace LWECiphertext

instance (q n : ℕ) : Zero (LWECiphertext q n) := ⟨⟨0, 0⟩⟩
instance (q n : ℕ) : Add (LWECiphertext q n) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance (q n : ℕ) : Neg (LWECiphertext q n) := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance (q n : ℕ) : Sub (LWECiphertext q n) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩

@[simp] theorem zero_a (q n : ℕ) : (0 : LWECiphertext q n).a = 0 := rfl
@[simp] theorem zero_b (q n : ℕ) : (0 : LWECiphertext q n).b = 0 := rfl
@[simp] theorem add_a {q n : ℕ} (x y : LWECiphertext q n) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b {q n : ℕ} (x y : LWECiphertext q n) : (x + y).b = x.b + y.b := rfl
@[simp] theorem neg_a {q n : ℕ} (x : LWECiphertext q n) : (-x).a = -x.a := rfl
@[simp] theorem neg_b {q n : ℕ} (x : LWECiphertext q n) : (-x).b = -x.b := rfl
@[simp] theorem sub_a {q n : ℕ} (x y : LWECiphertext q n) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b {q n : ℕ} (x y : LWECiphertext q n) : (x - y).b = x.b - y.b := rfl

instance (q n : ℕ) : AddCommGroup (LWECiphertext q n) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]

end LWECiphertext

/-- The LWE decryption phase `b - a · s ∈ ℤ_q`. -/
def lwePhase {q n : ℕ} (s : Fin n → ZMod q) (ct : LWECiphertext q n) : ZMod q :=
  ct.b - dotProduct ct.a s

/-- Expansion of `lwePhase` into `b - a · s`. -/
theorem lwePhase_eq {q n : ℕ} (s : Fin n → ZMod q) (ct : LWECiphertext q n) :
    lwePhase s ct = ct.b - dotProduct ct.a s := by
  rfl

@[simp]
theorem lwePhase_zero {q n : ℕ} (s : Fin n → ZMod q) :
    lwePhase s (0 : LWECiphertext q n) = 0 := by
  simp [lwePhase]

@[simp]
theorem lwePhase_add {q n : ℕ} (s : Fin n → ZMod q) (ct₁ ct₂ : LWECiphertext q n) :
    lwePhase s (ct₁ + ct₂) = lwePhase s ct₁ + lwePhase s ct₂ := by
  simp only [lwePhase, LWECiphertext.add_a, LWECiphertext.add_b, add_dotProduct]
  ring

@[simp]
theorem lwePhase_neg {q n : ℕ} (s : Fin n → ZMod q) (ct : LWECiphertext q n) :
    lwePhase s (-ct) = -lwePhase s ct := by
  simp only [lwePhase, LWECiphertext.neg_a, LWECiphertext.neg_b, neg_dotProduct]
  ring

@[simp]
theorem lwePhase_sub {q n : ℕ} (s : Fin n → ZMod q) (ct₁ ct₂ : LWECiphertext q n) :
    lwePhase s (ct₁ - ct₂) = lwePhase s ct₁ - lwePhase s ct₂ := by
  simp only [lwePhase, LWECiphertext.sub_a, LWECiphertext.sub_b, sub_dotProduct]
  ring

/-- LWE encryption `LWE_s^{q/t}(m) = [a, a · s + e + m · (q / t) mod q]` (`eq:LWE`). -/
def lweEncrypt (q t n : ℕ) (s a : Fin n → ZMod q) (e : ℤ) (m : ZMod t) : LWECiphertext q n :=
  ⟨a, dotProduct a s + (e : ZMod q) + ((m.val * (q / t) : ℕ) : ZMod q)⟩

@[simp]
theorem lwePhase_lweEncrypt (q t n : ℕ) (s a : Fin n → ZMod q) (e : ℤ) (m : ZMod t) :
    lwePhase s (lweEncrypt q t n s a e m) = (e : ZMod q) + ((m.val * (q / t) : ℕ) : ZMod q) := by
  simp only [lwePhase, lweEncrypt]
  ring

/-- LWE decryption `⌊(b - a · s) · t / q⌉ mod t`, implemented via `ZMod.modulusSwitch`. -/
def lweDecrypt (t : ℕ) {q n : ℕ} (s : Fin n → ZMod q) (ct : LWECiphertext q n) : ZMod t :=
  ZMod.modulusSwitch t (lwePhase s ct)

/-- Formula relating `lweDecrypt` to `ZMod.modulusSwitch` of `lwePhase`. -/
theorem lweDecrypt_eq (t : ℕ) {q n : ℕ} (s : Fin n → ZMod q) (ct : LWECiphertext q n) :
    lweDecrypt t s ct = ZMod.modulusSwitch t (lwePhase s ct) := by
  rfl

/-- Predicate asserting that `ct` is an LWE encryption of `m ∈ ℤ_t` with integer noise `e`. -/
def IsLWEEnc (q t n : ℕ) (s : Fin n → ZMod q) (m : ZMod t) (e : ℤ)
    (ct : LWECiphertext q n) : Prop :=
  lwePhase s ct = (e : ZMod q) + ((m.val * (q / t) : ℕ) : ZMod q)

/-- Characterization of `IsLWEEnc` via the LWE decryption phase. -/
theorem isLWEEnc_iff (q t n : ℕ) (s : Fin n → ZMod q) (m : ZMod t) (e : ℤ)
    (ct : LWECiphertext q n) :
    IsLWEEnc q t n s m e ct ↔ lwePhase s ct = (e : ZMod q) + ((m.val * (q / t) : ℕ) : ZMod q) := by
  rfl

/-- Fresh `lweEncrypt` satisfies `IsLWEEnc`. -/
theorem isLWEEnc_lweEncrypt (q t n : ℕ) (s a : Fin n → ZMod q) (e : ℤ) (m : ZMod t) :
    IsLWEEnc q t n s m e (lweEncrypt q t n s a e m) :=
  lwePhase_lweEncrypt q t n s a e m

/-! ### RLWE ciphertexts (Section 2.2.2, `eq:RLWE`) -/

/-- An RLWE ciphertext `[a, b] ∈ R_Q × R_Q` over `R_Q = ℤ_Q[X]/(X^N + 1)` (`eq:RLWE`). -/
@[ext]
structure RLWECiphertext (Q N : ℕ) where
  /-- Mask polynomial `a ∈ R_Q`. -/
  a : Negacyclic (ZMod Q) N
  /-- Body polynomial `b ∈ R_Q`. -/
  b : Negacyclic (ZMod Q) N

namespace RLWECiphertext

instance (Q N : ℕ) : Zero (RLWECiphertext Q N) := ⟨⟨0, 0⟩⟩
instance (Q N : ℕ) : Add (RLWECiphertext Q N) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance (Q N : ℕ) : Neg (RLWECiphertext Q N) := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance (Q N : ℕ) : Sub (RLWECiphertext Q N) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance (Q N : ℕ) : SMul (Negacyclic (ZMod Q) N) (RLWECiphertext Q N) :=
  ⟨fun p ct => ⟨p * ct.a, p * ct.b⟩⟩

@[simp] theorem zero_a (Q N : ℕ) : (0 : RLWECiphertext Q N).a = 0 := rfl
@[simp] theorem zero_b (Q N : ℕ) : (0 : RLWECiphertext Q N).b = 0 := rfl
@[simp] theorem add_a {Q N : ℕ} (x y : RLWECiphertext Q N) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b {Q N : ℕ} (x y : RLWECiphertext Q N) : (x + y).b = x.b + y.b := rfl
@[simp] theorem neg_a {Q N : ℕ} (x : RLWECiphertext Q N) : (-x).a = -x.a := rfl
@[simp] theorem neg_b {Q N : ℕ} (x : RLWECiphertext Q N) : (-x).b = -x.b := rfl
@[simp] theorem sub_a {Q N : ℕ} (x y : RLWECiphertext Q N) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b {Q N : ℕ} (x y : RLWECiphertext Q N) : (x - y).b = x.b - y.b := rfl
@[simp] theorem smul_a {Q N : ℕ} (p : Negacyclic (ZMod Q) N) (x : RLWECiphertext Q N) :
    (p • x).a = p * x.a := rfl
@[simp] theorem smul_b {Q N : ℕ} (p : Negacyclic (ZMod Q) N) (x : RLWECiphertext Q N) :
    (p • x).b = p * x.b := rfl

instance (Q N : ℕ) : AddCommGroup (RLWECiphertext Q N) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]

instance (Q N : ℕ) : Module (Negacyclic (ZMod Q) N) (RLWECiphertext Q N) where
  one_smul x := by ext <;> simp
  mul_smul p q x := by ext <;> simp [mul_assoc]
  smul_zero p := by ext <;> simp
  smul_add p x y := by ext <;> simp [mul_add]
  add_smul p q x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

@[simp]
theorem sum_a {Q N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → RLWECiphertext Q N) :
    (∑ i ∈ s, f i).a = ∑ i ∈ s, (f i).a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

@[simp]
theorem sum_b {Q N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → RLWECiphertext Q N) :
    (∑ i ∈ s, f i).b = ∑ i ∈ s, (f i).b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

end RLWECiphertext

/-- The RLWE decryption phase `b - a · z ∈ R_Q`. -/
def rlwePhase {Q N : ℕ} (z : Negacyclic (ZMod Q) N) (ct : RLWECiphertext Q N) :
    Negacyclic (ZMod Q) N :=
  ct.b - ct.a * z

/-- Expansion of `rlwePhase` into `b - a · z`. -/
theorem rlwePhase_eq {Q N : ℕ} (z : Negacyclic (ZMod Q) N) (ct : RLWECiphertext Q N) :
    rlwePhase z ct = ct.b - ct.a * z := by
  rfl

@[simp]
theorem rlwePhase_zero {Q N : ℕ} (z : Negacyclic (ZMod Q) N) :
    rlwePhase z (0 : RLWECiphertext Q N) = 0 := by
  simp [rlwePhase]

@[simp]
theorem rlwePhase_add {Q N : ℕ} (z : Negacyclic (ZMod Q) N) (ct₁ ct₂ : RLWECiphertext Q N) :
    rlwePhase z (ct₁ + ct₂) = rlwePhase z ct₁ + rlwePhase z ct₂ := by
  simp only [rlwePhase, RLWECiphertext.add_a, RLWECiphertext.add_b]
  ring

@[simp]
theorem rlwePhase_neg {Q N : ℕ} (z : Negacyclic (ZMod Q) N) (ct : RLWECiphertext Q N) :
    rlwePhase z (-ct) = -rlwePhase z ct := by
  simp only [rlwePhase, RLWECiphertext.neg_a, RLWECiphertext.neg_b]
  ring

@[simp]
theorem rlwePhase_sub {Q N : ℕ} (z : Negacyclic (ZMod Q) N) (ct₁ ct₂ : RLWECiphertext Q N) :
    rlwePhase z (ct₁ - ct₂) = rlwePhase z ct₁ - rlwePhase z ct₂ := by
  simp only [rlwePhase, RLWECiphertext.sub_a, RLWECiphertext.sub_b]
  ring

@[simp]
theorem rlwePhase_smul {Q N : ℕ} (z p : Negacyclic (ZMod Q) N) (ct : RLWECiphertext Q N) :
    rlwePhase z (p • ct) = p * rlwePhase z ct := by
  simp only [rlwePhase, RLWECiphertext.smul_a, RLWECiphertext.smul_b]
  ring

@[simp]
theorem rlwePhase_sum {Q N : ℕ} {ι : Type*} (z : Negacyclic (ZMod Q) N) (s : Finset ι)
    (f : ι → RLWECiphertext Q N) :
    rlwePhase z (∑ i ∈ s, f i) = ∑ i ∈ s, rlwePhase z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

/-- Scaled RLWE encryption `RLWE_z^{Q/T}(m) = [a, a · z + e + m · (Q / T)]` (`eq:RLWE`). -/
def rlweEncrypt (Q T N : ℕ) (z a : Negacyclic (ZMod Q) N) (e : Negacyclic ℤ N)
    (m : Negacyclic (ZMod T) N) : RLWECiphertext Q N :=
  ⟨a, a * z + negacyclicIntCast Q N e + scalePoly Q T N m⟩

/-- Unscaled RLWE encryption `RLWE_z(m) = [a, a · z + e + m]` with message in `R_Q`. -/
def rlweEncryptRaw (Q N : ℕ) (z a : Negacyclic (ZMod Q) N) (e : Negacyclic ℤ N)
    (m : Negacyclic (ZMod Q) N) : RLWECiphertext Q N :=
  ⟨a, a * z + negacyclicIntCast Q N e + m⟩

/-- Trivial (noiseless) RLWE encryption `[0, m]` of a known polynomial `m ∈ R_Q`. -/
def rlweTrivial {Q N : ℕ} (m : Negacyclic (ZMod Q) N) : RLWECiphertext Q N :=
  ⟨0, m⟩

@[simp]
theorem rlweTrivial_a {Q N : ℕ} (m : Negacyclic (ZMod Q) N) : (rlweTrivial m).a = 0 := by
  rfl

@[simp]
theorem rlweTrivial_b {Q N : ℕ} (m : Negacyclic (ZMod Q) N) : (rlweTrivial m).b = m := by
  rfl

@[simp]
theorem rlwePhase_rlweEncrypt (Q T N : ℕ) (z a : Negacyclic (ZMod Q) N) (e : Negacyclic ℤ N)
    (m : Negacyclic (ZMod T) N) :
    rlwePhase z (rlweEncrypt Q T N z a e m) = negacyclicIntCast Q N e + scalePoly Q T N m := by
  simp only [rlwePhase, rlweEncrypt]
  ring

@[simp]
theorem rlwePhase_rlweEncryptRaw (Q N : ℕ) (z a : Negacyclic (ZMod Q) N) (e : Negacyclic ℤ N)
    (m : Negacyclic (ZMod Q) N) :
    rlwePhase z (rlweEncryptRaw Q N z a e m) = negacyclicIntCast Q N e + m := by
  simp only [rlwePhase, rlweEncryptRaw]
  ring

@[simp]
theorem rlwePhase_rlweTrivial {Q N : ℕ} (z m : Negacyclic (ZMod Q) N) :
    rlwePhase z (rlweTrivial m) = m := by
  simp [rlwePhase, rlweTrivial]

/-- Coefficientwise RLWE decryption `⌊(b - a · z) · T / Q⌉ mod T`. -/
def rlweDecrypt (T : ℕ) {Q N : ℕ} (z : Negacyclic (ZMod Q) N) (ct : RLWECiphertext Q N) :
    Negacyclic (ZMod T) N :=
  Negacyclic.ofCoeffs fun i => ZMod.modulusSwitch T ((rlwePhase z ct).coeffs i)

/-- Coefficient formula for `rlweDecrypt`. -/
theorem rlweDecrypt_coeffs (T : ℕ) {Q N : ℕ} (z : Negacyclic (ZMod Q) N)
    (ct : RLWECiphertext Q N) (i : Fin N) :
    (rlweDecrypt T z ct).coeffs i = ZMod.modulusSwitch T ((rlwePhase z ct).coeffs i) := by
  rfl

/-- Predicate asserting that `ct` is a scaled RLWE encryption of `m ∈ R_T` with noise `e`. -/
def IsRLWEEnc (Q T N : ℕ) (z : Negacyclic (ZMod Q) N) (m : Negacyclic (ZMod T) N)
    (e : Negacyclic ℤ N) (ct : RLWECiphertext Q N) : Prop :=
  rlwePhase z ct = negacyclicIntCast Q N e + scalePoly Q T N m

/-- Characterization of `IsRLWEEnc` via the RLWE decryption phase. -/
theorem isRLWEEnc_iff (Q T N : ℕ) (z : Negacyclic (ZMod Q) N) (m : Negacyclic (ZMod T) N)
    (e : Negacyclic ℤ N) (ct : RLWECiphertext Q N) :
    IsRLWEEnc Q T N z m e ct ↔ rlwePhase z ct = negacyclicIntCast Q N e + scalePoly Q T N m := by
  rfl

/-- Predicate asserting that `ct` is an unscaled RLWE encryption of `m ∈ R_Q` with noise `e`. -/
def IsRLWEEncRaw (Q N : ℕ) (z : Negacyclic (ZMod Q) N) (m : Negacyclic (ZMod Q) N)
    (e : Negacyclic ℤ N) (ct : RLWECiphertext Q N) : Prop :=
  rlwePhase z ct = negacyclicIntCast Q N e + m

/-- Characterization of `IsRLWEEncRaw` via the RLWE decryption phase. -/
theorem isRLWEEncRaw_iff (Q N : ℕ) (z : Negacyclic (ZMod Q) N) (m : Negacyclic (ZMod Q) N)
    (e : Negacyclic ℤ N) (ct : RLWECiphertext Q N) :
    IsRLWEEncRaw Q N z m e ct ↔ rlwePhase z ct = negacyclicIntCast Q N e + m := by
  rfl

/-- Fresh `rlweEncrypt` satisfies `IsRLWEEnc`. -/
theorem isRLWEEnc_rlweEncrypt (Q T N : ℕ) (z a : Negacyclic (ZMod Q) N) (e : Negacyclic ℤ N)
    (m : Negacyclic (ZMod T) N) :
    IsRLWEEnc Q T N z m e (rlweEncrypt Q T N z a e m) :=
  rlwePhase_rlweEncrypt Q T N z a e m

/-- Fresh `rlweEncryptRaw` satisfies `IsRLWEEncRaw`. -/
theorem isRLWEEncRaw_rlweEncryptRaw (Q N : ℕ) (z a : Negacyclic (ZMod Q) N) (e : Negacyclic ℤ N)
    (m : Negacyclic (ZMod Q) N) :
    IsRLWEEncRaw Q N z m e (rlweEncryptRaw Q N z a e m) :=
  rlwePhase_rlweEncryptRaw Q N z a e m

/-! ### RLWE-to-LWE sample extraction (Appendix A, `eq:RLWE2LWE`) -/

/-- Extract the coefficient at index `k : Fin N` of an RLWE ciphertext as an LWE ciphertext
under the same secret key `z.coeffs` (`eq:RLWE2LWE`, `main.tex:578-586`). -/
def rlweToLWEAt {Q N : ℕ} (k : Fin N) (ct : RLWECiphertext Q N) : LWECiphertext Q N :=
  ⟨fun i => rotMatrix ct.a.coeffs k i, ct.b.coeffs k⟩

@[simp]
theorem rlweToLWEAt_a {Q N : ℕ} (k : Fin N) (ct : RLWECiphertext Q N) (i : Fin N) :
    (rlweToLWEAt k ct).a i = rotMatrix ct.a.coeffs k i := by
  rfl

@[simp]
theorem rlweToLWEAt_b {Q N : ℕ} (k : Fin N) (ct : RLWECiphertext Q N) :
    (rlweToLWEAt k ct).b = ct.b.coeffs k := by
  rfl

/-- Extract the constant coefficient (`k = 0`) of an RLWE ciphertext as an LWE ciphertext:
`a_LWE = [a[0], -a[N-1], -a[N-2], ..., -a[1]]` and `b_LWE = b[0]` (`eq:RLWE2LWE`). -/
def rlweToLWE {Q N : ℕ} (hN : 0 < N) (ct : RLWECiphertext Q N) : LWECiphertext Q N :=
  rlweToLWEAt ⟨0, hN⟩ ct

/-- `rlweToLWE` is sample extraction at index `0`. -/
theorem rlweToLWE_eq {Q N : ℕ} (hN : 0 < N) (ct : RLWECiphertext Q N) :
    rlweToLWE hN ct = rlweToLWEAt ⟨0, hN⟩ ct := by
  rfl

/-! ### Base-`B` gadget decomposition, `RLWE'`, and `RGSW` (Section 2.2.4) -/

/-- Predicate asserting that `d : Fin dc → Negacyclic ℤ N` is a base-`B` gadget decomposition of
`p ∈ R_Q`, i.e., `∑ i, B^i · d[i] = p` in `R_Q`. Note that `main.tex:156` and `main.tex:232`
omit the radix weight `B^i`; see `README.md` (`## Formalization Notes`). -/
def IsGadgetDecomp (Q N B dc : ℕ) (p : Negacyclic (ZMod Q) N)
    (d : Fin dc → Negacyclic ℤ N) : Prop :=
  ∑ i : Fin dc, constPoly N ((B ^ i.val : ℕ) : ZMod Q) * negacyclicIntCast Q N (d i) = p

/-- Characterization of `IsGadgetDecomp`. -/
theorem isGadgetDecomp_iff (Q N B dc : ℕ) (p : Negacyclic (ZMod Q) N)
    (d : Fin dc → Negacyclic ℤ N) :
    IsGadgetDecomp Q N B dc p d ↔
      ∑ i : Fin dc, constPoly N ((B ^ i.val : ℕ) : ZMod Q) * negacyclicIntCast Q N (d i) = p := by
  rfl

/-- Canonical unsigned base-`B` digit decomposition of a polynomial `p ∈ R_Q` into `dc` integer
polynomials with coefficients in `[0, B - 1]`. -/
def gadgetDecomp (Q N B dc : ℕ) (p : Negacyclic (ZMod Q) N) (i : Fin dc) : Negacyclic ℤ N :=
  Negacyclic.ofCoeffs fun j => (((p.coeffs j).val / B ^ i.val) % B : ℕ)

@[simp]
theorem gadgetDecomp_coeffs (Q N B dc : ℕ) (p : Negacyclic (ZMod Q) N) (i : Fin dc) (j : Fin N) :
    (gadgetDecomp Q N B dc p i).coeffs j = (((p.coeffs j).val / B ^ i.val) % B : ℕ) := by
  rfl

/-- An `RLWE'` gadget ciphertext vector of length `dc` (`eq:RLWEPrime`, `main.tex:151`). -/
abbrev RLWEPrime (Q N dc : ℕ) : Type := Fin dc → RLWECiphertext Q N

/-- Predicate asserting that `v` is an `RLWE'_z(m)` gadget encryption of `m ∈ R_Q` under base `B`
with component noise polynomials `e : Fin dc → Negacyclic ℤ N` (`eq:RLWEPrime`). -/
def IsRLWEPrimeEnc (Q N B dc : ℕ) (z m : Negacyclic (ZMod Q) N)
    (e : Fin dc → Negacyclic ℤ N) (v : RLWEPrime Q N dc) : Prop :=
  ∀ i : Fin dc, IsRLWEEncRaw Q N z (constPoly N ((B ^ i.val : ℕ) : ZMod Q) * m) (e i) (v i)

/-- Characterization of `IsRLWEPrimeEnc`. -/
theorem isRLWEPrimeEnc_iff (Q N B dc : ℕ) (z m : Negacyclic (ZMod Q) N)
    (e : Fin dc → Negacyclic ℤ N) (v : RLWEPrime Q N dc) :
    IsRLWEPrimeEnc Q N B dc z m e v ↔
      ∀ i : Fin dc,
        IsRLWEEncRaw Q N z (constPoly N ((B ^ i.val : ℕ) : ZMod Q) * m) (e i) (v i) := by
  rfl

/-- An RGSW ciphertext `[RLWE'_z(-z · m), RLWE'_z(m)]` (`eq:RGSW`, `main.tex:146`). -/
@[ext]
structure RGSWCiphertext (Q N dc : ℕ) where
  /-- First column encrypting `(-z) · m` scaled by gadget powers `B^i`. -/
  col0 : RLWEPrime Q N dc
  /-- Second column encrypting `m` scaled by gadget powers `B^i`. -/
  col1 : RLWEPrime Q N dc

/-- Predicate asserting that `C` is a valid `RGSW_z(m)` encryption of `m ∈ R_Q` under base `B`
with noise vectors `e₀, e₁ : Fin dc → Negacyclic ℤ N` (`eq:RGSW`). -/
def IsRGSWEnc (Q N B dc : ℕ) (z m : Negacyclic (ZMod Q) N)
    (e₀ e₁ : Fin dc → Negacyclic ℤ N) (C : RGSWCiphertext Q N dc) : Prop :=
  IsRLWEPrimeEnc Q N B dc z (-(z * m)) e₀ C.col0 ∧
  IsRLWEPrimeEnc Q N B dc z m e₁ C.col1

/-- Characterization of `IsRGSWEnc`. -/
theorem isRGSWEnc_iff (Q N B dc : ℕ) (z m : Negacyclic (ZMod Q) N)
    (e₀ e₁ : Fin dc → Negacyclic ℤ N) (C : RGSWCiphertext Q N dc) :
    IsRGSWEnc Q N B dc z m e₀ e₁ C ↔
      IsRLWEPrimeEnc Q N B dc z (-(z * m)) e₀ C.col0 ∧
      IsRLWEPrimeEnc Q N B dc z m e₁ C.col1 := by
  rfl

/-- External product `RLWE ⊗ RGSW` using explicit decompositions `a', b'` of `ct.a, ct.b`
(`eq:RLWEtimesRGSW`, `main.tex:160`). -/
def rlweMulRGSWWithDecomp {Q N dc : ℕ} (a' b' : Fin dc → Negacyclic ℤ N)
    (C : RGSWCiphertext Q N dc) : RLWECiphertext Q N :=
  (∑ i : Fin dc, negacyclicIntCast Q N (a' i) • C.col0 i) +
  (∑ i : Fin dc, negacyclicIntCast Q N (b' i) • C.col1 i)

/-- Explicit sum formula for `rlweMulRGSWWithDecomp`. -/
theorem rlweMulRGSWWithDecomp_eq {Q N dc : ℕ} (a' b' : Fin dc → Negacyclic ℤ N)
    (C : RGSWCiphertext Q N dc) :
    rlweMulRGSWWithDecomp a' b' C =
      (∑ i : Fin dc, negacyclicIntCast Q N (a' i) • C.col0 i) +
      (∑ i : Fin dc, negacyclicIntCast Q N (b' i) • C.col1 i) := by
  rfl

/-- External product `RLWE ⊗ RGSW` using canonical base-`B` gadget decomposition
(`eq:RLWEtimesRGSW`, `main.tex:160`). -/
def rlweMulRGSW {Q N dc : ℕ} (B : ℕ) (ct : RLWECiphertext Q N)
    (C : RGSWCiphertext Q N dc) : RLWECiphertext Q N :=
  rlweMulRGSWWithDecomp (gadgetDecomp Q N B dc ct.a) (gadgetDecomp Q N B dc ct.b) C

/-- `rlweMulRGSW` instantiates `rlweMulRGSWWithDecomp` with `gadgetDecomp`. -/
theorem rlweMulRGSW_eq {Q N dc : ℕ} (B : ℕ) (ct : RLWECiphertext Q N)
    (C : RGSWCiphertext Q N dc) :
    rlweMulRGSW B ct C =
      rlweMulRGSWWithDecomp (gadgetDecomp Q N B dc ct.a) (gadgetDecomp Q N B dc ct.b) C := by
  rfl

/-! ### Augmented TFHE subroutines: CMUX, BlindRotate, and RLWE Key Switch (Section 2.4) -/

/-- Homomorphic multiplexer `CMUX(C, ct₀, ct₁) = (ct₁ - ct₀) ⊗ C + ct₀`
(`eq:CMUX`, `main.tex:190-195`). -/
def cmux {Q N dc : ℕ} (B : ℕ) (C : RGSWCiphertext Q N dc)
    (ct₀ ct₁ : RLWECiphertext Q N) : RLWECiphertext Q N :=
  rlweMulRGSW B (ct₁ - ct₀) C + ct₀

/-- Formula for `cmux` in terms of `rlweMulRGSW`. -/
theorem cmux_eq {Q N dc : ℕ} (B : ℕ) (C : RGSWCiphertext Q N dc)
    (ct₀ ct₁ : RLWECiphertext Q N) :
    cmux B C ct₀ ct₁ = rlweMulRGSW B (ct₁ - ct₀) C + ct₀ := by
  rfl

/-- Homomorphic blind rotation `BlindRotate(C, ct, j) = CMUX(C, ct, X^(-j) · ct)`
(`eq:blindrotate`, `main.tex:203-208`). -/
def blindRotate {Q N dc : ℕ} (B : ℕ) (C : RGSWCiphertext Q N dc)
    (ct : RLWECiphertext Q N) (j : ℕ) : RLWECiphertext Q N :=
  cmux B C ct (monomialXInv (ZMod Q) N j • ct)

/-- Formula for `blindRotate` in terms of `cmux` and `monomialXInv`. -/
theorem blindRotate_eq {Q N dc : ℕ} (B : ℕ) (C : RGSWCiphertext Q N dc)
    (ct : RLWECiphertext Q N) (j : ℕ) :
    blindRotate B C ct j = cmux B C ct (monomialXInv (ZMod Q) N j • ct) := by
  rfl

/-- An RLWE key-switching key from secret `z₁` to secret `z₂` is an `RLWE'_{z₂}(z₁)` vector
(`eq:KSvector`, `main.tex:228`). -/
abbrev RLWEKeySwitchKey (Q N dc : ℕ) : Type := RLWEPrime Q N dc

/-- Predicate asserting `ksk` is a valid key-switching key from `z₁` to `z₂` under base `B_KS`
(`eq:KSvector`, `main.tex:228`). -/
def IsRLWEKeySwitchKey (Q N B_KS dc : ℕ) (z₁ z₂ : Negacyclic (ZMod Q) N)
    (e : Fin dc → Negacyclic ℤ N) (ksk : RLWEKeySwitchKey Q N dc) : Prop :=
  IsRLWEPrimeEnc Q N B_KS dc z₂ z₁ e ksk

/-- Characterization of `IsRLWEKeySwitchKey`. -/
theorem isRLWEKeySwitchKey_iff (Q N B_KS dc : ℕ) (z₁ z₂ : Negacyclic (ZMod Q) N)
    (e : Fin dc → Negacyclic ℤ N) (ksk : RLWEKeySwitchKey Q N dc) :
    IsRLWEKeySwitchKey Q N B_KS dc z₁ z₂ e ksk ↔ IsRLWEPrimeEnc Q N B_KS dc z₂ z₁ e ksk := by
  rfl

/-- RLWE key switch with explicit decomposition `a'` of `ct.a` (`eq:KS`, `main.tex:234`). -/
def rlweKeySwitchWithDecomp {Q N dc : ℕ} (a' : Fin dc → Negacyclic ℤ N)
    (ksk : RLWEKeySwitchKey Q N dc) (ct : RLWECiphertext Q N) : RLWECiphertext Q N :=
  rlweTrivial ct.b - ∑ j : Fin dc, negacyclicIntCast Q N (a' j) • ksk j

/-- Explicit sum formula for `rlweKeySwitchWithDecomp`. -/
theorem rlweKeySwitchWithDecomp_eq {Q N dc : ℕ} (a' : Fin dc → Negacyclic ℤ N)
    (ksk : RLWEKeySwitchKey Q N dc) (ct : RLWECiphertext Q N) :
    rlweKeySwitchWithDecomp a' ksk ct =
      rlweTrivial ct.b - ∑ j : Fin dc, negacyclicIntCast Q N (a' j) • ksk j := by
  rfl

/-- RLWE key switch using canonical base-`B_KS` decomposition (`eq:KS`, `main.tex:234`). -/
def rlweKeySwitch {Q N dc : ℕ} (B_KS : ℕ) (ksk : RLWEKeySwitchKey Q N dc)
    (ct : RLWECiphertext Q N) : RLWECiphertext Q N :=
  rlweKeySwitchWithDecomp (gadgetDecomp Q N B_KS dc ct.a) ksk ct

/-- `rlweKeySwitch` instantiates `rlweKeySwitchWithDecomp` with `gadgetDecomp`. -/
theorem rlweKeySwitch_eq {Q N dc : ℕ} (B_KS : ℕ) (ksk : RLWEKeySwitchKey Q N dc)
    (ct : RLWECiphertext Q N) :
    rlweKeySwitch B_KS ksk ct = rlweKeySwitchWithDecomp (gadgetDecomp Q N B_KS dc ct.a) ksk ct := by
  rfl

end Papers.arxiv_2204_11334
