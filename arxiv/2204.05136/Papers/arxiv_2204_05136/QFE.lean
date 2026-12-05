module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajwal Panzade, Daniel Takabi, "SoK:
   Privacy Preserving Machine Learning using Functional Encryption: Opportunities and
   Challenges", arXiv:2204.05136, https://arxiv.org/abs/2204.05136, DOI:
   https://doi.org/10.1109/JIOT.2023.3338220. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Computational.Encryption.Functional
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul

/-!
# Section 2.2: Quadratic Functional Encryption (QFE)

This module formalizes the bilinear-pairing quadratic functional encryption scheme from Section 2.2
(`main.tex`, lines 374–439), proves its algebraic and
`Cslib.Crypto.FE.Correct` correctness (including exact bounded integer recovery when
`2 * n ^ 2 * B_f * B_x * B_y < q`), and records a counterexample to the literal subscript typo
`e(g₁^{a_i}, g₂^{b_i})^{f_{i,j}}` printed on lines 402 and 431 (where lines 407 and 415–425 use
`b_j`).

Following `CslibFrontier.Crypto.Computational.Pairing`, the cyclic groups `G₁`, `G₂`, `GT` of
prime order `q` are written additively as `ZMod q`-modules with generators `g₁`, `g₂`, `gT` and
bilinear pairing `e : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT` satisfying `e g₁ g₂ = gT`.

## Main definitions

* `Papers.«arxiv-2204.05136».vecPair`: vector pairing `∑ i, e (u i) (v i)` (`main.tex:376-378`).
* `Papers.«arxiv-2204.05136».InBox`, `Papers.«arxiv-2204.05136».InMatrixBox`,
  `Papers.«arxiv-2204.05136».QFEFunc`, `Papers.«arxiv-2204.05136».QFEMessage`,
  `Papers.«arxiv-2204.05136».qfeEvalInt`, `Papers.«arxiv-2204.05136».qfeEvalZMod`: the bounded
  bilinear function class `ℱ_{n, B_x, B_y, B_f}` (`main.tex:379-382`).
* `Papers.«arxiv-2204.05136».qfeA`, `Papers.«arxiv-2204.05136».qfeB`,
  `Papers.«arxiv-2204.05136».qfeSetup`, `Papers.«arxiv-2204.05136».qfeEncrypt`,
  `Papers.«arxiv-2204.05136».qfeKeyDerivation`, `Papers.«arxiv-2204.05136».qfeDecryptGroup`,
  `Papers.«arxiv-2204.05136».qfeDecryptInt`, `Papers.«arxiv-2204.05136».qfeFE`,
  `Papers.«arxiv-2204.05136».qfeFEOfFamily`: the Section 2.2 QFE scheme (`main.tex:384-403`).
* `Papers.«arxiv-2204.05136».qfeDecryptLiteralTypo`: the literal `b_i` formula on `main.tex:402`.

## Main results

* `Papers.«arxiv-2204.05136».vecPair_smul_generator`: vector pairing identity (`main.tex:376-378`).
* `Papers.«arxiv-2204.05136».abs_qfeEvalInt_le`: output magnitude bound
  `|f(x, y)| ≤ n^2 * B_f * B_x * B_y`.
* `Papers.«arxiv-2204.05136».qfeDot_a_b`, `Papers.«arxiv-2204.05136».qfePairwise_eq`: pairwise
  cancellation `a_i · b_j = x_i y_j - γ s_i t_j` (`main.tex:405-427`).
* `Papers.«arxiv-2204.05136».qfeDecryptGroup_eq`, `Papers.«arxiv-2204.05136».qfeDecryptInt_eq_some`,
  `Papers.«arxiv-2204.05136».qfeFE_correct`, `Papers.«arxiv-2204.05136».qfeFEOfFamily_correct`:
  decryption correctness (`main.tex:428-437`).
* `Papers.«arxiv-2204.05136».qfeDecryptLiteralTypo_counterexample`: concrete counterexample
  showing the literal `b_i` subscript on `main.tex:402, 431` fails correctness.

## References

* P. Panzade and D. Takabi, *SoK: Privacy Preserving Machine Learning using Functional Encryption:
  Opportunities and Challenges*, arXiv:2204.05136, Section 2.2 (`main.tex:374-439`).
* C. E. Z. Baltico, D. Catalano, D. Fiore, and R. Gay, *Practical Functional Encryption for
  Quadratic Functions with Applications to Predicate Encryption*, CRYPTO 2017.
* T. Ryffel, E. Dufour-Sans, R. Gay, F. Bach, and D. Pointcheval, *Partially Encrypted Machine
  Learning using Functional Encryption*, arXiv:1905.10214, 2019.
-/

public section

namespace Papers.arxiv_2204_05136

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Vector pairing identity (`main.tex:376-378`) -/

/-- Componentwise pairing sum `∑ i : Fin m, e (u i) (v i)` corresponding to
`e(g₁^u, g₂^v) = ∏_{i=1}^m e(g₁^{u_i}, g₂^{v_i})` (`main.tex:376-378`). -/
@[expose] def vecPair {G₁ G₂ GT : Type} [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
    {q m : ℕ} [Module (ZMod q) G₁] [Module (ZMod q) G₂] [Module (ZMod q) GT]
    (e : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (u : Fin m → G₁) (v : Fin m → G₂) : GT :=
  ∑ i : Fin m, e (u i) (v i)

/-- **Vector pairing identity** (`main.tex:376-378`):
`e(g₁^u, g₂^v) = e(g₁, g₂)^{u · v}`. -/
theorem vecPair_smul_generator {G₁ G₂ GT : Type} [AddCommGroup G₁] [AddCommGroup G₂]
    [AddCommGroup GT] {q m : ℕ} [Module (ZMod q) G₁] [Module (ZMod q) G₂] [Module (ZMod q) GT]
    (e : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) {g₁ : G₁} {g₂ : G₂} {gT : GT}
    (he : e g₁ g₂ = gT) (u v : Fin m → ZMod q) :
    vecPair e (fun i => u i • g₁) (fun i => v i • g₂) = (dotProduct u v) • gT := by
  simp only [vecPair, dotProduct, map_smul, LinearMap.smul_apply, smul_smul, he,
    ← Finset.sum_smul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-! ### Bounded bilinear function class `ℱ_{n, B_x, B_y, B_f}` (`main.tex:379-382`) -/

/-- Every entry of integer vector `v : Fin n → ℤ` lies in `[-B, B]`. -/
@[expose] def InBox (n B : ℕ) (v : Fin n → ℤ) : Prop :=
  ∀ i : Fin n, |v i| ≤ (B : ℤ)

/-- Every entry of integer matrix `f : Fin n → Fin n → ℤ` lies in `[-B, B]`. -/
@[expose] def InMatrixBox (n B : ℕ) (f : Fin n → Fin n → ℤ) : Prop :=
  ∀ i j : Fin n, |f i j| ≤ (B : ℤ)

/-- An element `f ∈ ℱ_{n, B_x, B_y, B_f}` represented by its bounded coefficient matrix
`{f_{i,j} ∈ [-B_f, B_f]}_{i,j ∈ [n]}` (`main.tex:379-382`). -/
@[ext] structure QFEFunc (n B_f : ℕ) where
  /-- Matrix of integer coefficients `f_{i,j}`. -/
  coeff : Fin n → Fin n → ℤ
  /-- Coefficient magnitude bound `|f_{i,j}| ≤ B_f`. -/
  bound : InMatrixBox n B_f coeff

/-- A plaintext input `(x, y) ∈ [-B_x, B_x]^n × [-B_y, B_y]^n` (`main.tex:379`). -/
@[ext] structure QFEMessage (n B_x B_y : ℕ) where
  /-- First plaintext vector `x ∈ [-B_x, B_x]^n`. -/
  x : Fin n → ℤ
  /-- Second plaintext vector `y ∈ [-B_y, B_y]^n`. -/
  y : Fin n → ℤ
  /-- Coordinate bound on `x`. -/
  hx : InBox n B_x x
  /-- Coordinate bound on `y`. -/
  hy : InBox n B_y y

/-- The zero function in `QFEFunc n B_f`. -/
@[expose] def QFEFunc.zero (n B_f : ℕ) : QFEFunc n B_f where
  coeff := fun _ _ => 0
  bound := fun _ _ => by simp

/-- Integer bilinear evaluation `f(x, y) = ∑_{i, j ∈ [n]} f_{i,j} x_i y_j` (`main.tex:381`). -/
@[expose] def qfeEvalInt {n : ℕ} (f : Fin n → Fin n → ℤ) (x y : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, f i j * x i * y j

/-- Modular bilinear evaluation `f(x, y) = ∑_{i, j ∈ [n]} f_{i,j} x_i y_j` in `ZMod q`. -/
@[expose] def qfeEvalZMod {q n : ℕ} (f : Fin n → Fin n → ZMod q)
    (x y : Fin n → ZMod q) : ZMod q :=
  ∑ i : Fin n, ∑ j : Fin n, f i j * x i * y j

/-- Cast compatibility between `qfeEvalInt` and `qfeEvalZMod`. -/
theorem qfeEvalZMod_intCast {q n : ℕ} (f : Fin n → Fin n → ℤ) (x y : Fin n → ℤ) :
    ((qfeEvalInt f x y : ℤ) : ZMod q) =
      qfeEvalZMod (fun i j => (f i j : ZMod q))
        (fun i => (x i : ZMod q)) (fun j => (y j : ZMod q)) := by
  simp [qfeEvalInt, qfeEvalZMod]

/-- Every bilinear form vanishes identically when the right argument is zero. -/
theorem qfeEvalInt_zero_right {n : ℕ} (f : Fin n → Fin n → ℤ) (x : Fin n → ℤ) :
    qfeEvalInt f x (fun _ => 0) = 0 := by
  simp [qfeEvalInt]

/-- Evaluating an elementary matrix entry `(i₀, j₀)` with coefficient `c` in `ZMod q`. -/
theorem qfeEvalZMod_single {q n : ℕ} (i₀ j₀ : Fin n) (c : ZMod q) (x y : Fin n → ZMod q) :
    qfeEvalZMod (fun i j => if i = i₀ ∧ j = j₀ then c else 0) x y = c * x i₀ * y j₀ := by
  unfold qfeEvalZMod
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Magnitude bound for `ℱ_{n, B_x, B_y, B_f}`:
`|f(x, y)| ≤ n^2 * B_f * B_x * B_y`. -/
theorem abs_qfeEvalInt_le {n B_x B_y B_f : ℕ} (f : QFEFunc n B_f) (m : QFEMessage n B_x B_y) :
    |qfeEvalInt f.coeff m.x m.y| ≤ (n : ℤ) ^ 2 * B_f * B_x * B_y := by
  unfold qfeEvalInt
  calc |∑ i : Fin n, ∑ j : Fin n, f.coeff i j * m.x i * m.y j|
      ≤ ∑ i : Fin n, |∑ j : Fin n, f.coeff i j * m.x i * m.y j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |f.coeff i j * m.x i * m.y j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (B_f : ℤ) * B_x * B_y := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        have hf : |f.coeff i j| ≤ (B_f : ℤ) := f.bound i j
        have hx : |m.x i| ≤ (B_x : ℤ) := m.hx i
        have hy : |m.y j| ≤ (B_y : ℤ) := m.hy j
        have hfx : |f.coeff i j| * |m.x i| ≤ (B_f : ℤ) * B_x :=
          mul_le_mul hf hx (abs_nonneg _) (Nat.cast_nonneg _)
        exact mul_le_mul hfx hy (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = (n : ℤ) ^ 2 * B_f * B_x * B_y := by
        simp [sq]
        ring

/-- Injectivity of `ℤ → ZMod q` on `[-M, M]` whenever `2 * M < q`. -/
theorem intCast_inj_of_abs_le {q M : ℕ} {z₁ z₂ : ℤ}
    (h₁ : |z₁| ≤ (M : ℤ)) (h₂ : |z₂| ≤ (M : ℤ)) (hq : 2 * M < q)
    (heq : (z₁ : ZMod q) = (z₂ : ZMod q)) : z₁ = z₂ := by
  have hsub : ((z₁ - z₂ : ℤ) : ZMod q) = 0 := by
    rw [Int.cast_sub, heq, sub_self]
  have hdvd : (q : ℤ) ∣ z₁ - z₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z₁ - z₂) q).mp hsub
  have habs : |z₁ - z₂| < (q : ℤ) := by
    have h1 : |z₁ - z₂| ≤ |z₁| + |z₂| := abs_sub z₁ z₂
    have h2 : (2 * M : ℤ) < (q : ℤ) := by exact_mod_cast hq
    linarith
  have hzero : z₁ - z₂ = 0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
  exact sub_eq_zero.mp hzero

/-- The quadratic functionality `ℱ_{n, B_x, B_y, B_f}` packaged as a
`Cslib.Crypto.FE.Functionality`, with null identifier `QFEFunc.zero n B_f`. -/
@[expose] def qfeFunctionality (n B_x B_y B_f : ℕ) :
    FE.Functionality (QFEFunc n B_f) (QFEMessage n B_x B_y) ℤ where
  eval f m := some (qfeEvalInt f.coeff m.x m.y)
  null := QFEFunc.zero n B_f

/-! ### Section 2.2 QFE algorithms (`main.tex:384-403`) -/

/-- Exponent vector `a_i = (W⁻¹)ᵀ (x_i, γ s_i)ᵀ` (`main.tex:390-393`). -/
@[expose] def qfeA {q n : ℕ} (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q)) (γ : ZMod q)
    (s x : Fin n → ZMod q) (i : Fin n) : Fin 2 → ZMod q :=
  (↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod q)).transpose.mulVec ![x i, γ * s i]

/-- Coordinate expansion of `qfeA W γ s x i r`. -/
theorem qfeA_apply {q n : ℕ} (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q)) (γ : ZMod q)
    (s x : Fin n → ZMod q) (i : Fin n) (r : Fin 2) :
    qfeA W γ s x i r =
      (↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod q)) 0 r * x i +
        (↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod q)) 1 r * (γ * s i) := by
  simp [qfeA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Exponent vector `b_i = W (y_i, -t_i)ᵀ` (`main.tex:393-396`). -/
@[expose] def qfeB {q n : ℕ} (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q))
    (t y : Fin n → ZMod q) (j : Fin n) : Fin 2 → ZMod q :=
  (↑W : Matrix (Fin 2) (Fin 2) (ZMod q)).mulVec ![y j, -t j]

/-- **Pairwise exponent cancellation** (`main.tex:409-427`): for every `W ∈ GL₂(ZMod q)` and every
`i, j ∈ Fin n`, `a_i · b_j = x_i y_j - γ s_i t_j`. -/
theorem qfeDot_a_b {q n : ℕ} (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q)) (γ : ZMod q)
    (s t x y : Fin n → ZMod q) (i j : Fin n) :
    dotProduct (qfeA W γ s x i) (qfeB W t y j) = x i * y j - γ * s i * t j := by
  unfold qfeA qfeB
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  have hmul : (↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod q)) * (↑W : Matrix (Fin 2) (Fin 2) (ZMod q)) =
      1 := W.inv_mul
  rw [hmul, Matrix.vecMul_one]
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- Master public key `(g₁^s, g₂^t)` of Section 2.2 QFE (`main.tex:385`). -/
@[ext] structure QFEMPK (G₁ G₂ : Type*) (n : ℕ) where
  /-- Public vector `g₁^s ∈ G₁^n`. -/
  gs : Fin n → G₁
  /-- Public vector `g₂^t ∈ G₂^n`. -/
  gt : Fin n → G₂

/-- Master secret key `(s, t) ∈ (ZMod q)^n × (ZMod q)^n` of Section 2.2 QFE (`main.tex:385`). -/
@[ext] structure QFEMSK (q n : ℕ) where
  /-- Secret vector `s`. -/
  s : Fin n → ZMod q
  /-- Secret vector `t`. -/
  t : Fin n → ZMod q

/-- Ciphertext `Ct = (g₁^γ, {g₁^{a_i}, g₂^{b_i}}_{i ∈ [n]})` of Section 2.2 QFE
(`main.tex:397`). -/
@[ext] structure QFECiphertext (G₁ G₂ : Type*) (n : ℕ) where
  /-- Scalar commitment `g₁^γ ∈ G₁`. -/
  c0 : G₁
  /-- Left encrypted pairs `g₁^{a_i} ∈ G₁^2`. -/
  left : Fin n → Fin 2 → G₁
  /-- Right encrypted pairs `g₂^{b_i} ∈ G₂^2`. -/
  right : Fin n → Fin 2 → G₂

/-- Functional secret key `sk_qe = (g₂^{f(s, t)}, f)` of Section 2.2 QFE (`main.tex:399`). -/
@[ext] structure QFESecretKey (G₂ : Type*) (n B_f : ℕ) where
  /-- Group key element `g₂^{f(s, t)} ∈ G₂`. -/
  keyElem : G₂
  /-- Associated function `f ∈ ℱ_{n, B_x, B_y, B_f}`. -/
  func : QFEFunc n B_f

section FixedPairing

variable {G₁ G₂ GT : Type} [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
  (q : ℕ) [NeZero q] [Module (ZMod q) G₁] [Module (ZMod q) G₂] [Module (ZMod q) GT]
  (g₁ : G₁) (g₂ : G₂) (gT : GT) (e : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)

/-- Public-key deterministic encryption given randomness `(γ, W)` computed purely from
`mpk = (g₁^s, g₂^t)` and `(x, y)` (`main.tex:388-397`). -/
@[expose] def qfeEncryptDet {n : ℕ} (mpk : QFEMPK G₁ G₂ n)
    (x y : Fin n → ZMod q) (γ : ZMod q)
    (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q)) : QFECiphertext G₁ G₂ n where
  c0 := γ • g₁
  left i r :=
    ((↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod q)).transpose r 0) • (x i • g₁) +
    ((↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod q)).transpose r 1) • (γ • mpk.gs i)
  right i r :=
    ((↑W : Matrix (Fin 2) (Fin 2) (ZMod q)) r 0) • (y i • g₂) +
    ((↑W : Matrix (Fin 2) (Fin 2) (ZMod q)) r 1) • (-(mpk.gt i))

omit [NeZero q] in
/-- Public-key encryption `qfeEncryptDet` produces the exact exponent vectors `qfeA` and `qfeB`
of `main.tex:390-397`. -/
theorem qfeEncryptDet_eq {n : ℕ} (s t x y : Fin n → ZMod q) (γ : ZMod q)
    (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q)) :
    qfeEncryptDet q g₁ g₂ ⟨fun i => s i • g₁, fun j => t j • g₂⟩ x y γ W =
      ⟨γ • g₁, fun i r => qfeA W γ s x i r • g₁, fun j r => qfeB W t y j r • g₂⟩ := by
  ext i r
  · rfl
  · simp [qfeEncryptDet, qfeA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_smul, add_smul]
  · simp [qfeEncryptDet, qfeB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_smul, add_smul,
      smul_neg, neg_smul]

omit [NeZero q] in
/-- **Pairwise pairing identity** (`main.tex:405-408`):
`e(g₁^{a_i}, g₂^{b_j}) = g_T^{x_i y_j - γ s_i t_j}`. -/
theorem qfePairwise_eq {n : ℕ} (he : e g₁ g₂ = gT)
    (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q)) (γ : ZMod q)
    (s t x y : Fin n → ZMod q) (i j : Fin n) :
    vecPair e (fun r => qfeA W γ s x i r • g₁) (fun r => qfeB W t y j r • g₂) =
      (x i * y j - γ * s i * t j) • gT := by
  rw [vecPair_smul_generator e he, qfeDot_a_b]

/-- Target-group decryption element `out = e(g₁^γ, g₂^{f(s, t)}) + ∑_{i, j} f_{i,j} • e(g₁^{a_i},
g₂^{b_j})` (`main.tex:402, 431` with the intended index `b_j` matching `main.tex:407, 415-425`). -/
@[expose] def qfeDecryptGroup {n B_f : ℕ} (sk : QFESecretKey G₂ n B_f)
    (ct : QFECiphertext G₁ G₂ n) : GT :=
  e ct.c0 sk.keyElem +
    ∑ i : Fin n, ∑ j : Fin n, (sk.func.coeff i j : ZMod q) • vecPair e (ct.left i) (ct.right j)

/-- The literal printed formula on `main.tex:402` and `main.tex:431`, which uses `b_i` instead of
`b_j` inside `∏_{i, j} e(g₁^{a_i}, g₂^{b_i})^{f_{i,j}}`. -/
@[expose] def qfeDecryptLiteralTypo {n B_f : ℕ} (sk : QFESecretKey G₂ n B_f)
    (ct : QFECiphertext G₁ G₂ n) : GT :=
  e ct.c0 sk.keyElem +
    ∑ i : Fin n, ∑ j : Fin n, (sk.func.coeff i j : ZMod q) • vecPair e (ct.left i) (ct.right i)

omit [NeZero q] in
/-- **Algebraic decryption correctness of Section 2.2 QFE** (`main.tex:428-437`):
`out = g_T^{f(x, y)}`. -/
theorem qfeDecryptGroup_eq {n B_f : ℕ} (he : e g₁ g₂ = gT)
    (s t x y : Fin n → ZMod q) (γ : ZMod q)
    (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q)) (f : QFEFunc n B_f) :
    let mpk : QFEMPK G₁ G₂ n := ⟨fun i => s i • g₁, fun j => t j • g₂⟩
    let sk : QFESecretKey G₂ n B_f :=
      ⟨qfeEvalZMod (fun i j => (f.coeff i j : ZMod q)) s t • g₂, f⟩
    qfeDecryptGroup q e sk (qfeEncryptDet q g₁ g₂ mpk x y γ W) =
      qfeEvalZMod (fun i j => (f.coeff i j : ZMod q)) x y • gT := by
  dsimp only
  rw [qfeEncryptDet_eq]
  unfold qfeDecryptGroup
  have h0 : e (γ • g₁) (qfeEvalZMod (fun i j => (f.coeff i j : ZMod q)) s t • g₂) =
      (γ * qfeEvalZMod (fun i j => (f.coeff i j : ZMod q)) s t) • gT := by
    rw [map_smul, map_smul, LinearMap.smul_apply, he, smul_smul, mul_comm]
  rw [h0]
  simp_rw [qfePairwise_eq q g₁ g₂ gT e he W γ s t x y, smul_smul, ← Finset.sum_smul, ← add_smul]
  congr 1
  simp only [qfeEvalZMod, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have hterm1 : (∑ i : Fin n, ∑ j : Fin n, (f.coeff i j : ZMod q) * (x i * y j)) =
      ∑ i : Fin n, ∑ j : Fin n, (f.coeff i j : ZMod q) * x i * y j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hterm2 : (∑ i : Fin n, ∑ j : Fin n, (f.coeff i j : ZMod q) * (γ * s i * t j)) =
      ∑ i : Fin n, ∑ j : Fin n, γ * ((f.coeff i j : ZMod q) * s i * t j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hterm1, hterm2]
  ring

/-- `Setup` of Section 2.2 QFE (`main.tex:384-386`): sample uniform `s, t ∈ (ZMod q)^n` and return
`mpk = (g₁^s, g₂^t)` and `msk = (s, t)`. -/
@[expose] noncomputable def qfeSetup (n : ℕ) : ProbComp (QFEMPK G₁ G₂ n × QFEMSK q n) := do
  let s ← $ᵗ (Fin n → ZMod q)
  let t ← $ᵗ (Fin n → ZMod q)
  return (⟨fun i => s i • g₁, fun j => t j • g₂⟩, ⟨s, t⟩)

/-- `Encrypt` of Section 2.2 QFE (`main.tex:388-397`): sample uniform `γ ∈ ZMod q` and
`W ∈ GL₂(ZMod q)` and encrypt `(x, y)` under `mpk`. -/
@[expose] noncomputable def qfeEncrypt {n B_x B_y : ℕ} (mpk : QFEMPK G₁ G₂ n)
    (m : QFEMessage n B_x B_y) : ProbComp (QFECiphertext G₁ G₂ n) := do
  let γ ← $ᵗ ZMod q
  let W ← $ᵗ Matrix.GeneralLinearGroup (Fin 2) (ZMod q)
  return qfeEncryptDet q g₁ g₂ mpk (fun i => (m.x i : ZMod q)) (fun j => (m.y j : ZMod q)) γ W

/-- `KeyDerivation` of Section 2.2 QFE (`main.tex:398-399`): return `(g₂^{f(s, t)}, f)`. -/
@[expose] def qfeKeyDerivation {n B_f : ℕ} (msk : QFEMSK q n) (f : QFEFunc n B_f) :
    ProbComp (QFESecretKey G₂ n B_f) :=
  pure ⟨qfeEvalZMod (fun i j => (f.coeff i j : ZMod q)) msk.s msk.t • g₂, f⟩

/-- Bounded signed discrete logarithm in base `gT` (`main.tex:403`): find an integer
`z ∈ [-M, M]` with `(z : ZMod q) • gT = out`, where `M = n^2 * B_f * B_x * B_y`. -/
noncomputable def qfeDecryptInt (n B_x B_y B_f : ℕ)
    (sk : QFESecretKey G₂ n B_f) (ct : QFECiphertext G₁ G₂ n) : Option ℤ := by
  classical
  let M : ℕ := n ^ 2 * B_f * B_x * B_y
  exact if h : ∃ z : ℤ, |z| ≤ (M : ℤ) ∧ (z : ZMod q) • gT = qfeDecryptGroup q e sk ct then
    some h.choose
  else
    none

omit [NeZero q] in
/-- Exact bounded integer recovery for Section 2.2 QFE (`main.tex:403, 428-437`): whenever
`z ↦ z • gT` is injective on `ZMod q` and `2 * n^2 * B_f * B_x * B_y < q`, `qfeDecryptInt`
recovers the exact integer `f(x, y)`. -/
theorem qfeDecryptInt_eq_some {n B_x B_y B_f : ℕ} (he : e g₁ g₂ = gT)
    (hgT : Function.Injective fun z : ZMod q => z • gT)
    (hq : 2 * (n ^ 2 * B_f * B_x * B_y) < q)
    (s t : Fin n → ZMod q) (m : QFEMessage n B_x B_y) (γ : ZMod q)
    (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q)) (f : QFEFunc n B_f) :
    let mpk : QFEMPK G₁ G₂ n := ⟨fun i => s i • g₁, fun j => t j • g₂⟩
    let sk : QFESecretKey G₂ n B_f :=
      ⟨qfeEvalZMod (fun i j => (f.coeff i j : ZMod q)) s t • g₂, f⟩
    let ct := qfeEncryptDet q g₁ g₂ mpk (fun i => (m.x i : ZMod q))
      (fun j => (m.y j : ZMod q)) γ W
    qfeDecryptInt q gT e n B_x B_y B_f sk ct = some (qfeEvalInt f.coeff m.x m.y) := by
  dsimp only
  unfold qfeDecryptInt
  have hdec : qfeDecryptGroup q e
      ⟨qfeEvalZMod (fun i j => (f.coeff i j : ZMod q)) s t • g₂, f⟩
      (qfeEncryptDet q g₁ g₂ ⟨fun i => s i • g₁, fun j => t j • g₂⟩
        (fun i => (m.x i : ZMod q)) (fun j => (m.y j : ZMod q)) γ W) =
      ((qfeEvalInt f.coeff m.x m.y : ℤ) : ZMod q) • gT := by
    rw [qfeEvalZMod_intCast]
    exact qfeDecryptGroup_eq q g₁ g₂ gT e he s t _ _ γ W f
  have hbound : |qfeEvalInt f.coeff m.x m.y| ≤ ((n ^ 2 * B_f * B_x * B_y : ℕ) : ℤ) := by
    simpa [Nat.cast_mul, Nat.cast_pow] using abs_qfeEvalInt_le f m
  have hex : ∃ z : ℤ, |z| ≤ ((n ^ 2 * B_f * B_x * B_y : ℕ) : ℤ) ∧
      (z : ZMod q) • gT =
        qfeDecryptGroup q e
          ⟨qfeEvalZMod (fun i j => (f.coeff i j : ZMod q)) s t • g₂, f⟩
          (qfeEncryptDet q g₁ g₂ ⟨fun i => s i • g₁, fun j => t j • g₂⟩
            (fun i => (m.x i : ZMod q)) (fun j => (m.y j : ZMod q)) γ W) :=
    ⟨qfeEvalInt f.coeff m.x m.y, hbound, hdec.symm⟩
  rw [dite_eq_left hex]
  congr 1
  obtain ⟨hcz, hceq⟩ := hex.choose_spec
  exact intCast_inj_of_abs_le hcz hbound hq (hgT (hceq.trans hdec))

/-- The Section 2.2 QFE scheme packaged as a `Cslib.Crypto.FE` scheme (`main.tex:384-403`). -/
@[expose] noncomputable def qfeFE (n B_x B_y B_f : ℕ) :
    FE (QFEMPK G₁ G₂ n) (QFEMSK q n) (QFEFunc n B_f) (QFESecretKey G₂ n B_f)
      (QFEMessage n B_x B_y) (QFECiphertext G₁ G₂ n) ℤ where
  setup := qfeSetup q g₁ g₂ n
  keyGen := qfeKeyDerivation q g₂
  encrypt := qfeEncrypt q g₁ g₂
  decrypt := qfeDecryptInt q gT e n B_x B_y B_f

/-- **Section 2.2 QFE correctness** (`main.tex:404-437`) as `Cslib.Crypto.FE.Correct`: whenever
`e g₁ g₂ = gT`, `z ↦ z • gT` is injective on `ZMod q`, and `2 * n^2 * B_f * B_x * B_y < q`,
`qfeFE` is correct for `qfeFunctionality n B_x B_y B_f`. -/
theorem qfeFE_correct (n B_x B_y B_f : ℕ) (he : e g₁ g₂ = gT)
    (hgT : Function.Injective fun z : ZMod q => z • gT)
    (hq : 2 * (n ^ 2 * B_f * B_x * B_y) < q) :
    (qfeFE q g₁ g₂ gT e n B_x B_y B_f).Correct (qfeFunctionality n B_x B_y B_f) := by
  intro keys hkeys f m out hout sk hsk ct hct
  simp only [qfeFE, qfeSetup, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  obtain ⟨s, -, t, -, rfl⟩ := hkeys
  simp only [qfeFunctionality, Option.some.injEq] at hout
  subst hout
  simp only [qfeFE, qfeKeyDerivation, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsk
  subst hsk
  simp only [qfeFE, qfeEncrypt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hct
  obtain ⟨γ, -, W, -, rfl⟩ := hct
  exact qfeDecryptInt_eq_some q g₁ g₂ gT e he hgT hq s t m γ W f

end FixedPairing

/-! ### Instantiation on `Cslib.Crypto.PairingGroupFamily` and literal `b_i` counterexample -/

/-- The Section 2.2 QFE scheme instantiated on a `PairingGroupFamily` `P` at group parameters `d`.
-/
@[expose] noncomputable def qfeFEOfFamily (P : PairingGroupFamily) (d : P.G₀.Desc)
    (n B_x B_y B_f : ℕ) :
    FE (QFEMPK (P.G₀.Carrier d) (P.G₁.Carrier d) n) (QFEMSK (P.G₀.order d) n)
      (QFEFunc n B_f) (QFESecretKey (P.G₁.Carrier d) n B_f)
      (QFEMessage n B_x B_y) (QFECiphertext (P.G₀.Carrier d) (P.G₁.Carrier d) n) ℤ :=
  qfeFE (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d) (P.GT.generator d) (P.pair d)
    n B_x B_y B_f

/-- Every pairing group in a `PairingGroupFamily` whose prime order exceeds
`2 * n^2 * B_f * B_x * B_y` satisfies `FE.Correct` for Section 2.2 QFE (`main.tex:404-437`). -/
theorem qfeFEOfFamily_correct (P : PairingGroupFamily) (d : P.G₀.Desc) (n B_x B_y B_f : ℕ)
    (hq : 2 * (n ^ 2 * B_f * B_x * B_y) < P.G₀.order d) :
    (qfeFEOfFamily P d n B_x B_y B_f).Correct (qfeFunctionality n B_x B_y B_f) :=
  qfeFE_correct (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d) (P.GT.generator d)
    (P.pair d) n B_x B_y B_f (P.pair_generator d) (P.GT.toFamily.smul_generator_injective d) hq

/-- Multiplication pairing on `ZMod q` used for concrete prime-order witnesses. -/
@[expose] def zmodMulPairing (q : ℕ) : ZMod q →ₗ[ZMod q] ZMod q →ₗ[ZMod q] ZMod q :=
  LinearMap.mul (ZMod q) (ZMod q)

/-- **Counterexample to the literal `b_i` typo in Section 2.2 `Decrypt`** (`main.tex:402, 431`):
on the prime-order bilinear group `ZMod 11` with `n = 2`, `B_x = B_y = B_f = 1`, `x = (1, 0)`,
`y = (0, 1)`, and `f(x, y) = x₀ y₁`, the literal formula `∏_{i, j} e(g₁^{a_i}, g₂^{b_i})^{f_{i,j}}`
yields `0`, whereas `f(x, y) • g_T = 1 ≠ 0` and the intended `b_j` formula recovers `1`. -/
theorem qfeDecryptLiteralTypo_counterexample :
    let e := zmodMulPairing 11
    let f : QFEFunc 2 1 := ⟨fun i j => if i = 0 ∧ j = 1 then 1 else 0,
      fun i j => by dsimp only; split_ifs <;> norm_num⟩
    let x : Fin 2 → ZMod 11 := ![1, 0]
    let y : Fin 2 → ZMod 11 := ![0, 1]
    let s : Fin 2 → ZMod 11 := 0
    let t : Fin 2 → ZMod 11 := 0
    let mpk : QFEMPK (ZMod 11) (ZMod 11) 2 := ⟨fun i => s i • (1 : ZMod 11),
      fun j => t j • (1 : ZMod 11)⟩
    let sk : QFESecretKey (ZMod 11) 2 1 :=
      ⟨qfeEvalZMod (fun i j => (f.coeff i j : ZMod 11)) s t • (1 : ZMod 11), f⟩
    let ct := qfeEncryptDet 11 (1 : ZMod 11) (1 : ZMod 11) mpk x y 1 1
    qfeDecryptLiteralTypo 11 e sk ct = 0 ∧
      qfeDecryptGroup 11 e sk ct = 1 ∧
      qfeEvalZMod (fun i j => (f.coeff i j : ZMod 11)) x y • (1 : ZMod 11) = 1 ∧
      (0 : ZMod 11) ≠ 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, by decide⟩
  · simp [qfeDecryptLiteralTypo, qfeEncryptDet, qfeEvalZMod, vecPair, zmodMulPairing,
      Fin.sum_univ_two]
  · simp [qfeDecryptGroup, qfeEncryptDet, qfeEvalZMod, vecPair, zmodMulPairing,
      Fin.sum_univ_two]
  · simp [qfeEvalZMod, Fin.sum_univ_two]

/-- Non-vacuity witness for Section 2.2 QFE correctness (`qfeFE_correct`) on `ZMod 11` with
`n = 2`, `B_x = B_y = B_f = 1` (`2 * 2^2 * 1 * 1 * 1 = 8 < 11`). -/
theorem qfeFE_correct_nonvacuous :
    (qfeFE 11 (1 : ZMod 11) (1 : ZMod 11) (1 : ZMod 11) (zmodMulPairing 11) 2 1 1 1).Correct
      (qfeFunctionality 2 1 1 1) := by
  refine qfeFE_correct 11 (1 : ZMod 11) (1 : ZMod 11) (1 : ZMod 11) (zmodMulPairing 11) 2 1 1 1
    (by simp [zmodMulPairing]) (fun a b h => by simpa using h) (by norm_num)

end Papers.arxiv_2204_05136
