module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Xinh Dinh, Luu Y Nhi Nguyen, Lakshmi J.
   Mohan, Serdar Boztas, Tran Thi Luong, Son Hoang Dau, "Practical Considerations in Repairing
   Reed-Solomon Codes", arXiv:2205.11015 (v1), https://arxiv.org/abs/2205.11015. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CauchyGRS
public import Papers.arxiv_2205_11015.FieldsAndBytes

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import TauCeti.InformationTheory.Coding.RowOperations

/-!
# Industry Constructions of Reed–Solomon and Generalized Reed–Solomon Codes

This module formalizes the classical Vandermonde Reed–Solomon code construction and the four
practical storage-system code constructions over $\mathbb{F}_{256}$ analyzed in Section 3 of
*Practical Considerations in Repairing Reed–Solomon Codes*:

1. **Classical Vandermonde RS codes and Lagrange GRS duality**: the $k \times n$ Vandermonde
   generator matrix `vandermondeGenMatrix α k`, its row-space identification with
   `TauCeti.reedSolomonCode α k`, Euclidean duality with
   `TauCeti.grsCode α (TauCeti.grsNodalUnit hα) (n - k)`, and check-polynomial orthogonality.
2. **ISA-L / QFS Vandermonde construction**: the systematic generator matrix
   `isalVandermondeGenMatrix k r = [I_k | V]` with $V_{i,j} = (\mathbf{z}^j)^i$, the total
   nonsingularity criterion for MDS optimality, counterexamples at `(n, k) = (258, 256)` and
   in-range `(n, k) = (11, 6)` showing that the construction fails to be MDS in general, and a
   proof that the QFS parameters `(n, k) = (9, 6)` yield a genuine MDS code.
3. **ISA-L Cauchy construction**: the systematic generator matrix
   `isalCauchyGenMatrix k r hkr = [I_k | C]` with $C_{i,j} = (x_i + y_j)^{-1}$ on
   $x = (0, \dots, k - 1)$ and $y = (k, \dots, k + r - 1)$, Roth–Seroussi equivalence to
   `TauCeti.grsCode`, MDS optimality for all `0 < k` and `k + r ≤ 256`, and full verification of
   the worked $\mathrm{RS}(9, 6)$ Cauchy parity matrix, byte/exponent entries, GRS multipliers
   $\boldsymbol{\lambda}$, dual multipliers $\boldsymbol{\gamma}$, and explicit dual GRS code
   $\mathrm{GRS}(A, 3, \boldsymbol{\gamma})$.
4. **Backblaze Vaults systematic Vandermonde construction**: `backblazeGenMatrix k r hkr =
   V_1^{-1} V`, its systematic block form `[I_k | V_1^{-1} V_2]`, and its exact equivalence to
   `TauCeti.reedSolomonCode` on `[0, k + r - 1]`.
5. **Facebook's f4 cyclic construction**: the generator polynomial
   `f4GeneratorPoly r = ∏_{i < r} (X - \mathbf{z}^i)`, the cyclic coefficient code
   `f4CyclicCode k r`, its parity-check presentation by
   `vandermondeGenMatrix (fun j ↦ \mathbf{z}^j) r`, its identification as the Euclidean dual
   of `TauCeti.reedSolomonCode` (yielding $\mathrm{GRS}(14, 10)$ for `k = 10, r = 4`), and a
   disproof of the Section 3.4 typo claiming duality with $\mathrm{RS}(A, k)$ instead of
   $\mathrm{RS}(A, n - k)$.
-/

public section

namespace Papers.arxiv_2205_11015

open PaperLib Polynomial
open scoped Matrix

private lemma charP_F256 : CharP F256 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F256).injective 2

local instance instCharPF256 : CharP F256 2 := charP_F256

/-! ### Classical Vandermonde Reed–Solomon codes and GRS duality -/

section ClassicalRS

/-- The $k \times n$ Vandermonde generator matrix $\mathrm{Vand}(\alpha_0, \dots, \alpha_{n-1})$
with $(i, j)$-entry $\alpha_j^i$ for $0 \le i < k$ and $0 \le j < n$. -/
@[expose] def vandermondeGenMatrix {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (k : ℕ) :
    Matrix (Fin k) (Fin n) F :=
  Matrix.of fun i j ↦ α j ^ i.1

/-- Defining equation for `vandermondeGenMatrix`. -/
theorem vandermondeGenMatrix_def {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (k : ℕ) :
    vandermondeGenMatrix α k = Matrix.of fun i j ↦ α j ^ i.1 := rfl

/-- Entry formula for `vandermondeGenMatrix`. -/
@[simp, grind =]
theorem vandermondeGenMatrix_apply {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (k : ℕ)
    (i : Fin k) (j : Fin n) :
    vandermondeGenMatrix α k i j = α j ^ i.1 := rfl

/-- The row space of `vandermondeGenMatrix α k` is the Reed–Solomon code
`TauCeti.reedSolomonCode α k`. -/
theorem generatedBy_vandermondeGenMatrix {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (k : ℕ) :
    (vandermondeGenMatrix α k).generatedBy = TauCeti.reedSolomonCode α k := by
  have h : vandermondeGenMatrix α k = TauCeti.grsVandermonde α 1 k := by
    ext i j
    simp
  rw [h, TauCeti.generatedBy_grsVandermonde, TauCeti.reedSolomonCode_def]

/-- When `α : Fin n → F` is injective and `k ≤ n`, the Euclidean dual of
`TauCeti.reedSolomonCode α k` is the Generalized Reed–Solomon code
`TauCeti.grsCode α (TauCeti.grsNodalUnit hα) (n - k)`. -/
theorem dual_reedSolomonCode_eq_grsCode {F : Type*} [Field F] {n k : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (hk : k ≤ n) :
    Submodule.euclideanDual (TauCeti.reedSolomonCode α k) =
      TauCeti.grsCode α (TauCeti.grsNodalUnit hα) (n - k) := by
  simpa using TauCeti.euclideanDual_reedSolomonCode hα (k := k) (by simpa using hk)

/-- Orthogonality of message polynomials $f \in F[X]_{< k}$ and check polynomials
$g \in F[X]_{< n - k}$ against the dual GRS multipliers $\lambda_j = w_j(\alpha)$. -/
theorem checkPolynomial_orthogonal {F : Type*} [Field F] {n k : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (hk : k ≤ n) {f g : F[X]}
    (hf : f ∈ Polynomial.degreeLT F k) (hg : g ∈ Polynomial.degreeLT F (n - k)) :
    ∑ j : Fin n, g.eval (α j) * ((TauCeti.grsNodalUnit hα j : F) * f.eval (α j)) = 0 := by
  have hx : (fun j ↦ f.eval (α j)) ∈ TauCeti.reedSolomonCode α k :=
    TauCeti.mem_reedSolomonCode.mpr ⟨f, hf, fun _ ↦ rfl⟩
  have hy : (fun j ↦ (TauCeti.grsNodalUnit hα j : F) * g.eval (α j)) ∈
      Submodule.euclideanDual (TauCeti.reedSolomonCode α k) := by
    rw [dual_reedSolomonCode_eq_grsCode hα hk]
    exact TauCeti.mem_grsCode.mpr ⟨g, hg, fun _ ↦ rfl⟩
  have hdot : (fun j ↦ f.eval (α j)) ⬝ᵥ (fun j ↦ (TauCeti.grsNodalUnit hα j : F) * g.eval (α j)) =
      0 := (Submodule.mem_euclideanDual.mp hy) _ hx
  rw [← hdot, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end ClassicalRS

/-! ### Computable byte XOR and multiplication helpers on $\mathbb{F}_{256}$ -/

section BitArithmetic

private def xorByte (a b : Fin 256) : Fin 256 :=
  ⟨(a.1 ^^^ b.1) % 256, Nat.mod_lt _ (by decide)⟩

private lemma byteToF256_xorByte (a b : Fin 256) :
    byteToF256 (xorByte a b) = byteToF256 a + byteToF256 b :=
  byteToF256_xor a b

private lemma byteToF256_mulByZ256_iter (k : ℕ) (y : Fin 256) :
    byteToF256 (mulByZ256^[k] y) = z256 ^ k * byteToF256 y := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', byteToF256_mulByZ256, ih, pow_succ', mul_assoc]

private lemma z256_ne_zero : z256 ≠ 0 := by
  intro h0
  have h1 := z256_pow_255
  rw [h0, zero_pow (by decide)] at h1
  exact zero_ne_one h1

private def mulByte256 (x y : Fin 256) : Fin 256 :=
  (List.finRange 8).foldl
    (fun acc t ↦ if x.1.testBit t.1 then xorByte acc (mulByZ256^[t.1] y) else acc) 0

private lemma byteToF256_mulByte256 (x y : Fin 256) :
    byteToF256 (mulByte256 x y) = byteToF256 x * byteToF256 y := by
  have hfold : ∀ (l : List (Fin 8)) (acc : Fin 256),
      byteToF256 (l.foldl
        (fun a t ↦ if x.1.testBit t.1 then xorByte a (mulByZ256^[t.1] y) else a) acc) =
      byteToF256 acc +
        (l.map fun t ↦ if x.1.testBit t.1 then z256 ^ t.1 else 0).sum * byteToF256 y := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons t ts ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      by_cases hb : x.1.testBit t.1
      · simp only [hb, ↓reduceIte, byteToF256_xorByte, byteToF256_mulByZ256_iter]
        ring
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, zero_add]
  rw [mulByte256, hfold, byteToF256_zero, zero_add]
  congr 1
  rw [byteToF256_apply, byteToF256Fun_def]
  rfl

private lemma z256_pow_eq_of_eq {e : ℕ} {b : Fin 256} (h : mulByZ256^[e] 1 = b) :
    z256 ^ e = byteToF256 b := by
  rw [z256_pow_eq, h]

private lemma inv_byteToF256_eq_z256_pow {b : Fin 256} {e : ℕ}
    (h : mulByZ256^[e] b = 1) : (byteToF256 b)⁻¹ = z256 ^ e := by
  have hmul : z256 ^ e * byteToF256 b = 1 := by
    rw [← byteToF256_mulByZ256_iter, h, byteToF256_one]
  exact inv_eq_of_mul_eq_one_left hmul

private lemma z256_pow_eq_one_of_dvd {e : ℕ} (h : 255 ∣ e) : z256 ^ e = 1 := by
  obtain ⟨q, rfl⟩ := h
  rw [pow_mul, z256_pow_255, one_pow]

private lemma inv_z256_pow_of_dvd {e₁ e₂ : ℕ} (h : 255 ∣ e₁ + e₂) :
    (z256 ^ e₁)⁻¹ = z256 ^ e₂ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← pow_add]
  exact z256_pow_eq_one_of_dvd h

private lemma z256_pow_mod_255 {e₁ e₂ : ℕ} (h : e₁ % 255 = e₂ % 255) :
    z256 ^ e₁ = z256 ^ e₂ := by
  have h1 : z256 ^ e₁ = z256 ^ (e₁ % 255) := by
    conv_lhs => rw [← Nat.div_add_mod e₁ 255, pow_add, pow_mul, z256_pow_255, one_pow, one_mul]
  have h2 : z256 ^ e₂ = z256 ^ (e₂ % 255) := by
    conv_lhs => rw [← Nat.div_add_mod e₂ 255, pow_add, pow_mul, z256_pow_255, one_pow, one_mul]
  rw [h1, h2, h]

end BitArithmetic

/-! ### First ISA-L and QFS Vandermonde construction -/

section ISALVandermonde

/-- The $k \times r$ parity matrix $\mathbf{V} = ((\mathbf{z}^j)^i)_{0 \le i < k, 0 \le j < r}$
over $\mathbb{F}_{256}$ used in the first ISA-L and QFS Reed–Solomon constructions. -/
@[expose] noncomputable def isalVandermondeParity (k r : ℕ) : Matrix (Fin k) (Fin r) F256 :=
  Matrix.of fun i j ↦ (z256 ^ j.1) ^ i.1

/-- Defining equation for `isalVandermondeParity`. -/
theorem isalVandermondeParity_def (k r : ℕ) :
    isalVandermondeParity k r = Matrix.of fun i j ↦ (z256 ^ j.1) ^ i.1 := rfl

/-- Entry formula for `isalVandermondeParity`. -/
@[simp, grind =]
theorem isalVandermondeParity_apply (k r : ℕ) (i : Fin k) (j : Fin r) :
    isalVandermondeParity k r i j = (z256 ^ j.1) ^ i.1 := rfl

/-- The systematic $k \times (k + r)$ generator matrix $\mathbf{G} = [\mathbf{I}_k \mid
\mathbf{V}]$ of the first ISA-L / QFS construction. -/
@[expose] noncomputable def isalVandermondeGenMatrix (k r : ℕ) :
    Matrix (Fin k) (Fin (k + r)) F256 :=
  Matrix.systematicParityCheck (isalVandermondeParity k r)

/-- Defining equation for `isalVandermondeGenMatrix`. -/
theorem isalVandermondeGenMatrix_def (k r : ℕ) :
    isalVandermondeGenMatrix k r = Matrix.systematicParityCheck (isalVandermondeParity k r) := rfl

/-- For `0 < k`, the first ISA-L / QFS systematic Vandermonde code is MDS if and only if the
$k \times r$ parity matrix `isalVandermondeParity k r` is totally nonsingular. -/
theorem isMDS_isalVandermondeGenMatrix_iff {k r : ℕ} (hk : 0 < k) :
    TauCeti.IsMDS (isalVandermondeGenMatrix k r).generatedBy ↔
      (isalVandermondeParity k r).IsTotallyNonsingular := by
  classical
  exact Matrix.isMDS_generatedBy_systematicParityCheck hk (isalVandermondeParity k r)

/-- Counterexample showing that the first ISA-L Vandermonde construction is not MDS in general:
for `k = 256` and `r = 2`, the $2 \times 2$ submatrix on rows `0, 255` and columns `0, 1` is the
all-ones matrix with determinant `0`. -/
theorem not_isMDS_isalVandermondeGenMatrix_256_2 :
    ¬ TauCeti.IsMDS (isalVandermondeGenMatrix 256 2).generatedBy := by
  rw [isMDS_isalVandermondeGenMatrix_iff (by decide), Matrix.isTotallyNonsingular_iff]
  push Not
  let f : Fin 2 ↪ Fin 256 :=
    ⟨![⟨0, by decide⟩, ⟨255, by decide⟩], fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp at hab ⊢⟩
  refine ⟨2, f, Function.Embedding.refl (Fin 2), ?_⟩
  rw [Matrix.det_fin_two]
  have h00 : ((isalVandermondeParity 256 2).submatrix f (Function.Embedding.refl (Fin 2))) 0 0 =
      1 := by
    simp [f]
  have h01 : ((isalVandermondeParity 256 2).submatrix f (Function.Embedding.refl (Fin 2))) 0 1 =
      1 := by
    simp [f]
  have h10 : ((isalVandermondeParity 256 2).submatrix f (Function.Embedding.refl (Fin 2))) 1 0 =
      1 := by
    simp [f]
  have h11 : ((isalVandermondeParity 256 2).submatrix f (Function.Embedding.refl (Fin 2))) 1 1 =
      1 := by
    simp [f, z256_pow_255]
  rw [h00, h01, h10, h11]
  ring

/-- In-range counterexample showing that the first ISA-L Vandermonde construction fails to be
MDS even for `n = 11 ≤ 256` (`k = 6, r = 5`), where genuine $\mathrm{RS}(11, 6)$ MDS codes exist:
the $3 \times 3$ submatrix of `isalVandermondeParity 6 5` on rows `0, 2, 5` and columns `0, 3, 4`
has determinant `0`. -/
theorem not_isMDS_isalVandermondeGenMatrix_eleven_six :
    ¬ TauCeti.IsMDS (isalVandermondeGenMatrix 6 5).generatedBy := by
  rw [isMDS_isalVandermondeGenMatrix_iff (by decide), Matrix.isTotallyNonsingular_iff]
  push Not
  let f : Fin 3 ↪ Fin 6 :=
    ⟨![⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩], fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp at hab ⊢⟩
  let g : Fin 3 ↪ Fin 5 :=
    ⟨![⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩], fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp at hab ⊢⟩
  refine ⟨3, f, g, ?_⟩
  rw [Matrix.det_fin_three]
  have hsub : ∀ a b : F256, a - b = a + b := fun a b ↦ by
    rw [sub_eq_add_neg, CharTwo.neg_eq]
  simp only [Matrix.submatrix_apply, isalVandermondeParity_apply, ← pow_mul, ← pow_add, hsub, f,
    g, Matrix.vecCons]
  simp only [z256_pow_eq, ← byteToF256_xorByte]
  exact (congrArg byteToF256 (by decide +kernel)).trans byteToF256_zero

private lemma qfs_two_by_two_byte_ne :
    ∀ (i₀ i₁ : Fin 6) (j₀ j₁ : Fin 3), i₀ ≠ i₁ → j₀ ≠ j₁ →
      mulByZ256^[j₀.1 * i₀.1 + j₁.1 * i₁.1] 1 ≠ mulByZ256^[j₁.1 * i₀.1 + j₀.1 * i₁.1] 1 := by
  decide +kernel

private lemma qfs_three_by_three_byte_ne_zero :
    ∀ (i₀ i₁ i₂ : Fin 6) (j₀ j₁ j₂ : Fin 3),
      i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ → j₀ ≠ j₁ → j₀ ≠ j₂ → j₁ ≠ j₂ →
      xorByte
        (xorByte
          (xorByte
            (xorByte
              (xorByte
                (mulByZ256^[j₀.1 * i₀.1 + j₁.1 * i₁.1 + j₂.1 * i₂.1] 1)
                (mulByZ256^[j₀.1 * i₀.1 + j₂.1 * i₁.1 + j₁.1 * i₂.1] 1))
              (mulByZ256^[j₁.1 * i₀.1 + j₀.1 * i₁.1 + j₂.1 * i₂.1] 1))
            (mulByZ256^[j₁.1 * i₀.1 + j₂.1 * i₁.1 + j₀.1 * i₂.1] 1))
          (mulByZ256^[j₂.1 * i₀.1 + j₀.1 * i₁.1 + j₁.1 * i₂.1] 1))
        (mulByZ256^[j₂.1 * i₀.1 + j₁.1 * i₁.1 + j₀.1 * i₂.1] 1) ≠ 0 := by
  decide +kernel

private lemma isTotallyNonsingular_isalVandermondeParity_nine_six :
    (isalVandermondeParity 6 3).IsTotallyNonsingular := by
  rw [Matrix.isTotallyNonsingular_iff]
  intro m f g
  have hm_le : m ≤ 3 := by
    have hcard := Fintype.card_le_of_injective g g.injective
    simpa using hcard
  interval_cases m
  · simp
  · rw [Matrix.det_fin_one]
    simp only [Matrix.submatrix_apply, isalVandermondeParity_apply, ← pow_mul]
    exact pow_ne_zero _ z256_ne_zero
  · rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, isalVandermondeParity_apply, ← pow_mul, ← pow_add]
    intro hdet
    have heq : z256 ^ ((g 0).1 * (f 0).1 + (g 1).1 * (f 1).1) =
        z256 ^ ((g 1).1 * (f 0).1 + (g 0).1 * (f 1).1) := sub_eq_zero.mp hdet
    rw [z256_pow_eq, z256_pow_eq] at heq
    have hbyte := byteToF256.injective heq
    exact qfs_two_by_two_byte_ne (f 0) (f 1) (g 0) (g 1)
      (f.injective.ne (by decide)) (g.injective.ne (by decide)) hbyte
  · rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, isalVandermondeParity_apply, ← pow_mul, ← pow_add]
    intro hdet
    have hsub : ∀ a b : F256, a - b = a + b := fun a b ↦ by
      rw [sub_eq_add_neg, CharTwo.neg_eq]
    simp only [hsub, z256_pow_eq, ← byteToF256_xorByte, ← byteToF256_zero] at hdet
    have hbyte := byteToF256.injective hdet
    exact qfs_three_by_three_byte_ne_zero (f 0) (f 1) (f 2) (g 0) (g 1) (g 2)
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (g.injective.ne (by decide)) (g.injective.ne (by decide)) (g.injective.ne (by decide))
      hbyte

/-- Positive QFS result (Section 3.2): for `(n, k) = (9, 6)` (`k = 6, r = 3`), the first ISA-L /
QFS Vandermonde construction generates a Maximum Distance Separable `[9, 6, 4]` code over
$\mathbb{F}_{256}$. -/
theorem isMDS_isalVandermondeGenMatrix_nine_six :
    TauCeti.IsMDS (isalVandermondeGenMatrix 6 3).generatedBy :=
  (isMDS_isalVandermondeGenMatrix_iff (by decide)).mpr
    isTotallyNonsingular_isalVandermondeParity_nine_six

end ISALVandermonde

/-! ### Second ISA-L Cauchy construction and worked $\mathrm{RS}(9, 6)$ example -/

section ISALCauchy

/-- The first $n$ byte elements $A = [0, n - 1] \subseteq \mathbb{F}_{256}$ (`n ≤ 256`). -/
@[expose] noncomputable def isalNodes (n : ℕ) (hn : n ≤ 256) : Fin n → F256 :=
  fun j ↦ byteToF256 ⟨j.1, by omega⟩

/-- Defining equation for `isalNodes`. -/
theorem isalNodes_def (n : ℕ) (hn : n ≤ 256) :
    isalNodes n hn = fun j ↦ byteToF256 ⟨j.1, by omega⟩ := rfl

/-- Entry formula for `isalNodes`. -/
@[simp, grind =]
theorem isalNodes_apply (n : ℕ) (hn : n ≤ 256) (j : Fin n) :
    isalNodes n hn j = byteToF256 ⟨j.1, by omega⟩ := rfl

/-- The first $n$ byte evaluation points `isalNodes n hn` are pairwise distinct. -/
theorem injective_isalNodes (n : ℕ) (hn : n ≤ 256) : Function.Injective (isalNodes n hn) := by
  intro a b hab
  exact Fin.ext (Fin.mk.inj (byteToF256.injective hab))

/-- The systematic-block evaluation points $\mathbf{x} = (0, 1, \dots, k - 1)$ in
$\mathbb{F}_{256}$. -/
@[expose] noncomputable def isalCauchyX (k r : ℕ) (hkr : k + r ≤ 256) : Fin k → F256 :=
  fun i ↦ byteToF256 ⟨i.1, by omega⟩

/-- The parity-block evaluation points $\mathbf{y} = (k, k + 1, \dots, k + r - 1)$ in
$\mathbb{F}_{256}$. -/
@[expose] noncomputable def isalCauchyY (k r : ℕ) (hkr : k + r ≤ 256) : Fin r → F256 :=
  fun j ↦ byteToF256 ⟨k + j.1, by omega⟩

/-- Injectivity of `isalCauchyX k r hkr`. -/
theorem injective_isalCauchyX (k r : ℕ) (hkr : k + r ≤ 256) :
    Function.Injective (isalCauchyX k r hkr) := by
  intro a b hab
  exact Fin.ext (Fin.mk.inj (byteToF256.injective hab))

/-- Injectivity of `isalCauchyY k r hkr`. -/
theorem injective_isalCauchyY (k r : ℕ) (hkr : k + r ≤ 256) :
    Function.Injective (isalCauchyY k r hkr) := by
  intro a b hab
  have hmk := Fin.mk.inj (byteToF256.injective hab)
  exact Fin.ext (by omega)

/-- Disjointness of `isalCauchyX` and `isalCauchyY` in characteristic 2: $x_i + y_j \ne 0$. -/
theorem isalCauchyX_add_isalCauchyY_ne_zero (k r : ℕ) (hkr : k + r ≤ 256)
    (i : Fin k) (j : Fin r) :
    isalCauchyX k r hkr i + isalCauchyY k r hkr j ≠ 0 := by
  intro h0
  have heq := CharTwo.add_eq_zero.mp h0
  have hmk := Fin.mk.inj (byteToF256.injective heq)
  omega

private lemma append_isalCauchyX_isalCauchyY (k r : ℕ) (hkr : k + r ≤ 256) :
    Fin.append (isalCauchyX k r hkr) (isalCauchyY k r hkr) = isalNodes (k + r) hkr := by
  ext t
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t
  · simp [isalCauchyX]
  · simp [isalCauchyY]

/-- The $k \times r$ Cauchy parity matrix $\mathbf{C} = ((x_i + y_j)^{-1})$ over
$\mathbb{F}_{256}$ with $x_i = i$ and $y_j = k + j$. -/
@[expose] noncomputable def isalCauchyParity (k r : ℕ) (hkr : k + r ≤ 256) :
    Matrix (Fin k) (Fin r) F256 :=
  Matrix.cauchy (isalCauchyX k r hkr) (isalCauchyY k r hkr)

/-- Defining equation for `isalCauchyParity`. -/
theorem isalCauchyParity_def (k r : ℕ) (hkr : k + r ≤ 256) :
    isalCauchyParity k r hkr = Matrix.cauchy (isalCauchyX k r hkr) (isalCauchyY k r hkr) := rfl

/-- Entry formula for `isalCauchyParity`. -/
@[simp, grind =]
theorem isalCauchyParity_apply (k r : ℕ) (hkr : k + r ≤ 256) (i : Fin k) (j : Fin r) :
    isalCauchyParity k r hkr i j = (isalCauchyX k r hkr i + isalCauchyY k r hkr j)⁻¹ := rfl

/-- The systematic $k \times (k + r)$ generator matrix $\mathbf{G} = [\mathbf{I}_k \mid
\mathbf{C}]$ of the second ISA-L Cauchy construction. -/
@[expose] noncomputable def isalCauchyGenMatrix (k r : ℕ) (hkr : k + r ≤ 256) :
    Matrix (Fin k) (Fin (k + r)) F256 :=
  Matrix.systematicParityCheck (isalCauchyParity k r hkr)

/-- Defining equation for `isalCauchyGenMatrix`. -/
theorem isalCauchyGenMatrix_def (k r : ℕ) (hkr : k + r ≤ 256) :
    isalCauchyGenMatrix k r hkr = Matrix.systematicParityCheck (isalCauchyParity k r hkr) := rfl

/-- The GRS column multiplier vector $\boldsymbol{\lambda} \in (\mathbb{F}_{256}^\times)^{k + r}$
associated to the ISA-L Cauchy construction. -/
@[expose] noncomputable def isalCauchyMultiplier (k r : ℕ) (hkr : k + r ≤ 256) :
    Fin (k + r) → F256ˣ :=
  InformationTheory.cauchyGrsMultiplierCharTwo
    (injective_isalCauchyX k r hkr) (isalCauchyX_add_isalCauchyY_ne_zero k r hkr)

/-- Defining equation for `isalCauchyMultiplier`. -/
theorem isalCauchyMultiplier_def (k r : ℕ) (hkr : k + r ≤ 256) :
    isalCauchyMultiplier k r hkr =
      InformationTheory.cauchyGrsMultiplierCharTwo
        (injective_isalCauchyX k r hkr) (isalCauchyX_add_isalCauchyY_ne_zero k r hkr) := rfl

/-- Roth–Seroussi equivalence (Section 3.2): the systematic ISA-L Cauchy code generated by
`isalCauchyGenMatrix k r hkr` equals `TauCeti.grsCode (isalNodes (k + r) hkr)
(isalCauchyMultiplier k r hkr) k`. -/
theorem isalCauchyGenMatrix_eq_grsCode (k r : ℕ) (hkr : k + r ≤ 256) :
    (isalCauchyGenMatrix k r hkr).generatedBy =
      TauCeti.grsCode (isalNodes (k + r) hkr) (isalCauchyMultiplier k r hkr) k := by
  rw [isalCauchyGenMatrix_def, isalCauchyParity_def, isalCauchyMultiplier_def,
    InformationTheory.generatedBy_systematicParityCheck_cauchy_eq_grsCode_of_charTwo,
    append_isalCauchyX_isalCauchyY]

/-- Every ISA-L Cauchy code with `0 < k` and `k + r ≤ 256` is Maximum Distance Separable. -/
theorem isMDS_isalCauchyGenMatrix {k r : ℕ} (hk : 0 < k) (hkr : k + r ≤ 256) :
    TauCeti.IsMDS (isalCauchyGenMatrix k r hkr).generatedBy := by
  classical
  exact InformationTheory.isMDS_generatedBy_systematicParityCheck_cauchy hk
    (injective_isalCauchyX k r hkr) (injective_isalCauchyY k r hkr)
    (isalCauchyX_add_isalCauchyY_ne_zero k r hkr)

private lemma isalCauchy_nine_six_entry_eq (i : Fin 6) (j : Fin 3) :
    isalCauchyParity 6 3 (by decide) i j =
      (byteToF256 (xorByte ⟨i.1, by omega⟩ ⟨6 + j.1, by omega⟩))⁻¹ := by
  rw [isalCauchyParity_apply, isalCauchyX, isalCauchyY, byteToF256_xorByte]

private lemma isalCauchyParity_nine_six_pow_entries :
    isalCauchyParity 6 3 (by decide) =
      Matrix.of ![![z256 ^ 229, z256 ^ 57, z256 ^ 252],
                  ![z256 ^ 57, z256 ^ 229, z256 ^ 32],
                  ![z256 ^ 253, z256 ^ 205, z256 ^ 204],
                  ![z256 ^ 205, z256 ^ 253, z256 ^ 17],
                  ![z256 ^ 254, z256 ^ 230, z256 ^ 228],
                  ![z256 ^ 230, z256 ^ 254, z256 ^ 151]] := by
  ext i j
  rw [isalCauchy_nine_six_entry_eq]
  fin_cases i <;> fin_cases j <;> dsimp only [Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecCons, Matrix.vecHead, Matrix.vecTail] <;>
    exact inv_byteToF256_eq_z256_pow (by decide +kernel)

/-- Worked $\mathrm{RS}(9, 6)$ example (Section 3.2): on `isalNodes 9`, the $6 \times 3$ ISA-L
Cauchy parity matrix `isalCauchyParity 6 3` agrees with both the integer byte table
`[[122, 186, 173], [186, 122, 157], [71, 167, 221], [167, 71, 152], [142, 244, 61],
[244, 142, 170]]` and the power table in $\mathbf{z}$. -/
theorem isalCauchyParity_nine_six_eq :
    isalCauchyParity 6 3 (by decide) =
        (Matrix.of ![![(122 : Fin 256), 186, 173],
                     ![186, 122, 157],
                     ![71, 167, 221],
                     ![167, 71, 152],
                     ![142, 244, 61],
                     ![244, 142, 170]]).map byteToF256 ∧
      isalCauchyParity 6 3 (by decide) =
        Matrix.of ![![z256 ^ 229, z256 ^ 57, z256 ^ 252],
                    ![z256 ^ 57, z256 ^ 229, z256 ^ 32],
                    ![z256 ^ 253, z256 ^ 205, z256 ^ 204],
                    ![z256 ^ 205, z256 ^ 253, z256 ^ 17],
                    ![z256 ^ 254, z256 ^ 230, z256 ^ 228],
                    ![z256 ^ 230, z256 ^ 254, z256 ^ 151]] := by
  refine ⟨?_, isalCauchyParity_nine_six_pow_entries⟩
  rw [isalCauchyParity_nine_six_pow_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp only [Matrix.map_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecCons,
    Matrix.vecHead, Matrix.vecTail] <;>
    exact z256_pow_eq_of_eq (by decide +kernel)

/-- Worked $\mathrm{RS}(9, 6)$ evaluation locus $A = [0, 8]$ expressed in powers of $\mathbf{z}$:
$(0, 1, \mathbf{z}, \mathbf{z}^{25}, \mathbf{z}^2, \mathbf{z}^{50}, \mathbf{z}^{26},
\mathbf{z}^{198}, \mathbf{z}^3)$. -/
theorem isalNodes_nine_eq :
    isalNodes 9 (by decide) =
      ![0, 1, z256, z256 ^ 25, z256 ^ 2, z256 ^ 50, z256 ^ 26, z256 ^ 198, z256 ^ 3] := by
  ext j
  fin_cases j <;> dsimp only [isalNodes, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecCons, Matrix.vecHead, Matrix.vecTail]
  · exact byteToF256_zero
  · exact byteToF256_one
  · exact byteToF256_two
  · exact (z256_pow_eq_of_eq (by decide +kernel)).symm
  · exact (z256_pow_eq_of_eq (by decide +kernel)).symm
  · exact (z256_pow_eq_of_eq (by decide +kernel)).symm
  · exact (z256_pow_eq_of_eq (by decide +kernel)).symm
  · exact (z256_pow_eq_of_eq (by decide +kernel)).symm
  · exact (z256_pow_eq_of_eq (by decide +kernel)).symm

private lemma prod_fin_six_byteToF256 (f : Fin 6 → Fin 256) :
    (∏ s : Fin 6, byteToF256 (f s)) =
      byteToF256 (mulByte256 (mulByte256 (mulByte256 (mulByte256 (mulByte256
        (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)) := by
  rw [Fin.prod_univ_six]
  simp only [byteToF256_mulByte256]

private lemma prod_fin_nine_byteToF256 (f : Fin 9 → Fin 256) :
    (∏ s : Fin 9, byteToF256 (f s)) =
      byteToF256 (mulByte256 (mulByte256 (mulByte256 (mulByte256 (mulByte256 (mulByte256
        (mulByte256 (mulByte256 (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)) (f 6)) (f 7)) (f 8)) := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.reduceSucc, byteToF256_mulByte256]
  ring

private lemma prod_erase_fin_six_byteToF256 (i : Fin 6) (f : Fin 6 → Fin 256) (hfi : f i = 1) :
    (∏ s ∈ Finset.univ.erase i, byteToF256 (f s)) =
      byteToF256 (mulByte256 (mulByte256 (mulByte256 (mulByte256 (mulByte256
        (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)) := by
  have hmul := Finset.mul_prod_erase Finset.univ (fun s ↦ byteToF256 (f s)) (Finset.mem_univ i)
  rw [hfi, byteToF256_one, one_mul] at hmul
  exact hmul.trans (prod_fin_six_byteToF256 f)

private lemma prod_erase_fin_nine_byteToF256 (j : Fin 9) (f : Fin 9 → Fin 256) (hfj : f j = 1) :
    (∏ s ∈ Finset.univ.erase j, byteToF256 (f s)) =
      byteToF256 (mulByte256 (mulByte256 (mulByte256 (mulByte256 (mulByte256 (mulByte256
        (mulByte256 (mulByte256 (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)) (f 6)) (f 7)) (f 8)) := by
  have hmul := Finset.mul_prod_erase Finset.univ (fun s ↦ byteToF256 (f s)) (Finset.mem_univ j)
  rw [hfj, byteToF256_one, one_mul] at hmul
  exact hmul.trans (prod_fin_nine_byteToF256 f)

private lemma isalCauchyMultiplier_nine_six_castAdd (i : Fin 6) {e : ℕ}
    (h : mulByZ256^[e]
      (mulByte256 (mulByte256 (mulByte256 (mulByte256 (mulByte256
        (if (0 : Fin 6) = i then 1 else xorByte ⟨0, by decide⟩ ⟨i.1, by omega⟩)
        (if (1 : Fin 6) = i then 1 else xorByte ⟨1, by decide⟩ ⟨i.1, by omega⟩))
        (if (2 : Fin 6) = i then 1 else xorByte ⟨2, by decide⟩ ⟨i.1, by omega⟩))
        (if (3 : Fin 6) = i then 1 else xorByte ⟨3, by decide⟩ ⟨i.1, by omega⟩))
        (if (4 : Fin 6) = i then 1 else xorByte ⟨4, by decide⟩ ⟨i.1, by omega⟩))
        (if (5 : Fin 6) = i then 1 else xorByte ⟨5, by decide⟩ ⟨i.1, by omega⟩)) = 1) :
    (isalCauchyMultiplier 6 3 (by decide) (Fin.castAdd 3 i) : F256) = z256 ^ e := by
  rw [isalCauchyMultiplier_def, InformationTheory.coe_cauchyGrsMultiplierCharTwo_apply_castAdd]
  have hprod : (∏ s ∈ Finset.univ.erase i,
      (isalCauchyX 6 3 (by decide) s + isalCauchyX 6 3 (by decide) i)) =
      ∏ s ∈ Finset.univ.erase i,
        byteToF256 (if s = i then 1 else xorByte ⟨s.1, by omega⟩ ⟨i.1, by omega⟩) := by
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    have hne : s ≠ i := Finset.ne_of_mem_erase hs
    simp only [isalCauchyX, hne, ↓reduceIte, byteToF256_xorByte]
  rw [hprod, prod_erase_fin_six_byteToF256 i _ (by simp)]
  exact inv_byteToF256_eq_z256_pow h

private lemma isalCauchyMultiplier_nine_six_natAdd (j : Fin 3) {e : ℕ}
    (h : mulByZ256^[e]
      (mulByte256 (mulByte256 (mulByte256 (mulByte256 (mulByte256
        (xorByte ⟨0, by decide⟩ ⟨6 + j.1, by omega⟩)
        (xorByte ⟨1, by decide⟩ ⟨6 + j.1, by omega⟩))
        (xorByte ⟨2, by decide⟩ ⟨6 + j.1, by omega⟩))
        (xorByte ⟨3, by decide⟩ ⟨6 + j.1, by omega⟩))
        (xorByte ⟨4, by decide⟩ ⟨6 + j.1, by omega⟩))
        (xorByte ⟨5, by decide⟩ ⟨6 + j.1, by omega⟩)) = 1) :
    (isalCauchyMultiplier 6 3 (by decide) (Fin.natAdd 6 j) : F256) = z256 ^ e := by
  rw [isalCauchyMultiplier_def, InformationTheory.coe_cauchyGrsMultiplierCharTwo_apply_natAdd]
  have hprod : (∏ s : Fin 6,
      (isalCauchyX 6 3 (by decide) s + isalCauchyY 6 3 (by decide) j)) =
      ∏ s : Fin 6, byteToF256 (xorByte ⟨s.1, by omega⟩ ⟨6 + j.1, by omega⟩) := by
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [isalCauchyX, isalCauchyY, byteToF256_xorByte]
  rw [hprod, prod_fin_six_byteToF256]
  exact inv_byteToF256_eq_z256_pow h

/-- Worked $\mathrm{RS}(9, 6)$ GRS multiplier vector $\boldsymbol{\lambda} =
(\mathbf{z}^{177}, \mathbf{z}^{177}, \mathbf{z}^5, \mathbf{z}^5, \mathbf{z}^{234},
\mathbf{z}^{234}, \mathbf{z}^{208}, \mathbf{z}^{208}, \mathbf{z}^{119})$ for the ISA-L Cauchy
code `isalCauchyGenMatrix 6 3`. -/
theorem isalCauchyMultiplier_nine_six_eq :
    (fun j : Fin 9 ↦ (isalCauchyMultiplier 6 3 (by decide) j : F256)) =
      ![z256 ^ 177, z256 ^ 177, z256 ^ 5, z256 ^ 5,
        z256 ^ 234, z256 ^ 234, z256 ^ 208, z256 ^ 208, z256 ^ 119] := by
  ext j
  fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecCons, Matrix.vecHead, Matrix.vecTail]
  · exact isalCauchyMultiplier_nine_six_castAdd 0 (by decide +kernel)
  · exact isalCauchyMultiplier_nine_six_castAdd 1 (by decide +kernel)
  · exact isalCauchyMultiplier_nine_six_castAdd 2 (by decide +kernel)
  · exact isalCauchyMultiplier_nine_six_castAdd 3 (by decide +kernel)
  · exact isalCauchyMultiplier_nine_six_castAdd 4 (by decide +kernel)
  · exact isalCauchyMultiplier_nine_six_castAdd 5 (by decide +kernel)
  · exact isalCauchyMultiplier_nine_six_natAdd 0 (by decide +kernel)
  · exact isalCauchyMultiplier_nine_six_natAdd 1 (by decide +kernel)
  · exact isalCauchyMultiplier_nine_six_natAdd 2 (by decide +kernel)

private lemma nodalUnit_isalNodesNine_eq (j : Fin 9) {e : ℕ}
    (h : mulByZ256^[e]
      (mulByte256 (mulByte256 (mulByte256 (mulByte256 (mulByte256 (mulByte256 (mulByte256
        (mulByte256
          (if (0 : Fin 9) = j then 1 else xorByte ⟨j.1, by omega⟩ ⟨0, by decide⟩)
          (if (1 : Fin 9) = j then 1 else xorByte ⟨j.1, by omega⟩ ⟨1, by decide⟩))
          (if (2 : Fin 9) = j then 1 else xorByte ⟨j.1, by omega⟩ ⟨2, by decide⟩))
          (if (3 : Fin 9) = j then 1 else xorByte ⟨j.1, by omega⟩ ⟨3, by decide⟩))
          (if (4 : Fin 9) = j then 1 else xorByte ⟨j.1, by omega⟩ ⟨4, by decide⟩))
          (if (5 : Fin 9) = j then 1 else xorByte ⟨j.1, by omega⟩ ⟨5, by decide⟩))
          (if (6 : Fin 9) = j then 1 else xorByte ⟨j.1, by omega⟩ ⟨6, by decide⟩))
          (if (7 : Fin 9) = j then 1 else xorByte ⟨j.1, by omega⟩ ⟨7, by decide⟩))
          (if (8 : Fin 9) = j then 1 else xorByte ⟨j.1, by omega⟩ ⟨8, by decide⟩)) = 1) :
    (TauCeti.grsNodalUnit (injective_isalNodes 9 (by decide)) j : F256) = z256 ^ e := by
  rw [TauCeti.coe_grsNodalUnit, Finset.prod_inv_distrib]
  have hprod : (∏ s ∈ Finset.univ.erase j,
      (isalNodes 9 (by decide) j - isalNodes 9 (by decide) s)) =
      ∏ s ∈ Finset.univ.erase j,
        byteToF256 (if s = j then 1 else xorByte ⟨j.1, by omega⟩ ⟨s.1, by omega⟩) := by
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    have hne : s ≠ j := Finset.ne_of_mem_erase hs
    rw [sub_eq_add_neg, CharTwo.neg_eq]
    simp only [isalNodes, hne, ↓reduceIte, byteToF256_xorByte]
  rw [hprod, prod_erase_fin_nine_byteToF256 j _ (by simp)]
  exact inv_byteToF256_eq_z256_pow h

private lemma dualMultiplier_nine_six_entry (j : Fin 9) {e₁ e₂ e₃ : ℕ}
    (h1 : (isalCauchyMultiplier 6 3 (by decide) j : F256) = z256 ^ e₁)
    (h2 : (TauCeti.grsNodalUnit (injective_isalNodes 9 (by decide)) j : F256) = z256 ^ e₂)
    (hinv : 255 ∣ e₁ + e₃) :
    z256 ^ 19 * (TauCeti.grsDualMultiplier (injective_isalNodes 9 (by decide))
      (isalCauchyMultiplier 6 3 (by decide)) j : F256) = z256 ^ (19 + e₃ + e₂) := by
  rw [TauCeti.coe_grsDualMultiplier, Units.val_inv_eq_inv_val, h1, h2,
    inv_z256_pow_of_dvd hinv, ← pow_add, ← pow_add, add_assoc]

/-- Worked $\mathrm{RS}(9, 6)$ dual GRS multiplier vector (normalized so $\gamma_8 = 1$)
$\boldsymbol{\gamma} = (\mathbf{z}^{47}, \mathbf{z}^{82}, \mathbf{z}^{171}, \mathbf{z}^{239},
\mathbf{z}^{221}, \mathbf{z}^{144}, \mathbf{z}^{75}, \mathbf{z}^{199}, 1)$ for the Euclidean
dual $\mathrm{GRS}(A, 3, \boldsymbol{\gamma})$ of the ISA-L Cauchy $\mathrm{RS}(9, 6)$ code. -/
theorem isalCauchyDualMultiplier_nine_six_eq :
    (fun j : Fin 9 ↦
      z256 ^ 19 * (TauCeti.grsDualMultiplier (injective_isalNodes 9 (by decide))
        (isalCauchyMultiplier 6 3 (by decide)) j : F256)) =
      ![z256 ^ 47, z256 ^ 82, z256 ^ 171, z256 ^ 239,
        z256 ^ 221, z256 ^ 144, z256 ^ 75, z256 ^ 199, 1] := by
  have hlam := isalCauchyMultiplier_nine_six_eq
  ext j
  fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecCons, Matrix.vecHead, Matrix.vecTail]
  · exact (dualMultiplier_nine_six_entry ⟨0, by decide⟩ (congrFun hlam ⟨0, by decide⟩)
      (nodalUnit_isalNodesNine_eq ⟨0, by decide⟩ (e := 205) (by decide +kernel))
      (e₃ := 78) (by decide)).trans (z256_pow_mod_255 (by decide))
  · exact (dualMultiplier_nine_six_entry ⟨1, by decide⟩ (congrFun hlam ⟨1, by decide⟩)
      (nodalUnit_isalNodesNine_eq ⟨1, by decide⟩ (e := 240) (by decide +kernel))
      (e₃ := 78) (by decide)).trans (z256_pow_mod_255 (by decide))
  · exact (dualMultiplier_nine_six_entry ⟨2, by decide⟩ (congrFun hlam ⟨2, by decide⟩)
      (nodalUnit_isalNodesNine_eq ⟨2, by decide⟩ (e := 157) (by decide +kernel))
      (e₃ := 250) (by decide)).trans (z256_pow_mod_255 (by decide))
  · exact (dualMultiplier_nine_six_entry ⟨3, by decide⟩ (congrFun hlam ⟨3, by decide⟩)
      (nodalUnit_isalNodesNine_eq ⟨3, by decide⟩ (e := 225) (by decide +kernel))
      (e₃ := 250) (by decide)).trans (z256_pow_mod_255 (by decide))
  · exact (dualMultiplier_nine_six_entry ⟨4, by decide⟩ (congrFun hlam ⟨4, by decide⟩)
      (nodalUnit_isalNodesNine_eq ⟨4, by decide⟩ (e := 181) (by decide +kernel))
      (e₃ := 21) (by decide)).trans (z256_pow_mod_255 (by decide))
  · exact (dualMultiplier_nine_six_entry ⟨5, by decide⟩ (congrFun hlam ⟨5, by decide⟩)
      (nodalUnit_isalNodesNine_eq ⟨5, by decide⟩ (e := 104) (by decide +kernel))
      (e₃ := 21) (by decide)).trans (z256_pow_mod_255 (by decide))
  · exact (dualMultiplier_nine_six_entry ⟨6, by decide⟩ (congrFun hlam ⟨6, by decide⟩)
      (nodalUnit_isalNodesNine_eq ⟨6, by decide⟩ (e := 9) (by decide +kernel))
      (e₃ := 47) (by decide)).trans (z256_pow_mod_255 (by decide))
  · exact (dualMultiplier_nine_six_entry ⟨7, by decide⟩ (congrFun hlam ⟨7, by decide⟩)
      (nodalUnit_isalNodesNine_eq ⟨7, by decide⟩ (e := 133) (by decide +kernel))
      (e₃ := 47) (by decide)).trans (z256_pow_mod_255 (by decide))
  · exact (dualMultiplier_nine_six_entry ⟨8, by decide⟩ (congrFun hlam ⟨8, by decide⟩)
      (nodalUnit_isalNodesNine_eq ⟨8, by decide⟩ (e := 100) (by decide +kernel))
      (e₃ := 136) (by decide)).trans (z256_pow_eq_one_of_dvd (by decide))

private lemma grsCode_units_smul {F ι : Type*} [Field F] (α : ι → F) (v : ι → Fˣ)
    (u : Fˣ) (k : ℕ) :
    TauCeti.grsCode α (fun j ↦ u * v j) k = TauCeti.grsCode α v k := by
  ext x
  simp only [TauCeti.mem_grsCode, Units.val_mul]
  constructor
  · rintro ⟨f, hf, hfeval⟩
    refine ⟨(u : F) • f, Submodule.smul_mem _ (u : F) hf, fun i ↦ ?_⟩
    rw [Polynomial.eval_smul, smul_eq_mul, ← mul_assoc, mul_comm (v i : F) (u : F), hfeval i]
  · rintro ⟨f, hf, hfeval⟩
    refine ⟨((u⁻¹ : Fˣ) : F) • f, Submodule.smul_mem _ ((u⁻¹ : Fˣ) : F) hf, fun i ↦ ?_⟩
    rw [Polynomial.eval_smul, smul_eq_mul, Units.val_inv_eq_inv_val]
    calc (u : F) * (v i : F) * ((u : F)⁻¹ * f.eval (α i))
      _ = ((u : F) * (u : F)⁻¹) * ((v i : F) * f.eval (α i)) := by ring
      _ = 1 * x i := by rw [mul_inv_cancel₀ u.ne_zero, hfeval i]
      _ = x i := one_mul _

/-- Worked $\mathrm{RS}(9, 6)$ dual GRS code identity (Section 3.2): the Euclidean dual of
`(isalCauchyGenMatrix 6 3).generatedBy` equals `TauCeti.grsCode (isalNodes 9) γ 3` for the
normalized dual multiplier vector
$\boldsymbol{\gamma} = (\mathbf{z}^{47}, \mathbf{z}^{82}, \mathbf{z}^{171}, \mathbf{z}^{239},
\mathbf{z}^{221}, \mathbf{z}^{144}, \mathbf{z}^{75}, \mathbf{z}^{199}, 1)$. -/
theorem dual_isalCauchyGenMatrix_nine_six_eq_grsCode :
    ∃ γ : Fin 9 → F256ˣ,
      (fun j ↦ (γ j : F256)) =
        ![z256 ^ 47, z256 ^ 82, z256 ^ 171, z256 ^ 239,
          z256 ^ 221, z256 ^ 144, z256 ^ 75, z256 ^ 199, 1] ∧
      Submodule.euclideanDual (isalCauchyGenMatrix 6 3 (by decide)).generatedBy =
        TauCeti.grsCode (isalNodes 9 (by decide)) γ 3 := by
  let u : F256ˣ := Units.mk0 (z256 ^ 19) (pow_ne_zero 19 z256_ne_zero)
  let v₀ : Fin 9 → F256ˣ :=
    TauCeti.grsDualMultiplier (injective_isalNodes 9 (by decide))
      (isalCauchyMultiplier 6 3 (by decide))
  refine ⟨fun j ↦ u * v₀ j, isalCauchyDualMultiplier_nine_six_eq, ?_⟩
  rw [isalCauchyGenMatrix_eq_grsCode 6 3 (by decide),
    TauCeti.euclideanDual_grsCode (injective_isalNodes 9 (by decide))
      (isalCauchyMultiplier 6 3 (by decide)) (k := 6) (by decide)]
  exact (grsCode_units_smul (isalNodes 9 (by decide)) v₀ u 3).symm

end ISALCauchy

/-! ### Backblaze Vaults systematic Vandermonde construction -/

section BackblazeVaults

private lemma isUnit_vandermondeGenMatrix_isalNodes (k : ℕ) (hk : k ≤ 256) :
    IsUnit (vandermondeGenMatrix (isalNodes k hk) k) := by
  have htr : vandermondeGenMatrix (isalNodes k hk) k =
      (Matrix.vandermonde (isalNodes k hk))ᵀ := by
    ext i j
    simp
  rw [Matrix.isUnit_iff_isUnit_det, htr, Matrix.det_transpose]
  exact isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr (injective_isalNodes k hk))

/-- The systematic $k \times (k + r)$ generator matrix
$\mathbf{G} = \mathbf{V}_1^{-1} \mathbf{V}$ used in Backblaze Vaults, where
$\mathbf{V} = [\mathbf{V}_1 \mid \mathbf{V}_2]$ is the $k \times (k + r)$ Vandermonde matrix on
the first $k + r$ byte elements `isalNodes (k + r) hkr` (`k + r ≤ 256`). -/
@[expose] noncomputable def backblazeGenMatrix (k r : ℕ) (hkr : k + r ≤ 256) :
    Matrix (Fin k) (Fin (k + r)) F256 :=
  (vandermondeGenMatrix (isalNodes k (by omega)) k)⁻¹ *
    vandermondeGenMatrix (isalNodes (k + r) hkr) k

/-- Definitional equation for `backblazeGenMatrix`. -/
theorem backblazeGenMatrix_def (k r : ℕ) (hkr : k + r ≤ 256) :
    backblazeGenMatrix k r hkr =
      (vandermondeGenMatrix (isalNodes k (by omega)) k)⁻¹ *
        vandermondeGenMatrix (isalNodes (k + r) hkr) k := rfl

/-- Systematic block decomposition $\mathbf{G} = [\mathbf{I}_k \mid \mathbf{V}_1^{-1}
\mathbf{V}_2]$ of the Backblaze Vaults generator matrix, where $\mathbf{V}_2$ is the $k \times r$
Vandermonde block on the parity evaluation points `isalCauchyY k r hkr`. -/
theorem backblazeGenMatrix_eq_systematic (k r : ℕ) (hkr : k + r ≤ 256) :
    backblazeGenMatrix k r hkr =
      Matrix.systematicParityCheck
        ((vandermondeGenMatrix (isalNodes k (by omega)) k)⁻¹ *
          vandermondeGenMatrix (isalCauchyY k r hkr) k) := by
  let V₁ := vandermondeGenMatrix (isalNodes k (by omega)) k
  have hunit : IsUnit V₁ := isUnit_vandermondeGenMatrix_isalNodes k (by omega)
  have hinv : V₁⁻¹ * V₁ = 1 :=
    Matrix.nonsing_inv_mul V₁ ((Matrix.isUnit_iff_isUnit_det V₁).mp hunit)
  ext i t
  by_cases ht : t.1 < k
  · rw [Matrix.systematicParityCheck_apply_lt _ i ht, backblazeGenMatrix_def, Matrix.mul_apply]
    have hsum : ∑ s : Fin k, V₁⁻¹ i s * vandermondeGenMatrix (isalNodes (k + r) hkr) k s t =
        (V₁⁻¹ * V₁) i ⟨t.1, ht⟩ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [V₁, isalNodes_apply]
    rw [hsum, hinv, Matrix.one_apply]
    simp [Fin.ext_iff]
  · have hge : k ≤ t.1 := by omega
    rw [Matrix.systematicParityCheck_apply_ge _ i hge, backblazeGenMatrix_def, Matrix.mul_apply,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    simp only [vandermondeGenMatrix_apply, isalNodes_apply, isalCauchyY]
    congr 2
    ext
    dsimp
    omega

/-- Equivalence of Backblaze Vaults with classical Reed–Solomon codes (Section 3.3): for
`k + r ≤ 256`, `backblazeGenMatrix k r hkr` generates the standard Reed–Solomon code
`TauCeti.reedSolomonCode (isalNodes (k + r) hkr) k`. -/
theorem generatedBy_backblazeGenMatrix (k r : ℕ) (hkr : k + r ≤ 256) :
    (backblazeGenMatrix k r hkr).generatedBy =
      TauCeti.reedSolomonCode (isalNodes (k + r) hkr) k := by
  have hdet : IsUnit (vandermondeGenMatrix (isalNodes k (by omega)) k).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_vandermondeGenMatrix_isalNodes k (by omega))
  have hunit : IsUnit (vandermondeGenMatrix (isalNodes k (by omega)) k)⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
    exact hdet.ringInverse
  rw [backblazeGenMatrix_def, Matrix.generatedBy_mul_eq_of_isUnit _ _ hunit,
    generatedBy_vandermondeGenMatrix]

end BackblazeVaults

/-! ### Facebook's f4 cyclic Reed–Solomon construction -/

section FacebookF4

/-- The cyclic generator polynomial $g(X) = \prod_{i=0}^{r-1} (X - \mathbf{z}^i) \in
\mathbb{F}_{256}[X]$ of redundancy $r$ used in Facebook's f4 storage system. -/
@[expose] noncomputable def f4GeneratorPoly (r : ℕ) : F256[X] :=
  ∏ i ∈ Finset.range r, (X - C (z256 ^ i))

/-- Definitional equation for `f4GeneratorPoly`. -/
theorem f4GeneratorPoly_def (r : ℕ) :
    f4GeneratorPoly r = ∏ i ∈ Finset.range r, (X - C (z256 ^ i)) := rfl

/-- The $[k + r, k]$ cyclic code over $\mathbb{F}_{256}$ generated by `f4GeneratorPoly r`,
consisting of coefficient vectors $(c_0, \dots, c_{k+r-1})$ of polynomials
$c(X) \in \mathbb{F}_{256}[X]_{< k + r}$ divisible by $\prod_{i=0}^{r-1} (X - \mathbf{z}^i)$. -/
@[expose] noncomputable def f4CyclicCode (k r : ℕ) : TauCeti.LinearCode F256 (Fin (k + r)) where
  carrier := {w | ∃ c : F256[X], c ∈ Polynomial.degreeLT F256 (k + r) ∧
    f4GeneratorPoly r ∣ c ∧ ∀ j : Fin (k + r), c.coeff j.1 = w j}
  add_mem' := by
    rintro x y ⟨c₁, hc₁, hd₁, hx⟩ ⟨c₂, hc₂, hd₂, hy⟩
    refine ⟨c₁ + c₂, Submodule.add_mem _ hc₁ hc₂, dvd_add hd₁ hd₂, fun j ↦ ?_⟩
    rw [Polynomial.coeff_add, hx j, hy j, Pi.add_apply]
  zero_mem' := ⟨0, Submodule.zero_mem _, dvd_zero _, fun _ ↦ Polynomial.coeff_zero _⟩
  smul_mem' := by
    rintro a x ⟨c, hc, hd, hx⟩
    refine ⟨a • c, Submodule.smul_mem _ a hc, ?_, fun j ↦ ?_⟩
    · rw [Polynomial.smul_eq_C_mul]
      exact dvd_mul_of_dvd_right hd (C a)
    · rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hx j, Pi.smul_apply, smul_eq_mul]

/-- Membership characterization of `f4CyclicCode k r`. -/
@[simp, grind =]
theorem mem_f4CyclicCode {k r : ℕ} {w : Fin (k + r) → F256} :
    w ∈ f4CyclicCode k r ↔
      ∃ c : F256[X], c ∈ Polynomial.degreeLT F256 (k + r) ∧
        f4GeneratorPoly r ∣ c ∧ ∀ j : Fin (k + r), c.coeff j.1 = w j := Iff.rfl

/-- For `n ≤ 255`, the powers $\{1, \mathbf{z}, \dots, \mathbf{z}^{n-1}\}$ are pairwise distinct
in $\mathbb{F}_{256}$. -/
theorem injective_z256_pow_of_le_255 {n : ℕ} (hn : n ≤ 255) :
    Function.Injective (fun j : Fin n ↦ z256 ^ j.1) := by
  intro a b hab
  have hlt1 : a.1 < orderOf z256 := orderOf_z256 ▸ (by omega)
  have hlt2 : b.1 < orderOf z256 := orderOf_z256 ▸ (by omega)
  exact Fin.ext (pow_injOn_Iio_orderOf hlt1 hlt2 hab)

private lemma z256_pow_ne_of_lt_255 {a b : ℕ} (ha : a < 255) (hb : b < 255) (hab : a ≠ b) :
    z256 ^ a ≠ z256 ^ b := by
  intro hpow
  have hlt1 : a < orderOf z256 := orderOf_z256 ▸ ha
  have hlt2 : b < orderOf z256 := orderOf_z256 ▸ hb
  exact hab (pow_injOn_Iio_orderOf hlt1 hlt2 hpow)

private lemma f4GeneratorPoly_dvd_iff_eval_eq_zero {r : ℕ} (hr : r ≤ 255) (c : F256[X]) :
    f4GeneratorPoly r ∣ c ↔ ∀ i : Fin r, c.eval (z256 ^ i.1) = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ i
    rw [f4GeneratorPoly_def, Polynomial.eval_mul, Polynomial.eval_prod]
    have hmem : i.1 ∈ Finset.range r := Finset.mem_range.mpr i.2
    rw [Finset.prod_eq_zero hmem (by simp), zero_mul]
  · intro heval
    suffices h : ∀ m ≤ r, (∏ i ∈ Finset.range m, (X - C (z256 ^ i))) ∣ c from h r le_rfl
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      obtain ⟨q, hq⟩ := ih (by omega)
      have hroot : (∏ i ∈ Finset.range m, (X - C (z256 ^ i))).eval (z256 ^ m) *
          q.eval (z256 ^ m) = 0 := by
        rw [← Polynomial.eval_mul, ← hq]
        exact heval ⟨m, hm⟩
      have hne : (∏ i ∈ Finset.range m, (X - C (z256 ^ i))).eval (z256 ^ m) ≠ 0 := by
        rw [Polynomial.eval_prod]
        refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
        have him : i < m := Finset.mem_range.mp hi
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
        exact z256_pow_ne_of_lt_255 (by omega) (by omega) (by omega)
      have hqroot : q.eval (z256 ^ m) = 0 := (mul_eq_zero.mp hroot).resolve_left hne
      obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hqroot
      refine ⟨q', ?_⟩
      rw [Finset.prod_range_succ, hq, hq']
      ring

private noncomputable def polyOfWord {n : ℕ} (w : Fin n → F256) : F256[X] :=
  ∑ j : Fin n, Polynomial.monomial j.1 (w j)

private lemma polyOfWord_mem_degreeLT {n : ℕ} (w : Fin n → F256) :
    polyOfWord w ∈ Polynomial.degreeLT F256 n := by
  rw [Polynomial.mem_degreeLT, polyOfWord]
  refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ ↦ ?_
  exact (Polynomial.degree_monomial_le j.1 (w j)).trans_lt (WithBot.coe_lt_coe.mpr j.2)

private lemma coeff_polyOfWord {n : ℕ} (w : Fin n → F256) (j : Fin n) :
    (polyOfWord w).coeff j.1 = w j := by
  rw [polyOfWord, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro s _ hsj
    have hne : s.1 ≠ j.1 := fun h ↦ hsj (Fin.ext h)
    simp [Polynomial.coeff_monomial, hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ j))

private lemma eval_polyOfWord {n : ℕ} (w : Fin n → F256) (x : F256) :
    (polyOfWord w).eval x = ∑ j : Fin n, w j * x ^ j.1 := by
  rw [polyOfWord, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_monomial]

private lemma eq_polyOfWord_of_mem_degreeLT {n : ℕ} {c : F256[X]}
    (hc : c ∈ Polynomial.degreeLT F256 n) {w : Fin n → F256} (hw : ∀ j : Fin n, c.coeff j.1 = w j) :
    c = polyOfWord w := by
  ext m
  by_cases hm : m < n
  · exact (hw ⟨m, hm⟩).trans (coeff_polyOfWord w ⟨m, hm⟩).symm
  · have hdeg : c.degree < (n : WithBot ℕ) := Polynomial.mem_degreeLT.mp hc
    rw [Polynomial.coeff_eq_zero_of_degree_lt
      (hdeg.trans_le (WithBot.coe_le_coe.mpr (show n ≤ m by omega))),
      polyOfWord, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : j.1 ≠ m := by omega
    simp [Polynomial.coeff_monomial, hne]

/-- Parity-check matrix characterization of Facebook's f4 cyclic code (Section 3.4): for
`k + r ≤ 255`, `f4CyclicCode k r` equals the kernel of the $r \times (k + r)$ Vandermonde matrix
on $\{1, \mathbf{z}, \dots, \mathbf{z}^{k + r - 1}\}$. -/
theorem f4CyclicCode_eq_checkedBy_vandermonde {k r : ℕ} (hkr : k + r ≤ 255) :
    f4CyclicCode k r =
      (vandermondeGenMatrix (fun j : Fin (k + r) ↦ z256 ^ j.1) r).checkedBy := by
  ext w
  rw [mem_f4CyclicCode, Matrix.mem_checkedBy_iff]
  constructor
  · rintro ⟨c, hc, hdvd, hcw⟩
    have hc_eq : c = polyOfWord w := eq_polyOfWord_of_mem_degreeLT hc hcw
    have heval := (f4GeneratorPoly_dvd_iff_eval_eq_zero (by omega) c).mp hdvd
    ext i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hci := heval i
    rw [hc_eq, eval_polyOfWord] at hci
    rw [← hci]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [vandermondeGenMatrix_apply, ← pow_mul]
    rw [mul_comm j.1 i.1, mul_comm]
  · intro hmul
    refine ⟨polyOfWord w, polyOfWord_mem_degreeLT w, ?_, coeff_polyOfWord w⟩
    refine (f4GeneratorPoly_dvd_iff_eval_eq_zero (by omega) (polyOfWord w)).mpr fun i ↦ ?_
    rw [eval_polyOfWord]
    have hi := congrFun hmul i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    rw [← hi]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [vandermondeGenMatrix_apply, ← pow_mul]
    rw [mul_comm j.1 i.1, mul_comm]

/-- Dual Reed–Solomon characterization of Facebook's f4 cyclic code (Section 3.4): for
`k + r ≤ 255`, `f4CyclicCode k r` is the Euclidean dual of
`TauCeti.reedSolomonCode (fun j : Fin (k + r) ↦ z256 ^ j.1) r`. -/
theorem f4CyclicCode_eq_dual_reedSolomonCode {k r : ℕ} (hkr : k + r ≤ 255) :
    f4CyclicCode k r =
      Submodule.euclideanDual
        (TauCeti.reedSolomonCode (fun j : Fin (k + r) ↦ z256 ^ j.1) r) := by
  rw [f4CyclicCode_eq_checkedBy_vandermonde hkr,
    Matrix.checkedBy_eq_euclideanDual_generatedBy,
    generatedBy_vandermondeGenMatrix]

/-- Generalized Reed–Solomon realization of Facebook's f4 cyclic code (including $\mathrm{GRS}(14,
10)$ at `k = 10, r = 4`): for `k + r ≤ 255`, `f4CyclicCode k r` equals
`TauCeti.grsCode (fun j : Fin (k + r) ↦ z256 ^ j.1) (TauCeti.grsNodalUnit hα) k`. -/
theorem f4CyclicCode_eq_grsCode {k r : ℕ} (hkr : k + r ≤ 255) :
    f4CyclicCode k r =
      TauCeti.grsCode (fun j : Fin (k + r) ↦ z256 ^ j.1)
        (TauCeti.grsNodalUnit (injective_z256_pow_of_le_255 hkr)) k := by
  have hk_sub : k + r - r = k := Nat.add_sub_cancel k r
  rw [f4CyclicCode_eq_dual_reedSolomonCode hkr,
    dual_reedSolomonCode_eq_grsCode (injective_z256_pow_of_le_255 hkr) (by omega), hk_sub]

/-- Erratum disproof for Section 3.4: for `(n, k) = (14, 10)` (`r = 4`), the paper writes that
Facebook's f4 cyclic code is the dual of an $\mathrm{RS}(A, k)$ code rather than
$\mathrm{RS}(A, n - k) = \mathrm{RS}(A, r)$. For `k = 10`, `f4CyclicCode 10 4` has dimension `10`
whereas `Submodule.euclideanDual (TauCeti.reedSolomonCode (fun j : Fin 14 ↦ z256 ^ j.1) 10)` has
dimension `14 - 10 = 4`, so they are distinct. -/
theorem f4CyclicCode_ten_four_ne_dual_reedSolomonCode_ten :
    f4CyclicCode 10 4 ≠
      Submodule.euclideanDual
        (TauCeti.reedSolomonCode (fun j : Fin 14 ↦ z256 ^ j.1) 10) := by
  intro heq
  have hlhs : Module.finrank F256 (f4CyclicCode 10 4) = 10 := by
    rw [f4CyclicCode_eq_grsCode (by decide),
      TauCeti.finrank_grsCode (injective_z256_pow_of_le_255 (by decide)) _ (by simp)]
  have hrhs : Module.finrank F256
      (Submodule.euclideanDual
        (TauCeti.reedSolomonCode (fun j : Fin 14 ↦ z256 ^ j.1) 10)) = 4 := by
    rw [dual_reedSolomonCode_eq_grsCode (injective_z256_pow_of_le_255 (by decide)) (by decide),
      TauCeti.finrank_grsCode (injective_z256_pow_of_le_255 (by decide)) _ (by simp)]
  have hfin :=
    congrArg (fun C : TauCeti.LinearCode F256 (Fin (10 + 4)) ↦ Module.finrank F256 C) heq
  rw [hlhs, hrhs] at hfin
  omega

end FacebookF4

end Papers.arxiv_2205_11015
