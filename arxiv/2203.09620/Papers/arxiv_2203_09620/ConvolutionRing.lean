module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Adamoudis, K. A. Draziotis, "Message
   recovery attack to NTRU using a lattice independent from the public key", arXiv:2203.09620,
   https://arxiv.org/abs/2203.09620. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convolution Rings, Circulant Products, and NTRU-HPS Encryption

This module formalizes Section 1.1.1–1.1.3 of Marios Adamoudis and K. A. Draziotis,
*Message recovery attack to NTRU using a lattice independent from the public key*
(`arXiv:2203.09620`, `main.tex:78-137`).

## Main definitions

* `ConvRing`, `ConvRingInt`, `ConvRingMod`: the convolution polynomial rings
  `R = ℤ[x] / ⟨x^N - 1⟩` and `R_q = ℤ_q[x] / ⟨x^N - 1⟩` (`main.tex:80-86`), built canonically
  via `AdjoinRoot (X ^ N - 1)`.
* `polyOfVec`, `vecEquivConvRing`, `coeffVec`: the `S`-linear equivalence identifying length-`N`
  vectors with elements of `ConvRing S N`.
* `starMul`: cyclic convolution multiplication `a ⋆ b` (`main.tex:95-102`).
* `circMat`: the row-circulant matrix `C(h) = (Matrix.circulant h)ᵀ` (`main.tex:107-115`).
* `reduceMod`: canonical reduction ring homomorphism `R →+* R_q`.
* `IsTernary`, `IsTernaryCounts`: ternary polynomials `𝒯(d₁, d₂)` (`main.tex:122`).
* `centerLiftInt`, `centerLiftVec`, `InPlaintextRange`: centered lifting into `(-m/2, m/2]`
  (`main.tex:128, 136`).
* `IsNTRUEncryption`: the NTRU-HPS encryption congruence
  `e ≡ p * r ⋆ h + m (mod q)` (, `main.tex:131`).

## Main results

* `polyOfVec_starMul`: `polyOfVec (starMul a b) = polyOfVec a * polyOfVec b`.
* `starMul_eq_vecMul_circMat`: `a ⋆ h = [a] C(h)` (`main.tex:117`).
* `ntru_decrypt_eq`: exact NTRU-HPS decryption correctness under the no-wrap bound
  (`main.tex:136-137`).
-/

public section

namespace Papers.arxiv_2203_09620

open scoped BigOperators Matrix Polynomial

section ConvolutionRing

/-- The ring of convolution polynomials `S[x] / ⟨x^N - 1⟩` over a commutative ring `S`
(`main.tex:80-86`), defined canonically as `AdjoinRoot (X ^ N - 1 : S[X])`. -/
abbrev ConvRing (S : Type*) [CommRing S] (N : ℕ) : Type _ :=
  AdjoinRoot (Polynomial.X ^ N - 1 : S[X])

/-- The integer convolution polynomial ring `R = ℤ[x] / ⟨x^N - 1⟩` (`main.tex:82`). -/
abbrev ConvRingInt (N : ℕ) : Type :=
  ConvRing ℤ N

/-- The modular convolution polynomial ring `R_q = ℤ_q[x] / ⟨x^N - 1⟩` (`main.tex:84`). -/
abbrev ConvRingMod (q N : ℕ) : Type :=
  ConvRing (ZMod q) N

/-- Cyclic star multiplication `a ⋆ b` on coefficient vectors of length `N`, defined by
`(a ⋆ b)_k = ∑ i : Fin N, a i * b (k - i)` (`main.tex:95-102`). -/
def starMul {S : Type*} [CommSemiring S] {N : ℕ} (a b : Fin N → S) : Fin N → S :=
  fun k ↦ ∑ i : Fin N, a i * b (k - i)

/-- Coordinate formula for `starMul`. -/
@[simp]
theorem starMul_apply {S : Type*} [CommSemiring S] {N : ℕ} (a b : Fin N → S) (k : Fin N) :
    starMul a b k = ∑ i : Fin N, a i * b (k - i) := by
  simp only [starMul]

/-- The row-circulant matrix `C(h)` of equation (\ref{formula:circulant}) (`main.tex:107-115`),
whose `(i, j)` entry is `h (j - i)`, defined as `(Matrix.circulant h)ᵀ`. -/
def circMat {S : Type*} {N : ℕ} (h : Fin N → S) : Matrix (Fin N) (Fin N) S :=
  (Matrix.circulant h)ᵀ

/-- Entry formula for `circMat h`: `C(h)_{i, j} = h (j - i)`. -/
@[simp]
theorem circMat_apply {S : Type*} {N : ℕ} (h : Fin N → S) (i j : Fin N) :
    circMat h i j = h (j - i) := by
  simp only [circMat, Matrix.transpose_apply, Matrix.circulant_apply]

/-- Star multiplication agrees with row-vector multiplication by the circulant matrix
`C(h) = (Matrix.circulant h)ᵀ`: `a ⋆ h = [a] C(h)` (`main.tex:117`). -/
theorem starMul_eq_vecMul_circMat {S : Type*} [CommSemiring S] {N : ℕ}
    (a h : Fin N → S) :
    starMul a h = Matrix.vecMul a (circMat h) := by
  funext k
  simp only [starMul_apply, Matrix.vecMul, dotProduct, circMat_apply]

/-- Star multiplication is commutative. -/
theorem starMul_comm {S : Type*} [CommSemiring S] {N : ℕ} (a b : Fin N → S) :
    starMul a b = starMul b a := by
  cases N with
  | zero => exact funext fun k ↦ Fin.elim0 k
  | succ n =>
    funext k
    simp only [starMul_apply]
    refine Fintype.sum_equiv (Equiv.subLeft k) _ _ fun i ↦ ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

/-- Star multiplication is associative. -/
theorem starMul_assoc {S : Type*} [CommSemiring S] {N : ℕ} (a b c : Fin N → S) :
    starMul (starMul a b) c = starMul a (starMul b c) := by
  cases N with
  | zero => exact funext fun k ↦ Fin.elim0 k
  | succ n =>
    funext k
    simp only [starMul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ ?_
    simp only [Equiv.subRight_apply, sub_sub_sub_cancel_right, mul_assoc]

/-- Left distributivity of `starMul` over addition. -/
theorem starMul_add {S : Type*} [CommSemiring S] {N : ℕ} (a b c : Fin N → S) :
    starMul a (b + c) = starMul a b + starMul a c := by
  funext k
  simp only [starMul_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Right distributivity of `starMul` over addition. -/
theorem add_starMul {S : Type*} [CommSemiring S] {N : ℕ} (a b c : Fin N → S) :
    starMul (a + b) c = starMul a c + starMul b c := by
  funext k
  simp only [starMul_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right compatibility of `starMul` with scalar multiplication. -/
theorem starMul_smul {S : Type*} [CommSemiring S] {N : ℕ} (c : S) (a b : Fin N → S) :
    starMul a (c • b) = c • starMul a b := by
  funext k
  simp only [starMul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Left compatibility of `starMul` with scalar multiplication. -/
theorem smul_starMul {S : Type*} [CommSemiring S] {N : ℕ} (c : S) (a b : Fin N → S) :
    starMul (c • a) b = c • starMul a b := by
  rw [starMul_comm, starMul_smul, starMul_comm]

/-- Left negation law for `starMul`. -/
theorem neg_starMul {S : Type*} [CommRing S] {N : ℕ} (a b : Fin N → S) :
    starMul (-a) b = -starMul a b := by
  funext k
  simp only [starMul_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Right negation law for `starMul`. -/
theorem starMul_neg {S : Type*} [CommRing S] {N : ℕ} (a b : Fin N → S) :
    starMul a (-b) = -starMul a b := by
  rw [starMul_comm, neg_starMul, starMul_comm]

/-- Mapping coordinates through a ring homomorphism commutes with `starMul`. -/
theorem map_starMul {S T : Type*} [CommSemiring S] [CommSemiring T] {N : ℕ}
    (φ : S →+* T) (a b : Fin N → S) (k : Fin N) :
    φ (starMul a b k) = starMul (fun i ↦ φ (a i)) (fun i ↦ φ (b i)) k := by
  simp only [starMul_apply, map_sum, map_mul]

private noncomputable def repPoly {S : Type*} [Semiring S] {N : ℕ} (a : Fin N → S) : S[X] :=
  ∑ j : Fin N, Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)

private theorem coeff_repPoly {S : Type*} [Semiring S] {N : ℕ} (a : Fin N → S) (k : ℕ) :
    (repPoly a).coeff k = if h : k < N then a ⟨k, h⟩ else 0 := by
  rw [repPoly, Polynomial.finsetSum_coeff]
  by_cases h : k < N
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨k, h⟩]
    · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
    · intro j _ hj
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with heq
      · exact absurd (Fin.ext heq.symm) hj
      · rfl
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with heq
    · omega
    · rfl

/-- The element of `ConvRing S N` represented by the coefficient vector `a : Fin N → S`. -/
noncomputable def polyOfVec {S : Type*} [CommRing S] {N : ℕ} (a : Fin N → S) : ConvRing S N :=
  AdjoinRoot.mk (Polynomial.X ^ N - 1 : S[X]) (repPoly a)

/-- `polyOfVec` maps `0` to `0`. -/
@[simp]
theorem polyOfVec_zero {S : Type*} [CommRing S] {N : ℕ} :
    polyOfVec (0 : Fin N → S) = 0 := by
  simp only [polyOfVec, repPoly, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]

/-- `polyOfVec` is additive. -/
theorem polyOfVec_add {S : Type*} [CommRing S] {N : ℕ} (a b : Fin N → S) :
    polyOfVec (a + b) = polyOfVec a + polyOfVec b := by
  simp only [polyOfVec, repPoly, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- `polyOfVec` preserves subtraction. -/
theorem polyOfVec_sub {S : Type*} [CommRing S] {N : ℕ} (a b : Fin N → S) :
    polyOfVec (a - b) = polyOfVec a - polyOfVec b := by
  simp only [polyOfVec, repPoly, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

/-- `polyOfVec` preserves negation. -/
theorem polyOfVec_neg {S : Type*} [CommRing S] {N : ℕ} (a : Fin N → S) :
    polyOfVec (-a) = -polyOfVec a := by
  simp only [polyOfVec, repPoly, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]

/-- `polyOfVec` preserves scalar multiplication by `S`. -/
theorem polyOfVec_smul {S : Type*} [CommRing S] {N : ℕ} (c : S) (a : Fin N → S) :
    polyOfVec (c • a) = AdjoinRoot.of _ c * polyOfVec a := by
  simp only [polyOfVec, repPoly, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum,
    AdjoinRoot.mk_C]

/-- Expansion of `polyOfVec a` in the power basis `root^j`. -/
theorem polyOfVec_eq_sum {S : Type*} [CommRing S] {N : ℕ} (a : Fin N → S) :
    polyOfVec a = ∑ j : Fin N, AdjoinRoot.of _ (a j) * AdjoinRoot.root _ ^ (j : ℕ) := by
  simp only [polyOfVec, repPoly, map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]

private theorem root_X_pow_sub_one_pow {S : Type*} [CommRing S] (N : ℕ) :
    (AdjoinRoot.root (Polynomial.X ^ N - 1 : S[X])) ^ N = 1 := by
  have h := AdjoinRoot.mk_self (f := (Polynomial.X ^ N - 1 : S[X]))
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h
  exact h

private theorem root_pow_add_fin {S : Type*} [CommRing S] {N : ℕ} (i j : Fin N) :
    (AdjoinRoot.root (Polynomial.X ^ N - 1 : S[X])) ^ ((i : ℕ) + (j : ℕ)) =
      (AdjoinRoot.root (Polynomial.X ^ N - 1 : S[X])) ^ ((i + j : Fin N) : ℕ) := by
  have hpow : (AdjoinRoot.root (Polynomial.X ^ N - 1 : S[X])) ^ N = 1 :=
    root_X_pow_sub_one_pow N
  have hdiv : ((i : ℕ) + (j : ℕ)) = N * (((i : ℕ) + (j : ℕ)) / N) + ((i : ℕ) + (j : ℕ)) % N :=
    (Nat.div_add_mod _ N).symm
  calc
    (AdjoinRoot.root (Polynomial.X ^ N - 1 : S[X])) ^ ((i : ℕ) + (j : ℕ))
        = (AdjoinRoot.root (Polynomial.X ^ N - 1 : S[X])) ^
            (N * (((i : ℕ) + (j : ℕ)) / N) + ((i : ℕ) + (j : ℕ)) % N) := by rw [← hdiv]
    _ = ((AdjoinRoot.root (Polynomial.X ^ N - 1 : S[X])) ^ N) ^ (((i : ℕ) + (j : ℕ)) / N) *
          (AdjoinRoot.root (Polynomial.X ^ N - 1 : S[X])) ^ (((i : ℕ) + (j : ℕ)) % N) := by
        rw [pow_add, pow_mul]
    _ = (AdjoinRoot.root (Polynomial.X ^ N - 1 : S[X])) ^ ((i + j : Fin N) : ℕ) := by
        rw [hpow, one_pow, one_mul, Fin.val_add]

/-- Multiplication in `ConvRing S N` corresponds to cyclic star multiplication `starMul`
on coefficient vectors (`main.tex:95-102`). -/
theorem polyOfVec_starMul {S : Type*} [CommRing S] {N : ℕ} (a b : Fin N → S) :
    polyOfVec (starMul a b) = polyOfVec a * polyOfVec b := by
  cases N with
  | zero =>
    simp only [polyOfVec_eq_sum, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
  | succ n =>
    rw [polyOfVec_eq_sum, polyOfVec_eq_sum, polyOfVec_eq_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, starMul_apply, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun k ↦ ?_
    have hidx : i + (k - i) = k := add_sub_cancel i k
    simp only [Equiv.subRight_apply]
    calc
      AdjoinRoot.of _ (a i) * AdjoinRoot.of _ (b (k - i)) * AdjoinRoot.root _ ^ (k : ℕ)
          = AdjoinRoot.of _ (a i) * AdjoinRoot.of _ (b (k - i)) *
              AdjoinRoot.root _ ^ ((i + (k - i) : Fin (n + 1)) : ℕ) := by rw [hidx]
      _ = AdjoinRoot.of _ (a i) * AdjoinRoot.of _ (b (k - i)) *
              AdjoinRoot.root _ ^ ((i : ℕ) + ((k - i : Fin (n + 1)) : ℕ)) := by
            rw [← root_pow_add_fin]
      _ = AdjoinRoot.of _ (a i) * AdjoinRoot.root _ ^ (i : ℕ) *
              (AdjoinRoot.of _ (b (k - i)) * AdjoinRoot.root _ ^ ((k - i : Fin (n + 1)) : ℕ)) := by
          rw [pow_add]; ring

private theorem degree_X_pow_sub_one_eq {S : Type*} [CommRing S] [Nontrivial S] {N : ℕ}
    (hN : 0 < N) :
    (Polynomial.X ^ N - 1 : S[X]).degree = (N : WithBot ℕ) := by
  have hlt : (1 : S[X]).degree < (Polynomial.X ^ N : S[X]).degree := by
    rw [Polynomial.degree_one, Polynomial.degree_X_pow]
    exact_mod_cast hN
  rw [sub_eq_add_neg, Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_neg]),
    Polynomial.degree_X_pow]

private theorem degree_repPoly_lt {S : Type*} [CommRing S] [Nontrivial S] {N : ℕ}
    (hN : 0 < N) (a : Fin N → S) :
    (repPoly a).degree < (Polynomial.X ^ N - 1 : S[X]).degree := by
  rw [degree_X_pow_sub_one_eq hN]
  exact (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm ↦ by
    rw [coeff_repPoly, dite_eq_right (not_lt.mpr hm)]

/-- For `N > 0`, `polyOfVec` is injective. -/
theorem polyOfVec_injective {S : Type*} [CommRing S] {N : ℕ} (hN : 0 < N) :
    Function.Injective (polyOfVec (S := S) (N := N)) := by
  intro a b hab
  nontriviality S
  have hmon : (Polynomial.X ^ N - 1 : S[X]).Monic := Polynomial.monic_X_pow_sub_one hN.ne'
  have hsub0 : AdjoinRoot.mk (Polynomial.X ^ N - 1 : S[X]) (repPoly a - repPoly b) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hab
  have hdeg : (repPoly a - repPoly b).degree < (Polynomial.X ^ N - 1 : S[X]).degree :=
    lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
      (max_lt (degree_repPoly_lt hN a) (degree_repPoly_lt hN b))
  have hpoly : repPoly a = repPoly b := by
    by_contra hne
    exact AdjoinRoot.mk_ne_zero_of_degree_lt hmon (sub_ne_zero.mpr hne) hdeg hsub0
  funext k
  have hc := congrArg (fun p : S[X] ↦ p.coeff (k : ℕ)) hpoly
  simpa only [coeff_repPoly, dite_eq_left k.isLt] using hc

/-- For `N > 0`, `polyOfVec` is surjective. -/
theorem polyOfVec_surjective {S : Type*} [CommRing S] {N : ℕ} (hN : 0 < N) :
    Function.Surjective (polyOfVec (S := S) (N := N)) := by
  intro x
  by_cases hS : Nontrivial S
  · have hmon : (Polynomial.X ^ N - 1 : S[X]).Monic := Polynomial.monic_X_pow_sub_one hN.ne'
    refine AdjoinRoot.induction_on (f := Polynomial.X ^ N - 1) x fun p ↦ ?_
    let r : S[X] := p %ₘ (Polynomial.X ^ N - 1 : S[X])
    have hrdeg : r.degree < (Polynomial.X ^ N - 1 : S[X]).degree :=
      Polynomial.degree_modByMonic_lt p hmon
    have hmk : AdjoinRoot.mk (Polynomial.X ^ N - 1 : S[X]) r =
        AdjoinRoot.mk (Polynomial.X ^ N - 1 : S[X]) p := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨-(p /ₘ (Polynomial.X ^ N - 1 : S[X])), ?_⟩
      have hdiv := Polynomial.modByMonic_add_div p (Polynomial.X ^ N - 1 : S[X])
      linear_combination hdiv
    refine ⟨fun j : Fin N ↦ r.coeff (j : ℕ), ?_⟩
    rw [← hmk]
    simp only [polyOfVec]
    congr 1
    ext k
    rw [coeff_repPoly]
    by_cases hk : k < N
    · simp only [dite_eq_left hk]
    · simp only [dite_eq_right hk]
      rw [degree_X_pow_sub_one_eq hN] at hrdeg
      exact (Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hrdeg
        (by exact_mod_cast le_of_not_gt hk))).symm
  · have : Subsingleton S := not_nontrivial_iff_subsingleton.mp hS
    refine ⟨0, ?_⟩
    refine AdjoinRoot.induction_on (f := Polynomial.X ^ N - 1) x fun p ↦ ?_
    have hp : p = 0 := Subsingleton.elim p 0
    rw [hp, map_zero, polyOfVec_zero]

/-- The `S`-linear map `(Fin N → S) →ₗ[S] ConvRing S N` sending a vector to its convolution
polynomial. -/
noncomputable def polyOfVecLinearMap (S : Type*) [CommRing S] (N : ℕ) :
    (Fin N → S) →ₗ[S] ConvRing S N where
  toFun := polyOfVec
  map_add' := polyOfVec_add
  map_smul' c a := by
    rw [RingHom.id_apply, polyOfVec_smul, Algebra.smul_def, AdjoinRoot.algebraMap_eq]

/-- The canonical `S`-linear equivalence `(Fin N → S) ≃ₗ[S] ConvRing S N` for `N > 0`
(`main.tex:88-90`). -/
noncomputable def vecEquivConvRing (S : Type*) [CommRing S] {N : ℕ} (hN : 0 < N) :
    (Fin N → S) ≃ₗ[S] ConvRing S N :=
  LinearEquiv.ofBijective (polyOfVecLinearMap S N)
    ⟨polyOfVec_injective hN, polyOfVec_surjective hN⟩

/-- `vecEquivConvRing` applies as `polyOfVec`. -/
@[simp]
theorem vecEquivConvRing_apply (S : Type*) [CommRing S] {N : ℕ} (hN : 0 < N) (a : Fin N → S) :
    vecEquivConvRing S hN a = polyOfVec a := by
  simp only [vecEquivConvRing, polyOfVecLinearMap, LinearEquiv.ofBijective_apply, LinearMap.coe_mk,
    AddHom.coe_mk]

/-- The coefficient vector of an element of `ConvRing S N` (`main.tex:90`). -/
noncomputable def coeffVec {S : Type*} [CommRing S] {N : ℕ} (hN : 0 < N) :
    ConvRing S N →ₗ[S] (Fin N → S) :=
  (vecEquivConvRing S hN).symm.toLinearMap

/-- `coeffVec` is left-inverse to `polyOfVec`. -/
@[simp]
theorem coeffVec_polyOfVec {S : Type*} [CommRing S] {N : ℕ} (hN : 0 < N) (a : Fin N → S) :
    coeffVec hN (polyOfVec a) = a := by
  simpa only [coeffVec, LinearEquiv.coe_coe, vecEquivConvRing_apply] using
    (vecEquivConvRing S hN).symm_apply_apply a

/-- `polyOfVec` is left-inverse to `coeffVec`. -/
@[simp]
theorem polyOfVec_coeffVec {S : Type*} [CommRing S] {N : ℕ} (hN : 0 < N) (x : ConvRing S N) :
    polyOfVec (coeffVec hN x) = x := by
  simpa only [coeffVec, LinearEquiv.coe_coe, vecEquivConvRing_apply] using
    (vecEquivConvRing S hN).apply_symm_apply x

/-- `coeffVec` turns multiplication in `ConvRing S N` into `starMul`. -/
theorem coeffVec_mul {S : Type*} [CommRing S] {N : ℕ} (hN : 0 < N) (x y : ConvRing S N) :
    coeffVec hN (x * y) = starMul (coeffVec hN x) (coeffVec hN y) := by
  apply polyOfVec_injective hN
  rw [polyOfVec_coeffVec, polyOfVec_starMul, polyOfVec_coeffVec, polyOfVec_coeffVec]

/-- The canonical modular reduction homomorphism `R →+* R_q` (`main.tex:83-85`). -/
noncomputable def reduceMod (q N : ℕ) : ConvRingInt N →+* ConvRingMod q N :=
  AdjoinRoot.lift
    ((AdjoinRoot.of (Polynomial.X ^ N - 1 : (ZMod q)[X])).comp (Int.castRingHom (ZMod q)))
    (AdjoinRoot.root (Polynomial.X ^ N - 1 : (ZMod q)[X]))
    (by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one,
        root_X_pow_sub_one_pow, sub_self])

/-- `reduceMod` acts coordinatewise on `polyOfVec`. -/
theorem reduceMod_polyOfVec (q N : ℕ) (a : Fin N → ℤ) :
    reduceMod q N (polyOfVec a) = polyOfVec (fun i ↦ (a i : ZMod q)) := by
  rw [polyOfVec_eq_sum, polyOfVec_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, reduceMod, AdjoinRoot.lift_of, AdjoinRoot.lift_root]
  simp only [RingHom.comp_apply, Int.coe_castRingHom]

/-- `reduceMod` pulls natural-number scalar multiples out of `polyOfVec`. -/
theorem reduceMod_polyOfVec_natSmul (q N p : ℕ) (a : Fin N → ℤ) :
    reduceMod q N (polyOfVec ((p : ℤ) • a)) =
      (p : ConvRingMod q N) * reduceMod q N (polyOfVec a) := by
  rw [polyOfVec_smul, map_mul]
  have hp : reduceMod q N (AdjoinRoot.of (Polynomial.X ^ N - 1 : ℤ[X]) (p : ℤ)) =
      (p : ConvRingMod q N) := by
    have h1 : AdjoinRoot.of (Polynomial.X ^ N - 1 : ℤ[X]) (p : ℤ) = (p : ConvRingInt N) := by
      simp only [map_natCast]
    rw [h1, map_natCast]
  rw [hp]

/-- Equality in `R_q` of two integer coefficient vectors holds iff they agree coordinatewise
modulo `q`. -/
theorem reduceMod_polyOfVec_eq_iff {q N : ℕ} (hN : 0 < N) (a b : Fin N → ℤ) :
    reduceMod q N (polyOfVec a) = reduceMod q N (polyOfVec b) ↔
      ∀ i : Fin N, (a i : ZMod q) = (b i : ZMod q) := by
  rw [reduceMod_polyOfVec, reduceMod_polyOfVec, (polyOfVec_injective hN).eq_iff, funext_iff]

/-- Equivalence between `reduceMod q N (polyOfVec a) = reduceMod q N (polyOfVec b)` and the
existence of an integer quotient vector `v` with `a = b + q • v`. -/
theorem reduceMod_polyOfVec_eq_iff_exists_quot {q N : ℕ} (hN : 0 < N) (a b : Fin N → ℤ) :
    reduceMod q N (polyOfVec a) = reduceMod q N (polyOfVec b) ↔
      ∃ v : Fin N → ℤ, a = b + (q : ℤ) • v := by
  rw [reduceMod_polyOfVec_eq_iff hN]
  constructor
  · intro h
    have hdvd : ∀ i : Fin N, (q : ℤ) ∣ a i - b i := fun i ↦ by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, h i]
    choose v hv using hdvd
    refine ⟨v, funext fun i ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hv i]
  · rintro ⟨v, rfl⟩ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]

end ConvolutionRing

section NTRUHPS

/-- A vector `v : Fin N → ℤ` is ternary if all its entries lie in `{-1, 0, 1}` (`main.tex:122`). -/
def IsTernary {N : ℕ} (v : Fin N → ℤ) : Prop :=
  ∀ i : Fin N, v i = -1 ∨ v i = 0 ∨ v i = 1

/-- Characterization of `IsTernary`. -/
theorem isTernary_iff {N : ℕ} {v : Fin N → ℤ} :
    IsTernary v ↔ ∀ i : Fin N, v i = -1 ∨ v i = 0 ∨ v i = 1 := by
  rfl

/-- The ternary polynomial set `𝒯(d₁, d₂)` of vectors with `d₁` entries equal to `1`, `d₂` entries
equal to `-1`, and remaining entries `0` (`main.tex:122`). -/
def IsTernaryCounts {N : ℕ} (d₁ d₂ : ℕ) (v : Fin N → ℤ) : Prop :=
  IsTernary v ∧
    (Finset.univ.filter fun i : Fin N ↦ v i = 1).card = d₁ ∧
    (Finset.univ.filter fun i : Fin N ↦ v i = -1).card = d₂

/-- Characterization of `IsTernaryCounts`. -/
theorem isTernaryCounts_iff {N : ℕ} {d₁ d₂ : ℕ} {v : Fin N → ℤ} :
    IsTernaryCounts d₁ d₂ v ↔
      IsTernary v ∧
        (Finset.univ.filter fun i : Fin N ↦ v i = 1).card = d₁ ∧
        (Finset.univ.filter fun i : Fin N ↦ v i = -1).card = d₂ := by
  rfl

/-- Every entry of a ternary vector satisfies `(v i)^2 ≤ 1`. -/
theorem IsTernary.sq_le_one {N : ℕ} {v : Fin N → ℤ} (hv : IsTernary v) (i : Fin N) :
    (v i) ^ 2 ≤ 1 := by
  rcases hv i with h | h | h <;> simp [h]

/-- Centered lift of a residue `x : ZMod m` into the interval `(-m/2, m/2]` (`main.tex:128, 136`).
For `m > 0`, returns `x.val` when `2 * x.val ≤ m` and `x.val - m` otherwise. -/
def centerLiftInt (m : ℕ) (x : ZMod m) : ℤ :=
  if 2 * x.val ≤ m then (x.val : ℤ) else (x.val : ℤ) - (m : ℤ)

/-- Reducing `centerLiftInt m x` modulo `m` recovers `x`. -/
theorem centerLiftInt_cast {m : ℕ} [NeZero m] (x : ZMod m) :
    ((centerLiftInt m x : ℤ) : ZMod m) = x := by
  unfold centerLiftInt
  split_ifs
  · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  · simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self, sub_zero]

/-- For `m > 0`, `centerLiftInt m x` lies in `(-m/2, m/2]`, expressed in integer form as
`-m < 2 * centerLiftInt m x ≤ m`. -/
theorem centerLiftInt_bounds {m : ℕ} (hm : 0 < m) (x : ZMod m) :
    -(m : ℤ) < 2 * centerLiftInt m x ∧ 2 * centerLiftInt m x ≤ (m : ℤ) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hlt : x.val < m := ZMod.val_lt x
  unfold centerLiftInt
  split_ifs with h
  · constructor <;> omega
  · constructor <;> omega

/-- If an integer `z` already lies in `(-m/2, m/2]`, centerlifting `z mod m` returns `z`. -/
theorem centerLiftInt_intCast {m : ℕ} (hm : 0 < m) {z : ℤ}
    (hlo : -(m : ℤ) < 2 * z) (hhi : 2 * z ≤ (m : ℤ)) :
    centerLiftInt m (z : ZMod m) = z := by
  have : NeZero m := ⟨hm.ne'⟩
  have hbounds := centerLiftInt_bounds hm (z : ZMod m)
  have hcast : ((centerLiftInt m (z : ZMod m) - z : ℤ) : ZMod m) = 0 := by
    rw [Int.cast_sub, centerLiftInt_cast, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  linarith

/-- Coordinatewise centerlift of a vector in `(Fin N → ZMod m)` into `Fin N → ℤ`. -/
def centerLiftVec {N : ℕ} (m : ℕ) (v : Fin N → ZMod m) : Fin N → ℤ :=
  fun i ↦ centerLiftInt m (v i)

/-- Coordinate evaluation of `centerLiftVec`. -/
@[simp]
theorem centerLiftVec_apply {N : ℕ} (m : ℕ) (v : Fin N → ZMod m) (i : Fin N) :
    centerLiftVec m v i = centerLiftInt m (v i) := by
  simp only [centerLiftVec]

/-- Plaintext coefficient range `(-p/2, p/2]`, i.e., `-p < 2 * m i ≤ p` for all coordinates `i`
(`main.tex:128`). For odd `p`, this equals `[-(p-1)/2, (p-1)/2]`. -/
def InPlaintextRange {N : ℕ} (p : ℕ) (m : Fin N → ℤ) : Prop :=
  ∀ i : Fin N, -(p : ℤ) < 2 * m i ∧ 2 * m i ≤ (p : ℤ)

/-- Characterization of `InPlaintextRange`. -/
theorem inPlaintextRange_iff {N : ℕ} {p : ℕ} {m : Fin N → ℤ} :
    InPlaintextRange p m ↔ ∀ i : Fin N, -(p : ℤ) < 2 * m i ∧ 2 * m i ≤ (p : ℤ) := by
  rfl

/-- For `p = 3`, `InPlaintextRange 3 m` holds if and only if `m` is ternary (`main.tex:128`). -/
theorem inPlaintextRange_three_iff_isTernary {N : ℕ} (m : Fin N → ℤ) :
    InPlaintextRange 3 m ↔ IsTernary m := by
  constructor
  · intro h i
    have hi := h i
    omega
  · intro h i
    rcases h i with hi | hi | hi <;> omega

/-- The NTRU-HPS encryption congruence `e ≡ p * r ⋆ h + m (mod q)` in `R_q`
(, `main.tex:131`). -/
def IsNTRUEncryption {N : ℕ} (p q : ℕ) (h r m e : Fin N → ℤ) : Prop :=
  reduceMod q N (polyOfVec e) =
    (p : ConvRingMod q N) * reduceMod q N (polyOfVec r) * reduceMod q N (polyOfVec h) +
      reduceMod q N (polyOfVec m)

/-- Projection lemma for `IsNTRUEncryption`: extracts the defining congruence in `R_q`. -/
theorem IsNTRUEncryption.reduceMod_eq {N p q : ℕ} {h r m e : Fin N → ℤ}
    (he : IsNTRUEncryption p q h r m e) :
    reduceMod q N (polyOfVec e) =
      (p : ConvRingMod q N) * reduceMod q N (polyOfVec r) * reduceMod q N (polyOfVec h) +
        reduceMod q N (polyOfVec m) := by
  exact he

/-- Coordinatewise characterization of `IsNTRUEncryption` for `N > 0`. -/
theorem isNTRUEncryption_iff {N : ℕ} (hN : 0 < N) (p q : ℕ) (h r m e : Fin N → ℤ) :
    IsNTRUEncryption p q h r m e ↔
      ∀ k : Fin N, (e k : ZMod q) =
        (p : ZMod q) * ((starMul r h k : ℤ) : ZMod q) + (m k : ZMod q) := by
  unfold IsNTRUEncryption
  have hrhs :
      (p : ConvRingMod q N) * reduceMod q N (polyOfVec r) * reduceMod q N (polyOfVec h) +
          reduceMod q N (polyOfVec m) =
        reduceMod q N (polyOfVec ((p : ℤ) • starMul r h + m)) := by
    rw [polyOfVec_add, polyOfVec_smul, polyOfVec_starMul, map_add, map_mul, map_mul]
    have hp : reduceMod q N (AdjoinRoot.of _ (p : ℤ)) = (p : ConvRingMod q N) := by
      have h1 : AdjoinRoot.of (Polynomial.X ^ N - 1 : ℤ[X]) (p : ℤ) = (p : ConvRingInt N) := by
        simp only [map_natCast]
      rw [h1, map_natCast]
    rw [hp, mul_assoc]
  rw [hrhs, reduceMod_polyOfVec_eq_iff hN]
  refine forall_congr' fun k ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]

/-- NTRU-HPS decryption correctness (`main.tex:136-137`): if `f` has inverses `Fq` in `R_q` and
`Fp` in `R_p`, `h ≡ Fq ⋆ g (mod q)`, `e ≡ p r ⋆ h + m (mod q)`, `m` lies in the plaintext range
`(-p/2, p/2]`, and the intermediate polynomial `p * r ⋆ g + f ⋆ m` lies in `(-q/2, q/2]`, then
computing `a' = centerLift_q(f ⋆ e mod q)` and `centerLift_p(Fp ⋆ a' mod p)` recovers `m`. -/
theorem ntru_decrypt_eq {N : ℕ} (hN : 0 < N) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {f g Fq Fp h r m e : Fin N → ℤ}
    (hFq : reduceMod q N (polyOfVec f) * reduceMod q N (polyOfVec Fq) = 1)
    (hFp : reduceMod p N (polyOfVec Fp) * reduceMod p N (polyOfVec f) = 1)
    (hh : reduceMod q N (polyOfVec h) =
      reduceMod q N (polyOfVec Fq) * reduceMod q N (polyOfVec g))
    (hm : InPlaintextRange p m)
    (he : IsNTRUEncryption p q h r m e)
    (hnowrap : InPlaintextRange q ((p : ℤ) • starMul r g + starMul f m)) :
    centerLiftVec p (fun i ↦
      ((starMul Fp (centerLiftVec q (fun j ↦ ((starMul f e j : ℤ) : ZMod q))) i : ℤ) :
        ZMod p)) = m := by
  have hfe : reduceMod q N (polyOfVec (starMul f e)) =
      reduceMod q N (polyOfVec ((p : ℤ) • starMul r g + starMul f m)) := by
    rw [polyOfVec_starMul, map_mul, he, mul_add, hh]
    have hfg : reduceMod q N (polyOfVec f) *
        ((p : ConvRingMod q N) * reduceMod q N (polyOfVec r) *
          (reduceMod q N (polyOfVec Fq) * reduceMod q N (polyOfVec g))) =
        (p : ConvRingMod q N) * reduceMod q N (polyOfVec r) * reduceMod q N (polyOfVec g) := by
      calc
        reduceMod q N (polyOfVec f) *
            ((p : ConvRingMod q N) * reduceMod q N (polyOfVec r) *
              (reduceMod q N (polyOfVec Fq) * reduceMod q N (polyOfVec g)))
            = (reduceMod q N (polyOfVec f) * reduceMod q N (polyOfVec Fq)) *
                ((p : ConvRingMod q N) * reduceMod q N (polyOfVec r) *
                  reduceMod q N (polyOfVec g)) := by ring
        _ = (p : ConvRingMod q N) * reduceMod q N (polyOfVec r) *
              reduceMod q N (polyOfVec g) := by rw [hFq, one_mul]
    rw [hfg, polyOfVec_add, polyOfVec_smul, polyOfVec_starMul, polyOfVec_starMul, map_add,
      map_mul, map_mul, map_mul]
    have hpcast : reduceMod q N (AdjoinRoot.of _ (p : ℤ)) = (p : ConvRingMod q N) := by
      have h1 : AdjoinRoot.of (Polynomial.X ^ N - 1 : ℤ[X]) (p : ℤ) = (p : ConvRingInt N) := by
        simp only [map_natCast]
      rw [h1, map_natCast]
    rw [hpcast, mul_assoc]
  have hfe_coord := (reduceMod_polyOfVec_eq_iff hN _ _).mp hfe
  have ha' : centerLiftVec q (fun j ↦ ((starMul f e j : ℤ) : ZMod q)) =
      (p : ℤ) • starMul r g + starMul f m := by
    funext j
    rw [centerLiftVec_apply, hfe_coord j]
    exact centerLiftInt_intCast hq (hnowrap j).1 (hnowrap j).2
  rw [ha']
  have hmodp : reduceMod p N (polyOfVec (starMul Fp ((p : ℤ) • starMul r g + starMul f m))) =
      reduceMod p N (polyOfVec m) := by
    rw [polyOfVec_starMul, map_mul, polyOfVec_add, polyOfVec_smul, polyOfVec_starMul, map_add,
      map_mul, map_mul]
    have hp0 : reduceMod p N (AdjoinRoot.of _ (p : ℤ)) = 0 := by
      have h1 : AdjoinRoot.of (Polynomial.X ^ N - 1 : ℤ[X]) (p : ℤ) = (p : ConvRingInt N) := by
        simp only [map_natCast]
      rw [h1, map_natCast]
      have h2 : (p : ConvRingMod p N) = AdjoinRoot.of _ (p : ZMod p) := by simp only [map_natCast]
      rw [h2, ZMod.natCast_self, map_zero]
    rw [hp0, zero_mul, zero_add, polyOfVec_starMul, map_mul, ← mul_assoc, hFp, one_mul]
  have hmodp_coord := (reduceMod_polyOfVec_eq_iff hN _ _).mp hmodp
  funext i
  rw [centerLiftVec_apply, hmodp_coord i]
  exact centerLiftInt_intCast hp (hm i).1 (hm i).2

end NTRUHPS

end Papers.arxiv_2203_09620
