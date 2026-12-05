module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Moshaiov, "An alternative proof for the
   irreducibility of the p-th cyclotomic polynomial", arXiv:2210.15467 (v1),
   https://arxiv.org/abs/2210.15467. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15467.CirculantDetModPrime
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Kronecker's Lemma via Circulant Determinants

This module formalizes Kronecker's Lemma and its proof from Tom Moshaiov's note
*An alternative proof for the irreducibility of the $p$-th cyclotomic polynomial*
(`arXiv:2210.15467v1`).

## Main declarations

- `Papers.arxiv_2210_15467.rootOfUnityVec`: the nonzero vector
  $(1, \zeta, \zeta^2, \dots, \zeta^{p-1})^T$ in $\mathbb{C}^p$.
- `Papers.arxiv_2210_15467.rowCirculant_mulVec_rootOfUnityVec`:
  vanishing of `Matrix.rowCirculant a *ᵥ rootOfUnityVec ζ p` when $\zeta^p = 1$ and
  $\sum_{j=0}^{p-1} a_j \zeta^j = 0$.
- `Papers.arxiv_2210_15467.det_rowCirculant_int_eq_zero_of_sum_rootOfUnity`:
  vanishing of `(Matrix.rowCirculant a).det` under the same hypothesis.
- `Papers.arxiv_2210_15467.kronecker_lemma_sum`: Kronecker's lemma for integer linear
  relations at $e^{2\pi i / p}$.
- `Papers.arxiv_2210_15467.kronecker_lemma_poly`: Kronecker's lemma for integer polynomials
  vanishing at any primitive $p$-th root of unity.
- `Papers.arxiv_2210_15467.kronecker_lemma_equiv`: equivalence between the two formulations.

## Source correspondence

- `main.tex` (`arXiv:2210.15467v1`):
  - Lemma (Kronecker) (lines 65–69): `kronecker_lemma_sum`, `kronecker_lemma_poly`,
    `kronecker_lemma_equiv`.
  - Proof of Lemma (lines 102–116): `rootOfUnityVec`, `rootOfUnityVec_ne_zero`,
    `rowCirculant_mulVec_rootOfUnityVec`, `det_rowCirculant_int_eq_zero_of_sum_rootOfUnity`,
    `kronecker_lemma_of_pow_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_15467

open scoped BigOperators Matrix Polynomial

/-! ### Kernel vector and determinant vanishing -/

/-- The Vandermonde column vector `(1, ζ, ζ^2, ..., ζ^(p-1))` in `Fin p → ℂ`. -/
def rootOfUnityVec (ζ : ℂ) (p : ℕ) : Fin p → ℂ :=
  fun j ↦ ζ ^ (j : ℕ)

/-- Definitional expansion of `rootOfUnityVec`. -/
theorem rootOfUnityVec_def (ζ : ℂ) (p : ℕ) :
    rootOfUnityVec ζ p = fun j : Fin p ↦ ζ ^ (j : ℕ) := by
  rfl

@[simp]
theorem rootOfUnityVec_apply (ζ : ℂ) (p : ℕ) (j : Fin p) :
    rootOfUnityVec ζ p j = ζ ^ (j : ℕ) := by
  rfl

/-- For `p ≠ 0`, `rootOfUnityVec ζ p` is nonzero because its `0`-th entry equals `1`. -/
theorem rootOfUnityVec_ne_zero (ζ : ℂ) {p : ℕ} [NeZero p] :
    rootOfUnityVec ζ p ≠ 0 := by
  intro h0
  have hzero := congrFun h0 0
  simp at hzero

/-- If `ζ ^ p = 1` and `∑ j, a j * ζ ^ j = 0`, then `rootOfUnityVec ζ p` lies in the kernel
of the row-circulant matrix `Matrix.rowCirculant (fun j ↦ (a j : ℂ))`. -/
theorem rowCirculant_mulVec_rootOfUnityVec {p : ℕ} {ζ : ℂ} (hζ : ζ ^ p = 1) (a : Fin p → ℤ)
    (hsum : ∑ j : Fin p, (a j : ℂ) * ζ ^ (j : ℕ) = 0) :
    Matrix.rowCirculant (fun j ↦ (a j : ℂ)) *ᵥ rootOfUnityVec ζ p = 0 := by
  rw [rootOfUnityVec_def, Matrix.rowCirculant_mulVec_pow hζ, Matrix.eval_circulantPoly, hsum,
    zero_smul]

/-- Consequently, `(Matrix.rowCirculant a).det = 0` in `ℤ` whenever `ζ ^ p = 1` and
`∑ j, (a j : ℂ) * ζ ^ j = 0`. -/
theorem det_rowCirculant_int_eq_zero_of_sum_rootOfUnity {p : ℕ} [NeZero p] {ζ : ℂ}
    (hζ : ζ ^ p = 1) (a : Fin p → ℤ)
    (hsum : ∑ j : Fin p, (a j : ℂ) * ζ ^ (j : ℕ) = 0) :
    (Matrix.rowCirculant a).det = 0 := by
  have hdetC : (Matrix.rowCirculant (fun j ↦ (a j : ℂ))).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨rootOfUnityVec ζ p, rootOfUnityVec_ne_zero ζ,
      rowCirculant_mulVec_rootOfUnityVec hζ a hsum⟩
  have hcast : ((Matrix.rowCirculant a).det : ℂ) = 0 := by
    have hmap : ((Matrix.rowCirculant a).det : ℂ) =
        (Matrix.rowCirculant (fun j ↦ (a j : ℂ))).det := by
      have h := RingHom.map_det (Int.castRingHom ℂ) (Matrix.rowCirculant a)
      simpa [RingHom.mapMatrix_apply, Matrix.map_rowCirculant] using h
    exact hmap.trans hdetC
  exact Int.cast_eq_zero.mp hcast

/-! ### Kronecker's Lemma and equivalence of formulations -/

/-- General root-of-unity form of Moshaiov's proof of Kronecker's lemma: if `p` is prime,
`ζ ^ p = 1`, and `∑ j, (a j : ℂ) * ζ ^ j = 0`, then `p ∣ ∑ j, a j`. -/
theorem kronecker_lemma_of_pow_eq_one {p : ℕ} (hp : p.Prime) {ζ : ℂ} (hζ : ζ ^ p = 1)
    (a : Fin p → ℤ) (hsum : ∑ j : Fin p, (a j : ℂ) * ζ ^ (j : ℕ) = 0) :
    (p : ℤ) ∣ ∑ j : Fin p, a j := by
  have hp_ne : NeZero p := ⟨hp.ne_zero⟩
  have hdet0 : (Matrix.rowCirculant a).det = 0 :=
    det_rowCirculant_int_eq_zero_of_sum_rootOfUnity hζ a hsum
  have hclaim : (p : ℤ) ∣ ∑ j : Fin p, a j ^ p := by
    have h := circulant_det_mod_prime_int hp a
    rw [hdet0, zero_sub, dvd_neg] at h
    exact h
  have hflt : (p : ℤ) ∣ ∑ j : Fin p, a j ^ p - ∑ j : Fin p, a j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ ↦ ?_
    have hmod : a j ^ p ≡ a j [ZMOD p] := Int.ModEq.pow_prime_eq_self hp (a j)
    exact (Int.modEq_iff_dvd.mp hmod.symm)
  have hsub := dvd_sub hclaim hflt
  simpa using hsub

private lemma exp_two_pi_I_mul_div_eq_pow (p : ℕ) (j : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / p) =
      Complex.exp (2 * Real.pi * Complex.I / p) ^ j := by
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

/-- **Lemma (Kronecker), sum form**: for prime `p` and `a : Fin p → ℤ`, if
`∑ j, a j * exp (2π i j / p) = 0`, then `p ∣ ∑ j, a j`. -/
theorem kronecker_lemma_sum {p : ℕ} (hp : p.Prime) (a : Fin p → ℤ)
    (hsum : ∑ j : Fin p,
      (a j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / p) = 0) :
    (p : ℤ) ∣ ∑ j : Fin p, a j := by
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p :=
    Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hsum' :
      ∑ j : Fin p, (a j : ℂ) * (Complex.exp (2 * Real.pi * Complex.I / p)) ^ (j : ℕ) = 0 := by
    simpa [exp_two_pi_I_mul_div_eq_pow] using hsum
  exact kronecker_lemma_of_pow_eq_one hp hprim.pow_eq_one a hsum'

private lemma pow_mod_eq_of_pow_eq_one {ζ : ℂ} {p : ℕ} (hζ : ζ ^ p = 1) (n : ℕ) :
    ζ ^ n = ζ ^ (n % p) := by
  conv_lhs => rw [← Nat.div_add_mod n p]
  rw [pow_add, pow_mul, hζ, one_pow, one_mul]

private lemma collapse_poly_mod_prime {p : ℕ} (hp : p.Prime) (f : ℤ[X]) {ζ : ℂ}
    (hζ : ζ ^ p = 1) :
    ∃ b : Fin p → ℤ,
      (∑ r : Fin p, b r = f.eval 1) ∧
      (∑ r : Fin p, (b r : ℂ) * ζ ^ (r : ℕ) = Polynomial.aeval ζ f) := by
  let modP : ℕ → Fin p := fun n ↦ ⟨n % p, Nat.mod_lt n hp.pos⟩
  let b : Fin p → ℤ := fun r ↦ ∑ n ∈ f.support with modP n = r, f.coeff n
  refine ⟨b, ?_, ?_⟩
  · have hsum : ∑ r : Fin p, b r = ∑ n ∈ f.support, f.coeff n :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    rw [hsum, Polynomial.eval_eq_sum]
    refine Finset.sum_congr rfl fun n _ ↦ by simp
  · have hcoe : ∀ r : Fin p,
        (b r : ℂ) * ζ ^ (r : ℕ) =
          ∑ n ∈ f.support with modP n = r, (f.coeff n : ℂ) * ζ ^ n := by
      intro r
      simp only [b, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hmod : (n % p : ℕ) = r.1 := congrArg Fin.val (Finset.mem_filter.mp hn).2
      rw [← hmod, ← pow_mod_eq_of_pow_eq_one hζ n]
    simp_rw [hcoe]
    have hsum :
        ∑ r : Fin p, ∑ n ∈ f.support with modP n = r, (f.coeff n : ℂ) * ζ ^ n =
          ∑ n ∈ f.support, (f.coeff n : ℂ) * ζ ^ n :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    rw [hsum, Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
    rfl

/-- **Lemma (Kronecker), polynomial form**: for prime `p`, if `f : ℤ[X]` vanishes at some
primitive `p`-th root of unity `ζ : ℂ`, then `p ∣ f.eval 1`. -/
theorem kronecker_lemma_poly {p : ℕ} (hp : p.Prime) (f : ℤ[X]) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (hroot : Polynomial.aeval ζ f = 0) :
    (p : ℤ) ∣ f.eval 1 := by
  obtain ⟨b, hsum_b, haeval_b⟩ := collapse_poly_mod_prime hp f hζ.pow_eq_one
  rw [← hsum_b]
  exact kronecker_lemma_of_pow_eq_one hp hζ.pow_eq_one b (haeval_b.trans hroot)

/-- Equivalence between the integer-sum formulation and the primitive-root polynomial formulation
of Kronecker's lemma for prime `p`. -/
theorem kronecker_lemma_equiv {p : ℕ} (hp : p.Prime) :
    (∀ a : Fin p → ℤ,
        (∑ j : Fin p,
          (a j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / p) = 0) →
        (p : ℤ) ∣ ∑ j : Fin p, a j) ↔
      (∀ (f : ℤ[X]) (ζ : ℂ), IsPrimitiveRoot ζ p → Polynomial.aeval ζ f = 0 →
        (p : ℤ) ∣ f.eval 1) := by
  constructor
  · intro hsum_form f ζ hζ hroot
    obtain ⟨b, hsum_b, haeval_b⟩ := collapse_poly_mod_prime hp f hζ.pow_eq_one
    have hprim_iff := (Complex.isPrimitiveRoot_iff ζ p hp.ne_zero).mp hζ
    obtain ⟨k, _, hk_cop, rfl⟩ := hprim_iff
    have hk_pos : 0 < p := hp.pos
    have : NeZero p := ⟨hp.ne_zero⟩
    have : Fact p.Prime := ⟨hp⟩
    have hk_ne0 : (k : ZMod p) ≠ 0 := by
      intro hz
      rw [ZMod.natCast_eq_zero_iff] at hz
      have h1 : p ∣ Nat.gcd k p := Nat.dvd_gcd hz dvd_rfl
      rw [hk_cop.gcd_eq_one] at h1
      exact hp.ne_one (Nat.dvd_one.mp h1)
    let mulK : Fin p ≃ Fin p :=
      { toFun := fun r ↦ ⟨(k * r.1) % p, Nat.mod_lt _ hp.pos⟩
        invFun := fun j ↦ ⟨(((k : ZMod p)⁻¹).val * j.1) % p, Nat.mod_lt _ hp.pos⟩
        left_inv := fun r ↦ by
          ext
          have hz : ((k : ZMod p)⁻¹ * (k : ZMod p)) * (r.1 : ZMod p) = (r.1 : ZMod p) := by
            rw [inv_mul_cancel₀ hk_ne0, one_mul]
          have hcoe :
              ((((k : ZMod p)⁻¹).val * ((k * r.1) % p) : ℕ) : ZMod p) = ((r.1 : ℕ) : ZMod p) := by
            simpa [Nat.cast_mul, ZMod.natCast_mod, mul_assoc] using hz
          rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq] at hcoe
          simpa [Nat.mod_eq_of_lt r.2] using hcoe
        right_inv := fun j ↦ by
          ext
          have hz : (k : ZMod p) * ((k : ZMod p)⁻¹ * (j.1 : ZMod p)) = (j.1 : ZMod p) := by
            rw [← mul_assoc, mul_inv_cancel₀ hk_ne0, one_mul]
          have hcoe :
              ((k * ((((k : ZMod p)⁻¹).val * j.1) % p) : ℕ) : ZMod p) = ((j.1 : ℕ) : ZMod p) := by
            simpa [Nat.cast_mul, ZMod.natCast_mod, mul_assoc] using hz
          rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq] at hcoe
          simpa [Nat.mod_eq_of_lt j.2] using hcoe }
    let a : Fin p → ℤ := fun j ↦ b (mulK.symm j)
    have hsum_eq : ∑ j : Fin p, a j = f.eval 1 := by
      rw [← hsum_b]
      exact Fintype.sum_equiv mulK.symm _ _ fun j ↦ rfl
    have hpow_exp :
        ∀ r : Fin p,
          (Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / p))) ^ (r : ℕ) =
            Complex.exp (2 * Real.pi * Complex.I * ((mulK r : Fin p) : ℂ) / p) := by
      intro r
      have hroot1 : Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / p)) ^ p = 1 :=
        (Complex.isPrimitiveRoot_exp_of_coprime k p hp.ne_zero hk_cop).pow_eq_one
      rw [← Complex.exp_nat_mul]
      have hdiv_mod : k * r.1 = p * (k * r.1 / p) + (k * r.1) % p :=
        (Nat.div_add_mod (k * r.1) p).symm
      have hmul_eq :
          Complex.exp (↑(r : ℕ) * (2 * Real.pi * Complex.I * ((k : ℂ) / p))) =
            Complex.exp (2 * Real.pi * Complex.I * ((k * r.1 : ℕ) : ℂ) / p) := by
        congr 1
        push_cast
        ring
      rw [hmul_eq]
      have hdiv_eq :
          (2 * Real.pi * Complex.I * ((k * r.1 : ℕ) : ℂ) / p) =
            ((k * r.1 / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
              2 * Real.pi * Complex.I * (((k * r.1) % p : ℕ) : ℂ) / p := by
        have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hnat : ((k * r.1 : ℕ) : ℂ) =
            ((p : ℂ) * ((k * r.1 / p : ℕ) : ℂ) + (((k * r.1) % p : ℕ) : ℂ)) := by
          exact_mod_cast hdiv_mod
        rw [hnat]
        field_simp
      rw [hdiv_eq, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
      rfl
    have ha_sum0 :
        ∑ j : Fin p,
          (a j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / p) = 0 := by
      have hreindex :
          ∑ j : Fin p,
              (a j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / p) =
            ∑ r : Fin p,
              (b r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / p)) ^ (r : ℕ) := by
        refine (Fintype.sum_equiv mulK.symm _ _ fun j ↦ ?_)
        simp only [a]
        congr 1
        rw [hpow_exp (mulK.symm j), mulK.apply_symm_apply]
      rw [hreindex, haeval_b, hroot]
    rw [← hsum_eq]
    exact hsum_form a ha_sum0
  · intro hpoly_form a hsum
    let ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    have hprim : IsPrimitiveRoot ζ₀ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
    let f : ℤ[X] := ∑ j : Fin p, Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)
    have hf_eval1 : f.eval 1 = ∑ j : Fin p, a j := by
      simp [f, Polynomial.eval_finsetSum]
    have hf_aeval : Polynomial.aeval ζ₀ f = 0 := by
      simp only [f, map_sum, map_mul, Polynomial.aeval_X_pow, eq_intCast]
      simpa [ζ₀, exp_two_pi_I_mul_div_eq_pow] using hsum
    rw [← hf_eval1]
    exact hpoly_form f ζ₀ hprim hf_aeval

end Papers.arxiv_2210_15467
