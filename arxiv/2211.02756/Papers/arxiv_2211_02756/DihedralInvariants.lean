module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ChunJun Cao, Brad Lackey, "Quantum Weight
   Enumerators and Tensor Networks", arXiv:2211.02756, https://arxiv.org/abs/2211.02756, DOI:
   https://doi.org/10.1109/tit.2023.3340503. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2211_02756.MacWilliamsInvariants

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Dihedral $D_6$ Invariant Ring for Even Binary Encoding Tensors

Formalizes the order-12 dihedral $D_6$ group action and even-tensor invariant ring at $q = 2$ in
Section 3 (`\label{section:scalar}`, lines 311–318) of ChunJun Cao and Brad Lackey,
*Quantum weight enumerators and tensor networks* (`arXiv:2211.02756`,
`enumerators_journal.tex`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.02756».d6ToAutAlgEquiv`,
  `Papers.«arxiv-2211.02756».d6ToAutAlgEquiv_injective`,
  `Papers.«arxiv-2211.02756».closure_macWilliams_signFlip_eq_range`,
  `Papers.«arxiv-2211.02756».dihedralSixEquivClosure`.
- `Papers.«arxiv-2211.02756».d6InvariantSubalgebra`,
  `Papers.«arxiv-2211.02756».evenTensorGen₁`, `Papers.«arxiv-2211.02756».evenTensorGen₂`,
  `Papers.«arxiv-2211.02756».d6InvariantSubalgebra_eq_adjoin`,
  `Papers.«arxiv-2211.02756».algebraicIndependent_evenTensorGens`.

## Source correspondence

- `enumerators_journal.tex`, Section 3 (`\label{section:scalar}`),
  lines 311–318.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_02756

open MvPolynomial

/-! ### Shared bivariate polynomial and linear-automorphism helpers -/

private noncomputable def linHom {R : Type*} [CommRing R] (a b c d : R) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval fun i : Fin 2 ↦ if i = 0 then a • X 0 + b • X 1 else c • X 0 + d • X 1

private lemma linHom_comp {R : Type*} [CommRing R] (a b c d a' b' c' d' : R)
    (h00 : a' * a + b' * c = 1) (h01 : a' * b + b' * d = 0)
    (h10 : c' * a + d' * c = 0) (h11 : c' * b + d' * d = 1) :
    (linHom a b c d).comp (linHom a' b' c' d') = AlgHom.id R _ := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  fin_cases i <;> dsimp
  · simp only [linHom, aeval_X, Fin.isValue, ↓reduceIte, one_ne_zero, map_add, map_mul, aeval_C,
      Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [show C (R := R) (σ := Fin 2) a' * (C a * X 0 + C b * X 1) + C b' * (C c * X 0 + C d * X 1) =
        C (a' * a + b' * c) * X 0 + C (a' * b + b' * d) * X 1 by
        simp only [map_add, map_mul]; ring,
      h00, h01, map_one, map_zero, one_mul, zero_mul, add_zero]
  · simp only [linHom, aeval_X, Fin.isValue, one_ne_zero, ↓reduceIte, map_add, map_mul, aeval_C,
      Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [show C (R := R) (σ := Fin 2) c' * (C a * X 0 + C b * X 1) + C d' * (C c * X 0 + C d * X 1) =
        C (c' * a + d' * c) * X 0 + C (c' * b + d' * d) * X 1 by
        simp only [map_add, map_mul]; ring,
      h10, h11, map_one, map_zero, zero_mul, one_mul, zero_add]

private noncomputable def linEquiv {R : Type*} [CommRing R] (a b c d a' b' c' d' : R)
    (h1 : a' * a + b' * c = 1) (h2 : a' * b + b' * d = 0)
    (h3 : c' * a + d' * c = 0) (h4 : c' * b + d' * d = 1)
    (g1 : a * a' + b * c' = 1) (g2 : a * b' + b * d' = 0)
    (g3 : c * a' + d * c' = 0) (g4 : c * b' + d * d' = 1) :
    MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  AlgEquiv.ofAlgHom (linHom a b c d) (linHom a' b' c' d')
    (linHom_comp a b c d a' b' c' d' h1 h2 h3 h4)
    (linHom_comp a' b' c' d' a b c d g1 g2 g3 g4)

private lemma monomial_finTwo {K : Type*} [CommSemiring K] (e : Fin 2 →₀ ℕ) (c : K) :
    monomial e c = C c * (X 0 ^ e 0 * X 1 ^ e 1) := by
  have he : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
    ext i; fin_cases i <;> simp
  rw [he, monomial_eq,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
  simp [Finsupp.prod_single_index]


private lemma pow_add_pow_mem_adjoin {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (x y : A) (k : ℕ) : x ^ k + y ^ k ∈ Algebra.adjoin R {x * y, x + y} := by
  induction k using Nat.strong_induction_on with
  | ind k ih => match k with
    | 0 =>
      rw [show x ^ 0 + y ^ 0 = (2 : R) • (1 : A) by simp [two_smul]]
      exact Subalgebra.smul_mem _ (one_mem _) _
    | 1 => simpa using Algebra.subset_adjoin (by simp : x + y ∈ ({x * y, x + y} : Set A))
    | k + 2 =>
      rw [show x ^ (k + 2) + y ^ (k + 2) =
          (x + y) * (x ^ (k + 1) + y ^ (k + 1)) - (x * y) * (x ^ k + y ^ k) by ring]
      exact sub_mem (mul_mem (Algebra.subset_adjoin (by simp)) (ih (k + 1) (by omega)))
        (mul_mem (Algebra.subset_adjoin (by simp)) (ih k (by omega)))


private lemma signFlipAlgEquiv_monomial {K : Type*} [CommRing K] (d : Fin 2 →₀ ℕ) (c : K) :
    signFlipAlgEquiv K (monomial d c) = monomial d ((-1) ^ d 1 * c) := by
  rw [monomial_finTwo, map_mul, map_mul, map_pow, map_pow, ← MvPolynomial.algebraMap_eq,
    AlgEquiv.commutes, MvPolynomial.algebraMap_eq, signFlipAlgEquiv_X_zero, signFlipAlgEquiv_X_one,
    neg_pow, show C c * (X (R := K) (σ := Fin 2) 0 ^ d 0 * ((-1) ^ d 1 * X 1 ^ d 1)) =
      C ((-1) ^ d 1 * c) * (X 0 ^ d 0 * X 1 ^ d 1) by
      rw [show ((-1 : MvPolynomial (Fin 2) K) ^ d 1) = C ((-1 : K) ^ d 1) by simp, map_mul]
      ring,
    ← monomial_finTwo]


/-! ### Part B: Order-12 dihedral `D₆` group and even-tensor invariant ring at `q = 2` -/

section DihedralSix

open scoped QuadraticAlgebra

private lemma macWilliams_signFlip_X_zero (K : Type*) [Field K] [CharZero K] :
    (macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K) (X 0) =
      C ((2 : K)⁻¹) * (X 0 + 3 * X 1) := by
  change macWilliamsAlgEquiv K 2 (signFlipAlgEquiv K (X 0)) = _
  rw [signFlipAlgEquiv_X_zero, macWilliamsAlgEquiv_X_zero, Algebra.smul_def,
    MvPolynomial.algebraMap_eq, Algebra.smul_def, MvPolynomial.algebraMap_eq, Nat.cast_ofNat]
  rw [show ((2 : K) ^ 2 - 1) = 3 by norm_num, map_ofNat]

private lemma macWilliams_signFlip_X_one (K : Type*) [Field K] [CharZero K] :
    (macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K) (X 1) =
      C ((2 : K)⁻¹) * (-X 0 + X 1) := by
  change macWilliamsAlgEquiv K 2 (signFlipAlgEquiv K (X 1)) = _
  rw [signFlipAlgEquiv_X_one, map_neg, macWilliamsAlgEquiv_X_one, Algebra.smul_def,
    MvPolynomial.algebraMap_eq, Nat.cast_ofNat]
  ring

private lemma macWilliams_signFlip_sq_X_zero (K : Type*) [Field K] [CharZero K] :
    ((macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K) ^ 2) (X 0) =
      C ((2 : K)⁻¹) * (-X 0 + 3 * X 1) := by
  rw [pow_two, AlgEquiv.mul_apply, macWilliams_signFlip_X_zero, map_mul, map_add, map_mul,
    ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq, map_ofNat,
    macWilliams_signFlip_X_zero, macWilliams_signFlip_X_one]
  have hhalf : C (R := K) (σ := Fin 2) ((2 : K)⁻¹) * C ((2 : K)⁻¹) * 2 = C ((2 : K)⁻¹) := by
    rw [← map_ofNat C 2, ← map_mul, ← map_mul]; congr 1; norm_num
  rw [show C (R := K) (σ := Fin 2) ((2 : K)⁻¹) *
      (C ((2 : K)⁻¹) * (X 0 + 3 * X 1) + 3 * (C ((2 : K)⁻¹) * (-X 0 + X 1))) =
      (C ((2 : K)⁻¹) * C ((2 : K)⁻¹) * 2) * (-X 0 + 3 * X 1) by ring, hhalf]

private lemma macWilliams_signFlip_cube_X_zero (K : Type*) [Field K] [CharZero K] :
    ((macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K) ^ 3) (X 0) = -X 0 := by
  have h4 : C (R := K) (σ := Fin 2) ((2 : K)⁻¹) * C ((2 : K)⁻¹) * 4 = 1 := by
    rw [← map_ofNat C 4, ← map_mul, ← map_mul, show ((2 : K)⁻¹ * (2 : K)⁻¹ * 4 : K) = 1 by norm_num,
      map_one]
  rw [pow_succ', AlgEquiv.mul_apply, macWilliams_signFlip_sq_X_zero, map_mul, map_add, map_neg,
    map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq,
    map_ofNat, macWilliams_signFlip_X_zero, macWilliams_signFlip_X_one,
    show C (R := K) (σ := Fin 2) ((2 : K)⁻¹) *
      (-(C ((2 : K)⁻¹) * (X 0 + 3 * X 1)) + 3 * (C ((2 : K)⁻¹) * (-X 0 + X 1))) =
      -(C ((2 : K)⁻¹) * C ((2 : K)⁻¹) * 4) * X 0 by ring, h4, neg_one_mul]

/-- The dihedral group `DihedralGroup 6` acts on `MvPolynomial (Fin 2) K` via `D₆`-automorphisms
sending `r i ↦ (macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K) ^ i.val` and
`sr i ↦ signFlipAlgEquiv K * (macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K) ^ i.val`. -/
noncomputable def d6ToAutAlgEquiv (K : Type*) [Field K] [CharZero K] :
    DihedralGroup 6 →* (MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) where
  toFun
    | .r i => (macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K) ^ i.val
    | .sr i => signFlipAlgEquiv K * (macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K) ^ i.val
  map_one' := by
    change (macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K) ^ (0 : ZMod 6).val = 1
    simp
  map_mul' a b := by
    let R := macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K
    let S := signFlipAlgEquiv K
    have hR0 : R (X 0) = C (R := K) (σ := Fin 2) (2 : K)⁻¹ * (X 0 + 3 * X 1) := by
      change macWilliamsAlgEquiv K 2 (signFlipAlgEquiv K (X 0)) = _
      rw [signFlipAlgEquiv_X_zero, macWilliamsAlgEquiv_X_zero, Algebra.smul_def,
        MvPolynomial.algebraMap_eq, Algebra.smul_def, MvPolynomial.algebraMap_eq, Nat.cast_ofNat,
        show (2 : K) ^ 2 - 1 = 3 by norm_num, map_ofNat]
    have hR1 : R (X 1) = C (R := K) (σ := Fin 2) (2 : K)⁻¹ * (-X 0 + X 1) := by
      change macWilliamsAlgEquiv K 2 (signFlipAlgEquiv K (X 1)) = _
      rw [signFlipAlgEquiv_X_one, map_neg, macWilliamsAlgEquiv_X_one, Algebra.smul_def,
        MvPolynomial.algebraMap_eq, Nat.cast_ofNat]; ring
    have hRC (c : K) : R (C c) = C c := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
    have h6 : R ^ 6 = 1 := by
      suffices h : (R ^ 6).toAlgHom = AlgHom.id K _ from AlgEquiv.ext (AlgHom.congr_fun h)
      have h8 : C (R := K) (σ := Fin 2) (2 : K)⁻¹ ^ 3 * 8 = 1 := by
        rw [← map_pow, ← map_ofNat C 8, ← map_mul, show ((2 : K)⁻¹ ^ 3 * 8 : K) = 1 by norm_num,
          map_one]
      have h3 (i : Fin 2) : (R ^ 3) (X i) = -X i := by
        rw [pow_succ', pow_two, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
        fin_cases i
        · change R (R (R (X 0))) = -X 0
          rw [hR0]; simp only [hR0, hR1, hRC, map_mul, map_add, map_neg, map_ofNat]
          rw [show C (R := K) (σ := Fin 2) (2 : K)⁻¹ *
                (C (2 : K)⁻¹ * (C (2 : K)⁻¹ * (X 0 + 3 * X 1) + 3 * (C (2 : K)⁻¹ * (-X 0 + X 1))) +
                  3 * (C (2 : K)⁻¹ * (-(C (2 : K)⁻¹ * (X 0 + 3 * X 1)) +
                    C (2 : K)⁻¹ * (-X 0 + X 1)))) = -(C (2 : K)⁻¹ ^ 3 * 8) * X 0 by ring,
            h8, neg_one_mul]
        · change R (R (R (X 1))) = -X 1
          rw [hR1]; simp only [hR0, hR1, hRC, map_mul, map_add, map_neg, map_ofNat]
          rw [show C (R := K) (σ := Fin 2) (2 : K)⁻¹ *
                (-(C (2 : K)⁻¹ * (C (2 : K)⁻¹ * (X 0 + 3 * X 1) +
                    3 * (C (2 : K)⁻¹ * (-X 0 + X 1)))) +
                  C (2 : K)⁻¹ * (-(C (2 : K)⁻¹ * (X 0 + 3 * X 1)) +
                    C (2 : K)⁻¹ * (-X 0 + X 1))) = -(C (2 : K)⁻¹ ^ 3 * 8) * X 1 by ring,
            h8, neg_one_mul]
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      change (R ^ (3 + 3)) (X i) = X i
      rw [pow_add, AlgEquiv.mul_apply, h3, map_neg, h3, neg_neg]
    have hradd (i j : ZMod 6) : R ^ (i + j).val = R ^ i.val * R ^ j.val := by
      have hmod (n : ℕ) : R ^ (n % 6) = R ^ n := by
        conv_rhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, h6, one_pow, one_mul]
      rw [ZMod.val_add, hmod, pow_add]
    have hSR : R * S = S * R⁻¹ := by
      have hSinv : S⁻¹ = S := inv_eq_iff_mul_eq_one.mpr (signFlipAlgEquiv_mul_self K)
      have hMinv : (macWilliamsAlgEquiv K 2)⁻¹ = macWilliamsAlgEquiv K 2 :=
        inv_eq_iff_mul_eq_one.mpr (macWilliamsAlgEquiv_mul_self K 2)
      rw [show R⁻¹ = S⁻¹ * (macWilliamsAlgEquiv K 2)⁻¹ from mul_inv_rev _ _,
        hSinv, hMinv, show R = macWilliamsAlgEquiv K 2 * S from rfl,
        mul_assoc (macWilliamsAlgEquiv K 2) S S, signFlipAlgEquiv_mul_self, mul_one,
        ← mul_assoc S S, signFlipAlgEquiv_mul_self, one_mul]
    have hsemi (n : ℕ) : R ^ n * S = S * (R ^ n)⁻¹ := by
      induction n with
      | zero => simp
      | succ n ih =>
        conv_rhs => rw [pow_succ]
        rw [pow_succ', mul_assoc, ih, ← mul_assoc, hSR, mul_assoc, ← mul_inv_rev]
    have hinv (i j : ZMod 6) : (R ^ i.val)⁻¹ * R ^ j.val = R ^ (j - i).val := by
      rw [inv_mul_eq_iff_eq_mul, ← hradd, add_sub_cancel]
    cases a with
    | r i => cases b with
      | r j => exact hradd i j
      | sr j =>
        change S * R ^ (j - i).val = R ^ i.val * (S * R ^ j.val)
        rw [← mul_assoc, hsemi, mul_assoc, hinv]
    | sr i => cases b with
      | r j =>
        change S * R ^ (i + j).val = (S * R ^ i.val) * R ^ j.val
        rw [mul_assoc, ← hradd]
      | sr j =>
        change R ^ (j - i).val = (S * R ^ i.val) * (S * R ^ j.val)
        rw [mul_assoc S, ← mul_assoc (R ^ i.val), hsemi, mul_assoc S ((R ^ i.val)⁻¹),
          ← mul_assoc S S, signFlipAlgEquiv_mul_self, one_mul, hinv]

/-- Definitional formula for `d6ToAutAlgEquiv K`. -/
theorem d6ToAutAlgEquiv_def (K : Type*) [Field K] [CharZero K] (g : DihedralGroup 6) :
    d6ToAutAlgEquiv K g = match g with
      | .r i => (macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K) ^ i.val
      | .sr i =>
          signFlipAlgEquiv K * (macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K) ^ i.val := by rfl

/-- Evaluation of `d6ToAutAlgEquiv K` on a rotation `DihedralGroup.r i`. -/
@[simp, grind =]
theorem d6ToAutAlgEquiv_r (K : Type*) [Field K] [CharZero K] (i : ZMod 6) :
    d6ToAutAlgEquiv K (.r i) = (macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K) ^ i.val := by rfl

/-- Evaluation of `d6ToAutAlgEquiv K` on a reflection `DihedralGroup.sr i`. -/
@[simp, grind =]
theorem d6ToAutAlgEquiv_sr (K : Type*) [Field K] [CharZero K] (i : ZMod 6) :
    d6ToAutAlgEquiv K (.sr i) =
      signFlipAlgEquiv K * (macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K) ^ i.val := by rfl

/-- `d6ToAutAlgEquiv K` sends `r 1` to `macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K`. -/
theorem d6ToAutAlgEquiv_r_one (K : Type*) [Field K] [CharZero K] :
    d6ToAutAlgEquiv K (.r 1) = macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K := by
  rw [d6ToAutAlgEquiv_r, show (1 : ZMod 6).val = 1 from rfl, pow_one]

/-- `d6ToAutAlgEquiv K` sends `sr 0` to `signFlipAlgEquiv K`. -/
theorem d6ToAutAlgEquiv_sr_zero (K : Type*) [Field K] [CharZero K] :
    d6ToAutAlgEquiv K (.sr 0) = signFlipAlgEquiv K := by simp

/-- `d6ToAutAlgEquiv K` sends `sr 5` to `macWilliamsAlgEquiv K 2`. -/
theorem d6ToAutAlgEquiv_sr_five (K : Type*) [Field K] [CharZero K] :
    d6ToAutAlgEquiv K (.sr 5) = macWilliamsAlgEquiv K 2 := by
  have h5 : DihedralGroup.sr (5 : ZMod 6) = .r 1 * .sr 0 := by decide
  rw [h5, map_mul, d6ToAutAlgEquiv_r_one, d6ToAutAlgEquiv_sr_zero, mul_assoc,
    signFlipAlgEquiv_mul_self, mul_one]

/-- `d6ToAutAlgEquiv K` is injective, embedding `DihedralGroup 6` faithfully into the
`K`-algebra automorphisms of `MvPolynomial (Fin 2) K`. -/
theorem d6ToAutAlgEquiv_injective (K : Type*) [Field K] [CharZero K] :
    Function.Injective (d6ToAutAlgEquiv K) := by
  let R := macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K
  have hev1 : MvPolynomial.eval ![1, 0] (R (X 0)) = (2 : K)⁻¹ := by
    rw [macWilliams_signFlip_X_zero]; simp
  have hev2 : MvPolynomial.eval ![1, 0] ((R ^ 2) (X 0)) = -(2 : K)⁻¹ := by
    rw [macWilliams_signFlip_sq_X_zero]; simp
  have hev3 : MvPolynomial.eval ![1, 0] ((R ^ 3) (X 0)) = -1 := by
    rw [macWilliams_signFlip_cube_X_zero]; simp
  have hne (i : ZMod 6) (hi : i ≠ 0) : MvPolynomial.eval ![1, 0] ((R ^ i.val) (X 0)) ≠ 1 := by
    rcases i with ⟨k, hk⟩
    change MvPolynomial.eval ![1, 0] ((R ^ k) (X 0)) ≠ 1
    interval_cases k
    · exact absurd rfl hi
    · rw [pow_one, hev1]; norm_num
    · rw [hev2]; norm_num
    · rw [hev3]; norm_num
    · rw [show (4 : ℕ) = 1 + 3 from rfl, pow_add, AlgEquiv.mul_apply,
        macWilliams_signFlip_cube_X_zero, map_neg, map_neg, pow_one, hev1]; norm_num
    · rw [show (5 : ℕ) = 2 + 3 from rfl, pow_add, AlgEquiv.mul_apply,
        macWilliams_signFlip_cube_X_zero, map_neg, map_neg, hev2]; norm_num
  have hevS (p : MvPolynomial (Fin 2) K) :
      MvPolynomial.eval ![1, 0] (signFlipAlgEquiv K p) = MvPolynomial.eval ![1, 0] p := by
    induction p using MvPolynomial.induction_on' with
    | monomial e c =>
      rw [signFlipAlgEquiv_monomial, eval_monomial, eval_monomial]
      by_cases h1 : e 1 = 0 <;> simp [h1]
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [injective_iff_map_eq_one]
  intro g hg
  cases g with
  | r i =>
    by_cases hi : i = 0
    · subst hi; rfl
    · exact absurd (by simpa [d6ToAutAlgEquiv_r] using congr_arg (fun φ ↦
        MvPolynomial.eval ![1, 0] (φ (X 0))) hg) (hne i hi)
  | sr i =>
    exfalso; by_cases hi : i = 0
    · subst hi
      have hev := congr_arg (fun φ ↦ MvPolynomial.eval ![0, 1] (φ (X 1))) hg
      simp only [d6ToAutAlgEquiv_sr_zero, signFlipAlgEquiv_X_one, map_neg, eval_X,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, AlgEquiv.one_apply] at hev
      norm_num at hev
    · have hev := congr_arg (fun φ ↦ MvPolynomial.eval ![1, 0] (φ (X 0))) hg
      rw [d6ToAutAlgEquiv_sr, AlgEquiv.mul_apply, hevS, AlgEquiv.one_apply, eval_X,
        Matrix.cons_val_zero] at hev
      exact hne i hi hev

/-- The subgroup of `MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K` generated by
`macWilliamsAlgEquiv K 2` and `signFlipAlgEquiv K` equals the range of `d6ToAutAlgEquiv K`. -/
theorem closure_macWilliams_signFlip_eq_range (K : Type*) [Field K] [CharZero K] :
    Subgroup.closure {macWilliamsAlgEquiv K 2, signFlipAlgEquiv K} =
      (d6ToAutAlgEquiv K).range := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]; rintro _ (rfl | rfl)
    · exact ⟨.sr 5, d6ToAutAlgEquiv_sr_five K⟩
    · exact ⟨.sr 0, d6ToAutAlgEquiv_sr_zero K⟩
  · rintro _ ⟨g, rfl⟩
    have hm : macWilliamsAlgEquiv K 2 ∈
        Subgroup.closure {macWilliamsAlgEquiv K 2, signFlipAlgEquiv K} :=
      Subgroup.subset_closure (.inl rfl)
    have hs : signFlipAlgEquiv K ∈
        Subgroup.closure {macWilliamsAlgEquiv K 2, signFlipAlgEquiv K} :=
      Subgroup.subset_closure (.inr rfl)
    cases g with
    | r i => rw [d6ToAutAlgEquiv_r]; exact pow_mem (mul_mem hm hs) _
    | sr i => rw [d6ToAutAlgEquiv_sr]; exact mul_mem hs (pow_mem (mul_mem hm hs) _)

/-- Explicit group isomorphism between `DihedralGroup 6` and the subgroup generated by
`macWilliamsAlgEquiv K 2` and `signFlipAlgEquiv K`. -/
noncomputable def dihedralSixEquivClosure (K : Type*) [Field K] [CharZero K] :
    DihedralGroup 6 ≃* Subgroup.closure {macWilliamsAlgEquiv K 2, signFlipAlgEquiv K} :=
  (MonoidHom.ofInjective (d6ToAutAlgEquiv_injective K)).trans
    (MulEquiv.subgroupCongr (closure_macWilliams_signFlip_eq_range K).symm)

/-- Definitional formula for `dihedralSixEquivClosure K`. -/
theorem dihedralSixEquivClosure_def (K : Type*) [Field K] [CharZero K] :
    dihedralSixEquivClosure K =
      (MonoidHom.ofInjective (d6ToAutAlgEquiv_injective K)).trans
        (MulEquiv.subgroupCongr (closure_macWilliams_signFlip_eq_range K).symm) := by rfl

/-- Evaluation of `dihedralSixEquivClosure K` on `g : DihedralGroup 6`. -/
@[simp]
theorem coe_dihedralSixEquivClosure_apply (K : Type*) [Field K] [CharZero K]
    (g : DihedralGroup 6) :
    ((dihedralSixEquivClosure K g :
      ↥(Subgroup.closure {macWilliamsAlgEquiv K 2, signFlipAlgEquiv K})) :
      MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) = d6ToAutAlgEquiv K g := by rfl

/-- The joint invariant subalgebra of `MvPolynomial (Fin 2) K` under the order-12 dihedral group
`D₆` generated by `macWilliamsAlgEquiv K 2` and `signFlipAlgEquiv K`. -/
noncomputable def d6InvariantSubalgebra (K : Type*) [Field K] [CharZero K] :
    Subalgebra K (MvPolynomial (Fin 2) K) :=
  macWilliamsInvariantSubalgebra K 2 ⊓
    AlgHom.equalizer (signFlipAlgEquiv K).toAlgHom (AlgHom.id K _)

/-- Definitional formula for `d6InvariantSubalgebra K`. -/
theorem d6InvariantSubalgebra_def (K : Type*) [Field K] [CharZero K] :
    d6InvariantSubalgebra K =
      macWilliamsInvariantSubalgebra K 2 ⊓
        AlgHom.equalizer (signFlipAlgEquiv K).toAlgHom (AlgHom.id K _) := by rfl

/-- Membership characterization for `d6InvariantSubalgebra K` in terms of the two generators. -/
@[simp, grind =]
theorem mem_d6InvariantSubalgebra (K : Type*) [Field K] [CharZero K]
    {p : MvPolynomial (Fin 2) K} :
    p ∈ d6InvariantSubalgebra K ↔
      macWilliamsAlgEquiv K 2 p = p ∧ signFlipAlgEquiv K p = p := by
  rw [d6InvariantSubalgebra_def, Algebra.mem_inf, mem_macWilliamsInvariantSubalgebra,
    AlgHom.mem_equalizer]; rfl

/-- Membership in `d6InvariantSubalgebra K` characterized over all `g : DihedralGroup 6`. -/
theorem mem_d6InvariantSubalgebra_iff_forall (K : Type*) [Field K] [CharZero K]
    {p : MvPolynomial (Fin 2) K} :
    p ∈ d6InvariantSubalgebra K ↔ ∀ g : DihedralGroup 6, d6ToAutAlgEquiv K g p = p := by
  constructor
  · intro hp g
    rw [mem_d6InvariantSubalgebra] at hp
    have hR : (macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K) p = p := by
      rw [AlgEquiv.mul_apply, hp.2, hp.1]
    have hRpow (n : ℕ) : ((macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K) ^ n) p = p := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hR]
    cases g with
    | r i => rw [d6ToAutAlgEquiv_r]; exact hRpow i.val
    | sr i => rw [d6ToAutAlgEquiv_sr, AlgEquiv.mul_apply, hRpow i.val, hp.2]
  · intro hg
    rw [mem_d6InvariantSubalgebra]
    exact ⟨d6ToAutAlgEquiv_sr_five K ▸ hg (.sr 5), d6ToAutAlgEquiv_sr_zero K ▸ hg (.sr 0)⟩

/-- First generator `w^2 + 3z^2` of the even-tensor `D₆` invariant ring. -/
noncomputable def evenTensorGen₁ (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K :=
  (X 0) ^ 2 + 3 • (X 1) ^ 2

/-- Definitional formula for `evenTensorGen₁ K`. -/
theorem evenTensorGen₁_def (K : Type*) [CommRing K] :
    evenTensorGen₁ K = (X 0) ^ 2 + 3 • (X 1) ^ 2 := by unfold evenTensorGen₁; rfl

/-- Second generator `w^6 + 15w^4z^2 + 15w^2z^4 + 33z^6` of the even-tensor `D₆` invariant ring. -/
noncomputable def evenTensorGen₂ (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K :=
  (X 0) ^ 6 + 15 • ((X 0) ^ 4 * (X 1) ^ 2) + 15 • ((X 0) ^ 2 * (X 1) ^ 4) + 33 • (X 1) ^ 6

/-- Definitional formula for `evenTensorGen₂ K`. -/
theorem evenTensorGen₂_def (K : Type*) [CommRing K] :
    evenTensorGen₂ K =
      (X 0) ^ 6 + 15 • ((X 0) ^ 4 * (X 1) ^ 2) + 15 • ((X 0) ^ 2 * (X 1) ^ 4) +
        33 • (X 1) ^ 6 := by
  unfold evenTensorGen₂; rfl

/-- `evenTensorGen₁ K` coincides with `macWilliamsGen₂ K 2`. -/
theorem evenTensorGen₁_eq_macWilliamsGen₂ (K : Type*) [CommRing K] :
    evenTensorGen₁ K = macWilliamsGen₂ K 2 := (macWilliamsGen₂_two K).symm

/-- `evenTensorGen₁ K` is invariant under `macWilliamsAlgEquiv K 2`. -/
@[simp]
theorem macWilliamsAlgEquiv_evenTensorGen₁ (K : Type*) [Field K] [CharZero K] :
    macWilliamsAlgEquiv K 2 (evenTensorGen₁ K) = evenTensorGen₁ K := by
  rw [evenTensorGen₁_eq_macWilliamsGen₂, macWilliamsAlgEquiv_macWilliamsGen₂]

/-- `evenTensorGen₁ K` is invariant under `signFlipAlgEquiv K`. -/
@[simp]
theorem signFlipAlgEquiv_evenTensorGen₁ (K : Type*) [CommRing K] :
    signFlipAlgEquiv K (evenTensorGen₁ K) = evenTensorGen₁ K := by
  rw [evenTensorGen₁_def, map_add, map_pow, map_nsmul, map_pow, signFlipAlgEquiv_X_zero,
    signFlipAlgEquiv_X_one, neg_sq]

/-- `evenTensorGen₂ K` is invariant under `macWilliamsAlgEquiv K 2`. -/
@[simp]
theorem macWilliamsAlgEquiv_evenTensorGen₂ (K : Type*) [Field K] [CharZero K] :
    macWilliamsAlgEquiv K 2 (evenTensorGen₂ K) = evenTensorGen₂ K := by
  rw [evenTensorGen₂_def]
  simp only [map_add, map_pow, map_mul, macWilliamsAlgEquiv_X_zero, macWilliamsAlgEquiv_X_one,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, Nat.cast_ofNat,
    show (2 : K) ^ 2 - 1 = 3 by norm_num, map_ofNat]
  set e₀ : MvPolynomial (Fin 2) K := X 0 + 3 * X 1
  set e₁ : MvPolynomial (Fin 2) K := X 0 - X 1
  have h64 : C ((2 : K)⁻¹ ^ 6) * (64 : MvPolynomial (Fin 2) K) = 1 := by
    rw [← map_ofNat C 64, ← map_mul, show ((2 : K)⁻¹ ^ 6 * 64 : K) = 1 by norm_num, map_one]
  rw [show (C (2 : K)⁻¹ * e₀) ^ 6 + 15 * ((C (2 : K)⁻¹ * e₀) ^ 4 * (C (2 : K)⁻¹ * e₁) ^ 2) +
        15 * ((C (2 : K)⁻¹ * e₀) ^ 2 * (C (2 : K)⁻¹ * e₁) ^ 4) + 33 * (C (2 : K)⁻¹ * e₁) ^ 6 =
      C ((2 : K)⁻¹ ^ 6) * (e₀ ^ 6 + 15 * (e₀ ^ 4 * e₁ ^ 2) + 15 * (e₀ ^ 2 * e₁ ^ 4) +
        33 * e₁ ^ 6) by rw [map_pow]; ring,
    show e₀ ^ 6 + 15 * (e₀ ^ 4 * e₁ ^ 2) + 15 * (e₀ ^ 2 * e₁ ^ 4) + 33 * e₁ ^ 6 =
      64 * ((X 0) ^ 6 + 15 * ((X 0) ^ 4 * (X 1) ^ 2) + 15 * ((X 0) ^ 2 * (X 1) ^ 4) +
        33 * (X 1) ^ 6) by dsimp [e₀, e₁]; ring,
    ← mul_assoc, h64, one_mul]

/-- `evenTensorGen₂ K` is invariant under `signFlipAlgEquiv K`. -/
@[simp]
theorem signFlipAlgEquiv_evenTensorGen₂ (K : Type*) [CommRing K] :
    signFlipAlgEquiv K (evenTensorGen₂ K) = evenTensorGen₂ K := by
  rw [evenTensorGen₂_def]
  simp only [map_add, map_pow, map_nsmul, map_mul, signFlipAlgEquiv_X_zero,
    signFlipAlgEquiv_X_one, neg_sq, (by ring : (-X (R := K) (σ := Fin 2) 1) ^ 4 = X 1 ^ 4),
    (by ring : (-X (R := K) (σ := Fin 2) 1) ^ 6 = X 1 ^ 6)]

private noncomputable def lamQuad (K : Type*) [Field K] : QuadraticAlgebra K (-3 : K) 0 :=
  ⟨(2 : K)⁻¹, -(2 : K)⁻¹⟩

private noncomputable def lamQuadInv (K : Type*) [Field K] : QuadraticAlgebra K (-3 : K) 0 :=
  ⟨(2 : K)⁻¹, (2 : K)⁻¹⟩

private lemma lamQuad_mul_inv (K : Type*) [Field K] [CharZero K] :
    lamQuad K * lamQuadInv K = 1 := by ext <;> simp [lamQuad, lamQuadInv]; norm_num

private lemma mod_six_eq_of_lamQuad_pow_mul_eq {K : Type*} [Field K] [CharZero K]
    (a b : ℕ) (c : QuadraticAlgebra K (-3 : K) 0)
    (h : lamQuad K ^ a * c = lamQuad K ^ b * c) (hc : c ≠ 0) : a % 6 = b % 6 := by
  wlog hba : b ≤ a generalizing a b
  · exact (this b a h.symm (le_of_not_ge hba)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
  have hu : IsUnit (lamQuad K) := IsUnit.of_mul_eq_one (lamQuadInv K) (lamQuad_mul_inv K)
  have hd : (lamQuad K ^ d - 1) * c = 0 := by
    have hmul : lamQuad K ^ b * (lamQuad K ^ d * c) = lamQuad K ^ b * c := by
      simpa [pow_add, mul_assoc] using h
    rw [sub_mul, one_mul, (hu.pow b).mul_left_cancel hmul, sub_self]
  have h3 : lamQuad K ^ 3 = -1 := by
    rw [pow_succ, pow_two]; ext <;> simp [lamQuad] <;> field_simp <;> ring
  have h6pow : lamQuad K ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, h3, neg_one_sq]
  have hmod : d % 6 = 0 := by
    by_contra hne
    have hpow : lamQuad K ^ d = lamQuad K ^ (d % 6) := by
      conv_lhs => rw [← Nat.div_add_mod d 6, pow_add, pow_mul, h6pow, one_pow, one_mul]
    rw [hpow] at hd
    have hp1 : lamQuad K ^ 1 = lamQuad K := pow_one _
    have hp2 : lamQuad K ^ 2 = lamQuad K * lamQuad K := sq _
    have hp4 : lamQuad K ^ 4 = -lamQuad K := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, h3, neg_one_mul]
    have hp5 : lamQuad K ^ 5 = -(lamQuad K * lamQuad K) := by
      rw [show (5 : ℕ) = 4 + 1 by rfl, pow_succ, hp4, neg_mul]
    have hunit : IsUnit (lamQuad K ^ (d % 6) - 1) := by
      have hr1 : 1 ≤ d % 6 := Nat.pos_of_ne_zero hne
      have hr5 : d % 6 ≤ 5 := Nat.lt_succ_iff.mp (Nat.mod_lt d (by decide))
      interval_cases d % 6
      · rw [hp1]; exact IsUnit.of_mul_eq_one ⟨-(2 : K)⁻¹, (2 : K)⁻¹⟩
          (by ext <;> simp [lamQuad] <;> field_simp <;> ring)
      · rw [hp2]; exact IsUnit.of_mul_eq_one ⟨-(2 : K)⁻¹, (6 : K)⁻¹⟩
          (by ext <;> simp [lamQuad] <;> field_simp <;> ring)
      · rw [h3]; exact IsUnit.of_mul_eq_one ⟨-(2 : K)⁻¹, 0⟩
          (by ext <;> simp; field_simp; ring)
      · rw [hp4]; exact IsUnit.of_mul_eq_one ⟨-(2 : K)⁻¹, -(6 : K)⁻¹⟩
          (by ext <;> simp [lamQuad] <;> field_simp <;> ring)
      · rw [hp5]; exact IsUnit.of_mul_eq_one ⟨-(2 : K)⁻¹, -(2 : K)⁻¹⟩
          (by ext <;> simp [lamQuad] <;> field_simp <;> ring)
    exact hc (hunit.mul_right_eq_zero.mp hd)
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod; omega

private noncomputable def quadEigenEquiv (K : Type*) [Field K] [CharZero K] :
    MvPolynomial (Fin 2) (QuadraticAlgebra K (-3 : K) 0) ≃ₐ[QuadraticAlgebra K (-3 : K) 0]
      MvPolynomial (Fin 2) (QuadraticAlgebra K (-3 : K) 0) :=
  let j : QuadraticAlgebra K (-3 : K) 0 := QuadraticAlgebra.omega
  let c2 : QuadraticAlgebra K (-3 : K) 0 := ⟨(2 : K)⁻¹, 0⟩
  let cj : QuadraticAlgebra K (-3 : K) 0 := ⟨0, -(6 : K)⁻¹⟩
  linEquiv (1 : QuadraticAlgebra K (-3 : K) 0) j 1 (-j) c2 c2 cj (-cj)
    (by ext <;> simp [c2]; norm_num) (by ring) (by ring) (by ext <;> simp [cj, j]; norm_num)
    (by ext <;> simp [c2, cj, j]; norm_num) (by ext <;> simp [c2, cj, j]; norm_num)
    (by ext <;> simp [c2, cj, j]; norm_num) (by ext <;> simp [c2, cj, j]; norm_num)

private noncomputable def diagLamEquiv (K : Type*) [Field K] [CharZero K] :
    MvPolynomial (Fin 2) (QuadraticAlgebra K (-3 : K) 0) ≃ₐ[QuadraticAlgebra K (-3 : K) 0]
      MvPolynomial (Fin 2) (QuadraticAlgebra K (-3 : K) 0) :=
  linEquiv (lamQuad K) 0 0 (lamQuadInv K) (lamQuadInv K) 0 0 (lamQuad K)
    (by rw [mul_zero, add_zero, mul_comm, lamQuad_mul_inv]) (by simp) (by simp)
    (by rw [mul_zero, zero_add, lamQuad_mul_inv])
    (by rw [mul_zero, add_zero, lamQuad_mul_inv]) (by simp) (by simp)
    (by rw [mul_zero, zero_add, mul_comm, lamQuad_mul_inv])

private noncomputable def macWilliamsSignFlipQuad (K : Type*) [Field K] [CharZero K] :
    MvPolynomial (Fin 2) (QuadraticAlgebra K (-3 : K) 0) ≃ₐ[QuadraticAlgebra K (-3 : K) 0]
      MvPolynomial (Fin 2) (QuadraticAlgebra K (-3 : K) 0) :=
  let h : QuadraticAlgebra K (-3 : K) 0 := ⟨(2 : K)⁻¹, 0⟩
  linEquiv h (3 * h) (-h) h h (-3 * h) h h
    (by ext <;> simp [h]; norm_num) (by ring) (by ring) (by ext <;> simp [h]; norm_num)
    (by ext <;> simp [h]; norm_num) (by ring) (by ring) (by ext <;> simp [h]; norm_num)

private lemma macWilliamsSignFlipQuad_map (K : Type*) [Field K] [CharZero K]
    (p : MvPolynomial (Fin 2) K) :
    macWilliamsSignFlipQuad K (MvPolynomial.map (algebraMap K _) p) =
      MvPolynomial.map (algebraMap K _) ((macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K) p) := by
  let ι : K →+* QuadraticAlgebra K (-3 : K) 0 := algebraMap K _
  have hm0 : macWilliamsSignFlipQuad K (X 0) = C (ι (2 : K)⁻¹) * (X 0 + 3 * X 1) := by
    change linHom _ _ _ _ (X 0) = _
    have hι : (⟨(2 : K)⁻¹, 0⟩ : QuadraticAlgebra K (-3 : K) 0) = ι (2 : K)⁻¹ := by rfl
    simp [linHom, hι, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_ofNat]; ring
  have hm1 : macWilliamsSignFlipQuad K (X 1) = C (ι (2 : K)⁻¹) * (-X 0 + X 1) := by
    change linHom _ _ _ _ (X 1) = _
    have hι : (⟨(2 : K)⁻¹, 0⟩ : QuadraticAlgebra K (-3 : K) 0) = ι (2 : K)⁻¹ := by rfl
    simp [linHom, hι, Algebra.smul_def, MvPolynomial.algebraMap_eq]; ring
  have hcomm (r : K) : (macWilliamsAlgEquiv K 2 * signFlipAlgEquiv K) (C r) = C r := by
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    conv_lhs =>
      rw [map_monomial, monomial_finTwo, map_mul, map_mul, map_pow, map_pow,
        ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq, hm0, hm1]
    conv_rhs =>
      simp only [monomial_finTwo, map_mul, map_pow, hcomm, macWilliams_signFlip_X_zero,
        macWilliams_signFlip_X_one, map_add, map_neg, map_C, map_X, map_ofNat]
  | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, map_add, hp₁, hp₂]

private lemma macWilliamsSignFlipQuad_quadEigen (K : Type*) [Field K] [CharZero K]
    (q : MvPolynomial (Fin 2) (QuadraticAlgebra K (-3 : K) 0)) :
    macWilliamsSignFlipQuad K (quadEigenEquiv K q) = quadEigenEquiv K (diagLamEquiv K q) := by
  let j : QuadraticAlgebra K (-3 : K) 0 := QuadraticAlgebra.omega
  let half : QuadraticAlgebra K (-3 : K) 0 := ⟨(2 : K)⁻¹, 0⟩
  have heq : (macWilliamsSignFlipQuad K * quadEigenEquiv K).toAlgHom =
      (quadEigenEquiv K * diagLamEquiv K).toAlgHom := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    change macWilliamsSignFlipQuad K (quadEigenEquiv K (X i)) =
      quadEigenEquiv K (diagLamEquiv K (X i))
    have hj0 : half * 1 + j * -half = lamQuad K := by ext <;> simp [half, j, lamQuad]
    have hj1 : 3 * half + j * half = lamQuad K * j := by ext <;> simp [half, j, lamQuad]
    have hjb0 : half * 1 - j * -half = lamQuadInv K := by ext <;> simp [half, j, lamQuadInv]
    have hjb1 : 3 * half - j * half = -(lamQuadInv K * j) := by ext <;> simp [half, j, lamQuadInv]
    have hq0 : quadEigenEquiv K (X 0) = X 0 + j • X 1 := by
      change linHom _ _ _ _ (X 0) = _; simp [linHom, j]
    have hq1 : quadEigenEquiv K (X 1) = X 0 - j • X 1 := by
      change linHom _ _ _ _ (X 1) = _; simp [linHom, j, sub_eq_add_neg]
    have hm0 : macWilliamsSignFlipQuad K (X 0) = C half * (X 0 + C 3 * X 1) := by
      change linHom _ _ _ _ (X 0) = _
      simp [linHom, half, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_ofNat]; ring
    have hm1 : macWilliamsSignFlipQuad K (X 1) = C half * (-X 0 + X 1) := by
      change linHom _ _ _ _ (X 1) = _
      simp [linHom, half, Algebra.smul_def, MvPolynomial.algebraMap_eq]; ring
    have hd0 : diagLamEquiv K (X 0) = lamQuad K • X 0 := by
      change linHom _ _ _ _ (X 0) = _; simp [linHom]
    have hd1 : diagLamEquiv K (X 1) = lamQuadInv K • X 1 := by
      change linHom _ _ _ _ (X 1) = _; simp [linHom]
    fin_cases i <;> dsimp
    · rw [hq0, hd0, map_add, map_smul, map_smul, hm0, hm1, hq0]
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      rw [show C (R := QuadraticAlgebra K (-3 : K) 0) (σ := Fin 2) half *
              (X 0 + C (3 : QuadraticAlgebra K (-3 : K) 0) * X 1) +
            C j * (C half * (-X 0 + X 1)) =
          C (half * 1 + j * -half) * X 0 + C (3 * half + j * half) * X 1 by
          simp only [map_add, map_mul, map_neg, map_one, map_ofNat]; ring, hj0, hj1, map_mul]
      ring
    · rw [hq1, hd1, map_sub, map_smul, map_smul, hm0, hm1, hq1]
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      rw [show C (R := QuadraticAlgebra K (-3 : K) 0) (σ := Fin 2) half *
              (X 0 + C (3 : QuadraticAlgebra K (-3 : K) 0) * X 1) -
            C j * (C half * (-X 0 + X 1)) =
          C (half * 1 - j * -half) * X 0 + C (3 * half - j * half) * X 1 by
          simp only [map_sub, map_mul, map_neg, map_one, map_ofNat]; ring, hjb0, hjb1, map_neg,
        map_mul]
      ring
  exact AlgHom.congr_fun heq q

private lemma signFlip_quadEigen (K : Type*) [Field K] [CharZero K]
    (q : MvPolynomial (Fin 2) (QuadraticAlgebra K (-3 : K) 0)) :
    signFlipAlgEquiv (QuadraticAlgebra K (-3 : K) 0) (quadEigenEquiv K q) =
      quadEigenEquiv K (MvPolynomial.renameEquiv _ (Equiv.swap 0 1) q) := by
  have heq : (signFlipAlgEquiv (QuadraticAlgebra K (-3 : K) 0) * quadEigenEquiv K).toAlgHom =
      (quadEigenEquiv K * MvPolynomial.renameEquiv _ (Equiv.swap (0 : Fin 2) 1)).toAlgHom := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    change signFlipAlgEquiv _ (quadEigenEquiv K (X i)) =
      quadEigenEquiv K (MvPolynomial.renameEquiv _ (Equiv.swap 0 1) (X i))
    have hq0 : quadEigenEquiv K (X 0) =
        X 0 + (QuadraticAlgebra.omega : QuadraticAlgebra K (-3 : K) 0) • X 1 := by
      change linHom _ _ _ _ (X 0) = _; simp [linHom]
    have hq1 : quadEigenEquiv K (X 1) =
        X 0 - (QuadraticAlgebra.omega : QuadraticAlgebra K (-3 : K) 0) • X 1 := by
      change linHom _ _ _ _ (X 1) = _; simp [linHom, sub_eq_add_neg]
    fin_cases i <;> dsimp
    · rw [hq0, map_add, map_smul, signFlipAlgEquiv_X_zero, signFlipAlgEquiv_X_one,
        renameEquiv_apply, rename_X, Equiv.swap_apply_left, hq1, smul_neg, sub_eq_add_neg]
    · rw [hq1, map_sub, map_smul, signFlipAlgEquiv_X_zero, signFlipAlgEquiv_X_one,
        renameEquiv_apply, rename_X, Equiv.swap_apply_right, hq0, smul_neg, sub_neg_eq_add]
  exact AlgHom.congr_fun heq q

private lemma mem_adjoin_uv_of_diag_swap {K : Type*} [Field K] [CharZero K]
    {q : MvPolynomial (Fin 2) (QuadraticAlgebra K (-3 : K) 0)}
    (hd : diagLamEquiv K q = q)
    (hs : MvPolynomial.renameEquiv _ (Equiv.swap (0 : Fin 2) 1) q = q) :
    q ∈ Algebra.adjoin (QuadraticAlgebra K (-3 : K) 0) {X 0 * X 1, X 0 ^ 6 + X 1 ^ 6} := by
  let half : QuadraticAlgebra K (-3 : K) 0 := ⟨(2 : K)⁻¹, 0⟩
  have hdiag_mon (d : Fin 2 →₀ ℕ) (c : QuadraticAlgebra K (-3 : K) 0) :
      diagLamEquiv K (monomial d c) =
        monomial d (lamQuad K ^ d 0 * lamQuadInv K ^ d 1 * c) := by
    have hd0 : diagLamEquiv K (X 0) = C (lamQuad K) * X 0 := by
      change linHom _ _ _ _ (X 0) = _
      simp [linHom, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    have hd1 : diagLamEquiv K (X 1) = C (lamQuadInv K) * X 1 := by
      change linHom _ _ _ _ (X 1) = _
      simp [linHom, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [monomial_finTwo, map_mul, map_mul, map_pow, map_pow, ← MvPolynomial.algebraMap_eq,
      AlgEquiv.commutes, MvPolynomial.algebraMap_eq, hd0, hd1, monomial_finTwo]
    simp only [map_mul, map_pow]; ring
  have hhalf : half • (q + MvPolynomial.renameEquiv _ (Equiv.swap (0 : Fin 2) 1) q) = q := by
    rw [hs, ← two_smul (QuadraticAlgebra K (-3 : K) 0) q, smul_smul,
      show half * 2 = 1 by ext <;> simp [half], one_smul]
  suffices hmem : half • (q + MvPolynomial.renameEquiv _ (Equiv.swap (0 : Fin 2) 1) q) ∈
      Algebra.adjoin (QuadraticAlgebra K (-3 : K) 0) {X 0 * X 1, X 0 ^ 6 + X 1 ^ 6} by
    rwa [hhalf] at hmem
  refine Subalgebra.smul_mem _ ?_ _
  conv_rhs => rw [q.as_sum, map_sum]
  rw [← Finset.sum_add_distrib]
  refine sum_mem fun d hd_mem ↦ ?_
  have hmod : d 0 % 6 = d 1 % 6 := by
    have hsum : diagLamEquiv K q =
        ∑ e ∈ q.support, monomial e (lamQuad K ^ e 0 * lamQuadInv K ^ e 1 * q.coeff e) := by
      conv_lhs => rw [q.as_sum, map_sum]
      exact Finset.sum_congr rfl fun e _ ↦ hdiag_mon e _
    have hcoeff : lamQuad K ^ d 0 * lamQuadInv K ^ d 1 * q.coeff d = q.coeff d := by
      simpa [coeff_sum, coeff_monomial, Finset.sum_ite_eq', hd_mem] using
        (congr_arg (fun p ↦ p.coeff d) (hd.symm.trans hsum)).symm
    have hmul : lamQuad K ^ d 0 * ((lamQuad K ^ d 1 * lamQuadInv K ^ d 1) * q.coeff d) =
        lamQuad K ^ d 1 * q.coeff d := by
      rw [show lamQuad K ^ d 0 * ((lamQuad K ^ d 1 * lamQuadInv K ^ d 1) * q.coeff d) =
        lamQuad K ^ d 1 * (lamQuad K ^ d 0 * lamQuadInv K ^ d 1 * q.coeff d) by ring, hcoeff]
    rw [← mul_pow, lamQuad_mul_inv, one_pow, one_mul] at hmul
    exact mod_six_eq_of_lamQuad_pow_mul_eq (d 0) (d 1) (q.coeff d) hmul (mem_support_iff.mp hd_mem)
  have hmon1 : monomial d (q.coeff d) = C (q.coeff d) * (X 0 ^ d 0 * X 1 ^ d 1) :=
    monomial_finTwo d (q.coeff d)
  have hmon2 : MvPolynomial.renameEquiv _ (Equiv.swap (0 : Fin 2) 1) (monomial d (q.coeff d)) =
      C (q.coeff d) * (X 0 ^ d 1 * X 1 ^ d 0) := by
    rw [hmon1, map_mul, map_mul, map_pow, map_pow, renameEquiv_apply, rename_C, renameEquiv_apply,
      rename_X, renameEquiv_apply, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
      mul_comm (X 1 ^ d 0)]
  rw [hmon2, hmon1, ← mul_add]
  refine mul_mem (algebraMap_mem _ _) ?_
  have hsym (a b : ℕ) (hle : a ≤ b) (hm : a % 6 = b % 6) :
      X (R := QuadraticAlgebra K (-3 : K) 0) (σ := Fin 2) 0 ^ a * X 1 ^ b +
        X 0 ^ b * X 1 ^ a ∈
        Algebra.adjoin (QuadraticAlgebra K (-3 : K) 0) {X 0 * X 1, X 0 ^ 6 + X 1 ^ 6} := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero (by omega : (b - a) % 6 = 0)
    rw [show b = a + 6 * k by omega, pow_add, pow_add, pow_mul, pow_mul,
      show X (R := QuadraticAlgebra K (-3 : K) 0) (σ := Fin 2) 0 ^ a * (X 1 ^ a * (X 1 ^ 6) ^ k) +
          X 0 ^ a * (X 0 ^ 6) ^ k * X 1 ^ a =
          (X 0 * X 1) ^ a * ((X 0 ^ 6) ^ k + (X 1 ^ 6) ^ k) by ring]
    refine mul_mem (pow_mem (Algebra.subset_adjoin (by simp)) _) ?_
    have hsub : Algebra.adjoin (QuadraticAlgebra K (-3 : K) 0)
          {(X (R := QuadraticAlgebra K (-3 : K) 0) (σ := Fin 2) 0 ^ 6) * X 1 ^ 6,
            X 0 ^ 6 + X 1 ^ 6} ≤
        Algebra.adjoin (QuadraticAlgebra K (-3 : K) 0) {X 0 * X 1, X 0 ^ 6 + X 1 ^ 6} := by
      rw [Algebra.adjoin_le_iff]; rintro _ (rfl | rfl)
      · rw [← mul_pow]; exact pow_mem (Algebra.subset_adjoin (by simp)) 6
      · exact Algebra.subset_adjoin (by simp)
    exact hsub (pow_add_pow_mem_adjoin (X 0 ^ 6) (X 1 ^ 6) k)
  rcases le_total (d 0) (d 1) with hle | hle
  · exact hsym (d 0) (d 1) hle hmod
  · rw [add_comm (X 0 ^ d 0 * X 1 ^ d 1)]; exact hsym (d 1) (d 0) hle hmod.symm

private noncomputable def polyReProj {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin 2) (QuadraticAlgebra K (-3 : K) 0)) : MvPolynomial (Fin 2) K :=
  ∑ d ∈ p.support, monomial d (p.coeff d).re

private lemma polyReProj_monomial {K : Type*} [CommRing K] (d : Fin 2 →₀ ℕ)
    (c : QuadraticAlgebra K (-3 : K) 0) : polyReProj (monomial d c) = monomial d c.re := by
  classical
  by_cases hc : c = 0 <;> simp [polyReProj, hc, support_monomial, coeff_monomial]

private lemma polyReProj_add {K : Type*} [CommRing K]
    (p q : MvPolynomial (Fin 2) (QuadraticAlgebra K (-3 : K) 0)) :
    polyReProj (p + q) = polyReProj p + polyReProj q := by
  classical
  have hsum (r : MvPolynomial (Fin 2) (QuadraticAlgebra K (-3 : K) 0))
      (hs : r.support ⊆ p.support ∪ q.support) :
      polyReProj r = ∑ d ∈ p.support ∪ q.support, monomial d (r.coeff d).re :=
    Finset.sum_subset hs fun d _ hdr ↦ by
      rw [notMem_support_iff.mp hdr, QuadraticAlgebra.re_zero, map_zero]
  rw [hsum p Finset.subset_union_left, hsum q Finset.subset_union_right,
    hsum (p + q) support_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, QuadraticAlgebra.re_add, map_add]

private lemma polyReProj_C_mul_map {K : Type*} [CommRing K]
    (c : QuadraticAlgebra K (-3 : K) 0) (g : MvPolynomial (Fin 2) K) :
    polyReProj (C c * MvPolynomial.map (algebraMap K _) g) = C c.re * g := by
  induction g using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [map_monomial, C_mul_monomial, polyReProj_monomial, QuadraticAlgebra.algebraMap_eq,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_C, mul_zero, add_zero, QuadraticAlgebra.re_C,
      C_mul_monomial]
  | add g₁ g₂ hg₁ hg₂ => rw [map_add, mul_add, polyReProj_add, hg₁, hg₂, mul_add]

private lemma polyReProj_aeval_map {K : Type*} [CommRing K]
    (h₁ h₂ : MvPolynomial (Fin 2) K)
    (Q : MvPolynomial (Fin 2) (QuadraticAlgebra K (-3 : K) 0)) :
    polyReProj (MvPolynomial.aeval
      ![MvPolynomial.map (algebraMap K _) h₁, MvPolynomial.map (algebraMap K _) h₂] Q) =
      MvPolynomial.aeval ![h₁, h₂] (polyReProj Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial e c =>
    conv_rhs => rw [polyReProj_monomial, monomial_finTwo]
    simp only [map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, MvPolynomial.algebraMap_eq]
    conv_lhs =>
      rw [monomial_finTwo, map_mul, map_mul, map_pow, map_pow, aeval_C, aeval_X, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        MvPolynomial.algebraMap_eq, ← map_pow, ← map_pow, ← map_mul, polyReProj_C_mul_map]
  | add Q₁ Q₂ hQ₁ hQ₂ => rw [map_add, polyReProj_add, hQ₁, hQ₂, polyReProj_add, map_add]

/-- The order-12 dihedral invariant subalgebra `d6InvariantSubalgebra K` equals
`K[w^2 + 3z^2, w^6 + 15w^4z^2 + 15w^2z^4 + 33z^6]` over any field `K` of characteristic `0`. -/
theorem d6InvariantSubalgebra_eq_adjoin (K : Type*) [Field K] [CharZero K] :
    d6InvariantSubalgebra K = Algebra.adjoin K {evenTensorGen₁ K, evenTensorGen₂ K} := by
  refine le_antisymm ?_ ?_
  · intro p hp
    rw [mem_d6InvariantSubalgebra] at hp
    let L := QuadraticAlgebra K (-3 : K) 0
    let ι : K →+* L := algebraMap K L
    let pL : MvPolynomial (Fin 2) L := MvPolynomial.map ι p
    let h₁L : MvPolynomial (Fin 2) L := MvPolynomial.map ι (evenTensorGen₁ K)
    let h₂L : MvPolynomial (Fin 2) L := MvPolynomial.map ι (evenTensorGen₂ K)
    have hR : macWilliamsSignFlipQuad K pL = pL := by
      rw [macWilliamsSignFlipQuad_map, AlgEquiv.mul_apply, hp.2, hp.1]
    have hS : signFlipAlgEquiv L pL = pL := by
      have hsign : ∀ r : MvPolynomial (Fin 2) K,
          signFlipAlgEquiv (QuadraticAlgebra K (-3 : K) 0) (MvPolynomial.map ι r) =
            MvPolynomial.map ι (signFlipAlgEquiv K r) := fun r ↦ by
        induction r using MvPolynomial.induction_on' with
        | monomial e c =>
          rw [map_monomial, signFlipAlgEquiv_monomial, signFlipAlgEquiv_monomial, map_monomial]
          congr 1; simp
        | add r₁ r₂ hr₁ hr₂ => simp only [map_add] at hr₁ hr₂ ⊢; rw [hr₁, hr₂]
      exact (hsign p).trans (congr_arg (MvPolynomial.map ι) hp.2)
    let q := (quadEigenEquiv K).symm pL
    have hpq : quadEigenEquiv K q = pL := (quadEigenEquiv K).apply_symm_apply pL
    have hqadj : q ∈ Algebra.adjoin L {X 0 * X 1, X 0 ^ 6 + X 1 ^ 6} :=
      mem_adjoin_uv_of_diag_swap
        ((quadEigenEquiv K).injective (by rw [← macWilliamsSignFlipQuad_quadEigen, hpq, hR]))
        ((quadEigenEquiv K).injective (by rw [← signFlip_quadEigen, hpq, hS]))
    have hpLadj : pL ∈ Algebra.adjoin L {h₁L, h₂L} := by
      have hq0 : quadEigenEquiv K (X 0) = X 0 + (QuadraticAlgebra.omega : L) • X 1 := by
        change linHom _ _ _ _ (X 0) = _; simp [linHom]
      have hq1 : quadEigenEquiv K (X 1) = X 0 - (QuadraticAlgebra.omega : L) • X 1 := by
        change linHom _ _ _ _ (X 1) = _; simp [linHom, sub_eq_add_neg]
      have hj2 : (QuadraticAlgebra.omega : L) ^ 2 = -3 := by
        rw [sq]; ext <;> simp [QuadraticAlgebra.omega]
      have hh1 : h₁L = (X 0) ^ 2 + 3 * (X 1) ^ 2 := by
        simp [h₁L, evenTensorGen₁_def, nsmul_eq_mul]
      have hh2 : h₂L = (X 0) ^ 6 + 15 * ((X 0) ^ 4 * (X 1) ^ 2) +
          15 * ((X 0) ^ 2 * (X 1) ^ 4) + 33 * (X 1) ^ 6 := by
        simp [h₂L, evenTensorGen₂_def, nsmul_eq_mul]
      have hsub : Subalgebra.map (quadEigenEquiv K).toAlgHom
          (Algebra.adjoin L {X 0 * X 1, X 0 ^ 6 + X 1 ^ 6}) ≤ Algebra.adjoin L {h₁L, h₂L} := by
        rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
        rintro _ ⟨_, rfl | rfl, rfl⟩
        · have huv : (quadEigenEquiv K).toAlgHom (X 0 * X 1) = h₁L := by
            change quadEigenEquiv K (X 0 * X 1) = _
            rw [map_mul, hq0, hq1]; simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
            trans (X (R := L) (σ := Fin 2) 0) ^ 2 -
                C ((QuadraticAlgebra.omega : L) ^ 2) * (X 1) ^ 2
            · rw [map_pow]; ring
            · rw [hj2, map_neg, map_ofNat, hh1]; ring
          rw [huv]; exact Algebra.subset_adjoin (by simp)
        · have hu6 : (quadEigenEquiv K).toAlgHom (X 0 ^ 6 + X 1 ^ 6) =
              (20 : L) • h₁L ^ 3 - (18 : L) • h₂L := by
            change quadEigenEquiv K (X 0 ^ 6 + X 1 ^ 6) = _
            have hj4 : (QuadraticAlgebra.omega : L) ^ 4 = 9 := by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hj2]; norm_num
            have hj6 : (QuadraticAlgebra.omega : L) ^ 6 = -27 := by
              rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hj2]; norm_num
            rw [map_add, map_pow, map_pow, hq0, hq1]
            simp only [Algebra.smul_def, map_ofNat, MvPolynomial.algebraMap_eq]
            trans 2 * (X (R := L) (σ := Fin 2) 0) ^ 6 +
                30 * C ((QuadraticAlgebra.omega : L) ^ 2) * (X 0) ^ 4 * (X 1) ^ 2 +
                30 * C ((QuadraticAlgebra.omega : L) ^ 4) * (X 0) ^ 2 * (X 1) ^ 4 +
                2 * C ((QuadraticAlgebra.omega : L) ^ 6) * (X 1) ^ 6
            · simp only [map_pow]; ring
            · rw [hj2, hj4, hj6, hh1, hh2]; simp only [map_neg, map_ofNat]; ring
          rw [hu6]
          exact sub_mem (Subalgebra.smul_mem _ (pow_mem (Algebra.subset_adjoin (by simp)) 3) _)
            (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) _)
      exact hpq ▸ hsub ⟨q, hqadj, rfl⟩
    have hrange : Algebra.adjoin L {h₁L, h₂L} ≤ (MvPolynomial.aeval ![h₁L, h₂L]).range := by
      rw [Algebra.adjoin_le_iff]; rintro _ (rfl | rfl)
      · exact ⟨X 0, by simp⟩
      · exact ⟨X 1, by simp⟩
    obtain ⟨Q, hQ⟩ := hrange hpLadj
    change MvPolynomial.aeval ![h₁L, h₂L] Q = pL at hQ
    have hmap_proj : polyReProj pL = p := by
      simpa [QuadraticAlgebra.re_one] using polyReProj_C_mul_map (K := K) 1 p
    have hmem : MvPolynomial.aeval ![evenTensorGen₁ K, evenTensorGen₂ K] (polyReProj Q) ∈
        Algebra.adjoin K {evenTensorGen₁ K, evenTensorGen₂ K} := by
      have hr : (MvPolynomial.aeval ![evenTensorGen₁ K, evenTensorGen₂ K]).range ≤
          Algebra.adjoin K {evenTensorGen₁ K, evenTensorGen₂ K} := by
        rintro _ ⟨R, rfl⟩
        induction R using MvPolynomial.induction_on' with
        | monomial e c =>
          rw [monomial_finTwo, map_mul, map_mul, map_pow, map_pow]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          exact mul_mem (algebraMap_mem _ _)
            (mul_mem (pow_mem (Algebra.subset_adjoin (by simp)) _)
              (pow_mem (Algebra.subset_adjoin (by simp)) _))
        | add R₁ R₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
      exact hr ⟨polyReProj Q, rfl⟩
    rwa [← polyReProj_aeval_map, hQ, hmap_proj] at hmem
  · rw [Algebra.adjoin_le_iff]; rintro _ (rfl | rfl)
    · change evenTensorGen₁ K ∈ d6InvariantSubalgebra K
      rw [mem_d6InvariantSubalgebra]
      exact ⟨macWilliamsAlgEquiv_evenTensorGen₁ K, signFlipAlgEquiv_evenTensorGen₁ K⟩
    · change evenTensorGen₂ K ∈ d6InvariantSubalgebra K
      rw [mem_d6InvariantSubalgebra]
      exact ⟨macWilliamsAlgEquiv_evenTensorGen₂ K, signFlipAlgEquiv_evenTensorGen₂ K⟩

/-- The two even-tensor `D₆` generators `w^2 + 3z^2` and `w^6 + 15w^4z^2 + 15w^2z^4 + 33z^6`
are algebraically independent over any field `K` of characteristic `0`. -/
theorem algebraicIndependent_evenTensorGens (K : Type*) [Field K] [CharZero K] :
    AlgebraicIndependent K ![evenTensorGen₁ K, evenTensorGen₂ K] := by
  rw [algebraicIndependent_iff]
  intro P hP
  let e := MvPolynomial.finSuccEquiv K 1
  have hx0 : e (X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  have hx1 : e (X 1) = Polynomial.C (X 0) := MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
  have hx0' : e.symm Polynomial.X = (X 0 : MvPolynomial (Fin 2) K) :=
    e.injective (by simp [hx0])
  have heC0 (a : K) : e (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, IsScalarTower.algebraMap_apply K
      (MvPolynomial (Fin 1) K) (Polynomial (MvPolynomial (Fin 1) K)),
      Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
  have hdiff : evenTensorGen₂ K - 96 * X (R := K) (σ := Fin 2) 1 ^ 6 =
      evenTensorGen₁ K * (X 0 ^ 4 + 12 • (X 0 ^ 2 * X 1 ^ 2) - 21 • X 1 ^ 4) := by
    simp only [evenTensorGen₁_def, evenTensorGen₂_def, nsmul_eq_mul]; ring
  suffices H : ∀ n (f : Polynomial (MvPolynomial (Fin 1) K)), f.natDegree ≤ n →
      MvPolynomial.aeval ![evenTensorGen₁ K, evenTensorGen₂ K] (e.symm f) = 0 → f = 0 by
    exact e.injective (by simpa [map_zero] using H (e P).natDegree (e P) le_rfl (by simpa using hP))
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hfdeg hf
    have hcoeff0 : f.coeff 0 = 0 := by
      rw [← Polynomial.divX_mul_X_add f] at hf
      have hf' : MvPolynomial.aeval ![evenTensorGen₁ K, evenTensorGen₂ K] (e.symm f.divX) *
          evenTensorGen₁ K + MvPolynomial.aeval ![evenTensorGen₁ K, evenTensorGen₂ K]
            (e.symm (Polynomial.C (f.coeff 0))) = 0 := by
        simpa [map_add, map_mul, hx0'] using hf
      let r : Polynomial K := MvPolynomial.uniqueAlgEquiv K (Fin 1) (f.coeff 0)
      have hevC : MvPolynomial.aeval ![evenTensorGen₁ K, evenTensorGen₂ K]
          (e.symm (Polynomial.C (f.coeff 0))) = r.eval₂ C (evenTensorGen₂ K) := by
        have hr : f.coeff 0 = (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm r :=
          ((MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm_apply_apply _).symm
        conv_lhs => rw [hr]
        induction r using Polynomial.induction_on' with
        | add r₁ r₂ hr₁ hr₂ => simp only [map_add, Polynomial.eval₂_add, hr₁, hr₂]
        | monomial k a =>
          have hX : (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm Polynomial.X = X 0 := by
            apply (MvPolynomial.uniqueAlgEquiv K (Fin 1)).injective; simp
          have hCa : (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm (Polynomial.C a) =
              MvPolynomial.C a := by
            rw [← Polynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
          have hmon : (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm (Polynomial.monomial k a) =
              MvPolynomial.C a * (X 0) ^ k := by
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hCa, hX]
          have heC : e.symm (Polynomial.C (MvPolynomial.C a * (X (R := K) (σ := Fin 1) 0) ^ k)) =
              MvPolynomial.C a * (X 1) ^ k := by
            apply e.injective
            rw [AlgEquiv.apply_symm_apply, map_mul, map_pow, map_mul, map_pow, heC0, hx1]
          rw [hmon, heC]; simp [Polynomial.eval₂_monomial]
      rw [hevC] at hf'
      have hdvd : evenTensorGen₁ K ∣ r.eval₂ C (96 * X (R := K) (σ := Fin 2) 1 ^ 6) := by
        have hsub := Polynomial.sub_dvd_eval_sub (evenTensorGen₂ K) (96 * X 1 ^ 6)
          (r.map MvPolynomial.C)
        simp only [Polynomial.eval_map] at hsub
        have h1d : evenTensorGen₁ K ∣
            r.eval₂ C (evenTensorGen₂ K) - r.eval₂ C (96 * X (R := K) (σ := Fin 2) 1 ^ 6) :=
          dvd_trans (by rw [hdiff]; exact dvd_mul_right _ _) hsub
        have h2d : evenTensorGen₁ K ∣ r.eval₂ C (evenTensorGen₂ K) := by
          rw [eq_neg_of_add_eq_zero_right hf']; exact dvd_neg.mpr (dvd_mul_left _ _)
        exact (dvd_sub_right h2d).mp h1d
      obtain ⟨T, hT⟩ := hdvd
      have hT0 : T = 0 := by
        by_contra hTne
        have heT : e T ≠ 0 := fun h ↦ hTne (e.injective (by simpa using h))
        have he1 : e (evenTensorGen₁ K) = Polynomial.X ^ 2 + Polynomial.C (3 • X 0 ^ 2) := by
          simp only [evenTensorGen₁_def, map_add, map_pow, map_nsmul, hx0, hx1]
        have hmonic : (e (evenTensorGen₁ K)).Monic := by
          rw [he1]; exact Polynomial.monic_X_pow_add_C _ two_ne_zero
        have hconst : e (r.eval₂ C (96 * X (R := K) (σ := Fin 2) 1 ^ 6)) =
            Polynomial.C (r.eval₂ MvPolynomial.C (96 * X 0 ^ 6)) := by
          induction r using Polynomial.induction_on' with
          | add r₁ r₂ hr₁ hr₂ =>
            rw [Polynomial.eval₂_add, Polynomial.eval₂_add, map_add, map_add, hr₁, hr₂]
          | monomial k c =>
            simp only [Polynomial.eval₂_monomial, map_mul, map_pow, map_ofNat, hx1, heC0]
        have hdegL : (e (r.eval₂ C (96 * X (R := K) (σ := Fin 2) 1 ^ 6))).natDegree = 0 := by
          rw [hconst, Polynomial.natDegree_C]
        have hdegR : (e (evenTensorGen₁ K * T)).natDegree ≥ 2 := by
          rw [map_mul, hmonic.natDegree_mul' heT, he1, Polynomial.natDegree_X_pow_add_C]; omega
        rw [← hT] at hdegR; omega
      rw [hT0, mul_zero] at hT
      have hpoly0 : r.comp (96 * Polynomial.X ^ 6) = 0 := by
        have hev2 := congr_arg (MvPolynomial.aeval ![(0 : Polynomial K), Polynomial.X]) hT
        have hlhs : MvPolynomial.aeval ![(0 : Polynomial K), Polynomial.X]
            (r.eval₂ C (96 * X (R := K) (σ := Fin 2) 1 ^ 6)) = r.comp (96 * Polynomial.X ^ 6) := by
          induction r using Polynomial.induction_on' with
          | add r₁ r₂ hr₁ hr₂ => rw [Polynomial.eval₂_add, map_add, hr₁, hr₂, Polynomial.add_comp]
          | monomial k c => simp [Polynomial.eval₂_monomial, Polynomial.monomial_comp]
        simpa [hlhs] using hev2
      have hr0 : r = 0 := by
        by_contra hrne
        have hpos : (96 * (Polynomial.X : Polynomial K) ^ 6).natDegree = 6 := by
          rw [show (96 : Polynomial K) = Polynomial.C (96 : K) by
              rw [show (96 : Polynomial K) = (96 : ℕ) • 1 by norm_num, ← Polynomial.C_1,
                ← map_nsmul]; congr 1; norm_num,
            Polynomial.natDegree_C_mul_X_pow 6 _ (by norm_num)]
        have hdeg := Polynomial.natDegree_comp (p := r) (q := 96 * Polynomial.X ^ 6)
        rw [hpoly0, Polynomial.natDegree_zero, hpos] at hdeg
        have hrC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : r.natDegree = 0)
        rw [hrC, Polynomial.C_comp] at hpoly0
        exact hrne (by rw [hrC, hpoly0])
      exact (AddEquiv.map_eq_zero_iff (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toAddEquiv).mp hr0
    obtain ⟨g, rfl⟩ := Polynomial.X_dvd_iff.mpr hcoeff0
    by_cases hgn : g = 0
    · rw [hgn, mul_zero]
    · have hgdeg : g.natDegree < n := by have hd := Polynomial.natDegree_X_mul hgn; omega
      have he1 : evenTensorGen₁ K ≠ 0 := fun hzero ↦ by
        have := congr_arg (MvPolynomial.eval ![1, 0]) hzero
        simp [evenTensorGen₁_def] at this
      have hae : MvPolynomial.aeval ![evenTensorGen₁ K, evenTensorGen₂ K] (e.symm g) = 0 :=
        (mul_eq_zero.mp (by simpa [map_mul, hx0'] using hf)).resolve_left he1
      rw [ih g.natDegree hgdeg g le_rfl hae, mul_zero]

end DihedralSix

end Papers.arxiv_2211_02756
