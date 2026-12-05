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

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Order-2 Quantum MacWilliams Invariant Ring

Formalizes the order-2 quantum MacWilliams group invariant ring in Section 3
(`\label{section:scalar}`, lines 300–310) of ChunJun Cao and Brad Lackey,
*Quantum weight enumerators and tensor networks* (`arXiv:2211.02756`,
`enumerators_journal.tex`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.02756».macWilliamsAlgEquiv`,
  `Papers.«arxiv-2211.02756».macWilliamsInvariantSubalgebra`,
  `Papers.«arxiv-2211.02756».macWilliamsGen₁`, `Papers.«arxiv-2211.02756».macWilliamsGen₂`,
  `Papers.«arxiv-2211.02756».macWilliamsInvariantSubalgebra_eq_adjoin`,
  `Papers.«arxiv-2211.02756».algebraicIndependent_macWilliamsGens`.
- `Papers.«arxiv-2211.02756».signFlipAlgEquiv`,
  `Papers.«arxiv-2211.02756».macWilliamsGen₁_two`, `Papers.«arxiv-2211.02756».macWilliamsGen₂_two`,
  `Papers.«arxiv-2211.02756».macWilliamsInvariantSubalgebra_two_eq_adjoin`.

## Source correspondence

- `enumerators_journal.tex`, Section 3 (`\label{section:scalar}`),
  lines 300–310.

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

private lemma algebraicIndependent_X_pow {K : Type*} [CommRing K] {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    AlgebraicIndependent K ![X (R := K) (σ := Fin 2) 0 ^ a, X 1 ^ b] := by
  have hinj : Function.Injective (fun e : Fin 2 →₀ ℕ ↦
      Finsupp.single (0 : Fin 2) (a * e 0) + Finsupp.single 1 (b * e 1)) := by
    intro e₁ e₂ h; ext i; fin_cases i <;> dsimp
    · have h0 := congr($h 0); simp at h0; exact h0.resolve_right ha
    · have h1 := congr($h 1); simp at h1; exact h1.resolve_right hb
  have hcoeff (p : MvPolynomial (Fin 2) K) (d : Fin 2 →₀ ℕ) :
      (MvPolynomial.aeval ![X (R := K) (σ := Fin 2) 0 ^ a, X 1 ^ b] p).coeff
        (Finsupp.single 0 (a * d 0) + Finsupp.single 1 (b * d 1)) = p.coeff d := by
    induction p using MvPolynomial.induction_on' with
    | monomial e r =>
      have hm : MvPolynomial.aeval ![X (R := K) (σ := Fin 2) 0 ^ a, X 1 ^ b] (monomial e r) =
          monomial (Finsupp.single 0 (a * e 0) + Finsupp.single 1 (b * e 1)) r := by
        rw [monomial_finTwo, map_mul, map_mul, map_pow, map_pow, aeval_C, aeval_X, aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← pow_mul, ← pow_mul,
          MvPolynomial.algebraMap_eq,
          monomial_finTwo (Finsupp.single 0 (a * e 0) + Finsupp.single 1 (b * e 1)) r]
        simp [Finsupp.add_apply]
      rw [hm, coeff_monomial, coeff_monomial]
      split_ifs with h1 h2 h2
      · rfl
      · change (fun x : Fin 2 →₀ ℕ ↦
            Finsupp.single (0 : Fin 2) (a * x 0) + Finsupp.single 1 (b * x 1)) e =
          (fun x ↦ Finsupp.single 0 (a * x 0) + Finsupp.single 1 (b * x 1)) d at h1
        exact absurd (hinj h1) h2
      · exact absurd (h2 ▸ rfl) h1
      · rfl
    | add p q hp hq =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  rw [algebraicIndependent_iff_injective_aeval]
  intro p q hpq; ext d
  have hc := congr_arg (fun r : MvPolynomial (Fin 2) K ↦
    r.coeff (Finsupp.single 0 (a * d 0) + Finsupp.single 1 (b * d 1))) hpq
  exact (hcoeff p d).symm.trans (hc.trans (hcoeff q d))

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

/-! ### Part A: Order-2 MacWilliams invariant ring for arbitrary local dimension `q ≥ 1` -/

section MacWilliams

/-- The order-2 quantum MacWilliams `K`-algebra automorphism on bivariate enumerator polynomials
`MvPolynomial (Fin 2) K` for local dimension `q ≥ 1`, sending
`X 0 ↦ ((q : K)⁻¹) • (X 0 + ((q : K)^2 - 1) • X 1)` and `X 1 ↦ ((q : K)⁻¹) • (X 0 - X 1)`. -/
noncomputable def macWilliamsAlgEquiv (K : Type*) [Field K] [CharZero K]
    (q : ℕ) [NeZero q] : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  let f : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
    MvPolynomial.aeval fun i : Fin 2 ↦
      if i = 0 then ((q : K)⁻¹) • (X 0 + ((q : K) ^ 2 - 1) • X 1)
      else ((q : K)⁻¹) • (X 0 - X 1)
  have hf : f.comp f = AlgHom.id K _ := by
    have hq : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    fin_cases i
    · change f (f (X 0)) = X 0
      have h0 : C (R := K) (σ := Fin 2)
          ((q : K)⁻¹ * (q : K)⁻¹ + (q : K)⁻¹ * ((q : K) ^ 2 - 1) * (q : K)⁻¹) = 1 := by
        rw [show (q : K)⁻¹ * (q : K)⁻¹ + (q : K)⁻¹ * ((q : K) ^ 2 - 1) * (q : K)⁻¹ = 1 by
          field_simp; ring, map_one]
      have h1 : C (R := K) (σ := Fin 2)
          ((q : K)⁻¹ * ((q : K)⁻¹ * ((q : K) ^ 2 - 1)) -
            (q : K)⁻¹ * ((q : K) ^ 2 - 1) * (q : K)⁻¹) = 0 := by
        rw [show (q : K)⁻¹ * ((q : K)⁻¹ * ((q : K) ^ 2 - 1)) -
            (q : K)⁻¹ * ((q : K) ^ 2 - 1) * (q : K)⁻¹ = 0 by ring, map_zero]
      simp only [f, aeval_X, Fin.isValue, ↓reduceIte, one_ne_zero, map_mul, aeval_C, map_add,
        map_sub, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      rw [show C (R := K) (σ := Fin 2) (q : K)⁻¹ *
            (C (q : K)⁻¹ * (X 0 + (C ((q : K) ^ 2) - C 1) * X 1) +
              (C ((q : K) ^ 2) - C 1) * (C (q : K)⁻¹ * (X 0 - X 1))) =
          C ((q : K)⁻¹ * (q : K)⁻¹ + (q : K)⁻¹ * ((q : K) ^ 2 - 1) * (q : K)⁻¹) * X 0 +
            C ((q : K)⁻¹ * ((q : K)⁻¹ * ((q : K) ^ 2 - 1)) -
              (q : K)⁻¹ * ((q : K) ^ 2 - 1) * (q : K)⁻¹) * X 1 by
            simp only [map_add, map_sub, map_mul]; ring, h0, h1, one_mul, zero_mul, add_zero]
    · change f (f (X 1)) = X 1
      have h1 : C (R := K) (σ := Fin 2)
          ((q : K)⁻¹ * ((q : K)⁻¹ * ((q : K) ^ 2 - 1)) + (q : K)⁻¹ * (q : K)⁻¹) = 1 := by
        rw [show (q : K)⁻¹ * ((q : K)⁻¹ * ((q : K) ^ 2 - 1)) + (q : K)⁻¹ * (q : K)⁻¹ = 1 by
          field_simp; ring, map_one]
      simp only [f, aeval_X, Fin.isValue, one_ne_zero, ↓reduceIte, map_mul, aeval_C, map_sub,
        Algebra.smul_def, MvPolynomial.algebraMap_eq]
      rw [show C (R := K) (σ := Fin 2) (q : K)⁻¹ *
            (C (q : K)⁻¹ * (X 0 + (C ((q : K) ^ 2) - C 1) * X 1) - C (q : K)⁻¹ * (X 0 - X 1)) =
          C ((q : K)⁻¹ * ((q : K)⁻¹ * ((q : K) ^ 2 - 1)) + (q : K)⁻¹ * (q : K)⁻¹) * X 1 by
            simp only [map_add, map_sub, map_mul]; ring, h1, one_mul]
  AlgEquiv.ofAlgHom f f hf hf

/-- Definitional `MvPolynomial.aeval` formula for `macWilliamsAlgEquiv K q`. -/
theorem macWilliamsAlgEquiv_def (K : Type*) [Field K] [CharZero K] (q : ℕ) [NeZero q]
    (p : MvPolynomial (Fin 2) K) :
    macWilliamsAlgEquiv K q p = MvPolynomial.aeval
      (fun i : Fin 2 ↦
        if i = 0 then ((q : K)⁻¹) • (X 0 + ((q : K) ^ 2 - 1) • X 1)
        else ((q : K)⁻¹) • (X 0 - X 1)) p := by rfl

/-- Action of `macWilliamsAlgEquiv K q` on the first variable `X 0` (`w`). -/
@[simp, grind =]
theorem macWilliamsAlgEquiv_X_zero (K : Type*) [Field K] [CharZero K] (q : ℕ) [NeZero q] :
    macWilliamsAlgEquiv K q (X 0) = ((q : K)⁻¹) • (X 0 + ((q : K) ^ 2 - 1) • X 1) := by
  simp [macWilliamsAlgEquiv_def]

/-- Action of `macWilliamsAlgEquiv K q` on the second variable `X 1` (`z`). -/
@[simp, grind =]
theorem macWilliamsAlgEquiv_X_one (K : Type*) [Field K] [CharZero K] (q : ℕ) [NeZero q] :
    macWilliamsAlgEquiv K q (X 1) = ((q : K)⁻¹) • (X 0 - X 1) := by
  simp [macWilliamsAlgEquiv_def]

/-- `macWilliamsAlgEquiv K q` is self-inverse. -/
@[simp, grind =]
theorem macWilliamsAlgEquiv_symm (K : Type*) [Field K] [CharZero K] (q : ℕ) [NeZero q] :
    (macWilliamsAlgEquiv K q).symm = macWilliamsAlgEquiv K q := by rfl

/-- Applying `macWilliamsAlgEquiv K q` twice is the identity on polynomials. -/
@[simp, grind =]
theorem macWilliamsAlgEquiv_apply_apply (K : Type*) [Field K] [CharZero K] (q : ℕ) [NeZero q]
    (p : MvPolynomial (Fin 2) K) :
    macWilliamsAlgEquiv K q (macWilliamsAlgEquiv K q p) = p :=
  (macWilliamsAlgEquiv K q).symm_apply_apply p

/-- `macWilliamsAlgEquiv K q` is an order-2 involution (`comp = id`). -/
theorem macWilliamsAlgEquiv_trans_self (K : Type*) [Field K] [CharZero K] (q : ℕ) [NeZero q] :
    (macWilliamsAlgEquiv K q).trans (macWilliamsAlgEquiv K q) = AlgEquiv.refl :=
  AlgEquiv.ext (macWilliamsAlgEquiv_apply_apply K q)

/-- Multiplicative involution identity `σ * σ = 1` for `macWilliamsAlgEquiv K q`. -/
theorem macWilliamsAlgEquiv_mul_self (K : Type*) [Field K] [CharZero K] (q : ℕ) [NeZero q] :
    macWilliamsAlgEquiv K q * macWilliamsAlgEquiv K q = 1 :=
  macWilliamsAlgEquiv_trans_self K q

/-- The invariant subalgebra of `MvPolynomial (Fin 2) K` under `macWilliamsAlgEquiv K q`. -/
noncomputable def macWilliamsInvariantSubalgebra (K : Type*) [Field K] [CharZero K]
    (q : ℕ) [NeZero q] : Subalgebra K (MvPolynomial (Fin 2) K) :=
  AlgHom.equalizer (macWilliamsAlgEquiv K q).toAlgHom (AlgHom.id K _)

/-- Definitional formula for `macWilliamsInvariantSubalgebra K q` as an equalizer subalgebra. -/
theorem macWilliamsInvariantSubalgebra_def (K : Type*) [Field K] [CharZero K] (q : ℕ) [NeZero q] :
    macWilliamsInvariantSubalgebra K q =
      AlgHom.equalizer (macWilliamsAlgEquiv K q).toAlgHom (AlgHom.id K _) := by rfl

/-- Membership characterization for `macWilliamsInvariantSubalgebra K q`. -/
@[simp, grind =]
theorem mem_macWilliamsInvariantSubalgebra (K : Type*) [Field K] [CharZero K] (q : ℕ) [NeZero q]
    {p : MvPolynomial (Fin 2) K} :
    p ∈ macWilliamsInvariantSubalgebra K q ↔ macWilliamsAlgEquiv K q p = p :=
  AlgHom.mem_equalizer _ _ p

/-- First generator `w + (q - 1)z` of the order-2 quantum MacWilliams invariant ring. -/
noncomputable def macWilliamsGen₁ (K : Type*) [CommRing K] (q : ℕ) : MvPolynomial (Fin 2) K :=
  X 0 + ((q : K) - 1) • X 1

/-- Definitional formula for `macWilliamsGen₁ K q`. -/
theorem macWilliamsGen₁_def (K : Type*) [CommRing K] (q : ℕ) :
    macWilliamsGen₁ K q = X 0 + ((q : K) - 1) • X 1 := by
  unfold macWilliamsGen₁; rfl

/-- Second generator `w^2 + (q - 2)wz + (q^2 - q + 1)z^2` of the MacWilliams invariant ring. -/
noncomputable def macWilliamsGen₂ (K : Type*) [CommRing K] (q : ℕ) : MvPolynomial (Fin 2) K :=
  (X 0) ^ 2 + ((q : K) - 2) • (X 0 * X 1) + ((q : K) ^ 2 - (q : K) + 1) • (X 1) ^ 2

/-- Definitional formula for `macWilliamsGen₂ K q`. -/
theorem macWilliamsGen₂_def (K : Type*) [CommRing K] (q : ℕ) :
    macWilliamsGen₂ K q =
      (X 0) ^ 2 + ((q : K) - 2) • (X 0 * X 1) + ((q : K) ^ 2 - (q : K) + 1) • (X 1) ^ 2 := by
  unfold macWilliamsGen₂; rfl

/-- At `q = 2`, the first MacWilliams generator simplifies to `w + z`. -/
theorem macWilliamsGen₁_two (K : Type*) [CommRing K] : macWilliamsGen₁ K 2 = X 0 + X 1 := by
  rw [macWilliamsGen₁_def]; norm_num

/-- At `q = 2`, the second MacWilliams generator simplifies to `w^2 + 3z^2`. -/
theorem macWilliamsGen₂_two (K : Type*) [CommRing K] :
    macWilliamsGen₂ K 2 = (X 0) ^ 2 + 3 • (X 1) ^ 2 := by
  rw [macWilliamsGen₂_def, Nat.cast_ofNat, show (2 : K) - 2 = 0 by norm_num, zero_smul, add_zero,
    show (2 : K) ^ 2 - (2 : K) + 1 = 3 by norm_num, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    map_ofNat, nsmul_eq_mul, Nat.cast_ofNat]

/-- The first MacWilliams generator is invariant under `macWilliamsAlgEquiv K q`. -/
@[simp]
theorem macWilliamsAlgEquiv_macWilliamsGen₁ (K : Type*) [Field K] [CharZero K]
    (q : ℕ) [NeZero q] : macWilliamsAlgEquiv K q (macWilliamsGen₁ K q) = macWilliamsGen₁ K q := by
  have hq : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [macWilliamsGen₁_def, map_add, map_smul, macWilliamsAlgEquiv_X_zero, macWilliamsAlgEquiv_X_one]
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  have h0 : C (R := K) (σ := Fin 2) ((q : K)⁻¹ + ((q : K) - 1) * (q : K)⁻¹) = 1 := by
    rw [show (q : K)⁻¹ + ((q : K) - 1) * (q : K)⁻¹ = 1 by field_simp; ring, map_one]
  have h1 : C (R := K) (σ := Fin 2)
      ((q : K)⁻¹ * ((q : K) ^ 2 - 1) - ((q : K) - 1) * (q : K)⁻¹) = C ((q : K) - 1) := by
    congr 1; field_simp; ring
  rw [show C (R := K) (σ := Fin 2) (q : K)⁻¹ * (X 0 + C ((q : K) ^ 2 - 1) * X 1) +
        C ((q : K) - 1) * (C (q : K)⁻¹ * (X 0 - X 1)) =
      C ((q : K)⁻¹ + ((q : K) - 1) * (q : K)⁻¹) * X 0 +
        C ((q : K)⁻¹ * ((q : K) ^ 2 - 1) - ((q : K) - 1) * (q : K)⁻¹) * X 1 by
      simp only [map_add, map_sub, map_mul]; ring, h0, h1, one_mul]

/-- The second MacWilliams generator is invariant under `macWilliamsAlgEquiv K q`. -/
@[simp]
theorem macWilliamsAlgEquiv_macWilliamsGen₂ (K : Type*) [Field K] [CharZero K]
    (q : ℕ) [NeZero q] : macWilliamsAlgEquiv K q (macWilliamsGen₂ K q) = macWilliamsGen₂ K q := by
  have hq : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [macWilliamsGen₂_def, map_add, map_add, map_pow, map_smul, map_mul, map_smul, map_pow,
    macWilliamsAlgEquiv_X_zero, macWilliamsAlgEquiv_X_one]
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_add, map_pow, map_one,
    map_ofNat]
  set qC : MvPolynomial (Fin 2) K := C (q : K)
  set a : MvPolynomial (Fin 2) K := X 0 + (qC ^ 2 - 1) * X 1
  set b : MvPolynomial (Fin 2) K := X 0 - X 1
  have hcancel : C (R := K) (σ := Fin 2) ((q : K)⁻¹ ^ 2) * qC ^ 2 = 1 := by
    change C ((q : K)⁻¹ ^ 2) * C (q : K) ^ 2 = 1
    rw [← map_pow, ← map_mul, show (q : K)⁻¹ ^ 2 * (q : K) ^ 2 = 1 by field_simp, map_one]
  rw [show (C (q : K)⁻¹ * a) ^ 2 + (qC - 2) * (C (q : K)⁻¹ * a * (C (q : K)⁻¹ * b)) +
        (qC ^ 2 - qC + 1) * (C (q : K)⁻¹ * b) ^ 2 =
      C ((q : K)⁻¹ ^ 2) * (a ^ 2 + (qC - 2) * (a * b) + (qC ^ 2 - qC + 1) * b ^ 2) by
      rw [map_pow]; ring,
    show a ^ 2 + (qC - 2) * (a * b) + (qC ^ 2 - qC + 1) * b ^ 2 =
      qC ^ 2 * ((X 0) ^ 2 + (qC - 2) * (X 0 * X 1) + (qC ^ 2 - qC + 1) * (X 1) ^ 2) by
      dsimp [a, b]; ring,
    ← mul_assoc, hcancel, one_mul]

/-- The parity sign-flip `K`-algebra automorphism on `MvPolynomial (Fin 2) K` sending
`X 0 ↦ X 0` and `X 1 ↦ -X 1`. -/
noncomputable def signFlipAlgEquiv (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  let f : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
    MvPolynomial.aeval fun i : Fin 2 ↦ if i = 0 then X 0 else -X 1
  have hf : f.comp f = AlgHom.id K _ := MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [f]
  AlgEquiv.ofAlgHom f f hf hf

/-- Definitional `MvPolynomial.aeval` formula for `signFlipAlgEquiv K`. -/
theorem signFlipAlgEquiv_def (K : Type*) [CommRing K] (p : MvPolynomial (Fin 2) K) :
    signFlipAlgEquiv K p =
      MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then X 0 else -X 1) p := by rfl

/-- Action of `signFlipAlgEquiv K` on `X 0`. -/
@[simp, grind =]
theorem signFlipAlgEquiv_X_zero (K : Type*) [CommRing K] : signFlipAlgEquiv K (X 0) = X 0 := by
  simp [signFlipAlgEquiv_def]

/-- Action of `signFlipAlgEquiv K` on `X 1`. -/
@[simp, grind =]
theorem signFlipAlgEquiv_X_one (K : Type*) [CommRing K] : signFlipAlgEquiv K (X 1) = -X 1 := by
  simp [signFlipAlgEquiv_def]

/-- `signFlipAlgEquiv K` is self-inverse. -/
@[simp, grind =]
theorem signFlipAlgEquiv_symm (K : Type*) [CommRing K] :
    (signFlipAlgEquiv K).symm = signFlipAlgEquiv K := by rfl

/-- Applying `signFlipAlgEquiv K` twice is the identity on polynomials. -/
@[simp, grind =]
theorem signFlipAlgEquiv_apply_apply (K : Type*) [CommRing K] (p : MvPolynomial (Fin 2) K) :
    signFlipAlgEquiv K (signFlipAlgEquiv K p) = p :=
  (signFlipAlgEquiv K).symm_apply_apply p

/-- `signFlipAlgEquiv K` is an order-2 involution (`comp = id`). -/
theorem signFlipAlgEquiv_trans_self (K : Type*) [CommRing K] :
    (signFlipAlgEquiv K).trans (signFlipAlgEquiv K) = AlgEquiv.refl :=
  AlgEquiv.ext (signFlipAlgEquiv_apply_apply K)

/-- Multiplicative involution identity `τ * τ = 1` for `signFlipAlgEquiv K`. -/
theorem signFlipAlgEquiv_mul_self (K : Type*) [CommRing K] :
    signFlipAlgEquiv K * signFlipAlgEquiv K = 1 :=
  signFlipAlgEquiv_trans_self K

private noncomputable def macWilliamsEigenEquiv (K : Type*) [Field K] [CharZero K]
    (q : ℕ) [NeZero q] : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  have hq : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let c := (2 * (q : K))⁻¹
  linEquiv 1 ((q : K) - 1) 1 (-((q : K) + 1)) (c * ((q : K) + 1)) (c * ((q : K) - 1)) c (-c)
    (by dsimp [c]; field_simp; ring) (by dsimp [c]; ring) (by dsimp [c]; ring)
    (by dsimp [c]; field_simp; ring) (by dsimp [c]; field_simp; ring) (by dsimp [c]; ring)
    (by dsimp [c]; ring) (by dsimp [c]; field_simp; ring)

private lemma macWilliamsEigenEquiv_X_zero (K : Type*) [Field K] [CharZero K]
    (q : ℕ) [NeZero q] : macWilliamsEigenEquiv K q (X 0) = macWilliamsGen₁ K q := by
  change linHom _ _ _ _ (X 0) = _; simp [linHom, macWilliamsGen₁_def]

private lemma macWilliamsEigenEquiv_X_one (K : Type*) [Field K] [CharZero K]
    (q : ℕ) [NeZero q] : macWilliamsEigenEquiv K q (X 1) = X 0 - ((q : K) + 1) • X 1 := by
  change linHom _ _ _ _ (X 1) = _
  simp only [linHom, aeval_X, Fin.isValue, one_ne_zero, ↓reduceIte, one_smul]
  rw [sub_eq_add_neg, neg_smul]

private lemma macWilliamsAlgEquiv_eigen (K : Type*) [Field K] [CharZero K]
    (q : ℕ) [NeZero q] (r : MvPolynomial (Fin 2) K) :
    macWilliamsAlgEquiv K q (macWilliamsEigenEquiv K q r) =
      macWilliamsEigenEquiv K q (signFlipAlgEquiv K r) := by
  have hq : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have heq : (macWilliamsAlgEquiv K q * macWilliamsEigenEquiv K q).toAlgHom =
      (macWilliamsEigenEquiv K q * signFlipAlgEquiv K).toAlgHom := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    change macWilliamsAlgEquiv K q (macWilliamsEigenEquiv K q (X i)) =
      macWilliamsEigenEquiv K q (signFlipAlgEquiv K (X i))
    fin_cases i <;> dsimp
    · rw [macWilliamsEigenEquiv_X_zero, macWilliamsAlgEquiv_macWilliamsGen₁,
        signFlipAlgEquiv_X_zero, macWilliamsEigenEquiv_X_zero]
    · rw [macWilliamsEigenEquiv_X_one, map_sub, map_smul, macWilliamsAlgEquiv_X_zero,
        macWilliamsAlgEquiv_X_one, signFlipAlgEquiv_X_one, map_neg, macWilliamsEigenEquiv_X_one]
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      have h0 : C (R := K) (σ := Fin 2) ((q : K)⁻¹ - ((q : K) + 1) * (q : K)⁻¹) = -1 := by
        rw [show (q : K)⁻¹ - ((q : K) + 1) * (q : K)⁻¹ = -1 by field_simp; ring, map_neg, map_one]
      have h1 : C (R := K) (σ := Fin 2)
          ((q : K)⁻¹ * ((q : K) ^ 2 - 1) + ((q : K) + 1) * (q : K)⁻¹) = C ((q : K) + 1) := by
        congr 1; field_simp; ring
      rw [show C (R := K) (σ := Fin 2) (q : K)⁻¹ * (X 0 + C ((q : K) ^ 2 - 1) * X 1) -
            C ((q : K) + 1) * (C (q : K)⁻¹ * (X 0 - X 1)) =
          C ((q : K)⁻¹ - ((q : K) + 1) * (q : K)⁻¹) * X 0 +
            C ((q : K)⁻¹ * ((q : K) ^ 2 - 1) + ((q : K) + 1) * (q : K)⁻¹) * X 1 by
            simp only [map_add, map_sub, map_mul]; ring, h0, h1]; ring
  exact AlgHom.congr_fun heq r

private lemma signFlipAlgEquiv_monomial {K : Type*} [CommRing K] (d : Fin 2 →₀ ℕ) (c : K) :
    signFlipAlgEquiv K (monomial d c) = monomial d ((-1) ^ d 1 * c) := by
  rw [monomial_finTwo, map_mul, map_mul, map_pow, map_pow, ← MvPolynomial.algebraMap_eq,
    AlgEquiv.commutes, MvPolynomial.algebraMap_eq, signFlipAlgEquiv_X_zero, signFlipAlgEquiv_X_one,
    neg_pow, show C c * (X (R := K) (σ := Fin 2) 0 ^ d 0 * ((-1) ^ d 1 * X 1 ^ d 1)) =
      C ((-1) ^ d 1 * c) * (X 0 ^ d 0 * X 1 ^ d 1) by
      rw [show ((-1 : MvPolynomial (Fin 2) K) ^ d 1) = C ((-1 : K) ^ d 1) by simp, map_mul]
      ring,
    ← monomial_finTwo]

private lemma mem_adjoin_X0_X1_sq_of_signFlip {K : Type*} [Field K] [CharZero K]
    {r : MvPolynomial (Fin 2) K} (hr : signFlipAlgEquiv K r = r) :
    r ∈ Algebra.adjoin K {X 0, (X 1) ^ 2} := by
  rw [r.as_sum]
  refine sum_mem fun d hd ↦ ?_
  have hdvd : 2 ∣ d 1 := by
    have hcoeff : (-1) ^ d 1 * r.coeff d = r.coeff d := by
      have hsum : signFlipAlgEquiv K r =
          ∑ e ∈ r.support, monomial e ((-1) ^ e 1 * r.coeff e) := by
        conv_lhs => rw [r.as_sum, map_sum]
        exact Finset.sum_congr rfl fun e _ ↦ signFlipAlgEquiv_monomial e _
      simpa [coeff_sum, coeff_monomial, Finset.sum_ite_eq', hd] using
        (congr_arg (fun p ↦ p.coeff d) (hr.symm.trans hsum)).symm
    by_contra hodd
    have hnot : ¬Even (d 1) := by rwa [even_iff_two_dvd]
    rw [(Nat.not_even_iff_odd.mp hnot).neg_one_pow, neg_one_mul] at hcoeff
    have h2 : (2 : K) * r.coeff d = 0 := by
      rw [show (2 : K) * r.coeff d = r.coeff d - (-r.coeff d) by ring, hcoeff, sub_self]
    exact (mem_support_iff.mp hd) ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  obtain ⟨k, hk⟩ := hdvd
  rw [show monomial d (r.coeff d) = C (r.coeff d) * (X 0) ^ (d 0) * ((X 1) ^ 2) ^ k by
    rw [monomial_finTwo, hk, pow_mul, mul_assoc]]
  exact mul_mem (mul_mem (algebraMap_mem _ _) (pow_mem (Algebra.subset_adjoin (by simp)) _))
    (pow_mem (Algebra.subset_adjoin (by simp)) _)

/-- The order-2 quantum MacWilliams invariant ring equals `K[w + (q - 1)z, w^2 + (q - 2)wz +
(q^2 - q + 1)z^2]` for every field `K` of characteristic `0` and every `q ≥ 1`. -/
theorem macWilliamsInvariantSubalgebra_eq_adjoin (K : Type*) [Field K] [CharZero K]
    (q : ℕ) [NeZero q] :
    macWilliamsInvariantSubalgebra K q =
      Algebra.adjoin K {macWilliamsGen₁ K q, macWilliamsGen₂ K q} := by
  refine le_antisymm ?_ ?_
  · intro p hp
    rw [mem_macWilliamsInvariantSubalgebra] at hp
    let r := (macWilliamsEigenEquiv K q).symm p
    have hpr : macWilliamsEigenEquiv K q r = p := (macWilliamsEigenEquiv K q).apply_symm_apply p
    have hr : signFlipAlgEquiv K r = r := (macWilliamsEigenEquiv K q).injective
      (by rw [← macWilliamsAlgEquiv_eigen, hpr, hp])
    have hsub : Subalgebra.map (macWilliamsEigenEquiv K q).toAlgHom
        (Algebra.adjoin K {X 0, (X 1) ^ 2}) ≤
        Algebra.adjoin K {macWilliamsGen₁ K q, macWilliamsGen₂ K q} := by
      rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro _ ⟨_, rfl | rfl, rfl⟩
      · change macWilliamsEigenEquiv K q (X 0) ∈ _
        rw [macWilliamsEigenEquiv_X_zero]; exact Algebra.subset_adjoin (by simp)
      · change macWilliamsEigenEquiv K q ((X 1) ^ 2) ∈ _
        have hx1sq : macWilliamsEigenEquiv K q ((X 1) ^ 2) =
            (4 : K) • macWilliamsGen₂ K q - (3 : K) • (macWilliamsGen₁ K q) ^ 2 := by
          rw [map_pow, macWilliamsEigenEquiv_X_one, macWilliamsGen₁_def, macWilliamsGen₂_def]
          simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_add, map_pow,
            map_one, map_ofNat]
          ring
        rw [hx1sq]
        exact sub_mem (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) _)
          (Subalgebra.smul_mem _ (pow_mem (Algebra.subset_adjoin (by simp)) 2) _)
    exact hpr ▸ hsub ⟨r, mem_adjoin_X0_X1_sq_of_signFlip hr, rfl⟩
  · rw [Algebra.adjoin_le_iff]; rintro _ (rfl | rfl)
    · change macWilliamsGen₁ K q ∈ macWilliamsInvariantSubalgebra K q
      rw [mem_macWilliamsInvariantSubalgebra, macWilliamsAlgEquiv_macWilliamsGen₁]
    · change macWilliamsGen₂ K q ∈ macWilliamsInvariantSubalgebra K q
      rw [mem_macWilliamsInvariantSubalgebra, macWilliamsAlgEquiv_macWilliamsGen₂]

/-- At `q = 2`, the order-2 quantum MacWilliams invariant ring equals `K[w + z, w^2 + 3z^2]`. -/
theorem macWilliamsInvariantSubalgebra_two_eq_adjoin (K : Type*) [Field K] [CharZero K] :
    macWilliamsInvariantSubalgebra K 2 =
      Algebra.adjoin K {X 0 + X 1, (X 0) ^ 2 + 3 • (X 1) ^ 2} := by
  rw [macWilliamsInvariantSubalgebra_eq_adjoin, macWilliamsGen₁_two, macWilliamsGen₂_two]

/-- The two MacWilliams generators `w + (q - 1)z` and `w^2 + (q - 2)wz + (q^2 - q + 1)z^2` are
algebraically independent over `K` for any characteristic-zero field `K` and `q ≥ 1`. -/
theorem algebraicIndependent_macWilliamsGens (K : Type*) [Field K] [CharZero K]
    (q : ℕ) [NeZero q] :
    AlgebraicIndependent K ![macWilliamsGen₁ K q, macWilliamsGen₂ K q] := by
  let ψ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval fun i : Fin 2 ↦
        if i = 0 then X 0 else ((4 : K)⁻¹ * 3) • (X 0) ^ 2 + (4 : K)⁻¹ • X 1)
      (MvPolynomial.aeval fun i : Fin 2 ↦
        if i = 0 then X 0 else (4 : K) • X 1 - (3 : K) • (X 0) ^ 2)
      (MvPolynomial.algHom_ext fun i ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply]
        fin_cases i
        · change (MvPolynomial.aeval _) ((MvPolynomial.aeval _) (X 0)) = X 0; simp
        · change (MvPolynomial.aeval _) ((MvPolynomial.aeval _) (X 1)) = X 1
          rw [aeval_X]
          simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Algebra.smul_def,
            MvPolynomial.algebraMap_eq, map_sub, map_mul, aeval_C, map_pow, aeval_X]
          rw [show C (R := K) (σ := Fin 2) 4 *
                (C (4 : K)⁻¹ * C 3 * X 0 ^ 2 + C (4 : K)⁻¹ * X 1) - C 3 * X 0 ^ 2 =
              C ((4 : K) * ((4 : K)⁻¹ * 3) - 3) * X 0 ^ 2 + C ((4 : K) * (4 : K)⁻¹) * X 1 by
              simp only [map_sub, map_mul]; ring,
            show ((4 : K) * ((4 : K)⁻¹ * 3) - 3 : K) = 0 by norm_num,
            show ((4 : K) * (4 : K)⁻¹ : K) = 1 by norm_num, map_zero, map_one, zero_mul, one_mul,
            zero_add])
      (MvPolynomial.algHom_ext fun i ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply]
        fin_cases i
        · change (MvPolynomial.aeval _) ((MvPolynomial.aeval _) (X 0)) = X 0; simp
        · change (MvPolynomial.aeval _) ((MvPolynomial.aeval _) (X 1)) = X 1
          rw [aeval_X]
          simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Algebra.smul_def,
            MvPolynomial.algebraMap_eq, map_add, map_mul, aeval_C, map_pow, aeval_X]
          rw [show C (R := K) (σ := Fin 2) (4 : K)⁻¹ * C 3 * X 0 ^ 2 +
                C (4 : K)⁻¹ * (C 4 * X 1 - C 3 * X 0 ^ 2) =
              C (((4 : K)⁻¹ * 3) - (4 : K)⁻¹ * 3) * X 0 ^ 2 + C ((4 : K)⁻¹ * 4) * X 1 by
              simp only [map_sub, map_mul]; ring,
            sub_self, show ((4 : K)⁻¹ * 4 : K) = 1 by norm_num, map_zero, map_one, zero_mul,
            one_mul, zero_add])
  have hcomp : MvPolynomial.aeval ![macWilliamsGen₁ K q, macWilliamsGen₂ K q] =
      (macWilliamsEigenEquiv K q).toAlgHom.comp
        ((MvPolynomial.aeval ![X (R := K) (σ := Fin 2) 0 ^ 1, X 1 ^ 2]).comp ψ.toAlgHom) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    fin_cases i
    · change MvPolynomial.aeval ![macWilliamsGen₁ K q, macWilliamsGen₂ K q] (X 0) =
        macWilliamsEigenEquiv K q
          (MvPolynomial.aeval ![X (R := K) (σ := Fin 2) 0 ^ 1, X 1 ^ 2] (ψ (X 0)))
      rw [aeval_X, Matrix.cons_val_zero]; simp [ψ, macWilliamsEigenEquiv_X_zero]
    · change MvPolynomial.aeval ![macWilliamsGen₁ K q, macWilliamsGen₂ K q] (X 1) =
        macWilliamsEigenEquiv K q
          (MvPolynomial.aeval ![X (R := K) (σ := Fin 2) 0 ^ 1, X 1 ^ 2] (ψ (X 1)))
      rw [aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hψ1 : ψ (X 1) = ((4 : K)⁻¹ * 3) • X 0 ^ 2 + (4 : K)⁻¹ • X 1 := by simp [ψ]
      rw [hψ1, map_add, map_smul, map_smul, map_pow, aeval_X, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_one]
      change macWilliamsGen₂ K q =
        macWilliamsEigenEquiv K q (((4 : K)⁻¹ * 3) • X 0 ^ 2 + (4 : K)⁻¹ • X 1 ^ 2)
      rw [map_add, map_smul, map_smul, map_pow, map_pow, macWilliamsEigenEquiv_X_zero,
        macWilliamsEigenEquiv_X_one, macWilliamsGen₁_def, macWilliamsGen₂_def]
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_add, map_pow, map_one,
        map_ofNat, map_mul]
      rw [show C (4 : K)⁻¹ * 3 * (X (R := K) (σ := Fin 2) 0 + (C (q : K) - 1) * X 1) ^ 2 +
            C (4 : K)⁻¹ * (X 0 - (C (q : K) + 1) * X 1) ^ 2 =
          C ((4 : K)⁻¹ * 4) * ((X 0) ^ 2 + (C (q : K) - 2) * (X 0 * X 1) +
            (C (q : K) ^ 2 - C (q : K) + 1) * (X 1) ^ 2) by
            simp only [map_mul, map_ofNat]; ring,
        show ((4 : K)⁻¹ * 4 : K) = 1 by norm_num, map_one, one_mul]
  rw [algebraicIndependent_iff_injective_aeval]
  have h12 : Function.Injective
      (MvPolynomial.aeval ![X (R := K) (σ := Fin 2) 0 ^ 1, X 1 ^ 2]) :=
    algebraicIndependent_iff_injective_aeval.mp
      (algebraicIndependent_X_pow (K := K) one_ne_zero two_ne_zero)
  change Function.Injective (MvPolynomial.aeval ![macWilliamsGen₁ K q, macWilliamsGen₂ K q])
  rw [hcomp]
  exact (macWilliamsEigenEquiv K q).injective.comp (h12.comp ψ.injective)

end MacWilliams

end Papers.arxiv_2211_02756
