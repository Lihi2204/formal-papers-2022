module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ying Zhao, "Skew constacyclic codes over a class of finite commutative semisimple rings",
arXiv:2205.08964 (v1, 2022), https://arxiv.org/abs/2205.08964.
Original paper copyright (c) 2022 Ying Zhao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.OreExtension.EulerQuotient
public import PaperLib.Algebra.OreExtension.Factorization
public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.FinCases
import TauCeti.FieldTheory.Finite.Four
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Skew Constacyclic Codes over Finite Fields

Formalization of Section 2.1 (`CodeoverF.tex`, lines 26–134) of Ying Zhao's *"Skew constacyclic
codes over a class of finite commutative semisimple rings"* (`arXiv:2205.08964v1`).

## Main declarations & source correspondence

* `Papers.arxiv_2205_08964.skewConstacyclicShift`,
  `Papers.arxiv_2205_08964.skewConstacyclicShiftEquiv`,
  `Papers.arxiv_2205_08964.IsSkewConstacyclicCode`,
  `Papers.arxiv_2205_08964.IsSkewCyclicCode`,
  `Papers.arxiv_2205_08964.skewPoly_existsUnique_div_mod`
  (`CodeoverF.tex`, Definitions 2.3–2.4 and Theorem 2.5, lines 29–49).
* `Papers.arxiv_2205_08964.ringEquivToIntAlgHom`, `Papers.arxiv_2205_08964.SkewPoly`,
  `Papers.arxiv_2205_08964.SkewQuot`, `Papers.arxiv_2205_08964.fieldSkewQuotEquiv`,
  `Papers.arxiv_2205_08964.isSkewConstacyclicCode_iff_exists_submodule`
  (`CodeoverF.tex`, Theorem 2.6).
* `Papers.arxiv_2205_08964.existsUnique_monic_generator_skewPoly`,
  `Papers.arxiv_2205_08964.genSkewPoly`, `Papers.arxiv_2205_08964.skewGenMatrix`,
  `Papers.arxiv_2205_08964.isGeneratorMatrix_skewGenMatrix`,
  `Papers.arxiv_2205_08964.skewConstacyclicCodeEquivMonicRightDvd`,
  `Papers.arxiv_2205_08964.nontrivialSkewConstacyclicCodeEquiv`,
  `Papers.arxiv_2205_08964.gf4_skew_factorization_example`,
  `Papers.arxiv_2205_08964.erratum_gf4_skew_factorization_ne`
  (`CodeoverF.tex`, Definition 2.7, `\eqref{eq:genmat}`, and Example 2.1, lines 84–108).
* `TauCeti.IsQuasiTwistedCode`,
  `Papers.arxiv_2205_08964.isQuasiTwistedCode_gcd_of_isSkewConstacyclicCode`,
  `Papers.arxiv_2205_08964.isConstacyclicCode_of_coprime_orderOf`,
  `Papers.arxiv_2205_08964.gf4_cyclic_not_skewCyclic_remark`
  (`CodeoverF.tex`, Definition 2.8, Theorem 2.9, and Remark 2.2, lines 110–133).

## Formalization Notes

* `CodeoverF.tex`, Example 2.1, line 107 (`arXiv:2205.08964v1`) writes
  `(x^2 + \alpha^2 x + 1)(x + \alpha)` instead of `(x^2 + \alpha x + 1)(x + \alpha)` for
  `x^3 - \alpha` over `F_4[x; \theta]`; see `erratum_gf4_skew_factorization_ne` and
  `gf4_skew_factorization_example`.
-/

@[expose] public section

namespace Papers.arxiv_2205_08964

open Finset Matrix TauCeti TauCeti.OreExtension

/-! ### 1. Skew constacyclic shift and skew constacyclic codes -/

section SkewShift

/-- The `(θ, λ)`-constacyclic shift on `Fin n → F`, mapping `(v_0, …, v_{n-1})` to
`(λ * θ(v_{n-1}), θ(v_0), …, θ(v_{n-2}))` (and identity on `Fin 0`). -/
def skewConstacyclicShift (F : Type*) [Semiring F] (n : ℕ) (θ : F →+* F) (lam : F) :
    (Fin n → F) →+ (Fin n → F) where
  toFun v i := if (i : ℕ) = 0 then lam * θ (v ((cyclicShiftPerm n).symm i))
    else θ (v ((cyclicShiftPerm n).symm i))
  map_zero' := funext fun i ↦ by split_ifs <;> simp
  map_add' u v := funext fun i ↦ by
    simp only [Pi.add_apply, map_add]; split_ifs <;> [exact mul_add _ _ _; rfl]

/-- Defining equation for `skewConstacyclicShift`. -/
theorem skewConstacyclicShift_def (F : Type*) [Semiring F] (n : ℕ) (θ : F →+* F) (lam : F) :
    skewConstacyclicShift F n θ lam =
      { toFun := fun v i ↦ if (i : ℕ) = 0 then lam * θ (v ((cyclicShiftPerm n).symm i))
          else θ (v ((cyclicShiftPerm n).symm i))
        map_zero' := (skewConstacyclicShift F n θ lam).map_zero'
        map_add' := (skewConstacyclicShift F n θ lam).map_add' } := rfl

/-- Coordinate evaluation of `skewConstacyclicShift`. -/
@[simp, grind =]
theorem skewConstacyclicShift_apply (F : Type*) [Semiring F] (n : ℕ) (θ : F →+* F) (lam : F)
    (v : Fin n → F) (i : Fin n) :
    skewConstacyclicShift F n θ lam v i =
      if (i : ℕ) = 0 then lam * θ (v ((cyclicShiftPerm n).symm i))
      else θ (v ((cyclicShiftPerm n).symm i)) := rfl

/-- Semilinearity of `skewConstacyclicShift` under scalar multiplication. -/
theorem skewConstacyclicShift_smul {F : Type*} [CommSemiring F] (n : ℕ) (θ : F →+* F) (lam c : F)
    (v : Fin n → F) :
    skewConstacyclicShift F n θ lam (c • v) = θ c • skewConstacyclicShift F n θ lam v := by
  ext i; simp only [skewConstacyclicShift_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  split_ifs <;> [ring; rfl]

/-- When `θ = RingHom.id F`, `skewConstacyclicShift` coincides with `TauCeti.constacyclicShift`. -/
theorem skewConstacyclicShift_id (F : Type*) [CommSemiring F] (n : ℕ) (lam : Fˣ) :
    skewConstacyclicShift F n (RingHom.id F) (lam : F) =
      (constacyclicShift F n lam).toAddMonoidHom := by
  ext v i; simp [mul_comm]

/-- The `(θ, λ)`-constacyclic shift additive automorphism on `Fin n → F`. -/
def skewConstacyclicShiftEquiv (F : Type*) [Semiring F] (n : ℕ) (θ : F ≃+* F) (lam : Fˣ) :
    (Fin n → F) ≃+ (Fin n → F) where
  toFun := skewConstacyclicShift F n θ (lam : F)
  invFun v j :=
    if (cyclicShiftPerm n j : ℕ) = 0 then θ.symm (((lam⁻¹ : Fˣ) : F) * v (cyclicShiftPerm n j))
    else θ.symm (v (cyclicShiftPerm n j))
  map_add' := (skewConstacyclicShift F n θ (lam : F)).map_add'
  left_inv v := funext fun j ↦ by
    dsimp only; rw [skewConstacyclicShift_apply, Equiv.symm_apply_apply]; split_ifs <;> simp
  right_inv v := funext fun i ↦ by
    dsimp only; rw [skewConstacyclicShift_apply, Equiv.apply_symm_apply]; split_ifs <;> simp

/-- Defining equation for `skewConstacyclicShiftEquiv`. -/
theorem skewConstacyclicShiftEquiv_def (F : Type*) [Semiring F] (n : ℕ) (θ : F ≃+* F)
    (lam : Fˣ) :
    skewConstacyclicShiftEquiv F n θ lam =
      { toFun := skewConstacyclicShift F n θ (lam : F)
        invFun := fun v j ↦
          if (cyclicShiftPerm n j : ℕ) = 0 then
            θ.symm (((lam⁻¹ : Fˣ) : F) * v (cyclicShiftPerm n j))
          else θ.symm (v (cyclicShiftPerm n j))
        map_add' := (skewConstacyclicShift F n θ (lam : F)).map_add'
        left_inv := (skewConstacyclicShiftEquiv F n θ lam).left_inv
        right_inv := (skewConstacyclicShiftEquiv F n θ lam).right_inv } := rfl

/-- Coordinate evaluation of `skewConstacyclicShiftEquiv`. -/
@[simp]
theorem skewConstacyclicShiftEquiv_apply (F : Type*) [Semiring F] (n : ℕ) (θ : F ≃+* F)
    (lam : Fˣ) (v : Fin n → F) (i : Fin n) :
    skewConstacyclicShiftEquiv F n θ lam v i =
      if (i : ℕ) = 0 then lam * θ (v ((cyclicShiftPerm n).symm i))
      else θ (v ((cyclicShiftPerm n).symm i)) := rfl

/-- Coordinate evaluation of `(skewConstacyclicShiftEquiv F n θ lam).symm`. -/
@[simp]
theorem skewConstacyclicShiftEquiv_symm_apply (F : Type*) [Semiring F] (n : ℕ) (θ : F ≃+* F)
    (lam : Fˣ) (v : Fin n → F) (j : Fin n) :
    (skewConstacyclicShiftEquiv F n θ lam).symm v j =
      if (cyclicShiftPerm n j : ℕ) = 0 then θ.symm (((lam⁻¹ : Fˣ) : F) * v (cyclicShiftPerm n j))
      else θ.symm (v (cyclicShiftPerm n j)) := rfl

/-- A linear code `C : LinearCode F (Fin n)` is `θ`-`λ`-cyclic if it is closed under
`skewConstacyclicShift F n θ (lam : F)`. -/
def IsSkewConstacyclicCode {F : Type*} [Semiring F] {n : ℕ} (θ : F ≃+* F) (lam : Fˣ)
    (C : LinearCode F (Fin n)) : Prop :=
  ∀ v ∈ C, skewConstacyclicShift F n θ (lam : F) v ∈ C

/-- Unfolding `IsSkewConstacyclicCode`. -/
@[simp, grind =]
theorem isSkewConstacyclicCode_iff {F : Type*} [Semiring F] {n : ℕ} (θ : F ≃+* F) (lam : Fˣ)
    (C : LinearCode F (Fin n)) :
    IsSkewConstacyclicCode θ lam C ↔ ∀ v ∈ C, skewConstacyclicShift F n θ (lam : F) v ∈ C :=
  Iff.rfl

/-- A linear code `C : LinearCode F (Fin n)` is `θ`-cyclic if it is `θ`-`1`-cyclic. -/
def IsSkewCyclicCode {F : Type*} [Semiring F] {n : ℕ} (θ : F ≃+* F)
    (C : LinearCode F (Fin n)) : Prop := IsSkewConstacyclicCode θ 1 C

/-- Unfolding `IsSkewCyclicCode`. -/
@[simp, grind =]
theorem isSkewCyclicCode_iff {F : Type*} [Semiring F] {n : ℕ} (θ : F ≃+* F)
    (C : LinearCode F (Fin n)) :
    IsSkewCyclicCode θ C ↔ ∀ v ∈ C, skewConstacyclicShift F n θ 1 v ∈ C := Iff.rfl

/-- For the identity automorphism, `IsSkewConstacyclicCode` reduces to `TauCeti.IsConstacyclicCode`.
-/
theorem isSkewConstacyclicCode_id_iff {F : Type*} [CommSemiring F] {n : ℕ} (lam : Fˣ)
    (C : LinearCode F (Fin n)) :
    IsSkewConstacyclicCode (RingEquiv.refl F) lam C ↔ IsConstacyclicCode lam C := by
  have hshift : ∀ v : Fin n → F,
      skewConstacyclicShift F n (RingEquiv.refl F) (lam : F) v = constacyclicShift F n lam v :=
    fun v ↦ funext fun i ↦ by simp [mul_comm]
  simp_rw [isSkewConstacyclicCode_iff, isConstacyclicCode_iff, hshift]

/-- For the identity automorphism, `IsSkewCyclicCode` reduces to `TauCeti.IsCyclicCode`. -/
theorem isSkewCyclicCode_id_iff {F : Type*} [Semiring F] {n : ℕ} (C : LinearCode F (Fin n)) :
    IsSkewCyclicCode (RingEquiv.refl F) C ↔ IsCyclicCode C := by
  have hshift : ∀ v : Fin n → F,
      skewConstacyclicShift F n (RingEquiv.refl F) 1 v = cyclicShift F n v :=
    fun v ↦ funext fun i ↦ by simp
  simp_rw [isSkewCyclicCode_iff, isCyclicCode_iff, hshift]

end SkewShift

/-! ### 2. Skew polynomial ring, right division, isomorphism `Φ`, and left submodules -/

section SkewPolyModule

/-- View a ring automorphism `θ : R ≃+* R` as a `ℤ`-algebra endomorphism for `OreExtension`. -/
def ringEquivToIntAlgHom {R : Type*} [Ring R] (θ : R ≃+* R) : R →ₐ[ℤ] R where
  __ := θ.toRingHom
  commutes' n := map_intCast θ n

/-- Evaluation of `ringEquivToIntAlgHom`. -/
@[simp, grind =]
theorem ringEquivToIntAlgHom_apply {R : Type*} [Ring R] (θ : R ≃+* R) (a : R) :
    ringEquivToIntAlgHom θ a = θ a := rfl

/-- The skew polynomial ring `R[x; θ]` with zero skew derivation. -/
abbrev SkewPoly (R : Type*) [Ring R] (θ : R ≃+* R) := OreExtension (ringEquivToIntAlgHom θ) 0

/-- The left `R[x; θ]`-module quotient `R[x; θ] / ⟨x^n - λ⟩`. -/
abbrev SkewQuot (R : Type*) [Ring R] (θ : R ≃+* R) (n : ℕ) (lam : R) :=
  SkewPoly R θ ⧸ Ideal.span ({(X : SkewPoly R θ) ^ n - C lam} : Set (SkewPoly R θ))

/-- Right Euclidean division in `F[x; θ]` over a field `F`. -/
theorem skewPoly_existsUnique_div_mod {F : Type*} [Field F] (θ : F ≃+* F)
    (f g : SkewPoly F θ) (hg : g ≠ 0) :
    ∃! qr : SkewPoly F θ × SkewPoly F θ,
      f = qr.1 * g + qr.2 ∧ (qr.2 = 0 ∨ qr.2.natDegree < g.natDegree) :=
  existsUnique_div_mod_of_isUnit_leadingCoeff
    (isUnit_iff_ne_zero.mpr (leadingCoeff_eq_zero.not.mpr hg)) f

/-- Degree of `X ^ n - C lam` in `F[x; θ]` when `n ≠ 0`. -/
theorem natDegree_X_pow_sub_C_skew {F : Type*} [Field F] (θ : F ≃+* F) (n : ℕ)
    [NeZero n] (lam : F) : ((X : SkewPoly F θ) ^ n - C lam).natDegree = n := by
  refine le_antisymm ((natDegree_sub_le _ _).trans (max_le (natDegree_X_pow n).le (by simp)))
    (le_natDegree_of_ne_zero ?_)
  rw [coeff_sub, X_pow_eq_monomial, coeff_monomial, coeff_C]; simp [(NeZero.pos n).ne']

/-- `X ^ n - C lam` is nonzero in `F[x; θ]` when `n ≠ 0`. -/
theorem X_pow_sub_C_skew_ne_zero {F : Type*} [Field F] (θ : F ≃+* F) (n : ℕ)
    [NeZero n] (lam : F) : (X : SkewPoly F θ) ^ n - C lam ≠ 0 := by
  intro h; have hc := congrArg (fun p : SkewPoly F θ ↦ coeff p n) h
  rw [coeff_sub, X_pow_eq_monomial, coeff_monomial, coeff_C, coeff_zero] at hc
  simp [(NeZero.pos n).ne'] at hc

/-- The `F`-linear coordinate isomorphism `Φ : F^n ≃ₗ[F] F[x; θ] / ⟨x^n - λ⟩`. -/
@[no_expose]
noncomputable def fieldSkewQuotEquiv (F : Type*) [Field F] (θ : F ≃+* F) (n : ℕ) [NeZero n]
    (lam : F) : (Fin n → F) ≃ₗ[F] SkewQuot F θ n lam :=
  (LinearEquiv.funCongrLeft F F
    (Fin.castOrderIso (natDegree_X_pow_sub_C_skew θ n lam)).toEquiv).trans
    (quotSpanEquivFin (X_pow_sub_C_skew_ne_zero θ n lam)).symm

/-- Explicit quotient-representative evaluation of `fieldSkewQuotEquiv`. -/
@[simp, grind =]
theorem fieldSkewQuotEquiv_apply (F : Type*) [Field F] (θ : F ≃+* F) (n : ℕ) [NeZero n]
    (lam : F) (v : Fin n → F) :
    fieldSkewQuotEquiv F θ n lam v =
      Submodule.Quotient.mk (∑ i : Fin n, monomial (i : ℕ) (v i)) := by
  rw [fieldSkewQuotEquiv, LinearEquiv.trans_apply, quotSpanEquivFin_symm_apply]; congr 1
  refine Fintype.sum_equiv
    (Fin.castOrderIso (natDegree_X_pow_sub_C_skew θ n lam)).toEquiv _ _ fun i ↦ ?_
  simp [LinearEquiv.funCongrLeft]

/-- Applying `skewConstacyclicShift` corresponds under `fieldSkewQuotEquiv` to left multiplication
by `X` in `F[x; θ] / ⟨x^n - λ⟩`. -/
theorem fieldSkewQuotEquiv_skewConstacyclicShift (F : Type*) [Field F] (θ : F ≃+* F) (n : ℕ)
    [NeZero n] (lam : F) (v : Fin n → F) :
    fieldSkewQuotEquiv F θ n lam (skewConstacyclicShift F n θ lam v) =
      (X : SkewPoly F θ) • fieldSkewQuotEquiv F θ n lam v := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · rw [fieldSkewQuotEquiv_apply, fieldSkewQuotEquiv_apply, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, Finset.mul_sum, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [skewConstacyclicShift_apply, Fin.val_zero, ↓reduceIte, cyclicShiftPerm_symm_zero,
      RingEquiv.coe_toRingHom, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      cyclicShiftPerm_symm_succ, Fin.val_castSucc, X_mul_monomial, SigmaDerivation.coe_zero,
      Pi.zero_apply, map_zero, add_zero, ringEquivToIntAlgHom_apply, Fin.val_last]
    rw [Submodule.Quotient.eq]
    have hdiff :
        (monomial (σ := ringEquivToIntAlgHom θ) (δ := 0) 0 (lam * θ (v (Fin.last m))) +
          ∑ x : Fin m, monomial ((x : ℕ) + 1) (θ (v x.castSucc))) -
        ((∑ x : Fin m, monomial ((x : ℕ) + 1) (θ (v x.castSucc))) +
          monomial (m + 1) (θ (v (Fin.last m)))) =
        -(C (θ (v (Fin.last m))) * ((X : SkewPoly F θ) ^ (m + 1) - C lam)) := by
      rw [mul_sub, C_mul_X_pow_eq_monomial, ← C_mul, ← monomial_zero_left, mul_comm _ lam]; abel
    rw [hdiff]
    exact (Ideal.span ({(X : SkewPoly F θ) ^ (m + 1) - C lam} : Set (SkewPoly F θ))).neg_mem
      (Ideal.mem_span_singleton'.mpr ⟨C (θ (v (Fin.last m))), rfl⟩)

/-- A linear code `C` over `F` of length `n` is `θ`-`λ`-cyclic if and only if its image `Φ(C)` in
`F[x; θ] / ⟨x^n - λ⟩` is a left `F[x; θ]`-submodule. -/
theorem isSkewConstacyclicCode_iff_exists_submodule {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (θ : F ≃+* F) (lam : Fˣ) (C : LinearCode F (Fin n)) :
    IsSkewConstacyclicCode θ lam C ↔
      ∃ M : Submodule (SkewPoly F θ) (SkewQuot F θ n (lam : F)),
        M.restrictScalars F = C.map (fieldSkewQuotEquiv F θ n (lam : F)).toLinearMap := by
  let φ := fieldSkewQuotEquiv F θ n (lam : F)
  constructor
  · intro hC
    have hsmul : ∀ p : SkewPoly F θ, ∀ x ∈ C.map φ.toLinearMap, p • x ∈ C.map φ.toLinearMap := by
      intro p; induction p using induction_on_mul with
      | C a =>
        rintro _ ⟨v, hv, rfl⟩; change OreExtension.C a • φ v ∈ C.map φ.toLinearMap
        rw [fieldSkewQuotEquiv_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul,
          ← smul_eq_C_mul, Submodule.Quotient.mk_smul, ← fieldSkewQuotEquiv_apply, ← map_smul]
        exact ⟨a • v, C.smul_mem a hv, rfl⟩
      | X =>
        rintro _ ⟨v, hv, rfl⟩; change (X : SkewPoly F θ) • φ v ∈ C.map φ.toLinearMap
        rw [← fieldSkewQuotEquiv_skewConstacyclicShift]
        exact ⟨skewConstacyclicShift F n θ (lam : F) v, hC v hv, rfl⟩
      | add p q ihp ihq =>
        intro x hx; rw [add_smul]; exact (C.map φ.toLinearMap).add_mem (ihp x hx) (ihq x hx)
      | mul p q ihp ihq =>
        intro x hx; rw [mul_smul]; exact ihp (q • x) (ihq x hx)
    exact ⟨{
      carrier := C.map φ.toLinearMap
      zero_mem' := (C.map _).zero_mem
      add_mem' := (C.map _).add_mem
      smul_mem' := hsmul
    }, rfl⟩
  · rintro ⟨M, hM⟩ v hv
    have hvM : φ v ∈ M := by change φ v ∈ M.restrictScalars F; rw [hM]; exact ⟨v, hv, rfl⟩
    have hXv : (X : SkewPoly F θ) • φ v ∈ C.map φ.toLinearMap := by
      rw [← hM]; exact M.smul_mem X hvM
    rw [← fieldSkewQuotEquiv_skewConstacyclicShift] at hXv
    obtain ⟨w, hw, hweq⟩ := hXv; exact φ.injective hweq ▸ hw

end SkewPolyModule

/-! ### 3. Generator skew polynomial, generator matrix, and divisor bijection -/

section GeneratorSkewPoly

/-- Expansion of a skew polynomial of degree at most `d` as a sum of monomials. -/
theorem sum_monomial_coeff_range {F : Type*} [Field F] (θ : F ≃+* F)
    {p : SkewPoly F θ} {d : ℕ} (hp : p = 0 ∨ p.natDegree ≤ d) :
    (∑ i ∈ Finset.range (d + 1), monomial i (p.coeff i)) = p := by
  ext m; rw [finsetSum_coeff]
  by_cases hm : m < d + 1
  · rw [Finset.sum_eq_single m
      (fun i _ him ↦ by rw [coeff_monomial]; split_ifs with h <;> [exact absurd h him; rfl])
      (fun hmem ↦ absurd (Finset.mem_range.mpr hm) hmem)]; simp
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [coeff_monomial]; have hi' := Finset.mem_range.mp hi
      split_ifs with h <;> [omega; rfl]]
    rcases hp with rfl | hdeg
    · simp
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Expansion of a skew polynomial of degree strictly less than `n` over `Fin n`. -/
theorem sum_monomial_coeff_fin {F : Type*} [Field F] (θ : F ≃+* F) (n : ℕ)
    {p : SkewPoly F θ} (hp : p = 0 ∨ p.natDegree < n) :
    (∑ i : Fin n, monomial (σ := ringEquivToIntAlgHom θ) (δ := 0) (i : ℕ) (p.coeff i.1)) = p := by
  rcases n with _ | m
  · rcases hp with rfl | hlt
    · simp
    · omega
  · rw [Fin.sum_univ_eq_sum_range (fun i ↦ monomial (i : ℕ) (p.coeff i))]
    exact sum_monomial_coeff_range θ (hp.imp_right fun h ↦ by omega)

private theorem smul_mem_map_of_isSkewConstacyclicCode {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)} (hC : IsSkewConstacyclicCode θ lam C)
    (q : SkewPoly F θ) {x : SkewQuot F θ n (lam : F)}
    (hx : x ∈ C.map (fieldSkewQuotEquiv F θ n (lam : F)).toLinearMap) :
    q • x ∈ C.map (fieldSkewQuotEquiv F θ n (lam : F)).toLinearMap := by
  obtain ⟨M, hM⟩ := (isSkewConstacyclicCode_iff_exists_submodule θ lam C).mp hC
  rw [← hM] at hx ⊢; exact M.smul_mem q hx

private theorem eq_mul_of_mem_map_minimal {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)} (hC : IsSkewConstacyclicCode θ lam C)
    {g f : SkewPoly F θ} (hg_ne : g ≠ 0)
    (hg_mem : (Submodule.Quotient.mk g : SkewQuot F θ n (lam : F)) ∈
      C.map (fieldSkewQuotEquiv F θ n (lam : F)).toLinearMap)
    (hg_min : ∀ p : SkewPoly F θ, p ≠ 0 →
      (Submodule.Quotient.mk p : SkewQuot F θ n (lam : F)) ∈
        C.map (fieldSkewQuotEquiv F θ n (lam : F)).toLinearMap → g.natDegree ≤ p.natDegree)
    (hf_mem : (Submodule.Quotient.mk f : SkewQuot F θ n (lam : F)) ∈
      C.map (fieldSkewQuotEquiv F θ n (lam : F)).toLinearMap) :
    ∃ q : SkewPoly F θ, f = q * g := by
  obtain ⟨⟨q, r⟩, hqr, _⟩ := skewPoly_existsUnique_div_mod θ f g hg_ne
  have hr_eq : r = f - q * g := eq_sub_of_add_eq' hqr.1.symm
  have hr_mem : (Submodule.Quotient.mk r : SkewQuot F θ n (lam : F)) ∈
      C.map (fieldSkewQuotEquiv F θ n (lam : F)).toLinearMap := by
    rw [hr_eq, Submodule.Quotient.mk_sub, ← smul_eq_mul, Submodule.Quotient.mk_smul]
    exact (C.map _).sub_mem hf_mem (smul_mem_map_of_isSkewConstacyclicCode hC q hg_mem)
  have hr0 : r = 0 := by
    by_contra hr_ne
    have hlt : r.natDegree < g.natDegree := hqr.2.resolve_left hr_ne
    have hle : g.natDegree ≤ r.natDegree := hg_min r hr_ne hr_mem; omega
  exact ⟨q, by rw [hqr.1, hr0, add_zero]⟩

private theorem natDegree_sum_fin_lt {F : Type*} [Field F] (θ : F ≃+* F) (n : ℕ) [NeZero n]
    (v : Fin n → F) :
    (∑ i : Fin n, monomial (σ := ringEquivToIntAlgHom θ) (δ := 0) (i : ℕ) (v i)).natDegree <
      n := by
  refine lt_of_le_of_lt (natDegree_le_iff.mpr fun j hj ↦ ?_) (Nat.sub_lt (NeZero.pos n) Nat.one_pos)
  rw [finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [coeff_monomial]; split_ifs with h <;> [omega; rfl]

private theorem exists_ne_zero_natDegree_lt_of_ne_bot {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (θ : F ≃+* F) (lam : F) {C : LinearCode F (Fin n)} (hC_ne : C ≠ ⊥) :
    ∃ f : SkewPoly F θ, f ≠ 0 ∧ f.natDegree < n ∧
      (Submodule.Quotient.mk f : SkewQuot F θ n lam) ∈
        C.map (fieldSkewQuotEquiv F θ n lam).toLinearMap := by
  obtain ⟨v, hvC, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
  let f : SkewPoly F θ := ∑ i : Fin n, monomial (i : ℕ) (v i)
  have hf_ne : f ≠ 0 := by
    intro h0; apply hv_ne; ext i
    have hc := congrArg (fun p : SkewPoly F θ ↦ coeff p (i : ℕ)) h0
    rw [finsetSum_coeff, coeff_zero, Finset.sum_eq_single i
      (fun j _ hji ↦ by
        rw [coeff_monomial]; split_ifs with h <;> [exact absurd (Fin.ext h) hji; rfl])
      (fun hmem ↦ absurd (Finset.mem_univ i) hmem)] at hc
    simpa using hc
  exact ⟨f, hf_ne, natDegree_sum_fin_lt θ n v,
    (fieldSkewQuotEquiv_apply F θ n lam v).symm ▸ ⟨v, hvC, rfl⟩⟩

/-- Every nonzero `θ`-`λ`-cyclic code `C` over `F` admits a unique monic skew polynomial `g` of
minimal degree whose coset lies in `Φ(C)`. -/
theorem existsUnique_monic_generator_skewPoly {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)} (hC_ne : C ≠ ⊥)
    (hC : IsSkewConstacyclicCode θ lam C) :
    ∃! g : SkewPoly F θ,
      g.Monic ∧
      (Submodule.Quotient.mk g : SkewQuot F θ n (lam : F)) ∈
        C.map (fieldSkewQuotEquiv F θ n (lam : F)).toLinearMap ∧
      ∀ f : SkewPoly F θ, f ≠ 0 →
        (Submodule.Quotient.mk f : SkewQuot F θ n (lam : F)) ∈
          C.map (fieldSkewQuotEquiv F θ n (lam : F)).toLinearMap →
        g.natDegree ≤ f.natDegree := by
  classical
  let φ := fieldSkewQuotEquiv F θ n (lam : F)
  let P : ℕ → Prop := fun d ↦ ∃ f : SkewPoly F θ, f ≠ 0 ∧
    (Submodule.Quotient.mk f : SkewQuot F θ n (lam : F)) ∈ C.map φ.toLinearMap ∧ f.natDegree = d
  obtain ⟨f₀, hf₀_ne, _, hf₀_mem⟩ := exists_ne_zero_natDegree_lt_of_ne_bot θ (lam : F) hC_ne
  have hP : ∃ d, P d := ⟨f₀.natDegree, f₀, hf₀_ne, hf₀_mem, rfl⟩
  let d := Nat.find hP
  obtain ⟨g₀, hg₀_ne, hg₀_mem, hg₀_deg⟩ := Nat.find_spec hP
  have hlc_ne : g₀.leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr hg₀_ne
  let g : SkewPoly F θ := OreExtension.C g₀.leadingCoeff⁻¹ * g₀
  have hC_ne : (OreExtension.C g₀.leadingCoeff⁻¹ : SkewPoly F θ) ≠ 0 :=
    fun h0 ↦ inv_ne_zero hlc_ne (by simpa using congrArg (fun x ↦ coeff x 0) h0)
  have hg_monic : g.Monic := by
    rw [monic_iff, leadingCoeff_mul (ringEquivToIntAlgHom θ).toRingHom.injective, leadingCoeff_C,
      natDegree_C, Function.iterate_zero_apply, inv_mul_cancel₀ hlc_ne]
  have hg_deg : g.natDegree = d := by
    rw [natDegree_mul (ringEquivToIntAlgHom θ).toRingHom.injective hC_ne hg₀_ne, natDegree_C,
      zero_add, hg₀_deg]
  have hg_mem : (Submodule.Quotient.mk g : SkewQuot F θ n (lam : F)) ∈ C.map φ.toLinearMap := by
    change Submodule.Quotient.mk (OreExtension.C g₀.leadingCoeff⁻¹ * g₀) ∈ C.map φ.toLinearMap
    rw [← smul_eq_C_mul, Submodule.Quotient.mk_smul]
    exact (C.map φ.toLinearMap).smul_mem g₀.leadingCoeff⁻¹ hg₀_mem
  have hg_min : ∀ f : SkewPoly F θ, f ≠ 0 →
      (Submodule.Quotient.mk f : SkewQuot F θ n (lam : F)) ∈ C.map φ.toLinearMap →
      g.natDegree ≤ f.natDegree := fun f hf_ne hf_mem ↦
    hg_deg ▸ Nat.find_min' hP ⟨f, hf_ne, hf_mem, rfl⟩
  refine ⟨g, ⟨hg_monic, hg_mem, hg_min⟩, fun g' ⟨hg'_monic, hg'_mem, hg'_min⟩ ↦ ?_⟩
  obtain ⟨q, hqg⟩ := eq_mul_of_mem_map_minimal hC hg_monic.ne_zero hg_mem hg_min hg'_mem
  have hq_ne : q ≠ 0 := fun h0 ↦ hg'_monic.ne_zero (by rw [hqg, h0, zero_mul])
  have hdeg_eq : g'.natDegree = g.natDegree :=
    le_antisymm (hg'_min g hg_monic.ne_zero hg_mem) (hg_min g' hg'_monic.ne_zero hg'_mem)
  have hq_deg : q.natDegree = 0 := by
    have hmul_deg := hg_monic.natDegree_mul hq_ne; rw [← hqg, hdeg_eq] at hmul_deg; omega
  have hqC : q = OreExtension.C (coeff q 0) := eq_C_coeff_zero_of_natDegree_eq_zero hq_deg
  have hlc_q : coeff q 0 = 1 := by
    have h := hg_monic.leadingCoeff_mul q
    rw [← hqg, monic_iff.mp hg'_monic, hqC, leadingCoeff_C] at h; exact h.symm
  rw [hqg, hqC, hlc_q, C_one, one_mul]

/-- Canonical monic generator skew polynomial of a code `C` (`g` when `C` is nonzero and
`θ`-`λ`-cyclic, and `X ^ n - C (lam : F)` otherwise). -/
noncomputable def genSkewPoly {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (θ : F ≃+* F) (lam : Fˣ) (C : LinearCode F (Fin n)) : SkewPoly F θ := by
  classical
  exact if h : C ≠ ⊥ ∧ IsSkewConstacyclicCode θ lam C then
    (existsUnique_monic_generator_skewPoly h.1 h.2).choose
  else (X : SkewPoly F θ) ^ n - OreExtension.C (lam : F)

/-- Unfolding `genSkewPoly` on a nonzero `θ`-`λ`-cyclic code. -/
theorem genSkewPoly_of_ne_bot {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)} (hC_ne : C ≠ ⊥)
    (hC : IsSkewConstacyclicCode θ lam C) :
    genSkewPoly θ lam C = (existsUnique_monic_generator_skewPoly hC_ne hC).choose := by
  classical
  rw [genSkewPoly]; split_ifs with h' <;> [rfl; exact absurd ⟨hC_ne, hC⟩ h']

private theorem genSkewPoly_of_eq_bot {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (θ : F ≃+* F) (lam : Fˣ) :
    genSkewPoly θ lam (⊥ : LinearCode F (Fin n)) =
      (X : SkewPoly F θ) ^ n - OreExtension.C (lam : F) := by
  classical
  rw [genSkewPoly]; split_ifs with h' <;> [exact absurd rfl h'.1; rfl]

private theorem monic_X_pow_sub_C_skew {F : Type*} [Field F] (θ : F ≃+* F) (n : ℕ) [NeZero n]
    (lam : F) : ((X : SkewPoly F θ) ^ n - C lam).Monic := by
  rw [monic_iff, leadingCoeff_def, natDegree_X_pow_sub_C_skew, coeff_sub, X_pow_eq_monomial,
    coeff_monomial, coeff_C]; simp [(NeZero.pos n).ne']

/-- The canonical generator skew polynomial `genSkewPoly θ lam C` is always monic. -/
theorem monic_genSkewPoly {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (θ : F ≃+* F) (lam : Fˣ) (C : LinearCode F (Fin n)) : (genSkewPoly θ lam C).Monic := by
  classical
  rw [genSkewPoly]; split_ifs with h
  · exact (existsUnique_monic_generator_skewPoly h.1 h.2).choose_spec.1.1
  · exact monic_X_pow_sub_C_skew θ n (lam : F)

/-- For a nonzero `θ`-`λ`-cyclic code `C`, `(genSkewPoly θ lam C).natDegree < n`. -/
theorem natDegree_genSkewPoly_lt_of_ne_bot {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)} (hC_ne : C ≠ ⊥)
    (hC : IsSkewConstacyclicCode θ lam C) : (genSkewPoly θ lam C).natDegree < n := by
  rw [genSkewPoly_of_ne_bot hC_ne hC]
  obtain ⟨f₀, hf₀_ne, hf₀_deg, hf₀_mem⟩ := exists_ne_zero_natDegree_lt_of_ne_bot θ (lam : F) hC_ne
  exact lt_of_le_of_lt
    ((existsUnique_monic_generator_skewPoly hC_ne hC).choose_spec.1.2.2 f₀ hf₀_ne hf₀_mem) hf₀_deg

/-- For every `θ`-`λ`-cyclic code `C`, `(genSkewPoly θ lam C).natDegree ≤ n`. -/
theorem natDegree_genSkewPoly_le {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)}
    (hC : IsSkewConstacyclicCode θ lam C) : (genSkewPoly θ lam C).natDegree ≤ n := by
  by_cases hC_ne : C = ⊥
  · subst hC_ne; rw [genSkewPoly_of_eq_bot, natDegree_X_pow_sub_C_skew]
  · exact (natDegree_genSkewPoly_lt_of_ne_bot hC_ne hC).le

/-- The generator skew polynomial of a `θ`-`λ`-cyclic code right-divides `X ^ n - C (lam : F)`. -/
theorem genSkewPoly_rightDvd {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)}
    (hC : IsSkewConstacyclicCode θ lam C) :
    OreExtension.RightDvd (genSkewPoly θ lam C)
      ((X : SkewPoly F θ) ^ n - OreExtension.C (lam : F)) := by
  by_cases hC_ne : C = ⊥
  · subst hC_ne; rw [genSkewPoly_of_eq_bot]; exact rightDvd_refl _
  · rw [genSkewPoly_of_ne_bot hC_ne hC]
    have hg_spec := (existsUnique_monic_generator_skewPoly hC_ne hC).choose_spec.1
    have hzero : (Submodule.Quotient.mk ((X : SkewPoly F θ) ^ n - OreExtension.C (lam : F)) :
        SkewQuot F θ n (lam : F)) ∈ C.map (fieldSkewQuotEquiv F θ n (lam : F)).toLinearMap := by
      rw [(Submodule.Quotient.mk_eq_zero _).mpr (Ideal.subset_span (Set.mem_singleton _))]
      exact (C.map _).zero_mem
    exact eq_mul_of_mem_map_minimal hC hg_spec.1.ne_zero hg_spec.2.1 hg_spec.2.2 hzero

/-- The image `Φ(C)` of a `θ`-`λ`-cyclic code `C` is the cyclic left `F[x; θ]`-submodule
generated by the coset of `genSkewPoly θ lam C`. -/
theorem skewCode_eq_span_genSkewPoly {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)}
    (hC : IsSkewConstacyclicCode θ lam C) :
    C.map (fieldSkewQuotEquiv F θ n (lam : F)).toLinearMap =
      (Submodule.span (SkewPoly F θ)
        {(Submodule.Quotient.mk (genSkewPoly θ lam C) : SkewQuot F θ n (lam : F))}).restrictScalars
        F := by
  let φ := fieldSkewQuotEquiv F θ n (lam : F)
  by_cases hC_ne : C = ⊥
  · subst hC_ne; rw [genSkewPoly_of_eq_bot]
    have hzero : (Submodule.Quotient.mk ((X : SkewPoly F θ) ^ n - OreExtension.C (lam : F)) :
        SkewQuot F θ n (lam : F)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.subset_span (Set.mem_singleton _))
    simp [hzero]
  · rw [genSkewPoly_of_ne_bot hC_ne hC]
    set g := (existsUnique_monic_generator_skewPoly hC_ne hC).choose
    have hg_spec := (existsUnique_monic_generator_skewPoly hC_ne hC).choose_spec.1
    obtain ⟨M, hM⟩ := (isSkewConstacyclicCode_iff_exists_submodule θ lam C).mp hC
    rw [← hM]
    refine le_antisymm ?_ ?_
    · intro x hx; rw [hM] at hx; rcases hx with ⟨v, hv, rfl⟩
      change φ v ∈
        Submodule.span (SkewPoly F θ) {(Submodule.Quotient.mk g : SkewQuot F θ n (lam : F))}
      obtain ⟨f, hf_mk⟩ := Submodule.Quotient.mk_surjective _ (φ v)
      have hmem_f : (Submodule.Quotient.mk f : SkewQuot F θ n (lam : F)) ∈
          C.map φ.toLinearMap := hf_mk ▸ ⟨v, hv, rfl⟩
      rw [← hf_mk]
      obtain ⟨q, hfqg⟩ :=
        eq_mul_of_mem_map_minimal hC hg_spec.1.ne_zero hg_spec.2.1 hg_spec.2.2 hmem_f
      rw [hfqg, ← smul_eq_mul, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem _ q (Submodule.subset_span (Set.mem_singleton _))
    · change Submodule.span (SkewPoly F θ)
        {(Submodule.Quotient.mk g : SkewQuot F θ n (lam : F))} ≤ M
      rw [Submodule.span_singleton_le_iff_mem]
      change (Submodule.Quotient.mk g : SkewQuot F θ n (lam : F)) ∈ M.restrictScalars F
      rw [hM]; exact hg_spec.2.1

/-- For a proper (`C ≠ ⊤`) `θ`-`λ`-cyclic code `C`, `0 < (genSkewPoly θ lam C).natDegree`. -/
theorem natDegree_genSkewPoly_pos_of_ne_top {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)} (hC_top : C ≠ ⊤)
    (hC : IsSkewConstacyclicCode θ lam C) : 0 < (genSkewPoly θ lam C).natDegree := by
  by_contra h0
  have hdeg0 : (genSkewPoly θ lam C).natDegree = 0 := by omega
  have hg1 : genSkewPoly θ lam C = 1 := by
    rw [eq_C_coeff_zero_of_natDegree_eq_zero hdeg0, ← hdeg0, ← leadingCoeff_def,
      monic_iff.mp (monic_genSkewPoly θ lam C), C_one]
  have htop : C = ⊤ := by
    apply Submodule.map_injective_of_injective (fieldSkewQuotEquiv F θ n (lam : F)).injective
    rw [skewCode_eq_span_genSkewPoly hC, hg1, Submodule.map_top, LinearEquiv.range]
    apply Submodule.ext; intro x
    simp only [Submodule.restrictScalars_mem, Submodule.mem_span_singleton, Submodule.mem_top,
      iff_true]
    obtain ⟨p, hp_mk⟩ := Submodule.Quotient.mk_surjective _ x; rw [← hp_mk]
    refine ⟨p, ?_⟩
    change p • (Submodule.Quotient.mk 1 : SkewQuot F θ n (lam : F)) = Submodule.Quotient.mk p
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  exact hC_top htop

/-- A word `v : Fin n → F` lies in a `θ`-`λ`-cyclic code `C` if and only if its polynomial
representative is right-divisible by `genSkewPoly θ lam C`. -/
theorem mem_skewCode_iff_rightDvd_genSkewPoly {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)} (hC : IsSkewConstacyclicCode θ lam C)
    (v : Fin n → F) :
    v ∈ C ↔
      OreExtension.RightDvd (genSkewPoly θ lam C)
        (∑ i : Fin n, monomial (σ := ringEquivToIntAlgHom θ) (δ := 0) (i : ℕ) (v i)) := by
  let φ := fieldSkewQuotEquiv F θ n (lam : F)
  let g := genSkewPoly θ lam C
  let f : SkewPoly F θ := ∑ i : Fin n, monomial (i : ℕ) (v i)
  have hmem_map : v ∈ C ↔ (Submodule.Quotient.mk f : SkewQuot F θ n (lam : F)) ∈
      C.map φ.toLinearMap := by
    rw [← fieldSkewQuotEquiv_apply F θ n (lam : F) v]
    exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨w, hw, hweq⟩ ↦ φ.injective hweq ▸ hw⟩
  rw [hmem_map, skewCode_eq_span_genSkewPoly hC, Submodule.restrictScalars_mem,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨q, hq⟩
    have hq' : (Submodule.Quotient.mk (q * g) : SkewQuot F θ n (lam : F)) =
        Submodule.Quotient.mk f := by rw [← smul_eq_mul, Submodule.Quotient.mk_smul]; exact hq
    rw [Submodule.Quotient.eq] at hq'
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hq'
    obtain ⟨h, hh⟩ := genSkewPoly_rightDvd hC
    refine ⟨q - s * h, ?_⟩
    have hsub : q * g - f = s * (h * g) := by rw [← hh]; exact hs.symm
    calc f = q * g - (q * g - f) := (sub_sub_cancel _ _).symm
      _ = q * g - s * (h * g) := by rw [hsub]
      _ = (q - s * h) * g := by rw [sub_mul, mul_assoc]
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    change q • (Submodule.Quotient.mk g : SkewQuot F θ n (lam : F)) = Submodule.Quotient.mk f
    dsimp only [g, f]; rw [← Submodule.Quotient.mk_smul, smul_eq_mul, hq]

/-- The `(n - deg g) × n` generator matrix associated to a skew polynomial `g` of degree at most
`n` over `F` with automorphism `θ`. -/
def skewGenMatrix {F : Type*} [Ring F] (n : ℕ) (θ : F ≃+* F) (g : SkewPoly F θ) :
    Matrix (Fin (n - g.natDegree)) (Fin n) F :=
  Matrix.of fun i j ↦
    if i.1 ≤ j.1 ∧ j.1 ≤ i.1 + g.natDegree then (θ^[i.1]) (g.coeff (j.1 - i.1)) else 0

/-- Evaluation of the entries of `skewGenMatrix`. -/
@[simp, grind =]
theorem skewGenMatrix_apply {F : Type*} [Ring F] (n : ℕ) (θ : F ≃+* F) (g : SkewPoly F θ)
    (i : Fin (n - g.natDegree)) (j : Fin n) :
    skewGenMatrix n θ g i j =
      if i.1 ≤ j.1 ∧ j.1 ≤ i.1 + g.natDegree then (θ^[i.1]) (g.coeff (j.1 - i.1)) else 0 := rfl

private theorem sum_monomial_skewGenMatrix_row {F : Type*} [Field F] {n : ℕ}
    (θ : F ≃+* F) {g : SkewPoly F θ} (hgn : g.natDegree ≤ n) (i : Fin (n - g.natDegree)) :
    (∑ j : Fin n, monomial (σ := ringEquivToIntAlgHom θ) (δ := 0) (j : ℕ)
      ((skewGenMatrix n θ g).row i j)) = (X : SkewPoly F θ) ^ i.1 * g := by
  have hi_add : i.1 + g.natDegree < n := by omega
  conv_rhs => arg 2; rw [← sum_monomial_coeff_range θ (Or.inr (le_refl g.natDegree))]
  rw [Finset.mul_sum]; ext m; rw [finsetSum_coeff, finsetSum_coeff]
  simp only [Matrix.row_apply, skewGenMatrix_apply, X_pow_eq_monomial, monomial_mul_monomial_zero]
  simp_rw [coeff_monomial]
  by_cases hm_lt : m < n
  · rw [Finset.sum_eq_single ⟨m, hm_lt⟩
      (fun j _ hjm ↦ by split_ifs <;> first | rfl | exact absurd (Fin.ext ‹_›) hjm)
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
    simp only [↓reduceIte]
    split_ifs with hcond
    · rw [Finset.sum_eq_single (m - i.1)
        (fun u _ hum ↦ by split_ifs <;> first | rfl | omega)
        (fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem)]
      simp only [↓reduceIte, one_mul, Nat.add_sub_of_le hcond.1]; rfl
    · exact (Finset.sum_eq_zero fun u hu ↦ by
        have hu' := Finset.mem_range.mp hu; split_ifs <;> first | rfl | omega).symm
  · rw [Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> first | rfl | omega]
    exact (Finset.sum_eq_zero fun u hu ↦ by
      have hu' := Finset.mem_range.mp hu; split_ifs <;> first | rfl | omega).symm

private theorem mk_sum_skewQuot {F : Type*} [Field F] (θ : F ≃+* F) (n : ℕ) (lam : F)
    {ι : Type*} (s : Finset ι) (f : ι → SkewPoly F θ) :
    (Submodule.Quotient.mk (∑ i ∈ s, f i) : SkewQuot F θ n lam) =
      ∑ i ∈ s, (Submodule.Quotient.mk (f i) : SkewQuot F θ n lam) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Submodule.Quotient.mk_add, ih]

private theorem isGeneratorMatrix_and_linearIndependent_skewGenMatrix {F : Type*} [Field F]
    {n : ℕ} [NeZero n] {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)}
    (hC : IsSkewConstacyclicCode θ lam C) :
    C.IsGeneratorMatrix (skewGenMatrix n θ (genSkewPoly θ lam C)) ∧
      LinearIndependent F (skewGenMatrix n θ (genSkewPoly θ lam C)).row := by
  let g := genSkewPoly θ lam C
  let φ := fieldSkewQuotEquiv F θ n (lam : F)
  have hg_monic : g.Monic := monic_genSkewPoly θ lam C
  have hgn : g.natDegree ≤ n := natDegree_genSkewPoly_le hC
  obtain ⟨h, hh⟩ := genSkewPoly_rightDvd hC
  have hh_ne : h ≠ 0 := fun h0 ↦ X_pow_sub_C_skew_ne_zero θ n (lam : F) (by rw [hh, h0, zero_mul])
  have hh_deg : h.natDegree = n - g.natDegree := by
    have hmul := hg_monic.natDegree_mul hh_ne; rw [← hh, natDegree_X_pow_sub_C_skew] at hmul; omega
  have hrow_mem : ∀ i : Fin (n - g.natDegree), (skewGenMatrix n θ g).row i ∈ C := by
    intro i
    have hmem_map : φ ((skewGenMatrix n θ g).row i) ∈ C.map φ.toLinearMap := by
      rw [fieldSkewQuotEquiv_apply, sum_monomial_skewGenMatrix_row θ hgn i,
        skewCode_eq_span_genSkewPoly hC, Submodule.restrictScalars_mem,
        ← smul_eq_mul, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem _ ((X : SkewPoly F θ) ^ i.1)
        (Submodule.subset_span (Set.mem_singleton _))
    obtain ⟨w, hw, hweq⟩ := hmem_map; exact φ.injective hweq ▸ hw
  have hgen : C.IsGeneratorMatrix (skewGenMatrix n θ g) := by
    rw [LinearCode.isGeneratorMatrix_def]
    refine le_antisymm (Matrix.generatedBy_le_iff.mpr hrow_mem) fun v hv ↦ ?_
    have hv_map : φ v ∈ C.map φ.toLinearMap := ⟨v, hv, rfl⟩
    rw [skewCode_eq_span_genSkewPoly hC, Submodule.restrictScalars_mem,
      Submodule.mem_span_singleton] at hv_map
    obtain ⟨q, hq⟩ := hv_map
    obtain ⟨⟨s, r⟩, hqr, _⟩ := skewPoly_existsUnique_div_mod θ q h hh_ne
    have hr_lt : r = 0 ∨ r.natDegree < n - g.natDegree := hh_deg ▸ hqr.2
    have hr_sum : r = ∑ i : Fin (n - g.natDegree),
        OreExtension.C (r.coeff i.1) * (X : SkewPoly F θ) ^ i.1 := by
      simp_rw [C_mul_X_pow_eq_monomial]
      exact (sum_monomial_coeff_fin θ (n - g.natDegree) hr_lt).symm
    have hrg_sum :
        r * g = ∑ i : Fin (n - g.natDegree), r.coeff i.1 • ((X : SkewPoly F θ) ^ i.1 * g) := by
      conv_lhs => rw [hr_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_assoc, ← smul_eq_C_mul]
    have hq_eq : (Submodule.Quotient.mk (q * g) : SkewQuot F θ n (lam : F)) =
        Submodule.Quotient.mk (r * g) := by
      rw [hqr.1, add_mul, mul_assoc, ← hh, Submodule.Quotient.mk_add, ← smul_eq_mul,
        Submodule.Quotient.mk_smul,
        (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.subset_span (Set.mem_singleton _)),
        smul_zero, zero_add]
    have hv_eq : v = (fun i : Fin (n - g.natDegree) ↦ r.coeff i.1) ᵥ* skewGenMatrix n θ g := by
      apply φ.injective
      have hq' : (Submodule.Quotient.mk (q * g) : SkewQuot F θ n (lam : F)) = φ v := by
        rw [← smul_eq_mul, Submodule.Quotient.mk_smul]; exact hq
      have hrow_phi : ∀ i : Fin (n - g.natDegree),
          φ ((skewGenMatrix n θ g).row i) =
            Submodule.Quotient.mk ((X : SkewPoly F θ) ^ i.1 * g) := fun i ↦ by
        rw [fieldSkewQuotEquiv_apply, sum_monomial_skewGenMatrix_row θ hgn]
      have hmk_sum :
          (Submodule.Quotient.mk (∑ i : Fin (n - g.natDegree),
            r.coeff i.1 • ((X : SkewPoly F θ) ^ i.1 * g)) : SkewQuot F θ n (lam : F)) =
            ∑ i : Fin (n - g.natDegree), r.coeff i.1 • φ (skewGenMatrix n θ g i) := by
        rw [mk_sum_skewQuot]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Submodule.Quotient.mk_smul, ← hrow_phi i]; rfl
      rw [← hq', hq_eq, hrg_sum, hmk_sum, Matrix.vecMul_eq_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (φ.map_smul (r.coeff i.1) _).symm
    exact Matrix.mem_generatedBy_iff.mpr ⟨fun i ↦ r.coeff i.1, hv_eq.symm⟩
  refine ⟨hgen, Fintype.linearIndependent_iff.mpr fun a ha i ↦ ?_⟩
  let r : SkewPoly F θ :=
    ∑ j : Fin (n - g.natDegree), OreExtension.C (a j) * (X : SkewPoly F θ) ^ j.1
  have hr_coe : r = ∑ j : Fin (n - g.natDegree), monomial j.1 (a j) := by
    simp_rw [r, C_mul_X_pow_eq_monomial]
  have hr_deg : r = 0 ∨ r.natDegree < n - g.natDegree := by
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    · right; refine lt_of_le_of_lt (natDegree_le_iff.mpr fun m hm ↦ ?_)
        (Nat.sub_lt (Fin.pos i) Nat.one_pos)
      rw [hr_coe, finsetSum_coeff]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [coeff_monomial]; split_ifs with h <;> [omega; rfl]
  have hrg_zero : (Submodule.Quotient.mk (r * g) : SkewQuot F θ n (lam : F)) = 0 := by
    have hrg_sum : r * g = ∑ j : Fin (n - g.natDegree), a j • ((X : SkewPoly F θ) ^ j.1 * g) := by
      conv_lhs => rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mul_assoc, ← smul_eq_C_mul]
    have hvec : (∑ j : Fin (n - g.natDegree), a j • (skewGenMatrix n θ g).row j) = 0 := ha
    have hrow_phi : ∀ j : Fin (n - g.natDegree),
        φ ((skewGenMatrix n θ g).row j) =
          Submodule.Quotient.mk ((X : SkewPoly F θ) ^ j.1 * g) := fun j ↦ by
      rw [fieldSkewQuotEquiv_apply, sum_monomial_skewGenMatrix_row θ hgn]
    have hφ0 : φ (∑ j : Fin (n - g.natDegree), a j • (skewGenMatrix n θ g).row j) = 0 := by
      rw [hvec, map_zero]
    rw [map_sum] at hφ0
    have hφ1 : (∑ j : Fin (n - g.natDegree), φ (a j • (skewGenMatrix n θ g).row j)) =
        Submodule.Quotient.mk (∑ j : Fin (n - g.natDegree),
          a j • ((X : SkewPoly F θ) ^ j.1 * g)) := by
      rw [mk_sum_skewQuot]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [φ.map_smul, hrow_phi, ← Submodule.Quotient.mk_smul]
    rw [hφ1, ← hrg_sum] at hφ0
    exact hφ0
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero _).mp hrg_zero)
  have hrs : r = s * h :=
    mul_right_cancel₀ hg_monic.ne_zero (by rw [mul_assoc, ← hh]; exact hs.symm)
  have hr0 : r = 0 := by
    by_contra hr_ne
    have hs_ne : s ≠ 0 := fun h0 ↦ hr_ne (by rw [hrs, h0, zero_mul])
    have hmul_deg := natDegree_mul (ringEquivToIntAlgHom θ).toRingHom.injective hs_ne hh_ne
    rw [← hrs, hh_deg] at hmul_deg; have hlt := hr_deg.resolve_left hr_ne; omega
  have hci := congrArg (fun p : SkewPoly F θ ↦ coeff p (i : ℕ)) hr0
  rw [hr_coe, finsetSum_coeff, coeff_zero, Finset.sum_eq_single i
    (fun j _ hji ↦ by
      rw [coeff_monomial]; split_ifs with h <;> [exact absurd (Fin.ext h) hji; rfl])
    (fun hmem ↦ absurd (Finset.mem_univ i) hmem)] at hci
  simpa using hci

/-- For every `θ`-`λ`-cyclic code `C`, `skewGenMatrix n θ (genSkewPoly θ lam C)` is a generator
matrix of `C`. -/
theorem isGeneratorMatrix_skewGenMatrix {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)} (hC : IsSkewConstacyclicCode θ lam C) :
    C.IsGeneratorMatrix (skewGenMatrix n θ (genSkewPoly θ lam C)) :=
  (isGeneratorMatrix_and_linearIndependent_skewGenMatrix hC).1

/-- The rows of `skewGenMatrix n θ (genSkewPoly θ lam C)` are linearly independent over `F`. -/
theorem linearIndependent_row_skewGenMatrix {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)} (hC : IsSkewConstacyclicCode θ lam C) :
    LinearIndependent F (skewGenMatrix n θ (genSkewPoly θ lam C)).row :=
  (isGeneratorMatrix_and_linearIndependent_skewGenMatrix hC).2

/-- The dimension of a `θ`-`λ`-cyclic code `C` of length `n` equals
`n - (genSkewPoly θ lam C).natDegree`. -/
theorem finrank_of_isSkewConstacyclicCode {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)} (hC : IsSkewConstacyclicCode θ lam C) :
    Module.finrank F C = n - (genSkewPoly θ lam C).natDegree := by
  have h := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (isGeneratorMatrix_skewGenMatrix hC) (linearIndependent_row_skewGenMatrix hC)
  simpa using h.symm

/-- The cardinality of a `θ`-`λ`-cyclic code `C` of length `n` equals
`Nat.card F ^ (n - (genSkewPoly θ lam C).natDegree)`. -/
theorem card_of_isSkewConstacyclicCode {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)} (hC : IsSkewConstacyclicCode θ lam C) :
    Nat.card C = Nat.card F ^ (n - (genSkewPoly θ lam C).natDegree) := by
  rw [Module.natCard_eq_pow_finrank (K := F), finrank_of_isSkewConstacyclicCode hC]

/-- The `θ`-`λ`-cyclic code generated by a skew polynomial `g : SkewPoly F θ`. -/
noncomputable def skewCodeOfGenPoly {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (θ : F ≃+* F) (lam : Fˣ) (g : SkewPoly F θ) : LinearCode F (Fin n) :=
  ((Submodule.span (SkewPoly F θ)
    {(Submodule.Quotient.mk g : SkewQuot F θ n (lam : F))}).restrictScalars F).comap
    (fieldSkewQuotEquiv F θ n (lam : F)).toLinearMap

/-- Unfolding `skewCodeOfGenPoly`. -/
theorem skewCodeOfGenPoly_def {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (θ : F ≃+* F) (lam : Fˣ) (g : SkewPoly F θ) :
    skewCodeOfGenPoly θ lam g =
      ((Submodule.span (SkewPoly F θ)
        {(Submodule.Quotient.mk g : SkewQuot F θ n (lam : F))}).restrictScalars F).comap
        (fieldSkewQuotEquiv F θ n (lam : F)).toLinearMap := rfl

private theorem map_skewCodeOfGenPoly {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (θ : F ≃+* F) (lam : Fˣ) (g : SkewPoly F θ) :
    (skewCodeOfGenPoly (n := n) θ lam g).map (fieldSkewQuotEquiv F θ n (lam : F)).toLinearMap =
      (Submodule.span (SkewPoly F θ)
        {(Submodule.Quotient.mk g : SkewQuot F θ n (lam : F))}).restrictScalars F := by
  rw [skewCodeOfGenPoly_def, Submodule.map_comap_eq_of_surjective
    (fieldSkewQuotEquiv F θ n (lam : F)).surjective]

private theorem skewCodeOfGenPoly_ne_bot {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (θ : F ≃+* F) (lam : Fˣ) {g : SkewPoly F θ} (hg_monic : g.Monic) (hgn : g.natDegree < n) :
    skewCodeOfGenPoly (n := n) θ lam g ≠ ⊥ := by
  intro hbot
  have hmem : (Submodule.Quotient.mk g : SkewQuot F θ n (lam : F)) ∈
      (skewCodeOfGenPoly (n := n) θ lam g).map
        (fieldSkewQuotEquiv F θ n (lam : F)).toLinearMap := by
    rw [map_skewCodeOfGenPoly]; exact Submodule.subset_span (Set.mem_singleton _)
  rw [hbot, Submodule.map_bot, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero,
    ← rightDvd_iff_mem_span] at hmem
  have hle := RightDvd.natDegree_le hmem hg_monic.ne_zero
  rw [natDegree_X_pow_sub_C_skew] at hle; omega

/-- Bijection between nonzero `θ`-`λ`-cyclic codes of length `n` over `F` and monic right
divisors of `X ^ n - C (lam : F)` of degree strictly less than `n`. -/
@[no_expose]
noncomputable def skewConstacyclicCodeEquivMonicRightDvd {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (θ : F ≃+* F) (lam : Fˣ) :
    {C : LinearCode F (Fin n) // C ≠ ⊥ ∧ IsSkewConstacyclicCode θ lam C} ≃
      {g : SkewPoly F θ //
        g.Monic ∧ g.natDegree < n ∧
          OreExtension.RightDvd g ((X : SkewPoly F θ) ^ n - OreExtension.C (lam : F))} where
  toFun C := ⟨genSkewPoly θ lam C.1, monic_genSkewPoly θ lam C.1,
    natDegree_genSkewPoly_lt_of_ne_bot C.2.1 C.2.2, genSkewPoly_rightDvd C.2.2⟩
  invFun g := ⟨skewCodeOfGenPoly θ lam g.1, skewCodeOfGenPoly_ne_bot θ lam g.2.1 g.2.2.1,
    (isSkewConstacyclicCode_iff_exists_submodule θ lam _).mpr
      ⟨_, (map_skewCodeOfGenPoly θ lam g.1).symm⟩⟩
  left_inv C := Subtype.ext (by
    apply Submodule.map_injective_of_injective (fieldSkewQuotEquiv F θ n (lam : F)).injective
    rw [map_skewCodeOfGenPoly, ← skewCode_eq_span_genSkewPoly C.2.2])
  right_inv g := Subtype.ext (by
    dsimp only
    have hC : IsSkewConstacyclicCode θ lam (skewCodeOfGenPoly (n := n) θ lam g.1) :=
      (isSkewConstacyclicCode_iff_exists_submodule θ lam _).mpr
        ⟨_, (map_skewCodeOfGenPoly θ lam g.1).symm⟩
    have hne := skewCodeOfGenPoly_ne_bot θ lam g.2.1 g.2.2.1
    rw [genSkewPoly_of_ne_bot hne hC]
    refine (existsUnique_monic_generator_skewPoly hne hC).unique
      (existsUnique_monic_generator_skewPoly hne hC).choose_spec.1 ⟨g.2.1, ?_, ?_⟩
    · rw [map_skewCodeOfGenPoly]; exact Submodule.subset_span (Set.mem_singleton _)
    · intro f hf_ne hf_mem
      rw [map_skewCodeOfGenPoly, Submodule.restrictScalars_mem,
        Submodule.mem_span_singleton] at hf_mem
      obtain ⟨q, hq⟩ := hf_mem
      have hq' : (Submodule.Quotient.mk (q * g.1) : SkewQuot F θ n (lam : F)) =
          Submodule.Quotient.mk f := by rw [← smul_eq_mul, Submodule.Quotient.mk_smul]; exact hq
      rw [Submodule.Quotient.eq] at hq'
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hq'
      obtain ⟨h, hh⟩ := g.2.2.2
      have hfg : f = (q - s * h) * g.1 := by
        have hsub : q * g.1 - f = s * (h * g.1) := by rw [← hh]; exact hs.symm
        calc f = q * g.1 - (q * g.1 - f) := (sub_sub_cancel _ _).symm
          _ = q * g.1 - s * (h * g.1) := by rw [hsub]
          _ = (q - s * h) * g.1 := by rw [sub_mul, mul_assoc]
      exact RightDvd.natDegree_le ⟨q - s * h, hfg⟩ hf_ne)

/-- Forward evaluation of `skewConstacyclicCodeEquivMonicRightDvd`. -/
@[simp]
theorem skewConstacyclicCodeEquivMonicRightDvd_apply {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (θ : F ≃+* F) (lam : Fˣ)
    (C : {C : LinearCode F (Fin n) // C ≠ ⊥ ∧ IsSkewConstacyclicCode θ lam C}) :
    (skewConstacyclicCodeEquivMonicRightDvd θ lam C : SkewPoly F θ) = genSkewPoly θ lam C.1 := by
  rw [skewConstacyclicCodeEquivMonicRightDvd]; rfl

/-- Inverse evaluation of `skewConstacyclicCodeEquivMonicRightDvd`. -/
@[simp]
theorem skewConstacyclicCodeEquivMonicRightDvd_symm_apply {F : Type*} [Field F] {n : ℕ}
    [NeZero n] (θ : F ≃+* F) (lam : Fˣ)
    (g : {g : SkewPoly F θ //
      g.Monic ∧ g.natDegree < n ∧
        OreExtension.RightDvd g ((X : SkewPoly F θ) ^ n - OreExtension.C (lam : F))}) :
    ((skewConstacyclicCodeEquivMonicRightDvd θ lam).symm g : LinearCode F (Fin n)) =
      skewCodeOfGenPoly θ lam g.1 := by
  rw [skewConstacyclicCodeEquivMonicRightDvd]; rfl

private theorem ne_top_iff_natDegree_genSkewPoly_pos {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)} (hC_ne : C ≠ ⊥)
    (hC : IsSkewConstacyclicCode θ lam C) :
    C ≠ ⊤ ↔ 0 < (genSkewPoly θ lam C).natDegree := by
  refine ⟨fun htop ↦ natDegree_genSkewPoly_pos_of_ne_top htop hC, fun hpos htop ↦ ?_⟩
  subst htop
  have h1_mem : (Submodule.Quotient.mk (1 : SkewPoly F θ) : SkewQuot F θ n (lam : F)) ∈
      (⊤ : LinearCode F (Fin n)).map (fieldSkewQuotEquiv F θ n (lam : F)).toLinearMap := by
    rw [Submodule.map_top, LinearEquiv.range]; exact Submodule.mem_top
  rw [genSkewPoly_of_ne_bot hC_ne hC] at hpos
  have hle :=
    (existsUnique_monic_generator_skewPoly hC_ne hC).choose_spec.1.2.2 1 one_ne_zero h1_mem
  rw [natDegree_one] at hle; omega

/-- Bijection between nontrivial (`C ≠ ⊥ ∧ C ≠ ⊤`) `θ`-`λ`-cyclic codes of length `n` over `F` and
nontrivial (`0 < deg g < n`) monic right divisors of `X ^ n - C (lam : F)`. -/
@[no_expose]
noncomputable def nontrivialSkewConstacyclicCodeEquiv {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (θ : F ≃+* F) (lam : Fˣ) :
    {C : LinearCode F (Fin n) // C ≠ ⊥ ∧ C ≠ ⊤ ∧ IsSkewConstacyclicCode θ lam C} ≃
      {g : SkewPoly F θ //
        g.Monic ∧ 0 < g.natDegree ∧ g.natDegree < n ∧
          OreExtension.RightDvd g ((X : SkewPoly F θ) ^ n - OreExtension.C (lam : F))} where
  toFun C :=
    ⟨genSkewPoly θ lam C.1, monic_genSkewPoly θ lam C.1,
      natDegree_genSkewPoly_pos_of_ne_top C.2.2.1 C.2.2.2,
      natDegree_genSkewPoly_lt_of_ne_bot C.2.1 C.2.2.2, genSkewPoly_rightDvd C.2.2.2⟩
  invFun g :=
    let C' := (skewConstacyclicCodeEquivMonicRightDvd θ lam).symm
      ⟨g.1, g.2.1, g.2.2.2.1, g.2.2.2.2⟩
    have hgen : genSkewPoly θ lam C'.1 = g.1 := by
      rw [← skewConstacyclicCodeEquivMonicRightDvd_apply]
      exact congrArg Subtype.val
        ((skewConstacyclicCodeEquivMonicRightDvd θ lam).apply_symm_apply
          ⟨g.1, g.2.1, g.2.2.2.1, g.2.2.2.2⟩)
    ⟨C'.1, C'.2.1, (ne_top_iff_natDegree_genSkewPoly_pos C'.2.1 C'.2.2).mpr (hgen ▸ g.2.2.1),
      C'.2.2⟩
  left_inv C := Subtype.ext (by
    change ((skewConstacyclicCodeEquivMonicRightDvd θ lam).symm
      ((skewConstacyclicCodeEquivMonicRightDvd θ lam) ⟨C.1, C.2.1, C.2.2.2⟩) :
        LinearCode F (Fin n)) = C.1
    exact congrArg Subtype.val
      ((skewConstacyclicCodeEquivMonicRightDvd θ lam).symm_apply_apply
        ⟨C.1, C.2.1, C.2.2.2⟩))
  right_inv g := Subtype.ext (by
    dsimp only
    rw [← skewConstacyclicCodeEquivMonicRightDvd_apply]
    exact congrArg Subtype.val
      ((skewConstacyclicCodeEquivMonicRightDvd θ lam).apply_symm_apply
        ⟨g.1, g.2.1, g.2.2.2.1, g.2.2.2.2⟩))

/-- Primitive element data in `GaloisField 2 2` (`α ^ 2 = 1 + α`, `α ^ 3 = 1`, and exhaustion). -/
theorem gf4_primitive_data :
    ∃ α : GaloisField 2 2,
      α ^ 2 + α + 1 = 0 ∧ α ^ 2 = 1 + α ∧ α ^ 3 = 1 ∧ (α ^ 2) ^ 3 = 1 ∧
        α ≠ 0 ∧ α ≠ 1 ∧ α ^ 2 ≠ 1 ∧
        (∀ x : GaloisField 2 2, x = 0 ∨ x = 1 ∨ x = α ∨ x = α ^ 2) := by
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨α, hα0⟩ := exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard
  have hα : α ^ 2 = 1 + α := by
    calc α ^ 2 = α ^ 2 + (α + α) + (1 + 1) := by
          rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]
      _ = (α ^ 2 + α + 1) + (1 + α) := by ring
      _ = 1 + α := by rw [hα0, zero_add]
  have hα3 : α ^ 3 = 1 := pow_three_eq_one_of_sq_add_self_add_one_eq_zero hα0
  have hα6 : (α ^ 2) ^ 3 = 1 := by calc
    (α ^ 2) ^ 3 = (α ^ 3) ^ 2 := by ring
    _ = 1 := by rw [hα3, one_pow]
  have hα_ne0 : α ≠ 0 := by rintro rfl; simp at hα0
  have hα_ne1 : α ≠ 1 := by
    rintro rfl; rw [one_pow, CharTwo.add_self_eq_zero, zero_add] at hα0; exact one_ne_zero hα0
  have hα2_ne1 : α ^ 2 ≠ 1 := by
    intro h1; rw [h1] at hα0
    have hsum : (1 : GaloisField 2 2) + α + 1 = α := by
      calc (1 : GaloisField 2 2) + α + 1 = α + (1 + 1) := by ring
        _ = α := by rw [CharTwo.add_self_eq_zero, add_zero]
    rw [hsum] at hα0; exact hα_ne0 hα0
  have hmem : ∀ x : GaloisField 2 2, x = 0 ∨ x = 1 ∨ x = α ∨ x = α ^ 2 := by
    intro x; obtain ⟨i, rfl⟩ := (finFourEquiv hcard hα0).surjective x
    fin_cases i <;> simp [finFourEquiv_apply]
  exact ⟨α, hα0, hα, hα3, hα6, hα_ne0, hα_ne1, hα2_ne1, hmem⟩

/-- Over `F_4 = GaloisField 2 2` with the nontrivial Frobenius automorphism `θ : x ↦ x ^ 2` and
primitive element `α` (`α ^ 2 = 1 + α`), `X ^ 3 - α` is irreducible in `F_4[X]` yet factors in
both orders in `F_4[X; θ]` as `(X + α)(X ^ 2 + α ^ 2 X + 1) = (X ^ 2 + α X + 1)(X + α)`,
whereas `X ^ 3 - 1 = (X ^ 2 + X + 1)(X - 1) = (X - 1)(X ^ 2 + X + 1)` has `X - 1` as its sole
linear right divisor and admits no decomposition into three linear factors. -/
theorem gf4_skew_factorization_example :
    let F := GaloisField 2 2
    let θ : F ≃+* F := frobeniusEquiv F 2
    ∃ α : F, α ^ 2 = 1 + α ∧
      Irreducible (Polynomial.X ^ 3 - Polynomial.C α) ∧
      ((X : SkewPoly F θ) + OreExtension.C α) *
        (X ^ 2 + OreExtension.C (α ^ 2) * X + 1) = X ^ 3 - OreExtension.C α ∧
      ((X : SkewPoly F θ) ^ 2 + OreExtension.C α * X + 1) *
        (X + OreExtension.C α) = X ^ 3 - OreExtension.C α ∧
      ((X : SkewPoly F θ) ^ 2 + X + 1) * (X - 1) = X ^ 3 - 1 ∧
      ((X : SkewPoly F θ) - 1) * (X ^ 2 + X + 1) = X ^ 3 - 1 ∧
      (∀ a : F, OreExtension.RightDvd ((X : SkewPoly F θ) - OreExtension.C a) (X ^ 3 - 1) ↔
        a = 1) ∧
      (¬ ∃ a : F,
        OreExtension.RightDvd ((X : SkewPoly F θ) - OreExtension.C a) (X ^ 2 + X + 1)) ∧
      (¬ ∃ a b c : F,
        (X : SkewPoly F θ) ^ 3 - 1 =
          (X - OreExtension.C a) * (X - OreExtension.C b) * (X - OreExtension.C c)) := by
  classical
  dsimp only
  have hneg : ∀ x : GaloisField 2 2, -x = x := CharTwo.neg_eq
  obtain ⟨α, _, hα, hα3, hα6, hα_ne0, hα_ne1, hα2_ne1, hmem⟩ := gf4_primitive_data
  have hirr : Irreducible (Polynomial.X ^ 3 - Polynomial.C α) := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by rw [Polynomial.natDegree_X_pow_sub_C]; decide) fun r hr ↦ ?_
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr
    rcases hmem r with rfl | rfl | hr_eq | hr_eq
    · simp at hr; exact hα_ne0 hr.symm
    · exact hα_ne1 (by simpa using hr.symm)
    · exact hα_ne1 (hr_eq ▸ hr.symm |>.trans hα3)
    · exact hα_ne1 (hr_eq ▸ hr.symm |>.trans hα6)
  let θ : GaloisField 2 2 ≃+* GaloisField 2 2 := frobeniusEquiv (GaloisField 2 2) 2
  have hθ_apply : ∀ x : GaloisField 2 2, θ x = x ^ 2 := fun x ↦ rfl
  have hX_mul_C_simp : ∀ a : GaloisField 2 2,
      (X : SkewPoly (GaloisField 2 2) θ) * OreExtension.C a = OreExtension.C (a ^ 2) * X :=
    fun a ↦ by rw [X_mul_C_zero, ringEquivToIntAlgHom_apply, hθ_apply]
  have hX2_mul_C_simp : ∀ a : GaloisField 2 2,
      (X : SkewPoly (GaloisField 2 2) θ) ^ 2 * OreExtension.C a =
        OreExtension.C (a ^ 4) * X ^ 2 := fun a ↦ by
    rw [pow_two, mul_assoc, hX_mul_C_simp, ← mul_assoc, hX_mul_C_simp, mul_assoc, ← pow_two]
    ring_nf
  have hX_add_X : (X : SkewPoly (GaloisField 2 2) θ) + X = 0 := by
    calc (X : SkewPoly (GaloisField 2 2) θ) + X = OreExtension.C (1 + 1 : GaloisField 2 2) * X := by
          rw [map_add, C_one, add_mul, one_mul]
      _ = 0 := by rw [CharTwo.add_self_eq_zero, map_zero, zero_mul]
  have h4 : (α ^ 2) ^ 2 = α := by calc
    (α ^ 2) ^ 2 = α * α ^ 3 := by ring
    _ = α := by rw [hα3, mul_one]
  have hα4 : α ^ 4 = α := by calc
    α ^ 4 = α * α ^ 3 := by ring
    _ = α := by rw [hα3, mul_one]
  have h13 : α * α ^ 2 = 1 := by calc
    α * α ^ 2 = α ^ 3 := by ring
    _ = 1 := hα3
  have hfac1 : ((X : SkewPoly (GaloisField 2 2) θ) + OreExtension.C α) *
      (X ^ 2 + OreExtension.C (α ^ 2) * X + 1) = X ^ 3 - OreExtension.C α := by
    calc ((X : SkewPoly (GaloisField 2 2) θ) + OreExtension.C α) *
          (X ^ 2 + OreExtension.C (α ^ 2) * X + 1)
        = (X * X ^ 2 + (X * OreExtension.C (α ^ 2)) * X + X) +
            (OreExtension.C α * X ^ 2 + (OreExtension.C α * OreExtension.C (α ^ 2)) * X +
              OreExtension.C α) := by simp only [add_mul, mul_add, mul_one, mul_assoc]; abel
      _ = X ^ 3 + (OreExtension.C α * X ^ 2 + OreExtension.C α * X ^ 2) + (X + X) +
            OreExtension.C α := by
          rw [← pow_succ', hX_mul_C_simp, h4, mul_assoc (OreExtension.C α) X X, ← pow_two,
            ← C_mul, h13, C_one, one_mul]; abel
      _ = X ^ 3 - OreExtension.C α := by
          rw [← add_mul, ← map_add, CharTwo.add_self_eq_zero, map_zero, zero_mul, add_zero,
            hX_add_X, add_zero, sub_eq_add_neg, ← map_neg, hneg]
  have hfac2 : ((X : SkewPoly (GaloisField 2 2) θ) ^ 2 + OreExtension.C α * X + 1) *
      (X + OreExtension.C α) = X ^ 3 - OreExtension.C α := by
    calc ((X : SkewPoly (GaloisField 2 2) θ) ^ 2 + OreExtension.C α * X + 1) *
          (X + OreExtension.C α)
        = X ^ 2 * X + X ^ 2 * OreExtension.C α + OreExtension.C α * X ^ 2 +
            OreExtension.C α * (X * OreExtension.C α) + X + OreExtension.C α := by
          simp only [add_mul, mul_add, one_mul, mul_assoc, pow_two]; abel
      _ = X ^ 3 + (OreExtension.C α * X ^ 2 + OreExtension.C α * X ^ 2) + (X + X) +
            OreExtension.C α := by
          rw [← pow_succ, hX2_mul_C_simp, hα4, hX_mul_C_simp, ← mul_assoc, ← C_mul, h13, C_one,
            one_mul]; abel
      _ = X ^ 3 - OreExtension.C α := by
          rw [← add_mul, ← map_add, CharTwo.add_self_eq_zero, map_zero, zero_mul, add_zero,
            hX_add_X, add_zero, sub_eq_add_neg, ← map_neg, hneg]
  have hfac3 : ((X : SkewPoly (GaloisField 2 2) θ) ^ 2 + X + 1) * (X - 1) = X ^ 3 - 1 := by
    calc ((X : SkewPoly (GaloisField 2 2) θ) ^ 2 + X + 1) * (X - 1)
        = X ^ 2 * X - X ^ 2 + X * X - X + X - 1 := by
          simp only [add_mul, mul_sub, one_mul, mul_one]; abel
      _ = X ^ 3 - 1 := by rw [← pow_succ, ← pow_two]; abel
  have hfac4 : ((X : SkewPoly (GaloisField 2 2) θ) - 1) * (X ^ 2 + X + 1) = X ^ 3 - 1 := by
    calc ((X : SkewPoly (GaloisField 2 2) θ) - 1) * (X ^ 2 + X + 1)
        = X * X ^ 2 + X * X + X - X ^ 2 - X - 1 := by
          simp only [sub_mul, mul_add, one_mul, mul_one]; abel
      _ = X ^ 3 - 1 := by rw [← pow_succ', ← pow_two]; abel
  have hdvd_lin : ∀ a : GaloisField 2 2,
      OreExtension.RightDvd ((X : SkewPoly (GaloisField 2 2) θ) - OreExtension.C a) (X ^ 3 - 1) ↔
        a = 1 := by
    intro a
    rw [rightDvd_X_sub_C_iff, map_sub, ← C_one, skewEval_X_pow, skewEval_C, sub_eq_zero,
      normPower_succ, normPower_succ, normPower_succ, normPower_zero]
    simp only [SigmaDerivation.coe_zero, Pi.zero_apply, add_zero, ringEquivToIntAlgHom_apply,
      hθ_apply]
    have hpow7 : ((1 ^ 2 * a) ^ 2 * a) ^ 2 * a = a ^ 7 := by ring
    rw [hpow7]
    rcases hmem a with rfl | rfl | ha_eq | ha_eq
    · simp
    · simp
    · have h7 : α ^ 7 = α := by calc
        α ^ 7 = α * (α ^ 3) ^ 2 := by ring
        _ = α := by rw [hα3, one_pow, mul_one]
      rw [ha_eq, h7]
    · have h7 : (α ^ 2) ^ 7 = α ^ 2 := by calc
        (α ^ 2) ^ 7 = α ^ 2 * ((α ^ 2) ^ 3) ^ 2 := by ring
        _ = α ^ 2 := by rw [hα6, one_pow, mul_one]
      rw [ha_eq, h7]
  have hno_quad : ¬ ∃ a : GaloisField 2 2,
      OreExtension.RightDvd ((X : SkewPoly (GaloisField 2 2) θ) - OreExtension.C a)
        (X ^ 2 + X + 1) := by
    rintro ⟨a, ha⟩
    rw [rightDvd_X_sub_C_iff, map_add, map_add, skewEval_X_pow, skewEval_X, skewEval_one,
      normPower_succ, normPower_succ, normPower_zero] at ha
    simp only [SigmaDerivation.coe_zero, Pi.zero_apply, add_zero, ringEquivToIntAlgHom_apply,
      hθ_apply] at ha
    have hpow3 : (1 ^ 2 * a) ^ 2 * a = a ^ 3 := by ring
    rw [hpow3] at ha
    rcases hmem a with rfl | rfl | ha_eq | ha_eq
    · simp at ha
    · rw [one_pow, CharTwo.add_self_eq_zero, zero_add] at ha; exact one_ne_zero ha
    · rw [ha_eq, hα3, add_comm (1 + α) 1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at ha
      exact hα_ne0 ha
    · rw [ha_eq, hα6, add_comm (1 + α ^ 2) 1, ← add_assoc, CharTwo.add_self_eq_zero,
        zero_add] at ha
      exact pow_ne_zero 2 hα_ne0 ha
  have hno_three : ¬ ∃ a b c : GaloisField 2 2,
      (X : SkewPoly (GaloisField 2 2) θ) ^ 3 - 1 =
        (X - OreExtension.C a) * (X - OreExtension.C b) * (X - OreExtension.C c) := by
    rintro ⟨a, b, c, habc⟩
    have hc : c = 1 := (hdvd_lin c).mp ⟨(X - OreExtension.C a) * (X - OreExtension.C b), habc⟩
    subst hc; rw [C_one, ← hfac3] at habc
    have hX1_ne : (X : SkewPoly (GaloisField 2 2) θ) - 1 ≠ 0 := by
      simpa using
        (monic_X_sub_C (σ := ringEquivToIntAlgHom θ) (δ := 0) (1 : GaloisField 2 2)).ne_zero
    exact hno_quad ⟨b, X - OreExtension.C a, mul_right_cancel₀ hX1_ne habc⟩
  exact ⟨α, hα, hirr, hfac1, hfac2, hfac3, hfac4, hdvd_lin, hno_quad, hno_three⟩

/-- Over `F = GaloisField 2 2` with Frobenius automorphism `θ : x ↦ x ^ 2` and primitive element
`α` satisfying `α ^ 2 = 1 + α`, `(X ^ 2 + C (α ^ 2) * X + 1) * (X + C α) ≠ X ^ 3 - C α` in
`SkewPoly F θ`. -/
theorem erratum_gf4_skew_factorization_ne :
    let F := GaloisField 2 2
    let θ : F ≃+* F := frobeniusEquiv F 2
    ∃ α : F, α ^ 2 = 1 + α ∧
      ((X : SkewPoly F θ) ^ 2 + OreExtension.C (α ^ 2) * X + 1) *
        (X + OreExtension.C α) ≠ X ^ 3 - OreExtension.C α := by
  classical
  dsimp only
  obtain ⟨α, hα, _, _, hfac2, _⟩ := gf4_skew_factorization_example
  refine ⟨α, hα, fun heq ↦ ?_⟩
  let F := GaloisField 2 2
  let θ : F ≃+* F := frobeniusEquiv F 2
  have hX_add_ne : (X : SkewPoly F θ) + OreExtension.C α ≠ 0 := by
    have hne := (monic_X_sub_C (σ := ringEquivToIntAlgHom θ) (δ := 0) (-α)).ne_zero
    rwa [sub_eq_add_neg, ← map_neg, neg_neg] at hne
  have hcancel := mul_right_cancel₀ hX_add_ne (heq.trans hfac2.symm)
  have hcoeff := congrArg (fun p : SkewPoly F θ ↦ coeff p 1) hcancel
  have hCX : ∀ a : F, OreExtension.C a * (X : SkewPoly F θ) = monomial 1 a := fun a ↦ by
    simpa using (C_mul_X_pow_eq_monomial (σ := ringEquivToIntAlgHom θ) (δ := 0) a 1)
  have hcoeff' : α ^ 2 = α := by simpa [hCX, X_pow_eq_monomial, ← C_one] using hcoeff
  have h1 : (1 : F) = 0 := by
    calc (1 : F) = (1 + α) + α := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = α ^ 2 + α := by rw [hα]
      _ = α + α := by rw [hcoeff']
      _ = 0 := CharTwo.add_self_eq_zero α
  exact one_ne_zero h1

end GeneratorSkewPoly

/-! ### 4. Quasi-constacyclic reduction and cyclic non-converse -/

section QuasiConstacyclic

private theorem iterate_map_of_map_eq {F : Type*} [Semiring F] (θ : F ≃+* F) (a : F)
    (ha : θ a = a) (k : ℕ) : (θ^[k]) a = a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, ha]

private theorem iterate_map_mul {F : Type*} [Semiring F] (θ : F ≃+* F) (k : ℕ) (a b : F) :
    (θ^[k]) (a * b) = (θ^[k]) a * (θ^[k]) b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_mul, ih]

private theorem skewConstacyclicShift_iterate_eq {F : Type*} [CommSemiring F] (n : ℕ)
    (θ : F ≃+* F) (lam : Fˣ) (hθlam : θ (lam : F) = (lam : F)) (k : ℕ) (v : Fin n → F) :
    (skewConstacyclicShift F n θ (lam : F))^[k] v =
      fun i ↦ (θ^[k]) ((((constacyclicShiftEquiv F n lam) ^ k) v) i) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    ext i
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_apply_eq_comp,
      Function.iterate_succ_apply']
    simp only [skewConstacyclicShift_apply, constacyclicShiftEquiv_apply]
    split_ifs
    · have hlamk : (θ^[k]) (lam : F) = (lam : F) :=
        iterate_map_of_map_eq θ (lam : F) hθlam k
      rw [iterate_map_mul, hlamk, map_mul, hθlam, mul_comm]; rfl
    · rfl

private theorem iterate_mem_of_isSkewConstacyclicCode {F : Type*} [Semiring F] {n : ℕ}
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)} (hC : IsSkewConstacyclicCode θ lam C)
    (k : ℕ) {v : Fin n → F} (hv : v ∈ C) :
    (skewConstacyclicShift F n θ (lam : F))^[k] v ∈ C := by
  induction k with
  | zero => exact hv
  | succ k ih => rw [Function.iterate_succ_apply']; exact hC _ ih

private theorem ringEquiv_pow_apply {F : Type*} [Ring F] (θ : F ≃+* F) (k : ℕ) (x : F) :
    (θ ^ k) x = (θ^[k]) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hmul : (θ ^ (k + 1)) x = (θ ^ k) (θ x) := by rw [pow_succ]; rfl
    rw [hmul, Function.iterate_succ_apply, ih (θ x)]

/-- If `θ(λ) = λ` and `C` is a `θ`-`λ`-cyclic code of length `n`, then `C` is quasi-`λ`-twisted
(quasi `λ`-cyclic) of index `Nat.gcd (orderOf θ) n`. -/
theorem isQuasiTwistedCode_gcd_of_isSkewConstacyclicCode {F : Type*} [Field F] {n : ℕ}
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)}
    (hθlam : θ (lam : F) = (lam : F)) (hC : IsSkewConstacyclicCode θ lam C) :
    IsQuasiTwistedCode lam (Nat.gcd (orderOf θ) n) C := by
  intro v hv
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have heq : ((constacyclicShiftEquiv F 0 lam) ^ Nat.gcd (orderOf θ) 0) v = v :=
      funext fun i ↦ Fin.elim0 i
    rwa [heq]
  · set m := orderOf θ
    set ell := Nat.gcd m n
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · have hell : ell = n := by simp [ell, hm0]
      rw [hell]
      have hpow : ((constacyclicShiftEquiv F n lam) ^ n) v = (lam : F) • v := by
        ext i; rw [constacyclicShiftEquiv_pow_self, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hpow]; exact C.smul_mem (lam : F) hv
    · have hbez : (ell : ℤ) = (m : ℤ) * Int.gcdA m n + (n : ℤ) * Int.gcdB m n :=
        Int.gcd_eq_gcd_ab m n
      set t : ℤ := ((Int.gcdA m n).natAbs : ℤ) + ((Int.gcdB m n).natAbs : ℤ) + 1
      have h1 : -(Int.gcdA m n) ≤ ((Int.gcdA m n).natAbs : ℤ) := by omega
      have h2 : Int.gcdB m n ≤ ((Int.gcdB m n).natAbs : ℤ) := by omega
      have ha0 : (0 : ℤ) ≤ ((Int.gcdA m n).natAbs : ℤ) := by omega
      have hb0 : (0 : ℤ) ≤ ((Int.gcdB m n).natAbs : ℤ) := by omega
      have hn1 : (1 : ℤ) ≤ n := Int.ofNat_le.mpr hn_pos
      have hm1 : (1 : ℤ) ≤ m := Int.ofNat_le.mpr hm_pos
      have ha_pos : 0 < Int.gcdA m n + t * (n : ℤ) := by nlinarith
      have hb_nonneg : 0 ≤ t * (m : ℤ) - Int.gcdB m n := by nlinarith
      set a : ℕ := (Int.gcdA m n + t * (n : ℤ)).toNat
      set b : ℕ := (t * (m : ℤ) - Int.gcdB m n).toNat
      have hab : a * m = ell + b * n := by
        have hInt : (a : ℤ) * (m : ℤ) = (ell : ℤ) + (b : ℤ) * (n : ℤ) := by
          rw [Int.toNat_of_nonneg ha_pos.le, Int.toNat_of_nonneg hb_nonneg]
          linear_combination -hbez
        exact Int.ofNat.inj (by simpa [Nat.cast_mul, Nat.cast_add] using hInt)
      have hmem_am : (skewConstacyclicShift F n θ (lam : F))^[a * m] v ∈ C :=
        iterate_mem_of_isSkewConstacyclicCode hC (a * m) hv
      have htheta_id :
          (skewConstacyclicShift F n θ (lam : F))^[a * m] v =
            ((constacyclicShiftEquiv F n lam) ^ (a * m)) v := by
        rw [skewConstacyclicShift_iterate_eq n θ lam hθlam (a * m) v, mul_comm a m]
        ext i
        have hpow_m : ∀ x : F, (θ^[m]) x = x := fun x ↦ by
          rw [← ringEquiv_pow_apply θ m x, pow_orderOf_eq_one]; rfl
        have hpow_am : ∀ x : F, (θ^[m * a]) x = x := by
          induction a with
          | zero => intro x; simp
          | succ a iha => intro x; rw [mul_add, mul_one, Function.iterate_add_apply, hpow_m, iha]
        rw [hpow_am]
      rw [htheta_id, hab, add_comm ell (b * n), pow_add, mul_apply_eq_comp] at hmem_am
      have hbn :
          ((constacyclicShiftEquiv F n lam) ^ (b * n))
            (((constacyclicShiftEquiv F n lam) ^ ell) v) =
            ((lam ^ b : Fˣ) : F) • (((constacyclicShiftEquiv F n lam) ^ ell) v) := by
        ext i; rw [constacyclicShiftEquiv_pow_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hbn] at hmem_am
      have hsmul := C.smul_mem (((lam⁻¹ : Fˣ) ^ b : Fˣ) : F) hmem_am
      rw [smul_smul, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one,
        one_smul] at hsmul
      exact hsmul

/-- If `θ(λ) = λ`, `Nat.Coprime (orderOf θ) n`, and `C` is `θ`-`λ`-cyclic, then `C` is
`λ`-constacyclic. -/
theorem isConstacyclicCode_of_coprime_orderOf {F : Type*} [Field F] {n : ℕ}
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)}
    (hθlam : θ (lam : F) = (lam : F)) (hcop : Nat.Coprime (orderOf θ) n)
    (hC : IsSkewConstacyclicCode θ lam C) :
    IsConstacyclicCode lam C := by
  have hq := isQuasiTwistedCode_gcd_of_isSkewConstacyclicCode hθlam hC
  rwa [hcop.gcd_eq_one, isQuasiTwistedCode_one_right_iff_isConstacyclicCode] at hq

/-- Over `F_4 = GaloisField 2 2` with `θ : x ↦ x ^ 2` (`orderOf θ = 2` coprime to `n = 3`), the
length-`3` cyclic code `{(0,0,0), (α, α^2, 1), (α^2, 1, α), (1, α, α^2)}` is cyclic yet not
`θ`-cyclic. -/
theorem gf4_cyclic_not_skewCyclic_remark :
    let F := GaloisField 2 2
    let θ : F ≃+* F := frobeniusEquiv F 2
    ∃ (α : F) (C : LinearCode F (Fin 3)),
      α ^ 2 = 1 + α ∧
      (C : Set (Fin 3 → F)) = {0, ![α, α ^ 2, 1], ![α ^ 2, 1, α], ![1, α, α ^ 2]} ∧
      IsCyclicCode C ∧
      ¬ IsSkewCyclicCode θ C := by
  classical
  dsimp only
  obtain ⟨α, _, hα, hα3, _, _, _, hα2_ne1, hmem⟩ := gf4_primitive_data
  let v₀ : Fin 3 → GaloisField 2 2 := ![α, α ^ 2, 1]
  let C : LinearCode (GaloisField 2 2) (Fin 3) := Submodule.span (GaloisField 2 2) {v₀}
  have hv1 : α • v₀ = ![α ^ 2, 1, α] := by
    ext i; fin_cases i
    · simp [v₀, ← pow_two]
    · suffices α * α ^ 2 = 1 by simpa [v₀]
      calc α * α ^ 2 = α ^ 3 := by ring
        _ = 1 := hα3
    · simp [v₀]
  have hv2 : α ^ 2 • v₀ = ![1, α, α ^ 2] := by
    ext i; fin_cases i
    · simp only [Pi.smul_apply, smul_eq_mul, v₀]; calc
        α ^ 2 * α = α ^ 3 := by ring
        _ = 1 := hα3
    · suffices α ^ 2 * α ^ 2 = α by simpa [v₀]
      calc α ^ 2 * α ^ 2 = α * α ^ 3 := by ring
        _ = α := by rw [hα3, mul_one]
    · simp [v₀]
  have hset : (C : Set (Fin 3 → GaloisField 2 2)) =
      {0, ![α, α ^ 2, 1], ![α ^ 2, 1, α], ![1, α, α ^ 2]} := by
    ext x
    simp only [SetLike.mem_coe, C, Submodule.mem_span_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨c, rfl⟩
      rcases hmem c with rfl | rfl | hc_eq | hc_eq
      · left; simp
      · right; left; simp [v₀]
      · right; right; left; rw [hc_eq]; exact hv1
      · right; right; right; rw [hc_eq]; exact hv2
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, zero_smul _ _⟩
      · exact ⟨1, one_smul _ _⟩
      · exact ⟨α, hv1⟩
      · exact ⟨α ^ 2, hv2⟩
  have hshift_v0 : cyclicShift (GaloisField 2 2) 3 v₀ = ![1, α, α ^ 2] := by
    ext i; fin_cases i <;> rfl
  have hcyc : IsCyclicCode C := by
    rw [isCyclicCode_iff_map_le]
    simp only [C, Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem,
      hshift_v0, ← hv2]
    exact Submodule.smul_mem _ (α ^ 2) (Submodule.subset_span (Set.mem_singleton _))
  let θ : GaloisField 2 2 ≃+* GaloisField 2 2 := frobeniusEquiv (GaloisField 2 2) 2
  have hnot_skew : ¬ IsSkewCyclicCode θ C := by
    intro hskew
    have hshift_mem : skewConstacyclicShift (GaloisField 2 2) 3 θ 1 v₀ ∈ C :=
      hskew v₀ (Submodule.subset_span (Set.mem_singleton _))
    have hshift_eq : skewConstacyclicShift (GaloisField 2 2) 3 θ 1 v₀ = ![1, α ^ 2, α] := by
      ext i; fin_cases i
      · simp [skewConstacyclicShift_apply, v₀]
      · simp [skewConstacyclicShift_apply, v₀]; rfl
      · suffices (α ^ 2) ^ 2 = α by
          simpa [skewConstacyclicShift_apply, v₀]
        calc (α ^ 2) ^ 2 = α * α ^ 3 := by ring
          _ = α := by rw [hα3, mul_one]
    rw [hshift_eq] at hshift_mem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hshift_mem
    have hc2 : c = α := by simpa [v₀] using congrFun hc 2
    have hc0 : c * α = 1 := by simpa [v₀] using congrFun hc 0
    rw [hc2, ← pow_two] at hc0
    exact hα2_ne1 hc0
  exact ⟨α, C, hα, hset, hcyc, hnot_skew⟩

end QuasiConstacyclic

end Papers.arxiv_2205_08964
