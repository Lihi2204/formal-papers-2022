module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fattoum Harrathi, Sami Mabrouk, Othmen Ncib, Sergei Silvestrov, "Kupershmidt operators on
Hom-Malcev algebras and their deformation", arXiv:2205.03762 (v1),
https://arxiv.org/abs/2205.03762 (DOI: 10.1142/S0219887823500469). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2205_03762.Defs

/-!
# Hom-Pre-Malcev Core Theory and Hom-Pre-Alternative Algebras

Core structural properties of Hom-pre-Malcev algebras and the Hom-pre-alternative splitting theory
from Section 3 of Harrathi, Mabrouk, Ncib, and Silvestrov (`arXiv:2205.03762v1`).

## Main declarations

* **Defect, 7D counterexample & Hom-pre-Lie (`HomPreMalcev`)**:
  `hpmDefect_eq_zero_iff_hpmExpanded_eq_zero`, `HomPreMalcevAlgebra.hpmExpanded_eq_zero`,
  `nonMultInvolutiveHPMCounterexample`, `hpmDefect_eq_hplDefect_sum`,
  `HomPreLieAlgebra.toHomPreMalcevAlgebra`, `hpmDefect_ne_printed_hpl_formula`.
* **Untwisting, twisting & derived tower (`HomPreMalcev`)**: `HomPreMalcevAlgebra.untwist`,
  `HomPreMalcevAlgebra.untwistOfIsRegular`, `HomPreMalcevAlgebra.compTwist`,
  `PreMalcevAlgebra.twist`, `compTwist_isWeakHom`, `compTwistHom`, `compTwistHomOfTwistEqId`,
  `compTwist_not_map_twist_counterexample`, `HomPreMalcevAlgebra.derived`.
* **Kupershmidt & Hom-pre-alternative splittings**: `kupershmidtHomPreMalcev`,
  `kupershmidtRangeHomBracket`, `kupershmidtRangeSubtypeHom`,
  `kupershmidtRangeHomPreMalcev`, `kupershmidtRangeHom`,
  `HomPreAlternativeAlgebra.toHomAlternativeAlgebra`,
  `HomPreAlternativeAlgebra.toHomAlternativeAlgebraOfInvertibleTwo`, `semidirect`,
  `isBimodule_iff_semidirect`, `isMultiplicativeBimodule_iff_semidirect`,
  `kupershmidtHomPreAlternative`, `rotaBaxterHomPreAlternative`,
  `HomPreAlternativeAlgebra.isBimodule_succ_prec`, `HomPreAlternativeAlgebra.isKupershmidt_id`.

## Source correspondence

* `main.tex` (`arXiv:2205.03762v1`): `\label{HPM}`, `\label{rephomalt1}`–`\label{rephomalt4}`,
  `\label{Diagramme1}`.

## Formalization Notes

* Equivalence of `\label{HPM}` and `\label{HPMexpanded}`, regular untwisting by `\alpha⁻¹`, and
  `\label{prop:HompreMalcevHomMalcevadmis}` require multiplicativity of `\alpha`
  (`HomPreMalcev.nonMultInvolutiveHPMCounterexample`).
* `HomPreMalcev.hpmDefect_eq_hplDefect_sum` gives the exact five-term Hom-pre-Lie decomposition
  for multiplicative Hom-algebras (`HomPreMalcev.hpmDefect_ne_printed_hpl_formula`).
* In composition twisting, `f ∘ γ = α' ∘ f` yields a weak morphism and upgrades to a full morphism
  under `f ∘ (γ ∘ α) = α' ∘ f` (`HomPreMalcev.compTwist_not_map_twist_counterexample`).
* Totalization `(A, ≺ + ≻, α)` halves `2 • as_α(x, x, y) = 0` and `2 • as_α(y, x, x) = 0`,
  formalized under `[IsAddTorsionFree M]` and `[Invertible (2 : R)]`. -/

public section

namespace Papers.arxiv_2205_03762

namespace HomPreMalcev

/-! ### 1. Defect Equivalence & 7D Involutive Non-Multiplicative Counterexample -/

section DefectEquiv
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
/-- For a multiplicative Hom-algebra, `hpmDefect = 0` is equivalent to `hpmExpanded = 0`. -/
theorem hpmDefect_eq_zero_iff_hpmExpanded_eq_zero {H : HomAlgebra R M} (h : H.IsMultiplicative)
    (x y z t : M) : hpmDefect H x y z t = 0 ↔ hpmExpanded H x y z t = 0 := by
  rw [hpmDefect_eq_hpmExpanded h]
/-- Every multiplicative Hom-pre-Malcev algebra satisfies `hpmExpanded = 0`. -/
theorem HomPreMalcevAlgebra.hpmExpanded_eq_zero (A : HomPreMalcevAlgebra R M)
    (h : A.IsMultiplicative) (x y z t : M) : hpmExpanded A.toHomAlgebra x y z t = 0 := by
  rw [← hpmDefect_eq_hpmExpanded h, A.hom_pre_malcev]
end DefectEquiv
section Counterexample7D
variable (K : Type*) [Field K]
/-- Seven-dimensional involutive non-multiplicative Hom-pre-Malcev algebra on `Fin 7 → K` with
`e₀ · e₂ = e₃`, `e₀ · e₁ = e₅`, `e₄ · e₅ = e₆`, and twisting involution swapping `e₃` and `e₄`. -/
def nonMultInvolutiveHPMCounterexample : HomPreMalcevAlgebra K (Fin 7 → K) where
  mul := LinearMap.mk₂ K (fun u v ↦ ![0, 0, 0, u 0 * v 2, 0, u 0 * v 1, u 4 * v 5])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [add_mul])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_add])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm])
  twist := { toFun u := ![u 0, u 1, u 2, u 4, u 3, u 5, u 6]
             map_add' _ _ := by ext i; fin_cases i <;> simp
             map_smul' _ _ := by ext i; fin_cases i <;> simp }
  hom_pre_malcev _ _ _ _ := by
    ext i; fin_cases i <;> simp [hpmDefect_apply, HomAlgebra.commutator_apply]
theorem nonMultInvolutiveHPMCounterexample_mul_def (u v : Fin 7 → K) :
    (nonMultInvolutiveHPMCounterexample K).mul u v =
      ![0, 0, 0, u 0 * v 2, 0, u 0 * v 1, u 4 * v 5] := by rfl
@[simp, grind =] theorem nonMultInvolutiveHPMCounterexample_mul_apply (u v : Fin 7 → K) :
    (nonMultInvolutiveHPMCounterexample K).mul u v =
      ![0, 0, 0, u 0 * v 2, 0, u 0 * v 1, u 4 * v 5] := by rfl
theorem nonMultInvolutiveHPMCounterexample_twist_def (u : Fin 7 → K) :
    (nonMultInvolutiveHPMCounterexample K).twist u = ![u 0, u 1, u 2, u 4, u 3, u 5, u 6] := by rfl
@[simp, grind =] theorem nonMultInvolutiveHPMCounterexample_twist_apply (u : Fin 7 → K) :
    (nonMultInvolutiveHPMCounterexample K).twist u = ![u 0, u 1, u 2, u 4, u 3, u 5, u 6] := by rfl
/-- `nonMultInvolutiveHPMCounterexample K` is involutive (`α² = id`). -/
theorem nonMultInvolutiveHPMCounterexample_isInvolutive :
    (nonMultInvolutiveHPMCounterexample K).IsInvolutive := by
  rw [HomPreMalcevAlgebra.isInvolutive_iff]; intro u; ext i; fin_cases i <;> simp
/-- `nonMultInvolutiveHPMCounterexample K` is regular (`α` is bijective). -/
theorem nonMultInvolutiveHPMCounterexample_isRegular :
    (nonMultInvolutiveHPMCounterexample K).IsRegular :=
  (nonMultInvolutiveHPMCounterexample_isInvolutive K).isRegular
/-- `nonMultInvolutiveHPMCounterexample K` is not multiplicative. -/
theorem nonMultInvolutiveHPMCounterexample_not_isMultiplicative :
    ¬ (nonMultInvolutiveHPMCounterexample K).IsMultiplicative := by
  rw [HomPreMalcevAlgebra.isMultiplicative_iff]; intro h
  have h4 := congrFun (h ![1, 0, 0, 0, 0, 0, 0] ![0, 0, 1, 0, 0, 0, 0]) 4; simp at h4
/-- Without multiplicativity, `hpmExpanded` need not vanish on an involutive HPM algebra. -/
theorem nonMultInvolutiveHPMCounterexample_exists_hpmExpanded_ne_zero : ∃ x y z t : Fin 7 → K,
    hpmExpanded (nonMultInvolutiveHPMCounterexample K).toHomAlgebra x y z t ≠ 0 :=
  ⟨![1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0],
    fun h ↦ by have h6 := congrFun h 6; simp [hpmExpanded_apply] at h6⟩
/-- Untwisting `nonMultInvolutiveHPMCounterexample K` by `α⁻¹ = α` fails the pre-Malcev identity. -/
theorem nonMultInvolutiveHPMCounterexample_untwist_not_preMalcev :
    let H := nonMultInvolutiveHPMCounterexample K
    let mulInv : (Fin 7 → K) → (Fin 7 → K) → (Fin 7 → K) := fun u v ↦ H.twist (H.mul u v)
    ∃ x y z t : Fin 7 → K, mulInv (mulInv y z - mulInv z y) (mulInv x t) +
      mulInv (mulInv (mulInv x y - mulInv y x) z - mulInv z (mulInv x y - mulInv y x)) t +
      mulInv y (mulInv (mulInv x z - mulInv z x) t) -
      mulInv x (mulInv y (mulInv z t)) + mulInv z (mulInv x (mulInv y t)) ≠ 0 :=
  ⟨![1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0],
    fun h ↦ by have h6 := congrFun h 6; simp at h6⟩
/-- `nonMultInvolutiveHPMCounterexample K` is not Hom-Malcev admissible at `(e₀, e₁, e₂)`. -/
theorem nonMultInvolutiveHPMCounterexample_not_isHomMalcevAdmissible :
    ¬ (nonMultInvolutiveHPMCounterexample K).toHomAlgebra.IsHomMalcevAdmissible := by
  rw [HomAlgebra.isHomMalcevAdmissible_iff]; intro h
  have h6 := congrFun (h ![1, 0, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0, 0] ![0, 0, 1, 0, 0, 0, 0]) 6
  simp [HomAlgebra.homJacobian_apply, HomAlgebra.commutator_apply] at h6
end Counterexample7D

/-! ### 2. Hom-Pre-Lie Algebras Embed into Hom-Pre-Malcev Algebras -/

section HomPreLie
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
/-- Exact five-term decomposition of `hpmDefect` via `hplDefect` for multiplicative Hom-algebras. -/
theorem hpmDefect_eq_hplDefect_sum {H : HomAlgebra R M} (hMult : H.IsMultiplicative) (x y z t : M) :
    hpmDefect H x y z t = hplDefect H (H.commutator x y) (H.twist z) (H.twist t) +
      hplDefect H (H.twist x) (H.twist y) (H.mul z t) +
      hplDefect H (H.twist y) (H.twist z) (H.mul x t) +
      H.mul (H.twist (H.twist y)) (hplDefect H x z t) -
      H.mul (H.twist (H.twist z)) (hplDefect H x y t) := by
  simp only [hpmDefect_apply, hplDefect_apply, HomAlgebra.homAssociator_apply,
    HomAlgebra.commutator_apply, map_sub, LinearMap.sub_apply, hMult x y, hMult y x, ← hMult z t]
  abel
/-- Every multiplicative Hom-pre-Lie algebra is a Hom-pre-Malcev algebra. -/
def HomPreLieAlgebra.toHomPreMalcevAlgebra (A : HomPreLieAlgebra R M)
    (hMult : A.IsMultiplicative) : HomPreMalcevAlgebra R M :=
  ⟨A.toHomAlgebra, fun x y z t ↦ by
    rw [hpmDefect_eq_hplDefect_sum hMult]; simp [A.hplDefect_eq_zero]⟩
@[simp, grind =] theorem HomPreLieAlgebra.toHomPreMalcevAlgebra_mul (A : HomPreLieAlgebra R M)
    (hMult : A.IsMultiplicative) : (A.toHomPreMalcevAlgebra hMult).mul = A.mul := by rfl
@[simp, grind =] theorem HomPreLieAlgebra.toHomPreMalcevAlgebra_twist (A : HomPreLieAlgebra R M)
    (hMult : A.IsMultiplicative) : (A.toHomPreMalcevAlgebra hMult).twist = A.twist := by rfl
/-- The Hom-pre-Malcev algebra induced by a multiplicative Hom-pre-Lie algebra is multiplicative. -/
theorem HomPreLieAlgebra.toHomPreMalcevAlgebra_isMultiplicative (A : HomPreLieAlgebra R M)
    (hMult : A.IsMultiplicative) : (A.toHomPreMalcevAlgebra hMult).IsMultiplicative := hMult
end HomPreLie
section PrintedHPLCounterexample
private def ce2Mul (K : Type*) [Field K] : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  LinearMap.mk₂ K (fun u v ↦ ![u 0 * v 1, 0])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [add_mul])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_add])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm])
@[simp] private lemma ce2Mul_0 {K : Type*} [Field K] (u v : Fin 2 → K) :
    ce2Mul K u v 0 = u 0 * v 1 := rfl
@[simp] private lemma ce2Mul_1 {K : Type*} [Field K] (u v : Fin 2 → K) : ce2Mul K u v 1 = 0 := rfl
/-- Two-dimensional untwisted Hom-algebra where `hpmDefect = ![1, 0]` at `(e₀, e₁, e₁, e₁)` while
the six-term displayed formula evaluates to `![2, 0]`. -/
theorem hpmDefect_ne_printed_hpl_formula (K : Type*) [Field K] [CharZero K] :
    ∃ (H : HomAlgebra K (Fin 2 → K)) (x y z t : Fin 2 → K),
      let printed := hplDefect H (H.commutator x y) (H.twist z) (H.twist t) -
        hplDefect H (H.commutator y x) (H.twist z) (H.twist t) +
        hplDefect H (H.twist x) (H.twist y) (H.commutator z t) +
        hplDefect H (H.twist y) (H.twist z) (H.commutator x t) -
        H.commutator (H.twist (H.twist z)) (hplDefect H x y t) +
        H.commutator (H.twist (H.twist y)) (hplDefect H x z t)
      H.twist = LinearMap.id ∧ H.IsMultiplicative ∧
        hpmDefect H x y z t = ![1, 0] ∧ printed = ![2, 0] ∧ hpmDefect H x y z t ≠ printed := by
  let H : HomAlgebra K (Fin 2 → K) := { mul := ce2Mul K, twist := LinearMap.id }
  refine ⟨H, ![1, 0], ![0, 1], ![0, 1], ![0, 1], rfl, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [H, hpmDefect_apply, HomAlgebra.commutator_apply]
  · ext i; fin_cases i <;>
      simp [H, hplDefect_apply, HomAlgebra.homAssociator_apply, HomAlgebra.commutator_apply]
    norm_num
  · intro hEq; have h0 := congrFun hEq 0
    simp [H, hpmDefect_apply, hplDefect_apply, HomAlgebra.homAssociator_apply,
      HomAlgebra.commutator_apply] at h0
end PrintedHPLCounterexample

/-! ### 3. Regular Untwisting of Multiplicative Hom-Pre-Malcev Algebras -/

namespace HomPreMalcevAlgebra
section Untwist
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (A : HomPreMalcevAlgebra R M)
/-- Untwisted bilinear product `x ·_{α⁻¹} y = α⁻¹(x · y)` associated to `α : M ≃ₗ[R] M`. -/
def untwistMul (α : M ≃ₗ[R] M) : M →ₗ[R] M →ₗ[R] M := A.mul.compr₂ α.symm.toLinearMap
theorem untwistMul_def (α : M ≃ₗ[R] M) (x y : M) : A.untwistMul α x y = α.symm (A.mul x y) := by
  rfl
@[simp, grind =] theorem untwistMul_apply (α : M ≃ₗ[R] M) (x y : M) :
    A.untwistMul α x y = α.symm (A.mul x y) := by rfl
/-- Untwisted pre-Malcev algebra `(M, α⁻¹ ∘ A.mul)` associated to a multiplicative `A`. -/
def untwist (hMult : A.IsMultiplicative) (α : M ≃ₗ[R] M) (hα : α.toLinearMap = A.twist) :
    PreMalcevAlgebra R M :=
  ⟨A.untwistMul α, fun x y z t ↦ by
    have hα_apply : ∀ u : M, α u = A.twist u := fun u ↦ LinearMap.congr_fun hα u
    have hα_mul : ∀ u v : M, α (A.mul u v) = A.mul (α u) (α v) := fun u v ↦ by
      simp only [hα_apply, isMultiplicative_iff.mp hMult u v]
    apply α.injective; apply α.injective; apply α.injective; simp only [untwistMul_apply]
    simp only [map_add, map_sub, LinearMap.sub_apply, map_zero, α.apply_symm_apply, hα_mul]
    simp only [hα_apply]; have hm := A.hom_pre_malcev x y z t
    simp only [hpmDefect_apply, HomAlgebra.commutator_apply, map_sub, LinearMap.sub_apply,
      isMultiplicative_iff.mp hMult] at hm; rw [← sub_eq_zero] at hm ⊢; abel_nf at hm ⊢; exact hm⟩
@[simp, grind =] theorem untwist_mul_apply (hMult : A.IsMultiplicative) (α : M ≃ₗ[R] M)
    (hα : α.toLinearMap = A.twist) (x y : M) :
    (A.untwist hMult α hα).mul x y = α.symm (A.mul x y) := by rfl
/-- Regular multiplicative HPM algebras untwist via `LinearEquiv.ofBijective` to pre-Malcev. -/
noncomputable def untwistOfIsRegular (hMult : A.IsMultiplicative) (hReg : A.IsRegular) :
    PreMalcevAlgebra R M :=
  A.untwist hMult (LinearEquiv.ofBijective A.twist (isRegular_iff.mp hReg)) rfl
@[simp, grind =] theorem twist_untwistOfIsRegular_mul (hMult : A.IsMultiplicative)
    (hReg : A.IsRegular) (x y : M) :
    A.twist ((A.untwistOfIsRegular hMult hReg).mul x y) = A.mul x y :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective A.twist (isRegular_iff.mp hReg)) (A.mul x y)
end Untwist

/-! ### 4. Composition Twisting, Morphisms & the `n`-th Derived Tower -/

section CompTwistAndDerived
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
/-- Composition twisting `(M, ·_γ, γ ∘ α)` of `A` by `γ : HomPreMalcevHom A A`. -/
def compTwist (A : HomPreMalcevAlgebra R M) (γ : HomPreMalcevHom A A) :
    HomPreMalcevAlgebra R M where
  mul := A.mul.compr₂ γ.toLinearMap
  twist := γ.toLinearMap ∘ₗ A.twist
  hom_pre_malcev x y z t := by
    simp only [hpmDefect_apply, HomAlgebra.commutator_apply, LinearMap.compr₂_apply,
      LinearMap.comp_apply, HomPreMalcevHom.toLinearMap_apply]
    simp only [← HomPreMalcevHom.map_twist, ← HomPreMalcevHom.map_mul,
      ← HomPreMalcevHom.map_sub, ← HomPreMalcevHom.map_add]
    have h := A.hom_pre_malcev x y z t
    simp only [hpmDefect_apply, HomAlgebra.commutator_apply] at h
    rw [h, HomPreMalcevHom.map_zero, HomPreMalcevHom.map_zero, HomPreMalcevHom.map_zero]
@[simp, grind =] theorem compTwist_mul_apply (A : HomPreMalcevAlgebra R M)
    (γ : HomPreMalcevHom A A) (x y : M) : (A.compTwist γ).mul x y = γ (A.mul x y) := by rfl
@[simp, grind =] theorem compTwist_twist (A : HomPreMalcevAlgebra R M) (γ : HomPreMalcevHom A A) :
    (A.compTwist γ).twist = γ.toLinearMap ∘ₗ A.twist := by rfl
/-- Composition twisting preserves multiplicativity. -/
theorem IsMultiplicative.compTwist {A : HomPreMalcevAlgebra R M} (hMult : A.IsMultiplicative)
    (γ : HomPreMalcevHom A A) : (A.compTwist γ).IsMultiplicative := by
  rw [isMultiplicative_iff]; intro x y
  simp only [compTwist_mul_apply, compTwist_twist, LinearMap.comp_apply,
    HomPreMalcevHom.toLinearMap_apply, ← γ.map_twist, isMultiplicative_iff.mp hMult, γ.map_mul]
/-- In a multiplicative Hom-pre-Malcev algebra `A`, `A.twist` is a Hom-pre-Malcev endomorphism. -/
def IsMultiplicative.homEnd {A : HomPreMalcevAlgebra R M} (hMult : A.IsMultiplicative) :
    HomPreMalcevHom A A where
  toLinearMap := A.twist
  map_twist' _ := rfl
  map_mul' x y := (isMultiplicative_iff.mp hMult x y).symm
@[simp, grind =] theorem IsMultiplicative.homEnd_apply {A : HomPreMalcevAlgebra R M}
    (hMult : A.IsMultiplicative) (x : M) : hMult.homEnd x = A.twist x := by rfl
@[simp] theorem IsMultiplicative.homEnd_toLinearMap {A : HomPreMalcevAlgebra R M}
    (hMult : A.IsMultiplicative) : hMult.homEnd.toLinearMap = A.twist := by rfl
private lemma derived_spec {A : HomPreMalcevAlgebra R M} (hMult : A.IsMultiplicative) (n : ℕ) :
    let H : HomAlgebra R M :=
      { mul := A.mul.compr₂ (A.twist ^ (2 ^ n - 1)), twist := A.twist ^ (2 ^ n) }
    (∀ x y z t : M, hpmDefect H x y z t = 0) ∧ H.IsMultiplicative := by
  induction n with
  | zero =>
    let H0 : HomAlgebra R M :=
      { mul := A.mul.compr₂ (A.twist ^ (2 ^ 0 - 1)), twist := A.twist ^ (2 ^ 0) }
    have h0 : H0 = A.toHomAlgebra := by ext x y <;> simp [H0]
    dsimp only; change (∀ x y z t : M, hpmDefect H0 x y z t = 0) ∧ H0.IsMultiplicative
    rw [h0]; exact ⟨A.hom_pre_malcev, hMult⟩
  | succ n ih =>
    let B : HomPreMalcevAlgebra R M :=
      { mul := A.mul.compr₂ (A.twist ^ (2 ^ n - 1)), twist := A.twist ^ (2 ^ n),
        hom_pre_malcev := ih.1 }
    have hMultB : B.IsMultiplicative := ih.2
    have hexp : 2 ^ n + (2 ^ n - 1) = 2 ^ (n + 1) - 1 := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow; rw [pow_succ]; omega
    let H1 : HomAlgebra R M :=
      { mul := A.mul.compr₂ (A.twist ^ (2 ^ (n + 1) - 1)), twist := A.twist ^ (2 ^ (n + 1)) }
    have hsucc : H1 = (B.compTwist hMultB.homEnd).toHomAlgebra := by
      ext x y
      · simp only [H1, compTwist_twist, IsMultiplicative.homEnd_toLinearMap, B,
          ← Module.End.mul_eq_comp, ← pow_add, pow_succ]; congr 2; omega
      · simp only [H1, LinearMap.compr₂_apply, compTwist_mul_apply,
          IsMultiplicative.homEnd_apply, B]
        rw [← hexp, pow_add, Module.End.mul_eq_comp, LinearMap.comp_apply]
    dsimp only; change (∀ x y z t : M, hpmDefect H1 x y z t = 0) ∧ H1.IsMultiplicative
    rw [hsucc]; exact ⟨(B.compTwist hMultB.homEnd).hom_pre_malcev, hMultB.compTwist hMultB.homEnd⟩
/-- `n`-th derived multiplicative HPM algebra `(M, (α^(2^n - 1)) ∘ A.mul, α^(2^n))`. -/
def derived (A : HomPreMalcevAlgebra R M) (hMult : A.IsMultiplicative) (n : ℕ) :
    HomPreMalcevAlgebra R M where
  mul := A.mul.compr₂ (A.twist ^ (2 ^ n - 1))
  twist := A.twist ^ (2 ^ n)
  hom_pre_malcev := (derived_spec hMult n).1
@[simp, grind =] theorem derived_mul_apply (A : HomPreMalcevAlgebra R M)
    (hMult : A.IsMultiplicative) (n : ℕ) (x y : M) :
    (A.derived hMult n).mul x y = (A.twist ^ (2 ^ n - 1)) (A.mul x y) := by rfl
@[simp, grind =] theorem derived_twist (A : HomPreMalcevAlgebra R M) (hMult : A.IsMultiplicative)
    (n : ℕ) : (A.derived hMult n).twist = A.twist ^ (2 ^ n) := by rfl
/-- Every `n`-th derived Hom-pre-Malcev algebra is multiplicative. -/
theorem derived_isMultiplicative (A : HomPreMalcevAlgebra R M) (hMult : A.IsMultiplicative)
    (n : ℕ) : (A.derived hMult n).IsMultiplicative := (derived_spec hMult n).2
/-- The `0`-th derived Hom-pre-Malcev algebra coincides with `A`. -/
@[simp] theorem derived_zero (A : HomPreMalcevAlgebra R M) (hMult : A.IsMultiplicative) :
    A.derived hMult 0 = A := by ext x y <;> simp
/-- `(n + 1)`-st derived algebra as the composition twist of `A.derived hMult n` by its `homEnd`. -/
theorem derived_succ (A : HomPreMalcevAlgebra R M) (hMult : A.IsMultiplicative) (n : ℕ) :
    A.derived hMult (n + 1) =
      (A.derived hMult n).compTwist (A.derived_isMultiplicative hMult n).homEnd := by
  have hexp : 2 ^ n + (2 ^ n - 1) = 2 ^ (n + 1) - 1 := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow; rw [pow_succ]; omega
  ext x y
  · simp only [derived_twist, compTwist_twist, IsMultiplicative.homEnd_toLinearMap,
      ← Module.End.mul_eq_comp, ← pow_add, pow_succ]; congr 2; omega
  · simp only [derived_mul_apply, compTwist_mul_apply, IsMultiplicative.homEnd_apply, derived_twist]
    rw [← hexp, pow_add, Module.End.mul_eq_comp, LinearMap.comp_apply]
end CompTwistAndDerived
end HomPreMalcevAlgebra
section PreMalcevTwist
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (P : PreMalcevAlgebra R M)
  (α : HomPreMalcevHom P.toHomPreMalcevAlgebra P.toHomPreMalcevAlgebra)
/-- Yau-type twisting `(M, ·_α, α)` of a classical pre-Malcev algebra `P` by an endomorphism `α`. -/
def PreMalcevAlgebra.twist : HomPreMalcevAlgebra R M := P.toHomPreMalcevAlgebra.compTwist α
@[simp, grind =] theorem PreMalcevAlgebra.twist_mul_apply (x y : M) :
    (P.twist α).mul x y = α (P.mul x y) := by rfl
@[simp, grind =] theorem PreMalcevAlgebra.twist_twist : (P.twist α).twist = α.toLinearMap := by rfl
/-- Twisting a classical pre-Malcev algebra by an endomorphism yields a multiplicative algebra. -/
theorem PreMalcevAlgebra.twist_isMultiplicative : (P.twist α).IsMultiplicative :=
  HomPreMalcevAlgebra.IsMultiplicative.compTwist (fun _ _ ↦ rfl) α
end PreMalcevTwist
section CompTwistMorphisms
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (A : HomPreMalcevAlgebra R M) (γ : HomPreMalcevHom A A) (P' : PreMalcevAlgebra R N)
  (α' : HomPreMalcevHom P'.toHomPreMalcevAlgebra P'.toHomPreMalcevAlgebra) (f : M →ₗ[R] N)
/-- Product preservation and `f ∘ γ = α' ∘ f` give a weak morphism `A.compTwist γ → P'.twist α'`. -/
theorem compTwist_isWeakHom (hf_mul : ∀ x y : M, P'.mul (f x) (f y) = f (A.mul x y))
    (hf_intertwine : f ∘ₗ γ.toLinearMap = α'.toLinearMap ∘ₗ f) :
    IsWeakHom (A.compTwist γ) (P'.twist α') f := by
  rw [isWeakHom_iff]; intro x y; have hint := LinearMap.congr_fun hf_intertwine (A.mul x y)
  simp only [LinearMap.comp_apply, HomPreMalcevHom.toLinearMap_apply] at hint
  simp only [PreMalcevAlgebra.twist_mul_apply, HomPreMalcevAlgebra.compTwist_mul_apply, hf_mul,
    hint]
/-- Under `f ∘ (γ ∘ A.twist) = α' ∘ f` and `f ∘ γ = α' ∘ f`, `f` yields a `HomPreMalcevHom`. -/
def compTwistHom (hf_mul : ∀ x y : M, P'.mul (f x) (f y) = f (A.mul x y))
    (hf_intertwine : f ∘ₗ γ.toLinearMap = α'.toLinearMap ∘ₗ f)
    (hf_twist : f ∘ₗ (γ.toLinearMap ∘ₗ A.twist) = α'.toLinearMap ∘ₗ f) :
    HomPreMalcevHom (A.compTwist γ) (P'.twist α') where
  toLinearMap := f
  map_twist' := LinearMap.congr_fun hf_twist
  map_mul' := isWeakHom_iff.mp (compTwist_isWeakHom A γ P' α' f hf_mul hf_intertwine)
@[simp, grind =] theorem compTwistHom_apply
    (hf_mul : ∀ x y : M, P'.mul (f x) (f y) = f (A.mul x y))
    (hf_intertwine : f ∘ₗ γ.toLinearMap = α'.toLinearMap ∘ₗ f)
    (hf_twist : f ∘ₗ (γ.toLinearMap ∘ₗ A.twist) = α'.toLinearMap ∘ₗ f) (x : M) :
    compTwistHom A γ P' α' f hf_mul hf_intertwine hf_twist x = f x := by rfl
/-- When `A.twist = LinearMap.id`, `f ∘ γ = α' ∘ f` alone yields a `HomPreMalcevHom`. -/
def compTwistHomOfTwistEqId (hf_mul : ∀ x y : M, P'.mul (f x) (f y) = f (A.mul x y))
    (hf_intertwine : f ∘ₗ γ.toLinearMap = α'.toLinearMap ∘ₗ f) (hA : A.twist = LinearMap.id) :
    HomPreMalcevHom (A.compTwist γ) (P'.twist α') :=
  compTwistHom A γ P' α' f hf_mul hf_intertwine
    (by rw [hA, LinearMap.comp_id]; exact hf_intertwine)
@[simp, grind =] theorem compTwistHomOfTwistEqId_apply
    (hf_mul : ∀ x y : M, P'.mul (f x) (f y) = f (A.mul x y))
    (hf_intertwine : f ∘ₗ γ.toLinearMap = α'.toLinearMap ∘ₗ f) (hA : A.twist = LinearMap.id)
    (x : M) : compTwistHomOfTwistEqId A γ P' α' f hf_mul hf_intertwine hA x = f x := by rfl
end CompTwistMorphisms
/-- Scalar witness (`A.twist = (2 : K) • id`, `γ = id`, `α' = id`, `f = id`) showing
`f ∘ γ = α' ∘ f` does not imply `f ∘ (γ ∘ A.twist) = α' ∘ f` when `A.twist ≠ LinearMap.id`. -/
theorem compTwist_not_map_twist_counterexample (K : Type*) [Field K] [CharZero K] :
    ∃ (A : HomPreMalcevAlgebra K K) (γ : HomPreMalcevHom A A) (P' : PreMalcevAlgebra K K)
      (α' : HomPreMalcevHom P'.toHomPreMalcevAlgebra P'.toHomPreMalcevAlgebra) (f : K →ₗ[K] K),
      (∀ x y : K, P'.mul (f x) (f y) = f (A.mul x y)) ∧ f ∘ₗ γ.toLinearMap = α'.toLinearMap ∘ₗ f ∧
        IsWeakHom (A.compTwist γ) (P'.twist α') f ∧
        f ∘ₗ (A.compTwist γ).twist ≠ (P'.twist α').twist ∘ₗ f := by
  let A : HomPreMalcevAlgebra K K :=
    { mul := 0, twist := (2 : K) • LinearMap.id,
      hom_pre_malcev := fun _ _ _ _ ↦ by simp [hpmDefect_apply] }
  let P' : PreMalcevAlgebra K K := ⟨0, fun _ _ _ _ ↦ by simp⟩
  refine ⟨A, HomPreMalcevHom.id A, P', HomPreMalcevHom.id P'.toHomPreMalcevAlgebra, LinearMap.id,
    fun _ _ ↦ rfl, rfl, compTwist_isWeakHom A (HomPreMalcevHom.id A) P'
      (HomPreMalcevHom.id P'.toHomPreMalcevAlgebra) LinearMap.id (fun _ _ ↦ rfl) rfl, fun hEq ↦ ?_⟩
  have h1 := LinearMap.congr_fun hEq 1; simp [A, P'] at h1

/-! ### 5. Kupershmidt-Induced Hom-Pre-Malcev Algebras & Image Algebras -/

section KupershmidtInduced
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
  {A : _root_.HomBracketAlgebra R M} {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V}
  {T : V →ₗ[R] M}
/-- A Kupershmidt operator `T : V →ₗ[R] M` on `A` with respect to `(V, ϱ, β)` induces
`(V, kupershmidtMul ϱ T, β)` without requiring `A` to be multiplicative. -/
def kupershmidtHomPreMalcev (hRep : HomMalcev.IsRepresentation A ϱ β)
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) : HomPreMalcevAlgebra R V where
  mul := kupershmidtMul ϱ T
  twist := β
  hom_pre_malcev a b c d := by
    obtain ⟨hTβ, hTbr⟩ := HomMalcev.isKupershmidt_iff.mp hKup
    have hTβ_apply : ∀ v : V, T (β v) = A.twist (T v) := fun v ↦ (LinearMap.congr_fun hTβ v).symm
    have hMultV : ∀ u v : V, β (ϱ (T u) v) = ϱ (T (β u)) (β v) := fun u v ↦ by
      rw [← hRep.twist_apply (T u) v, hTβ_apply]
    have hTerm1 : ϱ (T (ϱ (T (β b)) (β c) - ϱ (T (β c)) (β b))) (β (ϱ (T a) d)) =
        ϱ (A.twist (A.bracket (T b) (T c))) (ϱ (A.twist (T a)) (β d)) := by
      rw [← hMultV b c, ← hMultV c b, ← map_sub β, hTβ_apply, ← hTbr b c, ← hRep.twist_apply]
    have hTerm2 : ϱ (T (ϱ (T (ϱ (T a) b - ϱ (T b) a)) (β c) -
        ϱ (T (β c)) (ϱ (T a) b - ϱ (T b) a))) (β (β d)) =
        ϱ (A.bracket (A.bracket (T a) (T b)) (A.twist (T c))) (β (β d)) := by
      rw [← hTbr (ϱ (T a) b - ϱ (T b) a) (β c), ← hTbr a b, hTβ_apply]
    simp only [hpmDefect_apply, HomAlgebra.commutator_apply, kupershmidtMul_apply]
    rw [hTerm1, hTerm2, ← hTbr a c]; simp only [hTβ_apply]
    rw [hRep.bracket_apply (T a) (T b) (T c) d, A.bracket_skew (T a) (T c), map_neg,
      LinearMap.neg_apply, map_neg]; abel
@[simp, grind =] theorem kupershmidtHomPreMalcev_mul (hRep : HomMalcev.IsRepresentation A ϱ β)
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    (kupershmidtHomPreMalcev hRep hKup).mul = kupershmidtMul ϱ T := by rfl
@[simp, grind =] theorem kupershmidtHomPreMalcev_twist (hRep : HomMalcev.IsRepresentation A ϱ β)
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    (kupershmidtHomPreMalcev hRep hKup).twist = β := by rfl
/-- `(V, kupershmidtMul ϱ T, β)` is multiplicative even when `A` is not multiplicative. -/
theorem kupershmidtHomPreMalcev_isMultiplicative (hRep : HomMalcev.IsRepresentation A ϱ β)
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    (kupershmidtHomPreMalcev hRep hKup).IsMultiplicative := by
  rw [HomPreMalcevAlgebra.isMultiplicative_iff]; intro a b
  have hTβ := LinearMap.congr_fun (HomMalcev.isKupershmidt_iff.mp hKup).1 a
  simp only [LinearMap.comp_apply] at hTβ
  simp only [kupershmidtHomPreMalcev_mul, kupershmidtHomPreMalcev_twist, kupershmidtMul_apply]
  rw [← hRep.twist_apply (T a) b, hTβ]
private lemma mk_eq_rangeRestrict (T : V →ₗ[R] M) (a : V) :
    (⟨T a, a, rfl⟩ : LinearMap.range T) = T.rangeRestrict a := rfl
private lemma symm_rangeRestrict (T : V →ₗ[R] M) (b : V) :
    T.quotKerEquivRange.symm (T.rangeRestrict b) = Submodule.Quotient.mk b :=
  T.quotKerEquivRange.symm_apply_eq.mpr rfl
/-- `LinearMap.range T` is closed under `A.bracket` for any Kupershmidt operator `T`. -/
theorem kupershmidtRange_bracket_mem (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    ∀ x ∈ LinearMap.range T, ∀ y ∈ LinearMap.range T, A.bracket x y ∈ LinearMap.range T := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact ⟨ϱ (T a) b - ϱ (T b) a, ((HomMalcev.isKupershmidt_iff.mp hKup).2 a b).symm⟩
/-- `LinearMap.range T` is closed under `A.twist` for any Kupershmidt operator `T`. -/
theorem kupershmidtRange_twist_mem (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    ∀ x ∈ LinearMap.range T, A.twist x ∈ LinearMap.range T := by
  rintro _ ⟨a, rfl⟩
  exact ⟨β a, (LinearMap.congr_fun (HomMalcev.isKupershmidt_iff.mp hKup).1 a).symm⟩
/-- Restricted `_root_.HomBracketAlgebra` on `LinearMap.range T`. -/
def kupershmidtRangeHomBracket (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    _root_.HomBracketAlgebra R (LinearMap.range T) :=
  A.restrict (LinearMap.range T) (kupershmidtRange_twist_mem hKup)
    (kupershmidtRange_bracket_mem hKup)
/-- Canonical inclusion `_root_.HomBracketHom` of `kupershmidtRangeHomBracket hKup` into `A`. -/
def kupershmidtRangeSubtypeHom (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    _root_.HomBracketHom (kupershmidtRangeHomBracket hKup) A :=
  A.subtypeHom (LinearMap.range T) (kupershmidtRange_twist_mem hKup)
    (kupershmidtRange_bracket_mem hKup)
/-- When `A` is Hom-Malcev, `kupershmidtRangeHomBracket hKup` is Hom-Malcev. -/
theorem kupershmidtRangeHomBracket_isHomMalcev [A.IsHomMalcev]
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    (kupershmidtRangeHomBracket hKup).IsHomMalcev :=
  _root_.HomBracketAlgebra.instIsHomMalcevRestrict A (LinearMap.range T)
    (kupershmidtRange_twist_mem hKup) (kupershmidtRange_bracket_mem hKup)
/-- When `A` is multiplicative, `kupershmidtRangeHomBracket hKup` is multiplicative. -/
theorem kupershmidtRangeHomBracket_isMultiplicative [A.IsMultiplicative]
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    (kupershmidtRangeHomBracket hKup).IsMultiplicative :=
  _root_.HomBracketAlgebra.instIsMultiplicativeRestrict A (LinearMap.range T)
    (kupershmidtRange_twist_mem hKup) (kupershmidtRange_bracket_mem hKup)
@[simp, grind =] theorem kupershmidtRangeSubtypeHom_toLinearMap
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    (kupershmidtRangeSubtypeHom hKup).toLinearMap = (LinearMap.range T).subtype := by rfl
@[simp, grind =] theorem kupershmidtRangeSubtypeHom_apply
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) (x : LinearMap.range T) :
    (kupershmidtRangeSubtypeHom hKup x : M) = x.1 := by rfl
/-- Restricted twisting endomorphism on `LinearMap.range T` induced by `A.twist`. -/
def kupershmidtRangeEnd (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    Module.End R (LinearMap.range T) :=
  (kupershmidtRangeHomBracket hKup).twist
@[simp, grind =] theorem kupershmidtRangeHomBracket_twist
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    (kupershmidtRangeHomBracket hKup).twist = kupershmidtRangeEnd hKup := by rfl
@[simp, grind =] theorem coe_kupershmidtRangeHomBracket_bracket
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) (x y : LinearMap.range T) :
    ((kupershmidtRangeHomBracket hKup).bracket x y : M) = A.bracket x.1 y.1 := by rfl
theorem kupershmidtRangeEnd_def (hKup : HomMalcev.IsKupershmidt A ϱ β T) (x : LinearMap.range T) :
    (kupershmidtRangeEnd hKup x : M) = A.twist x.1 := by rfl
@[simp, grind =] theorem kupershmidtRangeEnd_coe (hKup : HomMalcev.IsKupershmidt A ϱ β T)
    (x : LinearMap.range T) : (kupershmidtRangeEnd hKup x : M) = A.twist x.1 := by rfl
@[simp, grind =] theorem kupershmidtRangeEnd_rangeRestrict (hKup : HomMalcev.IsKupershmidt A ϱ β T)
    (v : V) : kupershmidtRangeEnd hKup (T.rangeRestrict v) = T.rangeRestrict (β v) := by
  ext; exact LinearMap.congr_fun (HomMalcev.isKupershmidt_iff.mp hKup).1 v
/-- Induced `R`-bilinear product on `LinearMap.range T` with `(T a) · (T b) = T (a · b)`. -/
noncomputable def kupershmidtRangeMul (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    LinearMap.range T →ₗ[R] LinearMap.range T →ₗ[R] LinearMap.range T where
  toFun x := ((LinearMap.ker T).liftQ (T.rangeRestrict ∘ₗ ϱ x.1) (by
      intro b hb; rw [LinearMap.mem_ker] at hb ⊢; rcases x with ⟨_, a, rfl⟩
      ext; change T (ϱ (T a) b) = 0; have hbr := (HomMalcev.isKupershmidt_iff.mp hKup).2 a b
      rw [hb, map_zero, map_sub, map_zero, LinearMap.zero_apply, map_zero, sub_zero] at hbr
      exact hbr.symm)) ∘ₗ T.quotKerEquivRange.symm.toLinearMap
  map_add' _ _ := by
    ext ⟨_, b, rfl⟩; simp only [mk_eq_rangeRestrict, LinearMap.add_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, symm_rangeRestrict, Submodule.liftQ_apply, map_add, AddMemClass.coe_add]
  map_smul' _ _ := by
    ext ⟨_, b, rfl⟩; simp only [mk_eq_rangeRestrict, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, RingHom.id_apply, symm_rangeRestrict, Submodule.liftQ_apply,
      SetLike.val_smul, map_smul]
theorem kupershmidtRangeMul_def (hKup : HomMalcev.IsKupershmidt A ϱ β T) (a b : V) :
    kupershmidtRangeMul hKup (T.rangeRestrict a) (T.rangeRestrict b) =
      T.rangeRestrict (kupershmidtMul ϱ T a b) := by
  simp only [kupershmidtRangeMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearEquiv.coe_coe, symm_rangeRestrict, Submodule.liftQ_apply, kupershmidtMul_apply]; rfl
@[simp, grind =] theorem kupershmidtRangeMul_rangeRestrict (hKup : HomMalcev.IsKupershmidt A ϱ β T)
    (a b : V) : kupershmidtRangeMul hKup (T.rangeRestrict a) (T.rangeRestrict b) =
      T.rangeRestrict (kupershmidtMul ϱ T a b) := kupershmidtRangeMul_def hKup a b
theorem kupershmidtRangeMul_coe_mk (hKup : HomMalcev.IsKupershmidt A ϱ β T) (a b : V)
    (ha : T a ∈ LinearMap.range T) (hb : T b ∈ LinearMap.range T) :
    (kupershmidtRangeMul hKup ⟨T a, ha⟩ ⟨T b, hb⟩ : M) = T (kupershmidtMul ϱ T a b) := by
  rw [show (⟨T a, ha⟩ : LinearMap.range T) = T.rangeRestrict a from Subtype.ext rfl,
    show (⟨T b, hb⟩ : LinearMap.range T) = T.rangeRestrict b from Subtype.ext rfl,
    kupershmidtRangeMul_rangeRestrict]; rfl
/-- Hom-pre-Malcev algebra on `LinearMap.range T` with `(T a) · (T b) = T (a · b)`. -/
noncomputable def kupershmidtRangeHomPreMalcev (hRep : HomMalcev.IsRepresentation A ϱ β)
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) : HomPreMalcevAlgebra R (LinearMap.range T) where
  mul := kupershmidtRangeMul hKup
  twist := kupershmidtRangeEnd hKup
  hom_pre_malcev := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ ⟨_, c, rfl⟩ ⟨_, d, rfl⟩
    simp only [mk_eq_rangeRestrict, hpmDefect_apply, HomAlgebra.commutator_apply,
      kupershmidtRangeEnd_rangeRestrict, kupershmidtRangeMul_rangeRestrict,
      ← map_sub T.rangeRestrict, ← map_add T.rangeRestrict]
    have hv := (kupershmidtHomPreMalcev hRep hKup).hom_pre_malcev a b c d
    simp only [hpmDefect_apply, HomAlgebra.commutator_apply, kupershmidtHomPreMalcev_mul,
      kupershmidtHomPreMalcev_twist] at hv; rw [hv, map_zero]
@[simp, grind =] theorem kupershmidtRangeHomPreMalcev_mul (hRep : HomMalcev.IsRepresentation A ϱ β)
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    (kupershmidtRangeHomPreMalcev hRep hKup).mul = kupershmidtRangeMul hKup := by rfl
@[simp, grind =] theorem kupershmidtRangeHomPreMalcev_twist
    (hRep : HomMalcev.IsRepresentation A ϱ β) (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    (kupershmidtRangeHomPreMalcev hRep hKup).twist = kupershmidtRangeEnd hKup := by rfl
/-- The range Hom-pre-Malcev algebra `kupershmidtRangeHomPreMalcev hRep hKup` is multiplicative. -/
theorem kupershmidtRangeHomPreMalcev_isMultiplicative (hRep : HomMalcev.IsRepresentation A ϱ β)
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    (kupershmidtRangeHomPreMalcev hRep hKup).IsMultiplicative := by
  rw [HomPreMalcevAlgebra.isMultiplicative_iff]; rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
  simp only [mk_eq_rangeRestrict, kupershmidtRangeHomPreMalcev_mul,
    kupershmidtRangeHomPreMalcev_twist, kupershmidtRangeMul_rangeRestrict,
    kupershmidtRangeEnd_rangeRestrict]
  exact congrArg T.rangeRestrict (HomPreMalcevAlgebra.isMultiplicative_iff.mp
    (kupershmidtHomPreMalcev_isMultiplicative hRep hKup) a b)
/-- The commutator of `kupershmidtRangeHomPreMalcev` coincides with the restricted bracket. -/
theorem kupershmidtRangeHomPreMalcev_commutator_eq_bracket
    (hRep : HomMalcev.IsRepresentation A ϱ β) (hKup : HomMalcev.IsKupershmidt A ϱ β T)
    (x y : LinearMap.range T) :
    (kupershmidtRangeHomPreMalcev hRep hKup).toHomAlgebra.commutator x y =
      (kupershmidtRangeHomBracket hKup).bracket x y := by
  rcases x with ⟨_, a, rfl⟩; rcases y with ⟨_, b, rfl⟩
  rw [HomAlgebra.commutator_apply, mk_eq_rangeRestrict, mk_eq_rangeRestrict]
  simp only [kupershmidtRangeHomPreMalcev_mul, kupershmidtRangeMul_rangeRestrict,
    kupershmidtMul_apply]; ext; change T (ϱ (T a) b) - T (ϱ (T b) a) = A.bracket (T a) (T b)
  rw [← map_sub, ← (HomMalcev.isKupershmidt_iff.mp hKup).2 a b]
/-- Canonical surjective morphism `a ↦ ⟨T a, a, rfl⟩` onto `kupershmidtRangeHomPreMalcev`. -/
noncomputable def kupershmidtRangeHom (hRep : HomMalcev.IsRepresentation A ϱ β)
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    HomPreMalcevHom (kupershmidtHomPreMalcev hRep hKup)
      (kupershmidtRangeHomPreMalcev hRep hKup) where
  toLinearMap := T.rangeRestrict
  map_twist' a := (kupershmidtRangeEnd_rangeRestrict hKup a).symm
  map_mul' := kupershmidtRangeMul_rangeRestrict hKup
@[simp, grind =] theorem kupershmidtRangeHom_toLinearMap (hRep : HomMalcev.IsRepresentation A ϱ β)
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    (kupershmidtRangeHom hRep hKup).toLinearMap = T.rangeRestrict := by rfl
@[simp, grind =] theorem kupershmidtRangeHom_coe_apply (hRep : HomMalcev.IsRepresentation A ϱ β)
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) (a : V) :
    (kupershmidtRangeHom hRep hKup a : M) = T a := by rfl
end KupershmidtInduced
end HomPreMalcev

/-! ### 6. Hom-Pre-Alternative Totalization, Semidirect Products & Kupershmidt Splittings -/

namespace HomPreAlternative
namespace HomPreAlternativeAlgebra
section Polarized
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (A : HomPreAlternativeAlgebra R M)
/-- Characteristic-free polarized left Hom-alternative law `as_α(x, y, z) + as_α(y, x, z) = 0`. -/
theorem homAssociator_add_swap_left (x y z : M) :
    A.toHomAlgebra.homAssociator x y z + A.toHomAlgebra.homAssociator y x z = 0 := by
  have h := congrArg₂ (· + ·) (congrArg₂ (· + ·) (A.hom_pre_alt₁ x y z) (A.hom_pre_alt₁ y x z))
    (A.hom_pre_alt₃ x y z); simp only [add_zero, LinearMap.add_apply, map_add] at h
  simp only [HomAlgebra.homAssociator_apply, toHomAlgebra_mul, toHomAlgebra_twist, totalMul_apply,
    LinearMap.add_apply, map_add]; abel_nf at h ⊢; exact h
/-- Characteristic-free polarized right Hom-alternative law `as_α(y, x, z) + as_α(y, z, x) = 0`. -/
theorem homAssociator_add_swap_right (y x z : M) :
    A.toHomAlgebra.homAssociator y x z + A.toHomAlgebra.homAssociator y z x = 0 := by
  have h := congrArg₂ (· + ·) (congrArg₂ (· + ·) (A.hom_pre_alt₂ y z x) (A.hom_pre_alt₂ y x z))
    (A.hom_pre_alt₄ y x z); simp only [add_zero, LinearMap.add_apply, map_add] at h
  simp only [HomAlgebra.homAssociator_apply, toHomAlgebra_mul, toHomAlgebra_twist, totalMul_apply,
    LinearMap.add_apply, map_add]; abel_nf at h ⊢; exact h
/-- Twice `as_α(x, x, y)` vanishes via `2 • hom_pre_alt₁ x x y + hom_pre_alt₃ x x y = 0`. -/
theorem two_nsmul_homAssociator_self_left (x y : M) :
    (2 : ℕ) • A.toHomAlgebra.homAssociator x x y = 0 := by
  rw [two_nsmul]; exact A.homAssociator_add_swap_left x x y
/-- Twice `as_α(y, x, x)` vanishes via `2 • hom_pre_alt₂ y x x + hom_pre_alt₄ y x x = 0`. -/
theorem two_nsmul_homAssociator_self_right (y x : M) :
    (2 : ℕ) • A.toHomAlgebra.homAssociator y x x = 0 := by
  rw [two_nsmul]; exact A.homAssociator_add_swap_right y x x
end Polarized
section Totalization
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
/-- On an additive-torsion-free module `M`, `x * y = x ≺ y + x ≻ y` defines a Hom-alternative
algebra without requiring multiplicativity. -/
def toHomAlternativeAlgebra [IsAddTorsionFree M] (A : HomPreAlternativeAlgebra R M) :
    HomAlternative.HomAlternativeAlgebra R M where
  toHomAlgebra := A.toHomAlgebra
  left_hom_alt x y := eq_of_nsmul_eq_nsmul_of_addCommute (by decide : (2 : ℕ) ≠ 0)
    (AddCommute.zero_right _) (by rw [A.two_nsmul_homAssociator_self_left, smul_zero])
  right_hom_alt x y := eq_of_nsmul_eq_nsmul_of_addCommute (by decide : (2 : ℕ) ≠ 0)
    (AddCommute.zero_right _) (by rw [A.two_nsmul_homAssociator_self_right, smul_zero])
@[simp, grind =] theorem toHomAlternativeAlgebra_mul [IsAddTorsionFree M]
    (A : HomPreAlternativeAlgebra R M) : A.toHomAlternativeAlgebra.mul = A.totalMul := by rfl
@[simp, grind =] theorem toHomAlternativeAlgebra_twist [IsAddTorsionFree M]
    (A : HomPreAlternativeAlgebra R M) : A.toHomAlternativeAlgebra.twist = A.twist := by rfl
/-- Multiplicativity of a Hom-pre-alternative algebra descends to `toHomAlternativeAlgebra`. -/
theorem IsMultiplicative.toHomAlternativeAlgebra [IsAddTorsionFree M]
    {A : HomPreAlternativeAlgebra R M} (hMult : A.IsMultiplicative) :
    A.toHomAlternativeAlgebra.IsMultiplicative := by
  rw [HomAlternative.HomAlternativeAlgebra.isMultiplicative_iff]
  obtain ⟨hprec, hsucc⟩ := isMultiplicative_iff.mp hMult
  intro x y; simp only [toHomAlternativeAlgebra_mul, toHomAlternativeAlgebra_twist, totalMul_apply,
    map_add, hprec, hsucc]
private lemma eq_zero_of_add_self [Invertible (2 : R)] {v : M} (h : v + v = 0) : v = 0 := by
  have h2 : (2 : R) • v = 0 := by rw [show (2 : R) = 1 + 1 by ring, add_smul, one_smul]; exact h
  rw [← one_smul R v, ← invOf_mul_self (2 : R), mul_smul, h2, smul_zero]
/-- When `(2 : R)` is invertible, `x * y = x ≺ y + x ≻ y` defines a Hom-alternative algebra. -/
def toHomAlternativeAlgebraOfInvertibleTwo [Invertible (2 : R)]
    (A : HomPreAlternativeAlgebra R M) : HomAlternative.HomAlternativeAlgebra R M where
  toHomAlgebra := A.toHomAlgebra
  left_hom_alt x y := eq_zero_of_add_self (R := R) (A.homAssociator_add_swap_left x x y)
  right_hom_alt x y := eq_zero_of_add_self (R := R) (A.homAssociator_add_swap_right y x x)
@[simp, grind =] theorem toHomAlternativeAlgebraOfInvertibleTwo_mul [Invertible (2 : R)]
    (A : HomPreAlternativeAlgebra R M) :
    A.toHomAlternativeAlgebraOfInvertibleTwo.mul = A.totalMul := by rfl
@[simp, grind =] theorem toHomAlternativeAlgebraOfInvertibleTwo_twist [Invertible (2 : R)]
    (A : HomPreAlternativeAlgebra R M) :
    A.toHomAlternativeAlgebraOfInvertibleTwo.twist = A.twist := by rfl
/-- Multiplicativity descends to `toHomAlternativeAlgebraOfInvertibleTwo`. -/
theorem IsMultiplicative.toHomAlternativeAlgebraOfInvertibleTwo [Invertible (2 : R)]
    {A : HomPreAlternativeAlgebra R M} (hMult : A.IsMultiplicative) :
    A.toHomAlternativeAlgebraOfInvertibleTwo.IsMultiplicative := by
  rw [HomAlternative.HomAlternativeAlgebra.isMultiplicative_iff]
  obtain ⟨hprec, hsucc⟩ := isMultiplicative_iff.mp hMult
  intro x y; simp only [toHomAlternativeAlgebraOfInvertibleTwo_mul,
    toHomAlternativeAlgebraOfInvertibleTwo_twist, totalMul_apply, map_add, hprec, hsucc]
end Totalization
end HomPreAlternativeAlgebra
end HomPreAlternative
namespace HomAlternative
section SemidirectMul
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
  (A : HomAlternativeAlgebra R M) (l r : M →ₗ[R] Module.End R V)
/-- Semidirect-product multiplication `(x, a) ⋆ (y, b) = (x * y, l(x) b + r(y) a)` on `M × V`. -/
def semidirectMul : (M × V) →ₗ[R] (M × V) →ₗ[R] (M × V) :=
  LinearMap.mk₂ R (fun p q ↦ (A.mul p.1 q.1, l p.1 q.2 + r q.1 p.2))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp; abel))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp [smul_add]))
    (fun p q₁ q₂ ↦ Prod.ext (map_add (A.mul p.1) q₁.1 q₂.1) (by simp; abel))
    (fun s p q ↦ Prod.ext (map_smul (A.mul p.1) s q.1) (by simp [smul_add]))
theorem semidirectMul_def (p q : M × V) :
    semidirectMul A l r p q = (A.mul p.1 q.1, l p.1 q.2 + r q.1 p.2) := by rfl
@[simp, grind =] theorem semidirectMul_apply (p q : M × V) :
    semidirectMul A l r p q = (A.mul p.1 q.1, l p.1 q.2 + r q.1 p.2) := by rfl
end SemidirectMul
section SemidirectHom
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
  (A : HomAlternativeAlgebra R M) (β : Module.End R V)
/-- Semidirect-product twisting map `(x, a) ↦ (α x, β a)` on `M × V`. -/
def semidirectHom : Module.End R (M × V) := A.twist.prodMap β
theorem semidirectHom_def : semidirectHom A β = A.twist.prodMap β := by rfl
@[simp, grind =] theorem semidirectHom_apply (p : M × V) :
    semidirectHom A β p = (A.twist p.1, β p.2) := by rfl
end SemidirectHom
section Semidirect
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
  (A : HomAlternativeAlgebra R M) (l r : M →ₗ[R] Module.End R V) (β : Module.End R V)
/-- Underlying `HomAlgebra` `(M × V, semidirectMul A l r, semidirectHom A β)`. -/
def semidirectHomAlgebra : HomAlgebra R (M × V) where
  mul := semidirectMul A l r
  twist := semidirectHom A β
@[simp, grind =] theorem semidirectHomAlgebra_mul :
    (semidirectHomAlgebra A l r β).mul = semidirectMul A l r := by rfl
@[simp, grind =] theorem semidirectHomAlgebra_twist :
    (semidirectHomAlgebra A l r β).twist = semidirectHom A β := by rfl
private lemma semidirect_assoc_snd (p q s : M × V) :
    ((semidirectHomAlgebra A l r β).homAssociator p q s).2 =
      l (A.mul p.1 q.1) (β s.2) + r (A.twist s.1) (l p.1 q.2 + r q.1 p.2) -
        (l (A.twist p.1) (l q.1 s.2 + r s.1 q.2) + r (A.mul q.1 s.1) (β p.2)) := rfl
/-- Characteristic-free semidirect-product characterization of `HomAlternative.IsBimodule`. -/
theorem isBimodule_iff_semidirect : IsBimodule A l r β ↔
    (∀ p q : M × V, (semidirectHomAlgebra A l r β).homAssociator p p q = 0) ∧
      ∀ p q : M × V, (semidirectHomAlgebra A l r β).homAssociator q p p = 0 := by
  rw [isBimodule_iff]; constructor
  · rintro ⟨hl, hr, hrl, hlr⟩
    refine ⟨fun ⟨x, a⟩ ⟨y, b⟩ ↦ Prod.ext (A.left_hom_alt x y) ?_,
      fun ⟨x, a⟩ ⟨y, b⟩ ↦ Prod.ext (A.right_hom_alt x y) ?_⟩
    · have h1 := LinearMap.congr_fun (hl x) b; have h3 := LinearMap.congr_fun (hrl x y) a
      simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h1 h3
      simp only [semidirect_assoc_snd, Prod.snd_zero, map_add, h1]
      rw [← sub_eq_zero] at h3; abel_nf at h3 ⊢; exact h3
    · have h2 := LinearMap.congr_fun (hr x) b; have h4 := LinearMap.congr_fun (hlr x y) a
      simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h2 h4
      simp only [semidirect_assoc_snd, Prod.snd_zero, map_add, h2]
      rw [← sub_eq_zero] at h4; abel_nf at h4 ⊢; exact h4
  · rintro ⟨hleft, hright⟩
    refine ⟨fun x ↦ LinearMap.ext fun b ↦ ?_, fun x ↦ LinearMap.ext fun b ↦ ?_,
      fun x y ↦ LinearMap.ext fun a ↦ ?_, fun x y ↦ LinearMap.ext fun a ↦ ?_⟩
    · simpa only [semidirect_assoc_snd, Prod.snd_zero, map_zero, add_zero, sub_eq_zero,
        LinearMap.comp_apply] using congrArg Prod.snd (hleft (x, 0) (0, b))
    · have h := congrArg Prod.snd (hright (x, 0) (0, b))
      simp only [semidirect_assoc_snd, Prod.snd_zero, map_zero, LinearMap.zero_apply, zero_add,
        sub_eq_zero] at h; exact h.symm
    · have h := congrArg Prod.snd (hleft (x, a) (y, 0))
      simp only [semidirect_assoc_snd, Prod.snd_zero, map_zero, zero_add, map_add] at h
      simp only [LinearMap.sub_apply, LinearMap.comp_apply]; rw [← sub_eq_zero]; abel_nf at h ⊢
      exact h
    · have h := congrArg Prod.snd (hright (x, a) (y, 0))
      simp only [semidirect_assoc_snd, Prod.snd_zero, map_zero, add_zero, map_add] at h
      simp only [LinearMap.sub_apply, LinearMap.comp_apply]; rw [← sub_eq_zero]; abel_nf at h ⊢
      exact h
end Semidirect
section SemidirectAlg
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
/-- Semidirect-product Hom-alternative algebra `A ⋉ V` associated to a bimodule `(V, l, r, β)`. -/
def semidirect (A : HomAlternativeAlgebra R M) {l r : M →ₗ[R] Module.End R V}
    {β : Module.End R V} (hBim : IsBimodule A l r β) : HomAlternativeAlgebra R (M × V) where
  toHomAlgebra := semidirectHomAlgebra A l r β
  left_hom_alt := ((isBimodule_iff_semidirect A l r β).mp hBim).1
  right_hom_alt := ((isBimodule_iff_semidirect A l r β).mp hBim).2
@[simp, grind =] theorem semidirect_mul (A : HomAlternativeAlgebra R M)
    {l r : M →ₗ[R] Module.End R V} {β : Module.End R V} (hBim : IsBimodule A l r β) :
    (semidirect A hBim).mul = semidirectMul A l r := by rfl
@[simp, grind =] theorem semidirect_twist (A : HomAlternativeAlgebra R M)
    {l r : M →ₗ[R] Module.End R V} {β : Module.End R V} (hBim : IsBimodule A l r β) :
    (semidirect A hBim).twist = semidirectHom A β := by rfl
/-- Over multiplicative `A`, `(V, l, r, β)` is a multiplicative bimodule iff `semidirectHomAlgebra`
is a multiplicative Hom-alternative algebra. -/
theorem isMultiplicativeBimodule_iff_semidirect {A : HomAlternativeAlgebra R M}
    (hA : A.IsMultiplicative) (l r : M →ₗ[R] Module.End R V) (β : Module.End R V) :
    IsMultiplicativeBimodule A l r β ↔
      ((∀ p q : M × V, (semidirectHomAlgebra A l r β).homAssociator p p q = 0) ∧
        ∀ p q : M × V, (semidirectHomAlgebra A l r β).homAssociator q p p = 0) ∧
        (semidirectHomAlgebra A l r β).IsMultiplicative := by
  rw [isMultiplicativeBimodule_iff, isBimodule_iff_semidirect]
  refine and_congr_right fun _ ↦ ?_; rw [HomAlgebra.isMultiplicative_iff]; constructor
  · rintro ⟨hβl, hβr⟩ ⟨x, a⟩ ⟨y, b⟩
    refine Prod.ext (HomAlternativeAlgebra.isMultiplicative_iff.mp hA x y) ?_
    have hl := LinearMap.congr_fun (hβl x) b; have hr := LinearMap.congr_fun (hβr y) a
    simp only [LinearMap.comp_apply] at hl hr
    simp only [semidirectHomAlgebra_mul, semidirectHomAlgebra_twist, semidirectMul_apply,
      semidirectHom_apply, map_add, hl, hr]
  · intro hMult; refine ⟨fun x ↦ LinearMap.ext fun b ↦ ?_, fun y ↦ LinearMap.ext fun a ↦ ?_⟩
    · simpa only [semidirectHomAlgebra_mul, semidirectHomAlgebra_twist, semidirectMul_apply,
        semidirectHom_apply, map_zero, LinearMap.zero_apply, add_zero, LinearMap.comp_apply] using
        congrArg Prod.snd (hMult (x, 0) (0, b))
    · simpa only [semidirectHomAlgebra_mul, semidirectHomAlgebra_twist, semidirectMul_apply,
        semidirectHom_apply, map_zero, LinearMap.zero_apply, zero_add, LinearMap.comp_apply] using
        congrArg Prod.snd (hMult (0, a) (y, 0))
/-- Polarized left bimodule identity `l (x * y + y * x) ∘ₗ β = l (α x) ∘ₗ l y + l (α y) ∘ₗ l x`. -/
theorem IsBimodule.mul_add_swap_left {A : HomAlternativeAlgebra R M}
    {l r : M →ₗ[R] Module.End R V} {β : Module.End R V} (hBim : IsBimodule A l r β) (x y : M) :
    l (A.mul x y + A.mul y x) ∘ₗ β = l (A.twist x) ∘ₗ l y + l (A.twist y) ∘ₗ l x := by
  have hl := (isBimodule_iff.mp hBim).1; ext c; have hxy := LinearMap.congr_fun (hl (x + y)) c
  have hx := LinearMap.congr_fun (hl x) c; have hy := LinearMap.congr_fun (hl y) c
  simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply] at hxy hx hy ⊢
  rw [hx, hy, ← sub_eq_zero] at hxy; rw [← sub_eq_zero]; abel_nf at hxy ⊢; exact hxy
/-- Polarized right bimodule identity `r (x * y + y * x) ∘ₗ β = r (α x) ∘ₗ r y + r (α y) ∘ₗ r x`. -/
theorem IsBimodule.mul_add_swap_right {A : HomAlternativeAlgebra R M}
    {l r : M →ₗ[R] Module.End R V} {β : Module.End R V} (hBim : IsBimodule A l r β) (x y : M) :
    r (A.mul x y + A.mul y x) ∘ₗ β = r (A.twist x) ∘ₗ r y + r (A.twist y) ∘ₗ r x := by
  have hr := (isBimodule_iff.mp hBim).2.1; ext c; have hxy := LinearMap.congr_fun (hr (x + y)) c
  have hx := LinearMap.congr_fun (hr x) c; have hy := LinearMap.congr_fun (hr y) c
  simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply] at hxy hx hy ⊢
  rw [hx, hy, ← sub_eq_zero] at hxy; rw [← sub_eq_zero]; abel_nf at hxy ⊢; exact hxy
end SemidirectAlg
section KupershmidtPreAlternative
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
  {A : HomAlternativeAlgebra R M} {l r : M →ₗ[R] Module.End R V} {β : Module.End R V}
  {T : V →ₗ[R] M}
private lemma kupershmidt_twist_apply (hKup : IsKupershmidt A l r β T) (v : V) :
    T (β v) = A.twist (T v) := (LinearMap.congr_fun (isKupershmidt_iff.mp hKup).1 v).symm
private lemma kupershmidt_prec_add_succ (hKup : IsKupershmidt A l r β T) (u v : V) :
    T (r (T v) u + l (T u) v) = A.mul (T u) (T v) := by
  rw [add_comm, ← (isKupershmidt_iff.mp hKup).2 u v]
/-- Kupershmidt-induced Hom-pre-alternative algebra `(V, r (T b) a, l (T a) b, β)`. -/
def kupershmidtHomPreAlternative (hBim : IsBimodule A l r β) (hKup : IsKupershmidt A l r β T) :
    HomPreAlternative.HomPreAlternativeAlgebra R V where
  prec := (r.comp T).flip
  succ := l.comp T
  twist := β
  hom_pre_alt₁ a b c := by
    have h := sub_eq_zero.mpr (LinearMap.congr_fun ((isBimodule_iff.mp hBim).2.2.1 (T a) (T c)) b)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h
    simp only [LinearMap.add_apply, LinearMap.flip_apply, LinearMap.comp_apply,
      kupershmidt_twist_apply hKup, kupershmidt_prec_add_succ hKup]; abel_nf at h ⊢; exact h
  hom_pre_alt₂ a b c := by
    have h := sub_eq_zero.mpr (LinearMap.congr_fun ((isBimodule_iff.mp hBim).2.2.2 (T c) (T a)) b)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h
    simp only [LinearMap.add_apply, LinearMap.flip_apply, LinearMap.comp_apply,
      kupershmidt_twist_apply hKup, kupershmidt_prec_add_succ hKup]; abel_nf at h ⊢; exact h
  hom_pre_alt₃ a b c := by
    have h := sub_eq_zero.mpr (LinearMap.congr_fun (hBim.mul_add_swap_left (T a) (T b)) c)
    simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply] at h
    simp only [LinearMap.add_apply, LinearMap.flip_apply, LinearMap.comp_apply,
      kupershmidt_twist_apply hKup, kupershmidt_prec_add_succ hKup]; abel_nf at h ⊢; exact h
  hom_pre_alt₄ a b c := by
    have h := sub_eq_zero.mpr (LinearMap.congr_fun (hBim.mul_add_swap_right (T b) (T c)) a).symm
    simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply] at h
    simp only [LinearMap.add_apply, LinearMap.flip_apply, LinearMap.comp_apply,
      kupershmidt_twist_apply hKup, kupershmidt_prec_add_succ hKup]; abel_nf at h ⊢; exact h
@[simp, grind =] theorem kupershmidtHomPreAlternative_prec_apply (hBim : IsBimodule A l r β)
    (hKup : IsKupershmidt A l r β T) (a b : V) :
    (kupershmidtHomPreAlternative hBim hKup).prec a b = r (T b) a := by rfl
@[simp, grind =] theorem kupershmidtHomPreAlternative_succ_apply (hBim : IsBimodule A l r β)
    (hKup : IsKupershmidt A l r β T) (a b : V) :
    (kupershmidtHomPreAlternative hBim hKup).succ a b = l (T a) b := by rfl
@[simp, grind =] theorem kupershmidtHomPreAlternative_twist (hBim : IsBimodule A l r β)
    (hKup : IsKupershmidt A l r β T) :
    (kupershmidtHomPreAlternative hBim hKup).twist = β := by rfl
@[simp, grind =] theorem kupershmidtHomPreAlternative_subAdjacentPreMalcevMul
    (hBim : IsBimodule A l r β) (hKup : IsKupershmidt A l r β T) :
    (kupershmidtHomPreAlternative hBim hKup).subAdjacentPreMalcevMul =
      HomPreMalcev.kupershmidtMul (l - r) T := by
  ext a b; simp only [HomPreAlternative.HomPreAlternativeAlgebra.subAdjacentPreMalcevMul_apply,
    kupershmidtHomPreAlternative_succ_apply, kupershmidtHomPreAlternative_prec_apply,
    HomPreMalcev.kupershmidtMul_apply, LinearMap.sub_apply]
/-- `T` intertwines `totalMul` of `kupershmidtHomPreAlternative` with `A.mul`. -/
theorem map_kupershmidtHomPreAlternative_totalMul (hBim : IsBimodule A l r β)
    (hKup : IsKupershmidt A l r β T) (a b : V) :
    T ((kupershmidtHomPreAlternative hBim hKup).totalMul a b) = A.mul (T a) (T b) :=
  kupershmidt_prec_add_succ hKup a b
/-- When `(V, l, r, β)` is multiplicative, `kupershmidtHomPreAlternative` is multiplicative. -/
theorem kupershmidtHomPreAlternative_isMultiplicative
    (hMultBim : IsMultiplicativeBimodule A l r β) (hKup : IsKupershmidt A l r β T) :
    (kupershmidtHomPreAlternative (isMultiplicativeBimodule_iff.mp hMultBim).1 hKup
      |>.IsMultiplicative) := by
  rw [HomPreAlternative.HomPreAlternativeAlgebra.isMultiplicative_iff]
  obtain ⟨_, hβl, hβr⟩ := isMultiplicativeBimodule_iff.mp hMultBim
  exact ⟨fun a b ↦ by simpa only [LinearMap.comp_apply, kupershmidtHomPreAlternative_prec_apply,
      kupershmidtHomPreAlternative_twist, (kupershmidt_twist_apply hKup _).symm] using
      LinearMap.congr_fun (hβr (T b)) a,
    fun a b ↦ by simpa only [LinearMap.comp_apply, kupershmidtHomPreAlternative_succ_apply,
      kupershmidtHomPreAlternative_twist, (kupershmidt_twist_apply hKup _).symm] using
      LinearMap.congr_fun (hβl (T a)) b⟩
end KupershmidtPreAlternative
section RegularBimodule
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
/-- Every Hom-alternative algebra `A` is a bimodule over itself via `(leftMul, rightMul, twist)`. -/
theorem HomAlternativeAlgebra.isBimodule_leftRightMul (A : HomAlternativeAlgebra R M) :
    IsBimodule A A.leftMul A.rightMul A.twist := by
  rw [isBimodule_iff]; refine ⟨fun x ↦ LinearMap.ext fun z ↦ sub_eq_zero.mp (A.left_hom_alt x z),
    fun x ↦ LinearMap.ext fun z ↦ (sub_eq_zero.mp (A.right_hom_alt x z)).symm,
    fun x y ↦ LinearMap.ext fun z ↦ ?_, fun x y ↦ LinearMap.ext fun z ↦ ?_⟩
  · have h := A.homAssociator_add_swap_left x z y; simp only [HomAlgebra.homAssociator_apply] at h
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, HomAlgebra.leftMul_apply,
      HomAlgebra.rightMul_apply]; rw [← sub_eq_zero]; abel_nf at h ⊢; exact h
  · have h := A.homAssociator_add_swap_right y x z; simp only [HomAlgebra.homAssociator_apply] at h
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, HomAlgebra.leftMul_apply,
      HomAlgebra.rightMul_apply]; rw [← sub_eq_zero]; abel_nf at h ⊢; exact h
/-- For multiplicative `A`, `(M, leftMul, rightMul, twist)` is a multiplicative bimodule. -/
theorem HomAlternativeAlgebra.IsMultiplicative.isMultiplicativeBimodule_leftRightMul
    {A : HomAlternativeAlgebra R M} (hMult : A.IsMultiplicative) :
    IsMultiplicativeBimodule A A.leftMul A.rightMul A.twist :=
  isMultiplicativeBimodule_iff.mpr ⟨A.isBimodule_leftRightMul,
    fun x ↦ LinearMap.ext fun z ↦ HomAlternativeAlgebra.isMultiplicative_iff.mp hMult x z,
    fun x ↦ LinearMap.ext fun z ↦ HomAlternativeAlgebra.isMultiplicative_iff.mp hMult z x⟩
end RegularBimodule
section RotaBaxterPreAlternative
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {A : HomAlternativeAlgebra R M} {R_op : Module.End R M}
/-- Rota–Baxter-induced Hom-pre-alternative algebra `(M, x * R_op y, R_op x * y, α)`. -/
def rotaBaxterHomPreAlternative (hRB : IsRotaBaxter A R_op) :
    HomPreAlternative.HomPreAlternativeAlgebra R M :=
  kupershmidtHomPreAlternative A.isBimodule_leftRightMul
    ((isKupershmidt_leftRightMul_iff_isRotaBaxter A R_op).mpr hRB)
@[simp, grind =] theorem rotaBaxterHomPreAlternative_prec_apply (hRB : IsRotaBaxter A R_op)
    (x y : M) : (rotaBaxterHomPreAlternative hRB).prec x y = A.mul x (R_op y) := by rfl
@[simp, grind =] theorem rotaBaxterHomPreAlternative_succ_apply (hRB : IsRotaBaxter A R_op)
    (x y : M) : (rotaBaxterHomPreAlternative hRB).succ x y = A.mul (R_op x) y := by rfl
@[simp, grind =] theorem rotaBaxterHomPreAlternative_twist (hRB : IsRotaBaxter A R_op) :
    (rotaBaxterHomPreAlternative hRB).twist = A.twist := by rfl
@[grind =] theorem rotaBaxterHomPreAlternative_subAdjacentPreMalcevMul_apply
    (hRB : IsRotaBaxter A R_op) (x y : M) :
    (rotaBaxterHomPreAlternative hRB).subAdjacentPreMalcevMul x y =
      A.mul (R_op x) y - A.mul y (R_op x) := by
  simp only [HomPreAlternative.HomPreAlternativeAlgebra.subAdjacentPreMalcevMul_apply,
    rotaBaxterHomPreAlternative_succ_apply, rotaBaxterHomPreAlternative_prec_apply]
/-- When `A` is multiplicative, `rotaBaxterHomPreAlternative hRB` is multiplicative. -/
theorem rotaBaxterHomPreAlternative_isMultiplicative (hMult : A.IsMultiplicative)
    (hRB : IsRotaBaxter A R_op) : (rotaBaxterHomPreAlternative hRB).IsMultiplicative :=
  kupershmidtHomPreAlternative_isMultiplicative hMult.isMultiplicativeBimodule_leftRightMul
    ((isKupershmidt_leftRightMul_iff_isRotaBaxter A R_op).mpr hRB)
end RotaBaxterPreAlternative
end HomAlternative
namespace HomPreAlternative
namespace HomPreAlternativeAlgebra
section ConverseBimodule
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [IsAddTorsionFree M]
private lemma eq_of_add_sub_twice {u v : M} (h : u - v + u - v = 0) : u = v := by
  have h2 : (2 : ℕ) • (u - v) = 0 := by rw [two_nsmul, ← h]; abel
  exact sub_eq_zero.mp <| eq_of_nsmul_eq_nsmul_of_addCommute (by decide : (2 : ℕ) ≠ 0)
    (AddCommute.zero_right _) (by rw [h2, smul_zero])
section ConvMain
variable (A : HomPreAlternativeAlgebra R M)
/-- Every Hom-pre-alternative algebra `A` on an additive-torsion-free module defines a bimodule
`(M, succ, prec.flip, twist)` over `A.toHomAlternativeAlgebra`. -/
theorem isBimodule_succ_prec :
    HomAlternative.IsBimodule A.toHomAlternativeAlgebra A.succ A.prec.flip A.twist := by
  rw [HomAlternative.isBimodule_iff]
  refine ⟨fun x ↦ LinearMap.ext fun z ↦ eq_of_add_sub_twice (A.hom_pre_alt₃ x x z),
    fun x ↦ LinearMap.ext fun z ↦ (eq_of_add_sub_twice (A.hom_pre_alt₄ z x x)).symm,
    fun x y ↦ LinearMap.ext fun z ↦ ?_, fun x y ↦ LinearMap.ext fun z ↦ ?_⟩
  · have h := A.hom_pre_alt₁ x z y
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      toHomAlternativeAlgebra_mul, toHomAlternativeAlgebra_twist, totalMul_def]
    rw [← sub_eq_zero]; abel_nf at h ⊢; exact h
  · have h := A.hom_pre_alt₂ y z x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      toHomAlternativeAlgebra_mul, toHomAlternativeAlgebra_twist, totalMul_def]
    rw [← sub_eq_zero]; abel_nf at h ⊢; exact h
/-- `LinearMap.id` is a Kupershmidt operator on `A.toHomAlternativeAlgebra`. -/
theorem isKupershmidt_id : HomAlternative.IsKupershmidt A.toHomAlternativeAlgebra A.succ
    A.prec.flip A.twist LinearMap.id := by
  rw [HomAlternative.isKupershmidt_iff]; refine ⟨rfl, fun a b ↦ ?_⟩
  simp only [toHomAlternativeAlgebra_mul, totalMul_apply, LinearMap.id_coe, id_eq,
    LinearMap.flip_apply, add_comm]
@[simp] theorem kupershmidtHomPreAlternative_succ_prec_id :
    HomAlternative.kupershmidtHomPreAlternative A.isBimodule_succ_prec A.isKupershmidt_id = A := by
  ext <;> rfl
end ConvMain
/-- Multiplicative `A` on torsion-free `M` gives a multiplicative bimodule `(succ, prec.flip)`. -/
theorem isMultiplicativeBimodule_succ_prec {A : HomPreAlternativeAlgebra R M}
    (hMult : A.IsMultiplicative) :
    HomAlternative.IsMultiplicativeBimodule A.toHomAlternativeAlgebra
      A.succ A.prec.flip A.twist := by
  rw [HomAlternative.isMultiplicativeBimodule_iff]
  obtain ⟨hprec, hsucc⟩ := isMultiplicative_iff.mp hMult
  exact ⟨A.isBimodule_succ_prec, fun x ↦ LinearMap.ext (hsucc x),
    fun x ↦ LinearMap.ext fun z ↦ hprec z x⟩
end ConverseBimodule
end HomPreAlternativeAlgebra
end HomPreAlternative
end Papers.arxiv_2205_03762
end
