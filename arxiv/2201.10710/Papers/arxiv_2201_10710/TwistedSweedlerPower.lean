module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihua Wang, Gongxiang Liu, Libin Li,
   "Invariants from the Sweedler power maps on integrals", arXiv:2201.10710v1,
   https://arxiv.org/abs/2201.10710, DOI: https://doi.org/10.1016/j.jalgebra.2022.05.022.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.HopfAlgebra.TwistedHopfAlgebra
public import Papers.arxiv_2201_10710.SweedlerPower

/-!
# Sweedler Power Maps on Left Integrals Under Drinfeld Twisting

This module formalizes the Drinfeld-twist formulas for iterated coproducts and Sweedler power maps
on left integrals from Section 3 (Lemma 3.3, Theorem 3.4, and Remark 3.5) of Wang–Liu–Li
(`arXiv:2201.10710v1`):

1. **Twist modular elements (`twistR`, `twistT`)**: invertible $R = \alpha(J^{-(1)}) J^{-(2)}$ and
   $T = J^{-(1)} \alpha(J^{-(2)})$, units (`twistRUnit`, `twistTUnit`), and `alphaAntipodeMap`.
2. **Lemma 3.3 (`twistedCoprod_iterComulMul_leftIntegral`,
   `twistedCoprodRev_iterComulMulRev_leftIntegral`)**: forward and reversed $(n-1)$-fold
   twisted-coproduct contraction identities on left integrals for $n \ge 2$.
3. **Theorem 3.4 & Remark 3.5 (`sweedlerPower_drinfeldTwistDeform_eq_twistT_mul`,
   `sweedlerPower_drinfeldTwistDeform_eq_qInvElem_mul`,
   `sweedlerPower_drinfeldTwistDeform_eq_of_isUnimodular`)**: $P_n^J(\Lambda) = T P_n(\Lambda) =
   Q_J^{-1} P_n(\Lambda) S(R) Q_J$, and $P_n^J(\Lambda) = P_n(\Lambda)$ when $A$ is unimodular.

## Main declarations

- `twistRAlgHom`, `twistTAlgHom`, `twistR`, `twistRUnit`, `twistT`, `twistTUnit`,
  `alphaAntipodeMap` (in `namespace Papers.«arxiv-2201.10710»`).
- `twistedCoprodIterRHS`, `twistedCoprodRevIterRHS`, `twistedCoprod_iterComulMul_leftIntegral`,
  `twistedCoprodRev_iterComulMulRev_leftIntegral`.
- `sweedlerPower_drinfeldTwistDeform_eq_twistT_mul`,
  `sweedlerPower_drinfeldTwistDeform_eq_qInvElem_mul`,
  `sweedlerPower_drinfeldTwistDeform_eq_of_isUnimodular`.

## Source correspondence

- `main.tex` (`arXiv:2201.10710v1`):
  - Section 3, Lemma 3.3 (`\label{prop1}`, lines 253–293): `twistR`, `twistT`, `twistRUnit`,
    `twistTUnit`, `twistedCoprod_iterComulMul_leftIntegral`,
    `twistedCoprodRev_iterComulMulRev_leftIntegral`.
  - Section 3, Theorem 3.4 (`\label{cor03}`, lines 296–339) and Remark 3.5 (lines 341–344):
    `sweedlerPower_drinfeldTwistDeform_eq_twistT_mul`,
    `sweedlerPower_drinfeldTwistDeform_eq_qInvElem_mul`,
    `sweedlerPower_drinfeldTwistDeform_eq_of_isUnimodular`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_10710

open Coalgebra HopfAlgebra TensorProduct

/-! ### 1. Twist modular elements $R$ and $T$ -/

section TwistElements

variable (k A : Type*) [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

/-- Left modular slice algebra homomorphism $x \otimes y \mapsto \alpha(x) \cdot y$. -/
noncomputable def twistRAlgHom : A ⊗[k] A →ₐ[k] A :=
  (Algebra.TensorProduct.lid k A).toAlgHom.comp
    (Algebra.TensorProduct.map (modularChar k A) (AlgHom.id k A))

/-- Right modular slice algebra homomorphism $x \otimes y \mapsto \alpha(y) \cdot x$. -/
noncomputable def twistTAlgHom : A ⊗[k] A →ₐ[k] A :=
  (Algebra.TensorProduct.rid k k A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k A) (modularChar k A))

/-- Linear contraction $x \otimes y \mapsto \alpha(x) \cdot S(y)$. -/
noncomputable def alphaAntipodeMap : A ⊗[k] A →ₗ[k] A :=
  (TensorProduct.lid k A).toLinearMap ∘ₗ
    TensorProduct.map (modularChar k A).toLinearMap (HopfAlgebra.antipode k)

variable {k A}

@[simp, grind =] theorem twistRAlgHom_tmul (x y : A) :
    twistRAlgHom k A (x ⊗ₜ[k] y) = modularChar k A x • y := rfl
@[simp, grind =] theorem twistTAlgHom_tmul (x y : A) :
    twistTAlgHom k A (x ⊗ₜ[k] y) = modularChar k A y • x := rfl
@[simp, grind =] theorem alphaAntipodeMap_tmul (x y : A) :
    alphaAntipodeMap k A (x ⊗ₜ[k] y) = modularChar k A x • HopfAlgebra.antipode k y := rfl

/-- `alphaAntipodeMap` factors as `antipode k` after `twistRAlgHom`. -/
theorem alphaAntipodeMap_eq_antipode_twistRAlgHom (z : A ⊗[k] A) :
    alphaAntipodeMap k A z = HopfAlgebra.antipode k (twistRAlgHom k A z) :=
  TensorProduct.inductionOn z (fun _ y ↦ (map_smul (HopfAlgebra.antipode k) _ y).symm)
    fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]

/-- The element $R = \alpha(J^{-(1)}) J^{-(2)} \in A$ from Lemma 3.3 of `arXiv:2201.10710v1`. -/
noncomputable def twistR (J : TwistCocycle k A) : A := twistRAlgHom k A J.val.inv
/-- The inverse $R^{-1} = \alpha(J^{(1)}) J^{(2)} \in A$ of `twistR J`. -/
noncomputable def twistRInv (J : TwistCocycle k A) : A := twistRAlgHom k A J.val.val
/-- Unit bundle for `twistR J` with inverse `twistRInv J`. -/
noncomputable def twistRUnit (J : TwistCocycle k A) : Aˣ :=
  Units.map (twistRAlgHom k A).toMonoidHom J.val⁻¹

@[simp, grind =] theorem val_twistRUnit (J : TwistCocycle k A) :
    (twistRUnit J : A) = twistR J := rfl
@[simp, grind =] theorem val_inv_twistRUnit (J : TwistCocycle k A) :
    (↑(twistRUnit J)⁻¹ : A) = twistRInv J := rfl
@[simp, grind =] theorem twistR_mul_twistRInv (J : TwistCocycle k A) :
    twistR J * twistRInv J = 1 := (twistRUnit J).val_inv
@[simp, grind =] theorem twistRInv_mul_twistR (J : TwistCocycle k A) :
    twistRInv J * twistR J = 1 := (twistRUnit J).inv_val
/-- `twistR J` is invertible in $A$. -/
theorem isUnit_twistR (J : TwistCocycle k A) : IsUnit (twistR J) := (twistRUnit J).isUnit

/-- When $A$ is unimodular, $R = \varepsilon(J^{-(1)}) J^{-(2)} = 1$. -/
@[simp] theorem twistR_eq_one_of_isUnimodular [Bialgebra.IsUnimodular k A]
    (J : TwistCocycle k A) : twistR J = 1 := by
  have hchar := (isUnimodular_iff_modularChar_eq_counitAlgHom (k := k) (H := A)).mp inferInstance
  have hmap (z : A ⊗[k] A) : twistRAlgHom k A z = (TensorProduct.lid k A).toLinearMap
      (TensorProduct.map (Coalgebra.counit (R := k)) LinearMap.id z) :=
    TensorProduct.inductionOn z (fun _ _ ↦ by simp [hchar])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  exact (hmap J.val.inv).trans J.counit_left_inv

/-- The element $T = J^{-(1)} \alpha(J^{-(2)}) \in A$ from Lemma 3.3 of `arXiv:2201.10710v1`. -/
noncomputable def twistT (J : TwistCocycle k A) : A := twistTAlgHom k A J.val.inv
/-- The inverse $T^{-1} = J^{(1)} \alpha(J^{(2)}) \in A$ of `twistT J`. -/
noncomputable def twistTInv (J : TwistCocycle k A) : A := twistTAlgHom k A J.val.val
/-- Unit bundle for `twistT J` with inverse `twistTInv J`. -/
noncomputable def twistTUnit (J : TwistCocycle k A) : Aˣ :=
  Units.map (twistTAlgHom k A).toMonoidHom J.val⁻¹

@[simp, grind =] theorem val_twistTUnit (J : TwistCocycle k A) :
    (twistTUnit J : A) = twistT J := rfl
@[simp, grind =] theorem val_inv_twistTUnit (J : TwistCocycle k A) :
    (↑(twistTUnit J)⁻¹ : A) = twistTInv J := rfl
@[simp, grind =] theorem twistT_mul_twistTInv (J : TwistCocycle k A) :
    twistT J * twistTInv J = 1 := (twistTUnit J).val_inv
@[simp, grind =] theorem twistTInv_mul_twistT (J : TwistCocycle k A) :
    twistTInv J * twistT J = 1 := (twistTUnit J).inv_val
/-- `twistT J` is invertible in $A$. -/
theorem isUnit_twistT (J : TwistCocycle k A) : IsUnit (twistT J) := (twistTUnit J).isUnit

/-- When $A$ is unimodular, $T = J^{-(1)} \varepsilon(J^{-(2)}) = 1$. -/
@[simp] theorem twistT_eq_one_of_isUnimodular [Bialgebra.IsUnimodular k A]
    (J : TwistCocycle k A) : twistT J = 1 := by
  have hchar := (isUnimodular_iff_modularChar_eq_counitAlgHom (k := k) (H := A)).mp inferInstance
  have hmap (z : A ⊗[k] A) : twistTAlgHom k A z = (TensorProduct.rid k A).toLinearMap
      (TensorProduct.map LinearMap.id (Coalgebra.counit (R := k)) z) :=
    TensorProduct.inductionOn z (fun _ _ ↦ by simp [hchar])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  exact (hmap J.val.inv).trans J.counit_right_inv

/-- Right-inverse relation $S(R) \cdot \alpha(J^{(1)}) S(J^{(2)}) = 1$ (proof of Lemma 3.3). -/
theorem antipode_twistR_mul_alpha_antipode_J (J : TwistCocycle k A) :
    HopfAlgebra.antipode k (twistR J) * alphaAntipodeMap k A J.val.val = 1 := by
  rw [alphaAntipodeMap_eq_antipode_twistRAlgHom, ← twistRInv,
    ← HopfAlgebra.antipode_mul_antidistrib, twistRInv_mul_twistR, HopfAlgebra.antipode_one]

/-- Left-inverse relation $\alpha(J^{(1)}) S(J^{(2)}) \cdot S(R) = 1$ (proof of Lemma 3.3). -/
theorem alpha_antipode_J_mul_antipode_twistR (J : TwistCocycle k A) :
    alphaAntipodeMap k A J.val.val * HopfAlgebra.antipode k (twistR J) = 1 := by
  rw [alphaAntipodeMap_eq_antipode_twistRAlgHom, ← twistRInv,
    ← HopfAlgebra.antipode_mul_antidistrib, twistR_mul_twistRInv, HopfAlgebra.antipode_one]

end TwistElements

/-! ### 2. Lemma 3.3: Twisted iterated coproduct identities on left integrals -/

section Lemma33

/-- Outer-factor swap $a \otimes (b \otimes c) \mapsto c \otimes (b \otimes a)$ on
$A \otimes_R (A \otimes_R A)$. -/
def flipTensor3 {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] :
    A ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  (TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ
    (TensorProduct.comm R (A ⊗[R] A) A).toLinearMap ∘ₗ
    (TensorProduct.assoc R A A A).symm.toLinearMap

@[simp, grind =] theorem flipTensor3_tmul {R A : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] (a b c : A) : flipTensor3 (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = c ⊗ₜ[R] (b ⊗ₜ[R] a) := rfl

private def flipTensor3AlgHom {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] :
    A ⊗[R] (A ⊗[R] A) →ₐ[R] A ⊗[R] (A ⊗[R] A) :=
  (Algebra.TensorProduct.map (AlgHom.id R A) (Algebra.TensorProduct.comm R A A).toAlgHom).comp <|
    (Algebra.TensorProduct.comm R (A ⊗[R] A) A).toAlgHom.comp
      (Algebra.TensorProduct.assoc R R R A A A).symm.toAlgHom

private lemma flipTensor3_eq_algHom {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (z : A ⊗[R] (A ⊗[R] A)) : flipTensor3 z = flipTensor3AlgHom z :=
  TensorProduct.inductionOn z
    (fun _ y ↦ TensorProduct.inductionOn y (fun _ _ ↦ rfl)
      fun _ _ h₁ h₂ ↦ by simp only [tmul_add, map_add, h₁, h₂])
    fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]

/-- Trilinear contraction kernel mapping `(j₁ ⊗ j₂)`, `(k₁ ⊗ k₂)`, and `l₁ ⊗ (l₂ ⊗ l₃)` to
`(uL * (l₁ * j₁)) ⊗ ((k₁ * l₂) * (F (j₂ * k₂ * l₃) * uR))`. -/
def coprodIterKernel {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (uL uR : A) (F : A →ₗ[R] A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] (A ⊗[R] A)) →ₗ[R] A ⊗[R] A :=
  TensorProduct.curry <| TensorProduct.curry <|
    (LinearMap.mul' R A).lTensor A ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
      TensorProduct.map
        (TensorProduct.map
          (LinearMap.mulLeft R uL ∘ₗ LinearMap.mul' R A ∘ₗ (TensorProduct.comm R A A).toLinearMap)
          (LinearMap.mul' R A) ∘ₗ (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap)
        (LinearMap.mulRight R uR ∘ₗ F ∘ₗ LinearMap.mul' R A) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R (A ⊗[R] A) A (A ⊗[R] A) A).toLinearMap ∘ₗ
      TensorProduct.map
        (TensorProduct.map LinearMap.id (LinearMap.mul' R A) ∘ₗ
          (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap)
        (TensorProduct.assoc R A A A).symm.toLinearMap

@[simp, grind =] theorem coprodIterKernel_tmul {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (uL uR : A) (F : A →ₗ[R] A) (j₁ j₂ k₁ k₂ l₁ l₂ l₃ : A) :
    coprodIterKernel uL uR F (j₁ ⊗ₜ[R] j₂) (k₁ ⊗ₜ[R] k₂) (l₁ ⊗ₜ[R] (l₂ ⊗ₜ[R] l₃)) =
      (uL * (l₁ * j₁)) ⊗ₜ[R] ((k₁ * l₂) * (F (j₂ * k₂ * l₃) * uR)) := rfl

private def quadLinear {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (uL uR : A) (G : A →ₗ[R] A) (a₂ : A) :
    A ⊗[R] (A ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] (A ⊗[R] A)) →ₗ[R] A ⊗[R] A :=
  TensorProduct.curry <| (LinearMap.mul' R A).lTensor A ∘ₗ
    (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
    TensorProduct.map
      (TensorProduct.map
        (LinearMap.mulLeft R uL ∘ₗ LinearMap.mul' R A ∘ₗ (TensorProduct.comm R A A).toLinearMap)
        (LinearMap.mulLeft R a₂) ∘ₗ (TensorProduct.assoc R A A A).symm.toLinearMap)
      (LinearMap.mulRight R uR ∘ₗ LinearMap.mul' R A ∘ₗ
        TensorProduct.map (LinearMap.mul' R A) (G ∘ₗ LinearMap.mul' R A) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R A (A ⊗[R] A) (A ⊗[R] A) (A ⊗[R] A)).toLinearMap

@[simp] private lemma quadLinear_tmul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (uL uR : A) (G : A →ₗ[R] A) (a₂ a₁ a₃ a₄ x₁ x₂ x₃ x₄ : A) :
    quadLinear uL uR G a₂ (a₁ ⊗ₜ[R] (a₃ ⊗ₜ[R] a₄)) ((x₁ ⊗ₜ[R] x₂) ⊗ₜ[R] (x₃ ⊗ₜ[R] x₄)) =
      (uL * (x₁ * a₁)) ⊗ₜ[R] ((a₂ * x₂) * (((a₃ * x₃) * G (a₄ * x₄)) * uR)) := rfl

private lemma quadLinear_mul_right {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (uL uR : A) (G : A →ₗ[R] A) (a₂ : A) (z : A ⊗[R] (A ⊗[R] A)) (u : A ⊗[R] A)
    (w : (A ⊗[R] A) ⊗[R] (A ⊗[R] A)) :
    quadLinear uL uR G a₂ z (((1 : A ⊗[R] A) ⊗ₜ[R] u) * w) =
      quadLinear uL uR G a₂ (z * ((1 : A) ⊗ₜ[R] u)) w := by
  refine TensorProduct.inductionOn z
    (fun a₁ a₃₄ ↦ TensorProduct.inductionOn a₃₄ (fun a₃ a₄ ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [tmul_add, add_mul, map_add, LinearMap.add_apply, h₁, h₂])
    fun _ _ h₁ h₂ ↦ by simp only [add_mul, map_add, LinearMap.add_apply, h₁, h₂]
  refine TensorProduct.inductionOn u (fun b₁ b₂ ↦ ?_)
    fun _ _ h₁ h₂ ↦ by simp only [tmul_add, add_mul, mul_add, map_add, LinearMap.add_apply, h₁, h₂]
  exact TensorProduct.inductionOn w
    (fun w₁ w₂ ↦ TensorProduct.inductionOn w₁ (fun x₁ x₂ ↦ TensorProduct.inductionOn w₂
      (fun x₃ x₄ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_assoc])
      fun _ _ h₁ h₂ ↦ by simp only [tmul_add, mul_add, map_add, h₁, h₂])
      fun _ _ h₁ h₂ ↦ by simp only [add_tmul, mul_add, map_add, h₁, h₂])
    fun _ _ h₁ h₂ ↦ by simp only [mul_add, map_add, h₁, h₂]

private lemma quadLinear_absorb_right {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (uL uR : A) (G : A →ₗ[R] A) (a₂ a₁ x₁ x₂ : A) (u v : A ⊗[R] A) :
    quadLinear uL uR G a₂ (a₁ ⊗ₜ[R] u) ((x₁ ⊗ₜ[R] x₂) ⊗ₜ[R] v) =
      quadLinear uL uR G a₂ (a₁ ⊗ₜ[R] (u * v)) ((x₁ ⊗ₜ[R] x₂) ⊗ₜ[R] (1 ⊗ₜ[R] 1)) :=
  TensorProduct.inductionOn u (fun u₁ u₂ ↦
    TensorProduct.inductionOn v (fun v₁ v₂ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul])
      fun _ _ h₁ h₂ ↦ by simp only [mul_add, tmul_add, map_add, LinearMap.add_apply, h₁, h₂])
    fun _ _ h₁ h₂ ↦ by simp only [add_mul, tmul_add, map_add, LinearMap.add_apply, h₁, h₂]

private lemma sum4_swap {α β γ δ M : Type*} [AddCommMonoid M]
    (s₁ : Finset α) (s₂ : Finset β) (s₃ : Finset γ) (s₄ : Finset δ) (f : α → β → γ → δ → M) :
    (∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, f a b c d) =
      ∑ c ∈ s₃, ∑ d ∈ s₄, ∑ a ∈ s₁, ∑ b ∈ s₂, f a b c d := by
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans <| Finset.sum_comm.trans ?_
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum4_congr_swap {α β γ δ M : Type*} [AddCommMonoid M]
    (s₁ : Finset α) (s₂ : Finset β) (s₃ : Finset γ) (s₄ : Finset δ)
    (f g : α → β → γ → δ → M) (h : ∀ a b c d, f a b c d = g a b c d) :
    (∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, f a b c d) =
      ∑ c ∈ s₃, ∑ d ∈ s₄, ∑ a ∈ s₁, ∑ b ∈ s₂, g a b c d := by
  simp_rw [h]; exact sum4_swap s₁ s₂ s₃ s₄ g

private def mulCoprodContract {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (uL uR : A) (F : A →ₗ[R] A) : (A ⊗[R] A) →ₗ[R] (A ⊗[R] (A ⊗[R] A)) →ₗ[R] A :=
  TensorProduct.curry <| LinearMap.mul' R A ∘ₗ TensorProduct.map
    (LinearMap.mul' R A ∘ₗ TensorProduct.map
      (LinearMap.mulLeft R uL ∘ₗ LinearMap.mul' R A ∘ₗ (TensorProduct.comm R A A).toLinearMap)
      LinearMap.id ∘ₗ (TensorProduct.assoc R A A A).symm.toLinearMap)
    (LinearMap.mulRight R uR ∘ₗ F ∘ₗ LinearMap.mul' R A) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R A A (A ⊗[R] A) A).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (TensorProduct.assoc R A A A).symm.toLinearMap

@[simp] private lemma mulCoprodContract_tmul {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (uL uR : A) (F : A →ₗ[R] A) (s₁ s₂ l₁ l₂ l₃ : A) :
    mulCoprodContract uL uR F (s₁ ⊗ₜ[R] s₂) (l₁ ⊗ₜ[R] (l₂ ⊗ₜ[R] l₃)) =
      ((uL * (l₁ * s₁)) * l₂) * (F (s₂ * l₃) * uR) := rfl

private lemma mul_coprodIterKernel_eq {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (uL uR : A) (F : A →ₗ[R] A) (z₁ z₂ : A ⊗[R] A) (w : A ⊗[R] (A ⊗[R] A)) :
    LinearMap.mul' R A (coprodIterKernel uL uR F z₁ z₂ w) =
      mulCoprodContract uL uR F (z₁ * z₂) w := by
  refine TensorProduct.inductionOn z₁ (fun j₁ j₂ ↦ ?_)
    fun _ _ h₁ h₂ ↦ by simp only [add_mul, map_add, LinearMap.add_apply, h₁, h₂]
  refine TensorProduct.inductionOn z₂ (fun k₁ k₂ ↦ ?_)
    fun _ _ h₁ h₂ ↦ by simp only [mul_add, map_add, LinearMap.add_apply, h₁, h₂]
  exact TensorProduct.inductionOn w
    (fun l₁ y ↦ TensorProduct.inductionOn y
      (fun l₂ l₃ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc])
      fun _ _ h₁ h₂ ↦ by simp only [tmul_add, map_add, h₁, h₂])
    fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

/-- Basis-free trilinear contraction mapping `(j₁ ⊗ j₂)`, `(k₁ ⊗ k₂)`, and `l₁ ⊗ (l₂ ⊗ l₃)` to
`(Q_J⁻¹ * l₁ * j₁) ⊗ (k₁ * l₂ * P_m(j₂ * k₂ * l₃) * S(R) * Q_J)`, giving the right-hand side of
**Lemma 3.3(1)** (`\label{prop1}`). -/
noncomputable def twistedCoprodIterRHS (J : TwistCocycle k A) (m : ℤ) :
    (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) →ₗ[k] (A ⊗[k] (A ⊗[k] A)) →ₗ[k] A ⊗[k] A :=
  coprodIterKernel J.qInvElem (HopfAlgebra.antipode k (twistR J) * J.qElem) (sweedlerPower k A m)

@[simp, grind =] theorem twistedCoprodIterRHS_tmul (J : TwistCocycle k A) (m : ℤ)
    (j₁ j₂ k₁ k₂ l₁ l₂ l₃ : A) :
    twistedCoprodIterRHS J m (j₁ ⊗ₜ[k] j₂) (k₁ ⊗ₜ[k] k₂) (l₁ ⊗ₜ[k] (l₂ ⊗ₜ[k] l₃)) =
      (J.qInvElem * l₁ * j₁) ⊗ₜ[k]
        (k₁ * l₂ * sweedlerPower k A m (j₂ * k₂ * l₃) *
          HopfAlgebra.antipode k (twistR J) * J.qElem) := by
  simp only [twistedCoprodIterRHS, coprodIterKernel_tmul, mul_assoc]

/-- Basis-free trilinear contraction mapping `(j₁ ⊗ j₂)`, `(k₁ ⊗ k₂)`, and `l₁ ⊗ (l₂ ⊗ l₃)` to
`(S⁻¹(Q_J⁻¹) * l₃ * j₂) ⊗ (k₂ * l₂ * S⁻¹(P_m(j₁ * k₁ * l₁)) * S⁻¹(T) * S⁻¹(Q_J))`, giving the
right-hand side of **Lemma 3.3(2)** (`\label{prop1}`). -/
noncomputable def twistedCoprodRevIterRHS (J : TwistCocycle k A) (m : ℤ) :
    (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) →ₗ[k] (A ⊗[k] (A ⊗[k] A)) →ₗ[k] A ⊗[k] A where
  toFun z₁ :=
    (LinearMap.compl₂
      (coprodIterKernel (invAntipode k A J.qInvElem)
        (invAntipode k A (twistT J) * invAntipode k A J.qElem)
        (invAntipode k A ∘ₗ sweedlerPower k A m)
        (TensorProduct.comm k A A z₁))
      flipTensor3).comp (TensorProduct.comm k A A).toLinearMap
  map_add' x₁ y₁ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [map_add, LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.add_apply]
  map_smul' r x₁ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [map_smul, LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.smul_apply,
      RingHom.id_apply]

@[simp, grind =] theorem twistedCoprodRevIterRHS_tmul (J : TwistCocycle k A) (m : ℤ)
    (j₁ j₂ k₁ k₂ l₁ l₂ l₃ : A) :
    twistedCoprodRevIterRHS J m (j₁ ⊗ₜ[k] j₂) (k₁ ⊗ₜ[k] k₂) (l₁ ⊗ₜ[k] (l₂ ⊗ₜ[k] l₃)) =
      (invAntipode k A J.qInvElem * l₃ * j₂) ⊗ₜ[k]
        (k₂ * l₂ * invAntipode k A (sweedlerPower k A m (j₁ * k₁ * l₁)) *
          invAntipode k A (twistT J) * invAntipode k A J.qElem) := by
  change coprodIterKernel (invAntipode k A J.qInvElem)
      (invAntipode k A (twistT J) * invAntipode k A J.qElem)
      (invAntipode k A ∘ₗ sweedlerPower k A m)
      (j₂ ⊗ₜ[k] j₁) (k₂ ⊗ₜ[k] k₁) (l₃ ⊗ₜ[k] (l₂ ⊗ₜ[k] l₁)) = _
  simp only [coprodIterKernel_tmul, LinearMap.comp_apply, mul_assoc]

omit [FiniteDimensional k A] in
private lemma inv_mul_comul_leftIntegral (J : TwistCocycle k A) {Λ : A}
    (hΛ : Λ ∈ TauCeti.leftIntegral k A) :
    J.val.inv * Coalgebra.comul (R := k) Λ =
      (J.qInvElem ⊗ₜ[k] (1 : A)) * Coalgebra.comul (R := k) Λ := by
  have hpure (z : A ⊗[k] A) : z * Coalgebra.comul (R := k) Λ =
      (twistQInvMap k A z ⊗ₜ[k] (1 : A)) * Coalgebra.comul (R := k) Λ :=
    TensorProduct.inductionOn z (fun x y ↦ by
      calc (x ⊗ₜ[k] y) * Coalgebra.comul (R := k) Λ
          = (x ⊗ₜ[k] (1 : A)) * (((1 : A) ⊗ₜ[k] y) * Coalgebra.comul (R := k) Λ) := by
            rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        _ = (twistQInvMap k A (x ⊗ₜ[k] y) ⊗ₜ[k] (1 : A)) * Coalgebra.comul (R := k) Λ := by
            rw [← leftIntegral_antipode_mul_comul hΛ y, ← mul_assoc,
              Algebra.TensorProduct.tmul_mul_tmul, one_mul, twistQInvMap_tmul])
      fun _ _ h₁ h₂ ↦ by simp only [add_mul, map_add, add_tmul, h₁, h₂]
  exact hpure J.val.inv

private lemma comul_leftIntegral_mul_val (J : TwistCocycle k A) {Λ : A}
    (hΛ : Λ ∈ TauCeti.leftIntegral k A) :
    Coalgebra.comul (R := k) Λ * J.val.val =
      Coalgebra.comul (R := k) Λ *
        ((1 : A) ⊗ₜ[k] (HopfAlgebra.antipode k (twistR J) * J.qElem)) := by
  let shiftMul : A ⊗[k] A →ₗ[k] A :=
    LinearMap.mul' k A ∘ₗ TensorProduct.map (modularShiftLeft k A) LinearMap.id
  have hpure (z : A ⊗[k] A) :
      Coalgebra.comul (R := k) Λ * z = Coalgebra.comul (R := k) Λ * ((1 : A) ⊗ₜ[k] shiftMul z) :=
    TensorProduct.inductionOn z (fun x y ↦ by
      calc Coalgebra.comul (R := k) Λ * (x ⊗ₜ[k] y)
          = (Coalgebra.comul (R := k) Λ * (x ⊗ₜ[k] (1 : A))) * ((1 : A) ⊗ₜ[k] y) := by
            rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        _ = Coalgebra.comul (R := k) Λ * ((1 : A) ⊗ₜ[k] shiftMul (x ⊗ₜ[k] y)) := by
            rw [leftIntegral_comul_mul_right hΛ x, mul_assoc,
              Algebra.TensorProduct.tmul_mul_tmul, mul_one]; rfl)
      fun _ _ h₁ h₂ ↦ by simp only [mul_add, map_add, tmul_add, h₁, h₂]
  have hLHS (z : A ⊗[k] A) : twistRAlgHom k A (((twistQMap k A).lTensor A)
      (Algebra.TensorProduct.assoc k k k A A A ((Coalgebra.comul (R := k)).rTensor A z))) =
      shiftMul z :=
    TensorProduct.inductionOn z (fun x y ↦ by
      classical
      dsimp [shiftMul]
      rw [modularShiftLeft_apply_sum (ℛ k x), ← (ℛ k x).eq, TensorProduct.sum_tmul, map_sum,
        map_sum, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp)
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  have hRHS (z : A ⊗[k] A) : twistRAlgHom k A ((HopfAlgebra.antipode k).lTensor A z) =
      HopfAlgebra.antipode k (twistRAlgHom k A z) :=
    TensorProduct.inductionOn z (fun _ y ↦ (map_smul (HopfAlgebra.antipode k) _ y).symm)
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  have haegn := congrArg (twistRAlgHom k A) J.comul_left_antipode_mul_eq
  rw [hLHS J.val.val, map_mul, hRHS J.val.inv, ← twistR, twistRAlgHom_tmul, map_one,
    one_smul] at haegn
  rw [hpure J.val.val, haegn]

omit [FiniteDimensional k A] in
private lemma inv_mul_comul_qInvElem (J : TwistCocycle k A) :
    J.val.inv * Coalgebra.comul (R := k) J.qInvElem =
      (LinearMap.mul' k (A ⊗[k] A) ∘ₗ
        TensorProduct.map (TensorProduct.mk k A A J.qInvElem)
          (Coalgebra.comul ∘ₗ HopfAlgebra.antipode k)) J.val.inv := by
  have hmul : (J.qInvElem ⊗ₜ[k] J.qInvElem) =
      (J.qInvElem ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] J.qInvElem) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  calc J.val.inv * Coalgebra.comul (R := k) J.qInvElem
      = (J.val.inv * J.val.val) * (J.qInvElem ⊗ₜ[k] J.qInvElem) *
          TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)
            (TensorProduct.comm k A A J.val.val) := by
        rw [J.comul_qInvElem, ← mul_assoc, ← mul_assoc]
    _ = (J.qInvElem ⊗ₜ[k] (1 : A)) * (((1 : A) ⊗ₜ[k] J.qInvElem) *
          TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)
            (TensorProduct.comm k A A J.val.val)) := by
        rw [J.val.inv_val, one_mul, hmul, mul_assoc]
    _ = _ := by
        rw [J.qInvElem_comm_antipode_eq]
        refine TensorProduct.inductionOn J.val.inv (fun c d ↦ ?_)
          fun _ _ h₁ h₂ ↦ by simp only [map_add, mul_add, h₁, h₂]
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.mk_apply,
          LinearMap.mul'_apply, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private lemma inv_mul_comul_leftIntegral_rev (J : TwistCocycle k A) {Λ : A}
    (hΛ : Λ ∈ TauCeti.leftIntegral k A) :
    J.val.inv * Coalgebra.comul (R := k) Λ =
      ((1 : A) ⊗ₜ[k] invAntipode k A J.qInvElem) * Coalgebra.comul (R := k) Λ := by
  have hpure (z : A ⊗[k] A) : z * Coalgebra.comul (R := k) Λ =
      ((1 : A) ⊗ₜ[k] invAntipode k A (twistQInvMap k A z)) * Coalgebra.comul (R := k) Λ :=
    TensorProduct.inductionOn z (fun x y ↦ by
      have hLR := leftIntegral_antipode_mul_comul hΛ (invAntipode k A x)
      rw [antipode_invAntipode] at hLR
      calc (x ⊗ₜ[k] y) * Coalgebra.comul (R := k) Λ
          = ((1 : A) ⊗ₜ[k] y) * ((x ⊗ₜ[k] (1 : A)) * Coalgebra.comul (R := k) Λ) := by
            rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        _ = ((1 : A) ⊗ₜ[k] invAntipode k A (twistQInvMap k A (x ⊗ₜ[k] y))) *
              Coalgebra.comul (R := k) Λ := by
            rw [hLR, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, twistQInvMap_tmul,
              invAntipode_mul, invAntipode_antipode])
      fun _ _ h₁ h₂ ↦ by simp only [add_mul, map_add, tmul_add, h₁, h₂]
  exact hpure J.val.inv

private lemma comul_leftIntegral_mul_val_rev (J : TwistCocycle k A) {Λ : A}
    (hΛ : Λ ∈ TauCeti.leftIntegral k A) :
    Coalgebra.comul (R := k) Λ * J.val.val =
      Coalgebra.comul (R := k) Λ *
        ((invAntipode k A (twistT J) * invAntipode k A J.qElem) ⊗ₜ[k] (1 : A)) := by
  let shiftRev : A ⊗[k] A →ₗ[k] A := LinearMap.mul' k A ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (invAntipode k A ∘ₗ (modularDaggerInv k A).toLinearMap)
  have hpure (z : A ⊗[k] A) :
      Coalgebra.comul (R := k) Λ * z = Coalgebra.comul (R := k) Λ * (shiftRev z ⊗ₜ[k] (1 : A)) :=
    TensorProduct.inductionOn z (fun x y ↦ by
      have hR := leftIntegral_comul_mul_right hΛ (invAntipode k A (modularDaggerInv k A y))
      rw [modularShiftLeft_invAntipode, modularDagger_modularDaggerInv] at hR
      calc Coalgebra.comul (R := k) Λ * (x ⊗ₜ[k] y)
          = (Coalgebra.comul (R := k) Λ * ((1 : A) ⊗ₜ[k] y)) * (x ⊗ₜ[k] (1 : A)) := by
            rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        _ = Coalgebra.comul (R := k) Λ * (shiftRev (x ⊗ₜ[k] y) ⊗ₜ[k] (1 : A)) := by
            rw [← hR, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl)
      fun _ _ h₁ h₂ ↦ by simp only [mul_add, map_add, add_tmul, h₁, h₂]
  let Θ : A ⊗[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] A :=
    (LinearMap.mul' k A ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ
      (invAntipode k A).lTensor A).rTensor A ∘ₗ (TensorProduct.assoc k A A A).symm.toLinearMap
  have hΘ (a b c : A) : Θ (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = (invAntipode k A b * a) ⊗ₜ[k] c := rfl
  have hcoc_iso : (Coalgebra.comul (R := k)).lTensor A J.val.val =
      Algebra.TensorProduct.assoc k k k A A A
        ((Coalgebra.comul (R := k)).rTensor A J.val.val * (J.val.val ⊗ₜ[k] (1 : A))) *
        ((1 : A) ⊗ₜ[k] J.val.inv) := by
    rw [J.cocycle, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, J.val.val_inv,
      ← Algebra.TensorProduct.one_def, mul_one]
  have hΘ_lhs (z : A ⊗[k] A) :
      twistTAlgHom k A (Θ ((Coalgebra.comul (R := k)).lTensor A z)) = shiftRev z :=
    TensorProduct.inductionOn z (fun x y ↦ by
      classical
      dsimp [shiftRev]
      rw [modularDaggerInv_apply_sum (ℛ k y), ← (ℛ k y).eq, TensorProduct.tmul_sum, map_sum,
        map_sum, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [hΘ])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  have hΘ_rmul (u : A ⊗[k] (A ⊗[k] A)) (w : A ⊗[k] A)
      (hu : Θ u = invAntipode k A J.qElem ⊗ₜ[k] (1 : A)) :
      Θ (u * ((1 : A) ⊗ₜ[k] w)) =
        (invAntipode k A).rTensor A w * (invAntipode k A J.qElem ⊗ₜ[k] (1 : A)) := by
    refine TensorProduct.inductionOn w (fun c d ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [tmul_add, mul_add, map_add, add_mul, h₁, h₂]
    have hstep (v : A ⊗[k] (A ⊗[k] A)) : Θ (v * ((1 : A) ⊗ₜ[k] (c ⊗ₜ[k] d))) =
        (invAntipode k A c ⊗ₜ[k] (1 : A)) * Θ v * ((1 : A) ⊗ₜ[k] d) :=
      TensorProduct.inductionOn v
        (fun x yz ↦ TensorProduct.inductionOn yz
          (fun y z ↦ by simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hΘ,
            invAntipode_mul, mul_assoc])
          fun _ _ h₁ h₂ ↦ by simp only [tmul_add, add_mul, mul_add, map_add, h₁, h₂])
        fun _ _ h₁ h₂ ↦ by simp only [add_mul, mul_add, map_add, h₁, h₂]
    rw [hstep u, hu]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, mul_one, one_mul]
  have hΘ_core (z₁ z₂ : A ⊗[k] A) :
      Θ (Algebra.TensorProduct.assoc k k k A A A
          ((Coalgebra.comul (R := k)).rTensor A z₁ * (z₂ ⊗ₜ[k] (1 : A)))) =
        invAntipode k A (twistQMap k A z₂) ⊗ₜ[k] (TensorProduct.lid k A).toLinearMap
          (TensorProduct.map (Coalgebra.counit (R := k)) LinearMap.id z₁) := by
    refine TensorProduct.inductionOn z₂ (fun p q ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [add_tmul, mul_add, map_add, h₁, h₂]
    refine TensorProduct.inductionOn z₁ (fun a b ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [map_add, add_mul, tmul_add, h₁, h₂]
    classical
    rw [LinearMap.rTensor_tmul, ← (ℛ k a).eq, TensorProduct.sum_tmul, Finset.sum_mul, map_sum,
      map_sum]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, Algebra.TensorProduct.assoc_tmul,
      hΘ, invAntipode_mul]
    have hsum : ∑ i ∈ (ℛ k a).index,
        invAntipode k A q * invAntipode k A ((ℛ k a).right i) * ((ℛ k a).left i * p) =
        Coalgebra.counit (R := k) a • (invAntipode k A q * p) := by
      have hc := mul_invAntipode_rTensor_comm_comul_apply (k := k) (H := A) a
      rw [← (ℛ k a).eq] at hc
      simp only [map_sum, TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
        Algebra.algebraMap_eq_smul_one] at hc
      calc ∑ i ∈ (ℛ k a).index,
            invAntipode k A q * invAntipode k A ((ℛ k a).right i) * ((ℛ k a).left i * p)
          = invAntipode k A q *
              (∑ i ∈ (ℛ k a).index, invAntipode k A ((ℛ k a).right i) * (ℛ k a).left i) * p := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        _ = Coalgebra.counit (R := k) a • (invAntipode k A q * p) := by
            rw [hc, mul_smul_comm, mul_one, smul_mul_assoc]
    rw [← TensorProduct.sum_tmul, hsum, smul_tmul, twistQMap_tmul, invAntipode_mul,
      invAntipode_antipode]; rfl
  have hcoreJ := hΘ_core J.val.val J.val.val; rw [J.counit_left, ← J.qElem_def] at hcoreJ
  have hT_rhs (z : A ⊗[k] A) :
      twistTAlgHom k A ((invAntipode k A).rTensor A z) = invAntipode k A (twistTAlgHom k A z) :=
    TensorProduct.inductionOn z (fun c _ ↦ (map_smul (invAntipode k A) _ c).symm)
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  have hId := congrArg (fun w ↦ twistTAlgHom k A (Θ w)) hcoc_iso
  rw [hΘ_lhs, hΘ_rmul _ _ hcoreJ, map_mul, hT_rhs, twistTAlgHom_tmul, map_one, one_smul] at hId
  rw [hpure J.val.val, hId]; rfl

private lemma comm_inv_mul_comm_comul_invAntipode_qInvElem (J : TwistCocycle k A) :
    TensorProduct.comm k A A J.val.inv *
        TensorProduct.comm k A A (Coalgebra.comul (R := k) (invAntipode k A J.qInvElem)) =
      (LinearMap.mul' k (A ⊗[k] A) ∘ₗ TensorProduct.map
        (TensorProduct.mk k A A (invAntipode k A J.qInvElem))
        ((TensorProduct.comm k A A).toLinearMap ∘ₗ Coalgebra.comul ∘ₗ invAntipode k A) ∘ₗ
        (TensorProduct.comm k A A).toLinearMap) J.val.inv := by
  let Sinv2 : A ⊗[k] A →ₗ[k] A ⊗[k] A := TensorProduct.map (invAntipode k A) (invAntipode k A)
  have hanti (u v : A ⊗[k] A) : Sinv2 (u * v) = Sinv2 v * Sinv2 u :=
    TensorProduct.inductionOn u (fun a₁ b₁ ↦ TensorProduct.inductionOn v
      (fun a₂ b₂ ↦ by simp [Sinv2, Algebra.TensorProduct.tmul_mul_tmul, invAntipode_mul])
      fun _ _ h₁ h₂ ↦ by simp only [mul_add, map_add, add_mul, h₁, h₂])
      fun _ _ h₁ h₂ ↦ by simp only [add_mul, map_add, mul_add, h₁, h₂]
  have hSinv2_S2 (w : A ⊗[k] A) :
      Sinv2 (TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) w) = w :=
    TensorProduct.inductionOn w (fun _ _ ↦ by simp [Sinv2])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  have hcomm_inv_val :
      TensorProduct.comm k A A J.val.inv * TensorProduct.comm k A A J.val.val = 1 := by
    change Algebra.TensorProduct.comm k A A J.val.inv *
      Algebra.TensorProduct.comm k A A J.val.val = 1
    rw [← map_mul, J.val.inv_val, map_one]
  have hcomul_Sinv : TensorProduct.comm k A A
      (Coalgebra.comul (R := k) (invAntipode k A J.qInvElem)) =
      Sinv2 (Coalgebra.comul (R := k) J.qInvElem) := by
    rw [invAntipode_comul_antidistrib_apply]
    exact TensorProduct.inductionOn (Coalgebra.comul (R := k) J.qInvElem) (fun _ _ ↦ rfl)
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  have haegn2 := congrArg Sinv2 J.comul_left_mul_antipode_inv_eq; rw [hanti] at haegn2
  have haegn2_lhs (z : A ⊗[k] A) : Sinv2 (((twistQInvMap k A).lTensor A)
      (Algebra.TensorProduct.assoc k k k A A A ((Coalgebra.comul (R := k)).rTensor A z))) =
      (LinearMap.mul' k (A ⊗[k] A) ∘ₗ TensorProduct.map (TensorProduct.mk k A A 1)
        ((TensorProduct.comm k A A).toLinearMap ∘ₗ Coalgebra.comul ∘ₗ invAntipode k A) ∘ₗ
        (TensorProduct.comm k A A).toLinearMap) z :=
    TensorProduct.inductionOn z (fun c d ↦ by
      classical
      simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.comm_tmul, TensorProduct.map_tmul, TensorProduct.mk_apply,
        LinearMap.mul'_apply]
      rw [invAntipode_comul_antidistrib_apply, ← (ℛ k c).eq, TensorProduct.sum_tmul]
      simp only [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [Sinv2, invAntipode_mul, Algebra.TensorProduct.tmul_mul_tmul])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  rw [haegn2_lhs J.val.inv] at haegn2
  have hsplit : Sinv2 (J.qInvElem ⊗ₜ[k] J.qInvElem) =
      (invAntipode k A J.qInvElem ⊗ₜ[k] (1 : A)) * Sinv2 ((1 : A) ⊗ₜ[k] J.qInvElem) := by
    simp [Sinv2, Algebra.TensorProduct.tmul_mul_tmul]
  calc TensorProduct.comm k A A J.val.inv *
        TensorProduct.comm k A A (Coalgebra.comul (R := k) (invAntipode k A J.qInvElem))
      = (TensorProduct.comm k A A J.val.inv * TensorProduct.comm k A A J.val.val) *
          Sinv2 (J.qInvElem ⊗ₜ[k] J.qInvElem) * Sinv2 J.val.val := by
        rw [hcomul_Sinv, J.comul_qInvElem, hanti, hanti, hSinv2_S2, ← mul_assoc, ← mul_assoc]
    _ = (invAntipode k A J.qInvElem ⊗ₜ[k] (1 : A)) *
          (Sinv2 ((1 : A) ⊗ₜ[k] J.qInvElem) * Sinv2 J.val.val) := by
        rw [hcomm_inv_val, one_mul, hsplit, mul_assoc]
    _ = _ := by
        rw [← haegn2]
        refine TensorProduct.inductionOn J.val.inv (fun c d ↦ ?_)
          fun _ _ h₁ h₂ ↦ by simp only [map_add, mul_add, h₁, h₂]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
          TensorProduct.map_tmul, TensorProduct.mk_apply, LinearMap.mul'_apply, ← mul_assoc,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private lemma lTensor_iterComulMul_succ {R B : Type*} [CommSemiring R] [Semiring B]
    [Bialgebra R B] (m : ℕ) (x : B) :
    (iterComulMul R B (m + 1)).lTensor B (Coalgebra.comul (R := R) x) =
      ((LinearMap.mul' R B).lTensor B ∘ₗ (TensorProduct.assoc R B B B).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R)).rTensor B)
        ((iterComulMul R B m).lTensor B (Coalgebra.comul (R := R) x)) := by
  classical
  have h1 : (Coalgebra.comul (R := R)).rTensor B
      ((iterComulMul R B m).lTensor B (Coalgebra.comul (R := R) x)) =
      TensorProduct.map LinearMap.id (iterComulMul R B m)
        ((Coalgebra.comul (R := R)).rTensor B (Coalgebra.comul (R := R) x)) :=
    TensorProduct.inductionOn (Coalgebra.comul (R := R) x) (fun _ _ ↦ rfl)
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  have h2 : (TensorProduct.assoc R B B B) (TensorProduct.map LinearMap.id (iterComulMul R B m)
      ((Coalgebra.comul (R := R)).rTensor B (Coalgebra.comul (R := R) x))) =
      ((iterComulMul R B m).lTensor B).lTensor B ((TensorProduct.assoc R B B B)
        ((Coalgebra.comul (R := R)).rTensor B (Coalgebra.comul (R := R) x))) :=
    TensorProduct.inductionOn ((Coalgebra.comul (R := R)).rTensor B (Coalgebra.comul (R := R) x))
      (fun u _ ↦ TensorProduct.inductionOn u (fun _ _ ↦ rfl)
        fun _ _ h₁ h₂ ↦ by simp only [add_tmul, map_add, h₁, h₂])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h1, h2, Coalgebra.coassoc_apply]
  refine TensorProduct.inductionOn (Coalgebra.comul (R := R) x)
    (fun u v ↦ ?_) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  simp only [LinearMap.lTensor_tmul]; rw [iterComulMul_succ_sum m (ℛ R v), ← (ℛ R v).eq]
  simp only [map_sum, TensorProduct.tmul_sum, LinearMap.lTensor_tmul, LinearMap.mul'_apply]

private lemma lTensor_comm_iterComulMulRev_succ {R B : Type*} [CommSemiring R] [Semiring B]
    [Bialgebra R B] (m : ℕ) (x : B) :
    (iterComulMulRev R B (m + 1)).lTensor B
        (TensorProduct.comm R B B (Coalgebra.comul (R := R) x)) =
      ((LinearMap.mul' R B).lTensor B ∘ₗ (TensorProduct.assoc R B B B).toLinearMap ∘ₗ
        ((TensorProduct.comm R B B).toLinearMap ∘ₗ Coalgebra.comul (R := R)).rTensor B)
        ((iterComulMulRev R B m).lTensor B
          (TensorProduct.comm R B B (Coalgebra.comul (R := R) x))) := by
  classical
  let rx := ℛ R x
  have hco := congrArg (flipTensor3 (R := R) (A := B)) (Coalgebra.sum_tmul_tmul_eq rx
    (fun i ↦ ℛ R (rx.left i)) (fun i ↦ ℛ R (rx.right i)))
  simp only [map_sum, flipTensor3_tmul] at hco
  let P : B ⊗[R] (B ⊗[R] B) →ₗ[R] B ⊗[R] B :=
    (LinearMap.mul' R B).lTensor B ∘ₗ ((iterComulMulRev R B m).lTensor B).lTensor B
  have hP := congrArg P hco
  simp only [P, map_sum, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.mul'_apply] at hP
  rw [← rx.eq]; simp only [map_sum, TensorProduct.comm_tmul, LinearMap.lTensor_tmul,
    LinearMap.comp_apply, LinearMap.rTensor_tmul]
  have hL : ∑ i ∈ rx.index, rx.right i ⊗ₜ[R] iterComulMulRev R B (m + 1) (rx.left i) =
      ∑ i ∈ rx.index, ∑ j ∈ (ℛ R (rx.left i)).index, rx.right i ⊗ₜ[R]
        ((ℛ R (rx.left i)).right j * iterComulMulRev R B m ((ℛ R (rx.left i)).left j)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [iterComulMulRev_succ_sum m (ℛ R (rx.left i)), TensorProduct.tmul_sum]
  have hR : ∑ i ∈ rx.index, (LinearMap.mul' R B).lTensor B ((TensorProduct.assoc R B B B)
        ((TensorProduct.comm R B B (Coalgebra.comul (R := R) (rx.right i))) ⊗ₜ[R]
          iterComulMulRev R B m (rx.left i))) =
      ∑ i ∈ rx.index, ∑ j ∈ (ℛ R (rx.right i)).index, (ℛ R (rx.right i)).right j ⊗ₜ[R]
        ((ℛ R (rx.right i)).left j * iterComulMulRev R B m (rx.left i)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← (ℛ R (rx.right i)).eq]; simp [map_sum, TensorProduct.sum_tmul]
  exact hL.trans (hP.trans hR.symm)

/-- **Lemma 3.3(1)** (`\label{prop1}`, `arXiv:2201.10710v1`): for any finite-dimensional Hopf
algebra $A$ over a field $k$, Drinfeld twist $J$ on $A$, left integral $\Lambda \in \int_A^\ell$
(including $\Lambda = 0$, generalizing the paper's $\Lambda \neq 0$ hypothesis), and integer
$n \ge 2$,
$$\Lambda_{\langle 1 \rangle} \otimes \Lambda_{\langle 2 \rangle} \cdots \Lambda_{\langle n \rangle}
= Q_J^{-1} \Lambda_{(1)} J^{(1)} \otimes
  J^{-(1)} \Lambda_{(2)} P_{n-2}(J^{(2)} J^{-(2)} \Lambda_{(3)}) S(R) Q_J.$$ -/
theorem twistedCoprod_iterComulMul_leftIntegral (J : TwistCocycle k A) {Λ : A}
    (hΛ : Λ ∈ TauCeti.leftIntegral k A) {n : ℕ} (hn : 2 ≤ n) :
    TensorProduct.map (TwistDeform.algEquiv J).toLinearMap
        (TwistDeform.algEquiv J).toLinearMap
        ((iterComulMul k (TwistDeform J) (n - 1)).lTensor (TwistDeform J)
          (Coalgebra.comul (R := k) (TwistDeform.ofHopf J Λ))) =
      twistedCoprodIterRHS J ((n : ℤ) - 2) J.val.val J.val.inv
        ((Coalgebra.comul (R := k)).lTensor A (Coalgebra.comul (R := k) Λ)) := by
  classical
  let D := TwistDeform J; let e := TwistDeform.algEquiv J
  let Φ₂ : D ⊗[k] D →ₗ[k] A ⊗[k] A := TensorProduct.map e.toLinearMap e.toLinearMap
  have hΦ₂_inv (z : A ⊗[k] A) :
      Φ₂ (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap z) = z :=
    TensorProduct.inductionOn z (fun _ _ ↦ rfl) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 2 := ⟨n - 2, by omega⟩; clear hn
  induction d with
  | zero =>
      have hid : (iterComulMul k D 1).lTensor D = LinearMap.id :=
        LinearMap.ext fun z ↦ TensorProduct.inductionOn z (fun _ _ ↦ by simp)
          fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
      change Φ₂ ((iterComulMul k D 1).lTensor D
          (Coalgebra.comul (R := k) (TwistDeform.ofHopf J Λ))) =
        twistedCoprodIterRHS J (0 : ℤ) J.val.val J.val.inv
          ((Coalgebra.comul (R := k)).lTensor A (Coalgebra.comul (R := k) Λ))
      rw [hid, LinearMap.id_apply, TwistDeform.comul_ofHopf, hΦ₂_inv,
        inv_mul_comul_leftIntegral J hΛ, mul_assoc, comul_leftIntegral_mul_val J hΛ]
      have hzero_z₂ (j₁ j₂ : A) (z₂ : A ⊗[k] A) (l₁ l₂ l₃ : A) :
          twistedCoprodIterRHS J 0 (j₁ ⊗ₜ[k] j₂) z₂ (l₁ ⊗ₜ[k] (l₂ ⊗ₜ[k] l₃)) =
            (J.qInvElem * l₁ * (Coalgebra.counit (R := k) j₂ • j₁)) ⊗ₜ[k]
              ((TensorProduct.rid k A).toLinearMap
                  (TensorProduct.map LinearMap.id (Coalgebra.counit (R := k)) z₂) *
                (Coalgebra.counit (R := k) l₃ • l₂) *
                HopfAlgebra.antipode k (twistR J) * J.qElem) := by
        refine TensorProduct.inductionOn z₂ (fun k₁ k₂ ↦ ?_)
          fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, add_mul, tmul_add, h₁, h₂]
        simp only [twistedCoprodIterRHS_tmul, sweedlerPower_zero, Bialgebra.counit_mul,
          TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
          mul_smul_comm, smul_mul_assoc, mul_one, tmul_smul, smul_tmul]
        rw [smul_smul, smul_smul]; congr 1; ring
      have hzero_z₁ (z₁ : A ⊗[k] A) (l₁ l₂ l₃ : A) :
          twistedCoprodIterRHS J 0 z₁ J.val.inv (l₁ ⊗ₜ[k] (l₂ ⊗ₜ[k] l₃)) =
            (J.qInvElem * l₁ * (TensorProduct.rid k A).toLinearMap
              (TensorProduct.map LinearMap.id (Coalgebra.counit (R := k)) z₁)) ⊗ₜ[k]
              ((Coalgebra.counit (R := k) l₃ • l₂) *
                HopfAlgebra.antipode k (twistR J) * J.qElem) := by
        refine TensorProduct.inductionOn z₁ (fun j₁ j₂ ↦ ?_)
          fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, mul_add, add_tmul, h₁, h₂]
        rw [hzero_z₂, J.counit_right_inv, one_mul]; rfl
      have hzero_w (z : A ⊗[k] A) :
          twistedCoprodIterRHS J 0 J.val.val J.val.inv ((Coalgebra.comul (R := k)).lTensor A z) =
            (J.qInvElem ⊗ₜ[k] (1 : A)) *
              (z * ((1 : A) ⊗ₜ[k] (HopfAlgebra.antipode k (twistR J) * J.qElem))) :=
        TensorProduct.inductionOn z (fun l₁ l₂ ↦ by
          rw [LinearMap.lTensor_tmul, ← (ℛ k l₂).eq, TensorProduct.tmul_sum, map_sum]
          simp only [hzero_z₁, J.counit_right, mul_one]
          rw [← TensorProduct.tmul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
          have hr : ∑ i ∈ (ℛ k l₂).index,
              Coalgebra.counit (R := k) ((ℛ k l₂).right i) • (ℛ k l₂).left i = l₂ := by
            simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
              congrArg (TensorProduct.rid k A) (Coalgebra.sum_tmul_counit_eq (R := k) (ℛ k l₂))
          rw [hr]; simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc])
          fun _ _ h₁ h₂ ↦ by simp only [map_add, add_mul, mul_add, h₁, h₂]
      exact (hzero_w (Coalgebra.comul (R := k) Λ)).symm
  | succ d ih =>
      let Δtw : A →ₗ[k] A ⊗[k] A :=
        LinearMap.mulRight k J.val.val ∘ₗ LinearMap.mulLeft k J.val.inv ∘ₗ Coalgebra.comul (R := k)
      let StepA : A ⊗[k] A →ₗ[k] A ⊗[k] A :=
        (LinearMap.mul' k A).lTensor A ∘ₗ (TensorProduct.assoc k A A A).toLinearMap ∘ₗ Δtw.rTensor A
      have hmap_assoc (z : A ⊗[k] A) (y : D) :
          Φ₂ ((LinearMap.mul' k D).lTensor D ((TensorProduct.assoc k D D D)
            (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap z ⊗ₜ[k] y))) =
          (LinearMap.mul' k A).lTensor A ((TensorProduct.assoc k A A A) (z ⊗ₜ[k] e y)) :=
        TensorProduct.inductionOn z (fun _ _ ↦ rfl)
          fun _ _ h₁ h₂ ↦ by simp only [map_add, add_tmul, h₁, h₂]
      have hintertwine (w : D ⊗[k] D) :
          Φ₂ (((LinearMap.mul' k D).lTensor D ∘ₗ (TensorProduct.assoc k D D D).toLinearMap ∘ₗ
              (Coalgebra.comul (R := k)).rTensor D) w) = StepA (Φ₂ w) :=
        TensorProduct.inductionOn w (fun x y ↦ by
          have hx : x = TwistDeform.ofHopf J (e x) := rfl
          rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, hx,
            TwistDeform.comul_ofHopf]
          exact hmap_assoc _ y) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
      have hidx1 : d + 2 + 1 - 1 = (d + 2 - 1) + 1 := by omega
      have hidx2 : ((d + 2 + 1 : ℕ) : ℤ) - 2 = (((d + 2 : ℕ) : ℤ) - 2) + 1 := by omega
      let m : ℤ := ((d + 2 : ℕ) : ℤ) - 2
      change Φ₂ ((iterComulMul k D (d + 2 + 1 - 1)).lTensor D
          (Coalgebra.comul (R := k) (TwistDeform.ofHopf J Λ))) =
        twistedCoprodIterRHS J (((d + 2 + 1 : ℕ) : ℤ) - 2) J.val.val J.val.inv
          ((Coalgebra.comul (R := k)).lTensor A (Coalgebra.comul (R := k) Λ))
      rw [hidx1, lTensor_iterComulMul_succ, hintertwine, ih, hidx2]
      obtain ⟨SK, hSK⟩ := TensorProduct.exists_finset J.val.inv
      let uR := HopfAlgebra.antipode k (twistR J) * J.qElem
      have hΔ₂₂_left (z : A ⊗[k] A) :
          (Coalgebra.comul (R := k)).rTensor (A ⊗[k] A) ((Coalgebra.comul (R := k)).lTensor A z) =
            TensorProduct.map (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k)) z :=
        TensorProduct.inductionOn z (fun _ _ ↦ rfl) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
      have hΔ₂₂_right (z : A ⊗[k] A) :
          (Coalgebra.comul (R := k)).lTensor (A ⊗[k] A) ((Coalgebra.comul (R := k)).rTensor A z) =
            TensorProduct.map (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k)) z :=
        TensorProduct.inductionOn z (fun _ _ ↦ rfl) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
      have hmap_eq (z : A ⊗[k] A) :
          Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (Bialgebra.comulAlgHom k A) z =
            TensorProduct.map (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k)) z :=
        TensorProduct.inductionOn z (fun _ _ ↦ rfl) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
      have hshift4 (b : A) :
          ((Coalgebra.comul (R := k) (HopfAlgebra.antipode k b)) ⊗ₜ[k] (1 : A ⊗[k] A)) *
            TensorProduct.map (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k))
              (Coalgebra.comul (R := k) Λ) =
          ((1 : A ⊗[k] A) ⊗ₜ[k] Coalgebra.comul (R := k) b) *
            TensorProduct.map (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k))
              (Coalgebra.comul (R := k) Λ) := by
        have h := congrArg (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A)
          (Bialgebra.comulAlgHom k A)) (leftIntegral_antipode_mul_comul hΛ b)
        simp only [map_mul, Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply,
          map_one] at h; rwa [hmap_eq] at h
      have hexp (z₁ z₂ : A ⊗[k] A) (w : A ⊗[k] (A ⊗[k] A)) :
          StepA (twistedCoprodIterRHS J m z₁ z₂ w) =
            ∑ q' ∈ SK, quadLinear J.qInvElem uR (sweedlerPower k A m) q'.1
              (Algebra.TensorProduct.assoc k k k A A A
                ((Coalgebra.comul (R := k)).rTensor A z₁ * (J.val.val ⊗ₜ[k] (1 : A))) *
                ((1 : A) ⊗ₜ[k] z₂))
              (((Coalgebra.comul (R := k) (HopfAlgebra.antipode k q'.2)) ⊗ₜ[k] (1 : A ⊗[k] A)) *
                (Coalgebra.comul (R := k)).rTensor (A ⊗[k] A) w) := by
        refine TensorProduct.inductionOn z₁ (fun j₁ j₂ ↦ ?_) fun _ _ h₁ h₂ ↦ by
          simp only [map_add, LinearMap.add_apply, add_mul, Finset.sum_add_distrib, h₁, h₂]
        refine TensorProduct.inductionOn z₂ (fun k₁ k₂ ↦ ?_) fun _ _ h₁ h₂ ↦ by
          simp only [map_add, LinearMap.add_apply, tmul_add, mul_add, Finset.sum_add_distrib, h₁,
            h₂]
        refine TensorProduct.inductionOn w
          (fun l₁ y ↦ TensorProduct.inductionOn y (fun l₂ l₃ ↦ ?_) fun _ _ h₁ h₂ ↦ by
            simp only [tmul_add, map_add, mul_add, Finset.sum_add_distrib, h₁, h₂])
          fun _ _ h₁ h₂ ↦ by simp only [map_add, mul_add, Finset.sum_add_distrib, h₁, h₂]
        obtain ⟨SJ, hSJ⟩ := TensorProduct.exists_finset J.val.val
        simp only [twistedCoprodIterRHS_tmul, StepA, Δtw, LinearMap.comp_apply,
          LinearMap.rTensor_tmul, Bialgebra.comul_mul, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply]
        have hhead : J.val.inv * (Coalgebra.comul (R := k) J.qInvElem *
              Coalgebra.comul (R := k) l₁ * Coalgebra.comul (R := k) j₁) * J.val.val =
            ∑ q' ∈ SK, ((J.qInvElem ⊗ₜ[k] q'.1) *
              Coalgebra.comul (R := k) (HopfAlgebra.antipode k q'.2) *
              Coalgebra.comul (R := k) l₁ * (Coalgebra.comul (R := k) j₁ * J.val.val)) := by
          rw [← mul_assoc J.val.inv, ← mul_assoc J.val.inv, inv_mul_comul_qInvElem J]
          conv_lhs => rw [hSK]
          simp only [map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.mk_apply,
            LinearMap.mul'_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q' _ ↦ ?_
          rw [← (ℛ k (HopfAlgebra.antipode k q'.2)).eq]
          simp [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
        rw [hhead, TensorProduct.sum_tmul, map_sum, map_sum]
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        rw [hSJ, ← (ℛ k (HopfAlgebra.antipode k q'.2)).eq, ← (ℛ k l₁).eq, ← (ℛ k j₁).eq]
        simp only [TensorProduct.sum_tmul, Finset.sum_mul, Finset.mul_sum, map_sum,
          LinearMap.sum_apply]
        exact sum4_congr_swap _ _ _ _ _ _ fun _ _ _ _ ↦ by
          simp [Algebra.TensorProduct.tmul_mul_tmul, uR, mul_assoc]
      rw [hexp J.val.val J.val.inv, hΔ₂₂_left]
      have hcoc_cancel : Algebra.TensorProduct.assoc k k k A A A
            ((Coalgebra.comul (R := k)).rTensor A J.val.val * (J.val.val ⊗ₜ[k] (1 : A))) *
            ((1 : A) ⊗ₜ[k] J.val.inv) = (Coalgebra.comul (R := k)).lTensor A J.val.val := by
        rw [J.cocycle, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, J.val.val_inv,
          ← Algebra.TensorProduct.one_def, mul_one]
      simp_rw [hshift4, quadLinear_mul_right, hcoc_cancel]
      have hfold (z₁ : A ⊗[k] A) (q₁ q₂ : A) (w : A ⊗[k] (A ⊗[k] A)) :
          quadLinear J.qInvElem uR (sweedlerPower k A m) q₁
              ((Coalgebra.comul (R := k)).lTensor A z₁ *
                ((1 : A) ⊗ₜ[k] Coalgebra.comul (R := k) q₂))
              ((Coalgebra.comul (R := k)).lTensor (A ⊗[k] A)
                ((TensorProduct.assoc k A A A).symm w)) =
            twistedCoprodIterRHS J (m + 1) z₁ (q₁ ⊗ₜ[k] q₂) w := by
        refine TensorProduct.inductionOn z₁ (fun p₁ p₂ ↦ ?_)
          fun _ _ h₁ h₂ ↦ by simp only [map_add, add_mul, LinearMap.add_apply, h₁, h₂]
        refine TensorProduct.inductionOn w
          (fun l₁ y ↦ TensorProduct.inductionOn y (fun l₂ l₃ ↦ ?_)
            fun _ _ h₁ h₂ ↦ by simp only [tmul_add, map_add, h₁, h₂])
          fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
        simp only [LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          ← Bialgebra.comul_mul, TensorProduct.assoc_symm_tmul]
        rw [quadLinear_absorb_right, ← Bialgebra.comul_mul (p₂ * q₂) l₃,
          ← (ℛ k (p₂ * q₂ * l₃)).eq, TensorProduct.tmul_sum, map_sum, LinearMap.sum_apply]
        simp only [quadLinear_tmul, mul_one, twistedCoprodIterRHS_tmul]
        rw [sweedlerPower_add_one_left_sum m (ℛ k (p₂ * q₂ * l₃)), Finset.mul_sum,
          Finset.sum_mul, Finset.sum_mul, TensorProduct.tmul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [uR, mul_assoc]
      have hΔ_eq : TensorProduct.map (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k))
            (Coalgebra.comul (R := k) Λ) =
          (Coalgebra.comul (R := k)).lTensor (A ⊗[k] A) ((TensorProduct.assoc k A A A).symm
            ((Coalgebra.comul (R := k)).lTensor A (Coalgebra.comul (R := k) Λ))) := by
        rw [← Coalgebra.coassoc_apply, LinearEquiv.symm_apply_apply, hΔ₂₂_right]
      simp_rw [hΔ_eq, hfold]; conv_rhs => rw [hSK]
      simp only [map_sum, LinearMap.sum_apply]; rfl

/-- **Lemma 3.3(2)** (`\label{prop1}`, `arXiv:2201.10710v1`): for any finite-dimensional Hopf
algebra $A$ over a field $k$, Drinfeld twist $J$ on $A$, left integral $\Lambda \in \int_A^\ell$
(including $\Lambda = 0$, generalizing the paper's $\Lambda \neq 0$ hypothesis), and integer
$n \ge 2$,
$$\Lambda_{\langle n \rangle} \otimes \Lambda_{\langle n-1 \rangle} \cdots
  \Lambda_{\langle 1 \rangle} = S^{-1}(Q_J^{-1}) \Lambda_{(3)} J^{(2)} \otimes
  J^{-(2)} \Lambda_{(2)} (S^{-1} \circ P_{2-n})(J^{(1)} J^{-(1)} \Lambda_{(1)})
  S^{-1}(T) S^{-1}(Q_J).$$ -/
theorem twistedCoprodRev_iterComulMulRev_leftIntegral (J : TwistCocycle k A) {Λ : A}
    (hΛ : Λ ∈ TauCeti.leftIntegral k A) {n : ℕ} (hn : 2 ≤ n) :
    TensorProduct.map (TwistDeform.algEquiv J).toLinearMap
        (TwistDeform.algEquiv J).toLinearMap
        ((iterComulMulRev k (TwistDeform J) (n - 1)).lTensor (TwistDeform J)
          (TensorProduct.comm k (TwistDeform J) (TwistDeform J)
            (Coalgebra.comul (R := k) (TwistDeform.ofHopf J Λ)))) =
      twistedCoprodRevIterRHS J (2 - (n : ℤ)) J.val.val J.val.inv
        ((Coalgebra.comul (R := k)).lTensor A (Coalgebra.comul (R := k) Λ)) := by
  classical
  let D := TwistDeform J; let e := TwistDeform.algEquiv J
  let Φ₂ : D ⊗[k] D →ₗ[k] A ⊗[k] A := TensorProduct.map e.toLinearMap e.toLinearMap
  have hΦ₂_comm_inv (z : A ⊗[k] A) :
      Φ₂ (TensorProduct.comm k D D (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap z)) =
        TensorProduct.comm k A A z :=
    TensorProduct.inductionOn z (fun _ _ ↦ rfl) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  have hcomm_mul2 (u v : A ⊗[k] A) : TensorProduct.comm k A A (u * v) =
      TensorProduct.comm k A A u * TensorProduct.comm k A A v :=
    map_mul (Algebra.TensorProduct.comm k A A) u v
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 2 := ⟨n - 2, by omega⟩; clear hn
  induction d with
  | zero =>
      have hid : (iterComulMulRev k D 1).lTensor D = LinearMap.id :=
        LinearMap.ext fun z ↦ TensorProduct.inductionOn z (fun _ _ ↦ by simp)
          fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
      change Φ₂ ((iterComulMulRev k D 1).lTensor D (TensorProduct.comm k D D
          (Coalgebra.comul (R := k) (TwistDeform.ofHopf J Λ)))) =
        twistedCoprodRevIterRHS J (0 : ℤ) J.val.val J.val.inv
          ((Coalgebra.comul (R := k)).lTensor A (Coalgebra.comul (R := k) Λ))
      rw [hid, LinearMap.id_apply, TwistDeform.comul_ofHopf, hΦ₂_comm_inv,
        inv_mul_comul_leftIntegral_rev J hΛ, mul_assoc, comul_leftIntegral_mul_val_rev J hΛ,
        hcomm_mul2, hcomm_mul2, TensorProduct.comm_tmul, TensorProduct.comm_tmul]
      have hzero_z₂ (j₁ j₂ : A) (z₂ : A ⊗[k] A) (l₁ l₂ l₃ : A) :
          twistedCoprodRevIterRHS J 0 (j₁ ⊗ₜ[k] j₂) z₂ (l₁ ⊗ₜ[k] (l₂ ⊗ₜ[k] l₃)) =
            (invAntipode k A J.qInvElem * l₃ * (Coalgebra.counit (R := k) j₁ • j₂)) ⊗ₜ[k]
              ((TensorProduct.lid k A).toLinearMap
                  (TensorProduct.map (Coalgebra.counit (R := k)) LinearMap.id z₂) *
                (Coalgebra.counit (R := k) l₁ • l₂) *
                invAntipode k A (twistT J) * invAntipode k A J.qElem) := by
        refine TensorProduct.inductionOn z₂ (fun k₁ k₂ ↦ ?_)
          fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, add_mul, tmul_add, h₁, h₂]
        simp only [twistedCoprodRevIterRHS_tmul, sweedlerPower_zero, Bialgebra.counit_mul,
          map_smul, invAntipode_one, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearEquiv.coe_coe, TensorProduct.lid_tmul, mul_smul_comm, smul_mul_assoc, mul_one,
          tmul_smul, smul_tmul]
        rw [smul_smul, smul_smul]; congr 1; ring
      have hzero_z₁ (z₁ : A ⊗[k] A) (l₁ l₂ l₃ : A) :
          twistedCoprodRevIterRHS J 0 z₁ J.val.inv (l₁ ⊗ₜ[k] (l₂ ⊗ₜ[k] l₃)) =
            (invAntipode k A J.qInvElem * l₃ * (TensorProduct.lid k A).toLinearMap
              (TensorProduct.map (Coalgebra.counit (R := k)) LinearMap.id z₁)) ⊗ₜ[k]
              ((Coalgebra.counit (R := k) l₁ • l₂) *
                invAntipode k A (twistT J) * invAntipode k A J.qElem) := by
        refine TensorProduct.inductionOn z₁ (fun j₁ j₂ ↦ ?_)
          fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, mul_add, add_tmul, h₁, h₂]
        rw [hzero_z₂, J.counit_left_inv, one_mul]; rfl
      have hzero_w : twistedCoprodRevIterRHS J 0 J.val.val J.val.inv
            ((Coalgebra.comul (R := k)).lTensor A (Coalgebra.comul (R := k) Λ)) =
          (invAntipode k A J.qInvElem ⊗ₜ[k] (1 : A)) *
            (TensorProduct.comm k A A (Coalgebra.comul (R := k) Λ) *
              ((1 : A) ⊗ₜ[k] (invAntipode k A (twistT J) * invAntipode k A J.qElem))) := by
        rw [← Coalgebra.coassoc_apply]
        have hstep (z : A ⊗[k] A) : twistedCoprodRevIterRHS J 0 J.val.val J.val.inv
              ((TensorProduct.assoc k A A A) ((Coalgebra.comul (R := k)).rTensor A z)) =
            (invAntipode k A J.qInvElem ⊗ₜ[k] (1 : A)) * (TensorProduct.comm k A A z *
              ((1 : A) ⊗ₜ[k] (invAntipode k A (twistT J) * invAntipode k A J.qElem))) :=
          TensorProduct.inductionOn z (fun l₁ l₂ ↦ by
            rw [LinearMap.rTensor_tmul, ← (ℛ k l₁).eq, TensorProduct.sum_tmul, map_sum, map_sum]
            simp only [TensorProduct.assoc_tmul, hzero_z₁, J.counit_left, mul_one]
            rw [← TensorProduct.tmul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
              Coalgebra.sum_counit_smul (ℛ k l₁)]
            simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc])
            fun _ _ h₁ h₂ ↦ by simp only [map_add, add_mul, mul_add, h₁, h₂]
        exact hstep (Coalgebra.comul (R := k) Λ)
      exact hzero_w.symm
  | succ d ih =>
      let ΔtwOp : A →ₗ[k] A ⊗[k] A := (TensorProduct.comm k A A).toLinearMap ∘ₗ
        LinearMap.mulRight k J.val.val ∘ₗ LinearMap.mulLeft k J.val.inv ∘ₗ Coalgebra.comul (R := k)
      let StepRev : A ⊗[k] A →ₗ[k] A ⊗[k] A :=
        (LinearMap.mul' k A).lTensor A ∘ₗ (TensorProduct.assoc k A A A).toLinearMap ∘ₗ
          ΔtwOp.rTensor A
      have hmap_assoc (z : A ⊗[k] A) (y : D) :
          Φ₂ ((LinearMap.mul' k D).lTensor D ((TensorProduct.assoc k D D D)
            (TensorProduct.comm k D D
              (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap z) ⊗ₜ[k] y))) =
          (LinearMap.mul' k A).lTensor A
            ((TensorProduct.assoc k A A A) (TensorProduct.comm k A A z ⊗ₜ[k] e y)) :=
        TensorProduct.inductionOn z (fun _ _ ↦ rfl)
          fun _ _ h₁ h₂ ↦ by simp only [map_add, add_tmul, h₁, h₂]
      have hintertwine (w : D ⊗[k] D) :
          Φ₂ (((LinearMap.mul' k D).lTensor D ∘ₗ (TensorProduct.assoc k D D D).toLinearMap ∘ₗ
              ((TensorProduct.comm k D D).toLinearMap ∘ₗ Coalgebra.comul (R := k)).rTensor D) w) =
            StepRev (Φ₂ w) :=
        TensorProduct.inductionOn w (fun x y ↦ by
          have hx : x = TwistDeform.ofHopf J (e x) := rfl
          rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
            LinearMap.comp_apply, hx, TwistDeform.comul_ofHopf]
          exact hmap_assoc _ y) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
      have hidx1 : d + 2 + 1 - 1 = (d + 2 - 1) + 1 := by omega
      have hidx2 : 2 - ((d + 2 + 1 : ℕ) : ℤ) = (2 - ((d + 2 : ℕ) : ℤ)) - 1 := by omega
      let m : ℤ := 2 - ((d + 2 : ℕ) : ℤ)
      change Φ₂ ((iterComulMulRev k D (d + 2 + 1 - 1)).lTensor D (TensorProduct.comm k D D
          (Coalgebra.comul (R := k) (TwistDeform.ofHopf J Λ)))) =
        twistedCoprodRevIterRHS J (2 - ((d + 2 + 1 : ℕ) : ℤ)) J.val.val J.val.inv
          ((Coalgebra.comul (R := k)).lTensor A (Coalgebra.comul (R := k) Λ))
      rw [hidx1, lTensor_comm_iterComulMulRev_succ, hintertwine, ih, hidx2]
      obtain ⟨SK, hSK⟩ := TensorProduct.exists_finset J.val.inv
      let uL := invAntipode k A J.qInvElem
      let uR := invAntipode k A (twistT J) * invAntipode k A J.qElem
      let G : A →ₗ[k] A := invAntipode k A ∘ₗ sweedlerPower k A m
      let revPermAlg : (A ⊗[k] A) ⊗[k] (A ⊗[k] A) →ₐ[k] (A ⊗[k] A) ⊗[k] (A ⊗[k] A) :=
        (Algebra.TensorProduct.map (Algebra.TensorProduct.comm k A A).toAlgHom
          (Algebra.TensorProduct.comm k A A).toAlgHom).comp
          (Algebra.TensorProduct.comm k (A ⊗[k] A) (A ⊗[k] A)).toAlgHom
      have hΔ₄rev_left :
          ((TensorProduct.comm k A A).toLinearMap ∘ₗ Coalgebra.comul (R := k)).rTensor (A ⊗[k] A)
              (flipTensor3 ((Coalgebra.comul (R := k)).lTensor A (Coalgebra.comul (R := k) Λ))) =
            revPermAlg (TensorProduct.map (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k))
              (Coalgebra.comul (R := k) Λ)) := by
        rw [← Coalgebra.coassoc_apply]
        refine TensorProduct.inductionOn (Coalgebra.comul (R := k) Λ) (fun x y ↦ ?_)
          fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
        rw [LinearMap.rTensor_tmul, TensorProduct.map_tmul]
        refine TensorProduct.inductionOn (Coalgebra.comul (R := k) x) (fun x₁ x₂ ↦ ?_)
          fun _ _ h₁ h₂ ↦ by simp only [add_tmul, map_add, h₁, h₂]
        simp only [TensorProduct.assoc_tmul, flipTensor3_tmul, LinearMap.rTensor_tmul,
          LinearMap.comp_apply]
        exact TensorProduct.inductionOn (Coalgebra.comul (R := k) y) (fun _ _ ↦ rfl)
          fun _ _ h₁ h₂ ↦ by simp only [map_add, add_tmul, tmul_add, h₁, h₂]
      have hΔ₄rev_right (z : A ⊗[k] A) :
          ((TensorProduct.comm k A A).toLinearMap ∘ₗ Coalgebra.comul (R := k)).lTensor (A ⊗[k] A)
              ((TensorProduct.assoc k A A A).symm
                (flipTensor3 ((Coalgebra.comul (R := k)).lTensor A z))) =
            revPermAlg
              (TensorProduct.map (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k)) z) :=
        TensorProduct.inductionOn z (fun x y ↦ by
          rw [LinearMap.lTensor_tmul, TensorProduct.map_tmul]
          refine TensorProduct.inductionOn (Coalgebra.comul (R := k) y) (fun y₁ y₂ ↦ ?_)
            fun _ _ h₁ h₂ ↦ by simp only [tmul_add, map_add, h₁, h₂]
          simp only [flipTensor3_tmul, TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul,
            LinearMap.comp_apply]
          exact TensorProduct.inductionOn (Coalgebra.comul (R := k) x) (fun _ _ ↦ rfl)
            fun _ _ h₁ h₂ ↦ by simp only [map_add, tmul_add, add_tmul, h₁, h₂])
          fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
      have hmap_eq (z : A ⊗[k] A) :
          Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (Bialgebra.comulAlgHom k A) z =
            TensorProduct.map (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k)) z :=
        TensorProduct.inductionOn z (fun _ _ ↦ rfl) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
      have hrev_tmul (u v : A ⊗[k] A) :
          revPermAlg (u ⊗ₜ[k] v) =
            TensorProduct.comm k A A v ⊗ₜ[k] TensorProduct.comm k A A u := rfl
      have hcomm1 : TensorProduct.comm k A A (1 : A ⊗[k] A) = 1 := rfl
      have hshift4_rev (c : A) :
          (TensorProduct.comm k A A (Coalgebra.comul (R := k) (invAntipode k A c)) ⊗ₜ[k]
              (1 : A ⊗[k] A)) *
              revPermAlg (TensorProduct.map (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k))
                (Coalgebra.comul (R := k) Λ)) =
            ((1 : A ⊗[k] A) ⊗ₜ[k] TensorProduct.comm k A A (Coalgebra.comul (R := k) c)) *
              revPermAlg (TensorProduct.map (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k))
                (Coalgebra.comul (R := k) Λ)) := by
        have hLR := leftIntegral_antipode_mul_comul hΛ (invAntipode k A c)
        rw [antipode_invAntipode] at hLR
        have h := congrArg (revPermAlg.comp
          (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (Bialgebra.comulAlgHom k A)))
          hLR.symm
        simp only [AlgHom.comp_apply, map_mul, Algebra.TensorProduct.map_tmul,
          Bialgebra.comulAlgHom_apply, map_one] at h
        simpa only [hmap_eq, hrev_tmul, hcomm1] using h
      have hexp (z₁ z₂ : A ⊗[k] A) (w : A ⊗[k] (A ⊗[k] A)) :
          StepRev (twistedCoprodRevIterRHS J m z₁ z₂ w) =
            ∑ q' ∈ SK, quadLinear uL uR G q'.2
              (flipTensor3AlgHom ((Coalgebra.comul (R := k)).lTensor A z₁ *
                ((1 : A) ⊗ₜ[k] J.val.val)) * ((1 : A) ⊗ₜ[k] TensorProduct.comm k A A z₂))
              ((TensorProduct.comm k A A
                (Coalgebra.comul (R := k) (invAntipode k A q'.1)) ⊗ₜ[k] (1 : A ⊗[k] A)) *
                ((TensorProduct.comm k A A).toLinearMap ∘ₗ
                  Coalgebra.comul (R := k)).rTensor (A ⊗[k] A) (flipTensor3 w)) := by
        refine TensorProduct.inductionOn z₁ (fun j₁ j₂ ↦ ?_) fun _ _ h₁ h₂ ↦ by
          simp only [map_add, LinearMap.add_apply, add_mul, Finset.sum_add_distrib, h₁, h₂]
        refine TensorProduct.inductionOn z₂ (fun k₁ k₂ ↦ ?_) fun _ _ h₁ h₂ ↦ by
          simp only [map_add, LinearMap.add_apply, tmul_add, mul_add, Finset.sum_add_distrib, h₁,
            h₂]
        refine TensorProduct.inductionOn w
          (fun l₁ y ↦ TensorProduct.inductionOn y (fun l₂ l₃ ↦ ?_) fun _ _ h₁ h₂ ↦ by
            simp only [tmul_add, map_add, mul_add, Finset.sum_add_distrib, h₁, h₂])
          fun _ _ h₁ h₂ ↦ by simp only [map_add, mul_add, Finset.sum_add_distrib, h₁, h₂]
        obtain ⟨SJ, hSJ⟩ := TensorProduct.exists_finset J.val.val
        simp only [twistedCoprodRevIterRHS_tmul, StepRev, ΔtwOp, LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
          TensorProduct.comm_tmul, Bialgebra.comul_mul, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply, flipTensor3_tmul]
        have hhead : TensorProduct.comm k A A (J.val.inv *
            (Coalgebra.comul (R := k) (invAntipode k A J.qInvElem) * Coalgebra.comul (R := k) l₃ *
              Coalgebra.comul (R := k) j₂) * J.val.val) =
            ∑ q' ∈ SK, ((uL ⊗ₜ[k] q'.2) *
              TensorProduct.comm k A A (Coalgebra.comul (R := k) (invAntipode k A q'.1)) *
              TensorProduct.comm k A A (Coalgebra.comul (R := k) l₃) *
              (TensorProduct.comm k A A (Coalgebra.comul (R := k) j₂) *
                TensorProduct.comm k A A J.val.val)) := by
          simp only [hcomm_mul2, ← mul_assoc]
          rw [comm_inv_mul_comm_comul_invAntipode_qInvElem J]
          conv_lhs => rw [hSK]
          simp only [map_sum, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
            TensorProduct.map_tmul, TensorProduct.mk_apply, LinearMap.mul'_apply, Finset.sum_mul,
            uL]
        rw [hhead, TensorProduct.sum_tmul, map_sum, map_sum]
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        rw [← flipTensor3_eq_algHom, hSJ, ← (ℛ k (invAntipode k A q'.1)).eq, ← (ℛ k l₃).eq,
          ← (ℛ k j₂).eq]
        simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, Finset.sum_mul, Finset.mul_sum,
          map_sum, LinearMap.sum_apply]
        exact sum4_congr_swap _ _ _ _ _ _ fun _ _ _ _ ↦ by
          simp [Algebra.TensorProduct.tmul_mul_tmul, uL, uR, G, mul_assoc]
      rw [hexp J.val.val J.val.inv, hΔ₄rev_left]
      have hcoc_cancel_rev : flipTensor3AlgHom ((Coalgebra.comul (R := k)).lTensor A J.val.val *
            ((1 : A) ⊗ₜ[k] J.val.val)) * ((1 : A) ⊗ₜ[k] TensorProduct.comm k A A J.val.inv) =
          flipTensor3AlgHom (Algebra.TensorProduct.assoc k k k A A A
            ((Coalgebra.comul (R := k)).rTensor A J.val.val)) := by
        have h1 : ((1 : A) ⊗ₜ[k] TensorProduct.comm k A A J.val.inv) =
            flipTensor3AlgHom (Algebra.TensorProduct.assoc k k k A A A (J.val.inv ⊗ₜ[k] (1 : A))) :=
          TensorProduct.inductionOn J.val.inv (fun _ _ ↦ rfl)
            fun _ _ h₁ h₂ ↦ by simp only [add_tmul, map_add, tmul_add, h₁, h₂]
        rw [← J.cocycle, h1, ← map_mul, ← map_mul, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, J.val.val_inv, ← Algebra.TensorProduct.one_def, mul_one]
      simp_rw [hshift4_rev, quadLinear_mul_right, hcoc_cancel_rev]
      have hsub_inv (w : A) : invAntipode k A (sweedlerPower k A (m - 1) w) =
          ∑ i ∈ (ℛ k w).index,
            (ℛ k w).right i * invAntipode k A (sweedlerPower k A m ((ℛ k w).left i)) := by
        rw [sweedlerPower_sub_one_sum m (ℛ k w), map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [invAntipode_mul, invAntipode_antipode]
      have hcomm_comul (u v : A) :
          TensorProduct.comm k A A (Coalgebra.comul (R := k) u) *
            TensorProduct.comm k A A (Coalgebra.comul (R := k) v) =
            TensorProduct.comm k A A (Coalgebra.comul (R := k) (u * v)) := by
        rw [← hcomm_mul2, Bialgebra.comul_mul]
      have hfold (z₁ : A ⊗[k] A) (q₁ q₂ : A) (w : A ⊗[k] (A ⊗[k] A)) :
          quadLinear uL uR G q₂
              (flipTensor3AlgHom (Algebra.TensorProduct.assoc k k k A A A
                  ((Coalgebra.comul (R := k)).rTensor A z₁)) *
                ((1 : A) ⊗ₜ[k] TensorProduct.comm k A A (Coalgebra.comul (R := k) q₁)))
              (((TensorProduct.comm k A A).toLinearMap ∘ₗ
                Coalgebra.comul (R := k)).lTensor (A ⊗[k] A)
                ((TensorProduct.assoc k A A A).symm (flipTensor3 w))) =
            twistedCoprodRevIterRHS J (m - 1) z₁ (q₁ ⊗ₜ[k] q₂) w := by
        refine TensorProduct.inductionOn z₁ (fun p₁ p₂ ↦ ?_)
          fun _ _ h₁ h₂ ↦ by simp only [map_add, add_mul, LinearMap.add_apply, h₁, h₂]
        refine TensorProduct.inductionOn w
          (fun l₁ y ↦ TensorProduct.inductionOn y (fun l₂ l₃ ↦ ?_)
            fun _ _ h₁ h₂ ↦ by simp only [tmul_add, map_add, h₁, h₂])
          fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
        have hfl : flipTensor3AlgHom (Algebra.TensorProduct.assoc k k k A A A
              (Coalgebra.comul (R := k) p₁ ⊗ₜ[k] p₂)) =
            p₂ ⊗ₜ[k] TensorProduct.comm k A A (Coalgebra.comul (R := k) p₁) :=
          TensorProduct.inductionOn (Coalgebra.comul (R := k) p₁) (fun _ _ ↦ rfl)
            fun _ _ h₁ h₂ ↦ by simp only [add_tmul, map_add, tmul_add, h₁, h₂]
        simp only [LinearMap.rTensor_tmul, hfl, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          hcomm_comul, flipTensor3_tmul, TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul,
          LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [quadLinear_absorb_right, hcomm_comul, ← (ℛ k (p₁ * q₁ * l₁)).eq]
        simp only [map_sum, TensorProduct.comm_tmul, TensorProduct.tmul_sum, LinearMap.sum_apply,
          quadLinear_tmul, mul_one, twistedCoprodRevIterRHS_tmul, G, LinearMap.comp_apply]
        rw [hsub_inv (p₁ * q₁ * l₁), Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
          TensorProduct.tmul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [uL, uR, mul_assoc]
      simp_rw [← hΔ₄rev_right (Coalgebra.comul (R := k) Λ), hfold]; conv_rhs => rw [hSK]
      simp only [map_sum, LinearMap.sum_apply]; rfl

end Lemma33

/-! ### 3. Theorem 3.4 & Remark 3.5: Sweedler powers of left integrals under Drinfeld twisting -/

section Theorem34

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

private noncomputable def betaAlgHom : A →ₐ[k] k :=
  AlgHom.ofLinearMap ((modularChar k A).toLinearMap ∘ₗ HopfAlgebra.antipode k) (by simp)
    (fun x y ↦ by simp [HopfAlgebra.antipode_mul_antidistrib, mul_comm])

private noncomputable def rightBetaAlgHom : A ⊗[k] A →ₐ[k] A :=
  (Algebra.TensorProduct.rid k k A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k A) betaAlgHom)

@[simp] private lemma rightBetaAlgHom_tmul (x y : A) :
    rightBetaAlgHom (x ⊗ₜ[k] y) = modularChar k A (HopfAlgebra.antipode k y) • x := rfl

private lemma rightBetaAlgHom_comul (a : A) :
    rightBetaAlgHom (Coalgebra.comul (R := k) a) = modularDagger k A a := by
  classical
  rw [modularDagger_apply_sum (ℛ k a), ← (ℛ k a).eq, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [algHom_invAntipode]

private lemma modularDagger_qInvElem_mul_antipode_twistR_mul_qElem (J : TwistCocycle k A) :
    modularDagger k A J.qInvElem * HopfAlgebra.antipode k (twistR J) * J.qElem =
      modularDagger k A (twistT J) := by
  have h1 := congrArg (rightBetaAlgHom (k := k) (A := A)) J.comul_qInvElem
  rw [rightBetaAlgHom_comul, map_mul, map_mul, rightBetaAlgHom_tmul] at h1
  have hSswap (z : A ⊗[k] A) :
      rightBetaAlgHom (TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)
        (TensorProduct.comm k A A z)) = alphaAntipodeMap k A z :=
    TensorProduct.inductionOn z (fun _ _ ↦ by simp) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  rw [hSswap] at h1
  have hLHS : modularDagger k A J.qInvElem * HopfAlgebra.antipode k (twistR J) * J.qElem =
      modularChar k A (HopfAlgebra.antipode k J.qInvElem) • rightBetaAlgHom J.val.val := by
    rw [h1, mul_assoc (rightBetaAlgHom J.val.val * _), alpha_antipode_J_mul_antipode_twistR,
      mul_one, mul_smul_comm, smul_mul_assoc, mul_assoc, J.qInvElem_mul_qElem, mul_one]
  have h2 := congrArg (rightBetaAlgHom (k := k) (A := A)) J.comul_left_mul_antipode_inv_eq
  have h2_lhs (z : A ⊗[k] A) : rightBetaAlgHom (((twistQInvMap k A).lTensor A)
      (Algebra.TensorProduct.assoc k k k A A A ((Coalgebra.comul (R := k)).rTensor A z))) =
      modularDagger k A (twistTAlgHom k A z) :=
    TensorProduct.inductionOn z (fun c d ↦ by
      classical
      have hd : modularChar k A (HopfAlgebra.antipode k (HopfAlgebra.antipode k d)) =
          modularChar k A d := by rw [← algHom_invAntipode, invAntipode_antipode]
      rw [LinearMap.rTensor_tmul, twistTAlgHom_tmul, map_smul, ← rightBetaAlgHom_comul,
        ← (ℛ k c).eq, TensorProduct.sum_tmul, map_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [HopfAlgebra.antipode_mul_antidistrib, hd, smul_smul])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  rw [h2_lhs J.val.inv, map_mul, rightBetaAlgHom_tmul, mul_smul_comm, mul_one] at h2
  exact hLHS.trans h2.symm

private lemma qInvElem_mul_sweedlerPower_eq_twistT_mul (J : TwistCocycle k A) {Λ : A}
    (hΛ : Λ ∈ TauCeti.leftIntegral k A) (n : ℤ) :
    J.qInvElem * sweedlerPower k A n Λ * HopfAlgebra.antipode k (twistR J) * J.qElem =
      twistT J * sweedlerPower k A n Λ := by
  rw [mul_sweedlerPower_leftIntegral hΛ n J.qInvElem,
    mul_sweedlerPower_leftIntegral hΛ n (twistT J), mul_assoc (sweedlerPower k A n Λ),
    mul_assoc (sweedlerPower k A n Λ), modularDagger_qInvElem_mul_antipode_twistR_mul_qElem J]

/-- **Theorem 3.4** (first form, `\label{cor03}`, `arXiv:2201.10710v1`): for any finite-dimensional
Hopf algebra $A$ over a field $k$, Drinfeld twist $J$ on $A$, left integral
$\Lambda \in \int_A^\ell$ (including $\Lambda = 0$, generalizing the paper's $\Lambda \neq 0$
hypothesis), and $n \in \mathbb{Z}$, $P_n^J(\Lambda) = T P_n(\Lambda)$. -/
theorem sweedlerPower_drinfeldTwistDeform_eq_twistT_mul (J : TwistCocycle k A) {Λ : A}
    (hΛ : Λ ∈ TauCeti.leftIntegral k A) (n : ℤ) :
    (TwistDeform.algEquiv J)
        (sweedlerPower k (TwistDeform J) n (TwistDeform.ofHopf J Λ)) =
      twistT J * sweedlerPower k A n Λ := by
  classical
  let D := TwistDeform J; let e := TwistDeform.algEquiv J
  let Φ₂ : D ⊗[k] D →ₗ[k] A ⊗[k] A := TensorProduct.map e.toLinearMap e.toLinearMap
  have hmul_Φ₂ (w : D ⊗[k] D) : e (LinearMap.mul' k D w) = LinearMap.mul' k A (Φ₂ w) :=
    TensorProduct.inductionOn w (fun x y ↦ map_mul e x y)
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rcases eq_or_lt_of_le (Int.le_sub_one_of_lt hn) with rfl | hn1
    · rw [zero_sub, sweedlerPower_neg_one, TwistDeform.antipode_ofHopf,
        TwistDeform.algEquiv_apply, TwistDeform.toHopf_ofHopf,
        ← qInvElem_mul_sweedlerPower_eq_twistT_mul J hΛ (-1), sweedlerPower_neg_one]
      have hRΛ : twistR J * Λ = Λ := by
        have hpure (z : A ⊗[k] A) : twistRAlgHom k A z * Λ =
            modularChar k A ((TensorProduct.rid k A).toLinearMap
              (TensorProduct.map LinearMap.id (Coalgebra.counit (R := k)) z)) • Λ :=
          TensorProduct.inductionOn z (fun c d ↦ by
            simp only [twistRAlgHom_tmul, smul_mul_assoc, TauCeti.mem_leftIntegral_iff.mp hΛ d,
              TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
              TensorProduct.rid_tmul, map_smul, smul_smul, smul_eq_mul, mul_comm])
            fun _ _ h₁ h₂ ↦ by simp only [map_add, add_mul, add_smul, h₁, h₂]
        simpa only [twistR, J.counit_right_inv, map_one, one_smul] using hpure J.val.inv
      conv_lhs => rw [← hRΛ]
      simp only [HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
    · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = -((d + 2 : ℕ) : ℤ) := ⟨(-n - 2).toNat, by omega⟩
      have hm : 2 ≤ d + 2 := by omega
      have hrev : iterComulMulRev k D (d + 2) (TwistDeform.ofHopf J Λ) =
          LinearMap.mul' k D ((iterComulMulRev k D (d + 1)).lTensor D
            (TensorProduct.comm k D D
              (Coalgebra.comul (R := k) (TwistDeform.ofHopf J Λ)))) := by
        rw [iterComulMulRev_succ_apply]
        exact congrArg (LinearMap.mul' k D)
          (TensorProduct.inductionOn (Coalgebra.comul (R := k) (TwistDeform.ofHopf J Λ))
            (fun _ _ ↦ rfl) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
      rw [sweedlerPower_neg_natCast, TwistDeform.algEquiv_apply,
        TwistDeform.toHopf_antipode, ← TwistDeform.algEquiv_apply, hrev, hmul_Φ₂]
      have hlem := congrArg (LinearMap.mul' k A)
        (twistedCoprodRev_iterComulMulRev_leftIntegral J hΛ hm)
      dsimp only [D, e, Φ₂] at hlem ⊢; rw [show d + 2 - 1 = d + 1 by omega] at hlem
      have hcomm_inv :
          TensorProduct.comm k A A J.val.val * TensorProduct.comm k A A J.val.inv = 1 := by
        change Algebra.TensorProduct.comm k A A J.val.val *
          Algebra.TensorProduct.comm k A A J.val.inv = 1
        rw [← map_mul, J.val.val_inv, map_one]
      let m : ℤ := 2 - ((d + 2 : ℕ) : ℤ); let uL := invAntipode k A J.qInvElem
      let uR := invAntipode k A (twistT J) * invAntipode k A J.qElem
      let G : A →ₗ[k] A := invAntipode k A ∘ₗ sweedlerPower k A m
      rw [hlem, show twistedCoprodRevIterRHS J m J.val.val J.val.inv
          ((Coalgebra.comul (R := k)).lTensor A (Coalgebra.comul (R := k) Λ)) =
        coprodIterKernel uL uR G (TensorProduct.comm k A A J.val.val)
          (TensorProduct.comm k A A J.val.inv)
          (flipTensor3 ((Coalgebra.comul (R := k)).lTensor A (Coalgebra.comul (R := k) Λ)))
        from rfl, mul_coprodIterKernel_eq, hcomm_inv, ← Coalgebra.coassoc_apply]
      have hmid : HopfAlgebra.antipode k (mulCoprodContract uL uR G 1
            (flipTensor3 ((TensorProduct.assoc k A A A)
              ((Coalgebra.comul (R := k)).rTensor A (Coalgebra.comul (R := k) Λ))))) =
          J.qElem * twistT J * sweedlerPower k A (-((d + 2 : ℕ) : ℤ)) Λ * J.qInvElem := by
        rw [← (ℛ k Λ).eq]; simp only [map_sum, LinearMap.rTensor_tmul]
        have hstep1 : ∀ i ∈ (ℛ k Λ).index, HopfAlgebra.antipode k
            (mulCoprodContract uL uR G (1 ⊗ₜ[k] 1) (flipTensor3 ((TensorProduct.assoc k A A A)
              (Coalgebra.comul (R := k) ((ℛ k Λ).left i) ⊗ₜ[k] (ℛ k Λ).right i)))) =
            J.qElem * twistT J * (sweedlerPower k A (1 - ((d + 2 : ℕ) : ℤ)) ((ℛ k Λ).left i) *
              HopfAlgebra.antipode k ((ℛ k Λ).right i)) * J.qInvElem := fun i _ ↦ by
          rw [← (ℛ k ((ℛ k Λ).left i)).eq, TensorProduct.sum_tmul, map_sum, map_sum, map_sum,
            map_sum]
          simp only [TensorProduct.assoc_tmul, flipTensor3_tmul, mulCoprodContract_tmul, mul_one,
            one_mul, G, uL, uR, LinearMap.comp_apply, HopfAlgebra.antipode_mul_antidistrib,
            antipode_invAntipode]
          have hpull : ∑ x ∈ (ℛ k ((ℛ k Λ).left i)).index,
              (J.qElem * twistT J) * sweedlerPower k A m ((ℛ k ((ℛ k Λ).left i)).left x) *
                (HopfAlgebra.antipode k ((ℛ k ((ℛ k Λ).left i)).right x) *
                  (HopfAlgebra.antipode k ((ℛ k Λ).right i) * J.qInvElem)) =
              J.qElem * twistT J * ((∑ x ∈ (ℛ k ((ℛ k Λ).left i)).index,
                sweedlerPower k A m ((ℛ k ((ℛ k Λ).left i)).left x) *
                  HopfAlgebra.antipode k ((ℛ k ((ℛ k Λ).left i)).right x)) *
                HopfAlgebra.antipode k ((ℛ k Λ).right i)) * J.qInvElem := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact hpull.trans (by rw [show (1 : ℤ) - ((d + 2 : ℕ) : ℤ) = m - 1 by omega,
            sweedlerPower_sub_one_sum m (ℛ k ((ℛ k Λ).left i))])
        change ∑ i ∈ (ℛ k Λ).index, HopfAlgebra.antipode k
            (mulCoprodContract uL uR G (1 ⊗ₜ[k] 1) (flipTensor3 ((TensorProduct.assoc k A A A)
              (Coalgebra.comul (R := k) ((ℛ k Λ).left i) ⊗ₜ[k] (ℛ k Λ).right i)))) = _
        rw [Finset.sum_congr rfl hstep1, ← Finset.sum_mul, ← Finset.mul_sum,
          show -((d + 2 : ℕ) : ℤ) = (1 - ((d + 2 : ℕ) : ℤ)) - 1 by omega,
          sweedlerPower_sub_one_sum _ (ℛ k Λ)]
      rw [hmid]
      calc J.qInvElem *
            (J.qElem * twistT J * sweedlerPower k A (-((d + 2 : ℕ) : ℤ)) Λ * J.qInvElem) * J.qElem
          = (J.qInvElem * J.qElem) * twistT J * sweedlerPower k A (-((d + 2 : ℕ) : ℤ)) Λ *
              (J.qInvElem * J.qElem) := by simp only [mul_assoc]
        _ = twistT J * sweedlerPower k A (-((d + 2 : ℕ) : ℤ)) Λ := by
            rw [J.qInvElem_mul_qElem, one_mul, mul_one]
  · rw [sweedlerPower_zero, sweedlerPower_zero, TwistDeform.counit_ofHopf, map_smul,
      map_one, mul_smul_comm, mul_one]
    have hcounit_mul (b : A) : Coalgebra.counit (R := k) Λ * modularChar k A b =
        Coalgebra.counit (R := k) Λ * Coalgebra.counit (R := k) b := by
      have hm := congrArg (Coalgebra.counit (R := k)) (mul_eq_modularChar_smul hΛ b)
      simpa only [Bialgebra.counit_mul, map_smul, smul_eq_mul, mul_comm] using hm.symm
    have hpure (z : A ⊗[k] A) : Coalgebra.counit (R := k) Λ • twistTAlgHom k A z =
        Coalgebra.counit (R := k) Λ • (TensorProduct.rid k A).toLinearMap
          (TensorProduct.map LinearMap.id (Coalgebra.counit (R := k)) z) :=
      TensorProduct.inductionOn z (fun c d ↦ by simp [smul_smul, hcounit_mul])
        fun _ _ h₁ h₂ ↦ by simp only [map_add, smul_add, h₁, h₂]
    rw [twistT, hpure J.val.inv, J.counit_right_inv]
  · rcases eq_or_lt_of_le (Int.add_one_le_of_lt hn) with h1 | hn1
    · subst h1
      rw [zero_add, sweedlerPower_one, sweedlerPower_one, TwistDeform.algEquiv_apply,
        TwistDeform.toHopf_ofHopf]
      have hpure (z : A ⊗[k] A) : twistTAlgHom k A z * Λ =
          modularChar k A ((TensorProduct.lid k A).toLinearMap
            (TensorProduct.map (Coalgebra.counit (R := k)) LinearMap.id z)) • Λ :=
        TensorProduct.inductionOn z (fun c d ↦ by
          simp only [twistTAlgHom_tmul, smul_mul_assoc, TauCeti.mem_leftIntegral_iff.mp hΛ c,
            TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
            TensorProduct.lid_tmul, map_smul, smul_smul, smul_eq_mul, mul_comm])
          fun _ _ h₁ h₂ ↦ by simp only [map_add, add_mul, add_smul, h₁, h₂]
      simpa only [twistT, J.counit_left_inv, map_one, one_smul] using (hpure J.val.inv).symm
    · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = ((d + 2 : ℕ) : ℤ) := ⟨(n - 2).toNat, by omega⟩
      have hm : 2 ≤ d + 2 := by omega
      rw [← qInvElem_mul_sweedlerPower_eq_twistT_mul J hΛ ((d + 2 : ℕ) : ℤ)]
      have hpos : iterComulMul k D (d + 2) (TwistDeform.ofHopf J Λ) =
          LinearMap.mul' k D ((iterComulMul k D (d + 1)).lTensor D
            (Coalgebra.comul (R := k) (TwistDeform.ofHopf J Λ))) := by
        rw [iterComulMul_succ_sum (d + 1) (ℛ k (TwistDeform.ofHopf J Λ)),
          ← (ℛ k (TwistDeform.ofHopf J Λ)).eq, map_sum, map_sum]; rfl
      rw [sweedlerPower_natCast, hpos, hmul_Φ₂]
      have hlem := congrArg (LinearMap.mul' k A)
        (twistedCoprod_iterComulMul_leftIntegral J hΛ hm)
      dsimp only [D, e, Φ₂] at hlem ⊢; rw [show d + 2 - 1 = d + 1 by omega] at hlem
      let m : ℤ := ((d + 2 : ℕ) : ℤ) - 2
      let uR := HopfAlgebra.antipode k (twistR J) * J.qElem
      rw [hlem, twistedCoprodIterRHS, mul_coprodIterKernel_eq, J.val.val_inv]
      change mulCoprodContract J.qInvElem uR (sweedlerPower k A m) (1 ⊗ₜ[k] 1)
          ((Coalgebra.comul (R := k)).lTensor A (Coalgebra.comul (R := k) Λ)) = _
      rw [← (ℛ k Λ).eq]; simp only [map_sum, LinearMap.lTensor_tmul]
      have hstep1 : ∀ i ∈ (ℛ k Λ).index,
          mulCoprodContract J.qInvElem uR (sweedlerPower k A m) (1 ⊗ₜ[k] 1)
            ((ℛ k Λ).left i ⊗ₜ[k] Coalgebra.comul (R := k) ((ℛ k Λ).right i)) =
          J.qInvElem * ((ℛ k Λ).left i * sweedlerPower k A (m + 1) ((ℛ k Λ).right i)) *
            HopfAlgebra.antipode k (twistR J) * J.qElem := fun i _ ↦ by
        rw [← (ℛ k ((ℛ k Λ).right i)).eq, TensorProduct.tmul_sum, map_sum]
        simp only [mulCoprodContract_tmul, mul_one, one_mul, uR]
        have hpull : ∑ x ∈ (ℛ k ((ℛ k Λ).right i)).index,
            ((J.qInvElem * (ℛ k Λ).left i) * (ℛ k ((ℛ k Λ).right i)).left x) *
              (sweedlerPower k A m ((ℛ k ((ℛ k Λ).right i)).right x) *
                (HopfAlgebra.antipode k (twistR J) * J.qElem)) =
            J.qInvElem * ((ℛ k Λ).left i * ∑ x ∈ (ℛ k ((ℛ k Λ).right i)).index,
              (ℛ k ((ℛ k Λ).right i)).left x *
                sweedlerPower k A m ((ℛ k ((ℛ k Λ).right i)).right x)) *
              HopfAlgebra.antipode k (twistR J) * J.qElem := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact hpull.trans (by rw [sweedlerPower_add_one_left_sum m (ℛ k ((ℛ k Λ).right i))])
      rw [Finset.sum_congr rfl hstep1, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
        show ((d + 2 : ℕ) : ℤ) = (m + 1) + 1 by omega,
        sweedlerPower_add_one_left_sum (m + 1) (ℛ k Λ)]

/-- **Theorem 3.4** (second form, `\label{cor03}`, `arXiv:2201.10710v1`): for a finite-dimensional
Hopf algebra $A$ over a field $k$, Drinfeld twist $J$ on $A$, left integral
$\Lambda \in \int_A^\ell$, and $n \in \mathbb{Z}$,
$P_n^J(\Lambda) = Q_J^{-1} P_n(\Lambda) S(R) Q_J$. -/
theorem sweedlerPower_drinfeldTwistDeform_eq_qInvElem_mul (J : TwistCocycle k A) {Λ : A}
    (hΛ : Λ ∈ TauCeti.leftIntegral k A) (n : ℤ) :
    (TwistDeform.algEquiv J)
        (sweedlerPower k (TwistDeform J) n (TwistDeform.ofHopf J Λ)) =
      J.qInvElem * sweedlerPower k A n Λ * HopfAlgebra.antipode k (twistR J) * J.qElem := by
  rw [sweedlerPower_drinfeldTwistDeform_eq_twistT_mul J hΛ n,
    qInvElem_mul_sweedlerPower_eq_twistT_mul J hΛ n]

/-- **Remark 3.5** (`arXiv:2201.10710v1`): when $A$ is unimodular, $P_n^J(\Lambda) = P_n(\Lambda)$
for every Drinfeld twist $J$ on $A$, left integral $\Lambda \in \int_A^\ell$, and
$n \in \mathbb{Z}$. -/
theorem sweedlerPower_drinfeldTwistDeform_eq_of_isUnimodular [Bialgebra.IsUnimodular k A]
    (J : TwistCocycle k A) {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) (n : ℤ) :
    (TwistDeform.algEquiv J)
        (sweedlerPower k (TwistDeform J) n (TwistDeform.ofHopf J Λ)) =
      sweedlerPower k A n Λ := by
  rw [sweedlerPower_drinfeldTwistDeform_eq_twistT_mul J hΛ n, twistT_eq_one_of_isUnimodular J,
    one_mul]

end Theorem34

end Papers.arxiv_2201_10710
