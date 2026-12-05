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

public import PaperLib.Algebra.HopfAlgebra.KillingForm
public import PaperLib.Algebra.HopfAlgebra.Radford
public import Papers.arxiv_2201_10710.TwistedSweedlerPower

import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Algebra.HopfAlgebra.Cointegral.MonoidAlgebra
import TauCeti.Algebra.HopfAlgebra.Integral.MonoidAlgebra

/-!
# Integrals in the Dual of Twisted Hopf Algebras, Indicators, and Killing Forms

Section 5 of Wang–Liu–Li (`arXiv:2201.10710v1`, `main.tex` lines 541–705): Theorem 5.1 & Remark 5.2
(`twistedRightCointegral`), Radford's formula `(5.1)` for `nthIndicator`, Theorem 5.3 & antipode
power traces, and Proposition 5.4 & Corollary 5.5 (`killingForm`, `killingRadical`).

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2201_10710

open Coalgebra HopfAlgebra TensorProduct MulOpposite TwistDeform
open Algebra.TensorProduct (tmul_mul_tmul)
open LinearMap (mul' mulLeft mulRight)

/-! ### 1. Theorem 5.1 & Remark 5.2: Right cointegrals of Drinfeld-twisted Hopf algebras -/
section Theorem51
variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

variable (k A) in
private noncomputable def s2Alg : A →ₐ[k] A := AlgHom.ofLinearMap (antipode k ∘ₗ antipode k)
  (by simp) fun _ _ ↦ by simp [antipode_mul_antidistrib]
@[simp] private lemma s2Alg_apply (a : A) : s2Alg k A a = antipode k (antipode k a) := rfl
private lemma comul_s2Alg (a : A) : comul (R := k) (s2Alg k A a) =
    TensorProduct.map (s2Alg k A).toLinearMap (s2Alg k A).toLinearMap (comul (R := k) a) := by
  classical rw [s2Alg_apply, TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply,
    TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, ← (ℛ k a).eq]; simp [map_sum]
private noncomputable def evalOp (φ : Module.Dual k A) (b : A) : A ⊗[k] Aᵐᵒᵖ →ₗ[k] A :=
  (opLinearEquiv k).symm.toLinearMap ∘ₗ (TensorProduct.lid k Aᵐᵒᵖ).toLinearMap ∘ₗ
    TensorProduct.map (φ ∘ₗ mulRight k b) LinearMap.id
@[simp] private lemma evalOp_tmul (φ : Module.Dual k A) (b u v : A) :
    evalOp φ b (u ⊗ₜ[k] op v) = φ (u * b) • v := rfl
variable [FiniteDimensional k A]

/-- Invertible shift $S^2(R^{-1}) S(Q_J^{-1}) Q_J \in A$ from Theorem 5.1 (`\label{th2}`). -/
noncomputable def twistedRightCointegralShift (J : TwistCocycle k A) : A :=
  antipode k (antipode k (twistRInv J)) * antipode k J.qInvElem * J.qElem
private noncomputable def shiftUnit (J : TwistCocycle k A) : Aˣ where
  val := twistedRightCointegralShift J
  inv := J.qInvElem * antipode k J.qElem * antipode k (antipode k (twistR J))
  val_inv := by simp only [twistedRightCointegralShift, mul_assoc]; rw [← mul_assoc J.qElem,
    J.qElem_mul_qInvElem, one_mul, ← mul_assoc (antipode k J.qInvElem), ← antipode_mul_antidistrib,
    J.qElem_mul_qInvElem, antipode_one, one_mul, ← antipode_mul_antidistrib,
    ← antipode_mul_antidistrib, twistRInv_mul_twistR, antipode_one, antipode_one]
  inv_val := by simp only [twistedRightCointegralShift, mul_assoc]; rw [
    ← mul_assoc (antipode k (antipode k _)), ← antipode_mul_antidistrib, ← antipode_mul_antidistrib,
    twistR_mul_twistRInv, antipode_one, antipode_one, one_mul, ← mul_assoc (antipode k J.qElem),
    ← antipode_mul_antidistrib, J.qInvElem_mul_qElem, antipode_one, one_mul, J.qInvElem_mul_qElem]
private lemma shift_mul_inv (J : TwistCocycle k A) :
    twistedRightCointegralShift J * (shiftUnit J).inv = 1 := (shiftUnit J).val_inv
private lemma shift_cancel (J : TwistCocycle k A) (u : A) : twistedRightCointegralShift J *
    (J.qInvElem * (antipode k J.qElem * (antipode k (antipode k (twistR J)) * u))) = u := by
  rw [← mul_assoc J.qInvElem, ← mul_assoc (J.qInvElem * _), ← mul_assoc]
  exact (congrArg (· * u) (shift_mul_inv J)).trans (one_mul u)

/-- `twistedRightCointegralShift J` is a unit in $A$. -/
theorem isUnit_twistedRightCointegralShift (J : TwistCocycle k A) :
    IsUnit (twistedRightCointegralShift J) := (shiftUnit J).isUnit

/-- Counitality $\varepsilon(S^2(R^{-1}) S(Q_J^{-1}) Q_J) = 1$. -/
@[simp] theorem counit_twistedRightCointegralShift (J : TwistCocycle k A) :
    counit (R := k) (twistedRightCointegralShift J) = 1 := by
  have hpure (z : A ⊗[k] A) : counit (R := k) (twistRAlgHom k A z) = modularChar k A
      ((TensorProduct.rid k A).toLinearMap (TensorProduct.map LinearMap.id (counit (R := k)) z)) :=
    TensorProduct.inductionOn z (fun _ _ ↦ by simp [mul_comm]) fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]
  have hR : counit (R := k) (twistRInv J) = 1 := (hpure J.val.val).trans (by simp [J.counit_right])
  simp [twistedRightCointegralShift, hR]

/-- Twisted functional $\varphi^J := \varphi \leftharpoonup S^2(R^{-1}) S(Q_J^{-1}) Q_J$. -/
noncomputable def twistedRightCointegral (J : TwistCocycle k A) (φ : Module.Dual k A) :
    Module.Dual k (TwistDeform J) :=
  φ ∘ₗ mulLeft k (twistedRightCointegralShift J) ∘ₗ (algEquiv J).toLinearMap

@[simp, grind =] theorem twistedRightCointegral_apply (J : TwistCocycle k A)
    (φ : Module.Dual k A) (x : TwistDeform J) :
    twistedRightCointegral J φ x = φ (twistedRightCointegralShift J * x.toHopf) := rfl

/-- On any left integral $\Lambda \in \int_A^\ell$, $\varphi^J(\Lambda) = \varphi(\Lambda)$. -/
theorem twistedRightCointegral_ofHopf_leftIntegral (J : TwistCocycle k A)
    (φ : Module.Dual k A) {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) :
    twistedRightCointegral J φ (ofHopf J Λ) = φ Λ := by
  rw [twistedRightCointegral_apply, toHopf_ofHopf, TauCeti.mem_leftIntegral_iff.mp hΛ,
    counit_twistedRightCointegralShift, one_smul]

/-- Left-translating a nonzero functional by `twistedRightCointegralShift J` stays nonzero. -/
theorem twistedRightCointegral_ne_zero (J : TwistCocycle k A) {φ : Module.Dual k A} (hφ : φ ≠ 0) :
    twistedRightCointegral J φ ≠ 0 := fun h0 ↦ hφ <| LinearMap.ext fun a ↦ by
  have h := LinearMap.congr_fun h0 (ofHopf J ((shiftUnit J).inv * a))
  rwa [twistedRightCointegral_apply, toHopf_ofHopf, LinearMap.zero_apply, ← mul_assoc,
    shift_mul_inv, one_mul] at h
section OpWrappers
variable (k A)
private noncomputable def sInvOp : A →ₐ[k] Aᵐᵒᵖ := AlgHom.ofLinearMap
  ((opLinearEquiv k).toLinearMap ∘ₗ invAntipode k A) (by simp) fun _ _ ↦ by
    simp [invAntipode_mul, ← op_mul]
private noncomputable def idSInvOp : A ⊗[k] A →ₐ[k] A ⊗[k] Aᵐᵒᵖ :=
  Algebra.TensorProduct.map (AlgHom.id k A) (sInvOp k A)
private noncomputable def comulSInvOp : A →ₐ[k] A ⊗[k] Aᵐᵒᵖ :=
  (idSInvOp k A).comp (Bialgebra.comulAlgHom k A)
private noncomputable def wrapL : A ⊗[k] A →ₗ[k] A ⊗[k] Aᵐᵒᵖ :=
  mul' k (A ⊗[k] Aᵐᵒᵖ) ∘ₗ (TensorProduct.comm k (A ⊗[k] Aᵐᵒᵖ) _).toLinearMap ∘ₗ TensorProduct.map
    (comulSInvOp k A).toLinearMap (TensorProduct.mk k A Aᵐᵒᵖ 1 ∘ₗ (opLinearEquiv k).toLinearMap)
private noncomputable def wrapR : A ⊗[k] A →ₗ[k] A ⊗[k] Aᵐᵒᵖ :=
  mul' k (A ⊗[k] Aᵐᵒᵖ) ∘ₗ TensorProduct.map (comulSInvOp k A).toLinearMap
    (TensorProduct.mk k A Aᵐᵒᵖ 1 ∘ₗ (opLinearEquiv k).toLinearMap)
end OpWrappers
@[simp] private lemma sInvOp_apply (a : A) : sInvOp k A a = op (invAntipode k A a) := rfl
@[simp] private lemma idSInvOp_tmul (x y : A) :
    idSInvOp k A (x ⊗ₜ[k] y) = x ⊗ₜ[k] op (invAntipode k A y) := rfl
@[simp] private lemma wrapL_tmul (p₁ p₂ : A) :
    wrapL k A (p₁ ⊗ₜ[k] p₂) = ((1 : A) ⊗ₜ[k] op p₂) * comulSInvOp k A p₁ := rfl
@[simp] private lemma wrapR_tmul (q₁ q₂ : A) :
    wrapR k A (q₁ ⊗ₜ[k] q₂) = comulSInvOp k A q₁ * ((1 : A) ⊗ₜ[k] op q₂) := rfl
private lemma strong_inv_evalOp {φ : Module.Dual k A} (hφ : TauCeti.IsRightCointegral φ)
    (b p₂ q₂ a : A) : q₂ * TensorProduct.lid k A ((φ ∘ₗ mulLeft k a).rTensor A (comul b)) * p₂ =
      evalOp φ b (((1 : A) ⊗ₜ[k] op p₂) * comulSInvOp k A a * ((1 : A) ⊗ₜ[k] op q₂)) := by
  classical
  have hL : TensorProduct.lid k A ((φ ∘ₗ mulLeft k a).rTensor A (comul (R := k) b)) =
      ∑ j ∈ (ℛ k b).index, φ (a * (ℛ k b).left j) • (ℛ k b).right j := by
    rw [← (ℛ k b).eq, map_sum, map_sum]; rfl
  rw [hL, isRightCointegral_strong_invariance_invAntipode hφ (ℛ k a) (ℛ k b)]
  simp only [comulSInvOp, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← (ℛ k a).eq, map_sum,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [tmul_mul_tmul, ← op_mul, mul_assoc]
omit [FiniteDimensional k A] in
private lemma comul_antipode_qInvElem_mul_qElem (J : TwistCocycle k A) :
    comul (R := k) (antipode k J.qInvElem * J.qElem) =
      Algebra.TensorProduct.map (s2Alg k A) (s2Alg k A) J.val.val * ((antipode k J.qInvElem *
        J.qElem) ⊗ₜ[k] (antipode k J.qInvElem * J.qElem)) * J.val.inv := by
  let swapS := TensorProduct.map (antipode k) (antipode k) ∘ₗ (TensorProduct.comm k A A).toLinearMap
  have hanti (u v : A ⊗[k] A) : swapS (u * v) = swapS v * swapS u :=
    TensorProduct.inductionOn u (fun _ _ ↦ TensorProduct.inductionOn v
      (fun _ _ ↦ by simp [swapS, tmul_mul_tmul, antipode_mul_antidistrib])
      fun _ _ h₁ h₂ ↦ by simp only [mul_add, map_add, add_mul, h₁, h₂])
      fun _ _ h₁ h₂ ↦ by simp only [add_mul, map_add, mul_add, h₁, h₂]
  have hsq (z : A ⊗[k] A) : swapS (swapS z) = Algebra.TensorProduct.map (s2Alg k A) (s2Alg k A) z :=
    TensorProduct.inductionOn z (fun _ _ ↦ rfl) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  have hcancel : swapS J.val.val * swapS J.val.inv = 1 := by
    rw [← hanti, J.val.inv_val]; change swapS (1 ⊗ₜ[k] 1) = 1 ⊗ₜ[k] 1; simp [swapS]
  rw [Bialgebra.comul_mul, TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, J.comul_qInvElem,
    J.comul_qElem]; change swapS (J.val.val * (J.qInvElem ⊗ₜ[k] J.qInvElem) * swapS J.val.val) *
      (swapS J.val.inv * (J.qElem ⊗ₜ[k] J.qElem) * J.val.inv) = _
  rw [hanti, hanti, hsq, show swapS (J.qInvElem ⊗ₜ[k] J.qInvElem) =
    antipode k J.qInvElem ⊗ₜ[k] antipode k J.qInvElem from rfl]; simp only [mul_assoc]
  rw [← mul_assoc (swapS J.val.val), hcancel, one_mul,
    ← mul_assoc (antipode k J.qInvElem ⊗ₜ[k] antipode k J.qInvElem), tmul_mul_tmul]
private lemma modularShiftRight_cocycle_eq (J : TwistCocycle k A) :
    (modularShiftRight k A).rTensor A J.val.val * (s2Alg k A (twistRInv J) ⊗ₜ[k] 1) =
      (s2Alg k A).toLinearMap.rTensor A (comul (R := k) (twistRInv J)) *
        (s2Alg k A).toLinearMap.rTensor A J.val.val := by
  let αS2 : A ⊗[k] A →ₐ[k] A := (s2Alg k A).comp (twistRAlgHom k A)
  let assocA := Algebra.TensorProduct.assoc k k k A A A; let Φ : A ⊗[k] (A ⊗[k] A) →ₐ[k] A ⊗[k] A :=
    (Algebra.TensorProduct.map αS2 (AlgHom.id k A)).comp assocA.symm.toAlgHom
  have hα (a : A) : αS2 (comul (R := k) a) = modularShiftRight k A a := by
    classical rw [modularShiftRight_apply_sum (ℛ k a), ← (ℛ k a).eq, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [αS2]
  have hL (z : A ⊗[k] A) : Algebra.TensorProduct.map αS2 (AlgHom.id k A)
      ((comul (R := k)).rTensor A z) = (modularShiftRight k A).rTensor A z :=
    TensorProduct.inductionOn z (fun _ _ ↦ by simp [hα]) fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]
  have hR₁ (z : A ⊗[k] A) : Φ ((comul (R := k)).lTensor A z) =
      (s2Alg k A).toLinearMap.rTensor A (comul (R := k) (twistRAlgHom k A z)) :=
    TensorProduct.inductionOn z (fun _ y ↦ by
      classical rw [LinearMap.lTensor_tmul, twistRAlgHom_tmul, map_smul, map_smul, ← (ℛ k y).eq]
      simp [Φ, assocA, αS2, tmul_sum, map_sum, Finset.smul_sum, smul_tmul'])
      fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]
  have hR₂ (z : A ⊗[k] A) : Φ ((1 : A) ⊗ₜ[k] z) = (s2Alg k A).toLinearMap.rTensor A z :=
    TensorProduct.inductionOn z (fun _ _ ↦ by simp [Φ, assocA, αS2])
      fun _ _ h₁ h₂ ↦ by simp only [tmul_add, map_add, h₁, h₂]
  have hc := congrArg Φ J.cocycle; rw [map_mul Φ, hR₁, hR₂] at hc
  refine (?_ : Φ (assocA (_ * (J.val.val ⊗ₜ[k] (1 : A)))) = _).symm.trans hc
  change Algebra.TensorProduct.map αS2 (AlgHom.id k A)
    (assocA.symm (assocA ((comul (R := k)).rTensor A J.val.val * (J.val.val ⊗ₜ[k] 1)))) = _
  rw [AlgEquiv.symm_apply_apply, map_mul, hL, Algebra.TensorProduct.map_tmul]; rfl
private lemma wrapL_comul_s2Alg (r : A) :
    wrapL k A ((s2Alg k A).toLinearMap.rTensor A (comul (R := k) r)) = s2Alg k A r ⊗ₜ[k] 1 := by
  classical let rr := ℛ k r; let P : A ⊗[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] Aᵐᵒᵖ :=
    TensorProduct.map (s2Alg k A).toLinearMap ((opLinearEquiv k).toLinearMap ∘ₗ twistQMap k A)
  have hc := congrArg P (Coalgebra.sum_tmul_tmul_eq rr (fun i ↦ ℛ k (rr.left i))
    fun i ↦ ℛ k (rr.right i)); refine (?_ : _ = P _).trans (hc.trans ?_)
  · conv_lhs => rw [← rr.eq]
    simp only [map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, wrapL_tmul, comulSInvOp,
      AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [comul_s2Alg, ← (ℛ k (rr.left i)).eq]
    simp [P, map_sum, Finset.mul_sum, tmul_mul_tmul, ← op_mul]
  · have hstep : ∀ i ∈ rr.index, P (∑ j ∈ (ℛ k (rr.right i)).index,
        rr.left i ⊗ₜ[k] ((ℛ k (rr.right i)).left j ⊗ₜ[k] (ℛ k (rr.right i)).right j)) =
        (counit (R := k) (rr.right i) • s2Alg k A (rr.left i)) ⊗ₜ[k] 1 := fun i _ ↦ by
      rw [← TensorProduct.tmul_sum, (ℛ k (rr.right i)).eq]
      simp only [P, AlgHom.toLinearMap_apply, TensorProduct.map_tmul, LinearMap.comp_apply,
        LinearEquiv.coe_coe, twistQMap_def, mul_antipode_rTensor_comul_apply,
        Algebra.algebraMap_eq_smul_one, map_smul, tmul_smul, smul_tmul]; rfl
    rw [map_sum, Finset.sum_congr rfl hstep, ← TensorProduct.sum_tmul]
    simp_rw [← map_smul, ← map_sum]; exact congrArg (fun x ↦ s2Alg k A x ⊗ₜ[k] (1 : Aᵐᵒᵖ)) (by
      simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
        congrArg (TensorProduct.rid k A) (Coalgebra.sum_tmul_counit_eq (R := k) rr))
private lemma wrapL_mul_of_tmul_one {u : A ⊗[k] A} {x : A}
    (hu : wrapL k A u = x ⊗ₜ[k] (1 : Aᵐᵒᵖ)) (w : A ⊗[k] A) :
    wrapL k A (u * w) = (x ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * wrapL k A w :=
  TensorProduct.inductionOn w (fun w₁ w₂ ↦ by
    have hstep (v : A ⊗[k] A) :
        wrapL k A (v * (w₁ ⊗ₜ[k] w₂)) = ((1 : A) ⊗ₜ[k] op w₂) * wrapL k A v * comulSInvOp k A w₁ :=
      TensorProduct.inductionOn v
        (fun _ _ ↦ by simp only [tmul_mul_tmul, wrapL_tmul, map_mul, op_mul, ← mul_assoc, one_mul])
        fun _ _ h₁ h₂ ↦ by simp only [add_mul, mul_add, map_add, h₁, h₂]
    rw [hstep u, hu, wrapL_tmul]; simp only [← mul_assoc, tmul_mul_tmul, mul_one, one_mul])
    fun _ _ h₁ h₂ ↦ by simp only [mul_add, map_add, h₁, h₂]
private lemma wrapL_s2Alg_val (J : TwistCocycle k A) :
    wrapL k A ((s2Alg k A).toLinearMap.rTensor A J.val.val) = ((1 : A) ⊗ₜ[k] op J.qElem) *
      idSInvOp k A (Algebra.TensorProduct.map (s2Alg k A) (s2Alg k A) J.val.inv) := by
  let S2op : A ⊗[k] A →ₗ[k] A ⊗[k] Aᵐᵒᵖ :=
    TensorProduct.map (s2Alg k A).toLinearMap (opLinearEquiv k).toLinearMap
  have hL (z : A ⊗[k] A) : wrapL k A ((s2Alg k A).toLinearMap.rTensor A z) = S2op
      (((twistQMap k A).lTensor A)
        (Algebra.TensorProduct.assoc k k k A A A ((comul (R := k)).rTensor A z))) :=
    TensorProduct.inductionOn z (fun x _ ↦ by
      classical simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, wrapL_tmul,
        comulSInvOp, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
      rw [comul_s2Alg, ← (ℛ k x).eq, map_sum, map_sum, Finset.mul_sum, TensorProduct.sum_tmul]
      simp [S2op, map_sum, tmul_mul_tmul, ← op_mul]) fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]
  have hR (z : A ⊗[k] A) : S2op ((antipode k).lTensor A z * ((1 : A) ⊗ₜ[k] J.qElem)) = ((1 : A)
      ⊗ₜ[k] op J.qElem) * idSInvOp k A (Algebra.TensorProduct.map (s2Alg k A) (s2Alg k A) z) :=
    TensorProduct.inductionOn z (fun _ _ ↦ by simp [S2op, tmul_mul_tmul])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, add_mul, mul_add, h₁, h₂]
  rw [hL, J.comul_left_antipode_mul_eq, hR]
private lemma wrapR_inv (J : TwistCocycle k A) : wrapR k A J.val.inv =
    idSInvOp k A J.val.val * ((1 : A) ⊗ₜ[k] op (invAntipode k A J.qInvElem)) := by
  have hL (z : A ⊗[k] A) : wrapR k A z = idSInvOp k A (((twistQInvMap k A).lTensor A)
      (Algebra.TensorProduct.assoc k k k A A A ((comul (R := k)).rTensor A z))) :=
    TensorProduct.inductionOn z (fun q₁ _ ↦ by
      classical simp only [LinearMap.rTensor_tmul, wrapR_tmul, comulSInvOp, AlgHom.comp_apply,
        Bialgebra.comulAlgHom_apply, ← (ℛ k q₁).eq, TensorProduct.sum_tmul, map_sum, Finset.sum_mul]
      simp [tmul_mul_tmul, ← op_mul, invAntipode_mul]) fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]
  rw [hL, J.comul_left_mul_antipode_inv_eq, map_mul, idSInvOp_tmul]

/-- **Theorem 5.1** (`\label{th2}`, `arXiv:2201.10710v1`): $\varphi^J$ is a right cointegral. -/
theorem isRightCointegral_twistedRightCointegral (J : TwistCocycle k A) {φ : Module.Dual k A}
    (hφ : TauCeti.IsRightCointegral φ) :
    TauCeti.IsRightCointegral (twistedRightCointegral J φ) := by
  rw [TauCeti.isRightCointegral_def]; intro x; apply (algEquiv J).injective
  let b := x.toHopf; let t := antipode k J.qInvElem * J.qElem
  have hproj : (algEquiv J) (TensorProduct.lid k (TwistDeform J)
      ((twistedRightCointegral J φ).rTensor (TwistDeform J) (comul (R := k) x))) =
      TensorProduct.lid k A ((φ ∘ₗ mulLeft k (twistedRightCointegralShift J)).rTensor A
        (J.val.inv * comul (R := k) b * J.val.val)) := by
    rw [show x = ofHopf J b from rfl, comul_ofHopf]
    exact TensorProduct.inductionOn (J.val.inv * comul (R := k) b * J.val.val)
      (fun _ _ ↦ rfl) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  rw [hproj, map_smul, map_one, twistedRightCointegral_apply]
  have hstep1 (z₁ z₂ : A ⊗[k] A) : TensorProduct.lid k A ((φ ∘ₗ mulLeft k
      (twistedRightCointegralShift J)).rTensor A (z₂ * comul (R := k) b * z₁)) = evalOp φ b
        (wrapL k A ((modularShiftRight k A).rTensor A z₁ * (s2Alg k A (twistRInv J) ⊗ₜ[k] 1)) *
        comulSInvOp k A t * wrapR k A z₂) :=
    TensorProduct.inductionOn z₁ (fun j₁ j₂ ↦ TensorProduct.inductionOn z₂ (fun q₁ q₂ ↦ by
      simp only [LinearMap.rTensor_tmul, tmul_mul_tmul, mul_one, wrapL_tmul, wrapR_tmul]
      have hs := strong_inv_evalOp hφ b j₂ q₂
        (modularShiftRight k A j₁ * s2Alg k A (twistRInv J) * t * q₁)
      rw [map_mul (comulSInvOp k A), map_mul (comulSInvOp k A)] at hs
      refine (?_ : _ = q₂ * TensorProduct.lid k A ((φ ∘ₗ mulLeft k
          (modularShiftRight k A j₁ * s2Alg k A (twistRInv J) * t * q₁)).rTensor A
          (comul (R := k) b)) * j₂).trans (hs.trans (by simp only [mul_assoc]))
      refine TensorProduct.inductionOn (comul (R := k) b) (fun b₁ b₂ ↦ ?_)
        fun _ _ h₁ h₂ ↦ by simp only [mul_add, add_mul, map_add, h₁, h₂]
      simp only [tmul_mul_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, TensorProduct.lid_tmul, smul_mul_assoc, mul_smul_comm]
      congr 1; rw [show twistedRightCointegralShift J * (q₁ * b₁ * j₁) =
        (s2Alg k A (twistRInv J) * t * q₁ * b₁) * j₁ by
          simp only [twistedRightCointegralShift, s2Alg_apply, t, mul_assoc],
        isRightCointegral_mul_comm_modularShiftRight hφ]; simp only [mul_assoc])
      fun _ _ h₁ h₂ ↦ by simp only [add_mul, mul_add, map_add, h₁, h₂])
      fun _ _ h₁ h₂ ↦ by simp only [mul_add, map_add, add_mul, h₁, h₂]
  rw [hstep1 J.val.val J.val.inv, modularShiftRight_cocycle_eq,
    wrapL_mul_of_tmul_one (wrapL_comul_s2Alg (twistRInv J)), wrapL_s2Alg_val, wrapR_inv]
  let s2Map := Algebra.TensorProduct.map (s2Alg k A) (s2Alg k A)
  let M := idSInvOp k A (s2Map J.val.val); let M' := idSInvOp k A (s2Map J.val.inv)
  let N := idSInvOp k A J.val.val; let N' := idSInvOp k A J.val.inv
  have hcomul_t : comulSInvOp k A t = M * (t ⊗ₜ[k] op (invAntipode k A t)) * N' := by
    change idSInvOp k A (comul (R := k) t) = _
    rw [comul_antipode_qInvElem_mul_qElem J, map_mul, map_mul, idSInvOp_tmul]
  have hc₁ : M' * M = 1 := by dsimp [M, M', s2Map]; rw [← map_mul, ← map_mul]; simp
  have hc₂ : N' * N = 1 := by dsimp only [N, N']; rw [← map_mul, J.val.inv_val, map_one]
  have ht_inv : invAntipode k A J.qInvElem * invAntipode k A t * J.qElem = 1 := by
    simp only [t, invAntipode_mul, invAntipode_antipode, mul_assoc]
    rw [J.qInvElem_mul_qElem, mul_one, ← invAntipode_mul, J.qElem_mul_qInvElem, invAntipode_one]
  suffices hprod : ((s2Alg k A (twistRInv J) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) *
      (((1 : A) ⊗ₜ[k] op J.qElem) * M')) * comulSInvOp k A t *
      (N * ((1 : A) ⊗ₜ[k] op (invAntipode k A J.qInvElem))) =
      twistedRightCointegralShift J ⊗ₜ[k] op (1 : A) by rw [hprod, evalOp_tmul]
  rw [hcomul_t]; simp only [mul_assoc, ← mul_assoc M', hc₁, one_mul, ← mul_assoc N', hc₂]
  simp only [tmul_mul_tmul, ← op_mul, mul_one, one_mul, s2Alg_apply, twistedRightCointegralShift,
    t, ← mul_assoc, ht_inv]

/-- Nonzero combined form of **Theorem 5.1** (`\label{th2}`, `arXiv:2201.10710v1`). -/
theorem twistedRightCointegral_isRightCointegral_and_ne_zero (J : TwistCocycle k A)
    {φ : Module.Dual k A} (hφ : TauCeti.IsRightCointegral φ) (hne : φ ≠ 0) :
    TauCeti.IsRightCointegral (twistedRightCointegral J φ) ∧ twistedRightCointegral J φ ≠ 0 :=
  ⟨isRightCointegral_twistedRightCointegral J hφ, twistedRightCointegral_ne_zero J hne⟩

/-- **Remark 5.2** (`arXiv:2201.10710v1`, L588–590): unimodular formula for $\varphi^J$. -/
theorem twistedRightCointegral_apply_of_isUnimodular [Bialgebra.IsUnimodular k A]
    (J : TwistCocycle k A) (φ : Module.Dual k A) (x : TwistDeform J) :
    twistedRightCointegral J φ x = φ (antipode k J.qInvElem * J.qElem * x.toHopf) := by
  have h := twistR_mul_twistRInv J; rw [twistR_eq_one_of_isUnimodular, one_mul] at h
  simp [twistedRightCointegral_apply, twistedRightCointegralShift, h]
end Theorem51

/-! ### 2. The $n$-th indicator $\nu_n(A)$ and Radford formula `(5.1)` -/
/-- The $n$-th indicator $\nu_n(A) := \mathrm{tr}(S \circ P_{n-1}) \in k$ (`arXiv:2201.10710v1`). -/
noncomputable def nthIndicator (k A : Type*) [Field k] [Ring A] [HopfAlgebra k A] (n : ℤ) :
    k :=
  LinearMap.trace k A (antipode k ∘ₗ sweedlerPower k A (n - 1))

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

/-- **Radford indicator formula** (`arXiv:2201.10710v1`, L595–613):
$\nu_n = (\varphi \circ S)P_n$. -/
theorem nthIndicator_eq_rightCointegral_antipode_sweedlerPower {φ : Module.Dual k A}
    (hφ : TauCeti.IsRightCointegral φ) {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A)
    (hpair : φ Λ = 1) (n : ℤ) : nthIndicator k A n = φ (antipode k (sweedlerPower k A n Λ)) := by
  classical rw [nthIndicator, trace_eq_rightCointegral_antipode_mul hφ hΛ hpair _ (ℛ k Λ)]
  conv_rhs => rw [← sub_add_cancel n 1, sweedlerPower_add_one_sum (n - 1) (ℛ k Λ), map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [LinearMap.comp_apply, ← antipode_mul_antidistrib]

/-- First piecewise branch of **Equation `(5.1)`** (`\label{equ01}`, $m \ge 1$). -/
theorem nthIndicator_natCast_of_one_le {φ : Module.Dual k A} (hφ : TauCeti.IsRightCointegral φ)
    {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) (hpair : φ Λ = 1) {m : ℕ} (hm : 1 ≤ m) :
    nthIndicator k A (m : ℤ) = φ (antipode k (iterComulMul k A m Λ)) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d + 1 := ⟨m - 1, by omega⟩
  rw [nthIndicator_eq_rightCointegral_antipode_sweedlerPower hφ hΛ hpair, sweedlerPower_natCast]

/-- Second piecewise branch of **Equation `(5.1)`** (`\label{equ01}`, $n = 0$). -/
theorem nthIndicator_zero {φ : Module.Dual k A} (hφ : TauCeti.IsRightCointegral φ) {Λ : A}
    (hΛ : Λ ∈ TauCeti.leftIntegral k A) (hpair : φ Λ = 1) :
    nthIndicator k A 0 = φ 1 * counit (R := k) Λ := by
  rw [nthIndicator_eq_rightCointegral_antipode_sweedlerPower hφ hΛ hpair, sweedlerPower_zero,
    map_smul, antipode_one, map_smul, smul_eq_mul, mul_comm]

/-- Third piecewise branch of **Equation `(5.1)`** (`\label{equ01}`, $m \ge 1$). -/
theorem nthIndicator_neg_natCast_of_one_le {φ : Module.Dual k A} (hφ : TauCeti.IsRightCointegral φ)
    {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) (hpair : φ Λ = 1) {m : ℕ} (hm : 1 ≤ m) :
    nthIndicator k A (-(m : ℤ)) = φ (antipode k (antipode k (iterComulMulRev k A m Λ))) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d + 1 := ⟨m - 1, by omega⟩
  rw [nthIndicator_eq_rightCointegral_antipode_sweedlerPower hφ hΛ hpair, sweedlerPower_neg_natCast]

/-- Specialization of `(5.1)` at $n = -1$: $\nu_{-1}(A) = (\varphi \circ S^2)(\Lambda)$. -/
theorem nthIndicator_neg_one {φ : Module.Dual k A} (hφ : TauCeti.IsRightCointegral φ) {Λ : A}
    (hΛ : Λ ∈ TauCeti.leftIntegral k A) (hpair : φ Λ = 1) :
    nthIndicator k A (-1) = φ (antipode k (antipode k Λ)) := by
  simpa using nthIndicator_neg_natCast_of_one_le hφ hΛ hpair (le_refl 1)

/-! ### 3. Theorem 5.3: Twist and isomorphism invariance of $\nu_n(A)$ and antipode power traces -/
private lemma exists_dual_pair : ∃ (φ : Module.Dual k A) (Λ : A),
    TauCeti.IsRightCointegral φ ∧ Λ ∈ TauCeti.leftIntegral k A ∧ φ Λ = 1 := by
  obtain ⟨φ, hφ_inv, hφ_ne⟩ := exists_ne_zero_isRightInvariantIntegral (k := k) (H := A)
  obtain ⟨⟨Λ, hΛ⟩, hpair, _⟩ :=
    (hφ_inv.isFrobeniusFunctional hφ_ne).existsUnique_leftIntegral_apply_eq_one
  exact ⟨φ, Λ, (LinearMap.isRightInvariantIntegral_iff_isRightCointegral φ).mp hφ_inv, hΛ, hpair⟩
private lemma modularDagger_antipode (a : A) :
    modularDagger k A (antipode k a) = modularShiftLeft k A a := by
  classical change (modularDagger k A).toLinearMap (antipode k a) = _
  rw [modularDagger_def, LinearMap.comp_apply, LinearMap.comp_apply,
    TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, modularShiftLeft_apply_sum (ℛ k a),
    ← (ℛ k a).eq, map_sum, map_sum, map_sum, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
omit [FiniteDimensional k A] in
private lemma sandwich_val_inv (J : TwistCocycle k A) (m : A) {SJ SK : Finset (A × A)}
    (hSJ : J.val.val = ∑ p ∈ SJ, p.1 ⊗ₜ[k] p.2) (hSK : J.val.inv = ∑ q ∈ SK, q.1 ⊗ₜ[k] q.2) :
    ∑ p ∈ SJ, ∑ q ∈ SK, (p.1 * q.1 * m) * antipode k (p.2 * q.2) = m := by
  let Ψ : A ⊗[k] A →ₗ[k] A := mul' k A ∘ₗ TensorProduct.map (mulRight k m) (antipode k)
  have h : Ψ (J.val.val * J.val.inv) = m := by simp [Ψ, Algebra.TensorProduct.one_def]
  rw [hSJ, hSK, Finset.sum_mul] at h
  simpa [Ψ, Finset.mul_sum, tmul_mul_tmul, map_sum, mul_assoc] using h
omit [FiniteDimensional k A] in
private lemma qInvElem_antipode_sandwich_val (J : TwistCocycle k A) :
    (mul' k A ∘ₗ TensorProduct.map (mulRight k J.qInvElem) (antipode k)) J.val.val = 1 := by
  obtain ⟨SJ, hSJ⟩ := TensorProduct.exists_finset J.val.val
  obtain ⟨SK, hSK⟩ := TensorProduct.exists_finset J.val.inv
  rw [hSJ, J.qInvElem_def, hSK]; simpa [Finset.mul_sum, Finset.sum_mul, map_sum,
    antipode_mul_antidistrib, mul_assoc] using sandwich_val_inv J 1 hSJ hSK

/-- **Theorem 5.3** (twist invariance, `arXiv:2201.10710v1`, L607–631): $\nu_n(A^J) = \nu_n(A)$. -/
theorem nthIndicator_drinfeldTwistDeform (J : TwistCocycle k A) (n : ℤ) :
    nthIndicator k (TwistDeform J) n = nthIndicator k A n := by
  obtain ⟨φ, Λ, hφ, hΛ, hpair⟩ := exists_dual_pair (k := k) (A := A)
  rw [nthIndicator_eq_rightCointegral_antipode_sweedlerPower
      (isRightCointegral_twistedRightCointegral J hφ) ((ofHopf_mem_leftIntegral_iff J Λ).mpr hΛ)
      ((twistedRightCointegral_ofHopf_leftIntegral J φ hΛ).trans hpair),
    nthIndicator_eq_rightCointegral_antipode_sweedlerPower hφ hΛ hpair,
    twistedRightCointegral_apply, toHopf_antipode, ← algEquiv_apply,
    sweedlerPower_drinfeldTwistDeform_eq_qInvElem_mul J hΛ n]
  have hcancel : twistedRightCointegralShift J * (J.qInvElem * antipode k
      (J.qInvElem * sweedlerPower k A n Λ * antipode k (twistR J) * J.qElem) * J.qElem) =
      antipode k (sweedlerPower k A n Λ) * antipode k J.qInvElem * J.qElem := by
    simp only [antipode_mul_antidistrib, mul_assoc]; exact shift_cancel J _
  rw [hcancel, J.qElem_def]
  have hpure (z : A ⊗[k] A) : φ (antipode k (sweedlerPower k A n Λ) * antipode k J.qInvElem *
      twistQMap k A z) = φ (antipode k (((mul' k A ∘ₗ TensorProduct.map (mulRight k J.qInvElem)
        (antipode k)) z) * sweedlerPower k A n Λ)) := TensorProduct.inductionOn z (fun x y ↦ by
      rw [twistQMap_tmul, ← mul_assoc, isRightCointegral_mul_comm_modularShiftRight hφ,
        ← antipode_modularShiftLeft]; congr 1
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mulRight_apply,
        LinearMap.mul'_apply]
      rw [show x * J.qInvElem * antipode k y * sweedlerPower k A n Λ = x * J.qInvElem *
        (sweedlerPower k A n Λ * modularShiftLeft k A y) by
          rw [← modularDagger_antipode, ← mul_sweedlerPower_leftIntegral hΛ n]; simp [mul_assoc]]
      simp only [antipode_mul_antidistrib, mul_assoc])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, mul_add, add_mul, h₁, h₂]
  rw [hpure J.val.val, qInvElem_antipode_sandwich_val J, one_mul]

omit [FiniteDimensional k A] in
/-- **Theorem 5.3** (bialgebra-isomorphism invariance, `arXiv:2201.10710v1`, lines 632–636). -/
theorem nthIndicator_congr {A' : Type*} [Ring A'] [HopfAlgebra k A']
    (e : A' ≃ₐc[k] A) (n : ℤ) : nthIndicator k A' n = nthIndicator k A n := by
  have hconj : e.toAlgEquiv.toLinearEquiv.conj (antipode k ∘ₗ sweedlerPower k A' (n - 1)) =
      antipode k ∘ₗ sweedlerPower k A (n - 1) := by
    ext x; change e (antipode k (sweedlerPower k A' (n - 1) (e.symm x))) =
      antipode k (sweedlerPower k A (n - 1) x)
    rw [← sweedlerPower_neg_one, map_sweedlerPower, sweedlerPower_neg_one, map_sweedlerPower,
      e.apply_symm_apply]
  rw [nthIndicator, nthIndicator, ← hconj, LinearMap.trace_conj']

omit [FiniteDimensional k A] in
/-- $\mathrm{tr}(S) = \nu_2(A)$ since $P_1 = \mathrm{id}_A$. -/
theorem trace_antipode_eq_nthIndicator_two :
    LinearMap.trace k A (antipode k) = nthIndicator k A 2 := by
  rw [nthIndicator, show sweedlerPower k A (2 - 1) = .id from LinearMap.ext sweedlerPower_one]; rfl

/-- Twist invariance $\mathrm{tr}(S^J) = \mathrm{tr}(S)$
(`arXiv:2201.10710v1`, line 639, $n = 1$). -/
theorem trace_antipode_drinfeldTwistDeform (J : TwistCocycle k A) :
    LinearMap.trace k (TwistDeform J) (antipode k) = LinearMap.trace k A (antipode k) := by
  rw [trace_antipode_eq_nthIndicator_two, trace_antipode_eq_nthIndicator_two,
    nthIndicator_drinfeldTwistDeform]

omit [FiniteDimensional k A] in
/-- $\mathrm{tr}(S^2) = \nu_0(A)$ since $P_{-1} = S$. -/
theorem trace_antipode_sq_eq_nthIndicator_zero :
    LinearMap.trace k A (antipode k ∘ₗ antipode k) = nthIndicator k A 0 := by
  rw [nthIndicator, show sweedlerPower k A (0 - 1) = _ from LinearMap.ext sweedlerPower_neg_one]

/-- Twist invariance $\mathrm{tr}((S^J)^2) = \mathrm{tr}(S^2)$ (`arXiv:2201.10710v1`, L639). -/
theorem trace_antipode_sq_drinfeldTwistDeform (J : TwistCocycle k A) :
    LinearMap.trace k (TwistDeform J) (antipode k ∘ₗ antipode k) =
      LinearMap.trace k A (antipode k ∘ₗ antipode k) := by
  rw [trace_antipode_sq_eq_nthIndicator_zero, trace_antipode_sq_eq_nthIndicator_zero,
    nthIndicator_drinfeldTwistDeform]
private lemma toHopf_invAntipode (J : TwistCocycle k A) (x : TwistDeform J) :
    (invAntipode k (TwistDeform J) x).toHopf =
      invAntipode k A J.qInvElem * invAntipode k A x.toHopf * invAntipode k A J.qElem := by
  have h : antipode k (invAntipode k (TwistDeform J) x) = antipode k (ofHopf J
      (invAntipode k A J.qInvElem * invAntipode k A x.toHopf * invAntipode k A J.qElem)) := by
    rw [antipode_invAntipode, antipode_ofHopf]; apply TwistDeform.ext; symm
    simp only [toHopf_ofHopf, antipode_mul_antidistrib, antipode_invAntipode, mul_assoc]
    rw [J.qInvElem_mul_qElem, mul_one, ← mul_assoc J.qInvElem, J.qInvElem_mul_qElem, one_mul]
  exact congrArg TwistDeform.toHopf
    ((bijective_antipode_of_finiteDimensional (k := k) (H := TwistDeform J)).injective h)
private noncomputable def reprLeftInt (J : TwistCocycle k A) {Λ : A}
    (hΛ : Λ ∈ TauCeti.leftIntegral k A) : Coalgebra.Repr k (ofHopf J Λ) (A × A) where
  index := (ℛ k Λ).index; left i := ofHopf J (J.qInvElem * (ℛ k Λ).left i)
  right i := ofHopf J ((ℛ k Λ).right i * antipode k (twistR J) * J.qElem); eq := by
    have hL (z : A ⊗[k] A) : z * comul (R := k) Λ = (twistQInvMap k A z ⊗ₜ[k] (1 : A)) * comul Λ :=
      TensorProduct.inductionOn z (fun x y ↦ by
        rw [twistQInvMap_tmul, show (x ⊗ₜ[k] y : A ⊗[k] A) = (x ⊗ₜ[k] 1) * (1 ⊗ₜ[k] y) by
          simp [tmul_mul_tmul], mul_assoc, ← leftIntegral_antipode_mul_comul hΛ y, ← mul_assoc,
          tmul_mul_tmul, one_mul]) fun _ _ h₁ h₂ ↦ by simp only [add_mul, map_add, add_tmul, h₁, h₂]
    let smulL : A ⊗[k] A →ₗ[k] A := mul' k A ∘ₗ TensorProduct.map (modularShiftLeft k A) .id
    have hR₁ (z : A ⊗[k] A) : comul (R := k) Λ * z = comul (R := k) Λ * ((1 : A) ⊗ₜ[k] smulL z) :=
      TensorProduct.inductionOn z (fun x y ↦ by
        dsimp [smulL]; rw [show (x ⊗ₜ[k] y : A ⊗[k] A) = (x ⊗ₜ[k] 1) * (1 ⊗ₜ[k] y) by
          simp [tmul_mul_tmul], ← mul_assoc, leftIntegral_comul_mul_right hΛ x, mul_assoc,
          tmul_mul_tmul, mul_one]) fun _ _ h₁ h₂ ↦ by simp only [mul_add, map_add, tmul_add, h₁, h₂]
    have haegn := congrArg (twistRAlgHom k A) J.comul_left_antipode_mul_eq
    have haL (z : A ⊗[k] A) : twistRAlgHom k A (((twistQMap k A).lTensor A)
        (Algebra.TensorProduct.assoc k k k A A A ((comul (R := k)).rTensor A z))) = smulL z :=
      TensorProduct.inductionOn z (fun x _ ↦ by
        classical dsimp [smulL]; rw [modularShiftLeft_apply_sum (ℛ k x), ← (ℛ k x).eq,
          TensorProduct.sum_tmul, map_sum, map_sum, map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp) fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]
    have haR (z : A ⊗[k] A) : twistRAlgHom k A ((antipode k).lTensor A z) =
        antipode k (twistRAlgHom k A z) := TensorProduct.inductionOn z
      (fun _ y ↦ (map_smul (antipode k) _ y).symm) fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]
    rw [haL J.val.val, map_mul, haR J.val.inv, show twistRAlgHom k A J.val.inv = twistR J from rfl,
      twistRAlgHom_tmul, map_one, one_smul] at haegn
    rw [comul_ofHopf, hL J.val.inv, ← J.qInvElem_def, mul_assoc, hR₁ J.val.val, haegn, ← (ℛ k Λ).eq]
    simp [Finset.mul_sum, Finset.sum_mul, tmul_mul_tmul, map_sum, algEquiv_symm_apply, mul_assoc]
private lemma trace_twist_eq_sum (J : TwistCocycle k A) {φ : Module.Dual k A}
    (hφ : TauCeti.IsRightCointegral φ) {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A)
    (hpair : φ Λ = 1) (F : TwistDeform J →ₗ[k] TwistDeform J) :
    LinearMap.trace k (TwistDeform J) F = ∑ i ∈ (ℛ k Λ).index, φ (antipode k
      ((ℛ k Λ).right i) * J.qElem * (F (ofHopf J (J.qInvElem * (ℛ k Λ).left i))).toHopf) := by
  classical rw [trace_eq_rightCointegral_antipode_mul
    (isRightCointegral_twistedRightCointegral J hφ) ((ofHopf_mem_leftIntegral_iff J Λ).mpr hΛ)
    ((twistedRightCointegral_ofHopf_leftIntegral J φ hΛ).trans hpair) F (reprLeftInt J hΛ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [reprLeftInt]; rw [twistedRightCointegral_apply, toHopf_mul, ← mul_assoc]; congr 2
  rw [toHopf_antipode, toHopf_ofHopf]; simp only [antipode_mul_antidistrib, mul_assoc]
  exact shift_cancel J _

/-- Twist invariance $\mathrm{tr}((S^J)^{-1}) = \mathrm{tr}(S^{-1})$
(`arXiv:2201.10710v1`, L639). -/
theorem trace_invAntipode_drinfeldTwistDeform (J : TwistCocycle k A) :
    LinearMap.trace k (TwistDeform J) (invAntipode k (TwistDeform J)) =
      LinearMap.trace k A (invAntipode k A) := by
  classical obtain ⟨φ, Λ, hφ, hΛ, hpair⟩ := exists_dual_pair (k := k) (A := A)
  rw [trace_twist_eq_sum J hφ hΛ hpair, trace_eq_rightCointegral_antipode_mul hφ hΛ hpair _ (ℛ k Λ)]
  have hterm : ∀ i ∈ (ℛ k Λ).index, φ (antipode k ((ℛ k Λ).right i) * J.qElem *
        (invAntipode k (TwistDeform J) (ofHopf J (J.qInvElem * (ℛ k Λ).left i))).toHopf) =
      φ (antipode k ((ℛ k Λ).right i) * (J.qElem * invAntipode k A J.qInvElem) *
        invAntipode k A ((ℛ k Λ).left i)) := fun _ _ ↦ by
    rw [toHopf_invAntipode, toHopf_ofHopf, invAntipode_mul]; congr 1
    simp only [mul_assoc]; rw [← invAntipode_mul, J.qElem_mul_qInvElem, invAntipode_one, mul_one]
  rw [Finset.sum_congr rfl hterm]; obtain ⟨SJ, hSJ⟩ := TensorProduct.exists_finset J.val.val
  let PE (m : A) : A ⊗[k] A →ₗ[k] k := φ ∘ₗ mul' k A ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ
    TensorProduct.map (invAntipode k A) (mulRight k m ∘ₗ antipode k)
  have hstep (x y : A) : PE (antipode k x * y * invAntipode k A J.qInvElem) (comul (R := k) Λ) =
      PE (invAntipode k A (x * J.qInvElem * antipode k y)) (comul (R := k) Λ) := by
    have h1 := congrArg (PE (y * invAntipode k A J.qInvElem))
      (leftIntegral_antipode_mul_comul hΛ x).symm
    have h2 := congrArg (PE (y * invAntipode k A J.qInvElem))
      (leftIntegral_comul_mul_right hΛ x).symm; rw [← (ℛ k Λ).eq] at h1 h2 ⊢
    simp only [Finset.mul_sum, Finset.sum_mul, tmul_mul_tmul, one_mul, mul_one, map_sum] at h1 h2 ⊢
    refine (Finset.sum_congr rfl fun _ _ ↦ by simp [PE, antipode_mul_antidistrib, mul_assoc]).trans
      (h1.trans <| (Finset.sum_congr rfl fun _ _ ↦ ?_).trans
        (h2.trans <| Finset.sum_congr rfl fun _ _ ↦ by simp [PE, invAntipode_mul, mul_assoc]))
    dsimp [PE]; rw [invAntipode_mul, invAntipode_antipode, ← mul_assoc,
      isRightCointegral_mul_comm_modularShiftRight hφ, ← antipode_modularShiftLeft]
    simp only [antipode_mul_antidistrib, mul_assoc]
  have hsum1 : ∑ p ∈ SJ, p.1 * J.qInvElem * antipode k p.2 = 1 := by
    simpa [hSJ, map_sum] using qInvElem_antipode_sandwich_val J
  trans ∑ p ∈ SJ, PE (antipode k p.1 * p.2 * invAntipode k A J.qInvElem) (comul (R := k) Λ)
  · rw [J.qElem_def, hSJ, map_sum, ← (ℛ k Λ).eq]
    simp only [twistQMap_tmul, Finset.sum_mul, Finset.mul_sum, map_sum, PE, LinearMap.comp_apply,
      LinearEquiv.coe_coe, TensorProduct.map_tmul, LinearMap.mulRight_apply,
      TensorProduct.comm_tmul, LinearMap.mul'_apply]; exact Finset.sum_comm
  · simp_rw [hstep, ← (ℛ k Λ).eq, map_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [PE, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      LinearMap.mulRight_apply, TensorProduct.comm_tmul, LinearMap.mul'_apply]
    rw [← map_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, hsum1, invAntipode_one, mul_one]

/-- $\mathrm{tr}(S^{-2}) = \nu_0(A)$ (`arXiv:2201.10710v1`, line 639). -/
theorem trace_invAntipode_sq_eq_nthIndicator_zero :
    LinearMap.trace k A (invAntipode k A ∘ₗ invAntipode k A) = nthIndicator k A 0 := by
  classical obtain ⟨φ, Λ, hφ, hΛ, hpair⟩ := exists_dual_pair (k := k) (A := A)
  rw [trace_eq_rightCointegral_antipode_mul hφ hΛ hpair _ (ℛ k Λ), nthIndicator_zero hφ hΛ hpair]
  have hshift (a : A) : modularShiftRight k A (invAntipode k A (invAntipode k A a)) =
      ∑ j ∈ (ℛ k a).index, modularChar k A ((ℛ k a).left j) • (ℛ k a).right j := by
    have hc : comul (R := k) (invAntipode k A (invAntipode k A a)) = TensorProduct.map
        (invAntipode k A ∘ₗ invAntipode k A) (invAntipode k A ∘ₗ invAntipode k A) (comul a) := by
      rw [invAntipode_comul_antidistrib_apply, invAntipode_comul_antidistrib_apply, ← (ℛ k a).eq]
      simp [map_sum]
    rw [modularShiftRight_def, LinearMap.comp_apply, LinearMap.comp_apply, hc, ← (ℛ k a).eq,
      map_sum, map_sum, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  let P : A ⊗[k] (A ⊗[k] A) →ₗ[k] k := φ ∘ₗ (TensorProduct.lid k A).toLinearMap ∘ₗ
    TensorProduct.map (modularChar k A).toLinearMap (mul' k A ∘ₗ (antipode k).lTensor A)
  have hc := congrArg P (Coalgebra.sum_tmul_tmul_eq (ℛ k Λ)
    (fun i ↦ ℛ k ((ℛ k Λ).left i)) fun i ↦ ℛ k ((ℛ k Λ).right i))
  trans ∑ i ∈ (ℛ k Λ).index, ∑ j ∈ (ℛ k ((ℛ k Λ).left i)).index,
    φ ((modularChar k A ((ℛ k ((ℛ k Λ).left i)).left j) •
      (ℛ k ((ℛ k Λ).left i)).right j) * antipode k ((ℛ k Λ).right i))
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [LinearMap.comp_apply,
      isRightCointegral_mul_comm_modularShiftRight hφ, hshift, Finset.sum_mul, map_sum]
  · refine (by simp [P, map_sum] : _ = P _).trans (hc.trans ?_); rw [map_sum]
    have hαΛ : modularChar k A Λ = counit (R := k) Λ := by
      have hm := (mul_eq_modularChar_smul hΛ Λ).symm.trans (TauCeti.mem_leftIntegral_iff.mp hΛ Λ)
      simpa only [map_smul, hpair, smul_eq_mul, mul_one] using congrArg φ hm
    trans ∑ i ∈ (ℛ k Λ).index, φ 1 * modularChar k A (counit (R := k) ((ℛ k Λ).right i) •
      (ℛ k Λ).left i)
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← TensorProduct.tmul_sum, (ℛ k ((ℛ k Λ).right i)).eq]
        simp only [P, LinearMap.comp_apply, AlgHom.toLinearMap_apply, TensorProduct.map_tmul,
          mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one, LinearEquiv.coe_coe,
          TensorProduct.lid_tmul, smul_smul, map_smul, smul_eq_mul]; ring
    · rw [← Finset.mul_sum, ← map_sum, ← hαΛ]; exact congrArg (fun x ↦ φ 1 * modularChar k A x) (by
        simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
          congrArg (TensorProduct.rid k A) (Coalgebra.sum_tmul_counit_eq (R := k) (ℛ k Λ)))

/-- Twist invariance $\mathrm{tr}((S^J)^{-2}) = \mathrm{tr}(S^{-2})$
(`arXiv:2201.10710v1`, L639). -/
theorem trace_invAntipode_sq_drinfeldTwistDeform (J : TwistCocycle k A) :
    LinearMap.trace k (TwistDeform J)
        (invAntipode k (TwistDeform J) ∘ₗ invAntipode k (TwistDeform J)) =
      LinearMap.trace k A (invAntipode k A ∘ₗ invAntipode k A) := by
  rw [trace_invAntipode_sq_eq_nthIndicator_zero, trace_invAntipode_sq_eq_nthIndicator_zero,
    nthIndicator_drinfeldTwistDeform]

/-! ### 4. Proposition 5.4 & Corollary 5.5: Twist invariance of the Killing form and radical -/
private lemma sum_antipode_mul_comm_leftIntegral {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A)
    (x y : A) : ∑ i ∈ (ℛ k Λ).index, antipode k ((ℛ k Λ).right i) * (x * y) * (ℛ k Λ).left i =
      ∑ i ∈ (ℛ k Λ).index, antipode k ((ℛ k Λ).right i) * (y * x) * (ℛ k Λ).left i := by
  classical let L : A ⊗[k] A →ₗ[k] A := mul' k A ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (mulRight k x ∘ₗ antipode k)
  have h := congrArg L (leftIntegral_antipode_mul_comul hΛ (invAntipode k A y))
  rw [antipode_invAntipode, ← (ℛ k Λ).eq] at h
  simpa only [L, Finset.mul_sum, tmul_mul_tmul, one_mul, map_sum, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mulRight_apply,
    TensorProduct.comm_tmul, LinearMap.mul'_apply, antipode_mul_antidistrib, antipode_invAntipode,
    mul_assoc] using h
private lemma sum_rightCointegral_antipode_mul_comm_right {φ : Module.Dual k A}
    (hφ : TauCeti.IsRightCointegral φ) {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) (m n z : A) :
    ∑ i ∈ (ℛ k Λ).index, φ (antipode k ((ℛ k Λ).right i) * m * (ℛ k Λ).left i * n * z) =
      ∑ i ∈ (ℛ k Λ).index, φ (antipode k ((ℛ k Λ).right i) * m * (ℛ k Λ).left i * z * n) := by
  classical let R : A ⊗[k] A →ₗ[k] k := φ ∘ₗ mulRight k n ∘ₗ mul' k A ∘ₗ
    (TensorProduct.comm k A A).toLinearMap ∘ₗ TensorProduct.map .id (mulRight k m ∘ₗ antipode k)
  have h := congrArg R (leftIntegral_comul_mul_right hΛ z).symm; rw [← (ℛ k Λ).eq] at h
  simp only [R, Finset.sum_mul, tmul_mul_tmul, mul_one, map_sum, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mulRight_apply,
    TensorProduct.comm_tmul, LinearMap.mul'_apply, antipode_mul_antidistrib,
    antipode_modularShiftLeft] at h
  refine (Finset.sum_congr rfl fun _ _ ↦ ?_).trans (h.trans <| Finset.sum_congr rfl fun _ _ ↦ ?_)
  · rw [isRightCointegral_mul_comm_modularShiftRight hφ]; simp only [mul_assoc]
  · simp only [mul_assoc]
private lemma trace_adjointRep_twist (J : TwistCocycle k A) (a : A) :
    LinearMap.trace k (TwistDeform J) (adjointRep k (TwistDeform J) (ofHopf J a)) =
      LinearMap.trace k A (adjointRep k A a) := by
  classical obtain ⟨φ, Λ, hφ, hΛ, hpair⟩ := exists_dual_pair (k := k) (A := A)
  rw [trace_twist_eq_sum J hφ hΛ hpair, trace_eq_rightCointegral_antipode_mul hφ hΛ hpair _ (ℛ k Λ)]
  obtain ⟨SJ, hSJ⟩ := TensorProduct.exists_finset J.val.val
  obtain ⟨SK, hSK⟩ := TensorProduct.exists_finset J.val.inv
  let raJ : Coalgebra.Repr k (ofHopf J a) ((A × A) × (A × A) × (A × A)) :=
    { index := SJ ×ˢ ((ℛ k a).index ×ˢ SK)
      left t := ofHopf J (t.2.2.1 * (ℛ k a).left t.2.1 * t.1.1)
      right t := ofHopf J (t.2.2.2 * (ℛ k a).right t.2.1 * t.1.2)
      eq := by rw [comul_ofHopf, hSK, ← (ℛ k a).eq, hSJ]; simp [Finset.sum_mul, Finset.mul_sum,
        tmul_mul_tmul, map_sum, Finset.sum_product, algEquiv_symm_apply, mul_assoc] }
  trans ∑ i ∈ (ℛ k Λ).index, ∑ p ∈ SJ, ∑ j ∈ (ℛ k a).index, ∑ q ∈ SK,
    φ (antipode k ((ℛ k Λ).right i) * J.qElem * (q.1 * (ℛ k a).left j * p.1) * (J.qInvElem *
      (ℛ k Λ).left i) * (J.qInvElem * antipode k (q.2 * (ℛ k a).right j * p.2) * J.qElem))
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [adjointRep_apply_sum raJ, ← algEquiv_apply, map_sum, Finset.mul_sum, map_sum]
    simp only [raJ, Finset.sum_product, algEquiv_apply, toHopf_mul, toHopf_antipode, toHopf_ofHopf,
      mul_assoc]
  · rw [Finset.sum_comm]; trans ∑ j ∈ (ℛ k a).index, ∑ p ∈ SJ, ∑ q ∈ SK, ∑ i ∈ (ℛ k Λ).index,
      φ (antipode k ((ℛ k Λ).right i) * (p.1 * q.1 * (ℛ k a).left j) * (ℛ k Λ).left i *
        (antipode k (p.2 * q.2) * antipode k ((ℛ k a).right j)))
    · rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      let n₁ := J.qInvElem * antipode k p.2 * antipode k ((ℛ k a).right j)
      let z₁ := antipode k q.2 * J.qElem
      have hpq : p.1 * J.qInvElem * (J.qElem * q.1 * (ℛ k a).left j) = p.1 * q.1 * (ℛ k a).left j :=
        by simp only [mul_assoc]; rw [← mul_assoc J.qInvElem, J.qInvElem_mul_qElem, one_mul]
      have hcomm := congrArg (fun s ↦ φ (s * n₁ * z₁))
        (sum_antipode_mul_comm_leftIntegral hΛ (J.qElem * q.1 * (ℛ k a).left j) (p.1 * J.qInvElem))
      rw [hpq] at hcomm; simp only [Finset.sum_mul, map_sum] at hcomm
      refine (Finset.sum_congr rfl fun _ _ ↦ by
        simp only [n₁, z₁, antipode_mul_antidistrib, mul_assoc]).trans (hcomm.trans <|
          (sum_rightCointegral_antipode_mul_comm_right hφ hΛ _ n₁ z₁).trans <|
            Finset.sum_congr rfl fun _ _ ↦ ?_)
      congr 1; simp only [n₁, z₁, antipode_mul_antidistrib, mul_assoc]
      rw [← mul_assoc J.qElem, J.qElem_mul_qInvElem, one_mul]
    · trans ∑ j ∈ (ℛ k a).index, ∑ i ∈ (ℛ k Λ).index, φ (antipode k ((ℛ k Λ).right i) *
        ((ℛ k a).left j * (ℛ k Λ).left i * antipode k ((ℛ k a).right j)))
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← sandwich_val_inv J ((ℛ k a).left j * (ℛ k Λ).left i) hSJ hSK]
        simp [Finset.mul_sum, Finset.sum_mul, map_sum, mul_assoc]
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [adjointRep_apply_sum (ℛ k a) ((ℛ k Λ).left i), Finset.mul_sum, map_sum]

/-- **Proposition 5.4** (`arXiv:2201.10710v1`, L679–700): twist invariance of `killingForm`. -/
theorem killingForm_drinfeldTwistDeform (J : TwistCocycle k A) (a b : A) :
    killingForm k (TwistDeform J) (ofHopf J a) (ofHopf J b) = killingForm k A a b := by
  rw [killingForm_apply, killingForm_apply, ← ofHopf_mul, trace_adjointRep_twist]

/-- **Proposition 5.4** (`arXiv:2201.10710v1`, L680, 700): $(A^J)^\perp = A^\perp$. -/
@[grind =] theorem ofHopf_mem_killingRadical_iff (J : TwistCocycle k A) (a : A) :
    ofHopf J a ∈ killingRadical k (TwistDeform J) ↔ a ∈ killingRadical k A := by
  simp only [mem_killingRadical_iff]; refine ⟨fun h b ↦ ?_, fun h x ↦ ?_⟩
  · rw [← killingForm_drinfeldTwistDeform J a b]; exact h _
  · rw [← ofHopf_toHopf x, killingForm_drinfeldTwistDeform]; exact h _

/-- Canonical $k$-linear isomorphism `(A^J)⊥ ≃ₗ[k] A⊥` (Proposition 5.4). -/
noncomputable def killingRadicalDrinfeldTwistEquiv (J : TwistCocycle k A) :
    killingRadical k (TwistDeform J) ≃ₗ[k] killingRadical k A where
  toFun x := ⟨x.1.toHopf, (ofHopf_mem_killingRadical_iff J x.1.toHopf).mp x.2⟩
  invFun a := ⟨ofHopf J a.1, (ofHopf_mem_killingRadical_iff J a.1).mpr a.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := Subtype.ext rfl

/-- Drinfeld twisting preserves $\dim_k(A^\perp)$ (Proposition 5.4 / Corollary 5.5). -/
theorem finrank_killingRadical_drinfeldTwistDeform (J : TwistCocycle k A) :
    Module.finrank k (killingRadical k (TwistDeform J)) =
      Module.finrank k (killingRadical k A) := (killingRadicalDrinfeldTwistEquiv J).finrank_eq

/-- **Corollary 5.5** (`arXiv:2201.10710v1`, L703–705): gauge invariance of $\dim_k(A^\perp)$. -/
theorem finrank_killingRadical_eq_of_bialgEquiv_drinfeldTwistDeform {A' : Type*} [Ring A']
    [HopfAlgebra k A'] (J : TwistCocycle k A) (e : A' ≃ₐc[k] TwistDeform J) :
    Module.finrank k (killingRadical k A') = Module.finrank k (killingRadical k A) :=
  e.finrank_killingRadical_eq.trans (finrank_killingRadical_drinfeldTwistDeform J)

/-! ### 5. Non-vacuity witness on `kleinFourDrinfeldTwist` -/
/-- Joint non-vacuity witness instantiating **Theorem 5.1**, **Theorem 5.3**, and
**Proposition 5.4** on `kleinFourDrinfeldTwist` ($Q_J \neq 1$) over $\mathbb{Q}[V_4]$. -/
theorem kleinFourDrinfeldTwist_section5_witness :
    let V4 := Multiplicative (ZMod 2 × ZMod 2); let A := MonoidAlgebra ℚ V4
    let J := kleinFourDrinfeldTwist; J ≠ TwistCocycle.trivial ℚ A ∧ J.qElem ≠ 1 ∧
      (∃ (φ : Module.Dual ℚ A) (Λ : A), TauCeti.IsRightCointegral φ ∧ φ ≠ 0 ∧
        Λ ∈ TauCeti.leftIntegral ℚ A ∧ φ Λ = 1 ∧
        TauCeti.IsRightCointegral (twistedRightCointegral J φ) ∧
        twistedRightCointegral J φ ≠ 0 ∧ twistedRightCointegral J φ (ofHopf J Λ) = 1) ∧
      (∀ n : ℤ, nthIndicator ℚ (TwistDeform J) n = nthIndicator ℚ A n) ∧
      nthIndicator ℚ (TwistDeform J) 2 = 4 ∧
      killingForm ℚ (TwistDeform J) 1 1 = 4 ∧
      Module.finrank ℚ (killingRadical ℚ (TwistDeform J)) =
        Module.finrank ℚ (killingRadical ℚ A) := by
  let V4 := Multiplicative (ZMod 2 × ZMod 2); let A := MonoidAlgebra ℚ V4
  let J := kleinFourDrinfeldTwist; let φ : Module.Dual ℚ A := (MonoidAlgebra.basis V4 ℚ).coord 1
  let Λ : A := ∑ g : V4, MonoidAlgebra.single g (1 : ℚ)
  have hφ : TauCeti.IsRightCointegral φ := TauCeti.isRightCointegral_monoidAlgebra_coord_one
  have hΛ : Λ ∈ TauCeti.leftIntegral ℚ A := MonoidAlgebra.sum_single_one_mem_leftIntegral ℚ V4
  have hpair : φ Λ = 1 := by simp [φ, Λ, map_sum, ← MonoidAlgebra.basis_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hφ_ne : φ ≠ 0 := fun h0 ↦ one_ne_zero (hpair.symm.trans (LinearMap.congr_fun h0 Λ))
  have hfinrank : Module.finrank ℚ A = 4 := by rw [Module.finrank_eq_card_basis
    (MonoidAlgebra.basis V4 ℚ), Fintype.card_congr Multiplicative.toAdd, Fintype.card_prod]; rfl
  have hant_id : (antipode ℚ : A →ₗ[ℚ] A) = .id := (MonoidAlgebra.basis V4 ℚ).ext fun g ↦ by
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.antipode_single, CommSemiring.antipode_eq_id]
    exact congrArg (fun x ↦ MonoidAlgebra.single x 1) (Multiplicative.toAdd.injective <| by
      rw [toAdd_inv]; generalize Multiplicative.toAdd g = p; fin_cases p <;> decide)
  have hν2 : nthIndicator ℚ (TwistDeform J) 2 = 4 := by
    rw [nthIndicator_drinfeldTwistDeform, ← trace_antipode_eq_nthIndicator_two, hant_id,
      LinearMap.trace_id, hfinrank]; norm_num
  have hκ11 : killingForm ℚ (TwistDeform J) 1 1 = 4 := by
    rw [← ofHopf_one J, killingForm_drinfeldTwistDeform, killingForm_apply, mul_one, adjointRep_one,
      LinearMap.trace_one, hfinrank]; norm_num
  exact ⟨kleinFourDrinfeldTwist_ne_trivial, qElem_kleinFourDrinfeldTwist_ne_one,
    ⟨φ, Λ, hφ, hφ_ne, hΛ, hpair, isRightCointegral_twistedRightCointegral J hφ,
      twistedRightCointegral_ne_zero J hφ_ne,
      (twistedRightCointegral_ofHopf_leftIntegral J φ hΛ).trans hpair⟩,
    nthIndicator_drinfeldTwistDeform J, hν2, hκ11, finrank_killingRadical_drinfeldTwistDeform J⟩
end Papers.arxiv_2201_10710
