module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikken Prima Puspita, Indah Emilia
   Wijayanti, Budi Surodjo, "Continuous Comodules", arXiv:2204.03220,
   https://arxiv.org/abs/2204.03220v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_03220.Defs
public import Mathlib.Basic.Real.Basic

/-!
# Clean Comodules, Clean Coalgebras, and Decomposition Criteria (`arXiv:2204.03220v1`)

Sections 1 and 2 of Nikken Prima Puspita, Indah Emilia Wijayanti, and Budi Surodjo,
*Continuous Comodules* (`arXiv:2204.03220v1`,
`Continuous_Comodules.tex`, lines 1–287), formalized strictly
inside `namespace Papers.arxiv_2204_03220`:

## Source correspondence

* Section 1 (`\label{intro}`, lines 107–135):
  * Ring cleanness invariance (`Papers.arxiv_2204_03220.isCleanElem_iff_of_ringEquiv`,
    `Papers.arxiv_2204_03220.isCleanRing_iff_of_ringEquiv`,
    `Papers.arxiv_2204_03220.isCleanElem_op_iff`,
    `Papers.arxiv_2204_03220.isCleanRing_mulOpposite_iff`), self-endomorphisms
    (`Papers.arxiv_2204_03220.moduleEndSelfRingEquiv`,
    `Papers.arxiv_2204_03220.moduleEndSelfRingEquiv_apply`,
    `Papers.arxiv_2204_03220.moduleEndSelfRingEquiv_symm_apply`,
    `Papers.arxiv_2204_03220.isCleanRing_moduleEnd_self_iff`), `x - e` unit criterion
    (`Papers.arxiv_2204_03220.isCleanElem_iff_exists_isUnit_sub`), and subring non-descent
    `ℤ ↪ ℝ` (`Papers.arxiv_2204_03220.int_subring_real_clean_not_clean`).
  * Convolution product (`\label{convo}`,
    `Papers.arxiv_2204_03220.ofConv_mul_eq_lmul'_comp_map_comp_comul`), left `C*`-action
    (`\label{scalarmul}`, `Papers.arxiv_2204_03220.convolutionAction_apply_eq_rid_lTensor`,
    `Papers.arxiv_2204_03220.convolutionModule_smul_eq_rid_lTensor`), subcategory embedding
    (`Papers.arxiv_2204_03220.toConvolutionLinearMap_injective`,
    `Papers.arxiv_2204_03220.toConvolutionLinearMap_id`,
    `Papers.arxiv_2204_03220.toConvolutionLinearMap_comp`,
    `Papers.arxiv_2204_03220.toConvolutionLinearMap_surjective`,
    `Papers.arxiv_2204_03220.toConvolutionSubmodule_mem_iff`,
    `Papers.arxiv_2204_03220.subcomodule_orderIso_convSubmodule`,
    `Papers.arxiv_2204_03220.subcomodule_orderIso_convSubmodule_apply`,
    `Papers.arxiv_2204_03220.subcomodule_orderIso_convSubmodule_symm_apply`), and endomorphism
    subring (`Papers.arxiv_2204_03220.convModuleEndSubring`,
    `Papers.arxiv_2204_03220.equivConvModuleEndSubring`,
    `Papers.arxiv_2204_03220.coe_equivConvModuleEndSubring_apply`).
  * Left `C`-comodule right `C*`-action and endomorphism subring
    (`Papers.arxiv_2204_03220.leftComodRightConvAction`,
    `Papers.arxiv_2204_03220.leftComodRightConvAction_apply`,
    `Papers.arxiv_2204_03220.leftComodRightConvModule`,
    `Papers.arxiv_2204_03220.leftComodRightConvModule_smul_eq_lid_rTensor`,
    `Papers.arxiv_2204_03220.leftComodEndSubring`,
    `Papers.arxiv_2204_03220.equivLeftComodEndSubring`,
    `Papers.arxiv_2204_03220.coe_equivLeftComodEndSubring_apply`).
  * Definition 1 (`\label{cleancomodule}`, lines 129–133) —
    `Papers.arxiv_2204_03220.IsCleanComodule.exists_isUnit_add_isIdempotentElem`,
    `Papers.arxiv_2204_03220.isCleanComodule_iff_forall_exists_isUnit_add_isIdempotentElem`,
    `Papers.arxiv_2204_03220.isCleanComodule_iff_of_equiv`,
    `Papers.arxiv_2204_03220.instIsCleanComoduleOfSubsingleton`,
    `Papers.arxiv_2204_03220.IsCleanLeftComodule.exists_isUnit_add_isIdempotentElem`,
    `Papers.arxiv_2204_03220.isCleanLeftComodule_iff_forall_exists_isUnit_add_isIdempotentElem`,
    `Papers.arxiv_2204_03220.rightComodEndOfConv`,
    `Papers.arxiv_2204_03220.rightComodEndOfConv_def`,
    `Papers.arxiv_2204_03220.rightComodEndOfConv_apply`,
    `Papers.arxiv_2204_03220.convDualMulOpRingEquivEnd`,
    `Papers.arxiv_2204_03220.convDualMulOpRingEquivEnd_apply`,
    `Papers.arxiv_2204_03220.convDualMulOpRingEquivEnd_symm_apply`,
    `Papers.arxiv_2204_03220.leftComodEndOfConv`,
    `Papers.arxiv_2204_03220.leftComodEndOfConv_def`,
    `Papers.arxiv_2204_03220.leftComodEndOfConv_apply`,
    `Papers.arxiv_2204_03220.convDualRingEquivLeftComodEnd`,
    `Papers.arxiv_2204_03220.convDualRingEquivLeftComodEnd_apply`,
    `Papers.arxiv_2204_03220.convDualRingEquivLeftComodEnd_symm_apply`,
    `Papers.arxiv_2204_03220.isCleanCoalgebra_iff_isCleanComodule`,
    `Papers.arxiv_2204_03220.isCleanCoalgebra_iff_isCleanLeftComodule`,
    `Papers.arxiv_2204_03220.isCleanCoalgebra_iff_isCleanRing_convDual`,
    `Papers.arxiv_2204_03220.isCleanCoalgebra_self_iff`,
    `Papers.arxiv_2204_03220.isCleanCoalgebra_real`,
    `Papers.arxiv_2204_03220.not_isCleanCoalgebra_int`,
    `Papers.arxiv_2204_03220.isCleanComodule_real`,
    `Papers.arxiv_2204_03220.not_isCleanComodule_int`,
    `Papers.arxiv_2204_03220.isCleanLeftComodule_real`,
    `Papers.arxiv_2204_03220.not_isCleanLeftComodule_int`.
* Section 2 (`\label{sec:1}`, lines 136–287):
  * Equations (3)–(5) (`\label{moduledecomp}`, lines 150–173) —
    `Papers.arxiv_2204_03220.isCompl_range_one_sub_range`,
    `Papers.arxiv_2204_03220.isCompl_ker_ker_one_sub`.
  * Lemma 1 (`\label{NSCCleanCom1}`, lines 139–141) —
    `Papers.arxiv_2204_03220.isUnit_sub_iff_exists_compl_bijective`,
    `Papers.arxiv_2204_03220.isUnit_sub_iff_exists_compl_equiv`.
  * Equations (6)–(7) (`\label{proj}`, lines 260–283) —
    `Papers.arxiv_2204_03220.projRight`,
    `Papers.arxiv_2204_03220.coe_projRight_apply`,
    `Papers.arxiv_2204_03220.projRight_apply_add`,
    `Papers.arxiv_2204_03220.subtype_comp_projRight`,
    `Papers.arxiv_2204_03220.isIdempotentElem_subtype_comp_projRight`.
  * Proposition 1 (`\label{NSCCleanCom2}`, lines 249–251) and Section 2 summary (line 286) —
    `Papers.arxiv_2204_03220.isCleanElem_iff_exists_compl_bijective`,
    `Papers.arxiv_2204_03220.isCleanElem_iff_exists_compl_equiv`,
    `Papers.arxiv_2204_03220.isCleanComodule_iff_forall_exists_compl_bijective`,
    `Papers.arxiv_2204_03220.isCleanComodule_iff_forall_exists_compl_equiv`.

## Statement notes

None (in `\label{NSCCleanCom2}`, line 250, the printed symbol `C` in `f(A) ⊆ C` is a minor
typographic slip for `X`, as written in the proof on line 284).
-/

public section

namespace Papers.arxiv_2204_03220

open scoped TensorProduct
open TauCeti

universe u v w x

/-! ### 1. Ring Cleanness Invariance, Self-Endomorphisms, and Subring Non-Descent -/

section RingCleannessSingle

/-- An element of `Rᵐᵒᵖ` is clean if and only if the underlying element of `R` is clean. -/
theorem isCleanElem_op_iff {R : Type*} [Semiring R] {x : R} :
    Ring.IsCleanElem (MulOpposite.op x) ↔ Ring.IsCleanElem x := by
  rw [Ring.isCleanElem_iff, Ring.isCleanElem_iff]
  refine ⟨fun ⟨e, u, he, ⟨u₀, hu₀⟩, hx⟩ ↦ ⟨e.unop, u.unop, ?_,
      ⟨⟨u₀.val.unop, u₀.inv.unop, by rw [← MulOpposite.unop_mul, u₀.inv_val]; rfl,
        by rw [← MulOpposite.unop_mul, u₀.val_inv]; rfl⟩, congrArg MulOpposite.unop hu₀⟩,
      by simpa only [MulOpposite.unop_add, MulOpposite.unop_op] using
        congrArg MulOpposite.unop hx⟩,
    fun ⟨e, u, he, ⟨u₀, hu₀⟩, hx⟩ ↦ ⟨MulOpposite.op e, MulOpposite.op u, ?_,
      ⟨⟨MulOpposite.op u₀.val, MulOpposite.op u₀.inv,
        by rw [← MulOpposite.op_mul, u₀.inv_val]; rfl,
        by rw [← MulOpposite.op_mul, u₀.val_inv]; rfl⟩, congrArg MulOpposite.op hu₀⟩,
      by rw [hx, MulOpposite.op_add]⟩⟩
  · change e.unop * e.unop = e.unop
    simpa only [← MulOpposite.unop_mul] using congrArg MulOpposite.unop he.eq
  · change MulOpposite.op e * MulOpposite.op e = MulOpposite.op e
    rw [← MulOpposite.op_mul, he.eq]

/-- In a ring `R`, `x` is clean if and only if `x - e` is a unit for some idempotent `e : R`. -/
theorem isCleanElem_iff_exists_isUnit_sub {R : Type*} [Ring R] {x : R} :
    Ring.IsCleanElem x ↔ ∃ e : R, IsIdempotentElem e ∧ IsUnit (x - e) := by
  rw [Ring.isCleanElem_iff]
  refine ⟨fun ⟨e, u, he, hu, hx⟩ ↦ ⟨e, he, (by rw [hx, add_sub_cancel_left] : x - e = u) ▸ hu⟩,
    fun ⟨e, he, hu⟩ ↦ ⟨e, x - e, he, hu, (add_sub_cancel e x).symm⟩⟩

end RingCleannessSingle

section RingCleanness

section
variable {R S : Type*} [Semiring R] [Semiring S]

/-- Ring isomorphisms preserve and reflect clean elements. -/
theorem isCleanElem_iff_of_ringEquiv (φ : R ≃+* S) {x : R} :
    Ring.IsCleanElem (φ x) ↔ Ring.IsCleanElem x := by
  refine ⟨fun h ↦ ?_, fun ⟨e, u, he, hu, hx⟩ ↦
    ⟨φ e, φ u, he.map φ, hu.map φ, by rw [hx, map_add]⟩⟩
  obtain ⟨e, u, he, hu, hx⟩ := Ring.isCleanElem_iff.mp h
  refine Ring.isCleanElem_iff.mpr ⟨φ.symm e, φ.symm u, he.map φ.symm, hu.map φ.symm, ?_⟩
  simpa only [φ.symm_apply_apply, map_add] using congrArg φ.symm hx

/-- Ring isomorphisms preserve and reflect `Ring.IsCleanRing`. -/
theorem isCleanRing_iff_of_ringEquiv (φ : R ≃+* S) :
    Ring.IsCleanRing R ↔ Ring.IsCleanRing S := by
  rw [Ring.isCleanRing_iff, Ring.isCleanRing_iff]
  refine ⟨fun h s ↦ ?_, fun h r ↦ (isCleanElem_iff_of_ringEquiv φ).mp (h (φ r))⟩
  simpa only [φ.apply_symm_apply] using (isCleanElem_iff_of_ringEquiv φ).mpr (h (φ.symm s))

variable (R) in
/-- The opposite semiring `Rᵐᵒᵖ` is clean if and only if `R` is clean. -/
theorem isCleanRing_mulOpposite_iff : Ring.IsCleanRing Rᵐᵒᵖ ↔ Ring.IsCleanRing R := by
  rw [Ring.isCleanRing_iff, Ring.isCleanRing_iff]
  exact ⟨fun h x ↦ isCleanElem_op_iff.mp (h (MulOpposite.op x)),
    fun h y ↦ isCleanElem_op_iff.mpr (h y.unop)⟩

variable (R) in
/-- The module endomorphism semiring `Module.End R R` is clean if and only if `R` is clean. -/
theorem isCleanRing_moduleEnd_self_iff :
    Ring.IsCleanRing (Module.End R R) ↔ Ring.IsCleanRing R :=
  (isCleanRing_iff_of_ringEquiv (RingEquiv.moduleEndSelf R).symm).trans
    (isCleanRing_mulOpposite_iff R)

/-- `ℤ` embeds as a subring of `ℝ` via `Int.castRingHom ℝ`, where `ℝ` is clean while `ℤ` is not
clean: ring cleanness does not descend to subrings. -/
theorem int_subring_real_clean_not_clean :
    Function.Injective (Int.castRingHom ℝ) ∧ Ring.IsCleanRing ℝ ∧ ¬ Ring.IsCleanRing ℤ :=
  ⟨Int.cast_injective, inferInstance, Int.not_isCleanRing⟩

end

/-- For a commutative semiring `R`, `Module.End R R` is canonically ring-isomorphic to `R`. -/
def moduleEndSelfRingEquiv (R : Type*) [CommSemiring R] : Module.End R R ≃+* R where
  toFun f := f 1
  invFun r := LinearMap.mulLeft R r
  left_inv f := LinearMap.ext_ring <| by simp
  right_inv r := mul_one r
  map_mul' f g := by simp
  map_add' _ _ := rfl

@[simp, grind =] theorem moduleEndSelfRingEquiv_apply {R : Type*} [CommSemiring R]
    (f : Module.End R R) : moduleEndSelfRingEquiv R f = f 1 := by rfl

@[simp, grind =] theorem moduleEndSelfRingEquiv_symm_apply {R : Type*} [CommSemiring R]
    (r : R) : (moduleEndSelfRingEquiv R).symm r = LinearMap.mulLeft R r := by rfl

end RingCleanness

/-! ### 2. Convolution Product, Dual-Algebra Action, and Endomorphism Subring -/

section ConvolutionAndSubring
variable {R : Type u} {C : Type v} {M : Type w} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- Convolution multiplication in the dual algebra `WithConv (C →ₗ[R] R)` equals
`μ ∘ (f ⊗ g) ∘ Δ`, matching `f * g = μ ∘ (f ⊗ g) ∘ Δ`. -/
theorem ofConv_mul_eq_lmul'_comp_map_comp_comul (f g : WithConv (C →ₗ[R] R)) :
    (f * g).ofConv =
      (Algebra.TensorProduct.lmul' R (S := R)).toLinearMap ∘ₗ
        _root_.TensorProduct.map f.ofConv g.ofConv ∘ₗ Coalgebra.comul (R := R) (A := C) := by
  rw [Algebra.TensorProduct.lmul'_toLinearMap, LinearMap.convMul_def]

variable [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- The left action `g ⇀ m` of `g : WithConv (C →ₗ[R] R)` on `m : M` equals
`rid_M ((id_M ⊗ g) (ρ_M m))`. -/
theorem convolutionAction_apply_eq_rid_lTensor (g : WithConv (C →ₗ[R] R)) (m : M) :
    Comodule.convolutionAction (R := R) (C := C) (M := M) g m =
      TensorProduct.rid R M
        (LinearMap.lTensor M g.ofConv (Comodule.coact (R := R) (C := C) m)) := by
  rw [Comodule.convolutionAction_apply, LinearMap.tensorComponent_def, LinearMap.comp_apply,
    LinearEquiv.coe_coe]

section ConvModuleSmul
attribute [local instance] Comodule.convolutionModule

/-- Scalar multiplication `g • m` in `Comodule.convolutionModule` equals
`rid_M ((id_M ⊗ g) (ρ_M m))`. -/
theorem convolutionModule_smul_eq_rid_lTensor (g : WithConv (C →ₗ[R] R)) (m : M) :
    g • m =
      TensorProduct.rid R M
        (LinearMap.lTensor M g.ofConv (Comodule.coact (R := R) (C := C) m)) :=
  convolutionAction_apply_eq_rid_lTensor g m

/-- Forgetting convolution linearity on `Comodule.Hom.toConvolutionLinearMap` is injective. -/
theorem toConvolutionLinearMap_injective {N : Type x} [AddCommMonoid N] [Module R N]
    [Comodule R C N] :
    Function.Injective
      (Comodule.Hom.toConvolutionLinearMap (R := R) (C := C) (M := M) (N := N)) :=
  fun _ _ h ↦ Comodule.Hom.ext fun m ↦ by
    simpa only [Comodule.Hom.toConvolutionLinearMap_apply] using LinearMap.congr_fun h m

/-- `Comodule.Hom.toConvolutionLinearMap` sends the identity comodule endomorphism to
`LinearMap.id`. -/
theorem toConvolutionLinearMap_id :
    (Comodule.Hom.id R C M).toConvolutionLinearMap = LinearMap.id :=
  LinearMap.ext fun m ↦ by
    rw [Comodule.Hom.toConvolutionLinearMap_apply, Comodule.Hom.id_apply, LinearMap.id_apply]

/-- `Comodule.Hom.toConvolutionLinearMap` preserves composition. -/
theorem toConvolutionLinearMap_comp {N : Type x} {P : Type*} [AddCommMonoid N]
    [Module R N] [Comodule R C N] [AddCommMonoid P] [Module R P] [Comodule R C P]
    (g : Comodule.Hom R C N P) (f : Comodule.Hom R C M N) :
    (g.comp f).toConvolutionLinearMap =
      g.toConvolutionLinearMap.comp f.toConvolutionLinearMap :=
  LinearMap.ext fun m ↦ by
    simp only [Comodule.Hom.toConvolutionLinearMap_apply, Comodule.Hom.comp_apply,
      LinearMap.comp_apply]

/-- Over a projective coalgebra `C`, `Comodule.Hom.toConvolutionLinearMap` is surjective. -/
theorem toConvolutionLinearMap_surjective {N : Type x} [AddCommMonoid N] [Module R N]
    [Comodule R C N] [Module.Projective R C] :
    Function.Surjective
      (Comodule.Hom.toConvolutionLinearMap (R := R) (C := C) (M := M) (N := N)) :=
  fun g ↦ ⟨(Comodule.Hom.convolutionLinearEquiv (R := R) (C := C) (M := M) (N := N)).symm g, by
    rw [← Comodule.Hom.convolutionLinearEquiv_apply]
    exact LinearEquiv.apply_symm_apply _ g⟩

/-- Membership in `S.toConvolutionSubmodule` coincides with membership in `S`. -/
theorem toConvolutionSubmodule_mem_iff (S : Subcomodule R C M) (m : M) :
    m ∈ S.toConvolutionSubmodule ↔ m ∈ S := S.mem_toConvolutionSubmodule m

end ConvModuleSmul

end ConvolutionAndSubring

section ConvModuleSubring
attribute [local instance] Comodule.convolutionModule

variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

variable (R C M) in
/-- The image of `Comodule.End R C M` inside `Module.End (WithConv (C →ₗ[R] R)) M` as a subring
via `Comodule.End.toConvModuleEndRingHom`. -/
noncomputable def convModuleEndSubring : Subring (Module.End (WithConv (C →ₗ[R] R)) M) :=
  (Comodule.End.toConvModuleEndRingHom (R := R) (C := C) (M := M)).range

variable (R C M) in
/-- `Comodule.End R C M` is canonically ring-isomorphic to the subring
`convModuleEndSubring R C M` of `Module.End (WithConv (C →ₗ[R] R)) M`. -/
noncomputable def equivConvModuleEndSubring :
    Comodule.End R C M ≃+* convModuleEndSubring R C M :=
  RingEquiv.ofBijective
    (Comodule.End.toConvModuleEndRingHom (R := R) (C := C) (M := M)).rangeRestrict
    ⟨fun _ _ h ↦ Comodule.End.toConvModuleEndRingHom_injective (congrArg Subtype.val h),
      (Comodule.End.toConvModuleEndRingHom (R := R) (C := C) (M := M)).rangeRestrict_surjective⟩

@[simp, grind =] theorem coe_equivConvModuleEndSubring_apply (f : Comodule.End R C M) :
    ((equivConvModuleEndSubring R C M f : convModuleEndSubring R C M) :
      Module.End (WithConv (C →ₗ[R] R)) M) = Comodule.End.toConvModuleEndRingHom f := by
  rfl

end ConvModuleSubring

section ConvSubmoduleIso
attribute [local instance] Comodule.convolutionModule
variable (R : Type u) (C : Type v) (M : Type w) [CommRing R] [AddCommGroup C] [Module R C]
  [Coalgebra R C] [Module.Projective R C] [AddCommGroup M] [Module R M] [Comodule R C M]

/-- Over a projective coalgebra `C`, `Subcomodule R C M ≃o Submodule (WithConv (C →ₗ[R] R)) M`. -/
noncomputable def subcomodule_orderIso_convSubmodule :
    Subcomodule R C M ≃o Submodule (WithConv (C →ₗ[R] R)) M :=
  Subcomodule.convolutionSubmoduleOrderIso

@[simp, grind =] theorem subcomodule_orderIso_convSubmodule_apply (S : Subcomodule R C M) :
    subcomodule_orderIso_convSubmodule R C M S = S.toConvolutionSubmodule := by
  rw [subcomodule_orderIso_convSubmodule, Subcomodule.convolutionSubmoduleOrderIso_apply]

@[simp, grind =] theorem subcomodule_orderIso_convSubmodule_symm_apply
    (S : Submodule (WithConv (C →ₗ[R] R)) M) :
    (subcomodule_orderIso_convSubmodule R C M).symm S = S.toSubcomodule := by
  rw [subcomodule_orderIso_convSubmodule, Subcomodule.convolutionSubmoduleOrderIso_symm_apply]
end ConvSubmoduleIso

private lemma lid_rTensor_lTensor_aux {R C M N : Type*} [CommSemiring R] [AddCommMonoid C]
    [Module R C] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (a : C →ₗ[R] R) (g : M →ₗ[R] N) (z : C ⊗[R] M) :
    _root_.TensorProduct.lid R N (a.rTensor N (g.lTensor C z)) =
      g (_root_.TensorProduct.lid R M (a.rTensor M z)) := by
  have h : (_root_.TensorProduct.lid R N).toLinearMap ∘ₗ a.rTensor N ∘ₗ g.lTensor C =
      g ∘ₗ (_root_.TensorProduct.lid R M).toLinearMap ∘ₗ a.rTensor M :=
    _root_.TensorProduct.ext' fun _ _ ↦ by simp
  exact LinearMap.congr_fun h z

section LeftComodRightConvModule
variable {R : Type u} {C : Type v} {M : Type w} [CommSemiring R] [AddCommMonoid C] [Module R C]
  [Coalgebra R C] [AddCommMonoid M] [Module R M] [Coalgebra.LeftComodule R C M]

/-- Right action of `(WithConv (C →ₗ[R] R))ᵐᵒᵖ` on a left `C`-comodule `M`. -/
noncomputable def leftComodRightConvAction :
    (WithConv (C →ₗ[R] R))ᵐᵒᵖ →ₐ[R] Module.End R M where
  toFun u := (_root_.TensorProduct.lid R M).toLinearMap ∘ₗ
    u.unop.ofConv.rTensor M ∘ₗ Coalgebra.LeftComodule.lcoact (R := R) (C := C) (M := M)
  map_one' := LinearMap.ext fun m ↦ by simp
  map_mul' u v := LinearMap.ext fun m ↦ by
    simpa only [MulOpposite.unop_mul, LinearMap.comp_apply, LinearEquiv.coe_coe,
      mul_apply_eq_comp] using
      (Coalgebra.LeftComodule.lid_rTensor_lcoact_comp u.unop v.unop m).symm
  map_zero' := LinearMap.ext fun m ↦ by simp
  map_add' u v := LinearMap.ext fun m ↦ by simp [LinearMap.rTensor_add]
  commutes' r := LinearMap.ext fun m ↦ by
    have hr : (MulOpposite.unop (algebraMap R (WithConv (C →ₗ[R] R))ᵐᵒᵖ r)).ofConv =
        r • Coalgebra.counit (R := R) (A := C) := by
      ext c; simp [Algebra.algebraMap_eq_smul_one]
    simp only [hr, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_smul,
      LinearMap.smul_apply, map_smul, Coalgebra.LeftComodule.lid_rTensor_counit_lcoact,
      Module.algebraMap_end_apply]

@[simp, grind =] theorem leftComodRightConvAction_apply (u : (WithConv (C →ₗ[R] R))ᵐᵒᵖ)
    (m : M) : leftComodRightConvAction (R := R) (C := C) (M := M) u m =
      _root_.TensorProduct.lid R M
        (u.unop.ofConv.rTensor M (Coalgebra.LeftComodule.lcoact (R := R) (C := C) m)) := by rfl

/-- Right `WithConv (C →ₗ[R] R)`-module structure on a left `C`-comodule `M` (not global). -/
@[instance_reducible]
noncomputable def leftComodRightConvModule : Module (WithConv (C →ₗ[R] R))ᵐᵒᵖ M :=
  Module.compHom M (leftComodRightConvAction (R := R) (C := C) (M := M)).toRingHom
end LeftComodRightConvModule

section LeftComodSubring
attribute [local instance] leftComodRightConvModule
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R] [AddCommMonoid C] [Module R C]
  [Coalgebra R C] [AddCommGroup M] [Module R M] [Coalgebra.LeftComodule R C M]

/-- Scalar multiplication `(op f) • m` in `leftComodRightConvModule` via `lid_M` and `lcoact`. -/
theorem leftComodRightConvModule_smul_eq_lid_rTensor (f : WithConv (C →ₗ[R] R)) (m : M) :
    MulOpposite.op f • m = _root_.TensorProduct.lid R M
      (f.ofConv.rTensor M (Coalgebra.LeftComodule.lcoact (R := R) (C := C) m)) := by rfl

private noncomputable def leftComodEndToConvEndRingHom :
    Coalgebra.LeftComodEnd R C M →+* Module.End (WithConv (C →ₗ[R] R))ᵐᵒᵖ M where
  toFun g := ⟨⟨g, g.map_add⟩, fun u m ↦ by
    change g (leftComodRightConvAction u m) = leftComodRightConvAction u (g m)
    rw [leftComodRightConvAction_apply, leftComodRightConvAction_apply,
      ← g.map_lcoact_apply m, lid_rTensor_lTensor_aux]; rfl⟩
  map_one' := LinearMap.ext fun _ ↦ rfl; map_mul' _ _ := LinearMap.ext fun _ ↦ rfl
  map_zero' := LinearMap.ext fun _ ↦ rfl; map_add' _ _ := LinearMap.ext fun _ ↦ rfl

variable (R C M) in
/-- Image of `Coalgebra.LeftComodEnd R C M` in `Module.End (WithConv (C →ₗ[R] R))ᵐᵒᵖ M`. -/
noncomputable def leftComodEndSubring :
    Subring (Module.End (WithConv (C →ₗ[R] R))ᵐᵒᵖ M) :=
  let _ : AddCommGroup C := Module.addCommMonoidToAddCommGroup R
  (leftComodEndToConvEndRingHom (R := R) (C := C) (M := M)).range

variable (R C M) in
/-- Ring isomorphism between `Coalgebra.LeftComodEnd R C M` and `leftComodEndSubring R C M`. -/
noncomputable def equivLeftComodEndSubring :
    Coalgebra.LeftComodEnd R C M ≃+* leftComodEndSubring R C M :=
  let _ : AddCommGroup C := Module.addCommMonoidToAddCommGroup R
  RingEquiv.ofBijective
    (leftComodEndToConvEndRingHom (R := R) (C := C) (M := M)).rangeRestrict
    ⟨fun _ _ h ↦ Coalgebra.LeftComodHom.ext fun m ↦
        LinearMap.congr_fun (congrArg Subtype.val h) m,
      (leftComodEndToConvEndRingHom (R := R) (C := C) (M := M)).rangeRestrict_surjective⟩

@[simp, grind =] theorem coe_equivLeftComodEndSubring_apply
    (g : Coalgebra.LeftComodEnd R C M) (m : M) :
    ((equivLeftComodEndSubring R C M g : leftComodEndSubring R C M) :
      Module.End (WithConv (C →ₗ[R] R))ᵐᵒᵖ M) m = g m := by rfl
end LeftComodSubring

/-! ### 3. Clean Comodules, Clean Left Comodules, and Clean Coalgebras -/

section CleanRightAndLeftComodules
variable {R : Type u} {C : Type v} {M : Type w} {N : Type x} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M]
  [AddCommMonoid N] [Module R N] [Comodule R C N]

/-- In a clean right `C`-comodule `M`, every `f : Comodule.End R C M` decomposes as `f = u + e`
for a unit `u` and an idempotent `e` in `Comodule.End R C M`. -/
theorem IsCleanComodule.exists_isUnit_add_isIdempotentElem [h : IsCleanComodule R C M]
    (f : Comodule.End R C M) :
    ∃ u e : Comodule.End R C M, IsUnit u ∧ IsIdempotentElem e ∧ f = u + e := by
  obtain ⟨e, u, he, hu, hf⟩ := Ring.isCleanElem_iff.mp (h.isCleanRing_end.isCleanElem f)
  exact ⟨u, e, hu, he, hf.trans (add_comm e u)⟩

/-- Elementwise characterization of `IsCleanComodule` as `f = u + e` with `u` a unit and `e` an
idempotent in `Comodule.End R C M`. -/
theorem isCleanComodule_iff_forall_exists_isUnit_add_isIdempotentElem :
    IsCleanComodule R C M ↔
      ∀ f : Comodule.End R C M,
        ∃ u e : Comodule.End R C M, IsUnit u ∧ IsIdempotentElem e ∧ f = u + e := by
  rw [isCleanComodule_iff, Ring.isCleanRing_iff]
  exact ⟨fun h f ↦ let ⟨e, u, he, hu, hf⟩ := Ring.isCleanElem_iff.mp (h f)
      ⟨u, e, hu, he, hf.trans (add_comm e u)⟩,
    fun h f ↦ let ⟨u, e, hu, he, hf⟩ := h f
      Ring.isCleanElem_iff.mpr ⟨e, u, he, hu, hf.trans (add_comm u e)⟩⟩

/-- Right `C`-comodule equivalences preserve and reflect `IsCleanComodule`. -/
theorem isCleanComodule_iff_of_equiv (e : Comodule.Equiv R C M N) :
    IsCleanComodule R C M ↔ IsCleanComodule R C N :=
  isCleanComodule_iff.trans <|
    (isCleanRing_iff_of_ringEquiv (endRingEquiv e)).trans isCleanComodule_iff.symm

/-- Any subsingleton right `C`-comodule is clean. -/
instance instIsCleanComoduleOfSubsingleton [Subsingleton M] : IsCleanComodule R C M where
  isCleanRing_end :=
    ⟨fun f ↦ ⟨0, 0, IsIdempotentElem.zero,
      ⟨⟨0, 0,
        Comodule.Hom.ext fun m ↦
          Subsingleton.elim ((0 * 0 : Comodule.End R C M) m) ((1 : Comodule.End R C M) m),
        Comodule.Hom.ext fun m ↦
          Subsingleton.elim ((0 * 0 : Comodule.End R C M) m) ((1 : Comodule.End R C M) m)⟩, rfl⟩,
      Comodule.Hom.ext fun m ↦ Subsingleton.elim (f m) ((0 + 0 : Comodule.End R C M) m)⟩⟩

end CleanRightAndLeftComodules

section CleanLeftComodules
variable {R : Type u} {C : Type v} {M : Type w} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Coalgebra.LeftComodule R C M]

/-- In a clean left `C`-comodule `M`, every `f : Coalgebra.LeftComodEnd R C M` decomposes as
`f = u + e` for a unit `u` and an idempotent `e`. -/
theorem IsCleanLeftComodule.exists_isUnit_add_isIdempotentElem
    [h : IsCleanLeftComodule R C M] (f : Coalgebra.LeftComodEnd R C M) :
    ∃ u e : Coalgebra.LeftComodEnd R C M, IsUnit u ∧ IsIdempotentElem e ∧ f = u + e := by
  obtain ⟨e, u, he, hu, hf⟩ := Ring.isCleanElem_iff.mp (h.isCleanRing_end.isCleanElem f)
  exact ⟨u, e, hu, he, hf.trans (add_comm e u)⟩

/-- Elementwise characterization of `IsCleanLeftComodule` as `f = u + e`. -/
theorem isCleanLeftComodule_iff_forall_exists_isUnit_add_isIdempotentElem :
    IsCleanLeftComodule R C M ↔
      ∀ f : Coalgebra.LeftComodEnd R C M,
        ∃ u e : Coalgebra.LeftComodEnd R C M, IsUnit u ∧ IsIdempotentElem e ∧ f = u + e := by
  rw [isCleanLeftComodule_iff, Ring.isCleanRing_iff]
  exact ⟨fun h f ↦ let ⟨e, u, he, hu, hf⟩ := Ring.isCleanElem_iff.mp (h f)
      ⟨u, e, hu, he, hf.trans (add_comm e u)⟩,
    fun h f ↦ let ⟨u, e, hu, he, hf⟩ := h f
      Ring.isCleanElem_iff.mpr ⟨e, u, he, hu, hf.trans (add_comm u e)⟩⟩

end CleanLeftComodules

section CleanCoalgebraAndWitnesses
variable {R : Type u} {C : Type v} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The right `C`-comodule endomorphism of `C` associated to `f : WithConv (C →ₗ[R] R)`, sending
`c` to `lid_C ((f ⊗ id_C) (Δ c))`. -/
noncomputable def rightComodEndOfConv (f : WithConv (C →ₗ[R] R)) :
    Comodule.End R C C where
  toLinearMap :=
    (_root_.TensorProduct.lid R C).toLinearMap ∘ₗ f.ofConv.rTensor C ∘ₗ
      Coalgebra.comul (R := R) (A := C)
  map_coact := LinearMap.ext fun c ↦ by
    have hcomm : _root_.TensorProduct.map
            ((_root_.TensorProduct.lid R C).toLinearMap ∘ₗ f.ofConv.rTensor C)
            (LinearMap.id : C →ₗ[R] C) ∘ₗ (_root_.TensorProduct.assoc R C C C).symm.toLinearMap =
          (_root_.TensorProduct.lid R (C ⊗[R] C)).toLinearMap ∘ₗ f.ofConv.rTensor (C ⊗[R] C) :=
      _root_.TensorProduct.ext_threefold' fun _ _ _ ↦ by simp [_root_.TensorProduct.smul_tmul']
    simp only [LinearMap.comp_apply, Comodule.instSelf_coact, LinearEquiv.coe_coe]
    rw [← lid_rTensor_lTensor_aux f.ofConv (Coalgebra.comul (R := R) (A := C)),
      ← LinearMap.rTensor_def]
    have h1 := LinearMap.congr_fun hcomm
      ((Coalgebra.comul (R := R) (A := C)).lTensor C (Coalgebra.comul c))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Coalgebra.coassoc_symm_apply] at h1
    rw [← h1]; simp only [LinearMap.rTensor_def, _root_.TensorProduct.map_map, LinearMap.comp_id]
    rfl

/-- Definitional underlying linear map of `rightComodEndOfConv`. -/
theorem rightComodEndOfConv_def (f : WithConv (C →ₗ[R] R)) :
    (rightComodEndOfConv f).toLinearMap =
      (_root_.TensorProduct.lid R C).toLinearMap ∘ₗ f.ofConv.rTensor C ∘ₗ
        Coalgebra.comul (R := R) (A := C) := by
  rfl

@[simp, grind =] theorem rightComodEndOfConv_apply (f : WithConv (C →ₗ[R] R)) (c : C) :
    rightComodEndOfConv f c =
      _root_.TensorProduct.lid R C (f.ofConv.rTensor C (Coalgebra.comul c)) := by
  rfl

private lemma counit_rightComodEndOfConv (f : WithConv (C →ₗ[R] R)) (c : C) :
    Coalgebra.counit (R := R) (rightComodEndOfConv f c) = f.ofConv c := by
  have hcomp : Coalgebra.counit (R := R) (A := C) ∘ₗ
        (_root_.TensorProduct.lid R C).toLinearMap ∘ₗ f.ofConv.rTensor C =
      f.ofConv ∘ₗ (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ
        (Coalgebra.counit (R := R) (A := C)).lTensor C :=
    _root_.TensorProduct.ext' fun _ _ ↦ by simp [mul_comm]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, rightComodEndOfConv_apply,
    Coalgebra.lTensor_counit_comul, _root_.TensorProduct.rid_tmul, one_smul] using
    LinearMap.congr_fun hcomp (Coalgebra.comul (R := R) c)

private lemma rightComodEndOfConv_counit_comp (U : Comodule.End R C C) :
    rightComodEndOfConv (WithConv.toConv (Coalgebra.counit (R := R) (A := C) ∘ₗ U.toLinearMap)) =
      U := by
  ext c; rw [rightComodEndOfConv_apply, WithConv.ofConv_toConv, LinearMap.rTensor_comp_apply]
  have hcoact : U.toLinearMap.rTensor C (Coalgebra.comul c) = Coalgebra.comul (U c) := by
    simpa only [LinearMap.rTensor_def, Comodule.instSelf_coact] using U.map_coact_apply c
  rw [hcoact, Coalgebra.rTensor_counit_comul, _root_.TensorProduct.lid_tmul, one_smul]

variable (R C) in
/-- Canonical ring isomorphism `(WithConv (C →ₗ[R] R))ᵐᵒᵖ ≃+* Comodule.End R C C` sending
`MulOpposite.op f` to `rightComodEndOfConv f` with inverse `U ↦ op (toConv (ε ∘ U))`. -/
noncomputable def convDualMulOpRingEquivEnd :
    (WithConv (C →ₗ[R] R))ᵐᵒᵖ ≃+* Comodule.End R C C where
  toFun u := rightComodEndOfConv u.unop
  invFun U :=
    MulOpposite.op (WithConv.toConv (Coalgebra.counit (R := R) (A := C) ∘ₗ U.toLinearMap))
  left_inv u := MulOpposite.unop_injective <| WithConv.ext <| LinearMap.ext fun c ↦
    counit_rightComodEndOfConv u.unop c
  right_inv := rightComodEndOfConv_counit_comp
  map_mul' u v := Comodule.Hom.ext fun c ↦ by
    simp only [MulOpposite.unop_mul, rightComodEndOfConv_apply, Comodule.End.mul_apply]
    exact (Coalgebra.LeftComodule.lid_rTensor_lcoact_comp u.unop v.unop c).symm
  map_add' u v := Comodule.Hom.ext fun c ↦ by
    simp only [MulOpposite.unop_add, rightComodEndOfConv_apply, Comodule.Hom.add_apply]
    change _root_.TensorProduct.lid R C ((u.unop.ofConv + v.unop.ofConv).rTensor C _) = _
    rw [LinearMap.rTensor_add, LinearMap.add_apply, map_add]

@[simp, grind =] theorem convDualMulOpRingEquivEnd_apply (f : WithConv (C →ₗ[R] R)) :
    convDualMulOpRingEquivEnd R C (MulOpposite.op f) = rightComodEndOfConv f := by
  rfl

@[simp, grind =] theorem convDualMulOpRingEquivEnd_symm_apply (U : Comodule.End R C C) :
    (convDualMulOpRingEquivEnd R C).symm U =
      MulOpposite.op (WithConv.toConv (Coalgebra.counit (R := R) (A := C) ∘ₗ U.toLinearMap)) := by
  rfl

private lemma rid_lTensor_rTensor_aux {R' C' M' N' : Type*} [CommSemiring R'] [AddCommMonoid C']
    [Module R' C'] [AddCommMonoid M'] [Module R' M'] [AddCommMonoid N'] [Module R' N']
    (a : C' →ₗ[R'] R') (g : M' →ₗ[R'] N') (z : M' ⊗[R'] C') :
    _root_.TensorProduct.rid R' N' (a.lTensor N' (g.rTensor C' z)) =
      g (_root_.TensorProduct.rid R' M' (a.lTensor M' z)) := by
  have h : (_root_.TensorProduct.rid R' N').toLinearMap ∘ₗ a.lTensor N' ∘ₗ g.rTensor C' =
      g ∘ₗ (_root_.TensorProduct.rid R' M').toLinearMap ∘ₗ a.lTensor M' :=
    _root_.TensorProduct.ext' fun _ _ ↦ by simp
  exact LinearMap.congr_fun h z

/-- The left `C`-comodule endomorphism of `C` associated to `f : WithConv (C →ₗ[R] R)`, sending
`c` to `rid_C ((id_C ⊗ f) (Δ c))`. -/
noncomputable def leftComodEndOfConv (f : WithConv (C →ₗ[R] R)) :
    Coalgebra.LeftComodEnd R C C where
  toLinearMap :=
    (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ f.ofConv.lTensor C ∘ₗ
      Coalgebra.comul (R := R) (A := C)
  map_lcoact' := LinearMap.ext fun c ↦ by
    have hcomm : _root_.TensorProduct.map (LinearMap.id : C →ₗ[R] C)
            ((_root_.TensorProduct.rid R C).toLinearMap ∘ₗ f.ofConv.lTensor C) ∘ₗ
          (_root_.TensorProduct.assoc R C C C).toLinearMap =
        (_root_.TensorProduct.rid R (C ⊗[R] C)).toLinearMap ∘ₗ f.ofConv.lTensor (C ⊗[R] C) :=
      _root_.TensorProduct.ext' fun xy z ↦ xy.inductionOn
        (fun x y ↦ by simp [_root_.TensorProduct.tmul_smul])
        (fun a b ha hb ↦ by simp only [_root_.TensorProduct.add_tmul, map_add, ha, hb])
    simp only [LinearMap.comp_apply, Coalgebra.LeftComodule.lcoact_self, LinearEquiv.coe_coe]
    rw [← rid_lTensor_rTensor_aux f.ofConv (Coalgebra.comul (R := R) (A := C))]
    have h1 := LinearMap.congr_fun hcomm
      ((Coalgebra.comul (R := R) (A := C)).rTensor C (Coalgebra.comul c))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Coalgebra.coassoc_apply] at h1
    rw [← h1]; simp only [LinearMap.lTensor_def, _root_.TensorProduct.map_map, LinearMap.id_comp]
    rfl

/-- Definitional underlying linear map of `leftComodEndOfConv`. -/
theorem leftComodEndOfConv_def (f : WithConv (C →ₗ[R] R)) :
    (leftComodEndOfConv f).toLinearMap =
      (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ f.ofConv.lTensor C ∘ₗ
        Coalgebra.comul (R := R) (A := C) := by
  rfl

@[simp, grind =] theorem leftComodEndOfConv_apply (f : WithConv (C →ₗ[R] R)) (c : C) :
    leftComodEndOfConv f c =
      _root_.TensorProduct.rid R C (f.ofConv.lTensor C (Coalgebra.comul c)) := by
  rfl

private lemma counit_leftComodEndOfConv (f : WithConv (C →ₗ[R] R)) (c : C) :
    Coalgebra.counit (R := R) (leftComodEndOfConv f c) = f.ofConv c := by
  have hcomp : Coalgebra.counit (R := R) (A := C) ∘ₗ
        (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ f.ofConv.lTensor C =
      f.ofConv ∘ₗ (_root_.TensorProduct.lid R C).toLinearMap ∘ₗ
        (Coalgebra.counit (R := R) (A := C)).rTensor C :=
    _root_.TensorProduct.ext' fun _ _ ↦ by simp [mul_comm]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, leftComodEndOfConv_apply,
    Coalgebra.rTensor_counit_comul, _root_.TensorProduct.lid_tmul, one_smul] using
    LinearMap.congr_fun hcomp (Coalgebra.comul (R := R) c)

private lemma leftComodEndOfConv_counit_comp (U : Coalgebra.LeftComodEnd R C C) :
    leftComodEndOfConv (WithConv.toConv (Coalgebra.counit (R := R) (A := C) ∘ₗ U.toLinearMap)) =
      U := by
  ext c; rw [leftComodEndOfConv_apply, WithConv.ofConv_toConv, LinearMap.lTensor_comp_apply]
  have hcoact : U.toLinearMap.lTensor C (Coalgebra.comul c) = Coalgebra.comul (U c) := by
    simpa only [Coalgebra.LeftComodule.lcoact_self] using U.map_lcoact_apply c
  rw [hcoact, Coalgebra.lTensor_counit_comul, _root_.TensorProduct.rid_tmul, one_smul]

variable (R C) in
/-- Canonical ring isomorphism `WithConv (C →ₗ[R] R) ≃+* Coalgebra.LeftComodEnd R C C` sending
`f` to `leftComodEndOfConv f` with inverse `U ↦ toConv (ε ∘ U)`. -/
noncomputable def convDualRingEquivLeftComodEnd :
    WithConv (C →ₗ[R] R) ≃+* Coalgebra.LeftComodEnd R C C where
  toFun := leftComodEndOfConv
  invFun U := WithConv.toConv (Coalgebra.counit (R := R) (A := C) ∘ₗ U.toLinearMap)
  left_inv f := WithConv.ext <| LinearMap.ext fun c ↦ counit_leftComodEndOfConv f c
  right_inv := leftComodEndOfConv_counit_comp
  map_mul' f g := Coalgebra.LeftComodHom.ext fun c ↦ by
    have heq (h : WithConv (C →ₗ[R] R)) (x : C) :
        leftComodEndOfConv h x = Comodule.convolutionAction (R := R) (C := C) (M := C) h x := by
      rw [convolutionAction_apply_eq_rid_lTensor, Comodule.instSelf_coact,
        leftComodEndOfConv_apply]
    simp only [Coalgebra.LeftComodEnd.mul_apply, heq, ← mul_apply_eq_comp, ← map_mul]
  map_add' f g := Coalgebra.LeftComodHom.ext fun c ↦ by
    simp only [leftComodEndOfConv_apply, Coalgebra.LeftComodHom.add_apply]
    change _root_.TensorProduct.rid R C ((f.ofConv + g.ofConv).lTensor C _) = _
    rw [LinearMap.lTensor_add, LinearMap.add_apply, map_add]

@[simp, grind =] theorem convDualRingEquivLeftComodEnd_apply (f : WithConv (C →ₗ[R] R)) :
    convDualRingEquivLeftComodEnd R C f = leftComodEndOfConv f := by
  rfl

@[simp, grind =] theorem convDualRingEquivLeftComodEnd_symm_apply
    (U : Coalgebra.LeftComodEnd R C C) :
    (convDualRingEquivLeftComodEnd R C).symm U =
      WithConv.toConv (Coalgebra.counit (R := R) (A := C) ∘ₗ U.toLinearMap) := by
  rfl

/-- An `R`-coalgebra `C` is clean if and only if `C` is a clean right `C`-comodule over itself. -/
theorem isCleanCoalgebra_iff_isCleanComodule :
    IsCleanCoalgebra R C ↔ IsCleanComodule R C C :=
  isCleanCoalgebra_iff.trans isCleanComodule_iff.symm

/-- Dual-algebra characterization of clean coalgebras: `C` is clean over `R` if and only if its
convolution dual algebra `WithConv (C →ₗ[R] R)` is a clean ring. -/
theorem isCleanCoalgebra_iff_isCleanRing_convDual :
    IsCleanCoalgebra R C ↔ Ring.IsCleanRing (WithConv (C →ₗ[R] R)) :=
  isCleanCoalgebra_iff.trans <|
    (isCleanRing_iff_of_ringEquiv (convDualMulOpRingEquivEnd R C).symm).trans
      (isCleanRing_mulOpposite_iff (WithConv (C →ₗ[R] R)))

/-- An `R`-coalgebra `C` is clean if and only if `C` is a clean left `C`-comodule over itself. -/
theorem isCleanCoalgebra_iff_isCleanLeftComodule :
    IsCleanCoalgebra R C ↔ IsCleanLeftComodule R C C :=
  isCleanCoalgebra_iff_isCleanRing_convDual.trans <|
    (isCleanRing_iff_of_ringEquiv (convDualRingEquivLeftComodEnd R C)).trans
      isCleanLeftComodule_iff.symm

end CleanCoalgebraAndWitnesses

section CleanSelfWitnesses

/-- Every commutative semiring `R` is a clean coalgebra over itself iff `R` is a clean ring. -/
theorem isCleanCoalgebra_self_iff (R : Type u) [CommSemiring R] :
    IsCleanCoalgebra R R ↔ Ring.IsCleanRing R := by
  have heqv : WithConv (R →ₗ[R] R) ≃+* R :=
    { toFun := fun f ↦ f.ofConv 1
      invFun := fun r ↦ WithConv.toConv (LinearMap.mulRight R r)
      left_inv := fun f ↦ WithConv.ext <| LinearMap.ext_ring <| by simp
      right_inv := fun r ↦ by simp
      map_mul' := fun f g ↦ by simp [LinearMap.convMul_def]
      map_add' := fun _ _ ↦ by rfl }
  exact (isCleanCoalgebra_iff_isCleanRing_convDual (R := R) (C := R)).trans
    (isCleanRing_iff_of_ringEquiv heqv)

/-- Concrete positive witness: `ℝ` is a clean coalgebra over `ℝ`. -/
theorem isCleanCoalgebra_real : IsCleanCoalgebra ℝ ℝ :=
  (isCleanCoalgebra_self_iff ℝ).mpr inferInstance

/-- Concrete negative witness: `ℤ` is not a clean coalgebra over `ℤ`. -/
theorem not_isCleanCoalgebra_int : ¬ IsCleanCoalgebra ℤ ℤ :=
  fun h ↦ Int.not_isCleanRing ((isCleanCoalgebra_self_iff ℤ).mp h)

/-- Concrete positive witness: `ℝ` is a clean right `ℝ`-comodule over itself. -/
theorem isCleanComodule_real : IsCleanComodule ℝ ℝ ℝ :=
  (isCleanCoalgebra_iff_isCleanComodule (R := ℝ) (C := ℝ)).mp isCleanCoalgebra_real

/-- Concrete negative witness: `ℤ` is not a clean right `ℤ`-comodule over itself. -/
theorem not_isCleanComodule_int : ¬ IsCleanComodule ℤ ℤ ℤ :=
  fun h ↦ not_isCleanCoalgebra_int ((isCleanCoalgebra_iff_isCleanComodule (R := ℤ) (C := ℤ)).mpr h)

private theorem isCleanLeftComodule_self_iff (R : Type u) [CommSemiring R] :
    IsCleanLeftComodule R R R ↔ Ring.IsCleanRing R :=
  (isCleanCoalgebra_iff_isCleanLeftComodule (R := R) (C := R)).symm.trans
    (isCleanCoalgebra_self_iff R)

/-- Concrete positive witness: `ℝ` is a clean left `ℝ`-comodule over itself. -/
theorem isCleanLeftComodule_real : IsCleanLeftComodule ℝ ℝ ℝ :=
  (isCleanLeftComodule_self_iff ℝ).mpr inferInstance

/-- Concrete negative witness: `ℤ` is not a clean left `ℤ`-comodule over itself. -/
theorem not_isCleanLeftComodule_int : ¬ IsCleanLeftComodule ℤ ℤ ℤ :=
  fun h ↦ Int.not_isCleanRing ((isCleanLeftComodule_self_iff ℤ).mp h)

end CleanSelfWitnesses

/-! ### 4. Decomposition Criteria for Clean Comodule Endomorphisms and Clean Comodules -/

section CleanCriteria
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

/-- For `M = A ⊕ B` (`IsCompl A B`) over a flat coalgebra `C`, the right-summand comodule
projection `π_B : Comodule.Hom R C M B` sending `a + b ↦ b`. -/
noncomputable def projRight {A B : Subcomodule R C M} (hAB : IsCompl A B) :
    Comodule.Hom R C M B :=
  (B.projection A (Subcomodule.isCompl_toSubmodule.mpr hAB.symm)).codRestrict B
    (B.projection_apply_mem (Subcomodule.isCompl_toSubmodule.mpr hAB.symm))

@[simp, grind =] theorem coe_projRight_apply {A B : Subcomodule R C M} (hAB : IsCompl A B)
    (m : M) :
    (projRight hAB m : M) = B.projection A (Subcomodule.isCompl_toSubmodule.mpr hAB.symm) m := by
  rw [projRight, Comodule.Hom.codRestrict_apply]

/-- Evaluating `projRight hAB` on `a + b` with `a ∈ A` and `b ∈ B` yields `b`. -/
theorem projRight_apply_add {A B : Subcomodule R C M} (hAB : IsCompl A B) {a b : M}
    (ha : a ∈ A) (hb : b ∈ B) : (projRight hAB (a + b) : M) = b := by
  have hBA : IsCompl B.toSubmodule A.toSubmodule := Subcomodule.isCompl_toSubmodule.mpr hAB.symm
  rw [coe_projRight_apply, map_add, B.projection_apply_of_mem_right hBA ha,
    B.projection_apply_of_mem_left hBA hb, zero_add]

/-- Composing `B.subtype` (`ι_B`) with `projRight hAB` (`π_B`) recovers the idempotent
endomorphism `B.projection A _` in `Comodule.End R C M`. -/
theorem subtype_comp_projRight {A B : Subcomodule R C M} (hAB : IsCompl A B) :
    B.subtype.comp (projRight hAB) =
      B.projection A (Subcomodule.isCompl_toSubmodule.mpr hAB.symm) :=
  Comodule.Hom.subtype_comp_codRestrict _ B _

/-- `B.subtype.comp (projRight hAB)` (`ι_B ∘ π_B`) is an idempotent in `Comodule.End R C M`. -/
theorem isIdempotentElem_subtype_comp_projRight {A B : Subcomodule R C M} (hAB : IsCompl A B) :
    IsIdempotentElem (B.subtype.comp (projRight hAB) : Comodule.End R C M) := by
  rw [subtype_comp_projRight]
  exact B.isIdempotentElem_projection A (Subcomodule.isCompl_toSubmodule.mpr hAB.symm)

/-- For an idempotent `e : Comodule.End R C M` over a flat coalgebra,
`IsCompl (1 - e).range e.range`. -/
theorem isCompl_range_one_sub_range {e : Comodule.End R C M} (he : IsIdempotentElem e) :
    IsCompl (1 - e).range e.range :=
  Comodule.End.ker_eq_range_one_sub he ▸ Comodule.End.isCompl_ker_range he

/-- For an idempotent `e : Comodule.End R C M` over a flat coalgebra,
`IsCompl e.ker (1 - e).ker`. -/
theorem isCompl_ker_ker_one_sub {e : Comodule.End R C M} (he : IsIdempotentElem e) :
    IsCompl e.ker (1 - e).ker :=
  Comodule.End.range_eq_ker_one_sub he ▸ Comodule.End.isCompl_ker_range he

private theorem sub_apply_of_mem_ker (f : Comodule.End R C M) {e : Comodule.End R C M} {a : M}
    (ha : a ∈ e.ker) : (f - e) a = f a := by
  rw [Comodule.End.sub_apply, Comodule.Hom.mem_ker.mp ha, sub_zero]

private theorem sub_apply_of_mem_range (f : Comodule.End R C M) {e : Comodule.End R C M}
    (he : IsIdempotentElem e) {b : M} (hb : b ∈ e.range) : (f - e) b = -(1 - f) b := by
  have hb1 : (1 - e) b = 0 := Comodule.Hom.mem_ker.mp (Comodule.End.range_eq_ker_one_sub he ▸ hb)
  rw [Comodule.End.sub_apply, Comodule.End.one_apply] at hb1
  rw [Comodule.End.sub_apply, Comodule.End.sub_apply, Comodule.End.one_apply,
    (sub_eq_zero.mp hb1).symm, neg_sub]

private theorem isCompl_map_of_isUnit {A B : Subcomodule R C M} (hAB : IsCompl A B)
    {u : Comodule.End R C M} (hu : IsUnit u) : IsCompl (A.map u) (B.map u) := by
  obtain ⟨u₀, rfl⟩ := hu
  have hbij : Function.Bijective u₀.val := Comodule.End.isUnit_iff_bijective.mp u₀.isUnit
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext x; rw [Subcomodule.mem_inf, Subcomodule.mem_map, Subcomodule.mem_map, Subcomodule.mem_bot]
    refine ⟨fun ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩ ↦ ?_,
      fun hx ↦ by subst hx; exact ⟨⟨0, zero_mem A, map_zero _⟩, ⟨0, zero_mem B, map_zero _⟩⟩⟩
    have hab : a = b := hbij.1 (hua.trans hub.symm); subst hab
    have ha0 : a = 0 :=
      Subcomodule.mem_bot.mp (disjoint_iff.mp hAB.disjoint ▸ Subcomodule.mem_inf.mpr ⟨ha, hb⟩)
    rw [← hua, ha0, map_zero]
  · ext x; simp only [Subcomodule.mem_top, iff_true]
    obtain ⟨m, rfl⟩ := hbij.2 x
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Subcomodule.mem_sup.mp (hAB.codisjoint.eq_top ▸ Subcomodule.mem_top m)
    exact Subcomodule.mem_sup.mpr ⟨u₀.val a, Subcomodule.mem_map_of_mem u₀.val ha,
      u₀.val b, Subcomodule.mem_map_of_mem u₀.val hb, (map_add u₀.val a b).symm⟩

private theorem bijective_codRestrict_congr {P Q T : Subcomodule R C M} (hPQ : P = Q)
    (g : Comodule.End R C M) (hg : ∀ x ∈ Q, g x ∈ T) :
    Function.Bijective
        ((g.comp P.subtype).codRestrict T fun x ↦ by
          rw [Comodule.Hom.comp_apply, Subcomodule.subtype_apply]; exact hg x.1 (hPQ ▸ x.2)) ↔
      Function.Bijective
        ((g.comp Q.subtype).codRestrict T fun x ↦ by
          rw [Comodule.Hom.comp_apply, Subcomodule.subtype_apply]; exact hg x.1 x.2) := by
  subst hPQ; rfl

private theorem exists_bijective_codRestrict_iff_exists_equiv (A X : Subcomodule R C M)
    (g : Comodule.End R C M) :
    (∃ hg : ∀ a ∈ A, g a ∈ X,
        Function.Bijective ((g.comp A.subtype).codRestrict X fun a ↦ by
          rw [Comodule.Hom.comp_apply, Subcomodule.subtype_apply]; exact hg a.1 a.2)) ↔
      ∃ eA : Comodule.Equiv R C A X, ∀ a : A, (eA a : M) = g a.1 := by
  refine ⟨fun ⟨hg, hbij⟩ ↦ ⟨Comodule.Equiv.ofBijective _ hbij, fun a ↦ by
      rw [Comodule.Equiv.ofBijective_apply, Comodule.Hom.codRestrict_apply, Comodule.Hom.comp_apply,
        Subcomodule.subtype_apply]⟩,
    fun ⟨eA, heA⟩ ↦ ?_⟩
  have hg : ∀ a ∈ A, g a ∈ X := fun a ha ↦ heA ⟨a, ha⟩ ▸ (eA ⟨a, ha⟩).2
  have hEq : ((g.comp A.subtype).codRestrict X fun a ↦ by
      rw [Comodule.Hom.comp_apply, Subcomodule.subtype_apply]; exact hg a.1 a.2) = eA.toHom :=
    Comodule.Hom.ext fun a ↦ Subtype.ext <| by
      rw [Comodule.Hom.codRestrict_apply, Comodule.Hom.comp_apply, Subcomodule.subtype_apply,
        Comodule.Equiv.toHom_apply, heA a]
  exact ⟨hg, hEq ▸ (funext eA.toHom_apply).symm ▸ EquivLike.bijective eA⟩

/-- **Unit-perturbation decomposition criterion for right comodule endomorphisms**: over a flat
`R`-coalgebra `C`, for `f, e : Comodule.End R C M` with `e` idempotent, `f - e` is a unit in
`Comodule.End R C M` if and only if `M` decomposes as `M = X ⊕ Y` (`IsCompl X Y`) such that `f`
maps `e.ker` bijectively onto `X` and `1 - f` maps `e.range` bijectively onto `Y`. -/
theorem isUnit_sub_iff_exists_compl_bijective {f e : Comodule.End R C M} (he : IsIdempotentElem e) :
    IsUnit (f - e) ↔
      ∃ X Y : Subcomodule R C M, IsCompl X Y ∧
        ∃ (hfA : ∀ a ∈ e.ker, f a ∈ X) (hfB : ∀ b ∈ e.range, (1 - f) b ∈ Y),
          Function.Bijective ((f.comp e.ker.subtype).codRestrict X fun a ↦ by
            rw [Comodule.Hom.comp_apply, Subcomodule.subtype_apply]; exact hfA a.1 a.2) ∧
          Function.Bijective (((1 - f).comp e.range.subtype).codRestrict Y fun b ↦ by
            rw [Comodule.Hom.comp_apply, Subcomodule.subtype_apply]; exact hfB b.1 b.2) := by
  set u : Comodule.End R C M := f - e
  refine ⟨fun hu ↦ ?_, fun ⟨X, Y, hXY, hfA, hfB, hbijA, hbijB⟩ ↦ ?_⟩
  · have hbij : Function.Bijective u := Comodule.End.isUnit_iff_bijective.mp hu
    have hfA : ∀ a ∈ e.ker, f a ∈ e.ker.map u := fun a ha ↦ by
      rw [← sub_apply_of_mem_ker f ha]; exact Subcomodule.mem_map_of_mem u ha
    have hfB : ∀ b ∈ e.range, (1 - f) b ∈ e.range.map u := fun b hb ↦ by
      have hneg : (1 - f) b = u (-b) := by rw [map_neg, sub_apply_of_mem_range f he hb, neg_neg]
      rw [hneg]; exact Subcomodule.mem_map_of_mem u (neg_mem hb)
    refine ⟨e.ker.map u, e.range.map u,
      isCompl_map_of_isUnit (Comodule.End.isCompl_ker_range he) hu, hfA, hfB, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro a₁ a₂ h12
      have hval : u a₁.1 = u a₂.1 := by
        have h := congrArg Subtype.val h12
        rwa [Comodule.Hom.codRestrict_apply, Comodule.Hom.codRestrict_apply,
          Comodule.Hom.comp_apply, Comodule.Hom.comp_apply, Subcomodule.subtype_apply,
          Subcomodule.subtype_apply, ← sub_apply_of_mem_ker f a₁.2,
          ← sub_apply_of_mem_ker f a₂.2] at h
      exact Subtype.ext (hbij.1 hval)
    · intro x
      obtain ⟨a, ha, hua⟩ := Subcomodule.mem_map.mp x.2
      refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
      rw [Comodule.Hom.codRestrict_apply, Comodule.Hom.comp_apply, Subcomodule.subtype_apply,
        ← sub_apply_of_mem_ker f ha]
      exact hua
    · intro b₁ b₂ h12
      have hval : (1 - f) b₁.1 = (1 - f) b₂.1 := by
        have h := congrArg Subtype.val h12
        rwa [Comodule.Hom.codRestrict_apply, Comodule.Hom.codRestrict_apply,
          Comodule.Hom.comp_apply, Comodule.Hom.comp_apply, Subcomodule.subtype_apply,
          Subcomodule.subtype_apply] at h
      have huval : u b₁.1 = u b₂.1 := neg_injective <| by
        rw [sub_apply_of_mem_range f he b₁.2, sub_apply_of_mem_range f he b₂.2, hval]
      exact Subtype.ext (hbij.1 huval)
    · intro y
      obtain ⟨b, hb, hub⟩ := Subcomodule.mem_map.mp y.2
      refine ⟨⟨-b, neg_mem hb⟩, Subtype.ext ?_⟩
      rw [Comodule.Hom.codRestrict_apply, Comodule.Hom.comp_apply, Subcomodule.subtype_apply,
        map_neg, ← sub_apply_of_mem_range f he hb]
      exact hub
  · rw [Comodule.End.isUnit_iff_bijective]
    refine ⟨fun m₁ m₂ hm ↦ ?_, fun z ↦ ?_⟩
    · set d := m₁ - m₂
      have hm0 : u d = 0 := by rw [map_sub, sub_eq_zero]; exact hm
      have ha : (1 - e) d ∈ e.ker :=
        Comodule.End.ker_eq_range_one_sub he ▸ Comodule.Hom.mem_range_self (1 - e) d
      have hb : e d ∈ e.range := Comodule.Hom.mem_range_self e d
      have hd : (1 - e) d + e d = d := by
        rw [Comodule.End.sub_apply, Comodule.End.one_apply, sub_add_cancel]
      have hud : f ((1 - e) d) - (1 - f) (e d) = 0 := by
        rw [← sub_apply_of_mem_ker f ha, ← neg_eq_iff_eq_neg.mpr (sub_apply_of_mem_range f he hb),
          sub_neg_eq_add, ← map_add u, hd, hm0]
      have heq : f ((1 - e) d) = (1 - f) (e d) := sub_eq_zero.mp hud
      have hfa0 : f ((1 - e) d) = 0 := Subcomodule.mem_bot.mp
        (disjoint_iff.mp hXY.disjoint ▸ Subcomodule.mem_inf.mpr ⟨hfA _ ha, heq ▸ hfB _ hb⟩)
      have hfb0 : (1 - f) (e d) = 0 := heq.symm.trans hfa0
      have ha0 : (1 - e) d = 0 :=
        congrArg Subtype.val <| (hbijA.1 (a₁ := ⟨(1 - e) d, ha⟩) (a₂ := 0)) <| Subtype.ext <| by
          rw [Comodule.Hom.codRestrict_apply, Comodule.Hom.comp_apply, Subcomodule.subtype_apply,
            hfa0, map_zero]
          rfl
      have hb0 : e d = 0 :=
        congrArg Subtype.val <| (hbijB.1 (a₁ := ⟨e d, hb⟩) (a₂ := 0)) <| Subtype.ext <| by
          rw [Comodule.Hom.codRestrict_apply, Comodule.Hom.comp_apply, Subcomodule.subtype_apply,
            hfb0, map_zero]
          rfl
      have hd0 : d = 0 := by rw [← hd, ha0, hb0, add_zero]
      exact sub_eq_zero.mp hd0
    · obtain ⟨x, hx, y, hy, rfl⟩ :=
        Subcomodule.mem_sup.mp (hXY.codisjoint.eq_top ▸ Subcomodule.mem_top z)
      obtain ⟨a, ha⟩ := hbijA.2 ⟨x, hx⟩
      obtain ⟨b, hb⟩ := hbijB.2 ⟨-y, neg_mem hy⟩
      have hfa : f a.1 = x := by
        have h := congrArg Subtype.val ha
        rwa [Comodule.Hom.codRestrict_apply, Comodule.Hom.comp_apply,
          Subcomodule.subtype_apply] at h
      have hfb : (1 - f) b.1 = -y := by
        have h := congrArg Subtype.val hb
        rwa [Comodule.Hom.codRestrict_apply, Comodule.Hom.comp_apply,
          Subcomodule.subtype_apply] at h
      exact ⟨a.1 + b.1, by
        rw [map_add, sub_apply_of_mem_ker f a.2, sub_apply_of_mem_range f he b.2,
          hfa, hfb, neg_neg]⟩

/-- Bundled `Comodule.Equiv` formulation of `isUnit_sub_iff_exists_compl_bijective`. -/
theorem isUnit_sub_iff_exists_compl_equiv {f e : Comodule.End R C M} (he : IsIdempotentElem e) :
    IsUnit (f - e) ↔
      ∃ X Y : Subcomodule R C M, IsCompl X Y ∧
        ∃ (eA : Comodule.Equiv R C e.ker X) (eB : Comodule.Equiv R C e.range Y),
          (∀ a : e.ker, (eA a : M) = f a.1) ∧
          (∀ b : e.range, (eB b : M) = (1 - f) b.1) := by
  rw [isUnit_sub_iff_exists_compl_bijective he]
  refine exists_congr fun X ↦ exists_congr fun Y ↦ and_congr_right fun _ ↦ ?_
  rw [← exists_and_exists_comm, exists_bijective_codRestrict_iff_exists_equiv e.ker X f,
    exists_bijective_codRestrict_iff_exists_equiv e.range Y (1 - f), exists_and_exists_comm]

/-- **Decomposition criterion for clean right comodule endomorphisms**: over a flat `R`-coalgebra
`C`, `f : Comodule.End R C M` is clean if and only if there exist complementary subcomodule
decompositions `M = A ⊕ B` (`IsCompl A B`) and `M = X ⊕ Y` (`IsCompl X Y`) such that `f(A) ⊆ X`,
`(1 - f)(B) ⊆ Y`, and the corestrictions `f : A → X` and `1 - f : B → Y` are bijective.
(Note: in the source statement on line 250, the inclusion `f(A) ⊆ X` is printed with the
typographic slip `f(A) ⊆ C`, clarified on line 284 of the proof as `f(A) ⊆ X`.) -/
theorem isCleanElem_iff_exists_compl_bijective (f : Comodule.End R C M) :
    Ring.IsCleanElem f ↔
      ∃ A B X Y : Subcomodule R C M, IsCompl A B ∧ IsCompl X Y ∧
        ∃ (hfA : ∀ a ∈ A, f a ∈ X) (hfB : ∀ b ∈ B, (1 - f) b ∈ Y),
          Function.Bijective ((f.comp A.subtype).codRestrict X fun a ↦ by
            rw [Comodule.Hom.comp_apply, Subcomodule.subtype_apply]; exact hfA a.1 a.2) ∧
          Function.Bijective (((1 - f).comp B.subtype).codRestrict Y fun b ↦ by
            rw [Comodule.Hom.comp_apply, Subcomodule.subtype_apply]; exact hfB b.1 b.2) := by
  rw [isCleanElem_iff_exists_isUnit_sub]
  refine ⟨fun ⟨e, he, hu⟩ ↦ ?_, fun ⟨A, B, X, Y, hAB, hXY, hfA, hfB, hbijA, hbijB⟩ ↦ ?_⟩
  · obtain ⟨X, Y, hXY, hfA, hfB, hbijA, hbijB⟩ :=
      (isUnit_sub_iff_exists_compl_bijective he).mp hu
    exact ⟨e.ker, e.range, X, Y, Comodule.End.isCompl_ker_range he, hXY, hfA, hfB, hbijA, hbijB⟩
  · have hBA : IsCompl B.toSubmodule A.toSubmodule := Subcomodule.isCompl_toSubmodule.mpr hAB.symm
    let e : Comodule.End R C M := B.projection A hBA
    have he : IsIdempotentElem e := B.isIdempotentElem_projection A hBA
    have hker : e.ker = A := B.ker_projection_eq A hBA
    have hrange : e.range = B := B.range_projection_eq A hBA
    exact ⟨e, he, (isUnit_sub_iff_exists_compl_bijective he).mpr
      ⟨X, Y, hXY, fun a ha ↦ hfA a (hker ▸ ha), fun b hb ↦ hfB b (hrange ▸ hb),
        (bijective_codRestrict_congr hker f hfA).mpr hbijA,
        (bijective_codRestrict_congr hrange (1 - f) hfB).mpr hbijB⟩⟩

/-- Bundled `Comodule.Equiv` formulation of `isCleanElem_iff_exists_compl_bijective`. -/
theorem isCleanElem_iff_exists_compl_equiv (f : Comodule.End R C M) :
    Ring.IsCleanElem f ↔
      ∃ A B X Y : Subcomodule R C M, IsCompl A B ∧ IsCompl X Y ∧
        ∃ (eA : Comodule.Equiv R C A X) (eB : Comodule.Equiv R C B Y),
          (∀ a : A, (eA a : M) = f a.1) ∧
          (∀ b : B, (eB b : M) = (1 - f) b.1) := by
  rw [isCleanElem_iff_exists_compl_bijective]
  refine exists_congr fun A ↦ exists_congr fun B ↦ exists_congr fun X ↦ exists_congr fun Y ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← exists_and_exists_comm, exists_bijective_codRestrict_iff_exists_equiv A X f,
    exists_bijective_codRestrict_iff_exists_equiv B Y (1 - f), exists_and_exists_comm]

/-- **Necessary and sufficient condition for clean right comodules**: over a flat `R`-coalgebra
`C`, a right `C`-comodule `M` is clean if and only if every `f : Comodule.End R C M` admits
complementary subcomodule decompositions `M = A ⊕ B = X ⊕ Y` mapped bijectively via `f : A → X`
and `1 - f : B → Y`. -/
theorem isCleanComodule_iff_forall_exists_compl_bijective :
    IsCleanComodule R C M ↔
      ∀ f : Comodule.End R C M,
        ∃ A B X Y : Subcomodule R C M, IsCompl A B ∧ IsCompl X Y ∧
          ∃ (hfA : ∀ a ∈ A, f a ∈ X) (hfB : ∀ b ∈ B, (1 - f) b ∈ Y),
            Function.Bijective ((f.comp A.subtype).codRestrict X fun a ↦ by
              rw [Comodule.Hom.comp_apply, Subcomodule.subtype_apply]; exact hfA a.1 a.2) ∧
            Function.Bijective (((1 - f).comp B.subtype).codRestrict Y fun b ↦ by
              rw [Comodule.Hom.comp_apply, Subcomodule.subtype_apply]; exact hfB b.1 b.2) := by
  rw [isCleanComodule_iff, Ring.isCleanRing_iff]
  exact forall_congr' isCleanElem_iff_exists_compl_bijective

/-- Bundled `Comodule.Equiv` formulation of `isCleanComodule_iff_forall_exists_compl_bijective`. -/
theorem isCleanComodule_iff_forall_exists_compl_equiv :
    IsCleanComodule R C M ↔
      ∀ f : Comodule.End R C M,
        ∃ A B X Y : Subcomodule R C M, IsCompl A B ∧ IsCompl X Y ∧
          ∃ (eA : Comodule.Equiv R C A X) (eB : Comodule.Equiv R C B Y),
            (∀ a : A, (eA a : M) = f a.1) ∧
            (∀ b : B, (eB b : M) = (1 - f) b.1) := by
  rw [isCleanComodule_iff, Ring.isCleanRing_iff]
  exact forall_congr' isCleanElem_iff_exists_compl_equiv

end CleanCriteria

end Papers.arxiv_2204_03220
