module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "Brauer's Group
   Equivariant Neural Networks", arXiv:2212.08630 (v1), https://arxiv.org/abs/2212.08630.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08630.Defs
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.LinearAlgebra.PiTensorProduct.Fin

/-!
# External Tensor Product Representations and Intertwining Isomorphism

This module formalizes the general external tensor product representation and intertwining
isomorphism from Section 8 (Eqs. (40) and (43)) of Edward Pearce-Crump, *"Brauer's Group
Equivariant Neural Networks"* (`arXiv:2212.08630v1`), proving
`⨂_r Hom_{G r}(V r, W r) ≃ₗ[ℝ] Hom_{∀ r, G r}(⨂_r V r, ⨂_r W r)` for finite-dimensional real
representations.

## Main declarations

* `Papers.arxiv_2212_08630.externalTensorRep`: external tensor product representation of
  `∀ r : Fin p, G r` on `⨂[ℝ] r : Fin p, V r`.
* `Papers.arxiv_2212_08630.binExternalTensorRep`,
  `Papers.arxiv_2212_08630.binExternalTensorIntertwiningMap`,
  `Papers.arxiv_2212_08630.binExternalTensorIntertwiningEquiv`: binary external tensor
  product representation and intertwining isomorphism
  `Hom_{G₁}(V₁, W₁) ⊗ Hom_{G₂}(V₂, W₂) ≃ₗ[ℝ] Hom_{G₁ × G₂}(V₁ ⊗ V₂, W₁ ⊗ W₂)`.
* `Papers.arxiv_2212_08630.externalTensorIntertwiningMap`,
  `Papers.arxiv_2212_08630.externalTensorIntertwiningEquiv`: `p`-fold external tensor
  intertwining isomorphism (Eqs. (40) and (43)).

## Source correspondence

* Section 8 (Eqs. (40)–(43)) of `arXiv:2212.08630v1`:
  `externalTensorRep`, `externalTensorIntertwiningMap`, `externalTensorIntertwiningEquiv`.
-/

public section

namespace Papers.arxiv_2212_08630

open Matrix Module
open scoped TensorProduct

/-- External tensor product representation of `∀ r : Fin p, G r` on `⨂[ℝ] r : Fin p, V r`,
acting factorwise via `PiTensorProduct.map fun r ↦ ρ r (g r)`. -/
noncomputable def externalTensorRep {p : ℕ} {G : Fin p → Type*} [∀ r, Monoid (G r)]
    {V : Fin p → Type*} [∀ r, AddCommGroup (V r)] [∀ r, Module ℝ (V r)]
    (ρ : ∀ r, Representation ℝ (G r) (V r)) :
    Representation ℝ (∀ r, G r) (⨂[ℝ] r : Fin p, V r) where
  toFun g := PiTensorProduct.map fun r ↦ ρ r (g r)
  map_one' := by
    change PiTensorProduct.map (fun r ↦ ρ r 1) = LinearMap.id
    simp only [map_one, Module.End.one_eq_id, PiTensorProduct.map_id]
  map_mul' g h := by
    change PiTensorProduct.map (fun r ↦ ρ r (g r * h r)) =
      PiTensorProduct.map (fun r ↦ ρ r (g r)) ∘ₗ PiTensorProduct.map (fun r ↦ ρ r (h r))
    simp only [map_mul, Module.End.mul_eq_comp, PiTensorProduct.map_comp]

theorem externalTensorRep_apply {p : ℕ} {G : Fin p → Type*} [∀ r, Monoid (G r)]
    {V : Fin p → Type*} [∀ r, AddCommGroup (V r)] [∀ r, Module ℝ (V r)]
    (ρ : ∀ r, Representation ℝ (G r) (V r)) (g : ∀ r, G r) :
    externalTensorRep ρ g = PiTensorProduct.map fun r ↦ ρ r (g r) := by rfl

@[simp]
theorem externalTensorRep_tprod {p : ℕ} {G : Fin p → Type*} [∀ r, Monoid (G r)]
    {V : Fin p → Type*} [∀ r, AddCommGroup (V r)] [∀ r, Module ℝ (V r)]
    (ρ : ∀ r, Representation ℝ (G r) (V r)) (g : ∀ r, G r) (v : ∀ r, V r) :
    externalTensorRep ρ g (PiTensorProduct.tprod ℝ v) =
      PiTensorProduct.tprod ℝ fun r ↦ ρ r (g r) (v r) := by simp [externalTensorRep_apply]

/-- Binary external tensor product representation of `G₁ × G₂` on `V₁ ⊗[ℝ] V₂`. -/
noncomputable def binExternalTensorRep {G₁ G₂ V₁ V₂ : Type*} [Monoid G₁] [Monoid G₂]
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    (ρ₁ : Representation ℝ G₁ V₁) (ρ₂ : Representation ℝ G₂ V₂) :
    Representation ℝ (G₁ × G₂) (V₁ ⊗[ℝ] V₂) where
  toFun g := TensorProduct.map (ρ₁ g.1) (ρ₂ g.2)
  map_one' := by simp
  map_mul' g h := by ext x y; simp [Module.End.mul_eq_comp]

@[simp]
theorem binExternalTensorRep_apply {G₁ G₂ V₁ V₂ : Type*} [Monoid G₁] [Monoid G₂]
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    (ρ₁ : Representation ℝ G₁ V₁) (ρ₂ : Representation ℝ G₂ V₂) (g : G₁ × G₂) :
    binExternalTensorRep ρ₁ ρ₂ g = TensorProduct.map (ρ₁ g.1) (ρ₂ g.2) := by rfl

/-- Canonical `ℝ`-linear map sending `f₁ ⊗ₜ f₂` to `TensorProduct.map f₁.toLinearMap f₂.toLinearMap`
in `IntertwiningMap (binExternalTensorRep ρ₁ ρ₂) (binExternalTensorRep σ₁ σ₂)`. -/
noncomputable def binExternalTensorIntertwiningMap {G₁ G₂ V₁ V₂ W₁ W₂ : Type*}
    [Monoid G₁] [Monoid G₂] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    (ρ₁ : Representation ℝ G₁ V₁) (ρ₂ : Representation ℝ G₂ V₂)
    (σ₁ : Representation ℝ G₁ W₁) (σ₂ : Representation ℝ G₂ W₂) :
    Representation.IntertwiningMap ρ₁ σ₁ ⊗[ℝ] Representation.IntertwiningMap ρ₂ σ₂ →ₗ[ℝ]
      Representation.IntertwiningMap
        (binExternalTensorRep ρ₁ ρ₂) (binExternalTensorRep σ₁ σ₂) where
  toFun z :=
    let L : (V₁ ⊗[ℝ] V₂) →ₗ[ℝ] (W₁ ⊗[ℝ] W₂) := TensorProduct.homTensorHomMap (.id ℝ) V₁ V₂ W₁ W₂
      (TensorProduct.map (@Representation.IntertwiningMap.toLinearMapl ℝ G₁ V₁ W₁ _ _ _ _ _ _ ρ₁ σ₁)
        (@Representation.IntertwiningMap.toLinearMapl ℝ G₂ V₂ W₂ _ _ _ _ _ _ ρ₂ σ₂) z)
    LinearMap.intertwiningMap_of_isIntertwiningMap
      (binExternalTensorRep ρ₁ ρ₂) (binExternalTensorRep σ₁ σ₂) L fun g x ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul f₁ f₂ =>
          suffices H : (TensorProduct.map f₁.toLinearMap f₂.toLinearMap) ∘ₗ
              TensorProduct.map (ρ₁ g.1) (ρ₂ g.2) =
              TensorProduct.map (σ₁ g.1) (σ₂ g.2) ∘ₗ
                TensorProduct.map f₁.toLinearMap f₂.toLinearMap by
            simpa [L] using LinearMap.congr_fun H x
          rw [← TensorProduct.map_comp, ← TensorProduct.map_comp,
            f₁.isIntertwining' g.1, f₂.isIntertwining' g.2]
        | add z₁ z₂ hz₁ hz₂ =>
          simp only [L, map_add, LinearMap.add_apply] at hz₁ hz₂ ⊢; rw [hz₁, hz₂]
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
theorem toLinearMap_binExternalTensorIntertwiningMap_tmul {G₁ G₂ V₁ V₂ W₁ W₂ : Type*}
    [Monoid G₁] [Monoid G₂] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    (ρ₁ : Representation ℝ G₁ V₁) (ρ₂ : Representation ℝ G₂ V₂)
    (σ₁ : Representation ℝ G₁ W₁) (σ₂ : Representation ℝ G₂ W₂)
    (f₁ : Representation.IntertwiningMap ρ₁ σ₁) (f₂ : Representation.IntertwiningMap ρ₂ σ₂) :
    (binExternalTensorIntertwiningMap ρ₁ ρ₂ σ₁ σ₂ (f₁ ⊗ₜ[ℝ] f₂)).toLinearMap =
      TensorProduct.map f₁.toLinearMap f₂.toLinearMap := by ext x y; rfl

private theorem linearMap_tensorProduct_map_injective {M₁ N₁ M₂ N₂ : Type*}
    [AddCommGroup M₁] [Module ℝ M₁] [AddCommGroup N₁] [Module ℝ N₁]
    [AddCommGroup M₂] [Module ℝ M₂] [AddCommGroup N₂] [Module ℝ N₂]
    {f₁ : M₁ →ₗ[ℝ] N₁} {f₂ : M₂ →ₗ[ℝ] N₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    Function.Injective (TensorProduct.map f₁ f₂) := by
  obtain ⟨r₁, hr₁⟩ := LinearMap.exists_leftInverse_of_injective f₁ (LinearMap.ker_eq_bot.mpr hf₁)
  obtain ⟨r₂, hr₂⟩ := LinearMap.exists_leftInverse_of_injective f₂ (LinearMap.ker_eq_bot.mpr hf₂)
  refine Function.HasLeftInverse.injective ⟨TensorProduct.map r₁ r₂, fun z ↦ ?_⟩
  change (TensorProduct.map r₁ r₂ ∘ₗ TensorProduct.map f₁ f₂) z = z
  rw [← TensorProduct.map_comp, hr₁, hr₂, TensorProduct.map_id, LinearMap.id_apply]

private theorem rTensor_idem_of_basis_range {A₁ B₁ B₂ κ : Type*}
    [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup B₁] [Module ℝ B₁]
    [AddCommGroup B₂] [Module ℝ B₂] (b₂ : Module.Basis κ ℝ B₂)
    {ι₁ : A₁ →ₗ[ℝ] B₁} {r₁ : B₁ →ₗ[ℝ] A₁} (hr₁ : r₁ ∘ₗ ι₁ = LinearMap.id) (x : B₁ ⊗[ℝ] B₂)
    (hx : ∀ i : κ, TensorProduct.rid ℝ B₁ ((b₂.coord i).lTensor B₁ x) ∈ LinearMap.range ι₁) :
    (ι₁.rTensor B₂) ((r₁.rTensor B₂) x) = x := by
  classical
  apply (TensorProduct.equivFinsuppOfBasisRight b₂).injective; ext i
  rw [TensorProduct.equivFinsuppOfBasisRight_apply, TensorProduct.equivFinsuppOfBasisRight_apply]
  have hcomp : ι₁.rTensor B₂ ∘ₗ r₁.rTensor B₂ = (ι₁.comp r₁).rTensor B₂ := by ext a b; rfl
  have hcomm : ((TensorProduct.rid ℝ B₁).toLinearMap ∘ₗ (b₂.coord i).lTensor B₁) ∘ₗ
      (ι₁.comp r₁).rTensor B₂ =
      (ι₁.comp r₁) ∘ₗ ((TensorProduct.rid ℝ B₁).toLinearMap ∘ₗ (b₂.coord i).lTensor B₁) := by
    ext a b; simp
  change (((TensorProduct.rid ℝ B₁).toLinearMap ∘ₗ (b₂.coord i).lTensor B₁) ∘ₗ
    (ι₁.rTensor B₂ ∘ₗ r₁.rTensor B₂)) x = _
  rw [hcomp, hcomm]; obtain ⟨a, ha⟩ := hx i
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← ha]
  change ι₁ ((r₁ ∘ₗ ι₁) a) = ι₁ a; rw [hr₁, LinearMap.id_apply]

private theorem lTensor_idem_of_basis_range {A₁ A₂ B₂ κ : Type*}
    [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup A₂] [Module ℝ A₂]
    [AddCommGroup B₂] [Module ℝ B₂] (a₁ : Module.Basis κ ℝ A₁)
    {ι₂ : A₂ →ₗ[ℝ] B₂} {r₂ : B₂ →ₗ[ℝ] A₂} (hr₂ : r₂ ∘ₗ ι₂ = LinearMap.id) (y : A₁ ⊗[ℝ] B₂)
    (hy : ∀ j : κ, TensorProduct.lid ℝ B₂ ((a₁.coord j).rTensor B₂ y) ∈ LinearMap.range ι₂) :
    (ι₂.lTensor A₁) ((r₂.lTensor A₁) y) = y := by
  classical
  apply (TensorProduct.equivFinsuppOfBasisLeft a₁).injective; ext j
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, TensorProduct.equivFinsuppOfBasisLeft_apply]
  have hcomp : ι₂.lTensor A₁ ∘ₗ r₂.lTensor A₁ = (ι₂.comp r₂).lTensor A₁ := by ext a b; rfl
  have hcomm : ((TensorProduct.lid ℝ B₂).toLinearMap ∘ₗ (a₁.coord j).rTensor B₂) ∘ₗ
      (ι₂.comp r₂).lTensor A₁ =
      (ι₂.comp r₂) ∘ₗ ((TensorProduct.lid ℝ B₂).toLinearMap ∘ₗ (a₁.coord j).rTensor B₂) := by
    ext a b; simp
  change (((TensorProduct.lid ℝ B₂).toLinearMap ∘ₗ (a₁.coord j).rTensor B₂) ∘ₗ
    (ι₂.lTensor A₁ ∘ₗ r₂.lTensor A₁)) y = _
  rw [hcomp, hcomm]; obtain ⟨b, hb⟩ := hy j
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hb]
  change ι₂ ((r₂ ∘ₗ ι₂) b) = ι₂ b; rw [hr₂, LinearMap.id_apply]

theorem binExternalTensorIntertwiningMap_bijective {G₁ G₂ V₁ V₂ W₁ W₂ : Type*}
    [Monoid G₁] [Monoid G₂] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    [Module.Finite ℝ V₁] [Module.Finite ℝ V₂]
    (ρ₁ : Representation ℝ G₁ V₁) (ρ₂ : Representation ℝ G₂ V₂)
    (σ₁ : Representation ℝ G₁ W₁) (σ₂ : Representation ℝ G₂ W₂) :
    Function.Bijective (binExternalTensorIntertwiningMap ρ₁ ρ₂ σ₁ σ₂) := by
  let ι₁ := @Representation.IntertwiningMap.toLinearMapl ℝ G₁ V₁ W₁ _ _ _ _ _ _ ρ₁ σ₁
  let ι₂ := @Representation.IntertwiningMap.toLinearMapl ℝ G₂ V₂ W₂ _ _ _ _ _ _ ρ₂ σ₂
  have hι₁ : Function.Injective ι₁ := Representation.IntertwiningMap.toLinearMap_injective ρ₁ σ₁
  have hι₂ : Function.Injective ι₂ := Representation.IntertwiningMap.toLinearMap_injective ρ₂ σ₂
  let e := homTensorHomEquiv ℝ V₁ V₂ W₁ W₂
  have hcomp_eq :
      (@Representation.IntertwiningMap.toLinearMapl ℝ (G₁ × G₂) (V₁ ⊗[ℝ] V₂) (W₁ ⊗[ℝ] W₂)
        _ _ _ _ _ _ (binExternalTensorRep ρ₁ ρ₂) (binExternalTensorRep σ₁ σ₂)).comp
          (binExternalTensorIntertwiningMap ρ₁ ρ₂ σ₁ σ₂) =
        e.toLinearMap.comp (TensorProduct.map ι₁ ι₂) := by ext f₁ f₂; rfl
  refine ⟨Function.Injective.of_comp (f := fun f : Representation.IntertwiningMap
      (binExternalTensorRep ρ₁ ρ₂) (binExternalTensorRep σ₁ σ₂) ↦ f.toLinearMap) ?_, fun F ↦ ?_⟩
  · change Function.Injective ((@Representation.IntertwiningMap.toLinearMapl ℝ (G₁ × G₂)
      (V₁ ⊗[ℝ] V₂) (W₁ ⊗[ℝ] W₂) _ _ _ _ _ _ (binExternalTensorRep ρ₁ ρ₂)
      (binExternalTensorRep σ₁ σ₂)).comp (binExternalTensorIntertwiningMap ρ₁ ρ₂ σ₁ σ₂))
    rw [hcomp_eq, LinearMap.coe_comp]
    exact e.injective.comp (linearMap_tensorProduct_map_injective hι₁ hι₂)
  · obtain ⟨x, hx⟩ := e.surjective F.toLinearMap
    obtain ⟨r₁, hr₁⟩ := LinearMap.exists_leftInverse_of_injective ι₁ (LinearMap.ker_eq_bot.mpr hι₁)
    obtain ⟨r₂, hr₂⟩ := LinearMap.exists_leftInverse_of_injective ι₂ (LinearMap.ker_eq_bot.mpr hι₂)
    let b₁ := Module.Free.chooseBasis ℝ (V₁ →ₗ[ℝ] W₁)
    let b₂ := Module.Free.chooseBasis ℝ (V₂ →ₗ[ℝ] W₂)
    have hx' : TensorProduct.homTensorHomMap (.id ℝ) V₁ V₂ W₁ W₂ x = F.toLinearMap := hx
    have hx₁ : (ι₁.rTensor (V₂ →ₗ[ℝ] W₂)) ((r₁.rTensor (V₂ →ₗ[ℝ] W₂)) x) = x := by
      refine rTensor_idem_of_basis_range b₂ hr₁ x fun i ↦ ?_
      have hG₁ (g₁ : G₁) : ((LinearMap.lcomp ℝ W₁ (ρ₁ g₁)).rTensor (V₂ →ₗ[ℝ] W₂)) x =
          ((LinearMap.llcomp ℝ V₁ W₁ W₁ (σ₁ g₁)).rTensor (V₂ →ₗ[ℝ] W₂)) x := by
        apply e.injective
        have hl : TensorProduct.homTensorHomMap (.id ℝ) V₁ V₂ W₁ W₂ ∘ₗ
            (LinearMap.lcomp ℝ W₁ (ρ₁ g₁)).rTensor (V₂ →ₗ[ℝ] W₂) =
            LinearMap.lcomp ℝ (W₁ ⊗[ℝ] W₂) (TensorProduct.map (ρ₁ g₁) LinearMap.id) ∘ₗ
              TensorProduct.homTensorHomMap (.id ℝ) V₁ V₂ W₁ W₂ := by
          ext T S v₁ v₂; simp [TensorProduct.homTensorHomMap_apply]
        have hr : TensorProduct.homTensorHomMap (.id ℝ) V₁ V₂ W₁ W₂ ∘ₗ
            (LinearMap.llcomp ℝ V₁ W₁ W₁ (σ₁ g₁)).rTensor (V₂ →ₗ[ℝ] W₂) =
            LinearMap.llcomp ℝ (V₁ ⊗[ℝ] V₂) (W₁ ⊗[ℝ] W₂) (W₁ ⊗[ℝ] W₂)
              (TensorProduct.map (σ₁ g₁) LinearMap.id) ∘ₗ
              TensorProduct.homTensorHomMap (.id ℝ) V₁ V₂ W₁ W₂ := by
          ext T S v₁ v₂; simp [TensorProduct.homTensorHomMap_apply]
        change (TensorProduct.homTensorHomMap (.id ℝ) V₁ V₂ W₁ W₂ ∘ₗ _) x =
          (TensorProduct.homTensorHomMap (.id ℝ) V₁ V₂ W₁ W₂ ∘ₗ _) x
        rw [hl, hr, LinearMap.comp_apply, LinearMap.comp_apply, hx']
        have hF := F.isIntertwining' (g₁, 1)
        simp only [binExternalTensorRep_apply, map_one, Module.End.one_eq_id] at hF
        apply LinearMap.ext; intro v; exact LinearMap.congr_fun hF v
      refine ⟨LinearMap.intertwiningMap_of_isIntertwiningMap ρ₁ σ₁ _ fun g₁ v₁ ↦ ?_, rfl⟩
      have hl : (TensorProduct.rid ℝ (V₁ →ₗ[ℝ] W₁)).toLinearMap ∘ₗ
            (b₂.coord i).lTensor (V₁ →ₗ[ℝ] W₁) ∘ₗ
            (LinearMap.lcomp ℝ W₁ (ρ₁ g₁)).rTensor (V₂ →ₗ[ℝ] W₂) =
          LinearMap.lcomp ℝ W₁ (ρ₁ g₁) ∘ₗ
            ((TensorProduct.rid ℝ (V₁ →ₗ[ℝ] W₁)).toLinearMap ∘ₗ
              (b₂.coord i).lTensor (V₁ →ₗ[ℝ] W₁)) := by ext T S v; simp
      have hr : (TensorProduct.rid ℝ (V₁ →ₗ[ℝ] W₁)).toLinearMap ∘ₗ
            (b₂.coord i).lTensor (V₁ →ₗ[ℝ] W₁) ∘ₗ
            (LinearMap.llcomp ℝ V₁ W₁ W₁ (σ₁ g₁)).rTensor (V₂ →ₗ[ℝ] W₂) =
          LinearMap.llcomp ℝ V₁ W₁ W₁ (σ₁ g₁) ∘ₗ
            ((TensorProduct.rid ℝ (V₁ →ₗ[ℝ] W₁)).toLinearMap ∘ₗ
              (b₂.coord i).lTensor (V₁ →ₗ[ℝ] W₁)) := by ext T S v; simp
      have hi := congr_arg
        (fun z ↦ TensorProduct.rid ℝ (V₁ →ₗ[ℝ] W₁) ((b₂.coord i).lTensor (V₁ →ₗ[ℝ] W₁) z))
        (hG₁ g₁)
      change (((TensorProduct.rid ℝ (V₁ →ₗ[ℝ] W₁)).toLinearMap ∘ₗ
        (b₂.coord i).lTensor (V₁ →ₗ[ℝ] W₁)) ∘ₗ _) x =
        (((TensorProduct.rid ℝ (V₁ →ₗ[ℝ] W₁)).toLinearMap ∘ₗ
          (b₂.coord i).lTensor (V₁ →ₗ[ℝ] W₁)) ∘ₗ _) x at hi
      rw [LinearMap.comp_assoc, LinearMap.comp_assoc, hl, hr] at hi
      exact LinearMap.congr_fun hi v₁
    have hx₂ : (ι₂.lTensor (V₁ →ₗ[ℝ] W₁)) ((r₂.lTensor (V₁ →ₗ[ℝ] W₁)) x) = x := by
      refine lTensor_idem_of_basis_range b₁ hr₂ x fun j ↦ ?_
      have hG₂ (g₂ : G₂) : ((LinearMap.lcomp ℝ W₂ (ρ₂ g₂)).lTensor (V₁ →ₗ[ℝ] W₁)) x =
          ((LinearMap.llcomp ℝ V₂ W₂ W₂ (σ₂ g₂)).lTensor (V₁ →ₗ[ℝ] W₁)) x := by
        apply e.injective
        have hl : TensorProduct.homTensorHomMap (.id ℝ) V₁ V₂ W₁ W₂ ∘ₗ
            (LinearMap.lcomp ℝ W₂ (ρ₂ g₂)).lTensor (V₁ →ₗ[ℝ] W₁) =
            LinearMap.lcomp ℝ (W₁ ⊗[ℝ] W₂) (TensorProduct.map LinearMap.id (ρ₂ g₂)) ∘ₗ
              TensorProduct.homTensorHomMap (.id ℝ) V₁ V₂ W₁ W₂ := by
          ext T S v₁ v₂; simp [TensorProduct.homTensorHomMap_apply]
        have hr : TensorProduct.homTensorHomMap (.id ℝ) V₁ V₂ W₁ W₂ ∘ₗ
            (LinearMap.llcomp ℝ V₂ W₂ W₂ (σ₂ g₂)).lTensor (V₁ →ₗ[ℝ] W₁) =
            LinearMap.llcomp ℝ (V₁ ⊗[ℝ] V₂) (W₁ ⊗[ℝ] W₂) (W₁ ⊗[ℝ] W₂)
              (TensorProduct.map LinearMap.id (σ₂ g₂)) ∘ₗ
              TensorProduct.homTensorHomMap (.id ℝ) V₁ V₂ W₁ W₂ := by
          ext T S v₁ v₂; simp [TensorProduct.homTensorHomMap_apply]
        change (TensorProduct.homTensorHomMap (.id ℝ) V₁ V₂ W₁ W₂ ∘ₗ _) x =
          (TensorProduct.homTensorHomMap (.id ℝ) V₁ V₂ W₁ W₂ ∘ₗ _) x
        rw [hl, hr, LinearMap.comp_apply, LinearMap.comp_apply, hx']
        have hF := F.isIntertwining' (1, g₂)
        simp only [binExternalTensorRep_apply, map_one, Module.End.one_eq_id] at hF
        apply LinearMap.ext; intro v; exact LinearMap.congr_fun hF v
      refine ⟨LinearMap.intertwiningMap_of_isIntertwiningMap ρ₂ σ₂ _ fun g₂ v₂ ↦ ?_, rfl⟩
      have hl : (TensorProduct.lid ℝ (V₂ →ₗ[ℝ] W₂)).toLinearMap ∘ₗ
            (b₁.coord j).rTensor (V₂ →ₗ[ℝ] W₂) ∘ₗ
            (LinearMap.lcomp ℝ W₂ (ρ₂ g₂)).lTensor (V₁ →ₗ[ℝ] W₁) =
          LinearMap.lcomp ℝ W₂ (ρ₂ g₂) ∘ₗ
            ((TensorProduct.lid ℝ (V₂ →ₗ[ℝ] W₂)).toLinearMap ∘ₗ
              (b₁.coord j).rTensor (V₂ →ₗ[ℝ] W₂)) := by ext T S v; simp
      have hr : (TensorProduct.lid ℝ (V₂ →ₗ[ℝ] W₂)).toLinearMap ∘ₗ
            (b₁.coord j).rTensor (V₂ →ₗ[ℝ] W₂) ∘ₗ
            (LinearMap.llcomp ℝ V₂ W₂ W₂ (σ₂ g₂)).lTensor (V₁ →ₗ[ℝ] W₁) =
          LinearMap.llcomp ℝ V₂ W₂ W₂ (σ₂ g₂) ∘ₗ
            ((TensorProduct.lid ℝ (V₂ →ₗ[ℝ] W₂)).toLinearMap ∘ₗ
              (b₁.coord j).rTensor (V₂ →ₗ[ℝ] W₂)) := by ext T S v; simp
      have hj := congr_arg
        (fun z ↦ TensorProduct.lid ℝ (V₂ →ₗ[ℝ] W₂) ((b₁.coord j).rTensor (V₂ →ₗ[ℝ] W₂) z))
        (hG₂ g₂)
      change (((TensorProduct.lid ℝ (V₂ →ₗ[ℝ] W₂)).toLinearMap ∘ₗ
        (b₁.coord j).rTensor (V₂ →ₗ[ℝ] W₂)) ∘ₗ _) x =
        (((TensorProduct.lid ℝ (V₂ →ₗ[ℝ] W₂)).toLinearMap ∘ₗ
          (b₁.coord j).rTensor (V₂ →ₗ[ℝ] W₂)) ∘ₗ _) x at hj
      rw [LinearMap.comp_assoc, LinearMap.comp_assoc, hl, hr] at hj
      exact LinearMap.congr_fun hj v₂
    let y := TensorProduct.map r₁ r₂ x
    refine ⟨y, Representation.IntertwiningMap.toLinearMap_injective _ _ ?_⟩
    have hthis := LinearMap.congr_fun hcomp_eq y
    simp only [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMapl_apply] at hthis
    have hmap : TensorProduct.map ι₁ ι₂ y = x := by
      have hcomm : (TensorProduct.map ι₁ ι₂).comp (TensorProduct.map r₁ r₂) =
          (ι₁.rTensor (V₂ →ₗ[ℝ] W₂)).comp ((r₁.rTensor (V₂ →ₗ[ℝ] W₂)).comp
            ((ι₂.lTensor (V₁ →ₗ[ℝ] W₁)).comp (r₂.lTensor (V₁ →ₗ[ℝ] W₁)))) := by
        ext t₁ t₂; rfl
      calc TensorProduct.map ι₁ ι₂ y
          = (ι₁.rTensor (V₂ →ₗ[ℝ] W₂)) ((r₁.rTensor (V₂ →ₗ[ℝ] W₂))
              ((ι₂.lTensor (V₁ →ₗ[ℝ] W₁)) ((r₂.lTensor (V₁ →ₗ[ℝ] W₁)) x))) :=
              LinearMap.congr_fun hcomm x
        _ = x := by rw [hx₂, hx₁]
    change (binExternalTensorIntertwiningMap ρ₁ ρ₂ σ₁ σ₂ y).toLinearMap = F.toLinearMap
    rw [hthis, hmap]; exact hx

/-- Binary external tensor hom isomorphism
`Hom_{G₁}(V₁, W₁) ⊗ Hom_{G₂}(V₂, W₂) ≃ₗ[ℝ] Hom_{G₁ × G₂}(V₁ ⊗ V₂, W₁ ⊗ W₂)`. -/
noncomputable def binExternalTensorIntertwiningEquiv {G₁ G₂ V₁ V₂ W₁ W₂ : Type*}
    [Monoid G₁] [Monoid G₂] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    [Module.Finite ℝ V₁] [Module.Finite ℝ V₂]
    (ρ₁ : Representation ℝ G₁ V₁) (ρ₂ : Representation ℝ G₂ V₂)
    (σ₁ : Representation ℝ G₁ W₁) (σ₂ : Representation ℝ G₂ W₂) :
    Representation.IntertwiningMap ρ₁ σ₁ ⊗[ℝ] Representation.IntertwiningMap ρ₂ σ₂ ≃ₗ[ℝ]
      Representation.IntertwiningMap
        (binExternalTensorRep ρ₁ ρ₂) (binExternalTensorRep σ₁ σ₂) :=
  LinearEquiv.ofBijective (binExternalTensorIntertwiningMap ρ₁ ρ₂ σ₁ σ₂)
    (binExternalTensorIntertwiningMap_bijective ρ₁ ρ₂ σ₁ σ₂)

/-- Canonical `ℝ`-linear map
`(⨂[ℝ] r : Fin p, Hom_{G r}(V r, W r)) →ₗ[ℝ] Hom_{∀ r, G r}(⨂_r V r, ⨂_r W r)`
sending `PiTensorProduct.tprod ℝ f` to `PiTensorProduct.map fun r ↦ (f r).toLinearMap`. -/
noncomputable def externalTensorIntertwiningMap {p : ℕ} {G : Fin p → Type*} [∀ r, Monoid (G r)]
    {V W : Fin p → Type*} [∀ r, AddCommGroup (V r)] [∀ r, Module ℝ (V r)]
    [∀ r, AddCommGroup (W r)] [∀ r, Module ℝ (W r)]
    (ρV : ∀ r, Representation ℝ (G r) (V r)) (ρW : ∀ r, Representation ℝ (G r) (W r)) :
    (⨂[ℝ] r : Fin p, Representation.IntertwiningMap (ρV r) (ρW r)) →ₗ[ℝ]
      Representation.IntertwiningMap (externalTensorRep ρV) (externalTensorRep ρW) where
  toFun z :=
    let L : (⨂[ℝ] r, V r) →ₗ[ℝ] (⨂[ℝ] r, W r) := PiTensorProduct.piTensorHomMap
      (PiTensorProduct.map (fun r ↦
        (@Representation.IntertwiningMap.toLinearMapl ℝ (G r) (V r) (W r)
          _ _ _ _ _ _ (ρV r) (ρW r))) z)
    LinearMap.intertwiningMap_of_isIntertwiningMap
      (externalTensorRep ρV) (externalTensorRep ρW) L fun g x ↦ by
        induction z using PiTensorProduct.induction_on with
        | smul_tprod c f =>
          simp only [L, map_smul, PiTensorProduct.map_tprod,
            Representation.IntertwiningMap.toLinearMapl_apply,
            PiTensorProduct.piTensorHomMap_tprod_eq_map, LinearMap.smul_apply]
          congr 1
          suffices H : (PiTensorProduct.map fun r ↦ (f r).toLinearMap) ∘ₗ
                (PiTensorProduct.map fun r ↦ ρV r (g r)) =
              (PiTensorProduct.map fun r ↦ ρW r (g r)) ∘ₗ
                (PiTensorProduct.map fun r ↦ (f r).toLinearMap) by
            simpa [externalTensorRep_apply] using LinearMap.congr_fun H x
          rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
          congr 1; ext r : 1; exact (f r).isIntertwining' (g r)
        | add z₁ z₂ hz₁ hz₂ =>
          simp only [L, map_add, LinearMap.add_apply] at hz₁ hz₂ ⊢; rw [hz₁, hz₂]
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
theorem toLinearMap_externalTensorIntertwiningMap_tprod {p : ℕ} {G : Fin p → Type*}
    [∀ r, Monoid (G r)] {V W : Fin p → Type*} [∀ r, AddCommGroup (V r)] [∀ r, Module ℝ (V r)]
    [∀ r, AddCommGroup (W r)] [∀ r, Module ℝ (W r)]
    (ρV : ∀ r, Representation ℝ (G r) (V r)) (ρW : ∀ r, Representation ℝ (G r) (W r))
    (f : ∀ r, Representation.IntertwiningMap (ρV r) (ρW r)) :
    (externalTensorIntertwiningMap ρV ρW (PiTensorProduct.tprod ℝ f)).toLinearMap =
      PiTensorProduct.map fun r ↦ (f r).toLinearMap := by
  ext v; simp [externalTensorIntertwiningMap]

private def prodFinConsMulEquiv {p : ℕ} (G : Fin (p + 1) → Type*) [∀ r, Monoid (G r)] :
    G 0 × (∀ i : Fin p, G i.succ) ≃* (∀ r : Fin (p + 1), G r) where
  toFun x := Fin.cons x.1 x.2
  invFun g := (g 0, Fin.tail g)
  left_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  right_inv _ := funext fun r ↦ Fin.cases rfl (fun _ ↦ rfl) r
  map_mul' _ _ := funext fun r ↦ Fin.cases rfl (fun _ ↦ rfl) r

private theorem finConsEquiv_binExternalTensorRep {p : ℕ} {G : Fin (p + 1) → Type*}
    [∀ r, Monoid (G r)] {U : Fin (p + 1) → Type*} [∀ r, AddCommGroup (U r)]
    [∀ r, Module ℝ (U r)] (ρ : ∀ r, Representation ℝ (G r) (U r))
    (g : G 0 × (∀ i : Fin p, G i.succ)) (y : U 0 ⊗[ℝ] (⨂[ℝ] i : Fin p, U i.succ)) :
    PiTensorProduct.finConsEquiv ℝ U
      (binExternalTensorRep (ρ 0) (externalTensorRep fun i : Fin p ↦ ρ i.succ) g y) =
      externalTensorRep ρ (prodFinConsMulEquiv G g) (PiTensorProduct.finConsEquiv ℝ U y) := by
  induction y using TensorProduct.inductionOn with
  | tmul y₀ y' =>
    induction y' using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      rw [binExternalTensorRep_apply, TensorProduct.map_tmul, map_smul, externalTensorRep_tprod,
        TensorProduct.tmul_smul, map_smul, PiTensorProduct.finConsEquiv_tmul,
        TensorProduct.tmul_smul, map_smul, PiTensorProduct.finConsEquiv_tmul,
        map_smul, externalTensorRep_tprod]
      congr 2; ext r; exact Fin.cases rfl (fun _ ↦ rfl) r
    | add a b ha hb =>
      simp only [binExternalTensorRep_apply, TensorProduct.tmul_add, map_add] at ha hb ⊢
      rw [ha, hb]
  | add a b ha hb => simp only [binExternalTensorRep_apply, map_add] at ha hb ⊢; rw [ha, hb]

private theorem externalTensorIntertwiningMap_bijective_aux :
    ∀ (p : ℕ) {G : Fin p → Type*} [∀ r, Monoid (G r)]
      {V W : Fin p → Type*} [∀ r, AddCommGroup (V r)] [∀ r, Module ℝ (V r)]
      [∀ r, AddCommGroup (W r)] [∀ r, Module ℝ (W r)] [∀ r, Module.Finite ℝ (V r)]
      (ρV : ∀ r, Representation ℝ (G r) (V r)) (ρW : ∀ r, Representation ℝ (G r) (W r)),
      Function.Bijective (externalTensorIntertwiningMap ρV ρW)
  | 0, _, _, V, W, _, _, _, _, _, ρV, ρW => by
    let eDom : (⨂[ℝ] r : Fin 0, Representation.IntertwiningMap (ρV r) (ρW r)) ≃ₗ[ℝ] ℝ :=
      PiTensorProduct.isEmptyEquiv (Fin 0)
    let eV : (⨂[ℝ] r : Fin 0, V r) ≃ₗ[ℝ] ℝ := PiTensorProduct.isEmptyEquiv (Fin 0)
    let eW : (⨂[ℝ] r : Fin 0, W r) ≃ₗ[ℝ] ℝ := PiTensorProduct.isEmptyEquiv (Fin 0)
    have hV_id : ∀ g, externalTensorRep ρV g = LinearMap.id := fun g ↦ by
      rw [externalTensorRep_apply, show (fun r : Fin 0 ↦ ρV r (g r)) = fun _ ↦ LinearMap.id from
        funext fun r ↦ Fin.elim0 r, PiTensorProduct.map_id]
    have hW_id : ∀ g, externalTensorRep ρW g = LinearMap.id := fun g ↦ by
      rw [externalTensorRep_apply, show (fun r : Fin 0 ↦ ρW r (g r)) = fun _ ↦ LinearMap.id from
        funext fun r ↦ Fin.elim0 r, PiTensorProduct.map_id]
    let eCod : Representation.IntertwiningMap (externalTensorRep ρV) (externalTensorRep ρW) ≃ₗ[ℝ]
        ℝ :=
      { toFun := fun F ↦ eW (F (eV.symm 1))
        invFun := fun c ↦ LinearMap.intertwiningMap_of_isIntertwiningMap (externalTensorRep ρV)
          (externalTensorRep ρW) (c • (eW.symm.toLinearMap ∘ₗ eV.toLinearMap)) fun g x ↦ by
            rw [hV_id, hW_id, LinearMap.id_apply, LinearMap.id_apply]
        left_inv := fun F ↦ by
          apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro x
          have hx : x = eV x • eV.symm 1 := by
            rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
          have hW : eW.symm (eV x) = eV x • eW.symm 1 := by
            rw [← map_smul, smul_eq_mul, mul_one]
          change eW (F (eV.symm 1)) • eW.symm (eV x) = F x
          rw [hW, smul_comm, ← map_smul, show eW (F (eV.symm 1)) • (1 : ℝ) = eW (F (eV.symm 1)) by
            simp, eW.symm_apply_apply, ← map_smul, ← hx]
        right_inv := fun c ↦ by simp [smul_eq_mul]
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    have hcomp :
        eCod.toLinearMap.comp (externalTensorIntertwiningMap ρV ρW) = eDom.toLinearMap := by
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro f
      have heV : eV.symm 1 = PiTensorProduct.tprod ℝ isEmptyElim := by
        apply eV.injective; simp [eV]
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        eDom, eCod, PiTensorProduct.isEmptyEquiv_apply_tprod]
      change eW ((externalTensorIntertwiningMap ρV ρW (PiTensorProduct.tprod ℝ f)).toLinearMap
        (eV.symm 1)) = 1
      rw [heV, toLinearMap_externalTensorIntertwiningMap_tprod, PiTensorProduct.map_tprod,
        show (fun r : Fin 0 ↦ (f r).toLinearMap (isEmptyElim r)) = isEmptyElim from
          funext fun r ↦ Fin.elim0 r]
      exact PiTensorProduct.isEmptyEquiv_apply_tprod _ _
    exact (Function.Bijective.of_comp_iff' eCod.bijective _).mp (by
      change Function.Bijective (eCod.toLinearMap.comp (externalTensorIntertwiningMap ρV ρW))
      rw [hcomp]; exact eDom.bijective)
  | p + 1, G, _, V, W, _, _, _, _, _, ρV, ρW => by
    let ρV' : ∀ i : Fin p, Representation ℝ (G i.succ) (V i.succ) := fun i ↦ ρV i.succ
    let ρW' : ∀ i : Fin p, Representation ℝ (G i.succ) (W i.succ) := fun i ↦ ρW i.succ
    have hfinV' : Module.Finite ℝ (⨂[ℝ] i : Fin p, V i.succ) :=
      Module.Finite.of_basis (Basis.piTensorProduct fun i ↦ Module.finBasis ℝ (V i.succ))
    let eIH := LinearEquiv.ofBijective (externalTensorIntertwiningMap ρV' ρW')
      (externalTensorIntertwiningMap_bijective_aux p ρV' ρW')
    let eSplit := (PiTensorProduct.finConsEquiv ℝ
      (fun r ↦ Representation.IntertwiningMap (ρV r) (ρW r))).symm
    let eBin := binExternalTensorIntertwiningEquiv (ρV 0) (externalTensorRep ρV')
      (ρW 0) (externalTensorRep ρW')
    let φG := prodFinConsMulEquiv G
    let eV := PiTensorProduct.finConsEquiv ℝ V
    let eW := PiTensorProduct.finConsEquiv ℝ W
    let eConj : Representation.IntertwiningMap
          (binExternalTensorRep (ρV 0) (externalTensorRep ρV'))
          (binExternalTensorRep (ρW 0) (externalTensorRep ρW')) ≃ₗ[ℝ]
        Representation.IntertwiningMap (externalTensorRep ρV) (externalTensorRep ρW) :=
      { toFun := fun F ↦ LinearMap.intertwiningMap_of_isIntertwiningMap
          (externalTensorRep ρV) (externalTensorRep ρW)
          (eW.toLinearMap ∘ₗ F.toLinearMap ∘ₗ eV.symm.toLinearMap) fun g x ↦ by
            have hinv : g = φG (g 0, Fin.tail g) := (φG.apply_symm_apply g).symm
            have heV : eV.symm (externalTensorRep ρV g x) =
                binExternalTensorRep (ρV 0) (externalTensorRep ρV') (g 0, Fin.tail g)
                  (eV.symm x) := by
              apply eV.injective; rw [LinearEquiv.apply_symm_apply,
                finConsEquiv_binExternalTensorRep, LinearEquiv.apply_symm_apply, ← hinv]
            have heW := finConsEquiv_binExternalTensorRep ρW (g 0, Fin.tail g) (F (eV.symm x))
            rw [← hinv] at heW
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
              Representation.IntertwiningMap.toLinearMap_apply]
            rw [heV, F.isIntertwining _ _, ← heW]
        invFun := fun G ↦ LinearMap.intertwiningMap_of_isIntertwiningMap
          (binExternalTensorRep (ρV 0) (externalTensorRep ρV'))
          (binExternalTensorRep (ρW 0) (externalTensorRep ρW'))
          (eW.symm.toLinearMap ∘ₗ G.toLinearMap ∘ₗ eV.toLinearMap) fun g y ↦ by
            have heW : ∀ z, eW.symm (externalTensorRep ρW (φG g) z) =
                binExternalTensorRep (ρW 0) (externalTensorRep ρW') g (eW.symm z) := fun z ↦ by
              apply eW.injective; rw [LinearEquiv.apply_symm_apply,
                finConsEquiv_binExternalTensorRep, LinearEquiv.apply_symm_apply]
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
              Representation.IntertwiningMap.toLinearMap_apply]
            rw [finConsEquiv_binExternalTensorRep, G.isIntertwining _ _, heW]
        left_inv := fun F ↦ by apply Representation.IntertwiningMap.ext; ext y; simp
        right_inv := fun G ↦ by apply Representation.IntertwiningMap.ext; ext x; simp
        map_add' := fun _ _ ↦ by ext x; simp
        map_smul' := fun _ _ ↦ by ext x; simp }
    let eAll := eSplit.trans ((LinearEquiv.lTensor (Representation.IntertwiningMap (ρV 0) (ρW 0))
      eIH).trans (eBin.trans eConj))
    have heq : externalTensorIntertwiningMap ρV ρW = eAll.toLinearMap := by
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro f
      apply Representation.IntertwiningMap.ext; apply PiTensorProduct.ext
      apply MultilinearMap.ext; intro v
      have hstep : (eAll (PiTensorProduct.tprod ℝ f)).toLinearMap =
          eW.toLinearMap ∘ₗ
            (eBin (f 0 ⊗ₜ[ℝ] eIH (PiTensorProduct.tprod ℝ (Fin.tail f)))).toLinearMap ∘ₗ
            eV.symm.toLinearMap := by
        dsimp only [eAll]; rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
          LinearEquiv.trans_apply]
        simp only [eSplit, PiTensorProduct.finConsEquiv_symm_tprod, LinearEquiv.lTensor_tmul]; rfl
      simp only [LinearMap.compMultilinearMap_apply,
        toLinearMap_externalTensorIntertwiningMap_tprod, PiTensorProduct.map_tprod,
        LinearEquiv.coe_toLinearMap]
      rw [hstep, LinearMap.comp_apply, LinearMap.comp_apply]
      change _ = eW ((eBin (f 0 ⊗ₜ[ℝ] eIH (PiTensorProduct.tprod ℝ (Fin.tail f)))).toLinearMap
        (eV.symm (PiTensorProduct.tprod ℝ v)))
      rw [PiTensorProduct.finConsEquiv_symm_tprod]
      change _ = eW ((binExternalTensorIntertwiningMap (ρV 0) (externalTensorRep ρV') (ρW 0)
          (externalTensorRep ρW') (f 0 ⊗ₜ[ℝ] eIH (PiTensorProduct.tprod ℝ (Fin.tail f)))
        ).toLinearMap (v 0 ⊗ₜ[ℝ] PiTensorProduct.tprod ℝ (Fin.tail v)))
      rw [toLinearMap_binExternalTensorIntertwiningMap_tmul, TensorProduct.map_tmul]
      change _ = eW (f 0 (v 0) ⊗ₜ[ℝ]
        (externalTensorIntertwiningMap ρV' ρW' (PiTensorProduct.tprod ℝ (Fin.tail f))).toLinearMap
          (PiTensorProduct.tprod ℝ (Fin.tail v)))
      rw [toLinearMap_externalTensorIntertwiningMap_tprod, PiTensorProduct.map_tprod]
      simp only [eW, PiTensorProduct.finConsEquiv_tmul]
      congr 1; ext r; exact Fin.cases rfl (fun _ ↦ rfl) r
    rw [heq]; exact eAll.bijective

/-- **Section 8 external tensor hom isomorphism (Eqs. (40) and (43))**: for finite-dimensional
representations `ρV r`, `ρW r`,
`⨂_r Hom_{G r}(V r, W r) ≃ₗ[ℝ] Hom_{∀ r, G r}(⨂_r V r, ⨂_r W r)`
mapping `PiTensorProduct.tprod ℝ f` to `PiTensorProduct.map fun r ↦ (f r).toLinearMap`. -/
noncomputable def externalTensorIntertwiningEquiv {p : ℕ} {G : Fin p → Type*} [∀ r, Monoid (G r)]
    {V W : Fin p → Type*} [∀ r, AddCommGroup (V r)] [∀ r, Module ℝ (V r)]
    [∀ r, AddCommGroup (W r)] [∀ r, Module ℝ (W r)] [∀ r, Module.Finite ℝ (V r)]
    (ρV : ∀ r, Representation ℝ (G r) (V r)) (ρW : ∀ r, Representation ℝ (G r) (W r)) :
    (⨂[ℝ] r : Fin p, Representation.IntertwiningMap (ρV r) (ρW r)) ≃ₗ[ℝ]
      Representation.IntertwiningMap (externalTensorRep ρV) (externalTensorRep ρW) :=
  LinearEquiv.ofBijective (externalTensorIntertwiningMap ρV ρW)
    (externalTensorIntertwiningMap_bijective_aux p ρV ρW)

@[simp]
theorem toLinearMap_externalTensorIntertwiningEquiv_tprod {p : ℕ} {G : Fin p → Type*}
    [∀ r, Monoid (G r)] {V W : Fin p → Type*} [∀ r, AddCommGroup (V r)] [∀ r, Module ℝ (V r)]
    [∀ r, AddCommGroup (W r)] [∀ r, Module ℝ (W r)] [∀ r, Module.Finite ℝ (V r)]
    (ρV : ∀ r, Representation ℝ (G r) (V r)) (ρW : ∀ r, Representation ℝ (G r) (W r))
    (f : ∀ r, Representation.IntertwiningMap (ρV r) (ρW r)) :
    (externalTensorIntertwiningEquiv ρV ρW (PiTensorProduct.tprod ℝ f)).toLinearMap =
      PiTensorProduct.map fun r ↦ (f r).toLinearMap :=
  toLinearMap_externalTensorIntertwiningMap_tprod ρV ρW f

end Papers.arxiv_2212_08630
