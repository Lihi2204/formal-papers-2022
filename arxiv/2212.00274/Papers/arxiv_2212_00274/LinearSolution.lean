module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiqiang Zhang, Xiankun Du,
   "Set-theoretical solutions to the Hom-Yang-Baxter equation and Hom-cycle sets",
   arXiv:2212.00274 (v1), https://arxiv.org/abs/2212.00274. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_00274.Preliminaries
public import Mathlib.LinearAlgebra.TensorProduct.Basis

import Mathlib.LinearAlgebra.StdBasis

/-!
# Linear and Set-Theoretic Solutions of the Hom-Yang--Baxter Equation

This module formalizes the component-map characterization of set-theoretic solutions of the
Hom-Yang--Baxter equation (HYBE), linear solutions of the HYBE on tensor squares $V \otimes_R V$,
the basis extension and basis restriction correspondence between set-theoretic and linear HYBE
solutions, and explicit nontrivial positive and negative separation witnesses. All declarations
are proved under standard Lean axioms inside `namespace Papers.«arxiv-2212.00274»`.

## Main declarations

- `Papers.«arxiv-2212.00274».isHYBESolution_iff_ybeLeft_ybeRight_forall`,
  `Papers.«arxiv-2212.00274».isHYBESolution_iff_ybeLeft_ybeRight`,
  `Papers.«arxiv-2212.00274».isHYBESolution_id_right_iff_ybeLeft_ybeRight`: four-condition
  component-map characterization of set-theoretic HYBE solutions and its specialization at
  $\alpha = \mathrm{id}$.
- `Papers.«arxiv-2212.00274».LinearHYBE.homTensor12`,
  `Papers.«arxiv-2212.00274».LinearHYBE.homTensor23`,
  `Papers.«arxiv-2212.00274».LinearHYBE.IsHYBESolution`,
  `Papers.«arxiv-2212.00274».LinearHYBE.isHYBESolution_iff_tmul`,
  `Papers.«arxiv-2212.00274».LinearHYBE.isHYBESolution_comm`: linear Hom-Yang--Baxter equation on
  $V \otimes_R V$.
- `Papers.«arxiv-2212.00274».LinearHYBE.basisHomExt`,
  `Papers.«arxiv-2212.00274».LinearHYBE.basisSolExt`,
  `Papers.«arxiv-2212.00274».LinearHYBE.isHYBESolution_of_basis_ext`,
  `Papers.«arxiv-2212.00274».LinearHYBE.isHYBESolution_basisSolExt`,
  `Papers.«arxiv-2212.00274».LinearHYBE.isHYBESolution_iff_of_basis_ext`,
  `Papers.«arxiv-2212.00274».LinearHYBE.isHYBESolution_basisSolExt_iff`,
  `Papers.«arxiv-2212.00274».LinearHYBE.basisHomRestrict`,
  `Papers.«arxiv-2212.00274».LinearHYBE.basisSolRestrict`,
  `Papers.«arxiv-2212.00274».LinearHYBE.isHYBESolution_basisSolRestrict`,
  `Papers.«arxiv-2212.00274».LinearHYBE.existsUnique_isHYBESolution_of_mapsTo_basis`,
  `Papers.«arxiv-2212.00274».LinearHYBE.isHYBESolution_iff_of_basis_ext_field`,
  `Papers.«arxiv-2212.00274».LinearHYBE.existsUnique_isHYBESolution_of_mapsTo_basis_field`:
  linear extension and basis restriction between set-theoretic and linear HYBE solutions over
  commutative semirings and fields.
- `Papers.«arxiv-2212.00274».exists_nontrivial_isHomQuadratic`,
  `Papers.«arxiv-2212.00274».exists_nontrivial_not_isHomQuadratic`,
  `Papers.«arxiv-2212.00274».exists_nontrivial_isHYBESolution_and_not_isYBESolution`,
  `Papers.«arxiv-2212.00274».exists_nontrivial_not_isHYBESolution`,
  `Papers.«arxiv-2212.00274».LinearHYBE.exists_nontrivial_isHYBESolution`,
  `Papers.«arxiv-2212.00274».LinearHYBE.exists_nontrivial_not_isHYBESolution`: positive and
  negative nontrivial separation witnesses.

## Source correspondence

References `20221201.tex`:
- Section 3, Definition 3.1 (lines 342--349):
  `LinearHYBE.homTensor12`, `LinearHYBE.homTensor23`, `LinearHYBE.IsHYBESolution`,
  `LinearHYBE.isHYBESolution_iff_tmul`, `LinearHYBE.isHYBESolution_comm`.
- Section 3, Theorem 3.3 (lines 373--384):
  `LinearHYBE.basisHomExt`, `LinearHYBE.basisSolExt`, `LinearHYBE.eq_basisHomExt_of_apply_basis`,
  `LinearHYBE.eq_basisSolExt_of_tmul_basis`, `LinearHYBE.isHYBESolution_of_basis_ext`,
  `LinearHYBE.isHYBESolution_basisSolExt`, `LinearHYBE.basisHomRestrict`,
  `LinearHYBE.basisHomRestrict_spec`, `LinearHYBE.basisSolRestrict`,
  `LinearHYBE.basisSolRestrict_spec`, `LinearHYBE.isHYBESolution_iff_of_basis_ext`,
  `LinearHYBE.isHYBESolution_basisSolExt_iff`, `LinearHYBE.basisHomRestrict_unique`,
  `LinearHYBE.basisSolRestrict_unique`, `LinearHYBE.isHYBESolution_basisSolRestrict`,
  `LinearHYBE.existsUnique_isHYBESolution_of_mapsTo_basis`,
  `LinearHYBE.isHYBESolution_iff_of_basis_ext_field`,
  `LinearHYBE.existsUnique_isHYBESolution_of_mapsTo_basis_field`.
- Section 3, Lemma 3.4 `\label{Sec3LemSHYBE}` and line 402 specializing to Theorem 2.2
  `\label{YBEs}` (lines 388--403):
  `isHYBESolution_iff_ybeLeft_ybeRight_forall`, `isHYBESolution_iff_ybeLeft_ybeRight`,
  `isHYBESolution_id_right_iff_ybeLeft_ybeRight`.
-/

public section

namespace Papers.arxiv_2212_00274

open YangBaxter
open scoped TensorProduct

/-! ### Section 1: Component-Map Characterization of Set-Theoretic HYBE Solutions -/

section SetTheoreticHYBEComponent
variable {X : Type*}

/-- Pointwise four-condition characterization of `IsHYBESolution` in terms of the left and right
component maps $\lambda_x = \text{`ybeLeft r x`}$ and $\rho_y = \text{`ybeRight r y`}$. -/
theorem isHYBESolution_iff_ybeLeft_ybeRight_forall (r : X × X → X × X) (α : X → X) :
    IsHYBESolution r α ↔
      (∀ x y : X, α (ybeLeft r x y) = ybeLeft r (α x) (α y) ∧
        α (ybeRight r x y) = ybeRight r (α x) (α y)) ∧
      (∀ x y z : X,
        α (ybeLeft r (α x) (ybeLeft r y z)) =
          ybeLeft r (α (ybeLeft r x y)) (ybeLeft r (ybeRight r y x) (α z))) ∧
      (∀ x y z : X,
        ybeRight r (ybeLeft r (ybeRight r y x) (α z)) (α (ybeLeft r x y)) =
          ybeLeft r (ybeRight r (ybeLeft r y z) (α x)) (α (ybeRight r z y))) ∧
      (∀ x y z : X,
        α (ybeRight r (α y) (ybeRight r x z)) =
          ybeRight r (α (ybeRight r y x)) (ybeRight r (ybeLeft r x y) (α z))) := by
  rw [isHYBESolution_iff, isHomQuadratic_iff_ybeLeft_ybeRight]
  refine and_congr
    ⟨fun ⟨hL, hR⟩ x y ↦ ⟨congr_fun (hL x) y, congr_fun (hR x) y⟩,
     fun h ↦ ⟨fun x ↦ funext fun y ↦ (h x y).1, fun x ↦ funext fun y ↦ (h x y).2⟩⟩ ?_
  constructor
  · intro h
    have hpt := fun x y z ↦ congr_fun h (x, y, z)
    exact ⟨fun x y z ↦ congr_arg Prod.fst (hpt x y z),
      fun x y z ↦ (congr_arg (Prod.fst ∘ Prod.snd) (hpt x y z)).symm,
      fun x y z ↦ (congr_arg (Prod.snd ∘ Prod.snd) (hpt z x y)).symm⟩
  · rintro ⟨hc1, hc2, hc3⟩
    funext ⟨x, y, z⟩
    simp only [Function.comp_apply, homMap23_apply, homMap12_apply, Prod.mk.injEq]
    exact ⟨hc1 x y z, (hc2 x y z).symm, (hc3 y z x).symm⟩

/-- Functional-composition four-condition characterization of `IsHYBESolution` in terms of the
component maps $\lambda_x = \text{`ybeLeft r x`}$ and $\rho_y = \text{`ybeRight r y`}$. -/
theorem isHYBESolution_iff_ybeLeft_ybeRight (r : X × X → X × X) (α : X → X) :
    IsHYBESolution r α ↔
      (∀ x : X, α ∘ ybeLeft r x = ybeLeft r (α x) ∘ α ∧
        α ∘ ybeRight r x = ybeRight r (α x) ∘ α) ∧
      (∀ x y : X,
        α ∘ ybeLeft r (α x) ∘ ybeLeft r y =
          ybeLeft r (α (ybeLeft r x y)) ∘ ybeLeft r (ybeRight r y x) ∘ α) ∧
      (∀ x y z : X,
        ybeRight r (ybeLeft r (ybeRight r y x) (α z)) (α (ybeLeft r x y)) =
          ybeLeft r (ybeRight r (ybeLeft r y z) (α x)) (α (ybeRight r z y))) ∧
      (∀ x y : X,
        α ∘ ybeRight r (α y) ∘ ybeRight r x =
          ybeRight r (α (ybeRight r y x)) ∘ ybeRight r (ybeLeft r x y) ∘ α) := by
  rw [isHYBESolution_iff_ybeLeft_ybeRight_forall]
  refine and_congr ?_ (and_congr ?_ (and_congr Iff.rfl ?_))
  · exact ⟨fun h x ↦ ⟨funext fun y ↦ (h x y).1, funext fun y ↦ (h x y).2⟩,
      fun h x y ↦ ⟨congr_fun (h x).1 y, congr_fun (h x).2 y⟩⟩
  · exact ⟨fun h x y ↦ funext fun z ↦ h x y z, fun h x y z ↦ congr_fun (h x y) z⟩
  · exact ⟨fun h x y ↦ funext fun z ↦ h x y z, fun h x y z ↦ congr_fun (h x y) z⟩

/-- Specialization of the four-condition HYBE characterization at $\alpha = \mathrm{id}_X$,
recovering `YangBaxter.isYBESolution_iff_ybeLeft_ybeRight` in terms of $\lambda_x$ and
$\rho_y$. -/
theorem isHYBESolution_id_right_iff_ybeLeft_ybeRight (r : X × X → X × X) :
    IsHYBESolution r id ↔
      (∀ x y z : X,
        ybeLeft r (ybeLeft r x y) (ybeLeft r (ybeRight r y x) z) =
          ybeLeft r x (ybeLeft r y z)) ∧
      (∀ x y z : X,
        ybeRight r (ybeLeft r (ybeRight r y x) z) (ybeLeft r x y) =
          ybeLeft r (ybeRight r (ybeLeft r y z) x) (ybeRight r z y)) ∧
      (∀ x y z : X,
        ybeRight r z (ybeRight r y x) =
          ybeRight r (ybeRight r z y) (ybeRight r (ybeLeft r y z) x)) :=
  (isHYBESolution_id_right_iff r).trans (YangBaxter.isYBESolution_iff_ybeLeft_ybeRight r)

end SetTheoreticHYBEComponent

/-! ### Section 2: Linear Hom-Yang--Baxter Equation and Basis Extension / Restriction -/

namespace LinearHYBE

section LinearOps
variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- For $\Phi : V \otimes_R V \to_R V \otimes_R V$ and $\alpha : V \to_R V$,
`LinearHYBE.homTensor12` is the $R$-linear operator
$\Phi \otimes_R \alpha : (V \otimes_R V) \otimes_R V \to_R (V \otimes_R V) \otimes_R V$. -/
@[expose] def homTensor12 (Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V) (α : V →ₗ[R] V) :
    (V ⊗[R] V) ⊗[R] V →ₗ[R] (V ⊗[R] V) ⊗[R] V :=
  TensorProduct.map Φ α

lemma homTensor12_def (Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V) (α : V →ₗ[R] V) :
    homTensor12 Φ α = TensorProduct.map Φ α := rfl

lemma homTensor12_tmul_left (Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V) (α : V →ₗ[R] V)
    (t : V ⊗[R] V) (w : V) : homTensor12 Φ α (t ⊗ₜ[R] w) = Φ t ⊗ₜ[R] α w :=
  TensorProduct.map_tmul Φ α t w

@[simp, grind =] lemma homTensor12_tmul (Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V) (α : V →ₗ[R] V)
    (u v w : V) : homTensor12 Φ α ((u ⊗ₜ[R] v) ⊗ₜ[R] w) = Φ (u ⊗ₜ[R] v) ⊗ₜ[R] α w :=
  TensorProduct.map_tmul Φ α (u ⊗ₜ[R] v) w

/-- For $\alpha : V \to_R V$ and $\Phi : V \otimes_R V \to_R V \otimes_R V$,
`LinearHYBE.homTensor23` is the $R$-linear operator
$\alpha \otimes_R \Phi : (V \otimes_R V) \otimes_R V \to_R (V \otimes_R V) \otimes_R V$ transported
across the tensor-product associator. -/
@[expose] def homTensor23 (α : V →ₗ[R] V) (Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    (V ⊗[R] V) ⊗[R] V →ₗ[R] (V ⊗[R] V) ⊗[R] V :=
  (TensorProduct.assoc R V V V).symm.toLinearMap.comp
    ((TensorProduct.map α Φ).comp (TensorProduct.assoc R V V V).toLinearMap)

lemma homTensor23_def (α : V →ₗ[R] V) (Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    homTensor23 α Φ = (TensorProduct.assoc R V V V).symm.toLinearMap.comp
      ((TensorProduct.map α Φ).comp (TensorProduct.assoc R V V V).toLinearMap) := rfl

@[simp, grind =] lemma homTensor23_tmul (α : V →ₗ[R] V) (Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V)
    (u v w : V) : homTensor23 α Φ ((u ⊗ₜ[R] v) ⊗ₜ[R] w) =
      (TensorProduct.assoc R V V V).symm (α u ⊗ₜ[R] Φ (v ⊗ₜ[R] w)) := rfl

/-- Given an $R$-module $V$ and linear maps $\Phi : V \otimes_R V \to_R V \otimes_R V$ and
$\alpha : V \to_R V$, the pair $(\Phi, \alpha)$ is a linear solution of the Hom-Yang--Baxter
equation (HYBE) if $\Phi \circ (\alpha \otimes_R \alpha) = (\alpha \otimes_R \alpha) \circ \Phi$
and $(\alpha \otimes_R \Phi) \circ (\Phi \otimes_R \alpha) \circ (\alpha \otimes_R \Phi) =
(\Phi \otimes_R \alpha) \circ (\alpha \otimes_R \Phi) \circ (\Phi \otimes_R \alpha)$. -/
@[expose] def IsHYBESolution (Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V) (α : V →ₗ[R] V) : Prop :=
  Φ.comp (TensorProduct.map α α) = (TensorProduct.map α α).comp Φ ∧
    ((homTensor23 α Φ).comp (homTensor12 Φ α)).comp (homTensor23 α Φ) =
      ((homTensor12 Φ α).comp (homTensor23 α Φ)).comp (homTensor12 Φ α)

lemma isHYBESolution_def (Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V) (α : V →ₗ[R] V) :
    IsHYBESolution Φ α =
      (Φ.comp (TensorProduct.map α α) = (TensorProduct.map α α).comp Φ ∧
        ((homTensor23 α Φ).comp (homTensor12 Φ α)).comp (homTensor23 α Φ) =
          ((homTensor12 Φ α).comp (homTensor23 α Φ)).comp (homTensor12 Φ α)) := rfl

@[simp, grind =] lemma isHYBESolution_iff (Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V) (α : V →ₗ[R] V) :
    IsHYBESolution Φ α ↔
      Φ.comp (TensorProduct.map α α) = (TensorProduct.map α α).comp Φ ∧
        ((homTensor23 α Φ).comp (homTensor12 Φ α)).comp (homTensor23 α Φ) =
          ((homTensor12 Φ α).comp (homTensor23 α Φ)).comp (homTensor12 Φ α) := Iff.rfl

private lemma triple_tensor_ext {W : Type*} [AddCommMonoid W] [Module R W]
    {f g : (V ⊗[R] V) ⊗[R] V →ₗ[R] W}
    (h : ∀ u v w : V, f ((u ⊗ₜ[R] v) ⊗ₜ[R] w) = g ((u ⊗ₜ[R] v) ⊗ₜ[R] w)) : f = g :=
  TensorProduct.ext' fun t w ↦
    TensorProduct.inductionOn t (fun u v ↦ h u v w) fun x y ihx ihy ↦ by
      simp only [TensorProduct.add_tmul, map_add, ihx, ihy]

/-- Pure-tensor criterion for `LinearHYBE.IsHYBESolution` on $u \otimes_R v$ and
$(u \otimes_R v) \otimes_R w$. -/
theorem isHYBESolution_iff_tmul (Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V) (α : V →ₗ[R] V) :
    IsHYBESolution Φ α ↔
      (∀ u v : V, Φ (α u ⊗ₜ[R] α v) = TensorProduct.map α α (Φ (u ⊗ₜ[R] v))) ∧
      (∀ u v w : V,
        homTensor23 α Φ (homTensor12 Φ α (homTensor23 α Φ ((u ⊗ₜ[R] v) ⊗ₜ[R] w))) =
          homTensor12 Φ α (homTensor23 α Φ (homTensor12 Φ α ((u ⊗ₜ[R] v) ⊗ₜ[R] w)))) := by
  rw [isHYBESolution_iff]
  refine and_congr
    ⟨fun h u v ↦ by simpa only [LinearMap.comp_apply, TensorProduct.map_tmul] using
      LinearMap.congr_fun h (u ⊗ₜ[R] v),
     fun h ↦ TensorProduct.ext' fun u v ↦ by
      simpa only [LinearMap.comp_apply, TensorProduct.map_tmul] using h u v⟩
    ⟨fun h u v w ↦ by simpa only [LinearMap.comp_apply] using
      LinearMap.congr_fun h ((u ⊗ₜ[R] v) ⊗ₜ[R] w),
     fun h ↦ triple_tensor_ext fun u v w ↦ by simpa only [LinearMap.comp_apply] using h u v w⟩

/-- The tensor twist `(TensorProduct.comm R V V).toLinearMap` forms a linear HYBE solution with
every linear endomorphism $\alpha : V \to_R V$. -/
theorem isHYBESolution_comm (α : V →ₗ[R] V) :
    IsHYBESolution (TensorProduct.comm R V V).toLinearMap α := by
  rw [isHYBESolution_iff_tmul]
  refine ⟨fun u v ↦ rfl, fun u v w ↦ ?_⟩
  simp only [homTensor23_tmul, homTensor12_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    TensorProduct.assoc_symm_tmul]

end LinearOps

/-! ### Basis Extension and Restriction -/

noncomputable section BasisExtension
variable {R V X : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- Canonical $R$-linear extension `b.constr R (b ∘ α₀) : V →ₗ[R] V` of a set map
$\alpha_0 : X \to X$ along a basis $b : \text{`Module.Basis X R V`}$. -/
def basisHomExt (b : Module.Basis X R V) (α₀ : X → X) : V →ₗ[R] V :=
  b.constr R (b ∘ α₀)

lemma basisHomExt_def (b : Module.Basis X R V) (α₀ : X → X) :
    basisHomExt b α₀ = b.constr R (b ∘ α₀) := by rfl

@[simp, grind =] lemma basisHomExt_apply_basis (b : Module.Basis X R V) (α₀ : X → X) (x : X) :
    basisHomExt b α₀ (b x) = b (α₀ x) := by
  simp only [basisHomExt_def, Module.Basis.constr_basis, Function.comp_apply]

/-- Uniqueness of the linear extension of $\alpha_0 : X \to X$ along $b$. -/
theorem eq_basisHomExt_of_apply_basis (b : Module.Basis X R V) {α : V →ₗ[R] V} {α₀ : X → X}
    (hα : ∀ x : X, α (b x) = b (α₀ x)) : α = basisHomExt b α₀ :=
  b.ext fun x ↦ (hα x).trans (basisHomExt_apply_basis b α₀ x).symm

/-- Canonical $R$-linear extension `(b.tensorProduct b).constr R ... : V ⊗[R] V →ₗ[R] V ⊗[R] V` of
a set map $r : X \times X \to X \times X$ along the tensor-square basis $b \otimes_R b$. -/
def basisSolExt (b : Module.Basis X R V) (r : X × X → X × X) : V ⊗[R] V →ₗ[R] V ⊗[R] V :=
  (b.tensorProduct b).constr R (fun p ↦ b (r p).1 ⊗ₜ[R] b (r p).2)

lemma basisSolExt_def (b : Module.Basis X R V) (r : X × X → X × X) :
    basisSolExt b r = (b.tensorProduct b).constr R (fun p ↦ b (r p).1 ⊗ₜ[R] b (r p).2) := by rfl

@[simp, grind =] lemma basisSolExt_tmul_basis (b : Module.Basis X R V)
    (r : X × X → X × X) (x y : X) :
    basisSolExt b r (b x ⊗ₜ[R] b y) = b (r (x, y)).1 ⊗ₜ[R] b (r (x, y)).2 := by
  simpa only [basisSolExt_def, Module.Basis.tensorProduct_apply] using
    (b.tensorProduct b).constr_basis R (fun p ↦ b (r p).1 ⊗ₜ[R] b (r p).2) (x, y)

/-- Uniqueness of the linear extension of $r : X \times X \to X \times X$ along $b \otimes_R b$. -/
theorem eq_basisSolExt_of_tmul_basis (b : Module.Basis X R V)
    {Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V} {r : X × X → X × X}
    (hΦ : ∀ x y : X, Φ (b x ⊗ₜ[R] b y) = b (r (x, y)).1 ⊗ₜ[R] b (r (x, y)).2) :
    Φ = basisSolExt b r :=
  (b.tensorProduct b).ext fun ⟨x, y⟩ ↦ by
    simpa only [Module.Basis.tensorProduct_apply, basisSolExt_tmul_basis] using hΦ x y

private def tripleBasis (b : Module.Basis X R V) (t : X × X × X) : (V ⊗[R] V) ⊗[R] V :=
  (b t.1 ⊗ₜ[R] b t.2.1) ⊗ₜ[R] b t.2.2

private lemma homTensor12_tripleBasis (b : Module.Basis X R V)
    {Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V} {α : V →ₗ[R] V} {r : X × X → X × X} {α₀ : X → X}
    (hα : ∀ x : X, α (b x) = b (α₀ x))
    (hΦ : ∀ x y : X, Φ (b x ⊗ₜ[R] b y) = b (r (x, y)).1 ⊗ₜ[R] b (r (x, y)).2)
    (t : X × X × X) :
    homTensor12 Φ α (tripleBasis b t) = tripleBasis b (homMap12 r α₀ t) := by
  rcases t with ⟨x, y, z⟩
  simp only [tripleBasis, homTensor12_tmul, hΦ, hα, homMap12_apply]

private lemma homTensor23_tripleBasis (b : Module.Basis X R V)
    {Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V} {α : V →ₗ[R] V} {r : X × X → X × X} {α₀ : X → X}
    (hα : ∀ x : X, α (b x) = b (α₀ x))
    (hΦ : ∀ x y : X, Φ (b x ⊗ₜ[R] b y) = b (r (x, y)).1 ⊗ₜ[R] b (r (x, y)).2)
    (t : X × X × X) :
    homTensor23 α Φ (tripleBasis b t) = tripleBasis b (homMap23 α₀ r t) := by
  rcases t with ⟨x, y, z⟩
  simp only [tripleBasis, homTensor23_tmul, hΦ, hα, TensorProduct.assoc_symm_tmul, homMap23_apply]

/-- Linear extension of set-theoretic HYBE solutions along a module basis: if $(X, r, \alpha_0)$ is
a set-theoretic HYBE solution and $\Phi : V \otimes_R V \to_R V \otimes_R V$ and
$\alpha : V \to_R V$ extend $r$ and $\alpha_0$ along a basis $b : \text{`Module.Basis X R V`}$, then
$(\Phi, \alpha)$ is a linear HYBE solution. -/
theorem isHYBESolution_of_basis_ext (b : Module.Basis X R V)
    {Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V} {α : V →ₗ[R] V} {r : X × X → X × X} {α₀ : X → X}
    (hr : Papers.arxiv_2212_00274.IsHYBESolution r α₀) (hα : ∀ x : X, α (b x) = b (α₀ x))
    (hΦ : ∀ x y : X, Φ (b x ⊗ₜ[R] b y) = b (r (x, y)).1 ⊗ₜ[R] b (r (x, y)).2) :
    IsHYBESolution Φ α := by
  rcases (isHYBESolution_iff_forall r α₀).mp hr with ⟨hr1, hr2⟩
  refine ⟨(b.tensorProduct b).ext fun ⟨x, y⟩ ↦ ?_,
    ((b.tensorProduct b).tensorProduct b).ext fun ⟨⟨x, y⟩, z⟩ ↦ ?_⟩
  · simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
      hα, hΦ, hr1 x y]
  · simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply]
    change homTensor23 α Φ (homTensor12 Φ α (homTensor23 α Φ (tripleBasis b (x, y, z)))) =
      homTensor12 Φ α (homTensor23 α Φ (homTensor12 Φ α (tripleBasis b (x, y, z))))
    simp only [homTensor12_tripleBasis b hα hΦ, homTensor23_tripleBasis b hα hΦ, hr2 x y z]

/-- If $(X, r, \alpha_0)$ is a set-theoretic HYBE solution, then the canonical linear extensions
`basisSolExt b r` and `basisHomExt b α₀` form a linear HYBE solution on $V \otimes_R V$. -/
theorem isHYBESolution_basisSolExt (b : Module.Basis X R V)
    {r : X × X → X × X} {α₀ : X → X} (hr : Papers.arxiv_2212_00274.IsHYBESolution r α₀) :
    IsHYBESolution (basisSolExt b r) (basisHomExt b α₀) :=
  isHYBESolution_of_basis_ext b hr (basisHomExt_apply_basis b α₀) (basisSolExt_tmul_basis b r)

/-- Restriction of a linear endomorphism $\alpha : V \to_R V$ preserving the range of a basis
$b : \text{`Module.Basis X R V`}$ to a map $X \to X$ on the basis index type. -/
def basisHomRestrict (b : Module.Basis X R V) (α : V →ₗ[R] V)
    (hα : Set.MapsTo α (Set.range b) (Set.range b)) (x : X) : X :=
  (hα (Set.mem_range_self x)).choose

/-- For every $x \in X$, `basisHomRestrict b α hα` represents the action of $\alpha$ on $b(x)$. -/
theorem basisHomRestrict_spec (b : Module.Basis X R V) (α : V →ₗ[R] V)
    (hα : Set.MapsTo α (Set.range b) (Set.range b)) (x : X) :
    α (b x) = b (basisHomRestrict b α hα x) :=
  (hα (Set.mem_range_self x)).choose_spec.symm

/-- Restriction of $\Phi : V \otimes_R V \to_R V \otimes_R V$ preserving the pure-basis tensors
$\{b(x) \otimes_R b(y) \mid (x, y) \in X \times X\}$ to a map $X \times X \to X \times X$. -/
def basisSolRestrict (b : Module.Basis X R V) (Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V)
    (hΦ : Set.MapsTo Φ (Set.range fun p : X × X ↦ b p.1 ⊗ₜ[R] b p.2)
      (Set.range fun p : X × X ↦ b p.1 ⊗ₜ[R] b p.2))
    (p : X × X) : X × X :=
  (hΦ (Set.mem_range_self p)).choose

/-- For every $x, y \in X$, `basisSolRestrict b Φ hΦ` represents the action of $\Phi$ on
$b(x) \otimes_R b(y)$. -/
theorem basisSolRestrict_spec (b : Module.Basis X R V) (Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V)
    (hΦ : Set.MapsTo Φ (Set.range fun p : X × X ↦ b p.1 ⊗ₜ[R] b p.2)
      (Set.range fun p : X × X ↦ b p.1 ⊗ₜ[R] b p.2)) (x y : X) :
    Φ (b x ⊗ₜ[R] b y) =
      b (basisSolRestrict b Φ hΦ (x, y)).1 ⊗ₜ[R] b (basisSolRestrict b Φ hΦ (x, y)).2 :=
  (hΦ (Set.mem_range_self (x, y))).choose_spec.symm

end BasisExtension

noncomputable section BasisRestriction
variable {R V X : Type*} [CommSemiring R] [Nontrivial R] [AddCommMonoid V] [Module R V]

private lemma tripleBasis_injective (b : Module.Basis X R V) :
    Function.Injective (tripleBasis b) := by
  intro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
  have hb : ((b.tensorProduct b).tensorProduct b) ((x₁, y₁), z₁) =
      ((b.tensorProduct b).tensorProduct b) ((x₂, y₂), z₂) := by
    simpa only [Module.Basis.tensorProduct_apply, tripleBasis] using h
  rcases Prod.mk.inj (((b.tensorProduct b).tensorProduct b).injective hb) with ⟨hxy, hz⟩
  rcases Prod.mk.inj hxy with ⟨hx, hy⟩
  exact Prod.ext hx (Prod.ext hy hz)

/-- Over a nontrivial commutative semiring $R$, linear maps $\Phi$ and $\alpha$ extending
$r : X \times X \to X \times X$ and $\alpha_0 : X \to X$ on a basis
$b : \text{`Module.Basis X R V`}$ satisfy `LinearHYBE.IsHYBESolution Φ α` if and only if
$(X, r, \alpha_0)$ satisfies `Papers.«arxiv-2212.00274».IsHYBESolution r α₀`. -/
theorem isHYBESolution_iff_of_basis_ext (b : Module.Basis X R V)
    {Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V} {α : V →ₗ[R] V} {r : X × X → X × X} {α₀ : X → X}
    (hα : ∀ x : X, α (b x) = b (α₀ x))
    (hΦ : ∀ x y : X, Φ (b x ⊗ₜ[R] b y) = b (r (x, y)).1 ⊗ₜ[R] b (r (x, y)).2) :
    IsHYBESolution Φ α ↔ Papers.arxiv_2212_00274.IsHYBESolution r α₀ := by
  refine ⟨fun hlin ↦ ?_, fun hset ↦ isHYBESolution_of_basis_ext b hset hα hΦ⟩
  rcases (isHYBESolution_iff_tmul Φ α).mp hlin with ⟨h1, h2⟩
  rw [isHYBESolution_iff_forall]
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · have hxy := h1 (b x) (b y)
    simp only [hα, hΦ, TensorProduct.map_tmul] at hxy
    exact (b.tensorProduct b).injective <| by
      simpa only [Module.Basis.tensorProduct_apply'] using hxy
  · have hxyz :
        homTensor23 α Φ (homTensor12 Φ α (homTensor23 α Φ (tripleBasis b (x, y, z)))) =
          homTensor12 Φ α (homTensor23 α Φ (homTensor12 Φ α (tripleBasis b (x, y, z)))) :=
      h2 (b x) (b y) (b z)
    simp only [homTensor12_tripleBasis b hα hΦ, homTensor23_tripleBasis b hα hΦ] at hxyz
    exact tripleBasis_injective b hxyz

/-- Over a nontrivial commutative semiring $R$, the canonical basis extensions `basisSolExt b r` and
`basisHomExt b α₀` form a linear HYBE solution if and only if $(X, r, \alpha_0)$ is a set-theoretic
HYBE solution.
Tagged `@[simp high]` so it simplifies before `isHYBESolution_iff` expands the conjunction. -/
@[simp high] theorem isHYBESolution_basisSolExt_iff (b : Module.Basis X R V)
    (r : X × X → X × X) (α₀ : X → X) :
    IsHYBESolution (basisSolExt b r) (basisHomExt b α₀) ↔
      Papers.arxiv_2212_00274.IsHYBESolution r α₀ :=
  isHYBESolution_iff_of_basis_ext b (basisHomExt_apply_basis b α₀) (basisSolExt_tmul_basis b r)

/-- Over a nontrivial commutative semiring $R$, `basisHomRestrict b α hα` is the unique map
$\alpha_0 : X \to X$ satisfying $\alpha(b(x)) = b(\alpha_0(x))$ for all $x \in X$. -/
theorem basisHomRestrict_unique (b : Module.Basis X R V) (α : V →ₗ[R] V)
    (hα : Set.MapsTo α (Set.range b) (Set.range b)) {α₀ : X → X}
    (h : ∀ x : X, α (b x) = b (α₀ x)) : α₀ = basisHomRestrict b α hα :=
  funext fun x ↦ b.injective ((h x).symm.trans (basisHomRestrict_spec b α hα x))

/-- Over a nontrivial commutative semiring $R$, `basisSolRestrict b Φ hΦ` is the unique map
$r : X \times X \to X \times X$ satisfying
$\Phi(b(x) \otimes_R b(y)) = b((r(x, y))_1) \otimes_R b((r(x, y))_2)$ for all $x, y \in X$. -/
theorem basisSolRestrict_unique (b : Module.Basis X R V) (Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V)
    (hΦ : Set.MapsTo Φ (Set.range fun p : X × X ↦ b p.1 ⊗ₜ[R] b p.2)
      (Set.range fun p : X × X ↦ b p.1 ⊗ₜ[R] b p.2))
    {r : X × X → X × X}
    (h : ∀ x y : X, Φ (b x ⊗ₜ[R] b y) = b (r (x, y)).1 ⊗ₜ[R] b (r (x, y)).2) :
    r = basisSolRestrict b Φ hΦ :=
  funext fun ⟨x, y⟩ ↦ (b.tensorProduct b).injective <| by
    simpa only [Module.Basis.tensorProduct_apply'] using
      (h x y).symm.trans (basisSolRestrict_spec b Φ hΦ x y)

/-- If $(\Phi, \alpha)$ is a linear HYBE solution over a nontrivial commutative semiring $R$ such
that $\alpha$ maps the basis $b$ into itself and $\Phi$ maps $\{b(x) \otimes_R b(y)\}$ into itself,
then the induced restrictions `basisSolRestrict b Φ hΦ` and `basisHomRestrict b α hα` form a
set-theoretic HYBE solution on $X$. -/
theorem isHYBESolution_basisSolRestrict (b : Module.Basis X R V)
    {Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V} {α : V →ₗ[R] V} (hlin : IsHYBESolution Φ α)
    (hα : Set.MapsTo α (Set.range b) (Set.range b))
    (hΦ : Set.MapsTo Φ (Set.range fun p : X × X ↦ b p.1 ⊗ₜ[R] b p.2)
      (Set.range fun p : X × X ↦ b p.1 ⊗ₜ[R] b p.2)) :
    Papers.arxiv_2212_00274.IsHYBESolution
      (basisSolRestrict b Φ hΦ) (basisHomRestrict b α hα) :=
  (isHYBESolution_iff_of_basis_ext b (basisHomRestrict_spec b α hα)
    (basisSolRestrict_spec b Φ hΦ)).mp hlin

/-- Existence and uniqueness of the restricted set-theoretic HYBE solution on a module basis $b$
over a nontrivial commutative semiring $R$ when $\Phi$ preserves $\{b(x) \otimes_R b(y)\}$ and
$\alpha$ preserves $\{b(x)\}$. -/
theorem existsUnique_isHYBESolution_of_mapsTo_basis (b : Module.Basis X R V)
    {Φ : V ⊗[R] V →ₗ[R] V ⊗[R] V} {α : V →ₗ[R] V} (hlin : IsHYBESolution Φ α)
    (hα : Set.MapsTo α (Set.range b) (Set.range b))
    (hΦ : Set.MapsTo Φ (Set.range fun p : X × X ↦ b p.1 ⊗ₜ[R] b p.2)
      (Set.range fun p : X × X ↦ b p.1 ⊗ₜ[R] b p.2)) :
    ∃! q : (X × X → X × X) × (X → X),
      (∀ x y : X, Φ (b x ⊗ₜ[R] b y) = b (q.1 (x, y)).1 ⊗ₜ[R] b (q.1 (x, y)).2) ∧
      (∀ x : X, α (b x) = b (q.2 x)) ∧
      Papers.arxiv_2212_00274.IsHYBESolution q.1 q.2 := by
  refine ⟨(basisSolRestrict b Φ hΦ, basisHomRestrict b α hα),
    ⟨basisSolRestrict_spec b Φ hΦ, basisHomRestrict_spec b α hα,
      isHYBESolution_basisSolRestrict b hlin hα hΦ⟩, ?_⟩
  rintro ⟨r, α₀⟩ ⟨hr, hα₀, _⟩
  exact Prod.ext (basisSolRestrict_unique b Φ hΦ hr) (basisHomRestrict_unique b α hα hα₀)

end BasisRestriction

noncomputable section VectorSpaceBasis
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Vector-space equivalence between linear HYBE solutions and set-theoretic HYBE solutions for
linear maps extending $r : X \times X \to X \times X$ and $\alpha_0 : X \to X$ on a $K$-basis
$b : \text{`Module.Basis X K V`}$. -/
theorem isHYBESolution_iff_of_basis_ext_field (b : Module.Basis X K V)
    {Φ : V ⊗[K] V →ₗ[K] V ⊗[K] V} {α : V →ₗ[K] V} {r : X × X → X × X} {α₀ : X → X}
    (hα : ∀ x : X, α (b x) = b (α₀ x))
    (hΦ : ∀ x y : X, Φ (b x ⊗ₜ[K] b y) = b (r (x, y)).1 ⊗ₜ[K] b (r (x, y)).2) :
    IsHYBESolution Φ α ↔ Papers.arxiv_2212_00274.IsHYBESolution r α₀ :=
  isHYBESolution_iff_of_basis_ext b hα hΦ

/-- Vector-space basis restriction for linear HYBE solutions: if $(V, \Phi, \alpha)$ is a linear
HYBE solution over a field $K$ preserving a basis $b$ and its pure tensor square $b \otimes_K b$,
there exist unique maps $r : X \times X \to X \times X$ and $\alpha_0 : X \to X$ restricting
$\Phi$ and $\alpha$ to $b$, and $(X, r, \alpha_0)$ is a set-theoretic HYBE solution. -/
theorem existsUnique_isHYBESolution_of_mapsTo_basis_field (b : Module.Basis X K V)
    {Φ : V ⊗[K] V →ₗ[K] V ⊗[K] V} {α : V →ₗ[K] V} (hlin : IsHYBESolution Φ α)
    (hα : Set.MapsTo α (Set.range b) (Set.range b))
    (hΦ : Set.MapsTo Φ (Set.range fun p : X × X ↦ b p.1 ⊗ₜ[K] b p.2)
      (Set.range fun p : X × X ↦ b p.1 ⊗ₜ[K] b p.2)) :
    ∃! q : (X × X → X × X) × (X → X),
      (∀ x y : X, Φ (b x ⊗ₜ[K] b y) = b (q.1 (x, y)).1 ⊗ₜ[K] b (q.1 (x, y)).2) ∧
      (∀ x : X, α (b x) = b (q.2 x)) ∧
      Papers.arxiv_2212_00274.IsHYBESolution q.1 q.2 :=
  existsUnique_isHYBESolution_of_mapsTo_basis b hlin hα hΦ

end VectorSpaceBasis
end LinearHYBE

/-! ### Section 3: Nontrivial Positive and Negative Separation Witnesses -/

section SetWitnesses

private def fin4PermHYBE (p : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  (Equiv.swap (1 : Fin 4) 2 p.2, Equiv.swap (2 : Fin 4) 3 p.1)

private def fin4ZeroHom : Fin 4 → Fin 4 := fun _ ↦ 0

private lemma isHYBESolution_fin4PermHYBE : IsHYBESolution fin4PermHYBE fin4ZeroHom := by
  rw [isHYBESolution_iff_forall]; exact ⟨by decide, by decide⟩

private lemma not_isYBESolution_fin4PermHYBE : ¬ IsYBESolution fin4PermHYBE := by
  rw [isYBESolution_iff_forall]; decide

/-- Positive witness for `IsHomQuadratic` on a nontrivial carrier with $\alpha \neq
\mathrm{id}$. -/
theorem exists_nontrivial_isHomQuadratic :
    ∃ (Y : Type) (r : Y × Y → Y × Y) (α : Y → Y),
      Nontrivial Y ∧ α ≠ id ∧ IsHomQuadratic r α := by
  refine ⟨Bool, Prod.swap, Bool.not, inferInstance, fun h ↦ ?_,
    (isHomQuadratic_iff_forall Prod.swap Bool.not).mpr fun _ _ ↦ rfl⟩
  exact Bool.noConfusion (congr_fun h false)

/-- On any nontrivial type $Y$, there exists a pair $(r, \alpha)$ failing `IsHomQuadratic`. -/
theorem exists_not_isHomQuadratic {Y : Type*} [Nontrivial Y] :
    ∃ (r : Y × Y → Y × Y) (α : Y → Y), ¬ IsHomQuadratic r α := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Y
  exact ⟨fun _ ↦ (a, a), fun _ ↦ b, fun h ↦
    hab (congr_arg Prod.fst ((isHomQuadratic_iff_forall _ _).mp h a a))⟩

/-- Negative witness for `IsHomQuadratic` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isHomQuadratic :
    ∃ (Y : Type) (r : Y × Y → Y × Y) (α : Y → Y), Nontrivial Y ∧ ¬ IsHomQuadratic r α := by
  obtain ⟨r, α, h⟩ := @exists_not_isHomQuadratic ℕ inferInstance
  exact ⟨ℕ, r, α, inferInstance, h⟩

/-- Separation witness on `Fin 4` exhibiting a nontrivial Hom-quadratic triple $(Y, r, \alpha)$
with $\alpha \neq \mathrm{id}$ that is a set-theoretic HYBE solution while $r$ is not a
set-theoretic YBE solution. -/
theorem exists_nontrivial_isHYBESolution_and_not_isYBESolution :
    ∃ (Y : Type) (r : Y × Y → Y × Y) (α : Y → Y),
      Nontrivial Y ∧ α ≠ id ∧ IsHYBESolution r α ∧ ¬ IsYBESolution r := by
  refine ⟨Fin 4, fin4PermHYBE, fin4ZeroHom, inferInstance, fun h ↦ ?_,
    isHYBESolution_fin4PermHYBE, not_isYBESolution_fin4PermHYBE⟩
  exact Fin.ne_of_val_ne (by decide) (congr_fun h 1)

/-- Positive witness for `IsHYBESolution` on a nontrivial carrier. -/
theorem exists_nontrivial_isHYBESolution :
    ∃ (Y : Type) (r : Y × Y → Y × Y) (α : Y → Y), Nontrivial Y ∧ IsHYBESolution r α := by
  obtain ⟨Y, r, α, hY, _, hHYBE, _⟩ := exists_nontrivial_isHYBESolution_and_not_isYBESolution
  exact ⟨Y, r, α, hY, hHYBE⟩

/-- On any nontrivial type $Y$, there exists a pair $(r, \alpha)$ failing `IsHYBESolution`. -/
theorem exists_not_isHYBESolution {Y : Type*} [Nontrivial Y] :
    ∃ (r : Y × Y → Y × Y) (α : Y → Y), ¬ IsHYBESolution r α := by
  obtain ⟨r, α, h⟩ := exists_not_isHomQuadratic (Y := Y)
  exact ⟨r, α, fun hHYBE ↦ h hHYBE.1⟩

/-- Negative witness for `IsHYBESolution` on a nontrivial carrier: on `Bool`, the identity solution
$r = \mathrm{id}$ and $\alpha = \mathrm{not}$ satisfy `IsYBESolution r` and `IsHomQuadratic r α`
yet fail `IsHYBESolution r α`. -/
theorem exists_nontrivial_not_isHYBESolution :
    ∃ (Y : Type) (r : Y × Y → Y × Y) (α : Y → Y),
      Nontrivial Y ∧ IsYBESolution r ∧ IsHomQuadratic r α ∧ ¬ IsHYBESolution r α := by
  refine ⟨Bool, id, Bool.not, inferInstance, (isYBESolution_iff_forall id).mpr fun _ _ _ ↦ rfl,
    (isHomQuadratic_iff_forall id Bool.not).mpr fun _ _ ↦ rfl, ?_⟩
  rw [isHYBESolution_id_left_iff]
  exact fun h ↦ Bool.noConfusion (congr_fun h false)

end SetWitnesses

namespace LinearHYBE

/-- Positive witness for `LinearHYBE.IsHYBESolution` on the nontrivial $\mathbb{Q}$-vector space
$\mathrm{Fin}\, 2 \to \mathbb{Q}$ with $\alpha \neq \mathrm{id}$. -/
theorem exists_nontrivial_isHYBESolution :
    ∃ (Φ : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))
      (α : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)),
      Nontrivial (Fin 2 → ℚ) ∧ α ≠ LinearMap.id ∧ IsHYBESolution Φ α := by
  let b := Pi.basisFun ℚ (Fin 2)
  let α₀ : Fin 2 → Fin 2 := fun _ ↦ 0
  refine ⟨basisSolExt b Prod.swap, basisHomExt b α₀, inferInstance, fun h ↦ ?_,
    isHYBESolution_basisSolExt b (isHYBESolution_swap α₀)⟩
  have h1 : basisHomExt b α₀ (b 1) = LinearMap.id (b 1) := LinearMap.congr_fun h (b 1)
  rw [basisHomExt_apply_basis, LinearMap.id_apply] at h1
  exact Fin.ne_of_val_ne (by decide) (b.injective h1)

/-- Negative witness for `LinearHYBE.IsHYBESolution` on the nontrivial $\mathbb{Q}$-vector space
$\mathrm{Fin}\, 2 \to \mathbb{Q}$. -/
theorem exists_nontrivial_not_isHYBESolution :
    ∃ (Φ : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))
      (α : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)),
      Nontrivial (Fin 2 → ℚ) ∧ ¬ IsHYBESolution Φ α := by
  let b := Pi.basisFun ℚ (Fin 2)
  let α₀ : Fin 2 → Fin 2 := Equiv.swap 0 1
  refine ⟨basisSolExt b (_root_.id : Fin 2 × Fin 2 → Fin 2 × Fin 2), basisHomExt b α₀,
    inferInstance, ?_⟩
  rw [isHYBESolution_basisSolExt_iff, isHYBESolution_id_left_iff]
  intro h
  have h0 : Equiv.swap (0 : Fin 2) 1 (Equiv.swap 0 1 0) = Equiv.swap 0 1 0 := congr_fun h 0
  revert h0
  decide

end LinearHYBE

end Papers.arxiv_2212_00274
