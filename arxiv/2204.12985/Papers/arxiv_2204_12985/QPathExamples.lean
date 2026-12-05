module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni de Felice, Bob Coecke, "Quantum
   Linear Optics via String Diagrams", arXiv:2204.12985, https://arxiv.org/abs/2204.12985, DOI:
   https://doi.org/10.4204/EPTCS.394.6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12985.QPathSemantics

/-!
# Diagrammatic Algebra and Examples in $\mathbf{QPath}$

This module develops reusable diagrammatic rewrite lemmas inside $\mathbf{QPath}$ and formalizes
the two flagship diagrammatic derivations from Section 4 of de Felice–Coecke (`arXiv:2204.12985`,
`main.tex:551-564`):

- **Example 4.1 (`main.tex:551-557`)**: Creation (`creationOp`) and annihilation (`annihilationOp`)
  operators in $\mathbf{QPath}$, their exact bosonic Fock actions
  $a^\dagger \ket{n} = \sqrt{n+1}\ket{n+1}$ and $a\ket{n+1} = \sqrt{n+1}\ket{n}$, and the
  diagrammatic derivation of the canonical commutation relation
  $a^\dagger \mathbin{;} a - a \mathbin{;} a^\dagger = \mathrm{id}$
  (`qpath_creation_annihilation_comm`).
- **Example 4.2 (`main.tex:559-564`)**: Direct diagrammatic evaluation of any 2-mode bipartite
  circuit between $\ket{1,1}$ and $\bra{1,1}$ (`qpath_two_mode_matrix_eval`), yielding the
  Hong–Ou–Mandel cancellation (`qpath_hom_zero`) for `pathBS` directly in $\mathbf{QPath}$.

## References

- Giovanni de Felice, Bob Coecke, *Quantum Linear Optics via String Diagrams*, QPL 2022,
  arXiv:2204.12985, DOI:10.4204/EPTCS.394.6.
-/

open CategoryTheory MonoidalCategory

namespace Papers.arxiv_2204_12985

public section

/-! ### 1. Bilinear Helpers and `PathAxiom` Rewrites in `QPath` -/

/-- Lift any `PathAxiom` equality directly into `QPath`. -/
theorem qpath_of_pathAxiom {X Y : PathRaw} {f g : X ⟶ Y} (h : PathAxiom f g) :
    toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map f)) =
      toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map g)) := by
  rw [TauCeti.MorphismIdeal.quotientFunctor_map_eq_iff]
  exact QPathIdealClosure.of (QPathRel.ofNorm (QPathNormRel.pathAx h))

/-- Scalar multiplication pulls out of the left tensor factor in `QPath`. -/
theorem qpath_smul_tensor {X₁ Y₁ X₂ Y₂ : QPath} (c : ℂ) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (c • f) ⊗ₘ g = c • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

/-- Scalar multiplication pulls out of the right tensor factor in `QPath`. -/
theorem qpath_tensor_smul {X₁ Y₁ X₂ Y₂ : QPath} (f : X₁ ⟶ Y₁) (c : ℂ) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ (c • g) = c • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- Left distributivity of `⊗ₘ` over `+` in `QPath`. -/
theorem qpath_add_tensor {X₁ Y₁ X₂ Y₂ : QPath} (f₁ f₂ : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f₁ + f₂) ⊗ₘ g = (f₁ ⊗ₘ g) + (f₂ ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, tensorHom_def, MonoidalPreadditive.add_whiskerRight,
    Preadditive.add_comp]

/-- Right distributivity of `⊗ₘ` over `+` in `QPath`. -/
theorem qpath_tensor_add {X₁ Y₁ X₂ Y₂ : QPath} (f : X₁ ⟶ Y₁) (g₁ g₂ : X₂ ⟶ Y₂) :
    f ⊗ₘ (g₁ + g₂) = (f ⊗ₘ g₁) + (f ⊗ₘ g₂) := by
  rw [tensorHom_def, tensorHom_def, tensorHom_def, MonoidalPreadditive.whiskerLeft_add,
    Preadditive.comp_add]

/-- Zero absorbing law on the left of `⊗ₘ` in `QPath`. -/
theorem qpath_zero_tensor {X₁ Y₁ X₂ Y₂ : QPath} (g : X₂ ⟶ Y₂) :
    (0 : X₁ ⟶ Y₁) ⊗ₘ g = 0 := by
  rw [tensorHom_def, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]

/-- Zero absorbing law on the right of `⊗ₘ` in `QPath`. -/
theorem qpath_tensor_zero {X₁ Y₁ X₂ Y₂ : QPath} (f : X₁ ⟶ Y₁) :
    f ⊗ₘ (0 : X₂ ⟶ Y₂) = 0 := by
  rw [tensorHom_def, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]

/-- Middle-two-wire swap morphism `(a ⊗ a) ⊗ (a ⊗ a) ⟶ (a ⊗ a) ⊗ (a ⊗ a)` in `QPath`. -/
@[expose] noncomputable def qMiddleSwap :
    (qpathMode ⊗ qpathMode) ⊗ (qpathMode ⊗ qpathMode) ⟶
      (qpathMode ⊗ qpathMode) ⊗ (qpathMode ⊗ qpathMode) :=
  (α_ qpathMode qpathMode (qpathMode ⊗ qpathMode)).hom ≫
    (qpathMode ◁ (α_ qpathMode qpathMode qpathMode).inv) ≫
    (qpathMode ◁ (qSigma ▷ qpathMode)) ≫
    (qpathMode ◁ (α_ qpathMode qpathMode qpathMode).hom) ≫
    (α_ qpathMode qpathMode (qpathMode ⊗ qpathMode)).inv

/-- Explicit factorization of `qMiddleSwap` in terms of `qSigma` and associators. -/
theorem qMiddleSwap_eq :
    qMiddleSwap =
      (α_ qpathMode qpathMode (qpathMode ⊗ qpathMode)).hom ≫
        (qpathMode ◁ (α_ qpathMode qpathMode qpathMode).inv) ≫
        (qpathMode ◁ (qSigma ▷ qpathMode)) ≫
        (qpathMode ◁ (α_ qpathMode qpathMode qpathMode).hom) ≫
        (α_ qpathMode qpathMode (qpathMode ⊗ qpathMode)).inv := rfl

private lemma qpathRawLin_tensorHom {X₁ Y₁ X₂ Y₂ : QPathRaw} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    toQPath.map (qpathRawToLin.map (f ⊗ₘ g)) =
      toQPath.map (qpathRawToLin.map f) ⊗ₘ toQPath.map (qpathRawToLin.map g) := by
  have h1 : toQPath.map (qpathRawToLin.map (f ⊗ₘ g)) =
      toQPath.map (qpathRawToLin.map f ⊗ₘ qpathRawToLin.map g) :=
    congrArg _ (qpathRawToLin_map_tensorHom f g)
  exact h1.trans (toQPath_map_tensorHom (qpathRawToLin.map f) (qpathRawToLin.map g))

private lemma qpathRawLin_whiskerLeft (X : QPathRaw) {Y₁ Y₂ : QPathRaw} (f : Y₁ ⟶ Y₂) :
    toQPath.map (qpathRawToLin.map (X ◁ f)) =
      toQPath.obj (qpathRawToLin.obj X) ◁ toQPath.map (qpathRawToLin.map f) := by
  rw [← id_tensorHom, qpathRawLin_tensorHom, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, id_tensorHom]

private lemma qpathRawLin_whiskerRight {X₁ X₂ : QPathRaw} (f : X₁ ⟶ X₂) (Y : QPathRaw) :
    toQPath.map (qpathRawToLin.map (f ▷ Y)) =
      toQPath.map (qpathRawToLin.map f) ▷ toQPath.obj (qpathRawToLin.obj Y) := by
  rw [← tensorHom_id, qpathRawLin_tensorHom, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, tensorHom_id]

private lemma pathToQPathRaw_map_tensorHom {X₁ Y₁ X₂ Y₂ : PathRaw} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map (f ⊗ₘ g))) =
      toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map f)) ⊗ₘ
        toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map g)) := by
  have h : pathRawToQPathRaw.map (f ⊗ₘ g) =
      pathRawToQPathRaw.map f ⊗ₘ pathRawToQPathRaw.map g :=
    TauCeti.TensorSignature.FreeMonoidal.lift_map_tensorHom (S := pathSig) (D := QPathRaw)
      (fun _ ↦ qpathRawMode) pathRawToQPathRawCoupon f g
  exact (congrArg (fun k ↦ toQPath.map (qpathRawToLin.map k)) h).trans (qpathRawLin_tensorHom _ _)

private lemma pathToQPathRaw_map_whiskerLeft (X : PathRaw) {Y₁ Y₂ : PathRaw} (f : Y₁ ⟶ Y₂) :
    toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map (X ◁ f))) =
      toQPath.obj (qpathRawToLin.obj (pathRawToQPathRaw.obj X)) ◁
        toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map f)) := by
  have h : pathRawToQPathRaw.map (X ◁ f) = pathRawToQPathRaw.obj X ◁ pathRawToQPathRaw.map f :=
    TauCeti.TensorSignature.FreeMonoidal.lift_map_whiskerLeft (S := pathSig) (D := QPathRaw)
      (fun _ ↦ qpathRawMode) pathRawToQPathRawCoupon X f
  exact (congrArg (fun k ↦ toQPath.map (qpathRawToLin.map k)) h).trans (qpathRawLin_whiskerLeft _ _)

private lemma pathToQPathRaw_map_whiskerRight {X₁ X₂ : PathRaw} (f : X₁ ⟶ X₂) (Y : PathRaw) :
    toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map (f ▷ Y))) =
      toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map f)) ▷
        toQPath.obj (qpathRawToLin.obj (pathRawToQPathRaw.obj Y)) := by
  have h : pathRawToQPathRaw.map (f ▷ Y) = pathRawToQPathRaw.map f ▷ pathRawToQPathRaw.obj Y :=
    TauCeti.TensorSignature.FreeMonoidal.lift_map_whiskerRight (S := pathSig) (D := QPathRaw)
      (fun _ ↦ qpathRawMode) pathRawToQPathRawCoupon f Y
  exact (congrArg (fun k ↦ toQPath.map (qpathRawToLin.map k)) h).trans
    (qpathRawLin_whiskerRight _ _)

private lemma pathToQPathRaw_map_associator_hom (X Y Z : PathRaw) :
    toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map (α_ X Y Z).hom)) =
      (α_ (toQPath.obj (qpathRawToLin.obj (pathRawToQPathRaw.obj X)))
          (toQPath.obj (qpathRawToLin.obj (pathRawToQPathRaw.obj Y)))
          (toQPath.obj (qpathRawToLin.obj (pathRawToQPathRaw.obj Z)))).hom := by
  have h : pathRawToQPathRaw.map (α_ X Y Z).hom =
      (α_ (pathRawToQPathRaw.obj X) (pathRawToQPathRaw.obj Y) (pathRawToQPathRaw.obj Z)).hom :=
    TauCeti.TensorSignature.FreeMonoidal.lift_map_associator_hom (S := pathSig)
      (D := QPathRaw) (fun _ ↦ qpathRawMode) pathRawToQPathRawCoupon X Y Z
  exact (congrArg (fun k ↦ toQPath.map (qpathRawToLin.map k)) h).trans
    (CategoryTheory.Quotient.associator_hom_obj (r := qpathIdeal.rel) _ _ _).symm

private lemma pathToQPathRaw_map_associator_inv (X Y Z : PathRaw) :
    toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map (α_ X Y Z).inv)) =
      (α_ (toQPath.obj (qpathRawToLin.obj (pathRawToQPathRaw.obj X)))
          (toQPath.obj (qpathRawToLin.obj (pathRawToQPathRaw.obj Y)))
          (toQPath.obj (qpathRawToLin.obj (pathRawToQPathRaw.obj Z)))).inv := by
  have h : pathRawToQPathRaw.map (α_ X Y Z).inv =
      (α_ (pathRawToQPathRaw.obj X) (pathRawToQPathRaw.obj Y) (pathRawToQPathRaw.obj Z)).inv :=
    TauCeti.TensorSignature.FreeMonoidal.lift_map_associator_inv (S := pathSig)
      (D := QPathRaw) (fun _ ↦ qpathRawMode) pathRawToQPathRawCoupon X Y Z
  exact (congrArg (fun k ↦ toQPath.map (qpathRawToLin.map k)) h).trans
    (CategoryTheory.Quotient.associator_inv_obj (r := qpathIdeal.rel) _ _ _).symm

private lemma pathToQPathRaw_map_leftUnitor_hom (X : PathRaw) :
    toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map (λ_ X).hom)) =
      (λ_ (toQPath.obj (qpathRawToLin.obj (pathRawToQPathRaw.obj X)))).hom := by
  have h : pathRawToQPathRaw.map (λ_ X).hom = (λ_ (pathRawToQPathRaw.obj X)).hom :=
    TauCeti.TensorSignature.FreeMonoidal.lift_map_leftUnitor_hom (S := pathSig)
      (D := QPathRaw) (fun _ ↦ qpathRawMode) pathRawToQPathRawCoupon X
  exact (congrArg (fun k ↦ toQPath.map (qpathRawToLin.map k)) h).trans
    (CategoryTheory.Quotient.leftUnitor_hom_obj (r := qpathIdeal.rel) _).symm

private lemma pathToQPathRaw_map_leftUnitor_inv (X : PathRaw) :
    toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map (λ_ X).inv)) =
      (λ_ (toQPath.obj (qpathRawToLin.obj (pathRawToQPathRaw.obj X)))).inv := by
  have h : pathRawToQPathRaw.map (λ_ X).inv = (λ_ (pathRawToQPathRaw.obj X)).inv :=
    TauCeti.TensorSignature.FreeMonoidal.lift_map_leftUnitor_inv (S := pathSig)
      (D := QPathRaw) (fun _ ↦ qpathRawMode) pathRawToQPathRawCoupon X
  exact (congrArg (fun k ↦ toQPath.map (qpathRawToLin.map k)) h).trans
    (CategoryTheory.Quotient.leftUnitor_inv_obj (r := qpathIdeal.rel) _).symm

private lemma pathToQPathRaw_map_rightUnitor_hom (X : PathRaw) :
    toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map (ρ_ X).hom)) =
      (ρ_ (toQPath.obj (qpathRawToLin.obj (pathRawToQPathRaw.obj X)))).hom := by
  have h : pathRawToQPathRaw.map (ρ_ X).hom = (ρ_ (pathRawToQPathRaw.obj X)).hom :=
    TauCeti.TensorSignature.FreeMonoidal.lift_map_rightUnitor_hom (S := pathSig)
      (D := QPathRaw) (fun _ ↦ qpathRawMode) pathRawToQPathRawCoupon X
  exact (congrArg (fun k ↦ toQPath.map (qpathRawToLin.map k)) h).trans
    (CategoryTheory.Quotient.rightUnitor_hom_obj (r := qpathIdeal.rel) _).symm

private lemma pathToQPathRaw_map_rightUnitor_inv (X : PathRaw) :
    toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map (ρ_ X).inv)) =
      (ρ_ (toQPath.obj (qpathRawToLin.obj (pathRawToQPathRaw.obj X)))).inv := by
  have h : pathRawToQPathRaw.map (ρ_ X).inv = (ρ_ (pathRawToQPathRaw.obj X)).inv :=
    TauCeti.TensorSignature.FreeMonoidal.lift_map_rightUnitor_inv (S := pathSig)
      (D := QPathRaw) (fun _ ↦ qpathRawMode) pathRawToQPathRawCoupon X
  exact (congrArg (fun k ↦ toQPath.map (qpathRawToLin.map k)) h).trans
    (CategoryTheory.Quotient.rightUnitor_inv_obj (r := qpathIdeal.rel) _).symm

private lemma pathToQPathRaw_rawMiddleSwap :
    toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawMiddleSwap)) = qMiddleSwap := by
  unfold qMiddleSwap
  change toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map
      ((α_ pathRawMode pathRawMode (pathRawMode ⊗ pathRawMode)).hom ≫
        (pathRawMode ◁ (α_ pathRawMode pathRawMode pathRawMode).inv) ≫
        (pathRawMode ◁ (rawSigma ▷ pathRawMode)) ≫
        (pathRawMode ◁ (α_ pathRawMode pathRawMode pathRawMode).hom) ≫
        (α_ pathRawMode pathRawMode (pathRawMode ⊗ pathRawMode)).inv))) = _
  simp only [Functor.map_comp, pathToQPathRaw_map_associator_hom, pathToQPathRaw_map_associator_inv,
    pathToQPathRaw_map_whiskerLeft, pathToQPathRaw_map_whiskerRight]
  have hs : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawSigma)) = qSigma :=
    pathToQPath_sigma
  rw [hs]
  rfl

/-- Right unit law for $(\mu, \eta)$ in `QPath`:
`(ρ_ a).inv ≫ (𝟙 a ⊗ₘ qEta) ≫ qMu = 𝟙 a`. -/
theorem qpath_right_unit_mu :
    (ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ qEta) ≫ qMu = 𝟙 qpathMode := by
  have h := qpath_of_pathAxiom PathAxiom.mu_unit_right
  simp only [Functor.map_comp, CategoryTheory.Functor.map_id, pathToQPathRaw_map_rightUnitor_inv,
    pathToQPathRaw_map_whiskerLeft] at h
  have h1 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawEta)) = qEta := pathToQPath_eta
  have h2 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawMu)) = qMu := pathToQPath_mu
  rw [h1, h2] at h
  rw [id_tensorHom]
  exact h

/-- Left unit law for $(\mu, \eta)$ in `QPath`:
`(λ_ a).inv ≫ (qEta ⊗ₘ 𝟙 a) ≫ qMu = 𝟙 a`. -/
theorem qpath_left_unit_mu :
    (λ_ qpathMode).inv ≫ (qEta ⊗ₘ 𝟙 qpathMode) ≫ qMu = 𝟙 qpathMode := by
  have h := qpath_of_pathAxiom PathAxiom.mu_unit_left
  simp only [Functor.map_comp, CategoryTheory.Functor.map_id, pathToQPathRaw_map_leftUnitor_inv,
    pathToQPathRaw_map_whiskerRight] at h
  have h1 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawEta)) = qEta := pathToQPath_eta
  have h2 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawMu)) = qMu := pathToQPath_mu
  rw [h1, h2] at h
  rw [tensorHom_id]
  exact h

/-- Right counit law for $(\delta, \epsilon)$ in `QPath`:
`qDelta ≫ (𝟙 a ⊗ₘ qEpsilon) ≫ (ρ_ a).hom = 𝟙 a`. -/
theorem qpath_right_counit_delta :
    qDelta ≫ (𝟙 qpathMode ⊗ₘ qEpsilon) ≫ (ρ_ qpathMode).hom = 𝟙 qpathMode := by
  have h := qpath_of_pathAxiom PathAxiom.delta_counit_right
  simp only [Functor.map_comp, CategoryTheory.Functor.map_id, pathToQPathRaw_map_rightUnitor_hom,
    pathToQPathRaw_map_whiskerLeft] at h
  have h1 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawDelta)) = qDelta :=
    pathToQPath_delta
  have h2 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawEpsilon)) = qEpsilon :=
    pathToQPath_epsilon
  rw [h1, h2] at h
  rw [id_tensorHom]
  exact h

/-- Left counit law for $(\delta, \epsilon)$ in `QPath`:
`qDelta ≫ (qEpsilon ⊗ₘ 𝟙 a) ≫ (λ_ a).hom = 𝟙 a`. -/
theorem qpath_left_counit_delta :
    qDelta ≫ (qEpsilon ⊗ₘ 𝟙 qpathMode) ≫ (λ_ qpathMode).hom = 𝟙 qpathMode := by
  have h := qpath_of_pathAxiom PathAxiom.delta_counit_left
  simp only [Functor.map_comp, CategoryTheory.Functor.map_id, pathToQPathRaw_map_leftUnitor_hom,
    pathToQPathRaw_map_whiskerRight] at h
  have h1 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawDelta)) = qDelta :=
    pathToQPath_delta
  have h2 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawEpsilon)) = qEpsilon :=
    pathToQPath_epsilon
  rw [h1, h2] at h
  rw [tensorHom_id]
  exact h

/-- Vacuum absorption of a scalar in `QPath`: `qEta ≫ qScalar r = qEta`. -/
theorem qpath_eta_scalar (r : ℂ) : qEta ≫ qScalar r = qEta := by
  have h := qpath_of_pathAxiom (PathAxiom.scalar_eta r)
  simp only [Functor.map_comp] at h
  have h1 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawEta)) = qEta := pathToQPath_eta
  have h2 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map (rawScalar r))) = qScalar r :=
    pathToQPath_scalar r
  rw [h1, h2] at h
  exact h

/-- Co-vacuum absorption of a scalar in `QPath`: `qScalar r ≫ qEpsilon = qEpsilon`. -/
theorem qpath_scalar_epsilon (r : ℂ) : qScalar r ≫ qEpsilon = qEpsilon := by
  have h := qpath_of_pathAxiom (PathAxiom.scalar_epsilon r)
  simp only [Functor.map_comp] at h
  have h1 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map (rawScalar r))) = qScalar r :=
    pathToQPath_scalar r
  have h2 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawEpsilon)) = qEpsilon :=
    pathToQPath_epsilon
  rw [h1, h2] at h
  exact h

/-- Vacuum-co-vacuum pairing in `QPath`: `qEta ≫ qEpsilon = 𝟙 (𝟙_ QPath)`. -/
theorem qpath_eta_epsilon : qEta ≫ qEpsilon = 𝟙 (𝟙_ QPath) := by
  have h := qpath_of_pathAxiom PathAxiom.eta_epsilon
  simp only [Functor.map_comp, CategoryTheory.Functor.map_id] at h
  have h1 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawEta)) = qEta := pathToQPath_eta
  have h2 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawEpsilon)) = qEpsilon :=
    pathToQPath_epsilon
  rw [h1, h2] at h
  exact h

/-- Swap involution in `QPath`: `qSigma ≫ qSigma = 𝟙 (qpathMode ⊗ qpathMode)`. -/
theorem qpath_sigma_invol : qSigma ≫ qSigma = 𝟙 (qpathMode ⊗ qpathMode) := by
  have h := qpath_of_pathAxiom PathAxiom.sigma_invol
  simp only [Functor.map_comp, CategoryTheory.Functor.map_id] at h
  have h1 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawSigma)) = qSigma :=
    pathToQPath_sigma
  rw [h1] at h
  exact h

/-- Merging two vacua in `QPath`: `(qEta ⊗ₘ qEta) ≫ qMu = (λ_ (𝟙_ QPath)).hom ≫ qEta`. -/
theorem qpath_eta_eta_mu : (qEta ⊗ₘ qEta) ≫ qMu = (λ_ (𝟙_ QPath)).hom ≫ qEta := by
  calc (qEta ⊗ₘ qEta) ≫ qMu
      = ((𝟙 (𝟙_ QPath) ≫ qEta) ⊗ₘ (qEta ≫ 𝟙 qpathMode)) ≫ qMu := by
          rw [Category.id_comp, Category.comp_id]
    _ = (𝟙 (𝟙_ QPath) ⊗ₘ qEta) ≫ (qEta ⊗ₘ 𝟙 qpathMode) ≫ qMu := by
          rw [← tensorHom_comp_tensorHom_assoc]
    _ = (𝟙 (𝟙_ QPath) ⊗ₘ qEta) ≫ (λ_ qpathMode).hom ≫
          ((λ_ qpathMode).inv ≫ (qEta ⊗ₘ 𝟙 qpathMode) ≫ qMu) := by
          simp only [Iso.hom_inv_id_assoc]
    _ = (𝟙 (𝟙_ QPath) ⊗ₘ qEta) ≫ (λ_ qpathMode).hom := by
          rw [qpath_left_unit_mu, Category.comp_id]
    _ = (λ_ (𝟙_ QPath)).hom ≫ qEta := by
          rw [id_tensorHom, leftUnitor_naturality]

/-- Merging `|1⟩ ⊗ |0⟩` in `QPath`: `(qKet 1 ⊗ₘ qEta) ≫ qMu = (λ_ (𝟙_ QPath)).hom ≫ qKet 1`. -/
theorem qpath_ket_eta_mu : (qKet 1 ⊗ₘ qEta) ≫ qMu = (λ_ (𝟙_ QPath)).hom ≫ qKet 1 := by
  have hu : (ρ_ (𝟙_ QPath)).hom = (λ_ (𝟙_ QPath)).hom := by monoidal_coherence
  calc (qKet 1 ⊗ₘ qEta) ≫ qMu
      = ((qKet 1 ≫ 𝟙 qpathMode) ⊗ₘ (𝟙 (𝟙_ QPath) ≫ qEta)) ≫ qMu := by
          rw [Category.id_comp, Category.comp_id]
    _ = (qKet 1 ⊗ₘ 𝟙 (𝟙_ QPath)) ≫ (𝟙 qpathMode ⊗ₘ qEta) ≫ qMu := by
          rw [← tensorHom_comp_tensorHom_assoc]
    _ = (qKet 1 ⊗ₘ 𝟙 (𝟙_ QPath)) ≫ (ρ_ qpathMode).hom ≫
          ((ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ qEta) ≫ qMu) := by
          simp only [Iso.hom_inv_id_assoc]
    _ = (qKet 1 ⊗ₘ 𝟙 (𝟙_ QPath)) ≫ (ρ_ qpathMode).hom := by
          rw [qpath_right_unit_mu, Category.comp_id]
    _ = (λ_ (𝟙_ QPath)).hom ≫ qKet 1 := by
          rw [tensorHom_id, rightUnitor_naturality, hu]

/-- Merging `|0⟩ ⊗ |1⟩` in `QPath`: `(qEta ⊗ₘ qKet 1) ≫ qMu = (λ_ (𝟙_ QPath)).hom ≫ qKet 1`. -/
theorem qpath_eta_ket_mu : (qEta ⊗ₘ qKet 1) ≫ qMu = (λ_ (𝟙_ QPath)).hom ≫ qKet 1 := by
  calc (qEta ⊗ₘ qKet 1) ≫ qMu
      = ((𝟙 (𝟙_ QPath) ≫ qEta) ⊗ₘ (qKet 1 ≫ 𝟙 qpathMode)) ≫ qMu := by
          rw [Category.id_comp, Category.comp_id]
    _ = (𝟙 (𝟙_ QPath) ⊗ₘ qKet 1) ≫ (qEta ⊗ₘ 𝟙 qpathMode) ≫ qMu := by
          rw [← tensorHom_comp_tensorHom_assoc]
    _ = (𝟙 (𝟙_ QPath) ⊗ₘ qKet 1) ≫ (λ_ qpathMode).hom ≫
          ((λ_ qpathMode).inv ≫ (qEta ⊗ₘ 𝟙 qpathMode) ≫ qMu) := by
          simp only [Iso.hom_inv_id_assoc]
    _ = (𝟙 (𝟙_ QPath) ⊗ₘ qKet 1) ≫ (λ_ qpathMode).hom := by
          rw [qpath_left_unit_mu, Category.comp_id]
    _ = (λ_ (𝟙_ QPath)).hom ≫ qKet 1 := by
          rw [id_tensorHom, leftUnitor_naturality]

/-- Copying a vacuum in `QPath`: `qEta ≫ qDelta = (λ_ (𝟙_ QPath)).inv ≫ (qEta ⊗ₘ qEta)`. -/
theorem qpath_eta_delta : qEta ≫ qDelta = (λ_ (𝟙_ QPath)).inv ≫ (qEta ⊗ₘ qEta) := by
  have h := qpath_of_pathAxiom PathAxiom.eta_delta
  simp only [Functor.map_comp, pathToQPathRaw_map_leftUnitor_inv,
    pathToQPathRaw_map_tensorHom] at h
  have h1 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawEta)) = qEta := pathToQPath_eta
  have h2 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawDelta)) = qDelta :=
    pathToQPath_delta
  rw [h1, h2] at h
  exact h

/-- Deleting a merge in `QPath`: `qMu ≫ qEpsilon = (qEpsilon ⊗ₘ qEpsilon) ≫ (λ_ (𝟙_ QPath)).hom`. -/
theorem qpath_mu_epsilon : qMu ≫ qEpsilon = (qEpsilon ⊗ₘ qEpsilon) ≫ (λ_ (𝟙_ QPath)).hom := by
  have h := qpath_of_pathAxiom PathAxiom.mu_epsilon
  simp only [Functor.map_comp, pathToQPathRaw_map_leftUnitor_hom,
    pathToQPathRaw_map_tensorHom] at h
  have h1 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawMu)) = qMu := pathToQPath_mu
  have h2 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawEpsilon)) = qEpsilon :=
    pathToQPath_epsilon
  rw [h1, h2] at h
  exact h

/-- Symmetry naturality past $\eta$ in `QPath`:
`(𝟙 a ⊗ₘ qEta) ≫ qSigma = (ρ_ a).hom ≫ (λ_ a).inv ≫ (qEta ⊗ₘ 𝟙 a)`. -/
theorem qSigma_nat_eta :
    (𝟙 qpathMode ⊗ₘ qEta) ≫ qSigma =
      (ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv ≫ (qEta ⊗ₘ 𝟙 qpathMode) := by
  have h := qpath_of_pathAxiom PathAxiom.sigma_nat_eta
  simp only [Functor.map_comp, pathToQPathRaw_map_leftUnitor_inv,
    pathToQPathRaw_map_rightUnitor_inv, pathToQPathRaw_map_whiskerRight,
    pathToQPathRaw_map_whiskerLeft] at h
  have h1 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawEta)) = qEta := pathToQPath_eta
  have h2 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawSigma)) = qSigma :=
    pathToQPath_sigma
  rw [h1, h2] at h
  have h' : (λ_ qpathMode).inv ≫ (qEta ⊗ₘ 𝟙 qpathMode) ≫ qSigma =
      (ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ qEta) := by
    rw [tensorHom_id, id_tensorHom]
    exact h
  have h3 := congrArg (fun f ↦ (ρ_ qpathMode).hom ≫ f ≫ qSigma) h'
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, qpath_sigma_invol,
    Category.comp_id] using h3.symm

/-- Key photon-deletion identity in `QPath`:
`(𝟙 a ⊗ₘ qKet 1) ≫ qMu ≫ qBra 1 = (ρ_ a).hom ≫ qEpsilon`. -/
theorem qpath_id_ket_mu_bra :
    (𝟙 qpathMode ⊗ₘ qKet 1) ≫ qMu ≫ qBra 1 = (ρ_ qpathMode).hom ≫ qEpsilon := by
  have hu : (λ_ (𝟙_ QPath)).hom = (ρ_ (𝟙_ QPath)).hom := by monoidal_coherence
  rw [qMu_bra_one, Preadditive.add_comp, Preadditive.comp_add,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.id_comp, qKet_one_epsilon, qKet_one_bra_one,
    qpath_tensor_zero, Limits.zero_comp, zero_add]
  rw [hu, tensorHom_id, ← rightUnitor_naturality]

/-- Mirror photon-deletion identity in `QPath`:
`(qKet 1 ⊗ₘ 𝟙 a) ≫ qMu ≫ qBra 1 = (λ_ a).hom ≫ qEpsilon`. -/
theorem qpath_ket_id_mu_bra :
    (qKet 1 ⊗ₘ 𝟙 qpathMode) ≫ qMu ≫ qBra 1 = (λ_ qpathMode).hom ≫ qEpsilon := by
  rw [qMu_bra_one, Preadditive.add_comp, Preadditive.comp_add,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.id_comp, qKet_one_bra_one, qKet_one_epsilon,
    qpath_zero_tensor, Limits.zero_comp, add_zero]
  rw [id_tensorHom, leftUnitor_naturality]

/-- Bialgebra law in `QPath`:
`qMu ≫ qDelta = (qDelta ⊗ₘ qDelta) ≫ qMiddleSwap ≫ (qMu ⊗ₘ qMu)`. -/
theorem qpath_bialgebra_eq :
    qMu ≫ qDelta = (qDelta ⊗ₘ qDelta) ≫ qMiddleSwap ≫ (qMu ⊗ₘ qMu) := by
  have h := qpath_of_pathAxiom PathAxiom.bialgebra
  simp only [Functor.map_comp, pathToQPathRaw_map_tensorHom, pathToQPathRaw_rawMiddleSwap] at h
  have h1 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawMu)) = qMu := pathToQPath_mu
  have h2 : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawDelta)) = qDelta :=
    pathToQPath_delta
  rw [h1, h2] at h
  exact h

/-- Swapping two states `s₁ ⊗ₘ s₂` through `qSigma` when `s₂` satisfies `qSigma` naturality. -/
theorem qpath_sigma_pair_states (s₁ s₂ : 𝟙_ QPath ⟶ qpathMode)
    (hnat : (𝟙 qpathMode ⊗ₘ s₂) ≫ qSigma =
      (ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv ≫ (s₂ ⊗ₘ 𝟙 qpathMode)) :
    (s₁ ⊗ₘ s₂) ≫ qSigma = s₂ ⊗ₘ s₁ := by
  calc (s₁ ⊗ₘ s₂) ≫ qSigma
      = (s₁ ⊗ₘ 𝟙 (𝟙_ QPath)) ≫ (𝟙 qpathMode ⊗ₘ s₂) ≫ qSigma := by
          rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]
    _ = (s₁ ⊗ₘ 𝟙 (𝟙_ QPath)) ≫ (ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv ≫
          (s₂ ⊗ₘ 𝟙 qpathMode) := by rw [hnat]
    _ = ((ρ_ (𝟙_ QPath)).hom ≫ s₁) ≫ (λ_ qpathMode).inv ≫ (s₂ ⊗ₘ 𝟙 qpathMode) := by
          rw [tensorHom_id, rightUnitor_naturality_assoc, Category.assoc]
    _ = (ρ_ (𝟙_ QPath)).hom ≫ ((λ_ (𝟙_ QPath)).inv ≫ (𝟙 (𝟙_ QPath) ⊗ₘ s₁)) ≫
          (s₂ ⊗ₘ 𝟙 qpathMode) := by
          rw [Category.assoc, leftUnitor_inv_naturality_assoc, ← id_tensorHom, Category.assoc]
    _ = ((ρ_ (𝟙_ QPath)).hom ≫ (λ_ (𝟙_ QPath)).inv) ≫ (s₂ ⊗ₘ s₁) := by
          rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp,
            Category.comp_id]
    _ = 𝟙 (𝟙_ QPath ⊗ 𝟙_ QPath) ≫ (s₂ ⊗ₘ s₁) := by
          congr 1; monoidal_coherence
    _ = s₂ ⊗ₘ s₁ := Category.id_comp _

/-- Pushing four states through `qMiddleSwap`:
`((s₁ ⊗ₘ s₂) ⊗ₘ (s₃ ⊗ₘ s₄)) ≫ qMiddleSwap = (s₁ ⊗ₘ s₃) ⊗ₘ (s₂ ⊗ₘ s₄)`. -/
theorem qpath_middle_swap_four (s₁ s₂ s₃ s₄ : 𝟙_ QPath ⟶ qpathMode)
    (hnat : (𝟙 qpathMode ⊗ₘ s₃) ≫ qSigma =
      (ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv ≫ (s₃ ⊗ₘ 𝟙 qpathMode)) :
    ((s₁ ⊗ₘ s₂) ⊗ₘ (s₃ ⊗ₘ s₄)) ≫ qMiddleSwap = (s₁ ⊗ₘ s₃) ⊗ₘ (s₂ ⊗ₘ s₄) := by
  unfold qMiddleSwap
  have h1 : ((s₁ ⊗ₘ s₂) ⊗ₘ (s₃ ⊗ₘ s₄)) ≫ (α_ qpathMode qpathMode (qpathMode ⊗ qpathMode)).hom =
      (α_ (𝟙_ QPath) (𝟙_ QPath) (𝟙_ QPath ⊗ 𝟙_ QPath)).hom ≫ (s₁ ⊗ₘ (s₂ ⊗ₘ (s₃ ⊗ₘ s₄))) :=
    associator_naturality s₁ s₂ (s₃ ⊗ₘ s₄)
  have h2 : (s₁ ⊗ₘ (s₂ ⊗ₘ (s₃ ⊗ₘ s₄))) ≫ (qpathMode ◁ (α_ qpathMode qpathMode qpathMode).inv) =
      (𝟙_ QPath ◁ (α_ (𝟙_ QPath) (𝟙_ QPath) (𝟙_ QPath)).inv) ≫
        (s₁ ⊗ₘ ((s₂ ⊗ₘ s₃) ⊗ₘ s₄)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      associator_inv_naturality s₂ s₃ s₄, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp]
  have h3 : (s₁ ⊗ₘ ((s₂ ⊗ₘ s₃) ⊗ₘ s₄)) ≫ (qpathMode ◁ (qSigma ▷ qpathMode)) =
      s₁ ⊗ₘ ((s₃ ⊗ₘ s₂) ⊗ₘ s₄) := by
    rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
      tensorHom_comp_tensorHom, Category.comp_id, qpath_sigma_pair_states s₂ s₃ hnat]
  have h4 : (s₁ ⊗ₘ ((s₃ ⊗ₘ s₂) ⊗ₘ s₄)) ≫ (qpathMode ◁ (α_ qpathMode qpathMode qpathMode).hom) =
      (𝟙_ QPath ◁ (α_ (𝟙_ QPath) (𝟙_ QPath) (𝟙_ QPath)).hom) ≫
        (s₁ ⊗ₘ (s₃ ⊗ₘ (s₂ ⊗ₘ s₄))) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      associator_naturality s₃ s₂ s₄, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have h5 : (s₁ ⊗ₘ (s₃ ⊗ₘ (s₂ ⊗ₘ s₄))) ≫ (α_ qpathMode qpathMode (qpathMode ⊗ qpathMode)).inv =
      (α_ (𝟙_ QPath) (𝟙_ QPath) (𝟙_ QPath ⊗ 𝟙_ QPath)).inv ≫ ((s₁ ⊗ₘ s₃) ⊗ₘ (s₂ ⊗ₘ s₄)) :=
    associator_inv_naturality s₁ s₃ (s₂ ⊗ₘ s₄)
  calc ((s₁ ⊗ₘ s₂) ⊗ₘ (s₃ ⊗ₘ s₄)) ≫
        (α_ qpathMode qpathMode (qpathMode ⊗ qpathMode)).hom ≫
        (qpathMode ◁ (α_ qpathMode qpathMode qpathMode).inv) ≫
        (qpathMode ◁ (qSigma ▷ qpathMode)) ≫
        (qpathMode ◁ (α_ qpathMode qpathMode qpathMode).hom) ≫
        (α_ qpathMode qpathMode (qpathMode ⊗ qpathMode)).inv
      = (α_ (𝟙_ QPath) (𝟙_ QPath) (𝟙_ QPath ⊗ 𝟙_ QPath)).hom ≫
          (𝟙_ QPath ◁ (α_ (𝟙_ QPath) (𝟙_ QPath) (𝟙_ QPath)).inv) ≫
          (𝟙_ QPath ◁ (α_ (𝟙_ QPath) (𝟙_ QPath) (𝟙_ QPath)).hom) ≫
          (α_ (𝟙_ QPath) (𝟙_ QPath) (𝟙_ QPath ⊗ 𝟙_ QPath)).inv ≫
          ((s₁ ⊗ₘ s₃) ⊗ₘ (s₂ ⊗ₘ s₄)) := by
          simp only [← Category.assoc]
          rw [h1]
          simp only [Category.assoc]
          rw [← Category.assoc (s₁ ⊗ₘ _), h2]
          simp only [Category.assoc]
          rw [← Category.assoc (s₁ ⊗ₘ _), h3]
          rw [← Category.assoc (s₁ ⊗ₘ _), h4]
          simp only [Category.assoc, h5]
    _ = 𝟙 ((𝟙_ QPath ⊗ 𝟙_ QPath) ⊗ (𝟙_ QPath ⊗ 𝟙_ QPath)) ≫ ((s₁ ⊗ₘ s₃) ⊗ₘ (s₂ ⊗ₘ s₄)) := by
          simp only [← Category.assoc]
          congr 1; monoidal_coherence
    _ = (s₁ ⊗ₘ s₃) ⊗ₘ (s₂ ⊗ₘ s₄) := Category.id_comp _

/-- Pushing two right-hand states `s₁ ⊗ₘ s₂` past two open wires through `qMiddleSwap`. -/
theorem qpath_middle_swap_states_right (s₁ s₂ : 𝟙_ QPath ⟶ qpathMode)
    (hnat : (𝟙 qpathMode ⊗ₘ s₁) ≫ qSigma =
      (ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv ≫ (s₁ ⊗ₘ 𝟙 qpathMode)) :
    ((𝟙 qpathMode ⊗ₘ 𝟙 qpathMode) ⊗ₘ (s₁ ⊗ₘ s₂)) ≫ qMiddleSwap =
      ((qpathMode ⊗ qpathMode) ◁ (λ_ (𝟙_ QPath)).hom) ≫ (ρ_ (qpathMode ⊗ qpathMode)).hom ≫
        ((ρ_ qpathMode).inv ⊗ₘ (ρ_ qpathMode).inv) ≫
        ((𝟙 qpathMode ⊗ₘ s₁) ⊗ₘ (𝟙 qpathMode ⊗ₘ s₂)) := by
  unfold qMiddleSwap
  have h1 : ((𝟙 qpathMode ⊗ₘ 𝟙 qpathMode) ⊗ₘ (s₁ ⊗ₘ s₂)) ≫
        (α_ qpathMode qpathMode (qpathMode ⊗ qpathMode)).hom =
      (α_ qpathMode qpathMode (𝟙_ QPath ⊗ 𝟙_ QPath)).hom ≫
        (𝟙 qpathMode ⊗ₘ (𝟙 qpathMode ⊗ₘ (s₁ ⊗ₘ s₂))) :=
    associator_naturality (𝟙 qpathMode) (𝟙 qpathMode) (s₁ ⊗ₘ s₂)
  have h2 : (𝟙 qpathMode ⊗ₘ (𝟙 qpathMode ⊗ₘ (s₁ ⊗ₘ s₂))) ≫
        (qpathMode ◁ (α_ qpathMode qpathMode qpathMode).inv) =
      (qpathMode ◁ (α_ qpathMode (𝟙_ QPath) (𝟙_ QPath)).inv) ≫
        (𝟙 qpathMode ⊗ₘ ((𝟙 qpathMode ⊗ₘ s₁) ⊗ₘ s₂)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      associator_inv_naturality (𝟙 qpathMode) s₁ s₂, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp]
  have h3 : (𝟙 qpathMode ⊗ₘ ((𝟙 qpathMode ⊗ₘ s₁) ⊗ₘ s₂)) ≫
        (qpathMode ◁ (qSigma ▷ qpathMode)) =
      (qpathMode ◁ (((ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv) ▷ (𝟙_ QPath))) ≫
        (𝟙 qpathMode ⊗ₘ ((s₁ ⊗ₘ 𝟙 qpathMode) ⊗ₘ s₂)) := by
    rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
      tensorHom_comp_tensorHom, Category.comp_id, hnat, ← id_tensorHom, ← tensorHom_id,
      tensorHom_comp_tensorHom, Category.id_comp, tensorHom_comp_tensorHom, Category.id_comp,
      Category.assoc]
  have h4 : (𝟙 qpathMode ⊗ₘ ((s₁ ⊗ₘ 𝟙 qpathMode) ⊗ₘ s₂)) ≫
        (qpathMode ◁ (α_ qpathMode qpathMode qpathMode).hom) =
      (qpathMode ◁ (α_ (𝟙_ QPath) qpathMode (𝟙_ QPath)).hom) ≫
        (𝟙 qpathMode ⊗ₘ (s₁ ⊗ₘ (𝟙 qpathMode ⊗ₘ s₂))) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      associator_naturality s₁ (𝟙 qpathMode) s₂, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp]
  have h5 : (𝟙 qpathMode ⊗ₘ (s₁ ⊗ₘ (𝟙 qpathMode ⊗ₘ s₂))) ≫
        (α_ qpathMode qpathMode (qpathMode ⊗ qpathMode)).inv =
      (α_ qpathMode (𝟙_ QPath) (qpathMode ⊗ 𝟙_ QPath)).inv ≫
        ((𝟙 qpathMode ⊗ₘ s₁) ⊗ₘ (𝟙 qpathMode ⊗ₘ s₂)) :=
    associator_inv_naturality (𝟙 qpathMode) s₁ (𝟙 qpathMode ⊗ₘ s₂)
  calc ((𝟙 qpathMode ⊗ₘ 𝟙 qpathMode) ⊗ₘ (s₁ ⊗ₘ s₂)) ≫
        (α_ qpathMode qpathMode (qpathMode ⊗ qpathMode)).hom ≫
        (qpathMode ◁ (α_ qpathMode qpathMode qpathMode).inv) ≫
        (qpathMode ◁ (qSigma ▷ qpathMode)) ≫
        (qpathMode ◁ (α_ qpathMode qpathMode qpathMode).hom) ≫
        (α_ qpathMode qpathMode (qpathMode ⊗ qpathMode)).inv
      = ((α_ qpathMode qpathMode (𝟙_ QPath ⊗ 𝟙_ QPath)).hom ≫
          (qpathMode ◁ (α_ qpathMode (𝟙_ QPath) (𝟙_ QPath)).inv) ≫
          (qpathMode ◁ (((ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv) ▷ 𝟙_ QPath)) ≫
          (qpathMode ◁ (α_ (𝟙_ QPath) qpathMode (𝟙_ QPath)).hom) ≫
          (α_ qpathMode (𝟙_ QPath) (qpathMode ⊗ 𝟙_ QPath)).inv) ≫
        ((𝟙 qpathMode ⊗ₘ s₁) ⊗ₘ (𝟙 qpathMode ⊗ₘ s₂)) := by
          simp only [← Category.assoc]
          rw [h1]
          simp only [Category.assoc]
          rw [← Category.assoc (𝟙 qpathMode ⊗ₘ _), h2]
          simp only [Category.assoc]
          rw [← Category.assoc (𝟙 qpathMode ⊗ₘ _), h3]
          simp only [Category.assoc]
          rw [← Category.assoc (𝟙 qpathMode ⊗ₘ _), h4]
          simp only [Category.assoc, h5]
    _ = (((qpathMode ⊗ qpathMode) ◁ (λ_ (𝟙_ QPath)).hom) ≫ (ρ_ (qpathMode ⊗ qpathMode)).hom ≫
          ((ρ_ qpathMode).inv ⊗ₘ (ρ_ qpathMode).inv)) ≫
        ((𝟙 qpathMode ⊗ₘ s₁) ⊗ₘ (𝟙 qpathMode ⊗ₘ s₂)) := by
          congr 1; monoidal_coherence
    _ = _ := by simp only [Category.assoc]

/-- Combining `qDelta`, two states `s₁ ⊗ₘ s₂`, `qMiddleSwap`, and `qMu ⊗ₘ qMu` in `QPath`. -/
theorem qpath_delta_states_middle_swap (s₁ s₂ : 𝟙_ QPath ⟶ qpathMode)
    (hnat : (𝟙 qpathMode ⊗ₘ s₁) ≫ qSigma =
      (ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv ≫ (s₁ ⊗ₘ 𝟙 qpathMode)) :
    (ρ_ qpathMode).inv ≫ (qDelta ⊗ₘ ((λ_ (𝟙_ QPath)).inv ≫ (s₁ ⊗ₘ s₂))) ≫ qMiddleSwap ≫
        (qMu ⊗ₘ qMu) =
      qDelta ≫
        (((ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ s₁) ≫ qMu) ⊗ₘ
          ((ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ s₂) ≫ qMu)) := by
  have hsplit : qDelta ⊗ₘ ((λ_ (𝟙_ QPath)).inv ≫ (s₁ ⊗ₘ s₂)) =
      (qDelta ⊗ₘ (λ_ (𝟙_ QPath)).inv) ≫ ((𝟙 qpathMode ⊗ₘ 𝟙 qpathMode) ⊗ₘ (s₁ ⊗ₘ s₂)) := by
    rw [tensorHom_comp_tensorHom, id_tensorHom_id, Category.comp_id]
  have hcoh : (ρ_ qpathMode).inv ≫ (qDelta ⊗ₘ (λ_ (𝟙_ QPath)).inv) ≫
        ((qpathMode ⊗ qpathMode) ◁ (λ_ (𝟙_ QPath)).hom) ≫ (ρ_ (qpathMode ⊗ qpathMode)).hom =
      qDelta := by
    calc (ρ_ qpathMode).inv ≫ (qDelta ⊗ₘ (λ_ (𝟙_ QPath)).inv) ≫
          ((qpathMode ⊗ qpathMode) ◁ (λ_ (𝟙_ QPath)).hom) ≫ (ρ_ (qpathMode ⊗ qpathMode)).hom
        = (ρ_ qpathMode).inv ≫ (qDelta ⊗ₘ ((λ_ (𝟙_ QPath)).inv ≫ (λ_ (𝟙_ QPath)).hom)) ≫
            (ρ_ (qpathMode ⊗ qpathMode)).hom := by
            rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
      _ = (ρ_ qpathMode).inv ≫ (qDelta ▷ 𝟙_ QPath) ≫ (ρ_ (qpathMode ⊗ qpathMode)).hom := by
            rw [Iso.inv_hom_id, tensorHom_id]
      _ = (ρ_ qpathMode).inv ≫ (ρ_ qpathMode).hom ≫ qDelta := by
            rw [rightUnitor_naturality]
      _ = qDelta := by rw [Iso.inv_hom_id_assoc]
  calc (ρ_ qpathMode).inv ≫ (qDelta ⊗ₘ ((λ_ (𝟙_ QPath)).inv ≫ (s₁ ⊗ₘ s₂))) ≫ qMiddleSwap ≫
        (qMu ⊗ₘ qMu)
      = (ρ_ qpathMode).inv ≫ (qDelta ⊗ₘ (λ_ (𝟙_ QPath)).inv) ≫
          (((𝟙 qpathMode ⊗ₘ 𝟙 qpathMode) ⊗ₘ (s₁ ⊗ₘ s₂)) ≫ qMiddleSwap) ≫ (qMu ⊗ₘ qMu) := by
          rw [hsplit]; simp only [Category.assoc]
    _ = ((ρ_ qpathMode).inv ≫ (qDelta ⊗ₘ (λ_ (𝟙_ QPath)).inv) ≫
          ((qpathMode ⊗ qpathMode) ◁ (λ_ (𝟙_ QPath)).hom) ≫ (ρ_ (qpathMode ⊗ qpathMode)).hom) ≫
          ((ρ_ qpathMode).inv ⊗ₘ (ρ_ qpathMode).inv) ≫
          ((𝟙 qpathMode ⊗ₘ s₁) ⊗ₘ (𝟙 qpathMode ⊗ₘ s₂)) ≫ (qMu ⊗ₘ qMu) := by
          rw [qpath_middle_swap_states_right s₁ s₂ hnat]; simp only [Category.assoc]
    _ = qDelta ≫
          (((ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ s₁) ≫ qMu) ⊗ₘ
            ((ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ s₂) ≫ qMu)) := by
          rw [hcoh]
          simp only [tensorHom_comp_tensorHom]

/-! ### 2. Example 4.1: Creation, Annihilation, and the CCR (`main.tex:551-557`) -/

/-- Creation operator $a^\dagger : a \to a$ in $\mathbf{QPath}$ (`main.tex:551-557`):
introduces a single photon $\ket{1}$ on the right and merges with the wire via $\mu$. -/
@[expose] noncomputable def creationOp : qpathMode ⟶ qpathMode :=
  (ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ qKet 1) ≫ qMu

/-- Annihilation operator $a : a \to a$ in $\mathbf{QPath}$ (`main.tex:551-557`):
splits the wire via $\delta$ and post-selects a single photon $\bra{1}$ on the right. -/
@[expose] noncomputable def annihilationOp : qpathMode ⟶ qpathMode :=
  qDelta ≫ (𝟙 qpathMode ⊗ₘ qBra 1) ≫ (ρ_ qpathMode).hom

/-- Under the bosonic Fock semantics $\mathcal{B}$, `creationOp` acts as
$a^\dagger \ket{n} = \sqrt{n + 1}\,\ket{n + 1}$ (`main.tex:551-557`). -/
theorem qpathBosonicInterp_creationOp (n : ℕ) :
    qpathBosonicInterp.map creationOp (bosonicKet1 n) =
      (Real.sqrt (n + 1 : ℝ) : ℂ) • bosonicKet1 (n + 1) := by
  have hmap : qpathBosonicInterp.map creationOp =
      (ρ_ (bosonicFockFunctor.obj ⟨1⟩)).inv ≫
        (𝟙 (bosonicFockFunctor.obj ⟨1⟩) ⊗ₘ bosonicKet1Hom 1) ≫
        ((bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
          bosonicFockFunctor.map (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1)) := by
    have hr : qpathBosonicInterpLin.map (ρ_ qpathLinMode).inv =
        (ρ_ (bosonicFockFunctor.obj ⟨1⟩)).inv := by
      change qpathBosonicInterpLin.map (qpathRawToLin.map (ρ_ qpathRawMode).inv) = _
      rw [qpathLinLift_comp_raw]
      exact TauCeti.TensorSignature.FreeMonoidal.lift_map_rightUnitor_inv (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon qpathRawMode
    have hk : qpathBosonicInterpLin.map (𝟙 qpathLinMode ⊗ₘ qLinKet 1) =
        𝟙 (bosonicFockFunctor.obj ⟨1⟩) ⊗ₘ bosonicKet1Hom 1 := by
      change qpathBosonicInterpLin.map
          (qpathRawToLin.map (𝟙 qpathRawMode) ⊗ₘ qpathRawToLin.map (qpathRawKet 1)) = _
      rw [qpathBosonicInterpLin_tensorHom, CategoryTheory.Functor.map_id]
      congr 1
      exact TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon (.ket 1)
    have hcr : creationOp = toQPath.map ((ρ_ qpathLinMode).inv ≫
        (𝟙 qpathLinMode ⊗ₘ qLinKet 1) ≫ qLinMu) := by
      unfold creationOp
      rw [Functor.map_comp, Functor.map_comp, toQPath_map_rightUnitor_inv, toQPath_map_tensorHom,
        CategoryTheory.Functor.map_id]
    rw [hcr]
    change qpathBosonicInterpLin.map
        ((ρ_ qpathLinMode).inv ≫ (𝟙 qpathLinMode ⊗ₘ qLinKet 1) ≫ qLinMu) = _
    rw [Functor.map_comp, Functor.map_comp, hr, hk, qpathBosonicInterpLin_mu]
    rfl
  rw [hmap]
  let vn : bosonicFockFunctor.obj ⟨1⟩ := bosonicKet1 n
  change ((bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
      bosonicFockFunctor.map (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1))
      ((𝟙 (bosonicFockFunctor.obj ⟨1⟩) ⊗ₘ bosonicKet1Hom 1)
        ((ρ_ (bosonicFockFunctor.obj ⟨1⟩)).inv vn)) = _
  rw [ModuleCat.MonoidalCategory.rightUnitor_inv_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ConcreteCategory.id_apply]
  change ((bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
      bosonicFockFunctor.map (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1))
      (bosonicKet1 n ⊗ₜ[ℂ] bosonicKet1Hom 1 1) = _
  rw [bosonicKet1Hom_apply, one_smul, bosonicFock_mu_apply]
  change ((Real.sqrt ((n + 1).choose n : ℝ) : ℂ) • bosonicKet1 (n + 1) : BosonicFock 1) =
    (Real.sqrt (n + 1 : ℝ) : ℂ) • bosonicKet1 (n + 1)
  have hch : (n + 1).choose n = n + 1 := Nat.choose_succ_self_right n
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hch, hcast]

/-- Under the bosonic Fock semantics $\mathcal{B}$, `annihilationOp` annihilates the vacuum
$a\ket{0} = 0$ (`main.tex:551-557`). -/
theorem qpathBosonicInterp_annihilationOp_zero :
    qpathBosonicInterp.map annihilationOp (bosonicKet1 0) = 0 := by
  have hmap : qpathBosonicInterp.map annihilationOp =
      (bosonicFockFunctor.map (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
          (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv) ≫
        (𝟙 (bosonicFockFunctor.obj ⟨1⟩) ⊗ₘ bosonicBra1Hom 1) ≫
        (ρ_ (bosonicFockFunctor.obj ⟨1⟩)).hom := by
    have hr : qpathBosonicInterpLin.map (ρ_ qpathLinMode).hom =
        (ρ_ (bosonicFockFunctor.obj ⟨1⟩)).hom := by
      change qpathBosonicInterpLin.map (qpathRawToLin.map (ρ_ qpathRawMode).hom) = _
      rw [qpathLinLift_comp_raw]
      exact TauCeti.TensorSignature.FreeMonoidal.lift_map_rightUnitor_hom (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon qpathRawMode
    have hb : qpathBosonicInterpLin.map (𝟙 qpathLinMode ⊗ₘ qLinBra 1) =
        𝟙 (bosonicFockFunctor.obj ⟨1⟩) ⊗ₘ bosonicBra1Hom 1 := by
      change qpathBosonicInterpLin.map
          (qpathRawToLin.map (𝟙 qpathRawMode) ⊗ₘ qpathRawToLin.map (qpathRawBra 1)) = _
      rw [qpathBosonicInterpLin_tensorHom, CategoryTheory.Functor.map_id]
      congr 1
      exact TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon (.bra 1)
    have han : annihilationOp = toQPath.map (qLinDelta ≫
        (𝟙 qpathLinMode ⊗ₘ qLinBra 1) ≫ (ρ_ qpathLinMode).hom) := by
      unfold annihilationOp
      rw [Functor.map_comp, Functor.map_comp, toQPath_map_rightUnitor_hom, toQPath_map_tensorHom,
        CategoryTheory.Functor.map_id]
    rw [han]
    change qpathBosonicInterpLin.map
        (qLinDelta ≫ (𝟙 qpathLinMode ⊗ₘ qLinBra 1) ≫ (ρ_ qpathLinMode).hom) = _
    rw [Functor.map_comp, Functor.map_comp, qpathBosonicInterpLin_delta, hb, hr]
    rfl
  rw [hmap]
  let v (j : ℕ) : bosonicFockFunctor.obj ⟨1⟩ := bosonicKet1 j
  have hδ : (bosonicFockFunctor.map (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶
        MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
      (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv) (v 0) =
      ∑ k ∈ Finset.range 1,
        (Real.sqrt ((0 : ℕ).choose k : ℝ) : ℂ) • (v k ⊗ₜ[ℂ] v (0 - k)) :=
    bosonicFock_delta_apply 0
  change (ρ_ (bosonicFockFunctor.obj ⟨1⟩)).hom
      ((𝟙 (bosonicFockFunctor.obj ⟨1⟩) ⊗ₘ bosonicBra1Hom 1)
        ((bosonicFockFunctor.map (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
          (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv) (v 0))) = 0
  rw [hδ, Finset.sum_range_one, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, Real.sqrt_one,
    Complex.ofReal_one, one_smul, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ConcreteCategory.id_apply, ModuleCat.MonoidalCategory.rightUnitor_hom_apply]
  change bosonicBra1Hom 1 (bosonicKet1 0) • bosonicKet1 0 = 0
  rw [bosonicBra1Hom_bosonicKet1]
  simp

/-- Under the bosonic Fock semantics $\mathcal{B}$, `annihilationOp` acts on $\ket{n+1}$ as
$a\ket{n+1} = \sqrt{n + 1}\,\ket{n}$ (`main.tex:551-557`). -/
theorem qpathBosonicInterp_annihilationOp_succ (n : ℕ) :
    qpathBosonicInterp.map annihilationOp (bosonicKet1 (n + 1)) =
      (Real.sqrt (n + 1 : ℝ) : ℂ) • bosonicKet1 n := by
  have hmap : qpathBosonicInterp.map annihilationOp =
      (bosonicFockFunctor.map (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
          (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv) ≫
        (𝟙 (bosonicFockFunctor.obj ⟨1⟩) ⊗ₘ bosonicBra1Hom 1) ≫
        (ρ_ (bosonicFockFunctor.obj ⟨1⟩)).hom := by
    have hr : qpathBosonicInterpLin.map (ρ_ qpathLinMode).hom =
        (ρ_ (bosonicFockFunctor.obj ⟨1⟩)).hom := by
      change qpathBosonicInterpLin.map (qpathRawToLin.map (ρ_ qpathRawMode).hom) = _
      rw [qpathLinLift_comp_raw]
      exact TauCeti.TensorSignature.FreeMonoidal.lift_map_rightUnitor_hom (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon qpathRawMode
    have hb : qpathBosonicInterpLin.map (𝟙 qpathLinMode ⊗ₘ qLinBra 1) =
        𝟙 (bosonicFockFunctor.obj ⟨1⟩) ⊗ₘ bosonicBra1Hom 1 := by
      change qpathBosonicInterpLin.map
          (qpathRawToLin.map (𝟙 qpathRawMode) ⊗ₘ qpathRawToLin.map (qpathRawBra 1)) = _
      rw [qpathBosonicInterpLin_tensorHom, CategoryTheory.Functor.map_id]
      congr 1
      exact TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon (.bra 1)
    have han : annihilationOp = toQPath.map (qLinDelta ≫
        (𝟙 qpathLinMode ⊗ₘ qLinBra 1) ≫ (ρ_ qpathLinMode).hom) := by
      unfold annihilationOp
      rw [Functor.map_comp, Functor.map_comp, toQPath_map_rightUnitor_hom, toQPath_map_tensorHom,
        CategoryTheory.Functor.map_id]
    rw [han]
    change qpathBosonicInterpLin.map
        (qLinDelta ≫ (𝟙 qpathLinMode ⊗ₘ qLinBra 1) ≫ (ρ_ qpathLinMode).hom) = _
    rw [Functor.map_comp, Functor.map_comp, qpathBosonicInterpLin_delta, hb, hr]
    rfl
  rw [hmap]
  let v (j : ℕ) : bosonicFockFunctor.obj ⟨1⟩ := bosonicKet1 j
  have hδ : (bosonicFockFunctor.map (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶
        MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
      (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv) (v (n + 1)) =
      ∑ k ∈ Finset.range (n + 2),
        (Real.sqrt ((n + 1).choose k : ℝ) : ℂ) • (v k ⊗ₜ[ℂ] v (n + 1 - k)) :=
    bosonicFock_delta_apply (n + 1)
  change (ρ_ (bosonicFockFunctor.obj ⟨1⟩)).hom
      ((𝟙 (bosonicFockFunctor.obj ⟨1⟩) ⊗ₘ bosonicBra1Hom 1)
        ((bosonicFockFunctor.map (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
          (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv) (v (n + 1)))) = _
  rw [hδ, map_sum, map_sum]
  have hterm : ∀ k ∈ Finset.range (n + 2),
      (ρ_ (bosonicFockFunctor.obj ⟨1⟩)).hom
        ((𝟙 (bosonicFockFunctor.obj ⟨1⟩) ⊗ₘ bosonicBra1Hom 1)
          ((Real.sqrt ((n + 1).choose k : ℝ) : ℂ) • (v k ⊗ₜ[ℂ] v (n + 1 - k)))) =
        (Real.sqrt ((n + 1).choose k : ℝ) : ℂ) •
          ((if n + 1 - k = 1 then (1 : ℂ) else 0) • v k) := by
    intro k _
    rw [map_smul, map_smul, ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply,
      ModuleCat.MonoidalCategory.rightUnitor_hom_apply]
    congr 1
    change bosonicBra1Hom 1 (bosonicKet1 (n + 1 - k)) • v k = _
    rw [bosonicBra1Hom_bosonicKet1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single n]
  · have hsub : n + 1 - n = 1 := by omega
    have hch : (n + 1).choose n = n + 1 := Nat.choose_succ_self_right n
    rw [hsub, hch]
    simp only [↓reduceIte, one_smul]
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    rfl
  · intro k hk hne
    have hlt : k < n + 2 := Finset.mem_range.mp hk
    have hsub : n + 1 - k ≠ 1 := by omega
    simp [hsub]
  · intro hm; exact (hm (Finset.mem_range.mpr (by omega))).elim

/-- **Example 4.1 (`main.tex:551-557`)**: Diagrammatic derivation of the canonical commutation
relation $a^\dagger \mathbin{;} a - a \mathbin{;} a^\dagger = \mathrm{id}$ (in diagrammatic
composition order, i.e., $[a, a^\dagger] = \mathrm{id}$ as operators) inside $\mathbf{QPath}$
from the bialgebra law, `qKet_one_delta`, `qMu_bra_one`, and the unit/counit axioms. -/
theorem qpath_creation_annihilation_comm :
    creationOp ≫ annihilationOp - annihilationOp ≫ creationOp = 𝟙 qpathMode := by
  have hmain : creationOp ≫ annihilationOp = annihilationOp ≫ creationOp + 𝟙 qpathMode := by
    unfold creationOp annihilationOp
    calc ((ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ qKet 1) ≫ qMu) ≫
          qDelta ≫ (𝟙 qpathMode ⊗ₘ qBra 1) ≫ (ρ_ qpathMode).hom
        = (ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ qKet 1) ≫
            ((qDelta ⊗ₘ qDelta) ≫ qMiddleSwap ≫ (qMu ⊗ₘ qMu)) ≫
            (𝟙 qpathMode ⊗ₘ qBra 1) ≫ (ρ_ qpathMode).hom := by
            simp only [Category.assoc]; rw [← Category.assoc qMu, qpath_bialgebra_eq]
            simp only [Category.assoc]
      _ = (ρ_ qpathMode).inv ≫ (qDelta ⊗ₘ (qKet 1 ≫ qDelta)) ≫ qMiddleSwap ≫
            (qMu ⊗ₘ qMu) ≫ (𝟙 qpathMode ⊗ₘ qBra 1) ≫ (ρ_ qpathMode).hom := by
            simp only [Category.assoc]
            rw [tensorHom_comp_tensorHom_assoc, Category.id_comp]
      _ = (ρ_ qpathMode).inv ≫
            (qDelta ⊗ₘ ((λ_ (𝟙_ QPath)).inv ≫ ((qKet 1 ⊗ₘ qEta) + (qEta ⊗ₘ qKet 1)))) ≫
            qMiddleSwap ≫ (qMu ⊗ₘ qMu) ≫ (𝟙 qpathMode ⊗ₘ qBra 1) ≫ (ρ_ qpathMode).hom := by
            rw [qKet_one_delta]
      _ = ((ρ_ qpathMode).inv ≫ (qDelta ⊗ₘ ((λ_ (𝟙_ QPath)).inv ≫ (qKet 1 ⊗ₘ qEta))) ≫
              qMiddleSwap ≫ (qMu ⊗ₘ qMu) ≫ (𝟙 qpathMode ⊗ₘ qBra 1) ≫ (ρ_ qpathMode).hom) +
            ((ρ_ qpathMode).inv ≫ (qDelta ⊗ₘ ((λ_ (𝟙_ QPath)).inv ≫ (qEta ⊗ₘ qKet 1))) ≫
              qMiddleSwap ≫ (qMu ⊗ₘ qMu) ≫ (𝟙 qpathMode ⊗ₘ qBra 1) ≫ (ρ_ qpathMode).hom) := by
            rw [Preadditive.comp_add, qpath_tensor_add, Preadditive.add_comp,
              Preadditive.comp_add]
      _ = (qDelta ≫ (((ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ qKet 1) ≫ qMu) ⊗ₘ
              ((ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ qEta) ≫ qMu)) ≫
              (𝟙 qpathMode ⊗ₘ qBra 1) ≫ (ρ_ qpathMode).hom) +
            (qDelta ≫ (((ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ qEta) ≫ qMu) ⊗ₘ
              ((ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ qKet 1) ≫ qMu)) ≫
              (𝟙 qpathMode ⊗ₘ qBra 1) ≫ (ρ_ qpathMode).hom) := by
            have h1 := qpath_delta_states_middle_swap (qKet 1) qEta (qSigma_nat_ket 1)
            have h2 := qpath_delta_states_middle_swap qEta (qKet 1) qSigma_nat_eta
            simp only [← Category.assoc] at h1 h2 ⊢
            rw [h1, h2]
      _ = (qDelta ≫ (𝟙 qpathMode ⊗ₘ qBra 1) ≫ (ρ_ qpathMode).hom ≫
              (ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ qKet 1) ≫ qMu) +
            𝟙 qpathMode := by
            congr 1
            · rw [qpath_right_unit_mu, tensorHom_comp_tensorHom_assoc, Category.comp_id,
                Category.id_comp]
              have hslide : (((ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ qKet 1) ≫ qMu) ⊗ₘ qBra 1) ≫
                    (ρ_ qpathMode).hom =
                  (𝟙 qpathMode ⊗ₘ qBra 1) ≫ (ρ_ qpathMode).hom ≫
                    (ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ qKet 1) ≫ qMu := by
                calc (((ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ qKet 1) ≫ qMu) ⊗ₘ qBra 1) ≫
                      (ρ_ qpathMode).hom
                    = (𝟙 qpathMode ⊗ₘ qBra 1) ≫
                        (((ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ qKet 1) ≫ qMu) ⊗ₘ
                          𝟙 (𝟙_ QPath)) ≫ (ρ_ qpathMode).hom := by
                        rw [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
                  _ = (𝟙 qpathMode ⊗ₘ qBra 1) ≫ (ρ_ qpathMode).hom ≫
                        (ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ qKet 1) ≫ qMu := by
                        rw [tensorHom_id, rightUnitor_naturality]
              rw [hslide]
            · rw [qpath_right_unit_mu, tensorHom_comp_tensorHom_assoc, Category.id_comp,
                Category.assoc, Category.assoc, qpath_id_ket_mu_bra, Iso.inv_hom_id_assoc]
              exact qpath_right_counit_delta
      _ = _ := by simp only [Category.assoc]
  rw [hmain, add_sub_cancel_left]

/-! ### 3. Example 4.2: Two-Mode Evaluation and Diagrammatic HOM (`main.tex:559-564`) -/

/-- General 2-mode linear-optical bipartite circuit in $\mathbf{QPath}$ with wire weights
$a$ (top-to-top), $b$ (bottom-to-top), $c$ (top-to-bottom), and $d$ (bottom-to-bottom). -/
@[expose] noncomputable def twoModeBipartite (a b c d : ℂ) :
    qpathMode ⊗ qpathMode ⟶ qpathMode ⊗ qpathMode :=
  (qDelta ⊗ₘ qDelta) ≫ qMiddleSwap ≫
    ((qScalar a ⊗ₘ qScalar b) ⊗ₘ (qScalar c ⊗ₘ qScalar d)) ≫ (qMu ⊗ₘ qMu)

/-- Explicit generator factorization of `twoModeBipartite`. -/
theorem twoModeBipartite_eq (a b c d : ℂ) :
    twoModeBipartite a b c d =
      (qDelta ⊗ₘ qDelta) ≫ qMiddleSwap ≫
        ((qScalar a ⊗ₘ qScalar b) ⊗ₘ (qScalar c ⊗ₘ qScalar d)) ≫ (qMu ⊗ₘ qMu) := rfl

/-- Direct diagrammatic evaluation of any 2-mode bipartite circuit `twoModeBipartite a b c d`
between $\ket{1,1}$ and $\bra{1,1}$ inside $\mathbf{QPath}$ (`main.tex:559-564`):
it reduces algebraically to $(ad + bc) \cdot \mathrm{id}_I$. -/
theorem qpath_two_mode_matrix_eval (a b c d : ℂ) :
    (λ_ (𝟙_ QPath)).inv ≫ (qKet 1 ⊗ₘ qKet 1) ≫ twoModeBipartite a b c d ≫
        (qBra 1 ⊗ₘ qBra 1) ≫ (λ_ (𝟙_ QPath)).hom =
      (a * d + b * c) • 𝟙 (𝟙_ QPath) := by
  unfold twoModeBipartite
  have hzero_left : ∀ s₁ s₂ : 𝟙_ QPath ⟶ qpathMode,
      ((qEta ⊗ₘ qEta) ⊗ₘ (s₁ ⊗ₘ s₂)) ≫
        ((qScalar a ⊗ₘ qScalar b) ⊗ₘ (qScalar c ⊗ₘ qScalar d)) ≫
        (qMu ⊗ₘ qMu) ≫ (qBra 1 ⊗ₘ qBra 1) = 0 := by
    intro s₁ s₂
    rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
    have hL : (((qEta ⊗ₘ qEta) ≫ (qScalar a ⊗ₘ qScalar b)) ≫ qMu) ≫ qBra 1 = 0 := by
      rw [tensorHom_comp_tensorHom, qpath_eta_scalar, qpath_eta_scalar,
        qpath_eta_eta_mu, Category.assoc, qEta_bra_one, Limits.comp_zero]
    rw [hL, qpath_zero_tensor]
  have hzero_right : ∀ s₁ s₂ : 𝟙_ QPath ⟶ qpathMode,
      ((s₁ ⊗ₘ s₂) ⊗ₘ (qEta ⊗ₘ qEta)) ≫
        ((qScalar a ⊗ₘ qScalar b) ⊗ₘ (qScalar c ⊗ₘ qScalar d)) ≫
        (qMu ⊗ₘ qMu) ≫ (qBra 1 ⊗ₘ qBra 1) = 0 := by
    intro s₁ s₂
    rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
    have hR : (((qEta ⊗ₘ qEta) ≫ (qScalar c ⊗ₘ qScalar d)) ≫ qMu) ≫ qBra 1 = 0 := by
      rw [tensorHom_comp_tensorHom, qpath_eta_scalar, qpath_eta_scalar,
        qpath_eta_eta_mu, Category.assoc, qEta_bra_one, Limits.comp_zero]
    rw [hR, qpath_tensor_zero]
  have hdiag : ((qKet 1 ⊗ₘ qEta) ⊗ₘ (qEta ⊗ₘ qKet 1)) ≫
        ((qScalar a ⊗ₘ qScalar b) ⊗ₘ (qScalar c ⊗ₘ qScalar d)) ≫
        (qMu ⊗ₘ qMu) ≫ (qBra 1 ⊗ₘ qBra 1) =
      (a * d) • ((λ_ (𝟙_ QPath)).hom ⊗ₘ (λ_ (𝟙_ QPath)).hom) := by
    rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
    have hL : (((qKet 1 ⊗ₘ qEta) ≫ (qScalar a ⊗ₘ qScalar b)) ≫ qMu) ≫ qBra 1 =
        a • (λ_ (𝟙_ QPath)).hom := by
      rw [tensorHom_comp_tensorHom, qKet_one_scalar, qpath_eta_scalar,
        qpath_smul_tensor, Linear.smul_comp, Linear.smul_comp,
        qpath_ket_eta_mu, Category.assoc, qKet_one_bra_one, Category.comp_id]
    have hR : (((qEta ⊗ₘ qKet 1) ≫ (qScalar c ⊗ₘ qScalar d)) ≫ qMu) ≫ qBra 1 =
        d • (λ_ (𝟙_ QPath)).hom := by
      rw [tensorHom_comp_tensorHom, qpath_eta_scalar, qKet_one_scalar,
        qpath_tensor_smul, Linear.smul_comp, Linear.smul_comp,
        qpath_eta_ket_mu, Category.assoc, qKet_one_bra_one, Category.comp_id]
    rw [hL, hR, qpath_smul_tensor, qpath_tensor_smul, smul_smul]
  have hoff : ((qEta ⊗ₘ qKet 1) ⊗ₘ (qKet 1 ⊗ₘ qEta)) ≫
        ((qScalar a ⊗ₘ qScalar b) ⊗ₘ (qScalar c ⊗ₘ qScalar d)) ≫
        (qMu ⊗ₘ qMu) ≫ (qBra 1 ⊗ₘ qBra 1) =
      (b * c) • ((λ_ (𝟙_ QPath)).hom ⊗ₘ (λ_ (𝟙_ QPath)).hom) := by
    rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
    have hL : (((qEta ⊗ₘ qKet 1) ≫ (qScalar a ⊗ₘ qScalar b)) ≫ qMu) ≫ qBra 1 =
        b • (λ_ (𝟙_ QPath)).hom := by
      rw [tensorHom_comp_tensorHom, qpath_eta_scalar, qKet_one_scalar,
        qpath_tensor_smul, Linear.smul_comp, Linear.smul_comp,
        qpath_eta_ket_mu, Category.assoc, qKet_one_bra_one, Category.comp_id]
    have hR : (((qKet 1 ⊗ₘ qEta) ≫ (qScalar c ⊗ₘ qScalar d)) ≫ qMu) ≫ qBra 1 =
        c • (λ_ (𝟙_ QPath)).hom := by
      rw [tensorHom_comp_tensorHom, qKet_one_scalar, qpath_eta_scalar,
        qpath_smul_tensor, Linear.smul_comp, Linear.smul_comp,
        qpath_ket_eta_mu, Category.assoc, qKet_one_bra_one, Category.comp_id]
    rw [hL, hR, qpath_smul_tensor, qpath_tensor_smul, smul_smul]
  have hbranch : (qKet 1 ⊗ₘ qKet 1) ≫ (qDelta ⊗ₘ qDelta) =
      ((λ_ (𝟙_ QPath)).inv ⊗ₘ (λ_ (𝟙_ QPath)).inv) ≫
        (((qKet 1 ⊗ₘ qEta) ⊗ₘ (qKet 1 ⊗ₘ qEta)) +
         ((qKet 1 ⊗ₘ qEta) ⊗ₘ (qEta ⊗ₘ qKet 1)) +
         ((qEta ⊗ₘ qKet 1) ⊗ₘ (qKet 1 ⊗ₘ qEta)) +
         ((qEta ⊗ₘ qKet 1) ⊗ₘ (qEta ⊗ₘ qKet 1))) := by
    rw [tensorHom_comp_tensorHom, qKet_one_delta, ← tensorHom_comp_tensorHom,
      qpath_add_tensor, qpath_tensor_add, qpath_tensor_add]
    simp only [add_assoc]
  have hcoh : (λ_ (𝟙_ QPath)).inv ≫ ((λ_ (𝟙_ QPath)).inv ⊗ₘ (λ_ (𝟙_ QPath)).inv) ≫
        ((λ_ (𝟙_ QPath)).hom ⊗ₘ (λ_ (𝟙_ QPath)).hom) ≫ (λ_ (𝟙_ QPath)).hom =
      𝟙 (𝟙_ QPath) := by
    rw [tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp,
      Iso.inv_hom_id]
  calc (λ_ (𝟙_ QPath)).inv ≫ (qKet 1 ⊗ₘ qKet 1) ≫
        ((qDelta ⊗ₘ qDelta) ≫ qMiddleSwap ≫
          ((qScalar a ⊗ₘ qScalar b) ⊗ₘ (qScalar c ⊗ₘ qScalar d)) ≫ (qMu ⊗ₘ qMu)) ≫
        (qBra 1 ⊗ₘ qBra 1) ≫ (λ_ (𝟙_ QPath)).hom
      = (λ_ (𝟙_ QPath)).inv ≫ ((λ_ (𝟙_ QPath)).inv ⊗ₘ (λ_ (𝟙_ QPath)).inv) ≫
          ((((qKet 1 ⊗ₘ qEta) ⊗ₘ (qKet 1 ⊗ₘ qEta)) ≫ qMiddleSwap) +
           (((qKet 1 ⊗ₘ qEta) ⊗ₘ (qEta ⊗ₘ qKet 1)) ≫ qMiddleSwap) +
           (((qEta ⊗ₘ qKet 1) ⊗ₘ (qKet 1 ⊗ₘ qEta)) ≫ qMiddleSwap) +
           (((qEta ⊗ₘ qKet 1) ⊗ₘ (qEta ⊗ₘ qKet 1)) ≫ qMiddleSwap)) ≫
          ((qScalar a ⊗ₘ qScalar b) ⊗ₘ (qScalar c ⊗ₘ qScalar d)) ≫
          (qMu ⊗ₘ qMu) ≫ (qBra 1 ⊗ₘ qBra 1) ≫ (λ_ (𝟙_ QPath)).hom := by
          simp only [Category.assoc]
          rw [← Category.assoc (qKet 1 ⊗ₘ qKet 1) (qDelta ⊗ₘ qDelta), hbranch]
          simp only [Category.assoc, Preadditive.add_comp]
    _ = (λ_ (𝟙_ QPath)).inv ≫ ((λ_ (𝟙_ QPath)).inv ⊗ₘ (λ_ (𝟙_ QPath)).inv) ≫
          (((qKet 1 ⊗ₘ qKet 1) ⊗ₘ (qEta ⊗ₘ qEta)) +
           ((qKet 1 ⊗ₘ qEta) ⊗ₘ (qEta ⊗ₘ qKet 1)) +
           ((qEta ⊗ₘ qKet 1) ⊗ₘ (qKet 1 ⊗ₘ qEta)) +
           ((qEta ⊗ₘ qEta) ⊗ₘ (qKet 1 ⊗ₘ qKet 1))) ≫
          ((qScalar a ⊗ₘ qScalar b) ⊗ₘ (qScalar c ⊗ₘ qScalar d)) ≫
          (qMu ⊗ₘ qMu) ≫ (qBra 1 ⊗ₘ qBra 1) ≫ (λ_ (𝟙_ QPath)).hom := by
          rw [qpath_middle_swap_four (qKet 1) qEta (qKet 1) qEta (qSigma_nat_ket 1),
            qpath_middle_swap_four (qKet 1) qEta qEta (qKet 1) qSigma_nat_eta,
            qpath_middle_swap_four qEta (qKet 1) (qKet 1) qEta (qSigma_nat_ket 1),
            qpath_middle_swap_four qEta (qKet 1) qEta (qKet 1) qSigma_nat_eta]
    _ = (λ_ (𝟙_ QPath)).inv ≫ ((λ_ (𝟙_ QPath)).inv ⊗ₘ (λ_ (𝟙_ QPath)).inv) ≫
          ((0 + (a * d) • ((λ_ (𝟙_ QPath)).hom ⊗ₘ (λ_ (𝟙_ QPath)).hom) +
              (b * c) • ((λ_ (𝟙_ QPath)).hom ⊗ₘ (λ_ (𝟙_ QPath)).hom) + 0) ≫
            (λ_ (𝟙_ QPath)).hom) := by
          simp only [Preadditive.add_comp]
          congr 2
          simp only [← Category.assoc]
          have e1 := hzero_right (qKet 1) (qKet 1)
          have e2 := hdiag
          have e3 := hoff
          have e4 := hzero_left (qKet 1) (qKet 1)
          simp only [← Category.assoc] at e1 e2 e3 e4
          rw [e1, e2, e3, e4]
    _ = (a * d + b * c) • 𝟙 (𝟙_ QPath) := by
          rw [zero_add, add_zero, ← add_smul, Linear.smul_comp, Linear.comp_smul,
            Linear.comp_smul, hcoh]

/-- Image of the 50:50 beam splitter `pathBS` inside `QPath` matches `twoModeBipartite`. -/
theorem pathToQPath_pathBS :
    pathToQPath.map pathBS =
      twoModeBipartite ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) (Real.sqrt 2 : ℂ)⁻¹
        (Real.sqrt 2 : ℂ)⁻¹ ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) := by
  have hraw : pathBS = toPath.map
      ((rawDelta ⊗ₘ rawDelta) ≫ rawMiddleSwap ≫
        ((rawScalar ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) ⊗ₘ rawScalar (Real.sqrt 2 : ℂ)⁻¹) ⊗ₘ
          (rawScalar (Real.sqrt 2 : ℂ)⁻¹ ⊗ₘ rawScalar ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I))) ≫
        (rawMu ⊗ₘ rawMu)) := by
    change (pathDelta ⊗ₘ pathDelta) ≫ tensorμ pathMode pathMode pathMode pathMode ≫
        ((pathScalar ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) ⊗ₘ pathScalar (Real.sqrt 2 : ℂ)⁻¹) ⊗ₘ
          (pathScalar (Real.sqrt 2 : ℂ)⁻¹ ⊗ₘ pathScalar ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I))) ≫
        (pathMu ⊗ₘ pathMu) =
      toPath.map ((rawDelta ⊗ₘ rawDelta) ≫
        ((α_ pathRawMode pathRawMode (pathRawMode ⊗ pathRawMode)).hom ≫
          (pathRawMode ◁ (α_ pathRawMode pathRawMode pathRawMode).inv) ≫
          (pathRawMode ◁ (rawSigma ▷ pathRawMode)) ≫
          (pathRawMode ◁ (α_ pathRawMode pathRawMode pathRawMode).hom) ≫
          (α_ pathRawMode pathRawMode (pathRawMode ⊗ pathRawMode)).inv) ≫
        ((rawScalar ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) ⊗ₘ rawScalar (Real.sqrt 2 : ℂ)⁻¹) ⊗ₘ
          (rawScalar (Real.sqrt 2 : ℂ)⁻¹ ⊗ₘ rawScalar ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I))) ≫
        (rawMu ⊗ₘ rawMu))
    simp only [tensorμ, pathBraiding_mode_mode, Functor.map_comp,
      ← CategoryTheory.Quotient.map_tensorHom_map, ← CategoryTheory.Quotient.associator_hom_obj,
      ← CategoryTheory.Quotient.associator_inv_obj, ← id_tensorHom, ← tensorHom_id,
      CategoryTheory.Functor.map_id, Category.assoc]
    rfl
  rw [hraw]
  change toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map
      ((rawDelta ⊗ₘ rawDelta) ≫ rawMiddleSwap ≫
        ((rawScalar ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) ⊗ₘ rawScalar (Real.sqrt 2 : ℂ)⁻¹) ⊗ₘ
          (rawScalar (Real.sqrt 2 : ℂ)⁻¹ ⊗ₘ rawScalar ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I))) ≫
        (rawMu ⊗ₘ rawMu)))) = _
  simp only [Functor.map_comp, pathToQPathRaw_map_tensorHom, pathToQPathRaw_rawMiddleSwap]
  have hd : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawDelta)) = qDelta :=
    pathToQPath_delta
  have hm : toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map rawMu)) = qMu :=
    pathToQPath_mu
  have hs : ∀ r : ℂ, toQPath.map (qpathRawToLin.map (pathRawToQPathRaw.map (rawScalar r))) =
      qScalar r := pathToQPath_scalar
  rw [hd, hm, hs, hs]
  rfl

/-- **Example 4.2 (`main.tex:559-564`)**: Diagrammatic Hong–Ou–Mandel effect directly in
$\mathbf{QPath}$ — feeding $\ket{1,1}$ into the 50:50 beam splitter `pathBS` and post-selecting
$\bra{1,1}$ vanishes identically inside $\mathbf{QPath}$:
$\bra{1,1}\,\mathsf{BS}\,\ket{1,1} = 0$. -/
theorem qpath_hom_zero :
    (λ_ (𝟙_ QPath)).inv ≫ (qKet 1 ⊗ₘ qKet 1) ≫ pathToQPath.map pathBS ≫
        (qBra 1 ⊗ₘ qBra 1) ≫ (λ_ (𝟙_ QPath)).hom = 0 := by
  have hstep : (λ_ (𝟙_ QPath)).inv ≫ (qKet 1 ⊗ₘ qKet 1) ≫ pathToQPath.map pathBS ≫
        (qBra 1 ⊗ₘ qBra 1) ≫ (λ_ (𝟙_ QPath)).hom =
      (λ_ (𝟙_ QPath)).inv ≫ (qKet 1 ⊗ₘ qKet 1) ≫
        twoModeBipartite ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) (Real.sqrt 2 : ℂ)⁻¹
          (Real.sqrt 2 : ℂ)⁻¹ ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) ≫
        (qBra 1 ⊗ₘ qBra 1) ≫ (λ_ (𝟙_ QPath)).hom :=
    congrArg (fun f : qpathMode ⊗ qpathMode ⟶ qpathMode ⊗ qpathMode ↦
      (λ_ (𝟙_ QPath)).inv ≫ (qKet 1 ⊗ₘ qKet 1) ≫ f ≫
        (qBra 1 ⊗ₘ qBra 1) ≫ (λ_ (𝟙_ QPath)).hom) pathToQPath_pathBS
  rw [hstep, qpath_two_mode_matrix_eval]
  have hzero : ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) +
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 0 := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hzero, zero_smul]

end

end Papers.arxiv_2204_12985
