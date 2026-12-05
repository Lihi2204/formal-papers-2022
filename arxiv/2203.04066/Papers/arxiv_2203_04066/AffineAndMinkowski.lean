module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Petitjean, "Chirality in Affine
   Spaces and in Spacetime", arXiv:2203.04066 (v1), https://arxiv.org/abs/2203.04066. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.CliffordAlgebra.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Topology.MetricSpace.Isometry
public import Papers.arxiv_2203_04066.DirectIsometry
public import Papers.arxiv_2203_04066.QuadraticOrthogonal
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Real

import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Basic

/-!
# Chirality in Affine Spaces, Euclidean Spaces, and Lorentz–Minkowski Spacetime

Formalization of Sections 5 and 6 of Michel Petitjean, *Chirality in Affine
Spaces and in Spacetime* (`arXiv:2203.04066v1`), proved under standard Lean axioms.

Main results cover affine orthogonal groups (`affineOrthogonalGroup`, `translationSubgroup`),
translations (`isDirect_translationSubgroup`), semidirect classification
(`affineOrthogonalEquivSemidirect`, `isDirect_affineOrthogonalGroup_iff`), Euclidean
specialization (`cor_CLASONRTE_affineIsometryEquiv`, `cor_CLASONRTE_isometryEquiv`), and
Lorentz/Poincaré chirality (`LorentzGroup13`/`31`, `PoincareGroup13`/`31`, boosts, spatial
rotations, and discrete symmetries `P`, `T`, `PT`). Source discrepancies: none in Sections 5–6.
-/

public section

open QuadraticMap TauCeti.QuadraticMap CliffordAlgebra TauCeti

namespace Papers.arxiv_2203_04066

section AffineTranslations

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Every element of `Multiplicative V` is a square (`t = (t / 2) ^ 2`), hence direct. -/
theorem isDirect_multiplicative_of_module (t : Multiplicative V) :
    IsDirect (Multiplicative V) t := by
  let half : Multiplicative V := Multiplicative.ofAdd ((2 : ℝ)⁻¹ • Multiplicative.toAdd t)
  have hsq : half ^ 2 = t := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, two_nsmul, toAdd_ofAdd, ← add_smul]; norm_num
  rw [← hsq]; exact isDirect_sq half

variable (Q : QuadraticForm ℝ V) (A : Type*) [AddTorsor V A]

/-- Affine orthogonal group of `(V, Q)` on `A`: affine equivalences preserving `Q (x -ᵥ y)`. -/
def affineOrthogonalGroup : Subgroup (A ≃ᵃ[ℝ] A) where
  carrier := {f : A ≃ᵃ[ℝ] A | ∀ x y : A, Q (f x -ᵥ f y) = Q (x -ᵥ y)}
  one_mem' _ _ := rfl
  mul_mem' hf hg x y := (hf _ _).trans (hg _ _)
  inv_mem' {f} hf x y := by
    have h := hf (f.symm x) (f.symm y)
    simp only [AffineEquiv.apply_symm_apply] at h; exact h.symm
/-- Definitional carrier of `affineOrthogonalGroup`. -/
theorem affineOrthogonalGroup_def : (affineOrthogonalGroup Q A : Set (A ≃ᵃ[ℝ] A)) =
    {f : A ≃ᵃ[ℝ] A | ∀ x y : A, Q (f x -ᵥ f y) = Q (x -ᵥ y)} := (rfl)
variable {Q A}
/-- Membership in `affineOrthogonalGroup Q A` via preservation of `Q (x -ᵥ y)`. -/
theorem mem_affineOrthogonalGroup_iff_vsub {f : A ≃ᵃ[ℝ] A} :
    f ∈ affineOrthogonalGroup Q A ↔ ∀ x y : A, Q (f x -ᵥ f y) = Q (x -ᵥ y) := Iff.rfl
/-- An element of `affineOrthogonalGroup Q A` preserves intervals `Q (x -ᵥ y)`. -/
theorem affineOrthogonalGroup_apply_vsub (f : affineOrthogonalGroup Q A) (x y : A) :
    Q ((f : A ≃ᵃ[ℝ] A) x -ᵥ (f : A ≃ᵃ[ℝ] A) y) = Q (x -ᵥ y) := f.2 x y
/-- An affine equivalence preserves intervals iff its linear part is in `orthogonalGroup Q`. -/
@[simp] theorem mem_affineOrthogonalGroup_iff {f : A ≃ᵃ[ℝ] A} :
    f ∈ affineOrthogonalGroup Q A ↔ f.linear ∈ orthogonalGroup Q := by
  rw [mem_affineOrthogonalGroup_iff_vsub, mem_orthogonalGroup_iff]
  constructor
  · intro h v; let o : A := Classical.arbitrary A
    simpa [AffineEquiv.map_vadd] using h (v +ᵥ o) o
  · intro h x y; conv_lhs => rw [← vsub_vadd x y]
    rw [AffineEquiv.map_vadd, vadd_vsub, h]

variable (Q A)
/-- Projection `affineOrthogonalGroup Q A →* orthogonalGroup Q` taking the linear part. -/
def affineOrthogonalLinearHom : affineOrthogonalGroup Q A →* orthogonalGroup Q where
  toFun f := ⟨f.1.linear, (mem_affineOrthogonalGroup_iff).mp f.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
/-- Definitional formula for `affineOrthogonalLinearHom`. -/
theorem affineOrthogonalLinearHom_def (f : affineOrthogonalGroup Q A) :
    (affineOrthogonalLinearHom Q A f : V ≃ₗ[ℝ] V) = f.1.linear := (rfl)
variable {Q A}
/-- Evaluation of `affineOrthogonalLinearHom` returns the linear part. -/
@[simp] theorem coe_affineOrthogonalLinearHom_apply (f : affineOrthogonalGroup Q A) :
    (affineOrthogonalLinearHom Q A f : V ≃ₗ[ℝ] V) = f.1.linear := (rfl)

variable (Q A)
/-- The normal translation subgroup of `affineOrthogonalGroup Q A`. -/
def translationSubgroup : Subgroup (affineOrthogonalGroup Q A) :=
  (affineOrthogonalLinearHom Q A).ker
/-- Definitional formula for `translationSubgroup`. -/
theorem translationSubgroup_def :
    translationSubgroup Q A = (affineOrthogonalLinearHom Q A).ker := (rfl)
variable {Q A}
/-- Membership in `translationSubgroup Q A` is having trivial linear part. -/
@[simp] theorem mem_translationSubgroup_iff {f : affineOrthogonalGroup Q A} :
    f ∈ translationSubgroup Q A ↔ f.1.linear = LinearEquiv.refl ℝ V := by
  rw [translationSubgroup_def, MonoidHom.mem_ker, Subtype.ext_iff,
    coe_affineOrthogonalLinearHom_apply]; rfl
variable (Q A)
/-- The translation subgroup is normal in `affineOrthogonalGroup Q A`. -/
instance instNormalTranslationSubgroup : (translationSubgroup Q A).Normal :=
  MonoidHom.normal_ker (affineOrthogonalLinearHom Q A)

/-- Embedding of `Multiplicative V` into `affineOrthogonalGroup Q A` as translations. -/
def translationToAffineOrthogonal : Multiplicative V →* affineOrthogonalGroup Q A where
  toFun t := ⟨AffineEquiv.constVAddHom ℝ A t, by
    rw [mem_affineOrthogonalGroup_iff, AffineEquiv.constVAddHom_apply,
      AffineEquiv.linear_constVAdd]; exact (orthogonalGroup Q).one_mem⟩
  map_one' := Subtype.ext (AffineEquiv.constVAddHom ℝ A).map_one
  map_mul' t₁ t₂ := Subtype.ext ((AffineEquiv.constVAddHom ℝ A).map_mul t₁ t₂)
/-- Definitional formula for `translationToAffineOrthogonal`. -/
theorem translationToAffineOrthogonal_def (t : Multiplicative V) :
    (translationToAffineOrthogonal Q A t : A ≃ᵃ[ℝ] A) = AffineEquiv.constVAddHom ℝ A t := (rfl)
variable {Q A}
/-- Applying `translationToAffineOrthogonal` translates points by `t.toAdd`. -/
@[simp] theorem coe_translationToAffineOrthogonal_apply (t : Multiplicative V) (x : A) :
    ((translationToAffineOrthogonal Q A t : affineOrthogonalGroup Q A) : A ≃ᵃ[ℝ] A) x =
      Multiplicative.toAdd t +ᵥ x := (rfl)
/-- Every translation belongs to `translationSubgroup Q A`. -/
theorem translationToAffineOrthogonal_mem (t : Multiplicative V) :
    translationToAffineOrthogonal Q A t ∈ translationSubgroup Q A := by
  rw [mem_translationSubgroup_iff]
  exact AffineEquiv.linear_constVAdd ℝ A (Multiplicative.toAdd t)

variable (Q A)
/-- Group isomorphism between `Multiplicative V` and `translationSubgroup Q A`. -/
noncomputable def multiplicativeEquivTranslationSubgroup :
    Multiplicative V ≃* translationSubgroup Q A where
  toFun t := ⟨translationToAffineOrthogonal Q A t, translationToAffineOrthogonal_mem t⟩
  invFun f := Multiplicative.ofAdd ((f.1.1 (Classical.arbitrary A)) -ᵥ Classical.arbitrary A)
  left_inv t := by
    apply Multiplicative.toAdd.injective; dsimp only
    rw [toAdd_ofAdd, coe_translationToAffineOrthogonal_apply, vadd_vsub]
  right_inv f := by
    apply Subtype.ext; apply Subtype.ext; apply AffineEquiv.ext; intro x
    let o : A := Classical.arbitrary A
    rw [coe_translationToAffineOrthogonal_apply, toAdd_ofAdd]
    conv_lhs => rw [← vsub_vadd x o]
    conv_rhs => rw [← vsub_vadd x o]
    rw [AffineEquiv.map_vadd, mem_translationSubgroup_iff.mp f.2, LinearEquiv.refl_apply,
      vadd_vadd, add_comm (f.1.1 o -ᵥ o), ← vadd_vadd, vsub_vadd]
  map_mul' t₁ t₂ := Subtype.ext ((translationToAffineOrthogonal Q A).map_mul t₁ t₂)
/-- Definitional formula for `multiplicativeEquivTranslationSubgroup`. -/
theorem multiplicativeEquivTranslationSubgroup_def (t : Multiplicative V) :
    ((multiplicativeEquivTranslationSubgroup Q A t : translationSubgroup Q A) :
      affineOrthogonalGroup Q A) = translationToAffineOrthogonal Q A t := (rfl)
variable {Q A}
/-- Applying `multiplicativeEquivTranslationSubgroup` yields `translationToAffineOrthogonal`. -/
@[simp] theorem coe_multiplicativeEquivTranslationSubgroup_apply (t : Multiplicative V) :
    ((multiplicativeEquivTranslationSubgroup Q A t : translationSubgroup Q A) :
      affineOrthogonalGroup Q A) = translationToAffineOrthogonal Q A t := (rfl)
/-- Applying `(multiplicativeEquivTranslationSubgroup Q A).symm` extracts the vector. -/
@[simp] theorem multiplicativeEquivTranslationSubgroup_symm_apply (f : translationSubgroup Q A) :
    (multiplicativeEquivTranslationSubgroup Q A).symm f =
      Multiplicative.ofAdd ((f.1.1 (Classical.arbitrary A)) -ᵥ Classical.arbitrary A) := (rfl)

/-- **Theorem**: Every element of `translationSubgroup Q A` is direct. -/
theorem isDirect_translationSubgroup (t : translationSubgroup Q A) :
    IsDirect (translationSubgroup Q A) t := by
  have h := isDirect_multiplicative_of_module
    ((multiplicativeEquivTranslationSubgroup Q A).symm t)
  rw [isDirect_iff_of_mulEquiv (multiplicativeEquivTranslationSubgroup Q A),
    MulEquiv.apply_symm_apply] at h; exact h

/-- Every element of `translationSubgroup Q A` is direct in `affineOrthogonalGroup Q A`. -/
theorem isDirect_translationSubgroup_coe (t : translationSubgroup Q A) :
    IsDirect (affineOrthogonalGroup Q A) (t : affineOrthogonalGroup Q A) :=
  isDirect_map (translationSubgroup Q A).subtype (isDirect_translationSubgroup t)

/-- Every translation `translationToAffineOrthogonal Q A t` is direct in
`affineOrthogonalGroup Q A`. -/
theorem isDirect_translationToAffineOrthogonal (t : Multiplicative V) :
    IsDirect (affineOrthogonalGroup Q A) (translationToAffineOrthogonal Q A t) :=
  isDirect_map (translationToAffineOrthogonal Q A) (isDirect_multiplicative_of_module t)

end AffineTranslations

section AffineSemidirectAndClassification

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

/-- Conjugation action of `orthogonalGroup Q` on the translation group `Multiplicative V`. -/
def affineOrthogonalAction : orthogonalGroup Q →* MulAut (Multiplicative V) where
  toFun g := AddEquiv.toMultiplicative (g : V ≃ₗ[ℝ] V).toAddEquiv
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl
/-- Definitional formula for `affineOrthogonalAction`. -/
theorem affineOrthogonalAction_def (g : orthogonalGroup Q) (t : Multiplicative V) :
    affineOrthogonalAction Q g t = Multiplicative.ofAdd ((g : V ≃ₗ[ℝ] V) t.toAdd) := (rfl)
variable {Q}
/-- `affineOrthogonalAction Q g` acts on `t : Multiplicative V` by `g`. -/
@[simp] theorem affineOrthogonalAction_apply (g : orthogonalGroup Q) (t : Multiplicative V) :
    affineOrthogonalAction Q g t = Multiplicative.ofAdd ((g : V ≃ₗ[ℝ] V) t.toAdd) := (rfl)

variable (Q) {A : Type*} [AddTorsor V A]
/-- Point stabilizer subgroup of `o : A` inside `affineOrthogonalGroup Q A`. -/
def pointStabilizer (o : A) : Subgroup (affineOrthogonalGroup Q A) where
  carrier := {f : affineOrthogonalGroup Q A | f.1 o = o}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by change a.1 (b.1 o) = o; rw [hb, ha]
  inv_mem' {a} ha := by change a.1.symm o = o; exact a.1.symm_apply_eq.mpr ha.symm
/-- Definitional carrier of `pointStabilizer`. -/
theorem pointStabilizer_def (o : A) : (pointStabilizer Q o : Set (affineOrthogonalGroup Q A)) =
    {f : affineOrthogonalGroup Q A | f.1 o = o} := (rfl)
variable {Q}
/-- Membership in `pointStabilizer Q o` is fixing `o`. -/
@[simp] theorem mem_pointStabilizer_iff {o : A} {f : affineOrthogonalGroup Q A} :
    f ∈ pointStabilizer Q o ↔ f.1 o = o := Iff.rfl

variable (Q)
/-- Embedding of `orthogonalGroup Q` into `affineOrthogonalGroup Q A` fixing `o : A`. -/
def linearToAffineOrthogonal (o : A) : orthogonalGroup Q →* affineOrthogonalGroup Q A where
  toFun g := ⟨AffineEquiv.ofLinearEquiv (g : V ≃ₗ[ℝ] V) o o, by
    rw [mem_affineOrthogonalGroup_iff, AffineEquiv.linear_ofLinearEquiv]; exact g.2⟩
  map_one' := Subtype.ext (AffineEquiv.ofLinearEquiv_refl o)
  map_mul' _ _ := by
    apply Subtype.ext; apply AffineEquiv.ext; intro x; simp [AffineEquiv.ofLinearEquiv_apply]
/-- Definitional formula for `linearToAffineOrthogonal`. -/
theorem linearToAffineOrthogonal_def (o : A) (g : orthogonalGroup Q) (x : A) :
    ((linearToAffineOrthogonal Q o g : affineOrthogonalGroup Q A) : A ≃ᵃ[ℝ] A) x =
      (g : V ≃ₗ[ℝ] V) (x -ᵥ o) +ᵥ o := (rfl)
variable {Q}
/-- Applying `linearToAffineOrthogonal Q o g` to `x : A` yields `g (x -ᵥ o) +ᵥ o`. -/
@[simp] theorem coe_linearToAffineOrthogonal_apply (o : A) (g : orthogonalGroup Q) (x : A) :
    ((linearToAffineOrthogonal Q o g : affineOrthogonalGroup Q A) : A ≃ᵃ[ℝ] A) x =
      (g : V ≃ₗ[ℝ] V) (x -ᵥ o) +ᵥ o := (rfl)
/-- `linearToAffineOrthogonal Q o g` fixes `o` and lies in `pointStabilizer Q o`. -/
theorem linearToAffineOrthogonal_mem_pointStabilizer (o : A) (g : orthogonalGroup Q) :
    linearToAffineOrthogonal Q o g ∈ pointStabilizer Q o := by
  rw [mem_pointStabilizer_iff, coe_linearToAffineOrthogonal_apply, vsub_self, map_zero, zero_vadd]

variable (Q)
/-- Group isomorphism between `orthogonalGroup Q` and `pointStabilizer Q o`. -/
def orthogonalGroupEquivPointStabilizer (o : A) : orthogonalGroup Q ≃* pointStabilizer Q o where
  toFun g := ⟨linearToAffineOrthogonal Q o g, linearToAffineOrthogonal_mem_pointStabilizer o g⟩
  invFun f := ⟨f.1.1.linear, (mem_affineOrthogonalGroup_iff).mp f.1.2⟩
  left_inv g := Subtype.ext (AffineEquiv.linear_ofLinearEquiv (g : V ≃ₗ[ℝ] V) o o)
  right_inv f := by
    apply Subtype.ext; apply Subtype.ext; apply AffineEquiv.ext; intro x
    rw [coe_linearToAffineOrthogonal_apply]; conv_rhs => rw [← vsub_vadd x o]
    rw [AffineEquiv.map_vadd, mem_pointStabilizer_iff.mp f.2]
  map_mul' g₁ g₂ := Subtype.ext ((linearToAffineOrthogonal Q o).map_mul g₁ g₂)
/-- Definitional formula for `orthogonalGroupEquivPointStabilizer`. -/
theorem orthogonalGroupEquivPointStabilizer_def (o : A) (g : orthogonalGroup Q) :
    ((orthogonalGroupEquivPointStabilizer Q o g : pointStabilizer Q o) :
      affineOrthogonalGroup Q A) = linearToAffineOrthogonal Q o g := (rfl)
variable {Q}
/-- Applying `orthogonalGroupEquivPointStabilizer` yields `linearToAffineOrthogonal`. -/
@[simp] theorem coe_orthogonalGroupEquivPointStabilizer_apply (o : A) (g : orthogonalGroup Q) :
    ((orthogonalGroupEquivPointStabilizer Q o g : pointStabilizer Q o) :
      affineOrthogonalGroup Q A) = linearToAffineOrthogonal Q o g := (rfl)
/-- Inverse of `orthogonalGroupEquivPointStabilizer` extracts the linear part. -/
@[simp] theorem orthogonalGroupEquivPointStabilizer_symm_apply (o : A) (f : pointStabilizer Q o) :
    ((orthogonalGroupEquivPointStabilizer Q o).symm f : V ≃ₗ[ℝ] V) = f.1.1.linear := (rfl)

/-- The translation subgroup and point stabilizer intersect trivially. -/
theorem translationSubgroup_inf_pointStabilizer_eq_bot (o : A) :
    translationSubgroup Q A ⊓ pointStabilizer Q o = ⊥ := by
  rw [eq_bot_iff]; intro f ⟨htrans, hstab⟩; rw [Subgroup.mem_bot]
  apply Subtype.ext; apply AffineEquiv.ext; intro x
  conv_lhs => rw [← vsub_vadd x o]
  rw [AffineEquiv.map_vadd, mem_translationSubgroup_iff.mp htrans,
    LinearEquiv.refl_apply, mem_pointStabilizer_iff.mp hstab, vsub_vadd]; rfl

variable (Q)
/-- Semidirect product isomorphism
`Multiplicative V ⋊[affineOrthogonalAction Q] orthogonalGroup Q ≃* affineOrthogonalGroup Q A`. -/
def affineOrthogonalEquivSemidirect (o : A) :
    Multiplicative V ⋊[affineOrthogonalAction Q] orthogonalGroup Q ≃*
      affineOrthogonalGroup Q A where
  toFun p := ⟨AffineEquiv.ofLinearEquiv (p.right : V ≃ₗ[ℝ] V) o (p.left.toAdd +ᵥ o), by
    rw [mem_affineOrthogonalGroup_iff, AffineEquiv.linear_ofLinearEquiv]; exact p.right.2⟩
  invFun f :=
    ⟨Multiplicative.ofAdd (f.1 o -ᵥ o), ⟨f.1.linear, (mem_affineOrthogonalGroup_iff).mp f.2⟩⟩
  left_inv p := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective; dsimp only
      rw [toAdd_ofAdd, AffineEquiv.ofLinearEquiv_apply, vsub_self, map_zero, zero_vadd, vadd_vsub]
    · exact Subtype.ext (AffineEquiv.linear_ofLinearEquiv (p.right : V ≃ₗ[ℝ] V) o _)
  right_inv f := by
    apply Subtype.ext; apply AffineEquiv.ext; intro x
    change f.1.linear (x -ᵥ o) +ᵥ ((f.1 o -ᵥ o) +ᵥ o) = f.1 x
    rw [vsub_vadd]; conv_rhs => rw [← vsub_vadd x o]
    rw [AffineEquiv.map_vadd]
  map_mul' p₁ p₂ := by
    apply Subtype.ext; apply AffineEquiv.ext; intro x
    change ((p₁.right * p₂.right : orthogonalGroup Q) : V ≃ₗ[ℝ] V) (x -ᵥ o) +ᵥ
        ((p₁.left * affineOrthogonalAction Q p₁.right p₂.left).toAdd +ᵥ o) =
      (p₁.right : V ≃ₗ[ℝ] V)
        (((p₂.right : V ≃ₗ[ℝ] V) (x -ᵥ o) +ᵥ (p₂.left.toAdd +ᵥ o)) -ᵥ o) +ᵥ (p₁.left.toAdd +ᵥ o)
    rw [vadd_vsub_assoc, vadd_vsub, map_add, Subgroup.coe_mul, mul_apply_eq_comp,
      affineOrthogonalAction_apply, toAdd_mul, toAdd_ofAdd, vadd_vadd, vadd_vadd,
      add_assoc ((p₁.right : V ≃ₗ[ℝ] V) ((p₂.right : V ≃ₗ[ℝ] V) (x -ᵥ o))),
      add_comm ((p₁.right : V ≃ₗ[ℝ] V) p₂.left.toAdd) p₁.left.toAdd]
/-- Definitional formula for `affineOrthogonalEquivSemidirect`. -/
theorem affineOrthogonalEquivSemidirect_def (o : A)
    (p : Multiplicative V ⋊[affineOrthogonalAction Q] orthogonalGroup Q) (x : A) :
    ((affineOrthogonalEquivSemidirect Q o p : affineOrthogonalGroup Q A) : A ≃ᵃ[ℝ] A) x =
      (p.right : V ≃ₗ[ℝ] V) (x -ᵥ o) +ᵥ (p.left.toAdd +ᵥ o) := (rfl)
variable {Q}
/-- Under `affineOrthogonalEquivSemidirect`, `inl` maps to `translationToAffineOrthogonal`. -/
@[simp] theorem affineOrthogonalEquivSemidirect_inl (o : A) (t : Multiplicative V) :
    affineOrthogonalEquivSemidirect Q o (SemidirectProduct.inl t) =
      translationToAffineOrthogonal Q A t := by
  apply Subtype.ext; apply AffineEquiv.ext; intro x
  rw [affineOrthogonalEquivSemidirect_def, coe_translationToAffineOrthogonal_apply,
    SemidirectProduct.right_inl, SemidirectProduct.left_inl]
  change (x -ᵥ o) +ᵥ (t.toAdd +ᵥ o) = t.toAdd +ᵥ x
  rw [vadd_vadd, add_comm (x -ᵥ o) t.toAdd, ← vadd_vadd, vsub_vadd]
/-- Under `affineOrthogonalEquivSemidirect`, `inr` maps to `linearToAffineOrthogonal`. -/
@[simp] theorem affineOrthogonalEquivSemidirect_inr (o : A) (g : orthogonalGroup Q) :
    affineOrthogonalEquivSemidirect Q o (SemidirectProduct.inr g) =
      linearToAffineOrthogonal Q o g := by
  apply Subtype.ext; apply AffineEquiv.ext; intro x
  rw [affineOrthogonalEquivSemidirect_def, coe_linearToAffineOrthogonal_apply,
    SemidirectProduct.left_inr, SemidirectProduct.right_inr, toAdd_one, zero_vadd]
/-- Linear component of `(affineOrthogonalEquivSemidirect Q o).symm f`. -/
@[simp] theorem affineOrthogonalEquivSemidirect_symm_right (o : A)
    (f : affineOrthogonalGroup Q A) :
    ((affineOrthogonalEquivSemidirect Q o).symm f).right = affineOrthogonalLinearHom Q A f :=
  (rfl)
/-- Translation component of `(affineOrthogonalEquivSemidirect Q o).symm f`. -/
theorem affineOrthogonalEquivSemidirect_symm_left (o : A) (f : affineOrthogonalGroup Q A) :
    ((affineOrthogonalEquivSemidirect Q o).symm f).left =
      Multiplicative.ofAdd (f.1 o -ᵥ o) := (rfl)
/-- `SemidirectProduct.inl` maps into `translationSubgroup Q A`. -/
theorem affineOrthogonalEquivSemidirect_inl_mem_translationSubgroup (o : A)
    (t : Multiplicative V) :
    affineOrthogonalEquivSemidirect Q o (SemidirectProduct.inl t) ∈ translationSubgroup Q A := by
  rw [affineOrthogonalEquivSemidirect_inl]; exact translationToAffineOrthogonal_mem t
/-- `SemidirectProduct.inr` maps into `pointStabilizer Q o`. -/
theorem affineOrthogonalEquivSemidirect_inr_mem_pointStabilizer (o : A) (g : orthogonalGroup Q) :
    affineOrthogonalEquivSemidirect Q o (SemidirectProduct.inr g) ∈ pointStabilizer Q o := by
  rw [affineOrthogonalEquivSemidirect_inr]; exact linearToAffineOrthogonal_mem_pointStabilizer o g

/-- Conjugating a translation by a linear orthogonal map at `o` yields the transported
translation. -/
theorem linearToAffineOrthogonal_conj_translation (o : A) (g : orthogonalGroup Q)
    (t : Multiplicative V) :
    linearToAffineOrthogonal Q o g * translationToAffineOrthogonal Q A t *
      (linearToAffineOrthogonal Q o g)⁻¹ =
      translationToAffineOrthogonal Q A (affineOrthogonalAction Q g t) := by
  rw [← affineOrthogonalEquivSemidirect_inr o, ← affineOrthogonalEquivSemidirect_inl o,
    ← affineOrthogonalEquivSemidirect_inl o, ← map_inv, ← map_mul, ← map_mul]
  congr 1; apply SemidirectProduct.ext <;> simp

private lemma isDirect_linearToAffineOrthogonal (o : A) {g : orthogonalGroup Q}
    (hg : IsDirect (orthogonalGroup Q) g) :
    IsDirect (affineOrthogonalGroup Q A) (linearToAffineOrthogonal Q o g) := by
  rw [← affineOrthogonalEquivSemidirect_inr o,
    ← isDirect_iff_of_mulEquiv (affineOrthogonalEquivSemidirect Q o)]
  exact semidirectProduct_isDirect_inr hg

private lemma isIndirect_linearToAffineOrthogonal (o : A) {g : orthogonalGroup Q}
    (hg : IsIndirect (orthogonalGroup Q) g) :
    IsIndirect (affineOrthogonalGroup Q A) (linearToAffineOrthogonal Q o g) := by
  rw [← affineOrthogonalEquivSemidirect_inr o,
    ← isIndirect_iff_of_mulEquiv (affineOrthogonalEquivSemidirect Q o)]
  exact semidirectProduct_isIndirect_inr hg

/-- Every translation `inl t` is direct in the semidirect product ((b)). -/
theorem isDirect_semidirect_inl (t : Multiplicative V) :
    IsDirect (Multiplicative V ⋊[affineOrthogonalAction Q] orthogonalGroup Q)
      (SemidirectProduct.inl t) :=
  semidirectProduct_isDirect_inl (isDirect_multiplicative_of_module t)

/-- **Theorem (, semidirect linear factor)**: Reflection products via `inr`
follow parts (a), (b), (c) of . -/
theorem clasonrt_semidirect_inr [FiniteDimensional ℝ V] (hQ : Q.Nondegenerate) (l : List V)
    (hl : ∀ v ∈ l, Q v ≠ 0) :
    (Odd l.length → IsIndirect (Multiplicative V ⋊[affineOrthogonalAction Q] orthogonalGroup Q)
      (SemidirectProduct.inr (reflectionListProd Q l hl))) ∧
    (Even l.length → Even (negReflectionCount Q l) →
      IsDirect (Multiplicative V ⋊[affineOrthogonalAction Q] orthogonalGroup Q)
        (SemidirectProduct.inr (reflectionListProd Q l hl))) ∧
    (Odd (negReflectionCount Q l) →
      IsIndirect (Multiplicative V ⋊[affineOrthogonalAction Q] orthogonalGroup Q)
        (SemidirectProduct.inr (reflectionListProd Q l hl))) :=
  ⟨fun h ↦ semidirectProduct_isIndirect_inr
      (isIndirect_list_prod_reflectionOrthogonal_of_odd Q hQ l hl h),
   fun he hn ↦ semidirectProduct_isDirect_inr
      (isDirect_list_prod_reflectionOrthogonal_of_even_of_even_neg Q l hl he hn),
   fun h ↦ semidirectProduct_isIndirect_inr
      (isIndirect_list_prod_reflectionOrthogonal_of_even_of_odd_neg Q hQ l hl h)⟩

/-- **Theorem (, semidirect left translation)**: Left compositions
`inl t * inr (reflectionListProd Q l hl)` satisfy rules (a), (b), (c). -/
theorem clasonrt_semidirect_inl_mul_inr [FiniteDimensional ℝ V] (hQ : Q.Nondegenerate)
    (t : Multiplicative V) (l : List V) (hl : ∀ v ∈ l, Q v ≠ 0) :
    (Odd l.length → IsIndirect (Multiplicative V ⋊[affineOrthogonalAction Q] orthogonalGroup Q)
      (SemidirectProduct.inl t * SemidirectProduct.inr (reflectionListProd Q l hl))) ∧
    (Even l.length → Even (negReflectionCount Q l) →
      IsDirect (Multiplicative V ⋊[affineOrthogonalAction Q] orthogonalGroup Q)
        (SemidirectProduct.inl t * SemidirectProduct.inr (reflectionListProd Q l hl))) ∧
    (Odd (negReflectionCount Q l) →
      IsIndirect (Multiplicative V ⋊[affineOrthogonalAction Q] orthogonalGroup Q)
        (SemidirectProduct.inl t * SemidirectProduct.inr (reflectionListProd Q l hl))) :=
  ⟨fun h ↦ rule_R2 (isDirect_semidirect_inl t) ((clasonrt_semidirect_inr hQ l hl).1 h),
   fun he hn ↦ rule_R1 (isDirect_semidirect_inl t) ((clasonrt_semidirect_inr hQ l hl).2.1 he hn),
   fun h ↦ rule_R2 (isDirect_semidirect_inl t) ((clasonrt_semidirect_inr hQ l hl).2.2 h)⟩

/-- **Theorem (, semidirect right translation)**: Right compositions
`inr (reflectionListProd Q l hl) * inl t` satisfy rules (a), (b), (c). -/
theorem clasonrt_semidirect_inr_mul_inl [FiniteDimensional ℝ V] (hQ : Q.Nondegenerate)
    (t : Multiplicative V) (l : List V) (hl : ∀ v ∈ l, Q v ≠ 0) :
    (Odd l.length → IsIndirect (Multiplicative V ⋊[affineOrthogonalAction Q] orthogonalGroup Q)
      (SemidirectProduct.inr (reflectionListProd Q l hl) * SemidirectProduct.inl t)) ∧
    (Even l.length → Even (negReflectionCount Q l) →
      IsDirect (Multiplicative V ⋊[affineOrthogonalAction Q] orthogonalGroup Q)
        (SemidirectProduct.inr (reflectionListProd Q l hl) * SemidirectProduct.inl t)) ∧
    (Odd (negReflectionCount Q l) →
      IsIndirect (Multiplicative V ⋊[affineOrthogonalAction Q] orthogonalGroup Q)
        (SemidirectProduct.inr (reflectionListProd Q l hl) * SemidirectProduct.inl t)) :=
  ⟨fun h ↦ rule_R3 ((clasonrt_semidirect_inr hQ l hl).1 h) (isDirect_semidirect_inl t),
   fun he hn ↦ rule_R1 ((clasonrt_semidirect_inr hQ l hl).2.1 he hn) (isDirect_semidirect_inl t),
   fun h ↦ rule_R3 ((clasonrt_semidirect_inr hQ l hl).2.2 h) (isDirect_semidirect_inl t)⟩

/-- **Theorem ((a))**: An odd reflection product acting linearly about
`o : A` is indirect in `affineOrthogonalGroup Q A`. -/
theorem isIndirect_affineOrthogonal_linear_reflectionListProd_of_odd [FiniteDimensional ℝ V]
    (hQ : Q.Nondegenerate) (o : A) (l : List V) (hl : ∀ v ∈ l, Q v ≠ 0) (hodd : Odd l.length) :
    IsIndirect (affineOrthogonalGroup Q A)
      (linearToAffineOrthogonal Q o (reflectionListProd Q l hl)) :=
  isIndirect_linearToAffineOrthogonal o
    (isIndirect_list_prod_reflectionOrthogonal_of_odd Q hQ l hl hodd)

/-- **Theorem ((b))**: An even reflection product with an even number of
negative-norm supporting vectors is direct in `affineOrthogonalGroup Q A`. -/
theorem isDirect_affineOrthogonal_linear_reflectionListProd_of_even_of_even_neg
    (o : A) (l : List V) (hl : ∀ v ∈ l, Q v ≠ 0) (heven_len : Even l.length)
    (heven_neg : Even (negReflectionCount Q l)) :
    IsDirect (affineOrthogonalGroup Q A)
      (linearToAffineOrthogonal Q o (reflectionListProd Q l hl)) :=
  isDirect_linearToAffineOrthogonal o
    (isDirect_list_prod_reflectionOrthogonal_of_even_of_even_neg Q l hl heven_len heven_neg)

/-- **Theorem ((c))**: A reflection product with an odd number of
negative-norm supporting vectors is indirect in `affineOrthogonalGroup Q A`. -/
theorem isIndirect_affineOrthogonal_linear_reflectionListProd_of_even_of_odd_neg
    [FiniteDimensional ℝ V] (hQ : Q.Nondegenerate) (o : A) (l : List V)
    (hl : ∀ v ∈ l, Q v ≠ 0) (hodd_neg : Odd (negReflectionCount Q l)) :
    IsIndirect (affineOrthogonalGroup Q A)
      (linearToAffineOrthogonal Q o (reflectionListProd Q l hl)) :=
  isIndirect_linearToAffineOrthogonal o
    (isIndirect_list_prod_reflectionOrthogonal_of_even_of_odd_neg Q hQ l hl hodd_neg)

/-- **Theorem (, left/right translation compositions)**: Composing a
reflection product on the left or right with a translation preserves rules (a)–(c). -/
theorem clasonrt_affineOrthogonal_translation_comp [FiniteDimensional ℝ V] (hQ : Q.Nondegenerate)
    (o : A) (t : Multiplicative V) (l : List V) (hl : ∀ v ∈ l, Q v ≠ 0) :
    (Odd l.length →
      IsIndirect (affineOrthogonalGroup Q A) (translationToAffineOrthogonal Q A t *
        linearToAffineOrthogonal Q o (reflectionListProd Q l hl)) ∧
      IsIndirect (affineOrthogonalGroup Q A)
        (linearToAffineOrthogonal Q o (reflectionListProd Q l hl) *
          translationToAffineOrthogonal Q A t)) ∧
    (Even l.length → Even (negReflectionCount Q l) →
      IsDirect (affineOrthogonalGroup Q A) (translationToAffineOrthogonal Q A t *
        linearToAffineOrthogonal Q o (reflectionListProd Q l hl)) ∧
      IsDirect (affineOrthogonalGroup Q A)
        (linearToAffineOrthogonal Q o (reflectionListProd Q l hl) *
          translationToAffineOrthogonal Q A t)) ∧
    (Odd (negReflectionCount Q l) →
      IsIndirect (affineOrthogonalGroup Q A) (translationToAffineOrthogonal Q A t *
        linearToAffineOrthogonal Q o (reflectionListProd Q l hl)) ∧
      IsIndirect (affineOrthogonalGroup Q A)
        (linearToAffineOrthogonal Q o (reflectionListProd Q l hl) *
          translationToAffineOrthogonal Q A t)) := by
  have ht := isDirect_translationToAffineOrthogonal (Q := Q) (A := A) t
  have h1 := isIndirect_affineOrthogonal_linear_reflectionListProd_of_odd hQ o l hl
  have h2 := isDirect_affineOrthogonal_linear_reflectionListProd_of_even_of_even_neg o l hl
  have h3 := isIndirect_affineOrthogonal_linear_reflectionListProd_of_even_of_odd_neg hQ o l hl
  exact ⟨fun ho ↦ ⟨rule_R2 ht (h1 ho), rule_R3 (h1 ho) ht⟩,
    fun he hn ↦ ⟨rule_R1 ht (h2 he hn), rule_R1 (h2 he hn) ht⟩,
    fun hn ↦ ⟨rule_R2 ht (h3 hn), rule_R3 (h3 hn) ht⟩⟩

/-- Every element of `affineOrthogonalGroup Q A` factors as `translation * linear reflections`. -/
theorem exists_translation_mul_reflectionListProd_eq [FiniteDimensional ℝ V]
    (hQ : Q.Nondegenerate) (o : A) (f : affineOrthogonalGroup Q A) :
    ∃ (t : Multiplicative V) (l : List V) (hl : ∀ v ∈ l, Q v ≠ 0),
      translationToAffineOrthogonal Q A t *
        linearToAffineOrthogonal Q o (reflectionListProd Q l hl) = f := by
  let p := (affineOrthogonalEquivSemidirect Q o).symm f
  obtain ⟨l, hl, hprod⟩ := exists_reflectionListProd_eq Q hQ p.right
  refine ⟨p.left, l, hl, ?_⟩
  rw [← affineOrthogonalEquivSemidirect_inl o p.left,
    ← affineOrthogonalEquivSemidirect_inr o (reflectionListProd Q l hl), ← map_mul,
    hprod, SemidirectProduct.inl_left_mul_inr_right]
  exact (affineOrthogonalEquivSemidirect Q o).apply_symm_apply f

/-- Every element of `affineOrthogonalGroup Q A` factors as `linear reflections * translation`. -/
theorem exists_reflectionListProd_mul_translation_eq [FiniteDimensional ℝ V]
    (hQ : Q.Nondegenerate) (o : A) (f : affineOrthogonalGroup Q A) :
    ∃ (t : Multiplicative V) (l : List V) (hl : ∀ v ∈ l, Q v ≠ 0),
      linearToAffineOrthogonal Q o (reflectionListProd Q l hl) *
        translationToAffineOrthogonal Q A t = f := by
  let p := (affineOrthogonalEquivSemidirect Q o).symm f
  obtain ⟨l, hl, hprod⟩ := exists_reflectionListProd_eq Q hQ p.right
  refine ⟨(affineOrthogonalAction Q p.right)⁻¹ p.left, l, hl, ?_⟩
  rw [← affineOrthogonalEquivSemidirect_inl o ((affineOrthogonalAction Q p.right)⁻¹ p.left),
    ← affineOrthogonalEquivSemidirect_inr o (reflectionListProd Q l hl), ← map_mul, hprod]
  have hcomm : SemidirectProduct.inr p.right *
      SemidirectProduct.inl ((affineOrthogonalAction Q p.right)⁻¹ p.left) = p := by
    apply SemidirectProduct.ext <;> simp
  rw [hcomm]; exact (affineOrthogonalEquivSemidirect Q o).apply_symm_apply f

/-- An affine orthogonal isometry `f` is direct iff its linear part is direct in
`orthogonalGroup Q`. -/
theorem isDirect_affineOrthogonalGroup_iff_linear (Q : QuadraticForm ℝ V)
    (f : affineOrthogonalGroup Q A) :
    IsDirect (affineOrthogonalGroup Q A) f ↔
      IsDirect (orthogonalGroup Q) (affineOrthogonalLinearHom Q A f) := by
  refine ⟨isDirect_map (affineOrthogonalLinearHom Q A), fun hlin ↦ ?_⟩
  let o : A := Classical.arbitrary A
  let p := (affineOrthogonalEquivSemidirect Q o).symm f
  have hp : IsDirect (Multiplicative V ⋊[affineOrthogonalAction Q] orthogonalGroup Q) p := by
    rw [← SemidirectProduct.inl_left_mul_inr_right p]
    exact rule_R1 (isDirect_semidirect_inl p.left)
      (semidirectProduct_isDirect_inr (by simpa [p] using hlin))
  rw [isDirect_iff_of_mulEquiv (affineOrthogonalEquivSemidirect Q o)] at hp; simpa [p] using hp

/-- **Complete affine orthogonal classification**: `f` is direct iff
`det f.linear = 1` and `orthogonalSpinorNorm f.linear = 1`. -/
theorem isDirect_affineOrthogonalGroup_iff [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) (hQ : Q.Nondegenerate) (f : affineOrthogonalGroup Q A) :
    IsDirect (affineOrthogonalGroup Q A) f ↔
      LinearEquiv.det f.1.linear = 1 ∧
        orthogonalSpinorNorm Q hQ (affineOrthogonalLinearHom Q A f) = 1 := by
  rw [isDirect_affineOrthogonalGroup_iff_linear, isDirect_orthogonalGroup_iff Q hQ]; rfl

section SignatureBridge

variable {V₁ V₂ A₁ A₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
  [AddTorsor V₁ A₁] [AddTorsor V₂ A₂] {Q₁ : QuadraticForm ℝ V₁} {Q₂ : QuadraticForm ℝ V₂}

/-- Conjugating `affineOrthogonalGroup Q₁ A₁` to `affineOrthogonalGroup Q₂ A₂` along
`e : Q₁.IsometryEquiv Q₂` and base points `o₁ : A₁`, `o₂ : A₂`. -/
def affineOrthogonalGroupCongrOfIsometryEquiv (e : Q₁.IsometryEquiv Q₂) (o₁ : A₁) (o₂ : A₂) :
    affineOrthogonalGroup Q₁ A₁ ≃* affineOrthogonalGroup Q₂ A₂ :=
  let φ : A₁ ≃ᵃ[ℝ] A₂ :=
    ((AffineEquiv.vaddConst ℝ o₁).symm.trans e.toLinearEquiv.toAffineEquiv).trans
      (AffineEquiv.vaddConst ℝ o₂)
  { toFun := fun f ↦ ⟨φ.symm.trans (f.1.trans φ), by
      rw [mem_affineOrthogonalGroup_iff, mem_orthogonalGroup_iff]; intro v
      change Q₂ (e (f.1.linear (e.symm v))) = Q₂ v
      rw [e.map_app, (mem_orthogonalGroup_iff).mp ((mem_affineOrthogonalGroup_iff).mp f.2),
        e.symm.map_app]⟩
    invFun := fun g ↦ ⟨φ.trans (g.1.trans φ.symm), by
      rw [mem_affineOrthogonalGroup_iff, mem_orthogonalGroup_iff]; intro v
      change Q₁ (e.symm (g.1.linear (e v))) = Q₁ v
      rw [e.symm.map_app, (mem_orthogonalGroup_iff).mp ((mem_affineOrthogonalGroup_iff).mp g.2),
        e.map_app]⟩
    left_inv := fun _ ↦ Subtype.ext (AffineEquiv.ext fun x ↦ by
      simp only [AffineEquiv.trans_apply, AffineEquiv.symm_apply_apply])
    right_inv := fun _ ↦ Subtype.ext (AffineEquiv.ext fun x ↦ by
      simp only [AffineEquiv.trans_apply, AffineEquiv.apply_symm_apply])
    map_mul' := fun f g ↦ by
      apply Subtype.ext; apply AffineEquiv.ext; intro x
      change φ (f.1 (g.1 (φ.symm x))) = φ (f.1 (φ.symm (φ (g.1 (φ.symm x)))))
      rw [AffineEquiv.symm_apply_apply] }
/-- Definitional action of `affineOrthogonalGroupCongrOfIsometryEquiv`. -/
theorem affineOrthogonalGroupCongrOfIsometryEquiv_def (e : Q₁.IsometryEquiv Q₂)
    (o₁ : A₁) (o₂ : A₂) (f : affineOrthogonalGroup Q₁ A₁) (x : A₂) :
    ((affineOrthogonalGroupCongrOfIsometryEquiv e o₁ o₂ f : affineOrthogonalGroup Q₂ A₂) :
      A₂ ≃ᵃ[ℝ] A₂) x = e (f.1 (e.symm (x -ᵥ o₂) +ᵥ o₁) -ᵥ o₁) +ᵥ o₂ := (rfl)
/-- Action of `affineOrthogonalGroupCongrOfIsometryEquiv` on points of `A₂`. -/
@[simp] theorem coe_affineOrthogonalGroupCongrOfIsometryEquiv_apply (e : Q₁.IsometryEquiv Q₂)
    (o₁ : A₁) (o₂ : A₂) (f : affineOrthogonalGroup Q₁ A₁) (x : A₂) :
    ((affineOrthogonalGroupCongrOfIsometryEquiv e o₁ o₂ f : affineOrthogonalGroup Q₂ A₂) :
      A₂ ≃ᵃ[ℝ] A₂) x = e (f.1 (e.symm (x -ᵥ o₂) +ᵥ o₁) -ᵥ o₁) +ᵥ o₂ := (rfl)
/-- Linear part of `affineOrthogonalGroupCongrOfIsometryEquiv` matches
`e.orthogonalGroupCongr`. -/
theorem affineOrthogonalLinearHom_congrOfIsometryEquiv (e : Q₁.IsometryEquiv Q₂)
    (o₁ : A₁) (o₂ : A₂) (f : affineOrthogonalGroup Q₁ A₁) :
    affineOrthogonalLinearHom Q₂ A₂ (affineOrthogonalGroupCongrOfIsometryEquiv e o₁ o₂ f) =
      e.orthogonalGroupCongr (affineOrthogonalLinearHom Q₁ A₁ f) := by
  apply Subtype.ext; apply LinearEquiv.ext; intro v
  rw [coe_affineOrthogonalLinearHom_apply,
    QuadraticMap.IsometryEquiv.coe_orthogonalGroupCongr_apply]; rfl
/-- Any finite-dimensional nondegenerate `(V₁, Q₁)` of signature `(p, q)` has affine orthogonal
group isomorphic to that of `QuadraticForm.realSignatureForm p q`. -/
theorem nonempty_affineOrthogonalGroup_mulEquiv_realSignatureForm [FiniteDimensional ℝ V₁]
    (hQ₁ : Q₁.Nondegenerate) (p q : ℕ) (hp : sigPos Q₁ = p) (hq : sigNeg Q₁ = q) :
    Nonempty (affineOrthogonalGroup Q₁ A₁ ≃*
      affineOrthogonalGroup (QuadraticForm.realSignatureForm p q) (Fin p ⊕ Fin q → ℝ)) := by
  obtain ⟨e⟩ :=
    (QuadraticForm.equivalent_realSignatureForm_iff_sigPos_eq_and_sigNeg_eq hQ₁ p q).mpr ⟨hp, hq⟩
  exact ⟨affineOrthogonalGroupCongrOfIsometryEquiv e (Classical.arbitrary A₁) 0⟩
/-- Directness is preserved and reflected under transporting to `realSignatureForm p q`. -/
theorem isDirect_affineOrthogonalGroup_iff_of_isometryEquiv_realSignatureForm
    {p q : ℕ} (e : Q₁.IsometryEquiv (QuadraticForm.realSignatureForm p q))
    (o₁ : A₁) (f : affineOrthogonalGroup Q₁ A₁) :
    IsDirect (affineOrthogonalGroup Q₁ A₁) f ↔
      IsDirect (affineOrthogonalGroup (QuadraticForm.realSignatureForm p q) (Fin p ⊕ Fin q → ℝ))
        (affineOrthogonalGroupCongrOfIsometryEquiv e o₁ 0 f) :=
  isDirect_iff_of_mulEquiv (affineOrthogonalGroupCongrOfIsometryEquiv e o₁ 0) f

end SignatureBridge

end AffineSemidirectAndClassification

section EuclideanSpecialization

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- For positive-definite `Q`, `negReflectionCount Q l = 0`. -/
theorem negReflectionCount_eq_zero_of_posDef {Q : QuadraticForm ℝ V} (hQ : Q.PosDef)
    (l : List V) : negReflectionCount Q l = 0 := by
  induction l with
  | nil => exact negReflectionCount_nil Q
  | cons v vs ih =>
    rw [negReflectionCount_cons, ih, add_zero]
    have hnot : ¬ Q v < 0 := not_lt.mpr (hQ.nonneg v); simp [hnot]

/-- For positive-definite `Q`, an element of `orthogonalGroup Q` is direct iff `det g = 1`. -/
theorem isDirect_orthogonalGroup_iff_det_eq_one_of_posDef [FiniteDimensional ℝ V]
    {Q : QuadraticForm ℝ V} (hQ : Q.PosDef) (g : orthogonalGroup Q) :
    IsDirect (orthogonalGroup Q) g ↔ LinearEquiv.det (g : V ≃ₗ[ℝ] V) = 1 := by
  rw [isDirect_orthogonalGroup_iff Q hQ.anisotropic.nondegenerate g,
    orthogonalSpinorNorm_eq_one_of_posDef Q hQ]; simp

private lemma det_eq_one_or_neg_one_of_orthogonalGroup [FiniteDimensional ℝ V]
    {Q : QuadraticForm ℝ V} (hQ : Q.Nondegenerate) (g : orthogonalGroup Q) :
    LinearEquiv.det (g : V ≃ₗ[ℝ] V) = 1 ∨ LinearEquiv.det (g : V ≃ₗ[ℝ] V) = -1 := by
  have hsep : Q.polarBilin.SeparatingLeft := LinearMap.separatingLeft_iff_ker_eq_bot.mpr
    (by rw [← QuadraticMap.radical_eq_ker_polarBilin, hQ.radical_eq_bot])
  have hsq : (LinearEquiv.det (g : V ≃ₗ[ℝ] V) : ℝ) ^ 2 = 1 := by
    simpa [orthogonalDet_apply, _root_.pow_two] using congrArg Units.val (orthogonalDet_sq hsep g)
  rcases sq_eq_one_iff.mp hsq with h1 | hneg
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext hneg)

/-- For positive-definite `Q`, an element of `orthogonalGroup Q` is indirect iff `det g = -1`. -/
theorem isIndirect_orthogonalGroup_iff_det_eq_neg_one_of_posDef [FiniteDimensional ℝ V]
    {Q : QuadraticForm ℝ V} (hQ : Q.PosDef) (g : orthogonalGroup Q) :
    IsIndirect (orthogonalGroup Q) g ↔ LinearEquiv.det (g : V ≃ₗ[ℝ] V) = -1 := by
  rw [isIndirect_iff_not_isDirect, isDirect_orthogonalGroup_iff_det_eq_one_of_posDef hQ]
  rcases det_eq_one_or_neg_one_of_orthogonalGroup hQ.anisotropic.nondegenerate g with h1 | hneg
  · simp [h1, show (1 : ℝˣ) ≠ -1 by intro h; have := congrArg Units.val h; norm_num at this]
  · simp [hneg, show (-1 : ℝˣ) ≠ 1 by intro h; have := congrArg Units.val h; norm_num at this]

/-- For positive-definite `Q`, the product of two indirect elements of `orthogonalGroup Q` is
direct. -/
theorem isDirect_mul_of_isIndirect_of_posDef [FiniteDimensional ℝ V]
    {Q : QuadraticForm ℝ V} (hQ : Q.PosDef) {g h : orthogonalGroup Q}
    (hg : IsIndirect (orthogonalGroup Q) g) (hh : IsIndirect (orthogonalGroup Q) h) :
    IsDirect (orthogonalGroup Q) (g * h) := by
  rw [isDirect_orthogonalGroup_iff_det_eq_one_of_posDef hQ, Subgroup.coe_mul, map_mul,
    (isIndirect_orthogonalGroup_iff_det_eq_neg_one_of_posDef hQ g).mp hg,
    (isIndirect_orthogonalGroup_iff_det_eq_neg_one_of_posDef hQ h).mp hh]
  ext; norm_num

/-- For positive-definite `Q`, `f ∈ affineOrthogonalGroup Q A` is direct iff
`det f.linear = 1`. -/
theorem isDirect_affineOrthogonalGroup_iff_det_eq_one_of_posDef [FiniteDimensional ℝ V]
    {Q : QuadraticForm ℝ V} (hQ : Q.PosDef) {A : Type*} [AddTorsor V A]
    (f : affineOrthogonalGroup Q A) :
    IsDirect (affineOrthogonalGroup Q A) f ↔ LinearEquiv.det f.1.linear = 1 := by
  rw [isDirect_affineOrthogonalGroup_iff_linear,
    isDirect_orthogonalGroup_iff_det_eq_one_of_posDef hQ]; rfl

/-- For positive-definite `Q`, `f ∈ affineOrthogonalGroup Q A` is indirect iff
`det f.linear = -1`. -/
theorem isIndirect_affineOrthogonalGroup_iff_det_eq_neg_one_of_posDef [FiniteDimensional ℝ V]
    {Q : QuadraticForm ℝ V} (hQ : Q.PosDef) {A : Type*} [AddTorsor V A]
    (f : affineOrthogonalGroup Q A) :
    IsIndirect (affineOrthogonalGroup Q A) f ↔ LinearEquiv.det f.1.linear = -1 := by
  rw [isIndirect_iff_not_isDirect, isDirect_affineOrthogonalGroup_iff_det_eq_one_of_posDef hQ]
  have hiff := isIndirect_orthogonalGroup_iff_det_eq_neg_one_of_posDef hQ
    (affineOrthogonalLinearHom Q A f)
  rwa [isIndirect_iff_not_isDirect, isDirect_orthogonalGroup_iff_det_eq_one_of_posDef hQ] at hiff

/-- For positive-definite `Q`, the product of two indirect elements of
`affineOrthogonalGroup Q A` is direct. -/
theorem isDirect_affineOrthogonalGroup_mul_of_isIndirect_of_posDef [FiniteDimensional ℝ V]
    {Q : QuadraticForm ℝ V} (hQ : Q.PosDef) {A : Type*} [AddTorsor V A]
    {f g : affineOrthogonalGroup Q A} (hf : IsIndirect (affineOrthogonalGroup Q A) f)
    (hg : IsIndirect (affineOrthogonalGroup Q A) g) :
    IsDirect (affineOrthogonalGroup Q A) (f * g) := by
  rw [isDirect_affineOrthogonalGroup_iff_linear, map_mul]
  exact isDirect_mul_of_isIndirect_of_posDef hQ
    (by rwa [isIndirect_iff_not_isDirect, ← isDirect_affineOrthogonalGroup_iff_linear])
    (by rwa [isIndirect_iff_not_isDirect, ← isDirect_affineOrthogonalGroup_iff_linear])

section RealInnerProductIsometries

variable (E P : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Group isomorphism `(P ≃ᵃⁱ[ℝ] P) ≃* affineOrthogonalGroup (QuadraticForm.ofRealInner E) P`. -/
def affineIsometryEquivMulEquivAffineOrthogonal [PseudoMetricSpace P] [NormedAddTorsor E P] :
    (P ≃ᵃⁱ[ℝ] P) ≃* affineOrthogonalGroup (QuadraticForm.ofRealInner E) P where
  toFun f := ⟨f.toAffineEquiv, by
    rw [mem_affineOrthogonalGroup_iff, mem_orthogonalGroup_iff]; intro v
    rw [QuadraticForm.ofRealInner_eq_norm_sq, QuadraticForm.ofRealInner_eq_norm_sq]
    change ‖f.linear v‖ ^ 2 = ‖v‖ ^ 2; rw [f.norm_map]⟩
  invFun f :=
    { f.1 with
      norm_map := fun v ↦ by
        have hq := (mem_orthogonalGroup_iff).mp ((mem_affineOrthogonalGroup_iff).mp f.2) v
        rw [QuadraticForm.ofRealInner_eq_norm_sq, QuadraticForm.ofRealInner_eq_norm_sq] at hq
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq }
  left_inv _ := AffineIsometryEquiv.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext (AffineEquiv.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (AffineEquiv.ext fun _ ↦ rfl)
/-- Definitional formula for `affineIsometryEquivMulEquivAffineOrthogonal`. -/
theorem affineIsometryEquivMulEquivAffineOrthogonal_def [PseudoMetricSpace P]
    [NormedAddTorsor E P] (f : P ≃ᵃⁱ[ℝ] P) :
    ((affineIsometryEquivMulEquivAffineOrthogonal E P f :
      affineOrthogonalGroup (QuadraticForm.ofRealInner E) P) : P ≃ᵃ[ℝ] P) = f.toAffineEquiv :=
  (rfl)
variable {E P}
/-- Underlying affine equivalence of `affineIsometryEquivMulEquivAffineOrthogonal E P f`. -/
@[simp] theorem coe_affineIsometryEquivMulEquivAffineOrthogonal [PseudoMetricSpace P]
    [NormedAddTorsor E P] (f : P ≃ᵃⁱ[ℝ] P) :
    ((affineIsometryEquivMulEquivAffineOrthogonal E P f :
      affineOrthogonalGroup (QuadraticForm.ofRealInner E) P) : P ≃ᵃ[ℝ] P) = f.toAffineEquiv :=
  (rfl)
/-- Underlying affine equivalence of
`(affineIsometryEquivMulEquivAffineOrthogonal E P).symm g`. -/
@[simp] theorem coe_affineIsometryEquivMulEquivAffineOrthogonal_symm [PseudoMetricSpace P]
    [NormedAddTorsor E P] (g : affineOrthogonalGroup (QuadraticForm.ofRealInner E) P) :
    ((affineIsometryEquivMulEquivAffineOrthogonal E P).symm g).toAffineEquiv = g.1 := (rfl)

variable (E P)
/-- Group isomorphism `(P ≃ᵢ P) ≃* (P ≃ᵃⁱ[ℝ] P)` via the Mazur–Ulam theorem. -/
noncomputable def isometryEquivMulEquivAffineIsometryEquiv [MetricSpace P] [NormedAddTorsor E P] :
    (P ≃ᵢ P) ≃* (P ≃ᵃⁱ[ℝ] P) where
  toFun := IsometryEquiv.toRealAffineIsometryEquiv
  invFun := AffineIsometryEquiv.toIsometryEquiv
  left_inv f := f.coe_toRealAffineIsometryEquiv
  right_inv _ := AffineIsometryEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := AffineIsometryEquiv.ext fun _ ↦ rfl
/-- Definitional formula for `isometryEquivMulEquivAffineIsometryEquiv`. -/
theorem isometryEquivMulEquivAffineIsometryEquiv_def [MetricSpace P] [NormedAddTorsor E P]
    (f : P ≃ᵢ P) :
    isometryEquivMulEquivAffineIsometryEquiv E P f = f.toRealAffineIsometryEquiv := (rfl)
variable {E P}
/-- Underlying map of `isometryEquivMulEquivAffineIsometryEquiv E P f` is `f`. -/
@[simp] theorem coe_isometryEquivMulEquivAffineIsometryEquiv [MetricSpace P] [NormedAddTorsor E P]
    (f : P ≃ᵢ P) (x : P) : isometryEquivMulEquivAffineIsometryEquiv E P f x = f x := (rfl)
/-- Underlying map of `(isometryEquivMulEquivAffineIsometryEquiv E P).symm g` is `g`. -/
@[simp] theorem coe_isometryEquivMulEquivAffineIsometryEquiv_symm [MetricSpace P]
    [NormedAddTorsor E P] (g : P ≃ᵃⁱ[ℝ] P) (x : P) :
    (isometryEquivMulEquivAffineIsometryEquiv E P).symm g x = g x := (rfl)

/-- An affine isometry equivalence on a finite-dimensional Euclidean affine space is direct iff
`det f.linear = 1`. -/
theorem isDirect_affineIsometryEquiv_iff_det_eq_one [FiniteDimensional ℝ E]
    [PseudoMetricSpace P] [NormedAddTorsor E P] (f : P ≃ᵃⁱ[ℝ] P) :
    IsDirect (P ≃ᵃⁱ[ℝ] P) f ↔ LinearEquiv.det f.linear = 1 := by
  rw [isDirect_iff_of_mulEquiv (affineIsometryEquivMulEquivAffineOrthogonal E P),
    isDirect_affineOrthogonalGroup_iff_det_eq_one_of_posDef
      (QuadraticForm.posDef_ofRealInner (V := E)),
    coe_affineIsometryEquivMulEquivAffineOrthogonal]

/-- A metric isometry equivalence on a finite-dimensional Euclidean affine space is direct iff
`det f.toRealAffineIsometryEquiv.linear = 1`. -/
theorem isDirect_isometryEquiv_iff_det_eq_one [FiniteDimensional ℝ E]
    [MetricSpace P] [NormedAddTorsor E P] (f : P ≃ᵢ P) :
    IsDirect (P ≃ᵢ P) f ↔ LinearEquiv.det f.toRealAffineIsometryEquiv.linear = 1 := by
  rw [isDirect_iff_of_mulEquiv (isometryEquivMulEquivAffineIsometryEquiv E P),
    isDirect_affineIsometryEquiv_iff_det_eq_one, isometryEquivMulEquivAffineIsometryEquiv_def]

/-- **Corollary ( for `P ≃ᵃⁱ[ℝ] P`)**: Product of two indirect affine
isometries of a finite-dimensional Euclidean affine space is direct. -/
theorem cor_CLASONRTE_affineIsometryEquiv [FiniteDimensional ℝ E]
    [PseudoMetricSpace P] [NormedAddTorsor E P] {f g : P ≃ᵃⁱ[ℝ] P}
    (hf : IsIndirect (P ≃ᵃⁱ[ℝ] P) f) (hg : IsIndirect (P ≃ᵃⁱ[ℝ] P) g) :
    IsDirect (P ≃ᵃⁱ[ℝ] P) (f * g) := by
  rw [isDirect_iff_of_mulEquiv (affineIsometryEquivMulEquivAffineOrthogonal E P), map_mul]
  rw [isIndirect_iff_of_mulEquiv (affineIsometryEquivMulEquivAffineOrthogonal E P)] at hf hg
  exact isDirect_affineOrthogonalGroup_mul_of_isIndirect_of_posDef
    (QuadraticForm.posDef_ofRealInner (V := E)) hf hg

/-- **Corollary ( for `P ≃ᵢ P`)**: Product of two indirect metric
isometries of a finite-dimensional Euclidean affine space is direct. -/
theorem cor_CLASONRTE_isometryEquiv [FiniteDimensional ℝ E]
    [MetricSpace P] [NormedAddTorsor E P] {f g : P ≃ᵢ P}
    (hf : IsIndirect (P ≃ᵢ P) f) (hg : IsIndirect (P ≃ᵢ P) g) : IsDirect (P ≃ᵢ P) (f * g) := by
  rw [isDirect_iff_of_mulEquiv (isometryEquivMulEquivAffineIsometryEquiv E P), map_mul]
  rw [isIndirect_iff_of_mulEquiv (isometryEquivMulEquivAffineIsometryEquiv E P)] at hf hg
  exact cor_CLASONRTE_affineIsometryEquiv hf hg

/-- **Corollary ( on `EuclideanSpace ℝ (Fin n)`)**: Product of two
indirect affine isometries is direct. -/
theorem cor_CLASONRTE_euclideanSpace_affineIsometryEquiv (n : ℕ)
    {f g : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hf : IsIndirect (EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) f)
    (hg : IsIndirect (EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) g) :
    IsDirect (EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) (f * g) :=
  cor_CLASONRTE_affineIsometryEquiv hf hg

/-- **Corollary ( on `EuclideanSpace ℝ (Fin n)`)**: Product of two
indirect metric isometries is direct. -/
theorem cor_CLASONRTE_euclideanSpace_isometryEquiv (n : ℕ)
    {f g : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)}
    (hf : IsIndirect (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) f)
    (hg : IsIndirect (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) g) :
    IsDirect (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) (f * g) :=
  cor_CLASONRTE_isometryEquiv hf hg

end RealInnerProductIsometries

end EuclideanSpecialization

section LorentzMinkowskiAndPoincare

/-- Four-dimensional Minkowski spacetime in the `(+, -, -, -)` signature convention. -/
abbrev Minkowski13 : Type := Fin 1 ⊕ Fin 3 → ℝ
/-- The Minkowski quadratic form of signature `(1, 3)` on `Minkowski13`. -/
noncomputable def minkowskiForm13 : QuadraticForm ℝ Minkowski13 :=
  QuadraticForm.realSignatureForm 1 3
/-- Definitional formula for `minkowskiForm13`. -/
theorem minkowskiForm13_def : minkowskiForm13 = QuadraticForm.realSignatureForm 1 3 := (rfl)
/-- Coordinate evaluation of `minkowskiForm13`. -/
@[simp] theorem minkowskiForm13_apply (x : Minkowski13) :
    minkowskiForm13 x = x (Sum.inl 0) ^ 2 - ∑ j : Fin 3, x (Sum.inr j) ^ 2 := by
  rw [minkowskiForm13_def, QuadraticForm.realSignatureForm_apply, Fin.sum_univ_one]
/-- `minkowskiForm13` is nondegenerate. -/
theorem nondegenerate_minkowskiForm13 : minkowskiForm13.Nondegenerate :=
  QuadraticForm.nondegenerate_realSignatureForm 1 3
/-- The Lorentz group `O(1, 3)` of `Minkowski13`. -/
abbrev LorentzGroup13 : Type := orthogonalGroup minkowskiForm13
/-- The Poincaré group `ℝ^{1,3} ⋊ O(1, 3)` of `Minkowski13`. -/
abbrev PoincareGroup13 : Type := affineOrthogonalGroup minkowskiForm13 Minkowski13

/-- Four-dimensional Minkowski spacetime in the `(+, +, +, -)` signature convention. -/
abbrev Minkowski31 : Type := Fin 3 ⊕ Fin 1 → ℝ
/-- The Minkowski quadratic form of signature `(3, 1)` on `Minkowski31`. -/
noncomputable def minkowskiForm31 : QuadraticForm ℝ Minkowski31 :=
  QuadraticForm.realSignatureForm 3 1
/-- Definitional formula for `minkowskiForm31`. -/
theorem minkowskiForm31_def : minkowskiForm31 = QuadraticForm.realSignatureForm 3 1 := (rfl)
/-- Coordinate evaluation of `minkowskiForm31`. -/
@[simp] theorem minkowskiForm31_apply (x : Minkowski31) :
    minkowskiForm31 x = (∑ i : Fin 3, x (Sum.inl i) ^ 2) - x (Sum.inr 0) ^ 2 := by
  rw [minkowskiForm31_def, QuadraticForm.realSignatureForm_apply, Fin.sum_univ_one]
/-- `minkowskiForm31` is nondegenerate. -/
theorem nondegenerate_minkowskiForm31 : minkowskiForm31.Nondegenerate :=
  QuadraticForm.nondegenerate_realSignatureForm 3 1
/-- The Lorentz group `O(3, 1)` of `Minkowski31`. -/
abbrev LorentzGroup31 : Type := orthogonalGroup minkowskiForm31
/-- The Poincaré group `ℝ^{3,1} ⋊ O(3, 1)` of `Minkowski31`. -/
abbrev PoincareGroup31 : Type := affineOrthogonalGroup minkowskiForm31 Minkowski31

/-- Coordinate-reordering linear equivalence `Minkowski13 ≃ₗ[ℝ] Minkowski31`. -/
def minkowski13To31LinearEquiv : Minkowski13 ≃ₗ[ℝ] Minkowski31 :=
  LinearEquiv.funCongrLeft ℝ ℝ (Equiv.sumComm (Fin 3) (Fin 1))
/-- Definitional formula for `minkowski13To31LinearEquiv`. -/
theorem minkowski13To31LinearEquiv_def : minkowski13To31LinearEquiv =
    LinearEquiv.funCongrLeft ℝ ℝ (Equiv.sumComm (Fin 3) (Fin 1)) := (rfl)
/-- Evaluation of `minkowski13To31LinearEquiv` on coordinates. -/
@[simp] theorem minkowski13To31LinearEquiv_apply (x : Minkowski13) (s : Fin 3 ⊕ Fin 1) :
    minkowski13To31LinearEquiv x s = x s.swap := (rfl)
/-- Evaluation of `minkowski13To31LinearEquiv.symm` on coordinates. -/
@[simp] theorem minkowski13To31LinearEquiv_symm_apply (y : Minkowski31) (s : Fin 1 ⊕ Fin 3) :
    minkowski13To31LinearEquiv.symm y s = y s.swap := (rfl)
/-- Reordering `(1, 3)` to `(3, 1)` negates the Minkowski quadratic form. -/
theorem minkowskiForm31_minkowski13To31LinearEquiv (x : Minkowski13) :
    minkowskiForm31 (minkowski13To31LinearEquiv x) = -minkowskiForm13 x := by
  rw [minkowskiForm31_apply, minkowskiForm13_apply]; simp [neg_sub]

/-- Group isomorphism `LorentzGroup13 ≃* LorentzGroup31`. -/
def lorentz13MulEquivLorentz31 : LorentzGroup13 ≃* LorentzGroup31 where
  toFun g := ⟨minkowski13To31LinearEquiv.symm.trans (g.1.trans minkowski13To31LinearEquiv), by
    rw [mem_orthogonalGroup_iff]; intro y
    change minkowskiForm31
        (minkowski13To31LinearEquiv (g.1 (minkowski13To31LinearEquiv.symm y))) = minkowskiForm31 y
    rw [minkowskiForm31_minkowski13To31LinearEquiv, (mem_orthogonalGroup_iff).mp g.2,
      ← minkowskiForm31_minkowski13To31LinearEquiv, LinearEquiv.apply_symm_apply]⟩
  invFun h := ⟨minkowski13To31LinearEquiv.trans (h.1.trans minkowski13To31LinearEquiv.symm), by
    rw [mem_orthogonalGroup_iff]; intro x
    have h1 := minkowskiForm31_minkowski13To31LinearEquiv
      (minkowski13To31LinearEquiv.symm (h.1 (minkowski13To31LinearEquiv x)))
    rw [LinearEquiv.apply_symm_apply, (mem_orthogonalGroup_iff).mp h.2,
      minkowskiForm31_minkowski13To31LinearEquiv] at h1
    exact neg_inj.mp h1.symm⟩
  left_inv _ := by apply Subtype.ext; apply LinearEquiv.ext; intro x; simp
  right_inv _ := by apply Subtype.ext; apply LinearEquiv.ext; intro y; simp
  map_mul' _ _ := by apply Subtype.ext; apply LinearEquiv.ext; intro y; simp
/-- Definitional formula for `lorentz13MulEquivLorentz31`. -/
theorem lorentz13MulEquivLorentz31_def (g : LorentzGroup13) (y : Minkowski31) :
    ((lorentz13MulEquivLorentz31 g : LorentzGroup31) : Minkowski31 ≃ₗ[ℝ] Minkowski31) y =
      minkowski13To31LinearEquiv
        ((g : Minkowski13 ≃ₗ[ℝ] Minkowski13) (minkowski13To31LinearEquiv.symm y)) := (rfl)
/-- Pointwise evaluation of `lorentz13MulEquivLorentz31`. -/
@[simp] theorem coe_lorentz13MulEquivLorentz31_apply (g : LorentzGroup13) (y : Minkowski31) :
    ((lorentz13MulEquivLorentz31 g : LorentzGroup31) : Minkowski31 ≃ₗ[ℝ] Minkowski31) y =
      minkowski13To31LinearEquiv
        ((g : Minkowski13 ≃ₗ[ℝ] Minkowski13) (minkowski13To31LinearEquiv.symm y)) := (rfl)
/-- Pointwise evaluation of `lorentz13MulEquivLorentz31.symm`. -/
@[simp] theorem coe_lorentz13MulEquivLorentz31_symm_apply (h : LorentzGroup31) (x : Minkowski13) :
    ((lorentz13MulEquivLorentz31.symm h : LorentzGroup13) : Minkowski13 ≃ₗ[ℝ] Minkowski13) x =
      minkowski13To31LinearEquiv.symm
        ((h : Minkowski31 ≃ₗ[ℝ] Minkowski31) (minkowski13To31LinearEquiv x)) := (rfl)
/-- Directness is preserved and reflected under `lorentz13MulEquivLorentz31`. -/
theorem isDirect_lorentz13_iff_lorentz31 (g : LorentzGroup13) :
    IsDirect LorentzGroup13 g ↔ IsDirect LorentzGroup31 (lorentz13MulEquivLorentz31 g) :=
  isDirect_iff_of_mulEquiv lorentz13MulEquivLorentz31 g

/-- Group isomorphism `PoincareGroup13 ≃* PoincareGroup31`. -/
def poincare13MulEquivPoincare31 : PoincareGroup13 ≃* PoincareGroup31 :=
  let φ : Minkowski13 ≃ᵃ[ℝ] Minkowski31 := minkowski13To31LinearEquiv.toAffineEquiv
  { toFun := fun f ↦ ⟨φ.symm.trans (f.1.trans φ), by
      rw [mem_affineOrthogonalGroup_iff]
      change (minkowski13To31LinearEquiv.symm.trans
          (f.1.linear.trans minkowski13To31LinearEquiv)) ∈ orthogonalGroup minkowskiForm31
      exact (lorentz13MulEquivLorentz31
        (affineOrthogonalLinearHom minkowskiForm13 Minkowski13 f)).2⟩
    invFun := fun g ↦ ⟨φ.trans (g.1.trans φ.symm), by
      rw [mem_affineOrthogonalGroup_iff]
      change (minkowski13To31LinearEquiv.trans
          (g.1.linear.trans minkowski13To31LinearEquiv.symm)) ∈ orthogonalGroup minkowskiForm13
      exact (lorentz13MulEquivLorentz31.symm
        (affineOrthogonalLinearHom minkowskiForm31 Minkowski31 g)).2⟩
    left_inv := fun _ ↦ Subtype.ext (AffineEquiv.ext fun x ↦ by
      simp only [AffineEquiv.trans_apply, AffineEquiv.symm_apply_apply])
    right_inv := fun _ ↦ Subtype.ext (AffineEquiv.ext fun y ↦ by
      simp only [AffineEquiv.trans_apply, AffineEquiv.apply_symm_apply])
    map_mul' := fun f₁ f₂ ↦ by
      apply Subtype.ext; apply AffineEquiv.ext; intro y
      change φ (f₁.1 (f₂.1 (φ.symm y))) = φ (f₁.1 (φ.symm (φ (f₂.1 (φ.symm y)))))
      rw [AffineEquiv.symm_apply_apply] }
/-- Definitional formula for `poincare13MulEquivPoincare31`. -/
theorem poincare13MulEquivPoincare31_def (f : PoincareGroup13) (y : Minkowski31) :
    ((poincare13MulEquivPoincare31 f : PoincareGroup31) : Minkowski31 ≃ᵃ[ℝ] Minkowski31) y =
      minkowski13To31LinearEquiv
        ((f : Minkowski13 ≃ᵃ[ℝ] Minkowski13) (minkowski13To31LinearEquiv.symm y)) := (rfl)
/-- Pointwise evaluation of `poincare13MulEquivPoincare31`. -/
@[simp] theorem coe_poincare13MulEquivPoincare31_apply (f : PoincareGroup13) (y : Minkowski31) :
    ((poincare13MulEquivPoincare31 f : PoincareGroup31) : Minkowski31 ≃ᵃ[ℝ] Minkowski31) y =
      minkowski13To31LinearEquiv
        ((f : Minkowski13 ≃ᵃ[ℝ] Minkowski13) (minkowski13To31LinearEquiv.symm y)) := (rfl)
/-- Pointwise evaluation of `poincare13MulEquivPoincare31.symm`. -/
@[simp] theorem coe_poincare13MulEquivPoincare31_symm_apply (g : PoincareGroup31)
    (x : Minkowski13) :
    ((poincare13MulEquivPoincare31.symm g : PoincareGroup13) : Minkowski13 ≃ᵃ[ℝ] Minkowski13) x =
      minkowski13To31LinearEquiv.symm
        ((g : Minkowski31 ≃ᵃ[ℝ] Minkowski31) (minkowski13To31LinearEquiv x)) := (rfl)
/-- Directness is preserved and reflected under `poincare13MulEquivPoincare31`. -/
theorem isDirect_poincare13_iff_poincare31 (f : PoincareGroup13) :
    IsDirect PoincareGroup13 f ↔ IsDirect PoincareGroup31 (poincare13MulEquivPoincare31 f) :=
  isDirect_iff_of_mulEquiv poincare13MulEquivPoincare31 f
/-- Compatibility of `poincare13MulEquivPoincare31` with `linearToAffineOrthogonal` at `0`. -/
theorem poincare13MulEquivPoincare31_linearToAffineOrthogonal (g : LorentzGroup13) :
    poincare13MulEquivPoincare31 (linearToAffineOrthogonal minkowskiForm13 0 g) =
      linearToAffineOrthogonal minkowskiForm31 0 (lorentz13MulEquivLorentz31 g) := by
  apply Subtype.ext; apply AffineEquiv.ext; intro y
  rw [coe_poincare13MulEquivPoincare31_apply, coe_linearToAffineOrthogonal_apply,
    coe_linearToAffineOrthogonal_apply, coe_lorentz13MulEquivLorentz31_apply]; simp

section SpatialRotations

/-- `-QuadraticForm.realSignatureForm 0 n` is positive definite for every `n : ℕ`. -/
theorem neg_realSignatureForm_zero_posDef (n : ℕ) :
    (-QuadraticForm.realSignatureForm 0 n).PosDef := by
  intro x hx; rw [neg_apply, QuadraticForm.realSignatureForm_apply]
  simp only [Fin.sum_univ_zero, zero_sub, neg_neg]
  have hne : ∃ j : Fin n, x (Sum.inr j) ≠ 0 := by
    by_contra h; push Not at h; apply hx; funext s
    rcases s with i | j
    · exact Fin.elim0 i
    · exact h j
  obtain ⟨j₀, hj₀⟩ := hne
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (x (Sum.inr j)))
    ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩

private def minkowski13SplitEquiv :
    Minkowski13 ≃ₗ[ℝ] (Fin 1 → ℝ) × (Fin 0 ⊕ Fin 3 → ℝ) where
  toFun x := (fun i ↦ x (Sum.inl i), Sum.elim Fin.elim0 (fun j ↦ x (Sum.inr j)))
  invFun p := Sum.elim p.1 (fun j ↦ p.2 (Sum.inr j))
  left_inv x := by funext s; rcases s with i | j <;> rfl
  right_inv _ := by ext s <;> [rfl; rcases s with i | _ <;> [exact Fin.elim0 i; rfl]]
  map_add' _ _ := by ext s <;> [rfl; rcases s with i | _ <;> [exact Fin.elim0 i; rfl]]
  map_smul' _ _ := by ext s <;> [rfl; rcases s with i | _ <;> [exact Fin.elim0 i; rfl]]

/-- Embedding of `SO(0, 3)` into `LorentzGroup13`. -/
noncomputable def spatialRotationEmbedding13 :
    specialOrthogonalGroup (QuadraticForm.realSignatureForm 0 3) →* LorentzGroup13 where
  toFun R := ⟨minkowski13SplitEquiv.trans (((LinearEquiv.refl ℝ (Fin 1 → ℝ)).prodCongr
      (R : (Fin 0 ⊕ Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 0 ⊕ Fin 3 → ℝ))).trans minkowski13SplitEquiv.symm), by
    rw [mem_orthogonalGroup_iff]; intro x
    have hsplit (y : Minkowski13) : minkowskiForm13 y = y (Sum.inl 0) ^ 2 +
        QuadraticForm.realSignatureForm 0 3 (minkowski13SplitEquiv y).2 := by
      rw [minkowskiForm13_apply, QuadraticForm.realSignatureForm_apply, Fin.sum_univ_zero,
        zero_sub]; rfl
    have hR := (mem_orthogonalGroup_iff).mp ((mem_specialOrthogonalGroup_iff).mp R.2).1
      (minkowski13SplitEquiv x).2
    rw [hsplit, hsplit]; simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply]
    exact congrArg (x (Sum.inl 0) ^ 2 + ·) hR⟩
  map_one' := by apply Subtype.ext; apply LinearEquiv.ext; intro x; simp
  map_mul' _ _ := by apply Subtype.ext; apply LinearEquiv.ext; intro x; simp
/-- Definitional formula for `spatialRotationEmbedding13` on time coordinates. -/
theorem spatialRotationEmbedding13_def_inl
    (R : specialOrthogonalGroup (QuadraticForm.realSignatureForm 0 3)) (x : Minkowski13)
    (i : Fin 1) :
    ((spatialRotationEmbedding13 R : LorentzGroup13) : Minkowski13 ≃ₗ[ℝ] Minkowski13) x
      (Sum.inl i) = x (Sum.inl i) := (rfl)
/-- A spatial rotation fixes the time coordinate of `Minkowski13`. -/
@[simp] theorem spatialRotationEmbedding13_apply_inl
    (R : specialOrthogonalGroup (QuadraticForm.realSignatureForm 0 3)) (x : Minkowski13)
    (i : Fin 1) :
    ((spatialRotationEmbedding13 R : LorentzGroup13) : Minkowski13 ≃ₗ[ℝ] Minkowski13) x
      (Sum.inl i) = x (Sum.inl i) := (rfl)
/-- A spatial rotation acts on the spatial coordinates via `R`. -/
@[simp] theorem spatialRotationEmbedding13_apply_inr
    (R : specialOrthogonalGroup (QuadraticForm.realSignatureForm 0 3)) (x : Minkowski13)
    (j : Fin 3) :
    ((spatialRotationEmbedding13 R : LorentzGroup13) : Minkowski13 ≃ₗ[ℝ] Minkowski13) x
      (Sum.inr j) = (R : (Fin 0 ⊕ Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 0 ⊕ Fin 3 → ℝ))
        (Sum.elim Fin.elim0 fun k ↦ x (Sum.inr k)) (Sum.inr j) := (rfl)
/-- Every spatial rotation in `SO(0, 3)` is direct in `LorentzGroup13`. -/
theorem isDirect_spatialRotationEmbedding13
    (R : specialOrthogonalGroup (QuadraticForm.realSignatureForm 0 3)) :
    IsDirect LorentzGroup13 (spatialRotationEmbedding13 R) :=
  isDirect_map spatialRotationEmbedding13
    (isDirect_specialOrthogonalGroup_of_negDef (neg_realSignatureForm_zero_posDef 3) R)
/-- Every spatial rotation is direct in `PoincareGroup13`. -/
theorem isDirect_poincare_spatialRotationEmbedding13 (o : Minkowski13)
    (R : specialOrthogonalGroup (QuadraticForm.realSignatureForm 0 3)) :
    IsDirect PoincareGroup13
      (linearToAffineOrthogonal minkowskiForm13 o (spatialRotationEmbedding13 R)) :=
  isDirect_linearToAffineOrthogonal o (isDirect_spatialRotationEmbedding13 R)

end SpatialRotations

section LorentzBoosts

private noncomputable def boostLinearMap (j : Fin 3) (η : ℝ) : Minkowski13 →ₗ[ℝ] Minkowski13 where
  toFun x := Sum.elim
    (fun _ ↦ Real.cosh η * x (Sum.inl 0) + Real.sinh η * x (Sum.inr j))
    (fun k ↦ if k = j then Real.sinh η * x (Sum.inl 0) + Real.cosh η * x (Sum.inr j)
      else x (Sum.inr k))
  map_add' x y := by
    funext s; rcases s with i | k
    · fin_cases i; simp; ring
    · by_cases hk : k = j <;> simp [hk]; ring
  map_smul' r x := by
    funext s; rcases s with i | k
    · fin_cases i; simp; ring
    · by_cases hk : k = j <;> simp [hk]; ring

private lemma boostLinearMap_comp (j : Fin 3) (η ζ : ℝ) :
    (boostLinearMap j η).comp (boostLinearMap j ζ) = boostLinearMap j (η + ζ) := by
  ext x s; rcases s with i | k
  · fin_cases i
    simp only [LinearMap.comp_apply, boostLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      Sum.elim_inl, Sum.elim_inr, ↓reduceIte, Real.cosh_add, Real.sinh_add]; ring
  · by_cases hk : k = j
    · simp only [LinearMap.comp_apply, boostLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
        Sum.elim_inl, Sum.elim_inr, hk, ↓reduceIte, Real.cosh_add, Real.sinh_add]; ring
    · simp [boostLinearMap, hk]

private lemma boostLinearMap_zero (j : Fin 3) : boostLinearMap j 0 = LinearMap.id := by
  ext x s; rcases s with i | k
  · fin_cases i; simp [boostLinearMap]
  · by_cases hk : k = j <;> simp [boostLinearMap, hk]

private lemma boostLinearMap_minkowskiForm13 (j : Fin 3) (η : ℝ) (x : Minkowski13) :
    minkowskiForm13 (boostLinearMap j η x) = minkowskiForm13 x := by
  rw [minkowskiForm13_apply, minkowskiForm13_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  have hch : Real.cosh η ^ 2 - Real.sinh η ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq η
  fin_cases j <;> simp [boostLinearMap]
  · linear_combination (x (Sum.inl 0) ^ 2 - x (Sum.inr 0) ^ 2) * hch
  · linear_combination (x (Sum.inl 0) ^ 2 - x (Sum.inr 1) ^ 2) * hch
  · linear_combination (x (Sum.inl 0) ^ 2 - x (Sum.inr 2) ^ 2) * hch

/-- Lorentz boost along spatial axis `j : Fin 3` with rapidity `η : ℝ` in `LorentzGroup13`. -/
noncomputable def lorentzBoost13 (j : Fin 3) (η : ℝ) : LorentzGroup13 :=
  ⟨{ boostLinearMap j η with
     invFun := boostLinearMap j (-η)
     left_inv := fun x ↦ by
       have h := DFunLike.congr_fun (boostLinearMap_comp j (-η) η) x
       rwa [neg_add_cancel, boostLinearMap_zero] at h
     right_inv := fun x ↦ by
       have h := DFunLike.congr_fun (boostLinearMap_comp j η (-η)) x
       rwa [add_neg_cancel, boostLinearMap_zero] at h },
   (mem_orthogonalGroup_iff).mpr (boostLinearMap_minkowskiForm13 j η)⟩
/-- Definitional formula for `lorentzBoost13` on time coordinates. -/
theorem lorentzBoost13_def_inl (j : Fin 3) (η : ℝ) (x : Minkowski13) (i : Fin 1) :
    ((lorentzBoost13 j η : LorentzGroup13) : Minkowski13 ≃ₗ[ℝ] Minkowski13) x (Sum.inl i) =
      Real.cosh η * x (Sum.inl 0) + Real.sinh η * x (Sum.inr j) := (rfl)
/-- Action of `lorentzBoost13 j η` on the time coordinate. -/
@[simp] theorem lorentzBoost13_apply_inl (j : Fin 3) (η : ℝ) (x : Minkowski13) (i : Fin 1) :
    ((lorentzBoost13 j η : LorentzGroup13) : Minkowski13 ≃ₗ[ℝ] Minkowski13) x (Sum.inl i) =
      Real.cosh η * x (Sum.inl 0) + Real.sinh η * x (Sum.inr j) := (rfl)
/-- Action of `lorentzBoost13 j η` on spatial coordinates. -/
@[simp] theorem lorentzBoost13_apply_inr (j : Fin 3) (η : ℝ) (x : Minkowski13) (k : Fin 3) :
    ((lorentzBoost13 j η : LorentzGroup13) : Minkowski13 ≃ₗ[ℝ] Minkowski13) x (Sum.inr k) =
      if k = j then Real.sinh η * x (Sum.inl 0) + Real.cosh η * x (Sum.inr j)
      else x (Sum.inr k) := (rfl)
/-- The zero-rapidity boost is the identity. -/
@[simp] theorem lorentzBoost13_zero (j : Fin 3) : lorentzBoost13 j 0 = 1 := by
  apply Subtype.ext; apply LinearEquiv.ext; intro x; funext s; rcases s with i | k
  · fin_cases i; simp
  · by_cases hk : k = j <;> simp [hk]
/-- Composition of boosts along the same spatial axis adds rapidities. -/
theorem lorentzBoost13_add (j : Fin 3) (η ζ : ℝ) :
    lorentzBoost13 j η * lorentzBoost13 j ζ = lorentzBoost13 j (η + ζ) := by
  apply Subtype.ext; apply LinearEquiv.ext; intro x; funext s; rcases s with i | k
  · fin_cases i
    simp only [Subgroup.coe_mul, mul_apply_eq_comp, lorentzBoost13_apply_inl,
      lorentzBoost13_apply_inr, ↓reduceIte, Real.cosh_add, Real.sinh_add]; ring
  · by_cases hk : k = j
    · simp only [Subgroup.coe_mul, mul_apply_eq_comp, lorentzBoost13_apply_inr,
        lorentzBoost13_apply_inl, hk, ↓reduceIte, Real.cosh_add, Real.sinh_add]; ring
    · simp [hk]
/-- Every Lorentz boost is the square of the boost with half rapidity. -/
theorem lorentzBoost13_half_sq (j : Fin 3) (η : ℝ) :
    (lorentzBoost13 j (η / 2)) ^ 2 = lorentzBoost13 j η := by
  rw [_root_.pow_two, lorentzBoost13_add, add_halves]
/-- Every Lorentz boost is a direct isometry in `LorentzGroup13`. -/
theorem isDirect_lorentzBoost13 (j : Fin 3) (η : ℝ) :
    IsDirect LorentzGroup13 (lorentzBoost13 j η) := by
  rw [← lorentzBoost13_half_sq j η]; exact isDirect_sq (lorentzBoost13 j (η / 2))
/-- Every Lorentz boost is a direct isometry in `PoincareGroup13`. -/
theorem isDirect_poincare_lorentzBoost13 (o : Minkowski13) (j : Fin 3) (η : ℝ) :
    IsDirect PoincareGroup13 (linearToAffineOrthogonal minkowskiForm13 o (lorentzBoost13 j η)) :=
  isDirect_linearToAffineOrthogonal o (isDirect_lorentzBoost13 j η)

end LorentzBoosts

section DiscreteSymmetries

private lemma sum_sq_add_sub {ι : Type*} [Fintype ι] (u y : ι → ℝ) :
    (∑ i : ι, (u i + y i) ^ 2) - ∑ i : ι, u i ^ 2 - ∑ i : ι, y i ^ 2 =
      ∑ i : ι, 2 * u i * y i := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma reflection_realSignatureForm_single (p q : ℕ)
    (Q : QuadraticForm ℝ (Fin p ⊕ Fin q → ℝ)) (hQ : Q = QuadraticForm.realSignatureForm p q)
    (a : Fin p ⊕ Fin q) {_ : Invertible (Q (Pi.single a 1))}
    (y : Fin p ⊕ Fin q → ℝ) (s : Fin p ⊕ Fin q) :
    reflection Q (Pi.single a 1) y s = if s = a then -y s else y s := by
  let c : ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ -1) a
  let u : Fin p ⊕ Fin q → ℝ := Pi.single a 1
  have hc : c ≠ 0 := by rcases a with _ | _ <;> simp [c]
  have hQa : Q u = c := by
    rw [hQ, QuadraticForm.realSignatureForm_apply]
    rcases a with i | j <;> simp [u, c, Pi.single_apply]
  have hpol : QuadraticMap.polar Q u y = 2 * c * y a := by
    rw [hQ]; simp only [QuadraticMap.polar, QuadraticForm.realSignatureForm_apply, Pi.add_apply]
    have hp := sum_sq_add_sub (fun i : Fin p ↦ u (Sum.inl i)) (fun i ↦ y (Sum.inl i))
    have hq := sum_sq_add_sub (fun j : Fin q ↦ u (Sum.inr j)) (fun j ↦ y (Sum.inr j))
    calc
      _ = ((∑ i : Fin p, (u (Sum.inl i) + y (Sum.inl i)) ^ 2) -
            ∑ i : Fin p, u (Sum.inl i) ^ 2 - ∑ i : Fin p, y (Sum.inl i) ^ 2) -
          ((∑ j : Fin q, (u (Sum.inr j) + y (Sum.inr j)) ^ 2) -
            ∑ j : Fin q, u (Sum.inr j) ^ 2 - ∑ j : Fin q, y (Sum.inr j) ^ 2) := by ring
      _ = _ := by rw [hp, hq]; rcases a with i | j <;> simp [u, c, Pi.single_apply]
  change reflection Q u y s = _
  rw [reflection_apply, invOf_eq_inv, hQa, hpol]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, u, Pi.single_apply]
  by_cases hs : s = a
  · subst hs; simp only [ite_true, mul_one]; field_simp [hc]; ring
  · simp [hs]

private def diagSign13 (negT negS : Bool) : LorentzGroup13 :=
  let sgn (b : Bool) (r : ℝ) : ℝ := if b then -r else r
  let f : Minkowski13 ≃ₗ[ℝ] Minkowski13 :=
    { toFun := fun y ↦ Sum.elim (fun i ↦ sgn negT (y (Sum.inl i)))
        (fun k ↦ sgn negS (y (Sum.inr k)))
      invFun := fun y ↦ Sum.elim (fun i ↦ sgn negT (y (Sum.inl i)))
        (fun k ↦ sgn negS (y (Sum.inr k)))
      left_inv := fun y ↦ by
        funext s; cases negT <;> cases negS <;> rcases s with i | k <;> simp [sgn]
      right_inv := fun y ↦ by
        funext s; cases negT <;> cases negS <;> rcases s with i | k <;> simp [sgn]
      map_add' := fun x y ↦ by
        funext s; cases negT <;> cases negS <;> rcases s with i | k <;> simp [sgn, add_comm]
      map_smul' := fun r x ↦ by
        funext s; cases negT <;> cases negS <;> rcases s with i | k <;> simp [sgn] }
  ⟨f, (mem_orthogonalGroup_iff).mpr fun y ↦ by
    rw [minkowskiForm13_apply, minkowskiForm13_apply]
    cases negT <;> cases negS <;> simp [f, sgn]⟩

/-- Parity inversion `P : (t, x) ↦ (t, -x)` in `LorentzGroup13`. -/
def parity13 : LorentzGroup13 := diagSign13 false true
/-- Definitional formula for `parity13` on spatial coordinates. -/
theorem parity13_def_inr (y : Minkowski13) (k : Fin 3) :
    ((parity13 : LorentzGroup13) : Minkowski13 ≃ₗ[ℝ] Minkowski13) y (Sum.inr k) =
      -y (Sum.inr k) := (rfl)
/-- `parity13` fixes the time coordinate. -/
@[simp] theorem parity13_apply_inl (y : Minkowski13) (i : Fin 1) :
    ((parity13 : LorentzGroup13) : Minkowski13 ≃ₗ[ℝ] Minkowski13) y (Sum.inl i) =
      y (Sum.inl i) := (rfl)
/-- `parity13` negates all spatial coordinates. -/
@[simp] theorem parity13_apply_inr (y : Minkowski13) (k : Fin 3) :
    ((parity13 : LorentzGroup13) : Minkowski13 ≃ₗ[ℝ] Minkowski13) y (Sum.inr k) =
      -y (Sum.inr k) := (rfl)
/-- Parity inversion is an involution (`P ^ 2 = 1`). -/
@[simp] theorem parity13_mul_self : parity13 * parity13 = 1 := by
  apply Subtype.ext; apply LinearEquiv.ext; intro y; funext s; rcases s with i | k <;> simp

/-- `parity13` equals the product of the 3 orthogonal spatial reflections in `Minkowski13`. -/
theorem parity13_eq_reflectionListProd :
    ∃ (l : List Minkowski13) (hl : ∀ v ∈ l, minkowskiForm13 v ≠ 0),
      l.length = 3 ∧ negReflectionCount minkowskiForm13 l = 3 ∧
        parity13 = reflectionListProd minkowskiForm13 l hl := by
  let l : List Minkowski13 :=
    [Pi.single (Sum.inr 0) 1, Pi.single (Sum.inr 1) 1, Pi.single (Sum.inr 2) 1]
  have hl : ∀ v ∈ l, minkowskiForm13 v ≠ 0 := by
    intro v hvm; simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hvm
    rcases hvm with rfl | rfl | rfl <;> (rw [minkowskiForm13_apply, Fin.sum_univ_three]; simp)
  have hneg : negReflectionCount minkowskiForm13 l = 3 := by
    simp only [l, negReflectionCount_cons, negReflectionCount_nil, minkowskiForm13_apply,
      Fin.sum_univ_three]; simp
  refine ⟨l, hl, rfl, hneg, ?_⟩
  apply Subtype.ext; apply LinearEquiv.ext; intro y; funext s
  simp only [l, reflectionListProd_cons, reflectionListProd_nil, mul_one, Subgroup.coe_mul,
    mul_apply_eq_comp, coe_reflectionOrthogonal]
  repeat rw [reflection_realSignatureForm_single 1 3 minkowskiForm13 minkowskiForm13_def]
  rcases s with i | k <;> [fin_cases i; fin_cases k] <;> simp

/-- Parity inversion `P` is an indirect isometry in `LorentzGroup13`. -/
theorem isIndirect_parity13 : IsIndirect LorentzGroup13 parity13 := by
  obtain ⟨l, hl, hlen, _, heq⟩ := parity13_eq_reflectionListProd; rw [heq]
  exact isIndirect_list_prod_reflectionOrthogonal_of_odd minkowskiForm13
    nondegenerate_minkowskiForm13 l hl ⟨1, by omega⟩
/-- Parity inversion `P` is an indirect isometry in `PoincareGroup13`. -/
theorem isIndirect_poincare_parity13 (o : Minkowski13) :
    IsIndirect PoincareGroup13 (linearToAffineOrthogonal minkowskiForm13 o parity13) :=
  isIndirect_linearToAffineOrthogonal o isIndirect_parity13

/-- Time reversal `T : (t, x) ↦ (-t, x)` in `LorentzGroup13`. -/
def timeReversal13 : LorentzGroup13 := diagSign13 true false
/-- Definitional formula for `timeReversal13` on the time coordinate. -/
theorem timeReversal13_def_inl (y : Minkowski13) (i : Fin 1) :
    ((timeReversal13 : LorentzGroup13) : Minkowski13 ≃ₗ[ℝ] Minkowski13) y (Sum.inl i) =
      -y (Sum.inl i) := by fin_cases i; rfl
/-- `timeReversal13` negates the time coordinate. -/
@[simp] theorem timeReversal13_apply_inl (y : Minkowski13) (i : Fin 1) :
    ((timeReversal13 : LorentzGroup13) : Minkowski13 ≃ₗ[ℝ] Minkowski13) y (Sum.inl i) =
      -y (Sum.inl i) := by fin_cases i; rfl
/-- `timeReversal13` fixes all spatial coordinates. -/
@[simp] theorem timeReversal13_apply_inr (y : Minkowski13) (k : Fin 3) :
    ((timeReversal13 : LorentzGroup13) : Minkowski13 ≃ₗ[ℝ] Minkowski13) y (Sum.inr k) =
      y (Sum.inr k) := (rfl)
/-- Time reversal is an involution (`T ^ 2 = 1`). -/
@[simp] theorem timeReversal13_mul_self : timeReversal13 * timeReversal13 = 1 := by
  apply Subtype.ext; apply LinearEquiv.ext; intro y; funext s; rcases s with i | k <;> simp

/-- `timeReversal13` equals the single reflection along the time basis vector `e_t`. -/
theorem timeReversal13_eq_reflectionOrthogonal :
    let e : Minkowski13 := Pi.single (Sum.inl 0) 1
    let _ : Invertible (minkowskiForm13 e) :=
      (isUnit_iff_ne_zero.mpr (by
        rw [minkowskiForm13_apply, Fin.sum_univ_three]; simp [e])).invertible
    timeReversal13 = reflectionOrthogonal minkowskiForm13 e := by
  dsimp only; apply Subtype.ext; apply LinearEquiv.ext; intro y; funext s
  rw [coe_reflectionOrthogonal,
    reflection_realSignatureForm_single 1 3 minkowskiForm13 minkowskiForm13_def]
  rcases s with i | k <;> [fin_cases i; skip] <;> simp

/-- Time reversal `T` is an indirect isometry in `LorentzGroup13`. -/
theorem isIndirect_timeReversal13 : IsIndirect LorentzGroup13 timeReversal13 := by
  have he : minkowskiForm13 (Pi.single (Sum.inl 0) 1) ≠ 0 := by
    rw [minkowskiForm13_apply, Fin.sum_univ_three]; simp
  let _ : Invertible (minkowskiForm13 (Pi.single (Sum.inl 0) 1)) :=
    (isUnit_iff_ne_zero.mpr he).invertible
  rw [timeReversal13_eq_reflectionOrthogonal]
  exact isIndirect_reflectionOrthogonal minkowskiForm13 nondegenerate_minkowskiForm13 _
/-- Time reversal `T` is an indirect isometry in `PoincareGroup13`. -/
theorem isIndirect_poincare_timeReversal13 (o : Minkowski13) :
    IsIndirect PoincareGroup13 (linearToAffineOrthogonal minkowskiForm13 o timeReversal13) :=
  isIndirect_linearToAffineOrthogonal o isIndirect_timeReversal13

/-- Full spacetime inversion `PT = TP = -(1)` (`(t, x) ↦ (-t, -x)`) in `LorentzGroup13`. -/
noncomputable def parityTime13 : LorentzGroup13 := QuadraticMap.negOrthogonal minkowskiForm13
/-- Definitional formula for `parityTime13`. -/
theorem parityTime13_def : parityTime13 = QuadraticMap.negOrthogonal minkowskiForm13 := (rfl)
/-- `parityTime13` sends `y` to `-y`. -/
@[simp] theorem parityTime13_apply (y : Minkowski13) :
    ((parityTime13 : LorentzGroup13) : Minkowski13 ≃ₗ[ℝ] Minkowski13) y = -y := by
  rw [parityTime13_def, QuadraticMap.coe_negOrthogonal]; rfl
/-- `parityTime13 = parity13 * timeReversal13`. -/
theorem parityTime13_eq_parity13_mul_timeReversal13 :
    parityTime13 = parity13 * timeReversal13 := by
  apply Subtype.ext; apply LinearEquiv.ext; intro y; funext s; rcases s with i | k <;> simp
/-- `parityTime13 = timeReversal13 * parity13`. -/
theorem parityTime13_eq_timeReversal13_mul_parity13 :
    parityTime13 = timeReversal13 * parity13 := by
  apply Subtype.ext; apply LinearEquiv.ext; intro y; funext s; rcases s with i | k <;> simp

/-- `parityTime13` equals a product of 4 reflections with `negReflectionCount = 3` in `(1, 3)`. -/
theorem parityTime13_eq_reflectionListProd :
    ∃ (l : List Minkowski13) (hl : ∀ v ∈ l, minkowskiForm13 v ≠ 0),
      l.length = 4 ∧ negReflectionCount minkowskiForm13 l = 3 ∧
        parityTime13 = reflectionListProd minkowskiForm13 l hl := by
  let l : List Minkowski13 := [Pi.single (Sum.inr 0) 1, Pi.single (Sum.inr 1) 1,
    Pi.single (Sum.inr 2) 1, Pi.single (Sum.inl 0) 1]
  have hl : ∀ v ∈ l, minkowskiForm13 v ≠ 0 := by
    intro v hvm; simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hvm
    rcases hvm with rfl | rfl | rfl | rfl <;>
      (rw [minkowskiForm13_apply, Fin.sum_univ_three]; simp)
  have hneg : negReflectionCount minkowskiForm13 l = 3 := by
    simp only [l, negReflectionCount_cons, negReflectionCount_nil, minkowskiForm13_apply,
      Fin.sum_univ_three]; simp; norm_num
  refine ⟨l, hl, rfl, hneg, ?_⟩
  apply Subtype.ext; apply LinearEquiv.ext; intro y; funext s
  simp only [l, reflectionListProd_cons, reflectionListProd_nil, mul_one, Subgroup.coe_mul,
    mul_apply_eq_comp, coe_reflectionOrthogonal, parityTime13_apply, Pi.neg_apply]
  repeat rw [reflection_realSignatureForm_single 1 3 minkowskiForm13 minkowskiForm13_def]
  rcases s with i | k <;> [fin_cases i; fin_cases k] <;> simp

/-- Full inversion `PT` has determinant `1` in dimension 4 yet is indirect. -/
theorem det_parityTime13 :
    LinearEquiv.det (parityTime13 : Minkowski13 ≃ₗ[ℝ] Minkowski13) = 1 := by
  obtain ⟨l, hl, hlen, _, heq⟩ := parityTime13_eq_reflectionListProd
  rw [heq, det_reflectionListProd, hlen]; ext; norm_num
/-- Full spacetime inversion `PT` is indirect in `LorentzGroup13` ((c)). -/
theorem isIndirect_parityTime13 : IsIndirect LorentzGroup13 parityTime13 := by
  obtain ⟨l, hl, _, _, heq⟩ := parityTime13_eq_reflectionListProd; rw [heq]
  exact isIndirect_list_prod_reflectionOrthogonal_of_even_of_odd_neg minkowskiForm13
    nondegenerate_minkowskiForm13 l hl ⟨1, by omega⟩
/-- Full spacetime inversion `PT` is indirect in `PoincareGroup13`. -/
theorem isIndirect_poincare_parityTime13 (o : Minkowski13) :
    IsIndirect PoincareGroup13 (linearToAffineOrthogonal minkowskiForm13 o parityTime13) :=
  isIndirect_linearToAffineOrthogonal o isIndirect_parityTime13

/-- Parity inversion `P` in signature `(3, 1)`. -/
def parity31 : LorentzGroup31 := lorentz13MulEquivLorentz31 parity13
/-- Definitional formula for `parity31`. -/
theorem parity31_def : parity31 = lorentz13MulEquivLorentz31 parity13 := (rfl)
/-- `parity31` negates all spatial coordinates. -/
@[simp] theorem parity31_apply_inl (y : Minkowski31) (k : Fin 3) :
    ((parity31 : LorentzGroup31) : Minkowski31 ≃ₗ[ℝ] Minkowski31) y (Sum.inl k) =
      -y (Sum.inl k) := (rfl)
/-- `parity31` fixes the time coordinate. -/
@[simp] theorem parity31_apply_inr (y : Minkowski31) (i : Fin 1) :
    ((parity31 : LorentzGroup31) : Minkowski31 ≃ₗ[ℝ] Minkowski31) y (Sum.inr i) =
      y (Sum.inr i) := by fin_cases i; rfl

/-- Time reversal `T` in signature `(3, 1)`. -/
def timeReversal31 : LorentzGroup31 := lorentz13MulEquivLorentz31 timeReversal13
/-- Definitional formula for `timeReversal31`. -/
theorem timeReversal31_def : timeReversal31 = lorentz13MulEquivLorentz31 timeReversal13 := (rfl)
/-- `timeReversal31` fixes all spatial coordinates. -/
@[simp] theorem timeReversal31_apply_inl (y : Minkowski31) (k : Fin 3) :
    ((timeReversal31 : LorentzGroup31) : Minkowski31 ≃ₗ[ℝ] Minkowski31) y (Sum.inl k) =
      y (Sum.inl k) := (rfl)
/-- `timeReversal31` negates the time coordinate. -/
@[simp] theorem timeReversal31_apply_inr (y : Minkowski31) (i : Fin 1) :
    ((timeReversal31 : LorentzGroup31) : Minkowski31 ≃ₗ[ℝ] Minkowski31) y (Sum.inr i) =
      -y (Sum.inr i) := by fin_cases i; rfl

/-- Full spacetime inversion `PT = TP = -(1)` in signature `(3, 1)`. -/
noncomputable def parityTime31 : LorentzGroup31 := QuadraticMap.negOrthogonal minkowskiForm31
/-- Definitional formula for `parityTime31`. -/
theorem parityTime31_def : parityTime31 = QuadraticMap.negOrthogonal minkowskiForm31 := (rfl)
/-- `parityTime31` sends `y` to `-y`. -/
@[simp] theorem parityTime31_apply (y : Minkowski31) :
    ((parityTime31 : LorentzGroup31) : Minkowski31 ≃ₗ[ℝ] Minkowski31) y = -y := by
  rw [parityTime31_def, QuadraticMap.coe_negOrthogonal]; rfl
/-- `parityTime31` corresponds to `parityTime13` under `lorentz13MulEquivLorentz31`. -/
theorem parityTime31_eq_lorentz13MulEquivLorentz31 :
    parityTime31 = lorentz13MulEquivLorentz31 parityTime13 := by
  apply Subtype.ext; apply LinearEquiv.ext; intro y; simp [coe_lorentz13MulEquivLorentz31_apply]
/-- `parityTime31 = parity31 * timeReversal31`. -/
theorem parityTime31_eq_parity31_mul_timeReversal31 :
    parityTime31 = parity31 * timeReversal31 := by
  rw [parityTime31_eq_lorentz13MulEquivLorentz31, parityTime13_eq_parity13_mul_timeReversal13,
    map_mul, parity31_def, timeReversal31_def]
/-- `parityTime31 = timeReversal31 * parity31`. -/
theorem parityTime31_eq_timeReversal31_mul_parity31 :
    parityTime31 = timeReversal31 * parity31 := by
  rw [parityTime31_eq_lorentz13MulEquivLorentz31, parityTime13_eq_timeReversal13_mul_parity13,
    map_mul, parity31_def, timeReversal31_def]

/-- `parityTime31` equals a product of 4 reflections with `negReflectionCount = 1` in `(3, 1)`. -/
theorem parityTime31_eq_reflectionListProd :
    ∃ (l : List Minkowski31) (hl : ∀ v ∈ l, minkowskiForm31 v ≠ 0),
      l.length = 4 ∧ negReflectionCount minkowskiForm31 l = 1 ∧
        parityTime31 = reflectionListProd minkowskiForm31 l hl := by
  let l : List Minkowski31 := [Pi.single (Sum.inl 0) 1, Pi.single (Sum.inl 1) 1,
    Pi.single (Sum.inl 2) 1, Pi.single (Sum.inr 0) 1]
  have hl : ∀ v ∈ l, minkowskiForm31 v ≠ 0 := by
    intro v hvm; simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hvm
    rcases hvm with rfl | rfl | rfl | rfl <;>
      (rw [minkowskiForm31_apply, Fin.sum_univ_three]; simp)
  have hneg : negReflectionCount minkowskiForm31 l = 1 := by
    simp only [l, negReflectionCount_cons, negReflectionCount_nil, minkowskiForm31_apply,
      Fin.sum_univ_three]; simp; norm_num
  refine ⟨l, hl, rfl, hneg, ?_⟩
  apply Subtype.ext; apply LinearEquiv.ext; intro y; funext s
  simp only [l, reflectionListProd_cons, reflectionListProd_nil, mul_one, Subgroup.coe_mul,
    mul_apply_eq_comp, coe_reflectionOrthogonal, parityTime31_apply, Pi.neg_apply]
  repeat rw [reflection_realSignatureForm_single 3 1 minkowskiForm31 minkowskiForm31_def]
  rcases s with k | i <;> [fin_cases k; fin_cases i] <;> simp

/-- Parity inversion `P` is indirect in `LorentzGroup31`. -/
theorem isIndirect_parity31 : IsIndirect LorentzGroup31 parity31 := by
  rw [parity31_def, ← isIndirect_iff_of_mulEquiv lorentz13MulEquivLorentz31]
  exact isIndirect_parity13
/-- Time reversal `T` is indirect in `LorentzGroup31`. -/
theorem isIndirect_timeReversal31 : IsIndirect LorentzGroup31 timeReversal31 := by
  rw [timeReversal31_def, ← isIndirect_iff_of_mulEquiv lorentz13MulEquivLorentz31]
  exact isIndirect_timeReversal13
/-- Full spacetime inversion `PT` is indirect in `LorentzGroup31` ((c)). -/
theorem isIndirect_parityTime31 : IsIndirect LorentzGroup31 parityTime31 := by
  obtain ⟨l, hl, _, _, heq⟩ := parityTime31_eq_reflectionListProd; rw [heq]
  exact isIndirect_list_prod_reflectionOrthogonal_of_even_of_odd_neg minkowskiForm31
    nondegenerate_minkowskiForm31 l hl ⟨0, by omega⟩
/-- Parity inversion `P` is indirect in `PoincareGroup31`. -/
theorem isIndirect_poincare_parity31 (o : Minkowski31) :
    IsIndirect PoincareGroup31 (linearToAffineOrthogonal minkowskiForm31 o parity31) :=
  isIndirect_linearToAffineOrthogonal o isIndirect_parity31
/-- Time reversal `T` is indirect in `PoincareGroup31`. -/
theorem isIndirect_poincare_timeReversal31 (o : Minkowski31) :
    IsIndirect PoincareGroup31 (linearToAffineOrthogonal minkowskiForm31 o timeReversal31) :=
  isIndirect_linearToAffineOrthogonal o isIndirect_timeReversal31
/-- Full spacetime inversion `PT` is indirect in `PoincareGroup31`. -/
theorem isIndirect_poincare_parityTime31 (o : Minkowski31) :
    IsIndirect PoincareGroup31 (linearToAffineOrthogonal minkowskiForm31 o parityTime31) :=
  isIndirect_linearToAffineOrthogonal o isIndirect_parityTime31

/-- Composing a translation on the left with an indirect orthogonal transformation yields an
indirect affine orthogonal isometry ( rule (R2)). -/
theorem isIndirect_translation_mul_linear_of_isIndirect {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Q : QuadraticForm ℝ V} {A : Type*} [AddTorsor V A] (o : A) (t : Multiplicative V)
    {g : orthogonalGroup Q} (hg : IsIndirect (orthogonalGroup Q) g) :
    IsIndirect (affineOrthogonalGroup Q A)
      (translationToAffineOrthogonal Q A t * linearToAffineOrthogonal Q o g) :=
  rule_R2 (isDirect_translationToAffineOrthogonal t) (isIndirect_linearToAffineOrthogonal o hg)

/-- Composing an indirect orthogonal transformation on the right with a translation yields an
indirect affine orthogonal isometry ( rule (R3)). -/
theorem isIndirect_linear_mul_translation_of_isIndirect {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Q : QuadraticForm ℝ V} {A : Type*} [AddTorsor V A] (o : A) (t : Multiplicative V)
    {g : orthogonalGroup Q} (hg : IsIndirect (orthogonalGroup Q) g) :
    IsIndirect (affineOrthogonalGroup Q A)
      (linearToAffineOrthogonal Q o g * translationToAffineOrthogonal Q A t) :=
  rule_R3 (isIndirect_linearToAffineOrthogonal o hg) (isDirect_translationToAffineOrthogonal t)

end DiscreteSymmetries

end LorentzMinkowskiAndPoincare

end Papers.arxiv_2203_04066
