module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xueru Wu, Yao Ma, and Liangyun Chen, "Deformations of relative Rota-Baxter operators on Leibniz
Triple Systems", arXiv:2210.04589 (v1), https://arxiv.org/abs/2210.04589. Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2210_04589.Cohomology
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Linear Deformations of Relative Rota–Baxter Operators on Leibniz Triple Systems

Formalization of the linear deformation theory in Section 5 of *Deformations of relative
Rota-Baxter operators on Leibniz Triple Systems* (`arXiv:2210.04589v1`), built on
`LeibnizTriple.Algebra`, `LeibnizTriple.Hom`, `LeibnizTriple.Equiv`, `Rep`, `IsRelRotaBaxter`,
`IsCompatibilityEq`, `relRBCocycle1`, `innerCocycle`, `ReducedCohomology1`, and `rbDefectTriple`:

- Homomorphisms (`RelRBHom`) and isomorphisms (`RelRBEquiv`) of relative Rota–Baxter operators
  (Definition 5.2), together with identity, composition, inversion, and extensionality APIs.
- Linear deformations `T + t • T₁` (`IsLinearDeformation`, Definition 5.1) and their polynomial
  coefficient characterization `IsLinearDeformationCoeffs`
  (`isCompatibilityEq_iff_mem_relRBCocycle1`, `isLinearDeformation_of_coeffs`,
  `isLinearDeformation_iff_coeffs_of_three_nonzero` over any field with `|F| ≥ 4`).
- Equivalence (`LinearDeformationEquiv`, Definition 5.3 (i)) and triviality
  (`IsTrivialLinearDeformation`, Definition 5.3 (ii)), the Section 5 polynomial identities
  (`linearDeformationEquiv_coeff_eqs` over any field with `|F| ≥ 3`), Eq. (5.2)
  (`sub_eq_innerCocycle_of_linearDeformationEquiv`), and Theorem 5.4 in `ReducedCohomology1`
  (`mkReducedCohomology1_eq_of_linearDeformationEquiv`).

## Main declarations

- `Papers.arxiv_2210_04589.RelRBHom`, `Papers.arxiv_2210_04589.RelRBEquiv`.
- `Papers.arxiv_2210_04589.IsLinearDeformation`,
  `Papers.arxiv_2210_04589.IsLinearDeformationCoeffs`,
  `Papers.arxiv_2210_04589.isCompatibilityEq_iff_mem_relRBCocycle1`,
  `Papers.arxiv_2210_04589.isLinearDeformation_of_coeffs`,
  `Papers.arxiv_2210_04589.isLinearDeformation_iff_coeffs_of_three_nonzero`.
- `Papers.arxiv_2210_04589.LinearDeformationEquiv`,
  `Papers.arxiv_2210_04589.linearDeformationEquiv_iff_eqs`,
  `Papers.arxiv_2210_04589.IsTrivialLinearDeformation`,
  `Papers.arxiv_2210_04589.linearDeformationEquiv_coeff_eqs`,
  `Papers.arxiv_2210_04589.sub_eq_innerCocycle_of_linearDeformationEquiv`,
  `Papers.arxiv_2210_04589.mkReducedCohomology1_eq_of_linearDeformationEquiv`.

## Source correspondence

- `main.tex`, Section 5, Def. 5.1 & lines 651–679: `IsLinearDeformation`,
  `IsLinearDeformationCoeffs`,
  `isCompatibilityEq_iff_mem_relRBCocycle1`, `isLinearDeformation_of_coeffs`,
  `isLinearDeformation_iff_coeffs_of_three_nonzero`.
- Section 5, Def. 5.2 (lines 680–689) & Def. 5.3 (lines 691–699): `RelRBHom`, `RelRBEquiv`,
  `LinearDeformationEquiv`, `IsTrivialLinearDeformation`.
- Section 5, lines 701–742 & Theorem 5.4 (lines 743–745):
  `linearDeformationEquiv_coeff_eqs`, `sub_eq_innerCocycle_of_linearDeformationEquiv`,
  `mkReducedCohomology1_eq_of_linearDeformationEquiv`.

## Formalization Notes

- Section 5, lines 651–679 (`arXiv:2210.04589v1`): extracting all three polynomial coefficients
  from `∀ t : F, IsRelRotaBaxter ρ (T + t • T₁)` requires `|F| ≥ 4` (three pairwise distinct
  nonzero scalars), whereas sufficiency holds over any commutative ring.
- Section 5, lines 701–742 & Theorem 5.4 (lines 743–745, `arXiv:2210.04589v1`): extracting
  polynomial coefficients from equivalence of linear deformations requires `|F| ≥ 3`
  (`∃ c : F, c ≠ 0 ∧ c ≠ 1`). Moreover, Theorem 5.4 holds in
  `ReducedCohomology1 = Z¹_T(V, L) / span{δ(a, b)}` rather than in the unquotiented cocycle
  module `H¹_T(V, L) = Z¹_T(V, L)` (see `README.md#formalization-notes`).
-/

public section

universe u v w

namespace Papers.arxiv_2210_04589

open LeibnizTriple LeibnizTriple.Algebra

/-! ### Homomorphisms and isomorphisms of relative Rota–Baxter operators -/

section RelRBMorphisms

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

/-- Definition 5.2: a homomorphism from a relative Rota–Baxter operator `T'` to `T` consists of a
Leibniz triple system endomorphism `phiL : L → L` and an `R`-linear endomorphism `phiV : V → V`
intertwining `T, T'` and the representation actions `l, m, r`. -/
structure RelRBHom {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (T' T : V →ₗ[R] L) where
  /-- Underlying Leibniz triple system endomorphism of `L`. -/
  phiL : LeibnizTriple.Hom 𝒯 𝒯
  /-- Underlying `R`-linear endomorphism of `V`. -/
  phiV : V →ₗ[R] V
  /-- Intertwining condition `T ∘ phiV = phiL ∘ T'`. -/
  comm : T.comp phiV = phiL.toLinearMap.comp T'
  /-- Equivariance with respect to `l`. -/
  map_l : ∀ (x y : L) (v : V), phiV (ρ.l x y v) = ρ.l (phiL x) (phiL y) (phiV v)
  /-- Equivariance with respect to `m`. -/
  map_m : ∀ (x y : L) (v : V), phiV (ρ.m x y v) = ρ.m (phiL x) (phiL y) (phiV v)
  /-- Equivariance with respect to `r`. -/
  map_r : ∀ (x y : L) (v : V), phiV (ρ.r x y v) = ρ.r (phiL x) (phiL y) (phiV v)

/-- Extensionality for homomorphisms of relative Rota–Baxter operators. -/
@[ext]
theorem RelRBHom.ext {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V} {T' T : V →ₗ[R] L}
    {f g : RelRBHom ρ T' T}
    (hL : ∀ x : L, f.phiL x = g.phiL x) (hV : ∀ v : V, f.phiV v = g.phiV v) : f = g := by
  cases f; cases g
  simp only [RelRBHom.mk.injEq]
  exact ⟨DFunLike.coe_injective (funext hL), DFunLike.coe_injective (funext hV)⟩

/-- Identity homomorphism on a linear map `T : V →ₗ[R] L`. -/
def RelRBHom.id {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (T : V →ₗ[R] L) :
    RelRBHom ρ T T where
  phiL := LeibnizTriple.Hom.id 𝒯
  phiV := LinearMap.id
  comm := by ext v; simp [LinearMap.comp_apply]
  map_l _ _ _ := by simp
  map_m _ _ _ := by simp
  map_r _ _ _ := by simp

/-- `RelRBHom ρ T T` is inhabited by the identity homomorphism. -/
instance RelRBHom.instInhabited {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (T : V →ₗ[R] L) :
    Inhabited (RelRBHom ρ T T) :=
  ⟨RelRBHom.id ρ T⟩

@[simp]
theorem RelRBHom.id_phiL {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (T : V →ₗ[R] L) :
    (RelRBHom.id ρ T).phiL = LeibnizTriple.Hom.id 𝒯 := by rfl

@[simp]
theorem RelRBHom.id_phiV {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (T : V →ₗ[R] L) :
    (RelRBHom.id ρ T).phiV = LinearMap.id := by rfl

/-- Composition of homomorphisms of relative Rota–Baxter operators. -/
def RelRBHom.comp {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V} {T₀ T₁ T₂ : V →ₗ[R] L}
    (f : RelRBHom ρ T₁ T₂) (g : RelRBHom ρ T₀ T₁) : RelRBHom ρ T₀ T₂ where
  phiL := f.phiL.comp g.phiL
  phiV := f.phiV.comp g.phiV
  comm := by
    ext v
    have hf := DFunLike.congr_fun f.comm (g.phiV v)
    have hg := DFunLike.congr_fun g.comm v
    simp only [LinearMap.comp_apply, LeibnizTriple.Hom.coe_toLinearMap,
      LeibnizTriple.Hom.comp_apply] at hf hg ⊢
    rw [hf, hg]
  map_l x y v := by
    simp only [LinearMap.comp_apply, LeibnizTriple.Hom.comp_apply, g.map_l, f.map_l]
  map_m x y v := by
    simp only [LinearMap.comp_apply, LeibnizTriple.Hom.comp_apply, g.map_m, f.map_m]
  map_r x y v := by
    simp only [LinearMap.comp_apply, LeibnizTriple.Hom.comp_apply, g.map_r, f.map_r]

@[simp]
theorem RelRBHom.comp_phiL {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V}
    {T₀ T₁ T₂ : V →ₗ[R] L} (f : RelRBHom ρ T₁ T₂) (g : RelRBHom ρ T₀ T₁) :
    (f.comp g).phiL = f.phiL.comp g.phiL := by rfl

@[simp]
theorem RelRBHom.comp_phiV {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V}
    {T₀ T₁ T₂ : V →ₗ[R] L} (f : RelRBHom ρ T₁ T₂) (g : RelRBHom ρ T₀ T₁) :
    (f.comp g).phiV = f.phiV.comp g.phiV := by rfl

@[simp]
theorem RelRBHom.id_comp {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V} {T' T : V →ₗ[R] L}
    (f : RelRBHom ρ T' T) : (RelRBHom.id ρ T).comp f = f := by
  refine RelRBHom.ext (fun x ↦ ?_) (fun v ↦ ?_)
  · exact DFunLike.congr_fun (LeibnizTriple.Hom.id_comp f.phiL) x
  · exact LinearMap.congr_fun (LinearMap.id_comp f.phiV) v

@[simp]
theorem RelRBHom.comp_id {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V} {T' T : V →ₗ[R] L}
    (f : RelRBHom ρ T' T) : f.comp (RelRBHom.id ρ T') = f := by
  refine RelRBHom.ext (fun x ↦ ?_) (fun v ↦ ?_)
  · exact DFunLike.congr_fun (LeibnizTriple.Hom.comp_id f.phiL) x
  · exact LinearMap.congr_fun (LinearMap.comp_id f.phiV) v

theorem RelRBHom.comp_assoc {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V}
    {T₀ T₁ T₂ T₃ : V →ₗ[R] L} (h : RelRBHom ρ T₂ T₃) (f : RelRBHom ρ T₁ T₂)
    (g : RelRBHom ρ T₀ T₁) : (h.comp f).comp g = h.comp (f.comp g) := by
  refine RelRBHom.ext (fun _ ↦ ?_) (fun _ ↦ ?_)
  · simp only [RelRBHom.comp_phiL, LeibnizTriple.Hom.comp_apply]
  · simp only [RelRBHom.comp_phiV, LinearMap.comp_apply]

/-- Definition 5.2 (isomorphism): a homomorphism `(phiL, phiV)` of relative Rota–Baxter operators
in which both `phiL` and `phiV` are invertible (`LeibnizTriple.Equiv` and `LinearEquiv`). -/
structure RelRBEquiv {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (T' T : V →ₗ[R] L) where
  /-- Underlying Leibniz triple system automorphism of `L`. -/
  phiL : LeibnizTriple.Equiv 𝒯 𝒯
  /-- Underlying `R`-linear automorphism of `V`. -/
  phiV : V ≃ₗ[R] V
  /-- Intertwining condition `T ∘ phiV = phiL ∘ T'`. -/
  comm : T.comp phiV.toLinearMap = phiL.toHom.toLinearMap.comp T'
  /-- Equivariance with respect to `l`. -/
  map_l : ∀ (x y : L) (v : V), phiV (ρ.l x y v) = ρ.l (phiL x) (phiL y) (phiV v)
  /-- Equivariance with respect to `m`. -/
  map_m : ∀ (x y : L) (v : V), phiV (ρ.m x y v) = ρ.m (phiL x) (phiL y) (phiV v)
  /-- Equivariance with respect to `r`. -/
  map_r : ∀ (x y : L) (v : V), phiV (ρ.r x y v) = ρ.r (phiL x) (phiL y) (phiV v)

/-- Extensionality for isomorphisms of relative Rota–Baxter operators. -/
@[ext]
theorem RelRBEquiv.ext {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V} {T' T : V →ₗ[R] L}
    {e₁ e₂ : RelRBEquiv ρ T' T}
    (hL : ∀ x : L, e₁.phiL x = e₂.phiL x) (hV : ∀ v : V, e₁.phiV v = e₂.phiV v) :
    e₁ = e₂ := by
  cases e₁; cases e₂
  simp only [RelRBEquiv.mk.injEq]
  exact ⟨DFunLike.coe_injective (funext hL), DFunLike.coe_injective (funext hV)⟩

/-- Forget invertibility of a `RelRBEquiv` to obtain a `RelRBHom`. -/
def RelRBEquiv.toRelRBHom {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V} {T' T : V →ₗ[R] L}
    (e : RelRBEquiv ρ T' T) : RelRBHom ρ T' T where
  phiL := e.phiL.toHom
  phiV := e.phiV.toLinearMap
  comm := e.comm
  map_l x y v := by simp [e.map_l]
  map_m x y v := by simp [e.map_m]
  map_r x y v := by simp [e.map_r]

@[simp]
theorem RelRBEquiv.toRelRBHom_phiL {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V}
    {T' T : V →ₗ[R] L} (e : RelRBEquiv ρ T' T) :
    e.toRelRBHom.phiL = e.phiL.toHom := by rfl

@[simp]
theorem RelRBEquiv.toRelRBHom_phiV {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V}
    {T' T : V →ₗ[R] L} (e : RelRBEquiv ρ T' T) :
    e.toRelRBHom.phiV = e.phiV.toLinearMap := by rfl

/-- Identity isomorphism on a linear map `T : V →ₗ[R] L`. -/
def RelRBEquiv.refl {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (T : V →ₗ[R] L) :
    RelRBEquiv ρ T T where
  phiL := LeibnizTriple.Equiv.refl 𝒯
  phiV := LinearEquiv.refl R V
  comm := by ext v; simp [LinearMap.comp_apply]
  map_l _ _ _ := by simp
  map_m _ _ _ := by simp
  map_r _ _ _ := by simp

/-- `RelRBEquiv ρ T T` is inhabited by `RelRBEquiv.refl ρ T`. -/
instance RelRBEquiv.instInhabited {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T : V →ₗ[R] L) : Inhabited (RelRBEquiv ρ T T) :=
  ⟨RelRBEquiv.refl ρ T⟩

@[simp]
theorem RelRBEquiv.refl_phiL {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (T : V →ₗ[R] L) :
    (RelRBEquiv.refl ρ T).phiL = LeibnizTriple.Equiv.refl 𝒯 := by rfl

@[simp]
theorem RelRBEquiv.refl_phiV {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (T : V →ₗ[R] L) :
    (RelRBEquiv.refl ρ T).phiV = LinearEquiv.refl R V := by rfl

/-- Inverse of an isomorphism of relative Rota–Baxter operators. -/
@[symm]
def RelRBEquiv.symm {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V} {T' T : V →ₗ[R] L}
    (e : RelRBEquiv ρ T' T) : RelRBEquiv ρ T T' where
  phiL := e.phiL.symm
  phiV := e.phiV.symm
  comm := by
    ext v
    apply EquivLike.injective e.phiL
    have hc := DFunLike.congr_fun e.comm (e.phiV.symm v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LeibnizTriple.Hom.coe_toLinearMap, LeibnizTriple.Equiv.toHom_apply,
      LeibnizTriple.Equiv.apply_symm_apply, e.phiV.apply_symm_apply] at hc ⊢
    exact hc.symm
  map_l x y v := by
    apply e.phiV.injective
    simp only [e.phiV.apply_symm_apply, e.map_l, LeibnizTriple.Equiv.apply_symm_apply]
  map_m x y v := by
    apply e.phiV.injective
    simp only [e.phiV.apply_symm_apply, e.map_m, LeibnizTriple.Equiv.apply_symm_apply]
  map_r x y v := by
    apply e.phiV.injective
    simp only [e.phiV.apply_symm_apply, e.map_r, LeibnizTriple.Equiv.apply_symm_apply]

@[simp]
theorem RelRBEquiv.symm_phiL {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V} {T' T : V →ₗ[R] L}
    (e : RelRBEquiv ρ T' T) : e.symm.phiL = e.phiL.symm := by rfl

@[simp]
theorem RelRBEquiv.symm_phiV {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V} {T' T : V →ₗ[R] L}
    (e : RelRBEquiv ρ T' T) : e.symm.phiV = e.phiV.symm := by rfl

/-- Composition of isomorphisms of relative Rota–Baxter operators. -/
@[trans]
def RelRBEquiv.trans {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V} {T₀ T₁ T₂ : V →ₗ[R] L}
    (e₁ : RelRBEquiv ρ T₀ T₁) (e₂ : RelRBEquiv ρ T₁ T₂) : RelRBEquiv ρ T₀ T₂ where
  phiL := e₁.phiL.trans e₂.phiL
  phiV := e₁.phiV.trans e₂.phiV
  comm := by
    ext v
    have h1 := DFunLike.congr_fun e₁.comm v
    have h2 := DFunLike.congr_fun e₂.comm (e₁.phiV v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      LeibnizTriple.Hom.coe_toLinearMap, LeibnizTriple.Equiv.toHom_apply,
      LeibnizTriple.Equiv.trans_apply] at h1 h2 ⊢
    rw [h2, h1]
  map_l x y v := by simp only [LinearEquiv.trans_apply, LeibnizTriple.Equiv.trans_apply,
    e₁.map_l, e₂.map_l]
  map_m x y v := by simp only [LinearEquiv.trans_apply, LeibnizTriple.Equiv.trans_apply,
    e₁.map_m, e₂.map_m]
  map_r x y v := by simp only [LinearEquiv.trans_apply, LeibnizTriple.Equiv.trans_apply,
    e₁.map_r, e₂.map_r]

@[simp]
theorem RelRBEquiv.trans_phiL {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V}
    {T₀ T₁ T₂ : V →ₗ[R] L} (e₁ : RelRBEquiv ρ T₀ T₁) (e₂ : RelRBEquiv ρ T₁ T₂) :
    (e₁.trans e₂).phiL = e₁.phiL.trans e₂.phiL := by rfl

@[simp]
theorem RelRBEquiv.trans_phiV {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V}
    {T₀ T₁ T₂ : V →ₗ[R] L} (e₁ : RelRBEquiv ρ T₀ T₁) (e₂ : RelRBEquiv ρ T₁ T₂) :
    (e₁.trans e₂).phiV = e₁.phiV.trans e₂.phiV := by rfl

end RelRBMorphisms

/-! ### Linear deformations and Section 5 equivalence theorem -/

section LinearDeformations

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

/-- Definition 5.1: a linear map `T₁ : V →ₗ[R] L` generates a linear deformation of `T` if
`T + t • T₁` is a relative Rota–Baxter operator for all `t : R`. -/
def IsLinearDeformation {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (T T₁ : V →ₗ[R] L) :
    Prop :=
  ∀ t : R, IsRelRotaBaxter ρ (T + t • T₁)

/-- Definitional unfolding of `IsLinearDeformation`. -/
theorem isLinearDeformation_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T T₁ : V →ₗ[R] L) :
    IsLinearDeformation ρ T T₁ = ∀ t : R, IsRelRotaBaxter ρ (T + t • T₁) := by rfl

@[simp, grind =]
theorem isLinearDeformation_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T T₁ : V →ₗ[R] L) :
    IsLinearDeformation ρ T T₁ ↔ ∀ t : R, IsRelRotaBaxter ρ (T + t • T₁) := by rfl

/-- The constant deformation `T + t • 0` is always a linear deformation of any relative
Rota–Baxter operator `T`. -/
theorem isLinearDeformation_zero {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V}
    {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T) : IsLinearDeformation ρ T 0 := by
  rw [isLinearDeformation_iff]
  intro t
  simpa using hT

/-- The coefficient-wise equations of Section 5 (Eq. (5.1) plus the `t²` and `t³`
identities) characterizing a linear deformation `T + t • T₁` as a polynomial in `t`:
(1) `T₁` satisfies Eq. (5.1) (`T₁ ∈ Z¹_T(V, L)`),
(2) `(T₁, T)` satisfies the degree-`(2, 1)` compatibility identity, and
(3) `T₁` is itself a relative Rota–Baxter operator. -/
def IsLinearDeformationCoeffs {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T T₁ : V →ₗ[R] L) : Prop :=
  IsCompatibilityEq ρ T T₁ ∧ IsCompatibilityEq ρ T₁ T ∧ IsRelRotaBaxter ρ T₁

/-- Definitional unfolding of `IsLinearDeformationCoeffs`. -/
theorem isLinearDeformationCoeffs_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T T₁ : V →ₗ[R] L) :
    IsLinearDeformationCoeffs ρ T T₁ =
      (IsCompatibilityEq ρ T T₁ ∧ IsCompatibilityEq ρ T₁ T ∧ IsRelRotaBaxter ρ T₁) := by rfl

@[simp, grind =]
theorem isLinearDeformationCoeffs_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T T₁ : V →ₗ[R] L) :
    IsLinearDeformationCoeffs ρ T T₁ ↔
      IsCompatibilityEq ρ T T₁ ∧ IsCompatibilityEq ρ T₁ T ∧ IsRelRotaBaxter ρ T₁ := by rfl

/-- Eq. (5.1) is equivalent to `T₁` being a `1`-cocycle for `T` (`∂¹ T₁ = 0`). -/
theorem isCompatibilityEq_iff_mem_relRBCocycle1 {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T) (T₁ : V →ₗ[R] L) :
    IsCompatibilityEq ρ T T₁ ↔ T₁ ∈ relRBCocycle1 ρ hT := by
  rw [mem_relRBCocycle1_iff, isCompatibilityEq_iff]
  constructor
  · intro h
    ext u v w
    have hu := sub_eq_zero.mpr (h u v w)
    simp only [relRBCoboundary1_apply, LinearMap.zero_apply]
    rw [← hu]
    simp only [map_add]
    abel
  · intro h u v w
    have h0 := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h u) v) w
    simp only [relRBCoboundary1_apply, LinearMap.zero_apply] at h0
    apply sub_eq_zero.mp
    rw [← h0]
    simp only [map_add]
    abel

private theorem rbDefectTriple_add_smul {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T T₁ : V →ₗ[R] L) (t : R) (u v w : V) :
    rbDefectTriple ρ (T + t • T₁) u v w =
      rbDefectTriple ρ T u v w +
      t • (𝒯.triple (T u) (T v) (T₁ w) + 𝒯.triple (T u) (T₁ v) (T w) +
        𝒯.triple (T₁ u) (T v) (T w) -
        (T (ρ.l (T u) (T₁ v) w + ρ.m (T u) (T₁ w) v + ρ.r (T v) (T₁ w) u) +
          T (ρ.l (T₁ u) (T v) w + ρ.m (T₁ u) (T w) v + ρ.r (T₁ v) (T w) u) +
          T₁ (ρ.l (T u) (T v) w + ρ.m (T u) (T w) v + ρ.r (T v) (T w) u))) +
      (t * t) • (𝒯.triple (T₁ u) (T₁ v) (T w) + 𝒯.triple (T₁ u) (T v) (T₁ w) +
        𝒯.triple (T u) (T₁ v) (T₁ w) -
        (T₁ (ρ.l (T₁ u) (T v) w + ρ.m (T₁ u) (T w) v + ρ.r (T₁ v) (T w) u) +
          T₁ (ρ.l (T u) (T₁ v) w + ρ.m (T u) (T₁ w) v + ρ.r (T v) (T₁ w) u) +
          T (ρ.l (T₁ u) (T₁ v) w + ρ.m (T₁ u) (T₁ w) v + ρ.r (T₁ v) (T₁ w) u))) +
      (t * t * t) • rbDefectTriple ρ T₁ u v w := by
  simp only [rbDefectTriple_apply, inducedTriple_apply, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, map_smul, smul_sub, smul_add, smul_smul]
  have h1 : t * (t * t) = t * t * t := by ring
  simp only [h1]
  abel

/-- Sufficiency of the coefficient equations for a linear deformation (over any commutative
ring). -/
theorem isLinearDeformation_of_coeffs {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V}
    {T T₁ : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T) (hc : IsLinearDeformationCoeffs ρ T T₁) :
    IsLinearDeformation ρ T T₁ := by
  rw [isLinearDeformation_iff]; intro t
  rw [isRelRotaBaxter_iff]; intro u v w
  rw [isLinearDeformationCoeffs_iff, isCompatibilityEq_iff, isCompatibilityEq_iff] at hc
  have hd : rbDefectTriple ρ (T + t • T₁) u v w = 0 := by
    rw [rbDefectTriple_add_smul]
    simp only [rbDefectTriple_apply, inducedTriple_apply]
    rw [sub_eq_zero.mpr ((isRelRotaBaxter_iff ρ T).mp hT u v w),
      sub_eq_zero.mpr (hc.1 u v w), sub_eq_zero.mpr (hc.2.1 u v w),
      sub_eq_zero.mpr ((isRelRotaBaxter_iff ρ T₁).mp hc.2.2 u v w)]
    simp
  rwa [rbDefectTriple_apply, inducedTriple_apply, sub_eq_zero] at hd

private theorem eq_zero_of_mul_add_sq_add_cube {F : Type u} [Field F] {M : Type*}
    [AddCommGroup M] [Module F M]
    (hF : ∃ a b c : F, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c)
    {x₁ x₂ x₃ : M} (hpoly : ∀ t : F, t • x₁ + (t * t) • x₂ + (t * t * t) • x₃ = 0) :
    x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 := by
  rcases hF with ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
  have hdiv : ∀ t : F, t ≠ 0 → x₁ + t • x₂ + (t * t) • x₃ = 0 := fun t ht ↦ by
    have h := congrArg (t⁻¹ • ·) (hpoly t)
    simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ ht, one_smul] at h
    rw [show t⁻¹ * (t * t) = t by rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul],
      show t⁻¹ * (t * t * t) = t * t by
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]] at h
    exact h
  have ha' := hdiv a ha; have hb' := hdiv b hb; have hc' := hdiv c hc
  have hpair : ∀ s t : F, s ≠ t →
      x₁ + s • x₂ + (s * s) • x₃ = 0 → x₁ + t • x₂ + (t * t) • x₃ = 0 →
      x₂ + (s + t) • x₃ = 0 := fun s t hst hs ht ↦ by
    have hdiff : (s - t) • x₂ + (s * s - t * t) • x₃ = 0 := by
      calc (s - t) • x₂ + (s * s - t * t) • x₃
          = (x₁ + s • x₂ + (s * s) • x₃) - (x₁ + t • x₂ + (t * t) • x₃) := by
              simp only [sub_smul]; abel
        _ = 0 := by rw [hs, ht, sub_self]
    have hmul := congrArg ((s - t)⁻¹ • ·) hdiff
    have hne : s - t ≠ 0 := sub_ne_zero.mpr hst
    simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ hne, one_smul] at hmul
    rwa [show (s - t)⁻¹ * (s * s - t * t) = s + t by
      rw [show s * s - t * t = (s - t) * (s + t) by ring, ← mul_assoc,
        inv_mul_cancel₀ hne, one_mul]] at hmul
  have hab' := hpair a b hab ha' hb'
  have hac' := hpair a c hac ha' hc'
  have hx3 : x₃ = 0 := by
    have hdiff : (b - c) • x₃ = 0 := by
      calc (b - c) • x₃ = (x₂ + (a + b) • x₃) - (x₂ + (a + c) • x₃) := by
            simp only [add_smul, sub_smul]; abel
        _ = 0 := by rw [hab', hac', sub_self]
    have hmul := congrArg ((b - c)⁻¹ • ·) hdiff
    simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hbc)] using hmul
  have hx2 : x₂ = 0 := by simpa [hx3] using hab'
  exact ⟨by simpa [hx2, hx3] using ha', hx2, hx3⟩

/-- Over any field with at least `4` elements (possessing three pairwise distinct nonzero scalars
`a, b, c`), `T₁` generates a linear deformation of `T` if and only if the three coefficient
identities of Section 5 hold (`T₁ ∈ Z¹_T(V, L)`, compatibility of `(T₁, T)`, and `T₁` relative
Rota–Baxter). -/
theorem isLinearDeformation_iff_coeffs_of_three_nonzero {F : Type u} [Field F]
    {L' : Type v} {V' : Type w} [AddCommGroup L'] [Module F L']
    [AddCommGroup V'] [Module F V']
    {𝒯 : LeibnizTriple.Algebra F L'} {ρ : 𝒯.Rep V'} {T T₁ : V' →ₗ[F] L'}
    (hF : ∃ a b c : F, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hT : IsRelRotaBaxter ρ T) :
    IsLinearDeformation ρ T T₁ ↔ IsLinearDeformationCoeffs ρ T T₁ := by
  constructor
  · intro hdef
    rw [isLinearDeformation_iff] at hdef
    rw [isLinearDeformationCoeffs_iff, isCompatibilityEq_iff, isCompatibilityEq_iff,
      isRelRotaBaxter_iff]
    have hcoeff : ∀ u v w : V',
        _ = (0 : L') ∧ _ = (0 : L') ∧ rbDefectTriple ρ T₁ u v w = 0 := fun u v w ↦ by
      refine eq_zero_of_mul_add_sq_add_cube hF fun t ↦ ?_
      have h0 : rbDefectTriple ρ T u v w = 0 := by
        rw [rbDefectTriple_apply, inducedTriple_apply, sub_eq_zero]
        exact (isRelRotaBaxter_iff ρ T).mp hT u v w
      have ht : rbDefectTriple ρ (T + t • T₁) u v w = 0 := by
        rw [rbDefectTriple_apply, inducedTriple_apply, sub_eq_zero]
        exact (isRelRotaBaxter_iff ρ _).mp (hdef t) u v w
      have hexp := rbDefectTriple_add_smul ρ T T₁ t u v w
      rw [ht, h0, zero_add] at hexp
      exact hexp.symm
    refine ⟨fun u v w ↦ sub_eq_zero.mp (hcoeff u v w).1,
      fun u v w ↦ sub_eq_zero.mp (hcoeff u v w).2.1, fun u v w ↦ ?_⟩
    have h3 := (hcoeff u v w).2.2
    rwa [rbDefectTriple_apply, inducedTriple_apply, sub_eq_zero] at h3
  · exact isLinearDeformation_of_coeffs hT

/-- Definition 5.3 (i): two linear deformations `T + t • T₁` and `T + t • T₂` are equivalent if
there exist `x, y ∈ L` such that for all `t : R`, the pair
`(id_L + t • (R_{(x, y)} - R_{(y, x)}), id_V + t • (r(x, y) - r(y, x)))` is a homomorphism from
`T + t • T₂` to `T + t • T₁`. -/
def LinearDeformationEquiv {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T T₁ T₂ : V →ₗ[R] L) : Prop :=
  ∃ x y : L, ∀ t : R, ∃ e : RelRBHom ρ (T + t • T₂) (T + t • T₁),
    e.phiL.toLinearMap = LinearMap.id + t • (𝒯.rightMul x y - 𝒯.rightMul y x) ∧
    e.phiV = LinearMap.id + t • (ρ.r x y - ρ.r y x)

/-- Definitional unfolding of `LinearDeformationEquiv`. -/
theorem linearDeformationEquiv_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T T₁ T₂ : V →ₗ[R] L) :
    LinearDeformationEquiv ρ T T₁ T₂ =
      (∃ x y : L, ∀ t : R, ∃ e : RelRBHom ρ (T + t • T₂) (T + t • T₁),
        e.phiL.toLinearMap = LinearMap.id + t • (𝒯.rightMul x y - 𝒯.rightMul y x) ∧
        e.phiV = LinearMap.id + t • (ρ.r x y - ρ.r y x)) := by rfl

/-- Characterization of `LinearDeformationEquiv`. -/
theorem linearDeformationEquiv_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T T₁ T₂ : V →ₗ[R] L) :
    LinearDeformationEquiv ρ T T₁ T₂ ↔
      ∃ x y : L, ∀ t : R, ∃ e : RelRBHom ρ (T + t • T₂) (T + t • T₁),
        e.phiL.toLinearMap = LinearMap.id + t • (𝒯.rightMul x y - 𝒯.rightMul y x) ∧
        e.phiV = LinearMap.id + t • (ρ.r x y - ρ.r y x) := by rfl

/-- Unpacked five-equation characterization of `LinearDeformationEquiv`. -/
theorem linearDeformationEquiv_iff_eqs {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T T₁ T₂ : V →ₗ[R] L) :
    LinearDeformationEquiv ρ T T₁ T₂ ↔
      ∃ x y : L, ∀ t : R,
        let φL : L →ₗ[R] L := LinearMap.id + t • (𝒯.rightMul x y - 𝒯.rightMul y x)
        let φV : V →ₗ[R] V := LinearMap.id + t • (ρ.r x y - ρ.r y x)
        (∀ a b c : L, φL (𝒯.triple a b c) = 𝒯.triple (φL a) (φL b) (φL c)) ∧
        (T + t • T₁).comp φV = φL.comp (T + t • T₂) ∧
        (∀ (a b : L) (v : V), φV (ρ.l a b v) = ρ.l (φL a) (φL b) (φV v)) ∧
        (∀ (a b : L) (v : V), φV (ρ.m a b v) = ρ.m (φL a) (φL b) (φV v)) ∧
        (∀ (a b : L) (v : V), φV (ρ.r a b v) = ρ.r (φL a) (φL b) (φV v)) := by
  rw [linearDeformationEquiv_iff]
  constructor
  · rintro ⟨x, y, ht⟩
    refine ⟨x, y, fun t ↦ ?_⟩
    rcases ht t with ⟨e, heL, heV⟩
    have hL : ∀ z : L,
        e.phiL z = (LinearMap.id + t • (𝒯.rightMul x y - 𝒯.rightMul y x) : L →ₗ[R] L) z :=
      fun z ↦ by rw [← LeibnizTriple.Hom.coe_toLinearMap]; exact DFunLike.congr_fun heL z
    exact ⟨fun a b c ↦ by simpa only [hL] using e.phiL.map_triple a b c,
      by simpa only [heL, heV] using e.comm,
      fun a b v ↦ by simpa only [heV, hL] using e.map_l a b v,
      fun a b v ↦ by simpa only [heV, hL] using e.map_m a b v,
      fun a b v ↦ by simpa only [heV, hL] using e.map_r a b v⟩
  · rintro ⟨x, y, ht⟩
    refine ⟨x, y, fun t ↦ ?_⟩
    rcases ht t with ⟨htriple, hcomm, hl, hm, hr⟩
    exact ⟨{
      phiL := { toLinearMap := _, map_triple' := htriple }
      phiV := _, comm := hcomm, map_l := hl, map_m := hm, map_r := hr }, rfl, rfl⟩

/-- Reflexivity of `LinearDeformationEquiv` via `x = 0, y = 0`. -/
theorem linearDeformationEquiv_refl {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T T₁ : V →ₗ[R] L) : LinearDeformationEquiv ρ T T₁ T₁ := by
  rw [linearDeformationEquiv_iff]
  exact ⟨0, 0, fun t ↦ ⟨RelRBHom.id ρ (T + t • T₁), by ext a; simp, by ext v; simp⟩⟩

/-- Definition 5.3 (ii): a linear deformation `T + t • T₁` is trivial if it is equivalent to the
constant deformation `T + t • 0`. -/
def IsTrivialLinearDeformation {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T T₁ : V →ₗ[R] L) : Prop :=
  LinearDeformationEquiv ρ T 0 T₁

/-- Definitional unfolding of `IsTrivialLinearDeformation`. -/
theorem isTrivialLinearDeformation_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T T₁ : V →ₗ[R] L) :
    IsTrivialLinearDeformation ρ T T₁ = LinearDeformationEquiv ρ T 0 T₁ := by rfl

@[simp, grind =]
theorem isTrivialLinearDeformation_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T T₁ : V →ₗ[R] L) :
    IsTrivialLinearDeformation ρ T T₁ ↔ LinearDeformationEquiv ρ T 0 T₁ := by rfl

/-- The constant deformation `T + t • 0` is always trivial. -/
theorem isTrivialLinearDeformation_zero {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T : V →ₗ[R] L) : IsTrivialLinearDeformation ρ T 0 :=
  linearDeformationEquiv_refl ρ T 0

private theorem eq_zero_of_mul_add_sq_mul {F : Type u} [Field F] {M : Type*}
    [AddCommGroup M] [Module F M] (hc : ∃ c : F, c ≠ 0 ∧ c ≠ 1) {A B : M}
    (hpoly : ∀ t : F, t • A + (t * t) • B = 0) : A = 0 ∧ B = 0 := by
  rcases hc with ⟨c, hc0, hc1⟩
  have h1 : A + B = 0 := by simpa using hpoly 1
  have hc' : A + c • B = 0 := by
    have h := congrArg (c⁻¹ • ·) (hpoly c)
    simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ hc0, one_smul] at h
    rwa [show c⁻¹ * (c * c) = c by rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]] at h
  have hB : B = 0 := by
    have hdiff : (c - 1) • B = 0 := by
      calc (c - 1) • B = (A + c • B) - (A + B) := by simp only [sub_smul, one_smul]; abel
        _ = 0 := by rw [hc', h1, sub_self]
    simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hc1)] using congrArg ((c - 1)⁻¹ • ·) hdiff
  exact ⟨by simpa [hB] using h1, hB⟩

private theorem eq_zero_of_sq_mul_add_cube_mul {F : Type u} [Field F] {M : Type*}
    [AddCommGroup M] [Module F M] (hc : ∃ c : F, c ≠ 0 ∧ c ≠ 1) {Q C : M}
    (hpoly : ∀ t : F, (t * t) • Q + (t * t * t) • C = 0) : Q = 0 ∧ C = 0 := by
  refine eq_zero_of_mul_add_sq_mul hc fun t ↦ ?_
  by_cases ht : t = 0
  · subst ht; simp
  · have h := congrArg (t⁻¹ • ·) (hpoly t)
    simp only [smul_add, smul_smul, smul_zero] at h
    rwa [show t⁻¹ * (t * t) = t by rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul],
      show t⁻¹ * (t * t * t) = t * t by
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]] at h

private theorem trilinear_equiv_sq_cube {F : Type u} [Field F]
    {L' : Type v} {M : Type*} [AddCommGroup L'] [Module F L'] [AddCommGroup M] [Module F M]
    (hc : ∃ c : F, c ≠ 0 ∧ c ≠ 1) (Φ : L' →ₗ[F] L' →ₗ[F] (M →ₗ[F] M))
    (DL : L' →ₗ[F] L') (DM : M →ₗ[F] M)
    (hder : ∀ (a b : L') (m : M),
      DM (Φ a b m) = Φ (DL a) b m + Φ a (DL b) m + Φ a b (DM m))
    (heq : ∀ (t : F) (a b : L') (m : M),
      (LinearMap.id + t • DM : M →ₗ[F] M) (Φ a b m) =
        Φ ((LinearMap.id + t • DL : L' →ₗ[F] L') a)
          ((LinearMap.id + t • DL : L' →ₗ[F] L') b)
          ((LinearMap.id + t • DM : M →ₗ[F] M) m)) :
    (∀ (a b : L') (m : M),
      Φ a (DL b) (DM m) + Φ (DL a) b (DM m) + Φ (DL a) (DL b) m = 0) ∧
    (∀ (a b : L') (m : M), Φ (DL a) (DL b) (DM m) = 0) := by
  have hall (a b : L') (m : M) :
      Φ a (DL b) (DM m) + Φ (DL a) b (DM m) + Φ (DL a) (DL b) m = 0 ∧
      Φ (DL a) (DL b) (DM m) = 0 := by
    refine eq_zero_of_sq_mul_add_cube_mul hc fun t ↦ ?_
    have ht := sub_eq_zero.mpr (heq t a b m).symm
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
      smul_add, smul_smul, hder] at ht
    rw [← ht, show t * (t * t) = t * t * t by ring]
    simp only [smul_add]
    abel
  exact ⟨fun a b m ↦ (hall a b m).1, fun a b m ↦ (hall a b m).2⟩

/-- Section 5 polynomial coefficient equations (`main.tex:703–740`) extracted from an
equivalence of linear deformations over any field with `|F| ≥ 3`. -/
theorem linearDeformationEquiv_coeff_eqs {F : Type u} [Field F]
    {L' : Type v} {V' : Type w} [AddCommGroup L'] [Module F L']
    [AddCommGroup V'] [Module F V']
    {𝒯 : LeibnizTriple.Algebra F L'} {ρ : 𝒯.Rep V'} {T T₁ T₂ : V' →ₗ[F] L'}
    (hc : ∃ c : F, c ≠ 0 ∧ c ≠ 1)
    (heq : LinearDeformationEquiv ρ T T₁ T₂) :
    ∃ x y : L',
      let DL := 𝒯.rightMul x y - 𝒯.rightMul y x
      let DV := ρ.r x y - ρ.r y x
      T₂ - T₁ = innerCocycle ρ T x y ∧
      (∀ v : V', T₁ (DV v) = DL (T₂ v)) ∧
      (∀ a b c : L', 𝒯.triple a (DL b) (DL c) + 𝒯.triple (DL a) b (DL c) +
        𝒯.triple (DL a) (DL b) c = 0) ∧
      (∀ a b c : L', 𝒯.triple (DL a) (DL b) (DL c) = 0) ∧
      (∀ (a b : L') (v : V'),
        ρ.r a (DL b) (DV v) + ρ.r (DL a) b (DV v) + ρ.r (DL a) (DL b) v = 0) ∧
      (∀ (a b : L') (v : V'), ρ.r (DL a) (DL b) (DV v) = 0) ∧
      (∀ (a b : L') (v : V'),
        ρ.m a (DL b) (DV v) + ρ.m (DL a) b (DV v) + ρ.m (DL a) (DL b) v = 0) ∧
      (∀ (a b : L') (v : V'), ρ.m (DL a) (DL b) (DV v) = 0) ∧
      (∀ (a b : L') (v : V'),
        ρ.l a (DL b) (DV v) + ρ.l (DL a) b (DV v) + ρ.l (DL a) (DL b) v = 0) ∧
      (∀ (a b : L') (v : V'), ρ.l (DL a) (DL b) (DV v) = 0) := by
  rcases (linearDeformationEquiv_iff_eqs ρ T T₁ T₂).mp heq with ⟨x, y, ht⟩
  refine ⟨x, y, ?_⟩
  dsimp only
  set DL : L' →ₗ[F] L' := 𝒯.rightMul x y - 𝒯.rightMul y x
  set DV : V' →ₗ[F] V' := ρ.r x y - ρ.r y x
  have hDL_eq : DL = -𝒯.innerRightDeriv x y := by ext z; simp [DL, innerRightDeriv_apply]
  have hDV_eq : DV = -(ρ.r y x - ρ.r x y) := by ext v; simp [DV]
  have hDL_der : ∀ a b c : L',
      DL (𝒯.triple a b c) = 𝒯.triple (DL a) b c + 𝒯.triple a (DL b) c + 𝒯.triple a b (DL c) :=
    fun a b c ↦ by
      have h := (𝒯.isDerivation_iff (𝒯.innerRightDeriv x y)).mp
        (𝒯.isDerivation_innerRightDeriv x y) a b c
      simp only [hDL_eq, LinearMap.neg_apply, map_neg, h]; abel
  have hDV_r : ∀ (a b : L') (v : V'),
      DV (ρ.r a b v) = ρ.r (DL a) b v + ρ.r a (DL b) v + ρ.r a b (DV v) := fun a b v ↦ by
    simp only [hDV_eq, hDL_eq, LinearMap.neg_apply, map_neg, ρ.innerRightDeriv_r x y a b v]; abel
  have hDV_m : ∀ (a b : L') (v : V'),
      DV (ρ.m a b v) = ρ.m (DL a) b v + ρ.m a (DL b) v + ρ.m a b (DV v) := fun a b v ↦ by
    simp only [hDV_eq, hDL_eq, LinearMap.neg_apply, map_neg, ρ.innerRightDeriv_m x y a b v]; abel
  have hDV_l : ∀ (a b : L') (v : V'),
      DV (ρ.l a b v) = ρ.l (DL a) b v + ρ.l a (DL b) v + ρ.l a b (DV v) := fun a b v ↦ by
    simp only [hDV_eq, hDL_eq, LinearMap.neg_apply, map_neg, ρ.innerRightDeriv_l x y a b v]; abel
  have hcomm_pair : ∀ v : V',
      (T₂ - T₁) v - innerCocycle ρ T x y v = 0 ∧ DL (T₂ v) - T₁ (DV v) = 0 := fun v ↦ by
    refine eq_zero_of_mul_add_sq_mul hc fun t ↦ ?_
    have hcomm := sub_eq_zero.mpr (DFunLike.congr_fun (ht t).2.1 v).symm
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_add, map_smul, smul_add, smul_smul] at hcomm
    have hinner : innerCocycle ρ T x y v = T (DV v) - DL (T v) := by
      simp [DV, DL, innerCocycle_apply]; abel
    rw [hinner, ← hcomm]
    simp only [LinearMap.sub_apply, smul_sub]
    abel
  have htriple := trilinear_equiv_sq_cube hc 𝒯.triple DL DL hDL_der (fun t ↦ (ht t).1)
  have hr := trilinear_equiv_sq_cube hc ρ.r DL DV hDV_r (fun t ↦ (ht t).2.2.2.2)
  have hm := trilinear_equiv_sq_cube hc ρ.m DL DV hDV_m (fun t ↦ (ht t).2.2.2.1)
  have hl := trilinear_equiv_sq_cube hc ρ.l DL DV hDV_l (fun t ↦ (ht t).2.2.1)
  refine ⟨?_, fun v ↦ (sub_eq_zero.mp (hcomm_pair v).2).symm,
    htriple.1, htriple.2, hr.1, hr.2, hm.1, hm.2, hl.1, hl.2⟩
  ext v; exact sub_eq_zero.mp (hcomm_pair v).1

/-- Eq. (5.2) over any field with `|F| ≥ 3`: if two linear deformations
`T + t • T₁` and `T + t • T₂` are equivalent, then `T₂ - T₁ = δ(x, y)` for some `x, y ∈ L`. -/
theorem sub_eq_innerCocycle_of_linearDeformationEquiv {F : Type u} [Field F]
    {L' : Type v} {V' : Type w} [AddCommGroup L'] [Module F L']
    [AddCommGroup V'] [Module F V']
    {𝒯 : LeibnizTriple.Algebra F L'} {ρ : 𝒯.Rep V'} {T T₁ T₂ : V' →ₗ[F] L'}
    (hc : ∃ c : F, c ≠ 0 ∧ c ≠ 1)
    (heq : LinearDeformationEquiv ρ T T₁ T₂) :
    ∃ x y : L', T₂ - T₁ = innerCocycle ρ T x y := by
  rcases linearDeformationEquiv_coeff_eqs hc heq with ⟨x, y, h, -⟩
  exact ⟨x, y, h⟩

/-- Every trivial linear deformation over a field with `|F| ≥ 3` has infinitesimal given by an
inner `1`-cocycle `δ(x, y)`. -/
theorem eq_innerCocycle_of_isTrivialLinearDeformation {F : Type u} [Field F]
    {L' : Type v} {V' : Type w} [AddCommGroup L'] [Module F L']
    [AddCommGroup V'] [Module F V']
    {𝒯 : LeibnizTriple.Algebra F L'} {ρ : 𝒯.Rep V'} {T T₁ : V' →ₗ[F] L'}
    (hc : ∃ c : F, c ≠ 0 ∧ c ≠ 1)
    (htriv : IsTrivialLinearDeformation ρ T T₁) :
    ∃ x y : L', T₁ = innerCocycle ρ T x y := by
  rw [isTrivialLinearDeformation_iff] at htriv
  simpa using sub_eq_innerCocycle_of_linearDeformationEquiv hc htriv

/-- Theorem 5.4 (repaired in `ReducedCohomology1`): if two linear deformations `T + t • T₁` and
`T + t • T₂` are equivalent over a field with `|F| ≥ 3`, then their infinitesimals `T₁, T₂`
represent the same cohomology class in `ReducedCohomology1 ρ hT = Z¹_T(V, L) / span{δ(a, b)}`. -/
theorem mkReducedCohomology1_eq_of_linearDeformationEquiv {F : Type u} [Field F]
    {L' : Type v} {V' : Type w} [AddCommGroup L'] [Module F L']
    [AddCommGroup V'] [Module F V']
    {𝒯 : LeibnizTriple.Algebra F L'} {ρ : 𝒯.Rep V'} {T : V' →ₗ[F] L'}
    (hT : IsRelRotaBaxter ρ T) (hc : ∃ c : F, c ≠ 0 ∧ c ≠ 1)
    {T₁ T₂ : V' →ₗ[F] L'} (h₁ : T₁ ∈ relRBCocycle1 ρ hT)
    (h₂ : T₂ ∈ relRBCocycle1 ρ hT)
    (heq : LinearDeformationEquiv ρ T T₁ T₂) :
    mkReducedCohomology1 ρ hT ⟨T₁, h₁⟩ = mkReducedCohomology1 ρ hT ⟨T₂, h₂⟩ := by
  rcases sub_eq_innerCocycle_of_linearDeformationEquiv hc heq with ⟨x, y, hxy⟩
  exact mkReducedCohomology1_eq_of_sub_eq_innerCocycle ρ hT ⟨T₁, h₁⟩ ⟨T₂, h₂⟩ hxy

end LinearDeformations

attribute [nolint defsWithUnderscore]
  IsLinearDeformation IsLinearDeformationCoeffs IsTrivialLinearDeformation
  LinearDeformationEquiv RelRBEquiv.instInhabited RelRBEquiv.phiL RelRBEquiv.phiV
  RelRBEquiv.refl RelRBEquiv.symm RelRBEquiv.toRelRBHom RelRBEquiv.trans
  RelRBHom.comp RelRBHom.id RelRBHom.instInhabited RelRBHom.phiL RelRBHom.phiV

end Papers.arxiv_2210_04589
