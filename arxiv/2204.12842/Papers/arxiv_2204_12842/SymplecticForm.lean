module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Plymen, "$2$-Spinors via Linear
   Algebra", arXiv:2204.12842 (v1), https://arxiv.org/abs/2204.12842. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2204_12842.ConjugateSpace

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Symplectic Forms, $\mathrm{SL}(S)$, and Conjugate Dyads

This module formalizes Section 2 (lines 340--434) of Roger Plymen, "$2$-Spinors via Linear
Algebra" (`arXiv:2204.12842v1`).

Given a $2$-dimensional complex vector space $S$ and a non-canonical isomorphism
$\varphi : \bigwedge^2 S \simeq_\mathbb{C} \mathbb{C}$, we construct the symplectic form
$\varepsilon(x, y) = \varphi(x \wedge y)$ on $S$, the special linear group
$\mathrm{SL}(S) \simeq \mathrm{SL}_2(\mathbb{C})$ acting freely and transitively on symplectic
bases (dyads), the canonical isomorphism
$\bigwedge^2 \overline{S} \simeq_\mathbb{C} \overline{\bigwedge^2 S}$, the conjugate symplectic
form $\overline{\varepsilon}(\overline{x}, \overline{y}) = \overline{\varepsilon(x, y)}$, and
the conjugate special linear action $\overline{A} \in \mathrm{SL}(\overline{S})$.

## Main declarations

- `Papers.arxiv_2204_12842.finrank_wedgeTwo`,
  `Papers.arxiv_2204_12842.basisSymplecticIso`: $\dim_\mathbb{C} \bigwedge^2 S = 1$ and the
  isomorphism $\bigwedge^2 S \simeq_\mathbb{C} \mathbb{C}$ induced by a basis $\{e_1, e_2\}$.
- `Papers.arxiv_2204_12842.symplecticForm`,
  `Papers.arxiv_2204_12842.symplecticForm_nondegenerate`,
  `Papers.arxiv_2204_12842.symplecticForm_map_left_right`: the symplectic form $\varepsilon$,
  its nondegeneracy, and $\varepsilon(Ax, Ay) = \det(A)\varepsilon(x, y)$.
- `Papers.arxiv_2204_12842.SpecialLinearS`,
  `Papers.arxiv_2204_12842.sl2EquivSpecialLinearS`,
  `Papers.arxiv_2204_12842.SymplecticDyad`,
  `Papers.arxiv_2204_12842.specialLinearS_free_transitive_dyads`: $\mathrm{SL}(S) \simeq
  \mathrm{SL}_2(\mathbb{C})$ and its free, transitive action on symplectic dyads.
- `Papers.arxiv_2204_12842.wedgeTwoConjEquiv`,
  `Papers.arxiv_2204_12842.conjSymplecticIso`,
  `Papers.arxiv_2204_12842.conjSymplecticForm`,
  `Papers.arxiv_2204_12842.conjSL`: $\bigwedge^2 \overline{S} \simeq_\mathbb{C}
  \overline{\bigwedge^2 S}$, $\overline{\varepsilon}$, $\overline{A} \in \mathrm{SL}(\overline{S})$,
  and free transitive action on dyads of $\overline{S}$.

## Source correspondence

- `main.tex` lines 340--434.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_12842

open ConjugateSpace

/-! ### Exterior square and symplectic form on $S$ (`main.tex` L340-366) -/

section SymplecticForm

/-- When $\dim_\mathbb{C} S = 2$, the exterior square $\bigwedge^2 S$ has complex dimension $1$
(`main.tex` lines 340--341). -/
theorem finrank_wedgeTwo (S : Type*) [AddCommGroup S] [Module ℂ S]
    (hS : Module.finrank ℂ S = 2) :
    Module.finrank ℂ (⋀[ℂ]^2 S) = 1 := by
  have : Module.Finite ℂ S := Module.finite_of_finrank_pos (by omega)
  rw [exteriorPower.finrank_eq, hS]
  decide

/-- A basis $\{e_1, e_2\}$ of $S$ determines the canonical isomorphism
$\varphi : \bigwedge^2 S \simeq_\mathbb{C} \mathbb{C}$ mapping $\lambda\, e_1 \wedge e_2 \mapsto
\lambda$ (`main.tex` lines 341--345). -/
noncomputable def basisSymplecticIso {S : Type*} [AddCommGroup S] [Module ℂ S]
    (e : Module.Basis (Fin 2) ℂ S) : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ :=
  e.exteriorPowerTopEquiv

theorem basisSymplecticIso_apply_ιMulti {S : Type*} [AddCommGroup S] [Module ℂ S]
    (e : Module.Basis (Fin 2) ℂ S) (v : Fin 2 → S) :
    basisSymplecticIso e (exteriorPower.ιMulti ℂ 2 v) = e.det v :=
  e.exteriorPowerTopEquiv_apply_ιMulti v

@[simp] theorem basisSymplecticIso_self {S : Type*} [AddCommGroup S] [Module ℂ S]
    (e : Module.Basis (Fin 2) ℂ S) :
    basisSymplecticIso e (exteriorPower.ιMulti ℂ 2 ![e 0, e 1]) = 1 := by
  have hv : (![e 0, e 1] : Fin 2 → S) = e := by
    ext i
    fin_cases i <;> rfl
  rw [basisSymplecticIso_apply_ιMulti, hv, Module.Basis.det_self]

/-- The symplectic form $\varepsilon(x, y) := \varphi(x \wedge y)$ associated with an isomorphism
$\varphi : \bigwedge^2 S \simeq_\mathbb{C} \mathbb{C}$ (`main.tex` lines 346--366). -/
noncomputable def symplecticForm {S : Type*} [AddCommGroup S] [Module ℂ S]
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) : LinearMap.BilinForm ℂ S :=
  LinearMap.mk₂ ℂ (fun x y ↦ φ (exteriorPower.ιMulti ℂ 2 ![x, y]))
    (fun x₁ x₂ y ↦ by
      have hupd : ![x₁ + x₂, y] = Function.update ![x₁, y] 0 (x₁ + x₂) := by
        ext i; fin_cases i <;> rfl
      have h1 : ![x₁, y] = Function.update ![x₁, y] 0 x₁ := by
        ext i; fin_cases i <;> rfl
      have h2 : ![x₂, y] = Function.update ![x₁, y] 0 x₂ := by
        ext i; fin_cases i <;> rfl
      rw [hupd, (exteriorPower.ιMulti ℂ 2).map_update_add, map_add, ← h1, ← h2])
    (fun c x y ↦ by
      have hupd : ![c • x, y] = Function.update ![x, y] 0 (c • x) := by
        ext i; fin_cases i <;> rfl
      have h1 : ![x, y] = Function.update ![x, y] 0 x := by
        ext i; fin_cases i <;> rfl
      rw [hupd, (exteriorPower.ιMulti ℂ 2).map_update_smul, map_smul, ← h1, smul_eq_mul])
    (fun x y₁ y₂ ↦ by
      have hupd : ![x, y₁ + y₂] = Function.update ![x, y₁] 1 (y₁ + y₂) := by
        ext i; fin_cases i <;> rfl
      have h1 : ![x, y₁] = Function.update ![x, y₁] 1 y₁ := by
        ext i; fin_cases i <;> rfl
      have h2 : ![x, y₂] = Function.update ![x, y₁] 1 y₂ := by
        ext i; fin_cases i <;> rfl
      rw [hupd, (exteriorPower.ιMulti ℂ 2).map_update_add, map_add, ← h1, ← h2])
    (fun c x y ↦ by
      have hupd : ![x, c • y] = Function.update ![x, y] 1 (c • y) := by
        ext i; fin_cases i <;> rfl
      have h1 : ![x, y] = Function.update ![x, y] 1 y := by
        ext i; fin_cases i <;> rfl
      rw [hupd, (exteriorPower.ιMulti ℂ 2).map_update_smul, map_smul, ← h1, smul_eq_mul])

theorem symplecticForm_apply {S : Type*} [AddCommGroup S] [Module ℂ S]
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (x y : S) :
    symplecticForm φ x y = φ (exteriorPower.ιMulti ℂ 2 ![x, y]) :=
  (rfl)

theorem symplecticForm_self {S : Type*} [AddCommGroup S] [Module ℂ S]
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (x : S) :
    symplecticForm φ x x = 0 := by
  rw [symplecticForm_apply, (exteriorPower.ιMulti ℂ 2).map_eq_zero_of_eq ![x, x] (i := 0)
    (j := 1) rfl (by decide), map_zero]

theorem symplecticForm_isAlt {S : Type*} [AddCommGroup S] [Module ℂ S]
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) : (symplecticForm φ).IsAlt :=
  symplecticForm_self φ

theorem symplecticForm_skew {S : Type*} [AddCommGroup S] [Module ℂ S]
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (x y : S) :
    symplecticForm φ x y = -symplecticForm φ y x :=
  ((symplecticForm_isAlt φ).neg_eq y x).symm

@[simp] theorem symplecticForm_basis_zero_one {S : Type*} [AddCommGroup S] [Module ℂ S]
    (e : Module.Basis (Fin 2) ℂ S) :
    symplecticForm (basisSymplecticIso e) (e 0) (e 1) = 1 := by
  rw [symplecticForm_apply, basisSymplecticIso_self]

@[simp] theorem symplecticForm_basis_one_zero {S : Type*} [AddCommGroup S] [Module ℂ S]
    (e : Module.Basis (Fin 2) ℂ S) :
    symplecticForm (basisSymplecticIso e) (e 1) (e 0) = -1 := by
  rw [symplecticForm_skew, symplecticForm_basis_zero_one]

/-- When $\dim_\mathbb{C} S = 2$, $\varepsilon$ is a nondegenerate symplectic form on $S$
(`main.tex` line 361). -/
theorem symplecticForm_nondegenerate {S : Type*} [AddCommGroup S] [Module ℂ S]
    (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    (symplecticForm φ).Nondegenerate := by
  have : Module.Finite ℂ S := Module.finite_of_finrank_pos (by omega)
  rw [(symplecticForm_isAlt φ).nondegenerate_iff_ne_zero_of_finrank_eq_two hS]
  intro h0
  have hι : ∀ v : Fin 2 → S, exteriorPower.ιMulti ℂ 2 v = 0 := fun v ↦ by
    have hv : v = ![v 0, v 1] := by
      ext i; fin_cases i <;> rfl
    rw [hv]
    apply φ.injective
    rw [map_zero, ← symplecticForm_apply, h0]
    rfl
  have htop : (⊤ : Submodule ℂ (⋀[ℂ]^2 S)) = ⊥ := by
    rw [← exteriorPower.ιMulti_span, Submodule.span_eq_bot]
    rintro _ ⟨v, rfl⟩
    exact hι v
  have h1 : Module.finrank ℂ (⋀[ℂ]^2 S) = 1 := finrank_wedgeTwo S hS
  have h0' : Module.finrank ℂ (⋀[ℂ]^2 S) = 0 := by
    rw [← finrank_top ℂ (⋀[ℂ]^2 S), htop, finrank_bot]
  omega

/-- For any linear map $A : S \to_\mathbb{C} S$ on a $2$-space,
$\varepsilon(Ax, Ay) = \det(A)\,\varepsilon(x, y)$ (`main.tex` lines 378--379, 720). -/
theorem symplecticForm_map_left_right {S : Type*} [AddCommGroup S] [Module ℂ S]
    (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (A : S →ₗ[ℂ] S) (x y : S) :
    symplecticForm φ (A x) (A y) = LinearMap.det A * symplecticForm φ x y := by
  have : Module.Finite ℂ S := Module.finite_of_finrank_pos (by omega)
  have hcomp : (A ∘ ![x, y]) = ![A x, A y] := by
    ext i; fin_cases i <;> rfl
  have hdet : exteriorPower.map 2 A = LinearMap.det A • LinearMap.id := by
    have h := LinearMap.map_exteriorPower_finrank_eq_det_smul (R := ℂ) (M := S) A
    rwa [hS] at h
  rw [symplecticForm_apply, ← hcomp, ← exteriorPower.map_apply_ιMulti, hdet,
    LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul, symplecticForm_apply]

end SymplecticForm

/-! ### $\mathrm{SL}(S)$, $\mathrm{SL}_2(\mathbb{C})$, and free transitive action on dyads
(`main.tex` L368-385) -/

section SpecialLinearGroupS

private noncomputable def glDetHom (S : Type*) [AddCommGroup S] [Module ℂ S] :
    LinearMap.GeneralLinearGroup ℂ S →* ℂ where
  toFun A := LinearMap.det (A : S →ₗ[ℂ] S)
  map_one' := by simp
  map_mul' A B := by
    change LinearMap.det (((A : S →ₗ[ℂ] S)).comp (B : S →ₗ[ℂ] S)) = _
    rw [LinearMap.det_comp]

/-- The special linear group $\mathrm{SL}(S) := \{A \in \mathrm{GL}(S) : \det(A) = 1\}$
(`main.tex` line 370). -/
noncomputable def SpecialLinearS (S : Type*) [AddCommGroup S] [Module ℂ S] :
    Subgroup (LinearMap.GeneralLinearGroup ℂ S) :=
  MonoidHom.ker (glDetHom S)

theorem mem_specialLinearS_iff {S : Type*} [AddCommGroup S] [Module ℂ S]
    (A : LinearMap.GeneralLinearGroup ℂ S) :
    A ∈ SpecialLinearS S ↔ LinearMap.det (A : S →ₗ[ℂ] S) = 1 :=
  MonoidHom.mem_ker

@[simp] theorem det_specialLinearS {S : Type*} [AddCommGroup S] [Module ℂ S]
    (A : SpecialLinearS S) :
    LinearMap.det ((A : LinearMap.GeneralLinearGroup ℂ S) : S →ₗ[ℂ] S) = 1 :=
  (mem_specialLinearS_iff (A : LinearMap.GeneralLinearGroup ℂ S)).mp A.2

theorem specialLinearS_smul_def {S : Type*} [AddCommGroup S] [Module ℂ S]
    (A : SpecialLinearS S) (x : S) :
    A • x = ((A : LinearMap.GeneralLinearGroup ℂ S) : S →ₗ[ℂ] S) x :=
  (rfl)

/-- Elements of $\mathrm{SL}(S)$ preserve the symplectic form $\varepsilon$
(`main.tex` line 380). -/
theorem symplecticForm_specialLinearS_invariant {S : Type*} [AddCommGroup S] [Module ℂ S]
    (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (A : SpecialLinearS S) (x y : S) :
    symplecticForm φ (A • x) (A • y) = symplecticForm φ x y := by
  rw [specialLinearS_smul_def, specialLinearS_smul_def, symplecticForm_map_left_right hS,
    det_specialLinearS, one_mul]

private noncomputable def sl2ToSpecialLinearSFun {S : Type*} [AddCommGroup S] [Module ℂ S]
    (e : Module.Basis (Fin 2) ℂ S) (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    SpecialLinearS S := by
  refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv ?_, ?_⟩
  · refine LinearEquiv.ofLinearMap (Matrix.toLin e e M.1)
      (Matrix.toLin e e (M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ).1) ?_ ?_
    · rw [← Matrix.toLin_mul e e e, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.toLin_one]
    · rw [← Matrix.toLin_mul e e e, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.toLin_one]
  · rw [mem_specialLinearS_iff]
    change LinearMap.det (Matrix.toLin e e M.1) = 1
    rw [LinearMap.det_toLin]
    exact M.det_coe

private theorem coe_sl2ToSpecialLinearSFun {S : Type*} [AddCommGroup S] [Module ℂ S]
    (e : Module.Basis (Fin 2) ℂ S) (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ((sl2ToSpecialLinearSFun e M : LinearMap.GeneralLinearGroup ℂ S) : S →ₗ[ℂ] S) =
      Matrix.toLin e e M.1 :=
  rfl

/-- Once a basis $\{e_1, e_2\}$ of $S$ is chosen, $\mathrm{SL}(S) \simeq \mathrm{SL}_2(\mathbb{C})$
(`main.tex` line 374), with $M \in \mathrm{SL}_2(\mathbb{C})$ acting by columns
$M e_j = \sum_i M_{ij} e_i$. -/
noncomputable def sl2EquivSpecialLinearS {S : Type*} [AddCommGroup S] [Module ℂ S]
    (e : Module.Basis (Fin 2) ℂ S) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ ≃* SpecialLinearS S where
  toFun := sl2ToSpecialLinearSFun e
  invFun A :=
    ⟨LinearMap.toMatrix e e ((A : LinearMap.GeneralLinearGroup ℂ S) : S →ₗ[ℂ] S), by
      rw [LinearMap.det_toMatrix]
      exact det_specialLinearS A⟩
  left_inv M := by
    ext i j
    have hcoe := congrArg (LinearMap.toMatrix e e) (coe_sl2ToSpecialLinearSFun e M)
    change LinearMap.toMatrix e e
      ((sl2ToSpecialLinearSFun e M : LinearMap.GeneralLinearGroup ℂ S) : S →ₗ[ℂ] S) i j = M.1 i j
    rw [hcoe, LinearMap.toMatrix_toLin]
  right_inv A := by
    let M : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
      ⟨LinearMap.toMatrix e e ((A : LinearMap.GeneralLinearGroup ℂ S) : S →ₗ[ℂ] S), by
        rw [LinearMap.det_toMatrix]
        exact det_specialLinearS A⟩
    apply Subtype.ext
    apply Units.ext
    change ((sl2ToSpecialLinearSFun e M : LinearMap.GeneralLinearGroup ℂ S) : S →ₗ[ℂ] S) = _
    rw [coe_sl2ToSpecialLinearSFun, Matrix.toLin_toMatrix]
  map_mul' M N := by
    apply Subtype.ext
    apply Units.ext
    change ((sl2ToSpecialLinearSFun e (M * N) :
        LinearMap.GeneralLinearGroup ℂ S) : S →ₗ[ℂ] S) =
      ((sl2ToSpecialLinearSFun e M : LinearMap.GeneralLinearGroup ℂ S) : S →ₗ[ℂ] S) *
        ((sl2ToSpecialLinearSFun e N : LinearMap.GeneralLinearGroup ℂ S) : S →ₗ[ℂ] S)
    rw [coe_sl2ToSpecialLinearSFun e (M * N), coe_sl2ToSpecialLinearSFun e M,
      coe_sl2ToSpecialLinearSFun e N, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.toLin_mul e e e]
    rfl

@[simp] theorem sl2EquivSpecialLinearS_apply_basis {S : Type*} [AddCommGroup S] [Module ℂ S]
    (e : Module.Basis (Fin 2) ℂ S) (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (j : Fin 2) :
    sl2EquivSpecialLinearS e M • e j = ∑ i : Fin 2, M i j • e i := by
  rw [specialLinearS_smul_def]
  change ((sl2ToSpecialLinearSFun e M : LinearMap.GeneralLinearGroup ℂ S) : S →ₗ[ℂ] S) (e j) = _
  rw [coe_sl2ToSpecialLinearSFun, Matrix.toLin_apply, e.repr_self]
  simp [Matrix.mulVec, dotProduct, Finsupp.single_apply]

/-- A symplectic basis (dyad) of $(S, \varepsilon)$: a basis $\{b_1, b_2\}$ of $S$ with
$\varepsilon(b_1, b_2) = 1$ (`main.tex` line 361). -/
@[ext]
structure SymplecticDyad {S : Type*} [AddCommGroup S] [Module ℂ S]
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) where
  /-- The underlying two-element basis of $S$. -/
  basis : Module.Basis (Fin 2) ℂ S
  /-- The symplectic normalization $\varepsilon(b_1, b_2) = 1$. -/
  symplectic_eq_one : symplecticForm φ (basis 0) (basis 1) = 1

/-- Action of $\mathrm{SL}(S)$ on symplectic dyads (`main.tex` line 384). -/
noncomputable def smulDyad {S : Type*} [AddCommGroup S] [Module ℂ S]
    (hS : Module.finrank ℂ S = 2) {φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ}
    (A : SpecialLinearS S) (d : SymplecticDyad φ) : SymplecticDyad φ where
  basis := d.basis.map (A : LinearMap.GeneralLinearGroup ℂ S).toLinearEquiv
  symplectic_eq_one := by
    simp only [Module.Basis.map_apply]
    change symplecticForm φ (A • d.basis 0) (A • d.basis 1) = 1
    rw [symplecticForm_specialLinearS_invariant hS φ A, d.symplectic_eq_one]

@[simp] theorem smulDyad_basis {S : Type*} [AddCommGroup S] [Module ℂ S]
    (hS : Module.finrank ℂ S = 2) {φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ}
    (A : SpecialLinearS S) (d : SymplecticDyad φ) (i : Fin 2) :
    (smulDyad hS A d).basis i = A • d.basis i :=
  (rfl)

theorem smulDyad_one {S : Type*} [AddCommGroup S] [Module ℂ S]
    (hS : Module.finrank ℂ S = 2) {φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ}
    (d : SymplecticDyad φ) :
    smulDyad hS (1 : SpecialLinearS S) d = d := by
  ext i
  simp [smulDyad]

theorem smulDyad_mul {S : Type*} [AddCommGroup S] [Module ℂ S]
    (hS : Module.finrank ℂ S = 2) {φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ}
    (A B : SpecialLinearS S) (d : SymplecticDyad φ) :
    smulDyad hS (A * B) d = smulDyad hS A (smulDyad hS B d) := by
  ext i
  simp [smulDyad]

/-- The `MulAction` of $\mathrm{SL}(S)$ on symplectic dyads of $(S, \varepsilon)$. -/
@[instance_reducible]
noncomputable def slDyadMulAction {S : Type*} [AddCommGroup S] [Module ℂ S]
    (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    MulAction (SpecialLinearS S) (SymplecticDyad φ) where
  smul := smulDyad hS
  one_smul := smulDyad_one hS
  mul_smul := smulDyad_mul hS

/-- $\mathrm{SL}(S)$ acts freely and transitively on the set of all symplectic dyads of
$(S, \varepsilon)$ (`main.tex` line 384). -/
theorem specialLinearS_free_transitive_dyads {S : Type*} [AddCommGroup S] [Module ℂ S]
    (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (d₁ d₂ : SymplecticDyad φ) :
    ∃! A : SpecialLinearS S, smulDyad hS A d₁ = d₂ := by
  let e : S ≃ₗ[ℂ] S := d₁.basis.equiv d₂.basis (Equiv.refl (Fin 2))
  have hdet : LinearMap.det (e : S →ₗ[ℂ] S) = 1 := by
    have hcomp : symplecticForm φ (e (d₁.basis 0)) (e (d₁.basis 1)) =
        LinearMap.det (e : S →ₗ[ℂ] S) * symplecticForm φ (d₁.basis 0) (d₁.basis 1) :=
      symplecticForm_map_left_right hS φ e (d₁.basis 0) (d₁.basis 1)
    have he0 : e (d₁.basis 0) = d₂.basis 0 := by simp [e]
    have he1 : e (d₁.basis 1) = d₂.basis 1 := by simp [e]
    rw [he0, he1, d₁.symplectic_eq_one, d₂.symplectic_eq_one, mul_one] at hcomp
    exact hcomp.symm
  let A : SpecialLinearS S :=
    ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv e, (mem_specialLinearS_iff _).mpr hdet⟩
  refine ⟨A, ?_, ?_⟩
  · ext i
    simp [A, e]
  · intro B hB
    apply Subtype.ext
    apply Units.ext
    apply LinearMap.ext
    intro x
    have hbasis : ∀ i : Fin 2,
        ((B : LinearMap.GeneralLinearGroup ℂ S) : S →ₗ[ℂ] S) (d₁.basis i) =
          ((A : LinearMap.GeneralLinearGroup ℂ S) : S →ₗ[ℂ] S) (d₁.basis i) := by
      intro i
      have hBi := congrArg (fun d : SymplecticDyad φ ↦ d.basis i) hB
      have he : ((A : LinearMap.GeneralLinearGroup ℂ S) : S →ₗ[ℂ] S) (d₁.basis i) =
          d₂.basis i := by simp [A, e]
      rw [he]
      exact hBi
    exact LinearMap.congr_fun (d₁.basis.ext hbasis) x

end SpecialLinearGroupS

/-! ### Conjugate symplectic form and $\overline{A} \in \mathrm{SL}(\overline{S})$
(`main.tex` L388-434) -/

section ConjugateSymplectic

private def conjComplexLinearEquiv : ConjugateSpace ℂ ≃ₗ[ℂ] ℂ where
  toFun x := starRingEnd ℂ x.ofConj
  invFun c := toConj (starRingEnd ℂ c)
  map_add' x y := by simp
  map_smul' c x := by simp [mul_comm]
  left_inv x := by ext; simp
  right_inv c := by simp

@[simp] private theorem conjComplexLinearEquiv_toConj (c : ℂ) :
    conjComplexLinearEquiv (toConj c) = starRingEnd ℂ c := by
  simp [conjComplexLinearEquiv]

private def altConjFwd (S : Type*) [AddCommGroup S] [Module ℂ S] :
    (ConjugateSpace S) [⋀^Fin 2]→ₗ[ℂ] ConjugateSpace (⋀[ℂ]^2 S) where
  toFun v := toConj (exteriorPower.ιMulti ℂ 2 (fun i ↦ (v i).ofConj))
  map_update_add' v i x y := by
    classical
    have hsum : (fun j ↦ (Function.update v i (x + y) j).ofConj) =
        Function.update (fun j ↦ (v j).ofConj) i (x.ofConj + y.ofConj) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    have hx : (fun j ↦ (Function.update v i x j).ofConj) =
        Function.update (fun j ↦ (v j).ofConj) i x.ofConj := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    have hy : (fun j ↦ (Function.update v i y j).ofConj) =
        Function.update (fun j ↦ (v j).ofConj) i y.ofConj := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [hsum, (exteriorPower.ιMulti ℂ 2).map_update_add, toConj_add, ← hx, ← hy]
  map_update_smul' v i c x := by
    classical
    have hsmul : (fun j ↦ (Function.update v i (c • x) j).ofConj) =
        Function.update (fun j ↦ (v j).ofConj) i ((starRingEnd ℂ c) • x.ofConj) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    have hx : (fun j ↦ (Function.update v i x j).ofConj) =
        Function.update (fun j ↦ (v j).ofConj) i x.ofConj := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [RingHom.id_apply, hsmul, (exteriorPower.ιMulti ℂ 2).map_update_smul,
      toConj_smul, starRingEnd_self_apply, ← hx]
  map_eq_zero_of_eq' v i j hv hij := by
    rw [(exteriorPower.ιMulti ℂ 2).map_eq_zero_of_eq (fun k ↦ (v k).ofConj)
      (congrArg ofConj hv) hij, toConj_zero]

private def altConjBwd (S : Type*) [AddCommGroup S] [Module ℂ S] :
    S [⋀^Fin 2]→ₗ[ℂ] ConjugateSpace (⋀[ℂ]^2 (ConjugateSpace S)) where
  toFun v := toConj (exteriorPower.ιMulti ℂ 2 (fun i ↦ toConj (v i)))
  map_update_add' v i x y := by
    classical
    have hsum : (fun j ↦ toConj (Function.update v i (x + y) j)) =
        Function.update (fun j ↦ toConj (v j)) i (toConj x + toConj y) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    have hx : (fun j ↦ toConj (Function.update v i x j)) =
        Function.update (fun j ↦ toConj (v j)) i (toConj x) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    have hy : (fun j ↦ toConj (Function.update v i y j)) =
        Function.update (fun j ↦ toConj (v j)) i (toConj y) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [hsum, (exteriorPower.ιMulti ℂ 2).map_update_add, toConj_add, ← hx, ← hy]
  map_update_smul' v i c x := by
    classical
    have hsmul : (fun j ↦ toConj (Function.update v i (c • x) j)) =
        Function.update (fun j ↦ toConj (v j)) i ((starRingEnd ℂ c) • toConj x) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    have hx : (fun j ↦ toConj (Function.update v i x j)) =
        Function.update (fun j ↦ toConj (v j)) i (toConj x) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [RingHom.id_apply, hsmul, (exteriorPower.ιMulti ℂ 2).map_update_smul,
      toConj_smul, starRingEnd_self_apply, ← hx]
  map_eq_zero_of_eq' v i j hv hij := by
    rw [(exteriorPower.ιMulti ℂ 2).map_eq_zero_of_eq (fun k ↦ toConj (v k))
      (congrArg toConj hv) hij, toConj_zero]

private noncomputable def wedgeTwoConjFwd (S : Type*) [AddCommGroup S] [Module ℂ S] :
    (⋀[ℂ]^2 (ConjugateSpace S)) →ₗ[ℂ] ConjugateSpace (⋀[ℂ]^2 S) :=
  exteriorPower.alternatingMapLinearEquiv (altConjFwd S)

@[simp] private theorem wedgeTwoConjFwd_ιMulti {S : Type*} [AddCommGroup S] [Module ℂ S]
    (v : Fin 2 → ConjugateSpace S) :
    wedgeTwoConjFwd S (exteriorPower.ιMulti ℂ 2 v) =
      toConj (exteriorPower.ιMulti ℂ 2 (fun i ↦ (v i).ofConj)) := by
  classical
  simp [wedgeTwoConjFwd, altConjFwd]

private noncomputable def wedgeTwoConjBwdAnti (S : Type*) [AddCommGroup S] [Module ℂ S] :
    (⋀[ℂ]^2 S) →ₛₗ[starRingEnd ℂ] (⋀[ℂ]^2 (ConjugateSpace S)) :=
  let bwdPre : (⋀[ℂ]^2 S) →ₗ[ℂ] ConjugateSpace (⋀[ℂ]^2 (ConjugateSpace S)) :=
    exteriorPower.alternatingMapLinearEquiv (altConjBwd S)
  { toFun := fun v ↦ (bwdPre v).ofConj
    map_add' := fun u₁ u₂ ↦ by simp
    map_smul' := fun c v ↦ by simp }

@[simp] private theorem wedgeTwoConjBwdAnti_ιMulti {S : Type*} [AddCommGroup S] [Module ℂ S]
    (v : Fin 2 → S) :
    wedgeTwoConjBwdAnti S (exteriorPower.ιMulti ℂ 2 v) =
      exteriorPower.ιMulti ℂ 2 (fun i ↦ toConj (v i)) := by
  classical
  simp [wedgeTwoConjBwdAnti, altConjBwd]

private noncomputable def wedgeTwoConjBwd (S : Type*) [AddCommGroup S] [Module ℂ S] :
    ConjugateSpace (⋀[ℂ]^2 S) →ₗ[ℂ] (⋀[ℂ]^2 (ConjugateSpace S)) where
  toFun x := wedgeTwoConjBwdAnti S x.ofConj
  map_add' x y := by simp
  map_smul' c x := by
    simp only [RingHom.id_apply, ofConj_smul, map_smulₛₗ, starRingEnd_self_apply]

@[simp] private theorem wedgeTwoConjBwd_toConj {S : Type*} [AddCommGroup S] [Module ℂ S]
    (v : ⋀[ℂ]^2 S) :
    wedgeTwoConjBwd S (toConj v) = wedgeTwoConjBwdAnti S v := by
  simp [wedgeTwoConjBwd]

/-- The canonical $\mathbb{C}$-linear isomorphism
$\bigwedge^2 \overline{S} \simeq_\mathbb{C} \overline{\bigwedge^2 S}$ (`main.tex` line 400). -/
noncomputable def wedgeTwoConjEquiv (S : Type*) [AddCommGroup S] [Module ℂ S] :
    (⋀[ℂ]^2 (ConjugateSpace S)) ≃ₗ[ℂ] ConjugateSpace (⋀[ℂ]^2 S) := by
  refine LinearEquiv.ofLinearMap (wedgeTwoConjFwd S) (wedgeTwoConjBwd S) ?_ ?_
  · apply LinearMap.ext
    intro x
    have hlin : ((toConjEquiv (⋀[ℂ]^2 S)).symm.toLinearMap ∘ₛₗ
        (wedgeTwoConjFwd S ∘ₛₗ wedgeTwoConjBwdAnti S)) = LinearMap.id := by
      apply exteriorPower.linearMap_ext
      ext v : 1
      simp
    have hu := congrArg toConj (LinearMap.congr_fun hlin x.ofConj)
    simpa [wedgeTwoConjBwd] using hu
  · apply exteriorPower.linearMap_ext
    ext v : 1
    simp

@[simp] theorem wedgeTwoConjEquiv_ιMulti {S : Type*} [AddCommGroup S] [Module ℂ S]
    (v : Fin 2 → ConjugateSpace S) :
    wedgeTwoConjEquiv S (exteriorPower.ιMulti ℂ 2 v) =
      toConj (exteriorPower.ιMulti ℂ 2 (fun i ↦ (v i).ofConj)) :=
  wedgeTwoConjFwd_ιMulti v

/-- The conjugate isomorphism $\overline{\varphi} : \bigwedge^2 \overline{S} \simeq_\mathbb{C}
\mathbb{C}$ induced by $\varphi : \bigwedge^2 S \simeq_\mathbb{C} \mathbb{C}$ (`main.tex` lines
388--395). -/
noncomputable def conjSymplecticIso {S : Type*} [AddCommGroup S] [Module ℂ S]
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) : (⋀[ℂ]^2 (ConjugateSpace S)) ≃ₗ[ℂ] ℂ :=
  (wedgeTwoConjEquiv S).trans ((conjLinearEquiv φ).trans conjComplexLinearEquiv)

@[simp] theorem conjSymplecticIso_apply_ιMulti {S : Type*} [AddCommGroup S] [Module ℂ S]
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (x y : S) :
    conjSymplecticIso φ (exteriorPower.ιMulti ℂ 2 ![toConj x, toConj y]) =
      starRingEnd ℂ (φ (exteriorPower.ιMulti ℂ 2 ![x, y])) := by
  have hfun : (fun i : Fin 2 ↦ ((![toConj x, toConj y] i).ofConj)) = ![x, y] := by
    ext i
    fin_cases i <;> simp
  simp only [conjSymplecticIso, LinearEquiv.trans_apply, wedgeTwoConjEquiv_ιMulti,
    conjLinearEquiv_apply, ofConj_toConj, conjComplexLinearEquiv_toConj]
  rw [hfun]

theorem conjSymplecticIso_basis {S : Type*} [AddCommGroup S] [Module ℂ S]
    (e : Module.Basis (Fin 2) ℂ S) :
    conjSymplecticIso (basisSymplecticIso e) = basisSymplecticIso (conjBasis e) := by
  apply LinearEquiv.toLinearMap_injective
  apply exteriorPower.linearMap_ext
  ext v : 1
  have hv : v = ![toConj (v 0).ofConj, toConj (v 1).ofConj] := by
    ext i
    fin_cases i <;> simp
  rw [hv]
  simp only [LinearMap.coe_compAlternatingMap, LinearEquiv.coe_coe, Function.comp_apply,
    conjSymplecticIso_apply_ιMulti, basisSymplecticIso_apply_ιMulti]
  rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Module.Basis.toMatrix_apply]

/-- The conjugate symplectic form $\overline{\varepsilon}$ on $\overline{S}$ (`main.tex` lines
394--405). -/
noncomputable def conjSymplecticForm {S : Type*} [AddCommGroup S] [Module ℂ S]
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) : LinearMap.BilinForm ℂ (ConjugateSpace S) :=
  symplecticForm (conjSymplecticIso φ)

theorem conjSymplecticForm_apply {S : Type*} [AddCommGroup S] [Module ℂ S]
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (x y : ConjugateSpace S) :
    conjSymplecticForm φ x y = symplecticForm (conjSymplecticIso φ) x y :=
  (rfl)

theorem conjSymplecticForm_skew {S : Type*} [AddCommGroup S] [Module ℂ S]
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (x y : ConjugateSpace S) :
    conjSymplecticForm φ x y = -conjSymplecticForm φ y x :=
  symplecticForm_skew (conjSymplecticIso φ) x y

@[simp] theorem conjSymplecticForm_toConj {S : Type*} [AddCommGroup S] [Module ℂ S]
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (x y : S) :
    conjSymplecticForm φ (toConj x) (toConj y) =
      starRingEnd ℂ (symplecticForm φ x y) := by
  rw [conjSymplecticForm_apply, symplecticForm_apply, conjSymplecticIso_apply_ιMulti,
    symplecticForm_apply]

theorem conjSymplecticForm_nondegenerate {S : Type*} [AddCommGroup S] [Module ℂ S]
    (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    (conjSymplecticForm φ).Nondegenerate :=
  symplecticForm_nondegenerate (finrank_conjugateSpace.trans hS) (conjSymplecticIso φ)

/-- The group homomorphism $\mathrm{SL}(S) \to \mathrm{SL}(\overline{S})$ sending $A$ to
$\overline{A}$ (`main.tex` line 426). -/
noncomputable def conjSL (S : Type*) [AddCommGroup S] [Module ℂ S] :
    SpecialLinearS S →* SpecialLinearS (ConjugateSpace S) where
  toFun A :=
    ⟨conjGL S (A : LinearMap.GeneralLinearGroup ℂ S), by
      rw [mem_specialLinearS_iff]
      have hdet : ((conjGL S (A : LinearMap.GeneralLinearGroup ℂ S) :
          LinearMap.GeneralLinearGroup ℂ (ConjugateSpace S)) :
          ConjugateSpace S →ₗ[ℂ] ConjugateSpace S) =
          conjLinearMap ((A : LinearMap.GeneralLinearGroup ℂ S) : S →ₗ[ℂ] S) := by
        ext x
        have hgl : ((conjGL S (A : LinearMap.GeneralLinearGroup ℂ S) :
            LinearMap.GeneralLinearGroup ℂ (ConjugateSpace S)) :
            ConjugateSpace S →ₗ[ℂ] ConjugateSpace S) x =
            (conjGL S (A : LinearMap.GeneralLinearGroup ℂ S)).toLinearEquiv x := rfl
        rw [hgl, conjGL_apply, conjLinearMap_apply, ofConj_toConj, ofConj_toConj]
        rfl
      rw [hdet, det_conjLinearMap, det_specialLinearS A, map_one]⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' A B := by
    apply Subtype.ext
    simp

@[simp] theorem conjSL_smul_toConj {S : Type*} [AddCommGroup S] [Module ℂ S]
    (A : SpecialLinearS S) (x : S) :
    conjSL S A • toConj x = toConj (A • x) := by
  change (conjGL S (A : LinearMap.GeneralLinearGroup ℂ S)).toLinearEquiv (toConj x) =
    toConj ((A : LinearMap.GeneralLinearGroup ℂ S).toLinearEquiv x)
  rw [conjGL_apply, ofConj_toConj]

theorem conjSymplecticForm_conjSL_invariant {S : Type*} [AddCommGroup S] [Module ℂ S]
    (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (A : SpecialLinearS S) (x y : ConjugateSpace S) :
    conjSymplecticForm φ (conjSL S A • x) (conjSL S A • y) = conjSymplecticForm φ x y :=
  symplecticForm_specialLinearS_invariant (finrank_conjugateSpace.trans hS)
    (conjSymplecticIso φ) (conjSL S A) x y

/-- $\mathrm{SL}(\overline{S})$ acts freely and transitively on the set of symplectic dyads of
$(\overline{S}, \overline{\varepsilon})$ (`main.tex` line 433). -/
theorem conjSL_free_transitive_dyads {S : Type*} [AddCommGroup S] [Module ℂ S]
    (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (d₁ d₂ : SymplecticDyad (conjSymplecticIso φ)) :
    ∃! B : SpecialLinearS (ConjugateSpace S),
      smulDyad (finrank_conjugateSpace.trans hS) B d₁ = d₂ :=
  specialLinearS_free_transitive_dyads (finrank_conjugateSpace.trans hS)
    (conjSymplecticIso φ) d₁ d₂

end ConjugateSymplectic

end Papers.arxiv_2204_12842
