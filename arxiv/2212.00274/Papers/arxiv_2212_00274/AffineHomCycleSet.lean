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

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2212_00274.HomCycleSet

/-!
# Affine Hom-Cycle Sets and the Three-Dimensional Matrix Twist Counterexample

This module formalizes affine binary operations $x \cdot y = \varphi(x) + \psi(y)$ on additive
commutative groups and modules, characterizing when $(X, \cdot)$ is a left quasigroup or a Rump
cycle set and when $(X, \cdot, \alpha)$ is a left Hom-quasigroup or a Hom-cycle set in terms of
commutation and commutator identities among the endomorphisms $\varphi, \psi, \alpha$. It then
constructs the explicit $3 \times 3$ matrix counterexample on $R^3$ (and over any field $F$ with
$\mathrm{char}(F) \neq 2$) exhibiting a Rump cycle set $(X, \cdot)$ with endomorphism $\alpha$
satisfying $\alpha^2(x) \cdot y = x \cdot y$ whose twisted operation
$x \cdot' y = \alpha(x) \cdot y$ forms a Hom-cycle set (and hence yields a left non-degenerate
involutive HYBE solution), while its double twist $(X, \cdot, \alpha)$ fails to be a Hom-cycle set
(and its associated Hom-quadratic map fails the Hom-Yang--Baxter equation).

## Main declarations

- `affineOp`, `isLeftQuasigroupMul_affineOp_iff`, `affineOp_hom_mul_iff`,
  `isHomLeftQuasigroupMul_affineOp_iff`, `affineOp_sq_mul_hom_iff`, `affineOp_cycle_comm_iff`,
  `isHomCycleSetMul_affineOp_iff`, `isCycleSetMul_affineOp_iff`: affine groupoid operations on
  Abelian groups and complete endomorphism characterizations of left quasigroups, left
  Hom-quasigroups, Hom-cycle sets, and Rump cycle sets.
- `isLeftQuasigroupMul_affineOp_linear_iff`, `isHomLeftQuasigroupMul_affineOp_linear_iff`,
  `isHomCycleSetMul_affineOp_linear_iff`, `isCycleSetMul_affineOp_linear_iff`: $R$-linear
  endomorphism specializations on $R$-modules.
- `ex58MatrixA`, `ex58MatrixB`, `ex58MatrixBInv`, `ex58MatrixC`, `ex58Phi`, `ex58Psi`, `ex58Alpha`,
  `ex58Op`, `ex58TwistedOp`: the $3 \times 3$ matrices, linear endomorphisms, affine cycle-set
  operation, and twisted operation on $R^3$.
- `bijective_ex58Psi`, `ex58Phi_comp_ex58Alpha`, `ex58Psi_comp_ex58Alpha`,
  `ex58Phi_comp_ex58Alpha_sq`, `ex58Phi_sq_eq_commutator`, `ex58Phi_sq_comp_ex58Alpha_ne`,
  `ex58Phi_sq_comp_ex58Alpha_ne_of_ringChar_ne_two`: endomorphism identities and non-commutation
  witness in characteristic different from $2$.
- `isCycleSetMul_ex58Op`, `isHomLeftQuasigroupMul_ex58Op`, `ex58Op_alpha_sq_left`,
  `ex58TwistedOp_alpha_left`, `isHomCycleSetMul_ex58TwistedOp`, `not_isHomCycleSetMul_ex58Op`,
  `not_isHomCycleSetMul_ex58Op_of_ringChar_ne_two`, `ex58_counterexample_of_ringChar_ne_two`:
  proof that `ex58TwistedOp` is a Hom-cycle set whereas its twist `ex58Op` is a Rump cycle set and
  left Hom-quasigroup that is not a Hom-cycle set when $2 \neq 0$.
- `ex58TwistedQuad`, `isLNDIHYBESolution_ex58TwistedQuad`, `ex58Quad`, `isHomQuadratic_ex58Quad`,
  `not_isHYBESolution_ex58Quad`, `not_isHYBESolution_ex58Quad_of_ringChar_ne_two`: HYBE solution
  consequences showing that the associated Hom-quadratic map of `ex58TwistedOp` solves HYBE while
  that of `ex58Op` fails HYBE when $2 \neq 0$.
- `exists_nontrivial_affineOp_isHomCycleSetMul`,
  `exists_nontrivial_affineOp_not_isHomCycleSetMul`,
  `exists_nontrivial_affineOp_isCycleSetMul_and_not_isHomCycleSetMul`: nontrivial positive and
  negative separation witnesses on $\mathbb{Q}^3$.

## Source correspondence

References `20221201.tex`:
- Section 4, Example 4.7 `\label{exlinearhcs}` and `[Bonatto21, Section 4.1]` (lines 763--772):
  `affineOp`, `isLeftQuasigroupMul_affineOp_iff`, `affineOp_hom_mul_iff`,
  `isHomLeftQuasigroupMul_affineOp_iff`, `affineOp_sq_mul_hom_iff`, `affineOp_cycle_comm_iff`,
  `isHomCycleSetMul_affineOp_iff`, `isCycleSetMul_affineOp_iff`,
  `isHomCycleSetMul_affineOp_linear_iff`, `isCycleSetMul_affineOp_linear_iff`.
- Section 5, Example 5.8 `\label{examMatrix}` (lines 1038--1058):
  `ex58MatrixA`, `ex58MatrixB`, `ex58MatrixBInv`, `ex58MatrixC`, `ex58Phi`, `ex58Psi`, `ex58Alpha`,
  `ex58Op`, `ex58TwistedOp`, `bijective_ex58Psi`, `ex58Phi_comp_ex58Alpha`,
  `ex58Psi_comp_ex58Alpha`, `ex58Phi_comp_ex58Alpha_sq`, `ex58Phi_sq_eq_commutator`,
  `ex58Phi_sq_comp_ex58Alpha_ne`, `ex58Phi_sq_comp_ex58Alpha_ne_of_ringChar_ne_two`,
  `isCycleSetMul_ex58Op`, `isHomLeftQuasigroupMul_ex58Op`, `ex58Op_alpha_sq_left`,
  `ex58TwistedOp_alpha_left`, `isHomCycleSetMul_ex58TwistedOp`, `not_isHomCycleSetMul_ex58Op`,
  `not_isHomCycleSetMul_ex58Op_of_ringChar_ne_two`, `ex58_counterexample_of_ringChar_ne_two`.
- Section 5, Remark 5.12 (lines 1107--1110):
  `ex58TwistedQuad`, `isLNDIHYBESolution_ex58TwistedQuad`, `ex58Quad`, `isHomQuadratic_ex58Quad`,
  `not_isHYBESolution_ex58Quad`, `not_isHYBESolution_ex58Quad_of_ringChar_ne_two`.
-/

public section

namespace Papers.arxiv_2212_00274

open YangBaxter
open scoped Papers.arxiv_2212_00274

/-! ### Section 1: Affine Groupoids, Affine Cycle Sets, and Affine Hom-Cycle Sets -/

section AffineGroupoid
variable {X : Type*} [AddCommGroup X]

/-- Affine binary operation $x \cdot y = \varphi(x) + \psi(y)$ on an additive commutative group $X$
defined by two additive endomorphisms $\varphi, \psi : X \to_+ X$. -/
@[expose] def affineOp (φ ψ : X →+ X) (x y : X) : X :=
  φ x + ψ y

/-- Definitional expansion of `affineOp` as a binary function. -/
lemma affineOp_def (φ ψ : X →+ X) :
    affineOp φ ψ = fun x y : X ↦ φ x + ψ y := rfl

/-- Pointwise evaluation of `affineOp φ ψ`. -/
@[simp, grind =]
lemma affineOp_apply (φ ψ : X →+ X) (x y : X) :
    affineOp φ ψ x y = φ x + ψ y := rfl

/-- On an additive commutative group $X$, `affineOp φ ψ` defines a left quasigroup if and only if
$\psi$ is bijective. -/
theorem isLeftQuasigroupMul_affineOp_iff (φ ψ : X →+ X) :
    IsLeftQuasigroupMul (affineOp φ ψ) ↔ Function.Bijective ψ := by
  rw [isLeftQuasigroupMul_iff]
  refine ⟨fun h ↦ ?_, fun hψ x ↦ ?_⟩
  · have h0 : affineOp φ ψ 0 = ψ := funext fun y ↦ by simp only [affineOp_apply, map_zero, zero_add]
    exact h0 ▸ h 0
  · have hx : affineOp φ ψ x = (φ x + ·) ∘ ψ := funext fun _ ↦ rfl
    rw [hx]
    exact (Equiv.addLeft (φ x)).bijective.comp hψ

/-- An additive endomorphism $\alpha : X \to_+ X$ is a magma endomorphism of `(X, affineOp φ ψ)` if
and only if $\alpha$ commutes with both $\varphi$ and $\psi$. -/
theorem affineOp_hom_mul_iff (φ ψ α : X →+ X) :
    (∀ x y : X, α (affineOp φ ψ x y) = affineOp φ ψ (α x) (α y)) ↔
      φ.comp α = α.comp φ ∧ ψ.comp α = α.comp ψ := by
  refine ⟨fun h ↦ ⟨AddMonoidHom.ext fun x ↦ ?_, AddMonoidHom.ext fun y ↦ ?_⟩,
    fun ⟨hφ, hψ⟩ x y ↦ ?_⟩
  · have hx := h x 0
    simpa only [affineOp_apply, map_zero, add_zero, AddMonoidHom.comp_apply] using hx.symm
  · have hy := h 0 y
    simpa only [affineOp_apply, map_zero, zero_add, AddMonoidHom.comp_apply] using hy.symm
  · have hφx : α (φ x) = φ (α x) := (DFunLike.congr_fun hφ x).symm
    have hψy : α (ψ y) = ψ (α y) := (DFunLike.congr_fun hψ y).symm
    simp only [affineOp_apply, map_add, hφx, hψy]

/-- `(affineOp φ ψ, α)` is a left Hom-quasigroup on $X$ if and only if $\psi$ is bijective and
$\alpha$ commutes with both $\varphi$ and $\psi$. -/
theorem isHomLeftQuasigroupMul_affineOp_iff (φ ψ α : X →+ X) :
    IsHomLeftQuasigroupMul (affineOp φ ψ) α ↔
      Function.Bijective ψ ∧ φ.comp α = α.comp φ ∧ ψ.comp α = α.comp ψ := by
  rw [isHomLeftQuasigroupMul_iff, isLeftQuasigroupMul_affineOp_iff, affineOp_hom_mul_iff]

/-- For `op = affineOp φ ψ` on an additive commutative group $X$, the identity
$\mathrm{op}(\alpha^2(x), \alpha(y)) = \mathrm{op}(x, \alpha(y))$ holds for all $x, y \in X$ if and
only if $\varphi \circ \alpha^2 = \varphi$. -/
theorem affineOp_sq_mul_hom_iff {φ ψ α : X →+ X} :
    (∀ x y : X, affineOp φ ψ (α (α x)) (α y) = affineOp φ ψ x (α y)) ↔
      φ.comp (α.comp α) = φ := by
  refine ⟨fun h ↦ AddMonoidHom.ext fun x ↦ ?_, fun h x y ↦ ?_⟩
  · have hx := h x 0
    simpa only [affineOp_apply, map_zero, add_zero, AddMonoidHom.comp_apply] using hx
  · have hx : φ (α (α x)) = φ x := DFunLike.congr_fun h x
    simp only [affineOp_apply, hx]

/-- For `op = affineOp φ ψ` on an additive commutative group $X$, the two-equation Hom-cycle law
$(x \cdot \alpha(y)) \cdot (\alpha(x) \cdot \alpha(z)) =
(y \cdot \alpha(x)) \cdot (\alpha(y) \cdot \alpha(z))$ holds for all $x, y, z \in X$ if and only if
$\varphi^2 = \varphi\psi\alpha - \psi\varphi\alpha$. -/
theorem affineOp_cycle_comm_iff {φ ψ α : X →+ X} :
    (∀ x y z : X,
      affineOp φ ψ (affineOp φ ψ x (α y)) (affineOp φ ψ (α x) (α z)) =
        affineOp φ ψ (affineOp φ ψ y (α x)) (affineOp φ ψ (α y) (α z))) ↔
      φ.comp φ = (φ.comp ψ).comp α - (ψ.comp φ).comp α := by
  refine ⟨fun h ↦ AddMonoidHom.ext fun x ↦ ?_, fun h x y z ↦ ?_⟩
  · have hx := h x 0 0
    simp only [affineOp_apply, map_zero, add_zero, zero_add] at hx
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply]
    exact eq_sub_of_add_eq hx
  · have hx : φ (φ x) = φ (ψ (α x)) - ψ (φ (α x)) := DFunLike.congr_fun h x
    have hy : φ (φ y) = φ (ψ (α y)) - ψ (φ (α y)) := DFunLike.congr_fun h y
    simp only [affineOp_apply, map_add, hx, hy]
    abel

/-- Complete characterization of affine Hom-cycle sets on an additive commutative group $X$:
`(affineOp φ ψ, α)` satisfies `IsHomCycleSetMul` if and only if $\psi$ is bijective, $\alpha$
commutes with $\varphi$ and $\psi$, $\varphi \circ \alpha^2 = \varphi$, and
$\varphi^2 = \varphi\psi\alpha - \psi\varphi\alpha$. -/
theorem isHomCycleSetMul_affineOp_iff (φ ψ α : X →+ X) :
    IsHomCycleSetMul (affineOp φ ψ) α ↔
      Function.Bijective ψ ∧
        (φ.comp α = α.comp φ ∧ ψ.comp α = α.comp ψ) ∧
        φ.comp (α.comp α) = φ ∧
        φ.comp φ = (φ.comp ψ).comp α - (ψ.comp φ).comp α := by
  refine ⟨fun h ↦ ?_, fun ⟨hψ, hcomm, hsq, hcyc⟩ ↦ ?_⟩
  · obtain ⟨hψ, hφα, hψα⟩ := (isHomLeftQuasigroupMul_affineOp_iff φ ψ α).mp h.1
    obtain ⟨h1, h2⟩ := (isHomCycleSetMul_iff_sq_comm_of_isHomLeftQuasigroupMul h.1).mp h
    exact ⟨hψ, ⟨hφα, hψα⟩, affineOp_sq_mul_hom_iff.mp h1, affineOp_cycle_comm_iff.mp h2⟩
  · have hlq : IsHomLeftQuasigroupMul (affineOp φ ψ) α :=
      (isHomLeftQuasigroupMul_affineOp_iff φ ψ α).mpr ⟨hψ, hcomm.1, hcomm.2⟩
    exact (isHomCycleSetMul_iff_sq_comm_of_isHomLeftQuasigroupMul hlq).mpr
      ⟨affineOp_sq_mul_hom_iff.mpr hsq, affineOp_cycle_comm_iff.mpr hcyc⟩

/-- Specialization at $\alpha = \mathrm{id}_X$: `affineOp φ ψ` defines a Rump cycle set on $X$ if
and only if $\psi$ is bijective and $\varphi^2 = \varphi\psi - \psi\varphi$. -/
theorem isCycleSetMul_affineOp_iff (φ ψ : X →+ X) :
    YangBaxter.IsCycleSetMul (affineOp φ ψ) ↔
      Function.Bijective ψ ∧ φ.comp φ = φ.comp ψ - ψ.comp φ := by
  rw [← isHomCycleSetMul_id_iff]
  change IsHomCycleSetMul (affineOp φ ψ) (AddMonoidHom.id X) ↔ _
  rw [isHomCycleSetMul_affineOp_iff]
  simp only [AddMonoidHom.comp_id, AddMonoidHom.id_comp, true_and]

end AffineGroupoid

section AffineModule
variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]

/-- For $R$-linear endomorphisms $\varphi, \psi : V \to_R V$, `affineOp` defines a left quasigroup
if and only if $\psi$ is bijective. -/
theorem isLeftQuasigroupMul_affineOp_linear_iff (φ ψ : V →ₗ[R] V) :
    IsLeftQuasigroupMul (affineOp φ.toAddMonoidHom ψ.toAddMonoidHom) ↔ Function.Bijective ψ :=
  isLeftQuasigroupMul_affineOp_iff φ.toAddMonoidHom ψ.toAddMonoidHom

private lemma toAddMonoidHom_eq_iff {f g : V →ₗ[R] V} :
    f.toAddMonoidHom = g.toAddMonoidHom ↔ f = g :=
  ⟨fun h ↦ LinearMap.ext fun x ↦ DFunLike.congr_fun h x, congrArg LinearMap.toAddMonoidHom⟩

/-- For $R$-linear endomorphisms $\varphi, \psi, \alpha : V \to_R V$, `(affineOp φ ψ, α)` forms a
left Hom-quasigroup if and only if $\psi$ is bijective and $\alpha$ commutes with $\varphi$ and
$\psi$. -/
theorem isHomLeftQuasigroupMul_affineOp_linear_iff (φ ψ α : V →ₗ[R] V) :
    IsHomLeftQuasigroupMul (affineOp φ.toAddMonoidHom ψ.toAddMonoidHom) α ↔
      Function.Bijective ψ ∧ φ.comp α = α.comp φ ∧ ψ.comp α = α.comp ψ := by
  have hcomp : ∀ f g : V →ₗ[R] V, f.toAddMonoidHom.comp g.toAddMonoidHom =
      (f.comp g).toAddMonoidHom := fun _ _ ↦ rfl
  change IsHomLeftQuasigroupMul (affineOp φ.toAddMonoidHom ψ.toAddMonoidHom) α.toAddMonoidHom ↔ _
  rw [isHomLeftQuasigroupMul_affineOp_iff]
  simp only [hcomp, toAddMonoidHom_eq_iff]
  rfl

/-- For $R$-linear endomorphisms $\varphi, \psi, \alpha : V \to_R V$, `(affineOp φ ψ, α)` forms a
Hom-cycle set if and only if $\psi$ is bijective, $\alpha$ commutes with $\varphi$ and $\psi$,
$\varphi \circ \alpha^2 = \varphi$, and $\varphi^2 = \varphi\psi\alpha - \psi\varphi\alpha$. -/
theorem isHomCycleSetMul_affineOp_linear_iff (φ ψ α : V →ₗ[R] V) :
    IsHomCycleSetMul (affineOp φ.toAddMonoidHom ψ.toAddMonoidHom) α ↔
      Function.Bijective ψ ∧
        (φ.comp α = α.comp φ ∧ ψ.comp α = α.comp ψ) ∧
        φ.comp (α.comp α) = φ ∧
        φ.comp φ = (φ.comp ψ).comp α - (ψ.comp φ).comp α := by
  have hcomp : ∀ f g : V →ₗ[R] V, f.toAddMonoidHom.comp g.toAddMonoidHom =
      (f.comp g).toAddMonoidHom := fun _ _ ↦ rfl
  have hsub : ∀ f g : V →ₗ[R] V, f.toAddMonoidHom - g.toAddMonoidHom =
      (f - g).toAddMonoidHom := fun _ _ ↦ rfl
  change IsHomCycleSetMul (affineOp φ.toAddMonoidHom ψ.toAddMonoidHom) α.toAddMonoidHom ↔ _
  rw [isHomCycleSetMul_affineOp_iff]
  simp only [hcomp, hsub, toAddMonoidHom_eq_iff]
  rfl

/-- For $R$-linear endomorphisms $\varphi, \psi : V \to_R V$, `affineOp φ ψ` defines a Rump cycle
set on $V$ if and only if $\psi$ is bijective and $\varphi^2 = \varphi\psi - \psi\varphi$. -/
theorem isCycleSetMul_affineOp_linear_iff (φ ψ : V →ₗ[R] V) :
    YangBaxter.IsCycleSetMul (affineOp φ.toAddMonoidHom ψ.toAddMonoidHom) ↔
      Function.Bijective ψ ∧ φ.comp φ = φ.comp ψ - ψ.comp φ := by
  have hcomp : ∀ f g : V →ₗ[R] V, f.toAddMonoidHom.comp g.toAddMonoidHom =
      (f.comp g).toAddMonoidHom := fun _ _ ↦ rfl
  have hsub : ∀ f g : V →ₗ[R] V, f.toAddMonoidHom - g.toAddMonoidHom =
      (f - g).toAddMonoidHom := fun _ _ ↦ rfl
  rw [isCycleSetMul_affineOp_iff]
  simp only [hcomp, hsub, toAddMonoidHom_eq_iff]
  rfl

end AffineModule

/-! ### Section 2: Three-Dimensional Matrix Twist Counterexample -/

section MatrixCounterexample

/-- Strictly upper-triangular nilpotent $3 \times 3$ shift matrix $A$ with $A_{0,1} = A_{1,2} = 1$
and $0$ elsewhere. -/
@[expose] def ex58MatrixA (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨2, _⟩ => 1
    | _, _ => 0

/-- Definitional formula for `ex58MatrixA`. -/
lemma ex58MatrixA_def (R : Type*) [CommRing R] :
    ex58MatrixA R = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | ⟨0, _⟩, ⟨1, _⟩ => 1
      | ⟨1, _⟩, ⟨2, _⟩ => 1
      | _, _ => 0 := rfl

/-- Entrywise evaluation of `ex58MatrixA`. -/
@[simp, grind =]
lemma ex58MatrixA_apply (R : Type*) [CommRing R] (i j : Fin 3) :
    ex58MatrixA R i j = if (i, j) = (0, 1) ∨ (i, j) = (1, 2) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Unipotent upper-triangular $3 \times 3$ matrix $B = I_3 + E_{1,2}$. -/
@[expose] def ex58MatrixB (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨2, _⟩ => 1
    | ⟨2, _⟩, ⟨2, _⟩ => 1
    | _, _ => 0

/-- Definitional formula for `ex58MatrixB`. -/
lemma ex58MatrixB_def (R : Type*) [CommRing R] :
    ex58MatrixB R = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1
      | ⟨1, _⟩, ⟨1, _⟩ => 1
      | ⟨1, _⟩, ⟨2, _⟩ => 1
      | ⟨2, _⟩, ⟨2, _⟩ => 1
      | _, _ => 0 := rfl

/-- Entrywise evaluation of `ex58MatrixB`. -/
@[simp, grind =]
lemma ex58MatrixB_apply (R : Type*) [CommRing R] (i j : Fin 3) :
    ex58MatrixB R i j = if i = j ∨ (i, j) = (1, 2) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Explicit inverse $B^{-1} = I_3 - E_{1,2}$ of `ex58MatrixB`. -/
@[expose] def ex58MatrixBInv (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨2, _⟩ => -1
    | ⟨2, _⟩, ⟨2, _⟩ => 1
    | _, _ => 0

/-- Definitional formula for `ex58MatrixBInv`. -/
lemma ex58MatrixBInv_def (R : Type*) [CommRing R] :
    ex58MatrixBInv R = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1
      | ⟨1, _⟩, ⟨1, _⟩ => 1
      | ⟨1, _⟩, ⟨2, _⟩ => -1
      | ⟨2, _⟩, ⟨2, _⟩ => 1
      | _, _ => 0 := rfl

/-- Entrywise evaluation of `ex58MatrixBInv`. -/
@[simp, grind =]
lemma ex58MatrixBInv_apply (R : Type*) [CommRing R] (i j : Fin 3) :
    ex58MatrixBInv R i j = if i = j then 1 else if (i, j) = (1, 2) then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Upper-triangular $3 \times 3$ matrix $C = -I_3 + E_{0,2}$. -/
@[expose] def ex58MatrixC (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => -1
    | ⟨0, _⟩, ⟨2, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩ => -1
    | ⟨2, _⟩, ⟨2, _⟩ => -1
    | _, _ => 0

/-- Definitional formula for `ex58MatrixC`. -/
lemma ex58MatrixC_def (R : Type*) [CommRing R] :
    ex58MatrixC R = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => -1
      | ⟨0, _⟩, ⟨2, _⟩ => 1
      | ⟨1, _⟩, ⟨1, _⟩ => -1
      | ⟨2, _⟩, ⟨2, _⟩ => -1
      | _, _ => 0 := rfl

/-- Entrywise evaluation of `ex58MatrixC`. -/
@[simp, grind =]
lemma ex58MatrixC_apply (R : Type*) [CommRing R] (i j : Fin 3) :
    ex58MatrixC R i j = if i = j then -1 else if (i, j) = (0, 2) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Right-inverse matrix identity `ex58MatrixB R * ex58MatrixBInv R = 1`. -/
@[simp]
theorem ex58MatrixB_mul_ex58MatrixBInv (R : Type*) [CommRing R] :
    ex58MatrixB R * ex58MatrixBInv R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, ex58MatrixB_apply,
      ex58MatrixBInv_apply, Matrix.one_apply] <;>
    dsimp <;>
    simp only [mul_zero, mul_one, mul_neg, neg_zero, add_zero, zero_add, neg_add_cancel]

/-- Left-inverse matrix identity `ex58MatrixBInv R * ex58MatrixB R = 1`. -/
@[simp]
theorem ex58MatrixBInv_mul_ex58MatrixB (R : Type*) [CommRing R] :
    ex58MatrixBInv R * ex58MatrixB R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, ex58MatrixB_apply,
      ex58MatrixBInv_apply, Matrix.one_apply] <;>
    dsimp <;>
    simp only [mul_zero, mul_one, add_zero, zero_add, add_neg_cancel]

private lemma ex58MatrixA_mul_ex58MatrixC (R : Type*) [CommRing R] :
    ex58MatrixA R * ex58MatrixC R = ex58MatrixC R * ex58MatrixA R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, ex58MatrixA_apply,
      ex58MatrixC_apply] <;>
    dsimp <;>
    simp only [mul_zero, mul_one, mul_neg, neg_zero, add_zero, zero_add]

private lemma ex58MatrixB_mul_ex58MatrixC (R : Type*) [CommRing R] :
    ex58MatrixB R * ex58MatrixC R = ex58MatrixC R * ex58MatrixB R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, ex58MatrixB_apply,
      ex58MatrixC_apply] <;>
    dsimp <;>
    simp only [mul_zero, mul_one, mul_neg, neg_zero, add_zero, zero_add]

private lemma ex58MatrixA_mul_ex58MatrixC_sq (R : Type*) [CommRing R] :
    ex58MatrixA R * (ex58MatrixC R * ex58MatrixC R) = ex58MatrixA R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, ex58MatrixA_apply,
      ex58MatrixC_apply] <;>
    dsimp <;>
    simp only [mul_zero, zero_mul, mul_one, mul_neg, neg_neg, neg_zero, add_zero, zero_add]

private lemma ex58MatrixA_sq_eq_commutator (R : Type*) [CommRing R] :
    ex58MatrixA R * ex58MatrixA R =
      ex58MatrixA R * ex58MatrixB R - ex58MatrixB R * ex58MatrixA R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_three, Fin.isValue,
      ex58MatrixA_apply, ex58MatrixB_apply] <;>
    dsimp <;>
    simp only [mul_zero, mul_one, add_zero, zero_add, sub_zero, sub_self]

/-- Linear endomorphism $\varphi : R^3 \to_R R^3$ defined by left multiplication by
`ex58MatrixA R`. -/
@[expose] def ex58Phi (R : Type*) [CommRing R] : (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  Matrix.mulVecLin (ex58MatrixA R)

/-- Definitional formula for `ex58Phi`. -/
lemma ex58Phi_def (R : Type*) [CommRing R] :
    ex58Phi R = Matrix.mulVecLin (ex58MatrixA R) := rfl

/-- Evaluation of `ex58Phi` as matrix-vector multiplication. -/
@[simp, grind =]
lemma ex58Phi_apply (R : Type*) [CommRing R] (x : Fin 3 → R) :
    ex58Phi R x = (ex58MatrixA R).mulVec x := rfl

/-- Linear endomorphism $\psi : R^3 \to_R R^3$ defined by left multiplication by
`ex58MatrixB R`. -/
@[expose] def ex58Psi (R : Type*) [CommRing R] : (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  Matrix.mulVecLin (ex58MatrixB R)

/-- Definitional formula for `ex58Psi`. -/
lemma ex58Psi_def (R : Type*) [CommRing R] :
    ex58Psi R = Matrix.mulVecLin (ex58MatrixB R) := rfl

/-- Evaluation of `ex58Psi` as matrix-vector multiplication. -/
@[simp, grind =]
lemma ex58Psi_apply (R : Type*) [CommRing R] (x : Fin 3 → R) :
    ex58Psi R x = (ex58MatrixB R).mulVec x := rfl

/-- Linear endomorphism $\alpha : R^3 \to_R R^3$ defined by left multiplication by
`ex58MatrixC R`. -/
@[expose] def ex58Alpha (R : Type*) [CommRing R] : (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  Matrix.mulVecLin (ex58MatrixC R)

/-- Definitional formula for `ex58Alpha`. -/
lemma ex58Alpha_def (R : Type*) [CommRing R] :
    ex58Alpha R = Matrix.mulVecLin (ex58MatrixC R) := rfl

/-- Evaluation of `ex58Alpha` as matrix-vector multiplication. -/
@[simp, grind =]
lemma ex58Alpha_apply (R : Type*) [CommRing R] (x : Fin 3 → R) :
    ex58Alpha R x = (ex58MatrixC R).mulVec x := rfl

/-- Affine binary operation $x \cdot y = \varphi(x) + \psi(y)$ on $R^3$ associated with `ex58Phi`
and `ex58Psi`. -/
@[expose] def ex58Op (R : Type*) [CommRing R] (x y : Fin 3 → R) : Fin 3 → R :=
  affineOp (ex58Phi R).toAddMonoidHom (ex58Psi R).toAddMonoidHom x y

/-- Definitional formula for `ex58Op` in terms of `affineOp`. -/
lemma ex58Op_def (R : Type*) [CommRing R] :
    ex58Op R = affineOp (ex58Phi R).toAddMonoidHom (ex58Psi R).toAddMonoidHom := rfl

/-- Pointwise evaluation of `ex58Op`. -/
@[simp, grind =]
lemma ex58Op_apply (R : Type*) [CommRing R] (x y : Fin 3 → R) :
    ex58Op R x y = ex58Phi R x + ex58Psi R y := rfl

/-- Twisted affine operation $x \cdot' y = \alpha(x) \cdot y$ on $R^3$ associated with `ex58Op` and
`ex58Alpha`. -/
@[expose] def ex58TwistedOp (R : Type*) [CommRing R] (x y : Fin 3 → R) : Fin 3 → R :=
  ex58Op R (ex58Alpha R x) y

/-- Definitional formula for `ex58TwistedOp`. -/
lemma ex58TwistedOp_def (R : Type*) [CommRing R] :
    ex58TwistedOp R = fun x y : Fin 3 → R ↦ ex58Op R (ex58Alpha R x) y := rfl

/-- Pointwise evaluation of `ex58TwistedOp`. -/
@[simp, grind =]
lemma ex58TwistedOp_apply (R : Type*) [CommRing R] (x y : Fin 3 → R) :
    ex58TwistedOp R x y = ex58Op R (ex58Alpha R x) y := rfl

/-- Over any commutative ring $R$, the linear endomorphism `ex58Psi R` is bijective. -/
theorem bijective_ex58Psi (R : Type*) [CommRing R] :
    Function.Bijective (ex58Psi R) := by
  let ψInv : (Fin 3 → R) →ₗ[R] (Fin 3 → R) := Matrix.mulVecLin (ex58MatrixBInv R)
  have h1 : ψInv.comp (ex58Psi R) = LinearMap.id := by
    rw [ex58Psi_def, ← Matrix.mulVecLin_mul, ex58MatrixBInv_mul_ex58MatrixB, Matrix.mulVecLin_one]
  have h2 : (ex58Psi R).comp ψInv = LinearMap.id := by
    rw [ex58Psi_def, ← Matrix.mulVecLin_mul, ex58MatrixB_mul_ex58MatrixBInv, Matrix.mulVecLin_one]
  exact (Equiv.mk (ex58Psi R) ψInv (LinearMap.congr_fun h1) (LinearMap.congr_fun h2)).bijective

/-- Commutation identity $\varphi \circ \alpha = \alpha \circ \varphi$ on $R^3$. -/
theorem ex58Phi_comp_ex58Alpha (R : Type*) [CommRing R] :
    (ex58Phi R).comp (ex58Alpha R) = (ex58Alpha R).comp (ex58Phi R) := by
  rw [ex58Phi_def, ex58Alpha_def, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul,
    ex58MatrixA_mul_ex58MatrixC]

/-- Commutation identity $\psi \circ \alpha = \alpha \circ \psi$ on $R^3$. -/
theorem ex58Psi_comp_ex58Alpha (R : Type*) [CommRing R] :
    (ex58Psi R).comp (ex58Alpha R) = (ex58Alpha R).comp (ex58Psi R) := by
  rw [ex58Psi_def, ex58Alpha_def, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul,
    ex58MatrixB_mul_ex58MatrixC]

/-- Absorption identity $\varphi \circ \alpha^2 = \varphi$ on $R^3$. -/
theorem ex58Phi_comp_ex58Alpha_sq (R : Type*) [CommRing R] :
    (ex58Phi R).comp ((ex58Alpha R).comp (ex58Alpha R)) = ex58Phi R := by
  rw [ex58Phi_def, ex58Alpha_def, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul,
    ex58MatrixA_mul_ex58MatrixC_sq]

/-- Commutator identity $\varphi^2 = \varphi \circ \psi - \psi \circ \varphi$ on $R^3$. -/
theorem ex58Phi_sq_eq_commutator (R : Type*) [CommRing R] :
    (ex58Phi R).comp (ex58Phi R) =
      (ex58Phi R).comp (ex58Psi R) - (ex58Psi R).comp (ex58Phi R) := by
  rw [ex58Phi_def, ex58Psi_def, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul,
    ← Matrix.mulVecLin_mul, ← map_sub (Matrix.mulVecBilin R R), ex58MatrixA_sq_eq_commutator]

/-- Over any commutative ring $R$ in which $2 \neq 0$, $\varphi^2 \circ \alpha \neq \varphi^2$. -/
theorem ex58Phi_sq_comp_ex58Alpha_ne {R : Type*} [CommRing R] (hchar : (2 : R) ≠ 0) :
    ((ex58Phi R).comp (ex58Phi R)).comp (ex58Alpha R) ≠ (ex58Phi R).comp (ex58Phi R) := by
  intro h
  have hv := congr_fun (LinearMap.congr_fun h (Pi.single (2 : Fin 3) (1 : R))) (0 : Fin 3)
  simp only [LinearMap.comp_apply, ex58Phi_apply, ex58Alpha_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Fin.isValue, ex58MatrixA_apply, ex58MatrixC_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2)] at hv
  dsimp at hv
  simp only [mul_zero, mul_one, mul_neg, neg_zero, add_zero, zero_add] at hv
  exact hchar <| (one_add_one_eq_two (R := R)).symm.trans <|
    (congrArg (· + 1) hv.symm).trans (neg_add_cancel 1)

/-- Over any field $F$ with `ringChar F ≠ 2`, $\varphi^2 \circ \alpha \neq \varphi^2$. -/
theorem ex58Phi_sq_comp_ex58Alpha_ne_of_ringChar_ne_two {F : Type*} [Field F]
    (hchar : ringChar F ≠ 2) :
    ((ex58Phi F).comp (ex58Phi F)).comp (ex58Alpha F) ≠ (ex58Phi F).comp (ex58Phi F) :=
  ex58Phi_sq_comp_ex58Alpha_ne (Ring.two_ne_zero hchar)

/-- Over any commutative ring $R$, `ex58Op R` defines a Rump cycle set on $R^3$. -/
theorem isCycleSetMul_ex58Op (R : Type*) [CommRing R] :
    YangBaxter.IsCycleSetMul (ex58Op R) :=
  (isCycleSetMul_affineOp_linear_iff (ex58Phi R) (ex58Psi R)).mpr
    ⟨bijective_ex58Psi R, ex58Phi_sq_eq_commutator R⟩

/-- Over any commutative ring $R$, `(ex58Op R, ex58Alpha R)` forms a left Hom-quasigroup on
$R^3$. -/
theorem isHomLeftQuasigroupMul_ex58Op (R : Type*) [CommRing R] :
    IsHomLeftQuasigroupMul (ex58Op R) (ex58Alpha R) := by
  rw [ex58Op_def]
  exact (isHomLeftQuasigroupMul_affineOp_linear_iff (ex58Phi R) (ex58Psi R) (ex58Alpha R)).mpr
    ⟨bijective_ex58Psi R, ex58Phi_comp_ex58Alpha R, ex58Psi_comp_ex58Alpha R⟩

/-- Left $\alpha^2$-invariance $\alpha^2(x) \cdot y = x \cdot y$ of `ex58Op R` for all
$x, y \in R^3$. -/
theorem ex58Op_alpha_sq_left (R : Type*) [CommRing R] (x y : Fin 3 → R) :
    ex58Op R (ex58Alpha R (ex58Alpha R x)) y = ex58Op R x y := by
  have hx : ex58Phi R (ex58Alpha R (ex58Alpha R x)) = ex58Phi R x :=
    LinearMap.congr_fun (ex58Phi_comp_ex58Alpha_sq R) x
  rw [ex58Op_apply, ex58Op_apply, hx]

/-- Twisting `ex58TwistedOp R` a second time by `ex58Alpha R` on the left recovers `ex58Op R`. -/
@[grind =]
theorem ex58TwistedOp_alpha_left (R : Type*) [CommRing R] (x y : Fin 3 → R) :
    ex58TwistedOp R (ex58Alpha R x) y = ex58Op R x y :=
  ex58Op_alpha_sq_left R x y

/-- Over any commutative ring $R$, the twisted operation `(ex58TwistedOp R, ex58Alpha R)` forms a
Hom-cycle set on $R^3$. -/
theorem isHomCycleSetMul_ex58TwistedOp (R : Type*) [CommRing R] :
    IsHomCycleSetMul (ex58TwistedOp R) (ex58Alpha R) := by
  have htw : ex58TwistedOp R =
      affineOp ((ex58Phi R).comp (ex58Alpha R)).toAddMonoidHom (ex58Psi R).toAddMonoidHom :=
    funext fun _ ↦ funext fun _ ↦ rfl
  rw [htw, isHomCycleSetMul_affineOp_linear_iff]
  have hφα := ex58Phi_comp_ex58Alpha R
  have hψα := ex58Psi_comp_ex58Alpha R
  have hsq := ex58Phi_comp_ex58Alpha_sq R
  refine ⟨bijective_ex58Psi R, ⟨by rw [← LinearMap.comp_assoc, hφα], hψα⟩, ?_, ?_⟩
  · calc ((ex58Phi R).comp (ex58Alpha R)).comp ((ex58Alpha R).comp (ex58Alpha R))
        = ((ex58Alpha R).comp (ex58Phi R)).comp ((ex58Alpha R).comp (ex58Alpha R)) := by rw [hφα]
      _ = (ex58Alpha R).comp ((ex58Phi R).comp ((ex58Alpha R).comp (ex58Alpha R))) :=
          LinearMap.comp_assoc _ _ _
      _ = (ex58Alpha R).comp (ex58Phi R) := by rw [hsq]
      _ = (ex58Phi R).comp (ex58Alpha R) := hφα.symm
  · have lhs_eq : ((ex58Phi R).comp (ex58Alpha R)).comp ((ex58Phi R).comp (ex58Alpha R)) =
        (ex58Phi R).comp (ex58Phi R) := by
      calc ((ex58Phi R).comp (ex58Alpha R)).comp ((ex58Phi R).comp (ex58Alpha R))
          = (ex58Phi R).comp (((ex58Alpha R).comp (ex58Phi R)).comp (ex58Alpha R)) := by
            simp only [LinearMap.comp_assoc]
        _ = (ex58Phi R).comp (((ex58Phi R).comp (ex58Alpha R)).comp (ex58Alpha R)) := by rw [← hφα]
        _ = (ex58Phi R).comp ((ex58Phi R).comp ((ex58Alpha R).comp (ex58Alpha R))) := by
            simp only [LinearMap.comp_assoc]
        _ = (ex58Phi R).comp (ex58Phi R) := by rw [hsq]
    have rhs1_eq : (((ex58Phi R).comp (ex58Alpha R)).comp (ex58Psi R)).comp (ex58Alpha R) =
        (ex58Phi R).comp (ex58Psi R) := by
      calc (((ex58Phi R).comp (ex58Alpha R)).comp (ex58Psi R)).comp (ex58Alpha R)
          = (ex58Phi R).comp ((ex58Alpha R).comp ((ex58Psi R).comp (ex58Alpha R))) := by
            simp only [LinearMap.comp_assoc]
        _ = (ex58Phi R).comp ((ex58Alpha R).comp ((ex58Alpha R).comp (ex58Psi R))) := by rw [hψα]
        _ = ((ex58Phi R).comp ((ex58Alpha R).comp (ex58Alpha R))).comp (ex58Psi R) := by
            simp only [LinearMap.comp_assoc]
        _ = (ex58Phi R).comp (ex58Psi R) := by rw [hsq]
    have rhs2_eq : ((ex58Psi R).comp ((ex58Phi R).comp (ex58Alpha R))).comp (ex58Alpha R) =
        (ex58Psi R).comp (ex58Phi R) := by
      calc ((ex58Psi R).comp ((ex58Phi R).comp (ex58Alpha R))).comp (ex58Alpha R)
          = (ex58Psi R).comp ((ex58Phi R).comp ((ex58Alpha R).comp (ex58Alpha R))) := by
            simp only [LinearMap.comp_assoc]
        _ = (ex58Psi R).comp (ex58Phi R) := by rw [hsq]
    rw [lhs_eq, rhs1_eq, rhs2_eq, ex58Phi_sq_eq_commutator]

/-- Over any commutative ring $R$ in which $2 \neq 0$, `(ex58Op R, ex58Alpha R)` is not a Hom-cycle
set. -/
theorem not_isHomCycleSetMul_ex58Op {R : Type*} [CommRing R] (hchar : (2 : R) ≠ 0) :
    ¬ IsHomCycleSetMul (ex58Op R) (ex58Alpha R) := by
  rw [ex58Op_def, isHomCycleSetMul_affineOp_linear_iff]
  rintro ⟨_, _, _, hcyc⟩
  have hsub : ((ex58Phi R).comp (ex58Psi R)).comp (ex58Alpha R) -
        ((ex58Psi R).comp (ex58Phi R)).comp (ex58Alpha R) =
      ((ex58Phi R).comp (ex58Phi R)).comp (ex58Alpha R) := by
    rw [← LinearMap.sub_comp, ← ex58Phi_sq_eq_commutator]
  exact ex58Phi_sq_comp_ex58Alpha_ne hchar (hsub.symm.trans hcyc.symm)

/-- Over any field $F$ with `ringChar F ≠ 2`, `(ex58Op F, ex58Alpha F)` is not a Hom-cycle set. -/
theorem not_isHomCycleSetMul_ex58Op_of_ringChar_ne_two {F : Type*} [Field F]
    (hchar : ringChar F ≠ 2) :
    ¬ IsHomCycleSetMul (ex58Op F) (ex58Alpha F) :=
  not_isHomCycleSetMul_ex58Op (Ring.two_ne_zero hchar)

/-- Summary over a field $F$ of characteristic different from $2$: `ex58Op F` is a Rump cycle set
and left Hom-quasigroup with $\alpha^2(x) \cdot y = x \cdot y$ whose twist `ex58TwistedOp F` is a
Hom-cycle set, while the double twist recovers `ex58Op F`, which fails `IsHomCycleSetMul`. -/
theorem ex58_counterexample_of_ringChar_ne_two {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    YangBaxter.IsCycleSetMul (ex58Op F) ∧
      IsHomLeftQuasigroupMul (ex58Op F) (ex58Alpha F) ∧
      (∀ x y : Fin 3 → F, ex58Op F (ex58Alpha F (ex58Alpha F x)) y = ex58Op F x y) ∧
      IsHomCycleSetMul (ex58TwistedOp F) (ex58Alpha F) ∧
      (fun x y : Fin 3 → F ↦ ex58TwistedOp F (ex58Alpha F x) y) = ex58Op F ∧
      ¬ IsHomCycleSetMul (ex58Op F) (ex58Alpha F) :=
  ⟨isCycleSetMul_ex58Op F, isHomLeftQuasigroupMul_ex58Op F, ex58Op_alpha_sq_left F,
    isHomCycleSetMul_ex58TwistedOp F, funext fun x ↦ funext fun y ↦ ex58TwistedOp_alpha_left F x y,
    not_isHomCycleSetMul_ex58Op_of_ringChar_ne_two hchar⟩

end MatrixCounterexample

/-! ### Section 3: Associated Hom-Quadratic Maps, HYBE Failure, and Separation Witnesses -/

section HYBEAndWitnesses

/-- Left non-degenerate involutive quadratic map on $(R^3)^2$ associated with the Hom-cycle set
`(ex58TwistedOp R, ex58Alpha R)`. -/
@[expose] noncomputable def ex58TwistedQuad (R : Type*) [CommRing R] :
    (Fin 3 → R) × (Fin 3 → R) → (Fin 3 → R) × (Fin 3 → R) :=
  @LeftQuasigroup.toQuad (Fin 3 → R)
    (HomCycleSet.ofIsHomCycleSetMul (isHomCycleSetMul_ex58TwistedOp R)).toLeftQuasigroup

/-- Definitional formula for `ex58TwistedQuad`. -/
lemma ex58TwistedQuad_def (R : Type*) [CommRing R] :
    ex58TwistedQuad R = @LeftQuasigroup.toQuad (Fin 3 → R)
      (HomCycleSet.ofIsHomCycleSetMul (isHomCycleSetMul_ex58TwistedOp R)).toLeftQuasigroup := rfl

/-- Pointwise evaluation of `ex58TwistedQuad`. -/
@[simp, grind =]
lemma ex58TwistedQuad_apply (R : Type*) [CommRing R] (p : (Fin 3 → R) × (Fin 3 → R)) :
    ex58TwistedQuad R p = @LeftQuasigroup.toQuad (Fin 3 → R)
      (HomCycleSet.ofIsHomCycleSetMul (isHomCycleSetMul_ex58TwistedOp R)).toLeftQuasigroup p := rfl

/-- Over any commutative ring $R$, `(ex58TwistedQuad R, ex58Alpha R)` is a left non-degenerate
involutive solution to the Hom-Yang--Baxter equation. -/
theorem isLNDIHYBESolution_ex58TwistedQuad (R : Type*) [CommRing R] :
    IsLNDIHYBESolution (ex58TwistedQuad R) (ex58Alpha R) :=
  @HomCycleSet.isLNDIHYBESolution_toQuad (Fin 3 → R)
    (HomCycleSet.ofIsHomCycleSetMul (isHomCycleSetMul_ex58TwistedOp R))

/-- Left non-degenerate involutive quadratic map on $(R^3)^2$ associated with the left
Hom-quasigroup `(ex58Op R, ex58Alpha R)`. -/
@[expose] noncomputable def ex58Quad (R : Type*) [CommRing R] :
    (Fin 3 → R) × (Fin 3 → R) → (Fin 3 → R) × (Fin 3 → R) :=
  @LeftQuasigroup.toQuad (Fin 3 → R)
    (HomLeftQuasigroup.ofIsHomLeftQuasigroupMul (isHomLeftQuasigroupMul_ex58Op R)).toLeftQuasigroup

/-- Definitional formula for `ex58Quad`. -/
lemma ex58Quad_def (R : Type*) [CommRing R] :
    ex58Quad R = @LeftQuasigroup.toQuad (Fin 3 → R)
      (HomLeftQuasigroup.ofIsHomLeftQuasigroupMul
        (isHomLeftQuasigroupMul_ex58Op R)).toLeftQuasigroup := rfl

/-- Pointwise evaluation of `ex58Quad`. -/
@[simp, grind =]
lemma ex58Quad_apply (R : Type*) [CommRing R] (p : (Fin 3 → R) × (Fin 3 → R)) :
    ex58Quad R p = @LeftQuasigroup.toQuad (Fin 3 → R)
      (HomLeftQuasigroup.ofIsHomLeftQuasigroupMul
        (isHomLeftQuasigroupMul_ex58Op R)).toLeftQuasigroup p := rfl

/-- Over any commutative ring $R$, `ex58Quad R` is left non-degenerate, involutive, and forms a
Hom-quadratic set with `ex58Alpha R`. -/
theorem isHomQuadratic_ex58Quad (R : Type*) [CommRing R] :
    YangBaxter.IsLeftNondegenerate (ex58Quad R) ∧
      Function.Involutive (ex58Quad R) ∧
      IsHomQuadratic (ex58Quad R) (ex58Alpha R) := by
  let inst : HomLeftQuasigroup (Fin 3 → R) :=
    HomLeftQuasigroup.ofIsHomLeftQuasigroupMul (isHomLeftQuasigroupMul_ex58Op R)
  exact ⟨@LeftQuasigroup.isLeftNondegenerate_toQuad (Fin 3 → R) inst.toLeftQuasigroup,
    @LeftQuasigroup.involutive_toQuad (Fin 3 → R) inst.toLeftQuasigroup,
    @HomLeftQuasigroup.isHomQuadratic_toQuad (Fin 3 → R) inst⟩

/-- Over any commutative ring $R$ in which $2 \neq 0$, `(ex58Quad R, ex58Alpha R)` does not satisfy
the Hom-Yang--Baxter equation. -/
theorem not_isHYBESolution_ex58Quad {R : Type*} [CommRing R] (hchar : (2 : R) ≠ 0) :
    ¬ IsHYBESolution (ex58Quad R) (ex58Alpha R) := by
  intro hhybe
  let inst : HomLeftQuasigroup (Fin 3 → R) :=
    HomLeftQuasigroup.ofIsHomLeftQuasigroupMul (isHomLeftQuasigroupMul_ex58Op R)
  obtain ⟨hL, hI, _⟩ := isHomQuadratic_ex58Quad R
  have hlndi : IsLNDIHYBESolution (ex58Quad R) (ex58Alpha R) :=
    (isLNDIHYBESolution_iff_isLeftNondegenerate _ _).mpr ⟨hL, hI, hhybe⟩
  have hcs : @IsHomCycleSet (Fin 3 → R) inst.toLeftQuasigroup (ex58Alpha R) :=
    (@HomLeftQuasigroup.isLNDIHYBESolution_toQuad_iff_isHomCycleSet (Fin 3 → R) inst).mp hlndi
  exact not_isHomCycleSetMul_ex58Op hchar ⟨isHomLeftQuasigroupMul_ex58Op R, hcs.2⟩

/-- Over any field $F$ with `ringChar F ≠ 2`, `(ex58Quad F, ex58Alpha F)` does not satisfy the
Hom-Yang--Baxter equation. -/
theorem not_isHYBESolution_ex58Quad_of_ringChar_ne_two {F : Type*} [Field F]
    (hchar : ringChar F ≠ 2) :
    ¬ IsHYBESolution (ex58Quad F) (ex58Alpha F) :=
  not_isHYBESolution_ex58Quad (Ring.two_ne_zero hchar)

/-- Nontrivial positive witness on $\mathbb{Q}^3$ for an affine Hom-cycle set `(affineOp φ ψ, α)`
with $\alpha \neq \mathrm{id}$. -/
theorem exists_nontrivial_affineOp_isHomCycleSetMul :
    ∃ (X : Type) (_ : AddCommGroup X) (φ ψ α : X →+ X),
      Nontrivial X ∧ (α : X → X) ≠ id ∧ IsHomCycleSetMul (affineOp φ ψ) α := by
  have hcharQ : ringChar ℚ ≠ 2 := by rw [ringChar.eq_zero]; decide
  refine ⟨Fin 3 → ℚ, inferInstance,
    ((ex58Phi ℚ).comp (ex58Alpha ℚ)).toAddMonoidHom, (ex58Psi ℚ).toAddMonoidHom,
    (ex58Alpha ℚ).toAddMonoidHom, inferInstance, ?_, isHomCycleSetMul_ex58TwistedOp ℚ⟩
  intro h
  have h0 := congr_fun (congr_fun h (Pi.single (0 : Fin 3) (1 : ℚ))) (0 : Fin 3)
  change ex58Alpha ℚ (Pi.single 0 1) 0 = Pi.single (M := fun _ : Fin 3 ↦ ℚ) 0 1 0 at h0
  simp only [ex58Alpha_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
    ex58MatrixC_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0)] at h0
  dsimp at h0
  simp only [mul_zero, mul_one, add_zero] at h0
  exact Ring.neg_one_ne_one_of_char_ne_two hcharQ h0

/-- Nontrivial negative witness on $\mathbb{Q}^3$ for an affine operation `(affineOp φ ψ, α)`
failing `IsHomCycleSetMul`. -/
theorem exists_nontrivial_affineOp_not_isHomCycleSetMul :
    ∃ (X : Type) (_ : AddCommGroup X) (φ ψ α : X →+ X),
      Nontrivial X ∧ ¬ IsHomCycleSetMul (affineOp φ ψ) α :=
  ⟨Fin 3 → ℚ, inferInstance, (ex58Phi ℚ).toAddMonoidHom, (ex58Psi ℚ).toAddMonoidHom,
    (ex58Alpha ℚ).toAddMonoidHom, inferInstance,
    not_isHomCycleSetMul_ex58Op_of_ringChar_ne_two (by rw [ringChar.eq_zero]; decide)⟩

/-- Nontrivial separation witness on $\mathbb{Q}^3$ exhibiting an affine Rump cycle set and left
Hom-quasigroup `(affineOp φ ψ, α)` that is not a Hom-cycle set while its twist is a Hom-cycle
set. -/
theorem exists_nontrivial_affineOp_isCycleSetMul_and_not_isHomCycleSetMul :
    ∃ (X : Type) (_ : AddCommGroup X) (φ ψ α : X →+ X),
      Nontrivial X ∧
        YangBaxter.IsCycleSetMul (affineOp φ ψ) ∧
        IsHomLeftQuasigroupMul (affineOp φ ψ) α ∧
        IsHomCycleSetMul (fun x y ↦ affineOp φ ψ (α x) y) α ∧
        ¬ IsHomCycleSetMul (affineOp φ ψ) α :=
  ⟨Fin 3 → ℚ, inferInstance, (ex58Phi ℚ).toAddMonoidHom, (ex58Psi ℚ).toAddMonoidHom,
    (ex58Alpha ℚ).toAddMonoidHom, inferInstance, isCycleSetMul_ex58Op ℚ,
    isHomLeftQuasigroupMul_ex58Op ℚ, isHomCycleSetMul_ex58TwistedOp ℚ,
    not_isHomCycleSetMul_ex58Op_of_ringChar_ne_two (by rw [ringChar.eq_zero]; decide)⟩

end HYBEAndWitnesses

end Papers.arxiv_2212_00274
