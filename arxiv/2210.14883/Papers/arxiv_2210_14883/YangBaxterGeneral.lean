module

/- Source paper attribution (adapted work):
   Adapted from: Slava Naprienko, "Integrability of the Six-Vertex Model and the Yang-Baxter
   Groupoid", arXiv:2210.14883 (v1), https://arxiv.org/abs/2210.14883.
   Copyright (c) 2022 Slava Naprienko, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import PaperLib.CategoryTheory.Groupoid.PartialGroupoid
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# General Algebraic Structure of the Yang-Baxter Equation and Partial Groupoids

This module formalizes the general operator-theoretic and partial-algebraic foundations of the
Yang-Baxter equation from `arXiv:2210.14883v1` under standard Lean axioms:
1. Tensor-leg algebra homomorphisms $u \mapsto u \otimes 1$ (`YangBaxter.leg12AlgHom`) and
   $u \mapsto 1 \otimes u$ (`YangBaxter.leg23AlgHom`), the Yang-Baxter commutator
   $[[u, w, v]] = (u \otimes 1)(1 \otimes w)(v \otimes 1) - (1 \otimes v)(w \otimes 1)(1 \otimes u)$
   (`YangBaxter.commutator`), solutions (`YangBaxter.IsSolution`), commutative solutions
   (`YangBaxter.IsCommutativeSolution`), and parametrized solutions
   (`YangBaxter.IsParametrizedSolution`).
2. Shift identities for invertible operators, the six-fold Yang-Baxter equivalence
   (`YangBaxter.isSolution_units_tfae`), identity solutions, and $\mathbb{C}^n$ specializations.
3. Partial magmoids (`YangBaxter.Magmoid`), quasiassociativity, associativity, unitality,
   involution magmoids (`YangBaxter.InvolutionMagmoid`), invertible magmoids
   (`YangBaxter.InvertibleMagmoid`), single-sorted algebraic groupoids
   (`YangBaxter.AlgebraicGroupoid`), derivation of $(a^{-1})^{-1} = a$ and
   $(a * b)^{-1} = b^{-1} * a^{-1}$, and equivalence with `CategoryTheory.RenaultGroupoid` and
   `CategoryTheory.PartialGroupoid`.
4. Projective Yang-Baxter composition on `YangBaxter.ProjYB` inside
   `Projectivization K (Module.End K (V ⊗[K] V))` for scalar-unique Yang-Baxter sets
   (`YangBaxter.IsYBUniqueSet`, `YangBaxter.IsTotalYBSet`), its invertible and unital magmoid
   structure (`YangBaxter.projYBInvertibleMagmoid`, `YangBaxter.isUnital_projYBMagmoid_of_one_mem`),
   non-vacuity checks on $\mathbb{C}^2$, and the associativity conjectures
   (`YangBaxter.BBFQuasiassociativityConjecture`, `YangBaxter.PartialYBAssociativityConjecture`,
   `YangBaxter.TotalYBAssociativityConjecture`).

## Main declarations

- `YangBaxter.leg12AlgHom`, `YangBaxter.leg23AlgHom`, `YangBaxter.leg12Units`,
  `YangBaxter.leg23Units`, `YangBaxter.commutator`, `YangBaxter.IsSolution`,
  `YangBaxter.IsCommutativeSolution`, `YangBaxter.IsParametrizedSolution`.
- `YangBaxter.commutator_mul_leg23_inv_add`, `YangBaxter.commutator_mul_leg12_inv_add`,
  `YangBaxter.isSolution_units_tfae`, `YangBaxter.isSolution_one_left`,
  `YangBaxter.isSolution_one_right`, `YangBaxter.isSolution_one_middle_inv_right`,
  `YangBaxter.isSolution_one_middle_inv_left`.
- `YangBaxter.Magmoid`, `YangBaxter.InvolutionMagmoid`, `YangBaxter.InvertibleMagmoid`,
  `YangBaxter.AlgebraicGroupoid`, `YangBaxter.AlgebraicGroupoid.inv_inv`,
  `YangBaxter.AlgebraicGroupoid.mul?_inv_rev`, `YangBaxter.AlgebraicGroupoid.toInvertibleMagmoid`,
  `YangBaxter.AlgebraicGroupoid.equivRenaultGroupoid`,
  `YangBaxter.AlgebraicGroupoid.toPartialGroupoid`.
- `YangBaxter.IsYBUniqueSet`, `YangBaxter.IsTotalYBSet`, `YangBaxter.ProjYB`,
  `YangBaxter.projYBMul?`, `YangBaxter.projYBInv`, `YangBaxter.projYBInvertibleMagmoid`,
  `YangBaxter.isUnital_projYBMagmoid_of_one_mem`, `YangBaxter.BBFQuasiassociativityConjecture`,
  `YangBaxter.PartialYBAssociativityConjecture`, `YangBaxter.TotalYBAssociativityConjecture`.

## Source correspondence

References refer to Slava Naprienko, `arXiv:2210.14883v1` (`ybgroupoid.tex`):
- Section 2 (`\label{eq:ybcommutator}`, `\label{eq:ybe}`, Definition 2.6 `\label{def:commutative}`,
  lines 119–128, 260–262) and Section 3 (`\label{sec:pybe}`, lines 377–382):
  `YangBaxter.leg12AlgHom`, `YangBaxter.leg23AlgHom`, `YangBaxter.commutator`,
  `YangBaxter.IsSolution`, `YangBaxter.IsCommutativeSolution`, `YangBaxter.IsParametrizedSolution`.
- Section 4.1 (Lemma 4.1, Corollary 4.2 `\label{lem:equivalentyb}`, Lemma 4.3, lines 548–596):
  `YangBaxter.commutator_mul_leg23_inv_add`, `YangBaxter.commutator_mul_leg12_inv_add`,
  `YangBaxter.isSolution_units_tfae` (with five explicit `↔` equivalences),
  `YangBaxter.isSolution_one_left`, `YangBaxter.isSolution_one_right`,
  `YangBaxter.isSolution_one_middle_inv_right`, `YangBaxter.isSolution_one_middle_inv_left`, and
  $\mathbb{C}^n$ specializations.
- Section 4.2 (`\label{sec:groupoid}`, lines 599–606): `YangBaxter.AlgebraicGroupoid`,
  `YangBaxter.AlgebraicGroupoid.inv_inv`, `YangBaxter.AlgebraicGroupoid.mul?_inv_rev`,
  `YangBaxter.AlgebraicGroupoid.toInvertibleMagmoid`,
  `YangBaxter.AlgebraicGroupoid.equivRenaultGroupoid`,
  `YangBaxter.AlgebraicGroupoid.toPartialGroupoid`.
- Appendix B (Proposition B.1 and Conjecture B.2 `\label{conj:associativity}`, lines 745–787):
  `YangBaxter.Magmoid`, `YangBaxter.InvolutionMagmoid`, `YangBaxter.InvertibleMagmoid`,
  `YangBaxter.IsYBUniqueSet`, `YangBaxter.IsTotalYBSet`, `YangBaxter.ProjYB`,
  `YangBaxter.projYBInvertibleMagmoid`, `YangBaxter.isUnital_projYBMagmoid_of_one_mem`,
  `YangBaxter.BBFQuasiassociativityConjecture`, `YangBaxter.PartialYBAssociativityConjecture`,
  `YangBaxter.TotalYBAssociativityConjecture`.

## Formalization notes

- **Appendix B (lines 747–757 and 774–784)**: Item (1) in lines 749 and 779 states existence and
  scalar uniqueness of $w \in A$, whereas lines 753–757 and 774 specify that $*$ is partial and
  undefined whenever no solution lies in $A$ (as in $S^\times$ at $v = u^{-1}$, since
  $I \notin S^\times$). Both `YangBaxter.IsYBUniqueSet` (partial composition) and
  `YangBaxter.IsTotalYBSet` (total closure) are formalized, together with both forms of Conjecture
  B.2. Unitality when $I \in A$ (line 760) also uses `[Nontrivial V]` so that $I \neq 0$ defines a
  projective point in `Projectivization K (Module.End K (V ⊗[K] V))`.
- **Refutation of partial associativity**:
  `YangBaxter.PartialYBAssociativityConjecture ℂ (Fin 2 → ℂ)` is refuted in
  `YangBaxterGroupoid` / `GroupoidBoundary` via the six-vertex locus $S^\times(\mathbb{C})$.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2210_14883.YangBaxter
universe u

/-! ### Tensor-Leg Operators and the Yang-Baxter Equation -/

section TensorLegs
variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- First-two-legs algebra homomorphism $u \mapsto u \otimes 1$ on triple tensor products. -/
def leg12AlgHom : Module.End R (V ⊗[R] V) →ₐ[R] Module.End R ((V ⊗[R] V) ⊗[R] V) where
  toFun u := TensorProduct.map u LinearMap.id
  map_one' := by ext x y z; simp
  map_mul' u v := by ext x y z; simp
  map_zero' := by ext x y z; simp
  map_add' u v := by ext x y z; simp [TensorProduct.add_tmul]
  commutes' r := by ext x y z; simp [TensorProduct.smul_tmul']

lemma leg12AlgHom_def (u : Module.End R (V ⊗[R] V)) :
    leg12AlgHom u = TensorProduct.map u LinearMap.id := rfl
@[simp, grind =] lemma leg12AlgHom_tmul (u : Module.End R (V ⊗[R] V)) (x y z : V) :
    leg12AlgHom u ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = u (x ⊗ₜ[R] y) ⊗ₜ[R] z := rfl

/-- Last-two-legs algebra homomorphism $u \mapsto 1 \otimes u$ via `TensorProduct.assoc`. -/
def leg23AlgHom : Module.End R (V ⊗[R] V) →ₐ[R] Module.End R ((V ⊗[R] V) ⊗[R] V) where
  toFun u := (TensorProduct.assoc R V V V).symm.toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id u ∘ₗ (TensorProduct.assoc R V V V).toLinearMap
  map_one' := by ext x y z; simp
  map_mul' u v := by ext x y z; simp
  map_zero' := by ext x y z; simp
  map_add' u v := by ext x y z; simp [TensorProduct.tmul_add]
  commutes' r := by ext x y z; simp [TensorProduct.tmul_smul]

lemma leg23AlgHom_def (u : Module.End R (V ⊗[R] V)) :
    leg23AlgHom u = (TensorProduct.assoc R V V V).symm.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id u ∘ₗ (TensorProduct.assoc R V V V).toLinearMap := rfl
@[simp, grind =] lemma leg23AlgHom_tmul (u : Module.End R (V ⊗[R] V)) (x y z : V) :
    leg23AlgHom u ((x ⊗ₜ[R] y) ⊗ₜ[R] z) =
      (TensorProduct.assoc R V V V).symm (x ⊗ₜ[R] u (y ⊗ₜ[R] z)) := rfl

/-- Multiplicative homomorphism induced by `YangBaxter.leg12AlgHom` on invertible operators. -/
def leg12Units : (Module.End R (V ⊗[R] V))ˣ →* (Module.End R ((V ⊗[R] V) ⊗[R] V))ˣ :=
  Units.map (leg12AlgHom (R := R) (V := V)).toMonoidHom
lemma leg12Units_def :
    leg12Units (R := R) (V := V) = Units.map (leg12AlgHom (R := R) (V := V)).toMonoidHom := rfl
@[simp, grind =] lemma val_leg12Units (u : (Module.End R (V ⊗[R] V))ˣ) :
    (leg12Units u : Module.End R ((V ⊗[R] V) ⊗[R] V)) = leg12AlgHom u.1 := rfl

/-- Multiplicative homomorphism induced by `YangBaxter.leg23AlgHom` on invertible operators. -/
def leg23Units : (Module.End R (V ⊗[R] V))ˣ →* (Module.End R ((V ⊗[R] V) ⊗[R] V))ˣ :=
  Units.map (leg23AlgHom (R := R) (V := V)).toMonoidHom
lemma leg23Units_def :
    leg23Units (R := R) (V := V) = Units.map (leg23AlgHom (R := R) (V := V)).toMonoidHom := rfl
@[simp, grind =] lemma val_leg23Units (u : (Module.End R (V ⊗[R] V))ˣ) :
    (leg23Units u : Module.End R ((V ⊗[R] V) ⊗[R] V)) = leg23AlgHom u.1 := rfl
end TensorLegs

section CommutatorAndSolutions
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The Yang-Baxter commutator
$[[u, w, v]] = (u \otimes 1)(1 \otimes w)(v \otimes 1)
- (1 \otimes v)(w \otimes 1)(1 \otimes u)$. -/
def commutator (u w v : Module.End R (V ⊗[R] V)) : Module.End R ((V ⊗[R] V) ⊗[R] V) :=
  leg12AlgHom u * leg23AlgHom w * leg12AlgHom v - leg23AlgHom v * leg12AlgHom w * leg23AlgHom u

lemma commutator_def (u w v : Module.End R (V ⊗[R] V)) :
    commutator u w v = leg12AlgHom u * leg23AlgHom w * leg12AlgHom v -
      leg23AlgHom v * leg12AlgHom w * leg23AlgHom u := rfl
@[simp, grind =] lemma commutator_smul_left (r : R) (u w v : Module.End R (V ⊗[R] V)) :
    commutator (r • u) w v = r • commutator u w v := by simp [commutator_def, smul_sub]
@[simp, grind =] lemma commutator_smul_middle (r : R) (u w v : Module.End R (V ⊗[R] V)) :
    commutator u (r • w) v = r • commutator u w v := by simp [commutator_def, smul_sub]
@[simp, grind =] lemma commutator_smul_right (r : R) (u w v : Module.End R (V ⊗[R] V)) :
    commutator u w (r • v) = r • commutator u w v := by simp [commutator_def, smul_sub]
@[simp, grind =] lemma commutator_zero_left (w v : Module.End R (V ⊗[R] V)) :
    commutator 0 w v = 0 := by simp [commutator_def]
@[simp, grind =] lemma commutator_zero_middle (u v : Module.End R (V ⊗[R] V)) :
    commutator u 0 v = 0 := by simp [commutator_def]
@[simp, grind =] lemma commutator_zero_right (u w : Module.End R (V ⊗[R] V)) :
    commutator u w 0 = 0 := by simp [commutator_def]

/-- Three operators $u, w, v \in \mathrm{End}_R(V \otimes_R V)$ solve the Yang-Baxter equation when
$[[u, w, v]] = 0$. -/
def IsSolution (u w v : Module.End R (V ⊗[R] V)) : Prop := commutator u w v = 0
lemma isSolution_def (u w v : Module.End R (V ⊗[R] V)) :
    IsSolution u w v = (commutator u w v = 0) := rfl
@[grind =] lemma isSolution_iff {u w v : Module.End R (V ⊗[R] V)} :
    IsSolution u w v ↔ commutator u w v = 0 := Iff.rfl

private lemma units_smul_eq_zero_iff {M : Type*} [AddCommGroup M] [Module R M] (c : Rˣ) (x : M) :
    (c : R) • x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by simpa [smul_smul] using congrArg ((c⁻¹).1 • ·) h, fun h ↦ by simp [h]⟩

@[simp, grind =] lemma isSolution_units_smul_left_iff (c : Rˣ) (u w v : Module.End R (V ⊗[R] V)) :
    IsSolution (c.1 • u) w v ↔ IsSolution u w v := by
  rw [isSolution_iff, isSolution_iff, commutator_smul_left, units_smul_eq_zero_iff]
@[simp, grind =] lemma isSolution_units_smul_middle_iff (c : Rˣ) (u w v : Module.End R (V ⊗[R] V)) :
    IsSolution u (c.1 • w) v ↔ IsSolution u w v := by
  rw [isSolution_iff, isSolution_iff, commutator_smul_middle, units_smul_eq_zero_iff]
@[simp, grind =] lemma isSolution_units_smul_right_iff (c : Rˣ) (u w v : Module.End R (V ⊗[R] V)) :
    IsSolution u w (c.1 • v) ↔ IsSolution u w v := by
  rw [isSolution_iff, isSolution_iff, commutator_smul_right, units_smul_eq_zero_iff]

/-- A triple $(u, w, v)$ is a commutative solution of the Yang-Baxter equation when both
$[[u, w, v]] = 0$ and $[[v, w, u]] = 0$ hold. -/
def IsCommutativeSolution (u w v : Module.End R (V ⊗[R] V)) : Prop :=
  IsSolution u w v ∧ IsSolution v w u
lemma isCommutativeSolution_def (u w v : Module.End R (V ⊗[R] V)) :
    IsCommutativeSolution u w v = (IsSolution u w v ∧ IsSolution v w u) := rfl
@[simp, grind =] lemma isCommutativeSolution_iff {u w v : Module.End R (V ⊗[R] V)} :
    IsCommutativeSolution u w v ↔ IsSolution u w v ∧ IsSolution v w u := Iff.rfl

/-- Symmetry of `YangBaxter.IsCommutativeSolution` in the outer factors $u$ and $v$. -/
theorem IsCommutativeSolution.symm {u w v : Module.End R (V ⊗[R] V)}
    (h : IsCommutativeSolution u w v) : IsCommutativeSolution v w u := ⟨h.2, h.1⟩

/-- A map $\pi : G \to \mathrm{End}_R(V \otimes_R V)$ from a multiplicative type $G$ is a
parametrized solution of the Yang-Baxter equation if $[[\pi(g), \pi(g h), \pi(h)]] = 0$ for all
$g, h \in G$. -/
def IsParametrizedSolution {G : Type*} [Mul G] (π : G → Module.End R (V ⊗[R] V)) : Prop :=
  ∀ g h : G, IsSolution (π g) (π (g * h)) (π h)
lemma isParametrizedSolution_def {G : Type*} [Mul G] (π : G → Module.End R (V ⊗[R] V)) :
    IsParametrizedSolution π = ∀ g h : G, IsSolution (π g) (π (g * h)) (π h) := rfl
lemma isParametrizedSolution_iff {G : Type*} [Mul G] {π : G → Module.End R (V ⊗[R] V)} :
    IsParametrizedSolution π ↔ ∀ g h : G, IsSolution (π g) (π (g * h)) (π h) := Iff.rfl

/-! ### Invertible Shift Identities, Six-Fold Symmetry, and Identity Solutions -/

private lemma leg12AlgHom_mul_inv (u : (Module.End R (V ⊗[R] V))ˣ) :
    leg12AlgHom u.1 * leg12AlgHom (u⁻¹).1 = 1 := by rw [← map_mul, u.mul_inv, map_one]
private lemma leg12AlgHom_inv_mul (u : (Module.End R (V ⊗[R] V))ˣ) :
    leg12AlgHom (u⁻¹).1 * leg12AlgHom u.1 = 1 := by rw [← map_mul, u.inv_mul, map_one]
private lemma leg23AlgHom_mul_inv (u : (Module.End R (V ⊗[R] V))ˣ) :
    leg23AlgHom u.1 * leg23AlgHom (u⁻¹).1 = 1 := by rw [← map_mul, u.mul_inv, map_one]
private lemma leg23AlgHom_inv_mul (u : (Module.End R (V ⊗[R] V))ˣ) :
    leg23AlgHom (u⁻¹).1 * leg23AlgHom u.1 = 1 := by rw [← map_mul, u.inv_mul, map_one]

/-- Right-shift identity $[[u, w, v]](1 \otimes u^{-1}) + (u \otimes 1)[[u^{-1}, v, w]] = 0$ for
invertible operators $u, w, v$. -/
theorem commutator_mul_leg23_inv_add (u w v : (Module.End R (V ⊗[R] V))ˣ) :
    commutator u.1 w.1 v.1 * leg23AlgHom (u⁻¹).1 +
      leg12AlgHom u.1 * commutator (u⁻¹).1 v.1 w.1 = 0 := by
  simp only [commutator_def, sub_mul, mul_sub, ← mul_assoc]
  have h23 : leg23AlgHom v.1 * leg12AlgHom w.1 * leg23AlgHom u.1 * leg23AlgHom (u⁻¹).1 =
      leg23AlgHom v.1 * leg12AlgHom w.1 := by
    rw [mul_assoc (leg23AlgHom v.1 * leg12AlgHom w.1), leg23AlgHom_mul_inv, mul_one]
  have h12 : leg12AlgHom u.1 * leg12AlgHom (u⁻¹).1 * leg23AlgHom v.1 * leg12AlgHom w.1 =
      leg23AlgHom v.1 * leg12AlgHom w.1 := by rw [leg12AlgHom_mul_inv, one_mul]
  rw [h23, h12]; abel

/-- Left-shift identity $[[u, w, v]](v^{-1} \otimes 1) + (1 \otimes v)[[w, u, v^{-1}]] = 0$ for
invertible operators $u, w, v$. -/
theorem commutator_mul_leg12_inv_add (u w v : (Module.End R (V ⊗[R] V))ˣ) :
    commutator u.1 w.1 v.1 * leg12AlgHom (v⁻¹).1 +
      leg23AlgHom v.1 * commutator w.1 u.1 (v⁻¹).1 = 0 := by
  simp only [commutator_def, sub_mul, mul_sub, ← mul_assoc]
  have h12 : leg12AlgHom u.1 * leg23AlgHom w.1 * leg12AlgHom v.1 * leg12AlgHom (v⁻¹).1 =
      leg12AlgHom u.1 * leg23AlgHom w.1 := by
    rw [mul_assoc (leg12AlgHom u.1 * leg23AlgHom w.1), leg12AlgHom_mul_inv, mul_one]
  have h23 : leg23AlgHom v.1 * leg23AlgHom (v⁻¹).1 * leg12AlgHom u.1 * leg23AlgHom w.1 =
      leg12AlgHom u.1 * leg23AlgHom w.1 := by rw [leg23AlgHom_mul_inv, one_mul]
  rw [h12, h23]; abel

/-- Equivalence $[[u, w, v]] = 0 \iff [[w, u, v^{-1}]] = 0$ for invertible operators. -/
theorem isSolution_units_iff_right_inv (u w v : (Module.End R (V ⊗[R] V))ˣ) :
    IsSolution u.1 w.1 v.1 ↔ IsSolution w.1 u.1 (v⁻¹).1 := by
  simp only [isSolution_iff]; have hid := commutator_mul_leg12_inv_add u w v
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, zero_mul, zero_add] at hid
    calc commutator w.1 u.1 (v⁻¹).1
        = leg23AlgHom (v⁻¹).1 * (leg23AlgHom v.1 * commutator w.1 u.1 (v⁻¹).1) := by
            rw [← mul_assoc, leg23AlgHom_inv_mul, one_mul]
      _ = 0 := by rw [hid, mul_zero]
  · rw [h, mul_zero, add_zero] at hid
    calc commutator u.1 w.1 v.1
        = (commutator u.1 w.1 v.1 * leg12AlgHom (v⁻¹).1) * leg12AlgHom v.1 := by
            rw [mul_assoc, leg12AlgHom_inv_mul, mul_one]
      _ = 0 := by rw [hid, zero_mul]

/-- Equivalence $[[u, w, v]] = 0 \iff [[u^{-1}, v, w]] = 0$ for invertible operators. -/
theorem isSolution_units_iff_left_inv (u w v : (Module.End R (V ⊗[R] V))ˣ) :
    IsSolution u.1 w.1 v.1 ↔ IsSolution (u⁻¹).1 v.1 w.1 := by
  simp only [isSolution_iff]; have hid := commutator_mul_leg23_inv_add u w v
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, zero_mul, zero_add] at hid
    calc commutator (u⁻¹).1 v.1 w.1
        = leg12AlgHom (u⁻¹).1 * (leg12AlgHom u.1 * commutator (u⁻¹).1 v.1 w.1) := by
            rw [← mul_assoc, leg12AlgHom_inv_mul, one_mul]
      _ = 0 := by rw [hid, mul_zero]
  · rw [h, mul_zero, add_zero] at hid
    calc commutator u.1 w.1 v.1
        = (commutator u.1 w.1 v.1 * leg23AlgHom (u⁻¹).1) * leg23AlgHom u.1 := by
            rw [mul_assoc, leg23AlgHom_inv_mul, mul_one]
      _ = 0 := by rw [hid, zero_mul]

/-- Equivalence $[[u, w, v]] = 0 \iff [[v, u^{-1}, w^{-1}]] = 0$ for invertible operators. -/
theorem isSolution_units_iff_rot_right (u w v : (Module.End R (V ⊗[R] V))ˣ) :
    IsSolution u.1 w.1 v.1 ↔ IsSolution v.1 (u⁻¹).1 (w⁻¹).1 :=
  (isSolution_units_iff_left_inv u w v).trans (isSolution_units_iff_right_inv u⁻¹ v w)

/-- Equivalence $[[u, w, v]] = 0 \iff [[w^{-1}, v^{-1}, u]] = 0$ for invertible operators. -/
theorem isSolution_units_iff_rot_left (u w v : (Module.End R (V ⊗[R] V))ˣ) :
    IsSolution u.1 w.1 v.1 ↔ IsSolution (w⁻¹).1 (v⁻¹).1 u.1 :=
  (isSolution_units_iff_right_inv u w v).trans (isSolution_units_iff_left_inv w u v⁻¹)

/-- Equivalence $[[u, w, v]] = 0 \iff [[v^{-1}, w^{-1}, u^{-1}]] = 0$ for invertible operators. -/
theorem isSolution_units_iff_inv_rev (u w v : (Module.End R (V ⊗[R] V))ˣ) :
    IsSolution u.1 w.1 v.1 ↔ IsSolution (v⁻¹).1 (w⁻¹).1 (u⁻¹).1 :=
  (isSolution_units_iff_rot_left u w v).trans (isSolution_units_iff_right_inv w⁻¹ v⁻¹ u)

/-- Six-fold equivalence of the Yang-Baxter equation under inversions and permutations of
invertible operators $u, w, v$. -/
theorem isSolution_units_tfae (u w v : (Module.End R (V ⊗[R] V))ˣ) :
    List.TFAE
      [IsSolution u.1 w.1 v.1, IsSolution w.1 u.1 (v⁻¹).1, IsSolution (u⁻¹).1 v.1 w.1,
       IsSolution (v⁻¹).1 (w⁻¹).1 (u⁻¹).1, IsSolution v.1 (u⁻¹).1 (w⁻¹).1,
       IsSolution (w⁻¹).1 (v⁻¹).1 u.1] := by
  rw [List.tfae_cons_cons, List.tfae_cons_cons, List.tfae_cons_cons,
    List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨isSolution_units_iff_right_inv u w v,
    (isSolution_units_iff_right_inv u w v).symm.trans (isSolution_units_iff_left_inv u w v),
    (isSolution_units_iff_left_inv u w v).symm.trans (isSolution_units_iff_inv_rev u w v),
    (isSolution_units_iff_inv_rev u w v).symm.trans (isSolution_units_iff_rot_right u w v),
    (isSolution_units_iff_rot_right u w v).symm.trans (isSolution_units_iff_rot_left u w v),
    List.tfae_singleton _⟩

/-- For every operator $u \in \mathrm{End}_R(V \otimes_R V)$, $[[1, u, u]] = 0$. -/
@[simp] theorem isSolution_one_left (u : Module.End R (V ⊗[R] V)) : IsSolution 1 u u := by
  simp [isSolution_iff, commutator_def]

/-- For every operator $u \in \mathrm{End}_R(V \otimes_R V)$, $[[u, u, 1]] = 0$. -/
@[simp] theorem isSolution_one_right (u : Module.End R (V ⊗[R] V)) : IsSolution u u 1 := by
  simp [isSolution_iff, commutator_def]

/-- For every invertible operator $u \in \mathrm{End}_R(V \otimes_R V)^\times$,
$[[u, 1, u^{-1}]] = 0$. -/
@[simp] theorem isSolution_one_middle_inv_right (u : (Module.End R (V ⊗[R] V))ˣ) :
    IsSolution u.1 1 (u⁻¹).1 := by
  rw [isSolution_iff, commutator_def, map_one, map_one, mul_one, mul_one,
    leg12AlgHom_mul_inv, leg23AlgHom_inv_mul, sub_self]

/-- For every invertible operator $u \in \mathrm{End}_R(V \otimes_R V)^\times$,
$[[u^{-1}, 1, u]] = 0$. -/
@[simp] theorem isSolution_one_middle_inv_left (u : (Module.End R (V ⊗[R] V))ˣ) :
    IsSolution (u⁻¹).1 1 u.1 := by simpa using isSolution_one_middle_inv_right u⁻¹
end CommutatorAndSolutions

/-! ### Concrete Specializations to $\mathbb{C}^n$ -/

section ComplexVectorSpace
/-- Right-shift Yang-Baxter commutator identity on $V = \mathbb{C}^n$. -/
theorem commutator_mul_leg23_inv_add_complexVec (n : ℕ)
    (u w v : (Module.End ℂ ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)))ˣ) :
    commutator u.1 w.1 v.1 * leg23AlgHom (u⁻¹).1 +
      leg12AlgHom u.1 * commutator (u⁻¹).1 v.1 w.1 = 0 := commutator_mul_leg23_inv_add u w v

/-- Left-shift Yang-Baxter commutator identity on $V = \mathbb{C}^n$. -/
theorem commutator_mul_leg12_inv_add_complexVec (n : ℕ)
    (u w v : (Module.End ℂ ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)))ˣ) :
    commutator u.1 w.1 v.1 * leg12AlgHom (v⁻¹).1 +
      leg23AlgHom v.1 * commutator w.1 u.1 (v⁻¹).1 = 0 := commutator_mul_leg12_inv_add u w v

/-- Six-fold equivalence of invertible Yang-Baxter solutions on $V = \mathbb{C}^n$. -/
theorem isSolution_units_tfae_complexVec (n : ℕ)
    (u w v : (Module.End ℂ ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)))ˣ) :
    List.TFAE
      [IsSolution u.1 w.1 v.1, IsSolution w.1 u.1 (v⁻¹).1, IsSolution (u⁻¹).1 v.1 w.1,
       IsSolution (v⁻¹).1 (w⁻¹).1 (u⁻¹).1, IsSolution v.1 (u⁻¹).1 (w⁻¹).1,
       IsSolution (w⁻¹).1 (v⁻¹).1 u.1] := isSolution_units_tfae u w v

/-- Left-identity Yang-Baxter solution $[[I, u, u]] = 0$ on $V = \mathbb{C}^n$. -/
theorem isSolution_one_left_complexVec (n : ℕ)
    (u : Module.End ℂ ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ))) : IsSolution 1 u u := isSolution_one_left u

/-- Right-identity Yang-Baxter solution $[[u, u, I]] = 0$ on $V = \mathbb{C}^n$. -/
theorem isSolution_one_right_complexVec (n : ℕ)
    (u : Module.End ℂ ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ))) : IsSolution u u 1 := isSolution_one_right u

/-- Middle-identity Yang-Baxter solution $[[u, I, u^{-1}]] = 0$ on $V = \mathbb{C}^n$. -/
theorem isSolution_one_middle_inv_right_complexVec (n : ℕ)
    (u : (Module.End ℂ ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)))ˣ) : IsSolution u.1 1 (u⁻¹).1 :=
  isSolution_one_middle_inv_right u

/-- Middle-identity Yang-Baxter solution $[[u^{-1}, I, u]] = 0$ on $V = \mathbb{C}^n$. -/
theorem isSolution_one_middle_inv_left_complexVec (n : ℕ)
    (u : (Module.End ℂ ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)))ˣ) : IsSolution (u⁻¹).1 1 u.1 :=
  isSolution_one_middle_inv_left u
end ComplexVectorSpace

/-! ### Magmoid Hierarchy, Algebraic Groupoids, and Partial Groupoid Bridge -/

/-- A partial magmoid on $M$, equipped with a partial binary operation `mul? : M → M → Option M`. -/
@[ext] structure Magmoid (M : Type u) where
  /-- Partial binary multiplication returning `none` when undefined. -/
  mul? : M → M → Option M

namespace Magmoid
variable {M : Type u} (ℳ : Magmoid M)

/-- Composability predicate asserting that $u * v$ is defined in `ℳ`. -/
def Comp (u v : M) : Prop := (ℳ.mul? u v).isSome
lemma comp_def (u v : M) : ℳ.Comp u v = ((ℳ.mul? u v).isSome = true) := rfl
@[simp, grind =] lemma comp_iff_isSome {u v : M} : ℳ.Comp u v ↔ (ℳ.mul? u v).isSome := Iff.rfl

/-- A magmoid is quasiassociative if whenever $u * v$ and $v * w$ exist, $(u * v) * w$ is defined
if and only if $u * (v * w)$ is defined, and the two partial products coincide as `Option M`. -/
def IsQuasiassociative : Prop :=
  ∀ u v w : M, (ℳ.mul? u v).isSome → (ℳ.mul? v w).isSome →
    (((ℳ.mul? u v).bind (ℳ.mul? · w)).isSome ↔ ((ℳ.mul? v w).bind (ℳ.mul? u ·)).isSome) ∧
      (ℳ.mul? u v).bind (ℳ.mul? · w) = (ℳ.mul? v w).bind (ℳ.mul? u ·)
lemma isQuasiassociative_def :
    ℳ.IsQuasiassociative = ∀ u v w : M, (ℳ.mul? u v).isSome → (ℳ.mul? v w).isSome →
      (((ℳ.mul? u v).bind (ℳ.mul? · w)).isSome ↔ ((ℳ.mul? v w).bind (ℳ.mul? u ·)).isSome) ∧
        (ℳ.mul? u v).bind (ℳ.mul? · w) = (ℳ.mul? v w).bind (ℳ.mul? u ·) := rfl

/-- Characterization of `YangBaxter.Magmoid.IsQuasiassociative` via equality of `Option.bind`. -/
theorem isQuasiassociative_iff_bind_eq :
    ℳ.IsQuasiassociative ↔ ∀ u v w : M, (ℳ.mul? u v).isSome → (ℳ.mul? v w).isSome →
      (ℳ.mul? u v).bind (ℳ.mul? · w) = (ℳ.mul? v w).bind (ℳ.mul? u ·) :=
  ⟨fun h u v w huv hvw ↦ (h u v w huv hvw).2,
    fun h u v w huv hvw ↦ ⟨by rw [h u v w huv hvw], h u v w huv hvw⟩⟩

/-- A magmoid is associative if whenever $u * v$ and $v * w$ exist, both $(u * v) * w$ and
$u * (v * w)$ exist and are equal. -/
def IsAssociative : Prop :=
  ∀ u v w : M, (ℳ.mul? u v).isSome → (ℳ.mul? v w).isSome →
    ((ℳ.mul? u v).bind (ℳ.mul? · w)).isSome ∧ ((ℳ.mul? v w).bind (ℳ.mul? u ·)).isSome ∧
      (ℳ.mul? u v).bind (ℳ.mul? · w) = (ℳ.mul? v w).bind (ℳ.mul? u ·)
lemma isAssociative_def :
    ℳ.IsAssociative = ∀ u v w : M, (ℳ.mul? u v).isSome → (ℳ.mul? v w).isSome →
      ((ℳ.mul? u v).bind (ℳ.mul? · w)).isSome ∧ ((ℳ.mul? v w).bind (ℳ.mul? u ·)).isSome ∧
        (ℳ.mul? u v).bind (ℳ.mul? · w) = (ℳ.mul? v w).bind (ℳ.mul? u ·) := rfl

/-- Every associative magmoid is quasiassociative. -/
theorem IsAssociative.isQuasiassociative {ℳ : Magmoid M} (h : ℳ.IsAssociative) :
    ℳ.IsQuasiassociative := fun u v w huv hvw ↦
  let ⟨h1, h2, heq⟩ := h u v w huv hvw; ⟨⟨fun _ ↦ h2, fun _ ↦ h1⟩, heq⟩

/-- A magmoid is unital if there exists a unique element $e \in M$ satisfying $u * e = u$ and
$e * u = u$ for all $u \in M$. -/
def IsUnital : Prop := ∃! e : M, ∀ u : M, ℳ.mul? u e = some u ∧ ℳ.mul? e u = some u
lemma isUnital_def :
    ℳ.IsUnital = ∃! e : M, ∀ u : M, ℳ.mul? u e = some u ∧ ℳ.mul? e u = some u := rfl

/-- Any two-sided global identity in a magmoid is automatically unique. -/
theorem IsUnital.of_exists {ℳ : Magmoid M}
    (h : ∃ e : M, ∀ u : M, ℳ.mul? u e = some u ∧ ℳ.mul? e u = some u) : ℳ.IsUnital :=
  let ⟨e, he⟩ := h; ⟨e, he, fun e' he' ↦ Option.some.inj ((he e').2.symm.trans (he' e).1)⟩
end Magmoid

/-- An involution magmoid is a partial magmoid equipped with an involutive unary operation `inv`
reversing defined products: $(u * v)^{-1} = v^{-1} * u^{-1}$. -/
@[ext] structure InvolutionMagmoid (M : Type u) extends Magmoid M where
  /-- Total unary inversion map. -/
  inv : M → M
  /-- Involution law $(u^{-1})^{-1} = u$. -/
  inv_inv : ∀ u : M, inv (inv u) = u
  /-- Anti-multiplicativity on defined products: if $u * v = w$, then $v^{-1} * u^{-1} = w^{-1}$. -/
  mul?_inv_rev : ∀ {u v w : M}, mul? u v = some w → mul? (inv v) (inv u) = some (inv w)

namespace InvolutionMagmoid
variable {M : Type u} (ℐ : InvolutionMagmoid M)

@[simp, grind =] theorem inv_inv_eq (u : M) : ℐ.inv (ℐ.inv u) = u := ℐ.inv_inv u

/-- Inversion reverses composability in an `InvolutionMagmoid`. -/
theorem comp_inv_rev_iff {u v : M} :
    (ℐ.mul? (ℐ.inv v) (ℐ.inv u)).isSome ↔ (ℐ.mul? u v).isSome := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    have h' := ℐ.mul?_inv_rev hw; rw [ℐ.inv_inv, ℐ.inv_inv] at h'; simp [h']
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h; simp [ℐ.mul?_inv_rev hw]
end InvolutionMagmoid

/-- An invertible magmoid (or invertible quasigroupoid) is an involution magmoid satisfying right
and left cancellation $(u * v) * v^{-1} = u$ and $u^{-1} * (u * v) = v$ whenever $u * v$ exists. -/
@[ext] structure InvertibleMagmoid (M : Type u) extends InvolutionMagmoid M where
  /-- Right cancellation: if $u * v = w$, then $w * v^{-1} = u$. -/
  mul?_cancel_right : ∀ {u v w : M}, mul? u v = some w → mul? w (inv v) = some u
  /-- Left cancellation: if $u * v = w$, then $u^{-1} * w = v$. -/
  mul?_cancel_left : ∀ {u v w : M}, mul? u v = some w → mul? (inv u) w = some v

namespace InvertibleMagmoid
variable {M : Type u} (ℳ : InvertibleMagmoid M)

/-- Derived cancellation identity: if $u * v = w$, then $v * w^{-1} = u^{-1}$. -/
theorem mul?_inv_prod_right {u v w : M} (h : ℳ.mul? u v = some w) :
    ℳ.mul? v (ℳ.inv w) = some (ℳ.inv u) := by
  simpa [InvolutionMagmoid.inv_inv] using ℳ.mul?_cancel_left (ℳ.mul?_inv_rev h)

/-- Derived cancellation identity: if $u * v = w$, then $w^{-1} * u = v^{-1}$. -/
theorem mul?_inv_prod_left {u v w : M} (h : ℳ.mul? u v = some w) :
    ℳ.mul? (ℳ.inv w) u = some (ℳ.inv v) := by
  simpa [InvolutionMagmoid.inv_inv] using ℳ.mul?_cancel_right (ℳ.mul?_inv_rev h)
end InvertibleMagmoid

/-- Single-sorted algebraic groupoid on $G$, axiomatized by partial multiplication `mul?` and
inversion `inv` satisfying two-way partial associativity, universal composability with inverses,
and left/right inverse cancellation. -/
@[ext] structure AlgebraicGroupoid (G : Type u) where
  /-- Partial binary multiplication returning `none` when undefined. -/
  mul? : G → G → Option G
  /-- Total unary inversion map. -/
  inv : G → G
  /-- Forward associativity: if $a * b$ and $b * c$ are defined, then $(a * b) * c$ and
  $a * (b * c)$ are defined and equal. -/
  assoc_of_comp : ∀ a b c : G, (mul? a b).isSome → (mul? b c).isSome →
    ((mul? a b).bind (mul? · c)).isSome ∧ ((mul? b c).bind (mul? a ·)).isSome ∧
      (mul? a b).bind (mul? · c) = (mul? b c).bind (mul? a ·)
  /-- Converse associativity: if $(a * b) * c$ and $a * (b * c)$ are defined, then both $a * b$ and
  $b * c$ are defined and $(a * b) * c = a * (b * c)$. -/
  comp_of_assoc : ∀ a b c : G,
    ((mul? a b).bind (mul? · c)).isSome → ((mul? b c).bind (mul? a ·)).isSome →
      (mul? a b).isSome ∧ (mul? b c).isSome ∧
        (mul? a b).bind (mul? · c) = (mul? b c).bind (mul? a ·)
  /-- Left inverse composability: $a^{-1} * a$ is always defined. -/
  comp_inv_self : ∀ a : G, (mul? (inv a) a).isSome
  /-- Right inverse composability: $a * a^{-1}$ is always defined. -/
  comp_self_inv : ∀ a : G, (mul? a (inv a)).isSome
  /-- Right inverse cancellation: if $a * b$ is defined, then $(a * b) * b^{-1} = a$. -/
  cancel_right : ∀ a b : G, (mul? a b).isSome → (mul? a b).bind (mul? · (inv b)) = some a
  /-- Left inverse cancellation: if $a * b$ is defined, then $a^{-1} * (a * b) = b$. -/
  cancel_left : ∀ a b : G, (mul? a b).isSome → (mul? a b).bind (mul? (inv a) ·) = some b

namespace AlgebraicGroupoid
variable {G : Type u} (𝒢 : AlgebraicGroupoid G)

/-- Involution law $(a^{-1})^{-1} = a$ derived from the axioms of `YangBaxter.AlgebraicGroupoid`. -/
@[simp, grind =] theorem inv_inv (a : G) : 𝒢.inv (𝒢.inv a) = a := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (𝒢.comp_inv_self a)
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp (𝒢.comp_self_inv a)
  obtain ⟨h, hh⟩ := Option.isSome_iff_exists.mp (𝒢.comp_self_inv (𝒢.inv a))
  have ha1 : 𝒢.mul? (𝒢.inv (𝒢.inv a)) e = some a := by
    simpa [he] using 𝒢.cancel_left (𝒢.inv a) a (by simp [he])
  have hf_inv : 𝒢.mul? f (𝒢.inv (𝒢.inv a)) = some a := by
    simpa [hf] using 𝒢.cancel_right a (𝒢.inv a) (by simp [hf])
  have hah : 𝒢.mul? a h = some a := by
    have hassoc := (𝒢.assoc_of_comp a (𝒢.inv a) (𝒢.inv (𝒢.inv a)) (by simp [hf]) (by simp [hh])).2.2
    rw [hf, hh, Option.bind_some, Option.bind_some, hf_inv] at hassoc; exact hassoc.symm
  have he_eq_h : e = h := Option.some.inj (by
    have hc := 𝒢.cancel_left a h (by simp [hah]); rwa [hah, Option.bind_some, he] at hc)
  rw [← he_eq_h] at hh
  have ha2 : 𝒢.mul? (𝒢.inv (𝒢.inv a)) e = some (𝒢.inv (𝒢.inv a)) := by
    simpa [hh] using 𝒢.cancel_left (𝒢.inv a) (𝒢.inv (𝒢.inv a)) (by simp [hh])
  exact Option.some.inj (ha2.symm.trans ha1)

/-- Anti-multiplicativity $(a * b)^{-1} = b^{-1} * a^{-1}$ derived from the axioms of
`YangBaxter.AlgebraicGroupoid`. -/
theorem mul?_inv_rev {a b c : G} (h : 𝒢.mul? a b = some c) :
    𝒢.mul? (𝒢.inv b) (𝒢.inv a) = some (𝒢.inv c) := by
  have h1 : 𝒢.mul? (𝒢.inv a) c = some b := by simpa [h] using 𝒢.cancel_left a b (by simp [h])
  have h2 : 𝒢.mul? b (𝒢.inv c) = some (𝒢.inv a) := by
    simpa [h1] using 𝒢.cancel_right (𝒢.inv a) c (by simp [h1])
  simpa [h2] using 𝒢.cancel_left b (𝒢.inv c) (by simp [h2])

/-- Underlying `YangBaxter.InvertibleMagmoid` of an `YangBaxter.AlgebraicGroupoid`. -/
def toInvertibleMagmoid (𝒢 : AlgebraicGroupoid G) : InvertibleMagmoid G where
  mul? := 𝒢.mul?
  inv := 𝒢.inv
  inv_inv := 𝒢.inv_inv
  mul?_inv_rev := 𝒢.mul?_inv_rev
  mul?_cancel_right {u v _} h := by simpa [h] using 𝒢.cancel_right u v (by simp [h])
  mul?_cancel_left {u v _} h := by simpa [h] using 𝒢.cancel_left u v (by simp [h])

@[simp, grind =] lemma toInvertibleMagmoid_mul? (a b : G) :
    𝒢.toInvertibleMagmoid.mul? a b = 𝒢.mul? a b := rfl
@[simp, grind =] lemma toInvertibleMagmoid_inv (a : G) :
    𝒢.toInvertibleMagmoid.inv a = 𝒢.inv a := rfl

/-- Underlying magmoid of an `YangBaxter.AlgebraicGroupoid` is associative. -/
theorem isAssociative_toMagmoid : 𝒢.toInvertibleMagmoid.toMagmoid.IsAssociative := 𝒢.assoc_of_comp

/-- Canonical equivalence between `YangBaxter.AlgebraicGroupoid G` and
`CategoryTheory.RenaultGroupoid G` preserving partial multiplication and inversion. -/
def equivRenaultGroupoid : AlgebraicGroupoid G ≃ CategoryTheory.RenaultGroupoid G where
  toFun 𝒢 :=
    { mul? := 𝒢.mul?, inv := 𝒢.inv, inv_inv := 𝒢.inv_inv,
      mul?_assoc_of_comp := fun g h l hgh hhl ↦
        ⟨(𝒢.assoc_of_comp g h l hgh hhl).2.1, (𝒢.assoc_of_comp g h l hgh hhl).2.2.symm⟩,
      comp_inv_self := 𝒢.comp_inv_self, inv_mul_cancel_left := 𝒢.cancel_left,
      comp_self_inv := 𝒢.comp_self_inv, mul_inv_cancel_right := 𝒢.cancel_right }
  invFun ℛ :=
    { mul? := ℛ.mul?, inv := ℛ.inv,
      assoc_of_comp := fun a b c hab hbc ↦ by
        obtain ⟨hr, heq⟩ := ℛ.mul?_assoc_of_comp a b c hab hbc; exact ⟨heq ▸ hr, hr, heq.symm⟩,
      comp_of_assoc := fun a b c habc ha_bc ↦ by
        have hab : (ℛ.mul? a b).isSome := by cases h : ℛ.mul? a b <;> simp_all
        have hbc : (ℛ.mul? b c).isSome := by cases h : ℛ.mul? b c <;> simp_all
        exact ⟨hab, hbc, (ℛ.mul?_assoc_of_comp a b c hab hbc).2.symm⟩,
      comp_inv_self := ℛ.comp_inv_self, comp_self_inv := ℛ.comp_self_inv,
      cancel_right := ℛ.mul_inv_cancel_right, cancel_left := ℛ.inv_mul_cancel_left }
  left_inv _ := AlgebraicGroupoid.ext rfl rfl
  right_inv _ := CategoryTheory.RenaultGroupoid.ext rfl rfl

@[simp, grind =] lemma equivRenaultGroupoid_apply_mul? (a b : G) :
    (equivRenaultGroupoid 𝒢).mul? a b = 𝒢.mul? a b := rfl
@[simp, grind =] lemma equivRenaultGroupoid_apply_inv (a : G) :
    (equivRenaultGroupoid 𝒢).inv a = 𝒢.inv a := rfl
@[simp, grind =] lemma equivRenaultGroupoid_symm_apply_mul? (ℛ : CategoryTheory.RenaultGroupoid G)
    (a b : G) : (equivRenaultGroupoid.symm ℛ).mul? a b = ℛ.mul? a b := rfl
@[simp, grind =] lemma equivRenaultGroupoid_symm_apply_inv (ℛ : CategoryTheory.RenaultGroupoid G)
    (a : G) : (equivRenaultGroupoid.symm ℛ).inv a = ℛ.inv a := rfl

/-- Conversion from `YangBaxter.AlgebraicGroupoid G` to Lawson's
`CategoryTheory.PartialGroupoid G` with identical partial multiplication. -/
def toPartialGroupoid (𝒢 : AlgebraicGroupoid G) : CategoryTheory.PartialGroupoid G :=
  CategoryTheory.PartialGroupoid.ofRenaultGroupoid (equivRenaultGroupoid 𝒢)

@[simp, grind =] lemma toPartialGroupoid_mul? (a b : G) :
    𝒢.toPartialGroupoid.mul? a b = 𝒢.mul? a b := rfl
@[simp, grind =] lemma toPartialGroupoid_inv (a : G) :
    𝒢.toPartialGroupoid.inv a = 𝒢.inv a := by simp [toPartialGroupoid]

/-- Canonical equivalence between `YangBaxter.AlgebraicGroupoid G` and
`CategoryTheory.PartialGroupoid G`. -/
noncomputable def equivPartialGroupoid :
    AlgebraicGroupoid G ≃ CategoryTheory.PartialGroupoid G :=
  equivRenaultGroupoid.trans (CategoryTheory.PartialGroupoid.equivRenaultGroupoid G).symm
end AlgebraicGroupoid

/-! ### Projective Yang-Baxter Composition and Associativity Conjectures -/

section ProjectiveYangBaxter
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A subset $A \subseteq \mathrm{End}_K(V \otimes_K V)$ is a Yang-Baxter uniqueness set if every
element of $A$ is invertible, $A$ is closed under operator inversion, and for any $u, v \in A$ all
solutions $w \in A$ to $[[u, w, v]] = 0$ coincide up to nonzero scalar multiples in $K^\times$. -/
def IsYBUniqueSet (A : Set (Module.End K (V ⊗[K] V))) : Prop :=
  (∀ a ∈ A, IsUnit a) ∧ (∀ u : (Module.End K (V ⊗[K] V))ˣ, u.1 ∈ A → (u⁻¹).1 ∈ A) ∧
    (∀ u ∈ A, ∀ v ∈ A, ∀ w₁ ∈ A, ∀ w₂ ∈ A,
      IsSolution u w₁ v → IsSolution u w₂ v → ∃ c : Kˣ, w₁ = c.1 • w₂)
lemma isYBUniqueSet_def (A : Set (Module.End K (V ⊗[K] V))) :
    IsYBUniqueSet A = ((∀ a ∈ A, IsUnit a) ∧ (∀ u : (Module.End K (V ⊗[K] V))ˣ, u.1 ∈ A →
      (u⁻¹).1 ∈ A) ∧ ∀ u ∈ A, ∀ v ∈ A, ∀ w₁ ∈ A, ∀ w₂ ∈ A,
        IsSolution u w₁ v → IsSolution u w₂ v → ∃ c : Kˣ, w₁ = c.1 • w₂) := rfl

/-- A subset $A \subseteq \mathrm{End}_K(V \otimes_K V)$ is a total Yang-Baxter set if it is a
`YangBaxter.IsYBUniqueSet` and every pair $u, v \in A$ admits a Yang-Baxter solution $w \in A$. -/
def IsTotalYBSet (A : Set (Module.End K (V ⊗[K] V))) : Prop :=
  IsYBUniqueSet A ∧ ∀ u ∈ A, ∀ v ∈ A, ∃ w ∈ A, IsSolution u w v
lemma isTotalYBSet_def (A : Set (Module.End K (V ⊗[K] V))) :
    IsTotalYBSet A = (IsYBUniqueSet A ∧ ∀ u ∈ A, ∀ v ∈ A, ∃ w ∈ A, IsSolution u w v) := rfl

/-- Every `YangBaxter.IsTotalYBSet` is a `YangBaxter.IsYBUniqueSet`. -/
theorem IsTotalYBSet.isYBUniqueSet {A : Set (Module.End K (V ⊗[K] V))} (hA : IsTotalYBSet A) :
    IsYBUniqueSet A := hA.1

/-- Projective image $\mathbb{P}(A)$ inside `Projectivization K (Module.End K (V ⊗[K] V))`
consisting of projective classes represented by nonzero operators in $A$. -/
def ProjYB (A : Set (Module.End K (V ⊗[K] V))) : Type _ :=
  {p : Projectivization K (Module.End K (V ⊗[K] V)) //
    ∃ a ∈ A, ∃ ha : a ≠ 0, Projectivization.mk K a ha = p}

/-- Scale-invariant Yang-Baxter solution predicate on projective operator classes. -/
def IsProjSolution (p r q : Projectivization K (Module.End K (V ⊗[K] V))) : Prop :=
  IsSolution p.rep r.rep q.rep
lemma isProjSolution_def (p r q : Projectivization K (Module.End K (V ⊗[K] V))) :
    IsProjSolution p r q = IsSolution p.rep r.rep q.rep := rfl
@[simp, grind =] lemma isProjSolution_mk_iff {u w v : Module.End K (V ⊗[K] V)}
    (hu : u ≠ 0) (hw : w ≠ 0) (hv : v ≠ 0) :
    IsProjSolution (Projectivization.mk K u hu) (Projectivization.mk K w hw)
      (Projectivization.mk K v hv) ↔ IsSolution u w v := by
  rw [isProjSolution_def]
  obtain ⟨cu, hcu⟩ := Projectivization.exists_smul_eq_mk_rep K u hu
  obtain ⟨cw, hcw⟩ := Projectivization.exists_smul_eq_mk_rep K w hw
  obtain ⟨cv, hcv⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [← hcu, ← hcw, ← hcv, Units.smul_def, Units.smul_def, Units.smul_def,
    isSolution_units_smul_left_iff, isSolution_units_smul_middle_iff,
    isSolution_units_smul_right_iff]

private lemma projYB_unique_solution {A : Set (Module.End K (V ⊗[K] V))} (hA : IsYBUniqueSet A)
    {p q r₁ r₂ : ProjYB A} (h1 : IsProjSolution p.1 r₁.1 q.1)
    (h2 : IsProjSolution p.1 r₂.1 q.1) : r₁ = r₂ := by
  obtain ⟨u, huA, hu0, rfl_p⟩ := p.2; obtain ⟨v, hvA, hv0, rfl_q⟩ := q.2
  obtain ⟨w₁, hw₁A, hw₁0, rfl_r₁⟩ := r₁.2; obtain ⟨w₂, hw₂A, hw₂0, rfl_r₂⟩ := r₂.2
  rw [← rfl_p, ← rfl_r₁, ← rfl_q, isProjSolution_mk_iff] at h1
  rw [← rfl_p, ← rfl_r₂, ← rfl_q, isProjSolution_mk_iff] at h2
  obtain ⟨c, hc⟩ := hA.2.2 u huA v hvA w₁ hw₁A w₂ hw₂A h1 h2
  apply Subtype.ext; rw [← rfl_r₁, ← rfl_r₂, Projectivization.mk_eq_mk_iff]
  exact ⟨c, by simpa [Units.smul_def] using hc.symm⟩

/-- Partial Yang-Baxter composition on `YangBaxter.ProjYB A` sending $(p, q)$ to the unique
$r \in \mathbb{P}(A)$ satisfying $[[p, r, q]] = 0$, or `none` if none lies in $\mathbb{P}(A)$. -/
noncomputable def projYBMul? {A : Set (Module.End K (V ⊗[K] V))}
    (p q : ProjYB A) : Option (ProjYB A) := by
  classical
  exact if h : ∃ r : ProjYB A, IsProjSolution p.1 r.1 q.1 then some h.choose else none

/-- Characterization of `YangBaxter.projYBMul?`: $p * q = \mathrm{some}(r)$ if and only if $r$
solves the projective Yang-Baxter equation for $(p, q)$. -/
theorem projYBMul?_eq_some_iff {A : Set (Module.End K (V ⊗[K] V))}
    (hA : IsYBUniqueSet A) {p q r : ProjYB A} :
    projYBMul? p q = some r ↔ IsProjSolution p.1 r.1 q.1 := by
  classical
  unfold projYBMul?; split_ifs with h
  · exact ⟨fun heq ↦ Option.some.inj heq ▸ h.choose_spec,
      fun hr ↦ congrArg some (projYB_unique_solution hA h.choose_spec hr)⟩
  · exact ⟨by simp, fun hr ↦ False.elim (h ⟨r, hr⟩)⟩

private lemma exists_unit_rep_of_projYB {A : Set (Module.End K (V ⊗[K] V))} (hA : IsYBUniqueSet A)
    (p : ProjYB A) : ∃ (u : (Module.End K (V ⊗[K] V))ˣ) (hu0 : u.1 ≠ 0),
      (u⁻¹).1 ≠ 0 ∧ u.1 ∈ A ∧ (u⁻¹).1 ∈ A ∧ Projectivization.mk K u.1 hu0 = p.1 := by
  obtain ⟨a, haA, ha0, hap⟩ := p.2
  have hnt : Nontrivial (Module.End K (V ⊗[K] V)) := ⟨⟨a, 0, ha0⟩⟩
  let u : (Module.End K (V ⊗[K] V))ˣ := (hA.1 a haA).unit
  have huA : u.1 ∈ A := by simpa [u] using haA
  exact ⟨u, by simpa [u] using ha0, @Units.ne_zero _ _ hnt u⁻¹, huA, hA.2.1 u huA,
    by simpa [u] using hap⟩

private lemma units_inv_smul_of_val_eq {E : Type*} [Ring E] [Algebra K E]
    {u₁ u₂ : Eˣ} {c : Kˣ} (hc : (c : K) • u₂.1 = u₁.1) :
    (c⁻¹ : Kˣ).1 • (u₂⁻¹).1 = (u₁⁻¹).1 := by
  have hunit : Units.map (algebraMap K E).toMonoidHom c * u₂ = u₁ := by
    ext; simpa [Algebra.smul_def] using hc
  have hinv : u₁⁻¹ = u₂⁻¹ * (Units.map (algebraMap K E).toMonoidHom c)⁻¹ := by
    rw [← hunit, mul_inv_rev]
  have hcomm : u₂⁻¹ * (Units.map (algebraMap K E).toMonoidHom c)⁻¹ =
      Units.map (algebraMap K E).toMonoidHom c⁻¹ * u₂⁻¹ := by
    rw [← map_inv]; ext; exact (Algebra.commutes _ _).symm
  simpa [Algebra.smul_def] using congrArg Units.val (hinv.trans hcomm).symm

/-- Projective operator inversion on `YangBaxter.ProjYB A` sending $[u]$ to $[u^{-1}]$. -/
noncomputable def projYBInv {A : Set (Module.End K (V ⊗[K] V))} (hA : IsYBUniqueSet A)
    (p : ProjYB A) : ProjYB A :=
  let a := p.2.choose; let haA := p.2.choose_spec.1; let ha0 := p.2.choose_spec.2.choose
  have hnt : Nontrivial (Module.End K (V ⊗[K] V)) := ⟨⟨a, 0, ha0⟩⟩
  let u : (Module.End K (V ⊗[K] V))ˣ := (hA.1 a haA).unit
  have hu_inv0 : (u⁻¹).1 ≠ 0 := @Units.ne_zero _ _ hnt u⁻¹
  have hu_invA : (u⁻¹).1 ∈ A := hA.2.1 u (by simpa [u] using haA)
  ⟨Projectivization.mk K (u⁻¹).1 hu_inv0, (u⁻¹).1, hu_invA, hu_inv0, rfl⟩

/-- Explicit evaluation of `YangBaxter.projYBInv` on any unit representative $u \in A$. -/
theorem projYBInv_val_eq_mk {A : Set (Module.End K (V ⊗[K] V))} (hA : IsYBUniqueSet A)
    {p : ProjYB A} {u : (Module.End K (V ⊗[K] V))ˣ}
    (hu0 : u.1 ≠ 0) (hu_inv0 : (u⁻¹).1 ≠ 0) (hp : Projectivization.mk K u.1 hu0 = p.1) :
    (projYBInv hA p).1 = Projectivization.mk K (u⁻¹).1 hu_inv0 := by
  let a := p.2.choose; let haA := p.2.choose_spec.1; let ha0 := p.2.choose_spec.2.choose
  have hap : Projectivization.mk K a ha0 = p.1 := p.2.choose_spec.2.choose_spec
  have hnt : Nontrivial (Module.End K (V ⊗[K] V)) := ⟨⟨a, 0, ha0⟩⟩
  let u₀ : (Module.End K (V ⊗[K] V))ˣ := (hA.1 a haA).unit
  have hu₀0 : u₀.1 ≠ 0 := by simpa [u₀] using ha0
  have hp₀ : Projectivization.mk K u₀.1 hu₀0 = p.1 := by simpa [u₀] using hap
  have hdef : (projYBInv hA p).1 =
      Projectivization.mk K (u₀⁻¹).1 (@Units.ne_zero _ _ hnt u₀⁻¹) := rfl
  rw [hdef, Projectivization.mk_eq_mk_iff]
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K u₀.1 u.1 hu₀0 hu0).mp (hp₀.trans hp.symm)
  refine ⟨c⁻¹, ?_⟩; rw [Units.smul_def]
  exact units_inv_smul_of_val_eq (by simpa [Units.smul_def] using hc)

/-- Projective operator inversion on `YangBaxter.ProjYB A` is involutive: $(p^{-1})^{-1} = p$. -/
@[simp, grind =] theorem projYBInv_inv {A : Set (Module.End K (V ⊗[K] V))} (hA : IsYBUniqueSet A)
    (p : ProjYB A) : projYBInv hA (projYBInv hA p) = p := by
  obtain ⟨u, hu0, hu_inv0, _, _, hp⟩ := exists_unit_rep_of_projYB hA p; apply Subtype.ext
  have h1 := projYBInv_val_eq_mk hA hu0 hu_inv0 hp
  have h2 := projYBInv_val_eq_mk hA (u := u⁻¹) hu_inv0 (by simpa using hu0) h1.symm
  simpa [inv_inv] using h2.trans hp

/-- Anti-multiplicativity $(p * q)^{-1} = q^{-1} * p^{-1}$ on `YangBaxter.ProjYB A`. -/
theorem projYBMul?_inv_rev {A : Set (Module.End K (V ⊗[K] V))} (hA : IsYBUniqueSet A)
    {p q r : ProjYB A} (h : projYBMul? p q = some r) :
    projYBMul? (projYBInv hA q) (projYBInv hA p) = some (projYBInv hA r) := by
  obtain ⟨u, hu0, hu_inv0, _, _, hp⟩ := exists_unit_rep_of_projYB hA p
  obtain ⟨v, hv0, hv_inv0, _, _, hq⟩ := exists_unit_rep_of_projYB hA q
  obtain ⟨w, hw0, hw_inv0, _, _, hr⟩ := exists_unit_rep_of_projYB hA r
  rw [projYBMul?_eq_some_iff hA, ← hp, ← hr, ← hq, isProjSolution_mk_iff] at h
  rw [projYBMul?_eq_some_iff hA, projYBInv_val_eq_mk hA hv0 hv_inv0 hq,
    projYBInv_val_eq_mk hA hw0 hw_inv0 hr, projYBInv_val_eq_mk hA hu0 hu_inv0 hp,
    isProjSolution_mk_iff]
  exact (isSolution_units_iff_inv_rev u w v).mp h

/-- Right cancellation $(p * q) * q^{-1} = p$ on `YangBaxter.ProjYB A`. -/
theorem projYBMul?_cancel_right {A : Set (Module.End K (V ⊗[K] V))} (hA : IsYBUniqueSet A)
    {p q r : ProjYB A} (h : projYBMul? p q = some r) :
    projYBMul? r (projYBInv hA q) = some p := by
  obtain ⟨u, hu0, _, _, _, hp⟩ := exists_unit_rep_of_projYB hA p
  obtain ⟨v, hv0, hv_inv0, _, _, hq⟩ := exists_unit_rep_of_projYB hA q
  obtain ⟨w, hw0, _, _, _, hr⟩ := exists_unit_rep_of_projYB hA r
  rw [projYBMul?_eq_some_iff hA, ← hp, ← hr, ← hq, isProjSolution_mk_iff] at h
  rw [projYBMul?_eq_some_iff hA, ← hr, ← hp, projYBInv_val_eq_mk hA hv0 hv_inv0 hq,
    isProjSolution_mk_iff]
  exact (isSolution_units_iff_right_inv u w v).mp h

/-- Left cancellation $p^{-1} * (p * q) = q$ on `YangBaxter.ProjYB A`. -/
theorem projYBMul?_cancel_left {A : Set (Module.End K (V ⊗[K] V))} (hA : IsYBUniqueSet A)
    {p q r : ProjYB A} (h : projYBMul? p q = some r) :
    projYBMul? (projYBInv hA p) r = some q := by
  obtain ⟨u, hu0, hu_inv0, _, _, hp⟩ := exists_unit_rep_of_projYB hA p
  obtain ⟨v, hv0, _, _, _, hq⟩ := exists_unit_rep_of_projYB hA q
  obtain ⟨w, hw0, _, _, _, hr⟩ := exists_unit_rep_of_projYB hA r
  rw [projYBMul?_eq_some_iff hA, ← hp, ← hr, ← hq, isProjSolution_mk_iff] at h
  rw [projYBMul?_eq_some_iff hA, projYBInv_val_eq_mk hA hu0 hu_inv0 hp, ← hq, ← hr,
    isProjSolution_mk_iff]
  exact (isSolution_units_iff_left_inv u w v).mp h

/-- Invertible magmoid structure on `YangBaxter.ProjYB A` induced by the Yang-Baxter equation. -/
noncomputable def projYBInvertibleMagmoid {A : Set (Module.End K (V ⊗[K] V))}
    (hA : IsYBUniqueSet A) : InvertibleMagmoid (ProjYB A) :=
  { mul? := projYBMul?, inv := projYBInv hA, inv_inv := projYBInv_inv hA,
    mul?_inv_rev := projYBMul?_inv_rev hA, mul?_cancel_right := projYBMul?_cancel_right hA,
    mul?_cancel_left := projYBMul?_cancel_left hA }
@[simp, grind =] lemma projYBInvertibleMagmoid_mul? {A : Set (Module.End K (V ⊗[K] V))}
    (hA : IsYBUniqueSet A) (p q : ProjYB A) :
    (projYBInvertibleMagmoid hA).mul? p q = projYBMul? p q := rfl
@[simp, grind =] lemma projYBInvertibleMagmoid_inv {A : Set (Module.End K (V ⊗[K] V))}
    (hA : IsYBUniqueSet A) (p : ProjYB A) :
    (projYBInvertibleMagmoid hA).inv p = projYBInv hA p := rfl

/-- Derived identity $q * (p * q)^{-1} = p^{-1}$ on `YangBaxter.ProjYB A`. -/
theorem projYBMul?_inv_prod_right {A : Set (Module.End K (V ⊗[K] V))} (hA : IsYBUniqueSet A)
    {p q r : ProjYB A} (h : projYBMul? p q = some r) :
    projYBMul? q (projYBInv hA r) = some (projYBInv hA p) :=
  (projYBInvertibleMagmoid hA).mul?_inv_prod_right h

/-- Derived identity $(p * q)^{-1} * p = q^{-1}$ on `YangBaxter.ProjYB A`. -/
theorem projYBMul?_inv_prod_left {A : Set (Module.End K (V ⊗[K] V))} (hA : IsYBUniqueSet A)
    {p q r : ProjYB A} (h : projYBMul? p q = some r) :
    projYBMul? (projYBInv hA r) p = some (projYBInv hA q) :=
  (projYBInvertibleMagmoid hA).mul?_inv_prod_left h

private lemma one_end_tensor_ne_zero [Nontrivial V] :
    (1 : Module.End K (V ⊗[K] V)) ≠ 0 := by
  let b := Module.Free.chooseBasis K V
  have hne : Nonempty (Module.Free.ChooseBasisIndex K V) := by
    by_contra! hemp; obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    exact hxy (b.repr.injective (Subsingleton.elim _ _))
  obtain ⟨i⟩ := hne; let φ : V →ₗ[K] K := (Finsupp.lapply i).comp b.repr.toLinearMap
  have hφ : φ (b i) = 1 := by simp [φ]
  let ψ : V ⊗[K] V →ₗ[K] K := TensorProduct.lift
    { toFun := fun x ↦ φ x • φ, map_add' := fun x y ↦ by rw [map_add, add_smul],
      map_smul' := fun c x ↦ by rw [map_smul, smul_eq_mul, mul_smul]; rfl }
  have htmul : b i ⊗ₜ[K] b i ≠ 0 := fun h0 ↦
    one_ne_zero ((by simp [ψ, hφ] : ψ (b i ⊗ₜ[K] b i) = 1).symm.trans (by rw [h0, map_zero]))
  exact fun h10 ↦ htmul (by simpa using LinearMap.congr_fun h10 (b i ⊗ₜ[K] b i))

/-- When $V$ is nontrivial and $1 \in A$, the projective Yang-Baxter magmoid on
`YangBaxter.ProjYB A` is unital. -/
theorem isUnital_projYBMagmoid_of_one_mem [Nontrivial V]
    {A : Set (Module.End K (V ⊗[K] V))} (hA : IsYBUniqueSet A)
    (h1 : (1 : Module.End K (V ⊗[K] V)) ∈ A) :
    (projYBInvertibleMagmoid hA).toMagmoid.IsUnital := by
  apply Magmoid.IsUnital.of_exists
  have h10 : (1 : Module.End K (V ⊗[K] V)) ≠ 0 := one_end_tensor_ne_zero
  let e : ProjYB A := ⟨Projectivization.mk K 1 h10, 1, h1, h10, rfl⟩
  refine ⟨e, fun p ↦ ?_⟩; obtain ⟨u, _, hu0, hp⟩ := p.2
  exact ⟨by change projYBMul? p e = some p; rw [projYBMul?_eq_some_iff hA, ← hp]
            exact (isProjSolution_mk_iff hu0 hu0 h10).mpr (isSolution_one_right u),
         by change projYBMul? e p = some p; rw [projYBMul?_eq_some_iff hA, ← hp]
            exact (isProjSolution_mk_iff h10 hu0 hu0).mpr (isSolution_one_left u)⟩

/-- For any `YangBaxter.IsTotalYBSet A`, `YangBaxter.projYBMul?` is defined on all pairs. -/
theorem isSome_projYBMul?_of_isTotalYBSet {A : Set (Module.End K (V ⊗[K] V))}
    (hA : IsTotalYBSet A) (p q : ProjYB A) :
    (projYBMul? p q).isSome := by
  obtain ⟨u, huA, hu0, hp⟩ := p.2; obtain ⟨v, hvA, hv0, hq⟩ := q.2
  have hnt : Nontrivial (Module.End K (V ⊗[K] V)) := ⟨⟨u, 0, hu0⟩⟩
  obtain ⟨w, hwA, hsol⟩ := hA.2 u huA v hvA
  have hw0 : w ≠ 0 := @IsUnit.ne_zero _ _ hnt _ (hA.1.1 w hwA)
  let r : ProjYB A := ⟨Projectivization.mk K w hw0, w, hwA, hw0, rfl⟩
  have hr : projYBMul? p q = some r := by
    rw [projYBMul?_eq_some_iff hA.isYBUniqueSet, ← hp, ← hq, isProjSolution_mk_iff]; exact hsol
  simp [hr]

/-- For every vector space $V$ over $K$, $\{1\} \subseteq \mathrm{End}_K(V \otimes_K V)$ is a
`YangBaxter.IsTotalYBSet`. -/
theorem isTotalYBSet_singleton_one : IsTotalYBSet ({1} : Set (Module.End K (V ⊗[K] V))) := by
  refine ⟨⟨fun a ha ↦ by rw [Set.mem_singleton_iff.mp ha]; exact isUnit_one,
    fun u hu ↦ by have hu1 : u = 1 := Units.ext (Set.mem_singleton_iff.mp hu); simp [hu1],
    fun _ _ _ _ w₁ hw₁ w₂ hw₂ _ _ ↦ by
      rw [Set.mem_singleton_iff.mp hw₁, Set.mem_singleton_iff.mp hw₂]; exact ⟨1, by simp⟩⟩,
    fun u hu v hv ↦ by
      rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv]
      exact ⟨1, Set.mem_singleton 1, isSolution_one_left 1⟩⟩
end ProjectiveYangBaxter

/-! ### Non-Vacuity Witnesses on $\mathbb{C}^2$ and Associativity Conjectures -/

section NonVacuityComplexTwo
/-- The singleton $\{I\}$ on $V = \mathbb{C}^2$ satisfies `YangBaxter.IsTotalYBSet`. -/
theorem isTotalYBSet_singleton_one_complexTwo :
    IsTotalYBSet ({1} : Set (Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)))) :=
  isTotalYBSet_singleton_one

/-- The singleton $\{I\}$ on $V = \mathbb{C}^2$ satisfies `YangBaxter.IsYBUniqueSet`. -/
theorem isYBUniqueSet_singleton_one_complexTwo :
    IsYBUniqueSet ({1} : Set (Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)))) :=
  isTotalYBSet_singleton_one_complexTwo.isYBUniqueSet

/-- The projective carrier `YangBaxter.ProjYB {1}` on $V = \mathbb{C}^2$ is nonempty. -/
theorem nonempty_projYB_singleton_one_complexTwo :
    Nonempty (ProjYB ({1} : Set (Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ))))) :=
  let h10 : (1 : Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ))) ≠ 0 := one_end_tensor_ne_zero
  ⟨⟨Projectivization.mk ℂ 1 h10, 1, Set.mem_singleton 1, h10, rfl⟩⟩

/-- The projective magmoid on `YangBaxter.ProjYB {1}` over $V = \mathbb{C}^2$ is associative. -/
theorem isAssociative_projYB_singleton_one_complexTwo :
    (projYBInvertibleMagmoid isYBUniqueSet_singleton_one_complexTwo).toMagmoid.IsAssociative := by
  intro u v w _ _
  have hsub :
      ∀ x y : ProjYB ({1} : Set (Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)))), x = y := by
    intro x y; obtain ⟨a, ha, ha0, hax⟩ := x.2; obtain ⟨b, hb, hb0, hby⟩ := y.2
    rw [Set.mem_singleton_iff] at ha hb; subst ha hb
    exact Subtype.ext (hax.symm.trans hby)
  have hmul :
      ∀ x y : ProjYB ({1} : Set (Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)))),
        projYBMul? x y = some x := by
    intro x y; obtain ⟨a, ha, ha0, hax⟩ := x.2; obtain ⟨b, hb, hb0, hby⟩ := y.2
    rw [Set.mem_singleton_iff] at ha hb; subst ha hb
    rw [projYBMul?_eq_some_iff isYBUniqueSet_singleton_one_complexTwo, ← hax, ← hby,
      isProjSolution_mk_iff]
    exact isSolution_one_left 1
  change ((projYBMul? u v).bind (projYBMul? · w)).isSome ∧
    ((projYBMul? v w).bind (projYBMul? u ·)).isSome ∧
    (projYBMul? u v).bind (projYBMul? · w) = (projYBMul? v w).bind (projYBMul? u ·)
  simp [hmul, hsub v u]

/-- The projective magmoid on `YangBaxter.ProjYB {1}` over $V = \mathbb{C}^2$ is unital. -/
theorem isUnital_projYB_singleton_one_complexTwo :
    (projYBInvertibleMagmoid isYBUniqueSet_singleton_one_complexTwo).toMagmoid.IsUnital :=
  isUnital_projYBMagmoid_of_one_mem isYBUniqueSet_singleton_one_complexTwo (Set.mem_singleton 1)

/-- Total algebraic groupoid structure on $\mathbb{C}^\times$ as an explicit witness for
`YangBaxter.AlgebraicGroupoid`. -/
def algebraicGroupoidComplexUnits : AlgebraicGroupoid ℂˣ where
  mul? a b := some (a * b)
  inv := (·⁻¹)
  assoc_of_comp a b c _ _ := ⟨rfl, rfl, by simp [mul_assoc]⟩
  comp_of_assoc a b c _ _ := ⟨rfl, rfl, by simp [mul_assoc]⟩
  comp_inv_self _ := rfl
  comp_self_inv _ := rfl
  cancel_right a b _ := by simp [mul_assoc]
  cancel_left a b _ := by simp [← mul_assoc]

/-- `YangBaxter.AlgebraicGroupoid ℂˣ` is nonempty. -/
theorem nonempty_algebraicGroupoid_complexUnits : Nonempty (AlgebraicGroupoid ℂˣ) :=
  ⟨algebraicGroupoidComplexUnits⟩
end NonVacuityComplexTwo

section Conjectures
/-- Quasiassociativity conjecture of Brubaker, Bump, and Friedberg: for every
`YangBaxter.IsYBUniqueSet` $A \subseteq \mathrm{End}_K(V \otimes_K V)$, `YangBaxter.ProjYB A` is
quasiassociative. -/
def BBFQuasiassociativityConjecture (K V : Type*) [Field K] [AddCommGroup V] [Module K V] : Prop :=
  ∀ (A : Set (Module.End K (V ⊗[K] V))) (hA : IsYBUniqueSet A),
    (projYBInvertibleMagmoid hA).toMagmoid.IsQuasiassociative
lemma bbfQuasiassociativityConjecture_def (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    BBFQuasiassociativityConjecture K V = ∀ (A : Set (Module.End K (V ⊗[K] V)))
      (hA : IsYBUniqueSet A), (projYBInvertibleMagmoid hA).toMagmoid.IsQuasiassociative := rfl
/-- Partial Yang-Baxter associativity conjecture: for every `YangBaxter.IsYBUniqueSet`
$A \subseteq \mathrm{End}_K(V \otimes_K V)$, `YangBaxter.ProjYB A` is associative. -/
def PartialYBAssociativityConjecture (K V : Type*) [Field K] [AddCommGroup V] [Module K V] : Prop :=
  ∀ (A : Set (Module.End K (V ⊗[K] V))) (hA : IsYBUniqueSet A),
    (projYBInvertibleMagmoid hA).toMagmoid.IsAssociative
lemma partialYBAssociativityConjecture_def (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    PartialYBAssociativityConjecture K V = ∀ (A : Set (Module.End K (V ⊗[K] V)))
      (hA : IsYBUniqueSet A), (projYBInvertibleMagmoid hA).toMagmoid.IsAssociative := rfl
/-- Total Yang-Baxter associativity conjecture: for every `YangBaxter.IsTotalYBSet`
$A \subseteq \mathrm{End}_K(V \otimes_K V)$, `YangBaxter.ProjYB A` is associative. -/
def TotalYBAssociativityConjecture (K V : Type*) [Field K] [AddCommGroup V] [Module K V] : Prop :=
  ∀ (A : Set (Module.End K (V ⊗[K] V))) (hA : IsTotalYBSet A),
    (projYBInvertibleMagmoid hA.isYBUniqueSet).toMagmoid.IsAssociative
lemma totalYBAssociativityConjecture_def (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    TotalYBAssociativityConjecture K V = ∀ (A : Set (Module.End K (V ⊗[K] V)))
      (hA : IsTotalYBSet A), (projYBInvertibleMagmoid hA.isYBUniqueSet).toMagmoid.IsAssociative :=
  rfl
/-- `PartialYBAssociativityConjecture` implies `BBFQuasiassociativityConjecture`. -/
theorem PartialYBAssociativityConjecture.bbfQuasiassociativityConjecture {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] (h : PartialYBAssociativityConjecture K V) :
    BBFQuasiassociativityConjecture K V := fun A hA ↦ (h A hA).isQuasiassociative
/-- `BBFQuasiassociativityConjecture` implies `TotalYBAssociativityConjecture`. -/
theorem BBFQuasiassociativityConjecture.totalYBAssociativityConjecture {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] (h : BBFQuasiassociativityConjecture K V) :
    TotalYBAssociativityConjecture K V := by
  intro A hA u v w huv hvw; have heq := (h A hA.isYBUniqueSet u v w huv hvw).2
  change (projYBMul? u v).isSome at huv
  change (projYBMul? v w).isSome at hvw
  obtain ⟨uv, huv_eq⟩ := Option.isSome_iff_exists.mp huv
  obtain ⟨vw, hvw_eq⟩ := Option.isSome_iff_exists.mp hvw
  exact ⟨by change ((projYBMul? u v).bind (projYBMul? · w)).isSome
            simpa [huv_eq] using isSome_projYBMul?_of_isTotalYBSet hA uv w,
         by change ((projYBMul? v w).bind (projYBMul? u ·)).isSome
            simpa [hvw_eq] using isSome_projYBMul?_of_isTotalYBSet hA u vw, heq⟩
/-- `PartialYBAssociativityConjecture` implies `TotalYBAssociativityConjecture`. -/
theorem PartialYBAssociativityConjecture.totalYBAssociativityConjecture {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] (h : PartialYBAssociativityConjecture K V) :
    TotalYBAssociativityConjecture K V :=
  h.bbfQuasiassociativityConjecture.totalYBAssociativityConjecture
end Conjectures
end Papers.arxiv_2210_14883.YangBaxter
