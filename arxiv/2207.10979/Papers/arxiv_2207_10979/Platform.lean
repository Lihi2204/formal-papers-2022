/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simran Tinani, "Cryptanalysis of a System
   based on Twisted Dihedral Group Algebras", arXiv:2207.10979 (v1),
   https://arxiv.org/abs/2207.10979. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import Mathlib.Tactic

/-!
# Twisted Dihedral Group Algebras and Reversible Subspaces

Formalizes Section 2 (Definitions 1–5 and Lemmas 1–2) of Simran Tinani, "Cryptanalysis of a System
based on Twisted Dihedral Group Algebras" (`arXiv:2207.10979v1`), built directly on `DihedralGroup`
from `Mathlib` and `TauCeti.twistedMonoidAlgebra` and `TauCeti.IsFactorSet` from `TauCeti`.

## Main declarations

* `Papers.arxiv_2207_10979.twistedDihedralAlgebra`: the twisted dihedral group algebra
  `F^α D_{2n}` realized as `TauCeti.twistedMonoidAlgebra F (DihedralGroup n) α`.
* `Papers.arxiv_2207_10979.isFactorSet_iff_cocycle`: equivalence between normalized 2-cocycle
  axioms `α 1 1 = 1` and `α g (h * k) * α h k = α (g * h) k * α g h` and `TauCeti.IsFactorSet α`.
* `Papers.arxiv_2207_10979.adjunct`: the adjunct operation `a ↦ ∑ g, a_g α(g, g⁻¹) g⁻¹`.
* `Papers.arxiv_2207_10979.rotationSubalgebra`, `Papers.arxiv_2207_10979.reflectionSubmodule`,
  `Papers.arxiv_2207_10979.directSumEquiv`, `Papers.arxiv_2207_10979.reflectionModuleEquiv`:
  free `F^α C_n`-module structure with basis `{1, y}`, direct sum decomposition
  `F^α D_{2n} = F^α C_n ⊕ F^α C_n y`, `F^α C_n`-module isomorphism `F^α C_n y ≃ F^α C_n`, and
  multiplicative/adjunct parity laws (Lemma 1).
* `Papers.arxiv_2207_10979.reversibleSubmodule`, `Papers.arxiv_2207_10979.psi`:
  the reversible subspace `Γ_α` of `F^α C_n y` and the `F`-linear isomorphism
  `ψ : F^α C_n y ≃ F^α C_n` (Definition 5).
* `Papers.arxiv_2207_10979.mul_comm_rotation_of_cocycleCond`,
  `Papers.arxiv_2207_10979.mul_adjunct_comm_reversible_of_cocycleCond`:
  sufficient 2-cocycle conditions for commutativity of `F^α C_n` and
  `a * adjunct α b = b * adjunct α a` on `Γ_α` (Lemma 2).

## Source correspondence

* `main.tex` (`\section{Structure of the Platform}`, lines 182–261).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide errata.
-/

public section

namespace Papers.arxiv_2207_10979

open TauCeti

/-- `Ring` structure on `twistedMonoidAlgebra F G α` inherited from its ambient endomorphism
subalgebra. -/
noncomputable scoped instance instRingTwistedMonoidAlgebra {F G : Type*} [CommRing F] [Monoid G]
    (α : G → G → Fˣ) [IsFactorSet α] :
    Ring (twistedMonoidAlgebra F G α) :=
  Subalgebra.toRing (S := (twistedMonoidAlgebra F G α : Subalgebra F (Module.End F (G →₀ F))))

/-- A map `α : G → G → kˣ` satisfies `α 1 1 = 1` and the associative 2-cocycle identity
`α g (h * l) * α h l = α (g * h) l * α g h` if and only if `TauCeti.IsFactorSet α` holds. -/
theorem isFactorSet_iff_cocycle {k G : Type*} [CommSemiring k] [Group G] (α : G → G → kˣ) :
    Nonempty (IsFactorSet α) ↔
      α 1 1 = 1 ∧ ∀ g h l : G, α g (h * l) * α h l = α (g * h) l * α g h := by
  constructor
  · rintro ⟨hα⟩
    refine ⟨hα.one_left 1, fun g h l ↦ ?_⟩
    rw [mul_comm (α g (h * l)), ← hα.cocycle g h l, mul_comm (α (g * h) l)]
  · rintro ⟨h1, hcoc⟩
    refine ⟨⟨fun g h l ↦ ?_, fun g ↦ ?_⟩⟩
    · rw [mul_comm (α h l), hcoc g h l, mul_comm (α (g * h) l)]
    · have h := hcoc 1 1 g
      simp only [one_mul, h1, mul_one] at h
      have h' : α 1 g * α 1 g = 1 * α 1 g := by simpa using h.symm
      exact mul_right_cancel h'

/-- The twisted dihedral group algebra `F^α D_{2n}` for a commutative ring `F`, index `n : ℕ`,
and normalized 2-cocycle `α : DihedralGroup n → DihedralGroup n → Fˣ`. -/
noncomputable abbrev twistedDihedralAlgebra (F : Type*) [CommRing F] (n : ℕ)
    (α : DihedralGroup n → DihedralGroup n → Fˣ) [IsFactorSet α] :=
  twistedMonoidAlgebra F (DihedralGroup n) α

section Platform

variable {F : Type*} [CommRing F] {n : ℕ}
  (α : DihedralGroup n → DihedralGroup n → Fˣ) [IsFactorSet α]

/-- The group algebra `F[D_{2n}]` is canonically isomorphic as an `F`-algebra to the untwisted
dihedral group algebra `twistedDihedralAlgebra F n 1` (Definitions 1 & 3). -/
noncomputable def untwistedEquivMonoidAlgebra :
    twistedMonoidAlgebra F (DihedralGroup n) (1 : DihedralGroup n → DihedralGroup n → Fˣ) ≃ₐ[F]
      MonoidAlgebra F (DihedralGroup n) :=
  TwistedMonoidAlgebra.monoidAlgebraEquiv F (DihedralGroup n)

/-- Basis element of `twistedDihedralAlgebra F n α` corresponding to `g : DihedralGroup n`. -/
noncomputable abbrev basisElem (g : DihedralGroup n) :
    twistedMonoidAlgebra F (DihedralGroup n) α :=
  TwistedMonoidAlgebra.of g

theorem basisElem_one : basisElem α (1 : DihedralGroup n) = 1 :=
  TwistedMonoidAlgebra.of_one

theorem basisElem_mul (g h : DihedralGroup n) :
    basisElem α g * basisElem α h = (α g h : F) • basisElem α (g * h) :=
  TwistedMonoidAlgebra.of_mul_of g h

/-- Coordinate extraction `coord α a g` of `a : twistedMonoidAlgebra F (DihedralGroup n) α` along
`g : DihedralGroup n`. -/
noncomputable def coord (a : twistedMonoidAlgebra F (DihedralGroup n) α) (g : DihedralGroup n) :
    F :=
  ((TwistedMonoidAlgebra.basis F (DihedralGroup n) α).repr a) g

@[scoped ext]
theorem algebra_ext {a b : twistedMonoidAlgebra F (DihedralGroup n) α}
    (h : ∀ g : DihedralGroup n, coord α a g = coord α b g) : a = b :=
  (TwistedMonoidAlgebra.basis F (DihedralGroup n) α).repr.injective (Finsupp.ext h)

@[simp]
theorem coord_add (a b : twistedMonoidAlgebra F (DihedralGroup n) α) (g : DihedralGroup n) :
    coord α (a + b) g = coord α a g + coord α b g := by
  dsimp [coord]
  rw [LinearEquiv.map_add, Finsupp.add_apply]

@[simp]
theorem coord_zero (g : DihedralGroup n) :
    coord α (0 : twistedMonoidAlgebra F (DihedralGroup n) α) g = 0 := by
  dsimp [coord]
  rw [LinearEquiv.map_zero, Finsupp.zero_apply]

@[simp]
theorem coord_smul (c : F) (a : twistedMonoidAlgebra F (DihedralGroup n) α)
    (g : DihedralGroup n) :
    coord α (c • a) g = c * coord α a g := by
  dsimp [coord]
  rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]

@[simp]
theorem coord_neg (a : twistedMonoidAlgebra F (DihedralGroup n) α) (g : DihedralGroup n) :
    coord α (-a) g = -coord α a g := by
  have h : -a = (-1 : F) • a := (neg_one_smul F a).symm
  rw [h, coord_smul]
  ring

@[simp]
theorem coord_sub (a b : twistedMonoidAlgebra F (DihedralGroup n) α) (g : DihedralGroup n) :
    coord α (a - b) g = coord α a g - coord α b g := by
  rw [sub_eq_add_neg a b, coord_add, coord_neg, ← sub_eq_add_neg]

@[simp]
theorem coord_sum {ι : Type*} (s : Finset ι)
    (f : ι → twistedMonoidAlgebra F (DihedralGroup n) α) (g : DihedralGroup n) :
    coord α (∑ i ∈ s, f i) g = ∑ i ∈ s, coord α (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

@[simp]
theorem coord_basisElem (g h : DihedralGroup n) [DecidableEq (DihedralGroup n)] :
    coord α (basisElem α g) h = if g = h then 1 else 0 := by
  rw [coord, basisElem, ← TwistedMonoidAlgebra.basis_apply F (DihedralGroup n) α g,
    Module.Basis.repr_self, Finsupp.single_apply]

/-- Expansion of any element `a : twistedMonoidAlgebra F (DihedralGroup n) α` into rotation and
reflection sums. -/
theorem eq_sum_r_add_sum_sr [NeZero n] (a : twistedMonoidAlgebra F (DihedralGroup n) α) :
    a = (∑ i : ZMod n, coord α a (DihedralGroup.r i) • basisElem α (DihedralGroup.r i)) +
      (∑ i : ZMod n, coord α a (DihedralGroup.sr i) • basisElem α (DihedralGroup.sr i)) := by
  classical
  ext g
  simp only [coord_add, coord_sum, coord_smul, coord_basisElem, mul_ite, mul_one, mul_zero]
  rcases g with i | i
  · have hsr : ∀ j : ZMod n, DihedralGroup.sr j ≠ DihedralGroup.r i := by
      intro j h
      cases h
    simp only [DihedralGroup.r.injEq, hsr, ↓reduceIte, Finset.sum_const_zero, add_zero,
      Finset.sum_ite_eq', Finset.mem_univ]
  · have hr : ∀ j : ZMod n, DihedralGroup.r j ≠ DihedralGroup.sr i := by
      intro j h
      cases h
    simp only [hr, ↓reduceIte, Finset.sum_const_zero, zero_add, DihedralGroup.sr.injEq,
      Finset.sum_ite_eq', Finset.mem_univ]

/-- The adjunct operation `â = ∑ g, a_g α(g, g⁻¹) g⁻¹` on
`twistedMonoidAlgebra F (DihedralGroup n) α` (Definition 4). -/
noncomputable def adjunct :
    twistedMonoidAlgebra F (DihedralGroup n) α →ₗ[F]
      twistedMonoidAlgebra F (DihedralGroup n) α :=
  (TwistedMonoidAlgebra.basis F (DihedralGroup n) α).constr F
    fun g ↦ (α g g⁻¹ : F) • basisElem α g⁻¹

@[simp]
theorem adjunct_basisElem (g : DihedralGroup n) :
    adjunct α (basisElem α g) = (α g g⁻¹ : F) • basisElem α g⁻¹ :=
  TwistedMonoidAlgebra.constr_of (α := α) _ g

@[simp]
theorem coord_adjunct [NeZero n] (a : twistedMonoidAlgebra F (DihedralGroup n) α)
    (g : DihedralGroup n) :
    coord α (adjunct α a) g = coord α a g⁻¹ * (α g⁻¹ g : F) := by
  classical
  conv_lhs => rw [eq_sum_r_add_sum_sr α a]
  simp only [map_add, map_sum, map_smul, adjunct_basisElem, coord_add, coord_sum, coord_smul,
    smul_smul, coord_basisElem, mul_ite, mul_one, mul_zero]
  rcases g with i | i
  · have h_sr : ∀ j : ZMod n, (DihedralGroup.sr j)⁻¹ ≠ DihedralGroup.r i := by
      intro j h
      rw [DihedralGroup.inv_sr] at h
      cases h
    have h_r : ∀ j : ZMod n,
        ((DihedralGroup.r j)⁻¹ = DihedralGroup.r i) ↔ j = -i := by
      intro j
      rw [DihedralGroup.inv_r, DihedralGroup.r.injEq, neg_eq_iff_eq_neg]
    simp only [h_sr, ↓reduceIte, Finset.sum_const_zero, add_zero, h_r]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, DihedralGroup.inv_r, neg_neg]
  · have h_r : ∀ j : ZMod n, (DihedralGroup.r j)⁻¹ ≠ DihedralGroup.sr i := by
      intro j h
      rw [DihedralGroup.inv_r] at h
      cases h
    have h_sr : ∀ j : ZMod n,
        ((DihedralGroup.sr j)⁻¹ = DihedralGroup.sr i) ↔ j = i := by
      intro j
      rw [DihedralGroup.inv_sr, DihedralGroup.sr.injEq]
    simp only [h_r, ↓reduceIte, Finset.sum_const_zero, zero_add, h_sr]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, DihedralGroup.inv_sr]

/-- Rotation subspace `F^α C_n` spanned by `{x^i | i : ZMod n}` inside `F^α D_{2n}`. -/
noncomputable def rotationSubmodule :
    Submodule F (twistedMonoidAlgebra F (DihedralGroup n) α) :=
  Submodule.span F (Set.range fun i : ZMod n ↦ basisElem α (DihedralGroup.r i))

/-- Reflection subspace `F^α C_n y` spanned by `{x^i y | i : ZMod n}` inside `F^α D_{2n}`. -/
noncomputable def reflectionSubmodule :
    Submodule F (twistedMonoidAlgebra F (DihedralGroup n) α) :=
  Submodule.span F (Set.range fun i : ZMod n ↦ basisElem α (DihedralGroup.sr i))

@[simp]
theorem basisElem_r_mem_rotationSubmodule (i : ZMod n) :
    basisElem α (DihedralGroup.r i) ∈ rotationSubmodule α :=
  Submodule.subset_span ⟨i, rfl⟩

@[simp]
theorem basisElem_sr_mem_reflectionSubmodule (i : ZMod n) :
    basisElem α (DihedralGroup.sr i) ∈ reflectionSubmodule α :=
  Submodule.subset_span ⟨i, rfl⟩

theorem coord_sr_eq_zero_of_mem_rotation
    {a : twistedMonoidAlgebra F (DihedralGroup n) α}
    (ha : a ∈ rotationSubmodule α) (i : ZMod n) :
    coord α a (DihedralGroup.sr i) = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨j, rfl⟩
    classical
    simp [coord_basisElem]
  · simp
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro c x _ hx
    simp [hx]

theorem coord_r_eq_zero_of_mem_reflection
    {a : twistedMonoidAlgebra F (DihedralGroup n) α}
    (ha : a ∈ reflectionSubmodule α) (i : ZMod n) :
    coord α a (DihedralGroup.r i) = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨j, rfl⟩
    classical
    simp [coord_basisElem]
  · simp
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro c x _ hx
    simp [hx]

@[simp]
theorem mem_rotationSubmodule_iff [NeZero n]
    {a : twistedMonoidAlgebra F (DihedralGroup n) α} :
    a ∈ rotationSubmodule α ↔ ∀ i : ZMod n, coord α a (DihedralGroup.sr i) = 0 := by
  refine ⟨coord_sr_eq_zero_of_mem_rotation α, fun h ↦ ?_⟩
  have ha : a = ∑ i : ZMod n, coord α a (DihedralGroup.r i) • basisElem α (DihedralGroup.r i) := by
    conv_lhs => rw [eq_sum_r_add_sum_sr α a]
    simp [h]
  rw [ha]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (basisElem_r_mem_rotationSubmodule α i)

@[simp]
theorem mem_reflectionSubmodule_iff [NeZero n]
    {a : twistedMonoidAlgebra F (DihedralGroup n) α} :
    a ∈ reflectionSubmodule α ↔ ∀ i : ZMod n, coord α a (DihedralGroup.r i) = 0 := by
  refine ⟨coord_r_eq_zero_of_mem_reflection α, fun h ↦ ?_⟩
  have ha : a =
      ∑ i : ZMod n, coord α a (DihedralGroup.sr i) • basisElem α (DihedralGroup.sr i) := by
    conv_lhs => rw [eq_sum_r_add_sum_sr α a]
    simp [h]
  rw [ha]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (basisElem_sr_mem_reflectionSubmodule α i)

/-- `rotationSubmodule α` is closed under multiplication and contains `1`, forming the subalgebra
`F^α C_n ⊆ F^α D_{2n}` (Lemma 1(1), (3)). -/
noncomputable def rotationSubalgebra :
    Subalgebra F (twistedMonoidAlgebra F (DihedralGroup n) α) :=
  Submodule.toSubalgebra (rotationSubmodule α)
    (by
      rw [← basisElem_one α, ← DihedralGroup.r_zero]
      exact basisElem_r_mem_rotationSubmodule α 0)
    (by
      intro a b ha hb
      refine Submodule.span_induction
        (p := fun a _ ↦ a * b ∈ rotationSubmodule α) ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨i, rfl⟩
        refine Submodule.span_induction
          (p := fun b _ ↦ basisElem α (DihedralGroup.r i) * b ∈ rotationSubmodule α)
          ?_ ?_ ?_ ?_ hb
        · rintro _ ⟨j, rfl⟩
          rw [basisElem_mul, DihedralGroup.r_mul_r]
          exact Submodule.smul_mem _ _ (basisElem_r_mem_rotationSubmodule α _)
        · simp
        · intro x y _ _ hx hy
          rw [mul_add]
          exact Submodule.add_mem _ hx hy
        · intro c x _ hx
          rw [mul_smul_comm]
          exact Submodule.smul_mem _ _ hx
      · simp
      · intro x y _ _ hx hy
        rw [add_mul]
        exact Submodule.add_mem _ hx hy
      · intro c x _ hx
        rw [smul_mul_assoc]
        exact Submodule.smul_mem _ _ hx)

@[simp]
theorem toSubmodule_rotationSubalgebra :
    Subalgebra.toSubmodule (rotationSubalgebra α) = rotationSubmodule α :=
  Submodule.toSubalgebra_toSubmodule _ _ _

@[simp]
theorem mem_rotationSubalgebra_iff {a : twistedMonoidAlgebra F (DihedralGroup n) α} :
    a ∈ rotationSubalgebra α ↔ a ∈ rotationSubmodule α :=
  Iff.rfl

/-- Direct sum decomposition `F^α C_n × F^α C_n y ≃ₗ[F] F^α D_{2n}` (Lemma 1(1)). -/
noncomputable def directSumEquiv :
    (rotationSubmodule α × reflectionSubmodule α) ≃ₗ[F]
      twistedMonoidAlgebra F (DihedralGroup n) α :=
  LinearEquiv.ofBijective
    { toFun := fun p ↦ p.1.1 + p.2.1
      map_add' := fun p q ↦ by simp [add_add_add_comm]
      map_smul' := fun r p ↦ by simp }
    ⟨by
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hab
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq, Subtype.mk.injEq] at hab ⊢
      have ha_eq : a = a' := by
        ext g
        rcases g with i | i
        · have hb_i : coord α b (DihedralGroup.r i) = 0 :=
            coord_r_eq_zero_of_mem_reflection α hb i
          have hb'_i : coord α b' (DihedralGroup.r i) = 0 :=
            coord_r_eq_zero_of_mem_reflection α hb' i
          have hsum := congrArg (fun x ↦ coord α x (DihedralGroup.r i)) hab
          simpa [hb_i, hb'_i] using hsum
        · rw [coord_sr_eq_zero_of_mem_rotation α ha i,
            coord_sr_eq_zero_of_mem_rotation α ha' i]
      have hb_eq : b = b' := by
        rw [ha_eq] at hab
        exact add_left_cancel hab
      exact ⟨ha_eq, hb_eq⟩,
    by
      intro x
      classical
      let B := TwistedMonoidAlgebra.basis F (DihedralGroup n) α
      have hx : x = ∑ g ∈ (B.repr x).support, (B.repr x g) • basisElem α g := by
        have h := (B.linearCombination_repr x).symm
        simpa [Finsupp.linearCombination_apply, Finsupp.sum, basisElem, B] using h
      let sR := (B.repr x).support.filter fun g : DihedralGroup n ↦ ∃ i, g = DihedralGroup.r i
      let sSR := (B.repr x).support.filter fun g : DihedralGroup n ↦ ∃ i, g = DihedralGroup.sr i
      have hdisj : Disjoint sR sSR := by
        rw [Finset.disjoint_filter]
        rintro g _ ⟨i, rfl⟩ ⟨j, h⟩
        cases h
      have hunion : sR ∪ sSR = (B.repr x).support := by
        ext g
        simp only [Finset.mem_union, Finset.mem_filter, sR, sSR]
        rcases g with i | i
        · simp
        · simp
      have ha_mem : (∑ g ∈ sR, (B.repr x g) • basisElem α g) ∈ rotationSubmodule α := by
        refine Submodule.sum_mem _ fun g hg ↦ ?_
        rcases (Finset.mem_filter.mp hg).2 with ⟨i, rfl⟩
        exact Submodule.smul_mem _ _ (basisElem_r_mem_rotationSubmodule α i)
      have hb_mem : (∑ g ∈ sSR, (B.repr x g) • basisElem α g) ∈ reflectionSubmodule α := by
        refine Submodule.sum_mem _ fun g hg ↦ ?_
        rcases (Finset.mem_filter.mp hg).2 with ⟨i, rfl⟩
        exact Submodule.smul_mem _ _ (basisElem_sr_mem_reflectionSubmodule α i)
      refine ⟨(⟨_, ha_mem⟩, ⟨_, hb_mem⟩), ?_⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Finset.sum_union hdisj, hunion]
      exact hx.symm⟩

private lemma mul_mem_submodule_of_span
    {S₁ S₂ : Set (twistedMonoidAlgebra F (DihedralGroup n) α)}
    {M : Submodule F (twistedMonoidAlgebra F (DihedralGroup n) α)}
    (hgen : ∀ g₁ ∈ S₁, ∀ g₂ ∈ S₂, g₁ * g₂ ∈ M)
    {a b : twistedMonoidAlgebra F (DihedralGroup n) α}
    (ha : a ∈ Submodule.span F S₁) (hb : b ∈ Submodule.span F S₂) :
    a * b ∈ M := by
  refine Submodule.span_induction (p := fun a _ ↦ a * b ∈ M) ?_ ?_ ?_ ?_ ha
  · intro g₁ hg₁
    refine Submodule.span_induction (p := fun b _ ↦ g₁ * b ∈ M) ?_ ?_ ?_ ?_ hb
    · intro g₂ hg₂
      exact hgen g₁ hg₁ g₂ hg₂
    · simp
    · intro x y _ _ hx hy
      rw [mul_add]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ _ hx
  · simp
  · intro x y _ _ hx hy
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ hx

/-- Product of two elements in `F^α C_n y` lies in `F^α C_n` (Lemma 1(3)). -/
theorem mul_mem_rotation_of_mem_reflection
    {a b : twistedMonoidAlgebra F (DihedralGroup n) α}
    (ha : a ∈ reflectionSubmodule α) (hb : b ∈ reflectionSubmodule α) :
    a * b ∈ rotationSubmodule α := by
  refine mul_mem_submodule_of_span α ?_ ha hb
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [basisElem_mul, DihedralGroup.sr_mul_sr]
  exact Submodule.smul_mem _ _ (basisElem_r_mem_rotationSubmodule α _)

/-- Product of an element in `F^α C_n y` with an element in `F^α C_n` lies in `F^α C_n y`
(Lemma 1(3)). -/
theorem mul_mem_reflection_of_mem_reflection_of_mem_rotation
    {a b : twistedMonoidAlgebra F (DihedralGroup n) α}
    (ha : a ∈ reflectionSubmodule α) (hb : b ∈ rotationSubmodule α) :
    a * b ∈ reflectionSubmodule α := by
  refine mul_mem_submodule_of_span α ?_ ha hb
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [basisElem_mul, DihedralGroup.sr_mul_r]
  exact Submodule.smul_mem _ _ (basisElem_sr_mem_reflectionSubmodule α _)

/-- Product of an element in `F^α C_n` with an element in `F^α C_n y` lies in `F^α C_n y`
(Lemma 1(3)). -/
theorem mul_mem_reflection_of_mem_rotation_of_mem_reflection
    {a b : twistedMonoidAlgebra F (DihedralGroup n) α}
    (ha : a ∈ rotationSubmodule α) (hb : b ∈ reflectionSubmodule α) :
    a * b ∈ reflectionSubmodule α := by
  refine mul_mem_submodule_of_span α ?_ ha hb
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [basisElem_mul, DihedralGroup.r_mul_sr]
  exact Submodule.smul_mem _ _ (basisElem_sr_mem_reflectionSubmodule α _)

/-- `adjunct` maps `F^α C_n` into `F^α C_n` (Lemma 1(4)). -/
theorem adjunct_mem_rotation {a : twistedMonoidAlgebra F (DihedralGroup n) α}
    (ha : a ∈ rotationSubmodule α) :
    adjunct α a ∈ rotationSubmodule α := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i, rfl⟩
    rw [adjunct_basisElem, DihedralGroup.inv_r]
    exact Submodule.smul_mem _ _ (basisElem_r_mem_rotationSubmodule α _)
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

/-- `adjunct` maps `F^α C_n y` into `F^α C_n y` (Lemma 1(4)). -/
theorem adjunct_mem_reflection {a : twistedMonoidAlgebra F (DihedralGroup n) α}
    (ha : a ∈ reflectionSubmodule α) :
    adjunct α a ∈ reflectionSubmodule α := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i, rfl⟩
    rw [adjunct_basisElem, DihedralGroup.inv_sr]
    exact Submodule.smul_mem _ _ (basisElem_sr_mem_reflectionSubmodule α _)
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

/-- Scalar action of `rotationSubalgebra α` on `reflectionSubmodule α` by left multiplication. -/
noncomputable instance instModuleRotationReflection :
    Module (rotationSubalgebra α) (reflectionSubmodule α) where
  smul r m := ⟨r.1 * m.1, mul_mem_reflection_of_mem_rotation_of_mem_reflection α
    ((mem_rotationSubalgebra_iff α).mp r.2) m.2⟩
  one_smul m := Subtype.ext (one_mul m.1)
  mul_smul r s m := Subtype.ext (mul_assoc r.1 s.1 m.1)
  smul_zero r := Subtype.ext (mul_zero r.1)
  smul_add r m₁ m₂ := Subtype.ext (mul_add r.1 m₁.1 m₂.1)
  add_smul r s m := Subtype.ext (add_mul r.1 s.1 m.1)
  zero_smul m := Subtype.ext (zero_mul m.1)

/-- Isomorphism of `F^α C_n`-modules `F^α C_n ≃ₗ[F^α C_n] F^α C_n y` via right multiplication by
`y = basisElem α (sr 0)` (Lemma 1(1), (2)). -/
noncomputable def reflectionModuleEquiv [NeZero n] :
    rotationSubalgebra α ≃ₗ[rotationSubalgebra α] reflectionSubmodule α :=
  LinearEquiv.ofBijective
    { toFun := fun r ↦ ⟨r.1 * basisElem α (DihedralGroup.sr 0),
        mul_mem_reflection_of_mem_rotation_of_mem_reflection α
          ((mem_rotationSubalgebra_iff α).mp r.2) (basisElem_sr_mem_reflectionSubmodule α 0)⟩
      map_add' := fun r s ↦ Subtype.ext (add_mul r.1 s.1 _)
      map_smul' := fun c r ↦ Subtype.ext (mul_assoc c.1 r.1 _) }
    ⟨by
      have hmul : ∀ u : twistedMonoidAlgebra F (DihedralGroup n) α, u ∈ rotationSubmodule α →
          ∀ i : ZMod n,
          coord α (u * basisElem α (DihedralGroup.sr 0)) (DihedralGroup.sr i) =
            coord α u (DihedralGroup.r (-i)) *
              (α (DihedralGroup.r (-i)) (DihedralGroup.sr 0) : F) := by
        intro u hu i
        have hu' : u = ∑ j : ZMod n,
            coord α u (DihedralGroup.r j) • basisElem α (DihedralGroup.r j) := by
          conv_lhs => rw [eq_sum_r_add_sum_sr α u]
          simp [(mem_rotationSubmodule_iff α).mp hu]
        calc
          coord α (u * basisElem α (DihedralGroup.sr 0)) (DihedralGroup.sr i) =
              coord α
                ((∑ j : ZMod n,
                  coord α u (DihedralGroup.r j) • basisElem α (DihedralGroup.r j)) *
                  basisElem α (DihedralGroup.sr 0))
                (DihedralGroup.sr i) := by
            rw [← hu']
          _ = ∑ j : ZMod n,
                coord α u (DihedralGroup.r j) *
                  ((α (DihedralGroup.r j) (DihedralGroup.sr 0) : F) *
                    coord α (basisElem α (DihedralGroup.sr (0 - j))) (DihedralGroup.sr i)) := by
            rw [Finset.sum_mul, coord_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_mul_assoc, basisElem_mul, DihedralGroup.r_mul_sr, smul_smul, coord_smul,
              mul_assoc]
          _ = coord α u (DihedralGroup.r (-i)) *
                (α (DihedralGroup.r (-i)) (DihedralGroup.sr 0) : F) := by
            classical
            have hsub : ∀ j : ZMod n,
                (DihedralGroup.sr (0 - j) = DihedralGroup.sr i) ↔ j = -i := by
              intro j
              rw [DihedralGroup.sr.injEq, zero_sub, neg_eq_iff_eq_neg]
            simp only [coord_basisElem, mul_ite, mul_one, mul_zero, hsub, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
      rintro ⟨r, hr⟩ ⟨s, hs⟩ hrs
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Subtype.mk.injEq] at hrs
      have hr' : r ∈ rotationSubmodule α := (mem_rotationSubalgebra_iff α).mp hr
      have hs' : s ∈ rotationSubmodule α := (mem_rotationSubalgebra_iff α).mp hs
      ext g
      rcases g with i | i
      · have hcoord := congrArg (fun x ↦ coord α x (DihedralGroup.sr (-i))) hrs
        rw [hmul r hr' (-i), hmul s hs' (-i), neg_neg] at hcoord
        exact (Units.isUnit (α (DihedralGroup.r i) (DihedralGroup.sr 0))).mul_right_cancel hcoord
      · rw [coord_sr_eq_zero_of_mem_rotation α hr' i,
          coord_sr_eq_zero_of_mem_rotation α hs' i],
    by
      rintro ⟨m, hm⟩
      have hm_eq : m = ∑ i : ZMod n,
          coord α m (DihedralGroup.sr (-i)) • basisElem α (DihedralGroup.sr (-i)) := by
        have hm1 : m = ∑ i : ZMod n,
            coord α m (DihedralGroup.sr i) • basisElem α (DihedralGroup.sr i) := by
          conv_lhs => rw [eq_sum_r_add_sum_sr α m]
          simp [coord_r_eq_zero_of_mem_reflection α hm]
        conv_lhs => rw [hm1]
        exact (Equiv.sum_comp (Equiv.neg (ZMod n)) fun i ↦
          coord α m (DihedralGroup.sr i) • basisElem α (DihedralGroup.sr i)).symm
      let r : twistedMonoidAlgebra F (DihedralGroup n) α :=
        ∑ i : ZMod n,
          (coord α m (DihedralGroup.sr (-i)) *
            (((α (DihedralGroup.r i) (DihedralGroup.sr 0))⁻¹ : Fˣ) : F)) •
            basisElem α (DihedralGroup.r i)
      have hr : r ∈ rotationSubalgebra α :=
        (mem_rotationSubalgebra_iff α).mpr <|
          Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (basisElem_r_mem_rotationSubmodule α i)
      refine ⟨⟨r, hr⟩, Subtype.ext ?_⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      dsimp only [r]
      conv_rhs => rw [hm_eq]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_mul_assoc, basisElem_mul, DihedralGroup.r_mul_sr, zero_sub, smul_smul,
        mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]⟩

private theorem reflectionModuleEquiv_apply [NeZero n] (r : rotationSubalgebra α) :
    (reflectionModuleEquiv α r).1 = r.1 * basisElem α (DihedralGroup.sr 0) :=
  rfl

private theorem directSumEquiv_apply (p : rotationSubmodule α × reflectionSubmodule α) :
    directSumEquiv α p = p.1.1 + p.2.1 :=
  rfl

/-- Free `F^α C_n`-basis `{1, y}` of `twistedMonoidAlgebra F (DihedralGroup n) α`: every `x`
is a unique linear combination `r₁ * 1 + r₂ * y` with `r₁, r₂ ∈ rotationSubalgebra α`
(Lemma 1(1)). -/
theorem exists_unique_decomp_one_y [NeZero n]
    (x : twistedMonoidAlgebra F (DihedralGroup n) α) :
    ∃! p : rotationSubalgebra α × rotationSubalgebra α,
      x = p.1.1 * 1 + p.2.1 * basisElem α (DihedralGroup.sr 0) := by
  obtain ⟨⟨a, b⟩, hab⟩ := (directSumEquiv α).surjective x
  obtain ⟨r₂, hr₂⟩ := (reflectionModuleEquiv α).surjective b
  have hab' : x = a.1 + b.1 := by
    rw [← hab, directSumEquiv_apply]
  have hr₂' : r₂.1 * basisElem α (DihedralGroup.sr 0) = b.1 := by
    rw [← reflectionModuleEquiv_apply α r₂, hr₂]
  refine ⟨⟨⟨a.1, (mem_rotationSubalgebra_iff α).mpr a.2⟩, r₂⟩, ?_, ?_⟩
  · simp [mul_one, hr₂', hab']
  · rintro ⟨q₁, q₂⟩ hq
    have hq' : a.1 + b.1 = q₁.1 + q₂.1 * basisElem α (DihedralGroup.sr 0) := by
      simpa [hab', mul_one] using hq
    have hinj : (directSumEquiv α) (a, b) = (directSumEquiv α)
        (⟨q₁.1, (mem_rotationSubalgebra_iff α).mp q₁.2⟩,
          ⟨q₂.1 * basisElem α (DihedralGroup.sr 0),
            mul_mem_reflection_of_mem_rotation_of_mem_reflection α
              ((mem_rotationSubalgebra_iff α).mp q₂.2)
              (basisElem_sr_mem_reflectionSubmodule α 0)⟩) := by
      simp only [directSumEquiv_apply]
      exact hq'
    have hp := (directSumEquiv α).injective hinj
    have h1 : q₁ = ⟨a.1, (mem_rotationSubalgebra_iff α).mpr a.2⟩ :=
      Subtype.ext (congrArg (fun p ↦ p.1.1) hp).symm
    have h2 : (reflectionModuleEquiv α) q₂ = b :=
      Subtype.ext (congrArg (fun p ↦ p.2.1) hp).symm
    have h2' : q₂ = r₂ := (reflectionModuleEquiv α).injective (h2.trans hr₂.symm)
    exact Prod.ext h1 h2'

/-- The `F`-linear isomorphism `ψ : F^α C_n y ≃ₗ[F] F^α C_n` sending `∑ a_i x^i y ↦ ∑ a_i x^i`
(Definition 5(2), using `x^i y = DihedralGroup.sr (-i)`). -/
noncomputable def psi [NeZero n] :
    reflectionSubmodule α ≃ₗ[F] rotationSubmodule α where
  toFun m := ⟨∑ i : ZMod n, coord α m.1 (DihedralGroup.sr (-i)) • basisElem α (DihedralGroup.r i),
    Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (basisElem_r_mem_rotationSubmodule α i)⟩
  map_add' m₁ m₂ := Subtype.ext <| by
    simp only [Submodule.coe_add, coord_add, add_smul, Finset.sum_add_distrib]
  map_smul' c m := Subtype.ext <| by
    simp only [SetLike.val_smul, coord_smul, RingHom.id_apply, smul_smul, Finset.smul_sum]
  invFun r := ⟨∑ i : ZMod n, coord α r.1 (DihedralGroup.r i) • basisElem α (DihedralGroup.sr (-i)),
    Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (basisElem_sr_mem_reflectionSubmodule α (-i))⟩
  left_inv m := Subtype.ext <| by
    classical
    have hm1 : m.1 = ∑ i : ZMod n,
        coord α m.1 (DihedralGroup.sr i) • basisElem α (DihedralGroup.sr i) := by
      conv_lhs => rw [eq_sum_r_add_sum_sr α m.1]
      simp [coord_r_eq_zero_of_mem_reflection α m.2]
    have hm' : m.1 = ∑ i : ZMod n,
        coord α m.1 (DihedralGroup.sr (-i)) • basisElem α (DihedralGroup.sr (-i)) :=
      hm1.trans (Equiv.sum_comp (Equiv.neg (ZMod n)) fun i ↦
        coord α m.1 (DihedralGroup.sr i) • basisElem α (DihedralGroup.sr i)).symm
    conv_rhs => rw [hm']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    simp only [coord_sum, coord_smul, coord_basisElem, mul_ite, mul_one, mul_zero,
      DihedralGroup.r.injEq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  right_inv r := Subtype.ext <| by
    classical
    have hr' : r.1 = ∑ i : ZMod n,
        coord α r.1 (DihedralGroup.r i) • basisElem α (DihedralGroup.r i) := by
      conv_lhs => rw [eq_sum_r_add_sum_sr α r.1]
      simp [coord_sr_eq_zero_of_mem_rotation α r.2]
    conv_rhs => rw [hr']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hneg : ∀ j : ZMod n,
        (DihedralGroup.sr (-j) = DihedralGroup.sr (-i)) ↔ j = i := by
      intro j
      rw [DihedralGroup.sr.injEq, neg_inj]
    simp only [coord_sum, coord_smul, coord_basisElem, mul_ite, mul_one, mul_zero,
      hneg, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

@[simp]
theorem coord_psi [NeZero n] (m : reflectionSubmodule α) (i : ZMod n) :
    coord α (psi α m).1 (DihedralGroup.r i) = coord α m.1 (DihedralGroup.sr (-i)) := by
  classical
  change coord α (∑ j : ZMod n,
    coord α m.1 (DihedralGroup.sr (-j)) • basisElem α (DihedralGroup.r j)) (DihedralGroup.r i) = _
  simp only [coord_sum, coord_smul, coord_basisElem, mul_ite, mul_one, mul_zero,
    DihedralGroup.r.injEq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

@[simp]
theorem coord_psi_symm [NeZero n] (r : rotationSubmodule α) (i : ZMod n) :
    coord α ((psi α).symm r).1 (DihedralGroup.sr (-i)) = coord α r.1 (DihedralGroup.r i) := by
  classical
  have hneg : ∀ j : ZMod n,
      (DihedralGroup.sr (-j) = DihedralGroup.sr (-i)) ↔ j = i := by
    intro j
    rw [DihedralGroup.sr.injEq, neg_inj]
  change coord α (∑ j : ZMod n,
    coord α r.1 (DihedralGroup.r j) • basisElem α (DihedralGroup.sr (-j)))
    (DihedralGroup.sr (-i)) = _
  simp only [coord_sum, coord_smul, coord_basisElem, mul_ite, mul_one, mul_zero,
    hneg, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Reversible subspace `Γ_α = {∑ a_i x^i y ∈ F^α C_n y | ∀ i, a_i = a_{-i}}` (Definition 5(1)). -/
noncomputable def reversibleSubmodule :
    Submodule F (twistedMonoidAlgebra F (DihedralGroup n) α) where
  carrier := {a ∈ reflectionSubmodule α | ∀ i : ZMod n,
    coord α a (DihedralGroup.sr i) = coord α a (DihedralGroup.sr (-i))}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨Submodule.add_mem _ ha1 hb1, fun i ↦ ?_⟩
    simp [ha2 i, hb2 i]
  zero_mem' := ⟨Submodule.zero_mem _, fun _ ↦ by simp⟩
  smul_mem' := by
    rintro c a ⟨ha1, ha2⟩
    refine ⟨Submodule.smul_mem _ c ha1, fun i ↦ ?_⟩
    simp [ha2 i]

@[simp]
theorem mem_reversibleSubmodule_iff (a : twistedMonoidAlgebra F (DihedralGroup n) α) :
    a ∈ reversibleSubmodule α ↔
      a ∈ reflectionSubmodule α ∧
        ∀ i : ZMod n, coord α a (DihedralGroup.sr i) = coord α a (DihedralGroup.sr (-i)) :=
  Iff.rfl

/-- Commutativity criterion for `F^α C_n` (Lemma 2(1)): if
`α (r i) (r (j - i)) = α (r (j - i)) (r i)` for all `i, j : ZMod n`, then multiplication in
`rotationSubmodule α` is commutative. -/
theorem mul_comm_rotation_of_cocycleCond
    (hcond : ∀ i j : ZMod n,
      α (DihedralGroup.r i) (DihedralGroup.r (j - i)) =
        α (DihedralGroup.r (j - i)) (DihedralGroup.r i))
    {a b : twistedMonoidAlgebra F (DihedralGroup n) α}
    (ha : a ∈ rotationSubmodule α) (hb : b ∈ rotationSubmodule α) :
    a * b = b * a := by
  have hbasis : ∀ i k : ZMod n,
      basisElem α (DihedralGroup.r i) * basisElem α (DihedralGroup.r k) =
        basisElem α (DihedralGroup.r k) * basisElem α (DihedralGroup.r i) := by
    intro i k
    have hk : k = (i + k) - i := (add_sub_cancel_left i k).symm
    rw [basisElem_mul, basisElem_mul, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r,
      add_comm i k]
    congr 1
    conv_lhs => rw [hk]
    conv_rhs => rw [hk]
    exact congrArg Units.val (hcond i (i + k))
  refine Submodule.span_induction (p := fun a _ ↦ a * b = b * a) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i, rfl⟩
    refine Submodule.span_induction
      (p := fun b _ ↦ basisElem α (DihedralGroup.r i) * b = b * basisElem α (DihedralGroup.r i))
      ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨k, rfl⟩
      exact hbasis i k
    · simp
    · intro x y _ _ hx hy
      rw [mul_add, add_mul, hx, hy]
    · intro c x _ hx
      rw [mul_smul_comm, smul_mul_assoc, hx]
  · simp
  · intro x y _ _ hx hy
    rw [add_mul, mul_add, hx, hy]
  · intro c x _ hx
    rw [smul_mul_assoc, mul_smul_comm, hx]

/-- Adjunct commutativity criterion on `Γ_α` (Lemma 2(2), written in Mathlib's `sr i = y x^i`
indexing where `sr i * sr k = r (k - i)`): if
`α (sr (i + j)) (sr (i + j)) * α (sr i) (sr (i + j)) =`
`α (sr (-i)) (sr (-i)) * α (sr (-(i + j))) (sr (-i))`
for all `i, j : ZMod n`, then `a * adjunct α b = b * adjunct α a` for all `a, b ∈ Γ_α`. -/
theorem mul_adjunct_comm_reversible_of_cocycleCond [NeZero n]
    (hcond : ∀ i j : ZMod n,
      α (DihedralGroup.sr (i + j)) (DihedralGroup.sr (i + j)) *
          α (DihedralGroup.sr i) (DihedralGroup.sr (i + j)) =
        α (DihedralGroup.sr (-i)) (DihedralGroup.sr (-i)) *
          α (DihedralGroup.sr (-(i + j))) (DihedralGroup.sr (-i)))
    {a b : twistedMonoidAlgebra F (DihedralGroup n) α}
    (ha : a ∈ reversibleSubmodule α) (hb : b ∈ reversibleSubmodule α) :
    a * adjunct α b = b * adjunct α a := by
  classical
  have hprod : ∀ x y : twistedMonoidAlgebra F (DihedralGroup n) α,
      x ∈ reflectionSubmodule α → y ∈ reflectionSubmodule α →
        x * adjunct α y = ∑ i : ZMod n, ∑ k : ZMod n,
          (coord α x (DihedralGroup.sr i) * coord α y (DihedralGroup.sr k) *
            ((α (DihedralGroup.sr k) (DihedralGroup.sr k) : F) *
              (α (DihedralGroup.sr i) (DihedralGroup.sr k) : F))) •
            basisElem α (DihedralGroup.r (k - i)) := by
    intro x y hx hy
    have hx' : x = ∑ i : ZMod n, coord α x (DihedralGroup.sr i) •
        basisElem α (DihedralGroup.sr i) := by
      conv_lhs => rw [eq_sum_r_add_sum_sr α x]
      simp [coord_r_eq_zero_of_mem_reflection α hx]
    have hy' : y = ∑ k : ZMod n, coord α y (DihedralGroup.sr k) •
        basisElem α (DihedralGroup.sr k) := by
      conv_lhs => rw [eq_sum_r_add_sum_sr α y]
      simp [coord_r_eq_zero_of_mem_reflection α hy]
    calc
      x * adjunct α y =
          (∑ i : ZMod n, coord α x (DihedralGroup.sr i) • basisElem α (DihedralGroup.sr i)) *
            adjunct α
              (∑ k : ZMod n,
                coord α y (DihedralGroup.sr k) • basisElem α (DihedralGroup.sr k)) := by
        rw [← hx', ← hy']
      _ = ∑ i : ZMod n, ∑ k : ZMod n,
            (coord α x (DihedralGroup.sr i) * coord α y (DihedralGroup.sr k) *
              ((α (DihedralGroup.sr k) (DihedralGroup.sr k) : F) *
                (α (DihedralGroup.sr i) (DihedralGroup.sr k) : F))) •
              basisElem α (DihedralGroup.r (k - i)) := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_mul_assoc, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, adjunct_basisElem, DihedralGroup.inv_sr, smul_smul,
          mul_smul_comm, basisElem_mul, DihedralGroup.sr_mul_sr, smul_smul, smul_smul]
        congr 1
        ring
  rw [hprod a b ha.1 hb.1, hprod b a hb.1 ha.1]
  have hreindex : (∑ i : ZMod n, ∑ k : ZMod n,
      (coord α a (DihedralGroup.sr i) * coord α b (DihedralGroup.sr k) *
        ((α (DihedralGroup.sr k) (DihedralGroup.sr k) : F) *
          (α (DihedralGroup.sr i) (DihedralGroup.sr k) : F))) •
        basisElem α (DihedralGroup.r (k - i))) =
      ∑ j : ZMod n, ∑ i : ZMod n,
        (coord α a (DihedralGroup.sr i) * coord α b (DihedralGroup.sr (i + j)) *
          ((α (DihedralGroup.sr (i + j)) (DihedralGroup.sr (i + j)) : F) *
            (α (DihedralGroup.sr i) (DihedralGroup.sr (i + j)) : F))) •
          basisElem α (DihedralGroup.r j) := by
    have hinner : (∑ i : ZMod n, ∑ k : ZMod n,
        (coord α a (DihedralGroup.sr i) * coord α b (DihedralGroup.sr k) *
          ((α (DihedralGroup.sr k) (DihedralGroup.sr k) : F) *
            (α (DihedralGroup.sr i) (DihedralGroup.sr k) : F))) •
          basisElem α (DihedralGroup.r (k - i))) =
        ∑ i : ZMod n, ∑ j : ZMod n,
          (coord α a (DihedralGroup.sr i) * coord α b (DihedralGroup.sr (i + j)) *
            ((α (DihedralGroup.sr (i + j)) (DihedralGroup.sr (i + j)) : F) *
              (α (DihedralGroup.sr i) (DihedralGroup.sr (i + j)) : F))) •
            basisElem α (DihedralGroup.r j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_bij (fun k _ ↦ k - i)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ _ k₂ _ (h : k₁ - i = k₂ - i) ↦ sub_left_injective h)
        (fun j _ ↦ ⟨i + j, Finset.mem_univ _, add_sub_cancel_left i j⟩)
        (fun k _ ↦ ?_)
      have hadd : i + (k - i) = k := add_sub_cancel i k
      rw [hadd]
    rw [hinner, Finset.sum_comm]
  rw [hreindex]
  have hreindex2 : (∑ i : ZMod n, ∑ k : ZMod n,
      (coord α b (DihedralGroup.sr i) * coord α a (DihedralGroup.sr k) *
        ((α (DihedralGroup.sr k) (DihedralGroup.sr k) : F) *
          (α (DihedralGroup.sr i) (DihedralGroup.sr k) : F))) •
        basisElem α (DihedralGroup.r (k - i))) =
      ∑ j : ZMod n, ∑ i : ZMod n,
        (coord α b (DihedralGroup.sr (-(i + j))) * coord α a (DihedralGroup.sr (-i)) *
          ((α (DihedralGroup.sr (-i)) (DihedralGroup.sr (-i)) : F) *
            (α (DihedralGroup.sr (-(i + j))) (DihedralGroup.sr (-i)) : F))) •
          basisElem α (DihedralGroup.r j) := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    let e : (ZMod n × ZMod n) ≃ (ZMod n × ZMod n) :=
      { toFun := fun q ↦ (-(q.2 + q.1), -q.2)
        invFun := fun p ↦ (p.2 - p.1, -p.2)
        left_inv := fun ⟨j, i⟩ ↦ by ext <;> simp [sub_eq_add_neg, add_comm]
        right_inv := fun ⟨u, v⟩ ↦ by ext <;> simp [sub_eq_add_neg, add_comm] }
    refine Fintype.sum_equiv e.symm _ _ (fun ⟨j, i⟩ ↦ ?_)
    simp [e]
  rw [hreindex2]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hai : coord α a (DihedralGroup.sr i) = coord α a (DihedralGroup.sr (-i)) := ha.2 i
  have hbij : coord α b (DihedralGroup.sr (i + j)) =
      coord α b (DihedralGroup.sr (-(i + j))) := hb.2 (i + j)
  have hcoc : ((α (DihedralGroup.sr (i + j)) (DihedralGroup.sr (i + j)) : F) *
      (α (DihedralGroup.sr i) (DihedralGroup.sr (i + j)) : F)) =
      ((α (DihedralGroup.sr (-i)) (DihedralGroup.sr (-i)) : F) *
        (α (DihedralGroup.sr (-(i + j))) (DihedralGroup.sr (-i)) : F)) := by
    have h := congrArg Units.val (hcond i j)
    simpa using h
  rw [hai, hbij, hcoc]
  ring

end Platform

end Papers.arxiv_2207_10979

end
