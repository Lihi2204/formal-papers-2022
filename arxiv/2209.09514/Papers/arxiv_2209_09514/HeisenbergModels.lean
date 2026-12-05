module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudra Narayan Padhan, Ibrahem Yakzan Hasan,
   Sushree Sangeeta Pradhan, "On the dimension of non-abelian tensor square of Lie
   superalgebras", arXiv:2209.09514 (v1), https://arxiv.org/abs/2209.09514v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_09514.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Heisenberg Lie Superalgebra Models

This module formalizes the abstract Heisenberg Lie superalgebra predicates and the concrete
even-center (`H_c(m, n)`, `H(m, n)`) and odd-center (`H_m`) models used in Sections 2 and 4 of
Padhan, Hasan, and Pradhan, *On the dimension of non-abelian tensor square of Lie superalgebras*
(`arXiv:2209.09514v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_09514.IsHeisenberg`, `Papers.arxiv_2209_09514.IsEvenHeisenberg`,
  `Papers.arxiv_2209_09514.IsOddHeisenberg`: abstract Heisenberg Lie superalgebra predicates,
  invariance under isomorphism, parity dichotomy, nilpotency, and non-abelianity.
- `Papers.arxiv_2209_09514.DiagEvenHeisenberg`,
  `Papers.arxiv_2209_09514.diagEvenHeisenbergGrading`,
  `Papers.arxiv_2209_09514.EvenHeisenberg`, `Papers.arxiv_2209_09514.evenHeisenbergGrading`:
  concrete diagonal even-center Heisenberg models `H_c(m, n)` and normalized models `H(m, n)`,
  generator brackets, superdimension `(2 * m + 1 | n)`, center/derived computations, and explicit
  abelianization equivalence to `A(2 * m | n)`.
- `Papers.arxiv_2209_09514.OddHeisenberg`, `Papers.arxiv_2209_09514.oddHeisenbergGrading`:
  concrete odd-center Heisenberg models `H_m`, generator brackets, superdimension `(m | m + 1)`,
  center/derived computations, and explicit abelianization equivalence to `A(m | m)`.

## Source correspondence

- Section 2, lines 149–191 of
  `main.tex` (`arXiv:2209.09514v1`).
-/

@[expose] public section

namespace Papers.arxiv_2209_09514

/-! ### Abstract Heisenberg Lie superalgebras -/

section AbstractHeisenberg

variable (F : Type*) {L : Type*} [Field F] [AddCommGroup L] [Module F L]
variable (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]

/-- A Lie superalgebra `(L, ℒ)` over `F` is Heisenberg if `Z(L) = [L, L]` and `dim Z(L) = 1`. -/
def IsHeisenberg : Prop :=
  LieSuperalgebra.centerSubmodule ℒ = LieSuperalgebra.derivedSubmodule ℒ ∧
    Module.finrank F ↥(LieSuperalgebra.centerSubmodule ℒ) = 1

theorem isHeisenberg_def :
    IsHeisenberg F ℒ =
      (LieSuperalgebra.centerSubmodule ℒ = LieSuperalgebra.derivedSubmodule ℒ ∧
        Module.finrank F ↥(LieSuperalgebra.centerSubmodule ℒ) = 1) := rfl

@[simp, grind =] theorem isHeisenberg_iff :
    IsHeisenberg F ℒ ↔
      LieSuperalgebra.centerSubmodule ℒ = LieSuperalgebra.derivedSubmodule ℒ ∧
        Module.finrank F ↥(LieSuperalgebra.centerSubmodule ℒ) = 1 := Iff.rfl

/-- A Heisenberg Lie superalgebra `(L, ℒ)` has even center if `Z(L)` has superdimension
`(1 | 0)`. -/
def IsEvenHeisenberg : Prop :=
  let _ := Superalgebra.decompositionSubGrading ℒ
    (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ)
  IsHeisenberg F ℒ ∧
    HasSuperdim F (Superalgebra.subGrading ℒ (LieSuperalgebra.centerSubmodule ℒ)) 1 0

theorem isEvenHeisenberg_def :
    IsEvenHeisenberg F ℒ =
      (let _ := Superalgebra.decompositionSubGrading ℒ
        (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ)
       IsHeisenberg F ℒ ∧
         HasSuperdim F (Superalgebra.subGrading ℒ (LieSuperalgebra.centerSubmodule ℒ)) 1 0) := rfl

@[simp, grind =] theorem isEvenHeisenberg_iff :
    IsEvenHeisenberg F ℒ ↔
      (let _ := Superalgebra.decompositionSubGrading ℒ
        (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ)
       IsHeisenberg F ℒ ∧
         HasSuperdim F (Superalgebra.subGrading ℒ (LieSuperalgebra.centerSubmodule ℒ)) 1 0) :=
  Iff.rfl

/-- A Heisenberg Lie superalgebra `(L, ℒ)` has odd center if `Z(L)` has superdimension
`(0 | 1)`. -/
def IsOddHeisenberg : Prop :=
  let _ := Superalgebra.decompositionSubGrading ℒ
    (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ)
  IsHeisenberg F ℒ ∧
    HasSuperdim F (Superalgebra.subGrading ℒ (LieSuperalgebra.centerSubmodule ℒ)) 0 1

theorem isOddHeisenberg_def :
    IsOddHeisenberg F ℒ =
      (let _ := Superalgebra.decompositionSubGrading ℒ
        (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ)
       IsHeisenberg F ℒ ∧
         HasSuperdim F (Superalgebra.subGrading ℒ (LieSuperalgebra.centerSubmodule ℒ)) 0 1) := rfl

@[simp, grind =] theorem isOddHeisenberg_iff :
    IsOddHeisenberg F ℒ ↔
      (let _ := Superalgebra.decompositionSubGrading ℒ
        (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ)
       IsHeisenberg F ℒ ∧
         HasSuperdim F (Superalgebra.subGrading ℒ (LieSuperalgebra.centerSubmodule ℒ)) 0 1) :=
  Iff.rfl

variable {F ℒ}

private def subGradingCenterEquiv {M : Type*} [AddCommGroup M] [Module F M]
    {ℳ : ZMod 2 → Submodule F M} [DirectSum.Decomposition ℳ] [LieSuperalgebra F ℳ]
    (e : Equiv ℒ ℳ) :
    ↥(LieSuperalgebra.centerSubmodule ℒ) ≃ₗ[F] ↥(LieSuperalgebra.centerSubmodule ℳ) :=
  e.toLinearEquiv.submoduleMap (LieSuperalgebra.centerSubmodule ℒ) ≪≫ₗ
    LinearEquiv.ofEq _ _ e.map_centerSubmodule

/-- Being a Heisenberg Lie superalgebra is preserved under Lie superalgebra isomorphism. -/
theorem Equiv.isHeisenberg_iff {M : Type*} [AddCommGroup M] [Module F M]
    {ℳ : ZMod 2 → Submodule F M} [DirectSum.Decomposition ℳ] [LieSuperalgebra F ℳ]
    (e : Equiv ℒ ℳ) : IsHeisenberg F ℒ ↔ IsHeisenberg F ℳ := by
  have hfin := (subGradingCenterEquiv e).finrank_eq
  constructor <;> rintro ⟨hEq, hDim⟩ <;> refine ⟨?_, ?_⟩
  · have h := congrArg (Submodule.map e.toLinearEquiv.toLinearMap) hEq
    rwa [e.map_centerSubmodule, e.map_derivedSubmodule] at h
  · exact hfin.symm.trans hDim
  · have h := congrArg (Submodule.map e.symm.toLinearEquiv.toLinearMap) hEq
    rwa [e.symm.map_centerSubmodule, e.symm.map_derivedSubmodule] at h
  · exact hfin.trans hDim

private lemma subGradingCenter_hasSuperdim_iff {M : Type*} [AddCommGroup M] [Module F M]
    {ℳ : ZMod 2 → Submodule F M} [DirectSum.Decomposition ℳ]
    [LieSuperalgebra F ℳ] (e : Equiv ℒ ℳ) (a b : ℕ) :
    (let _ := Superalgebra.decompositionSubGrading ℒ
      (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ)
     HasSuperdim F (Superalgebra.subGrading ℒ (LieSuperalgebra.centerSubmodule ℒ)) a b) ↔
    (let _ := Superalgebra.decompositionSubGrading ℳ
      (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℳ)
     HasSuperdim F (Superalgebra.subGrading ℳ (LieSuperalgebra.centerSubmodule ℳ)) a b) := by
  let _ := Superalgebra.decompositionSubGrading ℒ
    (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ)
  let _ := Superalgebra.decompositionSubGrading ℳ
    (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℳ)
  have hpiece : ∀ i : ZMod 2,
      ↥(Superalgebra.subGrading ℒ (LieSuperalgebra.centerSubmodule ℒ) i) ≃ₗ[F]
        ↥(Superalgebra.subGrading ℳ (LieSuperalgebra.centerSubmodule ℳ) i) := fun i ↦
    { toFun := fun x ↦ ⟨⟨e x.1.1, by
        rw [← e.map_centerSubmodule]; exact Submodule.mem_map_of_mem x.1.2⟩, e.map_mem x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_add e _ _))
      map_smul' := fun r _ ↦ Subtype.ext (Subtype.ext (map_smul e r _))
      invFun := fun y ↦ ⟨⟨e.symm y.1.1, by
        rw [← e.symm.map_centerSubmodule]; exact Submodule.mem_map_of_mem y.1.2⟩,
        e.symm.map_mem y.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext (e.symm_apply_apply _))
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext (e.apply_symm_apply _)) }
  rw [hasSuperdim_def, hasSuperdim_def, (hpiece 0).finrank_eq, (hpiece 1).finrank_eq]

/-- Being an even-center Heisenberg Lie superalgebra is preserved under isomorphism. -/
theorem Equiv.isEvenHeisenberg_iff {M : Type*} [AddCommGroup M] [Module F M]
    {ℳ : ZMod 2 → Submodule F M} [DirectSum.Decomposition ℳ] [LieSuperalgebra F ℳ]
    (e : Equiv ℒ ℳ) : IsEvenHeisenberg F ℒ ↔ IsEvenHeisenberg F ℳ :=
  and_congr e.isHeisenberg_iff (subGradingCenter_hasSuperdim_iff e 1 0)

/-- Being an odd-center Heisenberg Lie superalgebra is preserved under isomorphism. -/
theorem Equiv.isOddHeisenberg_iff {M : Type*} [AddCommGroup M] [Module F M]
    {ℳ : ZMod 2 → Submodule F M} [DirectSum.Decomposition ℳ] [LieSuperalgebra F ℳ]
    (e : Equiv ℒ ℳ) : IsOddHeisenberg F ℒ ↔ IsOddHeisenberg F ℳ :=
  and_congr e.isHeisenberg_iff (subGradingCenter_hasSuperdim_iff e 0 1)

/-- Every Heisenberg Lie superalgebra has either an even center or an odd center. -/
theorem IsHeisenberg.even_or_odd [FiniteDimensional F L] (h : IsHeisenberg F ℒ) :
    IsEvenHeisenberg F ℒ ∨ IsOddHeisenberg F ℒ := by
  let _ := Superalgebra.decompositionSubGrading ℒ
    (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ)
  have hdim := (hasSuperdim_finrank F
    (Superalgebra.subGrading ℒ (LieSuperalgebra.centerSubmodule ℒ))).finrank_eq
  rw [h.2] at hdim
  rcases (by omega :
    Module.finrank F ↥(Superalgebra.subGrading ℒ (LieSuperalgebra.centerSubmodule ℒ) 0) = 1 ∧
      Module.finrank F ↥(Superalgebra.subGrading ℒ (LieSuperalgebra.centerSubmodule ℒ) 1) = 0 ∨
    Module.finrank F ↥(Superalgebra.subGrading ℒ (LieSuperalgebra.centerSubmodule ℒ) 0) = 0 ∧
      Module.finrank F ↥(Superalgebra.subGrading ℒ (LieSuperalgebra.centerSubmodule ℒ) 1) = 1)
    with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl ⟨h, h0, h1⟩
  · exact Or.inr ⟨h, h0, h1⟩

/-- A Heisenberg Lie superalgebra cannot simultaneously have even and odd center. -/
theorem not_isEvenHeisenberg_and_isOddHeisenberg :
    ¬ (IsEvenHeisenberg F ℒ ∧ IsOddHeisenberg F ℒ) := by
  rintro ⟨⟨_, hEven⟩, ⟨_, hOdd⟩⟩
  let _ := Superalgebra.decompositionSubGrading ℒ
    (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ)
  have h10 := hEven.1; have h00 := hOdd.1; omega

/-- Every Heisenberg Lie superalgebra is nilpotent (of class `2`). -/
theorem IsHeisenberg.isNilpotent (h : IsHeisenberg F ℒ) : IsNilpotent ℒ := by
  refine ⟨2, le_bot_iff.mp ?_⟩
  rw [lowerCentralSeries_succ, lowerCentralSeries_one, bracketSubmodule_le_iff]
  intro x _ y hy
  have hyZ : y ∈ LieSuperalgebra.centerSubmodule ℒ := h.1 ▸ hy
  have hz : ∀ {i j : ZMod 2} {a b : L}, a ∈ ℒ i → b ∈ ℒ j →
      b ∈ LieSuperalgebra.centerSubmodule ℒ → LieSuperalgebra.bracket ℒ a b = 0 := by
    intro i j a b ha hb hbZ
    rw [LieSuperalgebra.bracket_skew ha hb, (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp hbZ a,
      smul_zero, neg_zero]
  have hc := LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ
  have hsum :
      LieSuperalgebra.bracket ℒ (Superalgebra.proj ℒ 0 x + Superalgebra.proj ℒ 1 x)
        (Superalgebra.proj ℒ 0 y + Superalgebra.proj ℒ 1 y) = 0 := by
    simp only [map_add, LinearMap.add_apply]
    rw [hz (Superalgebra.proj_mem ℒ 0 x) (Superalgebra.proj_mem ℒ 0 y) (hc 0 y hyZ),
      hz (Superalgebra.proj_mem ℒ 1 x) (Superalgebra.proj_mem ℒ 0 y) (hc 0 y hyZ),
      hz (Superalgebra.proj_mem ℒ 0 x) (Superalgebra.proj_mem ℒ 1 y) (hc 1 y hyZ),
      hz (Superalgebra.proj_mem ℒ 1 x) (Superalgebra.proj_mem ℒ 1 y) (hc 1 y hyZ)]
    simp
  rw [Superalgebra.proj_zero_add_proj_one, Superalgebra.proj_zero_add_proj_one] at hsum
  rw [hsum]; exact zero_mem _

/-- Every Heisenberg Lie superalgebra is non-abelian. -/
theorem IsHeisenberg.not_isAbelian (h : IsHeisenberg F ℒ) : ¬ IsAbelian ℒ := by
  intro hAb
  have hbot : LieSuperalgebra.centerSubmodule ℒ = ⊥ :=
    h.1.trans ((isAbelian_iff_derivedSubmodule_eq_bot ℒ).mp hAb)
  have hfin := h.2; rw [hbot, finrank_bot] at hfin; exact zero_ne_one hfin

end AbstractHeisenberg

/-! ### Concrete even-center Heisenberg Lie superalgebras `H_c(m, n)` and `H(m, n)` -/

section DiagEvenModel

/-- Carrier of the diagonal even-center Heisenberg Lie superalgebra `H_c(m, n)` of superdimension
`(2 * m + 1 | n)`. -/
@[ext] structure DiagEvenHeisenberg (R : Type*) (m n : ℕ) (c : Fin n → R) where
  /-- First symplectic coordinates in `H₀`. -/
  x₁ : Fin m → R
  /-- Second symplectic coordinates in `H₀`. -/
  x₂ : Fin m → R
  /-- Central coordinate in `H₀`. -/
  z : R
  /-- Odd orthogonal coordinates in `H₁`. -/
  y : Fin n → R

section DiagEvenModule

variable {R : Type*} {m n : ℕ} {c : Fin n → R}

instance [AddCommGroup R] : Zero (DiagEvenHeisenberg R m n c) := ⟨⟨0, 0, 0, 0⟩⟩
instance [AddCommGroup R] : Add (DiagEvenHeisenberg R m n c) :=
  ⟨fun u v ↦ ⟨u.x₁ + v.x₁, u.x₂ + v.x₂, u.z + v.z, u.y + v.y⟩⟩
instance [AddCommGroup R] : Neg (DiagEvenHeisenberg R m n c) :=
  ⟨fun u ↦ ⟨-u.x₁, -u.x₂, -u.z, -u.y⟩⟩
instance [AddCommGroup R] : Sub (DiagEvenHeisenberg R m n c) :=
  ⟨fun u v ↦ ⟨u.x₁ - v.x₁, u.x₂ - v.x₂, u.z - v.z, u.y - v.y⟩⟩
instance [AddCommGroup R] : SMul ℕ (DiagEvenHeisenberg R m n c) :=
  ⟨fun k u ↦ ⟨k • u.x₁, k • u.x₂, k • u.z, k • u.y⟩⟩
instance [AddCommGroup R] : SMul ℤ (DiagEvenHeisenberg R m n c) :=
  ⟨fun k u ↦ ⟨k • u.x₁, k • u.x₂, k • u.z, k • u.y⟩⟩

@[simp, grind =] theorem diagEven_zero_x₁ [AddCommGroup R] :
    (0 : DiagEvenHeisenberg R m n c).x₁ = 0 := rfl
@[simp, grind =] theorem diagEven_zero_x₂ [AddCommGroup R] :
    (0 : DiagEvenHeisenberg R m n c).x₂ = 0 := rfl
@[simp, grind =] theorem diagEven_zero_z [AddCommGroup R] :
    (0 : DiagEvenHeisenberg R m n c).z = 0 := rfl
@[simp, grind =] theorem diagEven_zero_y [AddCommGroup R] :
    (0 : DiagEvenHeisenberg R m n c).y = 0 := rfl
@[simp, grind =] theorem diagEven_add_x₁ [AddCommGroup R] (u v : DiagEvenHeisenberg R m n c) :
    (u + v).x₁ = u.x₁ + v.x₁ := rfl
@[simp, grind =] theorem diagEven_add_x₂ [AddCommGroup R] (u v : DiagEvenHeisenberg R m n c) :
    (u + v).x₂ = u.x₂ + v.x₂ := rfl
@[simp, grind =] theorem diagEven_add_z [AddCommGroup R] (u v : DiagEvenHeisenberg R m n c) :
    (u + v).z = u.z + v.z := rfl
@[simp, grind =] theorem diagEven_add_y [AddCommGroup R] (u v : DiagEvenHeisenberg R m n c) :
    (u + v).y = u.y + v.y := rfl
@[simp, grind =] theorem diagEven_neg_x₁ [AddCommGroup R] (u : DiagEvenHeisenberg R m n c) :
    (-u).x₁ = -u.x₁ := rfl
@[simp, grind =] theorem diagEven_neg_x₂ [AddCommGroup R] (u : DiagEvenHeisenberg R m n c) :
    (-u).x₂ = -u.x₂ := rfl
@[simp, grind =] theorem diagEven_neg_z [AddCommGroup R] (u : DiagEvenHeisenberg R m n c) :
    (-u).z = -u.z := rfl
@[simp, grind =] theorem diagEven_neg_y [AddCommGroup R] (u : DiagEvenHeisenberg R m n c) :
    (-u).y = -u.y := rfl
@[simp, grind =] theorem diagEven_sub_x₁ [AddCommGroup R] (u v : DiagEvenHeisenberg R m n c) :
    (u - v).x₁ = u.x₁ - v.x₁ := rfl
@[simp, grind =] theorem diagEven_sub_x₂ [AddCommGroup R] (u v : DiagEvenHeisenberg R m n c) :
    (u - v).x₂ = u.x₂ - v.x₂ := rfl
@[simp, grind =] theorem diagEven_sub_z [AddCommGroup R] (u v : DiagEvenHeisenberg R m n c) :
    (u - v).z = u.z - v.z := rfl
@[simp, grind =] theorem diagEven_sub_y [AddCommGroup R] (u v : DiagEvenHeisenberg R m n c) :
    (u - v).y = u.y - v.y := rfl
@[simp] theorem diagEven_nsmul_x₁ [AddCommGroup R] (k : ℕ) (u : DiagEvenHeisenberg R m n c) :
    (k • u).x₁ = k • u.x₁ := rfl
@[simp] theorem diagEven_nsmul_x₂ [AddCommGroup R] (k : ℕ) (u : DiagEvenHeisenberg R m n c) :
    (k • u).x₂ = k • u.x₂ := rfl
@[simp] theorem diagEven_nsmul_z [AddCommGroup R] (k : ℕ) (u : DiagEvenHeisenberg R m n c) :
    (k • u).z = k • u.z := rfl
@[simp] theorem diagEven_nsmul_y [AddCommGroup R] (k : ℕ) (u : DiagEvenHeisenberg R m n c) :
    (k • u).y = k • u.y := rfl
@[simp] theorem diagEven_zsmul_x₁ [AddCommGroup R] (k : ℤ) (u : DiagEvenHeisenberg R m n c) :
    (k • u).x₁ = k • u.x₁ := rfl
@[simp] theorem diagEven_zsmul_x₂ [AddCommGroup R] (k : ℤ) (u : DiagEvenHeisenberg R m n c) :
    (k • u).x₂ = k • u.x₂ := rfl
@[simp] theorem diagEven_zsmul_z [AddCommGroup R] (k : ℤ) (u : DiagEvenHeisenberg R m n c) :
    (k • u).z = k • u.z := rfl
@[simp] theorem diagEven_zsmul_y [AddCommGroup R] (k : ℤ) (u : DiagEvenHeisenberg R m n c) :
    (k • u).y = k • u.y := rfl

instance instAddCommGroupDiagEven [AddCommGroup R] :
    AddCommGroup (DiagEvenHeisenberg R m n c) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul k u := k • u
  nsmul_zero _ := by ext <;> simp
  nsmul_succ _ _ := by ext <;> simp [add_smul]
  zsmul k u := k • u
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' _ _ := by ext <;> simp [add_smul]
  zsmul_neg' _ _ := by ext <;> simp [Nat.succ_eq_add_one, add_smul]
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

instance instSMulDiagEven [Semiring R] : SMul R (DiagEvenHeisenberg R m n c) :=
  ⟨fun r u ↦ ⟨r • u.x₁, r • u.x₂, r • u.z, r • u.y⟩⟩

@[simp, grind =] theorem diagEven_smul_x₁ [Semiring R] (r : R)
    (u : DiagEvenHeisenberg R m n c) : (r • u).x₁ = r • u.x₁ := rfl
@[simp, grind =] theorem diagEven_smul_x₂ [Semiring R] (r : R)
    (u : DiagEvenHeisenberg R m n c) : (r • u).x₂ = r • u.x₂ := rfl
@[simp, grind =] theorem diagEven_smul_z [Semiring R] (r : R)
    (u : DiagEvenHeisenberg R m n c) : (r • u).z = r • u.z := rfl
@[simp, grind =] theorem diagEven_smul_y [Semiring R] (r : R)
    (u : DiagEvenHeisenberg R m n c) : (r • u).y = r • u.y := rfl

instance instModuleDiagEven [Ring R] : Module R (DiagEvenHeisenberg R m n c) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

/-- Coordinate `R`-linear equivalence from `DiagEvenHeisenberg R m n c` to
`((Fin m → R) × (Fin m → R) × R) × (Fin n → R)`. -/
def diagEvenLinearEquiv (R : Type*) [Ring R] (m n : ℕ) (c : Fin n → R) :
    DiagEvenHeisenberg R m n c ≃ₗ[R] ((Fin m → R) × (Fin m → R) × R) × (Fin n → R) where
  toFun u := ((u.x₁, u.x₂, u.z), u.y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteDimensionalDiagEven (F : Type*) [Field F] (m n : ℕ) (c : Fin n → F) :
    FiniteDimensional F (DiagEvenHeisenberg F m n c) :=
  (diagEvenLinearEquiv F m n c).symm.finiteDimensional

/-- Canonical `ZMod 2`-grading on `DiagEvenHeisenberg R m n c`: degree `0` consists of
`(x₁, x₂, z, 0)` and degree `1` consists of `(0, 0, 0, y)`. -/
def diagEvenHeisenbergGrading (R : Type*) [CommRing R] (m n : ℕ) (c : Fin n → R)
    (i : ZMod 2) : Submodule R (DiagEvenHeisenberg R m n c) :=
  if i = 0 then
    { carrier := {u | u.y = 0}
      zero_mem' := rfl
      add_mem' := fun ha hb ↦ by change _ + _ = (0 : Fin n → R); rw [ha, hb, add_zero]
      smul_mem' := fun r _ ha ↦ by change r • _ = (0 : Fin n → R); rw [ha, smul_zero] }
  else
    { carrier := {u | u.x₁ = 0 ∧ u.x₂ = 0 ∧ u.z = 0}
      zero_mem' := ⟨rfl, rfl, rfl⟩
      add_mem' := fun ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩ ↦
        ⟨by change _ + _ = _; rw [ha1, hb1, add_zero],
         by change _ + _ = _; rw [ha2, hb2, add_zero],
         by change _ + _ = _; rw [ha3, hb3, add_zero]⟩
      smul_mem' := fun r _ ⟨ha1, ha2, ha3⟩ ↦
        ⟨by change r • _ = _; rw [ha1, smul_zero],
         by change r • _ = _; rw [ha2, smul_zero],
         by change r • _ = _; rw [ha3, smul_zero]⟩ }

theorem diagEvenHeisenbergGrading_def (R : Type*) [CommRing R] (m n : ℕ) (c : Fin n → R)
    (i : ZMod 2) :
    diagEvenHeisenbergGrading R m n c i =
      if i = 0 then
        { carrier := {u | u.y = 0}
          zero_mem' := rfl
          add_mem' := fun ha hb ↦ by change _ + _ = (0 : Fin n → R); rw [ha, hb, add_zero]
          smul_mem' := fun r _ ha ↦ by change r • _ = (0 : Fin n → R); rw [ha, smul_zero] }
      else
        { carrier := {u | u.x₁ = 0 ∧ u.x₂ = 0 ∧ u.z = 0}
          zero_mem' := ⟨rfl, rfl, rfl⟩
          add_mem' := fun ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩ ↦
            ⟨by change _ + _ = _; rw [ha1, hb1, add_zero],
             by change _ + _ = _; rw [ha2, hb2, add_zero],
             by change _ + _ = _; rw [ha3, hb3, add_zero]⟩
          smul_mem' := fun r _ ⟨ha1, ha2, ha3⟩ ↦
            ⟨by change r • _ = _; rw [ha1, smul_zero],
             by change r • _ = _; rw [ha2, smul_zero],
             by change r • _ = _; rw [ha3, smul_zero]⟩ } := rfl

@[simp, grind =] theorem mem_diagEvenHeisenbergGrading_zero [CommRing R]
    {u : DiagEvenHeisenberg R m n c} :
    u ∈ diagEvenHeisenbergGrading R m n c 0 ↔ u.y = 0 := Iff.rfl

@[simp, grind =] theorem mem_diagEvenHeisenbergGrading_one [CommRing R]
    {u : DiagEvenHeisenberg R m n c} :
    u ∈ diagEvenHeisenbergGrading R m n c 1 ↔ u.x₁ = 0 ∧ u.x₂ = 0 ∧ u.z = 0 := by
  simp [diagEvenHeisenbergGrading]

instance instDecompositionDiagEvenHeisenberg (R : Type*) [CommRing R] (m n : ℕ) (c : Fin n → R) :
    DirectSum.Decomposition (diagEvenHeisenbergGrading R m n c) :=
  let p0 : DiagEvenHeisenberg R m n c →ₗ[R] ↥(diagEvenHeisenbergGrading R m n c 0) :=
    { toFun := fun u ↦ ⟨⟨u.x₁, u.x₂, u.z, 0⟩, rfl⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }
  let p1 : DiagEvenHeisenberg R m n c →ₗ[R] ↥(diagEvenHeisenbergGrading R m n c 1) :=
    { toFun := fun u ↦ ⟨⟨0, 0, 0, u.y⟩, mem_diagEvenHeisenbergGrading_one.mpr ⟨rfl, rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }
  DirectSum.Decomposition.ofLinearMap (diagEvenHeisenbergGrading R m n c)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(diagEvenHeisenbergGrading R m n c i)) 0).comp p0 +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(diagEvenHeisenbergGrading R m n c i)) 1).comp p1)
    (LinearMap.ext fun u ↦ by
      simp only [p0, p1, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      ext <;> simp)
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
      · have hv0 : v.1.y = 0 := mem_diagEvenHeisenbergGrading_zero.mp v.2
        rw [show p0 v.1 = v from Subtype.ext (DiagEvenHeisenberg.ext rfl rfl rfl hv0.symm),
          show p1 v.1 = 0 from Subtype.ext (DiagEvenHeisenberg.ext rfl rfl rfl hv0),
          map_zero, add_zero]
      · have hv1 : v.1.x₁ = 0 ∧ v.1.x₂ = 0 ∧ v.1.z = 0 :=
          mem_diagEvenHeisenbergGrading_one.mp v.2
        rw [show p0 v.1 = 0 from
            Subtype.ext (DiagEvenHeisenberg.ext hv1.1 hv1.2.1 hv1.2.2 rfl),
          show p1 v.1 = v from
            Subtype.ext (DiagEvenHeisenberg.ext hv1.1.symm hv1.2.1.symm hv1.2.2.symm rfl),
          map_zero, zero_add])

end DiagEvenModule

section DiagEvenGenerators

variable (R : Type*) [CommRing R] {m n : ℕ} {c : Fin n → R}

/-- Even basis generator `x_i` (`i < m`) of `DiagEvenHeisenberg R m n c`. -/
def diagEvenX₁ (i : Fin m) : DiagEvenHeisenberg R m n c := ⟨Pi.single i 1, 0, 0, 0⟩
/-- Even basis generator `x_{m + i}` (`i < m`) of `DiagEvenHeisenberg R m n c`. -/
def diagEvenX₂ (i : Fin m) : DiagEvenHeisenberg R m n c := ⟨0, Pi.single i 1, 0, 0⟩
/-- Central even basis generator `z` of `DiagEvenHeisenberg R m n c`. -/
def diagEvenZ : DiagEvenHeisenberg R m n c := ⟨0, 0, 1, 0⟩
/-- Odd basis generator `y_j` (`j < n`) of `DiagEvenHeisenberg R m n c`. -/
def diagEvenY (j : Fin n) : DiagEvenHeisenberg R m n c := ⟨0, 0, 0, Pi.single j 1⟩

@[simp, grind =] theorem diagEvenX₁_x₁ (i : Fin m) :
    (diagEvenX₁ R i : DiagEvenHeisenberg R m n c).x₁ = Pi.single i 1 := rfl
@[simp, grind =] theorem diagEvenX₁_x₂ (i : Fin m) :
    (diagEvenX₁ R i : DiagEvenHeisenberg R m n c).x₂ = 0 := rfl
@[simp, grind =] theorem diagEvenX₁_z (i : Fin m) :
    (diagEvenX₁ R i : DiagEvenHeisenberg R m n c).z = 0 := rfl
@[simp, grind =] theorem diagEvenX₁_y (i : Fin m) :
    (diagEvenX₁ R i : DiagEvenHeisenberg R m n c).y = 0 := rfl
@[simp, grind =] theorem diagEvenX₂_x₁ (i : Fin m) :
    (diagEvenX₂ R i : DiagEvenHeisenberg R m n c).x₁ = 0 := rfl
@[simp, grind =] theorem diagEvenX₂_x₂ (i : Fin m) :
    (diagEvenX₂ R i : DiagEvenHeisenberg R m n c).x₂ = Pi.single i 1 := rfl
@[simp, grind =] theorem diagEvenX₂_z (i : Fin m) :
    (diagEvenX₂ R i : DiagEvenHeisenberg R m n c).z = 0 := rfl
@[simp, grind =] theorem diagEvenX₂_y (i : Fin m) :
    (diagEvenX₂ R i : DiagEvenHeisenberg R m n c).y = 0 := rfl
@[simp, grind =] theorem diagEvenZ_x₁ : (diagEvenZ R : DiagEvenHeisenberg R m n c).x₁ = 0 := rfl
@[simp, grind =] theorem diagEvenZ_x₂ : (diagEvenZ R : DiagEvenHeisenberg R m n c).x₂ = 0 := rfl
@[simp, grind =] theorem diagEvenZ_z : (diagEvenZ R : DiagEvenHeisenberg R m n c).z = 1 := rfl
@[simp, grind =] theorem diagEvenZ_y : (diagEvenZ R : DiagEvenHeisenberg R m n c).y = 0 := rfl
@[simp, grind =] theorem diagEvenY_x₁ (j : Fin n) :
    (diagEvenY R j : DiagEvenHeisenberg R m n c).x₁ = 0 := rfl
@[simp, grind =] theorem diagEvenY_x₂ (j : Fin n) :
    (diagEvenY R j : DiagEvenHeisenberg R m n c).x₂ = 0 := rfl
@[simp, grind =] theorem diagEvenY_z (j : Fin n) :
    (diagEvenY R j : DiagEvenHeisenberg R m n c).z = 0 := rfl
@[simp, grind =] theorem diagEvenY_y (j : Fin n) :
    (diagEvenY R j : DiagEvenHeisenberg R m n c).y = Pi.single j 1 := rfl

theorem diagEvenX₁_mem_zero (i : Fin m) :
    (diagEvenX₁ R i : DiagEvenHeisenberg R m n c) ∈ diagEvenHeisenbergGrading R m n c 0 := rfl
theorem diagEvenX₂_mem_zero (i : Fin m) :
    (diagEvenX₂ R i : DiagEvenHeisenberg R m n c) ∈ diagEvenHeisenbergGrading R m n c 0 := rfl
theorem diagEvenZ_mem_zero :
    (diagEvenZ R : DiagEvenHeisenberg R m n c) ∈ diagEvenHeisenbergGrading R m n c 0 := rfl
theorem diagEvenY_mem_one (j : Fin n) :
    (diagEvenY R j : DiagEvenHeisenberg R m n c) ∈ diagEvenHeisenbergGrading R m n c 1 :=
  mem_diagEvenHeisenbergGrading_one.mpr ⟨rfl, rfl, rfl⟩

private lemma fin_sum_smul_eval {R' : Type*} [CommRing R'] {m' n' k : ℕ} {c' : Fin n' → R'}
    (f : Fin k → R') (g : Fin k → DiagEvenHeisenberg R' m' n' c') :
    (∑ i : Fin k, f i • g i).x₁ = ∑ i : Fin k, f i • (g i).x₁ ∧
    (∑ i : Fin k, f i • g i).x₂ = ∑ i : Fin k, f i • (g i).x₂ ∧
    (∑ i : Fin k, f i • g i).z = ∑ i : Fin k, f i • (g i).z ∧
    (∑ i : Fin k, f i • g i).y = ∑ i : Fin k, f i • (g i).y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · induction k with
    | zero => simp
    | succ k ih =>
      simp only [Fin.sum_univ_succ, diagEven_add_x₁, diagEven_smul_x₁]
      exact congrArg (f 0 • (g 0).x₁ + ·) (ih (fun i ↦ f i.succ) (fun i ↦ g i.succ))
  · induction k with
    | zero => simp
    | succ k ih =>
      simp only [Fin.sum_univ_succ, diagEven_add_x₂, diagEven_smul_x₂]
      exact congrArg (f 0 • (g 0).x₂ + ·) (ih (fun i ↦ f i.succ) (fun i ↦ g i.succ))
  · induction k with
    | zero => simp
    | succ k ih =>
      simp only [Fin.sum_univ_succ, diagEven_add_z, diagEven_smul_z]
      exact congrArg (f 0 • (g 0).z + ·) (ih (fun i ↦ f i.succ) (fun i ↦ g i.succ))
  · induction k with
    | zero => simp
    | succ k ih =>
      simp only [Fin.sum_univ_succ, diagEven_add_y, diagEven_smul_y]
      exact congrArg (f 0 • (g 0).y + ·) (ih (fun i ↦ f i.succ) (fun i ↦ g i.succ))

/-- Every element of `DiagEvenHeisenberg R m n c` expands cleanly along the generators `diagEvenX₁`,
`diagEvenX₂`, `diagEvenZ`, and `diagEvenY`. -/
theorem diagEven_decomp (u : DiagEvenHeisenberg R m n c) :
    u = (∑ i : Fin m, u.x₁ i • diagEvenX₁ R i) + (∑ i : Fin m, u.x₂ i • diagEvenX₂ R i) +
      u.z • diagEvenZ R + ∑ j : Fin n, u.y j • diagEvenY R j := by
  have h1 := fin_sum_smul_eval u.x₁ (fun i ↦ (diagEvenX₁ R i : DiagEvenHeisenberg R m n c))
  have h2 := fin_sum_smul_eval u.x₂ (fun i ↦ (diagEvenX₂ R i : DiagEvenHeisenberg R m n c))
  have h3 := fin_sum_smul_eval u.y (fun j ↦ (diagEvenY R j : DiagEvenHeisenberg R m n c))
  ext k
  · rw [diagEven_add_x₁, diagEven_add_x₁, diagEven_add_x₁, diagEven_smul_x₁, h1.1, h2.1, h3.1]
    simp only [diagEvenX₁, diagEvenX₂, diagEvenZ, diagEvenY, smul_zero, Finset.sum_const_zero,
      add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · rw [diagEven_add_x₂, diagEven_add_x₂, diagEven_add_x₂, diagEven_smul_x₂, h1.2.1, h2.2.1,
      h3.2.1]
    simp only [diagEvenX₁, diagEvenX₂, diagEvenZ, diagEvenY, smul_zero, Finset.sum_const_zero,
      zero_add, add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · rw [diagEven_add_z, diagEven_add_z, diagEven_add_z, diagEven_smul_z, h1.2.2.1, h2.2.2.1,
      h3.2.2.1]
    simp [diagEvenX₁, diagEvenX₂, diagEvenZ, diagEvenY]
  · rw [diagEven_add_y, diagEven_add_y, diagEven_add_y, diagEven_smul_y, h1.2.2.2, h2.2.2.2,
      h3.2.2.2]
    simp only [diagEvenX₁, diagEvenX₂, diagEvenZ, diagEvenY, smul_zero, Finset.sum_const_zero,
      zero_add, add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- `R`-bilinear superbracket map on `DiagEvenHeisenberg R m n c`. -/
def diagEvenBracketMap :
    DiagEvenHeisenberg R m n c →ₗ[R]
      DiagEvenHeisenberg R m n c →ₗ[R] DiagEvenHeisenberg R m n c :=
  LinearMap.mk₂ R
    (fun u v ↦ ⟨0, 0,
      (∑ i : Fin m, (u.x₁ i * v.x₂ i - u.x₂ i * v.x₁ i)) + ∑ j : Fin n, c j * u.y j * v.y j, 0⟩)
    (fun u₁ u₂ v ↦ by
      ext <;> simp only [diagEven_add_x₁, diagEven_add_x₂, diagEven_add_y, diagEven_add_z, add_zero]
      · simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring)
    (fun r u v ↦ by
      ext
      · simp
      · simp
      · simp only [diagEven_smul_x₁, diagEven_smul_x₂, diagEven_smul_y, diagEven_smul_z,
          Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp)
    (fun u v₁ v₂ ↦ by
      ext <;> simp only [diagEven_add_x₁, diagEven_add_x₂, diagEven_add_y, diagEven_add_z, add_zero]
      · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring)
    (fun r u v ↦ by
      ext
      · simp
      · simp
      · simp only [diagEven_smul_x₁, diagEven_smul_x₂, diagEven_smul_y, diagEven_smul_z,
          Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp)

/-- Canonical `LieSuperalgebra` structure on `DiagEvenHeisenberg R m n c`. -/
instance instLieSuperalgebraDiagEvenHeisenberg :
    LieSuperalgebra R (diagEvenHeisenbergGrading R m n c) where
  bracket := diagEvenBracketMap R
  bracket_mem_grading := fun {i j u v} hu hv ↦ by
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · exact mem_diagEvenHeisenbergGrading_zero.mpr rfl
    · have hu0 : u.y = 0 := mem_diagEvenHeisenbergGrading_zero.mp hu
      have hv1 : v.x₁ = 0 ∧ v.x₂ = 0 ∧ v.z = 0 := mem_diagEvenHeisenbergGrading_one.mp hv
      rw [zero_add]
      refine mem_diagEvenHeisenbergGrading_one.mpr ⟨rfl, rfl, ?_⟩
      simp [diagEvenBracketMap, hu0, hv1.1, hv1.2.1]
    · have hu1 : u.x₁ = 0 ∧ u.x₂ = 0 ∧ u.z = 0 := mem_diagEvenHeisenbergGrading_one.mp hu
      have hv0 : v.y = 0 := mem_diagEvenHeisenbergGrading_zero.mp hv
      rw [add_zero]
      refine mem_diagEvenHeisenbergGrading_one.mpr ⟨rfl, rfl, ?_⟩
      simp [diagEvenBracketMap, hu1.1, hu1.2.1, hv0]
    · rw [show (1 : ZMod 2) + 1 = 0 by decide]
      exact mem_diagEvenHeisenbergGrading_zero.mpr rfl
  bracket_skew := fun {i j u v} hu hv ↦ by
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · have hu0 : u.y = 0 := mem_diagEvenHeisenbergGrading_zero.mp hu
      have hv0 : v.y = 0 := mem_diagEvenHeisenbergGrading_zero.mp hv
      rw [Superalgebra.koszulSign_zero_left, one_smul]
      ext
      · simp [diagEvenBracketMap]
      · simp [diagEvenBracketMap]
      · simp only [diagEvenBracketMap, LinearMap.mk₂_apply, hu0, hv0, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero, add_zero, diagEven_neg_z, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp [diagEvenBracketMap]
    · have hu0 : u.y = 0 := mem_diagEvenHeisenbergGrading_zero.mp hu
      have hv1 : v.x₁ = 0 ∧ v.x₂ = 0 ∧ v.z = 0 := mem_diagEvenHeisenbergGrading_one.mp hv
      rw [Superalgebra.koszulSign_zero_left, one_smul]
      ext <;> simp [diagEvenBracketMap, hu0, hv1.1, hv1.2.1]
    · have hu1 : u.x₁ = 0 ∧ u.x₂ = 0 ∧ u.z = 0 := mem_diagEvenHeisenbergGrading_one.mp hu
      have hv0 : v.y = 0 := mem_diagEvenHeisenbergGrading_zero.mp hv
      rw [Superalgebra.koszulSign_zero_right, one_smul]
      ext <;> simp [diagEvenBracketMap, hu1.1, hu1.2.1, hv0]
    · have hu1 : u.x₁ = 0 ∧ u.x₂ = 0 ∧ u.z = 0 := mem_diagEvenHeisenbergGrading_one.mp hu
      have hv1 : v.x₁ = 0 ∧ v.x₂ = 0 ∧ v.z = 0 := mem_diagEvenHeisenbergGrading_one.mp hv
      rw [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]
      ext
      · simp [diagEvenBracketMap]
      · simp [diagEvenBracketMap]
      · simp only [diagEvenBracketMap, LinearMap.mk₂_apply, hu1.1, hu1.2.1, hv1.1, hv1.2.1,
          Pi.zero_apply, zero_mul, sub_self, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp [diagEvenBracketMap]
  bracket_jacobi := fun {i j u v} w _ _ ↦ by
    have h0 : ∀ a b : DiagEvenHeisenberg R m n c,
        diagEvenBracketMap R a (diagEvenBracketMap R b w) = 0 := by
      intro _ _; ext <;> simp [diagEvenBracketMap]
    have h1 : ∀ a b : DiagEvenHeisenberg R m n c,
        diagEvenBracketMap R (diagEvenBracketMap R a b) w = 0 := by
      intro _ _; ext <;> simp [diagEvenBracketMap]
    rw [h0 u v, h1 u v, h0 v u, smul_zero, add_zero]

@[simp, grind =] theorem diagEven_bracket_apply (u v : DiagEvenHeisenberg R m n c) :
    LieSuperalgebra.bracket (diagEvenHeisenbergGrading R m n c) u v =
      ⟨0, 0, (∑ i : Fin m, (u.x₁ i * v.x₂ i - u.x₂ i * v.x₁ i)) +
        ∑ j : Fin n, c j * u.y j * v.y j, 0⟩ := rfl

@[grind =] theorem diagEven_bracket_x₁_x₂ (i j : Fin m) :
    LieSuperalgebra.bracket (diagEvenHeisenbergGrading R m n c)
      (diagEvenX₁ R i : DiagEvenHeisenberg R m n c) (diagEvenX₂ R j) =
      if i = j then diagEvenZ R else 0 := by
  split_ifs with hij
  · subst hij
    ext <;> simp [diagEvenX₁, diagEvenX₂, diagEvenZ, Pi.single_apply]
  · ext
    · simp [diagEvenX₁, diagEvenX₂]
    · simp [diagEvenX₁, diagEvenX₂]
    · simp only [diagEven_bracket_apply, diagEvenX₁, diagEvenX₂, Pi.zero_apply, sub_zero,
        mul_zero, Finset.sum_const_zero, add_zero, diagEven_zero_z, Pi.single_apply, mul_ite,
        mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_eq_right_iff]
      intro hji; exact False.elim (hij hji.symm)
    · simp [diagEvenX₁, diagEvenX₂]

@[grind =] theorem diagEven_bracket_x₁_x₁ (i j : Fin m) :
    LieSuperalgebra.bracket (diagEvenHeisenbergGrading R m n c)
      (diagEvenX₁ R i : DiagEvenHeisenberg R m n c) (diagEvenX₁ R j) = 0 := by
  ext <;> simp [diagEvenX₁]

@[grind =] theorem diagEven_bracket_x₂_x₂ (i j : Fin m) :
    LieSuperalgebra.bracket (diagEvenHeisenbergGrading R m n c)
      (diagEvenX₂ R i : DiagEvenHeisenberg R m n c) (diagEvenX₂ R j) = 0 := by
  ext <;> simp [diagEvenX₂]

@[grind =] theorem diagEven_bracket_y_y (i j : Fin n) :
    LieSuperalgebra.bracket (diagEvenHeisenbergGrading R m n c)
      (diagEvenY R i : DiagEvenHeisenberg R m n c) (diagEvenY R j) =
      if i = j then c i • diagEvenZ R else 0 := by
  split_ifs with hij
  · subst hij
    ext <;> simp [diagEvenY, diagEvenZ, Pi.single_apply]
  · ext
    · simp [diagEvenY]
    · simp [diagEvenY]
    · simp only [diagEven_bracket_apply, diagEvenY, Pi.zero_apply, mul_zero, sub_self,
        Finset.sum_const_zero, zero_add, diagEven_zero_z, Pi.single_apply, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_eq_right_iff]
      intro hji; exact False.elim (hij hji.symm)
    · simp [diagEvenY]

@[grind =] theorem diagEven_bracket_x₁_y (i : Fin m) (j : Fin n) :
    LieSuperalgebra.bracket (diagEvenHeisenbergGrading R m n c)
      (diagEvenX₁ R i : DiagEvenHeisenberg R m n c) (diagEvenY R j) = 0 := by
  ext <;> simp [diagEvenX₁, diagEvenY]

@[grind =] theorem diagEven_bracket_x₂_y (i : Fin m) (j : Fin n) :
    LieSuperalgebra.bracket (diagEvenHeisenbergGrading R m n c)
      (diagEvenX₂ R i : DiagEvenHeisenberg R m n c) (diagEvenY R j) = 0 := by
  ext <;> simp [diagEvenX₂, diagEvenY]

@[grind =] theorem diagEven_bracket_z_left (u : DiagEvenHeisenberg R m n c) :
    LieSuperalgebra.bracket (diagEvenHeisenbergGrading R m n c) (diagEvenZ R) u = 0 := by
  ext <;> simp [diagEvenZ]

@[grind =] theorem diagEven_bracket_z_right (u : DiagEvenHeisenberg R m n c) :
    LieSuperalgebra.bracket (diagEvenHeisenbergGrading R m n c) u (diagEvenZ R) = 0 := by
  ext <;> simp [diagEvenZ]

end DiagEvenGenerators

/-- Standard even-center Heisenberg Lie superalgebra `H(m, n) = H_1(m, n)`. -/
abbrev EvenHeisenberg (R : Type*) [One R] (m n : ℕ) : Type _ :=
  DiagEvenHeisenberg R m n (fun _ ↦ 1)

/-- Canonical `ZMod 2`-grading on `EvenHeisenberg R m n`. -/
abbrev evenHeisenbergGrading (R : Type*) [CommRing R] (m n : ℕ) :
    ZMod 2 → Submodule R (EvenHeisenberg R m n) :=
  diagEvenHeisenbergGrading R m n (fun _ ↦ 1)

section EvenGenerators

variable (R : Type*) [CommRing R] {m n : ℕ}

/-- Even generator `x_i` (`i < m`) of `EvenHeisenberg R m n`. -/
abbrev evenX₁ (i : Fin m) : EvenHeisenberg R m n := diagEvenX₁ R i
/-- Even generator `x_{m + i}` (`i < m`) of `EvenHeisenberg R m n`. -/
abbrev evenX₂ (i : Fin m) : EvenHeisenberg R m n := diagEvenX₂ R i
/-- Central even generator `z` of `EvenHeisenberg R m n`. -/
abbrev evenZ : EvenHeisenberg R m n := diagEvenZ R
/-- Odd generator `y_j` (`j < n`) of `EvenHeisenberg R m n`. -/
abbrev evenY (j : Fin n) : EvenHeisenberg R m n := diagEvenY R j

@[grind =] theorem even_bracket_y_self (j : Fin n) :
    LieSuperalgebra.bracket (evenHeisenbergGrading R m n) (evenY R j) (evenY R j) = evenZ R := by
  rw [evenY, diagEven_bracket_y_y, ite_eq_left rfl, one_smul]

end EvenGenerators

section DiagEvenProperties

private def diagEvenZeroPieceEquiv (R : Type*) [CommRing R] (m n : ℕ) (c : Fin n → R) :
    ↥(diagEvenHeisenbergGrading R m n c 0) ≃ₗ[R] (Fin m → R) × (Fin m → R) × R where
  toFun u := (u.1.x₁, u.1.x₂, u.1.z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨⟨p.1, p.2.1, p.2.2, 0⟩, rfl⟩
  left_inv u := Subtype.ext (by ext <;> simp [mem_diagEvenHeisenbergGrading_zero.mp u.2])
  right_inv _ := rfl

private def diagEvenOnePieceEquiv (R : Type*) [CommRing R] (m n : ℕ) (c : Fin n → R) :
    ↥(diagEvenHeisenbergGrading R m n c 1) ≃ₗ[R] (Fin n → R) where
  toFun u := u.1.y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q := ⟨⟨0, 0, 0, q⟩, mem_diagEvenHeisenbergGrading_one.mpr ⟨rfl, rfl, rfl⟩⟩
  left_inv u := Subtype.ext <| by
    have h := mem_diagEvenHeisenbergGrading_one.mp u.2
    ext <;> simp [h.1, h.2.1, h.2.2]
  right_inv _ := rfl

/-- Over any field `F`, `DiagEvenHeisenberg F m n c` has superdimension `(2 * m + 1 | n)`. -/
theorem hasSuperdim_diagEvenHeisenberg (F : Type*) [Field F] (m n : ℕ) (c : Fin n → F) :
    HasSuperdim F (diagEvenHeisenbergGrading F m n c) (2 * m + 1) n := by
  refine ⟨?_, ?_⟩
  · rw [(diagEvenZeroPieceEquiv F m n c).finrank_eq, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_fin_fun, Module.finrank_self F]
    omega
  · rw [(diagEvenOnePieceEquiv F m n c).finrank_eq, Module.finrank_fin_fun]

/-- Over any field `F`, `EvenHeisenberg F m n` has superdimension `(2 * m + 1 | n)`. -/
theorem hasSuperdim_evenHeisenberg (F : Type*) [Field F] (m n : ℕ) :
    HasSuperdim F (evenHeisenbergGrading F m n) (2 * m + 1) n :=
  hasSuperdim_diagEvenHeisenberg F m n _

/-- When `1 ≤ m + n` and `∀ j, c j ≠ 0`, `[H_c(m, n), H_c(m, n)] = F ∙ diagEvenZ F`. -/
theorem derivedSubmodule_diagEvenHeisenberg {F : Type*} [Field F] {m n : ℕ} {c : Fin n → F}
    (hmn : 1 ≤ m + n) (hc : ∀ j : Fin n, c j ≠ 0) :
    LieSuperalgebra.derivedSubmodule (diagEvenHeisenbergGrading F m n c) =
      Submodule.span F {diagEvenZ F} := by
  refine le_antisymm ?_ ?_
  · rw [LieSuperalgebra.derivedSubmodule_le_iff]
    intro u v
    rw [diagEven_bracket_apply]
    refine Submodule.mem_span_singleton.mpr
      ⟨(∑ i : Fin m, (u.x₁ i * v.x₂ i - u.x₂ i * v.x₁ i)) + ∑ j : Fin n, c j * u.y j * v.y j, ?_⟩
    ext <;> simp [diagEvenZ]
  · rw [Submodule.span_singleton_le_iff_mem]
    rcases Nat.lt_or_ge 0 m with hm | hm
    · let i0 : Fin m := ⟨0, hm⟩
      have h := LieSuperalgebra.bracket_mem_derivedSubmodule (diagEvenHeisenbergGrading F m n c)
        (diagEvenX₁ F i0) (diagEvenX₂ F i0)
      rwa [diagEven_bracket_x₁_x₂, ite_eq_left rfl] at h
    · have hn : 0 < n := by omega
      let j0 : Fin n := ⟨0, hn⟩
      have hmem := LieSuperalgebra.bracket_mem_derivedSubmodule (diagEvenHeisenbergGrading F m n c)
        (diagEvenY F j0) (diagEvenY F j0)
      rw [diagEven_bracket_y_y, ite_eq_left rfl] at hmem
      have hz : (c j0)⁻¹ • (c j0 • (diagEvenZ F : DiagEvenHeisenberg F m n c)) = diagEvenZ F := by
        rw [smul_smul, inv_mul_cancel₀ (hc j0), one_smul]
      exact hz ▸ Submodule.smul_mem _ (c j0)⁻¹ hmem

/-- When `∀ j, c j ≠ 0`, the center of `DiagEvenHeisenberg F m n c` is `F ∙ diagEvenZ F`. -/
theorem centerSubmodule_diagEvenHeisenberg {F : Type*} [Field F] {m n : ℕ} {c : Fin n → F}
    (hc : ∀ j : Fin n, c j ≠ 0) :
    LieSuperalgebra.centerSubmodule (diagEvenHeisenbergGrading F m n c) =
      Submodule.span F {diagEvenZ F} := by
  refine le_antisymm ?_ ?_
  · intro u hu
    rw [LieSuperalgebra.mem_centerSubmodule_iff] at hu
    have hx₁ : u.x₁ = 0 := funext fun i ↦ by
      have h := congrArg DiagEvenHeisenberg.z (hu (diagEvenX₂ F i))
      simpa [diagEvenX₂, Pi.single_apply] using h
    have hx₂ : u.x₂ = 0 := funext fun i ↦ by
      have h := congrArg DiagEvenHeisenberg.z (hu (diagEvenX₁ F i))
      simpa [diagEvenX₁, Pi.single_apply] using h
    have hy : u.y = 0 := funext fun j ↦ by
      have h := congrArg DiagEvenHeisenberg.z (hu (diagEvenY F j))
      simp only [diagEven_bracket_apply, diagEvenY, diagEven_zero_z,
        Pi.zero_apply, mul_zero, sub_self, Finset.sum_const_zero, zero_add,
        Pi.single_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      exact (mul_eq_zero.mp h).resolve_left (hc j)
    refine Submodule.mem_span_singleton.mpr ⟨u.z, ?_⟩
    ext k <;> simp [diagEvenZ, hx₁, hx₂, hy]
  · rw [Submodule.span_singleton_le_iff_mem, LieSuperalgebra.mem_centerSubmodule_iff]
    intro v; exact diagEven_bracket_z_left F v

/-- Over any field `F`, `DiagEvenHeisenberg F m n c` is an even-center Heisenberg Lie superalgebra
whenever `1 ≤ m + n` and `∀ j, c j ≠ 0`. -/
theorem isEvenHeisenberg_diagEvenHeisenberg {F : Type*} [Field F] {m n : ℕ} {c : Fin n → F}
    (hmn : 1 ≤ m + n) (hc : ∀ j : Fin n, c j ≠ 0) :
    IsEvenHeisenberg F (diagEvenHeisenbergGrading F m n c) := by
  have hZ : LieSuperalgebra.centerSubmodule (diagEvenHeisenbergGrading F m n c) =
      Submodule.span F {(diagEvenZ F : DiagEvenHeisenberg F m n c)} :=
    centerSubmodule_diagEvenHeisenberg hc
  have hz0 : (diagEvenZ F : DiagEvenHeisenberg F m n c) ≠ 0 := fun h ↦
    one_ne_zero (congrArg DiagEvenHeisenberg.z h)
  have hHeis : IsHeisenberg F (diagEvenHeisenbergGrading F m n c) :=
    ⟨hZ.trans (derivedSubmodule_diagEvenHeisenberg hmn hc).symm,
      by rw [hZ, finrank_span_singleton hz0]⟩
  let _ := Superalgebra.decompositionSubGrading (diagEvenHeisenbergGrading F m n c)
    (LieSuperalgebra.isGradedSubmodule_centerSubmodule _)
  have heq0 :
      Superalgebra.subGrading (diagEvenHeisenbergGrading F m n c)
        (LieSuperalgebra.centerSubmodule (diagEvenHeisenbergGrading F m n c)) 0 = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    rw [hZ, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨r, rfl⟩
    exact Submodule.smul_mem _ r (diagEvenZ_mem_zero F)
  have heq1 :
      Superalgebra.subGrading (diagEvenHeisenbergGrading F m n c)
        (LieSuperalgebra.centerSubmodule (diagEvenHeisenbergGrading F m n c)) 1 = ⊥ := by
    rw [eq_bot_iff]; rintro ⟨x, hx⟩ hx1; rw [Submodule.mem_bot]; apply Subtype.ext
    rw [hZ, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨r, rfl⟩
    have hr := (mem_diagEvenHeisenbergGrading_one.mp hx1).2.2
    change r * 1 = 0 at hr; rw [mul_one] at hr; simp [hr]
  exact ⟨hHeis, by rw [heq0, finrank_top, hHeis.2], by rw [heq1, finrank_bot]⟩

/-- Over any field `F`, `EvenHeisenberg F m n` is an even-center Heisenberg Lie superalgebra
whenever `1 ≤ m + n`. -/
theorem isEvenHeisenberg_evenHeisenberg {F : Type*} [Field F] {m n : ℕ} (hmn : 1 ≤ m + n) :
    IsEvenHeisenberg F (evenHeisenbergGrading F m n) :=
  isEvenHeisenberg_diagEvenHeisenberg hmn fun _ ↦ one_ne_zero

/-- Explicit Lie superalgebra equivalence `H_c(m, n) / [H_c(m, n), H_c(m, n)] ≃ A(2 * m | n)` when
`1 ≤ m + n` and `∀ j, c j ≠ 0`. -/
noncomputable def abelianizationDiagEvenEquiv (F : Type*) [Field F] {m n : ℕ} {c : Fin n → F}
    (hmn : 1 ≤ m + n) (hc : ∀ j : Fin n, c j ≠ 0) :
    Equiv (abelianizationGrading (diagEvenHeisenbergGrading F m n c))
      (abelianModelGrading F (2 * m) n) := by
  let I := LieSuperalgebra.derivedSubmodule (diagEvenHeisenbergGrading F m n c)
  have hI_eq : I = Submodule.span F {(diagEvenZ F : DiagEvenHeisenberg F m n c)} :=
    derivedSubmodule_diagEvenHeisenberg hmn hc
  have hm2 : m + m = 2 * m := by omega
  let e2m : ((Fin m → F) × (Fin m → F)) ≃ₗ[F] (Fin (2 * m) → F) :=
    ((LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin m) F F).symm.trans
      (LinearEquiv.funCongrLeft F F finSumFinEquiv.symm)).trans
        (LinearEquiv.funCongrLeft F F (finCongr hm2.symm))
  let toAb : DiagEvenHeisenberg F m n c →ₗ[F] AbelianModel F (2 * m) n :=
    { toFun := fun u ↦ (e2m (u.x₁, u.x₂), u.y)
      map_add' := fun u v ↦ Prod.ext (map_add e2m (u.x₁, u.x₂) (v.x₁, v.x₂)) rfl
      map_smul' := fun r u ↦ Prod.ext (map_smul e2m r (u.x₁, u.x₂)) rfl }
  let toHom : Hom (diagEvenHeisenbergGrading F m n c) (abelianModelGrading F (2 * m) n) :=
    ⟨toAb, TauCeti.LinearMap.isHomogeneous_def.mpr fun i u hu ↦ by
      rw [add_zero]
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
      · exact (Superalgebra.mem_prodGrading_zero_iff F _ _).mpr
          (mem_diagEvenHeisenbergGrading_zero.mp hu)
      · have hu1 := mem_diagEvenHeisenbergGrading_one.mp hu
        refine (Superalgebra.mem_prodGrading_one_iff F _ _).mpr ?_
        change e2m (u.x₁, u.x₂) = 0
        rw [hu1.1, hu1.2.1, Prod.mk_zero_zero, map_zero],
     fun u v ↦ by
      rw [abelianModel_bracket_apply]
      change toAb (LieSuperalgebra.bracket (diagEvenHeisenbergGrading F m n c) u v) = 0
      rw [diagEven_bracket_apply]
      refine Prod.ext ?_ rfl
      change e2m (0, 0) = 0
      rw [Prod.mk_zero_zero, map_zero]⟩
  have hker_le : I ≤ toHom.ker := by
    rw [hI_eq, Submodule.span_singleton_le_iff_mem, Hom.mem_ker]
    change toAb (diagEvenZ F) = 0
    refine Prod.ext ?_ rfl
    change e2m (0, 0) = 0
    rw [Prod.mk_zero_zero, map_zero]
  let qHom : Hom (abelianizationGrading (diagEvenHeisenbergGrading F m n c))
      (abelianModelGrading F (2 * m) n) :=
    liftQHom (diagEvenHeisenbergGrading F m n c) (isGradedIdeal_derivedSubmodule _) toHom hker_le
  have hbij : Function.Bijective qHom := by
    constructor
    · intro q₁ q₂ hq
      have hq0 : qHom (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_self]
      suffices q₁ - q₂ = 0 by exact sub_eq_zero.mp this
      have hsub : ∀ q : Group.Abelianization (diagEvenHeisenbergGrading F m n c),
          qHom q = 0 → q = 0 := by
        intro q hqq
        induction q using Submodule.Quotient.induction_on with
        | _ u =>
          have hq' : toAb u = 0 := by
            have h0 := hqq
            change liftQHom (diagEvenHeisenbergGrading F m n c)
              (isGradedIdeal_derivedSubmodule _) toHom hker_le
                (mkQHom (diagEvenHeisenbergGrading F m n c)
                  (isGradedIdeal_derivedSubmodule _) u) = 0 at h0
            rwa [liftQHom_mkQHom] at h0
          have h1 : (u.x₁, u.x₂) = 0 := e2m.injective <| by
            have hfst : (toAb u).1 = 0 := congrArg Prod.fst hq'
            simpa [toAb] using hfst
          have hu1 : u.x₁ = 0 := congrArg Prod.fst h1
          have hu2 : u.x₂ = 0 := congrArg Prod.snd h1
          have huy : u.y = 0 := by
            have hsnd : (toAb u).2 = 0 := congrArg Prod.snd hq'
            simpa [toAb] using hsnd
          rw [Submodule.Quotient.mk_eq_zero]
          change u ∈ I; rw [hI_eq, Submodule.mem_span_singleton]
          refine ⟨u.z, ?_⟩
          ext <;> simp [diagEvenZ, hu1, hu2, huy]
      exact hsub (q₁ - q₂) hq0
    · rintro ⟨a, b⟩
      obtain ⟨p, hp⟩ := e2m.surjective a
      refine ⟨mkAbelianization _ ⟨p.1, p.2, 0, b⟩, ?_⟩
      change liftQHom (diagEvenHeisenbergGrading F m n c) (isGradedIdeal_derivedSubmodule _) toHom
        hker_le (mkQHom (diagEvenHeisenbergGrading F m n c) (isGradedIdeal_derivedSubmodule _)
          ⟨p.1, p.2, 0, b⟩) = (a, b)
      rw [liftQHom_mkQHom]
      exact Prod.ext hp rfl
  exact Equiv.ofBijective qHom hbij

end DiagEvenProperties

end DiagEvenModel

/-! ### Concrete odd-center Heisenberg Lie superalgebra `H_m` -/

section OddModel

/-- Carrier of the odd-center Heisenberg Lie superalgebra `H_m` of superdimension `(m | m + 1)`. -/
@[ext] structure OddHeisenberg (R : Type*) (m : ℕ) where
  /-- Even coordinates `x_1, ..., x_m` in `(H_m)₀`. -/
  x : Fin m → R
  /-- Odd coordinates `y_1, ..., y_m` in `(H_m)₁`. -/
  y : Fin m → R
  /-- Central odd coordinate `z` in `(H_m)₁`. -/
  z : R

section OddModule

variable {R : Type*} {m : ℕ}

instance [AddCommGroup R] : Zero (OddHeisenberg R m) := ⟨⟨0, 0, 0⟩⟩
instance [AddCommGroup R] : Add (OddHeisenberg R m) :=
  ⟨fun u v ↦ ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩⟩
instance [AddCommGroup R] : Neg (OddHeisenberg R m) := ⟨fun u ↦ ⟨-u.x, -u.y, -u.z⟩⟩
instance [AddCommGroup R] : Sub (OddHeisenberg R m) :=
  ⟨fun u v ↦ ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩⟩
instance [AddCommGroup R] : SMul ℕ (OddHeisenberg R m) :=
  ⟨fun k u ↦ ⟨k • u.x, k • u.y, k • u.z⟩⟩
instance [AddCommGroup R] : SMul ℤ (OddHeisenberg R m) :=
  ⟨fun k u ↦ ⟨k • u.x, k • u.y, k • u.z⟩⟩

@[simp, grind =] theorem odd_zero_x [AddCommGroup R] : (0 : OddHeisenberg R m).x = 0 := rfl
@[simp, grind =] theorem odd_zero_y [AddCommGroup R] : (0 : OddHeisenberg R m).y = 0 := rfl
@[simp, grind =] theorem odd_zero_z [AddCommGroup R] : (0 : OddHeisenberg R m).z = 0 := rfl
@[simp, grind =] theorem odd_add_x [AddCommGroup R] (u v : OddHeisenberg R m) :
    (u + v).x = u.x + v.x := rfl
@[simp, grind =] theorem odd_add_y [AddCommGroup R] (u v : OddHeisenberg R m) :
    (u + v).y = u.y + v.y := rfl
@[simp, grind =] theorem odd_add_z [AddCommGroup R] (u v : OddHeisenberg R m) :
    (u + v).z = u.z + v.z := rfl
@[simp, grind =] theorem odd_neg_x [AddCommGroup R] (u : OddHeisenberg R m) :
    (-u).x = -u.x := rfl
@[simp, grind =] theorem odd_neg_y [AddCommGroup R] (u : OddHeisenberg R m) :
    (-u).y = -u.y := rfl
@[simp, grind =] theorem odd_neg_z [AddCommGroup R] (u : OddHeisenberg R m) :
    (-u).z = -u.z := rfl
@[simp, grind =] theorem odd_sub_x [AddCommGroup R] (u v : OddHeisenberg R m) :
    (u - v).x = u.x - v.x := rfl
@[simp, grind =] theorem odd_sub_y [AddCommGroup R] (u v : OddHeisenberg R m) :
    (u - v).y = u.y - v.y := rfl
@[simp, grind =] theorem odd_sub_z [AddCommGroup R] (u v : OddHeisenberg R m) :
    (u - v).z = u.z - v.z := rfl
@[simp] theorem odd_nsmul_x [AddCommGroup R] (k : ℕ) (u : OddHeisenberg R m) :
    (k • u).x = k • u.x := rfl
@[simp] theorem odd_nsmul_y [AddCommGroup R] (k : ℕ) (u : OddHeisenberg R m) :
    (k • u).y = k • u.y := rfl
@[simp] theorem odd_nsmul_z [AddCommGroup R] (k : ℕ) (u : OddHeisenberg R m) :
    (k • u).z = k • u.z := rfl
@[simp] theorem odd_zsmul_x [AddCommGroup R] (k : ℤ) (u : OddHeisenberg R m) :
    (k • u).x = k • u.x := rfl
@[simp] theorem odd_zsmul_y [AddCommGroup R] (k : ℤ) (u : OddHeisenberg R m) :
    (k • u).y = k • u.y := rfl
@[simp] theorem odd_zsmul_z [AddCommGroup R] (k : ℤ) (u : OddHeisenberg R m) :
    (k • u).z = k • u.z := rfl

instance instAddCommGroupOdd [AddCommGroup R] : AddCommGroup (OddHeisenberg R m) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul k u := k • u
  nsmul_zero _ := by ext <;> simp
  nsmul_succ _ _ := by ext <;> simp [add_smul]
  zsmul k u := k • u
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' _ _ := by ext <;> simp [add_smul]
  zsmul_neg' _ _ := by ext <;> simp [Nat.succ_eq_add_one, add_smul]
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

instance instSMulOdd [Semiring R] : SMul R (OddHeisenberg R m) :=
  ⟨fun r u ↦ ⟨r • u.x, r • u.y, r • u.z⟩⟩

@[simp, grind =] theorem odd_smul_x [Semiring R] (r : R) (u : OddHeisenberg R m) :
    (r • u).x = r • u.x := rfl
@[simp, grind =] theorem odd_smul_y [Semiring R] (r : R) (u : OddHeisenberg R m) :
    (r • u).y = r • u.y := rfl
@[simp, grind =] theorem odd_smul_z [Semiring R] (r : R) (u : OddHeisenberg R m) :
    (r • u).z = r • u.z := rfl

instance instModuleOdd [Ring R] : Module R (OddHeisenberg R m) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

/-- Coordinate `R`-linear equivalence from `OddHeisenberg R m` to
`(Fin m → R) × (Fin m → R) × R`. -/
def oddLinearEquiv (R : Type*) [Ring R] (m : ℕ) :
    OddHeisenberg R m ≃ₗ[R] (Fin m → R) × (Fin m → R) × R where
  toFun u := (u.x, u.y, u.z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteDimensionalOdd (F : Type*) [Field F] (m : ℕ) :
    FiniteDimensional F (OddHeisenberg F m) :=
  (oddLinearEquiv F m).symm.finiteDimensional

/-- Canonical `ZMod 2`-grading on `OddHeisenberg R m`: degree `0` consists of `(x, 0, 0)` and degree
`1` consists of `(0, y, z)`. -/
def oddHeisenbergGrading (R : Type*) [CommRing R] (m : ℕ) (i : ZMod 2) :
    Submodule R (OddHeisenberg R m) :=
  if i = 0 then
    { carrier := {u | u.y = 0 ∧ u.z = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
        ⟨by change _ + _ = _; rw [ha1, hb1, add_zero],
         by change _ + _ = _; rw [ha2, hb2, add_zero]⟩
      smul_mem' := fun r _ ⟨ha1, ha2⟩ ↦
        ⟨by change r • _ = _; rw [ha1, smul_zero],
         by change r • _ = _; rw [ha2, smul_zero]⟩ }
  else
    { carrier := {u | u.x = 0}
      zero_mem' := rfl
      add_mem' := fun ha hb ↦ by change _ + _ = _; rw [ha, hb, add_zero]
      smul_mem' := fun r _ ha ↦ by change r • _ = _; rw [ha, smul_zero] }

theorem oddHeisenbergGrading_def (R : Type*) [CommRing R] (m : ℕ) (i : ZMod 2) :
    oddHeisenbergGrading R m i =
      if i = 0 then
        { carrier := {u | u.y = 0 ∧ u.z = 0}
          zero_mem' := ⟨rfl, rfl⟩
          add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
            ⟨by change _ + _ = _; rw [ha1, hb1, add_zero],
             by change _ + _ = _; rw [ha2, hb2, add_zero]⟩
          smul_mem' := fun r _ ⟨ha1, ha2⟩ ↦
            ⟨by change r • _ = _; rw [ha1, smul_zero],
             by change r • _ = _; rw [ha2, smul_zero]⟩ }
      else
        { carrier := {u | u.x = 0}
          zero_mem' := rfl
          add_mem' := fun ha hb ↦ by change _ + _ = _; rw [ha, hb, add_zero]
          smul_mem' := fun r _ ha ↦ by change r • _ = _; rw [ha, smul_zero] } := rfl

@[simp, grind =] theorem mem_oddHeisenbergGrading_zero [CommRing R] {u : OddHeisenberg R m} :
    u ∈ oddHeisenbergGrading R m 0 ↔ u.y = 0 ∧ u.z = 0 := Iff.rfl

@[simp, grind =] theorem mem_oddHeisenbergGrading_one [CommRing R] {u : OddHeisenberg R m} :
    u ∈ oddHeisenbergGrading R m 1 ↔ u.x = 0 := by simp [oddHeisenbergGrading]

instance instDecompositionOddHeisenberg (R : Type*) [CommRing R] (m : ℕ) :
    DirectSum.Decomposition (oddHeisenbergGrading R m) :=
  let p0 : OddHeisenberg R m →ₗ[R] ↥(oddHeisenbergGrading R m 0) :=
    { toFun := fun u ↦ ⟨⟨u.x, 0, 0⟩, ⟨rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }
  let p1 : OddHeisenberg R m →ₗ[R] ↥(oddHeisenbergGrading R m 1) :=
    { toFun := fun u ↦ ⟨⟨0, u.y, u.z⟩, mem_oddHeisenbergGrading_one.mpr rfl⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }
  DirectSum.Decomposition.ofLinearMap (oddHeisenbergGrading R m)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(oddHeisenbergGrading R m i)) 0).comp p0 +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(oddHeisenbergGrading R m i)) 1).comp p1)
    (LinearMap.ext fun u ↦ by
      simp only [p0, p1, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      ext <;> simp)
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
      · have hv0 : v.1.y = 0 ∧ v.1.z = 0 := mem_oddHeisenbergGrading_zero.mp v.2
        rw [show p0 v.1 = v from Subtype.ext (OddHeisenberg.ext rfl hv0.1.symm hv0.2.symm),
          show p1 v.1 = 0 from Subtype.ext (OddHeisenberg.ext rfl hv0.1 hv0.2),
          map_zero, add_zero]
      · have hv1 : v.1.x = 0 := mem_oddHeisenbergGrading_one.mp v.2
        rw [show p0 v.1 = 0 from Subtype.ext (OddHeisenberg.ext hv1 rfl rfl),
          show p1 v.1 = v from Subtype.ext (OddHeisenberg.ext hv1.symm rfl rfl),
          map_zero, zero_add])

end OddModule

section OddGenerators

variable (R : Type*) [CommRing R] {m : ℕ}

/-- Even basis generator `x_j` (`j < m`) of `OddHeisenberg R m`. -/
def oddX (j : Fin m) : OddHeisenberg R m := ⟨Pi.single j 1, 0, 0⟩
/-- Odd basis generator `y_j` (`j < m`) of `OddHeisenberg R m`. -/
def oddY (j : Fin m) : OddHeisenberg R m := ⟨0, Pi.single j 1, 0⟩
/-- Central odd basis generator `z` of `OddHeisenberg R m`. -/
def oddZ : OddHeisenberg R m := ⟨0, 0, 1⟩

theorem oddX_mem_zero (j : Fin m) :
    (oddX R j : OddHeisenberg R m) ∈ oddHeisenbergGrading R m 0 := ⟨rfl, rfl⟩
theorem oddY_mem_one (j : Fin m) :
    (oddY R j : OddHeisenberg R m) ∈ oddHeisenbergGrading R m 1 :=
  mem_oddHeisenbergGrading_one.mpr rfl
theorem oddZ_mem_one :
    (oddZ R : OddHeisenberg R m) ∈ oddHeisenbergGrading R m 1 :=
  mem_oddHeisenbergGrading_one.mpr rfl

private lemma odd_fin_sum_smul_eval {R' : Type*} [CommRing R'] {m' k : ℕ}
    (f : Fin k → R') (g : Fin k → OddHeisenberg R' m') :
    (∑ i : Fin k, f i • g i).x = ∑ i : Fin k, f i • (g i).x ∧
    (∑ i : Fin k, f i • g i).y = ∑ i : Fin k, f i • (g i).y ∧
    (∑ i : Fin k, f i • g i).z = ∑ i : Fin k, f i • (g i).z := by
  refine ⟨?_, ?_, ?_⟩
  · induction k with
    | zero => simp
    | succ k ih =>
      simp only [Fin.sum_univ_succ, odd_add_x, odd_smul_x]
      exact congrArg (f 0 • (g 0).x + ·) (ih (fun i ↦ f i.succ) (fun i ↦ g i.succ))
  · induction k with
    | zero => simp
    | succ k ih =>
      simp only [Fin.sum_univ_succ, odd_add_y, odd_smul_y]
      exact congrArg (f 0 • (g 0).y + ·) (ih (fun i ↦ f i.succ) (fun i ↦ g i.succ))
  · induction k with
    | zero => simp
    | succ k ih =>
      simp only [Fin.sum_univ_succ, odd_add_z, odd_smul_z]
      exact congrArg (f 0 • (g 0).z + ·) (ih (fun i ↦ f i.succ) (fun i ↦ g i.succ))

/-- Basis expansion of any element of `OddHeisenberg R m` along `oddX`, `oddY`, and `oddZ`. -/
theorem odd_decomp (u : OddHeisenberg R m) :
    u = (∑ j : Fin m, u.x j • oddX R j) + (∑ j : Fin m, u.y j • oddY R j) + u.z • oddZ R := by
  have h1 := odd_fin_sum_smul_eval u.x (fun j ↦ (oddX R j : OddHeisenberg R m))
  have h2 := odd_fin_sum_smul_eval u.y (fun j ↦ (oddY R j : OddHeisenberg R m))
  ext k
  · rw [odd_add_x, odd_add_x, odd_smul_x, h1.1, h2.1]
    simp only [oddX, oddY, oddZ, smul_zero, Finset.sum_const_zero, add_zero, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  · rw [odd_add_y, odd_add_y, odd_smul_y, h1.2.1, h2.2.1]
    simp only [oddX, oddY, oddZ, smul_zero, Finset.sum_const_zero, zero_add, add_zero,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · rw [odd_add_z, odd_add_z, odd_smul_z, h1.2.2, h2.2.2]
    simp [oddX, oddY, oddZ]

/-- `R`-bilinear superbracket map on `OddHeisenberg R m`. -/
def oddBracketMap :
    OddHeisenberg R m →ₗ[R] OddHeisenberg R m →ₗ[R] OddHeisenberg R m :=
  LinearMap.mk₂ R
    (fun u v ↦ ⟨0, 0, ∑ j : Fin m, (u.x j * v.y j - v.x j * u.y j)⟩)
    (fun u₁ u₂ v ↦ by
      ext <;> simp only [odd_add_x, odd_add_y, odd_add_z, add_zero]
      · simp only [Pi.add_apply, add_mul, mul_add, sub_eq_add_neg, neg_add,
          Finset.sum_add_distrib]; ring)
    (fun r u v ↦ by
      ext
      · simp
      · simp
      · simp only [odd_smul_x, odd_smul_y, odd_smul_z, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun u v₁ v₂ ↦ by
      ext <;> simp only [odd_add_x, odd_add_y, odd_add_z, add_zero]
      · simp only [Pi.add_apply, mul_add, add_mul, sub_eq_add_neg, neg_add,
          Finset.sum_add_distrib]; ring)
    (fun r u v ↦ by
      ext
      · simp
      · simp
      · simp only [odd_smul_x, odd_smul_y, odd_smul_z, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Canonical `LieSuperalgebra` structure on `OddHeisenberg R m`. -/
instance instLieSuperalgebraOddHeisenberg : LieSuperalgebra R (oddHeisenbergGrading R m) where
  bracket := oddBracketMap R
  bracket_mem_grading := fun {i j u v} hu hv ↦ by
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · have hu0 : u.y = 0 ∧ u.z = 0 := mem_oddHeisenbergGrading_zero.mp hu
      have hv0 : v.y = 0 ∧ v.z = 0 := mem_oddHeisenbergGrading_zero.mp hv
      rw [zero_add]
      refine mem_oddHeisenbergGrading_zero.mpr ⟨rfl, ?_⟩
      simp [oddBracketMap, hu0.1, hv0.1]
    · rw [zero_add]; exact mem_oddHeisenbergGrading_one.mpr rfl
    · rw [add_zero]; exact mem_oddHeisenbergGrading_one.mpr rfl
    · have hu1 : u.x = 0 := mem_oddHeisenbergGrading_one.mp hu
      have hv1 : v.x = 0 := mem_oddHeisenbergGrading_one.mp hv
      rw [show (1 : ZMod 2) + 1 = 0 by decide]
      refine mem_oddHeisenbergGrading_zero.mpr ⟨rfl, ?_⟩
      simp [oddBracketMap, hu1, hv1]
  bracket_skew := fun {i j u v} hu hv ↦ by
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · have hu0 : u.y = 0 ∧ u.z = 0 := mem_oddHeisenbergGrading_zero.mp hu
      have hv0 : v.y = 0 ∧ v.z = 0 := mem_oddHeisenbergGrading_zero.mp hv
      rw [Superalgebra.koszulSign_zero_left, one_smul]
      ext <;> simp [oddBracketMap, hu0.1, hv0.1]
    · rw [Superalgebra.koszulSign_zero_left, one_smul]
      ext
      · simp [oddBracketMap]
      · simp [oddBracketMap]
      · simp only [oddBracketMap, LinearMap.mk₂_apply, odd_neg_z, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Superalgebra.koszulSign_zero_right, one_smul]
      ext
      · simp [oddBracketMap]
      · simp [oddBracketMap]
      · simp only [oddBracketMap, LinearMap.mk₂_apply, odd_neg_z, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    · have hu1 : u.x = 0 := mem_oddHeisenbergGrading_one.mp hu
      have hv1 : v.x = 0 := mem_oddHeisenbergGrading_one.mp hv
      rw [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]
      ext <;> simp [oddBracketMap, hu1, hv1]
  bracket_jacobi := fun {i j u v} w _ _ ↦ by
    have h0 : ∀ a b : OddHeisenberg R m,
        oddBracketMap R a (oddBracketMap R b w) = 0 := by
      intro _ _; ext <;> simp [oddBracketMap]
    have h1 : ∀ a b : OddHeisenberg R m,
        oddBracketMap R (oddBracketMap R a b) w = 0 := by
      intro _ _; ext <;> simp [oddBracketMap]
    rw [h0 u v, h1 u v, h0 v u, smul_zero, add_zero]

@[simp, grind =] theorem odd_bracket_apply (u v : OddHeisenberg R m) :
    LieSuperalgebra.bracket (oddHeisenbergGrading R m) u v =
      ⟨0, 0, ∑ j : Fin m, (u.x j * v.y j - v.x j * u.y j)⟩ := rfl

@[grind =] theorem odd_bracket_x_y (i j : Fin m) :
    LieSuperalgebra.bracket (oddHeisenbergGrading R m)
      (oddX R i : OddHeisenberg R m) (oddY R j) =
      if i = j then oddZ R else 0 := by
  split_ifs with hij
  · subst hij; ext <;> simp [oddX, oddY, oddZ, Pi.single_apply]
  · ext
    · simp [oddX, oddY]
    · simp [oddX, oddY]
    · simp only [odd_bracket_apply, oddX, oddY, Pi.zero_apply, sub_zero, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, odd_zero_z]
      rw [ite_eq_right_iff]; intro hji; exact False.elim (hij hji.symm)

@[grind =] theorem odd_bracket_y_x (j i : Fin m) :
    LieSuperalgebra.bracket (oddHeisenbergGrading R m)
      (oddY R j : OddHeisenberg R m) (oddX R i) =
      if i = j then -oddZ R else 0 := by
  split_ifs with hij
  · subst hij; ext <;> simp [oddX, oddY, oddZ, Pi.single_apply]
  · ext
    · simp [oddX, oddY]
    · simp [oddX, oddY]
    · simp only [odd_bracket_apply, oddX, oddY, Pi.zero_apply, zero_sub, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        odd_zero_z, neg_eq_zero]
      rw [ite_eq_right_iff]; intro hji; exact False.elim (hij hji.symm)

@[grind =] theorem odd_bracket_x_x (i j : Fin m) :
    LieSuperalgebra.bracket (oddHeisenbergGrading R m)
      (oddX R i : OddHeisenberg R m) (oddX R j) = 0 := by
  ext <;> simp [oddX]

@[grind =] theorem odd_bracket_y_y (i j : Fin m) :
    LieSuperalgebra.bracket (oddHeisenbergGrading R m)
      (oddY R i : OddHeisenberg R m) (oddY R j) = 0 := by
  ext <;> simp [oddY]

@[grind =] theorem odd_bracket_z_left (u : OddHeisenberg R m) :
    LieSuperalgebra.bracket (oddHeisenbergGrading R m) (oddZ R) u = 0 := by
  ext <;> simp [oddZ]

@[grind =] theorem odd_bracket_z_right (u : OddHeisenberg R m) :
    LieSuperalgebra.bracket (oddHeisenbergGrading R m) u (oddZ R) = 0 := by
  ext <;> simp [oddZ]

end OddGenerators

section OddProperties

private def oddZeroPieceEquiv (R : Type*) [CommRing R] (m : ℕ) :
    ↥(oddHeisenbergGrading R m 0) ≃ₗ[R] (Fin m → R) where
  toFun u := u.1.x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨⟨p, 0, 0⟩, ⟨rfl, rfl⟩⟩
  left_inv u := Subtype.ext <| by
    have h := mem_oddHeisenbergGrading_zero.mp u.2
    ext <;> simp [h.1, h.2]
  right_inv _ := rfl

private def oddOnePieceEquiv (R : Type*) [CommRing R] (m : ℕ) :
    ↥(oddHeisenbergGrading R m 1) ≃ₗ[R] (Fin m → R) × R where
  toFun u := (u.1.y, u.1.z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨⟨0, p.1, p.2⟩, mem_oddHeisenbergGrading_one.mpr rfl⟩
  left_inv u := Subtype.ext <| by
    have h := mem_oddHeisenbergGrading_one.mp u.2
    ext <;> simp [h]
  right_inv _ := rfl

/-- Over any field `F`, `OddHeisenberg F m` has superdimension `(m | m + 1)`. -/
theorem hasSuperdim_oddHeisenberg (F : Type*) [Field F] (m : ℕ) :
    HasSuperdim F (oddHeisenbergGrading F m) m (m + 1) := by
  refine ⟨?_, ?_⟩
  · rw [(oddZeroPieceEquiv F m).finrank_eq, Module.finrank_fin_fun]
  · rw [(oddOnePieceEquiv F m).finrank_eq, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_self]

/-- When `1 ≤ m`, the derived submodule of `OddHeisenberg F m` is `F ∙ oddZ F`. -/
theorem derivedSubmodule_oddHeisenberg {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m) :
    LieSuperalgebra.derivedSubmodule (oddHeisenbergGrading F m) = Submodule.span F {oddZ F} := by
  refine le_antisymm ?_ ?_
  · rw [LieSuperalgebra.derivedSubmodule_le_iff]
    intro u v
    rw [odd_bracket_apply]
    refine Submodule.mem_span_singleton.mpr ⟨∑ j : Fin m, (u.x j * v.y j - v.x j * u.y j), ?_⟩
    ext <;> simp [oddZ]
  · rw [Submodule.span_singleton_le_iff_mem]
    let j0 : Fin m := ⟨0, hm⟩
    have h := LieSuperalgebra.bracket_mem_derivedSubmodule (oddHeisenbergGrading F m)
      (oddX F j0) (oddY F j0)
    rwa [odd_bracket_x_y, ite_eq_left rfl] at h

/-- Over any field `F`, the center of `OddHeisenberg F m` is `F ∙ oddZ F`. -/
theorem centerSubmodule_oddHeisenberg {F : Type*} [Field F] {m : ℕ} :
    LieSuperalgebra.centerSubmodule (oddHeisenbergGrading F m) = Submodule.span F {oddZ F} := by
  refine le_antisymm ?_ ?_
  · intro u hu
    rw [LieSuperalgebra.mem_centerSubmodule_iff] at hu
    have hx : u.x = 0 := funext fun j ↦ by
      have h := congrArg OddHeisenberg.z (hu (oddY F j))
      simpa [oddY, Pi.single_apply] using h
    have hy : u.y = 0 := funext fun j ↦ by
      have h := congrArg OddHeisenberg.z (hu (oddX F j))
      simpa [oddX, Pi.single_apply] using h
    refine Submodule.mem_span_singleton.mpr ⟨u.z, ?_⟩
    ext <;> simp [oddZ, hx, hy]
  · rw [Submodule.span_singleton_le_iff_mem, LieSuperalgebra.mem_centerSubmodule_iff]
    intro v; exact odd_bracket_z_left F v

/-- Over any field `F`, `OddHeisenberg F m` is an odd-center Heisenberg Lie superalgebra whenever
`1 ≤ m`. -/
theorem isOddHeisenberg_oddHeisenberg {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m) :
    IsOddHeisenberg F (oddHeisenbergGrading F m) := by
  have hZ : LieSuperalgebra.centerSubmodule (oddHeisenbergGrading F m) =
      Submodule.span F {(oddZ F : OddHeisenberg F m)} := centerSubmodule_oddHeisenberg
  have hz0 : (oddZ F : OddHeisenberg F m) ≠ 0 := fun h ↦ one_ne_zero (congrArg OddHeisenberg.z h)
  have hHeis : IsHeisenberg F (oddHeisenbergGrading F m) :=
    ⟨hZ.trans (derivedSubmodule_oddHeisenberg hm).symm, by rw [hZ, finrank_span_singleton hz0]⟩
  let _ := Superalgebra.decompositionSubGrading (oddHeisenbergGrading F m)
    (LieSuperalgebra.isGradedSubmodule_centerSubmodule _)
  have heq0 :
      Superalgebra.subGrading (oddHeisenbergGrading F m)
        (LieSuperalgebra.centerSubmodule (oddHeisenbergGrading F m)) 0 = ⊥ := by
    rw [eq_bot_iff]; rintro ⟨x, hx⟩ hx0; rw [Submodule.mem_bot]; apply Subtype.ext
    rw [hZ, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨r, rfl⟩
    have hr := (mem_oddHeisenbergGrading_zero.mp hx0).2
    change r * 1 = 0 at hr; rw [mul_one] at hr; simp [hr]
  have heq1 :
      Superalgebra.subGrading (oddHeisenbergGrading F m)
        (LieSuperalgebra.centerSubmodule (oddHeisenbergGrading F m)) 1 = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    rw [hZ, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨r, rfl⟩
    exact Submodule.smul_mem _ r (oddZ_mem_one F)
  exact ⟨hHeis, by rw [heq0, finrank_bot], by rw [heq1, finrank_top, hHeis.2]⟩

/-- Explicit Lie superalgebra equivalence `H_m / [H_m, H_m] ≃ A(m | m)` when `1 ≤ m`. -/
noncomputable def abelianizationOddEquiv (F : Type*) [Field F] {m : ℕ} (hm : 1 ≤ m) :
    Equiv (abelianizationGrading (oddHeisenbergGrading F m)) (abelianModelGrading F m m) := by
  let I := LieSuperalgebra.derivedSubmodule (oddHeisenbergGrading F m)
  have hI_eq : I = Submodule.span F {(oddZ F : OddHeisenberg F m)} :=
    derivedSubmodule_oddHeisenberg hm
  let toAb : OddHeisenberg F m →ₗ[F] AbelianModel F m m :=
    { toFun := fun u ↦ (u.x, u.y)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let toHom : Hom (oddHeisenbergGrading F m) (abelianModelGrading F m m) :=
    ⟨toAb, TauCeti.LinearMap.isHomogeneous_def.mpr fun i u hu ↦ by
      rw [add_zero]
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
      · exact (Superalgebra.mem_prodGrading_zero_iff F _ _).mpr
          (mem_oddHeisenbergGrading_zero.mp hu).1
      · exact (Superalgebra.mem_prodGrading_one_iff F _ _).mpr
          (mem_oddHeisenbergGrading_one.mp hu),
     fun u v ↦ by
      rw [abelianModel_bracket_apply]
      change toAb ⟨0, 0, _⟩ = 0
      rfl⟩
  have hker_le : I ≤ toHom.ker := by
    rw [hI_eq, Submodule.span_singleton_le_iff_mem, Hom.mem_ker]
    change toAb (oddZ F) = 0
    rfl
  let qHom : Hom (abelianizationGrading (oddHeisenbergGrading F m)) (abelianModelGrading F m m) :=
    liftQHom (oddHeisenbergGrading F m) (isGradedIdeal_derivedSubmodule _) toHom hker_le
  have hbij : Function.Bijective qHom := by
    constructor
    · intro q₁ q₂ hq
      have hq0 : qHom (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_self]
      suffices q₁ - q₂ = 0 by exact sub_eq_zero.mp this
      have hsub : ∀ q : Group.Abelianization (oddHeisenbergGrading F m), qHom q = 0 → q = 0 := by
        intro q hqq
        induction q using Submodule.Quotient.induction_on with
        | _ u =>
          have hq' : toAb u = 0 := by
            have h0 := hqq
            change liftQHom (oddHeisenbergGrading F m) (isGradedIdeal_derivedSubmodule _)
              toHom hker_le (mkQHom (oddHeisenbergGrading F m)
                (isGradedIdeal_derivedSubmodule _) u) = 0 at h0
            rwa [liftQHom_mkQHom] at h0
          have hux : u.x = 0 := by
            have hfst : (toAb u).1 = 0 := congrArg Prod.fst hq'
            simpa [toAb] using hfst
          have huy : u.y = 0 := by
            have hsnd : (toAb u).2 = 0 := congrArg Prod.snd hq'
            simpa [toAb] using hsnd
          rw [Submodule.Quotient.mk_eq_zero]
          change u ∈ I; rw [hI_eq, Submodule.mem_span_singleton]
          refine ⟨u.z, ?_⟩
          ext <;> simp [oddZ, hux, huy]
      exact hsub (q₁ - q₂) hq0
    · rintro ⟨a, b⟩
      refine ⟨mkAbelianization _ ⟨a, b, 0⟩, ?_⟩
      change liftQHom (oddHeisenbergGrading F m) (isGradedIdeal_derivedSubmodule _) toHom hker_le
        (mkQHom (oddHeisenbergGrading F m) (isGradedIdeal_derivedSubmodule _) ⟨a, b, 0⟩) = (a, b)
      rw [liftQHom_mkQHom]
      rfl
  exact Equiv.ofBijective qHom hbij

end OddProperties

end OddModel

end Papers.arxiv_2209_09514
