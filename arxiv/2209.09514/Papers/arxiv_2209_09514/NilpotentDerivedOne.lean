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

public import Papers.arxiv_2209_09514.HeisenbergClassification

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Splitting of Nilpotent Lie Superalgebras with 1-Dimensional Derived Subalgebra

This module proves the direct-product splitting of finite-dimensional nilpotent Lie superalgebras
with `1`-dimensional derived subalgebra (`[L, L] ⊆ Z(L)`) into a Heisenberg factor and an abelian
complement, and combines it with `HeisenbergClassification` to obtain normal-form decompositions
from Padhan, Hasan, and Pradhan, *On the dimension of non-abelian tensor square of Lie
superalgebras* (`arXiv:2209.09514v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_09514.nilpotent_derived_one_prod_splitting`: any finite-dimensional
  nilpotent Lie superalgebra `(L, ℒ)` with `dim [L, L] = 1` splits as `H × A` with `H` a
  Heisenberg Lie superalgebra and `A` abelian.
- `Papers.arxiv_2209_09514.nilpotent_derived_even_one_decomp`: when `2 ≠ 0` and
  `dim [L, L] = (1 | 0)`, `L` splits as `DiagEvenHeisenberg F m n c × AbelianModel F r s` with
  `1 ≤ m + n` and `c : Fin n → Fˣ`.
- `Papers.arxiv_2209_09514.nilpotent_derived_even_one_decomp_algClosed`: over an algebraically
  closed field with `2 ≠ 0`, `L ≃ EvenHeisenberg F m n × AbelianModel F r s`.
- `Papers.arxiv_2209_09514.nilpotent_derived_odd_one_decomp`: over any field, when
  `dim [L, L] = (0 | 1)`, `L ≃ OddHeisenberg F m × AbelianModel F r s` for some `m ≥ 1`.

## Source correspondence

- Section 4, lines 622 and 649 (`[SN2018b, Proposition 3.4]`) of
  `main.tex` (`arXiv:2209.09514v1`).
-/

@[expose] public section

namespace Papers.arxiv_2209_09514

section NilpotentSplitting

private lemma bracket_mem_center_right {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (x : L) {z : L} (hz : z ∈ LieSuperalgebra.centerSubmodule ℒ) :
    LieSuperalgebra.bracket ℒ x z = 0 := by
  rw [← Superalgebra.proj_zero_add_proj_one ℒ x, ← Superalgebra.proj_zero_add_proj_one ℒ z]
  have hmem : ∀ i : ZMod 2, Superalgebra.proj ℒ i z ∈ LieSuperalgebra.centerSubmodule ℒ :=
    fun i ↦ (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ) i z hz
  have hpiece : ∀ i j : ZMod 2,
      LieSuperalgebra.bracket ℒ (Superalgebra.proj ℒ i x) (Superalgebra.proj ℒ j z) = 0 := by
    intro i j
    rw [LieSuperalgebra.bracket_skew (Superalgebra.proj_mem ℒ i x) (Superalgebra.proj_mem ℒ j z),
      (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp (hmem j) (Superalgebra.proj ℒ i x),
      smul_zero, neg_zero]
  simp only [map_add, LinearMap.add_apply, hpiece, add_zero]

private def equivProdCongr {R L₁ L₂ M₁ M₂ : Type*} [CommRing R] [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
    {ℳ₁ : ZMod 2 → Submodule R M₁} {ℳ₂ : ZMod 2 → Submodule R M₂}
    [DirectSum.Decomposition ℒ₁] [LieSuperalgebra R ℒ₁]
    [DirectSum.Decomposition ℒ₂] [LieSuperalgebra R ℒ₂]
    [DirectSum.Decomposition ℳ₁] [LieSuperalgebra R ℳ₁]
    [DirectSum.Decomposition ℳ₂] [LieSuperalgebra R ℳ₂]
    (e₁ : Equiv ℒ₁ ℳ₁) (e₂ : Equiv ℒ₂ ℳ₂) :
    Equiv (prodSuperGrading ℒ₁ ℒ₂) (prodSuperGrading ℳ₁ ℳ₂) where
  toLinearEquiv := e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv
  isHomogeneous_zero := TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    rw [add_zero]; exact ⟨e₁.map_mem hx.1, e₂.map_mem hx.2⟩
  map_bracket' x y := Prod.ext (e₁.map_bracket x.1 y.1) (e₂.map_bracket x.2 y.2)

/-- Let `(L, ℒ)` be a finite-dimensional nilpotent Lie superalgebra over `F` with
`dim [L, L] = 1`. There exist a graded ideal `H` which is a Heisenberg Lie superalgebra and a
graded abelian ideal `A` such that `L ≃ H × A`. -/
theorem nilpotent_derived_one_prod_splitting {F L : Type*} [Field F]
    [AddCommGroup L] [Module F L]
    (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hNil : IsNilpotent ℒ) (hDer1 : Module.finrank F ↥(LieSuperalgebra.derivedSubmodule ℒ) = 1) :
    ∃ (H : Submodule F L) (hH : IsGradedIdeal ℒ H)
      (A : Submodule F L) (hA : IsGradedIdeal ℒ A),
      (let _ := Superalgebra.decompositionSubGrading ℒ hH.1
       let _ := LieSuperalgebra.subalgebra ℒ hH.1 (fun x hx y _ ↦ hH.2 x hx y)
       IsHeisenberg F (Superalgebra.subGrading ℒ H)) ∧
      (let _ := Superalgebra.decompositionSubGrading ℒ hA.1
       let _ := LieSuperalgebra.subalgebra ℒ hA.1 (fun x hx y _ ↦ hA.2 x hx y)
       IsAbelian (Superalgebra.subGrading ℒ A)) ∧
      (let _ := Superalgebra.decompositionSubGrading ℒ hH.1
       let _ := LieSuperalgebra.subalgebra ℒ hH.1 (fun x hx y _ ↦ hH.2 x hx y)
       let _ := Superalgebra.decompositionSubGrading ℒ hA.1
       let _ := LieSuperalgebra.subalgebra ℒ hA.1 (fun x hx y _ ↦ hA.2 x hx y)
       Nonempty (Equiv ℒ
         (prodSuperGrading (Superalgebra.subGrading ℒ H) (Superalgebra.subGrading ℒ A)))) := by
  let D := LieSuperalgebra.derivedSubmodule ℒ
  let Z := LieSuperalgebra.centerSubmodule ℒ
  have hDZ : D ≤ Z := derivedSubmodule_le_center_of_finrank_eq_one ℒ hNil hDer1
  let Z0 : Submodule F ↥(ℒ 0) :=
    { carrier := {x | x.1 ∈ Z}, zero_mem' := Z.zero_mem,
      add_mem' := fun hx hy ↦ Z.add_mem hx hy, smul_mem' := fun r _ hx ↦ Z.smul_mem r hx }
  let D0 : Submodule F ↥(ℒ 0) :=
    { carrier := {x | x.1 ∈ D}, zero_mem' := D.zero_mem,
      add_mem' := fun hx hy ↦ D.add_mem hx hy, smul_mem' := fun r _ hx ↦ D.smul_mem r hx }
  let Z1 : Submodule F ↥(ℒ 1) :=
    { carrier := {x | x.1 ∈ Z}, zero_mem' := Z.zero_mem,
      add_mem' := fun hx hy ↦ Z.add_mem hx hy, smul_mem' := fun r _ hx ↦ Z.smul_mem r hx }
  let D1 : Submodule F ↥(ℒ 1) :=
    { carrier := {x | x.1 ∈ D}, zero_mem' := D.zero_mem,
      add_mem' := fun hx hy ↦ D.add_mem hx hy, smul_mem' := fun r _ hx ↦ D.smul_mem r hx }
  have hD0Z0 : D0 ≤ Z0 := fun _ hx ↦ hDZ hx
  have hD1Z1 : D1 ≤ Z1 := fun _ hx ↦ hDZ hx
  obtain ⟨A0, hA0_compl⟩ := Submodule.exists_isCompl (D0.comap Z0.subtype : Submodule F ↥Z0)
  obtain ⟨A1, hA1_compl⟩ := Submodule.exists_isCompl (D1.comap Z1.subtype : Submodule F ↥Z1)
  obtain ⟨V0, hV0_compl⟩ := Submodule.exists_isCompl Z0
  obtain ⟨V1, hV1_compl⟩ := Submodule.exists_isCompl Z1
  let A_0 : Submodule F ↥(ℒ 0) := A0.map Z0.subtype
  let A_1 : Submodule F ↥(ℒ 1) := A1.map Z1.subtype
  let H_0 : Submodule F ↥(ℒ 0) := D0 ⊔ V0
  let H_1 : Submodule F ↥(ℒ 1) := D1 ⊔ V1
  let H : Submodule F L := H_0.map (ℒ 0).subtype ⊔ H_1.map (ℒ 1).subtype
  let A : Submodule F L := A_0.map (ℒ 0).subtype ⊔ A_1.map (ℒ 1).subtype
  have hH_graded : Superalgebra.IsGradedSubmodule ℒ H := by
    intro i x hx
    rcases Submodule.mem_sup.mp hx with ⟨x0, hx0, x1, hx1, rfl⟩
    rcases Submodule.mem_map.mp hx0 with ⟨⟨x0', hx0'⟩, hx0H, rfl⟩
    rcases Submodule.mem_map.mp hx1 with ⟨⟨x1', hx1'⟩, hx1H, rfl⟩
    change Superalgebra.proj ℒ i (x0' + x1') ∈ H
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
    · rw [map_add, Superalgebra.proj_of_mem_same ℒ hx0',
        Superalgebra.proj_of_mem_ne ℒ hx1' (by decide), add_zero]
      exact Submodule.mem_sup_left ⟨⟨x0', hx0'⟩, hx0H, rfl⟩
    · rw [map_add, Superalgebra.proj_of_mem_ne ℒ hx0' (by decide),
        Superalgebra.proj_of_mem_same ℒ hx1', zero_add]
      exact Submodule.mem_sup_right ⟨⟨x1', hx1'⟩, hx1H, rfl⟩
  have hA_graded : Superalgebra.IsGradedSubmodule ℒ A := by
    intro i x hx
    rcases Submodule.mem_sup.mp hx with ⟨x0, hx0, x1, hx1, rfl⟩
    rcases Submodule.mem_map.mp hx0 with ⟨⟨x0', hx0'⟩, hx0A, rfl⟩
    rcases Submodule.mem_map.mp hx1 with ⟨⟨x1', hx1'⟩, hx1A, rfl⟩
    change Superalgebra.proj ℒ i (x0' + x1') ∈ A
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
    · rw [map_add, Superalgebra.proj_of_mem_same ℒ hx0',
        Superalgebra.proj_of_mem_ne ℒ hx1' (by decide), add_zero]
      exact Submodule.mem_sup_left ⟨⟨x0', hx0'⟩, hx0A, rfl⟩
    · rw [map_add, Superalgebra.proj_of_mem_ne ℒ hx0' (by decide),
        Superalgebra.proj_of_mem_same ℒ hx1', zero_add]
      exact Submodule.mem_sup_right ⟨⟨x1', hx1'⟩, hx1A, rfl⟩
  have hD_le_H : D ≤ H := by
    intro d hd
    have hd0 : (⟨Superalgebra.proj ℒ 0 d, Superalgebra.proj_mem ℒ 0 d⟩ : ↥(ℒ 0)) ∈ D0 :=
      (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ) 0 d hd
    have hd1 : (⟨Superalgebra.proj ℒ 1 d, Superalgebra.proj_mem ℒ 1 d⟩ : ↥(ℒ 1)) ∈ D1 :=
      (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ) 1 d hd
    rw [← Superalgebra.proj_zero_add_proj_one ℒ d]
    exact Submodule.add_mem_sup
      ⟨⟨_, Superalgebra.proj_mem ℒ 0 d⟩, Submodule.mem_sup_left hd0, rfl⟩
      ⟨⟨_, Superalgebra.proj_mem ℒ 1 d⟩, Submodule.mem_sup_left hd1, rfl⟩
  have hA_le_Z : A ≤ Z := by
    intro a ha
    rcases Submodule.mem_sup.mp ha with ⟨a0, ha0, a1, ha1, rfl⟩
    rcases Submodule.mem_map.mp ha0 with ⟨_, ⟨y0, _, rfl⟩, rfl⟩
    rcases Submodule.mem_map.mp ha1 with ⟨_, ⟨y1, _, rfl⟩, rfl⟩
    exact Z.add_mem y0.2 y1.2
  have hH_ideal : IsGradedIdeal ℒ H := ⟨hH_graded, fun x _ y ↦
    hD_le_H (LieSuperalgebra.bracket_mem_derivedSubmodule ℒ x y)⟩
  have hA_ideal : IsGradedIdeal ℒ A := ⟨hA_graded, fun x hx y ↦ by
    rw [(LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp (hA_le_Z hx) y]; exact A.zero_mem⟩
  have hpiece_disj0 : Disjoint H_0 A_0 := by
    rw [Submodule.disjoint_def]
    intro x hxH hxA
    rcases Submodule.mem_map.mp hxA with ⟨⟨xZ, hxZ⟩, hxA0, rfl⟩
    rcases Submodule.mem_sup.mp hxH with ⟨d, hd, v, hv, hdv⟩
    have hvZ : v ∈ Z0 := by
      have h1 : d + v ∈ Z0 := hdv.symm ▸ hxZ
      simpa using Z0.sub_mem h1 (hD0Z0 hd)
    have hv0 : v = 0 := by
      have hm : v ∈ Z0 ⊓ V0 := ⟨hvZ, hv⟩
      rwa [hV0_compl.inf_eq_bot, Submodule.mem_bot] at hm
    rw [hv0, add_zero] at hdv
    have hd' : d = xZ := hdv
    have hdZ : (⟨xZ, hxZ⟩ : ↥Z0) ∈ D0.comap Z0.subtype := by
      change xZ ∈ D0; rw [← hd']; exact hd
    have hxZ0 : (⟨xZ, hxZ⟩ : ↥Z0) = 0 := by
      have hm : (⟨xZ, hxZ⟩ : ↥Z0) ∈ D0.comap Z0.subtype ⊓ A0 := ⟨hdZ, hxA0⟩
      rwa [hA0_compl.inf_eq_bot, Submodule.mem_bot] at hm
    exact congrArg Subtype.val hxZ0
  have hpiece_disj1 : Disjoint H_1 A_1 := by
    rw [Submodule.disjoint_def]
    intro x hxH hxA
    rcases Submodule.mem_map.mp hxA with ⟨⟨xZ, hxZ⟩, hxA1, rfl⟩
    rcases Submodule.mem_sup.mp hxH with ⟨d, hd, v, hv, hdv⟩
    have hvZ : v ∈ Z1 := by
      have h1 : d + v ∈ Z1 := hdv.symm ▸ hxZ
      simpa using Z1.sub_mem h1 (hD1Z1 hd)
    have hv0 : v = 0 := by
      have hm : v ∈ Z1 ⊓ V1 := ⟨hvZ, hv⟩
      rwa [hV1_compl.inf_eq_bot, Submodule.mem_bot] at hm
    rw [hv0, add_zero] at hdv
    have hd' : d = xZ := hdv
    have hdZ : (⟨xZ, hxZ⟩ : ↥Z1) ∈ D1.comap Z1.subtype := by
      change xZ ∈ D1; rw [← hd']; exact hd
    have hxZ0 : (⟨xZ, hxZ⟩ : ↥Z1) = 0 := by
      have hm : (⟨xZ, hxZ⟩ : ↥Z1) ∈ D1.comap Z1.subtype ⊓ A1 := ⟨hdZ, hxA1⟩
      rwa [hA1_compl.inf_eq_bot, Submodule.mem_bot] at hm
    exact congrArg Subtype.val hxZ0
  have hpiece_sup0 : H_0 ⊔ A_0 = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hxZV : x ∈ Z0 ⊔ V0 := hV0_compl.sup_eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hxZV with ⟨z0, hz0, v0, hv0, rfl⟩
    have hzDA : (⟨z0, hz0⟩ : ↥Z0) ∈ D0.comap Z0.subtype ⊔ A0 :=
      hA0_compl.sup_eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hzDA with ⟨d0, hd0, a0, ha0, hd0a0⟩
    have hz_eq : z0 = d0.1 + a0.1 := congrArg Subtype.val hd0a0.symm
    rw [hz_eq, add_assoc, add_comm a0.1 v0, ← add_assoc]
    exact Submodule.add_mem_sup
      (H_0.add_mem (Submodule.mem_sup_left hd0) (Submodule.mem_sup_right hv0)) ⟨a0, ha0, rfl⟩
  have hpiece_sup1 : H_1 ⊔ A_1 = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hxZV : x ∈ Z1 ⊔ V1 := hV1_compl.sup_eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hxZV with ⟨z1, hz1, v1, hv1, rfl⟩
    have hzDA : (⟨z1, hz1⟩ : ↥Z1) ∈ D1.comap Z1.subtype ⊔ A1 :=
      hA1_compl.sup_eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hzDA with ⟨d1, hd1, a1, ha1, hd1a1⟩
    have hz_eq : z1 = d1.1 + a1.1 := congrArg Subtype.val hd1a1.symm
    rw [hz_eq, add_assoc, add_comm a1.1 v1, ← add_assoc]
    exact Submodule.add_mem_sup
      (H_1.add_mem (Submodule.mem_sup_left hd1) (Submodule.mem_sup_right hv1)) ⟨a1, ha1, rfl⟩
  have hHA_disj : Disjoint H A := by
    rw [Submodule.disjoint_def]
    intro x hxH hxA
    rcases Submodule.mem_sup.mp hxH with ⟨h0, hh0, h1, hh1, hxh⟩
    rcases Submodule.mem_map.mp hh0 with ⟨h0', hh0', rfl⟩
    rcases Submodule.mem_map.mp hh1 with ⟨h1', hh1', rfl⟩
    rcases Submodule.mem_sup.mp hxA with ⟨a0, ha0, a1, ha1, hxa⟩
    rcases Submodule.mem_map.mp ha0 with ⟨a0', ha0', rfl⟩
    rcases Submodule.mem_map.mp ha1 with ⟨a1', ha1', rfl⟩
    have hxh' : h0'.1 + h1'.1 = x := hxh
    have hxa' : a0'.1 + a1'.1 = x := hxa
    have heq0 : h0' = a0' := Subtype.ext <| by
      have h := congrArg (Superalgebra.proj ℒ 0) (hxh'.trans hxa'.symm)
      rwa [map_add, Superalgebra.proj_of_mem_same ℒ h0'.2,
        Superalgebra.proj_of_mem_ne ℒ h1'.2 (by decide), add_zero,
        map_add, Superalgebra.proj_of_mem_same ℒ a0'.2,
        Superalgebra.proj_of_mem_ne ℒ a1'.2 (by decide), add_zero] at h
    have heq1 : h1' = a1' := Subtype.ext <| by
      have h := congrArg (Superalgebra.proj ℒ 1) (hxh'.trans hxa'.symm)
      rwa [map_add, Superalgebra.proj_of_mem_ne ℒ h0'.2 (by decide),
        Superalgebra.proj_of_mem_same ℒ h1'.2, zero_add,
        map_add, Superalgebra.proj_of_mem_ne ℒ a0'.2 (by decide),
        Superalgebra.proj_of_mem_same ℒ a1'.2, zero_add] at h
    have h0_zero : h0' = 0 :=
      (Submodule.disjoint_def.mp hpiece_disj0) h0' hh0' (heq0 ▸ ha0')
    have h1_zero : h1' = 0 :=
      (Submodule.disjoint_def.mp hpiece_disj1) h1' hh1' (heq1 ▸ ha1')
    calc x = h0'.1 + h1'.1 := hxh'.symm
      _ = 0 := by rw [h0_zero, h1_zero]; simp only [ZeroMemClass.coe_zero, add_zero]
  have hHA_sup : H ⊔ A = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx0 : (⟨Superalgebra.proj ℒ 0 x, Superalgebra.proj_mem ℒ 0 x⟩ : ↥(ℒ 0)) ∈ H_0 ⊔ A_0 :=
      hpiece_sup0 ▸ Submodule.mem_top
    have hx1 : (⟨Superalgebra.proj ℒ 1 x, Superalgebra.proj_mem ℒ 1 x⟩ : ↥(ℒ 1)) ∈ H_1 ⊔ A_1 :=
      hpiece_sup1 ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hx0 with ⟨h0, hh0, a0, ha0, hha0⟩
    rcases Submodule.mem_sup.mp hx1 with ⟨h1, hh1, a1, ha1, hha1⟩
    have hproj0_eq : Superalgebra.proj ℒ 0 x = h0.1 + a0.1 := (congrArg Subtype.val hha0).symm
    have hproj1_eq : Superalgebra.proj ℒ 1 x = h1.1 + a1.1 := (congrArg Subtype.val hha1).symm
    rw [← Superalgebra.proj_zero_add_proj_one ℒ x, hproj0_eq, hproj1_eq]
    have heq : (h0.1 + a0.1) + (h1.1 + a1.1) = (h0.1 + h1.1) + (a0.1 + a1.1) := by abel
    rw [heq]
    exact Submodule.add_mem_sup
      (Submodule.add_mem_sup ⟨h0, hh0, rfl⟩ ⟨h1, hh1, rfl⟩)
      (Submodule.add_mem_sup ⟨a0, ha0, rfl⟩ ⟨a1, ha1, rfl⟩)
  have hHA_compl : IsCompl H A := IsCompl.of_eq hHA_disj.eq_bot hHA_sup
  let _ := Superalgebra.decompositionSubGrading ℒ hH_ideal.1
  let _ := LieSuperalgebra.subalgebra ℒ hH_ideal.1 (fun x hx y _ ↦ hH_ideal.2 x hx y)
  let _ := Superalgebra.decompositionSubGrading ℒ hA_ideal.1
  let _ := LieSuperalgebra.subalgebra ℒ hA_ideal.1 (fun x hx y _ ↦ hA_ideal.2 x hx y)
  let eLin : L ≃ₗ[F] ↥H × ↥A := (Submodule.prodEquivOfIsCompl H A hHA_compl).symm
  have hdecomp : ∀ x : L, (eLin x).1.1 + (eLin x).2.1 = x := fun x ↦ by
    have h1 : (Submodule.prodEquivOfIsCompl H A hHA_compl) (eLin x) = x :=
      (Submodule.prodEquivOfIsCompl H A hHA_compl).apply_symm_apply x
    simpa only [Submodule.coe_prodEquivOfIsCompl'] using h1
  have hbr_decomp : ∀ x y : L,
      LieSuperalgebra.bracket ℒ x y = LieSuperalgebra.bracket ℒ (eLin x).1.1 (eLin y).1.1 := by
    intro x y
    nth_rw 1 [← hdecomp x, ← hdecomp y]
    have hAx : LieSuperalgebra.bracket ℒ (eLin x).2.1 (eLin y).1.1 = 0 :=
      (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp (hA_le_Z (eLin x).2.2) _
    have hAy : LieSuperalgebra.bracket ℒ (eLin x).1.1 (eLin y).2.1 = 0 :=
      bracket_mem_center_right ℒ _ (hA_le_Z (eLin y).2.2)
    have hAxy : LieSuperalgebra.bracket ℒ (eLin x).2.1 (eLin y).2.1 = 0 :=
      (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp (hA_le_Z (eLin x).2.2) _
    simp only [map_add, LinearMap.add_apply, hAx, hAy, hAxy, add_zero]
  let hEquiv : Equiv ℒ
      (prodSuperGrading (Superalgebra.subGrading ℒ H) (Superalgebra.subGrading ℒ A)) :=
    { toLinearEquiv := eLin
      isHomogeneous_zero := TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ by
        rw [add_zero]
        have hsum : Superalgebra.proj ℒ i (eLin x).1.1 + Superalgebra.proj ℒ i (eLin x).2.1 =
            (eLin x).1.1 + (eLin x).2.1 := by
          rw [← map_add, hdecomp x, Superalgebra.proj_of_mem_same ℒ hx]
        have hHA_eq : Superalgebra.proj ℒ i (eLin x).1.1 - (eLin x).1.1 =
            -(Superalgebra.proj ℒ i (eLin x).2.1 - (eLin x).2.1) := by
          rw [neg_sub, sub_eq_sub_iff_add_eq_add]
          calc Superalgebra.proj ℒ i (eLin x).1.1 + Superalgebra.proj ℒ i (eLin x).2.1
              = (eLin x).1.1 + (eLin x).2.1 := hsum
            _ = (eLin x).2.1 + (eLin x).1.1 := add_comm _ _
        have h1_zero : Superalgebra.proj ℒ i (eLin x).1.1 - (eLin x).1.1 = 0 := by
          have hm : Superalgebra.proj ℒ i (eLin x).1.1 - (eLin x).1.1 ∈ H ⊓ A :=
            ⟨H.sub_mem (hH_graded i _ (eLin x).1.2) (eLin x).1.2,
             hHA_eq ▸ A.neg_mem (A.sub_mem (hA_graded i _ (eLin x).2.2) (eLin x).2.2)⟩
          rwa [hHA_compl.inf_eq_bot, Submodule.mem_bot] at hm
        have h2_zero : Superalgebra.proj ℒ i (eLin x).2.1 - (eLin x).2.1 = 0 := by
          rw [h1_zero] at hHA_eq; exact neg_eq_zero.mp hHA_eq.symm
        have hp1 : Superalgebra.proj ℒ i (eLin x).1.1 = (eLin x).1.1 := sub_eq_zero.mp h1_zero
        have hp2 : Superalgebra.proj ℒ i (eLin x).2.1 = (eLin x).2.1 := sub_eq_zero.mp h2_zero
        exact ⟨Superalgebra.mem_subGrading_iff.mpr (hp1 ▸ Superalgebra.proj_mem ℒ i _),
          Superalgebra.mem_subGrading_iff.mpr (hp2 ▸ Superalgebra.proj_mem ℒ i _)⟩
      map_bracket' := fun x y ↦ by
        have h1_eq : (eLin (LieSuperalgebra.bracket ℒ x y)).1.1 =
            LieSuperalgebra.bracket ℒ (eLin x).1.1 (eLin y).1.1 := by
          have hs : (eLin (LieSuperalgebra.bracket ℒ x y)).1.1 +
              (eLin (LieSuperalgebra.bracket ℒ x y)).2.1 =
              LieSuperalgebra.bracket ℒ (eLin x).1.1 (eLin y).1.1 := by
            rw [← hbr_decomp x y]; exact hdecomp _
          have hsub : (eLin (LieSuperalgebra.bracket ℒ x y)).1.1 -
              LieSuperalgebra.bracket ℒ (eLin x).1.1 (eLin y).1.1 =
              -(eLin (LieSuperalgebra.bracket ℒ x y)).2.1 := by
            rw [eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, hs, sub_self]
          have hm : (eLin (LieSuperalgebra.bracket ℒ x y)).1.1 -
              LieSuperalgebra.bracket ℒ (eLin x).1.1 (eLin y).1.1 ∈ H ⊓ A :=
            ⟨H.sub_mem (eLin (LieSuperalgebra.bracket ℒ x y)).1.2
                (hD_le_H (LieSuperalgebra.bracket_mem_derivedSubmodule ℒ _ _)),
             hsub ▸ A.neg_mem (eLin (LieSuperalgebra.bracket ℒ x y)).2.2⟩
          rw [hHA_compl.inf_eq_bot, Submodule.mem_bot] at hm
          exact sub_eq_zero.mp hm
        ext
        · exact h1_eq
        · change (eLin (LieSuperalgebra.bracket ℒ x y)).2.1 =
            LieSuperalgebra.bracket ℒ (eLin x).2.1 (eLin y).2.1
          have hAxy : LieSuperalgebra.bracket ℒ (eLin x).2.1 (eLin y).2.1 = 0 :=
            (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp (hA_le_Z (eLin x).2.2) _
          rw [hAxy]
          have hs := hdecomp (LieSuperalgebra.bracket ℒ x y)
          rw [h1_eq, ← hbr_decomp x y] at hs
          exact add_left_cancel (a := LieSuperalgebra.bracket ℒ x y)
            (by simpa [add_zero] using hs) }
  have hAb_A : IsAbelian (Superalgebra.subGrading ℒ A) := fun a b ↦ Subtype.ext <| by
    change LieSuperalgebra.bracket ℒ a.1 b.1 = 0
    exact (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp (hA_le_Z a.2) b.1
  have hHeis_H : IsHeisenberg F (Superalgebra.subGrading ℒ H) := by
    let ℋ := Superalgebra.subGrading ℒ H
    let 𝒜 := Superalgebra.subGrading ℒ A
    have hDer_prod := derivedSubmodule_prod ℋ 𝒜
    have hDer_A_bot : LieSuperalgebra.derivedSubmodule 𝒜 = ⊥ :=
      (isAbelian_iff_derivedSubmodule_eq_bot 𝒜).mp hAb_A
    have hDer_map : (LieSuperalgebra.derivedSubmodule ℒ).map hEquiv.toHom.toLinearMap =
        (LieSuperalgebra.derivedSubmodule ℋ).prod (⊥ : Submodule F ↥A) := by
      rw [hEquiv.toHom.map_derivedSubmodule_of_surjective (EquivLike.surjective hEquiv),
        hDer_prod, hDer_A_bot]
    have hDer_H_dim : Module.finrank F ↥(LieSuperalgebra.derivedSubmodule ℋ) = 1 := by
      have hlin : Module.finrank F
          ↥((LieSuperalgebra.derivedSubmodule ℒ).map hEquiv.toHom.toLinearMap) = 1 := by
        have hm_eq : (LieSuperalgebra.derivedSubmodule ℒ).map hEquiv.toHom.toLinearMap =
            (LieSuperalgebra.derivedSubmodule ℒ).map hEquiv.toLinearEquiv.toLinearMap := rfl
        rw [hm_eq, ← (hEquiv.toLinearEquiv.submoduleMap
          (LieSuperalgebra.derivedSubmodule ℒ)).finrank_eq, hDer1]
      have hprod_dim : Module.finrank F
          ↥((LieSuperalgebra.derivedSubmodule ℋ).prod (⊥ : Submodule F ↥A)) =
          Module.finrank F ↥(LieSuperalgebra.derivedSubmodule ℋ) :=
        LinearEquiv.finrank_eq
          { toFun := fun x ↦ ⟨x.1.1, x.2.1⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            invFun := fun y ↦ ⟨(y.1, 0), y.2, Submodule.zero_mem _⟩
            left_inv := fun x ↦ Subtype.ext (Prod.ext rfl (by
              have hx : x.1.2 ∈ (⊥ : Submodule F ↥A) := x.2.2
              rw [Submodule.mem_bot] at hx
              exact hx.symm))
            right_inv := fun _ ↦ rfl }
      rw [← hprod_dim, ← hDer_map, hlin]
    have hZeq_H : LieSuperalgebra.centerSubmodule ℋ = LieSuperalgebra.derivedSubmodule ℋ := by
      refine le_antisymm ?_ ?_
      · intro h hh
        have hh_H : h.1 ∈ H := h.2
        have hh_Z : h.1 ∈ Z := by
          rw [LieSuperalgebra.mem_centerSubmodule_iff]; intro y
          have h1 : LieSuperalgebra.bracket ℒ h.1 (eLin y).1.1 = 0 :=
            congrArg Subtype.val ((LieSuperalgebra.mem_centerSubmodule_iff ℋ).mp hh (eLin y).1)
          have h2 : LieSuperalgebra.bracket ℒ h.1 (eLin y).2.1 = 0 :=
            bracket_mem_center_right ℒ _ (hA_le_Z (eLin y).2.2)
          rw [← hdecomp y, map_add, h1, h2, add_zero]
        have hh_D : h.1 ∈ D := by
          have h0 : (⟨Superalgebra.proj ℒ 0 h.1, Superalgebra.proj_mem ℒ 0 h.1⟩ : ↥(ℒ 0)) ∈ D0 :=
            by
            have hz0 :
                (⟨Superalgebra.proj ℒ 0 h.1, Superalgebra.proj_mem ℒ 0 h.1⟩ : ↥(ℒ 0)) ∈ Z0 :=
              (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ) 0 h.1 hh_Z
            have hh0 :
                (⟨Superalgebra.proj ℒ 0 h.1, Superalgebra.proj_mem ℒ 0 h.1⟩ : ↥(ℒ 0)) ∈ H_0 := by
              rcases Submodule.mem_sup.mp (hH_graded 0 h.1 hh_H) with ⟨a0, ha0, a1, ha1, ha_eq⟩
              rcases Submodule.mem_map.mp ha0 with ⟨a0', ha0', rfl⟩
              rcases Submodule.mem_map.mp ha1 with ⟨a1', ha1', rfl⟩
              have ha_eq' : a0'.1 + a1'.1 = Superalgebra.proj ℒ 0 h.1 := ha_eq
              have ha1_0 : a1'.1 = 0 := by
                have hp := congrArg (Superalgebra.proj ℒ 1) ha_eq'
                rwa [map_add, Superalgebra.proj_of_mem_ne ℒ a0'.2 (by decide),
                  Superalgebra.proj_of_mem_same ℒ a1'.2, zero_add,
                  Superalgebra.proj_of_mem_ne ℒ (Superalgebra.proj_mem ℒ 0 h.1) (by decide)] at hp
              have heq : (⟨Superalgebra.proj ℒ 0 h.1, Superalgebra.proj_mem ℒ 0 h.1⟩ : ↥(ℒ 0)) =
                  a0' := Subtype.ext <| by
                change Superalgebra.proj ℒ 0 h.1 = a0'.1; rw [← ha_eq', ha1_0, add_zero]
              exact heq ▸ ha0'
            rcases Submodule.mem_sup.mp hh0 with ⟨d, hd, v, hv, hdv⟩
            have hv0 : v = 0 := by
              have hz' : d + v ∈ Z0 := hdv.symm ▸ hz0
              have hm : v ∈ Z0 ⊓ V0 := ⟨by simpa using Z0.sub_mem hz' (hD0Z0 hd), hv⟩
              rwa [hV0_compl.inf_eq_bot, Submodule.mem_bot] at hm
            rw [hv0, add_zero] at hdv; exact hdv ▸ hd
          have h1 : (⟨Superalgebra.proj ℒ 1 h.1, Superalgebra.proj_mem ℒ 1 h.1⟩ : ↥(ℒ 1)) ∈ D1 :=
            by
            have hz1 :
                (⟨Superalgebra.proj ℒ 1 h.1, Superalgebra.proj_mem ℒ 1 h.1⟩ : ↥(ℒ 1)) ∈ Z1 :=
              (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ) 1 h.1 hh_Z
            have hh1 :
                (⟨Superalgebra.proj ℒ 1 h.1, Superalgebra.proj_mem ℒ 1 h.1⟩ : ↥(ℒ 1)) ∈ H_1 := by
              rcases Submodule.mem_sup.mp (hH_graded 1 h.1 hh_H) with ⟨a0, ha0, a1, ha1, ha_eq⟩
              rcases Submodule.mem_map.mp ha0 with ⟨a0', ha0', rfl⟩
              rcases Submodule.mem_map.mp ha1 with ⟨a1', ha1', rfl⟩
              have ha_eq' : a0'.1 + a1'.1 = Superalgebra.proj ℒ 1 h.1 := ha_eq
              have ha0_0 : a0'.1 = 0 := by
                have hp := congrArg (Superalgebra.proj ℒ 0) ha_eq'
                rwa [map_add, Superalgebra.proj_of_mem_same ℒ a0'.2,
                  Superalgebra.proj_of_mem_ne ℒ a1'.2 (by decide), add_zero,
                  Superalgebra.proj_of_mem_ne ℒ (Superalgebra.proj_mem ℒ 1 h.1) (by decide)] at hp
              have heq : (⟨Superalgebra.proj ℒ 1 h.1, Superalgebra.proj_mem ℒ 1 h.1⟩ : ↥(ℒ 1)) =
                  a1' := Subtype.ext <| by
                change Superalgebra.proj ℒ 1 h.1 = a1'.1; rw [← ha_eq', ha0_0, zero_add]
              exact heq ▸ ha1'
            rcases Submodule.mem_sup.mp hh1 with ⟨d, hd, v, hv, hdv⟩
            have hv0 : v = 0 := by
              have hz' : d + v ∈ Z1 := hdv.symm ▸ hz1
              have hm : v ∈ Z1 ⊓ V1 := ⟨by simpa using Z1.sub_mem hz' (hD1Z1 hd), hv⟩
              rwa [hV1_compl.inf_eq_bot, Submodule.mem_bot] at hm
            rw [hv0, add_zero] at hdv; exact hdv ▸ hd
          rw [← Superalgebra.proj_zero_add_proj_one ℒ h.1]; exact D.add_mem h0 h1
        have hh_im : hEquiv h.1 ∈
            (LieSuperalgebra.derivedSubmodule ℒ).map hEquiv.toHom.toLinearMap :=
          Submodule.mem_map_of_mem hh_D
        rw [hDer_map, Submodule.mem_prod] at hh_im
        have heq_h : (hEquiv h.1).1 = h := by
          apply Subtype.ext
          have hs := hdecomp h.1
          have hA_zero : (eLin h.1).2.1 = 0 := by
            have hm : (eLin h.1).2.1 ∈ H ⊓ A :=
              ⟨(sub_eq_of_eq_add' hs.symm) ▸ H.sub_mem hh_H (eLin h.1).1.2, (eLin h.1).2.2⟩
            rwa [hHA_compl.inf_eq_bot, Submodule.mem_bot] at hm
          change (eLin h.1).1.1 = h.1
          rw [hA_zero, add_zero] at hs; exact hs
        exact heq_h ▸ hh_im.1
      · rw [LieSuperalgebra.derivedSubmodule_le_iff]
        intro x y; rw [LieSuperalgebra.mem_centerSubmodule_iff]; intro w; apply Subtype.ext
        change LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ x.1 y.1) w.1 = 0
        exact (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp
          (hDZ (LieSuperalgebra.bracket_mem_derivedSubmodule ℒ x.1 y.1)) w.1
    exact ⟨hZeq_H, by rw [hZeq_H]; exact hDer_H_dim⟩
  exact ⟨H, hH_ideal, A, hA_ideal, hHeis_H, hAb_A, ⟨hEquiv⟩⟩

private lemma hasSuperdim_center_of_derived_splitting {F L : Type*} [Field F]
    [AddCommGroup L] [Module F L] (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra F ℒ] {H A : Submodule F L} (hH : IsGradedIdeal ℒ H)
    (hA : IsGradedIdeal ℒ A)
    (eProd :
      let _ := Superalgebra.decompositionSubGrading ℒ hH.1
      let _ := LieSuperalgebra.subalgebra ℒ hH.1 (fun x hx y _ ↦ hH.2 x hx y)
      let _ := Superalgebra.decompositionSubGrading ℒ hA.1
      let _ := LieSuperalgebra.subalgebra ℒ hA.1 (fun x hx y _ ↦ hA.2 x hx y)
      Equiv ℒ (prodSuperGrading (Superalgebra.subGrading ℒ H) (Superalgebra.subGrading ℒ A)))
    (hHeisH :
      let _ := Superalgebra.decompositionSubGrading ℒ hH.1
      let _ := LieSuperalgebra.subalgebra ℒ hH.1 (fun x hx y _ ↦ hH.2 x hx y)
      IsHeisenberg F (Superalgebra.subGrading ℒ H))
    (hAbA :
      let _ := Superalgebra.decompositionSubGrading ℒ hA.1
      let _ := LieSuperalgebra.subalgebra ℒ hA.1 (fun x hx y _ ↦ hA.2 x hx y)
      IsAbelian (Superalgebra.subGrading ℒ A))
    {d₀ d₁ : ℕ}
    (hDim :
      let _ := Superalgebra.decompositionSubGrading ℒ
        (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ)
      HasSuperdim F (Superalgebra.subGrading ℒ (LieSuperalgebra.derivedSubmodule ℒ)) d₀ d₁) :
    let _ := Superalgebra.decompositionSubGrading ℒ hH.1
    let _ := LieSuperalgebra.subalgebra ℒ hH.1 (fun x hx y _ ↦ hH.2 x hx y)
    let ℋ := Superalgebra.subGrading ℒ H
    let _ := Superalgebra.decompositionSubGrading ℋ
      (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℋ)
    HasSuperdim F (Superalgebra.subGrading ℋ (LieSuperalgebra.centerSubmodule ℋ)) d₀ d₁ := by
  let _ := Superalgebra.decompositionSubGrading ℒ hH.1
  let _ := LieSuperalgebra.subalgebra ℒ hH.1 (fun x hx y _ ↦ hH.2 x hx y)
  let _ := Superalgebra.decompositionSubGrading ℒ hA.1
  let _ := LieSuperalgebra.subalgebra ℒ hA.1 (fun x hx y _ ↦ hA.2 x hx y)
  let ℋ := Superalgebra.subGrading ℒ H
  let 𝒜 := Superalgebra.subGrading ℒ A
  let _ := Superalgebra.decompositionSubGrading ℒ
    (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ)
  let _ := Superalgebra.decompositionSubGrading ℋ
    (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℋ)
  let _ := Superalgebra.decompositionSubGrading ℋ
    (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℋ)
  have hDer_prod := derivedSubmodule_prod ℋ 𝒜
  have hDer_A_bot : LieSuperalgebra.derivedSubmodule 𝒜 = ⊥ :=
    (isAbelian_iff_derivedSubmodule_eq_bot 𝒜).mp hAbA
  have hDer_map : (LieSuperalgebra.derivedSubmodule ℒ).map eProd.toHom.toLinearMap =
      (LieSuperalgebra.derivedSubmodule ℋ).prod (⊥ : Submodule F ↥A) := by
    rw [eProd.toHom.map_derivedSubmodule_of_surjective (EquivLike.surjective eProd),
      hDer_prod, hDer_A_bot]
  have h_piece_eq : ∀ i : ZMod 2,
      Module.finrank F ↥(Superalgebra.subGrading ℋ (LieSuperalgebra.derivedSubmodule ℋ) i) =
        Module.finrank F ↥(Superalgebra.subGrading ℒ (LieSuperalgebra.derivedSubmodule ℒ) i) := by
    intro i
    exact LinearEquiv.finrank_eq
      ({ toFun := fun y ↦ ⟨⟨eProd.symm (y.1.1, 0), by
          have hy_prod : (y.1.1, (0 : ↥A)) ∈
              (LieSuperalgebra.derivedSubmodule ℋ).prod (⊥ : Submodule F ↥A) :=
            ⟨y.1.2, Submodule.zero_mem _⟩
          rw [← hDer_map, Submodule.mem_map] at hy_prod
          rcases hy_prod with ⟨z, hzD, hze⟩
          have hz_eq : z = eProd.symm (y.1.1, 0) :=
            eProd.toLinearEquiv.injective (hze.trans (eProd.apply_symm_apply _).symm)
          exact hz_eq ▸ hzD⟩, by
          have hyH : y.1.1 ∈ ℋ i := Superalgebra.mem_subGrading_iff.mp y.2
          have hmem : (y.1.1, (0 : ↥A)) ∈ prodSuperGrading ℋ 𝒜 i :=
            mem_prodSuperGrading_iff.mpr ⟨hyH, (𝒜 i).zero_mem⟩
          exact Superalgebra.mem_subGrading_iff.mpr (eProd.symm.map_mem hmem)⟩
         map_add' := fun a b ↦ by
          apply Subtype.ext; apply Subtype.ext
          change eProd.symm (a.1.1 + b.1.1, 0) =
            eProd.symm (a.1.1, 0) + eProd.symm (b.1.1, 0)
          rw [← map_add, Prod.mk_add_mk, add_zero]
         map_smul' := fun r a ↦ by
          apply Subtype.ext; apply Subtype.ext
          change eProd.symm (r • a.1.1, 0) = r • eProd.symm (a.1.1, 0)
          rw [← map_smul, Prod.smul_mk, smul_zero]
         invFun := fun x ↦ ⟨⟨(eProd x.1.1).1, by
          have hx_im :
              eProd x.1.1 ∈ (LieSuperalgebra.derivedSubmodule ℒ).map eProd.toHom.toLinearMap :=
            Submodule.mem_map_of_mem x.1.2
          rw [hDer_map, Submodule.mem_prod] at hx_im
          exact hx_im.1⟩, Superalgebra.mem_subGrading_iff.mpr
            (eProd.map_mem (Superalgebra.mem_subGrading_iff.mp x.2)).1⟩
         left_inv := fun y ↦ by
          apply Subtype.ext; apply Subtype.ext
          change (eProd (eProd.symm (y.1.1, 0))).1 = y.1.1
          rw [eProd.apply_symm_apply]
         right_inv := fun x ↦ by
          apply Subtype.ext; apply Subtype.ext
          have hx_im :
              eProd x.1.1 ∈ (LieSuperalgebra.derivedSubmodule ℒ).map eProd.toHom.toLinearMap :=
            Submodule.mem_map_of_mem x.1.2
          rw [hDer_map, Submodule.mem_prod, Submodule.mem_bot] at hx_im
          have hp : ((eProd x.1.1).1, (0 : ↥A)) = eProd x.1.1 := Prod.ext rfl hx_im.2.symm
          change eProd.symm ((eProd x.1.1).1, 0) = x.1.1
          rw [hp]; exact eProd.symm_apply_apply x.1.1 } :
        ↥(Superalgebra.subGrading ℋ (LieSuperalgebra.derivedSubmodule ℋ) i) ≃ₗ[F]
          ↥(Superalgebra.subGrading ℒ (LieSuperalgebra.derivedSubmodule ℒ) i))
  have hZeq_H := hHeisH.1
  have h_cen_der : ∀ i : ZMod 2,
      Module.finrank F ↥(Superalgebra.subGrading ℋ (LieSuperalgebra.centerSubmodule ℋ) i) =
        Module.finrank F ↥(Superalgebra.subGrading ℋ (LieSuperalgebra.derivedSubmodule ℋ) i) :=
    fun i ↦ LinearEquiv.finrank_eq
      { toFun := fun x ↦ ⟨⟨x.1.1, hZeq_H ▸ x.1.2⟩, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun y ↦ ⟨⟨y.1.1, hZeq_H.symm ▸ y.1.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  constructor
  · rw [h_cen_der 0, h_piece_eq 0]; exact hDim.1
  · rw [h_cen_der 1, h_piece_eq 1]; exact hDim.2

private theorem nilpotent_derived_one_prod_center_superdim {F L : Type*} [Field F]
    [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hNil : IsNilpotent ℒ) {d₀ d₁ : ℕ} (hsum : d₀ + d₁ = 1)
    (hDim :
      let _ := Superalgebra.decompositionSubGrading ℒ
        (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ)
      HasSuperdim F (Superalgebra.subGrading ℒ (LieSuperalgebra.derivedSubmodule ℒ)) d₀ d₁) :
    ∃ (H : Submodule F L) (hH : IsGradedIdeal ℒ H)
      (A : Submodule F L) (hA : IsGradedIdeal ℒ A),
      (let _ := Superalgebra.decompositionSubGrading ℒ hH.1
       let _ := LieSuperalgebra.subalgebra ℒ hH.1 (fun x hx y _ ↦ hH.2 x hx y)
       let ℋ := Superalgebra.subGrading ℒ H
       let _ := Superalgebra.decompositionSubGrading ℋ
         (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℋ)
       IsHeisenberg F ℋ ∧
       HasSuperdim F (Superalgebra.subGrading ℋ (LieSuperalgebra.centerSubmodule ℋ)) d₀ d₁) ∧
      (let _ := Superalgebra.decompositionSubGrading ℒ hA.1
       let _ := LieSuperalgebra.subalgebra ℒ hA.1 (fun x hx y _ ↦ hA.2 x hx y)
       IsAbelian (Superalgebra.subGrading ℒ A)) ∧
      (let _ := Superalgebra.decompositionSubGrading ℒ hH.1
       let _ := LieSuperalgebra.subalgebra ℒ hH.1 (fun x hx y _ ↦ hH.2 x hx y)
       let _ := Superalgebra.decompositionSubGrading ℒ hA.1
       let _ := LieSuperalgebra.subalgebra ℒ hA.1 (fun x hx y _ ↦ hA.2 x hx y)
       Nonempty (Equiv ℒ
         (prodSuperGrading (Superalgebra.subGrading ℒ H) (Superalgebra.subGrading ℒ A)))) := by
  have hDer1 : Module.finrank F ↥(LieSuperalgebra.derivedSubmodule ℒ) = 1 := by
    let _ := Superalgebra.decompositionSubGrading ℒ
      (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ)
    have h := hDim.finrank_eq
    omega
  obtain ⟨H, hH, A, hA, hHeisH, hAbA, ⟨eProd⟩⟩ :=
    nilpotent_derived_one_prod_splitting ℒ hNil hDer1
  let _ := Superalgebra.decompositionSubGrading ℒ hH.1
  let _ := LieSuperalgebra.subalgebra ℒ hH.1 (fun x hx y _ ↦ hH.2 x hx y)
  let _ := Superalgebra.decompositionSubGrading ℒ hA.1
  let _ := LieSuperalgebra.subalgebra ℒ hA.1 (fun x hx y _ ↦ hA.2 x hx y)
  exact ⟨H, hH, A, hA,
    ⟨hHeisH, hasSuperdim_center_of_derived_splitting ℒ hH hA eProd hHeisH hAbA hDim⟩,
    hAbA, ⟨eProd⟩⟩

/-- Let `(L, ℒ)` be a finite-dimensional nilpotent Lie superalgebra over a field `F` with `2 ≠ 0`
whose `1`-dimensional derived subalgebra `[L, L]` is purely even (`[L, L] ≤ ℒ 0`). Then `L` is
isomorphic to `DiagEvenHeisenberg F m n c × AbelianModel F r s` for some `m, n, r, s` with
`1 ≤ m + n` and `c : Fin n → Fˣ`. -/
theorem nilpotent_derived_even_one_decomp {F L : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hNil : IsNilpotent ℒ)
    (hDim :
      let _ := Superalgebra.decompositionSubGrading ℒ
        (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ)
      HasSuperdim F (Superalgebra.subGrading ℒ (LieSuperalgebra.derivedSubmodule ℒ)) 1 0) :
    ∃ (m n r s : ℕ) (_hmn : 1 ≤ m + n) (c : Fin n → Fˣ),
      Nonempty (Equiv ℒ
        (prodSuperGrading (diagEvenHeisenbergGrading F m n (fun j ↦ (c j : F)))
          (abelianModelGrading F r s))) := by
  obtain ⟨H, hH, A, hA, ⟨hHeisH, hCenDim⟩, hAbA, ⟨eProd⟩⟩ :=
    nilpotent_derived_one_prod_center_superdim ℒ hNil rfl hDim
  let _ := Superalgebra.decompositionSubGrading ℒ hH.1
  let _ := LieSuperalgebra.subalgebra ℒ hH.1 (fun x hx y _ ↦ hH.2 x hx y)
  let _ := Superalgebra.decompositionSubGrading ℒ hA.1
  let _ := LieSuperalgebra.subalgebra ℒ hA.1 (fun x hx y _ ↦ hA.2 x hx y)
  obtain ⟨m, n, hmn, c, ⟨eH⟩⟩ :=
    classify_isEvenHeisenberg_diag (Superalgebra.subGrading ℒ H) ⟨hHeisH, hCenDim⟩
  let 𝒜 := Superalgebra.subGrading ℒ A
  let eA : Equiv 𝒜 (abelianModelGrading F (Module.finrank F ↥(𝒜 0)) (Module.finrank F ↥(𝒜 1))) :=
    equivAbelianModelOfIsAbelian 𝒜 hAbA ⟨rfl, rfl⟩
  refine ⟨m, n, Module.finrank F ↥(𝒜 0), Module.finrank F ↥(𝒜 1), hmn, c,
    ⟨eProd.trans (equivProdCongr eH eA)⟩⟩

/-- Over an algebraically closed field `F` with `2 ≠ 0`, any finite-dimensional nilpotent Lie
superalgebra with `dim [L, L] = (1 | 0)` splits as `EvenHeisenberg F m n × AbelianModel F r s`. -/
theorem nilpotent_derived_even_one_decomp_algClosed (F : Type*) {L : Type*} [Field F]
    [IsAlgClosed F] [NeZero (2 : F)] [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hNil : IsNilpotent ℒ)
    (hDim :
      let _ := Superalgebra.decompositionSubGrading ℒ
        (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ)
      HasSuperdim F (Superalgebra.subGrading ℒ (LieSuperalgebra.derivedSubmodule ℒ)) 1 0) :
    ∃ (m n r s : ℕ) (_hmn : 1 ≤ m + n),
      Nonempty (Equiv ℒ
        (prodSuperGrading (evenHeisenbergGrading F m n) (abelianModelGrading F r s))) := by
  obtain ⟨m, n, r, s, hmn, c, ⟨e⟩⟩ := nilpotent_derived_even_one_decomp ℒ hNil hDim
  exact ⟨m, n, r, s, hmn, ⟨e.trans (equivProdCongr (diagEvenEquivEvenOfIsAlgClosed F m n c)
    (Equiv.refl _))⟩⟩

/-- Over any field `F`, any finite-dimensional nilpotent Lie superalgebra `(L, ℒ)` with
`dim [L, L] = (0 | 1)` splits as `OddHeisenberg F m × AbelianModel F r s` for some `m ≥ 1`. -/
theorem nilpotent_derived_odd_one_decomp {F L : Type*} [Field F]
    [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hNil : IsNilpotent ℒ)
    (hDim :
      let _ := Superalgebra.decompositionSubGrading ℒ
        (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ)
      HasSuperdim F (Superalgebra.subGrading ℒ (LieSuperalgebra.derivedSubmodule ℒ)) 0 1) :
    ∃ (m r s : ℕ) (_hm : 1 ≤ m),
      Nonempty (Equiv ℒ
        (prodSuperGrading (oddHeisenbergGrading F m) (abelianModelGrading F r s))) := by
  obtain ⟨H, hH, A, hA, ⟨hHeisH, hCenDim⟩, hAbA, ⟨eProd⟩⟩ :=
    nilpotent_derived_one_prod_center_superdim ℒ hNil rfl hDim
  let _ := Superalgebra.decompositionSubGrading ℒ hH.1
  let _ := LieSuperalgebra.subalgebra ℒ hH.1 (fun x hx y _ ↦ hH.2 x hx y)
  let _ := Superalgebra.decompositionSubGrading ℒ hA.1
  let _ := LieSuperalgebra.subalgebra ℒ hA.1 (fun x hx y _ ↦ hA.2 x hx y)
  obtain ⟨m, hm, ⟨eH⟩⟩ :=
    classify_isOddHeisenberg (Superalgebra.subGrading ℒ H) ⟨hHeisH, hCenDim⟩
  let 𝒜 := Superalgebra.subGrading ℒ A
  let eA : Equiv 𝒜 (abelianModelGrading F (Module.finrank F ↥(𝒜 0)) (Module.finrank F ↥(𝒜 1))) :=
    equivAbelianModelOfIsAbelian 𝒜 hAbA ⟨rfl, rfl⟩
  exact ⟨m, Module.finrank F ↥(𝒜 0), Module.finrank F ↥(𝒜 1), hm,
    ⟨eProd.trans (equivProdCongr eH eA)⟩⟩

end NilpotentSplitting

end Papers.arxiv_2209_09514
