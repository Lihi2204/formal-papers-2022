module

public import Papers.arxiv_2208_05765.GradedCIFSubalgebras
import Papers.arxiv_2208_05765.OperationsAndExample

/-!
# Lie Superalgebra Anti-Homomorphisms and Anti-CIF Lie Sub-superalgebras

Formalization of Section 4 of Ameer Jaber, *On Complex Intuitionistic Fuzzy Lie
Sub-superalgebras* (`arXiv:2208.05765v2`, `main.tex`,
`lines 494–702`).

## Main declarations

- `IsGradedAlgebraAntiHom`, `isLieSuperalgebraAntiHom_of_gradedAntiHom`: graded algebra
  anti-homomorphisms `φ(a_α b_β) = (-1)^{αβ} φ(b_β) φ(a_α)` induce Lie superalgebra
  anti-homomorphisms on `(ofGradedAlgebra 𝒜, ofGradedAlgebra 𝒜')` (Remark 4.1,
  `main.tex:495–509`).
- `IsLieSuperalgebraAntiHom`: linear maps preserving the `ℤ₂`-grading and satisfying
  `φ([x, y]) = -[φ(x), φ(y)]` (Definition 4.1, `main.tex:511–518`).
- `IsAntiCIFLieSubsuperalgebra`, `IsAntiCIFIdeal`, `IsAntiCIFIdeal.isAntiCIFLieSubsuperalgebra`:
  anti-CIF Lie sub-superalgebras and anti-CIF ideals (`main.tex:519–524`).
- `IsAntiCIFLieSubsuperalgebra.comap`, `IsAntiCIFIdeal.comap`: preimage `φ⁻¹(A)` under a Lie
  superalgebra anti-homomorphism (Proposition 4.3, `main.tex:525–588`).
- `IsAntiCIFLieSubsuperalgebra.map`, `IsAntiCIFIdeal.map`: surjective image `φ(A)` under a Lie
  superalgebra anti-homomorphism (Proposition 4.4, `main.tex:589–670`).
- `CIFSet.map_add`, `IsAntiCIFIdeal.map_add`: preservation of sums `φ(A + B) = φ(A) + φ(B)` and
  anti-CIF ideals under surjective anti-homomorphisms (Theorem 4.5, `main.tex:671–702`).

## Source correspondence

- `main.tex`: Section 4, `lines 494–702`.
-/

public section

namespace Papers.arxiv_2208_05765

open Superalgebra LieSuperalgebra CIFSet

/-! ### Lie superalgebra anti-homomorphisms (Remark 4.1 & Definition 4.1) -/

section AntiHomDef
variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup V'] [Module K V']

/-- A `K`-linear map `φ : V →ₗ[K] V'` between Lie superalgebras `(V, ℒ)` and `(V', ℒ')` is a Lie
superalgebra anti-homomorphism (`main.tex:511–518`) if it is even (`φ(V_α) ⊆ V'_α`) and
anti-preserves the superbracket (`φ([x, y]) = -[φ(x), φ(y)]`). -/
@[expose] def IsLieSuperalgebraAntiHom (ℒ : ZMod 2 → Submodule K V) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] (ℒ' : ZMod 2 → Submodule K V') [DirectSum.Decomposition ℒ']
    [LieSuperalgebra K ℒ'] (φ : V →ₗ[K] V') : Prop :=
  TauCeti.LinearMap.IsHomogeneous φ ℒ ℒ' 0 ∧
    ∀ x y : V, φ (bracket ℒ x y) = -bracket ℒ' (φ x) (φ y)

/-- Unfolding lemma for `IsLieSuperalgebraAntiHom`. -/
theorem isLieSuperalgebraAntiHom_iff (ℒ : ZMod 2 → Submodule K V) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] (ℒ' : ZMod 2 → Submodule K V') [DirectSum.Decomposition ℒ']
    [LieSuperalgebra K ℒ'] (φ : V →ₗ[K] V') :
    IsLieSuperalgebraAntiHom ℒ ℒ' φ ↔
      TauCeti.LinearMap.IsHomogeneous φ ℒ ℒ' 0 ∧
        ∀ x y : V, φ (bracket ℒ x y) = -bracket ℒ' (φ x) (φ y) := Iff.rfl

end AntiHomDef

section GradedAlgebraAntiHom
variable {K A B : Type*} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]

/-- A `K`-linear map `φ : A →ₗ[K] B` between `ℤ₂`-graded `K`-algebras `(A, 𝒜)` and `(B, ℬ)` is
a graded algebra anti-homomorphism (`main.tex:495–496`) if it preserves parity and satisfies
`φ(a_α b_β) = (-1)^{αβ} φ(b_β) φ(a_α)` on homogeneous elements. -/
@[expose] def IsGradedAlgebraAntiHom (𝒜 : ZMod 2 → Submodule K A) (ℬ : ZMod 2 → Submodule K B)
    (φ : A →ₗ[K] B) : Prop :=
  TauCeti.LinearMap.IsHomogeneous φ 𝒜 ℬ 0 ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃a b : A⦄, a ∈ 𝒜 i → b ∈ 𝒜 j → φ (a * b) = koszulSign i j • (φ b * φ a)

/-- Remark 4.1 (`main.tex:495–509`): every graded algebra anti-homomorphism `φ : A →ₗ[K] B`
induces a Lie superalgebra anti-homomorphism between `ofGradedAlgebra 𝒜` and
`ofGradedAlgebra ℬ`. -/
theorem isLieSuperalgebraAntiHom_of_gradedAntiHom
    (𝒜 : ZMod 2 → Submodule K A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule K B) [GradedAlgebra ℬ]
    {φ : A →ₗ[K] B} (hφ : IsGradedAlgebraAntiHom 𝒜 ℬ φ) :
    let _ := ofGradedAlgebra 𝒜
    let _ := ofGradedAlgebra ℬ
    IsLieSuperalgebraAntiHom 𝒜 ℬ φ := by
  let _ := ofGradedAlgebra 𝒜
  let _ := ofGradedAlgebra ℬ
  refine ⟨hφ.1, fun x y ↦ ?_⟩
  have hhom : ∀ {i j : ZMod 2} {a b : A}, a ∈ 𝒜 i → b ∈ 𝒜 j →
      φ ((ofGradedAlgebra 𝒜).bracket a b) = -(ofGradedAlgebra ℬ).bracket (φ a) (φ b) := by
    intro i j a b ha hb
    have hφa : φ a ∈ ℬ i := by simpa using TauCeti.LinearMap.isHomogeneous_def.mp hφ.1 i a ha
    have hφb : φ b ∈ ℬ j := by simpa using TauCeti.LinearMap.isHomogeneous_def.mp hφ.1 j b hb
    rw [ofGradedAlgebra_bracket_apply_of_mem 𝒜 ha hb,
      ofGradedAlgebra_bracket_apply_of_mem ℬ hφa hφb,
      supercommutator_def, supercommutator_def, map_sub,
      show φ (koszulSign i j • (b * a)) = koszulSign i j • φ (b * a) by
        rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h],
      hφ.2 ha hb, hφ.2 hb ha, smul_smul, koszulSign_comm j i, koszulSign_mul_self,
      one_smul, neg_sub]
  have hx : x = proj 𝒜 0 x + proj 𝒜 1 x := (proj_zero_add_proj_one 𝒜 x).symm
  have hy : y = proj 𝒜 0 y + proj 𝒜 1 y := (proj_zero_add_proj_one 𝒜 y).symm
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  simp only [_root_.map_add, LinearMap.add_apply, neg_add]
  rw [hhom (proj_mem 𝒜 0 x) (proj_mem 𝒜 0 y),
    hhom (proj_mem 𝒜 0 x) (proj_mem 𝒜 1 y),
    hhom (proj_mem 𝒜 1 x) (proj_mem 𝒜 0 y),
    hhom (proj_mem 𝒜 1 x) (proj_mem 𝒜 1 y)]

end GradedAlgebraAntiHom

/-! ### Anti-CIF Lie sub-superalgebras and anti-CIF ideals (Definition 4.2) -/

section AntiCIFDef
variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (ℒ : ZMod 2 → Submodule K V) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

/-- Anti-complex intuitionistic fuzzy (anti-CIF) Lie sub-superalgebra of `(V, ℒ)`
(`main.tex:519–523`). -/
@[expose] def IsAntiCIFLieSubsuperalgebra (A : CIFSet V) : Prop :=
  IsZ2GradedCIFVectorSubspace K ℒ A ∧
    ∀ x y : V,
      A.mem x ⊓ A.mem y ≤ A.mem (-bracket ℒ x y) ∧
        A.nonMem (-bracket ℒ x y) ≤ A.nonMem x ⊔ A.nonMem y

/-- Anti-complex intuitionistic fuzzy (anti-CIF) ideal of `(V, ℒ)` (`main.tex:523–524`). -/
@[expose] def IsAntiCIFIdeal (A : CIFSet V) : Prop :=
  IsZ2GradedCIFVectorSubspace K ℒ A ∧
    ∀ x y : V,
      A.mem x ⊔ A.mem y ≤ A.mem (-bracket ℒ x y) ∧
        A.nonMem (-bracket ℒ x y) ≤ A.nonMem x ⊓ A.nonMem y

/-- Every anti-CIF ideal of `(V, ℒ)` is an anti-CIF Lie sub-superalgebra. -/
theorem IsAntiCIFIdeal.isAntiCIFLieSubsuperalgebra {A : CIFSet V}
    (hA : IsAntiCIFIdeal K ℒ A) : IsAntiCIFLieSubsuperalgebra K ℒ A :=
  ⟨hA.1, fun x y ↦
    ⟨inf_le_sup.trans (hA.2 x y).1, (hA.2 x y).2.trans inf_le_sup⟩⟩

/-- Because every `ℤ₂`-graded CIF vector subspace satisfies `λ_A(-z) = λ_A(z)` and
`ρ_A(-z) = ρ_A(z)`, anti-CIF Lie sub-superalgebras coincide with CIF Lie sub-superalgebras. -/
theorem isAntiCIFLieSubsuperalgebra_iff_isCIFLieSubsuperalgebra {A : CIFSet V} :
    IsAntiCIFLieSubsuperalgebra K ℒ A ↔ IsCIFLieSubsuperalgebra K ℒ A := by
  refine ⟨fun h ↦ ⟨h.1, fun x y ↦ ?_⟩, fun h ↦ ⟨h.1, fun x y ↦ ?_⟩⟩
  · simpa [h.1.1.mem_neg, h.1.1.nonMem_neg] using h.2 x y
  · simpa [h.1.1.mem_neg, h.1.1.nonMem_neg] using h.2 x y

/-- Anti-CIF ideals of `(V, ℒ)` coincide with CIF ideals of `(V, ℒ)`. -/
theorem isAntiCIFIdeal_iff_isCIFIdeal {A : CIFSet V} :
    IsAntiCIFIdeal K ℒ A ↔ IsCIFIdeal K ℒ A := by
  refine ⟨fun h ↦ ⟨h.1, fun x y ↦ ?_⟩, fun h ↦ ⟨h.1, fun x y ↦ ?_⟩⟩
  · simpa [h.1.1.mem_neg, h.1.1.nonMem_neg] using h.2 x y
  · simpa [h.1.1.mem_neg, h.1.1.nonMem_neg] using h.2 x y

end AntiCIFDef

/-! ### Graded preimage and image lemmas under even linear maps -/

section HomogeneousGradedCIF
variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup V'] [Module K V']
variable {ℒ : ZMod 2 → Submodule K V} [DirectSum.Decomposition ℒ]
variable {ℒ' : ZMod 2 → Submodule K V'} [DirectSum.Decomposition ℒ']

private lemma proj_apply_of_isHomogeneous {φ : V →ₗ[K] V'}
    (hφ : TauCeti.LinearMap.IsHomogeneous φ ℒ ℒ' 0) (i : ZMod 2) (x : V) :
    proj ℒ' i (φ x) = φ (proj ℒ i x) := by
  have hx0 : φ (proj ℒ 0 x) ∈ ℒ' 0 := by
    simpa using TauCeti.LinearMap.isHomogeneous_def.mp hφ 0 (proj ℒ 0 x) (proj_mem ℒ 0 x)
  have hx1 : φ (proj ℒ 1 x) ∈ ℒ' 1 := by
    simpa using TauCeti.LinearMap.isHomogeneous_def.mp hφ 1 (proj ℒ 1 x) (proj_mem ℒ 1 x)
  have hsum : φ x = φ (proj ℒ 0 x) + φ (proj ℒ 1 x) := by
    rw [← _root_.map_add, proj_zero_add_proj_one]
  rw [hsum, _root_.map_add]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same ℒ' hx0, proj_of_mem_ne ℒ' hx1 (by decide), add_zero]
  · rw [proj_of_mem_ne ℒ' hx0 (by decide), proj_of_mem_same ℒ' hx1, zero_add]

/-- The preimage `φ⁻¹(A)` of a `ℤ₂`-graded CIF vector subspace under a degree-`0` `K`-linear map
`φ : V →ₗ[K] V'` is a `ℤ₂`-graded CIF vector subspace (`main.tex:529–558`). -/
theorem IsZ2GradedCIFVectorSubspace.comap {A : CIFSet V'}
    (hA : IsZ2GradedCIFVectorSubspace K ℒ' A) {φ : V →ₗ[K] V'}
    (hφ : TauCeti.LinearMap.IsHomogeneous φ ℒ ℒ' 0) :
    IsZ2GradedCIFVectorSubspace K ℒ (A.comap φ) := by
  have hA' := (isZ2GradedCIFVectorSubspace_iff ℒ').mp hA
  rw [isZ2GradedCIFVectorSubspace_iff]
  refine ⟨hA'.1.comap φ, fun x ↦ ⟨?_, ?_⟩⟩
  · simp only [comap_mem, ← proj_apply_of_isHomogeneous hφ]
    exact (hA'.2 (φ x)).1
  · simp only [comap_nonMem, ← proj_apply_of_isHomogeneous hφ]
    exact (hA'.2 (φ x)).2

/-- The image `φ(A)` of a `ℤ₂`-graded CIF vector subspace under a degree-`0` `K`-linear map
`φ : V →ₗ[K] V'` is a `ℤ₂`-graded CIF vector subspace (`main.tex:593–646`). -/
theorem IsZ2GradedCIFVectorSubspace.map {A : CIFSet V}
    (hA : IsZ2GradedCIFVectorSubspace K ℒ A) {φ : V →ₗ[K] V'}
    (hφ : TauCeti.LinearMap.IsHomogeneous φ ℒ ℒ' 0) :
    IsZ2GradedCIFVectorSubspace K ℒ' (A.map φ) := by
  have hA' := (isZ2GradedCIFVectorSubspace_iff ℒ).mp hA
  rw [isZ2GradedCIFVectorSubspace_iff]
  refine ⟨hA'.1.map φ, fun y ↦ ⟨?_, ?_⟩⟩
  · apply le_antisymm
    · rw [map_mem_apply, sSup_le_iff]
      rintro u ⟨x, rfl, rfl⟩
      rw [(hA'.2 x).1, proj_apply_of_isHomogeneous hφ 0 x, proj_apply_of_isHomogeneous hφ 1 x]
      exact inf_le_inf (le_map_mem φ A _) (le_map_mem φ A _)
    · rw [map_mem_apply, map_mem_apply]
      refine ComplexFuzzyGrade.sSup_inf_sSup_le ?_
      rintro u ⟨a, ha, rfl⟩ v ⟨b, hb, rfl⟩
      let x := proj ℒ 0 a + proj ℒ 1 b
      have hφx : φ x = y := by
        rw [_root_.map_add, ← proj_apply_of_isHomogeneous hφ 0 a,
          ← proj_apply_of_isHomogeneous hφ 1 b, ha, hb, proj_proj_self, proj_proj_self,
          proj_zero_add_proj_one]
      calc A.mem a ⊓ A.mem b
          = (A.mem (proj ℒ 0 a) ⊓ A.mem (proj ℒ 1 a)) ⊓
              (A.mem (proj ℒ 0 b) ⊓ A.mem (proj ℒ 1 b)) := by
            rw [← (hA'.2 a).1, ← (hA'.2 b).1]
        _ ≤ A.mem (proj ℒ 0 a) ⊓ A.mem (proj ℒ 1 b) := inf_le_inf inf_le_left inf_le_right
        _ ≤ A.mem x := (hA'.1.2.1 _ _).1
        _ ≤ (A.map φ).mem (φ x) := le_map_mem φ A x
        _ = (A.map φ).mem y := by rw [hφx]
  · apply le_antisymm
    · rw [map_nonMem_apply, map_nonMem_apply]
      refine ComplexFuzzyGrade.le_sInf_sup_sInf ?_
      rintro u ⟨a, ha, rfl⟩ v ⟨b, hb, rfl⟩
      let x := proj ℒ 0 a + proj ℒ 1 b
      have hφx : φ x = y := by
        rw [_root_.map_add, ← proj_apply_of_isHomogeneous hφ 0 a,
          ← proj_apply_of_isHomogeneous hφ 1 b, ha, hb, proj_proj_self, proj_proj_self,
          proj_zero_add_proj_one]
      calc (A.map φ).nonMem y
          = (A.map φ).nonMem (φ x) := by rw [hφx]
        _ ≤ A.nonMem x := map_nonMem_le φ A x
        _ ≤ A.nonMem (proj ℒ 0 a) ⊔ A.nonMem (proj ℒ 1 b) := (hA'.1.2.1 _ _).2
        _ ≤ (A.nonMem (proj ℒ 0 a) ⊔ A.nonMem (proj ℒ 1 a)) ⊔
              (A.nonMem (proj ℒ 0 b) ⊔ A.nonMem (proj ℒ 1 b)) :=
            sup_le_sup le_sup_left le_sup_right
        _ = A.nonMem a ⊔ A.nonMem b := by rw [← (hA'.2 a).2, ← (hA'.2 b).2]
    · rw [map_nonMem_apply]
      refine le_sInf ?_
      rintro u ⟨x, rfl, rfl⟩
      rw [(hA'.2 x).2, proj_apply_of_isHomogeneous hφ 0 x, proj_apply_of_isHomogeneous hφ 1 x]
      exact sup_le_sup (map_nonMem_le φ A _) (map_nonMem_le φ A _)

end HomogeneousGradedCIF

/-! ### Propositions 4.3 & 4.4 and Theorem 4.5 -/

section MapAddLinear
variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup V'] [Module K V']

/-- Direct image commutes with the CIF sum: `φ(A + B) = φ(A) + φ(B)` for any `K`-linear map
`φ : V →ₗ[K] V'` (`main.tex:675–701`). -/
theorem CIFSet.map_add (φ : V →ₗ[K] V') (A B : CIFSet V) :
    (A + B).map φ = A.map φ + B.map φ := by
  refine CIFSet.ext (funext fun y ↦ ?_) (funext fun y ↦ ?_)
  · apply le_antisymm
    · rw [map_mem_apply, sSup_le_iff]
      rintro u ⟨x, rfl, rfl⟩
      rw [add_mem_apply, sSup_le_iff]
      rintro v ⟨a, b, rfl, rfl⟩
      calc A.mem a ⊓ B.mem b
          ≤ (A.map φ).mem (φ a) ⊓ (B.map φ).mem (φ b) :=
            inf_le_inf (le_map_mem φ A a) (le_map_mem φ B b)
        _ ≤ (A.map φ + B.map φ).mem (φ a + φ b) := le_add_mem (A.map φ) (B.map φ) _ _
        _ = (A.map φ + B.map φ).mem (φ (a + b)) := by rw [_root_.map_add]
    · rw [add_mem_apply, sSup_le_iff]
      rintro u ⟨m, n, hmn, rfl⟩
      rw [map_mem_apply, map_mem_apply]
      refine ComplexFuzzyGrade.sSup_inf_sSup_le ?_
      rintro v ⟨a, rfl, rfl⟩ w ⟨b, rfl, rfl⟩
      calc A.mem a ⊓ B.mem b
          ≤ (A + B).mem (a + b) := le_add_mem A B a b
        _ ≤ ((A + B).map φ).mem (φ (a + b)) := le_map_mem φ (A + B) (a + b)
        _ = ((A + B).map φ).mem (φ a + φ b) := by rw [_root_.map_add]
        _ = ((A + B).map φ).mem y := by rw [hmn]
  · apply le_antisymm
    · rw [add_nonMem_apply]
      refine le_sInf ?_
      rintro u ⟨m, n, hmn, rfl⟩
      rw [map_nonMem_apply, map_nonMem_apply]
      refine ComplexFuzzyGrade.le_sInf_sup_sInf ?_
      rintro v ⟨a, rfl, rfl⟩ w ⟨b, rfl, rfl⟩
      calc ((A + B).map φ).nonMem y
          = ((A + B).map φ).nonMem (φ a + φ b) := by rw [hmn]
        _ = ((A + B).map φ).nonMem (φ (a + b)) := by rw [_root_.map_add]
        _ ≤ (A + B).nonMem (a + b) := map_nonMem_le φ (A + B) (a + b)
        _ ≤ A.nonMem a ⊔ B.nonMem b := add_nonMem_le A B a b
    · rw [map_nonMem_apply]
      refine le_sInf ?_
      rintro u ⟨x, rfl, rfl⟩
      rw [add_nonMem_apply]
      refine le_sInf ?_
      rintro v ⟨a, b, rfl, rfl⟩
      calc (A.map φ + B.map φ).nonMem (φ (a + b))
          = (A.map φ + B.map φ).nonMem (φ a + φ b) := by rw [_root_.map_add]
        _ ≤ (A.map φ).nonMem (φ a) ⊔ (B.map φ).nonMem (φ b) :=
            add_nonMem_le (A.map φ) (B.map φ) _ _
        _ ≤ A.nonMem a ⊔ B.nonMem b := sup_le_sup (map_nonMem_le φ A a) (map_nonMem_le φ B b)

end MapAddLinear

section AntiHomTheorems
variable (K : Type*) {V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup V'] [Module K V']
variable (ℒ : ZMod 2 → Submodule K V) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
variable (ℒ' : ZMod 2 → Submodule K V') [DirectSum.Decomposition ℒ'] [LieSuperalgebra K ℒ']

/-- Proposition 4.3 (`main.tex:525–588`, sub-superalgebra case): if `φ : V →ₗ[K] V'` is a Lie
superalgebra anti-homomorphism and `A` is an anti-CIF Lie sub-superalgebra of `(V', ℒ')`, then
`φ⁻¹(A)` is an anti-CIF Lie sub-superalgebra of `(V, ℒ)`. -/
theorem IsAntiCIFLieSubsuperalgebra.comap {φ : V →ₗ[K] V'}
    (hφ : IsLieSuperalgebraAntiHom ℒ ℒ' φ) {A : CIFSet V'}
    (hA : IsAntiCIFLieSubsuperalgebra K ℒ' A) :
    IsAntiCIFLieSubsuperalgebra K ℒ (A.comap φ) := by
  refine ⟨hA.1.comap hφ.1, fun x y ↦ ⟨?_, ?_⟩⟩
  · simp only [comap_mem, map_neg, hφ.2 x y, neg_neg]
    have hbr := (hA.2 (φ x) (φ y)).1
    rwa [hA.1.1.mem_neg] at hbr
  · simp only [comap_nonMem, map_neg, hφ.2 x y, neg_neg]
    have hbr := (hA.2 (φ x) (φ y)).2
    rwa [hA.1.1.nonMem_neg] at hbr

/-- Proposition 4.3 (`main.tex:525–588`, ideal case): if `φ : V →ₗ[K] V'` is a Lie superalgebra
anti-homomorphism and `A` is an anti-CIF ideal of `(V', ℒ')`, then `φ⁻¹(A)` is an anti-CIF ideal
of `(V, ℒ)`. -/
theorem IsAntiCIFIdeal.comap {φ : V →ₗ[K] V'}
    (hφ : IsLieSuperalgebraAntiHom ℒ ℒ' φ) {A : CIFSet V'}
    (hA : IsAntiCIFIdeal K ℒ' A) :
    IsAntiCIFIdeal K ℒ (A.comap φ) := by
  refine ⟨hA.1.comap hφ.1, fun x y ↦ ⟨?_, ?_⟩⟩
  · simp only [comap_mem, map_neg, hφ.2 x y, neg_neg]
    have hbr := (hA.2 (φ x) (φ y)).1
    rwa [hA.1.1.mem_neg] at hbr
  · simp only [comap_nonMem, map_neg, hφ.2 x y, neg_neg]
    have hbr := (hA.2 (φ x) (φ y)).2
    rwa [hA.1.1.nonMem_neg] at hbr

/-- Proposition 4.4 (`main.tex:589–670`, sub-superalgebra case): if
`φ : V →ₗ[K] V'` is a Lie superalgebra anti-homomorphism and `A` is an anti-CIF Lie
sub-superalgebra of `(V, ℒ)`, then `φ(A)` is an anti-CIF Lie sub-superalgebra of `(V', ℒ')`
(generalizing `main.tex:590` by not requiring surjectivity of `φ` for sub-superalgebras). -/
theorem IsAntiCIFLieSubsuperalgebra.map {φ : V →ₗ[K] V'}
    (hφ : IsLieSuperalgebraAntiHom ℒ ℒ' φ)
    {A : CIFSet V} (hA : IsAntiCIFLieSubsuperalgebra K ℒ A) :
    IsAntiCIFLieSubsuperalgebra K ℒ' (A.map φ) := by
  refine ⟨hA.1.map hφ.1, fun x y ↦ ⟨?_, ?_⟩⟩
  · rw [map_mem_apply, map_mem_apply]
    refine ComplexFuzzyGrade.sSup_inf_sSup_le ?_
    rintro u ⟨a, rfl, rfl⟩ v ⟨b, rfl, rfl⟩
    have hφbr : φ (bracket ℒ a b) = -bracket ℒ' (φ a) (φ b) := hφ.2 a b
    calc A.mem a ⊓ A.mem b
        ≤ A.mem (-bracket ℒ a b) := (hA.2 a b).1
      _ = A.mem (bracket ℒ a b) := hA.1.1.mem_neg _
      _ ≤ (A.map φ).mem (φ (bracket ℒ a b)) := le_map_mem φ A _
      _ = (A.map φ).mem (-bracket ℒ' (φ a) (φ b)) := by rw [hφbr]
  · rw [map_nonMem_apply, map_nonMem_apply]
    refine ComplexFuzzyGrade.le_sInf_sup_sInf ?_
    rintro u ⟨a, rfl, rfl⟩ v ⟨b, rfl, rfl⟩
    have hφbr : φ (bracket ℒ a b) = -bracket ℒ' (φ a) (φ b) := hφ.2 a b
    calc (A.map φ).nonMem (-bracket ℒ' (φ a) (φ b))
        = (A.map φ).nonMem (φ (bracket ℒ a b)) := by rw [hφbr]
      _ ≤ A.nonMem (bracket ℒ a b) := map_nonMem_le φ A _
      _ = A.nonMem (-bracket ℒ a b) := (hA.1.1.nonMem_neg _).symm
      _ ≤ A.nonMem a ⊔ A.nonMem b := (hA.2 a b).2

/-- Proposition 4.4 (`main.tex:589–670`, ideal case): if `φ : V →ₗ[K] V'` is a
surjective Lie superalgebra anti-homomorphism and `A` is an anti-CIF ideal of `(V, ℒ)`, then
`φ(A)` is an anti-CIF ideal of `(V', ℒ')`. -/
theorem IsAntiCIFIdeal.map {φ : V →ₗ[K] V'}
    (hφ : IsLieSuperalgebraAntiHom ℒ ℒ' φ) (hsurj : Function.Surjective φ)
    {A : CIFSet V} (hA : IsAntiCIFIdeal K ℒ A) :
    IsAntiCIFIdeal K ℒ' (A.map φ) := by
  refine ⟨hA.1.map hφ.1, fun x y ↦ ⟨?_, ?_⟩⟩
  · refine sup_le ?_ ?_
    · rw [map_mem_apply, sSup_le_iff]
      rintro u ⟨a, rfl, rfl⟩
      rcases hsurj y with ⟨b, rfl⟩
      have hφbr : φ (bracket ℒ a b) = -bracket ℒ' (φ a) (φ b) := hφ.2 a b
      calc A.mem a
          ≤ A.mem a ⊔ A.mem b := le_sup_left
        _ ≤ A.mem (-bracket ℒ a b) := (hA.2 a b).1
        _ = A.mem (bracket ℒ a b) := hA.1.1.mem_neg _
        _ ≤ (A.map φ).mem (φ (bracket ℒ a b)) := le_map_mem φ A _
        _ = (A.map φ).mem (-bracket ℒ' (φ a) (φ b)) := by rw [hφbr]
    · rw [map_mem_apply, sSup_le_iff]
      rintro u ⟨b, rfl, rfl⟩
      rcases hsurj x with ⟨a, rfl⟩
      have hφbr : φ (bracket ℒ a b) = -bracket ℒ' (φ a) (φ b) := hφ.2 a b
      calc A.mem b
          ≤ A.mem a ⊔ A.mem b := le_sup_right
        _ ≤ A.mem (-bracket ℒ a b) := (hA.2 a b).1
        _ = A.mem (bracket ℒ a b) := hA.1.1.mem_neg _
        _ ≤ (A.map φ).mem (φ (bracket ℒ a b)) := le_map_mem φ A _
        _ = (A.map φ).mem (-bracket ℒ' (φ a) (φ b)) := by rw [hφbr]
  · refine le_inf ?_ ?_
    · rw [map_nonMem_apply]
      refine le_sInf ?_
      rintro u ⟨a, rfl, rfl⟩
      rcases hsurj y with ⟨b, rfl⟩
      have hφbr : φ (bracket ℒ a b) = -bracket ℒ' (φ a) (φ b) := hφ.2 a b
      calc (A.map φ).nonMem (-bracket ℒ' (φ a) (φ b))
          = (A.map φ).nonMem (φ (bracket ℒ a b)) := by rw [hφbr]
        _ ≤ A.nonMem (bracket ℒ a b) := map_nonMem_le φ A _
        _ = A.nonMem (-bracket ℒ a b) := (hA.1.1.nonMem_neg _).symm
        _ ≤ A.nonMem a ⊓ A.nonMem b := (hA.2 a b).2
        _ ≤ A.nonMem a := inf_le_left
    · rw [map_nonMem_apply]
      refine le_sInf ?_
      rintro u ⟨b, rfl, rfl⟩
      rcases hsurj x with ⟨a, rfl⟩
      have hφbr : φ (bracket ℒ a b) = -bracket ℒ' (φ a) (φ b) := hφ.2 a b
      calc (A.map φ).nonMem (-bracket ℒ' (φ a) (φ b))
          = (A.map φ).nonMem (φ (bracket ℒ a b)) := by rw [hφbr]
        _ ≤ A.nonMem (bracket ℒ a b) := map_nonMem_le φ A _
        _ = A.nonMem (-bracket ℒ a b) := (hA.1.1.nonMem_neg _).symm
        _ ≤ A.nonMem a ⊓ A.nonMem b := (hA.2 a b).2
        _ ≤ A.nonMem b := inf_le_right

/-- Theorem 4.5 (`main.tex:671–702`): if `φ : V →ₗ[K] V'` is a surjective Lie superalgebra
anti-homomorphism and `A, B` are anti-CIF ideals of `(V, ℒ)`, then `φ(A + B) = φ(A) + φ(B)` and
both are anti-CIF ideals of `(V', ℒ')`. -/
theorem IsAntiCIFIdeal.map_add {φ : V →ₗ[K] V'}
    (hφ : IsLieSuperalgebraAntiHom ℒ ℒ' φ) (hsurj : Function.Surjective φ)
    {A B : CIFSet V} (hA : IsAntiCIFIdeal K ℒ A) (hB : IsAntiCIFIdeal K ℒ B) :
    (A + B).map φ = A.map φ + B.map φ ∧ IsAntiCIFIdeal K ℒ' (A.map φ + B.map φ) := by
  have heq : (A + B).map φ = A.map φ + B.map φ := CIFSet.map_add φ A B
  have hsum_ideal : IsCIFIdeal K ℒ (A + B) :=
    ((isAntiCIFIdeal_iff_isCIFIdeal K ℒ).mp hA).add K ℒ
      ((isAntiCIFIdeal_iff_isCIFIdeal K ℒ).mp hB)
  have hsum_anti : IsAntiCIFIdeal K ℒ (A + B) :=
    (isAntiCIFIdeal_iff_isCIFIdeal K ℒ).mpr hsum_ideal
  refine ⟨heq, ?_⟩
  rw [← heq]
  exact hsum_anti.map K ℒ ℒ' hφ hsurj

end AntiHomTheorems

end Papers.arxiv_2208_05765
