module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Papers.arxiv_2208_05765.ComplexFuzzySets

/-!
# Graded Complex Intuitionistic Fuzzy Vector Subspaces, Level Cuts, and Complements

Formalization of Section 3.1 of Ameer Jaber, *On Complex Intuitionistic Fuzzy Lie
Sub-superalgebras* (`arXiv:2208.05765v2`, `main.tex`,
`lines 181–349`).

## Main declarations

- `cifExtendEven`, `cifExtendOdd`: zero/top extensions `𝔞₀` and `𝔞₁` of CIF vector subspaces
  on the even and odd homogeneous pieces `ℒ 0` and `ℒ 1` (Definition 3.1, `main.tex:183–197`).
- `IsZ2GradedCIFVectorSubspace`, `isZ2GradedCIFVectorSubspace_iff`: `ℤ₂`-graded CIF vector
  subspaces and their componentwise decomposition `λ_A(x) = λ_{A₀}(x₀) ∧ λ_{A₁}(x₁)`
  (`main.tex:197–212`).
- `IsCIFLieSubsuperalgebra`, `IsCIFIdeal`: complex intuitionistic fuzzy Lie sub-superalgebras
  and CIF ideals of a Lie superalgebra `(L, ℒ)` (`main.tex:213–218`).
- `complexFuzzyImage`, `upperLevelCut`, `lowerLevelCut`, `IsLieSubsuperalgebra`,
  `IsLieSuperideal`: image and `(t, s)`-level cuts (`main.tex:223–230`).
- `IsCIFLieSubsuperalgebra.upperLevelCut_isLieSubsuperalgebra`,
  `IsCIFLieSubsuperalgebra.lowerLevelCut_isLieSubsuperalgebra`,
  `IsCIFIdeal.upperLevelCut_isLieSuperideal`, `IsCIFIdeal.lowerLevelCut_isLieSuperideal`:
  level cuts of CIF Lie sub-superalgebras and CIF ideals (`main.tex:232–276`).
- `IsCIFLieSubsuperalgebra.memCompl`, `IsCIFLieSubsuperalgebra.nonMemCompl`,
  `IsCIFIdeal.memCompl`, `IsCIFIdeal.nonMemCompl`,
  `isCIFLieSubsuperalgebra_iff_memCompl_and_nonMemCompl`,
  `isCIFIdeal_iff_memCompl_and_nonMemCompl`: closure and characterization under `A^c` and
  `A^L` (`main.tex:282–314`).
- `isCIFLieSubsuperalgebra_of_levelCuts`, `isCIFIdeal_of_levelCuts`: reconstruction from
  non-empty level cuts (`main.tex:315–349`).

## Source correspondence

- `main.tex`: Section 3, `lines 181–349`.

## Formalization Notes

- Per `main.tex:69`, `IsCIFVectorSubspace` incorporates the standing normalization
  `λ_A(0) = 1` and `ρ_A(0) = 0`, which is used in `main.tex:196–197` for `𝔞₀ ∩ 𝔞₁` and in
  `main.tex:315` for reconstructing a normalized CIF Lie sub-superalgebra from its level cuts.
-/

public section

namespace Papers.arxiv_2208_05765

open Superalgebra CIFSet

/-! ### `ℤ₂`-graded extensions and `ℤ₂`-graded CIF vector subspaces -/

section Z2Graded
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (ℒ : ZMod 2 → Submodule K V)

/-- Extension `𝔞₀` of a CIF set `A₀` on the even piece `ℒ 0` to `V` (Definition 3.1,
`main.tex:184–188`). -/
@[expose] noncomputable def cifExtendEven (A₀ : CIFSet (ℒ 0)) : CIFSet V where
  mem x := by
    classical
    exact if hx : x ∈ ℒ 0 then A₀.mem ⟨x, hx⟩ else ⊥
  nonMem x := by
    classical
    exact if hx : x ∈ ℒ 0 then A₀.nonMem ⟨x, hx⟩ else ⊤
  radius_add_le_one x := by
    classical
    split_ifs with hx
    · exact A₀.radius_add_le_one ⟨x, hx⟩
    · simp

/-- Evaluation of `(cifExtendEven ℒ A₀).mem x` for `x ∈ ℒ 0`. -/
@[simp] theorem cifExtendEven_mem_of_mem (A₀ : CIFSet (ℒ 0)) {x : V} (hx : x ∈ ℒ 0) :
    (cifExtendEven ℒ A₀).mem x = A₀.mem ⟨x, hx⟩ := by
  classical simp [cifExtendEven, hx]

/-- Evaluation of `(cifExtendEven ℒ A₀).mem x` for `x ∉ ℒ 0`. -/
@[simp] theorem cifExtendEven_mem_of_notMem (A₀ : CIFSet (ℒ 0)) {x : V} (hx : x ∉ ℒ 0) :
    (cifExtendEven ℒ A₀).mem x = ⊥ := by
  classical simp [cifExtendEven, hx]

/-- Evaluation of `(cifExtendEven ℒ A₀).nonMem x` for `x ∈ ℒ 0`. -/
@[simp] theorem cifExtendEven_nonMem_of_mem (A₀ : CIFSet (ℒ 0)) {x : V} (hx : x ∈ ℒ 0) :
    (cifExtendEven ℒ A₀).nonMem x = A₀.nonMem ⟨x, hx⟩ := by
  classical simp [cifExtendEven, hx]

/-- Evaluation of `(cifExtendEven ℒ A₀).nonMem x` for `x ∉ ℒ 0`. -/
@[simp] theorem cifExtendEven_nonMem_of_notMem (A₀ : CIFSet (ℒ 0)) {x : V} (hx : x ∉ ℒ 0) :
    (cifExtendEven ℒ A₀).nonMem x = ⊤ := by
  classical simp [cifExtendEven, hx]

/-- Extension `𝔞₁` of a CIF set `A₁` on the odd piece `ℒ 1` to `V` (Definition 3.1,
`main.tex:189–194`). -/
@[expose] noncomputable def cifExtendOdd (A₁ : CIFSet (ℒ 1)) : CIFSet V where
  mem x := by
    classical
    exact if hx : x ∈ ℒ 1 then A₁.mem ⟨x, hx⟩ else ⊥
  nonMem x := by
    classical
    exact if hx : x ∈ ℒ 1 then A₁.nonMem ⟨x, hx⟩ else ⊤
  radius_add_le_one x := by
    classical
    split_ifs with hx
    · exact A₁.radius_add_le_one ⟨x, hx⟩
    · simp

/-- Evaluation of `(cifExtendOdd ℒ A₁).mem x` for `x ∈ ℒ 1`. -/
@[simp] theorem cifExtendOdd_mem_of_mem (A₁ : CIFSet (ℒ 1)) {x : V} (hx : x ∈ ℒ 1) :
    (cifExtendOdd ℒ A₁).mem x = A₁.mem ⟨x, hx⟩ := by
  classical simp [cifExtendOdd, hx]

/-- Evaluation of `(cifExtendOdd ℒ A₁).mem x` for `x ∉ ℒ 1`. -/
@[simp] theorem cifExtendOdd_mem_of_notMem (A₁ : CIFSet (ℒ 1)) {x : V} (hx : x ∉ ℒ 1) :
    (cifExtendOdd ℒ A₁).mem x = ⊥ := by
  classical simp [cifExtendOdd, hx]

/-- Evaluation of `(cifExtendOdd ℒ A₁).nonMem x` for `x ∈ ℒ 1`. -/
@[simp] theorem cifExtendOdd_nonMem_of_mem (A₁ : CIFSet (ℒ 1)) {x : V} (hx : x ∈ ℒ 1) :
    (cifExtendOdd ℒ A₁).nonMem x = A₁.nonMem ⟨x, hx⟩ := by
  classical simp [cifExtendOdd, hx]

/-- Evaluation of `(cifExtendOdd ℒ A₁).nonMem x` for `x ∉ ℒ 1`. -/
@[simp] theorem cifExtendOdd_nonMem_of_notMem (A₁ : CIFSet (ℒ 1)) {x : V} (hx : x ∉ ℒ 1) :
    (cifExtendOdd ℒ A₁).nonMem x = ⊤ := by
  classical simp [cifExtendOdd, hx]

/-- If `A₀` is a CIF vector subspace of `ℒ 0`, then `cifExtendEven ℒ A₀` is a CIF vector subspace
of `V` (`main.tex:195`). -/
theorem isCIFVectorSubspace_cifExtendEven {A₀ : CIFSet (ℒ 0)}
    (hA₀ : IsCIFVectorSubspace K A₀) : IsCIFVectorSubspace K (cifExtendEven ℒ A₀) := by
  refine ⟨⟨?_, ?_⟩, fun x y ↦ ⟨?_, ?_⟩, fun α x ↦ ⟨?_, ?_⟩⟩
  · rw [cifExtendEven_mem_of_mem ℒ A₀ (zero_mem _)]; exact hA₀.mem_zero
  · rw [cifExtendEven_nonMem_of_mem ℒ A₀ (zero_mem _)]; exact hA₀.nonMem_zero
  · by_cases hx : x ∈ ℒ 0 <;> by_cases hy : y ∈ ℒ 0
    · simp only [cifExtendEven_mem_of_mem ℒ A₀ hx, cifExtendEven_mem_of_mem ℒ A₀ hy,
        cifExtendEven_mem_of_mem ℒ A₀ (add_mem hx hy)]
      exact (hA₀.2.1 ⟨x, hx⟩ ⟨y, hy⟩).1
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
  · by_cases hx : x ∈ ℒ 0 <;> by_cases hy : y ∈ ℒ 0
    · simp only [cifExtendEven_nonMem_of_mem ℒ A₀ hx, cifExtendEven_nonMem_of_mem ℒ A₀ hy,
        cifExtendEven_nonMem_of_mem ℒ A₀ (add_mem hx hy)]
      exact (hA₀.2.1 ⟨x, hx⟩ ⟨y, hy⟩).2
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
  · by_cases hx : x ∈ ℒ 0
    · simp only [cifExtendEven_mem_of_mem ℒ A₀ hx,
        cifExtendEven_mem_of_mem ℒ A₀ (Submodule.smul_mem _ α hx)]
      exact (hA₀.2.2 α ⟨x, hx⟩).1
    · simp [hx]
  · by_cases hx : x ∈ ℒ 0
    · simp only [cifExtendEven_nonMem_of_mem ℒ A₀ hx,
        cifExtendEven_nonMem_of_mem ℒ A₀ (Submodule.smul_mem _ α hx)]
      exact (hA₀.2.2 α ⟨x, hx⟩).2
    · simp [hx]

/-- If `A₁` is a CIF vector subspace of `ℒ 1`, then `cifExtendOdd ℒ A₁` is a CIF vector subspace
of `V` (`main.tex:195`). -/
theorem isCIFVectorSubspace_cifExtendOdd {A₁ : CIFSet (ℒ 1)}
    (hA₁ : IsCIFVectorSubspace K A₁) : IsCIFVectorSubspace K (cifExtendOdd ℒ A₁) := by
  refine ⟨⟨?_, ?_⟩, fun x y ↦ ⟨?_, ?_⟩, fun α x ↦ ⟨?_, ?_⟩⟩
  · rw [cifExtendOdd_mem_of_mem ℒ A₁ (zero_mem _)]; exact hA₁.mem_zero
  · rw [cifExtendOdd_nonMem_of_mem ℒ A₁ (zero_mem _)]; exact hA₁.nonMem_zero
  · by_cases hx : x ∈ ℒ 1 <;> by_cases hy : y ∈ ℒ 1
    · simp only [cifExtendOdd_mem_of_mem ℒ A₁ hx, cifExtendOdd_mem_of_mem ℒ A₁ hy,
        cifExtendOdd_mem_of_mem ℒ A₁ (add_mem hx hy)]
      exact (hA₁.2.1 ⟨x, hx⟩ ⟨y, hy⟩).1
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
  · by_cases hx : x ∈ ℒ 1 <;> by_cases hy : y ∈ ℒ 1
    · simp only [cifExtendOdd_nonMem_of_mem ℒ A₁ hx, cifExtendOdd_nonMem_of_mem ℒ A₁ hy,
        cifExtendOdd_nonMem_of_mem ℒ A₁ (add_mem hx hy)]
      exact (hA₁.2.1 ⟨x, hx⟩ ⟨y, hy⟩).2
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
  · by_cases hx : x ∈ ℒ 1
    · simp only [cifExtendOdd_mem_of_mem ℒ A₁ hx,
        cifExtendOdd_mem_of_mem ℒ A₁ (Submodule.smul_mem _ α hx)]
      exact (hA₁.2.2 α ⟨x, hx⟩).1
    · simp [hx]
  · by_cases hx : x ∈ ℒ 1
    · simp only [cifExtendOdd_nonMem_of_mem ℒ A₁ hx,
        cifExtendOdd_nonMem_of_mem ℒ A₁ (Submodule.smul_mem _ α hx)]
      exact (hA₁.2.2 α ⟨x, hx⟩).2
    · simp [hx]

variable [DirectSum.Decomposition ℒ]

/-- Disjointness `𝔞₀ ⊓ 𝔞₁ = (1, 0)` at `0` and `(0, 1)` off `0` (`main.tex:196–197`). -/
theorem isCIFDirectSum_cifExtend {A₀ : CIFSet (ℒ 0)} {A₁ : CIFSet (ℒ 1)}
    (hA₀ : IsCIFVectorSubspace K A₀) (hA₁ : IsCIFVectorSubspace K A₁) :
    IsCIFDirectSum (cifExtendEven ℒ A₀) (cifExtendOdd ℒ A₁) := by
  refine ⟨⟨?_, ?_⟩, fun x hx0 ↦ ?_⟩
  · rw [CIFSet.inf_mem, cifExtendEven_mem_of_mem ℒ A₀ (zero_mem _),
      cifExtendOdd_mem_of_mem ℒ A₁ (zero_mem _)]
    exact inf_eq_top_iff.mpr ⟨hA₀.mem_zero, hA₁.mem_zero⟩
  · rw [CIFSet.inf_nonMem, cifExtendEven_nonMem_of_mem ℒ A₀ (zero_mem _),
      cifExtendOdd_nonMem_of_mem ℒ A₁ (zero_mem _)]
    exact sup_eq_bot_iff.mpr ⟨hA₀.nonMem_zero, hA₁.nonMem_zero⟩
  · by_cases hx : x ∈ ℒ 0
    · have hx1 : x ∉ ℒ 1 := fun h1 ↦ hx0 (eq_zero_of_mem_of_mem_add_one ℒ hx h1)
      simp [hx, hx1]
    · simp [hx]

/-- Remark 3.2(1) (`main.tex:198–208`): membership of `A₀ ⊕ A₁ = 𝔞₀ + 𝔞₁` evaluates at `x` as
`A₀.mem (x₀) ⊓ A₁.mem (x₁)`. -/
theorem cifExtend_add_mem_apply (A₀ : CIFSet (ℒ 0)) (A₁ : CIFSet (ℒ 1)) (x : V) :
    (cifExtendEven ℒ A₀ + cifExtendOdd ℒ A₁).mem x =
      A₀.mem (DirectSum.decompose ℒ x 0) ⊓ A₁.mem (DirectSum.decompose ℒ x 1) := by
  apply le_antisymm
  · rw [CIFSet.add_mem_apply, sSup_le_iff]
    rintro u ⟨a, b, hab, rfl⟩
    by_cases ha : a ∈ ℒ 0
    · by_cases hb : b ∈ ℒ 1
      · have h0 : DirectSum.decompose ℒ x 0 = ⟨a, ha⟩ := Subtype.ext <| by
          rw [← proj_apply, ← hab, map_add, proj_of_mem_same ℒ ha,
            proj_of_mem_ne ℒ hb (by decide : (1 : ZMod 2) ≠ 0), add_zero]
        have h1 : DirectSum.decompose ℒ x 1 = ⟨b, hb⟩ := Subtype.ext <| by
          rw [← proj_apply, ← hab, map_add,
            proj_of_mem_ne ℒ ha (by decide : (0 : ZMod 2) ≠ 1),
            proj_of_mem_same ℒ hb, zero_add]
        simp [ha, hb, h0, h1]
      · simp [hb]
    · simp [ha]
  · have hsum : (DirectSum.decompose ℒ x 0 : V) + (DirectSum.decompose ℒ x 1 : V) = x :=
      proj_zero_add_proj_one ℒ x
    have hle := CIFSet.le_add_mem (cifExtendEven ℒ A₀) (cifExtendOdd ℒ A₁)
      (DirectSum.decompose ℒ x 0 : V) (DirectSum.decompose ℒ x 1 : V)
    rw [hsum, cifExtendEven_mem_of_mem ℒ A₀ (DirectSum.decompose ℒ x 0).2,
      cifExtendOdd_mem_of_mem ℒ A₁ (DirectSum.decompose ℒ x 1).2] at hle
    exact hle

/-- Remark 3.2(1) (`main.tex:198–208`): non-membership of `A₀ ⊕ A₁ = 𝔞₀ + 𝔞₁` evaluates at `x`
as `A₀.nonMem (x₀) ⊔ A₁.nonMem (x₁)`. -/
theorem cifExtend_add_nonMem_apply (A₀ : CIFSet (ℒ 0)) (A₁ : CIFSet (ℒ 1)) (x : V) :
    (cifExtendEven ℒ A₀ + cifExtendOdd ℒ A₁).nonMem x =
      A₀.nonMem (DirectSum.decompose ℒ x 0) ⊔ A₁.nonMem (DirectSum.decompose ℒ x 1) := by
  apply le_antisymm
  · have hsum : (DirectSum.decompose ℒ x 0 : V) + (DirectSum.decompose ℒ x 1 : V) = x :=
      proj_zero_add_proj_one ℒ x
    have hle := CIFSet.add_nonMem_le (cifExtendEven ℒ A₀) (cifExtendOdd ℒ A₁)
      (DirectSum.decompose ℒ x 0 : V) (DirectSum.decompose ℒ x 1 : V)
    rw [hsum, cifExtendEven_nonMem_of_mem ℒ A₀ (DirectSum.decompose ℒ x 0).2,
      cifExtendOdd_nonMem_of_mem ℒ A₁ (DirectSum.decompose ℒ x 1).2] at hle
    exact hle
  · rw [CIFSet.add_nonMem_apply, le_sInf_iff]
    rintro u ⟨a, b, hab, rfl⟩
    by_cases ha : a ∈ ℒ 0
    · by_cases hb : b ∈ ℒ 1
      · have h0 : DirectSum.decompose ℒ x 0 = ⟨a, ha⟩ := Subtype.ext <| by
          rw [← proj_apply, ← hab, map_add, proj_of_mem_same ℒ ha,
            proj_of_mem_ne ℒ hb (by decide : (1 : ZMod 2) ≠ 0), add_zero]
        have h1 : DirectSum.decompose ℒ x 1 = ⟨b, hb⟩ := Subtype.ext <| by
          rw [← proj_apply, ← hab, map_add,
            proj_of_mem_ne ℒ ha (by decide : (0 : ZMod 2) ≠ 1),
            proj_of_mem_same ℒ hb, zero_add]
        simp [ha, hb, h0, h1]
      · simp [hb]
    · simp [ha]

end Z2Graded

/-- A CIF vector subspace `A` of `(V, ℒ)` is `ℤ₂`-graded (`main.tex:197`) if it decomposes as
`A = A₀ ⊕ A₁ = 𝔞₀ + 𝔞₁` for CIF vector subspaces `A₀` of `ℒ 0` and `A₁` of `ℒ 1`. -/
@[expose] def IsZ2GradedCIFVectorSubspace (K : Type*) {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (ℒ : ZMod 2 → Submodule K V) (A : CIFSet V) : Prop :=
  IsCIFVectorSubspace K A ∧
    ∃ (A₀ : CIFSet (ℒ 0)) (A₁ : CIFSet (ℒ 1)),
      IsCIFVectorSubspace K A₀ ∧ IsCIFVectorSubspace K A₁ ∧
        A = cifExtendEven ℒ A₀ + cifExtendOdd ℒ A₁

section Z2GradedCharacterization
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (ℒ : ZMod 2 → Submodule K V) [DirectSum.Decomposition ℒ]

/-- Characterization of `IsZ2GradedCIFVectorSubspace K ℒ A` in terms of homogeneous projections
`proj ℒ 0 x` and `proj ℒ 1 x` (`main.tex:205–212`). -/
theorem isZ2GradedCIFVectorSubspace_iff {A : CIFSet V} :
    IsZ2GradedCIFVectorSubspace K ℒ A ↔
      IsCIFVectorSubspace K A ∧
        ∀ x : V,
          A.mem x = A.mem (proj ℒ 0 x) ⊓ A.mem (proj ℒ 1 x) ∧
            A.nonMem x = A.nonMem (proj ℒ 0 x) ⊔ A.nonMem (proj ℒ 1 x) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hA, A₀, A₁, hA₀, hA₁, rfl⟩
    refine ⟨hA, fun x ↦ ⟨?_, ?_⟩⟩
    · have h0 : DirectSum.decompose ℒ (proj ℒ 0 x) 0 = DirectSum.decompose ℒ x 0 :=
        Subtype.ext <| by rw [← proj_apply, proj_proj_self, proj_apply]
      have h1 : DirectSum.decompose ℒ (proj ℒ 0 x) 1 = 0 :=
        Subtype.ext <| by
          rw [← proj_apply, proj_proj_of_ne ℒ (by decide : (1 : ZMod 2) ≠ 0), Submodule.coe_zero]
      have g0 : DirectSum.decompose ℒ (proj ℒ 1 x) 0 = 0 :=
        Subtype.ext <| by
          rw [← proj_apply, proj_proj_of_ne ℒ (by decide : (0 : ZMod 2) ≠ 1), Submodule.coe_zero]
      have g1 : DirectSum.decompose ℒ (proj ℒ 1 x) 1 = DirectSum.decompose ℒ x 1 :=
        Subtype.ext <| by rw [← proj_apply, proj_proj_self, proj_apply]
      simp only [cifExtend_add_mem_apply, h0, h1, g0, g1, hA₀.mem_zero, hA₁.mem_zero,
        inf_top_eq, top_inf_eq]
    · have h0 : DirectSum.decompose ℒ (proj ℒ 0 x) 0 = DirectSum.decompose ℒ x 0 :=
        Subtype.ext <| by rw [← proj_apply, proj_proj_self, proj_apply]
      have h1 : DirectSum.decompose ℒ (proj ℒ 0 x) 1 = 0 :=
        Subtype.ext <| by
          rw [← proj_apply, proj_proj_of_ne ℒ (by decide : (1 : ZMod 2) ≠ 0), Submodule.coe_zero]
      have g0 : DirectSum.decompose ℒ (proj ℒ 1 x) 0 = 0 :=
        Subtype.ext <| by
          rw [← proj_apply, proj_proj_of_ne ℒ (by decide : (0 : ZMod 2) ≠ 1), Submodule.coe_zero]
      have g1 : DirectSum.decompose ℒ (proj ℒ 1 x) 1 = DirectSum.decompose ℒ x 1 :=
        Subtype.ext <| by rw [← proj_apply, proj_proj_self, proj_apply]
      simp [cifExtend_add_nonMem_apply, h0, h1, g0, g1, hA₀.nonMem_zero, hA₁.nonMem_zero]
  · rintro ⟨hA, hproj⟩
    refine ⟨hA, A.comap (ℒ 0).subtype, A.comap (ℒ 1).subtype,
      hA.comap (ℒ 0).subtype, hA.comap (ℒ 1).subtype, ?_⟩
    refine CIFSet.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_)
    · rw [cifExtend_add_mem_apply, CIFSet.comap_mem, CIFSet.comap_mem,
        Submodule.coe_subtype, Submodule.coe_subtype, ← proj_apply, ← proj_apply]
      exact (hproj x).1
    · rw [cifExtend_add_nonMem_apply, CIFSet.comap_nonMem, CIFSet.comap_nonMem,
        Submodule.coe_subtype, Submodule.coe_subtype, ← proj_apply, ← proj_apply]
      exact (hproj x).2

end Z2GradedCharacterization

/-! ### CIF Lie sub-superalgebras, CIF ideals, and level cuts -/

section CIFLieSuperalgebra
variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (ℒ : ZMod 2 → Submodule K V) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

/-- Complex intuitionistic fuzzy (CIF) Lie sub-superalgebra of `(V, ℒ)` (`main.tex:213–217`). -/
@[expose] def IsCIFLieSubsuperalgebra (A : CIFSet V) : Prop :=
  IsZ2GradedCIFVectorSubspace K ℒ A ∧
    ∀ x y : V,
      A.mem x ⊓ A.mem y ≤ A.mem (LieSuperalgebra.bracket ℒ x y) ∧
        A.nonMem (LieSuperalgebra.bracket ℒ x y) ≤ A.nonMem x ⊔ A.nonMem y

/-- Complex intuitionistic fuzzy (CIF) ideal of `(V, ℒ)` (`main.tex:217–218`). -/
@[expose] def IsCIFIdeal (A : CIFSet V) : Prop :=
  IsZ2GradedCIFVectorSubspace K ℒ A ∧
    ∀ x y : V,
      A.mem x ⊔ A.mem y ≤ A.mem (LieSuperalgebra.bracket ℒ x y) ∧
        A.nonMem (LieSuperalgebra.bracket ℒ x y) ≤ A.nonMem x ⊓ A.nonMem y

/-- Every CIF ideal of `(V, ℒ)` is a CIF Lie sub-superalgebra (`main.tex:217–218`). -/
theorem IsCIFIdeal.isCIFLieSubsuperalgebra {A : CIFSet V} (hA : IsCIFIdeal K ℒ A) :
    IsCIFLieSubsuperalgebra K ℒ A :=
  ⟨hA.1, fun x y ↦
    ⟨inf_le_sup.trans (hA.2 x y).1, (hA.2 x y).2.trans inf_le_sup⟩⟩

/-- Ordinary `ℤ₂`-graded Lie sub-superalgebra predicate on `Submodule K V` (`main.tex:233`). -/
@[expose] def IsLieSubsuperalgebra (S : Submodule K V) : Prop :=
  IsGradedSubmodule ℒ S ∧ ∀ x ∈ S, ∀ y ∈ S, LieSuperalgebra.bracket ℒ x y ∈ S

/-- Ordinary `ℤ₂`-graded Lie superideal predicate on `Submodule K V` (`main.tex:233`). -/
@[expose] def IsLieSuperideal (S : Submodule K V) : Prop :=
  IsGradedSubmodule ℒ S ∧ ∀ x y : V, (x ∈ S ∨ y ∈ S) → LieSuperalgebra.bracket ℒ x y ∈ S

/-- Every Lie superideal is a Lie sub-superalgebra. -/
theorem IsLieSuperideal.isLieSubsuperalgebra {S : Submodule K V} (hS : IsLieSuperideal K ℒ S) :
    IsLieSubsuperalgebra K ℒ S :=
  ⟨hS.1, fun x hx _ _ ↦ hS.2 x _ (Or.inl hx)⟩

end CIFLieSuperalgebra

section LevelCuts
variable {V : Type*}

/-- Image `Im(λ) ⊆ [0, 1] × [0, 1]` of a complex fuzzy membership function `λ` (`main.tex:224`). -/
@[expose] def complexFuzzyImage (μ : V → ComplexFuzzyGrade) : Set ComplexFuzzyGrade :=
  Set.range μ

/-- Upper `(t, s)`-level cut `U(λ, (t, s)) = {x ∈ V | (t, s) ≤ λ(x)}` (`main.tex:228`). -/
@[expose] def upperLevelCut (μ : V → ComplexFuzzyGrade) (p : ComplexFuzzyGrade) : Set V :=
  {x : V | p ≤ μ x}

/-- Membership in `upperLevelCut μ p`. -/
@[simp, grind =] theorem mem_upperLevelCut {μ : V → ComplexFuzzyGrade} {p : ComplexFuzzyGrade}
    {x : V} : x ∈ upperLevelCut μ p ↔ p ≤ μ x := Iff.rfl

/-- Lower `(t, s)`-level cut `L(λ, (t, s)) = {x ∈ V | λ(x) ≤ (t, s)}` (`main.tex:229`). -/
@[expose] def lowerLevelCut (μ : V → ComplexFuzzyGrade) (p : ComplexFuzzyGrade) : Set V :=
  {x : V | μ x ≤ p}

/-- Membership in `lowerLevelCut μ p`. -/
@[simp, grind =] theorem mem_lowerLevelCut {μ : V → ComplexFuzzyGrade} {p : ComplexFuzzyGrade}
    {x : V} : x ∈ lowerLevelCut μ p ↔ μ x ≤ p := Iff.rfl

end LevelCuts

section LevelCutTheorems
variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Upper `(t, s)`-level cut of a CIF vector subspace as a `K`-submodule when `p ≤ A.mem 0`. -/
@[expose] def IsCIFVectorSubspace.upperLevelCutSubmodule {A : CIFSet V}
    (hA : IsCIFVectorSubspace K A) (p : ComplexFuzzyGrade) (hp : p ≤ A.mem 0) :
    Submodule K V where
  carrier := upperLevelCut A.mem p
  zero_mem' := hp
  add_mem' hx hy := (le_inf hx hy).trans (hA.2.1 _ _).1
  smul_mem' α _ hx := hx.trans (hA.2.2 α _).1

/-- Lower `(t, s)`-level cut of a CIF vector subspace as a `K`-submodule when `A.nonMem 0 ≤ p`. -/
@[expose] def IsCIFVectorSubspace.lowerLevelCutSubmodule {A : CIFSet V}
    (hA : IsCIFVectorSubspace K A) (p : ComplexFuzzyGrade) (hp : A.nonMem 0 ≤ p) :
    Submodule K V where
  carrier := lowerLevelCut A.nonMem p
  zero_mem' := hp
  add_mem' hx hy := (hA.2.1 _ _).2.trans (sup_le hx hy)
  smul_mem' α _ hx := (hA.2.2 α _).2.trans hx

variable (ℒ : ZMod 2 → Submodule K V) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

/-- Theorem 3.6 (`main.tex:232–276`, upper level cut for sub-superalgebras): if `A` is a CIF Lie
sub-superalgebra of `(V, ℒ)` and `p ∈ Im(λ_A) ∩ Im(ρ_A)`, then `U(λ_A, p)` is a Lie
sub-superalgebra of `(V, ℒ)`. -/
theorem IsCIFLieSubsuperalgebra.upperLevelCut_isLieSubsuperalgebra {A : CIFSet V}
    (hA : IsCIFLieSubsuperalgebra K ℒ A) {p : ComplexFuzzyGrade}
    (hp : p ∈ complexFuzzyImage A.mem ∩ complexFuzzyImage A.nonMem) :
    IsLieSubsuperalgebra K ℒ
      (IsCIFVectorSubspace.upperLevelCutSubmodule K hA.1.1 p (by
        rcases hp.1 with ⟨x₀, rfl⟩
        rw [hA.1.1.mem_zero]
        exact le_top)) := by
  have hproj := (isZ2GradedCIFVectorSubspace_iff ℒ).mp hA.1
  refine ⟨fun i x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · change p ≤ A.mem (proj ℒ i x)
    have hmem : p ≤ A.mem (proj ℒ 0 x) ⊓ A.mem (proj ℒ 1 x) := (hproj.2 x).1 ▸ hx
    rcases eq_zero_or_eq_one i with rfl | rfl
    · exact hmem.trans inf_le_left
    · exact hmem.trans inf_le_right
  · change p ≤ A.mem (LieSuperalgebra.bracket ℒ x y)
    exact (le_inf hx hy).trans (hA.2 x y).1

/-- Theorem 3.6 (`main.tex:232–276`, lower level cut for sub-superalgebras): if `A` is a CIF Lie
sub-superalgebra of `(V, ℒ)` and `p ∈ Im(λ_A) ∩ Im(ρ_A)`, then `L(ρ_A, p)` is a Lie
sub-superalgebra of `(V, ℒ)`. -/
theorem IsCIFLieSubsuperalgebra.lowerLevelCut_isLieSubsuperalgebra {A : CIFSet V}
    (hA : IsCIFLieSubsuperalgebra K ℒ A) {p : ComplexFuzzyGrade}
    (hp : p ∈ complexFuzzyImage A.mem ∩ complexFuzzyImage A.nonMem) :
    IsLieSubsuperalgebra K ℒ
      (IsCIFVectorSubspace.lowerLevelCutSubmodule K hA.1.1 p (by
        rcases hp.2 with ⟨x₀, rfl⟩
        rw [hA.1.1.nonMem_zero]
        exact bot_le)) := by
  have hproj := (isZ2GradedCIFVectorSubspace_iff ℒ).mp hA.1
  refine ⟨fun i x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · change A.nonMem (proj ℒ i x) ≤ p
    have hmem : A.nonMem (proj ℒ 0 x) ⊔ A.nonMem (proj ℒ 1 x) ≤ p := (hproj.2 x).2 ▸ hx
    rcases eq_zero_or_eq_one i with rfl | rfl
    · exact le_sup_left.trans hmem
    · exact le_sup_right.trans hmem
  · change A.nonMem (LieSuperalgebra.bracket ℒ x y) ≤ p
    exact (hA.2 x y).2.trans (sup_le hx hy)

/-- Theorem 3.6 (`main.tex:232–276`, upper level cut for ideals): if `A` is a CIF ideal of
`(V, ℒ)` and `p ∈ Im(λ_A) ∩ Im(ρ_A)`, then `U(λ_A, p)` is a Lie superideal of `(V, ℒ)`. -/
theorem IsCIFIdeal.upperLevelCut_isLieSuperideal {A : CIFSet V}
    (hA : IsCIFIdeal K ℒ A) {p : ComplexFuzzyGrade}
    (hp : p ∈ complexFuzzyImage A.mem ∩ complexFuzzyImage A.nonMem) :
    IsLieSuperideal K ℒ
      (IsCIFVectorSubspace.upperLevelCutSubmodule K hA.1.1 p (by
        rcases hp.1 with ⟨x₀, rfl⟩
        rw [hA.1.1.mem_zero]
        exact le_top)) := by
  refine ⟨(hA.isCIFLieSubsuperalgebra.upperLevelCut_isLieSubsuperalgebra K ℒ hp).1,
    fun x y hxy ↦ ?_⟩
  change p ≤ A.mem (LieSuperalgebra.bracket ℒ x y)
  rcases hxy with hx | hy
  · exact (hx.trans le_sup_left).trans (hA.2 x y).1
  · exact (hy.trans le_sup_right).trans (hA.2 x y).1

/-- Theorem 3.6 (`main.tex:232–276`, lower level cut for ideals): if `A` is a CIF ideal of
`(V, ℒ)` and `p ∈ Im(λ_A) ∩ Im(ρ_A)`, then `L(ρ_A, p)` is a Lie superideal of `(V, ℒ)`. -/
theorem IsCIFIdeal.lowerLevelCut_isLieSuperideal {A : CIFSet V}
    (hA : IsCIFIdeal K ℒ A) {p : ComplexFuzzyGrade}
    (hp : p ∈ complexFuzzyImage A.mem ∩ complexFuzzyImage A.nonMem) :
    IsLieSuperideal K ℒ
      (IsCIFVectorSubspace.lowerLevelCutSubmodule K hA.1.1 p (by
        rcases hp.2 with ⟨x₀, rfl⟩
        rw [hA.1.1.nonMem_zero]
        exact bot_le)) := by
  refine ⟨(hA.isCIFLieSubsuperalgebra.lowerLevelCut_isLieSubsuperalgebra K ℒ hp).1,
    fun x y hxy ↦ ?_⟩
  change A.nonMem (LieSuperalgebra.bracket ℒ x y) ≤ p
  rcases hxy with hx | hy
  · exact (hA.2 x y).2.trans (inf_le_left.trans hx)
  · exact (hA.2 x y).2.trans (inf_le_right.trans hy)

/-! ### Complements `A^c` and `A^L` and level-cut reconstruction -/

omit [LieSuperalgebra K ℒ] in
private theorem isZ2GradedCIFVectorSubspace_memCompl {A : CIFSet V}
    (hA : IsZ2GradedCIFVectorSubspace K ℒ A) :
    IsZ2GradedCIFVectorSubspace K ℒ A.memCompl := by
  rw [isZ2GradedCIFVectorSubspace_iff] at hA ⊢
  refine ⟨⟨⟨by simp [hA.1.mem_zero], by simp [hA.1.mem_zero]⟩,
    fun x y ↦ ⟨(hA.1.2.1 x y).1, ?_⟩,
    fun α x ↦ ⟨(hA.1.2.2 α x).1, ?_⟩⟩, fun x ↦ ⟨(hA.2 x).1, ?_⟩⟩
  · simp only [CIFSet.memCompl_nonMem, ← ComplexFuzzyGrade.polarCompl_inf,
      ComplexFuzzyGrade.polarCompl_le_polarCompl_iff]
    exact (hA.1.2.1 x y).1
  · simp only [CIFSet.memCompl_nonMem, ComplexFuzzyGrade.polarCompl_le_polarCompl_iff]
    exact (hA.1.2.2 α x).1
  · simp only [CIFSet.memCompl_nonMem, ← ComplexFuzzyGrade.polarCompl_inf]
    exact congrArg ComplexFuzzyGrade.polarCompl (hA.2 x).1

omit [LieSuperalgebra K ℒ] in
private theorem isZ2GradedCIFVectorSubspace_nonMemCompl {A : CIFSet V}
    (hA : IsZ2GradedCIFVectorSubspace K ℒ A) :
    IsZ2GradedCIFVectorSubspace K ℒ A.nonMemCompl := by
  rw [isZ2GradedCIFVectorSubspace_iff] at hA ⊢
  refine ⟨⟨⟨by simp [hA.1.nonMem_zero], by simp [hA.1.nonMem_zero]⟩,
    fun x y ↦ ⟨?_, (hA.1.2.1 x y).2⟩,
    fun α x ↦ ⟨?_, (hA.1.2.2 α x).2⟩⟩, fun x ↦ ⟨?_, (hA.2 x).2⟩⟩
  · simp only [CIFSet.nonMemCompl_mem, ← ComplexFuzzyGrade.polarCompl_sup,
      ComplexFuzzyGrade.polarCompl_le_polarCompl_iff]
    exact (hA.1.2.1 x y).2
  · simp only [CIFSet.nonMemCompl_mem, ComplexFuzzyGrade.polarCompl_le_polarCompl_iff]
    exact (hA.1.2.2 α x).2
  · simp only [CIFSet.nonMemCompl_mem, ← ComplexFuzzyGrade.polarCompl_sup]
    exact congrArg ComplexFuzzyGrade.polarCompl (hA.2 x).2

/-- Theorem 3.8(1) (`main.tex:283`): if `A` is a CIF Lie sub-superalgebra of `(V, ℒ)`, then so
is `A^c = (λ_A, λ_A^c)`. -/
theorem IsCIFLieSubsuperalgebra.memCompl {A : CIFSet V}
    (hA : IsCIFLieSubsuperalgebra K ℒ A) : IsCIFLieSubsuperalgebra K ℒ A.memCompl := by
  refine ⟨isZ2GradedCIFVectorSubspace_memCompl K ℒ hA.1, fun x y ↦ ⟨(hA.2 x y).1, ?_⟩⟩
  simp only [CIFSet.memCompl_nonMem, ← ComplexFuzzyGrade.polarCompl_inf,
    ComplexFuzzyGrade.polarCompl_le_polarCompl_iff]
  exact (hA.2 x y).1

/-- Theorem 3.8(2) (`main.tex:284`): if `A` is a CIF Lie sub-superalgebra of `(V, ℒ)`, then so
is `A^L = (ρ_A^c, ρ_A)`. -/
theorem IsCIFLieSubsuperalgebra.nonMemCompl {A : CIFSet V}
    (hA : IsCIFLieSubsuperalgebra K ℒ A) : IsCIFLieSubsuperalgebra K ℒ A.nonMemCompl := by
  refine ⟨isZ2GradedCIFVectorSubspace_nonMemCompl K ℒ hA.1, fun x y ↦ ⟨?_, (hA.2 x y).2⟩⟩
  simp only [CIFSet.nonMemCompl_mem, ← ComplexFuzzyGrade.polarCompl_sup,
    ComplexFuzzyGrade.polarCompl_le_polarCompl_iff]
  exact (hA.2 x y).2

/-- Theorem 3.8(1) (`main.tex:283`, ideal case): if `A` is a CIF ideal of `(V, ℒ)`, then so is
`A^c = (λ_A, λ_A^c)`. -/
theorem IsCIFIdeal.memCompl {A : CIFSet V}
    (hA : IsCIFIdeal K ℒ A) : IsCIFIdeal K ℒ A.memCompl := by
  refine ⟨isZ2GradedCIFVectorSubspace_memCompl K ℒ hA.1, fun x y ↦ ⟨(hA.2 x y).1, ?_⟩⟩
  simp only [CIFSet.memCompl_nonMem, ← ComplexFuzzyGrade.polarCompl_sup,
    ComplexFuzzyGrade.polarCompl_le_polarCompl_iff]
  exact (hA.2 x y).1

/-- Theorem 3.8(2) (`main.tex:284`, ideal case): if `A` is a CIF ideal of `(V, ℒ)`, then so is
`A^L = (ρ_A^c, ρ_A)`. -/
theorem IsCIFIdeal.nonMemCompl {A : CIFSet V}
    (hA : IsCIFIdeal K ℒ A) : IsCIFIdeal K ℒ A.nonMemCompl := by
  refine ⟨isZ2GradedCIFVectorSubspace_nonMemCompl K ℒ hA.1, fun x y ↦ ⟨?_, (hA.2 x y).2⟩⟩
  simp only [CIFSet.nonMemCompl_mem, ← ComplexFuzzyGrade.polarCompl_inf,
    ComplexFuzzyGrade.polarCompl_le_polarCompl_iff]
  exact (hA.2 x y).2

/-- Theorem 3.9 (`main.tex:312–314`, sub-superalgebra case): `A` is a CIF Lie sub-superalgebra
of `(V, ℒ)` if and only if both `A^c` and `A^L` are CIF Lie sub-superalgebras of `(V, ℒ)`. -/
theorem isCIFLieSubsuperalgebra_iff_memCompl_and_nonMemCompl {A : CIFSet V} :
    IsCIFLieSubsuperalgebra K ℒ A ↔
      IsCIFLieSubsuperalgebra K ℒ A.memCompl ∧ IsCIFLieSubsuperalgebra K ℒ A.nonMemCompl := by
  refine ⟨fun hA ↦ ⟨hA.memCompl, hA.nonMemCompl⟩, fun ⟨hc, hL⟩ ↦ ?_⟩
  refine ⟨?_, fun x y ↦ ⟨(hc.2 x y).1, (hL.2 x y).2⟩⟩
  have hc1 := (isZ2GradedCIFVectorSubspace_iff ℒ).mp hc.1
  have hL1 := (isZ2GradedCIFVectorSubspace_iff ℒ).mp hL.1
  rw [isZ2GradedCIFVectorSubspace_iff]
  exact ⟨⟨⟨hc1.1.mem_zero, hL1.1.nonMem_zero⟩,
      fun x y ↦ ⟨(hc1.1.2.1 x y).1, (hL1.1.2.1 x y).2⟩,
      fun α x ↦ ⟨(hc1.1.2.2 α x).1, (hL1.1.2.2 α x).2⟩⟩,
    fun x ↦ ⟨(hc1.2 x).1, (hL1.2 x).2⟩⟩

/-- Theorem 3.9 (`main.tex:312–314`, ideal case): `A` is a CIF ideal of `(V, ℒ)` if and only if
both `A^c` and `A^L` are CIF ideals of `(V, ℒ)`. -/
theorem isCIFIdeal_iff_memCompl_and_nonMemCompl {A : CIFSet V} :
    IsCIFIdeal K ℒ A ↔ IsCIFIdeal K ℒ A.memCompl ∧ IsCIFIdeal K ℒ A.nonMemCompl := by
  refine ⟨fun hA ↦ ⟨hA.memCompl, hA.nonMemCompl⟩, fun ⟨hc, hL⟩ ↦ ?_⟩
  refine ⟨?_, fun x y ↦ ⟨(hc.2 x y).1, (hL.2 x y).2⟩⟩
  have hc1 := (isZ2GradedCIFVectorSubspace_iff ℒ).mp hc.1
  have hL1 := (isZ2GradedCIFVectorSubspace_iff ℒ).mp hL.1
  rw [isZ2GradedCIFVectorSubspace_iff]
  exact ⟨⟨⟨hc1.1.mem_zero, hL1.1.nonMem_zero⟩,
      fun x y ↦ ⟨(hc1.1.2.1 x y).1, (hL1.1.2.1 x y).2⟩,
      fun α x ↦ ⟨(hc1.1.2.2 α x).1, (hL1.1.2.2 α x).2⟩⟩,
    fun x ↦ ⟨(hc1.2 x).1, (hL1.2 x).2⟩⟩

omit [LieSuperalgebra K ℒ] in
private theorem isZ2GradedCIFVectorSubspace_of_levelCuts {A : CIFSet V}
    (h0 : A.mem 0 = ⊤ ∧ A.nonMem 0 = ⊥)
    (hU : ∀ p : ComplexFuzzyGrade, (upperLevelCut A.mem p).Nonempty →
      ∃ S : Submodule K V, (S : Set V) = upperLevelCut A.mem p ∧ IsGradedSubmodule ℒ S)
    (hL : ∀ p : ComplexFuzzyGrade, (lowerLevelCut A.nonMem p).Nonempty →
      ∃ S : Submodule K V, (S : Set V) = lowerLevelCut A.nonMem p ∧ IsGradedSubmodule ℒ S) :
    IsZ2GradedCIFVectorSubspace K ℒ A := by
  rw [isZ2GradedCIFVectorSubspace_iff]
  refine ⟨⟨h0, fun x y ↦ ⟨?_, ?_⟩, fun α x ↦ ⟨?_, ?_⟩⟩, fun x ↦ ⟨?_, ?_⟩⟩
  · rcases hU (A.mem x ⊓ A.mem y) ⟨x, mem_upperLevelCut.mpr inf_le_left⟩ with ⟨S, hS, _⟩
    have hx : x ∈ S := by change x ∈ (S : Set V); rw [hS]; exact mem_upperLevelCut.mpr inf_le_left
    have hy : y ∈ S := by change y ∈ (S : Set V); rw [hS]; exact mem_upperLevelCut.mpr inf_le_right
    rw [← mem_upperLevelCut, ← hS]; exact S.add_mem hx hy
  · rcases hL (A.nonMem x ⊔ A.nonMem y) ⟨x, mem_lowerLevelCut.mpr le_sup_left⟩ with ⟨S, hS, _⟩
    have hx : x ∈ S := by change x ∈ (S : Set V); rw [hS]; exact mem_lowerLevelCut.mpr le_sup_left
    have hy : y ∈ S := by change y ∈ (S : Set V); rw [hS]; exact mem_lowerLevelCut.mpr le_sup_right
    rw [← mem_lowerLevelCut, ← hS]; exact S.add_mem hx hy
  · rcases hU (A.mem x) ⟨x, mem_upperLevelCut.mpr le_rfl⟩ with ⟨S, hS, _⟩
    have hx : x ∈ S := by change x ∈ (S : Set V); rw [hS]; exact mem_upperLevelCut.mpr le_rfl
    rw [← mem_upperLevelCut, ← hS]; exact S.smul_mem α hx
  · rcases hL (A.nonMem x) ⟨x, mem_lowerLevelCut.mpr le_rfl⟩ with ⟨S, hS, _⟩
    have hx : x ∈ S := by change x ∈ (S : Set V); rw [hS]; exact mem_lowerLevelCut.mpr le_rfl
    rw [← mem_lowerLevelCut, ← hS]; exact S.smul_mem α hx
  · apply le_antisymm
    · rcases hU (A.mem x) ⟨x, mem_upperLevelCut.mpr le_rfl⟩ with ⟨S, hS, hgr⟩
      have hx : x ∈ S := by change x ∈ (S : Set V); rw [hS]; exact mem_upperLevelCut.mpr le_rfl
      have h0' : A.mem x ≤ A.mem (proj ℒ 0 x) := by rw [← mem_upperLevelCut, ← hS]; exact hgr 0 x hx
      have h1' : A.mem x ≤ A.mem (proj ℒ 1 x) := by rw [← mem_upperLevelCut, ← hS]; exact hgr 1 x hx
      exact le_inf h0' h1'
    · rcases hU (A.mem (proj ℒ 0 x) ⊓ A.mem (proj ℒ 1 x))
        ⟨proj ℒ 0 x, mem_upperLevelCut.mpr inf_le_left⟩ with ⟨S, hS, _⟩
      have h0' : proj ℒ 0 x ∈ S := by
        change proj ℒ 0 x ∈ (S : Set V); rw [hS]; exact mem_upperLevelCut.mpr inf_le_left
      have h1' : proj ℒ 1 x ∈ S := by
        change proj ℒ 1 x ∈ (S : Set V); rw [hS]; exact mem_upperLevelCut.mpr inf_le_right
      have hsum : proj ℒ 0 x + proj ℒ 1 x ∈ S := S.add_mem h0' h1'
      rw [proj_zero_add_proj_one] at hsum
      rw [← mem_upperLevelCut, ← hS]; exact hsum
  · apply le_antisymm
    · rcases hL (A.nonMem (proj ℒ 0 x) ⊔ A.nonMem (proj ℒ 1 x))
        ⟨proj ℒ 0 x, mem_lowerLevelCut.mpr le_sup_left⟩ with ⟨S, hS, _⟩
      have h0' : proj ℒ 0 x ∈ S := by
        change proj ℒ 0 x ∈ (S : Set V); rw [hS]; exact mem_lowerLevelCut.mpr le_sup_left
      have h1' : proj ℒ 1 x ∈ S := by
        change proj ℒ 1 x ∈ (S : Set V); rw [hS]; exact mem_lowerLevelCut.mpr le_sup_right
      have hsum : proj ℒ 0 x + proj ℒ 1 x ∈ S := S.add_mem h0' h1'
      rw [proj_zero_add_proj_one] at hsum
      rw [← mem_lowerLevelCut, ← hS]; exact hsum
    · rcases hL (A.nonMem x) ⟨x, mem_lowerLevelCut.mpr le_rfl⟩ with ⟨S, hS, hgr⟩
      have hx : x ∈ S := by change x ∈ (S : Set V); rw [hS]; exact mem_lowerLevelCut.mpr le_rfl
      have h0' : A.nonMem (proj ℒ 0 x) ≤ A.nonMem x := by
        rw [← mem_lowerLevelCut, ← hS]; exact hgr 0 x hx
      have h1' : A.nonMem (proj ℒ 1 x) ≤ A.nonMem x := by
        rw [← mem_lowerLevelCut, ← hS]; exact hgr 1 x hx
      exact sup_le h0' h1'

/-- Theorem 3.10 (`main.tex:315–349`, sub-superalgebra case): if all non-empty upper level cuts
of `A.mem` and lower level cuts of `A.nonMem` are Lie sub-superalgebras of `(V, ℒ)` (with
`A.mem 0 = ⊤` and `A.nonMem 0 = ⊥` per `main.tex:69`), then `A` is a CIF Lie sub-superalgebra
of `(V, ℒ)`. -/
theorem isCIFLieSubsuperalgebra_of_levelCuts {A : CIFSet V}
    (h0 : A.mem 0 = ⊤ ∧ A.nonMem 0 = ⊥)
    (hU : ∀ p : ComplexFuzzyGrade, (upperLevelCut A.mem p).Nonempty →
      ∃ S : Submodule K V, (S : Set V) = upperLevelCut A.mem p ∧ IsLieSubsuperalgebra K ℒ S)
    (hL : ∀ p : ComplexFuzzyGrade, (lowerLevelCut A.nonMem p).Nonempty →
      ∃ S : Submodule K V, (S : Set V) = lowerLevelCut A.nonMem p ∧ IsLieSubsuperalgebra K ℒ S) :
    IsCIFLieSubsuperalgebra K ℒ A := by
  refine ⟨isZ2GradedCIFVectorSubspace_of_levelCuts K ℒ h0
    (fun p hp ↦ let ⟨S, hS, hsub⟩ := hU p hp; ⟨S, hS, hsub.1⟩)
    (fun p hp ↦ let ⟨S, hS, hsub⟩ := hL p hp; ⟨S, hS, hsub.1⟩), fun x y ↦ ⟨?_, ?_⟩⟩
  · rcases hU (A.mem x ⊓ A.mem y) ⟨x, mem_upperLevelCut.mpr inf_le_left⟩ with ⟨S, hS, hsub⟩
    have hx : x ∈ S := by change x ∈ (S : Set V); rw [hS]; exact mem_upperLevelCut.mpr inf_le_left
    have hy : y ∈ S := by change y ∈ (S : Set V); rw [hS]; exact mem_upperLevelCut.mpr inf_le_right
    rw [← mem_upperLevelCut, ← hS]; exact hsub.2 x hx y hy
  · rcases hL (A.nonMem x ⊔ A.nonMem y) ⟨x, mem_lowerLevelCut.mpr le_sup_left⟩ with ⟨S, hS, hsub⟩
    have hx : x ∈ S := by change x ∈ (S : Set V); rw [hS]; exact mem_lowerLevelCut.mpr le_sup_left
    have hy : y ∈ S := by change y ∈ (S : Set V); rw [hS]; exact mem_lowerLevelCut.mpr le_sup_right
    rw [← mem_lowerLevelCut, ← hS]; exact hsub.2 x hx y hy

/-- Theorem 3.10 (`main.tex:315–349`, ideal case): if all non-empty upper level cuts of `A.mem`
and lower level cuts of `A.nonMem` are Lie superideals of `(V, ℒ)` (with `A.mem 0 = ⊤` and
`A.nonMem 0 = ⊥` per `main.tex:69`), then `A` is a CIF ideal of `(V, ℒ)`. -/
theorem isCIFIdeal_of_levelCuts {A : CIFSet V}
    (h0 : A.mem 0 = ⊤ ∧ A.nonMem 0 = ⊥)
    (hU : ∀ p : ComplexFuzzyGrade, (upperLevelCut A.mem p).Nonempty →
      ∃ S : Submodule K V, (S : Set V) = upperLevelCut A.mem p ∧ IsLieSuperideal K ℒ S)
    (hL : ∀ p : ComplexFuzzyGrade, (lowerLevelCut A.nonMem p).Nonempty →
      ∃ S : Submodule K V, (S : Set V) = lowerLevelCut A.nonMem p ∧ IsLieSuperideal K ℒ S) :
    IsCIFIdeal K ℒ A := by
  refine ⟨isZ2GradedCIFVectorSubspace_of_levelCuts K ℒ h0
    (fun p hp ↦ let ⟨S, hS, hid⟩ := hU p hp; ⟨S, hS, hid.1⟩)
    (fun p hp ↦ let ⟨S, hS, hid⟩ := hL p hp; ⟨S, hS, hid.1⟩), fun x y ↦ ⟨?_, ?_⟩⟩
  · refine sup_le ?_ ?_
    · rcases hU (A.mem x) ⟨x, mem_upperLevelCut.mpr le_rfl⟩ with ⟨S, hS, hid⟩
      have hx : x ∈ S := by change x ∈ (S : Set V); rw [hS]; exact mem_upperLevelCut.mpr le_rfl
      rw [← mem_upperLevelCut, ← hS]; exact hid.2 x y (Or.inl hx)
    · rcases hU (A.mem y) ⟨y, mem_upperLevelCut.mpr le_rfl⟩ with ⟨S, hS, hid⟩
      have hy : y ∈ S := by change y ∈ (S : Set V); rw [hS]; exact mem_upperLevelCut.mpr le_rfl
      rw [← mem_upperLevelCut, ← hS]; exact hid.2 x y (Or.inr hy)
  · refine le_inf ?_ ?_
    · rcases hL (A.nonMem x) ⟨x, mem_lowerLevelCut.mpr le_rfl⟩ with ⟨S, hS, hid⟩
      have hx : x ∈ S := by change x ∈ (S : Set V); rw [hS]; exact mem_lowerLevelCut.mpr le_rfl
      rw [← mem_lowerLevelCut, ← hS]; exact hid.2 x y (Or.inl hx)
    · rcases hL (A.nonMem y) ⟨y, mem_lowerLevelCut.mpr le_rfl⟩ with ⟨S, hS, hid⟩
      have hy : y ∈ S := by change y ∈ (S : Set V); rw [hS]; exact mem_lowerLevelCut.mpr le_rfl
      rw [← mem_lowerLevelCut, ← hS]; exact hid.2 x y (Or.inr hy)

end LevelCutTheorems

end Papers.arxiv_2208_05765
