module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heide Gluesing-Luerssen, Benjamin Jany,
   "Representability of the Direct Sum of $q$-Matroids", arXiv:2211.11626,
   https://arxiv.org/abs/2211.11626, DOI: https://doi.org/10.1007/s10801-025-01438-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.QMatroid.Basic
public import PaperLib.Combinatorics.QMatroid.PartialSpread
public import PaperLib.Combinatorics.QMatroid.Representable
public import PaperLib.Combinatorics.QMatroid.Union
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2211_11626.Defs
public import Papers.arxiv_2211_11626.PavingObstruction

import PaperLib.InformationTheory.Coding.Gabidulin
import PaperLib.InformationTheory.Coding.LinearizedGabidulin
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Counterexample to Direct-Sum Representability over All Field Extensions (`E-DSNonRepr1`)

This module formalizes Proposition `E-DSNonRepr1` of Gluesing-Luerssen and Jany (2025): the
4-dimensional rank-`2` binary $q$-matroid `M₁ = ofMatrix (ZMod 2) (g₁Matrix ω)` over `F₄` is a
2-spread paving $q$-matroid whose representing matrices over any field extension `K / ZMod 2` are
classified up to `GL₂(K)` left multiplication by `g₁Matrix β` (`β^2 + β + 1 = 0`), and whose
direct sum `M₁.directSum M₁` is non-representable over every field extension `K / ZMod 2`.

## Main declarations

- `Papers.arxiv_2211_11626.g₁Matrix`, `Papers.arxiv_2211_11626.g₁Matrix_def`,
  `Papers.arxiv_2211_11626.g₁MatrixConj`, `Papers.arxiv_2211_11626.g₁MatrixConj_def`,
  `Papers.arxiv_2211_11626.g₁MatrixConj_eq_g₁Matrix_add_one`,
  `Papers.arxiv_2211_11626.exists_root_quadratic_of_card_eq_four`,
  `Papers.arxiv_2211_11626.exists_root_quadratic_galoisField_two_two`: representing matrices over
  `F₄` and existence of primitive quadratic roots of `X^2 + X + 1`.
- `Papers.arxiv_2211_11626.yMat1`, `Papers.arxiv_2211_11626.yMat1_def`,
  `Papers.arxiv_2211_11626.yMat2`, `Papers.arxiv_2211_11626.yMat2_def`,
  `Papers.arxiv_2211_11626.yMat3`, `Papers.arxiv_2211_11626.yMat3_def`,
  `Papers.arxiv_2211_11626.yMat4`, `Papers.arxiv_2211_11626.yMat4_def`,
  `Papers.arxiv_2211_11626.yMat5`, `Papers.arxiv_2211_11626.yMat5_def`,
  `Papers.arxiv_2211_11626.pavingSpreadSet`, `Papers.arxiv_2211_11626.pavingSpreadSet_def`,
  `Papers.arxiv_2211_11626.pavingSpreadSet_finrank`,
  `Papers.arxiv_2211_11626.pavingSpreadSet_isPartialSpread`,
  `Papers.arxiv_2211_11626.pavingSpreadSet_pairwise_inf`,
  `Papers.arxiv_2211_11626.pavingSpreadSet_isSpread`,
  `Papers.arxiv_2211_11626.pavingSpreadSet_ncard`,
  `Papers.arxiv_2211_11626.ofMatrix_g₁Matrix_eq_ofPavingFamily`,
  `Papers.arxiv_2211_11626.ofMatrix_g₁Matrix_rank`,
  `Papers.arxiv_2211_11626.ofMatrix_g₁Matrix_isPaving`,
  `Papers.arxiv_2211_11626.ofMatrix_g₁MatrixConj_eq`: Step 1 identifying `M₁` with the rank-`2`
  2-spread paving $q$-matroid on `Fin 4 → ZMod 2`.
- `Papers.arxiv_2211_11626.ofMatrix_eq_g₁Matrix_iff`: Step 2 classifying all `2 × 4`
  representing matrices of `M₁` over any extension `K / ZMod 2`.
- `Papers.arxiv_2211_11626.directSum_g₁Matrix_not_isRepresentable`,
  `Papers.arxiv_2211_11626.exists_galoisField_four_directSum_nonRepresentable`,
  `Papers.arxiv_2211_11626.exists_galoisField_four_directSum_nonRepresentable_galoisField`:
  Step 3 proving non-representability of `M₁.directSum M₁` over every extension `K / ZMod 2`.

## Source correspondence

In `main.tex`:
- Proposition `E-DSNonRepr1` (L611–679):
  - Matrix `G₁` and conjugate `Ĝ₁` (L614, L640): `g₁Matrix`, `g₁MatrixConj`.
  - Step 1 (`(e-cVMat)`, `(e-rhoG)`, L624–644): `yMat1`–`yMat5`, `pavingSpreadSet`,
    `ofMatrix_g₁Matrix_eq_ofPavingFamily`, `ofMatrix_g₁Matrix_rank`, `ofMatrix_g₁Matrix_isPaving`,
    `ofMatrix_g₁MatrixConj_eq`.
  - Step 2 (L645–670): `ofMatrix_eq_g₁Matrix_iff`.
  - Step 3 (L672–679): `directSum_g₁Matrix_not_isRepresentable`,
    `exists_galoisField_four_directSum_nonRepresentable`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2211_11626

open QMatroid Submodule
open scoped Matrix

/-! ### 1. Representing Matrices `G₁`, `Ĝ₁` and Quadratic Roots in Characteristic `2` -/

section MatrixDefs

/-- The `2 × 4` matrix `G₁(ω) = [[1, ω, 0, ω + 1], [0, 0, 1, ω]]` over a ring `K`
(`E-DSNonRepr1`, L614). -/
@[expose] def g₁Matrix {K : Type*} [Ring K] (ω : K) : Matrix (Fin 2) (Fin 4) K :=
  !![1, ω, 0, ω + 1; 0, 0, 1, ω]

/-- Unfolded definition of `g₁Matrix`. -/
theorem g₁Matrix_def {K : Type*} [Ring K] (ω : K) :
    g₁Matrix ω = !![1, ω, 0, ω + 1; 0, 0, 1, ω] := rfl

/-- The conjugate `2 × 4` matrix `Ĝ₁(ω) = [[1, ω + 1, 0, ω], [0, 0, 1, ω + 1]]` over a ring `K`
(`E-DSNonRepr1`, L640). -/
@[expose] def g₁MatrixConj {K : Type*} [Ring K] (ω : K) : Matrix (Fin 2) (Fin 4) K :=
  !![1, ω + 1, 0, ω; 0, 0, 1, ω + 1]

/-- Unfolded definition of `g₁MatrixConj`. -/
theorem g₁MatrixConj_def {K : Type*} [Ring K] (ω : K) :
    g₁MatrixConj ω = !![1, ω + 1, 0, ω; 0, 0, 1, ω + 1] := rfl

/-- Over characteristic `2`, replacing `ω` by `ω + 1` turns `g₁Matrix ω` into `g₁MatrixConj ω`. -/
theorem g₁MatrixConj_eq_g₁Matrix_add_one {K : Type*} [Ring K] [CharP K 2] (ω : K) :
    g₁MatrixConj ω = g₁Matrix (ω + 1) := by
  have htwo : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g₁MatrixConj_def, g₁Matrix_def, add_assoc, htwo]

/-- Every `4`-element field contains a root of `X^2 + X + 1 = 0`. -/
theorem exists_root_quadratic_of_card_eq_four {F₄ : Type*} [Field F₄] [Fintype F₄]
    (hcard : Fintype.card F₄ = 4) : ∃ ω : F₄, ω ^ 2 + ω + 1 = 0 := by
  classical
  have hne : ({0, 1} : Finset F₄) ≠ Finset.univ := fun h ↦ by
    have hcard_eq := congrArg Finset.card h
    rw [Finset.card_univ, hcard] at hcard_eq
    have hle := Finset.card_le_two (a := (0 : F₄)) (b := 1)
    omega
  obtain ⟨ω, -, hω_not⟩ :=
    Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr hne)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hω_not
  have hpow : (Units.mk0 ω hω_not.1) ^ 3 = 1 := by
    have hcardu : Fintype.card F₄ˣ = 3 := by rw [Fintype.card_units, hcard]
    simpa [hcardu] using (pow_card_eq_one (x := Units.mk0 ω hω_not.1))
  have hω3 : ω ^ 3 = 1 := congrArg Units.val hpow
  have hmul : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
    calc (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hω3
  exact ⟨ω, (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hω_not.2)⟩

/-- `GaloisField 2 2` contains a root `ω` of `ω^2 + ω + 1 = 0`. -/
theorem exists_root_quadratic_galoisField_two_two :
    ∃ ω : GaloisField 2 2, ω ^ 2 + ω + 1 = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    decide
  exact exists_root_quadratic_of_card_eq_four hcard

end MatrixDefs

/-! ### 2. Char-2 Helpers and Step 1: 2-Spread Paving (`(e-cVMat)`, `(e-rhoG)`) -/

section Step1SpreadPaving

private lemma charP_two_of_algebra (K : Type*) [Field K] [Algebra (ZMod 2) K] : CharP K 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2

private lemma ne_zero_and_ne_one_of_sq_add_add_one {K : Type*} [Field K] [CharP K 2]
    {ω : K} (hω : ω ^ 2 + ω + 1 = 0) : ω ≠ 0 ∧ ω ≠ 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [h0, zero_pow (by decide), zero_add, zero_add] at hω
    exact one_ne_zero hω
  · rw [h1, one_pow, add_assoc, CharTwo.add_self_eq_zero (1 : K), add_zero] at hω
    exact one_ne_zero hω

private lemma smul_one_add_smul_eq_zero_iff {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {ω : K} (hω : ω ^ 2 + ω + 1 = 0) (a b : ZMod 2) :
    a • (1 : K) + b • ω = 0 ↔ a = 0 ∧ b = 0 := by
  have : CharP K 2 := charP_two_of_algebra K
  obtain ⟨hω0, hω1⟩ := ne_zero_and_ne_one_of_sq_add_add_one hω
  have hz2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  constructor
  · intro h
    rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · simp only [zero_smul, zero_add, one_smul] at h
      exact absurd h hω0
    · simp only [one_smul, zero_smul, add_zero] at h
      exact absurd h one_ne_zero
    · simp only [one_smul] at h
      have h' : ω = 1 := by
        calc ω = (1 + 1) + ω := by rw [CharTwo.add_self_eq_zero, zero_add]
          _ = 1 + (1 + ω) := by ring
          _ = 1 := by rw [h, add_zero]
      exact absurd h' hω1
  · rintro ⟨rfl, rfl⟩
    simp

private lemma mem_span_one_omega_iff {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (ω z : K) :
    z ∈ Submodule.span (ZMod 2) ({1, ω} : Set K) ↔
      z = 0 ∨ z = 1 ∨ z = ω ∨ z = ω + 1 := by
  rw [Submodule.mem_span_pair]
  have hz2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  constructor
  · rintro ⟨a, b, rfl⟩
    rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (Or.inr (by simp [add_comm])))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 1, by simp [add_comm]⟩

private lemma inv_mul_mem_four {K : Type*} [Field K] [CharP K 2] {ω a b : K}
    (hω : ω ^ 2 + ω + 1 = 0)
    (ha : a = 0 ∨ a = 1 ∨ a = ω ∨ a = ω + 1)
    (hb : b = 1 ∨ b = ω ∨ b = ω + 1) :
    b⁻¹ * a = 0 ∨ b⁻¹ * a = 1 ∨ b⁻¹ * a = ω ∨ b⁻¹ * a = ω + 1 := by
  obtain ⟨hω0, hω1⟩ := ne_zero_and_ne_one_of_sq_add_add_one hω
  have hω1_ne : ω + 1 ≠ 0 := fun h ↦ hω1 <| by
    calc ω = ω + (1 + 1) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (ω + 1) + 1 := by ring
      _ = 1 := by rw [h, zero_add]
  have hmul : ω * (ω + 1) = 1 := by
    calc ω * (ω + 1) = (ω ^ 2 + ω + 1) - 1 := by ring
      _ = -1 := by rw [hω, zero_sub]
      _ = 1 := CharTwo.neg_eq (1 : K)
  have hω_inv : ω⁻¹ = ω + 1 := inv_eq_of_mul_eq_one_right hmul
  have hω1_inv : (ω + 1)⁻¹ = ω := inv_eq_of_mul_eq_one_right (mul_comm ω (ω + 1) ▸ hmul)
  have hω_sq : ω * ω = ω + 1 := by
    have h0 : ω * ω + (ω + 1) = 0 := by simpa [sq, add_assoc] using hω
    exact eq_neg_of_add_eq_zero_left h0 |>.trans (CharTwo.neg_eq (ω + 1))
  have hω1_sq : (ω + 1) * (ω + 1) = ω := by
    calc (ω + 1) * (ω + 1) = ω * ω + (ω + ω) + 1 := by ring
      _ = (ω + 1) + 0 + 1 := by rw [hω_sq, CharTwo.add_self_eq_zero]
      _ = ω + (1 + 1) := by ring
      _ = ω := by rw [CharTwo.add_self_eq_zero (1 : K), add_zero]
  rcases hb with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl | rfl
  · exact Or.inl (mul_zero _)
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inr (Or.inr (Or.inl (by simp)))
  · exact Or.inr (Or.inr (Or.inr (by simp)))
  · exact Or.inl (mul_zero _)
  · exact Or.inr (Or.inr (Or.inr (by simp [hω_inv])))
  · exact Or.inr (Or.inl (inv_mul_cancel₀ hω0))
  · exact Or.inr (Or.inr (Or.inl (by rw [hω_inv, hω1_sq])))
  · exact Or.inl (mul_zero _)
  · exact Or.inr (Or.inr (Or.inl (by simp [hω1_inv])))
  · exact Or.inr (Or.inr (Or.inr (by rw [hω1_inv, hω_sq])))
  · exact Or.inr (Or.inl (inv_mul_cancel₀ hω1_ne))

private lemma rank_le_one_of_det_eq_zero {K : Type*} [Field K]
    {A : Matrix (Fin 2) (Fin 2) K} (hdet : A.det = 0) : A.rank ≤ 1 := by
  have hnot_inj : ¬ Function.Injective A.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det A, hdet]
    exact not_isUnit_zero
  have hne : A.rank ≠ 2 := fun hrk ↦
    hnot_inj ((Matrix.rank_eq_card_iff_mulVec_injective A).mp (hrk.trans (Fintype.card_fin 2).symm))
  have hle : A.rank ≤ 2 := A.rank_le_card_height.trans_eq (Fintype.card_fin 2)
  omega

private lemma det_eq_zero_of_rank_le_one {K : Type*} [Field K]
    {A : Matrix (Fin 2) (Fin 2) K} (hrk : A.rank ≤ 1) : A.det = 0 := by
  by_contra hdet
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hdet)
  have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hrk2 : A.rank = 2 :=
    (Matrix.rank_eq_card_iff_mulVec_injective A).mpr hinj |>.trans (Fintype.card_fin 2)
  omega

private lemma one_le_rank_of_ne_zero {K : Type*} [Field K] {m n : Type*} [Fintype n]
    {A : Matrix m n K} (i : m) (j : n) (hij : A i j ≠ 0) : 1 ≤ A.rank := by
  have : Module.Finite K ↥(Submodule.span K (Set.range A.col)) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  by_contra hlt
  have h0 : A.rank = 0 := by omega
  rw [Matrix.rank_eq_finrank_span_cols, finrank_eq_zero] at h0
  have hcol : A.col j ∈ Submodule.span K (Set.range A.col) := Submodule.subset_span ⟨j, rfl⟩
  rw [h0, Submodule.mem_bot] at hcol
  exact hij (congrFun hcol i)

/-- First spread-plane generator matrix `Y₁` from `(e-cVMat)` (`main.tex` L627). -/
@[expose] def yMat1 : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  !![1, 0, 0, 0; 0, 1, 0, 0]

/-- Unfolded definition of `yMat1`. -/
theorem yMat1_def : yMat1 = !![1, 0, 0, 0; 0, 1, 0, 0] := rfl

/-- Second spread-plane generator matrix `Y₂` from `(e-cVMat)` (`main.tex` L627). -/
@[expose] def yMat2 : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  !![1, 0, 1, 1; 0, 1, 0, 1]

/-- Unfolded definition of `yMat2`. -/
theorem yMat2_def : yMat2 = !![1, 0, 1, 1; 0, 1, 0, 1] := rfl

/-- Third spread-plane generator matrix `Y₃` from `(e-cVMat)` (`main.tex` L628). -/
@[expose] def yMat3 : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  !![1, 0, 0, 1; 0, 0, 1, 1]

/-- Unfolded definition of `yMat3`. -/
theorem yMat3_def : yMat3 = !![1, 0, 0, 1; 0, 0, 1, 1] := rfl

/-- Fourth spread-plane generator matrix `Y₄` from `(e-cVMat)` (`main.tex` L628). -/
@[expose] def yMat4 : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  !![0, 1, 1, 0; 0, 0, 0, 1]

/-- Unfolded definition of `yMat4`. -/
theorem yMat4_def : yMat4 = !![0, 1, 1, 0; 0, 0, 0, 1] := rfl

/-- Fifth spread-plane generator matrix `Y₅` from `(e-cVMat)` (`main.tex` L629). -/
@[expose] def yMat5 : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  !![1, 1, 0, 1; 0, 0, 1, 0]

/-- Unfolded definition of `yMat5`. -/
theorem yMat5_def : yMat5 = !![1, 1, 0, 1; 0, 0, 1, 0] := rfl

/-- The 5-plane spread `𝒱 = {rowsp(Y₁), ..., rowsp(Y₅)}` in `Fin 4 → ZMod 2` (`(e-cVMat)`). -/
@[expose] def pavingSpreadSet : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)) :=
  { Submodule.span (ZMod 2) (Set.range yMat1),
    Submodule.span (ZMod 2) (Set.range yMat2),
    Submodule.span (ZMod 2) (Set.range yMat3),
    Submodule.span (ZMod 2) (Set.range yMat4),
    Submodule.span (ZMod 2) (Set.range yMat5) }

/-- Unfolded definition of `pavingSpreadSet`. -/
theorem pavingSpreadSet_def :
    pavingSpreadSet =
      { Submodule.span (ZMod 2) (Set.range yMat1),
        Submodule.span (ZMod 2) (Set.range yMat2),
        Submodule.span (ZMod 2) (Set.range yMat3),
        Submodule.span (ZMod 2) (Set.range yMat4),
        Submodule.span (ZMod 2) (Set.range yMat5) } := rfl

private lemma finrank_span_row_two_of_coords (Y : Matrix (Fin 2) (Fin 4) (ZMod 2))
    (j₀ j₁ : Fin 4)
    (h00 : Y 0 j₀ = 1) (h01 : Y 1 j₀ = 0) (h10 : Y 0 j₁ = 0) (h11 : Y 1 j₁ = 1) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range Y)) = 2 := by
  have hli : LinearIndependent (ZMod 2) (fun i : Fin 2 ↦ Y i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have e0 := congrFun hc j₀
    have e1 := congrFun hc j₁
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, h00, h01, h10, h11, mul_one, mul_zero, add_zero, zero_add] at e0 e1
    fin_cases i <;> assumption
  change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (fun i : Fin 2 ↦ Y i))) = 2
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- Every subspace in `pavingSpreadSet` has `ZMod 2`-dimension `2`. -/
theorem pavingSpreadSet_finrank :
    ∀ X ∈ pavingSpreadSet, Module.finrank (ZMod 2) X = 2 := by
  rintro X (rfl | rfl | rfl | rfl | rfl)
  · exact finrank_span_row_two_of_coords yMat1 0 1 rfl rfl rfl rfl
  · exact finrank_span_row_two_of_coords yMat2 0 1 rfl rfl rfl rfl
  · exact finrank_span_row_two_of_coords yMat3 0 2 rfl rfl rfl rfl
  · exact finrank_span_row_two_of_coords yMat4 1 3 rfl rfl rfl rfl
  · exact finrank_span_row_two_of_coords yMat5 3 2 rfl rfl rfl rfl

private lemma mem_yMat1_cond {x : Fin 4 → ZMod 2}
    (hx : x ∈ Submodule.span (ZMod 2) (Set.range yMat1)) :
    x 2 = 0 ∧ x 3 = 0 := by
  have hx' : x ∈ Submodule.span (ZMod 2) (Set.range (fun i : Fin 2 ↦ yMat1 i)) := hx
  rw [Submodule.mem_span_range_iff_exists_fun] at hx'
  obtain ⟨c, rfl⟩ := hx'
  simp [Fin.sum_univ_two, yMat1_def]

private lemma mem_yMat2_cond {x : Fin 4 → ZMod 2}
    (hx : x ∈ Submodule.span (ZMod 2) (Set.range yMat2)) :
    x 2 = x 0 ∧ x 3 = x 0 + x 1 := by
  have hx' : x ∈ Submodule.span (ZMod 2) (Set.range (fun i : Fin 2 ↦ yMat2 i)) := hx
  rw [Submodule.mem_span_range_iff_exists_fun] at hx'
  obtain ⟨c, rfl⟩ := hx'
  simp [Fin.sum_univ_two, yMat2_def]

private lemma mem_yMat3_cond {x : Fin 4 → ZMod 2}
    (hx : x ∈ Submodule.span (ZMod 2) (Set.range yMat3)) :
    x 1 = 0 ∧ x 3 = x 0 + x 2 := by
  have hx' : x ∈ Submodule.span (ZMod 2) (Set.range (fun i : Fin 2 ↦ yMat3 i)) := hx
  rw [Submodule.mem_span_range_iff_exists_fun] at hx'
  obtain ⟨c, rfl⟩ := hx'
  simp [Fin.sum_univ_two, yMat3_def]

private lemma mem_yMat4_cond {x : Fin 4 → ZMod 2}
    (hx : x ∈ Submodule.span (ZMod 2) (Set.range yMat4)) :
    x 0 = 0 ∧ x 2 = x 1 := by
  have hx' : x ∈ Submodule.span (ZMod 2) (Set.range (fun i : Fin 2 ↦ yMat4 i)) := hx
  rw [Submodule.mem_span_range_iff_exists_fun] at hx'
  obtain ⟨c, rfl⟩ := hx'
  simp [Fin.sum_univ_two, yMat4_def]

private lemma mem_yMat5_cond {x : Fin 4 → ZMod 2}
    (hx : x ∈ Submodule.span (ZMod 2) (Set.range yMat5)) :
    x 1 = x 0 ∧ x 3 = x 0 := by
  have hx' : x ∈ Submodule.span (ZMod 2) (Set.range (fun i : Fin 2 ↦ yMat5 i)) := hx
  rw [Submodule.mem_span_range_iff_exists_fun] at hx'
  obtain ⟨c, rfl⟩ := hx'
  simp [Fin.sum_univ_two, yMat5_def]

private lemma spread_conds_disjoint (a b c d : ZMod 2) :
    (c = 0 ∧ d = 0 → c = a ∧ d = a + b → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧
    (c = 0 ∧ d = 0 → b = 0 ∧ d = a + c → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧
    (c = 0 ∧ d = 0 → a = 0 ∧ c = b → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧
    (c = 0 ∧ d = 0 → b = a ∧ d = a → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧
    (c = a ∧ d = a + b → b = 0 ∧ d = a + c → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧
    (c = a ∧ d = a + b → a = 0 ∧ c = b → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧
    (c = a ∧ d = a + b → b = a ∧ d = a → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧
    (b = 0 ∧ d = a + c → a = 0 ∧ c = b → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧
    (b = 0 ∧ d = a + c → b = a ∧ d = a → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧
    (a = 0 ∧ c = b → b = a ∧ d = a → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by
  have h2 : ∀ t : ZMod 2, t + t = 0 := fun t ↦ CharTwo.add_self_eq_zero t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hc, hd⟩ ⟨hc', hd'⟩
    have ha : a = 0 := hc'.symm.trans hc
    rw [ha, zero_add] at hd'
    exact ⟨ha, hd'.symm.trans hd, hc, hd⟩
  · rintro ⟨hc, hd⟩ ⟨hb, hd'⟩
    rw [hc, add_zero] at hd'
    exact ⟨hd'.symm.trans hd, hb, hc, hd⟩
  · rintro ⟨hc, hd⟩ ⟨ha, hc'⟩
    exact ⟨ha, hc'.symm.trans hc, hc, hd⟩
  · rintro ⟨hc, hd⟩ ⟨hb, hd'⟩
    have ha : a = 0 := hd'.symm.trans hd
    exact ⟨ha, hb.trans ha, hc, hd⟩
  · rintro ⟨hc, hd⟩ ⟨hb, hd'⟩
    rw [hb, add_zero] at hd
    rw [hc, h2 a] at hd'
    have ha : a = 0 := hd.symm.trans hd'
    rw [ha] at hc hd
    exact ⟨ha, hb, hc, hd⟩
  · rintro ⟨hc, hd⟩ ⟨ha, hc'⟩
    rw [ha] at hc
    have hb : b = 0 := hc'.symm.trans hc
    rw [ha, hb, zero_add] at hd
    exact ⟨ha, hb, hc, hd⟩
  · rintro ⟨hc, hd⟩ ⟨hb, hd'⟩
    rw [hb, h2 a] at hd
    have ha : a = 0 := hd'.symm.trans hd
    rw [ha] at hb hc
    exact ⟨ha, hb, hc, hd⟩
  · rintro ⟨hb, hd⟩ ⟨ha, hc⟩
    rw [ha, zero_add] at hd
    rw [hb] at hc
    exact ⟨ha, hb, hc, hd.trans hc⟩
  · rintro ⟨hb, hd⟩ ⟨hb', hd'⟩
    have ha : a = 0 := hb'.symm.trans hb
    rw [ha, zero_add] at hd
    rw [ha] at hd'
    exact ⟨ha, hb, hd.symm.trans hd', hd'⟩
  · rintro ⟨ha, hc⟩ ⟨hb, hd⟩
    rw [ha] at hb hd
    rw [hb] at hc
    exact ⟨ha, hb, hc, hd⟩

private lemma eq_zero_of_conds {x : Fin 4 → ZMod 2}
    (h : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0) : x = 0 := by
  ext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

/-- Distinct subspaces in `pavingSpreadSet` intersect trivially. -/
theorem pavingSpreadSet_isPartialSpread : IsPartialSpread 2 pavingSpreadSet := by
  refine ⟨pavingSpreadSet_finrank, ?_⟩
  rintro X (rfl | rfl | rfl | rfl | rfl) Y (rfl | rfl | rfl | rfl | rfl) hne
  all_goals first
    | exact absurd rfl hne
    | (rw [eq_bot_iff]; rintro x ⟨hx, hy⟩; exact eq_zero_of_conds (by
        have hc := spread_conds_disjoint (x 0) (x 1) (x 2) (x 3)
        first
        | exact hc.1 (mem_yMat1_cond hx) (mem_yMat2_cond hy)
        | exact hc.1 (mem_yMat1_cond hy) (mem_yMat2_cond hx)
        | exact hc.2.1 (mem_yMat1_cond hx) (mem_yMat3_cond hy)
        | exact hc.2.1 (mem_yMat1_cond hy) (mem_yMat3_cond hx)
        | exact hc.2.2.1 (mem_yMat1_cond hx) (mem_yMat4_cond hy)
        | exact hc.2.2.1 (mem_yMat1_cond hy) (mem_yMat4_cond hx)
        | exact hc.2.2.2.1 (mem_yMat1_cond hx) (mem_yMat5_cond hy)
        | exact hc.2.2.2.1 (mem_yMat1_cond hy) (mem_yMat5_cond hx)
        | exact hc.2.2.2.2.1 (mem_yMat2_cond hx) (mem_yMat3_cond hy)
        | exact hc.2.2.2.2.1 (mem_yMat2_cond hy) (mem_yMat3_cond hx)
        | exact hc.2.2.2.2.2.1 (mem_yMat2_cond hx) (mem_yMat4_cond hy)
        | exact hc.2.2.2.2.2.1 (mem_yMat2_cond hy) (mem_yMat4_cond hx)
        | exact hc.2.2.2.2.2.2.1 (mem_yMat2_cond hx) (mem_yMat5_cond hy)
        | exact hc.2.2.2.2.2.2.1 (mem_yMat2_cond hy) (mem_yMat5_cond hx)
        | exact hc.2.2.2.2.2.2.2.1 (mem_yMat3_cond hx) (mem_yMat4_cond hy)
        | exact hc.2.2.2.2.2.2.2.1 (mem_yMat3_cond hy) (mem_yMat4_cond hx)
        | exact hc.2.2.2.2.2.2.2.2.1 (mem_yMat3_cond hx) (mem_yMat5_cond hy)
        | exact hc.2.2.2.2.2.2.2.2.1 (mem_yMat3_cond hy) (mem_yMat5_cond hx)
        | exact hc.2.2.2.2.2.2.2.2.2 (mem_yMat4_cond hx) (mem_yMat5_cond hy)
        | exact hc.2.2.2.2.2.2.2.2.2 (mem_yMat4_cond hy) (mem_yMat5_cond hx)))

/-- Pairwise intersection bound `finrank (X ⊓ Y) + 2 ≤ 2` required by `ofPavingFamily`. -/
theorem pavingSpreadSet_pairwise_inf :
    pavingSpreadSet.Pairwise (fun X Y ↦ Module.finrank (ZMod 2) ↥(X ⊓ Y) + 2 ≤ 2) :=
  fun _ hX _ hY hne ↦ by
    dsimp only
    rw [pavingSpreadSet_isPartialSpread.inf_eq_bot hX hY hne, finrank_bot]

/-- `pavingSpreadSet` is a full 2-spread of `Fin 4 → ZMod 2`. -/
theorem pavingSpreadSet_isSpread : IsSpread 2 pavingSpreadSet := by
  refine ⟨pavingSpreadSet_isPartialSpread, fun x _ ↦ ?_⟩
  have hcov : ∀ a b c d : ZMod 2,
      (c = 0 ∧ d = 0) ∨ (c = a ∧ d = a + b) ∨ (b = 0 ∧ d = a + c) ∨
      (a = 0 ∧ c = b) ∨ (b = a ∧ d = a) := by decide
  have mem_span_two : ∀ (Y : Matrix (Fin 2) (Fin 4) (ZMod 2)) (u v : ZMod 2),
      u • Y 0 + v • Y 1 = x → x ∈ Submodule.span (ZMod 2) (Set.range Y) := fun Y u v huv ↦ by
    rw [← huv]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  rcases hcov (x 0) (x 1) (x 2) (x 3) with
    ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h1, h3⟩ | ⟨h0, h2⟩ | ⟨h1, h3⟩
  · refine ⟨_, Or.inl rfl, mem_span_two yMat1 (x 0) (x 1) ?_⟩
    ext i; fin_cases i <;> simp [yMat1_def, h2, h3]
  · refine ⟨_, Or.inr (Or.inl rfl), mem_span_two yMat2 (x 0) (x 1) ?_⟩
    ext i; fin_cases i <;> simp [yMat2_def, h2, h3]
  · refine ⟨_, Or.inr (Or.inr (Or.inl rfl)), mem_span_two yMat3 (x 0) (x 2) ?_⟩
    ext i; fin_cases i <;> simp [yMat3_def, h1, h3]
  · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), mem_span_two yMat4 (x 1) (x 3) ?_⟩
    ext i; fin_cases i <;> simp [yMat4_def, h0, h2]
  · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), mem_span_two yMat5 (x 0) (x 2) ?_⟩
    ext i; fin_cases i <;> simp [yMat5_def, h1, h3]

/-- `pavingSpreadSet` has cardinality `5 = 2^2 + 1`. -/
theorem pavingSpreadSet_ncard : pavingSpreadSet.ncard = 5 := by
  have h := pavingSpreadSet_isSpread.ncard_eq_sq_add_one (by rw [Module.finrank_fin_fun])
  simpa [ZMod.card] using h

private lemma matrixToLinearMap_g₁_apply_zero {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (ω : K) (x : Fin 4 → ZMod 2) :
    matrixToLinearMap (ZMod 2) (g₁Matrix ω) x 0 =
      (x 0 + x 3) • (1 : K) + (x 1 + x 3) • ω := by
  simp only [matrixToLinearMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Fin.isValue, g₁Matrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul,
    add_zero, one_mul, Algebra.smul_def, map_add, mul_one]
  ring

private lemma matrixToLinearMap_g₁_apply_one {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (ω : K) (x : Fin 4 → ZMod 2) :
    matrixToLinearMap (ZMod 2) (g₁Matrix ω) x 1 =
      (x 2) • (1 : K) + (x 3) • ω := by
  simp only [matrixToLinearMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Fin.isValue, g₁Matrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul,
    zero_add, one_mul, Algebra.smul_def, mul_one]
  rw [mul_comm]

private lemma matrixToLinearMap_g₁_injective {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    Function.Injective (matrixToLinearMap (ZMod 2) (g₁Matrix ω)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  rw [Pi.zero_apply, matrixToLinearMap_g₁_apply_zero,
    smul_one_add_smul_eq_zero_iff hω] at h0
  rw [Pi.zero_apply, matrixToLinearMap_g₁_apply_one,
    smul_one_add_smul_eq_zero_iff hω] at h1
  have hx2 : x 2 = 0 := h1.1
  have hx3 : x 3 = 0 := h1.2
  have hx0 : x 0 = 0 := by simpa [hx3] using h0.1
  have hx1 : x 1 = 0 := by simpa [hx3] using h0.2
  ext i
  fin_cases i <;> assumption

private lemma matrixToLinearMap_g₁_mem_span {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (ω : K) (x : Fin 4 → ZMod 2) (i : Fin 2) :
    matrixToLinearMap (ZMod 2) (g₁Matrix ω) x i ∈
      Submodule.span (ZMod 2) ({1, ω} : Set K) := by
  fin_cases i
  · change matrixToLinearMap (ZMod 2) (g₁Matrix ω) x 0 ∈ _
    rw [matrixToLinearMap_g₁_apply_zero]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
  · change matrixToLinearMap (ZMod 2) (g₁Matrix ω) x 1 ∈ _
    rw [matrixToLinearMap_g₁_apply_one]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))

private lemma rk_span_yMat_eq_one {F₄ : Type*} [Field F₄] [Algebra (ZMod 2) F₄]
    {ω : F₄} (hω : ω ^ 2 + ω + 1 = 0) {X : Submodule (ZMod 2) (Fin 4 → ZMod 2)}
    (hX : X ∈ pavingSpreadSet) :
    (ofMatrix (ZMod 2) (g₁Matrix ω)).rk X = 1 := by
  have : CharP F₄ 2 := charP_two_of_algebra F₄
  have htwo : (1 : F₄) + 1 = 0 := CharTwo.add_self_eq_zero 1
  obtain ⟨hω0, _⟩ := ne_zero_and_ne_one_of_sq_add_add_one hω
  have hrk_eq : ∀ (Y : Matrix (Fin 2) (Fin 4) (ZMod 2))
      (A : Matrix (Fin 2) (Fin 2) F₄),
      g₁Matrix ω * (Y.map (algebraMap (ZMod 2) F₄))ᵀ = A →
      (∃ i j, A i j ≠ 0) → A.det = 0 →
      (ofMatrix (ZMod 2) (g₁Matrix ω)).rk (Submodule.span (ZMod 2) (Set.range Y)) = 1 := by
    rintro Y A rfl ⟨i, j, hij⟩ hdet
    rw [ofMatrix_rk_rowSpace]
    exact le_antisymm (rank_le_one_of_det_eq_zero hdet) (one_le_rank_of_ne_zero i j hij)
  rcases hX with rfl | rfl | rfl | rfl | rfl
  · refine hrk_eq yMat1 _ rfl ⟨0, 0, ?_⟩ ?_
    · simp [g₁Matrix_def, yMat1_def, Matrix.mul_apply, Fin.sum_univ_four]
    · rw [Matrix.det_fin_two]
      simp [g₁Matrix_def, yMat1_def, Matrix.mul_apply, Fin.sum_univ_four]
  · refine hrk_eq yMat2 _ rfl ⟨0, 1, ?_⟩ ?_
    · simp only [g₁Matrix_def, yMat2_def, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.map_apply, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, map_zero, map_one, mul_zero, add_zero, zero_add,
        mul_one]
      rw [← add_assoc, CharTwo.add_self_eq_zero ω, zero_add]
      exact one_ne_zero
    · rw [Matrix.det_fin_two]
      simp only [g₁Matrix_def, yMat2_def, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.map_apply, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, map_zero, map_one, mul_zero, add_zero, zero_add,
        mul_one]
      calc (1 + (ω + 1)) * ω - (ω + (ω + 1)) * (1 + ω)
          = -(ω ^ 2 + ω + 1) := by ring
        _ = 0 := by rw [hω, neg_zero]
  · refine hrk_eq yMat3 _ rfl ⟨0, 0, ?_⟩ ?_
    · simp only [g₁Matrix_def, yMat3_def, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.map_apply, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, map_zero, map_one, mul_zero, add_zero, mul_one]
      rw [← add_assoc, add_comm 1 ω, add_assoc, htwo, add_zero]
      exact hω0
    · rw [Matrix.det_fin_two]
      simp only [g₁Matrix_def, yMat3_def, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.map_apply, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, map_zero, map_one, mul_zero, add_zero, zero_add,
        mul_one]
      calc (1 + (ω + 1)) * (1 + ω) - (ω + 1) * ω
          = (1 + 1) * ω + (1 + 1) := by ring
        _ = 0 := by rw [htwo]; ring
  · refine hrk_eq yMat4 _ rfl ⟨1, 0, ?_⟩ ?_
    · simp [g₁Matrix_def, yMat4_def, Matrix.mul_apply, Fin.sum_univ_four]
    · rw [Matrix.det_fin_two]
      simp only [g₁Matrix_def, yMat4_def, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.map_apply, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, map_zero, map_one, mul_zero, add_zero, zero_add,
        mul_one]
      calc ω * ω - (ω + 1) = (ω ^ 2 + ω + 1) - (1 + 1) * ω - (1 + 1) := by ring
        _ = 0 := by rw [hω, htwo]; ring
  · refine hrk_eq yMat5 _ rfl ⟨1, 1, ?_⟩ ?_
    · simp [g₁Matrix_def, yMat5_def, Matrix.mul_apply, Fin.sum_univ_four]
    · rw [Matrix.det_fin_two]
      simp only [g₁Matrix_def, yMat5_def, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.map_apply, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, map_zero, map_one, mul_zero, add_zero, zero_add,
        mul_one]
      calc 1 + ω + (ω + 1) - 0 * ω = (1 + 1) * ω + (1 + 1) := by ring
        _ = 0 := by rw [htwo]; ring

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by decide +revert

private lemma zmod2_add_eq_add_iff (a b c d : ZMod 2) : a + b = c + d ↔ b = a + c + d := by
  decide +revert

private lemma mem_yMat_span_of_map_mem_line {F₄ : Type*} [Field F₄] [Algebra (ZMod 2) F₄]
    {ω : F₄} (hω : ω ^ 2 + ω + 1 = 0)
    (V : Submodule (ZMod 2) (Fin 4 → ZMod 2))
    (hV2 : Module.finrank (ZMod 2) V = 2)
    {u : Fin 2 → F₄}
    (hu : u = ![1, 0] ∨ u = ![0, 1] ∨ u = ![1, 1] ∨ u = ![ω, 1] ∨ u = ![ω + 1, 1])
    (hsub : ∀ x ∈ V, matrixToLinearMap (ZMod 2) (g₁Matrix ω) x ∈ F₄ ∙ u) :
    V ∈ pavingSpreadSet := by
  have : CharP F₄ 2 := charP_two_of_algebra F₄
  let φ := matrixToLinearMap (ZMod 2) (g₁Matrix ω)
  have hcoord : ∀ x ∈ V, ∃ d : F₄, d • u = φ x := fun x hx ↦
    Submodule.mem_span_singleton.mp (hsub x hx)
  have eq_of_le_yMat : ∀ (Y : Matrix (Fin 2) (Fin 4) (ZMod 2)),
      Submodule.span (ZMod 2) (Set.range Y) ∈ pavingSpreadSet →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range Y)) = 2 →
      V ≤ Submodule.span (ZMod 2) (Set.range Y) →
      V ∈ pavingSpreadSet := fun Y hYmem hYdim hle ↦ by
    have hEq := Submodule.eq_of_le_of_finrank_eq hle (hV2.trans hYdim.symm)
    exact hEq ▸ hYmem
  have mem_span_two : ∀ (Y : Matrix (Fin 2) (Fin 4) (ZMod 2)) (x : Fin 4 → ZMod 2) (a b : ZMod 2),
      a • Y 0 + b • Y 1 = x → x ∈ Submodule.span (ZMod 2) (Set.range Y) := fun Y x a b hab ↦ by
    rw [← hab]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · refine eq_of_le_yMat yMat1 (Or.inl rfl) (pavingSpreadSet_finrank _ (Or.inl rfl)) ?_
    intro x hx
    obtain ⟨d, hd⟩ := hcoord x hx
    have h1 : φ x 1 = 0 := by simpa using (congrFun hd 1).symm
    rw [matrixToLinearMap_g₁_apply_one, smul_one_add_smul_eq_zero_iff hω] at h1
    refine mem_span_two yMat1 x (x 0) (x 1) ?_
    ext i; fin_cases i <;> simp [yMat1_def, h1.1, h1.2]
  · refine eq_of_le_yMat yMat5 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      (pavingSpreadSet_finrank _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) ?_
    intro x hx
    obtain ⟨d, hd⟩ := hcoord x hx
    have h0 : φ x 0 = 0 := by simpa using (congrFun hd 0).symm
    rw [matrixToLinearMap_g₁_apply_zero, smul_one_add_smul_eq_zero_iff hω] at h0
    have hx0 : x 0 = x 3 := (zmod2_add_eq_zero_iff _ _).mp h0.1
    have hx1 : x 1 = x 3 := (zmod2_add_eq_zero_iff _ _).mp h0.2
    refine mem_span_two yMat5 x (x 3) (x 2) ?_
    ext i; fin_cases i <;> simp [yMat5_def, hx0, hx1]
  · refine eq_of_le_yMat yMat3 (Or.inr (Or.inr (Or.inl rfl)))
      (pavingSpreadSet_finrank _ (Or.inr (Or.inr (Or.inl rfl)))) ?_
    intro x hx
    obtain ⟨d, hd⟩ := hcoord x hx
    have hdiff : φ x 0 - φ x 1 = 0 := by
      have ha := congrFun hd 0; have hb := congrFun hd 1
      simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, mul_one] at ha hb
      rw [← ha, ← hb, sub_self]
    have hrel : (x 0 + x 3 - x 2) • (1 : F₄) + (x 1 + x 3 - x 3) • ω = 0 := by
      rw [← hdiff, matrixToLinearMap_g₁_apply_zero, matrixToLinearMap_g₁_apply_one]
      simp only [sub_smul, add_smul]
      abel
    rw [smul_one_add_smul_eq_zero_iff hω] at hrel
    have hx1 : x 1 = 0 := by simpa using hrel.2
    have hx3 : x 3 = x 0 + x 2 := by
      have h0 := sub_eq_zero.mp hrel.1
      have h1 := (zmod2_add_eq_add_iff (x 0) (x 3) (x 2) 0).mp (by simpa using h0)
      simpa [add_comm] using h1
    refine mem_span_two yMat3 x (x 0) (x 2) ?_
    ext i; fin_cases i <;> simp [yMat3_def, hx1, hx3]
  · refine eq_of_le_yMat yMat4 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (pavingSpreadSet_finrank _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) ?_
    intro x hx
    obtain ⟨d, hd⟩ := hcoord x hx
    have hrel0 : φ x 0 = ω * φ x 1 := by
      have ha := congrFun hd 0; have hb := congrFun hd 1
      simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, mul_one] at ha hb
      rw [← ha, ← hb, mul_comm d ω]
    have hωsq : ω * ω = ω + 1 := by
      have h0 : ω * ω + (ω + 1) = 0 := by simpa [sq, add_assoc] using hω
      exact eq_neg_of_add_eq_zero_left h0 |>.trans (CharTwo.neg_eq (ω + 1))
    have hlin : (x 0 + x 3 - x 3) • (1 : F₄) + (x 1 + x 3 - (x 2 + x 3)) • ω = 0 := by
      have hdiff : φ x 0 - ω * φ x 1 = 0 := sub_eq_zero.mpr hrel0
      rw [← hdiff, matrixToLinearMap_g₁_apply_zero, matrixToLinearMap_g₁_apply_one]
      simp only [Algebra.smul_def, map_add, map_sub]
      let f : ZMod 2 → F₄ := algebraMap (ZMod 2) F₄
      symm
      change (f (x 0) + f (x 3)) * 1 + (f (x 1) + f (x 3)) * ω -
          ω * (f (x 2) * 1 + f (x 3) * ω) =
        (f (x 0) + f (x 3) - f (x 3)) * 1 +
          (f (x 1) + f (x 3) - (f (x 2) + f (x 3))) * ω
      calc (f (x 0) + f (x 3)) * 1 + (f (x 1) + f (x 3)) * ω -
              ω * (f (x 2) * 1 + f (x 3) * ω)
          = (f (x 0) + f (x 3)) + (f (x 1) + f (x 3)) * ω -
              (f (x 2) * ω + f (x 3) * (ω * ω)) := by ring
        _ = (f (x 0) + f (x 3)) + (f (x 1) + f (x 3)) * ω -
              (f (x 2) * ω + f (x 3) * (ω + 1)) := by rw [hωsq]
        _ = (f (x 0) + f (x 3) - f (x 3)) * 1 +
              (f (x 1) + f (x 3) - (f (x 2) + f (x 3))) * ω := by ring
    rw [smul_one_add_smul_eq_zero_iff hω] at hlin
    have hx0 : x 0 = 0 := by simpa using hlin.1
    have hx2 : x 2 = x 1 := by
      have h0 := sub_eq_zero.mp hlin.2
      have h1 := (zmod2_add_eq_add_iff (x 3) (x 1) (x 2) (x 3)).mp (by
        simpa [add_comm] using h0)
      have h2 : x 1 = x 2 + (x 3 + x 3) := by rw [h1]; ring
      simpa [CharTwo.add_self_eq_zero] using h2.symm
    refine mem_span_two yMat4 x (x 1) (x 3) ?_
    ext i; fin_cases i <;> simp [yMat4_def, hx0, hx2]
  · refine eq_of_le_yMat yMat2 (Or.inr (Or.inl rfl))
      (pavingSpreadSet_finrank _ (Or.inr (Or.inl rfl))) ?_
    intro x hx
    obtain ⟨d, hd⟩ := hcoord x hx
    have hmul : ω * (ω + 1) = 1 := by
      calc ω * (ω + 1) = (ω ^ 2 + ω + 1) - 1 := by ring
        _ = -1 := by rw [hω, zero_sub]
        _ = 1 := CharTwo.neg_eq (1 : F₄)
    have hrel0 : ω * φ x 0 = φ x 1 := by
      have ha := congrFun hd 0; have hb := congrFun hd 1
      simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, mul_one] at ha hb
      rw [← ha, ← hb]
      calc ω * (d * (ω + 1)) = d * (ω * (ω + 1)) := by ring
        _ = d := by rw [hmul, mul_one]
    have hωsq : ω * ω = ω + 1 := by
      have h0 : ω * ω + (ω + 1) = 0 := by simpa [sq, add_assoc] using hω
      exact eq_neg_of_add_eq_zero_left h0 |>.trans (CharTwo.neg_eq (ω + 1))
    have hlin : (x 1 + x 3 - x 2) • (1 : F₄) + (x 0 + x 1 + x 3) • ω = 0 := by
      have hdiff : ω * φ x 0 - φ x 1 = 0 := sub_eq_zero.mpr hrel0
      rw [← hdiff, matrixToLinearMap_g₁_apply_zero, matrixToLinearMap_g₁_apply_one]
      simp only [Algebra.smul_def, map_add, map_sub]
      let f : ZMod 2 → F₄ := algebraMap (ZMod 2) F₄
      symm
      change ω * ((f (x 0) + f (x 3)) * 1 + (f (x 1) + f (x 3)) * ω) -
          (f (x 2) * 1 + f (x 3) * ω) =
        (f (x 1) + f (x 3) - f (x 2)) * 1 + (f (x 0) + f (x 1) + f (x 3)) * ω
      calc ω * ((f (x 0) + f (x 3)) * 1 + (f (x 1) + f (x 3)) * ω) -
              (f (x 2) * 1 + f (x 3) * ω)
          = (f (x 0) + f (x 3)) * ω + (f (x 1) + f (x 3)) * (ω * ω) -
              (f (x 2) + f (x 3) * ω) := by ring
        _ = (f (x 0) + f (x 3)) * ω + (f (x 1) + f (x 3)) * (ω + 1) -
              (f (x 2) + f (x 3) * ω) := by rw [hωsq]
        _ = (f (x 1) + f (x 3) - f (x 2)) * 1 +
              (f (x 0) + f (x 1) + f (x 3)) * ω := by ring
    rw [smul_one_add_smul_eq_zero_iff hω] at hlin
    have hx3 : x 3 = x 0 + x 1 := ((zmod2_add_eq_zero_iff (x 0 + x 1) (x 3)).mp hlin.2).symm
    have hx2 : x 2 = x 0 := by
      have h0 := (sub_eq_zero.mp hlin.1).symm
      rw [h0, hx3]
      calc x 1 + (x 0 + x 1) = x 0 + (x 1 + x 1) := by ring
        _ = x 0 := by simp [CharTwo.add_self_eq_zero]
    refine mem_span_two yMat2 x (x 0) (x 1) ?_
    ext i; fin_cases i <;> simp [yMat2_def, hx2, hx3]

/-- Step 1 of `E-DSNonRepr1` (`(e-rhoG)`): `ofMatrix (ZMod 2) (g₁Matrix ω)` equals the rank-`2`
paving $q$-matroid associated to `pavingSpreadSet`. -/
theorem ofMatrix_g₁Matrix_eq_ofPavingFamily {F₄ : Type*} [Field F₄] [Algebra (ZMod 2) F₄]
    {ω : F₄} (hω : ω ^ 2 + ω + 1 = 0) :
    ofMatrix (ZMod 2) (g₁Matrix ω) =
      ofPavingFamily (by decide : 1 ≤ 2) pavingSpreadSet
        pavingSpreadSet_finrank pavingSpreadSet_pairwise_inf := by
  classical
  have : CharP F₄ 2 := charP_two_of_algebra F₄
  let M₁ := ofMatrix (ZMod 2) (g₁Matrix ω)
  let φ := matrixToLinearMap (ZMod 2) (g₁Matrix ω)
  have hφ_inj : Function.Injective φ := matrixToLinearMap_g₁_injective hω
  refine ext_rk fun V ↦ ?_
  change M₁.rk V = _
  have h_le_one : ∀ U : Submodule (ZMod 2) (Fin 4 → ZMod 2),
      M₁.rk U ≤ 1 → Module.finrank (ZMod 2) U ≤ 2 := fun U hUrk ↦ by
    by_cases hUbot : U = ⊥
    · subst hUbot; simp
    · obtain ⟨v₀, hv₀U, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUbot
      have hw₀ : φ v₀ ≠ 0 := fun h0 ↦ hv₀ (hφ_inj (h0.trans φ.map_zero.symm))
      let S := Submodule.span F₄ (φ '' (U : Set (Fin 4 → ZMod 2)))
      have hw₀S : φ v₀ ∈ S := Submodule.subset_span ⟨v₀, hv₀U, rfl⟩
      have hS1 : Module.finrank F₄ S = 1 := by
        have h1 : 1 ≤ Module.finrank F₄ S :=
          (finrank_span_singleton hw₀).symm.trans_le
            (Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀S)))
        have hle : Module.finrank F₄ S ≤ 1 := hUrk
        omega
      have hSeq : S = F₄ ∙ φ v₀ := (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀S))
        ((finrank_span_singleton hw₀).trans hS1.symm)).symm
      obtain ⟨i, hi⟩ : ∃ i : Fin 2, φ v₀ i ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hw₀ (funext hnone)
      let L₀ := Submodule.span (ZMod 2) ({1, ω} : Set F₄)
      have : Module.Finite (ZMod 2) L₀ :=
        Module.Finite.span_of_finite (ZMod 2) (Set.Finite.insert _ (Set.finite_singleton _))
      let π : U →ₗ[ZMod 2] L₀ :=
        { toFun := fun v ↦ ⟨φ v.1 i, matrixToLinearMap_g₁_mem_span ω v.1 i⟩
          map_add' := fun u v ↦ Subtype.ext (by simp)
          map_smul' := fun c v ↦ Subtype.ext (by simp) }
      have hπ_inj : Function.Injective π := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have hvi : φ v.1 i = 0 := congrArg Subtype.val hv
        have hvS : φ v.1 ∈ F₄ ∙ φ v₀ := hSeq ▸ Submodule.subset_span ⟨v.1, v.2, rfl⟩
        obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hvS
        have hdi : d * φ v₀ i = 0 := by simpa [← hd] using hvi
        have hd0 : d = 0 := (mul_eq_zero.mp hdi).resolve_right hi
        have hφv0 : φ v.1 = 0 := by rw [← hd, hd0, zero_smul]
        exact Subtype.ext (hφ_inj (hφv0.trans φ.map_zero.symm))
      have hL₀_le : Module.finrank (ZMod 2) L₀ ≤ 2 :=
        (finrank_span_le_card ({1, ω} : Set F₄)).trans (by
          simpa using Finset.card_le_two (a := (1 : F₄)) (b := ω))
      exact (LinearMap.finrank_le_finrank_of_injective hπ_inj).trans hL₀_le
  by_cases hV0 : Module.finrank (ZMod 2) V = 0
  · obtain rfl : V = ⊥ := finrank_eq_zero.mp hV0
    have hnot : (⊥ : Submodule (ZMod 2) (Fin 4 → ZMod 2)) ∉ pavingSpreadSet := fun h ↦ by
      have := pavingSpreadSet_finrank ⊥ h; rw [finrank_bot] at this; omega
    rw [M₁.rk_bot, ofPavingFamily_rk_of_not_mem _ _ _ _ hnot, finrank_bot, min_zero]
  · by_cases hV1 : Module.finrank (ZMod 2) V = 1
    · have hnot : V ∉ pavingSpreadSet := fun h ↦ by
        have := pavingSpreadSet_finrank V h; omega
      rw [ofPavingFamily_rk_of_not_mem _ _ _ _ hnot, hV1]
      have hVne : V ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hV1; omega
      obtain ⟨v₀, hv₀V, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
      have hVeq : (ZMod 2) ∙ v₀ = V := Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀V))
        ((finrank_span_singleton hv₀).trans hV1.symm)
      have hw₀ : φ v₀ ≠ 0 := fun h0 ↦ hv₀ (hφ_inj (h0.trans φ.map_zero.symm))
      have hspan_eq : Submodule.span F₄ (φ '' (V : Set (Fin 4 → ZMod 2))) = F₄ ∙ φ v₀ := by
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro _ ⟨x, hxV, rfl⟩
          have hxV' : x ∈ (ZMod 2) ∙ v₀ := hVeq ▸ hxV
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxV'
          rw [map_smul, ← algebraMap_smul F₄ c (φ v₀)]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
        · rintro _ rfl
          exact Submodule.subset_span ⟨v₀, hv₀V, rfl⟩
      rw [show M₁.rk V = Module.finrank F₄ (Submodule.span F₄ (φ '' (V : Set _))) from rfl,
        hspan_eq, finrank_span_singleton hw₀]
      rfl
    · by_cases hV2 : Module.finrank (ZMod 2) V = 2
      · by_cases hVS : V ∈ pavingSpreadSet
        · rw [rk_span_yMat_eq_one hω hVS, ofPavingFamily_rk_of_mem _ _ _ _ hVS]
        · rw [ofPavingFamily_rk_of_not_mem _ _ _ _ hVS, hV2, min_self]
          have hle2 : M₁.rk V ≤ 2 := by
            have := M₁.rk_le_rank V
            rw [show M₁.rank = (g₁Matrix ω).rank from ofMatrix_rank (g₁Matrix ω)] at this
            exact this.trans ((g₁Matrix ω).rank_le_card_height.trans_eq (Fintype.card_fin 2))
          by_contra hne2
          have hle1 : M₁.rk V ≤ 1 := by omega
          have hVne : V ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hV2; omega
          obtain ⟨v₀, hv₀V, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
          have hw₀ : φ v₀ ≠ 0 := fun h0 ↦ hv₀ (hφ_inj (h0.trans φ.map_zero.symm))
          let S := Submodule.span F₄ (φ '' (V : Set (Fin 4 → ZMod 2)))
          have hw₀S : φ v₀ ∈ S := Submodule.subset_span ⟨v₀, hv₀V, rfl⟩
          have hS1 : Module.finrank F₄ S = 1 := by
            have h1 : 1 ≤ Module.finrank F₄ S :=
              (finrank_span_singleton hw₀).symm.trans_le
                (Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀S)))
            have hle : Module.finrank F₄ S ≤ 1 := hle1
            omega
          have hSeq : S = F₄ ∙ φ v₀ := (Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀S))
            ((finrank_span_singleton hw₀).trans hS1.symm)).symm
          have hm0 := (mem_span_one_omega_iff ω (φ v₀ 0)).mp
            (matrixToLinearMap_g₁_mem_span ω v₀ 0)
          have hm1 := (mem_span_one_omega_iff ω (φ v₀ 1)).mp
            (matrixToLinearMap_g₁_mem_span ω v₀ 1)
          have hline : ∃ u : Fin 2 → F₄,
              (u = ![1, 0] ∨ u = ![0, 1] ∨ u = ![1, 1] ∨ u = ![ω, 1] ∨ u = ![ω + 1, 1]) ∧
              F₄ ∙ φ v₀ = F₄ ∙ u := by
            by_cases hw1 : φ v₀ 1 = 0
            · have hw00 : φ v₀ 0 ≠ 0 := fun h0 ↦ hw₀ (funext fun i ↦ by fin_cases i <;> assumption)
              refine ⟨![1, 0], Or.inl rfl, le_antisymm ?_ ?_⟩
              · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
                exact ⟨φ v₀ 0, funext fun i ↦ by fin_cases i <;> simp [hw1]⟩
              · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
                exact ⟨(φ v₀ 0)⁻¹, funext fun i ↦ by
                  fin_cases i <;> simp [inv_mul_cancel₀ hw00, hw1]⟩
            · have hm1' : φ v₀ 1 = 1 ∨ φ v₀ 1 = ω ∨ φ v₀ 1 = ω + 1 := by
                rcases hm1 with h0 | h1 | h2 | h3
                · exact absurd h0 hw1
                · exact Or.inl h1
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr h3)
              let c := (φ v₀ 1)⁻¹ * φ v₀ 0
              have hc : c = 0 ∨ c = 1 ∨ c = ω ∨ c = ω + 1 :=
                inv_mul_mem_four hω hm0 hm1'
              refine ⟨![c, 1], ?_, le_antisymm ?_ ?_⟩
              · rcases hc with h | h | h | h
                · exact Or.inr (Or.inl (by simp [h]))
                · exact Or.inr (Or.inr (Or.inl (by simp [h])))
                · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [h]))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [h]))))
              · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
                refine ⟨φ v₀ 1, funext fun i ↦ by
                  fin_cases i <;> simp [c, mul_inv_cancel_left₀ hw1]⟩
              · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
                exact ⟨(φ v₀ 1)⁻¹, funext fun i ↦ by
                  fin_cases i <;> simp [c, inv_mul_cancel₀ hw1]⟩
          obtain ⟨u, hu, hline_eq⟩ := hline
          have hsub : ∀ x ∈ V, φ x ∈ F₄ ∙ u := fun x hxV ↦ by
            rw [← hline_eq, ← hSeq]
            exact Submodule.subset_span ⟨x, hxV, rfl⟩
          exact hVS (mem_yMat_span_of_map_mem_line hω V hV2 hu hsub)
      · have hnot : V ∉ pavingSpreadSet := fun h ↦ by
          have := pavingSpreadSet_finrank V h; omega
        have hV3 : 3 ≤ Module.finrank (ZMod 2) V := by omega
        rw [ofPavingFamily_rk_of_not_mem _ _ _ _ hnot, min_eq_left (by omega)]
        have hle2 : M₁.rk V ≤ 2 := by
          have := M₁.rk_le_rank V
          rw [show M₁.rank = (g₁Matrix ω).rank from ofMatrix_rank (g₁Matrix ω)] at this
          exact this.trans ((g₁Matrix ω).rank_le_card_height.trans_eq (Fintype.card_fin 2))
        by_contra hne2
        have hle1 : M₁.rk V ≤ 1 := by omega
        have hle_dim := h_le_one V hle1
        omega

/-- `ofMatrix (ZMod 2) (g₁Matrix ω)` has ambient rank `2` whenever `ω^2 + ω + 1 = 0`. -/
theorem ofMatrix_g₁Matrix_rank {F₄ : Type*} [Field F₄] [Algebra (ZMod 2) F₄]
    {ω : F₄} (hω : ω ^ 2 + ω + 1 = 0) :
    (ofMatrix (ZMod 2) (g₁Matrix ω)).rank = 2 := by
  rw [ofMatrix_g₁Matrix_eq_ofPavingFamily hω,
    ofPavingFamily_rank (by decide : 1 ≤ 2) pavingSpreadSet _ _
      (by rw [Module.finrank_fin_fun]; decide)]

/-- `ofMatrix (ZMod 2) (g₁Matrix ω)` is a paving $q$-matroid whenever `ω^2 + ω + 1 = 0`. -/
theorem ofMatrix_g₁Matrix_isPaving {F₄ : Type*} [Field F₄] [Algebra (ZMod 2) F₄]
    {ω : F₄} (hω : ω ^ 2 + ω + 1 = 0) :
    IsPaving (ofMatrix (ZMod 2) (g₁Matrix ω)) := by
  rw [ofMatrix_g₁Matrix_eq_ofPavingFamily hω]
  exact ofPavingFamily_isPaving (by decide : 1 ≤ 2) pavingSpreadSet _ _

/-- The conjugate matrix `g₁MatrixConj ω` represents the same $q$-matroid as `g₁Matrix ω`. -/
theorem ofMatrix_g₁MatrixConj_eq {F₄ : Type*} [Field F₄] [Algebra (ZMod 2) F₄]
    {ω : F₄} (hω : ω ^ 2 + ω + 1 = 0) :
    ofMatrix (ZMod 2) (g₁MatrixConj ω) = ofMatrix (ZMod 2) (g₁Matrix ω) := by
  have : CharP F₄ 2 := charP_two_of_algebra F₄
  have htwo : (1 : F₄) + 1 = 0 := CharTwo.add_self_eq_zero 1
  have hω1 : (ω + 1) ^ 2 + (ω + 1) + 1 = 0 := by
    calc (ω + 1) ^ 2 + (ω + 1) + 1
        = (ω ^ 2 + ω + 1) + ((1 + 1) * ω + (1 + 1)) := by ring
      _ = 0 := by rw [hω, htwo]; ring
  rw [g₁MatrixConj_eq_g₁Matrix_add_one,
    ofMatrix_g₁Matrix_eq_ofPavingFamily hω1,
    ofMatrix_g₁Matrix_eq_ofPavingFamily hω]

end Step1SpreadPaving

/-! ### 3. Step 2: Classification of Representing Matrices over Any Extension `K / ZMod 2` -/

section Step2Classification

/-- Step 2 of `E-DSNonRepr1` (`main.tex` L645–670): for any field extension `K / ZMod 2` and any
`2 × 4` matrix `H` over `K`, `ofMatrix (ZMod 2) H = ofMatrix (ZMod 2) (g₁Matrix ω)` iff
`H = P * g₁Matrix β` for an invertible `2 × 2` matrix `P` over `K` and `β ∈ K` satisfying
`β^2 + β + 1 = 0`. -/
theorem ofMatrix_eq_g₁Matrix_iff {F₄ K : Type*} [Field F₄] [Algebra (ZMod 2) F₄]
    [Field K] [Algebra (ZMod 2) K] {ω : F₄} (hω : ω ^ 2 + ω + 1 = 0)
    (H : Matrix (Fin 2) (Fin 4) K) :
    ofMatrix (ZMod 2) H = ofMatrix (ZMod 2) (g₁Matrix ω) ↔
      ∃ (P : Matrix (Fin 2) (Fin 2) K) (β : K),
        IsUnit P ∧ β ^ 2 + β + 1 = 0 ∧ H = P * g₁Matrix β := by
  have : CharP K 2 := charP_two_of_algebra K
  have htwo : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
  constructor
  · intro hH
    let Y₀ : Matrix (Fin 2) (Fin 4) (ZMod 2) := !![1, 0, 0, 0; 0, 0, 1, 0]
    let V₀ : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) (Set.range Y₀)
    have hV₀_rk : (ofMatrix (ZMod 2) (g₁Matrix ω)).rk V₀ = 2 := by
      rw [ofMatrix_rk_rowSpace]
      have hmul : g₁Matrix ω * (Y₀.map (algebraMap (ZMod 2) F₄))ᵀ = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [g₁Matrix_def, Y₀, Matrix.mul_apply, Fin.sum_univ_four]
      rw [hmul, Matrix.rank_one, Fintype.card_fin]
    let P : Matrix (Fin 2) (Fin 2) K := !![H 0 0, H 0 2; H 1 0, H 1 2]
    have hHY₀ : H * (Y₀.map (algebraMap (ZMod 2) K))ᵀ = P := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Y₀, Matrix.mul_apply, Fin.sum_univ_four]
    have hPrk : P.rank = 2 := by
      rw [← hHY₀, ← ofMatrix_rk_rowSpace (F := ZMod 2) H Y₀, hH, hV₀_rk]
    have hP : IsUnit P :=
      Matrix.mulVec_injective_iff_isUnit.mp
        ((Matrix.rank_eq_card_iff_mulVec_injective P).mp
          (hPrk.trans (Fintype.card_fin 2).symm))
    let H' : Matrix (Fin 2) (Fin 4) K := P⁻¹ * H
    have hPinv : IsUnit P⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hP
    have hH' : ofMatrix (ZMod 2) H' = ofMatrix (ZMod 2) (g₁Matrix ω) := by
      rw [show H' = P⁻¹ * H from rfl, ofMatrix_mul_left_of_isUnit hPinv H, hH]
    have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    have hH'Y₀ : H' * (Y₀.map (algebraMap (ZMod 2) K))ᵀ = 1 := by
      calc P⁻¹ * H * (Y₀.map (algebraMap (ZMod 2) K))ᵀ
          = P⁻¹ * (H * (Y₀.map (algebraMap (ZMod 2) K))ᵀ) := Matrix.mul_assoc _ _ _
        _ = P⁻¹ * P := by rw [hHY₀]
        _ = 1 := Matrix.nonsing_inv_mul P hPdet
    have hH'00 : H' 0 0 = 1 := by
      simpa [Y₀, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] using
        congrFun (congrFun hH'Y₀ 0) 0
    have hH'10 : H' 1 0 = 0 := by
      simpa [Y₀, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] using
        congrFun (congrFun hH'Y₀ 1) 0
    have hH'02 : H' 0 2 = 0 := by
      simpa [Y₀, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] using
        congrFun (congrFun hH'Y₀ 0) 1
    have hH'12 : H' 1 2 = 1 := by
      simpa [Y₀, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] using
        congrFun (congrFun hH'Y₀ 1) 1
    have h_rk_one : ∀ Y : Matrix (Fin 2) (Fin 4) (ZMod 2),
        Submodule.span (ZMod 2) (Set.range Y) ∈ pavingSpreadSet →
        (H' * (Y.map (algebraMap (ZMod 2) K))ᵀ).det = 0 := fun Y hY ↦ by
      refine det_eq_zero_of_rank_le_one ?_
      rw [← ofMatrix_rk_rowSpace (F := ZMod 2) H' Y, hH', rk_span_yMat_eq_one hω hY]
    have hdet1 := h_rk_one yMat1 (Or.inl rfl)
    have hH'11 : H' 1 1 = 0 := by
      rw [Matrix.det_fin_two] at hdet1
      simpa [yMat1_def, Matrix.mul_apply, Fin.sum_univ_four, hH'00, hH'10] using hdet1
    let α : K := H' 0 1
    let γ : K := H' 0 3
    let β : K := H' 1 3
    have hdet4 := h_rk_one yMat4 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hγ : γ = α * β := by
      rw [Matrix.det_fin_two] at hdet4
      have h0 : α * β - γ = 0 := by
        simpa [α, γ, β, yMat4_def, Matrix.mul_apply, Fin.sum_univ_four,
          hH'02, hH'12, hH'11] using hdet4
      exact (sub_eq_zero.mp h0).symm
    have hdet3 := h_rk_one yMat3 (Or.inr (Or.inr (Or.inl rfl)))
    have hαβ : α * β = β + 1 := by
      rw [Matrix.det_fin_two] at hdet3
      have h0 : (1 + γ) * (1 + β) - γ * β = 0 := by
        simpa [γ, β, yMat3_def, Matrix.mul_apply, Fin.sum_univ_four,
          hH'00, hH'10, hH'02, hH'12] using hdet3
      have h1 : γ + (β + 1) = 0 := by
        calc γ + (β + 1) = (1 + γ) * (1 + β) - γ * β := by ring
          _ = 0 := h0
      rw [hγ] at h1
      exact (eq_neg_of_add_eq_zero_left h1).trans (CharTwo.neg_eq (β + 1))
    have hdet2 := h_rk_one yMat2 (Or.inr (Or.inl rfl))
    have hα : α = β := by
      rw [Matrix.det_fin_two] at hdet2
      have h0 : (1 + γ) * β - (α + γ) * (1 + β) = 0 := by
        simpa [α, γ, β, yMat2_def, Matrix.mul_apply, Fin.sum_univ_four,
          hH'00, hH'10, hH'02, hH'12, hH'11] using hdet2
      have hsum : α + β = 0 := by
        calc α + β
            = -((1 + γ) * β - (α + γ) * (1 + β)) + (1 + 1) * β - (1 + 1) * γ := by
                rw [hγ]; ring
          _ = 0 := by rw [h0, htwo]; ring
      exact (eq_neg_of_add_eq_zero_left hsum).trans (CharTwo.neg_eq β)
    have hβ : β ^ 2 + β + 1 = 0 := by
      have h0 : β * β = β + 1 := hα ▸ hαβ
      calc β ^ 2 + β + 1 = β * β + β + 1 := by ring
        _ = (β + 1) + (β + 1) := by rw [h0]; ring
        _ = 0 := CharTwo.add_self_eq_zero (β + 1)
    have hH'_eq : H' = g₁Matrix β := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [g₁Matrix_def, hH'00, hH'10, hH'02, hH'12, hH'11, show H' 0 1 = β from hα,
          show H' 0 3 = β + 1 from hγ.trans hαβ, show H' 1 3 = β from rfl]
    refine ⟨P, β, hP, hβ, ?_⟩
    rw [← hH'_eq]
    exact (Matrix.mul_nonsing_inv_cancel_left P H hPdet).symm
  · rintro ⟨P, β, hP, hβ, rfl⟩
    rw [ofMatrix_mul_left_of_isUnit hP (g₁Matrix β),
      ofMatrix_g₁Matrix_eq_ofPavingFamily hβ,
      ofMatrix_g₁Matrix_eq_ofPavingFamily hω]

end Step2Classification

/-! ### 4. Step 3: Non-Representability of `M₁ ⊕ M₁` over Every Field Extension `K / ZMod 2` -/

section Step3NonRepresentability

private lemma span_one_beta_eq {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {β₁ β₂ : K} (h₁ : β₁ ^ 2 + β₁ + 1 = 0) (h₂ : β₂ ^ 2 + β₂ + 1 = 0) :
    Submodule.span (ZMod 2) ({1, β₁} : Set K) =
      Submodule.span (ZMod 2) ({1, β₂} : Set K) := by
  have : CharP K 2 := charP_two_of_algebra K
  have htwo : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
  have hprod : (β₂ - β₁) * (β₂ - (β₁ + 1)) = 0 := by
    calc (β₂ - β₁) * (β₂ - (β₁ + 1))
        = (β₂ ^ 2 + β₂ + 1) + (β₁ ^ 2 + β₁ + 1) - (1 + 1) * (β₂ * β₁ + β₂ + 1) := by ring
      _ = 0 := by rw [h₁, h₂, htwo]; ring
  rcases mul_eq_zero.mp hprod with h | h
  · rw [sub_eq_zero.mp h]
  · have h21 : β₂ = β₁ + 1 := sub_eq_zero.mp h
    have h12 : β₁ = β₂ + 1 := by
      calc β₁ = β₁ + (1 + 1) := by rw [htwo, add_zero]
        _ = (β₁ + 1) + 1 := by ring
        _ = β₂ + 1 := by rw [h21]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro x (rfl | rfl)
      · exact Submodule.subset_span (Or.inl rfl)
      · rw [h12]
        exact Submodule.add_mem _ (Submodule.subset_span (Or.inr rfl))
          (Submodule.subset_span (Or.inl rfl))
    · rintro x (rfl | rfl)
      · exact Submodule.subset_span (Or.inl rfl)
      · rw [h21]
        exact Submodule.add_mem _ (Submodule.subset_span (Or.inr rfl))
          (Submodule.subset_span (Or.inl rfl))

private lemma g₁Matrix_mulVec_kernel_vector {K : Type*} [Field K] [Algebra (ZMod 2) K] (β : K) :
    g₁Matrix β *ᵥ ![1, 1, β, 1] = 0 := by
  have : CharP K 2 := charP_two_of_algebra K
  have htwo : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
  have h0 : (g₁Matrix β *ᵥ ![1, 1, β, 1]) 0 = 0 := by
    have h0_eval : (g₁Matrix β *ᵥ ![1, 1, β, 1]) 0 = 1 + β + (β + 1) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, g₁Matrix_def]
    calc (g₁Matrix β *ᵥ ![1, 1, β, 1]) 0 = 1 + β + (β + 1) := h0_eval
      _ = (1 + 1) + (β + β) := by ring
      _ = 0 := by rw [htwo, CharTwo.add_self_eq_zero β, add_zero]
  have h1 : (g₁Matrix β *ᵥ ![1, 1, β, 1]) 1 = 0 := by
    have h1_eval : (g₁Matrix β *ᵥ ![1, 1, β, 1]) 1 = β + β := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, g₁Matrix_def]
    exact h1_eval.trans (CharTwo.add_self_eq_zero β)
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma colSupport_kernel_vector {K : Type*} [Field K] [Algebra (ZMod 2) K] (β : K) :
    RankMetric.colSupport (ZMod 2) K ![1, 1, β, 1] =
      Submodule.span (ZMod 2) ({1, β} : Set K) := by
  rw [RankMetric.colSupport_def]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span (Or.inl rfl)
    · exact Submodule.subset_span (Or.inl rfl)
    · exact Submodule.subset_span (Or.inr rfl)
    · exact Submodule.subset_span (Or.inl rfl)
  · rintro x (rfl | rfl)
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩

private lemma vectorRankWeight_kernel_vector {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {β : K} (hβ : β ^ 2 + β + 1 = 0) :
    RankMetric.vectorRankWeight (ZMod 2) (![1, 1, β, 1] : Fin 4 → K) = 2 := by
  rw [RankMetric.vectorRankWeight_def, ← RankMetric.colSupport_def, colSupport_kernel_vector]
  let f : Fin 2 → K := ![1, β]
  have hf_li : LinearIndependent (ZMod 2) f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    have hpair : c 0 • (1 : K) + c 1 • β = 0 := by simpa [f] using hc
    obtain ⟨h0, h1⟩ := (smul_one_add_smul_eq_zero_iff hβ (c 0) (c 1)).mp hpair
    fin_cases i <;> assumption
  have hrange : Set.range f = ({1, β} : Set K) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, f, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  rw [← hrange, finrank_span_eq_card hf_li, Fintype.card_fin]

/-- Step 3 of `E-DSNonRepr1` (`main.tex` L672–679): for any field extension `F₄ / ZMod 2` with a
root `ω` of `ω^2 + ω + 1 = 0`, the direct sum `M₁ ⊕ M₁` (`M₁ = ofMatrix (ZMod 2) (g₁Matrix ω)`)
is not representable over any field extension `K / ZMod 2`. -/
theorem directSum_g₁Matrix_not_isRepresentable {F₄ K : Type*}
    [Field F₄] [Algebra (ZMod 2) F₄] [Field K] [Algebra (ZMod 2) K]
    {ω : F₄} (hω : ω ^ 2 + ω + 1 = 0) :
    ¬ ((ofMatrix (ZMod 2) (g₁Matrix ω)).directSum
        (ofMatrix (ZMod 2) (g₁Matrix ω))).IsRepresentable K := by
  have : CharP K 2 := charP_two_of_algebra K
  intro hrep
  let M₁ := ofMatrix (ZMod 2) (g₁Matrix ω)
  obtain ⟨G₁, G₂, hG₁, hG₂, hdiag⟩ :=
    directSum_isRepresentable_exists_blockDiagMatrix' hrep
  have hrk : M₁.rank = 2 := ofMatrix_g₁Matrix_rank hω
  let e : Fin M₁.rank ≃ Fin 2 := finCongr hrk
  let H₁ : Matrix (Fin 2) (Fin 4) K := G₁.reindex e (_root_.Equiv.refl (Fin 4))
  let H₂ : Matrix (Fin 2) (Fin 4) K := G₂.reindex e (_root_.Equiv.refl (Fin 4))
  have hrefl : LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (_root_.Equiv.refl (Fin 4)) =
      LinearEquiv.refl (ZMod 2) (Fin 4 → ZMod 2) := by ext x i; rfl
  have hH₁_eq : ofMatrix (ZMod 2) H₁ = M₁ := by
    rw [← ofMatrix_reindex (F := ZMod 2) G₁ e (_root_.Equiv.refl (Fin 4)), hrefl, comap_refl, ← hG₁]
  have hH₂_eq : ofMatrix (ZMod 2) H₂ = M₁ := by
    rw [← ofMatrix_reindex (F := ZMod 2) G₂ e (_root_.Equiv.refl (Fin 4)), hrefl, comap_refl, ← hG₂]
  have hblock_eq : ofMatrix (ZMod 2) (blockDiagMatrix H₁ H₂) =
      ofMatrix (ZMod 2) (blockDiagMatrix G₁ G₂) := by
    let eRow : Fin (M₁.rank + M₁.rank) ≃ Fin (2 + 2) :=
      finSumFinEquiv.symm.trans ((_root_.Equiv.sumCongr e e).trans finSumFinEquiv)
    have hre : blockDiagMatrix H₁ H₂ =
        (blockDiagMatrix G₁ G₂).reindex eRow (_root_.Equiv.refl (Fin (4 + 4))) := by
      have heRow : ∀ s : Fin 2 ⊕ Fin 2,
          finSumFinEquiv.symm (eRow.symm (finSumFinEquiv s)) = Sum.map e.symm e.symm s := by
        intro s
        dsimp only [eRow]
        rw [_root_.Equiv.symm_trans_apply, _root_.Equiv.symm_trans_apply,
          _root_.Equiv.symm_symm, _root_.Equiv.symm_apply_apply,
          _root_.Equiv.symm_apply_apply]
        cases s <;> rfl
      rw [blockDiagMatrix_def, blockDiagMatrix_def]
      ext i j
      rcases finSumFinEquiv.surjective i with ⟨a | a, rfl⟩ <;>
        rcases finSumFinEquiv.surjective j with ⟨b | b, rfl⟩ <;>
        simp [Matrix.submatrix_apply, heRow, H₁, H₂]
    have hrefl8 : LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (_root_.Equiv.refl (Fin (4 + 4))) =
        LinearEquiv.refl (ZMod 2) (Fin (4 + 4) → ZMod 2) := by ext x i; rfl
    rw [hre, ← ofMatrix_reindex (F := ZMod 2) (blockDiagMatrix G₁ G₂) eRow
      (_root_.Equiv.refl (Fin (4 + 4))), hrefl8, comap_refl]
  obtain ⟨P₁, β₁, _, hβ₁, hH₁_mat⟩ := (ofMatrix_eq_g₁Matrix_iff hω H₁).mp hH₁_eq
  obtain ⟨P₂, β₂, _, hβ₂, hH₂_mat⟩ := (ofMatrix_eq_g₁Matrix_iff hω H₂).mp hH₂_eq
  have hH₁_rk : H₁.rank = 2 := by
    rw [← ofMatrix_rank (F := ZMod 2) H₁, hH₁_eq, hrk]
  have hH₂_rk : H₂.rank = 2 := by
    rw [← ofMatrix_rank (F := ZMod 2) H₂, hH₂_eq, hrk]
  have hPav₁ : IsPaving (ofMatrix (ZMod 2) H₁) := hH₁_eq ▸ ofMatrix_g₁Matrix_isPaving hω
  have hPav₂ : IsPaving (ofMatrix (ZMod 2) H₂) := hH₂_eq ▸ ofMatrix_g₁Matrix_isPaving hω
  let v₁ : Fin 4 → K := ![1, 1, β₁, 1]
  let v₂ : Fin 4 → K := ![1, 1, β₂, 1]
  have hv₁ : H₁ *ᵥ v₁ = 0 := by
    rw [hH₁_mat, ← Matrix.mulVec_mulVec, g₁Matrix_mulVec_kernel_vector, Matrix.mulVec_zero]
  have hv₂ : H₂ *ᵥ v₂ = 0 := by
    rw [hH₂_mat, ← Matrix.mulVec_mulVec, g₁Matrix_mulVec_kernel_vector, Matrix.mulVec_zero]
  have hwt₁ : RankMetric.vectorRankWeight (ZMod 2) v₁ = 2 := vectorRankWeight_kernel_vector hβ₁
  have hwt₂ : RankMetric.vectorRankWeight (ZMod 2) v₂ = 2 := vectorRankWeight_kernel_vector hβ₂
  have hsupp : RankMetric.colSupport (ZMod 2) K v₁ = RankMetric.colSupport (ZMod 2) K v₂ := by
    rw [colSupport_kernel_vector, colSupport_kernel_vector]
    exact span_one_beta_eq hβ₁ hβ₂
  have hne := directSum_ne_ofMatrix_blockDiagMatrix_of_isPaving (F := ZMod 2) (K := K)
    (k := 2) le_rfl H₁ H₂ hH₁_rk hH₂_rk hPav₁ hPav₂ hv₁ hv₂ hwt₁ hwt₂ hsupp
  rw [hH₁_eq, hH₂_eq, hblock_eq] at hne
  exact hne hdiag

universe u

/-- Proposition `E-DSNonRepr1` (`main.tex`, L611–679): there exists `ω ∈ GaloisField 2 2` with
`ω^2 + ω + 1 = 0` such that the binary $q$-matroid `M₁ = ofMatrix (ZMod 2) (g₁Matrix ω)` satisfies
that `M₁ ⊕ M₁` is not representable over any field extension `K / ZMod 2`. -/
theorem exists_galoisField_four_directSum_nonRepresentable :
    ∃ ω : GaloisField 2 2, ω ^ 2 + ω + 1 = 0 ∧
      let M₁ := ofMatrix (ZMod 2) (g₁Matrix ω)
      ∀ (K : Type u) [Field K] [Algebra (ZMod 2) K],
        ¬ (M₁.directSum M₁).IsRepresentable K := by
  obtain ⟨ω, hω⟩ := exists_root_quadratic_galoisField_two_two
  exact ⟨ω, hω, fun K _ _ ↦ directSum_g₁Matrix_not_isRepresentable hω⟩

/-- Specialization of `E-DSNonRepr1` to all finite extensions `GaloisField 2 m` (`m : ℕ`). -/
theorem exists_galoisField_four_directSum_nonRepresentable_galoisField :
    ∃ ω : GaloisField 2 2, ω ^ 2 + ω + 1 = 0 ∧
      let M₁ := ofMatrix (ZMod 2) (g₁Matrix ω)
      ∀ m : ℕ, ¬ (M₁.directSum M₁).IsRepresentable (GaloisField 2 m) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ω, hω, h⟩ := exists_galoisField_four_directSum_nonRepresentable.{0}
  exact ⟨ω, hω, fun m ↦ h (GaloisField 2 m)⟩

end Step3NonRepresentability

end Papers.arxiv_2211_11626
