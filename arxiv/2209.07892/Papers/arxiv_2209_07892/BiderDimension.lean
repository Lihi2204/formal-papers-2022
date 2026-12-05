module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Mancini, "Biderivations of
   low-dimensional Leibniz algebras", arXiv:2209.07892, https://arxiv.org/abs/2209.07892v1, DOI:
   https://doi.org/10.1007/978-3-031-32707-0_8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07892.DieudonneAndTwoDim
public import Papers.arxiv_2209_07892.ThreeDimPart2
public import Papers.arxiv_2209_07892.GeneralTheory
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Dimensions of Biderivation Algebras of Low-Dimensional Leibniz Algebras

This module computes the exact `F`-vector space dimension `Module.finrank` of
`RightLeibnizBiderivation F (TableLeibniz F n c)` for the four-dimensional Dieudonné Leibniz
algebra `𝔡₁`, the two non-isomorphic two-dimensional non-Lie right Leibniz algebras `L₁` and `L₂`,
and all thirteen non-isomorphic three-dimensional right Leibniz algebras `L₁` through `L₁₅`
(fourteen parameter branches, distinguishing `L₂(α)` for `α ≠ -1` and `α = -1`) from
`arXiv:2209.07892v1`.

Each dimension is established via `bider_finrank_eq_of_linearEquiv` by constructing an explicit
`F`-linear equivalence `(Fin k → F) ≃ₗ[F] biderMatrixSubmodule c`. In particular, the combined
bound theorem `threeDim_bider_finrank_bounds` proves that every three-dimensional right Leibniz
algebra in the classification satisfies `3 ≤ dim Bider(L) ≤ 7` (with the extremes attained by
`L₁` of dimension `3` and `L₈` of dimension `7`).
-/

public section

namespace Papers.arxiv_2209_07892

open Matrix

section DimensionHelper

private lemma finrank_bider_of_param {F : Type*} [Field F] {n k : ℕ}
    (c : Fin n → Fin n → Fin n → F) [Fact (IsRightLeibnizTable c)]
    (M N : (Fin k → F) → Matrix (Fin n) (Fin n) F)
    (invCoord : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F → (Fin k → F))
    (hmem : ∀ v, IsBiderMatrix c (M v) (N v))
    (hlin : ∀ (r : F) (v w : Fin k → F) (i j : Fin n),
      M (r • v + w) i j = r * M v i j + M w i j ∧
      N (r • v + w) i j = r * N v i j + N w i j)
    (hleft : ∀ v i, invCoord (M v) (N v) i = v i)
    (hright : ∀ A B, IsBiderMatrix c A B →
      (∀ i j, M (invCoord A B) i j = A i j) ∧ (∀ i j, N (invCoord A B) i j = B i j)) :
    Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F n c)) = k := by
  have hM0 : ∀ i j, M 0 i j = 0 := fun i j ↦ by
    have h := (hlin (-1) 0 0 i j).1
    simp only [smul_zero, add_zero, neg_one_mul, neg_add_cancel] at h
    exact h
  have hN0 : ∀ i j, N 0 i j = 0 := fun i j ↦ by
    have h := (hlin (-1) 0 0 i j).2
    simp only [smul_zero, add_zero, neg_one_mul, neg_add_cancel] at h
    exact h
  exact (bider_finrank_eq_of_linearEquiv c
    { toFun := fun v ↦ ⟨(M v, N v), hmem v⟩
      map_add' := fun v w ↦ Subtype.ext <| Prod.ext
        (Matrix.ext fun i j ↦ by simpa using (hlin 1 v w i j).1)
        (Matrix.ext fun i j ↦ by simpa using (hlin 1 v w i j).2)
      map_smul' := fun r v ↦ Subtype.ext <| Prod.ext
        (Matrix.ext fun i j ↦ by simpa [hM0 i j] using (hlin r v 0 i j).1)
        (Matrix.ext fun i j ↦ by simpa [hN0 i j] using (hlin r v 0 i j).2)
      invFun := fun p ↦ invCoord p.1.1 p.1.2
      left_inv := fun v ↦ funext (hleft v)
      right_inv := fun p ↦ by
        obtain ⟨h1, h2⟩ := hright p.1.1 p.1.2 p.2
        exact Subtype.ext (Prod.ext (Matrix.ext h1) (Matrix.ext h2)) }).2

end DimensionHelper

section Dimensions

variable {F : Type*} [Field F]

/-- The biderivation algebra of the four-dimensional Dieudonné Leibniz algebra `𝔡₁` has
`F`-dimension `10` over any field of characteristic not `2`. -/
theorem dieudonne1_bider_finrank [NeZero (2 : F)] :
    Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 4 (dieudonne1Table F))) = 10 := by
  refine finrank_bider_of_param (dieudonne1Table F)
    (fun v : Fin 10 → F ↦
      Matrix.of ![![v 0, 0,   v 2, 0],
                  ![0,   v 0, 0,   0],
                  ![0,   0,   v 1, 0],
                  ![v 4, v 5, v 6, v 0 + v 1]])
    (fun v : Fin 10 → F ↦
      Matrix.of ![![(v 0 - v 1) / 2,  (v 1 - v 0) / 2, v 2 + v 3, 0],
                  ![-(v 0 + v 1) / 2, (v 1 + v 0) / 2, v 3,       0],
                  ![0,                0,               v 1,       0],
                  ![v 7,              v 8,             v 9,       0]])
    (fun M N ↦ ![M 0 0, M 2 2, M 0 2, N 1 2, M 3 0, M 3 1, M 3 2, N 3 0, N 3 1, N 3 2])
    (fun v ↦ (dieudonne1_isBiderMatrix_iff _ _).mpr
      ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, rfl, rfl⟩)
    (fun r v w i j ↦ by constructor <;> (fin_cases i <;> fin_cases j <;> simp <;> ring))
    (fun v i ↦ by fin_cases i <;> simp)
    (fun M N h ↦ by
      obtain ⟨x, y, α, β, a₁, a₂, a₃, A₁, A₂, A₃, rfl, rfl⟩ :=
        (dieudonne1_isBiderMatrix_iff M N).mp h
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩)

/-- The biderivation algebra of the two-dimensional right Leibniz algebra `L₁` has `F`-dimension
`3`. -/
theorem twoDimL1_bider_finrank :
    Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 2 (twoDimL1Table F))) = 3 := by
  refine finrank_bider_of_param (twoDimL1Table F)
    (fun v : Fin 3 → F ↦ Matrix.of ![![2 * v 0, v 1], ![0, v 0]])
    (fun v : Fin 3 → F ↦ Matrix.of ![![0, v 2], ![0, v 0]])
    (fun M N ↦ ![M 1 1, M 0 1, N 0 1])
    (fun v ↦ (twoDimL1_isBiderMatrix_iff _ _).mpr ⟨v 0, v 1, v 2, rfl, rfl⟩)
    (fun r v w i j ↦ ⟨by fin_cases i <;> fin_cases j <;> simp; ring,
      by fin_cases i <;> fin_cases j <;> simp⟩)
    (fun v i ↦ by fin_cases i <;> simp)
    (fun M N h ↦ by
      obtain ⟨a, b, x, rfl, rfl⟩ := (twoDimL1_isBiderMatrix_iff M N).mp h
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩)

/-- The biderivation algebra of the two-dimensional right Leibniz algebra `L₂` has `F`-dimension
`2`. -/
theorem twoDimL2_bider_finrank :
    Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 2 (twoDimL2Table F))) = 2 := by
  refine finrank_bider_of_param (twoDimL2Table F)
    (fun v : Fin 2 → F ↦ Matrix.of ![![v 0, v 0], ![0, 0]])
    (fun v : Fin 2 → F ↦ Matrix.of ![![0, v 1], ![0, 0]])
    (fun M N ↦ ![M 0 0, N 0 1])
    (fun v ↦ (twoDimL2_isBiderMatrix_iff _ _).mpr ⟨v 0, v 1, rfl, rfl⟩)
    (fun r v w i j ↦ by constructor <;> (fin_cases i <;> fin_cases j <;> simp))
    (fun v i ↦ by fin_cases i <;> simp)
    (fun M N h ↦ by
      obtain ⟨a, x, rfl, rfl⟩ := (twoDimL2_isBiderMatrix_iff M N).mp h
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩)

/-- The biderivation algebra of the three-dimensional right Leibniz algebra `L₁` has `F`-dimension
`3` over any field of characteristic not `2`. -/
theorem threeDimL1_bider_finrank [NeZero (2 : F)] :
    Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL1Table F))) = 3 := by
  refine finrank_bider_of_param (threeDimL1Table F)
    (fun v : Fin 3 → F ↦ Matrix.of ![![2 * v 0, v 1, 0], ![0, v 0, v 1], ![0, 0, 0]])
    (fun v : Fin 3 → F ↦ Matrix.of ![![0, -v 1, v 2], ![0, v 0, v 1], ![0, 0, 0]])
    (fun M N ↦ ![M 1 1, M 0 1, N 0 2])
    (fun v ↦ (threeDimL1_isBiderMatrix_iff _ _).mpr ⟨v 0, v 1, v 2, rfl, rfl⟩)
    (fun r v w i j ↦ by constructor <;> (fin_cases i <;> fin_cases j <;> simp; ring))
    (fun v i ↦ by fin_cases i <;> simp)
    (fun M N h ↦ by
      obtain ⟨x, y, a, rfl, rfl⟩ := (threeDimL1_isBiderMatrix_iff M N).mp h
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩)

/-- The biderivation algebra of the three-dimensional right Leibniz algebra `L₂(α)` has
`F`-dimension `4` whenever `α ≠ 0` and `α ≠ -1`. -/
theorem threeDimL2_bider_finrank_of_ne_neg_one {α : F} (hα : α ≠ 0) (hα1 : α ≠ -1) :
    Module.finrank F
      (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL2Table F α))) = 4 := by
  refine finrank_bider_of_param (threeDimL2Table F α)
    (fun v : Fin 4 → F ↦ Matrix.of ![![v 0, 0, 0], ![0, v 1, v 2], ![0, 0, 0]])
    (fun v : Fin 4 → F ↦ Matrix.of ![![0, 0, v 3], ![0, v 1, v 2], ![0, 0, 0]])
    (fun M N ↦ ![M 0 0, M 1 1, M 1 2, N 0 2])
    (fun v ↦ (threeDimL2_isBiderMatrix_iff_of_ne_neg_one hα hα1 _ _).mpr
      ⟨v 0, v 1, v 2, v 3, rfl, rfl⟩)
    (fun r v w i j ↦ by constructor <;> (fin_cases i <;> fin_cases j <;> simp))
    (fun v i ↦ by fin_cases i <;> simp)
    (fun M N h ↦ by
      obtain ⟨x, y, z, b, rfl, rfl⟩ :=
        (threeDimL2_isBiderMatrix_iff_of_ne_neg_one hα hα1 M N).mp h
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩)

/-- The biderivation algebra of the three-dimensional right Leibniz algebra `L₂(-1)` has
`F`-dimension `5`. -/
theorem threeDimL2_neg_one_bider_finrank :
    Module.finrank F
      (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL2Table F (-1)))) = 5 := by
  refine finrank_bider_of_param (threeDimL2Table F (-1))
    (fun v : Fin 5 → F ↦ Matrix.of ![![v 0, 0, 0], ![0, v 1, v 2], ![0, 0, 0]])
    (fun v : Fin 5 → F ↦ Matrix.of ![![0, v 3, v 4], ![0, v 1, v 2], ![0, 0, 0]])
    (fun M N ↦ ![M 0 0, M 1 1, M 1 2, N 0 1, N 0 2])
    (fun v ↦ (threeDimL2_neg_one_isBiderMatrix_iff _ _).mpr ⟨v 0, v 1, v 2, v 3, v 4, rfl, rfl⟩)
    (fun r v w i j ↦ by constructor <;> (fin_cases i <;> fin_cases j <;> simp))
    (fun v i ↦ by fin_cases i <;> simp)
    (fun M N h ↦ by
      obtain ⟨x, y, z, a, b, rfl, rfl⟩ := (threeDimL2_neg_one_isBiderMatrix_iff M N).mp h
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩)

/-- The biderivation algebra of the three-dimensional right Leibniz algebra `L₃` has `F`-dimension
`4`. -/
theorem threeDimL3_bider_finrank :
    Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL3Table F))) = 4 := by
  refine finrank_bider_of_param (threeDimL3Table F)
    (fun v : Fin 4 → F ↦ Matrix.of ![![0, 0, v 1], ![0, v 0, v 2], ![0, 0, 0]])
    (fun v : Fin 4 → F ↦ Matrix.of ![![0, 0, v 3], ![0, v 0, v 2], ![0, 0, 0]])
    (fun M N ↦ ![M 1 1, M 0 2, M 1 2, N 0 2])
    (fun v ↦ (threeDimL3_isBiderMatrix_iff _ _).mpr ⟨v 0, v 1, v 2, v 3, rfl, rfl⟩)
    (fun r v w i j ↦ by constructor <;> (fin_cases i <;> fin_cases j <;> simp))
    (fun v i ↦ by fin_cases i <;> simp)
    (fun M N h ↦ by
      obtain ⟨x, y, z, a, rfl, rfl⟩ := (threeDimL3_isBiderMatrix_iff M N).mp h
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩)

/-- The biderivation algebra of the three-dimensional right Leibniz algebra `L₄` has `F`-dimension
`5` over any field of characteristic not `2`. -/
theorem threeDimL4_bider_finrank [NeZero (2 : F)] :
    Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL4Table F))) = 5 := by
  refine finrank_bider_of_param (threeDimL4Table F)
    (fun v : Fin 5 → F ↦ Matrix.of ![![2 * v 0, v 1, v 2], ![0, v 0, 0], ![0, 0, v 0]])
    (fun v : Fin 5 → F ↦ Matrix.of ![![0, v 3, v 4], ![0, v 0, 0], ![0, 0, v 0]])
    (fun M N ↦ ![M 1 1, M 0 1, M 0 2, N 0 1, N 0 2])
    (fun v ↦ (threeDimL4_isBiderMatrix_iff _ _).mpr ⟨v 0, v 1, v 2, v 3, v 4, rfl, rfl⟩)
    (fun r v w i j ↦ ⟨by fin_cases i <;> fin_cases j <;> simp; ring,
      by fin_cases i <;> fin_cases j <;> simp⟩)
    (fun v i ↦ by fin_cases i <;> simp)
    (fun M N h ↦ by
      obtain ⟨x, y, z, a, b, rfl, rfl⟩ := (threeDimL4_isBiderMatrix_iff M N).mp h
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩)

/-- The biderivation algebra of the three-dimensional right Leibniz algebra `L₅` has `F`-dimension
`5` over any field of characteristic not `2`. -/
theorem threeDimL5_bider_finrank [NeZero (2 : F)] :
    Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL5Table F))) = 5 := by
  refine finrank_bider_of_param (threeDimL5Table F)
    (fun v : Fin 5 → F ↦ Matrix.of ![![2 * v 0, v 1, v 2], ![0, v 0, 0], ![0, 0, v 0]])
    (fun v : Fin 5 → F ↦ Matrix.of ![![0, v 3, v 4], ![0, v 0, 0], ![0, 0, v 0]])
    (fun M N ↦ ![M 1 1, M 0 1, M 0 2, N 0 1, N 0 2])
    (fun v ↦ (threeDimL5_isBiderMatrix_iff _ _).mpr ⟨v 0, v 1, v 2, v 3, v 4, rfl, rfl⟩)
    (fun r v w i j ↦ ⟨by fin_cases i <;> fin_cases j <;> simp; ring,
      by fin_cases i <;> fin_cases j <;> simp⟩)
    (fun v i ↦ by fin_cases i <;> simp)
    (fun M N h ↦ by
      obtain ⟨x, y, t, a, b, rfl, rfl⟩ := (threeDimL5_isBiderMatrix_iff M N).mp h
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩)

/-- The biderivation algebra of the three-dimensional right Leibniz algebra `L₇(α)` has
`F`-dimension `5` for every `α ≠ 0` over any field of characteristic not `2`. -/
theorem threeDimL7_bider_finrank [NeZero (2 : F)] {α : F} (hα : α ≠ 0) :
    Module.finrank F
      (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL7Table F α))) = 5 := by
  let γ : F := (4 * α - 1) / (2 * α)
  refine finrank_bider_of_param (threeDimL7Table F α)
    (fun v : Fin 5 → F ↦
      Matrix.of ![![γ * v 0, v 1, v 2],
                  ![0, v 0, v 0 / 2],
                  ![0, -(v 0 / (2 * α)), (γ - 1) * v 0]])
    (fun v : Fin 5 → F ↦
      Matrix.of ![![0, v 3, v 4],
                  ![0, v 0, v 0 / 2],
                  ![0, -(v 0 / (2 * α)), (γ - 1) * v 0]])
    (fun M N ↦ ![M 1 1, M 0 1, M 0 2, N 0 1, N 0 2])
    (fun v ↦ (threeDimL7_isBiderMatrix_iff hα _ _).mpr ⟨v 0, v 1, v 2, v 3, v 4, rfl, rfl⟩)
    (fun r v w i j ↦ by constructor <;> (fin_cases i <;> fin_cases j <;> simp <;> ring))
    (fun v i ↦ by fin_cases i <;> simp)
    (fun M N h ↦ by
      obtain ⟨x, y, z, a, b, rfl, rfl⟩ := (threeDimL7_isBiderMatrix_iff hα M N).mp h
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [γ],
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [γ]⟩)

/-- The biderivation algebra of the three-dimensional right Leibniz algebra `L₈` has `F`-dimension
`7`. -/
theorem threeDimL8_bider_finrank :
    Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL8Table F))) = 7 := by
  refine finrank_bider_of_param (threeDimL8Table F)
    (fun v : Fin 7 → F ↦ Matrix.of ![![v 0 + v 1, v 2, v 3], ![0, v 0, 0], ![0, 0, v 1]])
    (fun v : Fin 7 → F ↦ Matrix.of ![![0, v 4, v 5], ![0, 0, v 6], ![0, 0, v 1]])
    (fun M N ↦ ![M 1 1, M 2 2, M 0 1, M 0 2, N 0 1, N 0 2, N 1 2])
    (fun v ↦ (threeDimL8_isBiderMatrix_iff _ _).mpr
      ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, rfl, rfl⟩)
    (fun r v w i j ↦ ⟨by fin_cases i <;> fin_cases j <;> simp; ring,
      by fin_cases i <;> fin_cases j <;> simp⟩)
    (fun v i ↦ by fin_cases i <;> simp)
    (fun M N h ↦ by
      obtain ⟨x, y, z, t, u, v, a, rfl, rfl⟩ := (threeDimL8_isBiderMatrix_iff M N).mp h
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩)

/-- The biderivation algebra of the three-dimensional right Leibniz algebra `L₉` has `F`-dimension
`4` over any field of characteristic not `2`. -/
theorem threeDimL9_bider_finrank [NeZero (2 : F)] :
    Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL9Table F))) = 4 := by
  refine finrank_bider_of_param (threeDimL9Table F)
    (fun v : Fin 4 → F ↦ Matrix.of ![![v 0, v 1, 0], ![v 1, v 0, 0], ![0, 0, 0]])
    (fun v : Fin 4 → F ↦ Matrix.of ![![0, 0, v 2], ![0, 0, v 3], ![0, 0, 0]])
    (fun M N ↦ ![M 0 0, M 1 0, N 0 2, N 1 2])
    (fun v ↦ (threeDimL9_isBiderMatrix_iff _ _).mpr ⟨v 0, v 1, v 2, v 3, rfl, rfl⟩)
    (fun r v w i j ↦ by constructor <;> (fin_cases i <;> fin_cases j <;> simp))
    (fun v i ↦ by fin_cases i <;> simp)
    (fun M N h ↦ by
      obtain ⟨x, y, a, b, rfl, rfl⟩ := (threeDimL9_isBiderMatrix_iff M N).mp h
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩)

/-- The biderivation algebra of the three-dimensional right Leibniz algebra `L₁₀` has `F`-dimension
`4` over any field of characteristic not `2`. -/
theorem threeDimL10_bider_finrank [NeZero (2 : F)] :
    Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL10Table F))) = 4 := by
  refine finrank_bider_of_param (threeDimL10Table F)
    (fun v : Fin 4 → F ↦ Matrix.of ![![v 0, -v 1, 0], ![v 1, v 0, 0], ![0, 0, 0]])
    (fun v : Fin 4 → F ↦ Matrix.of ![![0, 0, v 2], ![0, 0, v 3], ![0, 0, 0]])
    (fun M N ↦ ![M 0 0, M 1 0, N 0 2, N 1 2])
    (fun v ↦ (threeDimL10_isBiderMatrix_iff _ _).mpr ⟨v 0, v 1, v 2, v 3, rfl, rfl⟩)
    (fun r v w i j ↦ ⟨by fin_cases i <;> fin_cases j <;> simp; ring,
      by fin_cases i <;> fin_cases j <;> simp⟩)
    (fun v i ↦ by fin_cases i <;> simp)
    (fun M N h ↦ by
      obtain ⟨x, y, a, b, rfl, rfl⟩ := (threeDimL10_isBiderMatrix_iff M N).mp h
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩)

/-- The biderivation algebra of the three-dimensional right Leibniz algebra `L₁₂(α)` has
`F`-dimension `4` for every `α ≠ 0` over any field of characteristic not `2`. -/
theorem threeDimL12_bider_finrank [NeZero (2 : F)] {α : F} (hα : α ≠ 0) :
    Module.finrank F
      (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL12Table F α))) = 4 := by
  refine finrank_bider_of_param (threeDimL12Table F α)
    (fun v : Fin 4 → F ↦ Matrix.of ![![v 0, α * v 1, 0], ![v 1, v 0 + v 1, 0], ![0, 0, 0]])
    (fun v : Fin 4 → F ↦ Matrix.of ![![0, 0, v 2], ![0, 0, v 3], ![0, 0, 0]])
    (fun M N ↦ ![M 0 0, M 1 0, N 0 2, N 1 2])
    (fun v ↦ (threeDimL12_isBiderMatrix_iff hα _ _).mpr ⟨v 0, v 1, v 2, v 3, rfl, rfl⟩)
    (fun r v w i j ↦ by constructor <;> (fin_cases i <;> fin_cases j <;> simp <;> ring))
    (fun v i ↦ by fin_cases i <;> simp)
    (fun M N h ↦ by
      obtain ⟨x, y, a, b, rfl, rfl⟩ := (threeDimL12_isBiderMatrix_iff hα M N).mp h
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩)

/-- The biderivation algebra of the three-dimensional right Leibniz algebra `L₁₃` has `F`-dimension
`6`. -/
theorem threeDimL13_bider_finrank :
    Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL13Table F))) = 6 := by
  refine finrank_bider_of_param (threeDimL13Table F)
    (fun v : Fin 6 → F ↦ Matrix.of ![![v 0, v 1, 0], ![v 2, v 3, 0], ![0, 0, 0]])
    (fun v : Fin 6 → F ↦ Matrix.of ![![0, 0, v 4], ![0, 0, v 5], ![0, 0, 0]])
    (fun M N ↦ ![M 0 0, M 0 1, M 1 0, M 1 1, N 0 2, N 1 2])
    (fun v ↦ (threeDimL13_isBiderMatrix_iff _ _).mpr ⟨v 0, v 1, v 2, v 3, v 4, v 5, rfl, rfl⟩)
    (fun r v w i j ↦ by constructor <;> (fin_cases i <;> fin_cases j <;> simp))
    (fun v i ↦ by fin_cases i <;> simp)
    (fun M N h ↦ by
      obtain ⟨x, u, v, y, a, b, rfl, rfl⟩ := (threeDimL13_isBiderMatrix_iff M N).mp h
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩)

/-- The biderivation algebra of the three-dimensional right Leibniz algebra `L₁₄` has `F`-dimension
`5`. -/
theorem threeDimL14_bider_finrank :
    Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL14Table F))) = 5 := by
  refine finrank_bider_of_param (threeDimL14Table F)
    (fun v : Fin 5 → F ↦ Matrix.of ![![2 * v 0, 0, v 1], ![v 1, 3 * v 0, v 2], ![0, 0, v 0]])
    (fun v : Fin 5 → F ↦ Matrix.of ![![0, 0, v 3], ![0, 0, v 4], ![0, 0, v 0]])
    (fun M N ↦ ![M 2 2, M 0 2, M 1 2, N 0 2, N 1 2])
    (fun v ↦ (threeDimL14_isBiderMatrix_iff _ _).mpr ⟨v 0, v 1, v 2, v 3, v 4, rfl, rfl⟩)
    (fun r v w i j ↦ by constructor <;> (fin_cases i <;> fin_cases j <;> simp <;> ring))
    (fun v i ↦ by fin_cases i <;> simp)
    (fun M N h ↦ by
      obtain ⟨x, y, z, a, b, rfl, rfl⟩ := (threeDimL14_isBiderMatrix_iff M N).mp h
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩)

/-- The biderivation algebra of the three-dimensional right Leibniz algebra `L₁₅` has `F`-dimension
`4`. -/
theorem threeDimL15_bider_finrank :
    Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL15Table F))) = 4 := by
  refine finrank_bider_of_param (threeDimL15Table F)
    (fun v : Fin 4 → F ↦ Matrix.of ![![v 0, 0, v 0], ![v 0, 0, v 1], ![0, 0, 0]])
    (fun v : Fin 4 → F ↦ Matrix.of ![![0, 0, v 2], ![0, 0, v 3], ![0, 0, 0]])
    (fun M N ↦ ![M 0 0, M 1 2, N 0 2, N 1 2])
    (fun v ↦ (threeDimL15_isBiderMatrix_iff _ _).mpr ⟨v 0, v 1, v 2, v 3, rfl, rfl⟩)
    (fun r v w i j ↦ by constructor <;> (fin_cases i <;> fin_cases j <;> simp))
    (fun v i ↦ by fin_cases i <;> simp)
    (fun M N h ↦ by
      obtain ⟨x, y, a, b, rfl, rfl⟩ := (threeDimL15_isBiderMatrix_iff M N).mp h
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩)

/-- Across all fourteen branches of the three-dimensional non-Lie right Leibniz algebra
classification over a field of characteristic not `2`, the biderivation algebra dimension lies in
the interval `[3, 7]`, attaining `3` at `L₁` and `7` at `L₈`. -/
theorem threeDim_bider_finrank_bounds [NeZero (2 : F)] :
    (3 ≤ Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL1Table F))) ∧
      Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL1Table F))) ≤ 7) ∧
    (∀ α : F, α ≠ 0 → α ≠ -1 →
      3 ≤ Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL2Table F α))) ∧
      Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL2Table F α))) ≤ 7) ∧
    (3 ≤ Module.finrank F
        (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL2Table F (-1)))) ∧
      Module.finrank F
        (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL2Table F (-1)))) ≤ 7) ∧
    (3 ≤ Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL3Table F))) ∧
      Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL3Table F))) ≤ 7) ∧
    (3 ≤ Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL4Table F))) ∧
      Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL4Table F))) ≤ 7) ∧
    (3 ≤ Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL5Table F))) ∧
      Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL5Table F))) ≤ 7) ∧
    (∀ α : F, α ≠ 0 →
      3 ≤ Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL7Table F α))) ∧
      Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL7Table F α))) ≤ 7) ∧
    (3 ≤ Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL8Table F))) ∧
      Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL8Table F))) ≤ 7) ∧
    (3 ≤ Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL9Table F))) ∧
      Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL9Table F))) ≤ 7) ∧
    (3 ≤ Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL10Table F))) ∧
      Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL10Table F))) ≤ 7) ∧
    (∀ α : F, α ≠ 0 →
      3 ≤ Module.finrank F
        (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL12Table F α))) ∧
      Module.finrank F
        (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL12Table F α))) ≤ 7) ∧
    (3 ≤ Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL13Table F))) ∧
      Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL13Table F))) ≤ 7) ∧
    (3 ≤ Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL14Table F))) ∧
      Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL14Table F))) ≤ 7) ∧
    (3 ≤ Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL15Table F))) ∧
      Module.finrank F
        (RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL15Table F))) ≤ 7) := by
  refine ⟨?_, fun _ hα hα1 ↦ ?_, ?_, ?_, ?_, ?_, fun _ hα ↦ ?_, ?_, ?_, ?_, fun _ hα ↦ ?_,
    ?_, ?_, ?_⟩
  · rw [threeDimL1_bider_finrank]; decide
  · rw [threeDimL2_bider_finrank_of_ne_neg_one hα hα1]; decide
  · rw [threeDimL2_neg_one_bider_finrank]; decide
  · rw [threeDimL3_bider_finrank]; decide
  · rw [threeDimL4_bider_finrank]; decide
  · rw [threeDimL5_bider_finrank]; decide
  · rw [threeDimL7_bider_finrank hα]; decide
  · rw [threeDimL8_bider_finrank]; decide
  · rw [threeDimL9_bider_finrank]; decide
  · rw [threeDimL10_bider_finrank]; decide
  · rw [threeDimL12_bider_finrank hα]; decide
  · rw [threeDimL13_bider_finrank]; decide
  · rw [threeDimL14_bider_finrank]; decide
  · rw [threeDimL15_bider_finrank]; decide

end Dimensions

end Papers.arxiv_2209_07892
