module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fiammetta Battaglia, Elisa Prato,
   "Generalized Laurent monomials in nonrational toric geometry", arXiv:2212.11104,
   https://arxiv.org/abs/2212.11104, DOI: https://doi.org/10.1090/conm/794/15927. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2212_11104.HRepPolytope

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology

/-!
# The Regular Dodecahedron: Geometry, Fan, Quasilattice, and Table 1

Section 3.5 polytope and fan geometry for Battaglia–Prato (`arXiv:2212.11104`), formalizing the
regular dodecahedron `Δ ⊂ ℝ³`, the simple icosahedral quasilattice `P`, the 12 inward facet
normals `X_1, ..., X_12`, the three sets of linear relations among `Y_1, ..., Y_6`, the 20
vertices and maximal cones in Table 1, the fundamental triple `(Σ_Δ, P, {X_1, ..., X_12})`, and
the nonrationality of `Δ` and `Σ_Δ`.

## Main declarations

- `Papers.arxiv_2212_11104.icosaVec`, `dodecaRays`, `icosahedralQuasilattice`,
  `isQuasilattice_icosahedralQuasilattice`, `dodecaRays_mem_icosahedralQuasilattice`,
  `icosahedralQuasilattice_eq_span_dodecaRays`.
- Linear relations: `icosaVec_three_eq`, `icosaVec_four_eq`, `icosaVec_five_eq`,
  `icosaVec_two_eq_013`, `icosaVec_four_eq_013`, `icosaVec_five_eq_013`,
  `icosaVec_one_eq_025`, `icosaVec_three_eq_025`, `icosaVec_four_eq_025`.
- `Papers.arxiv_2212_11104.dodecaVerts`, `dodecaTableIndexSet`, `dodecahedron`,
  `dodecahedron_eq_convexHull`, `dodecahedron_strict_interior`,
  `dodecahedron_tight_facet_centers`, `dodecahedron_filter_tight_vertex`,
  `dodecahedron_vertex_linearIndependent`, `dodecahedron_isSimplePolytope`.
- `Papers.arxiv_2212_11104.dodecaTriple`, `dodecaTriple_fan`, `dodecaTriple_quasilattice`,
  `dodecaTriple_rays`, `dodecahedron_isQuasirationalPolytope`, `dodecaCone`,
  `dodecaCone_mem_maximalCones`, `mem_maximalCones_dodecaTriple_iff`, `dodecaCone_injective`,
  `dodecaTriple_indexSet_dodecaCone`, `not_isRationalFan_dodecaTriple`,
  `not_isRationalPolytope_dodecahedron`.

## Source correspondence

Compiled source: `laurent.tex` (`arXiv:2212.11104`),
Section 3.5 (lines 888–970, 1001–1010, 1044–1053), Table 1, and Figures 4–5
(`stelladirossidod.pdf`, `pentagon.pdf`).

## Formalization Notes

None in this module (the chart-domain typo in `V_{136}` at line 1058 is formalized in
`DodecahedronAtlas.lean`).
-/

public section

namespace Papers.arxiv_2212_11104

open Convex Convex.PolyhedralFan
open scoped RealInnerProductSpace

/-! ### 0. Golden Ratio and `ℝ³` Coordinate Helpers -/

private lemma phi_inv_eq : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
  have h : Real.goldenRatio * (Real.goldenRatio - 1) = 1 := by
    linear_combination Real.goldenRatio_sq
  exact inv_eq_of_mul_eq_one_right h

private lemma phi_lt_two : Real.goldenRatio < 2 := by
  rw [Real.goldenRatio]
  have hsqrt : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma phi_inv_pos : (0 : ℝ) < Real.goldenRatio⁻¹ :=
  inv_pos.mpr Real.goldenRatio_pos

private lemma phi_inv_sq : Real.goldenRatio⁻¹ ^ 2 = 2 - Real.goldenRatio := by
  rw [phi_inv_eq]
  linear_combination Real.goldenRatio_sq

private lemma phi_inv_mul_phi : Real.goldenRatio⁻¹ * Real.goldenRatio = 1 :=
  inv_mul_cancel₀ Real.goldenRatio_pos.ne'

private lemma phi_mul_phi_inv : Real.goldenRatio * Real.goldenRatio⁻¹ = 1 :=
  mul_inv_cancel₀ Real.goldenRatio_pos.ne'

private lemma three_sub_phi_pos : (0 : ℝ) < 3 - Real.goldenRatio := by
  linarith [phi_lt_two]

private lemma vec3_zero {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_one {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma fin12_cases (j : Fin 12) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
    j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by
  revert j; decide

private lemma fin12_lt_six_cases {j : Fin 12} (hj : ¬(6 ≤ j.1)) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
  revert j hj; decide

private lemma fin12_ge_six_cases {j : Fin 12} (hj : 6 ≤ j.1) :
    j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by
  revert j hj; decide

private lemma inner_toLp_three (x : EuclideanSpace ℝ (Fin 3)) (u v w : ℝ) :
    ⟪x, WithLp.toLp 2 ![u, v, w]⟫ = x 0 * u + x 1 * v + x 2 * w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, vec3_zero, vec3_one, vec3_two]
  ring

private lemma toLp_three_ext {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma linearIndependent_three_of_det_ne_zero (v0 v1 v2 : EuclideanSpace ℝ (Fin 3))
    (hdet : v0 0 * (v1 1 * v2 2 - v1 2 * v2 1) -
            v0 1 * (v1 0 * v2 2 - v1 2 * v2 0) +
            v0 2 * (v1 0 * v2 1 - v1 1 * v2 0) ≠ 0) :
    LinearIndependent ℝ ![v0, v1, v2] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply, vec3_zero, vec3_one, vec3_two] at h0 h1 h2
  have hg0 : g 0 * (v0 0 * (v1 1 * v2 2 - v1 2 * v2 1) -
      v0 1 * (v1 0 * v2 2 - v1 2 * v2 0) +
      v0 2 * (v1 0 * v2 1 - v1 1 * v2 0)) = 0 := by
    linear_combination (v1 1 * v2 2 - v1 2 * v2 1) * h0 -
      (v1 0 * v2 2 - v1 2 * v2 0) * h1 + (v1 0 * v2 1 - v1 1 * v2 0) * h2
  have hg1 : g 1 * (v0 0 * (v1 1 * v2 2 - v1 2 * v2 1) -
      v0 1 * (v1 0 * v2 2 - v1 2 * v2 0) +
      v0 2 * (v1 0 * v2 1 - v1 1 * v2 0)) = 0 := by
    linear_combination -(v0 1 * v2 2 - v0 2 * v2 1) * h0 +
      (v0 0 * v2 2 - v0 2 * v2 0) * h1 - (v0 0 * v2 1 - v0 1 * v2 0) * h2
  have hg2 : g 2 * (v0 0 * (v1 1 * v2 2 - v1 2 * v2 1) -
      v0 1 * (v1 0 * v2 2 - v1 2 * v2 0) +
      v0 2 * (v1 0 * v2 1 - v1 1 * v2 0)) = 0 := by
    linear_combination (v0 1 * v1 2 - v0 2 * v1 1) * h0 -
      (v0 0 * v1 2 - v0 2 * v1 0) * h1 + (v0 0 * v1 1 - v0 1 * v1 0) * h2
  intro i
  fin_cases i
  · exact (mul_eq_zero.mp hg0).resolve_right hdet
  · exact (mul_eq_zero.mp hg1).resolve_right hdet
  · exact (mul_eq_zero.mp hg2).resolve_right hdet

/-! ### 1. Simple Icosahedral Quasilattice, Normals, and Linear Relations -/

/-- The six generating vectors `Y_1, ..., Y_6` of the simple icosahedral quasilattice `P ⊂ ℝ³`. -/
noncomputable def icosaVec : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![Real.goldenRatio⁻¹, 1, 0],
    WithLp.toLp 2 ![0, Real.goldenRatio⁻¹, 1],
    WithLp.toLp 2 ![1, 0, Real.goldenRatio⁻¹],
    WithLp.toLp 2 ![-Real.goldenRatio⁻¹, 1, 0],
    WithLp.toLp 2 ![0, -Real.goldenRatio⁻¹, 1],
    WithLp.toLp 2 ![1, 0, -Real.goldenRatio⁻¹]]

/-- Definitional unfolding of `icosaVec`. -/
theorem icosaVec_def :
    icosaVec =
      ![WithLp.toLp 2 ![Real.goldenRatio⁻¹, 1, 0],
        WithLp.toLp 2 ![0, Real.goldenRatio⁻¹, 1],
        WithLp.toLp 2 ![1, 0, Real.goldenRatio⁻¹],
        WithLp.toLp 2 ![-Real.goldenRatio⁻¹, 1, 0],
        WithLp.toLp 2 ![0, -Real.goldenRatio⁻¹, 1],
        WithLp.toLp 2 ![1, 0, -Real.goldenRatio⁻¹]] := by rfl

/-- Explicit coordinates of `Y_1 = (φ⁻¹, 1, 0)`. -/
theorem icosaVec_zero : icosaVec 0 = WithLp.toLp 2 ![Real.goldenRatio⁻¹, 1, 0] := by rfl

/-- Explicit coordinates of `Y_2 = (0, φ⁻¹, 1)`. -/
theorem icosaVec_one : icosaVec 1 = WithLp.toLp 2 ![0, Real.goldenRatio⁻¹, 1] := by rfl

/-- Explicit coordinates of `Y_3 = (1, 0, φ⁻¹)`. -/
theorem icosaVec_two : icosaVec 2 = WithLp.toLp 2 ![1, 0, Real.goldenRatio⁻¹] := by rfl

/-- Explicit coordinates of `Y_4 = (-φ⁻¹, 1, 0)`. -/
theorem icosaVec_three : icosaVec 3 = WithLp.toLp 2 ![-Real.goldenRatio⁻¹, 1, 0] := by rfl

/-- Explicit coordinates of `Y_5 = (0, -φ⁻¹, 1)`. -/
theorem icosaVec_four : icosaVec 4 = WithLp.toLp 2 ![0, -Real.goldenRatio⁻¹, 1] := by rfl

/-- Explicit coordinates of `Y_6 = (1, 0, -φ⁻¹)`. -/
theorem icosaVec_five : icosaVec 5 = WithLp.toLp 2 ![1, 0, -Real.goldenRatio⁻¹] := by rfl

/-- The twelve inward facet normals `X_1, ..., X_12` of the regular dodecahedron, with `X_j = Y_j`
and `X_{6+j} = -Y_j` for `j = 1, ..., 6`. -/
noncomputable def dodecaRays : Fin 12 → EuclideanSpace ℝ (Fin 3) :=
  fun j ↦ if h : j.1 < 6 then icosaVec ⟨j.1, h⟩ else -icosaVec ⟨j.1 - 6, by omega⟩

/-- Definitional unfolding of `dodecaRays`. -/
theorem dodecaRays_def :
    dodecaRays =
      fun j : Fin 12 ↦
        if h : j.1 < 6 then icosaVec ⟨j.1, h⟩ else -icosaVec ⟨j.1 - 6, by omega⟩ := by rfl

/-- First six dodecahedron rays equal `icosaVec j`. -/
theorem dodecaRays_of_lt (j : Fin 6) : dodecaRays ⟨j.1, by omega⟩ = icosaVec j := by
  rw [dodecaRays_def]
  simp [j.2]

/-- Last six dodecahedron rays equal `-icosaVec j`. -/
theorem dodecaRays_add_six (j : Fin 6) : dodecaRays ⟨j.1 + 6, by omega⟩ = -icosaVec j := by
  rw [dodecaRays_def]
  simp only [show ¬(j.1 + 6 < 6) by omega, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]

/-- `X_1 = Y_1`. -/
@[simp] theorem dodecaRays_zero : dodecaRays 0 = icosaVec 0 := dodecaRays_of_lt 0

/-- `X_2 = Y_2`. -/
@[simp] theorem dodecaRays_one : dodecaRays 1 = icosaVec 1 := dodecaRays_of_lt 1

/-- `X_3 = Y_3`. -/
@[simp] theorem dodecaRays_two : dodecaRays 2 = icosaVec 2 := dodecaRays_of_lt 2

/-- `X_4 = Y_4`. -/
@[simp] theorem dodecaRays_three : dodecaRays 3 = icosaVec 3 := dodecaRays_of_lt 3

/-- `X_5 = Y_5`. -/
@[simp] theorem dodecaRays_four : dodecaRays 4 = icosaVec 4 := dodecaRays_of_lt 4

/-- `X_6 = Y_6`. -/
@[simp] theorem dodecaRays_five : dodecaRays 5 = icosaVec 5 := dodecaRays_of_lt 5

/-- `X_7 = -Y_1`. -/
@[simp] theorem dodecaRays_six : dodecaRays 6 = -icosaVec 0 := dodecaRays_add_six 0

/-- `X_8 = -Y_2`. -/
@[simp] theorem dodecaRays_seven : dodecaRays 7 = -icosaVec 1 := dodecaRays_add_six 1

/-- `X_9 = -Y_3`. -/
@[simp] theorem dodecaRays_eight : dodecaRays 8 = -icosaVec 2 := dodecaRays_add_six 2

/-- `X_10 = -Y_4`. -/
@[simp] theorem dodecaRays_nine : dodecaRays 9 = -icosaVec 3 := dodecaRays_add_six 3

/-- `X_11 = -Y_5`. -/
@[simp] theorem dodecaRays_ten : dodecaRays 10 = -icosaVec 4 := dodecaRays_add_six 4

/-- `X_12 = -Y_6`. -/
@[simp] theorem dodecaRays_eleven : dodecaRays 11 = -icosaVec 5 := dodecaRays_add_six 5

/-- The simple icosahedral quasilattice `P = span_ℤ {Y_1, ..., Y_6} ⊂ ℝ³`. -/
noncomputable def icosahedralQuasilattice : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℤ (Set.range icosaVec)

/-- Definitional unfolding of `icosahedralQuasilattice`. -/
theorem icosahedralQuasilattice_def :
    icosahedralQuasilattice = Submodule.span ℤ (Set.range icosaVec) := by rfl

/-- Every inward facet normal `X_j` belongs to the simple icosahedral quasilattice `P`. -/
theorem dodecaRays_mem_icosahedralQuasilattice (j : Fin 12) :
    dodecaRays j ∈ icosahedralQuasilattice := by
  rw [dodecaRays_def, icosahedralQuasilattice_def]
  dsimp only
  split_ifs with h
  · exact Submodule.subset_span ⟨⟨j.1, h⟩, rfl⟩
  · exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨j.1 - 6, by omega⟩, rfl⟩)

/-- The simple icosahedral quasilattice `P` is equally generated over `ℤ` by all 12 normals
`X_1, ..., X_12`. -/
theorem icosahedralQuasilattice_eq_span_dodecaRays :
    icosahedralQuasilattice = Submodule.span ℤ (Set.range dodecaRays) := by
  refine le_antisymm ?_ ?_
  · rw [icosahedralQuasilattice_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨⟨i.1, by omega⟩, dodecaRays_of_lt i⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact dodecaRays_mem_icosahedralQuasilattice j

/-- The first three generators `{Y_1, Y_2, Y_3}` are linearly independent over `ℝ`. -/
theorem icosaVec_zero_one_two_linearIndependent :
    LinearIndependent ℝ ![icosaVec 0, icosaVec 1, icosaVec 2] := by
  apply linearIndependent_three_of_det_ne_zero
  simp only [icosaVec_zero, icosaVec_one, icosaVec_two, vec3_zero, vec3_one, vec3_two]
  have hpos : (0 : ℝ) < Real.goldenRatio⁻¹ ^ 3 + 1 := by positivity [phi_inv_pos]
  nlinarith

/-- The simple icosahedral quasilattice `P` is a quasilattice in `ℝ³`. -/
theorem isQuasilattice_icosahedralQuasilattice : IsQuasilattice icosahedralQuasilattice := by
  rw [isQuasilattice_iff]
  refine ⟨?_, ?_⟩
  · rw [icosahedralQuasilattice_def]
    exact Submodule.fg_span (Set.finite_range _)
  · have hsub : Submodule.span ℝ (Set.range ![icosaVec 0, icosaVec 1, icosaVec 2]) ≤
        Submodule.span ℝ (icosahedralQuasilattice : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      apply Submodule.subset_span
      rw [SetLike.mem_coe, icosahedralQuasilattice_def]
      fin_cases k
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
    have htop : Submodule.span ℝ (Set.range ![icosaVec 0, icosaVec 1, icosaVec 2]) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_eq_card icosaVec_zero_one_two_linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin]
    exact top_unique (htop ▸ hsub)

/-- First linear relation in the basis `{Y_1, Y_2, Y_3}`:
`Y_4 = φ⁻¹ Y_1 + φ⁻¹ Y_2 - Y_3`. -/
theorem icosaVec_three_eq :
    icosaVec 3 = Real.goldenRatio⁻¹ • icosaVec 0 + Real.goldenRatio⁻¹ • icosaVec 1 -
      icosaVec 2 := by
  have hinv := phi_inv_eq; have hsq := phi_inv_sq
  apply toLp_three_ext <;>
  · simp only [icosaVec_zero, icosaVec_one, icosaVec_two, icosaVec_three,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two]
    nlinarith

/-- Second linear relation in the basis `{Y_1, Y_2, Y_3}`:
`Y_5 = -Y_1 + φ⁻¹ Y_2 + φ⁻¹ Y_3`. -/
theorem icosaVec_four_eq :
    icosaVec 4 = -icosaVec 0 + Real.goldenRatio⁻¹ • icosaVec 1 +
      Real.goldenRatio⁻¹ • icosaVec 2 := by
  have hinv := phi_inv_eq; have hsq := phi_inv_sq
  apply toLp_three_ext <;>
  · simp only [icosaVec_zero, icosaVec_one, icosaVec_two, icosaVec_four,
      PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two]
    nlinarith

/-- Third linear relation in the basis `{Y_1, Y_2, Y_3}`:
`Y_6 = φ⁻¹ Y_1 - Y_2 + φ⁻¹ Y_3`. -/
theorem icosaVec_five_eq :
    icosaVec 5 = Real.goldenRatio⁻¹ • icosaVec 0 - icosaVec 1 +
      Real.goldenRatio⁻¹ • icosaVec 2 := by
  have hinv := phi_inv_eq; have hsq := phi_inv_sq
  apply toLp_three_ext <;>
  · simp only [icosaVec_zero, icosaVec_one, icosaVec_two, icosaVec_five,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two]
    nlinarith

/-- Rewritten relation in the basis `{Y_1, Y_2, Y_4}`:
`Y_3 = φ⁻¹ Y_1 + φ⁻¹ Y_2 - Y_4`. -/
theorem icosaVec_two_eq_013 :
    icosaVec 2 = Real.goldenRatio⁻¹ • icosaVec 0 + Real.goldenRatio⁻¹ • icosaVec 1 -
      icosaVec 3 := by
  rw [icosaVec_three_eq]; abel

/-- Rewritten relation in the basis `{Y_1, Y_2, Y_4}`:
`Y_5 = -φ⁻¹ Y_1 + Y_2 - φ⁻¹ Y_4`. -/
theorem icosaVec_four_eq_013 :
    icosaVec 4 = -Real.goldenRatio⁻¹ • icosaVec 0 + icosaVec 1 -
      Real.goldenRatio⁻¹ • icosaVec 3 := by
  have hinv := phi_inv_eq; have hsq := phi_inv_sq
  apply toLp_three_ext <;>
  · simp only [icosaVec_zero, icosaVec_one, icosaVec_three, icosaVec_four,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two]
    nlinarith

/-- Rewritten relation in the basis `{Y_1, Y_2, Y_4}`:
`Y_6 = Y_1 - φ⁻¹ Y_2 - φ⁻¹ Y_4`. -/
theorem icosaVec_five_eq_013 :
    icosaVec 5 = icosaVec 0 - Real.goldenRatio⁻¹ • icosaVec 1 -
      Real.goldenRatio⁻¹ • icosaVec 3 := by
  have hinv := phi_inv_eq; have hsq := phi_inv_sq
  apply toLp_three_ext <;>
  · simp only [icosaVec_zero, icosaVec_one, icosaVec_three, icosaVec_five,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two]
    nlinarith

/-- Rewritten relation in the basis `{Y_1, Y_3, Y_6}`:
`Y_2 = φ⁻¹ Y_1 + φ⁻¹ Y_3 - Y_6`. -/
theorem icosaVec_one_eq_025 :
    icosaVec 1 = Real.goldenRatio⁻¹ • icosaVec 0 + Real.goldenRatio⁻¹ • icosaVec 2 -
      icosaVec 5 := by
  rw [icosaVec_five_eq]; abel

/-- Rewritten relation in the basis `{Y_1, Y_3, Y_6}`:
`Y_4 = Y_1 - φ⁻¹ Y_3 - φ⁻¹ Y_6`. -/
theorem icosaVec_three_eq_025 :
    icosaVec 3 = icosaVec 0 - Real.goldenRatio⁻¹ • icosaVec 2 -
      Real.goldenRatio⁻¹ • icosaVec 5 := by
  have hinv := phi_inv_eq; have hsq := phi_inv_sq
  apply toLp_three_ext <;>
  · simp only [icosaVec_zero, icosaVec_two, icosaVec_three, icosaVec_five,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two]
    nlinarith

/-- Rewritten relation in the basis `{Y_1, Y_3, Y_6}`:
`Y_5 = -φ⁻¹ Y_1 + Y_3 - φ⁻¹ Y_6`. -/
theorem icosaVec_four_eq_025 :
    icosaVec 4 = -Real.goldenRatio⁻¹ • icosaVec 0 + icosaVec 2 -
      Real.goldenRatio⁻¹ • icosaVec 5 := by
  have hinv := phi_inv_eq; have hsq := phi_inv_sq
  apply toLp_three_ext <;>
  · simp only [icosaVec_zero, icosaVec_two, icosaVec_four, icosaVec_five,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two]
    nlinarith

/-! ### 2. The 20 Vertices (Table 1 Order) and Regular Dodecahedron -/

/-- The 20 vertices of the regular dodecahedron `Δ` in the exact order of Table 1 (`σ_1..σ_20`). -/
noncomputable def dodecaVerts : Fin 20 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![-1, -1, -1],
    WithLp.toLp 2 ![0, -Real.goldenRatio, -Real.goldenRatio⁻¹],
    WithLp.toLp 2 ![-Real.goldenRatio, -Real.goldenRatio⁻¹, 0],
    WithLp.toLp 2 ![0, -Real.goldenRatio, Real.goldenRatio⁻¹],
    WithLp.toLp 2 ![-1, -1, 1],
    WithLp.toLp 2 ![-Real.goldenRatio⁻¹, 0, -Real.goldenRatio],
    WithLp.toLp 2 ![1, -1, -1],
    WithLp.toLp 2 ![Real.goldenRatio⁻¹, 0, -Real.goldenRatio],
    WithLp.toLp 2 ![-1, 1, -1],
    WithLp.toLp 2 ![-Real.goldenRatio, Real.goldenRatio⁻¹, 0],
    WithLp.toLp 2 ![1, -1, 1],
    WithLp.toLp 2 ![Real.goldenRatio, -Real.goldenRatio⁻¹, 0],
    WithLp.toLp 2 ![0, Real.goldenRatio, -Real.goldenRatio⁻¹],
    WithLp.toLp 2 ![1, 1, -1],
    WithLp.toLp 2 ![-1, 1, 1],
    WithLp.toLp 2 ![-Real.goldenRatio⁻¹, 0, Real.goldenRatio],
    WithLp.toLp 2 ![1, 1, 1],
    WithLp.toLp 2 ![0, Real.goldenRatio, Real.goldenRatio⁻¹],
    WithLp.toLp 2 ![Real.goldenRatio, Real.goldenRatio⁻¹, 0],
    WithLp.toLp 2 ![Real.goldenRatio⁻¹, 0, Real.goldenRatio]]

/-- Definitional unfolding of `dodecaVerts`. -/
theorem dodecaVerts_def :
    dodecaVerts =
      ![WithLp.toLp 2 ![-1, -1, -1],
        WithLp.toLp 2 ![0, -Real.goldenRatio, -Real.goldenRatio⁻¹],
        WithLp.toLp 2 ![-Real.goldenRatio, -Real.goldenRatio⁻¹, 0],
        WithLp.toLp 2 ![0, -Real.goldenRatio, Real.goldenRatio⁻¹],
        WithLp.toLp 2 ![-1, -1, 1],
        WithLp.toLp 2 ![-Real.goldenRatio⁻¹, 0, -Real.goldenRatio],
        WithLp.toLp 2 ![1, -1, -1],
        WithLp.toLp 2 ![Real.goldenRatio⁻¹, 0, -Real.goldenRatio],
        WithLp.toLp 2 ![-1, 1, -1],
        WithLp.toLp 2 ![-Real.goldenRatio, Real.goldenRatio⁻¹, 0],
        WithLp.toLp 2 ![1, -1, 1],
        WithLp.toLp 2 ![Real.goldenRatio, -Real.goldenRatio⁻¹, 0],
        WithLp.toLp 2 ![0, Real.goldenRatio, -Real.goldenRatio⁻¹],
        WithLp.toLp 2 ![1, 1, -1],
        WithLp.toLp 2 ![-1, 1, 1],
        WithLp.toLp 2 ![-Real.goldenRatio⁻¹, 0, Real.goldenRatio],
        WithLp.toLp 2 ![1, 1, 1],
        WithLp.toLp 2 ![0, Real.goldenRatio, Real.goldenRatio⁻¹],
        WithLp.toLp 2 ![Real.goldenRatio, Real.goldenRatio⁻¹, 0],
        WithLp.toLp 2 ![Real.goldenRatio⁻¹, 0, Real.goldenRatio]] := by rfl

/-- The 20 active-ray index sets `I_{σ_1}, ..., I_{σ_20}` from Table 1 (0-based in `Fin 12`). -/
def dodecaTableIndexSet : Fin 20 → Finset (Fin 12) :=
  ![{0, 1, 2}, {0, 1, 3}, {0, 2, 5}, {0, 3, 10}, {0, 5, 10},
    {1, 2, 4}, {1, 3, 11}, {1, 4, 11}, {2, 4, 9}, {2, 5, 9},
    {3, 8, 10}, {3, 8, 11}, {4, 6, 9}, {4, 6, 11}, {5, 7, 9},
    {5, 7, 10}, {6, 7, 8}, {6, 7, 9}, {6, 8, 11}, {7, 8, 10}]

/-- Definitional unfolding of `dodecaTableIndexSet`. -/
theorem dodecaTableIndexSet_def :
    dodecaTableIndexSet =
      ![{0, 1, 2}, {0, 1, 3}, {0, 2, 5}, {0, 3, 10}, {0, 5, 10},
        {1, 2, 4}, {1, 3, 11}, {1, 4, 11}, {2, 4, 9}, {2, 5, 9},
        {3, 8, 10}, {3, 8, 11}, {4, 6, 9}, {4, 6, 11}, {5, 7, 9},
        {5, 7, 10}, {6, 7, 8}, {6, 7, 9}, {6, 8, 11}, {7, 8, 10}] := by rfl

/-- Index set for `σ_1` (`{1, 2, 3}` in 1-based indexing). -/
@[simp] theorem dodecaTableIndexSet_zero : dodecaTableIndexSet 0 = {0, 1, 2} := by rfl

/-- Index set for `σ_2` (`{1, 2, 4}` in 1-based indexing). -/
@[simp] theorem dodecaTableIndexSet_one : dodecaTableIndexSet 1 = {0, 1, 3} := by rfl

/-- Index set for `σ_3` (`{1, 3, 6}` in 1-based indexing). -/
@[simp] theorem dodecaTableIndexSet_two : dodecaTableIndexSet 2 = {0, 2, 5} := by rfl

/-- The regular dodecahedron `Δ = {x ∈ ℝ³ | ∀ j, -φ ≤ ⟪x, X_j⟫}`. -/
def dodecahedron : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ j : Fin 12, -Real.goldenRatio ≤ ⟪x, dodecaRays j⟫}

/-- Definitional unfolding of `dodecahedron`. -/
theorem dodecahedron_def :
    dodecahedron = {x | ∀ j : Fin 12, -Real.goldenRatio ≤ ⟪x, dodecaRays j⟫} := by rfl

/-- Membership characterization of `dodecahedron`. -/
@[simp]
theorem mem_dodecahedron_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ dodecahedron ↔ ∀ j : Fin 12, -Real.goldenRatio ≤ ⟪x, dodecaRays j⟫ := by
  rw [dodecahedron_def, Set.mem_ofPred_eq]

/-! #### Coordinate Sign-Flip Symmetry -/

private def signVal (b : Bool) : ℝ := if b then 1 else -1

private lemma signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> simp [signVal]

private def flipSign (s : Bool × Bool × Bool) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![signVal s.1 * x 0, signVal s.2.1 * x 1, signVal s.2.2 * x 2]
  invFun x := WithLp.toLp 2 ![signVal s.1 * x 0, signVal s.2.1 * x 1, signVal s.2.2 * x 2]
  map_add' x y := by apply toLp_three_ext <;> simp [vec3_two, mul_add]
  map_smul' c x := by apply toLp_three_ext <;> simp [vec3_two, mul_left_comm]
  left_inv x := by
    apply toLp_three_ext <;>
      simp only [vec3_zero, vec3_one, vec3_two, ← mul_assoc, signVal_mul_self, one_mul]
  right_inv x := by
    apply toLp_three_ext <;>
      simp only [vec3_zero, vec3_one, vec3_two, ← mul_assoc, signVal_mul_self, one_mul]

private lemma flipSign_invol (s : Bool × Bool × Bool) (x : EuclideanSpace ℝ (Fin 3)) :
    flipSign s (flipSign s x) = x :=
  (flipSign s).left_inv x

private lemma inner_flipSign (s : Bool × Bool × Bool) (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪flipSign s x, flipSign s y⟫ = ⟪x, y⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [flipSign, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    RCLike.inner_apply, conj_trivial, vec3_zero, vec3_one, vec3_two]
  have h1 := signVal_mul_self s.1
  have h2 := signVal_mul_self s.2.1
  have h3 := signVal_mul_self s.2.2
  linear_combination (y 0 * x 0) * h1 + (y 1 * x 1) * h2 + (y 2 * x 2) * h3

private def permRay (s : Bool × Bool × Bool) (j : Fin 12) : Fin 12 :=
  match j with
  | ⟨0, _⟩ => match s.1, s.2.1 with
    | true, true => 0 | false, true => 3 | false, false => 6 | true, false => 9
  | ⟨3, _⟩ => match s.1, s.2.1 with
    | true, true => 3 | false, true => 0 | false, false => 9 | true, false => 6
  | ⟨6, _⟩ => match s.1, s.2.1 with
    | true, true => 6 | false, true => 9 | false, false => 0 | true, false => 3
  | ⟨9, _⟩ => match s.1, s.2.1 with
    | true, true => 9 | false, true => 6 | false, false => 3 | true, false => 0
  | ⟨1, _⟩ => match s.2.1, s.2.2 with
    | true, true => 1 | false, true => 4 | false, false => 7 | true, false => 10
  | ⟨4, _⟩ => match s.2.1, s.2.2 with
    | true, true => 4 | false, true => 1 | false, false => 10 | true, false => 7
  | ⟨7, _⟩ => match s.2.1, s.2.2 with
    | true, true => 7 | false, true => 10 | false, false => 1 | true, false => 4
  | ⟨10, _⟩ => match s.2.1, s.2.2 with
    | true, true => 10 | false, true => 7 | false, false => 4 | true, false => 1
  | ⟨2, _⟩ => match s.1, s.2.2 with
    | true, true => 2 | true, false => 5 | false, false => 8 | false, true => 11
  | ⟨5, _⟩ => match s.1, s.2.2 with
    | true, true => 5 | true, false => 2 | false, false => 11 | false, true => 8
  | ⟨8, _⟩ => match s.1, s.2.2 with
    | true, true => 8 | true, false => 11 | false, false => 2 | false, true => 5
  | ⟨11, _⟩ => match s.1, s.2.2 with
    | true, true => 11 | true, false => 8 | false, false => 5 | false, true => 2

private lemma permRay_invol (s : Bool × Bool × Bool) (j : Fin 12) :
    permRay s (permRay s j) = j := by
  revert s j
  decide

private lemma flipSign_dodecaRays (s : Bool × Bool × Bool) (j : Fin 12) :
    flipSign s (dodecaRays j) = dodecaRays (permRay s j) := by
  rcases s with ⟨s0, s1, s2⟩
  fin_cases j <;> cases s0 <;> cases s1 <;> cases s2 <;>
    (apply toLp_three_ext <;>
      simp [flipSign, signVal, permRay, icosaVec_zero, icosaVec_one, icosaVec_two,
        icosaVec_three, icosaVec_four, icosaVec_five, vec3_two])

private lemma flipSign_mem_dodecahedron_iff (s : Bool × Bool × Bool)
    {x : EuclideanSpace ℝ (Fin 3)} :
    flipSign s x ∈ dodecahedron ↔ x ∈ dodecahedron := by
  simp only [mem_dodecahedron_iff]
  constructor
  · intro h j
    have h' := h (permRay s j)
    rwa [← flipSign_dodecaRays, inner_flipSign] at h'
  · intro h j
    rw [← inner_flipSign s (flipSign s x) (dodecaRays j), flipSign_invol, flipSign_dodecaRays]
    exact h (permRay s j)

private def vertRep : Fin 20 → Fin 20 :=
  ![0, 1, 2, 1, 0, 5, 0, 5, 0, 2, 0, 2, 1, 0, 0, 5, 0, 1, 2, 5]

private def vertSign : Fin 20 → Bool × Bool × Bool :=
  ![(true, true, true), (true, true, true), (true, true, true), (true, true, false),
    (true, true, false), (true, true, true), (false, true, true), (false, true, true),
    (true, false, true), (true, false, true), (false, true, false), (false, true, true),
    (true, false, true), (false, false, true), (true, false, false), (true, true, false),
    (false, false, false), (true, false, false), (false, false, true), (false, true, false)]

private lemma vertRep_mem (i : Fin 20) :
    vertRep i = 0 ∨ vertRep i = 1 ∨ vertRep i = 2 ∨ vertRep i = 5 := by
  revert i; decide

private lemma dodecaVerts_eq_flipSign (i : Fin 20) :
    dodecaVerts i = flipSign (vertSign i) (dodecaVerts (vertRep i)) := by
  fin_cases i <;>
    (apply toLp_three_ext <;>
      simp [dodecaVerts, vertRep, vertSign, flipSign, signVal, vec3_two])

private lemma dodecaTableIndexSet_eq_image (i : Fin 20) :
    dodecaTableIndexSet i = (dodecaTableIndexSet (vertRep i)).image (permRay (vertSign i)) := by
  revert i; decide

private lemma flipSign_rep_mem_range (s : Bool × Bool × Bool) :
    flipSign s (dodecaVerts 0) ∈ Set.range dodecaVerts ∧
    flipSign s (dodecaVerts 1) ∈ Set.range dodecaVerts ∧
    flipSign s (dodecaVerts 2) ∈ Set.range dodecaVerts ∧
    flipSign s (dodecaVerts 5) ∈ Set.range dodecaVerts := by
  rcases s with ⟨s0, s1, s2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases s0 <;> cases s1 <;> cases s2
    · exact ⟨16, by apply toLp_three_ext <;> simp [dodecaVerts, flipSign, signVal]⟩
    · exact ⟨13, by apply toLp_three_ext <;> simp [dodecaVerts, flipSign, signVal]⟩
    · exact ⟨10, by apply toLp_three_ext <;> simp [dodecaVerts, flipSign, signVal]⟩
    · exact ⟨6, by apply toLp_three_ext <;> simp [dodecaVerts, flipSign, signVal]⟩
    · exact ⟨14, by apply toLp_three_ext <;> simp [dodecaVerts, flipSign, signVal]⟩
    · exact ⟨8, by apply toLp_three_ext <;> simp [dodecaVerts, flipSign, signVal]⟩
    · exact ⟨4, by apply toLp_three_ext <;> simp [dodecaVerts, flipSign, signVal]⟩
    · exact ⟨0, by apply toLp_three_ext <;> simp [dodecaVerts, flipSign, signVal]⟩
  · cases s1 <;> cases s2
    · exact ⟨17, by apply toLp_three_ext <;> simp [dodecaVerts, flipSign, signVal]⟩
    · exact ⟨12, by apply toLp_three_ext <;> simp [dodecaVerts, flipSign, signVal]⟩
    · exact ⟨3, by apply toLp_three_ext <;> simp [dodecaVerts, flipSign, signVal]⟩
    · exact ⟨1, by apply toLp_three_ext <;> simp [dodecaVerts, flipSign, signVal]⟩
  · cases s0 <;> cases s1
    · exact ⟨18, by apply toLp_three_ext <;> simp [dodecaVerts, flipSign, signVal]⟩
    · exact ⟨11, by apply toLp_three_ext <;> simp [dodecaVerts, flipSign, signVal]⟩
    · exact ⟨9, by apply toLp_three_ext <;> simp [dodecaVerts, flipSign, signVal]⟩
    · exact ⟨2, by apply toLp_three_ext <;> simp [dodecaVerts, flipSign, signVal]⟩
  · cases s0 <;> cases s2
    · exact ⟨19, by apply toLp_three_ext <;> simp [dodecaVerts, flipSign, signVal]⟩
    · exact ⟨7, by apply toLp_three_ext <;> simp [dodecaVerts, flipSign, signVal]⟩
    · exact ⟨15, by apply toLp_three_ext <;> simp [dodecaVerts, flipSign, signVal]⟩
    · exact ⟨5, by apply toLp_three_ext <;> simp [dodecaVerts, flipSign, signVal]⟩

/-! #### H/V-Representation Equivalence via Krein–Milman -/

private lemma convex_dodecahedron : Convex ℝ dodecahedron := by
  intro x hx y hy a b ha hb hab
  rw [mem_dodecahedron_iff] at hx hy ⊢
  intro j
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 := mul_le_mul_of_nonneg_left (hx j) ha
  have h2 := mul_le_mul_of_nonneg_left (hy j) hb
  have h3 : a * (-Real.goldenRatio) + b * (-Real.goldenRatio) = -Real.goldenRatio := by
    linear_combination -Real.goldenRatio * hab
  linarith

private lemma isCompact_dodecahedron : IsCompact dodecahedron := by
  have hclosed : IsClosed dodecahedron := by
    have heq : dodecahedron = ⋂ j : Fin 12, {x | -Real.goldenRatio ≤ ⟪x, dodecaRays j⟫} := by
      ext x; simp [mem_dodecahedron_iff]
    rw [heq]
    exact isClosed_iInter fun j ↦
      isClosed_le continuous_const (continuous_id.inner continuous_const)
  have hsub : dodecahedron ⊆ Metric.closedBall 0 (3 * Real.goldenRatio) := by
    intro x hx
    rw [mem_dodecahedron_iff] at hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    have h3 := hx 3; have h4 := hx 4; have h5 := hx 5
    have h6 := hx 6; have h7 := hx 7; have h8 := hx 8
    have h9 := hx 9; have h10 := hx 10; have h11 := hx 11
    simp only [dodecaRays_zero, dodecaRays_one, dodecaRays_two, dodecaRays_three,
      dodecaRays_four, dodecaRays_five, dodecaRays_six, dodecaRays_seven, dodecaRays_eight,
      dodecaRays_nine, dodecaRays_ten, dodecaRays_eleven, inner_neg_right,
      icosaVec_zero, icosaVec_one, icosaVec_two, icosaVec_three, icosaVec_four, icosaVec_five,
      inner_toLp_three] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    have hx0 : |x 0| ≤ Real.goldenRatio := abs_le.mpr ⟨by linarith, by linarith⟩
    have hx1 : |x 1| ≤ Real.goldenRatio := abs_le.mpr ⟨by linarith, by linarith⟩
    have hx2 : |x 2| ≤ Real.goldenRatio := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hphi_nn : 0 ≤ Real.goldenRatio := Real.goldenRatio_pos.le
    have hsq : ‖x‖ ^ 2 ≤ (3 * Real.goldenRatio) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      have s0 : x 0 ^ 2 ≤ Real.goldenRatio ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_nonneg hphi_nn] using hx0)
      have s1 : x 1 ^ 2 ≤ Real.goldenRatio ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_nonneg hphi_nn] using hx1)
      have s2 : x 2 ^ 2 ≤ Real.goldenRatio ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_nonneg hphi_nn] using hx2)
      nlinarith
    nlinarith [norm_nonneg x]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    (3 * Real.goldenRatio)).of_isClosed_subset hclosed hsub

private lemma dodecaVerts_rep_mem_and_tight (i : Fin 20) (hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 5) :
    dodecaVerts i ∈ dodecahedron ∧
      Finset.univ.filter (fun j : Fin 12 ↦ ⟪dodecaVerts i, dodecaRays j⟫ = -Real.goldenRatio) =
        dodecaTableIndexSet i := by
  have hphi := Real.one_lt_goldenRatio; have hphi2 := phi_lt_two
  have hphi_sq := Real.goldenRatio_sq
  have h0 : dodecaVerts 0 = WithLp.toLp 2 ![-1, -1, -1] := rfl
  have h1 : dodecaVerts 1 = WithLp.toLp 2 ![0, -Real.goldenRatio, -Real.goldenRatio⁻¹] := rfl
  have h2 : dodecaVerts 2 = WithLp.toLp 2 ![-Real.goldenRatio, -Real.goldenRatio⁻¹, 0] := rfl
  have h5 : dodecaVerts 5 = WithLp.toLp 2 ![-Real.goldenRatio⁻¹, 0, -Real.goldenRatio] := rfl
  have ht5 : dodecaTableIndexSet 5 = {1, 2, 4} := by decide
  rcases hi with rfl | rfl | rfl | rfl <;>
  · refine ⟨?_, ?_⟩
    · rw [mem_dodecahedron_iff]
      intro j
      rcases fin12_cases j with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [h0, h1, h2, h5, icosaVec_zero, icosaVec_one, icosaVec_two, icosaVec_three,
        icosaVec_four, icosaVec_five, inner_toLp_three, vec3_two, phi_inv_eq, -inv_div]
      all_goals nlinarith
    · ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dodecaTableIndexSet_zero,
        dodecaTableIndexSet_one, dodecaTableIndexSet_two, ht5]
      rcases fin12_cases j with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [h0, h1, h2, h5, icosaVec_zero, icosaVec_one, icosaVec_two, icosaVec_three,
        icosaVec_four, icosaVec_five, inner_toLp_three, vec3_two, phi_inv_eq, -inv_div]
      all_goals nlinarith

/-- Every vertex `dodecaVerts i` lies in the regular dodecahedron `Δ`. -/
theorem dodecaVerts_mem_dodecahedron (i : Fin 20) : dodecaVerts i ∈ dodecahedron := by
  rw [dodecaVerts_eq_flipSign i, flipSign_mem_dodecahedron_iff]
  exact (dodecaVerts_rep_mem_and_tight (vertRep i) (vertRep_mem i)).1

/-- Singleton subset inclusion `{dodecaVerts i} ⊆ dodecahedron`. -/
theorem dodecaVert_subset_dodecahedron (i : Fin 20) : {dodecaVerts i} ⊆ dodecahedron :=
  Set.singleton_subset_iff.mpr (dodecaVerts_mem_dodecahedron i)

private lemma extremePoints_flipSign (s : Bool × Bool × Bool) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ dodecahedron.extremePoints ℝ) :
    flipSign s x ∈ dodecahedron.extremePoints ℝ := by
  refine ⟨(flipSign_mem_dodecahedron_iff s).mpr hx.1, ?_⟩
  intro u hu v hv ⟨a, b, ha, hb, hab, heq⟩
  have hseg' : x ∈ openSegment ℝ (flipSign s u) (flipSign s v) :=
    ⟨a, b, ha, hb, hab, by
      simpa [map_add, map_smul, flipSign_invol] using congrArg (flipSign s) heq⟩
  have hu_eq : flipSign s u = x :=
    hx.2 ((flipSign_mem_dodecahedron_iff s).mpr hu) ((flipSign_mem_dodecahedron_iff s).mpr hv) hseg'
  simpa [flipSign_invol] using congrArg (flipSign s) hu_eq

private lemma eq_zero_of_orth_tight_of_mem_extremePoints {y w : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ dodecahedron.extremePoints ℝ)
    (horth : ∀ j : Fin 12, ⟪y, dodecaRays j⟫ = -Real.goldenRatio → ⟪w, dodecaRays j⟫ = 0) :
    w = 0 := by
  classical
  let S : Finset (Fin 12) :=
    Finset.univ.filter (fun j : Fin 12 ↦ -Real.goldenRatio < ⟪y, dodecaRays j⟫)
  have hstep : ∃ t : ℝ, 0 < t ∧
      ∀ k ∈ S, t * |⟪w, dodecaRays k⟫| ≤ ⟪y, dodecaRays k⟫ - (-Real.goldenRatio) := by
    by_cases hSne : S.Nonempty
    · let δ : Fin 12 → ℝ :=
        fun k ↦ (⟪y, dodecaRays k⟫ - (-Real.goldenRatio)) / (|⟪w, dodecaRays k⟫| + 1)
      let t : ℝ := S.inf' hSne δ
      have ht_pos : 0 < t := by
        rw [Finset.lt_inf'_iff]
        intro k hk
        exact div_pos (sub_pos.mpr (Finset.mem_filter.mp hk).2) (by positivity)
      refine ⟨t, ht_pos, fun k hk ↦ ?_⟩
      have htle : t ≤ δ k := Finset.inf'_le δ hk
      have hlt : -Real.goldenRatio < ⟪y, dodecaRays k⟫ := (Finset.mem_filter.mp hk).2
      calc t * |⟪w, dodecaRays k⟫|
          ≤ δ k * |⟪w, dodecaRays k⟫| := mul_le_mul_of_nonneg_right htle (abs_nonneg _)
        _ ≤ δ k * (|⟪w, dodecaRays k⟫| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith)
              (div_nonneg (sub_nonneg.mpr hlt.le) (by positivity))
        _ = ⟪y, dodecaRays k⟫ - (-Real.goldenRatio) := by
            dsimp [δ]; exact div_mul_cancel₀ _ (by positivity)
    · exact ⟨1, zero_lt_one, fun k hk ↦ (hSne ⟨k, hk⟩).elim⟩
  obtain ⟨t, ht_pos, hbound⟩ := hstep
  have hplus : y + t • w ∈ dodecahedron := by
    rw [mem_dodecahedron_iff]
    intro j
    rcases eq_or_lt_of_le (mem_dodecahedron_iff.mp hy.1 j) with heq | hlt
    · rw [inner_add_left, real_inner_smul_left, horth j heq.symm, mul_zero, add_zero, ← heq]
    · have hb := hbound j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
      rw [inner_add_left, real_inner_smul_left]
      linarith [mul_le_mul_of_nonneg_left (neg_abs_le ⟪w, dodecaRays j⟫) ht_pos.le]
  have hminus : y - t • w ∈ dodecahedron := by
    rw [mem_dodecahedron_iff]
    intro j
    rcases eq_or_lt_of_le (mem_dodecahedron_iff.mp hy.1 j) with heq | hlt
    · rw [inner_sub_left, real_inner_smul_left, horth j heq.symm, mul_zero, sub_zero, ← heq]
    · have hb := hbound j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
      rw [inner_sub_left, real_inner_smul_left]
      linarith [mul_le_mul_of_nonneg_left (le_abs_self ⟪w, dodecaRays j⟫) ht_pos.le]
  have hseg : y ∈ openSegment ℝ (y + t • w) (y - t • w) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have heq : y + t • w = y := hy.2 hplus hminus hseg
  have htw : t • w = 0 := by simpa using congrArg (· - y) heq
  exact (smul_eq_zero.mp htw).resolve_left ht_pos.ne'

private lemma extremePoint_nonpos_eq_rep {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ dodecahedron.extremePoints ℝ) (hy0 : y 0 ≤ 0) (hy1 : y 1 ≤ 0) (hy2 : y 2 ≤ 0) :
    y = dodecaVerts 0 ∨ y = dodecaVerts 1 ∨ y = dodecaVerts 2 ∨ y = dodecaVerts 5 := by
  have hyP := mem_dodecahedron_iff.mp hy.1
  have h0 := hyP 0; have h1 := hyP 1; have h2 := hyP 2
  have h3 := hyP 3; have h4 := hyP 4; have h5 := hyP 5
  simp only [dodecaRays_zero, dodecaRays_one, dodecaRays_two, dodecaRays_three, dodecaRays_four,
    dodecaRays_five, icosaVec_zero, icosaVec_one, icosaVec_two, icosaVec_three, icosaVec_four,
    icosaVec_five, inner_toLp_three] at h0 h1 h2 h3 h4 h5
  have hphi := Real.one_lt_goldenRatio; have hphi2 := phi_lt_two
  have hinv := phi_inv_eq; have hinv_pos := phi_inv_pos; have hsq := phi_inv_sq
  have hmp := phi_mul_phi_inv; have hpm := phi_inv_mul_phi
  have ha_le : -y 0 ≤ Real.goldenRatio := by nlinarith
  have hb_le : -y 1 ≤ Real.goldenRatio := by nlinarith
  have hc_le : -y 2 ≤ Real.goldenRatio := by nlinarith
  have hnot_ge6 : ∀ j : Fin 12, 6 ≤ j.1 → ⟪y, dodecaRays j⟫ ≠ -Real.goldenRatio := by
    intro j hj
    rcases fin12_ge_six_cases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [dodecaRays_six, dodecaRays_seven, dodecaRays_eight, dodecaRays_nine,
        dodecaRays_ten, dodecaRays_eleven, inner_neg_right, icosaVec_zero, icosaVec_one,
        icosaVec_two, icosaVec_three, icosaVec_four, icosaVec_five, inner_toLp_three]
      nlinarith only [hy0, hy1, hy2, ha_le, hb_le, hc_le, hphi, hinv_pos, hpm]
  by_cases ht3 : ⟪y, dodecaRays 3⟫ = -Real.goldenRatio
  · simp only [dodecaRays_three, icosaVec_three, inner_toLp_three] at ht3
    have hy0_eq : y 0 = 0 := by nlinarith only [h0, ht3, hy0, hinv_pos]
    have hy1_eq : y 1 = -Real.goldenRatio := by rw [hy0_eq] at ht3; linarith
    by_cases ht1 : ⟪y, dodecaRays 1⟫ = -Real.goldenRatio
    · simp only [dodecaRays_one, icosaVec_one, inner_toLp_three] at ht1
      have hy2_eq : y 2 = -Real.goldenRatio⁻¹ := by
        rw [hy0_eq, hy1_eq] at ht1; linear_combination ht1 + hmp + hinv
      refine Or.inr (Or.inl ?_)
      apply toLp_three_ext <;> simp [dodecaVerts, hy0_eq, hy1_eq, hy2_eq]
    · exfalso
      have hw0 : (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) = 0 := by
        apply eq_zero_of_orth_tight_of_mem_extremePoints hy
        intro j hj
        by_cases hj6 : 6 ≤ j.1
        · exact (hnot_ge6 j hj6 hj).elim
        · rcases fin12_lt_six_cases hj6 with rfl | rfl | rfl | rfl | rfl | rfl
          · simp [icosaVec_zero, inner_toLp_three]
          · exact (ht1 hj).elim
          · simp only [dodecaRays_two, icosaVec_two, inner_toLp_three] at hj
            nlinarith only [hj, hy0_eq, hc_le, hinv_pos, hpm, hphi]
          · simp [icosaVec_three, inner_toLp_three]
          · simp only [dodecaRays_four, icosaVec_four, inner_toLp_three] at hj
            rw [hy1_eq] at hj
            linarith [hj, hc_le, hmp]
          · simp only [dodecaRays_five, icosaVec_five, inner_toLp_three] at hj
            nlinarith only [hj, hy0_eq, hy2, hinv_pos, hphi]
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hw0
  · by_cases ht4 : ⟪y, dodecaRays 4⟫ = -Real.goldenRatio
    · simp only [dodecaRays_four, icosaVec_four, inner_toLp_three] at ht4
      have hy1_eq : y 1 = 0 := by nlinarith only [h1, ht4, hy1, hinv_pos]
      have hy2_eq : y 2 = -Real.goldenRatio := by rw [hy1_eq] at ht4; linarith
      by_cases ht2 : ⟪y, dodecaRays 2⟫ = -Real.goldenRatio
      · simp only [dodecaRays_two, icosaVec_two, inner_toLp_three] at ht2
        have hy0_eq : y 0 = -Real.goldenRatio⁻¹ := by
          rw [hy1_eq, hy2_eq] at ht2; linear_combination ht2 + hmp + hinv
        refine Or.inr (Or.inr (Or.inr ?_))
        apply toLp_three_ext <;> simp [dodecaVerts, hy0_eq, hy1_eq, hy2_eq]
      · exfalso
        have hw0 : (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by
          apply eq_zero_of_orth_tight_of_mem_extremePoints hy
          intro j hj
          by_cases hj6 : 6 ≤ j.1
          · exact (hnot_ge6 j hj6 hj).elim
          · rcases fin12_lt_six_cases hj6 with rfl | rfl | rfl | rfl | rfl | rfl
            · simp only [dodecaRays_zero, icosaVec_zero, inner_toLp_three] at hj
              nlinarith only [hj, hy1_eq, ha_le, hinv_pos, hpm, hphi]
            · simp [icosaVec_one, inner_toLp_three]
            · exact (ht2 hj).elim
            · exact (ht3 hj).elim
            · simp [icosaVec_four, inner_toLp_three]
            · simp only [dodecaRays_five, icosaVec_five, inner_toLp_three] at hj
              rw [hy2_eq] at hj
              linarith [hj, ha_le, hmp]
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hw0
    · by_cases ht5 : ⟪y, dodecaRays 5⟫ = -Real.goldenRatio
      · simp only [dodecaRays_five, icosaVec_five, inner_toLp_three] at ht5
        have hy2_eq : y 2 = 0 := by nlinarith only [h2, ht5, hy2, hinv_pos]
        have hy0_eq : y 0 = -Real.goldenRatio := by rw [hy2_eq] at ht5; linarith
        by_cases ht0 : ⟪y, dodecaRays 0⟫ = -Real.goldenRatio
        · simp only [dodecaRays_zero, icosaVec_zero, inner_toLp_three] at ht0
          have hy1_eq : y 1 = -Real.goldenRatio⁻¹ := by
            rw [hy2_eq, hy0_eq] at ht0; linear_combination ht0 + hmp + hinv
          refine Or.inr (Or.inr (Or.inl ?_))
          apply toLp_three_ext <;> simp [dodecaVerts, hy0_eq, hy1_eq, hy2_eq]
        · exfalso
          have hw0 : (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by
            apply eq_zero_of_orth_tight_of_mem_extremePoints hy
            intro j hj
            by_cases hj6 : 6 ≤ j.1
            · exact (hnot_ge6 j hj6 hj).elim
            · rcases fin12_lt_six_cases hj6 with rfl | rfl | rfl | rfl | rfl | rfl
              · exact (ht0 hj).elim
              · simp only [dodecaRays_one, icosaVec_one, inner_toLp_three] at hj
                nlinarith only [hj, hy2_eq, hb_le, hinv_pos, hpm, hphi]
              · simp [icosaVec_two, inner_toLp_three]
              · exact (ht3 hj).elim
              · exact (ht4 hj).elim
              · simp [icosaVec_five, inner_toLp_three]
          simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hw0
      · have ht0 : ⟪y, dodecaRays 0⟫ = -Real.goldenRatio := by
          by_contra hne0
          have hw0 : (WithLp.toLp 2 ![Real.goldenRatio⁻¹ ^ 2, 1, -Real.goldenRatio⁻¹] :
              EuclideanSpace ℝ (Fin 3)) = 0 := by
            apply eq_zero_of_orth_tight_of_mem_extremePoints hy
            intro j hj
            by_cases hj6 : 6 ≤ j.1
            · exact (hnot_ge6 j hj6 hj).elim
            · rcases fin12_lt_six_cases hj6 with rfl | rfl | rfl | rfl | rfl | rfl
              · exact (hne0 hj).elim
              · simp [icosaVec_one, inner_toLp_three]
              · simp [icosaVec_two, inner_toLp_three]; ring
              · exact (ht3 hj).elim
              · exact (ht4 hj).elim
              · exact (ht5 hj).elim
          simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hw0
        have ht1 : ⟪y, dodecaRays 1⟫ = -Real.goldenRatio := by
          by_contra hne1
          have hw0 : (WithLp.toLp 2 ![-Real.goldenRatio⁻¹, Real.goldenRatio⁻¹ ^ 2, 1] :
              EuclideanSpace ℝ (Fin 3)) = 0 := by
            apply eq_zero_of_orth_tight_of_mem_extremePoints hy
            intro j hj
            by_cases hj6 : 6 ≤ j.1
            · exact (hnot_ge6 j hj6 hj).elim
            · rcases fin12_lt_six_cases hj6 with rfl | rfl | rfl | rfl | rfl | rfl
              · simp [icosaVec_zero, inner_toLp_three]; ring
              · exact (hne1 hj).elim
              · simp [icosaVec_two, inner_toLp_three]
              · exact (ht3 hj).elim
              · exact (ht4 hj).elim
              · exact (ht5 hj).elim
          simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hw0
        have ht2 : ⟪y, dodecaRays 2⟫ = -Real.goldenRatio := by
          by_contra hne2
          have hw0 : (WithLp.toLp 2 ![1, -Real.goldenRatio⁻¹, Real.goldenRatio⁻¹ ^ 2] :
              EuclideanSpace ℝ (Fin 3)) = 0 := by
            apply eq_zero_of_orth_tight_of_mem_extremePoints hy
            intro j hj
            by_cases hj6 : 6 ≤ j.1
            · exact (hnot_ge6 j hj6 hj).elim
            · rcases fin12_lt_six_cases hj6 with rfl | rfl | rfl | rfl | rfl | rfl
              · simp [icosaVec_zero, inner_toLp_three]
              · simp [icosaVec_one, inner_toLp_three]; ring
              · exact (hne2 hj).elim
              · exact (ht3 hj).elim
              · exact (ht4 hj).elim
              · exact (ht5 hj).elim
          simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hw0
        simp only [dodecaRays_zero, dodecaRays_one, dodecaRays_two, icosaVec_zero, icosaVec_one,
          icosaVec_two, inner_toLp_three] at ht0 ht1 ht2
        have hdet_pos : (0 : ℝ) < Real.goldenRatio⁻¹ ^ 3 + 1 := by positivity
        have hprod0 : (y 0 + 1) * (Real.goldenRatio⁻¹ ^ 3 + 1) = 0 := by
          linear_combination Real.goldenRatio⁻¹ ^ 2 * ht0 - Real.goldenRatio⁻¹ * ht1 + ht2 +
            (Real.goldenRatio⁻¹ ^ 2 - Real.goldenRatio⁻¹ + 1) * hinv
        have hy0_eq : y 0 = -1 := by
          have := (mul_eq_zero.mp hprod0).resolve_right hdet_pos.ne'
          linarith
        have hy1_eq : y 1 = -1 := by rw [hy0_eq] at ht0; linear_combination ht0 + hinv
        have hy2_eq : y 2 = -1 := by rw [hy1_eq] at ht1; linear_combination ht1 + hinv
        refine Or.inl ?_
        apply toLp_three_ext <;> simp [dodecaVerts, hy0_eq, hy1_eq, hy2_eq]

/-- H/V-representation equivalence: the regular dodecahedron `Δ` equals the convex hull of its 20
vertices `dodecaVerts`. -/
theorem dodecahedron_eq_convexHull :
    dodecahedron = convexHull ℝ (Set.range dodecaVerts) := by
  refine Set.Subset.antisymm ?_ ?_
  · have hext : dodecahedron.extremePoints ℝ ⊆ Set.range dodecaVerts := by
      intro x hx
      classical
      let s : Bool × Bool × Bool := (decide (x 0 ≤ 0), decide (x 1 ≤ 0), decide (x 2 ≤ 0))
      have hy_ext : flipSign s x ∈ dodecahedron.extremePoints ℝ := extremePoints_flipSign s hx
      have hy0 : flipSign s x 0 ≤ 0 := by
        change signVal (decide (x 0 ≤ 0)) * x 0 ≤ 0
        by_cases h : x 0 ≤ 0
        · simp [signVal, h]
        · simp [signVal, h]; linarith
      have hy1 : flipSign s x 1 ≤ 0 := by
        change signVal (decide (x 1 ≤ 0)) * x 1 ≤ 0
        by_cases h : x 1 ≤ 0
        · simp [signVal, h]
        · simp [signVal, h]; linarith
      have hy2 : flipSign s x 2 ≤ 0 := by
        change signVal (decide (x 2 ≤ 0)) * x 2 ≤ 0
        by_cases h : x 2 ≤ 0
        · simp [signVal, h]
        · simp [signVal, h]; linarith
      have hrep := extremePoint_nonpos_eq_rep hy_ext hy0 hy1 hy2
      have hmem := flipSign_rep_mem_range s
      rcases hrep with h | h | h | h
      · rw [show x = flipSign s (dodecaVerts 0) by rw [← h, flipSign_invol]]; exact hmem.1
      · rw [show x = flipSign s (dodecaVerts 1) by rw [← h, flipSign_invol]]; exact hmem.2.1
      · rw [show x = flipSign s (dodecaVerts 2) by rw [← h, flipSign_invol]]; exact hmem.2.2.1
      · rw [show x = flipSign s (dodecaVerts 5) by rw [← h, flipSign_invol]]; exact hmem.2.2.2
    have hKM := closure_convexHull_extremePoints isCompact_dodecahedron convex_dodecahedron
    have hclosed_hull : IsClosed (convexHull ℝ (Set.range dodecaVerts)) :=
      ((Set.finite_range dodecaVerts).isCompact_convexHull (𝕜 := ℝ)).isClosed
    rw [← hKM]
    exact closure_minimal (convexHull_mono hext) hclosed_hull
  · refine convexHull_min ?_ convex_dodecahedron
    rintro _ ⟨i, rfl⟩
    exact dodecaVerts_mem_dodecahedron i

/-! #### Strict Interior, Facet Centers, and Simple Vertices -/

/-- The origin `0 ∈ ℝ³` strictly satisfies all 12 facet inequalities of `Δ`. -/
theorem dodecahedron_strict_interior :
    ∃ x₀ : EuclideanSpace ℝ (Fin 3), ∀ j : Fin 12, -Real.goldenRatio < ⟪x₀, dodecaRays j⟫ := by
  refine ⟨0, fun j ↦ ?_⟩
  rw [inner_zero_left]
  linarith [Real.goldenRatio_pos]

private lemma inner_dodecaRays_self (j : Fin 12) :
    ⟪dodecaRays j, dodecaRays j⟫ = 3 - Real.goldenRatio := by
  have hsq := phi_inv_sq
  rcases fin12_cases j with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [dodecaRays_zero, dodecaRays_one, dodecaRays_two, dodecaRays_three, dodecaRays_four,
      dodecaRays_five, dodecaRays_six, dodecaRays_seven, dodecaRays_eight, dodecaRays_nine,
      dodecaRays_ten, dodecaRays_eleven, inner_neg_left, inner_neg_right, neg_neg,
      icosaVec_zero, icosaVec_one, icosaVec_two, icosaVec_three, icosaVec_four, icosaVec_five,
      inner_toLp_three, vec3_zero, vec3_one, vec3_two]
    nlinarith

private noncomputable def rayKey (v : EuclideanSpace ℝ (Fin 3)) :
    Bool × Bool × Bool × Bool × Bool × Bool := by
  classical
  exact (decide (v 0 = 0), decide (v 1 = 0), decide (v 2 = 0),
    decide (0 < v 0), decide (0 < v 1), decide (0 < v 2))

private def rayKeyTable : Fin 12 → Bool × Bool × Bool × Bool × Bool × Bool :=
  ![(false, false, true, true, true, false),
    (true, false, false, false, true, true),
    (false, true, false, true, false, true),
    (false, false, true, false, true, false),
    (true, false, false, false, false, true),
    (false, true, false, true, false, false),
    (false, false, true, false, false, false),
    (true, false, false, false, false, false),
    (false, true, false, false, false, false),
    (false, false, true, true, false, false),
    (true, false, false, false, true, false),
    (false, true, false, false, false, true)]

private lemma rayKeyTable_injective : Function.Injective rayKeyTable := by
  intro j k h; revert j k h; decide

private lemma dodecaRays_injective : Function.Injective dodecaRays := by
  have hinv_pos := phi_inv_pos
  have hinv_not_lt : ¬(Real.goldenRatio⁻¹ < 0) := not_lt.mpr hinv_pos.le
  have hkey : ∀ j : Fin 12, rayKey (dodecaRays j) = rayKeyTable j := by
    intro j
    rcases fin12_cases j with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [rayKey, rayKeyTable, icosaVec_zero, icosaVec_one, icosaVec_two, icosaVec_three,
        icosaVec_four, icosaVec_five, vec3_two, hinv_pos, hinv_pos.ne', hinv_not_lt,
        Left.neg_pos_iff, -inv_div]
  intro j k hjk
  apply rayKeyTable_injective
  rw [← hkey j, ← hkey k, hjk]

/-- Each facet `j` of `Δ` admits a facet center `p_j = -(φ / (3 - φ)) • X_j ∈ Δ` achieving
equality on `j` and strict inequality on all `k ≠ j`. -/
theorem dodecahedron_tight_facet_centers :
    ∀ j : Fin 12, ∃ p ∈ dodecahedron,
      ⟪p, dodecaRays j⟫ = -Real.goldenRatio ∧
      ∀ k ≠ j, -Real.goldenRatio < ⟪p, dodecaRays k⟫ := by
  intro j
  let r : ℝ := 3 - Real.goldenRatio
  have hr_pos : 0 < r := three_sub_phi_pos
  let p : EuclideanSpace ℝ (Fin 3) := -(Real.goldenRatio / r) • dodecaRays j
  have hpj : ⟪p, dodecaRays j⟫ = -Real.goldenRatio := by
    dsimp [p]
    rw [real_inner_smul_left, inner_dodecaRays_self]
    change -(Real.goldenRatio / r) * r = -Real.goldenRatio
    field_simp [hr_pos.ne']
  have hpk : ∀ k ≠ j, -Real.goldenRatio < ⟪p, dodecaRays k⟫ := by
    intro k hkj
    have hne : dodecaRays j - dodecaRays k ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hkj (dodecaRays_injective h.symm)
    have hpos_diff : 0 < ⟪dodecaRays j - dodecaRays k, dodecaRays j - dodecaRays k⟫ :=
      real_inner_self_pos.mpr hne
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_dodecaRays_self,
      inner_dodecaRays_self, real_inner_comm (dodecaRays j) (dodecaRays k)] at hpos_diff
    have hlt : ⟪dodecaRays j, dodecaRays k⟫ < r := by dsimp [r]; linarith
    have hscale_pos : 0 < Real.goldenRatio / r := div_pos Real.goldenRatio_pos hr_pos
    dsimp [p]
    rw [real_inner_smul_left]
    have hmul : (Real.goldenRatio / r) * ⟪dodecaRays j, dodecaRays k⟫ <
        (Real.goldenRatio / r) * r := mul_lt_mul_of_pos_left hlt hscale_pos
    have hcancel : (Real.goldenRatio / r) * r = Real.goldenRatio := div_mul_cancel₀ _ hr_pos.ne'
    linarith
  refine ⟨p, ?_, hpj, hpk⟩
  rw [mem_dodecahedron_iff]
  intro k
  by_cases hkj : k = j
  · subst hkj; exact hpj.ge
  · exact (hpk k hkj).le

/-- At every vertex `dodecaVerts i` (`i : Fin 20`), the set of tight facet inequalities is
precisely the Table 1 triple `dodecaTableIndexSet i`. -/
theorem dodecahedron_filter_tight_vertex (i : Fin 20) :
    Finset.univ.filter (fun j : Fin 12 ↦ ⟪dodecaVerts i, dodecaRays j⟫ = -Real.goldenRatio) =
      dodecaTableIndexSet i := by
  have hrep := (dodecaVerts_rep_mem_and_tight (vertRep i) (vertRep_mem i)).2
  rw [dodecaTableIndexSet_eq_image i]
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  rw [dodecaVerts_eq_flipSign i,
    ← inner_flipSign (vertSign i) (flipSign (vertSign i) (dodecaVerts (vertRep i))) (dodecaRays j),
    flipSign_invol, flipSign_dodecaRays]
  constructor
  · intro hj
    refine ⟨permRay (vertSign i) j, ?_, permRay_invol (vertSign i) j⟩
    rw [← hrep]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  · rintro ⟨k, hk, rfl⟩
    rw [permRay_invol]
    rw [← hrep] at hk
    exact (Finset.mem_filter.mp hk).2

private lemma linearIndependent_finset_three {j0 j1 j2 : Fin 12}
    (h01 : j0 ≠ j1) (h02 : j0 ≠ j2) (h12 : j1 ≠ j2)
    (hli : LinearIndependent ℝ ![dodecaRays j0, dodecaRays j1, dodecaRays j2]) :
    LinearIndependent ℝ (fun j : ({j0, j1, j2} : Finset (Fin 12)) ↦ dodecaRays j.1) := by
  let e : ({j0, j1, j2} : Finset (Fin 12)) ≃ Fin 3 :=
    { toFun := fun j ↦ if j.1 = j0 then 0 else if j.1 = j1 then 1 else 2
      invFun := ![⟨j0, by simp⟩, ⟨j1, by simp⟩, ⟨j2, by simp⟩]
      left_inv := by
        rintro ⟨j, hj⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · simp
        · simp [h01.symm]
        · simp [h02.symm, h12.symm, vec3_two]
      right_inv := by
        intro k
        fin_cases k
        · simp
        · simp [h01.symm]
        · simp [h02.symm, h12.symm, vec3_two] }
  have hcomp : (fun j : ({j0, j1, j2} : Finset (Fin 12)) ↦ dodecaRays j.1) =
      ![dodecaRays j0, dodecaRays j1, dodecaRays j2] ∘ e := by
    funext ⟨j, hj⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · simp [e]
    · simp [e, h01.symm]
    · simp [e, h02.symm, h12.symm, vec3_two]
  rw [hcomp]
  exact hli.comp e e.injective

private lemma linearIndependent_rep_table (i : Fin 20) (hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 5) :
    LinearIndependent ℝ (fun j : dodecaTableIndexSet i ↦ dodecaRays j.1) := by
  have hinv_pos := phi_inv_pos
  rcases hi with rfl | rfl | rfl | rfl
  · rw [dodecaTableIndexSet_zero]
    refine linearIndependent_finset_three (by decide) (by decide) (by decide) ?_
    simpa using icosaVec_zero_one_two_linearIndependent
  · rw [dodecaTableIndexSet_one]
    refine linearIndependent_finset_three (by decide) (by decide) (by decide) ?_
    apply linearIndependent_three_of_det_ne_zero
    simp only [dodecaRays_zero, dodecaRays_one, dodecaRays_three,
      icosaVec_zero, icosaVec_one, icosaVec_three, vec3_zero, vec3_one, vec3_two]
    linarith
  · rw [dodecaTableIndexSet_two]
    refine linearIndependent_finset_three (by decide) (by decide) (by decide) ?_
    apply linearIndependent_three_of_det_ne_zero
    simp only [dodecaRays_zero, dodecaRays_two, dodecaRays_five,
      icosaVec_zero, icosaVec_two, icosaVec_five, vec3_zero, vec3_one, vec3_two]
    linarith
  · have h5 : dodecaTableIndexSet 5 = {1, 2, 4} := by decide
    rw [h5]
    refine linearIndependent_finset_three (by decide) (by decide) (by decide) ?_
    apply linearIndependent_three_of_det_ne_zero
    simp only [dodecaRays_one, dodecaRays_two, dodecaRays_four,
      icosaVec_one, icosaVec_two, icosaVec_four, vec3_zero, vec3_one, vec3_two]
    linarith

private lemma dodecaTableIndexSet_card (i : Fin 20) : (dodecaTableIndexSet i).card = 3 := by
  revert i; decide

/-- Every vertex of `Δ` has exactly 3 tight facet inequalities, and their inward normals are
linearly independent over `ℝ`. -/
theorem dodecahedron_vertex_linearIndependent :
    ∀ i : Fin 20,
      let I := Finset.univ.filter (fun j : Fin 12 ↦
        ⟪dodecaVerts i, dodecaRays j⟫ = -Real.goldenRatio)
      I.card = 3 ∧ LinearIndependent ℝ (fun j : I ↦ dodecaRays j.1) := by
  intro i
  dsimp only
  rw [dodecahedron_filter_tight_vertex i]
  refine ⟨dodecaTableIndexSet_card i, ?_⟩
  have hli_rep := linearIndependent_rep_table (vertRep i) (vertRep_mem i)
  have hli_flip :
      LinearIndependent ℝ (fun k : dodecaTableIndexSet (vertRep i) ↦
        flipSign (vertSign i) (dodecaRays k.1)) :=
    hli_rep.map' (flipSign (vertSign i)).toLinearMap (flipSign (vertSign i)).ker
  let e : dodecaTableIndexSet i ≃ dodecaTableIndexSet (vertRep i) :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨permRay (vertSign i) a, by
        rw [dodecaTableIndexSet_eq_image i, Finset.mem_image] at ha
        obtain ⟨k, hk, rfl⟩ := ha
        rwa [permRay_invol]⟩
      invFun := fun ⟨k, hk⟩ ↦ ⟨permRay (vertSign i) k, by
        rw [dodecaTableIndexSet_eq_image i]
        exact Finset.mem_image_of_mem _ hk⟩
      left_inv := fun j ↦ Subtype.ext (permRay_invol (vertSign i) j.1)
      right_inv := fun k ↦ Subtype.ext (permRay_invol (vertSign i) k.1) }
  have hcomp : (fun j : dodecaTableIndexSet i ↦ dodecaRays j.1) =
      (fun k : dodecaTableIndexSet (vertRep i) ↦ flipSign (vertSign i) (dodecaRays k.1)) ∘ e := by
    funext ⟨a, ha⟩
    dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk]
    rw [flipSign_dodecaRays, permRay_invol]
  rw [hcomp]
  exact hli_flip.comp e e.injective

/-- The regular dodecahedron `Δ` is a simple 3-dimensional convex polytope. -/
theorem dodecahedron_isSimplePolytope : Convex.IsSimplePolytope dodecahedron :=
  isSimplePolytope_of_hrep dodecahedron_eq_convexHull dodecahedron_def
    dodecahedron_strict_interior dodecahedron_tight_facet_centers
    dodecahedron_vertex_linearIndependent

/-! ### 3. Fundamental Triple, Table 1 Maximal Cones, and Nonrationality -/

/-- The fundamental triple `(Σ_Δ, P, {X_1, ..., X_12})` of the regular dodecahedron. -/
noncomputable def dodecaTriple : FundamentalTriple 3 12 :=
  fundamentalTripleOfHRep
    dodecahedron_eq_convexHull
    dodecahedron_def
    dodecahedron_strict_interior
    dodecahedron_tight_facet_centers
    dodecahedron_vertex_linearIndependent
    icosahedralQuasilattice
    isQuasilattice_icosahedralQuasilattice
    dodecaRays_mem_icosahedralQuasilattice

/-- Definitional unfolding of `dodecaTriple`. -/
theorem dodecaTriple_def :
    dodecaTriple =
      fundamentalTripleOfHRep
        dodecahedron_eq_convexHull
        dodecahedron_def
        dodecahedron_strict_interior
        dodecahedron_tight_facet_centers
        dodecahedron_vertex_linearIndependent
        icosahedralQuasilattice
        isQuasilattice_icosahedralQuasilattice
        dodecaRays_mem_icosahedralQuasilattice := by rfl

/-- The fan of `dodecaTriple` is the inward normal fan `Σ_Δ`. -/
@[simp]
theorem dodecaTriple_fan :
    dodecaTriple.fan =
      inwardNormalFan
        (isPolytope_of_eq_convexHull_range dodecahedron_eq_convexHull)
        (interior_nonempty_of_strict_ineq dodecahedron_def dodecahedron_strict_interior) := by
  rw [dodecaTriple_def]
  exact fundamentalTripleOfHRep_fan _ _ _ _ _ _ _ _

/-- The quasilattice of `dodecaTriple` is the simple icosahedral quasilattice `P`. -/
@[simp]
theorem dodecaTriple_quasilattice :
    dodecaTriple.quasilattice = icosahedralQuasilattice := by
  rw [dodecaTriple_def]
  exact fundamentalTripleOfHRep_quasilattice _ _ _ _ _ _ _ _

/-- The ray generators of `dodecaTriple` are `dodecaRays`. -/
@[simp]
theorem dodecaTriple_rays : dodecaTriple.rays = dodecaRays := by
  rw [dodecaTriple_def]
  exact fundamentalTripleOfHRep_rays _ _ _ _ _ _ _ _

/-- The regular dodecahedron `Δ` is quasirational with respect to the simple icosahedral
quasilattice `P`. -/
theorem dodecahedron_isQuasirationalPolytope :
    IsQuasirationalPolytope
      (isPolytope_of_eq_convexHull_range dodecahedron_eq_convexHull)
      (interior_nonempty_of_strict_ineq dodecahedron_def dodecahedron_strict_interior)
      icosahedralQuasilattice :=
  fundamentalTripleOfHRep_isQuasirationalPolytope
    dodecahedron_eq_convexHull
    dodecahedron_def
    dodecahedron_strict_interior
    dodecahedron_tight_facet_centers
    dodecahedron_vertex_linearIndependent
    icosahedralQuasilattice
    isQuasilattice_icosahedralQuasilattice
    dodecaRays_mem_icosahedralQuasilattice

/-- The `i`-th maximal cone `σ_{i+1}` (`i : Fin 20`) of `Σ_Δ`, given by the inward normal cone
at the `i`-th vertex `dodecaVerts i` in Table 1. -/
noncomputable def dodecaCone (i : Fin 20) : PointedCone ℝ (EuclideanSpace ℝ (Fin 3)) :=
  inwardNormalPointedCone dodecahedron {dodecaVerts i} (dodecaVert_subset_dodecahedron i)

/-- Definitional unfolding of `dodecaCone`. -/
theorem dodecaCone_def (i : Fin 20) :
    dodecaCone i =
      inwardNormalPointedCone dodecahedron {dodecaVerts i} (dodecaVert_subset_dodecahedron i) := by
  rfl

/-- Characterization of the maximal cones of `Σ_Δ`: they are precisely the 20 vertex cones
`dodecaCone i` (`i : Fin 20`). -/
theorem mem_maximalCones_dodecaTriple_iff {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin 3))} :
    σ ∈ maximalCones dodecaTriple.fan ↔ ∃ i : Fin 20, σ = dodecaCone i :=
  fundamentalTripleOfHRep_mem_maximalCones_iff
    dodecahedron_eq_convexHull
    dodecahedron_def
    dodecahedron_strict_interior
    dodecahedron_tight_facet_centers
    dodecahedron_vertex_linearIndependent
    icosahedralQuasilattice
    isQuasilattice_icosahedralQuasilattice
    dodecaRays_mem_icosahedralQuasilattice

/-- Every `dodecaCone i` (`i : Fin 20`) is a maximal cone of `dodecaTriple.fan`. -/
theorem dodecaCone_mem_maximalCones (i : Fin 20) :
    dodecaCone i ∈ maximalCones dodecaTriple.fan :=
  mem_maximalCones_dodecaTriple_iff.mpr ⟨i, rfl⟩

/-- Verification of all 20 rows of Table 1: the active-ray index set `I_{σ_{i+1}}` of
`dodecaCone i` is precisely `dodecaTableIndexSet i`. -/
@[simp]
theorem dodecaTriple_indexSet_dodecaCone (i : Fin 20) :
    dodecaTriple.indexSet (dodecaCone i) = dodecaTableIndexSet i := by
  rw [dodecaCone_def, dodecaTriple_def]
  rw [fundamentalTripleOfHRep_indexSet_vertex, dodecahedron_filter_tight_vertex i]

private lemma dodecaTableIndexSet_injective : Function.Injective dodecaTableIndexSet := by
  intro i j hij; revert i j hij; decide

/-- The 20 maximal cones `dodecaCone 0, ..., dodecaCone 19` are pairwise distinct. -/
theorem dodecaCone_injective : Function.Injective dodecaCone := by
  intro i j hij
  apply dodecaTableIndexSet_injective
  rw [← dodecaTriple_indexSet_dodecaCone i, ← dodecaTriple_indexSet_dodecaCone j, hij]

/-- The inward normal fan `Σ_Δ` of the regular dodecahedron is not rational. -/
theorem not_isRationalFan_dodecaTriple : ¬ IsRationalFan dodecaTriple.fan := by
  have hb : LinearIndependent ℝ (fun i : Fin 3 ↦ dodecaTriple.rays (![0, 1, 2] i)) := by
    have hfun : (fun i : Fin 3 ↦ dodecaTriple.rays (![0, 1, 2] i)) =
        ![icosaVec 0, icosaVec 1, icosaVec 2] := by
      funext i
      fin_cases i <;> simp
    rw [hfun]
    exact icosaVec_zero_one_two_linearIndependent
  have h1 : dodecaTriple.rays 3 =
      ∑ i : Fin 3, (![Real.goldenRatio⁻¹, Real.goldenRatio⁻¹, -1] : Fin 3 → ℝ) i •
        dodecaTriple.rays (![0, 1, 2] i) := by
    simp only [Fin.sum_univ_three, dodecaTriple_rays, vec3_zero, vec3_one, vec3_two,
      dodecaRays_three, dodecaRays_zero, dodecaRays_one, dodecaRays_two, neg_smul, one_smul]
    rw [icosaVec_three_eq, sub_eq_add_neg]
  have h2 : dodecaTriple.rays 4 =
      ∑ i : Fin 3, (![-1, Real.goldenRatio⁻¹, Real.goldenRatio⁻¹] : Fin 3 → ℝ) i •
        dodecaTriple.rays (![0, 1, 2] i) := by
    simp only [Fin.sum_univ_three, dodecaTriple_rays, vec3_zero, vec3_one, vec3_two,
      dodecaRays_four, dodecaRays_zero, dodecaRays_one, dodecaRays_two, neg_smul, one_smul]
    rw [icosaVec_four_eq]
  have hirr : Irrational
      ((![Real.goldenRatio⁻¹, Real.goldenRatio⁻¹, -1] 0 /
          ![Real.goldenRatio⁻¹, Real.goldenRatio⁻¹, -1] 1) *
        (![-1, Real.goldenRatio⁻¹, Real.goldenRatio⁻¹] 1 /
          ![-1, Real.goldenRatio⁻¹, Real.goldenRatio⁻¹] 0)) := by
    simp only [vec3_zero, vec3_one, div_self phi_inv_pos.ne', one_mul, div_neg, div_one]
    rintro ⟨q, hq⟩
    apply Real.goldenRatio_irrational
    refine ⟨1 - q, ?_⟩
    push_cast
    linarith [phi_inv_eq]
  exact not_isRationalFan_of_irrational_crossRatio
    dodecaTriple.isSimplicial
    dodecaTriple.hasRayGenerators
    (![0, 1, 2] : Fin 3 → Fin 12)
    hb
    finrank_euclideanSpace_fin.symm
    3 4 0 1
    ![Real.goldenRatio⁻¹, Real.goldenRatio⁻¹, -1]
    ![-1, Real.goldenRatio⁻¹, Real.goldenRatio⁻¹]
    h1 h2
    phi_inv_pos.ne'
    (by norm_num)
    hirr

/-- The regular dodecahedron `Δ` is not a rational polytope. -/
theorem not_isRationalPolytope_dodecahedron :
    ¬ IsRationalPolytope
      (isPolytope_of_eq_convexHull_range dodecahedron_eq_convexHull)
      (interior_nonempty_of_strict_ineq dodecahedron_def dodecahedron_strict_interior) := by
  rw [isRationalPolytope_iff, ← dodecaTriple_fan]
  exact not_isRationalFan_dodecaTriple

end Papers.arxiv_2212_11104
