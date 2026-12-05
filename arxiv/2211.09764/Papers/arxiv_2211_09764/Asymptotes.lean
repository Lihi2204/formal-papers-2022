module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rauan Kaldybayev, "A generalization of
   Newton's quadrilateral theorem and an elementary proof of Minthorn's quadrilateral theorem",
   arXiv:2211.09764 (v1), https://arxiv.org/abs/2211.09764v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09764.ConicCenters
public import Papers.arxiv_2211_09764.QuadGeometry

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Asymptotes, Directed Lines, and Parabola Symmetry Axes

Formalizes the asymptote, directed-line, and parabola symmetry-axis theory of Section 2 of
`arXiv:2211.09764v1` under standard Lean axioms:

* Affine invariance of asymptotes (`isAsymptote_image_affineEquiv_iff`) and characterization of
  the asymptotes of the unit hyperbola (`isAsymptote_unitHyperbola_iff`), together with the
  incidence of a hyperbola's center on every asymptote (`mem_of_isAsymptote_of_isCenter`).
* Lemma 2.9 (`isDirectedAlong_of_centered`): characterization of lines directed along a centered
  ellipse or hyperbola via $v^\top A v = 0$.
* Characterization of parabola axes of symmetry (`isAxisOfSymmetry_parabola_parallel_iff`) and
  affine invariance of `IsDirectedAlong` (`isDirectedAlong_image_affineEquiv_iff`).

## Main declarations

* `Papers.arxiv_2211_09764.isAsymptote_image_affineEquiv_iff`
* `Papers.arxiv_2211_09764.isAsymptote_unitHyperbola_iff`
* `Papers.arxiv_2211_09764.mem_of_isAsymptote_of_isCenter`
* `Papers.arxiv_2211_09764.isDirectedAlong_of_centered`
* `Papers.arxiv_2211_09764.isAxisOfSymmetry_parabola_parallel_iff`
* `Papers.arxiv_2211_09764.isDirectedAlong_image_affineEquiv_iff`

## Source correspondence

`main.tex` (`arXiv:2211.09764v1`):
* `\label{lemma:hyperbola asymptotes}`: `isDirectedAlong_of_centered`.
* Section 2 asymptote and axis-of-symmetry invariance used in Lemma 2.10 and Proposition 2.12.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the paper-level errata note.
-/

public section

open scoped RealInnerProductSpace InnerProductSpace EuclideanGeometry Affine Matrix

namespace Papers.arxiv_2211_09764

/-! ### Private Coordinate, Norm, and Matrix Helpers -/

private lemma fin2_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma dist_sq_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_fin2]
  simp

private lemma toEuclideanLin_apply_zero (A : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (A.toEuclideanLin x) 0 = A 0 0 * x 0 + A 0 1 * x 1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma toEuclideanLin_apply_one (A : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (A.toEuclideanLin x) 1 = A 1 0 * x 0 + A 1 1 * x 1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  fin2_ext
    (by simp [toEuclideanLin_apply_zero, toEuclideanLin_apply_one])
    (by simp [toEuclideanLin_apply_zero, toEuclideanLin_apply_one])

private lemma inner_toEuclideanLin_transpose (A : Matrix (Fin 2) (Fin 2) ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  rw [inner_fin2, inner_fin2, toEuclideanLin_apply_zero, toEuclideanLin_apply_one,
    toEuclideanLin_apply_zero, toEuclideanLin_apply_one]
  simp only [Matrix.transpose_apply]
  ring

private lemma symm_entry {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) : A 1 0 = A 0 1 := by
  have := congr_fun (congr_fun hA 0) 1
  simpa [Matrix.transpose_apply] using this

private lemma quadForm_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, A.toEuclideanLin x⟫_ℝ =
      A 0 0 * x 0 ^ 2 + (A 0 1 + A 1 0) * x 0 * x 1 + A 1 1 * x 1 ^ 2 := by
  rw [inner_fin2, toEuclideanLin_apply_zero, toEuclideanLin_apply_one]
  ring

private lemma sum_sq_pos_of_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    0 < v 0 ^ 2 + v 1 ^ 2 := by
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (fin2_ext (by simp [h.1]) (by simp [h.2]))
  rcases hne with h0 | h1 <;> positivity

private lemma matrix_norm_bound (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ C > 0, ∀ z : EuclideanSpace ℝ (Fin 2), ‖M.toEuclideanLin z‖ ≤ C * ‖z‖ := by
  let S : ℝ := M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 + 1
  have hS : 0 < S := by positivity
  let C : ℝ := Real.sqrt S
  refine ⟨C, Real.sqrt_pos.mpr hS, fun z ↦ ?_⟩
  have hCsq : C ^ 2 = S := Real.sq_sqrt hS.le
  have hsq : ‖M.toEuclideanLin z‖ ^ 2 ≤ (C * ‖z‖) ^ 2 := by
    rw [mul_pow, hCsq, norm_sq_fin2, norm_sq_fin2, toEuclideanLin_apply_zero,
      toEuclideanLin_apply_one]
    nlinarith [sq_nonneg (M 0 0 * z 1 - M 0 1 * z 0), sq_nonneg (M 1 0 * z 1 - M 1 1 * z 0),
      sq_nonneg (z 0), sq_nonneg (z 1)]
  nlinarith [norm_nonneg (M.toEuclideanLin z), mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg z)]

private lemma affineEquiv_symm_shift
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, IsUnit M.det ∧
      ∀ x, φ.symm x = M.toEuclideanLin (x - φ 0) := by
  obtain ⟨M, b, hMdet, hφsymm⟩ := affineEquiv_eq_matrix_add φ.symm
  have hb : M.toEuclideanLin (φ 0) + b = 0 := by simpa using (hφsymm (φ 0)).symm
  refine ⟨M, hMdet, fun x ↦ ?_⟩
  rw [hφsymm x, map_sub]
  exact fin2_ext
    (by have := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) hb; simp at this ⊢; linarith)
    (by have := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) hb; simp at this ⊢; linarith)

private lemma image_affineEquiv_symm_image
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    φ '' (φ.symm '' S) = S := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa using hz
  · intro hx
    exact ⟨φ.symm x, ⟨x, hx, rfl⟩, by simp⟩

private lemma symm_image_affineEquiv_image
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    φ.symm '' (φ '' S) = S := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa using hz
  · intro hx
    exact ⟨φ x, ⟨x, hx, rfl⟩, by simp⟩

private lemma cross_ne_zero_of_not_areMultiples {u v : EuclideanSpace ℝ (Fin 2)}
    (huv : ¬ AreMultiples u v) : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  intro hdet
  apply huv
  rw [areMultiples_iff]
  by_cases hu0 : u 0 = 0
  · by_cases hu1 : u 1 = 0
    · exact Or.inl ⟨0, fin2_ext (by simp [hu0]) (by simp [hu1])⟩
    · have hv0 : v 0 = 0 := by
        rw [hu0, zero_mul, zero_sub, neg_eq_zero] at hdet
        exact (mul_eq_zero.mp hdet).resolve_left hu1
      refine Or.inr ⟨v 1 / u 1, fin2_ext (by simp [hu0, hv0]) ?_⟩
      simp [div_mul_cancel₀ _ hu1]
  · refine Or.inr ⟨v 0 / u 0, fin2_ext (by simp [div_mul_cancel₀ _ hu0]) ?_⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp [hu0]
    linarith

private lemma lineSubspace_carrier (u v : EuclideanSpace ℝ (Fin 2)) :
    ((AffineSubspace.mk' u (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2)))) :
      AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | ∃ t : ℝ, x = u + t • v} := by
  ext x
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, eq_add_of_sub_eq' ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨t, by simp [ht]⟩⟩

private lemma image_parametric_affineEquiv
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u v : EuclideanSpace ℝ (Fin 2)) :
    φ '' {x | ∃ t : ℝ, x = u + t • v} = {y | ∃ t : ℝ, y = φ u + t • φ.linear v} := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  have hmap : ∀ t : ℝ, φ (u + t • v) = φ u + t • φ.linear v := fun t ↦ by
    have := φ.map_vadd u (t • v)
    simpa [vadd_eq_add, add_comm, map_smul] using this
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, hmap t⟩
  · rintro ⟨t, rfl⟩
    exact ⟨u + t • v, ⟨t, rfl⟩, hmap t⟩

/-! ### Asymptotes: Affine Invariance and Unit Hyperbola -/

private lemma isAsymptote_image_affineEquiv
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    {H L : Set (EuclideanSpace ℝ (Fin 2))} (h : IsAsymptote H L) :
    IsAsymptote (φ '' H) (φ '' L) := by
  rw [isAsymptote_iff] at h ⊢
  refine ⟨(isLine_image_affineEquiv_iff φ L).mpr h.1, fun R hR ε hε ↦ ?_⟩
  obtain ⟨A, b, _, hφ⟩ := affineEquiv_eq_matrix_add φ
  obtain ⟨B, b', _, hφs⟩ := affineEquiv_eq_matrix_add φ.symm
  obtain ⟨C₁, hC₁, hbd₁⟩ := matrix_norm_bound A
  obtain ⟨C₂, hC₂, hbd₂⟩ := matrix_norm_bound B
  let R' : ℝ := C₂ * R + ‖b'‖ + 1
  have hR' : 0 < R' := by positivity
  obtain ⟨x, hxH, hxR, y, hyL, hxy⟩ := h.2 R' hR' (ε / C₁) (div_pos hε hC₁)
  refine ⟨φ x, ⟨x, hxH, rfl⟩, ?_, φ y, ⟨y, hyL, rfl⟩, ?_⟩
  · have hx_le : ‖x‖ ≤ C₂ * ‖φ x‖ + ‖b'‖ := by
      have hxid : x = B.toEuclideanLin (φ x) + b' := by
        calc x = φ.symm (φ x) := (φ.symm_apply_apply x).symm
          _ = B.toEuclideanLin (φ x) + b' := hφs (φ x)
      calc ‖x‖ = ‖B.toEuclideanLin (φ x) + b'‖ := by rw [← hxid]
        _ ≤ ‖B.toEuclideanLin (φ x)‖ + ‖b'‖ := norm_add_le _ _
        _ ≤ C₂ * ‖φ x‖ + ‖b'‖ := by linarith [hbd₂ (φ x)]
    have hlt : C₂ * R < C₂ * ‖φ x‖ := by linarith
    exact lt_of_mul_lt_mul_left hlt hC₂.le
  · have hdiff : φ x - φ y = A.toEuclideanLin (x - y) := by
      rw [hφ x, hφ y, map_sub]
      exact fin2_ext (by simp) (by simp)
    calc dist (φ x) (φ y) = ‖φ x - φ y‖ := dist_eq_norm _ _
      _ = ‖A.toEuclideanLin (x - y)‖ := by rw [hdiff]
      _ ≤ C₁ * ‖x - y‖ := hbd₁ (x - y)
      _ = C₁ * dist x y := by rw [← dist_eq_norm]
      _ < C₁ * (ε / C₁) := mul_lt_mul_of_pos_left hxy hC₁
      _ = ε := mul_div_cancel₀ ε hC₁.ne'

/-- Invertible affine transformations preserve hyperbola asymptotes. -/
theorem isAsymptote_image_affineEquiv_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (H L : Set (EuclideanSpace ℝ (Fin 2))) :
    IsAsymptote (φ '' H) (φ '' L) ↔ IsAsymptote H L :=
  ⟨fun h ↦ by
    have := isAsymptote_image_affineEquiv φ.symm h
    rwa [symm_image_affineEquiv_image, symm_image_affineEquiv_image] at this,
    isAsymptote_image_affineEquiv φ⟩

private lemma isAsymptote_unitHyperbola_pm {s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsAsymptote unitHyperbola {x | x 0 = s * x 1} := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hline : IsLine {x : EuclideanSpace ℝ (Fin 2) | x 0 = s * x 1} := by
    rw [isLine_iff_normal]
    refine ⟨!₂[1, -s], 0, fun h0 ↦ ?_, ?_⟩
    · have := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) h0
      simp at this
    · ext x
      simp only [Set.mem_ofPred_eq, inner_fin2, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> intro h <;> linarith
  rw [isAsymptote_iff]
  refine ⟨hline, fun R hR ε hε ↦ ?_⟩
  let t : ℝ := max R (1 / ε) + 1
  have htR : R < t := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have htε : 1 / ε < t := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have htpos : 0 < t := lt_trans hR htR
  let r : ℝ := Real.sqrt (t ^ 2 + 1)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrsq : r ^ 2 = t ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hrt : t < r := by nlinarith [hrpos, hrsq]
  let x : EuclideanSpace ℝ (Fin 2) := !₂[r, s * t]
  let y : EuclideanSpace ℝ (Fin 2) := !₂[t, s * t]
  refine ⟨x, ?_, ?_, y, ?_, ?_⟩
  · rw [mem_unitHyperbola_iff]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, hs2, one_mul, hrsq]
    ring
  · have hnsq : R ^ 2 < ‖x‖ ^ 2 := by
      rw [norm_sq_fin2]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, hs2, one_mul, hrsq]
      nlinarith
    nlinarith [norm_nonneg x]
  · simp only [Set.mem_ofPred_eq, y, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc t = s ^ 2 * t := by rw [hs2, one_mul]
      _ = s * (s * t) := by ring
  · have hdist : dist x y = r - t := by
      have hd2 : dist x y ^ 2 = (r - t) ^ 2 := by
        rw [dist_sq_fin2]
        simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      nlinarith [dist_nonneg (x := x) (y := y), sub_pos.mpr hrt]
    rw [hdist]
    have hinv : r - t = 1 / (r + t) := by
      have hrt0 : r + t ≠ 0 := (add_pos hrpos htpos).ne'
      rw [eq_div_iff hrt0]
      linarith [hrsq]
    rw [hinv]
    have ht_inv : 1 / t < ε := (div_lt_comm₀ htpos hε).mpr htε
    have hlt : 1 / (r + t) < 1 / t :=
      one_div_lt_one_div_of_lt htpos (by linarith)
    exact lt_trans hlt ht_inv

/-- The asymptotes of the unit hyperbola $\{x : x_0^2 - x_1^2 = 1\}$ are precisely the two lines
$x_0 = x_1$ and $x_0 = -x_1$. -/
theorem isAsymptote_unitHyperbola_iff (L : Set (EuclideanSpace ℝ (Fin 2))) :
    IsAsymptote unitHyperbola L ↔ L = {x | x 0 = x 1} ∨ L = {x | x 0 = -x 1} := by
  constructor
  · intro h
    rw [isAsymptote_iff] at h
    rcases h with ⟨hL, hasy⟩
    obtain ⟨n, b, hn0, rfl⟩ := (isLine_iff_normal L).mp hL
    have hn_norm_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn0
    have hnsq_eq : n 0 ^ 2 = n 1 ^ 2 := by
      by_contra hne
      let c : ℝ := |n 0 ^ 2 - n 1 ^ 2|
      have hc : 0 < c := abs_pos.mpr (sub_ne_zero.mpr hne)
      let R : ℝ := 2 * (((|b| + 1) * (|n 0| + |n 1|) + n 1 ^ 2 + 1) / c + 1)
      have hR : 0 < R := by positivity
      let ε : ℝ := 1 / (‖n‖ + 1)
      have hε : 0 < ε := by positivity
      obtain ⟨x, hxH, hxR, y, hyL, hxy⟩ := hasy R hR ε hε
      rw [mem_unitHyperbola_iff] at hxH
      simp only [Set.mem_ofPred_eq] at hyL
      have hx0_ge1 : 1 ≤ |x 0| := by
        have h1 : 1 ≤ x 0 ^ 2 := by nlinarith [sq_nonneg (x 1)]
        nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
      have hx1_le : |x 1| ≤ |x 0| := by
        have h1 : x 1 ^ 2 ≤ x 0 ^ 2 := by linarith
        nlinarith [sq_abs (x 0), sq_abs (x 1), abs_nonneg (x 0), abs_nonneg (x 1)]
      have hx0_gt : R / 2 < |x 0| := by
        have hnsq : ‖x‖ ^ 2 < (2 * |x 0|) ^ 2 := by
          rw [norm_sq_fin2, mul_pow, sq_abs]
          nlinarith [sq_nonneg (x 0)]
        nlinarith [abs_nonneg (x 0)]
      have hinner : |⟪n, x⟫_ℝ - b| < 1 := by
        have h1 : |⟪n, x⟫_ℝ - b| = |⟪n, x - y⟫_ℝ| := by
          rw [← hyL, ← inner_sub_right]
        rw [h1]
        have h2 : |⟪n, x - y⟫_ℝ| ≤ ‖n‖ * dist x y := by
          rw [dist_eq_norm]
          exact abs_real_inner_le_norm n (x - y)
        have h3 : ‖n‖ * dist x y < ‖n‖ * ε := mul_lt_mul_of_pos_left hxy hn_norm_pos
        have h4 : ‖n‖ * ε < 1 := by
          simp only [ε, mul_one_div]
          exact (div_lt_one (by linarith)).mpr (lt_add_one _)
        linarith
      rw [inner_fin2] at hinner
      have hsum_bd : |n 0 * x 0 + n 1 * x 1| ≤ |b| + 1 := by
        have htri := abs_add_le (n 0 * x 0 + n 1 * x 1 - b) b
        rw [sub_add_cancel] at htri
        linarith
      have hdiff_bd : |n 0 * x 0 - n 1 * x 1| ≤ (|n 0| + |n 1|) * |x 0| := by
        calc |n 0 * x 0 - n 1 * x 1|
            = |n 0 * x 0 + -(n 1 * x 1)| := by ring_nf
          _ ≤ |n 0 * x 0| + |-(n 1 * x 1)| := abs_add_le _ _
          _ = |n 0| * |x 0| + |n 1| * |x 1| := by rw [abs_neg, abs_mul, abs_mul]
          _ ≤ |n 0| * |x 0| + |n 1| * |x 0| := by nlinarith [abs_nonneg (n 1)]
          _ = (|n 0| + |n 1|) * |x 0| := by ring
      have hprod_id :
          (n 0 * x 0 + n 1 * x 1) * (n 0 * x 0 - n 1 * x 1) =
            (n 0 ^ 2 - n 1 ^ 2) * x 0 ^ 2 + n 1 ^ 2 := by
        linear_combination n 1 ^ 2 * hxH
      have hprod_bd :
          |(n 0 ^ 2 - n 1 ^ 2) * x 0 ^ 2 + n 1 ^ 2| ≤ (|b| + 1) * (|n 0| + |n 1|) * |x 0| := by
        rw [← hprod_id, abs_mul]
        calc |n 0 * x 0 + n 1 * x 1| * |n 0 * x 0 - n 1 * x 1|
            ≤ (|b| + 1) * ((|n 0| + |n 1|) * |x 0|) :=
              mul_le_mul hsum_bd hdiff_bd (abs_nonneg _) (by positivity)
          _ = (|b| + 1) * (|n 0| + |n 1|) * |x 0| := by ring
      have hc_bd : c * |x 0| ^ 2 ≤ ((|b| + 1) * (|n 0| + |n 1|) + n 1 ^ 2) * |x 0| := by
        have htri : c * |x 0| ^ 2 = |(n 0 ^ 2 - n 1 ^ 2) * x 0 ^ 2| := by
          simp only [c, sq_abs, abs_mul, abs_of_nonneg (sq_nonneg (x 0))]
        have htri2 : |(n 0 ^ 2 - n 1 ^ 2) * x 0 ^ 2| ≤
            |(n 0 ^ 2 - n 1 ^ 2) * x 0 ^ 2 + n 1 ^ 2| + n 1 ^ 2 := by
          have := abs_add_le ((n 0 ^ 2 - n 1 ^ 2) * x 0 ^ 2 + n 1 ^ 2) (-n 1 ^ 2)
          rw [abs_neg, abs_of_nonneg (sq_nonneg (n 1))] at this
          simpa using this
        nlinarith [sq_nonneg (n 1)]
      have hdiv_bd : c * |x 0| ≤ (|b| + 1) * (|n 0| + |n 1|) + n 1 ^ 2 := by
        nlinarith [hx0_ge1]
      have hcontra : (|b| + 1) * (|n 0| + |n 1|) + n 1 ^ 2 + 1 < c * |x 0| := by
        have hR2 : ((|b| + 1) * (|n 0| + |n 1|) + n 1 ^ 2 + 1) / c < |x 0| := by
          simp only [R] at hx0_gt; linarith
        exact (div_lt_iff₀' hc).mp hR2
      linarith
    have hn00 : n 0 ≠ 0 := fun h0 ↦ hn0 (fin2_ext h0 (by
      have h1sq : n 1 ^ 2 = 0 := by rw [← hnsq_eq, h0]; ring
      exact sq_eq_zero_iff.mp h1sq))
    have hs_cases : n 1 = -n 0 ∨ n 1 = n 0 :=
      (eq_or_eq_neg_of_sq_eq_sq (n 1) (n 0) hnsq_eq.symm).symm
    obtain ⟨s, hs, hn1⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ n 1 = -s * n 0 := by
      rcases hs_cases with hneg | hpos
      · exact ⟨1, Or.inl rfl, by linarith⟩
      · exact ⟨-1, Or.inr rfl, by linarith⟩
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hb0 : b = 0 := by
      by_contra hbne
      let d : ℝ := |b / n 0|
      have hd : 0 < d := abs_pos.mpr (div_ne_zero hbne hn00)
      let ε : ℝ := min (d / 2) 1 * |n 0| / (‖n‖ + 1)
      have hε : 0 < ε := by positivity
      let R : ℝ := d + 1 + 2 / d + 1
      have hR : 0 < R := by positivity
      obtain ⟨x, hxH, hxR, y, hyL, hxy⟩ := hasy R hR ε hε
      rw [mem_unitHyperbola_iff] at hxH
      simp only [Set.mem_ofPred_eq] at hyL
      have hdiff_id : ⟪n, x - y⟫_ℝ = n 0 * ((x 0 - s * x 1) - b / n 0) := by
        have hy_eq : y 0 - s * y 1 = b / n 0 := by
          rw [inner_fin2, hn1] at hyL
          field_simp [hn00]
          linarith
        rw [inner_sub_right, hyL, inner_fin2, hn1]
        field_simp [hn00]
        ring
      have hbd1 : |(x 0 - s * x 1) - b / n 0| < min (d / 2) 1 := by
        have h1 : |n 0| * |(x 0 - s * x 1) - b / n 0| ≤ ‖n‖ * dist x y := by
          rw [← abs_mul, ← hdiff_id, dist_eq_norm]
          exact abs_real_inner_le_norm n (x - y)
        have h2 : ‖n‖ * dist x y < ‖n‖ * ε := mul_lt_mul_of_pos_left hxy hn_norm_pos
        have h3 : ‖n‖ * ε < min (d / 2) 1 * |n 0| := by
          have hm : 0 < min (d / 2) 1 * |n 0| :=
            mul_pos (lt_min (half_pos hd) zero_lt_one) (abs_pos.mpr hn00)
          have h4 : ‖n‖ / (‖n‖ + 1) < 1 := (div_lt_one (by linarith)).mpr (lt_add_one _)
          calc ‖n‖ * ε = (‖n‖ / (‖n‖ + 1)) * (min (d / 2) 1 * |n 0|) := by simp only [ε]; ring
            _ < 1 * (min (d / 2) 1 * |n 0|) := mul_lt_mul_of_pos_right h4 hm
            _ = min (d / 2) 1 * |n 0| := one_mul _
        nlinarith [abs_pos.mpr hn00]
      have hlow : d / 2 < |x 0 - s * x 1| := by
        have h1 : d ≤ |x 0 - s * x 1| + |(x 0 - s * x 1) - b / n 0| := by
          have := abs_add_le (x 0 - s * x 1) (-((x 0 - s * x 1) - b / n 0))
          rw [abs_neg] at this
          simpa [d] using this
        linarith [min_le_left (d / 2) 1]
      have hhigh : |x 0 - s * x 1| < d + 1 := by
        have h1 : |x 0 - s * x 1| ≤ d + |(x 0 - s * x 1) - b / n 0| := by
          have := abs_add_le (b / n 0) ((x 0 - s * x 1) - b / n 0)
          simpa [d] using this
        linarith [min_le_right (d / 2) 1]
      have hprod : (x 0 - s * x 1) * (x 0 + s * x 1) = 1 := by
        calc (x 0 - s * x 1) * (x 0 + s * x 1) = x 0 ^ 2 - s ^ 2 * x 1 ^ 2 := by ring
          _ = x 0 ^ 2 - x 1 ^ 2 := by rw [hs2, one_mul]
          _ = 1 := hxH
      have hplus : |x 0 + s * x 1| < 2 / d := by
        have hmul : |x 0 - s * x 1| * |x 0 + s * x 1| = 1 := by
          rw [← abs_mul, hprod, abs_one]
        have hpos_p : 0 < |x 0 + s * x 1| := by
          have hne0 : |x 0 + s * x 1| ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; norm_num at hmul
          exact lt_of_le_of_ne (abs_nonneg _) hne0.symm
        rw [lt_div_iff₀ hd]
        nlinarith
      have hx0_ub : 2 * |x 0| < d + 1 + 2 / d := by
        have htri : 2 * |x 0| = |(x 0 - s * x 1) + (x 0 + s * x 1)| := by
          rw [show (x 0 - s * x 1) + (x 0 + s * x 1) = 2 * x 0 by ring, abs_mul]
          norm_num
        calc 2 * |x 0| ≤ |x 0 - s * x 1| + |x 0 + s * x 1| := htri ▸ abs_add_le _ _
          _ < d + 1 + 2 / d := by linarith
      have hx0_lb : R < 2 * |x 0| := by
        have hnsq : ‖x‖ ^ 2 < (2 * |x 0|) ^ 2 := by
          rw [norm_sq_fin2, mul_pow, sq_abs]
          nlinarith [sq_nonneg (x 0)]
        nlinarith [abs_nonneg (x 0)]
      simp only [R] at hx0_lb
      linarith
    have hset : {x : EuclideanSpace ℝ (Fin 2) | ⟪n, x⟫_ℝ = b} = {x | x 0 = s * x 1} := by
      ext x
      simp only [Set.mem_ofPred_eq, inner_fin2, hn1, hb0]
      constructor
      · intro h
        have : n 0 * (x 0 - s * x 1) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hn00)
      · intro h
        rw [h]
        ring
    rw [hset]
    rcases hs with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  · rintro (rfl | rfl)
    · simpa using isAsymptote_unitHyperbola_pm (Or.inl rfl)
    · simpa using isAsymptote_unitHyperbola_pm (Or.inr rfl)

/-! ### Centered Form Uniqueness and Lemma 2.9 (`isDirectedAlong_of_centered`) -/

private lemma centered_matrix_eq_of_eq {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hne : ({x : EuclideanSpace ℝ (Fin 2) | ⟪x - c₁, A₁.toEuclideanLin (x - c₁)⟫_ℝ = 1}).Nonempty)
    (hA₁ : A₁.IsSymm) (hdet₁ : A₁.det ≠ 0) (hA₂ : A₂.IsSymm) (hdet₂ : A₂.det ≠ 0)
    (hEH : IsEllipse {x | ⟪x - c₁, A₁.toEuclideanLin (x - c₁)⟫_ℝ = 1} ∨
      IsHyperbola {x | ⟪x - c₁, A₁.toEuclideanLin (x - c₁)⟫_ℝ = 1})
    (heq : {x : EuclideanSpace ℝ (Fin 2) | ⟪x - c₁, A₁.toEuclideanLin (x - c₁)⟫_ℝ = 1} =
      {x | ⟪x - c₂, A₂.toEuclideanLin (x - c₂)⟫_ℝ = 1}) :
    c₁ = c₂ ∧ A₁ = A₂ := by
  have hc₂ : c₂ = c₁ :=
    (isCenter_of_centered_quadForm hne hA₁ hdet₁ rfl).2 c₂
      (heq ▸ (isCenter_of_centered_quadForm (heq ▸ hne) hA₂ hdet₂ rfl).1)
  refine ⟨hc₂.symm, ?_⟩
  obtain rfl : c₁ = c₂ := hc₂.symm
  have hdiff : A₁ - A₂ = 0 := by
    have hsymm : (A₁ - A₂).IsSymm := by
      change (A₁ - A₂)ᵀ = A₁ - A₂
      rw [Matrix.transpose_sub, hA₁.eq, hA₂.eq]
    have hquad_zero : ∀ y ∈ ({x : EuclideanSpace ℝ (Fin 2) |
        ⟪x - c₁, A₁.toEuclideanLin (x - c₁)⟫_ℝ = 1} : Set _),
        ⟪y - c₁, (A₁ - A₂).toEuclideanLin (y - c₁)⟫_ℝ = 0 := by
      intro y hy₁
      have hy₂ : y ∈ ({x : EuclideanSpace ℝ (Fin 2) |
          ⟪x - c₁, A₂.toEuclideanLin (x - c₁)⟫_ℝ = 1} : Set _) := heq ▸ hy₁
      simp only [Set.mem_ofPred_eq] at hy₁ hy₂
      have hlin : (A₁ - A₂).toEuclideanLin (y - c₁) =
          A₁.toEuclideanLin (y - c₁) - A₂.toEuclideanLin (y - c₁) := by
        ext i; simp [Matrix.toLpLin_apply]
      rw [hlin, inner_sub_right, hy₁, hy₂, sub_self]
    have hmult_map : ∀ (e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
        {u v : EuclideanSpace ℝ (Fin 2)}, ¬ AreMultiples u v → ¬ AreMultiples (e u) (e v) := by
      intro e u v huv h
      apply huv
      rw [areMultiples_iff] at h ⊢
      rcases h with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact Or.inl ⟨r, e.injective (by simpa [map_smul] using hr)⟩
      · exact Or.inr ⟨r, e.injective (by simpa [map_smul] using hr)⟩
    have not_mult : ∀ u v : EuclideanSpace ℝ (Fin 2), u 0 * v 1 - u 1 * v 0 ≠ 0 →
        ¬ AreMultiples u v := fun u v hdet h ↦ by
      rw [areMultiples_iff] at h
      rcases h with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> apply hdet <;> simp <;> ring
    rcases hEH with hE | hHyp
    · obtain ⟨φ, hφ⟩ := isEllipse_iff.mp hE
      have hc₀ : IsCenter unitCircle 0 := isCenter_iff.mpr fun x hx ↦ by
        rw [mem_unitCircle_iff] at hx ⊢; simpa [PiLp.neg_apply] using hx
      have hφ0 : φ 0 = c₁ := (isCenter_of_centered_quadForm hne hA₁ hdet₁ rfl).2 (φ 0)
        (hφ ▸ (isCenter_image_affineEquiv_iff φ unitCircle 0).mpr hc₀)
      have hpt : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ unitCircle →
          ⟪φ.linear p, (A₁ - A₂).toEuclideanLin (φ.linear p)⟫_ℝ = 0 := by
        intro p hp
        have hmem : φ p ∈ ({x : EuclideanSpace ℝ (Fin 2) |
            ⟪x - c₁, A₁.toEuclideanLin (x - c₁)⟫_ℝ = 1} : Set _) := hφ ▸ ⟨p, hp, rfl⟩
        have hdiff_p : φ p - c₁ = φ.linear p := by
          rw [← hφ0]
          have := φ.map_vadd 0 p
          simpa [vadd_eq_add, add_comm] using congrArg (· - φ 0) this
        simpa [hdiff_p] using hquad_zero (φ p) hmem
      let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
      let p₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
      let p₃ : EuclideanSpace ℝ (Fin 2) := !₂[3 / 5, 4 / 5]
      exact matrix_eq_zero_of_three_vectors hsymm
        (hmult_map φ.linear (not_mult p₁ p₂ (by simp [p₁, p₂])))
        (hmult_map φ.linear (not_mult p₂ p₃ (by simp [p₂, p₃])))
        (hmult_map φ.linear (not_mult p₁ p₃ (by simp [p₁, p₃])))
        (hpt p₁ (by simp [p₁])) (hpt p₂ (by simp [p₂])) (hpt p₃ (by simp [p₃]; norm_num))
    · obtain ⟨φ, hφ⟩ := isHyperbola_iff.mp hHyp
      have hc₀ : IsCenter unitHyperbola 0 := isCenter_iff.mpr fun x hx ↦ by
        rw [mem_unitHyperbola_iff] at hx ⊢; simpa [PiLp.neg_apply] using hx
      have hφ0 : φ 0 = c₁ := (isCenter_of_centered_quadForm hne hA₁ hdet₁ rfl).2 (φ 0)
        (hφ ▸ (isCenter_image_affineEquiv_iff φ unitHyperbola 0).mpr hc₀)
      have hpt : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ unitHyperbola →
          ⟪φ.linear p, (A₁ - A₂).toEuclideanLin (φ.linear p)⟫_ℝ = 0 := by
        intro p hp
        have hmem : φ p ∈ ({x : EuclideanSpace ℝ (Fin 2) |
            ⟪x - c₁, A₁.toEuclideanLin (x - c₁)⟫_ℝ = 1} : Set _) := hφ ▸ ⟨p, hp, rfl⟩
        have hdiff_p : φ p - c₁ = φ.linear p := by
          rw [← hφ0]
          have := φ.map_vadd 0 p
          simpa [vadd_eq_add, add_comm] using congrArg (· - φ 0) this
        simpa [hdiff_p] using hquad_zero (φ p) hmem
      let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
      let p₂ : EuclideanSpace ℝ (Fin 2) := !₂[5 / 4, 3 / 4]
      let p₃ : EuclideanSpace ℝ (Fin 2) := !₂[5 / 4, -3 / 4]
      exact matrix_eq_zero_of_three_vectors hsymm
        (hmult_map φ.linear (not_mult p₁ p₂ (by simp [p₁, p₂])))
        (hmult_map φ.linear (not_mult p₂ p₃ (by simp [p₂, p₃]; norm_num)))
        (hmult_map φ.linear (not_mult p₁ p₃ (by simp [p₁, p₃])))
        (hpt p₁ (by simp [p₁])) (hpt p₂ (by simp [p₂]; norm_num))
        (hpt p₃ (by simp [p₃]; norm_num))
  exact sub_eq_zero.mp hdiff

/-- Every asymptote of a hyperbola passes through its center. -/
theorem mem_of_isAsymptote_of_isCenter {H L : Set (EuclideanSpace ℝ (Fin 2))}
    {c : EuclideanSpace ℝ (Fin 2)} (hH : IsHyperbola H) (hc : IsCenter H c)
    (hL : IsAsymptote H L) : c ∈ L := by
  obtain ⟨φ, rfl⟩ := isHyperbola_iff.mp hH
  have hc0 : IsCenter unitHyperbola 0 := isCenter_iff.mpr fun x hx ↦ by
    rw [mem_unitHyperbola_iff] at hx ⊢; simpa [PiLp.neg_apply] using hx
  have hc_eq : φ 0 = c := by
    obtain ⟨c₀, _, huniq₀⟩ :=
      existsUnique_isCenter_of_isEllipse_or_isHyperbola (Or.inr (isHyperbola_iff.mpr ⟨φ, rfl⟩))
    exact (huniq₀ (φ 0) ((isCenter_image_affineEquiv_iff φ unitHyperbola 0).mpr hc0)).trans
      (huniq₀ c hc).symm
  have hasy : IsAsymptote unitHyperbola (φ.symm '' L) :=
    (isAsymptote_image_affineEquiv_iff φ unitHyperbola (φ.symm '' L)).mp
      ((image_affineEquiv_symm_image φ L).symm ▸ hL)
  rw [isAsymptote_unitHyperbola_iff] at hasy
  have h0mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ φ.symm '' L := by
    rcases hasy with h | h <;> rw [h] <;> simp
  rw [← hc_eq]
  rcases h0mem with ⟨y, hyL, hy0⟩
  have : φ 0 = y := by rw [← hy0, φ.apply_symm_apply]
  exact this ▸ hyL

/-- **Lemma 2.9** (`lemma:hyperbola asymptotes`): for a line $L = \{u + t v : t \in \mathbb{R}\}$
($v \ne 0$) and a centered ellipse or hyperbola $H = \{x : (x - c)^\top A (x - c) = 1\}$ with
symmetric nonsingular $A$, $L$ is directed along $H$ if and only if $v^\top A v = 0$. -/
theorem isDirectedAlong_of_centered {H : Set (EuclideanSpace ℝ (Fin 2))}
    {u v c : EuclideanSpace ℝ (Fin 2)} {A : Matrix (Fin 2) (Fin 2) ℝ} (hv : v ≠ 0)
    (hA : A.IsSymm) (hdet : A.det ≠ 0)
    (hH : H = {x | ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ = 1})
    (hEH : IsEllipse H ∨ IsHyperbola H) :
    IsDirectedAlong {x | ∃ t : ℝ, x = u + t • v} H ↔ ⟪v, A.toEuclideanLin v⟫_ℝ = 0 := by
  subst hH
  have hne : ({x : EuclideanSpace ℝ (Fin 2) |
      ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ = 1}).Nonempty := by
    rcases hEH with hE | hHyp
    · exact (isConic_iff.mp (isEllipse_isConic hE)).1
    · exact (isConic_iff.mp (isHyperbola_isConic hHyp)).1
  rcases hEH with hE | hHyp
  · have hndir : ¬ IsDirectedAlong {x | ∃ t : ℝ, x = u + t • v}
        {x | ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ = 1} := by
      rw [isDirectedAlong_iff]
      rintro (⟨hHyp, _⟩ | ⟨hPar, _⟩)
      · exact isEllipse_not_isHyperbola hE hHyp
      · exact isEllipse_not_isParabola hE hPar
    have hdet_pos : 0 < A.det := lt_of_le_of_ne (not_lt.mp fun hneg ↦
      isEllipse_not_isHyperbola hE (isHyperbola_of_centered_form_det_neg hA hneg)) hdet.symm
    have h10 := symm_entry hA
    have hdet_eq : A.det = A 0 0 * A 1 1 - A 0 1 ^ 2 := by rw [Matrix.det_fin_two, h10]; ring
    have hA00_pos : 0 < A 0 0 := by
      rcases lt_trichotomy (A 0 0) 0 with hneg | hzero | hpos
      · exfalso
        obtain ⟨x, hx⟩ := hne
        simp only [Set.mem_ofPred_eq] at hx
        have hid : A 0 0 * ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ =
            (A 0 0 * (x - c) 0 + A 0 1 * (x - c) 1) ^ 2 + A.det * (x - c) 1 ^ 2 := by
          rw [quadForm_fin2, h10, hdet_eq]; ring
        rw [hx, mul_one] at hid
        nlinarith [sq_nonneg (A 0 0 * (x - c) 0 + A 0 1 * (x - c) 1), sq_nonneg ((x - c) 1)]
      · rw [hdet_eq, hzero] at hdet_pos; nlinarith [sq_nonneg (A 0 1)]
      · exact hpos
    have hvA : ⟪v, A.toEuclideanLin v⟫_ℝ ≠ 0 := by
      intro h0
      have hid : A 0 0 * ⟪v, A.toEuclideanLin v⟫_ℝ =
          (A 0 0 * v 0 + A 0 1 * v 1) ^ 2 + A.det * v 1 ^ 2 := by
        rw [quadForm_fin2, h10, hdet_eq]; ring
      rw [h0, mul_zero] at hid
      have hv1_sq : v 1 ^ 2 = 0 := by
        nlinarith [sq_nonneg (A 0 0 * v 0 + A 0 1 * v 1), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := sq_eq_zero_iff.mp hv1_sq
      have hv0 : v 0 = 0 := by
        rw [hv1] at hid
        have hsq0 : (A 0 0 * v 0) ^ 2 = 0 := by nlinarith
        exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hsq0)).resolve_left hA00_pos.ne'
      exact hv (fin2_ext hv0 hv1)
    exact iff_of_false hndir hvA
  · obtain ⟨φ, hφ⟩ := isHyperbola_iff.mp hHyp
    obtain ⟨M, hMdet, hshift⟩ := affineEquiv_symm_shift φ
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Mᵀ * J * M
    have hBs : B.IsSymm := by
      change (Mᵀ * J * M)ᵀ = Mᵀ * J * M
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (Matrix.isSymm_diagonal _).eq, Matrix.mul_assoc]
    have hBdet : B.det ≠ 0 := by
      have hJdet : J.det = -1 := by rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
      simp only [B, Matrix.det_mul, Matrix.det_transpose, hJdet]
      have hM0 : M.det ≠ 0 := isUnit_iff_ne_zero.mp hMdet
      nlinarith [sq_pos_of_ne_zero hM0]
    have hquadB : ∀ y : EuclideanSpace ℝ (Fin 2),
        ⟪y, B.toEuclideanLin y⟫_ℝ = (M.toEuclideanLin y) 0 ^ 2 - (M.toEuclideanLin y) 1 ^ 2 := by
      intro y
      have h1 : ⟪y, B.toEuclideanLin y⟫_ℝ =
          ⟪M.toEuclideanLin y, J.toEuclideanLin (M.toEuclideanLin y)⟫_ℝ := by
        simp only [B, toEuclideanLin_mul_apply]
        rw [← inner_toEuclideanLin_transpose M y]
      rw [h1, quadForm_fin2]
      simp only [J, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hEqB : {x : EuclideanSpace ℝ (Fin 2) | ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ = 1} =
        {x | ⟪x - φ 0, B.toEuclideanLin (x - φ 0)⟫_ℝ = 1} := by
      rw [hφ]
      ext x
      simp only [Set.mem_image, mem_unitHyperbola_iff, Set.mem_ofPred_eq]
      have hmem : (∃ y, y 0 ^ 2 - y 1 ^ 2 = 1 ∧ φ y = x) ↔
          (φ.symm x) 0 ^ 2 - (φ.symm x) 1 ^ 2 = 1 :=
        ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy, fun hx ↦ ⟨φ.symm x, hx, by simp⟩⟩
      rw [hmem, hshift x, hquadB]
    obtain ⟨hc_eq, hAB⟩ := centered_matrix_eq_of_eq hne hA hdet hBs hBdet (Or.inr hHyp) hEqB
    have hMlin : ∀ w : EuclideanSpace ℝ (Fin 2), φ.symm.linear w = M.toEuclideanLin w := by
      intro w
      have h1 := hshift (φ 0 + w)
      rw [add_sub_cancel_left] at h1
      have h2 := φ.symm.map_vadd (φ 0) w
      simp only [vadd_eq_add, AffineEquiv.symm_apply_apply, add_zero] at h2
      rw [add_comm] at h1
      exact h2.symm.trans h1
    have hnotPar : ¬ IsParabola {x | ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ = 1} :=
      isHyperbola_not_isParabola hHyp
    rw [isDirectedAlong_iff]
    simp only [hHyp, true_and, hnotPar, false_and, or_false]
    have hpm1 : ({x : EuclideanSpace ℝ (Fin 2) | x 0 = x 1} : Set _) =
        {x | ∃ t : ℝ, x = 0 + t • !₂[(1 : ℝ), 1]} := by
      ext x
      simp only [Set.mem_ofPred_eq, zero_add]
      exact ⟨fun h ↦ ⟨x 0, fin2_ext (by simp) (by simp [h])⟩,
        fun ⟨t, ht⟩ ↦ by rw [ht]; simp⟩
    have hpm2 : ({x : EuclideanSpace ℝ (Fin 2) | x 0 = -x 1} : Set _) =
        {x | ∃ t : ℝ, x = 0 + t • !₂[(1 : ℝ), -1]} := by
      ext x
      simp only [Set.mem_ofPred_eq, zero_add]
      exact ⟨fun h ↦ ⟨x 0, fin2_ext (by simp) (by simp [h])⟩,
        fun ⟨t, ht⟩ ↦ by rw [ht]; simp⟩
    have h11_ne : (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦ by
      have := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) h0; simp at this
    have h1m1_ne : (!₂[(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦ by
      have := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) h0; simp at this
    have hlin_v_ne : φ.symm.linear v ≠ 0 := by
      intro h0
      exact hv (φ.symm.linear.injective (h0.trans (map_zero _).symm))
    have hvA_eq : ⟪v, A.toEuclideanLin v⟫_ℝ =
        (φ.symm.linear v) 0 ^ 2 - (φ.symm.linear v) 1 ^ 2 := by
      rw [hAB, hquadB v, ← hMlin v]
    rw [hvA_eq]
    constructor
    · rintro ⟨L', hL'asy, hpar⟩
      have hL'u : IsAsymptote unitHyperbola (φ.symm '' L') :=
        (isAsymptote_image_affineEquiv_iff φ unitHyperbola (φ.symm '' L')).mp
          ((image_affineEquiv_symm_image φ L').symm ▸ (hφ ▸ hL'asy))
      have hpar' : AreParallelLines
          {x | ∃ t : ℝ, x = φ.symm u + t • φ.symm.linear v} (φ.symm '' L') := by
        rw [← image_parametric_affineEquiv φ.symm u v]
        exact (areParallelLines_image_affineEquiv_iff φ.symm _ _).mpr hpar
      rw [isAsymptote_unitHyperbola_iff] at hL'u
      rcases hL'u with heq | heq
      · rw [heq, hpm1, areParallelLines_of_parametric hlin_v_ne h11_ne, areMultiples_iff] at hpar'
        rcases hpar' with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [hr]; simp
        · have hr0 : r ≠ 0 := fun h0 ↦ by simp [h0] at hr
          have h0 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) hr
          have h1 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) hr
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply,
            smul_eq_mul] at h0 h1
          have hsub : r * ((φ.symm.linear v) 0 - (φ.symm.linear v) 1) = 0 := by linarith
          have heqv : (φ.symm.linear v) 0 = (φ.symm.linear v) 1 :=
            sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hr0)
          rw [heqv]; ring
      · rw [heq, hpm2, areParallelLines_of_parametric hlin_v_ne h1m1_ne, areMultiples_iff] at hpar'
        rcases hpar' with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [hr]; simp
        · have hr0 : r ≠ 0 := fun h0 ↦ by simp [h0] at hr
          have h0 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) hr
          have h1 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) hr
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply,
            smul_eq_mul] at h0 h1
          have hadd : r * ((φ.symm.linear v) 0 + (φ.symm.linear v) 1) = 0 := by linarith
          have heqv : (φ.symm.linear v) 0 = -(φ.symm.linear v) 1 := by
            linarith [(mul_eq_zero.mp hadd).resolve_left hr0]
          rw [heqv]; ring
    · intro hsq
      have hcases : (φ.symm.linear v) 0 = (φ.symm.linear v) 1 ∨
          (φ.symm.linear v) 0 = -(φ.symm.linear v) 1 :=
        eq_or_eq_neg_of_sq_eq_sq _ _ (sub_eq_zero.mp hsq)
      rcases hcases with hpos | hneg
      · refine ⟨φ '' {x | x 0 = x 1}, ?_, ?_⟩
        · rw [hφ, isAsymptote_image_affineEquiv_iff, isAsymptote_unitHyperbola_iff]
          exact Or.inl rfl
        · rw [← areParallelLines_image_affineEquiv_iff φ.symm, image_parametric_affineEquiv]
          have him : φ.symm '' (φ '' {x : EuclideanSpace ℝ (Fin 2) | x 0 = x 1}) =
              {x | ∃ t : ℝ, x = 0 + t • !₂[(1 : ℝ), 1]} := by
            rw [symm_image_affineEquiv_image, hpm1]
          rw [him, areParallelLines_of_parametric hlin_v_ne h11_ne, areMultiples_iff]
          refine Or.inl ⟨(φ.symm.linear v) 0, fin2_ext (by simp) ?_⟩
          simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            mul_one]
          exact hpos.symm
      · refine ⟨φ '' {x | x 0 = -x 1}, ?_, ?_⟩
        · rw [hφ, isAsymptote_image_affineEquiv_iff, isAsymptote_unitHyperbola_iff]
          exact Or.inr rfl
        · rw [← areParallelLines_image_affineEquiv_iff φ.symm, image_parametric_affineEquiv]
          have him : φ.symm '' (φ '' {x : EuclideanSpace ℝ (Fin 2) | x 0 = -x 1}) =
              {x | ∃ t : ℝ, x = 0 + t • !₂[(1 : ℝ), -1]} := by
            rw [symm_image_affineEquiv_image, hpm2]
          rw [him, areParallelLines_of_parametric hlin_v_ne h1m1_ne, areMultiples_iff]
          refine Or.inl ⟨(φ.symm.linear v) 0, fin2_ext (by simp) ?_⟩
          simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            mul_neg_one]
          linarith [hneg]

/-! ### Parabola Axes of Symmetry and Affine Invariance of `IsDirectedAlong` -/

private lemma reflection_line_formula {S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    [Nonempty S] (hdim : Module.finrank ℝ S.direction = 1)
    {p₀ d : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ S) (hd_mem : d ∈ S.direction) (hd0 : d ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.reflection S x =
      x - (2 * ⟪rot90.toEuclideanLin d, x - p₀⟫_ℝ / (d 0 ^ 2 + d 1 ^ 2)) •
        rot90.toEuclideanLin d := by
  let n : EuclideanSpace ℝ (Fin 2) := rot90.toEuclideanLin d
  have hdn : ⟪d, n⟫_ℝ = 0 := by rw [inner_fin2]; simp [n]; ring
  have hnd2 : 0 < d 0 ^ 2 + d 1 ^ 2 := sum_sq_pos_of_ne_zero hd0
  have hspan : Submodule.span ℝ ({d} : Set (EuclideanSpace ℝ (Fin 2))) = S.direction := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem d S.direction).mpr hd_mem
    · rw [finrank_span_singleton hd0, hdim]
  have hn_orth : n ∈ S.directionᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [← hspan, Submodule.mem_span_singleton] at hy
    rcases hy with ⟨r, rfl⟩
    rw [inner_smul_left, conj_trivial, hdn, mul_zero]
  have hd_ref : S.direction.reflection d = d :=
    (S.direction.reflection_eq_self_iff d).mpr hd_mem
  have hn_ref : S.direction.reflection n = -n :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hn_orth
  let z : EuclideanSpace ℝ (Fin 2) := x - p₀
  have hz : z = (⟪d, z⟫_ℝ / (d 0 ^ 2 + d 1 ^ 2)) • d +
      (⟪n, z⟫_ℝ / (d 0 ^ 2 + d 1 ^ 2)) • n := by
    refine fin2_ext ?_ ?_ <;>
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_fin2, n,
          rot90_toEuclideanLin_zero, rot90_toEuclideanLin_one]
        field_simp [hnd2.ne']
        ring
  have href_z : S.direction.reflection z = z - (2 * ⟪n, z⟫_ℝ / (d 0 ^ 2 + d 1 ^ 2)) • n := by
    calc S.direction.reflection z
        = S.direction.reflection ((⟪d, z⟫_ℝ / (d 0 ^ 2 + d 1 ^ 2)) • d +
            (⟪n, z⟫_ℝ / (d 0 ^ 2 + d 1 ^ 2)) • n) := by rw [← hz]
      _ = (⟪d, z⟫_ℝ / (d 0 ^ 2 + d 1 ^ 2)) • d - (⟪n, z⟫_ℝ / (d 0 ^ 2 + d 1 ^ 2)) • n := by
          rw [map_add, map_smul, map_smul, hd_ref, hn_ref, smul_neg, sub_eq_add_neg]
      _ = z - (2 * ⟪n, z⟫_ℝ / (d 0 ^ 2 + d 1 ^ 2)) • n := by
          refine fin2_ext ?_ ?_ <;>
            · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_fin2, n,
                rot90_toEuclideanLin_zero, rot90_toEuclideanLin_one]
              field_simp [hnd2.ne']
              ring
  rw [EuclideanGeometry.reflection_apply_of_mem S x hp₀]
  change S.direction.reflection z + p₀ = _
  rw [href_z]
  exact fin2_ext (by simp [z, n]; ring) (by simp [z, n]; ring)

private lemma quartic_lead_eq_zero {A B a₂ a₁ a₀ b₂ b₁ b₀ : ℝ}
    (hP : ∀ s : ℝ, A * (b₂ * s ^ 2 + b₁ * s + b₀) - B * (a₂ * s ^ 2 + a₁ * s + a₀) ^ 2 = 0) :
    24 * B * a₂ ^ 2 = 0 := by
  have h0 := hP 0; have h1 := hP 1; have hm1 := hP (-1)
  have h2 := hP 2; have hm2 := hP (-2)
  linear_combination -h2 - hm2 + 4 * h1 + 4 * hm1 - 6 * h0

private lemma parabola_axis_dir_areMultiples
    {b' w v p₀ d : EuclideanSpace ℝ (Fin 2)}
    (hw0 : w ≠ 0) (hv0 : v ≠ 0) (hwv : ⟪w, v⟫_ℝ = 0)
    {S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} [Nonempty S]
    (hdimS : Module.finrank ℝ S.direction = 1) (hp₀ : p₀ ∈ S)
    (hd_mem : d ∈ S.direction) (hd0 : d ≠ 0)
    (href : ∀ s : ℝ, ∃ t : ℝ,
      EuclideanGeometry.reflection S (b' + s • w + s ^ 2 • v) = b' + t • w + t ^ 2 • v) :
    AreMultiples d v := by
  have hvsq : 0 < v 0 ^ 2 + v 1 ^ 2 := sum_sq_pos_of_ne_zero hv0
  have hwsq : 0 < w 0 ^ 2 + w 1 ^ 2 := sum_sq_pos_of_ne_zero hw0
  have hvw : ⟪v, w⟫_ℝ = 0 := by rw [real_inner_comm, hwv]
  by_contra hnm
  let n : EuclideanSpace ℝ (Fin 2) := rot90.toEuclideanLin d
  have hnd2 : 0 < d 0 ^ 2 + d 1 ^ 2 := sum_sq_pos_of_ne_zero hd0
  have hnv : ⟪n, v⟫_ℝ ≠ 0 := by
    rw [inner_fin2]
    have hcross := cross_ne_zero_of_not_areMultiples hnm
    simp only [n, rot90_toEuclideanLin_zero, rot90_toEuclideanLin_one]
    intro h0; exact hcross (by linarith)
  have hpoly : ∀ s : ℝ,
      let xs := b' + s • w + s ^ 2 • v
      let y := EuclideanGeometry.reflection S xs - b'
      (w 0 ^ 2 + w 1 ^ 2) ^ 2 * ⟪v, y⟫_ℝ = (v 0 ^ 2 + v 1 ^ 2) * ⟪w, y⟫_ℝ ^ 2 := by
    intro s
    dsimp only
    rcases href s with ⟨t, ht⟩
    have hy : EuclideanGeometry.reflection S (b' + s • w + s ^ 2 • v) - b' =
        t • w + t ^ 2 • v := by
      rw [ht]; exact fin2_ext (by simp; ring) (by simp; ring)
    rw [hy, inner_add_right, inner_smul_right, inner_smul_right, inner_add_right,
      inner_smul_right, inner_smul_right, hwv, hvw]
    have hww : ⟪w, w⟫_ℝ = w 0 ^ 2 + w 1 ^ 2 := by rw [inner_fin2]; ring
    have hvv : ⟪v, v⟫_ℝ = v 0 ^ 2 + v 1 ^ 2 := by rw [inner_fin2]; ring
    rw [hww, hvv]; ring
  obtain ⟨c₀, hc₀⟩ : ∃ x : ℝ, x = ⟪n, b' - p₀⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ x : ℝ, x = -(2 * ⟪n, v⟫_ℝ * ⟪n, w⟫_ℝ / (d 0 ^ 2 + d 1 ^ 2)) := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ x : ℝ,
      x = (w 0 ^ 2 + w 1 ^ 2) - 2 * ⟪n, w⟫_ℝ ^ 2 / (d 0 ^ 2 + d 1 ^ 2) := ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ x : ℝ, x = -(2 * c₀ * ⟪n, w⟫_ℝ / (d 0 ^ 2 + d 1 ^ 2)) := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ x : ℝ,
      x = (v 0 ^ 2 + v 1 ^ 2) - 2 * ⟪n, v⟫_ℝ ^ 2 / (d 0 ^ 2 + d 1 ^ 2) := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ x : ℝ, x = -(2 * ⟪n, w⟫_ℝ * ⟪n, v⟫_ℝ / (d 0 ^ 2 + d 1 ^ 2)) := ⟨_, rfl⟩
  obtain ⟨b₀, hb₀⟩ : ∃ x : ℝ, x = -(2 * c₀ * ⟪n, v⟫_ℝ / (d 0 ^ 2 + d 1 ^ 2)) := ⟨_, rfl⟩
  have hP : ∀ s : ℝ,
      (w 0 ^ 2 + w 1 ^ 2) ^ 2 * (b₂ * s ^ 2 + b₁ * s + b₀) -
        (v 0 ^ 2 + v 1 ^ 2) * (a₂ * s ^ 2 + a₁ * s + a₀) ^ 2 = 0 := by
    intro s
    have hp := hpoly s
    dsimp only at hp
    rw [reflection_line_formula hdimS hp₀ hd_mem hd0] at hp
    have hsub : b' + s • w + s ^ 2 • v - p₀ = (b' - p₀) + s • w + s ^ 2 • v :=
      fin2_ext (by simp; ring) (by simp; ring)
    have hysub : b' + s • w + s ^ 2 • v -
        (2 * ⟪n, b' + s • w + s ^ 2 • v - p₀⟫_ℝ / (d 0 ^ 2 + d 1 ^ 2)) • n - b' =
        s • w + s ^ 2 • v -
          (2 * (c₀ + s * ⟪n, w⟫_ℝ + s ^ 2 * ⟪n, v⟫_ℝ) / (d 0 ^ 2 + d 1 ^ 2)) • n := by
      rw [hsub, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, ← hc₀]
      exact fin2_ext (by simp; ring) (by simp; ring)
    change _ = _ at hp
    rw [hysub] at hp
    have hww : ⟪w, w⟫_ℝ = w 0 ^ 2 + w 1 ^ 2 := by rw [inner_fin2]; ring
    have hvv : ⟪v, v⟫_ℝ = v 0 ^ 2 + v 1 ^ 2 := by rw [inner_fin2]; ring
    have hwn : ⟪w, n⟫_ℝ = ⟪n, w⟫_ℝ := real_inner_comm _ _
    have hvn : ⟪v, n⟫_ℝ = ⟪n, v⟫_ℝ := real_inner_comm _ _
    have hwy : ⟪w, s • w + s ^ 2 • v -
        (2 * (c₀ + s * ⟪n, w⟫_ℝ + s ^ 2 * ⟪n, v⟫_ℝ) / (d 0 ^ 2 + d 1 ^ 2)) • n⟫_ℝ =
        a₂ * s ^ 2 + a₁ * s + a₀ := by
      rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, hww, hwv, hwn, ha₂, ha₁, ha₀]
      ring
    have hvy : ⟪v, s • w + s ^ 2 • v -
        (2 * (c₀ + s * ⟪n, w⟫_ℝ + s ^ 2 * ⟪n, v⟫_ℝ) / (d 0 ^ 2 + d 1 ^ 2)) • n⟫_ℝ =
        b₂ * s ^ 2 + b₁ * s + b₀ := by
      rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, hvv, hvw, hvn, hb₂, hb₁, hb₀]
      ring
    rw [hwy, hvy] at hp
    linarith
  have ha2_zero : a₂ = 0 := by
    have h24 : 24 * (v 0 ^ 2 + v 1 ^ 2) * a₂ ^ 2 = 0 := quartic_lead_eq_zero hP
    have ha2sq : a₂ ^ 2 = 0 :=
      (mul_eq_zero.mp h24).resolve_left (mul_ne_zero (by norm_num) hvsq.ne')
    exact sq_eq_zero_iff.mp ha2sq
  have hnw : ⟪n, w⟫_ℝ = 0 := by
    have hprod : 2 * ⟪n, v⟫_ℝ * ⟪n, w⟫_ℝ = 0 := by
      rw [ha₂, neg_eq_zero, div_eq_zero_iff] at ha2_zero
      exact ha2_zero.resolve_right hnd2.ne'
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero two_ne_zero hnv)
  have hnv_sq : ⟪n, v⟫_ℝ ^ 2 = (d 0 ^ 2 + d 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
    have hcross : n 0 * v 1 - n 1 * v 0 = 0 := by
      rw [inner_fin2] at hnw hwv
      have h0 : w 0 * (n 0 * v 1 - n 1 * v 0) = 0 := by
        linear_combination v 1 * hnw - n 1 * hwv
      have h1 : w 1 * (n 0 * v 1 - n 1 * v 0) = 0 := by
        linear_combination -v 0 * hnw + n 0 * hwv
      have hsq : (w 0 ^ 2 + w 1 ^ 2) * (n 0 * v 1 - n 1 * v 0) = 0 := by
        linear_combination w 0 * h0 + w 1 * h1
      exact (mul_eq_zero.mp hsq).resolve_left hwsq.ne'
    rw [inner_fin2]
    have hn_sq : n 0 ^ 2 + n 1 ^ 2 = d 0 ^ 2 + d 1 ^ 2 := by
      simp only [n, rot90_toEuclideanLin_zero, rot90_toEuclideanLin_one]; ring
    have hcsq : (n 0 * v 1 - n 1 * v 0) ^ 2 = 0 := by rw [hcross, zero_pow two_ne_zero]
    linear_combination -hcsq + (v 0 ^ 2 + v 1 ^ 2) * hn_sq
  have hb2_val : b₂ = -(v 0 ^ 2 + v 1 ^ 2) := by
    rw [hb₂, hnv_sq]
    field_simp [hnd2.ne']
    ring
  obtain ⟨s₀, hs₀⟩ : ∃ x : ℝ, x = (|b₁| + |b₀| + 1) / (v 0 ^ 2 + v 1 ^ 2) + 1 := ⟨_, rfl⟩
  have hs0_ge1 : 1 ≤ s₀ := by
    have hnn : 0 ≤ (|b₁| + |b₀| + 1) / (v 0 ^ 2 + v 1 ^ 2) := by positivity
    linarith only [hs₀, hnn]
  have hneg_quad : b₂ * s₀ ^ 2 + b₁ * s₀ + b₀ < 0 := by
    rw [hb2_val]
    have h1 : b₁ * s₀ ≤ |b₁| * s₀ :=
      mul_le_mul_of_nonneg_right (le_abs_self b₁) (by linarith only [hs0_ge1])
    have h2 : b₀ ≤ |b₀| * s₀ :=
      le_trans (le_abs_self b₀) (le_mul_of_one_le_right (abs_nonneg b₀) hs0_ge1)
    have h3 : (|b₁| + |b₀| + 1) < (v 0 ^ 2 + v 1 ^ 2) * s₀ := by
      have : (|b₁| + |b₀| + 1) / (v 0 ^ 2 + v 1 ^ 2) < s₀ := by linarith only [hs₀]
      exact (div_lt_iff₀' hvsq).mp this
    nlinarith only [h1, h2, h3, hs0_ge1]
  have hPs := hP s₀
  nlinarith only [hPs, hneg_quad, hvsq, sq_pos_of_ne_zero hwsq.ne',
    sq_nonneg (a₂ * s₀ ^ 2 + a₁ * s₀ + a₀)]

/-- For any affine image $H = \varphi(\text{unitParabola})$, a line $L$ is parallel to an axis of
symmetry of $H$ if and only if $L$ is parallel to $\varphi(\{0 + t (0, 1)\})$. -/
theorem isAxisOfSymmetry_parabola_parallel_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (L : Set (EuclideanSpace ℝ (Fin 2))) :
    (∃ L', IsAxisOfSymmetry (φ '' unitParabola) L' ∧ AreParallelLines L L') ↔
      AreParallelLines L {x | ∃ t : ℝ, x = φ 0 + t • φ.linear !₂[0, 1]} := by
  let u : EuclideanSpace ℝ (Fin 2) := φ.linear !₂[1, 0]
  let v : EuclideanSpace ℝ (Fin 2) := φ.linear !₂[0, 1]
  have hv0 : v ≠ 0 := by
    have h01 : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h ↦ by
      have := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) h; simp at this
    simp [v, h01]
  have huv : ¬ AreMultiples u v := by
    rw [areMultiples_iff]
    rintro (⟨r, hr⟩ | ⟨r, hr⟩)
    · have h : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = r • !₂[(0 : ℝ), 1] :=
        φ.linear.injective (hr.trans (map_smul φ.linear r !₂[(0 : ℝ), 1]).symm)
      have := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) h; simp at this
    · have h : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) = r • !₂[(1 : ℝ), 0] :=
        φ.linear.injective (hr.trans (map_smul φ.linear r !₂[(1 : ℝ), 0]).symm)
      have := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) h; simp at this
  have hvsq : 0 < v 0 ^ 2 + v 1 ^ 2 := sum_sq_pos_of_ne_zero hv0
  let α : ℝ := ⟪u, v⟫_ℝ / (v 0 ^ 2 + v 1 ^ 2)
  let w : EuclideanSpace ℝ (Fin 2) := u - α • v
  have hw0 : w ≠ 0 := fun h0 ↦ huv (areMultiples_iff.mpr (Or.inl ⟨α, sub_eq_zero.mp h0⟩))
  have hwv : ⟪w, v⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_smul_left, conj_trivial]
    have hvv : ⟪v, v⟫_ℝ = v 0 ^ 2 + v 1 ^ 2 := by rw [inner_fin2]; ring
    rw [hvv]
    simp only [α, div_mul_cancel₀ _ hvsq.ne', sub_self]
  let b' : EuclideanSpace ℝ (Fin 2) := φ 0 - (α / 2) • w - (α ^ 2 / 4) • v
  have hpar_eq : φ '' unitParabola = {x | ∃ t : ℝ, x = b' + t • w + t ^ 2 • v} := by
    have hφ_pt : ∀ s : ℝ, φ !₂[s, s ^ 2] = b' + (s + α / 2) • w + (s + α / 2) ^ 2 • v := by
      intro s
      have hdecomp : (!₂[s, s ^ 2] : EuclideanSpace ℝ (Fin 2)) =
          s • !₂[1, 0] + s ^ 2 • !₂[0, 1] := fin2_ext (by simp) (by simp)
      have hmap : φ !₂[s, s ^ 2] = φ 0 + s • u + s ^ 2 • v := by
        rw [hdecomp]
        have h1 := φ.map_vadd 0 (s • !₂[1, 0] + s ^ 2 • !₂[0, 1])
        simp only [vadd_eq_add, add_zero, map_add, map_smul] at h1
        exact fin2_ext
          (by have := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) h1
              simp only [u, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢; linarith)
          (by have := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) h1
              simp only [u, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢; linarith)
      rw [hmap]
      refine fin2_ext ?_ ?_ <;>
        (simp only [b', w, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    ext x
    simp only [Set.mem_image, mem_unitParabola_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy_eq : y = !₂[y 0, y 0 ^ 2] := fin2_ext (by simp) (by simp [hy])
      exact ⟨y 0 + α / 2, by rw [hy_eq, hφ_pt]; simp⟩
    · rintro ⟨t, rfl⟩
      refine ⟨!₂[t - α / 2, (t - α / 2) ^ 2], by simp, ?_⟩
      rw [hφ_pt (t - α / 2)]
      simp
  have hex_axis : IsAxisOfSymmetry (φ '' unitParabola) {x | ∃ t : ℝ, x = b' + t • v} := by
    let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      AffineSubspace.mk' b' (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))))
    have hneS : Nonempty S := ⟨⟨b', AffineSubspace.self_mem_mk' b' _⟩⟩
    have hdimS : Module.finrank ℝ S.direction = 1 := by
      rw [AffineSubspace.direction_mk', finrank_span_singleton hv0]
    rw [isAxisOfSymmetry_iff]
    refine ⟨S, hneS, hdimS, lineSubspace_carrier b' v, fun x hx ↦ ?_⟩
    rw [hpar_eq] at hx ⊢
    rcases hx with ⟨t, rfl⟩
    have hp : b' + t ^ 2 • v ∈ S := by
      rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have htw : t • w ∈ S.directionᗮ := by
      rw [AffineSubspace.direction_mk', Submodule.mem_orthogonal]
      intro y hy
      rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
      have hvw : ⟪v, w⟫_ℝ = 0 := by rw [real_inner_comm, hwv]
      rw [inner_smul_left, inner_smul_right, conj_trivial, hvw]
      ring
    have heq : b' + t • w + t ^ 2 • v = (t • w) +ᵥ (b' + t ^ 2 • v) :=
      fin2_ext (by simp [vadd_eq_add]; ring) (by simp [vadd_eq_add]; ring)
    rw [heq, EuclideanGeometry.reflection_orthogonal_vadd hp htw]
    refine ⟨-t, fin2_ext (by simp [vadd_eq_add]; ring) (by simp [vadd_eq_add]; ring)⟩
  constructor
  · rintro ⟨L', haxis, hpar⟩
    rw [isAxisOfSymmetry_iff] at haxis
    obtain ⟨S, hneS, hdimS, hSL', href⟩ := haxis
    obtain ⟨p₀, hp₀⟩ := hneS
    have : Nonempty S := ⟨⟨p₀, hp₀⟩⟩
    have hdir_ne : S.direction ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hdimS; exact Nat.zero_ne_one hdimS
    obtain ⟨d, hd_mem, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne
    have hspan : Submodule.span ℝ ({d} : Set (EuclideanSpace ℝ (Fin 2))) = S.direction := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact (Submodule.span_singleton_le_iff_mem d S.direction).mpr hd_mem
      · rw [finrank_span_singleton hd0, hdimS]
    have hL'_eq : L' = {x | ∃ t : ℝ, x = p₀ + t • d} := by
      rw [← hSL', ← lineSubspace_carrier p₀ d]
      exact congr_arg SetLike.coe (by rw [hspan, AffineSubspace.mk'_eq hp₀])
    have hmult : AreMultiples d v :=
      parabola_axis_dir_areMultiples (b' := b') hw0 hv0 hwv hdimS hp₀ hd_mem hd0 fun s ↦ by
        have hx : b' + s • w + s ^ 2 • v ∈ φ '' unitParabola := by
          rw [hpar_eq]; exact ⟨s, rfl⟩
        have hmem := href _ hx
        rwa [hpar_eq] at hmem
    have hpar_v : AreParallelLines L' {x | ∃ t : ℝ, x = φ 0 + t • v} := by
      rw [hL'_eq, areParallelLines_of_parametric hd0 hv0]
      exact hmult
    exact areParallelLines_trans hpar hpar_v
  · intro hpar
    refine ⟨{x | ∃ t : ℝ, x = b' + t • v}, hex_axis, ?_⟩
    have hpar_b : AreParallelLines {x | ∃ t : ℝ, x = φ 0 + t • v}
        {x | ∃ t : ℝ, x = b' + t • v} := by
      rw [areParallelLines_of_parametric hv0 hv0, areMultiples_iff]
      exact Or.inl ⟨1, by simp⟩
    exact areParallelLines_trans hpar hpar_b

/-- Invertible affine transformations preserve the `IsDirectedAlong` relation between lines and
conics. -/
theorem isDirectedAlong_image_affineEquiv_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (L H : Set (EuclideanSpace ℝ (Fin 2))) :
    IsDirectedAlong (φ '' L) (φ '' H) ↔ IsDirectedAlong L H := by
  rw [isDirectedAlong_iff, isDirectedAlong_iff, isHyperbola_image_affineEquiv_iff,
    isParabola_image_affineEquiv_iff]
  refine or_congr (and_congr_right fun _ ↦ ?_) ?_
  · constructor
    · rintro ⟨L', hA, hP⟩
      have hφL' := image_affineEquiv_symm_image φ L'
      refine ⟨φ.symm '' L', ?_, ?_⟩
      · exact (isAsymptote_image_affineEquiv_iff φ H (φ.symm '' L')).mp (hφL'.symm ▸ hA)
      · exact (areParallelLines_image_affineEquiv_iff φ L (φ.symm '' L')).mp (hφL'.symm ▸ hP)
    · rintro ⟨L', hA, hP⟩
      exact ⟨φ '' L', (isAsymptote_image_affineEquiv_iff φ H L').mpr hA,
        (areParallelLines_image_affineEquiv_iff φ L L').mpr hP⟩
  · refine and_congr_right fun hPar ↦ ?_
    obtain ⟨ψ, rfl⟩ := isParabola_iff.mp hPar
    have hcomp : φ '' (ψ '' unitParabola) = (ψ.trans φ) '' unitParabola := by
      ext x; simp [Set.mem_image]
    rw [hcomp, isAxisOfSymmetry_parabola_parallel_iff (ψ.trans φ),
      isAxisOfSymmetry_parabola_parallel_iff ψ]
    have him : {x | ∃ t : ℝ, x = (ψ.trans φ) 0 + t • (ψ.trans φ).linear !₂[0, 1]} =
        φ '' {x | ∃ t : ℝ, x = ψ 0 + t • ψ.linear !₂[0, 1]} := by
      rw [image_parametric_affineEquiv]
      rfl
    rw [him, areParallelLines_image_affineEquiv_iff]

end Papers.arxiv_2211_09764
