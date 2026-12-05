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

public import Papers.arxiv_2211_09764.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Affine Transformations, Lines, Conic Centers, and Centered Quadratic Forms

Formalizes the affine transformation, line, center, and conic classification preliminaries of
`arXiv:2211.09764v1` (Section 2, up to Corollary 2.6) under standard Lean axioms:

* Matrix-vector characterization of invertible affine transformations on `EuclideanSpace ℝ (Fin 2)`.
* Parametric and normal characterizations of planar lines and parallel lines, plus affine
  invariance.
* Gradient and Hessian of planar quadratic forms `quadEval`.
* Lemma 2.3 (`matrix_eq_zero_of_three_vectors`): a symmetric $2 \times 2$ matrix whose quadratic
  form vanishes on three pairwise non-collinear vectors is zero.
* Lemma 2.4 (`isCenter_iff_gradient_eq_zero`): a point is a center of a conic $f(x) = 0$ if and
  only if $\nabla f(c) = 0$.
* Corollary 2.5 (`existsUnique_isCenter_of_det_hessian_ne_zero`): nonsingular Hessian implies a
  unique center.
* Affine invariance, pairwise disjointness, centered quadratic-form characterizations, and
  Corollary 2.6 (`exists_centered_form_of_isEllipse_or_isHyperbola`) for ellipses, hyperbolas, and
  parabolas.

## Source correspondence

`main.tex` (`arXiv:2211.09764v1`):
* `\label{defn:affine trans}`: `affineEquiv_eq_matrix_add`, `affineEquiv_of_matrix_add`,
  `exists_affineEquiv_iff_exists_matrix_add`.
* `\label{lemma:matrix three vectors zero}`: `matrix_eq_zero_of_three_vectors`.
* `\label{lemma:conic center}`: `isCenter_iff_gradient_eq_zero`.
* `\label{corr:unique center}`: `existsUnique_isCenter_of_det_hessian_ne_zero`.
* `\label{corr:description of ellipses and hyperbolas}`:
  `exists_centered_form_of_isEllipse_or_isHyperbola`.
-/

public section

open scoped RealInnerProductSpace InnerProductSpace EuclideanGeometry Affine Matrix

namespace Papers.arxiv_2211_09764

/-! ### Private Coordinate and Matrix Helpers -/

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

private lemma toEuclideanLin_one_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x) = x :=
  fin2_ext (by simp) (by simp)

private lemma symm_entry {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) : A 1 0 = A 0 1 := by
  have := congr_fun (congr_fun hA 0) 1
  simpa [Matrix.transpose_apply] using this

private lemma inner_toEuclideanLin_symm {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪y, A.toEuclideanLin x⟫_ℝ := by
  rw [inner_fin2, inner_fin2, toEuclideanLin_apply_zero, toEuclideanLin_apply_one,
    toEuclideanLin_apply_zero, toEuclideanLin_apply_one, symm_entry hA]
  ring

private lemma inner_toEuclideanLin_transpose (A : Matrix (Fin 2) (Fin 2) ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  rw [inner_fin2, inner_fin2, toEuclideanLin_apply_zero, toEuclideanLin_apply_one,
    toEuclideanLin_apply_zero, toEuclideanLin_apply_one]
  simp only [Matrix.transpose_apply]
  ring

private lemma quadForm_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, A.toEuclideanLin x⟫_ℝ =
      A 0 0 * x 0 ^ 2 + (A 0 1 + A 1 0) * x 0 * x 1 + A 1 1 * x 1 ^ 2 := by
  rw [inner_fin2, toEuclideanLin_apply_zero, toEuclideanLin_apply_one]
  ring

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

private lemma sum_sq_pos_of_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    0 < v 0 ^ 2 + v 1 ^ 2 := by
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (fin2_ext (by simp [h.1]) (by simp [h.2]))
  rcases hne with h0 | h1 <;> positivity

private lemma rot90_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    rot90.toEuclideanLin v ≠ 0 := by
  intro h
  apply hv
  refine fin2_ext ?_ ?_
  · have := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) h
    simpa using this
  · have := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) h
    simpa using this

/-! ### Section 1: Affine Transformations (`defn:affine trans`) -/

/-- Every invertible affine transformation of `EuclideanSpace ℝ (Fin 2)` has the form
$x \mapsto A x + b$ for an invertible $2 \times 2$ matrix $A$ and vector $b$. -/
theorem affineEquiv_eq_matrix_add
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      IsUnit A.det ∧ ∀ x, φ x = A.toEuclideanLin x + b := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.toEuclideanLin.symm φ.linear.toLinearMap
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.toEuclideanLin.symm φ.linear.symm.toLinearMap
  have hA : A.toEuclideanLin = φ.linear.toLinearMap := Matrix.toEuclideanLin.apply_symm_apply _
  have hB : B.toEuclideanLin = φ.linear.symm.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hAB : A * B = 1 := by
    apply Matrix.toEuclideanLin.injective
    ext x i
    have h1 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) (toEuclideanLin_mul_apply A B x)
    have h2 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) (toEuclideanLin_one_apply x)
    rw [h1, h2, hA, hB]
    simp
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  refine ⟨A, φ 0, isUnit_iff_exists_inv.mpr ⟨B.det, hdet⟩, fun x ↦ ?_⟩
  have hx : φ x = φ.linear (x -ᵥ 0) +ᵥ φ 0 := by
    have := φ.map_vadd 0 (x -ᵥ 0)
    simpa [vsub_vadd] using this
  rw [hx]
  simp only [vsub_eq_sub, sub_zero, vadd_eq_add]
  have hAx : A.toEuclideanLin x = φ.linear x := by rw [hA]; rfl
  rw [hAx]

/-- Construct an invertible affine transformation $x \mapsto A x + b$ from a nonsingular
$2 \times 2$ matrix $A$ and vector $b$. -/
noncomputable def affineEquiv_of_matrix_add (A : Matrix (Fin 2) (Fin 2) ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) (hA : A.det ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toLinearMap := A.toEuclideanLin
      invFun := A⁻¹.toEuclideanLin
      left_inv := fun x ↦ by
        change A⁻¹.toEuclideanLin (A.toEuclideanLin x) = x
        rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul A hAu, toEuclideanLin_one_apply]
      right_inv := fun x ↦ by
        change A.toEuclideanLin (A⁻¹.toEuclideanLin x) = x
        rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv A hAu, toEuclideanLin_one_apply] }
  AffineEquiv.mk' (fun x ↦ A.toEuclideanLin x + b) e 0 (fun x ↦ by
    simp [e, vsub_eq_sub, vadd_eq_add])

/-- Evaluation formula for `affineEquiv_of_matrix_add`. -/
@[simp] theorem affineEquiv_of_matrix_add_apply (A : Matrix (Fin 2) (Fin 2) ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) (hA : A.det ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    affineEquiv_of_matrix_add A b hA x = A.toEuclideanLin x + b := by rfl

/-- Characterization of invertible affine transformations of `EuclideanSpace ℝ (Fin 2)` as maps
$x \mapsto A x + b$ with invertible $A$. -/
theorem exists_affineEquiv_iff_exists_matrix_add
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    (∃ φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ x, φ x = f x) ↔
      ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
        IsUnit A.det ∧ ∀ x, f x = A.toEuclideanLin x + b := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨A, b, hdet, hmap⟩ := affineEquiv_eq_matrix_add φ
    exact ⟨A, b, hdet, fun x ↦ (hφ x).symm.trans (hmap x)⟩
  · rintro ⟨A, b, hdet, hmap⟩
    refine ⟨affineEquiv_of_matrix_add A b (isUnit_iff_ne_zero.mp hdet), fun x ↦ ?_⟩
    rw [affineEquiv_of_matrix_add_apply, hmap]

/-! ### Section 2: Lines and Parallel Lines -/

private lemma lineSubspace_carrier (u v : EuclideanSpace ℝ (Fin 2)) :
    ((AffineSubspace.mk' u (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2)))) :
      AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | ∃ t : ℝ, x = u + t • v} := by
  ext x
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, eq_add_of_sub_eq' ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨t, by simp [ht]⟩⟩

private lemma normal_set_eq_parametric {u v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    {x : EuclideanSpace ℝ (Fin 2) | ⟪rot90.toEuclideanLin v, x⟫_ℝ =
      ⟪rot90.toEuclideanLin v, u⟫_ℝ} = {x | ∃ t : ℝ, x = u + t • v} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  rw [inner_fin2, inner_fin2, rot90_toEuclideanLin_zero, rot90_toEuclideanLin_one]
  constructor
  · intro h
    have hcross : v 0 * (x 1 - u 1) - v 1 * (x 0 - u 0) = 0 := by linarith
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (fin2_ext hv0 h1)
      have hx0 : x 0 = u 0 := by
        rw [hv0, zero_mul, zero_sub, neg_eq_zero] at hcross
        linarith [(mul_eq_zero.mp hcross).resolve_left hv1]
      refine ⟨(x 1 - u 1) / v 1, fin2_ext (by simp [hv0, hx0]) ?_⟩
      simp [div_mul_cancel₀ _ hv1]
    · refine ⟨(x 0 - u 0) / v 0, fin2_ext (by simp [div_mul_cancel₀ _ hv0]) ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hv0]
      linarith
  · rintro ⟨t, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

private lemma normal_set_as_parametric {n : EuclideanSpace ℝ (Fin 2)} (hn0 : n ≠ 0) (b : ℝ) :
    let u : EuclideanSpace ℝ (Fin 2) := (b / (n 0 ^ 2 + n 1 ^ 2)) • n
    let v : EuclideanSpace ℝ (Fin 2) := rot90.toEuclideanLin n
    {x : EuclideanSpace ℝ (Fin 2) | ⟪n, x⟫_ℝ = b} = {x | ∃ t : ℝ, x = u + t • v} := by
  intro u v
  have hnsq : 0 < n 0 ^ 2 + n 1 ^ 2 := sum_sq_pos_of_ne_zero hn0
  have hv0 : v ≠ 0 := rot90_ne_zero hn0
  have hrotv : rot90.toEuclideanLin v = -n := fin2_ext (by simp [v]) (by simp [v])
  have hnu : ⟪n, u⟫_ℝ = b := by
    rw [inner_fin2]
    simp only [u, PiLp.smul_apply, smul_eq_mul]
    field_simp [hnsq.ne']
  rw [← normal_set_eq_parametric hv0]
  ext x
  simp only [Set.mem_ofPred_eq, hrotv, inner_neg_left, neg_inj, hnu]

private lemma nonempty_of_finrank_direction_eq_one
    {S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hdim : Module.finrank ℝ S.direction = 1) :
    (S : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧ S.direction ≠ ⊥ := by
  have hdir_ne : S.direction ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim; exact Nat.zero_ne_one hdim
  have hne : (S : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hempty
    have hSbot : S = ⊥ := (AffineSubspace.coe_eq_bot_iff S).mp hempty
    rw [hSbot, AffineSubspace.direction_bot] at hdir_ne
    exact hdir_ne rfl
  exact ⟨hne, hdir_ne⟩

/-- A subset of the plane is a line iff it has a parametric representation
$\{u + t v : t \in \mathbb{R}\}$ with $v \ne 0$. -/
theorem isLine_iff_parametric (L : Set (EuclideanSpace ℝ (Fin 2))) :
    IsLine L ↔ ∃ (u v : EuclideanSpace ℝ (Fin 2)), v ≠ 0 ∧ L = {x | ∃ t : ℝ, x = u + t • v} := by
  rw [isLine_iff]
  constructor
  · rintro ⟨S, hdim, rfl⟩
    obtain ⟨⟨u, hu⟩, hdir_ne⟩ := nonempty_of_finrank_direction_eq_one hdim
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne
    have hspan_eq : Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))) = S.direction := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact (Submodule.span_singleton_le_iff_mem v S.direction).mpr hv_mem
      · rw [finrank_span_singleton hv0, hdim]
    refine ⟨u, v, hv0, ?_⟩
    rw [← lineSubspace_carrier u v]
    exact congr_arg SetLike.coe (by rw [hspan_eq, AffineSubspace.mk'_eq hu])
  · rintro ⟨u, v, hv0, rfl⟩
    refine ⟨AffineSubspace.mk' u (Submodule.span ℝ ({v} : Set _)), ?_, lineSubspace_carrier u v⟩
    rw [AffineSubspace.direction_mk', finrank_span_singleton hv0]

/-- A subset of the plane is a line iff it is defined by a nonzero linear equation
$\langle n, x \rangle = b$. -/
theorem isLine_iff_normal (L : Set (EuclideanSpace ℝ (Fin 2))) :
    IsLine L ↔ ∃ (n : EuclideanSpace ℝ (Fin 2)) (b : ℝ), n ≠ 0 ∧ L = {x | ⟪n, x⟫_ℝ = b} := by
  rw [isLine_iff_parametric]
  constructor
  · rintro ⟨u, v, hv0, rfl⟩
    exact ⟨rot90.toEuclideanLin v, ⟪rot90.toEuclideanLin v, u⟫_ℝ, rot90_ne_zero hv0,
      (normal_set_eq_parametric hv0).symm⟩
  · rintro ⟨n, b, hn0, rfl⟩
    exact ⟨(b / (n 0 ^ 2 + n 1 ^ 2)) • n, rot90.toEuclideanLin n, rot90_ne_zero hn0,
      normal_set_as_parametric hn0 b⟩

/-- The affine span of two distinct points in the plane is a line. -/
theorem isLine_affineSpan_pair {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    IsLine (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [isLine_iff_parametric]
  refine ⟨p, q - p, sub_ne_zero.mpr hpq.symm, ?_⟩
  ext x
  simp only [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq, AffineMap.lineMap_apply,
    vsub_eq_sub, vadd_eq_add, Set.mem_ofPred_eq]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by rw [← ht, add_comm]⟩, fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht, add_comm]⟩⟩

/-- Two subsets of the plane are parallel lines iff they admit parametric representations with the
same nonzero direction vector. -/
theorem areParallelLines_iff_parametric (L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    AreParallelLines L₁ L₂ ↔
      ∃ (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)), v ≠ 0 ∧
        L₁ = {x | ∃ t : ℝ, x = u₁ + t • v} ∧ L₂ = {x | ∃ t : ℝ, x = u₂ + t • v} := by
  rw [areParallelLines_iff]
  constructor
  · rintro ⟨S₁, S₂, hdim₁, hdim₂, rfl, rfl, hpar⟩
    obtain ⟨⟨u₁, hu₁⟩, hdir_ne⟩ := nonempty_of_finrank_direction_eq_one hdim₁
    obtain ⟨⟨u₂, hu₂⟩, _⟩ := nonempty_of_finrank_direction_eq_one hdim₂
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne
    have hspan₁ : Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))) = S₁.direction := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact (Submodule.span_singleton_le_iff_mem v S₁.direction).mpr hv_mem
      · rw [finrank_span_singleton hv0, hdim₁]
    have hspan₂ : Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))) = S₂.direction :=
      hspan₁.trans hpar.direction_eq
    refine ⟨u₁, u₂, v, hv0, ?_, ?_⟩
    · rw [← lineSubspace_carrier u₁ v]
      exact congr_arg SetLike.coe (by rw [hspan₁, AffineSubspace.mk'_eq hu₁])
    · rw [← lineSubspace_carrier u₂ v]
      exact congr_arg SetLike.coe (by rw [hspan₂, AffineSubspace.mk'_eq hu₂])
  · rintro ⟨u₁, u₂, v, hv0, rfl, rfl⟩
    refine ⟨AffineSubspace.mk' u₁ (Submodule.span ℝ {v}),
      AffineSubspace.mk' u₂ (Submodule.span ℝ {v}), ?_, ?_,
      lineSubspace_carrier u₁ v, lineSubspace_carrier u₂ v, ?_⟩
    · rw [AffineSubspace.direction_mk', finrank_span_singleton hv0]
    · rw [AffineSubspace.direction_mk', finrank_span_singleton hv0]
    · rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
      refine ⟨by simp, ?_⟩
      have h1 : AffineSubspace.mk' u₁ (Submodule.span ℝ ({v} : Set _)) ≠ ⊥ :=
        (AffineSubspace.nonempty_iff_ne_bot _).mp ⟨u₁, AffineSubspace.self_mem_mk' _ _⟩
      have h2 : AffineSubspace.mk' u₂ (Submodule.span ℝ ({v} : Set _)) ≠ ⊥ :=
        (AffineSubspace.nonempty_iff_ne_bot _).mp ⟨u₂, AffineSubspace.self_mem_mk' _ _⟩
      simp [h1, h2]

/-- Two subsets of the plane are parallel lines iff they are defined by linear equations with the
same nonzero normal vector. -/
theorem areParallelLines_iff_normal (L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    AreParallelLines L₁ L₂ ↔
      ∃ (n : EuclideanSpace ℝ (Fin 2)) (b₁ b₂ : ℝ), n ≠ 0 ∧
        L₁ = {x | ⟪n, x⟫_ℝ = b₁} ∧ L₂ = {x | ⟪n, x⟫_ℝ = b₂} := by
  rw [areParallelLines_iff_parametric]
  constructor
  · rintro ⟨u₁, u₂, v, hv0, rfl, rfl⟩
    exact ⟨rot90.toEuclideanLin v, ⟪rot90.toEuclideanLin v, u₁⟫_ℝ,
      ⟪rot90.toEuclideanLin v, u₂⟫_ℝ, rot90_ne_zero hv0,
      (normal_set_eq_parametric hv0).symm, (normal_set_eq_parametric hv0).symm⟩
  · rintro ⟨n, b₁, b₂, hn0, rfl, rfl⟩
    exact ⟨(b₁ / (n 0 ^ 2 + n 1 ^ 2)) • n, (b₂ / (n 0 ^ 2 + n 1 ^ 2)) • n,
      rot90.toEuclideanLin n, rot90_ne_zero hn0,
      normal_set_as_parametric hn0 b₁, normal_set_as_parametric hn0 b₂⟩

/-- Two parametrically represented lines are parallel iff their direction vectors are scalar
multiples of each other. -/
theorem areParallelLines_of_parametric {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    AreParallelLines {x | ∃ t : ℝ, x = u₁ + t • v₁} {x | ∃ t : ℝ, x = u₂ + t • v₂} ↔
      AreMultiples v₁ v₂ := by
  rw [areParallelLines_iff_parametric, areMultiples_iff]
  constructor
  · rintro ⟨w₁, w₂, v, _, hL₁, hL₂⟩
    have hmem : ∀ (u d w : EuclideanSpace ℝ (Fin 2)),
        ({x | ∃ t : ℝ, x = u + t • d} : Set _) = {x | ∃ t : ℝ, x = w + t • v} →
        ∃ c : ℝ, d = c • v := by
      intro u d w hL
      have h0 : u ∈ ({x | ∃ t : ℝ, x = w + t • v} : Set _) := hL ▸ ⟨0, by simp⟩
      have h1 : u + d ∈ ({x | ∃ t : ℝ, x = w + t • v} : Set _) := hL ▸ ⟨1, by simp⟩
      rcases h0 with ⟨t₀, ht₀⟩; rcases h1 with ⟨t₁, ht₁⟩
      refine ⟨t₁ - t₀, ?_⟩
      rw [sub_smul]
      have : u + d - u = (w + t₁ • v) - (w + t₀ • v) := by rw [ht₁, ht₀]
      simpa using this
    obtain ⟨c₁, hc₁⟩ := hmem u₁ v₁ w₁ hL₁
    obtain ⟨c₂, hc₂⟩ := hmem u₂ v₂ w₂ hL₂
    have hc₂0 : c₂ ≠ 0 := fun h0 ↦ hv₂ (by simp [hc₂, h0])
    exact Or.inl ⟨c₁ / c₂, by rw [hc₁, hc₂, smul_smul, div_mul_cancel₀ _ hc₂0]⟩
  · have hscale : ∀ (u w : EuclideanSpace ℝ (Fin 2)) (r : ℝ), r ≠ 0 →
        ({x | ∃ t : ℝ, x = u + t • (r • w)} : Set _) = {x | ∃ t : ℝ, x = u + t • w} := by
      intro u w r hr
      ext x
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨t * r, by rw [ht, mul_smul]⟩,
        fun ⟨t, ht⟩ ↦ ⟨t / r, by rw [ht, smul_smul, div_mul_cancel₀ _ hr]⟩⟩
    rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · exact ⟨u₁, u₂, v₂, hv₂, hscale u₁ v₂ r (fun h0 ↦ hv₁ (by simp [h0])), rfl⟩
    · exact ⟨u₁, u₂, v₁, hv₁, rfl, hscale u₂ v₁ r (fun h0 ↦ hv₂ (by simp [h0]))⟩

/-- Every line is parallel to itself. -/
theorem areParallelLines_refl {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : IsLine L) :
    AreParallelLines L L := by
  rw [isLine_iff] at hL; rw [areParallelLines_iff]
  obtain ⟨S, hdim, rfl⟩ := hL
  exact ⟨S, S, hdim, hdim, rfl, rfl, AffineSubspace.Parallel.refl S⟩

/-- Parallelism of lines is symmetric. -/
theorem areParallelLines_symm {L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (h : AreParallelLines L₁ L₂) : AreParallelLines L₂ L₁ := by
  rw [areParallelLines_iff] at h ⊢
  obtain ⟨S₁, S₂, h₁, h₂, rfl, rfl, hpar⟩ := h
  exact ⟨S₂, S₁, h₂, h₁, rfl, rfl, hpar.symm⟩

/-- Parallelism of lines is transitive. -/
theorem areParallelLines_trans {L₁ L₂ L₃ : Set (EuclideanSpace ℝ (Fin 2))}
    (h₁₂ : AreParallelLines L₁ L₂) (h₂₃ : AreParallelLines L₂ L₃) :
    AreParallelLines L₁ L₃ := by
  rw [areParallelLines_iff] at h₁₂ h₂₃ ⊢
  obtain ⟨S₁, S₂, h₁, h₂, rfl, hL₂, hpar₁₂⟩ := h₁₂
  obtain ⟨S₂', S₃, _, h₃, hL₂', rfl, hpar₂₃⟩ := h₂₃
  have hS₂ : S₂ = S₂' := SetLike.coe_injective (hL₂.trans hL₂'.symm)
  subst hS₂
  exact ⟨S₁, S₃, h₁, h₃, rfl, rfl, hpar₁₂.trans hpar₂₃⟩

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

/-- Invertible affine transformations preserve lines. -/
theorem isLine_image_affineEquiv_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (L : Set (EuclideanSpace ℝ (Fin 2))) :
    IsLine (φ '' L) ↔ IsLine L := by
  have fwd : ∀ (ψ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (M : Set _),
      IsLine M → IsLine (ψ '' M) := fun ψ M hM ↦ by
    rw [isLine_iff_parametric] at hM ⊢
    obtain ⟨u, v, hv0, rfl⟩ := hM
    exact ⟨ψ u, ψ.linear v, by simp [hv0], image_parametric_affineEquiv ψ u v⟩
  exact ⟨fun h ↦ by simpa [Set.image_image] using fwd φ.symm (φ '' L) h, fwd φ L⟩

/-- Invertible affine transformations preserve parallel pairs of lines. -/
theorem areParallelLines_image_affineEquiv_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    AreParallelLines (φ '' L₁) (φ '' L₂) ↔ AreParallelLines L₁ L₂ := by
  have fwd : ∀ (ψ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (M₁ M₂ : Set _),
      AreParallelLines M₁ M₂ → AreParallelLines (ψ '' M₁) (ψ '' M₂) := fun ψ M₁ M₂ h ↦ by
    rw [areParallelLines_iff_parametric] at h ⊢
    obtain ⟨u₁, u₂, v, hv0, rfl, rfl⟩ := h
    exact ⟨ψ u₁, ψ u₂, ψ.linear v, by simp [hv0],
      image_parametric_affineEquiv ψ u₁ v, image_parametric_affineEquiv ψ u₂ v⟩
  exact ⟨fun h ↦ by simpa [Set.image_image] using fwd φ.symm (φ '' L₁) (φ '' L₂) h, fwd φ L₁ L₂⟩

/-- Two parallel lines sharing a common point are equal. -/
theorem eq_of_areParallelLines_of_mem {L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hpar : AreParallelLines L₁ L₂)
    (hp₁ : p ∈ L₁) (hp₂ : p ∈ L₂) : L₁ = L₂ := by
  rw [areParallelLines_iff_normal] at hpar
  obtain ⟨n, b₁, b₂, _, rfl, rfl⟩ := hpar
  simp only [Set.mem_ofPred_eq] at hp₁ hp₂
  rw [← hp₁, hp₂]

/-! ### Section 3: Gradient, Hessian, Lemma 2.3, Lemma 2.4, and Corollary 2.5 -/

/-- The gradient of the planar quadratic form $f(x) = x^\top A x + v^\top x + s$ (for symmetric
$A$) at $x$ is $2 A x + v$. -/
theorem hasGradientAt_quadEval {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (v : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (quadEval A v s) ((2 : ℝ) • A.toEuclideanLin x + v) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := HasFDerivAt.inner (𝕜 := ℝ) (hasFDerivAt_id x)
    (A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt (x := x))
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, y⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v).hasFDerivAt
  have hsum := (h1.add h2).add (hasFDerivAt_const s x)
  have hfun : (((fun t ↦ ⟪id t, A.toEuclideanLin.toContinuousLinearMap t⟫_ℝ) +
      fun y ↦ ⟪v, y⟫_ℝ) + fun _ ↦ s) = quadEval A v s :=
    funext fun y ↦ (quadEval_def A v s y).symm
  rw [hfun] at hsum
  convert hsum using 1
  ext h
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap',
    InnerProductSpace.toDual_apply_apply, fderivInnerCLM_apply, add_zero, id_eq]
  rw [inner_add_left, inner_smul_left, inner_toEuclideanLin_symm hA x h, real_inner_comm h]
  simp [two_mul]

/-- Explicit formula for the gradient of `quadEval A v s` when $A$ is symmetric. -/
theorem gradient_quadEval {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (v : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (quadEval A v s) x = (2 : ℝ) • A.toEuclideanLin x + v :=
  (hasGradientAt_quadEval hA v s x).gradient

/-- The Fréchet derivative (Hessian) of `gradient (quadEval A v s)` is $2 A$. -/
theorem fderiv_gradient_quadEval {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (v : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (gradient (quadEval A v s)) x =
      ((2 : ℝ) • A).toEuclideanLin.toContinuousLinearMap := by
  let L := ((2 : ℝ) • A).toEuclideanLin.toContinuousLinearMap
  have hgrad : gradient (quadEval A v s) = (⇑L + fun _ ↦ v) :=
    funext fun y ↦ by
      rw [gradient_quadEval hA v s y]
      simp [L, map_smul]
  rw [hgrad]
  have hf : HasFDerivAt (⇑L + fun _ ↦ v) (L + 0) x :=
    (L.hasFDerivAt (x := x)).add (hasFDerivAt_const v x)
  rw [add_zero] at hf
  exact hf.fderiv

/-- **Lemma 2.3**: If $A$ is a symmetric $2 \times 2$ matrix and $u, v, w \in \mathbb{R}^2$ are
three vectors no two of which are scalar multiples of each other with
$u^\top A u = v^\top A v = w^\top A w = 0$, then $A = 0$. -/
theorem matrix_eq_zero_of_three_vectors {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    {u v w : EuclideanSpace ℝ (Fin 2)}
    (huv : ¬ AreMultiples u v) (hvw : ¬ AreMultiples v w) (huw : ¬ AreMultiples u w)
    (hu : ⟪u, A.toEuclideanLin u⟫_ℝ = 0)
    (hv : ⟪v, A.toEuclideanLin v⟫_ℝ = 0)
    (hw : ⟪w, A.toEuclideanLin w⟫_ℝ = 0) : A = 0 := by
  have hdet : u 0 * v 1 - u 1 * v 0 ≠ 0 := cross_ne_zero_of_not_areMultiples huv
  have hcomb : ∀ x : EuclideanSpace ℝ (Fin 2),
      x = ((x 0 * v 1 - x 1 * v 0) / (u 0 * v 1 - u 1 * v 0)) • u +
          ((u 0 * x 1 - u 1 * x 0) / (u 0 * v 1 - u 1 * v 0)) • v := fun x ↦
    fin2_ext
      (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]; ring)
      (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]; ring)
  set α : ℝ := (w 0 * v 1 - w 1 * v 0) / (u 0 * v 1 - u 1 * v 0)
  set β : ℝ := (u 0 * w 1 - u 1 * w 0) / (u 0 * v 1 - u 1 * v 0)
  have hw_eq : w = α • u + β • v := hcomb w
  have hα : α ≠ 0 := fun h0 ↦ hvw (areMultiples_iff.mpr (Or.inr ⟨β, by simpa [h0] using hw_eq⟩))
  have hβ : β ≠ 0 := fun h0 ↦ huw (areMultiples_iff.mpr (Or.inr ⟨α, by simpa [h0] using hw_eq⟩))
  have hquad_lin : ∀ a b : ℝ,
      ⟪a • u + b • v, A.toEuclideanLin (a • u + b • v)⟫_ℝ =
        2 * a * b * ⟪u, A.toEuclideanLin v⟫_ℝ := fun a b ↦ by
    rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_toEuclideanLin_symm hA v u, hu, hv]
    simp only [conj_trivial]
    ring
  have huv_A : ⟪u, A.toEuclideanLin v⟫_ℝ = 0 := by
    have hcalc := hquad_lin α β
    rw [← hw_eq, hw] at hcalc
    exact (mul_eq_zero.mp hcalc.symm).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hα) hβ)
  have hall : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪x, A.toEuclideanLin x⟫_ℝ = 0 := fun x ↦ by
    rw [hcomb x, hquad_lin, huv_A, mul_zero]
  have h00 : A 0 0 = 0 := by
    have h := hall !₂[1, 0]; rw [quadForm_fin2] at h; simpa using h
  have h11 : A 1 1 = 0 := by
    have h := hall !₂[0, 1]; rw [quadForm_fin2] at h; simpa using h
  have h10 : A 1 0 = A 0 1 := symm_entry hA
  have h01 : A 0 1 = 0 := by
    have := hall !₂[1, 1]
    rw [quadForm_fin2, h00, h11, h10] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
      zero_add, add_zero] at this
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

private lemma quadEval_shift {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (v : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (c x : EuclideanSpace ℝ (Fin 2)) :
    quadEval A v s x =
      ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ +
        ⟪gradient (quadEval A v s) c, x - c⟫_ℝ + quadEval A v s c := by
  have h10 := symm_entry hA
  rw [quadEval_apply, quadEval_apply, quadForm_fin2, gradient_quadEval hA, inner_fin2, h10]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    toEuclideanLin_apply_zero, toEuclideanLin_apply_one, h10]
  ring

private lemma quadEval_reflect {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (v : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (c x : EuclideanSpace ℝ (Fin 2)) :
    quadEval A v s ((2 : ℝ) • c - x) =
      quadEval A v s x - 2 * ⟪gradient (quadEval A v s) c, x - c⟫_ℝ := by
  have h1 := quadEval_shift hA v s c ((2 : ℝ) • c - x)
  have h2 := quadEval_shift hA v s c x
  have hsub : (2 : ℝ) • c - x - c = -(x - c) :=
    fin2_ext (by simp; ring) (by simp; ring)
  rw [hsub, map_neg, inner_neg_left, inner_neg_right, neg_neg, inner_neg_right] at h1
  linarith

/-- **Lemma 2.4**: A point $c \in \mathbb{R}^2$ is a center of a nonempty conic
$H = \{x : f(x) = 0\}$ (with $A$ symmetric and nonzero) iff $\nabla f(c) = 0$. -/
theorem isCenter_iff_gradient_eq_zero {H : Set (EuclideanSpace ℝ (Fin 2))}
    {A : Matrix (Fin 2) (Fin 2) ℝ} {v : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hne : H.Nonempty) (hA : A.IsSymm) (hA0 : A ≠ 0)
    (hH : H = {x | quadEval A v s x = 0}) (c : EuclideanSpace ℝ (Fin 2)) :
    IsCenter H c ↔ gradient (quadEval A v s) c = 0 := by
  constructor
  · intro hc
    by_contra hn0
    set n : EuclideanSpace ℝ (Fin 2) := gradient (quadEval A v s) c
    have horth : ∀ x ∈ H, ⟪n, x - c⟫_ℝ = 0 := fun x hx ↦ by
      have hx' := (isCenter_iff.mp hc) x hx
      rw [hH] at hx hx'
      simp only [Set.mem_ofPred_eq] at hx hx'
      have href := quadEval_reflect hA v s c x
      rw [hx, hx'] at href
      linarith
    obtain ⟨y₀, hy₀⟩ := hne
    have hy₁ : (2 : ℝ) • c - y₀ ∈ H := (isCenter_iff.mp hc) y₀ hy₀
    have hgrad_sum : gradient (quadEval A v s) y₀ +
        gradient (quadEval A v s) ((2 : ℝ) • c - y₀) = (2 : ℝ) • n := by
      simp only [n, gradient_quadEval hA]
      exact fin2_ext
        (by simp [toEuclideanLin_apply_zero]; ring)
        (by simp [toEuclideanLin_apply_one]; ring)
    have hex_y : ∃ y ∈ H, gradient (quadEval A v s) y ≠ 0 := by
      by_cases hg0 : gradient (quadEval A v s) y₀ = 0
      · refine ⟨(2 : ℝ) • c - y₀, hy₁, fun hg1 ↦ ?_⟩
        rw [hg0, hg1, add_zero] at hgrad_sum
        exact hn0 ((smul_eq_zero.mp hgrad_sum.symm).resolve_left two_ne_zero)
      · exact ⟨y₀, hy₀, hg0⟩
    obtain ⟨y, hyH, hδ0⟩ := hex_y
    set δ : EuclideanSpace ℝ (Fin 2) := gradient (quadEval A v s) y
    have hδsq : 0 < δ 0 ^ 2 + δ 1 ^ 2 := sum_sq_pos_of_ne_zero hδ0
    let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun k ↦ δ + k • rot90.toEuclideanLin δ
    have hw_inner_δ : ∀ k : ℝ, ⟪δ, w k⟫_ℝ = δ 0 ^ 2 + δ 1 ^ 2 := fun k ↦ by
      rw [inner_fin2]
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        rot90_toEuclideanLin_zero, rot90_toEuclideanLin_one]
      ring
    have hw_not_mult : ∀ j k : ℝ, j ≠ k → ¬ AreMultiples (w j) (w k) := fun j k hjk hmult ↦ by
      have hcross : (w j) 0 * (w k) 1 - (w j) 1 * (w k) 0 =
          (k - j) * (δ 0 ^ 2 + δ 1 ^ 2) := by
        simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          rot90_toEuclideanLin_zero, rot90_toEuclideanLin_one]
        ring
      have hzero : (w j) 0 * (w k) 1 - (w j) 1 * (w k) 0 = 0 := by
        rcases areMultiples_iff.mp hmult with ⟨r, hr⟩ | ⟨r, hr⟩ <;> (rw [hr]; simp; ring)
      rw [hcross] at hzero
      exact (mul_ne_zero (sub_ne_zero.mpr hjk.symm) hδsq.ne') hzero
    set p : ℝ := ⟪n, δ⟫_ℝ
    set q : ℝ := ⟪n, rot90.toEuclideanLin δ⟫_ℝ
    have hpq_ne : p ≠ 0 ∨ q ≠ 0 := by
      have hid : p ^ 2 + q ^ 2 = (n 0 ^ 2 + n 1 ^ 2) * (δ 0 ^ 2 + δ 1 ^ 2) := by
        simp only [p, q, inner_fin2, rot90_toEuclideanLin_zero, rot90_toEuclideanLin_one]; ring
      by_contra h
      push Not at h
      have h0 : (n 0 ^ 2 + n 1 ^ 2) * (δ 0 ^ 2 + δ 1 ^ 2) = 0 := by
        rw [← hid, h.1, h.2]; ring
      exact (mul_pos (sum_sq_pos_of_ne_zero hn0) hδsq).ne' h0
    have hw_inner_n : ∀ k : ℝ, ⟪n, w k⟫_ℝ = p + k * q := fun k ↦ by
      simp only [w, p, q, inner_add_right, inner_smul_right]
    have huniq_zero : ∀ j k : ℝ, j ≠ k → p + j * q = 0 → p + k * q ≠ 0 := fun j k hjk hj hk ↦ by
      have hq0 : q = 0 := (mul_eq_zero.mp (by linarith : (k - j) * q = 0)).resolve_left
        (sub_ne_zero.mpr hjk.symm)
      have hp0 : p = 0 := by rw [hq0, mul_zero, add_zero] at hj; exact hj
      rcases hpq_ne with h | h <;> contradiction
    have hex_triple : ∃ k₁ k₂ k₃ : ℝ, k₁ ≠ k₂ ∧ k₂ ≠ k₃ ∧ k₁ ≠ k₃ ∧
        ⟪n, w k₁⟫_ℝ ≠ 0 ∧ ⟪n, w k₂⟫_ℝ ≠ 0 ∧ ⟪n, w k₃⟫_ℝ ≠ 0 := by
      by_cases h0 : p + 0 * q = 0
      · exact ⟨1, 2, 3, by norm_num, by norm_num, by norm_num,
          by rw [hw_inner_n]; exact huniq_zero 0 1 (by norm_num) h0,
          by rw [hw_inner_n]; exact huniq_zero 0 2 (by norm_num) h0,
          by rw [hw_inner_n]; exact huniq_zero 0 3 (by norm_num) h0⟩
      · by_cases h1 : p + 1 * q = 0
        · exact ⟨0, 2, 3, by norm_num, by norm_num, by norm_num,
            by rw [hw_inner_n]; exact h0,
            by rw [hw_inner_n]; exact huniq_zero 1 2 (by norm_num) h1,
            by rw [hw_inner_n]; exact huniq_zero 1 3 (by norm_num) h1⟩
        · by_cases h2 : p + 2 * q = 0
          · exact ⟨0, 1, 3, by norm_num, by norm_num, by norm_num,
              by rw [hw_inner_n]; exact h0, by rw [hw_inner_n]; exact h1,
              by rw [hw_inner_n]; exact huniq_zero 2 3 (by norm_num) h2⟩
          · exact ⟨0, 1, 2, by norm_num, by norm_num, by norm_num,
              by rw [hw_inner_n]; exact h0, by rw [hw_inner_n]; exact h1,
              by rw [hw_inner_n]; exact h2⟩
    obtain ⟨k₁, k₂, k₃, h12, h23, h13, hn1, hn2, hn3⟩ := hex_triple
    have hex_w : ∃ k : ℝ, ⟪n, w k⟫_ℝ ≠ 0 ∧ ⟪w k, A.toEuclideanLin (w k)⟫_ℝ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hA0 (matrix_eq_zero_of_three_vectors hA
        (hw_not_mult k₁ k₂ h12) (hw_not_mult k₂ k₃ h23) (hw_not_mult k₁ k₃ h13)
        (hall k₁ hn1) (hall k₂ hn2) (hall k₃ hn3))
    obtain ⟨k, hnk, hwkA⟩ := hex_w
    let t : ℝ := -⟪δ, w k⟫_ℝ / ⟪w k, A.toEuclideanLin (w k)⟫_ℝ
    have ht0 : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by rw [hw_inner_δ]; exact hδsq.ne')) hwkA
    have hy_zero : quadEval A v s y = 0 := by
      rw [hH] at hyH; exact hyH
    have hmem : y + t • w k ∈ H := by
      rw [hH]
      simp only [Set.mem_ofPred_eq]
      have hsh := quadEval_shift hA v s y (y + t • w k)
      rw [add_sub_cancel_left, hy_zero, add_zero, map_smul, inner_smul_left, inner_smul_right,
        inner_smul_right] at hsh
      simp only [conj_trivial] at hsh
      rw [hsh]
      simp only [t, δ]
      field_simp [hwkA]
      ring
    have hperp := horth (y + t • w k) hmem
    have hdecomp : y + t • w k - c = (y - c) + t • w k :=
      fin2_ext (by simp; ring) (by simp; ring)
    rw [hdecomp, inner_add_right, inner_smul_right, horth y hyH, zero_add] at hperp
    exact (mul_ne_zero ht0 hnk) hperp
  · intro hgrad
    rw [isCenter_iff]
    intro x hx
    rw [hH] at hx ⊢
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [quadEval_reflect hA v s c x, hgrad, inner_zero_left, mul_zero, sub_zero, hx]

/-- **Corollary 2.5**: If the Hessian $2 A$ of a nonempty conic $H = \{x : f(x) = 0\}$ is
nonsingular, then $H$ has a unique center. -/
theorem existsUnique_isCenter_of_det_hessian_ne_zero {H : Set (EuclideanSpace ℝ (Fin 2))}
    {A : Matrix (Fin 2) (Fin 2) ℝ} {v : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hne : H.Nonempty) (hA : A.IsSymm) (hdet : ((2 : ℝ) • A).det ≠ 0)
    (hH : H = {x | quadEval A v s x = 0}) : ∃! c, IsCenter H c := by
  have hdetA : A.det ≠ 0 := fun h0 ↦ hdet (by rw [Matrix.det_smul, Fintype.card_fin, h0, mul_zero])
  have hA0 : A ≠ 0 := fun h0 ↦ hdetA (by rw [h0, Matrix.det_zero])
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdetA
  let c : EuclideanSpace ℝ (Fin 2) := (-(1 / 2 : ℝ)) • A⁻¹.toEuclideanLin v
  refine ⟨c, ?_, ?_⟩
  · change IsCenter H c
    rw [isCenter_iff_gradient_eq_zero hne hA hA0 hH, gradient_quadEval hA]
    simp only [c, map_smul, ← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv A hAu,
      toEuclideanLin_one_apply, smul_smul]
    exact fin2_ext (by simp) (by simp)
  · intro c' hc'
    rw [isCenter_iff_gradient_eq_zero hne hA hA0 hH, gradient_quadEval hA] at hc'
    have hAc' : A.toEuclideanLin c' = (-(1 / 2 : ℝ)) • v := by
      have h2 : (2 : ℝ) • A.toEuclideanLin c' = -v := eq_neg_of_add_eq_zero_left hc'
      calc A.toEuclideanLin c' = (1 / 2 : ℝ) • ((2 : ℝ) • A.toEuclideanLin c') := by
            rw [smul_smul]; norm_num
        _ = (1 / 2 : ℝ) • (-v) := by rw [h2]
        _ = (-(1 / 2 : ℝ)) • v := by rw [smul_neg, neg_smul]
    calc c' = (A⁻¹ * A).toEuclideanLin c' := by
          rw [Matrix.nonsing_inv_mul A hAu, toEuclideanLin_one_apply]
      _ = A⁻¹.toEuclideanLin (A.toEuclideanLin c') := toEuclideanLin_mul_apply _ _ _
      _ = c := by rw [hAc', map_smul]

/-- For a nonempty centered quadratic curve $\{x : (x - c)^\top B (x - c) = 1\}$ with symmetric
nonsingular $B$, $c$ is its unique center. -/
theorem isCenter_of_centered_quadForm {H : Set (EuclideanSpace ℝ (Fin 2))}
    {c : EuclideanSpace ℝ (Fin 2)} {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hne : H.Nonempty) (hB : B.IsSymm) (hdet : B.det ≠ 0)
    (hH : H = {x | ⟪x - c, B.toEuclideanLin (x - c)⟫_ℝ = 1}) :
    IsCenter H c ∧ ∀ c', IsCenter H c' → c' = c := by
  let v : EuclideanSpace ℝ (Fin 2) := (-2 : ℝ) • B.toEuclideanLin c
  let s : ℝ := ⟪c, B.toEuclideanLin c⟫_ℝ - 1
  have hB0 : B ≠ 0 := fun h0 ↦ hdet (by rw [h0, Matrix.det_zero])
  have h10 := symm_entry hB
  have hH' : H = {x | quadEval B v s x = 0} := by
    rw [hH]
    ext x
    simp only [Set.mem_ofPred_eq]
    have heq : quadEval B v s x = ⟪x - c, B.toEuclideanLin (x - c)⟫_ℝ - 1 := by
      rw [quadEval_apply, quadForm_fin2, h10]
      simp only [v, s, quadForm_fin2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        toEuclideanLin_apply_zero, toEuclideanLin_apply_one, h10]
      ring
    rw [heq, sub_eq_zero]
  have hdet2 : ((2 : ℝ) • B).det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (by norm_num) hdet
  have hgc : gradient (quadEval B v s) c = 0 := by
    rw [gradient_quadEval hB]
    exact fin2_ext (by simp [v]) (by simp [v])
  have hc : IsCenter H c := (isCenter_iff_gradient_eq_zero hne hB hB0 hH' c).mpr hgc
  obtain ⟨c₀, _, huniq⟩ := existsUnique_isCenter_of_det_hessian_ne_zero hne hB hdet2 hH'
  exact ⟨hc, fun c' hc' ↦ (huniq c' hc').trans (huniq c hc).symm⟩

/-! ### Section 4: Affine Invariance, Conic Classifications, and Corollary 2.6 -/

/-- Invertible affine transformations preserve centers. -/
theorem isCenter_image_affineEquiv_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (U : Set (EuclideanSpace ℝ (Fin 2))) (c : EuclideanSpace ℝ (Fin 2)) :
    IsCenter (φ '' U) (φ c) ↔ IsCenter U c := by
  have href : ∀ x : EuclideanSpace ℝ (Fin 2), φ ((2 : ℝ) • c - x) = (2 : ℝ) • φ c - φ x := by
    intro x
    obtain ⟨A, b, _, hφ⟩ := affineEquiv_eq_matrix_add φ
    rw [hφ, hφ, hφ, map_sub, map_smul]
    exact fin2_ext (by simp; ring) (by simp; ring)
  rw [isCenter_iff, isCenter_iff]
  constructor
  · intro h x hx
    have hmem : (2 : ℝ) • φ c - φ x ∈ φ '' U := h (φ x) ⟨x, hx, rfl⟩
    rw [← href x] at hmem
    rcases hmem with ⟨y, hy, hyx⟩
    exact (φ.injective hyx) ▸ hy
  · rintro h y ⟨x, hx, rfl⟩
    rw [← href x]
    exact ⟨(2 : ℝ) • c - x, h x hx, rfl⟩

private lemma isConic_image_affineEquiv
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    {H : Set (EuclideanSpace ℝ (Fin 2))} (hH : IsConic H) : IsConic (φ '' H) := by
  rw [isConic_iff] at hH ⊢
  obtain ⟨hne, A, v, s, hA, hA0, rfl⟩ := hH
  obtain ⟨M, b, hMdet, hφsymm⟩ := affineEquiv_eq_matrix_add φ.symm
  let A' : Matrix (Fin 2) (Fin 2) ℝ := Mᵀ * A * M
  let v' : EuclideanSpace ℝ (Fin 2) :=
    (2 : ℝ) • Mᵀ.toEuclideanLin (A.toEuclideanLin b) + Mᵀ.toEuclideanLin v
  let s' : ℝ := quadEval A v s b
  have hA'symm : A'.IsSymm := by
    change (Mᵀ * A * M)ᵀ = Mᵀ * A * M
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
      Matrix.mul_assoc]
  have hA'0 : A' ≠ 0 := fun h0 ↦ by
    have hMtu : IsUnit Mᵀ.det := by simpa [Matrix.det_transpose] using hMdet
    have h2 : (Mᵀ)⁻¹ * A' * M⁻¹ = A := by
      simp only [A']
      calc (Mᵀ)⁻¹ * (Mᵀ * A * M) * M⁻¹
          = ((Mᵀ)⁻¹ * Mᵀ) * A * (M * M⁻¹) := by simp [Matrix.mul_assoc]
        _ = A := by rw [Matrix.nonsing_inv_mul Mᵀ hMtu, Matrix.mul_nonsing_inv M hMdet]; simp
    exact hA0 (h2.symm.trans (by rw [h0, Matrix.mul_zero, Matrix.zero_mul]))
  refine ⟨hne.image φ, A', v', s', hA'symm, hA'0, ?_⟩
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  have hmem : (∃ x, quadEval A v s x = 0 ∧ φ x = y) ↔ quadEval A v s (φ.symm y) = 0 :=
    ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx, fun hy ↦ ⟨φ.symm y, hy, by simp⟩⟩
  rw [hmem, hφsymm y]
  have hquad : quadEval A v s (M.toEuclideanLin y + b) = quadEval A' v' s' y := by
    rw [quadEval_def, quadEval_def]
    simp only [A', v', s', quadEval_def, map_add, inner_add_left, inner_add_right,
      inner_smul_left, toEuclideanLin_mul_apply, conj_trivial]
    have hv_eq : ⟪v, M.toEuclideanLin y⟫_ℝ = ⟪Mᵀ.toEuclideanLin v, y⟫_ℝ := by
      rw [real_inner_comm (M.toEuclideanLin y) v, inner_toEuclideanLin_transpose M y v,
        real_inner_comm (Mᵀ.toEuclideanLin v) y]
    rw [inner_toEuclideanLin_transpose M y (A.toEuclideanLin (M.toEuclideanLin y)),
      inner_toEuclideanLin_transpose M y (A.toEuclideanLin b),
      inner_toEuclideanLin_symm hA b (M.toEuclideanLin y),
      inner_toEuclideanLin_transpose M y (A.toEuclideanLin b),
      real_inner_comm (Mᵀ.toEuclideanLin (A.toEuclideanLin b)) y, hv_eq]
    ring
  rw [hquad]

/-- Invertible affine transformations preserve conic sections. -/
theorem isConic_image_affineEquiv_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (H : Set (EuclideanSpace ℝ (Fin 2))) :
    IsConic (φ '' H) ↔ IsConic H :=
  ⟨fun h ↦ by simpa [Set.image_image] using isConic_image_affineEquiv φ.symm h,
    isConic_image_affineEquiv φ⟩

/-- Invertible affine transformations preserve ellipses. -/
theorem isEllipse_image_affineEquiv_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (H : Set (EuclideanSpace ℝ (Fin 2))) :
    IsEllipse (φ '' H) ↔ IsEllipse H := by
  rw [isEllipse_iff, isEllipse_iff]
  exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨ψ.trans φ.symm, by
      simpa [Set.image_image] using congr_arg (φ.symm '' ·) hψ⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨ψ.trans φ, by rw [hψ]; simp [Set.image_image]⟩⟩

/-- Invertible affine transformations preserve hyperbolas. -/
theorem isHyperbola_image_affineEquiv_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (H : Set (EuclideanSpace ℝ (Fin 2))) :
    IsHyperbola (φ '' H) ↔ IsHyperbola H := by
  rw [isHyperbola_iff, isHyperbola_iff]
  exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨ψ.trans φ.symm, by
      simpa [Set.image_image] using congr_arg (φ.symm '' ·) hψ⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨ψ.trans φ, by rw [hψ]; simp [Set.image_image]⟩⟩

/-- Invertible affine transformations preserve parabolas. -/
theorem isParabola_image_affineEquiv_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (H : Set (EuclideanSpace ℝ (Fin 2))) :
    IsParabola (φ '' H) ↔ IsParabola H := by
  rw [isParabola_iff, isParabola_iff]
  exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨ψ.trans φ.symm, by
      simpa [Set.image_image] using congr_arg (φ.symm '' ·) hψ⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨ψ.trans φ, by rw [hψ]; simp [Set.image_image]⟩⟩

/-- Every ellipse is a conic section. -/
theorem isEllipse_isConic {H : Set (EuclideanSpace ℝ (Fin 2))} (hH : IsEllipse H) :
    IsConic H := by
  obtain ⟨φ, rfl⟩ := isEllipse_iff.mp hH
  rw [isConic_image_affineEquiv_iff, isConic_iff]
  refine ⟨⟨!₂[1, 0], by simp⟩, 1, 0, -1, Matrix.isSymm_one, one_ne_zero, ?_⟩
  ext x
  simp only [mem_unitCircle_iff, Set.mem_ofPred_eq, quadEval_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), PiLp.zero_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every hyperbola is a conic section. -/
theorem isHyperbola_isConic {H : Set (EuclideanSpace ℝ (Fin 2))} (hH : IsHyperbola H) :
    IsConic H := by
  obtain ⟨φ, rfl⟩ := isHyperbola_iff.mp hH
  rw [isConic_image_affineEquiv_iff, isConic_iff]
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  have hJ0 : J ≠ 0 := fun h0 ↦ by have := congr_fun (congr_fun h0 0) 0; simp [J] at this
  refine ⟨⟨!₂[1, 0], by simp⟩, J, 0, -1, Matrix.isSymm_diagonal _, hJ0, ?_⟩
  ext x
  simp only [mem_unitHyperbola_iff, Set.mem_ofPred_eq, quadEval_apply, J,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), PiLp.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every parabola is a conic section. -/
theorem isParabola_isConic {H : Set (EuclideanSpace ℝ (Fin 2))} (hH : IsParabola H) :
    IsConic H := by
  obtain ⟨φ, rfl⟩ := isParabola_iff.mp hH
  rw [isConic_image_affineEquiv_iff, isConic_iff]
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  have hP0 : P ≠ 0 := fun h0 ↦ by have := congr_fun (congr_fun h0 0) 0; simp [P] at this
  refine ⟨⟨!₂[0, 0], by simp⟩, P, !₂[0, -1], 0, Matrix.isSymm_diagonal _, hP0, ?_⟩
  ext x
  simp only [mem_unitParabola_iff, Set.mem_ofPred_eq, quadEval_apply, P,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma posDef_fin2_iff {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.IsSymm) :
    B.PosDef ↔ 0 < B 0 0 ∧ 0 < B.det := by
  have h10 := symm_entry hB
  have hdet : B.det = B 0 0 * B 1 1 - B 0 1 ^ 2 := by rw [Matrix.det_fin_two, h10]; ring
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    have ha : 0 < B 0 0 := by
      have hne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by simpa using congr_fun h0 0
      have h := hpos hne
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linarith
    have hbd : 0 < B.det := by
      have hne : (![-B 0 1, B 0 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
        have := congr_fun h0 1; simp at this; linarith
      have h := hpos hne
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, h10] at h
      rw [hdet]; nlinarith
    exact ⟨ha, hbd⟩
  · rintro ⟨ha, hbd⟩
    refine ⟨by ext i j; simp only [Matrix.conjTranspose_apply, star_trivial]
               exact congr_fun (congr_fun hB.eq i) j, ?_⟩
    intro x hx
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
    rw [hdet] at hbd
    have hid : B 0 0 * (x 0 * (B 0 0 * x 0 + B 0 1 * x 1) +
        x 1 * (B 0 1 * x 0 + B 1 1 * x 1)) =
        (B 0 0 * x 0 + B 0 1 * x 1) ^ 2 + (B 0 0 * B 1 1 - B 0 1 ^ 2) * x 1 ^ 2 := by ring
    have hpos : 0 < (B 0 0 * x 0 + B 0 1 * x 1) ^ 2 +
        (B 0 0 * B 1 1 - B 0 1 ^ 2) * x 1 ^ 2 := by
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hx1])
        rw [hx1]
        nlinarith [sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx0)]
      · nlinarith [sq_nonneg (B 0 0 * x 0 + B 0 1 * x 1), sq_pos_of_ne_zero hx1]
    nlinarith

private lemma quadForm_pos_of_posDef {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.PosDef)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) : 0 < ⟪v, B.toEuclideanLin v⟫_ℝ := by
  have hne : (WithLp.ofLp v : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ hv (by ext i; exact congr_fun h0 i)
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hne
  have heq : ⟪v, B.toEuclideanLin v⟫_ℝ = star (WithLp.ofLp v) ⬝ᵥ B.mulVec (WithLp.ofLp v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [Matrix.toLpLin_apply, dotProduct_comm]
  linarith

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

/-- A planar subset is an ellipse iff it has the centered quadratic form
$\{x : (x - c)^\top B (x - c) = 1\}$ for a symmetric positive-definite matrix $B$. -/
theorem isEllipse_iff_exists_posDef (H : Set (EuclideanSpace ℝ (Fin 2))) :
    IsEllipse H ↔ ∃ (c : EuclideanSpace ℝ (Fin 2)) (B : Matrix (Fin 2) (Fin 2) ℝ),
      B.IsSymm ∧ B.PosDef ∧ H = {x | ⟪x - c, B.toEuclideanLin (x - c)⟫_ℝ = 1} := by
  rw [isEllipse_iff]
  constructor
  · rintro ⟨φ, rfl⟩
    obtain ⟨M, hMdet, hshift⟩ := affineEquiv_symm_shift φ
    let B : Matrix (Fin 2) (Fin 2) ℝ := Mᵀ * M
    have hBs : B.IsSymm := by
      change (Mᵀ * M)ᵀ = Mᵀ * M
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hBdet : 0 < B.det := by
      simp only [B, Matrix.det_mul, Matrix.det_transpose]
      exact mul_self_pos.mpr (isUnit_iff_ne_zero.mp hMdet)
    have hB00 : 0 < B 0 0 := by
      have h00 : B 0 0 = M 0 0 ^ 2 + M 1 0 ^ 2 := by
        simp [B, Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [h00]
      by_contra hle; push Not at hle
      have h0 : M 0 0 = 0 := by nlinarith
      have h1 : M 1 0 = 0 := by nlinarith
      exact isUnit_iff_ne_zero.mp hMdet (by rw [Matrix.det_fin_two, h0, h1]; ring)
    refine ⟨φ 0, B, hBs, (posDef_fin2_iff hBs).mpr ⟨hB00, hBdet⟩, ?_⟩
    ext x
    simp only [Set.mem_image, mem_unitCircle_iff, Set.mem_ofPred_eq]
    have hmem : (∃ y, y 0 ^ 2 + y 1 ^ 2 = 1 ∧ φ y = x) ↔
        (φ.symm x) 0 ^ 2 + (φ.symm x) 1 ^ 2 = 1 :=
      ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy, fun hx ↦ ⟨φ.symm x, hx, by simp⟩⟩
    rw [hmem, hshift x]
    have hnorm : (M.toEuclideanLin (x - φ 0)) 0 ^ 2 + (M.toEuclideanLin (x - φ 0)) 1 ^ 2 =
        ⟪x - φ 0, B.toEuclideanLin (x - φ 0)⟫_ℝ := by
      simp only [B, toEuclideanLin_mul_apply]
      rw [← inner_toEuclideanLin_transpose M (x - φ 0) (M.toEuclideanLin (x - φ 0)), inner_fin2]
      ring
    rw [hnorm]
  · rintro ⟨c, B, hBs, hBpd, rfl⟩
    obtain ⟨ha, hdet⟩ := (posDef_fin2_iff hBs).mp hBpd
    have h10 := symm_entry hBs
    have hdet' : 0 < B 0 0 * B 1 1 - B 0 1 ^ 2 := by rwa [Matrix.det_fin_two, h10, ← sq] at hdet
    let r : ℝ := Real.sqrt (B 0 0)
    let q : ℝ := Real.sqrt ((B 0 0 * B 1 1 - B 0 1 ^ 2) / B 0 0)
    have hr : 0 < r := Real.sqrt_pos.mpr ha
    have hq : 0 < q := Real.sqrt_pos.mpr (div_pos hdet' ha)
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![r, B 0 1 / r; 0, q]
    have hMdet : M.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have : r * q - B 0 1 / r * 0 = r * q := by ring
      rw [this]
      exact (mul_pos hr hq).ne'
    let ψ := affineEquiv_of_matrix_add M (-(M.toEuclideanLin c)) hMdet
    refine ⟨ψ.symm, ?_⟩
    ext x
    simp only [Set.mem_image, mem_unitCircle_iff, Set.mem_ofPred_eq]
    have hmem : (∃ y, y 0 ^ 2 + y 1 ^ 2 = 1 ∧ ψ.symm y = x) ↔ (ψ x) 0 ^ 2 + (ψ x) 1 ^ 2 = 1 :=
      ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy, fun hx ↦ ⟨ψ x, hx, by simp⟩⟩
    rw [hmem]
    have hψx : ψ x = M.toEuclideanLin (x - c) := by
      rw [affineEquiv_of_matrix_add_apply, map_sub, sub_eq_add_neg]
    rw [hψx, quadForm_fin2, h10, toEuclideanLin_apply_zero, toEuclideanLin_apply_one]
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add]
    have hrsq : r ^ 2 = B 0 0 := Real.sq_sqrt ha.le
    have hqsq : q ^ 2 = (B 0 0 * B 1 1 - B 0 1 ^ 2) / B 0 0 :=
      Real.sq_sqrt (div_pos hdet' ha).le
    have hid : (r * (x - c) 0 + B 0 1 / r * (x - c) 1) ^ 2 + (q * (x - c) 1) ^ 2 =
        B 0 0 * (x - c) 0 ^ 2 + (B 0 1 + B 0 1) * (x - c) 0 * (x - c) 1 +
          B 1 1 * (x - c) 1 ^ 2 := by
      have ha0 : B 0 0 ≠ 0 := ha.ne'; have hr0 : r ≠ 0 := hr.ne'
      calc (r * (x - c) 0 + B 0 1 / r * (x - c) 1) ^ 2 + (q * (x - c) 1) ^ 2
          = r ^ 2 * (x - c) 0 ^ 2 + 2 * B 0 1 * (x - c) 0 * (x - c) 1 +
              (B 0 1 ^ 2 / r ^ 2 + q ^ 2) * (x - c) 1 ^ 2 := by field_simp [hr0]; ring
        _ = _ := by rw [hrsq, hqsq]; field_simp [ha0]; ring
    rw [hid]

/-- A planar subset is a hyperbola iff it has the centered quadratic form
$\{x : (x - c)^\top B (x - c) = 1\}$ for a symmetric matrix $B$ with $\det B < 0$. -/
theorem isHyperbola_iff_exists_det_neg (H : Set (EuclideanSpace ℝ (Fin 2))) :
    IsHyperbola H ↔ ∃ (c : EuclideanSpace ℝ (Fin 2)) (B : Matrix (Fin 2) (Fin 2) ℝ),
      B.IsSymm ∧ B.det < 0 ∧ H = {x | ⟪x - c, B.toEuclideanLin (x - c)⟫_ℝ = 1} := by
  rw [isHyperbola_iff]
  constructor
  · rintro ⟨φ, rfl⟩
    obtain ⟨M, hMdet, hshift⟩ := affineEquiv_symm_shift φ
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Mᵀ * J * M
    have hBs : B.IsSymm := by
      change (Mᵀ * J * M)ᵀ = Mᵀ * J * M
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (Matrix.isSymm_diagonal _).eq, Matrix.mul_assoc]
    have hBdet : B.det < 0 := by
      have hJdet : J.det = -1 := by rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
      simp only [B, Matrix.det_mul, Matrix.det_transpose, hJdet]
      nlinarith [sq_pos_of_ne_zero (isUnit_iff_ne_zero.mp hMdet)]
    refine ⟨φ 0, B, hBs, hBdet, ?_⟩
    ext x
    simp only [Set.mem_image, mem_unitHyperbola_iff, Set.mem_ofPred_eq]
    have hmem : (∃ y, y 0 ^ 2 - y 1 ^ 2 = 1 ∧ φ y = x) ↔
        (φ.symm x) 0 ^ 2 - (φ.symm x) 1 ^ 2 = 1 :=
      ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy, fun hx ↦ ⟨φ.symm x, hx, by simp⟩⟩
    rw [hmem, hshift x]
    have hid : (M.toEuclideanLin (x - φ 0)) 0 ^ 2 - (M.toEuclideanLin (x - φ 0)) 1 ^ 2 =
        ⟪x - φ 0, B.toEuclideanLin (x - φ 0)⟫_ℝ := by
      have h1 : ⟪x - φ 0, B.toEuclideanLin (x - φ 0)⟫_ℝ =
          ⟪M.toEuclideanLin (x - φ 0), J.toEuclideanLin (M.toEuclideanLin (x - φ 0))⟫_ℝ := by
        simp only [B, toEuclideanLin_mul_apply]
        rw [← inner_toEuclideanLin_transpose M (x - φ 0)]
      rw [h1, quadForm_fin2]
      simp only [J, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hid]
  · rintro ⟨c, B, hBs, hdet, rfl⟩
    have h10 := symm_entry hBs
    have hdet' : 0 < B 0 1 ^ 2 - B 0 0 * B 1 1 := by rw [Matrix.det_fin_two, h10] at hdet; linarith
    have hexM : ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M.det ≠ 0 ∧
        ∀ y : EuclideanSpace ℝ (Fin 2),
          (M.toEuclideanLin y) 0 ^ 2 - (M.toEuclideanLin y) 1 ^ 2 =
            ⟪y, B.toEuclideanLin y⟫_ℝ := by
      rcases lt_trichotomy (B 0 0) 0 with ha | ha | ha
      · have hna : 0 < -B 0 0 := by linarith
        let r := Real.sqrt (-B 0 0); let q := Real.sqrt ((B 0 1 ^ 2 - B 0 0 * B 1 1) / (-B 0 0))
        have hr : 0 < r := Real.sqrt_pos.mpr hna
        have hq : 0 < q := Real.sqrt_pos.mpr (div_pos hdet' hna)
        let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, q; r, -B 0 1 / r]
        refine ⟨M, ?_, fun y ↦ ?_⟩
        · rw [Matrix.det_fin_two]
          simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_sub, neg_ne_zero]
          exact (mul_pos hq hr).ne'
        · rw [quadForm_fin2, toEuclideanLin_apply_zero, toEuclideanLin_apply_one, h10]
          simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add]
          have hrsq : r ^ 2 = -B 0 0 := Real.sq_sqrt hna.le
          have hqsq : q ^ 2 = (B 0 1 ^ 2 - B 0 0 * B 1 1) / (-B 0 0) :=
            Real.sq_sqrt (div_pos hdet' hna).le
          have hr0 : r ≠ 0 := hr.ne'; have ha0 : B 0 0 ≠ 0 := ha.ne
          calc (q * y 1) ^ 2 - (r * y 0 + -B 0 1 / r * y 1) ^ 2
              = -(r ^ 2) * y 0 ^ 2 + 2 * B 0 1 * y 0 * y 1 +
                  (q ^ 2 - B 0 1 ^ 2 / r ^ 2) * y 1 ^ 2 := by field_simp [hr0]; ring
            _ = _ := by rw [hrsq, hqsq]; field_simp [ha0]; ring
      · have hb0 : B 0 1 ≠ 0 := fun h0 ↦ by rw [ha, h0] at hdet'; linarith
        let M : Matrix (Fin 2) (Fin 2) ℝ := !![B 0 1, (B 1 1 + 1) / 2; B 0 1, (B 1 1 - 1) / 2]
        refine ⟨M, ?_, fun y ↦ ?_⟩
        · rw [Matrix.det_fin_two]
          simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have : B 0 1 * ((B 1 1 - 1) / 2) - (B 1 1 + 1) / 2 * B 0 1 = -B 0 1 := by ring
          rw [this]; exact neg_ne_zero.mpr hb0
        · rw [quadForm_fin2, toEuclideanLin_apply_zero, toEuclideanLin_apply_one, h10, ha]
          simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
      · let r := Real.sqrt (B 0 0); let q := Real.sqrt ((B 0 1 ^ 2 - B 0 0 * B 1 1) / B 0 0)
        have hr : 0 < r := Real.sqrt_pos.mpr ha
        have hq : 0 < q := Real.sqrt_pos.mpr (div_pos hdet' ha)
        let M : Matrix (Fin 2) (Fin 2) ℝ := !![r, B 0 1 / r; 0, q]
        refine ⟨M, ?_, fun y ↦ ?_⟩
        · rw [Matrix.det_fin_two]
          simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have : r * q - B 0 1 / r * 0 = r * q := by ring
          rw [this]
          exact (mul_pos hr hq).ne'
        · rw [quadForm_fin2, toEuclideanLin_apply_zero, toEuclideanLin_apply_one, h10]
          simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add]
          have hrsq : r ^ 2 = B 0 0 := Real.sq_sqrt ha.le
          have hqsq : q ^ 2 = (B 0 1 ^ 2 - B 0 0 * B 1 1) / B 0 0 :=
            Real.sq_sqrt (div_pos hdet' ha).le
          have hr0 : r ≠ 0 := hr.ne'; have ha0 : B 0 0 ≠ 0 := ha.ne'
          calc (r * y 0 + B 0 1 / r * y 1) ^ 2 - (q * y 1) ^ 2
              = r ^ 2 * y 0 ^ 2 + 2 * B 0 1 * y 0 * y 1 +
                  (B 0 1 ^ 2 / r ^ 2 - q ^ 2) * y 1 ^ 2 := by field_simp [hr0]; ring
            _ = _ := by rw [hrsq, hqsq]; field_simp [ha0]; ring
    obtain ⟨M, hMdet, hMid⟩ := hexM
    let ψ := affineEquiv_of_matrix_add M (-(M.toEuclideanLin c)) hMdet
    refine ⟨ψ.symm, ?_⟩
    ext x
    simp only [Set.mem_image, mem_unitHyperbola_iff, Set.mem_ofPred_eq]
    have hmem : (∃ y, y 0 ^ 2 - y 1 ^ 2 = 1 ∧ ψ.symm y = x) ↔ (ψ x) 0 ^ 2 - (ψ x) 1 ^ 2 = 1 :=
      ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy, fun hx ↦ ⟨ψ x, hx, by simp⟩⟩
    rw [hmem]
    have hψx : ψ x = M.toEuclideanLin (x - c) := by
      rw [affineEquiv_of_matrix_add_apply, map_sub, sub_eq_add_neg]
    rw [hψx, hMid (x - c)]

/-- A centered quadratic curve with symmetric matrix $B$ having $\det B < 0$ is a hyperbola. -/
theorem isHyperbola_of_centered_form_det_neg {c : EuclideanSpace ℝ (Fin 2)}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.IsSymm) (hdet : B.det < 0) :
    IsHyperbola {x | ⟪x - c, B.toEuclideanLin (x - c)⟫_ℝ = 1} :=
  (isHyperbola_iff_exists_det_neg _).mpr ⟨c, B, hB, hdet, rfl⟩

/-- A nonempty centered quadratic curve with symmetric matrix $B$ having $\det B > 0$ is an
ellipse. -/
theorem isEllipse_of_centered_form_det_pos {c : EuclideanSpace ℝ (Fin 2)}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.IsSymm) (hdet : 0 < B.det)
    (hne : ({x : EuclideanSpace ℝ (Fin 2) | ⟪x - c, B.toEuclideanLin (x - c)⟫_ℝ = 1}).Nonempty) :
    IsEllipse {x | ⟪x - c, B.toEuclideanLin (x - c)⟫_ℝ = 1} := by
  have h10 := symm_entry hB
  have hB00_pos : 0 < B 0 0 := by
    rcases lt_trichotomy (B 0 0) 0 with hneg | hzero | hpos
    · exfalso
      obtain ⟨x, hx⟩ := hne
      simp only [Set.mem_ofPred_eq] at hx
      have hnegB : (-B).IsSymm := by change (-B)ᵀ = -B; rw [Matrix.transpose_neg, hB.eq]
      have hnegDet : 0 < (-B).det := by rw [Matrix.det_neg, Fintype.card_fin]; simpa using hdet
      have hpd : (-B).PosDef := (posDef_fin2_iff hnegB).mpr ⟨by simp; linarith, hnegDet⟩
      by_cases hxc : x - c = 0
      · simp [hxc] at hx
      · have hgt := quadForm_pos_of_posDef hpd hxc
        rw [map_neg, LinearMap.neg_apply, inner_neg_right] at hgt
        linarith
    · rw [Matrix.det_fin_two, hzero, h10] at hdet; nlinarith [sq_nonneg (B 0 1)]
    · exact hpos
  exact (isEllipse_iff_exists_posDef _).mpr
    ⟨c, B, hB, (posDef_fin2_iff hB).mpr ⟨hB00_pos, hdet⟩, rfl⟩

/-- A nonempty centered quadratic curve with symmetric nonsingular $B$ is an ellipse or a
hyperbola. -/
theorem isEllipse_or_isHyperbola_of_centered_form {c : EuclideanSpace ℝ (Fin 2)}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.IsSymm) (hdet : B.det ≠ 0)
    (hne : ({x : EuclideanSpace ℝ (Fin 2) | ⟪x - c, B.toEuclideanLin (x - c)⟫_ℝ = 1}).Nonempty) :
    IsEllipse {x | ⟪x - c, B.toEuclideanLin (x - c)⟫_ℝ = 1} ∨
      IsHyperbola {x | ⟪x - c, B.toEuclideanLin (x - c)⟫_ℝ = 1} := by
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · exact Or.inr (isHyperbola_of_centered_form_det_neg hB hneg)
  · exact Or.inl (isEllipse_of_centered_form_det_pos hB hpos hne)

/-- If $B$ is symmetric, nonsingular, and satisfies $B_{00} \ge 0$, then
$\{x : (x - c)^\top B^{-1} (x - c) = 1\}$ is an ellipse or hyperbola centered at $c$. -/
theorem isEllipse_or_isHyperbola_of_centered_inv {c : EuclideanSpace ℝ (Fin 2)}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.IsSymm) (hdet : B.det ≠ 0) (h00 : 0 ≤ B 0 0) :
    (IsEllipse {x | ⟪x - c, B⁻¹.toEuclideanLin (x - c)⟫_ℝ = 1} ∨
      IsHyperbola {x | ⟪x - c, B⁻¹.toEuclideanLin (x - c)⟫_ℝ = 1}) ∧
      IsCenter {x | ⟪x - c, B⁻¹.toEuclideanLin (x - c)⟫_ℝ = 1} c := by
  have hBinv_symm : B⁻¹.IsSymm := by
    change (B⁻¹)ᵀ = B⁻¹; rw [Matrix.transpose_nonsing_inv, hB.eq]
  have hBinv_det : B⁻¹.det = B.det⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hBinv_det_ne : B⁻¹.det ≠ 0 := by rw [hBinv_det]; exact inv_ne_zero hdet
  have hcls : IsEllipse {x | ⟪x - c, B⁻¹.toEuclideanLin (x - c)⟫_ℝ = 1} ∨
      IsHyperbola {x | ⟪x - c, B⁻¹.toEuclideanLin (x - c)⟫_ℝ = 1} := by
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · exact Or.inr (isHyperbola_of_centered_form_det_neg hBinv_symm
        (by rw [hBinv_det]; exact inv_lt_zero.mpr hneg))
    · have hprod : 0 < B 0 0 * B 1 1 := by
        rw [Matrix.det_fin_two, symm_entry hB] at hpos; nlinarith [sq_nonneg (B 0 1)]
      have h00_pos : 0 < B 0 0 :=
        lt_of_le_of_ne h00 (fun h ↦ by rw [← h, zero_mul] at hprod; linarith)
      have hBinv_pd : B⁻¹.PosDef := Matrix.posDef_inv_iff.mpr
        ((posDef_fin2_iff hB).mpr ⟨h00_pos, hpos⟩)
      exact Or.inl ((isEllipse_iff_exists_posDef _).mpr ⟨c, B⁻¹, hBinv_symm, hBinv_pd, rfl⟩)
  have hne : ({x : EuclideanSpace ℝ (Fin 2) |
      ⟪x - c, B⁻¹.toEuclideanLin (x - c)⟫_ℝ = 1}).Nonempty := by
    rcases hcls with hE | hH
    · exact (isConic_iff.mp (isEllipse_isConic hE)).1
    · exact (isConic_iff.mp (isHyperbola_isConic hH)).1
  exact ⟨hcls, (isCenter_of_centered_quadForm hne hBinv_symm hBinv_det_ne rfl).1⟩

/-- Every ellipse is not a hyperbola. -/
theorem isEllipse_not_isHyperbola {H : Set (EuclideanSpace ℝ (Fin 2))} (hE : IsEllipse H) :
    ¬ IsHyperbola H := by
  intro hH
  obtain ⟨c₁, B₁, hB₁s, hB₁pd, hH₁⟩ := (isEllipse_iff_exists_posDef H).mp hE
  obtain ⟨φ, hHφ⟩ := isHyperbola_iff.mp hH
  have hB₁det : B₁.det ≠ 0 := ((posDef_fin2_iff hB₁s).mp hB₁pd).2.ne'
  have hne : H.Nonempty := (isConic_iff.mp (isEllipse_isConic hE)).1
  have huniq := (isCenter_of_centered_quadForm hne hB₁s hB₁det hH₁).2
  have hc0 : IsCenter unitHyperbola 0 := isCenter_iff.mpr fun x hx ↦ by
    rw [mem_unitHyperbola_iff] at hx ⊢
    simpa [PiLp.neg_apply] using hx
  have hφ0_eq : φ 0 = c₁ := huniq (φ 0)
    (hHφ ▸ (isCenter_image_affineEquiv_iff φ unitHyperbola 0).mpr hc0)
  let v : EuclideanSpace ℝ (Fin 2) := φ.linear !₂[1, 1]
  have hv0 : v ≠ 0 := by
    have h11 : (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦ by
      have := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) h0; simp at this
    simp [v, h11]
  have hquad_pos : 0 < ⟪v, B₁.toEuclideanLin v⟫_ℝ := quadForm_pos_of_posDef hB₁pd hv0
  let t : ℝ := (Real.sqrt ⟪v, B₁.toEuclideanLin v⟫_ℝ)⁻¹
  have hmem : c₁ + t • v ∈ H := by
    rw [hH₁]
    simp only [Set.mem_ofPred_eq, add_sub_cancel_left, map_smul, inner_smul_left,
      inner_smul_right, conj_trivial, t]
    have hne_s : Real.sqrt ⟪v, B₁.toEuclideanLin v⟫_ℝ ≠ 0 := (Real.sqrt_pos.mpr hquad_pos).ne'
    calc (Real.sqrt ⟪v, B₁.toEuclideanLin v⟫_ℝ)⁻¹ *
          ((Real.sqrt ⟪v, B₁.toEuclideanLin v⟫_ℝ)⁻¹ * ⟪v, B₁.toEuclideanLin v⟫_ℝ)
        = (Real.sqrt ⟪v, B₁.toEuclideanLin v⟫_ℝ ^ 2)⁻¹ * ⟪v, B₁.toEuclideanLin v⟫_ℝ := by
          field_simp [hne_s]
      _ = 1 := by rw [Real.sq_sqrt hquad_pos.le, inv_mul_cancel₀ hquad_pos.ne']
  rw [hHφ] at hmem
  rcases hmem with ⟨y, hy, hy_eq⟩
  have hφy : φ (t • !₂[1, 1]) = c₁ + t • v := by
    have h := φ.map_vadd 0 (t • !₂[1, 1])
    simpa [v, hφ0_eq, vadd_eq_add, add_comm, map_smul] using h
  have hy_val : y = t • !₂[1, 1] := φ.injective (hy_eq.trans hφy.symm)
  rw [hy_val, mem_unitHyperbola_iff] at hy
  simp at hy

private lemma unitParabola_no_center (c : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsCenter unitParabola c := by
  rw [isCenter_iff]
  intro hc
  have h0 : (2 : ℝ) • c - !₂[0, 0] ∈ unitParabola := hc !₂[0, 0] (by simp)
  have h1 : (2 : ℝ) • c - !₂[1, 1] ∈ unitParabola := hc !₂[1, 1] (by simp)
  have h2 : (2 : ℝ) • c - !₂[-1, 1] ∈ unitParabola := hc !₂[-1, 1] (by simp)
  simp only [mem_unitParabola_iff, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
  linarith

/-- Every ellipse is not a parabola. -/
theorem isEllipse_not_isParabola {H : Set (EuclideanSpace ℝ (Fin 2))} (hE : IsEllipse H) :
    ¬ IsParabola H := by
  intro hP
  obtain ⟨φ, rfl⟩ := isEllipse_iff.mp hE
  obtain ⟨ψ, hψ⟩ := isParabola_iff.mp hP
  have hc0 : IsCenter unitCircle 0 := isCenter_iff.mpr fun x hx ↦ by
    rw [mem_unitCircle_iff] at hx ⊢; simpa [PiLp.neg_apply] using hx
  have hc : IsCenter (ψ '' unitParabola) (ψ (ψ.symm (φ 0))) := by
    rw [AffineEquiv.apply_symm_apply, ← hψ]
    exact (isCenter_image_affineEquiv_iff φ unitCircle 0).mpr hc0
  exact unitParabola_no_center _ ((isCenter_image_affineEquiv_iff ψ unitParabola _).mp hc)

/-- Every hyperbola is not a parabola. -/
theorem isHyperbola_not_isParabola {H : Set (EuclideanSpace ℝ (Fin 2))} (hH : IsHyperbola H) :
    ¬ IsParabola H := by
  intro hP
  obtain ⟨φ, rfl⟩ := isHyperbola_iff.mp hH
  obtain ⟨ψ, hψ⟩ := isParabola_iff.mp hP
  have hc0 : IsCenter unitHyperbola 0 := isCenter_iff.mpr fun x hx ↦ by
    rw [mem_unitHyperbola_iff] at hx ⊢; simpa [PiLp.neg_apply] using hx
  have hc : IsCenter (ψ '' unitParabola) (ψ (ψ.symm (φ 0))) := by
    rw [AffineEquiv.apply_symm_apply, ← hψ]
    exact (isCenter_image_affineEquiv_iff φ unitHyperbola 0).mpr hc0
  exact unitParabola_no_center _ ((isCenter_image_affineEquiv_iff ψ unitParabola _).mp hc)

/-- A nonempty quadratic locus $H = \{x : f(x) = 0\}$ with symmetric nonsingular $A$, critical
point $c$ ($\nabla f(c) = 0$), and $f(c) \ne 0$ is an ellipse (iff $\det A > 0$) or a hyperbola
(iff $\det A < 0$). -/
theorem isEllipse_or_isHyperbola_of_quadEval {H : Set (EuclideanSpace ℝ (Fin 2))}
    {A : Matrix (Fin 2) (Fin 2) ℝ} {v : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    {c : EuclideanSpace ℝ (Fin 2)} (hne : H.Nonempty) (hA : A.IsSymm) (hdet : A.det ≠ 0)
    (hH : H = {x | quadEval A v s x = 0})
    (hgrad : gradient (quadEval A v s) c = 0) (hfc : quadEval A v s c ≠ 0) :
    (IsEllipse H ∨ IsHyperbola H) ∧ (IsHyperbola H ↔ A.det < 0) ∧ (IsEllipse H ↔ 0 < A.det) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := (-1 / quadEval A v s c) • A
  have hBs : B.IsSymm := by
    change ((-1 / quadEval A v s c) • A)ᵀ = (-1 / quadEval A v s c) • A
    rw [Matrix.transpose_smul, hA.eq]
  have hBdet : B.det = (-1 / quadEval A v s c) ^ 2 * A.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  have hcoef_pos : 0 < (-1 / quadEval A v s c) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero (by norm_num) hfc)
  have hH_eq : H = {x | ⟪x - c, B.toEuclideanLin (x - c)⟫_ℝ = 1} := by
    rw [hH]
    ext x
    simp only [Set.mem_ofPred_eq]
    have hsh := quadEval_shift hA v s c x
    rw [hgrad, inner_zero_left, add_zero] at hsh
    simp only [B, map_smul, LinearMap.smul_apply, inner_smul_right]
    constructor
    · intro hx
      have hq : ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ = -quadEval A v s c := by linarith
      rw [hq]; field_simp [hfc]
    · intro hx
      have hq : ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ = -quadEval A v s c := by
        have := congr_arg (· * (-quadEval A v s c)) hx
        field_simp [hfc] at this; linarith
      linarith
  have hne' : ({x : EuclideanSpace ℝ (Fin 2) |
      ⟪x - c, B.toEuclideanLin (x - c)⟫_ℝ = 1}).Nonempty := hH_eq ▸ hne
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · have hBneg : B.det < 0 := by rw [hBdet]; exact mul_neg_of_pos_of_neg hcoef_pos hneg
    have hHyp : IsHyperbola H := hH_eq ▸ isHyperbola_of_centered_form_det_neg hBs hBneg
    exact ⟨Or.inr hHyp, ⟨fun _ ↦ hneg, fun _ ↦ hHyp⟩,
      ⟨fun hE ↦ (isEllipse_not_isHyperbola hE hHyp).elim, fun h ↦ by linarith⟩⟩
  · have hBpos : 0 < B.det := by rw [hBdet]; exact mul_pos hcoef_pos hpos
    have hEll : IsEllipse H := hH_eq ▸ isEllipse_of_centered_form_det_pos hBs hBpos hne'
    exact ⟨Or.inl hEll, ⟨fun hH ↦ (isEllipse_not_isHyperbola hEll hH).elim, fun h ↦ by linarith⟩,
      ⟨fun _ ↦ hpos, fun _ ↦ hEll⟩⟩

/-- **Corollary 2.6**: If $H$ is an ellipse or a hyperbola with center $c$, then
$H = \{x : (x - c)^\top B (x - c) = 1\}$ for some symmetric nonsingular matrix $B$. -/
theorem exists_centered_form_of_isEllipse_or_isHyperbola {H : Set (EuclideanSpace ℝ (Fin 2))}
    {c : EuclideanSpace ℝ (Fin 2)} (hH : IsEllipse H ∨ IsHyperbola H) (hc : IsCenter H c) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      B.IsSymm ∧ B.det ≠ 0 ∧ H = {x | ⟪x - c, B.toEuclideanLin (x - c)⟫_ℝ = 1} := by
  rcases hH with hE | hHyp
  · obtain ⟨c', B, hBs, hBpd, hEq⟩ := (isEllipse_iff_exists_posDef H).mp hE
    have hBdet : B.det ≠ 0 := ((posDef_fin2_iff hBs).mp hBpd).2.ne'
    have hc_eq := (isCenter_of_centered_quadForm
      (isConic_iff.mp (isEllipse_isConic hE)).1 hBs hBdet hEq).2 c hc
    exact ⟨B, hBs, hBdet, hc_eq ▸ hEq⟩
  · obtain ⟨c', B, hBs, hBdet, hEq⟩ := (isHyperbola_iff_exists_det_neg H).mp hHyp
    have hc_eq := (isCenter_of_centered_quadForm
      (isConic_iff.mp (isHyperbola_isConic hHyp)).1 hBs hBdet.ne hEq).2 c hc
    exact ⟨B, hBs, hBdet.ne, hc_eq ▸ hEq⟩

/-- Every ellipse or hyperbola has a unique center. -/
theorem existsUnique_isCenter_of_isEllipse_or_isHyperbola {H : Set (EuclideanSpace ℝ (Fin 2))}
    (hH : IsEllipse H ∨ IsHyperbola H) : ∃! c, IsCenter H c := by
  rcases hH with hE | hHyp
  · obtain ⟨c, B, hBs, hBpd, hEq⟩ := (isEllipse_iff_exists_posDef H).mp hE
    have hBdet : B.det ≠ 0 := ((posDef_fin2_iff hBs).mp hBpd).2.ne'
    obtain ⟨hc, huniq⟩ := isCenter_of_centered_quadForm
      (isConic_iff.mp (isEllipse_isConic hE)).1 hBs hBdet hEq
    exact ⟨c, hc, huniq⟩
  · obtain ⟨c, B, hBs, hBdet, hEq⟩ := (isHyperbola_iff_exists_det_neg H).mp hHyp
    obtain ⟨hc, huniq⟩ := isCenter_of_centered_quadForm
      (isConic_iff.mp (isHyperbola_isConic hHyp)).1 hBs hBdet.ne hEq
    exact ⟨c, hc, huniq⟩

end Papers.arxiv_2211_09764
