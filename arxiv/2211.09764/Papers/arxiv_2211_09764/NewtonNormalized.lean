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

public import Papers.arxiv_2211_09764.TangencyAffine

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Newton's Quadrilateral Theorem for Normalized Quadrilaterals

Formalizes Theorems 3.1 and 3.2 of Section 3 of `arXiv:2211.09764v1` under standard Lean axioms:

* Theorem 3.1 (`theorem_1_square`): for a non-trapezoid normalized quadrilateral `stdQuad p` with
  no three collinear vertices, the locus of centers of ellipses and hyperbolas tangent to all four
  extended sides is the Newton line through the two diagonal midpoints $\mu, \nu$ and the third
  diagonal midpoint $\tau$, punctured at $\{\mu, \nu, \tau\}$.
* Theorem 3.2 (`theorem_1_trapezoid_but_not_parallelogram`): for a non-parallelogram trapezoid
  `stdQuad !₂[1, s]` ($s \ne 0, 1$), the locus of centers of tangent ellipses and hyperbolas is the
  vertical line $x_0 = 1/2$ through the two diagonal midpoints $(1/2, 1/2)$ and $(1/2, s/2)$,
  punctured at those two midpoints.

## Main declarations

* `Papers.arxiv_2211_09764.theorem_1_square`
* `Papers.arxiv_2211_09764.theorem_1_trapezoid_but_not_parallelogram`

## Source correspondence

`main.tex` (`arXiv:2211.09764v1`):
* `\label{thm:theorem_1_square}`: `theorem_1_square`.
* `\label{thm:theorem_1_trapezoid_but_not_parallelogram}`:
  `theorem_1_trapezoid_but_not_parallelogram`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the paper-level errata note.
-/

public section

open scoped RealInnerProductSpace InnerProductSpace EuclideanGeometry Affine Matrix

namespace Papers.arxiv_2211_09764

/-! ### Private Coordinate, Matrix, and Extended-Side Helpers -/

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

private lemma symm_entry {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) : A 1 0 = A 0 1 := by
  have := congr_fun (congr_fun hA 0) 1
  simpa [Matrix.transpose_apply] using this

private lemma quadForm_fin2_symm {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, A.toEuclideanLin x⟫_ℝ =
      A 0 0 * x 0 ^ 2 + 2 * A 0 1 * x 0 * x 1 + A 1 1 * x 1 ^ 2 := by
  rw [inner_fin2, toEuclideanLin_apply_zero, toEuclideanLin_apply_one, symm_entry hA]
  ring

private lemma inv_isSymm {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) : A⁻¹.IsSymm := by
  change (A⁻¹)ᵀ = A⁻¹
  rw [Matrix.transpose_nonsing_inv, hA.eq]

private lemma inv_det_ne_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : A.det ≠ 0) :
    A⁻¹.det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero hdet

private lemma symm_matrix2 (a k b : ℝ) :
    (!![a, k; k, b] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma det_matrix2 (a k b : ℝ) :
    (!![a, k; k, b] : Matrix (Fin 2) (Fin 2) ℝ).det = a * b - k ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private lemma extSide_stdQuad_zero_normal (p : EuclideanSpace ℝ (Fin 2)) :
    extSide (stdQuad p) 0 = {x | ⟪!₂[(0 : ℝ), 1], x⟫_ℝ = 0} := by
  rw [extSide_stdQuad_zero]
  ext x
  simp [inner_fin2]

private lemma extSide_stdQuad_three_normal (p : EuclideanSpace ℝ (Fin 2)) :
    extSide (stdQuad p) 3 = {x | ⟪!₂[(1 : ℝ), 0], x⟫_ℝ = 0} := by
  rw [extSide_stdQuad_three]
  ext x
  simp [inner_fin2]

private lemma extSide_stdQuad_one_normal {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ≠ !₂[(1 : ℝ), 0]) :
    extSide (stdQuad p) 1 = {x | ⟪!₂[p 1, 1 - p 0], x⟫_ℝ = p 1} := by
  rw [extSide_stdQuad_one hp]
  ext x
  simp [inner_fin2]

private lemma extSide_stdQuad_two_normal {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ≠ !₂[(0 : ℝ), 1]) :
    extSide (stdQuad p) 2 = {x | ⟪!₂[1 - p 1, p 0], x⟫_ℝ = p 0} := by
  rw [extSide_stdQuad_two hp]
  ext x
  simp [inner_fin2]

private lemma isTangentToQuad_stdQuad_centered_iff {p c : EuclideanSpace ℝ (Fin 2)}
    {A : Matrix (Fin 2) (Fin 2) ℝ} {H : Set (EuclideanSpace ℝ (Fin 2))}
    (hp0 : p 0 ≠ 0) (hp1 : p 1 ≠ 0)
    (hA : A.IsSymm) (hdet : A.det ≠ 0)
    (hH : H = {x | ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ = 1})
    (hEH : IsEllipse H ∨ IsHyperbola H) :
    IsTangentToQuad (stdQuad p) H ↔
      A⁻¹ 0 0 = c 0 ^ 2 ∧
      A⁻¹ 1 1 = c 1 ^ 2 ∧
      2 * (1 - p 0) * (A⁻¹ 0 1 - c 0 * c 1) = p 1 - 2 * p 1 * c 0 - 2 * (1 - p 0) * c 1 ∧
      2 * (1 - p 1) * (A⁻¹ 0 1 - c 0 * c 1) = p 0 - 2 * p 0 * c 1 - 2 * (1 - p 1) * c 0 := by
  have hp_ne10 : p ≠ !₂[(1 : ℝ), 0] := fun h ↦
    hp1 (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h)
  have hp_ne01 : p ≠ !₂[(0 : ℝ), 1] := fun h ↦
    hp0 (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)
  have hn0 : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp at this
  have hn3 : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at this
  have hn1 : (!₂[p 1, 1 - p 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h ↦
    hp1 (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)
  have hn2 : (!₂[1 - p 1, p 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h ↦
    hp0 (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h)
  have hMinv : A⁻¹.IsSymm := inv_isSymm hA
  have ht0 : IsTangent (extSide (stdQuad p) 0) H ↔ A⁻¹ 1 1 = c 1 ^ 2 := by
    rw [isTangent_centered_iff hn0 (extSide_stdQuad_zero_normal p) hA hdet hH hEH,
      quadForm_fin2_symm hMinv, inner_fin2]
    simp
  have ht3 : IsTangent (extSide (stdQuad p) 3) H ↔ A⁻¹ 0 0 = c 0 ^ 2 := by
    rw [isTangent_centered_iff hn3 (extSide_stdQuad_three_normal p) hA hdet hH hEH,
      quadForm_fin2_symm hMinv, inner_fin2]
    simp
  have ht1 : IsTangent (extSide (stdQuad p) 1) H ↔
      A⁻¹ 0 0 * p 1 ^ 2 + 2 * A⁻¹ 0 1 * p 1 * (1 - p 0) + A⁻¹ 1 1 * (1 - p 0) ^ 2 =
        (p 1 - (p 1 * c 0 + (1 - p 0) * c 1)) ^ 2 := by
    rw [isTangent_centered_iff hn1 (extSide_stdQuad_one_normal hp_ne10) hA hdet hH hEH,
      quadForm_fin2_symm hMinv, inner_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have ht2 : IsTangent (extSide (stdQuad p) 2) H ↔
      A⁻¹ 0 0 * (1 - p 1) ^ 2 + 2 * A⁻¹ 0 1 * (1 - p 1) * p 0 + A⁻¹ 1 1 * p 0 ^ 2 =
        (p 0 - ((1 - p 1) * c 0 + p 0 * c 1)) ^ 2 := by
    rw [isTangent_centered_iff hn2 (extSide_stdQuad_two_normal hp_ne01) hA hdet hH hEH,
      quadForm_fin2_symm hMinv, inner_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [isTangentToQuad_iff]
  constructor
  · intro h
    have h0 := ht0.mp (h 0)
    have h3 := ht3.mp (h 3)
    have h1 := ht1.mp (h 1)
    have h2 := ht2.mp (h 2)
    rw [h0, h3] at h1 h2
    refine ⟨h3, h0, ?_, ?_⟩
    · have hfac : p 1 * (2 * (1 - p 0) * (A⁻¹ 0 1 - c 0 * c 1) -
          (p 1 - 2 * p 1 * c 0 - 2 * (1 - p 0) * c 1)) = 0 := by linear_combination h1
      linarith [(mul_eq_zero.mp hfac).resolve_left hp1]
    · have hfac : p 0 * (2 * (1 - p 1) * (A⁻¹ 0 1 - c 0 * c 1) -
          (p 0 - 2 * p 0 * c 1 - 2 * (1 - p 1) * c 0)) = 0 := by linear_combination h2
      linarith [(mul_eq_zero.mp hfac).resolve_left hp0]
  · rintro ⟨h3, h0, h1, h2⟩ i
    fin_cases i
    · exact ht0.mpr h0
    · exact ht1.mpr (by rw [h0, h3]; linear_combination p 1 * h1)
    · exact ht2.mpr (by rw [h0, h3]; linear_combination p 0 * h2)
    · exact ht3.mpr h3

/-! ### Theorem 3.1 (`thm:theorem_1_square`) -/

/-- **Theorem 3.1** (`thm:theorem_1_square`): for a non-trapezoid normalized quadrilateral
`stdQuad p` with no three collinear vertices, there is a line $L$ containing the two diagonal
midpoints $\mu = (1/2, 1/2)$, $\nu = (p_0/2, p_1/2)$ and the third diagonal midpoint
$\tau = \left(\frac{p_0}{2(1-p_1)}, \frac{p_1}{2(1-p_0)}\right)$ such that the centers of ellipses
and hyperbolas tangent to all four extended sides of `stdQuad p` are precisely the points of
$L \setminus \{\mu, \nu, \tau\}$. -/
theorem theorem_1_square {p : EuclideanSpace ℝ (Fin 2)}
    (hnt : ¬ IsTrapezoid (stdQuad p)) (hnc : NoThreeCollinear (stdQuad p)) :
    let μ : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), 1 / 2]
    let ν : EuclideanSpace ℝ (Fin 2) := !₂[p 0 / 2, p 1 / 2]
    let τ : EuclideanSpace ℝ (Fin 2) := !₂[p 0 / (2 * (1 - p 1)), p 1 / (2 * (1 - p 0))]
    ∃ L : Set (EuclideanSpace ℝ (Fin 2)),
      IsLine L ∧
      (μ ∈ L ∧ ν ∈ L ∧ τ ∈ L ∧
        μ = midpoint ℝ (stdQuad p 1) (stdQuad p 3) ∧
        ν = midpoint ℝ (stdQuad p 0) (stdQuad p 2) ∧
        IsThirdDiagMidpoint (stdQuad p) τ) ∧
      (∀ K c, (IsEllipse K ∨ IsHyperbola K) → IsTangentToQuad (stdQuad p) K →
        IsCenter K c → c ∈ L ∧ c ≠ μ ∧ c ≠ ν ∧ c ≠ τ) ∧
      (∀ d ∈ L, d ≠ μ → d ≠ ν → d ≠ τ →
        ∃ K, (IsEllipse K ∨ IsHyperbola K) ∧ IsTangentToQuad (stdQuad p) K ∧ IsCenter K d) := by
  intro μ ν τ
  obtain ⟨hp0, hp1, hp01⟩ := (noThreeCollinear_stdQuad_iff p).mp hnc
  have hp0_ne1 : p 0 ≠ 1 := fun h ↦ hnt ((isTrapezoid_stdQuad_iff hnc).mpr (.inl h))
  have hp1_ne1 : p 1 ≠ 1 := fun h ↦ hnt ((isTrapezoid_stdQuad_iff hnc).mpr (.inr h))
  have h1p0 : 1 - p 0 ≠ 0 := sub_ne_zero.mpr hp0_ne1.symm
  have h1p1 : 1 - p 1 ≠ 0 := sub_ne_zero.mpr hp1_ne1.symm
  have hp0m1 : p 0 - 1 ≠ 0 := sub_ne_zero.mpr hp0_ne1
  have hp1m1 : p 1 - 1 ≠ 0 := sub_ne_zero.mpr hp1_ne1
  have h1sum : 1 - p 0 - p 1 ≠ 0 := fun h ↦ hp01 (by linarith)
  let L : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∃ t : ℝ, x = μ + t • (ν - μ)}
  have hνμ : ν - μ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [μ, ν, PiLp.sub_apply, PiLp.zero_apply, Matrix.cons_val_zero] at h0
    exact hp0_ne1 (by linarith)
  have hL_line : IsLine L := (isLine_iff_parametric L).mpr ⟨μ, ν - μ, hνμ, rfl⟩
  have hμ_mem : μ ∈ L := ⟨0, by simp⟩
  have hν_mem : ν ∈ L := ⟨1, by simp⟩
  have hτ_param : τ = μ + (-(p 0 + p 1 - 1) / ((p 0 - 1) * (p 1 - 1))) • (ν - μ) := by
    refine fin2_ext ?_ ?_
    · simp only [τ, μ, ν, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        Matrix.cons_val_zero]
      field_simp [h1p1, hp0m1, hp1m1]
      ring
    · simp only [τ, μ, ν, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [h1p0, hp0m1, hp1m1]
      ring
  have hτ_mem : τ ∈ L := ⟨-(p 0 + p 1 - 1) / ((p 0 - 1) * (p 1 - 1)), hτ_param⟩
  have hμ_mid : μ = midpoint ℝ (stdQuad p 1) (stdQuad p 3) := by
    refine fin2_ext ?_ ?_ <;>
      simp [μ, midpoint_eq_smul_add, invOf_eq_inv]
  have hν_mid : ν = midpoint ℝ (stdQuad p 0) (stdQuad p 2) := by
    refine fin2_ext ?_ ?_ <;>
      simp [ν, midpoint_eq_smul_add, invOf_eq_inv, div_eq_inv_mul]
  have hτ_mid : IsThirdDiagMidpoint (stdQuad p) τ := by
    rw [isThirdDiagMidpoint_stdQuad_iff hnc hnt]
    refine fin2_ext ?_ ?_
    · simp only [τ, Matrix.cons_val_zero]
      field_simp [h1p1]
    · simp only [τ, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [h1p0]
  have hparam_coords : ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      x = μ + t • (ν - μ) →
      x 0 = (1 + t * (p 0 - 1)) / 2 ∧ x 1 = (1 + t * (p 1 - 1)) / 2 := by
    rintro x t rfl
    simp only [μ, ν, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> ring
  have hdet_factor : ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      x = μ + t • (ν - μ) →
      x 0 ^ 2 * x 1 ^ 2 - (x 0 * x 1 + (t - 1) / 2) ^ 2 =
        -(1 / 4) * t * (t - 1) * (t * (p 0 - 1) * (p 1 - 1) + (p 0 + p 1 - 1)) := by
    intro x t hxt
    obtain ⟨hx0, hx1⟩ := hparam_coords x t hxt
    rw [hx0, hx1]
    ring
  refine ⟨L, hL_line, ⟨hμ_mem, hν_mem, hτ_mem, hμ_mid, hν_mid, hτ_mid⟩, ?_, ?_⟩
  · intro K c hEH htan hc
    obtain ⟨A, hAs, hAdet, hKeq⟩ := exists_centered_form_of_isEllipse_or_isHyperbola hEH hc
    obtain ⟨hM00, hM11, hM1, hM2⟩ :=
      (isTangentToQuad_stdQuad_centered_iff hp0 hp1 hAs hAdet hKeq hEH).mp htan
    have hlin : (1 - p 0 - p 1) *
        ((2 * c 0 - 1) * (1 - p 1) - (2 * c 1 - 1) * (1 - p 0)) = 0 := by
      linear_combination (1 - p 0) * hM2 - (1 - p 1) * hM1
    have hcross : (2 * c 0 - 1) * (1 - p 1) - (2 * c 1 - 1) * (1 - p 0) = 0 :=
      (mul_eq_zero.mp hlin).resolve_left h1sum
    let t : ℝ := (2 * c 0 - 1) / (p 0 - 1)
    have hct : c = μ + t • (ν - μ) := by
      refine fin2_ext ?_ ?_
      · simp only [μ, ν, t, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          Matrix.cons_val_zero]
        field_simp [hp0m1]
        ring
      · simp only [μ, ν, t, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [hp0m1]
        linear_combination hcross
    have hcL : c ∈ L := ⟨t, hct⟩
    obtain ⟨hc0, hc1⟩ := hparam_coords c t hct
    have hM01 : A⁻¹ 0 1 = c 0 * c 1 + (t - 1) / 2 := by
      have hfac : 2 * (1 - p 0) * (A⁻¹ 0 1 - (c 0 * c 1 + (t - 1) / 2)) = 0 := by
        have hM1' := hM1
        rw [hc0, hc1] at hM1' ⊢
        linear_combination hM1'
      have h21 : 2 * (1 - p 0) ≠ 0 := mul_ne_zero two_ne_zero h1p0
      linarith [(mul_eq_zero.mp hfac).resolve_left h21]
    have hMinv_det : A⁻¹.det ≠ 0 := inv_det_ne_zero hAdet
    have hdet_eq : A⁻¹.det =
        -(1 / 4) * t * (t - 1) * (t * (p 0 - 1) * (p 1 - 1) + (p 0 + p 1 - 1)) := by
      rw [Matrix.det_fin_two, symm_entry (inv_isSymm hAs), hM00, hM11, hM01, ← sq]
      exact hdet_factor c t hct
    refine ⟨hcL, ?_, ?_, ?_⟩
    · intro hceq
      have ht0 : t = 0 := by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hceq
        simp only [μ, Matrix.cons_val_zero] at h0
        simp only [t, h0]
        ring
      apply hMinv_det
      rw [hdet_eq, ht0]
      ring
    · intro hceq
      have ht1 : t = 1 := by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hceq
        simp only [ν, Matrix.cons_val_zero] at h0
        simp only [t, h0]
        field_simp [hp0m1]
      apply hMinv_det
      rw [hdet_eq, ht1]
      ring
    · intro hceq
      have htτ : t * (p 0 - 1) * (p 1 - 1) + (p 0 + p 1 - 1) = 0 := by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hceq
        simp only [τ, Matrix.cons_val_zero] at h0
        simp only [t, h0]
        field_simp [hp0m1, h1p1]
        ring
      apply hMinv_det
      rw [hdet_eq, htτ]
      ring
  · rintro d ⟨t, hdt⟩ hdμ hdν hdτ
    have ht0 : t ≠ 0 := fun h ↦ hdμ (by simp [hdt, h])
    have ht1 : t ≠ 1 := fun h ↦ hdν (by simp [hdt, h])
    have htτ : t * (p 0 - 1) * (p 1 - 1) + (p 0 + p 1 - 1) ≠ 0 := by
      intro h
      apply hdτ
      have hteq : t = -(p 0 + p 1 - 1) / ((p 0 - 1) * (p 1 - 1)) := by
        rw [eq_div_iff (mul_ne_zero hp0m1 hp1m1)]
        linarith
      rw [hdt, hteq, ← hτ_param]
    let k : ℝ := d 0 * d 1 + (t - 1) / 2
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![d 0 ^ 2, k; k, d 1 ^ 2]
    have hBs : B.IsSymm := symm_matrix2 _ _ _
    have hBdet : B.det ≠ 0 := by
      rw [det_matrix2, show d 0 ^ 2 * d 1 ^ 2 - k ^ 2 =
          -(1 / 4) * t * (t - 1) * (t * (p 0 - 1) * (p 1 - 1) + (p 0 + p 1 - 1))
        from hdet_factor d t hdt]
      have hsub1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
      have hc4 : -(1 / 4 : ℝ) ≠ 0 := by norm_num
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc4 ht0) hsub1) htτ
    have hB00 : 0 ≤ B 0 0 := by
      simp only [B, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
      exact sq_nonneg (d 0)
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | ⟪x - d, B⁻¹.toEuclideanLin (x - d)⟫_ℝ = 1}
    obtain ⟨hEH, hcd⟩ := isEllipse_or_isHyperbola_of_centered_inv hBs hBdet hB00
    have hBinv_inv : (B⁻¹)⁻¹ = B :=
      Matrix.nonsing_inv_nonsing_inv B (isUnit_iff_ne_zero.mpr hBdet)
    obtain ⟨hd0, hd1⟩ := hparam_coords d t hdt
    refine ⟨K, hEH, ?_, hcd⟩
    rw [isTangentToQuad_stdQuad_centered_iff hp0 hp1 (inv_isSymm hBs) (inv_det_ne_zero hBdet)
      rfl hEH, hBinv_inv]
    simp only [B, k, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · rw [hd0, hd1]; ring
    · rw [hd0, hd1]; ring

/-! ### Theorem 3.2 (`thm:theorem_1_trapezoid_but_not_parallelogram`) -/

/-- **Theorem 3.2** (`thm:theorem_1_trapezoid_but_not_parallelogram`): for a non-parallelogram
trapezoid `stdQuad !₂[1, s]` ($s \ne 0, 1$), the centers of ellipses and hyperbolas tangent to all
four extended sides are precisely the points of the line $L = \{x : x_0 = 1/2\}$ other than the two
diagonal midpoints $(1/2, 1/2)$ and $(1/2, s/2)$. -/
theorem theorem_1_trapezoid_but_not_parallelogram {s : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    let L : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 1 / 2}
    IsLine L ∧
    (!₂[(1 / 2 : ℝ), 1 / 2] ∈ L ∧ !₂[(1 / 2 : ℝ), s / 2] ∈ L ∧
      !₂[(1 / 2 : ℝ), 1 / 2] = midpoint ℝ (stdQuad !₂[1, s] 1) (stdQuad !₂[1, s] 3) ∧
      !₂[(1 / 2 : ℝ), s / 2] = midpoint ℝ (stdQuad !₂[1, s] 0) (stdQuad !₂[1, s] 2)) ∧
    (∀ K c, (IsEllipse K ∨ IsHyperbola K) → IsTangentToQuad (stdQuad !₂[1, s]) K →
      IsCenter K c → c ∈ L ∧ c ≠ !₂[(1 / 2 : ℝ), 1 / 2] ∧ c ≠ !₂[(1 / 2 : ℝ), s / 2]) ∧
    (∀ d ∈ L, d ≠ !₂[(1 / 2 : ℝ), 1 / 2] → d ≠ !₂[(1 / 2 : ℝ), s / 2] →
      ∃ K, (IsEllipse K ∨ IsHyperbola K) ∧ IsTangentToQuad (stdQuad !₂[1, s]) K ∧
        IsCenter K d) := by
  intro L
  let p : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), s]
  have hp0 : p 0 ≠ 0 := by simp [p]
  have hp1 : p 1 ≠ 0 := by simpa [p] using hs0
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hL_line : IsLine L := by
    rw [isLine_iff_normal]
    refine ⟨!₂[(1 : ℝ), 0], 1 / 2, fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at this, ?_⟩
    ext x
    simp [L, inner_fin2]
  have hμ_mem : (!₂[(1 / 2 : ℝ), 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ L := by simp [L]
  have hν_mem : (!₂[(1 / 2 : ℝ), s / 2] : EuclideanSpace ℝ (Fin 2)) ∈ L := by simp [L]
  have hμ_mid : (!₂[(1 / 2 : ℝ), 1 / 2] : EuclideanSpace ℝ (Fin 2)) =
      midpoint ℝ (stdQuad p 1) (stdQuad p 3) := by
    refine fin2_ext ?_ ?_ <;> simp [midpoint_eq_smul_add, invOf_eq_inv]
  have hν_mid : (!₂[(1 / 2 : ℝ), s / 2] : EuclideanSpace ℝ (Fin 2)) =
      midpoint ℝ (stdQuad p 0) (stdQuad p 2) := by
    refine fin2_ext ?_ ?_ <;> simp [p, midpoint_eq_smul_add, invOf_eq_inv, div_eq_inv_mul]
  refine ⟨hL_line, ⟨hμ_mem, hν_mem, hμ_mid, hν_mid⟩, ?_, ?_⟩
  · intro K c hEH htan hc
    obtain ⟨A, hAs, hAdet, hKeq⟩ := exists_centered_form_of_isEllipse_or_isHyperbola hEH hc
    obtain ⟨hM00, hM11, hM1, hM2⟩ :=
      (isTangentToQuad_stdQuad_centered_iff hp0 hp1 hAs hAdet hKeq hEH).mp htan
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self,
      mul_zero, zero_mul, sub_zero] at hM1 hM2
    have hc0 : c 0 = 1 / 2 := by
      have hfac : s * (1 - 2 * c 0) = 0 := by linarith
      linarith [(mul_eq_zero.mp hfac).resolve_left hs0]
    let t : ℝ := (2 * c 1 - 1) / (s - 1)
    have hc1 : c 1 = (1 + (s - 1) * t) / 2 := by
      simp only [t]
      field_simp [hs1']
      ring
    have hM01 : A⁻¹ 0 1 = ((s + 1) * t - 1) / 4 := by
      have hfac : 2 * (1 - s) * (A⁻¹ 0 1 - ((s + 1) * t - 1) / 4) = 0 := by
        rw [hc0, hc1] at hM2
        linear_combination hM2
      have h21 : 2 * (1 - s) ≠ 0 := mul_ne_zero two_ne_zero h1s
      linarith [(mul_eq_zero.mp hfac).resolve_left h21]
    have hMinv_det : A⁻¹.det ≠ 0 := inv_det_ne_zero hAdet
    have hdet_eq : A⁻¹.det = -(s / 4) * t * (t - 1) := by
      rw [Matrix.det_fin_two, symm_entry (inv_isSymm hAs), hM00, hM11, hM01, hc0, hc1]
      ring
    refine ⟨hc0, ?_, ?_⟩
    · intro hceq
      have ht0 : t = 0 := by
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hceq
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
        simp only [t, h1]
        ring
      apply hMinv_det
      rw [hdet_eq, ht0]
      ring
    · intro hceq
      have ht1 : t = 1 := by
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hceq
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
        simp only [t, h1]
        field_simp [hs1']
      apply hMinv_det
      rw [hdet_eq, ht1]
      ring
  · intro d hdL hdμ hdν
    have hd0 : d 0 = 1 / 2 := hdL
    let t : ℝ := (2 * d 1 - 1) / (s - 1)
    have hd1 : d 1 = (1 + (s - 1) * t) / 2 := by
      simp only [t]
      field_simp [hs1']
      ring
    have ht0 : t ≠ 0 := by
      intro ht
      apply hdμ
      refine fin2_ext (by simpa using hd0) ?_
      simp [hd1, ht]
    have ht1 : t ≠ 1 := by
      intro ht
      apply hdν
      refine fin2_ext (by simpa using hd0) ?_
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, hd1, ht]
      ring
    let m : ℝ := ((s + 1) * t - 1) / 4
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![d 0 ^ 2, m; m, d 1 ^ 2]
    have hBs : B.IsSymm := symm_matrix2 _ _ _
    have hBdet : B.det ≠ 0 := by
      rw [det_matrix2]
      have hfac : d 0 ^ 2 * d 1 ^ 2 - m ^ 2 = -(s / 4) * t * (t - 1) := by
        simp only [m, hd0, hd1]
        ring
      rw [hfac]
      have hs4 : -(s / 4) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hs0 (by norm_num))
      exact mul_ne_zero (mul_ne_zero hs4 ht0) (sub_ne_zero.mpr ht1)
    have hB00 : 0 ≤ B 0 0 := by
      simp only [B, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
      exact sq_nonneg (d 0)
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | ⟪x - d, B⁻¹.toEuclideanLin (x - d)⟫_ℝ = 1}
    obtain ⟨hEH, hcd⟩ := isEllipse_or_isHyperbola_of_centered_inv hBs hBdet hB00
    have hBinv_inv : (B⁻¹)⁻¹ = B :=
      Matrix.nonsing_inv_nonsing_inv B (isUnit_iff_ne_zero.mpr hBdet)
    refine ⟨K, hEH, ?_, hcd⟩
    rw [isTangentToQuad_stdQuad_centered_iff hp0 hp1 (inv_isSymm hBs) (inv_det_ne_zero hBdet)
      rfl hEH, hBinv_inv]
    simp only [B, m, p, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · rw [hd0]; ring
    · rw [hd0, hd1]; ring

end Papers.arxiv_2211_09764
