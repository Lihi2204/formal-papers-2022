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

public import Papers.arxiv_2211_09764.Asymptotes

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Tangency Conditions and Affine Invariance

Formalizes Lemma 2.10, Corollary 2.11, and Proposition 2.12 of Section 2 of `arXiv:2211.09764v1`
under standard Lean axioms:

* Lemma 2.10 (`isTangent_centered_iff`): algebraic tangency criterion
  $n^\top A^{-1} n = (b - n^\top c)^2$ for centered ellipses and hyperbolas.
* Corollary 2.11 (`isTangent_unitCircle_iff`): tangency of a line through $p \ne q$ to the unit
  circle via $(p \times q)^2 = |p - q|^2$.
* Proposition 2.12 (`affineEquiv_symm_isAffine`, `collinear_image_affineEquiv_iff`,
  `midpoint_image_affineEquiv`, `midpoint_image_affineEquiv_iff`,
  `isTangent_image_affineEquiv_iff`, `isTangentToQuad_map_iff`, `affineTrans_properties`).

## Main declarations

* `Papers.arxiv_2211_09764.isTangent_centered_iff`
* `Papers.arxiv_2211_09764.isTangent_unitCircle_iff`
* `Papers.arxiv_2211_09764.affineEquiv_symm_isAffine`
* `Papers.arxiv_2211_09764.collinear_image_affineEquiv_iff`
* `Papers.arxiv_2211_09764.midpoint_image_affineEquiv`
* `Papers.arxiv_2211_09764.midpoint_image_affineEquiv_iff`
* `Papers.arxiv_2211_09764.isTangent_image_affineEquiv_iff`
* `Papers.arxiv_2211_09764.isTangentToQuad_map_iff`
* `Papers.arxiv_2211_09764.affineTrans_properties`

## Source correspondence

`main.tex` (`arXiv:2211.09764v1`):
* `\label{lemma:conic line tangency condition}`: `isTangent_centered_iff`.
* Corollary 2.11 (`main.tex:294-296`): `isTangent_unitCircle_iff`.
* `\label{prop:affine trans properties}`: `affineTrans_properties` and component lemmas.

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

private lemma symm_entry {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) : A 1 0 = A 0 1 := by
  have := congr_fun (congr_fun hA 0) 1
  simpa [Matrix.transpose_apply] using this

private lemma quadForm_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, A.toEuclideanLin x⟫_ℝ =
      A 0 0 * x 0 ^ 2 + (A 0 1 + A 1 0) * x 0 * x 1 + A 1 1 * x 1 ^ 2 := by
  rw [inner_fin2, toEuclideanLin_apply_zero, toEuclideanLin_apply_one]
  ring

private lemma rot90_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    rot90.toEuclideanLin v ≠ 0 := by
  intro h
  apply hv
  refine fin2_ext ?_ ?_
  · have := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) h
    simpa using this
  · have := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) h
    simpa using this

private lemma sum_sq_pos_of_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    0 < v 0 ^ 2 + v 1 ^ 2 := by
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (fin2_ext (by simp [h.1]) (by simp [h.2]))
  rcases hne with h0 | h1 <;> positivity

/-! ### Lemma 2.10 (`lemma:conic line tangency condition`) and Corollary 2.11 -/

private lemma existsUnique_quadratic_root_iff {a b c : ℝ} (ha : a ≠ 0) :
    (∃! t : ℝ, a * t ^ 2 + 2 * b * t + c = 0) ↔ b ^ 2 - a * c = 0 := by
  constructor
  · rintro ⟨t₀, ht₀, huniq⟩
    by_contra hdisc
    rcases lt_or_gt_of_ne hdisc with hlt | hgt
    · have h1 : (a * t₀ + b) ^ 2 + (a * c - b ^ 2) = 0 := by
        linear_combination a * ht₀
      nlinarith [sq_nonneg (a * t₀ + b)]
    · let r : ℝ := Real.sqrt (b ^ 2 - a * c)
      have hrpos : 0 < r := Real.sqrt_pos.mpr hgt
      have hrsq : r ^ 2 = b ^ 2 - a * c := Real.sq_sqrt hgt.le
      have hroot1 : a * ((-b + r) / a) ^ 2 + 2 * b * ((-b + r) / a) + c = 0 := by
        field_simp [ha]; linarith [hrsq]
      have hroot2 : a * ((-b - r) / a) ^ 2 + 2 * b * ((-b - r) / a) + c = 0 := by
        field_simp [ha]; linarith [hrsq]
      have heq : (-b + r) / a = (-b - r) / a := (huniq _ hroot1).trans (huniq _ hroot2).symm
      have hsub : 2 * r / a = 0 := by
        have := sub_eq_zero.mpr heq
        rw [← sub_div] at this
        simpa [sub_sub_cancel, two_mul] using this
      exact (div_ne_zero (mul_ne_zero two_ne_zero hrpos.ne') ha) hsub
  · intro hdisc
    refine ⟨-b / a, by field_simp [ha]; linarith, fun t ht ↦ ?_⟩
    have hsq : (a * t + b) ^ 2 = 0 := by linear_combination a * ht + hdisc
    have hlin : a * t + b = 0 := sq_eq_zero_iff.mp hsq
    rw [eq_div_iff ha]
    linarith

private lemma inv_fin2_symm_quadForm {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (hdet : A.det ≠ 0) (n : EuclideanSpace ℝ (Fin 2)) :
    A.det * ⟪n, A⁻¹.toEuclideanLin n⟫_ℝ =
      ⟪rot90.toEuclideanLin n, A.toEuclideanLin (rot90.toEuclideanLin n)⟫_ℝ := by
  have h10 := symm_entry hA
  have hdet_eq : A.det = A 0 0 * A 1 1 - A 0 1 ^ 2 := by rw [Matrix.det_fin_two, h10]; ring
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    (A.det)⁻¹ • !![A 1 1, -A 0 1; -A 0 1, A 0 0]
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · change (A * B) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      simp only [B, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.one_apply_eq]
      field_simp [hdet]; rw [hdet_eq]; ring
    · change (A * B) 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      simp only [B, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
      field_simp [hdet]; ring
    · change (A * B) 1 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      simp only [B, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      field_simp [hdet]; rw [h10]; ring
    · change (A * B) 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
      simp only [B, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.one_apply_eq]
      field_simp [hdet]; rw [hdet_eq, h10]; ring
  have hinv : A⁻¹ = B := Matrix.inv_eq_right_inv hAB
  rw [hinv, quadForm_fin2, quadForm_fin2]
  simp only [B, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    rot90_toEuclideanLin_zero, rot90_toEuclideanLin_one, h10]
  field_simp [hdet]
  ring

/-- **Lemma 2.10** (`lemma:conic line tangency condition`): a line
$L = \{x : \langle n, x \rangle = b\}$ ($n \ne 0$) is tangent to a centered ellipse or hyperbola
$H = \{x : (x - c)^\top A (x - c) = 1\}$ (with symmetric nonsingular $A$) if and only if
$n^\top A^{-1} n = (b - n^\top c)^2$. -/
theorem isTangent_centered_iff {L H : Set (EuclideanSpace ℝ (Fin 2))}
    {n c : EuclideanSpace ℝ (Fin 2)} {b : ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hn : n ≠ 0) (hL : L = {x | ⟪n, x⟫_ℝ = b})
    (hA : A.IsSymm) (hdet : A.det ≠ 0)
    (hH : H = {x | ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ = 1})
    (hEH : IsEllipse H ∨ IsHyperbola H) :
    IsTangent L H ↔ ⟪n, A⁻¹.toEuclideanLin n⟫_ℝ = (b - ⟪n, c⟫_ℝ) ^ 2 := by
  subst hL
  subst hH
  let v : EuclideanSpace ℝ (Fin 2) := rot90.toEuclideanLin n
  have hv0 : v ≠ 0 := rot90_ne_zero hn
  have hnsq : 0 < n 0 ^ 2 + n 1 ^ 2 := sum_sq_pos_of_ne_zero hn
  let u : EuclideanSpace ℝ (Fin 2) := c + ((b - ⟪n, c⟫_ℝ) / (n 0 ^ 2 + n 1 ^ 2)) • n
  have hL_param : ({x : EuclideanSpace ℝ (Fin 2) | ⟪n, x⟫_ℝ = b} : Set _) =
      {x | ∃ t : ℝ, x = u + t • v} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx
      refine ⟨⟪v, x - u⟫_ℝ / (n 0 ^ 2 + n 1 ^ 2), ?_⟩
      have hnxu : ⟪n, x - u⟫_ℝ = 0 := by
        rw [inner_sub_right, hx, inner_add_right, inner_smul_right]
        have hnn : ⟪n, n⟫_ℝ = n 0 ^ 2 + n 1 ^ 2 := by rw [inner_fin2]; ring
        rw [hnn, div_mul_cancel₀ _ hnsq.ne']; ring
      rw [inner_fin2] at hnxu
      refine fin2_ext ?_ ?_
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_fin2, v,
          rot90_toEuclideanLin_zero, rot90_toEuclideanLin_one, PiLp.sub_apply] at hnxu ⊢
        field_simp [hnsq.ne']
        linear_combination n 0 * hnxu
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_fin2, v,
          rot90_toEuclideanLin_zero, rot90_toEuclideanLin_one, PiLp.sub_apply] at hnxu ⊢
        field_simp [hnsq.ne']
        linear_combination n 1 * hnxu
    · rintro ⟨t, rfl⟩
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
      have hnn : ⟪n, n⟫_ℝ = n 0 ^ 2 + n 1 ^ 2 := by rw [inner_fin2]; ring
      have hnv : ⟪n, v⟫_ℝ = 0 := by
        rw [inner_fin2]; simp [v, rot90_toEuclideanLin_zero, rot90_toEuclideanLin_one]; ring
      rw [hnn, hnv, div_mul_cancel₀ _ hnsq.ne']
      ring
  have hdir_iff : IsDirectedAlong {x | ⟪n, x⟫_ℝ = b}
      {x | ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ = 1} ↔ ⟪v, A.toEuclideanLin v⟫_ℝ = 0 := by
    rw [hL_param]
    exact isDirectedAlong_of_centered hv0 hA hdet rfl hEH
  have hinv_id := inv_fin2_symm_quadForm hA hdet n
  by_cases hdir : IsDirectedAlong {x | ⟪n, x⟫_ℝ = b}
      {x | ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ = 1}
  · have hvA0 : ⟪v, A.toEuclideanLin v⟫_ℝ = 0 := hdir_iff.mp hdir
    have hnAn0 : ⟪n, A⁻¹.toEuclideanLin n⟫_ℝ = 0 :=
      (mul_eq_zero.mp (hinv_id.trans hvA0)).resolve_left hdet
    have hnotPar : ¬ IsParabola {x | ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ = 1} := by
      rcases hEH with hE | hHyp
      · exact isEllipse_not_isParabola hE
      · exact isHyperbola_not_isParabola hHyp
    have hHyp : IsHyperbola {x | ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ = 1} := by
      rw [isDirectedAlong_iff] at hdir
      rcases hdir with ⟨hHyp, _⟩ | ⟨hPar, _⟩
      · exact hHyp
      · exact absurd hPar hnotPar
    have hne : ({x : EuclideanSpace ℝ (Fin 2) |
        ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ = 1}).Nonempty :=
      (isConic_iff.mp (isHyperbola_isConic hHyp)).1
    have hc : IsCenter {x | ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ = 1} c :=
      (isCenter_of_centered_quadForm hne hA hdet rfl).1
    obtain ⟨L', hL'asy, hpar⟩ : ∃ L',
        IsAsymptote {x | ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ = 1} L' ∧
        AreParallelLines {x | ⟪n, x⟫_ℝ = b} L' := by
      rw [isDirectedAlong_iff] at hdir
      exact (hdir.resolve_right (fun h ↦ hnotPar h.1)).2
    have hcL' : c ∈ L' := mem_of_isAsymptote_of_isCenter hHyp hc hL'asy
    rw [isTangent_iff, hnAn0]
    simp only [hdir, not_true_eq_false, and_false, false_or, hHyp, true_and]
    constructor
    · intro hasy
      have hcL : c ∈ ({x : EuclideanSpace ℝ (Fin 2) | ⟪n, x⟫_ℝ = b} : Set _) :=
        mem_of_isAsymptote_of_isCenter hHyp hc hasy
      simp only [Set.mem_ofPred_eq] at hcL
      rw [hcL, sub_self, zero_pow two_ne_zero]
    · intro hsq
      have hbc : b - ⟪n, c⟫_ℝ = 0 := sq_eq_zero_iff.mp hsq.symm
      have hcL : c ∈ ({x : EuclideanSpace ℝ (Fin 2) | ⟪n, x⟫_ℝ = b} : Set _) := by
        simp only [Set.mem_ofPred_eq]; linarith
      have hLeq : {x : EuclideanSpace ℝ (Fin 2) | ⟪n, x⟫_ℝ = b} = L' :=
        eq_of_areParallelLines_of_mem hpar hcL hcL'
      rwa [hLeq]
  · have hvAne : ⟪v, A.toEuclideanLin v⟫_ℝ ≠ 0 := mt hdir_iff.mpr hdir
    have hnotAsy : ¬ (IsHyperbola {x | ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ = 1} ∧
        IsAsymptote {x | ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ = 1} {x | ⟪n, x⟫_ℝ = b}) := by
      rintro ⟨hHyp, hasy⟩
      apply hdir
      rw [isDirectedAlong_iff]
      exact Or.inl ⟨hHyp, {x | ⟪n, x⟫_ℝ = b}, hasy,
        areParallelLines_refl (isAsymptote_iff.mp hasy).1⟩
    rw [isTangent_iff]
    simp only [hdir, not_false_eq_true, and_true, hnotAsy, or_false]
    let k : ℝ := (b - ⟪n, c⟫_ℝ) / (n 0 ^ 2 + n 1 ^ 2)
    let aQ : ℝ := ⟪v, A.toEuclideanLin v⟫_ℝ
    let bQ : ℝ := k * ⟪v, A.toEuclideanLin n⟫_ℝ
    let cQ : ℝ := k ^ 2 * ⟪n, A.toEuclideanLin n⟫_ℝ - 1
    have h10 := symm_entry hA
    have hquad_t : ∀ t : ℝ,
        ⟪u + t • v - c, A.toEuclideanLin (u + t • v - c)⟫_ℝ - 1 =
          aQ * t ^ 2 + 2 * bQ * t + cQ := by
      intro t
      have hsub : u + t • v - c = k • n + t • v :=
        fin2_ext (by simp [u, k]; ring) (by simp [u, k]; ring)
      rw [hsub, quadForm_fin2, h10]
      simp only [aQ, bQ, cQ, inner_fin2, toEuclideanLin_apply_zero,
        toEuclideanLin_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h10]
      ring
    have hex_iff :
        (∃! x, x ∈ ({x | ⟪n, x⟫_ℝ = b} : Set _) ∩
          {x | ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ = 1}) ↔
        (∃! t : ℝ, aQ * t ^ 2 + 2 * bQ * t + cQ = 0) := by
      rw [hL_param]
      have hinj : Function.Injective (fun t : ℝ ↦ u + t • v) := fun t₁ t₂ h ↦ by
        have hsub : (t₁ - t₂) • v = 0 := by
          rw [sub_smul]
          have := congrArg (· - u) h
          simp only [add_sub_cancel_left] at this
          exact sub_eq_zero.mpr this
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv0)
      constructor
      · rintro ⟨x₀, ⟨⟨t₀, rfl⟩, hxH⟩, huniq⟩
        refine ⟨t₀, ?_, fun t ht ↦ hinj (huniq (u + t • v) ⟨⟨t, rfl⟩, ?_⟩)⟩
        · simp only [Set.mem_ofPred_eq] at hxH
          linarith [hquad_t t₀]
        · simp only [Set.mem_ofPred_eq]
          linarith [hquad_t t]
      · rintro ⟨t₀, ht₀, huniq⟩
        refine ⟨u + t₀ • v, ⟨⟨t₀, rfl⟩, ?_⟩, ?_⟩
        · simp only [Set.mem_ofPred_eq]
          linarith [hquad_t t₀]
        · rintro x ⟨⟨t, rfl⟩, hxH⟩
          simp only [Set.mem_ofPred_eq] at hxH
          rw [huniq t (by linarith [hquad_t t])]
    rw [hex_iff, existsUnique_quadratic_root_iff hvAne]
    have hdisc_id : bQ ^ 2 - aQ * cQ =
        A.det * (⟪n, A⁻¹.toEuclideanLin n⟫_ℝ - (b - ⟪n, c⟫_ℝ) ^ 2) := by
      have hlagr : ⟪v, A.toEuclideanLin n⟫_ℝ ^ 2 -
          ⟪n, A.toEuclideanLin n⟫_ℝ * ⟪v, A.toEuclideanLin v⟫_ℝ =
          -A.det * (n 0 ^ 2 + n 1 ^ 2) ^ 2 := by
        have hv0_eq : v 0 = -n 1 := rot90_toEuclideanLin_zero n
        have hv1_eq : v 1 = n 0 := rot90_toEuclideanLin_one n
        rw [Matrix.det_fin_two, quadForm_fin2, quadForm_fin2, inner_fin2, hv0_eq, hv1_eq,
          toEuclideanLin_apply_zero, toEuclideanLin_apply_one, h10]
        ring
      have h1 : bQ ^ 2 - aQ * cQ =
          k ^ 2 * (⟪v, A.toEuclideanLin n⟫_ℝ ^ 2 -
            ⟪n, A.toEuclideanLin n⟫_ℝ * ⟪v, A.toEuclideanLin v⟫_ℝ) +
            ⟪v, A.toEuclideanLin v⟫_ℝ := by
        simp only [aQ, bQ, cQ]; ring
      rw [h1, hlagr, ← hinv_id]
      simp only [k]
      field_simp [hnsq.ne']
      ring
    rw [hdisc_id, mul_eq_zero, or_iff_right hdet, sub_eq_zero]

/-- **Corollary 2.11**: the line through distinct points $p \ne q$ is tangent to the unit circle
if and only if $(p_0 q_1 - p_1 q_0)^2 = \mathrm{dist}(p, q)^2$. -/
theorem isTangent_unitCircle_iff {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    IsTangent (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) unitCircle ↔
      (p 0 * q 1 - p 1 * q 0) ^ 2 = dist p q ^ 2 := by
  let n : EuclideanSpace ℝ (Fin 2) := rot90.toEuclideanLin (q - p)
  have hn0 : n ≠ 0 := rot90_ne_zero (sub_ne_zero.mpr hpq.symm)
  let b : ℝ := p 1 * q 0 - p 0 * q 1
  have hL : (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) = {x | ⟪n, x⟫_ℝ = b} := by
    have hparam : (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) = {x | ∃ t : ℝ, x = p + t • (q - p)} := by
      ext x
      simp only [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq,
        AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Set.mem_ofPred_eq]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by rw [← ht, add_comm]⟩, fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht, add_comm]⟩⟩
    rw [hparam]
    ext x
    simp only [Set.mem_ofPred_eq, inner_fin2, n, b, rot90_toEuclideanLin_zero,
      rot90_toEuclideanLin_one, PiLp.sub_apply]
    constructor
    · rintro ⟨t, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      ring
    · intro h
      have hcross : (q 0 - p 0) * (x 1 - p 1) - (q 1 - p 1) * (x 0 - p 0) = 0 := by linarith
      by_cases h0 : q 0 - p 0 = 0
      · have h1 : q 1 - p 1 ≠ 0 := fun h1 ↦ hpq (fin2_ext (by linarith) (by linarith))
        have hx0 : x 0 = p 0 := by
          rw [h0, zero_mul, zero_sub, neg_eq_zero] at hcross
          linarith [(mul_eq_zero.mp hcross).resolve_left h1]
        refine ⟨(x 1 - p 1) / (q 1 - p 1), fin2_ext ?_ ?_⟩
        · simp [h0, hx0]
        · simp [div_mul_cancel₀ _ h1]
      · refine ⟨(x 0 - p 0) / (q 0 - p 0), fin2_ext ?_ ?_⟩
        · simp [div_mul_cancel₀ _ h0]
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
          field_simp [h0]
          linarith
  have hC : unitCircle =
      {x | ⟪x - 0, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (x - 0)⟫_ℝ = 1} := by
    ext x
    simp only [mem_unitCircle_iff, Set.mem_ofPred_eq, sub_zero, quadForm_fin2,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring_nf
  have hEll : IsEllipse unitCircle := isEllipse_iff.mpr ⟨AffineEquiv.refl ℝ _, by simp⟩
  rw [isTangent_centered_iff hn0 hL Matrix.isSymm_one (by simp) hC (Or.inl hEll)]
  rw [inv_one, inner_zero_right, sub_zero, eq_comm]
  have hnn : ⟪n, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin n⟫_ℝ = dist p q ^ 2 := by
    rw [quadForm_fin2, dist_sq_fin2]
    simp only [n, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), rot90_toEuclideanLin_zero,
      rot90_toEuclideanLin_one, PiLp.sub_apply]
    ring
  rw [hnn]
  have hb_sq : b ^ 2 = (p 0 * q 1 - p 1 * q 0) ^ 2 := by simp only [b]; ring
  rw [hb_sq]

/-! ### Proposition 2.12 (`prop:affine trans properties`) -/

/-- **Proposition 2.12 (1)**: every invertible affine transformation is bijective and its inverse
is an affine transformation $x \mapsto A x + b$ with invertible $A$. -/
theorem affineEquiv_symm_isAffine
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    Function.Bijective φ ∧
      ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
        IsUnit A.det ∧ ∀ x, φ.symm x = A.toEuclideanLin x + b :=
  ⟨φ.bijective, affineEquiv_eq_matrix_add φ.symm⟩

/-- **Proposition 2.12 (4a)**: invertible affine transformations preserve collinearity of three
planar points. -/
theorem collinear_image_affineEquiv_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (p q r : EuclideanSpace ℝ (Fin 2)) :
    Collinear ℝ ({φ p, φ q, φ r} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hdet : LinearMap.det φ.toAffineMap.linear ≠ 0 := by
    intro h0
    have h1 : LinearMap.det (φ.symm.linear.toLinearMap.comp φ.linear.toLinearMap) = 1 := by simp
    rw [LinearMap.det_comp] at h1
    change LinearMap.det φ.linear.toLinearMap = 0 at h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  rw [← not_iff_not, ← affineIndependent_iff_not_collinear_set,
    ← affineIndependent_iff_not_collinear_set,
    ← EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent,
    ← EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent]
  change EuclideanGeometry.stdPlaneOrientation.areaForm
    (φ.toAffineMap q -ᵥ φ.toAffineMap p) (φ.toAffineMap r -ᵥ φ.toAffineMap p) ≠ 0 ↔ _
  rw [← AffineMap.linear_apply_vsub, ← AffineMap.linear_apply_vsub,
    EuclideanGeometry.stdPlaneOrientation.areaForm_comp_linearMap, mul_ne_zero_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hdet, h⟩⟩

/-- **Proposition 2.12 (4b)**: invertible affine transformations commute with midpoints. -/
theorem midpoint_image_affineEquiv
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (p q : EuclideanSpace ℝ (Fin 2)) :
    φ (midpoint ℝ p q) = midpoint ℝ (φ p) (φ q) := by
  rw [← AffineEquiv.coe_toAffineMap, AffineMap.map_midpoint]

/-- **Proposition 2.12 (4b, equivalence form)**: $\varphi(r)$ is the midpoint of $\varphi(p)$ and
$\varphi(q)$ if and only if $r$ is the midpoint of $p$ and $q$. -/
theorem midpoint_image_affineEquiv_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (p q r : EuclideanSpace ℝ (Fin 2)) :
    φ r = midpoint ℝ (φ p) (φ q) ↔ r = midpoint ℝ p q := by
  rw [← midpoint_image_affineEquiv φ p q]
  exact φ.injective.eq_iff

/-- **Proposition 2.12 (5)**: invertible affine transformations preserve line-conic tangency. -/
theorem isTangent_image_affineEquiv_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (L H : Set (EuclideanSpace ℝ (Fin 2))) :
    IsTangent (φ '' L) (φ '' H) ↔ IsTangent L H := by
  rw [isTangent_iff, isTangent_iff, isDirectedAlong_image_affineEquiv_iff,
    isHyperbola_image_affineEquiv_iff, isAsymptote_image_affineEquiv_iff]
  have huniq : (∃! y, y ∈ φ '' L ∩ φ '' H) ↔ (∃! x, x ∈ L ∩ H) := by
    rw [← Set.image_inter φ.injective]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, hx, fun x' hx' ↦ φ.injective (hy (φ x') ⟨x', hx', rfl⟩)⟩
    · rintro ⟨x, hx, hx'⟩
      refine ⟨φ x, ⟨x, hx, rfl⟩, ?_⟩
      rintro y ⟨x₁, hx₁, rfl⟩
      rw [hx' x₁ hx₁]
  rw [huniq]

/-- Tangency of a conic to all four extended sides of a quadrilateral is affine invariant. -/
theorem isTangentToQuad_map_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) (H : Set (EuclideanSpace ℝ (Fin 2))) :
    IsTangentToQuad (Q.map φ.toAffineMap) (φ '' H) ↔ IsTangentToQuad Q H := by
  rw [isTangentToQuad_iff, isTangentToQuad_iff]
  refine forall_congr' fun i ↦ ?_
  rw [extSide_map, isTangent_image_affineEquiv_iff]

/-- **Proposition 2.12** (`prop:affine trans properties`): bundled summary of parts 1–5 for an
invertible affine transformation $\varphi$, points $p, q, r, c$, lines $L, L_1, L_2$, and conic
$H$. -/
theorem affineTrans_properties
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (p q r c : EuclideanSpace ℝ (Fin 2))
    (L L₁ L₂ H : Set (EuclideanSpace ℝ (Fin 2)))
    (hL : IsLine L) (hH : IsConic H) :
    (Function.Bijective φ ∧
      ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
        IsUnit A.det ∧ ∀ x, φ.symm x = A.toEuclideanLin x + b) ∧
    IsLine (φ '' L) ∧
    (IsConic (φ '' H) ∧
      (IsEllipse (φ '' H) ↔ IsEllipse H) ∧
      (IsHyperbola (φ '' H) ↔ IsHyperbola H) ∧
      (IsParabola (φ '' H) ↔ IsParabola H) ∧
      (IsCenter (φ '' H) (φ c) ↔ IsCenter H c) ∧
      ((IsAsymptote (φ '' H) (φ '' L₁) ↔ IsAsymptote H L₁) ∧
        (IsAsymptote (φ '' H) (φ '' L₂) ↔ IsAsymptote H L₂))) ∧
    ((Collinear ℝ ({φ p, φ q, φ r} : Set (EuclideanSpace ℝ (Fin 2))) ↔
        Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (φ r = midpoint ℝ (φ p) (φ q) ↔ r = midpoint ℝ p q)) ∧
    (IsTangent (φ '' L) (φ '' H) ↔ IsTangent L H) :=
  ⟨affineEquiv_symm_isAffine φ,
    (isLine_image_affineEquiv_iff φ L).mpr hL,
    ⟨(isConic_image_affineEquiv_iff φ H).mpr hH,
      isEllipse_image_affineEquiv_iff φ H,
      isHyperbola_image_affineEquiv_iff φ H,
      isParabola_image_affineEquiv_iff φ H,
      isCenter_image_affineEquiv_iff φ H c,
      ⟨isAsymptote_image_affineEquiv_iff φ H L₁, isAsymptote_image_affineEquiv_iff φ H L₂⟩⟩,
    ⟨collinear_image_affineEquiv_iff φ p q r, midpoint_image_affineEquiv_iff φ p q r⟩,
    isTangent_image_affineEquiv_iff φ L H⟩

end Papers.arxiv_2211_09764
