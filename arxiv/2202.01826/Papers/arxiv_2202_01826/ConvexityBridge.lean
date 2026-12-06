module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Garcia, Isaac Weintraub, David W.
   Casbeer, Meir Pachter, "Optimal Strategies for the Game of Protecting a Plane in 3-D",
   arXiv:2202.01826v1, https://arxiv.org/abs/2202.01826. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_01826.Defs
import Mathlib.Analysis.Convex.Combination

/-!
# Barycentric Non-Degeneracy and Interior Sign Bridge

Formalizes the barycentric representation on the projected pursuer triangle `ℋ_{xy}`,
non-degeneracy of `Λ(x)` on `ℛ_p ∩ ℬ_{xy}`, and automatic positivity of `ν_E(x) / Λ(x)` and
`ν_i(x) / Λ(x)` on `int(ℛ_p ∩ ℬ_{xy})` for `arXiv:2202.01826v1`.

## Main declarations

- `nuE_div_detLambda_pos_of_mem_pursuerWinRegion_inter_barrierCylinder`: proves `Λ(x) ≠ 0`,
  `0 < ν_E(x) / Λ(x)`, and `0 ≤ ν_i(x) / Λ(x)` for `x ∈ ℛ_p ∩ ℬ_{xy}` when `ν_E(x) ≠ 0`.
- `nu_div_detLambda_pos_of_mem_interior`: derives `ν_E(x) ≠ 0`, `Λ(x) ≠ 0`, `0 < ν_E(x) / Λ(x)`,
  and `0 < ν_i(x) / Λ(x)` (`i = 1, 2, 3`) directly from `x ∈ interior (ℛ_p ∩ ℬ_{xy})`.

## Source correspondence

- `GPlane3D.tex`: Sections III–IV (lines 265–555).
-/

public section

namespace Papers.arxiv_2202_01826

private lemma point3_norm_sq_cb (p : Point3) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [sq]

private lemma exists_barycentric_of_mem_projectedConvexHull {p : Fin 3 → Point3} {q : Point2}
    (hq : q ∈ projectedConvexHull p) :
    ∃ l0 l1 l2 : ℝ, 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ l0 + l1 + l2 = 1 ∧
      q 0 = l0 * p 0 0 + l1 * p 1 0 + l2 * p 2 0 ∧
      q 1 = l0 * p 0 1 + l1 * p 1 1 + l2 * p 2 1 := by
  rw [projectedConvexHull_def, mem_convexHull_iff_exists_fintype] at hq
  rcases hq with ⟨ι, _, w, z, hw_nonneg, hw_sum, hz_mem, hcenter⟩
  have hz_cases : ∀ k : ι,
      z k = projXY (p 0) ∨ z k = projXY (p 1) ∨ z k = projXY (p 2) := fun k ↦ by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hz_mem k
  classical
  let l0 : ℝ := ∑ k : ι, if z k = projXY (p 0) then w k else 0
  let l1 : ℝ := ∑ k : ι, if z k = projXY (p 0) then 0
    else if z k = projXY (p 1) then w k else 0
  let l2 : ℝ := ∑ k : ι, if z k = projXY (p 0) then 0
    else if z k = projXY (p 1) then 0 else w k
  have hsum : l0 + l1 + l2 = 1 := by
    dsimp [l0, l1, l2]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hpt : ∀ k : ι,
        (if z k = projXY (p 0) then w k else 0) +
          (if z k = projXY (p 0) then 0 else if z k = projXY (p 1) then w k else 0) +
          (if z k = projXY (p 0) then 0 else if z k = projXY (p 1) then 0 else w k) =
        w k := fun k ↦ by split_ifs <;> ring
    simp_rw [hpt, hw_sum]
  have hq0 : q 0 = l0 * p 0 0 + l1 * p 1 0 + l2 * p 2 0 := by
    have hj : q 0 = ∑ k : ι, w k * (z k 0) := by
      have h0 := congrArg (fun r : Point2 ↦ r 0) hcenter
      simpa [Finset.centerMass, hw_sum, PiLp.smul_apply, smul_eq_mul] using h0.symm
    rw [hj]; dsimp [l0, l1, l2]; simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases hz_cases k with h0 | h1 | h2
    · simp [h0]
    · by_cases h01 : projXY (p 1) = projXY (p 0)
      · have h0 : z k = projXY (p 0) := h1.trans h01
        have hp01 : p 1 0 = p 0 0 := by simpa using congrArg (fun r : Point2 ↦ r 0) h01
        simp [h0, hp01]
      · simp [h1, h01]
    · by_cases h02 : projXY (p 2) = projXY (p 0)
      · have h0 : z k = projXY (p 0) := h2.trans h02
        have hp02 : p 2 0 = p 0 0 := by simpa using congrArg (fun r : Point2 ↦ r 0) h02
        simp [h0, hp02]
      · by_cases h12 : projXY (p 2) = projXY (p 1)
        · have h1 : z k = projXY (p 1) := h2.trans h12
          have h01' : projXY (p 1) ≠ projXY (p 0) := fun h ↦ h02 (h12.trans h)
          have hp12 : p 2 0 = p 1 0 := by simpa using congrArg (fun r : Point2 ↦ r 0) h12
          simp [h1, h01', hp12]
        · simp [h2, h02, h12]
  have hq1 : q 1 = l0 * p 0 1 + l1 * p 1 1 + l2 * p 2 1 := by
    have hj : q 1 = ∑ k : ι, w k * (z k 1) := by
      have h0 := congrArg (fun r : Point2 ↦ r 1) hcenter
      simpa [Finset.centerMass, hw_sum, PiLp.smul_apply, smul_eq_mul] using h0.symm
    rw [hj]; dsimp [l0, l1, l2]; simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases hz_cases k with h0 | h1 | h2
    · simp [h0]
    · by_cases h01 : projXY (p 1) = projXY (p 0)
      · have h0 : z k = projXY (p 0) := h1.trans h01
        have hp01 : p 1 1 = p 0 1 := by simpa using congrArg (fun r : Point2 ↦ r 1) h01
        simp [h0, hp01]
      · simp [h1, h01]
    · by_cases h02 : projXY (p 2) = projXY (p 0)
      · have h0 : z k = projXY (p 0) := h2.trans h02
        have hp02 : p 2 1 = p 0 1 := by simpa using congrArg (fun r : Point2 ↦ r 1) h02
        simp [h0, hp02]
      · by_cases h12 : projXY (p 2) = projXY (p 1)
        · have h1 : z k = projXY (p 1) := h2.trans h12
          have h01' : projXY (p 1) ≠ projXY (p 0) := fun h ↦ h02 (h12.trans h)
          have hp12 : p 2 1 = p 1 1 := by simpa using congrArg (fun r : Point2 ↦ r 1) h12
          simp [h1, h01', hp12]
        · simp [h2, h02, h12]
  refine ⟨l0, l1, l2, ?_, ?_, ?_, hsum, hq0, hq1⟩
  · exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hw_nonneg k; exact le_rfl]
  · exact Finset.sum_nonneg fun k _ ↦ by
      split_ifs <;> [exact le_rfl; exact hw_nonneg k; exact le_rfl]
  · exact Finset.sum_nonneg fun k _ ↦ by
      split_ifs <;> [exact le_rfl; exact le_rfl; exact hw_nonneg k]

private lemma barycentric_of_mem_projectedConvexHull {x : State}
    (hnuE : nuE x ≠ 0) (hxy : projXY x.1 ∈ projectedConvexHull x.2) :
    0 ≤ nu x 0 / nuE x ∧ 0 ≤ nu x 1 / nuE x ∧ 0 ≤ nu x 2 / nuE x ∧
    nu x 0 / nuE x + nu x 1 / nuE x + nu x 2 / nuE x = 1 ∧
    x.1 0 = (nu x 0 / nuE x) * x.2 0 0 + (nu x 1 / nuE x) * x.2 1 0 +
      (nu x 2 / nuE x) * x.2 2 0 ∧
    x.1 1 = (nu x 0 / nuE x) * x.2 0 1 + (nu x 1 / nuE x) * x.2 1 1 +
      (nu x 2 / nuE x) * x.2 2 1 := by
  rcases exists_barycentric_of_mem_projectedConvexHull hxy with
    ⟨l0, l1, l2, hl0, hl1, hl2, hsum, hx0, hx1⟩
  simp only [projXY_apply_zero] at hx0
  simp only [projXY_apply_one] at hx1
  have h0 : l0 = nu x 0 / nuE x := by
    rw [eq_div_iff hnuE]
    have h2 : l2 = 1 - l0 - l1 := by linarith
    simp only [nu_zero, nuE_def, hx0, hx1, h2]; ring
  have h1 : l1 = nu x 1 / nuE x := by
    rw [eq_div_iff hnuE]
    have h2 : l2 = 1 - l0 - l1 := by linarith
    simp only [nu_one, nuE_def, hx0, hx1, h2]; ring
  have h2 : l2 = nu x 2 / nuE x := by
    rw [eq_div_iff hnuE]
    have h0' : l0 = 1 - l1 - l2 := by linarith
    simp only [nu_two, nuE_def, hx0, hx1, h0']; ring
  rw [← h0, ← h1, ← h2]
  exact ⟨hl0, hl1, hl2, hsum, hx0, hx1⟩

private lemma barrierCenter_dist_sq_eq_of_ne {x : State} (hnuE : nuE x ≠ 0) (i : Fin 3) :
    ‖x.2 i - barrierCenter x‖ ^ 2 = barrierRadiusSq x := by
  have h2nu : 2 * nuE x ≠ 0 := mul_ne_zero two_ne_zero hnuE
  simp only [point3_norm_sq_cb, PiLp.sub_apply, barrierCenter_apply_zero,
    barrierCenter_apply_one, barrierCenter_apply_two, sub_zero, barrierRadiusSq_def,
    barrierCenterX_def, barrierCenterY_def]
  field_simp
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nuE_def] <;> ring

/-- **Barycentric sign and non-degeneracy bridge on `ℛ_p ∩ ℬ_{xy}`**: whenever `ν_E(x) ≠ 0` and
`x ∈ ℛ_p ∩ ℬ_{xy}`, we have `Λ(x) ≠ 0`, `0 < ν_E(x) / Λ(x)`, and `0 ≤ ν_i(x) / Λ(x)` for
`i = 1, 2, 3`. -/
theorem nuE_div_detLambda_pos_of_mem_pursuerWinRegion_inter_barrierCylinder {x : State}
    (hnuE : nuE x ≠ 0) (hRp : x ∈ pursuerWinRegion) (hBxy : x ∈ barrierCylinderSet) :
    detLambda x ≠ 0 ∧ 0 < nuE x / detLambda x ∧ ∀ i : Fin 3, 0 ≤ nu x i / detLambda x := by
  rcases (mem_barrierCylinderSet_iff x).mp hBxy with ⟨hzE, hxy⟩
  rcases barycentric_of_mem_projectedConvexHull hnuE hxy with
    ⟨hl0, hl1, hl2, hlsum, hx0, hx1⟩
  set l0 := nu x 0 / nuE x
  set l1 := nu x 1 / nuE x
  set l2 := nu x 2 / nuE x
  set zbar := l0 * x.2 0 2 + l1 * x.2 1 2 + l2 * x.2 2 2
  have hdet_eq : detLambda x = nuE x * (x.1 2 - zbar) := by
    have h2 : l2 = 1 - l0 - l1 := by linarith
    simp only [detLambda_def, nuE_def, hx0, hx1, zbar, h2]; ring
  have hr : ∀ i : Fin 3, barrierRadiusSq x =
      (x.2 i 0 - barrierCenterX x) ^ 2 + (x.2 i 1 - barrierCenterY x) ^ 2 + (x.2 i 2) ^ 2 := by
    intro i
    have h := barrierCenter_dist_sq_eq_of_ne hnuE i
    simp only [point3_norm_sq_cb, PiLp.sub_apply, barrierCenter_apply_zero,
      barrierCenter_apply_one, barrierCenter_apply_two, sub_zero] at h
    exact h.symm
  have hbar_le : barrierFn x ≤ x.1 2 ^ 2 - zbar ^ 2 := by
    have h2 : l2 = 1 - l0 - l1 := by linarith
    have hdiff_x :
        l0 * (x.2 0 0 - barrierCenterX x) ^ 2 + l1 * (x.2 1 0 - barrierCenterX x) ^ 2 +
          l2 * (x.2 2 0 - barrierCenterX x) ^ 2 - (x.1 0 - barrierCenterX x) ^ 2 =
        l0 * l1 * (x.2 0 0 - x.2 1 0) ^ 2 + l1 * l2 * (x.2 1 0 - x.2 2 0) ^ 2 +
          l2 * l0 * (x.2 2 0 - x.2 0 0) ^ 2 := by rw [hx0, h2]; ring
    have hdiff_y :
        l0 * (x.2 0 1 - barrierCenterY x) ^ 2 + l1 * (x.2 1 1 - barrierCenterY x) ^ 2 +
          l2 * (x.2 2 1 - barrierCenterY x) ^ 2 - (x.1 1 - barrierCenterY x) ^ 2 =
        l0 * l1 * (x.2 0 1 - x.2 1 1) ^ 2 + l1 * l2 * (x.2 1 1 - x.2 2 1) ^ 2 +
          l2 * l0 * (x.2 2 1 - x.2 0 1) ^ 2 := by rw [hx1, h2]; ring
    have hdiff_z :
        l0 * (x.2 0 2) ^ 2 + l1 * (x.2 1 2) ^ 2 + l2 * (x.2 2 2) ^ 2 - zbar ^ 2 =
        l0 * l1 * (x.2 0 2 - x.2 1 2) ^ 2 + l1 * l2 * (x.2 1 2 - x.2 2 2) ^ 2 +
          l2 * l0 * (x.2 2 2 - x.2 0 2) ^ 2 := by dsimp [zbar]; rw [h2]; ring
    have hx_nn : 0 ≤ l0 * l1 * (x.2 0 0 - x.2 1 0) ^ 2 +
        l1 * l2 * (x.2 1 0 - x.2 2 0) ^ 2 + l2 * l0 * (x.2 2 0 - x.2 0 0) ^ 2 := by positivity
    have hy_nn : 0 ≤ l0 * l1 * (x.2 0 1 - x.2 1 1) ^ 2 +
        l1 * l2 * (x.2 1 1 - x.2 2 1) ^ 2 + l2 * l0 * (x.2 2 1 - x.2 0 1) ^ 2 := by positivity
    have hz_nn : 0 ≤ l0 * l1 * (x.2 0 2 - x.2 1 2) ^ 2 +
        l1 * l2 * (x.2 1 2 - x.2 2 2) ^ 2 + l2 * l0 * (x.2 2 2 - x.2 0 2) ^ 2 := by positivity
    have hr_comb : barrierRadiusSq x =
        l0 * barrierRadiusSq x + l1 * barrierRadiusSq x + l2 * barrierRadiusSq x := by
      calc barrierRadiusSq x = (l0 + l1 + l2) * barrierRadiusSq x := by rw [hlsum, one_mul]
        _ = _ := by ring
    have hl0r : l0 * barrierRadiusSq x = l0 * ((x.2 0 0 - barrierCenterX x) ^ 2 +
        (x.2 0 1 - barrierCenterY x) ^ 2 + (x.2 0 2) ^ 2) := by rw [hr 0]
    have hl1r : l1 * barrierRadiusSq x = l1 * ((x.2 1 0 - barrierCenterX x) ^ 2 +
        (x.2 1 1 - barrierCenterY x) ^ 2 + (x.2 1 2) ^ 2) := by rw [hr 1]
    have hl2r : l2 * barrierRadiusSq x = l2 * ((x.2 2 0 - barrierCenterX x) ^ 2 +
        (x.2 2 1 - barrierCenterY x) ^ 2 + (x.2 2 2) ^ 2) := by rw [hr 2]
    rw [barrierFn_def, hr_comb, hl0r, hl1r, hl2r]
    linarith
  have hBpos : 0 < barrierFn x := (mem_pursuerWinRegion_iff x).mp hRp
  have hz_diff_pos : 0 < x.1 2 - zbar := by
    by_contra hle
    have h1 : x.1 2 ≤ zbar := by linarith
    have h2 : x.1 2 ^ 2 ≤ zbar ^ 2 := by nlinarith
    linarith
  have hlam : detLambda x ≠ 0 := by
    rw [hdet_eq]; exact mul_ne_zero hnuE (ne_of_gt hz_diff_pos)
  have hnuE_pos : 0 < nuE x / detLambda x := by
    rw [hdet_eq, div_mul_cancel_left₀ hnuE]
    exact inv_pos.mpr hz_diff_pos
  refine ⟨hlam, hnuE_pos, fun i ↦ ?_⟩
  have hdiv : nu x i / detLambda x = (nu x i / nuE x) * (nuE x / detLambda x) := by
    field_simp
  rw [hdiv]
  fin_cases i
  · exact mul_nonneg hl0 (le_of_lt hnuE_pos)
  · exact mul_nonneg hl1 (le_of_lt hnuE_pos)
  · exact mul_nonneg hl2 (le_of_lt hnuE_pos)

/-- **Interior sign bridge on `int(ℛ_p ∩ ℬ_{xy})`**: on the interior of `ℛ_p ∩ ℬ_{xy}`,
non-collinearity (`ν_E(x) ≠ 0`), determinant non-degeneracy (`Λ(x) ≠ 0`), and strict positivity
`0 < ν_E(x) / Λ(x)` and `0 < ν_i(x) / Λ(x)` (`i = 1, 2, 3`) all hold automatically. -/
theorem nu_div_detLambda_pos_of_mem_interior {x : State}
    (hx : x ∈ interior (pursuerWinRegion ∩ barrierCylinderSet)) :
    nuE x ≠ 0 ∧ detLambda x ≠ 0 ∧ 0 < nuE x / detLambda x ∧
      ∀ i : Fin 3, 0 < nu x i / detLambda x := by
  have hx_mem : x ∈ pursuerWinRegion ∩ barrierCylinderSet := interior_subset hx
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨r, hr_pos, hball_sub⟩
  have hball_xy : Metric.ball (projXY x.1) r ⊆ projectedConvexHull x.2 := by
    intro q hq
    let p : Point3 := !₂[q 0, q 1, x.1 2]
    have hdist_sq : ‖p - x.1‖ ^ 2 = ‖q - projXY x.1‖ ^ 2 := by
      rw [point3_norm_sq_cb, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [p, sq]
    have hnorm_eq : ‖p - x.1‖ = ‖q - projXY x.1‖ := by
      nlinarith [norm_nonneg (p - x.1), norm_nonneg (q - projXY x.1)]
    have hnorm_lt : ‖p - x.1‖ < r := by
      rw [hnorm_eq]
      simpa [Metric.mem_ball, dist_eq_norm] using hq
    have hmem : (p, x.2) ∈ Metric.ball x r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (by simpa [dist_eq_norm] using hnorm_lt) (by simpa using hr_pos)
    have hproj : projXY p = q := by ext j; fin_cases j <;> simp [p]
    rw [← hproj]
    exact ((mem_barrierCylinderSet_iff (p, x.2)).mp (hball_sub hmem).2).2
  have hnuE : nuE x ≠ 0 := by
    intro h0
    have hf0 : ∀ q ∈ projectedConvexHull x.2,
        q 0 * (x.2 1 1 - x.2 2 1) + q 1 * (x.2 2 0 - x.2 1 0) +
          (x.2 1 0 * x.2 2 1 - x.2 2 0 * x.2 1 1) = 0 := by
      intro q hq
      rcases exists_barycentric_of_mem_projectedConvexHull hq with
        ⟨l0, l1, l2, _, _, _, hsum, hq0, hq1⟩
      have h2 : l2 = 1 - l0 - l1 := by linarith
      have halg :
          q 0 * (x.2 1 1 - x.2 2 1) + q 1 * (x.2 2 0 - x.2 1 0) +
            (x.2 1 0 * x.2 2 1 - x.2 2 0 * x.2 1 1) = l0 * nuE x := by
        simp only [hq0, hq1, h2, nuE_def]; ring
      rw [halg, h0, mul_zero]
    have hf1 : ∀ q ∈ projectedConvexHull x.2,
        q 0 * (x.2 2 1 - x.2 0 1) + q 1 * (x.2 0 0 - x.2 2 0) +
          (x.2 2 0 * x.2 0 1 - x.2 0 0 * x.2 2 1) = 0 := by
      intro q hq
      rcases exists_barycentric_of_mem_projectedConvexHull hq with
        ⟨l0, l1, l2, _, _, _, hsum, hq0, hq1⟩
      have h2 : l2 = 1 - l0 - l1 := by linarith
      have halg :
          q 0 * (x.2 2 1 - x.2 0 1) + q 1 * (x.2 0 0 - x.2 2 0) +
            (x.2 2 0 * x.2 0 1 - x.2 0 0 * x.2 2 1) = l1 * nuE x := by
        simp only [hq0, hq1, h2, nuE_def]; ring
      rw [halg, h0, mul_zero]
    let q0 : Point2 := projXY x.1
    let qx : Point2 := projXY x.1 + (r / 2) • !₂[1, 0]
    let qy : Point2 := projXY x.1 + (r / 2) • !₂[0, 1]
    have hq0_mem : q0 ∈ projectedConvexHull x.2 := hball_xy (Metric.mem_ball_self hr_pos)
    have hqx_mem : qx ∈ projectedConvexHull x.2 := by
      refine hball_xy ?_
      have hu : ‖(!₂[(1 : ℝ), 0] : Point2)‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        norm_num
      have hnorm : ‖(r / 2) • (!₂[(1 : ℝ), 0] : Point2)‖ < r := by
        rw [norm_smul, hu, Real.norm_of_nonneg (by positivity)]
        linarith
      simpa [qx, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hnorm
    have hqy_mem : qy ∈ projectedConvexHull x.2 := by
      refine hball_xy ?_
      have hu : ‖(!₂[(0 : ℝ), 1] : Point2)‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        norm_num
      have hnorm : ‖(r / 2) • (!₂[(0 : ℝ), 1] : Point2)‖ < r := by
        rw [norm_smul, hu, Real.norm_of_nonneg (by positivity)]
        linarith
      simpa [qy, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hnorm
    have hr2 : r / 2 ≠ 0 := by positivity
    have hy12 : x.2 1 1 = x.2 2 1 := by
      have hdiff := sub_eq_zero.mpr ((hf0 qx hqx_mem).trans (hf0 q0 hq0_mem).symm)
      simp only [q0, qx, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdiff
      have hmul : (r / 2) * (x.2 1 1 - x.2 2 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hr2)
    have hx21 : x.2 2 0 = x.2 1 0 := by
      have hdiff := sub_eq_zero.mpr ((hf0 qy hqy_mem).trans (hf0 q0 hq0_mem).symm)
      simp only [q0, qy, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdiff
      have hmul : (r / 2) * (x.2 2 0 - x.2 1 0) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hr2)
    have hy20 : x.2 2 1 = x.2 0 1 := by
      have hdiff := sub_eq_zero.mpr ((hf1 qx hqx_mem).trans (hf1 q0 hq0_mem).symm)
      simp only [q0, qx, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdiff
      have hmul : (r / 2) * (x.2 2 1 - x.2 0 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hr2)
    have hx02 : x.2 0 0 = x.2 2 0 := by
      have hdiff := sub_eq_zero.mpr ((hf1 qy hqy_mem).trans (hf1 q0 hq0_mem).symm)
      simp only [q0, qy, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdiff
      have hmul : (r / 2) * (x.2 0 0 - x.2 2 0) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hr2)
    rcases exists_barycentric_of_mem_projectedConvexHull hq0_mem with
      ⟨l0, l1, l2, _, _, _, hsum0, hq0_0, _⟩
    rcases exists_barycentric_of_mem_projectedConvexHull hqx_mem with
      ⟨m0, m1, m2, _, _, _, hsumx, hqx_0, _⟩
    have hq0_eq : q0 0 = x.2 0 0 := by
      calc q0 0 = l0 * x.2 0 0 + l1 * x.2 1 0 + l2 * x.2 2 0 := hq0_0
        _ = (l0 + l1 + l2) * x.2 0 0 := by rw [← hx21, ← hx02]; ring
        _ = x.2 0 0 := by rw [hsum0, one_mul]
    have hqx_eq : qx 0 = x.2 0 0 := by
      calc qx 0 = m0 * x.2 0 0 + m1 * x.2 1 0 + m2 * x.2 2 0 := hqx_0
        _ = (m0 + m1 + m2) * x.2 0 0 := by rw [← hx21, ← hx02]; ring
        _ = x.2 0 0 := by rw [hsumx, one_mul]
    have hstep : qx 0 = q0 0 + r / 2 := by simp [q0, qx]
    linarith
  rcases nuE_div_detLambda_pos_of_mem_pursuerWinRegion_inter_barrierCylinder
    hnuE hx_mem.1 hx_mem.2 with ⟨hlam, hnuE_pos, _⟩
  refine ⟨hnuE, hlam, hnuE_pos, fun i ↦ ?_⟩
  have hnu_pos : 0 < nu x i / nuE x := by
    let cx : ℝ := match i with
      | 0 => x.2 1 1 - x.2 2 1
      | 1 => x.2 2 1 - x.2 0 1
      | 2 => x.2 0 1 - x.2 1 1
    let cy : ℝ := match i with
      | 0 => x.2 2 0 - x.2 1 0
      | 1 => x.2 0 0 - x.2 2 0
      | 2 => x.2 1 0 - x.2 0 0
    have hc_ne : cx ^ 2 + cy ^ 2 ≠ 0 := by
      intro hc0
      have hcx : cx = 0 := by nlinarith [sq_nonneg cx, sq_nonneg cy]
      have hcy : cy = 0 := by nlinarith [sq_nonneg cx, sq_nonneg cy]
      apply hnuE
      fin_cases i
      · simp only [cx, cy] at hcx hcy
        simp only [nuE_def]
        have h1 : x.2 1 1 = x.2 2 1 := sub_eq_zero.mp hcx
        have h2 : x.2 2 0 = x.2 1 0 := sub_eq_zero.mp hcy
        rw [h1, h2]; ring
      · simp only [cx, cy] at hcx hcy
        simp only [nuE_def]
        have h1 : x.2 2 1 = x.2 0 1 := sub_eq_zero.mp hcx
        have h2 : x.2 0 0 = x.2 2 0 := sub_eq_zero.mp hcy
        rw [h1, h2]; ring
      · simp only [cx, cy] at hcx hcy
        simp only [nuE_def]
        have h1 : x.2 0 1 = x.2 1 1 := sub_eq_zero.mp hcx
        have h2 : x.2 1 0 = x.2 0 0 := sub_eq_zero.mp hcy
        rw [h1, h2]; ring
    let s : ℝ := cx / nuE x
    let t : ℝ := cy / nuE x
    have hst_pos : 0 < s ^ 2 + t ^ 2 := by
      have h1 : 0 < cx ^ 2 + cy ^ 2 := lt_of_le_of_ne (by positivity) hc_ne.symm
      have h2 : 0 < nuE x ^ 2 := sq_pos_of_ne_zero hnuE
      have hst : s ^ 2 + t ^ 2 = (cx ^ 2 + cy ^ 2) / nuE x ^ 2 := by dsimp [s, t]; ring
      rw [hst]; exact div_pos h1 h2
    let δ : ℝ := r / (2 * (|s| + |t| + 1))
    have hden_pos : 0 < 2 * (|s| + |t| + 1) := by positivity
    have hδ_pos : 0 < δ := div_pos hr_pos hden_pos
    let q : Point2 := projXY x.1 - δ • !₂[s, t]
    have hq_ball : q ∈ Metric.ball (projXY x.1) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : q - projXY x.1 = -(δ • !₂[s, t]) := by dsimp [q]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
      have hnorm_v : ‖(!₂[s, t] : Point2)‖ ≤ |s| + |t| := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ |s| + |t|)]
        refine Real.sqrt_le_sqrt ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Real.norm_eq_abs, sq_abs]
        nlinarith [abs_nonneg s, abs_nonneg t, sq_abs s, sq_abs t]
      have hbound : δ * ‖(!₂[s, t] : Point2)‖ ≤ δ * (|s| + |t|) :=
        mul_le_mul_of_nonneg_left hnorm_v (le_of_lt hδ_pos)
      have hbound2 : δ * (|s| + |t|) < r / 2 := by
        dsimp [δ]
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden_pos two_pos]
        nlinarith [abs_nonneg s, abs_nonneg t]
      linarith
    have hq_mem : q ∈ projectedConvexHull x.2 := hball_xy hq_ball
    let xq : State := (!₂[q 0, q 1, x.1 2], x.2)
    have hnuE_xq : nuE xq = nuE x := by simp only [nuE_def, xq]
    have hproj_xq : projXY xq.1 = q := by ext j; fin_cases j <;> simp [xq]
    have hxy_xq : projXY xq.1 ∈ projectedConvexHull xq.2 := by rw [hproj_xq]; exact hq_mem
    have hnn := barycentric_of_mem_projectedConvexHull (hnuE_xq ▸ hnuE) hxy_xq
    have hnonneg_i : 0 ≤ nu xq i / nuE x := by
      fin_cases i
      · exact hnuE_xq ▸ hnn.1
      · exact hnuE_xq ▸ hnn.2.1
      · exact hnuE_xq ▸ hnn.2.2.1
    have hshift : nu xq i / nuE x = nu x i / nuE x - δ * (s ^ 2 + t ^ 2) := by
      fin_cases i
      · dsimp [xq, q, s, t, cx, cy]
        simp only [nu_zero, projXY_apply_zero, projXY_apply_one,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp; ring
      · dsimp [xq, q, s, t, cx, cy]
        simp only [nu_one, projXY_apply_zero, projXY_apply_one,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp; ring
      · dsimp [xq, q, s, t, cx, cy]
        simp only [nu_two, projXY_apply_zero, projXY_apply_one,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp; ring
    linarith [mul_pos hδ_pos hst_pos]
  have hdiv : nu x i / detLambda x = (nu x i / nuE x) * (nuE x / detLambda x) := by
    field_simp
  rw [hdiv]
  exact mul_pos hnu_pos hnuE_pos

end Papers.arxiv_2202_01826
