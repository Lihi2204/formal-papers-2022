module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Garcia, Isaac Weintraub, David W.
   Casbeer, Meir Pachter, "Optimal Strategies for the Game of Protecting a Plane in 3-D",
   arXiv:2202.01826, https://arxiv.org/abs/2202.01826. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_01826.OptimalStrategies
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Real.Sqrt

/-!
# Barrier Surface, Game of Kind Solution, and Numerical Examples

Formalizes Sections IV–V of `arXiv:2202.01826`:
equidistance of the Barrier sphere center `(a(x), b(x), 0)` to the three pursuers, the closed-form
Barrier function `B(x)` and Barrier surface `ℬ = ℬ_{xy} ∩ ℬ_s` (Theorem 3, ),
the fixed-pursuer 3-D cross-section sphere `𝒞 = 𝒞_{xy} ∩ 𝒞_s` (Corollary 1), the barycentric
non-degeneracy guarantee `Λ(x) ≠ 0` on `ℛ_p ∩ ℬ_{xy}`, and verification of the paper's numerical
examples and proof-display erratum (`GPlane3D.tex` lines 374 and 383).

## Main declarations

- `barrierCenter_dist_sq_eq`, `barrierFn_eq_dist_sq_sub`: equidistance of `(a(x), b(x), 0)`
  to `P_1, P_2, P_3` and geometric characterization `B(x) = ‖x_E - (a, b, 0)‖₂² - r²`.
- `two_mul_detLambda_mul_valueFn_eq_nuE_mul_barrierFn`: exact polynomial identity
  `2 Λ(x) V(x) = ν_E(x) B(x)`.
- `barrierSurface_iff_valueFn_eq_zero`: Theorem 3, characterizing
  `ℬ = ℬ_{xy} ∩ ℬ_s` via `V(x) = 0`.
- `mem_barrierCrossSection_iff_mem_barrierSurface`, `barrierCrossSectionSphere_eq_sphere`:
  Corollary 1, identifying `𝒞` as the fixed-pursuer slice of `ℬ` and `𝒞_s` as the Euclidean
  sphere centered at `(a, b, 0)` of radius `r = √((x_1 - a)² + (y_1 - b)² + z_1²)`.
- `detLambda_ne_zero_of_mem_pursuerWinRegion_inter_barrierCylinder`: barycentric convexity
  theorem showing `ν_E(x) ≠ 0` and `x ∈ ℛ_p ∩ ℬ_{xy}` imply `Λ(x) ≠ 0`.
- `example1_center_and_radius`, `example2_joint_hypotheses`, `example4_greedy_suboptimal`,
  `errata_line374_counterexample`: concrete domain verification and erratum counterexample.

## Source correspondence

- `GPlane3D.tex`: Sections IV–V (,
  , Corollary 1, , lines 454–658).

## Formalization notes

- `errata_line374_counterexample`: exhibits on the coordinates of Example 2 that
  `μ_E ν_3 - ν_E μ_3 - (y_3 - y_1) Λ = 21624489 / 6250 = 3459.91824 ≠ 0`, whereas
  `μ_E ν_3 - ν_E μ_3 - (y_1 - y_2) Λ = 0` holds identically (`GPlane3D.tex` lines 374 and 383).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2202_01826

/-! ### Barrier Sphere Geometry and Theorem 3 -/

private lemma point3_norm_sq' (p : Point3) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [sq]

/-- Whenever `ν_E(x) ≠ 0`, the Barrier sphere center `(a(x), b(x), 0)` is equidistant from all
three pursuers `P_1, P_2, P_3` (`\eqref{eq:aPar}`). -/
theorem barrierCenter_dist_sq_eq {x : State} (hnuE : nuE x ≠ 0) (i : Fin 3) :
    ‖x.2 i - barrierCenter x‖ ^ 2 = barrierRadiusSq x := by
  have h2nu : 2 * nuE x ≠ 0 := mul_ne_zero two_ne_zero hnuE
  simp only [point3_norm_sq', PiLp.sub_apply, barrierCenter_apply_zero, barrierCenter_apply_one,
    barrierCenter_apply_two, sub_zero, barrierRadiusSq_def, barrierCenterX_def, barrierCenterY_def]
  field_simp
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nuE_def] <;> ring

/-- `B(x)` equals `‖x_E - (a(x), b(x), 0)‖₂² - r²` (`\eqref{eq:BarrFn}`). -/
theorem barrierFn_eq_dist_sq_sub (x : State) :
    barrierFn x = ‖x.1 - barrierCenter x‖ ^ 2 - barrierRadiusSq x := by
  simp only [barrierFn_def, point3_norm_sq', PiLp.sub_apply, barrierCenter_apply_zero,
    barrierCenter_apply_one, barrierCenter_apply_two, sub_zero]

/-- Exact algebraic identity linking the Value function and the Barrier function
(`GPlane3D.tex` lines 489–529): `2 Λ(x) V(x) = ν_E(x) B(x)` whenever `Λ(x) ≠ 0` and
`ν_E(x) ≠ 0`. -/
theorem two_mul_detLambda_mul_valueFn_eq_nuE_mul_barrierFn {x : State}
    (hlam : detLambda x ≠ 0) (hnuE : nuE x ≠ 0) :
    2 * detLambda x * valueFn x = nuE x * barrierFn x := by
  have h2lam : 2 * detLambda x ≠ 0 := mul_ne_zero two_ne_zero hlam
  have h2nu : 2 * nuE x ≠ 0 := mul_ne_zero two_ne_zero hnuE
  have hB : 2 * nuE x * barrierFn x =
      2 * (nuE x * ‖x.1‖ ^ 2 - nu x 0 * ‖x.2 0‖ ^ 2 -
        nu x 1 * ‖x.2 1‖ ^ 2 - nu x 2 * ‖x.2 2‖ ^ 2) := by
    simp only [barrierFn_def, barrierRadiusSq_def, barrierCenterX_def, barrierCenterY_def]
    field_simp
    simp only [nuE_def, nu_zero, nu_one, nu_two, point3_norm_sq']
    ring
  have hV : 2 * detLambda x * valueFn x =
      nuE x * ‖x.1‖ ^ 2 - nu x 0 * ‖x.2 0‖ ^ 2 -
        nu x 1 * ‖x.2 1‖ ^ 2 - nu x 2 * ‖x.2 2‖ ^ 2 := by
    rw [valueFn_def, mul_div_cancel₀ _ h2lam]
  linarith

/-- **Theorem 3**: whenever `Λ(x) ≠ 0` and `ν_E(x) ≠ 0`, the Barrier
surface `ℬ = ℬ_{xy} ∩ ℬ_s` coincides with the zero-value locus `{x ∈ ℬ_{xy} | V(x) = 0}`. -/
theorem barrierSurface_iff_valueFn_eq_zero {x : State}
    (hlam : detLambda x ≠ 0) (hnuE : nuE x ≠ 0) :
    x ∈ barrierSurface ↔ x ∈ barrierCylinderSet ∧ valueFn x = 0 := by
  rw [barrierSurface_def, Set.mem_inter_iff, mem_barrierSphereSet_iff]
  refine and_congr_right fun _ ↦ ?_
  have hid := two_mul_detLambda_mul_valueFn_eq_nuE_mul_barrierFn hlam hnuE
  have h2lam : 2 * detLambda x ≠ 0 := mul_ne_zero two_ne_zero hlam
  constructor
  · intro hB
    rw [hB, mul_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left h2lam
  · intro hV
    rw [hV, mul_zero] at hid
    exact (mul_eq_zero.mp hid.symm).resolve_left hnuE

/-! ### Fixed-Pursuer Cross-Section of the Barrier Surface (Corollary 1) -/

/-- **Corollary 1 (slice characterization)**: for fixed pursuer positions `p = (x_1, x_2, x_3)`,
`q ∈ 𝒞(p)` if and only if `(q, p) ∈ ℬ`. -/
theorem mem_barrierCrossSection_iff_mem_barrierSurface (p : Fin 3 → Point3) (q : Point3) :
    q ∈ barrierCrossSection p ↔ (q, p) ∈ barrierSurface := by
  rw [mem_barrierCrossSection_iff, mem_barrierCrossSectionXY_iff, mem_barrierCrossSectionSphere_iff,
    mem_barrierSurface_iff, barrierFn_def, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have ha : barrierCenterX (0, p) = barrierCenterX (q, p) := by
    simp only [barrierCenterX_def, nuE_def]
  have hb : barrierCenterY (0, p) = barrierCenterY (q, p) := by
    simp only [barrierCenterY_def, nuE_def]
  have hr : barrierRadiusSq (0, p) = barrierRadiusSq (q, p) := by
    simp only [barrierRadiusSq_def, ha, hb]
  rw [ha, hb, hr, sub_eq_zero]

/-- **Corollary 1 (spherical characterization, line 553)**: when `ν_E(0, p) ≠ 0`, `𝒞_s(p)` is
the Euclidean sphere in `ℝ³` centered at `(a, b, 0)` with radius
`r = √((x_1 - a)² + (y_1 - b)² + z_1²)`. -/
theorem barrierCrossSectionSphere_eq_sphere {p : Fin 3 → Point3} (hnuE : nuE (0, p) ≠ 0) :
    barrierCrossSectionSphere p =
      Metric.sphere (barrierCenter (0, p)) (Real.sqrt (barrierRadiusSq (0, p))) := by
  have hr_nonneg : 0 ≤ barrierRadiusSq (0, p) := by
    have h := barrierCenter_dist_sq_eq (x := (0, p)) hnuE 0
    rw [← h]
    exact sq_nonneg _
  ext q
  rw [mem_barrierCrossSectionSphere_iff, Metric.mem_sphere, dist_eq_norm]
  have hnorm_sq : ‖q - barrierCenter (0, p)‖ ^ 2 =
      (q 0 - barrierCenterX (0, p)) ^ 2 + (q 1 - barrierCenterY (0, p)) ^ 2 + (q 2) ^ 2 := by
    simp [point3_norm_sq', PiLp.sub_apply]
  constructor
  · intro hq
    rw [← hnorm_sq] at hq
    rw [← Real.sqrt_sq (norm_nonneg (q - barrierCenter (0, p))), hq]
  · intro hq
    rw [← hnorm_sq, hq, Real.sq_sqrt hr_nonneg]

/-! ### Barycentric Non-Degeneracy Bridge on `ℛ_p ∩ ℬ_{xy}` -/

private lemma barycentric_representation_of_mem_projectedConvexHull {x : State}
    (hnuE : nuE x ≠ 0) (hxy : projXY x.1 ∈ projectedConvexHull x.2) :
    0 ≤ nu x 0 / nuE x ∧ 0 ≤ nu x 1 / nuE x ∧ 0 ≤ nu x 2 / nuE x ∧
    nu x 0 / nuE x + nu x 1 / nuE x + nu x 2 / nuE x = 1 ∧
    x.1 0 = (nu x 0 / nuE x) * x.2 0 0 + (nu x 1 / nuE x) * x.2 1 0 +
      (nu x 2 / nuE x) * x.2 2 0 ∧
    x.1 1 = (nu x 0 / nuE x) * x.2 0 1 + (nu x 1 / nuE x) * x.2 1 1 +
      (nu x 2 / nuE x) * x.2 2 1 := by
  rw [projectedConvexHull_def, mem_convexHull_iff_exists_fintype] at hxy
  rcases hxy with ⟨ι, _, w, z, hw_nonneg, hw_sum, hz_mem, hcenter⟩
  have hz_cases : ∀ k : ι,
      z k = projXY (x.2 0) ∨ z k = projXY (x.2 1) ∨ z k = projXY (x.2 2) := by
    intro k
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hz_mem k
  have hxE0 : x.1 0 = ∑ k : ι, w k * (z k 0) := by
    have h0 := congrArg (fun p : Point2 ↦ p 0) hcenter
    simpa [Finset.centerMass, hw_sum, PiLp.smul_apply, smul_eq_mul] using h0.symm
  have hxE1 : x.1 1 = ∑ k : ι, w k * (z k 1) := by
    have h1 := congrArg (fun p : Point2 ↦ p 1) hcenter
    simpa [Finset.centerMass, hw_sum, PiLp.smul_apply, smul_eq_mul] using h1.symm
  classical
  let lam0 : ℝ := ∑ k : ι, if z k = projXY (x.2 0) then w k else 0
  let lam1 : ℝ := ∑ k : ι, if z k = projXY (x.2 0) then 0
    else if z k = projXY (x.2 1) then w k else 0
  let lam2 : ℝ := ∑ k : ι, if z k = projXY (x.2 0) then 0
    else if z k = projXY (x.2 1) then 0 else w k
  have hlam_sum : lam0 + lam1 + lam2 = 1 := by
    dsimp [lam0, lam1, lam2]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hpt : ∀ k : ι,
        (if z k = projXY (x.2 0) then w k else 0) +
          (if z k = projXY (x.2 0) then 0 else if z k = projXY (x.2 1) then w k else 0) +
          (if z k = projXY (x.2 0) then 0 else if z k = projXY (x.2 1) then 0 else w k) =
        w k := fun k ↦ by
      split_ifs <;> ring
    simp_rw [hpt, hw_sum]
  have hx0_comb : x.1 0 = lam0 * x.2 0 0 + lam1 * x.2 1 0 + lam2 * x.2 2 0 := by
    rw [hxE0]
    dsimp [lam0, lam1, lam2]
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases hz_cases k with h0 | h1 | h2
    · simp [h0]
    · by_cases h01 : projXY (x.2 1) = projXY (x.2 0)
      · have h0 : z k = projXY (x.2 0) := h1.trans h01
        have hx01 : x.2 1 0 = x.2 0 0 := by
          simpa using congrArg (fun p : Point2 ↦ p 0) h01
        simp [h0, hx01]
      · simp [h1, h01]
    · by_cases h02 : projXY (x.2 2) = projXY (x.2 0)
      · have h0 : z k = projXY (x.2 0) := h2.trans h02
        have hx02 : x.2 2 0 = x.2 0 0 := by
          simpa using congrArg (fun p : Point2 ↦ p 0) h02
        simp [h0, hx02]
      · by_cases h12 : projXY (x.2 2) = projXY (x.2 1)
        · have h1 : z k = projXY (x.2 1) := h2.trans h12
          have h01' : projXY (x.2 1) ≠ projXY (x.2 0) := fun h ↦ h02 (h12.trans h)
          have hx12 : x.2 2 0 = x.2 1 0 := by
            simpa using congrArg (fun p : Point2 ↦ p 0) h12
          simp [h1, h01', hx12]
        · simp [h2, h02, h12]
  have hx1_comb : x.1 1 = lam0 * x.2 0 1 + lam1 * x.2 1 1 + lam2 * x.2 2 1 := by
    rw [hxE1]
    dsimp [lam0, lam1, lam2]
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases hz_cases k with h0 | h1 | h2
    · simp [h0]
    · by_cases h01 : projXY (x.2 1) = projXY (x.2 0)
      · have h0 : z k = projXY (x.2 0) := h1.trans h01
        have hx01 : x.2 1 1 = x.2 0 1 := by
          simpa using congrArg (fun p : Point2 ↦ p 1) h01
        simp [h0, hx01]
      · simp [h1, h01]
    · by_cases h02 : projXY (x.2 2) = projXY (x.2 0)
      · have h0 : z k = projXY (x.2 0) := h2.trans h02
        have hx02 : x.2 2 1 = x.2 0 1 := by
          simpa using congrArg (fun p : Point2 ↦ p 1) h02
        simp [h0, hx02]
      · by_cases h12 : projXY (x.2 2) = projXY (x.2 1)
        · have h1 : z k = projXY (x.2 1) := h2.trans h12
          have h01' : projXY (x.2 1) ≠ projXY (x.2 0) := fun h ↦ h02 (h12.trans h)
          have hx12 : x.2 2 1 = x.2 1 1 := by
            simpa using congrArg (fun p : Point2 ↦ p 1) h12
          simp [h1, h01', hx12]
        · simp [h2, h02, h12]
  have hlam0_eq : lam0 = nu x 0 / nuE x := by
    rw [eq_div_iff hnuE]
    have h2 : lam2 = 1 - lam0 - lam1 := by linarith
    simp only [nu_zero, nuE_def, hx0_comb, hx1_comb, h2]
    ring
  have hlam1_eq : lam1 = nu x 1 / nuE x := by
    rw [eq_div_iff hnuE]
    have h2 : lam2 = 1 - lam0 - lam1 := by linarith
    simp only [nu_one, nuE_def, hx0_comb, hx1_comb, h2]
    ring
  have hlam2_eq : lam2 = nu x 2 / nuE x := by
    rw [eq_div_iff hnuE]
    have h0 : lam0 = 1 - lam1 - lam2 := by linarith
    simp only [nu_two, nuE_def, hx0_comb, hx1_comb, h0]
    ring
  have hlam0_nn : 0 ≤ lam0 := Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact hw_nonneg k
    · exact le_rfl
  have hlam1_nn : 0 ≤ lam1 := Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact le_rfl
    · exact hw_nonneg k
    · exact le_rfl
  have hlam2_nn : 0 ≤ lam2 := Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact hw_nonneg k
  rw [← hlam0_eq, ← hlam1_eq, ← hlam2_eq]
  exact ⟨hlam0_nn, hlam1_nn, hlam2_nn, hlam_sum, hx0_comb, hx1_comb⟩

/-- **Barycentric non-degeneracy theorem**: whenever the pursuers' `x`-`y` projections are
non-collinear (`ν_E(x) ≠ 0`) and `x ∈ ℛ_p ∩ ℬ_{xy}`, the orientation determinant `Λ(x)` is
automatically nonzero (`Λ(x) ≠ 0`). -/
theorem detLambda_ne_zero_of_mem_pursuerWinRegion_inter_barrierCylinder {x : State}
    (hnuE : nuE x ≠ 0) (hRp : x ∈ pursuerWinRegion) (hBxy : x ∈ barrierCylinderSet) :
    detLambda x ≠ 0 := by
  have hxy : projXY x.1 ∈ projectedConvexHull x.2 := ((mem_barrierCylinderSet_iff x).mp hBxy).2
  rcases barycentric_representation_of_mem_projectedConvexHull hnuE hxy with
    ⟨hl0, hl1, hl2, hlsum, hx0, hx1⟩
  set l0 := nu x 0 / nuE x
  set l1 := nu x 1 / nuE x
  set l2 := nu x 2 / nuE x
  have hdet_eq : detLambda x = nuE x * (x.1 2 - (l0 * x.2 0 2 + l1 * x.2 1 2 + l2 * x.2 2 2)) := by
    have h2 : l2 = 1 - l0 - l1 := by linarith
    simp only [detLambda_def, nuE_def, hx0, hx1, h2]
    ring
  have hbar_le : barrierFn x ≤ x.1 2 ^ 2 - (l0 * x.2 0 2 + l1 * x.2 1 2 + l2 * x.2 2 2) ^ 2 := by
    have hr0 : barrierRadiusSq x =
        (x.2 0 0 - barrierCenterX x) ^ 2 + (x.2 0 1 - barrierCenterY x) ^ 2 +
          (x.2 0 2) ^ 2 := barrierRadiusSq_def x
    have hr1 : barrierRadiusSq x =
        (x.2 1 0 - barrierCenterX x) ^ 2 + (x.2 1 1 - barrierCenterY x) ^ 2 + (x.2 1 2) ^ 2 := by
      have h := barrierCenter_dist_sq_eq hnuE 1
      simp only [point3_norm_sq', PiLp.sub_apply, barrierCenter_apply_zero, barrierCenter_apply_one,
        barrierCenter_apply_two, sub_zero] at h
      exact h.symm
    have hr2 : barrierRadiusSq x =
        (x.2 2 0 - barrierCenterX x) ^ 2 + (x.2 2 1 - barrierCenterY x) ^ 2 + (x.2 2 2) ^ 2 := by
      have h := barrierCenter_dist_sq_eq hnuE 2
      simp only [point3_norm_sq', PiLp.sub_apply, barrierCenter_apply_zero, barrierCenter_apply_one,
        barrierCenter_apply_two, sub_zero] at h
      exact h.symm
    have hconv_xy :
        (x.1 0 - barrierCenterX x) ^ 2 + (x.1 1 - barrierCenterY x) ^ 2 ≤
          l0 * ((x.2 0 0 - barrierCenterX x) ^ 2 + (x.2 0 1 - barrierCenterY x) ^ 2) +
          l1 * ((x.2 1 0 - barrierCenterX x) ^ 2 + (x.2 1 1 - barrierCenterY x) ^ 2) +
          l2 * ((x.2 2 0 - barrierCenterX x) ^ 2 + (x.2 2 1 - barrierCenterY x) ^ 2) := by
      have hdiff_x :
          l0 * (x.2 0 0 - barrierCenterX x) ^ 2 + l1 * (x.2 1 0 - barrierCenterX x) ^ 2 +
            l2 * (x.2 2 0 - barrierCenterX x) ^ 2 - (x.1 0 - barrierCenterX x) ^ 2 =
          l0 * l1 * (x.2 0 0 - x.2 1 0) ^ 2 + l1 * l2 * (x.2 1 0 - x.2 2 0) ^ 2 +
            l2 * l0 * (x.2 2 0 - x.2 0 0) ^ 2 := by
        have h2 : l2 = 1 - l0 - l1 := by linarith
        rw [hx0, h2]; ring
      have hdiff_y :
          l0 * (x.2 0 1 - barrierCenterY x) ^ 2 + l1 * (x.2 1 1 - barrierCenterY x) ^ 2 +
            l2 * (x.2 2 1 - barrierCenterY x) ^ 2 - (x.1 1 - barrierCenterY x) ^ 2 =
          l0 * l1 * (x.2 0 1 - x.2 1 1) ^ 2 + l1 * l2 * (x.2 1 1 - x.2 2 1) ^ 2 +
            l2 * l0 * (x.2 2 1 - x.2 0 1) ^ 2 := by
        have h2 : l2 = 1 - l0 - l1 := by linarith
        rw [hx1, h2]; ring
      have hnonneg_x : 0 ≤ l0 * l1 * (x.2 0 0 - x.2 1 0) ^ 2 +
          l1 * l2 * (x.2 1 0 - x.2 2 0) ^ 2 + l2 * l0 * (x.2 2 0 - x.2 0 0) ^ 2 := by positivity
      have hnonneg_y : 0 ≤ l0 * l1 * (x.2 0 1 - x.2 1 1) ^ 2 +
          l1 * l2 * (x.2 1 1 - x.2 2 1) ^ 2 + l2 * l0 * (x.2 2 1 - x.2 0 1) ^ 2 := by positivity
      linarith
    have hconv_z :
        (l0 * x.2 0 2 + l1 * x.2 1 2 + l2 * x.2 2 2) ^ 2 ≤
          l0 * (x.2 0 2) ^ 2 + l1 * (x.2 1 2) ^ 2 + l2 * (x.2 2 2) ^ 2 := by
      have hdiff_z :
          l0 * (x.2 0 2) ^ 2 + l1 * (x.2 1 2) ^ 2 + l2 * (x.2 2 2) ^ 2 -
            (l0 * x.2 0 2 + l1 * x.2 1 2 + l2 * x.2 2 2) ^ 2 =
          l0 * l1 * (x.2 0 2 - x.2 1 2) ^ 2 + l1 * l2 * (x.2 1 2 - x.2 2 2) ^ 2 +
            l2 * l0 * (x.2 2 2 - x.2 0 2) ^ 2 := by
        have h2 : l2 = 1 - l0 - l1 := by linarith
        rw [h2]; ring
      have hnonneg_z : 0 ≤ l0 * l1 * (x.2 0 2 - x.2 1 2) ^ 2 +
          l1 * l2 * (x.2 1 2 - x.2 2 2) ^ 2 + l2 * l0 * (x.2 2 2 - x.2 0 2) ^ 2 := by positivity
      linarith
    have hr_comb : barrierRadiusSq x =
        l0 * barrierRadiusSq x + l1 * barrierRadiusSq x + l2 * barrierRadiusSq x := by
      calc barrierRadiusSq x = (l0 + l1 + l2) * barrierRadiusSq x := by rw [hlsum, one_mul]
        _ = l0 * barrierRadiusSq x + l1 * barrierRadiusSq x + l2 * barrierRadiusSq x := by ring
    have h0 : l0 * barrierRadiusSq x = l0 * ((x.2 0 0 - barrierCenterX x) ^ 2 +
        (x.2 0 1 - barrierCenterY x) ^ 2 + (x.2 0 2) ^ 2) := by rw [hr0]
    have h1 : l1 * barrierRadiusSq x = l1 * ((x.2 1 0 - barrierCenterX x) ^ 2 +
        (x.2 1 1 - barrierCenterY x) ^ 2 + (x.2 1 2) ^ 2) := by rw [hr1]
    have h2 : l2 * barrierRadiusSq x = l2 * ((x.2 2 0 - barrierCenterX x) ^ 2 +
        (x.2 2 1 - barrierCenterY x) ^ 2 + (x.2 2 2) ^ 2) := by rw [hr2]
    rw [barrierFn_def, hr_comb, h0, h1, h2]
    linarith
  have hBpos : 0 < barrierFn x := (mem_pursuerWinRegion_iff x).mp hRp
  have hne_z : x.1 2 ≠ l0 * x.2 0 2 + l1 * x.2 1 2 + l2 * x.2 2 2 := by
    intro heq
    rw [heq, sub_self] at hbar_le
    linarith
  rw [hdet_eq]
  exact mul_ne_zero hnuE (sub_ne_zero.mpr hne_z)

/-! ### Section V Numerical Examples and Erratum Counterexample -/

/-- Pursuer initial positions in Examples 1–4 (, line 611):
`P_1 = (9.5, -3, 1.4)`, `P_2 = (2.5, 1.2, 1.8)`, `P_3 = (6.8, 8, 2.3)`. -/
noncomputable def example1Pursuers : Fin 3 → Point3
  | 0 => !₂[(9.5 : ℝ), -3, 1.4]
  | 1 => !₂[(2.5 : ℝ), 1.2, 1.8]
  | 2 => !₂[(6.8 : ℝ), 8, 2.3]

/-- Joint initial state in Examples 2–4 (, line 614), with evader
`E = (4.76, 0, 5.15)`. -/
noncomputable def example2State : State :=
  (!₂[(4.76 : ℝ), 0, 5.15], example1Pursuers)

/-- **Example 1 (, lines 611–612)**: exact rational Barrier sphere center
`(a, b, 0)` and radius bounds matching `a ≈ 8.020`, `b ≈ 2.620`, `r ≈ 5.977`. -/
theorem example1_center_and_radius :
    nuE (0, example1Pursuers) = -65.66 ∧
    barrierCenterX (0, example1Pursuers) = 131653 / 16415 ∧
    barrierCenterY (0, example1Pursuers) = 85999 / 32830 ∧
    |barrierCenterX (0, example1Pursuers) - 8.020| < 1e-3 ∧
    |barrierCenterY (0, example1Pursuers) - 2.620| < 1e-3 ∧
    |Real.sqrt (barrierRadiusSq (0, example1Pursuers)) - 5.977| < 1e-3 := by
  have hnu : nuE (0, example1Pursuers) = -65.66 := by
    simp [nuE_def, example1Pursuers]
    norm_num
  have ha : barrierCenterX (0, example1Pursuers) = 131653 / 16415 := by
    simp [barrierCenterX_def, hnu, point3_norm_sq', example1Pursuers]
    norm_num
  have hb : barrierCenterY (0, example1Pursuers) = 85999 / 32830 := by
    simp [barrierCenterY_def, hnu, point3_norm_sq', example1Pursuers]
    norm_num
  have hr2 : barrierRadiusSq (0, example1Pursuers) = 19254307903 / 538904450 := by
    simp [barrierRadiusSq_def, ha, hb, example1Pursuers]
    norm_num
  refine ⟨hnu, ha, hb, ?_, ?_, ?_⟩
  · rw [ha, abs_lt]; constructor <;> norm_num
  · rw [hb, abs_lt]; constructor <;> norm_num
  · rw [hr2, abs_lt]
    constructor
    · have h1 : (5.976 : ℝ) < Real.sqrt (19254307903 / 538904450) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5.976)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    · have h2 : Real.sqrt (19254307903 / 538904450) < 5.978 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5.978)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith

/-- **Example 2 (, lines 614–615) — Intended-Domain Joint Non-Vacuity Witness**:
verifies that `example2State` jointly satisfies all hypotheses of Theorems 2 and 3, achieves
`x^* = 67710953 / 8430600 ≈ 8.032`, `y^* = 7094419 / 2810200 ≈ 2.525`, and
`V(x_0) = 10074269 / 8430600 ≈ 1.195`, and remains strictly inside `ℛ_p` (`B(x(t)) > 0`) for all
`t ∈ [0, t_f)` until synchronous capture at `t_f = d_E(x_0)`. -/
theorem example2_joint_hypotheses :
    example2State.1 ∈ gameSet ∧
    example2State ∈ barrierCylinderSet ∧
    example2State ∈ pursuerWinRegion ∧
    detLambda example2State ≠ 0 ∧
    |xOpt example2State - 8.032| < 1e-3 ∧
    |yOpt example2State - 2.525| < 1e-3 ∧
    |valueFn example2State - 1.195| < 1e-3 ∧
    ∀ t ∈ Set.Ico 0 (distE example2State),
      (example2State.1 + t • optStrategyE example2State,
        fun i ↦ example2State.2 i + t • optStrategyP example2State i) ∈ pursuerWinRegion := by
  have hgame : example2State.1 ∈ gameSet := by
    simp [mem_gameSet_iff, example2State]
    norm_num
  have hxy : projXY example2State.1 ∈ projectedConvexHull example2State.2 := by
    rw [projectedConvexHull_def, mem_convexHull_iff]
    intro s hs_sub hs_conv
    have h0 : projXY (example2State.2 0) ∈ s := hs_sub (by simp)
    have h1 : projXY (example2State.2 1) ∈ s := hs_sub (by simp)
    have h2 : projXY (example2State.2 2) ∈ s := hs_sub (by simp)
    have hw : (5132 / 16415 : ℝ) • projXY (example2State.2 0) +
        (2202 / 3283 : ℝ) • projXY (example2State.2 1) +
        (39 / 2345 : ℝ) • projXY (example2State.2 2) = projXY example2State.1 := by
      ext j
      fin_cases j <;> simp [example2State, example1Pursuers] <;> norm_num
    rw [← hw]
    have h12 : ((11010 / 11283 : ℝ) • projXY (example2State.2 1) +
        (273 / 11283 : ℝ) • projXY (example2State.2 2)) ∈ s :=
      hs_conv h1 h2 (by norm_num) (by norm_num) (by norm_num)
    have hall := hs_conv h0 h12 (by norm_num : (0 : ℝ) ≤ 5132 / 16415)
      (by norm_num : (0 : ℝ) ≤ 11283 / 16415) (by norm_num)
    convert hall using 1
    ext j
    fin_cases j <;> simp <;> ring
  have hBxy : example2State ∈ barrierCylinderSet :=
    (mem_barrierCylinderSet_iff example2State).mpr ⟨(mem_gameSet_iff _).mp hgame, hxy⟩
  have hnu : nuE example2State = -65.66 := by
    have h1 := example1_center_and_radius.1
    simp only [nuE_def] at h1 ⊢
    exact h1
  have hnu_ne : nuE example2State ≠ 0 := by rw [hnu]; norm_num
  have hB_val : barrierFn example2State = 892993278429 / 107780890000 := by
    simp [barrierFn_def, barrierRadiusSq_def, barrierCenterX_def, barrierCenterY_def,
      nuE_def, point3_norm_sq', example2State, example1Pursuers]
    norm_num
  have hRp : example2State ∈ pursuerWinRegion := by
    rw [mem_pursuerWinRegion_iff, hB_val]
    norm_num
  have hlam : detLambda example2State ≠ 0 :=
    detLambda_ne_zero_of_mem_pursuerWinRegion_inter_barrierCylinder hnu_ne hRp hBxy
  have hlam_val : detLambda example2State = -1138131 / 5000 := by
    simp [detLambda_def, example2State, example1Pursuers]
    norm_num
  have hx_val : xOpt example2State = 67710953 / 8430600 := by
    rw [xOpt_def, hlam_val]
    simp [muE_def, mu_zero, mu_one, mu_two, point3_norm_sq', example2State, example1Pursuers]
    norm_num
  have hy_val : yOpt example2State = 7094419 / 2810200 := by
    rw [yOpt_def, hlam_val]
    simp [etaE_def, eta_zero, eta_one, eta_two, point3_norm_sq', example2State, example1Pursuers]
    norm_num
  have hV_val : valueFn example2State = 10074269 / 8430600 := by
    rw [valueFn_def, hlam_val]
    simp [nuE_def, nu_zero, nu_one, nu_two, point3_norm_sq', example2State, example1Pursuers]
    norm_num
  refine ⟨hgame, hBxy, hRp, hlam, ?_, ?_, ?_, ?_⟩
  · rw [hx_val, abs_lt]; constructor <;> norm_num
  · rw [hy_val, abs_lt]; constructor <;> norm_num
  · rw [hV_val, abs_lt]; constructor <;> norm_num
  · intro t ht
    have htraj := (optimal_feedback_trajectory_captures hlam).2.2.2.2.2.2 t ht
    rcases htraj with ⟨hlam_t, _, hVt, _, _⟩
    set xt : State := (example2State.1 + t • optStrategyE example2State,
      fun i ↦ example2State.2 i + t • optStrategyP example2State i)
    have htf_pos : 0 < distE example2State := distE_pos hlam
    have htf_ne : distE example2State ≠ 0 := ne_of_gt htf_pos
    have hs_pos : 0 < 1 - t / distE example2State :=
      sub_pos.mpr ((div_lt_one htf_pos).mpr ht.2)
    have hs_ne : 1 - t / distE example2State ≠ 0 := ne_of_gt hs_pos
    have hnut : nuE xt = (1 - t / distE example2State) ^ 2 * nuE example2State := by
      have hp0 : xt.2 0 = interceptionPoint example2State +
          (1 - t / distE example2State) •
            (example2State.2 0 - interceptionPoint example2State) := by
        have hd : distP example2State 0 = distE example2State := distP_eq_distE hlam 0
        simp only [xt, optStrategyP_def, hd, div_eq_mul_inv]
        module
      have hp1 : xt.2 1 = interceptionPoint example2State +
          (1 - t / distE example2State) •
            (example2State.2 1 - interceptionPoint example2State) := by
        have hd : distP example2State 1 = distE example2State := distP_eq_distE hlam 1
        simp only [xt, optStrategyP_def, hd, div_eq_mul_inv]
        module
      have hp2 : xt.2 2 = interceptionPoint example2State +
          (1 - t / distE example2State) •
            (example2State.2 2 - interceptionPoint example2State) := by
        have hd : distP example2State 2 = distE example2State := distP_eq_distE hlam 2
        simp only [xt, optStrategyP_def, hd, div_eq_mul_inv]
        module
      simp only [nuE_def, hp0, hp1, hp2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    have hnut_ne : nuE xt ≠ 0 := by
      rw [hnut]
      exact mul_ne_zero (pow_ne_zero 2 hs_ne) hnu_ne
    have hid := two_mul_detLambda_mul_valueFn_eq_nuE_mul_barrierFn hlam_t hnut_ne
    rw [hVt, hV_val, hnut] at hid
    rw [hnu] at hid
    have hlam_t_val : detLambda xt = (1 - t / distE example2State) ^ 3 * (-1138131 / 5000) := by
      have hdet0 :
          (Matrix.of fun i j : Fin 3 ↦ example2State.1 j - example2State.2 i j).det =
            detLambda example2State :=
        (detLambda_eq_matrix_det example2State).symm
      rw [detLambda_eq_matrix_det]
      have hm : (Matrix.of fun i j : Fin 3 ↦ xt.1 j - xt.2 i j) =
          (1 - t / distE example2State) •
            (Matrix.of fun i j : Fin 3 ↦ example2State.1 j - example2State.2 i j) := by
        ext i j
        have hd : distP example2State i = distE example2State := distP_eq_distE hlam i
        simp only [xt, optStrategyE_def, optStrategyP_def, hd, Matrix.of_apply, Matrix.smul_apply,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]
        ring
      rw [hm, Matrix.det_smul, Fintype.card_fin, hdet0, hlam_val]
    rw [hlam_t_val] at hid
    rw [mem_pursuerWinRegion_iff]
    have hs2_pos : 0 < (1 - t / distE example2State) ^ 2 := sq_pos_of_pos hs_pos
    have hs3_pos : 0 < (1 - t / distE example2State) ^ 3 := pow_pos hs_pos 3
    nlinarith

/-- **Example 4 (, lines 653–658)**: if the evader plays the greedy downward
heading `u_E = (0, 0, -1)` from `example2State` and is captured at any time `t_f ≤ 2.76`
(in particular at `t_f = 2.130`), its terminal separation `z_E(t_f) = 5.15 - t_f` strictly
exceeds the Value `V(x_0)` of the game. -/
theorem example4_greedy_suboptimal {tf : ℝ} (htf : tf ≤ 2.76) :
    valueFn example2State < (example2State.1 + tf • (!₂[(0 : ℝ), 0, -1])) 2 := by
  have hV : valueFn example2State < 2.382 := by
    have h := example2_joint_hypotheses.2.2.2.2.2.2.1
    linarith [(abs_lt.mp h).2]
  have hz : example2State.1 2 = 5.15 := by
    simp [example2State]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz]
  have hu : (![(0 : ℝ), 0, -1]) 2 = -1 := rfl
  rw [hu]
  linarith

/-- **Compiling erratum counterexample (`GPlane3D.tex` lines 374 and 383)**: on `example2State`,
the printed expression `μ_E ν_3 - ν_E μ_3 - (y_3 - y_1) Λ` is nonzero
`(21624489 / 6250 = 3459.91824)`, whereas the repaired identity
`μ_E ν_3 - ν_E μ_3 - (y_1 - y_2) Λ = 0` holds identically. -/
theorem errata_line374_counterexample :
    muE example2State * nu example2State 2 - nuE example2State * mu example2State 2 -
      (example2State.2 2 1 - example2State.2 0 1) * detLambda example2State ≠ 0 ∧
    muE example2State * nu example2State 2 - nuE example2State * mu example2State 2 -
      (example2State.2 0 1 - example2State.2 1 1) * detLambda example2State = 0 := by
  refine ⟨?_, (muE_mul_nu_sub_nuE_mul_mu_zero example2State).2.2⟩
  simp [muE_def, nuE_def, mu_two, nu_two, detLambda_def, example2State, example1Pursuers]
  norm_num

end Papers.arxiv_2202_01826
