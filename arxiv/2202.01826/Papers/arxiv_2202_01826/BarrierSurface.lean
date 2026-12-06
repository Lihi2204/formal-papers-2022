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
import Papers.arxiv_2202_01826.ConvexityBridge
import Papers.arxiv_2202_01826.OptimalStrategies
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Real.Sqrt

/-!
# Barrier Surface, Game of Kind Solution, and Numerical Examples

Formalizes Sections IV–V of `arXiv:2202.01826v1`:
equidistance of the Barrier sphere center `(a(x), b(x), 0)` to the three pursuers, the closed-form
Barrier function `B(x)` and Barrier surface `ℬ = ℬ_{xy} ∩ ℬ_s` (Theorem 3),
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
- `example1_center_and_radius`, `example2_joint_hypotheses`, `example2_mem_interior`,
  `example4_greedy_suboptimal`, `errata_line374_counterexample`: concrete domain verification,
  switched capture witness, and erratum counterexample.

## Source correspondence

- `GPlane3D.tex`: Sections IV–V (Theorem 3, Corollary 1, Examples 1–4, lines 454–658).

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

private lemma ite_pos' {α : Type*} {c : Prop} [Decidable c] {a b : α} (hc : c) :
    (if c then a else b) = a := by
  split_ifs
  rfl

private lemma ite_neg' {α : Type*} {c : Prop} [Decidable c] {a b : α} (hc : ¬ c) :
    (if c then a else b) = b := by
  split_ifs
  rfl

/-- Whenever `ν_E(x) ≠ 0`, the Barrier sphere center `(a(x), b(x), 0)` is equidistant from all
three pursuers `P_1, P_2, P_3` (`Eq. (53)`). -/
theorem barrierCenter_dist_sq_eq {x : State} (hnuE : nuE x ≠ 0) (i : Fin 3) :
    ‖x.2 i - barrierCenter x‖ ^ 2 = barrierRadiusSq x := by
  have h2nu : 2 * nuE x ≠ 0 := mul_ne_zero two_ne_zero hnuE
  simp only [point3_norm_sq', PiLp.sub_apply, barrierCenter_apply_zero, barrierCenter_apply_one,
    barrierCenter_apply_two, sub_zero, barrierRadiusSq_def, barrierCenterX_def, barrierCenterY_def]
  field_simp
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nuE_def] <;> ring

/-- `B(x)` equals `‖x_E - (a(x), b(x), 0)‖₂² - r²` (`Eq. (55)`). -/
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

/-- **Barycentric non-degeneracy theorem**: whenever the pursuers' `x`-`y` projections are
non-collinear (`ν_E(x) ≠ 0`) and `x ∈ ℛ_p ∩ ℬ_{xy}`, the orientation determinant `Λ(x)` is
automatically nonzero (`Λ(x) ≠ 0`). -/
theorem detLambda_ne_zero_of_mem_pursuerWinRegion_inter_barrierCylinder {x : State}
    (hnuE : nuE x ≠ 0) (hRp : x ∈ pursuerWinRegion) (hBxy : x ∈ barrierCylinderSet) :
    detLambda x ≠ 0 :=
  (nuE_div_detLambda_pos_of_mem_pursuerWinRegion_inter_barrierCylinder hnuE hRp hBxy).1

/-! ### Section V Numerical Examples and Erratum Counterexample -/

/-- Pursuer initial positions in Examples 1–4 (`GPlane3D.tex`, line 611):
`P_1 = (9.5, -3, 1.4)`, `P_2 = (2.5, 1.2, 1.8)`, `P_3 = (6.8, 8, 2.3)`. -/
noncomputable def example1Pursuers : Fin 3 → Point3
  | 0 => !₂[(9.5 : ℝ), -3, 1.4]
  | 1 => !₂[(2.5 : ℝ), 1.2, 1.8]
  | 2 => !₂[(6.8 : ℝ), 8, 2.3]

lemma example1Pursuers_zero : example1Pursuers 0 = !₂[(9.5 : ℝ), -3, 1.4] := by
  unfold example1Pursuers; rfl

lemma example1Pursuers_one : example1Pursuers 1 = !₂[(2.5 : ℝ), 1.2, 1.8] := by
  unfold example1Pursuers; rfl

lemma example1Pursuers_two : example1Pursuers 2 = !₂[(6.8 : ℝ), 8, 2.3] := by
  unfold example1Pursuers; rfl

/-- Joint initial state in Examples 2–4 (`GPlane3D.tex`, line 614), with evader
`E = (4.76, 0, 5.15)`. -/
noncomputable def example2State : State :=
  (!₂[(4.76 : ℝ), 0, 5.15], example1Pursuers)

lemma example2State_def : example2State = (!₂[(4.76 : ℝ), 0, 5.15], example1Pursuers) := by
  unfold example2State; rfl

/-- **Example 1 (`GPlane3D.tex`, lines 611–612)**: exact rational Barrier sphere center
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

/-- **Example 2 (`GPlane3D.tex`, lines 614–615) — Intended-Domain Joint Non-Vacuity Witness**:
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

private lemma continuous_coordE (j : Fin 3) : Continuous (fun y : State ↦ y.1 j) :=
  (EuclideanSpace.proj j).continuous.comp continuous_fst

private lemma continuous_coordP (i j : Fin 3) : Continuous (fun y : State ↦ y.2 i j) :=
  (EuclideanSpace.proj j).continuous.comp ((continuous_apply i).comp continuous_snd)

private lemma continuous_nuE : Continuous nuE := by
  have h : nuE = fun y : State ↦
      y.2 0 0 * (y.2 1 1 - y.2 2 1) +
      y.2 1 0 * (y.2 2 1 - y.2 0 1) +
      y.2 2 0 * (y.2 0 1 - y.2 1 1) := by
    funext y; simp [nuE_def]
  rw [h]
  exact (((continuous_coordP 0 0).mul ((continuous_coordP 1 1).sub (continuous_coordP 2 1))).add
    ((continuous_coordP 1 0).mul ((continuous_coordP 2 1).sub (continuous_coordP 0 1)))).add
    ((continuous_coordP 2 0).mul ((continuous_coordP 0 1).sub (continuous_coordP 1 1)))

private lemma continuous_nu (i : Fin 3) : Continuous (fun y : State ↦ nu y i) := by
  fin_cases i
  · change Continuous (fun y : State ↦ nu y 0)
    have h : (fun y : State ↦ nu y 0) = fun y : State ↦
        y.2 1 0 * (y.2 2 1 - y.1 1) + y.2 2 0 * (y.1 1 - y.2 1 1) +
          y.1 0 * (y.2 1 1 - y.2 2 1) := by
      funext y; simp [nu_zero]
    rw [h]
    exact (((continuous_coordP 1 0).mul ((continuous_coordP 2 1).sub (continuous_coordE 1))).add
      ((continuous_coordP 2 0).mul ((continuous_coordE 1).sub (continuous_coordP 1 1)))).add
      ((continuous_coordE 0).mul ((continuous_coordP 1 1).sub (continuous_coordP 2 1)))
  · change Continuous (fun y : State ↦ nu y 1)
    have h : (fun y : State ↦ nu y 1) = fun y : State ↦
        y.2 2 0 * (y.2 0 1 - y.1 1) + y.2 0 0 * (y.1 1 - y.2 2 1) +
          y.1 0 * (y.2 2 1 - y.2 0 1) := by
      funext y; simp [nu_one]
    rw [h]
    exact (((continuous_coordP 2 0).mul ((continuous_coordP 0 1).sub (continuous_coordE 1))).add
      ((continuous_coordP 0 0).mul ((continuous_coordE 1).sub (continuous_coordP 2 1)))).add
      ((continuous_coordE 0).mul ((continuous_coordP 2 1).sub (continuous_coordP 0 1)))
  · change Continuous (fun y : State ↦ nu y 2)
    have h : (fun y : State ↦ nu y 2) = fun y : State ↦
        y.2 0 0 * (y.2 1 1 - y.1 1) + y.2 1 0 * (y.1 1 - y.2 0 1) +
          y.1 0 * (y.2 0 1 - y.2 1 1) := by
      funext y; simp [nu_two]
    rw [h]
    exact (((continuous_coordP 0 0).mul ((continuous_coordP 1 1).sub (continuous_coordE 1))).add
      ((continuous_coordP 1 0).mul ((continuous_coordE 1).sub (continuous_coordP 0 1)))).add
      ((continuous_coordE 0).mul ((continuous_coordP 0 1).sub (continuous_coordP 1 1)))

/-- **Example 2 (`GPlane3D.tex`, lines 614–615) — Interior Witness**:
`example2State` lies in `interior (ℛ_p ∩ ℬ_{xy})`, so `valueFn_satisfies_minimax_hji` applies
unconditionally at `example2State`. -/
theorem example2_mem_interior :
    example2State ∈ interior (pursuerWinRegion ∩ barrierCylinderSet) := by
  have hnuE_val : nuE example2State = -65.66 := by
    simp [nuE_def, example2State, example1Pursuers]; norm_num
  have hnuE_ne : nuE example2State ≠ 0 := by rw [hnuE_val]; norm_num
  have h2nu_ne : 2 * nuE example2State ≠ 0 := mul_ne_zero two_ne_zero hnuE_ne
  have hB_pos : 0 < barrierFn example2State :=
    (mem_pursuerWinRegion_iff _).mp example2_joint_hypotheses.2.2.1
  have hz_pos : 0 < example2State.1 2 :=
    (mem_gameSet_iff _).mp example2_joint_hypotheses.1
  have hw0_pos : 0 < nu example2State 0 / nuE example2State := by
    rw [hnuE_val]; simp [nu_zero, example2State, example1Pursuers]; norm_num
  have hw1_pos : 0 < nu example2State 1 / nuE example2State := by
    rw [hnuE_val]; simp [nu_one, example2State, example1Pursuers]; norm_num
  have hw2_pos : 0 < nu example2State 2 / nuE example2State := by
    rw [hnuE_val]; simp [nu_two, example2State, example1Pursuers]; norm_num
  have hc_normP : ∀ i : Fin 3, Continuous (fun y : State ↦ ‖y.2 i‖ ^ 2) := fun i ↦
    (continuous_norm.comp ((continuous_apply i).comp continuous_snd)).pow 2
  have hc_bx : ContinuousAt barrierCenterX example2State := by
    have h : barrierCenterX = fun y : State ↦
        ((y.2 1 1 - y.2 2 1) * ‖y.2 0‖ ^ 2 +
         (y.2 2 1 - y.2 0 1) * ‖y.2 1‖ ^ 2 +
         (y.2 0 1 - y.2 1 1) * ‖y.2 2‖ ^ 2) / (2 * nuE y) := by
      funext y; simp [barrierCenterX_def]
    rw [h]
    refine ContinuousAt.div ?_ (continuous_const.mul continuous_nuE).continuousAt h2nu_ne
    exact ((((continuous_coordP 1 1).sub (continuous_coordP 2 1)).mul (hc_normP 0)).add
      (((continuous_coordP 2 1).sub (continuous_coordP 0 1)).mul (hc_normP 1))).add
      (((continuous_coordP 0 1).sub (continuous_coordP 1 1)).mul (hc_normP 2)) |>.continuousAt
  have hc_by : ContinuousAt barrierCenterY example2State := by
    have h : barrierCenterY = fun y : State ↦
        ((y.2 2 0 - y.2 1 0) * ‖y.2 0‖ ^ 2 +
         (y.2 0 0 - y.2 2 0) * ‖y.2 1‖ ^ 2 +
         (y.2 1 0 - y.2 0 0) * ‖y.2 2‖ ^ 2) / (2 * nuE y) := by
      funext y; simp [barrierCenterY_def]
    rw [h]
    refine ContinuousAt.div ?_ (continuous_const.mul continuous_nuE).continuousAt h2nu_ne
    exact ((((continuous_coordP 2 0).sub (continuous_coordP 1 0)).mul (hc_normP 0)).add
      (((continuous_coordP 0 0).sub (continuous_coordP 2 0)).mul (hc_normP 1))).add
      (((continuous_coordP 1 0).sub (continuous_coordP 0 0)).mul (hc_normP 2)) |>.continuousAt
  have hc_B : ContinuousAt barrierFn example2State := by
    have h : barrierFn = fun y : State ↦
        (y.1 0 - barrierCenterX y) ^ 2 + (y.1 1 - barrierCenterY y) ^ 2 + (y.1 2) ^ 2 -
          ((y.2 0 0 - barrierCenterX y) ^ 2 + (y.2 0 1 - barrierCenterY y) ^ 2 +
            (y.2 0 2) ^ 2) := by
      funext y; simp [barrierFn_def, barrierRadiusSq_def]
    rw [h]
    exact (((((continuous_coordE 0).continuousAt.sub hc_bx).pow 2).add
      (((continuous_coordE 1).continuousAt.sub hc_by).pow 2)).add
      ((continuous_coordE 2).continuousAt.pow 2)).sub
      (((((continuous_coordP 0 0).continuousAt.sub hc_bx).pow 2).add
      (((continuous_coordP 0 1).continuousAt.sub hc_by).pow 2)).add
      ((continuous_coordP 0 2).continuousAt.pow 2))
  have hc_w : ∀ i : Fin 3, ContinuousAt (fun y : State ↦ nu y i / nuE y) example2State :=
    fun i ↦ (continuous_nu i).continuousAt.div continuous_nuE.continuousAt hnuE_ne
  have hnhds_B : {y : State | 0 < barrierFn y} ∈ nhds example2State :=
    hc_B.preimage_mem_nhds (isOpen_Ioi.mem_nhds hB_pos)
  have hnhds_z : {y : State | 0 < y.1 2} ∈ nhds example2State :=
    (continuous_coordE 2).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hz_pos)
  have hnhds_nuE : {y : State | nuE y ≠ 0} ∈ nhds example2State :=
    continuous_nuE.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hnuE_ne)
  have hnhds_w0 : {y : State | 0 < nu y 0 / nuE y} ∈ nhds example2State :=
    (hc_w 0).preimage_mem_nhds (isOpen_Ioi.mem_nhds hw0_pos)
  have hnhds_w1 : {y : State | 0 < nu y 1 / nuE y} ∈ nhds example2State :=
    (hc_w 1).preimage_mem_nhds (isOpen_Ioi.mem_nhds hw1_pos)
  have hnhds_w2 : {y : State | 0 < nu y 2 / nuE y} ∈ nhds example2State :=
    (hc_w 2).preimage_mem_nhds (isOpen_Ioi.mem_nhds hw2_pos)
  have hnhds_all := Filter.inter_mem hnhds_B (Filter.inter_mem hnhds_z (Filter.inter_mem hnhds_nuE
    (Filter.inter_mem hnhds_w0 (Filter.inter_mem hnhds_w1 hnhds_w2))))
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hnhds_all ?_)
  rintro y ⟨hyB, hyz, hynuE, hy0, hy1, hy2⟩
  refine ⟨(mem_pursuerWinRegion_iff y).mpr hyB, (mem_barrierCylinderSet_iff y).mpr ⟨hyz, ?_⟩⟩
  rw [projectedConvexHull_def, mem_convexHull_iff]
  intro s hs_sub hs_conv
  have hp0 : projXY (y.2 0) ∈ s := hs_sub (by simp)
  have hp1 : projXY (y.2 1) ∈ s := hs_sub (by simp)
  have hp2 : projXY (y.2 2) ∈ s := hs_sub (by simp)
  set l0 := nu y 0 / nuE y
  set l1 := nu y 1 / nuE y
  set l2 := nu y 2 / nuE y
  have hl_sum : l0 + l1 + l2 = 1 := by
    have hsum : nu y 0 + nu y 1 + nu y 2 = nuE y := sub_eq_zero.mp (nu_sum_sub_nuE y)
    calc l0 + l1 + l2 = (nu y 0 + nu y 1 + nu y 2) / nuE y := by dsimp [l0, l1, l2]; ring
      _ = nuE y / nuE y := by rw [hsum]
      _ = 1 := div_self hynuE
  have h12_pos : 0 < l1 + l2 := add_pos hy1 hy2
  have h12_ne : l1 + l2 ≠ 0 := ne_of_gt h12_pos
  have hp12 : ((l1 / (l1 + l2)) • projXY (y.2 1) + (l2 / (l1 + l2)) • projXY (y.2 2)) ∈ s := by
    refine hs_conv hp1 hp2 (div_nonneg (le_of_lt hy1) (le_of_lt h12_pos))
      (div_nonneg (le_of_lt hy2) (le_of_lt h12_pos)) ?_
    field_simp
  have hpall := hs_conv hp0 hp12 (le_of_lt hy0) (le_of_lt h12_pos) (by linarith)
  have hcomb : l0 • projXY (y.2 0) + (l1 + l2) •
      ((l1 / (l1 + l2)) • projXY (y.2 1) + (l2 / (l1 + l2)) • projXY (y.2 2)) = projXY y.1 := by
    have hc0 :
        (l0 • projXY (y.2 0) + (l1 + l2) •
          ((l1 / (l1 + l2)) • projXY (y.2 1) + (l2 / (l1 + l2)) • projXY (y.2 2))) 0 =
        projXY y.1 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, projXY_apply_zero]
      have hcancel :
          l0 * y.2 0 0 + (l1 + l2) * (l1 / (l1 + l2) * y.2 1 0 + l2 / (l1 + l2) * y.2 2 0) =
            l0 * y.2 0 0 + l1 * y.2 1 0 + l2 * y.2 2 0 := by
        field_simp; ring
      rw [hcancel]
      dsimp [l0, l1, l2]
      calc (nu y 0 / nuE y) * y.2 0 0 + (nu y 1 / nuE y) * y.2 1 0 + (nu y 2 / nuE y) * y.2 2 0
          = (nu y 0 * y.2 0 0 + nu y 1 * y.2 1 0 + nu y 2 * y.2 2 0) / nuE y := by ring
        _ = (nuE y * y.1 0) / nuE y := by
            congr 1; simp only [nu_zero, nu_one, nu_two, nuE_def]; ring
        _ = y.1 0 := mul_div_cancel_left₀ _ hynuE
    have hc1 :
        (l0 • projXY (y.2 0) + (l1 + l2) •
          ((l1 / (l1 + l2)) • projXY (y.2 1) + (l2 / (l1 + l2)) • projXY (y.2 2))) 1 =
        projXY y.1 1 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, projXY_apply_one]
      have hcancel :
          l0 * y.2 0 1 + (l1 + l2) * (l1 / (l1 + l2) * y.2 1 1 + l2 / (l1 + l2) * y.2 2 1) =
            l0 * y.2 0 1 + l1 * y.2 1 1 + l2 * y.2 2 1 := by
        field_simp; ring
      rw [hcancel]
      dsimp [l0, l1, l2]
      calc (nu y 0 / nuE y) * y.2 0 1 + (nu y 1 / nuE y) * y.2 1 1 + (nu y 2 / nuE y) * y.2 2 1
          = (nu y 0 * y.2 0 1 + nu y 1 * y.2 1 1 + nu y 2 * y.2 2 1) / nuE y := by ring
        _ = (nuE y * y.1 1) / nuE y := by
            congr 1; simp only [nu_zero, nu_one, nu_two, nuE_def]; ring
        _ = y.1 1 := mul_div_cancel_left₀ _ hynuE
    ext j
    fin_cases j
    · exact hc0
    · exact hc1
  rwa [hcomb] at hpall

/-- **Example 4 (`GPlane3D.tex`, lines 653–658), greedy-descent payoff bound**:
starting from `example2State` (`z_E(0) = 5.15`), if `E` follows the greedy downward heading
`u_E = (0, 0, -1)` up to any capture time `t_f < 5.15 - V(x_0)` (in particular Example 4's
capture time `t_f = 5.15 - 2.130 = 3.020`), then the terminal separation `z_E(t_f) = 5.15 - t_f`
strictly exceeds `V(x_0)`. -/
private lemma example4_greedy_payoff_gt_value {tf : ℝ} (htf : tf < 5.15 - valueFn example2State) :
    valueFn example2State < (example2State.1 + tf • (!₂[(0 : ℝ), 0, -1])) 2 := by
  have hz : example2State.1 2 = 5.15 := by simp [example2State]
  have hu : (![(0 : ℝ), 0, -1] : Fin 3 → ℝ) 2 = -1 := rfl
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz]
  change valueFn example2State < 5.15 + tf * (![(0 : ℝ), 0, -1] : Fin 3 → ℝ) 2
  rw [hu]
  linarith

/-- **Example 4 (`GPlane3D.tex`, lines 639–658)**: starting from `x_0 = example2State`, when the
evader plays the greedy downward heading `u_E = (0, 0, -1)` toward `Ω_G`, there exist
piecewise-admissible unit-speed pursuer controls `u_P` that initially follow the optimal
state-feedback strategy `u_P^*(x_0)` on `(0, 0.169)` and execute Example 4's two guidance
switches at `t_1 = 0.169` and `t_2 = 2.588` such that `P_2` captures `E` at `t_f = 3.020`
with terminal separation `z_E(t_f) = 2.130 > V(x_0)`. -/
theorem example4_greedy_suboptimal :
    ∃ (x : ℝ → State) (uP : ℝ → Fin 3 → Point3),
      x 0 = example2State ∧
      ContinuousOn x (Set.Icc 0 3.020) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 3.020,
        (x t).1 = example2State.1 + t • (!₂[(0 : ℝ), 0, -1] : Point3)) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 0.169, uP t = optStrategyP example2State) ∧
      IsAdmissibleTrajectory (Set.Ioo (0 : ℝ) 0.169) x (fun _ ↦ !₂[0, 0, -1]) uP ∧
      IsAdmissibleTrajectory (Set.Ioo (0.169 : ℝ) 2.588) x (fun _ ↦ !₂[0, 0, -1]) uP ∧
      IsAdmissibleTrajectory (Set.Ioo (2.588 : ℝ) 3.020) x (fun _ ↦ !₂[0, 0, -1]) uP ∧
      (x 3.020).2 1 = (x 3.020).1 ∧
      x 3.020 ∈ captureSet ∧
      terminalPayoff (x 3.020) = 2.130 ∧
      valueFn example2State < terminalPayoff (x 3.020) := by
  let t1 : ℝ := 0.169
  let t2 : ℝ := 2.588
  let tf : ℝ := 3.020
  let Δ1 : ℝ := t2 - t1
  let Δ2 : ℝ := tf - t2
  let uE0 : Point3 := !₂[(0 : ℝ), 0, -1]
  have huE0_mem : uE0 ∈ controlSet := by
    rw [mem_controlSet_iff, ← Real.sqrt_sq (norm_nonneg _), point3_norm_sq']
    simp [uE0]
  have hlam : detLambda example2State ≠ 0 := example2_joint_hypotheses.2.2.2.1
  let uP0 : Fin 3 → Point3 := optStrategyP example2State
  have huP0_mem : ∀ i : Fin 3, uP0 i ∈ controlSet := optStrategyP_mem_controlSet hlam
  let q : Point3 := example2State.1 + tf • uE0
  let p0 : Point3 := example2State.2 1
  let p1 : Point3 := p0 + t1 • uP0 1
  let δ : Point3 := q - p1
  let d : ℝ := ‖δ‖
  have hq_p0_sq : ‖q - p0‖ ^ 2 = 6.6565 := by
    rw [point3_norm_sq']
    simp [q, p0, tf, uE0, example2State, example1Pursuers]
    norm_num
  have hq_p0_gt : 2.5 < ‖q - p0‖ := by nlinarith [norm_nonneg (q - p0)]
  have hq_p0_lt : ‖q - p0‖ < 2.6 := by nlinarith [norm_nonneg (q - p0)]
  have hdiff : ‖(q - p0) - δ‖ = 0.169 := by
    have heq : (q - p0) - δ = t1 • uP0 1 := by dsimp [δ, p1]; abel
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.169),
      (mem_controlSet_iff _).mp (huP0_mem 1), mul_one]
  have hd_gt : 2.331 < d := by
    have h := norm_le_norm_sub_add (q - p0) δ
    dsimp [d] at *; linarith
  have hd_lt : d < 2.769 := by
    have h : d ≤ ‖q - p0‖ + ‖(q - p0) - δ‖ := by
      have htri := norm_sub_le (q - p0) ((q - p0) - δ)
      have heq : (q - p0) - ((q - p0) - δ) = δ := by abel
      rw [heq] at htri
      exact htri
    linarith
  have hd_pos : 0 < d := by linarith
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  let e1 : Point3 := d⁻¹ • δ
  have he1_norm : ‖e1‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hd_pos)), inv_mul_cancel₀ hd_ne]
  let wperp : Point3 := !₂[-e1 1, e1 0, 0]
  let e2 : Point3 := if e1 0 = 0 ∧ e1 1 = 0 then !₂[1, 0, 0] else (‖wperp‖)⁻¹ • wperp
  have he2_norm : ‖e2‖ = 1 := by
    dsimp [e2]
    split_ifs with h0
    · rw [← Real.sqrt_sq (norm_nonneg _), point3_norm_sq']; simp
    · have hw_ne : wperp ≠ 0 := by
        intro hw0
        apply h0
        have h0' := congrArg (fun p : Point3 ↦ p 0) hw0
        have h1' := congrArg (fun p : Point3 ↦ p 1) hw0
        simp only [wperp, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h0' h1'
        exact ⟨h1', by linarith⟩
      have hwn : ‖wperp‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hwn]
  have he12_orth : inner ℝ e1 e2 = 0 := by
    dsimp [e2]
    split_ifs with h0
    · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, h0.1, h0.2, mul_zero, add_zero]
      norm_num
    · rw [inner_smul_right]
      have hin : inner ℝ e1 wperp = 0 := by
        have hw0 : wperp 0 = -e1 1 := rfl
        have hw1 : wperp 1 = e1 0 := rfl
        have hw2 : wperp 2 = 0 := rfl
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
          hw0, hw1, hw2]
        ring
      rw [hin, mul_zero]
  let α : ℝ := (Δ1 ^ 2 + d ^ 2 - Δ2 ^ 2) / (2 * d * Δ1)
  have hΔ1 : Δ1 = 2.419 := by norm_num [Δ1, t1, t2]
  have hΔ2 : Δ2 = 0.432 := by norm_num [Δ2, t2, tf]
  have hΔ1_pos : 0 < Δ1 := by rw [hΔ1]; norm_num
  have hΔ2_pos : 0 < Δ2 := by rw [hΔ2]; norm_num
  have hden_pos : 0 < 2 * d * Δ1 := by positivity
  have halpha_lt : 1 - α ^ 2 > 0 := by
    have hnum : (2 * d * Δ1) ^ 2 - (Δ1 ^ 2 + d ^ 2 - Δ2 ^ 2) ^ 2 =
        (Δ2 ^ 2 - (d - Δ1) ^ 2) * ((d + Δ1) ^ 2 - Δ2 ^ 2) := by ring
    have hf1 : 0 < Δ2 ^ 2 - (d - Δ1) ^ 2 := by rw [hΔ1, hΔ2]; nlinarith
    have hf2 : 0 < (d + Δ1) ^ 2 - Δ2 ^ 2 := by rw [hΔ1, hΔ2]; nlinarith
    have hsq : 1 - α ^ 2 =
        ((2 * d * Δ1) ^ 2 - (Δ1 ^ 2 + d ^ 2 - Δ2 ^ 2) ^ 2) / (2 * d * Δ1) ^ 2 := by
      dsimp [α]; field_simp
    rw [hsq, hnum]
    exact div_pos (mul_pos hf1 hf2) (sq_pos_of_pos hden_pos)
  let β : ℝ := Real.sqrt (1 - α ^ 2)
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    dsimp [β]; rw [Real.sq_sqrt (le_of_lt halpha_lt)]; ring
  let v2 : Point3 := α • e1 + β • e2
  have hv2_mem : v2 ∈ controlSet := by
    rw [mem_controlSet_iff, ← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, norm_smul α e1,
      norm_smul β e2, he1_norm, he2_norm, Real.norm_eq_abs, Real.norm_eq_abs, inner_smul_left,
      inner_smul_right, he12_orth]
    simp only [mul_one, sq_abs, mul_zero, add_zero]
    rw [show α ^ 2 + β ^ 2 = 1 from hαβ, Real.sqrt_one]
  let p2 : Point3 := p1 + Δ1 • v2
  have hqp2_sq : ‖q - p2‖ ^ 2 = Δ2 ^ 2 := by
    have hqp2 : q - p2 = (d - Δ1 * α) • e1 - (Δ1 * β) • e2 := by
      have hδ : δ = d • e1 := by
        dsimp [e1]
        rw [smul_smul, mul_inv_cancel₀ hd_ne, one_smul]
      calc q - p2 = δ - Δ1 • (α • e1 + β • e2) := by dsimp [p2, δ]; abel
        _ = d • e1 - (Δ1 * α) • e1 - (Δ1 * β) • e2 := by
          rw [hδ, smul_add, sub_add_eq_sub_sub, smul_smul Δ1 α e1, smul_smul Δ1 β e2]
        _ = (d - Δ1 * α) • e1 - (Δ1 * β) • e2 := by rw [← sub_smul]
    rw [hqp2, norm_sub_sq_real, norm_smul (d - Δ1 * α) e1, norm_smul (Δ1 * β) e2, he1_norm,
      he2_norm, Real.norm_eq_abs, Real.norm_eq_abs, inner_smul_left, inner_smul_right, he12_orth]
    simp only [mul_one, sq_abs, mul_zero, sub_zero]
    have h2d : 2 * d * Δ1 * α = Δ1 ^ 2 + d ^ 2 - Δ2 ^ 2 := by
      dsimp [α]; field_simp
    calc (d - Δ1 * α) ^ 2 + (Δ1 * β) ^ 2
        = d ^ 2 - (2 * d * Δ1 * α) + Δ1 ^ 2 * (α ^ 2 + β ^ 2) := by ring
      _ = d ^ 2 - (Δ1 ^ 2 + d ^ 2 - Δ2 ^ 2) + Δ1 ^ 2 * 1 := by rw [h2d, hαβ]
      _ = Δ2 ^ 2 := by ring
  have hqp2_norm : ‖q - p2‖ = Δ2 := by nlinarith [norm_nonneg (q - p2)]
  let w2 : Point3 := Δ2⁻¹ • (q - p2)
  have hw2_mem : w2 ∈ controlSet := by
    rw [mem_controlSet_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hΔ2_pos)),
      hqp2_norm, inv_mul_cancel₀ (ne_of_gt hΔ2_pos)]
  let vP : Fin 3 → Point3 := fun i ↦ if i = 1 then v2 else uP0 i
  let wP : Fin 3 → Point3 := fun i ↦ if i = 1 then w2 else uP0 i
  have hvP_mem : ∀ i : Fin 3, vP i ∈ controlSet := fun i ↦ by
    dsimp [vP]; split_ifs with hi
    · exact hv2_mem
    · exact huP0_mem i
  have hwP_mem : ∀ i : Fin 3, wP i ∈ controlSet := fun i ↦ by
    dsimp [wP]; split_ifs with hi
    · exact hw2_mem
    · exact huP0_mem i
  let uP : ℝ → Fin 3 → Point3 := fun t ↦ if t ≤ t1 then uP0 else if t ≤ t2 then vP else wP
  let xE : ℝ → Point3 := fun t ↦ example2State.1 + t • uE0
  let xP : ℝ → Fin 3 → Point3 := fun t i ↦
    if t ≤ t1 then example2State.2 i + t • uP0 i
    else if t ≤ t2 then example2State.2 i + t1 • uP0 i + (t - t1) • vP i
    else example2State.2 i + t1 • uP0 i + Δ1 • vP i + (t - t2) • wP i
  let x : ℝ → State := fun t ↦ (xE t, xP t)
  refine ⟨x, uP, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j
    · simp [x, xE]
    · simp only [x, xP]
      rw [ite_pos' (by norm_num [t1] : (0 : ℝ) ≤ t1)]
      simp
  · refine Continuous.continuousOn ?_
    refine Continuous.prodMk (continuous_const.add (continuous_id.smul continuous_const)) ?_
    refine continuous_pi fun i ↦ Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · exact continuous_const.add (continuous_id.smul continuous_const)
    · refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
      · exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
      · exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
      · intro t ht; subst ht; simp [Δ1]
    · intro t ht; subst ht
      have ht12 : t1 ≤ t2 := by norm_num [t1, t2]
      simp [ht12]
  · intro t _; rfl
  · intro t ht
    dsimp [uP]
    exact ite_pos' (le_of_lt ht.2)
  · rw [isAdmissibleTrajectory_def]
    intro t ht
    have huP_eq : uP t = uP0 := by
      dsimp [uP]; exact ite_pos' (le_of_lt ht.2)
    have hid : HasDerivAt (fun r : ℝ ↦ r) 1 t := hasDerivAt_id t
    refine ⟨huE0_mem, fun i ↦ by rw [huP_eq]; exact huP0_mem i, ?_, ?_⟩
    · simpa [x, xE] using (hid.smul_const uE0).const_add example2State.1
    · intro i
      have hderiv : HasDerivAt (fun s : ℝ ↦ example2State.2 i + s • uP0 i) (uP0 i) t := by
        simpa using (hid.smul_const (uP0 i)).const_add (example2State.2 i)
      have hev : (fun s ↦ (x s).2 i) =ᶠ[nhds t] (fun s ↦ example2State.2 i + s • uP0 i) := by
        filter_upwards [Iio_mem_nhds ht.2] with s hs
        have hs1 : s ≤ t1 := le_of_lt hs
        simp only [x, xP]
        rw [ite_pos' hs1]
      rw [huP_eq]
      exact hderiv.congr_of_eventuallyEq hev
  · rw [isAdmissibleTrajectory_def]
    intro t ht
    have hnot1 : ¬ t ≤ t1 := not_le.mpr ht.1
    have huP_eq : uP t = vP := by
      dsimp [uP]
      rw [ite_neg' hnot1, ite_pos' (le_of_lt ht.2)]
    have hid : HasDerivAt (fun r : ℝ ↦ r) 1 t := hasDerivAt_id t
    refine ⟨huE0_mem, fun i ↦ by rw [huP_eq]; exact hvP_mem i, ?_, ?_⟩
    · simpa [x, xE] using (hid.smul_const uE0).const_add example2State.1
    · intro i
      have hderiv : HasDerivAt
          (fun s : ℝ ↦ example2State.2 i + t1 • uP0 i + (s - t1) • vP i) (vP i) t := by
        simpa using ((hid.sub_const t1).smul_const (vP i)).const_add
          (example2State.2 i + t1 • uP0 i)
      have hev : (fun s ↦ (x s).2 i) =ᶠ[nhds t]
          (fun s ↦ example2State.2 i + t1 • uP0 i + (s - t1) • vP i) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        have hs1 : ¬ s ≤ t1 := not_le.mpr hs.1
        have hs2 : s ≤ t2 := le_of_lt hs.2
        simp only [x, xP]
        rw [ite_neg' hs1, ite_pos' hs2]
      rw [huP_eq]
      exact hderiv.congr_of_eventuallyEq hev
  · rw [isAdmissibleTrajectory_def]
    intro t ht
    have hnot1 : ¬ t ≤ t1 := not_le.mpr (lt_trans (by norm_num [t1, t2]) ht.1)
    have hnot2 : ¬ t ≤ t2 := not_le.mpr ht.1
    have huP_eq : uP t = wP := by
      dsimp [uP]
      rw [ite_neg' hnot1, ite_neg' hnot2]
    have hid : HasDerivAt (fun r : ℝ ↦ r) 1 t := hasDerivAt_id t
    refine ⟨huE0_mem, fun i ↦ by rw [huP_eq]; exact hwP_mem i, ?_, ?_⟩
    · simpa [x, xE] using (hid.smul_const uE0).const_add example2State.1
    · intro i
      have hderiv : HasDerivAt
          (fun s : ℝ ↦ example2State.2 i + t1 • uP0 i + Δ1 • vP i + (s - t2) • wP i)
          (wP i) t := by
        simpa using ((hid.sub_const t2).smul_const (wP i)).const_add
          (example2State.2 i + t1 • uP0 i + Δ1 • vP i)
      have hev : (fun s ↦ (x s).2 i) =ᶠ[nhds t]
          (fun s ↦ example2State.2 i + t1 • uP0 i + Δ1 • vP i + (s - t2) • wP i) := by
        filter_upwards [Ioi_mem_nhds ht.1] with s hs
        have hs1 : ¬ s ≤ t1 := not_le.mpr (lt_trans (by norm_num [t1, t2]) hs)
        have hs2 : ¬ s ≤ t2 := not_le.mpr hs
        simp only [x, xP]
        rw [ite_neg' hs1, ite_neg' hs2]
      rw [huP_eq]
      exact hderiv.congr_of_eventuallyEq hev
  · have hnot1 : ¬ tf ≤ t1 := by norm_num [tf, t1]
    have hnot2 : ¬ tf ≤ t2 := by norm_num [tf, t2]
    have hP2_eq : (x tf).2 1 = p2 + Δ2 • w2 := by
      change xP tf 1 = p2 + Δ2 • w2
      dsimp [xP]
      rw [ite_neg' hnot1, ite_neg' hnot2]
      simp [p2, p1, p0, vP, wP, Δ2]
    change (x tf).2 1 = (x tf).1
    rw [hP2_eq]
    calc p2 + Δ2 • w2
        = p2 + (Δ2 * Δ2⁻¹) • (q - p2) := by simp [w2, smul_smul]
      _ = p2 + (q - p2) := by rw [mul_inv_cancel₀ (ne_of_gt hΔ2_pos), one_smul]
      _ = q := add_sub_cancel _ _
  · rw [mem_captureSet_iff]
    refine ⟨1, ?_⟩
    have hnot1 : ¬ tf ≤ t1 := by norm_num [tf, t1]
    have hnot2 : ¬ tf ≤ t2 := by norm_num [tf, t2]
    have hP2_eq : (x tf).2 1 = p2 + Δ2 • w2 := by
      change xP tf 1 = p2 + Δ2 • w2
      dsimp [xP]
      rw [ite_neg' hnot1, ite_neg' hnot2]
      simp [p2, p1, p0, vP, wP, Δ2]
    change (x tf).2 1 = (x tf).1
    rw [hP2_eq]
    calc p2 + Δ2 • w2
        = p2 + (Δ2 * Δ2⁻¹) • (q - p2) := by simp [w2, smul_smul]
      _ = p2 + (q - p2) := by rw [mul_inv_cancel₀ (ne_of_gt hΔ2_pos), one_smul]
      _ = q := add_sub_cancel _ _
  · simp [terminalPayoff_apply, x, xE, example2State, uE0]
    norm_num
  · have hpay : terminalPayoff (x 3.020) = (example2State.1 + (3.020 : ℝ) • uE0) 2 := by
      simp [terminalPayoff_apply, x, xE]
    rw [hpay]
    refine example4_greedy_payoff_gt_value ?_
    have hV : valueFn example2State < 1.196 := by
      have h := example2_joint_hypotheses.2.2.2.2.2.2.1
      linarith [(abs_lt.mp h).2]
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
