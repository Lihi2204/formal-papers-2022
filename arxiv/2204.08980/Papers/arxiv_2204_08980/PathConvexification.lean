module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Freire, Xiangru Xu, "Optimal Control
   for Kinematic Bicycle Model with Continuous-time Safety Guarantees: A Sequential Second-order
   Cone Programming Approach", arXiv:2204.08980 (v1), https://arxiv.org/abs/2204.08980, DOI:
   https://doi.org/10.1109/LRA.2022.3204903. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08980.FlatnessSafety

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Path Convexification, `PATH-SOCP`, and `TIME-SOCP` (`arXiv:2204.08980v1`, §IV-A & §IV-B)

This module proves second-order cone (SOC) algebraic equivalences and convexity of planar SOC
constraint sets, $C^2$ regularity, endpoint interpolation, and derivative convex-hull bounds for
clamped uniform B-spline paths, the convex steering-angle relaxation (Proposition 2,
`\label{cvx_gamma}`), the convex obstacle-avoidance relaxation (Proposition 3, `\label{cvx_obs}`),
the full path-property package implied by feasibility in `PATH-SOCP` (`\eqref{A-SOCP}`), and the
SOCP epigraph reformulation and exact constant-acceleration segment-duration integral for
`TIME-SOCP` (`\eqref{B-SOCP}`, `\eqref{time_int}`).

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* SOC algebra & convexity: `memSOC_fin2_iff`, `memSOC_rotated_iff`, `memSOC_rotated_one_iff`,
  `convex_socSet`.
* B-spline path regularity, endpoints & convex-hull bounds: `isPath_bsplinePath`,
  `bsplinePath_zero`, `bsplinePath_one`, `pathDeriv_bsplinePath_zero`,
  `pathDeriv_bsplinePath_one`, `inner_pathDeriv_bsplinePath_ge`,
  `norm_pathDeriv_bsplinePath_le`, `norm_pathDeriv2_bsplinePath_le`.
* Steering-angle & obstacle convexification: `prop2_pathCurvature_bound`, `prop2_steeringSafety`,
  `prop3_path_mem_of_convex`, `prop3_obstacleSafety_convex`, `prop3_obstacleSafety_soc`.
* `PATH-SOCP` & `TIME-SOCP`: `pathSocp_consequences`, `timeSocp_soc1_iff`, `timeSocp_soc2_iff`,
  `timeSocp_epigraph_lower_bound`, `timeSocp_segment_integral_eq`.
-/

public section

namespace Papers.arxiv_2204_08980

/-! ### 1. Second-Order Cone Algebra and Convexity -/

/-- Exact characterization of $2$D Lorentz cone membership `memSOC !₂[a, b] c` as
`0 ≤ c ∧ a ^ 2 + b ^ 2 ≤ c ^ 2`. -/
theorem memSOC_fin2_iff (a b c : ℝ) :
    memSOC !₂[a, b] c ↔ 0 ≤ c ∧ a ^ 2 + b ^ 2 ≤ c ^ 2 := by
  rw [memSOC_iff]
  have hnorm_sq : ‖(!₂[a, b] : Pos)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hnn : 0 ≤ ‖(!₂[a, b] : Pos)‖ := norm_nonneg _
  constructor
  · intro h
    refine ⟨hnn.trans h, ?_⟩
    rw [← hnorm_sq]
    nlinarith
  · rintro ⟨hc, hsq⟩
    rw [← hnorm_sq] at hsq
    nlinarith

/-- Rotated second-order cone identity:
`memSOC !₂[2 * u, x - y] (x + y)` holds if and only if `0 ≤ x + y` and `u ^ 2 ≤ x * y`. -/
theorem memSOC_rotated_iff (u x y : ℝ) :
    memSOC !₂[2 * u, x - y] (x + y) ↔ 0 ≤ x + y ∧ u ^ 2 ≤ x * y := by
  rw [memSOC_fin2_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by nlinarith⟩

/-- Unit-scaled rotated second-order cone identity:
`memSOC !₂[2 * u, x - 1] (x + 1)` holds if and only if `u ^ 2 ≤ x`. -/
theorem memSOC_rotated_one_iff (u x : ℝ) :
    memSOC !₂[2 * u, x - 1] (x + 1) ↔ u ^ 2 ≤ x := by
  rw [memSOC_rotated_iff]
  constructor
  · rintro ⟨_, h⟩
    linarith
  · intro h
    exact ⟨by nlinarith [sq_nonneg u], by linarith⟩

/-- Every planar second-order cone constraint set
$\{\mathbf{r} \in \mathbb{R}^2 : \|A \mathbf{r} + \mathbf{b}\|_2
\le \mathbf{c}^T \mathbf{r} + d\}$ is convex. -/
theorem convex_socSet {n : ℕ} (A : Pos →L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) (c : Pos) (d : ℝ) :
    Convex ℝ (socSet A b c d) := by
  intro r₁ hr₁ r₂ hr₂ w₁ w₂ hw₁ hw₂ hw
  rw [mem_socSet_iff, memSOC_iff] at hr₁ hr₂ ⊢
  have haff : A (w₁ • r₁ + w₂ • r₂) + b = w₁ • (A r₁ + b) + w₂ • (A r₂ + b) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add]
    have hb : b = w₁ • b + w₂ • b := by rw [← add_smul, hw, one_smul]
    conv_lhs => rw [hb]
    abel
  calc
    ‖A (w₁ • r₁ + w₂ • r₂) + b‖
        = ‖w₁ • (A r₁ + b) + w₂ • (A r₂ + b)‖ := by rw [haff]
    _ ≤ ‖w₁ • (A r₁ + b)‖ + ‖w₂ • (A r₂ + b)‖ := norm_add_le _ _
    _ = w₁ * ‖A r₁ + b‖ + w₂ * ‖A r₂ + b‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hw₁, Real.norm_of_nonneg hw₂]
    _ ≤ w₁ * (inner ℝ c r₁ + d) + w₂ * (inner ℝ c r₂ + d) := by
        gcongr
    _ = inner ℝ c (w₁ • r₁ + w₂ • r₂) + d := by
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        linear_combination d * hw

/-! ### 2. B-Spline Path Regularity, Endpoint Interpolation, and Convex-Hull Bounds -/

/-- Every clamped uniform B-spline path of degree `d ≥ 3` (`d ≤ N`) is a $C^2$ path
on `[0, 1]`. -/
theorem isPath_bsplinePath {d N : ℕ} (hd : 3 ≤ d) (hdN : d ≤ N) (Θ : Fin (N + 1) → Pos) :
    IsPath (bsplinePath d N Θ) := by
  rw [bsplinePath_def]
  have hcd := BSpline.contDiffOn_clampedUniformCurve (by omega) hdN zero_lt_one Θ
  exact hcd.of_le (by exact_mod_cast (by omega : 2 ≤ d - 1))

/-- Left-endpoint interpolation of a B-spline path: `bsplinePath d N Θ 0 = Θ 0`. -/
theorem bsplinePath_zero {d N : ℕ} (hdN : d ≤ N) (Θ : Fin (N + 1) → Pos) :
    bsplinePath d N Θ 0 = Θ 0 := by
  rw [bsplinePath_def]
  exact BSpline.clampedUniformCurve_left hdN zero_lt_one Θ

/-- Right-endpoint interpolation of a B-spline path: `bsplinePath d N Θ 1 = Θ (Fin.last N)`. -/
theorem bsplinePath_one {d N : ℕ} (hdN : d ≤ N) (Θ : Fin (N + 1) → Pos) :
    bsplinePath d N Θ 1 = Θ (Fin.last N) := by
  rw [bsplinePath_def]
  exact BSpline.clampedUniformCurve_right hdN zero_lt_one Θ

/-- Left-endpoint tangent interpolation of a B-spline path:
`pathDeriv (bsplinePath d N Θ) 0 = bsplinePathVcp d N Θ 1 ⟨1, _⟩`. -/
theorem pathDeriv_bsplinePath_zero {d N : ℕ} (hd : 2 ≤ d) (hdN : d ≤ N)
    (Θ : Fin (N + 1) → Pos) :
    pathDeriv (bsplinePath d N Θ) 0 = bsplinePathVcp d N Θ 1 ⟨1, by omega⟩ := by
  rw [pathDeriv_def, bsplinePath_def, bsplinePathVcp_def]
  have h := BSpline.iteratedDerivWithin_clampedUniformCurve_left (r := 1)
    (by omega) hdN zero_lt_one Θ
  rwa [iteratedDerivWithin_one] at h

/-- Right-endpoint tangent interpolation of a B-spline path:
`pathDeriv (bsplinePath d N Θ) 1 = bsplinePathVcp d N Θ 1 ⟨N, _⟩`. -/
theorem pathDeriv_bsplinePath_one {d N : ℕ} (hd : 2 ≤ d) (hdN : d ≤ N)
    (Θ : Fin (N + 1) → Pos) :
    pathDeriv (bsplinePath d N Θ) 1 = bsplinePathVcp d N Θ 1 ⟨N, by omega⟩ := by
  rw [pathDeriv_def, bsplinePath_def, bsplinePathVcp_def]
  have h := BSpline.iteratedDerivWithin_clampedUniformCurve_right (r := 1)
    (by omega) hdN zero_lt_one Θ
  rwa [iteratedDerivWithin_one] at h

/-- Supporting-hyperplane lower bound on the first derivative of a B-spline path from its active
first-order virtual control points. -/
theorem inner_pathDeriv_bsplinePath_ge {d N : ℕ} {rHat : Pos} {vUnder : ℝ}
    {Θ : Fin (N + 1) → Pos} (hd : 3 ≤ d) (hdN : d ≤ N)
    (hVcp : ∀ j : Fin (N + 2), 1 ≤ j.val → j.val ≤ N →
      vUnder ≤ inner ℝ rHat (bsplinePathVcp d N Θ 1 j)) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, vUnder ≤ inner ℝ rHat (pathDeriv (bsplinePath d N Θ) u) := by
  intro u hu
  let S : Set Pos := {w | vUnder ≤ inner ℝ rHat w}
  have hS : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change vUnder ≤ inner ℝ rHat (a • x + b • y)
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hx' : vUnder ≤ inner ℝ rHat x := hx
    have hy' : vUnder ≤ inner ℝ rHat y := hy
    calc
      vUnder = (a + b) * vUnder := by rw [hab, one_mul]
      _ = a * vUnder + b * vUnder := add_mul a b vUnder
      _ ≤ a * inner ℝ rHat x + b * inner ℝ rHat y := by gcongr
  have hmem := BSpline.iteratedDerivWithin_clampedUniformCurve_mem_of_convex
    (d := d) (N := N) (r := 1) (by omega) hdN zero_lt_one Θ hS
    (fun j hlo hhi ↦ by
      have hj := hVcp j hlo hhi
      rwa [bsplinePathVcp_def] at hj) hu
  rw [pathDeriv_def, bsplinePath_def]
  simpa [S, iteratedDerivWithin_one] using hmem

/-- Euclidean norm upper bound on the first derivative of a B-spline path from its active
first-order virtual control points. -/
theorem norm_pathDeriv_bsplinePath_le {d N : ℕ} {vOver : ℝ} {Θ : Fin (N + 1) → Pos}
    (hd : 3 ≤ d) (hdN : d ≤ N)
    (hVcp : ∀ j : Fin (N + 2), 1 ≤ j.val → j.val ≤ N →
      ‖bsplinePathVcp d N Θ 1 j‖ ≤ vOver) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv (bsplinePath d N Θ) u‖ ≤ vOver := by
  intro u hu
  have hmem := BSpline.iteratedDerivWithin_clampedUniformCurve_mem_of_convex
    (d := d) (N := N) (r := 1) (by omega) hdN zero_lt_one Θ
    (convex_closedBall (0 : Pos) vOver)
    (fun j hlo hhi ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hj := hVcp j hlo hhi
      rwa [bsplinePathVcp_def] at hj) hu
  rw [pathDeriv_def, bsplinePath_def]
  simpa [Metric.mem_closedBall, dist_zero_right, iteratedDerivWithin_one] using hmem

/-- Euclidean norm upper bound on the second derivative of a B-spline path from its active
second-order virtual control points. -/
theorem norm_pathDeriv2_bsplinePath_le {d N : ℕ} {aBarTheta : ℝ} {Θ : Fin (N + 1) → Pos}
    (hd : 3 ≤ d) (hdN : d ≤ N)
    (hVcp : ∀ j : Fin (N + 3), 2 ≤ j.val → j.val ≤ N →
      ‖bsplinePathVcp d N Θ 2 j‖ ≤ aBarTheta) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv2 (bsplinePath d N Θ) u‖ ≤ aBarTheta := by
  intro u hu
  have hmem := BSpline.iteratedDerivWithin_clampedUniformCurve_mem_of_convex
    (d := d) (N := N) (r := 2) (by omega) hdN zero_lt_one Θ
    (convex_closedBall (0 : Pos) aBarTheta)
    (fun j hlo hhi ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hj := hVcp j hlo hhi
      rwa [bsplinePathVcp_def] at hj) hu
  rw [pathDeriv2_def, bsplinePath_def]
  simpa [Metric.mem_closedBall, dist_zero_right] using hmem

/-! ### 3. Proposition 2 (`\label{cvx_gamma}`): Convex Steering-Angle Relaxation -/

/-- **Proposition 2 (path curvature bound, `\label{cvx_gamma}`)**: under the convex
second-order cone conditions `PathSteeringCvxCond`, the discriminant bound implies
`0 < β`, `0 ≤ aBarTheta`, `0 < vUnder`, uniform directional and norm lower bounds on
$\boldsymbol{\theta}'$, the quadratic bound
$\overline{a}_\theta \le \underline{v}_\theta^2 \tan\overline{\gamma} / L$, and the
continuous-time curvature bound
$|\boldsymbol{\theta}'(u) \times \boldsymbol{\theta}''(u)| / \|\boldsymbol{\theta}'(u)\|_2^3
\le \tan\overline{\gamma} / L$ for all $u \in [0, 1]$. -/
theorem prop2_pathCurvature_bound {L γBar α : ℝ} {rHat : Pos} {d N : ℕ}
    {Θ : Fin (N + 1) → Pos} {vUnder aBarTheta β : ℝ}
    (hd : 3 ≤ d) (hdN : d ≤ N) (hL : 0 < L)
    (hγ_pos : 0 < γBar) (hγ_lt : γBar < Real.pi / 2)
    (hcond : PathSteeringCvxCond L γBar α rHat d N Θ vUnder aBarTheta β) :
    0 < β ∧
    0 ≤ aBarTheta ∧
    0 < vUnder ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, vUnder ≤ inner ℝ rHat (pathDeriv (bsplinePath d N Θ) u)) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, vUnder ≤ ‖pathDeriv (bsplinePath d N Θ) u‖) ∧
    aBarTheta ≤ vUnder ^ 2 * Real.tan γBar / L ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1,
      |cross2D (pathDeriv (bsplinePath d N Θ) u) (pathDeriv2 (bsplinePath d N Θ) u)| /
        ‖pathDeriv (bsplinePath d N Θ) u‖ ^ 3 ≤ Real.tan γBar / L) := by
  rcases hcond with ⟨hα, hrHat, _hβ0, _hv0, hVcp1, hVcp2, hsoc, hlin⟩
  have htan : 0 < Real.tan γBar := Real.tan_pos_of_pos_of_lt_pi_div_two hγ_pos hγ_lt
  set κ : ℝ := Real.tan γBar / L
  have hκ : 0 < κ := div_pos htan hL
  have hsoc' : memSOC !₂[2 * α, 4 * κ * β - 1] (4 * κ * β + 1) := by
    have h1 : 4 * Real.tan γBar / L * β = 4 * κ * β := by dsimp [κ]; ring
    have h2 : 4 * β * Real.tan γBar / L = 4 * κ * β := by dsimp [κ]; ring
    rwa [h1, h2] at hsoc
  have hdisc : α ^ 2 ≤ 4 * κ * β := (memSOC_rotated_one_iff α (4 * κ * β)).mp hsoc'
  have hβ_pos : 0 < β := by nlinarith [sq_pos_of_pos hα]
  have haBar_nonneg : 0 ≤ aBarTheta := by
    have h2 := hVcp2 ⟨2, by omega⟩ (by simp) (by dsimp; omega)
    exact (norm_nonneg _).trans h2
  have hvUnder_pos : 0 < vUnder := by nlinarith
  have hinner : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      vUnder ≤ inner ℝ rHat (pathDeriv (bsplinePath d N Θ) u) :=
    inner_pathDeriv_bsplinePath_ge hd hdN hVcp1
  have hnorm_ge : ∀ u ∈ Set.Icc (0 : ℝ) 1, vUnder ≤ ‖pathDeriv (bsplinePath d N Θ) u‖ := by
    intro u hu
    calc
      vUnder ≤ inner ℝ rHat (pathDeriv (bsplinePath d N Θ) u) := hinner u hu
      _ ≤ ‖rHat‖ * ‖pathDeriv (bsplinePath d N Θ) u‖ := real_inner_le_norm _ _
      _ = ‖pathDeriv (bsplinePath d N Θ) u‖ := by rw [hrHat, one_mul]
  have hquad : 0 ≤ κ * vUnder ^ 2 - α * vUnder + β := by
    have hsq : 0 ≤ (2 * κ * vUnder - α) ^ 2 + (4 * κ * β - α ^ 2) := by
      nlinarith [sq_nonneg (2 * κ * vUnder - α)]
    have hid : 4 * κ * (κ * vUnder ^ 2 - α * vUnder + β) =
        (2 * κ * vUnder - α) ^ 2 + (4 * κ * β - α ^ 2) := by ring
    nlinarith
  have haBar_le : aBarTheta ≤ vUnder ^ 2 * Real.tan γBar / L := by
    have hmul : vUnder ^ 2 * Real.tan γBar / L = κ * vUnder ^ 2 := by dsimp [κ]; ring
    rw [hmul]
    linarith
  have hnorm2_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv2 (bsplinePath d N Θ) u‖ ≤ aBarTheta :=
    norm_pathDeriv2_bsplinePath_le hd hdN hVcp2
  refine ⟨hβ_pos, haBar_nonneg, hvUnder_pos, hinner, hnorm_ge, haBar_le, ?_⟩
  intro u hu
  have hθ'_ge : vUnder ≤ ‖pathDeriv (bsplinePath d N Θ) u‖ := hnorm_ge u hu
  have hθ'_pos : 0 < ‖pathDeriv (bsplinePath d N Θ) u‖ := hvUnder_pos.trans_le hθ'_ge
  have hθ''_le :
      ‖pathDeriv2 (bsplinePath d N Θ) u‖ ≤ ‖pathDeriv (bsplinePath d N Θ) u‖ ^ 2 * κ := by
    have h1 : ‖pathDeriv2 (bsplinePath d N Θ) u‖ ≤ vUnder ^ 2 * κ := by
      calc
        ‖pathDeriv2 (bsplinePath d N Θ) u‖ ≤ aBarTheta := hnorm2_le u hu
        _ ≤ vUnder ^ 2 * Real.tan γBar / L := haBar_le
        _ = vUnder ^ 2 * κ := by dsimp [κ]; ring
    have hsq_le : vUnder ^ 2 ≤ ‖pathDeriv (bsplinePath d N Θ) u‖ ^ 2 := by nlinarith
    nlinarith
  rw [div_le_iff₀ (pow_pos hθ'_pos 3)]
  calc
    |cross2D (pathDeriv (bsplinePath d N Θ) u) (pathDeriv2 (bsplinePath d N Θ) u)|
        ≤ ‖pathDeriv (bsplinePath d N Θ) u‖ * ‖pathDeriv2 (bsplinePath d N Θ) u‖ :=
      abs_cross2D_le _ _
    _ ≤ ‖pathDeriv (bsplinePath d N Θ) u‖ * (‖pathDeriv (bsplinePath d N Θ) u‖ ^ 2 * κ) := by
      gcongr
    _ = Real.tan γBar / L * ‖pathDeriv (bsplinePath d N Θ) u‖ ^ 3 := by dsimp [κ]; ring

/-- **Proposition 2 (`\label{cvx_gamma}`)**: if a degree-`d` (`3 ≤ d ≤ N`) B-spline path satisfies
`PathSteeringCvxCond`, then for any speed profile mapping `[0, t_f]` into `[0, 1]`, the
parameterized trajectory satisfies both `(Φ(t), Ψ(t)) ∈ steeringSafetySet L γBar` and
`|pathSteeringAngle L (θ'(s(t))) (θ''(s(t)))| ≤ γBar` for all `t ∈ [0, t_f]`. -/
theorem prop2_steeringSafety {L γBar α φ t_f : ℝ} {rHat : Pos} {d N : ℕ}
    {Θ : Fin (N + 1) → Pos} {vUnder aBarTheta β : ℝ} {s : ℝ → ℝ}
    (hd : 3 ≤ d) (hdN : d ≤ N) (hL : 0 < L)
    (hγ_pos : 0 < γBar) (hγ_lt : γBar < Real.pi / 2)
    (hs_maps : Set.MapsTo s (Set.Icc 0 t_f) (Set.Icc 0 1))
    (hcond : PathSteeringCvxCond L γBar α rHat d N Θ vUnder aBarTheta β) :
    (∀ t ∈ Set.Icc 0 t_f,
      (paramFlatState φ t_f (bsplinePath d N Θ) s t,
        paramFlatInput t_f (bsplinePath d N Θ) s t) ∈ steeringSafetySet L γBar) ∧
    (∀ t ∈ Set.Icc 0 t_f,
      |pathSteeringAngle L (pathDeriv (bsplinePath d N Θ) (s t))
        (pathDeriv2 (bsplinePath d N Θ) (s t))| ≤ γBar) :=
  lemma1_steeringSafety_of_curvature hL hγ_pos hγ_lt hs_maps
    (prop2_pathCurvature_bound hd hdN hL hγ_pos hγ_lt hcond).2.2.2.2.2.2

/-! ### 4. Proposition 3 (`\label{cvx_obs}`): Convex Obstacle-Avoidance Relaxation -/

/-- **Proposition 3 (path containment, `\label{cvx_obs}`)**: if `D` is convex and every control
point `Θ j` lies in `D`, then `bsplinePath d N Θ u ∈ D` for all `u ∈ [0, 1]`. -/
theorem prop3_path_mem_of_convex {D : Set Pos} {d N : ℕ} (hD : Convex ℝ D)
    (hd : 1 ≤ d) (hdN : d ≤ N) {Θ : Fin (N + 1) → Pos} (hobs : PathObstacleCvxCond D N Θ) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, bsplinePath d N Θ u ∈ D := by
  intro u hu
  rw [bsplinePath_def]
  have hmem := BSpline.iteratedDerivWithin_clampedUniformCurve_mem_of_convex
    (d := d) (N := N) (r := 0) (by omega) hdN zero_lt_one Θ hD
    (fun j _ _ ↦ by simpa [BSpline.vcp_zero] using hobs j) hu
  simpa [iteratedDerivWithin_zero] using hmem

/-- **Proposition 3 (general convex obstacle-free space, `\label{cvx_obs}`)**: if `D` is convex
and `PathObstacleCvxCond D N Θ` holds, then `paramFlatState φ t_f (bsplinePath d N Θ) s t` stays
in `drivableSafetySet D` for all `t ∈ [0, t_f]`. -/
theorem prop3_obstacleSafety_convex {φ t_f : ℝ} {D : Set Pos} {d N : ℕ}
    {Θ : Fin (N + 1) → Pos} {s : ℝ → ℝ}
    (hD : Convex ℝ D) (hd : 1 ≤ d) (hdN : d ≤ N)
    (hs_maps : Set.MapsTo s (Set.Icc 0 t_f) (Set.Icc 0 1))
    (hobs : PathObstacleCvxCond D N Θ) :
    ∀ t ∈ Set.Icc 0 t_f,
      paramFlatState φ t_f (bsplinePath d N Θ) s t ∈ drivableSafetySet D :=
  lemma2_drivableSafety_of_path hs_maps (prop3_path_mem_of_convex hD hd hdN hobs)

/-- **Proposition 3 (SOC obstacle-free space, `\label{cvx_obs}`)**: specialization of
`prop3_obstacleSafety_convex` to any planar second-order cone region `socSet A b c d0`. -/
theorem prop3_obstacleSafety_soc {n : ℕ} {φ t_f : ℝ}
    {A : Pos →L[ℝ] EuclideanSpace ℝ (Fin n)} {b : EuclideanSpace ℝ (Fin n)} {c : Pos} {d0 : ℝ}
    {d N : ℕ} {Θ : Fin (N + 1) → Pos} {s : ℝ → ℝ}
    (hd : 1 ≤ d) (hdN : d ≤ N)
    (hs_maps : Set.MapsTo s (Set.Icc 0 t_f) (Set.Icc 0 1))
    (hobs : PathObstacleCvxCond (socSet A b c d0) N Θ) :
    ∀ t ∈ Set.Icc 0 t_f,
      paramFlatState φ t_f (bsplinePath d N Θ) s t ∈ drivableSafetySet (socSet A b c d0) :=
  prop3_obstacleSafety_convex (convex_socSet A b c d0) hd hdN hs_maps hobs

/-! ### 5. Consequences of `PATH-SOCP` Feasibility (`\eqref{A-SOCP}`) -/

/-- Complete package of regularity, boundary interpolation, velocity/acceleration bounds,
half-plane regularity, curvature safety, and obstacle-free containment implied by feasibility in
`PATH-SOCP` (`\eqref{A-SOCP}`). -/
theorem pathSocp_consequences {P : ProblemData} {α φ : ℝ} {d N : ℕ}
    {Θ : Fin (N + 1) → Pos} {vOver vUnder aBarTheta β : ℝ}
    (hD : Convex ℝ P.D)
    (hfeas : IsPathSocpFeasible P α (unitDir φ) d N Θ vOver vUnder aBarTheta β) :
    IsPath (bsplinePath d N Θ) ∧
    bsplinePath d N Θ 0 = statePos P.x0 ∧
    bsplinePath d N Θ 1 = statePos P.xf ∧
    pathDeriv (bsplinePath d N Θ) 0 = vOver • unitDir (statePsi P.x0) ∧
    pathDeriv (bsplinePath d N Θ) 1 = vOver • unitDir (statePsi P.xf) ∧
    0 < vUnder ∧
    vUnder ≤ vOver ∧
    0 < vOver ∧
    0 ≤ aBarTheta ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < inner ℝ (unitDir φ) (pathDeriv (bsplinePath d N Θ) u)) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv (bsplinePath d N Θ) u‖ ≤ vOver) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv2 (bsplinePath d N Θ) u‖ ≤ aBarTheta) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1,
      |cross2D (pathDeriv (bsplinePath d N Θ) u) (pathDeriv2 (bsplinePath d N Θ) u)| /
        ‖pathDeriv (bsplinePath d N Θ) u‖ ^ 3 ≤ Real.tan P.γBar / P.L) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, bsplinePath d N Θ u ∈ P.D) := by
  rcases hfeas with ⟨hd, hdN, hΘ0, hΘN, hVcp1_0, hVcp1_N, hVcp1_ub, hsteer, hobs⟩
  obtain ⟨_hβ_pos, haBar_nn, hvUnder_pos, hinner, hnorm_ge, _haBar_le, hcurv⟩ :=
    prop2_pathCurvature_bound hd hdN P.hL P.hγBar_pos P.hγBar_lt hsteer
  have hnorm1_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv (bsplinePath d N Θ) u‖ ≤ vOver :=
    norm_pathDeriv_bsplinePath_le hd hdN hVcp1_ub
  have hnorm2_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv2 (bsplinePath d N Θ) u‖ ≤ aBarTheta :=
    norm_pathDeriv2_bsplinePath_le hd hdN hsteer.2.2.2.2.2.1
  have hvUnder_le_vOver : vUnder ≤ vOver :=
    (hnorm_ge 0 ⟨le_rfl, zero_le_one⟩).trans (hnorm1_le 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨isPath_bsplinePath hd hdN Θ, ?_, ?_, ?_, ?_, hvUnder_pos, hvUnder_le_vOver,
    hvUnder_pos.trans_le hvUnder_le_vOver, haBar_nn, ?_, hnorm1_le, hnorm2_le, hcurv,
    prop3_path_mem_of_convex hD (by omega) hdN hobs⟩
  · rw [bsplinePath_zero hdN Θ]
    exact hΘ0
  · rw [bsplinePath_one hdN Θ]
    exact hΘN
  · rw [pathDeriv_bsplinePath_zero (by omega) hdN Θ]
    exact hVcp1_0
  · rw [pathDeriv_bsplinePath_one (by omega) hdN Θ]
    exact hVcp1_N
  · intro u hu
    exact hvUnder_pos.trans_le (hinner u hu)

/-! ### 6. `TIME-SOCP` Reformulation and Exact Segment Duration Integral (§IV-B) -/

/-- First second-order cone constraint of `TIME-SOCP` (`\eqref{B-SOCP}`):
`memSOC !₂[2 * c, b - 1] (b + 1)` is equivalent to `c ^ 2 ≤ b`. -/
theorem timeSocp_soc1_iff (c b : ℝ) :
    memSOC !₂[2 * c, b - 1] (b + 1) ↔ c ^ 2 ≤ b :=
  memSOC_rotated_one_iff c b

/-- Second second-order cone constraint of `TIME-SOCP` (`\eqref{B-SOCP}`):
`memSOC !₂[(2 : ℝ), cBar - d] (cBar + d)` is equivalent to `0 ≤ cBar + d ∧ 1 ≤ cBar * d`. -/
theorem timeSocp_soc2_iff (cBar d : ℝ) :
    memSOC !₂[(2 : ℝ), cBar - d] (cBar + d) ↔ 0 ≤ cBar + d ∧ 1 ≤ cBar * d := by
  simpa using memSOC_rotated_iff 1 cBar d

/-- Epigraph soundness of the `TIME-SOCP` duration objective: for any feasible point of
`TIME-SOCP`, the recovered total trajectory duration `timeSocpTotalDuration N_t b` is bounded
above by the epigraph surrogate `∑ i : Fin N_t, 2 * (1 / (N_t : ℝ)) * d i.castSucc`. -/
theorem timeSocp_epigraph_lower_bound {P : ProblemData} {θ : ℝ → Pos} {N_t : ℕ}
    {a b c d : Fin (N_t + 1) → ℝ}
    (hfeas : IsTimeSocpFeasible P θ N_t a b c d) :
    timeSocpTotalDuration N_t b ≤ ∑ i : Fin N_t, 2 * (1 / (N_t : ℝ)) * d i.castSucc := by
  rcases hfeas with ⟨_, hsoc1, hsoc2, _, _, _, _, _⟩
  rw [timeSocpTotalDuration_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [timeSocpSegmentDuration_def]
  have hci0 : c i.castSucc ≤ Real.sqrt (b i.castSucc) :=
    Real.le_sqrt_of_sq_le ((timeSocp_soc1_iff _ _).mp (hsoc1 i.castSucc))
  have hci1 : c i.succ ≤ Real.sqrt (b i.succ) :=
    Real.le_sqrt_of_sq_le ((timeSocp_soc1_iff _ _).mp (hsoc1 i.succ))
  obtain ⟨hsum_nonneg, hprod⟩ := (timeSocp_soc2_iff _ _).mp (hsoc2 i)
  have hcbar_pos : 0 < c i.succ + c i.castSucc := by
    by_contra hle
    push Not at hle
    have hd_nonneg : 0 ≤ d i.castSucc := by linarith
    linarith [mul_nonpos_of_nonpos_of_nonneg hle hd_nonneg]
  have hsum_le : c i.succ + c i.castSucc ≤ Real.sqrt (b i.succ) + Real.sqrt (b i.castSucc) :=
    add_le_add hci1 hci0
  have hinv_le : (Real.sqrt (b i.succ) + Real.sqrt (b i.castSucc))⁻¹ ≤ d i.castSucc := by
    have h1 : (Real.sqrt (b i.succ) + Real.sqrt (b i.castSucc))⁻¹ ≤
        (c i.succ + c i.castSucc)⁻¹ :=
      inv_anti₀ hcbar_pos hsum_le
    have h2 : (c i.succ + c i.castSucc)⁻¹ ≤ d i.castSucc := by
      rw [inv_eq_one_div, div_le_iff₀ hcbar_pos]
      linarith
    exact h1.trans h2
  have hΔ_nonneg : 0 ≤ 2 * (1 / (N_t : ℝ)) := by positivity
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hinv_le hΔ_nonneg

/-- Exact evaluation of the constant-acceleration segment-duration integral `\eqref{time_int}`:
for `Δs > 0`, `b₀ > 0`, `b₁ > 0`, and `2 * Δs * a = b₁ - b₀`,
$\int_{s_0}^{s_0 + \Delta s} (b_0 + 2 a (s - s_0))^{-1/2} \, \mathrm{d}s
= 2 \Delta s / (\sqrt{b_1} + \sqrt{b_0})$, handling both `a = 0` and `a ≠ 0`. -/
theorem timeSocp_segment_integral_eq {s₀ Δs a b₀ b₁ : ℝ}
    (hΔ : 0 < Δs) (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hdiff : 2 * Δs * a = b₁ - b₀) :
    ∫ s in s₀..(s₀ + Δs), (Real.sqrt (b₀ + 2 * a * (s - s₀)))⁻¹ =
      timeSocpSegmentDuration Δs b₀ b₁ := by
  rw [timeSocpSegmentDuration_def]
  rcases eq_or_ne a 0 with rfl | ha
  · have hb_eq : b₁ = b₀ := by linarith
    rw [hb_eq]
    have hsqrt_pos : 0 < Real.sqrt b₀ := Real.sqrt_pos.mpr hb₀
    simp only [mul_zero, zero_mul, add_zero, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hsqrt_pos.ne']
    ring
  · have hlin_pos : ∀ s ∈ Set.uIcc s₀ (s₀ + Δs), 0 < b₀ + 2 * a * (s - s₀) := by
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      have hcomb : Δs * (b₀ + 2 * a * (s - s₀)) =
          (s₀ + Δs - s) * b₀ + (s - s₀) * b₁ := by
        linear_combination (s - s₀) * hdiff
      have hmin_pos : 0 < min b₀ b₁ := lt_min hb₀ hb₁
      have hge : Δs * min b₀ b₁ ≤ (s₀ + Δs - s) * b₀ + (s - s₀) * b₁ := by
        have h1 : (s₀ + Δs - s) * min b₀ b₁ ≤ (s₀ + Δs - s) * b₀ :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith [hs.2])
        have h2 : (s - s₀) * min b₀ b₁ ≤ (s - s₀) * b₁ :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith [hs.1])
        linarith
      nlinarith [mul_pos hΔ hmin_pos]
    let F : ℝ → ℝ := fun s ↦ Real.sqrt (b₀ + 2 * a * (s - s₀)) / a
    have hderiv : ∀ s ∈ Set.uIcc s₀ (s₀ + Δs),
        HasDerivAt F (Real.sqrt (b₀ + 2 * a * (s - s₀)))⁻¹ s := by
      intro s hs
      have hpos : 0 < b₀ + 2 * a * (s - s₀) := hlin_pos s hs
      have h1 : HasDerivAt (fun x ↦ b₀ + 2 * a * (x - s₀)) (2 * a) s := by
        have hsub : HasDerivAt (fun x ↦ x - s₀) 1 s := (hasDerivAt_id s).sub_const s₀
        simpa using (hsub.const_mul (2 * a)).const_add b₀
      have h2 := (h1.sqrt hpos.ne').div_const a
      convert h2 using 1
      have hsqrt_ne : Real.sqrt (b₀ + 2 * a * (s - s₀)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [ha, hsqrt_ne]
    have hcont : ContinuousOn (fun s ↦ (Real.sqrt (b₀ + 2 * a * (s - s₀)))⁻¹)
        (Set.uIcc s₀ (s₀ + Δs)) := by
      refine ContinuousOn.inv₀ ?_ fun s hs ↦ (Real.sqrt_pos.mpr (hlin_pos s hs)).ne'
      exact (continuous_const.add
        (continuous_const.mul (continuous_id.sub continuous_const))).sqrt.continuousOn
    have hint : IntervalIntegrable (fun s ↦ (Real.sqrt (b₀ + 2 * a * (s - s₀)))⁻¹)
        MeasureTheory.volume s₀ (s₀ + Δs) :=
      hcont.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hright : b₀ + 2 * a * (s₀ + Δs - s₀) = b₁ := by linear_combination hdiff
    have hleft : b₀ + 2 * a * (s₀ - s₀) = b₀ := by ring
    dsimp only [F]
    rw [hright, hleft]
    have hsqrt_sum_pos : 0 < Real.sqrt b₁ + Real.sqrt b₀ :=
      add_pos (Real.sqrt_pos.mpr hb₁) (Real.sqrt_pos.mpr hb₀)
    have hsq_diff : (Real.sqrt b₁ - Real.sqrt b₀) * (Real.sqrt b₁ + Real.sqrt b₀) = b₁ - b₀ := by
      nlinarith [Real.sq_sqrt hb₁.le, Real.sq_sqrt hb₀.le]
    field_simp [ha, hsqrt_sum_pos.ne']
    linarith [hsq_diff, hdiff]

end Papers.arxiv_2204_08980
