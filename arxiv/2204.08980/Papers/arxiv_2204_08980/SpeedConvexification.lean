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

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Speed Profile Convexification and `SPEED-SOCP` Safety (`arXiv:2204.08980v1`, §IV-C)

This module proves endpoint interpolation, $C^2$ smoothness, monotonicity, range surjectivity,
and continuous-time safety guarantees for clamped uniform B-spline speed profiles from Section
IV-C of Freire and Xu, `arXiv:2204.08980v1`, under standard Lean axioms.

## Main declarations

* B-spline speed profile properties: `bsplineSpeed_zero`, `bsplineSpeed_tf`,
  `speedDeriv_bsplineSpeed_zero`, `speedDeriv_bsplineSpeed_tf`, `speedDeriv2_bsplineSpeed_tf`,
  `contDiffOn_bsplineSpeed`, `monotoneOn_bsplineSpeed_of_vcp_nonneg`,
  `isSpeedProfile_bsplineSpeed`.
* Proposition 4 (`\label{cvx_v}`): `prop4_speedDeriv_bounds`, `prop4_speedSafety`.
* Proposition 5 (`\label{cvx_v_dot}`): `accel_soc_iff`, `prop5_span_bounds`,
  `prop5_accelSafety_Ico`, `prop5_accelSafety_Icc`.
* `SPEED-SOCP` (`\eqref{C-SOCP}`): `speedSocp_consequences`.
-/

public section

namespace Papers.arxiv_2204_08980

/-! ### 1. B-Spline Speed Profile Endpoints, Smoothness, Monotonicity, and Range -/

/-- Left endpoint interpolation `s(0) = p_0` for a clamped uniform B-spline speed profile. -/
theorem bsplineSpeed_zero {d N : ℕ} (hdN : d ≤ N) {t_f : ℝ} (htf : 0 < t_f)
    (p : Fin (N + 1) → ℝ) :
    bsplineSpeed d N t_f p 0 = p ⟨0, Nat.zero_lt_succ N⟩ := by
  rw [bsplineSpeed_def]
  exact BSpline.clampedUniformCurve_left hdN htf p

/-- Right endpoint interpolation `s(t_f) = p_N` for a clamped uniform B-spline speed profile. -/
theorem bsplineSpeed_tf {d N : ℕ} (hdN : d ≤ N) {t_f : ℝ} (htf : 0 < t_f)
    (p : Fin (N + 1) → ℝ) :
    bsplineSpeed d N t_f p t_f = p ⟨N, Nat.lt_succ_self N⟩ := by
  rw [bsplineSpeed_def]
  exact BSpline.clampedUniformCurve_right hdN htf p

/-- Left endpoint first-derivative interpolation `\dot{s}(0) = p_1^{(1)}` for a clamped uniform
B-spline speed profile (`2 ≤ d ≤ N`). -/
theorem speedDeriv_bsplineSpeed_zero {d N : ℕ} (hd : 2 ≤ d) (hdN : d ≤ N) {t_f : ℝ}
    (htf : 0 < t_f) (p : Fin (N + 1) → ℝ) :
    speedDeriv t_f (bsplineSpeed d N t_f p) 0 = bsplineSpeedVcp d N t_f p 1 ⟨1, by omega⟩ := by
  rw [speedDeriv_def, ← iteratedDerivWithin_one, bsplineSpeed_def, bsplineSpeedVcp_def]
  exact BSpline.iteratedDerivWithin_clampedUniformCurve_left (r := 1) (by omega) hdN htf p

/-- Right endpoint first-derivative interpolation `\dot{s}(t_f) = p_N^{(1)}` for a clamped uniform
B-spline speed profile (`2 ≤ d ≤ N`). -/
theorem speedDeriv_bsplineSpeed_tf {d N : ℕ} (hd : 2 ≤ d) (hdN : d ≤ N) {t_f : ℝ}
    (htf : 0 < t_f) (p : Fin (N + 1) → ℝ) :
    speedDeriv t_f (bsplineSpeed d N t_f p) t_f = bsplineSpeedVcp d N t_f p 1 ⟨N, by omega⟩ := by
  rw [speedDeriv_def, ← iteratedDerivWithin_one, bsplineSpeed_def, bsplineSpeedVcp_def]
  exact BSpline.iteratedDerivWithin_clampedUniformCurve_right (r := 1) (by omega) hdN htf p

/-- Right endpoint second-derivative interpolation `\ddot{s}(t_f) = p_N^{(2)}` for a clamped
uniform B-spline speed profile (`3 ≤ d ≤ N`). -/
theorem speedDeriv2_bsplineSpeed_tf {d N : ℕ} (hd : 3 ≤ d) (hdN : d ≤ N) {t_f : ℝ}
    (htf : 0 < t_f) (p : Fin (N + 1) → ℝ) :
    speedDeriv2 t_f (bsplineSpeed d N t_f p) t_f =
      bsplineSpeedVcp d N t_f p 2 ⟨N, by omega⟩ := by
  rw [speedDeriv2_def, bsplineSpeed_def, bsplineSpeedVcp_def]
  exact BSpline.iteratedDerivWithin_clampedUniformCurve_right (r := 2) (by omega) hdN htf p

/-- A clamped uniform B-spline speed profile of degree `d ≥ 3` (`d ≤ N`, `0 < t_f`) is $C^2$ on
`[0, t_f]`. -/
theorem contDiffOn_bsplineSpeed {d N : ℕ} {t_f : ℝ} (htf : 0 < t_f) (hd : 3 ≤ d) (hdN : d ≤ N)
    (p : Fin (N + 1) → ℝ) :
    ContDiffOn ℝ 2 (bsplineSpeed d N t_f p) (Set.Icc 0 t_f) := by
  rw [bsplineSpeed_def]
  refine (BSpline.contDiffOn_clampedUniformCurve (by omega) hdN htf p).of_le ?_
  have hle : (2 : ℕ) ≤ d - 1 := by omega
  exact_mod_cast hle

/-- Nonnegative active first-order virtual control points imply `\dot{s}(t) ≥ 0` everywhere on
`[0, t_f]` and monotonicity of `bsplineSpeed d N t_f p` on `[0, t_f]`. -/
theorem monotoneOn_bsplineSpeed_of_vcp_nonneg {d N : ℕ} {t_f : ℝ} (htf : 0 < t_f)
    (hd : 3 ≤ d) (hdN : d ≤ N) {p : Fin (N + 1) → ℝ}
    (hvcp : ∀ j : Fin (N + 2), 1 ≤ j.val → j.val ≤ N → 0 ≤ bsplineSpeedVcp d N t_f p 1 j) :
    (∀ t ∈ Set.Icc 0 t_f, 0 ≤ speedDeriv t_f (bsplineSpeed d N t_f p) t) ∧
    MonotoneOn (bsplineSpeed d N t_f p) (Set.Icc 0 t_f) := by
  have hderiv_nn : ∀ t ∈ Set.Icc 0 t_f, 0 ≤ speedDeriv t_f (bsplineSpeed d N t_f p) t := by
    intro t ht
    rw [speedDeriv_def, ← iteratedDerivWithin_one, bsplineSpeed_def]
    exact BSpline.iteratedDerivWithin_clampedUniformCurve_mem_of_convex (r := 1) (by omega) hdN
      htf p (convex_Ici (0 : ℝ)) (fun j hj1 hj2 ↦ by
        have h := hvcp j hj1 hj2
        rwa [bsplineSpeedVcp_def] at h) ht
  refine ⟨hderiv_nn, ?_⟩
  have hcd := contDiffOn_bsplineSpeed htf hd hdN p
  have hdiff : DifferentiableOn ℝ (bsplineSpeed d N t_f p) (Set.Icc 0 t_f) :=
    hcd.differentiableOn (by decide)
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t_f) hcd.continuousOn
    (hdiff.mono interior_subset) fun x hx ↦ ?_
  have hx_nhds : Set.Icc 0 t_f ∈ nhds x := mem_interior_iff_mem_nhds.mp hx
  have hdeq : deriv (bsplineSpeed d N t_f p) x =
      speedDeriv t_f (bsplineSpeed d N t_f p) x := by
    rw [speedDeriv_def, derivWithin_of_mem_nhds hx_nhds]
  rw [hdeq]
  exact hderiv_nn x (interior_subset hx)

/-- If a clamped uniform B-spline speed profile (`0 < t_f`, `3 ≤ d ≤ N`) satisfies `p_0 = 0`,
`p_N = 1`, and `p_j^{(1)} ≥ 0` for `1 ≤ j ≤ N`, then it is a valid $C^2$ speed profile
`[0, t_f] → [0, 1]` and maps `[0, t_f]` surjectively onto `[0, 1]` by the intermediate value
theorem. -/
theorem isSpeedProfile_bsplineSpeed {d N : ℕ} {t_f : ℝ} (htf : 0 < t_f) (hd : 3 ≤ d)
    (hdN : d ≤ N) {p : Fin (N + 1) → ℝ}
    (hp0 : p ⟨0, by omega⟩ = 0) (hpN : p ⟨N, by omega⟩ = 1)
    (hvcp : ∀ j : Fin (N + 2), 1 ≤ j.val → j.val ≤ N → 0 ≤ bsplineSpeedVcp d N t_f p 1 j) :
    IsSpeedProfile t_f (bsplineSpeed d N t_f p) ∧
    Set.SurjOn (bsplineSpeed d N t_f p) (Set.Icc 0 t_f) (Set.Icc 0 1) := by
  have hcd := contDiffOn_bsplineSpeed htf hd hdN p
  have hmono := (monotoneOn_bsplineSpeed_of_vcp_nonneg htf hd hdN hvcp).2
  have hs0 : bsplineSpeed d N t_f p 0 = 0 := by
    rw [bsplineSpeed_zero hdN htf p]
    exact hp0
  have hstf : bsplineSpeed d N t_f p t_f = 1 := by
    rw [bsplineSpeed_tf hdN htf p]
    exact hpN
  have hmaps : Set.MapsTo (bsplineSpeed d N t_f p) (Set.Icc 0 t_f) (Set.Icc 0 1) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [← hs0]
      exact hmono ⟨le_rfl, htf.le⟩ ht ht.1
    · rw [← hstf]
      exact hmono ht ⟨htf.le, le_rfl⟩ ht.2
  have hsurj : Set.SurjOn (bsplineSpeed d N t_f p) (Set.Icc 0 t_f) (Set.Icc 0 1) := by
    have hivt := intermediate_value_Icc htf.le hcd.continuousOn
    rwa [hs0, hstf] at hivt
  exact ⟨⟨hcd, hmaps⟩, hsurj⟩

/-! ### 2. Proposition 4 (`\label{cvx_v}`): Convex Sufficient Speed Bounds -/

/-- **Proposition 4 (derivative bounds, `\label{cvx_v}`)**: the convex VCP speed condition
`0 ≤ vOver * p_j^{(1)} ≤ vBar` (`1 ≤ j ≤ N`) with `0 < vOver` implies
`0 ≤ \dot{s}(t)` and `vOver * \dot{s}(t) ≤ vBar` for all `t ∈ [0, t_f]`. -/
theorem prop4_speedDeriv_bounds {vBar vOver t_f : ℝ} {d N : ℕ}
    (htf : 0 < t_f) (hd : 3 ≤ d) (hdN : d ≤ N) (hvOver : 0 < vOver)
    {p : Fin (N + 1) → ℝ} (hcond : SpeedBoundCvxCond vBar vOver d N t_f p) :
    ∀ t ∈ Set.Icc 0 t_f,
      0 ≤ speedDeriv t_f (bsplineSpeed d N t_f p) t ∧
      vOver * speedDeriv t_f (bsplineSpeed d N t_f p) t ≤ vBar := by
  intro t ht
  have hmem : speedDeriv t_f (bsplineSpeed d N t_f p) t ∈ Set.Icc 0 (vBar / vOver) := by
    rw [speedDeriv_def, ← iteratedDerivWithin_one, bsplineSpeed_def]
    refine BSpline.iteratedDerivWithin_clampedUniformCurve_mem_of_convex (r := 1) (by omega) hdN
      htf p (convex_Icc 0 (vBar / vOver)) (fun j hj1 hj2 ↦ ?_) ht
    obtain ⟨hlo, hhi⟩ := hcond j hj1 hj2
    rw [bsplineSpeedVcp_def] at hlo hhi
    exact ⟨nonneg_of_mul_nonneg_right hlo hvOver, (le_div_iff₀' hvOver).mpr hhi⟩
  exact ⟨hmem.1, (le_div_iff₀' hvOver).mp hmem.2⟩

/-- **Proposition 4 (`\label{cvx_v}`)**: under `SpeedBoundCvxCond vBar vOver d N t_f p` with
`0 < vOver`, range inclusion `s([0, t_f]) ⊆ [0, 1]`, and path tangent bound
`‖\theta'(u)‖ ≤ vOver` on `[0, 1]`, the parameterized state trajectory remains in
`speedSafetySet vBar` for all `t ∈ [0, t_f]`. -/
theorem prop4_speedSafety {vBar vOver φ t_f : ℝ} {d N : ℕ}
    (htf : 0 < t_f) (hd : 3 ≤ d) (hdN : d ≤ N) (hvOver : 0 < vOver)
    {θ : ℝ → Pos} {p : Fin (N + 1) → ℝ}
    (hcond : SpeedBoundCvxCond vBar vOver d N t_f p)
    (hs_maps : Set.MapsTo (bsplineSpeed d N t_f p) (Set.Icc 0 t_f) (Set.Icc 0 1))
    (hθ_vel : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv θ u‖ ≤ vOver) :
    ∀ t ∈ Set.Icc 0 t_f,
      paramFlatState φ t_f θ (bsplineSpeed d N t_f p) t ∈ speedSafetySet vBar := by
  intro t ht
  obtain ⟨hs0, hsv⟩ := prop4_speedDeriv_bounds htf hd hdN hvOver hcond t ht
  have hθb : ‖pathDeriv θ (bsplineSpeed d N t_f p t)‖ ≤ vOver := hθ_vel _ (hs_maps ht)
  rw [mem_speedSafetySet_iff, paramFlatState_def, stateV_mkState]
  refine ⟨mul_nonneg hs0 (norm_nonneg _), ?_⟩
  have hmul : speedDeriv t_f (bsplineSpeed d N t_f p) t *
      ‖pathDeriv θ (bsplineSpeed d N t_f p t)‖ ≤
      vOver * speedDeriv t_f (bsplineSpeed d N t_f p) t := by
    rw [mul_comm vOver]
    exact mul_le_mul_of_nonneg_left hθb hs0
  exact hmul.trans hsv

/-! ### 3. Proposition 5 (`\label{cvx_v_dot}`): Convex Sufficient Acceleration Bounds -/

/-- Exact equivalence between the Lorentz second-order cone constraint in Proposition 5
(`\eqref{cvx_v_dot_cst}`) and the quadratic-linear inequality
`aBarTheta * κ ^ 2 + vOver * ε ≤ aBar` whenever `0 ≤ aBarTheta`. -/
theorem accel_soc_iff {aBar vOver aBarTheta κ ε : ℝ} (haBarTheta : 0 ≤ aBarTheta) :
    memSOC
      !₂[Real.sqrt (2 * aBarTheta) * κ,
        -(vOver / Real.sqrt 2) * ε + (aBar - 1) / Real.sqrt 2]
      (-(vOver / Real.sqrt 2) * ε + (aBar + 1) / Real.sqrt 2) ↔
    aBarTheta * κ ^ 2 + vOver * ε ≤ aBar := by
  rw [memSOC_iff]
  set x : ℝ := Real.sqrt (2 * aBarTheta) * κ
  set y : ℝ := -(vOver / Real.sqrt 2) * ε + (aBar - 1) / Real.sqrt 2
  set z : ℝ := -(vOver / Real.sqrt 2) * ε + (aBar + 1) / Real.sqrt 2
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqa_sq : (Real.sqrt (2 * aBarTheta)) ^ 2 = 2 * aBarTheta :=
    Real.sq_sqrt (by linarith)
  have hnorm_sq : ‖!₂[x, y]‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  have hdiff : z ^ 2 - (x ^ 2 + y ^ 2) = 2 * (aBar - (aBarTheta * κ ^ 2 + vOver * ε)) := by
    have hx_sq : x ^ 2 = 2 * aBarTheta * κ ^ 2 := by
      dsimp only [x]
      rw [mul_pow, hsqa_sq]
    have hyz : z ^ 2 - y ^ 2 = 2 * (aBar - vOver * ε) := by
      have hy_eq : y = (aBar - vOver * ε - 1) / Real.sqrt 2 := by
        dsimp only [y]; ring
      have hz_eq : z = (aBar - vOver * ε + 1) / Real.sqrt 2 := by
        dsimp only [z]; ring
      rw [hy_eq, hz_eq, div_pow, div_pow, hsq2_sq]
      ring
    linarith
  constructor
  · intro h
    have hz_nn : 0 ≤ z := (norm_nonneg _).trans h
    have hsq : ‖!₂[x, y]‖ ^ 2 ≤ z ^ 2 := by nlinarith [norm_nonneg !₂[x, y]]
    rw [hnorm_sq] at hsq
    linarith
  · intro h
    have hz_pos : 0 < z := by
      have hz_eq : z = (aBar - vOver * ε + 1) / Real.sqrt 2 := by
        dsimp only [z]; ring
      rw [hz_eq]
      have hnum : 0 < aBar - vOver * ε + 1 := by
        have hterm : 0 ≤ aBarTheta * κ ^ 2 := mul_nonneg haBarTheta (sq_nonneg κ)
        linarith
      exact div_pos hnum hsq2_pos
    have hsq : ‖!₂[x, y]‖ ^ 2 ≤ z ^ 2 := by
      rw [hnorm_sq]
      linarith
    nlinarith [norm_nonneg !₂[x, y]]

/-- **Proposition 5 (spanwise derivative bounds)**: on each uniform knot span
`[τ_{k+d}, τ_{k+d+1})` (`k : Fin (N - d + 1)`), `AccelBoundCvxCond` implies
`0 ≤ \dot{s}(t) ≤ \overline{\kappa}_k` and `|\ddot{s}(t)| ≤ \overline{\varepsilon}_k`. -/
theorem prop5_span_bounds {aBar vOver aBarTheta t_f : ℝ} {d N : ℕ}
    (htf : 0 < t_f) (hd : 3 ≤ d) (hdN : d ≤ N)
    {p : Fin (N + 1) → ℝ} {κBar εBar : Fin (N - d + 1) → ℝ}
    (hcond : AccelBoundCvxCond aBar vOver aBarTheta d N t_f p κBar εBar)
    (k : Fin (N - d + 1)) {t : ℝ}
    (ht : t ∈ Set.Ico (BSpline.clampedUniformKnot N d 0 t_f (k.val + d))
      (BSpline.clampedUniformKnot N d 0 t_f (k.val + d + 1))) :
    (0 ≤ speedDeriv t_f (bsplineSpeed d N t_f p) t ∧
      speedDeriv t_f (bsplineSpeed d N t_f p) t ≤ κBar k) ∧
    |speedDeriv2 t_f (bsplineSpeed d N t_f p) t| ≤ εBar k := by
  have hk_lt : k.val < N - d + 1 := k.isLt
  have h1 : speedDeriv t_f (bsplineSpeed d N t_f p) t ∈ Set.Icc 0 (κBar k) := by
    rw [speedDeriv_def, ← iteratedDerivWithin_one, bsplineSpeed_def]
    refine BSpline.iteratedDerivWithin_clampedUniformCurve_mem_of_convex_local
      (r := 1) (i := k.val + d) (by omega) (by omega) (by omega) htf p
      (convex_Icc 0 (κBar k)) (fun j hj1 hj2 ↦ ?_) ht
    have h := hcond.2.1 k j (by omega) hj2
    rwa [bsplineSpeedVcp_def] at h
  have h2 : speedDeriv2 t_f (bsplineSpeed d N t_f p) t ∈ Set.Icc (-εBar k) (εBar k) := by
    rw [speedDeriv2_def, bsplineSpeed_def]
    refine BSpline.iteratedDerivWithin_clampedUniformCurve_mem_of_convex_local
      (r := 2) (i := k.val + d) (by omega) (by omega) (by omega) htf p
      (convex_Icc (-εBar k) (εBar k)) (fun j hj1 hj2 ↦ ?_) ht
    have h := hcond.2.2.1 k j (by omega) hj2
    rwa [bsplineSpeedVcp_def] at h
  exact ⟨h1, abs_le.mpr h2⟩

/-- Pointwise acceleration bound from local speed-derivative bounds, path derivative bounds, and
the quadratic-linear inequality `aBarTheta * κ ^ 2 + vOver * ε ≤ aBar`. -/
private theorem accelSafety_pointwise {aBar vOver aBarTheta t_f κ ε : ℝ}
    (haBarTheta : 0 ≤ aBarTheta) (hε_nn : 0 ≤ ε)
    {θ : ℝ → Pos} {s : ℝ → ℝ} {t : ℝ}
    (hs1_nn : 0 ≤ speedDeriv t_f s t) (hs1_le : speedDeriv t_f s t ≤ κ)
    (hs2_le : |speedDeriv2 t_f s t| ≤ ε)
    (hθv : ‖pathDeriv θ (s t)‖ ≤ vOver) (hθa : ‖pathDeriv2 θ (s t)‖ ≤ aBarTheta)
    (hquad : aBarTheta * κ ^ 2 + vOver * ε ≤ aBar) :
    paramFlatInput t_f θ s t ∈ accelSafetySet aBar := by
  rw [mem_accelSafetySet_iff, paramFlatInput_def, inputVdot_mkInput]
  have htan : |tangentialAccel t_f θ s t| ≤ vOver * ε := by
    rw [tangentialAccel_def, abs_mul, abs_norm, mul_comm vOver]
    exact mul_le_mul hs2_le hθv (norm_nonneg _) hε_nn
  have hnorm : |normalAccel t_f θ s t| ≤ aBarTheta * κ ^ 2 := by
    rw [normalAccel_def]
    by_cases hzero : ‖pathDeriv θ (s t)‖ = 0
    · rw [hzero, div_zero, abs_zero]
      exact mul_nonneg haBarTheta (sq_nonneg κ)
    · have hpos : 0 < ‖pathDeriv θ (s t)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hpos, mul_div_assoc]
      have hcs : |inner ℝ (pathDeriv θ (s t)) (pathDeriv2 θ (s t))| /
          ‖pathDeriv θ (s t)‖ ≤ aBarTheta := by
        have h1 : |inner ℝ (pathDeriv θ (s t)) (pathDeriv2 θ (s t))| ≤
            ‖pathDeriv θ (s t)‖ * ‖pathDeriv2 θ (s t)‖ :=
          abs_real_inner_le_norm _ _
        have h2 : |inner ℝ (pathDeriv θ (s t)) (pathDeriv2 θ (s t))| /
            ‖pathDeriv θ (s t)‖ ≤ ‖pathDeriv2 θ (s t)‖ := by
          rw [div_le_iff₀ hpos, mul_comm]
          exact h1
        exact h2.trans hθa
      have hsq : (speedDeriv t_f s t) ^ 2 ≤ κ ^ 2 := by nlinarith
      have hmul : (speedDeriv t_f s t) ^ 2 *
          (|inner ℝ (pathDeriv θ (s t)) (pathDeriv2 θ (s t))| / ‖pathDeriv θ (s t)‖) ≤
          κ ^ 2 * aBarTheta :=
        mul_le_mul hsq hcs (div_nonneg (abs_nonneg _) hpos.le) (sq_nonneg κ)
      linarith
  exact (abs_add_le _ _).trans (by linarith)

/-- Every point `t ∈ [0, t_f)` belongs to one of the uniform knot spans
`[τ_{k+d}, τ_{k+d+1})` for `k : Fin (N - d + 1)`. -/
private theorem exists_span_of_mem_Ico {d N : ℕ} (hdN : d ≤ N) {t_f : ℝ}
    {t : ℝ} (ht : t ∈ Set.Ico 0 t_f) :
    ∃ k : Fin (N - d + 1),
      t ∈ Set.Ico (BSpline.clampedUniformKnot N d 0 t_f (k.val + d))
        (BSpline.clampedUniformKnot N d 0 t_f (k.val + d + 1)) := by
  let S : Finset ℕ :=
    (Finset.range (N - d + 1)).filter fun m ↦ BSpline.clampedUniformKnot N d 0 t_f (m + d) ≤ t
  have hS : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩⟩
    rw [zero_add, BSpline.clampedUniformKnot_of_le N d 0 t_f le_rfl]
    exact ht.1
  let m := S.max' hS
  have hm_mem : m ∈ S := Finset.max'_mem S hS
  rw [Finset.mem_filter, Finset.mem_range] at hm_mem
  refine ⟨⟨m, hm_mem.1⟩, hm_mem.2, ?_⟩
  rcases eq_or_lt_of_le (Nat.lt_iff_add_one_le.mp hm_mem.1) with hlast | hlt
  · have hidx : m + d + 1 = N + 1 := by omega
    rw [hidx, BSpline.clampedUniformKnot_of_ge hdN 0 t_f le_rfl]
    exact ht.2
  · by_contra hnot
    push Not at hnot
    have hmem1 : m + 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩
      rwa [show m + 1 + d = m + d + 1 by omega]
    have hle := Finset.le_max' S (m + 1) hmem1
    omega

/-- **Proposition 5 (`\label{cvx_v_dot}`, on `[0, t_f)`)**: under `AccelBoundCvxCond` and uniform
path derivative bounds `‖\theta'(u)‖ ≤ vOver`, `‖\theta''(u)‖ ≤ aBarTheta` on `[0, 1]`, the
parameterized input trajectory remains in `accelSafetySet aBar` on `[0, t_f)`. -/
theorem prop5_accelSafety_Ico {aBar vOver aBarTheta t_f : ℝ} {d N : ℕ}
    (htf : 0 < t_f) (hd : 3 ≤ d) (hdN : d ≤ N) (haBarTheta : 0 ≤ aBarTheta)
    {θ : ℝ → Pos} {p : Fin (N + 1) → ℝ} {κBar εBar : Fin (N - d + 1) → ℝ}
    (hcond : AccelBoundCvxCond aBar vOver aBarTheta d N t_f p κBar εBar)
    (hs_maps : Set.MapsTo (bsplineSpeed d N t_f p) (Set.Ico 0 t_f) (Set.Icc 0 1))
    (hθ_vel : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv θ u‖ ≤ vOver)
    (hθ_acc : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv2 θ u‖ ≤ aBarTheta) :
    ∀ t ∈ Set.Ico 0 t_f,
      paramFlatInput t_f θ (bsplineSpeed d N t_f p) t ∈ accelSafetySet aBar := by
  intro t ht
  obtain ⟨k, htk⟩ := exists_span_of_mem_Ico hdN ht
  obtain ⟨⟨hs1_nn, hs1_le⟩, hs2_le⟩ := prop5_span_bounds htf hd hdN hcond k htk
  have hquad := (accel_soc_iff haBarTheta).mp (hcond.2.2.2 k)
  exact accelSafety_pointwise haBarTheta (hcond.1 k).2 hs1_nn hs1_le hs2_le
    (hθ_vel _ (hs_maps ht)) (hθ_acc _ (hs_maps ht)) hquad

/-- **Proposition 5 (`\label{cvx_v_dot}`, extended to `[0, t_f]`)**: extending
`prop5_accelSafety_Ico` to the closed interval `[0, t_f]` by handling the right endpoint `t = t_f`
through the final knot span `k = N - d` and right-endpoint VCP derivative interpolation. -/
theorem prop5_accelSafety_Icc {aBar vOver aBarTheta t_f : ℝ} {d N : ℕ}
    (htf : 0 < t_f) (hd : 3 ≤ d) (hdN : d ≤ N) (haBarTheta : 0 ≤ aBarTheta)
    {θ : ℝ → Pos} {p : Fin (N + 1) → ℝ} {κBar εBar : Fin (N - d + 1) → ℝ}
    (hcond : AccelBoundCvxCond aBar vOver aBarTheta d N t_f p κBar εBar)
    (hs_maps : Set.MapsTo (bsplineSpeed d N t_f p) (Set.Icc 0 t_f) (Set.Icc 0 1))
    (hθ_vel : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv θ u‖ ≤ vOver)
    (hθ_acc : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv2 θ u‖ ≤ aBarTheta) :
    ∀ t ∈ Set.Icc 0 t_f,
      paramFlatInput t_f θ (bsplineSpeed d N t_f p) t ∈ accelSafetySet aBar := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · let k : Fin (N - d + 1) := ⟨N - d, by omega⟩
    have h1 := hcond.2.1 k ⟨N, by omega⟩ (by dsimp [k]; omega) (by dsimp [k]; omega)
    have h2 := hcond.2.2.1 k ⟨N, by omega⟩ (by dsimp [k]; omega) (by dsimp [k]; omega)
    rw [← speedDeriv_bsplineSpeed_tf (by omega) hdN htf p] at h1
    rw [← speedDeriv2_bsplineSpeed_tf hd hdN htf p] at h2
    have hquad := (accel_soc_iff haBarTheta).mp (hcond.2.2.2 k)
    exact accelSafety_pointwise haBarTheta (hcond.1 k).2 h1.1 h1.2 (abs_le.mpr h2)
      (hθ_vel _ (hs_maps ht)) (hθ_acc _ (hs_maps ht)) hquad
  · exact prop5_accelSafety_Ico htf hd hdN haBarTheta hcond
      (hs_maps.mono_left Set.Ico_subset_Icc_self) hθ_vel hθ_acc t ⟨ht.1, ht_lt⟩

/-! ### 4. Consequences of `SPEED-SOCP` Feasibility (`\eqref{C-SOCP}`) -/

/-- **Consequences of `SPEED-SOCP` feasibility (`\eqref{C-SOCP}`)**: every feasible solution of
`SPEED-SOCP` yields a $C^2$ speed profile mapping `[0, t_f]` surjectively onto `[0, 1]`,
interpolating boundary positions and scaled boundary speeds, and satisfying continuous-time
speed and longitudinal acceleration safety on the entire closed interval `[0, t_f]`. -/
theorem speedSocp_consequences {P : ProblemData} {vOver aBarTheta t_f : ℝ} {d N : ℕ}
    {θ : ℝ → Pos} {p : Fin (N + 1) → ℝ} {κBar εBar : Fin (N - d + 1) → ℝ}
    (hfeas : IsSpeedSocpFeasible P vOver aBarTheta t_f d N p κBar εBar)
    (hvOver : 0 < vOver) (haBarTheta : 0 ≤ aBarTheta)
    (hθ_vel : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv θ u‖ ≤ vOver)
    (hθ_acc : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv2 θ u‖ ≤ aBarTheta) :
    IsSpeedProfile t_f (bsplineSpeed d N t_f p) ∧
    Set.SurjOn (bsplineSpeed d N t_f p) (Set.Icc 0 t_f) (Set.Icc 0 1) ∧
    (bsplineSpeed d N t_f p 0 = 0 ∧ bsplineSpeed d N t_f p t_f = 1) ∧
    (vOver * speedDeriv t_f (bsplineSpeed d N t_f p) 0 = stateV P.x0 ∧
      vOver * speedDeriv t_f (bsplineSpeed d N t_f p) t_f = stateV P.xf) ∧
    (∀ t ∈ Set.Icc 0 t_f,
      0 ≤ speedDeriv t_f (bsplineSpeed d N t_f p) t ∧
      speedDeriv t_f (bsplineSpeed d N t_f p) t *
        ‖pathDeriv θ (bsplineSpeed d N t_f p t)‖ ≤ P.vBar) ∧
    (∀ t ∈ Set.Icc 0 t_f,
      |tangentialAccel t_f θ (bsplineSpeed d N t_f p) t +
        normalAccel t_f θ (bsplineSpeed d N t_f p) t| ≤ P.aBar) := by
  rcases hfeas with ⟨htf, hd, hdN, hp0, hpN, hv0, hvf, hspeed, haccel⟩
  have hvcp_nn : ∀ j : Fin (N + 2), 1 ≤ j.val → j.val ≤ N →
      0 ≤ bsplineSpeedVcp d N t_f p 1 j := fun j hj1 hj2 ↦
    nonneg_of_mul_nonneg_right (hspeed j hj1 hj2).1 hvOver
  obtain ⟨hprof, hsurj⟩ := isSpeedProfile_bsplineSpeed htf hd hdN hp0 hpN hvcp_nn
  refine ⟨hprof, hsurj, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [bsplineSpeed_zero hdN htf p]
    exact hp0
  · rw [bsplineSpeed_tf hdN htf p]
    exact hpN
  · rw [speedDeriv_bsplineSpeed_zero (by omega) hdN htf p]
    exact hv0
  · rw [speedDeriv_bsplineSpeed_tf (by omega) hdN htf p]
    exact hvf
  · intro t ht
    obtain ⟨hs0, hsv⟩ := prop4_speedDeriv_bounds htf hd hdN hvOver hspeed t ht
    have hθb := hθ_vel _ (hprof.2 ht)
    refine ⟨hs0, ?_⟩
    have hmul : speedDeriv t_f (bsplineSpeed d N t_f p) t *
        ‖pathDeriv θ (bsplineSpeed d N t_f p t)‖ ≤
        vOver * speedDeriv t_f (bsplineSpeed d N t_f p) t := by
      rw [mul_comm vOver]
      exact mul_le_mul_of_nonneg_left hθb hs0
    exact hmul.trans hsv
  · exact lemma4_accelSafety_iff.mp
      (prop5_accelSafety_Icc htf hd hdN haBarTheta haccel hprof.2 hθ_vel hθ_acc)

end Papers.arxiv_2204_08980
