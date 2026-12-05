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

public import Papers.arxiv_2204_08980.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Differential Flatness and Continuous-Time Safety Equivalence (`arXiv:2204.08980v1`, §II-A & §III)

This module proves the differential flatness property of the kinematic bicycle model, the exact
Lagrange acceleration-norm identity $\dot{v}^2 + v^2 \dot{\psi}^2 = \|\ddot{\mathbf{y}}\|_2^2$,
the four flat-space safety characterizations (Lemmas 1–4, `\label{ncvx_gamma}`, `\label{ncvx_obs}`,
`\label{ncvx_v}`, `\label{ncvx_v_dot}`), and the feasibility transfer from `FLAT-OPT` to `OPT`
(Proposition `\label{equiv_cor}`).

## Main declarations

* Heading lift & differential flatness: `cos_rotatedHeading`, `sin_rotatedHeading`,
  `rotatedHeading_smul_unitDir`, `paramFlat_eq_rawFlat`, `isBicycleTrajectory_paramFlat`,
  `lagrangeCost_paramFlat_eq_norm_sq`, `lagrangeCost_rawFlat_eq_norm_sq`.
* Safety lemmas: `lemma1_steeringSafety_of_curvature`, `lemma1_steeringSafety_iff`,
  `lemma1_pathSteeringAngle_iff`, `lemma2_drivableSafety_of_path`, `lemma2_drivableSafety_iff`,
  `lemma3_speedSafety_iff`, `lemma4_accelSafety_iff`.
* Flattened optimal control transfer: `prop_flatOpt_implies_opt`.
-/

public section

namespace Papers.arxiv_2204_08980

/-! ### 1. Rotated Heading Lift, Norm Calculus, and Flat-Map Agreement -/

private theorem inner_unitDir_eq (φ : ℝ) (w : Pos) :
    inner ℝ (unitDir φ) w = Real.cos φ * w 0 + Real.sin φ * w 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, unitDir_def, mul_comm]

private theorem norm_pos_of_inner_unitDir_pos {φ : ℝ} {w : Pos}
    (h : 0 < inner ℝ (unitDir φ) w) : 0 < ‖w‖ := by
  have hne : w ≠ 0 := by
    intro hw
    rw [hw, inner_zero_right] at h
    exact lt_irrefl 0 h
  exact norm_pos_iff.mpr hne

private theorem rot_sq_add_sq (φ : ℝ) (w : Pos) :
    (Real.cos φ * w 0 + Real.sin φ * w 1) ^ 2 + (-Real.sin φ * w 0 + Real.cos φ * w 1) ^ 2 =
      ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hcs := Real.cos_sq_add_sin_sq φ
  nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]

/-- Cosine of the rotated heading lift on the open half-plane
`0 < inner ℝ (unitDir φ) w`: equals `w 0 / ‖w‖`. -/
theorem cos_rotatedHeading {φ : ℝ} {w : Pos} (h : 0 < inner ℝ (unitDir φ) w) :
    Real.cos (rotatedHeading φ w) = w 0 / ‖w‖ := by
  rw [inner_unitDir_eq] at h
  set u := Real.cos φ * w 0 + Real.sin φ * w 1
  set q := -Real.sin φ * w 0 + Real.cos φ * w 1
  have hu : 0 < u := h
  have hnw : 0 < ‖w‖ := norm_pos_of_inner_unitDir_pos (by rwa [inner_unitDir_eq])
  have hsq : u ^ 2 + q ^ 2 = ‖w‖ ^ 2 := rot_sq_add_sq φ w
  have hrad : Real.sqrt (1 + (q / u) ^ 2) = ‖w‖ / u := by
    have h1 : 1 + (q / u) ^ 2 = (‖w‖ / u) ^ 2 := by
      field_simp
      linarith
    rw [h1, Real.sqrt_sq (div_nonneg hnw.le hu.le)]
  rw [rotatedHeading_def, Real.cos_add, Real.cos_arctan, Real.sin_arctan, hrad]
  have hcs := Real.cos_sq_add_sin_sq φ
  have hnum : Real.cos φ * u - Real.sin φ * q = w 0 := by
    dsimp [u, q]
    linear_combination w 0 * hcs
  have hdiv : Real.cos φ * (1 / (‖w‖ / u)) - Real.sin φ * (q / u / (‖w‖ / u)) = w 0 / ‖w‖ := by
    field_simp [hu.ne', hnw.ne']
    linarith [hnum]
  exact hdiv

/-- Sine of the rotated heading lift on the open half-plane
`0 < inner ℝ (unitDir φ) w`: equals `w 1 / ‖w‖`. -/
theorem sin_rotatedHeading {φ : ℝ} {w : Pos} (h : 0 < inner ℝ (unitDir φ) w) :
    Real.sin (rotatedHeading φ w) = w 1 / ‖w‖ := by
  rw [inner_unitDir_eq] at h
  set u := Real.cos φ * w 0 + Real.sin φ * w 1
  set q := -Real.sin φ * w 0 + Real.cos φ * w 1
  have hu : 0 < u := h
  have hnw : 0 < ‖w‖ := norm_pos_of_inner_unitDir_pos (by rwa [inner_unitDir_eq])
  have hsq : u ^ 2 + q ^ 2 = ‖w‖ ^ 2 := rot_sq_add_sq φ w
  have hrad : Real.sqrt (1 + (q / u) ^ 2) = ‖w‖ / u := by
    have h1 : 1 + (q / u) ^ 2 = (‖w‖ / u) ^ 2 := by
      field_simp
      linarith
    rw [h1, Real.sqrt_sq (div_nonneg hnw.le hu.le)]
  rw [rotatedHeading_def, Real.sin_add, Real.cos_arctan, Real.sin_arctan, hrad]
  have hcs := Real.cos_sq_add_sin_sq φ
  have hnum : Real.sin φ * u + Real.cos φ * q = w 1 := by
    dsimp [u, q]
    linear_combination w 1 * hcs
  have hdiv : Real.sin φ * (1 / (‖w‖ / u)) + Real.cos φ * (q / u / (‖w‖ / u)) = w 1 / ‖w‖ := by
    field_simp [hu.ne', hnw.ne']
    linarith [hnum]
  exact hdiv

/-- Boundary heading recovery: for `c > 0` and `|ψ - φ| < π / 2`,
`rotatedHeading φ (c • unitDir ψ) = ψ`. -/
theorem rotatedHeading_smul_unitDir {φ ψ c : ℝ} (hc : 0 < c)
    (hdiff : |ψ - φ| < Real.pi / 2) :
    rotatedHeading φ (c • unitDir ψ) = ψ := by
  have hlo : -(Real.pi / 2) < ψ - φ := by linarith [(abs_lt.mp hdiff).1]
  have hhi : ψ - φ < Real.pi / 2 := (abs_lt.mp hdiff).2
  have hnum : -Real.sin φ * (c • unitDir ψ) 0 + Real.cos φ * (c • unitDir ψ) 1 =
      c * Real.sin (ψ - φ) := by
    simp only [PiLp.smul_apply, smul_eq_mul, unitDir_zero_coord, unitDir_one_coord, Real.sin_sub]
    ring
  have hden : Real.cos φ * (c • unitDir ψ) 0 + Real.sin φ * (c • unitDir ψ) 1 =
      c * Real.cos (ψ - φ) := by
    simp only [PiLp.smul_apply, smul_eq_mul, unitDir_zero_coord, unitDir_one_coord, Real.cos_sub]
    ring
  rw [rotatedHeading_def, hnum, hden, mul_div_mul_left _ _ hc.ne', ← Real.tan_eq_sin_div_cos,
    Real.arctan_tan hlo hhi]
  ring

/-- Derivative of `fun s ↦ rotatedHeading φ (g s)` on the open half-plane
`0 < inner ℝ (unitDir φ) (g u)`. -/
theorem hasDerivWithinAt_rotatedHeading {φ : ℝ} {g : ℝ → Pos} {g' : Pos} {S : Set ℝ} {u : ℝ}
    (hg : HasDerivWithinAt g g' S u) (hpos : 0 < inner ℝ (unitDir φ) (g u)) :
    HasDerivWithinAt (fun s ↦ rotatedHeading φ (g s)) (cross2D (g u) g' / ‖g u‖ ^ 2) S u := by
  have h0 : HasDerivWithinAt (fun s ↦ g s 0) (g' 0) S u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt u hg
  have h1 : HasDerivWithinAt (fun s ↦ g s 1) (g' 1) S u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt u hg
  have hnum : HasDerivWithinAt (fun s ↦ -Real.sin φ * g s 0 + Real.cos φ * g s 1)
      (-Real.sin φ * g' 0 + Real.cos φ * g' 1) S u :=
    (h0.const_mul (-Real.sin φ)).add (h1.const_mul (Real.cos φ))
  have hden : HasDerivWithinAt (fun s ↦ Real.cos φ * g s 0 + Real.sin φ * g s 1)
      (Real.cos φ * g' 0 + Real.sin φ * g' 1) S u :=
    (h0.const_mul (Real.cos φ)).add (h1.const_mul (Real.sin φ))
  have hden_pos : 0 < Real.cos φ * g u 0 + Real.sin φ * g u 1 := by
    rwa [← inner_unitDir_eq]
  have hdiv := hnum.div hden hden_pos.ne'
  have harctan := (Real.hasDerivAt_arctan _).comp_hasDerivWithinAt u hdiv
  have hadd := harctan.const_add φ
  have hfun : (fun s ↦ rotatedHeading φ (g s)) =
      fun x ↦ φ + (Real.arctan ∘
        ((fun s ↦ -Real.sin φ * g s 0 + Real.cos φ * g s 1) /
          fun s ↦ Real.cos φ * g s 0 + Real.sin φ * g s 1)) x := by
    ext s; rfl
  rw [hfun]
  convert hadd using 1
  have hnw : 0 < ‖g u‖ := norm_pos_of_inner_unitDir_pos hpos
  have hsq : (Real.cos φ * g u 0 + Real.sin φ * g u 1) ^ 2 +
      (-Real.sin φ * g u 0 + Real.cos φ * g u 1) ^ 2 = ‖g u‖ ^ 2 := rot_sq_add_sq φ (g u)
  have hcs := Real.cos_sq_add_sin_sq φ
  have hcross : (-Real.sin φ * g' 0 + Real.cos φ * g' 1) *
        (Real.cos φ * g u 0 + Real.sin φ * g u 1) -
      (-Real.sin φ * g u 0 + Real.cos φ * g u 1) *
        (Real.cos φ * g' 0 + Real.sin φ * g' 1) = cross2D (g u) g' := by
    simp only [cross2D_def]
    linear_combination (g u 0 * g' 1 - g u 1 * g' 0) * hcs
  have hden_ne : Real.cos φ * g u 0 + Real.sin φ * g u 1 ≠ 0 := hden_pos.ne'
  set u' := Real.cos φ * g u 0 + Real.sin φ * g u 1
  set q' := -Real.sin φ * g u 0 + Real.cos φ * g u 1
  have h1 : 1 + (q' / u') ^ 2 = ‖g u‖ ^ 2 / u' ^ 2 := by
    field_simp [hden_ne]
    linarith [hsq]
  change cross2D (g u) g' / ‖g u‖ ^ 2 =
    1 / (1 + (q' / u') ^ 2) *
    (((-Real.sin φ * g' 0 + Real.cos φ * g' 1) * u' -
      q' * (Real.cos φ * g' 0 + Real.sin φ * g' 1)) / u' ^ 2)
  rw [h1, hcross]
  field_simp [hden_ne, hnw.ne']

/-- Derivative of `fun s ↦ ‖g s‖` at a nonzero planar vector `g u ≠ 0`. -/
theorem hasDerivWithinAt_norm_pos {g : ℝ → Pos} {g' : Pos} {S : Set ℝ} {u : ℝ}
    (hg : HasDerivWithinAt g g' S u) (hne : g u ≠ 0) :
    HasDerivWithinAt (fun s ↦ ‖g s‖) (inner ℝ (g u) g' / ‖g u‖) S u := by
  have h0 : HasDerivWithinAt (fun s ↦ g s 0) (g' 0) S u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt u hg
  have h1 : HasDerivWithinAt (fun s ↦ g s 1) (g' 1) S u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt u hg
  have hsq : HasDerivWithinAt (fun s ↦ (g s 0) ^ 2 + (g s 1) ^ 2)
      (2 * g u 0 * g' 0 + 2 * g u 1 * g' 1) S u := by
    have h0sq : HasDerivWithinAt (fun s ↦ (g s 0) ^ 2) (2 * g u 0 * g' 0) S u := by
      have hm := h0.mul h0
      have hfun : (fun s ↦ (g s 0) ^ 2) = fun s ↦ g s 0 * g s 0 := funext fun s ↦ sq (g s 0)
      rw [hfun]
      convert hm using 1
      ring
    have h1sq : HasDerivWithinAt (fun s ↦ (g s 1) ^ 2) (2 * g u 1 * g' 1) S u := by
      have hm := h1.mul h1
      have hfun : (fun s ↦ (g s 1) ^ 2) = fun s ↦ g s 1 * g s 1 := funext fun s ↦ sq (g s 1)
      rw [hfun]
      convert hm using 1
      ring
    exact h0sq.add h1sq
  have hpos : (g u 0) ^ 2 + (g u 1) ^ 2 ≠ 0 := by
    have hnw : 0 < ‖g u‖ := norm_pos_iff.mpr hne
    have heq : (g u 0) ^ 2 + (g u 1) ^ 2 = ‖g u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact (sq_pos_of_pos hnw).ne'
  have hsqrt := hsq.sqrt hpos
  have heq_fun : (fun s ↦ ‖g s‖) = fun s ↦ Real.sqrt ((g s 0) ^ 2 + (g s 1) ^ 2) := by
    ext s
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [heq_fun]
  convert hsqrt using 1
  have hnorm_eq : Real.sqrt ((g u 0) ^ 2 + (g u 1) ^ 2) = ‖g u‖ := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hinner : inner ℝ (g u) g' = g u 0 * g' 0 + g u 1 * g' 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, mul_comm]
  rw [hnorm_eq, hinner]
  have hnw : ‖g u‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  field_simp

/-- Agreement between the singularity-free parameterized flat maps (`paramFlatState`,
`paramFlatInput` at $\varphi = 0$) and the literal flat maps (`rawFlatState`, `rawFlatInput`)
whenever $\dot{s}(t) > 0$ and $\boldsymbol{\theta}'(s(t)) \ne 0$. -/
theorem paramFlat_eq_rawFlat {t_f : ℝ} {θ : ℝ → Pos} {s : ℝ → ℝ} {t : ℝ}
    (hs' : 0 < speedDeriv t_f s t) (hθ' : pathDeriv θ (s t) ≠ 0) :
    paramFlatState 0 t_f θ s t =
      rawFlatState (paramFlatOutput θ s t) (paramFlatOutputDot t_f θ s t) ∧
    paramFlatInput t_f θ s t =
      rawFlatInput (paramFlatOutputDot t_f θ s t) (paramFlatOutputDDot t_f θ s t) := by
  have hnorm_dot : ‖paramFlatOutputDot t_f θ s t‖ =
      speedDeriv t_f s t * ‖pathDeriv θ (s t)‖ := by
    rw [paramFlatOutputDot_def, norm_smul, Real.norm_eq_abs, abs_of_pos hs']
  have hnw : 0 < ‖pathDeriv θ (s t)‖ := norm_pos_iff.mpr hθ'
  constructor
  · ext i
    fin_cases i
    · rfl
    · rfl
    · change speedDeriv t_f s t * ‖pathDeriv θ (s t)‖ = ‖paramFlatOutputDot t_f θ s t‖
      exact hnorm_dot.symm
    · change rotatedHeading 0 (pathDeriv θ (s t)) =
        Real.arctan (paramFlatOutputDot t_f θ s t 1 / paramFlatOutputDot t_f θ s t 0)
      rw [rotatedHeading_zero]
      simp only [paramFlatOutputDot_def, PiLp.smul_apply, smul_eq_mul]
      rw [mul_div_mul_left _ _ hs'.ne']
  · ext i
    fin_cases i
    · change tangentialAccel t_f θ s t + normalAccel t_f θ s t =
        inner ℝ (paramFlatOutputDot t_f θ s t) (paramFlatOutputDDot t_f θ s t) /
          ‖paramFlatOutputDot t_f θ s t‖
      rw [hnorm_dot, paramFlatOutputDot_def, paramFlatOutputDDot_def, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, tangentialAccel_def, normalAccel_def]
      simp only [conj_trivial]
      have hsne : speedDeriv t_f s t ≠ 0 := hs'.ne'
      have hnne : ‖pathDeriv θ (s t)‖ ≠ 0 := hnw.ne'
      field_simp
    · change speedDeriv t_f s t * cross2D (pathDeriv θ (s t)) (pathDeriv2 θ (s t)) /
          ‖pathDeriv θ (s t)‖ ^ 2 =
        cross2D (paramFlatOutputDot t_f θ s t) (paramFlatOutputDDot t_f θ s t) /
          ‖paramFlatOutputDot t_f θ s t‖ ^ 2
      rw [hnorm_dot, paramFlatOutputDot_def, paramFlatOutputDDot_def, cross2D_add_right,
        cross2D_smul_left, cross2D_smul_right, cross2D_self, cross2D_smul_left,
        cross2D_smul_right]
      have hsne : speedDeriv t_f s t ≠ 0 := hs'.ne'
      have hnne : ‖pathDeriv θ (s t)‖ ≠ 0 := hnw.ne'
      field_simp
      ring

/-! ### 2. Differential Flatness ODE Theorem and Lagrange Cost Identity -/

/-- Chain-rule formula `\eqref{flat_parameterization_dot}`:
$\dot{\mathbf{y}}(t) = \dot{s}(t) \boldsymbol{\theta}'(s(t))$. -/
theorem hasDerivWithinAt_paramFlatOutput {t_f : ℝ} {θ : ℝ → Pos} {s : ℝ → ℝ}
    (hθ : IsPath θ) (hs : IsSpeedProfile t_f s) {t : ℝ} (ht : t ∈ Set.Icc 0 t_f) :
    HasDerivWithinAt (paramFlatOutput θ s) (paramFlatOutputDot t_f θ s t) (Set.Icc 0 t_f) t := by
  have hs1 : DifferentiableOn ℝ s (Set.Icc 0 t_f) := hs.1.differentiableOn (by decide)
  have hθ1 : DifferentiableOn ℝ θ (Set.Icc 0 1) := hθ.differentiableOn (by decide)
  have hsd : HasDerivWithinAt s (speedDeriv t_f s t) (Set.Icc 0 t_f) t :=
    (hs1 t ht).hasDerivWithinAt
  have hθd : HasDerivWithinAt θ (pathDeriv θ (s t)) (Set.Icc 0 1) (s t) :=
    (hθ1 (s t) (hs.2 ht)).hasDerivWithinAt
  have hcomp := hθd.scomp t hsd hs.2
  exact hcomp

/-- Chain-rule formula `\eqref{flat_parameterization_ddot}`:
$\ddot{\mathbf{y}}(t) = \ddot{s}(t)\boldsymbol{\theta}'(s(t)) +
\dot{s}(t)^2 \boldsymbol{\theta}''(s(t))$. -/
theorem hasDerivWithinAt_paramFlatOutputDot {t_f : ℝ} (htf : 0 < t_f) {θ : ℝ → Pos} {s : ℝ → ℝ}
    (hθ : IsPath θ) (hs : IsSpeedProfile t_f s) {t : ℝ} (ht : t ∈ Set.Icc 0 t_f) :
    HasDerivWithinAt (paramFlatOutputDot t_f θ s)
      (paramFlatOutputDDot t_f θ s t) (Set.Icc 0 t_f) t := by
  have hsd : HasDerivWithinAt s (speedDeriv t_f s t) (Set.Icc 0 t_f) t :=
    ((hs.1.differentiableOn (by decide)) t ht).hasDerivWithinAt
  have hsd1 : DifferentiableOn ℝ (speedDeriv t_f s) (Set.Icc 0 t_f) := by
    have hcont : ContDiffOn ℝ 1 (derivWithin s (Set.Icc 0 t_f)) (Set.Icc 0 t_f) :=
      hs.1.derivWithin (uniqueDiffOn_Icc htf) (by decide)
    exact hcont.differentiableOn (by decide)
  have hsdd : HasDerivWithinAt (speedDeriv t_f s) (speedDeriv2 t_f s t) (Set.Icc 0 t_f) t := by
    have h := (hsd1 t ht).hasDerivWithinAt
    rwa [speedDeriv2_def, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hθd1 : DifferentiableOn ℝ (pathDeriv θ) (Set.Icc 0 1) := by
    have hcont : ContDiffOn ℝ 1 (derivWithin θ (Set.Icc 0 1)) (Set.Icc 0 1) :=
      hθ.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by decide)
    exact hcont.differentiableOn (by decide)
  have hθdd : HasDerivWithinAt (pathDeriv θ) (pathDeriv2 θ (s t)) (Set.Icc 0 1) (s t) := by
    have h := (hθd1 (s t) (hs.2 ht)).hasDerivWithinAt
    rwa [pathDeriv2_def, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hcomp : HasDerivWithinAt (fun τ ↦ pathDeriv θ (s τ))
      (speedDeriv t_f s t • pathDeriv2 θ (s t)) (Set.Icc 0 t_f) t :=
    hθdd.scomp t hsd hs.2
  have hsmul := hsdd.smul hcomp
  have hfun : paramFlatOutputDot t_f θ s = fun τ ↦ speedDeriv t_f s τ • pathDeriv θ (s τ) := rfl
  rw [hfun]
  convert hsmul using 1
  simp only [paramFlatOutputDDot_def, smul_smul, pow_two]
  abel

/-- **Differential flatness theorem for the kinematic bicycle model** (`\eqref{dyn_model}`,
`\eqref{flat_map}`, `\eqref{flat_parameterization}`): for any $C^2$ path $\boldsymbol{\theta}$
with $\langle (\cos\varphi, \sin\varphi), \boldsymbol{\theta}'(u) \rangle > 0$ on $[0, 1]$ and
any $C^2$ speed profile $s : [0, t_f] \to [0, 1]$, the parameterized state-input trajectory
$(\Phi(t), \Psi(t))$ satisfies the kinematic bicycle ODE on all of `[0, t_f]`, including at
zero-speed points $\dot{s}(t) = 0$. -/
theorem isBicycleTrajectory_paramFlat {φ t_f : ℝ} (htf : 0 < t_f)
    {θ : ℝ → Pos} {s : ℝ → ℝ} (hθ : IsPath θ) (hs : IsSpeedProfile t_f s)
    (hreg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < inner ℝ (unitDir φ) (pathDeriv θ u)) :
    IsBicycleTrajectory t_f (paramFlatState φ t_f θ s) (paramFlatInput t_f θ s) := by
  intro t ht
  have hs_mem : s t ∈ Set.Icc (0 : ℝ) 1 := hs.2 ht
  have hpos : 0 < inner ℝ (unitDir φ) (pathDeriv θ (s t)) := hreg (s t) hs_mem
  have hnw : 0 < ‖pathDeriv θ (s t)‖ := norm_pos_of_inner_unitDir_pos hpos
  have hne : pathDeriv θ (s t) ≠ 0 := norm_pos_iff.mp hnw
  have hy := hasDerivWithinAt_paramFlatOutput hθ hs ht
  have hsd : HasDerivWithinAt s (speedDeriv t_f s t) (Set.Icc 0 t_f) t :=
    ((hs.1.differentiableOn (by decide)) t ht).hasDerivWithinAt
  have hsdd : HasDerivWithinAt (speedDeriv t_f s) (speedDeriv2 t_f s t) (Set.Icc 0 t_f) t := by
    have hcont : ContDiffOn ℝ 1 (derivWithin s (Set.Icc 0 t_f)) (Set.Icc 0 t_f) :=
      hs.1.derivWithin (uniqueDiffOn_Icc htf) (by decide)
    have h := ((hcont.differentiableOn (by decide)) t ht).hasDerivWithinAt
    rwa [speedDeriv2_def, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hθdd : HasDerivWithinAt (pathDeriv θ) (pathDeriv2 θ (s t)) (Set.Icc 0 1) (s t) := by
    have hcont : ContDiffOn ℝ 1 (derivWithin θ (Set.Icc 0 1)) (Set.Icc 0 1) :=
      hθ.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by decide)
    have h := ((hcont.differentiableOn (by decide)) (s t) hs_mem).hasDerivWithinAt
    rwa [pathDeriv2_def, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hθ'comp : HasDerivWithinAt (fun τ ↦ pathDeriv θ (s τ))
      (speedDeriv t_f s t • pathDeriv2 θ (s t)) (Set.Icc 0 t_f) t :=
    hθdd.scomp t hsd hs.2
  have hx0 : HasDerivWithinAt (fun τ ↦ paramFlatState φ t_f θ s τ 0)
      (bicycleRhs (paramFlatState φ t_f θ s t) (paramFlatInput t_f θ s t) 0) (Set.Icc 0 t_f) t := by
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t hy
    have hfun0 : (fun τ ↦ paramFlatState φ t_f θ s τ 0) =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ paramFlatOutput θ s := rfl
    rw [hfun0]
    convert h0 using 1
    change speedDeriv t_f s t * ‖pathDeriv θ (s t)‖ *
        Real.cos (rotatedHeading φ (pathDeriv θ (s t))) + 0 =
      speedDeriv t_f s t * pathDeriv θ (s t) 0
    rw [cos_rotatedHeading hpos, add_zero]
    field_simp [hnw.ne']
  have hx1 : HasDerivWithinAt (fun τ ↦ paramFlatState φ t_f θ s τ 1)
      (bicycleRhs (paramFlatState φ t_f θ s t) (paramFlatInput t_f θ s t) 1) (Set.Icc 0 t_f) t := by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t hy
    have hfun1 : (fun τ ↦ paramFlatState φ t_f θ s τ 1) =
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘ paramFlatOutput θ s := rfl
    rw [hfun1]
    convert h1 using 1
    change speedDeriv t_f s t * ‖pathDeriv θ (s t)‖ *
        Real.sin (rotatedHeading φ (pathDeriv θ (s t))) + 0 =
      speedDeriv t_f s t * pathDeriv θ (s t) 1
    rw [sin_rotatedHeading hpos, add_zero]
    field_simp [hnw.ne']
  have hx2 : HasDerivWithinAt (fun τ ↦ paramFlatState φ t_f θ s τ 2)
      (bicycleRhs (paramFlatState φ t_f θ s t) (paramFlatInput t_f θ s t) 2) (Set.Icc 0 t_f) t := by
    have hnorm := hasDerivWithinAt_norm_pos hθ'comp hne
    have hmul := hsdd.mul hnorm
    have hfun2 : (fun τ ↦ paramFlatState φ t_f θ s τ 2) =
        fun τ ↦ speedDeriv t_f s τ * ‖pathDeriv θ (s τ)‖ := rfl
    rw [hfun2]
    convert hmul using 1
    change 0 + (tangentialAccel t_f θ s t + normalAccel t_f θ s t) =
      speedDeriv2 t_f s t * ‖pathDeriv θ (s t)‖ +
        speedDeriv t_f s t *
          (inner ℝ (pathDeriv θ (s t)) (speedDeriv t_f s t • pathDeriv2 θ (s t)) /
            ‖pathDeriv θ (s t)‖)
    rw [zero_add, tangentialAccel_def, normalAccel_def, inner_smul_right]
    ring
  have hx3 : HasDerivWithinAt (fun τ ↦ paramFlatState φ t_f θ s τ 3)
      (bicycleRhs (paramFlatState φ t_f θ s t) (paramFlatInput t_f θ s t) 3) (Set.Icc 0 t_f) t := by
    have hpsi := hasDerivWithinAt_rotatedHeading hθ'comp hpos
    have hfun3 : (fun τ ↦ paramFlatState φ t_f θ s τ 3) =
        fun τ ↦ rotatedHeading φ (pathDeriv θ (s τ)) := rfl
    rw [hfun3]
    convert hpsi using 1
    change 0 + speedDeriv t_f s t * cross2D (pathDeriv θ (s t)) (pathDeriv2 θ (s t)) /
        ‖pathDeriv θ (s t)‖ ^ 2 =
      cross2D (pathDeriv θ (s t)) (speedDeriv t_f s t • pathDeriv2 θ (s t)) /
        ‖pathDeriv θ (s t)‖ ^ 2
    rw [zero_add, cross2D_smul_right]
  have hpi : HasDerivWithinAt (fun τ i ↦ paramFlatState φ t_f θ s τ i)
      (fun i ↦ bicycleRhs (paramFlatState φ t_f θ s t) (paramFlatInput t_f θ s t) i)
      (Set.Icc 0 t_f) t := by
    rw [hasDerivWithinAt_pi]
    intro i
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
  have hequiv := (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt
    (x := fun i ↦ paramFlatState φ t_f θ s t i)
  exact hequiv.comp_hasDerivWithinAt t hpi

/-- **Lagrange acceleration-norm identity** (§IV-B, L779) for raw flat maps:
whenever $\dot{\mathbf{y}} \ne 0$,
$\dot{v}^2 + v^2 \dot{\psi}^2 = \|\ddot{\mathbf{y}}\|_2^2$. -/
theorem lagrangeCost_rawFlat_eq_norm_sq {y yDot yDDot : Pos} (hyDot : yDot ≠ 0) :
    lagrangeCost (rawFlatState y yDot) (rawFlatInput yDot yDDot) = ‖yDDot‖ ^ 2 := by
  have hnw : ‖yDot‖ ≠ 0 := norm_ne_zero_iff.mpr hyDot
  simp only [lagrangeCost_def, rawFlatState_def, rawFlatInput_def, inputVdot_mkInput,
    inputPsidot_mkInput, stateV_mkState]
  have hlag := inner_sq_add_cross2D_sq yDot yDDot
  field_simp [hnw]
  linarith

/-- **Lagrange acceleration-norm identity** (§IV-B, L779) for parameterized flat trajectories:
whenever $\boldsymbol{\theta}'(s(t)) \ne 0$,
$\dot{v}(t)^2 + v(t)^2 \dot{\psi}(t)^2 = \|\ddot{\mathbf{y}}(t)\|_2^2$. -/
theorem lagrangeCost_paramFlat_eq_norm_sq {φ t_f : ℝ} {θ : ℝ → Pos} {s : ℝ → ℝ} {t : ℝ}
    (hθ' : pathDeriv θ (s t) ≠ 0) :
    lagrangeCost (paramFlatState φ t_f θ s t) (paramFlatInput t_f θ s t) =
      ‖paramFlatOutputDDot t_f θ s t‖ ^ 2 := by
  have hnw : ‖pathDeriv θ (s t)‖ ≠ 0 := norm_ne_zero_iff.mpr hθ'
  simp only [lagrangeCost_def, paramFlatState_def, paramFlatInput_def, inputVdot_mkInput,
    inputPsidot_mkInput, stateV_mkState, tangentialAccel_def, normalAccel_def,
    paramFlatOutputDDot_def]
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    inner_smul_left, inner_smul_right]
  simp only [conj_trivial, mul_pow, sq_abs]
  have hlag := inner_sq_add_cross2D_sq (pathDeriv θ (s t)) (pathDeriv2 θ (s t))
  field_simp [hnw]
  linear_combination (speedDeriv t_f s t) ^ 4 * hlag

/-! ### 3. Flat-Space Safety Characterizations (Lemmas 1–4) and Proposition `equiv_cor` -/

/-- Equivalence `|Real.arctan z| ≤ γBar ↔ |z| ≤ Real.tan γBar` for `0 < γBar < π / 2`. -/
theorem abs_arctan_le_iff {z γBar : ℝ} (hγ_pos : 0 < γBar) (hγ_lt : γBar < Real.pi / 2) :
    |Real.arctan z| ≤ γBar ↔ |z| ≤ Real.tan γBar := by
  rw [abs_le, abs_le]
  have hlo : -(Real.pi / 2) < -γBar := by linarith
  have hhi : γBar < Real.pi / 2 := hγ_lt
  constructor
  · rintro ⟨h1, h2⟩
    have htan1 : Real.tan (-γBar) ≤ Real.tan (Real.arctan z) :=
      Real.strictMonoOn_tan.monotoneOn ⟨hlo, by linarith⟩
        ⟨Real.neg_pi_div_two_lt_arctan z, Real.arctan_lt_pi_div_two z⟩ h1
    have htan2 : Real.tan (Real.arctan z) ≤ Real.tan γBar :=
      Real.strictMonoOn_tan.monotoneOn
        ⟨Real.neg_pi_div_two_lt_arctan z, Real.arctan_lt_pi_div_two z⟩
        ⟨by linarith, hhi⟩ h2
    rw [Real.tan_neg, Real.tan_arctan] at htan1
    rw [Real.tan_arctan] at htan2
    exact ⟨htan1, htan2⟩
  · rintro ⟨h1, h2⟩
    have harc1 : Real.arctan (-Real.tan γBar) ≤ Real.arctan z := Real.arctan_mono h1
    have harc2 : Real.arctan z ≤ Real.arctan (Real.tan γBar) := Real.arctan_mono h2
    rw [Real.arctan_neg, Real.arctan_tan (by linarith) hhi] at harc1
    rw [Real.arctan_tan (by linarith) hhi] at harc2
    exact ⟨harc1, harc2⟩

/-- Whenever $\dot{s}(t) \ne 0$ and $\boldsymbol{\theta}'(s(t)) \ne 0$, the kinematic steering
angle $\gamma(t) = \arctan(L \dot{\psi}(t) / v(t))$ coincides identically with the curvature
steering angle `pathSteeringAngle L (θ'(s(t))) (θ''(s(t)))` (proof of Lemma 1). -/
theorem steeringAngle_param_eq_pathSteeringAngle {L φ t_f : ℝ} {θ : ℝ → Pos} {s : ℝ → ℝ} {t : ℝ}
    (hs' : speedDeriv t_f s t ≠ 0) (hθ' : pathDeriv θ (s t) ≠ 0) :
    steeringAngle L (paramFlatState φ t_f θ s t) (paramFlatInput t_f θ s t) =
      pathSteeringAngle L (pathDeriv θ (s t)) (pathDeriv2 θ (s t)) := by
  have hnw : ‖pathDeriv θ (s t)‖ ≠ 0 := norm_ne_zero_iff.mpr hθ'
  simp only [steeringAngle_def, pathSteeringAngle_def, paramFlatState_def, paramFlatInput_def,
    inputPsidot_mkInput, stateV_mkState]
  congr 1
  field_simp [hs', hnw]

/-- Pointwise curvature characterization of `pathSteeringAngle`. -/
theorem abs_pathSteeringAngle_le_iff {L γBar : ℝ} (hL : 0 < L)
    (hγ_pos : 0 < γBar) (hγ_lt : γBar < Real.pi / 2) (θ' θ'' : Pos) :
    |pathSteeringAngle L θ' θ''| ≤ γBar ↔
      |cross2D θ' θ''| / ‖θ'‖ ^ 3 ≤ Real.tan γBar / L := by
  rw [pathSteeringAngle_def, abs_arctan_le_iff hγ_pos hγ_lt, abs_div, abs_mul, abs_of_pos hL,
    abs_of_nonneg (pow_nonneg (norm_nonneg θ') 3)]
  have h1 : L * |cross2D θ' θ''| / ‖θ'‖ ^ 3 = L * (|cross2D θ' θ''| / ‖θ'‖ ^ 3) := by ring
  rw [h1, mul_comm L, le_div_iff₀ hL]

/-- **Lemma 1 (sufficiency, `\label{ncvx_gamma}`)**: if the path curvature satisfies
`|\theta'(s) \times \theta''(s)| / \|\theta'(s)\|_2^3 ≤ \tan \overline{\gamma} / L` on `[0, 1]`,
then BOTH `(\Phi(t), \Psi(t)) ∈ \mathcal{S}_\gamma` AND
`|pathSteeringAngle L (\theta'(s(t))) (\theta''(s(t)))| ≤ \overline{\gamma}` hold for all
`t ∈ [0, t_f]`, including at zero-speed points `\dot{s}(t) = 0` and without requiring surjectivity
of `s`. -/
theorem lemma1_steeringSafety_of_curvature {L γBar φ t_f : ℝ}
    (hL : 0 < L) (hγ_pos : 0 < γBar) (hγ_lt : γBar < Real.pi / 2)
    {θ : ℝ → Pos} {s : ℝ → ℝ} (hs_maps : Set.MapsTo s (Set.Icc 0 t_f) (Set.Icc 0 1))
    (hcurv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |cross2D (pathDeriv θ u) (pathDeriv2 θ u)| / ‖pathDeriv θ u‖ ^ 3 ≤ Real.tan γBar / L) :
    (∀ t ∈ Set.Icc 0 t_f,
      (paramFlatState φ t_f θ s t, paramFlatInput t_f θ s t) ∈ steeringSafetySet L γBar) ∧
    (∀ t ∈ Set.Icc 0 t_f,
      |pathSteeringAngle L (pathDeriv θ (s t)) (pathDeriv2 θ (s t))| ≤ γBar) := by
  have hpath : ∀ t ∈ Set.Icc 0 t_f,
      |pathSteeringAngle L (pathDeriv θ (s t)) (pathDeriv2 θ (s t))| ≤ γBar := fun t ht ↦
    (abs_pathSteeringAngle_le_iff hL hγ_pos hγ_lt _ _).mpr (hcurv (s t) (hs_maps ht))
  refine ⟨fun t ht ↦ ⟨?_, hγ_lt⟩, hpath⟩
  by_cases hzero : speedDeriv t_f s t = 0 ∨ pathDeriv θ (s t) = 0
  · rcases hzero with hs0 | hθ0
    · simp [steeringAngle_def, paramFlatState_def, paramFlatInput_def, hs0, hγ_pos.le]
    · simp [steeringAngle_def, paramFlatState_def, paramFlatInput_def, hθ0, hγ_pos.le]
  · push Not at hzero
    rw [steeringAngle_param_eq_pathSteeringAngle hzero.1 hzero.2]
    exact hpath t ht

/-- **Lemma 1 (`\label{ncvx_gamma}`, full equivalence for the curvature steering angle)** under
surjectivity `s([0, t_f]) = [0, 1]`. -/
theorem lemma1_pathSteeringAngle_iff {L γBar t_f : ℝ}
    (hL : 0 < L) (hγ_pos : 0 < γBar) (hγ_lt : γBar < Real.pi / 2)
    {θ : ℝ → Pos} {s : ℝ → ℝ}
    (hs_maps : Set.MapsTo s (Set.Icc 0 t_f) (Set.Icc 0 1))
    (hs_surj : Set.SurjOn s (Set.Icc 0 t_f) (Set.Icc 0 1)) :
    (∀ t ∈ Set.Icc 0 t_f,
      |pathSteeringAngle L (pathDeriv θ (s t)) (pathDeriv2 θ (s t))| ≤ γBar) ↔
    (∀ u ∈ Set.Icc (0 : ℝ) 1,
      |cross2D (pathDeriv θ u) (pathDeriv2 θ u)| / ‖pathDeriv θ u‖ ^ 3 ≤ Real.tan γBar / L) := by
  constructor
  · intro h u hu
    obtain ⟨t, ht, rfl⟩ := hs_surj hu
    exact (abs_pathSteeringAngle_le_iff hL hγ_pos hγ_lt _ _).mp (h t ht)
  · intro h t ht
    exact (abs_pathSteeringAngle_le_iff hL hγ_pos hγ_lt _ _).mpr (h (s t) (hs_maps ht))

/-- **Lemma 1 (`\label{ncvx_gamma}`, full equivalence for `steeringSafetySet`)** when `s` is
surjective onto `[0, 1]` with nonzero speed and nonzero path tangent. -/
theorem lemma1_steeringSafety_iff {L γBar φ t_f : ℝ}
    (hL : 0 < L) (hγ_pos : 0 < γBar) (hγ_lt : γBar < Real.pi / 2)
    {θ : ℝ → Pos} {s : ℝ → ℝ}
    (hs_maps : Set.MapsTo s (Set.Icc 0 t_f) (Set.Icc 0 1))
    (hs_surj : Set.SurjOn s (Set.Icc 0 t_f) (Set.Icc 0 1))
    (hs' : ∀ t ∈ Set.Icc 0 t_f, speedDeriv t_f s t ≠ 0)
    (hθ' : ∀ u ∈ Set.Icc (0 : ℝ) 1, pathDeriv θ u ≠ 0) :
    (∀ t ∈ Set.Icc 0 t_f,
      (paramFlatState φ t_f θ s t, paramFlatInput t_f θ s t) ∈ steeringSafetySet L γBar) ↔
    (∀ u ∈ Set.Icc (0 : ℝ) 1,
      |cross2D (pathDeriv θ u) (pathDeriv2 θ u)| / ‖pathDeriv θ u‖ ^ 3 ≤ Real.tan γBar / L) := by
  constructor
  · intro h u hu
    obtain ⟨t, ht, rfl⟩ := hs_surj hu
    have hmem := (h t ht).1
    rw [steeringAngle_param_eq_pathSteeringAngle (hs' t ht) (hθ' (s t) (hs_maps ht))] at hmem
    exact (abs_pathSteeringAngle_le_iff hL hγ_pos hγ_lt _ _).mp hmem
  · intro h
    exact (lemma1_steeringSafety_of_curvature hL hγ_pos hγ_lt hs_maps h).1

/-- **Lemma 2 (sufficiency, `\label{ncvx_obs}`)**: if $\boldsymbol{\theta}(u) \in \mathcal{D}$
for all $u \in [0, 1]$, then $\Phi(t) \in \mathcal{S}_D$ for all $t \in [0, t_f]$. -/
theorem lemma2_drivableSafety_of_path {φ t_f : ℝ} {D : Set Pos}
    {θ : ℝ → Pos} {s : ℝ → ℝ} (hs_maps : Set.MapsTo s (Set.Icc 0 t_f) (Set.Icc 0 1))
    (hpath : ∀ u ∈ Set.Icc (0 : ℝ) 1, θ u ∈ D) :
    ∀ t ∈ Set.Icc 0 t_f, paramFlatState φ t_f θ s t ∈ drivableSafetySet D := by
  intro t ht
  have heq : statePos (paramFlatState φ t_f θ s t) = θ (s t) := by
    ext i; fin_cases i <;> rfl
  change statePos (paramFlatState φ t_f θ s t) ∈ D
  rw [heq]
  exact hpath (s t) (hs_maps ht)

/-- **Lemma 2 (`\label{ncvx_obs}`, full equivalence)** under surjectivity
`s([0, t_f]) = [0, 1]`: $\Phi(t) \in \mathcal{S}_D$ for all $t \in [0, t_f]$ if and only if
$\boldsymbol{\theta}(u) \in \mathcal{D}$ for all $u \in [0, 1]$. -/
theorem lemma2_drivableSafety_iff {φ t_f : ℝ} {D : Set Pos}
    {θ : ℝ → Pos} {s : ℝ → ℝ}
    (hs_maps : Set.MapsTo s (Set.Icc 0 t_f) (Set.Icc 0 1))
    (hs_surj : Set.SurjOn s (Set.Icc 0 t_f) (Set.Icc 0 1)) :
    (∀ t ∈ Set.Icc 0 t_f, paramFlatState φ t_f θ s t ∈ drivableSafetySet D) ↔
    (∀ u ∈ Set.Icc (0 : ℝ) 1, θ u ∈ D) := by
  constructor
  · intro h u hu
    obtain ⟨t, ht, rfl⟩ := hs_surj hu
    have hmem : statePos (paramFlatState φ t_f θ s t) ∈ D := h t ht
    have heq : statePos (paramFlatState φ t_f θ s t) = θ (s t) := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hmem
  · exact lemma2_drivableSafety_of_path hs_maps

/-- **Lemma 3 (`\label{ncvx_v}`, repaired with `‖θ'(s(t))‖` and signed velocity)**:
whenever $\boldsymbol{\theta}'(s(t)) \ne 0$ for all $t \in [0, t_f]$,
$\Phi(t) \in \mathcal{S}_v$ for all $t \in [0, t_f]$ if and only if
$\dot{s}(t) \ge 0$ and $\dot{s}(t) \|\boldsymbol{\theta}'(s(t))\|_2 \le \overline{v}$ for all
$t \in [0, t_f]$. -/
theorem lemma3_speedSafety_iff {vBar φ t_f : ℝ} {θ : ℝ → Pos} {s : ℝ → ℝ}
    (hθ' : ∀ t ∈ Set.Icc 0 t_f, pathDeriv θ (s t) ≠ 0) :
    (∀ t ∈ Set.Icc 0 t_f, paramFlatState φ t_f θ s t ∈ speedSafetySet vBar) ↔
    (∀ t ∈ Set.Icc 0 t_f,
      0 ≤ speedDeriv t_f s t ∧ speedDeriv t_f s t * ‖pathDeriv θ (s t)‖ ≤ vBar) := by
  constructor
  · intro h t ht
    obtain ⟨h0, hv⟩ := h t ht
    change 0 ≤ speedDeriv t_f s t * ‖pathDeriv θ (s t)‖ at h0
    change speedDeriv t_f s t * ‖pathDeriv θ (s t)‖ ≤ vBar at hv
    have hnw : 0 < ‖pathDeriv θ (s t)‖ := norm_pos_iff.mpr (hθ' t ht)
    exact ⟨nonneg_of_mul_nonneg_left h0 hnw, hv⟩
  · intro h t ht
    obtain ⟨hs0, hv⟩ := h t ht
    exact ⟨mul_nonneg hs0 (norm_nonneg _), hv⟩

/-- **Lemma 4 (`\label{ncvx_v_dot}`)**: $\Psi(t) \in \mathcal{S}_{\dot{v}}$ for all
$t \in [0, t_f]$ if and only if $|a_t(t) + a_n(t)| \le \overline{a}$ for all
$t \in [0, t_f]$. -/
theorem lemma4_accelSafety_iff {aBar t_f : ℝ} {θ : ℝ → Pos} {s : ℝ → ℝ} :
    (∀ t ∈ Set.Icc 0 t_f, paramFlatInput t_f θ s t ∈ accelSafetySet aBar) ↔
    (∀ t ∈ Set.Icc 0 t_f,
      |tangentialAccel t_f θ s t + normalAccel t_f θ s t| ≤ aBar) := by
  rfl

/-- **Proposition (`\label{equiv_cor}`, §III-C)**: every feasible triple `(t_f, θ, s)` of
`\eqref{FLAT-OPT}` maps via `(paramFlatState, paramFlatInput)` to a feasible continuous-time
trajectory of `\eqref{OPT-CTRL}` with identical objective value (and, for the acceleration-norm
Lagrange cost `lagrangeCost`, integrand equal to `‖paramFlatOutputDDot t_f θ s t‖ ^ 2`). -/
theorem prop_flatOpt_implies_opt {P : ProblemData} {φ t_f : ℝ} {θ : ℝ → Pos} {s : ℝ → ℝ}
    (hflat : IsFlatOptFeasible P φ t_f θ s) :
    IsOptFeasible P t_f (paramFlatState φ t_f θ s) (paramFlatInput t_f θ s) ∧
    (∀ t ∈ Set.Icc 0 t_f,
      lagrangeCost (paramFlatState φ t_f θ s t) (paramFlatInput t_f θ s t) =
        ‖paramFlatOutputDDot t_f θ s t‖ ^ 2) := by
  rcases hflat with ⟨htf, hθ, hs, hreg, hx0, hxf, hcurv, hobs, hvel, hacc⟩
  have hθne : ∀ t ∈ Set.Icc 0 t_f, pathDeriv θ (s t) ≠ 0 := fun t ht ↦
    norm_pos_iff.mp (norm_pos_of_inner_unitDir_pos (hreg (s t) (hs.2 ht)))
  refine ⟨⟨htf, isBicycleTrajectory_paramFlat htf hθ hs hreg, hx0, hxf,
    (lemma3_speedSafety_iff hθne).mpr hvel,
    lemma4_accelSafety_iff.mpr hacc,
    (lemma1_steeringSafety_of_curvature P.hL P.hγBar_pos P.hγBar_lt hs.2 hcurv).1,
    lemma2_drivableSafety_of_path hs.2 hobs⟩,
    fun t ht ↦ lagrangeCost_paramFlat_eq_norm_sq (hθne t ht)⟩

end Papers.arxiv_2204_08980
