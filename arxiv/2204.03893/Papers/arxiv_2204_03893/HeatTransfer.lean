module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, "On the fast assemblage of
   finite element matrices with application to nonlinear heat transfer problems",
   arXiv:2204.03893, https://arxiv.org/abs/2204.03893, DOI:
   https://doi.org/10.1016/j.amc.2022.127516. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03893.NonlinearNewton

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Nonlinear Transient Heat Transfer Model (Piecewise-Linear Conductivity and Radiation)

Formalization in Lean 4 under standard Lean axioms of the Section 6.2 (Experiment 2) nonlinear
transient heat transfer model from Yannis Voet, *On the fast assemblage of finite element matrices
with application to nonlinear heat transfer problems* (`arXiv:2204.03893v2`):

1. Two-branch piecewise-linear conductivity `piecewiseLinearCond` & Experiment 2 `exp2Conductivity`
   (`exp2Conductivity_spec`, Lipschitz `lipschitz_exp2Conductivity`, derivatives, kink `200`).
2. Combined convection and Stefan–Boltzmann radiation boundary heat flux `radiationConvectionFlux`,
   smoothness, exact derivative, equilibrium, monotonicity, and `-B(u)` positive semidefiniteness.
3. General Fréchet and exact coordinate-Jacobian formulas for globally Lipschitz conductivities
   differentiable outside a countable kink set: on a.e. non-kink fields (`*_of_lipschitz_cond`)
   and unconditionally for every `u` over piecewise-`C¹` bases via Stampacchia's level-set lemma
   (`*_of_lipschitz_cond_piecewiseC1`).
4. Exact Newton Jacobian on `Ω = (0, 1/5)^2` directly for `exp2Conductivity`: in `< 200` / `> 200`,
   on a.e. non-`200` crossing fields, unconditionally for every `u` over piecewise-`C¹` bases, for
   `![1, x₀, x₁]`, and on `u = 0` and crossing `u = ![199, 10, 0]` witnesses.

## Main declarations

- `piecewiseLinearCond`, `lipschitz_piecewiseLinearCond`, `exp2Conductivity`,
  `exp2Conductivity_spec`, `lipschitz_exp2Conductivity`,
  `not_differentiableAt_exp2Conductivity_200`.
- `radiationConvectionFlux`, `neg_globalNeumannTangentMatrix_radiationConvectionFlux_posSemidef`.
- `hasFDerivAt_nonlinearConductivityMatrix_of_lipschitz`,
  `coordJacobian_implicitEulerResidual_of_lipschitz_cond`,
  `coordJacobian_implicitEulerResidual_of_lipschitz_cond_piecewiseC1`.
- `coordJacobian_exp2HeatTransfer_rect2D_of_lt`, `coordJacobian_exp2HeatTransfer_rect2D_of_gt`,
  `coordJacobian_exp2HeatTransfer_rect2D_of_ae_ne`, `coordJacobian_exp2HeatTransfer_rect2D`,
  `coordJacobian_exp2HeatTransfer_p1Basis_exp2`, `coordJacobian_exp2HeatTransfer_p1Basis_crossing`.

## Source correspondence & notes

Corresponds to `arXiv:2204.03893v2`, Section 6.2 (Experiment 2, Table 6 and Figure 7). Because
`exp2Conductivity` has a corner at `T = 200` (`not_differentiableAt_exp2Conductivity_200`),
`u ↦ C(u)` is Fréchet-differentiable when `galerkinFun φ u x ≠ 200` a.e., while the residual `F(u)`
is Fréchet-differentiable for **every** `u : I → ℝ` over piecewise-`C¹` FEM bases because
Stampacchia's lemma gives `∇u_h = 0` a.e. on `{u_h = 200}`.
-/

public section

namespace Papers.arxiv_2204_03893

open MeasureTheory
open scoped Matrix Topology

/-! ### 1. Piecewise-Linear Conductivity and Convection–Radiation Boundary Flux -/

/-- **Two-branch piecewise-linear thermal conductivity** `k(T)` interpolating `(T₁, k₁)`,
`(T₂, k₂)`, and `(T₃, k₃)`. -/
noncomputable def piecewiseLinearCond (T₁ T₂ T₃ k₁ k₂ k₃ T : ℝ) : ℝ :=
  if T ≤ T₂ then k₁ + (k₂ - k₁) / (T₂ - T₁) * (T - T₁)
  else k₂ + (k₃ - k₂) / (T₃ - T₂) * (T - T₂)

/-- Definitional unfolding of `piecewiseLinearCond`. -/
theorem piecewiseLinearCond_def (T₁ T₂ T₃ k₁ k₂ k₃ T : ℝ) :
    piecewiseLinearCond T₁ T₂ T₃ k₁ k₂ k₃ T =
      if T ≤ T₂ then k₁ + (k₂ - k₁) / (T₂ - T₁) * (T - T₁)
      else k₂ + (k₃ - k₂) / (T₃ - T₂) * (T - T₂) := by rfl

/-- Nodal evaluation of `piecewiseLinearCond` at `T₁` (`T₁ < T₂`). -/
theorem piecewiseLinearCond_left {T₁ T₂ : ℝ} (h₁₂ : T₁ < T₂) (T₃ k₁ k₂ k₃ : ℝ) :
    piecewiseLinearCond T₁ T₂ T₃ k₁ k₂ k₃ T₁ = k₁ := by simp [piecewiseLinearCond_def, h₁₂.le]

/-- Nodal evaluation of `piecewiseLinearCond` at `T₂` (`T₁ < T₂`). -/
theorem piecewiseLinearCond_mid {T₁ T₂ : ℝ} (h₁₂ : T₁ < T₂) (T₃ k₁ k₂ k₃ : ℝ) :
    piecewiseLinearCond T₁ T₂ T₃ k₁ k₂ k₃ T₂ = k₂ := by
  rw [piecewiseLinearCond_def]; simp [div_mul_cancel₀ _ (sub_ne_zero.mpr h₁₂.ne')]

/-- Nodal evaluation of `piecewiseLinearCond` at `T₃` (`T₂ < T₃`). -/
theorem piecewiseLinearCond_right (T₁ : ℝ) {T₂ T₃ : ℝ} (h₂₃ : T₂ < T₃) (k₁ k₂ k₃ : ℝ) :
    piecewiseLinearCond T₁ T₂ T₃ k₁ k₂ k₃ T₃ = k₃ := by
  rw [piecewiseLinearCond_def]; simp [not_le.mpr h₂₃, div_mul_cancel₀ _ (sub_ne_zero.mpr h₂₃.ne')]

/-- Global continuity of `piecewiseLinearCond T₁ T₂ T₃ k₁ k₂ k₃` on `ℝ` when `T₁ < T₂ < T₃`. -/
theorem continuous_piecewiseLinearCond {T₁ T₂ T₃ : ℝ} (h₁₂ : T₁ < T₂) (h₂₃ : T₂ < T₃)
    (k₁ k₂ k₃ : ℝ) : Continuous (piecewiseLinearCond T₁ T₂ T₃ k₁ k₂ k₃) := by
  rw [funext (piecewiseLinearCond_def T₁ T₂ T₃ k₁ k₂ k₃)]
  refine Continuous.if_le
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
    continuous_id continuous_const fun T hT ↦ ?_
  rw [hT]; field_simp [sub_ne_zero.mpr h₁₂.ne', sub_ne_zero.mpr h₂₃.ne']; ring

/-- Range bound `k₃ ≤ piecewiseLinearCond T₁ T₂ T₃ k₁ k₂ k₃ T ≤ k₁` on `Set.Icc T₁ T₃`. -/
theorem piecewiseLinearCond_mem_Icc {T₁ T₂ T₃ k₁ k₂ k₃ T : ℝ}
    (h₁₂ : T₁ < T₂) (h₂₃ : T₂ < T₃) (hk₂₃ : k₃ ≤ k₂) (hk₁₂ : k₂ ≤ k₁) (hT : T ∈ Set.Icc T₁ T₃) :
    piecewiseLinearCond T₁ T₂ T₃ k₁ k₂ k₃ T ∈ Set.Icc k₃ k₁ := by
  rcases hT with ⟨hT₁, hT₃⟩; rw [piecewiseLinearCond_def]; split_ifs with hle
  · have h0 := div_nonneg (sub_nonneg.mpr hT₁) (sub_pos.mpr h₁₂).le
    have h1 : (T - T₁) / (T₂ - T₁) ≤ 1 := (div_le_one (sub_pos.mpr h₁₂)).mpr (by linarith)
    rw [show k₁ + (k₂ - k₁) / (T₂ - T₁) * (T - T₁) =
      (1 - (T - T₁) / (T₂ - T₁)) * k₁ + (T - T₁) / (T₂ - T₁) * k₂ by ring]
    exact ⟨by nlinarith, by nlinarith⟩
  · push Not at hle
    have h0 := div_nonneg (sub_nonneg.mpr hle.le) (sub_pos.mpr h₂₃).le
    have h1 : (T - T₂) / (T₃ - T₂) ≤ 1 := (div_le_one (sub_pos.mpr h₂₃)).mpr (by linarith)
    rw [show k₂ + (k₃ - k₂) / (T₃ - T₂) * (T - T₂) =
      (1 - (T - T₂) / (T₃ - T₂)) * k₂ + (T - T₂) / (T₃ - T₂) * k₃ by ring]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Derivative `(k₂ - k₁) / (T₂ - T₁)` of `piecewiseLinearCond` below `T₂` (`T < T₂`, `T₁ < T₂`).
-/
theorem hasDerivAt_piecewiseLinearCond_of_lt {T₁ T₂ : ℝ} (h₁₂ : T₁ < T₂)
    (T₃ k₁ k₂ k₃ : ℝ) {T : ℝ} (hT : T < T₂) :
    HasDerivAt (piecewiseLinearCond T₁ T₂ T₃ k₁ k₂ k₃) ((k₂ - k₁) / (T₂ - T₁)) T := by
  have hd : HasDerivAt (fun s ↦ (k₁ * (T₂ - T₁) + (k₂ - k₁) * (s - T₁)) / (T₂ - T₁))
      ((k₂ - k₁) / (T₂ - T₁)) T := by
    simpa using ((((hasDerivAt_id' T).sub_const T₁).const_mul (k₂ - k₁)).const_add
      (k₁ * (T₂ - T₁))).div_const (T₂ - T₁)
  refine hd.congr_of_eventuallyEq ((eventually_lt_nhds hT).mono fun s hs ↦ ?_)
  rw [piecewiseLinearCond_def, ite_eq_left_iff.mpr fun h ↦ absurd hs.le h]
  field_simp [sub_ne_zero.mpr h₁₂.ne']

/-- Derivative `(k₃ - k₂) / (T₃ - T₂)` of `piecewiseLinearCond` above `T₂` (`T₂ < T`, `T₂ < T₃`).
-/
theorem hasDerivAt_piecewiseLinearCond_of_gt (T₁ : ℝ) {T₂ T₃ : ℝ} (h₂₃ : T₂ < T₃)
    (k₁ k₂ k₃ : ℝ) {T : ℝ} (hT : T₂ < T) :
    HasDerivAt (piecewiseLinearCond T₁ T₂ T₃ k₁ k₂ k₃) ((k₃ - k₂) / (T₃ - T₂)) T := by
  have hd : HasDerivAt (fun s ↦ (k₂ * (T₃ - T₂) + (k₃ - k₂) * (s - T₂)) / (T₃ - T₂))
      ((k₃ - k₂) / (T₃ - T₂)) T := by
    simpa using ((((hasDerivAt_id' T).sub_const T₂).const_mul (k₃ - k₂)).const_add
      (k₂ * (T₃ - T₂))).div_const (T₃ - T₂)
  refine hd.congr_of_eventuallyEq ((eventually_gt_nhds hT).mono fun s hs ↦ ?_)
  rw [piecewiseLinearCond_def, ite_eq_right_iff.mpr fun h ↦ absurd hs h.not_gt]
  field_simp [sub_ne_zero.mpr h₂₃.ne']

/-- **Experiment 2 thermal conductivity** interpolating `(0, 3/2)`, `(200, 7/10)`, `(1000, 1/2)`.
-/
noncomputable def exp2Conductivity : ℝ → ℝ :=
  piecewiseLinearCond 0 200 1000 (3 / 2) (7 / 10) (1 / 2)

/-- Definitional unfolding of `exp2Conductivity`. -/
theorem exp2Conductivity_def :
    exp2Conductivity = piecewiseLinearCond 0 200 1000 (3 / 2) (7 / 10) (1 / 2) := by rfl

/-- Exact nodal evaluations, continuity, and `1 / 2` lower bound for `exp2Conductivity`. -/
theorem exp2Conductivity_spec :
    exp2Conductivity 0 = 3 / 2 ∧ exp2Conductivity 200 = 7 / 10 ∧ exp2Conductivity 1000 = 1 / 2 ∧
      Continuous exp2Conductivity ∧ ∀ T ∈ Set.Icc 0 1000, 1 / 2 ≤ exp2Conductivity T := by
  rw [exp2Conductivity_def]
  exact ⟨piecewiseLinearCond_left (by norm_num) _ _ _ _,
    piecewiseLinearCond_mid (by norm_num) _ _ _ _, piecewiseLinearCond_right _ (by norm_num) _ _ _,
    continuous_piecewiseLinearCond (by norm_num) (by norm_num) _ _ _,
    fun _ hT ↦ (piecewiseLinearCond_mem_Icc (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hT).1⟩

private lemma contDiffOn_exp2Conductivity_Iio : ContDiffOn ℝ 1 exp2Conductivity (Set.Iio 200) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)) : ContDiff ℝ 1
    fun T : ℝ ↦ 3 / 2 + ((7 / 10 - 3 / 2) / (200 - 0)) * (T - 0)).contDiffOn.congr
    fun _ (hT : _ < 200) ↦ by
      rw [exp2Conductivity_def, piecewiseLinearCond_def, ite_eq_left_iff.mpr fun h ↦ absurd hT.le h]

private lemma contDiffOn_exp2Conductivity_Ioi : ContDiffOn ℝ 1 exp2Conductivity (Set.Ioi 200) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)) : ContDiff ℝ 1
    fun T : ℝ ↦ 7 / 10 + ((1 / 2 - 7 / 10) / (1000 - 200)) * (T - 200)).contDiffOn.congr
    fun _ (hT : 200 < _) ↦ by
      rw [exp2Conductivity_def, piecewiseLinearCond_def,
        ite_eq_right_iff.mpr fun h ↦ absurd hT h.not_gt]

/-- Global Lipschitz continuity of `piecewiseLinearCond T₁ T₂ T₃ k₁ k₂ k₃` when `T₁ < T₂ < T₃`,
with constant `max |(k₂ - k₁) / (T₂ - T₁)| |(k₃ - k₂) / (T₃ - T₂)|`. -/
theorem lipschitz_piecewiseLinearCond {T₁ T₂ T₃ : ℝ} (h₁₂ : T₁ < T₂) (_h₂₃ : T₂ < T₃)
    (k₁ k₂ k₃ : ℝ) :
    LipschitzWith (⟨max |(k₂ - k₁) / (T₂ - T₁)| |(k₃ - k₂) / (T₃ - T₂)|, by
      positivity⟩ : NNReal) (piecewiseLinearCond T₁ T₂ T₃ k₁ k₂ k₃) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  let s₁ : ℝ := (k₂ - k₁) / (T₂ - T₁)
  let s₂ : ℝ := (k₃ - k₂) / (T₃ - T₂)
  let L : ℝ := max |s₁| |s₂|
  have hle (z : ℝ) (hz : z ≤ T₂) :
      piecewiseLinearCond T₁ T₂ T₃ k₁ k₂ k₃ z = k₂ + s₁ * (z - T₂) := by
    rw [piecewiseLinearCond_def, ite_eq_left_iff.mpr fun h ↦ absurd hz h]
    dsimp only [s₁]; field_simp [sub_ne_zero.mpr h₁₂.ne']; ring
  have hgt (z : ℝ) (hz : T₂ < z) :
      piecewiseLinearCond T₁ T₂ T₃ k₁ k₂ k₃ z = k₂ + s₂ * (z - T₂) := by
    rw [piecewiseLinearCond_def, ite_eq_right_iff.mpr fun h ↦ absurd hz h.not_gt]
  have hcross (a b : ℝ) (ha : a ≤ T₂) (hb : T₂ < b) :
      |piecewiseLinearCond T₁ T₂ T₃ k₁ k₂ k₃ a - piecewiseLinearCond T₁ T₂ T₃ k₁ k₂ k₃ b| ≤
        L * |a - b| := by
    rw [hle a ha, hgt b hb, abs_of_nonpos (sub_nonpos.mpr (ha.trans hb.le))]
    calc |k₂ + s₁ * (a - T₂) - (k₂ + s₂ * (b - T₂))|
        = |s₁ * (a - T₂) + -(s₂ * (b - T₂))| := by ring_nf
      _ ≤ |s₁ * (a - T₂)| + |-(s₂ * (b - T₂))| := abs_add_le _ _
      _ = |s₁| * (T₂ - a) + |s₂| * (b - T₂) := by
          rw [abs_mul, abs_neg, abs_mul, abs_of_nonpos (sub_nonpos.mpr ha),
            abs_of_pos (sub_pos.mpr hb)]; ring
      _ ≤ L * (T₂ - a) + L * (b - T₂) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
      _ = L * -(a - b) := by ring
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_or_gt x T₂ with hx | hx <;> rcases le_or_gt y T₂ with hy | hy
  · rw [hle x hx, hle y hy, show k₂ + s₁ * (x - T₂) - (k₂ + s₁ * (y - T₂)) = s₁ * (x - y) by ring,
      abs_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · exact hcross x y hx hy
  · rw [abs_sub_comm, abs_sub_comm x y]; exact hcross y x hy hx
  · rw [hgt x hx, hgt y hy, show k₂ + s₂ * (x - T₂) - (k₂ + s₂ * (y - T₂)) = s₂ * (x - y) by ring,
      abs_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

/-- Global Lipschitz bound `1 / 250` for `exp2Conductivity`. -/
theorem lipschitz_exp2Conductivity : LipschitzWith (1 / 250 : NNReal) exp2Conductivity := by
  have h := lipschitz_piecewiseLinearCond (T₁ := 0) (T₂ := 200) (T₃ := 1000) (by norm_num)
    (by norm_num) (3 / 2) (7 / 10) (1 / 2)
  have heq : (⟨max |(7 / 10 - 3 / 2 : ℝ) / (200 - 0)| |(1 / 2 - 7 / 10) / (1000 - 200)|, by
      positivity⟩ : NNReal) = (1 / 250 : NNReal) := by
    ext; norm_num
  simpa only [exp2Conductivity_def, heq] using h

/-- Exact derivative `-1 / 250` of `exp2Conductivity` for `T < 200`. -/
theorem deriv_exp2Conductivity_of_lt {T : ℝ} (hT : T < 200) :
    deriv exp2Conductivity T = -1 / 250 := by
  rw [exp2Conductivity_def, (hasDerivAt_piecewiseLinearCond_of_lt (by norm_num : (0 : ℝ) < 200)
    1000 (3 / 2) (7 / 10) (1 / 2) hT).deriv]
  norm_num

/-- Exact derivative `-1 / 4000` of `exp2Conductivity` for `200 < T`. -/
theorem deriv_exp2Conductivity_of_gt {T : ℝ} (hT : 200 < T) :
    deriv exp2Conductivity T = -1 / 4000 := by
  rw [exp2Conductivity_def, (hasDerivAt_piecewiseLinearCond_of_gt 0
    (by norm_num : (200 : ℝ) < 1000) (3 / 2) (7 / 10) (1 / 2) hT).deriv]
  norm_num

/-- `exp2Conductivity` is not differentiable at the kink temperature `T = 200`. -/
theorem not_differentiableAt_exp2Conductivity_200 : ¬ DifferentiableAt ℝ exp2Conductivity 200 := by
  intro hd
  have h1 : HasDerivWithinAt exp2Conductivity (-1 / 250) (Set.Iic 200) 200 := by
    refine (((hasDerivAt_id' (200 : ℝ)).const_mul (-1 / 250 : ℝ)).const_add
      (3 / 2 : ℝ)).congr_deriv (by norm_num) |>.hasDerivWithinAt.congr (fun s hs ↦ ?_)
      (by rw [exp2Conductivity_spec.2.1]; norm_num)
    rw [exp2Conductivity_def, piecewiseLinearCond_def]
    split_ifs with h
    · ring
    · exact absurd hs h
  have h2 : HasDerivWithinAt exp2Conductivity (-1 / 4000) (Set.Ici 200) 200 := by
    refine ((((hasDerivAt_id' (200 : ℝ)).sub_const 200).const_mul (-1 / 4000 : ℝ)).const_add
      (7 / 10 : ℝ)).congr_deriv (by norm_num) |>.hasDerivWithinAt.congr (fun s hs ↦ ?_)
      (by simp [exp2Conductivity_spec.2.1])
    rcases eq_or_lt_of_le hs with rfl | hgt
    · rw [exp2Conductivity_spec.2.1]; ring
    · rw [exp2Conductivity_def, piecewiseLinearCond_def]
      split_ifs with h
      · exact absurd hgt h.not_gt
      · ring
  have heq1 := (uniqueDiffWithinAt_Iic (200 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt h1
  have heq2 := (uniqueDiffWithinAt_Ici (200 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt h2
  linarith

private lemma deriv_exp2Conductivity_eq (T : ℝ) :
    deriv exp2Conductivity T =
      if T < 200 then -1 / 250 else if 200 < T then -1 / 4000 else 0 := by
  rcases lt_trichotomy T 200 with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, deriv_exp2Conductivity_of_lt hlt]
  · simp [deriv_zero_of_not_differentiableAt not_differentiableAt_exp2Conductivity_200]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd hgt h.not_gt,
      ite_eq_left_iff.mpr fun h ↦ absurd hgt h, deriv_exp2Conductivity_of_gt hgt]

private lemma hasDerivAt_exp2Conductivity_of_ne {z : ℝ} (hz : z ≠ 200) :
    HasDerivAt exp2Conductivity (deriv exp2Conductivity z) z := by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · rw [deriv_exp2Conductivity_of_lt hlt, exp2Conductivity_def]
    exact (hasDerivAt_piecewiseLinearCond_of_lt (by norm_num : (0 : ℝ) < 200) 1000
      (3 / 2) (7 / 10) (1 / 2) hlt).congr_deriv (by norm_num)
  · rw [deriv_exp2Conductivity_of_gt hgt, exp2Conductivity_def]
    exact (hasDerivAt_piecewiseLinearCond_of_gt 0 (by norm_num : (200 : ℝ) < 1000)
      (3 / 2) (7 / 10) (1 / 2) hgt).congr_deriv (by norm_num)

private lemma measurable_deriv_exp2Conductivity : Measurable (deriv exp2Conductivity) := by
  rw [show deriv exp2Conductivity =
      fun T : ℝ ↦ if T < 200 then -1 / 250 else if 200 < T then -1 / 4000 else 0 from
      funext deriv_exp2Conductivity_eq]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma abs_deriv_exp2Conductivity_le (z : ℝ) :
    |deriv exp2Conductivity z| ≤ (1 / 250 : ℝ) := by
  rw [deriv_exp2Conductivity_eq]
  split_ifs <;> norm_num

/-- **Combined convection and Stefan–Boltzmann radiation boundary heat flux**
`g_N(T) = h_c (T_a - T) + h_r (T_a^4 - T^4)`. -/
def radiationConvectionFlux (hc hr Ta T : ℝ) : ℝ := hc * (Ta - T) + hr * (Ta ^ 4 - T ^ 4)

/-- Definitional unfolding of `radiationConvectionFlux`. -/
theorem radiationConvectionFlux_def (hc hr Ta : ℝ) :
    radiationConvectionFlux hc hr Ta = fun T ↦ hc * (Ta - T) + hr * (Ta ^ 4 - T ^ 4) := by rfl

/-- Pointwise evaluation of `radiationConvectionFlux`. -/
@[simp, grind =] theorem radiationConvectionFlux_apply (hc hr Ta T : ℝ) :
    radiationConvectionFlux hc hr Ta T = hc * (Ta - T) + hr * (Ta ^ 4 - T ^ 4) := by rfl

/-- Smoothness (`C^∞`) of `radiationConvectionFlux hc hr Ta`. -/
theorem contDiff_radiationConvectionFlux (hc hr Ta : ℝ) :
    ContDiff ℝ ⊤ (radiationConvectionFlux hc hr Ta) := by
  rw [radiationConvectionFlux_def]
  exact (contDiff_const.mul (contDiff_const.sub contDiff_id)).add
    (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 4)))

/-- Exact derivative `-hc - 4 * hr * T ^ 3` of `radiationConvectionFlux hc hr Ta` at `T`. -/
theorem hasDerivAt_radiationConvectionFlux (hc hr Ta T : ℝ) :
    HasDerivAt (radiationConvectionFlux hc hr Ta) (-hc - 4 * hr * T ^ 3) T := by
  rw [radiationConvectionFlux_def]
  exact (((hasDerivAt_const T Ta).sub (hasDerivAt_id' T)).const_mul hc |>.fun_add
    (((hasDerivAt_const T (Ta ^ 4)).sub (hasDerivAt_pow 4 T)).const_mul hr)).congr_deriv
    (by norm_num; ring)

/-- Exact derivative `-hc - 4 * hr * T ^ 3` of `radiationConvectionFlux hc hr Ta` at `T`. -/
@[simp] theorem deriv_radiationConvectionFlux (hc hr Ta T : ℝ) :
    deriv (radiationConvectionFlux hc hr Ta) T = -hc - 4 * hr * T ^ 3 :=
  (hasDerivAt_radiationConvectionFlux hc hr Ta T).deriv

/-- Thermal equilibrium property: `radiationConvectionFlux hc hr Ta Ta = 0`. -/
theorem radiationConvectionFlux_self (hc hr Ta : ℝ) :
    radiationConvectionFlux hc hr Ta Ta = 0 := by simp

/-- Strict monotonicity (decreasing flux with temperature) on `[0, ∞)`. -/
theorem strictAntiOn_radiationConvectionFlux {hc hr : ℝ} (hhc : 0 < hc) (hhr : 0 ≤ hr) (Ta : ℝ) :
    StrictAntiOn (radiationConvectionFlux hc hr Ta) (Set.Ici 0) := fun T₁ hT₁ _ _ hlt ↦ by
  simp only [radiationConvectionFlux_apply]; nlinarith [pow_le_pow_left₀ hT₁ hlt.le 4]

/-- **Positive semidefiniteness of `- B(u)` for convection–radiation boundary conditions**. -/
theorem neg_globalNeumannTangentMatrix_radiationConvectionFlux_posSemidef
    {I : Type*} [Fintype I] {d : ℕ} {σ : Measure (EuclideanSpace ℝ (Fin d))}
    {hc hr : ℝ} (hhc : 0 ≤ hc) (hhr : 0 ≤ hr) (Ta : ℝ)
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {u : I → ℝ} (hT : ∀ᵐ x ∂σ, 0 ≤ galerkinFun φ u x)
    (hint : ∀ i k : I, Integrable
      (fun x ↦ deriv (radiationConvectionFlux hc hr Ta) (galerkinFun φ u x) * φ i x * φ k x) σ) :
    (- globalNeumannTangentMatrix σ (deriv (radiationConvectionFlux hc hr Ta)) φ u).PosSemidef := by
  refine ⟨(Matrix.conjTranspose_eq_transpose_of_trivial _).trans
    (globalNeumannTangentMatrix_isSymm σ _ φ u).neg, fun w ↦ ?_⟩
  simp only [Finsupp.sum, star_trivial, Matrix.neg_apply, globalNeumannTangentMatrix_apply]
  have hpull (i : I) : (∑ k ∈ w.support, w i * (-(∫ x, deriv (radiationConvectionFlux hc hr Ta)
      (galerkinFun φ u x) * φ i x * φ k x ∂σ)) * w k) = ∫ x, ∑ k ∈ w.support, (-(w i * w k)) *
      (deriv (radiationConvectionFlux hc hr Ta) (galerkinFun φ u x) * φ i x * φ k x) ∂σ := by
    rw [integral_finsetSum w.support fun k _ ↦ (hint i k).const_mul (-(w i * w k))]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul]; ring
  simp_rw [hpull]
  rw [← integral_finsetSum w.support fun i _ ↦
    integrable_finsetSum w.support fun k _ ↦ (hint i k).const_mul (-(w i * w k))]
  refine integral_nonneg_of_ae (hT.mono fun x hx ↦ ?_)
  have hfact : (∑ i ∈ w.support, ∑ k ∈ w.support, -(w i * w k) *
      (deriv (radiationConvectionFlux hc hr Ta) (galerkinFun φ u x) * φ i x * φ k x)) =
      (hc + 4 * hr * (galerkinFun φ u x) ^ 3) * (∑ i ∈ w.support, w i * φ i x) ^ 2 := by
    rw [deriv_radiationConvectionFlux, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  dsimp only; rw [hfact]
  exact mul_nonneg (add_nonneg hhc (mul_nonneg (by linarith) (pow_nonneg hx 3))) (sq_nonneg _)

/-! ### 2. Lipschitz and Piecewise-`C¹` Implicit Euler Newton Jacobian -/

section LipschitzJacobian

private lemma hasFDerivAt_integral_comp_galerkinFun_of_lipschitz
    {I : Type*} [Fintype I] {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (hμ : μ Set.univ ≠ ⊤) {Lq : NNReal} {q : ℝ → ℝ} (hq : LipschitzWith Lq q)
    {q' : ℝ → ℝ} {Mq' : ℝ} (hq'_bdd : ∀ z : ℝ, |q' z| ≤ Mq') {φ : I → X → ℝ}
    (hφ_meas : ∀ l : I, AEStronglyMeasurable (φ l) μ)
    {M_φ : ℝ} (hφ_bdd : ∀ l : I, ∀ᵐ x ∂μ, |φ l x| ≤ M_φ)
    {W : X → ℝ} (hW_meas : AEStronglyMeasurable W μ) {M_W : ℝ} (hW_bdd : ∀ᵐ x ∂μ, |W x| ≤ M_W)
    (u : I → ℝ) (hq'_meas : AEStronglyMeasurable (fun x ↦ q' (galerkinFun φ u x)) μ)
    (hq_ae : ∀ᵐ x ∂μ, W x = 0 ∨ HasDerivAt q (q' (galerkinFun φ u x)) (galerkinFun φ u x)) :
    (∀ k : I, Integrable (fun x ↦ q' (galerkinFun φ u x) * φ k x * W x) μ) ∧
      HasFDerivAt (fun w ↦ ∫ x, q (galerkinFun φ w x) * W x ∂μ) (∑ k : I,
        (∫ x, q' (galerkinFun φ u x) * φ k x * W x ∂μ) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) k) u := by
  classical
  have hfin : IsFiniteMeasure μ := ⟨hμ.lt_top⟩
  let Mφ : ℝ := max M_φ 0; let MW : ℝ := max M_W 0; let Cq' : ℝ := max Mq' 0
  have hae : ∀ᵐ x ∂μ, (∀ l : I, |φ l x| ≤ Mφ) ∧ |W x| ≤ MW :=
    (ae_all_iff.mpr fun l ↦ (hφ_bdd l).mono fun _ hx ↦ hx.trans (le_max_left M_φ 0)).and
      (hW_bdd.mono fun _ hx ↦ hx.trans (le_max_left M_W 0))
  let pr (k : I) : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k
  let L : X → (I → ℝ) →L[ℝ] ℝ := fun x ↦ ∑ l : I, φ l x • pr l
  have hL_apply (x w) : L x w = galerkinFun φ w x := by
    simp [L, pr, sum_apply, galerkinFun_apply, mul_comm]
  have hL_norm (x) (hx : ∀ l : I, |φ l x| ≤ Mφ) : ‖L x‖ ≤ (Fintype.card I : ℝ) * Mφ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      rw [Real.norm_eq_abs, hL_apply, galerkinFun_apply]
      calc |∑ l : I, v l * φ l x| ≤ ∑ l : I, |v l * φ l x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : I, ‖v‖ * Mφ := Finset.sum_le_sum fun l _ ↦ by
          rw [abs_mul]; exact mul_le_mul ((norm_le_pi_norm v l).trans_eq' (Real.norm_eq_abs _))
            (hx l) (abs_nonneg _) (norm_nonneg _)
        _ = (Fintype.card I : ℝ) * Mφ * ‖v‖ := by simp [Finset.sum_const, mul_comm, mul_assoc]
  have hdiff_le (x) (hx : ∀ l : I, |φ l x| ≤ Mφ) (v₁ v₂ : I → ℝ) :
      |galerkinFun φ v₁ x - galerkinFun φ v₂ x| ≤ (Fintype.card I : ℝ) * Mφ * ‖v₁ - v₂‖ := by
    rw [← hL_apply, ← hL_apply, ← map_sub, ← Real.norm_eq_abs]
    exact ((L x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hL_norm x hx) (norm_nonneg _))
  have hgal_meas (w : I → ℝ) : AEStronglyMeasurable (galerkinFun φ w) μ := by
    rw [galerkinFun_def]
    exact Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦ (hφ_meas l).const_mul (w l)
  have hF_int (w : I → ℝ) : Integrable (fun x ↦ q (galerkinFun φ w x) * W x) μ :=
    (integrable_const (((Lq : ℝ) * ((Fintype.card I : ℝ) * Mφ * ‖w‖) + |q 0|) * MW)).mono'
      ((hq.continuous.comp_aestronglyMeasurable (hgal_meas w)).mul hW_meas)
      (hae.mono fun x ⟨hxφ, hxW⟩ ↦ by
        have h1 := hq.dist_le_mul (galerkinFun φ w x) 0
        rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
        have hq0 : |q (galerkinFun φ w x)| ≤ (Lq : ℝ) * |galerkinFun φ w x| + |q 0| :=
          (abs_add_le (q (galerkinFun φ w x) - q 0) (q 0)).trans' (by rw [sub_add_cancel]) |>.trans
            (add_le_add_left h1 _)
        have hg : |galerkinFun φ w x| ≤ (Fintype.card I : ℝ) * Mφ * ‖w‖ := by
          simpa [galerkinFun_zero, sub_zero] using hdiff_le x hxφ w 0
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hq0.trans (add_le_add_left (mul_le_mul_of_nonneg_left hg Lq.coe_nonneg)
          |q 0|)) hxW (abs_nonneg _) (by positivity))
  have hint (k : I) : Integrable (fun x ↦ q' (galerkinFun φ u x) * φ k x * W x) μ :=
    (integrable_const (Cq' * Mφ * MW)).mono' ((hq'_meas.mul (hφ_meas k)).mul hW_meas)
      (hae.mono fun x ⟨hxφ, hxW⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul ((hq'_bdd _).trans (le_max_left _ 0)) (hxφ k)
          (abs_nonneg _) (le_max_right _ _)) hxW (abs_nonneg _) (by positivity))
  refine ⟨hint, hasFDerivAt_iff_tendsto.mpr ?_⟩
  let D : (I → ℝ) →L[ℝ] ℝ := ∑ k : I, (∫ x, q' (galerkinFun φ u x) * φ k x * W x ∂μ) • pr k
  have hD_apply (v : I → ℝ) : D v = ∫ x, q' (galerkinFun φ u x) * galerkinFun φ v x * W x ∂μ := by
    have hsum : (∑ k : I, v k * ∫ x, q' (galerkinFun φ u x) * φ k x * W x ∂μ) =
        ∑ k : I, ∫ x, v k * (q' (galerkinFun φ u x) * φ k x * W x) ∂μ :=
      Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
    simp only [D, pr, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm _ (v _)]
    rw [hsum, ← integral_finsetSum Finset.univ fun k _ ↦ (hint k).const_mul (v k)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [galerkinFun_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  let E : (I → ℝ) → X → ℝ := fun w x ↦ ‖w - u‖⁻¹ * |q (galerkinFun φ w x) - q (galerkinFun φ u x) -
    q' (galerkinFun φ u x) * (galerkinFun φ w x - galerkinFun φ u x)| * |W x|
  let B : ℝ := ((Lq : ℝ) + Cq') * ((Fintype.card I : ℝ) * Mφ) * MW
  have hE_tend : Filter.Tendsto (fun w ↦ ∫ x, E w x ∂μ) (𝓝 u) (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F := E) (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ B)
      (Filter.Eventually.of_forall fun w ↦ by
        have hm : AEStronglyMeasurable (fun x ↦ q (galerkinFun φ w x) - q (galerkinFun φ u x) -
            q' (galerkinFun φ u x) * (galerkinFun φ w x - galerkinFun φ u x)) μ :=
          ((hq.continuous.comp_aestronglyMeasurable (hgal_meas w)).sub
            (hq.continuous.comp_aestronglyMeasurable (hgal_meas u))).sub
            (hq'_meas.mul ((hgal_meas w).sub (hgal_meas u)))
        exact ((hm.norm.const_mul ‖w - u‖⁻¹).mul hW_meas.norm).congr
          (Filter.Eventually.of_forall fun x ↦ by
            dsimp only [E, Pi.mul_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs]))
      (Filter.Eventually.of_forall fun w ↦ hae.mono fun x ⟨hxφ, hxW⟩ ↦ by
        have hqsub : |q (galerkinFun φ w x) - q (galerkinFun φ u x)| ≤
            (Lq : ℝ) * |galerkinFun φ w x - galerkinFun φ u x| := by
          simpa only [Real.dist_eq] using hq.dist_le_mul (galerkinFun φ w x) (galerkinFun φ u x)
        have htri : |q (galerkinFun φ w x) - q (galerkinFun φ u x) -
            q' (galerkinFun φ u x) * (galerkinFun φ w x - galerkinFun φ u x)| ≤
            ((Lq : ℝ) + Cq') * ((Fintype.card I : ℝ) * Mφ) * ‖w - u‖ := by
          have hlin : |q' (galerkinFun φ u x) * (galerkinFun φ w x - galerkinFun φ u x)| ≤
              Cq' * |galerkinFun φ w x - galerkinFun φ u x| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((hq'_bdd _).trans (le_max_left _ 0))
              (abs_nonneg _)
          exact (abs_sub _ _).trans <| (add_le_add hqsub hlin).trans <| by
            rw [← add_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hdiff_le x hxφ w u)
              (by positivity)
        have hEnn : 0 ≤ E w x :=
          mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (abs_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg hEnn]
        have h1 : E w x ≤ (((Lq : ℝ) + Cq') * ((Fintype.card I : ℝ) * Mφ)) * (‖w - u‖⁻¹ * ‖w - u‖) *
            MW := (mul_le_mul (mul_le_mul_of_nonneg_left htri (by positivity)) hxW (abs_nonneg _)
              (by positivity)).trans_eq (by ring)
        have hinv : ‖w - u‖⁻¹ * ‖w - u‖ ≤ 1 := by
          by_cases hw : ‖w - u‖ = 0 <;> simp [hw]
        exact h1.trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv
          (by positivity)) (le_max_right _ _)).trans_eq (by ring))
      (integrable_const B) ((hq_ae.and hae).mono fun x ⟨hqx, hxφ, hxW⟩ ↦ by
        rcases hqx with hW0 | hqd
        · simp only [E, hW0, abs_zero, mul_zero]; exact tendsto_const_nhds
        · let r : ℝ → ℝ := fun z ↦ ‖z - galerkinFun φ u x‖⁻¹ *
            ‖q z - q (galerkinFun φ u x) - (z - galerkinFun φ u x) • q' (galerkinFun φ u x)‖
          have hr : Filter.Tendsto (fun w ↦ r (galerkinFun φ w x) *
              ((Fintype.card I : ℝ) * Mφ * MW)) (𝓝 u) (𝓝 0) := by
            have h1 := (hasDerivAt_iff_tendsto.mp hqd).comp
              ((L x).continuous.congr fun w ↦ hL_apply x w).continuousAt
            simpa only [zero_mul, Function.comp_def] using
              h1.mul_const ((Fintype.card I : ℝ) * Mφ * MW)
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
            (fun w ↦ mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (abs_nonneg _))
            fun w ↦ ?_
          by_cases hg : galerkinFun φ w x = galerkinFun φ u x
          · simp only [E, hg, sub_self, mul_zero, abs_zero, zero_mul]
            exact mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) (by positivity)
          · have hwu_pos : 0 < ‖w - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hg (by rw [h]))
            have hg_ne : |galerkinFun φ w x - galerkinFun φ u x| ≠ 0 :=
              abs_ne_zero.mpr (sub_ne_zero.mpr hg)
            have hfrac : ‖w - u‖⁻¹ * |galerkinFun φ w x - galerkinFun φ u x| * |W x| ≤
                (Fintype.card I : ℝ) * Mφ * MW :=
              (mul_le_mul (mul_le_mul_of_nonneg_left (hdiff_le x hxφ w u) (by positivity)) hxW
                (abs_nonneg _) (by positivity)).trans_eq <| by
                  rw [mul_assoc ‖w - u‖⁻¹]; field_simp [hwu_pos.ne']
            rw [show E w x = r (galerkinFun φ w x) * (‖w - u‖⁻¹ *
                |galerkinFun φ w x - galerkinFun φ u x| * |W x|) by
              simp only [E, r, Real.norm_eq_abs, smul_eq_mul, mul_comm _ (q' _)]
              field_simp [hg_ne, hwu_pos.ne']]
            exact mul_le_mul_of_nonneg_left hfrac (mul_nonneg (by positivity) (norm_nonneg _)))
  have hD_int (v : I → ℝ) :
      Integrable (fun x ↦ q' (galerkinFun φ u x) * galerkinFun φ v x * W x) μ := by
    have : (fun x ↦ q' (galerkinFun φ u x) * galerkinFun φ v x * W x) = fun x ↦
        ∑ k : I, v k * (q' (galerkinFun φ u x) * φ k x * W x) := by
      ext x; simp only [galerkinFun_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [this]; exact integrable_finsetSum Finset.univ fun k _ ↦ (hint k).const_mul _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE_tend
    (fun _ ↦ by positivity) fun w ↦ ?_
  have hrew : (∫ x, q (galerkinFun φ w x) * W x ∂μ) - (∫ x, q (galerkinFun φ u x) * W x ∂μ) -
      D (w - u) = ∫ x, (q (galerkinFun φ w x) - q (galerkinFun φ u x) -
        q' (galerkinFun φ u x) * (galerkinFun φ w x - galerkinFun φ u x)) * W x ∂μ := by
    rw [hD_apply (w - u), ← integral_sub (hF_int w) (hF_int u)]
    change (∫ a, ((fun x ↦ q (galerkinFun φ w x) * W x) -
        fun x ↦ q (galerkinFun φ u x) * W x) a ∂μ) -
      ∫ x, q' (galerkinFun φ u x) * galerkinFun φ (w - u) x * W x ∂μ = _
    rw [← integral_sub ((hF_int w).sub (hF_int u)) (hD_int (w - u))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [show galerkinFun φ (w - u) x = galerkinFun φ w x - galerkinFun φ u x by
      simp [galerkinFun_apply, sub_mul, Finset.sum_sub_distrib]]; ring
  rw [hrew]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans_eq ?_
  rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [E, Real.norm_eq_abs, mul_assoc]

private lemma ae_gradient_eq_zero_of_eq_on_open {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 1 f U) (α : ℝ) :
    ∀ᵐ x ∂volume.restrict U, f x = α → gradient f x = 0 := by
  cases d with
  | zero => exact Filter.Eventually.of_forall fun x _ ↦ Subsingleton.elim _ 0
  | succ n =>
    classical
    rw [ae_restrict_iff' hU.measurableSet]
    have hgrad_cont : ContinuousOn (gradient f) U := by
      have hfd := hf.continuousOn_fderiv_of_isOpen hU le_rfl
      rw [show gradient f = (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm ∘
          fun x r ↦ fderiv ℝ f x (EuclideanSpace.single r 1) by
        ext x r; exact gradient_eucl_apply f x r]
      exact (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp_continuousOn
        (continuousOn_pi.mpr fun r ↦ hfd.clm_apply continuousOn_const)
    let S : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      fun r ↦ {x ∈ U | f x = α ∧ gradient f x r ≠ 0}
    have hS_meas (r : Fin (n + 1)) : MeasurableSet (S r) := by
      have hm1 := hf.continuousOn.measurable_piecewise (g := 0) continuousOn_const hU.measurableSet
      have hm2 := ((continuous_apply r).comp_continuousOn ((EuclideanSpace.equiv (Fin (n + 1))
        ℝ).continuous.comp_continuousOn hgrad_cont)).measurable_piecewise (g := 0)
        continuousOn_const hU.measurableSet
      rw [show S r = U ∩ ((U.piecewise f 0) ⁻¹' {α}) ∩
          ((U.piecewise (fun x ↦ gradient f x r) 0) ⁻¹' {0}ᶜ) by
        ext x; simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_compl_iff]
        exact ⟨fun ⟨hxU, hxα, hxr⟩ ↦ ⟨⟨hxU, by simpa [Set.piecewise_eq_of_mem U f 0 hxU]⟩,
          by simpa [Set.piecewise_eq_of_mem U (fun x ↦ gradient f x r) 0 hxU]⟩,
          fun ⟨⟨hxU, hxα⟩, hxr⟩ ↦ ⟨hxU, by simpa [Set.piecewise_eq_of_mem U f 0 hxU] using hxα,
            by simpa [Set.piecewise_eq_of_mem U (fun x ↦ gradient f x r) 0 hxU] using hxr⟩⟩]
      exact (hU.measurableSet.inter (hm1 (MeasurableSet.singleton α))).inter
        (hm2 (MeasurableSet.singleton 0).compl)
    have hsub : {x : EuclideanSpace ℝ (Fin (n + 1)) | ¬ (x ∈ U → f x = α → gradient f x = 0)} ⊆
        ⋃ r : Fin (n + 1), S r := fun x hx ↦ by
      rw [Set.mem_ofPred_eq, not_imp, not_imp] at hx
      by_contra hmem; apply hx.2.2; ext r; by_contra hr
      exact hmem (Set.mem_iUnion.mpr ⟨r, hx.1, hx.2.1, hr⟩)
    have hnull (r : Fin (n + 1)) : volume (S r) = 0 := by
      let e1 := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm
      let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) r
      let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ (Fin n → ℝ) × ℝ :=
        (e1.trans e2).trans MeasurableEquiv.prodComm
      have he_mp : MeasurePreserving e volume ((volume : Measure (Fin n → ℝ)).prod volume) :=
        Measure.measurePreserving_swap.comp ((MeasureTheory.volume_preserving_piFinSuccAbove
          (fun _ ↦ ℝ) r).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _))
      let T : Set ((Fin n → ℝ) × ℝ) := e.symm ⁻¹' (S r)
      rw [show volume (S r) = ((volume : Measure (Fin n → ℝ)).prod volume) T by
          simpa using (he_mp.symm.measure_preimage (hS_meas r).nullMeasurableSet).symm,
        Measure.measure_prod_null ((hS_meas r).preimage e.symm.measurable)]
      refine Filter.Eventually.of_forall fun y ↦ ?_
      let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ e.symm (y, t)
      have hγ_form (t : ℝ) : γ t = γ 0 + t • EuclideanSpace.single r 1 := by
        ext j
        change e1.symm (e2.symm (t, y)) j = e1.symm (e2.symm (0, y)) j +
          t * Pi.single (M := fun _ ↦ ℝ) r 1 j
        have he1 : ∀ v : Fin (n + 1) → ℝ, e1.symm v j = v j := fun _ ↦ rfl
        have he2 : ∀ s : ℝ, e2.symm (s, y) = r.insertNth s y := fun _ ↦ rfl
        rw [he1, he1, he2, he2]
        by_cases hj : j = r
        · subst hj; simp
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simp [Fin.succAbove_ne]
      have hγ_deriv (t : ℝ) : HasDerivAt γ (EuclideanSpace.single r 1) t := by
        rw [show γ = fun s ↦ γ 0 + s • EuclideanSpace.single r 1 from funext hγ_form]
        simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single r 1)).const_add (γ 0)
      let A : Set ℝ := Prod.mk y ⁻¹' T
      have hA_iso : ∀ t ∈ A, ∃ δ > 0, ∀ s ∈ A, dist s t < δ → s = t := fun t ht ↦ by
        obtain ⟨htU, hft, hgt⟩ := ht
        have hder : HasDerivAt (f ∘ γ) (gradient f (γ t) r) t := by
          rw [gradient_eucl_apply]
          exact (((hf.differentiableOn one_ne_zero) (γ t) htU).differentiableAt
            (hU.mem_nhds htU)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
        have hne : ∀ᶠ s in 𝓝[≠] t, slope (f ∘ γ) t s ≠ 0 :=
          (hasDerivAt_iff_tendsto_slope.mp hder) (isOpen_ne.mem_nhds hgt)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
        obtain ⟨δ, hδ, hball⟩ := hne
        refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
        by_contra hst
        exact hball hdist hst (by
          rw [slope_def_module, Function.comp_apply, Function.comp_apply, hs.2.1, hft,
            sub_self, smul_zero])
      have hA_count : A.Countable := by
        choose δ hδ_pos hδ_iso using fun t : A ↦ hA_iso t.1 t.2
        choose q₁ hq₁ using fun t : A ↦ exists_rat_btwn (sub_lt_self t.1 (hδ_pos t))
        choose q₂ hq₂ using fun t : A ↦ exists_rat_btwn (lt_add_of_pos_right t.1 (hδ_pos t))
        have hinj : Function.Injective (fun t : A ↦ (q₁ t, q₂ t)) := fun t₁ t₂ heq ↦ by
          have h1 := Prod.ext_iff.mp heq
          have h11 : (q₁ t₁ : ℝ) = q₁ t₂ := by exact_mod_cast h1.1
          have h12 : (q₂ t₁ : ℝ) = q₂ t₂ := by exact_mod_cast h1.2
          exact Subtype.ext (hδ_iso t₁ t₂.1 t₂.2 (Real.dist_eq t₂.1 t₁.1 ▸ abs_lt.mpr
            ⟨by linarith [(hq₁ t₁).1, (hq₁ t₂).2, h11],
             by linarith [(hq₂ t₁).2, (hq₂ t₂).1, h12]⟩)).symm
        exact hinj.countable
      exact hA_count.measure_zero _
    rw [ae_iff]; exact measure_mono_null hsub (measure_iUnion_null hnull)

private lemma hasFDerivAt_sum_matrix_mulVec_sub_ht {I : Type*} [Fintype I]
    {A : (I → ℝ) → Matrix I I ℝ} {T : I → I → I → ℝ} {u v : I → ℝ} {i : I}
    (hA : ∀ j : I, HasFDerivAt (fun w ↦ A w i j) (∑ k : I,
      T i j k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) k) u) :
    HasFDerivAt (fun w ↦ ∑ j : I, A w i j * (w j - v j))
      (∑ k : I, ((∑ j : I, T i j k * (u j - v j)) + A u i k) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) k) u := by
  let pr (k : I) : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k
  have hterm (j : I) : HasFDerivAt (fun w ↦ A w i j * (w j - v j))
      (A u i j • pr j + (u j - v j) • ∑ k : I, T i j k • pr k) u := by
    convert (hA j).fun_mul ((pr j).hasFDerivAt.sub_const (v j)) using 1 <;> simp [pr]
  rw [show (∑ k : I, ((∑ j : I, T i j k * (u j - v j)) + A u i k) • pr k) =
    ∑ j : I, (A u i j • pr j + (u j - v j) • ∑ k : I, T i j k • pr k) by
    ext w; simp only [pr, FunLike.coe_sum, Finset.sum_apply, add_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Finset.sum_add_distrib, Finset.mul_sum, add_mul, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j k ↦ (u j - v j) * (T i j k * w k)), add_comm]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j

private lemma hasFDerivAt_implicitEulerResidual_of_cond_term {I : Type*} [Fintype I] {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤)
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_meas : ∀ l : I, AEStronglyMeasurable (φ l) (volume.restrict Ω))
    (hφ_bdd : ∃ M_φ : ℝ, ∀ l : I, ∀ x ∈ Ω, |φ l x| ≤ M_φ)
    {σ : Measure (EuclideanSpace ℝ (Fin d))} (hσ : σ Set.univ ≠ ⊤)
    (hφ_σ_meas : ∀ l : I, AEStronglyMeasurable (φ l) σ)
    (hφ_σ_bdd : ∃ M_b : ℝ, ∀ l : I, ∀ᵐ x ∂σ, |φ l x| ≤ M_b)
    {m : ℝ → ℝ} (hm : ContDiff ℝ 1 m) {c c' : ℝ → ℝ} {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (f_next : EuclideanSpace ℝ (Fin d) → ℝ) {gN : ℝ → ℝ} (hgN : ContDiff ℝ 1 gN)
    (dt : ℝ) (u_prev u : I → ℝ)
    (hc_int : ∀ i j k : I, IntegrableOn (fun x ↦ c' (galerkinFun φ u x) *
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ i) x) (gradient (φ j) x) * φ k x) Ω)
    (hc_der : ∀ i : I, HasFDerivAt (fun w ↦ ∑ j : I, nonlinearConductivityMatrix Ω c φ w i j * w j)
      (∑ k : I, (contractMode2 (globalConductivityTensor Ω c' φ u) u i k +
        nonlinearConductivityMatrix Ω c φ u i k) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) k) u) :
    HasFDerivAt (implicitEulerResidual Ω σ m c a f_next gN φ dt u_prev)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin
        (contractMode2 (globalMassTensor Ω (deriv m) φ u) (u - u_prev) +
          nonlinearMassMatrix Ω m φ u +
          dt • (contractMode2 (globalStiffnessTensor Ω c' (deriv a) φ u) u +
            nonlinearStiffnessMatrix Ω c a φ u) -
          dt • globalNeumannTangentMatrix σ (deriv gN) φ u))) u := by
  classical
  have ⟨M_φ, hM_φ⟩ := hφ_bdd
  let R : ℝ := ∑ l : I, |u l| * max M_φ 0
  have hgal_mem : ∀ x ∈ Ω, galerkinFun φ u x ∈ Set.Icc (-R) R := fun x hx ↦ by
    rw [Set.mem_Icc, ← abs_le, galerkinFun_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_congr rfl fun _ _ ↦
      abs_mul _ _).trans_le <| Finset.sum_le_sum fun l _ ↦
        mul_le_mul_of_nonneg_left ((hM_φ l x hx).trans (le_max_left M_φ 0)) (abs_nonneg _)
  have ha_cont : Continuous (deriv a) := ha.continuous_deriv le_rfl
  obtain ⟨Ma, hMa⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image
    (continuous_abs.comp ha_cont).continuousOn
  have hgal_meas : AEStronglyMeasurable (galerkinFun φ u) (volume.restrict Ω) := by
    rw [galerkinFun_def]
    exact Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦ (hφ_meas l).const_mul (u l)
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hvol.lt_top⟩
  have ha_int (i j k : I) :
      IntegrableOn (fun x ↦ deriv a (galerkinFun φ u x) * φ i x * φ j x * φ k x) Ω :=
    (integrable_const (max Ma 0 * max M_φ 0 * max M_φ 0 * max M_φ 0)).mono'
      ((((ha_cont.comp_aestronglyMeasurable hgal_meas).mul
        (hφ_meas i)).mul (hφ_meas j)).mul (hφ_meas k))
      (ae_restrict_of_forall_mem hΩ fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (mul_le_mul ((hMa ⟨_, hgal_mem x hx, rfl⟩).trans
          (le_max_left _ 0)) ((hM_φ i x hx).trans (le_max_left _ 0)) (abs_nonneg _)
          (le_max_right _ 0)) ((hM_φ j x hx).trans (le_max_left _ 0)) (abs_nonneg _)
          (mul_nonneg (le_max_right _ 0) (le_max_right _ 0)))
          ((hM_φ k x hx).trans (le_max_left _ 0)) (abs_nonneg _) (by positivity))
  have hstiff_eq (i j k : I) : globalStiffnessTensor Ω c' (deriv a) φ u i j k =
      globalConductivityTensor Ω c' φ u i j k + globalMassTensor Ω (deriv a) φ u i j k := by
    rw [globalStiffnessTensor_apply, integral_add (hc_int i j k) (ha_int i j k),
      ← globalConductivityTensor_apply, ← globalMassTensor_apply]
  have hcomp (i : I) :=
    ((hasFDerivAt_sum_matrix_mulVec_sub_ht (v := u_prev) fun j ↦
        hasFDerivAt_nonlinearMassMatrix hΩ hvol hφ_meas hφ_bdd hm u i j).fun_add
      (((hc_der i).fun_add (hasFDerivAt_sum_matrix_mulVec_sub_ht (v := 0) fun j ↦
        hasFDerivAt_nonlinearMassMatrix hΩ hvol hφ_meas hφ_bdd ha u i j)).const_smul dt)).fun_sub
      ((hasFDerivAt_nonlinearLoadVec Ω hσ f_next hgN hφ_σ_meas hφ_σ_bdd u i).const_smul dt)
  rw [show implicitEulerResidual Ω σ m c a f_next gN φ dt u_prev = fun w i ↦
      (∑ j : I, nonlinearMassMatrix Ω m φ w i j * (w j - u_prev j)) +
        dt • ((∑ j : I, nonlinearConductivityMatrix Ω c φ w i j * w j) +
          ∑ j : I, nonlinearMassMatrix Ω a φ w i j * (w j - 0)) -
        dt • nonlinearLoadVec Ω σ f_next gN φ w i from funext fun w ↦ funext fun i ↦ by
      simp only [implicitEulerResidual_apply, nonlinearStiffnessMatrix_eq_add,
        nonlinearReactionMatrix_eq_nonlinearMassMatrix, Matrix.add_apply, add_mul,
        Finset.sum_add_distrib, sub_zero, smul_eq_mul]]
  convert hasFDerivAt_pi.mpr hcomp using 1; ext v i
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, contractMode2_apply,
    Pi.sub_apply, Pi.zero_apply, sub_zero, smul_eq_mul, ContinuousLinearMap.pi_apply,
    sub_apply, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, hstiff_eq, nonlinearStiffnessMatrix_eq_add,
    nonlinearReactionMatrix_eq_nonlinearMassMatrix, Finset.sum_mul, Finset.mul_sum, add_mul,
    mul_add, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc]
  ring

section LipschitzParametric

variable {I : Type*} [Fintype I] {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
  (hφ_meas : ∀ l : I, AEStronglyMeasurable (φ l) (volume.restrict Ω))
  (hφ_bdd : ∃ M_φ : ℝ, ∀ l : I, ∀ x ∈ Ω, |φ l x| ≤ M_φ)
  (hgrad_meas : ∀ l : I, AEStronglyMeasurable (gradient (φ l)) (volume.restrict Ω))
  (hgrad_bdd : ∃ M_g : ℝ, ∀ l : I, ∀ x ∈ Ω, ‖gradient (φ l) x‖ ≤ M_g)
include hΩ hvol hφ_meas hφ_bdd hgrad_meas hgrad_bdd

private lemma integrableOn_conductivity_tensor (c' : ℝ → ℝ) {Mc' : ℝ}
    (hc'_bdd : ∀ z : ℝ, |c' z| ≤ Mc') (hc'_meas : Measurable c') (u : I → ℝ) (i j k : I) :
    IntegrableOn (fun x ↦ c' (galerkinFun φ u x) *
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ i) x) (gradient (φ j) x) * φ k x) Ω := by
  have ⟨M_φ, hM_φ⟩ := hφ_bdd; have ⟨M_g, hM_g⟩ := hgrad_bdd
  have hgal_meas : AEStronglyMeasurable (galerkinFun φ u) (volume.restrict Ω) := by
    rw [galerkinFun_def]
    exact Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦ (hφ_meas l).const_mul (u l)
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hvol.lt_top⟩
  refine (integrable_const (max Mc' 0 * (max M_g 0 * max M_g 0) * max M_φ 0)).mono'
    ((((hc'_meas.comp_aemeasurable hgal_meas.aemeasurable).aestronglyMeasurable.mul
      (continuous_inner.comp_aestronglyMeasurable ((hgrad_meas i).prodMk (hgrad_meas j)))).mul
      (hφ_meas k)))
    (ae_restrict_of_forall_mem hΩ fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul ((hc'_bdd _).trans (le_max_left _ 0))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul ((hM_g i x hx).trans (le_max_left _ 0))
      ((hM_g j x hx).trans (le_max_left _ 0)) (norm_nonneg _) (le_max_right _ 0)))
    (abs_nonneg _) (le_max_right _ 0)) ((hM_φ k x hx).trans (le_max_left _ 0))
    (abs_nonneg _) (by positivity)

/-- **Fréchet differentiation under the integral sign for `nonlinearConductivityMatrix`** when `c`
is Lipschitz and differentiable with bounded measurable derivative `c'` at a.e.
`galerkinFun φ u x` in `Ω`. -/
theorem hasFDerivAt_nonlinearConductivityMatrix_of_lipschitz {Lc : NNReal} {c : ℝ → ℝ}
    (hc_lip : LipschitzWith Lc c) (c' : ℝ → ℝ) {Mc' : ℝ} (hc'_bdd : ∀ z : ℝ, |c' z| ≤ Mc')
    (hc'_meas : Measurable c') (u : I → ℝ)
    (hc_ae : ∀ᵐ x ∂volume.restrict Ω,
      HasDerivAt c (c' (galerkinFun φ u x)) (galerkinFun φ u x)) (i j : I) :
    HasFDerivAt (fun w ↦ nonlinearConductivityMatrix Ω c φ w i j) (∑ k : I,
      globalConductivityTensor Ω c' φ u i j k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) k) u := by
  have ⟨_, hM_φ⟩ := hφ_bdd; have ⟨M_g, hM_g⟩ := hgrad_bdd
  have hgal_meas : AEStronglyMeasurable (galerkinFun φ u) (volume.restrict Ω) := by
    rw [galerkinFun_def]
    exact Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦ (hφ_meas l).const_mul (u l)
  have hW_ae : ∀ᵐ x ∂volume.restrict Ω, |@inner ℝ (EuclideanSpace ℝ (Fin d)) _
      (gradient (φ j) x) (gradient (φ i) x)| ≤ max M_g 0 * max M_g 0 :=
    ae_restrict_of_forall_mem hΩ fun x hx ↦ (abs_real_inner_le_norm _ _).trans <| mul_le_mul
      ((hM_g j x hx).trans (le_max_left M_g 0)) ((hM_g i x hx).trans (le_max_left M_g 0))
      (norm_nonneg _) (le_max_right M_g 0)
  obtain ⟨_, hd⟩ := hasFDerivAt_integral_comp_galerkinFun_of_lipschitz (by simpa using hvol) hc_lip
    hc'_bdd hφ_meas (fun l ↦ ae_restrict_of_forall_mem hΩ fun x hx ↦ hM_φ l x hx)
    (continuous_inner.comp_aestronglyMeasurable ((hgrad_meas j).prodMk (hgrad_meas i))) hW_ae u
    (hc'_meas.comp_aemeasurable hgal_meas.aemeasurable).aestronglyMeasurable
    (hc_ae.mono fun _ hx ↦ Or.inr hx)
  have hpt (k : I) : (fun x ↦ c' (galerkinFun φ u x) * φ k x *
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ j) x) (gradient (φ i) x)) =
      fun x ↦ c' (galerkinFun φ u x) *
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ i) x) (gradient (φ j) x) * φ k x := by
    ext x; simp only [real_inner_comm (gradient (φ j) x) (gradient (φ i) x)]; ring
  rw [show (fun w ↦ nonlinearConductivityMatrix Ω c φ w i j) = fun w ↦ ∫ x in Ω,
    c (galerkinFun φ w x) * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ j) x)
      (gradient (φ i) x) from funext fun w ↦ nonlinearConductivityMatrix_apply _ _ _ _ _ _]
  simpa only [globalConductivityTensor_apply, hpt] using hd

/-- **Fréchet derivative of the implicit Euler residual** when `c` is Lipschitz and differentiable
with bounded measurable derivative `c'` at a.e. `galerkinFun φ u x` in `Ω` (including crossing
temperature fields). -/
theorem hasFDerivAt_implicitEulerResidual_of_lipschitz_cond
    {σ : Measure (EuclideanSpace ℝ (Fin d))} (hσ : σ Set.univ ≠ ⊤)
    (hφ_σ_meas : ∀ l : I, AEStronglyMeasurable (φ l) σ)
    (hφ_σ_bdd : ∃ M_b : ℝ, ∀ l : I, ∀ᵐ x ∂σ, |φ l x| ≤ M_b)
    {m : ℝ → ℝ} (hm : ContDiff ℝ 1 m) {Lc : NNReal} {c : ℝ → ℝ} (hc_lip : LipschitzWith Lc c)
    (c' : ℝ → ℝ) {Mc' : ℝ} (hc'_bdd : ∀ z : ℝ, |c' z| ≤ Mc') (hc'_meas : Measurable c')
    {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (f_next : EuclideanSpace ℝ (Fin d) → ℝ)
    {gN : ℝ → ℝ} (hgN : ContDiff ℝ 1 gN) (dt : ℝ) (u_prev u : I → ℝ)
    (hc_ae : ∀ᵐ x ∂volume.restrict Ω,
      HasDerivAt c (c' (galerkinFun φ u x)) (galerkinFun φ u x)) :
    HasFDerivAt (implicitEulerResidual Ω σ m c a f_next gN φ dt u_prev)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin
        (contractMode2 (globalMassTensor Ω (deriv m) φ u) (u - u_prev) +
          nonlinearMassMatrix Ω m φ u +
          dt • (contractMode2 (globalStiffnessTensor Ω c' (deriv a) φ u) u +
            nonlinearStiffnessMatrix Ω c a φ u) -
          dt • globalNeumannTangentMatrix σ (deriv gN) φ u))) u := by
  refine hasFDerivAt_implicitEulerResidual_of_cond_term hΩ hvol hφ_meas hφ_bdd hσ hφ_σ_meas
    hφ_σ_bdd hm ha f_next hgN dt u_prev u
    (integrableOn_conductivity_tensor hΩ hvol hφ_meas hφ_bdd hgrad_meas hgrad_bdd c' hc'_bdd
      hc'_meas u)
    fun i ↦ ?_
  have hd := hasFDerivAt_sum_matrix_mulVec_sub_ht (v := 0) fun j ↦
    hasFDerivAt_nonlinearConductivityMatrix_of_lipschitz hΩ hvol hφ_meas hφ_bdd hgrad_meas hgrad_bdd
      hc_lip c' hc'_bdd hc'_meas u hc_ae i j
  simp only [Pi.zero_apply, sub_zero, ← contractMode2_apply] at hd
  exact hd

/-- **Exact Newton Jacobian formula for the implicit Euler residual** when `c` is Lipschitz and
differentiable with bounded measurable derivative `c'` at a.e. `galerkinFun φ u x` in `Ω`. -/
theorem coordJacobian_implicitEulerResidual_of_lipschitz_cond [DecidableEq I]
    {σ : Measure (EuclideanSpace ℝ (Fin d))} (hσ : σ Set.univ ≠ ⊤)
    (hφ_σ_meas : ∀ l : I, AEStronglyMeasurable (φ l) σ)
    (hφ_σ_bdd : ∃ M_b : ℝ, ∀ l : I, ∀ᵐ x ∂σ, |φ l x| ≤ M_b)
    {m : ℝ → ℝ} (hm : ContDiff ℝ 1 m) {Lc : NNReal} {c : ℝ → ℝ} (hc_lip : LipschitzWith Lc c)
    (c' : ℝ → ℝ) {Mc' : ℝ} (hc'_bdd : ∀ z : ℝ, |c' z| ≤ Mc') (hc'_meas : Measurable c')
    {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (f_next : EuclideanSpace ℝ (Fin d) → ℝ)
    {gN : ℝ → ℝ} (hgN : ContDiff ℝ 1 gN) (dt : ℝ) (u_prev u : I → ℝ)
    (hc_ae : ∀ᵐ x ∂volume.restrict Ω,
      HasDerivAt c (c' (galerkinFun φ u x)) (galerkinFun φ u x)) :
    AdjointSensitivity.coordJacobian
        (implicitEulerResidual Ω σ m c a f_next gN φ dt u_prev) u =
      contractMode2 (globalMassTensor Ω (deriv m) φ u) (u - u_prev) +
        nonlinearMassMatrix Ω m φ u +
        dt • (contractMode2 (globalStiffnessTensor Ω c' (deriv a) φ u) u +
          nonlinearStiffnessMatrix Ω c a φ u) -
        dt • globalNeumannTangentMatrix σ (deriv gN) φ u := by
  have hF := hasFDerivAt_implicitEulerResidual_of_lipschitz_cond hΩ hvol hφ_meas hφ_bdd hgrad_meas
    hgrad_bdd hσ hφ_σ_meas hφ_σ_bdd hm hc_lip c' hc'_bdd hc'_meas ha f_next hgN dt u_prev u hc_ae
  ext i k; rw [AdjointSensitivity.coordJacobian_apply_eq_fderiv hF.differentiableAt, hF.fderiv]
  simp [LinearMap.coe_toContinuousLinearMap', Matrix.mulVec_single]

/-- **Unconditional Fréchet derivative of the implicit Euler residual** for a Lipschitz
conductivity `c` that is differentiable outside a countable kink set `S` and any piecewise-`C¹`
basis `φ` on `Ω` (holding for every nodal state `u`, including states hitting `S` on
positive-measure sets, via Stampacchia's level-set lemma). -/
theorem hasFDerivAt_implicitEulerResidual_of_lipschitz_cond_piecewiseC1
    (hφ_pw : ∃ (M : ℕ) (U : Fin M → Set (EuclideanSpace ℝ (Fin d))),
      (∀ e : Fin M, IsOpen (U e)) ∧ (∀ e : Fin M, ∀ l : I, ContDiffOn ℝ 1 (φ l) (U e)) ∧
      volume (Ω \ ⋃ e : Fin M, U e) = 0)
    {σ : Measure (EuclideanSpace ℝ (Fin d))} (hσ : σ Set.univ ≠ ⊤)
    (hφ_σ_meas : ∀ l : I, AEStronglyMeasurable (φ l) σ)
    (hφ_σ_bdd : ∃ M_b : ℝ, ∀ l : I, ∀ᵐ x ∂σ, |φ l x| ≤ M_b)
    {m : ℝ → ℝ} (hm : ContDiff ℝ 1 m) {Lc : NNReal} {c : ℝ → ℝ} (hc_lip : LipschitzWith Lc c)
    (c' : ℝ → ℝ) {Mc' : ℝ} (hc'_bdd : ∀ z : ℝ, |c' z| ≤ Mc') (hc'_meas : Measurable c')
    {S : Set ℝ} (hS : S.Countable) (hc_deriv : ∀ z ∉ S, HasDerivAt c (c' z) z)
    {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (f_next : EuclideanSpace ℝ (Fin d) → ℝ)
    {gN : ℝ → ℝ} (hgN : ContDiff ℝ 1 gN) (dt : ℝ) (u_prev u : I → ℝ) :
    HasFDerivAt (implicitEulerResidual Ω σ m c a f_next gN φ dt u_prev)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin
        (contractMode2 (globalMassTensor Ω (deriv m) φ u) (u - u_prev) +
          nonlinearMassMatrix Ω m φ u +
          dt • (contractMode2 (globalStiffnessTensor Ω c' (deriv a) φ u) u +
            nonlinearStiffnessMatrix Ω c a φ u) -
          dt • globalNeumannTangentMatrix σ (deriv gN) φ u))) u := by
  classical
  have ⟨M_φ, hM_φ⟩ := hφ_bdd; have ⟨M_g, hM_g⟩ := hgrad_bdd
  let Mφ : ℝ := max M_φ 0; let Mg : ℝ := max M_g 0
  have hgal_meas (w : I → ℝ) : AEStronglyMeasurable (galerkinFun φ w) (volume.restrict Ω) := by
    rw [galerkinFun_def]
    exact Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦ (hφ_meas l).const_mul (w l)
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hvol.lt_top⟩
  have hc_int := integrableOn_conductivity_tensor hΩ hvol hφ_meas hφ_bdd hgrad_meas hgrad_bdd
    c' hc'_bdd hc'_meas u
  obtain ⟨M, U, hU_open, hφ_U, hΩ_cov⟩ := hφ_pw
  have hgal_U (e : Fin M) : ContDiffOn ℝ 1 (galerkinFun φ u) (U e) := by
    rw [galerkinFun_def]
    exact ContDiffOn.sum fun l _ ↦ contDiffOn_const.mul (hφ_U e l)
  have hstamp : ∀ᵐ x ∂volume.restrict Ω, (∃ e : Fin M, x ∈ U e) ∧
      (galerkinFun φ u x ∈ S → gradient (galerkinFun φ u) x = 0) := by
    have hcov_ae : ∀ᵐ x ∂volume.restrict Ω, x ∈ ⋃ e : Fin M, U e := by
      rw [ae_restrict_iff' hΩ, ae_iff]
      have : {x | ¬ (x ∈ Ω → x ∈ ⋃ e : Fin M, U e)} = Ω \ ⋃ e : Fin M, U e := by
        ext x; simp [not_imp]
      rw [this]; exact hΩ_cov
    have hnull_e (e : Fin M) :
        volume {x ∈ U e | galerkinFun φ u x ∈ S ∧ gradient (galerkinFun φ u) x ≠ 0} = 0 := by
      have : Countable S := hS.to_subtype
      have hS_null : volume (⋃ α : S,
          {x ∈ U e | galerkinFun φ u x = α.1 ∧ gradient (galerkinFun φ u) x ≠ 0}) = 0 :=
        measure_iUnion_null fun α ↦ by
          have hα := ae_gradient_eq_zero_of_eq_on_open (hU_open e) (hgal_U e) α.1
          rw [ae_restrict_iff' (hU_open e).measurableSet, ae_iff] at hα
          refine measure_mono_null ?_ hα
          rintro x ⟨hxU, hxα, hxg⟩
          rw [Set.mem_ofPred_eq, not_imp, not_imp]
          exact ⟨hxU, hxα, hxg⟩
      refine measure_mono_null ?_ hS_null
      rintro x ⟨hxU, hxS, hxg⟩
      exact Set.mem_iUnion.mpr ⟨(⟨galerkinFun φ u x, hxS⟩ : S), hxU, rfl, hxg⟩
    have hzero : volume (⋃ e : Fin M,
        {x ∈ U e | galerkinFun φ u x ∈ S ∧ gradient (galerkinFun φ u) x ≠ 0}) = 0 :=
      measure_iUnion_null hnull_e
    have hgrad_ae : ∀ᵐ x ∂volume.restrict Ω,
        (∃ e : Fin M, x ∈ U e) → galerkinFun φ u x ∈ S → gradient (galerkinFun φ u) x = 0 := by
      rw [ae_restrict_iff' hΩ, ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hzero
      rw [Set.mem_ofPred_eq, not_imp, not_imp, not_imp] at hx
      rcases hx with ⟨_, ⟨e, hxe⟩, hxS, hxg⟩
      exact Set.mem_iUnion.mpr ⟨e, hxe, hxS, hxg⟩
    exact (hcov_ae.and hgrad_ae).mono fun x ⟨hcov, hg⟩ ↦
      ⟨Set.mem_iUnion.mp hcov, hg (Set.mem_iUnion.mp hcov)⟩
  refine hasFDerivAt_implicitEulerResidual_of_cond_term hΩ hvol hφ_meas hφ_bdd hσ hφ_σ_meas
    hφ_σ_bdd hm ha f_next hgN dt u_prev u hc_int fun i ↦ ?_
  let pr (k : I) : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k
  let W (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ j : I, u j *
    @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ j) x) (gradient (φ i) x)
  have hW_meas : AEStronglyMeasurable W (volume.restrict Ω) :=
    Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      (continuous_inner.comp_aestronglyMeasurable ((hgrad_meas j).prodMk (hgrad_meas i))).const_mul
        (u j)
  have hW_bdd : ∀ᵐ x ∂volume.restrict Ω, |W x| ≤ (∑ j : I, |u j|) * (Mg * Mg) :=
    ae_restrict_of_forall_mem hΩ fun x hx ↦ (Finset.abs_sum_le_sum_abs _ _).trans <| by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul ((hM_g j x hx).trans (le_max_left _ 0)) ((hM_g i x hx).trans (le_max_left _ 0))
          (norm_nonneg _) (le_max_right _ 0))) (abs_nonneg _)
  have hc_ae : ∀ᵐ x ∂volume.restrict Ω,
      W x = 0 ∨ HasDerivAt c (c' (galerkinFun φ u x)) (galerkinFun φ u x) :=
    hstamp.mono fun x ⟨⟨e, hxe⟩, hgrad0⟩ ↦ by
      by_cases hSmem : galerkinFun φ u x ∈ S
      · left
        have hdiff (j : I) : DifferentiableAt ℝ (φ j) x :=
          ((hφ_U e j).differentiableOn one_ne_zero x hxe).differentiableAt
            ((hU_open e).mem_nhds hxe)
        have hgsum : ∑ j : I, u j • gradient (φ j) x = gradient (galerkinFun φ u) x := by
          rw [galerkinFun_def, gradient_eucl_finset_sum Finset.univ fun j _ ↦
            (hdiff j).const_mul (u j)]
          exact Finset.sum_congr rfl fun j _ ↦ (gradient_eucl_smul (u j) (φ j) x).symm
        have hW_eq : W x = @inner ℝ (EuclideanSpace ℝ (Fin d)) _
            (gradient (galerkinFun φ u) x) (gradient (φ i) x) := by
          rw [← hgsum, sum_inner]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left]
        rw [hW_eq, hgrad0 hSmem, inner_zero_left]
      · exact Or.inr (hc_deriv _ hSmem)
  obtain ⟨_, hT1⟩ := hasFDerivAt_integral_comp_galerkinFun_of_lipschitz (by simpa using hvol) hc_lip
    hc'_bdd hφ_meas (fun l ↦ ae_restrict_of_forall_mem hΩ fun x hx ↦ hM_φ l x hx) hW_meas hW_bdd u
    (hc'_meas.comp_aemeasurable (hgal_meas u).aemeasurable).aestronglyMeasurable hc_ae
  have hc_mat_int (w : I → ℝ) (j : I) : IntegrableOn (fun x ↦ c (galerkinFun φ w x) *
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ j) x) (gradient (φ i) x)) Ω := by
    let Mw : ℝ := (∑ l : I, |w l| * Mφ)
    have hgal_w : ∀ x ∈ Ω, |galerkinFun φ w x| ≤ Mw := fun x hx ↦ by
      rw [galerkinFun_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_congr rfl fun _ _ ↦
        abs_mul _ _).trans_le <| Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_left ((hM_φ l x hx).trans (le_max_left _ 0)) (abs_nonneg _)
    exact (integrable_const (((Lc : ℝ) * Mw + |c 0|) * (Mg * Mg))).mono'
      ((hc_lip.continuous.comp_aestronglyMeasurable (hgal_meas w)).mul
        (continuous_inner.comp_aestronglyMeasurable ((hgrad_meas j).prodMk (hgrad_meas i))))
      (ae_restrict_of_forall_mem hΩ fun x hx ↦ by
        have h1 := hc_lip.dist_le_mul (galerkinFun φ w x) 0
        rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
        have hcz : |c (galerkinFun φ w x)| ≤ (Lc : ℝ) * Mw + |c 0| :=
          (abs_add_le (c (galerkinFun φ w x) - c 0) (c 0)).trans' (by rw [sub_add_cancel]) |>.trans
            (add_le_add_left (h1.trans (mul_le_mul_of_nonneg_left (hgal_w x hx) Lc.coe_nonneg)) _)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hcz ((abs_real_inner_le_norm _ _).trans (mul_le_mul
          ((hM_g j x hx).trans (le_max_left _ 0)) ((hM_g i x hx).trans (le_max_left _ 0))
          (norm_nonneg _) (le_max_right _ 0))) (abs_nonneg _) (by positivity))
  have hT1_eq (w : I → ℝ) : (∑ j : I, nonlinearConductivityMatrix Ω c φ w i j * u j) =
      ∫ x in Ω, c (galerkinFun φ w x) * W x := by
    have hsum : (∑ j : I, nonlinearConductivityMatrix Ω c φ w i j * u j) = ∑ j : I, ∫ x in Ω,
        u j * (c (galerkinFun φ w x) * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
          (gradient (φ j) x) (gradient (φ i) x)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [nonlinearConductivityMatrix_apply, mul_comm, integral_const_mul]
    rw [hsum, ← integral_finsetSum Finset.univ fun j _ ↦ (hc_mat_int w j).const_mul (u j)]
    refine setIntegral_congr_fun hΩ fun x _ ↦ ?_
    simp only [W, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hD1_eq : (∑ k : I, (∫ x in Ω, c' (galerkinFun φ u x) * φ k x * W x) • pr k) =
      ∑ k : I, contractMode2 (globalConductivityTensor Ω c' φ u) u i k • pr k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [contractMode2_apply]
    have hpt : (fun x ↦ c' (galerkinFun φ u x) * φ k x * W x) = fun x ↦ ∑ j : I, u j *
        (c' (galerkinFun φ u x) * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
          (gradient (φ i) x) (gradient (φ j) x) * φ k x) := by
      ext x; simp only [W, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm (gradient (φ j) x) (gradient (φ i) x)]; ring
    rw [hpt, integral_finsetSum Finset.univ fun j _ ↦ (hc_int i j k).const_mul (u j)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_const_mul, globalConductivityTensor_apply, mul_comm]
  have hT1' : HasFDerivAt (fun w ↦ ∑ j : I, nonlinearConductivityMatrix Ω c φ w i j * u j)
      (∑ k : I, contractMode2 (globalConductivityTensor Ω c' φ u) u i k • pr k) u := by
    rw [funext hT1_eq, ← hD1_eq]; exact hT1
  have hL2 : HasFDerivAt (fun w ↦ ∑ k : I, nonlinearConductivityMatrix Ω c φ u i k * (w k - u k))
      (∑ k : I, nonlinearConductivityMatrix Ω c φ u i k • pr k) u := by
    convert HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      ((pr k).hasFDerivAt.sub_const (u k)).const_mul (nonlinearConductivityMatrix Ω c φ u i k)
      using 1
    ext v; simp [pr]
  have hR : HasFDerivAt (fun w ↦ ∑ j : I,
      (nonlinearConductivityMatrix Ω c φ w i j - nonlinearConductivityMatrix Ω c φ u i j) *
        (w j - u j)) (0 : (I → ℝ) →L[ℝ] ℝ) u := by
    rw [hasFDerivAt_iff_tendsto]
    let C : ℝ := (Fintype.card I : ℝ) * (volume.real Ω * ((Lc : ℝ) *
      ((Fintype.card I : ℝ) * Mφ) * (Mg * Mg)))
    have hC0 : 0 ≤ C := by positivity
    have ht : Filter.Tendsto (fun w : I → ℝ ↦ C * ‖w - u‖) (𝓝 u) (𝓝 0) := by
      simpa using
        ((continuousAt_id (x := u)).sub (continuousAt_const (y := u))).norm.tendsto.const_mul C
    refine squeeze_zero (g := fun w ↦ C * ‖w - u‖) (fun _ ↦ by positivity) (fun w ↦ ?_) ht
    have hmat (j : I) : |nonlinearConductivityMatrix Ω c φ w i j -
        nonlinearConductivityMatrix Ω c φ u i j| ≤
        volume.real Ω * ((Lc : ℝ) * ((Fintype.card I : ℝ) * Mφ) * (Mg * Mg)) * ‖w - u‖ := by
      rw [nonlinearConductivityMatrix_apply, nonlinearConductivityMatrix_apply,
        ← integral_sub (hc_mat_int w j) (hc_mat_int u j), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans <| (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const
          ((Lc : ℝ) * ((Fintype.card I : ℝ) * Mφ) * (Mg * Mg) * ‖w - u‖))
        (ae_restrict_of_forall_mem hΩ fun x hx ↦ ?_)).trans_eq ?_
      · dsimp only; rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
        have hdiff_u : |galerkinFun φ w x - galerkinFun φ u x| ≤
            (Fintype.card I : ℝ) * Mφ * ‖w - u‖ := by
          rw [← sub_zero (galerkinFun φ w x - galerkinFun φ u x), galerkinFun_apply,
            galerkinFun_apply, ← Finset.sum_sub_distrib, sub_zero]
          calc |∑ l : I, (w l * φ l x - u l * φ l x)|
              ≤ ∑ l : I, |w l * φ l x - u l * φ l x| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ : I, ‖w - u‖ * Mφ := Finset.sum_le_sum fun l _ ↦ by
                rw [← sub_mul, abs_mul]
                exact mul_le_mul ((norm_le_pi_norm (w - u) l).trans_eq' (Real.norm_eq_abs _))
                  ((hM_φ l x hx).trans (le_max_left _ 0)) (abs_nonneg _) (norm_nonneg _)
            _ = (Fintype.card I : ℝ) * Mφ * ‖w - u‖ := by
              simp [Finset.sum_const, mul_comm, mul_assoc]
        have hcd := hc_lip.dist_le_mul (galerkinFun φ w x) (galerkinFun φ u x)
        rw [Real.dist_eq, Real.dist_eq] at hcd
        exact (mul_le_mul (hcd.trans (mul_le_mul_of_nonneg_left hdiff_u Lc.coe_nonneg))
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul ((hM_g j x hx).trans (le_max_left _ 0))
            ((hM_g i x hx).trans (le_max_left _ 0)) (norm_nonneg _) (le_max_right _ 0)))
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
      · simp [Measure.real_def]; ring
    have hRle : ‖∑ j : I, (nonlinearConductivityMatrix Ω c φ w i j -
        nonlinearConductivityMatrix Ω c φ u i j) * (w j - u j)‖ ≤ C * (‖w - u‖ * ‖w - u‖) := by
      rw [Real.norm_eq_abs]
      calc |∑ j : I, (nonlinearConductivityMatrix Ω c φ w i j -
            nonlinearConductivityMatrix Ω c φ u i j) * (w j - u j)|
          ≤ ∑ j : I, |(nonlinearConductivityMatrix Ω c φ w i j -
              nonlinearConductivityMatrix Ω c φ u i j) * (w j - u j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : I, (volume.real Ω * ((Lc : ℝ) * ((Fintype.card I : ℝ) * Mφ) * (Mg * Mg)) *
              ‖w - u‖) * ‖w - u‖ :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (hmat j) ((norm_le_pi_norm (w - u) j).trans_eq' (Real.norm_eq_abs _))
                (abs_nonneg _) (by positivity)
        _ = C * (‖w - u‖ * ‖w - u‖) := by simp [C, Finset.sum_const, mul_assoc]
    simp only [sub_self, mul_zero, Finset.sum_const_zero, sub_zero, zero_apply]
    have h1 : ‖w - u‖⁻¹ * ‖∑ j : I, (nonlinearConductivityMatrix Ω c φ w i j -
        nonlinearConductivityMatrix Ω c φ u i j) * (w j - u j)‖ ≤
        C * (‖w - u‖⁻¹ * ‖w - u‖) * ‖w - u‖ :=
      (mul_le_mul_of_nonneg_left hRle (by positivity)).trans_eq (by ring)
    have hinv : ‖w - u‖⁻¹ * ‖w - u‖ ≤ 1 := by by_cases hw : ‖w - u‖ = 0 <;> simp [hw]
    exact (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hC0)
      (norm_nonneg _))).trans_eq (by rw [mul_one])
  rw [show (fun w ↦ ∑ j : I, nonlinearConductivityMatrix Ω c φ w i j * w j) =
      fun w ↦ (∑ j : I, nonlinearConductivityMatrix Ω c φ w i j * u j) +
        (∑ k : I, nonlinearConductivityMatrix Ω c φ u i k * (w k - u k)) +
        ∑ j : I, (nonlinearConductivityMatrix Ω c φ w i j -
          nonlinearConductivityMatrix Ω c φ u i j) * (w j - u j) from funext fun w ↦ by
      simp only [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring]
  convert (hT1'.fun_add hL2).fun_add hR using 1
  ext v; simp [pr, add_mul, Finset.sum_add_distrib]

/-- **Unconditional exact Newton Jacobian for the implicit Euler residual** with Lipschitz
conductivity `c` differentiable outside a countable kink set `S` and any piecewise-`C¹` basis `φ`.
-/
theorem coordJacobian_implicitEulerResidual_of_lipschitz_cond_piecewiseC1 [DecidableEq I]
    (hφ_pw : ∃ (M : ℕ) (U : Fin M → Set (EuclideanSpace ℝ (Fin d))),
      (∀ e : Fin M, IsOpen (U e)) ∧ (∀ e : Fin M, ∀ l : I, ContDiffOn ℝ 1 (φ l) (U e)) ∧
      volume (Ω \ ⋃ e : Fin M, U e) = 0)
    {σ : Measure (EuclideanSpace ℝ (Fin d))} (hσ : σ Set.univ ≠ ⊤)
    (hφ_σ_meas : ∀ l : I, AEStronglyMeasurable (φ l) σ)
    (hφ_σ_bdd : ∃ M_b : ℝ, ∀ l : I, ∀ᵐ x ∂σ, |φ l x| ≤ M_b)
    {m : ℝ → ℝ} (hm : ContDiff ℝ 1 m) {Lc : NNReal} {c : ℝ → ℝ} (hc_lip : LipschitzWith Lc c)
    (c' : ℝ → ℝ) {Mc' : ℝ} (hc'_bdd : ∀ z : ℝ, |c' z| ≤ Mc') (hc'_meas : Measurable c')
    {S : Set ℝ} (hS : S.Countable) (hc_deriv : ∀ z ∉ S, HasDerivAt c (c' z) z)
    {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (f_next : EuclideanSpace ℝ (Fin d) → ℝ)
    {gN : ℝ → ℝ} (hgN : ContDiff ℝ 1 gN) (dt : ℝ) (u_prev u : I → ℝ) :
    AdjointSensitivity.coordJacobian
        (implicitEulerResidual Ω σ m c a f_next gN φ dt u_prev) u =
      contractMode2 (globalMassTensor Ω (deriv m) φ u) (u - u_prev) +
        nonlinearMassMatrix Ω m φ u +
        dt • (contractMode2 (globalStiffnessTensor Ω c' (deriv a) φ u) u +
          nonlinearStiffnessMatrix Ω c a φ u) -
        dt • globalNeumannTangentMatrix σ (deriv gN) φ u := by
  have hF := hasFDerivAt_implicitEulerResidual_of_lipschitz_cond_piecewiseC1 hΩ hvol hφ_meas hφ_bdd
    hgrad_meas hgrad_bdd hφ_pw hσ hφ_σ_meas hφ_σ_bdd hm hc_lip c' hc'_bdd hc'_meas hS hc_deriv
    ha f_next hgN dt u_prev u
  ext i k; rw [AdjointSensitivity.coordJacobian_apply_eq_fderiv hF.differentiableAt, hF.fderiv]
  simp [LinearMap.coe_toContinuousLinearMap', Matrix.mulVec_single]

end LipschitzParametric

end LipschitzJacobian

/-! ### 3. Experiment 2 Transient Heat Transfer Newton Jacobian on `Ω = (0, 1/5)^2` -/

private lemma rect2D_heatTransfer_rhs_simp {I : Type*} [Fintype I]
    (cp ρ : ℝ) (c c' : ℝ → ℝ) (hc_conv ε σ_SB Ta dt : ℝ)
    (φ : I → EuclideanSpace ℝ (Fin 2) → ℝ) (u_prev u : I → ℝ) :
    contractMode2 (globalMassTensor (rect2D 0 (1 / 5) 0 (1 / 5))
        (deriv fun _ : ℝ ↦ cp * ρ) φ u) (u - u_prev) +
      nonlinearMassMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ cp * ρ) φ u +
      dt • (contractMode2 (globalStiffnessTensor (rect2D 0 (1 / 5) 0 (1 / 5)) c'
        (deriv fun _ : ℝ ↦ (0 : ℝ)) φ u) u +
        nonlinearStiffnessMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) c (fun _ ↦ 0) φ u) -
      dt • globalNeumannTangentMatrix (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5))
        (deriv (radiationConvectionFlux hc_conv (ε * σ_SB) Ta)) φ u =
      nonlinearMassMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ cp * ρ) φ u +
        dt • (contractMode2
            (globalConductivityTensor (rect2D 0 (1 / 5) 0 (1 / 5)) c' φ u) u +
          nonlinearConductivityMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) c φ u) -
        dt • globalNeumannTangentMatrix (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5))
          (fun T ↦ -hc_conv - 4 * (ε * σ_SB) * T ^ 3) φ u := by
  rw [show contractMode2 (globalMassTensor (rect2D 0 (1 / 5) 0 (1 / 5))
      (deriv fun _ : ℝ ↦ cp * ρ) φ u) (u - u_prev) = 0 by ext; simp,
    show globalStiffnessTensor (rect2D 0 (1 / 5) 0 (1 / 5)) c' (deriv fun _ : ℝ ↦ (0 : ℝ)) φ u =
      globalConductivityTensor (rect2D 0 (1 / 5) 0 (1 / 5)) c' φ u by ext; simp,
    show nonlinearStiffnessMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) c (fun _ ↦ 0) φ u =
      nonlinearConductivityMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) c φ u by
      rw [nonlinearStiffnessMatrix_eq_add]; ext; simp,
    zero_add, funext (deriv_radiationConvectionFlux hc_conv (ε * σ_SB) Ta)]

private lemma coordJacobian_heatTransfer_rect2D_of_contDiffOn {I : Type*} [Fintype I]
    [DecidableEq I] (cp ρ : ℝ) {Uc : Set ℝ} (hUc : IsOpen Uc) {c : ℝ → ℝ}
    (hc : ContDiffOn ℝ 1 c Uc) {ac bc : ℝ} (hc_sub : Set.Icc ac bc ⊆ Uc)
    (hc_conv ε σ_SB Ta : ℝ) {φ : I → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ_cont : ∀ l : I, Continuous (φ l)) (hgrad_meas : ∀ l : I,
      AEStronglyMeasurable (gradient (φ l)) (volume.restrict (rect2D 0 (1 / 5) 0 (1 / 5))))
    (hgrad_bdd : ∃ M_g : ℝ,
      ∀ l : I, ∀ x ∈ rect2D 0 (1 / 5) 0 (1 / 5), ‖gradient (φ l) x‖ ≤ M_g)
    (dt : ℝ) (u_prev u : I → ℝ) (hc_mem : ∀ᵐ x ∂volume.restrict (rect2D 0 (1 / 5) 0 (1 / 5)),
      galerkinFun φ u x ∈ Set.Icc ac bc) :
    AdjointSensitivity.coordJacobian (implicitEulerResidual (rect2D 0 (1 / 5) 0 (1 / 5))
        (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ cp * ρ) c (fun _ ↦ 0) (fun _ ↦ 0)
        (radiationConvectionFlux hc_conv (ε * σ_SB) Ta) φ dt u_prev) u =
      nonlinearMassMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ cp * ρ) φ u +
        dt • (contractMode2
            (globalConductivityTensor (rect2D 0 (1 / 5) 0 (1 / 5)) (deriv c) φ u) u +
          nonlinearConductivityMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) c φ u) -
        dt • globalNeumannTangentMatrix (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5))
          (fun T ↦ -hc_conv - 4 * (ε * σ_SB) * T ^ 3) φ u := by
  obtain ⟨hvol, hσ, hφ_meas, hφ_bdd, hφ_σ_meas, hφ_σ_bdd⟩ := rect2D_regularity_of_continuous
    (a₁ := 0) (b₁ := 1 / 5) (a₂ := 0) (b₂ := 1 / 5) (by norm_num) (by norm_num) hφ_cont
  rw [coordJacobian_implicitEulerResidual_of_contDiffOn (measurableSet_rect2D 0 (1 / 5) 0 (1 / 5))
      hvol hφ_meas hφ_bdd hgrad_meas hgrad_bdd hσ hφ_σ_meas hφ_σ_bdd contDiff_const hUc hc hc_sub
      contDiff_const (fun _ ↦ 0) ((contDiff_radiationConvectionFlux hc_conv (ε * σ_SB) Ta).of_le
        le_top) dt u_prev u hc_mem,
    rect2D_heatTransfer_rhs_simp]

private lemma abs_galerkinFun_le_of_bdd {I : Type*} [Fintype I] {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    {M_φ : ℝ} (hM_φ : ∀ l : I, ∀ x ∈ Ω, |φ l x| ≤ M_φ) (u : I → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Ω) : |galerkinFun φ u x| ≤ ∑ l : I, |u l| * max M_φ 0 := by
  rw [galerkinFun_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    ).trans_le <| Finset.sum_le_sum fun l _ ↦
      mul_le_mul_of_nonneg_left ((hM_φ l x hx).trans (le_max_left M_φ 0)) (abs_nonneg _)

/-- **Transient heat transfer Newton Jacobian on `Ω = (0, 1/5)^2`** for any `C¹` `c` and `φ`. -/
theorem coordJacobian_heatTransfer_rect2D {I : Type*} [Fintype I] [DecidableEq I]
    (cp ρ : ℝ) {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c) (hc_conv ε σ_SB Ta : ℝ)
    {φ : I → EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ∀ l : I, ContDiff ℝ 1 (φ l))
    (dt : ℝ) (u_prev u : I → ℝ) :
    AdjointSensitivity.coordJacobian (implicitEulerResidual (rect2D 0 (1 / 5) 0 (1 / 5))
        (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ cp * ρ) c (fun _ ↦ 0) (fun _ ↦ 0)
        (radiationConvectionFlux hc_conv (ε * σ_SB) Ta) φ dt u_prev) u =
      nonlinearMassMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ cp * ρ) φ u +
        dt • (contractMode2
            (globalConductivityTensor (rect2D 0 (1 / 5) 0 (1 / 5)) (deriv c) φ u) u +
          nonlinearConductivityMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) c φ u) -
        dt • globalNeumannTangentMatrix (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5))
          (fun T ↦ -hc_conv - 4 * (ε * σ_SB) * T ^ 3) φ u := by
  obtain ⟨_, _, _, ⟨M_φ, hM_φ⟩, hgrad_meas, hgrad_bdd, _, _⟩ := rect2D_regularity_of_contDiff
    (a₁ := 0) (b₁ := 1 / 5) (a₂ := 0) (b₂ := 1 / 5) (by norm_num) (by norm_num) hφ
  exact coordJacobian_heatTransfer_rect2D_of_contDiffOn cp ρ isOpen_univ hc.contDiffOn
    (Set.subset_univ _) hc_conv ε σ_SB Ta (fun l ↦ (hφ l).continuous) hgrad_meas hgrad_bdd dt
    u_prev u (ae_restrict_of_forall_mem (measurableSet_rect2D 0 (1 / 5) 0 (1 / 5)) fun x hx ↦
      abs_le.mp (abs_galerkinFun_le_of_bdd hM_φ u hx))

private lemma globalConductivityTensor_congr_deriv {I : Type*} [Fintype I] {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) {c : ℝ → ℝ}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {u : I → ℝ} {k' : ℝ}
    (hder : ∀ x ∈ Ω, deriv c (galerkinFun φ u x) = k') :
    globalConductivityTensor Ω (deriv c) φ u = globalConductivityTensor Ω (fun _ ↦ k') φ u := by
  ext; simp only [globalConductivityTensor_apply]; exact setIntegral_congr_fun hΩ fun x hx ↦ by
    rw [hder x hx]

/-- **Experiment 2 Newton Jacobian directly for `exp2Conductivity` in the lower temperature regime
`T < 200`** (`k'(T) = -4 / 1000 = -1 / 250`) over any bounded continuous piecewise-differentiable
FEM basis `φ` on `Ω = (0, 1/5)^2`. -/
theorem coordJacobian_exp2HeatTransfer_rect2D_of_lt {I : Type*} [Fintype I] [DecidableEq I]
    (cp ρ hc_conv ε σ_SB Ta : ℝ) {φ : I → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ_cont : ∀ l : I, Continuous (φ l)) (hgrad_meas : ∀ l : I,
      AEStronglyMeasurable (gradient (φ l)) (volume.restrict (rect2D 0 (1 / 5) 0 (1 / 5))))
    (hgrad_bdd : ∃ M_g : ℝ,
      ∀ l : I, ∀ x ∈ rect2D 0 (1 / 5) 0 (1 / 5), ‖gradient (φ l) x‖ ≤ M_g)
    (dt : ℝ) (u_prev u : I → ℝ)
    (hT : ∃ δ > 0, ∀ x ∈ rect2D 0 (1 / 5) 0 (1 / 5), galerkinFun φ u x ≤ 200 - δ) :
    AdjointSensitivity.coordJacobian (implicitEulerResidual (rect2D 0 (1 / 5) 0 (1 / 5))
        (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ cp * ρ) exp2Conductivity
        (fun _ ↦ 0) (fun _ ↦ 0) (radiationConvectionFlux hc_conv (ε * σ_SB) Ta)
        φ dt u_prev) u =
      nonlinearMassMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ cp * ρ) φ u +
        dt • (contractMode2
            (globalConductivityTensor (rect2D 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ -1 / 250) φ u) u +
          nonlinearConductivityMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) exp2Conductivity φ u) -
        dt • globalNeumannTangentMatrix (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5))
          (fun T ↦ -hc_conv - 4 * (ε * σ_SB) * T ^ 3) φ u := by
  obtain ⟨δ, _, hTδ⟩ := hT
  obtain ⟨_, _, _, ⟨M_φ, hM_φ⟩, _, _⟩ := rect2D_regularity_of_continuous
    (a₁ := 0) (b₁ := 1 / 5) (a₂ := 0) (b₂ := 1 / 5) (by norm_num) (by norm_num) hφ_cont
  have hΩ := measurableSet_rect2D 0 (1 / 5) 0 (1 / 5)
  rw [coordJacobian_heatTransfer_rect2D_of_contDiffOn cp ρ isOpen_Iio
      contDiffOn_exp2Conductivity_Iio (fun z (hz : z ∈ Set.Icc
        (-(∑ l : I, |u l| * max M_φ 0)) (200 - δ)) ↦ show z < 200 by linarith [hz.2])
      hc_conv ε σ_SB Ta hφ_cont hgrad_meas hgrad_bdd dt u_prev u (ae_restrict_of_forall_mem hΩ
        fun x hx ↦ ⟨(abs_le.mp (abs_galerkinFun_le_of_bdd hM_φ u hx)).1, hTδ x hx⟩),
    globalConductivityTensor_congr_deriv hΩ (k' := -1 / 250) fun x hx ↦ by
      rw [exp2Conductivity_def, (hasDerivAt_piecewiseLinearCond_of_lt (by norm_num : (0 : ℝ) < 200)
        1000 (3 / 2) (7 / 10) (1 / 2) (lt_of_le_of_lt (hTδ x hx) (by linarith))).deriv]
      norm_num]

/-- **Experiment 2 Newton Jacobian directly for `exp2Conductivity` in the upper temperature regime
`200 < T`** (`k'(T) = -1 / 4000`) over any bounded continuous piecewise-differentiable FEM basis `φ`
on `Ω = (0, 1/5)^2`. -/
theorem coordJacobian_exp2HeatTransfer_rect2D_of_gt {I : Type*} [Fintype I] [DecidableEq I]
    (cp ρ hc_conv ε σ_SB Ta : ℝ) {φ : I → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ_cont : ∀ l : I, Continuous (φ l)) (hgrad_meas : ∀ l : I,
      AEStronglyMeasurable (gradient (φ l)) (volume.restrict (rect2D 0 (1 / 5) 0 (1 / 5))))
    (hgrad_bdd : ∃ M_g : ℝ,
      ∀ l : I, ∀ x ∈ rect2D 0 (1 / 5) 0 (1 / 5), ‖gradient (φ l) x‖ ≤ M_g)
    (dt : ℝ) (u_prev u : I → ℝ)
    (hT : ∃ δ > 0, ∀ x ∈ rect2D 0 (1 / 5) 0 (1 / 5), 200 + δ ≤ galerkinFun φ u x) :
    AdjointSensitivity.coordJacobian (implicitEulerResidual (rect2D 0 (1 / 5) 0 (1 / 5))
        (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ cp * ρ) exp2Conductivity
        (fun _ ↦ 0) (fun _ ↦ 0) (radiationConvectionFlux hc_conv (ε * σ_SB) Ta)
        φ dt u_prev) u =
      nonlinearMassMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ cp * ρ) φ u +
        dt • (contractMode2
            (globalConductivityTensor (rect2D 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ -1 / 4000) φ u) u +
          nonlinearConductivityMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) exp2Conductivity φ u) -
        dt • globalNeumannTangentMatrix (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5))
          (fun T ↦ -hc_conv - 4 * (ε * σ_SB) * T ^ 3) φ u := by
  obtain ⟨δ, _, hTδ⟩ := hT
  obtain ⟨_, _, _, ⟨M_φ, hM_φ⟩, _, _⟩ := rect2D_regularity_of_continuous
    (a₁ := 0) (b₁ := 1 / 5) (a₂ := 0) (b₂ := 1 / 5) (by norm_num) (by norm_num) hφ_cont
  have hΩ := measurableSet_rect2D 0 (1 / 5) 0 (1 / 5)
  rw [coordJacobian_heatTransfer_rect2D_of_contDiffOn cp ρ isOpen_Ioi
      contDiffOn_exp2Conductivity_Ioi (fun z (hz : z ∈ Set.Icc
        (200 + δ) (∑ l : I, |u l| * max M_φ 0)) ↦ show 200 < z by linarith [hz.1])
      hc_conv ε σ_SB Ta hφ_cont hgrad_meas hgrad_bdd dt u_prev u (ae_restrict_of_forall_mem hΩ
        fun x hx ↦ ⟨hTδ x hx, (abs_le.mp (abs_galerkinFun_le_of_bdd hM_φ u hx)).2⟩),
    globalConductivityTensor_congr_deriv hΩ (k' := -1 / 4000) fun x hx ↦ by
      rw [exp2Conductivity_def, (hasDerivAt_piecewiseLinearCond_of_gt 0
        (by norm_num : (200 : ℝ) < 1000) (3 / 2) (7 / 10) (1 / 2)
        (lt_of_lt_of_le (by linarith) (hTδ x hx))).deriv]
      norm_num]

private lemma contDiff_exp2P1Basis (l : Fin 3) :
    ContDiff ℝ 1 ((![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1] :
      Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ) l) := by
  fin_cases l; exacts [contDiff_const,
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff,
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff]

/-- Concrete instantiation of `coordJacobian_heatTransfer_rect2D` on `Ω = (0, 1/5)^2` with planar
affine basis `![1, x₀, x₁]` and Experiment 2 parameters. -/
theorem coordJacobian_exp2HeatTransfer_p1Basis {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c)
    (u_prev u : Fin 3 → ℝ) :
    AdjointSensitivity.coordJacobian (implicitEulerResidual (rect2D 0 (1 / 5) 0 (1 / 5))
        (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ 1000 * 2400) c (fun _ ↦ 0) (fun _ ↦ 0)
        (radiationConvectionFlux 10 ((4 / 5) * (5670373 / 10 ^ 14)) 1000)
        ![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1]
        (uniformTimeStep 10800 1080) u_prev) u =
      nonlinearMassMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ 1000 * 2400)
          ![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1] u +
        uniformTimeStep 10800 1080 • (contractMode2
            (globalConductivityTensor (rect2D 0 (1 / 5) 0 (1 / 5)) (deriv c)
              ![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1] u) u +
          nonlinearConductivityMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) c
            ![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1] u) -
        uniformTimeStep 10800 1080 • globalNeumannTangentMatrix
          (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5))
          (fun T ↦ -10 - 4 * ((4 / 5) * (5670373 / 10 ^ 14)) * T ^ 3)
          ![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1] u :=
  coordJacobian_heatTransfer_rect2D 1000 2400 hc 10 (4 / 5) (5670373 / 10 ^ 14) 1000
    contDiff_exp2P1Basis _ u_prev u

/-- Concrete non-vacuity check at the initial temperature `u = 0` (`T₀ = 0 °C < 200 °C`)
instantiating `coordJacobian_exp2HeatTransfer_rect2D_of_lt` directly for `exp2Conductivity` on
`Ω = (0, 1/5)^2` with Experiment 2 parameters and planar affine basis `![1, x₀, x₁]`. -/
theorem coordJacobian_exp2HeatTransfer_p1Basis_zero (u_prev : Fin 3 → ℝ) :
    AdjointSensitivity.coordJacobian (implicitEulerResidual (rect2D 0 (1 / 5) 0 (1 / 5))
        (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ 1000 * 2400) exp2Conductivity
        (fun _ ↦ 0) (fun _ ↦ 0)
        (radiationConvectionFlux 10 ((4 / 5) * (5670373 / 10 ^ 14)) 1000)
        ![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1]
        (uniformTimeStep 10800 1080) u_prev) 0 =
      nonlinearMassMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ 1000 * 2400)
          ![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1] 0 +
        uniformTimeStep 10800 1080 • nonlinearConductivityMatrix (rect2D 0 (1 / 5) 0 (1 / 5))
          (fun _ ↦ 3 / 2) ![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1] 0 -
        uniformTimeStep 10800 1080 • globalNeumannTangentMatrix
          (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5))
          (fun _ ↦ -10) ![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1] 0 := by
  obtain ⟨_, _, _, _, hgrad_meas, hgrad_bdd, _, _⟩ := rect2D_regularity_of_contDiff
    (a₁ := 0) (b₁ := 1 / 5) (a₂ := 0) (b₂ := 1 / 5) (by norm_num) (by norm_num) contDiff_exp2P1Basis
  rw [coordJacobian_exp2HeatTransfer_rect2D_of_lt 1000 2400 10 (4 / 5) (5670373 / 10 ^ 14) 1000
      (fun l ↦ (contDiff_exp2P1Basis l).continuous) hgrad_meas hgrad_bdd
      (uniformTimeStep 10800 1080) u_prev 0 ⟨200, by norm_num, fun x _ ↦ by simp⟩]
  congr 1
  · congr 2; ext; simp [contractMode2_apply, nonlinearConductivityMatrix_apply,
      exp2Conductivity_spec.1]
  · congr 1; ext; simp [globalNeumannTangentMatrix_apply]

/-- **Experiment 2 Newton Jacobian directly for `exp2Conductivity` on any a.e. non-kink crossing
temperature field** (`galerkinFun φ u x ≠ 200` a.e. on `Ω = (0, 1/5)^2`). -/
theorem coordJacobian_exp2HeatTransfer_rect2D_of_ae_ne {I : Type*} [Fintype I] [DecidableEq I]
    (cp ρ hc_conv ε σ_SB Ta : ℝ) {φ : I → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ_cont : ∀ l : I, Continuous (φ l)) (hgrad_meas : ∀ l : I,
      AEStronglyMeasurable (gradient (φ l)) (volume.restrict (rect2D 0 (1 / 5) 0 (1 / 5))))
    (hgrad_bdd : ∃ M_g : ℝ,
      ∀ l : I, ∀ x ∈ rect2D 0 (1 / 5) 0 (1 / 5), ‖gradient (φ l) x‖ ≤ M_g)
    (dt : ℝ) (u_prev u : I → ℝ)
    (hne : ∀ᵐ x ∂volume.restrict (rect2D 0 (1 / 5) 0 (1 / 5)), galerkinFun φ u x ≠ 200) :
    AdjointSensitivity.coordJacobian (implicitEulerResidual (rect2D 0 (1 / 5) 0 (1 / 5))
        (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ cp * ρ) exp2Conductivity
        (fun _ ↦ 0) (fun _ ↦ 0) (radiationConvectionFlux hc_conv (ε * σ_SB) Ta)
        φ dt u_prev) u =
      nonlinearMassMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ cp * ρ) φ u +
        dt • (contractMode2
            (globalConductivityTensor (rect2D 0 (1 / 5) 0 (1 / 5)) (deriv exp2Conductivity) φ u) u +
          nonlinearConductivityMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) exp2Conductivity φ u) -
        dt • globalNeumannTangentMatrix (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5))
          (fun T ↦ -hc_conv - 4 * (ε * σ_SB) * T ^ 3) φ u := by
  obtain ⟨hvol, hσ, hφ_meas, hφ_bdd, hφ_σ_meas, hφ_σ_bdd⟩ := rect2D_regularity_of_continuous
    (a₁ := 0) (b₁ := 1 / 5) (a₂ := 0) (b₂ := 1 / 5) (by norm_num) (by norm_num) hφ_cont
  rw [coordJacobian_implicitEulerResidual_of_lipschitz_cond
      (measurableSet_rect2D 0 (1 / 5) 0 (1 / 5)) hvol hφ_meas hφ_bdd hgrad_meas hgrad_bdd hσ
      hφ_σ_meas hφ_σ_bdd contDiff_const lipschitz_exp2Conductivity (deriv exp2Conductivity)
      abs_deriv_exp2Conductivity_le measurable_deriv_exp2Conductivity contDiff_const (fun _ ↦ 0)
      ((contDiff_radiationConvectionFlux hc_conv (ε * σ_SB) Ta).of_le le_top) dt u_prev u
      (hne.mono fun _ hx ↦ hasDerivAt_exp2Conductivity_of_ne hx),
    rect2D_heatTransfer_rhs_simp]

/-- **Unconditional Experiment 2 Newton Jacobian directly for `exp2Conductivity` over any
piecewise-`C¹` FEM basis `φ` on `Ω = (0, 1/5)^2`** (holding for every `u : I → ℝ`, without any
temperature-regime restriction). -/
theorem coordJacobian_exp2HeatTransfer_rect2D {I : Type*} [Fintype I] [DecidableEq I]
    (cp ρ hc_conv ε σ_SB Ta : ℝ) {φ : I → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ_cont : ∀ l : I, Continuous (φ l)) (hgrad_meas : ∀ l : I,
      AEStronglyMeasurable (gradient (φ l)) (volume.restrict (rect2D 0 (1 / 5) 0 (1 / 5))))
    (hgrad_bdd : ∃ M_g : ℝ,
      ∀ l : I, ∀ x ∈ rect2D 0 (1 / 5) 0 (1 / 5), ‖gradient (φ l) x‖ ≤ M_g)
    (hφ_pw : ∃ (M : ℕ) (U : Fin M → Set (EuclideanSpace ℝ (Fin 2))),
      (∀ e : Fin M, IsOpen (U e)) ∧ (∀ e : Fin M, ∀ l : I, ContDiffOn ℝ 1 (φ l) (U e)) ∧
      volume (rect2D 0 (1 / 5) 0 (1 / 5) \ ⋃ e : Fin M, U e) = 0)
    (dt : ℝ) (u_prev u : I → ℝ) :
    AdjointSensitivity.coordJacobian (implicitEulerResidual (rect2D 0 (1 / 5) 0 (1 / 5))
        (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ cp * ρ) exp2Conductivity
        (fun _ ↦ 0) (fun _ ↦ 0) (radiationConvectionFlux hc_conv (ε * σ_SB) Ta)
        φ dt u_prev) u =
      nonlinearMassMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ cp * ρ) φ u +
        dt • (contractMode2
            (globalConductivityTensor (rect2D 0 (1 / 5) 0 (1 / 5)) (deriv exp2Conductivity) φ u) u +
          nonlinearConductivityMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) exp2Conductivity φ u) -
        dt • globalNeumannTangentMatrix (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5))
          (fun T ↦ -hc_conv - 4 * (ε * σ_SB) * T ^ 3) φ u := by
  obtain ⟨hvol, hσ, hφ_meas, hφ_bdd, hφ_σ_meas, hφ_σ_bdd⟩ := rect2D_regularity_of_continuous
    (a₁ := 0) (b₁ := 1 / 5) (a₂ := 0) (b₂ := 1 / 5) (by norm_num) (by norm_num) hφ_cont
  rw [coordJacobian_implicitEulerResidual_of_lipschitz_cond_piecewiseC1
      (measurableSet_rect2D 0 (1 / 5) 0 (1 / 5)) hvol hφ_meas hφ_bdd hgrad_meas hgrad_bdd hφ_pw
      hσ hφ_σ_meas hφ_σ_bdd contDiff_const lipschitz_exp2Conductivity (deriv exp2Conductivity)
      abs_deriv_exp2Conductivity_le measurable_deriv_exp2Conductivity (Set.countable_singleton 200)
      (fun _ hz ↦ hasDerivAt_exp2Conductivity_of_ne hz) contDiff_const (fun _ ↦ 0)
      ((contDiff_radiationConvectionFlux hc_conv (ε * σ_SB) Ta).of_le le_top) dt u_prev u,
    rect2D_heatTransfer_rhs_simp]

/-- **Unconditional Experiment 2 Newton Jacobian directly for `exp2Conductivity`** on
`Ω = (0, 1/5)^2` with planar affine basis `![1, x₀, x₁]` and all `u_prev u : Fin 3 → ℝ`. -/
theorem coordJacobian_exp2HeatTransfer_p1Basis_exp2 (u_prev u : Fin 3 → ℝ) :
    AdjointSensitivity.coordJacobian (implicitEulerResidual (rect2D 0 (1 / 5) 0 (1 / 5))
        (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ 1000 * 2400) exp2Conductivity
        (fun _ ↦ 0) (fun _ ↦ 0)
        (radiationConvectionFlux 10 ((4 / 5) * (5670373 / 10 ^ 14)) 1000)
        ![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1]
        (uniformTimeStep 10800 1080) u_prev) u =
      nonlinearMassMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ 1000 * 2400)
          ![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1] u +
        uniformTimeStep 10800 1080 • (contractMode2
            (globalConductivityTensor (rect2D 0 (1 / 5) 0 (1 / 5)) (deriv exp2Conductivity)
              ![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1] u) u +
          nonlinearConductivityMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) exp2Conductivity
            ![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1] u) -
        uniformTimeStep 10800 1080 • globalNeumannTangentMatrix
          (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5))
          (fun T ↦ -10 - 4 * ((4 / 5) * (5670373 / 10 ^ 14)) * T ^ 3)
          ![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1] u := by
  obtain ⟨_, _, _, _, hgrad_meas, hgrad_bdd, _, _⟩ := rect2D_regularity_of_contDiff
    (a₁ := 0) (b₁ := 1 / 5) (a₂ := 0) (b₂ := 1 / 5) (by norm_num) (by norm_num) contDiff_exp2P1Basis
  exact coordJacobian_exp2HeatTransfer_rect2D 1000 2400 10 (4 / 5) (5670373 / 10 ^ 14) 1000
    (fun l ↦ (contDiff_exp2P1Basis l).continuous) hgrad_meas hgrad_bdd
    ⟨1, fun _ ↦ Set.univ, fun _ ↦ isOpen_univ, fun _ l ↦ (contDiff_exp2P1Basis l).contDiffOn,
      by rw [Set.iUnion_const]; simp⟩ (uniformTimeStep 10800 1080) u_prev u

/-- **Concrete crossing-kink non-vacuity witness** on `Ω = (0, 1/5)^2` with `u = ![199, 10, 0]`:
`u_h(x) = 199 + 10 * x₀` crosses the non-differentiable kink `T = 200` inside `Ω`, taking values
strictly below `200` (`199.5` at `(1/20, 1/10)`) and strictly above `200` (`200.5` at
`(3/20, 1/10)`), and satisfies the exact `coordJacobian` formula for `exp2Conductivity`. -/
theorem coordJacobian_exp2HeatTransfer_p1Basis_crossing (u_prev : Fin 3 → ℝ) :
    (vec2D (1 / 20) (1 / 10) ∈ rect2D 0 (1 / 5) 0 (1 / 5) ∧
      galerkinFun (![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1] :
        Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ) ![199, 10, 0] (vec2D (1 / 20) (1 / 10)) < 200) ∧
    (vec2D (3 / 20) (1 / 10) ∈ rect2D 0 (1 / 5) 0 (1 / 5) ∧
      200 < galerkinFun (![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1] :
        Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ) ![199, 10, 0] (vec2D (3 / 20) (1 / 10))) ∧
    AdjointSensitivity.coordJacobian (implicitEulerResidual (rect2D 0 (1 / 5) 0 (1 / 5))
        (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ 1000 * 2400) exp2Conductivity
        (fun _ ↦ 0) (fun _ ↦ 0)
        (radiationConvectionFlux 10 ((4 / 5) * (5670373 / 10 ^ 14)) 1000)
        ![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1]
        (uniformTimeStep 10800 1080) u_prev) ![199, 10, 0] =
      nonlinearMassMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) (fun _ ↦ 1000 * 2400)
          ![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1] ![199, 10, 0] +
        uniformTimeStep 10800 1080 • (contractMode2
            (globalConductivityTensor (rect2D 0 (1 / 5) 0 (1 / 5)) (deriv exp2Conductivity)
              ![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1] ![199, 10, 0]) ![199, 10, 0] +
          nonlinearConductivityMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) exp2Conductivity
            ![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1] ![199, 10, 0]) -
        uniformTimeStep 10800 1080 • globalNeumannTangentMatrix
          (rect2DBoundaryMeasure 0 (1 / 5) 0 (1 / 5))
          (fun T ↦ -10 - 4 * ((4 / 5) * (5670373 / 10 ^ 14)) * T ^ 3)
          ![fun _ ↦ 1, fun x ↦ x 0, fun x ↦ x 1] ![199, 10, 0] :=
  ⟨⟨by rw [mem_rect2D_iff]; norm_num [vec2D_zero, vec2D_one],
      by simp [galerkinFun_apply, Fin.sum_univ_three, vec2D_zero]; norm_num⟩,
    ⟨by rw [mem_rect2D_iff]; norm_num [vec2D_zero, vec2D_one],
      by simp [galerkinFun_apply, Fin.sum_univ_three, vec2D_zero]; norm_num⟩,
    coordJacobian_exp2HeatTransfer_p1Basis_exp2 u_prev ![199, 10, 0]⟩

attribute [nolint defsWithUnderscore]
  piecewiseLinearCond exp2Conductivity radiationConvectionFlux

end Papers.arxiv_2204_03893
