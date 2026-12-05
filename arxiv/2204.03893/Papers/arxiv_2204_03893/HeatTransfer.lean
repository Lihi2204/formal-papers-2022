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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Nonlinear Transient Heat Transfer Model (Piecewise-Linear Conductivity and Radiation)

Formalization in Lean 4 under standard Lean axioms of the Section 6.2 (Experiment 2) nonlinear
transient heat transfer model from Yannis Voet, *On the fast assemblage of finite element matrices
with application to nonlinear heat transfer problems* (`arXiv:2204.03893v2`):

1. Two-branch piecewise-linear temperature-dependent thermal conductivity `piecewiseLinearCond`
   and Experiment 2 specification `exp2Conductivity` (`exp2Conductivity_spec`).
2. Combined convection and Stefan–Boltzmann radiation boundary heat flux
   `radiationConvectionFlux`, smoothness, exact derivative, equilibrium, strict monotonicity, and
   positive semidefiniteness of `-B(u)`
   (`neg_globalNeumannTangentMatrix_radiationConvectionFlux_posSemidef`).
3. Exact implicit Euler Newton Jacobian on `Ω = (0, 1/5)^2` for `C¹` conductivity, directly for
   `exp2Conductivity` on the `< 200` and `> 200` regimes over bounded continuous FEM bases, and a
   concrete non-vacuity instantiation at `u = 0` (`coordJacobian_exp2HeatTransfer_p1Basis_zero`).

## Main declarations

- `piecewiseLinearCond`, `piecewiseLinearCond_left`, `piecewiseLinearCond_mid`,
  `piecewiseLinearCond_right`, `continuous_piecewiseLinearCond`, `piecewiseLinearCond_mem_Icc`,
  `hasDerivAt_piecewiseLinearCond_of_lt`, `hasDerivAt_piecewiseLinearCond_of_gt`.
- `exp2Conductivity`, `exp2Conductivity_spec`.
- `radiationConvectionFlux`, `contDiff_radiationConvectionFlux`,
  `hasDerivAt_radiationConvectionFlux`, `deriv_radiationConvectionFlux`,
  `radiationConvectionFlux_self`, `strictAntiOn_radiationConvectionFlux`,
  `neg_globalNeumannTangentMatrix_radiationConvectionFlux_posSemidef`.
- `coordJacobian_heatTransfer_rect2D`, `coordJacobian_exp2HeatTransfer_rect2D_of_lt`,
  `coordJacobian_exp2HeatTransfer_rect2D_of_gt`, `coordJacobian_exp2HeatTransfer_p1Basis`,
  `coordJacobian_exp2HeatTransfer_p1Basis_zero`.

## Source correspondence

Corresponds to Y. Voet, *On the fast assemblage of finite element matrices with application to
nonlinear heat transfer problems*, `arXiv:2204.03893v2`, Section 6.2 (Experiment 2,
`Table \ref{tab: material_example2}`, `Figure \ref{fig: geometry_example2}`).

## Formalization notes

None.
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

/-! ### 2. Experiment 2 Transient Heat Transfer Newton Jacobian on `Ω = (0, 1/5)^2` -/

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
    show contractMode2 (globalMassTensor (rect2D 0 (1 / 5) 0 (1 / 5))
      (deriv fun _ : ℝ ↦ cp * ρ) φ u) (u - u_prev) = 0 by ext; simp,
    show globalStiffnessTensor (rect2D 0 (1 / 5) 0 (1 / 5)) (deriv c) (deriv fun _ : ℝ ↦ (0 : ℝ))
      φ u = globalConductivityTensor (rect2D 0 (1 / 5) 0 (1 / 5)) (deriv c) φ u by ext; simp,
    show nonlinearStiffnessMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) c (fun _ ↦ 0) φ u =
      nonlinearConductivityMatrix (rect2D 0 (1 / 5) 0 (1 / 5)) c φ u by
      rw [nonlinearStiffnessMatrix_eq_add]; ext; simp,
    zero_add, funext (deriv_radiationConvectionFlux hc_conv (ε * σ_SB) Ta)]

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

end Papers.arxiv_2204_03893
