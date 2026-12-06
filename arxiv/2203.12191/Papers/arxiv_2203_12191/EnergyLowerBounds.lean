module

/- Source paper attribution (adapted work):
Authors/Creators: Hailiang Liu, Xuping Tian
Title: An Adaptive Gradient Method with Energy and Momentum
Source: arXiv:2203.12191 (2022-03-23), https://arxiv.org/abs/2203.12191
Journal: Ann. Appl. Math. 38(2022)1-40, DOI: 10.4208/aam.OA-2021-0095
Copyright © 2022 Hailiang Liu and Xuping Tian
License: CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: provided without warranties (CC BY 4.0 Section 5).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: no endorsement by the original authors or publisher is implied.
See README.md. -/

public import Papers.arxiv_2203_12191.Algorithm
public import Papers.arxiv_2203_12191.StochasticAssumptions
public import Papers.arxiv_2203_12191.StochasticConvergencePrep
public import Papers.arxiv_2203_12191.StochasticStability

import Papers.arxiv_2203_12191.EnergyBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Energy Lower Bounds for AEGDM and AEGD (Theorem 4.7 & Remark 4.8(2))

This module formalizes Section 4.3 (Theorem 4.7, Remark 4.8(2)) and Appendix F from Hailiang Liu
and Xuping Tian, *An Adaptive Gradient Method with Energy and Momentum* (`arXiv:2203.12191`).

## Main declarations

- **Smoothness of the transformed objective (Appendix F lines 1597–1632)**:
  `sqrtObjSmoothConst`, `sqrtObjSmoothConst_def`, `sqrtObjSmoothConst_nonneg`,
  `hasLipschitzGrad_sqrt_add_const`.
- **Energy lower bound constants (Theorem 4.7, lines 587–590)**:
  `energyLowerConstD1`, `energyLowerConstD2`, `energyLowerConstD3` with `_def` and `_nonneg`
  lemmas.
- **Stochastic energy lower bound (Theorem 4.7, Appendix F)**:
  `stochAegdm_energy_lower_bound`.
- **Noiseless positive energy threshold (Theorem 4.7 & Remark 4.8(2))**:
  `aegdm_energy_lower_bound_noiseless`, `aegdm_energy_pos_lower_bound_of_noiseless`,
  `aegd_energy_pos_lower_bound_of_noiseless`.
- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**:
  `aegdm_energyLowerBounds_nontrivial_fin2`.

## Source correspondence

Anchored to `AEGDM.tex`:
- Section 4.3 & Appendix F (lines 571–575, 1597–1632):
  `sqrtObjSmoothConst`, `hasLipschitzGrad_sqrt_add_const`.
- Section 4.3 & Appendix F (Theorem 4.7, lines 577–596, 1633–1761): `energyLowerConstD1`,
  `energyLowerConstD2`, `energyLowerConstD3`, `stochAegdm_energy_lower_bound`.
- Section 4.3 (Remark 4.8(2), lines 591–610): `aegdm_energy_lower_bound_noiseless`,
  `aegdm_energy_pos_lower_bound_of_noiseless`, `aegd_energy_pos_lower_bound_of_noiseless`.

## Formalization Notes

See `README.md#formalization-notes`: Theorem 4.7 inherits `μ < 1` from Theorem 4.6 without
writing `0 ≤ μ` explicitly (stated explicitly here), requires `0 < n` since the coordinatewise
minimum over `[n]` is nonempty (`⨅ i : Fin 0, ...` totalizes to `0` on `ℝ`), avoids any
global mean-gradient bound `∀ x, ‖∇f(x)‖ ≤ G_∞` (via concavity of `√·` on `f`:
`stochAegdm_energy_lower_bound` uses only the iterate-level stochastic gradient bound
`‖∇f(θ_t; ξ_t)‖ ≤ G_∞` from Theorem 4.6, while the noiseless Theorem 4.7 Eq. (4.8) and
Remark 4.8(2) theorems require no gradient-norm hypothesis for any `Ginf : ℝ`), and writes
`min_i r_{T,i} > min_i r*_i > 0` where equality `r_{T,i} = r*_i` holds at stationary points
(formalized here with the sharp non-strict inequality `min_i r*_i ≤ min_i r_{T,i}`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2203_12191

/-! ### `L_F`-smoothness of `F(θ) = √(f(θ) + c)` -/

section SqrtSmoothness

/-- Smoothness constant `L_F = (2 √(fMin + c))⁻¹ (L + G_∞^2 / (2 (fMin + c)))` for the
transformed objective `F(θ) = √(f(θ) + c)` (Appendix F, line 1631). -/
@[nolint defsWithUnderscore]
noncomputable def sqrtObjSmoothConst (L Ginf fMin c : ℝ) : ℝ :=
  (2 * Real.sqrt (fMin + c))⁻¹ * (L + Ginf ^ 2 / (2 * (fMin + c)))

/-- Definitional unfolding of `sqrtObjSmoothConst`. -/
theorem sqrtObjSmoothConst_def (L Ginf fMin c : ℝ) :
    sqrtObjSmoothConst L Ginf fMin c =
      (2 * Real.sqrt (fMin + c))⁻¹ * (L + Ginf ^ 2 / (2 * (fMin + c))) := by rfl

/-- Nonnegativity of `sqrtObjSmoothConst` for `0 ≤ L` and `0 < fMin + c`. -/
theorem sqrtObjSmoothConst_nonneg {L Ginf fMin c : ℝ} (hL : 0 ≤ L) (hpos : 0 < fMin + c) :
    0 ≤ sqrtObjSmoothConst L Ginf fMin c := by rw [sqrtObjSmoothConst_def]; positivity

/-- **`L_F`-smoothness of `F(θ) = √(f(θ) + c)` (Appendix F, lines 1597–1632)**:
if `f` is `L`-smooth with globally bounded gradient `‖∇f(x)‖ ≤ Ginf` and global lower bound
`fMin ≤ f x` satisfying `0 < fMin + c`, then `F(θ) = √(f(θ) + c)` is `L_F`-smooth with gradient
`transformedGrad f c`. -/
theorem hasLipschitzGrad_sqrt_add_const {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {L Ginf fMin c : ℝ} (hL : TauCeti.HasLipschitzGrad L f (gradient f))
    (hG : ∀ x, ‖gradient f x‖ ≤ Ginf) (hfMin : ∀ x, fMin ≤ f x) (hpos : 0 < fMin + c) :
    TauCeti.HasLipschitzGrad (sqrtObjSmoothConst L Ginf fMin c)
      (fun θ ↦ Real.sqrt (f θ + c)) (fun θ ↦ transformedGrad f c θ) := by
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun θ ↦ Real.sqrt (f θ + c)
  set Fmin : ℝ := Real.sqrt (fMin + c)
  have hFmin_pos : 0 < Fmin := Real.sqrt_pos.mpr hpos
  have hFmin_sq : Fmin ^ 2 = fMin + c := Real.sq_sqrt hpos.le
  have hGinf_nn : 0 ≤ Ginf := (norm_nonneg (gradient f 0)).trans (hG 0)
  have hF_ge : ∀ x, Fmin ≤ F x := fun x ↦ Real.sqrt_le_sqrt (by linarith [hfMin x])
  have hF_pos : ∀ x, 0 < F x := fun x ↦ hFmin_pos.trans_le (hF_ge x)
  have hfd : ∀ x, HasFDerivAt F (innerSL ℝ (transformedGrad f c x)) x := fun x ↦ by
    have hf_pos : 0 < f x + c := by linarith [hfMin x]
    have hsqrt : HasDerivAt Real.sqrt (2 * Real.sqrt (f x + c))⁻¹ (f x + c) := by
      simpa only [one_div] using Real.hasDerivAt_sqrt hf_pos.ne'
    refine (hsqrt.comp_hasFDerivAt x ((hL.hasFDerivAt x).add_const c)).congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, transformedGrad_def, smul_eq_mul,
      real_inner_smul_left]
  have hgrad_bd : ∀ z, ‖transformedGrad f c z‖ ≤ Ginf / (2 * Fmin) := fun z ↦ by
    rw [transformedGrad_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
      ← div_eq_inv_mul]
    exact div_le_div₀ hGinf_nn (hG z) (by positivity)
      (mul_le_mul_of_nonneg_left (hF_ge z) two_pos.le)
  have hF_lip : ∀ x y, |F y - F x| ≤ Ginf / (2 * Fmin) * ‖x - y‖ := fun x y ↦ by
    have hbound : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
        ‖innerSL ℝ (transformedGrad f c z)‖ ≤ Ginf / (2 * Fmin) := fun z _ ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
        rw [innerSL_apply_apply, Real.norm_eq_abs]
        exact (abs_real_inner_le_norm (transformedGrad f c z) v).trans
          (mul_le_mul_of_nonneg_right (hgrad_bd z) (norm_nonneg v))
    have hmvt := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hfd z).hasFDerivWithinAt) hbound (mem_univ x) (mem_univ y)
    rw [Real.norm_eq_abs, norm_sub_rev y x] at hmvt; exact hmvt
  refine ⟨sqrtObjSmoothConst_nonneg hL.nonneg hpos, hfd, fun x y ↦ ?_⟩
  have hFx_pos : 0 < F x := hF_pos x
  have hFy_pos : 0 < F y := hF_pos y
  have hid_scalar : (2 * F x)⁻¹ = (F y - F x) / (2 * F x * F y) + (2 * F y)⁻¹ := by
    field_simp [hFx_pos.ne', hFy_pos.ne']; ring
  have hsplit : transformedGrad f c x - transformedGrad f c y =
      ((F y - F x) / (2 * F x * F y)) • gradient f x +
        (2 * F y)⁻¹ • (gradient f x - gradient f y) := by
    simp only [transformedGrad_def]
    change (2 * F x)⁻¹ • gradient f x - (2 * F y)⁻¹ • gradient f y = _
    rw [hid_scalar, add_smul, add_sub_assoc, ← smul_sub]
  have hterm1 : ‖((F y - F x) / (2 * F x * F y)) • gradient f x‖ ≤
      (2 * Fmin)⁻¹ * (Ginf ^ 2 / (2 * (fMin + c))) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * F x * F y)]
    have hden_ge : 2 * (fMin + c) ≤ 2 * F x * F y := by
      have hmul := mul_le_mul (hF_ge x) (hF_ge y) hFmin_pos.le hFx_pos.le
      nlinarith [hFmin_sq]
    have hfrac : |F y - F x| / (2 * F x * F y) ≤
        (Ginf / (2 * Fmin) * ‖x - y‖) / (2 * (fMin + c)) :=
      div_le_div₀ (by positivity) (hF_lip x y) (by positivity) hden_ge
    calc |F y - F x| / (2 * F x * F y) * ‖gradient f x‖
        ≤ ((Ginf / (2 * Fmin) * ‖x - y‖) / (2 * (fMin + c))) * Ginf :=
          mul_le_mul hfrac (hG x) (norm_nonneg _) (by positivity)
      _ = (2 * Fmin)⁻¹ * (Ginf ^ 2 / (2 * (fMin + c))) * ‖x - y‖ := by ring
  have hterm2 : ‖(2 * F y)⁻¹ • (gradient f x - gradient f y)‖ ≤
      (2 * Fmin)⁻¹ * L * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hinv : (2 * F y)⁻¹ ≤ (2 * Fmin)⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (hF_ge y) two_pos.le)
    calc (2 * F y)⁻¹ * ‖gradient f x - gradient f y‖
        ≤ (2 * Fmin)⁻¹ * (L * ‖x - y‖) :=
          mul_le_mul hinv (hL.lipschitz x y) (norm_nonneg _) (by positivity)
      _ = (2 * Fmin)⁻¹ * L * ‖x - y‖ := by ring
  calc ‖transformedGrad f c x - transformedGrad f c y‖
      ≤ ‖((F y - F x) / (2 * F x * F y)) • gradient f x‖ +
          ‖(2 * F y)⁻¹ • (gradient f x - gradient f y)‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ (2 * Fmin)⁻¹ * (Ginf ^ 2 / (2 * (fMin + c))) * ‖x - y‖ +
          (2 * Fmin)⁻¹ * L * ‖x - y‖ := add_le_add hterm1 hterm2
    _ = sqrtObjSmoothConst L Ginf fMin c * ‖x - y‖ := by rw [sqrtObjSmoothConst_def]; ring

end SqrtSmoothness

/-! ### Energy lower bound constants `D₁`, `D₂`, `D₃` -/

section Constants

/-- Step-size energy-deviation constant `D₁ = L_F n (f(θ₀) + c) / (1 - μ)^2` in Theorem 4.7
(lines 587 and 1759). -/
@[nolint defsWithUnderscore]
noncomputable def energyLowerConstD1 (n : ℕ) (L Ginf fMin c μ fθ₀c : ℝ) : ℝ :=
  sqrtObjSmoothConst L Ginf fMin c * (n : ℝ) * fθ₀c / (1 - μ) ^ 2

/-- Definitional unfolding of `energyLowerConstD1`. -/
theorem energyLowerConstD1_def (n : ℕ) (L Ginf fMin c μ fθ₀c : ℝ) :
    energyLowerConstD1 n L Ginf fMin c μ fθ₀c =
      sqrtObjSmoothConst L Ginf fMin c * (n : ℝ) * fθ₀c / (1 - μ) ^ 2 := by rfl

/-- Nonnegativity of `energyLowerConstD1` for `0 ≤ L`, `0 < fMin + c`, and `0 ≤ fθ₀c`. -/
theorem energyLowerConstD1_nonneg (n : ℕ) {L Ginf fMin c μ fθ₀c : ℝ}
    (hL : 0 ≤ L) (hpos : 0 < fMin + c) (hf0 : 0 ≤ fθ₀c) :
    0 ≤ energyLowerConstD1 n L Ginf fMin c μ fθ₀c := by
  rw [energyLowerConstD1_def]
  have hLF : 0 ≤ sqrtObjSmoothConst L Ginf fMin c := sqrtObjSmoothConst_nonneg hL hpos
  positivity

/-- Momentum energy-deviation constant `D₂ = (1 / 2) (1 + (1 - μ)^{-2}) n √(f(θ₀) + c)` in
Theorem 4.7 (lines 587 and 1759). -/
@[nolint defsWithUnderscore]
noncomputable def energyLowerConstD2 (n : ℕ) (μ fθ₀c : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + 1 / (1 - μ) ^ 2) * (n : ℝ) * Real.sqrt fθ₀c

/-- Definitional unfolding of `energyLowerConstD2`. -/
theorem energyLowerConstD2_def (n : ℕ) (μ fθ₀c : ℝ) :
    energyLowerConstD2 n μ fθ₀c =
      (1 / 2 : ℝ) * (1 + 1 / (1 - μ) ^ 2) * (n : ℝ) * Real.sqrt fθ₀c := by rfl

/-- Nonnegativity of `energyLowerConstD2`. -/
theorem energyLowerConstD2_nonneg (n : ℕ) (μ fθ₀c : ℝ) :
    0 ≤ energyLowerConstD2 n μ fθ₀c := by rw [energyLowerConstD2_def]; positivity

/-- Stochastic noise energy-deviation constant `D₃` in Theorem 4.7
(lines 588–589 and 1760):
`D₃ = (2 √a)⁻¹ + √(G_∞^2 / (4 a^3) + a⁻¹) (√(f(θ₀) + c) / (1 - μ)) √(η n T)`. -/
@[nolint defsWithUnderscore]
noncomputable def energyLowerConstD3 (n T : ℕ) (η μ a Ginf fθ₀c : ℝ) : ℝ :=
  1 / (2 * Real.sqrt a) +
    Real.sqrt (Ginf ^ 2 / (4 * a ^ 3) + 1 / a) * (Real.sqrt fθ₀c / (1 - μ)) *
      Real.sqrt (η * (n : ℝ) * (T : ℝ))

/-- Definitional unfolding of `energyLowerConstD3`. -/
theorem energyLowerConstD3_def (n T : ℕ) (η μ a Ginf fθ₀c : ℝ) :
    energyLowerConstD3 n T η μ a Ginf fθ₀c =
      1 / (2 * Real.sqrt a) +
        Real.sqrt (Ginf ^ 2 / (4 * a ^ 3) + 1 / a) * (Real.sqrt fθ₀c / (1 - μ)) *
          Real.sqrt (η * (n : ℝ) * (T : ℝ)) := by rfl

/-- Nonnegativity of `energyLowerConstD3` for `μ < 1`. -/
theorem energyLowerConstD3_nonneg (n T : ℕ) {η μ a Ginf fθ₀c : ℝ} (hμ1 : μ < 1) :
    0 ≤ energyLowerConstD3 n T η μ a Ginf fθ₀c := by
  rw [energyLowerConstD3_def]; have h1m : 0 < 1 - μ := sub_pos.mpr hμ1; positivity

end Constants

/-! ### Pathwise descent identities and algebraic estimates (Appendix F) -/

section PathwiseEstimates

/-- Exact step-sum identity for `∑_{t=0}^{T-1} ⟪v_t, θ_{t+1} - θ_t⟫` along `aegdmTraj`
(Appendix F lines 1652–1667). -/
private lemma aegdm_inner_transformedGrad_step_eq {n : ℕ}
    (fSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ} (hη : 0 ≤ η) (μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    let traj := aegdmTraj fSeq η μ c θ₀;
    ∑ t ∈ Finset.range T,
        ⟪transformedGrad (fSeq t) c (traj t).theta, (traj (t + 1)).theta - (traj t).theta⟫ =
      (∑ i : Fin n, (traj T).energy i) - (n : ℝ) * Real.sqrt (fSeq 0 θ₀ + c) -
        2 * μ * η * ∑ i : Fin n, ∑ t ∈ Finset.range T,
          (traj (t + 1)).energy i * transformedGrad (fSeq t) c (traj t).theta i *
            (traj t).momentum i := by
  intro traj
  let r t i := (traj t).energy i
  let m t i := (traj t).momentum i
  let v t i := transformedGrad (fSeq t) c (traj t).theta i
  have hstep : ∀ t (i : Fin n),
      v t i * ((traj (t + 1)).theta i - (traj t).theta i) =
        (r (t + 1) i - r t i) - 2 * μ * η * (r (t + 1) i * v t i * m t i) := by
    intro t i
    have hden_pos : 0 < 1 + 2 * η * (v t i) ^ 2 := by positivity
    have hr_rec : r (t + 1) i = r t i / (1 + 2 * η * (v t i) ^ 2) :=
      aegdmStep_energy (fSeq t) η μ c (traj t) i
    have hr_mul : r (t + 1) i * (1 + 2 * η * (v t i) ^ 2) = r t i := by
      rw [hr_rec, div_mul_cancel₀ _ hden_pos.ne']
    have hr_diff : r (t + 1) i - r t i = -(2 * η * r (t + 1) i * (v t i) ^ 2) := by linarith
    have hm_rec : m (t + 1) i = μ * m t i + v t i :=
      aegdmStep_momentum (fSeq t) η μ c (traj t) i
    have hθ_rec : (traj (t + 1)).theta i - (traj t).theta i =
        -(2 * η * r (t + 1) i * m (t + 1) i) := by
      have h1 : (traj (t + 1)).theta i = (traj t).theta i - 2 * η * r (t + 1) i * m (t + 1) i :=
        aegdmStep_theta (fSeq t) η μ c (traj t) i
      linarith
    rw [hθ_rec, hm_rec, hr_diff]
    ring
  have hinner : ∀ t,
      ⟪transformedGrad (fSeq t) c (traj t).theta, (traj (t + 1)).theta - (traj t).theta⟫ =
        ∑ i : Fin n, v t i * ((traj (t + 1)).theta i - (traj t).theta i) := fun t ↦ by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]; ring
  calc ∑ t ∈ Finset.range T,
          ⟪transformedGrad (fSeq t) c (traj t).theta, (traj (t + 1)).theta - (traj t).theta⟫
      = ∑ t ∈ Finset.range T, ∑ i : Fin n,
          ((r (t + 1) i - r t i) - 2 * μ * η * (r (t + 1) i * v t i * m t i)) :=
        Finset.sum_congr rfl fun t _ ↦ by
          rw [hinner t]; exact Finset.sum_congr rfl fun i _ ↦ hstep t i
    _ = ∑ i : Fin n, ∑ t ∈ Finset.range T,
          ((r (t + 1) i - r t i) - 2 * μ * η * (r (t + 1) i * v t i * m t i)) := Finset.sum_comm
    _ = (∑ i : Fin n, (r T i - r 0 i)) -
          2 * μ * η * ∑ i : Fin n, ∑ t ∈ Finset.range T, r (t + 1) i * v t i * m t i := by
        have h1 : ∀ i : Fin n,
            ∑ t ∈ Finset.range T,
                ((r (t + 1) i - r t i) - 2 * μ * η * (r (t + 1) i * v t i * m t i)) =
              (r T i - r 0 i) - 2 * μ * η * ∑ t ∈ Finset.range T, r (t + 1) i * v t i * m t i :=
          fun i ↦ by
            rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun t ↦ r t i) T, ← Finset.mul_sum]
        simp_rw [h1]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ i : Fin n, r T i) - (n : ℝ) * Real.sqrt (fSeq 0 θ₀ + c) -
          2 * μ * η * ∑ i : Fin n, ∑ t ∈ Finset.range T, r (t + 1) i * v t i * m t i := by
        rw [Finset.sum_sub_distrib]
        have hr0 : ∑ i : Fin n, r 0 i = (n : ℝ) * Real.sqrt (fSeq 0 θ₀ + c) := by
          have h0i : ∀ i : Fin n, r 0 i = Real.sqrt (fSeq 0 θ₀ + c) := fun i ↦ by
            simp only [r, traj, aegdmTraj_zero, AEGDMState.init_energy]
          simp_rw [h0i]
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [hr0]

/-- Pathwise momentum cross-term bound in Appendix F (lines 1744–1752):
`-2 μ η ∑_i ∑_t r_{t+1,i} v_{t,i} m_{t,i} ≤ μ * energyLowerConstD2 n μ (fSeq 0 θ₀ + c)`. -/
private lemma aegdm_energy_grad_momentum_cross_le {n : ℕ}
    (fSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ c : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) {θ₀ : EuclideanSpace ℝ (Fin n)} (h0 : 0 < fSeq 0 θ₀ + c) (T : ℕ) :
    let traj := aegdmTraj fSeq η μ c θ₀;
    -(2 * μ * η * ∑ i : Fin n, ∑ t ∈ Finset.range T,
        (traj (t + 1)).energy i * transformedGrad (fSeq t) c (traj t).theta i *
          (traj t).momentum i) ≤
      μ * energyLowerConstD2 n μ (fSeq 0 θ₀ + c) := by
  intro traj
  let r t i := (traj t).energy i
  let m t i := (traj t).momentum i
  let v t i := transformedGrad (fSeq t) c (traj t).theta i
  have hr_pos : ∀ s i, 0 < r s i := aegdm_energy_pos fSeq hη.le μ c h0
  have hr_anti : ∀ s i, r (s + 1) i ≤ r s i := aegdm_energy_succ_le fSeq hη.le μ c h0
  have h1m_pos : 0 < 1 - μ := sub_pos.mpr hμ1
  have hcross : ∀ i : Fin n,
      -(2 * ∑ t ∈ Finset.range T, r (t + 1) i * v t i * m t i) ≤
        coordEnergyGradSum fSeq c traj T i + coordEnergyMomentumSum traj T i := by
    intro i
    have hpt : ∀ t ∈ Finset.range T,
        -(2 * (r (t + 1) i * v t i * m t i)) ≤
          r (t + 1) i * (v t i) ^ 2 + r (t + 1) i * (m t i) ^ 2 := fun t _ ↦ by
      have hsq : 0 ≤ r (t + 1) i * (v t i + m t i) ^ 2 :=
        mul_nonneg (hr_pos (t + 1) i).le (sq_nonneg _)
      nlinarith
    have hshift : ∑ t ∈ Finset.range T, r (t + 1) i * (m t i) ^ 2 ≤
        coordEnergyMomentumSum traj T i := by
      have hle1 : ∑ t ∈ Finset.range T, r (t + 1) i * (m t i) ^ 2 ≤
          ∑ t ∈ Finset.range T, r t i * (m t i) ^ 2 :=
        Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (hr_anti t i) (sq_nonneg _)
      have hle2 : ∑ t ∈ Finset.range T, r t i * (m t i) ^ 2 ≤
          coordEnergyMomentumSum traj T i := by
        cases T with
        | zero => simp [coordEnergyMomentumSum_zero]
        | succ K =>
          rw [Finset.sum_range_succ', coordEnergyMomentumSum_succ]
          have hm0 : m 0 i = 0 := by
            simp only [m, traj, aegdmTraj_zero, AEGDMState.init_momentum, PiLp.zero_apply]
          simp only [hm0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            add_zero, coordEnergyMomentumSum_def]
          exact le_add_of_nonneg_right (mul_nonneg (hr_pos (K + 1) i).le (sq_nonneg _))
      exact hle1.trans hle2
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
    have hgrad_eq : ∑ t ∈ Finset.range T, r (t + 1) i * (v t i) ^ 2 =
        coordEnergyGradSum fSeq c traj T i := (coordEnergyGradSum_def fSeq c traj T i).symm
    linarith
  have hsum_all :
      -(2 * ∑ i : Fin n, ∑ t ∈ Finset.range T, r (t + 1) i * v t i * m t i) ≤
        (n : ℝ) * (Real.sqrt (fSeq 0 θ₀ + c) / (2 * η) +
          Real.sqrt (fSeq 0 θ₀ + c) / (2 * η * (1 - μ) ^ 2)) := by
    calc -(2 * ∑ i : Fin n, ∑ t ∈ Finset.range T, r (t + 1) i * v t i * m t i)
        = ∑ i : Fin n, -(2 * ∑ t ∈ Finset.range T, r (t + 1) i * v t i * m t i) := by
          rw [Finset.mul_sum, Finset.sum_neg_distrib]
      _ ≤ ∑ i : Fin n, (coordEnergyGradSum fSeq c traj T i + coordEnergyMomentumSum traj T i) :=
          Finset.sum_le_sum fun i _ ↦ hcross i
      _ ≤ ∑ _i : Fin n, (Real.sqrt (fSeq 0 θ₀ + c) / (2 * η) +
            Real.sqrt (fSeq 0 θ₀ + c) / (2 * η * (1 - μ) ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ add_le_add
            (aegdm_energy_grad_sum_le fSeq hη μ c θ₀ T i)
            (aegdm_energy_momentum_sum_bound fSeq hη hμ0 hμ1 c θ₀ T i)
      _ = (n : ℝ) * (Real.sqrt (fSeq 0 θ₀ + c) / (2 * η) +
            Real.sqrt (fSeq 0 θ₀ + c) / (2 * η * (1 - μ) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum_all (mul_nonneg hμ0 hη.le)
  have hlhs : μ * η * -(2 * ∑ i : Fin n, ∑ t ∈ Finset.range T, r (t + 1) i * v t i * m t i) =
      -(2 * μ * η * ∑ i : Fin n, ∑ t ∈ Finset.range T, r (t + 1) i * v t i * m t i) := by ring
  have hrhs : μ * η * ((n : ℝ) * (Real.sqrt (fSeq 0 θ₀ + c) / (2 * η) +
        Real.sqrt (fSeq 0 θ₀ + c) / (2 * η * (1 - μ) ^ 2))) =
      μ * energyLowerConstD2 n μ (fSeq 0 θ₀ + c) := by
    rw [energyLowerConstD2_def]; field_simp [hη.ne', h1m_pos.ne']
  linarith

/-- Combined pathwise upper bound for the `S₁` inner-product sum along `aegdmTraj`. -/
private lemma aegdm_inner_transformedGrad_step_le {n : ℕ}
    (fSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ c : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) {θ₀ : EuclideanSpace ℝ (Fin n)} (h0 : 0 < fSeq 0 θ₀ + c) (T : ℕ) :
    let traj := aegdmTraj fSeq η μ c θ₀;
    ∑ t ∈ Finset.range T,
        ⟪transformedGrad (fSeq t) c (traj t).theta, (traj (t + 1)).theta - (traj t).theta⟫ ≤
      (∑ i : Fin n, (traj T).energy i) - (n : ℝ) * Real.sqrt (fSeq 0 θ₀ + c) +
        μ * energyLowerConstD2 n μ (fSeq 0 θ₀ + c) := by
  intro traj
  have heq := aegdm_inner_transformedGrad_step_eq fSeq hη.le μ c θ₀ T
  have hcross := aegdm_energy_grad_momentum_cross_le fSeq hη hμ0 hμ1 h0 T
  dsimp only at heq hcross
  linarith

/-- Finite coordinate sum bound: in positive dimension `0 < n`, if every coordinate `x i ≤ M`,
then `∑ i, x i ≤ (⨅ i, x i) + (n - 1) * M`. -/
private lemma sum_le_ciInf_add_sub_one_mul {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {M : ℝ}
    (hx : ∀ i : Fin n, x i ≤ M) :
    ∑ i : Fin n, x i ≤ (⨅ i : Fin n, x i) + ((n : ℝ) - 1) * M := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  have hmin : x i₀ ≤ ⨅ i : Fin n, x i := le_ciInf fun i ↦ hi₀ i (Finset.mem_univ i)
  have hsplit : ∑ i : Fin n, x i = x i₀ + ∑ i ∈ Finset.univ.erase i₀, x i :=
    (Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)).symm
  have hrest : ∑ i ∈ Finset.univ.erase i₀, x i ≤ ((n : ℝ) - 1) * M := by
    calc ∑ i ∈ Finset.univ.erase i₀, x i
        ≤ ∑ _i ∈ Finset.univ.erase i₀, M := Finset.sum_le_sum fun i _ ↦ hx i
      _ = ((Finset.univ.erase i₀).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((n : ℝ) - 1) * M := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin, Nat.cast_sub hn,
            Nat.cast_one]
  linarith

/-- Algebraic simplification for the Cauchy–Schwarz `S₂` term in Appendix F (lines 1677–1737). -/
private lemma energyLowerBounds_s2_algebra {n T : ℕ} {η μ a Ginf σf σg fθ₀c : ℝ}
    (hη : 0 < η) (hμ1 : μ < 1) (ha : 0 < a) (hσf : 0 ≤ σf) (hσg : 0 ≤ σg) (hf0 : 0 ≤ fθ₀c) :
    Real.sqrt ((T : ℝ) * (Ginf ^ 2 / (8 * a ^ 3) * σf ^ 2 + 1 / (2 * a) * σg ^ 2)) *
        Real.sqrt (2 * η * (n : ℝ) / (1 - μ) ^ 2 * fθ₀c) ≤
      max σf σg * (Real.sqrt (Ginf ^ 2 / (4 * a ^ 3) + 1 / a) * (Real.sqrt fθ₀c / (1 - μ)) *
        Real.sqrt (η * (n : ℝ) * (T : ℝ))) := by
  set σ := max σf σg
  have hσ_nn : 0 ≤ σ := hσf.trans (le_max_left σf σg)
  have h1m_pos : 0 < 1 - μ := sub_pos.mpr hμ1
  have hCA_le : Ginf ^ 2 / (8 * a ^ 3) * σf ^ 2 + 1 / (2 * a) * σg ^ 2 ≤
      (Ginf ^ 2 / (8 * a ^ 3) + 1 / (2 * a)) * σ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσf (le_max_left σf σg) 2)
      (by positivity : 0 ≤ Ginf ^ 2 / (8 * a ^ 3))
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσg (le_max_right σf σg) 2)
      (by positivity : 0 ≤ 1 / (2 * a))
    linarith
  have hprod_le :
      (T : ℝ) * (Ginf ^ 2 / (8 * a ^ 3) * σf ^ 2 + 1 / (2 * a) * σg ^ 2) *
          (2 * η * (n : ℝ) / (1 - μ) ^ 2 * fθ₀c) ≤
        σ ^ 2 * (Ginf ^ 2 / (4 * a ^ 3) + 1 / a) * (fθ₀c / (1 - μ) ^ 2) *
          (η * (n : ℝ) * (T : ℝ)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCA_le (Nat.cast_nonneg T))
      (by positivity : 0 ≤ 2 * η * (n : ℝ) / (1 - μ) ^ 2 * fθ₀c)).trans_eq (by ring)
  calc Real.sqrt ((T : ℝ) * (Ginf ^ 2 / (8 * a ^ 3) * σf ^ 2 + 1 / (2 * a) * σg ^ 2)) *
          Real.sqrt (2 * η * (n : ℝ) / (1 - μ) ^ 2 * fθ₀c)
      = Real.sqrt ((T : ℝ) * (Ginf ^ 2 / (8 * a ^ 3) * σf ^ 2 + 1 / (2 * a) * σg ^ 2) *
          (2 * η * (n : ℝ) / (1 - μ) ^ 2 * fθ₀c)) := (Real.sqrt_mul (by positivity) _).symm
    _ ≤ Real.sqrt (σ ^ 2 * (Ginf ^ 2 / (4 * a ^ 3) + 1 / a) * (fθ₀c / (1 - μ) ^ 2) *
          (η * (n : ℝ) * (T : ℝ))) := Real.sqrt_le_sqrt hprod_le
    _ = Real.sqrt (σ ^ 2) * Real.sqrt (Ginf ^ 2 / (4 * a ^ 3) + 1 / a) *
          Real.sqrt (fθ₀c / (1 - μ) ^ 2) * Real.sqrt (η * (n : ℝ) * (T : ℝ)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity)]
    _ = σ * (Real.sqrt (Ginf ^ 2 / (4 * a ^ 3) + 1 / a) * (Real.sqrt fθ₀c / (1 - μ)) *
          Real.sqrt (η * (n : ℝ) * (T : ℝ))) := by
        rw [Real.sqrt_sq hσ_nn, Real.sqrt_div hf0 ((1 - μ) ^ 2), Real.sqrt_sq h1m_pos.le]; ring

end PathwiseEstimates

/-! ### Theorem 4.7 stochastic lower bound -/

section Theorem47

/-- Pointwise quadratic descent bound for `F(θ) = √(f(θ) + c)` using only `L`-smoothness of `f`
and global lower bound `fMin ≤ f θ` (`0 < fMin + c`), via concavity of `Real.sqrt` without
requiring a global gradient norm bound `‖∇f(x)‖ ≤ Ginf`. -/
private lemma sqrt_add_const_sub_le_of_hasLipschitzGrad {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L Ginf fMin c : ℝ}
    (hL : TauCeti.HasLipschitzGrad L f (gradient f))
    (hfMin : ∀ θ, fMin ≤ f θ) (hfMin_pos : 0 < fMin + c)
    (x y : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt (f y + c) - Real.sqrt (f x + c) ≤
      ⟪transformedGrad f c x, y - x⟫ + (sqrtObjSmoothConst L Ginf fMin c / 2) * ‖y - x‖ ^ 2 := by
  have hu_pos : 0 < f y + c := hfMin_pos.trans_le (by linarith [hfMin y])
  have hv_ge : fMin + c ≤ f x + c := by linarith [hfMin x]
  have hv_pos : 0 < f x + c := hfMin_pos.trans_le hv_ge
  have hFmin_pos : 0 < Real.sqrt (fMin + c) := Real.sqrt_pos.mpr hfMin_pos
  have hFx_ge : Real.sqrt (fMin + c) ≤ Real.sqrt (f x + c) := Real.sqrt_le_sqrt hv_ge
  have hFx_pos : 0 < Real.sqrt (f x + c) := hFmin_pos.trans_le hFx_ge
  have hconc : (Real.sqrt (f y + c) - Real.sqrt (f x + c)) * (2 * Real.sqrt (f x + c)) ≤
      (f y + c) - (f x + c) := by
    have hsq_u : Real.sqrt (f y + c) ^ 2 = f y + c := Real.sq_sqrt hu_pos.le
    have hsq_v : Real.sqrt (f x + c) ^ 2 = f x + c := Real.sq_sqrt hv_pos.le
    nlinarith [sq_nonneg (Real.sqrt (f y + c) - Real.sqrt (f x + c))]
  have hconc_div : Real.sqrt (f y + c) - Real.sqrt (f x + c) ≤
      ((f y + c) - (f x + c)) / (2 * Real.sqrt (f x + c)) :=
    (le_div_iff₀ (by positivity)).mpr hconc
  have hdesc := hL.apply_le_add_inner_add_div_norm_sq x y
  have h_rhs : ((f y + c) - (f x + c)) / (2 * Real.sqrt (f x + c)) ≤
      ⟪transformedGrad f c x, y - x⟫ + (L / (4 * Real.sqrt (f x + c))) * ‖y - x‖ ^ 2 := by
    have hnum : (f y + c) - (f x + c) ≤ ⟪gradient f x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2 := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ 2 * Real.sqrt (f x + c))
    refine hdiv.trans_eq ?_
    rw [transformedGrad_def, real_inner_smul_left]
    ring
  have hL_coeff : L / (4 * Real.sqrt (f x + c)) ≤ sqrtObjSmoothConst L Ginf fMin c / 2 := by
    have hL_le1 : L / (4 * Real.sqrt (f x + c)) ≤ L / (4 * Real.sqrt (fMin + c)) :=
      div_le_div_of_nonneg_left hL.nonneg (by positivity) (by linarith)
    have hG_nn : 0 ≤ Ginf ^ 2 / (2 * (fMin + c)) := by positivity
    have hL_le2 : L / (4 * Real.sqrt (fMin + c)) ≤
        (L + Ginf ^ 2 / (2 * (fMin + c))) / (4 * Real.sqrt (fMin + c)) :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right hG_nn) (by positivity)
    refine (hL_le1.trans hL_le2).trans_eq ?_
    rw [sqrtObjSmoothConst_def]
    ring
  have hnorm_nn : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
  nlinarith

/-- **Theorem 4.7 (Stochastic lower bound of `r_T`, Appendix F)**:
under Assumption 4.1 (`IsStochasticSmoothObj`), `0 < n` (positive dimension so `⨅ i : Fin n`
is nonempty), `0 < η`, `0 ≤ μ < 1`, trajectory-level lower bound
`0 < a ≤ fStoch (ξ_t ω) (θ_t ω) + c` (with `a ≤ fStoch (ξ_0 ω) θ₀ + c` at `t = 0`) and
stochastic gradient bound `‖∇f(θ_t ω; ξ_t ω)‖ ≤ Ginf` for `t < T`, and global lower bound
`fMin ≤ f θ` with `0 < fMin + c`, the minimum expected energy at iteration `T` satisfies
`max (√(fMin + c) - η D₁ - μ D₂ - max σf σg D₃) 0 ≤ ⨅ i, E[r_{T, i}]`. -/
theorem stochAegdm_energy_lower_bound {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : ℕ → Ω → Ξ) {η μ c L σg σf a Ginf fMin : ℝ}
    (hasp : IsStochasticSmoothObj f fStoch P ξ L σg σf) (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (ha : 0 < a) (θ₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ)
    (ha0 : ∀ ω, a ≤ fStoch (ξ 0 ω) θ₀ + c)
    (ha_stoch : ∀ t < T, ∀ ω,
      a ≤ fStoch (ξ t ω) (stochAegdmTraj fStoch η μ c θ₀ ξ t ω).theta + c)
    (hg_bdd : ∀ t < T, ∀ ω,
      ‖gradient (fStoch (ξ t ω)) (stochAegdmTraj fStoch η μ c θ₀ ξ t ω).theta‖ ≤ Ginf)
    (hfMin : ∀ θ, fMin ≤ f θ) (hfMin_pos : 0 < fMin + c) :
    max (Real.sqrt (fMin + c) -
          η * energyLowerConstD1 n L Ginf fMin c μ (f θ₀ + c) -
          μ * energyLowerConstD2 n μ (f θ₀ + c) -
          max σf σg * energyLowerConstD3 n T η μ a Ginf (f θ₀ + c)) 0 ≤
      ⨅ i : Fin n, ∫ ω, (stochAegdmTraj fStoch η μ c θ₀ ξ T ω).energy i ∂P := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h_omega : Nonempty Ω := by
    by_contra hne
    have he : IsEmpty Ω := not_nonempty_iff.mp hne
    have h1 := measure_univ (μ := P)
    rw [Set.univ_eq_empty_iff.mpr he, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := h_omega
  have hσg_nn : 0 ≤ σg := hasp.σg_nonneg
  have hσf_nn : 0 ≤ σf := hasp.σf_nonneg
  have hL : TauCeti.HasLipschitzGrad L f (gradient f) := hasp.hasLipschitzGrad
  have hξm : ∀ t, Measurable (ξ t) := hasp.measurable_sample
  have hindep : iIndepFun ξ P := hasp.iIndepFun
  have hf_unc : Measurable (Function.uncurry fStoch) := hasp.measurable_uncurry_fStoch
  have hg_unc : Measurable (Function.uncurry fun z θ ↦ gradient (fStoch z) θ) :=
    hasp.measurable_uncurry_gradient
  have hf0c_pos : 0 < f θ₀ + c := by linarith [hfMin θ₀]
  have h0_pos : ∀ ω, 0 < fStoch (ξ 0 ω) θ₀ + c := fun ω ↦ ha.trans_le (ha0 ω)
  have h1m_pos : 0 < 1 - μ := sub_pos.mpr hμ1
  set L_F := sqrtObjSmoothConst L Ginf fMin c
  have hLF_nn : 0 ≤ L_F := sqrtObjSmoothConst_nonneg hL.nonneg hfMin_pos
  let traj := stochAegdmTraj fStoch η μ c θ₀ ξ
  let θ t ω := (traj t ω).theta
  let r t ω i := (traj t ω).energy i
  let v t ω := transformedGrad (fStoch (ξ t ω)) c (θ t ω)
  let F0 ω := Real.sqrt (fStoch (ξ 0 ω) θ₀ + c)
  let cμ : ℝ := μ * ((1 / 2 : ℝ) * (1 + 1 / (1 - μ) ^ 2) * (n : ℝ))
  have hθ_m : ∀ t, Measurable (θ t) := fun t ↦
    (measurable_stochAegdmTraj_theta hf_unc hg_unc η μ c θ₀ ξ t).mono (sampleSigma_le hξm t) le_rfl
  have hr_m : ∀ t, Measurable (fun ω ↦ (traj t ω).energy) := fun t ↦
    (measurable_stochAegdmTraj_energy hf_unc hg_unc η μ c θ₀ ξ t).mono
      (sampleSigma_le hξm (max t 1)) le_rfl
  have hv_m : ∀ t, Measurable (v t) := fun t ↦
    measurable_stochAegdmTraj_transformedGrad hf_unc hg_unc η μ c θ₀ hξm t
  have hgradF_m : ∀ t, Measurable (fun ω ↦ transformedGrad f c (θ t ω)) := fun t ↦ by
    have hcont : Continuous (transformedGrad f c) :=
      ((continuous_const.mul (hL.continuous.add continuous_const).sqrt).inv₀ fun x ↦ by
        have hfx : 0 < Real.sqrt (f x + c) :=
          Real.sqrt_pos.mpr (hfMin_pos.trans_le (by linarith [hfMin x]))
        exact mul_ne_zero two_ne_zero hfx.ne').smul hL.continuous_grad
    exact hcont.measurable.comp (hθ_m t)
  have hr_pos : ∀ t ω i, 0 < r t ω i := fun t ω i ↦
    stochAegdmTraj_energy_pos fStoch hη.le μ c ξ (h0_pos ω) t i
  have hr_le_F0 : ∀ t ω i, r t ω i ≤ F0 ω := fun t ω i ↦
    stochAegdmTraj_energy_antitone fStoch hη.le μ c ξ (h0_pos ω) i (Nat.zero_le t)
  -- Nonnegativity branch of `max ... 0`:
  refine max_le ?_ (le_ciInf fun i ↦ integral_nonneg fun ω ↦ (hr_pos T ω i).le)
  -- Measurability & integrability of pathwise pieces (without any upper bound `B`):
  have hF0_int : Integrable F0 P :=
    integrable_sqrt_of_integrable_add (fun ω ↦ (h0_pos ω).le)
      ((hasp.integrable_fStoch 0 θ₀).add (integrable_const c))
  have hr_int : ∀ i : Fin n, Integrable (fun ω ↦ r T ω i) P := fun i ↦
    hF0_int.mono'
      (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hr_m T)
        ).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hr_pos T ω i).le]
        exact hr_le_F0 T ω i)
  have hf_traj_int : ∀ (t : ℕ) (x : Ω → EuclideanSpace ℝ (Fin n)),
      Measurable[sampleSigma ξ t] x →
      Integrable (fun ω ↦ (fStoch (ξ t ω) (x ω) - f (x ω)) ^ 2) P := by
    intro t x hx_m
    have hΦ_m : Measurable (fun p : EuclideanSpace ℝ (Fin n) × Ξ ↦
        (fStoch p.2 p.1 - f p.1) ^ 2) :=
      (((hf_unc.comp measurable_swap).sub (hL.continuous.measurable.comp measurable_fst)).pow_const
        2)
    have hΦ_int : ∀ y : EuclideanSpace ℝ (Fin n),
        Integrable (fun ω ↦ (fStoch (ξ t ω) y - f y) ^ 2) P := fun y ↦ by
      have hmem := (hasp.memLp_fStoch_sub t y).norm
      have hint := (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
      simpa only [Real.norm_eq_abs, sq_abs] using hint
    have hΦ_le : ∀ y : EuclideanSpace ℝ (Fin n),
        ∫ ω, (fStoch (ξ t ω) y - f y) ^ 2 ∂P ≤ σf ^ 2 := fun y ↦ by
      simpa only [sq_abs] using hasp.variance_fStoch_le t y
    exact (integral_prod_bound_of_indep hξm hindep hx_m hΦ_m (fun _ ↦ sq_nonneg _) hΦ_int
      (sq_nonneg σf) hΦ_le).1
  have hfStoch_traj_int : ∀ t < T, Integrable (fun ω ↦ fStoch (ξ t ω) (θ t ω)) P := fun t ht ↦ by
    have hθ_amb := hθ_m t
    have hdiff_mem : MemLp (fun ω ↦ fStoch (ξ t ω) (θ t ω) - f (θ t ω)) 2 P := by
      have hm : Measurable (fun ω ↦ fStoch (ξ t ω) (θ t ω) - f (θ t ω)) :=
        (hf_unc.comp ((hξm t).prodMk hθ_amb)).sub (hL.continuous.measurable.comp hθ_amb)
      exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
        (hf_traj_int t (θ t) (measurable_stochAegdmTraj_theta hf_unc hg_unc η μ c θ₀ ξ t))
    have hdiff_int : Integrable (fun ω ↦ fStoch (ξ t ω) (θ t ω) - f (θ t ω)) P :=
      hdiff_mem.integrable one_le_two
    have hf_det_int : Integrable (fun ω ↦ f (θ t ω)) P := by
      have htel : ∀ ω, θ t ω - θ₀ = ∑ s ∈ Finset.range t, (θ (s + 1) ω - θ s ω) := fun ω ↦ by
        have hsub := Finset.sum_range_sub (fun s ↦ θ s ω) t
        simpa [θ, traj, stochAegdmTraj_zero, AEGDMState.init_theta] using hsub.symm
      have hstep_int : ∀ s, Integrable (fun ω ↦ ‖θ (s + 1) ω - θ s ω‖ ^ 2) P := fun s ↦ by
        have hm_s : Measurable (fun ω ↦ ‖θ (s + 1) ω - θ s ω‖ ^ 2) :=
          (((hθ_m (s + 1)).sub (hθ_m s)).norm).pow_const 2
        refine (((hasp.integrable_fStoch 0 θ₀).add (integrable_const c)).const_mul
          (2 * η * (n : ℝ) / (1 - μ) ^ 2)).mono' hm_s.aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hsingle : ‖θ (s + 1) ω - θ s ω‖ ^ 2 ≤
            ∑ k ∈ Finset.range (s + 1), ‖θ (k + 1) ω - θ k ω‖ ^ 2 :=
          Finset.single_le_sum (f := fun k ↦ ‖θ (k + 1) ω - θ k ω‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self s))
        exact hsingle.trans
          (aegdm_step_sq_sum_le (fun k ↦ fStoch (ξ k ω)) hη hμ0 hμ1 c (h0_pos ω) (s + 1))
      have hdist_int : Integrable (fun ω ↦ ‖θ t ω - θ₀‖) P := by
        have hsum_int : Integrable (fun ω ↦ ∑ s ∈ Finset.range t, ‖θ (s + 1) ω - θ s ω‖) P :=
          integrable_finsetSum _ fun s _ ↦
            ((memLp_two_iff_integrable_sq
              (((hθ_m (s + 1)).sub (hθ_m s)).norm).aestronglyMeasurable).mpr
              (hstep_int s)).integrable one_le_two
        refine hsum_int.mono' (((hθ_amb.sub measurable_const).norm).aestronglyMeasurable)
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _), htel ω]
        exact norm_sum_le _ _
      have hdist_sq_int : Integrable (fun ω ↦ ‖θ t ω - θ₀‖ ^ 2) P := by
        have hm_sq : Measurable (fun ω ↦ ‖θ t ω - θ₀‖ ^ 2) :=
          ((hθ_amb.sub measurable_const).norm).pow_const 2
        have hsum_sq_int : Integrable (fun ω ↦
            (t : ℝ) * ∑ s ∈ Finset.range t, ‖θ (s + 1) ω - θ s ω‖ ^ 2) P :=
          (integrable_finsetSum _ fun s _ ↦ hstep_int s).const_mul (t : ℝ)
        refine hsum_sq_int.mono' hm_sq.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), htel ω]
        calc ‖∑ s ∈ Finset.range t, (θ (s + 1) ω - θ s ω)‖ ^ 2
            ≤ (∑ s ∈ Finset.range t, ‖θ (s + 1) ω - θ s ω‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ (t : ℝ) * ∑ s ∈ Finset.range t, ‖θ (s + 1) ω - θ s ω‖ ^ 2 := by
              have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t)
                (fun _ ↦ (1 : ℝ)) (fun s ↦ ‖θ (s + 1) ω - θ s ω‖)
              simpa [Finset.card_range] using hcs
      have hdom : Integrable (fun ω ↦ |fMin| + |f θ₀| + ‖gradient f θ₀‖ * ‖θ t ω - θ₀‖ +
          (L / 2) * ‖θ t ω - θ₀‖ ^ 2) P :=
        (((integrable_const (|fMin| + |f θ₀|)).add (hdist_int.const_mul _)).add
          (hdist_sq_int.const_mul _))
      refine hdom.mono' (hL.continuous.measurable.comp hθ_amb).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      have hlo : fMin ≤ f (θ t ω) := hfMin (θ t ω)
      have hhi : f (θ t ω) ≤ f θ₀ + ⟪gradient f θ₀, θ t ω - θ₀⟫ +
          (L / 2) * ‖θ t ω - θ₀‖ ^ 2 :=
        hL.apply_le_add_inner_add_div_norm_sq θ₀ (θ t ω)
      have hcs : ⟪gradient f θ₀, θ t ω - θ₀⟫ ≤ ‖gradient f θ₀‖ * ‖θ t ω - θ₀‖ :=
        real_inner_le_norm _ _
      have habs_min : -|fMin| ≤ f (θ t ω) := by linarith [neg_abs_le fMin]
      have habs_max : f (θ t ω) ≤ |f θ₀| + ‖gradient f θ₀‖ * ‖θ t ω - θ₀‖ +
          (L / 2) * ‖θ t ω - θ₀‖ ^ 2 := by linarith [le_abs_self (f θ₀)]
      have hc1 : 0 ≤ ‖gradient f θ₀‖ * ‖θ t ω - θ₀‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hc2 : 0 ≤ (L / 2) * ‖θ t ω - θ₀‖ ^ 2 :=
        mul_nonneg (div_nonneg hL.nonneg zero_le_two) (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [abs_nonneg (f θ₀), hc1, hc2], by linarith [abs_nonneg fMin]⟩
    have hadd := hdiff_int.add hf_det_int
    exact hadd.congr (Eventually.of_forall fun ω ↦ by simp [Pi.add_apply])
  let a_fn t ω i := transformedGrad f c (θ t ω) i - v t ω i
  let b_fn t ω i := θ (t + 1) ω i - θ t ω i
  have ha_m : ∀ t, Measurable (a_fn t) := fun t ↦
    measurable_pi_iff.mpr fun i ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hgradF_m t)).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hv_m t))
  have hb_m : ∀ t, Measurable (b_fn t) := fun t ↦
    measurable_pi_iff.mpr fun i ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hθ_m (t + 1))).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hθ_m t))
  have ha_sq_eq : ∀ t ω, ∑ i : Fin n, (a_fn t ω i) ^ 2 =
      ‖transformedGrad f c (θ t ω) - v t ω‖ ^ 2 := fun t ω ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [a_fn, PiLp.sub_apply]
  have hGinf_mean_ae : ∀ t < T, ∀ᵐ ω ∂P, ‖gradient f (θ t ω)‖ ≤ Ginf := fun t ht ↦
    stochAegdm_norm_gradient_le_ae hasp le_rfl
      (measurable_stochAegdmTraj_theta hf_unc hg_unc η μ c θ₀ ξ t) (hg_bdd t ht)
  have ha_int : ∀ t < T, Integrable (fun ω ↦ ∑ i : Fin n, (a_fn t ω i) ^ 2) P := fun t ht ↦ by
    have hGinf_nn : 0 ≤ Ginf := (norm_nonneg _).trans (hg_bdd t ht ω₀)
    have hm : Measurable (fun ω ↦ ∑ i : Fin n, (a_fn t ω i) ^ 2) :=
      Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp (ha_m t)).pow_const 2
    have ha_mean_ae : ∀ᵐ ω ∂P, a ≤ f (θ t ω) + c :=
      stochAegdm_add_const_ge_ae hasp le_rfl
        (measurable_stochAegdmTraj_theta hf_unc hg_unc η μ c θ₀ ξ t) (ha_stoch t ht)
        (hfStoch_traj_int t ht)
    refine (MemLp.of_bound hm.aestronglyMeasurable ((Ginf / Real.sqrt a) ^ 2) ?_).integrable le_rfl
    filter_upwards [ha_mean_ae, hGinf_mean_ae t ht] with ω ha_m_ω hG_m_ω
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ha_sq_eq]
    have hbd : ∀ (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
        a ≤ h x + c → ‖gradient h x‖ ≤ Ginf → ‖transformedGrad h c x‖ ≤ Ginf / (2 * Real.sqrt a) :=
      fun h x ha' hg' ↦ by
        rw [transformedGrad_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
          ← div_eq_inv_mul]
        exact div_le_div₀ hGinf_nn hg' (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha') two_pos.le)
    have htri : ‖transformedGrad f c (θ t ω) - v t ω‖ ≤ Ginf / Real.sqrt a :=
      (norm_sub_le _ _).trans <|
        (add_le_add (hbd f (θ t ω) ha_m_ω hG_m_ω)
          (hbd (fStoch (ξ t ω)) (θ t ω) (ha_stoch t ht ω)
            (hg_bdd t ht ω))).trans_eq (by ring)
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hb_step_int : ∀ t, Integrable (fun ω ↦ ‖θ (t + 1) ω - θ t ω‖ ^ 2) P := fun t ↦ by
    have hm_t : Measurable (fun ω ↦ ‖θ (t + 1) ω - θ t ω‖ ^ 2) :=
      (((hθ_m (t + 1)).sub (hθ_m t)).norm).pow_const 2
    refine (((hasp.integrable_fStoch 0 θ₀).add (integrable_const c)).const_mul
      (2 * η * (n : ℝ) / (1 - μ) ^ 2)).mono' hm_t.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsingle : ‖θ (t + 1) ω - θ t ω‖ ^ 2 ≤
        ∑ s ∈ Finset.range (t + 1), ‖θ (s + 1) ω - θ s ω‖ ^ 2 :=
      Finset.single_le_sum (f := fun s ↦ ‖θ (s + 1) ω - θ s ω‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self t))
    exact hsingle.trans (aegdm_step_sq_sum_le (fun s ↦ fStoch (ξ s ω)) hη hμ0 hμ1 c
      (h0_pos ω) (t + 1))
  have hb_sum_eq : ∀ ω, ∑ t ∈ Finset.range T, ∑ i : Fin n, (b_fn t ω i) ^ 2 =
      ∑ t ∈ Finset.range T, ‖θ (t + 1) ω - θ t ω‖ ^ 2 := fun ω ↦
    Finset.sum_congr rfl fun t _ ↦ by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [b_fn, PiLp.sub_apply]
  have hb_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ∑ i : Fin n, (b_fn t ω i) ^ 2) P := by
    simp_rw [hb_sum_eq]; exact integrable_finsetSum _ fun t _ ↦ hb_step_int t
  let S2_fn ω := ∑ t ∈ Finset.range T, |∑ i : Fin n, a_fn t ω i * b_fn t ω i|
  let mid_fn ω := (∑ i : Fin n, r T ω i) - (n : ℝ) * F0 ω + cμ * F0 ω
  let S3_fn ω := (L_F / 2) * ∑ t ∈ Finset.range T, ‖θ (t + 1) ω - θ t ω‖ ^ 2
  have hS2_int : Integrable S2_fn P := by
    have hm : Measurable S2_fn :=
      Finset.measurable_sum _ fun t _ ↦ continuous_abs.measurable.comp <|
        Finset.measurable_sum _ fun i _ ↦
        ((measurable_pi_apply i).comp (ha_m t)).mul ((measurable_pi_apply i).comp (hb_m t))
    have hdom := ((integrable_finsetSum (Finset.range T) fun t ht ↦
      ha_int t (Finset.mem_range.mp ht)).const_mul
      (1 / 2 : ℝ)).add (hb_int.const_mul (1 / 2 : ℝ))
    refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    have hstep_le : ∀ t ∈ Finset.range T, |∑ i : Fin n, a_fn t ω i * b_fn t ω i| ≤
        (1 / 2 : ℝ) * (∑ i : Fin n, (a_fn t ω i) ^ 2) +
        (1 / 2 : ℝ) * (∑ i : Fin n, (b_fn t ω i) ^ 2) := fun t _ ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul]
      nlinarith [sq_nonneg (|a_fn t ω i| - |b_fn t ω i|), sq_abs (a_fn t ω i), sq_abs (b_fn t ω i)]
    calc S2_fn ω
        ≤ ∑ t ∈ Finset.range T, ((1 / 2 : ℝ) * (∑ i : Fin n, (a_fn t ω i) ^ 2) +
            (1 / 2 : ℝ) * (∑ i : Fin n, (b_fn t ω i) ^ 2)) := Finset.sum_le_sum hstep_le
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
  -- Bound S₂ via Cauchy–Schwarz, Lemma A.3(v), and Theorem 4.5(i):
  have hA_le : ∀ t < T, ∫ ω, ∑ i : Fin n, (a_fn t ω i) ^ 2 ∂P ≤
      Ginf ^ 2 / (8 * a ^ 3) * σf ^ 2 + 1 / (2 * a) * σg ^ 2 := fun t ht ↦ by
    simp_rw [ha_sq_eq]
    have hg_sq_int : Integrable
        (fun ω ↦ ‖gradient (fStoch (ξ t ω)) (θ t ω) - gradient f (θ t ω)‖ ^ 2) P := by
      have hm_g : Measurable (fun ω ↦ gradient (fStoch (ξ t ω)) (θ t ω)) := by
        have hcomp : (fun ω ↦ gradient (fStoch (ξ t ω)) (θ t ω)) =
            (Function.uncurry fun z x ↦ gradient (fStoch z) x) ∘ fun ω ↦ (ξ t ω, θ t ω) := rfl
        rw [hcomp]; exact hg_unc.comp ((hξm t).prodMk (hθ_m t))
      refine (MemLp.of_bound
        (((hm_g.sub (hL.continuous_grad.measurable.comp (hθ_m t))).norm).pow_const
          2).aestronglyMeasurable
        ((2 * Ginf) ^ 2) ?_).integrable le_rfl
      filter_upwards [hGinf_mean_ae t ht] with ω hG_m_ω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖gradient (fStoch (ξ t ω)) (θ t ω) - gradient f (θ t ω)‖ ≤ 2 * Ginf :=
        (norm_sub_le _ _).trans <|
          (add_le_add (hg_bdd t ht ω) hG_m_ω).trans_eq (by ring)
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact stochAegdm_integral_norm_transformedGrad_sub_sq_le hasp ha le_rfl
      (measurable_stochAegdmTraj_theta hf_unc hg_unc η μ c θ₀ ξ t)
      (ha_stoch t ht) (hg_bdd t ht) (hfStoch_traj_int t ht)
      (hf_traj_int t (θ t) (measurable_stochAegdmTraj_theta hf_unc hg_unc η μ c θ₀ ξ t)) hg_sq_int
  have hB_le : ∫ ω, ∑ t ∈ Finset.range T, ∑ i : Fin n, (b_fn t ω i) ^ 2 ∂P ≤
      2 * η * (n : ℝ) / (1 - μ) ^ 2 * (f θ₀ + c) := by
    simp_rw [hb_sum_eq]
    rw [integral_finsetSum _ fun t _ ↦ hb_step_int t]
    exact stochAegdm_integral_step_sq_sum_le fStoch hη hμ0 hμ1 c h0_pos
      (hasp.integrable_fStoch 0 θ₀) hθ_m (hasp.integral_fStoch 0 θ₀) T
  let a_trunc : ℕ → Ω → Fin n → ℝ := fun t ω i ↦ if t < T then a_fn t ω i else 0
  have ha_trunc_m : ∀ t, Measurable (a_trunc t) := fun t ↦ by
    by_cases ht : t < T
    · simpa [a_trunc, ht] using ha_m t
    · simp [a_trunc, ht]
  have ha_trunc_int : ∀ t, Integrable (fun ω ↦ ∑ i : Fin n, (a_trunc t ω i) ^ 2) P := fun t ↦ by
    by_cases ht : t < T
    · simpa [a_trunc, ht] using ha_int t ht
    · simp [a_trunc, ht]
  have hS2_eq :
      S2_fn = fun ω ↦ ∑ t ∈ Finset.range T, |∑ i : Fin n, a_trunc t ω i * b_fn t ω i| := by
    ext ω
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp [a_trunc, Finset.mem_range.mp ht]
  have hS2_le : ∫ ω, S2_fn ω ∂P ≤
      max σf σg * (Real.sqrt (Ginf ^ 2 / (4 * a ^ 3) + 1 / a) *
        (Real.sqrt (f θ₀ + c) / (1 - μ)) * Real.sqrt (η * (n : ℝ) * (T : ℝ))) := by
    rw [hS2_eq]
    exact (integral_sum_abs_sum_mul_le (P := P) T ha_trunc_m hb_m ha_trunc_int hb_int
      (by positivity : 0 ≤ Ginf ^ 2 / (8 * a ^ 3) * σf ^ 2 + 1 / (2 * a) * σg ^ 2)
      (fun t ht ↦ by simpa [a_trunc, ht] using hA_le t ht) hB_le).trans
      (energyLowerBounds_s2_algebra hη hμ1 ha hσf_nn hσg_nn hf0c_pos.le)
  have hS3_le : ∫ ω, S3_fn ω ∂P ≤ η * energyLowerConstD1 n L Ginf fMin c μ (f θ₀ + c) := by
    have hstep_sum : ∫ ω, ∑ t ∈ Finset.range T, ‖θ (t + 1) ω - θ t ω‖ ^ 2 ∂P ≤
        2 * η * (n : ℝ) / (1 - μ) ^ 2 * (f θ₀ + c) := by simpa only [hb_sum_eq] using hB_le
    calc ∫ ω, S3_fn ω ∂P
        = (L_F / 2) * ∫ ω, ∑ t ∈ Finset.range T, ‖θ (t + 1) ω - θ t ω‖ ^ 2 ∂P :=
          integral_const_mul _ _
      _ ≤ (L_F / 2) * (2 * η * (n : ℝ) / (1 - μ) ^ 2 * (f θ₀ + c)) :=
          mul_le_mul_of_nonneg_left hstep_sum (by positivity)
      _ = η * energyLowerConstD1 n L Ginf fMin c μ (f θ₀ + c) := by
          rw [energyLowerConstD1_def]; ring
  have hF0_int_le : ∫ ω, F0 ω ∂P ≤ Real.sqrt (f θ₀ + c) := by
    have hle := stochAegdm_integral_sqrt_le (P := P) hasp (k := 0) (t := 0) le_rfl
      (measurable_const : Measurable[sampleSigma ξ 0] fun _ ↦ θ₀)
      (fun ω ↦ (h0_pos ω).le) (hasp.integrable_fStoch 0 θ₀) (integrable_const _)
    simpa only [integral_const, probReal_univ, one_smul] using hle
  have hF0_diff_le : Real.sqrt (f θ₀ + c) - ∫ ω, F0 ω ∂P ≤ max σf σg * (1 / (2 * Real.sqrt a)) := by
    have habs_le := stochAegdm_integral_abs_sqrt_sub_le (P := P) hasp ha (k := 0) (t := 0) le_rfl
      (measurable_const : Measurable[sampleSigma ξ 0] fun _ ↦ θ₀) ha0
      (hasp.integrable_fStoch 0 θ₀)
      (hf_traj_int 0 (fun _ ↦ θ₀) (measurable_const : Measurable[sampleSigma ξ 0] fun _ ↦ θ₀))
    have hsub : Real.sqrt (f θ₀ + c) - ∫ ω, F0 ω ∂P ≤ ∫ ω, |Real.sqrt (f θ₀ + c) - F0 ω| ∂P := by
      rw [show Real.sqrt (f θ₀ + c) - ∫ ω, F0 ω ∂P = ∫ ω, (Real.sqrt (f θ₀ + c) - F0 ω) ∂P by
        rw [integral_sub (integrable_const _) hF0_int, integral_const, probReal_univ, one_smul]]
      exact integral_mono ((integrable_const _).sub hF0_int)
        ((integrable_const _).sub hF0_int).abs fun ω ↦ le_abs_self _
    calc Real.sqrt (f θ₀ + c) - ∫ ω, F0 ω ∂P
        ≤ ∫ ω, |Real.sqrt (f θ₀ + c) - F0 ω| ∂P := hsub
      _ ≤ σf / (2 * Real.sqrt a) := habs_le
      _ ≤ max σf σg / (2 * Real.sqrt a) :=
          div_le_div_of_nonneg_right (le_max_left σf σg) (by positivity)
      _ = max σf σg * (1 / (2 * Real.sqrt a)) := by ring
  have hpath : ∀ ω, Real.sqrt (fMin + c) - Real.sqrt (f θ₀ + c) ≤
      (S2_fn ω + mid_fn ω) + S3_fn ω := fun ω ↦ by
    have hstep_des : ∀ t ∈ Finset.range T,
        Real.sqrt (f (θ (t + 1) ω) + c) - Real.sqrt (f (θ t ω) + c) ≤
          |∑ i : Fin n, a_fn t ω i * b_fn t ω i| + ⟪v t ω, θ (t + 1) ω - θ t ω⟫ +
            (L_F / 2) * ‖θ (t + 1) ω - θ t ω‖ ^ 2 := fun t _ ↦ by
      have hd := sqrt_add_const_sub_le_of_hasLipschitzGrad (Ginf := Ginf) hL hfMin hfMin_pos
        (θ t ω) (θ (t + 1) ω)
      have hsplit_ip : ⟪transformedGrad f c (θ t ω), θ (t + 1) ω - θ t ω⟫ =
          ⟪transformedGrad f c (θ t ω) - v t ω, θ (t + 1) ω - θ t ω⟫ +
            ⟪v t ω, θ (t + 1) ω - θ t ω⟫ := by rw [inner_sub_left]; ring
      have hip_eq : ⟪transformedGrad f c (θ t ω) - v t ω, θ (t + 1) ω - θ t ω⟫ =
          ∑ i : Fin n, a_fn t ω i * b_fn t ω i := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [a_fn, b_fn, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]; ring
      linarith [le_abs_self (∑ i : Fin n, a_fn t ω i * b_fn t ω i)]
    have hsum_des := Finset.sum_le_sum hstep_des
    rw [Finset.sum_range_sub (fun t ↦ Real.sqrt (f (θ t ω) + c)),
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_des
    have hθ0_eq : θ 0 ω = θ₀ := by
      simp only [θ, traj, stochAegdmTraj_zero, AEGDMState.init_theta]
    have hF_min : Real.sqrt (fMin + c) ≤ Real.sqrt (f (θ T ω) + c) :=
      Real.sqrt_le_sqrt (by linarith [hfMin (θ T ω)])
    have hS1_path := aegdm_inner_transformedGrad_step_le (fun s ↦ fStoch (ξ s ω))
      hη hμ0 hμ1 (h0_pos ω) T
    rw [energyLowerConstD2_def] at hS1_path
    have hS1_eq : ∑ t ∈ Finset.range T, ⟪v t ω, θ (t + 1) ω - θ t ω⟫ ≤ mid_fn ω := by
      refine (show ∑ t ∈ Finset.range T, ⟪v t ω, θ (t + 1) ω - θ t ω⟫ ≤
          (∑ i : Fin n, r T ω i) - (n : ℝ) * F0 ω +
            μ * ((1 / 2 : ℝ) * (1 + 1 / (1 - μ) ^ 2) * (n : ℝ) * F0 ω) from hS1_path).trans_eq ?_
      dsimp only [mid_fn, cμ]; ring
    rw [hθ0_eq] at hsum_des
    change Real.sqrt (fMin + c) - Real.sqrt (f θ₀ + c) ≤
      (∑ t ∈ Finset.range T, |∑ i : Fin n, a_fn t ω i * b_fn t ω i|) + mid_fn ω +
        (L_F / 2) * ∑ t ∈ Finset.range T, ‖θ (t + 1) ω - θ t ω‖ ^ 2
    linarith
  have hint_rsum : Integrable (fun ω ↦ ∑ i : Fin n, r T ω i) P :=
    integrable_finsetSum _ fun i _ ↦ hr_int i
  have hint_nF0 : Integrable (fun ω ↦ (n : ℝ) * F0 ω) P := hF0_int.const_mul _
  have hint_sub : Integrable (fun ω ↦ (∑ i : Fin n, r T ω i) - (n : ℝ) * F0 ω) P :=
    hint_rsum.sub hint_nF0
  have hint_cF0 : Integrable (fun ω ↦ cμ * F0 ω) P := hF0_int.const_mul _
  have hint_mid : Integrable mid_fn P := hint_sub.add hint_cF0
  have hint_S3 : Integrable S3_fn P := (integrable_finsetSum _ fun t _ ↦ hb_step_int t).const_mul _
  have hint_S2_mid : Integrable (fun ω ↦ S2_fn ω + mid_fn ω) P := hS2_int.add hint_mid
  have hint_eq : Real.sqrt (fMin + c) - Real.sqrt (f θ₀ + c) ≤
      (∫ ω, S2_fn ω ∂P + ∫ ω, mid_fn ω ∂P) + ∫ ω, S3_fn ω ∂P := by
    have h1 := integral_mono (integrable_const _) (hint_S2_mid.add hint_S3) hpath
    rw [integral_const, probReal_univ, one_smul] at h1
    have ha1 : ∫ ω, (S2_fn ω + mid_fn ω) + S3_fn ω ∂P =
        ∫ ω, (S2_fn ω + mid_fn ω) ∂P + ∫ ω, S3_fn ω ∂P :=
      integral_add (f := fun ω ↦ S2_fn ω + mid_fn ω) (g := S3_fn) hint_S2_mid hint_S3
    have ha2 : ∫ ω, (S2_fn ω + mid_fn ω) ∂P = ∫ ω, S2_fn ω ∂P + ∫ ω, mid_fn ω ∂P :=
      integral_add (f := S2_fn) (g := mid_fn) hS2_int hint_mid
    exact h1.trans_eq (ha1.trans (congrArg (· + ∫ ω, S3_fn ω ∂P) ha2))
  have hmid_val : ∫ ω, mid_fn ω ∂P =
      (∑ i : Fin n, ∫ ω, r T ω i ∂P) - (n : ℝ) * (∫ ω, F0 ω ∂P) + cμ * ∫ ω, F0 ω ∂P := by
    change ∫ ω, (((∑ i : Fin n, r T ω i) - (n : ℝ) * F0 ω) + cμ * F0 ω) ∂P = _
    rw [integral_add hint_sub hint_cF0, integral_sub hint_rsum hint_nF0,
      integral_finsetSum _ fun i _ ↦ hr_int i, integral_const_mul, integral_const_mul]
  rw [hmid_val] at hint_eq
  have hsum_r_le : ∑ i : Fin n, ∫ ω, r T ω i ∂P ≤
      (⨅ i : Fin n, ∫ ω, r T ω i ∂P) + ((n : ℝ) - 1) * ∫ ω, F0 ω ∂P :=
    sum_le_ciInf_add_sub_one_mul hn (fun i ↦ ∫ ω, r T ω i ∂P) fun i ↦
      integral_mono (hr_int i) hF0_int fun ω ↦ hr_le_F0 T ω i
  have hmom_le : cμ * ∫ ω, F0 ω ∂P ≤ μ * energyLowerConstD2 n μ (f θ₀ + c) := by
    rw [energyLowerConstD2_def]
    have hmul := mul_le_mul_of_nonneg_left hF0_int_le (by positivity : 0 ≤ cμ)
    dsimp only [cμ] at hmul ⊢; linarith
  have hD3_split : max σf σg * energyLowerConstD3 n T η μ a Ginf (f θ₀ + c) =
      max σf σg * (1 / (2 * Real.sqrt a)) +
        max σf σg * (Real.sqrt (Ginf ^ 2 / (4 * a ^ 3) + 1 / a) *
          (Real.sqrt (f θ₀ + c) / (1 - μ)) * Real.sqrt (η * (n : ℝ) * (T : ℝ))) := by
    rw [energyLowerConstD3_def]; ring
  linarith

end Theorem47

/-! ### Noiseless energy lower bound and positive threshold (Theorem 4.7 & Remark 4.8(2)) -/

section NoiselessThreshold

/-- Deterministic (noiseless) energy lower bound from Theorem 4.7:
for an `L`-smooth objective `f` with global lower bound `fMin ≤ f x` (`0 < fMin + c`) and
arbitrary `Ginf : ℝ`, every iterate of noiseless AEGDM satisfies
`√(fMin + c) - η D₁ - μ D₂ ≤ min_i r_{T,i}` (via concavity of `√·`, without any gradient norm
bound). -/
theorem aegdm_energy_lower_bound_noiseless {n : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {L Ginf fMin c η μ : ℝ}
    (hL : TauCeti.HasLipschitzGrad L f (gradient f)) (hη : 0 < η) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hfMin : ∀ x, fMin ≤ f x) (hpos : 0 < fMin + c)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    Real.sqrt (fMin + c) -
        η * energyLowerConstD1 n L Ginf fMin c μ (f θ₀ + c) -
        μ * energyLowerConstD2 n μ (f θ₀ + c) ≤
      minCoord (aegdmTraj (fun _ ↦ f) η μ c θ₀ T).energy := by
  let traj := aegdmTraj (fun _ ↦ f) η μ c θ₀
  have hf0_pos : 0 < f θ₀ + c := by linarith [hfMin θ₀]
  have h1m_pos : 0 < 1 - μ := sub_pos.mpr hμ1
  set L_F := sqrtObjSmoothConst L Ginf fMin c
  have hLF_nn : 0 ≤ L_F := sqrtObjSmoothConst_nonneg hL.nonneg hpos
  have hstep : ∀ t ∈ Finset.range T,
      Real.sqrt (f (traj (t + 1)).theta + c) - Real.sqrt (f (traj t).theta + c) ≤
        ⟪transformedGrad f c (traj t).theta, (traj (t + 1)).theta - (traj t).theta⟫ +
          (L_F / 2) * ‖(traj (t + 1)).theta - (traj t).theta‖ ^ 2 := fun t _ ↦
    sqrt_add_const_sub_le_of_hasLipschitzGrad (Ginf := Ginf) hL hfMin hpos
      (traj t).theta (traj (t + 1)).theta
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub (fun t ↦ Real.sqrt (f (traj t).theta + c)),
    Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hθ0_eq : (traj 0).theta = θ₀ := by simp only [traj, aegdmTraj_zero, AEGDMState.init_theta]
  rw [hθ0_eq] at hsum
  have hF_min : Real.sqrt (fMin + c) ≤ Real.sqrt (f (traj T).theta + c) :=
    Real.sqrt_le_sqrt (by linarith [hfMin (traj T).theta])
  have hS1 := aegdm_inner_transformedGrad_step_le (fun _ ↦ f) hη hμ0 hμ1 hf0_pos T
  have hS3 : (L_F / 2) * ∑ t ∈ Finset.range T, ‖(traj (t + 1)).theta - (traj t).theta‖ ^ 2 ≤
      η * energyLowerConstD1 n L Ginf fMin c μ (f θ₀ + c) := by
    calc (L_F / 2) * ∑ t ∈ Finset.range T, ‖(traj (t + 1)).theta - (traj t).theta‖ ^ 2
        ≤ (L_F / 2) * (2 * η * (n : ℝ) / (1 - μ) ^ 2 * (f θ₀ + c)) :=
          mul_le_mul_of_nonneg_left (aegdm_step_sq_sum_le (fun _ ↦ f) hη hμ0 hμ1 c hf0_pos T)
            (by positivity)
      _ = η * energyLowerConstD1 n L Ginf fMin c μ (f θ₀ + c) := by
          rw [energyLowerConstD1_def]; ring
  have hsum_r : ∑ i : Fin n, (traj T).energy i ≤
      minCoord (traj T).energy + ((n : ℝ) - 1) * Real.sqrt (f θ₀ + c) := by
    rw [minCoord_def]
    exact sum_le_ciInf_add_sub_one_mul hn (fun i ↦ (traj T).energy i) fun i ↦
      aegdm_energy_antitone (fun _ ↦ f) hη.le μ c hf0_pos i (Nat.zero_le T)
  dsimp only at hS1; linarith

/-- **Noiseless positive energy threshold (Eq. (4.8) in Theorem 4.7)**: if
`η D₁ + μ D₂ < √(fMin + c)`, then the asymptotic energy limits `rStar i = ⨅ t, r_{t, i}` satisfy
`0 < ⨅ i, rStar i` and `⨅ i, rStar i ≤ min_i r_{T, i}` for every iteration `T`. -/
theorem aegdm_energy_pos_lower_bound_of_noiseless {n : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {L Ginf fMin c η μ : ℝ}
    (hL : TauCeti.HasLipschitzGrad L f (gradient f)) (hη : 0 < η) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hfMin : ∀ x, fMin ≤ f x) (hpos : 0 < fMin + c)
    (θ₀ : EuclideanSpace ℝ (Fin n))
    (hstep : η * energyLowerConstD1 n L Ginf fMin c μ (f θ₀ + c) +
        μ * energyLowerConstD2 n μ (f θ₀ + c) < Real.sqrt (fMin + c)) :
    let rStar : Fin n → ℝ := fun i ↦ ⨅ t : ℕ, (aegdmTraj (fun _ ↦ f) η μ c θ₀ t).energy i
    0 < ⨅ i : Fin n, rStar i ∧
      ∀ T : ℕ, ⨅ i : Fin n, rStar i ≤ minCoord (aegdmTraj (fun _ ↦ f) η μ c θ₀ T).energy := by
  intro rStar
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hf0_pos : 0 < f θ₀ + c := by linarith [hfMin θ₀]
  set δ := Real.sqrt (fMin + c) -
    η * energyLowerConstD1 n L Ginf fMin c μ (f θ₀ + c) -
    μ * energyLowerConstD2 n μ (f θ₀ + c)
  have hδ_pos : 0 < δ := by linarith
  have hδ_le_rStar : ∀ i : Fin n, δ ≤ rStar i := fun i ↦ le_ciInf fun t ↦
    (aegdm_energy_lower_bound_noiseless hn f hL hη hμ0 hμ1 hfMin hpos θ₀ t).trans
      (minCoord_le _ i)
  refine ⟨hδ_pos.trans_le (le_ciInf hδ_le_rStar), fun T ↦ le_minCoord hn fun i ↦ ?_⟩
  have hle1 : ⨅ j : Fin n, rStar j ≤ rStar i :=
    ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i
  have hbdd : BddBelow (Set.range fun t : ℕ ↦ (aegdmTraj (fun _ ↦ f) η μ c θ₀ t).energy i) :=
    ⟨0, forall_mem_range.mpr fun t ↦ (aegdm_energy_pos (fun _ ↦ f) hη.le μ c hf0_pos t i).le⟩
  exact hle1.trans (ciInf_le hbdd T)

/-- **Remark 4.8(2) (AEGD noiseless positive energy threshold, `μ = 0`)**: for noiseless AEGD
(`aegdTraj`), if `η D₁ < √(fMin + c)`, then the asymptotic energy limits `rStar i = ⨅ t, r_{t, i}`
satisfy `0 < ⨅ i, rStar i` and `⨅ i, rStar i ≤ min_i r_{T, i}` for every iteration `T`. -/
theorem aegd_energy_pos_lower_bound_of_noiseless {n : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {L Ginf fMin c η : ℝ}
    (hL : TauCeti.HasLipschitzGrad L f (gradient f)) (hη : 0 < η)
    (hfMin : ∀ x, fMin ≤ f x) (hpos : 0 < fMin + c)
    (θ₀ : EuclideanSpace ℝ (Fin n))
    (hstep : η * energyLowerConstD1 n L Ginf fMin c 0 (f θ₀ + c) < Real.sqrt (fMin + c)) :
    let rStar : Fin n → ℝ := fun i ↦ ⨅ t : ℕ, (aegdTraj (fun _ ↦ f) η c θ₀ t).energy i
    0 < ⨅ i : Fin n, rStar i ∧
      ∀ T : ℕ, ⨅ i : Fin n, rStar i ≤ minCoord (aegdTraj (fun _ ↦ f) η c θ₀ T).energy := by
  have hstep' : η * energyLowerConstD1 n L Ginf fMin c 0 (f θ₀ + c) +
      (0 : ℝ) * energyLowerConstD2 n 0 (f θ₀ + c) < Real.sqrt (fMin + c) := by
    simpa only [zero_mul, add_zero] using hstep
  have hres := aegdm_energy_pos_lower_bound_of_noiseless hn f hL hη le_rfl zero_lt_one
    hfMin hpos θ₀ hstep'
  simpa only [aegdTraj_eq_aegdmTraj_zero] using hres

end NoiselessThreshold

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Non-vacuity witness for Section 4.3 on `EuclideanSpace ℝ (Fin 2)`: the non-convex smooth
bounded objective `f(θ) = 2 + (1 / 2) cos(θ₀) + (1 / 2) cos(θ₁)` with `c = 1`, `fMin = 1`,
`L = 1`, `Ginf = 1`, `η = 1 / 100`, `μ = 1 / 100`, and `θ₀ = !₂[1, 1]` satisfies every hypothesis
of `aegdm_energy_pos_lower_bound_of_noiseless` — including `¬ ConvexOn ℝ univ f` and the strict
threshold `η D₁ + μ D₂ < √(fMin + c)` — yielding a strictly positive asymptotic energy lower bound.
-/
theorem aegdm_energyLowerBounds_nontrivial_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun θ ↦ 2 + (1 / 2 : ℝ) * Real.cos (θ 0) + (1 / 2 : ℝ) * Real.cos (θ 1)
    let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let rStar : Fin 2 → ℝ :=
      fun i ↦ ⨅ t : ℕ, (aegdmTraj (fun _ ↦ f) (1 / 100) (1 / 100) 1 θ₀ t).energy i
    ¬ ConvexOn ℝ univ f ∧
      TauCeti.HasLipschitzGrad (1 : ℝ) f (gradient f) ∧
      (∀ x, ‖gradient f x‖ ≤ 1) ∧
      (∀ x, (1 : ℝ) ≤ f x) ∧
      ((1 / 100 : ℝ) * energyLowerConstD1 2 1 1 1 1 (1 / 100) (f θ₀ + 1) +
          (1 / 100 : ℝ) * energyLowerConstD2 2 (1 / 100) (f θ₀ + 1) < Real.sqrt (1 + 1)) ∧
      0 < ⨅ i : Fin 2, rStar i ∧
      ∀ T : ℕ, ⨅ i : Fin 2, rStar i ≤
        minCoord (aegdmTraj (fun _ ↦ f) (1 / 100) (1 / 100) 1 θ₀ T).energy := by
  intro f θ₀ rStar
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun θ ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ -(1 / 2 : ℝ) * Real.sin (θ i))
  have hproj : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ i)
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) x := fun i x ↦ by
    have heq : (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ i) =
        fun θ ↦ innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) θ := by
      ext θ
      simp [EuclideanSpace.inner_single_left]
    rw [heq]
    exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt
  have hfd : ∀ x : EuclideanSpace ℝ (Fin 2), HasFDerivAt f (innerSL ℝ (g x)) x := by
    intro x
    have hterm : ∀ i : Fin 2, HasFDerivAt
        (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * Real.cos (θ i))
        ((-(1 / 2 : ℝ) * Real.sin (x i)) • innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) x := by
      intro i
      have hcomp := ((Real.hasDerivAt_cos (x i)).const_mul (1 / 2 : ℝ)).comp_hasFDerivAt x
        (hproj i x)
      refine hcomp.congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
      ring
    refine (((hasFDerivAt_const (2 : ℝ) x).add (hterm 0)).add (hterm 1)).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul, zero_add]
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    change -(1 / 2 : ℝ) * Real.sin (x 0) * v 0 + -(1 / 2 : ℝ) * Real.sin (x 1) * v 1 =
      v 0 * (-(1 / 2 : ℝ) * Real.sin (x 0)) + v 1 * (-(1 / 2 : ℝ) * Real.sin (x 1))
    ring
  have hgrad_eq : ∀ x, gradient f x = g x := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (hfd x)).gradient
  have hsin_lip : ∀ u v : ℝ, |Real.sin u - Real.sin v| ≤ |u - v| := fun u v ↦ by
    have hmvt := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := Real.sin) (f' := fun t ↦ (Real.cos t) • ContinuousLinearMap.id ℝ ℝ)
      (fun t _ ↦ (Real.hasDerivAt_sin t).hasFDerivAt.hasFDerivWithinAt.congr_fderiv
        (by ext; simp [mul_comm]))
      (fun t _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          one_mul]
        exact mul_le_of_le_one_left (abs_nonneg w) (Real.abs_cos_le_one t))
      (mem_univ v) (mem_univ u)
    simpa only [Real.norm_eq_abs, one_mul] using hmvt
  have hL : TauCeti.HasLipschitzGrad (1 : ℝ) f (gradient f) := by
    refine ⟨zero_le_one, fun x ↦ by rw [hgrad_eq x]; exact hfd x, fun x y ↦ ?_⟩
    rw [hgrad_eq x, hgrad_eq y, one_mul]
    have hcoord : ∀ i : Fin 2, (g x i - g y i) ^ 2 ≤ (x i - y i) ^ 2 := fun i ↦ by
      have hstep := pow_le_pow_left₀ (abs_nonneg _) (hsin_lip (x i) (y i)) 2
      rw [sq_abs, sq_abs] at hstep
      change (-(1 / 2 : ℝ) * Real.sin (x i) - -(1 / 2 : ℝ) * Real.sin (y i)) ^ 2 ≤ _
      nlinarith [sq_nonneg (x i - y i)]
    have hsq : ‖g x - g y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [PiLp.sub_apply]; linarith [hcoord 0, hcoord 1]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hG : ∀ x, ‖gradient f x‖ ≤ 1 := fun x ↦ by
    rw [hgrad_eq x]; refine le_of_sq_le_sq ?_ zero_le_one
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (-(1 / 2 : ℝ) * Real.sin (x 0)) ^ 2 + (-(1 / 2 : ℝ) * Real.sin (x 1)) ^ 2 ≤ 1 ^ 2
    nlinarith [Real.sin_sq_le_one (x 0), Real.sin_sq_le_one (x 1)]
  have hfMin : ∀ x, (1 : ℝ) ≤ f x := fun x ↦ by
    dsimp only [f]; linarith [Real.neg_one_le_cos (x 0), Real.neg_one_le_cos (x 1)]
  have hnot_conv : ¬ ConvexOn ℝ univ f := fun hconv ↦ by
    let x : EuclideanSpace ℝ (Fin 2) := !₂[-Real.pi, 0]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[Real.pi, 0]
    have hineq := hconv.2 (mem_univ x) (mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = !₂[(0 : ℝ), 0] := by
      ext i; fin_cases i <;> simp [x, y]
    have hfx : f x = 2 := by dsimp only [f, x]; simp [Real.cos_neg, Real.cos_pi, Real.cos_zero]
    have hfy : f y = 2 := by dsimp only [f, y]; simp [Real.cos_pi, Real.cos_zero]
    have hf0 : f (!₂[(0 : ℝ), 0]) = 3 := by dsimp only [f]; simp [Real.cos_zero]; norm_num
    rw [hmid, hf0, hfx, hfy] at hineq; norm_num at hineq
  have hstep : (1 / 100 : ℝ) * energyLowerConstD1 2 1 1 1 1 (1 / 100) (f θ₀ + 1) +
      (1 / 100 : ℝ) * energyLowerConstD2 2 (1 / 100) (f θ₀ + 1) < Real.sqrt (1 + 1) := by
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt (1 + 1) := by
      rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
    have hf0_eq : f θ₀ + 1 = 3 + Real.cos 1 := by
      simp only [f, θ₀, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hf0_le : f θ₀ + 1 ≤ 4 := by linarith [Real.cos_le_one (1 : ℝ)]
    have hf0_nn : 0 ≤ f θ₀ + 1 := by linarith [hfMin θ₀]
    have hsqrt_f0 : Real.sqrt (f θ₀ + 1) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hLF_le : sqrtObjSmoothConst 1 1 1 1 ≤ 5 / 8 := by
      rw [sqrtObjSmoothConst_def]
      have hinv : (2 * Real.sqrt (1 + 1))⁻¹ ≤ (2 * (1 : ℝ))⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith)
      nlinarith
    have hD1_le : energyLowerConstD1 2 1 1 1 1 (1 / 100) (f θ₀ + 1) ≤ 10 := by
      rw [energyLowerConstD1_def]
      have h1 : sqrtObjSmoothConst 1 1 1 1 * ((2 : ℕ) : ℝ) ≤ (5 / 8 : ℝ) * 2 := by
        norm_num; linarith
      have hdiv := div_le_div₀ (by norm_num) (mul_le_mul h1 hf0_le hf0_nn (by norm_num))
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ (1 - (1 / 100 : ℝ)) ^ 2)
      linarith
    have hD2_le : energyLowerConstD2 2 (1 / 100) (f θ₀ + 1) ≤ 6 := by
      rw [energyLowerConstD2_def]
      have hmul := mul_le_mul
        (by norm_num : (1 / 2 : ℝ) * (1 + 1 / (1 - (1 / 100 : ℝ)) ^ 2) * ((2 : ℕ) : ℝ) ≤ 3)
        hsqrt_f0 (Real.sqrt_nonneg _) (by norm_num)
      linarith
    calc (1 / 100 : ℝ) * energyLowerConstD1 2 1 1 1 1 (1 / 100) (f θ₀ + 1) +
          (1 / 100 : ℝ) * energyLowerConstD2 2 (1 / 100) (f θ₀ + 1)
        ≤ (1 / 100 : ℝ) * 10 + (1 / 100 : ℝ) * 6 := by gcongr
      _ < 1 := by norm_num
      _ ≤ Real.sqrt (1 + 1) := hsqrt2
  have hpos_res := aegdm_energy_pos_lower_bound_of_noiseless (by norm_num : 0 < 2) f hL
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num : (0 : ℝ) ≤ 1 / 100)
    (by norm_num : (1 / 100 : ℝ) < 1) hfMin (by norm_num : (0 : ℝ) < 1 + 1) θ₀ hstep
  exact ⟨hnot_conv, hL, hG, hfMin, hstep, hpos_res.1, hpos_res.2⟩

end Witness
end Papers.arxiv_2203_12191
