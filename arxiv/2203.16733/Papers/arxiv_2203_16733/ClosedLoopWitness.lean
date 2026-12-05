module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cenk Demir, Shumon Koga, Miroslav Krstic,
   "Neuron Growth Output-Feedback Control by PDE Backstepping", arXiv:2203.16733,
   https://arxiv.org/abs/2203.16733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16733.ClosedLoopExponentialStability

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Joint Non-Vacuity Witness for Closed-Loop Stabilization (Theorem 2)

This module constructs an explicit non-degenerate trajectory witness
`exists_closedLoop_stability_witness` for `closedLoop_exponential_stability`
on the Table 1 biological parameters `biologicalParams`.

Using the exponentially decaying observer-error mode `decaying_observerError_mode` on
`biologicalParams` (`k₁ = 0`, `k₂ = 1`, `l₁ = 1`, `l₂ = 0.1`, `lam = 0.05`, `gamma₁ = D / a`)
with stationary plant state `(u ≡ 0, X ≡ 0)` and observer state
`(\hat{u}, \hat{X}) = (-u_tilde, -X_tilde)`, quantitative Gronwall and Mean Value Theorem bounds on
the controller companion-matrix ODE kernel `controllerPhiCorrected` together with the Intermediate
Value Theorem yield an admissible feedback parameter `gamma₂ ∈ [100000, 300000]` (`gamma₂ ≥ a / D`)
for which the feedback control input `outputFeedbackControlCorrected` vanishes identically while
`0 < closedLoopMeasure l u X u_hat X_hat 0`.

All results are proved under standard Lean axioms.

## Main declarations

* `exists_closedLoop_stability_witness`: joint non-vacuity witness on `biologicalParams` with
  non-zero initial closed-loop norm (`0 < closedLoopMeasure l u X u_hat X_hat 0`).

## Source correspondence

* `BIB_CDC21.tex`.
-/

public section

namespace Papers.arxiv_2203_16733

open Filter MeasureTheory Set
open scoped ContDiff Interval Matrix Topology

private lemma quad_nonneg_of_abs_le {a b x y : ℝ} (hb : |b| ≤ 2 * a) :
    0 ≤ a * x ^ 2 + b * x * y + a * y ^ 2 := by
  have hxy : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
  have hmul : -b * (x * y) ≤ a * (x ^ 2 + y ^ 2) := by
    calc -b * (x * y)
        ≤ |-b * (x * y)| := le_abs_self _
      _ = |b| * |x * y| := by rw [abs_mul, abs_neg]
      _ ≤ (2 * a) * ((x ^ 2 + y ^ 2) / 2) :=
          mul_le_mul hb hxy (abs_nonneg _) (by linarith [abs_nonneg b])
      _ = a * (x ^ 2 + y ^ 2) := by ring
  linarith

private lemma quad_nonneg_of_sq_le {a b c x y : ℝ} (ha : 0 < a) (hb : b ^ 2 ≤ 4 * a * c) :
    0 ≤ a * x ^ 2 + b * x * y + c * y ^ 2 := by
  have h : 0 ≤ (2 * a * x + b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg _))
  have hid : 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2) =
      (2 * a * x + b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 := by ring
  nlinarith

private lemma biologicalParams_fields_eq :
    biologicalParams.D = (10 : ℝ) * 10 ^ (-6 : ℤ) ∧
    biologicalParams.a = (1 : ℝ) * 10 ^ (-8 : ℤ) ∧
    biologicalParams.g = (5 : ℝ) * 10 ^ (-7 : ℤ) ∧
    biologicalParams.l_c = (4 : ℝ) * 10 ^ (-6 : ℤ) ∧
    biologicalParams.r_g = (1.783 : ℝ) * 10 ^ (-5 : ℤ) ∧
    biologicalParams.l_s = (12 : ℝ) * 10 ^ (-6 : ℤ) ∧
    biologicalParams.c_inf = 0.0119 ∧
    biologicalParams.beta = ((10 : ℝ) * 10 ^ (-6 : ℤ)) / ((4 : ℝ) * 10 ^ (-6 : ℤ)) ∧
    biologicalParams.a_tilde =
      ((1 : ℝ) * 10 ^ (-8 : ℤ) - (5 : ℝ) * 10 ^ (-7 : ℤ) * ((4 : ℝ) * 10 ^ (-6 : ℤ)) -
        (1.783 : ℝ) * 10 ^ (-5 : ℤ) * 0.0119 - 0.053 * ((4 : ℝ) * 10 ^ (-6 : ℤ))) /
      ((4 : ℝ) * 10 ^ (-6 : ℤ)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma biologicalParams_phi_bounds :
    let p := biologicalParams
    let φ := controllerPhiCorrected p 0 1
    ∀ y ∈ Icc (0 : ℝ) p.l_s,
      |φ (-y) 0 - Real.exp (-(p.beta / p.D) * y)| ≤ (7 / 100000 : ℝ) ∧
      |deriv φ (-y) 0 - (p.beta / p.D) * Real.exp (-(p.beta / p.D) * y)| ≤ 18 ∧
      |φ (-y) 1| ≤ 2 ∧
      |deriv φ (-y) 1| ≤ 6 := by
  intro p φ
  have hφ : ContDiff ℝ 2 φ := contDiff_controllerPhiCorrected p 0 1
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφd : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  let H₁ : ℝ := plantH p 1
  let F : ℝ → ℝ := fun y ↦ φ (-y) 0
  let Hfn : ℝ → ℝ := fun y ↦ φ (-y) 1
  let fp : ℝ → ℝ := fun y ↦ deriv φ (-y) 0
  let hp : ℝ → ℝ := fun y ↦ deriv φ (-y) 1
  let V : ℝ → ℝ := fun y ↦ fp y - (p.beta / p.D) * F y
  let Qfn : ℝ → ℝ := fun y ↦ hp y - H₁ * fp y
  have hF_d : ∀ y : ℝ, HasDerivAt F (-fp y) y := fun y ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ φ (-z)) (-deriv φ (-y)) y := by
      have h0 := (hφ1.differentiable one_ne_zero (-y)).hasDerivAt.scomp y (hasDerivAt_id y).neg
      simpa [Function.comp_def] using h0
    simpa [Function.comp_def, F, fp] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt
        y h1
  have hH_d : ∀ y : ℝ, HasDerivAt Hfn (-hp y) y := fun y ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ φ (-z)) (-deriv φ (-y)) y := by
      have h0 := (hφ1.differentiable one_ne_zero (-y)).hasDerivAt.scomp y (hasDerivAt_id y).neg
      simpa [Function.comp_def] using h0
    simpa [Function.comp_def, Hfn, hp] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt
        y h1
  have hfp_d : ∀ y : ℝ, HasDerivAt fp (-deriv (deriv φ) (-y) 0) y := fun y ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ deriv φ (-z)) (-deriv (deriv φ) (-y)) y := by
      have h0 := (hφd.differentiable one_ne_zero (-y)).hasDerivAt.scomp y (hasDerivAt_id y).neg
      simpa [Function.comp_def] using h0
    simpa [Function.comp_def, fp] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt
        y h1
  have hhp_d : ∀ y : ℝ, HasDerivAt hp (-deriv (deriv φ) (-y) 1) y := fun y ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ deriv φ (-z)) (-deriv (deriv φ) (-y)) y := by
      have h0 := (hφd.differentiable one_ne_zero (-y)).hasDerivAt.scomp y (hasDerivAt_id y).neg
      simpa [Function.comp_def] using h0
    simpa [Function.comp_def, hp] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt
        y h1
  have hD_ne : p.D ≠ 0 := p.hD.ne'
  have hfpp_eq : ∀ y : ℝ, p.D * deriv (deriv φ) (-y) 0 =
      (p.a + p.beta) * fp y + (p.a_tilde + p.g - p.a * p.beta / p.D) * F y + p.r_g * Hfn y := by
    intro y
    have hode := controllerPhiCorrected_ode p 0 1 (-y) ![1, 0]
    change p.D * dotProduct (deriv (deriv φ) (-y)) ![1, 0] -
        p.a * dotProduct (deriv φ (-y)) ![1, 0] -
        p.g * dotProduct (φ (-y)) ![1, 0] =
        dotProduct (φ (-y)) (plantA p *ᵥ ![1, 0]) -
          dotProduct (deriv φ (-y) - (p.a / p.D) • φ (-y)) (plantB p) *
            dotProduct (plantH p) ![1, 0] at hode
    have h1 : dotProduct (deriv (deriv φ) (-y)) ![1, 0] = deriv (deriv φ) (-y) 0 := by
      simp [dotProduct, Fin.sum_univ_two]
    have h2 : dotProduct (deriv φ (-y)) ![1, 0] = fp y := by
      simp [dotProduct, Fin.sum_univ_two, fp]
    have h3 : dotProduct (φ (-y)) ![1, 0] = F y := by
      simp [dotProduct, Fin.sum_univ_two, F]
    have h4 : dotProduct (φ (-y)) (plantA p *ᵥ ![1, 0]) =
        p.a_tilde * F y + p.r_g * Hfn y := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, F, Hfn]; ring
    have h5 : dotProduct (deriv φ (-y) - (p.a / p.D) • φ (-y)) (plantB p) =
        -p.beta * (fp y - (p.a / p.D) * F y) := by
      simp [dotProduct, Fin.sum_univ_two, fp, F]; ring
    have h6 : dotProduct (plantH p) ![1, 0] = 1 := by
      simp [dotProduct, Fin.sum_univ_two]
    rw [h1, h2, h3, h4, h5, h6] at hode
    field_simp [hD_ne] at hode ⊢
    linarith only [hode]
  have hhpp_eq : ∀ y : ℝ, p.D * deriv (deriv φ) (-y) 1 =
      p.a * hp y + p.g * Hfn y + H₁ * p.beta * (fp y - (p.a / p.D) * F y) := by
    intro y
    have hode := controllerPhiCorrected_ode p 0 1 (-y) ![0, 1]
    change p.D * dotProduct (deriv (deriv φ) (-y)) ![0, 1] -
        p.a * dotProduct (deriv φ (-y)) ![0, 1] -
        p.g * dotProduct (φ (-y)) ![0, 1] =
        dotProduct (φ (-y)) (plantA p *ᵥ ![0, 1]) -
          dotProduct (deriv φ (-y) - (p.a / p.D) • φ (-y)) (plantB p) *
            dotProduct (plantH p) ![0, 1] at hode
    have h1 : dotProduct (deriv (deriv φ) (-y)) ![0, 1] = deriv (deriv φ) (-y) 1 := by
      simp [dotProduct, Fin.sum_univ_two]
    have h2 : dotProduct (deriv φ (-y)) ![0, 1] = hp y := by
      simp [dotProduct, Fin.sum_univ_two, hp]
    have h3 : dotProduct (φ (-y)) ![0, 1] = Hfn y := by
      simp [dotProduct, Fin.sum_univ_two, Hfn]
    have h4 : dotProduct (φ (-y)) (plantA p *ᵥ ![0, 1]) = 0 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have h5 : dotProduct (deriv φ (-y) - (p.a / p.D) • φ (-y)) (plantB p) =
        -p.beta * (fp y - (p.a / p.D) * F y) := by
      simp [dotProduct, Fin.sum_univ_two, fp, F]; ring
    have h6 : dotProduct (plantH p) ![0, 1] = H₁ := by
      simp [dotProduct, Fin.sum_univ_two, H₁]
    rw [h1, h2, h3, h4, h5, h6] at hode
    field_simp [hD_ne] at hode ⊢
    linarith only [hode]
  have hV_d : ∀ y : ℝ, HasDerivAt V
      (-(p.a / p.D) * V y - ((p.a_tilde + p.g) / p.D) * F y - (p.r_g / p.D) * Hfn y) y := by
    intro y
    refine ((hfp_d y).sub ((hF_d y).const_mul (p.beta / p.D))).congr_deriv ?_
    have h1 : deriv (deriv φ) (-y) 0 =
        ((p.a + p.beta) * fp y + (p.a_tilde + p.g - p.a * p.beta / p.D) * F y + p.r_g * Hfn y) /
          p.D := (eq_div_iff p.hD.ne').mpr (by simpa [mul_comm] using hfpp_eq y)
    rw [h1]
    dsimp only [V]
    field_simp [hD_ne]
    ring
  have hQ_d : ∀ y : ℝ, HasDerivAt Qfn
      (-(p.a / p.D) * Qfn y + (H₁ * (p.a_tilde + p.g) / p.D) * F y +
        (H₁ * (p.r_g / p.D) - p.g / p.D) * Hfn y) y := by
    intro y
    refine ((hhp_d y).sub ((hfp_d y).const_mul H₁)).congr_deriv ?_
    have h1 : deriv (deriv φ) (-y) 0 =
        ((p.a + p.beta) * fp y + (p.a_tilde + p.g - p.a * p.beta / p.D) * F y + p.r_g * Hfn y) /
          p.D := (eq_div_iff p.hD.ne').mpr (by simpa [mul_comm] using hfpp_eq y)
    have h2 : deriv (deriv φ) (-y) 1 =
        (p.a * hp y + p.g * Hfn y + H₁ * p.beta * (fp y - (p.a / p.D) * F y)) / p.D :=
      (eq_div_iff p.hD.ne').mpr (by simpa [mul_comm] using hhpp_eq y)
    rw [h1, h2]
    dsimp only [Qfn]
    field_simp [hD_ne]
    ring
  have hF_d2 : ∀ y : ℝ, HasDerivAt F (-(p.beta / p.D) * F y - V y) y := fun y ↦
    (hF_d y).congr_deriv (by dsimp only [V]; ring)
  have hH_d2 : ∀ y : ℝ, HasDerivAt Hfn
      (-Qfn y - H₁ * (p.beta / p.D) * F y - H₁ * V y) y := fun y ↦
    (hH_d y).congr_deriv (by dsimp only [Qfn, V]; ring)
  let uV : ℝ → ℝ := fun y ↦ V y / 100
  let W : ℝ → ℝ := fun y ↦ F y ^ 2 + Hfn y ^ 2 + uV y ^ 2 + Qfn y ^ 2
  have hW_cont : Continuous W :=
    ((((continuous_iff_continuousAt.mpr fun y ↦ (hF_d y).continuousAt).pow 2).add
      ((continuous_iff_continuousAt.mpr fun y ↦ (hH_d y).continuousAt).pow 2)).add
      (((continuous_iff_continuousAt.mpr fun y ↦
        (hV_d y).continuousAt).div_const 100).pow 2)).add
      ((continuous_iff_continuousAt.mpr fun y ↦ (hQ_d y).continuousAt).pow 2)
  have hF0 : F 0 = 1 := by
    dsimp only [F, φ]; rw [neg_zero, controllerPhiCorrected_zero]; simp
  have hH0 : Hfn 0 = H₁ := by
    dsimp only [Hfn, φ, H₁]; rw [neg_zero, controllerPhiCorrected_zero]
  have hfp0 : fp 0 = p.beta / p.D := by
    simp [fp, φ, deriv_controllerPhiCorrected_zero, dotProduct, Fin.sum_univ_two]
    ring
  have hhp0 : hp 0 = 1 + (p.beta / p.D) * H₁ := by
    simp [hp, φ, deriv_controllerPhiCorrected_zero, dotProduct, Fin.sum_univ_two, H₁]
    ring
  have hV0 : V 0 = 0 := by dsimp [V]; rw [hfp0, hF0]; ring
  have hQ0 : Qfn 0 = 1 := by dsimp [Qfn]; rw [hhp0, hfp0]; ring
  obtain ⟨hD_eq, ha_eq, hg_eq, hlc_eq, hrg_eq, hls_eq, hcinf_eq, hbeta_eq, hat_eq⟩ :=
    biologicalParams_fields_eq
  have hW_d : ∀ y : ℝ, ∃ W' : ℝ, HasDerivAt W W' y ∧ W' ≤ 12 * W y := by
    intro y
    have h1 := (hF_d2 y).pow 2
    have h2 := (hH_d2 y).pow 2
    have h3 := ((hV_d y).div_const 100).pow 2
    have h4 := (hQ_d y).pow 2
    refine ⟨_, ((h1.add h2).add h3).add h4, ?_⟩
    set fx := F y
    set hx := Hfn y
    set vx := uV y
    set qx := Qfn y
    have hVx : V y = 100 * vx := by dsimp [vx, uV]; ring
    rw [hVx]
    have hq1 : 0 ≤ 1000 * fx ^ 2 + (200 + 2 * ((p.a_tilde + p.g) / (100 * p.D))) * fx * vx +
        3 * vx ^ 2 := by
      refine quad_nonneg_of_sq_le (by norm_num) ?_
      rw [hD_eq, hg_eq, hat_eq]; norm_num
    have hq2 : 0 ≤ 1 * hx ^ 2 + (200 * H₁ + 2 * (p.r_g / (100 * p.D))) * hx * vx + 1 * vx ^ 2 := by
      refine quad_nonneg_of_abs_le ?_
      dsimp only [H₁]; rw [plantH_apply, hD_eq, ha_eq, hg_eq, hlc_eq, hcinf_eq, hrg_eq]; norm_num
    have hq3 : 0 ≤ 2 * hx ^ 2 + (2 - 2 * (H₁ * (p.r_g / p.D) - p.g / p.D)) * hx * qx +
        2 * qx ^ 2 := by
      refine quad_nonneg_of_abs_le ?_
      dsimp only [H₁]; rw [plantH_apply, hD_eq, ha_eq, hg_eq, hlc_eq, hcinf_eq, hrg_eq]; norm_num
    have hq4 : 0 ≤ 10 * fx ^ 2 + (2 * H₁ * (p.beta / p.D)) * fx * hx + 3 * hx ^ 2 := by
      refine quad_nonneg_of_sq_le (by norm_num) ?_
      dsimp only [H₁]
      rw [plantH_apply, hD_eq, ha_eq, hg_eq, hlc_eq, hcinf_eq, hbeta_eq]; norm_num
    have hq5 : 0 ≤ 2 * fx ^ 2 + (-2 * (H₁ * (p.a_tilde + p.g) / p.D)) * fx * qx + 1 * qx ^ 2 := by
      refine quad_nonneg_of_sq_le (by norm_num) ?_
      dsimp only [H₁]
      rw [plantH_apply, hD_eq, ha_eq, hg_eq, hlc_eq, hcinf_eq, hat_eq]; norm_num
    have hq_sq : 0 ≤ 499000 * fx ^ 2 + 6 * hx ^ 2 +
        (8 + 2 * (p.a / p.D)) * vx ^ 2 + (9 + 2 * (p.a / p.D)) * qx ^ 2 := by
      have haD : 0 ≤ p.a / p.D := div_nonneg p.ha.le p.hD.le
      positivity
    have hid : 12 * (fx ^ 2 + hx ^ 2 + vx ^ 2 + qx ^ 2) -
        (2 * fx * (-(p.beta / p.D) * fx - 100 * vx) +
          2 * hx * (-qx - H₁ * (p.beta / p.D) * fx - H₁ * (100 * vx)) +
          2 * vx * ((-(p.a / p.D) * (100 * vx) - ((p.a_tilde + p.g) / p.D) * fx -
            (p.r_g / p.D) * hx) / 100) +
          2 * qx * (-(p.a / p.D) * qx + (H₁ * (p.a_tilde + p.g) / p.D) * fx +
            (H₁ * (p.r_g / p.D) - p.g / p.D) * hx)) =
        (1000 * fx ^ 2 + (200 + 2 * ((p.a_tilde + p.g) / (100 * p.D))) * fx * vx + 3 * vx ^ 2) +
        (1 * hx ^ 2 + (200 * H₁ + 2 * (p.r_g / (100 * p.D))) * hx * vx + 1 * vx ^ 2) +
        (2 * hx ^ 2 + (2 - 2 * (H₁ * (p.r_g / p.D) - p.g / p.D)) * hx * qx + 2 * qx ^ 2) +
        (10 * fx ^ 2 + (2 * H₁ * (p.beta / p.D)) * fx * hx + 3 * hx ^ 2) +
        (2 * fx ^ 2 + (-2 * (H₁ * (p.a_tilde + p.g) / p.D)) * fx * qx + 1 * qx ^ 2) +
        (499000 * fx ^ 2 + 6 * hx ^ 2 +
          (8 + 2 * (p.a / p.D)) * vx ^ 2 + (9 + 2 * (p.a / p.D)) * qx ^ 2) := by
      have hbd_eq : p.beta / p.D = 250000 := by
        rw [hD_eq, hbeta_eq]; norm_num
      have hsub_eq : (1000 : ℝ) * fx ^ 2 - (-(p.beta / p.D) * (fx ^ 2 * 2)) =
          (1000 + 499000 + 1000) * fx ^ 2 := by
        rw [hbd_eq]; ring
      calc 12 * (fx ^ 2 + hx ^ 2 + vx ^ 2 + qx ^ 2) -
            (2 * fx * (-(p.beta / p.D) * fx - 100 * vx) +
              2 * hx * (-qx - H₁ * (p.beta / p.D) * fx - H₁ * (100 * vx)) +
              2 * vx * ((-(p.a / p.D) * (100 * vx) - ((p.a_tilde + p.g) / p.D) * fx -
                (p.r_g / p.D) * hx) / 100) +
              2 * qx * (-(p.a / p.D) * qx + (H₁ * (p.a_tilde + p.g) / p.D) * fx +
                (H₁ * (p.r_g / p.D) - p.g / p.D) * hx))
          = (1000 * fx ^ 2 + (200 + 2 * ((p.a_tilde + p.g) / (100 * p.D))) * fx * vx +
              3 * vx ^ 2) +
            (1 * hx ^ 2 + (200 * H₁ + 2 * (p.r_g / (100 * p.D))) * hx * vx + 1 * vx ^ 2) +
            (2 * hx ^ 2 + (2 - 2 * (H₁ * (p.r_g / p.D) - p.g / p.D)) * hx * qx + 2 * qx ^ 2) +
            (10 * fx ^ 2 + (2 * H₁ * (p.beta / p.D)) * fx * hx + 3 * hx ^ 2) +
            (2 * fx ^ 2 + (-2 * (H₁ * (p.a_tilde + p.g) / p.D)) * fx * qx + 1 * qx ^ 2) +
            ((-1000 * fx ^ 2 - (-(p.beta / p.D) * (fx ^ 2 * 2))) + 6 * hx ^ 2 +
              (8 + 2 * (p.a / p.D)) * vx ^ 2 + (9 + 2 * (p.a / p.D)) * qx ^ 2) := by ring
        _ = (1000 * fx ^ 2 + (200 + 2 * ((p.a_tilde + p.g) / (100 * p.D))) * fx * vx +
              3 * vx ^ 2) +
            (1 * hx ^ 2 + (200 * H₁ + 2 * (p.r_g / (100 * p.D))) * hx * vx + 1 * vx ^ 2) +
            (2 * hx ^ 2 + (2 - 2 * (H₁ * (p.r_g / p.D) - p.g / p.D)) * hx * qx + 2 * qx ^ 2) +
            (10 * fx ^ 2 + (2 * H₁ * (p.beta / p.D)) * fx * hx + 3 * hx ^ 2) +
            (2 * fx ^ 2 + (-2 * (H₁ * (p.a_tilde + p.g) / p.D)) * fx * qx + 1 * qx ^ 2) +
            (499000 * fx ^ 2 + 6 * hx ^ 2 +
              (8 + 2 * (p.a / p.D)) * vx ^ 2 + (9 + 2 * (p.a / p.D)) * qx ^ 2) := by
            linarith only [hsub_eq]
    dsimp only [W]
    linarith only [hq1, hq2, hq3, hq4, hq5, hq_sq, hid]
  classical
  let W' : ℝ → ℝ := fun y ↦ Classical.choose (hW_d y)
  have hW_gron : ∀ y ∈ Icc (0 : ℝ) p.l_s, W y ≤ (9 / 4 : ℝ) := by
    intro y hy
    have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := W) (V' := W') (a := (0 : ℝ)) (lam := (-12 : ℝ))
      hW_cont.continuousOn
      (fun s _ ↦ (Classical.choose_spec (hW_d s)).1.hasDerivWithinAt)
      (fun s _ ↦ by simpa using (Classical.choose_spec (hW_d s)).2)
      hy.1
    rw [sub_zero, neg_neg] at hgr
    have hW0_le : W 0 ≤ (20001 / 10000 : ℝ) := by
      dsimp only [W, uV]
      rw [hF0, hH0, hV0, hQ0]
      dsimp only [H₁]
      rw [plantH_apply, hD_eq, ha_eq, hg_eq, hlc_eq, hcinf_eq]
      norm_num
    have hy0 : 0 ≤ y := hy.1
    have hyls : y ≤ (12 : ℝ) * 10 ^ (-6 : ℤ) := by
      have h := hy.2
      rwa [hls_eq] at h
    have hls_num : (12 : ℝ) * 10 ^ (-6 : ℤ) = (12 / 1000000 : ℝ) := by norm_num
    have hyls' : y ≤ (12 / 1000000 : ℝ) := hyls.trans_eq hls_num
    have hexp_le : Real.exp (12 * y) ≤ 1 / (1 - 12 * y) :=
      Real.exp_bound_div_one_sub_of_interval (by linarith only [hy0]) (by linarith only [hyls'])
    have hexp_num : (1 : ℝ) / (1 - 12 * y) ≤ (10002 / 10000 : ℝ) := by
      have hden_pos : (0 : ℝ) < 1 - 12 * y := by linarith only [hyls']
      rw [div_le_iff₀ hden_pos]
      linarith only [hyls']
    calc W y ≤ W 0 * Real.exp (12 * y) := hgr
      _ ≤ (20001 / 10000 : ℝ) * (10002 / 10000 : ℝ) :=
          mul_le_mul hW0_le (hexp_le.trans hexp_num) (Real.exp_pos _).le (by norm_num)
      _ ≤ (9 / 4 : ℝ) := by norm_num
  have hcomp_bd : ∀ y ∈ Icc (0 : ℝ) p.l_s,
      |F y| ≤ (3 / 2 : ℝ) ∧ |Hfn y| ≤ (3 / 2 : ℝ) ∧ |V y| ≤ 150 ∧ |Qfn y| ≤ (3 / 2 : ℝ) := by
    intro y hy
    have hW := hW_gron y hy
    have h1 : F y ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      dsimp only [W] at hW
      linarith only [hW, sq_nonneg (Hfn y), sq_nonneg (uV y), sq_nonneg (Qfn y)]
    have h2 : Hfn y ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      dsimp only [W] at hW
      linarith only [hW, sq_nonneg (F y), sq_nonneg (uV y), sq_nonneg (Qfn y)]
    have h3 : uV y ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      dsimp only [W] at hW
      linarith only [hW, sq_nonneg (F y), sq_nonneg (Hfn y), sq_nonneg (Qfn y)]
    have h4 : Qfn y ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      dsimp only [W] at hW
      linarith only [hW, sq_nonneg (F y), sq_nonneg (Hfn y), sq_nonneg (uV y)]
    have habs : ∀ z : ℝ, z ^ 2 ≤ (3 / 2 : ℝ) ^ 2 → |z| ≤ (3 / 2 : ℝ) := fun z hz ↦ by
      have h := Real.sqrt_le_sqrt hz
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by norm_num)] at h
    have huV : |uV y| ≤ (3 / 2 : ℝ) := habs _ h3
    have hV_abs : |V y| ≤ 150 := by
      rw [show V y = 100 * uV y by dsimp [uV]; ring, abs_mul, abs_of_pos (by norm_num)]
      linarith only [huV]
    exact ⟨habs _ h1, habs _ h2, hV_abs, habs _ h4⟩
  have hV_bd : ∀ y ∈ Icc (0 : ℝ) p.l_s, |V y| ≤ (1 / 5 : ℝ) := by
    intro y hy
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := V)
      (f' := fun s ↦ -(p.a / p.D) * V s - ((p.a_tilde + p.g) / p.D) * F s - (p.r_g / p.D) * Hfn s)
      (C := (16000 : ℝ))
      (fun s _ ↦ (hV_d s).hasDerivWithinAt)
      (fun s hs ↦ by
        obtain ⟨hFs, hHs, hVs, _⟩ := hcomp_bd s hs
        rw [Real.norm_eq_abs]
        have htri : |-(p.a / p.D) * V s - ((p.a_tilde + p.g) / p.D) * F s - (p.r_g / p.D) * Hfn s| ≤
            (p.a / p.D) * |V s| + |((p.a_tilde + p.g) / p.D)| * |F s| +
              (p.r_g / p.D) * |Hfn s| := by
          have hsub1 := abs_sub (-(p.a / p.D) * V s - ((p.a_tilde + p.g) / p.D) * F s)
            ((p.r_g / p.D) * Hfn s)
          have hsub2 := abs_sub (-(p.a / p.D) * V s) (((p.a_tilde + p.g) / p.D) * F s)
          rw [abs_mul, abs_of_pos (div_pos p.hr_g p.hD)] at hsub1
          rw [abs_mul, abs_neg, abs_of_pos (div_pos p.ha p.hD), abs_mul] at hsub2
          linarith only [hsub1, hsub2]
        have haD_le : (p.a / p.D) * |V s| ≤ (1 / 1000 : ℝ) * 150 := by
          have heq : p.a / p.D = (1 / 1000 : ℝ) := by rw [hD_eq, ha_eq]; norm_num
          rw [heq]; linarith only [hVs]
        have hat_le : |((p.a_tilde + p.g) / p.D)| * |F s| ≤ (10355 : ℝ) * (3 / 2 : ℝ) := by
          have hle : |((p.a_tilde + p.g) / p.D)| ≤ 10355 := by
            rw [hD_eq, hg_eq, hat_eq]; norm_num
          exact mul_le_mul hle hFs (abs_nonneg _) (by norm_num)
        have hrg_le : (p.r_g / p.D) * |Hfn s| ≤ (2 : ℝ) * (3 / 2 : ℝ) := by
          have hle : p.r_g / p.D ≤ 2 := by rw [hD_eq, hrg_eq]; norm_num
          exact mul_le_mul hle hHs (abs_nonneg _) (by norm_num)
        linarith only [htri, haD_le, hat_le, hrg_le])
      (convex_Icc 0 p.l_s) ⟨le_rfl, p.hl_s.le⟩ hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hV0, sub_zero, sub_zero, abs_of_nonneg hy.1] at hmvt
    have hmul : (16000 : ℝ) * y ≤ (16000 : ℝ) * p.l_s :=
      mul_le_mul_of_nonneg_left hy.2 (by norm_num)
    have hls_val : (16000 : ℝ) * p.l_s ≤ (1 / 5 : ℝ) := by rw [hls_eq]; norm_num
    exact hmvt.trans (hmul.trans hls_val)
  let G : ℝ → ℝ := fun y ↦ Real.exp ((p.beta / p.D) * y) * F y - 1
  have hG0 : G 0 = 0 := by simp [G, hF0]
  have hG_d : ∀ y : ℝ, HasDerivAt G (-Real.exp ((p.beta / p.D) * y) * V y) y := fun y ↦ by
    have he : HasDerivAt (fun z : ℝ ↦ Real.exp ((p.beta / p.D) * z))
        ((p.beta / p.D) * Real.exp ((p.beta / p.D) * y)) y := by
      simpa [mul_comm] using ((hasDerivAt_id y).const_mul (p.beta / p.D)).exp
    exact ((he.mul (hF_d2 y)).sub_const 1).congr_deriv (by ring)
  have hG_bd : ∀ y ∈ Icc (0 : ℝ) p.l_s, |G y| ≤ (7 / 100000 : ℝ) := by
    intro y hy
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := G) (f' := fun s ↦ -Real.exp ((p.beta / p.D) * s) * V s) (C := (27 / 5 : ℝ))
      (fun s _ ↦ (hG_d s).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp ((p.beta / p.D) * s) ≤ 27 := by
          have hs2 : s ≤ (12 / 1000000 : ℝ) := by
            have h := hs.2
            have hls_num : (12 : ℝ) * 10 ^ (-6 : ℤ) = (12 / 1000000 : ℝ) := by norm_num
            exact h.trans_eq (hls_eq.trans hls_num)
          have harg : (p.beta / p.D) * s ≤ (1 + 1 + 1 : ℝ) := by
            have hbd : p.beta / p.D = 250000 := by rw [hD_eq, hbeta_eq]; norm_num
            rw [hbd]
            linarith only [hs2]
          calc Real.exp ((p.beta / p.D) * s)
              ≤ Real.exp (1 + 1 + 1 : ℝ) := Real.exp_le_exp.mpr harg
            _ = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [Real.exp_add, Real.exp_add]
            _ ≤ 3 * 3 * 3 :=
                mul_le_mul (mul_le_mul Real.exp_one_lt_three.le Real.exp_one_lt_three.le
                  (Real.exp_pos _).le (by norm_num)) Real.exp_one_lt_three.le
                  (Real.exp_pos _).le (by norm_num)
            _ = 27 := by norm_num
        have hVs : |V s| ≤ (1 / 5 : ℝ) := hV_bd s hs
        exact (mul_le_mul hexp_le hVs (abs_nonneg _) (by norm_num)).trans_eq (by ring))
      (convex_Icc 0 p.l_s) ⟨le_rfl, p.hl_s.le⟩ hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hG0, sub_zero, sub_zero, abs_of_nonneg hy.1] at hmvt
    have hmul : (27 / 5 : ℝ) * y ≤ (27 / 5 : ℝ) * p.l_s :=
      mul_le_mul_of_nonneg_left hy.2 (by norm_num)
    have hls_val : (27 / 5 : ℝ) * p.l_s ≤ (7 / 100000 : ℝ) := by rw [hls_eq]; norm_num
    exact hmvt.trans (hmul.trans hls_val)
  intro y hy
  obtain ⟨_, hHy, _, hQy⟩ := hcomp_bd y hy
  have hVy := hV_bd y hy
  have hGy := hG_bd y hy
  have hF_diff : F y - Real.exp (-(p.beta / p.D) * y) =
      Real.exp (-(p.beta / p.D) * y) * G y := by
    dsimp only [G]
    rw [mul_sub, ← mul_assoc, ← Real.exp_add, show -(p.beta / p.D) * y + (p.beta / p.D) * y =
      0 by ring,
      Real.exp_zero, one_mul, mul_one]
  have hF_err : |F y - Real.exp (-(p.beta / p.D) * y)| ≤ (7 / 100000 : ℝ) := by
    rw [hF_diff, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le1 : Real.exp (-(p.beta / p.D) * y) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg (div_nonneg p.hbeta.le p.hD.le) hy.1)
    calc Real.exp (-(p.beta / p.D) * y) * |G y|
        ≤ 1 * |G y| := mul_le_mul_of_nonneg_right hexp_le1 (abs_nonneg _)
      _ = |G y| := one_mul _
      _ ≤ (7 / 100000 : ℝ) := hGy
  have hbd : p.beta / p.D = 250000 := by rw [hD_eq, hbeta_eq]; norm_num
  have hfp_err : |fp y - (p.beta / p.D) * Real.exp (-(p.beta / p.D) * y)| ≤ 18 := by
    have heq : fp y - (p.beta / p.D) * Real.exp (-(p.beta / p.D) * y) =
        (p.beta / p.D) * (F y - Real.exp (-(p.beta / p.D) * y)) + V y := by
      dsimp only [V]; ring
    rw [heq]
    have htri := abs_add_le ((p.beta / p.D) * (F y - Real.exp (-(p.beta / p.D) * y))) (V y)
    rw [abs_mul, abs_of_pos (div_pos p.hbeta p.hD)] at htri
    have hmul : (p.beta / p.D) * |F y - Real.exp (-(p.beta / p.D) * y)| ≤
        250000 * (7 / 100000 : ℝ) := by
      calc (p.beta / p.D) * |F y - Real.exp (-(p.beta / p.D) * y)|
          ≤ (p.beta / p.D) * (7 / 100000 : ℝ) :=
              mul_le_mul_of_nonneg_left hF_err (div_nonneg p.hbeta.le p.hD.le)
        _ = 250000 * (7 / 100000 : ℝ) := by rw [hbd]
    linarith only [htri, hmul, hVy]
  have hhp_bd : |hp y| ≤ 6 := by
    have heq : hp y = Qfn y + H₁ * (fp y - (p.beta / p.D) * Real.exp (-(p.beta / p.D) * y)) +
        H₁ * (p.beta / p.D) * Real.exp (-(p.beta / p.D) * y) := by
      dsimp only [Qfn]; ring
    rw [heq]
    have h1 : |Qfn y| ≤ (3 / 2 : ℝ) := hQy
    have hH1_abs : |H₁| ≤ (1 / 80000 : ℝ) := by
      dsimp only [H₁]; rw [plantH_apply, hD_eq, ha_eq, hg_eq, hlc_eq, hcinf_eq]; norm_num
    have h2 : |H₁ * (fp y - (p.beta / p.D) * Real.exp (-(p.beta / p.D) * y))| ≤
        (1 / 80000 : ℝ) * 18 := by
      rw [abs_mul]; exact mul_le_mul hH1_abs hfp_err (abs_nonneg _) (by norm_num)
    have hexp1 : Real.exp (-(p.beta / p.D) * y) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg (div_nonneg p.hbeta.le p.hD.le) hy.1)
    have h3 : |H₁ * (p.beta / p.D) * Real.exp (-(p.beta / p.D) * y)| ≤
        (1 / 80000 : ℝ) * 250000 * 1 := by
      rw [abs_mul, abs_mul, abs_of_pos (div_pos p.hbeta p.hD), abs_of_pos (Real.exp_pos _)]
      have hmul1 : |H₁| * (p.beta / p.D) ≤ (1 / 80000 : ℝ) * 250000 := by
        calc |H₁| * (p.beta / p.D)
            ≤ (1 / 80000 : ℝ) * (p.beta / p.D) :=
                mul_le_mul_of_nonneg_right hH1_abs (div_nonneg p.hbeta.le p.hD.le)
          _ = (1 / 80000 : ℝ) * 250000 := by rw [hbd]
      exact mul_le_mul hmul1 hexp1 (Real.exp_pos _).le (by norm_num)
    have htri1 := abs_add_le
      (Qfn y + H₁ * (fp y - (p.beta / p.D) * Real.exp (-(p.beta / p.D) * y)))
      (H₁ * (p.beta / p.D) * Real.exp (-(p.beta / p.D) * y))
    have htri2 := abs_add_le (Qfn y)
      (H₁ * (fp y - (p.beta / p.D) * Real.exp (-(p.beta / p.D) * y)))
    linarith only [htri1, htri2, h1, h2, h3]
  exact ⟨hF_err, hfp_err, hHy.trans (by norm_num), hhp_bd⟩

private lemma biologicalParams_exp_integral_bounds :
    let p := biologicalParams
    let α : ℝ := p.a / (2 * p.D)
    let k : ℝ := Real.pi / p.l_s
    let ψ : ℝ → ℝ := fun x ↦ Real.exp (α * x) * (k * Real.cos (k * x) - α * Real.sin (k * x))
    let c : ℝ := dotProduct (plantH p) (fun i : Fin 2 ↦ if i = 0 then 1 else p.r_g) / ψ p.l_s
    let u₀ : ℝ → ℝ := fun y ↦ -(c * ψ y)
    (49 / 1000 : ℝ) ≤ Real.exp (-(p.beta / p.D) * p.l_s) ∧
    Real.exp (-(p.beta / p.D) * p.l_s) ≤ (51 / 1000 : ℝ) ∧
    (9999 / 10000 : ℝ) ≤ u₀ 0 ∧ u₀ 0 ≤ 1 ∧
    (∀ y ∈ Icc (0 : ℝ) p.l_s, |u₀ y| ≤ 2) ∧
    (499 / 1000 : ℝ) ≤ (p.beta / p.D) * ∫ y in (0 : ℝ)..p.l_s,
      Real.exp (-(p.beta / p.D) * y) * u₀ y ∧
    (p.beta / p.D) * ∫ y in (0 : ℝ)..p.l_s,
      Real.exp (-(p.beta / p.D) * y) * u₀ y ≤ (502 / 1000 : ℝ) := by
  intro p α k ψ c u₀
  obtain ⟨hD_eq, ha_eq, hg_eq, hlc_eq, hrg_eq, hls_eq, hcinf_eq, hbeta_eq, _⟩ :=
    biologicalParams_fields_eq
  have hexp_neg3 : (49 / 1000 : ℝ) ≤ Real.exp (-(p.beta / p.D) * p.l_s) ∧
      Real.exp (-(p.beta / p.D) * p.l_s) ≤ (51 / 1000 : ℝ) := by
    have heq : -(p.beta / p.D) * p.l_s = (-1 : ℝ) + (-1 : ℝ) + (-1 : ℝ) := by
      rw [hD_eq, hbeta_eq, hls_eq]; norm_num
    rw [heq, Real.exp_add, Real.exp_add]
    have hlo1 := Real.exp_neg_one_gt_d9.le
    have hhi1 := Real.exp_neg_one_lt_d9.le
    have hexp_nn : (0 : ℝ) ≤ Real.exp (-1) := (Real.exp_pos _).le
    constructor
    · have hlo2 : (0.36787944116 : ℝ) * 0.36787944116 ≤ Real.exp (-1) * Real.exp (-1) :=
        mul_le_mul hlo1 hlo1 (by norm_num) hexp_nn
      have hlo3 : (0.36787944116 : ℝ) * 0.36787944116 * 0.36787944116 ≤
          Real.exp (-1) * Real.exp (-1) * Real.exp (-1) :=
        mul_le_mul hlo2 hlo1 (by norm_num) (mul_nonneg hexp_nn hexp_nn)
      linarith only [hlo3]
    · have hhi2 : Real.exp (-1) * Real.exp (-1) ≤ (0.3678794412 : ℝ) * 0.3678794412 :=
        mul_le_mul hhi1 hhi1 hexp_nn (by norm_num)
      have hhi3 : Real.exp (-1) * Real.exp (-1) * Real.exp (-1) ≤
          (0.3678794412 : ℝ) * 0.3678794412 * 0.3678794412 :=
        mul_le_mul hhi2 hhi1 hexp_nn (by norm_num)
      linarith only [hhi3]
  have hψL : ψ p.l_s = -k * Real.exp (α * p.l_s) := by
    dsimp only [ψ, k]
    rw [div_mul_cancel₀ _ p.hl_s.ne', Real.cos_pi, Real.sin_pi]
    ring
  let H₁ : ℝ := plantH p 1
  have hdot : dotProduct (plantH p) (fun i : Fin 2 ↦ if i = 0 then 1 else p.r_g) =
      1 + H₁ * p.r_g := by
    simp [dotProduct, Fin.sum_univ_two, H₁]
  have hk_pos : 0 < k := div_pos Real.pi_pos p.hl_s
  have hc_neg : -c = (1 + H₁ * p.r_g) * Real.exp (-α * p.l_s) / k := by
    dsimp only [c]
    rw [hdot, hψL, show -α * p.l_s = -(α * p.l_s) by ring, Real.exp_neg]
    field_simp [hk_pos.ne']
  have hu0_eq : u₀ 0 = (1 + H₁ * p.r_g) * Real.exp (-α * p.l_s) := by
    dsimp only [u₀, ψ]
    rw [mul_zero, mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero]
    calc -(c * (1 * (k * 1 - α * 0))) = (-c) * k := by ring
      _ = (1 + H₁ * p.r_g) * Real.exp (-α * p.l_s) := by
          rw [hc_neg, div_mul_cancel₀ _ hk_pos.ne']
  have hdot_bd : (999999 / 1000000 : ℝ) ≤ 1 + H₁ * p.r_g ∧ 1 + H₁ * p.r_g ≤ 1 := by
    dsimp only [H₁]
    rw [plantH_apply, hD_eq, ha_eq, hg_eq, hlc_eq, hcinf_eq, hrg_eq]
    constructor <;> norm_num
  have hexp_al : (999999 / 1000000 : ℝ) ≤ Real.exp (-α * p.l_s) ∧
      Real.exp (-α * p.l_s) ≤ 1 := by
    have h1 : 1 - α * p.l_s ≤ Real.exp (-α * p.l_s) := by
      have h0 := Real.one_sub_le_exp_neg (α * p.l_s)
      rwa [← neg_mul] at h0
    have h2 : (999999 / 1000000 : ℝ) ≤ 1 - α * p.l_s := by
      have h3 : α * p.l_s ≤ (1 / 1000000 : ℝ) := by
        dsimp only [α]; rw [hD_eq, ha_eq, hls_eq]; norm_num
      linarith only [h3]
    have h3 : Real.exp (-α * p.l_s) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg (by dsimp [α]; positivity) p.hl_s.le)
    exact ⟨h2.trans h1, h3⟩
  have hu0_bd : (9999 / 10000 : ℝ) ≤ u₀ 0 ∧ u₀ 0 ≤ 1 := by
    rw [hu0_eq]
    have hdot_nn : 0 ≤ 1 + H₁ * p.r_g := by linarith only [hdot_bd.1]
    constructor
    · calc (9999 / 10000 : ℝ) ≤ (999999 / 1000000 : ℝ) * (999999 / 1000000 : ℝ) := by norm_num
        _ ≤ (1 + H₁ * p.r_g) * Real.exp (-α * p.l_s) :=
            mul_le_mul hdot_bd.1 hexp_al.1 (by norm_num) hdot_nn
    · calc (1 + H₁ * p.r_g) * Real.exp (-α * p.l_s) ≤ 1 * 1 :=
            mul_le_mul hdot_bd.2 hexp_al.2 (Real.exp_pos _).le (by norm_num)
        _ = 1 := one_mul 1
  have hu_all : ∀ y ∈ Icc (0 : ℝ) p.l_s, |u₀ y| ≤ 2 := by
    intro y hy
    have hc_pos : 0 < -c := by
      rw [hc_neg]
      exact div_pos (mul_pos (by linarith only [hdot_bd.1]) (Real.exp_pos _)) hk_pos
    have hu_rew : u₀ y =
      (-c) * Real.exp (α * y) * (k * Real.cos (k * y) - α * Real.sin (k * y)) := by
      dsimp only [u₀, ψ]; ring
    rw [hu_rew, abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_pos (Real.exp_pos _)]
    have hα_nn : 0 ≤ α := by dsimp [α]; positivity
    have htrig : |k * Real.cos (k * y) - α * Real.sin (k * y)| ≤ k + α := by
      have hsub := abs_sub (k * Real.cos (k * y)) (α * Real.sin (k * y))
      rw [abs_mul, abs_of_pos hk_pos, abs_mul, abs_of_nonneg hα_nn] at hsub
      have hc1 : k * |Real.cos (k * y)| ≤ k * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hk_pos.le
      have hs1 : α * |Real.sin (k * y)| ≤ α * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hα_nn
      linarith only [hsub, hc1, hs1]
    have hexp_y : Real.exp (α * y) ≤ Real.exp (α * p.l_s) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2 hα_nn)
    have hprod : (-c) * Real.exp (α * y) * (k + α) ≤
        ((1 + H₁ * p.r_g) * Real.exp (-α * p.l_s) / k) * Real.exp (α * p.l_s) * (k + α) := by
      rw [← hc_neg]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_y hc_pos.le)
        (add_nonneg hk_pos.le hα_nn)
    have hsimp : ((1 + H₁ * p.r_g) * Real.exp (-α * p.l_s) / k) * Real.exp (α * p.l_s) * (k + α) =
        (1 + H₁ * p.r_g) * (1 + α / k) := by
      have hexp1 : Real.exp (-α * p.l_s) * Real.exp (α * p.l_s) = 1 := by
        rw [← Real.exp_add, show -α * p.l_s + α * p.l_s = 0 by ring, Real.exp_zero]
      calc ((1 + H₁ * p.r_g) * Real.exp (-α * p.l_s) / k) * Real.exp (α * p.l_s) * (k + α)
          = (1 + H₁ * p.r_g) * (Real.exp (-α * p.l_s) * Real.exp (α * p.l_s)) *
              ((k + α) / k) := by ring
        _ = (1 + H₁ * p.r_g) * 1 * (1 + α / k) := by
            rw [hexp1, add_div, div_self hk_pos.ne']
        _ = (1 + H₁ * p.r_g) * (1 + α / k) := by ring
    have hak_le : α / k ≤ (1 / 1000 : ℝ) := by
      dsimp only [α, k]
      rw [div_div_eq_mul_div, div_le_iff₀ Real.pi_pos]
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h1 : (p.a / (2 * p.D)) * p.l_s ≤ (3 / 1000 : ℝ) := by
        rw [hD_eq, ha_eq, hls_eq]; norm_num
      linarith only [h1, hpi3]
    calc (-c) * Real.exp (α * y) * |k * Real.cos (k * y) - α * Real.sin (k * y)|
        ≤ (-c) * Real.exp (α * y) * (k + α) :=
          mul_le_mul_of_nonneg_left htrig (mul_nonneg hc_pos.le (Real.exp_pos _).le)
      _ ≤ (1 + H₁ * p.r_g) * (1 + α / k) := hprod.trans_eq hsimp
      _ ≤ 1 * (1 + (1 / 1000 : ℝ)) :=
          mul_le_mul hdot_bd.2 (by linarith only [hak_le]) (by positivity) (by norm_num)
      _ ≤ 2 := by norm_num
  let r : ℝ := α - p.beta / p.D
  let denom : ℝ := r ^ 2 + k ^ 2
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  let A : ℝ := (r + α) * k / denom
  let B : ℝ := (k ^ 2 - r * α) / denom
  let g_anti : ℝ → ℝ :=
    fun y ↦ (-c) * Real.exp (r * y) * (A * Real.cos (k * y) + B * Real.sin (k * y))
  have hg_deriv : ∀ y : ℝ, HasDerivAt g_anti (Real.exp (-(p.beta / p.D) * y) * u₀ y) y := by
    intro y
    have he : HasDerivAt (fun z : ℝ ↦ Real.exp (r * z)) (r * Real.exp (r * y)) y := by
      simpa [mul_comm] using ((hasDerivAt_id y).const_mul r).exp
    have hc_d : HasDerivAt (fun z : ℝ ↦ Real.cos (k * z)) (-k * Real.sin (k * y)) y := by
      simpa [mul_comm, neg_mul] using ((hasDerivAt_id y).const_mul k).cos
    have hs_d : HasDerivAt (fun z : ℝ ↦ Real.sin (k * z)) (k * Real.cos (k * y)) y := by
      simpa [mul_comm] using ((hasDerivAt_id y).const_mul k).sin
    have hcomb := ((he.const_mul (-c)).mul ((hc_d.const_mul A).add (hs_d.const_mul B)))
    refine hcomb.congr_deriv ?_
    have hrA : r * A + k * B = k := by
      dsimp only [A, B, denom]
      field_simp [hdenom_pos.ne']
      ring
    have hrB : r * B - k * A = -α := by
      dsimp only [A, B, denom]
      field_simp [hdenom_pos.ne']
      ring
    have hexp_mul : Real.exp (r * y) = Real.exp (-(p.beta / p.D) * y) * Real.exp (α * y) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [r]
      ring
    dsimp only [u₀, ψ]
    calc -c * (r * Real.exp (r * y)) * (A * Real.cos (k * y) + B * Real.sin (k * y)) +
          -c * Real.exp (r * y) * (A * (-k * Real.sin (k * y)) + B * (k * Real.cos (k * y)))
        = -c * Real.exp (r * y) *
            ((r * A + k * B) * Real.cos (k * y) + (r * B - k * A) * Real.sin (k * y)) := by ring
      _ = -c * (Real.exp (-(p.beta / p.D) * y) * Real.exp (α * y)) *
            (k * Real.cos (k * y) - α * Real.sin (k * y)) := by
          rw [hrA, hrB, hexp_mul]; ring
      _ = Real.exp (-(p.beta / p.D) * y) *
            -(c * (Real.exp (α * y) * (k * Real.cos (k * y) - α * Real.sin (k * y)))) := by ring
  have hint_cont : Continuous fun y : ℝ ↦ Real.exp (-(p.beta / p.D) * y) * u₀ y :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
          (continuous_const.mul (Real.continuous_sin.comp
            (continuous_const.mul continuous_id)))))).neg)
  have hint_eq : (p.beta / p.D) * (∫ y in (0 : ℝ)..p.l_s, Real.exp (-(p.beta / p.D) * y) * u₀ y) =
      (p.beta / p.D) * ((1 + H₁ * p.r_g) * (p.beta / p.D - p.a / p.D) / denom *
        (Real.exp (-(p.beta / p.D) * p.l_s) + Real.exp (-α * p.l_s))) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hg_deriv y)
      (hint_cont.intervalIntegrable 0 p.l_s)]
    congr 1
    dsimp only [g_anti, A, k]
    rw [mul_zero, mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero,
      div_mul_cancel₀ _ p.hl_s.ne', Real.cos_pi, Real.sin_pi]
    have hexp_r : Real.exp (r * p.l_s) =
      Real.exp (α * p.l_s) * Real.exp (-(p.beta / p.D) * p.l_s) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [r]
      ring
    have hexp_cancel : Real.exp (-α * p.l_s) * Real.exp (α * p.l_s) = 1 := by
      rw [← Real.exp_add, show -α * p.l_s + α * p.l_s = 0 by ring, Real.exp_zero]
    rw [hc_neg, hexp_r]
    have hk_cancel : ∀ x : ℝ, (1 + H₁ * p.r_g) * Real.exp (-α * p.l_s) / k * x =
        (1 + H₁ * p.r_g) * Real.exp (-α * p.l_s) * (x / k) := fun x ↦ by ring
    have hA_div : A / k = -(p.beta / p.D - p.a / p.D) / denom := by
      dsimp only [A, r, α]
      field_simp [hk_pos.ne', hdenom_pos.ne', p.hD.ne']
      ring
    have hsplit : (1 + H₁ * p.r_g) * Real.exp (-α * p.l_s) / k *
          (Real.exp (α * p.l_s) * Real.exp (-(p.beta / p.D) * p.l_s)) * (A * -1 + B * 0) -
          (1 + H₁ * p.r_g) * Real.exp (-α * p.l_s) / k * 1 * (A * 1 + B * 0) =
        (1 + H₁ * p.r_g) * (Real.exp (-α * p.l_s) * Real.exp (α * p.l_s)) *
          Real.exp (-(p.beta / p.D) * p.l_s) * (-(A / k)) +
        (1 + H₁ * p.r_g) * Real.exp (-α * p.l_s) * (-(A / k)) := by ring
    rw [hsplit, hexp_cancel, hA_div]
    ring
  rw [hint_eq]
  have hpi_lo : (31415 / 10000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi ≤ (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hk_lo : (31415 / 10000 : ℝ) / p.l_s ≤ k := div_le_div_of_nonneg_right hpi_lo p.hl_s.le
  have hk_hi : k ≤ (31416 / 10000 : ℝ) / p.l_s := div_le_div_of_nonneg_right hpi_hi p.hl_s.le
  have hdenom_lo : (249999.9995 : ℝ) ^ 2 + ((31415 / 10000 : ℝ) / p.l_s) ^ 2 ≤ denom := by
    dsimp only [denom]
    have hr_eq : r ^ 2 = (249999.9995 : ℝ) ^ 2 := by
      dsimp only [r, α, p]; rw [hD_eq, ha_eq, hbeta_eq]; norm_num
    rw [hr_eq]
    exact add_le_add_right (pow_le_pow_left₀ (div_nonneg (by norm_num) p.hl_s.le) hk_lo 2) _
  have hdenom_hi : denom ≤ (249999.9995 : ℝ) ^ 2 + ((31416 / 10000 : ℝ) / p.l_s) ^ 2 := by
    dsimp only [denom]
    have hr_eq : r ^ 2 = (249999.9995 : ℝ) ^ 2 := by
      dsimp only [r, α, p]; rw [hD_eq, ha_eq, hbeta_eq]; norm_num
    rw [hr_eq]
    exact add_le_add_right (pow_le_pow_left₀ hk_pos.le hk_hi 2) _
  have hnum_diff : p.beta / p.D - p.a / p.D = (249999.999 : ℝ) := by
    dsimp only [p]; rw [hD_eq, ha_eq, hbeta_eq]; norm_num
  have hbetaD_eq : p.beta / p.D = 250000 := by dsimp only [p]; rw [hD_eq, hbeta_eq]; norm_num
  refine ⟨hexp_neg3.1, hexp_neg3.2, hu0_bd.1, hu0_bd.2, hu_all, ?_, ?_⟩
  · have h1 : (999999 / 1000000 : ℝ) * 249999.999 ≤
        (1 + H₁ * p.r_g) * (p.beta / p.D - p.a / p.D) := by
      rw [hnum_diff]; linarith only [hdot_bd.1]
    have h2 : (49 / 1000 : ℝ) + (999999 / 1000000 : ℝ) ≤
        Real.exp (-(p.beta / p.D) * p.l_s) + Real.exp (-α * p.l_s) :=
      add_le_add hexp_neg3.1 hexp_al.1
    have h3 : (1 : ℝ) / ((249999.9995 : ℝ) ^ 2 + ((31416 / 10000 : ℝ) / p.l_s) ^ 2) ≤ 1 / denom :=
      one_div_le_one_div_of_le hdenom_pos hdenom_hi
    have hprod_nn : 0 ≤ (1 + H₁ * p.r_g) * (p.beta / p.D - p.a / p.D) :=
      mul_nonneg (by linarith only [hdot_bd.1]) (by linarith only [hnum_diff])
    have hprod : 250000 * (((999999 / 1000000 : ℝ) * 249999.999) *
        (1 / ((249999.9995 : ℝ) ^ 2 + ((31416 / 10000 : ℝ) / p.l_s) ^ 2)) *
        ((49 / 1000 : ℝ) + (999999 / 1000000 : ℝ))) ≤
        (p.beta / p.D) * ((1 + H₁ * p.r_g) * (p.beta / p.D - p.a / p.D) / denom *
          (Real.exp (-(p.beta / p.D) * p.l_s) + Real.exp (-α * p.l_s))) := by
      nth_rw 1 [hbetaD_eq]
      rw [div_eq_mul_inv (a := (1 + H₁ * p.r_g) * (p.beta / p.D - p.a / p.D)), ← one_div]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul h1 h3 (by positivity) hprod_nn)
        h2 (by norm_num) (mul_nonneg hprod_nn (by positivity)))
        (by norm_num)
    have hnum_lo : (499 / 1000 : ℝ) ≤ 250000 * (((999999 / 1000000 : ℝ) * 249999.999) *
        (1 / ((249999.9995 : ℝ) ^ 2 + ((31416 / 10000 : ℝ) / p.l_s) ^ 2)) *
        ((49 / 1000 : ℝ) + (999999 / 1000000 : ℝ))) := by
      dsimp only [p]; rw [hls_eq]; norm_num
    exact hnum_lo.trans hprod
  · have h1 : (1 + H₁ * p.r_g) * (p.beta / p.D - p.a / p.D) ≤ 1 * 249999.999 := by
      rw [hnum_diff]; linarith only [hdot_bd.2]
    have h2 : Real.exp (-(p.beta / p.D) * p.l_s) + Real.exp (-α * p.l_s) ≤
        (51 / 1000 : ℝ) + 1 := add_le_add hexp_neg3.2 hexp_al.2
    have h3 : 1 / denom ≤ (1 : ℝ) / ((249999.9995 : ℝ) ^ 2 + ((31415 / 10000 : ℝ) / p.l_s) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hdenom_lo
    have hprod : (p.beta / p.D) * ((1 + H₁ * p.r_g) * (p.beta / p.D - p.a / p.D) / denom *
        (Real.exp (-(p.beta / p.D) * p.l_s) + Real.exp (-α * p.l_s))) ≤
        250000 * ((1 * 249999.999) *
          (1 / ((249999.9995 : ℝ) ^ 2 + ((31415 / 10000 : ℝ) / p.l_s) ^ 2)) *
          ((51 / 1000 : ℝ) + 1)) := by
      nth_rw 1 [hbetaD_eq]
      rw [div_eq_mul_inv (a := (1 + H₁ * p.r_g) * (p.beta / p.D - p.a / p.D)), ← one_div]
      refine mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul h1 h3 (by positivity) (by norm_num : (0 : ℝ) ≤ 1 * 249999.999))
        h2 (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (by positivity)) (by norm_num)
    have hnum_hi : 250000 * ((1 * 249999.999) *
        (1 / ((249999.9995 : ℝ) ^ 2 + ((31415 / 10000 : ℝ) / p.l_s) ^ 2)) *
        ((51 / 1000 : ℝ) + 1)) ≤ (502 / 1000 : ℝ) := by
      dsimp only [p]; rw [hls_eq]; norm_num
    exact hprod.trans hnum_hi

/-- Joint non-vacuity witness for `closedLoop_exponential_stability`
on the Table 1 biological parameters `biologicalParams` (`k₁ = 0`, `k₂ = 1`, `l₁ = 1`, `l₂ = 0.1`,
`lam = 0.05`, `gamma₁ = D / a`), with trivial plant state `(u ≡ 0, X ≡ 0)` and a non-zero
exponentially decaying observer trajectory `(\hat{u}, \hat{X})` tuned to zero control input
(`0 < closedLoopMeasure l u X u_hat X_hat 0`). -/
theorem exists_closedLoop_stability_witness :
    ∃ (l_bar v_bar lam gamma₁ gamma₂ l₁ l₂ k₁ k₂ : ℝ) (l l' : ℝ → ℝ)
      (u u_hat : ℝ → ℝ → ℝ) (X X_hat : ℝ → Fin 2 → ℝ),
      HasBoundedAxonLength l l_bar ∧
      HasBoundedGrowthSpeed l l' v_bar ∧
      ContinuousOn l' (Set.Ici 0) ∧
      v_bar ≤ min (biologicalParams.g / (3 * gamma₂))
        (min (biologicalParams.D / (8 * l_bar))
          ((biologicalParams.g + lam) / (2 * gamma₁))) ∧
      0 < lam ∧
      biologicalParams.a / biologicalParams.D ≤ gamma₁ ∧
      biologicalParams.a / biologicalParams.D ≤ gamma₂ ∧
      (observerErrorMat biologicalParams l₁ l₂).IsHurwitzStable ∧
      (closedLoopMat biologicalParams k₁ k₂).IsHurwitzStable ∧
      0 ≤ l 0 ∧
      (∀ t ≥ 0, l t = biologicalParams.l_s + X t 1) ∧
      IsLinearizedPlantSol biologicalParams u X l
        (outputFeedbackControlCorrected biologicalParams k₁ k₂ gamma₂ u_hat X_hat l) ∧
      IsObserverSol biologicalParams u_hat X_hat l
        (outputFeedbackControlCorrected biologicalParams k₁ k₂ gamma₂ u_hat X_hat l)
        (fun x y ↦ -observerGainP1 biologicalParams lam gamma₁ x y) l₁ l₂
        (fun t ↦ spaceDeriv u (l t) t) (fun t ↦ dotProduct measC (X t)) ∧
      0 < closedLoopMeasure l u X u_hat X_hat 0 := by
  let p := biologicalParams
  obtain ⟨hD_eq, ha_eq, hg_eq, hlc_eq, hrg_eq, hls_eq, hcinf_eq, hbeta_eq, hat_eq⟩ :=
    biologicalParams_fields_eq
  have hat_neg : p.a_tilde < 0 := by dsimp only [p]; rw [hat_eq]; norm_num
  let α : ℝ := p.a / (2 * p.D)
  let k : ℝ := Real.pi / p.l_s
  let μ : ℝ := -(p.D * (α ^ 2 + k ^ 2) + p.g)
  have hk_pos : 0 < k := div_pos Real.pi_pos p.hl_s
  have hμ_neg : μ < 0 := by
    dsimp [μ]
    have h1 : 0 < p.D * (α ^ 2 + k ^ 2) := mul_pos p.hD (by positivity)
    linarith [p.hg]
  let l₂ : ℝ := 1 - μ
  let l₁ : ℝ := (p.a_tilde * l₂ + μ * (p.a_tilde - 1)) / p.r_g
  have hobs_hurwitz : (observerErrorMat p l₁ l₂).IsHurwitzStable := by
    rw [isHurwitzStable_observerErrorMat_iff]
    refine ⟨?_, ?_⟩
    · have hm : 0 < μ * (p.a_tilde - 1) := mul_pos_of_neg_of_neg hμ_neg (by linarith)
      dsimp [l₁]
      rw [gt_iff_lt, lt_div_iff₀ p.hr_g, div_mul_cancel₀ _ p.hr_g.ne']
      linarith
    · dsimp [l₂]; linarith
  let ψ : ℝ → ℝ := fun x ↦ Real.exp (α * x) * (k * Real.cos (k * x) - α * Real.sin (k * x))
  let ψ₁ : ℝ → ℝ := fun x ↦ Real.exp (α * x) * (-(α ^ 2 + k ^ 2) * Real.sin (k * x))
  let ψ₂ : ℝ → ℝ := fun x ↦
    Real.exp (α * x) * (-(α ^ 2 + k ^ 2)) * (α * Real.sin (k * x) + k * Real.cos (k * x))
  have hψ_d1 : ∀ x : ℝ, HasDerivAt ψ (ψ₁ x) x := fun x ↦ by
    have he : HasDerivAt (fun y : ℝ ↦ Real.exp (α * y)) (α * Real.exp (α * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul α).exp
    have hc : HasDerivAt (fun y : ℝ ↦ Real.cos (k * y)) (-k * Real.sin (k * x)) x := by
      simpa [mul_comm, neg_mul] using ((hasDerivAt_id x).const_mul k).cos
    have hs : HasDerivAt (fun y : ℝ ↦ Real.sin (k * y)) (k * Real.cos (k * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul k).sin
    exact (he.mul ((hc.const_mul k).sub (hs.const_mul α))).congr_deriv (by dsimp [ψ₁]; ring)
  have hψ_d2 : ∀ x : ℝ, HasDerivAt ψ₁ (ψ₂ x) x := fun x ↦ by
    have he : HasDerivAt (fun y : ℝ ↦ Real.exp (α * y)) (α * Real.exp (α * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul α).exp
    have hs : HasDerivAt (fun y : ℝ ↦ Real.sin (k * y)) (k * Real.cos (k * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul k).sin
    exact (he.mul (hs.const_mul (-(α ^ 2 + k ^ 2)))).congr_deriv (by dsimp [ψ₂]; ring)
  have hψ_ode : ∀ x : ℝ, p.D * ψ₂ x - p.a * ψ₁ x - p.g * ψ x = μ * ψ x := fun x ↦ by
    have ha_div : p.a = 2 * p.D * α := by dsimp [α]; field_simp [p.hD.ne']
    dsimp only [ψ, ψ₁, ψ₂, μ]
    rw [ha_div]
    ring
  have hψL_ne : ψ p.l_s ≠ 0 := by
    dsimp [ψ, k]
    rw [div_mul_cancel₀ _ p.hl_s.ne', Real.cos_pi, Real.sin_pi]
    have he_pos : 0 < Real.exp (α * p.l_s) := Real.exp_pos _
    nlinarith
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else p.r_g
  let c : ℝ := dotProduct (plantH p) v / ψ p.l_s
  let u₀ : ℝ → ℝ := fun x ↦ -(c * ψ x)
  let X₀ : Fin 2 → ℝ := fun i ↦ -(v i)
  let φ := controllerPhiCorrected p 0 1
  have hφ1 : ContDiff ℝ 1 φ := (contDiff_controllerPhiCorrected p 0 1).of_le (by norm_num)
  let c_const : ℝ := -(p.beta / p.D) * u₀ 0 - deriv φ (-p.l_s) 0 - p.r_g * deriv φ (-p.l_s) 1 +
    (p.beta / p.D) * ∫ y in (0 : ℝ)..p.l_s, deriv φ (-y) 0 * u₀ y
  let c_gamma2 : ℝ := u₀ 0 + φ (-p.l_s) 0 + p.r_g * φ (-p.l_s) 1 -
    (p.beta / p.D) * ∫ y in (0 : ℝ)..p.l_s, φ (-y) 0 * u₀ y
  have hf_cont : Continuous fun g2 : ℝ ↦ c_const + g2 * c_gamma2 :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hphi_bd := biologicalParams_phi_bounds
  have hF_err : ∀ y ∈ Icc (0 : ℝ) p.l_s,
      |φ (-y) 0 - Real.exp (-(p.beta / p.D) * y)| ≤ (7 / 100000 : ℝ) :=
    fun y hy ↦ (hphi_bd y hy).1
  have hfp_err : ∀ y ∈ Icc (0 : ℝ) p.l_s,
      |deriv φ (-y) 0 - (p.beta / p.D) * Real.exp (-(p.beta / p.D) * y)| ≤ 18 :=
    fun y hy ↦ (hphi_bd y hy).2.1
  have hH_bd : ∀ y ∈ Icc (0 : ℝ) p.l_s, |φ (-y) 1| ≤ 2 :=
    fun y hy ↦ (hphi_bd y hy).2.2.1
  have hhp_bd : ∀ y ∈ Icc (0 : ℝ) p.l_s, |deriv φ (-y) 1| ≤ 6 :=
    fun y hy ↦ (hphi_bd y hy).2.2.2
  obtain ⟨hexp_lo, hexp_hi, hu0_lo, hu0_hi, hu_all, hI0_lo, hI0_hi⟩ :=
    biologicalParams_exp_integral_bounds
  have hu₀_cont : Continuous u₀ :=
    (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
        (continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_id)))))).neg
  have hF_cont : Continuous fun y : ℝ ↦ φ (-y) 0 :=
    ((continuous_pi_iff.mp hφ1.continuous) 0).comp continuous_id.neg
  have hfp_cont : Continuous fun y : ℝ ↦ deriv φ (-y) 0 :=
    ((continuous_pi_iff.mp ((contDiff_controllerPhiCorrected p 0 1).continuous_deriv
      (by norm_num))) 0).comp continuous_id.neg
  have hexp_cont : Continuous fun y : ℝ ↦ Real.exp (-(p.beta / p.D) * y) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hint_F_err : |∫ y in (0 : ℝ)..p.l_s, (φ (-y) 0 - Real.exp (-(p.beta / p.D) * y)) * u₀ y| ≤
      (7 / 100000 : ℝ) * 2 * p.l_s := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := p.l_s)
      (C := (7 / 100000 : ℝ) * 2)
      (f := fun y ↦ (φ (-y) 0 - Real.exp (-(p.beta / p.D) * y)) * u₀ y)
      (fun y hy ↦ by
        rw [uIoc_of_le p.hl_s.le] at hy
        have hy' : y ∈ Icc (0 : ℝ) p.l_s := Ioc_subset_Icc_self hy
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hF_err y hy') (hu_all y hy') (abs_nonneg _) (by norm_num))
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos p.hl_s] at hnorm
    exact hnorm.trans_eq (by ring)
  have hint_fp_err : |∫ y in (0 : ℝ)..p.l_s,
      (deriv φ (-y) 0 - (p.beta / p.D) * Real.exp (-(p.beta / p.D) * y)) * u₀ y| ≤
      18 * 2 * p.l_s := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := p.l_s)
      (C := (18 : ℝ) * 2)
      (f := fun y ↦ (deriv φ (-y) 0 - (p.beta / p.D) * Real.exp (-(p.beta / p.D) * y)) * u₀ y)
      (fun y hy ↦ by
        rw [uIoc_of_le p.hl_s.le] at hy
        have hy' : y ∈ Icc (0 : ℝ) p.l_s := Ioc_subset_Icc_self hy
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hfp_err y hy') (hu_all y hy') (abs_nonneg _) (by norm_num))
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos p.hl_s] at hnorm
    exact hnorm.trans_eq (by ring)
  have hint_F_split : (∫ y in (0 : ℝ)..p.l_s, φ (-y) 0 * u₀ y) =
      (∫ y in (0 : ℝ)..p.l_s, Real.exp (-(p.beta / p.D) * y) * u₀ y) +
        (∫ y in (0 : ℝ)..p.l_s, (φ (-y) 0 - Real.exp (-(p.beta / p.D) * y)) * u₀ y) := by
    have h1 : IntervalIntegrable (fun y ↦ (φ (-y) 0 - Real.exp (-(p.beta / p.D) * y)) * u₀ y)
        volume 0 p.l_s := ((hF_cont.sub hexp_cont).mul hu₀_cont).intervalIntegrable 0 p.l_s
    have h2 : IntervalIntegrable (fun y ↦ Real.exp (-(p.beta / p.D) * y) * u₀ y) volume 0 p.l_s :=
      (hexp_cont.mul hu₀_cont).intervalIntegrable 0 p.l_s
    have heq : (fun y ↦ φ (-y) 0 * u₀ y) = fun y ↦
        Real.exp (-(p.beta / p.D) * y) * u₀ y +
          (φ (-y) 0 - Real.exp (-(p.beta / p.D) * y)) * u₀ y := by
      ext y; ring
    rw [heq, intervalIntegral.integral_add h2 h1]
  have hint_fp_split : (∫ y in (0 : ℝ)..p.l_s, deriv φ (-y) 0 * u₀ y) =
      (p.beta / p.D) * (∫ y in (0 : ℝ)..p.l_s, Real.exp (-(p.beta / p.D) * y) * u₀ y) +
        (∫ y in (0 : ℝ)..p.l_s,
          (deriv φ (-y) 0 - (p.beta / p.D) * Real.exp (-(p.beta / p.D) * y)) * u₀ y) := by
    have h1 : IntervalIntegrable
        (fun y ↦ (deriv φ (-y) 0 - (p.beta / p.D) * Real.exp (-(p.beta / p.D) * y)) * u₀ y)
        volume 0 p.l_s :=
      ((hfp_cont.sub (hexp_cont.const_mul (p.beta / p.D))).mul hu₀_cont).intervalIntegrable 0 p.l_s
    have h2 : IntervalIntegrable
        (fun y ↦ ((p.beta / p.D) * Real.exp (-(p.beta / p.D) * y)) * u₀ y) volume 0 p.l_s :=
      ((hexp_cont.const_mul (p.beta / p.D)).mul hu₀_cont).intervalIntegrable 0 p.l_s
    have heq : (fun y ↦ deriv φ (-y) 0 * u₀ y) = fun y ↦
        (p.beta / p.D) * Real.exp (-(p.beta / p.D) * y) * u₀ y +
          (deriv φ (-y) 0 - (p.beta / p.D) * Real.exp (-(p.beta / p.D) * y)) * u₀ y := by
      ext y; ring
    have h2' : (∫ y in (0 : ℝ)..p.l_s, (p.beta / p.D) * Real.exp (-(p.beta / p.D) * y) * u₀ y) =
        (p.beta / p.D) * ∫ y in (0 : ℝ)..p.l_s, Real.exp (-(p.beta / p.D) * y) * u₀ y := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [heq, intervalIntegral.integral_add h2 h1, h2']
  have hbetaD_eq : p.beta / p.D = 250000 := by dsimp only [p]; rw [hD_eq, hbeta_eq]; norm_num
  have hFL_bd : (49 / 1000 : ℝ) - (7 / 100000 : ℝ) ≤ φ (-p.l_s) 0 ∧
      φ (-p.l_s) 0 ≤ (51 / 1000 : ℝ) + (7 / 100000 : ℝ) := by
    have h := abs_le.mp (hF_err p.l_s ⟨p.hl_s.le, le_rfl⟩)
    exact ⟨by linarith only [hexp_lo, h.1], by linarith only [hexp_hi, h.2]⟩
  have hfpL_bd : 250000 * (49 / 1000 : ℝ) - 18 ≤ deriv φ (-p.l_s) 0 ∧
      deriv φ (-p.l_s) 0 ≤ 250000 * (51 / 1000 : ℝ) + 18 := by
    have h := abs_le.mp (hfp_err p.l_s ⟨p.hl_s.le, le_rfl⟩)
    have hmul : (p.beta / p.D) * Real.exp (-(p.beta / p.D) * p.l_s) =
        250000 * Real.exp (-(p.beta / p.D) * p.l_s) :=
      congrArg (· * Real.exp (-(p.beta / p.D) * p.l_s)) hbetaD_eq
    rw [hmul] at h
    exact ⟨by linarith only [hexp_lo, h.1], by linarith only [hexp_hi, h.2]⟩
  have hHL_bd : |p.r_g * φ (-p.l_s) 1| ≤ (1 / 10000 : ℝ) := by
    rw [abs_mul, abs_of_pos p.hr_g]
    have h1 := hH_bd p.l_s ⟨p.hl_s.le, le_rfl⟩
    have h2 : p.r_g ≤ (1 / 20000 : ℝ) := by dsimp only [p]; rw [hrg_eq]; norm_num
    linarith only [mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)]
  have hhpL_bd : |p.r_g * deriv φ (-p.l_s) 1| ≤ 1 := by
    rw [abs_mul, abs_of_pos p.hr_g]
    have h1 := hhp_bd p.l_s ⟨p.hl_s.le, le_rfl⟩
    have h2 : p.r_g ≤ (1 / 6 : ℝ) := by dsimp only [p]; rw [hrg_eq]; norm_num
    linarith only [mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)]
  have hIF_err_bd : (p.beta / p.D) *
      |∫ y in (0 : ℝ)..p.l_s, (φ (-y) 0 - Real.exp (-(p.beta / p.D) * y)) * u₀ y| ≤
      (1 / 1000 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hint_F_err (div_nonneg p.hbeta.le p.hD.le)
    have h2 : (p.beta / p.D) * ((7 / 100000 : ℝ) * 2 * p.l_s) ≤ (1 / 1000 : ℝ) := by
      dsimp only [p]; rw [hD_eq, hbeta_eq, hls_eq]; norm_num
    exact h1.trans h2
  have hIfp_err_bd : (p.beta / p.D) * |∫ y in (0 : ℝ)..p.l_s,
      (deriv φ (-y) 0 - (p.beta / p.D) * Real.exp (-(p.beta / p.D) * y)) * u₀ y| ≤ 110 := by
    have h1 := mul_le_mul_of_nonneg_left hint_fp_err (div_nonneg p.hbeta.le p.hD.le)
    have h2 : (p.beta / p.D) * (18 * 2 * p.l_s) ≤ 110 := by
      dsimp only [p]; rw [hD_eq, hbeta_eq, hls_eq]; norm_num
    exact h1.trans h2
  have hIF_err_bd' : |(p.beta / p.D) *
      ∫ y in (0 : ℝ)..p.l_s, (φ (-y) 0 - Real.exp (-(p.beta / p.D) * y)) * u₀ y| ≤
      (1 / 1000 : ℝ) := by
    rwa [abs_mul, abs_of_pos (div_pos p.hbeta p.hD)]
  have hIfp_err_bd' : |(p.beta / p.D) * ∫ y in (0 : ℝ)..p.l_s,
      (deriv φ (-y) 0 - (p.beta / p.D) * Real.exp (-(p.beta / p.D) * y)) * u₀ y| ≤ 110 := by
    rwa [abs_mul, abs_of_pos (div_pos p.hbeta p.hD)]
  have hcg2_bd : (1 / 2 : ℝ) ≤ c_gamma2 ∧ c_gamma2 ≤ (3 / 5 : ℝ) := by
    dsimp only [c_gamma2]
    rw [hint_F_split, mul_add]
    have h1 := abs_le.mp hHL_bd
    have h2 := abs_le.mp hIF_err_bd'
    constructor <;> linarith only [hu0_lo, hu0_hi, hFL_bd.1, hFL_bd.2, h1.1, h1.2,
      hI0_lo, hI0_hi, h2.1, h2.2]
  have hcc_bd : -140000 ≤ c_const ∧ c_const ≤ -135000 := by
    dsimp only [c_const]
    rw [hint_fp_split, mul_add]
    have humul : -(p.beta / p.D) * u₀ 0 = -250000 * u₀ 0 := by
      rw [show p.beta / p.D = 250000 from hbetaD_eq]
    have hbmul : (p.beta / p.D) *
        ((p.beta / p.D) * ∫ y in (0 : ℝ)..p.l_s, Real.exp (-(p.beta / p.D) * y) * u₀ y) =
        250000 * ((p.beta / p.D) *
          ∫ y in (0 : ℝ)..p.l_s, Real.exp (-(p.beta / p.D) * y) * u₀ y) :=
      congrArg (· * ((p.beta / p.D) *
        ∫ y in (0 : ℝ)..p.l_s, Real.exp (-(p.beta / p.D) * y) * u₀ y)) hbetaD_eq
    rw [humul, hbmul]
    have h1 := abs_le.mp hhpL_bd
    have h2 := abs_le.mp hIfp_err_bd'
    have hI0_lo' : 250000 * (499 / 1000 : ℝ) ≤
        250000 * ((p.beta / p.D) * ∫ y in (0 : ℝ)..p.l_s, Real.exp (-(p.beta / p.D) * y) * u₀ y) :=
      mul_le_mul_of_nonneg_left hI0_lo (by norm_num)
    have hI0_hi' : 250000 * ((p.beta / p.D) * ∫ y in (0 : ℝ)..p.l_s,
        Real.exp (-(p.beta / p.D) * y) * u₀ y) ≤ 250000 * (502 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left hI0_hi (by norm_num)
    constructor <;> linarith only [hu0_lo, hu0_hi, hfpL_bd.1, hfpL_bd.2, h1.1, h1.2,
      hI0_lo', hI0_hi', h2.1, h2.2]
  have hf_lo : c_const + (100000 : ℝ) * c_gamma2 ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hcg2_bd.2 (by norm_num : (0 : ℝ) ≤ 100000)
    linarith only [hcc_bd.2, h]
  have hf_hi : (0 : ℝ) ≤ c_const + (300000 : ℝ) * c_gamma2 := by
    have h := mul_le_mul_of_nonneg_left hcg2_bd.1 (by norm_num : (0 : ℝ) ≤ 300000)
    linarith only [hcc_bd.1, h]
  obtain ⟨gamma₂, hgamma₂_mem, hgamma₂_root⟩ :=
    intermediate_value_Icc (a := (100000 : ℝ)) (b := (300000 : ℝ)) (by norm_num)
      hf_cont.continuousOn ⟨hf_lo, hf_hi⟩
  have hgamma₂_ge : p.a / p.D ≤ gamma₂ := by
    have h1 : p.a / p.D ≤ 100000 := by dsimp only [p]; rw [hD_eq, ha_eq]; norm_num
    exact h1.trans hgamma₂_mem.1
  have hgamma₂_le : gamma₂ ≤ 300000 := hgamma₂_mem.2
  let l : ℝ → ℝ := fun _ ↦ p.l_s
  let l' : ℝ → ℝ := fun _ ↦ 0
  let u : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let X : ℝ → Fin 2 → ℝ := fun _ _ ↦ 0
  let u_hat : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (μ * t) * u₀ x
  let X_hat : ℝ → Fin 2 → ℝ := fun t ↦ Real.exp (μ * t) • X₀
  have hctrl_zero : ∀ t : ℝ, outputFeedbackControlCorrected p 0 1 gamma₂ u_hat X_hat l t = 0 := by
    intro t
    rw [outputFeedbackControlCorrected_apply]
    have hu0_t : u_hat 0 t = Real.exp (μ * t) * u₀ 0 := rfl
    have hXh_t : X_hat t = Real.exp (μ * t) • X₀ := rfl
    have hdot_X : dotProduct (deriv φ (-p.l_s) - gamma₂ • φ (-p.l_s)) (X_hat t) =
        Real.exp (μ * t) *
          ((-deriv φ (-p.l_s) 0 - p.r_g * deriv φ (-p.l_s) 1) +
            gamma₂ * (φ (-p.l_s) 0 + p.r_g * φ (-p.l_s) 1)) := by
      rw [hXh_t]
      simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, X₀, v,
        ↓reduceIte, one_ne_zero]
      ring
    have hint_t : (1 / p.D) * (∫ y in (0 : ℝ)..(l t),
        dotProduct (deriv φ (-y) - gamma₂ • φ (-y)) (plantB p) * u_hat y t) =
        Real.exp (μ * t) *
          (-(p.beta / p.D) * (∫ y in (0 : ℝ)..p.l_s, deriv φ (-y) 0 * u₀ y) +
            gamma₂ * ((p.beta / p.D) * ∫ y in (0 : ℝ)..p.l_s, φ (-y) 0 * u₀ y)) := by
      dsimp only [l]
      have h1 : IntervalIntegrable (fun y ↦ deriv φ (-y) 0 * u₀ y) volume 0 p.l_s :=
        (hfp_cont.mul hu₀_cont).intervalIntegrable 0 p.l_s
      have h2 : IntervalIntegrable (fun y ↦ φ (-y) 0 * u₀ y) volume 0 p.l_s :=
        (hF_cont.mul hu₀_cont).intervalIntegrable 0 p.l_s
      have heq : (fun y ↦ dotProduct (deriv φ (-y) - gamma₂ • φ (-y)) (plantB p) * u_hat y t) =
          fun y ↦ (-p.beta * Real.exp (μ * t)) * (deriv φ (-y) 0 * u₀ y) -
            (-p.beta * gamma₂ * Real.exp (μ * t)) * (φ (-y) 0 * u₀ y) := by
        ext y
        dsimp only [u_hat]
        simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          plantB_apply]
        ring
      rw [heq, intervalIntegral.integral_sub (h1.const_mul _) (h2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    have hfront : ((p.D * gamma₂ - p.beta) / p.D) * u_hat 0 t =
        Real.exp (μ * t) * (-(p.beta / p.D) * u₀ 0 + gamma₂ * u₀ 0) := by
      rw [hu0_t]
      field_simp [p.hD.ne']
      ring
    change ((p.D * gamma₂ - p.beta) / p.D) * u_hat 0 t +
        dotProduct (deriv φ (-l t) - gamma₂ • φ (-l t)) (X_hat t) -
        (1 / p.D) * ∫ y in (0 : ℝ)..(l t),
          dotProduct (deriv φ (-y) - gamma₂ • φ (-y)) (plantB p) * u_hat y t = 0
    dsimp only [l]
    rw [hfront, hdot_X, hint_t]
    have hsum_eq : Real.exp (μ * t) * (-(p.beta / p.D) * u₀ 0 + gamma₂ * u₀ 0) +
        Real.exp (μ * t) * ((-deriv φ (-p.l_s) 0 - p.r_g * deriv φ (-p.l_s) 1) +
          gamma₂ * (φ (-p.l_s) 0 + p.r_g * φ (-p.l_s) 1)) -
        Real.exp (μ * t) *
          (-(p.beta / p.D) * (∫ y in (0 : ℝ)..p.l_s, deriv φ (-y) 0 * u₀ y) +
            gamma₂ * ((p.beta / p.D) * ∫ y in (0 : ℝ)..p.l_s, φ (-y) 0 * u₀ y)) =
        Real.exp (μ * t) * (c_const + gamma₂ * c_gamma2) := by
      dsimp only [c_const, c_gamma2]
      ring
    dsimp only at hgamma₂_root
    rw [hsum_eq, hgamma₂_root, mul_zero]
  have hsd0 : ∀ x t : ℝ, spaceDeriv u x t = 0 := fun x t ↦ by
    have h : HasDerivAt (fun y : ℝ ↦ Function.uncurry u (y, t)) 0 x := hasDerivAt_const x 0
    rw [spaceDeriv_eq_partialFst, partialFst_def]
    exact h.deriv
  have hsd20 : ∀ x t : ℝ, spaceDeriv2 u x t = 0 := fun x t ↦ by
    have heq : (fun y : ℝ ↦ partialFst (Function.uncurry u) (y, t)) = fun _ ↦ 0 := by
      ext y; exact hsd0 y t
    rw [spaceDeriv2_eq_partialFst, partialFst_def, heq]
    exact (hasDerivAt_const x 0).deriv
  have htd0 : ∀ x t : ℝ, 0 ≤ t → timeDeriv u x t = 0 := fun x t ht ↦ by
    have hcd0 : ContDiffOn ℝ 1 (Function.uncurry u) (Set.univ ∩ halfPlanePos) := contDiffOn_const
    have hd := @hasDerivWithinAt_timeDeriv Set.univ isOpen_univ u hcd0 x t ⟨trivial, trivial, ht⟩
    have hc := (hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)).derivWithin
      (uniqueDiffOn_Ici 0 t ht)
    exact (hd.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans (by simp [u])
  have hu_sol : IsLinearizedPlantSol p u X l
      (outputFeedbackControlCorrected p 0 1 gamma₂ u_hat X_hat l) := by
    refine ⟨⟨Set.univ, isOpen_univ, subset_univ _, contDiffOn_const, ?_⟩, ?_, ?_, ?_, ?_⟩
    · have h0 : partialFst (Function.uncurry u) = fun _ ↦ 0 := by
        ext q; simp [partialFst, u]
      rw [h0]
      exact contDiffOn_const
    · intro p₀ hp₀
      rw [htd0 p₀.1 p₀.2 hp₀.1, hsd0, hsd20]
      ring
    · intro t _
      rw [hsd0 0 t, hctrl_zero t]
    · intro t _
      simp [u, X, dotProduct]
    · intro t _
      have h0 : plantA p *ᵥ X t + spaceDeriv u (l t) t • plantB p = fun _ ↦ 0 := by
        rw [hsd0]
        ext i; fin_cases i <;> simp [X, Matrix.mulVec, dotProduct]
      rw [h0]
      exact hasDerivWithinAt_const t (Set.Ici 0) (fun _ : Fin 2 ↦ 0)
  have hsd_uh : ∀ x t : ℝ, spaceDeriv u_hat x t = -(c * Real.exp (μ * t) * ψ₁ x) := fun x t ↦ by
    have hf : HasDerivAt (fun y : ℝ ↦ u_hat y t) (-(c * Real.exp (μ * t) * ψ₁ x)) x := by
      dsimp only [u_hat, u₀]
      exact (((hψ_d1 x).const_mul c).neg.const_mul (Real.exp (μ * t))).congr_deriv (by ring)
    rw [spaceDeriv_eq_partialFst, partialFst_def]
    exact hf.deriv
  have hsd2_uh : ∀ x t : ℝ, spaceDeriv2 u_hat x t = -(c * Real.exp (μ * t) * ψ₂ x) :=
      fun x t ↦ by
    have heq : (fun y : ℝ ↦ partialFst (Function.uncurry u_hat) (y, t)) =
        fun y ↦ -(c * Real.exp (μ * t) * ψ₁ y) := by
      ext y; exact hsd_uh y t
    have hf : HasDerivAt (fun y : ℝ ↦ partialFst (Function.uncurry u_hat) (y, t))
        (-(c * Real.exp (μ * t) * ψ₂ x)) x := by
      rw [heq]
      exact (((hψ_d2 x).const_mul (c * Real.exp (μ * t))).neg).congr_deriv (by ring)
    rw [spaceDeriv2_eq_partialFst, partialFst_def]
    exact hf.deriv
  have hcd_t_uh : ContDiff ℝ 1 (fun t : ℝ ↦ -(c * Real.exp (μ * t))) :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).neg
  have hcd_ψ : ContDiff ℝ 1 ψ :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
      ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).sub
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
  have hcd_ψ₁ : ContDiff ℝ 1 ψ₁ :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hcd_uh : ContDiffOn ℝ 1 (Function.uncurry u_hat) Set.univ := by
    have heq : Function.uncurry u_hat = fun q : ℝ × ℝ ↦ -(c * Real.exp (μ * q.2)) * ψ q.1 := by
      ext ⟨x, t⟩
      change Real.exp (μ * t) * -(c * ψ x) = -(c * Real.exp (μ * t)) * ψ x
      ring
    rw [heq]
    exact ((hcd_t_uh.comp contDiff_snd).mul (hcd_ψ.comp contDiff_fst)).contDiffOn
  have hreg_uh : IsMovingDomainReg u_hat l := by
    have hpf : partialFst (Function.uncurry u_hat) =
        fun q : ℝ × ℝ ↦ -(c * Real.exp (μ * q.2)) * ψ₁ q.1 := by
      ext q; rw [← spaceDeriv_eq_partialFst, hsd_uh q.1 q.2]; ring
    refine ⟨Set.univ, isOpen_univ, subset_univ _, hcd_uh.mono inter_subset_left, ?_⟩
    rw [hpf]
    exact (((hcd_t_uh.comp contDiff_snd).mul
      (hcd_ψ₁.comp contDiff_fst)).contDiffOn).mono inter_subset_left
  have htd_uh : ∀ x t : ℝ, 0 ≤ t → timeDeriv u_hat x t = μ * u_hat x t := fun x t ht ↦ by
    have hd : HasDerivWithinAt (fun s ↦ u_hat x s) (timeDeriv u_hat x t) (Set.Ici 0) t :=
      hasDerivWithinAt_timeDeriv isOpen_univ (hcd_uh.mono inter_subset_left) ⟨trivial, trivial, ht⟩
    have ht_d : HasDerivWithinAt (fun s : ℝ ↦ u_hat x s) (μ * u_hat x t) (Set.Ici 0) t := by
      have he : HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s)) (μ * Real.exp (μ * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul μ).exp
      exact ((he.mul_const (u₀ x)).hasDerivWithinAt).congr_deriv (by dsimp [u_hat]; ring)
    exact (hd.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
      (ht_d.derivWithin (uniqueDiffOn_Ici 0 t ht))
  have hu_hat_sol : IsObserverSol p u_hat X_hat l
      (outputFeedbackControlCorrected p 0 1 gamma₂ u_hat X_hat l)
      (fun x y ↦ -observerGainP1 p 0.05 (p.D / p.a) x y) l₁ l₂
      (fun t ↦ spaceDeriv u (l t) t) (fun t ↦ dotProduct measC (X t)) := by
    refine ⟨hreg_uh, ?_, ?_, ?_, ?_⟩
    · intro p₀ hp₀
      have htip : spaceDeriv u_hat (l p₀.2) p₀.2 = 0 := by
        rw [hsd_uh]; dsimp only [l, ψ₁, k]; rw [div_mul_cancel₀ _ p.hl_s.ne', Real.sin_pi]; ring
      dsimp only
      rw [hsd0 (l p₀.2) p₀.2, htip, sub_zero, mul_zero, add_zero]
      calc timeDeriv u_hat p₀.1 p₀.2
          = -(c * Real.exp (μ * p₀.2) * (μ * ψ p₀.1)) := by
              rw [htd_uh p₀.1 p₀.2 hp₀.1]; dsimp only [u_hat, u₀]; ring
        _ = -(c * Real.exp (μ * p₀.2) * (p.D * ψ₂ p₀.1 - p.a * ψ₁ p₀.1 - p.g * ψ p₀.1)) := by
              rw [hψ_ode p₀.1]
        _ = p.D * spaceDeriv2 u_hat p₀.1 p₀.2 - p.a * spaceDeriv u_hat p₀.1 p₀.2 -
              p.g * u_hat p₀.1 p₀.2 := by
              rw [hsd_uh, hsd2_uh]; dsimp only [u_hat, u₀]; ring
    · intro t _
      rw [hsd_uh, hctrl_zero t]
      simp [ψ₁]
    · intro t _
      dsimp only [u_hat, u₀, X_hat, l, c]
      rw [div_mul_cancel₀ _ hψL_ne]
      simp [dotProduct, Fin.sum_univ_two, X₀]
      ring
    · intro t _
      have he : HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s)) (μ * Real.exp (μ * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul μ).exp
      have hX_d : HasDerivWithinAt X_hat ((μ * Real.exp (μ * t)) • X₀) (Set.Ici 0) t :=
        (he.smul_const X₀).hasDerivWithinAt
      have heq : (μ * Real.exp (μ * t)) • X₀ =
          plantA p *ᵥ X_hat t + spaceDeriv u (l t) t • plantB p +
            (dotProduct measC (X t) - dotProduct measC (X_hat t)) • observerGainVec l₁ l₂ := by
        rw [hsd0]
        ext i
        fin_cases i
        · dsimp only [X_hat, X₀, v, l₁, l₂]
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          field_simp [p.hr_g.ne']
          ring
        · dsimp only [X_hat, X₀, v, l₂]
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ring
      exact hX_d.congr_deriv heq
  refine ⟨p.l_s, (1 : ℝ) * 10 ^ (-13 : ℤ), 0.05, p.D / p.a, gamma₂, l₁, l₂, 0, 1,
    l, l', u, u_hat, X, X_hat,
    ⟨p.hl_s, fun _ _ ↦ ⟨p.hl_s, le_rfl⟩⟩,
    ⟨by norm_num, fun _ _ ↦ hasDerivWithinAt_const _ (Set.Ici 0) p.l_s,
      fun _ _ ↦ by rw [abs_zero]; norm_num⟩,
    continuousOn_const, ?_, by norm_num, ?_, hgamma₂_ge, hobs_hurwitz, ?_,
    p.hl_s.le, fun _ _ ↦ by dsimp [l, X, p]; ring, hu_sol, hu_hat_sol, ?_⟩
  · have h1 : (1 : ℝ) * 10 ^ (-13 : ℤ) ≤ p.g / (3 * gamma₂) := by
      rw [le_div_iff₀ (by linarith only [hgamma₂_mem.1])]
      have h2 : (1 : ℝ) * 10 ^ (-13 : ℤ) * (3 * gamma₂) ≤
          (1 : ℝ) * 10 ^ (-13 : ℤ) * (3 * 300000) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgamma₂_le (by norm_num)) (by norm_num)
      have h3 : (1 : ℝ) * 10 ^ (-13 : ℤ) * (3 * 300000) ≤ p.g := by
        dsimp only [p]; rw [hg_eq]; norm_num
      exact h2.trans h3
    have h2 : (1 : ℝ) * 10 ^ (-13 : ℤ) ≤
        min (p.D / (8 * p.l_s)) ((p.g + 0.05) / (2 * (p.D / p.a))) := by
      dsimp only [p]; rw [hD_eq, ha_eq, hg_eq, hls_eq]; norm_num
    exact le_min h1 h2
  · dsimp only [p]; rw [hD_eq, ha_eq]; norm_num
  · rw [isHurwitzStable_closedLoopMat_iff, hat_eq, hbeta_eq]; norm_num
  · rw [closedLoopMeasure_def]
    have h1 : 0 ≤ spatialH1NormSq (fun x ↦ u x 0) (l 0) := spatialH1NormSq_nonneg p.hl_s.le
    have h2 : 0 ≤ ∑ i : Fin 2, X 0 i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3 : 0 ≤ spatialH1NormSq (fun x ↦ u_hat x 0) (l 0) := spatialH1NormSq_nonneg p.hl_s.le
    have h4 : 0 < ∑ i : Fin 2, X_hat 0 i ^ 2 := by
      rw [Fin.sum_univ_two]
      have h0 : X_hat 0 0 = -1 := by simp [X_hat, X₀, v]
      rw [h0]
      positivity
    linarith only [h1, h2, h3, h4]

end Papers.arxiv_2203_16733

end
