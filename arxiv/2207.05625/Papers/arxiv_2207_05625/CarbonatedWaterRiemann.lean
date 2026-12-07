module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.C. Alvarez, J. Bruining, D. Marchesin,
   "Nonlinear wave interactions in geochemical modeling", arXiv:2207.05625 (arXiv:2207.05625v2),
   https://arxiv.org/abs/2207.05625, DOI: https://doi.org/10.1016/j.jde.2022.12.034. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05625.CharacteristicShock
public import Papers.arxiv_2207_05625.CoincidenceLoci
public import Papers.arxiv_2207_05625.RiemannProblem

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Carbonated-Water Riemann–Goursat Witnesses and Speed-Reversal Obstruction

Formalization of the analytical four-component (`m = 2`, `Fin 4`) carbonated-water Riemann–Goursat
solutions and wave-speed compatibility witnesses from Section 7.1.1
(`Surfacecomplexx1.tex`, lines 922–1005) of A. C. Alvarez,
J. Bruining, and D. Marchesin, *Nonlinear wave interactions in geochemical modeling*
(`arXiv:2207.05625v2`), proved under standard Lean axioms:

1. **Cross-plane four-wave Riemann–Goursat witness**: explicit smooth four-component
   carbonated-water system (`carbWaterDensities`, `carbOilDensities`, `carbRockAdsorption`) at
   physical porosity $\varphi = 1 / 2 \in (0, 1)$, active surface-complexation rock adsorption, and
   compositional S-shaped fractional flow (`IsParamSShapedFlow`) exhibiting the four-wave path
   $L \xrightarrow{\mathcal{R}_s} A \xrightarrow{\mathcal{R}_{\Lambda_1}} B
   \xrightarrow{\mathcal{R}_{\Lambda_2} / \mathcal{H}_{\Lambda_2}} C \xrightarrow{\mathcal{H}_s} R$
   moving from the plane $y_1 = 0$ ($L, A, B$) transversely across the linearly degenerate
   $\Lambda_2 = 0$ contact wave ($B \to C$, realized both as an exact constant-speed lifted
   characteristic integral curve $\gamma_3$ and as a coinciding Rankine–Hugoniot `IsChemicalShock`)
   to the plane $y_1 = 1 / 2$ ($C, R$), with $A \in \Gamma_{\Lambda_1}$ (`coincidenceLocus`),
   characteristic Buckley–Leverett shock tangency $\sigma(C, R) = \lambda_s(C) >
   \lambda_{\Lambda_2}(C)$, and the open perturbed right-state family $R^* = (s^*, y_C, u_C)$ of
   strict $3$-Lax shocks and compatible four-wave Riemann solutions for $s^* \in (0, 1 / 6)$.
2. **Same-plane three-wave Riemann–Goursat witness**: analytical four-component three-wave sequence
   $L \xrightarrow{\mathcal{R}_s} A \xrightarrow{\mathcal{R}_{\Lambda_1}} B
   \xrightarrow{\mathcal{H}_s} R$ remaining inside the invariant plane $y_1 = 0$ with
   $A \in \Gamma_{\Lambda_1}$ and characteristic Buckley–Leverett shock tangency
   $\sigma(B, R) = \lambda_s(B)$.
3. **Speed-reversal incompatibility witness**: genuine Rankine–Hugoniot Buckley–Leverett saturation
   shocks at $\varphi = 1 / 2 \in (0, 1)$ and S-shaped fractional flow whose reversed speed order
   ($\sigma_2 < \sigma_1$) violates `IsRiemannSolution`.

## Main declarations

- `Papers.arxiv_2207_05625.exists_carb_fourWave_riemann_witness`: cross-plane four-component
  four-wave Riemann–Goursat witness, transversal $\Lambda_2 = 0$ contact integral curve and
  coinciding chemical shock, characteristic Buckley–Leverett shock speed comparison, and open
  strict $3$-Lax right-state family.
- `Papers.arxiv_2207_05625.exists_carb_fourWave_contact_riemann_witness`: non-degenerate
  constant-speed `WaveKind.contact` (`IsChemicalContactCurve`, `U_B ≠ U_C`) four-wave
  Riemann–Goursat solution via `riemannSolution_fourWave_contact_of_compatible`.
- `Papers.arxiv_2207_05625.exists_carb_threeWave_riemann_witness`: same-plane four-component
  three-wave Riemann–Goursat witness in $y_1 = 0$ with characteristic shock tangency.
- `Papers.arxiv_2207_05625.exists_not_isRiemannSolution_speed_reversal`: negative non-tautology
  witness refuting `IsRiemannSolution` under reversed Buckley–Leverett shock speeds.

## Source correspondence

- Linearly degenerate $\Lambda_2 = 0$ contact coincidence, invariant $y_1$-planes, and transversal
  $y_1$-displacement (`Surfacecomplexx1.tex`, Section 7.1.1,
  lines 922–929, 966): `exists_carb_fourWave_riemann_witness`,
  `exists_carb_fourWave_contact_riemann_witness`.
- Cross-plane four-wave Riemann–Goursat construction $L \to A \to B \to C \to R$ and open strict
  $3$-Lax perturbation family $C \to R^*$ (Eq. (69), lines 930–983):
  `exists_carb_fourWave_riemann_witness`, `exists_carb_fourWave_contact_riemann_witness`.
- Same-plane three-wave Riemann–Goursat construction $L \to A \to B \to R$ with characteristic
  Buckley–Leverett shock $\sigma(B, R) = \lambda_s(B)$ (lines 984–1005):
  `exists_carb_threeWave_riemann_witness`.
- Geometrical wave-speed compatibility necessity (Eq. (66), lines 842–845, 982):
  `exists_not_isRiemannSolution_speed_reversal`.

## Formalization Notes

- In `Surfacecomplexx1.tex` line 976, $\lambda_{\Lambda_2}(C) = \sigma(C, R)$ is a subscript typo
  for the characteristic Buckley–Leverett shock tangency $\lambda_s(C) = \sigma(C, R)$ while
  $\lambda_{\Lambda_2}(C) < \lambda_s(C) = \sigma(C, R)$ (matching the numerical wave speeds in the
  Figure 2 caption on line 971 and the analogous formula $\sigma(B, R) = \lambda_s(B)$ on line 990;
  verified analytically in `exists_carb_fourWave_riemann_witness`).
- Minor figure-caption typos in Section 7.1.1: Figure 1 caption (line 955) writes $y_2 = 0.3$ for
  $y_1 = 0.3$; Figure 2 caption (line 971) writes $R = (0.15, 0.03, 2.74)$ and $\sigma(C, L)$ for
  $R = (0.27, 0.3, 2.74)$ and $\sigma(C, R)$; Figure 3 caption (line 1000) writes
  $2.73.15 \times 10^{-5}$, $\mathcal{R}_{\Lambda_1}(B)$, $\mathcal{H}_s(C)$, and $\sigma(C, L)$
  for $2.73 \times 10^{-5}$, the extended curve, $\mathcal{H}_s(B)$, and $\sigma(B, R)$.
-/

public noncomputable section

open Filter Matrix MeasureTheory Set Topology

namespace Papers.arxiv_2207_05625

section CarbonatedWaterWitnesses

private def wPathS (t : ℝ) : ℝ := 5 / 6 - (1 / 6) * t ^ 2

private def wClamp (y₂ : ℝ) : ℝ := max 0 (min 1 y₂)

private lemma wClamp_mem_Icc (y₂ : ℝ) : wClamp y₂ ∈ Icc 0 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 y₂)⟩

private lemma wClamp_eq_of_mem {y₂ : ℝ} (hy : y₂ ∈ Icc 0 1) : wClamp y₂ = y₂ := by
  rw [wClamp, min_eq_right hy.2, max_eq_right hy.1]

private lemma wPathS_mem_Icc {t : ℝ} (ht : t ∈ Icc 0 1) : wPathS t ∈ Icc (2 / 3) (5 / 6) := by
  rw [wPathS]
  have hsq : t ^ 2 ∈ Icc 0 1 := ⟨sq_nonneg t, by nlinarith [ht.1, ht.2]⟩
  exact ⟨by linarith [hsq.2], by linarith [hsq.1]⟩

private lemma one_sub_cubic_pos {s : ℝ} (hs : s ∈ Icc (2 / 3) (5 / 6)) :
    0 < 1 - ConservationLaw.cubicBuckleyLeverett s := by
  rw [ConservationLaw.cubicBuckleyLeverett_def]
  have hfac : 1 - (3 * s ^ 2 - 2 * s ^ 3) = (1 - s) ^ 2 * (1 + 2 * s) := by ring
  rw [hfac]
  exact mul_pos (sq_pos_of_pos (by linarith [hs.2])) (by linarith [hs.1])

private lemma s_sub_cubic_neg {s : ℝ} (hs : s ∈ Icc (2 / 3) (5 / 6)) :
    s - ConservationLaw.cubicBuckleyLeverett s < 0 := by
  rw [ConservationLaw.cubicBuckleyLeverett_def]
  have hfac : s - (3 * s ^ 2 - 2 * s ^ 3) = -(s * (1 - s) * (2 * s - 1)) := by ring
  rw [hfac]
  exact neg_neg_of_pos
    (mul_pos (mul_pos (by linarith [hs.1]) (by linarith [hs.2])) (by linarith [hs.1]))

private lemma s_sub_lam1_neg {s : ℝ} (hs : s ∈ Icc (2 / 3) (5 / 6)) : s - 25 / 18 < 0 := by
  linarith [hs.2]

private def wGval (s : ℝ) : ℝ :=
  6 * s * (1 - s) - (ConservationLaw.cubicBuckleyLeverett s - 25 / 18) / (s - 25 / 18)

private def wAval (s : ℝ) : ℝ :=
  (25 / 18 : ℝ) * (s - ConservationLaw.cubicBuckleyLeverett s) / (s - 25 / 18)

private def wBval (s : ℝ) : ℝ :=
  (1 - 25 / 18 : ℝ) * (s - ConservationLaw.cubicBuckleyLeverett s) / (s - 25 / 18)

private def wRateG (y₂ : ℝ) : ℝ :=
  let t := wClamp y₂
  let s := wPathS t
  (-(1 / 3 : ℝ) * t * wGval s - wBval s * 25) / (1 - ConservationLaw.cubicBuckleyLeverett s)

private def wRateH (y₂ : ℝ) : ℝ :=
  let t := wClamp y₂
  let s := wPathS t
  (ConservationLaw.cubicBuckleyLeverett s * wBval s * 25 - -(1 / 3 : ℝ) * t * wGval s) /
    ((1 - ConservationLaw.cubicBuckleyLeverett s) * wAval s)

private lemma continuous_wClamp : Continuous wClamp :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma continuous_wPathS_clamp : Continuous (fun y₂ ↦ wPathS (wClamp y₂)) :=
  continuous_const.sub (continuous_const.mul (continuous_wClamp.pow 2))

private lemma continuous_cubic_wPathS_clamp :
    Continuous (fun y₂ ↦ ConservationLaw.cubicBuckleyLeverett (wPathS (wClamp y₂))) := by
  rw [show (fun y₂ ↦ ConservationLaw.cubicBuckleyLeverett (wPathS (wClamp y₂))) =
      fun y₂ ↦ 3 * (wPathS (wClamp y₂)) ^ 2 - 2 * (wPathS (wClamp y₂)) ^ 3 from
    funext fun y₂ ↦ ConservationLaw.cubicBuckleyLeverett_def _]
  exact (continuous_const.mul (continuous_wPathS_clamp.pow 2)).sub
    (continuous_const.mul (continuous_wPathS_clamp.pow 3))

private lemma continuous_wRateG : Continuous wRateG := by
  have hc_t := continuous_wClamp
  have hc_s := continuous_wPathS_clamp
  have hc_f := continuous_cubic_wPathS_clamp
  refine Continuous.div (Continuous.sub ((continuous_const.mul hc_t).mul
    (((continuous_const.mul hc_s).mul (continuous_const.sub hc_s)).sub
      ((hc_f.sub continuous_const).div (hc_s.sub continuous_const) fun y₂ ↦
        (s_sub_lam1_neg (wPathS_mem_Icc (wClamp_mem_Icc y₂))).ne)))
    (Continuous.mul ((continuous_const.mul (hc_s.sub hc_f)).div (hc_s.sub continuous_const)
      fun y₂ ↦ (s_sub_lam1_neg (wPathS_mem_Icc (wClamp_mem_Icc y₂))).ne) continuous_const))
    (continuous_const.sub hc_f)
    fun y₂ ↦ (one_sub_cubic_pos (wPathS_mem_Icc (wClamp_mem_Icc y₂))).ne'

private lemma continuous_wRateH : Continuous wRateH := by
  have hc_t := continuous_wClamp
  have hc_s := continuous_wPathS_clamp
  have hc_f := continuous_cubic_wPathS_clamp
  refine Continuous.div (Continuous.sub ((hc_f.mul ((continuous_const.mul (hc_s.sub hc_f)).div
    (hc_s.sub continuous_const) fun y₂ ↦
      (s_sub_lam1_neg (wPathS_mem_Icc (wClamp_mem_Icc y₂))).ne)).mul continuous_const)
    ((continuous_const.mul hc_t).mul (((continuous_const.mul hc_s).mul
      (continuous_const.sub hc_s)).sub ((hc_f.sub continuous_const).div (hc_s.sub continuous_const)
        fun y₂ ↦ (s_sub_lam1_neg (wPathS_mem_Icc (wClamp_mem_Icc y₂))).ne))))
    ((continuous_const.sub hc_f).mul ((continuous_const.mul (hc_s.sub hc_f)).div
      (hc_s.sub continuous_const) fun y₂ ↦
        (s_sub_lam1_neg (wPathS_mem_Icc (wClamp_mem_Icc y₂))).ne)) fun y₂ ↦ ?_
  have hs := wPathS_mem_Icc (wClamp_mem_Icc y₂)
  exact mul_ne_zero (one_sub_cubic_pos hs).ne'
    (div_ne_zero (mul_ne_zero (by norm_num) (s_sub_cubic_neg hs).ne) (s_sub_lam1_neg hs).ne)

private lemma wRateG_pos (y₂ : ℝ) : 0 < wRateG y₂ := by
  dsimp only [wRateG, wGval, wBval]
  set t := wClamp y₂
  set s := wPathS t
  have ht := wClamp_mem_Icc y₂
  have hs := wPathS_mem_Icc ht
  have hslam : 0 < 25 / 18 - s := by linarith [hs.2]
  refine div_pos ?_ (one_sub_cubic_pos hs)
  rw [← mul_pos_iff_of_pos_right hslam]
  have hne : s - 25 / 18 ≠ 0 := by linarith
  have h1 : (ConservationLaw.cubicBuckleyLeverett s - 25 / 18) / (s - 25 / 18) * (25 / 18 - s) =
      -(ConservationLaw.cubicBuckleyLeverett s - 25 / 18) := by
    rw [← neg_sub s (25 / 18), mul_neg, div_mul_cancel₀ _ hne]
  have h2 : (1 - 25 / 18 : ℝ) * (s - ConservationLaw.cubicBuckleyLeverett s) /
      (s - 25 / 18) * 25 * (25 / 18 - s) =
      (175 / 18 : ℝ) * (s - ConservationLaw.cubicBuckleyLeverett s) := by
    have hc := div_mul_cancel₀
      ((1 - 25 / 18 : ℝ) * (s - ConservationLaw.cubicBuckleyLeverett s)) hne
    linear_combination -25 * hc
  have hmul : (-(1 / 3 : ℝ) * t * (6 * s * (1 - s) -
      (ConservationLaw.cubicBuckleyLeverett s - 25 / 18) / (s - 25 / 18)) -
      (1 - 25 / 18 : ℝ) * (s - ConservationLaw.cubicBuckleyLeverett s) / (s - 25 / 18) * 25) *
      (25 / 18 - s) = (1 / 3 : ℝ) * t * ((s - 25 / 18) * (6 * s * (1 - s)) -
        (ConservationLaw.cubicBuckleyLeverett s - 25 / 18)) +
      (175 / 18 : ℝ) * (ConservationLaw.cubicBuckleyLeverett s - s) := by
    linear_combination (1 / 3 : ℝ) * t * h1 - h2
  rw [hmul, ConservationLaw.cubicBuckleyLeverett_def]
  have hG_lb : -(1 / 2 : ℝ) ≤
      (s - 25 / 18) * (6 * s * (1 - s)) - (3 * s ^ 2 - 2 * s ^ 3 - 25 / 18) := by
    nlinarith [hs.1, hs.2, sq_nonneg (s - 2 / 3), sq_nonneg (5 / 6 - s)]
  have hterm1 : -(1 / 6 : ℝ) ≤ (1 / 3 : ℝ) * t *
      ((s - 25 / 18) * (6 * s * (1 - s)) - (3 * s ^ 2 - 2 * s ^ 3 - 25 / 18)) := by
    have hmul1 :=
      mul_le_mul_of_nonneg_left hG_lb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) ht.1)
    nlinarith [ht.1, ht.2]
  have hsf_lb : (5 / 108 : ℝ) ≤ 3 * s ^ 2 - 2 * s ^ 3 - s := by
    have hfac : 3 * s ^ 2 - 2 * s ^ 3 - s = s * (1 - s) * (2 * s - 1) := by ring
    have h1' : (5 / 36 : ℝ) ≤ s * (1 - s) := by nlinarith [hs.1, hs.2]
    have h2' : (1 / 3 : ℝ) ≤ 2 * s - 1 := by linarith [hs.1]
    have h3 : (5 / 36 : ℝ) * (1 / 3) ≤ s * (1 - s) * (2 * s - 1) := by nlinarith
    linarith [hfac, h3]
  linarith

private lemma strictAntiOn_lam1_factor :
    StrictAntiOn (fun s ↦ (ConservationLaw.cubicBuckleyLeverett s - 25 / 18) / (s - 25 / 18))
      (Icc (2 / 3) (5 / 6)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (2 / 3) (5 / 6)) ?_ ?_
  · refine ContinuousOn.div ?_ (continuousOn_id.sub continuousOn_const) fun s hs ↦
      (s_sub_lam1_neg hs).ne
    rw [show ConservationLaw.cubicBuckleyLeverett = fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3 from
      funext ConservationLaw.cubicBuckleyLeverett_def]
    exact ((continuousOn_const.mul (continuousOn_id.pow 2)).sub
      (continuousOn_const.mul (continuousOn_id.pow 3))).sub continuousOn_const
  · intro s hs
    rw [interior_Icc] at hs
    have hne : s - 25 / 18 ≠ 0 := by linarith [hs.2]
    have h1 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) (6 * s * (1 - s)) s :=
      (((hasDerivAt_pow 2 s).const_mul 3).fun_sub
        ((hasDerivAt_pow 3 s).const_mul 2)).congr_deriv (by ring)
    have hfc : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3 - 25 / 18) (6 * s * (1 - s)) s :=
      h1.sub_const (25 / 18 : ℝ)
    have hden : HasDerivAt (fun x : ℝ ↦ x - 25 / 18) 1 s := (hasDerivAt_id' s).sub_const (25 / 18)
    have hq := hfc.fun_div hden hne
    have hcomb : (6 * s * (1 - s) * (s - 25 / 18) - (3 * s ^ 2 - 2 * s ^ 3 - 25 / 18) * 1) /
        (s - 25 / 18) ^ 2 = ((5 / 6 - s) * (4 * s ^ 2 - 8 * s + 5 / 3)) / (s - 25 / 18) ^ 2 := by
      field_simp [hne]; ring
    have heq : (fun x ↦ (ConservationLaw.cubicBuckleyLeverett x - 25 / 18) / (x - 25 / 18)) =
        fun x ↦ (3 * x ^ 2 - 2 * x ^ 3 - 25 / 18) / (x - 25 / 18) := by
      ext x; rw [ConservationLaw.cubicBuckleyLeverett_def]
    rw [heq, hq.deriv, hcomb, div_neg_iff]
    right
    exact ⟨mul_neg_of_pos_of_neg (sub_pos.2 hs.2) (by nlinarith [hs.1, hs.2]),
      sq_pos_of_ne_zero hne⟩

private def whFn (y₂ : ℝ) : ℝ := ∫ η in (0 : ℝ)..y₂, wRateH η
private def wgFn (ξ : ℝ) : ℝ := ∫ η in (0 : ℝ)..ξ, wRateG η
private def wInvFn (y₂ : ℝ) : ℝ := ∫ η in (0 : ℝ)..y₂, Real.exp (-whFn η)
private def wρw1 (y : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.exp (whFn (y.ofLp 1))
private def wρw2 (y : EuclideanSpace ℝ (Fin 2)) : ℝ := y.ofLp 0
private def wρw3 (y : EuclideanSpace ℝ (Fin 2)) : ℝ := (-7 * wInvFn (y.ofLp 1)) * wρw1 y
private def wρo4 (y : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.exp (25 * y.ofLp 1)
private def wrw : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ := carbWaterDensities wρw1 wρw2 wρw3
private def wro : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ := carbOilDensities (fun _ ↦ 1 / 4) wρo4
private def wrr : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ :=
  carbRockAdsorption (fun _ ↦ 1 / 100) (fun _ ↦ 1 / 50)
private def wf : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun s _ ↦ ConservationLaw.cubicBuckleyLeverett s
private def wΛ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := ![fun _ _ ↦ 25 / 18, fun _ _ ↦ 0]
private def wφ : ℝ := 1 / 2
private def wuHat : ℝ := Real.exp (wgFn 1)
private def wuB : ℝ := (1 / 2) * wuHat
private def wy0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
private def wyB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
private def wyC : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1]
private def wUL : StateSpace 2 := (9 / 10, wy0, 1 / 2)
private def wUA : StateSpace 2 := (5 / 6, wy0, 1 / 2)
private def wUB : StateSpace 2 := (2 / 3, wyB, wuB)
private def wUC : StateSpace 2 := (2 / 3, wyC, wuB)
private def wUR3 : StateSpace 2 := (1 / 6, wyB, wuB)

private lemma w_hasDerivAt_hFn (y₂ : ℝ) : HasDerivAt whFn (wRateH y₂) y₂ :=
  (intervalIntegral.integral_hasStrictDerivAt_right (continuous_wRateH.intervalIntegrable 0 y₂)
    (continuous_wRateH.stronglyMeasurableAtFilter volume (𝓝 y₂))
    continuous_wRateH.continuousAt).hasDerivAt

private lemma w_hasDerivAt_gFn (ξ : ℝ) : HasDerivAt wgFn (wRateG ξ) ξ :=
  (intervalIntegral.integral_hasStrictDerivAt_right (continuous_wRateG.intervalIntegrable 0 ξ)
    (continuous_wRateG.stronglyMeasurableAtFilter volume (𝓝 ξ))
    continuous_wRateG.continuousAt).hasDerivAt

private lemma w_hasDerivAt_invFn (y₂ : ℝ) : HasDerivAt wInvFn (Real.exp (-whFn y₂)) y₂ := by
  have hc : Continuous (fun η ↦ Real.exp (-whFn η)) := Real.continuous_exp.comp
    (continuous_iff_continuousAt.mpr fun t ↦ (w_hasDerivAt_hFn t).continuousAt).neg
  exact (intervalIntegral.integral_hasStrictDerivAt_right (hc.intervalIntegrable 0 y₂)
    (hc.stronglyMeasurableAtFilter volume (𝓝 y₂)) hc.continuousAt).hasDerivAt

private lemma w_hasFDerivAt_ρw1 (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt wρw1 ((wRateH (y.ofLp 1) * Real.exp (whFn (y.ofLp 1))) •
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) y := by
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hp1 : HasFDerivAt (fun z ↦ whFn (p1 z)) (wRateH (y.ofLp 1) • p1) y :=
    (w_hasDerivAt_hFn (p1 y)).comp_hasFDerivAt y p1.hasFDerivAt
  convert (Real.hasDerivAt_exp (whFn (p1 y))).comp_hasFDerivAt y hp1 using 1
  · ext1 z; rfl
  · simp [p1, smul_smul, mul_comm]

private lemma w_fderiv_ρw1 (y : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    fderiv ℝ wρw1 y (EuclideanSpace.single k 1) =
      wRateH (y.ofLp 1) * wρw1 y * (if k = 1 then 1 else 0) := by
  rw [(w_hasFDerivAt_ρw1 y).fderiv]
  fin_cases k <;> simp [wρw1]

private lemma w_fderiv_ρw2 (y : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    fderiv ℝ wρw2 y (EuclideanSpace.single k 1) = if k = 0 then 1 else 0 := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  change fderiv ℝ p0 y (EuclideanSpace.single k 1) = _
  rw [p0.hasFDerivAt.fderiv]
  fin_cases k <;> simp [p0]

private lemma w_fderiv_ρw3 (y : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    fderiv ℝ wρw3 y (EuclideanSpace.single k 1) =
      (-7 + wRateH (y.ofLp 1) * wρw3 y) * (if k = 1 then 1 else 0) := by
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hinv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ wInvFn (p1 z))
      (Real.exp (-whFn (y.ofLp 1)) • p1) y :=
    (w_hasDerivAt_invFn (p1 y)).comp_hasFDerivAt y p1.hasFDerivAt
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -7 * wInvFn (p1 z))
      ((-7 * Real.exp (-whFn (y.ofLp 1))) • p1) y :=
    (hinv.const_mul (-7 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [smul_smul])
  have hmul : HasFDerivAt wρw3 _ y := h1.mul (w_hasFDerivAt_ρw1 y)
  rw [hmul.fderiv]
  have hexp_mul : Real.exp (-whFn (y.ofLp 1)) * Real.exp (whFn (y.ofLp 1)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  fin_cases k
  · simp [p1]
  · simp [p1, wρw3, wρw1]
    linear_combination -7 * hexp_mul

private lemma w_fderiv_ρo4 (y : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    fderiv ℝ wρo4 y (EuclideanSpace.single k 1) = (25 * wρo4 y) * (if k = 1 then 1 else 0) := by
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hexp : HasFDerivAt wρo4 _ y := (p1.hasFDerivAt.const_mul (25 : ℝ)).exp
  rw [hexp.fderiv]
  fin_cases k <;> simp [p1, wρo4]; ring

private lemma wrw_0 : (fun z ↦ wrw z 0) = wρw1 := funext fun _ ↦ carbWaterDensities_zero ..
private lemma wrw_1 : (fun z ↦ wrw z 1) = wρw2 := funext fun _ ↦ carbWaterDensities_one ..
private lemma wrw_2 : (fun z ↦ wrw z 2) = wρw3 := funext fun _ ↦ carbWaterDensities_two ..
private lemma wrw_3 : (fun z ↦ wrw z 3) = fun _ ↦ 0 := funext fun _ ↦ carbWaterDensities_three ..
private lemma wro_0 : (fun z ↦ wro z 0) = fun _ ↦ 0 := funext fun _ ↦ carbOilDensities_zero ..
private lemma wro_2 : (fun z ↦ wro z 2) = fun _ ↦ 1 :=
  funext fun _ ↦ by rw [wro, carbOilDensities_two]; norm_num
private lemma wro_3 : (fun z ↦ wro z 3) = wρo4 := funext fun _ ↦ carbOilDensities_three ..
private lemma wrr_0 : (fun z ↦ wrr z 0) = fun _ ↦ 0 := funext fun _ ↦ carbRockAdsorption_zero ..
private lemma wrr_3 : (fun z ↦ wrr z 3) = fun _ ↦ 1 / 50 :=
  funext fun _ ↦ carbRockAdsorption_three ..

private lemma wrr_fderiv_zero (y : EuclideanSpace ℝ (Fin 2)) (j : Fin 4) :
    fderiv ℝ (fun z ↦ wrr z j) y = 0 := by
  have hconst : (fun z ↦ wrr z j) = fun _ ↦ wrr y j := by
    ext z
    fin_cases j
    · simp only [Fin.zero_eta, wrr, carbRockAdsorption_zero]
    · simp only [Fin.mk_one, wrr, carbRockAdsorption_one]
    · simp only [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, wrr, carbRockAdsorption_two]
    · simp only [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, wrr, carbRockAdsorption_three]
  rw [hconst]
  simp

private lemma wRateG_of_mem {ξ : ℝ} (hξ : ξ ∈ Icc 0 1) :
    wRateG ξ = (-(1 / 3 : ℝ) * ξ * wGval (wPathS ξ) - wBval (wPathS ξ) * 25) /
      (1 - ConservationLaw.cubicBuckleyLeverett (wPathS ξ)) := by
  rw [wRateG, wClamp_eq_of_mem hξ]

private lemma wRateH_of_mem {ξ : ℝ} (hξ : ξ ∈ Icc 0 1) :
    wRateH ξ = (ConservationLaw.cubicBuckleyLeverett (wPathS ξ) * wBval (wPathS ξ) * 25 -
      -(1 / 3 : ℝ) * ξ * wGval (wPathS ξ)) /
      ((1 - ConservationLaw.cubicBuckleyLeverett (wPathS ξ)) * wAval (wPathS ξ)) := by
  rw [wRateH, wClamp_eq_of_mem hξ]

private lemma w_coeffG {ξ : ℝ} (hξ : ξ ∈ Icc 0 1) :
    chemicalLiftCoeffG wφ wrw wro wrr wf (wPathS ξ) (WithLp.toLp 2 ![0, ξ]) (25 / 18) 1 =
      wRateG ξ := by
  set yξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, ξ]
  rw [chemicalLiftCoeffG_def, wRateG_of_mem hξ, show Fin.last 3 = (3 : Fin 4) from rfl,
    elimGamma_def, elimVarrho_def, elimPi_def, elimNu_def, wrw_0, wrw_3, wro_0, wro_3, wrr_0,
    wrr_3, w_fderiv_ρw1, w_fderiv_ρo4]
  simp only [rhoJump_def, wrw, wro, carbWaterDensities_zero, carbWaterDensities_three,
    carbOilDensities_zero, carbOilDensities_three, fderiv_const_apply, zero_apply, zero_mul,
    mul_zero, sub_zero, zero_sub, ↓reduceIte, mul_one]
  have hy1 : yξ.ofLp 1 = ξ := by simp [yξ]
  rw [hy1, wRateH_of_mem hξ]
  have hs := wPathS_mem_Icc hξ
  have hrw1 : wρw1 yξ ≠ 0 := (Real.exp_pos _).ne'
  have hro4 : wρo4 yξ ≠ 0 := (Real.exp_pos _).ne'
  have hf1_ne : 1 - ConservationLaw.cubicBuckleyLeverett (wPathS ξ) ≠ 0 :=
    (one_sub_cubic_pos hs).ne'
  have ha_ne : wAval (wPathS ξ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (s_sub_cubic_neg hs).ne) (s_sub_lam1_neg hs).ne
  rw [show wf (wPathS ξ) yξ = ConservationLaw.cubicBuckleyLeverett (wPathS ξ) from rfl,
    show 25 / 18 * (wPathS ξ - ConservationLaw.cubicBuckleyLeverett (wPathS ξ)) /
      (wPathS ξ - 25 / 18) = wAval (wPathS ξ) from rfl,
    show (1 - 25 / 18) * (wPathS ξ - ConservationLaw.cubicBuckleyLeverett (wPathS ξ)) /
      (wPathS ξ - 25 / 18) = wBval (wPathS ξ) from rfl]
  field_simp [hrw1, hro4, hf1_ne, ha_ne]
  ring

private lemma w_hw1 :
    IsElementaryWave wφ wrw wro wrr wf wΛ .saturation .rarefaction wUL wUA (27 / 50) (5 / 6) := by
  rw [isElementaryWave_saturation_rarefaction_iff]
  let γ₁ : ℝ → StateSpace 2 := fun ξ ↦ (1 - ξ, wy0, 1 / 2)
  refine ⟨1 / 10, 1 / 6, γ₁, by norm_num, Prod.ext (by simp [γ₁, wUL]; norm_num) rfl,
    Prod.ext (by simp [γ₁, wUA]; norm_num) rfl, ?_, ?_, ?_⟩
  · rw [isSaturationRarefactionCurve_iff]
    refine ⟨ordConnected_Icc, fun ξ _ ↦ ⟨-1, by norm_num, ?_⟩, fun a ha b hb hab ↦ ?_⟩
    · have hs : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1 : ℝ) ξ :=
        ((hasDerivAt_const ξ (1 : ℝ)).fun_sub (hasDerivAt_id' ξ)).congr_deriv (by ring)
      exact (hs.prodMk
        ((hasDerivAt_const ξ wy0).prodMk (hasDerivAt_const ξ (1 / 2 : ℝ)))).hasDerivWithinAt
    · simp only [saturationSpeed_def, γ₁, wf, wφ, ConservationLaw.deriv_cubicBuckleyLeverett]
      nlinarith [ha.1, hb.2]
  · rw [saturationSpeed_def]
    simp [wf, wUL, wφ, ConservationLaw.deriv_cubicBuckleyLeverett]
    norm_num
  · rw [saturationSpeed_def]
    simp [wf, wUA, wφ, ConservationLaw.deriv_cubicBuckleyLeverett]
    norm_num

private lemma w_coeffB {ξ : ℝ} (hξ : ξ ∈ Icc 0 1) :
    chemicalLiftCoeffB wφ wrw wro wrr wf (wPathS ξ) (WithLp.toLp 2 ![0, ξ]) (25 / 18) 1 =
      -(1 / 3 : ℝ) * ξ := by
  rw [chemicalLiftCoeffB_def, w_coeffG hξ]
  have hfy : fderiv ℝ (wf (wPathS ξ)) (WithLp.toLp 2 ![0, ξ]) = 0 := by
    change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      ConservationLaw.cubicBuckleyLeverett (wPathS ξ)) _ = 0
    simp
  rw [hfy, wrw_0, wro_0, wrr_0, w_fderiv_ρw1]
  simp only [fderiv_const_apply, zero_apply, mul_zero, zero_mul, add_zero, sub_zero,
    wrw, wro, carbWaterDensities_zero, carbOilDensities_zero, rhoJump_def,
    fluxBaseMap_def, wf, ConservationLaw.deriv_cubicBuckleyLeverett, ↓reduceIte, mul_one]
  have hy1 : (WithLp.toLp 2 ![0, ξ] : EuclideanSpace ℝ (Fin 2)).ofLp 1 = ξ := by simp
  rw [show (![0, ξ] : Fin 2 → ℝ) 1 =
      (WithLp.toLp 2 ![0, ξ] : EuclideanSpace ℝ (Fin 2)).ofLp 1 from rfl,
    hy1, wRateH_of_mem hξ, wRateG_of_mem hξ]
  by_cases hξ0 : ξ = 0
  · subst hξ0
    have hG0 : wGval (wPathS 0) = 0 := by
      simp [wGval, wPathS, ConservationLaw.cubicBuckleyLeverett_def]
      norm_num
    rw [show 6 * wPathS 0 * (1 - wPathS 0) -
        (ConservationLaw.cubicBuckleyLeverett (wPathS 0) - 25 / 18) / (wPathS 0 - 25 / 18) =
        wGval (wPathS 0) from rfl, hG0]
    norm_num
  · have hs_mem := wPathS_mem_Icc hξ
    have hG_ne : wGval (wPathS ξ) ≠ 0 := by
      have hs_lt : wPathS ξ < 5 / 6 := by
        change 5 / 6 - 1 / 6 * ξ ^ 2 < 5 / 6
        nlinarith [sq_pos_of_pos (lt_of_le_of_ne hξ.1 (Ne.symm hξ0))]
      intro h0
      have h1 := (eq_div_iff (s_sub_lam1_neg hs_mem).ne).1 (sub_eq_zero.1 h0)
      rw [ConservationLaw.cubicBuckleyLeverett_def] at h1
      have hq : 4 * wPathS ξ ^ 2 - 8 * wPathS ξ + 5 / 3 < 0 := by nlinarith [hs_mem.1, hs_mem.2]
      nlinarith [hs_lt, hq]
    have hrw1 : wρw1 (WithLp.toLp 2 ![0, ξ]) ≠ 0 := (Real.exp_pos _).ne'
    have hf1_ne : 1 - ConservationLaw.cubicBuckleyLeverett (wPathS ξ) ≠ 0 :=
      (one_sub_cubic_pos hs_mem).ne'
    have ha_ne : wAval (wPathS ξ) ≠ 0 :=
      div_ne_zero (mul_ne_zero (by norm_num) (s_sub_cubic_neg hs_mem).ne) (s_sub_lam1_neg hs_mem).ne
    rw [show 6 * wPathS ξ * (1 - wPathS ξ) -
        (ConservationLaw.cubicBuckleyLeverett (wPathS ξ) - 25 / 18) / (wPathS ξ - 25 / 18) =
        wGval (wPathS ξ) from rfl,
      show 25 / 18 * (wPathS ξ - ConservationLaw.cubicBuckleyLeverett (wPathS ξ)) /
        (wPathS ξ - 25 / 18) = wAval (wPathS ξ) from rfl]
    field_simp [hrw1, hG_ne, ha_ne, hf1_ne]
    ring

private lemma w_inv_eig_11 (y : EuclideanSpace ℝ (Fin 2)) (hy0 : y.ofLp 0 = 0) :
    (chemMatA wφ wrw wro y - (25 / 18 : ℝ) • chemMatB wφ wrw wro y) *ᵥ ![0, 1] = 0 := by
  refine carb_invariant_plane_eigenvector ?_ ?_
  · change elimGamma wrw wro y 1 1 = 0
    rw [elimGamma_def, wrw_1, wrw_0, w_fderiv_ρw2, w_fderiv_ρw1]
    simp [rhoJump_def, wrw, wro, wρw2, hy0]
  · change (chemMatA wφ wrw wro y - (25 / 18 : ℝ) • chemMatB wφ wrw wro y) 1 1 = 0
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, chemMatA_apply, chemMatB_apply,
      elimVarsigma_def, elimVartheta_def, elimGamma_def, elimVarrho_def]
    rw [show (1 : Fin 2).succ.castSucc = (2 : Fin 4) from rfl,
      show (Fin.last (2 + 1) : Fin 4) = 3 from rfl]
    have hnu2 : elimNu wrw wro y 2 = wρw1 y := by
      rw [elimNu_def]
      simp [wrw, wro, carbWaterDensities_zero, carbOilDensities_two,
        carbWaterDensities_two, carbOilDensities_zero]
    have hnu3 : elimNu wrw wro y 3 = wρw1 y * wρo4 y :=
      carb_elimNu_last_eq wρw1 wρw2 wρw3 (fun _ ↦ 1 / 4) wρo4 y
    rw [hnu2, hnu3, wrw_0, wrw_2, wrw_3, wro_0, wro_2, wro_3,
      w_fderiv_ρo4, w_fderiv_ρw3, w_fderiv_ρw1]
    simp only [rhoJump_def, wrw, wro, carbWaterDensities_zero, carbWaterDensities_two,
      carbWaterDensities_three, carbOilDensities_zero, carbOilDensities_two,
      carbOilDensities_three, fderiv_const_apply, zero_apply, ↓reduceIte, mul_one,
      sub_zero, zero_mul, zero_sub]
    norm_num [wφ]
    ring

private lemma w_chemMatA_11 (y : EuclideanSpace ℝ (Fin 2)) :
    chemMatA wφ wrw wro y 1 1 = -(25 / 2 : ℝ) * (wρw1 y) ^ 2 * wρo4 y := by
  rw [chemMatA_apply, elimVarsigma_def, elimVarrho_def, elimVarrho_def,
    show (1 : Fin 2).succ.castSucc = (2 : Fin 4) from rfl,
    show (Fin.last (2 + 1) : Fin 4) = 3 from rfl]
  have hnu2 : elimNu wrw wro y 2 = wρw1 y := by
    rw [elimNu_def]
    simp [wrw, wro, carbWaterDensities_zero, carbOilDensities_two,
      carbWaterDensities_two, carbOilDensities_zero]
  have hnu3 : elimNu wrw wro y 3 = wρw1 y * wρo4 y :=
    carb_elimNu_last_eq wρw1 wρw2 wρw3 (fun _ ↦ 1 / 4) wρo4 y
  rw [hnu2, hnu3, wro_0, wro_2, wro_3, w_fderiv_ρo4]
  simp only [rhoJump_def, wrw, wro, carbWaterDensities_zero, carbOilDensities_zero,
    fderiv_const_apply, zero_apply, ↓reduceIte, mul_one, zero_mul, sub_zero, zero_sub]
  norm_num [wφ]
  ring

private lemma w_chemMatB_ne_zero (y : EuclideanSpace ℝ (Fin 2)) (hy0 : y.ofLp 0 = 0) :
    chemMatB wφ wrw wro y ≠ 0 := by
  intro h
  have h11 : (chemMatA wφ wrw wro y - (25 / 18 : ℝ) • chemMatB wφ wrw wro y) 1 1 = 0 := by
    have := congrFun (w_inv_eig_11 y hy0) 1
    rw [mulVec, dotProduct, Fin.sum_univ_two] at this
    simpa using this
  have hB11 : chemMatB wφ wrw wro y 1 1 = 0 := congrFun (congrFun h 1) 1
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hB11, mul_zero, sub_zero,
    w_chemMatA_11] at h11
  have hne : -(25 / 2 : ℝ) * (wρw1 y) ^ 2 * wρo4 y ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Real.exp_pos _).ne'))
      (Real.exp_pos _).ne'
  exact hne h11

private lemma w_hw2 : IsElementaryWave wφ wrw wro wrr wf wΛ (.chemical 0) .rarefaction
    wUA wUB (5 / 6) (wuHat * 35 / 39) := by
  rw [isElementaryWave_chemical_rarefaction_iff]
  let γ₂ : ℝ → StateSpace 2 :=
    fun ξ ↦ (wPathS ξ, WithLp.toLp 2 ![0, ξ], (1 / 2) * Real.exp (wgFn ξ))
  let v₂ : ℝ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  have hγ₂_0 : γ₂ 0 = wUA := by
    refine Prod.ext (by simp [γ₂, wUA, wPathS]) (Prod.ext ?_ (by simp [γ₂, wUA, wgFn]))
    ext k; fin_cases k <;> simp [γ₂, wUA, wy0]
  have hγ₂_1 : γ₂ 1 = wUB := by
    refine Prod.ext (by simp [γ₂, wUB, wPathS]; norm_num)
      (Prod.ext ?_ (by simp [γ₂, wUB, wgFn, wuB, wuHat]))
    ext k; fin_cases k <;> simp [γ₂, wUB, wyB]
  have hdγ₂ (ξ : ℝ) : HasDerivAt γ₂ (-(1 / 3 : ℝ) * ξ, WithLp.toLp 2 ![0, 1],
      (1 / 2 : ℝ) * (wRateG ξ * Real.exp (wgFn ξ))) ξ := by
    have hs' : HasDerivAt wPathS (-(1 / 3 : ℝ) * ξ) ξ :=
      ((hasDerivAt_const ξ (5 / 6 : ℝ)).fun_sub
        ((hasDerivAt_pow 2 ξ).const_mul (1 / 6 : ℝ))).congr_deriv (by ring)
    have hy' : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 ![0, t]) (WithLp.toLp 2 ![0, 1]) ξ := by
      let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      have heq : (fun t : ℝ ↦ WithLp.toLp 2 ![0, t]) = fun t : ℝ ↦ t • e₁ := by
        ext t k; fin_cases k <;> simp [e₁]
      rw [heq]
      simpa [e₁] using (hasDerivAt_id' ξ).smul_const e₁
    have hu' : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.exp (wgFn t))
        ((1 / 2 : ℝ) * (wRateG ξ * Real.exp (wgFn ξ))) ξ := by
      simpa [mul_comm] using (w_hasDerivAt_gFn ξ).exp.const_mul (1 / 2 : ℝ)
    exact hs'.prodMk (hy'.prodMk hu')
  have hφ : wφ ≠ 0 := by norm_num [wφ]
  refine ⟨0, 1, γ₂, v₂, zero_lt_one, hγ₂_0, hγ₂_1, ?_, ?_, ?_⟩
  · rw [isChemicalRarefactionCurve_iff]
    refine ⟨ordConnected_Icc, fun ξ hξ ↦ ?_, fun ξ _ ↦ ?_, ?_⟩
    · refine ⟨(-(1 / 3 : ℝ) * ξ, WithLp.toLp 2 ![0, 1],
          (1 / 2 : ℝ) * (wRateG ξ * Real.exp (wgFn ξ))),
        (hdγ₂ ξ).hasDerivWithinAt, rfl, ?_⟩
      ext j; revert j
      rw [Fin.forall_fin_succ, Fin.forall_fin_succ']
      have hΛ0 : wΛ 0 (γ₂ ξ).1 (γ₂ ξ).2.1 = 25 / 18 := rfl
      have hslam : wPathS ξ ≠ 25 / 18 := sub_ne_zero.1 (s_sub_lam1_neg (wPathS_mem_Icc hξ)).ne
      have hu_ne : (γ₂ ξ).2.2 ≠ 0 := mul_ne_zero (by norm_num) (Real.exp_pos _).ne'
      refine ⟨?_, fun k ↦ ?_, ?_⟩
      · rw [stateVec_zero, hΛ0, rightLiftMatrix_chemicalSpeed_mulVec_zero wrw wro wrr wf
            (γ₂ ξ).2.1 hφ hu_ne hslam (v₂ ξ), Fin.sum_univ_two]
        simp only [v₂, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, mul_one]
        exact (w_coeffB hξ).symm
      · rw [Fin.succ_castSucc, stateVec_middle, rightLiftMatrix_mulVec, stateVec_middle]
      · rw [Fin.succ_last, stateVec_last, hΛ0,
          rightLiftMatrix_chemicalSpeed_mulVec_last wrw wro wrr wf (γ₂ ξ).2.1 (γ₂ ξ).2.2
            hφ hslam (v₂ ξ), Fin.sum_univ_two]
        simp only [v₂, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, mul_one]
        change (1 / 2 : ℝ) * (wRateG ξ * Real.exp (wgFn ξ)) = (1 / 2 : ℝ) * Real.exp (wgFn ξ) *
          chemicalLiftCoeffG wφ wrw wro wrr wf (wPathS ξ) (WithLp.toLp 2 ![0, ξ]) (25 / 18) 1
        rw [w_coeffG hξ]
        ring
    · rw [show wΛ 0 (γ₂ ξ).1 (γ₂ ξ).2.1 = 25 / 18 from rfl,
        chemPencil_eq_of_fderiv_eq_zero wφ wrw wro wf (γ₂ ξ).1 (wrr_fderiv_zero (γ₂ ξ).2.1)]
      exact w_inv_eig_11 (γ₂ ξ).2.1 (by simp [γ₂])
    · intro a ha b hb hab
      have hdiv_eq (t : ℝ) : (1 / 2 : ℝ) * Real.exp (wgFn t) / wφ = Real.exp (wgFn t) := by
        simp [wφ]; ring
      simp only [chemicalSpeed_def, γ₂, wΛ, Matrix.cons_val_zero, hdiv_eq]
      have hu_lt : Real.exp (wgFn a) < Real.exp (wgFn b) := by
        refine Real.exp_lt_exp.mpr ?_
        have hpos_int : 0 < ∫ η in a..b, wRateG η :=
          intervalIntegral.integral_pos hab continuous_wRateG.continuousOn
            (fun η _ ↦ (wRateG_pos η).le) ⟨a, left_mem_Icc.mpr hab.le, wRateG_pos a⟩
        have hdiff : wgFn b - wgFn a = ∫ η in a..b, wRateG η :=
          intervalIntegral.integral_interval_sub_left
            (continuous_wRateG.intervalIntegrable 0 b) (continuous_wRateG.intervalIntegrable 0 a)
        linarith
      have hf_lt : (wf (wPathS a) (WithLp.toLp 2 ![0, a]) - 25 / 18) / (wPathS a - 25 / 18) <
          (wf (wPathS b) (WithLp.toLp 2 ![0, b]) - 25 / 18) / (wPathS b - 25 / 18) := by
        refine strictAntiOn_lam1_factor (wPathS_mem_Icc hb) (wPathS_mem_Icc ha) ?_
        change 5 / 6 - 1 / 6 * b ^ 2 < 5 / 6 - 1 / 6 * a ^ 2
        nlinarith [ha.1, hb.2]
      have hf_pos :
          0 < (wf (wPathS a) (WithLp.toLp 2 ![0, a]) - 25 / 18) / (wPathS a - 25 / 18) := by
        have hs := wPathS_mem_Icc ha
        refine div_pos_of_neg_of_neg ?_ (s_sub_lam1_neg hs)
        dsimp only [wf]
        rw [ConservationLaw.cubicBuckleyLeverett_def]
        nlinarith [hs.1, hs.2]
      exact mul_lt_mul hu_lt hf_lt.le hf_pos (Real.exp_pos _).le
  · rw [chemicalSpeed_def, show wΛ 0 wUA.1 wUA.2.1 = 25 / 18 from rfl]
    dsimp only [wUA, wf, wφ]
    rw [ConservationLaw.cubicBuckleyLeverett_def]
    norm_num
  · rw [chemicalSpeed_def, show wΛ 0 wUB.1 wUB.2.1 = 25 / 18 from rfl]
    dsimp only [wUB, wf, wuB, wφ]
    rw [ConservationLaw.cubicBuckleyLeverett_def]
    ring

private lemma w_wuHat_gt1 : 1 < wuHat :=
  Real.one_lt_exp_iff.mpr (intervalIntegral.integral_pos zero_lt_one continuous_wRateG.continuousOn
    (fun η _ ↦ (wRateG_pos η).le) ⟨0, left_mem_Icc.mpr zero_le_one, wRateG_pos 0⟩)

private lemma w_hA_coinc : (wUA.1, wUA.2.1) ∈ coincidenceLocus wf (wΛ 0) := by
  rw [mem_coincidenceLocus_iff]
  refine ⟨⟨by norm_num [wUA], by norm_num [wUA]⟩, by norm_num [wUA, wΛ], ?_⟩
  rw [coincidenceResidual_def]
  dsimp only [wf, wUA, wΛ]
  rw [ConservationLaw.deriv_cubicBuckleyLeverett, ConservationLaw.cubicBuckleyLeverett_def]
  norm_num

private lemma w_coeffG_zero (y : EuclideanSpace ℝ (Fin 2)) :
    chemicalLiftCoeffG wφ wrw wro wrr wf (2 / 3) y 0 0 = 0 := by
  rw [chemicalLiftCoeffG_def, show Fin.last 3 = (3 : Fin 4) from rfl,
    elimVarrho_def, elimPi_def, wro_0, wro_3, wrr_0, wrr_3, w_fderiv_ρo4]
  simp

private lemma w_coeffB_zero (y : EuclideanSpace ℝ (Fin 2)) :
    chemicalLiftCoeffB wφ wrw wro wrr wf (2 / 3) y 0 0 = 0 := by
  have hfy : fderiv ℝ (wf (2 / 3)) y = 0 := by
    change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      ConservationLaw.cubicBuckleyLeverett (2 / 3)) y = 0
    simp
  rw [chemicalLiftCoeffB_def, w_coeffG_zero y, hfy, wrw_0, wro_0, wrr_0, w_fderiv_ρw1]
  simp

private def wγ3 (ξ : ℝ) : StateSpace 2 := (2 / 3, WithLp.toLp 2 ![ξ, 1], wuB)

private lemma w_γ3_contact_curve :
    wγ3 0 = wUB ∧ wγ3 (1 / 2) = wUC ∧
    (∀ ξ ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivWithinAt wγ3 (0, WithLp.toLp 2 ![1, 0], 0) (Icc 0 (1 / 2)) ξ ∧
      stateVec 0 (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)) 0 =
        rightLiftMatrix wφ wrw wro wrr wf (wγ3 ξ).1 (wγ3 ξ).2.1 (wγ3 ξ).2.2
          (chemicalSpeed wφ wf (wγ3 ξ).1 (wγ3 ξ).2.1 (wγ3 ξ).2.2
            (wΛ 1 (wγ3 ξ).1 (wγ3 ξ).2.1)) *ᵥ ![1, 0] ∧
      ((chemMatA wφ wrw wro (wγ3 ξ).2.1 + chemMatA1 wφ wrw wro wrr wf (wγ3 ξ).1 (wγ3 ξ).2.1) -
        wΛ 1 (wγ3 ξ).1 (wγ3 ξ).2.1 •
          (chemMatB wφ wrw wro (wγ3 ξ).2.1 +
            chemMatB1 wφ wrw wro wrr wf (wγ3 ξ).1 (wγ3 ξ).2.1)) *ᵥ ![1, 0] = 0 ∧
      chemicalSpeed wφ wf (wγ3 ξ).1 (wγ3 ξ).2.1 (wγ3 ξ).2.2 (wΛ 1 (wγ3 ξ).1 (wγ3 ξ).2.1) =
        wuHat * 10 / 9) := by
  refine ⟨?_, ?_, fun ξ _ ↦ ?_⟩
  · refine Prod.ext rfl (Prod.ext ?_ rfl)
    ext k; fin_cases k <;> simp [wγ3, wUB, wyB]
  · refine Prod.ext rfl (Prod.ext ?_ rfl)
    ext k; fin_cases k <;> simp [wγ3, wUC, wyC]
  · have hy' : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 ![t, 1]) (WithLp.toLp 2 ![1, 0]) ξ := by
      let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      have heq : (fun t : ℝ ↦ WithLp.toLp 2 ![t, 1]) = fun t : ℝ ↦ t • e₀ + e₁ := by
        ext t k; fin_cases k <;> simp [e₀, e₁]
      rw [heq]
      simpa [e₀] using ((hasDerivAt_id' ξ).smul_const e₀).add_const e₁
    have hd : HasDerivAt wγ3 (0, WithLp.toLp 2 ![1, 0], 0) ξ :=
      (hasDerivAt_const ξ (2 / 3 : ℝ)).prodMk (hy'.prodMk (hasDerivAt_const ξ wuB))
    have hφ : wφ ≠ 0 := by norm_num [wφ]
    have huB_ne : wuB ≠ 0 := mul_ne_zero (by norm_num) (Real.exp_pos _).ne'
    have hΛ1 : wΛ 1 (wγ3 ξ).1 (wγ3 ξ).2.1 = 0 := rfl
    have hslam : (wγ3 ξ).1 ≠ 0 := by norm_num [wγ3]
    refine ⟨hd.hasDerivWithinAt, ?_, ?_, ?_⟩
    · ext j; revert j
      rw [Fin.forall_fin_succ, Fin.forall_fin_succ']
      refine ⟨?_, fun k ↦ ?_, ?_⟩
      · rw [stateVec_zero, hΛ1,
          rightLiftMatrix_chemicalSpeed_mulVec_zero (φ := wφ) (s := (wγ3 ξ).1) (u := (wγ3 ξ).2.2)
            (Λ := (0 : ℝ)) wrw wro wrr wf (wγ3 ξ).2.1 hφ huB_ne hslam ![1, 0], Fin.sum_univ_two]
        simp [wγ3, w_coeffB_zero]
      · rw [Fin.succ_castSucc, stateVec_middle, rightLiftMatrix_mulVec, stateVec_middle]
      · rw [Fin.succ_last, stateVec_last, hΛ1,
          rightLiftMatrix_chemicalSpeed_mulVec_last (φ := wφ) (s := (wγ3 ξ).1) (Λ := (0 : ℝ))
            wrw wro wrr wf (wγ3 ξ).2.1 (wγ3 ξ).2.2 hφ hslam ![1, 0], Fin.sum_univ_two]
        simp [wγ3, w_coeffG_zero]
    · rw [hΛ1, chemPencil_eq_of_fderiv_eq_zero wφ wrw wro wf (wγ3 ξ).1
        (wrr_fderiv_zero (wγ3 ξ).2.1)]
      refine carb_transversal_zero_eigenvector ?_ ?_
      · change fderiv ℝ (fun z ↦ wro z 2) (wγ3 ξ).2.1 (EuclideanSpace.single 0 1) = 0
        rw [wro_2]; simp
      · change fderiv ℝ (fun z ↦ wro z 3) (wγ3 ξ).2.1 (EuclideanSpace.single 0 1) = 0
        rw [wro_3, w_fderiv_ρo4]; simp
    · rw [chemicalSpeed_def, hΛ1]
      dsimp only [wγ3, wf, wuB, wφ]
      rw [ConservationLaw.cubicBuckleyLeverett_def]
      ring

private lemma w_chemShock_BC :
    IsChemicalShock wφ wrw wro wrr wf wUB wUC (wuHat * 10 / 9) := by
  rw [isChemicalShock_iff]
  have hyCB : wyC ≠ wyB := fun h ↦ by
    have h0 : wyC.ofLp 0 = wyB.ofLp 0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num [wyC, wyB] at h0
  have hrh : RankineHugoniotEq wφ wrw wro wrr wf wUB.1 wUB.2.1 wUB.2.2 wUC.1 wUC.2.1 wUC.2.2
      (wuHat * 10 / 9) := by
    rw [rankineHugoniotEq_iff_accJump]
    have hyC1 : wyC.ofLp 1 = 1 := by simp [wyC]
    have hyB1 : wyB.ofLp 1 = 1 := by simp [wyB]
    have hf23 : ConservationLaw.cubicBuckleyLeverett (2 / 3) = 20 / 27 := by
      rw [ConservationLaw.cubicBuckleyLeverett_def]; norm_num
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, accJump_def, accumulationMap_mk, fluxBaseMap_def, wrw, wro, wrr,
        wUB, wUC, carbWaterDensities_zero, carbOilDensities_zero, carbRockAdsorption_zero,
        wρw1, wf, hyC1, hyB1, hf23, mul_zero, zero_mul, add_zero, sub_self]
    · simp only [Fin.mk_one, accJump_def, accumulationMap_mk, fluxBaseMap_def, wrw, wro, wrr,
        wUB, wUC, carbWaterDensities_one, carbOilDensities_one, carbRockAdsorption_one,
        wρw2, wyC, wyB, wf, wφ, wuB, hf23, mul_zero, zero_mul, add_zero]
      norm_num; ring
    · simp only [accJump_def, accumulationMap_mk, fluxBaseMap_def, wrw, wro, wrr, wUB, wUC,
        show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, carbWaterDensities_two,
        carbOilDensities_two, carbRockAdsorption_two, wρw3, wf, wφ, wuB, hyC1, hyB1, hf23]
      norm_num; ring
    · simp only [accJump_def, accumulationMap_mk, fluxBaseMap_def, wrw, wro, wrr, wUB, wUC,
        show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, carbWaterDensities_three,
        carbOilDensities_three, carbRockAdsorption_three, wρo4, wf, hyC1, hyB1, hf23,
        zero_mul, zero_add, sub_self, mul_zero]
  have huB_ne : wuB ≠ 0 := mul_ne_zero (by norm_num) (Real.exp_pos _).ne'
  refine ⟨hyCB, Or.inr (Or.inl huB_ne), ?_, hrh⟩
  rw [mem_hugoniotLocus_iff_exists_rankineHugoniotEq]
  exact ⟨wuHat * 10 / 9, wuB, wuB, Or.inr (Or.inl huB_ne), hrh⟩

private lemma w_hw3_shock : IsElementaryWave wφ wrw wro wrr wf wΛ (.chemical 1) .shock
    wUB wUC (wuHat * 10 / 9) (wuHat * 10 / 9) := by
  rw [isElementaryWave_chemical_shock_iff, isChemicalLaxShock_def]
  have huHat_pos : 0 < wuHat := zero_lt_one.trans w_wuHat_gt1
  refine ⟨rfl, w_chemShock_BC, ?_, ?_, Or.inr ⟨?_, ?_⟩, fun j hj ↦ ?_⟩
  · exact (w_γ3_contact_curve.2.2 (1 / 2) (by norm_num)).2.2.2.le
  · exact (w_γ3_contact_curve.2.2 0 (by norm_num)).2.2.2.ge
  · rw [saturationSpeed_def]
    dsimp only [wUB, wf, wuB, wφ]
    rw [ConservationLaw.deriv_cubicBuckleyLeverett]
    linarith [huHat_pos]
  · rw [saturationSpeed_def]
    dsimp only [wUC, wf, wuB, wφ]
    rw [ConservationLaw.deriv_cubicBuckleyLeverett]
    linarith [huHat_pos]
  · fin_cases j
    · left
      have hlam0_B : chemicalSpeed wφ wf wUB.1 wUB.2.1 wUB.2.2 (wΛ 0 wUB.1 wUB.2.1) =
          wuHat * 35 / 39 := by
        rw [chemicalSpeed_def]; dsimp only [wUB, wf, wΛ, wuB, wφ]
        rw [Matrix.cons_val_zero, ConservationLaw.cubicBuckleyLeverett_def]; ring
      have hlam0_C : chemicalSpeed wφ wf wUC.1 wUC.2.1 wUC.2.2 (wΛ 0 wUC.1 wUC.2.1) =
          wuHat * 35 / 39 := by
        rw [chemicalSpeed_def]; dsimp only [wUC, wf, wΛ, wuB, wφ]
        rw [Matrix.cons_val_zero, ConservationLaw.cubicBuckleyLeverett_def]; ring
      change chemicalSpeed wφ wf wUB.1 wUB.2.1 wUB.2.2 (wΛ 0 wUB.1 wUB.2.1) ≤ wuHat * 10 / 9 ∧
        chemicalSpeed wφ wf wUC.1 wUC.2.1 wUC.2.2 (wΛ 0 wUC.1 wUC.2.1) ≤ wuHat * 10 / 9
      rw [hlam0_B, hlam0_C]
      exact ⟨by linarith [huHat_pos], by linarith [huHat_pos]⟩
    · exact False.elim (hj rfl)

private lemma w_hw3_contact : IsElementaryWave wφ wrw wro wrr wf wΛ (.chemical 1) .contact
    wUB wUC (wuHat * 10 / 9) (wuHat * 10 / 9) := by
  rw [isElementaryWave_chemical_contact_iff]
  refine ⟨0, 1 / 2, wγ3, fun _ ↦ ![1, 0], by norm_num, ?_,
    w_γ3_contact_curve.1, w_γ3_contact_curve.2.1, ?_, rfl⟩
  · intro h
    have h0 : wUB.2.1.ofLp 0 = wUC.2.1.ofLp 0 :=
      congrFun (congrArg WithLp.ofLp (congrArg (fun x : StateSpace 2 ↦ x.2.1) h)) 0
    norm_num [wUB, wUC, wyB, wyC] at h0
  rw [isChemicalContactCurve_def]
  refine ⟨ordConnected_Icc, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · exact ⟨(0, WithLp.toLp 2 ![1, 0], 0), (w_γ3_contact_curve.2.2 ξ hξ).1, rfl,
      (w_γ3_contact_curve.2.2 ξ hξ).2.1⟩
  · exact (w_γ3_contact_curve.2.2 ξ hξ).2.2.1
  · exact (w_γ3_contact_curve.2.2 ξ hξ).2.2.2

private lemma w_pivots_ne_zero (y : EuclideanSpace ℝ (Fin 2)) :
    0 < wρw1 y ∧ 0 < (1 / 4 : ℝ) ∧ 0 < wρo4 y ∧
      rhoJump wrw wro y 0 ≠ 0 ∧ elimNu wrw wro y (Fin.last 3) ≠ 0 := by
  refine ⟨Real.exp_pos _, by norm_num, Real.exp_pos _, ?_, ?_⟩
  · rw [rhoJump_def, wrw, wro, carbWaterDensities_zero, carbOilDensities_zero, sub_zero]
    exact (Real.exp_pos _).ne'
  · dsimp only [wrw, wro]
    rw [carb_elimNu_last_eq wρw1 wρw2 wρw3 (fun _ ↦ 1 / 4) wρo4 y]
    exact mul_ne_zero (Real.exp_pos _).ne' (Real.exp_pos _).ne'

private lemma w_eig_01 (s : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (hy0 : y.ofLp 0 = 0) :
    ((chemMatA wφ wrw wro y + chemMatA1 wφ wrw wro wrr wf s y) -
      wΛ 0 s y • (chemMatB wφ wrw wro y + chemMatB1 wφ wrw wro wrr wf s y)) *ᵥ ![0, 1] = 0 := by
  rw [chemPencil_eq_of_fderiv_eq_zero wφ wrw wro wf s (wrr_fderiv_zero y)]
  exact w_inv_eig_11 y hy0

private lemma w_sat_shock {sL sR σ : ℝ} (y : EuclideanSpace ℝ (Fin 2)) (u : ℝ)
    (hs : sR ≠ sL) (hσ : u * (wf sR y - wf sL y) / (wφ * (sR - sL)) = σ)
    (hRL : saturationSpeed wφ wf sR y u ≤ σ) (hLL : σ ≤ saturationSpeed wφ wf sL y u)
    (hchem : ∀ j : Fin 2,
      (chemicalSpeed wφ wf sL y u (wΛ j sL y) ≤ σ ∧
        chemicalSpeed wφ wf sR y u (wΛ j sR y) ≤ σ) ∨
      (σ ≤ chemicalSpeed wφ wf sL y u (wΛ j sL y) ∧
        σ ≤ chemicalSpeed wφ wf sR y u (wΛ j sR y))) :
    IsElementaryWave wφ wrw wro wrr wf wΛ .saturation .shock (sL, y, u) (sR, y, u) σ σ := by
  rw [isElementaryWave_saturation_shock_iff, isSaturationLaxShock_def, isSaturationShock_iff]
  have hsat := rankineHugoniot_saturationBranch (φ := wφ) wrw wro wrr wf y u
    (by norm_num [wφ]) hs
  rw [hσ] at hsat
  exact ⟨rfl, ⟨by norm_num [wφ], rfl, rfl, hs, hsat⟩, hRL, hLL, hchem⟩

private lemma w_sat_shock_two_thirds_to_sixth (y : EuclideanSpace ℝ (Fin 2)) :
    IsElementaryWave wφ wrw wro wrr wf wΛ .saturation .shock
      (2 / 3, y, wuB) (1 / 6, y, wuB) (wuHat * 4 / 3) (wuHat * 4 / 3) := by
  have huHat_pos : 0 < wuHat := zero_lt_one.trans w_wuHat_gt1
  refine w_sat_shock y wuB (by norm_num) (by
    simp [wf, wφ, wuB, ConservationLaw.cubicBuckleyLeverett_def]; ring) ?_ ?_ ?_
  · rw [saturationSpeed_def]; dsimp only [wf, wuB, wφ]
    rw [ConservationLaw.deriv_cubicBuckleyLeverett]; linarith [huHat_pos]
  · rw [saturationSpeed_def]; dsimp only [wf, wuB, wφ]
    rw [ConservationLaw.deriv_cubicBuckleyLeverett]; linarith [huHat_pos]
  · rw [Fin.forall_fin_two]
    constructor
    · left
      simp only [chemicalSpeed_def, wf, wΛ, wuB, wφ, Matrix.cons_val_zero,
        ConservationLaw.cubicBuckleyLeverett_def]
      exact ⟨by linarith [huHat_pos], by linarith [huHat_pos]⟩
    · left
      simp only [chemicalSpeed_def, wf, wΛ, wuB, wφ, Matrix.cons_val_one, Matrix.cons_val_zero,
        ConservationLaw.cubicBuckleyLeverett_def]
      exact ⟨by linarith [huHat_pos], by linarith [huHat_pos]⟩

/-- Explicit concrete 4-component (`m = 2`, `Fin 4`) carbonated-water analytical Riemann–Goursat
witness at physical porosity `0 < φ < 1` (`φ = 1 / 2`), active rock adsorption, and compositional
S-shaped fractional flow `IsParamSShapedFlow f sStar`, exhibiting:
1. cross-plane composition shift from $y_1 = 0$ ($L, A, B$) to $y_1 = 1 / 2$ ($C, R$) with $A$ on
   `coincidenceLocus` ($\lambda_s(A) = \lambda_{\Lambda_1}(A)$) and genuine nondegenerate
   reduced chemical pencil equations;
2. coincidence of the transversal linearly degenerate $\Lambda_2 = 0$ contact curve $B \to C$
   (realized both as an exact constant-speed lifted characteristic integral curve $\gamma_3$ on
   $[0, 1 / 2]$ with reduced eigenvector $v_3 = (1, 0)$ annihilating the chemical pencil and lifting
   to `rightLiftMatrix *ᵥ ![1, 0]`, and as a coinciding Rankine–Hugoniot `IsChemicalShock` at speed
   $\sigma_3$), yielding the geometrically compatible 4-wave Riemann solution
   $L \xrightarrow{\mathcal{R}_s} A \xrightarrow{\mathcal{R}_{\Lambda_1}} B
   \xrightarrow{\mathcal{H}_{\Lambda_2}} C \xrightarrow{\mathcal{H}_s} R$;
3. characteristic Buckley–Leverett shock tangency $\sigma_4 = \lambda_s(C)$ strictly exceeding
   $\lambda_{\Lambda_2}(C) = \sigma_3$;
4. the open perturbed right-state family $R^* = (s^*, y_C, u_C)$ for all $s^* \in (0, 1 / 6)$
   forming strict $3$-Lax shocks $C \to R^*$ with $\lambda_{\Lambda_2}(C) < \sigma(C, R^*) <
   \lambda_s(C)$, $\lambda_s(R^*) < \sigma(C, R^*)$, and a compatible 4-wave `IsRiemannSolution`
   from $L$ to $R^*$. -/
theorem exists_carb_fourWave_riemann_witness :
    ∃ (φ : ℝ) (ρw1 ρw2 ρw3 ρo3 ρo4 ρr3 ρr4 : EuclideanSpace ℝ (Fin 2) → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (sStar : EuclideanSpace ℝ (Fin 2) → ℝ)
      (Λfam : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (U_L U_A U_B U_C U_R : StateSpace 2)
      (γ₃ : ℝ → StateSpace 2)
      (σ₁Min σ₁Max σ₂Min σ₂Max σ₃ σ₄ : ℝ),
      let rw := carbWaterDensities ρw1 ρw2 ρw3
      let ro := carbOilDensities ρo3 ρo4
      let rr := carbRockAdsorption ρr3 ρr4
      let steps :=
        [(.saturation, .rarefaction, U_A, σ₁Min, σ₁Max),
         (.chemical 0, .rarefaction, U_B, σ₂Min, σ₂Max),
         (.chemical 1, .shock, U_C, σ₃, σ₃),
         (.saturation, .shock, U_R, σ₄, σ₄)]
      0 < φ ∧ φ < 1 ∧ IsParamSShapedFlow f sStar ∧ (1 - φ) * rr U_L.2.1 2 ≠ 0 ∧
      U_L.1 ∈ Ioo 0 1 ∧ U_A.1 ∈ Ioo 0 1 ∧ U_B.1 ∈ Ioo 0 1 ∧
      U_C.1 ∈ Ioo 0 1 ∧ U_R.1 ∈ Ioo 0 1 ∧
      0 < U_L.2.2 ∧ 0 < U_A.2.2 ∧ 0 < U_B.2.2 ∧ 0 < U_C.2.2 ∧ 0 < U_R.2.2 ∧
      U_L ≠ U_A ∧ U_A ≠ U_B ∧ U_B ≠ U_C ∧ U_C ≠ U_R ∧
      σ₁Min < σ₁Max ∧ σ₂Min < σ₂Max ∧
      (∀ y, 0 < ρw1 y ∧ 0 < ρo3 y ∧ 0 < ρo4 y ∧
        rhoJump rw ro y 0 ≠ 0 ∧ elimNu rw ro y (Fin.last 3) ≠ 0) ∧
      chemMatB φ rw ro U_A.2.1 ≠ 0 ∧ chemMatB φ rw ro U_B.2.1 ≠ 0 ∧
      ((chemMatA φ rw ro U_A.2.1 + chemMatA1 φ rw ro rr f U_A.1 U_A.2.1) -
        Λfam 0 U_A.1 U_A.2.1 •
          (chemMatB φ rw ro U_A.2.1 + chemMatB1 φ rw ro rr f U_A.1 U_A.2.1)) *ᵥ ![0, 1] = 0 ∧
      ((chemMatA φ rw ro U_B.2.1 + chemMatA1 φ rw ro rr f U_B.1 U_B.2.1) -
        Λfam 0 U_B.1 U_B.2.1 •
          (chemMatB φ rw ro U_B.2.1 + chemMatB1 φ rw ro rr f U_B.1 U_B.2.1)) *ᵥ ![0, 1] = 0 ∧
      Λfam 0 U_A.1 U_A.2.1 ≠ Λfam 1 U_A.1 U_A.2.1 ∧
      U_L.2.1 0 = 0 ∧ U_A.2.1 0 = 0 ∧ U_B.2.1 0 = 0 ∧
      U_C.2.1 0 = 1 / 2 ∧ U_R.2.1 0 = 1 / 2 ∧
      (U_A.1, U_A.2.1) ∈ coincidenceLocus f (Λfam 0) ∧
      γ₃ 0 = U_B ∧ γ₃ (1 / 2) = U_C ∧
      (∀ ξ ∈ Icc (0 : ℝ) (1 / 2),
        HasDerivWithinAt γ₃ (0, WithLp.toLp 2 ![1, 0], 0) (Icc 0 (1 / 2)) ξ ∧
        stateVec 0 (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)) 0 =
          rightLiftMatrix φ rw ro rr f (γ₃ ξ).1 (γ₃ ξ).2.1 (γ₃ ξ).2.2
            (chemicalSpeed φ f (γ₃ ξ).1 (γ₃ ξ).2.1 (γ₃ ξ).2.2
              (Λfam 1 (γ₃ ξ).1 (γ₃ ξ).2.1)) *ᵥ ![1, 0] ∧
        ((chemMatA φ rw ro (γ₃ ξ).2.1 + chemMatA1 φ rw ro rr f (γ₃ ξ).1 (γ₃ ξ).2.1) -
          Λfam 1 (γ₃ ξ).1 (γ₃ ξ).2.1 •
            (chemMatB φ rw ro (γ₃ ξ).2.1 +
              chemMatB1 φ rw ro rr f (γ₃ ξ).1 (γ₃ ξ).2.1)) *ᵥ ![1, 0] = 0 ∧
        chemicalSpeed φ f (γ₃ ξ).1 (γ₃ ξ).2.1 (γ₃ ξ).2.2 (Λfam 1 (γ₃ ξ).1 (γ₃ ξ).2.1) = σ₃) ∧
      IsChemicalShock φ rw ro rr f U_B U_C σ₃ ∧
      IsRiemannSolution φ rw ro rr f Λfam U_L U_R steps ∧ steps.length = 4 ∧
      σ₄ = saturationSpeed φ f U_C.1 U_C.2.1 U_C.2.2 ∧
      chemicalSpeed φ f U_C.1 U_C.2.1 U_C.2.2 (Λfam 1 U_C.1 U_C.2.1) < σ₄ ∧
      (∀ s_star ∈ Ioo (0 : ℝ) (1 / 6),
        let R_star : StateSpace 2 := (s_star, U_C.2.1, U_C.2.2)
        let σ_star :=
          U_C.2.2 * (f R_star.1 U_C.2.1 - f U_C.1 U_C.2.1) / (φ * (R_star.1 - U_C.1))
        IsSaturationShock φ rw ro rr f U_C R_star σ_star ∧
        chemicalSpeed φ f U_C.1 U_C.2.1 U_C.2.2 (Λfam 1 U_C.1 U_C.2.1) < σ_star ∧
        saturationSpeed φ f R_star.1 R_star.2.1 R_star.2.2 < σ_star ∧
        σ_star < saturationSpeed φ f U_C.1 U_C.2.1 U_C.2.2 ∧
        IsRiemannSolution φ rw ro rr f Λfam U_L R_star
          [(.saturation, .rarefaction, U_A, σ₁Min, σ₁Max),
           (.chemical 0, .rarefaction, U_B, σ₂Min, σ₂Max),
           (.chemical 1, .shock, U_C, σ₃, σ₃),
           (.saturation, .shock, R_star, σ_star, σ_star)]) := by
  let U_R : StateSpace 2 := (1 / 6, wyC, wuB)
  have huHat_pos : 0 < wuHat := zero_lt_one.trans w_wuHat_gt1
  have huB_pos : 0 < wuB := by dsimp only [wuB, wuHat]; positivity
  have hw₄ : IsElementaryWave wφ wrw wro wrr wf wΛ .saturation .shock
      wUC U_R (wuHat * 4 / 3) (wuHat * 4 / 3) :=
    w_sat_shock_two_thirds_to_sixth wyC
  have hσ4_eq : wuHat * 4 / 3 = saturationSpeed wφ wf wUC.1 wUC.2.1 wUC.2.2 := by
    rw [saturationSpeed_def]
    dsimp only [wUC, wf, wuB, wφ]
    rw [ConservationLaw.deriv_cubicBuckleyLeverett]
    ring
  have hlam2_C : chemicalSpeed wφ wf wUC.1 wUC.2.1 wUC.2.2 (wΛ 1 wUC.1 wUC.2.1) =
      wuHat * 10 / 9 := by
    rw [chemicalSpeed_def, show wΛ 1 wUC.1 wUC.2.1 = 0 from rfl]
    dsimp only [wUC, wf, wuB, wφ]
    rw [ConservationLaw.cubicBuckleyLeverett_def]
    ring
  have hBC_ne : wUB ≠ wUC := fun h ↦ by
    have h0 : wUB.2.1.ofLp 0 = wUC.2.1.ofLp 0 :=
      congrFun (congrArg WithLp.ofLp (congrArg (fun x : StateSpace 2 ↦ x.2.1) h)) 0
    norm_num [wUB, wUC, wyB, wyC] at h0
  refine ⟨wφ, wρw1, wρw2, wρw3, fun _ ↦ 1 / 4, wρo4, fun _ ↦ 1 / 100, fun _ ↦ 1 / 50,
    wf, fun _ ↦ 1 / 2, wΛ, wUL, wUA, wUB, wUC, U_R, wγ3,
    27 / 50, 5 / 6, 5 / 6, wuHat * 35 / 39, wuHat * 10 / 9, wuHat * 4 / 3,
    by norm_num [wφ], by norm_num [wφ],
    (isParamSShapedFlow_iff ..).mpr fun _ ↦ ConservationLaw.isSShapedFlow_cubicBuckleyLeverett,
    by rw [carbRockAdsorption_two]; norm_num [wφ],
    ⟨by norm_num [wUL], by norm_num [wUL]⟩, ⟨by norm_num [wUA], by norm_num [wUA]⟩,
    ⟨by norm_num [wUB], by norm_num [wUB]⟩, ⟨by norm_num [wUC], by norm_num [wUC]⟩,
    ⟨by norm_num [U_R], by norm_num [U_R]⟩,
    by norm_num [wUL], by norm_num [wUA], huB_pos, huB_pos, huB_pos,
    fun h ↦ by have h1 := congrArg Prod.fst h; norm_num [wUL, wUA] at h1,
    fun h ↦ by have h1 := congrArg Prod.fst h; norm_num [wUA, wUB] at h1,
    hBC_ne,
    fun h ↦ by have h1 := congrArg Prod.fst h; norm_num [wUC, U_R] at h1,
    by norm_num, by linarith [w_wuHat_gt1], w_pivots_ne_zero,
    w_chemMatB_ne_zero wUA.2.1 (by simp [wUA, wy0]),
    w_chemMatB_ne_zero wUB.2.1 (by simp [wUB, wyB]),
    w_eig_01 wUA.1 wUA.2.1 (by simp [wUA, wy0]),
    w_eig_01 wUB.1 wUB.2.1 (by simp [wUB, wyB]),
    by norm_num [wΛ],
    by simp [wUL, wy0], by simp [wUA, wy0], by simp [wUB, wyB], by simp [wUC, wyC],
    by simp [U_R, wyC], w_hA_coinc, w_γ3_contact_curve.1, w_γ3_contact_curve.2.1,
    w_γ3_contact_curve.2.2, w_chemShock_BC,
    riemannSolution_fourWave_shock_of_compatible w_hw1 w_hw2 w_hw3_shock hw₄
      (by norm_num) le_rfl (by linarith [w_wuHat_gt1]) (by linarith [w_wuHat_gt1])
      (by linarith [w_wuHat_gt1]),
    rfl, hσ4_eq, by rw [hlam2_C]; linarith [huHat_pos], ?_⟩
  intro s_star hs_star R_star σ_star
  have hsC_eq : s_star ≠ wUC.1 := by norm_num [wUC]; linarith [hs_star.2]
  have hsat := rankineHugoniot_saturationBranch (φ := wφ) wrw wro wrr wf wyC wuB
    (by norm_num [wφ]) hsC_eq
  have hS : IsSaturationShock wφ wrw wro wrr wf wUC R_star σ_star :=
    (isSaturationShock_iff ..).mpr
      ⟨by norm_num [wφ], rfl, rfl, hsC_eq, by simpa only [R_star, wUC, σ_star] using hsat⟩
  obtain ⟨hsR_mem, h_char, _⟩ := characteristicShockPoint_cubicBuckleyLeverett_sixth
  have h3lax := strictLaxThreeShock_of_lt_characteristicShockPoint
    ConservationLaw.isSShapedFlow_cubicBuckleyLeverett hsR_mem hs_star
  rw [h_char] at h3lax
  have hσ_eq : σ_star = wuHat * ((ConservationLaw.cubicBuckleyLeverett (2 / 3) -
      ConservationLaw.cubicBuckleyLeverett s_star) / (2 / 3 - s_star)) := by
    dsimp only [σ_star, wf, R_star, wUC]
    rw [show wuB = wuHat * wφ by dsimp only [wuB, wφ]; ring, mul_assoc, mul_div_assoc,
      mul_div_mul_left _ _ (by norm_num [wφ])]
    congr 1
    rw [div_eq_div_iff (by linarith [hs_star.2]) (by linarith [hs_star.2])]
    ring
  have hσ_gt_lam0 : wuHat * 10 / 9 < σ_star := by
    have hsub : (10 / 9 : ℝ) * (2 / 3 - s_star) < ConservationLaw.cubicBuckleyLeverett (2 / 3) -
        ConservationLaw.cubicBuckleyLeverett s_star := by
      rw [ConservationLaw.cubicBuckleyLeverett_def, ConservationLaw.cubicBuckleyLeverett_def]
      have hpos : 0 < s_star * (30 - 81 * s_star + 54 * s_star ^ 2) / 27 :=
        div_pos (mul_pos hs_star.1 (by nlinarith [hs_star.1, hs_star.2])) (by norm_num)
      linarith
    rw [hσ_eq, show wuHat * 10 / 9 = wuHat * (10 / 9) by ring]
    exact mul_lt_mul_of_pos_left ((lt_div_iff₀ (by linarith [hs_star.2])).2 hsub) huHat_pos
  have hsat_eq (s : ℝ) : saturationSpeed wφ wf s wyC wuB =
      wuHat * deriv ConservationLaw.cubicBuckleyLeverett s := by
    rw [saturationSpeed_def]
    dsimp only [wf, wuB, wφ]
    ring
  have hR_lt : saturationSpeed wφ wf R_star.1 R_star.2.1 R_star.2.2 < σ_star := by
    change saturationSpeed wφ wf s_star wyC wuB < σ_star
    rw [hsat_eq, hσ_eq]
    exact mul_lt_mul_of_pos_left h3lax.1 huHat_pos
  have hL_gt : σ_star < saturationSpeed wφ wf wUC.1 wUC.2.1 wUC.2.2 := by
    change σ_star < saturationSpeed wφ wf (2 / 3) wyC wuB
    rw [hsat_eq, hσ_eq]
    exact mul_lt_mul_of_pos_left h3lax.2 huHat_pos
  have hw₄_star : IsElementaryWave wφ wrw wro wrr wf wΛ .saturation .shock
      wUC R_star σ_star σ_star := by
    rw [isElementaryWave_saturation_shock_iff, isSaturationLaxShock_def]
    refine ⟨rfl, hS, hR_lt.le, hL_gt.le, ?_⟩
    rw [Fin.forall_fin_two]
    constructor
    · left
      have hC0 : chemicalSpeed wφ wf wUC.1 wUC.2.1 wUC.2.2 (wΛ 0 wUC.1 wUC.2.1) =
          wuHat * 35 / 39 := by
        rw [chemicalSpeed_def]; dsimp only [wUC, wf, wΛ, wuB, wφ]
        rw [Matrix.cons_val_zero, ConservationLaw.cubicBuckleyLeverett_def]; ring
      have hR0_le : chemicalSpeed wφ wf R_star.1 R_star.2.1 R_star.2.2
          (wΛ 0 R_star.1 R_star.2.1) ≤ wuHat * 10 / 9 := by
        simp only [chemicalSpeed_def, R_star, wUC, wf, wΛ, wφ, Matrix.cons_val_zero,
          ConservationLaw.cubicBuckleyLeverett_def]
        have hdiv : (3 * s_star ^ 2 - 2 * s_star ^ 3 - 25 / 18) / (s_star - 25 / 18) ≤
            (10 / 9 : ℝ) := by
          rw [div_le_iff_of_neg (by linarith [hs_star.2])]
          have hsq : 0 ≤ (s_star - 5 / 24) ^ 2 := sq_nonneg _
          have hcub : 0 ≤ s_star ^ 2 * (1 / 3 - 2 * s_star) :=
            mul_nonneg (sq_nonneg _) (by linarith [hs_star.2])
          nlinarith
        have hmul : wuB / (1 / 2 : ℝ) *
            ((3 * s_star ^ 2 - 2 * s_star ^ 3 - 25 / 18) / (s_star - 25 / 18)) ≤
            wuHat * (10 / 9) := by
          rw [show wuB / (1 / 2 : ℝ) = wuHat by dsimp only [wuB]; ring]
          exact mul_le_mul_of_nonneg_left hdiv huHat_pos.le
        linarith
      exact ⟨by rw [hC0]; linarith [huHat_pos, hσ_gt_lam0], le_trans hR0_le hσ_gt_lam0.le⟩
    · left
      have hR1_le : chemicalSpeed wφ wf R_star.1 R_star.2.1 R_star.2.2
          (wΛ 1 R_star.1 R_star.2.1) ≤ wuHat * 1 / 2 := by
        simp only [chemicalSpeed_def, R_star, wUC, wf, wΛ, wφ, Matrix.cons_val_one,
          Matrix.cons_val_zero, ConservationLaw.cubicBuckleyLeverett_def, sub_zero]
        have hne0 : s_star ≠ 0 := hs_star.1.ne'
        have hfrac : (3 * s_star ^ 2 - 2 * s_star ^ 3) / s_star ≤ (1 / 2 : ℝ) := by
          rw [show (3 * s_star ^ 2 - 2 * s_star ^ 3) / s_star = 3 * s_star - 2 * s_star ^ 2 by
            field_simp [hne0]]
          nlinarith [hs_star.1, hs_star.2]
        rw [show wuB / (1 / 2 : ℝ) = wuHat by dsimp only [wuB]; ring]
        nlinarith [mul_le_mul_of_nonneg_left hfrac huHat_pos.le]
      exact ⟨by rw [hlam2_C]; exact hσ_gt_lam0.le,
        le_trans hR1_le (by linarith [huHat_pos, hσ_gt_lam0])⟩
  exact ⟨hS, by rwa [hlam2_C], hR_lt, hL_gt,
    riemannSolution_fourWave_shock_of_compatible w_hw1 w_hw2 w_hw3_shock hw₄_star
      (by norm_num) le_rfl (by linarith [w_wuHat_gt1]) (by linarith [w_wuHat_gt1])
      hσ_gt_lam0.le⟩

/-- Non-degenerate analytical 4-component (`m = 2`, `Fin 4`) carbonated-water Riemann–Goursat
witness assembling the constant-speed linearly degenerate contact wave `B → C` (`U_B ≠ U_C`,
`WaveKind.contact`, `IsChemicalContactCurve`) via `riemannSolution_fourWave_contact_of_compatible`.
-/
theorem exists_carb_fourWave_contact_riemann_witness :
    ∃ (φ : ℝ) (ρw1 ρw2 ρw3 ρo3 ρo4 ρr3 ρr4 : EuclideanSpace ℝ (Fin 2) → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (sStar : EuclideanSpace ℝ (Fin 2) → ℝ)
      (Λfam : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (U_L U_A U_B U_C U_R : StateSpace 2)
      (σ₁Min σ₁Max σ₂Min σ₂Max σ₃ σ₄ : ℝ),
      let rw := carbWaterDensities ρw1 ρw2 ρw3
      let ro := carbOilDensities ρo3 ρo4
      let rr := carbRockAdsorption ρr3 ρr4
      0 < φ ∧ φ < 1 ∧ IsParamSShapedFlow f sStar ∧ (1 - φ) * rr U_L.2.1 2 ≠ 0 ∧
      U_L.1 ∈ Ioo 0 1 ∧ U_A.1 ∈ Ioo 0 1 ∧ U_B.1 ∈ Ioo 0 1 ∧
      U_C.1 ∈ Ioo 0 1 ∧ U_R.1 ∈ Ioo 0 1 ∧
      0 < U_L.2.2 ∧ 0 < U_A.2.2 ∧ 0 < U_B.2.2 ∧ 0 < U_C.2.2 ∧ 0 < U_R.2.2 ∧
      U_L ≠ U_A ∧ U_A ≠ U_B ∧ U_B ≠ U_C ∧ U_C ≠ U_R ∧
      σ₁Min < σ₁Max ∧ σ₂Min < σ₂Max ∧
      (U_A.1, U_A.2.1) ∈ coincidenceLocus f (Λfam 0) ∧
      Λfam 0 U_A.1 U_A.2.1 ≠ Λfam 1 U_A.1 U_A.2.1 ∧
      IsElementaryWave φ rw ro rr f Λfam (.chemical 1) .contact U_B U_C σ₃ σ₃ ∧
      chemMatB φ rw ro U_A.2.1 ≠ 0 ∧ chemMatB φ rw ro U_B.2.1 ≠ 0 ∧
      ((chemMatA φ rw ro U_A.2.1 + chemMatA1 φ rw ro rr f U_A.1 U_A.2.1) -
        Λfam 0 U_A.1 U_A.2.1 •
          (chemMatB φ rw ro U_A.2.1 + chemMatB1 φ rw ro rr f U_A.1 U_A.2.1)) *ᵥ ![0, 1] = 0 ∧
      (∀ y, 0 < ρw1 y ∧ 0 < ρo3 y ∧ 0 < ρo4 y ∧
        rhoJump rw ro y 0 ≠ 0 ∧ elimNu rw ro y (Fin.last 3) ≠ 0) ∧
      ((chemMatA φ rw ro U_B.2.1 + chemMatA1 φ rw ro rr f U_B.1 U_B.2.1) -
        Λfam 0 U_B.1 U_B.2.1 •
          (chemMatB φ rw ro U_B.2.1 + chemMatB1 φ rw ro rr f U_B.1 U_B.2.1)) *ᵥ ![0, 1] = 0 ∧
      IsRiemannSolution φ rw ro rr f Λfam U_L U_R
        [(.saturation, .rarefaction, U_A, σ₁Min, σ₁Max),
         (.chemical 0, .rarefaction, U_B, σ₂Min, σ₂Max),
         (.chemical 1, .contact, U_C, σ₃, σ₃),
         (.saturation, .shock, U_R, σ₄, σ₄)] := by
  let U_R : StateSpace 2 := (1 / 6, wyC, wuB)
  have huB_pos : 0 < wuB := by dsimp only [wuB, wuHat]; positivity
  have hw₄ : IsElementaryWave wφ wrw wro wrr wf wΛ .saturation .shock
      wUC U_R (wuHat * 4 / 3) (wuHat * 4 / 3) :=
    w_sat_shock_two_thirds_to_sixth wyC
  have hBC_ne : wUB ≠ wUC := fun h ↦ by
    have h0 : wUB.2.1.ofLp 0 = wUC.2.1.ofLp 0 :=
      congrFun (congrArg WithLp.ofLp (congrArg (fun x : StateSpace 2 ↦ x.2.1) h)) 0
    norm_num [wUB, wUC, wyB, wyC] at h0
  exact ⟨wφ, wρw1, wρw2, wρw3, fun _ ↦ 1 / 4, wρo4, fun _ ↦ 1 / 100, fun _ ↦ 1 / 50,
    wf, fun _ ↦ 1 / 2, wΛ, wUL, wUA, wUB, wUC, U_R,
    27 / 50, 5 / 6, 5 / 6, wuHat * 35 / 39, wuHat * 10 / 9, wuHat * 4 / 3,
    by norm_num [wφ], by norm_num [wφ],
    (isParamSShapedFlow_iff ..).mpr fun _ ↦ ConservationLaw.isSShapedFlow_cubicBuckleyLeverett,
    by rw [carbRockAdsorption_two]; norm_num [wφ],
    ⟨by norm_num [wUL], by norm_num [wUL]⟩, ⟨by norm_num [wUA], by norm_num [wUA]⟩,
    ⟨by norm_num [wUB], by norm_num [wUB]⟩, ⟨by norm_num [wUC], by norm_num [wUC]⟩,
    ⟨by norm_num [U_R], by norm_num [U_R]⟩,
    by norm_num [wUL], by norm_num [wUA], huB_pos, huB_pos, huB_pos,
    fun h ↦ by have h1 := congrArg Prod.fst h; norm_num [wUL, wUA] at h1,
    fun h ↦ by have h1 := congrArg Prod.fst h; norm_num [wUA, wUB] at h1,
    hBC_ne,
    fun h ↦ by have h1 := congrArg Prod.fst h; norm_num [wUC, U_R] at h1,
    by norm_num, by linarith [w_wuHat_gt1], w_hA_coinc, by norm_num [wΛ],
    w_hw3_contact,
    w_chemMatB_ne_zero wUA.2.1 (by simp [wUA, wy0]),
    w_chemMatB_ne_zero wUB.2.1 (by simp [wUB, wyB]),
    w_eig_01 wUA.1 wUA.2.1 (by simp [wUA, wy0]),
    w_pivots_ne_zero,
    w_eig_01 wUB.1 wUB.2.1 (by simp [wUB, wyB]),
    riemannSolution_fourWave_contact_of_compatible w_hw1 w_hw2 w_hw3_contact hw₄
      (by norm_num) le_rfl (by linarith [w_wuHat_gt1]) (by linarith [w_wuHat_gt1])
      (by linarith [w_wuHat_gt1])⟩

/-- Explicit concrete 4-component (`m = 2`, `Fin 4`) carbonated-water analytical 3-wave same-plane
Riemann–Goursat witness (`L →[R_s] A →[R_{Λ₁}] B →[H_s] R`) at physical porosity `0 < φ < 1`,
active rock adsorption, and `IsParamSShapedFlow f sStar`, staying inside the invariant composition
plane `y₁ = 0` with `A` on `coincidenceLocus`, nondegenerate reduced chemical pencil equations, and
characteristic Buckley–Leverett shock tangency `σ₃ = saturationSpeed φ f U_B.1 U_B.2.1 U_B.2.2`. -/
theorem exists_carb_threeWave_riemann_witness :
    ∃ (φ : ℝ) (ρw1 ρw2 ρw3 ρo3 ρo4 ρr3 ρr4 : EuclideanSpace ℝ (Fin 2) → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (sStar : EuclideanSpace ℝ (Fin 2) → ℝ)
      (Λfam : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (U_L U_A U_B U_R : StateSpace 2)
      (σ₁Min σ₁Max σ₂Min σ₂Max σ₃ : ℝ),
      let rw := carbWaterDensities ρw1 ρw2 ρw3
      let ro := carbOilDensities ρo3 ρo4
      let rr := carbRockAdsorption ρr3 ρr4
      let steps :=
        [(.saturation, .rarefaction, U_A, σ₁Min, σ₁Max),
         (.chemical 0, .rarefaction, U_B, σ₂Min, σ₂Max),
         (.saturation, .shock, U_R, σ₃, σ₃)]
      0 < φ ∧ φ < 1 ∧ IsParamSShapedFlow f sStar ∧ (1 - φ) * rr U_L.2.1 2 ≠ 0 ∧
      U_L.1 ∈ Ioo 0 1 ∧ U_A.1 ∈ Ioo 0 1 ∧ U_B.1 ∈ Ioo 0 1 ∧ U_R.1 ∈ Ioo 0 1 ∧
      0 < U_L.2.2 ∧ 0 < U_A.2.2 ∧ 0 < U_B.2.2 ∧ 0 < U_R.2.2 ∧
      U_L ≠ U_A ∧ U_A ≠ U_B ∧ U_B ≠ U_R ∧
      σ₁Min < σ₁Max ∧ σ₂Min < σ₂Max ∧
      U_L.2.1 0 = 0 ∧ U_A.2.1 0 = 0 ∧ U_B.2.1 0 = 0 ∧ U_R.2.1 0 = 0 ∧
      chemMatB φ rw ro U_A.2.1 ≠ 0 ∧ chemMatB φ rw ro U_B.2.1 ≠ 0 ∧
      ((chemMatA φ rw ro U_A.2.1 + chemMatA1 φ rw ro rr f U_A.1 U_A.2.1) -
        Λfam 0 U_A.1 U_A.2.1 •
          (chemMatB φ rw ro U_A.2.1 + chemMatB1 φ rw ro rr f U_A.1 U_A.2.1)) *ᵥ ![0, 1] = 0 ∧
      (U_A.1, U_A.2.1) ∈ coincidenceLocus f (Λfam 0) ∧
      ((chemMatA φ rw ro U_B.2.1 + chemMatA1 φ rw ro rr f U_B.1 U_B.2.1) -
        Λfam 0 U_B.1 U_B.2.1 •
          (chemMatB φ rw ro U_B.2.1 + chemMatB1 φ rw ro rr f U_B.1 U_B.2.1)) *ᵥ ![0, 1] = 0 ∧
      (∀ y, 0 < ρw1 y ∧ 0 < ρo3 y ∧ 0 < ρo4 y ∧
        rhoJump rw ro y 0 ≠ 0 ∧ elimNu rw ro y (Fin.last 3) ≠ 0) ∧
      Λfam 0 U_A.1 U_A.2.1 ≠ Λfam 1 U_A.1 U_A.2.1 ∧
      σ₃ = saturationSpeed φ f U_B.1 U_B.2.1 U_B.2.2 ∧
      IsRiemannSolution φ rw ro rr f Λfam U_L U_R steps ∧ steps.length = 3 := by
  have huB_pos : 0 < wuB := by dsimp only [wuB, wuHat]; positivity
  have hw₃ : IsElementaryWave wφ wrw wro wrr wf wΛ .saturation .shock
      wUB wUR3 (wuHat * 4 / 3) (wuHat * 4 / 3) :=
    w_sat_shock_two_thirds_to_sixth wyB
  have hσ3_eq : wuHat * 4 / 3 = saturationSpeed wφ wf wUB.1 wUB.2.1 wUB.2.2 := by
    rw [saturationSpeed_def]
    dsimp only [wUB, wf, wuB, wφ]
    rw [ConservationLaw.deriv_cubicBuckleyLeverett]
    ring
  exact ⟨wφ, wρw1, wρw2, wρw3, fun _ ↦ 1 / 4, wρo4, fun _ ↦ 1 / 100, fun _ ↦ 1 / 50,
    wf, fun _ ↦ 1 / 2, wΛ, wUL, wUA, wUB, wUR3,
    27 / 50, 5 / 6, 5 / 6, wuHat * 35 / 39, wuHat * 4 / 3,
    by norm_num [wφ], by norm_num [wφ],
    (isParamSShapedFlow_iff ..).mpr fun _ ↦ ConservationLaw.isSShapedFlow_cubicBuckleyLeverett,
    by rw [carbRockAdsorption_two]; norm_num [wφ],
    ⟨by norm_num [wUL], by norm_num [wUL]⟩, ⟨by norm_num [wUA], by norm_num [wUA]⟩,
    ⟨by norm_num [wUB], by norm_num [wUB]⟩, ⟨by norm_num [wUR3], by norm_num [wUR3]⟩,
    by norm_num [wUL], by norm_num [wUA], huB_pos, huB_pos,
    fun h ↦ by have h1 := congrArg Prod.fst h; norm_num [wUL, wUA] at h1,
    fun h ↦ by have h1 := congrArg Prod.fst h; norm_num [wUA, wUB] at h1,
    fun h ↦ by have h1 := congrArg Prod.fst h; norm_num [wUB, wUR3] at h1,
    by norm_num, by linarith [w_wuHat_gt1],
    by simp [wUL, wy0], by simp [wUA, wy0], by simp [wUB, wyB], by simp [wUR3, wyB],
    w_chemMatB_ne_zero wUA.2.1 (by simp [wUA, wy0]),
    w_chemMatB_ne_zero wUB.2.1 (by simp [wUB, wyB]),
    w_eig_01 wUA.1 wUA.2.1 (by simp [wUA, wy0]),
    w_hA_coinc,
    w_eig_01 wUB.1 wUB.2.1 (by simp [wUB, wyB]),
    w_pivots_ne_zero,
    by norm_num [wΛ],
    hσ3_eq,
    riemannSolution_threeWave_of_compatible w_hw1 w_hw2 hw₃
      (by norm_num) le_rfl (by linarith [w_wuHat_gt1]) (by linarith [w_wuHat_gt1]), rfl⟩

/-- Negative non-tautology witness: reversing the shock speed order (`σ₂ < σ₁`) between two
genuine Lax-admissible Rankine–Hugoniot Buckley–Leverett saturation shocks (`U_L → U_M` followed by
`U_M → U_R`) at physical porosity `0 < φ < 1` and S-shaped fractional flow
`IsParamSShapedFlow f sStar` violates `IsRiemannSolution`. -/
theorem exists_not_isRiemannSolution_speed_reversal :
    ∃ (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (sStar : EuclideanSpace ℝ (Fin 2) → ℝ)
      (Λfam : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (U_L U_M U_R : StateSpace 2) (σ₁ σ₂ : ℝ)
      (steps : List (WaveFamily 2 × WaveKind × StateSpace 2 × ℝ × ℝ)),
      0 < φ ∧ φ < 1 ∧ IsParamSShapedFlow f sStar ∧ σ₂ < σ₁ ∧
      steps = [(.saturation, .shock, U_M, σ₁, σ₁), (.saturation, .shock, U_R, σ₂, σ₂)] ∧
      IsElementaryWave φ rw ro rr f Λfam .saturation .shock U_L U_M σ₁ σ₁ ∧
      IsElementaryWave φ rw ro rr f Λfam .saturation .shock U_M U_R σ₂ σ₂ ∧
      ¬ IsRiemannSolution φ rw ro rr f Λfam U_L U_R steps := by
  let U_L : StateSpace 2 := (1 / 2, wy0, 1 / 2)
  let U_M : StateSpace 2 := (3 / 4, wy0, 1 / 2)
  let U_R : StateSpace 2 := (1, wy0, 1 / 2)
  have hw₁ :
      IsElementaryWave wφ wrw wro wrr wf wΛ .saturation .shock U_L U_M (11 / 8) (11 / 8) := by
    refine w_sat_shock wy0 (1 / 2) (by norm_num) (by
      simp [wf, wφ, ConservationLaw.cubicBuckleyLeverett_def]; norm_num) ?_ ?_ ?_
    · rw [saturationSpeed_def]; dsimp only [wf, wφ]
      rw [ConservationLaw.deriv_cubicBuckleyLeverett]; norm_num
    · rw [saturationSpeed_def]; dsimp only [wf, wφ]
      rw [ConservationLaw.deriv_cubicBuckleyLeverett]; norm_num
    · rw [Fin.forall_fin_two]
      constructor
      · left
        simp only [chemicalSpeed_def, wf, wΛ, wφ, Matrix.cons_val_zero,
          ConservationLaw.cubicBuckleyLeverett_def]
        norm_num
      · left
        simp only [chemicalSpeed_def, wf, wΛ, wφ, Matrix.cons_val_one,
          ConservationLaw.cubicBuckleyLeverett_def]
        norm_num
  have hw₂ :
      IsElementaryWave wφ wrw wro wrr wf wΛ .saturation .shock U_M U_R (5 / 8) (5 / 8) := by
    refine w_sat_shock wy0 (1 / 2) (by norm_num) (by
      simp [wf, wφ, ConservationLaw.cubicBuckleyLeverett_def]; norm_num) ?_ ?_ ?_
    · rw [saturationSpeed_def]; dsimp only [wf, wφ]
      rw [ConservationLaw.deriv_cubicBuckleyLeverett]; norm_num
    · rw [saturationSpeed_def]; dsimp only [wf, wφ]
      rw [ConservationLaw.deriv_cubicBuckleyLeverett]; norm_num
    · rw [Fin.forall_fin_two]
      constructor
      · right
        simp only [chemicalSpeed_def, wf, wΛ, wφ, Matrix.cons_val_zero,
          ConservationLaw.cubicBuckleyLeverett_def]
        norm_num
      · right
        simp only [chemicalSpeed_def, wf, wΛ, wφ, Matrix.cons_val_one,
          ConservationLaw.cubicBuckleyLeverett_def]
        norm_num
  exact ⟨wφ, wrw, wro, wrr, wf, fun _ ↦ 1 / 2, wΛ, U_L, U_M, U_R, 11 / 8, 5 / 8,
    [(.saturation, .shock, U_M, 11 / 8, 11 / 8), (.saturation, .shock, U_R, 5 / 8, 5 / 8)],
    by norm_num [wφ], by norm_num [wφ],
    (isParamSShapedFlow_iff ..).mpr fun _ ↦ ConservationLaw.isSShapedFlow_cubicBuckleyLeverett,
    by norm_num, rfl, hw₁, hw₂, not_riemannSolution_speed_drop (by norm_num)⟩

end CarbonatedWaterWitnesses

end Papers.arxiv_2207_05625
