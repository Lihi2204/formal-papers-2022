module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, G. El Guermai, L. Maniar, W.
   Zouhair, "Identification of source terms in wave equation with dynamic boundary conditions",
   arXiv:2201.00580, https://arxiv.org/abs/2201.00580, DOI: https://doi.org/10.1002/mma.8556.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2201_00580.CostAdjoint

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fréchet Gradient Formula and Lipschitz Continuity of the Cost Gradient

Establishes Proposition `prop3.3` (Fréchet differentiability of `\mathcal{J}` and
`\mathcal{J}_\varepsilon`, with Riesz gradient `gradJ` given by the backward adjoint trace-bulk
trajectory `adjointControl` solving `\eqref{eq3.6}`) and Lemma `2lem2.8` (global Lipschitz
continuity of `\mathcal{J}'` with explicit constant `L_T = [3 T^4 (l + ((l + 2)/l) T^2)]^{1/2}`
from `\eqref{lip}`).

## Main declarations

* `Papers.arxiv_2201_00580.gradJ`, `Papers.arxiv_2201_00580.gradJEps`: Riesz gradients of
  `\mathcal{J}` and `\mathcal{J}_\varepsilon` in `\mathbb{L}^2_T`.
* `Papers.arxiv_2201_00580.hasGradientAt_costJ`,
  `Papers.arxiv_2201_00580.hasGradientAt_costJEps`: Proposition `prop3.3`.
* `Papers.arxiv_2201_00580.lipConst`: explicit Lipschitz constant `L_T` from `\eqref{lip}`.
* `Papers.arxiv_2201_00580.norm_gradJ_add_sub_le`,
  `Papers.arxiv_2201_00580.hasLipschitzGrad_costJ`: Lemma `2lem2.8`.

## Source correspondence

* `Identification_wave_arxiv_v1.tex` (`sec3`, L334–L446):
  Proposition `prop3.3` and Lemma `2lem2.8` (`\eqref{lip}`, `\eqref{equ3.23}`–`\eqref{equ3.30}`).

## Formalization Notes

* The formal integrations along adjoint trajectories are justified rigorously on the energy phase
  space via mild-solution time derivatives, conservation along the wave group, and the Sobolev
  interval FTC.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2201_00580

open TauCeti TauCeti.Semigroups SemigroupTheory PaperLib.Optimization.FirstOrder

/-! ### 1. Proposition `prop3.3`: Fréchet differentiability and gradient formula -/

/-- Riesz gradient `\mathcal{J}'(\mathcal{W}) = (\varphi(t, x, \mathcal{W}), \varphi(t, 0,
\mathcal{W})) \in \mathbb{L}^2_T` given by the adjoint state `\eqref{eq3.6}`. -/
def gradJ {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (W : L2TSpace T l) : L2TSpace T l :=
  adjointControl hT hl Y₀ YTd W

theorem gradJ_def {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (W : L2TSpace T l) :
    gradJ hT hl Y₀ YTd W = adjointControl hT hl Y₀ YTd W := by rw [gradJ]

@[simp]
theorem gradJ_eq_adjointControl {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W : L2TSpace T l) :
    gradJ hT hl Y₀ YTd W = adjointControl hT hl Y₀ YTd W := by rw [gradJ]

/-- Riesz gradient `\mathcal{J}_\varepsilon'(\mathcal{W}) = \mathcal{J}'(\mathcal{W}) +
\varepsilon \mathcal{W}` of the Tikhonov functional. -/
def gradJEps {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l) (ε : ℝ)
    (W : L2TSpace T l) : L2TSpace T l :=
  gradJ hT hl Y₀ YTd W + ε • W

theorem gradJEps_def {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (ε : ℝ) (W : L2TSpace T l) :
    gradJEps hT hl Y₀ YTd ε W = gradJ hT hl Y₀ YTd W + ε • W := by rw [gradJEps]

/-- **Proposition `prop3.3` (Fréchet derivative)**: `\mathcal{J}` is Fréchet differentiable at
every `W ∈ \mathbb{L}^2_T` with derivative `⟪gradJ W, ·⟫`. -/
theorem hasFDerivAt_costJ {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W : L2TSpace T l) :
    HasFDerivAt (costJ T hl Y₀ YTd) (innerSL ℝ (gradJ hT hl Y₀ YTd W)) W := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  let C : ℝ := (3 / 2 : ℝ) * T ^ 3
  have hC : 0 ≤ C := by positivity
  refine ⟨c / (C + 1), by positivity, fun δW hδW ↦ ?_⟩
  rw [dist_zero_right] at hδW
  have hid := costJ_add_sub_eq_inner_adjoint hT hl Y₀ YTd W δW
  have hdiff : costJ T hl Y₀ YTd (W + δW) - costJ T hl Y₀ YTd W -
      (innerSL ℝ (gradJ hT hl Y₀ YTd W)) δW = (1 / 2 : ℝ) * ‖psiLin hT hl δW‖ ^ 2 := by
    rw [innerSL_apply_apply, gradJ_eq_adjointControl, hid]
    ring
  rw [hdiff, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hbd : (1 / 2 : ℝ) * ‖psiLin hT hl δW‖ ^ 2 ≤ C * ‖δW‖ ^ 2 := by
    have hpsi := norm_psiLin_sq_le hT hl δW
    dsimp only [C]
    linarith
  calc (1 / 2 : ℝ) * ‖psiLin hT hl δW‖ ^ 2
      ≤ C * ‖δW‖ ^ 2 := hbd
    _ = (C * ‖δW‖) * ‖δW‖ := by ring
    _ ≤ (C * (c / (C + 1))) * ‖δW‖ := by gcongr
    _ ≤ c * ‖δW‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hC1 : 0 < C + 1 := by positivity
        rw [mul_div_assoc', div_le_iff₀ hC1]
        nlinarith [hc.le]

/-- **Proposition `prop3.3` (gradient formula)**: `\mathcal{J}'(W) = gradJ W` for every
`W ∈ \mathbb{L}^2_T`. -/
theorem hasGradientAt_costJ {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W : L2TSpace T l) :
    HasGradientAt (costJ T hl Y₀ YTd) (gradJ hT hl Y₀ YTd W) W :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_costJ hT hl Y₀ YTd W)

/-- Fréchet derivative of the Tikhonov functional `\mathcal{J}_\varepsilon`. -/
theorem hasFDerivAt_costJEps {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (ε : ℝ) (W : L2TSpace T l) :
    HasFDerivAt (costJEps T hl Y₀ YTd ε)
      (innerSL ℝ (gradJEps hT hl Y₀ YTd ε W)) W := by
  have h1 := hasFDerivAt_costJ hT hl Y₀ YTd W
  have h2 : HasFDerivAt (fun x : L2TSpace T l ↦ (ε / 2) * ‖x‖ ^ 2) (innerSL ℝ (ε • W)) W := by
    have hs := ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt W).const_mul ε)
    have hfun : (fun x : L2TSpace T l ↦ ε * (‖x‖ ^ 2 / 2)) =
        fun x ↦ (ε / 2) * ‖x‖ ^ 2 := by
      ext x; ring
    have hd : ε • innerSL ℝ (id W) = innerSL ℝ (ε • W) := by
      ext v
      simp only [smul_apply, id_eq, innerSL_apply_apply, smul_eq_mul,
        inner_smul_left, RCLike.conj_to_real]
    rw [hfun, hd] at hs
    exact hs
  have heq : costJEps T hl Y₀ YTd ε = fun x ↦ costJ T hl Y₀ YTd x + (ε / 2) * ‖x‖ ^ 2 :=
    funext (costJEps_def T hl Y₀ YTd ε)
  have hd_sum : innerSL ℝ (gradJ hT hl Y₀ YTd W) + innerSL ℝ (ε • W) =
      innerSL ℝ (gradJEps hT hl Y₀ YTd ε W) := by
    ext v
    simp only [add_apply, innerSL_apply_apply, gradJEps_def, inner_add_left]
  rw [heq, ← hd_sum]
  exact h1.add h2

/-- Gradient formula for the Tikhonov functional `\mathcal{J}_\varepsilon`. -/
theorem hasGradientAt_costJEps {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (ε : ℝ) (W : L2TSpace T l) :
    HasGradientAt (costJEps T hl Y₀ YTd ε) (gradJEps hT hl Y₀ YTd ε W) W :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_costJEps hT hl Y₀ YTd ε W)

/-! ### 2. Lemma `2lem2.8`: Lipschitz continuity of `gradJ` (`\eqref{lip}`) -/

/-- Explicit gradient Lipschitz constant `\eqref{lip}`:
`L_T = [3 T^4 (l + ((l + 2)/l) T^2)]^{1/2}`. -/
def lipConst (T l : ℝ) : ℝ :=
  Real.sqrt (3 * T ^ 4 * (l + ((l + 2) / l) * T ^ 2))

theorem lipConst_def (T l : ℝ) :
    lipConst T l = Real.sqrt (3 * T ^ 4 * (l + ((l + 2) / l) * T ^ 2)) := by rw [lipConst]

theorem lipConst_nonneg (T l : ℝ) : 0 ≤ lipConst T l :=
  Real.sqrt_nonneg _

theorem lipConst_pos {T l : ℝ} (hT : 0 < T) (hl : 0 < l) : 0 < lipConst T l := by
  rw [lipConst_def, Real.sqrt_pos]
  positivity

theorem lipConst_sq (T : ℝ) {l : ℝ} (hl : 0 < l) :
    lipConst T l ^ 2 = 3 * T ^ 6 + 3 * l * T ^ 4 + (6 / l) * T ^ 6 := by
  rw [lipConst_def, Real.sq_sqrt (by positivity)]
  field_simp [hl.ne']
  ring

private lemma isFiniteMeasure_Ioo_gl (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private def adjointDiffCurve {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (δW : L2TSpace T l) (t : ℝ) : HEn hl :=
  waveGroup hl (t - T) (mkHEn 0 (-(psiLin hT hl δW)))

private lemma continuous_adjointDiffCurve {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (δW : L2TSpace T l) : Continuous (adjointDiffCurve hT hl δW) :=
  ((waveGroup hl).continuous_orbit _).comp (continuous_id.sub continuous_const)

private lemma continuous_hEnFst_adjointDiffCurve {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (δW : L2TSpace T l) : Continuous fun t ↦ hEnFst (adjointDiffCurve hT hl δW t) := by
  have heq : (fun t ↦ hEnFst (adjointDiffCurve hT hl δW t)) =
      fun t ↦ hEnFstL hl (adjointDiffCurve hT hl δW t) :=
    funext fun t ↦ (hEnFstL_apply hl _).symm
  rw [heq]
  exact (hEnFstL hl).continuous.comp (continuous_adjointDiffCurve hT hl δW)

private lemma inner_gradJ_eq_psiFull {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W Z : L2TSpace T l) :
    ⟪gradJ hT hl Y₀ YTd W, Z⟫_ℝ = ⟪psiFull T hl Y₀ W - YTd, psiLin hT hl Z⟫_ℝ := by
  have hid := costJ_add_sub_eq_inner_adjoint hT hl Y₀ YTd W Z
  have hsq : costJ T hl Y₀ YTd (W + Z) - costJ T hl Y₀ YTd W =
      ⟪psiFull T hl Y₀ W - YTd, psiLin hT hl Z⟫_ℝ + (1 / 2 : ℝ) * ‖psiLin hT hl Z‖ ^ 2 := by
    have hdiff : psiFull T hl Y₀ (W + Z) - YTd =
        (psiFull T hl Y₀ W - YTd) + psiLin hT hl Z := by
      calc psiFull T hl Y₀ (W + Z) - YTd
          = (psiFull T hl Y₀ W - YTd) + (psiFull T hl Y₀ (W + Z) - psiFull T hl Y₀ W) := by
              abel_nf
        _ = (psiFull T hl Y₀ W - YTd) + psiLin hT hl Z := by
              rw [psiFull_add_sub_eq_psiLin]
    rw [costJ_def, costJ_def, hdiff, norm_add_sq_real]
    ring
  rw [gradJ_eq_adjointControl]
  linarith

private lemma gradJ_add_sub_eq {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W δW : L2TSpace T l) :
    gradJ hT hl Y₀ YTd (W + δW) - gradJ hT hl Y₀ YTd W =
      h1CurveToL2T hT hl (fun t ↦ hEnFst (adjointDiffCurve hT hl δW t))
        (continuous_hEnFst_adjointDiffCurve hT hl δW).continuousOn := by
  have hinner : ∀ Z : L2TSpace T l,
      ⟪(gradJ hT hl Y₀ YTd (W + δW) - gradJ hT hl Y₀ YTd W) -
        h1CurveToL2T hT hl (fun t ↦ hEnFst (adjointDiffCurve hT hl δW t))
          (continuous_hEnFst_adjointDiffCurve hT hl δW).continuousOn, Z⟫_ℝ = 0 := fun Z ↦ by
    have h1 : ⟪gradJ hT hl Y₀ YTd (W + δW) - gradJ hT hl Y₀ YTd W, Z⟫_ℝ =
        ⟪psiLin hT hl δW, psiLin hT hl Z⟫_ℝ := by
      rw [inner_sub_left, inner_gradJ_eq_psiFull, inner_gradJ_eq_psiFull, ← inner_sub_left]
      congr 1
      calc (psiFull T hl Y₀ (W + δW) - YTd) - (psiFull T hl Y₀ W - YTd)
          = psiFull T hl Y₀ (W + δW) - psiFull T hl Y₀ W := by abel
        _ = psiLin hT hl δW := psiFull_add_sub_eq_psiLin hT hl Y₀ W δW
    have h2 : ⟪h1CurveToL2T hT hl (fun t ↦ hEnFst (adjointDiffCurve hT hl δW t))
          (continuous_hEnFst_adjointDiffCurve hT hl δW).continuousOn, Z⟫_ℝ =
        ⟪psiLin hT hl δW, psiLin hT hl Z⟫_ℝ := by
      have hsym := symplecticPairing_waveMildState hT hl T
        (mkHEn (0 : H1Space hl) (-(psiLin hT hl δW))) 0 Z (right_mem_Icc.mpr hT)
      have h0 : symplecticPairing
          (waveGroup hl (-T) (mkHEn (0 : H1Space hl) (-(psiLin hT hl δW)))) 0 = 0 := by
        rw [symplecticPairing_def, hEnFst_zero, hEnSnd_zero, map_zero, inner_zero_right,
          inner_zero_right, sub_zero]
      have hT_pair : symplecticPairing
          (waveGroup hl (T - T) (mkHEn (0 : H1Space hl) (-(psiLin hT hl δW))))
          (waveMildState hl 0 (forceHEn hl Z) T) =
          -⟪psiLin hT hl δW, psiLin hT hl Z⟫_ℝ := by
        rw [sub_self, (waveGroup hl).map_zero_apply, symplecticPairing_def, hEnFst_mkHEn,
          hEnSnd_mkHEn, map_zero, inner_zero_left, sub_zero, inner_neg_left,
          psiLin_apply hT hl δW, psiLin_apply hT hl Z]
      rw [hT_pair, h0, sub_zero, neg_inj] at hsym
      rw [inner_h1CurveToL2T_Ioc, hsym]
      rfl
    rw [inner_sub_left, h1, h2, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hinner _))

private lemma two_mul_waveSemiEnergy_adjointDiff_le {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (δW : L2TSpace T l) (t : ℝ) :
    2 * waveSemiEnergy (adjointDiffCurve hT hl δW t) ≤ 3 * T ^ 3 * ‖δW‖ ^ 2 := by
  rw [adjointDiffCurve, waveSemiEnergy_waveGroup hl]
  have hmk : 2 * waveSemiEnergy (mkHEn (0 : H1Space hl) (-(psiLin hT hl δW))) =
      ‖psiLin hT hl δW‖ ^ 2 := by
    rw [waveSemiEnergy_eq, hEnFst_mkHEn, hEnSnd_mkHEn, map_zero, ← W1p.gradientL_apply,
      map_zero, norm_zero, zero_pow two_ne_zero, zero_add, norm_neg]
    ring
  rw [hmk]
  exact norm_psiLin_sq_le hT hl δW

private lemma norm_l2Bulk_hEnSnd_adjointDiff_le {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (δW : L2TSpace T l) (t : ℝ) :
    ‖l2Bulk (hEnSnd (adjointDiffCurve hT hl δW t))‖ ≤ Real.sqrt (3 * T ^ 3) * ‖δW‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (3 * T ^ 3) * ‖δW‖)]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (norm_l2Bulk_hEnSnd_sq_le (adjointDiffCurve hT hl δW t)).trans
    (two_mul_waveSemiEnergy_adjointDiff_le hT hl δW t)

private lemma hasDerivWithinAt_adjointDiff {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (δW : L2TSpace T l) :
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s ↦ h1ToL2L hl (hEnFst (adjointDiffCurve hT hl δW s)))
        (hEnSnd (adjointDiffCurve hT hl δW t)) (Icc 0 T) t := by
  let Φ₀ : HEn hl := mkHEn 0 (-(psiLin hT hl δW))
  let Y₀' : HEn hl := waveGroup hl (-T) Φ₀
  have hd := hasDerivWithinAt_h1ToL2L_hEnFst_waveMildState hT hl Y₀' (0 : L2TSpace T l)
  have heq : EqOn (fun s ↦ waveMildState hl Y₀' (forceHEn hl (0 : L2TSpace T l)) s)
      (adjointDiffCurve hT hl δW) (Icc 0 T) := fun s hs ↦ by
    dsimp only
    rw [waveMildState_congr_ae hl Y₀' (forceHEn_zero_ae hl) hs, waveMildState_eq_duhamel,
      StronglyContinuousSemigroup.duhamel_apply]
    simp only [(waveGroup hl).toSemigroup_realOperator_of_nonneg hs.1]
    have hzero : ∫ s₁ in Ioc 0 s, (waveGroup hl).toSemigroup.realOperator (s - s₁)
        ((0 : ℝ → HEn hl) s₁) = 0 := by simp
    rw [hzero, add_zero, adjointDiffCurve]
    dsimp only [Y₀', Φ₀]
    rw [← (waveGroup hl).map_add_apply s (-T) Φ₀, ← sub_eq_add_neg]
  intro t ht
  exact ((hd t ht).congr
    (fun s hs ↦ congrArg (fun u ↦ h1ToL2L hl (hEnFst u)) (heq hs).symm)
    (congrArg (fun u ↦ h1ToL2L hl (hEnFst u)) (heq ht).symm)).congr_deriv
    (congrArg hEnSnd (heq ht))

private lemma integral_norm_value_adjointDiff_sq_le {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (δW : L2TSpace T l) :
    ∫ t in Ioo 0 T,
      ‖W1p.value (h1ToW1pL hl (hEnFst (adjointDiffCurve hT hl δW t)))‖ ^ 2 ≤
      3 * T ^ 6 * ‖δW‖ ^ 2 := by
  have hd := hasDerivWithinAt_adjointDiff hT hl δW
  have hSnd_cont : ContinuousOn (fun τ ↦ hEnSnd (adjointDiffCurve hT hl δW τ)) (Icc 0 T) :=
    ((hEnSndL hl).continuous.comp (continuous_adjointDiffCurve hT hl δW)).continuousOn.congr
      fun τ _ ↦ (hEnSndL_apply hl _).symm
  have hpt : ∀ t ∈ Ioo 0 T,
      ‖W1p.value (h1ToW1pL hl (hEnFst (adjointDiffCurve hT hl δW t)))‖ ^ 2 ≤
        3 * T ^ 5 * ‖δW‖ ^ 2 := fun t ht ↦ by
    have htT : t ≤ T := ht.2.le
    have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht.1.le
    have h_cont : ContinuousOn (fun s ↦ h1ToL2L hl (hEnFst (adjointDiffCurve hT hl δW s)))
        (Icc t T) := fun s hs ↦ ((hd s (hsub hs)).mono hsub).continuousWithinAt
    have h_open : ∀ τ ∈ Ioo t T,
        HasDerivAt (fun s ↦ h1ToL2L hl (hEnFst (adjointDiffCurve hT hl δW s)))
          (hEnSnd (adjointDiffCurve hT hl δW τ)) τ := fun τ hτ ↦
      (hd τ (Ioo_subset_Icc_self (Ioo_subset_Ioo_left ht.1.le hτ))).hasDerivAt
        (Icc_mem_nhds (ht.1.trans hτ.1) hτ.2)
    have hint : IntervalIntegrable (fun τ ↦ hEnSnd (adjointDiffCurve hT hl δW τ)) volume t T :=
      (hSnd_cont.mono (uIcc_of_le htT ▸ hsub)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htT h_cont h_open hint
    have hT_zero : h1ToL2L hl (hEnFst (adjointDiffCurve hT hl δW T)) = 0 := by
      rw [adjointDiffCurve, sub_self, (waveGroup hl).map_zero_apply, hEnFst_mkHEn, map_zero]
    rw [hT_zero, zero_sub, intervalIntegral.integral_of_le htT] at hftc
    have hl2 : h1ToL2L hl (hEnFst (adjointDiffCurve hT hl δW t)) =
        -∫ τ in Ioc t T, hEnSnd (adjointDiffCurve hT hl δW τ) := by
      rw [hftc, neg_neg]
    have hval : W1p.value (h1ToW1pL hl (hEnFst (adjointDiffCurve hT hl δW t))) =
        -∫ τ in Ioc t T, l2Bulk (hEnSnd (adjointDiffCurve hT hl δW τ)) := by
      rw [← l2Bulk_h1ToL2L, hl2, ← l2BulkL_apply, map_neg]
      congr 1
      have hi_oc : IntegrableOn (fun τ ↦ hEnSnd (adjointDiffCurve hT hl δW τ)) (Ioc t T) volume :=
        (hSnd_cont.integrableOn_compact isCompact_Icc).mono_set
          (Ioc_subset_Icc_self.trans hsub)
      simpa only [l2BulkL_apply] using
        (ContinuousLinearMap.integral_comp_comm (l2BulkL l) hi_oc).symm
    let C : ℝ := Real.sqrt (3 * T ^ 3) * ‖δW‖
    have hC : 0 ≤ C := by positivity
    have hnorm_le : ‖W1p.value (h1ToW1pL hl (hEnFst (adjointDiffCurve hT hl δW t)))‖ ≤
        T * C := by
      rw [hval, norm_neg]
      have h1 : ‖∫ τ in Ioc t T, l2Bulk (hEnSnd (adjointDiffCurve hT hl δW τ))‖ ≤
          ∫ τ in Ioc t T, ‖l2Bulk (hEnSnd (adjointDiffCurve hT hl δW τ))‖ :=
        norm_integral_le_integral_norm _
      have hi_bulk : IntegrableOn (fun τ ↦ ‖l2Bulk (hEnSnd (adjointDiffCurve hT hl δW τ))‖)
          (Ioc t T) volume := by
        have hc : Continuous fun τ ↦ ‖l2Bulk (hEnSnd (adjointDiffCurve hT hl δW τ))‖ :=
          (((l2BulkL l).continuous.comp ((hEnSndL hl).continuous.comp
            (continuous_adjointDiffCurve hT hl δW))).congr
            fun τ ↦ by simp only [Function.comp_apply, l2BulkL_apply, hEnSndL_apply]).norm
        exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          (Ioc_subset_Icc_self.trans hsub)
      have h2 : ∫ τ in Ioc t T, ‖l2Bulk (hEnSnd (adjointDiffCurve hT hl δW τ))‖ ≤
          ∫ _ in Ioc t T, C :=
        setIntegral_mono_on hi_bulk (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc fun τ _ ↦ norm_l2Bulk_hEnSnd_adjointDiff_le hT hl δW τ
      have h3 : ∫ _ in Ioc t T, C = (T - t) * C := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le htT, smul_eq_mul]
      have h4 : (T - t) * C ≤ T * C :=
        mul_le_mul_of_nonneg_right (by linarith [ht.1]) hC
      exact h1.trans (h2.trans (h3.trans_le h4))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rw [mul_pow, show C ^ 2 = 3 * T ^ 3 * ‖δW‖ ^ 2 by
      dsimp only [C]; rw [mul_pow, Real.sq_sqrt (by positivity)]] at hsq
    calc ‖W1p.value (h1ToW1pL hl (hEnFst (adjointDiffCurve hT hl δW t)))‖ ^ 2
        ≤ T ^ 2 * (3 * T ^ 3 * ‖δW‖ ^ 2) := hsq
      _ = 3 * T ^ 5 * ‖δW‖ ^ 2 := by ring
  have hi_lhs : IntegrableOn (fun t ↦
      ‖W1p.value (h1ToW1pL hl (hEnFst (adjointDiffCurve hT hl δW t)))‖ ^ 2) (Ioo 0 T) volume := by
    have hc : Continuous fun t ↦
        ‖W1p.value (h1ToW1pL hl (hEnFst (adjointDiffCurve hT hl δW t)))‖ ^ 2 := by
      have hc0 : Continuous fun t ↦
          l2Bulk (h1ToL2L hl (hEnFst (adjointDiffCurve hT hl δW t))) :=
        ((l2BulkL l).continuous.comp ((h1ToL2L hl).continuous.comp
          ((hEnFstL hl).continuous.comp (continuous_adjointDiffCurve hT hl δW)))).congr
          fun t ↦ by simp only [Function.comp_apply, l2BulkL_apply, hEnFstL_apply]
      exact (hc0.norm.pow 2).congr fun t ↦ by simp only [Pi.pow_apply, l2Bulk_h1ToL2L]
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hmono : ∫ t in Ioo 0 T,
      ‖W1p.value (h1ToW1pL hl (hEnFst (adjointDiffCurve hT hl δW t)))‖ ^ 2 ≤
      ∫ _ in Ioo 0 T, (3 * T ^ 5 * ‖δW‖ ^ 2) :=
    setIntegral_mono_on hi_lhs (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      measurableSet_Ioo hpt
  have hcalc : ∫ _ in Ioo 0 T, (3 * T ^ 5 * ‖δW‖ ^ 2) = 3 * T ^ 6 * ‖δW‖ ^ 2 := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hT, smul_eq_mul]
    ring
  exact hmono.trans_eq hcalc

private lemma h1Left_sq_le {l : ℝ} (hl : 0 < l) (u : H1Space hl) :
    (h1Left u) ^ 2 ≤
      l * ‖W1p.gradient (h1ToW1pL hl u)‖ ^ 2 + (2 / l) * ‖W1p.value (h1ToW1pL hl u)‖ ^ 2 := by
  let w : W1p volume (spatialOpens l) 2 := h1ToW1pL hl u
  have h_pt : ∀ (x : ℝ) (hx : x ∈ Ioo 0 l), (h1Left u) ^ 2 ≤
      2 * x * ‖W1p.gradient w‖ ^ 2 +
        2 * (W1p.intervalRepresentativeL hl w ⟨x, Ioo_subset_Icc_self hx⟩) ^ 2 :=
    fun x hx ↦ by
      have hx_icc : x ∈ Icc 0 l := Ioo_subset_Icc_self hx
      have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hl w
        ⟨0, left_mem_Icc.mpr hl.le⟩ ⟨x, hx_icc⟩
      have h0 : W1p.intervalRepresentativeL hl w ⟨0, left_mem_Icc.mpr hl.le⟩ = h1Left u := by
        rw [h1Left_eq, W1p.intervalTraceL_apply]
      rw [h0] at hftc
      have hu_eq : h1Left u =
          W1p.intervalRepresentativeL hl w ⟨x, hx_icc⟩ - ∫ μ in (0 : ℝ)..x, W1p.gradient w μ := by
        linarith
      have hi_norm : |∫ μ in (0 : ℝ)..x, W1p.gradient w μ| ≤ Real.sqrt x * ‖W1p.gradient w‖ := by
        rw [intervalIntegral.integral_of_le hx.1.le]
        have h1 : |∫ μ in Ioc 0 x, W1p.gradient w μ| ≤ ∫ μ in Ioc 0 x, ‖W1p.gradient w μ‖ := by
          rw [← Real.norm_eq_abs]
          exact MeasureTheory.norm_integral_le_integral_norm _
        have : IsFiniteMeasure (volume.restrict (Ioo 0 x)) := isFiniteMeasure_Ioo_gl 0 x
        have hm_x : MemLp (fun μ ↦ (W1p.gradient w : ℝ → ℝ) μ) 2 (volume.restrict (Ioo 0 x)) :=
          (Lp.memLp (W1p.gradient w)).mono_measure
            (Measure.restrict_mono (Ioo_subset_Ioo_right hx.2.le) le_rfl)
        have hcs := hm_x.integral_norm_le_mul_eLpNorm one_le_two
        have hvol : ((volume.restrict (Ioo 0 x)) Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
            Real.sqrt x := by
          rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofNat,
            one_sub_div two_ne_zero, show (2 : ℝ) - 1 = 1 by norm_num,
            ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hx.1.le, Real.sqrt_eq_rpow, one_div]
        rw [hvol, ← integral_Ioc_eq_integral_Ioo] at hcs
        have he_le : (eLpNorm (fun μ ↦ (W1p.gradient w : ℝ → ℝ) μ) 2
            (volume.restrict (Ioo 0 x))).toReal ≤ ‖W1p.gradient w‖ := by
          rw [Lp.norm_def]
          exact ENNReal.toReal_mono (Lp.memLp (W1p.gradient w)).eLpNorm_ne_top
            (eLpNorm_mono_measure _ (Measure.restrict_mono (Ioo_subset_Ioo_right hx.2.le) le_rfl))
        exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_left he_le (Real.sqrt_nonneg _)))
      have hi_sq : (∫ μ in (0 : ℝ)..x, W1p.gradient w μ) ^ 2 ≤ x * ‖W1p.gradient w‖ ^ 2 := by
        rw [← sq_abs]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hi_norm 2
        rwa [mul_pow, Real.sq_sqrt hx.1.le] at hsq
      have h2ab : (h1Left u) ^ 2 ≤
          2 * (W1p.intervalRepresentativeL hl w ⟨x, hx_icc⟩) ^ 2 +
            2 * (∫ μ in (0 : ℝ)..x, W1p.gradient w μ) ^ 2 := by
        rw [hu_eq]
        nlinarith [sq_nonneg (W1p.intervalRepresentativeL hl w ⟨x, hx_icc⟩ +
          ∫ μ in (0 : ℝ)..x, W1p.gradient w μ)]
      linarith
  have hae_val := W1p.value_ae_eq_intervalRepresentativeL hl w
  have hae_le : (fun _ : ℝ ↦ (h1Left u) ^ 2) ≤ᵐ[volume.restrict (Ioo 0 l)]
      fun x ↦ 2 * x * ‖W1p.gradient w‖ ^ 2 + 2 * (W1p.value w x) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_val] with x hx hvx
    have hpx : projIcc 0 l hl.le x = ⟨x, Ioo_subset_Icc_self hx⟩ :=
      projIcc_of_mem hl.le (Ioo_subset_Icc_self hx)
    rw [hvx, hpx]
    exact h_pt x hx
  have hi1 : IntegrableOn (fun _ : ℝ ↦ (h1Left u) ^ 2) (Ioo 0 l) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hi_grad_term : IntegrableOn (fun x : ℝ ↦ 2 * x * ‖W1p.gradient w‖ ^ 2) (Ioo 0 l) volume :=
    ((continuous_const.mul continuous_id).mul continuous_const).continuousOn.integrableOn_compact
      isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  have hi_val_term : IntegrableOn (fun x : ℝ ↦ 2 * (W1p.value w x) ^ 2) (Ioo 0 l) volume := by
    have hmul := (Lp.memLp (W1p.value w)).integrable_mul (Lp.memLp (W1p.value w))
    have hsq : IntegrableOn (fun x : ℝ ↦ (W1p.value w x) ^ 2) (Ioo 0 l) volume :=
      hmul.congr (Filter.Eventually.of_forall fun _ ↦ (sq _).symm)
    exact hsq.const_mul 2
  have hint_mono := integral_mono_ae hi1 (hi_grad_term.add hi_val_term) hae_le
  have hlhs : ∫ _ in Ioo 0 l, (h1Left u) ^ 2 = l * (h1Left u) ^ 2 := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hl.le,
      smul_eq_mul]
  have hrhs1 : ∫ x in Ioo 0 l, 2 * x * ‖W1p.gradient w‖ ^ 2 = l ^ 2 * ‖W1p.gradient w‖ ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hl.le,
      show (fun x : ℝ ↦ 2 * x * ‖W1p.gradient w‖ ^ 2) = fun x ↦ (2 * ‖W1p.gradient w‖ ^ 2) * x from
        funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul, integral_id, zero_pow two_ne_zero, sub_zero]
    ring
  have hrhs2 : ∫ x in Ioo 0 l, 2 * (W1p.value w x) ^ 2 = 2 * ‖W1p.value w‖ ^ 2 := by
    have hval : ∫ x in Ioo 0 l, (W1p.value w x) ^ 2 = ‖W1p.value w‖ ^ 2 := by
      simpa only [coe_spatialOpens] using W1p.integral_value_sq_eq_norm_value_sq w
    rw [MeasureTheory.integral_const_mul, hval]
  rw [Pi.add_def, integral_add hi_grad_term hi_val_term, hlhs, hrhs1, hrhs2] at hint_mono
  have hdiv := div_le_div_of_nonneg_right hint_mono hl.le
  rw [mul_div_cancel_left₀ _ hl.ne'] at hdiv
  calc (h1Left u) ^ 2
      ≤ (l ^ 2 * ‖W1p.gradient w‖ ^ 2 + 2 * ‖W1p.value w‖ ^ 2) / l := hdiv
    _ = l * ‖W1p.gradient w‖ ^ 2 + (2 / l) * ‖W1p.value w‖ ^ 2 := by
        field_simp [hl.ne']

/-- **Lemma `2lem2.8` (squared gradient Lipschitz bound)**:
`‖\mathcal{J}'(\mathcal{W} + \delta\mathcal{W}) - \mathcal{J}'(\mathcal{W})‖^2_{\mathbb{L}^2_T}
\le L_T^2 \|\delta\mathcal{W}\|^2_{\mathbb{L}^2_T}`. -/
theorem norm_gradJ_add_sub_sq_le {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W δW : L2TSpace T l) :
    ‖gradJ hT hl Y₀ YTd (W + δW) - gradJ hT hl Y₀ YTd W‖ ^ 2 ≤
      lipConst T l ^ 2 * ‖δW‖ ^ 2 := by
  rw [gradJ_add_sub_eq, norm_sq_h1CurveToL2T]
  let δΦ := adjointDiffCurve hT hl δW
  have hi_val : IntegrableOn (fun t ↦ ‖W1p.value (h1ToW1pL hl (hEnFst (δΦ t)))‖ ^ 2)
      (Ioo 0 T) volume := by
    have hc : Continuous fun t ↦ ‖W1p.value (h1ToW1pL hl (hEnFst (δΦ t)))‖ ^ 2 := by
      have hc0 : Continuous fun t ↦ l2Bulk (h1ToL2L hl (hEnFst (δΦ t))) :=
        ((l2BulkL l).continuous.comp ((h1ToL2L hl).continuous.comp
          ((hEnFstL hl).continuous.comp (continuous_adjointDiffCurve hT hl δW)))).congr
          fun t ↦ by simp only [Function.comp_apply, l2BulkL_apply, hEnFstL_apply]; rfl
      exact (hc0.norm.pow 2).congr fun t ↦ by simp only [Pi.pow_apply, l2Bulk_h1ToL2L]
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hi_left : IntegrableOn (fun t ↦ (h1Left (hEnFst (δΦ t))) ^ 2) (Ioo 0 T) volume := by
    have hc : Continuous fun t ↦ (h1Left (hEnFst (δΦ t))) ^ 2 := by
      have hc0 : Continuous fun t ↦ h1Left (hEnFst (δΦ t)) :=
        ((h1LeftL hl).continuous.comp ((hEnFstL hl).continuous.comp
          (continuous_adjointDiffCurve hT hl δW))).congr
          fun t ↦ by simp only [Function.comp_apply, h1LeftL_apply, hEnFstL_apply]; rfl
      exact (hc0.pow 2).congr fun t ↦ by simp only [Pi.pow_apply]
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hi_grad : IntegrableOn (fun t ↦ ‖W1p.gradient (h1ToW1pL hl (hEnFst (δΦ t)))‖ ^ 2)
      (Ioo 0 T) volume := by
    have hc : Continuous fun t ↦ ‖W1p.gradient (h1ToW1pL hl (hEnFst (δΦ t)))‖ ^ 2 := by
      have hc0 : Continuous fun t ↦ W1p.gradientL (h1ToW1pL hl (hEnFst (δΦ t))) :=
        (W1p.gradientL.continuous.comp ((h1ToW1pL hl).continuous.comp
          ((hEnFstL hl).continuous.comp (continuous_adjointDiffCurve hT hl δW)))).congr
          fun _ ↦ by simp only [Function.comp_apply, hEnFstL_apply]; rfl
      exact (hc0.norm.pow 2).congr fun t ↦ by simp only [Pi.pow_apply, W1p.gradientL_apply]
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hbulk := integral_norm_value_adjointDiff_sq_le hT hl δW
  have hgrad_pt : ∀ t ∈ Ioo 0 T,
      ‖W1p.gradient (h1ToW1pL hl (hEnFst (δΦ t)))‖ ^ 2 ≤ 3 * T ^ 3 * ‖δW‖ ^ 2 := fun t _ ↦
    (norm_gradient_hEnFst_sq_le_two_mul_waveSemiEnergy (δΦ t)).trans
      (two_mul_waveSemiEnergy_adjointDiff_le hT hl δW t)
  have hgrad_int : ∫ t in Ioo 0 T, ‖W1p.gradient (h1ToW1pL hl (hEnFst (δΦ t)))‖ ^ 2 ≤
      3 * T ^ 4 * ‖δW‖ ^ 2 := by
    have hm := setIntegral_mono_on hi_grad (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      measurableSet_Ioo hgrad_pt
    have hcalc : ∫ _ in Ioo 0 T, 3 * T ^ 3 * ‖δW‖ ^ 2 = 3 * T ^ 4 * ‖δW‖ ^ 2 := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hT, smul_eq_mul]
      ring
    exact hm.trans_eq hcalc
  have hleft_int : ∫ t in Ioo 0 T, (h1Left (hEnFst (δΦ t))) ^ 2 ≤
      3 * l * T ^ 4 * ‖δW‖ ^ 2 + (6 / l) * T ^ 6 * ‖δW‖ ^ 2 := by
    have hm := setIntegral_mono_on hi_left
      ((hi_grad.const_mul l).add (hi_val.const_mul (2 / l))) measurableSet_Ioo
      fun t _ ↦ h1Left_sq_le hl (hEnFst (δΦ t))
    rw [Pi.add_def, integral_add (hi_grad.const_mul l) (hi_val.const_mul (2 / l)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hm
    have ht1 : l * ∫ t in Ioo 0 T, ‖W1p.gradient (h1ToW1pL hl (hEnFst (δΦ t)))‖ ^ 2 ≤
        3 * l * T ^ 4 * ‖δW‖ ^ 2 := by
      calc l * ∫ t in Ioo 0 T, ‖W1p.gradient (h1ToW1pL hl (hEnFst (δΦ t)))‖ ^ 2
          ≤ l * (3 * T ^ 4 * ‖δW‖ ^ 2) := mul_le_mul_of_nonneg_left hgrad_int hl.le
        _ = 3 * l * T ^ 4 * ‖δW‖ ^ 2 := by ring
    have ht2 : (2 / l) * ∫ t in Ioo 0 T, ‖W1p.value (h1ToW1pL hl (hEnFst (δΦ t)))‖ ^ 2 ≤
        (6 / l) * T ^ 6 * ‖δW‖ ^ 2 := by
      calc (2 / l) * ∫ t in Ioo 0 T, ‖W1p.value (h1ToW1pL hl (hEnFst (δΦ t)))‖ ^ 2
          ≤ (2 / l) * (3 * T ^ 6 * ‖δW‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hbulk (by positivity)
        _ = (6 / l) * T ^ 6 * ‖δW‖ ^ 2 := by ring
    linarith
  rw [integral_add hi_val hi_left, lipConst_sq T hl]
  linarith

/-- **Lemma `2lem2.8` (Lipschitz gradient)**:
`‖\mathcal{J}'(\mathcal{W} + \delta\mathcal{W}) - \mathcal{J}'(\mathcal{W})‖_{\mathbb{L}^2_T}
\le L_T \|\delta\mathcal{W}\|_{\mathbb{L}^2_T}`. -/
theorem norm_gradJ_add_sub_le {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W δW : L2TSpace T l) :
    ‖gradJ hT hl Y₀ YTd (W + δW) - gradJ hT hl Y₀ YTd W‖ ≤ lipConst T l * ‖δW‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (lipConst_nonneg T l) (norm_nonneg _))]
  apply Real.sqrt_le_sqrt
  rw [mul_pow]
  exact norm_gradJ_add_sub_sq_le hT hl Y₀ YTd W δW

theorem norm_gradJ_sub_le {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W₁ W₂ : L2TSpace T l) :
    ‖gradJ hT hl Y₀ YTd W₁ - gradJ hT hl Y₀ YTd W₂‖ ≤ lipConst T l * ‖W₁ - W₂‖ := by
  simpa only [add_sub_cancel] using
    norm_gradJ_add_sub_le hT hl Y₀ YTd W₂ (W₁ - W₂)

/-- Coordinate-free `L_T`-smoothness (`TauCeti.HasLipschitzGrad`) of `\mathcal{J}` with
gradient `gradJ`. -/
theorem hasLipschitzGrad_costJ {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) :
    HasLipschitzGrad (lipConst T l) (costJ T hl Y₀ YTd) (gradJ hT hl Y₀ YTd) := by
  refine ⟨lipConst_nonneg T l, fun W ↦ ?_, norm_gradJ_sub_le hT hl Y₀ YTd⟩
  exact hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_costJ hT hl Y₀ YTd W)

/-- Coordinate-free `(L_T + ε)`-smoothness (`TauCeti.HasLipschitzGrad`) of the Tikhonov
functional `\mathcal{J}_\varepsilon` for `0 ≤ ε`. -/
theorem hasLipschitzGrad_costJEps {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) {ε : ℝ} (hε : 0 ≤ ε) :
    HasLipschitzGrad (lipConst T l + ε) (costJEps T hl Y₀ YTd ε)
      (gradJEps hT hl Y₀ YTd ε) := by
  refine ⟨add_nonneg (lipConst_nonneg T l) hε, hasFDerivAt_costJEps hT hl Y₀ YTd ε,
    fun W₁ W₂ ↦ ?_⟩
  have hdiff : gradJEps hT hl Y₀ YTd ε W₁ - gradJEps hT hl Y₀ YTd ε W₂ =
      (gradJ hT hl Y₀ YTd W₁ - gradJ hT hl Y₀ YTd W₂) + ε • (W₁ - W₂) := by
    simp only [gradJEps_def, smul_sub]
    abel
  calc ‖gradJEps hT hl Y₀ YTd ε W₁ - gradJEps hT hl Y₀ YTd ε W₂‖
      ≤ ‖gradJ hT hl Y₀ YTd W₁ - gradJ hT hl Y₀ YTd W₂‖ + ‖ε • (W₁ - W₂)‖ :=
        hdiff ▸ norm_add_le _ _
    _ ≤ lipConst T l * ‖W₁ - W₂‖ + ε * ‖W₁ - W₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg hε]
        exact add_le_add (norm_gradJ_sub_le hT hl Y₀ YTd W₁ W₂) le_rfl
    _ = (lipConst T l + ε) * ‖W₁ - W₂‖ := by ring

end Papers.arxiv_2201_00580

end
