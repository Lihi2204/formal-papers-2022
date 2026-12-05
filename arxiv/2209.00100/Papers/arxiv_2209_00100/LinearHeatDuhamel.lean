module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.UniformApproximation
import Papers.arxiv_2209_00100.ClassicalDuhamel
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.HeatEquation
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Linear Heat Cauchy Problem via Duhamel Picard Iteration

Existence, uniform bounds, and parabolic $C^{1,2}$ regularity for the one-dimensional
non-homogeneous linear heat Cauchy problem
$\partial_r w - \partial_{yy} w = a(r, y) w + b(r, y)$ on $[0, R] \times \mathbb{R}$ with
bounded $C^1$ globally Lipschitz initial data $w_0$ and bounded continuous spatially-Lipschitz
coefficients $a, b$, formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2209_00100.exists_linearHeatDuhamel_sol`: existence of a continuous solution
  `w : ℝ → ℝ → ℝ` on `[0, R] × ℝ` attaining `w 0 = w₀`, spatially `C¹` with uniform gradient
  bound on `[0, R]`, spatially `C²` on `(0, R]` with integrable $O(r^{-1/2})$ second-derivative
  bound, and solving $\partial_r w - \partial_{yy} w = a w + b$ pointwise on `(0, R) × ℝ`.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`).

- `sec:full` (`\label{lm:bdphieps}` / Hopf--Cole linear parabolic auxiliary Cauchy problem) —
  `Papers.arxiv_2209_00100.exists_linearHeatDuhamel_sol`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_00100

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
open scoped Convolution ENNReal Interval NNReal Topology

noncomputable section

private def clampIcc (R s : ℝ) : ℝ := max 0 (min s R)

private lemma clampIcc_mem {R : ℝ} (hR : 0 ≤ R) (s : ℝ) : clampIcc R s ∈ Icc 0 R :=
  ⟨le_max_left _ _, max_le hR (min_le_right _ _)⟩

private lemma clampIcc_eq_self {R s : ℝ} (hs : s ∈ Icc 0 R) : clampIcc R s = s := by
  simp only [clampIcc, min_eq_left hs.2, max_eq_right hs.1]

private def linForcing (R : ℝ) (a b u : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  a (clampIcc R s) y * u (clampIcc R s) y + b (clampIcc R s) y

private lemma linForcing_eq_of_mem {R : ℝ} {a b u : ℝ → ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc 0 R)
    (y : ℝ) : linForcing R a b u s y = a s y * u s y + b s y := by
  simp only [linForcing, clampIcc_eq_self hs]

private lemma continuous_linForcing {R : ℝ} (hR : 0 ≤ R) {a b u : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc 0 R ×ˢ univ))
    (hb : ContinuousOn (Function.uncurry b) (Icc 0 R ×ˢ univ))
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 R ×ˢ univ)) :
    Continuous (Function.uncurry (linForcing R a b u)) := by
  have hmap : Continuous fun p : ℝ × ℝ ↦ (clampIcc R p.1, p.2) :=
    ((continuous_const.max (continuous_id.min continuous_const)).comp continuous_fst).prodMk
      continuous_snd
  have hmem : ∀ p : ℝ × ℝ, (clampIcc R p.1, p.2) ∈ Icc 0 R ×ˢ (univ : Set ℝ) := fun p ↦
    ⟨clampIcc_mem hR p.1, mem_univ p.2⟩
  exact ((ha.comp_continuous hmap hmem).mul (hu.comp_continuous hmap hmem)).add
    (hb.comp_continuous hmap hmem)

private lemma norm_linForcing_le {R Ma Mb Mu : ℝ} (hR : 0 ≤ R) (hMa : 0 ≤ Ma)
    {a b u : ℝ → ℝ → ℝ} (ha_bd : ∀ r ∈ Icc 0 R, ∀ y, |a r y| ≤ Ma)
    (hb_bd : ∀ r ∈ Icc 0 R, ∀ y, |b r y| ≤ Mb)
    (hu_bd : ∀ r ∈ Icc 0 R, ∀ y, |u r y| ≤ Mu) (s y : ℝ) :
    ‖linForcing R a b u s y‖ ≤ Ma * Mu + Mb := by
  have hs := clampIcc_mem hR s
  rw [Real.norm_eq_abs]
  exact ((abs_add_le _ _).trans (by rw [abs_mul])).trans
    (add_le_add (mul_le_mul (ha_bd _ hs y) (hu_bd _ hs y) (abs_nonneg _) hMa) (hb_bd _ hs y))

private lemma lipschitzWith_linForcing {R Ma Mu : ℝ} {La Lb Lu : ℝ≥0} (hR : 0 ≤ R)
    (hMa : 0 ≤ Ma) (hMu : 0 ≤ Mu) {a b u : ℝ → ℝ → ℝ}
    (ha_bd : ∀ r ∈ Icc 0 R, ∀ y, |a r y| ≤ Ma) (ha_lip : ∀ r ∈ Icc 0 R, LipschitzWith La (a r))
    (hb_lip : ∀ r ∈ Icc 0 R, LipschitzWith Lb (b r))
    (hu_bd : ∀ r ∈ Icc 0 R, ∀ y, |u r y| ≤ Mu) (hu_lip : ∀ r ∈ Icc 0 R, LipschitzWith Lu (u r))
    (s : ℝ) : LipschitzWith (La * Mu.toNNReal + Ma.toNNReal * Lu + Lb) (linForcing R a b u s) := by
  set r := clampIcc R s
  have hr := clampIcc_mem hR s
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]; dsimp only [linForcing]
  have ha_l := (ha_lip _ hr).dist_le_mul x y
  have hu_l := (hu_lip _ hr).dist_le_mul x y
  have hb_l := (hb_lip _ hr).dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at ha_l hu_l hb_l
  have h1 : |(a r x - a r y) * u r x| ≤ (La : ℝ) * |x - y| * Mu := by
    rw [abs_mul]; exact mul_le_mul ha_l (hu_bd _ hr x) (abs_nonneg _) (by positivity)
  have h2 : |a r y * (u r x - u r y)| ≤ Ma * ((Lu : ℝ) * |x - y|) := by
    rw [abs_mul]; exact mul_le_mul (ha_bd _ hr y) hu_l (abs_nonneg _) hMa
  rw [show a r x * u r x + b r x - (a r y * u r y + b r y) =
    (a r x - a r y) * u r x + a r y * (u r x - u r y) + (b r x - b r y) by ring]
  have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) hb_l)
  refine htri.trans_eq ?_
  rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
    Real.coe_toNNReal _ hMu, Real.coe_toNNReal _ hMa]; ring

private lemma lipschitzWith_of_contDiff_one_deriv_le {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ContDiff ℝ 1 f) (hd : ∀ y, |deriv f y| ≤ M) : LipschitzWith M.toNNReal f :=
  lipschitzWith_of_nnNorm_deriv_le (hf.differentiable one_ne_zero) fun y ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ hM]; exact hd y

private lemma norm_fderiv_le_of_deriv_le {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ y, |deriv f y| ≤ M) (y : ℝ) : ‖fderiv ℝ f y‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ by
    calc ‖fderiv ℝ f y v‖ = ‖fderiv ℝ f y (v • 1)‖ := by simp only [smul_eq_mul, mul_one]
      _ = |v| * |deriv f y| := by
        rw [map_smul, fderiv_apply_one_eq_deriv, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ M * ‖v‖ := by
        rw [Real.norm_eq_abs, mul_comm M]; exact mul_le_mul_of_nonneg_left (hd y) (abs_nonneg v)

private lemma abs_deriv_le_norm_fderiv (f : ℝ → ℝ) (y : ℝ) : |deriv f y| ≤ ‖fderiv ℝ f y‖ := by
  rw [← Real.norm_eq_abs, ← fderiv_apply_one_eq_deriv]
  simpa only [norm_one, mul_one] using (fderiv ℝ f y).le_opNorm (1 : ℝ)

private lemma abs_deriv_deriv_le_norm_iteratedFDeriv_two (f : ℝ → ℝ) (y : ℝ) :
    |deriv (deriv f) y| ≤ ‖iteratedFDeriv ℝ 2 f y‖ := by
  rw [← Real.norm_eq_abs, ← iteratedDeriv_one, ← iteratedDeriv_succ',
    iteratedDeriv_eq_iteratedFDeriv]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_one, one_pow,
    mul_one] using (iteratedFDeriv ℝ 2 f y).le_opNorm (fun _ : Fin 2 ↦ 1)

private lemma integral_pow_div_factorial_mul {L : ℝ} (hL : L ≠ 0) (k : ℕ) (r : ℝ) :
    (∫ s in (0 : ℝ)..r, L * ((L * s) ^ k / (k.factorial : ℝ))) =
      (L * r) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) r, HasDerivAt (fun t ↦ (L * t) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (L * ((L * s) ^ k / (k.factorial : ℝ))) s := fun s _ ↦ by
    refine ((((hasDerivAt_id s).const_mul L).pow (k + 1)).div_const
      ((k + 1).factorial : ℝ)).congr_deriv ?_
    rw [Nat.factorial_succ, id_eq]; push_cast; field_simp
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 r)
  rw [hint, mul_zero, zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero]

private def linHeatStep (R : ℝ) (w₀ : ℝ → ℝ) (a b u : ℝ → ℝ → ℝ) (r y : ℝ) : ℝ :=
  heatCauchyPotential w₀ r y + heatDuhamelPotential (linForcing R a b u) r y

private def linHeatSeq (R : ℝ) (w₀ : ℝ → ℝ) (a b : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ :=
  Nat.rec (heatCauchyPotential w₀) (fun _ u ↦ linHeatStep R w₀ a b u)

private lemma heatCauchyPotential_contDiff_two {w₀ : ℝ → ℝ} {Mw₀ r : ℝ} (hr : 0 < r)
    (hw₀_bd : ∀ y, |w₀ y| ≤ Mw₀) :
    ContDiff ℝ 2 (heatCauchyPotential w₀ r) := by
  rw [heatCauchyPotential_eq_convolution_fun w₀ hr]
  exact (contDiff_heatKernel_convolution hr
    (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hw₀_bd y))).of_le
      (WithTop.coe_le_coe.mpr le_top)

private lemma abs_heatDuhamelPotential_linForcing_sub_le {R Ma Mb M₁ M₂ : ℝ} (hR : 0 ≤ R)
    (hMa : 0 ≤ Ma) {a b u₁ u₂ : ℝ → ℝ → ℝ}
    (ha_cont : ContinuousOn (Function.uncurry a) (Icc 0 R ×ˢ univ))
    (hb_cont : ContinuousOn (Function.uncurry b) (Icc 0 R ×ˢ univ))
    (ha_bd : ∀ r ∈ Icc 0 R, ∀ y, |a r y| ≤ Ma) (hb_bd : ∀ r ∈ Icc 0 R, ∀ y, |b r y| ≤ Mb)
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Icc 0 R ×ˢ univ))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Icc 0 R ×ˢ univ))
    (hu₁_bd : ∀ r ∈ Icc 0 R, ∀ y, |u₁ r y| ≤ M₁) (hu₂_bd : ∀ r ∈ Icc 0 R, ∀ y, |u₂ r y| ≤ M₂)
    {g : ℝ → ℝ} {r : ℝ} (hr : r ∈ Icc 0 R) (hg_int : IntervalIntegrable g volume 0 r)
    (hg_bd : ∀ s ∈ Ioc 0 r, ∀ z, |a s z * (u₁ s z - u₂ s z)| ≤ g s) (y : ℝ) :
    |heatDuhamelPotential (linForcing R a b u₁) r y -
        heatDuhamelPotential (linForcing R a b u₂) r y| ≤ ∫ s in (0 : ℝ)..r, g s := by
  rcases hr.1.eq_or_lt with rfl | hrpos
  · simp only [heatDuhamelPotential_zero, Pi.zero_apply, sub_self, abs_zero,
      intervalIntegral.integral_same, le_refl]
  set F₁ := linForcing R a b u₁; set F₂ := linForcing R a b u₂
  have hF1_sm := (continuous_linForcing hR ha_cont hb_cont hu₁_cont).stronglyMeasurable
  have hF2_sm := (continuous_linForcing hR ha_cont hb_cont hu₂_cont).stronglyMeasurable
  have hF1_bd := norm_linForcing_le hR hMa ha_bd hb_bd hu₁_bd
  have hF2_bd := norm_linForcing_le hR hMa ha_bd hb_bd hu₂_bd
  have hInt1 := intervalIntegrable_heatKernel_convolution hF1_sm (ae_restrict_of_forall_mem
    measurableSet_Ioo fun s _ ↦ ae_of_all _ fun z ↦ hF1_bd s z) hrpos y
  have hInt2 := intervalIntegrable_heatKernel_convolution hF2_sm (ae_restrict_of_forall_mem
    measurableSet_Ioo fun s _ ↦ ae_of_all _ fun z ↦ hF2_bd s z) hrpos y
  rw [heatDuhamelPotential_def, heatDuhamelPotential_def,
    ← intervalIntegral.integral_sub hInt1 hInt2, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hrpos.le).trans ?_
  rw [intervalIntegral.integral_of_le hrpos.le, intervalIntegral.integral_of_le hrpos.le]
  refine setIntegral_mono_ae_restrict (hInt1.sub hInt2).norm.1 hg_int.1 ?_
  have hne_ae : ∀ᵐ s : ℝ, s ≠ r := by
    rw [ae_iff]; simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne_ae] with s hs hne
  have hrs : 0 < r - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
  have hsR : s ∈ Icc 0 R := ⟨hs.1.le, hs.2.trans hr.2⟩
  have hi : ∀ {F : ℝ → ℝ → ℝ}, StronglyMeasurable (Function.uncurry F) → ∀ M,
      (∀ z, ‖F s z‖ ≤ M) → Integrable (fun z ↦ heatKernel (r - s) z * F s (y - z)) :=
    fun hFsm M hFb ↦ convolutionExists_of_integrable_of_ae_norm_le
      (ContinuousLinearMap.lsmul ℝ ℝ) (integrable_heatKernel hrs)
      ((hFsm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (ae_of_all _ hFb) y
  have hdiff_conv : (heatKernel (r - s) ⋆ F₁ s) y - (heatKernel (r - s) ⋆ F₂ s) y =
      (heatKernel (r - s) ⋆ fun z ↦ F₁ s z - F₂ s z) y := by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_sub (hi hF1_sm _ (hF1_bd s)) (hi hF2_sm _ (hF2_bd s))]
    congr 1; ext z; ring
  rw [hdiff_conv]
  refine norm_heatKernel_convolution_le (E := ℝ) (F := ℝ) hrs (ae_of_all _ fun z ↦ ?_) y
  dsimp only [F₁, F₂]
  rw [Real.norm_eq_abs, linForcing_eq_of_mem hsR, linForcing_eq_of_mem hsR,
    show a s z * u₁ s z + b s z - (a s z * u₂ s z + b s z) = a s z * (u₁ s z - u₂ s z) by ring]
  exact hg_bd s hs z

section PicardHelpers

variable {R Mw₀ Mdw₀ Ma Mb : ℝ} (hR : 0 < R) (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb)
  {w₀ : ℝ → ℝ} (hw₀_cd : ContDiff ℝ 1 w₀) (hw₀_bd : ∀ y, |w₀ y| ≤ Mw₀)
  (hw₀_d1 : ∀ y, |deriv w₀ y| ≤ Mdw₀) {a b : ℝ → ℝ → ℝ}
  (ha_cont : ContinuousOn (Function.uncurry a) (Icc 0 R ×ˢ univ))
  (hb_cont : ContinuousOn (Function.uncurry b) (Icc 0 R ×ˢ univ))
  (ha_bd : ∀ r ∈ Icc 0 R, ∀ y, |a r y| ≤ Ma) (hb_bd : ∀ r ∈ Icc 0 R, ∀ y, |b r y| ≤ Mb)

include hR hMa hMb hw₀_cd hw₀_bd hw₀_d1 ha_cont hb_cont ha_bd hb_bd

private lemma linHeat_c1_of_fixedPoint {Mw : ℝ} (hMw : 0 ≤ Mw) {w : ℝ → ℝ → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 R ×ˢ univ)) (hw_0 : ∀ y, w 0 y = w₀ y)
    (hw_bd : ∀ r ∈ Icc 0 R, ∀ y, |w r y| ≤ Mw) (hw_fix : ∀ r ∈ Icc 0 R, ∀ y,
      w r y = heatCauchyPotential w₀ r y + heatDuhamelPotential (linForcing R a b w) r y) :
    ∃ Lw : ℝ, 0 ≤ Lw ∧ ∀ r ∈ Icc 0 R, ContDiff ℝ 1 (w r) ∧ ∀ y, |deriv (w r) y| ≤ Lw := by
  have hMdw₀ : 0 ≤ Mdw₀ := (abs_nonneg (deriv w₀ 0)).trans (hw₀_d1 0)
  have hw₀_fd_bd := norm_fderiv_le_of_deriv_le hMdw₀ hw₀_d1
  set F := linForcing R a b w; set M_F : ℝ := Ma * Mw + Mb
  have hMF : 0 ≤ M_F := add_nonneg (mul_nonneg hMa hMw) hMb
  have hF_sm := (continuous_linForcing hR.le ha_cont hb_cont hw_cont).stronglyMeasurable
  have hF_bd : ∀ s y, ‖F s y‖ ≤ M_F := fun s y ↦ norm_linForcing_le hR.le hMa ha_bd hb_bd hw_bd s y
  obtain ⟨Cd₁, hCd₁⟩ := exists_norm_fderiv_heatDuhamelPotential_le (E := ℝ) (F := ℝ)
  set C_d : ℝ := max Cd₁ 0 * M_F * Real.sqrt R
  have hCd_nn : 0 ≤ C_d := mul_nonneg (mul_nonneg (le_max_right _ _) hMF) (Real.sqrt_nonneg _)
  refine ⟨Mdw₀ + C_d, add_nonneg hMdw₀ hCd_nn, fun r hr ↦ ?_⟩
  rcases hr.1.eq_or_lt with rfl | hrpos
  · exact (funext hw_0) ▸ ⟨hw₀_cd, fun y ↦ (hw₀_d1 y).trans (le_add_of_nonneg_right hCd_nn)⟩
  · have hF_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 r), ∀ᵐ z, ‖F s z‖ ≤ M_F :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ae_of_all _ fun z ↦ hF_bd s z
    have hcp_cd : ContDiff ℝ 1 (heatCauchyPotential w₀ r) :=
      (heatCauchyPotential_contDiff_two hrpos hw₀_bd).of_le (by norm_num)
    have hduh_cd := contDiff_heatDuhamelPotential hF_sm hF_ae hrpos
    have hslice : w r = heatCauchyPotential w₀ r + heatDuhamelPotential F r := funext (hw_fix r hr)
    refine ⟨hslice ▸ hcp_cd.add hduh_cd, fun y ↦ ?_⟩
    have hcp_d1 : |deriv (heatCauchyPotential w₀ r) y| ≤ Mdw₀ :=
      (abs_deriv_le_norm_fderiv _ y).trans (by
        rw [fderiv_heatCauchyPotential hw₀_cd hw₀_fd_bd r]
        exact norm_heatCauchyPotential_le hw₀_fd_bd r y)
    have hduh_d1 : |deriv (heatDuhamelPotential F r) y| ≤ C_d :=
      (abs_deriv_le_norm_fderiv _ y).trans ((hCd₁ hF_sm hF_ae hrpos y).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hMF) (Real.sqrt_le_sqrt hr.2)
        (Real.sqrt_nonneg _) (mul_nonneg (le_max_right _ _) hMF)))
    rw [hslice, ((hcp_cd.differentiable one_ne_zero y).hasDerivAt.add
      (hduh_cd.differentiable one_ne_zero y).hasDerivAt).deriv]
    exact (abs_add_le _ _).trans (add_le_add hcp_d1 hduh_d1)

section LipHelpers

variable {La Lb : ℝ≥0} (ha_lip : ∀ r ∈ Icc 0 R, LipschitzWith La (a r))
  (hb_lip : ∀ r ∈ Icc 0 R, LipschitzWith Lb (b r))

include ha_lip hb_lip

private lemma linHeatStep_props {Mu : ℝ} (hMu : 0 ≤ Mu) {u : ℝ → ℝ → ℝ} {Lu : ℝ≥0}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 R ×ˢ univ))
    (hu_bd : ∀ r ∈ Icc 0 R, ∀ y, |u r y| ≤ Mu) (hu_lip : ∀ r ∈ Icc 0 R, LipschitzWith Lu (u r)) :
    ContinuousOn (Function.uncurry (linHeatStep R w₀ a b u)) (Icc 0 R ×ˢ univ) ∧
    (∃ M_next : ℝ, 0 ≤ M_next ∧ ∀ r ∈ Icc 0 R, ∀ y, |linHeatStep R w₀ a b u r y| ≤ M_next) ∧
    (∃ L_next : ℝ≥0, ∀ r ∈ Icc 0 R, LipschitzWith L_next (linHeatStep R w₀ a b u r)) := by
  have hMw₀ : 0 ≤ Mw₀ := (abs_nonneg (w₀ 0)).trans (hw₀_bd 0)
  have hMdw₀ : 0 ≤ Mdw₀ := (abs_nonneg (deriv w₀ 0)).trans (hw₀_d1 0)
  have hw₀_norm : ∀ y, ‖w₀ y‖ ≤ Mw₀ := fun y ↦ (Real.norm_eq_abs _).trans_le (hw₀_bd y)
  have hw₀_lip := lipschitzWith_of_contDiff_one_deriv_le hMdw₀ hw₀_cd hw₀_d1
  set F := linForcing R a b u; set M_F : ℝ := Ma * Mu + Mb
  have hMF : 0 ≤ M_F := add_nonneg (mul_nonneg hMa hMu) hMb
  have hF_sm := (continuous_linForcing hR.le ha_cont hb_cont hu_cont).stronglyMeasurable
  have hF_bd := norm_linForcing_le hR.le hMa ha_bd hb_bd hu_bd
  have hF_lip := lipschitzWith_linForcing hR.le hMa hMu ha_bd ha_lip hb_lip hu_bd hu_lip
  obtain ⟨Cd₁, hCd₁⟩ := exists_norm_fderiv_heatDuhamelPotential_le (E := ℝ) (F := ℝ)
  set C_d : ℝ := max Cd₁ 0 * M_F * Real.sqrt R
  have hCd_nn : 0 ≤ C_d := mul_nonneg (mul_nonneg (le_max_right _ _) hMF) (Real.sqrt_nonneg _)
  refine ⟨(continuous_heatCauchyPotential hw₀_cd.continuous hw₀_norm).continuousOn.add
      (continuousOn_heatDuhamelPotential_slab_real hR (M := ⟨M_F, hMF⟩) hF_sm
        (fun r _ y ↦ hF_bd r y) (fun r _ ↦ (hF_lip r).holderWith)),
    ⟨Mw₀ + M_F * R, add_nonneg hMw₀ (mul_nonneg hMF hR.le), fun r hr y ↦
      (Real.norm_eq_abs _).symm.trans_le ((norm_add_le _ _).trans (add_le_add
        (norm_heatCauchyPotential_le hw₀_norm r y) ((norm_heatDuhamelPotential_le hr.1
          (ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ae_of_all _ (hF_bd s)) y).trans
          (mul_le_mul_of_nonneg_left hr.2 hMF))))⟩,
    ⟨Mdw₀.toNNReal + C_d.toNNReal, fun r hr ↦ ?_⟩⟩
  have hcp_lip := holderWith_one.mp (hw₀_lip.holderWith.heatCauchyPotential hw₀_cd.continuous r)
  rcases hr.1.eq_or_lt with rfl | hrpos
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [linHeatStep, heatCauchyPotential_zero, heatDuhamelPotential_zero, Pi.zero_apply,
      add_zero]
    exact (hw₀_lip.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_add_right le_rfl)) dist_nonneg)
  · have hF_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 r), ∀ᵐ z, ‖F s z‖ ≤ M_F :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ae_of_all _ (hF_bd s)
    have hduh_diff := (contDiff_heatDuhamelPotential hF_sm hF_ae hrpos).differentiable one_ne_zero
    have hduh_bd : ∀ z, ‖fderiv ℝ (heatDuhamelPotential F r) z‖ ≤ C_d := fun z ↦
      (hCd₁ hF_sm hF_ae hrpos z).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hMF) (Real.sqrt_le_sqrt hr.2)
        (Real.sqrt_nonneg _) (mul_nonneg (le_max_right _ _) hMF))
    refine hcp_lip.add (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
    simpa only [Real.dist_eq, Real.norm_eq_abs, Real.coe_toNNReal _ hCd_nn] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hduh_diff z)
        (fun z _ ↦ hduh_bd z) (mem_univ y) (mem_univ x)

private lemma linHeatSeq_props :
    (∀ n, ContinuousOn (Function.uncurry (linHeatSeq R w₀ a b n)) (Icc 0 R ×ˢ univ) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc 0 R, ∀ y, |linHeatSeq R w₀ a b n r y| ≤ M) ∧
      (∃ L : ℝ≥0, ∀ r ∈ Icc 0 R, LipschitzWith L (linHeatSeq R w₀ a b n r))) ∧
    (∀ n, ∀ r ∈ Icc 0 R, ∀ y, |linHeatSeq R w₀ a b (n + 1) r y - linHeatSeq R w₀ a b n r y| ≤
      (Ma * Mw₀ + Mb) * R * (max Ma 1 * r) ^ n / (n.factorial : ℝ)) ∧
    (∀ n y, linHeatSeq R w₀ a b n 0 y = w₀ y) := by
  have hMw₀ : 0 ≤ Mw₀ := (abs_nonneg (w₀ 0)).trans (hw₀_bd 0)
  have hMdw₀ : 0 ≤ Mdw₀ := (abs_nonneg (deriv w₀ 0)).trans (hw₀_d1 0)
  have hw₀_norm : ∀ y, ‖w₀ y‖ ≤ Mw₀ := fun y ↦ (Real.norm_eq_abs _).trans_le (hw₀_bd y)
  have hw₀_lip := lipschitzWith_of_contDiff_one_deriv_le hMdw₀ hw₀_cd hw₀_d1
  have hprops : ∀ n, ContinuousOn (Function.uncurry (linHeatSeq R w₀ a b n)) (Icc 0 R ×ˢ univ) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc 0 R, ∀ y, |linHeatSeq R w₀ a b n r y| ≤ M) ∧
      (∃ L : ℝ≥0, ∀ r ∈ Icc 0 R, LipschitzWith L (linHeatSeq R w₀ a b n r)) := fun n ↦ by
    induction n with
    | zero => exact ⟨(continuous_heatCauchyPotential hw₀_cd.continuous hw₀_norm).continuousOn,
        ⟨Mw₀, hMw₀, fun r _ y ↦ (Real.norm_eq_abs _).symm.trans_le
          (norm_heatCauchyPotential_le hw₀_norm r y)⟩,
        ⟨Mdw₀.toNNReal, fun r _ ↦
          holderWith_one.mp (hw₀_lip.holderWith.heatCauchyPotential hw₀_cd.continuous r)⟩⟩
    | succ n ih =>
      obtain ⟨hcont, ⟨_, hMn, hbd⟩, ⟨_, hlip⟩⟩ := ih
      exact linHeatStep_props hR hMa hMb hw₀_cd hw₀_bd hw₀_d1 ha_cont hb_cont ha_bd hb_bd
        ha_lip hb_lip hMn hcont hbd hlip
  set Ma' : ℝ := max Ma 1; set B₀ : ℝ := (Ma * Mw₀ + Mb) * R
  have hMa' : 0 < Ma' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨hprops, fun n ↦ ?_, fun n y ↦ ?_⟩
  · induction n with
    | zero =>
      intro r hr y
      rw [show linHeatSeq R w₀ a b (0 + 1) r y - linHeatSeq R w₀ a b 0 r y =
          heatDuhamelPotential (linForcing R a b (linHeatSeq R w₀ a b 0)) r y from
        add_sub_cancel_left _ _, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
        ← Real.norm_eq_abs]
      have hbd0 := norm_linForcing_le hR.le hMa ha_bd hb_bd fun r' _ y' ↦
        (Real.norm_eq_abs _).symm.trans_le (norm_heatCauchyPotential_le hw₀_norm r' y')
      exact (norm_heatDuhamelPotential_le (f := linForcing R a b (linHeatSeq R w₀ a b 0)) hr.1
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ae_of_all _ (hbd0 s)) y).trans
        (mul_le_mul_of_nonneg_left hr.2 (add_nonneg (mul_nonneg hMa hMw₀) hMb))
    | succ n ih =>
      intro r hr y
      rw [show linHeatSeq R w₀ a b (n + 2) r y - linHeatSeq R w₀ a b (n + 1) r y =
          heatDuhamelPotential (linForcing R a b (linHeatSeq R w₀ a b (n + 1))) r y -
          heatDuhamelPotential (linForcing R a b (linHeatSeq R w₀ a b n)) r y from
        add_sub_add_left_eq_sub _ _ _]
      obtain ⟨hcont1, ⟨_, _, hbd1⟩, -⟩ := hprops (n + 1)
      obtain ⟨hcont2, ⟨_, _, hbd2⟩, -⟩ := hprops n
      rw [← (show (∫ s in (0 : ℝ)..r, B₀ * (Ma' * ((Ma' * s) ^ n / (n.factorial : ℝ)))) =
          B₀ * (Ma' * r) ^ (n + 1) / ((n + 1).factorial : ℝ) by
        rw [intervalIntegral.integral_const_mul, integral_pow_div_factorial_mul hMa'.ne' n r,
          mul_div_assoc])]
      refine abs_heatDuhamelPotential_linForcing_sub_le hR.le hMa ha_cont hb_cont ha_bd hb_bd
        hcont1 hcont2 hbd1 hbd2 hr (Continuous.intervalIntegrable (by fun_prop) 0 r)
        (fun s hs z ↦ ?_) y
      have hsR : s ∈ Icc 0 R := ⟨hs.1.le, hs.2.trans hr.2⟩
      rw [abs_mul]
      calc |a s z| * |linHeatSeq R w₀ a b (n + 1) s z - linHeatSeq R w₀ a b n s z|
          ≤ Ma' * (B₀ * (Ma' * s) ^ n / (n.factorial : ℝ)) := mul_le_mul
            ((ha_bd s hsR z).trans (le_max_left _ _)) (ih s hsR z) (abs_nonneg _) hMa'.le
        _ = B₀ * (Ma' * ((Ma' * s) ^ n / (n.factorial : ℝ))) := by ring
  · induction n with
    | zero => exact congrFun (heatCauchyPotential_zero w₀) y
    | succ n _ =>
      simp only [linHeatSeq, linHeatStep, heatCauchyPotential_zero, heatDuhamelPotential_zero,
        Pi.zero_apply, add_zero]

private lemma linHeat_exists_fixedPoint :
    ∃ w : ℝ → ℝ → ℝ, ∃ Mw : ℝ, 0 ≤ Mw ∧ ContinuousOn (Function.uncurry w) (Icc 0 R ×ˢ univ) ∧
      (∀ y, w 0 y = w₀ y) ∧ (∀ r ∈ Icc 0 R, ∀ y, |w r y| ≤ Mw) ∧ (∀ r ∈ Icc 0 R, ∀ y,
        w r y = heatCauchyPotential w₀ r y + heatDuhamelPotential (linForcing R a b w) r y) := by
  have hMw₀ : 0 ≤ Mw₀ := (abs_nonneg (w₀ 0)).trans (hw₀_bd 0)
  have hw₀_norm : ∀ y, ‖w₀ y‖ ≤ Mw₀ := fun y ↦ (Real.norm_eq_abs _).trans_le (hw₀_bd y)
  obtain ⟨hseq_props, hdiff_bd, hseq_0⟩ := linHeatSeq_props hR hMa hMb hw₀_cd hw₀_bd hw₀_d1
    ha_cont hb_cont ha_bd hb_bd ha_lip hb_lip
  set seq := linHeatSeq R w₀ a b; set Ma' : ℝ := max Ma 1; set B₀ : ℝ := (Ma * Mw₀ + Mb) * R
  have hMa' : 0 < Ma' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB₀ : 0 ≤ B₀ := mul_nonneg (add_nonneg (mul_nonneg hMa hMw₀) hMb) hR.le
  let c : ℕ → ℝ := fun n ↦ B₀ * (Ma' * R) ^ n / (n.factorial : ℝ)
  have hc_nn : ∀ n, 0 ≤ c n := fun n ↦ by positivity
  have hc_sum : Summable c := ((Real.summable_pow_div_factorial (Ma' * R)).mul_left B₀).congr
    fun n ↦ by simp only [c, mul_div_assoc]
  have hdiff_c : ∀ n, ∀ r ∈ Icc 0 R, ∀ y, |seq (n + 1) r y - seq n r y| ≤ c n := fun n r hr y ↦
    (hdiff_bd n r hr y).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hMa'.le hr.1) (mul_le_mul_of_nonneg_left hr.2 hMa'.le) n) hB₀)
      (Nat.cast_nonneg _))
  let w : ℝ → ℝ → ℝ := fun r y ↦ seq 0 r y + ∑' n, (seq (n + 1) r y - seq n r y)
  have htend_unif : TendstoUniformlyOn
      (fun N (p : ℝ × ℝ) ↦ ∑ n ∈ Finset.range N, (seq (n + 1) p.1 p.2 - seq n p.1 p.2))
      (fun p : ℝ × ℝ ↦ ∑' n, (seq (n + 1) p.1 p.2 - seq n p.1 p.2)) atTop (Icc 0 R ×ˢ univ) :=
    tendstoUniformlyOn_tsum_nat hc_sum fun n ⟨r, y⟩ ⟨hr, _⟩ ↦
      (Real.norm_eq_abs _).trans_le (hdiff_c n r hr y)
  have hpartial_eq (N) (r y) : (∑ n ∈ Finset.range N, (seq (n + 1) r y - seq n r y)) =
      seq N r y - seq 0 r y := Finset.sum_range_sub (fun n ↦ seq n r y) N
  have hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 R ×ˢ univ) :=
    ((hseq_props 0).1.add (htend_unif.continuousOn (Frequently.of_forall fun N ↦
      ((hseq_props N).1.sub (hseq_props 0).1).congr fun ⟨r, y⟩ _ ↦
        hpartial_eq N r y))).congr fun ⟨_, _⟩ _ ↦ rfl
  have hw_unif_seq : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ r ∈ Icc 0 R, ∀ y, |seq n r y - w r y| < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp htend_unif ε hε)
    refine ⟨N, fun n hn r hr y ↦ ?_⟩
    simpa only [hpartial_eq n r y, Real.dist_eq, show (∑' k, (seq (k + 1) r y - seq k r y)) -
      (seq n r y - seq 0 r y) = w r y - seq n r y from by dsimp only [w]; ring,
      abs_sub_comm] using hN n hn (r, y) ⟨hr, mem_univ y⟩
  have hw_0 : ∀ y, w 0 y = w₀ y := fun y ↦ by simp only [w, hseq_0, sub_self, tsum_zero, add_zero]
  set Mw : ℝ := Mw₀ + ∑' n, c n
  have hw_pt : ∀ r ∈ Icc 0 R, ∀ y, Tendsto (fun N ↦ seq N r y) atTop (𝓝 (w r y)) :=
    fun r hr y ↦ ((htend_unif.tendsto_at (x := (r, y)) ⟨hr, mem_univ y⟩).const_add
      (seq 0 r y)).congr fun N ↦ by dsimp only; rw [hpartial_eq N r y, add_sub_cancel]
  have hw_bd : ∀ r ∈ Icc 0 R, ∀ y, |w r y| ≤ Mw := fun r hr y ↦
    le_of_tendsto (hw_pt r hr y).abs (Eventually.of_forall fun N ↦ by
      have hsum_le : |seq N r y - seq 0 r y| ≤ ∑' n, c n := by
        rw [← hpartial_eq N r y]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hdiff_c k r hr y)
          |>.trans (hc_sum.sum_le_tsum (Finset.range N) fun k _ ↦ hc_nn k))
      dsimp only [Mw]; rw [← sub_add_cancel (seq N r y) (seq 0 r y), add_comm Mw₀ _]
      exact (abs_add_le _ _).trans (add_le_add hsum_le
        ((Real.norm_eq_abs _).symm.trans_le (norm_heatCauchyPotential_le hw₀_norm r y))))
  have hw_fix : ∀ r ∈ Icc 0 R, ∀ y,
      w r y = heatCauchyPotential w₀ r y + heatDuhamelPotential (linForcing R a b w) r y := by
    intro r hr y
    rcases hr.1.eq_or_lt with rfl | hrpos
    · rw [hw_0, heatCauchyPotential_zero, heatDuhamelPotential_zero, Pi.zero_apply, add_zero]
    have hlim_seq := (hw_pt r hr y).comp (tendsto_add_atTop_nat 1)
    have hlim_duh : Tendsto (fun n ↦ heatDuhamelPotential (linForcing R a b (seq n)) r y)
        atTop (𝓝 (heatDuhamelPotential (linForcing R a b w) r y)) := by
      rw [Metric.tendsto_atTop]; intro δ hδ
      set ε : ℝ := δ / ((Ma + 1) * R)
      have hε : 0 < ε := div_pos hδ (mul_pos (add_pos_of_nonneg_of_pos hMa zero_lt_one) hR)
      obtain ⟨N, hN⟩ := hw_unif_seq ε hε; refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨hcont_n, ⟨_, _, hbd_n⟩, -⟩ := hseq_props n
      have hsub := abs_heatDuhamelPotential_linForcing_sub_le hR.le hMa ha_cont hb_cont ha_bd
        hb_bd hcont_n hw_cont hbd_n hw_bd hr (intervalIntegrable_const (c := Ma * ε))
        (fun s hs z ↦ by
          have hsR : s ∈ Icc 0 R := ⟨hs.1.le, hs.2.trans hr.2⟩
          rw [abs_mul]; exact mul_le_mul (ha_bd s hsR z) (hN n hn s hsR z).le (abs_nonneg _) hMa) y
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hsub
      rw [Real.dist_eq]
      refine (hsub.trans (mul_le_mul_of_nonneg_left hr.2 (mul_nonneg hMa hε.le))).trans_lt ?_
      rw [mul_assoc, mul_comm ε R]
      refine (mul_lt_mul_of_pos_right (lt_add_one Ma) (mul_pos hR hε)).trans_eq ?_
      dsimp only [ε]; field_simp [(add_pos_of_nonneg_of_pos hMa zero_lt_one).ne', hR.ne']
    exact tendsto_nhds_unique hlim_seq (tendsto_const_nhds.add hlim_duh)
  exact ⟨w, Mw, add_nonneg hMw₀ (tsum_nonneg hc_nn), hw_cont, hw_0, hw_bd, hw_fix⟩

omit hMb in
private lemma linHeat_c2_pde_of_fixedPoint {Mw Lw : ℝ} (hMw : 0 ≤ Mw) (hLw : 0 ≤ Lw)
    {w : ℝ → ℝ → ℝ} (hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 R ×ˢ univ))
    (hw_bd : ∀ r ∈ Icc 0 R, ∀ y, |w r y| ≤ Mw)
    (hw_c1 : ∀ r ∈ Icc 0 R, ContDiff ℝ 1 (w r) ∧ ∀ y, |deriv (w r) y| ≤ Lw)
    (hw_fix : ∀ r ∈ Icc 0 R, ∀ y,
      w r y = heatCauchyPotential w₀ r y + heatDuhamelPotential (linForcing R a b w) r y) :
    ∃ B₂a B₂b : ℝ, 0 ≤ B₂a ∧ 0 ≤ B₂b ∧ (∀ r ∈ Ioc 0 R, ContDiff ℝ 2 (w r)) ∧
      (∀ r ∈ Ioc 0 R, ∀ y, |deriv (deriv (w r)) y| ≤ B₂a * r ^ (-1 / 2 : ℝ) + B₂b) ∧
      (∀ r ∈ Ioo 0 R, ∀ y, DifferentiableAt ℝ (fun s ↦ w s y) r ∧
        deriv (fun s ↦ w s y) r - deriv (deriv (w r)) y = a r y * w r y + b r y) := by
  have hMdw₀ : 0 ≤ Mdw₀ := (abs_nonneg (deriv w₀ 0)).trans (hw₀_d1 0)
  have hw₀_norm : ∀ y, ‖w₀ y‖ ≤ Mw₀ := fun y ↦ (Real.norm_eq_abs _).trans_le (hw₀_bd y)
  have hw₀_lip := lipschitzWith_of_contDiff_one_deriv_le hMdw₀ hw₀_cd hw₀_d1
  have hw_lip : ∀ r ∈ Icc 0 R, LipschitzWith Lw.toNNReal (w r) := fun r hr ↦
    lipschitzWith_of_contDiff_one_deriv_le hLw (hw_c1 r hr).1 (hw_c1 r hr).2
  set F := linForcing R a b w; set M_F : ℝ := Ma * Mw + Mb
  have hF_cont := continuous_linForcing hR.le ha_cont hb_cont hw_cont
  have hF_sm := hF_cont.stronglyMeasurable
  have hF_bd := norm_linForcing_le hR.le hMa ha_bd hb_bd hw_bd
  set L_F : ℝ≥0 := La * Mw.toNNReal + Ma.toNNReal * Lw.toNNReal + Lb
  have hF_lip := lipschitzWith_linForcing hR.le hMa hMw ha_bd ha_lip hb_lip hw_bd hw_lip
  have hF_ae_R : ∀ᵐ s ∂volume.restrict (Ioo 0 R), ∀ᵐ z, ‖F s z‖ ≤ M_F :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ae_of_all _ (hF_bd s)
  have hF_holder_R : ∀ᵐ s ∂volume.restrict (Ioo 0 R), HolderWith L_F 1 (F s) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ (hF_lip s).holderWith
  obtain ⟨C_cp, hC_cp, hC_cp_bd⟩ :=
    exists_norm_laplacian_heatCauchyPotential_le (E := ℝ) (F := ℝ) (α := (1 : ℝ≥0))
  obtain ⟨Cd₂, hCd₂⟩ := exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le (E := ℝ) (F := ℝ)
    (α := (1 : ℝ≥0)) zero_lt_one
  set B₂a : ℝ := C_cp * (Mdw₀.toNNReal : ℝ); set B₂b : ℝ := max Cd₂ 0 * (L_F : ℝ) * R ^ (1 / 2 : ℝ)
  have hcp_c2 : ∀ r ∈ Ioc 0 R, ContDiff ℝ 2 (heatCauchyPotential w₀ r) := fun r hr ↦
    heatCauchyPotential_contDiff_two hr.1 hw₀_bd
  have hduh_c2 : ∀ r ∈ Ioc 0 R, ContDiff ℝ 2 (heatDuhamelPotential F r) := fun r hr ↦
    contDiff_heatDuhamelPotential_of_holderWith hF_sm
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hr.2) hF_ae_R)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hr.2) hF_holder_R)
      zero_lt_one hr.1
  have hlap_eq : ∀ r ∈ Ioc 0 R, ∀ y, deriv (deriv (w r)) y =
      Δ (heatCauchyPotential w₀ r) y + Δ (heatDuhamelPotential F r) y := fun r hr y ↦ by
    rw [← iteratedDeriv_one, ← iteratedDeriv_succ', ← laplacian_eq_iteratedDeriv_real,
      show w r = heatCauchyPotential w₀ r + heatDuhamelPotential F r from
        funext (hw_fix r (Ioc_subset_Icc_self hr))]
    exact (hcp_c2 r hr).contDiffAt.laplacian_add (hduh_c2 r hr).contDiffAt
  refine ⟨B₂a, B₂b, mul_nonneg hC_cp Mdw₀.toNNReal.coe_nonneg, mul_nonneg
    (mul_nonneg (le_max_right _ _) L_F.coe_nonneg) (Real.rpow_nonneg hR.le _),
    fun r hr ↦ (funext (hw_fix r (Ioc_subset_Icc_self hr))) ▸ (hcp_c2 r hr).add (hduh_c2 r hr),
    fun r hr y ↦ ?_, fun r hr y ↦ ?_⟩
  · have hcp_bd : |Δ (heatCauchyPotential w₀ r) y| ≤ B₂a * r ^ (-1 / 2 : ℝ) := by
      have h1 := hC_cp_bd (ae_of_all _ hw₀_norm) hw₀_lip.holderWith hr.1 y
      rw [show ((1 : ℝ≥0) : ℝ) / 2 - 1 = -1 / 2 by norm_num] at h1
      rwa [← Real.norm_eq_abs]
    have hduh_bd : |Δ (heatDuhamelPotential F r) y| ≤ B₂b := by
      rw [laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ', iteratedDeriv_one]
      exact (abs_deriv_deriv_le_norm_iteratedFDeriv_two _ y).trans ((hCd₂ hF_sm
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hr.2) hF_ae_R)
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hr.2) hF_holder_R) hr.1 y).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) L_F.coe_nonneg)
          (by rw [NNReal.coe_one]; exact Real.rpow_le_rpow hr.1.le hr.2 (by norm_num))
          (Real.rpow_nonneg hr.1.le _) (mul_nonneg (le_max_right _ _) L_F.coe_nonneg)))
    rw [hlap_eq r hr y]; exact (abs_add_le _ _).trans (add_le_add hcp_bd hduh_bd)
  · have hd_cp := hasDerivAt_heatCauchyPotential_of_ae_norm_le (ae_of_all _ hw₀_norm) hr.1 y
    have hd_duh := hasDerivAt_heatDuhamelPotential (x := y) hF_sm hF_ae_R hF_holder_R zero_lt_one
      (by norm_num) hr (hF_cont.comp (continuous_id.prodMk (continuous_const (y :=
        y)))).continuousAt
    have hd_w := (hd_cp.add hd_duh).congr_of_eventuallyEq (Filter.eventually_of_mem
      (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦ hw_fix s (Ioo_subset_Icc_self hs) y)
    refine ⟨hd_w.differentiableAt, ?_⟩
    rw [hd_w.deriv, hlap_eq r ⟨hr.1, hr.2.le⟩ y]
    dsimp only [F]; rw [linForcing_eq_of_mem (Ioo_subset_Icc_self hr)]; ring

end LipHelpers

end PicardHelpers

/-- Existence and parabolic $C^{1,2}$ regularity of the linear Cauchy problem
$\partial_r w - \partial_{yy} w = a(r, y) w + b(r, y)$ on $(0, R) \times \mathbb{R}$ with
initial value $w(0, y) = w_0(y)$, for bounded $C^1$ globally Lipschitz initial data $w_0$ and
continuous bounded spatially-Lipschitz coefficients $a, b$. -/
theorem exists_linearHeatDuhamel_sol {R : ℝ} (hR : 0 < R) {w₀ : ℝ → ℝ} (hw₀_cd : ContDiff ℝ 1 w₀)
    {Mw₀ Mdw₀ : ℝ} (hw₀_bd : ∀ y, |w₀ y| ≤ Mw₀) (hw₀_d1 : ∀ y, |deriv w₀ y| ≤ Mdw₀)
    {a b : ℝ → ℝ → ℝ} (ha_cont : ContinuousOn (Function.uncurry a) (Icc 0 R ×ˢ univ))
    (hb_cont : ContinuousOn (Function.uncurry b) (Icc 0 R ×ˢ univ))
    {Ma Mb : ℝ} (ha_bd : ∀ r ∈ Icc 0 R, ∀ y, |a r y| ≤ Ma)
    (hb_bd : ∀ r ∈ Icc 0 R, ∀ y, |b r y| ≤ Mb) {La Lb : ℝ≥0}
    (ha_lip : ∀ r ∈ Icc 0 R, LipschitzWith La (a r))
    (hb_lip : ∀ r ∈ Icc 0 R, LipschitzWith Lb (b r)) :
    ∃ w : ℝ → ℝ → ℝ, ∃ Mw Lw B₂a B₂b : ℝ,
      0 ≤ Mw ∧ 0 ≤ Lw ∧ 0 ≤ B₂a ∧ 0 ≤ B₂b ∧
      ContinuousOn (Function.uncurry w) (Icc 0 R ×ˢ univ) ∧
      (∀ y, w 0 y = w₀ y) ∧
      (∀ r ∈ Icc 0 R, ∀ y, |w r y| ≤ Mw) ∧
      (∀ r ∈ Icc 0 R, ContDiff ℝ 1 (w r) ∧ ∀ y, |deriv (w r) y| ≤ Lw) ∧
      (∀ r ∈ Ioc 0 R, ContDiff ℝ 2 (w r)) ∧
      (∀ r ∈ Ioc 0 R, ∀ y, |deriv (deriv (w r)) y| ≤ B₂a * r ^ (-1 / 2 : ℝ) + B₂b) ∧
      (∀ r ∈ Ioo 0 R, ∀ y,
        DifferentiableAt ℝ (fun s ↦ w s y) r ∧
        deriv (fun s ↦ w s y) r - deriv (deriv (w r)) y = a r y * w r y + b r y) := by
  have hMa : 0 ≤ Ma := (abs_nonneg (a 0 0)).trans (ha_bd 0 ⟨le_rfl, hR.le⟩ 0)
  have hMb : 0 ≤ Mb := (abs_nonneg (b 0 0)).trans (hb_bd 0 ⟨le_rfl, hR.le⟩ 0)
  obtain ⟨w, Mw, hMw, hw_cont, hw_0, hw_bd, hw_fix⟩ := linHeat_exists_fixedPoint hR hMa hMb
    hw₀_cd hw₀_bd hw₀_d1 ha_cont hb_cont ha_bd hb_bd ha_lip hb_lip
  obtain ⟨Lw, hLw, hw_c1⟩ := linHeat_c1_of_fixedPoint hR hMa hMb hw₀_cd hw₀_bd hw₀_d1
    ha_cont hb_cont ha_bd hb_bd hMw hw_cont hw_0 hw_bd hw_fix
  obtain ⟨B₂a, B₂b, hB₂a, hB₂b, hw_c2, hw_d2_bd, hw_pde⟩ :=
    linHeat_c2_pde_of_fixedPoint hR hMa hw₀_cd hw₀_bd hw₀_d1 ha_cont hb_cont ha_bd
      hb_bd ha_lip hb_lip hMw hLw hw_cont hw_bd hw_c1 hw_fix
  exact ⟨w, Mw, Lw, B₂a, B₂b, hMw, hLw, hB₂a, hB₂b, hw_cont, hw_0, hw_bd, hw_c1, hw_c2,
    hw_d2_bd, hw_pde⟩

end

end Papers.arxiv_2209_00100
