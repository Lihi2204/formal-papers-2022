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

public import Papers.arxiv_2209_00100.FullSystemBounds

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2209_00100.ClassicalDuhamel
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Holder
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Boundary Continuity and Direct Slab Upper Bound for the Hopf--Cole Velocity

Boundary convergence at $t \to 0^+$ of $\partial_{xx} u_\varepsilon$, $\partial_t u_\varepsilon$,
and $\psi_\varepsilon = \partial_t \varphi_\varepsilon = \varepsilon \partial_t u_\varepsilon /
u_\varepsilon$, direct finite-slab upper bound on $\partial_t \varphi_\varepsilon$ from
`IsDiffSol` and `IsFullInitAssump` without assuming `IsSmoothHopfColeSol`, and smooth past
extension `smoothPastExtend` making $\varphi_\varepsilon(t, x)$ differentiable at $t = 0$
(`arXiv:2209.00100`, Section 3).

## Main declarations

- `Papers.arxiv_2209_00100.tendsto_deriv_deriv_u_zero`,
  `Papers.arxiv_2209_00100.tendsto_deriv_t_u_zero`: joint $(t, y) \to (0^+, x_0)$ limits of
  $\partial_{xx} u_\varepsilon$ and $\partial_t u_\varepsilon$.
- `Papers.arxiv_2209_00100.hopfCole_deriv_t_upper_bound_of_initAssump`: finite-slab upper bound
  $\partial_t \varphi_\varepsilon(t, x) \le M(T)$ on $(0, T] \times \mathbb{R}$.
- `Papers.arxiv_2209_00100.initPsi`, `Papers.arxiv_2209_00100.smoothPastExtend`: initial
  Hopf--Cole velocity and smooth past extension to $t < 0$, with two-sided differentiability at
  $t = 0$ and continuity of $\partial_t \varphi_\varepsilon$ on $[0, \infty) \times \mathbb{R}$.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`),
Section 3 (`\label{sec:full}`, lines 403--453).

- `\eqref{eq:phieps}`, `\label{lm:bdphieps}` (`\eqref{bd:dtphi}`) —
  `Papers.arxiv_2209_00100.hopfCole_deriv_t_upper_bound_of_initAssump`,
  `Papers.arxiv_2209_00100.hopfCole_deriv_t_upper_bound_smoothPastExtend`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_00100

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped Convolution ENNReal Interval NNReal Topology

noncomputable section

private lemma contDiff_two_deriv_one' {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have hf' : ContDiff ℝ (1 + 1) f := hf
  exact (contDiff_succ_iff_deriv.mp hf').2.2

private lemma contDiff_two_deriv_two_cont' {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) := by
  have h1 : ContDiff ℝ (0 + 1) (deriv f) := contDiff_two_deriv_one' hf
  exact contDiff_zero.mp (contDiff_succ_iff_deriv.mp h1).2.2

private lemma norm_fderiv_le_of_abs_deriv_le {f : ℝ → ℝ} {x B : ℝ} (hB : 0 ≤ B)
    (h : |deriv f x| ≤ B) : ‖fderiv ℝ f x‖ ≤ B :=
  ContinuousLinearMap.opNorm_le_bound _ hB fun v ↦ by
    nth_rw 1 [← mul_one v, ← smul_eq_mul v 1]
    rw [map_smul, fderiv_apply_one_eq_deriv, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg v)

private lemma deriv_deriv_add_of_contDiff {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    deriv (deriv (f + g)) x = deriv (deriv f) x + deriv (deriv g) x := by
  have h1 : deriv (f + g) = fun y ↦ deriv f y + deriv g y := funext fun y ↦
    (((hf.differentiable (by norm_num) y).hasDerivAt).add
      ((hg.differentiable (by norm_num) y).hasDerivAt)).deriv
  rw [h1]
  exact (((contDiff_two_deriv_one' hf).differentiable one_ne_zero x).hasDerivAt.add
    ((contDiff_two_deriv_one' hg).differentiable one_ne_zero x).hasDerivAt).deriv

private lemma deriv_deriv_const_mul_of_contDiff {c : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (x : ℝ) :
    deriv (deriv (c • f)) x = c * deriv (deriv f) x := by
  have h1 : deriv (c • f) = fun y ↦ c * deriv f y := funext fun y ↦
    ((hf.differentiable (by norm_num) y).hasDerivAt.const_mul c).deriv
  rw [h1]
  exact ((contDiff_two_deriv_one' hf).differentiable one_ne_zero x).hasDerivAt.const_mul c |>.deriv

private lemma initAssump_data {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ}
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) :
    0 < ε ∧ 0 < μ ∧ 0 < C₀ ∧ ContDiff ℝ 2 u₀ ∧ ContDiff ℝ 2 v₀ ∧
      (∀ x, 0 < u₀ x) ∧ (∀ x, u₀ x ≤ C₀ / ε) ∧
      (∀ x, 0 < v₀ x) ∧ (∀ x, v₀ x ≤ Real.exp C₀) ∧
      (∃ Lu : ℝ≥0, LipschitzWith Lu u₀) ∧ (∃ Lv : ℝ≥0, LipschitzWith Lv v₀) := by
  have ⟨hε, hμ, hC₀, hu₀_cd, hv₀_cd, hu₀_bd, _, _, hv₀_pos, _, _, _, _, hw₀_bd⟩ := hAssump
  obtain ⟨hLu, hLv⟩ := initAssump_lipschitz hAssump
  refine ⟨hε, hμ, hC₀, hu₀_cd, hv₀_cd, fun x ↦ (hu₀_bd x).1,
    fun x ↦ (le_div_iff₀' hε).mpr (hu₀_bd x).2, hv₀_pos, fun x ↦ ?_, hLu, hLv⟩
  have hw₀_abs : |Real.log (v₀ x)| ≤ C₀ := by
    linarith [hw₀_bd x, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) x)]
  rw [← Real.exp_log (hv₀_pos x)]
  exact Real.exp_le_exp.mpr (abs_le.mp hw₀_abs).2

private lemma continuousOn_intervalIntegral_lip' {T B : ℝ} {L : ℝ≥0} (hT : 0 < T) (hB : 0 ≤ B)
    {w : ℝ → ℝ → ℝ} (hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ univ))
    (hw_bd : ∀ s ∈ Icc 0 T, ∀ x, 0 ≤ w s x ∧ w s x ≤ B)
    (hw_lip : ∀ s ∈ Icc 0 T, LipschitzWith L (w s)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, w s p.2) (Icc 0 T ×ˢ univ) := by
  have hw_slice : ∀ x, ContinuousOn (fun s ↦ w s x) (Icc 0 T) := fun x ↦
    hw_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨hs, mem_univ x⟩
  have hw_int : ∀ x {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T →
      IntervalIntegrable (fun s ↦ w s x) volume a b := fun x {a b} ha hb ↦
    ((hw_slice x).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  rw [Metric.continuousOn_iff]
  intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩ δ hδ
  set D : ℝ := B + T * (L : ℝ) + 1
  have hD : 0 < D := by positivity
  refine ⟨δ / D, div_pos hδ hD, fun ⟨t, x⟩ ⟨ht, _⟩ hdist ↦ ?_⟩
  have h1 : |(∫ s in (0 : ℝ)..t, w s x) - (∫ s in (0 : ℝ)..t₀, w s x)| ≤ B * |t - t₀| := by
    rw [intervalIntegral.integral_interval_sub_left
      (hw_int x ⟨le_rfl, hT.le⟩ ht) (hw_int x ⟨le_rfl, hT.le⟩ ht₀), ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs' : s ∈ Icc 0 T := uIcc_subset_Icc ht₀ ht (uIoc_subset_uIcc hs)
    rw [Real.norm_eq_abs, abs_of_nonneg (hw_bd s hs' x).1]
    exact (hw_bd s hs' x).2
  have h2 : |(∫ s in (0 : ℝ)..t₀, w s x) - (∫ s in (0 : ℝ)..t₀, w s x₀)| ≤
      T * (L : ℝ) * |x - x₀| := by
    rw [← intervalIntegral.integral_sub (hw_int x ⟨le_rfl, hT.le⟩ ht₀)
      (hw_int x₀ ⟨le_rfl, hT.le⟩ ht₀), ← Real.norm_eq_abs]
    have hmono : (∫ s in (0 : ℝ)..t₀, ‖w s x - w s x₀‖) ≤
        ∫ _ in (0 : ℝ)..t₀, (L : ℝ) * |x - x₀| := by
      refine intervalIntegral.integral_mono_on ht₀.1
        ((hw_int x ⟨le_rfl, hT.le⟩ ht₀).sub (hw_int x₀ ⟨le_rfl, hT.le⟩ ht₀)).norm
        intervalIntegrable_const fun s hs ↦ ?_
      rw [Real.norm_eq_abs]
      simpa [Real.dist_eq] using (hw_lip s ⟨hs.1, hs.2.trans ht₀.2⟩).dist_le_mul x x₀
    refine (intervalIntegral.norm_integral_le_integral_norm ht₀.1).trans (hmono.trans ?_)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    calc t₀ * ((L : ℝ) * |x - x₀|) ≤ T * ((L : ℝ) * |x - x₀|) :=
          mul_le_mul_of_nonneg_right ht₀.2 (by positivity)
      _ = T * (L : ℝ) * |x - x₀| := by ring
  have ht_d : |t - t₀| < δ / D := (le_max_left _ _).trans_lt hdist
  have hx_d : |x - x₀| < δ / D := (le_max_right _ _).trans_lt hdist
  rw [Real.dist_eq]
  dsimp only
  calc |(∫ s in (0 : ℝ)..t, w s x) - (∫ s in (0 : ℝ)..t₀, w s x₀)|
      ≤ |(∫ s in (0 : ℝ)..t, w s x) - (∫ s in (0 : ℝ)..t₀, w s x)| +
          |(∫ s in (0 : ℝ)..t₀, w s x) - (∫ s in (0 : ℝ)..t₀, w s x₀)| := abs_sub_le _ _ _
    _ ≤ B * |t - t₀| + T * (L : ℝ) * |x - x₀| := add_le_add h1 h2
    _ ≤ B * (δ / D) + T * (L : ℝ) * (δ / D) :=
        add_le_add (mul_le_mul_of_nonneg_left ht_d.le hB)
          (mul_le_mul_of_nonneg_left hx_d.le (by positivity))
    _ < D * (δ / D) := by have h0 : 0 < δ / D := div_pos hδ hD; dsimp only [D]; nlinarith
    _ = δ := mul_div_cancel₀ δ hD.ne'

private lemma exists_duhamel_repr_of_initAssump {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T : ℝ} (hT : 0 < T) :
    let Mu := C₀ / ε
    let Mv := Real.exp C₀
    let R := ε * T
    let U_max := Mu * Real.exp (max (Mv - μ) 0 * T / ε) + 1
    let K := (Mv + |μ|) / ε ^ 2 + 1
    ∃ (ũ : ℝ → ℝ → ℝ) (Lip_u Lip_F : ℝ≥0),
      StronglyMeasurable (Function.uncurry ũ) ∧
      ContinuousOn (Function.uncurry ũ) (Icc 0 R ×ˢ univ) ∧
      (∀ x, ũ 0 x = u₀ x) ∧
      (∀ r ∈ Icc 0 R, ∀ x, 0 ≤ ũ r x ∧ ũ r x ≤ U_max) ∧
      (∀ r ∈ Icc 0 R, LipschitzWith Lip_u (ũ r)) ∧
      (∀ s ∈ Icc 0 R, HolderWith Lip_F 1 (clampedForcing ε μ K U_max v₀ ũ s)) ∧
      (∀ r ∈ Ioc 0 R, ∀ x, ũ r x = Real.exp (-K * r) * (heatCauchyPotential u₀ r x +
        heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r x)) ∧
      (∀ t ∈ Icc 0 T, ∀ x, u t x = ũ (ε * t) x) := by
  intro Mu Mv R U_max K
  obtain ⟨hε, _, _, hu₀_cd, hv₀_cd, hu₀_pos, hu₀_le, hv₀_pos, hv₀_le, ⟨Lu, hLu⟩, ⟨Lv, hLv⟩⟩ :=
    initAssump_data hAssump
  have hu₀_nn : ∀ x, 0 ≤ u₀ x := fun x ↦ (hu₀_pos x).le
  have hv₀_nn : ∀ x, 0 ≤ v₀ x := fun x ↦ (hv₀_pos x).le
  have hR : 0 < R := mul_pos hε hT
  have hU0 : 0 ≤ U_max := by dsimp only [U_max, Mu]; positivity
  have hKpos : 0 < K := by dsimp only [K, Mv]; positivity
  set M_F : ℝ := Real.exp (K * R) * (2 * K * U_max)
  have hu₀_norm : ∀ y, ‖u₀ y‖ ≤ Mu := fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu₀_nn y)]; exact hu₀_le y
  obtain ⟨ũ, hũ_sm, hũ_bd0, hũ_0, hũ_fix⟩ := exists_slab_duhamel_limit hT hε hu₀_cd.continuous
    hu₀_nn hu₀_le hv₀_cd.continuous hv₀_nn hv₀_le
  obtain ⟨Lip_u, Lip_F, hũ_lip, hF_lip, hũ_cont⟩ := slab_duhamel_lipschitz hT hε hu₀_cd.continuous
    hu₀_nn hu₀_le hLu hv₀_cd.continuous hv₀_nn hv₀_le hLv hũ_sm hũ_0 hũ_fix
  obtain ⟨hũ_bd, hũ_pde⟩ := slab_duhamel_pde_unclamped hT hε hu₀_nn hu₀_le
    hv₀_cd.continuous hv₀_nn hv₀_le hũ_sm hũ_cont hũ_0 hũ_bd0 hF_lip hũ_fix
  let F : ℝ → ℝ → ℝ := clampedForcing ε μ K U_max v₀ ũ
  have hF_sm : StronglyMeasurable (Function.uncurry F) :=
    stronglyMeasurable_clampedForcing hv₀_cd.continuous hũ_sm
  have hF_bd : ∀ s ∈ Icc 0 R, ∀ y, ‖F s y‖ ≤ M_F := fun s hs y ↦
    (clampedForcing_bd (μ := μ) (R := R) hε hU0 hv₀_nn hv₀_le ũ hs y).2.2
  let u_T : ℝ → ℝ → ℝ := fun t x ↦ ũ (ε * t) x
  let v_T : ℝ → ℝ → ℝ := fun t x ↦ v₀ x * Real.exp (-∫ s in (0 : ℝ)..t, u_T s x)
  have hu_T_cont : ContinuousOn (Function.uncurry u_T) (Icc 0 T ×ˢ univ) :=
    hũ_cont.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
      fun ⟨t, x⟩ ⟨ht, _⟩ ↦ ⟨⟨mul_nonneg hε.le ht.1, mul_le_mul_of_nonneg_left ht.2 hε.le⟩,
        mem_univ x⟩
  have hu_T_slice : ∀ x, ContinuousOn (fun s ↦ u_T s x) (Icc 0 T) := fun x ↦
    hu_T_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, mem_univ x⟩
  have hu_T_int : ∀ x {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T →
      IntervalIntegrable (fun s ↦ u_T s x) volume a b := fun x {a b} ha hb ↦
    ((hu_T_slice x).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hv_T_cont : ContinuousOn (Function.uncurry v_T) (Icc 0 T ×ˢ univ) := by
    have hI_cont := continuousOn_intervalIntegral_lip' hT hU0 hu_T_cont
      (fun s hs x ↦ hũ_bd (ε * s) ⟨mul_nonneg hε.le hs.1, mul_le_mul_of_nonneg_left hs.2 hε.le⟩ x)
      (fun s hs ↦ hũ_lip (ε * s) ⟨mul_nonneg hε.le hs.1, mul_le_mul_of_nonneg_left hs.2 hε.le⟩)
    exact (hv₀_cd.continuous.comp continuous_snd).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn hI_cont.neg)
  have hũ_slice : ∀ r ∈ Icc 0 R, ũ r = Real.exp (-K * r) •
      (heatCauchyPotential u₀ r + heatDuhamelPotential F r) := fun r hr ↦ funext fun x ↦ by
    rcases hr.1.eq_or_lt with rfl | hrpos
    · simp [hũ_0 x, heatCauchyPotential_zero, heatDuhamelPotential_zero]
    · exact hũ_fix r ⟨hrpos, hr.2⟩ x
  have hcp_cd : ∀ r ∈ Icc 0 R, ContDiff ℝ 2 (heatCauchyPotential u₀ r) := fun r hr ↦ by
    rcases hr.1.eq_or_lt with rfl | hrpos
    · simpa [heatCauchyPotential_zero] using hu₀_cd
    · rw [heatCauchyPotential_eq_convolution_fun u₀ hrpos]
      exact (contDiff_heatKernel_convolution hrpos
        (ae_of_all _ hu₀_norm)).of_le (by simp)
  have hduh_cd : ∀ r ∈ Icc 0 R, ContDiff ℝ 2 (heatDuhamelPotential F r) := fun r hr ↦ by
    rcases hr.1.eq_or_lt with rfl | hrpos
    · rw [heatDuhamelPotential_zero]; exact contDiff_const (c := (0 : ℝ))
    · exact contDiff_heatDuhamelPotential_of_holderWith hF_sm
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ae_of_all _ fun y ↦
          hF_bd s ⟨hs.1.le, hs.2.le.trans hr.2⟩ y)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
          hF_lip s ⟨hs.1.le, hs.2.le.trans hr.2⟩) zero_lt_one hrpos
  obtain ⟨C₂, _, hC₂⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := ℝ) 2 (by norm_num : (0:ℝ) ≤ 1)
  obtain ⟨Cd₂, hCd₂⟩ :=
    exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le (E := ℝ) (F := ℝ) (α := 1) zero_lt_one
  set B₂a : ℝ := (Lu : ℝ) * C₂ * ε ^ (-1 / 2 : ℝ)
  set B₂b : ℝ := max Cd₂ 0 * (Lip_F : ℝ) * R ^ (1 / 2 : ℝ)
  have hI_cd : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 fun y ↦ ∫ s in (0 : ℝ)..t, u_T s y := fun t ht ↦ by
    let bound : ℕ → ℝ → ℝ := fun k s ↦
      if k = 0 then U_max else if k = 1 then (Lip_u : ℝ) else B₂a * s ^ (-1 / 2 : ℝ) + B₂b
    refine contDiff_intervalIntegral (μ := volume) (a := (0 : ℝ)) (b := t) (N := 2) (u := u_T)
      ?_ ?_ (bound := bound) ?_ ?_
    · rw [uIoc_of_le ht.1.le, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hεs : ε * s ∈ Icc 0 R := ⟨mul_nonneg hε.le hs.1.le,
        mul_le_mul_of_nonneg_left (hs.2.le.trans ht.2.le) hε.le⟩
      rw [show u_T s = ũ (ε * s) from rfl, hũ_slice _ hεs]
      exact contDiff_const.smul ((hcp_cd _ hεs).add (hduh_cd _ hεs))
    · intro k hk y
      have hmeas_cp := aestronglyMeasurable_iteratedFDeriv_heatCauchy_slice (t := t) hε ht.1
        hu₀_cd.continuous hu₀_norm k y
      have hmeas_duh := aestronglyMeasurable_iteratedFDeriv_heatDuhamel_slice hε ht.1 ht.2.le
        hF_sm hF_bd hF_lip hk y
      have hmeas_exp : AEStronglyMeasurable (fun s ↦ Real.exp (-K * (ε * s)))
          (volume.restrict (Ι 0 t)) :=
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.mul continuous_id))).aestronglyMeasurable
      refine (hmeas_exp.smul (hmeas_cp.add hmeas_duh)).congr ?_
      rw [uIoc_of_le ht.1.le, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hεs : ε * s ∈ Icc 0 R := ⟨mul_nonneg hε.le hs.1.le,
        mul_le_mul_of_nonneg_left (hs.2.le.trans ht.2.le) hε.le⟩
      have h1 : ContDiffAt ℝ k (heatCauchyPotential u₀ (ε * s)) y :=
        ((hcp_cd _ hεs).of_le (show (k : WithTop ℕ∞) ≤ 2 by exact_mod_cast hk)).contDiffAt
      have h2 : ContDiffAt ℝ k (heatDuhamelPotential F (ε * s)) y :=
        ((hduh_cd _ hεs).of_le (show (k : WithTop ℕ∞) ≤ 2 by exact_mod_cast hk)).contDiffAt
      have hsum : ContDiffAt ℝ k
          (heatCauchyPotential u₀ (ε * s) + heatDuhamelPotential F (ε * s)) y := h1.add h2
      have hslice : u_T s = Real.exp (-K * (ε * s)) •
          (heatCauchyPotential u₀ (ε * s) + heatDuhamelPotential F (ε * s)) := hũ_slice _ hεs
      rw [hslice, iteratedFDeriv_const_smul_apply hsum, iteratedFDeriv_add_apply h1 h2]
      rfl
    · intro k hk
      interval_cases k
      · simp [bound, intervalIntegrable_const]
      · simp [bound, intervalIntegrable_const]
      · dsimp only [bound]
        simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
        exact ((intervalIntegral.intervalIntegrable_rpow' (r := -1 / 2)
          (by norm_num)).const_mul _).add intervalIntegrable_const
    · intro k hk
      rw [uIoc_of_le ht.1.le, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs y
      have hεs : 0 < ε * s := mul_pos hε hs.1
      have hεs_le : ε * s ≤ R := mul_le_mul_of_nonneg_left (hs.2.le.trans ht.2.le) hε.le
      have hεs_cc : ε * s ∈ Icc 0 R := ⟨hεs.le, hεs_le⟩
      interval_cases k
      · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (hũ_bd _ hεs_cc y).1]
        exact (hũ_bd _ hεs_cc y).2
      · rw [norm_iteratedFDeriv_one]
        exact norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (hũ_lip _ hεs_cc)
      · have h1 : ContDiffAt ℝ (2 : ℕ) (heatCauchyPotential u₀ (ε * s)) y :=
          (hcp_cd _ hεs_cc).contDiffAt
        have h2 : ContDiffAt ℝ (2 : ℕ) (heatDuhamelPotential F (ε * s)) y :=
          (hduh_cd _ hεs_cc).contDiffAt
        have hsum : ContDiffAt ℝ (2 : ℕ)
            (heatCauchyPotential u₀ (ε * s) + heatDuhamelPotential F (ε * s)) y := h1.add h2
        have hexp1 : Real.exp (-K * (ε * s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hKpos.le) hεs.le)
        rw [show u_T s = Real.exp (-K * (ε * s)) •
          (heatCauchyPotential u₀ (ε * s) + heatDuhamelPotential F (ε * s)) from hũ_slice _ hεs_cc,
          iteratedFDeriv_const_smul_apply (i := 2) hsum,
          iteratedFDeriv_add_apply (i :=
            2) h1 h2, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine (mul_le_of_le_one_left (norm_nonneg _) hexp1).trans ((norm_add_le _ _).trans ?_)
        have hb_cp : ‖iteratedFDeriv ℝ 2 (heatCauchyPotential u₀ (ε * s)) y‖ ≤
            B₂a * s ^ (-1 / 2 : ℝ) := by
          rw [heatCauchyPotential_eq_convolution_fun u₀ hεs]
          have ha := norm_iteratedFDeriv_heatKernel_convolution_le_of_holderWith (E := ℝ) (F := ℝ)
            hεs (ae_of_all _ hu₀_norm) hLu.holderWith two_ne_zero y
          have hb := mul_le_mul_of_nonneg_left (hC₂ (ε * s) hεs) Lu.coe_nonneg
          have hexp : ((1 : ℝ) - (2 : ℕ)) / 2 = -1 / 2 := by norm_num
          rw [hexp, Real.mul_rpow hε.le hs.1.le] at hb
          calc ‖iteratedFDeriv ℝ 2 (heatKernel (ε * s) ⋆ u₀) y‖
              ≤ (Lu : ℝ) * (C₂ * (ε ^ (-1 / 2 : ℝ) * s ^ (-1 / 2 : ℝ))) := ha.trans hb
            _ = B₂a * s ^ (-1 / 2 : ℝ) := by dsimp only [B₂a]; ring
        have hb_duh : ‖iteratedFDeriv ℝ 2 (heatDuhamelPotential F (ε * s)) y‖ ≤ B₂b := by
          have hF_ae : ∀ᵐ r' ∂volume.restrict (Ioo 0 (ε * s)), ∀ᵐ z, ‖F r' z‖ ≤ M_F :=
            ae_restrict_of_forall_mem measurableSet_Ioo fun r' hr' ↦ ae_of_all _ fun z ↦
              hF_bd r' ⟨hr'.1.le, hr'.2.le.trans hεs_le⟩ z
          have hF_lip_ae : ∀ᵐ r' ∂volume.restrict (Ioo 0 (ε * s)), HolderWith Lip_F 1 (F r') :=
            ae_restrict_of_forall_mem measurableSet_Ioo fun r' hr' ↦
              hF_lip r' ⟨hr'.1.le, hr'.2.le.trans hεs_le⟩
          have ha := hCd₂ hF_sm hF_ae hF_lip_ae hεs y
          have hb := Real.rpow_le_rpow hεs.le hεs_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
          simp only [NNReal.coe_one] at ha
          exact ha.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) Lip_F.coe_nonneg)
            hb (Real.rpow_nonneg hεs.le _) (by positivity))
        dsimp only [bound]
        simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
        exact add_le_add hb_cp hb_duh
  have hsol_on : IsDiffSolOn T ε μ u₀ v₀ u_T v_T := by
    refine ⟨hu_T_cont, hv_T_cont, fun x ↦ ⟨by simp [u_T, hũ_0], by simp [v_T]⟩,
      ⟨max U_max Mv, fun t ht x ↦ ?_⟩, fun t ht x ↦ ?_⟩
    · have hεt : ε * t ∈ Icc 0 R := ⟨mul_nonneg hε.le ht.1, mul_le_mul_of_nonneg_left ht.2 hε.le⟩
      have hu_abs : |u_T t x| ≤ U_max := by
        rw [abs_of_nonneg (hũ_bd _ hεt x).1]; exact (hũ_bd _ hεt x).2
      have hv_nn : 0 ≤ v_T t x := mul_nonneg (hv₀_nn x) (Real.exp_pos _).le
      have hv_le : v_T t x ≤ Mv := by
        have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, u_T s x :=
          intervalIntegral.integral_nonneg ht.1 fun s hs ↦
            (hũ_bd _ ⟨mul_nonneg hε.le hs.1,
              mul_le_mul_of_nonneg_left (hs.2.trans ht.2) hε.le⟩ x).1
        exact (mul_le_of_le_one_right (hv₀_nn x) (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr hint_nn))).trans (hv₀_le x)
      exact ⟨hu_abs.trans (le_max_left _ _),
        (by rw [abs_of_nonneg hv_nn]; exact hv_le : |v_T t x| ≤ Mv).trans (le_max_right _ _)⟩
    · have hεt : ε * t ∈ Ioo 0 R := ⟨mul_pos hε ht.1, mul_lt_mul_of_pos_left ht.2 hε⟩
      obtain ⟨hdu_tilde, hcd_tilde, hpde_tilde⟩ := hũ_pde (ε * t) hεt x
      have hdu : HasDerivAt (fun s ↦ u_T s x) (ε * deriv (fun r ↦ ũ r x) (ε * t)) t := by
        have hc := hdu_tilde.hasDerivAt.comp t ((hasDerivAt_id t).const_mul ε)
        simpa [Function.comp_def, u_T, mul_comm, mul_one] using hc
      have hI_deriv : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, u_T r x) (u_T t x) t :=
        intervalIntegral.integral_hasDerivAt_right (hu_T_int x ⟨le_rfl, hT.le⟩ ⟨ht.1.le, ht.2.le⟩)
          (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
            (((hu_T_slice x).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
            (Ioo_mem_nhds ht.1 ht.2))
          ((hu_T_slice x).continuousAt (Icc_mem_nhds ht.1 ht.2))
      have hdv : HasDerivAt (fun s ↦ v_T s x) (-(u_T t x * v_T t x)) t := by
        have hd := (hI_deriv.neg.exp).const_mul (v₀ x)
        refine hd.congr_deriv ?_; dsimp only [v_T]; simp only [Pi.neg_apply]; ring
      have hv_cd : ContDiffAt ℝ 2 (v_T t) x := (hv₀_cd.mul (hI_cd t ht).neg.exp).contDiffAt
      refine ⟨hdu.differentiableAt, hcd_tilde, hdv.differentiableAt, hv_cd, ?_, hdv.deriv⟩
      have hv_eq : v₀ x * Real.exp (-(ε⁻¹ * ∫ r' in (0 : ℝ)..(ε * t), ũ r' x)) = v_T t x := by
        have hch : (∫ s in (0 : ℝ)..t, u_T s x) = ε⁻¹ * ∫ r' in (0 : ℝ)..(ε * t), ũ r' x := by
          simpa [u_T, smul_eq_mul, mul_zero] using
            intervalIntegral.integral_comp_mul_left (fun r' ↦ ũ r' x) hε.ne' (a := (0 : ℝ)) (b := t)
        simp only [v_T, hch]
      rw [hdu.deriv]
      calc ε * deriv (fun r ↦ ũ r x) (ε * t) - ε * deriv (deriv (ũ (ε * t))) x
          = ε * (deriv (fun r ↦ ũ r x) (ε * t) - deriv (deriv (ũ (ε * t))) x) := by ring
        _ = ε * (ε⁻¹ ^ 2 * ũ (ε * t) x *
              (v₀ x * Real.exp (-(ε⁻¹ * ∫ r' in (0 : ℝ)..(ε * t), ũ r' x)) - μ)) := by
            rw [hpde_tilde]
        _ = ε⁻¹ * u_T t x * (v_T t x - μ) := by rw [hv_eq]; dsimp only [u_T]; field_simp [hε.ne']
  exact ⟨ũ, Lip_u, Lip_F, hũ_sm, hũ_cont, hũ_0, hũ_bd, hũ_lip, hF_lip, hũ_fix,
    fun t ht x ↦ (eq_of_isDiffSolOn hT hε (h.isDiffSolOn hT) hsol_on t ht x).1⟩

/-! ### Part 1: Joint $t \to 0^+$ limits of $\partial_{xx} u$ and $\partial_t u$ -/

private lemma integrable_iteratedFDeriv_heatKernel_smulRight {r M : ℝ} (hr : 0 < r)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_bd : ∀ y, |g y| ≤ M) (m : ℕ) (x : ℝ) :
    Integrable fun z : ℝ ↦ (iteratedFDeriv ℝ m (heatKernel r : ℝ → ℝ) z).smulRight (g (x - z)) := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦
      (iteratedFDeriv ℝ m (heatKernel r : ℝ → ℝ) z).smulRight (g (x - z))) := by
    refine Continuous.aestronglyMeasurable ?_
    have hk : Continuous (iteratedFDeriv ℝ m (heatKernel r : ℝ → ℝ)) :=
      (contDiff_heatKernel (E := ℝ) r).continuous_iteratedFDeriv le_top
    have hg' : Continuous fun z : ℝ ↦ g (x - z) := hg_cont.comp (continuous_const.sub continuous_id)
    exact (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m ↦ ℝ) ℝ).continuous₂.comp
      (hk.prodMk hg')
  refine ((integrable_iteratedFDeriv_heatKernel (E := ℝ) hr m).norm.mul_const M).mono' hmeas
    (ae_of_all _ fun z ↦ ?_)
  rw [ContinuousMultilinearMap.norm_smulRight, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hg_bd _) (norm_nonneg _)

private lemma deriv_deriv_heatCauchyPotential_eq_integral {r M : ℝ} (hr : 0 < r)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_bd : ∀ y, |g y| ≤ M) (y : ℝ) :
    deriv (deriv (heatCauchyPotential g r)) y =
      ∫ z : ℝ, (iteratedFDeriv ℝ 2 (heatKernel r : ℝ → ℝ) z (fun _ ↦ 1)) * g (y - z) := by
  have hg_norm : ∀ z, ‖g z‖ ≤ M := fun z ↦ by rw [Real.norm_eq_abs]; exact hg_bd z
  rw [← iteratedDeriv_one, ← iteratedDeriv_succ', iteratedDeriv_eq_iteratedFDeriv,
    heatCauchyPotential_eq_convolution_fun g hr,
    iteratedFDeriv_heatKernel_convolution hr hg_cont.aestronglyMeasurable (ae_of_all _ hg_norm) 2 y]
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ) ℝ (fun _ ↦ 1)
  have hint := integrable_iteratedFDeriv_heatKernel_smulRight hr hg_cont hg_bd 2 y
  change L (∫ z : ℝ, (iteratedFDeriv ℝ 2 (heatKernel r : ℝ → ℝ) z).smulRight (g (y - z))) = _
  rw [← L.integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [L, ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.smulRight_apply,
    smul_eq_mul]

private lemma deriv_heatCauchyPotential_eq {g : ℝ → ℝ} {M : ℝ} (hg : ContDiff ℝ 1 g)
    (hM : ∀ y, |deriv g y| ≤ M) (r : ℝ) :
    deriv (heatCauchyPotential g r) = heatCauchyPotential (deriv g) r := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hfd_bd : ∀ y, ‖fderiv ℝ g y‖ ≤ M := fun y ↦ norm_fderiv_le_of_abs_deriv_le hM0 (hM y)
  have hint : ∀ x, Integrable fun y : ℝ ↦
      heatKernel (1 : ℝ) y • fderiv ℝ g (x - √r • y) := fun x ↦
    integrable_heatKernel_one_smul_sub_smul_of_norm_le
      (hg.continuous_fderiv one_ne_zero) hfd_bd x _
  ext x
  rw [← fderiv_apply_one_eq_deriv, fderiv_heatCauchyPotential hg hfd_bd r, heatCauchyPotential_def,
    heatCauchyPotential_def]
  change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
    (∫ y : ℝ, heatKernel (1 : ℝ) y • fderiv ℝ g (x - √r • y)) = _
  rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).integral_comp_comm (hint x)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [smul_eq_mul]

private lemma tendsto_deriv_deriv_heatCauchyPotential_bump {u₀ : ℝ → ℝ}
    (hu₀_cd : ContDiff ℝ 2 u₀) (x₀ : ℝ) (χ : ℝ → ℝ) (hχ_cd : ContDiff ℝ 2 χ)
    (hχ_out : ∀ z, z ∉ Icc (x₀ - 2) (x₀ + 2) → χ z = 0) (hχ_eq1 : χ =ᶠ[𝓝 x₀] 1) :
    Tendsto (fun p : ℝ × ℝ ↦ deriv (deriv (heatCauchyPotential (fun z ↦ χ z * u₀ z) p.1)) p.2)
      (𝓝[Ioi 0 ×ˢ univ] (0, x₀)) (𝓝 (deriv (deriv u₀) x₀)) := by
  let g₁ : ℝ → ℝ := fun z ↦ χ z * u₀ z
  have hg₁_cd : ContDiff ℝ 2 g₁ := hχ_cd.mul hu₀_cd
  have hg₁_cd1 : ContDiff ℝ 1 g₁ := hg₁_cd.of_le one_le_two
  have hg₁_d1_cont : Continuous (deriv g₁) := hg₁_cd1.continuous_deriv le_rfl
  have hg₁_d2_cont : Continuous (deriv (deriv g₁)) := contDiff_two_deriv_two_cont' hg₁_cd
  have hg₁_out : ∀ z, z ∉ Icc (x₀ - 2) (x₀ + 2) → g₁ z = 0 := fun z hz ↦ by
    simp [g₁, hχ_out z hz]
  have hd1_out : ∀ z, z ∉ Icc (x₀ - 2) (x₀ + 2) → deriv g₁ z = 0 := fun z hz ↦ by
    have hev : g₁ =ᶠ[𝓝 z] 0 :=
      eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hz) fun y hy ↦ hg₁_out y hy
    simp [hev.deriv_eq]
  have hd2_out : ∀ z, z ∉ Icc (x₀ - 2) (x₀ + 2) → deriv (deriv g₁) z = 0 := fun z hz ↦ by
    have hev : deriv g₁ =ᶠ[𝓝 z] 0 :=
      eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hz) fun y hy ↦ hd1_out y hy
    simp [hev.deriv_eq]
  obtain ⟨M₁, hM₁_icc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg₁_d1_cont.continuousOn (s := Icc (x₀ - 2) (x₀ + 2)))
  obtain ⟨M₂, hM₂_icc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg₁_d2_cont.continuousOn (s := Icc (x₀ - 2) (x₀ + 2)))
  have hM₁ : ∀ z, |deriv g₁ z| ≤ max M₁ 0 := fun z ↦ by
    by_cases hz : z ∈ Icc (x₀ - 2) (x₀ + 2)
    · exact (Real.norm_eq_abs _ ▸ hM₁_icc z hz).trans (le_max_left _ _)
    · rw [hd1_out z hz, abs_zero]; exact le_max_right _ _
  have hM₂ : ∀ z, |deriv (deriv g₁) z| ≤ max M₂ 0 := fun z ↦ by
    by_cases hz : z ∈ Icc (x₀ - 2) (x₀ + 2)
    · exact (Real.norm_eq_abs _ ▸ hM₂_icc z hz).trans (le_max_left _ _)
    · rw [hd2_out z hz, abs_zero]; exact le_max_right _ _
  have h1_lim : Tendsto (fun p : ℝ × ℝ ↦ deriv (deriv (heatCauchyPotential g₁ p.1)) p.2)
      (𝓝[Ioi 0 ×ˢ univ] (0, x₀)) (𝓝 (deriv (deriv g₁) x₀)) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ heatCauchyPotential (deriv (deriv g₁)) p.1 p.2) :=
      continuous_heatCauchyPotential hg₁_d2_cont
        fun y ↦ by rw [Real.norm_eq_abs]; exact hM₂ y
    have hlim := ((hcont.tendsto (0, x₀)).mono_left nhdsWithin_le_nhds).congr'
      (Eventually.of_forall fun ⟨r, y⟩ ↦ by
        dsimp only
        rw [deriv_heatCauchyPotential_eq hg₁_cd1 hM₁ r,
          deriv_heatCauchyPotential_eq (contDiff_two_deriv_one' hg₁_cd) hM₂ r] :
        (fun p : ℝ × ℝ ↦ heatCauchyPotential (deriv (deriv g₁)) p.1 p.2) =ᶠ[𝓝[Ioi 0 ×ˢ univ] (0,
          x₀)]
          fun p : ℝ × ℝ ↦ deriv (deriv (heatCauchyPotential g₁ p.1)) p.2)
    simpa [heatCauchyPotential_zero] using hlim
  have h1_eq : deriv (deriv g₁) x₀ = deriv (deriv u₀) x₀ := by
    have hev : g₁ =ᶠ[𝓝 x₀] u₀ := by
      filter_upwards [hχ_eq1] with y hy
      simp only [g₁, Pi.one_apply] at hy ⊢
      rw [hy, one_mul]
    exact (Filter.EventuallyEq.deriv hev).deriv_eq
  rwa [h1_eq] at h1_lim

private lemma tendsto_deriv_deriv_heatCauchyPotential_tail {u₀ : ℝ → ℝ} {Mu : ℝ}
    (hu₀_cd : ContDiff ℝ 2 u₀) (hu₀_nn : ∀ y, 0 ≤ u₀ y) (hu₀_le : ∀ y, u₀ y ≤ Mu)
    (x₀ : ℝ) (χ : ℝ → ℝ) (hχ_cont : Continuous χ) (hχ_01 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hχ_ball : ∀ z, |z - x₀| ≤ 1 → χ z = 1) :
    Tendsto (fun p : ℝ × ℝ ↦
        deriv (deriv (heatCauchyPotential (fun z ↦ (1 - χ z) * u₀ z) p.1)) p.2)
      (𝓝[Ioi 0 ×ˢ univ] (0, x₀)) (𝓝 0) := by
  have hMu : 0 ≤ Mu := (hu₀_nn 0).trans (hu₀_le 0)
  let g₂ : ℝ → ℝ := fun z ↦ (1 - χ z) * u₀ z
  have hg₂_cont : Continuous g₂ := (continuous_const.sub hχ_cont).mul hu₀_cd.continuous
  have hg₂_bd : ∀ y, |g₂ y| ≤ Mu := fun y ↦ by
    have h1χ : 0 ≤ 1 - χ y := sub_nonneg.mpr (hχ_01 y).2
    rw [abs_mul, abs_of_nonneg h1χ, abs_of_nonneg (hu₀_nn y)]
    exact (mul_le_of_le_one_left (hu₀_nn y) (by linarith [(hχ_01 y).1])).trans (hu₀_le y)
  obtain ⟨C_k, hCk_pos, hCk⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := ℝ) 2 (α := 3) (by norm_num)
  have h2_bd : ∀ r > 0, ∀ y ∈ ball x₀ (1 / 2),
      |deriv (deriv (heatCauchyPotential g₂ r)) y| ≤ 8 * C_k * Mu * √r := by
    intro r hr y hy
    rw [deriv_deriv_heatCauchyPotential_eq_integral hr hg₂_cont hg₂_bd y, ← Real.norm_eq_abs]
    have hint_rhs : Integrable fun z : ℝ ↦ (8 * C_k * √r * Mu) * heatKernel (4 * r) z :=
      (integrable_heatKernel (by positivity)).const_mul _
    refine (norm_integral_le_of_norm_le hint_rhs (ae_of_all _ fun z ↦ ?_)).trans_eq ?_
    · rw [norm_mul, Real.norm_eq_abs]
      by_cases hz : |y - z - x₀| ≤ 1
      · have hg₂0 : g₂ (y - z) = 0 := by simp [g₂, hχ_ball (y - z) hz]
        simp only [hg₂0, norm_zero, mul_zero]
        exact mul_nonneg (by positivity) (heatKernel_pos (by positivity) z).le
      · push Not at hz
        rw [mem_ball, Real.dist_eq] at hy
        have hz_half : (1 / 2 : ℝ) ≤ |z| := by
          have := abs_sub_abs_le_abs_sub (y - z - x₀) (y - x₀)
          have hsub : y - z - x₀ - (y - x₀) = -z := by ring
          rw [hsub, abs_neg] at this
          linarith
        have hpow : (1 / 8 : ℝ) ≤ ‖z‖ ^ (3 : ℝ) := by
          rw [Real.norm_eq_abs]
          calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℝ) := by norm_num
            _ ≤ |z| ^ (3 : ℝ) := Real.rpow_le_rpow (by norm_num) hz_half (by norm_num)
        have hker : ‖iteratedFDeriv ℝ 2 (heatKernel r : ℝ → ℝ) z‖ * (1 / 8 : ℝ) ≤
            C_k * r ^ (((3 : ℝ) - 2) / 2) * heatKernel (4 * r) z := by
          refine (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans ?_
          simpa using hCk r hr z
        have hker2 : ‖iteratedFDeriv ℝ 2 (heatKernel r : ℝ → ℝ) z‖ ≤
            8 * C_k * √r * heatKernel (4 * r) z := by
          have hrp : r ^ (((3 : ℝ) - 2) / 2) = √r := by
            rw [show ((3 : ℝ) - 2) / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
          rw [hrp] at hker
          linarith
        have hmult : ‖iteratedFDeriv ℝ 2 (heatKernel r : ℝ → ℝ) z (fun _ ↦ 1)‖ ≤
            ‖iteratedFDeriv ℝ 2 (heatKernel r : ℝ → ℝ) z‖ := by
          simpa using (iteratedFDeriv ℝ 2 (heatKernel r : ℝ → ℝ) z).le_opNorm (fun _ : Fin 2 ↦ 1)
        rw [Real.norm_eq_abs]
        calc ‖iteratedFDeriv ℝ 2 (heatKernel r : ℝ → ℝ) z (fun _ ↦ 1)‖ * |g₂ (y - z)|
            ≤ (8 * C_k * √r * heatKernel (4 * r) z) * Mu :=
              mul_le_mul (hmult.trans hker2) (hg₂_bd _) (abs_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCk_pos.le)
                  (Real.sqrt_nonneg r)) (heatKernel_pos (by positivity) z).le)
          _ = 8 * C_k * √r * Mu * heatKernel (4 * r) z := by ring
    · rw [integral_const_mul, integral_heatKernel (by linarith : 0 < 4 * r), mul_one]
      ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt_lim : Tendsto (fun p : ℝ × ℝ ↦ 8 * C_k * Mu * √p.1)
      (𝓝[Ioi 0 ×ˢ univ] (0, x₀)) (𝓝 0) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ 8 * C_k * Mu * √p.1) := by fun_prop
    simpa using (hc.tendsto (0, x₀)).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsqrt_lim
  have hball_nhds : Ioi (0 : ℝ) ×ˢ ball x₀ (1 / 2) ∈ 𝓝[Ioi 0 ×ˢ univ] (0, x₀) := by
    refine Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
      ((isOpen_univ.prod isOpen_ball).mem_nhds
        ⟨mem_univ (0 : ℝ), mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩))) ?_
    rintro ⟨r, y⟩ ⟨⟨hr, _⟩, ⟨_, hy⟩⟩
    exact ⟨hr, hy⟩
  filter_upwards [hball_nhds] with ⟨r, y⟩ ⟨hr, hy⟩
  rw [Real.norm_eq_abs]
  exact h2_bd r hr y hy

private lemma tendsto_deriv_deriv_heatCauchyPotential_zero {u₀ : ℝ → ℝ} {Mu : ℝ}
    (hu₀_cd : ContDiff ℝ 2 u₀) (hu₀_nn : ∀ y, 0 ≤ u₀ y) (hu₀_le : ∀ y, u₀ y ≤ Mu) (x₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ deriv (deriv (heatCauchyPotential u₀ p.1)) p.2)
      (𝓝[Ioi 0 ×ˢ univ] (0, x₀)) (𝓝 (deriv (deriv u₀) x₀)) := by
  let χ : ℝ → ℝ := fun z ↦
    Real.smoothTransition (z - (x₀ - 2)) * Real.smoothTransition (x₀ + 2 - z)
  have hχ_cd : ContDiff ℝ 2 χ :=
    ((@Real.smoothTransition.contDiff 2).comp (contDiff_id.sub contDiff_const)).mul
      ((@Real.smoothTransition.contDiff 2).comp (contDiff_const.sub contDiff_id))
  have hχ_01 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 := fun z ↦
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one |>.trans_eq (one_mul 1)⟩
  have hχ_out : ∀ z, z ∉ Icc (x₀ - 2) (x₀ + 2) → χ z = 0 := fun z hz ↦ by
    rw [mem_Icc, not_and_or, not_le, not_le] at hz
    rcases hz with hz | hz
    · simp [χ, Real.smoothTransition.zero_of_nonpos (by linarith : z - (x₀ - 2) ≤ 0)]
    · simp [χ, Real.smoothTransition.zero_of_nonpos (by linarith : x₀ + 2 - z ≤ 0)]
  have hχ_ball : ∀ z, |z - x₀| ≤ 1 → χ z = 1 := fun z hz ↦ by
    rw [abs_le] at hz
    simp only [χ, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ z - (x₀ - 2)),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x₀ + 2 - z), mul_one]
  have hχ_eq1 : χ =ᶠ[𝓝 x₀] 1 := by
    filter_upwards [Ioo_mem_nhds (by linarith : x₀ - 1 < x₀) (by linarith : x₀ < x₀ + 1)] with z hz
    exact hχ_ball z (abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  let g₁ : ℝ → ℝ := fun z ↦ χ z * u₀ z
  let g₂ : ℝ → ℝ := fun z ↦ (1 - χ z) * u₀ z
  have hg₁_cd : ContDiff ℝ 2 g₁ := hχ_cd.mul hu₀_cd
  have hg₂_cont : Continuous g₂ := (continuous_const.sub hχ_cd.continuous).mul hu₀_cd.continuous
  have hg₁_bd : ∀ y, |g₁ y| ≤ Mu := fun y ↦ by
    rw [abs_mul, abs_of_nonneg (hχ_01 y).1, abs_of_nonneg (hu₀_nn y)]
    exact (mul_le_of_le_one_left (hu₀_nn y) (hχ_01 y).2).trans (hu₀_le y)
  have hg₂_bd : ∀ y, |g₂ y| ≤ Mu := fun y ↦ by
    have h1χ : 0 ≤ 1 - χ y := sub_nonneg.mpr (hχ_01 y).2
    rw [abs_mul, abs_of_nonneg h1χ, abs_of_nonneg (hu₀_nn y)]
    exact (mul_le_of_le_one_left (hu₀_nn y) (by linarith [(hχ_01 y).1])).trans (hu₀_le y)
  have hg₁_norm : ∀ y, ‖g₁ y‖ ≤ Mu := fun y ↦ by rw [Real.norm_eq_abs]; exact hg₁_bd y
  have hg₂_norm : ∀ y, ‖g₂ y‖ ≤ Mu := fun y ↦ by rw [Real.norm_eq_abs]; exact hg₂_bd y
  have h1_lim := tendsto_deriv_deriv_heatCauchyPotential_bump hu₀_cd x₀ χ hχ_cd hχ_out hχ_eq1
  have h2_lim := tendsto_deriv_deriv_heatCauchyPotential_tail hu₀_cd hu₀_nn hu₀_le
    x₀ χ hχ_cd.continuous hχ_01 hχ_ball
  have hsum : Tendsto (fun p : ℝ × ℝ ↦ deriv (deriv (heatCauchyPotential g₁ p.1)) p.2 +
      deriv (deriv (heatCauchyPotential g₂ p.1)) p.2)
      (𝓝[Ioi 0 ×ˢ univ] (0, x₀)) (𝓝 (deriv (deriv u₀) x₀)) := by
    simpa using h1_lim.add h2_lim
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ⟨r, y⟩ ⟨hr, _⟩
  dsimp only
  have hu₀_eq : u₀ = g₁ + g₂ := funext fun z ↦ by simp only [Pi.add_apply, g₁, g₂]; ring
  have hcp_eq : heatCauchyPotential u₀ r =
      heatCauchyPotential g₁ r + heatCauchyPotential g₂ r := funext fun z ↦ by
    rw [Pi.add_apply, hu₀_eq]
    exact heatCauchyPotential_add hg₁_cd.continuous hg₁_norm hg₂_cont hg₂_norm r z
  have hcd1 : ContDiff ℝ 2 (heatCauchyPotential g₁ r) := by
    rw [heatCauchyPotential_eq_convolution_fun g₁ hr]
    exact (contDiff_heatKernel_convolution hr (ae_of_all _ hg₁_norm)).of_le (by simp)
  have hcd2 : ContDiff ℝ 2 (heatCauchyPotential g₂ r) := by
    rw [heatCauchyPotential_eq_convolution_fun g₂ hr]
    exact (contDiff_heatKernel_convolution hr (ae_of_all _ hg₂_norm)).of_le (by simp)
  rw [hcp_eq, deriv_deriv_add_of_contDiff hcd1 hcd2 y]

/-- Joint $t \to 0^+$ limit of spatial second derivatives:
for any `IsDiffSol` arising from `IsFullInitAssump`, $\partial_{xx} u(t, y) \to u_0''(x_0)$
as $(t, y) \to (0, x_0)$ inside $(0, \infty) \times \mathbb{R}$. -/
theorem tendsto_deriv_deriv_u_zero {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) (x₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ deriv (deriv (u p.1)) p.2) (𝓝[Ioi 0 ×ˢ univ] (0, x₀))
      (𝓝 (deriv (deriv u₀) x₀)) := by
  obtain ⟨hε, _, hC₀, hu₀_cd, hv₀_cd, hu₀_pos, hu₀_le, hv₀_pos, hv₀_le, ⟨Lu, hLu⟩, ⟨Lv, hLv⟩⟩ :=
    initAssump_data hAssump
  have hu₀_nn : ∀ x, 0 ≤ u₀ x := fun x ↦ (hu₀_pos x).le
  have hv₀_nn : ∀ x, 0 ≤ v₀ x := fun x ↦ (hv₀_pos x).le
  set T : ℝ := 1
  have hT : 0 < T := zero_lt_one
  obtain ⟨ũ, Lip_u, Lip_F, hũ_sm, _, _, hũ_bd, _, hF_lip, hũ_fix, hu_eq⟩ :=
    exists_duhamel_repr_of_initAssump h hAssump hT
  set Mu : ℝ := C₀ / ε
  set Mv : ℝ := Real.exp C₀
  set R : ℝ := ε * T
  set U_max : ℝ := Mu * Real.exp (max (Mv - μ) 0 * T / ε) + 1
  set K : ℝ := (Mv + |μ|) / ε ^ 2 + 1
  have hU0 : 0 ≤ U_max := by dsimp only [U_max, Mu]; positivity
  set M_F : ℝ := Real.exp (K * R) * (2 * K * U_max)
  let F : ℝ → ℝ → ℝ := clampedForcing ε μ K U_max v₀ ũ
  have hF_sm : StronglyMeasurable (Function.uncurry F) :=
    stronglyMeasurable_clampedForcing hv₀_cd.continuous hũ_sm
  have hF_bd : ∀ s ∈ Icc 0 R, ∀ y, ‖F s y‖ ≤ M_F := fun s hs y ↦
    (clampedForcing_bd (μ := μ) (R := R) hε hU0 hv₀_nn hv₀_le ũ hs y).2.2
  have hu₀_norm : ∀ y, ‖u₀ y‖ ≤ Mu := fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu₀_nn y)]; exact hu₀_le y
  obtain ⟨Cd₂, hCd₂⟩ :=
    exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le (E := ℝ) (F := ℝ) (α := 1) zero_lt_one
  have hcp_lim : Tendsto (fun p : ℝ × ℝ ↦ deriv (deriv (heatCauchyPotential u₀ (ε * p.1))) p.2)
      (𝓝[Ioi 0 ×ˢ univ] (0, x₀)) (𝓝 (deriv (deriv u₀) x₀)) := by
    have hmap : Tendsto (fun p : ℝ × ℝ ↦ (ε * p.1, p.2))
        (𝓝[Ioi 0 ×ˢ univ] (0, x₀)) (𝓝[Ioi 0 ×ˢ univ] (0, x₀)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun p : ℝ × ℝ ↦ (ε * p.1, p.2)) := by fun_prop
        simpa using (hc.tendsto (0, x₀)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ⟨t, y⟩ ⟨ht, _⟩
        exact ⟨mul_pos hε ht, mem_univ y⟩
    exact (tendsto_deriv_deriv_heatCauchyPotential_zero hu₀_cd hu₀_nn hu₀_le x₀).comp hmap
  have hexp_lim : Tendsto (fun p : ℝ × ℝ ↦ Real.exp (-K * (ε * p.1)))
      (𝓝[Ioi 0 ×ˢ univ] (0, x₀)) (𝓝 1) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-K * (ε * p.1))) := by fun_prop
    simpa using (hc.tendsto (0, x₀)).mono_left nhdsWithin_le_nhds
  have hduh_lim : Tendsto (fun p : ℝ × ℝ ↦ deriv (deriv (heatDuhamelPotential F (ε * p.1))) p.2)
      (𝓝[Ioi 0 ×ˢ univ] (0, x₀)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound_lim : Tendsto (fun p : ℝ × ℝ ↦ max Cd₂ 0 * (Lip_F : ℝ) * (ε * p.1) ^ (1 / 2 : ℝ))
        (𝓝[Ioi 0 ×ˢ univ] (0, x₀)) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ max Cd₂ 0 * (Lip_F : ℝ) * (ε * p.1) ^ (1 / 2 : ℝ)) :=
        by fun_prop
      simpa using (hc.tendsto (0, x₀)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_lim
    have hnhds : Ioo 0 T ×ˢ (univ : Set ℝ) ∈ 𝓝[Ioi 0 ×ˢ univ] (0, x₀) := by
      refine Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
        ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hT, mem_univ x₀⟩))) ?_
      rintro ⟨t, y⟩ ⟨⟨ht_pos, _⟩, ⟨ht_lt, _⟩⟩
      exact ⟨⟨ht_pos, ht_lt⟩, mem_univ y⟩
    filter_upwards [hnhds] with ⟨t, y⟩ ⟨ht, _⟩
    have hεt : 0 < ε * t := mul_pos hε ht.1
    have hεt_le : ε * t ≤ R := mul_le_mul_of_nonneg_left ht.2.le hε.le
    have hF_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 (ε * t)), ∀ᵐ z, ‖F s z‖ ≤ M_F :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ae_of_all _ fun z ↦
        hF_bd s ⟨hs.1.le, hs.2.le.trans hεt_le⟩ z
    have hF_lip_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 (ε * t)), HolderWith Lip_F 1 (F s) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
        hF_lip s ⟨hs.1.le, hs.2.le.trans hεt_le⟩
    rw [Real.norm_eq_abs, ← iteratedDeriv_one, ← iteratedDeriv_succ',
      iteratedDeriv_eq_iteratedFDeriv]
    have hle : |iteratedFDeriv ℝ 2 (heatDuhamelPotential F (ε * t)) y (fun _ ↦ 1)| ≤
        ‖iteratedFDeriv ℝ 2 (heatDuhamelPotential F (ε * t)) y‖ := by
      rw [← Real.norm_eq_abs]
      simpa using
        (iteratedFDeriv ℝ 2 (heatDuhamelPotential F (ε * t)) y).le_opNorm (fun _ : Fin 2 ↦ 1)
    have hbd := hCd₂ hF_sm hF_ae hF_lip_ae hεt y
    simp only [NNReal.coe_one] at hbd
    refine hle.trans (hbd.trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) Lip_F.coe_nonneg)
      (Real.rpow_nonneg hεt.le _)
  have hprod_lim : Tendsto (fun p : ℝ × ℝ ↦ Real.exp (-K * (ε * p.1)) *
      (deriv (deriv (heatCauchyPotential u₀ (ε * p.1))) p.2 +
        deriv (deriv (heatDuhamelPotential F (ε * p.1))) p.2))
      (𝓝[Ioi 0 ×ˢ univ] (0, x₀)) (𝓝 (deriv (deriv u₀) x₀)) := by
    simpa using hexp_lim.mul (hcp_lim.add hduh_lim)
  refine hprod_lim.congr' ?_
  have hnhds : Ioo 0 T ×ˢ (univ : Set ℝ) ∈ 𝓝[Ioi 0 ×ˢ univ] (0, x₀) := by
    refine Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
      ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hT, mem_univ x₀⟩))) ?_
    rintro ⟨t, y⟩ ⟨⟨ht_pos, _⟩, ⟨ht_lt, _⟩⟩
    exact ⟨⟨ht_pos, ht_lt⟩, mem_univ y⟩
  filter_upwards [hnhds] with ⟨t, y⟩ ⟨ht, _⟩
  dsimp only
  have hεt : 0 < ε * t := mul_pos hε ht.1
  have hεt_le : ε * t ≤ R := mul_le_mul_of_nonneg_left ht.2.le hε.le
  have hcp_cd : ContDiff ℝ 2 (heatCauchyPotential u₀ (ε * t)) := by
    rw [heatCauchyPotential_eq_convolution_fun u₀ hεt]
    exact (contDiff_heatKernel_convolution hεt (ae_of_all _ hu₀_norm)).of_le (by simp)
  have hF_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 (ε * t)), ∀ᵐ z, ‖F s z‖ ≤ M_F :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ae_of_all _ fun z ↦
      hF_bd s ⟨hs.1.le, hs.2.le.trans hεt_le⟩ z
  have hF_lip_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 (ε * t)), HolderWith Lip_F 1 (F s) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
      hF_lip s ⟨hs.1.le, hs.2.le.trans hεt_le⟩
  have hduh_cd : ContDiff ℝ 2 (heatDuhamelPotential F (ε * t)) :=
    contDiff_heatDuhamelPotential_of_holderWith hF_sm hF_ae hF_lip_ae zero_lt_one hεt
  have hslice : u t = Real.exp (-K * (ε * t)) •
      (heatCauchyPotential u₀ (ε * t) + heatDuhamelPotential F (ε * t)) := funext fun z ↦ by
    rw [hu_eq t ⟨ht.1.le, ht.2.le⟩ z, hũ_fix (ε * t) ⟨hεt, hεt_le⟩ z]
    rfl
  rw [hslice, deriv_deriv_const_mul_of_contDiff (f := heatCauchyPotential u₀ (ε * t) +
    heatDuhamelPotential F (ε * t)) (hcp_cd.add hduh_cd) y,
    deriv_deriv_add_of_contDiff hcp_cd hduh_cd y]

/-- Joint $t \to 0^+$ limit of time derivatives:
$\partial_t u(t, y) \to \varepsilon u_0''(x_0) + \varepsilon^{-1} u_0(x_0) (v_0(x_0) - \mu)$
as $(t, y) \to (0, x_0)$ inside $(0, \infty) \times \mathbb{R}$. -/
theorem tendsto_deriv_t_u_zero {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) (x₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u s p.2) p.1) (𝓝[Ioi 0 ×ˢ univ] (0, x₀))
      (𝓝 (ε * deriv (deriv u₀) x₀ + ε⁻¹ * u₀ x₀ * (v₀ x₀ - μ))) := by
  have hu_lim : Tendsto (fun p : ℝ × ℝ ↦ u p.1 p.2) (𝓝[Ioi 0 ×ˢ univ] (0, x₀)) (𝓝 (u₀ x₀)) := by
    have hc := (h.continuousOn_u (0, x₀) ⟨le_rfl, mem_univ x₀⟩).mono_left
      (nhdsWithin_mono _ (prod_mono Ioi_subset_Ici_self Subset.rfl))
    simpa [Function.uncurry_def, h.u_zero x₀] using hc
  have hv_lim : Tendsto (fun p : ℝ × ℝ ↦ v p.1 p.2) (𝓝[Ioi 0 ×ˢ univ] (0, x₀)) (𝓝 (v₀ x₀)) := by
    have hc := (h.continuousOn_v (0, x₀) ⟨le_rfl, mem_univ x₀⟩).mono_left
      (nhdsWithin_mono _ (prod_mono Ioi_subset_Ici_self Subset.rfl))
    simpa [Function.uncurry_def, h.v_zero x₀] using hc
  have hd2_lim := tendsto_deriv_deriv_u_zero h hAssump x₀
  have hrhs_lim : Tendsto (fun p : ℝ × ℝ ↦ ε * deriv (deriv (u p.1)) p.2 +
      ε⁻¹ * u p.1 p.2 * (v p.1 p.2 - μ)) (𝓝[Ioi 0 ×ˢ univ] (0, x₀))
      (𝓝 (ε * deriv (deriv u₀) x₀ + ε⁻¹ * u₀ x₀ * (v₀ x₀ - μ))) :=
    (hd2_lim.const_mul ε).add (((hu_lim.const_mul ε⁻¹).mul (hv_lim.sub tendsto_const_nhds)))
  refine hrhs_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ⟨t, y⟩ ⟨ht, _⟩
  dsimp only
  linarith [h.u_pde ht y]

/-! ### Part 2: Initial Hopf--Cole velocity `initPsi` and past extension `smoothPastExtend` -/

/-- Initial Hopf--Cole time derivative $\psi_\varepsilon^0(x) =
\varepsilon \partial_{xx}^2 (\varepsilon \ln u_0)(x) +
|\partial_x (\varepsilon \ln u_0)(x)|^2 + v_0(x) - \mu$. -/
@[expose] def initPsi (ε μ : ℝ) (u₀ v₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ε * deriv (deriv (fun y ↦ ε * Real.log (u₀ y))) x +
    (deriv (fun y ↦ ε * Real.log (u₀ y)) x) ^ 2 + v₀ x - μ

/-- Definitional unfolding of `Papers.arxiv_2209_00100.initPsi`. -/
lemma initPsi_def (ε μ : ℝ) (u₀ v₀ : ℝ → ℝ) (x : ℝ) :
    initPsi ε μ u₀ v₀ x =
      ε * deriv (deriv (fun y ↦ ε * Real.log (u₀ y))) x +
        (deriv (fun y ↦ ε * Real.log (u₀ y)) x) ^ 2 + v₀ x - μ := rfl

private lemma initPsi_eq_eps_mul_div {ε μ : ℝ} (hε : 0 < ε) {u₀ v₀ : ℝ → ℝ}
    (hu₀_cd : ContDiff ℝ 2 u₀) (hu₀_pos : ∀ y, 0 < u₀ y) (x : ℝ) :
    initPsi ε μ u₀ v₀ x =
      ε * (ε * deriv (deriv u₀) x + ε⁻¹ * u₀ x * (v₀ x - μ)) / u₀ x := by
  have hu₀_diff : Differentiable ℝ u₀ := hu₀_cd.differentiable (by norm_num)
  have hu₀_d1_diff : Differentiable ℝ (deriv u₀) :=
    (contDiff_two_deriv_one' hu₀_cd).differentiable one_ne_zero
  have hd1_fn : deriv (fun y ↦ ε * Real.log (u₀ y)) = fun y ↦ ε * (deriv u₀ y / u₀ y) :=
    funext fun y ↦ (((hu₀_diff y).hasDerivAt.log (hu₀_pos y).ne').const_mul ε).deriv
  have hd2_x : deriv (deriv (fun y ↦ ε * Real.log (u₀ y))) x =
      ε * (deriv (deriv u₀) x / u₀ x - (deriv u₀ x / u₀ x) ^ 2) := by
    rw [hd1_fn]
    have hq := ((hu₀_d1_diff x).hasDerivAt.div (hu₀_diff x).hasDerivAt (hu₀_pos x).ne').const_mul ε
    refine hq.deriv.trans ?_
    have hux : u₀ x ≠ 0 := (hu₀_pos x).ne'
    field_simp [hux]
  rw [initPsi_def, hd2_x, hd1_fn]
  have hux : u₀ x ≠ 0 := (hu₀_pos x).ne'
  field_simp [hε.ne', hux]
  ring

/-- Continuity of `initPsi ε μ u₀ v₀` for strictly positive $C^2$ initial density `u₀` and
continuous initial nutrient `v₀`. -/
lemma continuous_initPsi {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ}
    (hu₀_cd : ContDiff ℝ 2 u₀) (hu₀_pos : ∀ x, 0 < u₀ x) (hv₀_cont : Continuous v₀) :
    Continuous (initPsi ε μ u₀ v₀) := by
  have hφ₀_cd : ContDiff ℝ 2 (fun y ↦ ε * Real.log (u₀ y)) :=
    contDiff_const.mul (hu₀_cd.log fun y ↦ (hu₀_pos y).ne')
  have hd1_cont : Continuous (deriv (fun y ↦ ε * Real.log (u₀ y))) :=
    (contDiff_two_deriv_one' hφ₀_cd).continuous
  have hd2_cont : Continuous (deriv (deriv (fun y ↦ ε * Real.log (u₀ y)))) :=
    contDiff_two_deriv_two_cont' hφ₀_cd
  unfold initPsi
  exact (((continuous_const.mul hd2_cont).add (hd1_cont.pow 2)).add hv₀_cont).sub continuous_const

/-- Uniform upper bound `initPsi ε μ u₀ v₀ x ≤ C₀ + C₀ ^ 2 + Real.exp C₀` under
`IsFullInitAssump`. -/
lemma initPsi_le_of_initAssump {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ}
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) :
    ∀ x, initPsi ε μ u₀ v₀ x ≤ C₀ + C₀ ^ 2 + Real.exp C₀ := by
  intro x
  have ⟨_, hμ, _, _, _, _, _, _, _, hd2φ₀, hd1φ₀, _, _, _⟩ := hAssump
  have ⟨_, _, _, _, _, _, _, _, hv₀_le, _, _⟩ := initAssump_data hAssump
  have hd1_sq : (deriv (fun y ↦ ε * Real.log (u₀ y)) x) ^ 2 ≤ C₀ ^ 2 := by
    have h1 := abs_le.mp (hd1φ₀ x); nlinarith
  rw [initPsi_def]
  linarith [hd2φ₀ x, hv₀_le x]

/-- Smooth past extension of `u` to $t < 0$ matching `u₀(x)` and initial Hopf--Cole time derivative
`initPsi ε μ u₀ v₀ x` at $t = 0$. -/
@[expose] def smoothPastExtend (ε μ : ℝ) (u₀ v₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  if 0 ≤ t then u t x else u₀ x * Real.exp (initPsi ε μ u₀ v₀ x * t / ε)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.smoothPastExtend`. -/
lemma smoothPastExtend_def (ε μ : ℝ) (u₀ v₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    smoothPastExtend ε μ u₀ v₀ u t x =
      if 0 ≤ t then u t x else u₀ x * Real.exp (initPsi ε μ u₀ v₀ x * t / ε) := rfl

/-- On $t \ge 0$, `smoothPastExtend` agrees with `u`. -/
@[simp]
lemma smoothPastExtend_eq_of_nonneg {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    smoothPastExtend ε μ u₀ v₀ u t x = u t x := by
  rw [smoothPastExtend_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

private lemma smoothPastExtend_slice_eq {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) :
    smoothPastExtend ε μ u₀ v₀ u t = u t :=
  funext fun x ↦ smoothPastExtend_eq_of_nonneg ht x

private lemma smoothPastExtend_eventuallyEq_t {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (fun s ↦ smoothPastExtend ε μ u₀ v₀ u s x) =ᶠ[𝓝 t] fun s ↦ u s x :=
  Eventually.mono (isOpen_Ioi.mem_nhds ht) fun _ hs ↦ smoothPastExtend_eq_of_nonneg hs.le x

/-- Past extension preserves `IsDiffSol`. -/
lemma IsDiffSol.smoothPastExtend {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) :
    IsDiffSol ε μ u₀ v₀ (Papers.arxiv_2209_00100.smoothPastExtend ε μ u₀ v₀ u) v := by
  refine ⟨h.continuousOn_u.congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ smoothPastExtend_eq_of_nonneg ht x,
    h.continuousOn_v, fun x ↦ ⟨by rw [smoothPastExtend_eq_of_nonneg le_rfl x, h.u_zero x],
      h.v_zero x⟩, ?_, fun t ht x ↦ ?_⟩
  · intro T hT
    obtain ⟨M, hM⟩ := h.exists_bound hT
    exact ⟨M, fun t ht x ↦ by rw [smoothPastExtend_eq_of_nonneg ht.1 x]; exact hM t ht x⟩
  · have hev := smoothPastExtend_eventuallyEq_t (ε := ε) (μ := μ) (u₀ := u₀) (v₀ := v₀) (u := u)
      ht x
    have hslice := smoothPastExtend_slice_eq (ε := ε) (μ := μ) (u₀ := u₀) (v₀ := v₀) (u := u) ht.le
    refine ⟨(h.differentiableAt_u_t ht x).congr_of_eventuallyEq hev,
      hslice ▸ h.contDiffAt_u_x ht x, h.differentiableAt_v_t ht x, h.contDiffAt_v_x ht x, ?_, ?_⟩
    · rw [hev.deriv_eq, hslice]; exact h.u_pde ht x
    · rw [smoothPastExtend_eq_of_nonneg ht.le x]; exact h.v_ode ht x

/-- Past extension preserves `IsClassicalFullSol`. -/
lemma IsClassicalFullSol.smoothPastExtend {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsClassicalFullSol ε μ u₀ v₀ u v) :
    IsClassicalFullSol ε μ u₀ v₀ (Papers.arxiv_2209_00100.smoothPastExtend ε μ u₀ v₀ u) v := by
  refine ⟨h.1.smoothPastExtend, fun t ht ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [smoothPastExtend_slice_eq ht]; exact h.2.1 t ht
  · exact h.2.2.1.congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ (smoothPastExtend_eventuallyEq_t (ε := ε) (μ := μ)
      (u₀ := u₀) (v₀ := v₀) (u := u) ht x).deriv_eq
  · exact h.2.2.2.1.congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ by
      simp only [Function.uncurry_apply_pair, smoothPastExtend_slice_eq ht]
  · exact h.2.2.2.2.1.congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ by
      simp only [Function.uncurry_apply_pair, smoothPastExtend_slice_eq ht.le]
  · intro T hT
    obtain ⟨M, hM0, hM⟩ := h.2.2.2.2.2.1 T hT
    refine ⟨M, hM0, fun t ht x ↦ ?_⟩
    have hev := smoothPastExtend_eventuallyEq_t (ε := ε) (μ := μ) (u₀ := u₀) (v₀ := v₀) (u := u)
      ht.1 x
    rw [smoothPastExtend_slice_eq ht.1.le, hev.deriv_eq]; exact hM t ht x
  · intro T hT
    obtain ⟨β, hβ⟩ := h.2.2.2.2.2.2 T hT
    exact ⟨β, fun t ht x ↦ by rw [smoothPastExtend_slice_eq ht.1]; exact hβ t ht x⟩

/-! ### Part 3: Boundary differentiability at $t =
  0$ and continuity on $[0,\infty)\times\mathbb{R}$ -/

private lemma hasDerivAt_fullHopfCole_smoothPastExtend_pos {ε μ : ℝ} (hε : 0 < ε)
    {u₀ v₀ : ℝ → ℝ} (hu₀_pos : ∀ x, 0 < u₀ x) {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ fullHopfCole ε (smoothPastExtend ε μ u₀ v₀ u) s x)
      (ε * deriv (fun s ↦ u s x) t / u t x) t := by
  have hu_pos : 0 < u t x := h.pos_u hε hu₀_pos t ht.le x
  have hev := smoothPastExtend_eventuallyEq_t (ε := ε) (μ := μ) (u₀ := u₀) (v₀ := v₀) (u := u) ht x
  have hd := (((h.differentiableAt_u_t ht x).congr_of_eventuallyEq hev).hasDerivAt.log
    (by rw [smoothPastExtend_eq_of_nonneg ht.le x]; exact hu_pos.ne')).const_mul ε
  refine hd.congr_deriv ?_
  rw [smoothPastExtend_eq_of_nonneg ht.le x, hev.deriv_eq]; field_simp [hu_pos.ne']

/-- Two-sided time differentiability of the past-extended Hopf--Cole phase at $t = 0$:
$\partial_t (\varepsilon \ln u_{\mathrm{ext}})(0, x) = \psi_\varepsilon^0(x)$. -/
theorem hasDerivAt_fullHopfCole_smoothPastExtend_zero {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) (x : ℝ) :
    HasDerivAt (fun s ↦ fullHopfCole ε (smoothPastExtend ε μ u₀ v₀ u) s x)
      (initPsi ε μ u₀ v₀ x) 0 := by
  obtain ⟨hε, _, _, hu₀_cd, _, hu₀_pos, _, _, _, _, _⟩ := initAssump_data hAssump
  let φ_ext : ℝ → ℝ := fun s ↦ fullHopfCole ε (smoothPastExtend ε μ u₀ v₀ u) s x
  have h_left : HasDerivWithinAt φ_ext (initPsi ε μ u₀ v₀ x) (Iic 0) 0 := by
    have hd_lin : HasDerivAt (fun s : ℝ ↦ ε * Real.log (u₀ x) + initPsi ε μ u₀ v₀ x * s)
        (initPsi ε μ u₀ v₀ x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (initPsi ε μ u₀ v₀ x)).const_add
        (ε * Real.log (u₀ x))
    refine hd_lin.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
    · dsimp only [φ_ext]; rw [fullHopfCole_def, smoothPastExtend_def]
      rcases hs.eq_or_lt with rfl | hs_lt
      · simp [h.u_zero x]
      · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hs_lt),
          Real.log_mul (hu₀_pos x).ne' (Real.exp_pos _).ne', Real.log_exp]
        field_simp [hε.ne']
    · simp [φ_ext, fullHopfCole_def, h.u_zero x]
  have hmap : Tendsto (fun s : ℝ ↦ (s, x)) (𝓝[>] 0) (𝓝[Ioi 0 ×ˢ univ] (0, x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((continuous_id.prodMk continuous_const).tendsto 0).mono_left
      nhdsWithin_le_nhds, eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ⟨hs, mem_univ x⟩⟩
  have hu_lim : Tendsto (fun s ↦ u s x) (𝓝[>] 0) (𝓝 (u₀ x)) := by
    have h1 := (h.continuousOn_u (0, x) ⟨le_rfl, mem_univ x⟩).mono
      (prod_mono Ioi_subset_Ici_self Subset.rfl)
    simpa [Function.comp_def, Function.uncurry_def, h.u_zero x] using h1.tendsto.comp hmap
  have h_right : HasDerivWithinAt φ_ext (initPsi ε μ u₀ v₀ x) (Ici 0) 0 := by
    have h_diff_on : DifferentiableOn ℝ φ_ext (Ioi 0) := fun s hs ↦
      (hasDerivAt_fullHopfCole_smoothPastExtend_pos hε hu₀_pos h hs x
        ).differentiableAt.differentiableWithinAt
    have h_cont_at : ContinuousWithinAt φ_ext (Ioi 0) 0 := by
      have hlog_lim := tendsto_const_nhds.mul (hu_lim.log (hu₀_pos x).ne') (a := ε)
      rw [ContinuousWithinAt]
      simp only [φ_ext, fullHopfCole_def, smoothPastExtend_eq_of_nonneg le_rfl x, h.u_zero x]
      exact hlog_lim.congr' (eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ by
        dsimp only; rw [smoothPastExtend_eq_of_nonneg hs.le x])
    have h_tendsto : Tendsto (fun s ↦ deriv φ_ext s) (𝓝[>] 0) (𝓝 (initPsi ε μ u₀ v₀ x)) := by
      have hq_lim : Tendsto (fun s ↦ ε * deriv (fun r ↦ u r x) s / u s x) (𝓝[>] 0)
          (𝓝 (initPsi ε μ u₀ v₀ x)) := by
        rw [initPsi_eq_eps_mul_div hε hu₀_cd hu₀_pos x]
        exact (tendsto_const_nhds.mul ((tendsto_deriv_t_u_zero h hAssump x).comp hmap)).div
          hu_lim (hu₀_pos x).ne'
      exact hq_lim.congr' (eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦
        (hasDerivAt_fullHopfCole_smoothPastExtend_pos hε hu₀_pos h hs x).deriv.symm)
    exact hasDerivWithinAt_Ici_of_tendsto_deriv h_diff_on h_cont_at self_mem_nhdsWithin h_tendsto
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
  exact h_left.union h_right

/-- Time derivative of the past-extended Hopf--Cole phase at $t = 0$. -/
theorem deriv_fullHopfCole_smoothPastExtend_zero {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) (x : ℝ) :
    deriv (fun s ↦ fullHopfCole ε (smoothPastExtend ε μ u₀ v₀ u) s x) 0 =
      initPsi ε μ u₀ v₀ x :=
  (hasDerivAt_fullHopfCole_smoothPastExtend_zero h hAssump x).deriv

/-- Joint continuity of $\partial_t (\varepsilon \ln u_{\mathrm{ext}})$ on
$[0, \infty) \times \mathbb{R}$. -/
theorem continuousOn_deriv_t_fullHopfCole_smoothPastExtend {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) :
    ContinuousOn
      (Function.uncurry fun t x ↦
        deriv (fun s ↦ fullHopfCole ε (smoothPastExtend ε μ u₀ v₀ u) s x) t)
      (Ici 0 ×ˢ univ) := by
  obtain ⟨hε, _, _, hu₀_cd, hv₀_cd, hu₀_pos, _, _, _, _, _⟩ := initAssump_data hAssump
  let ψ_ext : ℝ × ℝ → ℝ := Function.uncurry fun t x ↦
    deriv (fun s ↦ fullHopfCole ε (smoothPastExtend ε μ u₀ v₀ u) s x) t
  let g : ℝ × ℝ → ℝ := Function.uncurry fun t x ↦ ε * deriv (fun s ↦ u s x) t / u t x
  have h_eq_ioi : EqOn ψ_ext g (Ioi 0 ×ˢ univ) := fun ⟨t, x⟩ ⟨ht, _⟩ ↦
    (hasDerivAt_fullHopfCole_smoothPastExtend_pos hε hu₀_pos h.1 ht x).deriv
  have hg_cont : ContinuousOn g (Ioi 0 ×ˢ univ) :=
    ((continuousOn_const.mul h.2.2.1).div
      (h.1.continuousOn_u.mono (prod_mono Ioi_subset_Ici_self Subset.rfl))
      fun ⟨t, x⟩ ⟨ht, _⟩ ↦ (h.1.pos_u hε hu₀_pos t ht.le x).ne')
  intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  rcases ht₀.eq_or_lt with rfl | ht₀_pos
  · have h_union : Ici (0 : ℝ) ×ˢ (univ : Set ℝ) = ({0} ×ˢ univ) ∪ (Ioi 0 ×ˢ univ) := by
      ext ⟨t, x⟩; simp [le_iff_eq_or_lt, eq_comm]
    rw [h_union]; refine ContinuousWithinAt.union ?_ ?_
    · have h0_cont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ initPsi ε μ u₀ v₀ p.2)
          ({0} ×ˢ univ) (0, x₀) :=
        ((continuous_initPsi hu₀_cd hu₀_pos hv₀_cd.continuous).comp
          continuous_snd).continuousWithinAt
      refine h0_cont.congr ?_ (deriv_fullHopfCole_smoothPastExtend_zero h.1 hAssump x₀)
      rintro ⟨t, x⟩ ⟨ht, _⟩; rw [mem_singleton_iff] at ht; subst ht
      exact deriv_fullHopfCole_smoothPastExtend_zero h.1 hAssump x
    · have hu_lim : Tendsto (fun p : ℝ × ℝ ↦ u p.1 p.2) (𝓝[Ioi 0 ×ˢ univ] (0, x₀))
          (𝓝 (u₀ x₀)) := by
        have hc := (h.1.continuousOn_u (0, x₀) ⟨le_rfl, mem_univ x₀⟩).mono_left
          (nhdsWithin_mono _ (prod_mono Ioi_subset_Ici_self Subset.rfl))
        simpa [Function.uncurry_def, h.1.u_zero x₀] using hc
      have hg_lim : Tendsto g (𝓝[Ioi 0 ×ˢ univ] (0, x₀)) (𝓝 (initPsi ε μ u₀ v₀ x₀)) := by
        rw [initPsi_eq_eps_mul_div hε hu₀_cd hu₀_pos x₀]
        exact (tendsto_const_nhds.mul (tendsto_deriv_t_u_zero h.1 hAssump x₀)).div
          hu_lim (hu₀_pos x₀).ne'
      change Tendsto _ (𝓝[Ioi 0 ×ˢ univ] (0, x₀)) (𝓝 (ψ_ext (0, x₀)))
      rw [show ψ_ext (0, x₀) = initPsi ε μ u₀ v₀ x₀ from
        deriv_fullHopfCole_smoothPastExtend_zero h.1 hAssump x₀]
      exact hg_lim.congr' (eventually_of_mem self_mem_nhdsWithin fun p hp ↦ (h_eq_ioi hp).symm)
  · have h_open : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
    have hg_at : ContinuousAt g (t₀, x₀) := (hg_cont (t₀, x₀) ⟨ht₀_pos, mem_univ x₀⟩).continuousAt
      (h_open.mem_nhds ⟨ht₀_pos, mem_univ x₀⟩)
    exact (hg_at.congr (eventually_of_mem (h_open.mem_nhds ⟨ht₀_pos, mem_univ x₀⟩) fun p hp ↦
      (h_eq_ioi hp).symm)).continuousWithinAt

/-! ### Part 4: Direct slab upper bound for $\partial_t \varphi_\varepsilon$ -/

private lemma u_step_le_exp_init {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀)
    {h_step : ℝ} (hh : 0 ≤ h_step) (x : ℝ) :
    u h_step x ≤ Real.exp ((C₀ + C₀ ^ 2 + Real.exp C₀) * h_step / ε) * u₀ x := by
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp [h.u_zero x]
  obtain ⟨hε, hμ, _, hu₀_cd, _, hu₀_pos, _, _, hv₀_le, _, _⟩ := initAssump_data hAssump
  have hu₀_nn : ∀ y, 0 ≤ u₀ y := fun y ↦ (hu₀_pos y).le
  have hv₀_nn : ∀ y, 0 ≤ v₀ y := fun y ↦ (hAssump.2.2.2.2.2.2.2.2.1 y).le
  set C₁ : ℝ := C₀ + C₀ ^ 2 + Real.exp C₀
  let U_up : ℝ → ℝ → ℝ := fun s y ↦ Real.exp (C₁ * s / ε) * u₀ y
  obtain ⟨M, hM⟩ := h.exists_bound hh_pos
  have h_op : ∀ s ∈ Ioo 0 h_step, ∀ y,
      ε * deriv (deriv u₀) y + ε⁻¹ * u₀ y * (v s y - μ) ≤ (C₁ / ε) * u₀ y := fun s hs y ↦ by
    have hpsi := initPsi_le_of_initAssump hAssump y
    have hv := h.v_le_v_zero hε hu₀_nn hv₀_nn s hs.1.le y
    have h_scale : (u₀ y / ε) * (initPsi ε μ u₀ v₀ y + (v s y - v₀ y)) ≤ (u₀ y / ε) * C₁ :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (hu₀_nn y) hε.le)
    have hux : u₀ y ≠ 0 := (hu₀_pos y).ne'
    have h_lhs : (u₀ y / ε) * (initPsi ε μ u₀ v₀ y + (v s y - v₀ y)) =
        ε * deriv (deriv u₀) y + ε⁻¹ * u₀ y * (v s y - μ) := by
      rw [initPsi_eq_eps_mul_div hε hu₀_cd hu₀_pos y (v₀ := v₀) (μ := μ)]
      field_simp [hε.ne', hux]; ring
    linarith [show (u₀ y / ε) * C₁ = (C₁ / ε) * u₀ y by ring]
  have hcmp := le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
    (a := fun _ _ ↦ ε) (b := fun _ _ ↦ 0) (c := fun s y ↦ ε⁻¹ * (v s y - μ))
    (u := u) (v := U_up) (T := h_step) (Lam := ε) (β := 0) (γ := ε⁻¹ * Real.exp C₀)
    (fun _ _ _ ↦ hε.le)
    (fun _ _ y ↦ le_mul_of_one_le_right hε.le (by linarith [sq_nonneg y]))
    (fun _ _ _ ↦ by simp)
    (fun s hs y ↦ by
      have hv_le := (h.v_le_v_zero hε hu₀_nn hv₀_nn s hs.1.le y).trans (hv₀_le y)
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hε.le))
    (h.continuousOn_u.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
    ((Continuous.mul (by fun_prop) (hu₀_cd.continuous.comp continuous_snd)).continuousOn)
    ⟨max M 0, by
      rintro _ ⟨⟨s, y⟩, hs, rfl⟩
      simp only [Function.uncurry_apply_pair, Pi.sub_apply]
      have hU_nn : 0 ≤ U_up s y := mul_nonneg (Real.exp_pos _).le (hu₀_nn y)
      linarith [(abs_le.mp (hM s hs.1 y).1).2, le_max_left M 0]⟩
    (fun s hs y ↦ h.contDiffAt_u_x hs.1 y)
    (fun s _ y ↦ (contDiff_const.mul hu₀_cd).contDiffAt)
    (fun s hs y ↦ h.differentiableAt_u_t hs.1 y)
    (fun s _ y ↦ (((hasDerivAt_id' s).const_mul C₁ |>.div_const ε).exp.mul_const
      (u₀ y)).differentiableAt)
    (fun s hs y ↦ by
      have hpde := h.u_pde hs.1 y
      have hL : deriv (fun r ↦ u r y) s -
          (ε * deriv (deriv (u s)) y + 0 * deriv (u s) y + ε⁻¹ * (v s y - μ) * u s y) = 0 := by
        linarith
      have hdt_U : deriv (fun r ↦ U_up r y) s = (C₁ / ε) * Real.exp (C₁ * s / ε) * u₀ y := by
        have hd := ((hasDerivAt_id' s).const_mul C₁ |>.div_const ε).exp.mul_const (u₀ y)
        rw [hd.deriv]; ring
      have hd2_U : deriv (deriv (U_up s)) y = Real.exp (C₁ * s / ε) * deriv (deriv u₀) y := by
        change deriv (deriv (Real.exp (C₁ * s / ε) • u₀)) y = _
        exact deriv_deriv_const_mul_of_contDiff hu₀_cd y
      rw [hL, hdt_U, hd2_U, zero_mul, add_zero]
      have hfac : (C₁ / ε) * Real.exp (C₁ * s / ε) * u₀ y -
          (ε * (Real.exp (C₁ * s / ε) * deriv (deriv u₀) y) +
            ε⁻¹ * (v s y - μ) * (Real.exp (C₁ * s / ε) * u₀ y)) = Real.exp (C₁ * s / ε) *
            ((C₁ / ε) * u₀ y - (ε * deriv (deriv u₀) y + ε⁻¹ * u₀ y * (v s y - μ))) := by ring
      rw [hfac]; exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (h_op s hs y)))
    (fun y ↦ by simp [U_up, h.u_zero y])
  exact hcmp ⟨hh, le_rfl⟩ x

private lemma u_shift_le_exp_step {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀)
    {t h_step : ℝ} (ht : 0 ≤ t) (hh : 0 < h_step) (x : ℝ) :
    u (t + h_step) x ≤ Real.exp ((C₀ + C₀ ^ 2 + Real.exp C₀) * h_step / ε) * u t x := by
  obtain ⟨hε, _, _, _, _, hu₀_pos, _, _, hv₀_le, _, _⟩ := initAssump_data hAssump
  have hu₀_nn : ∀ y, 0 ≤ u₀ y := fun y ↦ (hu₀_pos y).le
  have hv₀_nn : ∀ y, 0 ≤ v₀ y := fun y ↦ (hAssump.2.2.2.2.2.2.2.2.1 y).le
  set C₁ : ℝ := C₀ + C₀ ^ 2 + Real.exp C₀; set E : ℝ := Real.exp (C₁ * h_step / ε)
  set T : ℝ := t + 1
  let u_shift : ℝ → ℝ → ℝ := fun s y ↦ u (s + h_step) y
  let U_mul : ℝ → ℝ → ℝ := fun s y ↦ E * u s y
  obtain ⟨M, hM⟩ := h.exists_bound (by positivity : 0 < T + h_step)
  have hv_antitone : ∀ s ≥ 0, ∀ y, v (s + h_step) y ≤ v s y := fun s hs y ↦ by
    rw [h.v_eq_mul_exp_neg_integral hs y, h.v_eq_mul_exp_neg_integral (by linarith) y]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (hv₀_nn y)
    have huc : ContinuousOn (fun r ↦ u r y) (Icc 0 (s + h_step)) :=
      h.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr ↦ ⟨hr.1, mem_univ y⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((huc.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hs)
      ((huc.mono (Icc_subset_Icc_left hs)).intervalIntegrable_of_Icc (by linarith))]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (by linarith) fun r hr ↦
      h.nonneg_u hε hu₀_nn r (hs.trans hr.1) y)
  have hcmp := le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
    (a := fun _ _ ↦ ε) (b := fun _ _ ↦ 0) (c := fun s y ↦ ε⁻¹ * (v (s + h_step) y - μ))
    (u := u_shift) (v := U_mul) (T := T) (Lam := ε) (β := 0) (γ := ε⁻¹ * Real.exp C₀)
    (fun _ _ _ ↦ hε.le)
    (fun _ _ y ↦ le_mul_of_one_le_right hε.le (by linarith [sq_nonneg y]))
    (fun _ _ _ ↦ by simp)
    (fun s hs y ↦ by
      have hv_le := (h.v_le_v_zero hε hu₀_nn hv₀_nn (s + h_step)
        (by linarith [hs.1]) y).trans (hv₀_le y)
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hε.le))
    (h.continuousOn_u.comp
      ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
      fun p hp ↦ ⟨add_nonneg hp.1.1 hh.le, mem_univ _⟩)
    (continuousOn_const.mul (h.continuousOn_u.mono (prod_mono Icc_subset_Ici_self Subset.rfl)))
    ⟨max M 0, by
      rintro _ ⟨⟨s, y⟩, hs, rfl⟩
      simp only [Function.uncurry_apply_pair, Pi.sub_apply, u_shift, U_mul]
      have hU_nn : 0 ≤ E * u s y :=
        mul_nonneg (Real.exp_pos _).le (h.nonneg_u hε hu₀_nn s hs.1.1 y)
      have hu_le : u (s + h_step) y ≤ M :=
        (abs_le.mp (hM (s + h_step) ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩ y).1).2
      linarith [le_max_left M 0]⟩
    (fun s hs y ↦ h.contDiffAt_u_x (by linarith [hs.1]) y)
    (fun s hs y ↦ contDiffAt_const.mul (h.contDiffAt_u_x hs.1 y))
    (fun s hs y ↦ ((h.differentiableAt_u_t (by linarith [hs.1]) y).comp s
      ((hasDerivAt_id s).add_const h_step).differentiableAt))
    (fun s hs y ↦ (h.differentiableAt_u_t hs.1 y).const_mul E)
    (fun s hs y ↦ by
      have hs_pos : 0 < s := hs.1; have hsh_pos : 0 < s + h_step := by linarith
      have hdt_sh : deriv (fun r ↦ u_shift r y) s = deriv (fun r ↦ u r y) (s + h_step) := by
        have hd := (h.differentiableAt_u_t hsh_pos y).hasDerivAt.comp s
          ((hasDerivAt_id s).add_const h_step)
        simpa [Function.comp_def, u_shift] using hd.deriv
      have hdt_U : deriv (fun r ↦ U_mul r y) s = E * deriv (fun r ↦ u r y) s :=
        ((h.differentiableAt_u_t hs_pos y).hasDerivAt.const_mul E).deriv
      have hd2_U : deriv (deriv (U_mul s)) y = E * deriv (deriv (u s)) y := by
        have hu_cd : ContDiff ℝ 2 (u s) := contDiff_iff_contDiffAt.mpr (h.contDiffAt_u_x hs_pos)
        change deriv (deriv (E • u s)) y = _; exact deriv_deriv_const_mul_of_contDiff hu_cd y
      have hpde_sh := h.u_pde hsh_pos y; have hpde_s := h.u_pde hs_pos y
      have hL : deriv (fun r ↦ u_shift r y) s - (ε * deriv (deriv (u_shift s)) y +
          0 * deriv (u_shift s) y + ε⁻¹ * (v (s + h_step) y - μ) * u_shift s y) = 0 := by
        rw [hdt_sh]; dsimp only [u_shift]; linarith
      rw [hL, hdt_U, hd2_U, zero_mul, add_zero]
      have hR : E * deriv (fun r ↦ u r y) s - (ε * (E * deriv (deriv (u s)) y) +
          ε⁻¹ * (v (s + h_step) y - μ) * U_mul s y) =
          E * ε⁻¹ * u s y * (v s y - v (s + h_step) y) := by
        have hdt_eq : deriv (fun r ↦ u r y) s =
            ε * deriv (deriv (u s)) y + ε⁻¹ * u s y * (v s y - μ) := by linarith
        dsimp only [U_mul]; rw [hdt_eq]; ring
      rw [hR]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hε.le))
        (h.nonneg_u hε hu₀_nn s hs_pos.le y)) (sub_nonneg.mpr (hv_antitone s hs_pos.le y)))
    (fun y ↦ by
      dsimp only [u_shift, U_mul, E, C₁]; rw [zero_add, h.u_zero y]
      exact u_step_le_exp_init h hAssump hh.le y)
  exact hcmp ⟨ht, by linarith⟩ x

/-- Direct slab upper bound on $\partial_t \varphi_\varepsilon(t, x)$ for $t > 0$ from `IsDiffSol`
and `IsFullInitAssump` (`\eqref{bd:dtphi}`), without assuming
`IsSmoothHopfColeSol`. -/
theorem hopfCole_deriv_t_upper_bound_of_initAssump {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s ↦ fullHopfCole ε u s x) t ≤ C₀ + C₀ ^ 2 + Real.exp C₀ := by
  obtain ⟨hε, _, _, _, _, hu₀_pos, _, _, _, _, _⟩ := initAssump_data hAssump
  set C₁ : ℝ := C₀ + C₀ ^ 2 + Real.exp C₀
  have hslope_exp : Tendsto (fun r : ℝ ↦ (Real.exp ((C₁ / ε) * r) - 1) / r)
      (𝓝[>] 0) (𝓝 (C₁ / ε)) := by
    have hd : HasDerivAt (fun r : ℝ ↦ Real.exp ((C₁ / ε) * r)) (C₁ / ε) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (C₁ / ε)).exp
    refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))).congr'
      (Eventually.of_forall fun r ↦ by simp [slope_def_field])
  have hsl_u : Tendsto (fun r : ℝ ↦ (u (t + r) x - u t x) / r)
      (𝓝[>] 0) (𝓝 (deriv (fun s ↦ u s x) t)) := by
    have hd0 : HasDerivAt (fun r : ℝ ↦ t + r) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add t
    have hd1 : HasDerivAt (fun s ↦ u s x) (deriv (fun s ↦ u s x) t) (t + 0) := by
      rw [add_zero]; exact (h.differentiableAt_u_t ht x).hasDerivAt
    have hd := (hd1.comp (0 : ℝ) hd0).congr_deriv (mul_one _)
    refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))).congr'
      (Eventually.of_forall fun r ↦ by simp [slope_def_field])
  have hdu_le : deriv (fun s ↦ u s x) t ≤ (C₁ / ε) * u t x := by
    refine le_of_tendsto_of_tendsto hsl_u (hslope_exp.mul_const (u t x))
      (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ?_)
    have h1 := u_shift_le_exp_step h hAssump ht.le hr x
    rw [show C₁ * r / ε = (C₁ / ε) * r by ring] at h1
    have hsub : u (t + r) x - u t x ≤ (Real.exp ((C₁ / ε) * r) - 1) * u t x := by nlinarith
    dsimp only; rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hr]; exact hsub
  have hu_pos : 0 < u t x := h.pos_u hε hu₀_pos t ht.le x
  have hd_phi : HasDerivAt (fun s ↦ fullHopfCole ε u s x)
      (ε * deriv (fun s ↦ u s x) t / u t x) t := by
    refine (((h.differentiableAt_u_t ht x).hasDerivAt.log hu_pos.ne').const_mul ε).congr_deriv ?_
    field_simp [hu_pos.ne']
  rw [hd_phi.deriv]
  calc ε * deriv (fun s ↦ u s x) t / u t x
      ≤ ε * ((C₁ / ε) * u t x) / u t x :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdu_le hε.le) hu_pos.le
    _ = C₁ := by field_simp [hε.ne', hu_pos.ne']

/-- Direct upper bound on $\partial_t (\varepsilon \ln u_{\mathrm{ext}})(t, x)$ for all $t \ge 0$
from `IsDiffSol` and `IsFullInitAssump`. -/
theorem hopfCole_deriv_t_upper_bound_smoothPastExtend {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    deriv (fun s ↦ fullHopfCole ε (smoothPastExtend ε μ u₀ v₀ u) s x) t ≤
      C₀ + C₀ ^ 2 + Real.exp C₀ := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [deriv_fullHopfCole_smoothPastExtend_zero h hAssump x]
    exact initPsi_le_of_initAssump hAssump x
  · have hev : (fun s ↦ fullHopfCole ε (smoothPastExtend ε μ u₀ v₀ u) s x) =ᶠ[𝓝 t]
        fun s ↦ fullHopfCole ε u s x :=
      Eventually.mono (isOpen_Ioi.mem_nhds ht_pos) fun s hs ↦ by
        simp [fullHopfCole_def, smoothPastExtend_eq_of_nonneg hs.le x]
    rw [hev.deriv_eq]; exact hopfCole_deriv_t_upper_bound_of_initAssump h hAssump ht_pos x

end

end Papers.arxiv_2209_00100
