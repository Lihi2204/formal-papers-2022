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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2209_00100.ClassicalExistence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Gradient
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Holder
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic

/-!
# Interior Classical Regularity and Integrable Derivative Bounds

Joint space-time $C^{1,2}$ continuity and integrable $t^{-1/2}$ derivative bounds for every global
classical solution (`Papers.arxiv_2209_00100.IsDiffSol`) of the coupled parabolic-ODE
nutrient-consumption system of Jabin and Perthame (`arXiv:2209.00100`).

## Main declarations

- `Papers.arxiv_2209_00100.IsDiffSol.interior_regular`: every global classical solution `(u, v)`
  arising from $C^2$ bounded globally Lipschitz non-negative initial data satisfies `u t ∈ C²` for
  all `t ≥ 0`, joint continuity of `∂_t u` and `∂_{xx} u` on `(0, ∞) × ℝ` and `∂_x u` on
  `[0, ∞) × ℝ`, and uniform bounds `|∂_x u| ≤ M` and `|∂_{xx} u|, |∂_t u| ≤ M (t^{-1/2} + 1)` on
  every finite slab `(0, T] × ℝ`.
- `Papers.arxiv_2209_00100.exists_isDiffSol_regular`: existence of a global classical solution
  carrying all interior $C^{1,2}$ regularity and integrable derivative bounds.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`).

- `eq:full`, `sec:full` — `Papers.arxiv_2209_00100.IsDiffSol.interior_regular`,
  `Papers.arxiv_2209_00100.exists_isDiffSol_regular`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_00100

open Filter Function MeasureTheory Metric Set TauCeti
open scoped Convolution ENNReal Interval NNReal Topology

noncomputable section

private lemma holderWith_half_of_holderWith_one {L : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    {g : ℝ → ℝ} (hL : HolderWith L 1 g) (hbd : ∀ y, ‖g y‖ ≤ M) :
    HolderWith (L + (2 * M).toNNReal) (1 / 2 : ℝ≥0) g := by
  have hlip : LipschitzWith L g := holderWith_one.mp hL
  intro x y
  rw [edist_dist, edist_dist]
  set a : ℝ := dist x y
  have ha : 0 ≤ a := dist_nonneg
  have hdist1 : dist (g x) (g y) ≤ (L : ℝ) * a := hlip.dist_le_mul x y
  have hdist2 : dist (g x) (g y) ≤ 2 * M := by
    rw [dist_eq_norm]
    exact (norm_sub_le (g x) (g y)).trans (by linarith [hbd x, hbd y])
  have hbound : dist (g x) (g y) ≤ ((L : ℝ) + 2 * M) * a ^ (1 / 2 : ℝ) := by
    rcases le_total a 1 with ha1 | ha1
    · have ha_sq : a ≤ a ^ (1 / 2 : ℝ) := by
        have hrp : a ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ha ha1 (by norm_num)
        calc a = a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add' ha (by norm_num)]
              norm_num
          _ ≤ 1 * a ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hrp (Real.rpow_nonneg ha _)
          _ = a ^ (1 / 2 : ℝ) := one_mul _
      calc dist (g x) (g y) ≤ (L : ℝ) * a := hdist1
        _ ≤ (L : ℝ) * a ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left ha_sq L.coe_nonneg
        _ ≤ ((L : ℝ) + 2 * M) * a ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ha _)
    · have ha_ge : (1 : ℝ) ≤ a ^ (1 / 2 : ℝ) := Real.one_le_rpow ha1 (by norm_num)
      calc dist (g x) (g y) ≤ 2 * M := hdist2
        _ = 2 * M * 1 := (mul_one _).symm
        _ ≤ 2 * M * a ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left ha_ge (by positivity)
        _ ≤ ((L : ℝ) + 2 * M) * a ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith [L.coe_nonneg]) (Real.rpow_nonneg ha _)
  have hcoe : ((L + (2 * M).toNNReal : ℝ≥0) : ℝ) = (L : ℝ) + 2 * M := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]
  have hrhs : (↑(L + (2 * M).toNNReal) : ℝ≥0∞) *
      ENNReal.ofReal a ^ ((1 / 2 : ℝ≥0) : ℝ) =
      ENNReal.ofReal (((L : ℝ) + 2 * M) * a ^ (1 / 2 : ℝ)) := by
    have hp : ENNReal.ofReal (a ^ (1 / 2 : ℝ)) =
        ENNReal.ofReal a ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      simpa using (ENNReal.ofReal_rpow_of_nonneg ha (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm
    rw [← hp, ← ENNReal.ofReal_coe_nnreal, hcoe, ← ENNReal.ofReal_mul (by positivity)]
  rw [hrhs]
  exact ENNReal.ofReal_le_ofReal hbound

private lemma continuousOn_intervalIntegral_lip {T B : ℝ} {L : ℝ≥0} (hT : 0 < T) (hB : 0 ≤ B)
    {w : ℝ → ℝ → ℝ} (hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ univ))
    (hw_bd : ∀ s ∈ Icc 0 T, ∀ x, |w s x| ≤ B)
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
    rw [Real.norm_eq_abs]
    exact hw_bd s hs' x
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

private lemma continuous_deriv_heatCauchyPotential {u₀ : ℝ → ℝ} {Lu : ℝ≥0}
    (hu₀_cd : ContDiff ℝ 2 u₀) (hu₀_lip : LipschitzWith Lu u₀) :
    Continuous (Function.uncurry fun r x ↦ deriv (heatCauchyPotential u₀ r) x) := by
  have hu₀_cd1 : ContDiff ℝ 1 u₀ := hu₀_cd.of_le (by norm_num)
  have hfderiv_bd : ∀ y, ‖fderiv ℝ u₀ y‖ ≤ (Lu : ℝ) := fun y ↦
    norm_fderiv_le_of_lipschitz (𝕜 := ℝ) hu₀_lip
  have hcont_fd : Continuous (fun p : ℝ × ℝ ↦
      heatCauchyPotential (fderiv ℝ u₀) p.1 p.2) :=
    continuous_heatCauchyPotential (hu₀_cd1.continuous_fderiv one_ne_zero) hfderiv_bd
  have heq : (Function.uncurry fun r x ↦ deriv (heatCauchyPotential u₀ r) x) =
      fun p : ℝ × ℝ ↦ (heatCauchyPotential (fderiv ℝ u₀) p.1 p.2) 1 := by
    ext ⟨r, x⟩
    simp only [Function.uncurry_apply_pair, ← fderiv_apply_one_eq_deriv]
    rw [fderiv_heatCauchyPotential hu₀_cd1 hfderiv_bd r]
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp hcont_fd

private lemma continuousOn_deriv_deriv_heatCauchyPotential {u₀ : ℝ → ℝ} {Mu : ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_norm : ∀ y, ‖u₀ y‖ ≤ Mu) :
    ContinuousOn (Function.uncurry fun r x ↦ deriv (deriv (heatCauchyPotential u₀ r)) x)
      (Ioi 0 ×ˢ univ) := by
  have hK2_cont : Continuous (fun y : ℝ ↦ iteratedFDeriv ℝ 2 (heatKernel 1 : ℝ → ℝ) y) :=
    (contDiff_heatKernel (E := ℝ) 1 (k := 2)).continuous_iteratedFDeriv le_rfl
  have hK2_scalar_cont : Continuous (fun y : ℝ ↦ iteratedDeriv 2 (heatKernel 1 : ℝ → ℝ) y) := by
    have heq : (fun y : ℝ ↦ iteratedDeriv 2 (heatKernel 1 : ℝ → ℝ) y) =
        fun y ↦ (iteratedFDeriv ℝ 2 (heatKernel 1 : ℝ → ℝ) y) (fun _ ↦ 1) := by
      ext y; exact iteratedDeriv_eq_iteratedFDeriv
    rw [heq]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ) ℝ (fun _ ↦ 1)).continuous.comp
      hK2_cont
  have hK2_int : Integrable (fun y : ℝ ↦ ‖iteratedFDeriv ℝ 2 (heatKernel 1 : ℝ → ℝ) y‖ * Mu) := by
    have h1 := integrable_norm_iteratedFDeriv_heatKernel_mul_rpow (E := ℝ) zero_lt_one 2
      (le_refl (0 : ℝ))
    simp only [Real.rpow_zero, mul_one] at h1
    exact h1.mul_const Mu
  have hint_cont : Continuous (fun p : ℝ × ℝ ↦
      ∫ y : ℝ, iteratedDeriv 2 (heatKernel 1 : ℝ → ℝ) y * u₀ (p.2 - Real.sqrt p.1 * y)) := by
    refine continuous_of_dominated
      (bound := fun y ↦ ‖iteratedFDeriv ℝ 2 (heatKernel 1 : ℝ → ℝ) y‖ * Mu)
      (fun p ↦ (hK2_scalar_cont.mul (hu₀_cont.comp
        (continuous_const.sub (continuous_const.mul continuous_id)))).aestronglyMeasurable)
      (fun p ↦ ae_of_all _ fun y ↦ ?_) hK2_int (ae_of_all _ fun y ↦ ?_)
    · rw [norm_mul]
      have h1 : ‖iteratedDeriv 2 (heatKernel 1 : ℝ → ℝ) y‖ ≤
          ‖iteratedFDeriv ℝ 2 (heatKernel 1 : ℝ → ℝ) y‖ := by
        rw [iteratedDeriv_eq_iteratedFDeriv]
        simpa using (iteratedFDeriv ℝ 2 (heatKernel 1 : ℝ → ℝ) y).le_opNorm (fun _ : Fin 2 ↦ 1)
      exact mul_le_mul h1 (hu₀_norm _) (norm_nonneg _) (norm_nonneg _)
    · exact continuous_const.mul (hu₀_cont.comp
        (continuous_snd.sub ((Real.continuous_sqrt.comp continuous_fst).mul continuous_const)))
  have hfac_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (Real.sqrt p.1)⁻¹ ^ 2) (Ioi 0 ×ˢ univ) := by
    refine ContinuousOn.pow ?_ 2
    exact (Real.continuous_sqrt.comp continuous_fst).continuousOn.inv₀
      fun p hp ↦ (Real.sqrt_pos.mpr hp.1).ne'
  refine (hfac_cont.mul hint_cont.continuousOn).congr fun ⟨r, x⟩ ⟨hr, _⟩ ↦ ?_
  dsimp only [Function.uncurry_apply_pair]
  have hdd : deriv (deriv (heatCauchyPotential u₀ r)) x =
      iteratedFDeriv ℝ 2 (heatKernel r ⋆ u₀) x (fun _ ↦ 1) := by
    rw [← iteratedDeriv_one, ← iteratedDeriv_succ', iteratedDeriv_eq_iteratedFDeriv,
      heatCauchyPotential_eq_convolution_fun u₀ hr]
  rw [hdd, iteratedFDeriv_heatKernel_convolution_eq_smul_integral hr hu₀_cont.aestronglyMeasurable
    (ae_of_all _ hu₀_norm) 2 x]
  simp only [smul_apply, smul_eq_mul]
  congr 1
  have hint : Integrable (fun y : ℝ ↦ (iteratedFDeriv ℝ 2 (heatKernel 1 : ℝ → ℝ) y).smulRight
      (u₀ (x - Real.sqrt r • y))) := by
    have hmeas : AEStronglyMeasurable (fun y : ℝ ↦
        (iteratedFDeriv ℝ 2 (heatKernel 1 : ℝ → ℝ) y).smulRight (u₀ (x - Real.sqrt r • y))) := by
      refine Continuous.aestronglyMeasurable ?_
      rw [continuous_iff_continuousAt]
      intro y₀
      have h1 : ContinuousAt (fun y : ℝ ↦ iteratedFDeriv ℝ 2 (heatKernel 1 : ℝ → ℝ) y) y₀ :=
        hK2_cont.continuousAt
      have h2 : ContinuousAt (fun y : ℝ ↦ u₀ (x - Real.sqrt r • y)) y₀ :=
        (hu₀_cont.comp (continuous_const.sub (continuous_const.mul continuous_id))).continuousAt
      let ev := ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 2 ↦ ℝ) ℝ
      exact ev.continuous₂.continuousAt.comp (h1.prodMk h2)
    refine hK2_int.mono' hmeas (ae_of_all _ fun y ↦ ?_)
    rw [ContinuousMultilinearMap.norm_smulRight]
    exact mul_le_mul_of_nonneg_left (hu₀_norm _) (norm_nonneg _)
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ) ℝ (fun _ ↦ 1)
  have hcomm := L.integral_comp_comm hint
  change L (∫ y, (iteratedFDeriv ℝ 2 (heatKernel 1 : ℝ → ℝ) y).smulRight
    (u₀ (x - Real.sqrt r • y))) = _
  rw [← hcomm]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [L, ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.smulRight_apply,
    smul_eq_mul, iteratedDeriv_eq_iteratedFDeriv]

private lemma continuousOn_deriv_heatDuhamelPotential_slab {R M_F : ℝ} (hR : 0 < R)
    {F : ℝ → ℝ → ℝ} (hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 R ×ˢ univ))
    (hF_bd : ∀ s ∈ Icc 0 R, ∀ y, ‖F s y‖ ≤ M_F) :
    ContinuousOn (Function.uncurry fun r x ↦ deriv (heatDuhamelPotential F r) x)
      (Icc 0 R ×ˢ univ) := by
  let F_ext : ℝ → ℝ → ℝ := fun s y ↦ F (max 0 (min s R)) y
  have hclamp_mem : ∀ s : ℝ, max 0 (min s R) ∈ Icc 0 R := fun s ↦
    ⟨le_max_left _ _, max_le hR.le (min_le_right _ _)⟩
  have hF_ext_cont : Continuous (Function.uncurry F_ext) := by
    have hmap : Continuous fun p : ℝ × ℝ ↦ (max 0 (min p.1 R), p.2) :=
      (continuous_const.max (continuous_fst.min continuous_const)).prodMk continuous_snd
    exact hF_cont.comp_continuous hmap fun p ↦ ⟨hclamp_mem p.1, mem_univ p.2⟩
  have hF_ext_bd : ∀ s y, ‖F_ext s y‖ ≤ M_F := fun s y ↦ hF_bd _ (hclamp_mem s) y
  have hfd_cont : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (heatDuhamelPotential F_ext p.1) p.2)
      (Icc 0 R ×ˢ univ) :=
    (continuousOn_fderiv_heatDuhamelPotential hF_ext_cont hF_ext_bd).mono
      (prod_mono Icc_subset_Ici_self Subset.rfl)
  have hd_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (heatDuhamelPotential F_ext p.1) p.2)
      (Icc 0 R ×ˢ univ) := by
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn hfd_cont
    refine hcomp.congr fun p _ ↦ ?_
    exact (fderiv_apply_one_eq_deriv).symm
  refine hd_cont.congr fun ⟨r, x⟩ ⟨hr, _⟩ ↦ ?_
  dsimp only [Function.uncurry_apply_pair]
  have heq : heatDuhamelPotential F r = heatDuhamelPotential F_ext r := by
    ext y
    rw [heatDuhamelPotential_def, heatDuhamelPotential_def]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.1] at hs
    have hsR : s ∈ Icc 0 R := ⟨hs.1, hs.2.trans hr.2⟩
    have hFs : F s = F_ext s := funext fun z ↦ by
      simp only [F_ext, min_eq_left hsR.2, max_eq_right hsR.1]
    rw [hFs]
  rw [heq]

private lemma continuousOn_deriv_deriv_heatDuhamelPotential_slab {R M_F : ℝ} {Lip_F : ℝ≥0}
    (hMF0 : 0 ≤ M_F) {F : ℝ → ℝ → ℝ} (hF_sm : StronglyMeasurable (Function.uncurry F))
    (hF_bd : ∀ s ∈ Icc 0 R, ∀ y, ‖F s y‖ ≤ M_F)
    (hF_lip : ∀ s ∈ Icc 0 R, HolderWith Lip_F 1 (F s)) :
    ContinuousOn (Function.uncurry fun r x ↦ deriv (deriv (heatDuhamelPotential F r)) x)
      (Icc 0 R ×ˢ univ) := by
  obtain ⟨C, hC⟩ := exists_holderWith_iteratedFDeriv_two_heatDuhamelPotential_slab
    (E := ℝ) (F := ℝ) (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num)
  have hF_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 R), ∀ᵐ y, ‖F s y‖ ≤ M_F :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ae_of_all _ fun y ↦
      hF_bd s (Ioo_subset_Icc_self hs) y
  have hF_half : ∀ᵐ s ∂volume.restrict (Ioo 0 R),
      HolderWith (Lip_F + (2 * M_F).toNNReal) (1 / 2 : ℝ≥0) (F s) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
      holderWith_half_of_holderWith_one hMF0 (hF_lip s (Ioo_subset_Icc_self hs))
        (hF_bd s (Ioo_subset_Icc_self hs))
  have hH_cont := (hC hF_sm hF_ae hF_half).continuous (by norm_num)
  have h2_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      iteratedFDeriv ℝ 2 (heatDuhamelPotential F p.1) p.2) (Icc 0 R ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let map : (Icc (0 : ℝ) R ×ˢ (univ : Set ℝ)) → ParabolicSpaceTime.slab (E := ℝ) 0 R :=
      fun p ↦ ParabolicSpaceTime.slabMk (a := (0 : ℝ)) (b := R) p.1.2 ⟨p.1.1, p.2.1⟩
    have hmap : Continuous map := ParabolicSpaceTime.continuous_slabMk.comp
      ((continuous_snd.comp continuous_subtype_val).prodMk
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _))
    convert hH_cont.comp hmap using 1
    ext ⟨⟨r, x⟩, hx⟩
    simp [map, ParabolicSpaceTime.time_slabMk, ParabolicSpaceTime.space_slabMk]
  have hev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ) ℝ
    (fun _ ↦ 1)).continuous.comp_continuousOn h2_cont
  refine hev.congr fun ⟨r, x⟩ _ ↦ ?_
  dsimp only [Function.uncurry_apply_pair, ContinuousMultilinearMap.apply_apply]
  rw [← iteratedDeriv_one, ← iteratedDeriv_succ', iteratedDeriv_eq_iteratedFDeriv]
  rfl

private lemma slab_solution_regular {T ε μ Mu Mv : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {u₀ v₀ : ℝ → ℝ} (hu₀_cd : ContDiff ℝ 2 u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_le : ∀ x, u₀ x ≤ Mu) {Lu : ℝ≥0} (hu₀_lip : LipschitzWith Lu u₀)
    (hv₀_cd : ContDiff ℝ 2 v₀) (hv₀_nn : ∀ x, 0 ≤ v₀ x) (hv₀_le : ∀ x, v₀ x ≤ Mv)
    {Lv : ℝ≥0} (hv₀_lip : LipschitzWith Lv v₀) :
    ∃ u v : ℝ → ℝ → ℝ, IsDiffSolOn T ε μ u₀ v₀ u v ∧
      (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (u t)) ∧
      ContinuousOn (Function.uncurry fun t x ↦ deriv (u t) x) (Icc 0 T ×ˢ univ) ∧
      ContinuousOn (Function.uncurry fun t x ↦ deriv (deriv (u t)) x) (Ioc 0 T ×ˢ univ) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 T, ∀ x,
        |deriv (u t) x| ≤ M ∧
        |deriv (deriv (u t)) x| ≤ M * (t ^ (-1 / 2 : ℝ) + 1)) := by
  have hu₀_cont : Continuous u₀ := hu₀_cd.continuous
  have hMu0 : 0 ≤ Mu := (hu₀_nn 0).trans (hu₀_le 0)
  have hMv0 : 0 ≤ Mv := (hv₀_nn 0).trans (hv₀_le 0)
  have hu₀_norm : ∀ y, ‖u₀ y‖ ≤ Mu := fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu₀_nn y)]; exact hu₀_le y
  set R : ℝ := ε * T
  have hR : 0 < R := mul_pos hε hT
  set U_max : ℝ := Mu * Real.exp (max (Mv - μ) 0 * T / ε) + 1
  set K : ℝ := (Mv + |μ|) / ε ^ 2 + 1
  have hU0 : 0 ≤ U_max := add_nonneg (mul_nonneg hMu0 (Real.exp_pos _).le) zero_le_one
  have hKpos : 0 < K := by dsimp only [K]; positivity
  set M_F : ℝ := Real.exp (K * R) * (2 * K * U_max)
  have hMF0 : 0 ≤ M_F := by positivity
  obtain ⟨ũ, hũ_sm, hũ_bd0, hũ_0, hũ_fix⟩ := exists_slab_duhamel_limit hT hε hu₀_cont hu₀_nn
    hu₀_le hv₀_cd.continuous hv₀_nn hv₀_le
  obtain ⟨Lip_u, Lip_F, hũ_lip, hF_lip, hũ_cont⟩ := slab_duhamel_lipschitz hT hε hu₀_cont hu₀_nn
    hu₀_le hu₀_lip hv₀_cd.continuous hv₀_nn hv₀_le hv₀_lip hũ_sm hũ_0 hũ_fix
  obtain ⟨hũ_bd, hũ_pde⟩ := slab_duhamel_pde_unclamped hT hε hu₀_nn hu₀_le
    hv₀_cd.continuous hv₀_nn hv₀_le hũ_sm hũ_cont hũ_0 hũ_bd0 hF_lip hũ_fix
  let F : ℝ → ℝ → ℝ := clampedForcing ε μ K U_max v₀ ũ
  have hF_sm : StronglyMeasurable (Function.uncurry F) :=
    stronglyMeasurable_clampedForcing hv₀_cd.continuous hũ_sm
  have hF_bd : ∀ s ∈ Icc 0 R, ∀ y, ‖F s y‖ ≤ M_F := fun s hs y ↦
    (clampedForcing_bd (μ := μ) (R := R) hε hU0 hv₀_nn hv₀_le ũ hs y).2.2
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 R ×ˢ univ) := by
    have hcl_cont : ContinuousOn (Function.uncurry fun s y ↦ clamp0 U_max (ũ s y))
        (Icc 0 R ×ˢ univ) := by
      simp only [Function.uncurry_def, clamp0_def]
      exact (continuous_const.max (continuous_id.min continuous_const)).comp_continuousOn hũ_cont
    have hcl_bd : ∀ s ∈ Icc 0 R, ∀ y, |clamp0 U_max (ũ s y)| ≤ U_max := fun s _ y ↦ by
      rw [abs_of_nonneg (clamp0_nonneg U_max _)]; exact clamp0_le hU0 _
    have hcl_lip : ∀ s ∈ Icc 0 R, LipschitzWith Lip_u (fun y ↦ clamp0 U_max (ũ s y)) :=
      fun s hs ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, Real.dist_eq]
        exact (abs_clamp0_sub_le U_max _ _).trans
          (by simpa [Real.dist_eq] using (hũ_lip s hs).dist_le_mul x y)
    have hI_cont := continuousOn_intervalIntegral_lip hR hU0 hcl_cont hcl_bd hcl_lip
    have hV_cont : ContinuousOn (Function.uncurry (clampedNutrient ε U_max v₀ ũ))
        (Icc 0 R ×ˢ univ) := by
      simp only [Function.uncurry_def, clampedNutrient_def]
      exact (hv₀_cd.continuous.comp continuous_snd).continuousOn.mul
        (Real.continuous_exp.comp_continuousOn (hI_cont.const_mul ε⁻¹).neg)
    have hprod_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (K * p.1) *
        (ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ ũ p.1 p.2 - μ) + K) *
        clamp0 U_max (ũ p.1 p.2)) (Icc 0 R ×ˢ univ) :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).mul
        (((hV_cont.sub continuousOn_const).const_mul _).add continuousOn_const)).mul hcl_cont
    refine hprod_cont.congr fun ⟨s, y⟩ ⟨hs, _⟩ ↦ ?_
    exact clampedForcing_of_nonneg ε μ K U_max v₀ ũ hs.1 y
  have hũ_slice : ∀ r ∈ Icc 0 R, ũ r = Real.exp (-K * r) •
      (heatCauchyPotential u₀ r + heatDuhamelPotential F r) := fun r hr ↦ by
    ext x
    rcases hr.1.eq_or_lt with rfl | hrpos
    · simp [hũ_0 x, heatCauchyPotential_zero, heatDuhamelPotential_zero]
    · exact hũ_fix r ⟨hrpos, hr.2⟩ x
  have hcp_cd : ∀ r ∈ Icc 0 R, ContDiff ℝ 2 (heatCauchyPotential u₀ r) := fun r hr ↦ by
    rcases hr.1.eq_or_lt with rfl | hrpos
    · simpa [heatCauchyPotential_zero] using hu₀_cd
    · rw [heatCauchyPotential_eq_convolution_fun u₀ hrpos]
      exact (contDiff_heatKernel_convolution hrpos (ae_of_all _ hu₀_norm)).of_le (by simp)
  have hduh_cd : ∀ r ∈ Icc 0 R, ContDiff ℝ 2 (heatDuhamelPotential F r) := fun r hr ↦ by
    rcases hr.1.eq_or_lt with rfl | hrpos
    · rw [heatDuhamelPotential_zero]
      exact contDiff_const (c := (0 : ℝ))
    · exact contDiff_heatDuhamelPotential_of_holderWith hF_sm
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ae_of_all _ fun y ↦
          hF_bd s ⟨hs.1.le, hs.2.le.trans hr.2⟩ y)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
          hF_lip s ⟨hs.1.le, hs.2.le.trans hr.2⟩) zero_lt_one hrpos
  have hũ_cd : ∀ r ∈ Icc 0 R, ContDiff ℝ 2 (ũ r) := fun r hr ↦ by
    rw [hũ_slice r hr]
    exact contDiff_const.smul ((hcp_cd r hr).add (hduh_cd r hr))
  have hd1_eq : ∀ r ∈ Icc 0 R, ∀ x, deriv (ũ r) x = Real.exp (-K * r) *
      (deriv (heatCauchyPotential u₀ r) x + deriv (heatDuhamelPotential F r) x) := fun r hr x ↦ by
    have h1 := ((hcp_cd r hr).differentiable (by norm_num) x).hasDerivAt
    have h2 := ((hduh_cd r hr).differentiable (by norm_num) x).hasDerivAt
    have h3 : HasDerivAt (ũ r) (Real.exp (-K * r) *
        (deriv (heatCauchyPotential u₀ r) x + deriv (heatDuhamelPotential F r) x)) x := by
      rw [hũ_slice r hr]
      exact (h1.add h2).const_mul (Real.exp (-K * r))
    exact h3.deriv
  have hd2_eq : ∀ r ∈ Icc 0 R, ∀ x, deriv (deriv (ũ r)) x = Real.exp (-K * r) *
      (deriv (deriv (heatCauchyPotential u₀ r)) x +
        deriv (deriv (heatDuhamelPotential F r)) x) := fun r hr x ↦ by
    have hfun : deriv (ũ r) = fun y ↦ Real.exp (-K * r) *
        (deriv (heatCauchyPotential u₀ r) y + deriv (heatDuhamelPotential F r) y) :=
      funext (hd1_eq r hr)
    have h1 := ((hcp_cd r hr).deriv'.differentiable one_ne_zero x).hasDerivAt
    have h2 := ((hduh_cd r hr).deriv'.differentiable one_ne_zero x).hasDerivAt
    have h3 : HasDerivAt (deriv (ũ r)) (Real.exp (-K * r) *
        (deriv (deriv (heatCauchyPotential u₀ r)) x +
          deriv (deriv (heatDuhamelPotential F r)) x)) x := by
      rw [hfun]
      exact (h1.add h2).const_mul (Real.exp (-K * r))
    exact h3.deriv
  have hd1_cont_ũ : ContinuousOn (Function.uncurry fun r x ↦ deriv (ũ r) x) (Icc 0 R ×ˢ univ) := by
    have hcp1 : ContinuousOn (Function.uncurry fun r x ↦ deriv (heatCauchyPotential u₀ r) x)
        (Icc 0 R ×ˢ univ) :=
      (continuous_deriv_heatCauchyPotential hu₀_cd hu₀_lip).continuousOn
    have hduh1 := continuousOn_deriv_heatDuhamelPotential_slab hR hF_cont hF_bd
    have hcomb : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-K * p.1) *
        (deriv (heatCauchyPotential u₀ p.1) p.2 +
          deriv (heatDuhamelPotential F p.1) p.2)) (Icc 0 R ×ˢ univ) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).mul
        (hcp1.add hduh1)
    exact hcomb.congr fun ⟨r, x⟩ ⟨hr, _⟩ ↦ hd1_eq r hr x
  have hd2_cont_ũ : ContinuousOn (Function.uncurry fun r x ↦ deriv (deriv (ũ r)) x)
      (Ioc 0 R ×ˢ univ) := by
    have hcp2 : ContinuousOn (Function.uncurry fun r x ↦
        deriv (deriv (heatCauchyPotential u₀ r)) x) (Ioc 0 R ×ˢ univ) :=
      (continuousOn_deriv_deriv_heatCauchyPotential hu₀_cont hu₀_norm).mono
        (prod_mono Ioc_subset_Ioi_self Subset.rfl)
    have hduh2 : ContinuousOn (Function.uncurry fun r x ↦
        deriv (deriv (heatDuhamelPotential F r)) x) (Ioc 0 R ×ˢ univ) :=
      (continuousOn_deriv_deriv_heatDuhamelPotential_slab hMF0 hF_sm hF_bd hF_lip).mono
        (prod_mono Ioc_subset_Icc_self Subset.rfl)
    have hcomb : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-K * p.1) *
        (deriv (deriv (heatCauchyPotential u₀ p.1)) p.2 +
          deriv (deriv (heatDuhamelPotential F p.1)) p.2)) (Ioc 0 R ×ˢ univ) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).mul
        (hcp2.add hduh2)
    exact hcomb.congr fun ⟨r, x⟩ ⟨hr, _⟩ ↦ hd2_eq r (Ioc_subset_Icc_self hr) x
  obtain ⟨C₁, _, hC₁⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := ℝ) 1 (by norm_num : (0:ℝ) ≤ 1)
  obtain ⟨C₂, _, hC₂⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := ℝ) 2 (by norm_num : (0:ℝ) ≤ 1)
  obtain ⟨Cd₁, hCd₁⟩ := exists_norm_fderiv_heatDuhamelPotential_le (E := ℝ) (F := ℝ)
  obtain ⟨Cd₂, hCd₂⟩ :=
    exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le (E := ℝ) (F := ℝ) (α := 1) zero_lt_one
  set B₁ : ℝ := (Lu : ℝ) * C₁ + max Cd₁ 0 * M_F * Real.sqrt R
  set B₂a : ℝ := (Lu : ℝ) * C₂ * ε ^ (-1 / 2 : ℝ)
  set B₂b : ℝ := max Cd₂ 0 * (Lip_F : ℝ) * R ^ (1 / 2 : ℝ)
  have hiter_bd : ∀ t ∈ Ioc 0 T, ∀ y,
      ‖iteratedFDeriv ℝ 1 (ũ (ε * t)) y‖ ≤ B₁ ∧
      ‖iteratedFDeriv ℝ 2 (ũ (ε * t)) y‖ ≤ B₂a * t ^ (-1 / 2 : ℝ) + B₂b := by
    intro t ht y
    have hεt : 0 < ε * t := mul_pos hε ht.1
    have hεt_le : ε * t ≤ R := mul_le_mul_of_nonneg_left ht.2 hε.le
    have hεt_cc : ε * t ∈ Icc 0 R := ⟨hεt.le, hεt_le⟩
    have hexp1 : Real.exp (-K * (ε * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hKpos.le) hεt.le)
    have hF_ae : ∀ᵐ r' ∂volume.restrict (Ioo 0 (ε * t)), ∀ᵐ z, ‖F r' z‖ ≤ M_F :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun r' hr' ↦ ae_of_all _ fun z ↦
        hF_bd r' ⟨hr'.1.le, hr'.2.le.trans hεt_le⟩ z
    have hF_lip_ae : ∀ᵐ r' ∂volume.restrict (Ioo 0 (ε * t)), HolderWith Lip_F 1 (F r') :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun r' hr' ↦
        hF_lip r' ⟨hr'.1.le, hr'.2.le.trans hεt_le⟩
    constructor
    · have h1 : ContDiffAt ℝ (1 : ℕ) (heatCauchyPotential u₀ (ε * t)) y :=
        ((hcp_cd _ hεt_cc).of_le (show ((1 : ℕ) : WithTop ℕ∞) ≤ 2 by norm_num)).contDiffAt
      have h2 : ContDiffAt ℝ (1 : ℕ) (heatDuhamelPotential F (ε * t)) y :=
        ((hduh_cd _ hεt_cc).of_le (show ((1 : ℕ) : WithTop ℕ∞) ≤ 2 by norm_num)).contDiffAt
      have hsum : ContDiffAt ℝ (1 : ℕ)
          (heatCauchyPotential u₀ (ε * t) + heatDuhamelPotential F (ε * t)) y := h1.add h2
      rw [hũ_slice _ hεt_cc, iteratedFDeriv_const_smul_apply (i := 1) hsum,
        iteratedFDeriv_add_apply (i := 1) h1 h2, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_of_le_one_left (norm_nonneg _) hexp1).trans ((norm_add_le _ _).trans ?_)
      have hb_cp : ‖iteratedFDeriv ℝ 1 (heatCauchyPotential u₀ (ε * t)) y‖ ≤ (Lu : ℝ) * C₁ := by
        rw [heatCauchyPotential_eq_convolution_fun u₀ hεt]
        have ha := norm_iteratedFDeriv_heatKernel_convolution_le_of_holderWith (E := ℝ) (F := ℝ)
          hεt (ae_of_all _ hu₀_norm) hu₀_lip.holderWith one_ne_zero y
        have hb := mul_le_mul_of_nonneg_left (hC₁ (ε * t) hεt) Lu.coe_nonneg
        simp only [Nat.cast_one, sub_self, zero_div, Real.rpow_zero, mul_one] at hb
        exact ha.trans hb
      have hb_duh : ‖iteratedFDeriv ℝ 1 (heatDuhamelPotential F (ε * t)) y‖ ≤
          max Cd₁ 0 * M_F * Real.sqrt R := by
        rw [norm_iteratedFDeriv_one]
        exact (hCd₁ hF_sm hF_ae hεt y).trans (mul_le_mul
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hMF0)
          (Real.sqrt_le_sqrt hεt_le) (Real.sqrt_nonneg _) (by positivity))
      exact add_le_add hb_cp hb_duh
    · have h1 : ContDiffAt ℝ (2 : ℕ) (heatCauchyPotential u₀ (ε * t)) y :=
        ((hcp_cd _ hεt_cc).of_le (show ((2 : ℕ) : WithTop ℕ∞) ≤ 2 by norm_num)).contDiffAt
      have h2 : ContDiffAt ℝ (2 : ℕ) (heatDuhamelPotential F (ε * t)) y :=
        ((hduh_cd _ hεt_cc).of_le (show ((2 : ℕ) : WithTop ℕ∞) ≤ 2 by norm_num)).contDiffAt
      have hsum : ContDiffAt ℝ (2 : ℕ)
          (heatCauchyPotential u₀ (ε * t) + heatDuhamelPotential F (ε * t)) y := h1.add h2
      rw [hũ_slice _ hεt_cc, iteratedFDeriv_const_smul_apply (i := 2) hsum,
        iteratedFDeriv_add_apply (i := 2) h1 h2, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_of_le_one_left (norm_nonneg _) hexp1).trans ((norm_add_le _ _).trans ?_)
      have hb_cp : ‖iteratedFDeriv ℝ 2 (heatCauchyPotential u₀ (ε * t)) y‖ ≤
          B₂a * t ^ (-1 / 2 : ℝ) := by
        rw [heatCauchyPotential_eq_convolution_fun u₀ hεt]
        have ha := norm_iteratedFDeriv_heatKernel_convolution_le_of_holderWith (E := ℝ) (F := ℝ)
          hεt (ae_of_all _ hu₀_norm) hu₀_lip.holderWith two_ne_zero y
        have hb := mul_le_mul_of_nonneg_left (hC₂ (ε * t) hεt) Lu.coe_nonneg
        have hexp : ((1 : ℝ) - (2 : ℕ)) / 2 = -1 / 2 := by norm_num
        rw [hexp, Real.mul_rpow hε.le ht.1.le] at hb
        calc ‖iteratedFDeriv ℝ 2 (heatKernel (ε * t) ⋆ u₀) y‖
            ≤ (Lu : ℝ) * (C₂ * (ε ^ (-1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ))) := ha.trans hb
          _ = B₂a * t ^ (-1 / 2 : ℝ) := by dsimp only [B₂a]; ring
      have hb_duh : ‖iteratedFDeriv ℝ 2 (heatDuhamelPotential F (ε * t)) y‖ ≤ B₂b := by
        have ha := hCd₂ hF_sm hF_ae hF_lip_ae hεt y
        have hb := Real.rpow_le_rpow hεt.le hεt_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hc : Cd₂ * (Lip_F : ℝ) * (ε * t) ^ (((1 : ℝ≥0) : ℝ) / 2) ≤ B₂b := by
          simp only [NNReal.coe_one, B₂b]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) Lip_F.coe_nonneg)
            hb (Real.rpow_nonneg hεt.le _) (by positivity)
        exact ha.trans hc
      exact add_le_add hb_cp hb_duh
  let u : ℝ → ℝ → ℝ := fun t x ↦ ũ (ε * t) x
  let v : ℝ → ℝ → ℝ := fun t x ↦ v₀ x * Real.exp (-∫ s in (0 : ℝ)..t, u s x)
  have hmaps_cc : MapsTo (fun p : ℝ × ℝ ↦ (ε * p.1, p.2)) (Icc 0 T ×ˢ univ) (Icc 0 R ×ˢ univ) :=
    fun ⟨t, x⟩ ⟨ht, _⟩ ↦ ⟨⟨mul_nonneg hε.le ht.1, mul_le_mul_of_nonneg_left ht.2 hε.le⟩,
      mem_univ x⟩
  have hmaps_oc : MapsTo (fun p : ℝ × ℝ ↦ (ε * p.1, p.2)) (Ioc 0 T ×ˢ univ) (Ioc 0 R ×ˢ univ) :=
    fun ⟨t, x⟩ ⟨ht, _⟩ ↦ ⟨⟨mul_pos hε ht.1, mul_le_mul_of_nonneg_left ht.2 hε.le⟩, mem_univ x⟩
  have hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) :=
    hũ_cont.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn hmaps_cc
  have hu_slice_cont : ∀ x, ContinuousOn (fun s ↦ u s x) (Icc 0 T) := fun x ↦
    hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, mem_univ x⟩
  have hu_int : ∀ x {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T →
      IntervalIntegrable (fun s ↦ u s x) volume a b := fun x {a b} ha hb ↦
    ((hu_slice_cont x).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ) := by
    have hI_cont := continuousOn_intervalIntegral_lip hT hU0 hu_cont
      (fun s hs x ↦ by
        have hεs : ε * s ∈ Icc 0 R := ⟨mul_nonneg hε.le hs.1, mul_le_mul_of_nonneg_left hs.2 hε.le⟩
        rw [abs_of_nonneg (hũ_bd _ hεs x).1]; exact (hũ_bd _ hεs x).2)
      (fun s hs ↦ hũ_lip (ε * s) ⟨mul_nonneg hε.le hs.1, mul_le_mul_of_nonneg_left hs.2 hε.le⟩)
    exact (hv₀_cd.continuous.comp continuous_snd).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn hI_cont.neg)
  have hI_cd : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 fun y ↦ ∫ s in (0 : ℝ)..t, u s y := by
    intro t ht
    let bound : ℕ → ℝ → ℝ := fun k s ↦
      if k = 0 then U_max else if k = 1 then B₁ else B₂a * s ^ (-1 / 2 : ℝ) + B₂b
    refine contDiff_intervalIntegral (μ := volume) (a := (0 : ℝ)) (b := t) (N := 2) (u := u)
      ?_ ?_ (bound := bound) ?_ ?_
    · rw [uIoc_of_le ht.1.le, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hũ_cd (ε * s) ⟨mul_nonneg hε.le hs.1.le,
        mul_le_mul_of_nonneg_left (hs.2.le.trans ht.2.le) hε.le⟩
    · intro k hk y
      have hmeas_cp := aestronglyMeasurable_iteratedFDeriv_heatCauchy_slice (t := t) hε ht.1
        hu₀_cont hu₀_norm k y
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
      have hslice : u s = Real.exp (-K * (ε * s)) •
          (heatCauchyPotential u₀ (ε * s) + heatDuhamelPotential F (ε * s)) :=
        hũ_slice _ hεs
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
      have hs_oc : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2.le⟩
      have hεs : ε * s ∈ Icc 0 R :=
        ⟨mul_nonneg hε.le hs.1.le, mul_le_mul_of_nonneg_left hs_oc.2 hε.le⟩
      interval_cases k
      · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (hũ_bd _ hεs y).1]
        exact (hũ_bd _ hεs y).2
      · simpa [bound, u] using (hiter_bd s hs_oc y).1
      · simpa [bound, u] using (hiter_bd s hs_oc y).2
  have hsol_on : IsDiffSolOn T ε μ u₀ v₀ u v := by
    refine ⟨hu_cont, hv_cont, fun x ↦ ⟨by simp [u, hũ_0], by simp [v]⟩,
      ⟨max U_max Mv, fun t ht x ↦ ?_⟩, fun t ht x ↦ ?_⟩
    · have hεt : ε * t ∈ Icc 0 R := ⟨mul_nonneg hε.le ht.1, mul_le_mul_of_nonneg_left ht.2 hε.le⟩
      have hu_abs : |u t x| ≤ U_max := by
        rw [abs_of_nonneg (hũ_bd _ hεt x).1]; exact (hũ_bd _ hεt x).2
      have hv_nn : 0 ≤ v t x := mul_nonneg (hv₀_nn x) (Real.exp_pos _).le
      have hv_le : v t x ≤ Mv := by
        have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, u s x :=
          intervalIntegral.integral_nonneg ht.1 fun s hs ↦
            (hũ_bd _ ⟨mul_nonneg hε.le hs.1,
              mul_le_mul_of_nonneg_left (hs.2.trans ht.2) hε.le⟩ x).1
        exact (mul_le_of_le_one_right (hv₀_nn x) (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr hint_nn))).trans (hv₀_le x)
      have hv_abs : |v t x| ≤ Mv := by rw [abs_of_nonneg hv_nn]; exact hv_le
      exact ⟨hu_abs.trans (le_max_left _ _), hv_abs.trans (le_max_right _ _)⟩
    · have hεt : ε * t ∈ Ioo 0 R := ⟨mul_pos hε ht.1, mul_lt_mul_of_pos_left ht.2 hε⟩
      obtain ⟨hdu_tilde, hcd_tilde, hpde_tilde⟩ := hũ_pde (ε * t) hεt x
      have hdu : HasDerivAt (fun s ↦ u s x) (ε * deriv (fun r ↦ ũ r x) (ε * t)) t := by
        have hc := hdu_tilde.hasDerivAt.comp t ((hasDerivAt_id t).const_mul ε)
        simpa [Function.comp_def, u, mul_comm, mul_one] using hc
      have hI_deriv : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, u r x) (u t x) t := by
        have hu_at : ContinuousAt (fun s ↦ u s x) t :=
          (hu_slice_cont x).continuousAt (Icc_mem_nhds ht.1 ht.2)
        exact intervalIntegral.integral_hasDerivAt_right (hu_int x ⟨le_rfl, hT.le⟩ ⟨ht.1.le,
          ht.2.le⟩)
          (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
            (((hu_slice_cont x).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
            (Ioo_mem_nhds ht.1 ht.2)) hu_at
      have hdv : HasDerivAt (fun s ↦ v s x) (-(u t x * v t x)) t := by
        have hd := (hI_deriv.neg.exp).const_mul (v₀ x)
        refine hd.congr_deriv ?_; dsimp only [v]; simp only [Pi.neg_apply]; ring
      have hv_cd : ContDiffAt ℝ 2 (v t) x := (hv₀_cd.mul (hI_cd t ht).neg.exp).contDiffAt
      refine ⟨hdu.differentiableAt, hcd_tilde, hdv.differentiableAt, hv_cd, ?_, hdv.deriv⟩
      have hv_eq : v₀ x * Real.exp (-(ε⁻¹ * ∫ r' in (0 : ℝ)..(ε * t), ũ r' x)) = v t x := by
        have hch : (∫ s in (0 : ℝ)..t, u s x) = ε⁻¹ * ∫ r' in (0 : ℝ)..(ε * t), ũ r' x := by
          simpa [u, smul_eq_mul, mul_zero] using
            intervalIntegral.integral_comp_mul_left (fun r' ↦ ũ r' x) hε.ne' (a := (0 : ℝ)) (b := t)
        simp only [v, hch]
      rw [hdu.deriv]
      calc ε * deriv (fun r ↦ ũ r x) (ε * t) - ε * deriv (deriv (ũ (ε * t))) x
          = ε * (deriv (fun r ↦ ũ r x) (ε * t) - deriv (deriv (ũ (ε * t))) x) := by ring
        _ = ε * (ε⁻¹ ^ 2 * ũ (ε * t) x *
              (v₀ x * Real.exp (-(ε⁻¹ * ∫ r' in (0 : ℝ)..(ε * t), ũ r' x)) - μ)) := by
            rw [hpde_tilde]
        _ = ε⁻¹ * u t x * (v t x - μ) := by rw [hv_eq]; dsimp only [u]; field_simp [hε.ne']
  set M : ℝ := max (max B₁ 0) (max B₂a B₂b)
  have hM0 : 0 ≤ M := le_trans (le_max_right B₁ 0) (le_max_left _ _)
  refine ⟨u, v, hsol_on,
    fun t ht ↦ hũ_cd (ε * t) ⟨mul_nonneg hε.le ht.1, mul_le_mul_of_nonneg_left ht.2 hε.le⟩,
    hd1_cont_ũ.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
      hmaps_cc,
    hd2_cont_ũ.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
      hmaps_oc,
    M, hM0, fun t ht x ↦ ⟨?_, ?_⟩⟩
  · have h1 : |deriv (u t) x| ≤ ‖iteratedFDeriv ℝ 1 (ũ (ε * t)) x‖ := by
      rw [← Real.norm_eq_abs, ← fderiv_apply_one_eq_deriv, norm_iteratedFDeriv_one]
      simpa using (fderiv ℝ (ũ (ε * t)) x).le_opNorm (1 : ℝ)
    exact h1.trans ((hiter_bd t ht x).1.trans ((le_max_left _ _).trans (le_max_left _ _)))
  · have h2 : |deriv (deriv (u t)) x| ≤ ‖iteratedFDeriv ℝ 2 (ũ (ε * t)) x‖ := by
      rw [← Real.norm_eq_abs, ← iteratedDeriv_one, ← iteratedDeriv_succ',
        iteratedDeriv_eq_iteratedFDeriv]
      simpa using (iteratedFDeriv ℝ 2 (ũ (ε * t)) x).le_opNorm (fun _ : Fin 2 ↦ 1)
    have hM_a : B₂a ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hM_b : B₂b ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    calc |deriv (deriv (u t)) x| ≤ B₂a * t ^ (-1 / 2 : ℝ) + B₂b := h2.trans (hiter_bd t ht x).2
      _ ≤ M * t ^ (-1 / 2 : ℝ) + M :=
          add_le_add (mul_le_mul_of_nonneg_right hM_a (Real.rpow_nonneg ht.1.le _)) hM_b
      _ = M * (t ^ (-1 / 2 : ℝ) + 1) := by ring

/-- **Interior $C^{1,2}$ regularity and integrable derivative bounds**:
every global classical solution `(u, v)` of `IsDiffSol ε μ u₀ v₀ u v` arising from $C^2$ bounded
globally Lipschitz non-negative initial data satisfies `ContDiff ℝ 2 (u t)` for all `t ≥ 0`, joint
continuity of `∂_t u` and `∂_{xx} u` on `(0, ∞) × ℝ` and `∂_x u` on `[0, ∞) × ℝ`, and uniform
bounds `|∂_x u| ≤ M`, `|∂_{xx} u| ≤ M * (t ^ (-1/2) + 1)`, `|∂_t u| ≤ M * (t ^ (-1/2) + 1)` on
every finite slab `(0, T] × ℝ`. -/
theorem IsDiffSol.interior_regular {ε μ Mu Mv : ℝ} (hε : 0 < ε) {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hu₀_cd : ContDiff ℝ 2 u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_le : ∀ x, u₀ x ≤ Mu)
    (hu₀_lip : ∃ Lu : ℝ≥0, LipschitzWith Lu u₀)
    (hv₀_cd : ContDiff ℝ 2 v₀) (hv₀_nn : ∀ x, 0 ≤ v₀ x) (hv₀_le : ∀ x, v₀ x ≤ Mv)
    (hv₀_lip : ∃ Lv : ℝ≥0, LipschitzWith Lv v₀) :
    (∀ t ≥ 0, ContDiff ℝ 2 (u t)) ∧
    ContinuousOn (Function.uncurry fun t x ↦ deriv (fun s ↦ u s x) t) (Ioi 0 ×ˢ univ) ∧
    ContinuousOn (Function.uncurry fun t x ↦ deriv (u t) x) (Ici 0 ×ˢ univ) ∧
    ContinuousOn (Function.uncurry fun t x ↦ deriv (deriv (u t)) x) (Ioi 0 ×ˢ univ) ∧
    (∀ T > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 T, ∀ x,
      |deriv (u t) x| ≤ M ∧
      |deriv (deriv (u t)) x| ≤ M * (t ^ (-1 / 2 : ℝ) + 1) ∧
      |deriv (fun s ↦ u s x) t| ≤ M * (t ^ (-1 / 2 : ℝ) + 1)) := by
  obtain ⟨Lu, hLu⟩ := hu₀_lip
  obtain ⟨Lv, hLv⟩ := hv₀_lip
  have hslab : ∀ T > 0,
      (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (u t)) ∧
      ContinuousOn (Function.uncurry fun t x ↦ deriv (u t) x) (Icc 0 T ×ˢ univ) ∧
      ContinuousOn (Function.uncurry fun t x ↦ deriv (deriv (u t)) x) (Ioc 0 T ×ˢ univ) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 T, ∀ x,
        |deriv (u t) x| ≤ M ∧
        |deriv (deriv (u t)) x| ≤ M * (t ^ (-1 / 2 : ℝ) + 1)) := by
    intro T hT
    obtain ⟨u_T, v_T, hT_sol, hcd, hd1, hd2, M, hM0, hbd⟩ :=
      slab_solution_regular hT hε hu₀_cd hu₀_nn hu₀_le hLu hv₀_cd hv₀_nn hv₀_le hLv
    have heq : ∀ t ∈ Icc 0 T, u t = u_T t := fun t ht ↦
      funext fun x ↦ (eq_of_isDiffSolOn hT hε (h.isDiffSolOn hT) hT_sol t ht x).1
    refine ⟨fun t ht ↦ heq t ht ▸ hcd t ht,
      hd1.congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ by simp [heq t ht],
      hd2.congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ by simp [heq t (Ioc_subset_Icc_self ht)],
      M, hM0, fun t ht x ↦ ?_⟩
    rw [heq t (Ioc_subset_Icc_self ht)]
    exact hbd t ht x
  have hcd_all : ∀ t ≥ 0, ContDiff ℝ 2 (u t) := fun t ht ↦
    (hslab (t + 1) (by linarith)).1 t ⟨ht, by linarith⟩
  have hd1_cont : ContinuousOn (Function.uncurry fun t x ↦ deriv (u t) x) (Ici 0 ×ˢ univ) := by
    rintro ⟨t₀, x₀⟩ ⟨(ht₀ : 0 ≤ t₀), _⟩
    set T₀ : ℝ := t₀ + 1
    have hT₀ : 0 < T₀ := by linarith
    have hnhds : Icc 0 T₀ ×ˢ (univ : Set ℝ) ∈ 𝓝[Ici 0 ×ˢ univ] (t₀, x₀) := by
      refine Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
        ((isOpen_Iio.prod isOpen_univ).mem_nhds
          ⟨show t₀ < T₀ by dsimp only [T₀]; linarith, mem_univ x₀⟩))) ?_
      rintro ⟨t, x⟩ ⟨⟨ht_ici, _⟩, ⟨ht_iio, _⟩⟩
      exact ⟨⟨ht_ici, ht_iio.le⟩, mem_univ x⟩
    have hc := (hslab T₀ hT₀).2.1 (t₀, x₀) ⟨⟨ht₀, by dsimp only [T₀]; linarith⟩, mem_univ x₀⟩
    exact hc.mono_left (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hnhds))
  have hd2_cont : ContinuousOn (Function.uncurry fun t x ↦ deriv (deriv (u t)) x)
      (Ioi 0 ×ˢ univ) := by
    rintro ⟨t₀, x₀⟩ ⟨(ht₀ : 0 < t₀), _⟩
    set T₀ : ℝ := t₀ + 1
    have hT₀ : 0 < T₀ := by linarith
    have hnhds : Ioc 0 T₀ ×ˢ (univ : Set ℝ) ∈ 𝓝[Ioi 0 ×ˢ univ] (t₀, x₀) := by
      refine Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
        ((isOpen_Iio.prod isOpen_univ).mem_nhds
          ⟨show t₀ < T₀ by dsimp only [T₀]; linarith, mem_univ x₀⟩))) ?_
      rintro ⟨t, x⟩ ⟨⟨ht_ioi, _⟩, ⟨ht_iio, _⟩⟩
      exact ⟨⟨ht_ioi, ht_iio.le⟩, mem_univ x⟩
    have hc := (hslab T₀ hT₀).2.2.1 (t₀, x₀) ⟨⟨ht₀, by dsimp only [T₀]; linarith⟩, mem_univ x₀⟩
    exact hc.mono_left (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hnhds))
  have hdt_cont : ContinuousOn (Function.uncurry fun t x ↦ deriv (fun s ↦ u s x) t)
      (Ioi 0 ×ˢ univ) := by
    have hu_ioi := h.continuousOn_u.mono (prod_mono Ioi_subset_Ici_self Subset.rfl)
    have hv_ioi := h.continuousOn_v.mono (prod_mono Ioi_subset_Ici_self Subset.rfl)
    have hrhs : ContinuousOn (fun p : ℝ × ℝ ↦ ε * deriv (deriv (u p.1)) p.2 +
        ε⁻¹ * u p.1 p.2 * (v p.1 p.2 - μ)) (Ioi 0 ×ˢ univ) :=
      (hd2_cont.const_mul ε).add (((hu_ioi.const_mul ε⁻¹).mul (hv_ioi.sub continuousOn_const)))
    refine hrhs.congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ ?_
    dsimp only [Function.uncurry_apply_pair]
    linarith [h.u_pde ht x]
  refine ⟨hcd_all, hdt_cont, hd1_cont, hd2_cont, fun T hT ↦ ?_⟩
  obtain ⟨M₀, hM₀0, hM₀⟩ := (hslab T hT).2.2.2
  obtain ⟨B, hB⟩ := h.exists_bound hT
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hT.le⟩ 0).1
  set M : ℝ := max M₀ (ε * M₀ + ε⁻¹ * B * (B + |μ|))
  have hM0 : 0 ≤ M := hM₀0.trans (le_max_left _ _)
  refine ⟨M, hM0, fun t ht x ↦ ?_⟩
  obtain ⟨hd1_bd, hd2_bd⟩ := hM₀ t ht x
  have hM₀_le : M₀ ≤ M := le_max_left _ _
  have hdt_le : ε * M₀ + ε⁻¹ * B * (B + |μ|) ≤ M := le_max_right _ _
  have hrp0 : 0 ≤ t ^ (-1 / 2 : ℝ) := Real.rpow_nonneg ht.1.le _
  refine ⟨hd1_bd.trans hM₀_le, hd2_bd.trans (mul_le_mul_of_nonneg_right hM₀_le (by linarith)), ?_⟩
  have hpde : deriv (fun s ↦ u s x) t =
      ε * deriv (deriv (u t)) x + ε⁻¹ * u t x * (v t x - μ) := by
    linarith [h.u_pde ht.1 x]
  have hB_t := hB t (Ioc_subset_Icc_self ht) x
  have hvm : |v t x - μ| ≤ B + |μ| := (abs_sub _ _).trans (add_le_add_left hB_t.2 |μ|)
  have hterm1 : |ε * deriv (deriv (u t)) x| ≤ ε * M₀ * (t ^ (-1 / 2 : ℝ) + 1) := by
    rw [abs_mul, abs_of_pos hε]
    calc ε * |deriv (deriv (u t)) x| ≤ ε * (M₀ * (t ^ (-1 / 2 : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hd2_bd hε.le
      _ = ε * M₀ * (t ^ (-1 / 2 : ℝ) + 1) := by ring
  have hterm2 : |ε⁻¹ * u t x * (v t x - μ)| ≤ ε⁻¹ * B * (B + |μ|) := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hB_t.1 (by positivity)) hvm
      (abs_nonneg _) (by positivity)
  rw [hpde]
  calc |ε * deriv (deriv (u t)) x + ε⁻¹ * u t x * (v t x - μ)|
      ≤ |ε * deriv (deriv (u t)) x| + |ε⁻¹ * u t x * (v t x - μ)| := abs_add_le _ _
    _ ≤ ε * M₀ * (t ^ (-1 / 2 : ℝ) + 1) + ε⁻¹ * B * (B + |μ|) := add_le_add hterm1 hterm2
    _ ≤ ε * M₀ * (t ^ (-1 / 2 : ℝ) + 1) + ε⁻¹ * B * (B + |μ|) * (t ^ (-1 / 2 : ℝ) + 1) := by
        have hle1 : (1 : ℝ) ≤ t ^ (-1 / 2 : ℝ) + 1 := by linarith
        have hm : ε⁻¹ * B * (B + |μ|) ≤ ε⁻¹ * B * (B + |μ|) * (t ^ (-1 / 2 : ℝ) + 1) :=
          le_mul_of_one_le_right (by positivity) hle1
        exact add_le_add_right hm _
    _ = (ε * M₀ + ε⁻¹ * B * (B + |μ|)) * (t ^ (-1 / 2 : ℝ) + 1) := by ring
    _ ≤ M * (t ^ (-1 / 2 : ℝ) + 1) := mul_le_mul_of_nonneg_right hdt_le (by linarith)

/-- **Global classical existence with interior $C^{1,2}$ regularity (`exists_isDiffSol_regular`)**:
for any `ε > 0`, `μ : ℝ`, and $C^2$ bounded globally Lipschitz non-negative initial data `(u₀, v₀)`,
there exists a global classical solution `(u, v)` satisfying `IsDiffSol ε μ u₀ v₀ u v` together
with spatial $C^2$ regularity for all `t ≥ 0`, joint continuity of `∂_t u`, `∂_x u`, `∂_{xx} u`,
and integrable $t^{-1/2}$ derivative bounds on every finite slab `(0, T] × ℝ`. -/
theorem exists_isDiffSol_regular {ε Mu Mv : ℝ} (hε : 0 < ε) (μ : ℝ) {u₀ v₀ : ℝ → ℝ}
    (hu₀_cd : ContDiff ℝ 2 u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_le : ∀ x, u₀ x ≤ Mu)
    (hu₀_lip : ∃ Lu : ℝ≥0, LipschitzWith Lu u₀)
    (hv₀_cd : ContDiff ℝ 2 v₀) (hv₀_nn : ∀ x, 0 ≤ v₀ x) (hv₀_le : ∀ x, v₀ x ≤ Mv)
    (hv₀_lip : ∃ Lv : ℝ≥0, LipschitzWith Lv v₀) :
    ∃ u v : ℝ → ℝ → ℝ, IsDiffSol ε μ u₀ v₀ u v ∧
      (∀ t ≥ 0, ContDiff ℝ 2 (u t)) ∧
      ContinuousOn (Function.uncurry fun t x ↦ deriv (fun s ↦ u s x) t) (Ioi 0 ×ˢ univ) ∧
      ContinuousOn (Function.uncurry fun t x ↦ deriv (u t) x) (Ici 0 ×ˢ univ) ∧
      ContinuousOn (Function.uncurry fun t x ↦ deriv (deriv (u t)) x) (Ioi 0 ×ˢ univ) ∧
      (∀ T > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 T, ∀ x,
        |deriv (u t) x| ≤ M ∧
        |deriv (deriv (u t)) x| ≤ M * (t ^ (-1 / 2 : ℝ) + 1) ∧
        |deriv (fun s ↦ u s x) t| ≤ M * (t ^ (-1 / 2 : ℝ) + 1)) := by
  obtain ⟨u, v, hsol, -, -, -⟩ := exists_isDiffSol hε μ hu₀_cd.continuous hu₀_nn hu₀_le hu₀_lip
    hv₀_cd hv₀_nn hv₀_le hv₀_lip
  exact ⟨u, v, hsol, hsol.interior_regular hε hu₀_cd hu₀_nn hu₀_le hu₀_lip
    hv₀_cd hv₀_nn hv₀_le hv₀_lip⟩

end

end Papers.arxiv_2209_00100
