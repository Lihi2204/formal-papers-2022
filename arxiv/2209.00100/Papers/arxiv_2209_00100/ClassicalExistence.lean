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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2209_00100.ClassicalDuhamel
public import Papers.arxiv_2209_00100.ClassicalUniqueness

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.HeatEquation
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine

/-!
# Global Classical Existence for the Coupled Nutrient-Consumption System

Global classical existence (`Papers.arxiv_2209_00100.exists_isDiffSol` and
`Papers.arxiv_2209_00100.exists_isDiffSol_of_bound_deriv`) and concrete intended-domain
  non-vacuity
witnesses (`Papers.arxiv_2209_00100.witnessU0`, `Papers.arxiv_2209_00100.witnessV0`,
`Papers.arxiv_2209_00100.exists_isDiffSol_witness`) for the coupled parabolic-ODE
  reaction-diffusion
system (`Papers.arxiv_2209_00100.IsDiffSol`) of Jabin and Perthame (`arXiv:2209.00100`).

## Main declarations

- `Papers.arxiv_2209_00100.exists_isDiffSol`,
  `Papers.arxiv_2209_00100.exists_isDiffSol_of_bound_deriv`: global
  classical existence via clamped shifted-Duhamel Picard iteration on finite time slabs, uniform
  spatial Lipschitz propagation, whole-line maximum-principle bound removal, and differentiation
  under the time integral.
- `Papers.arxiv_2209_00100.witnessU0`, `Papers.arxiv_2209_00100.witnessV0`,
  `Papers.arxiv_2209_00100.exists_isDiffSol_witness`:
  smooth, bounded, globally Lipschitz, strictly positive initial data with $u_0 \in C^2 \cap L^1$
  and $v_m = 1 < \mu = 2 < v_M = 3$, yielding a unique global positive classical solution.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`).

- `eq:full` — `Papers.arxiv_2209_00100.exists_isDiffSol`,
  `Papers.arxiv_2209_00100.exists_isDiffSol_of_bound_deriv`.
- `sec:full` (`u₀ ∈ C^2 ∩ L^1`, `u₀ > 0`, `v₀ > 0`) — `Papers.arxiv_2209_00100.witnessU0`,
  `Papers.arxiv_2209_00100.witnessV0`, `Papers.arxiv_2209_00100.exists_isDiffSol_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_00100

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped Convolution ENNReal Interval NNReal Topology

noncomputable section

/-- Uniform spatial Lipschitz propagation, forcing Hölder regularity, and joint slab continuity for
a clamped shifted-Duhamel fixed point on `[0, ε * T] × ℝ`. -/
lemma slab_duhamel_lipschitz {T ε μ Mu Mv : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {u₀ v₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_le : ∀ x, u₀ x ≤ Mu) {Lu : ℝ≥0} (hu₀_lip : LipschitzWith Lu u₀)
    (hv₀_cont : Continuous v₀) (hv₀_nn : ∀ x, 0 ≤ v₀ x) (hv₀_le : ∀ x, v₀ x ≤ Mv)
    {Lv : ℝ≥0} (hv₀_lip : LipschitzWith Lv v₀)
    {ũ : ℝ → ℝ → ℝ} (hũ_sm : StronglyMeasurable (Function.uncurry ũ))
    (hũ_0 : ∀ x, ũ 0 x = u₀ x)
    (hũ_fix : let R := ε * T; let U_max := Mu * Real.exp (max (Mv - μ) 0 * T / ε) + 1
      let K := (Mv + |μ|) / ε ^ 2 + 1
      ∀ r ∈ Ioc 0 R, ∀ x, ũ r x = Real.exp (-K * r) * (heatCauchyPotential u₀ r x +
        heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r x)) :
    let R := ε * T
    let U_max := Mu * Real.exp (max (Mv - μ) 0 * T / ε) + 1
    let K := (Mv + |μ|) / ε ^ 2 + 1
    ∃ Lip_u Lip_F : ℝ≥0,
      (∀ r ∈ Icc 0 R, LipschitzWith Lip_u (ũ r)) ∧
      (∀ s ∈ Icc 0 R, HolderWith Lip_F 1 (clampedForcing ε μ K U_max v₀ ũ s)) ∧
      ContinuousOn (Function.uncurry ũ) (Icc 0 R ×ˢ univ) := by
  intro R U_max K
  have hMu0 : 0 ≤ Mu := (hu₀_nn 0).trans (hu₀_le 0)
  have hMv0 : 0 ≤ Mv := (hv₀_nn 0).trans (hv₀_le 0)
  have hR : 0 < R := mul_pos hε hT
  have hU0 : 0 ≤ U_max := by dsimp only [U_max]; positivity
  have hKpos : 0 < K := by dsimp only [K]; positivity
  have hu₀_norm : ∀ y, ‖u₀ y‖ ≤ Mu := fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu₀_nn y)]; exact hu₀_le y
  set M_F : ℝ := Real.exp (K * R) * (2 * K * U_max)
  have hMF0 : 0 ≤ M_F := by positivity
  have hFũ_sm := stronglyMeasurable_clampedForcing (ε := ε) (μ := μ) (K := K) (U_max := U_max)
    hv₀_cont hũ_sm
  have hFũ_bd : ∀ (s : ℝ) (_ : s ∈ Icc 0 R) (y : ℝ),
      0 ≤ clampedForcing ε μ K U_max v₀ ũ s y ∧
        clampedForcing ε μ K U_max v₀ ũ s y ≤ Real.exp (K * s) * (2 * K * U_max) ∧
        ‖clampedForcing ε μ K U_max v₀ ũ s y‖ ≤ Real.exp (K * R) * (2 * K * U_max) :=
    fun s hs y ↦ clampedForcing_bd (μ := μ) (R := R) hε hU0 hv₀_nn hv₀_le ũ hs y
  obtain ⟨Cd, hCd⟩ := exists_norm_fderiv_heatDuhamelPotential_le (E := ℝ) (F := ℝ)
  set Lip_u : ℝ≥0 := Lu + (max Cd 0 * M_F * Real.sqrt R).toNNReal
  have hũ_lip : ∀ r ∈ Icc 0 R, LipschitzWith Lip_u (ũ r) := fun r hr ↦ by
    rcases hr.1.eq_or_lt with rfl | hrpos
    · have hfun : ũ 0 = u₀ := funext hũ_0
      rw [hfun]; exact hu₀_lip.weaken (le_add_right le_rfl)
    · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      have hcp_lip : LipschitzWith Lu (heatCauchyPotential u₀ r) :=
        holderWith_one.mp (hu₀_lip.holderWith.heatCauchyPotential hu₀_cont r)
      have hFũ_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 r), ∀ᵐ w,
          ‖clampedForcing ε μ K U_max v₀ ũ s w‖ ≤ M_F :=
        ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ae_of_all _ fun w ↦
          (hFũ_bd s ⟨hs.1.le, hs.2.le.trans hr.2⟩ w).2.2
      have hduh_diff :
          Differentiable ℝ (heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r) :=
        (contDiff_heatDuhamelPotential hFũ_sm hFũ_ae hrpos).differentiable one_ne_zero
      have hduh_bd : ∀ z, ‖fderiv ℝ (heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r) z‖ ≤
          max Cd 0 * M_F * Real.sqrt R := fun z ↦
        (hCd hFũ_sm hFũ_ae hrpos z).trans <| mul_le_mul
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hMF0)
          (Real.sqrt_le_sqrt hr.2) (Real.sqrt_nonneg _) (by positivity)
      have hduh_lip : |heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r x -
            heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r y| ≤
          max Cd 0 * M_F * Real.sqrt R * |x - y| := by
        simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ hduh_diff z) (fun z _ ↦ hduh_bd z) (mem_univ y) (mem_univ x)
      rw [Real.dist_eq, Real.dist_eq, hũ_fix r ⟨hrpos, hr.2⟩ x, hũ_fix r ⟨hrpos, hr.2⟩ y,
        ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-K * r) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hKpos.le) hrpos.le)
      have hsub1 : |heatCauchyPotential u₀ r x - heatCauchyPotential u₀ r y| ≤ (Lu : ℝ) * |x - y| :=
        by simpa [Real.dist_eq] using hcp_lip.dist_le_mul x y
      calc Real.exp (-K * r) * |(heatCauchyPotential u₀ r x +
              heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r x) -
              (heatCauchyPotential u₀ r y +
              heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r y)|
          ≤ 1 * (|heatCauchyPotential u₀ r x - heatCauchyPotential u₀ r y| +
              |heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r x -
              heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r y|) :=
            mul_le_mul hexp1 (by
              rw [show (heatCauchyPotential u₀ r x + heatDuhamelPotential _ r x) -
                  (heatCauchyPotential u₀ r y + heatDuhamelPotential _ r y) =
                (heatCauchyPotential u₀ r x - heatCauchyPotential u₀ r y) +
                  (heatDuhamelPotential _ r x - heatDuhamelPotential _ r y) by ring]
              exact abs_add_le _ _) (abs_nonneg _) zero_le_one
        _ ≤ (Lu : ℝ) * |x - y| + max Cd 0 * M_F * Real.sqrt R * |x - y| := by linarith
        _ = (Lip_u : ℝ) * |x - y| := by
            dsimp only [Lip_u]; rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity), add_mul]
  set Lip_V : ℝ := (Lv : ℝ) + Mv * ε⁻¹ * R * (Lip_u : ℝ)
  set Lip_F : ℝ≥0 := (Real.exp (K * R) * (2 * K * (Lip_u : ℝ) + ε⁻¹ ^ 2 * Lip_V * U_max)).toNNReal
  have hFũ_lip : ∀ s ∈ Icc 0 R, HolderWith Lip_F 1 (clampedForcing ε μ K U_max v₀ ũ s) := by
    intro s hs
    refine (LipschitzWith.of_dist_le_mul fun x y ↦ ?_).holderWith
    have hV_lip := abs_clampedNutrient_sub_le (w₁ := ũ) (w₂ := ũ) hε hU0 hv₀_nn hv₀_le hũ_sm hũ_sm
      hs (y₁ := x) (y₂ := y) (D_v := (Lv : ℝ) * |x - y|) (D_I := (Lip_u : ℝ) * |x - y|)
      (by simpa [Real.dist_eq] using hv₀_lip.dist_le_mul x y)
      (fun r' hr' ↦ by
        simpa [Real.dist_eq] using (hũ_lip r' ⟨hr'.1, hr'.2.trans hs.2⟩).dist_le_mul x y)
      (by positivity)
    rw [show (Lv : ℝ) * |x - y| + Mv * ε⁻¹ * R * ((Lip_u : ℝ) * |x - y|) = Lip_V * |x - y| by
      dsimp only [Lip_V]; ring] at hV_lip
    simp only [Real.dist_eq, clampedForcing_of_nonneg ε μ K U_max v₀ ũ hs.1]
    have hsplit : Real.exp (K * s) * (ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ ũ s x - μ) + K) *
          clamp0 U_max (ũ s x) -
        Real.exp (K * s) * (ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ ũ s y - μ) + K) *
          clamp0 U_max (ũ s y) =
        Real.exp (K * s) * ((ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ ũ s x - μ) + K) *
            (clamp0 U_max (ũ s x) - clamp0 U_max (ũ s y)) +
          ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ ũ s x - clampedNutrient ε U_max v₀ ũ s y) *
            clamp0 U_max (ũ s y)) := by ring
    rw [hsplit, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hc1 := clampedForcing_coef_bd (μ := μ) (U_max := U_max) hε hv₀_nn hv₀_le ũ hs.1 x
    have ht1 : |(ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ ũ s x - μ) + K) *
        (clamp0 U_max (ũ s x) - clamp0 U_max (ũ s y))| ≤ 2 * K * ((Lip_u : ℝ) * |x - y|) := by
      rw [abs_mul, abs_of_nonneg (by linarith [hc1.1])]
      exact mul_le_mul hc1.2 ((abs_clamp0_sub_le U_max _ _).trans (by
        simpa [Real.dist_eq] using (hũ_lip s hs).dist_le_mul x y)) (abs_nonneg _) (by positivity)
    have ht2 : |ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ ũ s x - clampedNutrient ε U_max v₀ ũ s y) *
        clamp0 U_max (ũ s y)| ≤ ε⁻¹ ^ 2 * (Lip_V * |x - y|) * U_max := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε⁻¹ ^ 2),
        abs_of_nonneg (clamp0_nonneg U_max _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hV_lip (by positivity))
        (clamp0_le hU0 _) (clamp0_nonneg U_max _) (by positivity)
    have hexp_le : Real.exp (K * s) ≤ Real.exp (K * R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hKpos.le)
    have hsum : |(ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ ũ s x - μ) + K) *
        (clamp0 U_max (ũ s x) - clamp0 U_max (ũ s y)) +
        ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ ũ s x - clampedNutrient ε U_max v₀ ũ s y) *
          clamp0 U_max (ũ s y)| ≤
        (2 * K * (Lip_u : ℝ) + ε⁻¹ ^ 2 * Lip_V * U_max) * |x - y| :=
      (abs_add_le _ _).trans (by linarith [ht1, ht2])
    calc Real.exp (K * s) * |_ + _|
        ≤ Real.exp (K * R) * ((2 * K * (Lip_u : ℝ) + ε⁻¹ ^ 2 * Lip_V * U_max) * |x - y|) :=
          mul_le_mul hexp_le hsum (abs_nonneg _) (Real.exp_pos _).le
      _ = (Lip_F : ℝ) * |x - y| := by
          dsimp only [Lip_F]; rw [Real.coe_toNNReal _ (by positivity)]; ring
  have hũ_cont : ContinuousOn (Function.uncurry ũ) (Icc 0 R ×ˢ univ) := by
    have hduh_cont := continuousOn_heatDuhamelPotential_slab_real hR (M := ⟨M_F, hMF0⟩) hFũ_sm
      (fun r hr y ↦ (hFũ_bd r hr y).2.2) hFũ_lip
    have hcomb_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-K * p.1) *
        (heatCauchyPotential u₀ p.1 p.2 +
          heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) p.1 p.2)) (Icc 0 R ×ˢ univ) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).mul
        ((continuous_heatCauchyPotential hu₀_cont hu₀_norm).continuousOn.add hduh_cont)
    refine hcomb_cont.congr fun ⟨r, x⟩ ⟨hr, _⟩ ↦ ?_
    dsimp only [Function.uncurry_apply_pair]
    rcases hr.1.eq_or_lt with rfl | hrpos
    · simp [hũ_0 x, heatCauchyPotential_zero, heatDuhamelPotential_zero]
    · exact hũ_fix r ⟨hrpos, hr.2⟩ x
  exact ⟨Lip_u, Lip_F, hũ_lip, hFũ_lip, hũ_cont⟩

/-- Maximum-principle clamp removal and classical interior parabolic PDE verification for a clamped
shifted-Duhamel fixed point on `[0, ε * T] × ℝ`. -/
lemma slab_duhamel_pde_unclamped {T ε μ Mu Mv : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {u₀ v₀ : ℝ → ℝ} (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_le : ∀ x, u₀ x ≤ Mu)
    (hv₀_cont : Continuous v₀) (hv₀_nn : ∀ x, 0 ≤ v₀ x) (hv₀_le : ∀ x, v₀ x ≤ Mv)
    {ũ : ℝ → ℝ → ℝ} (hũ_sm : StronglyMeasurable (Function.uncurry ũ))
    (hũ_cont : ContinuousOn (Function.uncurry ũ) (Icc 0 (ε * T) ×ˢ univ))
    (hũ_0 : ∀ x, ũ 0 x = u₀ x)
    (hũ_bd : let U_max := Mu * Real.exp (max (Mv - μ) 0 * T / ε) + 1
      ∀ r ∈ Icc 0 (ε * T), ∀ x, 0 ≤ ũ r x ∧ ũ r x ≤ Mu + 2 * U_max)
    {Lip_F : ℝ≥0}
    (hF_lip : let R := ε * T; let U_max := Mu * Real.exp (max (Mv - μ) 0 * T / ε) + 1
      let K := (Mv + |μ|) / ε ^ 2 + 1
      ∀ s ∈ Icc 0 R, HolderWith Lip_F 1 (clampedForcing ε μ K U_max v₀ ũ s))
    (hũ_fix : let R := ε * T; let U_max := Mu * Real.exp (max (Mv - μ) 0 * T / ε) + 1
      let K := (Mv + |μ|) / ε ^ 2 + 1
      ∀ r ∈ Ioc 0 R, ∀ x, ũ r x = Real.exp (-K * r) * (heatCauchyPotential u₀ r x +
        heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r x)) :
    let R := ε * T
    let U_max := Mu * Real.exp (max (Mv - μ) 0 * T / ε) + 1
    (∀ r ∈ Icc 0 R, ∀ x, 0 ≤ ũ r x ∧ ũ r x ≤ U_max) ∧
    (∀ r ∈ Ioo 0 R, ∀ x, DifferentiableAt ℝ (fun s ↦ ũ s x) r ∧ ContDiffAt ℝ 2 (ũ r) x ∧
      deriv (fun s ↦ ũ s x) r - deriv (deriv (ũ r)) x =
        ε⁻¹ ^ 2 * ũ r x * (v₀ x * Real.exp (-(ε⁻¹ * ∫ r' in (0 : ℝ)..r, ũ r' x)) - μ)) := by
  intro R U_max
  set K : ℝ := (Mv + |μ|) / ε ^ 2 + 1
  have hMu0 : 0 ≤ Mu := (hu₀_nn 0).trans (hu₀_le 0)
  have hMv0 : 0 ≤ Mv := (hv₀_nn 0).trans (hv₀_le 0)
  have hR : 0 < R := mul_pos hε hT
  have hU0 : 0 ≤ U_max := add_nonneg (mul_nonneg hMu0 (Real.exp_pos _).le) zero_le_one
  have hKpos : 0 < K := add_pos_of_nonneg_of_pos (div_nonneg (add_nonneg hMv0 (abs_nonneg μ))
    (sq_nonneg ε)) zero_lt_one
  set M_F : ℝ := Real.exp (K * R) * (2 * K * U_max)
  have hu₀_norm : ∀ y, ‖u₀ y‖ ≤ Mu := fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu₀_nn y)]; exact hu₀_le y
  have hFũ_sm := stronglyMeasurable_clampedForcing (ε := ε) (μ := μ) (K := K) (U_max := U_max)
    hv₀_cont hũ_sm
  have hFũ_bd : ∀ (s : ℝ) (_ : s ∈ Icc 0 R) (y : ℝ),
      0 ≤ clampedForcing ε μ K U_max v₀ ũ s y ∧
        clampedForcing ε μ K U_max v₀ ũ s y ≤ Real.exp (K * s) * (2 * K * U_max) ∧
        ‖clampedForcing ε μ K U_max v₀ ũ s y‖ ≤ Real.exp (K * R) * (2 * K * U_max) :=
    fun s hs y ↦ clampedForcing_bd (μ := μ) (R := R) hε hU0 hv₀_nn hv₀_le ũ hs y
  have hũ_pde_clamp : ∀ r ∈ Ioo 0 R, ∀ x, DifferentiableAt ℝ (fun s ↦ ũ s x) r ∧
      ContDiffAt ℝ 2 (ũ r) x ∧
      deriv (fun s ↦ ũ s x) r - deriv (deriv (ũ r)) x =
        ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ ũ r x - μ) * clamp0 U_max (ũ r x) +
        K * (clamp0 U_max (ũ r x) - ũ r x) := by
    intro r hr x
    have hF_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 R), ∀ᵐ y,
        ‖clampedForcing ε μ K U_max v₀ ũ s y‖ ≤ M_F :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ae_of_all _ fun y ↦
        (hFũ_bd s (Ioo_subset_Icc_self hs) y).2.2
    have hF_holder_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 R),
        HolderWith Lip_F 1 (clampedForcing ε μ K U_max v₀ ũ s) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ hF_lip s (Ioo_subset_Icc_self hs)
    have hcd_cp : ContDiffAt ℝ 2 (heatCauchyPotential u₀ r) x := by
      rw [heatCauchyPotential_eq_convolution_fun u₀ hr.1]
      exact ((contDiff_heatKernel_convolution hr.1
        (ae_of_all _ hu₀_norm)).of_le (by simp)).contDiffAt
    have hcd_duh := contDiff_heatDuhamelPotential_of_holderWith hFũ_sm
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hr.2.le) hF_ae)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hr.2.le) hF_holder_ae)
      zero_lt_one hr.1
    have hcd_sum : ContDiffAt ℝ 2 (fun y ↦ heatCauchyPotential u₀ r y +
        heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r y) x :=
      hcd_cp.add hcd_duh.contDiffAt
    have hũ_slice : ũ r = Real.exp (-K * r) • (fun y ↦ heatCauchyPotential u₀ r y +
        heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r y) :=
      funext (hũ_fix r ⟨hr.1, hr.2.le⟩)
    have hF_contAt : ContinuousAt (fun s ↦ clampedForcing ε μ K U_max v₀ ũ s x) r := by
      have hũ_x : ContinuousOn (fun s ↦ ũ s x) (Icc 0 R) :=
        hũ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs ↦ ⟨hs, mem_univ x⟩
      have hcl_x : ContinuousOn (fun s ↦ clamp0 U_max (ũ s x)) (Icc 0 R) := by
        simp_rw [clamp0_def]
        exact (continuous_const.max (continuous_id.min continuous_const)).comp_continuousOn hũ_x
      have hI_x : ContinuousOn (fun s ↦ ∫ r' in (0 : ℝ)..s, clamp0 U_max (ũ r' x)) (Icc 0 R) := by
        have h' := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (a := (0 : ℝ))
          (hcl_x.intervalIntegrable_of_Icc hR.le)
          (by rw [uIcc_of_le hR.le]; exact ⟨le_rfl, hR.le⟩)
        rwa [uIcc_of_le hR.le] at h'
      have hV_x : ContinuousOn (fun s ↦ clampedNutrient ε U_max v₀ ũ s x) (Icc 0 R) := by
        simp_rw [clampedNutrient_def]
        exact continuousOn_const.mul
          (Real.continuous_exp.comp_continuousOn (hI_x.const_mul ε⁻¹).neg)
      have hF_x : ContinuousOn (fun s ↦ clampedForcing ε μ K U_max v₀ ũ s x) (Icc 0 R) := by
        have hc_eq : EqOn (fun s ↦ clampedForcing ε μ K U_max v₀ ũ s x)
            (fun s ↦ Real.exp (K * s) * (ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ ũ s x - μ) + K) *
              clamp0 U_max (ũ s x)) (Icc 0 R) :=
          fun s hs ↦ clampedForcing_of_nonneg ε μ K U_max v₀ ũ hs.1 x
        refine ContinuousOn.congr ?_ hc_eq
        exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          (((hV_x.sub continuousOn_const).const_mul _).add continuousOn_const)).mul hcl_x
      exact hF_x.continuousAt (Icc_mem_nhds hr.1 hr.2)
    have hd_cp := hasDerivAt_heatCauchyPotential_of_ae_norm_le (ae_of_all _ hu₀_norm) hr.1 x
    have hd_duh := hasDerivAt_heatDuhamelPotential hFũ_sm hF_ae hF_holder_ae zero_lt_one
      (by norm_num) hr hF_contAt
    have hd_exp : HasDerivAt (fun s ↦ Real.exp (-K * s)) (-K * Real.exp (-K * r)) r := by
      simpa [mul_comm] using ((hasDerivAt_id r).const_mul (-K)).exp
    have hd_ũ : HasDerivAt (fun s ↦ ũ s x)
        (-K * ũ r x + Real.exp (-K * r) * (Δ (heatCauchyPotential u₀ r) x +
          Δ (heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r) x +
          clampedForcing ε μ K U_max v₀ ũ r x)) r := by
      refine ((hd_exp.mul (hd_cp.add hd_duh)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦
          hũ_fix s ⟨hs.1, hs.2.le⟩ x)).congr_deriv ?_
      have hfix_r : ũ r x = Real.exp (-K * r) * (heatCauchyPotential u₀ r x +
          heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r x) := hũ_fix r ⟨hr.1, hr.2.le⟩ x
      rw [hfix_r]; dsimp only [Pi.add_apply]; ring
    refine ⟨hd_ũ.differentiableAt, hũ_slice ▸ contDiffAt_const.smul hcd_sum, ?_⟩
    have hlap : deriv (deriv (ũ r)) x = Real.exp (-K * r) * (Δ (heatCauchyPotential u₀ r) x +
        Δ (heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r) x) := by
      rw [← iteratedDeriv_one, ← iteratedDeriv_succ', ← laplacian_eq_iteratedDeriv_real, hũ_slice,
        laplacian_smul (Real.exp (-K * r)) hcd_sum]
      change Real.exp (-K * r) *
        Δ (heatCauchyPotential u₀ r + heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r) x =
        _
      rw [hcd_cp.laplacian_add hcd_duh.contDiffAt]
    rw [hd_ũ.deriv, hlap]
    have hF_eq : Real.exp (-K * r) * clampedForcing ε μ K U_max v₀ ũ r x =
        (ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ ũ r x - μ) + K) * clamp0 U_max (ũ r x) := by
      rw [clampedForcing_of_nonneg ε μ K U_max v₀ ũ hr.1.le]
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]; simp
    linear_combination hF_eq
  set γ : ℝ := ε⁻¹ ^ 2 * max (Mv - μ) 0
  have hγ0 : 0 ≤ γ := by positivity
  let W : ℝ → ℝ → ℝ := fun r _ ↦ Mu * Real.exp (γ * r)
  have hW_deriv : ∀ r ∈ Ioo 0 R, ∀ x, HasDerivAt (fun s ↦ W s x) (γ * W r x) r := by
    intro r _ x
    have hd := (((hasDerivAt_id r).const_mul γ).exp).const_mul Mu
    refine hd.congr_deriv ?_; dsimp only [W]; simp only [id_eq]; ring
  have hcmp := le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
    (a := fun _ _ ↦ 1) (b := fun _ _ ↦ 0) (c := fun _ _ ↦ γ)
    (u := ũ) (v := W) (T := R) (Lam := 1) (β := 0) (γ := γ)
    (fun _ _ _ ↦ zero_le_one) (fun _ _ y ↦ by linarith [sq_nonneg y])
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ le_rfl)
    hũ_cont ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ Mu * Real.exp (γ * p.1)).continuousOn)
    ⟨Mu + 2 * U_max, by
      rintro _ ⟨⟨r, x⟩, hr, rfl⟩
      simp only [Function.uncurry_apply_pair, Pi.sub_apply]
      have hW0 : 0 ≤ W r x := by dsimp only [W]; positivity
      linarith [(hũ_bd r hr.1 x).2]⟩
    (fun r hr x ↦ (hũ_pde_clamp r hr x).2.1) (fun _ _ _ ↦ contDiffAt_const)
    (fun r hr x ↦ (hũ_pde_clamp r hr x).1) (fun r hr x ↦ (hW_deriv r hr x).differentiableAt)
    (fun r hr x ↦ by
      have hpde := (hũ_pde_clamp r hr x).2.2
      have hũ_nn' : 0 ≤ ũ r x := (hũ_bd r (Ioo_subset_Icc_self hr) x).1
      have hV_le : clampedNutrient ε U_max v₀ ũ r x ≤ Mv :=
        (clampedNutrient_bd hε hv₀_nn hv₀_le ũ hr.1.le x).2
      have hcl_le : clamp0 U_max (ũ r x) ≤ ũ r x := clamp0_le_self hũ_nn' U_max
      have hcl_nn : 0 ≤ clamp0 U_max (ũ r x) := clamp0_nonneg U_max _
      have h1 : ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ ũ r x - μ) * clamp0 U_max (ũ r x) ≤
          γ * ũ r x := by
        have hvm : clampedNutrient ε U_max v₀ ũ r x - μ ≤ max (Mv - μ) 0 :=
          (sub_le_sub_right hV_le μ).trans (le_max_left _ _)
        calc ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ ũ r x - μ) * clamp0 U_max (ũ r x)
            ≤ ε⁻¹ ^ 2 * max (Mv - μ) 0 * clamp0 U_max (ũ r x) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvm (by positivity)) hcl_nn
          _ = γ * clamp0 U_max (ũ r x) := rfl
          _ ≤ γ * ũ r x := mul_le_mul_of_nonneg_left hcl_le hγ0
      have h2 : K * (clamp0 U_max (ũ r x) - ũ r x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hKpos.le (sub_nonpos.mpr hcl_le)
      have hdz : deriv (W r) x = 0 := by change deriv (fun _ : ℝ ↦ W r x) x = 0; simp
      have hdzz : deriv (deriv (W r)) x = 0 := by
        have hf : deriv (W r) = fun _ ↦ 0 := funext fun z ↦ by
          change deriv (fun _ : ℝ ↦ W r z) z = 0; simp
        rw [hf]; simp
      rw [(hW_deriv r hr x).deriv, hdz, hdzz]
      simp only [one_mul, zero_mul, add_zero]; linarith)
    (fun x ↦ by simp only [W, mul_zero, Real.exp_zero, mul_one, hũ_0 x]; exact hu₀_le x)
  have hũ_le_U : ∀ r ∈ Icc 0 R, ∀ x, ũ r x ≤ U_max := fun r hr x ↦ by
    have hexp_arg : γ * r ≤ max (Mv - μ) 0 * T / ε := by
      have h1 : γ * r ≤ γ * R := mul_le_mul_of_nonneg_left hr.2 hγ0
      refine h1.trans_eq ?_; dsimp only [γ, R]; field_simp [hε.ne']
    have hle1 : ũ r x ≤ Mu * Real.exp (max (Mv - μ) 0 * T / ε) :=
      (hcmp hr x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hMu0)
    exact hle1.trans (by dsimp only [U_max]; linarith)
  refine ⟨fun r hr x ↦ ⟨(hũ_bd r hr x).1, hũ_le_U r hr x⟩, fun r hr x ↦ ?_⟩
  obtain ⟨hd, hcd, hpde⟩ := hũ_pde_clamp r hr x
  refine ⟨hd, hcd, ?_⟩
  have hrcc : r ∈ Icc 0 R := Ioo_subset_Icc_self hr
  have hcl_r : clamp0 U_max (ũ r x) = ũ r x := clamp0_eq_self (hũ_bd r hrcc x).1 (hũ_le_U r hrcc x)
  have hcl_int : (∫ r' in (0 : ℝ)..r, clamp0 U_max (ũ r' x)) = ∫ r' in (0 : ℝ)..r, ũ r' x := by
    refine intervalIntegral.integral_congr fun r' hr' ↦ ?_
    rw [uIcc_of_le hr.1.le] at hr'
    exact clamp0_eq_self (hũ_bd r' ⟨hr'.1, hr'.2.trans hr.2.le⟩ x).1
      (hũ_le_U r' ⟨hr'.1, hr'.2.trans hr.2.le⟩ x)
  rw [hcl_r] at hpde
  rw [clampedNutrient_def] at hpde
  rw [hcl_int] at hpde
  linarith

private lemma intervalIntegral_u_contDiff_two {T ε t K M_F U_max : ℝ} (hε : 0 < ε) (hKpos : 0 < K)
    (hMF0 : 0 ≤ M_F) (ht : t ∈ Ioo 0 T) {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    {Mu : ℝ} (hu₀_norm : ∀ y, ‖u₀ y‖ ≤ Mu) {Lu Lip_F : ℝ≥0} (hu₀_lip : LipschitzWith Lu u₀)
    {ũ F : ℝ → ℝ → ℝ} (hF_sm : StronglyMeasurable (Function.uncurry F))
    (hũ_bd : ∀ r ∈ Icc 0 (ε * T), ∀ y, 0 ≤ ũ r y ∧ ũ r y ≤ U_max)
    (hF_bd : ∀ s ∈ Icc 0 (ε * T), ∀ y, ‖F s y‖ ≤ M_F)
    (hF_lip : ∀ s ∈ Icc 0 (ε * T), HolderWith Lip_F 1 (F s))
    (hũ_fix : ∀ r ∈ Ioc 0 (ε * T), ∀ y, ũ r y = Real.exp (-K * r) *
      (heatCauchyPotential u₀ r y + heatDuhamelPotential F r y)) :
    ContDiff ℝ 2 fun y ↦ ∫ s in (0 : ℝ)..t, ũ (ε * s) y := by
  obtain ⟨C₁, _, hC₁⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := ℝ) 1 (by norm_num : (0:ℝ) ≤ 1)
  obtain ⟨C₂, _, hC₂⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := ℝ) 2 (by norm_num : (0:ℝ) ≤ 1)
  obtain ⟨Cd₁, hCd₁⟩ := exists_norm_fderiv_heatDuhamelPotential_le (E := ℝ) (F := ℝ)
  obtain ⟨Cd₂, hCd₂⟩ :=
    exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le (E := ℝ) (F := ℝ) (α := 1) zero_lt_one
  let u : ℝ → ℝ → ℝ := fun s y ↦ ũ (ε * s) y
  let bound : ℕ → ℝ → ℝ := fun k s ↦
    if k = 0 then U_max
    else if k = 1 then (Lu : ℝ) * C₁ + max Cd₁ 0 * M_F * Real.sqrt (ε * T)
    else (Lu : ℝ) * C₂ * ε ^ (-1 / 2 : ℝ) * s ^ (-1 / 2 : ℝ) +
      max Cd₂ 0 * (Lip_F : ℝ) * (ε * T) ^ (1 / 2 : ℝ)
  refine contDiff_intervalIntegral (μ := volume) (a := (0 : ℝ)) (b := t) (N := 2) (u := u)
    ?_ ?_ (bound := bound) ?_ ?_
  · rw [uIoc_of_le ht.1.le, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hεs : ε * s ∈ Ioo 0 (ε * T) :=
      ⟨mul_pos hε hs.1, mul_lt_mul_of_pos_left (hs.2.trans_le ht.2.le) hε⟩
    have hcd_cp : ContDiff ℝ 2 (heatCauchyPotential u₀ (ε * s)) := by
      rw [heatCauchyPotential_eq_convolution_fun u₀ hεs.1]
      exact (contDiff_heatKernel_convolution hεs.1 (ae_of_all _ hu₀_norm)).of_le (by simp)
    have hcd_duh := contDiff_heatDuhamelPotential_of_holderWith hF_sm
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r' hr' ↦ ae_of_all _ fun y ↦
        hF_bd r' ⟨hr'.1.le, hr'.2.le.trans hεs.2.le⟩ y)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r' hr' ↦
        hF_lip r' ⟨hr'.1.le, hr'.2.le.trans hεs.2.le⟩) zero_lt_one hεs.1
    have hslice : u s = Real.exp (-K * (ε * s)) •
        (heatCauchyPotential u₀ (ε * s) + heatDuhamelPotential F (ε * s)) :=
      funext (hũ_fix (ε * s) ⟨hεs.1, hεs.2.le⟩)
    rw [hslice]
    exact contDiff_const.smul (hcd_cp.add hcd_duh)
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
    have hεs : ε * s ∈ Ioo 0 (ε * T) :=
      ⟨mul_pos hε hs.1, mul_lt_mul_of_pos_left (hs.2.trans_le ht.2.le) hε⟩
    have hcd_cp : ContDiff ℝ k (heatCauchyPotential u₀ (ε * s)) := by
      rw [heatCauchyPotential_eq_convolution_fun u₀ hεs.1]
      exact (contDiff_heatKernel_convolution hεs.1 (ae_of_all _ hu₀_norm)).of_le (by simp)
    have hcd_duh := (contDiff_heatDuhamelPotential_of_holderWith hF_sm
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r' hr' ↦ ae_of_all _ fun z ↦
        hF_bd r' ⟨hr'.1.le, hr'.2.le.trans hεs.2.le⟩ z)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r' hr' ↦
        hF_lip r' ⟨hr'.1.le, hr'.2.le.trans hεs.2.le⟩) zero_lt_one hεs.1).of_le
      (show (k : WithTop ℕ∞) ≤ 2 from by exact_mod_cast hk)
    have hslice : u s = Real.exp (-K * (ε * s)) •
        (heatCauchyPotential u₀ (ε * s) + heatDuhamelPotential F (ε * s)) :=
      funext (hũ_fix (ε * s) ⟨hεs.1, hεs.2.le⟩)
    have hsum_cd : ContDiffAt ℝ k (heatCauchyPotential u₀ (ε * s) + heatDuhamelPotential F (ε * s))
        y := hcd_cp.contDiffAt.add hcd_duh.contDiffAt
    rw [hslice, iteratedFDeriv_const_smul_apply hsum_cd,
      iteratedFDeriv_add_apply hcd_cp.contDiffAt hcd_duh.contDiffAt]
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
    have hεs_le : ε * s ≤ ε * T := mul_le_mul_of_nonneg_left (hs.2.le.trans ht.2.le) hε.le
    have hexp1 : Real.exp (-K * (ε * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hKpos.le) hεs.le)
    have hF_ae : ∀ᵐ r' ∂volume.restrict (Ioo 0 (ε * s)), ∀ᵐ z, ‖F r' z‖ ≤ M_F :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun r' hr' ↦ ae_of_all _ fun z ↦
        hF_bd r' ⟨hr'.1.le, hr'.2.le.trans hεs_le⟩ z
    have hF_lip_ae : ∀ᵐ r' ∂volume.restrict (Ioo 0 (ε * s)), HolderWith Lip_F 1 (F r') :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun r' hr' ↦
        hF_lip r' ⟨hr'.1.le, hr'.2.le.trans hεs_le⟩
    have hcd_cp : ContDiff ℝ 2 (heatCauchyPotential u₀ (ε * s)) := by
      rw [heatCauchyPotential_eq_convolution_fun u₀ hεs]
      exact (contDiff_heatKernel_convolution hεs (ae_of_all _ hu₀_norm)).of_le (by simp)
    have hcd_duh := contDiff_heatDuhamelPotential_of_holderWith hF_sm hF_ae hF_lip_ae
      zero_lt_one hεs
    have hslice : u s = Real.exp (-K * (ε * s)) •
        (heatCauchyPotential u₀ (ε * s) + heatDuhamelPotential F (ε * s)) :=
      funext (hũ_fix (ε * s) ⟨hεs, hεs_le⟩)
    interval_cases k
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg
        (hũ_bd (ε * s) ⟨hεs.le, hεs_le⟩ y).1]
      exact (hũ_bd (ε * s) ⟨hεs.le, hεs_le⟩ y).2
    · have hcd_cp1 : ContDiffAt ℝ (1 : ℕ) (heatCauchyPotential u₀ (ε * s)) y :=
        (hcd_cp.of_le (show ((1 : ℕ) : WithTop ℕ∞) ≤ 2 by norm_num)).contDiffAt
      have hcd_duh1 : ContDiffAt ℝ (1 : ℕ) (heatDuhamelPotential F (ε * s)) y :=
        (hcd_duh.of_le (show ((1 : ℕ) : WithTop ℕ∞) ≤ 2 by norm_num)).contDiffAt
      have hsum1 : ContDiffAt ℝ (1 : ℕ)
          (heatCauchyPotential u₀ (ε * s) + heatDuhamelPotential F (ε * s)) y :=
        hcd_cp1.add hcd_duh1
      rw [hslice, iteratedFDeriv_const_smul_apply (i := 1) hsum1,
        iteratedFDeriv_add_apply (i := 1) hcd_cp1 hcd_duh1, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_of_le_one_left (norm_nonneg _) hexp1).trans ((norm_add_le _ _).trans ?_)
      have hb_cp : ‖iteratedFDeriv ℝ 1 (heatCauchyPotential u₀ (ε * s)) y‖ ≤ (Lu : ℝ) * C₁ := by
        rw [heatCauchyPotential_eq_convolution_fun u₀ hεs]
        have h1 := norm_iteratedFDeriv_heatKernel_convolution_le_of_holderWith (E := ℝ) (F := ℝ)
          hεs (ae_of_all _ hu₀_norm) hu₀_lip.holderWith one_ne_zero y
        have h2 := mul_le_mul_of_nonneg_left (hC₁ (ε * s) hεs) Lu.coe_nonneg
        simp only [Nat.cast_one, sub_self, zero_div, Real.rpow_zero, mul_one] at h2
        exact h1.trans h2
      have hb_duh : ‖iteratedFDeriv ℝ 1 (heatDuhamelPotential F (ε * s)) y‖ ≤
          max Cd₁ 0 * M_F * Real.sqrt (ε * T) := by
        rw [norm_iteratedFDeriv_one]
        exact (hCd₁ hF_sm hF_ae hεs y).trans (mul_le_mul
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hMF0)
          (Real.sqrt_le_sqrt hεs_le) (Real.sqrt_nonneg _) (by positivity))
      dsimp only [bound]; simp only [one_ne_zero, ↓reduceIte]; exact add_le_add hb_cp hb_duh
    · have hcd_cp2 : ContDiffAt ℝ (2 : ℕ) (heatCauchyPotential u₀ (ε * s)) y :=
        (hcd_cp.of_le (show ((2 : ℕ) : WithTop ℕ∞) ≤ 2 by norm_num)).contDiffAt
      have hcd_duh2 : ContDiffAt ℝ (2 : ℕ) (heatDuhamelPotential F (ε * s)) y :=
        (hcd_duh.of_le (show ((2 : ℕ) : WithTop ℕ∞) ≤ 2 by norm_num)).contDiffAt
      have hsum2 : ContDiffAt ℝ (2 : ℕ)
          (heatCauchyPotential u₀ (ε * s) + heatDuhamelPotential F (ε * s)) y :=
        hcd_cp2.add hcd_duh2
      rw [hslice, iteratedFDeriv_const_smul_apply (i := 2) hsum2,
        iteratedFDeriv_add_apply (i := 2) hcd_cp2 hcd_duh2, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_of_le_one_left (norm_nonneg _) hexp1).trans ((norm_add_le _ _).trans ?_)
      have hb_cp : ‖iteratedFDeriv ℝ 2 (heatCauchyPotential u₀ (ε * s)) y‖ ≤
          (Lu : ℝ) * C₂ * ε ^ (-1 / 2 : ℝ) * s ^ (-1 / 2 : ℝ) := by
        rw [heatCauchyPotential_eq_convolution_fun u₀ hεs]
        have h1 := norm_iteratedFDeriv_heatKernel_convolution_le_of_holderWith (E := ℝ) (F := ℝ)
          hεs (ae_of_all _ hu₀_norm) hu₀_lip.holderWith two_ne_zero y
        have h2 := mul_le_mul_of_nonneg_left (hC₂ (ε * s) hεs) Lu.coe_nonneg
        have hexp : ((1 : ℝ) - (2 : ℕ)) / 2 = -1 / 2 := by norm_num
        rw [hexp, Real.mul_rpow hε.le hs.1.le] at h2
        calc ‖iteratedFDeriv ℝ 2 (heatKernel (ε * s) ⋆ u₀) y‖
            ≤ (Lu : ℝ) * (C₂ * (ε ^ (-1 / 2 : ℝ) * s ^ (-1 / 2 : ℝ))) := h1.trans h2
          _ = (Lu : ℝ) * C₂ * ε ^ (-1 / 2 : ℝ) * s ^ (-1 / 2 : ℝ) := by ring
      have hb_duh : ‖iteratedFDeriv ℝ 2 (heatDuhamelPotential F (ε * s)) y‖ ≤
          max Cd₂ 0 * (Lip_F : ℝ) * (ε * T) ^ (1 / 2 : ℝ) := by
        have h1 := hCd₂ hF_sm hF_ae hF_lip_ae hεs y
        have h2 := Real.rpow_le_rpow hεs.le hεs_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hCd₂' : Cd₂ * (Lip_F : ℝ) * (ε * s) ^ (((1 : ℝ≥0) : ℝ) / 2) ≤
            max Cd₂ 0 * (Lip_F : ℝ) * (ε * T) ^ (1 / 2 : ℝ) := by
          simp only [NNReal.coe_one]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) Lip_F.coe_nonneg)
            h2 (Real.rpow_nonneg hεs.le _) (by positivity)
        exact h1.trans hCd₂'
      dsimp only [bound]
      simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      exact add_le_add hb_cp hb_duh

private lemma exists_isDiffSolOn {T ε μ Mu Mv : ℝ} (hT : 0 < T) (hε : 0 < ε) {u₀ v₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_le : ∀ x, u₀ x ≤ Mu)
    {Lu : ℝ≥0} (hu₀_lip : LipschitzWith Lu u₀)
    (hv₀_cd : ContDiff ℝ 2 v₀) (hv₀_nn : ∀ x, 0 ≤ v₀ x) (hv₀_le : ∀ x, v₀ x ≤ Mv)
    {Lv : ℝ≥0} (hv₀_lip : LipschitzWith Lv v₀) :
    ∃ u v : ℝ → ℝ → ℝ, IsDiffSolOn T ε μ u₀ v₀ u v := by
  have hMu0 : 0 ≤ Mu := (hu₀_nn 0).trans (hu₀_le 0)
  have hMv0 : 0 ≤ Mv := (hv₀_nn 0).trans (hv₀_le 0)
  have hu₀_norm : ∀ y, ‖u₀ y‖ ≤ Mu := fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu₀_nn y)]; exact hu₀_le y
  set R : ℝ := ε * T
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
  let u : ℝ → ℝ → ℝ := fun t x ↦ ũ (ε * t) x
  let v : ℝ → ℝ → ℝ := fun t x ↦ v₀ x * Real.exp (-∫ s in (0 : ℝ)..t, u s x)
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (ε * p.1, p.2)) (Icc 0 T ×ˢ univ) (Icc 0 R ×ˢ univ) :=
    fun ⟨t, x⟩ ⟨ht, _⟩ ↦ ⟨⟨mul_nonneg hε.le ht.1, mul_le_mul_of_nonneg_left ht.2 hε.le⟩,
      mem_univ x⟩
  have hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) :=
    hũ_cont.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn hmaps
  have hu_slice_cont : ∀ x, ContinuousOn (fun s ↦ u s x) (Icc 0 T) := fun x ↦
    hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, mem_univ x⟩
  have hu_int : ∀ x {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T →
      IntervalIntegrable (fun s ↦ u s x) volume a b := fun x {a b} ha hb ↦
    ((hu_slice_cont x).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ) := by
    have hI_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, u s p.2)
        (Icc 0 T ×ˢ univ) := by
      rw [Metric.continuousOn_iff]
      intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩ δ hδ
      set D : ℝ := U_max + T * (Lip_u : ℝ) + 1
      have hD : 0 < D := by positivity
      refine ⟨δ / D, div_pos hδ hD, fun ⟨t, x⟩ ⟨ht, _⟩ hdist ↦ ?_⟩
      have h1 : |(∫ s in (0 : ℝ)..t, u s x) - (∫ s in (0 : ℝ)..t₀, u s x)| ≤ U_max * |t - t₀| := by
        rw [intervalIntegral.integral_interval_sub_left
          (hu_int x ⟨le_rfl, hT.le⟩ ht) (hu_int x ⟨le_rfl, hT.le⟩ ht₀), ← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        have hs' : s ∈ Icc 0 T := uIcc_subset_Icc ht₀ ht (uIoc_subset_uIcc hs)
        have hεs : ε * s ∈ Icc 0 R :=
          ⟨mul_nonneg hε.le hs'.1, mul_le_mul_of_nonneg_left hs'.2 hε.le⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (hũ_bd _ hεs x).1]
        exact (hũ_bd _ hεs x).2
      have h2 : |(∫ s in (0 : ℝ)..t₀, u s x) - (∫ s in (0 : ℝ)..t₀, u s x₀)| ≤
          T * (Lip_u : ℝ) * |x - x₀| := by
        rw [← intervalIntegral.integral_sub (hu_int x ⟨le_rfl, hT.le⟩ ht₀)
          (hu_int x₀ ⟨le_rfl, hT.le⟩ ht₀), ← Real.norm_eq_abs]
        have hmono : (∫ s in (0 : ℝ)..t₀, ‖u s x - u s x₀‖) ≤
            ∫ _ in (0 : ℝ)..t₀, (Lip_u : ℝ) * |x - x₀| := by
          refine intervalIntegral.integral_mono_on ht₀.1
            ((hu_int x ⟨le_rfl, hT.le⟩ ht₀).sub (hu_int x₀ ⟨le_rfl, hT.le⟩ ht₀)).norm
            intervalIntegrable_const fun s hs ↦ ?_
          have hεs : ε * s ∈ Icc 0 R :=
            ⟨mul_nonneg hε.le hs.1, mul_le_mul_of_nonneg_left (hs.2.trans ht₀.2) hε.le⟩
          rw [Real.norm_eq_abs]
          simpa [Real.dist_eq, u] using (hũ_lip (ε * s) hεs).dist_le_mul x x₀
        refine (intervalIntegral.norm_integral_le_integral_norm ht₀.1).trans (hmono.trans ?_)
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        calc t₀ * ((Lip_u : ℝ) * |x - x₀|) ≤ T * ((Lip_u : ℝ) * |x - x₀|) :=
              mul_le_mul_of_nonneg_right ht₀.2 (by positivity)
          _ = T * (Lip_u : ℝ) * |x - x₀| := by ring
      have ht_d : |t - t₀| < δ / D := (le_max_left _ _).trans_lt hdist
      have hx_d : |x - x₀| < δ / D := (le_max_right _ _).trans_lt hdist
      rw [Real.dist_eq]
      dsimp only
      calc |(∫ s in (0 : ℝ)..t, u s x) - (∫ s in (0 : ℝ)..t₀, u s x₀)|
          ≤ |(∫ s in (0 : ℝ)..t, u s x) - (∫ s in (0 : ℝ)..t₀, u s x)| +
              |(∫ s in (0 : ℝ)..t₀, u s x) - (∫ s in (0 : ℝ)..t₀, u s x₀)| := abs_sub_le _ _ _
        _ ≤ U_max * |t - t₀| + T * (Lip_u : ℝ) * |x - x₀| := add_le_add h1 h2
        _ ≤ U_max * (δ / D) + T * (Lip_u : ℝ) * (δ / D) :=
            add_le_add (mul_le_mul_of_nonneg_left ht_d.le (by positivity))
              (mul_le_mul_of_nonneg_left hx_d.le (by positivity))
        _ < D * (δ / D) := by have h0 : 0 < δ / D := div_pos hδ hD; dsimp only [D]; nlinarith
        _ = δ := mul_div_cancel₀ δ hD.ne'
    exact (hv₀_cd.continuous.comp continuous_snd).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn hI_cont.neg)
  refine ⟨u, v, hu_cont, hv_cont, fun x ↦ ⟨by simp [u, hũ_0], by simp [v]⟩,
    ⟨max U_max Mv, fun t ht x ↦ ?_⟩, fun t ht x ↦ ?_⟩
  · have hεt : ε * t ∈ Icc 0 R := ⟨mul_nonneg hε.le ht.1, mul_le_mul_of_nonneg_left ht.2 hε.le⟩
    have hu_abs : |u t x| ≤ U_max := by
      rw [abs_of_nonneg (hũ_bd _ hεt x).1]; exact (hũ_bd _ hεt x).2
    have hv_nn : 0 ≤ v t x := mul_nonneg (hv₀_nn x) (Real.exp_pos _).le
    have hv_le : v t x ≤ Mv := by
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, u s x :=
        intervalIntegral.integral_nonneg ht.1 fun s hs ↦
          (hũ_bd _ ⟨mul_nonneg hε.le hs.1, mul_le_mul_of_nonneg_left (hs.2.trans ht.2) hε.le⟩ x).1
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
      exact intervalIntegral.integral_hasDerivAt_right (hu_int x ⟨le_rfl, hT.le⟩ ⟨ht.1.le, ht.2.le⟩)
        (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
          (((hu_slice_cont x).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
          (Ioo_mem_nhds ht.1 ht.2)) hu_at
    have hdv : HasDerivAt (fun s ↦ v s x) (-(u t x * v t x)) t := by
      have hd := (hI_deriv.neg.exp).const_mul (v₀ x)
      refine hd.congr_deriv ?_; dsimp only [v]; simp only [Pi.neg_apply]; ring
    have hI_cd := intervalIntegral_u_contDiff_two hε hKpos hMF0 ht hu₀_cont hu₀_norm hu₀_lip
      (stronglyMeasurable_clampedForcing hv₀_cd.continuous hũ_sm) hũ_bd
      (fun s hs y ↦ (clampedForcing_bd (μ := μ) (R := R) hε hU0 hv₀_nn hv₀_le ũ hs y).2.2)
      hF_lip hũ_fix
    have hv_cd : ContDiffAt ℝ 2 (v t) x := (hv₀_cd.mul hI_cd.neg.exp).contDiffAt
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

/-- **Global classical existence (`exists_isDiffSol`)**: for any `ε > 0`, `μ : ℝ`, continuous
bounded globally Lipschitz `u₀ ≥ 0`, and `C²` bounded globally Lipschitz `v₀ ≥ 0`, there exists a
global classical solution `(u, v)` satisfying `IsDiffSol ε μ u₀ v₀ u v`, together with
nonnegativity, the sharp exponential growth bound, and strict positivity whenever `u₀ > 0` and
`v₀ > 0`. -/
theorem exists_isDiffSol {ε Mu Mv : ℝ} (hε : 0 < ε) (μ : ℝ) {u₀ v₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_le : ∀ x, u₀ x ≤ Mu)
    (hu₀_lip : ∃ Lu : ℝ≥0, LipschitzWith Lu u₀)
    (hv₀_cd : ContDiff ℝ 2 v₀) (hv₀_nn : ∀ x, 0 ≤ v₀ x) (hv₀_le : ∀ x, v₀ x ≤ Mv)
    (hv₀_lip : ∃ Lv : ℝ≥0, LipschitzWith Lv v₀) :
    ∃ u v : ℝ → ℝ → ℝ, IsDiffSol ε μ u₀ v₀ u v ∧
      (∀ t ≥ 0, ∀ x, 0 ≤ u t x ∧ u t x ≤ Mu * Real.exp (max (Mv - μ) 0 * t / ε) ∧
        0 ≤ v t x ∧ v t x ≤ v₀ x) ∧
      ((∀ x, 0 < u₀ x) → ∀ t ≥ 0, ∀ x, 0 < u t x) ∧
      ((∀ x, 0 < v₀ x) → ∀ t ≥ 0, ∀ x, 0 < v t x) := by
  obtain ⟨Lu, hLu⟩ := hu₀_lip
  obtain ⟨Lv, hLv⟩ := hv₀_lip
  have h_slab : ∀ n : ℕ, ∃ uv : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ),
      IsDiffSolOn ((n : ℝ) + 1) ε μ u₀ v₀ uv.1 uv.2 := fun n ↦
    let ⟨u, v, huv⟩ := exists_isDiffSolOn (by positivity : 0 < (n : ℝ) + 1) hε hu₀_cont hu₀_nn
      hu₀_le hLu hv₀_cd hv₀_nn hv₀_le hLv
    ⟨(u, v), huv⟩
  choose uv huv using h_slab
  let idx : ℝ → ℕ := fun t ↦ Nat.floor (max t 0) + 1
  let u : ℝ → ℝ → ℝ := fun t x ↦ (uv (idx t)).1 t x
  let v : ℝ → ℝ → ℝ := fun t x ↦ (uv (idx t)).2 t x
  have hagree : ∀ (T₀ : ℝ) (N : ℕ), 0 < T₀ → T₀ ≤ (N : ℝ) + 1 →
      ∀ t ∈ Icc 0 T₀, ∀ x, u t x = (uv N).1 t x ∧ v t x = (uv N).2 t x := by
    intro T₀ N _ hTN t ht x
    have ht_lt : t < (idx t : ℝ) + 1 := by
      have h1 : t < (Nat.floor (max t 0) : ℝ) + 1 := by
        linarith [le_max_left t 0, Nat.lt_floor_add_one (max t 0)]
      dsimp only [idx]; push_cast; linarith
    let M : ℕ := max (idx t) N
    have h1 := eq_of_isDiffSolOn (by positivity : 0 < ((idx t : ℝ) + 1)) hε (huv (idx t))
      (isDiffSolOn_mono (huv M) (by exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1))
      t ⟨ht.1, ht_lt.le⟩ x
    have h2 := eq_of_isDiffSolOn (by positivity : 0 < ((N : ℝ) + 1)) hε (huv N)
      (isDiffSolOn_mono (huv M) (by exact_mod_cast Nat.add_le_add_right (le_max_right _ _) 1))
      t ⟨ht.1, ht.2.trans hTN⟩ x
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  have hcont_patch : ∀ (g : ℝ → ℝ → ℝ),
      (∀ (T₀ : ℝ) (N : ℕ), 0 < T₀ → T₀ ≤ (N : ℝ) + 1 →
        ∃ f : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry f) (Icc 0 ((N : ℝ) + 1) ×ˢ univ) ∧
          ∀ t ∈ Icc 0 T₀, ∀ x, g t x = f t x) →
      ContinuousOn (Function.uncurry g) (Ici 0 ×ˢ univ) := by
    intro g hg_c ⟨t₀, x₀⟩ ⟨(ht₀ : 0 ≤ t₀), _⟩
    set T₀ : ℝ := t₀ + 1
    have hT₀ : 0 < T₀ := by linarith
    set N : ℕ := Nat.ceil T₀
    have hTN : T₀ ≤ (N : ℝ) + 1 := (Nat.le_ceil T₀).trans (by linarith)
    obtain ⟨f, hf_c, hf_eq⟩ := hg_c T₀ N hT₀ hTN
    have hnhds : Icc 0 T₀ ×ˢ (univ : Set ℝ) ∈ 𝓝[Ici 0 ×ˢ univ] (t₀, x₀) := by
      refine Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
        ((isOpen_Iio.prod isOpen_univ).mem_nhds
          ⟨show t₀ < T₀ by dsimp only [T₀]; linarith, mem_univ x₀⟩))) ?_
      rintro ⟨t, x⟩ ⟨⟨ht_ici, _⟩, ⟨ht_iio, _⟩⟩
      exact ⟨⟨ht_ici, ht_iio.le⟩, mem_univ x⟩
    have hcf : ContinuousWithinAt (Function.uncurry f) (Icc 0 T₀ ×ˢ univ) (t₀, x₀) :=
      (hf_c.mono (prod_mono (Icc_subset_Icc_right hTN) Subset.rfl)) (t₀, x₀)
        ⟨⟨ht₀, by dsimp only [T₀]; linarith⟩, mem_univ x₀⟩
    have hcg : ContinuousWithinAt (Function.uncurry g) (Icc 0 T₀ ×ˢ univ) (t₀, x₀) :=
      hcf.congr (fun ⟨t, x⟩ ⟨ht, _⟩ ↦ hf_eq t ht x)
        (hf_eq t₀ ⟨ht₀, by dsimp only [T₀]; linarith⟩ x₀)
    exact hcg.mono_left (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hnhds))
  have hsol : IsDiffSol ε μ u₀ v₀ u v := by
    rw [isDiffSol_iff]
    refine ⟨hcont_patch u fun T₀ N hT₀ hTN ↦
        ⟨(uv N).1, (huv N).1, fun t ht x ↦ (hagree T₀ N hT₀ hTN t ht x).1⟩,
      hcont_patch v fun T₀ N hT₀ hTN ↦
        ⟨(uv N).2, (huv N).2.1, fun t ht x ↦ (hagree T₀ N hT₀ hTN t ht x).2⟩, ?_, ?_, ?_⟩
    · intro x
      have h0 := hagree 1 0 zero_lt_one (by norm_num) 0 ⟨le_rfl, zero_le_one⟩ x
      rw [h0.1, h0.2]; exact (huv 0).2.2.1 x
    · intro T hT
      set N : ℕ := Nat.ceil T
      have hTN : T ≤ (N : ℝ) + 1 := (Nat.le_ceil T).trans (by linarith)
      obtain ⟨M, hM⟩ := (huv N).2.2.2.1
      refine ⟨M, fun t ht x ↦ ?_⟩
      have hag := hagree T N hT hTN t ht x
      rw [hag.1, hag.2]; exact hM t ⟨ht.1, ht.2.trans hTN⟩ x
    · intro t ht x
      set T₀ : ℝ := t + 1
      have hT₀ : 0 < T₀ := by linarith
      set N : ℕ := Nat.ceil T₀
      have hTN : T₀ ≤ (N : ℝ) + 1 := (Nat.le_ceil T₀).trans (by linarith)
      have ht_oo : t ∈ Ioo 0 T₀ := ⟨ht, by linarith⟩
      have hN_oo : t ∈ Ioo 0 ((N : ℝ) + 1) := ⟨ht, ht_oo.2.trans_le hTN⟩
      have h_ev : (fun s ↦ u s x) =ᶠ[𝓝 t] fun s ↦ (uv N).1 s x :=
        Filter.eventually_of_mem (Ioo_mem_nhds ht_oo.1 ht_oo.2) fun s hs ↦
          (hagree T₀ N hT₀ hTN s (Ioo_subset_Icc_self hs) x).1
      have hv_ev : (fun s ↦ v s x) =ᶠ[𝓝 t] fun s ↦ (uv N).2 s x :=
        Filter.eventually_of_mem (Ioo_mem_nhds ht_oo.1 ht_oo.2) fun s hs ↦
          (hagree T₀ N hT₀ hTN s (Ioo_subset_Icc_self hs) x).2
      have hslice_u : u t = (uv N).1 t := funext fun y ↦
        (hagree T₀ N hT₀ hTN t (Ioo_subset_Icc_self ht_oo) y).1
      have hslice_v : v t = (uv N).2 t := funext fun y ↦
        (hagree T₀ N hT₀ hTN t (Ioo_subset_Icc_self ht_oo) y).2
      have hN := (huv N).2.2.2.2 t hN_oo x
      refine ⟨hN.1.congr_of_eventuallyEq h_ev, hslice_u ▸ hN.2.1,
        hN.2.2.1.congr_of_eventuallyEq hv_ev, hslice_v ▸ hN.2.2.2.1, ?_, ?_⟩
      · rw [h_ev.deriv_eq, hslice_u, (hagree T₀ N hT₀ hTN t (Ioo_subset_Icc_self ht_oo) x).2]
        exact hN.2.2.2.2.1
      · rw [hv_ev.deriv_eq, (hagree T₀ N hT₀ hTN t (Ioo_subset_Icc_self ht_oo) x).1,
          (hagree T₀ N hT₀ hTN t (Ioo_subset_Icc_self ht_oo) x).2]
        exact hN.2.2.2.2.2
  refine ⟨u, v, hsol, fun t ht x ↦ ⟨hsol.nonneg_u hε hu₀_nn t ht x,
    hsol.u_le_mul_exp hε hu₀_nn hu₀_le hv₀_nn hv₀_le t ht x,
    hsol.v_nonneg hv₀_nn t ht x, hsol.v_le_v_zero hε hu₀_nn hv₀_nn t ht x⟩,
    fun hu₀_pos t ht x ↦ hsol.pos_u hε hu₀_pos t ht x,
    fun hv₀_pos t ht x ↦ hsol.v_pos hv₀_pos t ht x⟩

/-- Specialization of `exists_isDiffSol` to $C^2$ initial data `(u₀, v₀)` with `u₀ ≥ 0`, `v₀ > 0`,
and uniform derivative bounds `|u₀|, |deriv u₀| ≤ Cu` and `|v₀|, |deriv v₀| ≤ Cv`. -/
theorem exists_isDiffSol_of_bound_deriv {ε Cu Cv : ℝ} (hε : 0 < ε) (μ : ℝ) {u₀ v₀ : ℝ → ℝ}
    (hu₀_cd : ContDiff ℝ 2 u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_bd : ∀ x, |u₀ x| ≤ Cu) (hu₀_deriv : ∀ x, |deriv u₀ x| ≤ Cu)
    (hv₀_cd : ContDiff ℝ 2 v₀) (hv₀_pos : ∀ x, 0 < v₀ x)
    (hv₀_bd : ∀ x, |v₀ x| ≤ Cv) (hv₀_deriv : ∀ x, |deriv v₀ x| ≤ Cv) :
    ∃ u v : ℝ → ℝ → ℝ, IsDiffSol ε μ u₀ v₀ u v ∧
      (∀ t ≥ 0, ∀ x, 0 ≤ u t x ∧ u t x ≤ Cu * Real.exp (max (Cv - μ) 0 * t / ε) ∧
        0 < v t x ∧ v t x ≤ v₀ x) ∧
      ((∀ x, 0 < u₀ x) → ∀ t ≥ 0, ∀ x, 0 < u t x) := by
  have hCu0 : 0 ≤ Cu := (abs_nonneg (u₀ 0)).trans (hu₀_bd 0)
  have hCv0 : 0 ≤ Cv := (abs_nonneg (v₀ 0)).trans (hv₀_bd 0)
  have hu₀_lip : LipschitzWith Cu.toNNReal u₀ :=
    lipschitzWith_of_nnNorm_deriv_le (hu₀_cd.differentiable (by norm_num)) fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ hCu0]
      exact hu₀_deriv x
  have hv₀_lip : LipschitzWith Cv.toNNReal v₀ :=
    lipschitzWith_of_nnNorm_deriv_le (hv₀_cd.differentiable (by norm_num)) fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ hCv0]
      exact hv₀_deriv x
  obtain ⟨u, v, hsol, hbd, hupos, hvpos⟩ := exists_isDiffSol hε μ hu₀_cd.continuous hu₀_nn
    (fun x ↦ (le_abs_self _).trans (hu₀_bd x)) ⟨Cu.toNNReal, hu₀_lip⟩ hv₀_cd
    (fun x ↦ (hv₀_pos x).le) (fun x ↦ (le_abs_self _).trans (hv₀_bd x)) ⟨Cv.toNNReal, hv₀_lip⟩
  exact ⟨u, v, hsol, fun t ht x ↦ ⟨(hbd t ht x).1, (hbd t ht x).2.1, hvpos hv₀_pos t ht x,
    (hbd t ht x).2.2.2⟩, hupos⟩

/-! ### Concrete intended-domain non-vacuity witness -/

/-- Concrete intended-domain initial cell density $u_0^\varepsilon(x) =
\exp(-\sqrt{1 + x^2} / \varepsilon)$, smooth, integrable, bounded, globally Lipschitz, and
strictly positive. -/
def witnessU0 (ε x : ℝ) : ℝ := Real.exp (-Real.sqrt (1 + x ^ 2) / ε)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.witnessU0`. -/
lemma witnessU0_def (ε x : ℝ) : witnessU0 ε x = Real.exp (-Real.sqrt (1 + x ^ 2) / ε) := by rfl

/-- Concrete intended-domain initial nutrient concentration
$v_0(x) = 2 + x / \sqrt{1 + x^2}$, smooth, globally Lipschitz, and spanning $(1, 3)$ across
$\mu = 2$. -/
def witnessV0 (x : ℝ) : ℝ := 2 + x / Real.sqrt (1 + x ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.witnessV0`. -/
lemma witnessV0_def (x : ℝ) : witnessV0 x = 2 + x / Real.sqrt (1 + x ^ 2) := by rfl

private lemma contDiff_sqrt_one_add_sq : ContDiff ℝ 2 fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt fun x ↦ by positivity

private lemma hasDerivAt_sqrt_one_add_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y ^ 2)) (x / Real.sqrt (1 + x ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have h2 := h1.sqrt (by positivity)
  refine h2.congr_deriv ?_
  have hpos : (0 : ℝ) < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp

/-- Strict positivity `0 < witnessU0 ε x` everywhere on `ℝ`. -/
lemma witnessU0_pos (ε x : ℝ) : 0 < witnessU0 ε x := Real.exp_pos _

/-- Uniform upper bound `witnessU0 ε x ≤ 1` for `0 < ε`. -/
lemma witnessU0_le_one {ε : ℝ} (hε : 0 < ε) (x : ℝ) : witnessU0 ε x ≤ 1 := by
  rw [witnessU0_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) hε.le

/-- $C^2$ regularity of `witnessU0 ε` on `ℝ`. -/
lemma contDiff_witnessU0 (ε : ℝ) : ContDiff ℝ 2 (witnessU0 ε) :=
  ((contDiff_sqrt_one_add_sq.neg).div_const ε).exp

/-- Uniform derivative bound `|deriv (witnessU0 ε) x| ≤ ε⁻¹` for `0 < ε`. -/
lemma abs_deriv_witnessU0_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) : |deriv (witnessU0 ε) x| ≤ ε⁻¹ := by
  have hd : HasDerivAt (witnessU0 ε) (-(x / Real.sqrt (1 + x ^ 2)) / ε * witnessU0 ε x) x := by
    have h1 := (((hasDerivAt_sqrt_one_add_sq x).neg).div_const ε).exp
    refine h1.congr_deriv ?_
    simp only [witnessU0_def, Pi.neg_apply]; ring
  rw [hd.deriv, abs_mul, abs_div, abs_neg, abs_of_pos hε,
    abs_of_pos (witnessU0_pos ε x)]
  have hx : |x / Real.sqrt (1 + x ^ 2)| ≤ 1 := by
    have hq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [abs_div, abs_of_pos hq_pos, div_le_one hq_pos]
    calc |x| = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
      _ ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_le_sqrt (by linarith)
  calc |x / Real.sqrt (1 + x ^ 2)| / ε * witnessU0 ε x
      ≤ 1 / ε * 1 := mul_le_mul (div_le_div_of_nonneg_right hx hε.le) (witnessU0_le_one hε x)
        (witnessU0_pos ε x).le (by positivity)
    _ = ε⁻¹ := by ring

/-- Global integrability ($L^1(\mathbb{R})$) of `witnessU0 ε` for `0 < ε`. -/
lemma integrable_witnessU0 {ε : ℝ} (hε : 0 < ε) : Integrable (witnessU0 ε) := by
  refine (integrable_inv_one_add_sq.const_mul (2 * ε ^ 2)).mono'
    (contDiff_witnessU0 ε).continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  set y : ℝ := Real.sqrt (1 + x ^ 2) / ε
  have hy0 : 0 ≤ y := div_nonneg (Real.sqrt_nonneg _) hε.le
  have hexp_sum := Real.sum_le_exp_of_nonneg hy0 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hexp_sum
  have hsq : 1 + x ^ 2 = ε ^ 2 * y ^ 2 := by
    dsimp only [y]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + x ^ 2)]
    field_simp [hε.ne']
  have hlow : 1 + x ^ 2 ≤ 2 * ε ^ 2 * Real.exp y := by
    have h1 : y ^ 2 ≤ 2 * Real.exp y := by linarith
    rw [hsq]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε ^ 2)]
  have harg : -Real.sqrt (1 + x ^ 2) / ε = -y := by dsimp only [y]; ring
  rw [Real.norm_eq_abs, abs_of_pos (witnessU0_pos ε x), witnessU0_def, harg, Real.exp_neg]
  calc (Real.exp y)⁻¹ ≤ (1 + x ^ 2)⁻¹ * (2 * ε ^ 2) := by
        rw [inv_le_iff_one_le_mul₀ (Real.exp_pos y)]
        have hpos : 0 < 1 + x ^ 2 := by positivity
        rw [mul_assoc, inv_mul_eq_div, one_le_div hpos]
        linarith
    _ = 2 * ε ^ 2 * (1 + x ^ 2)⁻¹ := by ring

/-- Strict range bounds `witnessV0 x ∈ Ioo 1 3` everywhere on `ℝ`. -/
lemma witnessV0_mem_Ioo (x : ℝ) : witnessV0 x ∈ Ioo 1 3 := by
  have hq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hlt : |x| < Real.sqrt (1 + x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs x]
    exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  have h1 : -1 < x / Real.sqrt (1 + x ^ 2) ∧ x / Real.sqrt (1 + x ^ 2) < 1 := by
    have ha : |x / Real.sqrt (1 + x ^ 2)| < 1 := by
      rw [abs_div, abs_of_pos hq_pos, div_lt_one hq_pos]
      exact hlt
    exact abs_lt.mp ha
  rw [witnessV0_def, mem_Ioo]
  constructor <;> linarith

/-- Strict positivity `0 < witnessV0 x` everywhere on `ℝ`. -/
lemma witnessV0_pos (x : ℝ) : 0 < witnessV0 x := by linarith [(witnessV0_mem_Ioo x).1]

/-- Uniform bound `|witnessV0 x| ≤ 3` everywhere on `ℝ`. -/
lemma abs_witnessV0_le (x : ℝ) : |witnessV0 x| ≤ 3 :=
  abs_le.mpr ⟨by linarith [(witnessV0_mem_Ioo x).1], by linarith [(witnessV0_mem_Ioo x).2]⟩

/-- $C^2$ regularity of `witnessV0` on `ℝ`. -/
lemma contDiff_witnessV0 : ContDiff ℝ 2 witnessV0 :=
  contDiff_const.add (contDiff_id.div contDiff_sqrt_one_add_sq fun x ↦
    (Real.sqrt_pos.mpr (by positivity)).ne')

/-- Uniform derivative bound `|deriv witnessV0 x| ≤ 1` everywhere on `ℝ`. -/
lemma abs_deriv_witnessV0_le (x : ℝ) : |deriv witnessV0 x| ≤ 1 := by
  have hq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hq1 : 1 ≤ Real.sqrt (1 + x ^ 2) := by
    simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg x] : 1 ≤ 1 + x ^ 2)
  have hq3 : 1 ≤ Real.sqrt (1 + x ^ 2) ^ 3 := one_le_pow₀ hq1
  have hd : HasDerivAt witnessV0 (1 / Real.sqrt (1 + x ^ 2) ^ 3) x := by
    have hdiv := (hasDerivAt_id x).div (hasDerivAt_sqrt_one_add_sq x) hq_pos.ne'
    have hadd := (hasDerivAt_const x 2).add hdiv
    refine hadd.congr_deriv ?_
    have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    simp only [id_eq]
    field_simp [hq_pos.ne']
    nlinarith [hsq]
  rw [hd.deriv, abs_of_pos (by positivity)]
  exact div_le_one_of_le₀ hq3 (by positivity)

/-- `witnessV0 (-1) < 2`, witnessing $v_m < \mu = 2$. -/
lemma witnessV0_neg_one_lt : witnessV0 (-1) < 2 := by
  have hq : 0 < Real.sqrt (1 + (-1 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  rw [witnessV0_def]
  linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hq]

/-- `2 < witnessV0 1`, witnessing $\mu = 2 < v_M$. -/
lemma lt_witnessV0_one : 2 < witnessV0 1 := by
  have hq : 0 < Real.sqrt (1 + (1 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  rw [witnessV0_def]
  linarith [div_pos (by norm_num : (0 : ℝ) < 1) hq]

/-- **Concrete intended-domain non-vacuity witness (`exists_isDiffSol_witness`)**: for any `ε > 0`,
`(witnessU0 ε, witnessV0)` is smooth ($C^2$), strictly positive, bounded, globally Lipschitz, with
`witnessU0 ε ∈ L^1(ℝ)` and `1 < witnessV0 < 3` spanning `μ = 2`, and admits a unique global
positive classical solution `(u, v)` satisfying `IsDiffSol ε 2 (witnessU0 ε) witnessV0 u v`. -/
theorem exists_isDiffSol_witness {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : ℝ → ℝ → ℝ, IsDiffSol ε 2 (witnessU0 ε) witnessV0 u v ∧
      (∀ t ≥ 0, ∀ x, 0 < u t x ∧ u t x ≤ Real.exp (t / ε) ∧
        0 < v t x ∧ v t x ≤ witnessV0 x) ∧
      Integrable (witnessU0 ε) ∧
      ContDiff ℝ 2 (witnessU0 ε) ∧
      ContDiff ℝ 2 witnessV0 ∧
      witnessV0 (-1) < 2 ∧
      2 < witnessV0 1 ∧
      (∀ u' v' : ℝ → ℝ → ℝ, IsDiffSol ε 2 (witnessU0 ε) witnessV0 u' v' →
        ∀ t ≥ 0, ∀ x, u' t x = u t x ∧ v' t x = v t x) := by
  have hu₀_bd : ∀ x, |witnessU0 ε x| ≤ max 1 ε⁻¹ := fun x ↦ by
    rw [abs_of_pos (witnessU0_pos ε x)]
    exact (witnessU0_le_one hε x).trans (le_max_left _ _)
  have hu₀_d : ∀ x, |deriv (witnessU0 ε) x| ≤ max 1 ε⁻¹ := fun x ↦
    (abs_deriv_witnessU0_le hε x).trans (le_max_right _ _)
  have hv₀_d : ∀ x, |deriv witnessV0 x| ≤ 3 := fun x ↦
    (abs_deriv_witnessV0_le x).trans (by norm_num)
  obtain ⟨u, v, hsol, _, hupos⟩ := exists_isDiffSol_of_bound_deriv hε 2
    (contDiff_witnessU0 ε) (fun x ↦ (witnessU0_pos ε x).le) hu₀_bd hu₀_d
    contDiff_witnessV0 witnessV0_pos abs_witnessV0_le hv₀_d
  have hbd_tight : ∀ t ≥ 0, ∀ x, u t x ≤ Real.exp (t / ε) := by
    have h := hsol.u_le_mul_exp hε (fun x ↦ (witnessU0_pos ε x).le) (witnessU0_le_one hε)
      (fun x ↦ (witnessV0_pos x).le) (fun x ↦ (witnessV0_mem_Ioo x).2.le)
    intro t ht x
    simpa [show max ((3 : ℝ) - 2) 0 = 1 by norm_num] using h t ht x
  refine ⟨u, v, hsol, fun t ht x ↦ ⟨hupos (witnessU0_pos ε) t ht x, hbd_tight t ht x,
    hsol.v_pos witnessV0_pos t ht x,
    hsol.v_le_v_zero hε (fun y ↦ (witnessU0_pos ε y).le) (fun y ↦ (witnessV0_pos y).le) t ht x⟩,
    integrable_witnessU0 hε, contDiff_witnessU0 ε, contDiff_witnessV0,
    witnessV0_neg_one_lt, lt_witnessV0_one,
    fun u' v' h' ↦ eq_of_isDiffSol hε h' hsol⟩

end

end Papers.arxiv_2209_00100

