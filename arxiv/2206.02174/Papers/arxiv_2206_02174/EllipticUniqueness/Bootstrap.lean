module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v1),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.EllipticPDE.WholeSpaceResolvent
public import Papers.arxiv_2206_02174.Defs

import PaperLib.Analysis.EllipticPDE.MaximumPrinciple
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Half-Plane $BUC^{2,\alpha}(\overline{\Pi})$ Space and Whole-Plane $C_b^{2,\alpha}$ Bootstrap

Defines the half-plane Schauder regularity predicate `IsHalfPlaneBUC2Holder` matching `main.tex`
line 886 of Shanfa Lai, Guolin Qin, and Weicheng Zhan (`arXiv:2206.02174v1`), proves the
restriction embedding from `TauCeti.CkHolderSpace 2 α`, establishes the whole-plane
$C_b^{2,\alpha}(\mathbb{R}^2)$ elliptic bootstrap for `PDE.besselPotentialHalfPlane` via
heat-kernel subordination and `TauCeti.PDE.wholeSpaceResolventL`, and verifies that the explicit
Lamb dipole stream function `lambStreamFun lam W` inhabits `IsHalfPlaneBUC2Holder α`, all under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2206.02174».closure_upperHalfPlane_eq`,
  `Papers.«arxiv-2206.02174».mem_closure_upperHalfPlane_iff`,
  `Papers.«arxiv-2206.02174».uniqueDiffOn_closure_upperHalfPlane`:
  geometry and unique differentiability of $\overline{\Pi} = \{x \in \mathbb{R}^2 \mid 0 \le x_2\}$.
* `Papers.«arxiv-2206.02174».IsHalfPlaneBUC2Holder`,
  `Papers.«arxiv-2206.02174».isHalfPlaneBUC2Holder_iff`,
  `Papers.«arxiv-2206.02174».isHalfPlaneBUC2Holder_of_ckHolderSpace`:
  $BUC^{2,\alpha}(\overline{\Pi})$ regularity space and $C_b^{2,\alpha}(\mathbb{R}^2)$ restriction.
* `Papers.«arxiv-2206.02174».exists_ckHolderSpace_eq_besselPotentialHalfPlane`:
  $C_b^{2,\alpha}(\mathbb{R}^2)$ bootstrap for $\omega = \lambda (\mathcal{G}\omega - W x_2)_+$.
* `Papers.«arxiv-2206.02174».exists_ckHolderSpace_eq_lambStreamFun`,
  `Papers.«arxiv-2206.02174».isHalfPlaneBUC2Holder_lambStreamFun`:
  $C_b^{2,\alpha}(\mathbb{R}^2)$ and $BUC^{2,\alpha}(\overline{\Pi})$ regularity of $\Psi_L$.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v1`, Section 4 / `\label{sect3}`):
  - Line 886 and proof of Lemma `4.3` (`\label{lm3.3}`, lines 892–899):
    `IsHalfPlaneBUC2Holder`, `exists_ckHolderSpace_eq_besselPotentialHalfPlane`,
    `isHalfPlaneBUC2Holder_lambStreamFun`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric PDE Set
open scoped Convolution ENNReal Laplacian NNReal Real Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Closed upper half-plane geometry and $BUC^{2,\alpha}(\overline{\Pi})$ regularity -/

/-- Explicit half-space characterization `closure upperHalfPlane = {x ∈ ℝ² | 0 ≤ x 1}`. -/
theorem closure_upperHalfPlane_eq :
    closure upperHalfPlane = {x : E2 | 0 ≤ x 1} := by
  refine Subset.antisymm (closure_minimal (fun x hx ↦ (mem_upperHalfPlane_iff.mp hx).le)
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)) ?_
  intro x hx
  rw [Set.mem_ofPred_eq] at hx
  have hten : Tendsto (fun n : ℕ ↦ x + (1 / ((n : ℝ) + 1)) • (!₂[0, 1] : E2)) atTop (𝓝 x) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • (!₂[0, 1] : E2)) atTop (𝓝 0) := by
      simpa only [zero_smul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (!₂[0, 1] : E2)
    simpa only [add_zero] using tendsto_const_nhds.add h0
  refine mem_closure_of_tendsto hten (Eventually.of_forall fun n ↦ mem_upperHalfPlane_iff.mpr ?_)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change 0 < x 1 + 1 / ((n : ℝ) + 1) * 1
  positivity

/-- Membership in `closure upperHalfPlane` is equivalent to `0 ≤ x 1`. -/
@[simp, grind =]
theorem mem_closure_upperHalfPlane_iff {x : E2} :
    x ∈ closure upperHalfPlane ↔ 0 ≤ x 1 := by
  rw [closure_upperHalfPlane_eq, Set.mem_ofPred_eq]

/-- `closure upperHalfPlane` has unique differentials everywhere (`UniqueDiffOn ℝ`). -/
theorem uniqueDiffOn_closure_upperHalfPlane : UniqueDiffOn ℝ (closure upperHalfPlane) :=
  uniqueDiffOn_convex convex_upperHalfPlane.closure
    (nonempty_upperHalfPlane.mono (interior_maximal subset_closure isOpen_upperHalfPlane))

/-- Half-plane Schauder space predicate $BUC^{2,\alpha}(\overline{\Pi})$: `ψ : ℝ² → ℝ` is $C^2$ on
`closure upperHalfPlane`, bounded, uniformly continuous, and $\alpha$-Hölder on
`closure upperHalfPlane`, with bounded, uniformly continuous, and $\alpha$-Hölder iterated Fréchet
derivatives `iteratedFDerivWithin ℝ k ψ (closure upperHalfPlane)` up to order `k ≤ 2`. -/
def IsHalfPlaneBUC2Holder (α : ℝ≥0) (ψ : E2 → ℝ) : Prop :=
  ContDiffOn ℝ 2 ψ (closure upperHalfPlane) ∧
  UniformContinuousOn ψ (closure upperHalfPlane) ∧
  (∃ M ≥ 0, ∀ x ∈ closure upperHalfPlane, |ψ x| ≤ M) ∧
  (∃ C : ℝ≥0, HolderOnWith C α ψ (closure upperHalfPlane)) ∧
  ∀ k ≤ 2,
    UniformContinuousOn (iteratedFDerivWithin ℝ k ψ (closure upperHalfPlane))
      (closure upperHalfPlane) ∧
    (∃ M ≥ 0, ∀ x ∈ closure upperHalfPlane,
      ‖iteratedFDerivWithin ℝ k ψ (closure upperHalfPlane) x‖ ≤ M) ∧
    (∃ C : ℝ≥0, HolderOnWith C α
      (iteratedFDerivWithin ℝ k ψ (closure upperHalfPlane)) (closure upperHalfPlane))

/-- Unfolding equivalence for `IsHalfPlaneBUC2Holder`. -/
theorem isHalfPlaneBUC2Holder_iff {α : ℝ≥0} {ψ : E2 → ℝ} :
    IsHalfPlaneBUC2Holder α ψ ↔
      ContDiffOn ℝ 2 ψ (closure upperHalfPlane) ∧
      UniformContinuousOn ψ (closure upperHalfPlane) ∧
      (∃ M ≥ 0, ∀ x ∈ closure upperHalfPlane, |ψ x| ≤ M) ∧
      (∃ C : ℝ≥0, HolderOnWith C α ψ (closure upperHalfPlane)) ∧
      ∀ k ≤ 2,
        UniformContinuousOn (iteratedFDerivWithin ℝ k ψ (closure upperHalfPlane))
          (closure upperHalfPlane) ∧
        (∃ M ≥ 0, ∀ x ∈ closure upperHalfPlane,
          ‖iteratedFDerivWithin ℝ k ψ (closure upperHalfPlane) x‖ ≤ M) ∧
        (∃ C : ℝ≥0, HolderOnWith C α
          (iteratedFDerivWithin ℝ k ψ (closure upperHalfPlane)) (closure upperHalfPlane)) := by
  rfl

/-- Every bounded globally Lipschitz real-valued function on a pseudometric space is globally
$\alpha$-Hölder for $0 \le \alpha \le 1$. -/
theorem holderWith_of_bdd_lipschitz {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} {M L : ℝ} (hM0 : 0 ≤ M) (hL0 : 0 ≤ L)
    (hbdd : ∀ x, |f x| ≤ M) (hlip : ∀ x y, |f x - f y| ≤ L * dist x y)
    {α : ℝ≥0} (hα1 : α ≤ 1) :
    HolderWith (2 * M + L).toNNReal α f := by
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  rcases le_or_gt (dist x y) 1 with hd_le | hd_gt
  · rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hd_pos
    · have hxy := hlip x y
      rw [← hd0, mul_zero] at hxy
      rw [le_antisymm hxy (abs_nonneg _)]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg dist_nonneg _)
    · have hrpow : dist x y ≤ dist x y ^ (α : ℝ) :=
        (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le hα1)
      calc |f x - f y| ≤ L * dist x y := hlip x y
        _ ≤ L * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_left hrpow hL0
        _ ≤ (2 * M + L) * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)
  · calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
      _ ≤ (2 * M + L) * 1 := by linarith [hbdd x, hbdd y]
      _ ≤ (2 * M + L) * dist x y ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.one_le_rpow hd_gt.le α.coe_nonneg) (by positivity)

/-- Every global $C_b^{2,\alpha}(\mathbb{R}^2)$ function (`TauCeti.CkHolderSpace 2 α`) restricts to
an element of `IsHalfPlaneBUC2Holder α`. -/
theorem isHalfPlaneBUC2Holder_of_ckHolderSpace {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (u : TauCeti.CkHolderSpace 2 α E2 ℝ) :
    IsHalfPlaneBUC2Holder α u := by
  have hu_cd : ContDiff ℝ 2 (u : E2 → ℝ) := u.contDiff
  have hu_bdd : ∀ x : E2, |u x| ≤ ‖u‖ := fun x ↦ by
    simpa only [Real.norm_eq_abs] using u.norm_apply_le x
  have hu_df : ∀ x : E2, ‖fderiv ℝ (u : E2 → ℝ) x‖ ≤ ‖u‖ := fun x ↦
    (u.norm_fderiv_le_iteratedFDeriv_one (k := 1) x).trans (u.norm_iteratedFDeriv_le 1)
  have hu_lip : ∀ x y : E2, |u x - u y| ≤ ‖u‖ * dist x y := fun x y ↦ by
    simpa only [Real.norm_eq_abs, dist_eq_norm] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hu_cd.differentiable (by norm_num)).differentiableAt)
        (fun z _ ↦ hu_df z) (mem_univ y) (mem_univ x)
  have hu_hold : HolderWith (2 * ‖u‖ + ‖u‖).toNNReal α (u : E2 → ℝ) :=
    holderWith_of_bdd_lipschitz (norm_nonneg u) (norm_nonneg u) hu_bdd hu_lip hα1.le
  rw [isHalfPlaneBUC2Holder_iff]
  refine ⟨hu_cd.contDiffOn, (hu_hold.uniformContinuous hα).uniformContinuousOn,
    ⟨‖u‖, norm_nonneg u, fun x _ ↦ hu_bdd x⟩,
    ⟨_, hu_hold.holderOnWith (closure upperHalfPlane)⟩, fun k hk ↦ ?_⟩
  have heq : EqOn (iteratedFDerivWithin ℝ k (u : E2 → ℝ) (closure upperHalfPlane))
      (_root_.iteratedFDeriv ℝ k (u : E2 → ℝ)) (closure upperHalfPlane) := fun x hx ↦
    iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_closure_upperHalfPlane
      ((hu_cd.of_le (by exact_mod_cast hk)).contDiffAt) hx
  have hk_hold : HolderWith (3 * ‖u‖₊) α (_root_.iteratedFDeriv ℝ k (u : E2 → ℝ)) :=
    u.holderWith_iteratedFDeriv_of_le hα1.le hk
  have huc : UniformContinuousOn
      (iteratedFDerivWithin ℝ k (u : E2 → ℝ) (closure upperHalfPlane))
      (closure upperHalfPlane) := by
    rw [uniformContinuousOn_iff_restrict]
    have hres : (closure upperHalfPlane).domRestrict
          (iteratedFDerivWithin ℝ k (u : E2 → ℝ) (closure upperHalfPlane)) =
        (closure upperHalfPlane).domRestrict (_root_.iteratedFDeriv ℝ k (u : E2 → ℝ)) :=
      funext fun x ↦ heq x.2
    rw [hres, ← uniformContinuousOn_iff_restrict]
    exact (hk_hold.uniformContinuous hα).uniformContinuousOn
  refine ⟨huc, ⟨‖u‖, norm_nonneg u, fun x hx ↦ heq hx ▸ u.norm_iteratedFDeriv_apply_le hk x⟩,
    ⟨3 * ‖u‖₊, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩⟩
  rw [heq hx, heq hy]; exact hk_hold.dist_le x y

/-! ### 2. Heat-subordination Lipschitz regularity and $C_b^{2,\alpha}(\mathbb{R}^2)$ bootstrap -/

private lemma besselStreamWhole_eq_integral_heatCauchyPotential {q : E2 → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hq_meas : AEStronglyMeasurable q volume) (hq_bdd : ∀ y : E2, |q y| ≤ M)
    (x : E2) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * TauCeti.heatCauchyPotential q t x)
      (Ioi 0) volume ∧
    besselStreamWhole q x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * TauCeti.heatCauchyPotential q t x := by
  let μ_t : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let Φ : ℝ → E2 → ℝ := fun t y ↦ Real.exp (-t) * TauCeti.heatKernel t (x - y) * q y
  have hK2_meas : Measurable (fun p : ℝ × E2 ↦ TauCeti.heatKernel p.1 (x - p.2)) := by
    have heq : (fun p : ℝ × E2 ↦ TauCeti.heatKernel p.1 (x - p.2)) =
        fun p ↦ (4 * π * p.1) ^ (-(Module.finrank ℝ E2 : ℝ) / 2) *
          Real.exp (-‖x - p.2‖ ^ 2 / (4 * p.1)) :=
      funext fun p ↦ TauCeti.heatKernel_apply p.1 (x - p.2)
    rw [heq]
    exact ((measurable_const.mul measurable_fst).pow_const _).mul
      (Real.continuous_exp.measurable.comp
        (((continuous_norm.measurable.comp (measurable_const.sub measurable_snd)).pow_const
          2).neg.div (measurable_const.mul measurable_fst)))
  have hK_meas : Measurable
      (fun p : ℝ × E2 ↦ Real.exp (-p.1) * TauCeti.heatKernel p.1 (x - p.2)) :=
    (Real.continuous_exp.measurable.comp measurable_fst.neg).mul hK2_meas
  have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ) (μ_t.prod volume) :=
    hK_meas.aestronglyMeasurable.mul hq_meas.comp_snd
  have hΦ_int : Integrable (Function.uncurry Φ) (μ_t.prod volume) := by
    refine ⟨hΦ_meas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hΦ_meas.eNorm]
    have hae_t : ∀ᵐ t : ℝ ∂μ_t,
        (∫⁻ y : E2, ‖Φ t y‖ₑ ∂volume) ≤ ENNReal.ofReal (M * Real.exp (-t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hpt : ∀ y : E2, ‖Φ t y‖ₑ ≤
          ENNReal.ofReal (M * Real.exp (-t) * TauCeti.heatKernel t (x - y)) := fun y ↦ by
        dsimp only [Φ]
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (TauCeti.heatKernel_pos ht (x - y))]
        refine ENNReal.ofReal_le_ofReal ?_
        calc Real.exp (-t) * TauCeti.heatKernel t (x - y) * |q y|
            ≤ Real.exp (-t) * TauCeti.heatKernel t (x - y) * M :=
              mul_le_mul_of_nonneg_left (hq_bdd y)
                (mul_nonneg (Real.exp_pos _).le (TauCeti.heatKernel_pos ht (x - y)).le)
          _ = M * Real.exp (-t) * TauCeti.heatKernel t (x - y) := by ring
      have hK_int : Integrable
          (fun y : E2 ↦ M * Real.exp (-t) * TauCeti.heatKernel t (x - y)) volume :=
        ((TauCeti.integrable_heatKernel (E := E2) ht).comp_sub_left x).const_mul
          (M * Real.exp (-t))
      have hK_eq : ∫ y : E2, M * Real.exp (-t) * TauCeti.heatKernel t (x - y) =
          M * Real.exp (-t) := by
        rw [integral_const_mul, integral_sub_left_eq_self _ volume x,
          TauCeti.integral_heatKernel ht, mul_one]
      calc (∫⁻ y : E2, ‖Φ t y‖ₑ ∂volume)
          ≤ ∫⁻ y : E2,
              ENNReal.ofReal (M * Real.exp (-t) * TauCeti.heatKernel t (x - y)) ∂volume :=
            lintegral_mono hpt
        _ = ENNReal.ofReal (∫ y : E2, M * Real.exp (-t) * TauCeti.heatKernel t (x - y)) :=
            (ofReal_integral_eq_lintegral_ofReal hK_int
              (Eventually.of_forall fun y ↦
                mul_nonneg (mul_nonneg hM0 (Real.exp_pos _).le)
                  (TauCeti.heatKernel_pos ht (x - y)).le)).symm
        _ = ENNReal.ofReal (M * Real.exp (-t)) := by rw [hK_eq]
    calc ∫⁻ t : ℝ, (∫⁻ y : E2, ‖Φ t y‖ₑ ∂volume) ∂μ_t
        ≤ ∫⁻ t : ℝ, ENNReal.ofReal (M * Real.exp (-t)) ∂μ_t := lintegral_mono_ae hae_t
      _ < ∞ := by
          have hint_exp : Integrable (fun t : ℝ ↦ M * Real.exp (-t)) μ_t :=
            (integrableOn_exp_neg_Ioi 0).const_mul M
          rw [← ofReal_integral_eq_lintegral_ofReal hint_exp
            (Eventually.of_forall fun t ↦ mul_nonneg hM0 (Real.exp_pos _).le)]
          exact ENNReal.ofReal_lt_top
  have h_lhs : ∀ᵐ t : ℝ ∂μ_t,
      ∫ y : E2, Φ t y = Real.exp (-t) * TauCeti.heatCauchyPotential q t x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp only [Φ]
    have hpull : (fun y : E2 ↦ Real.exp (-t) * TauCeti.heatKernel t (x - y) * q y) =
        fun y ↦ Real.exp (-t) * (TauCeti.heatKernel t (x - y) * q y) :=
      funext fun _ ↦ mul_assoc _ _ _
    rw [hpull, integral_const_mul, TauCeti.heatCauchyPotential_eq_convolution q ht x]
    congr 1
    let g : E2 → ℝ := fun z ↦ TauCeti.heatKernel t z * q (x - z)
    have hsub : (∫ y : E2, TauCeti.heatKernel t (x - y) * q y) = ∫ y : E2, g (x - y) :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by simp [g, sub_sub_cancel])
    rw [hsub, integral_sub_left_eq_self g volume x, convolution_def]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [g, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have h_rhs : ∀ᵐ y : E2 ∂volume,
      ∫ t : ℝ, Φ t y ∂μ_t = besselFundamental2D (x - y) * q y := by
    have hne : ({x} : Set E2)ᶜ ∈ ae volume := by
      rw [compl_mem_ae_iff, measure_singleton]
    filter_upwards [hne] with y hy
    have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (mem_compl_singleton_iff.mp hy))
    dsimp only [Φ, μ_t]
    rw [integral_mul_const, besselFundamental2D_eq_integral_heatKernel hxy]
  refine ⟨hΦ_int.integral_prod_left.congr h_lhs, ?_⟩
  rw [besselStreamWhole_apply, ← integral_congr_ae h_rhs,
    ← integral_integral_swap hΦ_int, integral_congr_ae h_lhs]

private lemma exists_lipschitz_besselStreamWhole {q : E2 → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hq_meas : AEStronglyMeasurable q volume) (hq_bdd : ∀ y : E2, |q y| ≤ M) :
    ∃ L ≥ 0, ∀ x x' : E2, |besselStreamWhole q x - besselStreamWhole q x'| ≤ L * ‖x - x'‖ := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E2) 1
  set K₁ : ℝ := max C₀ 0
  have hK₁_nn : 0 ≤ K₁ := le_max_right C₀ 0
  have hgam_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (-1 / 2 : ℝ)) (Ioi 0) volume := by
    have hg := Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)
    refine hg.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    norm_num
  set I_gam : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (-1 / 2 : ℝ)
  have hIgam_nn : 0 ≤ I_gam :=
    integral_nonneg_of_ae (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
      fun t (ht : 0 < t) ↦ mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
  refine ⟨K₁ * M * I_gam, by positivity, fun x x' ↦ ?_⟩
  obtain ⟨hint_x, heq_x⟩ := besselStreamWhole_eq_integral_heatCauchyPotential hM0 hq_meas hq_bdd x
  obtain ⟨hint_x', heq_x'⟩ :=
    besselStreamWhole_eq_integral_heatCauchyPotential hM0 hq_meas hq_bdd x'
  rw [heq_x, heq_x', ← integral_sub hint_x hint_x', ← Real.norm_eq_abs]
  have hnorm_q : ∀ᵐ y : E2 ∂volume, ‖q y‖ ≤ M :=
    Eventually.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hq_bdd y
  have hslice_lip : ∀ t > 0,
      |TauCeti.heatCauchyPotential q t x - TauCeti.heatCauchyPotential q t x'| ≤
        (K₁ * t ^ (-1 / 2 : ℝ) * M) * ‖x - x'‖ := fun t ht ↦ by
    rw [TauCeti.heatCauchyPotential_eq_convolution q ht x,
      TauCeti.heatCauchyPotential_eq_convolution q ht x']
    have hcd := TauCeti.contDiff_heatKernel_convolution ht hnorm_q
    have hdf_le : ∀ z : E2, ‖fderiv ℝ (TauCeti.heatKernel t ⋆ q) z‖ ≤
        K₁ * t ^ (-1 / 2 : ℝ) * M := fun z ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg hK₁_nn (Real.rpow_nonneg ht.le _)) hM0) fun v ↦ ?_
      have h1 : fderiv ℝ (TauCeti.heatKernel t ⋆ q) z v =
          iteratedFDeriv ℝ 1 (TauCeti.heatKernel t ⋆ q) z ![v] := by
        rw [iteratedFDeriv_one_apply]
        rfl
      rw [h1]
      calc ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel t ⋆ q) z ![v]‖
          ≤ ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel t ⋆ q) z‖ * ∏ i : Fin 1, ‖![v] i‖ :=
            (iteratedFDeriv ℝ 1 (TauCeti.heatKernel t ⋆ q) z).le_opNorm _
        _ = ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel t ⋆ q) z‖ * ‖v‖ := by simp
        _ ≤ ((∫ w : E2, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel t : E2 → ℝ) w‖) * M) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le ht hnorm_q 1 z)
              (norm_nonneg v)
        _ ≤ (K₁ * t ^ (-1 / 2 : ℝ) * M) * ‖v‖ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hM0) (norm_nonneg v)
            have hc := hC₀ t ht
            simp only [Nat.cast_one] at hc
            exact hc.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0)
              (Real.rpow_nonneg ht.le _))
    have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hcd.differentiable (by simp)).differentiableAt)
      (fun z _ ↦ hdf_le z) (mem_univ x') (mem_univ x)
    simpa only [Real.norm_eq_abs] using hmvt
  calc ‖∫ t in Ioi (0 : ℝ),
          (Real.exp (-t) * TauCeti.heatCauchyPotential q t x -
            Real.exp (-t) * TauCeti.heatCauchyPotential q t x')‖
      ≤ ∫ t in Ioi (0 : ℝ),
          (K₁ * M * ‖x - x'‖) * (Real.exp (-t) * t ^ (-1 / 2 : ℝ)) := by
        refine norm_integral_le_of_norm_le (hgam_int.const_mul (K₁ * M * ‖x - x'‖)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-t) *
              |TauCeti.heatCauchyPotential q t x - TauCeti.heatCauchyPotential q t x'|
            ≤ Real.exp (-t) * ((K₁ * t ^ (-1 / 2 : ℝ) * M) * ‖x - x'‖) :=
              mul_le_mul_of_nonneg_left (hslice_lip t ht) (Real.exp_pos _).le
          _ = (K₁ * M * ‖x - x'‖) * (Real.exp (-t) * t ^ (-1 / 2 : ℝ)) := by ring
    _ = (K₁ * M * I_gam) * ‖x - x'‖ := by
        rw [integral_const_mul]
        dsimp only [I_gam]
        ring

private lemma abs_oddPosPart_sub_le {S : Set E2} {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    {f q : E2 → ℝ}
    (hf_lip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * ‖x - y‖)
    (hf_zero : ∀ z : E2, z 1 = 0 → f z = 0)
    (hS_proj : ∀ x ∈ S, (!₂[x 0, 0] : E2) ∈ S)
    (hq_pos : ∀ z : E2, 0 ≤ z 1 → q z = lam * max (f z) 0)
    (hq_neg : ∀ z : E2, z 1 ≤ 0 → q z = -lam * max (-f z) 0)
    {x y : E2} (hx : x ∈ S) (hy : y ∈ S) :
    |q x - q y| ≤ lam * L * ‖x - y‖ := by
  have hmax_lip : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]
    constructor <;>
      rcases max_cases a (0 : ℝ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases max_cases b (0 : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rw [h1, h2] <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]
  have hf_vert : ∀ z ∈ S, |f z| ≤ L * |z 1| := fun z hz ↦ by
    have hz0 : f !₂[z 0, 0] = 0 := hf_zero !₂[z 0, 0] rfl
    have h1 := hf_lip z hz !₂[z 0, 0] (hS_proj z hz)
    have hn : ‖z - (!₂[z 0, 0] : E2)‖ = |z 1| := by
      refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
      simp only [PiLp.sub_apply]
      change (z 0 - z 0) ^ 2 + (z 1 - 0) ^ 2 = z 1 ^ 2
      ring
    rw [hz0, sub_zero, hn] at h1
    exact h1
  have hq_vert : ∀ z ∈ S, |q z| ≤ lam * L * |z 1| := fun z hz ↦ by
    rcases le_total 0 (z 1) with hz1 | hz1
    · rw [hq_pos z hz1, abs_mul, abs_of_nonneg hlam, abs_of_nonneg (le_max_right _ _)]
      have hm : max (f z) 0 ≤ |f z| := max_le (le_abs_self _) (abs_nonneg _)
      calc lam * max (f z) 0 ≤ lam * |f z| := mul_le_mul_of_nonneg_left hm hlam
        _ ≤ lam * (L * |z 1|) := mul_le_mul_of_nonneg_left (hf_vert z hz) hlam
        _ = lam * L * |z 1| := by ring
    · rw [hq_neg z hz1, abs_mul, abs_neg, abs_of_nonneg hlam, abs_of_nonneg (le_max_right _ _)]
      have hm : max (-f z) 0 ≤ |f z| :=
        max_le ((le_abs_self (-f z)).trans_eq (abs_neg _)) (abs_nonneg _)
      calc lam * max (-f z) 0 ≤ lam * |f z| := mul_le_mul_of_nonneg_left hm hlam
        _ ≤ lam * (L * |z 1|) := mul_le_mul_of_nonneg_left (hf_vert z hz) hlam
        _ = lam * L * |z 1| := by ring
  have hcoord1 : |x 1 - y 1| ≤ ‖x - y‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 1
  rcases le_total 0 (x 1) with hx1 | hx1 <;> rcases le_total 0 (y 1) with hy1 | hy1
  · rw [hq_pos x hx1, hq_pos y hy1, ← mul_sub, abs_mul, abs_of_nonneg hlam]
    calc lam * |max (f x) 0 - max (f y) 0|
        ≤ lam * |f x - f y| := mul_le_mul_of_nonneg_left (hmax_lip _ _) hlam
      _ ≤ lam * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hf_lip x hx y hy) hlam
      _ = lam * L * ‖x - y‖ := by ring
  · have hsum : |x 1| + |y 1| = |x 1 - y 1| := by
      rw [abs_of_nonneg hx1, abs_of_nonpos hy1, abs_of_nonneg (by linarith)]
      ring
    calc |q x - q y| ≤ |q x| + |q y| := abs_sub _ _
      _ ≤ lam * L * |x 1| + lam * L * |y 1| := add_le_add (hq_vert x hx) (hq_vert y hy)
      _ = lam * L * (|x 1| + |y 1|) := by ring
      _ = lam * L * |x 1 - y 1| := by rw [hsum]
      _ ≤ lam * L * ‖x - y‖ := mul_le_mul_of_nonneg_left hcoord1 (by positivity)
  · have hsum : |x 1| + |y 1| = |x 1 - y 1| := by
      rw [abs_of_nonpos hx1, abs_of_nonneg hy1, abs_of_nonpos (by linarith)]
      ring
    calc |q x - q y| ≤ |q x| + |q y| := abs_sub _ _
      _ ≤ lam * L * |x 1| + lam * L * |y 1| := add_le_add (hq_vert x hx) (hq_vert y hy)
      _ = lam * L * (|x 1| + |y 1|) := by ring
      _ = lam * L * |x 1 - y 1| := by rw [hsum]
      _ ≤ lam * L * ‖x - y‖ := mul_le_mul_of_nonneg_left hcoord1 (by positivity)
  · rw [hq_neg x hx1, hq_neg y hy1, show -lam * max (-f x) 0 - -lam * max (-f y) 0 =
      -lam * (max (-f x) 0 - max (-f y) 0) by ring, abs_mul, abs_neg, abs_of_nonneg hlam]
    calc lam * |max (-f x) 0 - max (-f y) 0|
        ≤ lam * |-f x - -f y| := mul_le_mul_of_nonneg_left (hmax_lip _ _) hlam
      _ = lam * |f x - f y| := by rw [show -f x - -f y = -(f x - f y) by ring, abs_neg]
      _ ≤ lam * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hf_lip x hx y hy) hlam
      _ = lam * L * ‖x - y‖ := by ring

private lemma eq_besselStreamWhole_of_ckHolderSpace {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (qH : TauCeti.HolderSpace α E2 ℝ) :
    let u := TauCeti.PDE.wholeSpaceResolventL hα hα1 (-qH)
    ∀ x : E2, (u : E2 → ℝ) x = besselStreamWhole (qH : E2 → ℝ) x := by
  intro u x
  have hu_cd : ContDiff ℝ 2 (u : E2 → ℝ) := u.contDiff
  have hu0 : ∀ y : E2, ‖(u : E2 → ℝ) y‖ ≤ ‖u‖ := u.norm_apply_le
  have hu1 : ∀ y : E2, ‖fderiv ℝ (u : E2 → ℝ) y‖ ≤ ‖u.iteratedFDeriv 1‖ :=
    u.norm_fderiv_le_iteratedFDeriv_one (k := 1)
  have hu2 : ∀ y : E2, ‖fderiv ℝ (fderiv ℝ (u : E2 → ℝ)) y‖ ≤ ‖u.iteratedFDeriv 2‖ :=
    u.norm_fderiv_fderiv_le_iteratedFDeriv_two (k := 0)
  have hq_cont : Continuous (qH : E2 → ℝ) := qH.continuous
  have hq_bdd : ∀ y : E2, ‖(qH : E2 → ℝ) y‖ ≤ ‖qH‖ := qH.norm_apply_le
  obtain ⟨hint_q, heq_q⟩ := besselStreamWhole_eq_integral_heatCauchyPotential
    (norm_nonneg qH) hq_cont.aestronglyMeasurable
    (fun y ↦ by simpa only [Real.norm_eq_abs] using hq_bdd y) x
  let F : ℝ → ℝ := fun t ↦ Real.exp (-t) * TauCeti.heatCauchyPotential (u : E2 → ℝ) t x
  have hF_cont : Continuous F :=
    (Real.continuous_exp.comp continuous_neg).mul
      ((TauCeti.continuous_heatCauchyPotential hu_cd.continuous hu0).comp
        (continuous_id.prodMk continuous_const))
  have hF0 : F 0 = u x := by
    simp [F, TauCeti.heatCauchyPotential_zero]
  have hF_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt F (-(Real.exp (-t) * TauCeti.heatCauchyPotential (qH : E2 → ℝ) t x)) t := by
    intro t (ht : 0 < t)
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [mul_neg, mul_one] using (hasDerivAt_neg t).exp
    have hd_cp := TauCeti.hasDerivAt_heatCauchyPotential hu_cd hu0 hu1 hu2 ht x
    have hΔu : Δ (u : E2 → ℝ) = (u : E2 → ℝ) + (-1 : ℝ) • (qH : E2 → ℝ) := funext fun y ↦ by
      have hpde := TauCeti.PDE.laplacian_sub_wholeSpaceResolventL hα hα1 (-qH) y
      rw [TauCeti.HolderSpace.neg_apply] at hpde
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hnq_bdd : ∀ y : E2, ‖((-1 : ℝ) • (qH : E2 → ℝ)) y‖ ≤ ‖qH‖ := fun y ↦ by
      simpa only [Pi.smul_apply, norm_smul, norm_neg, norm_one, one_mul] using hq_bdd y
    have hcp_Δ : TauCeti.heatCauchyPotential (Δ (u : E2 → ℝ)) t x =
        TauCeti.heatCauchyPotential (u : E2 → ℝ) t x -
          TauCeti.heatCauchyPotential (qH : E2 → ℝ) t x := by
      rw [hΔu, TauCeti.heatCauchyPotential_add hu_cd.continuous hu0
        (hq_cont.const_smul (-1 : ℝ)) hnq_bdd t x,
        TauCeti.heatCauchyPotential_smul (-1) (qH : E2 → ℝ) t x]
      ring
    exact (hd_exp.mul hd_cp).congr_deriv (by rw [hcp_Δ]; ring)
  have hF_top : Tendsto F atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (g := fun t ↦ Real.exp (-t) * ‖u‖) (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) ?_)
    · dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (TauCeti.norm_heatCauchyPotential_le hu0 t x)
        (Real.exp_pos _).le
    · simpa only [zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ‖u‖
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    hF_cont.continuousWithinAt hF_deriv hint_q.neg hF_top
  simp only [integral_neg, hF0, zero_sub, neg_inj] at hftc
  exact hftc.symm.trans heq_q.symm

/-- Elliptic $C_b^{2,\alpha}(\mathbb{R}^2)$ bootstrap for `besselPotentialHalfPlane`: if
$\omega \in L^1(\Pi) \cap L^2(\Pi)$ satisfies $\omega = \lambda (\mathcal{G}\omega - W x_2)_+$ a.e.
on $\Pi$ with $\lambda \ge 0$ and $W \ge 0$, then for every $0 < \alpha < 1$ there exists
$u \in C_b^{2,\alpha}(\mathbb{R}^2)$ odd in $x_2$ agreeing with `besselPotentialHalfPlane ω` on
$\overline{\Pi}$ and solving $-\Delta u + u = \lambda (u - W x_2)_+$ classically on $\Pi$. -/
theorem exists_ckHolderSpace_eq_besselPotentialHalfPlane
    {ω : E2 → ℝ} (hω1 : MemLp ω 1 (volume.restrict upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict upperHalfPlane))
    {lam W : ℝ} (hlam : 0 ≤ lam) (hW : 0 ≤ W)
    (hω_eq : ω =ᵐ[volume.restrict upperHalfPlane]
      fun x ↦ lam * max (besselPotentialHalfPlane ω x - W * x 1) 0)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ u : TauCeti.CkHolderSpace 2 α E2 ℝ,
      (∀ x : E2, u (reflectSecond x) = -u x) ∧
      (∀ x ∈ closure upperHalfPlane, (u : E2 → ℝ) x = besselPotentialHalfPlane ω x) ∧
      (∀ x ∈ upperHalfPlane, -(Δ (u : E2 → ℝ) x) + u x = lam * max (u x - W * x 1) 0) := by
  let ω₀ : E2 → ℝ := fun x ↦ lam * max (besselPotentialHalfPlane ω x - W * x 1) 0
  let q : E2 → ℝ := oddExtendSecond ω₀
  have hpot_congr : ∀ x : E2, besselPotentialHalfPlane ω₀ x = besselPotentialHalfPlane ω x :=
    fun x ↦ by
      rw [besselPotentialHalfPlane_def, besselPotentialHalfPlane_def]
      exact integral_congr_ae (hω_eq.symm.mono fun y hy ↦ by dsimp only [ω₀] at hy ⊢; rw [hy])
  have hω₀1 : MemLp ω₀ 1 (volume.restrict upperHalfPlane) := hω1.ae_eq hω_eq
  have hω₀2 : MemLp ω₀ 2 (volume.restrict upperHalfPlane) := hω2.ae_eq hω_eq
  have hq1 : MemLp q 1 volume := memLp_oddExtendSecond hω₀1
  set M₀ : ℝ := (eLpNorm besselFundamental2D 4 volume).toReal *
    (eLpNorm ω 1 (volume.restrict upperHalfPlane)).toReal ^ (1 / 2 : ℝ) *
    (eLpNorm ω 2 (volume.restrict upperHalfPlane)).toReal ^ (1 / 2 : ℝ)
  have hM₀_nn : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hω₀_bdd : ∀ x : E2, 0 < x 1 → |ω₀ x| ≤ lam * M₀ := fun x hx ↦ by
    dsimp only [ω₀]
    rw [abs_mul, abs_of_nonneg hlam, abs_of_nonneg (le_max_right _ _)]
    refine mul_le_mul_of_nonneg_left (max_le ?_ hM₀_nn) hlam
    have hb := (le_abs_self _).trans (abs_besselPotentialHalfPlane_le hω1 hω2 hx.le)
    have hWx : 0 ≤ W * x 1 := mul_nonneg hW hx.le
    dsimp only [M₀] at hb ⊢
    linarith
  have hq_bdd : ∀ x : E2, |q x| ≤ lam * M₀ := fun x ↦ by
    dsimp only [q]
    rcases lt_trichotomy 0 (x 1) with hx | hx | hx
    · rw [oddExtendSecond_of_pos _ hx]; exact hω₀_bdd x hx
    · rw [oddExtendSecond_of_zero _ hx.symm, abs_zero]; positivity
    · rw [oddExtendSecond_of_neg _ hx, abs_neg]
      exact hω₀_bdd (reflectSecond x) (by simp [hx])
  have hstream_eq : ∀ x : E2, besselStreamWhole q x = besselPotentialHalfPlane ω x := fun x ↦
    (besselStreamWhole_oddExtendSecond_eq hω₀2 x).trans (hpot_congr x)
  obtain ⟨L_ψ, hLψ_nn, hψ_lip⟩ := exists_lipschitz_besselStreamWhole (by positivity)
    hq1.aestronglyMeasurable hq_bdd
  let f : E2 → ℝ := fun x ↦ besselPotentialHalfPlane ω x - W * x 1
  have hf_lip : ∀ x ∈ (univ : Set E2), ∀ y ∈ (univ : Set E2),
      |f x - f y| ≤ (L_ψ + W) * ‖x - y‖ := fun x _ y _ ↦ by
    have h1 : |besselPotentialHalfPlane ω x - besselPotentialHalfPlane ω y| ≤ L_ψ * ‖x - y‖ := by
      rw [← hstream_eq x, ← hstream_eq y]; exact hψ_lip x y
    have h2 : |W * x 1 - W * y 1| ≤ W * ‖x - y‖ := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hW]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 1) hW
    dsimp only [f]
    calc |(besselPotentialHalfPlane ω x - W * x 1) - (besselPotentialHalfPlane ω y - W * y 1)|
        ≤ |besselPotentialHalfPlane ω x - besselPotentialHalfPlane ω y| +
            |W * x 1 - W * y 1| := by
          simpa only [show (besselPotentialHalfPlane ω x - W * x 1) -
            (besselPotentialHalfPlane ω y - W * y 1) =
            (besselPotentialHalfPlane ω x - besselPotentialHalfPlane ω y) -
              (W * x 1 - W * y 1) by ring] using abs_sub _ _
      _ ≤ (L_ψ + W) * ‖x - y‖ := by linarith [h1, h2]
  have hf_zero : ∀ z : E2, z 1 = 0 → f z = 0 := fun z hz ↦ by
    dsimp only [f]; rw [besselPotentialHalfPlane_zero_boundary ω hz, hz, mul_zero, sub_zero]
  have hpot_odd : ∀ z : E2,
      besselPotentialHalfPlane ω (reflectSecond z) = -besselPotentialHalfPlane ω z := fun z ↦ by
    rw [besselPotentialHalfPlane_def, besselPotentialHalfPlane_def, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_upperHalfPlane fun y _ ↦ by
      rw [besselGreenHalfPlane_reflectSecond_left, neg_mul]
  have hq_pos : ∀ z : E2, 0 ≤ z 1 → q z = lam * max (f z) 0 := fun z hz ↦ by
    dsimp only [q]
    rcases hz.eq_or_lt with hz0 | hpos
    · rw [oddExtendSecond_of_zero _ hz0.symm, hf_zero z hz0.symm, max_self, mul_zero]
    · exact oddExtendSecond_of_pos _ hpos
  have hq_neg : ∀ z : E2, z 1 ≤ 0 → q z = -lam * max (-f z) 0 := fun z hz ↦ by
    dsimp only [q]
    rcases hz.eq_or_lt with hz0 | hneg
    · rw [oddExtendSecond_of_zero _ hz0, hf_zero z hz0, neg_zero, max_self, mul_zero]
    · rw [oddExtendSecond_of_neg _ hneg]; dsimp only [ω₀, f]
      rw [hpot_odd z, reflectSecond_apply_one]; ring_nf
  have hq_lip : ∀ x y : E2, |q x - q y| ≤ (lam * (L_ψ + W)) * dist x y := fun x y ↦ by
    rw [dist_eq_norm]
    exact abs_oddPosPart_sub_le hlam (by positivity) hf_lip hf_zero
      (fun _ _ ↦ mem_univ _) hq_pos hq_neg (mem_univ x) (mem_univ y)
  have hq_hold : HolderWith (2 * (lam * M₀) + lam * (L_ψ + W)).toNNReal α q :=
    holderWith_of_bdd_lipschitz (by positivity) (by positivity) hq_bdd hq_lip hα1.le
  let qH : TauCeti.HolderSpace α E2 ℝ :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup q (hq_hold.continuous hα) (lam * M₀)
        fun x ↦ by simpa only [Real.norm_eq_abs] using hq_bdd x)
      (by rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]; exact hq_hold.memHolder)
  have hqH_apply : ∀ x : E2, qH x = q x := fun x ↦ by
    rw [TauCeti.HolderSpace.ofBoundedContinuousFunction_apply,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  let u := TauCeti.PDE.wholeSpaceResolventL hα hα1 (-qH)
  have hu_eq : ∀ x : E2, (u : E2 → ℝ) x = besselPotentialHalfPlane ω x := fun x ↦ by
    have h1 := eq_besselStreamWhole_of_ckHolderSpace hα hα1 qH x
    rw [show (qH : E2 → ℝ) = q from funext hqH_apply, hstream_eq x] at h1; exact h1
  refine ⟨u, fun x ↦ ?_, fun x _ ↦ hu_eq x, fun x hx ↦ ?_⟩
  · refine TauCeti.PDE.wholeSpaceResolventL_comp_linearIsometryEquiv_neg hα hα1 reflectSecond
      (fun y ↦ ?_) x
    simp only [TauCeti.HolderSpace.neg_apply, hqH_apply]
    dsimp only [q]; rw [oddExtendSecond_reflectSecond, neg_neg]
  · have hpde := TauCeti.PDE.laplacian_sub_wholeSpaceResolventL hα hα1 (-qH) x
    rw [TauCeti.HolderSpace.neg_apply, hqH_apply] at hpde
    have hqx : q x = lam * max (u x - W * x 1) 0 := by
      dsimp only [q, ω₀]; rw [oddExtendSecond_of_pos _ (mem_upperHalfPlane_iff.mp hx), hu_eq x]
    linarith

private lemma eq_of_laplacian_sub_eq_of_bdd {u v : E2 → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hbdd : Bornology.IsBounded (range (u - v)))
    (hpde : ∀ x : E2, Δ u x - u x = Δ v x - v x) :
    u = v := by
  have hId_nonneg : ∀ (_ : E2) (ξ : E2),
      0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm' ξ := fun _ ξ ↦ by
    rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply', Matrix.one_mulVec]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ.ofLp i)
  have hOp : ∀ (w : E2 → ℝ) (y : E2),
      ∑ i : Fin 2, ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j *
        fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ w y 0 - 1 * w y = Δ w y - w y := fun w y ↦ by
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, map_zero, add_zero, one_mul, TauCeti.PDE.laplacian_eq_sum_single]
  exact TauCeti.PDE.eq_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_of_bdd
    (a := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (b := fun _ ↦ (0 : E2)) (γ := fun _ ↦ (1 : ℝ))
    (γ₀ := 1) (β := 0) (T := 2) one_pos hId_nonneg (fun _ ↦ by simp [Matrix.trace])
    (fun _ ↦ by simp) (fun _ ↦ le_rfl) hu hv hbdd (fun y ↦ by rw [hOp u y, hOp v y, hpde y])

/-- Global $C_b^{2,\alpha}(\mathbb{R}^2)$ upgrade of `lambStreamFun lam W` (`1 < lam`, `0 < W`,
`0 < α < 1`), obtained by inverting $\Delta - I$ on `-oddExtendSecond (lambVorticity lam W)` via
`TauCeti.PDE.wholeSpaceResolventL`. -/
theorem exists_ckHolderSpace_eq_lambStreamFun {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ u : TauCeti.CkHolderSpace 2 α E2 ℝ, ∀ x : E2, (u : E2 → ℝ) x = lambStreamFun lam W x := by
  let Ψ : E2 → ℝ := lambStreamFun lam W
  let q : E2 → ℝ := oddExtendSecond (lambVorticity lam W)
  set a : ℝ := lambRadius lam
  have ha_pos : 0 < a := lambRadius_pos hlam
  have hΨ_c2 : ContDiff ℝ 2 Ψ := contDiff_lambStreamFun hlam
  have hΨ_odd : ∀ x : E2, Ψ (reflectSecond x) = -Ψ x := fun x ↦ by
    rw [reflectSecond_def]; exact lambStreamFun_reflect lam W x
  let B : Set E2 := closedBall 0 (a + 1)
  have h0B : (0 : E2) ∈ B := mem_closedBall_zero_iff.mpr (by rw [norm_zero]; linarith)
  obtain ⟨z₀, _, hz₀_max⟩ := (isCompact_closedBall (0 : E2) (a + 1)).exists_isMaxOn ⟨0, h0B⟩
    ((hΨ_c2.continuous_fderiv (by norm_num)).norm).continuousOn
  set L₀ : ℝ := max ‖fderiv ℝ Ψ z₀‖ 0
  have hL₀_nn : 0 ≤ L₀ := le_max_right _ 0
  have hΨ_lip_B : ∀ x ∈ B, ∀ y ∈ B, |Ψ x - Ψ y| ≤ L₀ * ‖x - y‖ := fun x hx y hy ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_closedBall (0 : E2) (a + 1)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hΨ_c2.differentiable (by norm_num)).differentiableAt)
        (fun z hz ↦ (hz₀_max hz).trans (le_max_left _ 0)) hy hx
  let f : E2 → ℝ := fun x ↦ Ψ x - W * x 1
  have hf_lip_B : ∀ x ∈ B, ∀ y ∈ B, |f x - f y| ≤ (L₀ + W) * ‖x - y‖ := fun x hx y hy ↦ by
    have h2 : |W * x 1 - W * y 1| ≤ W * ‖x - y‖ := by
      rw [← mul_sub, abs_mul, abs_of_pos hW]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 1) hW.le
    dsimp only [f]
    calc |(Ψ x - W * x 1) - (Ψ y - W * y 1)|
        ≤ |Ψ x - Ψ y| + |W * x 1 - W * y 1| := by
          simpa only [show (Ψ x - W * x 1) - (Ψ y - W * y 1) =
            (Ψ x - Ψ y) - (W * x 1 - W * y 1) by ring] using abs_sub _ _
      _ ≤ (L₀ + W) * ‖x - y‖ := by linarith [hΨ_lip_B x hx y hy, h2]
  have hf_zero : ∀ z : E2, z 1 = 0 → f z = 0 := fun z hz ↦ by
    dsimp only [f, Ψ]; rw [lambStreamFun_boundary_eq_zero lam W hz, hz, mul_zero, sub_zero]
  have hB_proj : ∀ x ∈ B, (!₂[x 0, 0] : E2) ∈ B := fun x hx ↦ by
    rw [mem_closedBall_zero_iff] at hx ⊢
    refine (le_of_sq_le_sq ?_ (norm_nonneg x)).trans hx
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    change x 0 ^ 2 + 0 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2; nlinarith [sq_nonneg (x 1)]
  have hq_pos : ∀ z : E2, 0 ≤ z 1 → q z = lam * max (f z) 0 := fun z hz ↦ by
    dsimp only [q]
    rcases hz.eq_or_lt with hz0 | hpos
    · rw [oddExtendSecond_of_zero _ hz0.symm, hf_zero z hz0.symm, max_self, mul_zero]
    · rw [oddExtendSecond_of_pos _ hpos, lambVorticity_def]
  have hq_neg : ∀ z : E2, z 1 ≤ 0 → q z = -lam * max (-f z) 0 := fun z hz ↦ by
    dsimp only [q]
    rcases hz.eq_or_lt with hz0 | hneg
    · rw [oddExtendSecond_of_zero _ hz0, hf_zero z hz0, neg_zero, max_self, mul_zero]
    · rw [oddExtendSecond_of_neg _ hneg, lambVorticity_def,
        show lambStreamFun lam W (reflectSecond z) = -Ψ z from hΨ_odd z, reflectSecond_apply_one]
      dsimp only [f]; ring_nf
  have hq_lip_B : ∀ x ∈ B, ∀ y ∈ B, |q x - q y| ≤ lam * (L₀ + W) * ‖x - y‖ := fun x hx y hy ↦
    abs_oddPosPart_sub_le (by linarith) (by positivity) hf_lip_B hf_zero hB_proj hq_pos hq_neg
      hx hy
  have hq_out : ∀ z : E2, a ≤ ‖z‖ → q z = 0 := fun z hz ↦ by
    dsimp only [q]
    rcases lt_trichotomy 0 (z 1) with h1 | h1 | h1
    · rw [oddExtendSecond_of_pos _ h1]; exact lambVorticity_eq_zero_of_le hlam hW h1.le hz
    · exact oddExtendSecond_of_zero _ h1.symm
    · rw [oddExtendSecond_of_neg _ h1, neg_eq_zero]
      exact lambVorticity_eq_zero_of_le hlam hW (by simp [h1.le]) (by rwa [norm_reflectSecond])
  have hlamL_nn : 0 ≤ lam * (L₀ + W) := by positivity
  set M_q : ℝ := lam * (L₀ + W) * (a + 1)
  have hMq_nn : 0 ≤ M_q := mul_nonneg hlamL_nn (by linarith)
  have hq_bdd : ∀ z : E2, |q z| ≤ M_q := fun z ↦ by
    by_cases hzB : z ∈ B
    · have h0 : q 0 = 0 := hq_pos 0 le_rfl |>.trans (by rw [hf_zero 0 rfl, max_self, mul_zero])
      have h1 := hq_lip_B z hzB 0 h0B
      rw [h0, sub_zero, sub_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hzB) hlamL_nn)
    · rw [mem_closedBall_zero_iff, not_le] at hzB
      rw [hq_out z (by linarith), abs_zero]; exact hMq_nn
  set K_q : ℝ := lam * (L₀ + W) + M_q
  have hq_lip : ∀ x y : E2, |q x - q y| ≤ K_q * dist x y := fun x y ↦ by
    rw [dist_eq_norm]
    by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B
    · exact (hq_lip_B x hxB y hyB).trans
        (mul_le_mul_of_nonneg_right (by dsimp [K_q]; linarith) (norm_nonneg _))
    · rw [mem_closedBall_zero_iff, not_le] at hyB; rw [hq_out y (by linarith), sub_zero]
      rcases le_or_gt a ‖x‖ with hxa | hxa
      · rw [hq_out x hxa, abs_zero]; positivity
      · have hxy1 : 1 ≤ ‖x - y‖ := by
          have htri := norm_sub_norm_le y x; rw [norm_sub_rev] at htri; linarith
        exact (hq_bdd x).trans ((le_mul_of_one_le_right hMq_nn hxy1).trans
          (mul_le_mul_of_nonneg_right (by dsimp [K_q]; linarith) (norm_nonneg _)))
    · rw [mem_closedBall_zero_iff, not_le] at hxB; rw [hq_out x (by linarith), zero_sub, abs_neg]
      rcases le_or_gt a ‖y‖ with hya | hya
      · rw [hq_out y hya, abs_zero]; positivity
      · have hxy1 : 1 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
        exact (hq_bdd y).trans ((le_mul_of_one_le_right hMq_nn hxy1).trans
          (mul_le_mul_of_nonneg_right (by dsimp [K_q]; linarith) (norm_nonneg _)))
    · rw [mem_closedBall_zero_iff, not_le] at hxB hyB
      rw [hq_out x (by linarith), hq_out y (by linarith), sub_self, abs_zero]; positivity
  have hq_hold : HolderWith (2 * M_q + K_q).toNNReal α q :=
    holderWith_of_bdd_lipschitz hMq_nn (by dsimp [K_q]; positivity) hq_bdd hq_lip hα1.le
  let qH : TauCeti.HolderSpace α E2 ℝ :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup q (hq_hold.continuous hα) M_q
        fun x ↦ by simpa only [Real.norm_eq_abs] using hq_bdd x)
      (by rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]; exact hq_hold.memHolder)
  have hqH_apply : ∀ x : E2, qH x = q x := fun x ↦ by
    rw [TauCeti.HolderSpace.ofBoundedContinuousFunction_apply,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  let u := TauCeti.PDE.wholeSpaceResolventL hα hα1 (-qH)
  have hΔΨ_odd : ∀ x : E2, Δ Ψ (reflectSecond x) = -Δ Ψ x := fun x ↦ by
    have hcomp := congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right reflectSecond Ψ) x
    rw [show Ψ ∘ reflectSecond = -Ψ from funext hΨ_odd, laplacian_neg, Pi.neg_apply,
      Function.comp_apply] at hcomp
    exact hcomp.symm
  have hΨ_pde_all : ∀ x : E2, Δ Ψ x - Ψ x = -q x := fun x ↦ by
    rcases lt_trichotomy 0 (x 1) with hx | hx | hx
    · have hp := neg_laplacian_add_lambStreamFun_eq_lambVorticity hlam hW hx
      dsimp only [q, Ψ] at hp ⊢; rw [oddExtendSecond_of_pos _ hx]; linarith
    · have href : reflectSecond x = x := by ext i; fin_cases i <;> simp [← hx]
      have hΔ0 : Δ Ψ x = 0 := by linarith [href ▸ hΔΨ_odd x]
      rw [hΔ0]; dsimp only [q, Ψ]
      rw [lambStreamFun_boundary_eq_zero lam W hx.symm, oddExtendSecond_of_zero _ hx.symm]; ring
    · have hp := neg_laplacian_add_lambStreamFun_eq_lambVorticity hlam hW
        (show 0 < (reflectSecond x) 1 by simp [hx])
      change -Δ Ψ (reflectSecond x) + Ψ (reflectSecond x) = lambVorticity lam W (reflectSecond x)
        at hp
      rw [hΔΨ_odd x, hΨ_odd x] at hp; dsimp only [q]; rw [oddExtendSecond_of_neg _ hx]; linarith
  obtain ⟨C_Ψ, hCΨ_pos, hΨ_exp⟩ := exists_abs_lambStreamFun_le_exp hlam hW
  have hbdd_diff : Bornology.IsBounded (range ((u : E2 → ℝ) - Ψ)) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨‖u‖ + C_Ψ, ?_⟩; rintro _ ⟨y, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Pi.sub_apply]
    have hΨ_le : ‖Ψ y‖ ≤ C_Ψ := (Real.norm_eq_abs _).trans_le ((hΨ_exp y).trans
      (mul_le_of_le_one_right hCΨ_pos.le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg y)))))
    exact (norm_sub_le _ _).trans (add_le_add (u.norm_apply_le y) hΨ_le)
  have hu_eq_Ψ : (u : E2 → ℝ) = Ψ :=
    eq_of_laplacian_sub_eq_of_bdd u.contDiff hΨ_c2 hbdd_diff fun x ↦ by
      have hp := TauCeti.PDE.laplacian_sub_wholeSpaceResolventL hα hα1 (-qH) x
      rw [TauCeti.HolderSpace.neg_apply, hqH_apply] at hp; exact hp.trans (hΨ_pde_all x).symm
  exact ⟨u, fun x ↦ congrFun hu_eq_Ψ x⟩

/-- **Intended-domain regularity check**: for every `1 < lam`, `0 < W`, and `0 < α < 1`,
`lambStreamFun lam W` inhabits `IsHalfPlaneBUC2Holder α`. -/
theorem isHalfPlaneBUC2Holder_lambStreamFun {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    IsHalfPlaneBUC2Holder α (lambStreamFun lam W) := by
  obtain ⟨u, hu⟩ := exists_ckHolderSpace_eq_lambStreamFun hlam hW hα hα1
  rw [show lambStreamFun lam W = (u : E2 → ℝ) from funext fun x ↦ (hu x).symm]
  exact isHalfPlaneBUC2Holder_of_ckHolderSpace hα hα1 u

end Papers.arxiv_2206_02174

end
