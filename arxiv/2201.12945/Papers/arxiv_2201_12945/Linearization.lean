/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Lu, Manuel Pinto, Y-H Xia, "Higher
   regularity of homeomorphisms in the Hartman-Grobman theorem and a conjecture on its
   sharpness", arXiv:2201.12945, https://arxiv.org/abs/2201.12945. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12945.Defs

import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Global and Local Nonautonomous Hartman–Grobman Linearization

Formalization of the existence, boundedness, cocycle invariance, mutual invertibility, and global
and local topological conjugacy theorems for nonautonomous perturbations of linear systems with
uniform exponential dichotomy on `EuclideanSpace ℝ (Fin n)` from Section 2.1 and Section 3.1 of
Weijie Lu, Manuel Pinto, and Y-H Xia, *"Higher regularity of homeomorphisms in the Hartman-Grobman
theorem and a conjecture on its sharpness"* (`arXiv:2201.12945`).

## Main declarations

* `Papers.arxiv_2201_12945.lemma_3_2`: differentiation, uniform norm bound `K * M_μ`, and
  bounded uniqueness for the forward Green displacement `dispH` (Lemma 3.1).
* `Papers.arxiv_2201_12945.lemma_3_3`: Banach contraction fixed-point existence,
  differentiation, uniform norm bound `K * M_μ`, and bounded uniqueness for the inverse Green
  displacement `dispG` (Lemma 3.2).
* `Papers.arxiv_2201_12945.lemma_3_4`: triviality of globally bounded solutions to the
  difference equation along a nonlinear trajectory (Lemma 3.3).
* `Papers.arxiv_2201_12945.dispH_cocycle`, `Papers.arxiv_2201_12945.lemma_3_5`,
  `Papers.arxiv_2201_12945.dispG_cocycle`, `Papers.arxiv_2201_12945.lemma_3_6`: cocycle
  invariance of `dispH` and `dispG` and trajectory intertwining for `conjH` and `conjG`
  (Lemmas 3.4 and 3.5).
* `Papers.arxiv_2201_12945.lemma_3_7`, `Papers.arxiv_2201_12945.lemma_3_8`: pointwise mutual
  invertibility `conjH t (conjG t y) = y` and `conjG t (conjH t x) = x` (Lemmas 3.6 and 3.7).
* `Papers.arxiv_2201_12945.theorem_2_1`: global nonautonomous topological conjugacy and uniform
  displacement bounds `K * M_μ` (Theorem 2.5).
* `Papers.arxiv_2201_12945.theorem_local`: local nonautonomous topological conjugacy on
  `Metric.closedBall 0 ε` via radial closed-ball extension (Theorem 2.7).
* `Papers.arxiv_2201_12945.corollary_2_6_global`,
  `Papers.arxiv_2201_12945.corollary_2_6_local`: global and local linearization under Coppel's
  unit-interval integral bounds (Corollary 2.10).

## Source correspondence

* Source: `main.tex` (`arXiv:2201.12945v1`).
* Lemma 3.1: `lemma_3_2`.
* Lemma 3.2: `lemma_3_3`.
* Lemma 3.3: `lemma_3_4`.
* Lemma 3.4: `dispH_cocycle`, `lemma_3_5`.
* Lemma 3.5: `dispG_cocycle`, `lemma_3_6`.
* Lemma 3.6: `lemma_3_7`.
* Lemma 3.7: `lemma_3_8`.
* Theorem 2.5: `theorem_2_1`.
* Theorem 2.7: `theorem_local`.
* Corollary 2.10 (Lemma 2.9 application): `corollary_2_6_global`, `corollary_2_6_local`.
-/

public section

noncomputable section

open Filter MeasureTheory Set BoundedContinuousFunction
open scoped Topology

namespace Papers.arxiv_2201_12945

section Helpers

private lemma isGlobalPerturbation_theta_nonneg {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ) : 0 ≤ θ :=
  (ODE.expKernelOp_nonneg (Eventually.of_forall hP.2.2.2.2.1) 0).trans
    (hP.2.2.2.2.2.2.2.2.2.2.1 0)

private lemma isGlobalPerturbation_K_mul_theta_lt_one {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ) : K * θ < 1 := by
  have hK : 0 < K := hP.2.1.K_pos
  calc K * θ < K * K⁻¹ := mul_lt_mul_of_pos_left hP.2.2.2.2.2.2.2.2.2.2.2 hK
    _ = 1 := mul_inv_cancel₀ hK.ne'

private lemma continuous_solX_time {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun s ↦ solX A f r s τ ξ) := by
  simpa only [solX_def] using
    ODE.continuous_nonautSemilinearSol hP.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1
      hP.2.2.2.2.2.2.1 τ ξ

private lemma continuous_solY_time {n : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : Continuous A) (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun s ↦ solY A s τ ξ) := by
  simpa only [solY_def] using
    continuous_iff_continuousAt.mpr fun t ↦
      (TauCeti.hasDerivAt_linearPropagator_apply hA τ ξ t).continuousAt

private def mkBcfOfNormBound {n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin n)) (hg : Continuous g)
    (C : ℝ) (hC : ∀ t : ℝ, ‖g t‖ ≤ C) : ℝ →ᵇ EuclideanSpace ℝ (Fin n) where
  toContinuousMap := ⟨g, hg⟩
  map_bounded' := ⟨C + C, fun x y ↦
    (dist_le_norm_add_norm (g x) (g y)).trans (add_le_add (hC x) (hC y))⟩

private def greenFixedOp {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (Z : ℝ →ᵇ EuclideanSpace ℝ (Fin n)) :
    ℝ →ᵇ EuclideanSpace ℝ (Fin n) :=
  mkBcfOfNormBound
    (fun t ↦ ODE.nonautGreenOp A P (fun s ↦ f s (solY A s τ ξ + Z s)) t)
    (by
      have hφ_cont : Continuous (fun s ↦ f s (solY A s τ ξ + Z s)) :=
        hP.2.2.1.comp (continuous_id.prodMk ((continuous_solY_time hP.1 τ ξ).add Z.continuous))
      have hμ_int₀ : ∀ t : ℝ,
          Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + 0 * |s|) * μ s) := fun t ↦ by
        simpa using hP.2.2.2.2.2.2.2.2.1 t
      exact continuous_iff_continuousAt.mpr fun t ↦
        (ODE.hasDerivAt_nonautGreenOp hP.1 hP.2.1.toNonuniform hφ_cont
          (fun s ↦ hP.2.2.2.2.2.2.2.1 s _) hμ_int₀ t).continuousAt)
    (K * M_μ)
    (fun t ↦ by
      have hφ_cont : Continuous (fun s ↦ f s (solY A s τ ξ + Z s)) :=
        hP.2.2.1.comp (continuous_id.prodMk ((continuous_solY_time hP.1 τ ξ).add Z.continuous))
      have hμ_int₀ : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + 0 * |s|) * μ s) := by
        simpa using hP.2.2.2.2.2.2.2.2.1 t
      calc ‖ODE.nonautGreenOp A P (fun s ↦ f s (solY A s τ ξ + Z s)) t‖
          ≤ K * ∫ s : ℝ, Real.exp (-α * |t - s| + 0 * |s|) * μ s :=
            ODE.norm_nonautGreenOp_le hP.1 hP.2.1.toNonuniform hφ_cont
              (fun s ↦ hP.2.2.2.2.2.2.2.1 s _) hμ_int₀
        _ = K * ODE.expKernelOp α μ t := by simp [ODE.expKernelOp_def]
        _ ≤ K * M_μ :=
            mul_le_mul_of_nonneg_left (hP.2.2.2.2.2.2.2.2.2.1 t) hP.2.1.K_pos.le)

private lemma contractingWith_greenFixedOp {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s))
    (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ContractingWith (Real.toNNReal (K * θ)) (greenFixedOp hP τ ξ) := by
  have hK : 0 < K := hP.2.1.K_pos
  have hθ : 0 ≤ θ := isGlobalPerturbation_theta_nonneg hP
  have hKθ_nonneg : 0 ≤ K * θ := mul_nonneg hK.le hθ
  refine ⟨Real.toNNReal_lt_one.mpr (isGlobalPerturbation_K_mul_theta_lt_one hP), ?_⟩
  intro Z₁ Z₂
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.coe_toNNReal (K * θ) hKθ_nonneg]
  refine (BoundedContinuousFunction.dist_le (mul_nonneg hKθ_nonneg dist_nonneg)).mpr fun t ↦ ?_
  change dist (ODE.nonautGreenOp A P (fun s ↦ f s (solY A s τ ξ + Z₁ s)) t)
    (ODE.nonautGreenOp A P (fun s ↦ f s (solY A s τ ξ + Z₂ s)) t) ≤ K * θ * dist Z₁ Z₂
  rw [dist_eq_norm]
  let φ₁ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ f s (solY A s τ ξ + Z₁ s)
  let φ₂ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ f s (solY A s τ ξ + Z₂ s)
  have hφ₁_cont : Continuous φ₁ :=
    hP.2.2.1.comp (continuous_id.prodMk ((continuous_solY_time hP.1 τ ξ).add Z₁.continuous))
  have hφ₂_cont : Continuous φ₂ :=
    hP.2.2.1.comp (continuous_id.prodMk ((continuous_solY_time hP.1 τ ξ).add Z₂.continuous))
  have hμ_int₀ : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + 0 * |s|) * μ s) := by
    simpa using hP.2.2.2.2.2.2.2.2.1 t
  have hint₁ := ODE.integrable_nonautGreenKernel_apply hP.1 hP.2.1.toNonuniform hφ₁_cont
    (fun s ↦ hP.2.2.2.2.2.2.2.1 s _) t hμ_int₀
  have hint₂ := ODE.integrable_nonautGreenKernel_apply hP.1 hP.2.1.toNonuniform hφ₂_cont
    (fun s ↦ hP.2.2.2.2.2.2.2.1 s _) t hμ_int₀
  rw [← ODE.nonautGreenOp_sub hint₁ hint₂]
  have hdiff_le : ∀ s : ℝ, ‖(φ₁ - φ₂) s‖ ≤ r s * dist Z₁ Z₂ := fun s ↦ by
    dsimp only [Pi.sub_apply, φ₁, φ₂]
    calc ‖f s (solY A s τ ξ + Z₁ s) - f s (solY A s τ ξ + Z₂ s)‖
        ≤ r s * ‖(solY A s τ ξ + Z₁ s) - (solY A s τ ξ + Z₂ s)‖ :=
          hP.2.2.2.2.2.2.1 s _ _
      _ = r s * dist (Z₁ s) (Z₂ s) := by rw [add_sub_add_left_eq_sub, dist_eq_norm]
      _ ≤ r s * dist Z₁ Z₂ :=
          mul_le_mul_of_nonneg_left (dist_coe_le_dist s) (hP.2.2.2.2.1 s)
  have hw_int :
      Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + 0 * |s|) * (r s * dist Z₁ Z₂)) := by
    have hrew : (fun s : ℝ ↦ Real.exp (-α * |t - s| + 0 * |s|) * (r s * dist Z₁ Z₂)) =
        fun s : ℝ ↦ (Real.exp (-α * |t - s|) * r s) * dist Z₁ Z₂ := by
      ext s; simp [mul_assoc]
    rw [hrew]
    exact (hr_int t).mul_const _
  calc ‖ODE.nonautGreenOp A P (φ₁ - φ₂) t‖
      ≤ K * ∫ s : ℝ, Real.exp (-α * |t - s| + 0 * |s|) * (r s * dist Z₁ Z₂) :=
        ODE.norm_nonautGreenOp_le hP.1 hP.2.1.toNonuniform (hφ₁_cont.sub hφ₂_cont) hdiff_le hw_int
    _ = K * (ODE.expKernelOp α r t * dist Z₁ Z₂) := by
        simp [ODE.expKernelOp_def, ← mul_assoc, integral_mul_const]
    _ ≤ K * (θ * dist Z₁ Z₂) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hP.2.2.2.2.2.2.2.2.2.2.1 t) dist_nonneg) hK.le
    _ = K * θ * dist Z₁ Z₂ := by ring

private lemma semilinear_local_eqOn_Icc {n : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r : ℝ → ℝ}
    (hA : Continuous A) (hf : Continuous (Function.uncurry f))
    (hr_loc : LocallyIntegrable r volume) (hr₀ : ∀ s : ℝ, 0 ≤ r s)
    (hf_lip : ∀ s : ℝ, ∀ x y : EuclideanSpace ℝ (Fin n), ‖f s x - f s y‖ ≤ r s * ‖x - y‖)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    {x y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_init : x t₀ = y t₀)
    (hx_deriv : ∀ t ∈ Icc a b, HasDerivAt x (A t (x t) + f t (x t)) t)
    (hy_deriv : ∀ t ∈ Icc a b, HasDerivAt y (A t (y t) + f t (y t)) t) :
    EqOn x y (Icc a b) := by
  let d : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x t - y t
  let g : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ (A t (x t) + f t (x t)) - (A t (y t) + f t (y t))
  let k : ℝ → ℝ := fun t ↦ ‖A t‖ + r t
  have hx_cont : ContinuousOn x (Icc a b) := fun t ht ↦
    (hx_deriv t ht).continuousAt.continuousWithinAt
  have hy_cont : ContinuousOn y (Icc a b) := fun t ht ↦
    (hy_deriv t ht).continuousAt.continuousWithinAt
  have hd_cont : ContinuousOn (fun t ↦ ‖d t‖) (Icc a b) := (hx_cont.sub hy_cont).norm
  have hg_cont : ContinuousOn g (Icc a b) := by
    have hAx : ContinuousOn (fun t ↦ A t (x t)) (Icc a b) := hA.continuousOn.clm_apply hx_cont
    have hAy : ContinuousOn (fun t ↦ A t (y t)) (Icc a b) := hA.continuousOn.clm_apply hy_cont
    have hfx : ContinuousOn (fun t ↦ f t (x t)) (Icc a b) :=
      hf.comp_continuousOn (continuousOn_id.prodMk hx_cont)
    have hfy : ContinuousOn (fun t ↦ f t (y t)) (Icc a b) :=
      hf.comp_continuousOn (continuousOn_id.prodMk hy_cont)
    exact (hAx.add hfx).sub (hAy.add hfy)
  have hg_int : IntegrableOn g (Icc a b) := hg_cont.integrableOn_Icc
  have hk_int : IntegrableOn k (Icc a b) :=
    (hA.norm.continuousOn.integrableOn_Icc).add (hr_loc.integrableOn_isCompact isCompact_Icc)
  have hk₀ : ∀ s : ℝ, 0 ≤ k s := fun s ↦ add_nonneg (norm_nonneg _) (hr₀ s)
  have hg_bound : ∀ s : ℝ, ‖g s‖ ≤ k s * ‖d s‖ := fun s ↦ by
    dsimp only [g, d, k]
    calc ‖(A s (x s) + f s (x s)) - (A s (y s) + f s (y s))‖
        = ‖A s (x s - y s) + (f s (x s) - f s (y s))‖ := by
          rw [map_sub]; congr 1; abel
      _ ≤ ‖A s (x s - y s)‖ + ‖f s (x s) - f s (y s)‖ := norm_add_le _ _
      _ ≤ ‖A s‖ * ‖x s - y s‖ + r s * ‖x s - y s‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (hf_lip s (x s) (y s))
      _ = (‖A s‖ + r s) * ‖x s - y s‖ := by ring
  have hd_t₀ : d t₀ = 0 := sub_eq_zero.mpr hx_init
  have hkd_int : IntegrableOn (fun s ↦ k s * ‖d s‖) (Icc a b) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
    refine (hk_int.mul_const (max M 0)).mono'
      (hk_int.aestronglyMeasurable.mul (hd_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (hk₀ s) (norm_nonneg _))]
    have hsM : ‖d s‖ ≤ M := by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hM s hs
    exact mul_le_mul_of_nonneg_left (hsM.trans (le_max_left M 0)) (hk₀ s)
  have hright : ∀ t ∈ Icc t₀ b, ‖d t‖ ≤ 0 := by
    have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (hd_cont.mono (Icc_subset_Icc_left ht₀.1))
      (hk_int.mono_set (Icc_subset_Icc_left ht₀.1))
      (Eventually.of_forall hk₀)
      (fun t ht ↦ by
        have hsub : Icc t₀ t ⊆ Icc a b := Icc_subset_Icc ht₀.1 ht.2
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ (hx_deriv s (hsub (uIcc_of_le ht.1 ▸ hs))).sub
            (hy_deriv s (hsub (uIcc_of_le ht.1 ▸ hs))))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hg_int.mono_set hsub))
        have hdt : d t = ∫ s in t₀..t, g s := by
          have h1 : d t - d t₀ = ∫ s in t₀..t, g s := hftc.symm
          rw [hd_t₀, sub_zero] at h1
          exact h1
        rw [hdt, zero_add]
        exact intervalIntegral.norm_integral_le_of_norm_le ht.1
          (Eventually.of_forall fun s _ ↦ hg_bound s)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hkd_int.mono_set hsub)))
    intro t ht
    simpa only [zero_mul] using hgron t ht
  have hleft : ∀ t ∈ Icc a t₀, ‖d t‖ ≤ 0 := by
    have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right
      (hd_cont.mono (Icc_subset_Icc_right ht₀.2))
      (hk_int.mono_set (Icc_subset_Icc_right ht₀.2))
      (Eventually.of_forall hk₀)
      (fun t ht ↦ by
        have hsub : Icc t t₀ ⊆ Icc a b := Icc_subset_Icc ht.1 ht₀.2
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ (hx_deriv s (hsub (uIcc_of_le ht.2 ▸ hs))).sub
            (hy_deriv s (hsub (uIcc_of_le ht.2 ▸ hs))))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr (hg_int.mono_set hsub))
        have hdt : d t = -(∫ s in t..t₀, g s) := by
          have h1 : d t₀ - d t = ∫ s in t..t₀, g s := hftc.symm
          rw [hd_t₀, zero_sub, neg_eq_iff_eq_neg] at h1
          exact h1
        rw [hdt, norm_neg, zero_add]
        exact intervalIntegral.norm_integral_le_of_norm_le ht.2
          (Eventually.of_forall fun s _ ↦ hg_bound s)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr (hkd_int.mono_set hsub)))
    intro t ht
    simpa only [zero_mul] using hgron t ht
  intro t ht
  have hle0 : ‖d t‖ ≤ 0 := by
    rcases le_total t₀ t with h | h
    · exact hright t ⟨h, ht.2⟩
    · exact hleft t ⟨ht.1, h⟩
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)

end Helpers

section LinearizationLemmas

/-- **Forward Green displacement** (Lemma 3.1): for each `(τ, ξ)`,
`t ↦ dispH A P f r t τ ξ` solves `Z' = A(t) Z - f(t, X(t, τ, ξ))`, satisfies
`‖dispH A P f r t τ ξ‖ ≤ K * M_μ`, and is the unique globally bounded differentiable solution. -/
theorem lemma_3_2 {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    (∀ t : ℝ, HasDerivAt (fun s ↦ dispH A P f r s τ ξ)
      (A t (dispH A P f r t τ ξ) - f t (solX A f r t τ ξ)) t) ∧
    (∀ t : ℝ, ‖dispH A P f r t τ ξ‖ ≤ K * M_μ) ∧
    (∀ Z : ℝ → EuclideanSpace ℝ (Fin n),
      (∀ t : ℝ, HasDerivAt Z (A t (Z t) - f t (solX A f r t τ ξ)) t) →
      (∃ B : ℝ, ∀ t : ℝ, ‖Z t‖ ≤ B) →
      ∀ t : ℝ, Z t = dispH A P f r t τ ξ) := by
  let φ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ -f s (solX A f r s τ ξ)
  have hφ_cont : Continuous φ :=
    (hP.2.2.1.comp (continuous_id.prodMk (continuous_solX_time hP τ ξ))).neg
  have hφ_le : ∀ s : ℝ, ‖φ s‖ ≤ μ s := fun s ↦ by
    dsimp only [φ]
    rw [norm_neg]
    exact hP.2.2.2.2.2.2.2.1 s _
  have hμ_int₀ : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + 0 * |s|) * μ s) :=
    fun t ↦ by simpa using hP.2.2.2.2.2.2.2.2.1 t
  have hdisp_pt : ∀ s : ℝ, dispH A P f r s τ ξ = ODE.nonautGreenOp A P φ s := fun s ↦ by
    rw [dispH_def, ← ODE.nonautGreenOp_neg]
    rfl
  have hdisp_eq : (fun s ↦ dispH A P f r s τ ξ) = ODE.nonautGreenOp A P φ := funext hdisp_pt
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun Z hZ hZ_bdd t ↦ ?_⟩
  · rw [hdisp_eq]
    have hd :=
      ODE.hasDerivAt_nonautGreenOp hP.1 hP.2.1.toNonuniform hφ_cont hφ_le hμ_int₀ t
    refine hd.congr_deriv ?_
    rw [hdisp_pt t]
    dsimp only [φ]
    rw [sub_eq_add_neg]
  · rw [hdisp_pt t]
    calc ‖ODE.nonautGreenOp A P φ t‖
        ≤ K * ∫ s : ℝ, Real.exp (-α * |t - s| + 0 * |s|) * μ s :=
          ODE.norm_nonautGreenOp_le hP.1 hP.2.1.toNonuniform hφ_cont hφ_le (hμ_int₀ t)
      _ = K * ODE.expKernelOp α μ t := by simp [ODE.expKernelOp_def]
      _ ≤ K * M_μ :=
          mul_le_mul_of_nonneg_left (hP.2.2.2.2.2.2.2.2.2.1 t) hP.2.1.K_pos.le
  · have hZ' : ∀ s : ℝ, HasDerivAt Z (A s (Z s) + φ s) s := fun s ↦ by
      simpa only [φ, sub_eq_add_neg] using hZ s
    have hMμ_bdd : ∀ s : ℝ, (∫ u : ℝ, Real.exp (-α * |s - u| + 0 * |u|) * μ u) ≤ M_μ :=
      fun s ↦ by simpa [ODE.expKernelOp_def] using hP.2.2.2.2.2.2.2.2.2.1 s
    rw [hdisp_pt t]
    exact ODE.eq_nonautGreenOp_of_hasDerivAt_of_bdd hP.1 hP.2.1.toNonuniform hφ_cont hφ_le
      hμ_int₀ hMμ_bdd hZ' hZ_bdd t

/-- **Inverse Green displacement** (Lemma 3.2): for each `(τ, ξ)`,
`t ↦ dispG A P f t τ ξ` is a bounded fixed point of the Green contraction, solves
`Z' = A(t) Z + f(t, Y(t, τ, ξ) + Z)`, satisfies `‖dispG A P f t τ ξ‖ ≤ K * M_μ`, and is the
unique globally bounded differentiable solution. -/
theorem lemma_3_3 {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s))
    (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    IsGreenFixedPoint A P f τ ξ (fun t ↦ dispG A P f t τ ξ) ∧
    (∀ t : ℝ, HasDerivAt (fun s ↦ dispG A P f s τ ξ)
      (A t (dispG A P f t τ ξ) + f t (solY A t τ ξ + dispG A P f t τ ξ)) t) ∧
    (∀ t : ℝ, ‖dispG A P f t τ ξ‖ ≤ K * M_μ) ∧
    (∀ Z : ℝ → EuclideanSpace ℝ (Fin n),
      (∀ t : ℝ, HasDerivAt Z (A t (Z t) + f t (solY A t τ ξ + Z t)) t) →
      (∃ B : ℝ, ∀ t : ℝ, ‖Z t‖ ≤ B) →
      ∀ t : ℝ, Z t = dispG A P f t τ ξ) := by
  classical
  have hcontr := contractingWith_greenFixedOp hP hr_int τ ξ
  let Z₀ : ℝ →ᵇ EuclideanSpace ℝ (Fin n) := hcontr.fixedPoint (greenFixedOp hP τ ξ)
  have hZ₀_fp : greenFixedOp hP τ ξ Z₀ = Z₀ := hcontr.fixedPoint_isFixedPt
  have hex : ∃ Z : ℝ → EuclideanSpace ℝ (Fin n), IsGreenFixedPoint A P f τ ξ Z := by
    refine ⟨Z₀, Z₀.continuous, ⟨‖Z₀‖, fun t ↦ Z₀.norm_coe_le_norm t⟩, fun t ↦ ?_⟩
    exact (DFunLike.congr_fun hZ₀_fp t).symm
  have hdisp_pt : ∀ t : ℝ, dispG A P f t τ ξ = hex.choose t := fun t ↦ by
    rw [dispG_def, dite_eq_left hex]
  have hdisp_eq : (fun t ↦ dispG A P f t τ ξ) = hex.choose := funext hdisp_pt
  obtain ⟨hZ_cont, _, hZ_fp⟩ := hex.choose_spec
  have hφ_cont : Continuous (fun s ↦ f s (solY A s τ ξ + hex.choose s)) :=
    hP.2.2.1.comp (continuous_id.prodMk ((continuous_solY_time hP.1 τ ξ).add hZ_cont))
  have hμ_int₀ : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + 0 * |s|) * μ s) :=
    fun t ↦ by simpa using hP.2.2.2.2.2.2.2.2.1 t
  refine ⟨?_, fun t ↦ ?_, fun t ↦ ?_, fun Z hZ hZ_bdd t ↦ ?_⟩
  · rw [hdisp_eq]
    exact hex.choose_spec
  · rw [hdisp_eq]
    have hfun : hex.choose =
        ODE.nonautGreenOp A P (fun s ↦ f s (solY A s τ ξ + hex.choose s)) :=
      funext hZ_fp
    rw [hfun, hdisp_pt t]
    have hd := ODE.hasDerivAt_nonautGreenOp hP.1 hP.2.1.toNonuniform hφ_cont
      (fun s ↦ hP.2.2.2.2.2.2.2.1 s _) hμ_int₀ t
    refine hd.congr_deriv ?_
    rw [← hZ_fp t]
  · rw [hdisp_pt t, hZ_fp t]
    calc ‖ODE.nonautGreenOp A P (fun s ↦ f s (solY A s τ ξ + hex.choose s)) t‖
        ≤ K * ∫ s : ℝ, Real.exp (-α * |t - s| + 0 * |s|) * μ s :=
          ODE.norm_nonautGreenOp_le hP.1 hP.2.1.toNonuniform hφ_cont
            (fun s ↦ hP.2.2.2.2.2.2.2.1 s _) (hμ_int₀ t)
      _ = K * ODE.expKernelOp α μ t := by simp [ODE.expKernelOp_def]
      _ ≤ K * M_μ :=
          mul_le_mul_of_nonneg_left (hP.2.2.2.2.2.2.2.2.2.1 t) hP.2.1.K_pos.le
  · obtain ⟨B, hB⟩ := hZ_bdd
    have hZ_c : Continuous Z := continuous_iff_continuousAt.mpr fun s ↦ (hZ s).continuousAt
    have hφZ_cont : Continuous (fun s ↦ f s (solY A s τ ξ + Z s)) :=
      hP.2.2.1.comp (continuous_id.prodMk ((continuous_solY_time hP.1 τ ξ).add hZ_c))
    have hMμ_bdd : ∀ s : ℝ, (∫ u : ℝ, Real.exp (-α * |s - u| + 0 * |u|) * μ u) ≤ M_μ :=
      fun s ↦ by simpa [ODE.expKernelOp_def] using hP.2.2.2.2.2.2.2.2.2.1 s
    have hZ_green : ∀ s : ℝ,
        Z s = ODE.nonautGreenOp A P (fun u ↦ f u (solY A u τ ξ + Z u)) s :=
      ODE.eq_nonautGreenOp_of_hasDerivAt_of_bdd hP.1 hP.2.1.toNonuniform hφZ_cont
        (fun s ↦ hP.2.2.2.2.2.2.2.1 s _) hμ_int₀ hMμ_bdd hZ ⟨B, hB⟩
    let Z_bcf : ℝ →ᵇ EuclideanSpace ℝ (Fin n) := mkBcfOfNormBound Z hZ_c B hB
    have hZ_bcf_fp : Function.IsFixedPt (greenFixedOp hP τ ξ) Z_bcf :=
      BoundedContinuousFunction.ext fun s ↦ (hZ_green s).symm
    have hZ_eq_Z₀ : Z_bcf = Z₀ := hcontr.fixedPoint_unique hZ_bcf_fp
    let Zc_bcf : ℝ →ᵇ EuclideanSpace ℝ (Fin n) :=
      mkBcfOfNormBound hex.choose hZ_cont (K * M_μ) (fun s ↦ by
        rw [hZ_fp s]
        calc ‖ODE.nonautGreenOp A P (fun u ↦ f u (solY A u τ ξ + hex.choose u)) s‖
            ≤ K * ∫ u : ℝ, Real.exp (-α * |s - u| + 0 * |u|) * μ u :=
              ODE.norm_nonautGreenOp_le hP.1 hP.2.1.toNonuniform hφ_cont
                (fun u ↦ hP.2.2.2.2.2.2.2.1 u _) (hμ_int₀ s)
          _ = K * ODE.expKernelOp α μ s := by simp [ODE.expKernelOp_def]
          _ ≤ K * M_μ :=
              mul_le_mul_of_nonneg_left (hP.2.2.2.2.2.2.2.2.2.1 s) hP.2.1.K_pos.le)
    have hZc_bcf_fp : Function.IsFixedPt (greenFixedOp hP τ ξ) Zc_bcf :=
      BoundedContinuousFunction.ext fun s ↦ (hZ_fp s).symm
    have hZc_eq_Z₀ : Zc_bcf = Z₀ := hcontr.fixedPoint_unique hZc_bcf_fp
    have hboth := hZ_eq_Z₀.trans hZc_eq_Z₀.symm
    rw [hdisp_pt t]
    exact DFunLike.congr_fun hboth t

/-- **Uniqueness of trivial bounded difference** (Lemma 3.3): for any
global solution `x` of `x' = A(t) x + f(t, x)`, any globally bounded differentiable solution `Z`
of `Z' = A(t) Z + f(t, x(t) + Z) - f(t, x(t))` vanishes identically on `ℝ`. -/
theorem lemma_3_4 {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s))
    {x Z : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ t : ℝ, HasDerivAt x (A t (x t) + f t (x t)) t)
    (hZ : ∀ t : ℝ, HasDerivAt Z (A t (Z t) + f t (x t + Z t) - f t (x t)) t)
    (hZ_bdd : ∃ B : ℝ, ∀ t : ℝ, ‖Z t‖ ≤ B) :
    ∀ t : ℝ, Z t = 0 := by
  obtain ⟨B, hB⟩ := hZ_bdd
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx t).continuousAt
  have hZ_cont : Continuous Z := continuous_iff_continuousAt.mpr fun t ↦ (hZ t).continuousAt
  let φ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ f s (x s + Z s) - f s (x s)
  have hφ_cont : Continuous φ :=
    (hP.2.2.1.comp (continuous_id.prodMk (hx_cont.add hZ_cont))).sub
      (hP.2.2.1.comp (continuous_id.prodMk hx_cont))
  have hφ_le_2μ : ∀ s : ℝ, ‖φ s‖ ≤ 2 * μ s := fun s ↦ by
    dsimp only [φ]
    calc ‖f s (x s + Z s) - f s (x s)‖
        ≤ ‖f s (x s + Z s)‖ + ‖f s (x s)‖ := norm_sub_le _ _
      _ ≤ μ s + μ s := add_le_add (hP.2.2.2.2.2.2.2.1 s _) (hP.2.2.2.2.2.2.2.1 s _)
      _ = 2 * μ s := by ring
  have h2μ_int : ∀ t : ℝ,
      Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + 0 * |s|) * (2 * μ s)) := fun t ↦ by
    have hrew : (fun s : ℝ ↦ Real.exp (-α * |t - s| + 0 * |s|) * (2 * μ s)) =
        fun s : ℝ ↦ 2 * (Real.exp (-α * |t - s|) * μ s) := by
      ext s; simp; ring
    rw [hrew]
    exact (hP.2.2.2.2.2.2.2.2.1 t).const_mul 2
  have h2Mμ_bdd : ∀ t : ℝ,
      (∫ s : ℝ, Real.exp (-α * |t - s| + 0 * |s|) * (2 * μ s)) ≤ 2 * M_μ := fun t ↦ by
    have hrew : (fun s : ℝ ↦ Real.exp (-α * |t - s| + 0 * |s|) * (2 * μ s)) =
        fun s : ℝ ↦ 2 * (Real.exp (-α * |t - s|) * μ s) := by
      ext s; simp; ring
    rw [hrew, integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa [ODE.expKernelOp_def] using hP.2.2.2.2.2.2.2.2.2.1 t) zero_le_two
  have hZ_green : ∀ t : ℝ, Z t = ODE.nonautGreenOp A P φ t :=
    ODE.eq_nonautGreenOp_of_hasDerivAt_of_bdd hP.1 hP.2.1.toNonuniform hφ_cont hφ_le_2μ
      h2μ_int h2Mμ_bdd (fun t ↦ by simpa only [φ, add_sub_assoc] using hZ t) ⟨B, hB⟩
  let Z_bcf : ℝ →ᵇ EuclideanSpace ℝ (Fin n) := mkBcfOfNormBound Z hZ_cont B hB
  have hZ_norm_le : ‖Z_bcf‖ ≤ (K * θ) * ‖Z_bcf‖ := by
    have hK : 0 < K := hP.2.1.K_pos
    have hθ : 0 ≤ θ := isGlobalPerturbation_theta_nonneg hP
    refine (BoundedContinuousFunction.norm_le
      (mul_nonneg (mul_nonneg hK.le hθ) (norm_nonneg Z_bcf))).mpr fun t ↦ ?_
    change ‖Z t‖ ≤ K * θ * ‖Z_bcf‖
    rw [hZ_green t]
    have hφ_le_r : ∀ s : ℝ, ‖φ s‖ ≤ r s * ‖Z_bcf‖ := fun s ↦ by
      dsimp only [φ]
      calc ‖f s (x s + Z s) - f s (x s)‖
          ≤ r s * ‖(x s + Z s) - x s‖ := hP.2.2.2.2.2.2.1 s _ _
        _ = r s * ‖Z_bcf s‖ := by rw [add_sub_cancel_left]; rfl
        _ ≤ r s * ‖Z_bcf‖ :=
            mul_le_mul_of_nonneg_left (Z_bcf.norm_coe_le_norm s) (hP.2.2.2.2.1 s)
    have hrZ_int :
        Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + 0 * |s|) * (r s * ‖Z_bcf‖)) := by
      have hrew : (fun s : ℝ ↦ Real.exp (-α * |t - s| + 0 * |s|) * (r s * ‖Z_bcf‖)) =
          fun s : ℝ ↦ (Real.exp (-α * |t - s|) * r s) * ‖Z_bcf‖ := by
        ext s; simp [mul_assoc]
      rw [hrew]
      exact (hr_int t).mul_const _
    calc ‖ODE.nonautGreenOp A P φ t‖
        ≤ K * ∫ s : ℝ, Real.exp (-α * |t - s| + 0 * |s|) * (r s * ‖Z_bcf‖) :=
          ODE.norm_nonautGreenOp_le hP.1 hP.2.1.toNonuniform hφ_cont hφ_le_r hrZ_int
      _ = K * (ODE.expKernelOp α r t * ‖Z_bcf‖) := by
          simp [ODE.expKernelOp_def, ← mul_assoc, integral_mul_const]
      _ ≤ K * (θ * ‖Z_bcf‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hP.2.2.2.2.2.2.2.2.2.2.1 t) (norm_nonneg Z_bcf)) hK.le
      _ = K * θ * ‖Z_bcf‖ := by ring
  have hZ_norm_zero : ‖Z_bcf‖ = 0 := by
    have hKθ : K * θ < 1 := isGlobalPerturbation_K_mul_theta_lt_one hP
    have hnn : 0 ≤ ‖Z_bcf‖ := norm_nonneg Z_bcf
    nlinarith
  intro t
  have hle : ‖Z t‖ ≤ 0 := by
    have h1 : ‖Z t‖ ≤ ‖Z_bcf‖ := Z_bcf.norm_coe_le_norm t
    linarith
  exact norm_le_zero_iff.mp hle

/-- Cocycle invariance of the forward Green displacement:
`h(t, (t, X(t, t₀, x))) = h(t, (t₀, x))`. -/
theorem dispH_cocycle {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (t t₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    dispH A P f r t t (solX A f r t t₀ x) = dispH A P f r t t₀ x := by
  simp only [dispH_def, solX_def]
  congr 2
  ext s
  rw [ODE.nonautSemilinearSol_comp hP.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1
    hP.2.2.2.2.2.2.1 s t t₀ x]

/-- **Forward trajectory intertwining** (Lemma 3.4): for each `(t₀, x)`,
`t ↦ conjH A P f r t (solX A f r t t₀ x)` is a global solution of `y' = A(t) y`. -/
theorem lemma_3_5 {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (t₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s ↦ conjH A P f r s (solX A f r s t₀ x))
      (A t (conjH A P f r t (solX A f r t t₀ x))) t := by
  have hfun : (fun s ↦ conjH A P f r s (solX A f r s t₀ x)) =
      fun s ↦ solX A f r s t₀ x + dispH A P f r s t₀ x := by
    ext s
    rw [conjH_def, dispH_cocycle hP s t₀ x]
  rw [hfun]
  have hd_X : HasDerivAt (fun s ↦ solX A f r s t₀ x)
      (A t (solX A f r t t₀ x) + f t (solX A f r t t₀ x)) t := by
    simpa only [solX_def] using
      ODE.hasDerivAt_nonautSemilinearSol hP.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1
        hP.2.2.2.2.2.2.1 t₀ x t
  have hd_h := (lemma_3_2 hP t₀ x).1 t
  refine (hd_X.add hd_h).congr_deriv ?_
  rw [conjH_def, dispH_cocycle hP t t₀ x, map_add]
  abel

/-- Cocycle invariance of the inverse Green displacement:
`g(t, (t, Y(t, t₀, y))) = g(t, (t₀, y))`. -/
theorem dispG_cocycle {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s))
    (t t₀ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    dispG A P f t t (solY A t t₀ y) = dispG A P f t t₀ y := by
  obtain ⟨_, hderiv, hbdd, _⟩ := lemma_3_3 hP hr_int t₀ y
  obtain ⟨_, _, _, huniq⟩ := lemma_3_3 hP hr_int t (solY A t t₀ y)
  have hcomp : ∀ s : ℝ, solY A s t (solY A t t₀ y) = solY A s t₀ y := fun s ↦ by
    simp only [solY_def, ← mul_apply_eq_comp,
      TauCeti.linearPropagator_mul_linearPropagator hP.1 s t t₀]
  refine (huniq (fun s ↦ dispG A P f s t₀ y) (fun s ↦ ?_) ⟨K * M_μ, hbdd⟩ t).symm
  rw [hcomp s]
  exact hderiv s

/-- **Backward trajectory intertwining** (Lemma 3.5): for each `(t₀, y)`,
`t ↦ conjG A P f t (solY A t t₀ y)` is a global solution of `x' = A(t) x + f(t, x)`. -/
theorem lemma_3_6 {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s))
    (t₀ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s ↦ conjG A P f s (solY A s t₀ y))
      (A t (conjG A P f t (solY A t t₀ y)) + f t (conjG A P f t (solY A t t₀ y))) t := by
  have hfun : (fun s ↦ conjG A P f s (solY A s t₀ y)) =
      fun s ↦ solY A s t₀ y + dispG A P f s t₀ y := by
    ext s
    rw [conjG_def, dispG_cocycle hP hr_int s t₀ y]
  rw [hfun]
  have hd_Y : HasDerivAt (fun s ↦ solY A s t₀ y) (A t (solY A t t₀ y)) t := by
    simpa only [solY_def] using TauCeti.hasDerivAt_linearPropagator_apply hP.1 t₀ y t
  have hd_g := (lemma_3_3 hP hr_int t₀ y).2.1 t
  refine (hd_Y.add hd_g).congr_deriv ?_
  rw [conjG_def, dispG_cocycle hP hr_int t t₀ y, map_add]
  abel

/-- **Right invertibility of `conjH` and `conjG`** (Lemma 3.6):
`conjH A P f r t (conjG A P f t y) = y` for all `t ∈ ℝ` and `y ∈ EuclideanSpace ℝ (Fin n)`. -/
theorem lemma_3_7 {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    conjH A P f r t (conjG A P f t y) = y := by
  let y_sol : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ solY A s t y
  let x_sol : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ conjG A P f s (y_sol s)
  have hx_sol_eq : ∀ s : ℝ, x_sol s = solX A f r s 0 (x_sol 0) := fun s ↦ by
    simpa only [solX_def] using
      ODE.eq_nonautSemilinearSol_of_hasDerivAt hP.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1
        hP.2.2.2.2.2.2.1 (t₀ := 0) (x₀ := x_sol 0) rfl (lemma_3_6 hP hr_int t y) s
  let J : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ conjH A P f r s (x_sol s) - y_sol s
  have hJ_deriv : ∀ s : ℝ, HasDerivAt J (A s (J s)) s := fun s ↦ by
    have hrew : (fun τ ↦ conjH A P f r τ (x_sol τ)) =
        fun τ ↦ conjH A P f r τ (solX A f r τ 0 (x_sol 0)) :=
      funext fun τ ↦ congrArg (conjH A P f r τ) (hx_sol_eq τ)
    have hd₁ : HasDerivAt (fun τ ↦ conjH A P f r τ (x_sol τ))
        (A s (conjH A P f r s (x_sol s))) s := by
      rw [hrew]
      simpa only [hx_sol_eq s] using lemma_3_5 hP 0 (x_sol 0) s
    have hd₂ : HasDerivAt y_sol (A s (y_sol s)) s := by
      simpa only [y_sol, solY_def] using TauCeti.hasDerivAt_linearPropagator_apply hP.1 t y s
    refine (hd₁.sub hd₂).congr_deriv ?_
    rw [map_sub]
  have hJ_bdd : ∃ M : ℝ, ∀ s : ℝ, ‖J s‖ ≤ M := by
    refine ⟨2 * K * M_μ, fun s ↦ ?_⟩
    dsimp only [J]
    calc ‖conjH A P f r s (x_sol s) - y_sol s‖
        = ‖(conjH A P f r s (x_sol s) - x_sol s) + (x_sol s - y_sol s)‖ := by abel_nf
      _ ≤ ‖conjH A P f r s (x_sol s) - x_sol s‖ + ‖x_sol s - y_sol s‖ := norm_add_le _ _
      _ = ‖dispH A P f r s s (x_sol s)‖ + ‖dispG A P f s s (y_sol s)‖ := by
          dsimp only [x_sol]; rw [conjH_def, conjG_def, add_sub_cancel_left, add_sub_cancel_left]
      _ ≤ K * M_μ + K * M_μ :=
          add_le_add ((lemma_3_2 hP s (x_sol s)).2.1 s) ((lemma_3_3 hP hr_int s (y_sol s)).2.2.1 s)
      _ = 2 * K * M_μ := by ring
  have hJ_t : J t = 0 :=
    ODE.eq_zero_of_hasNonuniformExpDichotomy_of_bdd hP.1 hP.2.1.toNonuniform hJ_deriv hJ_bdd t
  have hy_t : y_sol t = y := by
    simp only [y_sol, solY_def, TauCeti.linearPropagator_self hP.1 t, one_apply_eq_self]
  dsimp only [J, x_sol] at hJ_t
  rw [hy_t, sub_eq_zero] at hJ_t
  exact hJ_t

/-- **Left invertibility of `conjH` and `conjG`** (Lemma 3.7):
`conjG A P f t (conjH A P f r t x) = x` for all `t ∈ ℝ` and `x ∈ EuclideanSpace ℝ (Fin n)`. -/
theorem lemma_3_8 {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    conjG A P f t (conjH A P f r t x) = x := by
  let x_sol : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ solX A f r s t x
  let y_sol : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ conjH A P f r s (x_sol s)
  have hy_sol_eq : ∀ s : ℝ, y_sol s = solY A s 0 (y_sol 0) := fun s ↦ by
    simpa only [solY_def] using TauCeti.eq_linearPropagator_apply hP.1 (lemma_3_5 hP t x) s 0
  let W : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ conjG A P f s (y_sol s) - x_sol s
  have hW_deriv : ∀ s : ℝ, HasDerivAt W (A s (W s) + f s (x_sol s + W s) - f s (x_sol s)) s :=
    fun s ↦ by
      have hrew : (fun τ ↦ conjG A P f τ (y_sol τ)) =
          fun τ ↦ conjG A P f τ (solY A τ 0 (y_sol 0)) :=
        funext fun τ ↦ congrArg (conjG A P f τ) (hy_sol_eq τ)
      have hd₁ : HasDerivAt (fun τ ↦ conjG A P f τ (y_sol τ))
          (A s (conjG A P f s (y_sol s)) + f s (conjG A P f s (y_sol s))) s := by
        rw [hrew]
        simpa only [hy_sol_eq s] using lemma_3_6 hP hr_int 0 (y_sol 0) s
      have hd₂ : HasDerivAt x_sol (A s (x_sol s) + f s (x_sol s)) s := by
        simpa only [x_sol, solX_def] using
          ODE.hasDerivAt_nonautSemilinearSol hP.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1
            hP.2.2.2.2.2.2.1 t x s
      refine (hd₁.sub hd₂).congr_deriv ?_
      have hxW : x_sol s + W s = conjG A P f s (y_sol s) := add_sub_cancel _ _
      rw [hxW]
      dsimp only [W]
      rw [map_sub]
      abel
  have hW_bdd : ∃ M : ℝ, ∀ s : ℝ, ‖W s‖ ≤ M := by
    refine ⟨2 * K * M_μ, fun s ↦ ?_⟩
    dsimp only [W]
    calc ‖conjG A P f s (y_sol s) - x_sol s‖
        = ‖(conjG A P f s (y_sol s) - y_sol s) + (y_sol s - x_sol s)‖ := by abel_nf
      _ ≤ ‖conjG A P f s (y_sol s) - y_sol s‖ + ‖y_sol s - x_sol s‖ := norm_add_le _ _
      _ = ‖dispG A P f s s (y_sol s)‖ + ‖dispH A P f r s s (x_sol s)‖ := by
          dsimp only [y_sol]; rw [conjG_def, conjH_def, add_sub_cancel_left, add_sub_cancel_left]
      _ ≤ K * M_μ + K * M_μ :=
          add_le_add ((lemma_3_3 hP hr_int s (y_sol s)).2.2.1 s) ((lemma_3_2 hP s (x_sol s)).2.1 s)
      _ = 2 * K * M_μ := by ring
  have hW_t : W t = 0 :=
    lemma_3_4 hP hr_int (fun s ↦ by
      simpa only [x_sol, solX_def] using
        ODE.hasDerivAt_nonautSemilinearSol hP.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1
          hP.2.2.2.2.2.2.1 t x s) hW_deriv hW_bdd t
  have hx_t : x_sol t = x := by
    simp only [x_sol, solX_def, ODE.nonautSemilinearSol_init]
  dsimp only [W, y_sol] at hW_t
  rw [hx_t, sub_eq_zero] at hW_t
  exact hW_t

end LinearizationLemmas

section MainLinearizationTheorems

/-- **Global nonautonomous Hartman–Grobman linearization** (Theorem 2.5):
under `IsGlobalPerturbation A P f r μ K α θ M_μ`, `(conjH A P f r, conjG A P f)` is a global
nonautonomous topological conjugacy between `x' = A(t) x + f(t, x)` and `y' = A(t) y`, with
uniform displacement bounds `‖H(t, x) - x‖ ≤ K * M_μ` and `‖G(t, y) - y‖ ≤ K * M_μ`. -/
theorem theorem_2_1 {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s)) :
    isTopConjugate (fun t x ↦ A t x + f t x) (fun t y ↦ A t y) (conjH A P f r) (conjG A P f) ∧
    (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ‖conjH A P f r t x - x‖ ≤ K * M_μ) ∧
    (∀ t : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), ‖conjG A P f t y - y‖ ≤ K * M_μ) := by
  have hH_bdd : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ‖conjH A P f r t x - x‖ ≤ K * M_μ :=
    fun t x ↦ by
      rw [conjH_def, add_sub_cancel_left]
      exact (lemma_3_2 hP t x).2.1 t
  have hG_bdd : ∀ t : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), ‖conjG A P f t y - y‖ ≤ K * M_μ :=
    fun t y ↦ by
      rw [conjG_def, add_sub_cancel_left]
      exact (lemma_3_3 hP hr_int t y).2.2.1 t
  have hH_cont : ∀ t : ℝ, Continuous (conjH A P f r t) := fun t ↦ by
    have hdisp_cont : Continuous (fun x ↦ dispH A P f r t t x) := by
      simp only [dispH_def, ODE.nonautGreenOp_def]
      refine Continuous.neg ?_
      refine continuous_of_dominated
        (bound := fun s ↦ K * Real.exp (-α * |t - s| + 0 * |s|) * μ s)
        (fun x ↦ ?_) (fun x ↦ Eventually.of_forall fun s ↦ ?_) ?_
        (Eventually.of_forall fun s ↦ ?_)
      · have hφ_cont : Continuous (fun s ↦ f s (solX A f r s t x)) :=
          hP.2.2.1.comp (continuous_id.prodMk (continuous_solX_time hP t x))
        have hμ_int₀ : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + 0 * |s|) * μ s) := by
          simpa using hP.2.2.2.2.2.2.2.2.1 t
        exact (ODE.integrable_nonautGreenKernel_apply hP.1 hP.2.1.toNonuniform hφ_cont
          (fun s ↦ hP.2.2.2.2.2.2.2.1 s _) t hμ_int₀).aestronglyMeasurable
      · calc ‖ODE.nonautGreenKernel A P t s (f s (solX A f r s t x))‖
            ≤ ‖ODE.nonautGreenKernel A P t s‖ * ‖f s (solX A f r s t x)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (K * Real.exp (-α * |t - s| + 0 * |s|)) * μ s :=
              mul_le_mul (ODE.norm_nonautGreenKernel_le hP.2.1.toNonuniform t s)
                (hP.2.2.2.2.2.2.2.1 s _) (norm_nonneg _)
                (mul_nonneg hP.2.1.K_pos.le (Real.exp_nonneg _))
          _ = K * Real.exp (-α * |t - s| + 0 * |s|) * μ s := by ring
      · have hrew : (fun s : ℝ ↦ K * Real.exp (-α * |t - s| + 0 * |s|) * μ s) =
            fun s : ℝ ↦ K * (Real.exp (-α * |t - s|) * μ s) := by
          ext s; simp [mul_assoc]
        rw [hrew]
        exact (hP.2.2.2.2.2.2.2.2.1 t).const_mul K
      · have hsolX_cont : Continuous (fun x₀ ↦ solX A f r s t x₀) := by
          let L : NNReal := Real.toNNReal (Real.exp |∫ u in t..s, (‖A u‖ + r u)|)
          have hlip : LipschitzWith L (fun x₀ ↦ solX A f r s t x₀) :=
            LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
              simp only [dist_eq_norm, solX_def, L,
                Real.coe_toNNReal _ (Real.exp_nonneg _), mul_comm]
              exact ODE.norm_nonautSemilinearSol_sub_le hP.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1
                hP.2.2.2.2.2.2.1 s t x₁ x₂
          exact hlip.continuous
        exact (ODE.nonautGreenKernel A P t s).continuous.comp
          ((hP.2.2.1.comp (continuous_const.prodMk continuous_id)).comp hsolX_cont)
    have hfun : conjH A P f r t = fun x ↦ x + dispH A P f r t t x := funext (conjH_def A P f r t)
    rw [hfun]
    exact continuous_id.add hdisp_cont
  have hG_cont : ∀ t : ℝ, Continuous (conjG A P f t) := fun t ↦ by
    rw [continuous_iff_seqContinuous]
    intro u y hy
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy 1 zero_lt_one
    let R : ℝ := ‖y‖ + 1 + ∑ i ∈ Finset.range N, ‖u i‖
    have hu_bound : ∀ k : ℕ, ‖u k‖ ≤ R := fun k ↦ by
      rcases le_or_gt N k with hkN | hkN
      · have hdist : ‖u k - y‖ ≤ 1 := by
          simpa only [dist_eq_norm] using (hN k hkN).le
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N, ‖u i‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have htri : ‖u k‖ ≤ ‖u k - y‖ + ‖y‖ := by
          calc ‖u k‖ = ‖(u k - y) + y‖ := by abel_nf
            _ ≤ ‖u k - y‖ + ‖y‖ := norm_add_le _ _
        dsimp only [R]
        linarith
      · have hmem_range : k ∈ Finset.range N := Finset.mem_range.mpr hkN
        have hle_sum : ‖u k‖ ≤ ∑ i ∈ Finset.range N, ‖u i‖ :=
          Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hmem_range
        have hy_nn : 0 ≤ ‖y‖ := norm_nonneg _
        dsimp only [R]
        linarith
    let B : ℝ := K * M_μ + R
    have hmem_ball : ∀ k : ℕ, conjG A P f t (u k) ∈ Metric.closedBall 0 B := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖conjG A P f t (u k)‖
          = ‖(conjG A P f t (u k) - u k) + u k‖ := by abel_nf
        _ ≤ ‖conjG A P f t (u k) - u k‖ + ‖u k‖ := norm_add_le _ _
        _ ≤ K * M_μ + R := add_le_add (hG_bdd t (u k)) (hu_bound k)
    refine tendsto_of_subseq_tendsto fun φ hφ_mono ↦ ?_
    obtain ⟨x_lim, _, ψ, hψ_mono, hx_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) B).tendsto_subseq
        (fun k ↦ hmem_ball (φ k))
    have hH_lim : Tendsto (fun k ↦ conjH A P f r t (conjG A P f t (u (φ (ψ k)))))
        atTop (𝓝 (conjH A P f r t x_lim)) :=
      (hH_cont t).continuousAt.tendsto.comp hx_lim
    have hu_lim : Tendsto (fun k ↦ u (φ (ψ k))) atTop (𝓝 y) :=
      hy.comp (hφ_mono.comp (StrictMono.tendsto_atTop hψ_mono))
    have hH_eq : conjH A P f r t x_lim = y := by
      have hH_lim' : Tendsto (fun k ↦ u (φ (ψ k))) atTop (𝓝 (conjH A P f r t x_lim)) := by
        simpa only [lemma_3_7 hP hr_int t] using hH_lim
      exact tendsto_nhds_unique hH_lim' hu_lim
    have hx_eq : x_lim = conjG A P f t y := by
      rw [← hH_eq, lemma_3_8 hP hr_int t x_lim]
    refine ⟨ψ, ?_⟩
    simpa only [Function.comp_def, hx_eq] using hx_lim
  refine ⟨⟨fun t ↦ ⟨hH_cont t, hG_cont t, lemma_3_8 hP hr_int t, lemma_3_7 hP hr_int t⟩,
    ⟨K * M_μ, K * M_μ, hH_bdd, hG_bdd⟩, ?_, ?_⟩, hH_bdd, hG_bdd⟩
  · intro I hI x hx t₀ ht₀
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hI t₀ ht₀
    let a : ℝ := t₀ - δ / 2
    let b : ℝ := t₀ + δ / 2
    have hab_sub : Icc a b ⊆ I := fun s hs ↦ by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hs1 : t₀ - δ / 2 ≤ s := hs.1
      have hs2 : s ≤ t₀ + δ / 2 := hs.2
      constructor <;> linarith
    have ht₀_Icc : t₀ ∈ Icc a b := by dsimp only [a, b]; exact ⟨by linarith, by linarith⟩
    have ht₀_Ioo : t₀ ∈ Ioo a b := by dsimp only [a, b]; exact ⟨by linarith, by linarith⟩
    let x_glob : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ solX A f r s t₀ (x t₀)
    have hx_eqOn : EqOn x x_glob (Icc a b) :=
      semilinear_local_eqOn_Icc hP.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.2.2.2.2.1
        ht₀_Icc (by simp [x_glob, solX_def])
        (fun s hs ↦ hx s (hab_sub hs))
        (fun s _ ↦ by
          simpa only [x_glob, solX_def] using
            ODE.hasDerivAt_nonautSemilinearSol hP.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1
              hP.2.2.2.2.2.2.1 t₀ (x t₀) s)
    have hd_glob : HasDerivAt (fun s ↦ conjH A P f r s (x_glob s))
        (A t₀ (conjH A P f r t₀ (x_glob t₀))) t₀ :=
      lemma_3_5 hP t₀ (x t₀) t₀
    have hd_loc : HasDerivAt (fun s ↦ conjH A P f r s (x s))
        (A t₀ (conjH A P f r t₀ (x_glob t₀))) t₀ := by
      refine hd_glob.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht₀_Ioo.1 ht₀_Ioo.2] with s hs
      rw [hx_eqOn (Ioo_subset_Icc_self hs)]
    have hx_glob_t₀ : x_glob t₀ = x t₀ := by simp [x_glob, solX_def]
    simpa only [hx_glob_t₀] using hd_loc
  · intro I hI y hy t₀ ht₀
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hI t₀ ht₀
    let a : ℝ := t₀ - δ / 2
    let b : ℝ := t₀ + δ / 2
    have hab_sub : Icc a b ⊆ I := fun s hs ↦ by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hs1 : t₀ - δ / 2 ≤ s := hs.1
      have hs2 : s ≤ t₀ + δ / 2 := hs.2
      constructor <;> linarith
    have ht₀_Icc : t₀ ∈ Icc a b := by dsimp only [a, b]; exact ⟨by linarith, by linarith⟩
    have ht₀_Ioo : t₀ ∈ Ioo a b := by dsimp only [a, b]; exact ⟨by linarith, by linarith⟩
    let y_glob : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ solY A s t₀ (y t₀)
    have hy_eqOn : EqOn y y_glob (Icc a b) :=
      semilinear_local_eqOn_Icc (f := fun _ _ ↦ 0) (r := fun _ ↦ 0)
        hP.1 continuous_const (locallyIntegrable_const 0) (fun _ ↦ le_rfl)
        (fun _ _ _ ↦ by simp) ht₀_Icc
        (by simp [y_glob, solY_def, TauCeti.linearPropagator_self hP.1 t₀])
        (fun s hs ↦ by simpa using hy s (hab_sub hs))
        (fun s _ ↦ by
          simpa only [y_glob, solY_def, add_zero] using
            TauCeti.hasDerivAt_linearPropagator_apply hP.1 t₀ (y t₀) s)
    have hd_glob : HasDerivAt (fun s ↦ conjG A P f s (y_glob s))
        (A t₀ (conjG A P f t₀ (y_glob t₀)) + f t₀ (conjG A P f t₀ (y_glob t₀))) t₀ :=
      lemma_3_6 hP hr_int t₀ (y t₀) t₀
    have hd_loc : HasDerivAt (fun s ↦ conjG A P f s (y s))
        (A t₀ (conjG A P f t₀ (y_glob t₀)) + f t₀ (conjG A P f t₀ (y_glob t₀))) t₀ := by
      refine hd_glob.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht₀_Ioo.1 ht₀_Ioo.2] with s hs
      rw [hy_eqOn (Ioo_subset_Icc_self hs)]
    have hy_glob_t₀ : y_glob t₀ = y t₀ := by
      simp [y_glob, solY_def, TauCeti.linearPropagator_self hP.1 t₀]
    simpa only [hy_glob_t₀] using hd_loc

/-- **Local nonautonomous Hartman–Grobman linearization** (Theorem 2.7):
if `ε > 0`, `f(t, 0) = 0`, `‖f(t, x) - f(t, y)‖ ≤ 2 * r(t) * ‖x - y‖` on `Metric.closedBall 0 ε`,
and `2 * θ < K⁻¹`, then extending `f` radially via `ODE.radialBallExtend ε f` produces a local
nonautonomous topological conjugacy on `Metric.closedBall 0 ε` with uniform displacement bound
`K * M_μ`. -/
theorem theorem_local {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hA : Continuous A)
    (hD : ODE.HasUniformExpDichotomy A P K α)
    (hf_cont : ContinuousOn (Function.uncurry f) (univ ×ˢ Metric.closedBall 0 ε))
    (hr_loc : LocallyIntegrable r volume)
    (hr₀ : ∀ t : ℝ, 0 ≤ r t)
    (hf₀ : ∀ t : ℝ, f t 0 = 0)
    (hf_lip : ∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖x‖ ≤ ε → ‖y‖ ≤ ε → ‖f t x - f t y‖ ≤ 2 * r t * ‖x - y‖)
    (hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s))
    (hθ : ∀ t : ℝ, ODE.expKernelOp α r t ≤ θ)
    (hMμ : ∀ t : ℝ, ODE.expKernelOp α (fun s ↦ 2 * r s * ε) t ≤ M_μ)
    (h2θ : 2 * θ < K⁻¹) :
    let fExt := ODE.radialBallExtend ε f
    let rExt := fun t : ℝ ↦ 2 * r t
    isLocalTopConjugate ε (fun t x ↦ A t x + f t x) (fun t y ↦ A t y)
      (conjH A P fExt rExt) (conjG A P fExt) ∧
    (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ‖conjH A P fExt rExt t x - x‖ ≤ K * M_μ) ∧
    (∀ t : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), ‖conjG A P fExt t y - y‖ ≤ K * M_μ) := by
  intro fExt rExt
  let μExt : ℝ → ℝ := fun t ↦ 2 * r t * ε
  have hrExt_nn : ∀ t : ℝ, 0 ≤ rExt t := fun t ↦ mul_nonneg zero_le_two (hr₀ t)
  have hExt_lip : ∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖fExt t x - fExt t y‖ ≤ rExt t * ‖x - y‖ :=
    ODE.norm_radialBallExtend_sub_le_of_inner hε.le hrExt_nn hf_lip
  have hExt_bdd : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ‖fExt t x‖ ≤ μExt t :=
    ODE.norm_radialBallExtend_le_of_zero hε.le hrExt_nn hf₀ hf_lip
  have hrExt_loc : LocallyIntegrable rExt volume := fun t ↦ by
    obtain ⟨s, hs, hsi⟩ := hr_loc t
    exact ⟨s, hs, hsi.const_mul (2 : ℝ)⟩
  have hP_ext : IsGlobalPerturbation A P fExt rExt μExt K α (2 * θ) M_μ := by
    refine ⟨hA, hD, ODE.continuous_radialBallExtend hε.le hf_cont, hrExt_loc,
      hrExt_nn, fun t ↦ mul_nonneg (hrExt_nn t) hε.le,
      hExt_lip, hExt_bdd, fun t ↦ ?_, hMμ, fun t ↦ ?_, h2θ⟩
    · have hrew : (fun s : ℝ ↦ Real.exp (-α * |t - s|) * μExt s) =
          fun s : ℝ ↦ ((Real.exp (-α * |t - s|) * r s) * (2 * ε)) := by
        ext s; dsimp only [μExt]; ring
      rw [hrew]
      exact (hr_int t).mul_const (2 * ε)
    · dsimp only [rExt]
      rw [ODE.expKernelOp_const_mul]
      exact mul_le_mul_of_nonneg_left (hθ t) zero_le_two
  have hrExt_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * rExt s) :=
    fun t ↦ by
      have hrew : (fun s : ℝ ↦ Real.exp (-α * |t - s|) * rExt s) =
          fun s : ℝ ↦ 2 * (Real.exp (-α * |t - s|) * r s) := by
        ext s; dsimp only [rExt]; ring
      rw [hrew]
      exact (hr_int t).const_mul 2
  obtain ⟨hconj, hH_bdd, hG_bdd⟩ := theorem_2_1 hP_ext hrExt_int
  refine ⟨?_, hH_bdd, hG_bdd⟩
  rw [isLocalTopConjugate_iff, ODE.isLocalNonautonomousTopologicalConjugacy_iff]
  refine ⟨hconj.1, hconj.2.1, ?_, ?_⟩
  · intro I hI x hx
    refine hconj.2.2.1 I hI x fun t ht ↦ ?_
    obtain ⟨hx_ball, hx_deriv⟩ := hx t ht
    have hx_norm : ‖x t‖ ≤ ε := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx_ball
    have hfExt_eq : fExt t (x t) = f t (x t) := ODE.radialBallExtend_of_norm_le f hx_norm
    simpa only [hfExt_eq] using hx_deriv
  · intro I hI y hy t ht
    have hd := hconj.2.2.2 I hI y (fun s hs ↦ (hy s hs).2) t ht
    have hG_ball : conjG A P fExt t (y t) ∈ Metric.closedBall 0 ε := (hy t ht).1
    have hG_norm : ‖conjG A P fExt t (y t)‖ ≤ ε := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hG_ball
    have hfExt_eq : fExt t (conjG A P fExt t (y t)) = f t (conjG A P fExt t (y t)) :=
      ODE.radialBallExtend_of_norm_le f hG_norm
    simpa only [hfExt_eq] using hd

/-- **Global linearization under Coppel's unit-integral conditions** (Corollary 2.10):
if `μ, r ≥ 0` are locally integrable with unit-interval bounds `C_μ, C_r` and
`2 * (1 - Real.exp (-α))⁻¹ * C_r < K⁻¹`, then Theorem 2.5 holds with
`M_μ = 2 * (1 - Real.exp (-α))⁻¹ * C_μ` and `θ = 2 * (1 - Real.exp (-α))⁻¹ * C_r`. -/
theorem corollary_2_6_global {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α C_μ C_r : ℝ}
    (hA : Continuous A)
    (hD : ODE.HasUniformExpDichotomy A P K α)
    (hf : Continuous (Function.uncurry f))
    (hr_loc : LocallyIntegrable r volume)
    (hμ_loc : LocallyIntegrable μ volume)
    (hr₀ : ∀ t : ℝ, 0 ≤ r t)
    (hμ₀ : ∀ t : ℝ, 0 ≤ μ t)
    (hf_lip : ∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin n), ‖f t x - f t y‖ ≤ r t * ‖x - y‖)
    (hf_bdd : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ‖f t x‖ ≤ μ t)
    (hμ_unit : ∀ t : ℝ, (∫ s in t..(t + 1), μ s) ≤ C_μ)
    (hr_unit : ∀ t : ℝ, (∫ s in t..(t + 1), r s) ≤ C_r)
    (hθ_lt : 2 * (1 - Real.exp (-α))⁻¹ * C_r < K⁻¹) :
    let M_μ := 2 * (1 - Real.exp (-α))⁻¹ * C_μ
    isTopConjugate (fun t x ↦ A t x + f t x) (fun t y ↦ A t y) (conjH A P f r) (conjG A P f) ∧
    (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ‖conjH A P f r t x - x‖ ≤ K * M_μ) ∧
    (∀ t : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), ‖conjG A P f t y - y‖ ≤ K * M_μ) := by
  have hμ_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * μ s) :=
    ODE.integrable_exp_neg_mul_abs_mul_of_bdd_unit_integral hD.alpha_pos hμ_loc
      (Eventually.of_forall hμ₀) hμ_unit
  have hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s) :=
    ODE.integrable_exp_neg_mul_abs_mul_of_bdd_unit_integral hD.alpha_pos hr_loc
      (Eventually.of_forall hr₀) hr_unit
  have hP : IsGlobalPerturbation A P f r μ K α
      (2 * (1 - Real.exp (-α))⁻¹ * C_r) (2 * (1 - Real.exp (-α))⁻¹ * C_μ) :=
    ⟨hA, hD, hf, hr_loc, hr₀, hμ₀, hf_lip, hf_bdd, hμ_int,
      coppel_expKernelOp_bound hD.alpha_pos hμ_loc hμ₀ hμ_unit,
      coppel_expKernelOp_bound hD.alpha_pos hr_loc hr₀ hr_unit, hθ_lt⟩
  exact theorem_2_1 hP hr_int

/-- **Local linearization under Coppel's unit-integral condition** (Corollary 2.10):
if `ε > 0`, `f(t, 0) = 0`, `‖f(t, x) - f(t, y)‖ ≤ 2 * r(t) * ‖x - y‖` on
`Metric.closedBall 0 ε`, `∫ s in t..(t + 1), r s ≤ C_r`, and
`2 * (2 * (1 - Real.exp (-α))⁻¹ * C_r) < K⁻¹`, then Theorem 2.7 holds on
`Metric.closedBall 0 ε`. -/
theorem corollary_2_6_local {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r : ℝ → ℝ} {K α C_r : ℝ}
    (hA : Continuous A)
    (hD : ODE.HasUniformExpDichotomy A P K α)
    (hf_cont : ContinuousOn (Function.uncurry f) (univ ×ˢ Metric.closedBall 0 ε))
    (hr_loc : LocallyIntegrable r volume)
    (hr₀ : ∀ t : ℝ, 0 ≤ r t)
    (hf₀ : ∀ t : ℝ, f t 0 = 0)
    (hf_lip : ∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖x‖ ≤ ε → ‖y‖ ≤ ε → ‖f t x - f t y‖ ≤ 2 * r t * ‖x - y‖)
    (hr_unit : ∀ t : ℝ, (∫ s in t..(t + 1), r s) ≤ C_r)
    (h2θ_lt : 2 * (2 * (1 - Real.exp (-α))⁻¹ * C_r) < K⁻¹) :
    let fExt := ODE.radialBallExtend ε f
    let rExt := fun t : ℝ ↦ 2 * r t
    let M_μ := 2 * (1 - Real.exp (-α))⁻¹ * (2 * C_r * ε)
    isLocalTopConjugate ε (fun t x ↦ A t x + f t x) (fun t y ↦ A t y)
      (conjH A P fExt rExt) (conjG A P fExt) ∧
    (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ‖conjH A P fExt rExt t x - x‖ ≤ K * M_μ) ∧
    (∀ t : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), ‖conjG A P fExt t y - y‖ ≤ K * M_μ) := by
  have hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s) :=
    ODE.integrable_exp_neg_mul_abs_mul_of_bdd_unit_integral hD.alpha_pos hr_loc
      (Eventually.of_forall hr₀) hr_unit
  have hrε_loc : LocallyIntegrable (fun s : ℝ ↦ 2 * r s * ε) volume := by
    rw [show (fun s : ℝ ↦ 2 * r s * ε) = fun s ↦ (2 * ε) • r s from
      funext fun s ↦ by dsimp only [smul_eq_mul]; ring]
    exact hr_loc.smul (2 * ε)
  have hrε_unit : ∀ t : ℝ, (∫ s in t..(t + 1), 2 * r s * ε) ≤ 2 * C_r * ε := fun t ↦ by
    rw [show (fun s : ℝ ↦ 2 * r s * ε) = fun s ↦ r s * (2 * ε) from funext fun s ↦ by ring,
      intervalIntegral.integral_mul_const]
    exact (mul_le_mul_of_nonneg_right (hr_unit t) (by linarith)).trans_eq (by ring)
  exact theorem_local hε hA hD hf_cont hr_loc hr₀ hf₀ hf_lip hr_int
    (coppel_expKernelOp_bound hD.alpha_pos hr_loc hr₀ hr_unit)
    (coppel_expKernelOp_bound hD.alpha_pos hrε_loc
      (fun t ↦ mul_nonneg (mul_nonneg zero_le_two (hr₀ t)) hε.le) hrε_unit)
    h2θ_lt

end MainLinearizationTheorems

end Papers.arxiv_2201_12945
