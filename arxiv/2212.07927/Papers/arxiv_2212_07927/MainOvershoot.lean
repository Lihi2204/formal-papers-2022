/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshuai Wu, Meng Zhang, Dimos V.
   Dimarogonas, "On Disturbance Propagation in Vehicular Platoons with Different Communication
   Ranges", arXiv:2212.07927 (v1), https://arxiv.org/abs/2212.07927. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07927.FastLayerStability

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Semi-Global Overshoot Bound, Communication-Range Scaling, and Nonlinear Witness

Formalizes Section 4 (Theorem 3  and Corollary 1 ) and
the Section 6 nonlinear `tanh`-plus-linear formation model of Wu, Zhang, and Dimarogonas
(`arXiv:2212.07927v1`):

1. **Mixed induced operator norm `‖G‖_{∞,*}`**: `gStarToTopCLM`, representing
   `‖G‖_{∞,*} = max_{a ≠ 0} |G a|_∞ / |a|_*`.
2. **Theorem 3 (, `\eqref{eq:thmx}`--`\eqref{eq:thmy}`)**: semi-global stability
   and explicit overshoot bounds for the interconnected `(x, y)` singular-perturbation system
   `\eqref{eq:xsys}`--`\eqref{eq:ysys}` for any `(δ, σ) > 0` and sufficiently small `ε ∈ (0, ε*]`,
   for Carathéodory integral solutions with `L^∞` disturbances.
3. **Corollary 1 (, `\eqref{eq:coro}`)**: `O(√⌈n / r⌉)` disturbance
   attenuation scaling of `sup_{t ≥ 0} |x_i(t) - e_i|` with respect to `‖w‖_{L^∞}`.
4. **Section 6 nonlinear formation witness**: verifies `IsContractiveFormation` and
   `\eqref{eq:conlem2}` on the `tanh` + linear spacing protocol
   `d_i(x_i, x_{i+1}) = ℓ_i tanh(ℓ_i^p (x_i - e_i) - ℓ_i^f (x_{i+1} - e_{i+1})) + b_i (x_i - e_i)`
   with `ℓ_i = 0.5`, `ℓ_i^p = ℓ_i^f = 0.18`, `b_i = 0.1`, `k_i = 5`.

## Main declarations

* `gStarToTopCLM`: continuous linear map `StarNormSpace n r q →L[ℝ] WithLp ⊤ (Fin n → ℝ)`
  representing `G`, whose operator norm equals `‖G‖_{∞,*}`.
* `semiGlobal_overshoot_bound`: Theorem 3.
* `overshoot_sqrt_ceil_scaling`: Corollary 1.
* `tanhLinearMap`, `tanhLinearFormation_isContractiveFormation`: Section 6 nonlinear witness.

## Source correspondence

* `platoon.tex`:
  - Section 4, Theorem 3:
    `gStarToTopCLM`, `semiGlobal_overshoot_bound`.
  - Section 4, Corollary 1:
    `overshoot_sqrt_ceil_scaling`.
  - Section 6: `tanhLinearMap`,
    `tanhLinearFormation_isContractiveFormation`.
-/

public section

open Filter Finset Matrix MeasureTheory Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2212_07927

section MixedOperatorNorm

/-- Continuous linear map `StarNormSpace n r q →L[ℝ] WithLp ⊤ (Fin n → ℝ)` induced by `G`,
whose operator norm `‖gStarToTopCLM n r q‖` equals `‖G‖_{∞,*} = max_{a ≠ 0} |G a|_∞ / |a|_*`. -/
@[expose] noncomputable def gStarToTopCLM (n r : ℕ) (q : Fin (numBlocks n r) → ℝ)
    [Fact (ValidStarWeights n r q)] :
    StarNormSpace n r q →L[ℝ] WithLp ⊤ (Fin n → ℝ) :=
  ((WithLp.linearEquiv ⊤ ℝ (Fin n → ℝ)).symm.toLinearMap.comp
    ((Matrix.toLin' (matG n)).comp (ofStarNorm q).toLinearMap)).toContinuousLinearMap

theorem gStarToTopCLM_apply {n r : ℕ} {q : Fin (numBlocks n r) → ℝ}
    [Fact (ValidStarWeights n r q)] (y : Fin n → ℝ) :
    gStarToTopCLM n r q (toStarNorm q y) = WithLp.toLp ⊤ (matG n *ᵥ y) := rfl

theorem norm_top_matG_mulVec_le {n r : ℕ} {q : Fin (numBlocks n r) → ℝ}
    [Fact (ValidStarWeights n r q)] (y : Fin n → ℝ) :
    ‖WithLp.toLp ⊤ (matG n *ᵥ y)‖ ≤ ‖gStarToTopCLM n r q‖ * ‖toStarNorm q y‖ := by
  simpa only [gStarToTopCLM_apply] using
    (gStarToTopCLM n r q).le_opNorm (toStarNorm q y)

end MixedOperatorNorm

section Theorem3AndCorollary1

private lemma logNorm_smul_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {c : ℝ} (hc : 0 < c) (T : E →L[ℝ] E) :
    (c • T).logNorm = c * T.logNorm := by
  have h1 : Tendsto (fun h : ℝ ↦ (‖(1 : E →L[ℝ] E) + h • (c • T)‖ - 1) / h)
      (𝓝[>] 0) (𝓝 (c • T).logNorm) :=
    ContinuousLinearMap.tendsto_div_norm_one_add_smul_sub_one_nhdsGT (c • T)
  have h2 : Tendsto (fun u : ℝ ↦ c * ((‖(1 : E →L[ℝ] E) + u • T‖ - 1) / u))
      (𝓝[>] 0) (𝓝 (c * T.logNorm)) :=
    (ContinuousLinearMap.tendsto_div_norm_one_add_smul_sub_one_nhdsGT T).const_mul c
  have hmul0 : Tendsto (fun h : ℝ ↦ h * c) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ ↦ h * c) (𝓝 0) (𝓝 (0 * c)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun h : ℝ ↦ h * c) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmul0
      (eventually_nhdsWithin_of_forall fun h hh ↦ mul_pos hh hc)
  have hcomp : Tendsto (fun h : ℝ ↦ c * ((‖(1 : E →L[ℝ] E) + (h * c) • T‖ - 1) / (h * c)))
      (𝓝[>] 0) (𝓝 (c * T.logNorm)) :=
    h2.comp hmul
  have heq : (fun h : ℝ ↦ (‖(1 : E →L[ℝ] E) + h • (c • T)‖ - 1) / h) =
      fun h : ℝ ↦ c * ((‖(1 : E →L[ℝ] E) + (h * c) • T‖ - 1) / (h * c)) := by
    ext h
    rw [smul_smul]
    by_cases hh : h = 0
    · simp [hh]
    · field_simp [hh, hc.ne']
  rw [heq] at h1
  exact tendsto_nhds_unique h1 hcomp

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_nextCoord {n : ℕ} (l : Fin n) :
    Continuous (fun z : Fin n → ℝ ↦ nextCoord z l) := by
  by_cases h : l.1 + 1 < n
  · have hfun : (fun z : Fin n → ℝ ↦ nextCoord z l) = fun z ↦ z ⟨l.1 + 1, h⟩ :=
      funext fun z ↦ nextCoord_of_lt z h
    rw [hfun]; exact continuous_apply _
  · have hfun : (fun z : Fin n → ℝ ↦ nextCoord z l) = fun _ ↦ (0 : ℝ) :=
      funext fun z ↦ nextCoord_of_ge z h
    rw [hfun]; exact continuous_const

private lemma continuous_fVec {n : ℕ}
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η₁ c : ℝ}
    (hd : IsContractiveFormation d e η₁ c) :
    Continuous (fVec d) := by
  refine continuous_pi fun j ↦ ?_
  exact ((hd.diff j).continuous.comp ((continuous_apply j).prodMk (continuous_nextCoord j))).neg

private lemma continuous_jacobianH_apply {n : ℕ}
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η₁ c : ℝ}
    (hd : IsContractiveFormation d e η₁ c) (i j : Fin n) :
    Continuous (fun z : Fin n → ℝ ↦ jacobianH d z i j) := by
  have hpair : ∀ l : Fin n, Continuous (fun z : Fin n → ℝ ↦ (z l, nextCoord z l)) :=
    fun l ↦ (continuous_apply l).prodMk (continuous_nextCoord l)
  simp only [jacobianH_apply]
  refine continuous_sum_finset _ _ fun l _ ↦ ?_
  split_ifs
  · exact (hd.cont_partial₁ l).comp (hpair l)
  · exact (hd.cont_partial₂ l).comp (hpair l)
  · exact continuous_const

private lemma continuous_jacobianH_mulVec {n : ℕ}
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η₁ c : ℝ}
    (hd : IsContractiveFormation d e η₁ c) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ jacobianH d p.1 *ᵥ p.2) := by
  refine continuous_pi fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_sum_finset _ _ fun j _ ↦
    ((continuous_jacobianH_apply hd i j).comp continuous_fst).mul
      ((continuous_apply j).comp continuous_snd)

private lemma continuous_jacobianH_mulVec_fVec {n : ℕ}
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η₁ c : ℝ}
    (hd : IsContractiveFormation d e η₁ c) :
    Continuous (fun z : Fin n → ℝ ↦ jacobianH d z *ᵥ fVec d z) := by
  have hcomp : (fun z : Fin n → ℝ ↦ jacobianH d z *ᵥ fVec d z) =
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ jacobianH d p.1 *ᵥ p.2) ∘
        fun z ↦ (z, fVec d z) := rfl
  rw [hcomp]
  exact (continuous_jacobianH_mulVec hd).comp (continuous_id.prodMk (continuous_fVec hd))

private lemma fVec_eq_zero_at_equilibrium {n : ℕ}
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η₁ c : ℝ}
    (hd : IsContractiveFormation d e η₁ c) :
    fVec d e = 0 := by
  ext i
  simp [fVec_def, dEval_def, hd.eq_zero i]

private lemma differentiable_fVec_shift {n : ℕ}
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η₁ c : ℝ}
    (hd : IsContractiveFormation d e η₁ c) :
    Differentiable ℝ (fun z : WithLp ⊤ (Fin n → ℝ) ↦ WithLp.toLp ⊤ (fVec d (z.ofLp + e))) := by
  intro z
  have h1 := (WithLp.linearEquiv ⊤ ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.differentiableAt.comp
    z ((hasFDerivAt_fVec hd (z.ofLp + e)).differentiableAt.comp z
      (((WithLp.linearEquiv ⊤ ℝ (Fin n → ℝ)).toContinuousLinearMap.differentiable.add
        (differentiable_const e)) z))
  exact h1

private lemma logNorm_fderiv_fVec_shift_le {n : ℕ} [NeZero n]
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η₁ c : ℝ}
    (hd : IsContractiveFormation d e η₁ c) (z : WithLp ⊤ (Fin n → ℝ)) :
    (fderiv ℝ (fun u : WithLp ⊤ (Fin n → ℝ) ↦
      WithLp.toLp ⊤ (fVec d (u.ofLp + e))) z).logNorm ≤ -η₁ := by
  let fTop : WithLp ⊤ (Fin n → ℝ) → WithLp ⊤ (Fin n → ℝ) :=
    fun u ↦ WithLp.toLp ⊤ (fVec d u.ofLp)
  have hfTop_diff : DifferentiableAt ℝ fTop (z + WithLp.toLp ⊤ e) := by
    have h1 := ((WithLp.linearEquiv ⊤ ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp
      (z.ofLp + e) (hasFDerivAt_fVec hd (z.ofLp + e))).comp
      (z + WithLp.toLp ⊤ e)
      (WithLp.linearEquiv ⊤ ℝ (Fin n → ℝ)).toContinuousLinearMap.hasFDerivAt
    exact h1.differentiableAt
  have hfun : (fun u : WithLp ⊤ (Fin n → ℝ) ↦ WithLp.toLp ⊤ (fVec d (u.ofLp + e))) =
      fun u ↦ fTop (u + WithLp.toLp ⊤ e) := rfl
  rw [hfun, fderiv_comp_add_right]
  exact logNorm_fderiv_fVec_le hd (WithLp.toLp ⊤ (z.ofLp + e))

private lemma integrableOn_w_Icc {n : ℕ} {w : ℝ → Fin n → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ici 0)))
    (hw_top : eLpNorm (fun s ↦ WithLp.toLp ⊤ (w s)) ⊤ (volume.restrict (Ici 0)) < ⊤)
    {t : ℝ} :
    IntegrableOn w (Icc 0 t) := by
  have hw_top_Icc :
      eLpNorm (fun s ↦ WithLp.toLp ⊤ (w s)) ⊤ (volume.restrict (Icc 0 t)) < ⊤ :=
    eLpNorm_Icc_lt_top_of_eLpNorm_Ici_lt_top le_rfl hw_top
  let M : ℝ := signalEssSupNormOn (Icc 0 t) (fun s ↦ WithLp.toLp ⊤ (w s))
  have hae : ∀ᵐ s ∂volume.restrict (Icc 0 t), ‖w s‖ ≤ M := by
    filter_upwards [ae_norm_le_signalEssSupNormOn hw_top_Icc] with s hs
    simpa only [PiLp.norm_toLp] using hs
  exact (continuousOn_const (c := M)).integrableOn_Icc.mono'
    (hw_meas.mono_measure (Measure.restrict_mono Set.Icc_subset_Ici_self le_rfl)) hae

private theorem semiGlobal_overshoot_bound_of_starNorm {n : ℕ} [NeZero n]
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η₁ c : ℝ}
    (hd : IsContractiveFormation d e η₁ c)
    (kBar : Fin n → ℝ) (r : ℕ) {epsBar : ℝ} (hepsBar : 0 < epsBar)
    {q : Fin (numBlocks n r) → ℝ} [hq : Fact (ValidStarWeights n r q)]
    {η₂ : ℝ} (hη₂ : 0 < η₂)
    (hy_contract : ∀ {eps : ℝ}, 0 < eps → eps ≤ epsBar → ∀ x : Fin n → ℝ,
      (starNormCLM n r q (barJacobian d kBar r eps x)).logNorm ≤ -η₂)
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ epsStar ≤ epsBar ∧
      ∀ {eps : ℝ}, 0 < eps → eps ≤ epsStar →
        ∀ {w : ℝ → Fin n → ℝ},
          AEStronglyMeasurable w (volume.restrict (Ici 0)) →
          eLpNorm (fun s ↦ WithLp.toLp ⊤ (w s)) ⊤ (volume.restrict (Ici 0)) < ⊤ →
          ∀ {x y : ℝ → Fin n → ℝ},
            ContinuousOn x (Ici 0) →
            ContinuousOn y (Ici 0) →
            (∀ t ≥ 0, x t = x 0 + ∫ s in (0 : ℝ)..t, (fVec d (x s) + matG n *ᵥ y s)) →
            (∀ t ≥ 0, eps • y t = eps • y 0 + ∫ s in (0 : ℝ)..t,
              (matA kBar r *ᵥ y s -
                eps • (jacobianH d (x s) *ᵥ (fVec d (x s) + matG n *ᵥ y s)) +
                eps • w s)) →
            ‖WithLp.toLp ⊤ (x 0 - e)‖ ≤ δ →
            ‖toStarNorm q (y 0)‖ ≤ δ →
            signalEssSupNorm (fun s ↦ toStarNorm q (w s)) ≤ δ →
            ∀ t ≥ 0,
              ‖WithLp.toLp ⊤ (x t - e)‖ ≤
                Real.exp (-η₁ * t) * ‖WithLp.toLp ⊤ (x 0 - e)‖ +
                  (eps * ‖gStarToTopCLM n r q‖ *
                    signalEssSupNormOn (Icc 0 t) (fun s ↦ toStarNorm q (w s))) / (η₁ * η₂) +
                  σ ∧
              ‖toStarNorm q (y t)‖ ≤
                Real.exp (-(η₂ * t / eps)) * ‖toStarNorm q (y 0)‖ +
                  (eps * signalEssSupNormOn (Icc 0 t) (fun s ↦ toStarNorm q (w s))) / η₂ +
                  σ := by
  have hη₁ : 0 < η₁ := hd.eta_pos
  let Gnorm : ℝ := ‖gStarToTopCLM n r q‖
  have hG_nonneg : 0 ≤ Gnorm := norm_nonneg _
  let δx : ℝ := δ + (epsBar * Gnorm * δ) / (η₁ * η₂) + σ + 1
  have hδx_gt : δ + (epsBar * Gnorm * δ) / (η₁ * η₂) + σ < δx := by dsimp [δx]; linarith
  have hδx_gt_δ : δ < δx := by
    have : 0 ≤ (epsBar * Gnorm * δ) / (η₁ * η₂) := by positivity
    linarith
  -- Compactness bound `C₀ ≥ 0` for `|(∂h/∂x(z)) f(z)|_*` on `|z - e|_∞ ≤ δx`
  let K : Set (Fin n → ℝ) := {z : Fin n → ℝ | ‖WithLp.toLp ⊤ (z - e)‖ ≤ δx}
  have hK_compact : IsCompact K := by
    have heq : K = (fun u : WithLp ⊤ (Fin n → ℝ) ↦ u.ofLp + e) ''
        Metric.closedBall (0 : WithLp ⊤ (Fin n → ℝ)) δx := by
      ext z
      simp only [K, mem_ofPred_eq, mem_image, Metric.mem_closedBall, dist_zero_right]
      constructor
      · intro hz
        refine ⟨WithLp.toLp ⊤ (z - e), hz, ?_⟩
        ext i; simp
      · rintro ⟨u, hu, rfl⟩
        convert hu using 2
        ext i; simp
    rw [heq]
    exact (isCompact_closedBall (0 : WithLp ⊤ (Fin n → ℝ)) δx).image
      ((WithLp.linearEquiv ⊤ ℝ (Fin n → ℝ)).toContinuousLinearMap.continuous.add continuous_const)
  have hK_ne : K.Nonempty := ⟨e, by simp [K]; linarith⟩
  let φ : (Fin n → ℝ) → ℝ := fun z ↦ ‖toStarNorm q (jacobianH d z *ᵥ fVec d z)‖
  have hφ_cont : Continuous φ :=
    ((toStarNorm q).toContinuousLinearMap.continuous.comp
      (continuous_jacobianH_mulVec_fVec hd)).norm
  obtain ⟨zMax, _, hzMax⟩ := hK_compact.exists_isMaxOn hK_ne hφ_cont.continuousOn
  let C₀ : ℝ := max (φ zMax) 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_bound : ∀ z : Fin n → ℝ, ‖WithLp.toLp ⊤ (z - e)‖ ≤ δx →
      ‖toStarNorm q (jacobianH d z *ᵥ fVec d z)‖ ≤ C₀ := fun z hz ↦
    (hzMax hz).trans (le_max_left _ _)
  -- Choose `ρ > 0` small enough so `ρ * Gnorm * (δ + (epsBar * δ + epsBar * C₀) / η₂) ≤ σ / 2`
  let M_ybar : ℝ := δ + (epsBar * δ + epsBar * C₀) / η₂
  have hMybar_pos : 0 < M_ybar := by dsimp [M_ybar]; positivity
  let ρ : ℝ := (σ / 2) / (max Gnorm 1 * M_ybar)
  have hρ_pos : 0 < ρ :=
    div_pos (half_pos hσ) (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hMybar_pos)
  have hρ_bound : ρ * Gnorm * M_ybar ≤ σ / 2 := by
    have hmax_pos : 0 < max Gnorm 1 * M_ybar :=
      mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hMybar_pos
    calc ρ * Gnorm * M_ybar ≤ ρ * max Gnorm 1 * M_ybar := by
          gcongr; exact le_max_left _ _
      _ = ρ * (max Gnorm 1 * M_ybar) := by ring
      _ = σ / 2 := div_mul_cancel₀ _ hmax_pos.ne'
  -- Choose `eps₁`, `eps₂`, and `epsStar`
  let eps₂ : ℝ := (σ * η₂) / (2 * C₀)
  have heps₂_pos : 0 < eps₂ := div_pos (mul_pos hσ hη₂) (by positivity)
  let eps₁a : ℝ := (σ * η₁ * η₂) / (4 * max Gnorm 1 * C₀)
  have heps₁a_pos : 0 < eps₁a :=
    div_pos (by positivity) (mul_pos (mul_pos (by norm_num)
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _))) hC₀_pos)
  -- For `exp(-η₂ ρ / eps) * δ ≤ (σ * η₁) / (4 * max Gnorm 1)`, pick `eps₁b > 0`
  let target : ℝ := (σ * η₁) / (4 * max Gnorm 1 * δ)
  have htarget_pos : 0 < target :=
    div_pos (mul_pos hσ hη₁) (mul_pos (mul_pos (by norm_num)
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _))) hδ)
  let L : ℝ := max 1 (-Real.log target)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let eps₁b : ℝ := (η₂ * ρ) / L
  have heps₁b_pos : 0 < eps₁b := div_pos (mul_pos hη₂ hρ_pos) hL_pos
  let epsStar : ℝ := min epsBar (min eps₁a (min eps₁b eps₂))
  have hepsStar_pos : 0 < epsStar :=
    lt_min hepsBar (lt_min heps₁a_pos (lt_min heps₁b_pos heps₂_pos))
  refine ⟨epsStar, hepsStar_pos, min_le_left _ _, ?_⟩
  intro eps heps_pos heps_le w hw_meas hw_top x y hx_cont_Ici hy_cont_Ici hx_eq hy_eq
    hx0 hy0 hw_bound
  have heps_le_bar : eps ≤ epsBar := heps_le.trans (min_le_left _ _)
  have heps_le_1a : eps ≤ eps₁a :=
    heps_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have heps_le_1b : eps ≤ eps₁b :=
    heps_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have heps_le_2 : eps ≤ eps₂ :=
    heps_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- `L^∞` measurability and essential boundedness of `s ↦ toStarNorm q (w s)`
  have hw_star_meas : AEStronglyMeasurable (fun s ↦ toStarNorm q (w s))
      (volume.restrict (Ici 0)) :=
    (toStarNorm q).toContinuousLinearMap.continuous.comp_aestronglyMeasurable hw_meas
  let topToStarCLM : WithLp ⊤ (Fin n → ℝ) →L[ℝ] StarNormSpace n r q :=
    (toStarNorm q).toContinuousLinearMap.comp
      (WithLp.linearEquiv ⊤ ℝ (Fin n → ℝ)).toContinuousLinearMap
  have hw_star_top : eLpNorm (fun s ↦ toStarNorm q (w s)) ⊤ (volume.restrict (Ici 0)) < ⊤ :=
    eLpNorm_comp_lt_top_of_norm_le (u := fun s ↦ WithLp.toLp ⊤ (w s))
      (g := fun v : WithLp ⊤ (Fin n → ℝ) ↦ topToStarCLM v)
      (norm_nonneg topToStarCLM) hw_star_meas
      (fun v ↦ topToStarCLM.le_opNorm v) hw_top
  -- Helper: on `[0, T_end]` where `|x(s) - e|_∞ ≤ δx`, establish `y`-bound and `x`-bound
  have h_on_ball : ∀ {T_end : ℝ}, 0 ≤ T_end →
      (∀ s ∈ Icc (0 : ℝ) T_end, ‖WithLp.toLp ⊤ (x s - e)‖ ≤ δx) →
      ∀ t ∈ Icc (0 : ℝ) T_end,
        ‖WithLp.toLp ⊤ (x t - e)‖ ≤
          Real.exp (-η₁ * t) * ‖WithLp.toLp ⊤ (x 0 - e)‖ +
            (eps * Gnorm *
              signalEssSupNormOn (Icc 0 t) (fun s ↦ toStarNorm q (w s))) / (η₁ * η₂) + σ ∧
        ‖toStarNorm q (y t)‖ ≤
          Real.exp (-(η₂ * t / eps)) * ‖toStarNorm q (y 0)‖ +
            (eps * signalEssSupNormOn (Icc 0 t) (fun s ↦ toStarNorm q (w s))) / η₂ + σ := by
    intro T_end hT_end hx_ball
    let gFast : ℝ → StarNormSpace n r q →L[ℝ] StarNormSpace n r q :=
      fun s ↦ starNormCLM n r q ((1 / eps) • barJacobian d kBar r eps (x s))
    let fFast : ℝ → StarNormSpace n r q → StarNormSpace n r q := fun s v ↦ gFast s v
    let uFast : ℝ → StarNormSpace n r q :=
      fun s ↦ toStarNorm q (-(jacobianH d (x s) *ᵥ fVec d (x s)) + w s)
    let yStar : ℝ → StarNormSpace n r q := fun s ↦ toStarNorm q (y s)
    let K_y : ℝ → Fin n → ℝ := fun s ↦
      matA kBar r *ᵥ y s - eps • (jacobianH d (x s) *ᵥ (fVec d (x s) + matG n *ᵥ y s)) +
        eps • w s
    let L_q_eps : (Fin n → ℝ) →L[ℝ] StarNormSpace n r q :=
      (1 / eps) • (toStarNorm q).toContinuousLinearMap
    have hKy_int_T : IntegrableOn K_y (Icc 0 T_end) := by
      have hAy_cont : ContinuousOn (fun s ↦ matA kBar r *ᵥ y s) (Icc 0 T_end) :=
        ((Matrix.toLin' (matA kBar r)).toContinuousLinearMap.continuous.comp_continuousOn
          (hy_cont_Ici.mono Set.Icc_subset_Ici_self))
      have hGy_cont : ContinuousOn (fun s ↦ matG n *ᵥ y s) (Icc 0 T_end) :=
        ((Matrix.toLin' (matG n)).toContinuousLinearMap.continuous.comp_continuousOn
          (hy_cont_Ici.mono Set.Icc_subset_Ici_self))
      have hf_cont : ContinuousOn (fun s ↦ fVec d (x s)) (Icc 0 T_end) :=
        (continuous_fVec hd).continuousOn.comp (hx_cont_Ici.mono Set.Icc_subset_Ici_self)
          (mapsTo_univ _ _)
      have hJ_cont : ContinuousOn
          (fun s ↦ eps • (jacobianH d (x s) *ᵥ (fVec d (x s) + matG n *ᵥ y s)))
          (Icc 0 T_end) :=
        ((continuous_jacobianH_mulVec hd).continuousOn.comp
          ((hx_cont_Ici.mono Set.Icc_subset_Ici_self).prodMk (hf_cont.add hGy_cont))
          (mapsTo_univ _ _)).const_smul eps
      have hw_int : IntegrableOn (fun s ↦ eps • w s) (Icc 0 T_end) :=
        (integrableOn_w_Icc hw_meas hw_top).smul eps
      exact (hAy_cont.integrableOn_Icc.sub hJ_cont.integrableOn_Icc).add hw_int
    have hKy_eq : ∀ τ, L_q_eps (K_y τ) = fFast τ (yStar τ) + uFast τ := by
      intro τ
      ext i
      change (1 / eps) * (matA kBar r *ᵥ y τ -
          eps • (jacobianH d (x τ) *ᵥ (fVec d (x τ) + matG n *ᵥ y τ)) + eps • w τ) i =
        (((1 / eps) • (matA kBar r - eps • (jacobianH d (x τ) * matG n))) *ᵥ y τ +
          (-(jacobianH d (x τ) *ᵥ fVec d (x τ)) + w τ)) i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, smul_eq_mul]
      field_simp [heps_pos.ne']
      ring
    have hyStar_sol : ∀ s ∈ Icc (0 : ℝ) T_end,
        yStar s = yStar 0 + ∫ τ in (0 : ℝ)..s, (fFast τ (yStar τ) + uFast τ) := by
      intro s hs
      have hKy_ii : IntervalIntegrable K_y volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
          (hKy_int_T.mono_set (Icc_subset_Icc_right hs.2))
      have hcomm := L_q_eps.intervalIntegral_comp_comm hKy_ii
      have hy_s := congrArg L_q_eps (hy_eq s hs.1)
      rw [map_add, ← hcomm] at hy_s
      have hL_left : L_q_eps (eps • y s) = yStar s := by
        ext i
        change (1 / eps) * (eps * y s i) = y s i
        field_simp [heps_pos.ne']
      have hL_zero : L_q_eps (eps • y 0) = yStar 0 := by
        ext i
        change (1 / eps) * (eps * y 0 i) = y 0 i
        field_simp [heps_pos.ne']
      rw [hL_left, hL_zero] at hy_s
      rw [hy_s]
      congr 1
      exact intervalIntegral.integral_congr fun τ _ ↦ hKy_eq τ
    have hyStar_int : IntegrableOn (fun τ ↦ fFast τ (yStar τ) + uFast τ) (Icc 0 T_end) := by
      have hfun : (fun τ ↦ fFast τ (yStar τ) + uFast τ) = fun τ ↦ L_q_eps (K_y τ) :=
        funext fun τ ↦ (hKy_eq τ).symm
      rw [hfun]
      exact L_q_eps.integrable_comp hKy_int_T
    have hgFast_log : ∀ s ∈ Icc (0 : ℝ) T_end, ∀ z : StarNormSpace n r q,
        (fderiv ℝ (fFast s) z).logNorm ≤ -(η₂ / eps) := by
      intro s _ z
      change (fderiv ℝ (fun v ↦ gFast s v) z).logNorm ≤ -(η₂ / eps)
      rw [(gFast s).fderiv]
      have hsmul_clm : gFast s =
          (1 / eps) • starNormCLM n r q (barJacobian d kBar r eps (x s)) := by
        ext v i
        simp [gFast, starNormCLM_apply, ofStarNorm_apply, Matrix.smul_mulVec]
      rw [hsmul_clm, logNorm_smul_of_pos (one_div_pos.mpr heps_pos)]
      have hcon_y := hy_contract heps_pos heps_le_bar (x s)
      calc (1 / eps) * (starNormCLM n r q (barJacobian d kBar r eps (x s))).logNorm
          ≤ (1 / eps) * (-η₂) :=
            mul_le_mul_of_nonneg_left hcon_y (one_div_pos.mpr heps_pos).le
        _ = -(η₂ / eps) := by ring
    -- Clean `y` bound for any `t ∈ [0, T_end]`
    have hy_est : ∀ t ∈ Icc (0 : ℝ) T_end,
        ‖toStarNorm q (y t)‖ ≤
          Real.exp (-(η₂ * t / eps)) * ‖toStarNorm q (y 0)‖ +
            (eps * C₀ + eps * signalEssSupNormOn (Icc 0 t) (fun r ↦ toStarNorm q (w r))) / η₂ := by
      intro t ht
      let M_u : ℝ := C₀ + signalEssSupNormOn (Icc 0 t) (fun r ↦ toStarNorm q (w r))
      have hMu_nonneg : 0 ≤ M_u := add_nonneg hC₀_pos.le (signalEssSupNormOn_nonneg _ _)
      have hw_star_t :
          eLpNorm (fun r ↦ toStarNorm q (w r)) ⊤ (volume.restrict (Icc 0 t)) < ⊤ :=
        eLpNorm_Icc_lt_top_of_eLpNorm_Ici_lt_top le_rfl hw_star_top
      have hsub_t : Icc (0 : ℝ) t ⊆ Icc 0 T_end := Icc_subset_Icc_right ht.2
      have h_iss := norm_le_iss_of_eq_add_intervalIntegral
        (f := fFast) (x := yStar) (u := uFast)
        (div_pos hη₂ heps_pos) hMu_nonneg ht.1
        (fun s _ ↦ (gFast s).differentiable)
        (fun s hs z ↦ hgFast_log s (hsub_t hs) z)
        (fun s _ ↦ (gFast s).map_zero)
        (hyStar_int.mono_set hsub_t)
        (fun s hs ↦ hyStar_sol s (hsub_t hs))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Icc,
            ae_norm_le_signalEssSupNormOn hw_star_t] with s hs hs_w
          have hs_ball : s ∈ Icc (0 : ℝ) T_end := hsub_t hs
          have heq : uFast s =
              toStarNorm q (-(jacobianH d (x s) *ᵥ fVec d (x s))) + toStarNorm q (w s) := by
            ext i; simp [uFast]
          have h1 : ‖toStarNorm q (-(jacobianH d (x s) *ᵥ fVec d (x s)))‖ ≤ C₀ := by
            have hneg : toStarNorm q (-(jacobianH d (x s) *ᵥ fVec d (x s))) =
                -(toStarNorm q (jacobianH d (x s) *ᵥ fVec d (x s))) := rfl
            rw [hneg, norm_neg]
            exact hφ_bound (x s) (hx_ball s hs_ball)
          rw [heq]
          exact (norm_add_le _ _).trans (add_le_add h1 hs_w))
      rw [classKLExp_def, classKLinear_def] at h_iss
      have hexp_eq : -(η₂ / eps) * t = -(η₂ * t / eps) := by ring
      have hdiv_eq : M_u / (η₂ / eps) =
          (eps * C₀ + eps * signalEssSupNormOn (Icc 0 t) (fun r ↦ toStarNorm q (w r))) / η₂ := by
        dsimp [M_u]; field_simp [heps_pos.ne', hη₂.ne']
      rw [hexp_eq, hdiv_eq] at h_iss
      exact h_iss
    -- Uniform `y` bound `‖toStarNorm q (y s)‖ ≤ M_ybar` on `[0, T_end]`
    have hy_unif : ∀ s ∈ Icc (0 : ℝ) T_end, ‖toStarNorm q (y s)‖ ≤ M_ybar := by
      intro s hs
      have h1 := hy_est s hs
      have hexp_le : Real.exp (-(η₂ * s / eps)) * ‖toStarNorm q (y 0)‖ ≤ δ := by
        have hneg : -(η₂ * s / eps) ≤ 0 := neg_nonpos.mpr (by have := hs.1; positivity)
        calc Real.exp (-(η₂ * s / eps)) * ‖toStarNorm q (y 0)‖
            ≤ 1 * δ := mul_le_mul (Real.exp_le_one_iff.mpr hneg) hy0 (norm_nonneg _) zero_le_one
          _ = δ := one_mul _
      have hw_s : signalEssSupNormOn (Icc 0 s) (fun r ↦ toStarNorm q (w r)) ≤ δ :=
        (signalEssSupNormOn_mono Set.Icc_subset_Ici_self hw_star_top).trans hw_bound
      have hnum : eps * C₀ + eps * signalEssSupNormOn (Icc 0 s) (fun r ↦ toStarNorm q (w r)) ≤
          epsBar * δ + epsBar * C₀ := by
        have h1' : eps * C₀ ≤ epsBar * C₀ := mul_le_mul_of_nonneg_right heps_le_bar hC₀_pos.le
        have h2' : eps * signalEssSupNormOn (Icc 0 s) (fun r ↦ toStarNorm q (w r)) ≤
            epsBar * δ :=
          mul_le_mul heps_le_bar hw_s (signalEssSupNormOn_nonneg _ _) hepsBar.le
        linarith
      have hdiv :
          (eps * C₀ + eps * signalEssSupNormOn (Icc 0 s) (fun r ↦ toStarNorm q (w r))) / η₂ ≤
          (epsBar * δ + epsBar * C₀) / η₂ :=
        div_le_div_of_nonneg_right hnum hη₂.le
      dsimp [M_ybar]
      linarith
    -- Now prove both bounds for every `t ∈ [0, T_end]`
    intro t ht
    refine ⟨?_, ?_⟩
    · -- `x` bound via split at `min ρ t`
      let fShift : ℝ → WithLp ⊤ (Fin n → ℝ) → WithLp ⊤ (Fin n → ℝ) :=
        fun _ z ↦ WithLp.toLp ⊤ (fVec d (z.ofLp + e))
      let xShift : ℝ → WithLp ⊤ (Fin n → ℝ) := fun s ↦ WithLp.toLp ⊤ (x s - e)
      let uShift : ℝ → WithLp ⊤ (Fin n → ℝ) := fun s ↦ WithLp.toLp ⊤ (matG n *ᵥ y s)
      let L_top : (Fin n → ℝ) →L[ℝ] WithLp ⊤ (Fin n → ℝ) :=
        (WithLp.linearEquiv ⊤ ℝ (Fin n → ℝ)).symm.toContinuousLinearMap
      let K_x : ℝ → Fin n → ℝ := fun s ↦ fVec d (x s) + matG n *ᵥ y s
      have hKx_cont : ContinuousOn K_x (Icc 0 t) := by
        have h1 : ContinuousOn (fun s ↦ fVec d (x s)) (Icc 0 t) :=
          (continuous_fVec hd).continuousOn.comp
            (hx_cont_Ici.mono Set.Icc_subset_Ici_self) (mapsTo_univ _ _)
        have h2 : ContinuousOn (fun s ↦ matG n *ᵥ y s) (Icc 0 t) :=
          (Matrix.toLin' (matG n)).toContinuousLinearMap.continuous.comp_continuousOn
            (hy_cont_Ici.mono Set.Icc_subset_Ici_self)
        exact h1.add h2
      have hKx_int : IntegrableOn K_x (Icc 0 t) := hKx_cont.integrableOn_Icc
      have hKx_eq : ∀ τ, L_top (K_x τ) = fShift τ (xShift τ) + uShift τ := by
        intro τ
        ext i
        simp [L_top, K_x, fShift, xShift, uShift]
      have hxShift_sol : ∀ s ∈ Icc (0 : ℝ) t,
          xShift s = xShift 0 + ∫ τ in (0 : ℝ)..s, (fShift τ (xShift τ) + uShift τ) := by
        intro s hs
        have hKx_ii : IntervalIntegrable K_x volume 0 s :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
            (hKx_int.mono_set (Icc_subset_Icc_right hs.2))
        have hcomm := L_top.intervalIntegral_comp_comm hKx_ii
        have hsub : x s - e = (x 0 - e) + ∫ τ in (0 : ℝ)..s, K_x τ := by
          rw [hx_eq s hs.1]
          abel
        have hx_s := congrArg L_top hsub
        rw [map_add, ← hcomm] at hx_s
        change xShift s = xShift 0 + ∫ τ in (0 : ℝ)..s, L_top (K_x τ) at hx_s
        rw [hx_s]
        congr 1
        exact intervalIntegral.integral_congr fun τ _ ↦ hKx_eq τ
      have hxShift_int : IntegrableOn (fun τ ↦ fShift τ (xShift τ) + uShift τ) (Icc 0 t) := by
        have hfun : (fun τ ↦ fShift τ (xShift τ) + uShift τ) = fun τ ↦ L_top (K_x τ) :=
          funext fun τ ↦ (hKx_eq τ).symm
        rw [hfun]
        exact L_top.integrable_comp hKx_int
      let ρ' : ℝ := min ρ t
      have hρ'_nonneg : 0 ≤ ρ' := le_min hρ_pos.le ht.1
      have hρ'_le_t : ρ' ≤ t := min_le_right _ _
      have hρ'_le_ρ : ρ' ≤ ρ := min_le_left _ _
      let M₁ : ℝ := Gnorm * M_ybar
      let M₂ : ℝ := Gnorm *
        (Real.exp (-(η₂ * ρ / eps)) * δ +
          (eps * C₀ + eps * signalEssSupNormOn (Icc 0 t) (fun r ↦ toStarNorm q (w r))) / η₂)
      have hM₁_nonneg : 0 ≤ M₁ := mul_nonneg hG_nonneg hMybar_pos.le
      have hM₂_nonneg : 0 ≤ M₂ :=
        mul_nonneg hG_nonneg
          (add_nonneg (mul_nonneg (Real.exp_nonneg _) hδ.le)
            (div_nonneg
              (add_nonneg (mul_nonneg heps_pos.le hC₀_pos.le)
                (mul_nonneg heps_pos.le (signalEssSupNormOn_nonneg _ _)))
              hη₂.le))
      have hsplit := norm_le_exp_add_split_integral_of_eq_add_intervalIntegral
        (f := fShift) (x := xShift) (u := uShift)
        hη₁ hρ'_nonneg hρ'_le_t hM₁_nonneg hM₂_nonneg
        (fun s _ ↦ differentiable_fVec_shift hd)
        (fun s _ z ↦ logNorm_fderiv_fVec_shift_le hd z)
        (fun s _ ↦ by
          ext i; simp [fShift, fVec_eq_zero_at_equilibrium hd])
        hxShift_int
        hxShift_sol
        (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          have hs_ball : s ∈ Icc (0 : ℝ) T_end := ⟨hs.1, hs.2.trans (hρ'_le_t.trans ht.2)⟩
          exact (norm_top_matG_mulVec_le (y s)).trans
            (mul_le_mul_of_nonneg_left (hy_unif s hs_ball) hG_nonneg))
        (by
          by_cases hρ_lt : ρ < t
          · have hρ'_eq : ρ' = ρ := min_eq_left hρ_lt.le
            rw [hρ'_eq]
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            have hs_ball : s ∈ Icc (0 : ℝ) T_end := ⟨hρ_pos.le.trans hs.1, hs.2.trans ht.2⟩
            have hy_s := hy_est s hs_ball
            have hexp_mono : Real.exp (-(η₂ * s / eps)) * ‖toStarNorm q (y 0)‖ ≤
                Real.exp (-(η₂ * ρ / eps)) * δ := by
              have hmul : η₂ * ρ ≤ η₂ * s := mul_le_mul_of_nonneg_left hs.1 hη₂.le
              have hdiv_le : (η₂ * ρ) / eps ≤ (η₂ * s) / eps :=
                div_le_div_of_nonneg_right hmul heps_pos.le
              have hle_exp : -(η₂ * s / eps) ≤ -(η₂ * ρ / eps) := by linarith
              exact mul_le_mul (Real.exp_le_exp.mpr hle_exp) hy0 (norm_nonneg _) (Real.exp_nonneg _)
            have hw_mono : signalEssSupNormOn (Icc 0 s) (fun r ↦ toStarNorm q (w r)) ≤
                signalEssSupNormOn (Icc 0 t) (fun r ↦ toStarNorm q (w r)) :=
              signalEssSupNormOn_mono (Icc_subset_Icc_right hs.2)
                (eLpNorm_Icc_lt_top_of_eLpNorm_Ici_lt_top le_rfl hw_star_top)
            have hbound_s : ‖toStarNorm q (y s)‖ ≤
                Real.exp (-(η₂ * ρ / eps)) * δ +
                  (eps * C₀ + eps *
                    signalEssSupNormOn (Icc 0 t) (fun r ↦ toStarNorm q (w r))) / η₂ := by
              have hdiv : (eps * C₀ +
                  eps * signalEssSupNormOn (Icc 0 s) (fun r ↦ toStarNorm q (w r))) / η₂ ≤
                  (eps * C₀ +
                    eps * signalEssSupNormOn (Icc 0 t) (fun r ↦ toStarNorm q (w r))) / η₂ :=
                div_le_div_of_nonneg_right (by nlinarith) hη₂.le
              linarith
            exact (norm_top_matG_mulVec_le (y s)).trans
              (mul_le_mul_of_nonneg_left hbound_s hG_nonneg)
          · have hρ'_eq : ρ' = t := min_eq_right (not_lt.mp hρ_lt)
            rw [hρ'_eq]
            have hzero : volume.restrict (Icc t t) = 0 :=
              Measure.restrict_eq_zero.mpr (by simp [Set.Icc_self, measure_singleton])
            rw [hzero]
            simp)
      have hterm1 : ρ' * M₁ ≤ σ / 2 := by
        calc ρ' * M₁ ≤ ρ * M₁ := mul_le_mul_of_nonneg_right hρ'_le_ρ hM₁_nonneg
          _ = ρ * Gnorm * M_ybar := by dsimp [M₁]; ring
          _ ≤ σ / 2 := hρ_bound
      have hexp_ρ_bound : Gnorm * (Real.exp (-(η₂ * ρ / eps)) * δ) ≤ (σ * η₁) / 4 := by
        have hL_ge : -Real.log target ≤ L := le_max_right _ _
        have hratio : L ≤ (η₂ * ρ) / eps := by
          rw [le_div_iff₀ heps_pos]
          have h1 := (le_div_iff₀ hL_pos).mp heps_le_1b
          linarith
        have harg : -(η₂ * ρ / eps) ≤ Real.log target := by
          have : (η₂ * ρ) / eps = η₂ * ρ / eps := rfl
          linarith
        have hexp_le_t : Real.exp (-(η₂ * ρ / eps)) ≤ target := by
          calc Real.exp (-(η₂ * ρ / eps)) ≤ Real.exp (Real.log target) := Real.exp_le_exp.mpr harg
            _ = target := Real.exp_log htarget_pos
        have hG_le : Gnorm ≤ max Gnorm 1 := le_max_left _ _
        have hmax_pos : 0 < max Gnorm 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        calc Gnorm * (Real.exp (-(η₂ * ρ / eps)) * δ)
            ≤ max Gnorm 1 * (target * δ) := by gcongr
          _ = (σ * η₁) / 4 := by
              dsimp [target]; field_simp [hmax_pos.ne', hδ.ne']
      have hC_bound : (Gnorm * (eps * C₀)) / (η₁ * η₂) ≤ σ / 4 := by
        have hG_le : Gnorm ≤ max Gnorm 1 := le_max_left _ _
        have hmax_pos : 0 < max Gnorm 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        calc (Gnorm * (eps * C₀)) / (η₁ * η₂)
            ≤ (max Gnorm 1 * (eps₁a * C₀)) / (η₁ * η₂) := by gcongr
          _ = σ / 4 := by
              dsimp [eps₁a]; field_simp [hη₁.ne', hη₂.ne', hmax_pos.ne', hC₀_pos.ne']
      have hM₂_div : M₂ / η₁ ≤
          (eps * Gnorm * signalEssSupNormOn (Icc 0 t) (fun r ↦ toStarNorm q (w r))) / (η₁ * η₂) +
            σ / 2 := by
        have hdecomp : M₂ / η₁ =
            (Gnorm * (Real.exp (-(η₂ * ρ / eps)) * δ)) / η₁ +
              (Gnorm * (eps * C₀)) / (η₁ * η₂) +
              (eps * Gnorm *
                signalEssSupNormOn (Icc 0 t) (fun r ↦ toStarNorm q (w r))) / (η₁ * η₂) := by
          dsimp [M₂]; field_simp [hη₁.ne', hη₂.ne']; ring
        have h1 : (Gnorm * (Real.exp (-(η₂ * ρ / eps)) * δ)) / η₁ ≤ σ / 4 := by
          rw [div_le_iff₀ hη₁]
          calc Gnorm * (Real.exp (-(η₂ * ρ / eps)) * δ) ≤ (σ * η₁) / 4 := hexp_ρ_bound
            _ = (σ / 4) * η₁ := by ring
        linarith
      have hsub_eq : ∀ z : Fin n → ℝ,
          WithLp.toLp ⊤ z - WithLp.toLp ⊤ e = WithLp.toLp ⊤ (z - e) :=
        fun _ ↦ rfl
      dsimp [xShift] at hsplit
      rw [hsub_eq, hsub_eq] at hsplit
      linarith
    · -- `y` bound
      have hy_t := hy_est t ht
      have hC_y : (eps * C₀) / η₂ ≤ σ := by
        calc (eps * C₀) / η₂ ≤ (eps₂ * C₀) / η₂ := by gcongr
          _ = σ / 2 := by dsimp [eps₂]; field_simp [hη₂.ne', hC₀_pos.ne']
          _ ≤ σ := by linarith
      have hsplit_y :
          (eps * C₀ + eps * signalEssSupNormOn (Icc 0 t) (fun r ↦ toStarNorm q (w r))) / η₂ =
          (eps * C₀) / η₂ +
            (eps * signalEssSupNormOn (Icc 0 t) (fun r ↦ toStarNorm q (w r))) / η₂ := by
        ring
      linarith
  -- Prove `∀ t ≥ 0, ‖WithLp.toLp ⊤ (x t - e)‖ ≤ δx` by contradiction using `IsClosed.csInf_mem`
  have hall_in_ball : ∀ t ≥ 0, ‖WithLp.toLp ⊤ (x t - e)‖ ≤ δx := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ δx ≤ ‖WithLp.toLp ⊤ (x t - e)‖}
    have hS_ne : S.Nonempty := by
      obtain ⟨t₀, ht₀, hgt⟩ := hnot
      exact ⟨t₀, ht₀, hgt.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1⟩
    have hnorm_cont : ContinuousOn (fun t : ℝ ↦ ‖WithLp.toLp ⊤ (x t - e)‖) (Set.Ici 0) :=
      ((WithLp.linearEquiv ⊤ ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.continuous.comp_continuousOn
        (hx_cont_Ici.sub continuousOn_const)).norm
    have hS_closed : IsClosed S := by
      have heq : S = Set.Ici 0 ∩ (Set.Ici 0 ∩ {t : ℝ | δx ≤ ‖WithLp.toLp ⊤ (x t - e)‖}) := by
        ext t; simp [S]
      rw [heq]
      exact isClosed_Ici.inter (hnorm_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici)
    let T : ℝ := sInf S
    have hT_mem : T ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hT_pos : 0 < T := by
      rcases hT_mem.1.eq_or_lt with h0 | hpos
      · have h0_le : ‖WithLp.toLp ⊤ (x 0 - e)‖ ≤ δ := hx0
        have hT_ge := hT_mem.2
        rw [← h0] at hT_ge
        linarith
      · exact hpos
    have h_before : ∀ t ∈ Icc (0 : ℝ) T, ‖WithLp.toLp ⊤ (x t - e)‖ ≤ δx := by
      intro t ht
      rcases ht.2.eq_or_lt with rfl | hlt
      · by_contra hgt
        push Not at hgt
        have hcont_at : ContinuousWithinAt (fun r : ℝ ↦ ‖WithLp.toLp ⊤ (x r - e)‖) (Set.Ici 0) T :=
          hnorm_cont T hT_mem.1
        have hev : ∀ᶠ r in 𝓝[Set.Ici 0] T, δx < ‖WithLp.toLp ⊤ (x r - e)‖ :=
          hcont_at.eventually (Ioi_mem_nhds hgt)
        have hsub_nhds : 𝓝[<] T ≤ 𝓝[Set.Ici 0] T :=
          le_inf nhdsWithin_le_nhds
            (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hT_pos) (fun _ hx ↦ hx.1.le)))
        have hev_lt : ∀ᶠ r in 𝓝[<] T, δx < ‖WithLp.toLp ⊤ (x r - e)‖ :=
          hev.filter_mono hsub_nhds
        obtain ⟨r₀, hr₀_gt, hr₀_ioo⟩ := (hev_lt.and (Ioo_mem_nhdsLT hT_pos)).exists
        have hr₀_mem : r₀ ∈ S := ⟨hr₀_ioo.1.le, hr₀_gt.le⟩
        have hT_le : T ≤ r₀ := csInf_le hS_bdd hr₀_mem
        linarith [hr₀_ioo.2]
      · by_contra hgt
        push Not at hgt
        have ht_mem : t ∈ S := ⟨ht.1, hgt.le⟩
        have hT_le : T ≤ t := csInf_le hS_bdd ht_mem
        linarith
    have hT_bound := (h_on_ball hT_mem.1 h_before T ⟨hT_mem.1, le_rfl⟩).1
    have hexp_le : Real.exp (-η₁ * T) * ‖WithLp.toLp ⊤ (x 0 - e)‖ ≤ δ := by
      calc Real.exp (-η₁ * T) * ‖WithLp.toLp ⊤ (x 0 - e)‖
          ≤ 1 * δ := mul_le_mul
            (Real.exp_le_one_iff.mpr (by nlinarith)) hx0 (norm_nonneg _) zero_le_one
        _ = δ := one_mul _
    have hw_T : signalEssSupNormOn (Icc 0 T) (fun s ↦ toStarNorm q (w s)) ≤ δ :=
      (signalEssSupNormOn_mono Set.Icc_subset_Ici_self hw_star_top).trans hw_bound
    have hw_term :
        (eps * Gnorm * signalEssSupNormOn (Icc 0 T) (fun s ↦ toStarNorm q (w s))) / (η₁ * η₂) ≤
        (epsBar * Gnorm * δ) / (η₁ * η₂) :=
      div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right heps_le_bar hG_nonneg) hw_T
          (signalEssSupNormOn_nonneg _ _) (mul_nonneg hepsBar.le hG_nonneg))
        (by positivity)
    have hT_ge : δx ≤ ‖WithLp.toLp ⊤ (x T - e)‖ := hT_mem.2
    linarith
  intro t ht
  dsimp only [Gnorm] at h_on_ball hall_in_ball
  exact h_on_ball ht (fun s hs ↦ hall_in_ball s hs.1) t ⟨ht, le_rfl⟩

/-- **Theorem 3 (, `\eqref{eq:thmx}`--`\eqref{eq:thmy}`)**:
semi-global stability and explicit overshoot bounds for the interconnected `(x, y)` singular
perturbation system `\eqref{eq:xsys}`--`\eqref{eq:ysys}`. Under Conditions
`\eqref{eq:cntj}`--`\eqref{eq:cntj1}` and `\eqref{eq:conlem2}` (`-k̄_i + 2 ε̄ c (r - 1) < 0`),
there exist Star-norm weights `q > 0` and a boundary-layer contraction rate `η₂ > 0` (from
Proposition 2 ) such that for every pair of positive constants `(δ, σ)`, there is
a threshold `ε^* ∈ (0, ε̄]` so that whenever `max{|x(0) - e|_∞, |y(0)|_*, ‖w‖_{L^∞,*}} ≤ δ` and
`ε ∈ (0, ε^*]`, both `\eqref{eq:thmx}` and `\eqref{eq:thmy}` hold for all `t ≥ 0` on
Carathéodory integral solutions with `L^∞` disturbances `w`. -/
theorem semiGlobal_overshoot_bound {n : ℕ} [NeZero n]
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η₁ c : ℝ}
    (hd : IsContractiveFormation d e η₁ c)
    {kBar : Fin n → ℝ} (hkBar : ∀ i, 1 ≤ kBar i)
    {r : ℕ} (hr : 1 ≤ r) {epsBar : ℝ} (hepsBar : 0 < epsBar)
    (hcon : ∀ i : Fin n, -kBar i + 2 * epsBar * c * ((r : ℝ) - 1) < 0) :
    ∃ (q : Fin (numBlocks n r) → ℝ) (_ : Fact (ValidStarWeights n r q)) (η₂ : ℝ),
      0 < η₂ ∧ ∀ {δ σ : ℝ}, 0 < δ → 0 < σ →
        ∃ epsStar : ℝ, 0 < epsStar ∧ epsStar ≤ epsBar ∧
          ∀ {eps : ℝ}, 0 < eps → eps ≤ epsStar →
            ∀ {w : ℝ → Fin n → ℝ},
              AEStronglyMeasurable w (volume.restrict (Ici 0)) →
              eLpNorm (fun s ↦ WithLp.toLp ⊤ (w s)) ⊤ (volume.restrict (Ici 0)) < ⊤ →
              ∀ {x y : ℝ → Fin n → ℝ},
                ContinuousOn x (Ici 0) →
                ContinuousOn y (Ici 0) →
                (∀ t ≥ 0, x t = x 0 + ∫ s in (0 : ℝ)..t, (fVec d (x s) + matG n *ᵥ y s)) →
                (∀ t ≥ 0, eps • y t = eps • y 0 + ∫ s in (0 : ℝ)..t,
                  (matA kBar r *ᵥ y s -
                    eps • (jacobianH d (x s) *ᵥ (fVec d (x s) + matG n *ᵥ y s)) +
                    eps • w s)) →
                ‖WithLp.toLp ⊤ (x 0 - e)‖ ≤ δ →
                ‖toStarNorm q (y 0)‖ ≤ δ →
                signalEssSupNorm (fun s ↦ toStarNorm q (w s)) ≤ δ →
                ∀ t ≥ 0,
                  ‖WithLp.toLp ⊤ (x t - e)‖ ≤
                    Real.exp (-η₁ * t) * ‖WithLp.toLp ⊤ (x 0 - e)‖ +
                      (eps * ‖gStarToTopCLM n r q‖ *
                        signalEssSupNormOn (Icc 0 t) (fun s ↦ toStarNorm q (w s))) / (η₁ * η₂) +
                      σ ∧
                  ‖toStarNorm q (y t)‖ ≤
                    Real.exp (-(η₂ * t / eps)) * ‖toStarNorm q (y 0)‖ +
                      (eps * signalEssSupNormOn (Icc 0 t) (fun s ↦ toStarNorm q (w s))) / η₂ +
                      σ := by
  obtain ⟨q, hq, η₂, hη₂, hy_contract⟩ :=
    exists_starNorm_contraction_rate hd hkBar hr hepsBar hcon
  exact ⟨q, hq, η₂, hη₂, fun hδ hσ ↦
    semiGlobal_overshoot_bound_of_starNorm hd kBar r hepsBar hη₂ hy_contract hδ hσ⟩

/-- **Corollary 1 (, `\eqref{eq:coro}`)**:
combining Theorem 3 with `|a|_* ≤ √⌈n / r⌉ · q̄ · |a|_∞`, there exists a
constant `c_cor = q̄ ‖G‖_{∞,*} / (η₁ η₂) > 0` (independent of initial set `Ω`, disturbance `w`,
and tolerance `σ`) such that for any bounded initial set `Ω`, `L^∞` disturbance `w`, and `σ > 0`,
for sufficiently small `ε ∈ (0, ε^*]`,
`|x_i(t) - e_i| ≤ |x(0) - e|_∞ + ε · c_cor · √⌈n / r⌉ · ‖w_t‖_{L^∞} + σ`. -/
theorem overshoot_sqrt_ceil_scaling {n : ℕ} [NeZero n]
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η₁ c : ℝ}
    (hd : IsContractiveFormation d e η₁ c)
    {kBar : Fin n → ℝ} (hkBar : ∀ i, 1 ≤ kBar i)
    {r : ℕ} (hr : 1 ≤ r) {epsBar : ℝ} (hepsBar : 0 < epsBar)
    (hcon : ∀ i : Fin n, -kBar i + 2 * epsBar * c * ((r : ℝ) - 1) < 0) :
    ∃ cCor : ℝ, 0 < cCor ∧
      ∀ {Ω : Set ((Fin n → ℝ) × (Fin n → ℝ))} (_ : Bornology.IsBounded Ω)
        {w : ℝ → Fin n → ℝ},
        AEStronglyMeasurable w (volume.restrict (Ici 0)) →
        eLpNorm (fun s ↦ WithLp.toLp ⊤ (w s)) ⊤ (volume.restrict (Ici 0)) < ⊤ →
        ∀ {σ : ℝ}, 0 < σ →
          ∃ epsStar : ℝ, 0 < epsStar ∧ epsStar ≤ epsBar ∧
            ∀ {eps : ℝ}, 0 < eps → eps ≤ epsStar →
              ∀ {x y : ℝ → Fin n → ℝ},
                (x 0, y 0) ∈ Ω →
                ContinuousOn x (Ici 0) →
                ContinuousOn y (Ici 0) →
                (∀ t ≥ 0, x t = x 0 + ∫ s in (0 : ℝ)..t, (fVec d (x s) + matG n *ᵥ y s)) →
                (∀ t ≥ 0, eps • y t = eps • y 0 + ∫ s in (0 : ℝ)..t,
                  (matA kBar r *ᵥ y s -
                    eps • (jacobianH d (x s) *ᵥ (fVec d (x s) + matG n *ᵥ y s)) +
                    eps • w s)) →
                ∀ (t : ℝ), 0 ≤ t → ∀ (i : Fin n),
                  |x t i - e i| ≤
                    ‖WithLp.toLp ⊤ (x 0 - e)‖ +
                      eps * cCor * Real.sqrt (numBlocks n r) *
                        signalEssSupNormOn (Icc 0 t) (fun s ↦ WithLp.toLp ⊤ (w s)) + σ := by
  obtain ⟨q, hq, η₂, hη₂, hmain⟩ :=
    semiGlobal_overshoot_bound hd hkBar hr hepsBar hcon
  let qBar : ℝ := Finset.univ.sup' ⟨⟨0, numBlocks_pos hr⟩, Finset.mem_univ _⟩ q
  let cCor : ℝ := (qBar * ‖gStarToTopCLM n r q‖) / (η₁ * η₂)
  have hη₁ := hd.eta_pos
  have hqBar_pos : 0 < qBar :=
    lt_of_lt_of_le (hq.out.2 ⟨0, numBlocks_pos hr⟩) (Finset.le_sup' q (Finset.mem_univ _))
  have hG_pos : 0 < ‖gStarToTopCLM n r q‖ := by
    by_contra hle
    have h0 : gStarToTopCLM n r q = 0 := norm_le_zero_iff.mp (not_lt.mp hle)
    let e0 : Fin n → ℝ := fun j ↦ if j.1 = 0 then 1 else 0
    have hev := congrFun (congrArg WithLp.ofLp (congrFun (DFunLike.ext'_iff.mp h0)
      (toStarNorm q e0))) ⟨0, NeZero.pos n⟩
    change (matG n *ᵥ e0) ⟨0, NeZero.pos n⟩ = 0 at hev
    simp [matG_apply, Matrix.mulVec, dotProduct, e0] at hev
  have hcCor_pos : 0 < cCor := by dsimp [cCor]; positivity
  refine ⟨cCor, hcCor_pos, ?_⟩
  intro Ω hΩ w hw_meas hw_top σ hσ
  obtain ⟨R₀, hR₀⟩ := hΩ.exists_norm_le
  let R : ℝ := max R₀ 0 + ‖e‖
  have hR_nonneg : 0 ≤ R := add_nonneg (le_max_right _ _) (norm_nonneg _)
  let Wnorm : ℝ := signalEssSupNorm (fun s ↦ WithLp.toLp ⊤ (w s))
  let δ : ℝ := max 1 (max R (Real.sqrt (numBlocks n r) * qBar * max R Wnorm))
  have hδ_pos : 0 < δ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hw_star_meas : AEStronglyMeasurable (fun s ↦ toStarNorm q (w s))
      (volume.restrict (Ici 0)) :=
    (toStarNorm q).toContinuousLinearMap.continuous.comp_aestronglyMeasurable hw_meas
  have hw_star_le_W : signalEssSupNorm (fun s ↦ toStarNorm q (w s)) ≤
      Real.sqrt (numBlocks n r) * qBar * Wnorm := by
    have hcomp := signalEssSupNormOn_comp_le_of_norm_le (S := Ici (0 : ℝ))
      (u := fun s ↦ WithLp.toLp ⊤ (w s))
      (g := fun v : WithLp ⊤ (Fin n → ℝ) ↦ toStarNorm q v.ofLp)
      (mul_nonneg (Real.sqrt_nonneg _) hqBar_pos.le)
      hw_star_meas
      (fun v ↦ by simpa only [WithLp.toLp_ofLp] using
        norm_toStarNorm_le_sqrt_mul_top (n := n) (r := r) (q := q) v.ofLp)
      hw_top
    exact hcomp
  obtain ⟨epsStar, hepsStar_pos, hepsStar_le, hbound⟩ := hmain hδ_pos hσ
  refine ⟨epsStar, hepsStar_pos, hepsStar_le, ?_⟩
  intro eps heps_pos heps_le x y hxy0 hx_cont hy_cont hx_eq hy_eq t ht i
  have hx0 : ‖WithLp.toLp ⊤ (x 0 - e)‖ ≤ δ := by
    have h1 : ‖x 0‖ ≤ R₀ := (norm_fst_le (x 0, y 0)).trans (hR₀ (x 0, y 0) hxy0)
    have h2 : ‖WithLp.toLp ⊤ (x 0 - e)‖ ≤ R := by
      rw [PiLp.norm_toLp]
      exact (norm_sub_le _ _).trans (add_le_add (h1.trans (le_max_left _ _)) le_rfl)
    exact h2.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hy0 : ‖toStarNorm q (y 0)‖ ≤ δ := by
    have h1 : ‖y 0‖ ≤ R₀ := (norm_snd_le (x 0, y 0)).trans (hR₀ (x 0, y 0) hxy0)
    have h2 : ‖WithLp.toLp ⊤ (y 0)‖ ≤ R := by
      rw [PiLp.norm_toLp]
      exact h1.trans ((le_max_left _ _).trans (le_add_of_nonneg_right (norm_nonneg _)))
    have h3 : ‖toStarNorm q (y 0)‖ ≤ Real.sqrt (numBlocks n r) * qBar * R :=
      (norm_toStarNorm_le_sqrt_mul_top (n := n) (r := r) (q := q) (y 0)).trans
        (mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.sqrt_nonneg _) hqBar_pos.le))
    have h4 : Real.sqrt (numBlocks n r) * qBar * R ≤
        Real.sqrt (numBlocks n r) * qBar * max R Wnorm :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (Real.sqrt_nonneg _) hqBar_pos.le)
    exact h3.trans (h4.trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hw_star_δ : signalEssSupNorm (fun s ↦ toStarNorm q (w s)) ≤ δ := by
    have h1 : Real.sqrt (numBlocks n r) * qBar * Wnorm ≤
        Real.sqrt (numBlocks n r) * qBar * max R Wnorm :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg (Real.sqrt_nonneg _) hqBar_pos.le)
    exact hw_star_le_W.trans (h1.trans ((le_max_right _ _).trans (le_max_right _ _)))
  have h1 := (hbound heps_pos heps_le hw_meas hw_top hx_cont hy_cont hx_eq hy_eq
    hx0 hy0 hw_star_δ t ht).1
  have hcoord : |x t i - e i| ≤ ‖WithLp.toLp ⊤ (x t - e)‖ := by
    rw [PiLp.norm_toLp]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x t - e) i
  have hexp_le : Real.exp (-η₁ * t) * ‖WithLp.toLp ⊤ (x 0 - e)‖ ≤
      ‖WithLp.toLp ⊤ (x 0 - e)‖ := by
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  have hw_star_le : signalEssSupNormOn (Icc 0 t) (fun s ↦ toStarNorm q (w s)) ≤
      Real.sqrt (numBlocks n r) * qBar *
        signalEssSupNormOn (Icc 0 t) (fun s ↦ WithLp.toLp ⊤ (w s)) := by
    have hw_top_Icc :
        eLpNorm (fun s ↦ WithLp.toLp ⊤ (w s)) ⊤ (volume.restrict (Icc 0 t)) < ⊤ :=
      eLpNorm_Icc_lt_top_of_eLpNorm_Ici_lt_top le_rfl hw_top
    have hw_star_meas_Icc : AEStronglyMeasurable (fun s ↦ toStarNorm q (w s))
        (volume.restrict (Icc 0 t)) :=
      hw_star_meas.mono_measure (Measure.restrict_mono Set.Icc_subset_Ici_self le_rfl)
    exact signalEssSupNormOn_comp_le_of_norm_le (S := Icc (0 : ℝ) t)
      (u := fun s ↦ WithLp.toLp ⊤ (w s))
      (g := fun v : WithLp ⊤ (Fin n → ℝ) ↦ toStarNorm q v.ofLp)
      (mul_nonneg (Real.sqrt_nonneg _) hqBar_pos.le)
      hw_star_meas_Icc
      (fun v ↦ by simpa only [WithLp.toLp_ofLp] using
        norm_toStarNorm_le_sqrt_mul_top (n := n) (r := r) (q := q) v.ofLp)
      hw_top_Icc
  have hG_nn : 0 ≤ ‖gStarToTopCLM n r q‖ := norm_nonneg _
  have hterm_le : (eps * ‖gStarToTopCLM n r q‖ *
      signalEssSupNormOn (Icc 0 t) (fun s ↦ toStarNorm q (w s))) / (η₁ * η₂) ≤
      eps * cCor * Real.sqrt (numBlocks n r) *
        signalEssSupNormOn (Icc 0 t) (fun s ↦ WithLp.toLp ⊤ (w s)) := by
    have hnum : eps * ‖gStarToTopCLM n r q‖ *
        signalEssSupNormOn (Icc 0 t) (fun s ↦ toStarNorm q (w s)) ≤
        eps * ‖gStarToTopCLM n r q‖ *
          (Real.sqrt (numBlocks n r) * qBar *
            signalEssSupNormOn (Icc 0 t) (fun s ↦ WithLp.toLp ⊤ (w s))) :=
      mul_le_mul_of_nonneg_left hw_star_le (by positivity)
    calc (eps * ‖gStarToTopCLM n r q‖ *
            signalEssSupNormOn (Icc 0 t) (fun s ↦ toStarNorm q (w s))) / (η₁ * η₂)
        ≤ (eps * ‖gStarToTopCLM n r q‖ *
            (Real.sqrt (numBlocks n r) * qBar *
              signalEssSupNormOn (Icc 0 t) (fun s ↦ WithLp.toLp ⊤ (w s)))) / (η₁ * η₂) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = eps * cCor * Real.sqrt (numBlocks n r) *
            signalEssSupNormOn (Icc 0 t) (fun s ↦ WithLp.toLp ⊤ (w s)) := by
          dsimp [cCor]; ring
  linarith

end Theorem3AndCorollary1

section Section6NonlinearWitness

private lemma hasDerivAt_tanh_real (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have heq : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc).congr_deriv ?_
  field_simp [hc]

/-- Section 6 nonlinear formation mapping:
`d_i(a, b) = ℓ_i tanh(ℓ_i^p (a - e_i) - ℓ_i^f (b - e_{i+1})) + b_i (a - e_i)`
(with `ℓ_i^f = 0` at the last vehicle `i = n - 1` so `d_n` depends only on `x_n`). -/
@[expose] noncomputable def tanhLinearMap {n : ℕ} (ℓ ℓp ℓf bGain e : Fin n → ℝ)
    (i : Fin n) (a b : ℝ) : ℝ :=
  let lf := if i.1 + 1 < n then ℓf i else 0
  ℓ i * Real.tanh (ℓp i * (a - e i) - lf * (b - nextCoord e i)) + bGain i * (a - e i)

/-- **Section 6 nonlinear witness**: for positive parameters satisfying
`ℓ_i > 0`, `ℓ_i^p > 0`, `ℓ_i^f > 0`, `b_i > 0`, and `ℓ_i^p ≥ ℓ_i^f`, the nonlinear formation
`tanhLinearMap` satisfies `IsContractiveFormation` with `η₁ = min_i b_i` and
`c = max_i (ℓ_i * max(ℓ_i^p, ℓ_i^f) + b_i)`. In particular, the Section 6 simulation gains
`ℓ_i = 0.5`, `ℓ_i^p = 0.18`, `ℓ_i^f = 0.18`, `b_i = 0.1` satisfy `IsContractiveFormation`
with `η₁ = 0.1` and `c = 0.19`. -/
private lemma dPartial₁_tanhLinearMap {n : ℕ} (ℓ ℓp ℓf bGain e : Fin n → ℝ)
    (i : Fin n) (a b : ℝ) :
    dPartial₁ (tanhLinearMap ℓ ℓp ℓf bGain e) i a b =
      ℓ i * (1 - Real.tanh (ℓp i * (a - e i) -
        (if i.1 + 1 < n then ℓf i else 0) * (b - nextCoord e i)) ^ 2) * ℓp i + bGain i := by
  have harg : HasDerivAt (fun u ↦ ℓp i * (u - e i) -
      (if i.1 + 1 < n then ℓf i else 0) * (b - nextCoord e i)) (ℓp i) a := by
    simpa using (((hasDerivAt_id a).sub_const (e i)).const_mul (ℓp i)).sub_const
      ((if i.1 + 1 < n then ℓf i else 0) * (b - nextCoord e i))
  have hd1 : HasDerivAt (fun u ↦ tanhLinearMap ℓ ℓp ℓf bGain e i u b)
      (ℓ i * (1 - Real.tanh (ℓp i * (a - e i) -
        (if i.1 + 1 < n then ℓf i else 0) * (b - nextCoord e i)) ^ 2) * ℓp i + bGain i) a := by
    dsimp [tanhLinearMap]
    refine ((((hasDerivAt_tanh_real _).comp a harg).const_mul (ℓ i)).add
      (((hasDerivAt_id a).sub_const (e i)).const_mul (bGain i))).congr_deriv ?_
    ring
  rw [dPartial₁_def, hd1.deriv]

private lemma dPartial₂_tanhLinearMap {n : ℕ} (ℓ ℓp ℓf bGain e : Fin n → ℝ)
    (i : Fin n) (a b : ℝ) :
    dPartial₂ (tanhLinearMap ℓ ℓp ℓf bGain e) i a b =
      -(ℓ i * (1 - Real.tanh (ℓp i * (a - e i) -
        (if i.1 + 1 < n then ℓf i else 0) * (b - nextCoord e i)) ^ 2) *
        (if i.1 + 1 < n then ℓf i else 0)) := by
  have harg : HasDerivAt (fun w ↦ ℓp i * (a - e i) -
      (if i.1 + 1 < n then ℓf i else 0) * (w - nextCoord e i))
      (-(if i.1 + 1 < n then ℓf i else 0)) b := by
    refine ((hasDerivAt_const b (ℓp i * (a - e i))).sub
      (((hasDerivAt_id b).sub_const (nextCoord e i)).const_mul
        (if i.1 + 1 < n then ℓf i else 0))).congr_deriv ?_
    simp
  have hd2 : HasDerivAt (fun w ↦ tanhLinearMap ℓ ℓp ℓf bGain e i a w)
      (-(ℓ i * (1 - Real.tanh (ℓp i * (a - e i) -
        (if i.1 + 1 < n then ℓf i else 0) * (b - nextCoord e i)) ^ 2) *
        (if i.1 + 1 < n then ℓf i else 0))) b := by
    dsimp [tanhLinearMap]
    refine ((((hasDerivAt_tanh_real _).comp b harg).const_mul (ℓ i)).add_const _).congr_deriv ?_
    ring
  rw [dPartial₂_def, hd2.deriv]

theorem tanhLinearFormation_isContractiveFormation {n : ℕ} [NeZero n]
    {ℓ ℓp ℓf bGain e : Fin n → ℝ}
    (hℓ : ∀ i, 0 < ℓ i) (hℓp : ∀ i, 0 < ℓp i) (hℓf : ∀ i, 0 < ℓf i)
    (hb : ∀ i, 0 < bGain i) (hdom : ∀ i, ℓf i ≤ ℓp i) :
    IsContractiveFormation (tanhLinearMap ℓ ℓp ℓf bGain e) e
      (Finset.univ.inf' Finset.univ_nonempty bGain)
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ℓ i * ℓp i + bGain i) where
  eta_pos := by rw [Finset.lt_inf'_iff]; exact fun i _ ↦ hb i
  c_pos := by
    have h0 := hb ⟨0, NeZero.pos n⟩
    have h1 := hℓ ⟨0, NeZero.pos n⟩
    have h2 := hℓp ⟨0, NeZero.pos n⟩
    have hle := Finset.le_sup' (fun i ↦ ℓ i * ℓp i + bGain i)
      (Finset.mem_univ ⟨0, NeZero.pos n⟩)
    nlinarith
  eq_zero i := by
    simp [tanhLinearMap]
  diff i := by
    change Differentiable ℝ (fun p : ℝ × ℝ ↦
      ℓ i * Real.tanh (ℓp i * (p.1 - e i) - (if i.1 + 1 < n then ℓf i else 0) *
        (p.2 - nextCoord e i)) + bGain i * (p.1 - e i))
    have harg : Differentiable ℝ (fun p : ℝ × ℝ ↦
        ℓp i * (p.1 - e i) - (if i.1 + 1 < n then ℓf i else 0) * (p.2 - nextCoord e i)) := by
      fun_prop
    have htanh : Differentiable ℝ Real.tanh := fun x ↦ (hasDerivAt_tanh_real x).differentiableAt
    exact (differentiable_const (ℓ i) |>.mul (htanh.comp harg)).add
      (differentiable_const (bGain i) |>.mul (differentiable_fst.sub (differentiable_const _)))
  cont_partial₁ i := by
    have hfun : (fun p : ℝ × ℝ ↦ dPartial₁ (tanhLinearMap ℓ ℓp ℓf bGain e) i p.1 p.2) =
        fun p : ℝ × ℝ ↦ ℓ i * (1 - Real.tanh (ℓp i * (p.1 - e i) -
          (if i.1 + 1 < n then ℓf i else 0) * (p.2 - nextCoord e i)) ^ 2) * ℓp i + bGain i :=
      funext fun p ↦ dPartial₁_tanhLinearMap ℓ ℓp ℓf bGain e i p.1 p.2
    rw [hfun]
    have htanh_cont : Continuous Real.tanh :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_tanh_real x).continuousAt
    fun_prop
  cont_partial₂ i := by
    have hfun : (fun p : ℝ × ℝ ↦ dPartial₂ (tanhLinearMap ℓ ℓp ℓf bGain e) i p.1 p.2) =
        fun p : ℝ × ℝ ↦ -(ℓ i * (1 - Real.tanh (ℓp i * (p.1 - e i) -
          (if i.1 + 1 < n then ℓf i else 0) * (p.2 - nextCoord e i)) ^ 2) *
          (if i.1 + 1 < n then ℓf i else 0)) :=
      funext fun p ↦ dPartial₂_tanhLinearMap ℓ ℓp ℓf bGain e i p.1 p.2
    rw [hfun]
    have htanh_cont : Continuous Real.tanh :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_tanh_real x).continuousAt
    fun_prop
  last_indep i hi a b := by
    have hnot : ¬i.1 + 1 < n := by omega
    simp [tanhLinearMap, hnot]
  partial₁_pos i a b := by
    rw [dPartial₁_tanhLinearMap]
    set s := 1 - Real.tanh (ℓp i * (a - e i) -
      (if i.1 + 1 < n then ℓf i else 0) * (b - nextCoord e i)) ^ 2
    have hs_pos : 0 < s := sub_pos.mpr (Real.tanh_sq_lt_one _)
    have hℓ_pos := hℓ i; have hℓp_pos := hℓp i; have hb_pos := hb i
    have hprod : 0 ≤ ℓ i * s * ℓp i := by positivity
    linarith
  partial₂_neg i hi a b := by
    rw [dPartial₂_tanhLinearMap]
    simp only [hi, ↓reduceIte]
    set s := 1 - Real.tanh (ℓp i * (a - e i) - ℓf i * (b - nextCoord e i)) ^ 2
    have hs_pos : 0 < s := sub_pos.mpr (Real.tanh_sq_lt_one _)
    have hℓ_pos := hℓ i; have hℓf_pos := hℓf i
    have hprod : 0 < ℓ i * s * ℓf i := by positivity
    linarith
  sum_ge i a b := by
    rw [dPartial₁_tanhLinearMap, dPartial₂_tanhLinearMap]
    set s := 1 - Real.tanh (ℓp i * (a - e i) -
      (if i.1 + 1 < n then ℓf i else 0) * (b - nextCoord e i)) ^ 2
    have hs_pos : 0 < s := sub_pos.mpr (Real.tanh_sq_lt_one _)
    have hb_ge : Finset.univ.inf' Finset.univ_nonempty bGain ≤ bGain i :=
      Finset.inf'_le bGain (Finset.mem_univ i)
    have hℓ_pos := hℓ i
    have hdiff_nn : 0 ≤ ℓp i - (if i.1 + 1 < n then ℓf i else 0) := by
      split_ifs
      · linarith [hdom i]
      · linarith [hℓp i]
    have hprod : 0 ≤ ℓ i * s * (ℓp i - (if i.1 + 1 < n then ℓf i else 0)) := by positivity
    linarith
  partial₁_abs_le i a b := by
    rw [dPartial₁_tanhLinearMap]
    set s := 1 - Real.tanh (ℓp i * (a - e i) -
      (if i.1 + 1 < n then ℓf i else 0) * (b - nextCoord e i)) ^ 2
    have hs_pos : 0 < s := sub_pos.mpr (Real.tanh_sq_lt_one _)
    have hs_le : s ≤ 1 := sub_le_self _ (sq_nonneg _)
    have hle_sup := Finset.le_sup' (fun j ↦ ℓ j * ℓp j + bGain j) (Finset.mem_univ i)
    have hℓ_pos := hℓ i; have hℓp_pos := hℓp i; have hb_pos := hb i
    have hprod_nn : 0 ≤ ℓ i * s * ℓp i := by positivity
    have hprod_le : ℓ i * s * ℓp i ≤ ℓ i * ℓp i := by
      calc ℓ i * s * ℓp i ≤ ℓ i * 1 * ℓp i :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le hℓ_pos.le) hℓp_pos.le
        _ = ℓ i * ℓp i := by ring
    rw [abs_le]; constructor <;> linarith
  partial₂_abs_le i a b := by
    rw [dPartial₂_tanhLinearMap]
    set s := 1 - Real.tanh (ℓp i * (a - e i) -
      (if i.1 + 1 < n then ℓf i else 0) * (b - nextCoord e i)) ^ 2
    have hs_pos : 0 < s := sub_pos.mpr (Real.tanh_sq_lt_one _)
    have hs_le : s ≤ 1 := sub_le_self _ (sq_nonneg _)
    have hle_sup := Finset.le_sup' (fun j ↦ ℓ j * ℓp j + bGain j) (Finset.mem_univ i)
    have hℓ_pos := hℓ i; have hℓp_pos := hℓp i; have hℓf_pos := hℓf i
    have hb_pos := hb i; have hdom_i := hdom i
    have hnonneg : 0 ≤ ℓ i * ℓp i + bGain i := by positivity
    split_ifs with hlt
    · have hprod_nn : 0 ≤ ℓ i * s * ℓf i := by positivity
      have hprod_le : ℓ i * s * ℓf i ≤ ℓ i * ℓp i := by
        calc ℓ i * s * ℓf i ≤ ℓ i * 1 * ℓf i :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le hℓ_pos.le) hℓf_pos.le
          _ = ℓ i * ℓf i := by ring
          _ ≤ ℓ i * ℓp i := mul_le_mul_of_nonneg_left hdom_i hℓ_pos.le
      rw [abs_le]; constructor <;> linarith
    · simp only [mul_zero, neg_zero, abs_zero]
      linarith

end Section6NonlinearWitness

end Papers.arxiv_2212_07927
