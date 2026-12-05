module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cai, Zhuoran Yang, Zhaoran Wang,
   "Reinforcement Learning from Partial Observation: Linear Function Approximation with Provable
   Sample Efficiency", arXiv:2204.09787 (v1), https://arxiv.org/abs/2204.09787. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09787.RegretTransformMix

import Papers.arxiv_2204_09787.RegretTransformEmission
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Single-Action-Pair Regret Transformation Bound

This module proves `single_action_pair_bound`, bounding the single-action-pair state-marginal
observation integral by the $L^1$ discrepancy of $\mathbb{V}^\theta_{h, a'}$
(`appendix.tex:1772-1833`, `arXiv:2204.09787v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_09787.EpisodicPOMDP.single_action_pair_bound`: per-pair $(a, a')$ bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09787

open MeasureTheory Filter Finset Set
open scoped BigOperators ENNReal NNReal EpisodicPOMDP

namespace EpisodicPOMDP

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (M : EpisodicPOMDP S O A Θ)

lemma single_action_pair_bound [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (πBar : MixingPolicy O A) {m' : ℕ} (hmH : m' + 2 ≤ M.H) (a a' : A) :
    Integrable (fun s : S ↦ M.mixStateMarg πBar (m' + 1) s * ∫ p : O × O, |∫ o : O,
        (M.bridgeKernelB A2 θ (m' + 2) a' o p.1 p.2 -
          M.bridgeKernelB A2 M.thetaStar (m' + 2) a' o p.1 p.2) *
          M.obsGivenPrevState M.thetaStar (m' + 1) a s o ∂M.μO| ∂(M.μO.prod M.μO)) M.μS ∧
    ∫ s : S, M.mixStateMarg πBar (m' + 1) s * ∫ p : O × O, |∫ o : O,
        (M.bridgeKernelB A2 θ (m' + 2) a' o p.1 p.2 -
          M.bridgeKernelB A2 M.thetaStar (m' + 2) a' o p.1 p.2) *
          M.obsGivenPrevState M.thetaStar (m' + 1) a s o ∂M.μO| ∂(M.μO.prod M.μO) ∂M.μS ≤
      A2.γ * ∫ x : O × O × O, |M.vOp A2 θ (m' + 2) a'
        (M.obsTripleMix M.thetaStar πBar (m' + 2) a a') x -
        M.obsTripleMix M.thetaStar πBar (m' + 2) a a' x| ∂M.muO3 := by
  let ΔB : O → O → O → ℝ := fun o o₁ o₂ ↦
    M.bridgeKernelB A2 θ (m' + 2) a' o o₁ o₂ - M.bridgeKernelB A2 M.thetaStar (m' + 2) a' o o₁ o₂
  let ρ := M.obsTripleMix M.thetaStar πBar (m' + 2) a a'
  let num := M.mixStateNextObs πBar (m' + 1) a
  let em : O × O → ℝ := fun q ↦ M.emissionFun M.thetaStar (m' + 1) (fun s' ↦ num s' q.2) q.1
  have hm_num := M.measurable_mixStateNextObs A1 πBar (m := m' + 1) (by omega) a
  have hm_em : Measurable em := by
    rw [show em = fun q ↦ ∫ s', M.emitDensity M.thetaStar (m' + 1) q.1 s' * num s' q.2 ∂M.μS from
      funext fun _ ↦ M.emissionFun_apply ..]
    exact (((M.measurable_emit M.thetaStar (m' + 1)).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hm_num.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).stronglyMeasurable
      |>.integral_prod_right'.measurable
  have hem_nn : ∀ q, 0 ≤ em q := fun q ↦ by
    dsimp [em]; rw [M.emissionFun_apply]
    exact integral_nonneg fun s' ↦ mul_nonneg (M.emit_nonneg ..)
      (M.mixStateNextObs_nonneg A1 πBar (by omega) a s' q.2)
  have hem_lint : ∫⁻ q : O × O, ENNReal.ofReal (em q) ∂(M.μO.prod M.μO) = 1 := by
    have hmp : MeasurePreserving (MeasurableEquiv.prodAssoc : (O × O) × O ≃ᵐ O × O × O)
        ((M.μO.prod M.μO).prod M.μO) M.muO3 := by
      rw [muO3_def]; exact MeasureTheory.measurePreserving_prodAssoc M.μO M.μO M.μO
    have hρ_a : Integrable (fun q : (O × O) × O ↦ ρ (q.1.1, q.1.2, q.2))
        ((M.μO.prod M.μO).prod M.μO) :=
      (hmp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr
        (M.integrable_obsTripleMix A1 (by omega) hmH a a' πBar)
    have hmarg : ∫ p : O × O, ∫ o₃, ρ (p.1, p.2, o₃) ∂M.μO ∂(M.μO.prod M.μO) = 1 := by
      rw [← integral_prod _ hρ_a]
      change ∫ q, ρ (MeasurableEquiv.prodAssoc q) ∂((M.μO.prod M.μO).prod M.μO) = 1
      rw [hmp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding ρ]
      exact M.integral_obsTripleMix A1 (by omega) hmH a a' πBar
    have hem_int : Integrable em (M.μO.prod M.μO) := hρ_a.integral_prod_left.congr
      ((M.emissionFun_mixStateNextObs_ae A1 πBar hmH a a').mono fun _ h ↦ h.symm)
    rw [← ofReal_integral_eq_lintegral_ofReal hem_int (ae_of_all _ hem_nn),
      integral_congr_ae (M.emissionFun_mixStateNextObs_ae A1 πBar hmH a a'), hmarg,
        ENNReal.ofReal_one]
  let F : ((O × O) × S) × O → ℝ := fun q ↦ ΔB q.2 q.1.1.1 q.1.1.2 * num q.1.2 q.2
  have hm_ΔB : Measurable (fun q : O × O × O ↦ ΔB q.1 q.2.1 q.2.2) :=
    (M.measurable_bridgeKernelB A2 θ (m' + 2) a').sub
      (M.measurable_bridgeKernelB A2 M.thetaStar (m' + 2) a')
  have hm_F : Measurable F :=
    (hm_ΔB.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
      (hm_num.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hF_int : Integrable F (((M.μO.prod M.μO).prod M.μS).prod M.μO) := by
    refine ⟨hm_F.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, MeasureTheory.lintegral_prod_symm _ hm_F.eNorm.aemeasurable]
    have hbound : ∫⁻ o, ∫⁻ ps : (O × O) × S, ‖F (ps, o)‖ₑ ∂((M.μO.prod M.μO).prod M.μS) ∂M.μO ≤
        ∫⁻ o, ENNReal.ofReal (2 * A2.γ) * ∫⁻ s, ENNReal.ofReal (num s o) ∂M.μS ∂M.μO := by
      refine lintegral_mono fun o ↦ ?_
      have hm_ps : Measurable (fun ps : (O × O) × S ↦ ‖F (ps, o)‖ₑ) :=
        hm_F.eNorm.comp (measurable_id.prodMk measurable_const)
      rw [MeasureTheory.lintegral_prod_symm _ hm_ps.aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun s ↦ ?_
      rw [show (fun p : O × O ↦ ‖F ((p, s), o)‖ₑ) = fun p ↦
            ENNReal.ofReal |ΔB o p.1 p.2| * ENNReal.ofReal (num s o) from funext fun _ ↦ by
          dsimp [F]; rw [Real.eNorm_eq_ofReal_abs, abs_mul,
            abs_of_nonneg (M.mixStateNextObs_nonneg A1 πBar (by omega) a s o),
            ENNReal.ofReal_mul (abs_nonneg _)],
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_of_nonneg_right
        (M.lintegral_abs_bridgeKernelB_diff_le A2 θ M.thetaStar (m' + 2) a' o) zero_le
    refine hbound.trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← MeasureTheory.lintegral_prod_symm _ hm_num.ennreal_ofReal.aemeasurable,
      M.lintegral_mixStateNextObs A1 πBar (m := m' + 1) (by omega) a, mul_one]
    exact ENNReal.ofReal_lt_top
  let absF : (O × O) × S → ℝ := fun ps ↦ |∫ o, F (ps, o) ∂M.μO|
  have habsF_int : Integrable absF ((M.μO.prod M.μO).prod M.μS) := hF_int.integral_prod_left.abs
  have hpush : ∀ s : S, M.mixStateMarg πBar (m' + 1) s * ∫ p : O × O, |∫ o, ΔB o p.1 p.2 *
        M.obsGivenPrevState M.thetaStar (m' + 1) a s o ∂M.μO| ∂(M.μO.prod M.μO) =
      ∫ p : O × O, absF (p, s) ∂(M.μO.prod M.μO) := fun s ↦ by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only
    have hnn := M.mixStateMarg_nonneg A1 πBar (m := m' + 1) (by omega) s
    rw [← abs_of_nonneg hnn, ← abs_mul, ← integral_const_mul]
    congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp [F, num]; rw [M.mixStateNextObs_eq_mul]; ring)
  refine ⟨habsF_int.integral_prod_right.congr (ae_of_all _ fun s ↦ (hpush s).symm), ?_⟩
  let H : ((O × O) × S) × (O × O) → ℝ := fun q ↦
    ΔB q.2.2 q.1.1.1 q.1.1.2 * A2.Z M.thetaStar (m' + 1) q.1.2 q.2.1 * em q.2
  have hm_H : Measurable H :=
    ((hm_ΔB.comp ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_fst))).mul
      ((A2.measurable_Z M.thetaStar (m' + 1)).comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))).mul
      (hm_em.comp measurable_snd)
  have hH_int : Integrable H (((M.μO.prod M.μO).prod M.μS).prod (M.μO.prod M.μO)) := by
    refine ⟨hm_H.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, MeasureTheory.lintegral_prod_symm _ hm_H.eNorm.aemeasurable]
    have hZ_lint : ∀ o', ∫⁻ s, ENNReal.ofReal |A2.Z M.thetaStar (m' + 1) s o'| ∂M.μS ≤
        ENNReal.ofReal A2.γ := fun o' ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (A2.integrable_Z_left M.thetaStar (m' + 1) o').abs
        (ae_of_all _ fun _ ↦ abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (A2.l1_Z_le M.thetaStar (m' + 1) o')
    have hoo : ∀ oo : O × O, ∫⁻ ps : (O × O) × S, ‖H (ps, oo)‖ₑ ∂((M.μO.prod M.μO).prod M.μS) ≤
        ENNReal.ofReal (2 * A2.γ) * (ENNReal.ofReal A2.γ * ENNReal.ofReal (em oo)) := fun oo ↦ by
      have hm_ps : Measurable (fun ps : (O × O) × S ↦ ‖H (ps, oo)‖ₑ) :=
        hm_H.eNorm.comp (measurable_id.prodMk measurable_const)
      rw [MeasureTheory.lintegral_prod _ hm_ps.aemeasurable]
      refine (lintegral_mono fun p ↦ ?_).trans (by
        rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ENNReal.ofReal_ne_top)]
        exact mul_le_mul_of_nonneg_right
          (M.lintegral_abs_bridgeKernelB_diff_le A2 θ M.thetaStar (m' + 2) a' oo.2) zero_le)
      rw [show (fun s ↦ ‖H ((p, s), oo)‖ₑ) = fun s ↦ ENNReal.ofReal |ΔB oo.2 p.1 p.2| *
            (ENNReal.ofReal |A2.Z M.thetaStar (m' + 1) s oo.1| * ENNReal.ofReal (em oo)) from
          funext fun _ ↦ by
            dsimp [H]; rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_of_nonneg (hem_nn oo),
              ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
              ENNReal.ofReal_mul (abs_nonneg _), mul_assoc],
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hZ_lint oo.1) zero_le) zero_le
    refine (lintegral_mono hoo).trans_lt ?_
    simp_rw [← mul_assoc, lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top), hem_lint, mul_one]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  let J : Θ → ((O × O) × O) × O → ℝ := fun θ₁ q ↦
    M.bridgeKernelB A2 θ₁ (m' + 2) a' q.2 q.1.1.1 q.1.1.2 * em (q.1.2, q.2)
  have hJ_int : ∀ θ₁ : Θ, Integrable (J θ₁) (((M.μO.prod M.μO).prod M.μO).prod M.μO) := fun θ₁ ↦ by
    have hm_J : Measurable (J θ₁) :=
      ((M.measurable_bridgeKernelB A2 θ₁ (m' + 2) a').comp
        (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
      (hm_em.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    refine ⟨hm_J.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, MeasureTheory.lintegral_prod_symm _ hm_J.eNorm.aemeasurable]
    have ho : ∀ o : O, ∫⁻ po : (O × O) × O, ‖J θ₁ (po, o)‖ₑ ∂((M.μO.prod M.μO).prod M.μO) ≤
        ∫⁻ o' : O, ENNReal.ofReal A2.γ * ENNReal.ofReal (em (o', o)) ∂M.μO := fun o ↦ by
      have hm_po : Measurable (fun po : (O × O) × O ↦ ‖J θ₁ (po, o)‖ₑ) :=
        hm_J.eNorm.comp (measurable_id.prodMk measurable_const)
      rw [MeasureTheory.lintegral_prod_symm _ hm_po.aemeasurable]
      refine lintegral_mono fun o' ↦ ?_
      rw [show (fun p : O × O ↦ ‖J θ₁ ((p, o'), o)‖ₑ) = fun p ↦
            ENNReal.ofReal |M.bridgeKernelB A2 θ₁ (m' + 2) a' o p.1 p.2| *
              ENNReal.ofReal (em (o', o)) from funext fun _ ↦ by
          dsimp [J]; rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hem_nn (o', o)),
            ENNReal.ofReal_mul (abs_nonneg _)],
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_of_nonneg_right
        (M.lintegral_abs_bridgeKernelB_le_rt A2 θ₁ (m' + 2) a' o) zero_le
    refine (lintegral_mono ho).trans_lt ?_
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [← MeasureTheory.lintegral_prod_symm _ hm_em.ennreal_ofReal.aemeasurable, hem_lint, mul_one]
    exact ENNReal.ofReal_lt_top
  let G : O × O → O → ℝ := fun p o' ↦ ∫ o, ΔB o p.1 p.2 * em (o', o) ∂M.μO
  let g : O × O × O → ℝ := fun x ↦
    M.vOp A2 θ (m' + 2) a' ρ x - M.vOp A2 M.thetaStar (m' + 2) a' ρ x
  have hG_int : Integrable (fun po : (O × O) × O ↦ G po.1 po.2) ((M.μO.prod M.μO).prod M.μO) :=
    ((hJ_int θ).sub (hJ_int M.thetaStar)).integral_prod_left.congr (ae_of_all _ fun _ ↦
      integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [J, ΔB]; ring))
  have hae_G_eq_g : ∀ᵐ po : (O × O) × O ∂((M.μO.prod M.μO).prod M.μO),
      G po.1 po.2 = g (po.2, po.1.1, po.1.2) := by
    filter_upwards [(hJ_int θ).prod_right_ae, (hJ_int M.thetaStar).prod_right_ae,
      Measure.quasiMeasurePreserving_snd.ae
        (Measure.ae_ae_of_ae_prod (M.emissionFun_mixStateNextObs_ae A1 πBar hmH a a'))]
      with po hJ1 hJ2 hpo_em
    have hv_eq : ∀ θ₁ : Θ, ∫ o, J θ₁ (po, o) ∂M.μO =
        M.vOp A2 θ₁ (m' + 2) a' ρ (po.2, po.1.1, po.1.2) := fun θ₁ ↦ by
      rw [M.vOp_apply]
      exact integral_congr_ae (hpo_em.mono fun o ho ↦ by
        dsimp [J, em, num, ρ]; rw [ho, integral_const_mul])
    rw [show G po.1 po.2 = ∫ o, (J θ (po, o) - J M.thetaStar (po, o)) ∂M.μO from
        integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [J, ΔB]; ring),
      integral_sub hJ1 hJ2, hv_eq θ, hv_eq M.thetaStar]
  have hae_F_eq_bridge : ∀ᵐ ps : (O × O) × S ∂((M.μO.prod M.μO).prod M.μS),
      ∫ o, F (ps, o) ∂M.μO = M.bridgeFun A2.Z M.thetaStar (m' + 1) (G ps.1) ps.2 := by
    filter_upwards [hH_int.prod_right_ae,
      Measure.quasiMeasurePreserving_snd.ae (M.mixStateNextObs_bridge_ae A2 πBar hmH a)]
      with ps hH_ps hbr
    have hL : ∫ o, F (ps, o) ∂M.μO = ∫ o, ∫ o', H (ps, (o', o)) ∂M.μO ∂M.μO :=
      integral_congr_ae (hbr.mono fun o ho ↦ by
        dsimp [F, num]; rw [ho, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [H, em, num]; ring))
    rw [hL, ← integral_integral_swap hH_ps, M.bridgeFun_apply]
    refine integral_congr_ae (ae_of_all _ fun o' ↦ ?_); dsimp only
    rw [show (fun o ↦ H (ps, (o', o))) = fun o ↦
        A2.Z M.thetaStar (m' + 1) ps.2 o' * (ΔB o ps.1.1 ps.1.2 * em (o', o)) from
      funext fun _ ↦ by dsimp [H]; ring, integral_const_mul]
  have hp_bound : ∀ᵐ p : O × O ∂(M.μO.prod M.μO),
      ∫ s : S, absF (p, s) ∂M.μS ≤ A2.γ * ∫ o' : O, |g (o', p.1, p.2)| ∂M.μO := by
    filter_upwards [hG_int.prod_right_ae, Measure.ae_ae_of_ae_prod hae_G_eq_g,
      Measure.ae_ae_of_ae_prod hae_F_eq_bridge] with p hp_Gint hp_Gg hp_Fbr
    have hL : ∫ s, absF (p, s) ∂M.μS =
        ∫ s, ‖M.bridgeFun A2.Z M.thetaStar (m' + 1) (G p) s‖ ∂M.μS :=
      integral_congr_ae (hp_Fbr.mono fun s hs ↦ by dsimp [absF]; rw [hs])
    have hR : ∫ o', ‖G p o'‖ ∂M.μO = ∫ o', |g (o', p.1, p.2)| ∂M.μO :=
      integral_congr_ae (hp_Gg.mono fun o' ho' ↦ by dsimp only; rw [ho', Real.norm_eq_abs])
    rw [hL, ← hR]
    exact M.l1_norm_bridgeFun_le A2.measurable_Z
      (fun θ₁ h₁ o' ↦ by simpa [Real.norm_eq_abs] using A2.l1_Z_le θ₁ h₁ o')
      A2.integrable_Z_left hp_Gint
  have hg_int : Integrable (fun x : O × O × O ↦ |g x|) M.muO3 :=
    (((M.vOp_l1_norm_le A2 θ (m' + 2) a' (M.measurable_obsTripleMix A1 (by omega) hmH a a' πBar)
      (M.integrable_obsTripleMix A1 (by omega) hmH a a' πBar)).1).sub
      ((M.vOp_l1_norm_le A2 M.thetaStar (m' + 2) a'
        (M.measurable_obsTripleMix A1 (by omega) hmH a a' πBar)
        (M.integrable_obsTripleMix A1 (by omega) hmH a a' πBar)).1)).abs
  have hg_int_p : Integrable (fun p : O × O ↦ A2.γ * ∫ o', |g (o', p.1, p.2)| ∂M.μO)
      (M.μO.prod M.μO) := by
    rw [M.muO3_def] at hg_int; exact hg_int.integral_prod_right.const_mul A2.γ
  calc ∫ s, M.mixStateMarg πBar (m' + 1) s * ∫ p : O × O, |∫ o, ΔB o p.1 p.2 *
          M.obsGivenPrevState M.thetaStar (m' + 1) a s o ∂M.μO| ∂(M.μO.prod M.μO) ∂M.μS
      = ∫ s, ∫ p : O × O, absF (p, s) ∂(M.μO.prod M.μO) ∂M.μS :=
          integral_congr_ae (ae_of_all _ hpush)
    _ = ∫ p : O × O, ∫ s, absF (p, s) ∂M.μS ∂(M.μO.prod M.μO) :=
          (integral_integral_swap habsF_int).symm
    _ ≤ ∫ p : O × O, A2.γ * ∫ o', |g (o', p.1, p.2)| ∂M.μO ∂(M.μO.prod M.μO) :=
          integral_mono_ae habsF_int.integral_prod_left hg_int_p hp_bound
    _ = A2.γ * ∫ x : O × O × O, |g x| ∂M.muO3 := by
          rw [integral_const_mul, M.muO3_def,
            ← integral_prod_symm (f := fun x : O × O × O ↦ |g x|) (by rwa [← M.muO3_def])]
    _ = A2.γ * ∫ x : O × O × O, |M.vOp A2 θ (m' + 2) a' ρ x - ρ x| ∂M.muO3 := by
          congr 1; exact integral_congr_ae
            ((M.vOp_obsTripleMix_ae A2 M.thetaStar (by omega) hmH a a' πBar).mono fun x hx ↦ by
              dsimp [g]; rw [hx])

end EpisodicPOMDP

end Papers.arxiv_2204_09787
