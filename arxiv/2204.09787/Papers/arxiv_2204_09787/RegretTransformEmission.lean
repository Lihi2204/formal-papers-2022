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

import Papers.arxiv_2204_09787.Telescope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mixing-Policy Emission and Triple-Observation Marginal Identity

Proves `emissionFun_mixStateNextObs_ae` (`appendix.tex:1772-1833`, `arXiv:2204.09787v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_09787.EpisodicPOMDP.emissionFun_mixStateNextObs_ae`: a.e. emission identity.

## Source correspondence

* `appendix.tex` §G.1 (`Lemma \ref{regret-transform}`, lines 1772–1833).

## Formalization notes

None for this module.
-/

public section
noncomputable section
namespace Papers.arxiv_2204_09787
open MeasureTheory Filter Finset Set
open scoped BigOperators ENNReal NNReal EpisodicPOMDP
namespace EpisodicPOMDP

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (M : EpisodicPOMDP S O A Θ)

private lemma mpMuO3 :
    MeasurePreserving (MeasurableEquiv.prodAssoc : (O × O) × O ≃ᵐ O × O × O)
      ((M.μO.prod M.μO).prod M.μO) M.muO3 := by
  rw [muO3_def]; exact MeasureTheory.measurePreserving_prodAssoc M.μO M.μO M.μO

private lemma det_emission_eq_obsTriple_marginal_ae [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_) (π' : DetPolicy O A)
    {m' : ℕ} (hmH : m' + 2 ≤ M.H) (a a' : A) :
    ∀ᵐ p ∂(M.μO.prod M.μO),
      M.emissionFun M.thetaStar (m' + 1)
        (fun s₀ ↦ M.stateNextObsDoDet M.thetaStar π' (m' + 1) a s₀ p.2) p.1 =
        ∫ o_next : O, M.obsTripleDet M.thetaStar π' (m' + 2) a a' (p.1, p.2, o_next) ∂M.μO := by
  let m₀ := M.stateMarginalDet M.thetaStar π' (m' + 1)
  let E₀ := M.emitDensity M.thetaStar (m' + 1)
  let T₀ := M.transDensity M.thetaStar (m' + 1)
  let E₁ := M.emitDensity M.thetaStar (m' + 2)
  let d₂ := M.twoStepObsDensity M.thetaStar (m' + 2) a'
  have hm₀_m : Measurable m₀ := M.measurable_stateMarginalDet M.thetaStar π' (m' + 1)
  have hm₀_nn : ∀ s, 0 ≤ m₀ s := M.stateMarginalDet_nonneg A1 M.thetaStar π' (by omega)
  let W : (O × O) × (S × S) → ℝ := fun q ↦
    (m₀ q.2.1 * E₀ q.1.1 q.2.1) * (T₀ q.2.2 q.2.1 a * E₁ q.1.2 q.2.2)
  let K : ((O × O) × O) × (S × S) → ℝ := fun q ↦
    (m₀ q.2.1 * E₀ q.1.1.1 q.2.1) * (T₀ q.2.2 q.2.1 a * d₂ q.2.2 q.1.1.2 q.1.2)
  have hm_W : Measurable W := ((hm₀_m.comp (measurable_fst.comp measurable_snd)).mul
      ((M.measurable_emit M.thetaStar (m' + 1)).comp
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))).mul
    (((M.measurable_trans M.thetaStar (m' + 1) a).comp
        ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))).mul
      ((M.measurable_emit M.thetaStar (m' + 2)).comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))))
  have hm_K : Measurable K := ((hm₀_m.comp (measurable_fst.comp measurable_snd)).mul
      ((M.measurable_emit M.thetaStar (m' + 1)).comp
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_fst.comp measurable_snd)))).mul
    (((M.measurable_trans M.thetaStar (m' + 1) a).comp
        ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))).mul
      ((M.measurable_twoStepObsDensity M.thetaStar (m' + 2) a').comp
        ((measurable_snd.comp measurable_snd).prodMk
          ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_snd.comp measurable_fst)))))
  have hK_o3 : ∀ (p : O × O) (ss : S × S),
      ∫⁻ o₃, ENNReal.ofReal (K ((p, o₃), ss)) ∂M.μO = ENNReal.ofReal (W (p, ss)) := fun p ss ↦ by
    have hnn : 0 ≤ m₀ ss.1 * E₀ p.1 ss.1 * T₀ ss.2 ss.1 a :=
      mul_nonneg (mul_nonneg (hm₀_nn _) (M.emit_nonneg ..)) (M.trans_nonneg ..)
    rw [show (fun o₃ ↦ ENNReal.ofReal (K ((p, o₃), ss))) = fun o₃ ↦
          ENNReal.ofReal (m₀ ss.1 * E₀ p.1 ss.1 * T₀ ss.2 ss.1 a) * ENNReal.ofReal (d₂ ss.2 p.2 o₃)
        from funext fun _ ↦ by dsimp [K]; rw [← ENNReal.ofReal_mul hnn]; congr 1; ring,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      M.lintegral_twoStepObsDensity_o2 M.thetaStar (m' + 2) a' ss.2 p.2,
      ← ENNReal.ofReal_mul hnn]; dsimp [W]; congr 1; ring
  have hW_1 : ∫⁻ p : O × O, ∫⁻ ss : S × S, ENNReal.ofReal (W (p, ss)) ∂(M.μS.prod M.μS)
      ∂(M.μO.prod M.μO) = 1 := by
    rw [← MeasureTheory.lintegral_prod _ hm_W.ennreal_ofReal.aemeasurable,
      MeasureTheory.lintegral_prod_symm _ hm_W.ennreal_ofReal.aemeasurable]
    have hss : ∀ ss : S × S, ∫⁻ p : O × O, ENNReal.ofReal (W (p, ss)) ∂(M.μO.prod M.μO) =
        ENNReal.ofReal (m₀ ss.1 * T₀ ss.2 ss.1 a) := fun ss ↦ by
      have hm_p : Measurable (fun p : O × O ↦ ENNReal.ofReal (W (p, ss))) :=
        hm_W.ennreal_ofReal.comp (measurable_id.prodMk measurable_const)
      rw [MeasureTheory.lintegral_prod _ hm_p.aemeasurable]
      simp_rw [fun o₁ ↦ show ∫⁻ o₂, ENNReal.ofReal (W ((o₁, o₂), ss)) ∂M.μO =
          ENNReal.ofReal ((m₀ ss.1 * T₀ ss.2 ss.1 a) * E₀ o₁ ss.1) by
        rw [show (fun o₂ ↦ ENNReal.ofReal (W ((o₁, o₂), ss))) = fun o₂ ↦
            ENNReal.ofReal ((m₀ ss.1 * E₀ o₁ ss.1 * T₀ ss.2 ss.1 a) * E₁ o₂ ss.2) from
          funext fun _ ↦ by dsimp [W]; congr 1; ring,
          lintegral_ofReal_mul_eq_of_one (mul_nonneg (mul_nonneg (hm₀_nn _)
            (M.emit_nonneg ..)) (M.trans_nonneg ..)) (M.lintegral_emit_eq_one ..)]; congr 1; ring]
      exact lintegral_ofReal_mul_eq_of_one (mul_nonneg (hm₀_nn _) (M.trans_nonneg ..))
        (M.lintegral_emit_eq_one ..)
    simp_rw [hss]
    have hm_ss : Measurable (fun ss : S × S ↦ ENNReal.ofReal (m₀ ss.1 * T₀ ss.2 ss.1 a)) :=
      ((hm₀_m.comp measurable_fst).mul ((M.measurable_trans M.thetaStar (m' + 1) a).comp
        (measurable_snd.prodMk measurable_fst))).ennreal_ofReal
    rw [MeasureTheory.lintegral_prod _ hm_ss.aemeasurable]; dsimp only [T₀]
    simp_rw [fun s₀ ↦ lintegral_ofReal_mul_eq_of_one (hm₀_nn s₀)
      (M.lintegral_trans_eq_one M.thetaStar (m' + 1) s₀ a)]
    exact M.lintegral_stateMarginalDet_eq_one A1 M.thetaStar π' (by omega)
  have hK_1 : ∫⁻ q : (O × O) × O, ∫⁻ ss : S × S, ENNReal.ofReal (K (q, ss)) ∂(M.μS.prod M.μS)
      ∂((M.μO.prod M.μO).prod M.μO) = 1 := by
    rw [← MeasureTheory.lintegral_prod _ hm_K.ennreal_ofReal.aemeasurable,
      MeasureTheory.lintegral_prod_symm _ hm_K.ennreal_ofReal.aemeasurable]
    have hss : ∀ ss : S × S, ∫⁻ q : (O × O) × O, ENNReal.ofReal (K (q, ss))
        ∂((M.μO.prod M.μO).prod M.μO) = ∫⁻ p : O × O, ENNReal.ofReal (W (p, ss))
        ∂(M.μO.prod M.μO) := fun ss ↦ by
      have hm_q : Measurable (fun q : (O × O) × O ↦ ENNReal.ofReal (K (q, ss))) :=
        hm_K.ennreal_ofReal.comp (measurable_id.prodMk measurable_const)
      rw [MeasureTheory.lintegral_prod _ hm_q.aemeasurable]
      exact lintegral_congr fun p ↦ hK_o3 p ss
    simp_rw [hss]; rw [← MeasureTheory.lintegral_prod_symm _ hm_W.ennreal_ofReal.aemeasurable,
      MeasureTheory.lintegral_prod _ hm_W.ennreal_ofReal.aemeasurable, hW_1]
  have hint_det_a : Integrable (fun q : (O × O) × O ↦
      M.obsTripleDet M.thetaStar π' (m' + 2) a a' (q.1.1, q.1.2, q.2))
      ((M.μO.prod M.μO).prod M.μO) :=
    (M.mpMuO3.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr
      (M.integrable_obsTripleDet M.thetaStar π' (m' + 2) a a').1
  have hae_K : ∀ᵐ q : (O × O) × O ∂((M.μO.prod M.μO).prod M.μO),
      ENNReal.ofReal (M.obsTripleDet M.thetaStar π' (m' + 2) a a' (q.1.1, q.1.2, q.2)) =
        ∫⁻ ss : S × S, ENNReal.ofReal (K (q, ss)) ∂(M.μS.prod M.μS) := by
    filter_upwards [ae_lt_top hm_K.ennreal_ofReal.lintegral_prod_right'
      (hK_1.symm ▸ ENNReal.one_ne_top)] with q hq
    have hm_ss : Measurable (fun ss : S × S ↦ ENNReal.ofReal (K (q, ss))) :=
      hm_K.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)
    rw [MeasureTheory.lintegral_prod _ hm_ss.aemeasurable] at hq ⊢
    rw [show M.obsTripleDet M.thetaStar π' (m' + 2) a a' (q.1.1, q.1.2, q.2) =
        ∫ s₀, (m₀ s₀ * E₀ q.1.1 s₀) * ∫ s₁, T₀ s₁ s₀ a * d₂ s₁ q.1.2 q.2 ∂M.μS ∂M.μS from by
      rw [M.obsTripleDet_apply, show m' + 2 - 1 = m' + 1 by omega]
      congr 1; ext s₀; congr 2; ext s₁; dsimp only [T₀, d₂]; rw [M.twoStepObsDensity_apply]; ring]
    exact ofReal_integral_mul_integral_rt (hm₀_m.mul ((M.measurable_emit M.thetaStar (m' + 1)).comp
        (measurable_const.prodMk measurable_id)))
      (fun _ ↦ mul_nonneg (hm₀_nn _) (M.emit_nonneg ..))
      (show Measurable (fun ss : S × S ↦ T₀ ss.2 ss.1 a * d₂ ss.2 q.1.2 q.2) from
      ((M.measurable_trans M.thetaStar (m' + 1) a).comp (measurable_snd.prodMk measurable_fst)).mul
        ((M.measurable_twoStepObsDensity M.thetaStar (m' + 2) a').comp
          (measurable_snd.prodMk (measurable_const : Measurable fun _ : S × S ↦ (q.1.2, q.2)))))
      (fun _ _ ↦ mul_nonneg (M.trans_nonneg ..) (M.twoStepObsDensity_nonneg ..)) hq
  filter_upwards [ae_lt_top hm_W.ennreal_ofReal.lintegral_prod_right'
      (hW_1.symm ▸ ENNReal.one_ne_top), hint_det_a.prod_right_ae,
      Measure.ae_ae_of_ae_prod hae_K] with p hp_W hp_int hp_K
  have hL : ENNReal.ofReal (M.emissionFun M.thetaStar (m' + 1)
      (fun s₀ ↦ M.stateNextObsDoDet M.thetaStar π' (m' + 1) a s₀ p.2) p.1) =
      ∫⁻ ss : S × S, ENNReal.ofReal (W (p, ss)) ∂(M.μS.prod M.μS) := by
    have hm_ss : Measurable (fun ss : S × S ↦ ENNReal.ofReal (W (p, ss))) :=
      hm_W.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)
    rw [MeasureTheory.lintegral_prod _ hm_ss.aemeasurable] at hp_W ⊢
    rw [show M.emissionFun M.thetaStar (m' + 1)
        (fun s₀ ↦ M.stateNextObsDoDet M.thetaStar π' (m' + 1) a s₀ p.2) p.1 =
        ∫ s₀, (m₀ s₀ * E₀ p.1 s₀) * ∫ s₁, T₀ s₁ s₀ a * E₁ p.2 s₁ ∂M.μS ∂M.μS from by
      rw [M.emissionFun_apply]; congr 1; ext s₀; rw [M.stateNextObsDoDet_apply]; ring]
    exact ofReal_integral_mul_integral_rt (hm₀_m.mul ((M.measurable_emit M.thetaStar (m' + 1)).comp
        (measurable_const.prodMk measurable_id)))
      (fun _ ↦ mul_nonneg (hm₀_nn _) (M.emit_nonneg ..))
      (((M.measurable_trans M.thetaStar (m' + 1) a).comp (measurable_snd.prodMk measurable_fst)).mul
        ((M.measurable_emit M.thetaStar (m' + 2)).comp (measurable_const.prodMk measurable_snd)))
      (fun _ _ ↦ mul_nonneg (M.trans_nonneg ..) (M.emit_nonneg ..)) hp_W
  have hdet_nn : ∀ o₃, 0 ≤ M.obsTripleDet M.thetaStar π' (m' + 2) a a' (p.1, p.2, o₃) :=
    fun o₃ ↦ M.obsTripleDet_nonneg_rt A1 M.thetaStar π' hmH a a' (p.1, p.2, o₃)
  have hR : ENNReal.ofReal
      (∫ o₃, M.obsTripleDet M.thetaStar π' (m' + 2) a a' (p.1, p.2, o₃) ∂M.μO) =
      ∫⁻ ss : S × S, ENNReal.ofReal (W (p, ss)) ∂(M.μS.prod M.μS) := by
    have hm_o3ss : Measurable (fun r : O × S × S ↦ ENNReal.ofReal (K ((p, r.1), r.2))) :=
      hm_K.ennreal_ofReal.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    rw [ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hdet_nn), lintegral_congr_ae hp_K,
      ← MeasureTheory.lintegral_prod _ hm_o3ss.aemeasurable,
      MeasureTheory.lintegral_prod_symm _ hm_o3ss.aemeasurable]
    exact lintegral_congr fun ss ↦ hK_o3 p ss
  have hL_nn : 0 ≤ M.emissionFun M.thetaStar (m' + 1)
      (fun s₀ ↦ M.stateNextObsDoDet M.thetaStar π' (m' + 1) a s₀ p.2) p.1 := by
    rw [M.emissionFun_apply]; refine integral_nonneg fun s₀ ↦ mul_nonneg (M.emit_nonneg ..) ?_
    rw [M.stateNextObsDoDet_apply, ← M.obsGivenPrevState_apply]
    exact mul_nonneg (hm₀_nn s₀) (M.obsGivenPrevState_nonneg ..)
  exact (ENNReal.ofReal_eq_ofReal_iff hL_nn (integral_nonneg hdet_nn)).mp (hL.trans hR.symm)

lemma emissionFun_mixStateNextObs_ae [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_) (πBar : MixingPolicy O A)
    {m' : ℕ} (hmH : m' + 2 ≤ M.H) (a a' : A) :
    ∀ᵐ p ∂(M.μO.prod M.μO),
      M.emissionFun M.thetaStar (m' + 1)
        (fun s' ↦ M.mixStateNextObs πBar (m' + 1) a s' p.2) p.1 =
        ∫ o_next : O, M.obsTripleMix M.thetaStar πBar (m' + 2) a a' (p.1, p.2, o_next) ∂M.μO := by
  have hc : Countable πBar.support := πBar.support_countable.to_subtype
  let F₁ : πBar.support → (O × O) → S → ℝ := fun π' p s ↦
    (πBar π'.1).toReal * (M.emitDensity M.thetaStar (m' + 1) p.1 s *
      M.stateNextObsDoDet M.thetaStar π'.1 (m' + 1) a s p.2)
  let F₂ : πBar.support → (O × O) → O → ℝ := fun π' p o₃ ↦
    (πBar π'.1).toReal * M.obsTripleDet M.thetaStar π'.1 (m' + 2) a a' (p.1, p.2, o₃)
  have hm_F₁ : ∀ π' : πBar.support, Measurable (Function.uncurry (F₁ π')) := fun π' ↦ by
    rw [show Function.uncurry (F₁ π') = fun q : (O × O) × S ↦
          (πBar π'.1).toReal * (M.emitDensity M.thetaStar (m' + 1) q.1.1 q.2 *
            (M.stateMarginalDet M.thetaStar π'.1 (m' + 1) q.2 *
              M.obsGivenPrevState M.thetaStar (m' + 1) a q.2 q.1.2)) from funext fun q ↦ by
        dsimp [Function.uncurry, F₁]; rw [M.stateNextObsDoDet_apply, ← M.obsGivenPrevState_apply]]
    exact (((M.measurable_emit M.thetaStar (m' + 1)).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (((M.measurable_stateMarginalDet M.thetaStar π'.1 (m' + 1)).comp measurable_snd).mul
        ((M.measurable_obsGivenPrevState M.thetaStar (m' + 1) a).comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))).const_mul _
  have hF₁_nn : ∀ π' p s, 0 ≤ F₁ π' p s := fun π' p s ↦ by
    dsimp [F₁]; rw [M.stateNextObsDoDet_apply, ← M.obsGivenPrevState_apply]
    exact mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (M.emit_nonneg ..)
      (mul_nonneg (M.stateMarginalDet_nonneg A1 M.thetaStar π'.1 (by omega) s)
        (M.obsGivenPrevState_nonneg ..)))
  have hF₁_m : ∀ π' : πBar.support, Measurable (fun p : O × O ↦ ∫⁻ s, ‖F₁ π' p s‖ₑ ∂M.μS) :=
    fun π' ↦ (hm_F₁ π').eNorm.lintegral_prod_right'
  have hF₁_sum : ∫⁻ p : O × O, ∑' π' : πBar.support, ∫⁻ s, ‖F₁ π' p s‖ₑ ∂M.μS
      ∂(M.μO.prod M.μO) = 1 := by
    rw [lintegral_tsum fun π' ↦ (hF₁_m π').aemeasurable]
    have hterm : ∀ π' : πBar.support, ∫⁻ p : O × O, ∫⁻ s, ‖F₁ π' p s‖ₑ ∂M.μS
        ∂(M.μO.prod M.μO) = πBar π'.1 := fun π' ↦ by
      have hm_e : Measurable (fun q : (O × O) × S ↦ ‖F₁ π' q.1 q.2‖ₑ) := (hm_F₁ π').eNorm
      rw [← MeasureTheory.lintegral_prod _ hm_e.aemeasurable,
        MeasureTheory.lintegral_prod_symm _ hm_e.aemeasurable]
      have hs : ∀ s : S, ∫⁻ p : O × O, ‖F₁ π' p s‖ₑ ∂(M.μO.prod M.μO) =
          πBar π'.1 * ENNReal.ofReal (M.stateMarginalDet M.thetaStar π'.1 (m' + 1) s) := fun s ↦ by
        have hsm := M.stateMarginalDet_nonneg A1 M.thetaStar π'.1 (h := m' + 1) (by omega) s
        have hm_p : Measurable (fun p : O × O ↦ ‖F₁ π' p s‖ₑ) :=
          (hm_F₁ π').eNorm.comp (measurable_id.prodMk measurable_const)
        rw [MeasureTheory.lintegral_prod _ hm_p.aemeasurable]
        have ho₁ : ∀ o₁, ∫⁻ o₂, ‖F₁ π' (o₁, o₂) s‖ₑ ∂M.μO = ENNReal.ofReal
            ((πBar π'.1).toReal * M.stateMarginalDet M.thetaStar π'.1 (m' + 1) s *
              M.emitDensity M.thetaStar (m' + 1) o₁ s) := fun o₁ ↦ by
          rw [show (fun o₂ ↦ ‖F₁ π' (o₁, o₂) s‖ₑ) = fun o₂ ↦ ENNReal.ofReal
                (((πBar π'.1).toReal * M.stateMarginalDet M.thetaStar π'.1 (m' + 1) s *
                  M.emitDensity M.thetaStar (m' + 1) o₁ s) *
                  M.obsGivenPrevState M.thetaStar (m' + 1) a s o₂) from funext fun o₂ ↦ by
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hF₁_nn π' (o₁, o₂) s)]; dsimp [F₁]
              rw [M.stateNextObsDoDet_apply, ← M.obsGivenPrevState_apply]; congr 1; ring]
          exact lintegral_ofReal_mul_eq_of_one (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hsm)
            (M.emit_nonneg ..)) (M.lintegral_obsGivenPrevState ..)
        simp_rw [ho₁]; rw [lintegral_ofReal_mul_eq_of_one (mul_nonneg ENNReal.toReal_nonneg hsm)
          (M.lintegral_emit_eq_one ..), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (PMF.apply_ne_top πBar π'.1)]
      simp_rw [hs, lintegral_const_mul' _ _ (PMF.apply_ne_top πBar π'.1),
        M.lintegral_stateMarginalDet_eq_one A1 M.thetaStar π'.1 (m := m' + 1) (by omega), mul_one]
    simp_rw [hterm]; exact tsum_pmf_support_eq_one πBar
  have hF₂_int : ∀ π' : πBar.support,
      Integrable (Function.uncurry (F₂ π')) ((M.μO.prod M.μO).prod M.μO) := fun π' ↦
    ((M.mpMuO3.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr
      (M.integrable_obsTripleDet M.thetaStar π'.1 (m' + 2) a a').1).const_mul _
  have hF₂_m : ∀ π' : πBar.support,
      AEMeasurable (fun p : O × O ↦ ∫⁻ o₃, ‖F₂ π' p o₃‖ₑ ∂M.μO) (M.μO.prod M.μO) :=
    fun π' ↦ (hF₂_int π').aestronglyMeasurable.eNorm.lintegral_prod_right'
  have hF₂_sum : ∫⁻ p : O × O, ∑' π' : πBar.support, ∫⁻ o₃, ‖F₂ π' p o₃‖ₑ ∂M.μO
      ∂(M.μO.prod M.μO) = 1 := by
    rw [lintegral_tsum hF₂_m]
    have hterm : ∀ π' : πBar.support, ∫⁻ p : O × O, ∫⁻ o₃, ‖F₂ π' p o₃‖ₑ ∂M.μO
        ∂(M.μO.prod M.μO) = πBar π'.1 := fun π' ↦ by
      have hm_e2 : AEMeasurable (fun q : (O × O) × O ↦ ‖F₂ π' q.1 q.2‖ₑ)
          ((M.μO.prod M.μO).prod M.μO) := (hF₂_int π').aestronglyMeasurable.eNorm
      rw [← MeasureTheory.lintegral_prod _ hm_e2]
      have hdet := M.integrable_obsTripleDet M.thetaStar π'.1 (m' + 2) a a'
      have hnn := M.obsTripleDet_nonneg_rt A1 M.thetaStar π'.1 hmH a a'
      change ∫⁻ q : (O × O) × O, ‖(πBar π'.1).toReal *
        M.obsTripleDet M.thetaStar π'.1 (m' + 2) a a' (MeasurableEquiv.prodAssoc q)‖ₑ
        ∂((M.μO.prod M.μO).prod M.μO) = πBar π'.1
      rw [M.mpMuO3.lintegral_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding
          (fun x ↦ ‖(πBar π'.1).toReal * M.obsTripleDet M.thetaStar π'.1 (m' + 2) a a' x‖ₑ),
        show (fun x ↦ ‖(πBar π'.1).toReal * M.obsTripleDet M.thetaStar π'.1 (m' + 2) a a' x‖ₑ) =
          fun x ↦ πBar π'.1 * ENNReal.ofReal (M.obsTripleDet M.thetaStar π'.1 (m' + 2) a a' x) from
          funext fun x ↦ by
            rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
              abs_of_nonneg (hnn x), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal (PMF.apply_ne_top πBar π'.1)],
        lintegral_const_mul' _ _ (PMF.apply_ne_top πBar π'.1),
        ← ofReal_integral_eq_lintegral_ofReal hdet.1 (ae_of_all _ hnn),
        hdet.2, ENNReal.ofReal_one, mul_one]
    simp_rw [hterm]; exact tsum_pmf_support_eq_one πBar
  filter_upwards [ae_all_iff.mpr fun π' : πBar.support ↦
        M.det_emission_eq_obsTriple_marginal_ae A1 π'.1 hmH a a',
      ae_lt_top (Measurable.tsum hF₁_m) (hF₁_sum.symm ▸ ENNReal.one_ne_top),
      ae_lt_top' (AEMeasurable.tsum hF₂_m) (hF₂_sum.symm ▸ ENNReal.one_ne_top),
      ae_all_iff.mpr fun π' : πBar.support ↦
        (hF₂_int π').prod_right_ae.mono fun _ h ↦
          (show AEStronglyMeasurable (fun o₃ ↦ F₂ π' _ o₃) M.μO from h.aestronglyMeasurable)]
    with p hp_det hp₁ hp₂ hp₂m
  rw [M.emissionFun_apply]
  have hL_rew : (fun s' ↦ M.emitDensity M.thetaStar (m' + 1) p.1 s' *
      M.mixStateNextObs πBar (m' + 1) a s' p.2) = fun s' ↦ ∑' π' : πBar.support, F₁ π' p s' := by
    ext s'; rw [M.mixStateNextObs_apply]; dsimp only [F₁]
    rw [tsum_pmf_mul_eq_subtype, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
  have hR_rew : (fun o₃ ↦ M.obsTripleMix M.thetaStar πBar (m' + 2) a a' (p.1, p.2, o₃)) =
      fun o₃ ↦ ∑' π' : πBar.support, F₂ π' p o₃ := by
    ext o₃; rw [M.obsTripleMix_apply]; exact tsum_pmf_mul_eq_subtype πBar _
  have hm1_p : ∀ π' : πBar.support, AEStronglyMeasurable (fun s' ↦ F₁ π' p s') M.μS := fun π' ↦
    ((hm_F₁ π').comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [hL_rew, hR_rew, MeasureTheory.integral_tsum hm1_p hp₁.ne,
    MeasureTheory.integral_tsum hp₂m hp₂.ne]
  exact tsum_congr fun π' ↦ by dsimp only [F₁, F₂]; rw [integral_const_mul, integral_const_mul,
    ← M.emissionFun_apply, hp_det π']

end EpisodicPOMDP
end Papers.arxiv_2204_09787
