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

public import Papers.arxiv_2204_09787.StateError
import Papers.arxiv_2204_09787.EstEq

import Papers.arxiv_2204_09787.RegretTransformPairBound
import Papers.arxiv_2204_09787.Telescope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Regret Transformation Lemma (`Lemma \ref{regret-transform}`)

This module formalizes `Lemma \ref{regret-transform}` (`appendix.tex:1696-1833`) from Cai, Yang,
and Wang (`arXiv:2204.09787v1`), bounding the mixing-policy expectation of the state-dependent
Bellman error $e_h(\mathbf{s}_{h-1})$ by the $L^1$ estimating-equation discrepancy of
$\mathbb{V}^\theta_{h, a'}$ summed over action pairs $(a, a') \in \mathcal{A}^2$, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2204_09787.EpisodicPOMDP.lemma_regret_transform`: regret transformation
  bound (`Lemma \ref{regret-transform}`).

## Source correspondence

* `appendix.tex` §G.1 (`Lemma \ref{regret-transform}`, lines 1696–1833).

## Formalization notes

* `lemma_regret_transform` aligns the displayed $e^k_h(\mathbf{s}_h)$ typo
  (`appendix.tex:1699, 1779`) to the intended $\mathbf{s}_{h-1}$ marginal
  (`appendix.tex:1772-1824`).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09787

open MeasureTheory Filter Finset Set
open scoped BigOperators ENNReal NNReal EpisodicPOMDP

namespace EpisodicPOMDP

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (M : EpisodicPOMDP S O A Θ)

/-! ### Regret Transformation (`Lemma \ref{regret-transform}`) -/

private lemma integrable_bridgeDiff_mul_obsGivenPrevState {ds do_ : ℕ}
    {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ θ' : Θ) (m' : ℕ) (a a' : A) (s : S) :
    Integrable (fun q : (O × O) × O ↦
      (M.bridgeKernelB A2 θ (m' + 2) a' q.2 q.1.1 q.1.2 -
        M.bridgeKernelB A2 θ' (m' + 2) a' q.2 q.1.1 q.1.2) *
        M.obsGivenPrevState θ' (m' + 1) a s q.2) ((M.μO.prod M.μO).prod M.μO) := by
  have hm_dB : Measurable (fun q : (O × O) × O ↦
      M.bridgeKernelB A2 θ (m' + 2) a' q.2 q.1.1 q.1.2 -
        M.bridgeKernelB A2 θ' (m' + 2) a' q.2 q.1.1 q.1.2) :=
    ((M.measurable_bridgeKernelB A2 θ (m' + 2) a').comp (measurable_snd.prodMk measurable_fst)).sub
      ((M.measurable_bridgeKernelB A2 θ' (m' + 2) a').comp (measurable_snd.prodMk measurable_fst))
  have hm_p : Measurable (fun q : (O × O) × O ↦ M.obsGivenPrevState θ' (m' + 1) a s q.2) :=
    (M.measurable_obsGivenPrevState θ' (m' + 1) a).comp (measurable_const.prodMk measurable_snd)
  have hm_prod : Measurable (fun q : (O × O) × O ↦
      (M.bridgeKernelB A2 θ (m' + 2) a' q.2 q.1.1 q.1.2 -
        M.bridgeKernelB A2 θ' (m' + 2) a' q.2 q.1.1 q.1.2) *
        M.obsGivenPrevState θ' (m' + 1) a s q.2) := hm_dB.mul hm_p
  refine ⟨hm_prod.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm,
    MeasureTheory.lintegral_prod_symm _ hm_prod.eNorm.aemeasurable]
  have hle : ∫⁻ o : O, ∫⁻ p : O × O, ‖(M.bridgeKernelB A2 θ (m' + 2) a' o p.1 p.2 -
        M.bridgeKernelB A2 θ' (m' + 2) a' o p.1 p.2) *
        M.obsGivenPrevState θ' (m' + 1) a s o‖ₑ ∂(M.μO.prod M.μO) ∂M.μO ≤
      ENNReal.ofReal (2 * A2.γ) := by
    refine (lintegral_mono fun o ↦ ?_).trans_eq (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        M.lintegral_obsGivenPrevState θ' (m' + 1) a s, mul_one])
    rw [show (fun p : O × O ↦ ‖(M.bridgeKernelB A2 θ (m' + 2) a' o p.1 p.2 -
          M.bridgeKernelB A2 θ' (m' + 2) a' o p.1 p.2) *
          M.obsGivenPrevState θ' (m' + 1) a s o‖ₑ) = fun p ↦
          ENNReal.ofReal |M.bridgeKernelB A2 θ (m' + 2) a' o p.1 p.2 -
            M.bridgeKernelB A2 θ' (m' + 2) a' o p.1 p.2| *
          ENNReal.ofReal (M.obsGivenPrevState θ' (m' + 1) a s o) from funext fun _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (M.obsGivenPrevState_nonneg ..),
          ENNReal.ofReal_mul (abs_nonneg _)],
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_of_nonneg_right
      (M.lintegral_abs_bridgeKernelB_diff_le A2 θ θ' (m' + 2) a' o) zero_le
  exact hle.trans_lt ENNReal.ofReal_lt_top

private lemma stateError_le_sum_obs_integral [Fintype A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (π : DetPolicy O A) {m' : ℕ} (hmH : m' + 2 ≤ M.H) (s : S) :
    M.stateError A2 θ M.thetaStar π (m' + 2) s ≤
      A2.γ * (M.H : ℝ) * ∑ a : A, ∑ a' : A,
        ∫ p : O × O, |∫ o : O,
          (M.bridgeKernelB A2 θ (m' + 2) a' o p.1 p.2 -
            M.bridgeKernelB A2 M.thetaStar (m' + 2) a' o p.1 p.2) *
            M.obsGivenPrevState M.thetaStar (m' + 1) a s o ∂M.μO|
          ∂(M.μO.prod M.μO) := by
  let B : Θ → A → O → O → O → ℝ := fun θ₁ a' o o₁ o₂ ↦
    M.bridgeKernelB A2 θ₁ (m' + 2) a' o o₁ o₂
  let pObs : A → O → ℝ := fun a o ↦ M.obsGivenPrevState M.thetaStar (m' + 1) a s o
  let RHS : ℝ := A2.γ * (M.H : ℝ) * ∑ a : A, ∑ a' : A,
    ∫ p : O × O, |∫ o : O, (B θ a' o p.1 p.2 - B M.thetaStar a' o p.1 p.2) *
      pObs a o ∂M.μO| ∂(M.μO.prod M.μO)
  have hRHS_nn : 0 ≤ RHS := mul_nonneg (mul_nonneg A2.γ_pos.le (Nat.cast_nonneg M.H))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
  have hbound_σ : ∀ σ : PreActionHist O A (m' + 1),
      |M.condExpBellmanDiffGivenStateSigma A2 θ M.thetaStar π m' s σ| ≤ RHS := fun σ ↦ by
    let aPrev := σ.acts (Fin.last m')
    let a₁ : O → A := fun o₁ ↦ π.act (m' + 2) (fullHistSnoc σ o₁).toObsHist
    let V : O × O → ℝ := fun p ↦ M.valueFun A2 θ π (m' + 2)
      (fullHistSnoc ((fullHistSnoc σ p.1).snocAction (a₁ p.1)) p.2)
    have hsnoc : Measurable (fun o₁ : O ↦ fullHistSnoc σ o₁) :=
      (measurable_fullHistSnoc (m' + 1)).comp (measurable_const.prodMk measurable_id)
    have ha₁ : Measurable a₁ :=
      (π.measurable_act (m' + 2)).comp ((measurable_toObsHist (m' + 2)).comp hsnoc)
    have hmV : Measurable V := (M.measurable_valueFun A2 θ π (m' + 2)).comp
      (measurable_snoc_step (hsnoc.comp measurable_fst) (ha₁.comp measurable_fst) measurable_snd)
    have hV_bdd : ∀ p, |V p| ≤ A2.γ * (M.H : ℝ) := fun _ ↦ M.lemma_coro2 A2 θ π hmH _
    let K : (O × O) × O → ℝ := fun q ↦
      V q.1 * (B θ (a₁ q.1.1) q.2 q.1.1 q.1.2 - B M.thetaStar (a₁ q.1.1) q.2 q.1.1 q.1.2) *
        pObs aPrev q.2
    have hm_B : ∀ θ₁ : Θ, Measurable (fun q : (O × O) × O ↦ B θ₁ (a₁ q.1.1) q.2 q.1.1 q.1.2) :=
      fun θ₁ ↦ measurable_act_choice (ha₁.comp (measurable_fst.comp measurable_fst)) fun a' ↦
        (M.measurable_bridgeKernelB A2 θ₁ (m' + 2) a').comp (measurable_snd.prodMk measurable_fst)
    have hm_p : Measurable (fun q : (O × O) × O ↦ pObs aPrev q.2) :=
      (M.measurable_obsGivenPrevState M.thetaStar (m' + 1) aPrev).comp
        (measurable_const.prodMk measurable_snd)
    have hm_K : Measurable K :=
      ((hmV.comp measurable_fst).mul ((hm_B θ).sub (hm_B M.thetaStar))).mul hm_p
    have hK_int : Integrable K ((M.μO.prod M.μO).prod M.μO) := by
      refine ⟨hm_K.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hle_pt : ∀ q, ‖K q‖ₑ ≤ ENNReal.ofReal (A2.γ * (M.H : ℝ)) *
          ((ENNReal.ofReal |B θ (a₁ q.1.1) q.2 q.1.1 q.1.2| +
            ENNReal.ofReal |B M.thetaStar (a₁ q.1.1) q.2 q.1.1 q.1.2|) *
            ENNReal.ofReal (pObs aPrev q.2)) := fun q ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
          ← ENNReal.ofReal_mul (add_nonneg (abs_nonneg _) (abs_nonneg _)),
          ← ENNReal.ofReal_mul (mul_nonneg A2.γ_pos.le (Nat.cast_nonneg M.H))]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [K]; rw [abs_mul, abs_mul, abs_of_nonneg (M.obsGivenPrevState_nonneg ..)]
        have h1 := mul_le_mul (hV_bdd q.1) (abs_sub (B θ (a₁ q.1.1) q.2 q.1.1 q.1.2)
          (B M.thetaStar (a₁ q.1.1) q.2 q.1.1 q.1.2)) (abs_nonneg _)
          (mul_nonneg A2.γ_pos.le (Nat.cast_nonneg M.H))
        exact (mul_le_mul_of_nonneg_right h1 (M.obsGivenPrevState_nonneg ..)).trans_eq (by ring)
      refine (lintegral_mono hle_pt).trans_lt ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hm_rhs : Measurable (fun q : (O × O) × O ↦
          (ENNReal.ofReal |B θ (a₁ q.1.1) q.2 q.1.1 q.1.2| +
            ENNReal.ofReal |B M.thetaStar (a₁ q.1.1) q.2 q.1.1 q.1.2|) *
            ENNReal.ofReal (pObs aPrev q.2)) :=
        ((continuous_abs.measurable.comp (hm_B θ)).ennreal_ofReal.add
          (continuous_abs.measurable.comp (hm_B M.thetaStar)).ennreal_ofReal).mul
          hm_p.ennreal_ofReal
      rw [MeasureTheory.lintegral_prod_symm _ hm_rhs.aemeasurable]
      have ho_le : ∀ o : O, ∫⁻ p : O × O,
          (ENNReal.ofReal |B θ (a₁ p.1) o p.1 p.2| +
            ENNReal.ofReal |B M.thetaStar (a₁ p.1) o p.1 p.2|) * ENNReal.ofReal (pObs aPrev o)
          ∂(M.μO.prod M.μO) ≤ ENNReal.ofReal (2 * A2.γ) * ENNReal.ofReal (pObs aPrev o) := by
        intro o
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        have hm1o : Measurable (fun p : O × O ↦ ENNReal.ofReal |B θ (a₁ p.1) o p.1 p.2|) :=
          (continuous_abs.measurable.comp ((hm_B θ).comp (measurable_id.prodMk measurable_const)))
            |>.ennreal_ofReal
        rw [lintegral_add_left hm1o, two_mul, ENNReal.ofReal_add A2.γ_pos.le A2.γ_pos.le]
        exact add_le_add (M.lintegral_abs_bridgeKernelB_policy_le A2 θ (m' + 2) ha₁ o)
          (M.lintegral_abs_bridgeKernelB_policy_le A2 M.thetaStar (m' + 2) ha₁ o)
      have htot : ∫⁻ o, ∫⁻ p : O × O, (ENNReal.ofReal |B θ (a₁ p.1) o p.1 p.2| +
            ENNReal.ofReal |B M.thetaStar (a₁ p.1) o p.1 p.2|) * ENNReal.ofReal (pObs aPrev o)
          ∂(M.μO.prod M.μO) ∂M.μO ≤ ENNReal.ofReal (2 * A2.γ) :=
        (lintegral_mono ho_le).trans_eq <| by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            M.lintegral_obsGivenPrevState, mul_one]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (htot.trans_lt ENNReal.ofReal_lt_top)
    have hK_eq : ∫ q, K q ∂((M.μO.prod M.μO).prod M.μO) =
        M.condExpBellmanDiffGivenStateSigma A2 θ M.thetaStar π m' s σ := by
      rw [integral_prod_symm _ hK_int, M.condExpBellmanDiffGivenStateSigma_apply]
      refine integral_congr_ae (ae_of_all _ fun o ↦ ?_)
      have hint_b : ∀ θ₁ : Θ, Integrable (fun p : O × O ↦ V p * B θ₁ (a₁ p.1) o p.1 p.2)
          (M.μO.prod M.μO) := fun θ₁ ↦ by
        have hm_b : Measurable (fun p : O × O ↦ B θ₁ (a₁ p.1) o p.1 p.2) :=
          measurable_act_choice (ha₁.comp measurable_fst) fun a' ↦
            (M.measurable_bridgeKernelB A2 θ₁ (m' + 2) a').comp
              (measurable_const.prodMk measurable_id)
        have hb_int : Integrable (fun p : O × O ↦ B θ₁ (a₁ p.1) o p.1 p.2) (M.μO.prod M.μO) :=
          ⟨hm_b.aestronglyMeasurable, by
            simpa only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs] using
              (M.lintegral_abs_bridgeKernelB_policy_le A2 θ₁ (m' + 2) ha₁ o).trans_lt
                ENNReal.ofReal_lt_top⟩
        exact (hb_int.norm.const_mul (A2.γ * (M.H : ℝ))).mono' (hmV.mul hm_b).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hV_bdd p) (abs_nonneg _))
      dsimp only
      rw [show (fun p : O × O ↦ K (p, o)) = fun p ↦
            (V p * B θ (a₁ p.1) o p.1 p.2 - V p * B M.thetaStar (a₁ p.1) o p.1 p.2) *
              pObs aPrev o from funext fun _ ↦ by dsimp [K]; ring,
        integral_mul_const, integral_sub (hint_b θ) (hint_b M.thetaStar),
        integral_prod _ (hint_b θ), integral_prod _ (hint_b M.thetaStar)]
      congr 1
      have hfb : ∀ θ₁ : Θ, ∫ o₁, ∫ o₂, V (o₁, o₂) * B θ₁ (a₁ o₁) o o₁ o₂ ∂M.μO ∂M.μO =
          M.finiteBellmanOp A2 θ₁ π (m' + 1) (M.valueFun A2 θ π (m' + 2))
            (fullHistSnoc σ o) := fun θ₁ ↦ by
        rw [M.finiteBellmanOp_apply]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ by
          simp only [V, a₁, B, tailMirror_fullHistSnoc, lastObs_fullHistSnoc]))
      rw [hfb θ, hfb M.thetaStar]
    have hK_o : ∀ p : O × O, ∫ o : O, K (p, o) ∂M.μO =
        V p * ∫ o, (B θ (a₁ p.1) o p.1 p.2 - B M.thetaStar (a₁ p.1) o p.1 p.2) *
          pObs aPrev o ∂M.μO := fun p ↦ by
      rw [show (fun o ↦ K (p, o)) = fun o ↦ V p * ((B θ (a₁ p.1) o p.1 p.2 -
          B M.thetaStar (a₁ p.1) o p.1 p.2) * pObs aPrev o) from
        funext fun _ ↦ by dsimp [K]; ring, integral_const_mul]
    have hint_aa' : ∀ a a' : A, Integrable (fun p : O × O ↦
        |∫ o, (B θ a' o p.1 p.2 - B M.thetaStar a' o p.1 p.2) * pObs a o ∂M.μO|)
        (M.μO.prod M.μO) := fun a a' ↦
      (M.integrable_bridgeDiff_mul_obsGivenPrevState A2 θ M.thetaStar m' a a' s)
        |>.integral_prod_left.abs
    have hint_rhs : Integrable (fun p : O × O ↦ A2.γ * (M.H : ℝ) * ∑ a : A, ∑ a' : A,
        |∫ o, (B θ a' o p.1 p.2 - B M.thetaStar a' o p.1 p.2) * pObs a o ∂M.μO|)
        (M.μO.prod M.μO) :=
      (integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun a' _ ↦ hint_aa' a a').const_mul _
    rw [← hK_eq, integral_prod _ hK_int, integral_congr_ae (ae_of_all _ hK_o)]
    calc |∫ p : O × O, V p * ∫ o, (B θ (a₁ p.1) o p.1 p.2 - B M.thetaStar (a₁ p.1) o p.1 p.2) *
            pObs aPrev o ∂M.μO ∂(M.μO.prod M.μO)|
        ≤ ∫ p : O × O, |V p * ∫ o, (B θ (a₁ p.1) o p.1 p.2 - B M.thetaStar (a₁ p.1) o p.1 p.2) *
            pObs aPrev o ∂M.μO| ∂(M.μO.prod M.μO) := abs_integral_le_integral_abs
      _ ≤ ∫ p : O × O, A2.γ * (M.H : ℝ) * ∑ a : A, ∑ a' : A, |∫ o,
            (B θ a' o p.1 p.2 - B M.thetaStar a' o p.1 p.2) * pObs a o ∂M.μO|
            ∂(M.μO.prod M.μO) := by
          refine integral_mono (hK_int.integral_prod_left.congr (ae_of_all _ hK_o)).abs
            hint_rhs fun p ↦ ?_
          rw [abs_mul]
          let g : A → A → ℝ := fun a a' ↦
            |∫ o, (B θ a' o p.1 p.2 - B M.thetaStar a' o p.1 p.2) * pObs a o ∂M.μO|
          have hsum_ge : g aPrev (a₁ p.1) ≤ ∑ a : A, ∑ a' : A, g a a' :=
            (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (a₁ p.1))).trans
              (Finset.single_le_sum (f := fun a : A ↦ ∑ a' : A, g a a')
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ aPrev))
          exact mul_le_mul (hV_bdd p) hsum_ge (abs_nonneg _)
            (mul_nonneg A2.γ_pos.le (Nat.cast_nonneg M.H))
      _ = RHS := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun a _ ↦
            integrable_finsetSum Finset.univ fun a' _ ↦ hint_aa' a a']
          congr 1; exact Finset.sum_congr rfl fun a _ ↦
            integral_finsetSum Finset.univ fun a' _ ↦ hint_aa' a a'
  exact M.stateError_le_of_condExp_le A2 θ M.thetaStar π m' s hRHS_nn hbound_σ

/-- Regret transformation bound (`Lemma \ref{regret-transform}`, `appendix.tex:1696-1833`):
for any model $\theta$, deterministic policy $\pi$, mixing policy $\overline{\pi}$, and step
$2 \le h \le H$, the $\overline{\pi}$-expected state-dependent Bellman error at step $h$ is
controlled by the $L^1$ estimating-equation discrepancy of $\mathbb{V}^\theta_{h, a'}$ summed over
action pairs $(a, a') \in \mathcal{A}^2$. -/
theorem lemma_regret_transform [Fintype A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (π : DetPolicy O A) (πBar : MixingPolicy O A)
    {h : ℕ} (h2 : 2 ≤ h) (hle : h ≤ M.H) :
    ∑' π' : DetPolicy O A, (πBar π').toReal *
      ∫ s, M.stateMarginalDet M.thetaStar π' (h - 1) s *
        M.stateError A2 θ M.thetaStar π h s ∂M.μS ≤
      A2.γ ^ 2 * (M.H : ℝ) * ∑ a : A, ∑ a' : A,
        ∫ x, |M.vOp A2 θ h a' (M.obsTripleMix M.thetaStar πBar h a a') x -
          M.obsTripleMix M.thetaStar πBar h a a' x| ∂M.muO3 := by
  obtain ⟨m', rfl⟩ : ∃ m', h = m' + 2 := ⟨h - 2, by omega⟩
  have hmH : m' + 2 ≤ M.H := hle
  have hsub : m' + 2 - 1 = m' + 1 := by omega
  simp only [hsub]
  have hc : Countable πBar.support := πBar.support_countable.to_subtype
  have hC_nn : 0 ≤ 2 * A2.γ * (M.H : ℝ) :=
    mul_nonneg (mul_nonneg zero_le_two A2.γ_pos.le) (Nat.cast_nonneg M.H)
  let f : πBar.support → S → ℝ := fun π' s ↦
    (πBar π'.1).toReal * (M.stateMarginalDet M.thetaStar π'.1 (m' + 1) s *
      M.stateError A2 θ M.thetaStar π (m' + 2) s)
  have hf_sum : ∑' π' : πBar.support, ∫⁻ s, ‖f π' s‖ₑ ∂M.μS ≠ ∞ := by
    have hterm : ∀ π' : πBar.support, ∫⁻ s, ‖f π' s‖ₑ ∂M.μS ≤
        ENNReal.ofReal (2 * A2.γ * (M.H : ℝ)) * πBar π'.1 := fun π' ↦ by
      refine (lintegral_mono fun s ↦ ?_).trans_eq (by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (PMF.apply_ne_top πBar π'.1)),
          M.lintegral_stateMarginalDet_eq_one A1 M.thetaStar π'.1 (m := m' + 1) (by omega),
          mul_one])
      dsimp only [f]
      have hsm_nn := M.stateMarginalDet_nonneg A1 M.thetaStar π'.1 (h := m' + 1) (by omega) s
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
          (mul_nonneg hsm_nn (M.stateError_nonneg ..))),
        ← ENNReal.ofReal_toReal (PMF.apply_ne_top πBar π'.1),
        ← ENNReal.ofReal_mul hC_nn, ← ENNReal.ofReal_mul (mul_nonneg hC_nn ENNReal.toReal_nonneg)]
      exact ENNReal.ofReal_le_ofReal <| (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (M.lemma_eupperbound A2 θ M.thetaStar π (by omega) hmH s) hsm_nn)
        ENNReal.toReal_nonneg).trans_eq (by
          rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; ring)
    exact ((tsum_le_tsum hterm).trans_eq (by
      rw [ENNReal.tsum_mul_left, tsum_pmf_support_eq_one, mul_one])).trans_lt
      ENNReal.ofReal_lt_top |>.ne
  have hm_f : ∀ π' : πBar.support, AEStronglyMeasurable (f π') M.μS := fun π' ↦
    (((M.measurable_stateMarginalDet M.thetaStar π'.1 (m' + 1)).mul
      (M.measurable_stateError A2 θ M.thetaStar π (m' + 2))).const_mul _).aestronglyMeasurable
  have hLHS_eq : ∑' π' : DetPolicy O A, (πBar π').toReal *
        ∫ s, M.stateMarginalDet M.thetaStar π' (m' + 1) s *
          M.stateError A2 θ M.thetaStar π (m' + 2) s ∂M.μS =
      ∫ s, M.mixStateMarg πBar (m' + 1) s * M.stateError A2 θ M.thetaStar π (m' + 2) s ∂M.μS := by
    rw [tsum_pmf_mul_eq_subtype, show (fun s ↦ M.mixStateMarg πBar (m' + 1) s *
          M.stateError A2 θ M.thetaStar π (m' + 2) s) = fun s ↦ ∑' π' : πBar.support, f π' s from
        funext fun s ↦ by
          dsimp only [f]; rw [M.mixStateMarg_apply, tsum_pmf_mul_eq_subtype, ← tsum_mul_right]
          exact tsum_congr fun _ ↦ by ring,
      MeasureTheory.integral_tsum hm_f hf_sum]
    exact tsum_congr fun _ ↦ by dsimp only [f]; rw [integral_const_mul]
  have hint_lhs : Integrable (fun s ↦ M.mixStateMarg πBar (m' + 1) s *
      M.stateError A2 θ M.thetaStar π (m' + 2) s) M.μS :=
    ((M.integrable_mixStateMarg A1 πBar (m := m' + 1) (by omega)).1.norm.const_mul
      (2 * A2.γ * (M.H : ℝ))).mono' (((M.measurable_mixStateMarg A1 πBar (by omega)).mul
      (M.measurable_stateError A2 θ M.thetaStar π (m' + 2))).aestronglyMeasurable)
      (ae_of_all _ fun s ↦ by
        have hnn := M.mixStateMarg_nonneg A1 πBar (m := m' + 1) (by omega) s
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_of_nonneg (M.stateError_nonneg ..),
          Real.norm_eq_abs, abs_of_nonneg hnn, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (M.lemma_eupperbound A2 θ M.thetaStar π (by omega) hmH s) hnn)
  have hpair := fun a a' : A ↦ M.single_action_pair_bound A2 θ πBar hmH a a'
  have hint_rhs := (integrable_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun a' _ ↦ (hpair a a').1).const_mul (A2.γ * (M.H : ℝ))
  rw [hLHS_eq]
  calc ∫ s, M.mixStateMarg πBar (m' + 1) s * M.stateError A2 θ M.thetaStar π (m' + 2) s ∂M.μS
      ≤ ∫ s, A2.γ * (M.H : ℝ) * ∑ a : A, ∑ a' : A, M.mixStateMarg πBar (m' + 1) s *
          ∫ p : O × O, |∫ o : O, (M.bridgeKernelB A2 θ (m' + 2) a' o p.1 p.2 -
            M.bridgeKernelB A2 M.thetaStar (m' + 2) a' o p.1 p.2) *
            M.obsGivenPrevState M.thetaStar (m' + 1) a s o ∂M.μO| ∂(M.μO.prod M.μO) ∂M.μS := by
        refine integral_mono hint_lhs hint_rhs fun s ↦ ?_
        refine (mul_le_mul_of_nonneg_left (M.stateError_le_sum_obs_integral A2 θ π hmH s)
          (M.mixStateMarg_nonneg A1 πBar (m := m' + 1) (by omega) s)).trans_eq ?_
        rw [← mul_assoc, mul_comm (M.mixStateMarg πBar (m' + 1) s), mul_assoc, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
    _ = A2.γ * (M.H : ℝ) * ∑ a : A, ∑ a' : A, ∫ s, M.mixStateMarg πBar (m' + 1) s *
          ∫ p : O × O, |∫ o : O, (M.bridgeKernelB A2 θ (m' + 2) a' o p.1 p.2 -
            M.bridgeKernelB A2 M.thetaStar (m' + 2) a' o p.1 p.2) *
            M.obsGivenPrevState M.thetaStar (m' + 1) a s o ∂M.μO| ∂(M.μO.prod M.μO) ∂M.μS := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun a' _ ↦ (hpair a a').1]
        congr 1; exact Finset.sum_congr rfl fun a _ ↦
          integral_finsetSum Finset.univ fun a' _ ↦ (hpair a a').1
    _ ≤ A2.γ * (M.H : ℝ) * ∑ a : A, ∑ a' : A, A2.γ *
          ∫ x, |M.vOp A2 θ (m' + 2) a' (M.obsTripleMix M.thetaStar πBar (m' + 2) a a') x -
            M.obsTripleMix M.thetaStar πBar (m' + 2) a a' x| ∂M.muO3 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun a' _ ↦
          (hpair a a').2) (mul_nonneg A2.γ_pos.le (Nat.cast_nonneg M.H))
    _ = A2.γ ^ 2 * (M.H : ℝ) * ∑ a : A, ∑ a' : A,
          ∫ x, |M.vOp A2 θ (m' + 2) a' (M.obsTripleMix M.thetaStar πBar (m' + 2) a a') x -
            M.obsTripleMix M.thetaStar πBar (m' + 2) a a' x| ∂M.muO3 := by
        simp_rw [← Finset.mul_sum]; ring

end EpisodicPOMDP

end Papers.arxiv_2204_09787
