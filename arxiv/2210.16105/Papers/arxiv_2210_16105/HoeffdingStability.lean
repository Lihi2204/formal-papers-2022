module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Dun, Mirian Hipolito, Chris Jermaine,
   Dimitrios Dimitriadis, Anastasios Kyrillidis, "Efficient and Light-Weight Federated Learning
   via Asynchronous Distributed Dropout", arXiv:2210.16105 (v1),
   https://arxiv.org/abs/2210.16105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16105.PerturbationStability
public import Papers.arxiv_2210_16105.SurrogateConcentration

/-!
# Hoeffding-Plus-Markov Trajectory Stability (`AsyncDrop`)

This module formalizes the sharpened Hoeffding-plus-Markov weight perturbation ball-stay bound
from Appendix D.6 of arXiv:2210.16105 (v1) in Lean with standard Lean axioms, separating per-step
surrogate prediction concentration from scalar residual Markov contraction.

## Main declarations

* `Papers.arxiv_2210_16105.prob_trajBallEvent_inter_tildePred_diff_ge_le`: trajectory-level
  stopped Hoeffding tail bound on the active surrogate prediction discrepancy.
* `Papers.arxiv_2210_16105.prob_trajBallEvent_ge_of_hoeffding_markov`: tightened Hoeffding plus
  scalar Markov trajectory stability bound separating surrogate discrepancy concentration from the
  global residual contraction.

## Source correspondence

* Appendix D.6 (`AsyncDrop.tex`, lines 1540–1580): perturbation ball exit probability via
  telescoping gradients, geometric contraction sum, Hoeffding concentration, and Markov's
  inequality.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set WithLp Finset
open scoped ENNReal NNReal RealInnerProductSpace BigOperators unitInterval

namespace Papers.arxiv_2210_16105

noncomputable section

private lemma measurable_tildePred_traj {n S m p d T : ℕ} (η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) (δ : ℕ → ℕ)
    (s t_w : ℕ) (r : Fin m) (i : Fin n) :
    Measurable (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
      tildePred (extendMasks Ms s) a X
        (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w) r i) := by
  have heq : (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
        tildePred (extendMasks Ms s) a X
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w) r i) =
      fun Ms ↦ ∑ r' : Fin m, ∑ j : Fin p,
        mixingCoeff (extendMasks Ms s) r r' * a r' j *
          relu ⟪X i j, asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w r'⟫ :=
    funext fun Ms ↦ tildePred_eq_sum_mixingCoeff _ a X _ r i
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun r' _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hm_mix : Measurable (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
      mixingCoeff (extendMasks Ms s) r r') := by
    simp only [mixingCoeff_def]
    exact (((measurable_filterActiveInd r).comp (measurable_extendMasks T S m s)).div
      ((measurable_filterNormalizer r).comp (measurable_extendMasks T S m s))).mul
        (Finset.measurable_sum Finset.univ fun u _ ↦
          ((measurable_maskEntry u r).comp (measurable_extendMasks T S m s)).mul
            ((measurable_maskEntry u r').comp (measurable_extendMasks T S m s)))
  have hm_rel : Measurable (fun Ms : Fin T → Fin S → Fin m → ℝ ↦ relu ⟪X i j,
      asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w r'⟫) :=
    ((continuous_id.max continuous_const).comp
      (Continuous.inner continuous_const continuous_id)).measurable.comp
        ((measurable_pi_apply r').comp
          (measurable_asyncDropFreshTrajectory T η a X y W₀ δ t_w))
  exact (hm_mix.mul_const _).mul hm_rel

lemma prob_trajBallEvent_inter_tildePred_diff_ge_le {n S m p d T : ℕ} (ξ : I) (η : ℝ)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) (y : EuclideanSpace ℝ (Fin n))
    (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) (δ : ℕ → ℕ) {κ R Brow t_hoeff : ℝ}
    (hR : 0 ≤ R) (hBrow : 0 ≤ Brow)
    (hinner : ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2)
    (hrow : ∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ Brow)
    (ht : (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m ≤ t_hoeff)
    (s : Fin T) (r : Fin m) (i : Fin n) :
    (maskSeqMeasure T S m ξ).real
        {Ms | Ms ∈ trajBallEvent T S η a X y W₀ δ R s ∧
          t_hoeff ≤ filterActiveInd (Ms s) r *
            |tildePred (Ms s) a X
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r i -
              predVec (ξ : ℝ) a X
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) i|} ≤
      2 * Real.exp (-(t_hoeff -
        (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m) ^ 2 / (8 * n * κ ^ 2)) := by
  obtain ⟨T', hT_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt s.isLt.bot_lt)
  subst hT_eq
  set μ := maskSeqMeasure (T' + 1) S m ξ
  let ks : Fin (T' + 1) := s
  let B : Set (Fin (T' + 1) → Fin S → Fin m → ℝ) :=
    {Ms | Ms ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R (s : ℕ) ∧
      t_hoeff ≤ filterActiveInd (Ms s) r *
        |tildePred (Ms s) a X
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ ((s : ℕ) - δ s)) r i -
          predVec (ξ : ℝ) a X
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ ((s : ℕ) - δ s)) i|}
  have hm_B : MeasurableSet B := by
    have hm_e := measurableSet_trajBallEvent (T' + 1) S η a X y W₀ δ R (s : ℕ)
    have hm_ind : Measurable (fun Ms : Fin (T' + 1) → Fin S → Fin m → ℝ ↦
        filterActiveInd (Ms s) r) :=
      (measurable_filterActiveInd r).comp (measurable_pi_apply s)
    have hm_tp : Measurable (fun Ms : Fin (T' + 1) → Fin S → Fin m → ℝ ↦
        tildePred (Ms s) a X
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ ((s : ℕ) - δ s)) r i) := by
      have heq := measurable_tildePred_traj (S := S) (T := T' + 1) η a X y W₀ δ s
        ((s : ℕ) - δ s) r i
      simpa only [extendMasks_of_lt _ s.isLt] using heq
    have hm_pv : Measurable (fun Ms : Fin (T' + 1) → Fin S → Fin m → ℝ ↦
        predVec (ξ : ℝ) a X
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ ((s : ℕ) - δ s)) i) :=
      (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i :
          EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.measurable.comp
        (measurable_predVec_of_measurable (ξ : ℝ) a X
          (measurable_asyncDropFreshTrajectory (T' + 1) η a X y W₀ δ ((s : ℕ) - δ s)))
    have hm_t : MeasurableSet {Ms : Fin (T' + 1) → Fin S → Fin m → ℝ |
        t_hoeff ≤ filterActiveInd (Ms s) r *
          |tildePred (Ms s) a X
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ ((s : ℕ) - δ s)) r i -
            predVec (ξ : ℝ) a X
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ ((s : ℕ) - δ s)) i|} :=
      measurableSet_le measurable_const
        (hm_ind.mul (continuous_abs.measurable.comp (hm_tp.sub hm_pv)))
    exact hm_e.inter hm_t
  let bound : ℝ := 2 * Real.exp (-(t_hoeff -
    (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m) ^ 2 / (8 * n * κ ^ 2))
  let F : (Fin (T' + 1) → Fin S → Fin m → ℝ) → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  let G : (Fin (T' + 1) → Fin S → Fin m → ℝ) → ℝ :=
    (trajBallEvent (T' + 1) S η a X y W₀ δ R (s : ℕ)).indicator (fun _ ↦ bound)
  have hF_int : Integrable F μ :=
    integrable_indicator_of_ae_bound ξ hm_B measurable_const 1 zero_le_one
      (ae_of_all _ fun _ _ ↦ by norm_num)
  have hG_int : Integrable G μ :=
    integrable_indicator_of_ae_bound ξ
      (measurableSet_trajBallEvent (T' + 1) S η a X y W₀ δ R (s : ℕ))
      measurable_const bound (by positivity)
      (ae_of_all _ fun _ _ ↦ (abs_of_nonneg (by positivity)).le)
  have hG_indep : ∀ M Ms', G (ks.insertNth M Ms') = G (ks.insertNth (fun _ _ ↦ 0) Ms') := by
    intro M Ms'
    have hiff := mem_trajBallEvent_insertNth_iff η a X y W₀ δ R ks M (fun _ _ ↦ 0) Ms'
      (le_rfl : (s : ℕ) ≤ (ks : ℕ))
    by_cases hmem :
        ks.insertNth (fun _ _ ↦ 0) Ms' ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R (s : ℕ)
    · have hmem' := hiff.mpr hmem
      simp only [G, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
    · have hmem' : ks.insertNth M Ms' ∉ trajBallEvent (T' + 1) S η a X y W₀ δ R (s : ℕ) := by
        rwa [hiff]
      simp only [G, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
  have hstep : ∀ Ms' : Fin T' → Fin S → Fin m → ℝ,
      ∫ M : Fin S → Fin m → ℝ, F (ks.insertNth M Ms') ∂(stepMaskMeasure S m ξ) ≤
        G (ks.insertNth (fun _ _ ↦ 0) Ms') := by
    intro Ms'
    by_cases hmem :
        ks.insertNth (fun _ _ ↦ 0) Ms' ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R (s : ℕ)
    · have hmem' : ∀ M : Fin S → Fin m → ℝ,
          ks.insertNth M Ms' ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R (s : ℕ) := fun M ↦
        (mem_trajBallEvent_insertNth_iff η a X y W₀ δ R ks M (fun _ _ ↦ 0) Ms'
          (le_rfl : (s : ℕ) ≤ (ks : ℕ))).mpr hmem
      let W_del := asyncDropFreshTrajectory η a X y W₀
        (extendMasks (ks.insertNth (fun _ _ ↦ 0) Ms')) δ ((s : ℕ) - δ s)
      have hW_del_bd : ∀ r' : Fin m, ‖W_del r' - W₀ r'‖ ≤ R := fun r' ↦
        ((mem_trajBallEvent_iff.mp hmem) ((s : ℕ) - δ s) (Nat.sub_le _ _) r').trans
          (by linarith only [hR])
      let E_M : Set (Fin S → Fin m → ℝ) := {M | t_hoeff ≤ filterActiveInd M r *
        |tildePred M a X W_del r i - predVec (ξ : ℝ) a X W_del i|}
      have hm_EM : MeasurableSet E_M := by
        have hm_tp : Measurable (fun M : Fin S → Fin m → ℝ ↦ tildePred M a X W_del r i) := by
          have heq : (fun M : Fin S → Fin m → ℝ ↦ tildePred M a X W_del r i) =
              fun M ↦ ∑ r' : Fin m, ∑ j : Fin p,
                mixingCoeff M r r' * a r' j * relu ⟪X i j, W_del r'⟫ :=
            funext fun M ↦ tildePred_eq_sum_mixingCoeff M a X W_del r i
          rw [heq]
          exact Finset.measurable_sum Finset.univ fun r' _ ↦
            Finset.measurable_sum Finset.univ fun j _ ↦
              ((measurable_mixingCoeff r r').mul_const _).mul_const _
        exact measurableSet_le measurable_const
          ((measurable_filterActiveInd r).mul (continuous_abs.measurable.comp (hm_tp.sub_const _)))
      have hF_eq : (fun M : Fin S → Fin m → ℝ ↦ F (ks.insertNth M Ms')) =
          E_M.indicator (fun _ ↦ (1 : ℝ)) := by
        funext M
        have hW_eq := asyncDropFreshTrajectory_insertNth_le η a X y W₀ δ ks M (fun _ _ ↦ 0) Ms'
          (Nat.sub_le (s : ℕ) (δ s) : (s : ℕ) - δ s ≤ (ks : ℕ))
        have hM_eq : (ks.insertNth (α := fun _ ↦ Fin S → Fin m → ℝ) M Ms') s = M := by
          change (ks.insertNth (α := fun _ ↦ Fin S → Fin m → ℝ) M Ms') ks = M
          exact Fin.insertNth_apply_same (α := fun _ ↦ Fin S → Fin m → ℝ) ks M Ms'
        by_cases hEM : M ∈ E_M
        · have hB : ks.insertNth M Ms' ∈ B := by
            refine ⟨hmem' M, ?_⟩
            rw [hM_eq, hW_eq]
            exact hEM
          simp only [F, Set.indicator_of_mem hB, Set.indicator_of_mem hEM]
        · have hnB : ks.insertNth M Ms' ∉ B := by
            intro hB
            apply hEM
            have hcond := hB.2
            rw [hM_eq, hW_eq] at hcond
            exact hcond
          simp only [F, Set.indicator_of_notMem hnB, Set.indicator_of_notMem hEM]
      rw [hF_eq, integral_indicator hm_EM, setIntegral_const, smul_eq_mul, mul_one]
      simp only [G, Set.indicator_of_mem hmem]
      exact prob_filterActiveInd_mul_abs_tildePred_sub_gt_le ξ ha hX hBrow hW_del_bd hinner hrow
        ht r i
    · have hF0 : (fun M : Fin S → Fin m → ℝ ↦ F (ks.insertNth M Ms')) = fun _ ↦ 0 := by
        funext M
        have hnot : ks.insertNth M Ms' ∉ B := fun hB ↦ by
          have hmem' : ks.insertNth (fun _ _ ↦ 0) Ms' ∈
              trajBallEvent (T' + 1) S η a X y W₀ δ R (s : ℕ) :=
            (mem_trajBallEvent_insertNth_iff η a X y W₀ δ R ks M (fun _ _ ↦ 0) Ms'
              (le_rfl : (s : ℕ) ≤ (ks : ℕ))).mp hB.1
          exact hmem hmem'
        simp only [F, Set.indicator_of_notMem hnot]
      rw [hF0, integral_zero]
      simp only [G, Set.indicator_of_notMem hmem, le_rfl]
  have hpi := integral_pi_step_bound ξ ks F G hF_int hG_int hG_indep hstep
  have hB_eq : μ.real B = ∫ Ms, F Ms ∂μ := by
    rw [integral_indicator hm_B, setIntegral_const, smul_eq_mul, mul_one]
  have hG_le : ∫ Ms, G Ms ∂μ ≤ bound := calc
    ∫ Ms, G Ms ∂μ ≤ ∫ _Ms : Fin (T' + 1) → Fin S → Fin m → ℝ, bound ∂μ :=
        integral_mono hG_int (integrable_const _) fun Ms ↦ by
          by_cases hmem : Ms ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R (s : ℕ)
          · simp [G, hmem]
          · simp only [G, Set.indicator_of_notMem hmem]; positivity
    _ = bound := by simp [integral_const, smul_eq_mul, probReal_univ]
  exact (hB_eq ▸ hpi).trans hG_le

/-- **Appendix D.6 Hoeffding-plus-Markov trajectory stability bound**: splitting
$\|\mathbf{g}_{s,r}\|_2$ into active surrogate prediction discrepancy and global prediction
residual yields a Hoeffding union bound of $2 T m n \exp(\dots)$ over `(s, r, i)` plus a single
scalar Markov bound on $\sum_{s < T} 1_{E_s} \eta \sqrt{n / m} \|\mathbf{u}_{s - \delta_s} -
\mathbf{y}\|_2$ with no $m$-factor multiplying $\sqrt{n / m}$. -/
theorem prob_trajBallEvent_ge_of_hoeffding_markov {n S m p d T E : ℕ} (ξ : I) {η : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hS : 0 < S) (hξ : 0 < (ξ : ℝ)) (hη : 0 < η)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) {y : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ i : Fin n, |y i| ≤ C)
    {W₀ : Fin m → EuclideanSpace ℝ (Fin d)} (δ : ℕ → ℕ) {κ R Brow B lam0 t_hoeff : ℝ}
    (hκ : 0 ≤ κ) (hR : 0 < R) (hBrow : 0 ≤ Brow) (hB : 0 ≤ B)
    (hlam0 : 0 < lam0)
    (hinf : lam0 ≤ (infNtkMatrix_isHermitian X).eigenvalues₀
      ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩)
    (hδ : IsBoundedDelaySchedule E δ)
    (hflip_bd : 6 * (n : ℝ) * Real.sqrt n * (B / m) ≤ lam0 / 8)
    (hstep_eta : 72 * ((E : ℝ) + 1) * (n : ℝ) ^ 2 * η ≤ lam0)
    (hball_eta : η * (2 * (n : ℝ) * κ + (n : ℝ) / Real.sqrt m * C) ≤ R / 2)
    (hfrob0 : weightsFrobNorm W₀ ≤ κ * Real.sqrt (2 * m * d) - Real.sqrt m * R)
    (hinner : ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2)
    (hrow : ∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ Brow)
    (hflip : ∀ (i : Fin n) (j : Fin p), ((actFlipSet (X i j) R W₀).card : ℝ) ≤ B)
    (hlam : ∀ W : Fin m → EuclideanSpace ℝ (Fin d), (∀ r : Fin m, ‖W r - W₀ r‖ ≤ R) →
      lam0 / 2 ≤ (ntkMatrix_isHermitian a X W).eigenvalues₀
        ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩)
    (ht_bias : (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m ≤ t_hoeff)
    (ht_step : (T : ℝ) * η * ((n : ℝ) / Real.sqrt m) * t_hoeff ≤ R / 4) :
    1 - 2 * (T * m * n : ℝ) * Real.exp (-(t_hoeff -
          (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m) ^ 2 / (8 * n * κ ^ 2)) -
        (4 / R) * Real.sqrt ((n : ℝ) / m) *
          ((8 * Real.sqrt 2 / ((ξ : ℝ) * activeProb (ξ : ℝ) S * lam0)) *
              Real.sqrt (mseLoss (ξ : ℝ) a X y W₀) +
            (T : ℝ) * η *
              Real.sqrt (asyncDropNeighborhood m n d S E (ξ : ℝ) η κ R Brow lam0)) ≤
      (maskSeqMeasure T S m ξ).real (trajBallEvent T S η a X y W₀ δ R T) := by
  set μ := maskSeqMeasure T S m ξ
  set θ := activeProb (ξ : ℝ) S
  set M₀ := mseLoss (ξ : ℝ) a X y W₀
  set N := asyncDropNeighborhood m n d S E (ξ : ℝ) η κ R Brow lam0
  set γ : ℝ := (ξ : ℝ) * θ * η * lam0 / 4
  set ρ : ℝ := 1 - γ
  have hξ1 : (ξ : ℝ) ≤ 1 := ξ.2.2
  have hθ_pos : 0 < θ := by
    dsimp only [θ]; rw [activeProb_def]
    have hpow_lt : (1 - (ξ : ℝ)) ^ S < 1 := pow_lt_one₀ (sub_nonneg.mpr hξ1) (by linarith) hS.ne'
    linarith only [hpow_lt]
  have hlam0_le : lam0 ≤ 1 := lam0_le_one_of_le_eigenvalues₀ hn hX hinf
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnsq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
  have hη_le : η ≤ lam0 / 72 := by
    have h1 : (n : ℝ) ^ 2 * η ≤ ((E : ℝ) + 1) * (n : ℝ) ^ 2 * η := by
      have : 0 ≤ (n : ℝ) ^ 2 * η := by positivity
      nlinarith only [this]
    have h2 : 4 * (n : ℝ) ^ 2 * η ≤ lam0 / 18 := by linarith only [h1, hstep_eta]
    have h3 : 4 * 1 * η ≤ 4 * (n : ℝ) ^ 2 * η :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnsq1 (by norm_num)) hη.le
    linarith only [h2, h3]
  have hγ_pos : 0 < γ := by positivity
  have hγ_le : γ ≤ 1 := by
    have hθ1 : θ ≤ 1 := activeProb_le_one hξ1 S
    calc
      (ξ : ℝ) * θ * η * lam0 / 4 ≤ 1 * 1 * (lam0 / 72) * 1 / 4 := by gcongr
      _ = lam0 / 288 := by ring
      _ ≤ 1 := by linarith only [hlam0_le]
  have hbias0 : 0 ≤ (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m := by
    have h1ξ : 0 ≤ 1 - (ξ : ℝ) := sub_nonneg.mpr hξ1
    positivity
  have ht0 : 0 ≤ t_hoeff := hbias0.trans ht_bias
  let B_hoeff : Fin T × Fin m × Fin n → Set (Fin T → Fin S → Fin m → ℝ) := fun q ↦
    {Ms | Ms ∈ trajBallEvent T S η a X y W₀ δ R (q.1 : ℕ) ∧
      t_hoeff ≤ filterActiveInd (Ms q.1) q.2.1 *
        |tildePred (Ms q.1) a X
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ ((q.1 : ℕ) - δ q.1))
            q.2.1 q.2.2 -
          predVec (ξ : ℝ) a X
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ ((q.1 : ℕ) - δ q.1))
            q.2.2|}
  let S_res : (Fin T → Fin S → Fin m → ℝ) → ℝ := fun Ms ↦ ∑ s ∈ Finset.range T,
    (trajBallEvent T S η a X y W₀ δ R s).indicator
      (fun Ms ↦ η * Real.sqrt ((n : ℝ) / m) *
        ‖predVec (ξ : ℝ) a X
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) - y‖) Ms
  let M_res : Set (Fin T → Fin S → Fin m → ℝ) := {Ms | R / 4 < S_res Ms}
  let N_bin : Set (Fin T → Fin S → Fin m → ℝ) := {Ms | ¬ ∀ t : Fin T, IsBinaryMask (Ms t)}
  have hsub : (trajBallEvent T S η a X y W₀ δ R T)ᶜ ⊆
      (⋃ q : Fin T × Fin m × Fin n, B_hoeff q) ∪ M_res ∪ N_bin := by
    intro Ms hMs
    by_cases hbin : ∀ t : Fin T, IsBinaryMask (Ms t)
    · by_cases hH : Ms ∈ ⋃ q : Fin T × Fin m × Fin n, B_hoeff q
      · exact Or.inl (Or.inl hH)
      · by_cases hM : Ms ∈ M_res
        · exact Or.inl (Or.inr hM)
        · exfalso
          obtain ⟨r, hr_gt⟩ := trajBallEvent_compl_subset_sum_grad hη.le a X y W₀ hδ hMs
          have hM_le : S_res Ms ≤ R / 4 := by
            simpa only [M_res, Set.mem_ofPred_eq, not_lt] using hM
          have hterm_le : ∀ s ∈ Finset.range T,
              (trajBallEvent T S η a X y W₀ δ R s).indicator
                (fun Ms ↦ η * ‖aggSurrogateGrad (extendMasks Ms s) a X y
                  (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r‖) Ms ≤
              (trajBallEvent T S η a X y W₀ δ R s).indicator
                (fun Ms ↦ η * ((n : ℝ) / Real.sqrt m) * t_hoeff +
                  η * Real.sqrt ((n : ℝ) / m) *
                    ‖predVec (ξ : ℝ) a X
                      (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) -
                      y‖) Ms := by
            intro s hs
            have hsT : s < T := Finset.mem_range.mp hs
            by_cases hEs : Ms ∈ trajBallEvent T S η a X y W₀ δ R s
            · simp only [Set.indicator_of_mem hEs]
              rw [extendMasks_of_lt Ms hsT]
              let M := Ms ⟨s, hsT⟩
              let W := asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)
              have hM_bin : IsBinaryMask M := hbin ⟨s, hsT⟩
              have htp_coord : ∀ i : Fin n, filterActiveInd M r *
                  |tildePred M a X W r i - predVec (ξ : ℝ) a X W i| ≤ t_hoeff := by
                intro i
                by_contra hlt
                push Not at hlt
                exact hH (Set.mem_iUnion.mpr ⟨(⟨s, hsT⟩, r, i),
                  Set.mem_ofPred_eq.mpr ⟨hEs, le_of_lt hlt⟩⟩)
              have htp_sq :
                  (filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖) ^ 2 ≤
                    (Real.sqrt n * t_hoeff) ^ 2 := by
                have hfi_nonneg : 0 ≤ filterActiveInd M r :=
                  filterActiveInd_nonneg_of_isBinaryMask hM_bin r
                have hfi_sq : (filterActiveInd M r) ^ 2 = filterActiveInd M r := by
                  rcases filterActiveInd_eq_zero_or_one hM_bin r with h0 | h0 <;> simp [h0]
                rw [mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum, mul_pow,
                  Real.sq_sqrt (Nat.cast_nonneg n)]
                calc
                  ∑ i : Fin n, (filterActiveInd M r) ^ 2 *
                      ‖(tildePredVec M a X W r - predVec (ξ : ℝ) a X W) i‖ ^ 2
                    = ∑ i : Fin n, (filterActiveInd M r *
                        |tildePred M a X W r i - predVec (ξ : ℝ) a X W i|) ^ 2 := by
                        refine Finset.sum_congr rfl fun i _ ↦ ?_
                        rw [mul_pow, sq_abs, Real.norm_eq_abs, sq_abs]
                        rfl
                  _ ≤ ∑ _i : Fin n, t_hoeff ^ 2 := Finset.sum_le_sum fun i _ ↦
                        pow_le_pow_left₀ (mul_nonneg hfi_nonneg (abs_nonneg _)) (htp_coord i) 2
                  _ = (n : ℝ) * t_hoeff ^ 2 := by simp
              have htp_norm : filterActiveInd M r *
                  ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ ≤ Real.sqrt n * t_hoeff :=
                le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) ht0) htp_sq
              have hgrad := norm_aggSurrogateGrad_le_of_isBinaryMask hM_bin (ξ : ℝ) ha hX y W r
              have hfi1 : filterActiveInd M r ≤ 1 := filterActiveInd_le_one M r
              have hsqrt_eq : Real.sqrt ((n : ℝ) / m) * Real.sqrt n = (n : ℝ) / Real.sqrt m := by
                rw [Real.sqrt_div (Nat.cast_nonneg n), div_mul_eq_mul_div,
                  Real.mul_self_sqrt (Nat.cast_nonneg n)]
              calc
                η * ‖aggSurrogateGrad M a X y W r‖
                  ≤ η * (Real.sqrt ((n : ℝ) / m) * (filterActiveInd M r *
                      ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ +
                      filterActiveInd M r * ‖predVec (ξ : ℝ) a X W - y‖)) := by
                      refine mul_le_mul_of_nonneg_left ?_ hη.le
                      refine hgrad.trans_eq ?_
                      ring
                _ ≤ η * (Real.sqrt ((n : ℝ) / m) * (Real.sqrt n * t_hoeff +
                      1 * ‖predVec (ξ : ℝ) a X W - y‖)) := by
                      gcongr
                _ = η * ((n : ℝ) / Real.sqrt m) * t_hoeff +
                      η * Real.sqrt ((n : ℝ) / m) * ‖predVec (ξ : ℝ) a X W - y‖ := by
                      calc
                        η * (Real.sqrt ((n : ℝ) / m) * (Real.sqrt n * t_hoeff +
                              1 * ‖predVec (ξ : ℝ) a X W - y‖))
                          = η * (Real.sqrt ((n : ℝ) / m) * Real.sqrt n) * t_hoeff +
                              η * Real.sqrt ((n : ℝ) / m) * ‖predVec (ξ : ℝ) a X W - y‖ := by
                              ring
                        _ = _ := by rw [hsqrt_eq]
            · simp only [Set.indicator_of_notMem hEs, le_rfl]
          have hsum_le : ∑ s ∈ Finset.range T,
                (trajBallEvent T S η a X y W₀ δ R s).indicator
                  (fun Ms ↦ η * ‖aggSurrogateGrad (extendMasks Ms s) a X y
                    (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r‖) Ms ≤
              (T : ℝ) * η * ((n : ℝ) / Real.sqrt m) * t_hoeff + S_res Ms := by
            calc
              _ ≤ ∑ s ∈ Finset.range T,
                    ((trajBallEvent T S η a X y W₀ δ R s).indicator
                      (fun _ ↦ η * ((n : ℝ) / Real.sqrt m) * t_hoeff) Ms +
                    (trajBallEvent T S η a X y W₀ δ R s).indicator
                      (fun Ms ↦ η * Real.sqrt ((n : ℝ) / m) *
                        ‖predVec (ξ : ℝ) a X
                          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) -
                          y‖) Ms) := by
                  refine Finset.sum_le_sum fun s hs ↦ (hterm_le s hs).trans_eq ?_
                  by_cases hmem : Ms ∈ trajBallEvent T S η a X y W₀ δ R s <;> simp [hmem]
              _ = (∑ s ∈ Finset.range T, (trajBallEvent T S η a X y W₀ δ R s).indicator
                      (fun _ ↦ η * ((n : ℝ) / Real.sqrt m) * t_hoeff) Ms) + S_res Ms :=
                  Finset.sum_add_distrib
              _ ≤ (∑ _s ∈ Finset.range T, (η * ((n : ℝ) / Real.sqrt m) * t_hoeff)) + S_res Ms := by
                  refine add_le_add (Finset.sum_le_sum fun s _ ↦ ?_) le_rfl
                  by_cases hmem : Ms ∈ trajBallEvent T S η a X y W₀ δ R s
                  · simp [hmem]
                  · rw [Set.indicator_of_notMem hmem]; positivity
              _ = (T : ℝ) * η * ((n : ℝ) / Real.sqrt m) * t_hoeff + S_res Ms := by
                  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          linarith only [hr_gt, hsum_le, ht_step, hM_le]
    · exact Or.inr (Set.mem_ofPred_eq.mpr hbin)
  have hB_le : μ.real (⋃ q : Fin T × Fin m × Fin n, B_hoeff q) ≤
      2 * (T * m * n : ℝ) * Real.exp (-(t_hoeff -
        (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m) ^ 2 / (8 * n * κ ^ 2)) := by
    calc
      μ.real (⋃ q : Fin T × Fin m × Fin n, B_hoeff q)
        ≤ ∑ q : Fin T × Fin m × Fin n, μ.real (B_hoeff q) := measureReal_iUnion_fintype_le B_hoeff
      _ ≤ ∑ _q : Fin T × Fin m × Fin n, 2 * Real.exp (-(t_hoeff -
            (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m) ^ 2 / (8 * n * κ ^ 2)) :=
          Finset.sum_le_sum fun q _ ↦ prob_trajBallEvent_inter_tildePred_diff_ge_le ξ η ha hX y W₀
            δ hR.le hBrow hinner hrow ht_bias q.1 q.2.1 q.2.2
      _ = 2 * (T * m * n : ℝ) * Real.exp (-(t_hoeff -
            (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m) ^ 2 / (8 * n * κ ^ 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
          ring
  have hS_int_s : ∀ s ∈ Finset.range T, Integrable
      ((trajBallEvent T S η a X y W₀ δ R s).indicator
        (fun Ms ↦ η * Real.sqrt ((n : ℝ) / m) *
          ‖predVec (ξ : ℝ) a X
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) - y‖)) μ := by
    intro s hs
    have h1 := (integrable_trajBallEvent_norm_predVec_sub (S := S) (T := T) ξ η ha hX y W₀ δ hR.le
      (Nat.sub_le s (δ s))).const_mul (η * Real.sqrt ((n : ℝ) / m))
    have heq : (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
          (η * Real.sqrt ((n : ℝ) / m)) *
            (trajBallEvent T S η a X y W₀ δ R s).indicator
              (fun Ms ↦ ‖predVec (ξ : ℝ) a X
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) - y‖) Ms) =
        (trajBallEvent T S η a X y W₀ δ R s).indicator
          (fun Ms ↦ η * Real.sqrt ((n : ℝ) / m) *
            ‖predVec (ξ : ℝ) a X
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) - y‖) := by
      funext Ms
      by_cases hmem : Ms ∈ trajBallEvent T S η a X y W₀ δ R s <;> simp [hmem]
    rwa [← heq]
  have hS_int : Integrable S_res μ := integrable_finsetSum (Finset.range T) hS_int_s
  have hS_nonneg : ∀ᵐ Ms ∂μ, 0 ≤ S_res Ms := ae_of_all _ fun Ms ↦
    Finset.sum_nonneg fun s _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) Ms
  have hgeom : ∑ s ∈ Finset.range T, (Real.sqrt ρ) ^ s ≤ 2 / γ := by
    have hrt : Real.sqrt ρ ≤ 1 - γ / 2 := sqrt_one_sub_le hγ_le
    have hpow : ∀ s : ℕ, (Real.sqrt ρ) ^ s ≤ (1 - γ / 2) ^ s := fun s ↦
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt s
    exact (Finset.sum_le_sum fun s (_ : s ∈ Finset.range T) ↦ hpow s).trans
      ((sum_range_pow_one_sub_le T (by positivity : 0 < γ / 2) (by linarith only [hγ_le])).trans_eq
        (by ring))
  have hS_exp_le : ∫ Ms, S_res Ms ∂μ ≤
      Real.sqrt ((n : ℝ) / m) *
        ((8 * Real.sqrt 2 / ((ξ : ℝ) * θ * lam0)) * Real.sqrt M₀ +
          (T : ℝ) * η * Real.sqrt N) := calc
    ∫ Ms, S_res Ms ∂μ
      = ∑ s ∈ Finset.range T, ∫ Ms, (trajBallEvent T S η a X y W₀ δ R s).indicator
          (fun Ms ↦ η * Real.sqrt ((n : ℝ) / m) *
            ‖predVec (ξ : ℝ) a X
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) - y‖) Ms ∂μ :=
          integral_finsetSum (Finset.range T) hS_int_s
    _ = ∑ s ∈ Finset.range T, (η * Real.sqrt ((n : ℝ) / m)) *
          ∫ Ms, (trajBallEvent T S η a X y W₀ δ R s).indicator
            (fun Ms ↦ ‖predVec (ξ : ℝ) a X
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) - y‖) Ms ∂μ := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← integral_const_mul]
          congr 1; funext Ms
          by_cases hmem : Ms ∈ trajBallEvent T S η a X y W₀ δ R s <;> simp [hmem]
    _ ≤ ∑ s ∈ Finset.range T, (η * Real.sqrt ((n : ℝ) / m)) *
          (Real.sqrt 2 * Real.sqrt M₀ * (Real.sqrt ρ) ^ s + Real.sqrt N) := by
          refine Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact integral_trajBallEvent_norm_predVec_sub_le (S := S) ξ hn hm ha hX hC hy δ hκ
            hR.le hBrow hB hη.le hlam0 hinf hδ hflip_bd hstep_eta hball_eta hfrob0 hinner hrow
            hflip hlam (Finset.mem_range.mp hs)
    _ = (η * Real.sqrt ((n : ℝ) / m) * Real.sqrt 2 * Real.sqrt M₀) *
            ∑ s ∈ Finset.range T, (Real.sqrt ρ) ^ s +
          (T : ℝ) * η * Real.sqrt ((n : ℝ) / m) * Real.sqrt N := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, ← Finset.mul_sum]
          ring
    _ ≤ (η * Real.sqrt ((n : ℝ) / m) * Real.sqrt 2 * Real.sqrt M₀) * (2 / γ) +
          (T : ℝ) * η * Real.sqrt ((n : ℝ) / m) * Real.sqrt N := by gcongr
    _ = Real.sqrt ((n : ℝ) / m) *
          ((8 * Real.sqrt 2 / ((ξ : ℝ) * θ * lam0)) * Real.sqrt M₀ +
            (T : ℝ) * η * Real.sqrt N) := by
          rw [mul_add]
          congr 1
          · dsimp only [γ]
            field_simp [hξ.ne', hθ_pos.ne', hη.ne', hlam0.ne']
            ring
          · ring
  have hM_le : μ.real M_res ≤
      (4 / R) * Real.sqrt ((n : ℝ) / m) *
        ((8 * Real.sqrt 2 / ((ξ : ℝ) * θ * lam0)) * Real.sqrt M₀ +
          (T : ℝ) * η * Real.sqrt N) := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hS_nonneg hS_int (R / 4)
    have hsub_m : M_res ⊆ {Ms | R / 4 ≤ S_res Ms} :=
      fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h))
    have hlt_m : (R / 4) * μ.real M_res ≤ ∫ Ms, S_res Ms ∂μ :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub_m) (by positivity)).trans hmarkov
    have hdiv : μ.real M_res ≤ (4 / R) * ∫ Ms, S_res Ms ∂μ := by
      have hmul := mul_le_mul_of_nonneg_left hlt_m (show 0 ≤ 4 / R by positivity)
      have heq : (4 / R) * ((R / 4) * μ.real M_res) = μ.real M_res := by field_simp [hR.ne']
      linarith only [hmul, heq]
    exact (hdiv.trans (mul_le_mul_of_nonneg_left hS_exp_le (by positivity))).trans_eq (by ring)
  have hN_zero : μ.real N_bin = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.mp (ae_isBinaryMask_maskSeqMeasure T S m ξ)
  have hmeas := measurableSet_trajBallEvent T S η a X y W₀ δ R T
  have hcompl_le : μ.real (trajBallEvent T S η a X y W₀ δ R T)ᶜ ≤
      μ.real (⋃ q : Fin T × Fin m × Fin n, B_hoeff q) + μ.real M_res + μ.real N_bin :=
    (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  rw [← compl_compl (trajBallEvent T S η a X y W₀ δ R T), probReal_compl_eq_one_sub hmeas.compl]
  linarith only [hcompl_le, hB_le, hM_le, hN_zero]

end

end Papers.arxiv_2210_16105
