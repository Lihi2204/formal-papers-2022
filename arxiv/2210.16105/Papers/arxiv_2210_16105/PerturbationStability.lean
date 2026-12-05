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

public import Papers.arxiv_2210_16105.BallInvariance

/-!
# First-Exit Weight Perturbation Bounds and Markov Stability (`AsyncDrop`)

This module formalizes the first-exit telescoping gradient bound and Appendix D.6 Markov weight
perturbation exit bounds for the fresh-mask `AsyncDrop` trajectory in Lean with standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2210_16105.trajBallEvent_compl_subset_sum_grad`: first-exit telescoping inclusion
  on `trajBallEvent`.
* `Papers.arxiv_2210_16105.integrable_trajBallEvent_norm_predVec_sub` and
  `Papers.arxiv_2210_16105.integral_trajBallEvent_norm_predVec_sub_le`: stopped residual norm
  integrability and geometric contraction expectation bound.
* `Papers.arxiv_2210_16105.prob_filter_ball_exit_le_markov` and
  `Papers.arxiv_2210_16105.prob_trajBallEvent_ge_of_markov`: Appendix D.6 Markov exit bounds on
  per-filter and all-filter weight movement.

## Source correspondence

* Appendix D.6 (`AsyncDrop.tex`, lines 1540–1580): perturbation ball exit probability via
  telescoping gradients, geometric contraction sum, and Markov's inequality.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set WithLp Finset
open scoped ENNReal NNReal RealInnerProductSpace BigOperators unitInterval

namespace Papers.arxiv_2210_16105

noncomputable section

/-- First-exit telescoping inclusion: if a mask trajectory leaves the $R/2$-ball around
$\mathbf{W}_0$ by horizon $T$, then some filter $r \in [m]$ accumulates stopped step norms
$\sum_{s < T} 1_{E_s} \eta \|\mathbf{g}_{s,r}\|_2 > R / 2$. -/
theorem trajBallEvent_compl_subset_sum_grad {n S m p d T E : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) {δ : ℕ → ℕ}
    (hδ : IsBoundedDelaySchedule E δ) {R : ℝ}
    {Ms : Fin T → Fin S → Fin m → ℝ}
    (hnot : Ms ∉ trajBallEvent T S η a X y W₀ δ R T) :
    ∃ r : Fin m, R / 2 < ∑ s ∈ Finset.range T,
      (trajBallEvent T S η a X y W₀ δ R s).indicator
        (fun Ms ↦ η * ‖aggSurrogateGrad (extendMasks Ms s) a X y
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r‖) Ms := by
  rw [mem_trajBallEvent_iff] at hnot
  push Not at hnot
  obtain ⟨t₁, ht₁T, r₁, hr₁⟩ := hnot
  have hmin : ∀ k : ℕ, (∃ r : Fin m,
        R / 2 < ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ k r - W₀ r‖) →
      ∃ t₀ ≤ k,
        (∃ r : Fin m,
          R / 2 < ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t₀ r - W₀ r‖) ∧
        ∀ s < t₀, ∀ r : Fin m,
          ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r - W₀ r‖ ≤ R / 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      by_cases hex : ∃ s < k, ∃ r : Fin m,
          R / 2 < ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r - W₀ r‖
      · obtain ⟨s, hsk, hrs⟩ := hex
        obtain ⟨t₀, ht₀s, ht₀_gt, ht₀_min⟩ := ih s hsk hrs
        exact ⟨t₀, ht₀s.trans hsk.le, ht₀_gt, ht₀_min⟩
      · push Not at hex
        exact ⟨k, le_rfl, hk, hex⟩
  obtain ⟨t₀, ht₀_le, ⟨r, hr_gt⟩, ht₀_min⟩ := hmin t₁ ⟨r₁, hr₁⟩
  have ht₀T : t₀ ≤ T := ht₀_le.trans ht₁T
  have htele := asyncDropFreshTrajectory_sub_eq_neg_smul_sum η a X y W₀ (extendMasks Ms) δ r t₀ 0
  rw [zero_add, asyncDropFreshTrajectory_zero] at htele
  have hIco : Finset.Ico 0 t₀ = Finset.range t₀ := Nat.Ico_zero_eq_range t₀
  rw [hIco] at htele
  have hnorm_sum : R / 2 < ∑ s ∈ Finset.range t₀, η *
      ‖aggSurrogateGrad (extendMasks Ms s) a X y
        (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r‖ := by
    have hnorm_eq : ‖(-η) • ∑ s ∈ Finset.range t₀,
          aggSurrogateGrad (extendMasks Ms s) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - min (δ s) s)) r‖ =
        η * ‖∑ s ∈ Finset.range t₀,
          aggSurrogateGrad (extendMasks Ms s) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - min (δ s) s)) r‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hη]
    have hsum_tri : η * ‖∑ s ∈ Finset.range t₀,
          aggSurrogateGrad (extendMasks Ms s) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - min (δ s) s)) r‖ ≤
        ∑ s ∈ Finset.range t₀, η * ‖aggSurrogateGrad (extendMasks Ms s) a X y
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r‖ := by
      calc
        η * ‖∑ s ∈ Finset.range t₀,
              aggSurrogateGrad (extendMasks Ms s) a X y
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - min (δ s) s)) r‖
          ≤ η * ∑ s ∈ Finset.range t₀, ‖aggSurrogateGrad (extendMasks Ms s) a X y
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - min (δ s) s)) r‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) hη
        _ = ∑ s ∈ Finset.range t₀, η * ‖aggSurrogateGrad (extendMasks Ms s) a X y
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r‖ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ ↦ by rw [Nat.min_eq_left (hδ.le_t s)]
    rw [htele, hnorm_eq] at hr_gt
    exact hr_gt.trans_le hsum_tri
  have hmem_pre : ∀ s ∈ Finset.range t₀, Ms ∈ trajBallEvent T S η a X y W₀ δ R s := fun s hs ↦ by
    rw [mem_trajBallEvent_iff]
    intro u hus r'
    exact ht₀_min u (lt_of_le_of_lt hus (Finset.mem_range.mp hs)) r'
  refine ⟨r, hnorm_sum.trans_le ?_⟩
  calc
    ∑ s ∈ Finset.range t₀, η * ‖aggSurrogateGrad (extendMasks Ms s) a X y
        (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r‖
      = ∑ s ∈ Finset.range t₀, (trajBallEvent T S η a X y W₀ δ R s).indicator
          (fun Ms ↦ η * ‖aggSurrogateGrad (extendMasks Ms s) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r‖) Ms :=
          Finset.sum_congr rfl fun s hs ↦ by rw [Set.indicator_of_mem (hmem_pre s hs)]
    _ ≤ ∑ s ∈ Finset.range T, (trajBallEvent T S η a X y W₀ δ R s).indicator
          (fun Ms ↦ η * ‖aggSurrogateGrad (extendMasks Ms s) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r‖) Ms :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht₀T) fun s _ _ ↦
            Set.indicator_nonneg (fun _ _ ↦ by positivity) Ms

lemma integrable_trajBallEvent_norm_predVec_sub {n S m p d T : ℕ} (ξ : I) (η : ℝ)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) (y : EuclideanSpace ℝ (Fin n))
    (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) (δ : ℕ → ℕ) {R : ℝ} (hR : 0 ≤ R)
    {t_e t_w : ℕ} (ht : t_w ≤ t_e) :
    Integrable ((trajBallEvent T S η a X y W₀ δ R t_e).indicator
        (fun Ms ↦ ‖predVec (ξ : ℝ) a X
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w) - y‖))
      (maskSeqMeasure T S m ξ) := by
  let B : ℝ := Real.sqrt n * |(ξ : ℝ)| * Real.sqrt m * (R / 2) +
    ‖predVec (ξ : ℝ) a X W₀ - y‖
  have hm_f : Measurable (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
      ‖predVec (ξ : ℝ) a X (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w) - y‖) :=
    ((measurable_predVec_of_measurable (ξ : ℝ) a X
      (measurable_asyncDropFreshTrajectory T η a X y W₀ δ t_w)).sub_const y).norm
  refine integrable_indicator_of_ae_bound ξ (measurableSet_trajBallEvent T S η a X y W₀ δ R t_e)
    hm_f B (by positivity) (ae_of_all _ fun Ms hMs ↦ ?_)
  rw [abs_of_nonneg (norm_nonneg _)]
  have hW_ball : ∀ r : Fin m,
      ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w r - W₀ r‖ ≤ R / 2 :=
    (mem_trajBallEvent_iff.mp hMs) t_w ht
  have hfrob : weightsFrobNorm (fun r ↦
      asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w r - W₀ r) ≤
      Real.sqrt m * (R / 2) := by
    rw [weightsFrobNorm_def, Real.sqrt_le_left (by positivity)]
    calc
      ∑ r : Fin m, ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w r - W₀ r‖ ^ 2
        ≤ ∑ _r : Fin m, (R / 2) ^ 2 := Finset.sum_le_sum fun r _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hW_ball r) 2
      _ = (Real.sqrt m * (R / 2)) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  have hlip := norm_predVec_sub_le (ξ : ℝ) ha hX
    (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w) W₀
  have heq : predVec (ξ : ℝ) a X
      (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w) - y =
      (predVec (ξ : ℝ) a X (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w) -
        predVec (ξ : ℝ) a X W₀) + (predVec (ξ : ℝ) a X W₀ - y) := by abel
  rw [heq]
  have hmul : Real.sqrt n * |(ξ : ℝ)| * weightsFrobNorm (fun r ↦
        asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w r - W₀ r) ≤
      Real.sqrt n * |(ξ : ℝ)| * (Real.sqrt m * (R / 2)) :=
    mul_le_mul_of_nonneg_left hfrob (by positivity)
  exact (norm_add_le
    (predVec (ξ : ℝ) a X (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w) -
      predVec (ξ : ℝ) a X W₀)
    (predVec (ξ : ℝ) a X W₀ - y)).trans (add_le_add (hlip.trans (hmul.trans_eq (by ring))) le_rfl)

private lemma integrable_trajBallEvent_norm_grad {n S m p d T : ℕ} (ξ : I) (η : ℝ)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) {y : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ i : Fin n, |y i| ≤ C)
    (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) (δ : ℕ → ℕ) {κ R : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R)
    (hinner : ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2)
    {s : ℕ} (hs : s < T) (r : Fin m) :
    Integrable ((trajBallEvent T S η a X y W₀ δ R s).indicator
        (fun Ms ↦ ‖aggSurrogateGrad (extendMasks Ms s) a X y
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - min (δ s) s)) r‖))
      (maskSeqMeasure T S m ξ) := by
  let B : ℝ := 2 * (n : ℝ) * κ + (n : ℝ) / Real.sqrt m * C
  have hm_f : Measurable (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
      ‖aggSurrogateGrad (extendMasks Ms s) a X y
        (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - min (δ s) s)) r‖) :=
    (measurable_aggSurrogateGrad_traj η a X y W₀ δ s (s - min (δ s) s) r).norm
  refine integrable_indicator_of_ae_bound ξ (measurableSet_trajBallEvent T S η a X y W₀ δ R s)
    hm_f B (by positivity) ?_
  filter_upwards [ae_isBinaryMask_maskSeqMeasure T S m ξ] with Ms hbin hMs
  rw [abs_of_nonneg (norm_nonneg _)]
  have hMs_bin : IsBinaryMask (extendMasks Ms s) := by
    rw [extendMasks_of_lt Ms hs]; exact hbin ⟨s, hs⟩
  have hW_del : ∀ r' : Fin m,
      ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - min (δ s) s) r' - W₀ r'‖ ≤
        R := fun r' ↦
    ((mem_trajBallEvent_iff.mp hMs) (s - min (δ s) s) (Nat.sub_le s _) r').trans
      (by linarith only [hR])
  exact norm_aggSurrogateGrad_det_le_of_isBinaryMask hMs_bin ha hX hC hy hκ hW_del hinner r

lemma integral_trajBallEvent_norm_predVec_sub_le {n S m p d T E : ℕ} (ξ : I) {η : ℝ}
    (hn : 0 < n) (hm : 0 < m) {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) {y : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ i : Fin n, |y i| ≤ C)
    {W₀ : Fin m → EuclideanSpace ℝ (Fin d)} (δ : ℕ → ℕ) {κ R Brow B lam0 : ℝ}
    (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hBrow : 0 ≤ Brow) (hB : 0 ≤ B)
    (hη : 0 ≤ η) (hlam0 : 0 < lam0)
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
    {s : ℕ} (hs : s < T) :
    ∫ Ms, (trajBallEvent T S η a X y W₀ δ R s).indicator
        (fun Ms ↦ ‖predVec (ξ : ℝ) a X
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) - y‖) Ms
        ∂(maskSeqMeasure T S m ξ) ≤
      Real.sqrt 2 * Real.sqrt (mseLoss (ξ : ℝ) a X y W₀) *
          (Real.sqrt (1 - (ξ : ℝ) * activeProb (ξ : ℝ) S * η * lam0 / 4)) ^ s +
        Real.sqrt (asyncDropNeighborhood m n d S E (ξ : ℝ) η κ R Brow lam0) := by
  set μ := maskSeqMeasure T S m ξ
  set θ := activeProb (ξ : ℝ) S
  set γ : ℝ := (ξ : ℝ) * θ * η * lam0 / 4
  set ρ : ℝ := 1 - γ
  set M₀ := mseLoss (ξ : ℝ) a X y W₀
  set N := asyncDropNeighborhood m n d S E (ξ : ℝ) η κ R Brow lam0
  have hξ0 : 0 ≤ (ξ : ℝ) := ξ.2.1
  have hξ1 : (ξ : ℝ) ≤ 1 := ξ.2.2
  have hθ0 : 0 ≤ θ := activeProb_nonneg hξ0 hξ1 S
  have hθ1 : θ ≤ 1 := activeProb_le_one hξ1 S
  have hM0 : 0 ≤ M₀ := by dsimp only [M₀]; rw [mseLoss_def]; positivity
  have hN0 : 0 ≤ N := asyncDropNeighborhood_nonneg hξ0 hξ1 hBrow hlam0.le
  have hlam0_le : lam0 ≤ 1 := lam0_le_one_of_le_eigenvalues₀ hn hX hinf
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnsq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
  have hEn_le : (E : ℝ) * (n : ℝ) ^ 2 * η ≤ lam0 / 72 := by
    have h1 : (E : ℝ) * (n : ℝ) ^ 2 * η ≤ ((E : ℝ) + 1) * (n : ℝ) ^ 2 * η := by
      have : 0 ≤ (n : ℝ) ^ 2 * η := by positivity
      nlinarith only [this]
    linarith only [h1, hstep_eta]
  have hη_le : η ≤ lam0 / 72 := by
    have h1 : (n : ℝ) ^ 2 * η ≤ ((E : ℝ) + 1) * (n : ℝ) ^ 2 * η := by
      have : 0 ≤ (n : ℝ) ^ 2 * η := by positivity
      nlinarith only [this]
    have h2 : 4 * (n : ℝ) ^ 2 * η ≤ lam0 / 18 := by linarith only [h1, hstep_eta]
    have h3 : 4 * 1 * η ≤ 4 * (n : ℝ) ^ 2 * η :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnsq1 (by norm_num)) hη
    linarith only [h2, h3]
  have hγ0 : 0 ≤ γ := by positivity
  have hγ_le : γ ≤ 1 / 288 := calc
    (ξ : ℝ) * θ * η * lam0 / 4 ≤ 1 * 1 * (lam0 / 72) * 1 / 4 := by gcongr
    _ = lam0 / 288 := by ring
    _ ≤ 1 / 288 := by linarith only [hlam0_le]
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith only [hγ_le]
  have hρ1 : ρ ≤ 1 := by dsimp only [ρ]; linarith only [hγ0]
  have hpow_half : 1 / 2 ≤ ρ ^ (2 * E) := by
    have hbern := one_add_mul_sub_le_pow (by linarith only [hρ0] : (-1 : ℝ) ≤ ρ) (2 * E)
    have h2Eγ : ↑(2 * E) * (1 - ρ) ≤ 1 / 2 := by
      have h1ρ : 1 - ρ = γ := by dsimp only [ρ]; ring
      rw [h1ρ]
      calc
        ↑(2 * E) * γ =
            2 * ((E : ℝ) * (n : ℝ) ^ 2 * η) * ((ξ : ℝ) * θ * lam0 / 4) / (n : ℝ) ^ 2 := by
            dsimp only [γ]; rw [Nat.cast_mul, Nat.cast_ofNat]; field_simp [hn_ne]
        _ ≤ 2 * (lam0 / 72) * (1 * 1 * 1 / 4) / 1 := by gcongr
        _ = lam0 / 144 := by ring
        _ ≤ 1 / 2 := by linarith only [hlam0_le]
    have hsub : 1 - ↑(2 * E) * (1 - ρ) = 1 + ↑(2 * E) * (ρ - 1) := by ring
    linarith only [hbern, h2Eγ, hsub]
  let f : (Fin T → Fin S → Fin m → ℝ) → ℝ :=
    (trajBallEvent T S η a X y W₀ δ R (s - δ s)).indicator
      (fun Ms ↦ ‖predVec (ξ : ℝ) a X
        (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) - y‖)
  have hf_int : Integrable f μ :=
    integrable_trajBallEvent_norm_predVec_sub ξ η ha hX y W₀ δ hR le_rfl
  have hf2_eq : (fun Ms ↦ f Ms ^ 2) =
      (trajBallEvent T S η a X y W₀ δ R (s - δ s)).indicator
        (fun Ms ↦ mseLoss (ξ : ℝ) a X y
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s))) := by
    funext Ms
    by_cases hmem : Ms ∈ trajBallEvent T S η a X y W₀ δ R (s - δ s)
    · simp [f, hmem, mseLoss_def]
    · simp [f, hmem]
  have hf2_int : Integrable (fun Ms ↦ f Ms ^ 2) μ := by
    rw [hf2_eq]
    exact integrable_trajBallEvent_mseLoss (S := S) (T := T) ξ η ha hX y W₀ δ hR le_rfl
  have hmono_ind : ∫ Ms, (trajBallEvent T S η a X y W₀ δ R s).indicator
        (fun Ms ↦ ‖predVec (ξ : ℝ) a X
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) - y‖) Ms ∂μ ≤
      ∫ Ms, f Ms ∂μ := by
    refine integral_mono
      (integrable_trajBallEvent_norm_predVec_sub ξ η ha hX y W₀ δ hR (Nat.sub_le s (δ s)))
      hf_int fun Ms ↦ ?_
    by_cases hmem : Ms ∈ trajBallEvent T S η a X y W₀ δ R s
    · have hmem' : Ms ∈ trajBallEvent T S η a X y W₀ δ R (s - δ s) :=
        trajBallEvent_antitone T S η a X y W₀ δ R (Nat.sub_le s (δ s)) hmem
      simp [f, hmem, hmem']
    · rw [Set.indicator_of_notMem hmem]
      exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) Ms
  have hcs := sq_integral_le_integral_sq hf_int hf2_int
  have hint0 : 0 ≤ ∫ Ms, f Ms ∂μ :=
    integral_nonneg fun Ms ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) Ms
  have hconv := asyncDrop_convergence_of_goodInit (S := S) (T := T) ξ hn hm ha hX hC hy δ hκ hR
    hBrow hB hη hlam0 hinf hδ hflip_bd hstep_eta hball_eta hfrob0 hinner hrow hflip hlam
    ((Nat.sub_le s (δ s)).trans hs.le)
  have hpow := pow_sub_delay_le_two_mul_pow_ico hρ0 hρ1 hpow_half (Nat.sub_le s (δ s))
    (hδ.le_E s) (hδ.le_E s)
  have hsqrt_le : ∫ Ms, f Ms ∂μ ≤ Real.sqrt (2 * ρ ^ s * M₀ + N) := by
    rw [Real.le_sqrt hint0 (by positivity)]
    refine hcs.trans ?_
    rw [hf2_eq]
    have h1 : ρ ^ (s - δ s) * M₀ + N ≤ 2 * ρ ^ s * M₀ + N := by
      have hm := mul_le_mul_of_nonneg_right hpow hM0
      linarith only [hm]
    exact hconv.trans h1
  have hsplit_sqrt : Real.sqrt (2 * ρ ^ s * M₀ + N) ≤
      Real.sqrt 2 * Real.sqrt M₀ * (Real.sqrt ρ) ^ s + Real.sqrt N := by
    have h1 := sqrt_add_le_sqrt_add_sqrt (by positivity : 0 ≤ 2 * ρ ^ s * M₀) hN0
    have hpow_rt : Real.sqrt (ρ ^ s) = (Real.sqrt ρ) ^ s := by
      rw [Real.sqrt_eq_iff_eq_sq (pow_nonneg hρ0 s) (pow_nonneg (Real.sqrt_nonneg ρ) s),
        ← pow_mul, mul_comm s 2, pow_mul, Real.sq_sqrt hρ0]
    have h2 : Real.sqrt (2 * ρ ^ s * M₀) = Real.sqrt 2 * Real.sqrt M₀ * (Real.sqrt ρ) ^ s := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), hpow_rt]
      ring
    linarith only [h1, h2]
  exact hmono_ind.trans (hsqrt_le.trans hsplit_sqrt)

private lemma integral_sum_trajBallEvent_norm_grad_le {n S m p d T E : ℕ} (ξ : I) {η : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hS : 0 < S) (hξ : 0 < (ξ : ℝ)) (hη : 0 < η)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) {y : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ i : Fin n, |y i| ≤ C)
    {W₀ : Fin m → EuclideanSpace ℝ (Fin d)} (δ : ℕ → ℕ) {κ R Brow B lam0 : ℝ}
    (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hBrow : 0 ≤ Brow) (hB : 0 ≤ B)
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
    (r : Fin m) :
    ∫ Ms, ∑ s ∈ Finset.range T, (trajBallEvent T S η a X y W₀ δ R s).indicator
        (fun Ms ↦ η * ‖aggSurrogateGrad (extendMasks Ms s) a X y
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r‖) Ms
        ∂(maskSeqMeasure T S m ξ) ≤
      (8 * Real.sqrt 2 / ((ξ : ℝ) * lam0)) * Real.sqrt ((n : ℝ) / m) *
          Real.sqrt (mseLoss (ξ : ℝ) a X y W₀) +
        (T : ℝ) * η * Real.sqrt ((n : ℝ) / m) *
          (Real.sqrt (activeProb (ξ : ℝ) S * surrogatePredVarBound m n S (ξ : ℝ) κ R Brow) +
            activeProb (ξ : ℝ) S *
              Real.sqrt (asyncDropNeighborhood m n d S E (ξ : ℝ) η κ R Brow lam0)) := by
  set μ := maskSeqMeasure T S m ξ
  set θ := activeProb (ξ : ℝ) S
  set V := surrogatePredVarBound m n S (ξ : ℝ) κ R Brow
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
  have hterm_int : ∀ s ∈ Finset.range T, Integrable
      ((trajBallEvent T S η a X y W₀ δ R s).indicator
        (fun Ms ↦ η * ‖aggSurrogateGrad (extendMasks Ms s) a X y
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r‖)) μ := by
    intro s hs
    have hsT : s < T := Finset.mem_range.mp hs
    have h1 := (integrable_trajBallEvent_norm_grad (S := S) (T := T) ξ η ha hX hC hy W₀ δ hκ hR
      hinner hsT r).const_mul η
    have heq : (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
          η * (trajBallEvent T S η a X y W₀ δ R s).indicator
            (fun Ms ↦ ‖aggSurrogateGrad (extendMasks Ms s) a X y
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ
                (s - min (δ s) s)) r‖) Ms) =
        (trajBallEvent T S η a X y W₀ δ R s).indicator
          (fun Ms ↦ η * ‖aggSurrogateGrad (extendMasks Ms s) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r‖) := by
      funext Ms
      rw [Nat.min_eq_left (hδ.le_t s)]
      by_cases hmem : Ms ∈ trajBallEvent T S η a X y W₀ δ R s <;> simp [hmem]
    rwa [← heq]
  have hstep_int_le : ∀ s ∈ Finset.range T,
      ∫ Ms, (trajBallEvent T S η a X y W₀ δ R s).indicator
          (fun Ms ↦ η * ‖aggSurrogateGrad (extendMasks Ms s) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r‖) Ms ∂μ ≤
        η * Real.sqrt ((n : ℝ) / m) * (Real.sqrt (θ * V) +
          θ * (Real.sqrt 2 * Real.sqrt M₀ * (Real.sqrt ρ) ^ s + Real.sqrt N)) := by
    intro s hs
    have hsT : s < T := Finset.mem_range.mp hs
    obtain ⟨T', hT_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hsT.bot_lt)
    subst hT_eq
    let ks : Fin (T' + 1) := ⟨s, hsT⟩
    let F : (Fin (T' + 1) → Fin S → Fin m → ℝ) → ℝ :=
      (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
        (fun Ms ↦ η * ‖aggSurrogateGrad (extendMasks Ms s) a X y
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r‖)
    let G : (Fin (T' + 1) → Fin S → Fin m → ℝ) → ℝ :=
      (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
        (fun Ms ↦ η * Real.sqrt ((n : ℝ) / m) * (Real.sqrt (θ * V) +
          θ * ‖predVec (ξ : ℝ) a X
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) - y‖))
    have hF_int : Integrable F μ := hterm_int s hs
    have hG_c_int : Integrable ((trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
        (fun _ ↦ η * Real.sqrt ((n : ℝ) / m) * Real.sqrt (θ * V))) μ :=
      integrable_indicator_of_ae_bound ξ
        (measurableSet_trajBallEvent (T' + 1) S η a X y W₀ δ R s)
        measurable_const (η * Real.sqrt ((n : ℝ) / m) * Real.sqrt (θ * V)) (by positivity)
        (ae_of_all _ fun _ _ ↦ (abs_of_nonneg (by positivity)).le)
    have hG_u_int : Integrable ((trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
        (fun Ms ↦ ‖predVec (ξ : ℝ) a X
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) - y‖)) μ :=
      integrable_trajBallEvent_norm_predVec_sub ξ η ha hX y W₀ δ hR (Nat.sub_le s (δ s))
    have hG_sum_eq : (fun Ms : Fin (T' + 1) → Fin S → Fin m → ℝ ↦
          (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
            (fun _ ↦ η * Real.sqrt ((n : ℝ) / m) * Real.sqrt (θ * V)) Ms +
          (η * Real.sqrt ((n : ℝ) / m) * θ) *
            (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
              (fun Ms ↦ ‖predVec (ξ : ℝ) a X
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) - y‖) Ms) =
        G := by
      funext Ms
      by_cases hmem : Ms ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R s
      · simp only [Set.indicator_of_mem hmem, G]; ring
      · simp [hmem, G]
    have hG_int : Integrable G μ := by
      rw [← hG_sum_eq]
      exact hG_c_int.add (hG_u_int.const_mul _)
    have hG_indep : ∀ M Ms', G (ks.insertNth M Ms') = G (ks.insertNth (fun _ _ ↦ 0) Ms') := by
      intro M Ms'
      have hiff := mem_trajBallEvent_insertNth_iff η a X y W₀ δ R ks M (fun _ _ ↦ 0) Ms'
        (le_rfl : s ≤ (ks : ℕ))
      have hW_eq := asyncDropFreshTrajectory_insertNth_le η a X y W₀ δ ks M (fun _ _ ↦ 0) Ms'
        (Nat.sub_le s (δ s) : s - δ s ≤ (ks : ℕ))
      by_cases hmem : ks.insertNth (fun _ _ ↦ 0) Ms' ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R s
      · have hmem' := hiff.mpr hmem
        simp only [G, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', hW_eq]
      · have hmem' : ks.insertNth M Ms' ∉ trajBallEvent (T' + 1) S η a X y W₀ δ R s := by
          rwa [hiff]
        simp only [G, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
    have hstep_pt : ∀ Ms' : Fin T' → Fin S → Fin m → ℝ,
        ∫ M : Fin S → Fin m → ℝ, F (ks.insertNth M Ms') ∂(stepMaskMeasure S m ξ) ≤
          G (ks.insertNth (fun _ _ ↦ 0) Ms') := by
      intro Ms'
      by_cases hmem : ks.insertNth (fun _ _ ↦ 0) Ms' ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R s
      · have hmem' : ∀ M : Fin S → Fin m → ℝ,
            ks.insertNth M Ms' ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R s := fun M ↦
          (mem_trajBallEvent_insertNth_iff η a X y W₀ δ R ks M (fun _ _ ↦ 0) Ms'
            (le_rfl : s ≤ (ks : ℕ))).mpr hmem
        let W_del := asyncDropFreshTrajectory η a X y W₀
          (extendMasks (ks.insertNth (fun _ _ ↦ 0) Ms')) δ (s - δ s)
        have hW_del_bd : ∀ r' : Fin m, ‖W_del r' - W₀ r'‖ ≤ R := fun r' ↦
          ((mem_trajBallEvent_iff.mp hmem) (s - δ s) (Nat.sub_le s (δ s)) r').trans
            (by linarith only [hR])
        have hF_eq : (fun M : Fin S → Fin m → ℝ ↦ F (ks.insertNth M Ms')) =
            fun M ↦ η * ‖aggSurrogateGrad M a X y W_del r‖ := by
          funext M
          have hW_eq := asyncDropFreshTrajectory_insertNth_le η a X y W₀ δ ks M (fun _ _ ↦ 0) Ms'
            (Nat.sub_le s (δ s) : s - δ s ≤ (ks : ℕ))
          have hM_eq : extendMasks (ks.insertNth M Ms') s = M :=
            extendMasks_insertNth_self ks M Ms'
          simp only [F, Set.indicator_of_mem (hmem' M), hM_eq, hW_eq]; rfl
        rw [hF_eq, integral_const_mul]
        simp only [G, Set.indicator_of_mem hmem, W_del]
        exact (mul_le_mul_of_nonneg_left
          (integral_norm_aggSurrogateGrad_le (S := S) ξ ha hX y hBrow hW_del_bd hinner hrow r)
          hη.le).trans_eq (by ring)
      · have hF0 : (fun M : Fin S → Fin m → ℝ ↦ F (ks.insertNth M Ms')) = fun _ ↦ 0 := by
          funext M
          have hnot : ks.insertNth M Ms' ∉ trajBallEvent (T' + 1) S η a X y W₀ δ R s := by
            rwa [mem_trajBallEvent_insertNth_iff η a X y W₀ δ R ks M (fun _ _ ↦ 0) Ms'
              (le_rfl : s ≤ (ks : ℕ))]
          simp only [F, Set.indicator_of_notMem hnot]
        rw [hF0, integral_zero]
        simp only [G, Set.indicator_of_notMem hmem, le_rfl]
    have hpi := integral_pi_step_bound ξ ks F G hF_int hG_int hG_indep hstep_pt
    have hG_add := integral_add hG_c_int (hG_u_int.const_mul (η * Real.sqrt ((n : ℝ) / m) * θ))
    have hG_int_eq : ∫ Ms, G Ms ∂μ =
        (∫ Ms, (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
          (fun _ ↦ η * Real.sqrt ((n : ℝ) / m) * Real.sqrt (θ * V)) Ms ∂μ) +
        (η * Real.sqrt ((n : ℝ) / m) * θ) * ∫ Ms,
          (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
            (fun Ms ↦ ‖predVec (ξ : ℝ) a X
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) - y‖) Ms ∂μ := by
      rw [← hG_sum_eq]
      change ∫ Ms, ((trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
          (fun _ ↦ η * Real.sqrt ((n : ℝ) / m) * Real.sqrt (θ * V)) Ms +
        (η * Real.sqrt ((n : ℝ) / m) * θ) *
          (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
            (fun Ms ↦ ‖predVec (ξ : ℝ) a X
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) - y‖)
            Ms) ∂μ = _
      rw [hG_add, integral_const_mul]
    have hc_le : ∫ Ms, (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
          (fun _ ↦ η * Real.sqrt ((n : ℝ) / m) * Real.sqrt (θ * V)) Ms ∂μ ≤
        η * Real.sqrt ((n : ℝ) / m) * Real.sqrt (θ * V) := by
      calc
        _ ≤ ∫ _Ms : Fin (T' + 1) → Fin S → Fin m → ℝ,
              η * Real.sqrt ((n : ℝ) / m) * Real.sqrt (θ * V) ∂μ :=
            integral_mono hG_c_int (integrable_const _) fun Ms ↦ by
              by_cases hmem : Ms ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R s
              · simp [hmem]
              · rw [Set.indicator_of_notMem hmem]; positivity
        _ = η * Real.sqrt ((n : ℝ) / m) * Real.sqrt (θ * V) := by
            simp [integral_const, smul_eq_mul, probReal_univ]
    have hu_le := integral_trajBallEvent_norm_predVec_sub_le (S := S) (T := T' + 1) ξ hn hm ha hX hC
      hy δ hκ hR hBrow hB hη.le hlam0 hinf hδ hflip_bd hstep_eta hball_eta hfrob0 hinner hrow
      hflip hlam hsT
    calc
      ∫ Ms, F Ms ∂μ ≤ ∫ Ms, G Ms ∂μ := hpi
      _ = _ := hG_int_eq
      _ ≤ η * Real.sqrt ((n : ℝ) / m) * Real.sqrt (θ * V) +
            (η * Real.sqrt ((n : ℝ) / m) * θ) *
              (Real.sqrt 2 * Real.sqrt M₀ * (Real.sqrt ρ) ^ s + Real.sqrt N) := by
            gcongr
      _ = η * Real.sqrt ((n : ℝ) / m) * (Real.sqrt (θ * V) +
            θ * (Real.sqrt 2 * Real.sqrt M₀ * (Real.sqrt ρ) ^ s + Real.sqrt N)) := by ring
  have hgeom : ∑ s ∈ Finset.range T, (Real.sqrt ρ) ^ s ≤ 2 / γ := by
    have hrt : Real.sqrt ρ ≤ 1 - γ / 2 := sqrt_one_sub_le hγ_le
    have hpow : ∀ s : ℕ, (Real.sqrt ρ) ^ s ≤ (1 - γ / 2) ^ s := fun s ↦
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt s
    have hsum1 := Finset.sum_le_sum fun s (_ : s ∈ Finset.range T) ↦ hpow s
    have hsum2 := sum_range_pow_one_sub_le T (by positivity : 0 < γ / 2) (by linarith only [hγ_le])
    have heq : 1 / (γ / 2) = 2 / γ := by ring
    exact hsum1.trans (hsum2.trans_eq heq)
  calc
    ∫ Ms, ∑ s ∈ Finset.range T, (trajBallEvent T S η a X y W₀ δ R s).indicator
          (fun Ms ↦ η * ‖aggSurrogateGrad (extendMasks Ms s) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r‖) Ms ∂μ
      = ∑ s ∈ Finset.range T, ∫ Ms, (trajBallEvent T S η a X y W₀ δ R s).indicator
          (fun Ms ↦ η * ‖aggSurrogateGrad (extendMasks Ms s) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r‖) Ms ∂μ :=
          integral_finsetSum (Finset.range T) hterm_int
    _ ≤ ∑ s ∈ Finset.range T, η * Real.sqrt ((n : ℝ) / m) * (Real.sqrt (θ * V) +
          θ * (Real.sqrt 2 * Real.sqrt M₀ * (Real.sqrt ρ) ^ s + Real.sqrt N)) :=
          Finset.sum_le_sum hstep_int_le
    _ = (η * Real.sqrt ((n : ℝ) / m) * θ * Real.sqrt 2 * Real.sqrt M₀) *
            ∑ s ∈ Finset.range T, (Real.sqrt ρ) ^ s +
          (T : ℝ) * η * Real.sqrt ((n : ℝ) / m) * (Real.sqrt (θ * V) + θ * Real.sqrt N) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, ← Finset.mul_sum]
          ring
    _ ≤ (η * Real.sqrt ((n : ℝ) / m) * θ * Real.sqrt 2 * Real.sqrt M₀) * (2 / γ) +
          (T : ℝ) * η * Real.sqrt ((n : ℝ) / m) * (Real.sqrt (θ * V) + θ * Real.sqrt N) := by
          gcongr
    _ = (8 * Real.sqrt 2 / ((ξ : ℝ) * lam0)) * Real.sqrt ((n : ℝ) / m) * Real.sqrt M₀ +
          (T : ℝ) * η * Real.sqrt ((n : ℝ) / m) * (Real.sqrt (θ * V) + θ * Real.sqrt N) := by
          congr 1
          dsimp only [γ]
          field_simp [hξ.ne', hθ_pos.ne', hη.ne', hlam0.ne']
          ring

/-- **Appendix D.6 Markov per-filter ball exit bound**: for any single filter $r \in [m]$, the
probability that accumulated stopped step norms $\sum_{s < T} 1_{E_s} \eta \|\mathbf{g}_{s,r}\|_2$
exceed $R / 2$ is bounded via Markov's inequality by $(2 / R)$ times the expected stopped path
length. -/
theorem prob_filter_ball_exit_le_markov {n S m p d T E : ℕ} (ξ : I) {η : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hS : 0 < S) (hξ : 0 < (ξ : ℝ)) (hη : 0 < η)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) {y : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ i : Fin n, |y i| ≤ C)
    {W₀ : Fin m → EuclideanSpace ℝ (Fin d)} (δ : ℕ → ℕ) {κ R Brow B lam0 : ℝ}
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
    (r : Fin m) :
    (maskSeqMeasure T S m ξ).real {Ms | R / 2 < ∑ s ∈ Finset.range T,
        (trajBallEvent T S η a X y W₀ δ R s).indicator
          (fun Ms ↦ η * ‖aggSurrogateGrad (extendMasks Ms s) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r‖) Ms} ≤
      (2 / R) * ((8 * Real.sqrt 2 / ((ξ : ℝ) * lam0)) * Real.sqrt ((n : ℝ) / m) *
          Real.sqrt (mseLoss (ξ : ℝ) a X y W₀) +
        (T : ℝ) * η * Real.sqrt ((n : ℝ) / m) *
          (Real.sqrt (activeProb (ξ : ℝ) S * surrogatePredVarBound m n S (ξ : ℝ) κ R Brow) +
            activeProb (ξ : ℝ) S *
              Real.sqrt (asyncDropNeighborhood m n d S E (ξ : ℝ) η κ R Brow lam0))) := by
  set μ := maskSeqMeasure T S m ξ
  let f : (Fin T → Fin S → Fin m → ℝ) → ℝ := fun Ms ↦ ∑ s ∈ Finset.range T,
    (trajBallEvent T S η a X y W₀ δ R s).indicator
      (fun Ms ↦ η * ‖aggSurrogateGrad (extendMasks Ms s) a X y
        (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r‖) Ms
  have hf_int : Integrable f μ := by
    refine integrable_finsetSum (Finset.range T) fun s hs ↦ ?_
    have hsT : s < T := Finset.mem_range.mp hs
    have h1 := (integrable_trajBallEvent_norm_grad (S := S) (T := T) ξ η ha hX hC hy W₀ δ hκ
      hR.le hinner hsT r).const_mul η
    have heq : (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
          η * (trajBallEvent T S η a X y W₀ δ R s).indicator
            (fun Ms ↦ ‖aggSurrogateGrad (extendMasks Ms s) a X y
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ
                (s - min (δ s) s)) r‖) Ms) =
        (trajBallEvent T S η a X y W₀ δ R s).indicator
          (fun Ms ↦ η * ‖aggSurrogateGrad (extendMasks Ms s) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r‖) := by
      funext Ms
      rw [Nat.min_eq_left (hδ.le_t s)]
      by_cases hmem : Ms ∈ trajBallEvent T S η a X y W₀ δ R s <;> simp [hmem]
    rwa [← heq]
  have hf_nonneg : ∀ᵐ Ms ∂μ, 0 ≤ f Ms := ae_of_all _ fun Ms ↦
    Finset.sum_nonneg fun s _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) Ms
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hf_nonneg hf_int (R / 2)
  have hsub : {Ms : Fin T → Fin S → Fin m → ℝ | R / 2 < f Ms} ⊆ {Ms | R / 2 ≤ f Ms} :=
    fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h))
  have hmeas_lt : (R / 2) * μ.real {Ms | R / 2 < f Ms} ≤ ∫ Ms, f Ms ∂μ :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans hmarkov
  have hint_le := integral_sum_trajBallEvent_norm_grad_le (T := T) ξ hn hm hS hξ hη ha hX hC hy
    δ hκ hR.le hBrow hB hlam0 hinf hδ hflip_bd hstep_eta hball_eta hfrob0 hinner hrow hflip hlam r
  have hdiv : μ.real {Ms | R / 2 < f Ms} ≤ (2 / R) * ∫ Ms, f Ms ∂μ := by
    have hmul := mul_le_mul_of_nonneg_left hmeas_lt (show 0 ≤ 2 / R by positivity)
    have heq : (2 / R) * ((R / 2) * μ.real {Ms | R / 2 < f Ms}) = μ.real {Ms | R / 2 < f Ms} := by
      field_simp [hR.ne']
    linarith only [hmul, heq]
  exact hdiv.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))

/-- **Appendix D.6 Markov global ball-stay bound**: union-bounding
`prob_filter_ball_exit_le_markov` across all $m$ filters gives a lower bound on the probability
that the trajectory stays inside the $R/2$-ball through horizon $T$. -/
theorem prob_trajBallEvent_ge_of_markov {n S m p d T E : ℕ} (ξ : I) {η : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hS : 0 < S) (hξ : 0 < (ξ : ℝ)) (hη : 0 < η)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) {y : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ i : Fin n, |y i| ≤ C)
    {W₀ : Fin m → EuclideanSpace ℝ (Fin d)} (δ : ℕ → ℕ) {κ R Brow B lam0 : ℝ}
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
        ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩) :
    1 - (2 * (m : ℝ) / R) *
        ((8 * Real.sqrt 2 / ((ξ : ℝ) * lam0)) * Real.sqrt ((n : ℝ) / m) *
            Real.sqrt (mseLoss (ξ : ℝ) a X y W₀) +
          (T : ℝ) * η * Real.sqrt ((n : ℝ) / m) *
            (Real.sqrt (activeProb (ξ : ℝ) S * surrogatePredVarBound m n S (ξ : ℝ) κ R Brow) +
              activeProb (ξ : ℝ) S *
                Real.sqrt (asyncDropNeighborhood m n d S E (ξ : ℝ) η κ R Brow lam0))) ≤
      (maskSeqMeasure T S m ξ).real (trajBallEvent T S η a X y W₀ δ R T) := by
  set μ := maskSeqMeasure T S m ξ
  let B_r : Fin m → Set (Fin T → Fin S → Fin m → ℝ) := fun r ↦
    {Ms | R / 2 < ∑ s ∈ Finset.range T,
      (trajBallEvent T S η a X y W₀ δ R s).indicator
        (fun Ms ↦ η * ‖aggSurrogateGrad (extendMasks Ms s) a X y
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s)) r‖) Ms}
  have hsub : (trajBallEvent T S η a X y W₀ δ R T)ᶜ ⊆ ⋃ r : Fin m, B_r r := by
    intro Ms hMs
    obtain ⟨r, hr⟩ := trajBallEvent_compl_subset_sum_grad hη.le a X y W₀ hδ hMs
    exact Set.mem_iUnion.mpr ⟨r, Set.mem_ofPred_eq.mpr hr⟩
  have hmeas := measurableSet_trajBallEvent T S η a X y W₀ δ R T
  have hcompl_le : μ.real (trajBallEvent T S η a X y W₀ δ R T)ᶜ ≤
      ∑ r : Fin m, μ.real (B_r r) :=
    (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le B_r)
  have hsum_le : ∑ r : Fin m, μ.real (B_r r) ≤ (2 * (m : ℝ) / R) *
      ((8 * Real.sqrt 2 / ((ξ : ℝ) * lam0)) * Real.sqrt ((n : ℝ) / m) *
          Real.sqrt (mseLoss (ξ : ℝ) a X y W₀) +
        (T : ℝ) * η * Real.sqrt ((n : ℝ) / m) *
          (Real.sqrt (activeProb (ξ : ℝ) S * surrogatePredVarBound m n S (ξ : ℝ) κ R Brow) +
            activeProb (ξ : ℝ) S *
              Real.sqrt (asyncDropNeighborhood m n d S E (ξ : ℝ) η κ R Brow lam0))) := calc
    ∑ r : Fin m, μ.real (B_r r)
      ≤ ∑ _r : Fin m, ((2 / R) * ((8 * Real.sqrt 2 / ((ξ : ℝ) * lam0)) *
          Real.sqrt ((n : ℝ) / m) * Real.sqrt (mseLoss (ξ : ℝ) a X y W₀) +
          (T : ℝ) * η * Real.sqrt ((n : ℝ) / m) *
            (Real.sqrt (activeProb (ξ : ℝ) S * surrogatePredVarBound m n S (ξ : ℝ) κ R Brow) +
              activeProb (ξ : ℝ) S *
                Real.sqrt (asyncDropNeighborhood m n d S E (ξ : ℝ) η κ R Brow lam0)))) :=
          Finset.sum_le_sum fun r _ ↦ prob_filter_ball_exit_le_markov ξ hn hm hS hξ hη ha hX hC
            hy δ hκ hR hBrow hB hlam0 hinf hδ hflip_bd hstep_eta hball_eta hfrob0 hinner hrow
            hflip hlam r
    _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [← compl_compl (trajBallEvent T S η a X y W₀ δ R T), probReal_compl_eq_one_sub hmeas.compl]
  linarith only [hcompl_le, hsum_le]

end

end Papers.arxiv_2210_16105
