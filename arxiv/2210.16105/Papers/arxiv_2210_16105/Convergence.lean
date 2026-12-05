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

public import Papers.arxiv_2210_16105.TrajectoryMeasure

import Mathlib.Algebra.Order.Chebyshev

/-!
# Global Convergence of Asynchronous Distributed Dropout (`AsyncDrop`)

This module formalizes Theorem 4.1 / Theorem D.1 and Remarks 1–2 from
Section 4 and Appendix D.5 of arXiv:2210.16105 (v1) in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_16105.integral_trajBallEvent_weightsFrobNorm_sq_sub_le`: delayed-iterate
  Frobenius drift bound along `trajBallEvent`.
* `Papers.arxiv_2210_16105.asyncDropDelayErr` and
  `Papers.arxiv_2210_16105.asyncDropNeighborhood`: staleness and dropout convergence neighborhood.
* `Papers.arxiv_2210_16105.asyncDrop_convergence_of_goodInit`: Theorem 4.1,
  geometric convergence of indicator-weighted expected MSE at rate
  $1 - \frac{1}{4}\xi\theta\eta\lambda_0$ up to `asyncDropNeighborhood`.
* `Papers.arxiv_2210_16105.asyncDrop_convergence_full_keep`,
  `Papers.arxiv_2210_16105.asyncDrop_convergence_sync_trajectory`, and
  `Papers.arxiv_2210_16105.asyncDropNeighborhood_le_of_pos`: Remarks 1 and 2 specializations
  ($\xi = 1$, $\delta = 0$ on `asyncDropTrajectory`, and explicit $1/(S+1)$ + $1/m$ scaling).

## Source correspondence

* Section 4 (`AsyncDrop.tex`, lines 407–459) and Appendix D (`AsyncDrop.tex`, lines 1055–1083):
  Theorem 4.1 / Theorem D.1 and Remarks 1–2.
* Appendix D.5 (`AsyncDrop.tex`, lines 1478–1518): delayed weight staleness bound and recursive
  unrolling across steps $0, \dots, t$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set WithLp Finset
open scoped ENNReal NNReal RealInnerProductSpace BigOperators unitInterval

namespace Papers.arxiv_2210_16105

noncomputable section

/-! ### Part 1: Delayed-Gradient Staleness Estimate -/

private lemma integral_trajBallEvent_sum_sq_grad_le {n S m p d T' : ℕ} (ξ : I) (η : ℝ)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) {y : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ i : Fin n, |y i| ≤ C)
    (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) (δ : ℕ → ℕ) {κ R Brow : ℝ}
    (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hBrow : 0 ≤ Brow)
    (hinner : ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2)
    (hrow : ∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ Brow) {u : ℕ} (hu : u < T' + 1) (hu_del : δ u ≤ u) :
    ∫ Ms, (trajBallEvent (T' + 1) S η a X y W₀ δ R u).indicator
        (fun Ms ↦ ∑ r : Fin m, ‖aggSurrogateGrad (extendMasks Ms u) a X y
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) r‖ ^ 2) Ms
        ∂(maskSeqMeasure (T' + 1) S m ξ) ≤
      2 * (n : ℝ) * activeProb (ξ : ℝ) S *
        (surrogateCondPredVarBound m n S (ξ : ℝ) κ R Brow +
          ∫ Ms, (trajBallEvent (T' + 1) S η a X y W₀ δ R (u - δ u)).indicator
            (fun Ms ↦ mseLoss (ξ : ℝ) a X y
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u))) Ms
            ∂(maskSeqMeasure (T' + 1) S m ξ)) := by
  set μ := maskSeqMeasure (T' + 1) S m ξ
  set θ := activeProb (ξ : ℝ) S
  set Vc := surrogateCondPredVarBound m n S (ξ : ℝ) κ R Brow
  set V := surrogatePredVarBound m n S (ξ : ℝ) κ R Brow
  have hθ0 : 0 ≤ θ := activeProb_nonneg ξ.2.1 ξ.2.2 S
  have hVc0 : 0 ≤ Vc := surrogateCondPredVarBound_nonneg ξ.2.1 ξ.2.2 hBrow
  have hV_eq : θ * Vc = V := activeProb_mul_surrogateCondPredVarBound m n S ξ κ R Brow
  let k : Fin (T' + 1) := ⟨u, hu⟩
  let F : (Fin (T' + 1) → Fin S → Fin m → ℝ) → ℝ :=
    (trajBallEvent (T' + 1) S η a X y W₀ δ R u).indicator
      (fun Ms ↦ ∑ r : Fin m, ‖aggSurrogateGrad (extendMasks Ms u) a X y
        (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) r‖ ^ 2)
  let G : (Fin (T' + 1) → Fin S → Fin m → ℝ) → ℝ :=
    (trajBallEvent (T' + 1) S η a X y W₀ δ R u).indicator
      (fun Ms ↦ 2 * (n : ℝ) * θ * (Vc + mseLoss (ξ : ℝ) a X y
        (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u))))
  have hF_int : Integrable F μ := by
    have h1 := integrable_trajBallEvent_sum_sq_grad (S := S) (T := T' + 1) ξ η ha hX hC hy W₀ δ
      hκ hR hinner hu
    simpa only [F, Nat.min_eq_left hu_del] using h1
  have hG_int : Integrable G μ := by
    have hm_eu : MeasurableSet (trajBallEvent (T' + 1) S η a X y W₀ δ R u) :=
      measurableSet_trajBallEvent (T' + 1) S η a X y W₀ δ R u
    have hVc_int : Integrable
        ((trajBallEvent (T' + 1) S η a X y W₀ δ R u).indicator (fun _ ↦ Vc)) μ :=
      integrable_indicator_of_ae_bound ξ hm_eu measurable_const Vc hVc0
        (ae_of_all _ fun _ _ ↦ by rw [abs_of_nonneg hVc0])
    have hmse_int := integrable_trajBallEvent_mseLoss (S := S) (T := T' + 1) ξ η ha hX y W₀ δ
      hR (Nat.sub_le u (δ u))
    have hsum_int := (hVc_int.add hmse_int).const_mul (2 * (n : ℝ) * θ)
    have heq : (fun Ms : Fin (T' + 1) → Fin S → Fin m → ℝ ↦
          2 * (n : ℝ) * θ *
            ((trajBallEvent (T' + 1) S η a X y W₀ δ R u).indicator (fun _ ↦ Vc) Ms +
              (trajBallEvent (T' + 1) S η a X y W₀ δ R u).indicator
                (fun Ms ↦ mseLoss (ξ : ℝ) a X y
                  (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u))) Ms)) = G := by
      funext Ms
      by_cases hmem : Ms ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R u
      · simp [G, hmem]
      · simp [G, hmem]
    rwa [← heq]
  have hG_indep : ∀ M Ms', G (k.insertNth M Ms') = G (k.insertNth (fun _ _ ↦ 0) Ms') := by
    intro M Ms'
    have hiff := mem_trajBallEvent_insertNth_iff η a X y W₀ δ R k M (fun _ _ ↦ 0) Ms'
      (le_rfl : u ≤ (k : ℕ))
    have hW_eq := asyncDropFreshTrajectory_insertNth_le η a X y W₀ δ k M (fun _ _ ↦ 0) Ms'
      (Nat.sub_le u (δ u) : u - δ u ≤ (k : ℕ))
    by_cases hmem : k.insertNth (fun _ _ ↦ 0) Ms' ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R u
    · have hmem' : k.insertNth M Ms' ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R u := hiff.mpr hmem
      simp only [G, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', hW_eq]
    · have hmem' : k.insertNth M Ms' ∉ trajBallEvent (T' + 1) S η a X y W₀ δ R u := by
        rwa [hiff]
      simp only [G, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
  have hstep : ∀ Ms' : Fin T' → Fin S → Fin m → ℝ,
      ∫ M : Fin S → Fin m → ℝ, F (k.insertNth M Ms') ∂(stepMaskMeasure S m ξ) ≤
        G (k.insertNth (fun _ _ ↦ 0) Ms') := by
    intro Ms'
    by_cases hmem : k.insertNth (fun _ _ ↦ 0) Ms' ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R u
    · have hmem' : ∀ M : Fin S → Fin m → ℝ,
          k.insertNth M Ms' ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R u := fun M ↦
        (mem_trajBallEvent_insertNth_iff η a X y W₀ δ R k M (fun _ _ ↦ 0) Ms'
          (le_rfl : u ≤ (k : ℕ))).mpr hmem
      let W_del := asyncDropFreshTrajectory η a X y W₀
        (extendMasks (k.insertNth (fun _ _ ↦ 0) Ms')) δ (u - δ u)
      have hW_del_bd : ∀ r : Fin m, ‖W_del r - W₀ r‖ ≤ R := fun r ↦
        (hmem (u - δ u) (Nat.sub_le u (δ u)) r).trans (by linarith only [hR])
      have hF_eq : (fun M : Fin S → Fin m → ℝ ↦ F (k.insertNth M Ms')) =
          fun M ↦ ∑ r : Fin m, ‖aggSurrogateGrad M a X y W_del r‖ ^ 2 := by
        funext M
        have hW_eq := asyncDropFreshTrajectory_insertNth_le η a X y W₀ δ k M (fun _ _ ↦ 0) Ms'
          (Nat.sub_le u (δ u) : u - δ u ≤ (k : ℕ))
        have hM_eq : extendMasks (k.insertNth M Ms') u = M :=
          extendMasks_insertNth_self k M Ms'
        simp only [F, Set.indicator_of_mem (hmem' M), hM_eq, hW_eq]; rfl
      rw [hF_eq, integral_finsetSum Finset.univ fun r _ ↦
        integrable_norm_sq_aggSurrogateGrad' ξ a X y W_del r]
      simp only [G, Set.indicator_of_mem hmem, W_del]
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simp only [Finset.univ_eq_empty, Finset.sum_empty]
        have hmse0 : 0 ≤ mseLoss (ξ : ℝ) a X y W_del := by rw [mseLoss_def]; positivity
        positivity
      · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
        calc
          ∑ r : Fin m, ∫ M, ‖aggSurrogateGrad M a X y W_del r‖ ^ 2 ∂(stepMaskMeasure S m ξ)
            ≤ ∑ _r : Fin m, (2 * ((n : ℝ) / m) * (V + θ * mseLoss (ξ : ℝ) a X y W_del)) := by
                refine Finset.sum_le_sum fun r _ ↦ ?_
                rw [mseLoss_def]
                exact integral_norm_sq_aggSurrogateGrad_le ξ ha hX y hBrow hW_del_bd hinner hrow r
          _ = 2 * (n : ℝ) * θ * (Vc + mseLoss (ξ : ℝ) a X y W_del) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                rw [← hV_eq]
                field_simp [hm_ne]
    · have hF0 : (fun M : Fin S → Fin m → ℝ ↦ F (k.insertNth M Ms')) = fun _ ↦ 0 := by
        funext M
        have hnot : k.insertNth M Ms' ∉ trajBallEvent (T' + 1) S η a X y W₀ δ R u := by
          rwa [mem_trajBallEvent_insertNth_iff η a X y W₀ δ R k M (fun _ _ ↦ 0) Ms'
            (le_rfl : u ≤ (k : ℕ))]
        simp only [F, Set.indicator_of_notMem hnot]
      rw [hF0, integral_zero]
      simp only [G, Set.indicator_of_notMem hmem, le_rfl]
  have hpi := integral_pi_step_bound ξ k F G hF_int hG_int hG_indep hstep
  have hpt : ∀ Ms : Fin (T' + 1) → Fin S → Fin m → ℝ,
      G Ms ≤ 2 * (n : ℝ) * θ * Vc +
        2 * (n : ℝ) * θ * (trajBallEvent (T' + 1) S η a X y W₀ δ R (u - δ u)).indicator
          (fun Ms ↦ mseLoss (ξ : ℝ) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u))) Ms := by
    intro Ms
    have hmse0 : 0 ≤ mseLoss (ξ : ℝ) a X y
        (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) := by
      rw [mseLoss_def]; positivity
    by_cases hmem : Ms ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R u
    · have hmem' : Ms ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R (u - δ u) :=
        trajBallEvent_antitone (T' + 1) S η a X y W₀ δ R (Nat.sub_le u (δ u)) hmem
      simp only [G, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
      linarith
    · simp only [G, Set.indicator_of_notMem hmem]
      by_cases hmem' : Ms ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R (u - δ u)
      · simp only [Set.indicator_of_mem hmem']
        positivity
      · simp only [Set.indicator_of_notMem hmem', mul_zero, add_zero]
        positivity
  have hrhs_int : Integrable (fun Ms : Fin (T' + 1) → Fin S → Fin m → ℝ ↦
      2 * (n : ℝ) * θ * Vc +
        2 * (n : ℝ) * θ * (trajBallEvent (T' + 1) S η a X y W₀ δ R (u - δ u)).indicator
          (fun Ms ↦ mseLoss (ξ : ℝ) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u))) Ms) μ :=
    (integrable_const _).add ((integrable_trajBallEvent_mseLoss (S := S) (T := T' + 1) ξ η ha hX
      y W₀ δ hR (le_rfl : u - δ u ≤ u - δ u)).const_mul _)
  have hrhs_eq : (∫ Ms : Fin (T' + 1) → Fin S → Fin m → ℝ,
        2 * (n : ℝ) * θ * Vc +
          2 * (n : ℝ) * θ * (trajBallEvent (T' + 1) S η a X y W₀ δ R (u - δ u)).indicator
            (fun Ms ↦ mseLoss (ξ : ℝ) a X y
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u))) Ms ∂μ) =
      2 * (n : ℝ) * θ * (Vc + ∫ Ms,
        (trajBallEvent (T' + 1) S η a X y W₀ δ R (u - δ u)).indicator
          (fun Ms ↦ mseLoss (ξ : ℝ) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u))) Ms ∂μ) := by
    have hm1 := integrable_trajBallEvent_mseLoss (S := S) (T := T' + 1) ξ η ha hX y W₀ δ hR
      (le_rfl : u - δ u ≤ u - δ u)
    rw [integral_add (integrable_const _) (hm1.const_mul _),
      integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
    ring
  calc
    ∫ Ms, F Ms ∂μ ≤ ∫ Ms, G Ms ∂μ := hpi
    _ ≤ ∫ Ms, 2 * (n : ℝ) * θ * Vc +
          2 * (n : ℝ) * θ * (trajBallEvent (T' + 1) S η a X y W₀ δ R (u - δ u)).indicator
            (fun Ms ↦ mseLoss (ξ : ℝ) a X y
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u))) Ms ∂μ :=
        integral_mono hG_int hrhs_int hpt
    _ = _ := hrhs_eq

/-- Expected delayed-iterate Frobenius drift bound along the trajectory radius event $E_t$
(Appendix D.5): under bounded staleness $\delta_t \le E$,
$\mathbb{E}[1_{E_t} \|\mathbf{W}_{t - \delta_t} - \mathbf{W}_t\|_F^2] \le
2 E n \eta^2 \theta \sum_{u = t - \delta_t}^{t - 1} (\mathrm{Vc} + \Phi(u - \delta_u))$. -/
theorem integral_trajBallEvent_weightsFrobNorm_sq_sub_le {n S m p d T E : ℕ} (ξ : I) (η : ℝ)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) {y : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ i : Fin n, |y i| ≤ C)
    (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) (δ : ℕ → ℕ) {κ R Brow : ℝ}
    (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hBrow : 0 ≤ Brow)
    (hinner : ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2)
    (hrow : ∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ Brow)
    (hδ : IsBoundedDelaySchedule E δ) {t : ℕ} (ht : t ≤ T) :
    ∫ Ms, (trajBallEvent T S η a X y W₀ δ R t).indicator
        (fun Ms ↦ weightsFrobNorm (fun r ↦
          asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t - δ t) r -
            asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t r) ^ 2) Ms
        ∂(maskSeqMeasure T S m ξ) ≤
      2 * (E : ℝ) * (n : ℝ) * η ^ 2 * activeProb (ξ : ℝ) S *
        ∑ u ∈ Finset.Ico (t - δ t) t,
          (surrogateCondPredVarBound m n S (ξ : ℝ) κ R Brow +
            ∫ Ms, (trajBallEvent T S η a X y W₀ δ R (u - δ u)).indicator
              (fun Ms ↦ mseLoss (ξ : ℝ) a X y
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u))) Ms
              ∂(maskSeqMeasure T S m ξ)) := by
  set μ := maskSeqMeasure T S m ξ
  set θ := activeProb (ξ : ℝ) S
  set Vc := surrogateCondPredVarBound m n S (ξ : ℝ) κ R Brow
  have hθ0 : 0 ≤ θ := activeProb_nonneg ξ.2.1 ξ.2.2 S
  have hVc0 : 0 ≤ Vc := surrogateCondPredVarBound_nonneg ξ.2.1 ξ.2.2 hBrow
  have hδt_t : δ t ≤ t := hδ.le_t t
  have hδt_E : δ t ≤ E := hδ.le_E t
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · have ht0 : t = 0 := Nat.le_zero.mp ht
    subst ht0
    simp [weightsFrobNorm_def]
  obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hTpos.ne'
  have hpt : ∀ Ms : Fin (T' + 1) → Fin S → Fin m → ℝ,
      (trajBallEvent (T' + 1) S η a X y W₀ δ R t).indicator
        (fun Ms ↦ weightsFrobNorm (fun r ↦
          asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t - δ t) r -
            asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t r) ^ 2) Ms ≤
      (E : ℝ) * η ^ 2 * ∑ u ∈ Finset.Ico (t - δ t) t,
        (trajBallEvent (T' + 1) S η a X y W₀ δ R u).indicator
          (fun Ms ↦ ∑ r : Fin m, ‖aggSurrogateGrad (extendMasks Ms u) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) r‖ ^ 2) Ms := by
    intro Ms
    by_cases hmem : Ms ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R t
    · simp only [Set.indicator_of_mem hmem]
      have hmem_u : ∀ u ∈ Finset.Ico (t - δ t) t,
          Ms ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R u := fun u hu ↦
        trajBallEvent_antitone (T' + 1) S η a X y W₀ δ R (Finset.mem_Ico.mp hu).2.le hmem
      have hrhs_eq : ∑ u ∈ Finset.Ico (t - δ t) t,
            (trajBallEvent (T' + 1) S η a X y W₀ δ R u).indicator
              (fun Ms ↦ ∑ r : Fin m, ‖aggSurrogateGrad (extendMasks Ms u) a X y
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) r‖ ^ 2) Ms =
          ∑ u ∈ Finset.Ico (t - δ t) t, ∑ r : Fin m,
            ‖aggSurrogateGrad (extendMasks Ms u) a X y
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) r‖ ^ 2 := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [Set.indicator_of_mem (hmem_u u hu)]
      rw [hrhs_eq, weightsFrobNorm_sq]
      have hterm : ∀ r : Fin m,
          ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t - δ t) r -
            asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t r‖ ^ 2 ≤
          (E : ℝ) * η ^ 2 * ∑ u ∈ Finset.Ico (t - δ t) t,
            ‖aggSurrogateGrad (extendMasks Ms u) a X y
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) r‖ ^ 2 := by
        intro r
        have hdiff : asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t r -
              asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t - δ t) r =
            (-η) • ∑ u ∈ Finset.Ico (t - δ t) t,
              aggSurrogateGrad (extendMasks Ms u) a X y
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) r := by
          have hadd : t - δ t + δ t = t := Nat.sub_add_cancel hδt_t
          have hsub := asyncDropFreshTrajectory_sub_eq_neg_smul_sum η a X y W₀
            (extendMasks Ms) δ r (δ t) (t - δ t)
          rw [hadd] at hsub
          rw [hsub]
          congr 1
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Nat.min_eq_left (hδ.le_t u)]
        have hnorm : ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t - δ t) r -
              asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t r‖ ≤
            |η| * ∑ u ∈ Finset.Ico (t - δ t) t,
              ‖aggSurrogateGrad (extendMasks Ms u) a X y
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) r‖ := by
          rw [norm_sub_rev, hdiff, norm_smul, Real.norm_eq_abs, abs_neg]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg η)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Ico (t - δ t) t)
          (f := fun u ↦ ‖aggSurrogateGrad (extendMasks Ms u) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) r‖)
        have hcard : ((Finset.Ico (t - δ t) t).card : ℝ) ≤ E := by
          rw [Nat.card_Ico, show t - (t - δ t) = δ t by omega]
          exact_mod_cast hδt_E
        calc
          ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t - δ t) r -
              asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t r‖ ^ 2
            ≤ (|η| * ∑ u ∈ Finset.Ico (t - δ t) t,
                ‖aggSurrogateGrad (extendMasks Ms u) a X y
                  (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) r‖) ^ 2 :=
                hsq
          _ = η ^ 2 * (∑ u ∈ Finset.Ico (t - δ t) t,
                ‖aggSurrogateGrad (extendMasks Ms u) a X y
                  (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) r‖) ^ 2 := by
                rw [mul_pow, sq_abs]
          _ ≤ η ^ 2 * (((Finset.Ico (t - δ t) t).card : ℝ) * ∑ u ∈ Finset.Ico (t - δ t) t,
                ‖aggSurrogateGrad (extendMasks Ms u) a X y
                  (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) r‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ ≤ η ^ 2 * ((E : ℝ) * ∑ u ∈ Finset.Ico (t - δ t) t,
                ‖aggSurrogateGrad (extendMasks Ms u) a X y
                  (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) r‖ ^ 2) := by
                gcongr
          _ = (E : ℝ) * η ^ 2 * ∑ u ∈ Finset.Ico (t - δ t) t,
                ‖aggSurrogateGrad (extendMasks Ms u) a X y
                  (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) r‖ ^ 2 := by
                ring
      calc
        ∑ r : Fin m, ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t - δ t) r -
            asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t r‖ ^ 2
          ≤ ∑ r : Fin m, ((E : ℝ) * η ^ 2 * ∑ u ∈ Finset.Ico (t - δ t) t,
              ‖aggSurrogateGrad (extendMasks Ms u) a X y
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) r‖ ^ 2) :=
              Finset.sum_le_sum fun r _ ↦ hterm r
        _ = (E : ℝ) * η ^ 2 * ∑ u ∈ Finset.Ico (t - δ t) t, ∑ r : Fin m,
              ‖aggSurrogateGrad (extendMasks Ms u) a X y
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) r‖ ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
    · simp only [Set.indicator_of_notMem hmem]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ ?_)
      by_cases hu : Ms ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R u
      · simp only [Set.indicator_of_mem hu]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      · simp [hu]
  have hint_L : Integrable ((trajBallEvent (T' + 1) S η a X y W₀ δ R t).indicator
      (fun Ms ↦ weightsFrobNorm (fun r ↦
        asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t - δ t) r -
          asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t r) ^ 2)) μ := by
    have h1 := integrable_trajBallEvent_weightsFrobNorm_sq_sub (S := S) (T := T' + 1) (R := R)
      ξ η a X y W₀ δ (le_rfl : t ≤ t)
    simpa only [Nat.min_eq_left hδt_t] using h1
  have hint_u : ∀ u ∈ Finset.Ico (t - δ t) t,
      Integrable ((trajBallEvent (T' + 1) S η a X y W₀ δ R u).indicator
        (fun Ms ↦ ∑ r : Fin m, ‖aggSurrogateGrad (extendMasks Ms u) a X y
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) r‖ ^ 2)) μ := by
    intro u hu
    have hu_lt : u < T' + 1 := lt_of_lt_of_le (Finset.mem_Ico.mp hu).2 ht
    have h1 := integrable_trajBallEvent_sum_sq_grad (S := S) (T := T' + 1) ξ η ha hX hC hy W₀ δ
      hκ hR hinner hu_lt
    simpa only [Nat.min_eq_left (hδ.le_t u)] using h1
  have hint_R : Integrable (fun Ms : Fin (T' + 1) → Fin S → Fin m → ℝ ↦
      (E : ℝ) * η ^ 2 * ∑ u ∈ Finset.Ico (t - δ t) t,
        (trajBallEvent (T' + 1) S η a X y W₀ δ R u).indicator
          (fun Ms ↦ ∑ r : Fin m, ‖aggSurrogateGrad (extendMasks Ms u) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) r‖ ^ 2) Ms) μ :=
    (integrable_finsetSum _ fun u hu ↦ hint_u u hu).const_mul _
  calc
    ∫ Ms, (trajBallEvent (T' + 1) S η a X y W₀ δ R t).indicator
        (fun Ms ↦ weightsFrobNorm (fun r ↦
          asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t - δ t) r -
            asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t r) ^ 2) Ms ∂μ
      ≤ ∫ Ms, (E : ℝ) * η ^ 2 * ∑ u ∈ Finset.Ico (t - δ t) t,
          (trajBallEvent (T' + 1) S η a X y W₀ δ R u).indicator
            (fun Ms ↦ ∑ r : Fin m, ‖aggSurrogateGrad (extendMasks Ms u) a X y
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) r‖ ^ 2) Ms ∂μ :=
          integral_mono hint_L hint_R hpt
    _ = (E : ℝ) * η ^ 2 * ∑ u ∈ Finset.Ico (t - δ t) t,
          ∫ Ms, (trajBallEvent (T' + 1) S η a X y W₀ δ R u).indicator
            (fun Ms ↦ ∑ r : Fin m, ‖aggSurrogateGrad (extendMasks Ms u) a X y
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u)) r‖ ^ 2) Ms ∂μ := by
          rw [integral_const_mul, integral_finsetSum _ fun u hu ↦ hint_u u hu]
    _ ≤ (E : ℝ) * η ^ 2 * ∑ u ∈ Finset.Ico (t - δ t) t,
          (2 * (n : ℝ) * θ * (Vc + ∫ Ms,
            (trajBallEvent (T' + 1) S η a X y W₀ δ R (u - δ u)).indicator
              (fun Ms ↦ mseLoss (ξ : ℝ) a X y
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (u - δ u))) Ms ∂μ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu ↦ ?_) (by positivity)
          have hu_lt : u < T' + 1 := lt_of_lt_of_le (Finset.mem_Ico.mp hu).2 ht
          exact integral_trajBallEvent_sum_sq_grad_le ξ η ha hX hC hy W₀ δ hκ hR hBrow hinner
            hrow hu_lt (hδ.le_t u)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-! ### Part 2: Convergence Neighborhood, Theorem 4.1 / D.1, and Remarks 1–2 -/

/-- Additive asynchronous staleness error contribution entering `asyncDropNeighborhood`. -/
def asyncDropDelayErr (m n S E : ℕ) (ξ η κ R Brow lam0 : ℝ) : ℝ :=
  66 * (E : ℝ) ^ 2 * (n : ℝ) ^ 4 * η ^ 2 * activeProb ξ S / lam0 *
    surrogateCondPredVarBound m n S ξ κ R Brow

theorem asyncDropDelayErr_def (m n S E : ℕ) (ξ η κ R Brow lam0 : ℝ) :
    asyncDropDelayErr m n S E ξ η κ R Brow lam0 =
      66 * (E : ℝ) ^ 2 * (n : ℝ) ^ 4 * η ^ 2 * activeProb ξ S / lam0 *
        surrogateCondPredVarBound m n S ξ κ R Brow := rfl

@[simp] theorem asyncDropDelayErr_one (m n S E : ℕ) (η κ R Brow lam0 : ℝ) :
    asyncDropDelayErr m n S E 1 η κ R Brow lam0 = 0 := by
  simp [asyncDropDelayErr_def]

@[simp] theorem asyncDropDelayErr_zero_delay (m n S : ℕ) (ξ η κ R Brow lam0 : ℝ) :
    asyncDropDelayErr m n S 0 ξ η κ R Brow lam0 = 0 := by
  simp [asyncDropDelayErr_def]

theorem asyncDropDelayErr_nonneg {m n S E : ℕ} {ξ η κ R Brow lam0 : ℝ}
    (hξ₀ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) (hBrow : 0 ≤ Brow) (hlam0 : 0 ≤ lam0) :
    0 ≤ asyncDropDelayErr m n S E ξ η κ R Brow lam0 := by
  rw [asyncDropDelayErr_def]
  have hθ0 : 0 ≤ activeProb ξ S := activeProb_nonneg hξ₀ hξ₁ S
  have hVc0 : 0 ≤ surrogateCondPredVarBound m n S ξ κ R Brow :=
    surrogateCondPredVarBound_nonneg hξ₀ hξ₁ hBrow
  positivity

/-- Total additive convergence neighborhood of Theorem 4.1:
$\frac{4}{\lambda_0} (\mathrm{asyncDropDelayErr} + \mathrm{stepDropErr})$,
vanishing identically at $\xi = 1$ and scaling as $O(\frac{1}{m} + \frac{1 - \xi}{\xi (S + 1)})$
for $S \ge 1, \xi > 0$. -/
def asyncDropNeighborhood (m n d S E : ℕ) (ξ η κ R Brow lam0 : ℝ) : ℝ :=
  (4 / lam0) *
    (asyncDropDelayErr m n S E ξ η κ R Brow lam0 + stepDropErr m n d S ξ κ R Brow lam0)

theorem asyncDropNeighborhood_def (m n d S E : ℕ) (ξ η κ R Brow lam0 : ℝ) :
    asyncDropNeighborhood m n d S E ξ η κ R Brow lam0 =
      (4 / lam0) *
        (asyncDropDelayErr m n S E ξ η κ R Brow lam0 +
          stepDropErr m n d S ξ κ R Brow lam0) := rfl

@[simp] theorem asyncDropNeighborhood_one (m n d S E : ℕ) (η κ R Brow lam0 : ℝ) :
    asyncDropNeighborhood m n d S E 1 η κ R Brow lam0 = 0 := by
  simp [asyncDropNeighborhood_def]

theorem asyncDropNeighborhood_nonneg {m n d S E : ℕ} {ξ η κ R Brow lam0 : ℝ}
    (hξ₀ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) (hBrow : 0 ≤ Brow) (hlam0 : 0 ≤ lam0) :
    0 ≤ asyncDropNeighborhood m n d S E ξ η κ R Brow lam0 := by
  rw [asyncDropNeighborhood_def]
  exact mul_nonneg (by positivity)
    (add_nonneg (asyncDropDelayErr_nonneg hξ₀ hξ₁ hBrow hlam0)
      (stepDropErr_nonneg hξ₀ hξ₁ hBrow hlam0))

/-- Remark 2 explicit scaling of `asyncDropNeighborhood`: for $S \ge 1$ and $0 < \xi \le 1$,
each neighborhood term scales explicitly as $O(\frac{(1-\xi)^2 n^3 \kappa^2 d}{m \lambda_0^2} +
\frac{n \kappa^2 (1 - \xi)}{\xi (S + 1) \lambda_0} + \frac{(1 - \xi)^2 n (B_{\mathrm{row}} +
R^2)}{m \lambda_0})$. -/
theorem asyncDropNeighborhood_le_of_pos {m n d S E : ℕ} (hS : 0 < S)
    {ξ η κ R Brow lam0 : ℝ} (hξ_pos : 0 < ξ) (hξ₁ : ξ ≤ 1) (hBrow : 0 ≤ Brow) (hη : 0 ≤ η)
    (hlam0 : 0 < lam0) (hlam0_le : lam0 ≤ 1)
    (hstep_eta : 72 * ((E : ℝ) + 1) * (n : ℝ) ^ 2 * η ≤ lam0) :
    asyncDropNeighborhood m n d S E ξ η κ R Brow lam0 ≤
      512 * (1 - ξ) ^ 2 * (n : ℝ) ^ 3 * κ ^ 2 * d / ((m : ℝ) * lam0 ^ 2) +
        (8 / lam0) *
          (8 * (n : ℝ) * κ ^ 2 * (1 - ξ) / (ξ * ((S : ℝ) + 1)) +
            (1 - ξ) ^ 2 * ((n : ℝ) / m) * (2 * Brow + 2 * R ^ 2)) := by
  set Vc := surrogateCondPredVarBound m n S ξ κ R Brow
  have hθ0 : 0 ≤ activeProb ξ S := activeProb_nonneg hξ_pos.le hξ₁ S
  have hθ1 : activeProb ξ S ≤ 1 := activeProb_le_one hξ₁ S
  have hVc0 : 0 ≤ Vc := surrogateCondPredVarBound_nonneg hξ_pos.le hξ₁ hBrow
  have hdelay_coeff : 66 * (E : ℝ) ^ 2 * (n : ℝ) ^ 4 * η ^ 2 * activeProb ξ S / lam0 ≤ 1 := by
    have hEn_le : (E : ℝ) * (n : ℝ) ^ 2 * η ≤ lam0 / 72 := by
      have hE1 : (E : ℝ) * (n : ℝ) ^ 2 * η ≤ ((E : ℝ) + 1) * (n : ℝ) ^ 2 * η := by
        have : 0 ≤ (n : ℝ) ^ 2 * η := by positivity
        nlinarith only [this]
      linarith only [hE1, hstep_eta]
    have hsq : ((E : ℝ) * (n : ℝ) ^ 2 * η) ^ 2 ≤ (lam0 / 72) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hEn_le 2
    calc
      66 * (E : ℝ) ^ 2 * (n : ℝ) ^ 4 * η ^ 2 * activeProb ξ S / lam0
        = 66 * ((E : ℝ) * (n : ℝ) ^ 2 * η) ^ 2 * activeProb ξ S / lam0 := by ring
      _ ≤ 66 * (lam0 / 72) ^ 2 * 1 / lam0 := by gcongr
      _ = (66 / 5184) * lam0 := by field_simp [hlam0.ne']; ring
      _ ≤ 1 := by nlinarith only [hlam0.le, hlam0_le]
  have hVc_ub := surrogateCondPredVarBound_le_of_pos (m := m) (n := n) (κ := κ) (R := R)
    (Brow := Brow) hS hξ_pos hξ₁
  have hVc_2 : (1 + 66 * (E : ℝ) ^ 2 * (n : ℝ) ^ 4 * η ^ 2 * activeProb ξ S / lam0) * Vc ≤
      2 * (8 * (n : ℝ) * κ ^ 2 * (1 - ξ) / (ξ * ((S : ℝ) + 1)) +
        (1 - ξ) ^ 2 * ((n : ℝ) / m) * (2 * Brow + 2 * R ^ 2)) := by
    have h1 : (1 + 66 * (E : ℝ) ^ 2 * (n : ℝ) ^ 4 * η ^ 2 * activeProb ξ S / lam0) * Vc ≤
        2 * Vc := mul_le_mul_of_nonneg_right (by linarith only [hdelay_coeff]) hVc0
    exact h1.trans (mul_le_mul_of_nonneg_left hVc_ub zero_le_two)
  calc
    asyncDropNeighborhood m n d S E ξ η κ R Brow lam0
      = (4 / lam0) * (128 * (1 - ξ) ^ 2 * (n : ℝ) ^ 3 * κ ^ 2 * d / ((m : ℝ) * lam0) +
          (1 + 66 * (E : ℝ) ^ 2 * (n : ℝ) ^ 4 * η ^ 2 * activeProb ξ S / lam0) * Vc) := by
          rw [asyncDropNeighborhood_def, asyncDropDelayErr_def, stepDropErr_def]; ring
    _ = 512 * (1 - ξ) ^ 2 * (n : ℝ) ^ 3 * κ ^ 2 * d / ((m : ℝ) * lam0 ^ 2) +
          (4 / lam0) *
            ((1 + 66 * (E : ℝ) ^ 2 * (n : ℝ) ^ 4 * η ^ 2 * activeProb ξ S / lam0) * Vc) := by
          field_simp [hlam0.ne']; ring
    _ ≤ 512 * (1 - ξ) ^ 2 * (n : ℝ) ^ 3 * κ ^ 2 * d / ((m : ℝ) * lam0 ^ 2) +
          (4 / lam0) *
            (2 * (8 * (n : ℝ) * κ ^ 2 * (1 - ξ) / (ξ * ((S : ℝ) + 1)) +
              (1 - ξ) ^ 2 * ((n : ℝ) / m) * (2 * Brow + 2 * R ^ 2))) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left hVc_2 (by positivity))
    _ = _ := by ring

lemma pow_sub_delay_le_two_mul_pow_ico {E : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hstep : 1 / 2 ≤ ρ ^ (2 * E)) {δ : ℕ → ℕ} {s u : ℕ} (hu1 : s - δ s ≤ u)
    (hδu : δ u ≤ E) (hδs : δ s ≤ E) :
    ρ ^ (u - δ u) ≤ 2 * ρ ^ s := by
  have hgap : s ≤ (u - δ u) + 2 * E := by omega
  have hp1 : ρ ^ ((u - δ u) + 2 * E) ≤ ρ ^ s := pow_le_pow_of_le_one hρ0 hρ1 hgap
  rw [pow_add] at hp1
  have hmul : (1 / 2) * ρ ^ (u - δ u) ≤ ρ ^ (u - δ u) * ρ ^ (2 * E) := by
    nlinarith only [mul_le_mul_of_nonneg_left hstep (pow_nonneg hρ0 (u - δ u))]
  linarith only [hmul, hp1]

/-- **Theorem 4.1 / Theorem D.1**: Global geometric convergence of
`AsyncDrop` (on the fresh-mask trajectory restricted by the indicator $1_{E_t}$ of staying inside
the $R/2$-ball $E_t$ around good initialization $(\mathbf{W}_0, \mathbf{a})$):
for all $t \le T$,
$$\mathbb{E}_{[\mathbf{M}_t]}[1_{E_t} \|\mathbf{u}_t - \mathbf{y}\|_2^2] \le
\left(1 - \frac{\xi \theta \eta \lambda_0}{4}\right)^t \|\mathbf{u}_0 - \mathbf{y}\|_2^2 +
\mathrm{asyncDropNeighborhood}(m, n, d, S, E, \xi, \eta, \kappa, R, B_{\mathrm{row}},
\lambda_0).$$ -/
theorem asyncDrop_convergence_of_goodInit {n S m p d T E : ℕ} (ξ : I) {η : ℝ}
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
    {t : ℕ} (ht : t ≤ T) :
    ∫ Ms, (trajBallEvent T S η a X y W₀ δ R t).indicator
        (fun Ms ↦ mseLoss (ξ : ℝ) a X y
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t)) Ms
        ∂(maskSeqMeasure T S m ξ) ≤
      (1 - (ξ : ℝ) * activeProb (ξ : ℝ) S * η * lam0 / 4) ^ t *
          mseLoss (ξ : ℝ) a X y W₀ +
        asyncDropNeighborhood m n d S E (ξ : ℝ) η κ R Brow lam0 := by
  set μ := maskSeqMeasure T S m ξ
  set θ := activeProb (ξ : ℝ) S
  set Vc := surrogateCondPredVarBound m n S (ξ : ℝ) κ R Brow
  set Err₀ := stepDropErr m n d S (ξ : ℝ) κ R Brow lam0
  set N := asyncDropNeighborhood m n d S E (ξ : ℝ) η κ R Brow lam0
  set M₀ := mseLoss (ξ : ℝ) a X y W₀
  set β : ℝ := (ξ : ℝ) * θ * η
  set γ : ℝ := β * lam0 / 4
  set ρ : ℝ := 1 - γ
  have hξ0 : 0 ≤ (ξ : ℝ) := ξ.2.1
  have hξ1 : (ξ : ℝ) ≤ 1 := ξ.2.2
  have hθ0 : 0 ≤ θ := activeProb_nonneg hξ0 hξ1 S
  have hθ1 : θ ≤ 1 := activeProb_le_one hξ1 S
  have hVc0 : 0 ≤ Vc := surrogateCondPredVarBound_nonneg hξ0 hξ1 hBrow
  have hErr0 : 0 ≤ Err₀ := stepDropErr_nonneg hξ0 hξ1 hBrow hlam0.le
  have hN0 : 0 ≤ N := asyncDropNeighborhood_nonneg hξ0 hξ1 hBrow hlam0.le
  have hM0 : 0 ≤ M₀ := by dsimp only [M₀]; rw [mseLoss_def]; positivity
  have hlam0_le : lam0 ≤ 1 := lam0_le_one_of_le_eigenvalues₀ hn hX hinf
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnsq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
  have hEn_le : (E : ℝ) * (n : ℝ) ^ 2 * η ≤ lam0 / 72 := by
    have h1 : (E : ℝ) * (n : ℝ) ^ 2 * η ≤ ((E : ℝ) + 1) * (n : ℝ) ^ 2 * η := by
      have : 0 ≤ (n : ℝ) ^ 2 * η := by positivity
      nlinarith only [this]
    linarith only [h1, hstep_eta]
  have hstep_eta1 : 4 * (n : ℝ) ^ 2 * η ≤ lam0 / 18 := by
    have h1 : (n : ℝ) ^ 2 * η ≤ ((E : ℝ) + 1) * (n : ℝ) ^ 2 * η := by
      have : 0 ≤ (n : ℝ) ^ 2 * η := by positivity
      nlinarith only [this]
    linarith only [h1, hstep_eta]
  have hη_le : η ≤ lam0 / 72 := by
    have h1 : 4 * 1 * η ≤ 4 * (n : ℝ) ^ 2 * η := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnsq1 (by norm_num)) hη
    linarith only [h1, hstep_eta1]
  have hβ0 : 0 ≤ β := by positivity
  have hγ0 : 0 ≤ γ := by positivity
  have hγ_le : γ ≤ 1 / 288 := by
    have hβ_le : β ≤ lam0 / 72 := calc
      (ξ : ℝ) * θ * η ≤ 1 * 1 * (lam0 / 72) := by gcongr
      _ = lam0 / 72 := by ring
    dsimp only [γ]
    calc
      β * lam0 / 4 ≤ (lam0 / 72) * 1 / 4 := by gcongr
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
            dsimp only [γ, β]; rw [Nat.cast_mul, Nat.cast_ofNat]; field_simp [hn_ne]
        _ ≤ 2 * (lam0 / 72) * (1 * 1 * 1 / 4) / 1 := by
            gcongr
        _ = lam0 / 144 := by ring
        _ ≤ 1 / 2 := by linarith only [hlam0_le]
    have hsub : 1 - ↑(2 * E) * (1 - ρ) = 1 + ↑(2 * E) * (ρ - 1) := by ring
    linarith only [hbern, h2Eγ, hsub]
  have hball_abs : |η| * (2 * (n : ℝ) * κ + (n : ℝ) / Real.sqrt m * C) ≤ R / 2 := by
    rwa [abs_of_nonneg hη]
  let Φ : ℕ → ℝ := fun k ↦ ∫ Ms, (trajBallEvent T S η a X y W₀ δ R k).indicator
    (fun Ms ↦ mseLoss (ξ : ℝ) a X y
      (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ k)) Ms ∂μ
  have hgoal : ∀ k : ℕ, k ≤ T → Φ k ≤ ρ ^ k * M₀ + N := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkT
      cases k with
      | zero =>
          have hpt : ∀ Ms : Fin T → Fin S → Fin m → ℝ,
              (trajBallEvent T S η a X y W₀ δ R 0).indicator
                (fun Ms ↦ mseLoss (ξ : ℝ) a X y
                  (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ 0)) Ms ≤ M₀ := by
            intro Ms
            by_cases hmem : Ms ∈ trajBallEvent T S η a X y W₀ δ R 0
            · simp [hmem, M₀]
            · simp [hmem, hM0]
          have h0_le : Φ 0 ≤ M₀ := by
            calc
              Φ 0 ≤ ∫ _Ms : Fin T → Fin S → Fin m → ℝ, M₀ ∂μ :=
                    integral_mono (integrable_trajBallEvent_mseLoss (T := T) ξ η ha hX y W₀ δ hR
                      le_rfl) (integrable_const _) hpt
              _ = M₀ := by simp [integral_const, smul_eq_mul, probReal_univ]
          simpa only [pow_zero, one_mul] using h0_le.trans (le_add_of_nonneg_right hN0)
      | succ s =>
          have hsT : s < T := hkT
          rcases Nat.eq_zero_or_pos T with rfl | _
          · exact absurd hsT (Nat.not_lt_zero s)
          obtain ⟨T', hT_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hsT.bot_lt)
          subst hT_eq
          let ks : Fin (T' + 1) := ⟨s, hsT⟩
          let F : (Fin (T' + 1) → Fin S → Fin m → ℝ) → ℝ :=
            (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
              (fun Ms ↦ mseLoss (ξ : ℝ) a X y
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s + 1)))
          let G : (Fin (T' + 1) → Fin S → Fin m → ℝ) → ℝ :=
            (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
              (fun Ms ↦ (1 - β * lam0 / 3) * mseLoss (ξ : ℝ) a X y
                  (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s) +
                β * (33 * (n : ℝ) ^ 3 / lam0 * weightsFrobNorm (fun r ↦
                  asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s) r -
                    asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r) ^ 2 + Err₀))
          have hF_int : Integrable F μ :=
            integrable_trajBallEvent_mseLoss_succ ξ η ha hX hC hy W₀ δ hκ hR hinner
              hball_abs hsT
          have hm_es : MeasurableSet (trajBallEvent (T' + 1) S η a X y W₀ δ R s) :=
            measurableSet_trajBallEvent (T' + 1) S η a X y W₀ δ R s
          have hG1_int := (integrable_trajBallEvent_mseLoss (S := S) (T := T' + 1) ξ η ha hX y
            W₀ δ hR (le_rfl : s ≤ s)).const_mul (1 - β * lam0 / 3)
          have hG2_int : Integrable ((trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
              (fun Ms ↦ weightsFrobNorm (fun r ↦
                asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s) r -
                  asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r) ^ 2)) μ := by
            have h1 := integrable_trajBallEvent_weightsFrobNorm_sq_sub (S := S) (T := T' + 1)
              (R := R) ξ η a X y W₀ δ (le_rfl : s ≤ s)
            simpa only [Nat.min_eq_left (hδ.le_t s)] using h1
          have hG3_int : Integrable ((trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
              (fun _ ↦ β * Err₀)) μ :=
            integrable_indicator_of_ae_bound ξ hm_es measurable_const (β * Err₀) (by positivity)
              (ae_of_all _ fun _ _ ↦ by rw [abs_of_nonneg (by positivity)])
          have hG_sum_eq : (fun Ms : Fin (T' + 1) → Fin S → Fin m → ℝ ↦
                (1 - β * lam0 / 3) * (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
                    (fun Ms ↦ mseLoss (ξ : ℝ) a X y
                      (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s)) Ms +
                  (β * (33 * (n : ℝ) ^ 3 / lam0) *
                    (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
                      (fun Ms ↦ weightsFrobNorm (fun r ↦
                        asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s) r -
                          asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r) ^ 2) Ms +
                    (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
                      (fun _ ↦ β * Err₀) Ms)) = G := by
            funext Ms
            by_cases hmem : Ms ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R s
            · simp only [Set.indicator_of_mem hmem, G]; ring
            · simp [hmem, G]
          have hG_int : Integrable G μ := by
            rw [← hG_sum_eq]
            exact hG1_int.add ((hG2_int.const_mul _).add hG3_int)
          have hG_indep : ∀ M Ms',
              G (ks.insertNth M Ms') = G (ks.insertNth (fun _ _ ↦ 0) Ms') := by
            intro M Ms'
            have hiff := mem_trajBallEvent_insertNth_iff η a X y W₀ δ R ks M (fun _ _ ↦ 0) Ms'
              (le_rfl : s ≤ (ks : ℕ))
            have hW1 := asyncDropFreshTrajectory_insertNth_le η a X y W₀ δ ks M (fun _ _ ↦ 0) Ms'
              (le_rfl : s ≤ (ks : ℕ))
            have hW2 := asyncDropFreshTrajectory_insertNth_le η a X y W₀ δ ks M (fun _ _ ↦ 0) Ms'
              (Nat.sub_le s (δ s) : s - δ s ≤ (ks : ℕ))
            by_cases hmem :
                ks.insertNth (fun _ _ ↦ 0) Ms' ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R s
            · have hmem' := hiff.mpr hmem
              simp only [G, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', hW1, hW2]
            · have hmem' : ks.insertNth M Ms' ∉ trajBallEvent (T' + 1) S η a X y W₀ δ R s := by
                rwa [hiff]
              simp only [G, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
          have hstep : ∀ Ms' : Fin T' → Fin S → Fin m → ℝ,
              ∫ M : Fin S → Fin m → ℝ, F (ks.insertNth M Ms') ∂(stepMaskMeasure S m ξ) ≤
                G (ks.insertNth (fun _ _ ↦ 0) Ms') := by
            intro Ms'
            by_cases hmem :
                ks.insertNth (fun _ _ ↦ 0) Ms' ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R s
            · have hmem' : ∀ M : Fin S → Fin m → ℝ,
                  ks.insertNth M Ms' ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R s := fun M ↦
                (mem_trajBallEvent_insertNth_iff η a X y W₀ δ R ks M (fun _ _ ↦ 0) Ms'
                  (le_rfl : s ≤ (ks : ℕ))).mpr hmem
              let W_curr := asyncDropFreshTrajectory η a X y W₀
                (extendMasks (ks.insertNth (fun _ _ ↦ 0) Ms')) δ s
              let W_del := asyncDropFreshTrajectory η a X y W₀
                (extendMasks (ks.insertNth (fun _ _ ↦ 0) Ms')) δ (s - δ s)
              have hWc_half : ∀ r : Fin m, ‖W_curr r - W₀ r‖ ≤ R / 2 := fun r ↦
                hmem s le_rfl r
              have hWc : ∀ r : Fin m, ‖W_curr r - W₀ r‖ ≤ R := fun r ↦
                (hWc_half r).trans (by linarith only [hR])
              have hWd : ∀ r : Fin m, ‖W_del r - W₀ r‖ ≤ R := fun r ↦
                (hmem (s - δ s) (Nat.sub_le s (δ s)) r).trans (by linarith only [hR])
              have hWn : ∀ M : Fin S → Fin m → ℝ, IsBinaryMask M →
                  ∀ r : Fin m, ‖asyncDropStep η M a X y W_curr W_del r - W₀ r‖ ≤ R :=
                fun M hM r ↦ norm_asyncDropStep_sub_le hM ha hX hC hy hκ hWc_half hWd hinner
                  hball_abs r
              have hfrob_curr : weightsFrobNorm W_curr ≤ κ * Real.sqrt (2 * m * d) :=
                weightsFrobNorm_le_of_ball hR hWc hfrob0
              have hlam_curr := hlam W_curr hWc
              have hF_eq : (fun M : Fin S → Fin m → ℝ ↦ F (ks.insertNth M Ms')) =
                  fun M ↦ ‖predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del) - y‖ ^ 2 := by
                funext M
                have hWc_eq := asyncDropFreshTrajectory_insertNth_le η a X y W₀ δ ks M
                  (fun _ _ ↦ 0) Ms' (le_rfl : s ≤ (ks : ℕ))
                have hWd_eq := asyncDropFreshTrajectory_insertNth_le η a X y W₀ δ ks M
                  (fun _ _ ↦ 0) Ms' (Nat.sub_le s (δ s) : s - δ s ≤ (ks : ℕ))
                have hM_eq : extendMasks (ks.insertNth M Ms') s = M :=
                  extendMasks_insertNth_self ks M Ms'
                have hnext_eq : asyncDropFreshTrajectory η a X y W₀
                    (extendMasks (ks.insertNth M Ms')) δ (s + 1) =
                    asyncDropStep η M a X y W_curr W_del := by
                  rw [asyncDropFreshTrajectory_succ η a X y W₀ _ δ s (hδ.le_t s), hM_eq, hWc_eq,
                    hWd_eq]
                simp only [F, Set.indicator_of_mem (hmem' M), hnext_eq, mseLoss_def]
              rw [hF_eq]
              simp only [G, Set.indicator_of_mem hmem, mseLoss_def, W_curr, W_del]
              exact integral_norm_sq_predVec_asyncDropStep_sub_le ξ hn hm ha hX y hBrow hB hη
                hlam0 hlam0_le hflip_bd hstep_eta1 hWc hWd hWn hfrob_curr hinner hrow hflip
                hlam_curr
            · have hF0 : (fun M : Fin S → Fin m → ℝ ↦ F (ks.insertNth M Ms')) = fun _ ↦ 0 := by
                funext M
                have hnot : ks.insertNth M Ms' ∉ trajBallEvent (T' + 1) S η a X y W₀ δ R s := by
                  rwa [mem_trajBallEvent_insertNth_iff η a X y W₀ δ R ks M (fun _ _ ↦ 0) Ms'
                    (le_rfl : s ≤ (ks : ℕ))]
                simp only [F, Set.indicator_of_notMem hnot]
              rw [hF0, integral_zero]
              simp only [G, Set.indicator_of_notMem hmem, le_rfl]
          have hpi := integral_pi_step_bound ξ ks F G hF_int hG_int hG_indep hstep
          have hmono_es : Φ (s + 1) ≤ ∫ Ms, F Ms ∂μ := by
            refine integral_mono
              (integrable_trajBallEvent_mseLoss (T := T' + 1) ξ η ha hX y W₀ δ hR le_rfl)
              hF_int fun Ms ↦ ?_
            have hmse0 : 0 ≤ mseLoss (ξ : ℝ) a X y
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s + 1)) := by
              rw [mseLoss_def]; positivity
            by_cases hmem : Ms ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R (s + 1)
            · have hmem' : Ms ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R s :=
                trajBallEvent_antitone (T' + 1) S η a X y W₀ δ R (Nat.le_succ s) hmem
              simp only [F, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', le_rfl]
            · simp only [F, Set.indicator_of_notMem hmem]
              by_cases hmem' : Ms ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R s
              · simp [hmem', hmse0]
              · simp [hmem']
          have hG_int_le : ∫ Ms, G Ms ∂μ ≤
              (1 - β * lam0 / 3) * Φ s +
                β * (33 * (n : ℝ) ^ 3 / lam0 *
                  ∫ Ms, (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
                    (fun Ms ↦ weightsFrobNorm (fun r ↦
                      asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s) r -
                        asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r) ^ 2) Ms ∂μ +
                  Err₀) := by
            have hG_eq_int : ∫ Ms, G Ms ∂μ =
                (1 - β * lam0 / 3) * Φ s +
                  (β * (33 * (n : ℝ) ^ 3 / lam0) *
                    ∫ Ms, (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
                      (fun Ms ↦ weightsFrobNorm (fun r ↦
                        asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s) r -
                          asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r) ^ 2) Ms ∂μ +
                    ∫ Ms, (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
                      (fun _ ↦ β * Err₀) Ms ∂μ) := by
              have hG2_scaled := hG2_int.const_mul (β * (33 * (n : ℝ) ^ 3 / lam0))
              have hadd1 := integral_add hG1_int (hG2_scaled.add hG3_int)
              have hadd2 := integral_add hG2_scaled hG3_int
              dsimp only [Pi.add_apply] at hadd1 hadd2
              rw [← hG_sum_eq]
              dsimp only
              rw [hadd1, hadd2, integral_const_mul, integral_const_mul]
            have hind_err_le : ∫ Ms, (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
                (fun _ ↦ β * Err₀) Ms ∂μ ≤ β * Err₀ := by
              calc
                ∫ Ms, (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
                    (fun _ ↦ β * Err₀) Ms ∂μ
                  ≤ ∫ _Ms : Fin (T' + 1) → Fin S → Fin m → ℝ, β * Err₀ ∂μ :=
                      integral_mono hG3_int (integrable_const _) fun Ms ↦ by
                        by_cases hmem : Ms ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R s
                        · simp [hmem]
                        · rw [Set.indicator_of_notMem hmem]; positivity
                _ = β * Err₀ := by simp [integral_const, smul_eq_mul, probReal_univ]
            linarith only [hG_eq_int, hind_err_le]
          have hstal := integral_trajBallEvent_weightsFrobNorm_sq_sub_le (S := S) ξ η ha hX hC hy
            W₀ δ hκ hR hBrow hinner hrow hδ (hsT.le)
          have hsum_ih : ∑ u ∈ Finset.Ico (s - δ s) s, (Vc + Φ (u - δ u)) ≤
              (E : ℝ) * Vc + (E : ℝ) * (2 * ρ ^ s * M₀ + N) := by
            have hterm_le : ∀ u ∈ Finset.Ico (s - δ s) s,
                Vc + Φ (u - δ u) ≤ Vc + (2 * ρ ^ s * M₀ + N) := fun u hu ↦ by
              have hu_lt : u < s := (Finset.mem_Ico.mp hu).2
              have hu_del_lt : u - δ u < s := lt_of_le_of_lt (Nat.sub_le u (δ u)) hu_lt
              have hih_u := ih (u - δ u) (Nat.lt_succ_of_le hu_del_lt.le)
                (hu_del_lt.le.trans hsT.le)
              have hpow_u := pow_sub_delay_le_two_mul_pow_ico hρ0 hρ1 hpow_half
                (Finset.mem_Ico.mp hu).1 (hδ.le_E u) (hδ.le_E s)
              have h1 : ρ ^ (u - δ u) * M₀ ≤ 2 * ρ ^ s * M₀ :=
                mul_le_mul_of_nonneg_right hpow_u hM0
              linarith only [hih_u, h1]
            have hcard_le : ((Finset.Ico (s - δ s) s).card : ℝ) ≤ E := by
              rw [Nat.card_Ico, Nat.sub_sub_self (hδ.le_t s)]
              exact_mod_cast hδ.le_E s
            calc
              ∑ u ∈ Finset.Ico (s - δ s) s, (Vc + Φ (u - δ u))
                ≤ ∑ _u ∈ Finset.Ico (s - δ s) s, (Vc + (2 * ρ ^ s * M₀ + N)) :=
                    Finset.sum_le_sum hterm_le
              _ = ((Finset.Ico (s - δ s) s).card : ℝ) * (Vc + (2 * ρ ^ s * M₀ + N)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (E : ℝ) * (Vc + (2 * ρ ^ s * M₀ + N)) := by
                    refine mul_le_mul_of_nonneg_right hcard_le ?_
                    have hp0 : 0 ≤ ρ ^ s := pow_nonneg hρ0 s
                    positivity
              _ = (E : ℝ) * Vc + (E : ℝ) * (2 * ρ ^ s * M₀ + N) := by ring
          have hstal_mul : 33 * (n : ℝ) ^ 3 / lam0 *
                ∫ Ms, (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
                  (fun Ms ↦ weightsFrobNorm (fun r ↦
                    asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s) r -
                      asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r) ^ 2) Ms ∂μ ≤
              asyncDropDelayErr m n S E (ξ : ℝ) η κ R Brow lam0 +
                (132 * (E : ℝ) ^ 2 * (n : ℝ) ^ 4 * η ^ 2 * θ / lam0) * (ρ ^ s * M₀) +
                (66 * (E : ℝ) ^ 2 * (n : ℝ) ^ 4 * η ^ 2 * θ / lam0) * N := by
            have hmul1 : 33 * (n : ℝ) ^ 3 / lam0 *
                  ∫ Ms, (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
                    (fun Ms ↦ weightsFrobNorm (fun r ↦
                      asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s) r -
                        asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r) ^ 2) Ms ∂μ ≤
                33 * (n : ℝ) ^ 3 / lam0 *
                  (2 * (E : ℝ) * (n : ℝ) * η ^ 2 * θ *
                    ((E : ℝ) * Vc + (E : ℝ) * (2 * ρ ^ s * M₀ + N))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact hstal.trans (mul_le_mul_of_nonneg_left hsum_ih (by positivity))
            refine hmul1.trans_eq ?_
            rw [asyncDropDelayErr_def]
            ring
          have hcoef_2 : 132 * (E : ℝ) ^ 2 * (n : ℝ) ^ 4 * η ^ 2 * θ / lam0 ≤ lam0 / 12 := by
            have hsq : ((E : ℝ) * (n : ℝ) ^ 2 * η) ^ 2 ≤ (lam0 / 72) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hEn_le 2
            calc
              132 * (E : ℝ) ^ 2 * (n : ℝ) ^ 4 * η ^ 2 * θ / lam0
                = 132 * ((E : ℝ) * (n : ℝ) ^ 2 * η) ^ 2 * θ / lam0 := by ring
              _ ≤ 132 * (lam0 / 72) ^ 2 * 1 / lam0 := by gcongr
              _ = (132 / 5184) * lam0 := by field_simp [hlam0.ne']; ring
              _ ≤ lam0 / 12 := by linarith only [hlam0.le]
          have hcoef_1 : 66 * (E : ℝ) ^ 2 * (n : ℝ) ^ 4 * η ^ 2 * θ / lam0 ≤ lam0 / 12 := by
            have hhalf : 66 * (E : ℝ) ^ 2 * (n : ℝ) ^ 4 * η ^ 2 * θ / lam0 ≤
                132 * (E : ℝ) ^ 2 * (n : ℝ) ^ 4 * η ^ 2 * θ / lam0 := by
              have h0 : 0 ≤ 66 * (E : ℝ) ^ 2 * (n : ℝ) ^ 4 * η ^ 2 * θ / lam0 := by positivity
              have h2 : 132 * (E : ℝ) ^ 2 * (n : ℝ) ^ 4 * η ^ 2 * θ / lam0 =
                  2 * (66 * (E : ℝ) ^ 2 * (n : ℝ) ^ 4 * η ^ 2 * θ / lam0) := by ring
              linarith only [h0, h2]
            linarith only [hcoef_2, hhalf]
          have hih_s : Φ s ≤ ρ ^ s * M₀ + N := ih s (Nat.lt_succ_self s) hsT.le
          have hβ_lam : 0 ≤ 1 - β * lam0 / 3 := by
            have : β * lam0 / 3 ≤ 4 / 288 := by dsimp only [γ] at hγ_le; linarith only [hγ_le]
            linarith only [this]
          have hPhi_s_mul : (1 - β * lam0 / 3) * Φ s ≤
              (1 - β * lam0 / 3) * (ρ ^ s * M₀) + (1 - β * lam0 / 3) * N := by
            have h1 := mul_le_mul_of_nonneg_left hih_s hβ_lam
            linarith only [h1]
          have hN_absorb : (1 - β * lam0 / 3) * N + β * (lam0 / 12) * N +
              β * (asyncDropDelayErr m n S E (ξ : ℝ) η κ R Brow lam0 + Err₀) = N := by
            have heqN : β * (lam0 / 4) * N =
                β * (asyncDropDelayErr m n S E (ξ : ℝ) η κ R Brow lam0 + Err₀) := by
              dsimp only [N, Err₀]
              rw [asyncDropNeighborhood_def]
              field_simp [hlam0.ne']
            linarith only [heqN]
          have hM_mul : (132 * (E : ℝ) ^ 2 * (n : ℝ) ^ 4 * η ^ 2 * θ / lam0) * (ρ ^ s * M₀) ≤
              (lam0 / 12) * (ρ ^ s * M₀) :=
            mul_le_mul_of_nonneg_right hcoef_2 (mul_nonneg (pow_nonneg hρ0 s) hM0)
          have hN_mul : (66 * (E : ℝ) ^ 2 * (n : ℝ) ^ 4 * η ^ 2 * θ / lam0) * N ≤
              (lam0 / 12) * N :=
            mul_le_mul_of_nonneg_right hcoef_1 hN0
          have hcomb_in : 33 * (n : ℝ) ^ 3 / lam0 *
                ∫ Ms, (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
                  (fun Ms ↦ weightsFrobNorm (fun r ↦
                    asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s) r -
                      asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r) ^ 2) Ms ∂μ +
                Err₀ ≤
              (lam0 / 12) * (ρ ^ s * M₀) + (lam0 / 12) * N +
                (asyncDropDelayErr m n S E (ξ : ℝ) η κ R Brow lam0 + Err₀) := by
            linarith only [hstal_mul, hM_mul, hN_mul]
          have hcomb_outer := mul_le_mul_of_nonneg_left hcomb_in hβ0
          calc
            Φ (s + 1) ≤ ∫ Ms, F Ms ∂μ := hmono_es
            _ ≤ ∫ Ms, G Ms ∂μ := hpi
            _ ≤ (1 - β * lam0 / 3) * Φ s +
                  β * (33 * (n : ℝ) ^ 3 / lam0 *
                    ∫ Ms, (trajBallEvent (T' + 1) S η a X y W₀ δ R s).indicator
                      (fun Ms ↦ weightsFrobNorm (fun r ↦
                        asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - δ s) r -
                          asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r) ^ 2) Ms ∂μ +
                    Err₀) := hG_int_le
            _ ≤ ((1 - β * lam0 / 3) * (ρ ^ s * M₀) + (1 - β * lam0 / 3) * N) +
                  β * ((lam0 / 12) * (ρ ^ s * M₀) + (lam0 / 12) * N +
                    (asyncDropDelayErr m n S E (ξ : ℝ) η κ R Brow lam0 + Err₀)) :=
                  add_le_add hPhi_s_mul hcomb_outer
            _ = ρ ^ (s + 1) * M₀ +
                  ((1 - β * lam0 / 3) * N + β * (lam0 / 12) * N +
                    β * (asyncDropDelayErr m n S E (ξ : ℝ) η κ R Brow lam0 + Err₀)) := by
                  rw [pow_succ']
                  dsimp only [ρ, γ]
                  ring
            _ = ρ ^ (s + 1) * M₀ + N := by rw [hN_absorb]
  exact hgoal t ht

/-- **Remark 1 (full-keep $\xi = 1$ specialization)**: when all neurons are kept ($\xi = 1$),
`asyncDropNeighborhood` vanishes identically and the expected MSE contracts geometrically at rate
$1 - \frac{1}{4}\theta \eta \lambda_0$. -/
theorem asyncDrop_convergence_full_keep {n S m p d T E : ℕ} {η : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hS : 0 < S) {a : Fin m → Fin p → ℝ}
    (ha : IsSecondLayerWeight a) {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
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
    {t : ℕ} (ht : t ≤ T) :
    ∫ Ms, (trajBallEvent T S η a X y W₀ δ R t).indicator
        (fun Ms ↦ mseLoss 1 a X y
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t)) Ms
        ∂(maskSeqMeasure T S m 1) ≤
      (1 - η * lam0 / 4) ^ t * mseLoss 1 a X y W₀ := by
  have h := asyncDrop_convergence_of_goodInit (S := S) 1 hn hm ha hX hC hy δ hκ hR hBrow hB hη
    hlam0 hinf hδ hflip_bd hstep_eta hball_eta hfrob0 hinner hrow hflip hlam ht
  simpa only [Set.Icc.coe_one, activeProb_full_keep S hS, one_mul, asyncDropNeighborhood_one,
    add_zero] using h

/-- **Remark 1 (synchronous $\delta_t = 0$ specialization on `asyncDropTrajectory`)**: when
delays vanish ($\delta = 0$, $E = 0$), `asyncDropFreshTrajectory` coincides identically with the
original `asyncDropTrajectory` recursion, so Theorem 4.1 holds directly for
`asyncDropTrajectory`. -/
theorem asyncDrop_convergence_sync_trajectory {n S m p d T : ℕ} (ξ : I) {η : ℝ}
    (hn : 0 < n) (hm : 0 < m) {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) {y : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ i : Fin n, |y i| ≤ C)
    {W₀ : Fin m → EuclideanSpace ℝ (Fin d)} {κ R Brow B lam0 : ℝ}
    (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hBrow : 0 ≤ Brow) (hB : 0 ≤ B)
    (hη : 0 ≤ η) (hlam0 : 0 < lam0)
    (hinf : lam0 ≤ (infNtkMatrix_isHermitian X).eigenvalues₀
      ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩)
    (hflip_bd : 6 * (n : ℝ) * Real.sqrt n * (B / m) ≤ lam0 / 8)
    (hstep_eta : 72 * (n : ℝ) ^ 2 * η ≤ lam0)
    (hball_eta : η * (2 * (n : ℝ) * κ + (n : ℝ) / Real.sqrt m * C) ≤ R / 2)
    (hfrob0 : weightsFrobNorm W₀ ≤ κ * Real.sqrt (2 * m * d) - Real.sqrt m * R)
    (hinner : ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2)
    (hrow : ∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ Brow)
    (hflip : ∀ (i : Fin n) (j : Fin p), ((actFlipSet (X i j) R W₀).card : ℝ) ≤ B)
    (hlam : ∀ W : Fin m → EuclideanSpace ℝ (Fin d), (∀ r : Fin m, ‖W r - W₀ r‖ ≤ R) →
      lam0 / 2 ≤ (ntkMatrix_isHermitian a X W).eigenvalues₀
        ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩)
    {t : ℕ} (ht : t ≤ T) :
    ∫ Ms, {Ms : Fin T → Fin S → Fin m → ℝ | ∀ s ≤ t, ∀ r : Fin m,
        ‖asyncDropTrajectory η a X y W₀ (extendMasks Ms) (fun _ ↦ 0) s r - W₀ r‖ ≤ R / 2}.indicator
        (fun Ms ↦ mseLoss (ξ : ℝ) a X y
          (asyncDropTrajectory η a X y W₀ (extendMasks Ms) (fun _ ↦ 0) t)) Ms
        ∂(maskSeqMeasure T S m ξ) ≤
      (1 - (ξ : ℝ) * activeProb (ξ : ℝ) S * η * lam0 / 4) ^ t *
          mseLoss (ξ : ℝ) a X y W₀ +
        asyncDropNeighborhood m n d S 0 (ξ : ℝ) η κ R Brow lam0 := by
  have hconv := asyncDrop_convergence_of_goodInit (S := S) ξ hn hm ha hX hC hy (fun _ ↦ 0) hκ hR
    hBrow hB hη hlam0 hinf (isBoundedDelaySchedule_zero 0) hflip_bd
    (by simpa using hstep_eta) hball_eta hfrob0 hinner hrow hflip hlam ht
  have hset : {Ms : Fin T → Fin S → Fin m → ℝ | ∀ s ≤ t, ∀ r : Fin m,
        ‖asyncDropTrajectory η a X y W₀ (extendMasks Ms) (fun _ ↦ 0) s r - W₀ r‖ ≤ R / 2} =
      trajBallEvent T S η a X y W₀ (fun _ ↦ 0) R t := by
    ext Ms
    simp only [Set.mem_ofPred_eq, mem_trajBallEvent_iff]
    refine forall₂_congr fun s _ ↦ forall_congr' fun r ↦ ?_
    rw [asyncDropTrajectory_eq_asyncDropFreshTrajectory_of_zero]
  have hfun : (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
        mseLoss (ξ : ℝ) a X y
          (asyncDropTrajectory η a X y W₀ (extendMasks Ms) (fun _ ↦ 0) t)) =
      fun Ms ↦ mseLoss (ξ : ℝ) a X y
        (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) (fun _ ↦ 0) t) := by
    funext Ms
    rw [asyncDropTrajectory_eq_asyncDropFreshTrajectory_of_zero]
  simpa only [hset, hfun] using hconv

end

end Papers.arxiv_2210_16105
