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

public import Papers.arxiv_2210_16105.Convergence

import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Finite-Horizon and Full-Keep Synchronous Ball Invariance (`AsyncDrop`)

This module formalizes deterministic $R/2$-ball invariance guarantees for the fresh-mask `AsyncDrop`
trajectory along with shared elementary real/Hilbert-space inequalities and measurability helpers
reused in the perturbation-stability analysis of Appendix D.6 of arXiv:2210.16105 (v1).

## Main declarations

* `Papers.arxiv_2210_16105.prob_trajBallEvent_eq_one_of_horizon`: finite-horizon deterministic
  ball-stay guarantee under $(T \eta)(2 n \kappa + n C / \sqrt{m}) \le R / 2$.
* `Papers.arxiv_2210_16105.prob_trajBallEvent_eq_one_of_fullKeep_sync`: all-horizon ball
  invariance for full-keep ($\xi = 1$, $S > 0$) synchronous ($\delta = 0$) trajectories via
  geometric loss contraction.

## Source correspondence

* Appendix D.6 (`AsyncDrop.tex`, lines 1540–1580): perturbation ball invariance regimes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set WithLp Finset TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace BigOperators unitInterval

namespace Papers.arxiv_2210_16105

noncomputable section

/-! ### Part 1: Elementary Real, Expectation, and Trajectory Measurability Helpers -/

lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have h2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

lemma sqrt_one_sub_le {γ : ℝ} (hγ1 : γ ≤ 1) :
    Real.sqrt (1 - γ) ≤ 1 - γ / 2 := by
  rw [Real.sqrt_le_left (by linarith only [hγ1])]
  nlinarith only [sq_nonneg γ]

lemma sum_range_pow_one_sub_le (T : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∑ s ∈ Finset.range T, (1 - α) ^ s ≤ 1 / α := by
  have hmul : α * ∑ s ∈ Finset.range T, (1 - α) ^ s = 1 - (1 - α) ^ T := by
    induction T with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hp0 : 0 ≤ (1 - α) ^ T := pow_nonneg (sub_nonneg.mpr hα1) T
  rw [le_div_iff₀ hα0]
  linarith only [hmul, hp0]

lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let c : ℝ := ∫ x, f x ∂μ
  have h0 : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hfc : Integrable (fun x ↦ (-2 * c) * f x) μ := hf.const_mul _
  have hexp : (fun x : Ω ↦ (f x - c) ^ 2) = fun x ↦ f x ^ 2 + ((-2 * c) * f x + c ^ 2) := by
    funext x; ring
  have h01 : ∫ x, (f x - c) ^ 2 ∂μ =
      ∫ x, f x ^ 2 ∂μ + ∫ x, ((-2 * c) * f x + c ^ 2) ∂μ := by
    rw [hexp]
    exact integral_add hf2 (hfc.add (integrable_const _))
  have h02 : ∫ x, ((-2 * c) * f x + c ^ 2) ∂μ =
      ∫ x, (-2 * c) * f x ∂μ + ∫ _x : Ω, c ^ 2 ∂μ :=
    integral_add hfc (integrable_const _)
  rw [h01, h02, integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul] at h0
  dsimp only [c] at h0
  linarith only [h0]

private lemma ae_eq_one_stepMaskMeasure_one (S m : ℕ) :
    ∀ᵐ M ∂(stepMaskMeasure S m (1 : I)), M = fun _ _ ↦ 1 := by
  have hae : ∀ (s : Fin S) (r : Fin m), ∀ᵐ M ∂(stepMaskMeasure S m (1 : I)), M s r = 1 := by
    intro s r
    have hlaw := hasLaw_eval_stepMaskMeasure S m (1 : I) s r
    have hmeas1 : MeasurableSet ({(1 : ℝ)} : Set ℝ) := measurableSet_singleton 1
    have he1 : Ber((1 : ℝ), 0, (1 : I)) ({(1 : ℝ)} : Set ℝ) = 1 := by
      rw [bernoulliMeasure_apply (1 : I) hmeas1]; simp
    have h0 : Ber((1 : ℝ), 0, (1 : I)) ({(1 : ℝ)} : Set ℝ)ᶜ = 0 := by
      rw [measure_compl hmeas1 (measure_ne_top _ _), measure_univ, he1, tsub_self]
    have hae_ber : ∀ᵐ x ∂Ber((1 : ℝ), 0, (1 : I)), x = 1 := by
      rw [ae_iff]
      convert h0 using 2
      ext x; simp [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact (hlaw.ae_iff (p := fun x : ℝ ↦ x = 1) (by measurability)).mpr hae_ber
  have hae_all : ∀ᵐ M ∂(stepMaskMeasure S m (1 : I)), ∀ (s : Fin S) (r : Fin m), M s r = 1 :=
    ae_all_iff.mpr fun s ↦ ae_all_iff.mpr fun r ↦ hae s r
  filter_upwards [hae_all] with M hM
  ext s r; exact hM s r

private lemma ae_eq_one_maskSeqMeasure_one (T S m : ℕ) :
    ∀ᵐ Ms ∂(maskSeqMeasure T S m (1 : I)), ∀ t : Fin T, Ms t = fun _ _ ↦ 1 := by
  have hae_t : ∀ t : Fin T,
      ∀ᵐ Ms ∂(maskSeqMeasure T S m (1 : I)), Ms t = fun _ _ ↦ 1 := fun t ↦ by
    have hmp : MeasurePreserving (fun Ms : Fin T → Fin S → Fin m → ℝ ↦ Ms t)
        (maskSeqMeasure T S m (1 : I)) (stepMaskMeasure S m (1 : I)) :=
      measurePreserving_eval (fun _ : Fin T ↦ stepMaskMeasure S m (1 : I)) t
    have hm1 : MeasurableSet {M : Fin S → Fin m → ℝ | M = fun _ _ ↦ 1} :=
      measurableSet_singleton _
    rw [ae_iff,
      show {Ms : Fin T → Fin S → Fin m → ℝ | ¬ Ms t = fun _ _ ↦ 1} =
        (fun Ms : Fin T → Fin S → Fin m → ℝ ↦ Ms t) ⁻¹'
          {M : Fin S → Fin m → ℝ | M = fun _ _ ↦ 1}ᶜ from rfl,
      hmp.measure_preimage hm1.compl.nullMeasurableSet]
    exact ae_iff.mp (ae_eq_one_stepMaskMeasure_one S m)
  exact ae_all_iff.mpr hae_t

lemma measurable_aggSurrogateGrad_traj {n S m p d T : ℕ} (η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) (δ : ℕ → ℕ)
    (s t_w : ℕ) (r : Fin m) :
    Measurable (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
      aggSurrogateGrad (extendMasks Ms s) a X y
        (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w) r) := by
  simp only [aggSurrogateGrad_def, subnetGrad_def, subnetOutput_def]
  refine (((measurable_filterActiveInd r).comp (measurable_extendMasks T S m s)).div
    ((measurable_filterNormalizer r).comp (measurable_extendMasks T S m s))).smul
      (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
  refine ((measurable_maskEntry k r).comp (measurable_extendMasks T S m s)).smul
    (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  have hm_sub_out : Measurable (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
      ∑ r' : Fin m, ∑ j' : Fin p, extendMasks Ms s k r' * a r' j' * relu ⟪X i j',
        asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w r'⟫) := by
    refine Finset.measurable_sum Finset.univ fun r' _ ↦
      Finset.measurable_sum Finset.univ fun j' _ ↦ ?_
    have hm_rel : Measurable (fun Ms : Fin T → Fin S → Fin m → ℝ ↦ relu ⟪X i j',
        asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w r'⟫) :=
      ((continuous_id.max continuous_const).comp
        (Continuous.inner continuous_const continuous_id)).measurable.comp
          ((measurable_pi_apply r').comp
            (measurable_asyncDropFreshTrajectory T η a X y W₀ δ t_w))
    exact (((measurable_maskEntry k r').comp (measurable_extendMasks T S m s)).mul_const _).mul
      hm_rel
  have hm_act : Measurable (fun Ms : Fin T → Fin S → Fin m → ℝ ↦ actInd (X i j)
      (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w r)) := by
    simp only [actInd_def]
    exact Measurable.ite
      (measurableSet_le measurable_const ((Continuous.inner continuous_const
        continuous_id).measurable.comp ((measurable_pi_apply r).comp
          (measurable_asyncDropFreshTrajectory T η a X y W₀ δ t_w))))
      measurable_const measurable_const
  exact (((hm_sub_out.sub_const _).mul_const _).mul hm_act).smul_const (X i j)

/-! ### Part 2: Finite-Horizon and Full-Keep Synchronous Ball Invariance -/

/-- Finite-horizon deterministic $R/2$-ball invariance: whenever
$(T \eta)(2 n \kappa + n C / \sqrt{m}) \le R / 2$, the fresh-mask `AsyncDrop` trajectory remains
inside the $R/2$-ball around $\mathbf{W}_0$ across all steps $s \le t$ with probability $1$. -/
theorem prob_trajBallEvent_eq_one_of_horizon {n S m p d T : ℕ} (ξ : I) {η : ℝ}
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) {y : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ i : Fin n, |y i| ≤ C)
    (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) (δ : ℕ → ℕ) {κ R : ℝ}
    (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hinner : ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2)
    (hhorizon : (T : ℝ) * η * (2 * (n : ℝ) * κ + (n : ℝ) / Real.sqrt m * C) ≤ R / 2)
    {t : ℕ} (ht : t ≤ T) :
    (maskSeqMeasure T S m ξ).real (trajBallEvent T S η a X y W₀ δ R t) = 1 := by
  set μ := maskSeqMeasure T S m ξ
  set B_step : ℝ := 2 * (n : ℝ) * κ + (n : ℝ) / Real.sqrt m * C
  have hB0 : 0 ≤ B_step := by positivity
  have hae_mem : ∀ᵐ Ms ∂μ, Ms ∈ trajBallEvent T S η a X y W₀ δ R t := by
    filter_upwards [ae_isBinaryMask_maskSeqMeasure T S m ξ] with Ms hbin
    have hstep_bd : ∀ u : ℕ, u ≤ T → ∀ r : Fin m,
        ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ u r - W₀ r‖ ≤
          (u : ℝ) * η * B_step := by
      intro u
      induction u using Nat.strong_induction_on with
      | ind u ih =>
        intro huT
        cases u with
        | zero =>
            intro r; simp [asyncDropFreshTrajectory_zero]
        | succ s =>
            intro r
            have hsT : s < T := huT
            have hdel_le : s - min (δ s) s ≤ s := Nat.sub_le s _
            have hs_bd : ∀ r' : Fin m,
                ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r' - W₀ r'‖ ≤ R := by
              intro r'
              have h1 := ih s (Nat.lt_succ_self s) hsT.le r'
              have h2 : (s : ℝ) * η * B_step ≤ (T : ℝ) * η * B_step := by
                have hcast : (s : ℝ) ≤ (T : ℝ) := by exact_mod_cast hsT.le
                gcongr
              linarith only [h1, h2, hhorizon, hR]
            have hdel_bd : ∀ r' : Fin m,
                ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ
                  (s - min (δ s) s) r' - W₀ r'‖ ≤ R := by
              intro r'
              have h1 := ih (s - min (δ s) s) (Nat.lt_succ_of_le hdel_le)
                (hdel_le.trans hsT.le) r'
              have h2 : ((s - min (δ s) s : ℕ) : ℝ) * η * B_step ≤ (T : ℝ) * η * B_step := by
                have hcast : ((s - min (δ s) s : ℕ) : ℝ) ≤ (T : ℝ) := by
                  exact_mod_cast hdel_le.trans hsT.le
                gcongr
              linarith only [h1, h2, hhorizon, hR]
            have hMs_bin : IsBinaryMask (extendMasks Ms s) := by
              rw [extendMasks_of_lt Ms hsT]; exact hbin ⟨s, hsT⟩
            have hg := norm_aggSurrogateGrad_det_le_of_isBinaryMask hMs_bin ha hX hC hy hκ
              hdel_bd hinner r
            rw [asyncDropFreshTrajectory_succ_min, asyncDropStep_def]
            have hsub_eq :
                asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r -
                    η • aggSurrogateGrad (extendMasks Ms s) a X y
                      (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ
                        (s - min (δ s) s)) r - W₀ r =
                  (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r - W₀ r) -
                    η • aggSurrogateGrad (extendMasks Ms s) a X y
                      (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ
                        (s - min (δ s) s)) r := by abel
            rw [hsub_eq]
            have hsm : ‖η • aggSurrogateGrad (extendMasks Ms s) a X y
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ
                  (s - min (δ s) s)) r‖ ≤
                η * (2 * (n : ℝ) * κ + (n : ℝ) / Real.sqrt m * C) := by
              rw [norm_smul, Real.norm_of_nonneg hη]
              exact mul_le_mul_of_nonneg_left hg hη
            have htri := (norm_sub_le
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r - W₀ r)
              (η • aggSurrogateGrad (extendMasks Ms s) a X y
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ
                  (s - min (δ s) s)) r)).trans
              (add_le_add (ih s (Nat.lt_succ_self s) hsT.le r) hsm)
            refine htri.trans_eq ?_
            push_cast
            ring
    rw [mem_trajBallEvent_iff]
    intro s hs r
    have h1 := hstep_bd s (hs.trans ht) r
    have h2 : (s : ℝ) * η * B_step ≤ (T : ℝ) * η * B_step := by
      have hcast : (s : ℝ) ≤ (T : ℝ) := by exact_mod_cast hs.trans ht
      gcongr
    exact h1.trans (h2.trans hhorizon)
  have hmeas := measurableSet_trajBallEvent T S η a X y W₀ δ R t
  have hnull : μ.real (trajBallEvent T S η a X y W₀ δ R t)ᶜ = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.mp hae_mem
  rw [← compl_compl (trajBallEvent T S η a X y W₀ δ R t), probReal_compl_eq_one_sub hmeas.compl,
    hnull, sub_zero]

/-- All-horizon full-keep synchronous ($\xi = 1$, $0 < S$, $\delta = 0$) $R/2$-ball invariance:
under $(6 \sqrt{n / m} / \lambda_0) \|\mathbf{u}_0 - \mathbf{y}\|_2 \le R / 2$, the fresh-mask
`AsyncDrop` trajectory remains inside the $R/2$-ball around $\mathbf{W}_0$ for every horizon $T$
with probability $1$. -/
theorem prob_trajBallEvent_eq_one_of_fullKeep_sync {n S m p d T : ℕ} {η : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hS : 0 < S) {a : Fin m → Fin p → ℝ}
    (ha : IsSecondLayerWeight a) {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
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
    (hfull_ball : (6 * Real.sqrt ((n : ℝ) / m) / lam0) * ‖predVec 1 a X W₀ - y‖ ≤ R / 2)
    {t : ℕ} (ht : t ≤ T) :
    (maskSeqMeasure T S m (1 : I)).real
      (trajBallEvent T S η a X y W₀ (fun _ ↦ 0) R t) = 1 := by
  set μ := maskSeqMeasure T S m (1 : I)
  set M₁ : Fin S → Fin m → ℝ := fun _ _ ↦ 1
  have hM₁_bin : IsBinaryMask M₁ := fun _ _ ↦ Or.inr rfl
  have hlam0_le : lam0 ≤ 1 := lam0_le_one_of_le_eigenvalues₀ hn hX hinf
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnsq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
  have hstep_eta' : 4 * (n : ℝ) ^ 2 * η ≤ lam0 / 18 := by linarith only [hstep_eta]
  have hη_le : η ≤ lam0 / 72 := by
    have h1 : 4 * 1 * η ≤ 4 * (n : ℝ) ^ 2 * η :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnsq1 (by norm_num)) hη
    linarith only [h1, hstep_eta']
  have hq0 : 0 ≤ 1 - η * lam0 / 6 := by
    have hprod : η * lam0 ≤ (1 / 72) * 1 :=
      mul_le_mul (hη_le.trans (by linarith only [hlam0_le])) hlam0_le hlam0.le (by norm_num)
    linarith only [hprod]
  have hball_abs : |η| * (2 * (n : ℝ) * κ + (n : ℝ) / Real.sqrt m * C) ≤ R / 2 := by
    rwa [abs_of_nonneg hη]
  have hstep_ones : ∀ W_curr : Fin m → EuclideanSpace ℝ (Fin d),
      (∀ r : Fin m, ‖W_curr r - W₀ r‖ ≤ R / 2) →
      (∀ r : Fin m, ‖aggSurrogateGrad M₁ a X y W_curr r‖ ≤
        Real.sqrt ((n : ℝ) / m) * ‖predVec 1 a X W_curr - y‖) ∧
      ‖predVec 1 a X (asyncDropStep η M₁ a X y W_curr W_curr) - y‖ ≤
        (1 - η * lam0 / 6) * ‖predVec 1 a X W_curr - y‖ := by
    intro W_curr hWc_half
    have hWc : ∀ r : Fin m, ‖W_curr r - W₀ r‖ ≤ R := fun r ↦
      (hWc_half r).trans (by linarith only [hR])
    have hgrad : ∀ r : Fin m, ‖aggSurrogateGrad M₁ a X y W_curr r‖ ≤
        Real.sqrt ((n : ℝ) / m) * ‖predVec 1 a X W_curr - y‖ := by
      intro r
      have hfc : filterCount M₁ r = S := by simp [filterCount_def, M₁]
      have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
      have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
      have hfi : filterActiveInd M₁ r = 1 := by
        rw [filterActiveInd_def, hfc, min_eq_right hS1]
      have hfn : filterNormalizer M₁ r = S := by
        rw [filterNormalizer_def, hfc, max_eq_left hS1]
      have hmix : ∀ r' : Fin m, mixingCoeff M₁ r r' = 1 := fun r' ↦ by
        rw [mixingCoeff_def, hfi, hfn]
        simp only [M₁, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hS_ne]
      have htp_eq : tildePredVec M₁ a X W_curr r = predVec 1 a X W_curr := by
        ext i
        rw [tildePredVec_apply, tildePred_eq_sum_mixingCoeff, predVec_apply, scaledCnnOutput_eq_sum]
        refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hmix r', one_mul]
      have hbase := norm_aggSurrogateGrad_le_of_isBinaryMask hM₁_bin 1 ha hX y W_curr r
      simpa [hfi, htp_eq] using hbase
    have hWn : ∀ M : Fin S → Fin m → ℝ, IsBinaryMask M →
        ∀ r : Fin m, ‖asyncDropStep η M a X y W_curr W_curr r - W₀ r‖ ≤ R := fun M hM r ↦
      norm_asyncDropStep_sub_le hM ha hX hC hy hκ hWc_half hWc hinner hball_abs r
    have hint_rec := integral_norm_sq_predVec_asyncDropStep_sub_le (S := S) (1 : I) hn hm ha hX y
      hBrow hB hη hlam0 hlam0_le hflip_bd hstep_eta' hWc hWc hWn
      (weightsFrobNorm_le_of_ball hR hWc hfrob0) hinner hrow hflip (hlam W_curr hWc)
    have hae_M : (fun M : Fin S → Fin m → ℝ ↦
          ‖predVec (1 : ℝ) a X (asyncDropStep η M a X y W_curr W_curr) - y‖ ^ 2) =ᵐ[
          stepMaskMeasure S m (1 : I)]
        fun _ ↦ ‖predVec (1 : ℝ) a X (asyncDropStep η M₁ a X y W_curr W_curr) - y‖ ^ 2 := by
      filter_upwards [ae_eq_one_stepMaskMeasure_one S m] with M hM
      rw [hM]
    have hconst_int : ∫ M, ‖predVec (1 : ℝ) a X (asyncDropStep η M a X y W_curr W_curr) - y‖ ^ 2
          ∂(stepMaskMeasure S m (1 : I)) =
        ‖predVec 1 a X (asyncDropStep η M₁ a X y W_curr W_curr) - y‖ ^ 2 := by
      rw [integral_congr_ae hae_M, integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hzero_diff : weightsFrobNorm (fun r ↦ W_curr r - W_curr r) ^ 2 = 0 := by
      simp [weightsFrobNorm_def]
    simp only [Set.Icc.coe_one, activeProb_full_keep S hS, one_mul, stepDropErr_one,
      hzero_diff, mul_zero, add_zero] at hint_rec
    rw [hconst_int] at hint_rec
    have hsq_le : ‖predVec 1 a X (asyncDropStep η M₁ a X y W_curr W_curr) - y‖ ^ 2 ≤
        ((1 - η * lam0 / 6) * ‖predVec 1 a X W_curr - y‖) ^ 2 := by
      have h1 : 1 - η * lam0 / 3 ≤ (1 - η * lam0 / 6) ^ 2 := by
        nlinarith only [sq_nonneg (η * lam0)]
      calc
        ‖predVec 1 a X (asyncDropStep η M₁ a X y W_curr W_curr) - y‖ ^ 2
          ≤ (1 - η * lam0 / 3) * ‖predVec 1 a X W_curr - y‖ ^ 2 := hint_rec
        _ ≤ (1 - η * lam0 / 6) ^ 2 * ‖predVec 1 a X W_curr - y‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = ((1 - η * lam0 / 6) * ‖predVec 1 a X W_curr - y‖) ^ 2 := by ring
    exact ⟨hgrad, le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hq0 (norm_nonneg _)) hsq_le⟩
  have hae_mem : ∀ᵐ Ms ∂μ, Ms ∈ trajBallEvent T S η a X y W₀ (fun _ ↦ 0) R t := by
    filter_upwards [ae_eq_one_maskSeqMeasure_one T S m] with Ms hMs
    have hind : ∀ k ≤ T,
        ‖predVec 1 a X (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms)
            (fun _ ↦ 0) k) - y‖ ≤
          (1 - η * lam0 / 6) ^ k * ‖predVec 1 a X W₀ - y‖ ∧
        (∀ r : Fin m, ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms)
            (fun _ ↦ 0) k r - W₀ r‖ ≤
          η * Real.sqrt ((n : ℝ) / m) * ‖predVec 1 a X W₀ - y‖ *
            ∑ j ∈ Finset.range k, (1 - η * lam0 / 6) ^ j) ∧
        (∀ r : Fin m, ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms)
            (fun _ ↦ 0) k r - W₀ r‖ ≤ R / 2) := by
      intro k
      induction k with
      | zero =>
          intro _
          refine ⟨by simp, fun r ↦ by simp [asyncDropFreshTrajectory_zero], fun r ↦ ?_⟩
          simp only [asyncDropFreshTrajectory_zero, sub_self, norm_zero]
          linarith only [hR]
      | succ k ih =>
          intro hkT
          have hk_le : k ≤ T := Nat.le_of_succ_le hkT
          have hk_lt : k < T := hkT
          obtain ⟨ih_u, ih_wsum, ih_ball⟩ := ih hk_le
          have hst := hstep_ones (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms)
            (fun _ ↦ 0) k) ih_ball
          have hM_eq : extendMasks Ms k = M₁ := by
            rw [extendMasks_of_lt Ms hk_lt]; exact hMs ⟨k, hk_lt⟩
          have hnext_eq : asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) (fun _ ↦ 0)
                (k + 1) =
              asyncDropStep η M₁ a X y
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) (fun _ ↦ 0) k)
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) (fun _ ↦ 0) k) := by
            rw [asyncDropFreshTrajectory_succ _ _ _ _ _ _ _ k (Nat.zero_le k), Nat.sub_zero,
              hM_eq]
          rw [hnext_eq]
          have hu_next : ‖predVec 1 a X (asyncDropStep η M₁ a X y
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) (fun _ ↦ 0) k)
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) (fun _ ↦ 0) k)) - y‖ ≤
              (1 - η * lam0 / 6) ^ (k + 1) * ‖predVec 1 a X W₀ - y‖ := by
            calc
              _ ≤ (1 - η * lam0 / 6) * ‖predVec 1 a X (asyncDropFreshTrajectory η a X y W₀
                    (extendMasks Ms) (fun _ ↦ 0) k) - y‖ := hst.2
              _ ≤ (1 - η * lam0 / 6) * ((1 - η * lam0 / 6) ^ k * ‖predVec 1 a X W₀ - y‖) :=
                  mul_le_mul_of_nonneg_left ih_u hq0
              _ = (1 - η * lam0 / 6) ^ (k + 1) * ‖predVec 1 a X W₀ - y‖ := by
                  rw [pow_succ']; ring
          have hw_sum : ∀ r : Fin m, ‖asyncDropStep η M₁ a X y
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) (fun _ ↦ 0) k)
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) (fun _ ↦ 0) k) r - W₀ r‖ ≤
              η * Real.sqrt ((n : ℝ) / m) * ‖predVec 1 a X W₀ - y‖ *
                ∑ j ∈ Finset.range (k + 1), (1 - η * lam0 / 6) ^ j := by
            intro r
            have hdiff : asyncDropStep η M₁ a X y
                  (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) (fun _ ↦ 0) k)
                  (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) (fun _ ↦ 0) k) r - W₀ r =
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) (fun _ ↦ 0) k r - W₀ r) -
                  η • aggSurrogateGrad M₁ a X y (asyncDropFreshTrajectory η a X y W₀
                    (extendMasks Ms) (fun _ ↦ 0) k) r := by
              rw [asyncDropStep_def]; abel
            have hstep_sm : ‖η • aggSurrogateGrad M₁ a X y (asyncDropFreshTrajectory η a X y W₀
                  (extendMasks Ms) (fun _ ↦ 0) k) r‖ ≤
                η * (Real.sqrt ((n : ℝ) / m) *
                  ((1 - η * lam0 / 6) ^ k * ‖predVec 1 a X W₀ - y‖)) := by
              rw [norm_smul, Real.norm_of_nonneg hη]
              exact mul_le_mul_of_nonneg_left
                ((hst.1 r).trans (mul_le_mul_of_nonneg_left ih_u (Real.sqrt_nonneg _))) hη
            rw [hdiff]
            calc
              ‖(asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) (fun _ ↦ 0) k r - W₀ r) -
                  η • aggSurrogateGrad M₁ a X y (asyncDropFreshTrajectory η a X y W₀
                    (extendMasks Ms) (fun _ ↦ 0) k) r‖
                ≤ ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) (fun _ ↦ 0) k r -
                    W₀ r‖ +
                  ‖η • aggSurrogateGrad M₁ a X y (asyncDropFreshTrajectory η a X y W₀
                    (extendMasks Ms) (fun _ ↦ 0) k) r‖ := norm_sub_le _ _
              _ ≤ η * Real.sqrt ((n : ℝ) / m) * ‖predVec 1 a X W₀ - y‖ *
                    ∑ j ∈ Finset.range k, (1 - η * lam0 / 6) ^ j +
                  η * (Real.sqrt ((n : ℝ) / m) *
                    ((1 - η * lam0 / 6) ^ k * ‖predVec 1 a X W₀ - y‖)) :=
                  add_le_add (ih_wsum r) hstep_sm
              _ = η * Real.sqrt ((n : ℝ) / m) * ‖predVec 1 a X W₀ - y‖ *
                    ∑ j ∈ Finset.range (k + 1), (1 - η * lam0 / 6) ^ j := by
                  rw [Finset.sum_range_succ]; ring
          have hw_ball : ∀ r : Fin m, ‖asyncDropStep η M₁ a X y
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) (fun _ ↦ 0) k)
                (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) (fun _ ↦ 0) k) r - W₀ r‖ ≤
              R / 2 := by
            intro r
            rcases hη.eq_or_lt with rfl | hη_pos
            · have h0 := hw_sum r; simp only [zero_mul] at h0; linarith only [h0, hR]
            · have hα_pos : 0 < η * lam0 / 6 := by positivity
              have hα_le : η * lam0 / 6 ≤ 1 := by linarith only [hq0]
              have hgeom := sum_range_pow_one_sub_le (k + 1) hα_pos hα_le
              have hmul_le : η * Real.sqrt ((n : ℝ) / m) * ‖predVec 1 a X W₀ - y‖ *
                    ∑ j ∈ Finset.range (k + 1), (1 - η * lam0 / 6) ^ j ≤
                  η * Real.sqrt ((n : ℝ) / m) * ‖predVec 1 a X W₀ - y‖ * (1 / (η * lam0 / 6)) :=
                mul_le_mul_of_nonneg_left hgeom (by positivity)
              have heq_coef : η * Real.sqrt ((n : ℝ) / m) * ‖predVec 1 a X W₀ - y‖ *
                    (1 / (η * lam0 / 6)) =
                  (6 * Real.sqrt ((n : ℝ) / m) / lam0) * ‖predVec 1 a X W₀ - y‖ := by
                field_simp [hη_pos.ne', hlam0.ne']
              exact (hw_sum r).trans (hmul_le.trans (heq_coef ▸ hfull_ball))
          exact ⟨hu_next, hw_sum, hw_ball⟩
    rw [mem_trajBallEvent_iff]
    intro s hs r
    exact (hind s (hs.trans ht)).2.2 r
  have hmeas := measurableSet_trajBallEvent T S η a X y W₀ (fun _ ↦ 0) R t
  have hnull : μ.real (trajBallEvent T S η a X y W₀ (fun _ ↦ 0) R t)ᶜ = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.mp hae_mem
  rw [← compl_compl (trajBallEvent T S η a X y W₀ (fun _ ↦ 0) R t),
    probReal_compl_eq_one_sub hmeas.compl, hnull, sub_zero]

end

end Papers.arxiv_2210_16105
