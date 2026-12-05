module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01443.InteractionGoodEvent

import Mathlib.MeasureTheory.Integral.Prod

/-!
# General Convergence Theorem for Over-Parametrized Interaction DNNs

General convergence bound (`interaction_general_convergence`) bounding the expected `L_2`
estimation error of the gradient-descent interaction-model deep neural network estimator in terms
of the intrinsic dimension `dStar` under standard Lean axioms for Kohler and Krzyżak
(`arXiv:2210.01443`, `main.tex`).

## Main declarations

* `interaction_general_convergence`

## Source correspondence

* `main.tex` (`arXiv:2210.01443`), `\label{th1}` (lines 629–684),
  Section 3.3 `\label{se3sub3}` (lines 794–918), `\label{se4sub2}` (lines 1268–2025), and
  `\label{se4sub6}` (lines 2744–2785).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal NNReal

section InteractionConvergence

/-- General convergence rate for the over-parametrized interaction-model deep neural network
regression estimator learned by gradient descent under standard Lean axioms. -/
theorem interaction_general_convergence (d dStar r L : ℕ)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    (hsupp : Bornology.IsBounded
      (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d))).support)
    {c1 c2 c3 c4 c5 c6 tau kappa : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3) (hc4 : 0 < c4) (hc5 : 0 < c5) (hc6 : 0 < c6)
    (htau : 0 < tau) (hkappa : 0 < kappa)
    (hhyper : SatisfiesHyperparamCond c3 c4 c5 c6)
    (hexp : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ Real.exp (c5 * z.2 ^ 2)) P)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m)
    (hm_bdd : ∃ M_m : ℝ, ∀ x ∈ (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _)).support,
      |m x| ≤ M_m)
    (hcond : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ m z.1) =ᵐ[P]
      P[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance])
    {K_n K_tilde : ℕ → ℕ} {L_n : ℕ → ℝ} {t_n : ℕ → ℕ}
    (hK_cap : Tendsto (fun n : ℕ ↦ (K_n n : ℝ) / (n : ℝ) ^ kappa) atTop (𝓝 0))
    (hK_ovp : Tendsto (fun n : ℕ ↦ (K_n n : ℝ) /
      ((K_tilde n : ℝ) * (n : ℝ) ^ ((r : ℝ) * ((dStar : ℝ) + 1) * tau + 1))) atTop atTop)
    (hL_lb : ∀ n : ℕ, 1 ≤ n →
      Real.log n ^ (10 * L + 10) * (K_n n : ℝ) ^ ((3 : ℝ) / 2) ≤ L_n n)
    (ht_eq : ∀ n : ℕ, 1 ≤ n → t_n n = Nat.ceil (c6 * L_n n * Real.log n))
    {w : ∀ n : ℕ, InteractionDNNWeights (K_tilde n) d dStar r L}
    (hw_out : ∀ n, 1 ≤ n → ∀ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin (K_tilde n)),
      |interactionSlice I (w n) (.outer k)| ≤ c1 * Real.log n ^ 2)
    (hw_hid : ∀ n, 1 ≤ n → ∀ (I : {S : Finset (Fin d) // S.card = dStar})
      (l : Fin (L - 1)) (k : Fin (K_tilde n)) (i : Fin r) (j : Fin (r + 1)),
      |interactionSlice I (w n) (.hidden l k i j)| ≤ c1 * Real.log n ^ 2)
    (hw_in : ∀ n, 1 ≤ n → ∀ (I : {S : Finset (Fin d) // S.card = dStar})
      (k : Fin (K_tilde n)) (i : Fin r) (j : Fin (dStar + 1)),
      |interactionSlice I (w n) (.input k i j)| ≤ c2 * Real.log n ^ 2 * (n : ℝ) ^ tau)
    (hw_pert_bdd : ∀ n, 1 ≤ n → ∀ wBar : InteractionDNNWeights (K_tilde n) d dStar r L,
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (k : Fin (K_tilde n)) (i : Fin r) (j : Fin (dStar + 1)),
        |interactionSlice I wBar (.input k i j) -
          interactionSlice I (w n) (.input k i j)| ≤ Real.log n) →
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (l : Fin (L - 1)) (k : Fin (K_tilde n)) (i : Fin r) (j : Fin (r + 1)),
        |interactionSlice I wBar (.hidden l k i j) -
          interactionSlice I (w n) (.hidden l k i j)| ≤ Real.log n) →
      ∀ x ∈ (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _)).support,
        |∑ I : {S : Finset (Fin d) // S.card = dStar}, ∑ k : Fin (K_tilde n),
          interactionSlice I (w n) (.outer k) *
            parallelSubNet Real.sigmoid (interactionSlice I wBar) k (coordSubspaceProj I x)| ≤
          c4 * Real.log n) :
    ∀ eps : ℝ, 0 < eps → ∃ c7 > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (∫ p : InteractionDNNWeights (K_n n) d dStar r L ×
          (Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
        ∫ x : EuclideanSpace ℝ (Fin d),
          (interactionEstimator Real.sigmoid c3 c4 (t_n n) (1 / L_n n)
            (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 x - m x) ^ 2
          ∂(P.map Prod.fst)
        ∂((interactionInitWeightLaw (K := K_n n) (d := d) (dStar := dStar) (r := r) (L := L)
            c1 c2 tau n).prod (Measure.pi fun _ : Fin n ↦ P))) ≤
      c7 * ((n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ) +
        (∑ I : {S : Finset (Fin d) // S.card = dStar},
          ∑ k : Fin (K_tilde n), (interactionSlice I (w n) (.outer k)) ^ 2) +
        sSup {val : ℝ | ∃ wBar : InteractionDNNWeights (K_tilde n) d dStar r L,
          (∀ (I : {S : Finset (Fin d) // S.card = dStar})
            (k : Fin (K_tilde n)) (i : Fin r) (j : Fin (dStar + 1)),
            |interactionSlice I wBar (.input k i j) -
              interactionSlice I (w n) (.input k i j)| ≤ Real.log n) ∧
          (∀ (I : {S : Finset (Fin d) // S.card = dStar})
            (l : Fin (L - 1)) (k : Fin (K_tilde n)) (i : Fin r) (j : Fin (r + 1)),
            |interactionSlice I wBar (.hidden l k i j) -
              interactionSlice I (w n) (.hidden l k i j)| ≤ Real.log n) ∧
          val = ∫ x : EuclideanSpace ℝ (Fin d),
            ((∑ I : {S : Finset (Fin d) // S.card = dStar}, ∑ k : Fin (K_tilde n),
              interactionSlice I (w n) (.outer k) *
                parallelSubNet Real.sigmoid (interactionSlice I wBar) k
                  (coordSubspaceProj I x)) - m x) ^ 2 ∂(P.map Prod.fst)}) := by
  intro eps heps
  obtain ⟨M_m, hM_m⟩ := hm_bdd
  let M_m' : ℝ := max M_m 0
  have hMm'_nn : 0 ≤ M_m' := le_max_right _ _
  have hm_c_bdd : ∀ x, |clampedRegFn P m x| ≤ M_m' := abs_clampedRegFn_le P hM_m
  have hm_c_meas : Measurable (clampedRegFn P m) := measurable_clampedRegFn P hm_meas
  have hm_c_cond := clampedRegFn_ae_condExp P hcond
  obtain ⟨α_X, hα_ge1, hsupp_box⟩ := exists_boxBound_of_isBounded_support hsupp
  have hsupp_P : ∀ᵐ z ∂P, ∀ j : Fin d, |z.1 j| ≤ α_X := by
    have hae : ∀ᵐ z ∂P, z.1 ∈ (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _)).support :=
      ae_of_ae_map measurable_fst.aemeasurable Measure.support_mem_ae
    filter_upwards [hae] with z hz j
    exact hsupp_box _ hz j
  let k_cov : ℕ := max (max dStar 1) (Nat.ceil (4 * (dStar : ℝ) * (kappa + 1) / eps))
  have hk_cov_ge1 : 1 ≤ k_cov := le_trans (le_max_right _ _) (le_max_left _ _)
  have hdk_cov : dStar ≤ k_cov := le_trans (le_max_left _ _) (le_max_left _ _)
  have hdk_eps : (dStar : ℝ) * (kappa + 1) / (k_cov : ℝ) ≤ eps / 4 := by
    by_cases hd0 : dStar = 0
    · subst hd0; simp only [CharP.cast_eq_zero, zero_mul, zero_div]; positivity
    · have hk_pos : (0 : ℝ) < (k_cov : ℝ) := Nat.cast_pos.mpr hk_cov_ge1
      have hceil : 4 * (dStar : ℝ) * (kappa + 1) / eps ≤ (k_cov : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right (max dStar 1) _))
      have h1 : 4 * (dStar : ℝ) * (kappa + 1) ≤ eps * (k_cov : ℝ) :=
        ((div_le_iff₀ heps).mp hceil).trans_eq (mul_comm _ _)
      exact (div_le_iff₀ hk_pos).mpr (by linarith only [h1])
  have hsig_bdd : ∀ q ≤ k_cov, ∃ M : ℝ, ∀ t : ℝ, |iteratedDeriv q Real.sigmoid t| ≤ M :=
    fun q _ ↦ ⟨_, fun t ↦ (exists_abs_iteratedDeriv_sigmoid_le q).choose_spec.2 t⟩
  obtain ⟨c54, hc54, c55, hc55, c56, hc56, hcov_bound⟩ :=
    empLpCoveringNumber_div_beta_interactionDNN_one_le d dStar r L k_cov hk_cov_ge1
      (contDiff_sigmoid_all k_cov) hsig_bdd
  have hcov_rpow := covering_rpow_bound_le dStar L k_cov hk_cov_ge1 hdk_cov hc54 hc55 hc56
    hc1 hc2 hc4 htau.le hkappa hα_ge1 heps (M_m := M_m') hdk_eps
  have hc45 : 1 ≤ c4 * c5 := (satisfiesHyperparamCond_iff.mp hhyper).2.1
  have hc36 : 1 ≤ 2 * c3 * c6 := (satisfiesHyperparamCond_iff.mp hhyper).1
  have hstep3 := interaction_good_compl_prob_le_div_n d dStar r L P hc1 hc2 hc4 hc5 hc45 htau
    hexp hK_cap hK_ovp hw_hid hw_in
  have hK_ovp_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ K_n n := by
    filter_upwards [hK_ovp.eventually_ge_atTop 1] with n hn
    by_contra! hKn0
    have h0 : K_n n = 0 := by omega
    rw [h0] at hn
    simp only [Nat.cast_zero, zero_div] at hn
    norm_num at hn
  have hcap_le : ∀ᶠ n : ℕ in atTop, (K_n n : ℝ) ≤ (n : ℝ) ^ kappa := by
    filter_upwards [hK_cap.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1]
      with n hn hn1
    exact ((div_lt_one (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) kappa)).mp hn).le
  have hL_ge_c3 : ∀ᶠ n : ℕ in atTop, 2 * c3 ≤ L_n n := by
    have hlog_ge : ∀ᶠ n : ℕ in atTop, max 1 (2 * c3) ≤ Real.log n :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    filter_upwards [hlog_ge, hK_ovp_ge1, eventually_ge_atTop 2] with n hn_log hKn hn2
    have h1 : 1 ≤ Real.log n := (le_max_left _ _).trans hn_log
    have hc3_log : 2 * c3 ≤ Real.log n := (le_max_right _ _).trans hn_log
    have hK1 : (1 : ℝ) ≤ (K_n n : ℝ) := Nat.one_le_cast.mpr hKn
    have hpow_ge : Real.log n ≤ Real.log n ^ (10 * L + 10) := le_self_pow₀ h1 (by omega)
    calc 2 * c3 ≤ Real.log n := hc3_log
      _ ≤ Real.log n ^ (10 * L + 10) := hpow_ge
      _ ≤ Real.log n ^ (10 * L + 10) * (K_n n : ℝ) ^ ((3 : ℝ) / 2) :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hK1 (by norm_num))
      _ ≤ L_n n := hL_lb n (by omega)
  have hpl_ev := eventually_pl_contraction_le_inv hc3 hc6 hc36 hL_ge_c3 ht_eq
  have htraj_ev := gdIter_good_event_bounds_interaction d dStar r L (c2 := c2) hc1 hc3 hc4 hc6
    htau.le hhyper hα_ge1 hK_ovp_ge1 hL_lb ht_eq
  have htrunc_ev := integral_truncBeta_sub_error_le_div_n P hc4 hc5 hexp hm_c_meas
    ⟨M_m', hm_c_bdd⟩ hm_c_cond
  have hMm_log : ∀ᶠ n : ℕ in atTop, M_m' ≤ c4 * Real.log n := by
    have h1 : ∀ᶠ n : ℕ in atTop, M_m' / c4 ≤ Real.log n :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    filter_upwards [h1] with n hn
    exact (div_le_iff₀' hc4).mp hn
  let f : ℕ → ℝ := fun n ↦
    ∫ p : InteractionDNNWeights (K_n n) d dStar r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
      ∫ x : EuclideanSpace ℝ (Fin d),
        (interactionEstimator Real.sigmoid c3 c4 (t_n n) (1 / L_n n)
          (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 x - m x) ^ 2
        ∂(P.map Prod.fst)
      ∂((interactionInitWeightLaw (K := K_n n) (d := d) (dStar := dStar) (r := r) (L := L)
          c1 c2 tau n).prod (Measure.pi fun _ : Fin n ↦ P))
  let rhs : ℕ → ℝ := fun n ↦
    (n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ) +
      (∑ I : {S : Finset (Fin d) // S.card = dStar},
        ∑ k : Fin (K_tilde n), (interactionSlice I (w n) (.outer k)) ^ 2) +
      sSup {val : ℝ | ∃ wBar : InteractionDNNWeights (K_tilde n) d dStar r L,
        (∀ (I : {S : Finset (Fin d) // S.card = dStar})
          (k : Fin (K_tilde n)) (i : Fin r) (j : Fin (dStar + 1)),
          |interactionSlice I wBar (.input k i j) -
            interactionSlice I (w n) (.input k i j)| ≤ Real.log n) ∧
        (∀ (I : {S : Finset (Fin d) // S.card = dStar})
          (l : Fin (L - 1)) (k : Fin (K_tilde n)) (i : Fin r) (j : Fin (r + 1)),
          |interactionSlice I wBar (.hidden l k i j) -
            interactionSlice I (w n) (.hidden l k i j)| ≤ Real.log n) ∧
        val = ∫ x : EuclideanSpace ℝ (Fin d),
          ((∑ I : {S : Finset (Fin d) // S.card = dStar}, ∑ k : Fin (K_tilde n),
            interactionSlice I (w n) (.outer k) *
              parallelSubNet Real.sigmoid (interactionSlice I wBar) k
                (coordSubspaceProj I x)) - m x) ^ 2 ∂(P.map Prod.fst)}
  let C_asym : ℝ := max 19 (2 * c3)
  have hf_ev : ∀ᶠ n : ℕ in atTop, f n ≤ C_asym * rhs n := by
    filter_upwards [hcov_rpow, hstep3, hcap_le, hL_ge_c3, hpl_ev, htraj_ev, htrunc_ev,
      hMm_log, eventually_ge_atTop 2]
      with n hcov_n hbad_n hcap_n hL_c3_n hpl_n htraj_n htrunc_n hMm_n hn2
    have hn1 : 1 ≤ n := by omega
    obtain ⟨hu₀, hMcov_nn, hβ_ge1, hAn_ge1, hBn_ge1, hCn_ge1, hcov_M, hMcov_exp,
      hc4_u₀, hbad_div, hc4_div⟩ := hcov_n
    obtain ⟨hL_pos_n, _, ht1, htraj_all⟩ := htraj_n
    let β : ℝ := c4 * Real.log n
    let μW := interactionInitWeightLaw (K := K_n n) (d := d) (dStar := dStar) (r := r) (L := L)
      c1 c2 tau n
    let μn := Measure.pi fun _ : Fin n ↦ P
    let P_X := P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d))
    have hP_X : IsProbabilityMeasure P_X :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
    let Good := goodInteractionW0 (K_n := K_n n) c1 c2 tau n (w n) ×ˢ goodSampleZ P β n
    have hGood_meas : MeasurableSet Good :=
      (measurableSet_goodInteractionW0 (K_n := K_n n) c1 c2 tau n (w n)).prod
        (measurableSet_goodSampleZ P β n)
    let g_p (p : InteractionDNNWeights (K_n n) d dStar r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) : EuclideanSpace ℝ (Fin d) → ℝ :=
      interactionEstimator Real.sigmoid c3 c4 (t_n n) (1 / L_n n) (fun i ↦ (p.2 i).1)
        (fun i ↦ (p.2 i).2) p.1
    let T_good (p : InteractionDNNWeights (K_n n) d dStar r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
      Good.indicator (fun p ↦ ∫ x : EuclideanSpace ℝ (Fin d),
        (g_p p x - clampedRegFn P m x) ^ 2 ∂P_X) p
    let T_bad (p : InteractionDNNWeights (K_n n) d dStar r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
      Goodᶜ.indicator (fun p ↦ ∫ x : EuclideanSpace ℝ (Fin d),
        (g_p p x - clampedRegFn P m x) ^ 2 ∂P_X) p
    have hT_good_int : Integrable T_good (μW.prod μn) :=
      (integrable_interactionEstimator_l2_error (contDiff_sigmoid_all 1) c3 c4 (t_n n)
        (1 / L_n n) P μW hm_c_meas ⟨M_m', hm_c_bdd⟩).indicator hGood_meas
    have hT_bad_int : Integrable T_bad (μW.prod μn) :=
      (integrable_interactionEstimator_l2_error (contDiff_sigmoid_all 1) c3 c4 (t_n n)
        (1 / L_n n) P μW hm_c_meas ⟨M_m', hm_c_bdd⟩).indicator hGood_meas.compl
    have hf_split : f n = ∫ p, T_good p ∂(μW.prod μn) + ∫ p, T_bad p ∂(μW.prod μn) := by
      have heq_fn : f n = ∫ p, (T_good p + T_bad p) ∂(μW.prod μn) := by
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        have him : ∫ x, (g_p p x - m x) ^ 2 ∂P_X =
            ∫ x, (g_p p x - clampedRegFn P m x) ^ 2 ∂P_X :=
          integral_congr_ae ((clampedRegFn_ae_eq P m).mono fun x hx ↦ by dsimp only; rw [hx])
        dsimp only [T_good, T_bad]
        change ∫ x, (g_p p x - m x) ^ 2 ∂P_X = _
        rw [him]; by_cases hp : p ∈ Good <;> simp [hp]
      rw [heq_fn, integral_add hT_good_int hT_bad_int]
    have hStep3_le : ∫ p, T_bad p ∂(μW.prod μn) ≤
        (n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ) := by
      let B_bd : ℝ := (β + M_m') ^ 2
      have hpt : ∀ p, T_bad p ≤ Goodᶜ.indicator (fun _ ↦ B_bd) p := fun p ↦ by
        dsimp [T_bad]
        by_cases hp : p ∈ Goodᶜ
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
          refine (integral_mono_ae ?_ (integrable_const B_bd) (ae_of_all P_X fun x ↦ ?_)).trans_eq
            (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul])
          · exact Integrable.of_bound
              (((measurable_interactionEstimator_x continuous_sigmoid c3 c4 (t_n n) (1 / L_n n)
                (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1).sub hm_c_meas).pow_const 2
                |>.aestronglyMeasurable) B_bd (ae_of_all P_X fun x ↦ by
                  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
                  have h1 := abs_interactionEstimator_le Real.sigmoid (c3 := c3) hc4.le hn1
                    (t_n n) (1 / L_n n) (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 x
                  have h2 := hm_c_bdd x
                  have hd : |g_p p x - clampedRegFn P m x| ≤ β + M_m' :=
                    (abs_sub _ _).trans (add_le_add h1 h2)
                  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hd)
          · rw [← sq_abs]
            have h1 := abs_interactionEstimator_le Real.sigmoid (c3 := c3) hc4.le hn1 (t_n n)
              (1 / L_n n) (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 x
            have h2 := hm_c_bdd x
            exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
              ((abs_sub _ _).trans (add_le_add h1 h2))
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
      have hconst_int : Integrable (fun p ↦ Goodᶜ.indicator (fun _ ↦ B_bd) p) (μW.prod μn) :=
        (integrable_const B_bd).indicator hGood_meas.compl
      calc ∫ p, T_bad p ∂(μW.prod μn)
          ≤ ∫ p, Goodᶜ.indicator (fun _ ↦ B_bd) p ∂(μW.prod μn) :=
            integral_mono hT_bad_int hconst_int hpt
        _ = (μW.prod μn).real Goodᶜ * B_bd := by
            rw [integral_indicator hGood_meas.compl, setIntegral_const, smul_eq_mul,
              Measure.real_def]
        _ ≤ (3 / (n : ℝ)) * (β + M_m') ^ 2 :=
            mul_le_mul_of_nonneg_right hbad_n (sq_nonneg _)
        _ = 3 * (c4 * Real.log n + |M_m'|) ^ 2 / (n : ℝ) := by
            dsimp [β]; rw [abs_of_nonneg hMm'_nn]; ring
        _ ≤ (n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ) := hbad_div
    let u₀ : ℝ := (n : ℝ) ^ (tau * (dStar : ℝ) + eps / 2) / (n : ℝ)
    let M_cov : ℝ :=
      (80 * max c54 1 * (n : ℝ)) ^ ((n : ℝ) ^ (tau * (dStar : ℝ) + 3 * eps / 8))
    have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ_ge1
    have hu₀_div : 0 < u₀ / 80 := div_pos hu₀ (by norm_num)
    have hcov_fin_wrap : ∀ x_pts : Fin (2 * n) → EuclideanSpace ℝ (Fin d),
        (∀ (i : Fin (2 * n)) (j : Fin d), |x_pts i j| ≤ α_X) →
        empLpCoveringNumber 1 (u₀ / 80)
          ((fun f y ↦ f y / β) ''
            (truncBetaFun β '' interactionDNNClass Real.sigmoid (K_n n) d dStar r L
              ((c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau)
              ((c1 + 1) * Real.log n ^ 2)
              (max 1 ((c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa)))) x_pts ≠ ⊤ :=
      fun x_pts hx ↦ (hcov_bound hα_ge1 hβ_pos hAn_ge1 hBn_ge1 hCn_ge1 hu₀_div x_pts hx).1
    have hcov_le_wrap : ∀ x_pts : Fin (2 * n) → EuclideanSpace ℝ (Fin d),
        (∀ (i : Fin (2 * n)) (j : Fin d), |x_pts i j| ≤ α_X) →
        ((empLpCoveringNumber 1 (u₀ / 80)
          ((fun f y ↦ f y / β) ''
            (truncBetaFun β '' interactionDNNClass Real.sigmoid (K_n n) d dStar r L
              ((c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau)
              ((c1 + 1) * Real.log n ^ 2)
              (max 1 ((c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa)))) x_pts).toNat : ℝ) ≤
          M_cov :=
      fun x_pts hx ↦ (hcov_bound hα_ge1 hβ_pos hAn_ge1 hBn_ge1 hCn_ge1 hu₀_div x_pts hx).2.trans
        hcov_M
    have h_good_bd := th3_good_event_integral_le hn1 P hc3 hc4 htau hα_ge1 heps hsupp_P hsupp_box
      hu₀ hMcov_nn hβ_ge1 hcap_n hBn_ge1 hMcov_exp hc4_u₀ hc4_div hL_pos_n hL_c3_n ht1 hpl_n
      hm_meas hM_m hMm_n (hw_out n hn1) (hw_pert_bdd n hn1) htrunc_n hcov_fin_wrap
      hcov_le_wrap htraj_all
    let approxSup := sSup {val : ℝ | ∃ wBar : InteractionDNNWeights (K_tilde n) d dStar r L,
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (k : Fin (K_tilde n)) (i : Fin r) (j : Fin (dStar + 1)),
        |interactionSlice I wBar (.input k i j) -
          interactionSlice I (w n) (.input k i j)| ≤ Real.log n) ∧
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (l : Fin (L - 1)) (k : Fin (K_tilde n)) (i : Fin r) (j : Fin (r + 1)),
        |interactionSlice I wBar (.hidden l k i j) -
          interactionSlice I (w n) (.hidden l k i j)| ≤ Real.log n) ∧
      val = ∫ x : EuclideanSpace ℝ (Fin d),
        ((∑ I : {S : Finset (Fin d) // S.card = dStar}, ∑ k : Fin (K_tilde n),
          interactionSlice I (w n) (.outer k) *
            parallelSubNet Real.sigmoid (interactionSlice I wBar) k
              (coordSubspaceProj I x)) - m x) ^ 2 ∂P_X}
    have h_tot_bd : f n ≤ 18 * ((n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ)) +
        2 * c3 * (∑ I : {S : Finset (Fin d) // S.card = dStar},
          ∑ k : Fin (K_tilde n), (interactionSlice I (w n) (.outer k)) ^ 2) + 4 * approxSup := by
      linarith only [hf_split, h_good_bd, hStep3_le]
    have hRHS1 : 0 ≤ (n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ) := by positivity
    have hRHS2 : 0 ≤ ∑ I : {S : Finset (Fin d) // S.card = dStar},
        ∑ k : Fin (K_tilde n), (interactionSlice I (w n) (.outer k)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hRHS3 : 0 ≤ approxSup :=
      (interaction_approxSupErr_nonneg_and_ge n hn1 P hm_meas ⟨M_m, hM_m⟩ (w n)).1
    have hC1 : 18 ≤ C_asym := le_trans (by norm_num) (le_max_left 19 (2 * c3))
    have hC2 : 2 * c3 ≤ C_asym := le_max_right 19 (2 * c3)
    have hC3 : 4 ≤ C_asym := le_trans (by norm_num) (le_max_left 19 (2 * c3))
    calc f n ≤ C_asym * ((n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ)) +
          C_asym * (∑ I : {S : Finset (Fin d) // S.card = dStar},
            ∑ k : Fin (K_tilde n), (interactionSlice I (w n) (.outer k)) ^ 2) +
          C_asym * approxSup := by
          refine h_tot_bd.trans (add_le_add (add_le_add ?_ ?_) ?_)
          · exact mul_le_mul_of_nonneg_right hC1 hRHS1
          · exact mul_le_mul_of_nonneg_right hC2 hRHS2
          · exact mul_le_mul_of_nonneg_right hC3 hRHS3
      _ = C_asym * rhs n := by
          change _ = C_asym * ((n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ) +
            (∑ I : {S : Finset (Fin d) // S.card = dStar},
              ∑ k : Fin (K_tilde n), (interactionSlice I (w n) (.outer k)) ^ 2) + approxSup)
          ring
  have hrhs_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ rhs n := fun n hn ↦ by
    have h1 : 0 ≤ (n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ) := by positivity
    have h2 : 0 ≤ ∑ I : {S : Finset (Fin d) // S.card = dStar},
        ∑ k : Fin (K_tilde n), (interactionSlice I (w n) (.outer k)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3 := (interaction_approxSupErr_nonneg_and_ge n hn P hm_meas ⟨M_m, hM_m⟩ (w n)).1
    exact add_nonneg (add_nonneg h1 h2) h3
  have hfin : ∀ N₀ : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → n < N₀ → f n ≤ M * rhs n := by
    intro N₀
    have hlogM_nn : 0 ≤ Real.log (max N₀ 1) :=
      Real.log_nonneg (by exact_mod_cast le_max_right N₀ 1)
    have hB_nn : 0 ≤ c4 * Real.log (max N₀ 1) + M_m' := by positivity
    let B_fin : ℝ := (c4 * Real.log (max N₀ 1) + M_m') ^ 2
    refine ⟨(max N₀ 1 : ℝ) * B_fin, by positivity, fun n hn hnN ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h_f_le : f n ≤ B_fin := by
      let μW := interactionInitWeightLaw (K := K_n n) (d := d) (dStar := dStar) (r := r) (L := L)
        c1 c2 tau n
      let μn := Measure.pi fun _ : Fin n ↦ P
      let P_X := P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d))
      have hP_X : IsProbabilityMeasure P_X :=
        (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
      have hlog_le : Real.log n ≤ Real.log (max N₀ 1) :=
        Real.log_le_log hn_pos (by exact_mod_cast le_trans hnN.le (le_max_left _ _))
      have hβ_le : c4 * Real.log n ≤ c4 * Real.log (max N₀ 1) :=
        mul_le_mul_of_nonneg_left hlog_le hc4.le
      refine (integral_mono_ae (integrable_interactionEstimator_l2_error_support P μW (t_n n)
        (1 / L_n n) hm_meas ⟨M_m, hM_m⟩) (integrable_const B_fin)
        (ae_of_all _ fun p ↦ ?_)).trans_eq
        (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul])
      refine (integral_mono_ae ?_ (integrable_const B_fin) ?_).trans_eq
        (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul])
      · refine Integrable.of_bound
          (((measurable_interactionEstimator_x continuous_sigmoid c3 c4 (t_n n) (1 / L_n n)
            (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1).sub hm_meas).pow_const 2
            |>.aestronglyMeasurable) B_fin ?_
        filter_upwards [Measure.support_mem_ae (μ := P_X)] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        have h1 := (abs_interactionEstimator_le Real.sigmoid (c3 := c3) hc4.le hn (t_n n)
          (1 / L_n n) (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 x).trans hβ_le
        have h2 := (hM_m x hx).trans (le_max_left M_m 0)
        exact (sq_le_sq₀ (abs_nonneg _) hB_nn).mpr ((abs_sub _ _).trans (add_le_add h1 h2))
      · filter_upwards [Measure.support_mem_ae (μ := P_X)] with x hx
        rw [← sq_abs]
        have h1 := (abs_interactionEstimator_le Real.sigmoid (c3 := c3) hc4.le hn (t_n n)
          (1 / L_n n) (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 x).trans hβ_le
        have h2 := (hM_m x hx).trans (le_max_left M_m 0)
        exact (sq_le_sq₀ (abs_nonneg _) hB_nn).mpr ((abs_sub _ _).trans (add_le_add h1 h2))
    have h_rhs_ge : 1 / (max N₀ 1 : ℝ) ≤ rhs n := by
      have h1 : 1 / (n : ℝ) ≤ (n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ) :=
        div_le_div_of_nonneg_right (Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by positivity))
          hn_pos.le
      have h2 : 1 / (max N₀ 1 : ℝ) ≤ 1 / (n : ℝ) :=
        one_div_le_one_div_of_le hn_pos (by exact_mod_cast le_trans hnN.le (le_max_left _ _))
      have h3 : 0 ≤ ∑ I : {S : Finset (Fin d) // S.card = dStar},
          ∑ k : Fin (K_tilde n), (interactionSlice I (w n) (.outer k)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h4 := (interaction_approxSupErr_nonneg_and_ge n hn P hm_meas ⟨M_m, hM_m⟩ (w n)).1
      exact le_trans (h2.trans h1) (le_add_of_le_of_nonneg
        (le_add_of_le_of_nonneg le_rfl h3) h4)
    calc f n ≤ B_fin := h_f_le
      _ = ((max N₀ 1 : ℝ) * B_fin) * (1 / (max N₀ 1 : ℝ)) := by
          have hne : (max N₀ 1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : max N₀ 1 ≠ 0)
          field_simp [hne]
      _ ≤ ((max N₀ 1 : ℝ) * B_fin) * rhs n := mul_le_mul_of_nonneg_left h_rhs_ge (by positivity)
  exact boost_eventually_to_all_pos (by positivity : 0 < C_asym) hf_ev hrhs_nn hfin

end InteractionConvergence

end Papers.arxiv_2210_01443

end
