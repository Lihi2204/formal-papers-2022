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

public import Papers.arxiv_2210_01443.InteractionStep5

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Good-Event Risk Decomposition for Interaction DNNs (`th3_good_event_integral_le`)

Combines Steps 1, 2, 4, and 5 across `T_good = T1 + T2 + T3 + T4` on
`goodInteractionW0 ×ˢ goodSampleZ` to bound the good-event integral in the interaction-model
general convergence theorem under standard Lean axioms for Kohler and Krzyżak (`arXiv:2210.01443`,
`main.tex`).

## Main declarations

* `th3_good_event_integral_le`

## Source correspondence

* `main.tex` (`arXiv:2210.01443`), `\label{se4sub2}` Steps 1–5
  (lines 1268–2025) and `\label{se4sub6}` (lines 2744–2785).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal NNReal

section InteractionGoodEvent

/-- Good-event integral decomposition `T_good ≤ T1 + T2 + T3 + T4` combining Steps 1, 2, 4, and 5
for a fixed sample size `n ≥ 1` in the interaction-model DNN convergence proof. -/
theorem th3_good_event_integral_le {d dStar r L K_n K_tilde n : ℕ} (hn1 : 1 ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {c1 c2 c3 c4 tau kappa α_X u₀ M_cov L_n eps M_m : ℝ} {t_n : ℕ}
    (hc3 : 0 < c3) (hc4 : 0 < c4) (htau : 0 < tau) (hα_ge1 : 1 ≤ α_X) (heps : 0 < eps)
    (hsupp_P : ∀ᵐ z ∂P, ∀ j : Fin d, |z.1 j| ≤ α_X)
    (hsupp_box : ∀ x ∈ (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _)).support,
      ∀ j : Fin d, |x j| ≤ α_X)
    (hu₀ : 0 < u₀) (hMcov_nn : 0 ≤ M_cov) (hβ_ge1 : 1 ≤ c4 * Real.log n)
    (hcap_n : (K_n : ℝ) ≤ (n : ℝ) ^ kappa)
    (hBn_ge1 : 1 ≤ (c1 + 1) * Real.log n ^ 2)
    (hMcov_exp : (14 * 5136 / (n : ℝ)) * M_cov * Real.exp (-(n : ℝ) * u₀ / 5136) ≤ 1 / (n : ℝ))
    (hc4_u₀ : (c4 * Real.log n) ^ 2 * (u₀ + 1 / (n : ℝ)) ≤
      2 * ((n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ)))
    (hc4_div : (c4 * Real.log n) ^ 2 * (1 / (n : ℝ)) ≤
      (n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ))
    (hL_pos_n : 0 < L_n) (hL_c3_n : 2 * c3 ≤ L_n) (ht1 : 1 ≤ t_n)
    (hpl_n : (1 - 2 * c3 / L_n) ^ t_n ≤ 1 / (n : ℝ))
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m)
    (hM_m : ∀ x ∈ (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _)).support, |m x| ≤ M_m)
    (hMm_n : max M_m 0 ≤ c4 * Real.log n)
    {w_tgt : InteractionDNNWeights K_tilde d dStar r L}
    (hw_out : ∀ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K_tilde),
      |interactionSlice I w_tgt (.outer k)| ≤ c1 * Real.log n ^ 2)
    (hw_pert_bdd : ∀ wBar : InteractionDNNWeights K_tilde d dStar r L,
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (k : Fin K_tilde) (i : Fin r) (j : Fin (dStar + 1)),
        |interactionSlice I wBar (.input k i j) -
          interactionSlice I w_tgt (.input k i j)| ≤ Real.log n) →
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (l : Fin (L - 1)) (k : Fin K_tilde) (i : Fin r) (j : Fin (r + 1)),
        |interactionSlice I wBar (.hidden l k i j) -
          interactionSlice I w_tgt (.hidden l k i j)| ≤ Real.log n) →
      ∀ x ∈ (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _)).support,
        |∑ I : {S : Finset (Fin d) // S.card = dStar}, ∑ k : Fin K_tilde,
          interactionSlice I w_tgt (.outer k) *
            parallelSubNet Real.sigmoid (interactionSlice I wBar) k (coordSubspaceProj I x)| ≤
          c4 * Real.log n)
    (htrunc_n : 4 * (c4 * Real.log n) * ∫ z : EuclideanSpace ℝ (Fin d) × ℝ,
      |clampedRegFn P m z.1 - truncRegFn P (c4 * Real.log n) z.1| ∂P ≤ 1 / (n : ℝ))
    (hcov_fin_wrap : ∀ x_pts : Fin (2 * n) → EuclideanSpace ℝ (Fin d),
      (∀ (i : Fin (2 * n)) (j : Fin d), |x_pts i j| ≤ α_X) →
      empLpCoveringNumber 1 (u₀ / 80)
        ((fun f y ↦ f y / (c4 * Real.log n)) ''
          (truncBetaFun (c4 * Real.log n) '' interactionDNNClass Real.sigmoid K_n d dStar r L
            ((c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau)
            ((c1 + 1) * Real.log n ^ 2)
            (max 1 ((c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa)))) x_pts ≠ ⊤)
    (hcov_le_wrap : ∀ x_pts : Fin (2 * n) → EuclideanSpace ℝ (Fin d),
      (∀ (i : Fin (2 * n)) (j : Fin d), |x_pts i j| ≤ α_X) →
      ((empLpCoveringNumber 1 (u₀ / 80)
        ((fun f y ↦ f y / (c4 * Real.log n)) ''
          (truncBetaFun (c4 * Real.log n) '' interactionDNNClass Real.sigmoid K_n d dStar r L
            ((c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau)
            ((c1 + 1) * Real.log n ^ 2)
            (max 1 ((c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa)))) x_pts).toNat : ℝ) ≤ M_cov)
    (htraj_all : ∀ (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
      (w0 : InteractionDNNWeights K_n d dStar r L),
      (∀ i j, |X i j| ≤ α_X) →
      (∀ I k, interactionSlice I w0 (.outer k) = 0) →
      (∀ I l k i j, |interactionSlice I w0 (.hidden l k i j)| ≤ c1 * Real.log n ^ 2) →
      (∀ I k i j,
        |interactionSlice I w0 (.input k i j)| ≤ c2 * Real.log n ^ 2 * (n : ℝ) ^ tau) →
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i) ^ 2 ≤ c4 * Real.log n →
      let F := interactionRegEmpRisk Real.sigmoid c3 X Y
      let w : ℕ → InteractionDNNWeights K_n d dStar r L := gdIter F (1 / L_n) w0
      (∀ k ≤ t_n, ‖w k - w0‖ ≤ 0.72 * Real.log n) ∧
      (∀ k ≤ t_n,
        (∀ I (j : Fin K_n), |interactionSlice I (w k) (.outer j)| ≤ (c1 + 1) * Real.log n ^ 2) ∧
        (∀ I (l : Fin (L - 1)) (j : Fin K_n) (i : Fin r) (t : Fin (r + 1)),
          |interactionSlice I (w k) (.hidden l j i t)| ≤ (c1 + 1) * Real.log n ^ 2) ∧
        (∀ I (j : Fin K_n) (i : Fin r) (t : Fin (dStar + 1)),
          |interactionSlice I (w k) (.input j i t)| ≤
            (c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau)) ∧
      (∀ s < t_n, F (w (s + 1)) ≤ F (w s) - (1 / (2 * L_n)) * ‖gradient F (w s)‖ ^ 2)) :
    let β := c4 * Real.log n
    let μW := interactionInitWeightLaw (K := K_n) (d := d) (dStar := dStar) (r := r) (L := L)
      c1 c2 tau n
    let μn := Measure.pi fun _ : Fin n ↦ P
    let Good := goodInteractionW0 c1 c2 tau n w_tgt ×ˢ goodSampleZ P β n
    let P_X := P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d))
    let approxSup := sSup {val : ℝ | ∃ wBar : InteractionDNNWeights K_tilde d dStar r L,
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (k : Fin K_tilde) (i : Fin r) (j : Fin (dStar + 1)),
        |interactionSlice I wBar (.input k i j) -
          interactionSlice I w_tgt (.input k i j)| ≤ Real.log n) ∧
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (l : Fin (L - 1)) (k : Fin K_tilde) (i : Fin r) (j : Fin (r + 1)),
        |interactionSlice I wBar (.hidden l k i j) -
          interactionSlice I w_tgt (.hidden l k i j)| ≤ Real.log n) ∧
      val = ∫ x : EuclideanSpace ℝ (Fin d),
        ((∑ I : {S : Finset (Fin d) // S.card = dStar}, ∑ k : Fin K_tilde,
          interactionSlice I w_tgt (.outer k) *
            parallelSubNet Real.sigmoid (interactionSlice I wBar) k (coordSubspaceProj I x)) -
          m x) ^ 2 ∂P_X}
    ∫ p : InteractionDNNWeights K_n d dStar r L × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
      Good.indicator (fun p ↦ ∫ x : EuclideanSpace ℝ (Fin d),
        (interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n) (fun i ↦ (p.2 i).1)
          (fun i ↦ (p.2 i).2) p.1 x - clampedRegFn P m x) ^ 2 ∂P_X) p ∂(μW.prod μn) ≤
      17 * ((n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ)) +
        2 * c3 * (∑ I : {S : Finset (Fin d) // S.card = dStar},
          ∑ k : Fin K_tilde, (interactionSlice I w_tgt (.outer k)) ^ 2) + 4 * approxSup := by
  intro β μW μn Good P_X approxSup
  have hα0 : 0 ≤ α_X := zero_le_one.trans hα_ge1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ_ge1
  let M_m' : ℝ := max M_m 0
  have hm_c_bdd : ∀ x, |clampedRegFn P m x| ≤ M_m' := abs_clampedRegFn_le P hM_m
  have hm_c_meas : Measurable (clampedRegFn P m) := measurable_clampedRegFn P hm_meas
  have hGood_meas : MeasurableSet Good :=
    (measurableSet_goodInteractionW0 c1 c2 tau n w_tgt).prod (measurableSet_goodSampleZ P β n)
  let g_p (p : InteractionDNNWeights K_n d dStar r L ×
      (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) : EuclideanSpace ℝ (Fin d) → ℝ :=
    interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
      (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1
  let gmap : EuclideanSpace ℝ (Fin d) × ℝ → XBox d α_X × ℝ :=
    fun z ↦ (toXBox hα0 z.1, truncBeta β z.2 / β)
  let P_div : Measure (XBox d α_X × ℝ) := P.map gmap
  let m_div : XBox d α_X → ℝ := fun u ↦ truncRegFn P β u.1 / β
  have hPdiv_prob : IsProbabilityMeasure P_div :=
    (Measure.isProbabilityMeasure_map_iff ((measurable_toXBox hα0).comp measurable_fst |>.prodMk
      (((measurable_truncBeta β).comp measurable_snd).div_const β)).aemeasurable).mpr
      inferInstance
  let T_good (p : InteractionDNNWeights K_n d dStar r L ×
      (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
    Good.indicator (fun p ↦ ∫ x : EuclideanSpace ℝ (Fin d),
      (g_p p x - clampedRegFn P m x) ^ 2 ∂P_X) p
  have hT_good_int : Integrable T_good (μW.prod μn) :=
    (integrable_interactionEstimator_l2_error (contDiff_sigmoid_all 1) c3 c4 t_n (1 / L_n) P μW
      hm_c_meas ⟨M_m', hm_c_bdd⟩).indicator hGood_meas
  let E_pop : ℝ := ∫ w : EuclideanSpace ℝ (Fin d) × ℝ,
    |clampedRegFn P m w.1 - truncRegFn P β w.1| ∂P
  have hE_pop_le : 4 * β * E_pop ≤ 1 / (n : ℝ) := htrunc_n
  let T1 (p : InteractionDNNWeights K_n d dStar r L ×
      (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
    Good.indicator (fun p ↦
      (∫ x : EuclideanSpace ℝ (Fin d), (g_p p x - clampedRegFn P m x) ^ 2 ∂P_X) -
        β ^ 2 * offsetPopExcessRisk P_div m_div (fun u ↦ g_p p u.1 / β)) p
  let T2 (p : InteractionDNNWeights K_n d dStar r L ×
      (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
    Good.indicator (fun p ↦
      β ^ 2 * max 0 (offsetPopExcessRisk P_div m_div (fun u ↦ g_p p u.1 / β) -
        2 * offsetEmpExcessRisk (fun i ↦ gmap (p.2 i)) m_div (fun u ↦ g_p p u.1 / β))) p
  let T3 (p : InteractionDNNWeights K_n d dStar r L ×
      (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
    Good.indicator (fun p ↦
      2 * β ^ 2 * offsetEmpExcessRisk (fun i ↦ gmap (p.2 i)) m_div (fun u ↦ g_p p u.1 / β) -
        2 * offsetEmpExcessRisk p.2 (clampedRegFn P m) (g_p p)) p
  let T4 (p : InteractionDNNWeights K_n d dStar r L ×
      (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
    Good.indicator (fun p ↦ 2 * offsetEmpExcessRisk p.2 (clampedRegFn P m) (g_p p)) p
  have hpop_p_meas : Measurable (fun p : InteractionDNNWeights K_n d dStar r L ×
      (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      offsetPopExcessRisk P_div m_div (fun u ↦ g_p p u.1 / β)) := by
    have hg_q : Measurable (fun q : (InteractionDNNWeights K_n d dStar r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) × (XBox d α_X × ℝ) ↦
        g_p q.1 q.2.1.1) := by
      let ψ : (InteractionDNNWeights K_n d dStar r L ×
          (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) × (XBox d α_X × ℝ) →
          ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × InteractionDNNWeights K_n d dStar r L) ×
            EuclideanSpace ℝ (Fin d) :=
        fun q ↦ ((q.1.2, q.1.1), q.2.1.1)
      have hψ : Continuous ψ :=
        ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
      have hcomp := (continuous_interactionEstimator_uncurry (contDiff_sigmoid_all 1) c3 c4 t_n
        (1 / L_n)).comp hψ
      exact hcomp.measurable
    have hΦ : Measurable (fun q : (InteractionDNNWeights K_n d dStar r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) × (XBox d α_X × ℝ) ↦
        (g_p q.1 q.2.1.1 / β - q.2.2) ^ 2 - (m_div q.2.1 - q.2.2) ^ 2) :=
      (((hg_q.div_const β).sub (measurable_snd.comp measurable_snd)).pow_const 2).sub
        (((((measurable_truncRegFn P β).comp measurable_subtype_coe).div_const β
          |>.comp (measurable_fst.comp measurable_snd)).sub
            (measurable_snd.comp measurable_snd)).pow_const 2)
    simpa only [offsetPopExcessRisk_def, offsetExcessLoss_apply] using
      hΦ.stronglyMeasurable.integral_prod_right'.measurable
  have hemp_div_p_meas : Measurable (fun p : InteractionDNNWeights K_n d dStar r L ×
      (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      offsetEmpExcessRisk (fun i ↦ gmap (p.2 i)) m_div (fun u ↦ g_p p u.1 / β)) := by
    simp_rw [offsetEmpExcessRisk_eq_inv_mul_sum, offsetExcessLoss_apply]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    have hg_i : Measurable (fun p : InteractionDNNWeights K_n d dStar r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦ g_p p (gmap (p.2 i)).1.1 / β) := by
      let ψ_i : InteractionDNNWeights K_n d dStar r L ×
          (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) →
          ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × InteractionDNNWeights K_n d dStar r L) ×
            EuclideanSpace ℝ (Fin d) :=
        fun p ↦ ((p.2, p.1), (gmap (p.2 i)).1.1)
      have hψ_i : Continuous ψ_i :=
        (continuous_snd.prodMk continuous_fst).prodMk
          (continuous_subtype_val.comp ((continuous_toXBox hα0).comp
            (continuous_fst.comp ((continuous_apply i).comp continuous_snd))))
      have hcomp := (continuous_interactionEstimator_uncurry (contDiff_sigmoid_all 1) c3 c4 t_n
        (1 / L_n)).comp hψ_i
      exact hcomp.measurable.div_const β
    have hm_i : Measurable (fun p : InteractionDNNWeights K_n d dStar r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦ m_div (gmap (p.2 i)).1) :=
      (((measurable_truncRegFn P β).comp measurable_subtype_coe).div_const β).comp
        ((measurable_toXBox hα0).comp (measurable_fst.comp
          ((measurable_pi_apply i).comp measurable_snd)))
    have hy_i : Measurable (fun p : InteractionDNNWeights K_n d dStar r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦ (gmap (p.2 i)).2) :=
      (((measurable_truncBeta β).comp measurable_snd).div_const β).comp
        ((measurable_pi_apply i).comp measurable_snd)
    exact ((hg_i.sub hy_i).pow_const 2).sub ((hm_i.sub hy_i).pow_const 2)
  have hemp_p_meas : Measurable (fun p : InteractionDNNWeights K_n d dStar r L ×
      (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      offsetEmpExcessRisk p.2 (clampedRegFn P m) (g_p p)) := by
    simp_rw [offsetEmpExcessRisk_eq_inv_mul_sum, offsetExcessLoss_apply]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    have hg_i : Measurable (fun p : InteractionDNNWeights K_n d dStar r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦ g_p p (p.2 i).1) := by
      let ψ_i : InteractionDNNWeights K_n d dStar r L ×
          (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) →
          ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × InteractionDNNWeights K_n d dStar r L) ×
            EuclideanSpace ℝ (Fin d) :=
        fun p ↦ ((p.2, p.1), (p.2 i).1)
      have hψ_i : Continuous ψ_i :=
        (continuous_snd.prodMk continuous_fst).prodMk
          (continuous_fst.comp ((continuous_apply i).comp continuous_snd))
      have hcomp := (continuous_interactionEstimator_uncurry (contDiff_sigmoid_all 1) c3 c4 t_n
        (1 / L_n)).comp hψ_i
      exact hcomp.measurable
    have hm_i : Measurable (fun p : InteractionDNNWeights K_n d dStar r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦ clampedRegFn P m (p.2 i).1) :=
      hm_c_meas.comp (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))
    have hy_i : Measurable (fun p : InteractionDNNWeights K_n d dStar r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦ (p.2 i).2) :=
      measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)
    exact ((hg_i.sub hy_i).pow_const 2).sub ((hm_i.sub hy_i).pow_const 2)
  have hY_div_P : ∀ᵐ w ∂P_div, |w.2| ≤ 1 := by
    refine (ae_map_iff ((measurable_toXBox hα0).comp measurable_fst |>.prodMk
        (((measurable_truncBeta β).comp measurable_snd).div_const β)).aemeasurable
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).measurableSet).mpr
      (ae_of_all P fun z ↦ ?_)
    change |truncBeta β z.2 / β| ≤ 1
    rw [abs_div, abs_of_pos hβ_pos]
    exact (div_le_one hβ_pos).mpr (abs_truncBeta_le hβ_pos.le z.2)
  have hpop_bd_all : ∀ p, |offsetPopExcessRisk P_div m_div (fun u ↦ g_p p u.1 / β)| ≤ 8 := by
    intro p
    have hm_div_meas : Measurable m_div :=
      ((measurable_truncRegFn P β).comp measurable_subtype_coe).div_const β
    have hm_div_bdd : ∀ u : XBox d α_X, |m_div u| ≤ 1 := fun u ↦ by
      dsimp [m_div]; rw [abs_div, abs_of_pos hβ_pos]
      exact (div_le_one hβ_pos).mpr (abs_truncRegFn_le P hβ_pos.le u.1)
    have hg_meas : Measurable (fun u : XBox d α_X ↦ g_p p u.1 / β) :=
      ((measurable_interactionEstimator_x continuous_sigmoid c3 c4 t_n (1 / L_n)
        (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1).comp measurable_subtype_coe).div_const β
    have hg_bdd : ∀ u : XBox d α_X, |g_p p u.1 / β| ≤ 1 := fun u ↦ by
      rw [abs_div, abs_of_pos hβ_pos]
      exact (div_le_one hβ_pos).mpr (abs_interactionEstimator_le Real.sigmoid (c3 := c3) hc4.le hn1
        t_n (1 / L_n) _ _ p.1 u.1)
    have hint := integrable_offsetExcessLoss P_div (B := 1) hY_div_P hm_div_meas hm_div_bdd
      hg_meas hg_bdd
    rw [offsetPopExcessRisk_def, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae hint.norm (integrable_const (8 : ℝ))
      (hY_div_P.mono fun w hw ↦ ?_)).trans_eq ?_
    · simpa [Real.norm_eq_abs] using
        (abs_offsetExcessLoss_le (g := fun u : XBox d α_X ↦ g_p p u.1 / β)
          (hm_div_bdd w.1) (hg_bdd w.1) hw).2
    · rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hemp_div_bd_all : ∀ p,
      |offsetEmpExcessRisk (fun i ↦ gmap (p.2 i)) m_div (fun u ↦ g_p p u.1 / β)| ≤ 8 := by
    intro p
    have hn0 : n ≠ 0 := by omega
    have hm_div_bdd : ∀ u : XBox d α_X, |m_div u| ≤ 1 := fun u ↦ by
      dsimp [m_div]; rw [abs_div, abs_of_pos hβ_pos]
      exact (div_le_one hβ_pos).mpr (abs_truncRegFn_le P hβ_pos.le u.1)
    have hg_bdd : ∀ u : XBox d α_X, |g_p p u.1 / β| ≤ 1 := fun u ↦ by
      rw [abs_div, abs_of_pos hβ_pos]
      exact (div_le_one hβ_pos).mpr (abs_interactionEstimator_le Real.sigmoid (c3 := c3) hc4.le hn1
        t_n (1 / L_n) _ _ p.1 u.1)
    have hz_bd : ∀ i : Fin n, |(gmap (p.2 i)).2| ≤ 1 := fun i ↦ by
      change |truncBeta β (p.2 i).2 / β| ≤ 1
      rw [abs_div, abs_of_pos hβ_pos]
      exact (div_le_one hβ_pos).mpr (abs_truncBeta_le hβ_pos.le (p.2 i).2)
    rw [offsetEmpExcessRisk_of_ne_zero hn0, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, offsetExcessLoss m_div (fun u ↦ g_p p u.1 / β)
          (gmap (p.2 i))|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |offsetExcessLoss m_div (fun u ↦ g_p p u.1 / β)
            (gmap (p.2 i))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (8 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
            simpa using (abs_offsetExcessLoss_le (g := fun u : XBox d α_X ↦ g_p p u.1 / β)
              (hm_div_bdd (gmap (p.2 i)).1) (hg_bdd (gmap (p.2 i)).1) (hz_bd i)).2)
            (inv_nonneg.mpr hn_pos.le)
      _ = 8 := by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
  have hemp_bd_good : ∀ p ∈ Good,
      |offsetEmpExcessRisk p.2 (clampedRegFn P m) (g_p p)| ≤ 8 * β ^ 2 := by
    intro p hp
    have hn0 : n ≠ 0 := by omega
    rw [offsetEmpExcessRisk_of_ne_zero hn0, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, offsetExcessLoss (clampedRegFn P m) (g_p p) (p.2 i)|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |offsetExcessLoss (clampedRegFn P m) (g_p p) (p.2 i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (8 * β ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hn_pos.le)
      _ = 8 * β ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
    · have h1 : |clampedRegFn P m (p.2 i).1| ≤ β := (hm_c_bdd _).trans hMm_n
      have h2 := abs_interactionEstimator_le Real.sigmoid (c3 := c3) hc4.le hn1 t_n (1 / L_n)
        (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 (p.2 i).1
      have h3 := hp.2.2.1 i
      have hs1 : (g_p p (p.2 i).1 - (p.2 i).2) ^ 2 ≤ 4 * β ^ 2 := by
        rw [← sq_abs]
        have hd : |g_p p (p.2 i).1 - (p.2 i).2| ≤ 2 * β :=
          (abs_sub _ _).trans (by linarith only [h2, h3])
        exact ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hd).trans_eq (by ring)
      have hs2 : (clampedRegFn P m (p.2 i).1 - (p.2 i).2) ^ 2 ≤ 4 * β ^ 2 := by
        rw [← sq_abs]
        have hd : |clampedRegFn P m (p.2 i).1 - (p.2 i).2| ≤ 2 * β :=
          (abs_sub _ _).trans (by linarith only [h1, h3])
        exact ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hd).trans_eq (by ring)
      rw [offsetExcessLoss_apply]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      linarith only [hs1, hs2]
  have hT1_int : Integrable T1 (μW.prod μn) := by
    have h2 : Integrable (Good.indicator fun p ↦
        β ^ 2 * offsetPopExcessRisk P_div m_div fun u ↦ g_p p u.1 / β) (μW.prod μn) :=
      (Integrable.of_bound (measurable_const.mul hpop_p_meas).aestronglyMeasurable (8 * β ^ 2)
        (ae_of_all _ fun p ↦ by
          dsimp only [Pi.mul_apply]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg β)]
          exact (mul_le_mul_of_nonneg_left (hpop_bd_all p)
            (sq_nonneg β)).trans_eq (mul_comm _ 8))).indicator hGood_meas
    refine (hT_good_int.sub h2).congr (ae_of_all _ fun p ↦ ?_)
    dsimp [T1, T_good]; by_cases hp : p ∈ Good <;> simp [hp]
  have hT2_int : Integrable T2 (μW.prod μn) :=
    Integrable.of_bound ((measurable_const.mul (measurable_const.max (hpop_p_meas.sub
      (measurable_const.mul hemp_div_p_meas)))).indicator hGood_meas).aestronglyMeasurable
      (24 * β ^ 2) (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]; dsimp [T2]
        by_cases hp : p ∈ Good
        · rw [Set.indicator_of_mem hp, abs_mul, abs_of_nonneg (sq_nonneg β),
            abs_of_nonneg (le_max_left _ _)]
          have h1 := hpop_bd_all p
          have h2 := hemp_div_bd_all p
          have hsub : |offsetPopExcessRisk P_div m_div (fun u ↦ g_p p u.1 / β) -
              2 * offsetEmpExcessRisk (fun i ↦ gmap (p.2 i)) m_div
                (fun u ↦ g_p p u.1 / β)| ≤ 24 :=
            (abs_sub _ _).trans (by
              rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith only [h1, h2])
          have hmax : max 0 (offsetPopExcessRisk P_div m_div (fun u ↦ g_p p u.1 / β) -
              2 * offsetEmpExcessRisk (fun i ↦ gmap (p.2 i)) m_div
                (fun u ↦ g_p p u.1 / β)) ≤ 24 :=
            max_le (by norm_num) ((le_abs_self _).trans hsub)
          exact (mul_le_mul_of_nonneg_left hmax (sq_nonneg β)).trans_eq (mul_comm _ 24)
        · rw [Set.indicator_of_notMem hp, abs_zero]; positivity)
  have hT3_int : Integrable T3 (μW.prod μn) :=
    Integrable.of_bound ((((measurable_const.mul hemp_div_p_meas).sub
      (measurable_const.mul hemp_p_meas)).indicator hGood_meas).aestronglyMeasurable)
      (32 * β ^ 2) (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]; dsimp [T3]
        by_cases hp : p ∈ Good
        · rw [Set.indicator_of_mem hp]
          have h1 := hemp_div_bd_all p
          have h2 := hemp_bd_good p hp
          have hmul1 : |2 * β ^ 2 * offsetEmpExcessRisk (fun i ↦ gmap (p.2 i)) m_div
              (fun u ↦ g_p p u.1 / β)| ≤ 16 * β ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg (sq_nonneg β)]
            calc (2 * β ^ 2) * |offsetEmpExcessRisk (fun i ↦ gmap (p.2 i)) m_div
                  (fun u ↦ g_p p u.1 / β)|
                ≤ (2 * β ^ 2) * 8 := mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = 16 * β ^ 2 := by ring
          have hmul2 : |2 * offsetEmpExcessRisk p.2 (clampedRegFn P m) (g_p p)| ≤ 16 * β ^ 2 := by
            rw [abs_mul, abs_of_nonneg zero_le_two]; linarith only [h2]
          exact (abs_sub _ _).trans (by linarith only [hmul1, hmul2])
        · rw [Set.indicator_of_notMem hp, abs_zero]; positivity)
  have hT4_int : Integrable T4 (μW.prod μn) :=
    Integrable.of_bound
      (((measurable_const.mul hemp_p_meas).indicator hGood_meas).aestronglyMeasurable)
      (16 * β ^ 2) (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]; dsimp [T4]
        by_cases hp : p ∈ Good
        · rw [Set.indicator_of_mem hp, abs_mul, abs_of_nonneg zero_le_two]
          linarith only [hemp_bd_good p hp]
        · rw [Set.indicator_of_notMem hp, abs_zero]; positivity)
  have hT_good_le : ∫ p, T_good p ∂(μW.prod μn) ≤
      ∫ p, T1 p ∂(μW.prod μn) + ∫ p, T2 p ∂(μW.prod μn) +
        ∫ p, T3 p ∂(μW.prod μn) + ∫ p, T4 p ∂(μW.prod μn) := by
    have hsum_int : Integrable (fun p ↦ T1 p + T2 p + T3 p + T4 p) (μW.prod μn) :=
      ((hT1_int.add hT2_int).add hT3_int).add hT4_int
    have hpt : ∀ p, T_good p ≤ T1 p + T2 p + T3 p + T4 p := fun p ↦ by
      dsimp [T_good, T1, T2, T3, T4]
      by_cases hp : p ∈ Good
      · simp only [Set.indicator_of_mem hp]
        have hmul := mul_le_mul_of_nonneg_left
          (le_max_right (0 : ℝ) (offsetPopExcessRisk P_div m_div (fun u ↦ g_p p u.1 / β) -
            2 * offsetEmpExcessRisk (fun i ↦ gmap (p.2 i)) m_div (fun u ↦ g_p p u.1 / β)))
          (sq_nonneg β)
        linarith only [hmul]
      · simp [hp]
    have h12 : Integrable (fun p ↦ T1 p + T2 p) (μW.prod μn) := hT1_int.add hT2_int
    have h123 : Integrable (fun p ↦ T1 p + T2 p + T3 p) (μW.prod μn) := h12.add hT3_int
    calc ∫ p, T_good p ∂(μW.prod μn)
        ≤ ∫ p, (T1 p + T2 p + T3 p + T4 p) ∂(μW.prod μn) :=
          integral_mono hT_good_int hsum_int hpt
      _ = _ := by
          rw [integral_add h123 hT4_int, integral_add h12 hT3_int, integral_add hT1_int hT2_int]
  have hStep1_le : ∫ p, T1 p ∂(μW.prod μn) ≤ 1 / (n : ℝ) := by
    have hpt : ∀ p, T1 p ≤ 1 / (n : ℝ) := fun p ↦ by
      dsimp [T1]
      by_cases hp : p ∈ Good
      · rw [Set.indicator_of_mem hp]
        have hg_meas : Measurable (g_p p) :=
          measurable_interactionEstimator_x continuous_sigmoid c3 c4 t_n (1 / L_n)
            (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1
        have hg_bdd : ∀ x, |g_p p x| ≤ β := fun x ↦
          abs_interactionEstimator_le Real.sigmoid (c3 := c3) hc4.le hn1 t_n (1 / L_n) _ _ p.1 x
        have hs1 := step1_pop_trunc_error_le P hα0 hβ_pos hsupp_P hm_c_meas
          (fun x ↦ (hm_c_bdd x).trans hMm_n) hg_meas hg_bdd
        dsimp only [] at hs1
        exact ((le_abs_self _).trans hs1).trans hE_pop_le
      · rw [Set.indicator_of_notMem hp]; positivity
    refine (integral_mono hT1_int (integrable_const (1 / (n : ℝ))) hpt).trans_eq ?_
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hStep2_le : ∫ p, T3 p ∂(μW.prod μn) ≤ 2 / (n : ℝ) := by
    rw [integral_prod T3 hT3_int]
    have hpt_w0 : ∀ w0, ∫ z, T3 (w0, z) ∂μn ≤ 2 / (n : ℝ) := fun w0 ↦ by
      by_cases hw0 : w0 ∈ goodInteractionW0 c1 c2 tau n w_tgt
      · have hsub_eq : (fun z ↦ T3 (w0, z)) = fun z ↦
            (goodSampleZ P β n).indicator (fun z ↦
              2 * offsetEmpExcessRisk (fun i ↦ ((z i).1, truncBeta β (z i).2))
                  (truncRegFn P β) (g_p (w0, z)) -
                2 * offsetEmpExcessRisk z (clampedRegFn P m) (g_p (w0, z))) z := by
          ext z; dsimp [T3]
          by_cases hz : z ∈ goodSampleZ P β n
          · have hp_mem : (w0, z) ∈ Good := ⟨hw0, hz⟩
            rw [Set.indicator_of_mem hp_mem, Set.indicator_of_mem hz]
            have hX_box : ∀ i j, |(z i).1 j| ≤ α_X := fun i j ↦ hsupp_box _ (hz.2.2 i) j
            have hdiv_eq := offsetEmpExcessRisk_div_eq P hα0 hβ_pos z hX_box (g_p (w0, z))
            dsimp only [] at hdiv_eq
            rw [mul_assoc (2 : ℝ) (β ^ 2), hdiv_eq]
          · have hp_nmem : (w0, z) ∉ Good := fun h ↦ hz h.2
            rw [Set.indicator_of_notMem hp_nmem, Set.indicator_of_notMem hz]
        rw [hsub_eq]
        have hT3_slice_int : Integrable (fun z ↦ T3 (w0, z)) μn := by
          refine Integrable.of_bound ?_ (32 * β ^ 2) (ae_of_all μn fun z ↦ ?_)
          · have hm_joint : Measurable (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
                T3 (w0, z)) := by
              have h1 : Measurable T3 :=
                ((measurable_const.mul hemp_div_p_meas).sub
                  (measurable_const.mul hemp_p_meas)).indicator hGood_meas
              exact h1.comp measurable_prodMk_left
            exact hm_joint.aestronglyMeasurable
          · rw [Real.norm_eq_abs]; dsimp [T3]
            by_cases hz : z ∈ goodSampleZ P β n
            · have hp : (w0, z) ∈ Good := ⟨hw0, hz⟩
              rw [Set.indicator_of_mem hp]
              have h1 := hemp_div_bd_all (w0, z)
              have h2 := hemp_bd_good (w0, z) hp
              have hmul1 : |2 * β ^ 2 * offsetEmpExcessRisk (fun i ↦ gmap (z i)) m_div
                  (fun u ↦ g_p (w0, z) u.1 / β)| ≤ 16 * β ^ 2 := by
                rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg (sq_nonneg β)]
                calc (2 * β ^ 2) * |offsetEmpExcessRisk (fun i ↦ gmap (z i)) m_div
                      (fun u ↦ g_p (w0, z) u.1 / β)|
                    ≤ (2 * β ^ 2) * 8 := mul_le_mul_of_nonneg_left h1 (by positivity)
                  _ = 16 * β ^ 2 := by ring
              have hmul2 : |2 * offsetEmpExcessRisk z (clampedRegFn P m) (g_p (w0, z))| ≤
                  16 * β ^ 2 := by
                rw [abs_mul, abs_of_nonneg zero_le_two]; linarith only [h2]
              exact (abs_sub _ _).trans (by linarith only [hmul1, hmul2])
            · have hp : (w0, z) ∉ Good := fun h ↦ hz h.2
              rw [Set.indicator_of_notMem hp, abs_zero]; positivity
        have hslice_int : Integrable (fun z ↦ (goodSampleZ P β n).indicator (fun z ↦
            |2 * offsetEmpExcessRisk (fun i ↦ ((z i).1, truncBeta β (z i).2))
                (truncRegFn P β) (g_p (w0, z)) -
              2 * offsetEmpExcessRisk z (clampedRegFn P m) (g_p (w0, z))|) z) μn := by
          refine hT3_slice_int.abs.congr (ae_of_all μn fun z ↦ ?_)
          have h1 := congrFun hsub_eq z
          dsimp only [] at h1 ⊢
          rw [h1]
          by_cases hz : z ∈ goodSampleZ P β n <;> simp [hz]
        have hpos_le : ∫ z, (goodSampleZ P β n).indicator (fun z ↦
            2 * offsetEmpExcessRisk (fun i ↦ ((z i).1, truncBeta β (z i).2))
                (truncRegFn P β) (g_p (w0, z)) -
              2 * offsetEmpExcessRisk z (clampedRegFn P m) (g_p (w0, z))) z ∂μn ≤
            ∫ z, (goodSampleZ P β n).indicator (fun z ↦
              |2 * offsetEmpExcessRisk (fun i ↦ ((z i).1, truncBeta β (z i).2))
                  (truncRegFn P β) (g_p (w0, z)) -
                2 * offsetEmpExcessRisk z (clampedRegFn P m) (g_p (w0, z))|) z ∂μn := by
          have hslice_int2 : Integrable (fun z ↦ (goodSampleZ P β n).indicator (fun z ↦
              2 * offsetEmpExcessRisk (fun i ↦ ((z i).1, truncBeta β (z i).2))
                  (truncRegFn P β) (g_p (w0, z)) -
                2 * offsetEmpExcessRisk z (clampedRegFn P m) (g_p (w0, z))) z) μn := by
            rw [← hsub_eq]; exact hT3_slice_int
          refine integral_mono hslice_int2 hslice_int fun z ↦ ?_
          by_cases hz : z ∈ goodSampleZ P β n
          · simp only [Set.indicator_of_mem hz]; exact le_abs_self _
          · simp [hz]
        have hstep2 := step2_emp_trunc_error_le P hn1 hβ_pos.le hm_c_meas
          (fun x ↦ (hm_c_bdd x).trans hMm_n)
          (fun z (hz : z ∈ goodSampleZ P β n) i ↦ hz.2.1 i) (fun z ↦ g_p (w0, z))
          hslice_int
        have h8_le : 8 * β * ∫ w : EuclideanSpace ℝ (Fin d) × ℝ,
            |clampedRegFn P m w.1 - truncRegFn P β w.1| ∂P ≤ 2 / (n : ℝ) := by
          dsimp only [E_pop] at hE_pop_le
          calc 8 * β * ∫ w : EuclideanSpace ℝ (Fin d) × ℝ,
                |clampedRegFn P m w.1 - truncRegFn P β w.1| ∂P
              = 2 * (4 * β * ∫ w : EuclideanSpace ℝ (Fin d) × ℝ,
                  |clampedRegFn P m w.1 - truncRegFn P β w.1| ∂P) := by ring
            _ ≤ 2 * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hE_pop_le zero_le_two
            _ = 2 / (n : ℝ) := by ring
        exact hpos_le.trans (hstep2.trans h8_le)
      · have hzero : (fun z ↦ T3 (w0, z)) = fun _ ↦ 0 := by
          funext z; dsimp [T3]
          rw [Set.indicator_of_notMem (fun (h : (w0, z) ∈ Good) ↦ hw0 h.1)]
        rw [hzero, integral_zero]; positivity
    refine (integral_mono hT3_int.integral_prod_left (integrable_const (2 / (n : ℝ)))
      hpt_w0).trans_eq ?_
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hStep4_le : ∫ p, T2 p ∂(μW.prod μn) ≤
      2 * ((n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ)) := by
    rw [integral_prod T2 hT2_int]
    have hpt_w0 : ∀ w0, ∫ z, T2 (w0, z) ∂μn ≤
        2 * ((n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ)) := fun w0 ↦ by
      by_cases hw0 : w0 ∈ goodInteractionW0 c1 c2 tau n w_tgt
      · have hsub_eq : (fun z ↦ T2 (w0, z)) = fun z ↦
            (goodSampleZ P β n).indicator (fun z ↦
              β ^ 2 * max 0 (offsetPopExcessRisk P_div m_div
                (fun u ↦ interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
                  (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0 u.1 / β) -
                2 * offsetEmpExcessRisk (fun i ↦ gmap (z i)) m_div
                  (fun u ↦ interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
                    (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0 u.1 / β))) z := by
          ext z; dsimp only [T2]
          by_cases hz : z ∈ goodSampleZ P β n
          · rw [Set.indicator_of_mem (⟨hw0, hz⟩ : (w0, z) ∈ Good), Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem (fun (h : (w0, z) ∈ Good) ↦ hz h.2),
              Set.indicator_of_notMem hz]
        rw [hsub_eq]
        have hs4 := interaction_step4_integral_le hn1 P hc4 hα_ge1 hsupp_P hsupp_box hβ_ge1 hu₀
          hMcov_nn hcap_n hBn_ge1 hcov_fin_wrap hcov_le_wrap
          (fun X Y hX hY ↦ (htraj_all X Y w0 hX hw0.2.1 hw0.2.2.1 hw0.2.2.2 hY).2.1 t_n le_rfl)
        refine hs4.trans ((mul_le_mul_of_nonneg_left
          (add_le_add (le_refl u₀) hMcov_exp) (sq_nonneg β)).trans hc4_u₀)
      · have hzero : (fun z ↦ T2 (w0, z)) = fun _ ↦ 0 := by
          funext z; dsimp [T2]
          rw [Set.indicator_of_notMem (fun (h : (w0, z) ∈ Good) ↦ hw0 h.1)]
        rw [hzero, integral_zero]; positivity
    refine (integral_mono hT2_int.integral_prod_left
      (integrable_const (2 * ((n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ))))
      hpt_w0).trans_eq ?_
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  obtain ⟨happrox_nn, happrox_ge⟩ :=
    interaction_approxSupErr_nonneg_and_ge n hn1 P hm_meas ⟨M_m, hM_m⟩ w_tgt
  have hStep5_le : ∫ p, T4 p ∂(μW.prod μn) ≤
      2 * (6 * ((n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ)) +
        c3 * ∑ I : {S : Finset (Fin d) // S.card = dStar},
          ∑ k : Fin K_tilde, (interactionSlice I w_tgt (.outer k)) ^ 2 + 2 * approxSup) := by
    rw [integral_prod T4 hT4_int]
    let B_s5 := 2 * (6 * ((n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ)) +
      c3 * ∑ I : {S : Finset (Fin d) // S.card = dStar},
        ∑ k : Fin K_tilde, (interactionSlice I w_tgt (.outer k)) ^ 2 + 2 * approxSup)
    have hB_nn : 0 ≤ B_s5 := by
      have h1 : 0 ≤ c3 * ∑ I : {S : Finset (Fin d) // S.card = dStar},
          ∑ k : Fin K_tilde, (interactionSlice I w_tgt (.outer k)) ^ 2 :=
        mul_nonneg hc3.le
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      dsimp [B_s5]; positivity
    have hpt_w0 : ∀ w0, ∫ z, T4 (w0, z) ∂μn ≤ B_s5 := fun w0 ↦ by
      by_cases hw0 : w0 ∈ goodInteractionW0 c1 c2 tau n w_tgt
      · have hsub_eq : (fun z ↦ T4 (w0, z)) = fun z ↦
            (goodSampleZ P β n).indicator (fun z ↦
              2 * offsetEmpExcessRisk z (clampedRegFn P m)
                (interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
                  (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0)) z := by
          ext z; dsimp only [T4]
          by_cases hz : z ∈ goodSampleZ P β n
          · rw [Set.indicator_of_mem (⟨hw0, hz⟩ : (w0, z) ∈ Good), Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem (fun (h : (w0, z) ∈ Good) ↦ hz h.2),
              Set.indicator_of_notMem hz]
        rw [hsub_eq]
        have hs5 := interaction_step5_integral_le hn1 P hc3 hc4 hα_ge1 hsupp_P hsupp_box hβ_ge1
          hu₀ hMcov_nn hcap_n hBn_ge1 hL_pos_n hL_c3_n ht1 hpl_n hm_meas
          (fun x ↦ (hm_c_bdd x).trans hMm_n) hw_out hw_pert_bdd approxSup happrox_ge
          happrox_nn hcov_fin_wrap hcov_le_wrap hw0
          (fun X Y hX hY ↦ htraj_all X Y w0 hX hw0.2.1 hw0.2.2.1 hw0.2.2.2 hY)
        have hβ_n_le : β / (n : ℝ) ≤ (n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ) := by
          have h1 : β ≤ β ^ 2 := by nlinarith only [hβ_ge1]
          have h2 : β / (n : ℝ) ≤ β ^ 2 * (1 / (n : ℝ)) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right h1 hn_pos.le
          exact h2.trans hc4_div
        have hE_12 : 12 * β * E_pop ≤ 3 * ((n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ)) := by
          have h1 : 1 ≤ (n : ℝ) ^ (tau * (dStar : ℝ) + eps) :=
            Real.one_le_rpow hn_ge1 (by positivity)
          have h3n : 3 / (n : ℝ) ≤ 3 * ((n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ)) := by
            rw [show 3 * ((n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ)) =
              3 * (n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ) by ring]
            exact div_le_div_of_nonneg_right (by linarith only [h1]) hn_pos.le
          calc 12 * β * E_pop = 3 * (4 * β * E_pop) := by ring
            _ ≤ 3 * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hE_pop_le (by norm_num)
            _ = 3 / (n : ℝ) := by ring
            _ ≤ 3 * ((n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ)) := h3n
        have hcov2 : β ^ 2 * (u₀ + (14 * 5136 / (n : ℝ)) * M_cov *
            Real.exp (-(n : ℝ) * u₀ / 5136)) ≤
            2 * ((n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ)) :=
          (mul_le_mul_of_nonneg_left (add_le_add (le_refl u₀) hMcov_exp)
            (sq_nonneg β)).trans hc4_u₀
        refine hs5.trans ?_
        dsimp [B_s5]; linarith only [hβ_n_le, hE_12, hcov2]
      · have hzero : (fun z ↦ T4 (w0, z)) = fun _ ↦ 0 := by
          funext z; dsimp [T4]
          rw [Set.indicator_of_notMem (fun (h : (w0, z) ∈ Good) ↦ hw0 h.1)]
        rw [hzero, integral_zero]; exact hB_nn
    refine (integral_mono hT4_int.integral_prod_left (integrable_const B_s5) hpt_w0).trans_eq ?_
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have h1_le : 1 / (n : ℝ) ≤ (n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ) :=
    div_le_div_of_nonneg_right (Real.one_le_rpow hn_ge1 (by positivity)) hn_pos.le
  have h2_le : 2 / (n : ℝ) ≤ 2 * ((n : ℝ) ^ (tau * (dStar : ℝ) + eps) / (n : ℝ)) := by
    rw [show (2 / (n : ℝ)) = 2 * (1 / (n : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left h1_le zero_le_two
  change ∫ p, T_good p ∂(μW.prod μn) ≤ _
  linarith only [hT_good_le, hStep1_le, hStep2_le, hStep4_le, hStep5_le, h1_le, h2_le]

end InteractionGoodEvent

end Papers.arxiv_2210_01443

end
