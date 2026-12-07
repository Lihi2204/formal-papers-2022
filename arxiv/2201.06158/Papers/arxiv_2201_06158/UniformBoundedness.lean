module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piernicola Bettiol, Carlo Mariconda,
   "Uniform boundedness for the optimal controls of a discontinuous, non-convex Bolza problem",
   arXiv:2201.06158, https://arxiv.org/abs/2201.06158. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06158.BoundedCost
public import Mathlib.Topology.EMetricSpace.Lipschitz

import PaperLib.Analysis.ODE.LebesgueGronwall
import PaperLib.Optimization.Control.DuBoisReymond
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Uniform Boundedness and Equi-Lipschitz Regularity of Optimal Pairs

Section 4 uniform $L^\infty$ control bounds and equi-Lipschitz state regularity for
$W^{1,1}$-weak and global optimal pairs in P. Bettiol and C. Mariconda, *Uniform boundedness
for the optimal controls of a discontinuous, non--convex Bolza problem* (`arXiv:2201.06158v1`).

## Main declarations

* `Papers.arxiv_2201_06158.gronwall_state_bound`: uniform Grönwall state bound on $[t, T]$.
* `Papers.arxiv_2201_06158.uniform_boundedness_finite_explicit`,
  `Papers.arxiv_2201_06158.uniform_boundedness_finite_explicit_literal`: explicit threshold
  $\overline{\nu}$ from Condition `(H_B^\delta(\chi))` in the finite-valued setting.
* `Papers.arxiv_2201_06158.uniform_boundedness_finite`,
  `Papers.arxiv_2201_06158.uniform_boundedness_finite_literal`: finite-valued uniform boundedness.
* `Papers.arxiv_2201_06158.uniform_boundedness_extended`: extended-real uniform boundedness.
* `Papers.arxiv_2201_06158.uniform_boundedness_indicator_of_bounded`: multiplier $p \equiv 0$
  and uniform bounds for indicators of bounded measurable control sets without `(a)` or `(b)`.
* `Papers.arxiv_2201_06158.wellInside_control_of_open_ray_dim_one`,
  `Papers.arxiv_2201_06158.wellInside_infty_of_admissible`,
  `Papers.arxiv_2201_06158.open_domLambda_implies_open_ray_and_wellInside_euclid`,
  `Papers.arxiv_2201_06158.wellInside_of_tendsto_top_at_boundary`: criteria for `(b)` and `(c)`.
* `Papers.arxiv_2201_06158.coro_uniform_boundedness_case1`,
  `Papers.arxiv_2201_06158.coro_uniform_boundedness_case1_literal`,
  `Papers.arxiv_2201_06158.coro_uniform_boundedness_case2`,
  `Papers.arxiv_2201_06158.coro_uniform_boundedness_case2_literal`: global minimizer regularity.

## Source correspondence

* Section 4, Theorem 4.1: `gronwall_state_bound`, `uniform_boundedness_finite`,
  `uniform_boundedness_finite_literal`, `uniform_boundedness_extended`.
* Section 4, Remark 4.2: `uniform_boundedness_indicator_of_bounded`.
* Section 4, Remark 4.3: `wellInside_control_of_open_ray_dim_one`,
  `wellInside_infty_of_admissible`, `open_domLambda_implies_open_ray_and_wellInside_euclid`,
  `wellInside_of_tendsto_top_at_boundary`.
* Section 4, Remark 4.4: `uniform_boundedness_finite_explicit`,
  `uniform_boundedness_finite_explicit_literal`.
* Section 4, Corollary 4.5: `coro_uniform_boundedness_case1`,
  `coro_uniform_boundedness_case1_literal`, `coro_uniform_boundedness_case2`,
  `coro_uniform_boundedness_case2_literal`.

## Formalization notes

* Section 2.2, Condition `(S)`: `uniform_boundedness_finite_explicit_literal`,
  `uniform_boundedness_finite_literal`, `coro_uniform_boundedness_case1_literal`, and
  `coro_uniform_boundedness_case2_literal` use the literal Condition `(S)` without domain
  propagation (`ConditionSLiteralWitness` / `ConditionHLiteral`), whereas
  `uniform_boundedness_extended` uses domain-propagating `ConditionSWitness`.
* Section 4, Remark 4.3 (first bullet): open rays imply `0 < distChi .control` only in control
  dimension $m = 1$ with $u \neq 0$ (`wellInside_control_of_open_ray_dim_one`).
* Section 4, Corollary 4.5, Case (1): `coro_uniform_boundedness_case1` and
  `coro_uniform_boundedness_case1_literal` inherit the sharp lower-boundedness hypothesis on $g$
  over $\mathcal{S}$.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology OptimalControl
open scoped ENNReal NNReal

namespace Papers.arxiv_2201_06158

section Helpers

variable {n m : ℕ}

private lemma state_bound_const_nonneg {t₀ T α d θ B δ_star : ℝ}
    (ht₀T : t₀ ≤ T) (hα : 0 < α) (hd : 0 ≤ d) (hθ : 0 ≤ θ) (hB : 0 ≤ B) (hδ_star : 0 ≤ δ_star)
    (x_star : EuclideanSpace ℝ (Fin n)) :
    let R : ℝ := (B + d * (T - t₀)) / α
    let K : ℝ := ‖x_star‖ + δ_star + θ * R * Real.exp (R * θ) * (‖x_star‖ + δ_star + 1)
    0 ≤ R ∧ 0 ≤ K := by
  have hTt₀ : 0 ≤ T - t₀ := sub_nonneg.mpr ht₀T
  exact ⟨by positivity, by positivity⟩

private lemma ae_fin_of_neg_lt_top {t T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {x : EuclideanSpace ℝ (Fin n)}
    {y_star : ℝ → EuclideanSpace ℝ (Fin n)} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    (hnb : ∀ s y w, Λ s y w ≠ ⊥) (hmeas : LebesgueBorelMeasurable Λ)
    (hg_bot : ∀ z : EuclideanSpace ℝ (Fin n), g z ≠ ⊥)
    (hadm : IsBolzaAdmissible t T Λ b U S g x y_star u_star)
    (hneg_lt : ∫⁻ s in Icc t T, (-Λ s (y_star s) (u_star s)).toENNReal ∂volume < ⊤) :
    ∀ᵐ s ∂volume.restrict (Icc t T), Λ s (y_star s) (u_star s) < ⊤ := by
  rcases (isBolzaAdmissible_iff t T Λ b U S g x y_star u_star).mp hadm with
    ⟨hy_w11, hu_meas, _, _, _, _, hcost_lt⟩
  have hint_lt : erealSetIntegral (fun s ↦ Λ s (y_star s) (u_star s)) t T < ⊤ := by
    rw [bolzaCost_def] at hcost_lt
    by_contra! htop
    rw [top_le_iff.mp htop, EReal.top_add_of_ne_bot (hg_bot (y_star T))] at hcost_lt
    exact lt_irrefl ⊤ hcost_lt
  exact (erealSetIntegral_lt_top_implies_integrableOn
    (aeMeasurable_comp_pair hmeas hy_w11.continuousOn hu_meas)
    (Filter.Eventually.of_forall fun s ↦ hnb s (y_star s) (u_star s)) hneg_lt hint_lt).1

private lemma gronwall_state_bound_of_integral_norm_le {t T θ R δ_star : ℝ}
    {x_star x : EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {y_star : ℝ → EuclideanSpace ℝ (Fin n)} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    (htT : t ≤ T) (hθ : 0 ≤ θ) (hb_lg : ∀ z, ‖b z‖ ≤ θ * (1 + ‖z‖))
    (hδ_star : 0 ≤ δ_star) (hx : x ∈ Metric.closedBall x_star δ_star)
    (hy_w11 : MemW11 t T y_star)
    (hy_deriv : ∀ᵐ s ∂volume.restrict (Icc t T), deriv y_star s = b (y_star s) (u_star s))
    (hy_t : y_star t = x)
    (hu_int : IntegrableOn (fun s ↦ ‖u_star s‖) (Icc t T) volume)
    (hR_nn : 0 ≤ R) (hRu : (∫ s in Icc t T, ‖u_star s‖ ∂volume) ≤ R) :
    ∀ s ∈ Icc t T,
      ‖y_star s‖ ≤ ‖x_star‖ + δ_star + θ * R * Real.exp (R * θ) * (‖x_star‖ + δ_star + 1) := by
  have hx_norm : ‖x‖ ≤ ‖x_star‖ + δ_star := by
    have h1 : ‖x - x_star‖ ≤ δ_star := dist_eq_norm x x_star ▸ Metric.mem_closedBall.mp hx
    have h2 := norm_add_le (x - x_star) x_star
    rw [sub_add_cancel] at h2; linarith
  rcases htT.eq_or_lt with rfl | htT_lt
  · intro s hs
    rw [le_antisymm hs.2 hs.1, hy_t]
    linarith [show 0 ≤ θ * R * Real.exp (R * θ) * (‖x_star‖ + δ_star + 1) by positivity]
  · have hy_ac : AbsolutelyContinuousOnInterval y_star t T :=
      ((memW11_iff t T y_star).mp hy_w11).1
    let ψ : ℝ → ℝ := fun s ↦ 1 + ‖x‖ + ‖y_star s - x‖
    have hψ_nn : 0 ≤ᵐ[volume.restrict (Ioo t T)] ψ :=
      Filter.Eventually.of_forall fun s ↦ by dsimp [ψ]; positivity
    have hψ_cont : ContinuousOn ψ (Icc t T) :=
      continuousOn_const.add ((hy_w11.continuousOn.sub continuousOn_const).norm)
    obtain ⟨M_ψ, hM_ψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont
    have hψ_bdd : ∃ M, ∀ᵐ s ∂volume.restrict (Ioo t T), ψ s ≤ M :=
      ⟨M_ψ, (ae_restrict_iff' measurableSet_Ioo).mpr <| Filter.Eventually.of_forall fun s hs ↦
        (le_abs_self _).trans (hM_ψ s (Ioo_subset_Icc_self hs))⟩
    let w : ℝ → ℝ := fun r ↦ θ * ‖u_star r‖
    have hψ_ineq : ∀ s ∈ Icc t T, ψ s ≤ (1 + ‖x‖) + ∫ r in Ioo t s, w r * ψ r := by
      intro s hs
      have hsub : uIcc t s ⊆ uIcc t T := by
        rw [uIcc_of_le hs.1, uIcc_of_le htT_lt.le]; exact Icc_subset_Icc_right hs.2
      have hftc : ∫ r in t..s, deriv y_star r = y_star s - x := by
        simpa [hy_t] using (hy_ac.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
      have hsub_icc : Icc t s ⊆ Icc t T := Icc_subset_Icc_right hs.2
      have hwy_int : IntegrableOn (fun r ↦ w r * ψ r) (Icc t s) volume := by
        refine ((hu_int.mono_set hsub_icc).const_mul (θ * max 0 M_ψ)).mono'
          (((hu_int.mono_set hsub_icc).const_mul θ).aestronglyMeasurable.mul
            ((hψ_cont.mono hsub_icc).aestronglyMeasurable measurableSet_Icc)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        have hψr_le : ψ r ≤ max 0 M_ψ :=
          (le_abs_self _).trans ((hM_ψ r (hsub_icc hr)).trans (le_max_right 0 M_ψ))
        have hwnn : 0 ≤ w r := by dsimp [w]; positivity
        rw [Real.norm_of_nonneg (mul_nonneg hwnn (by dsimp [ψ]; positivity))]
        exact (mul_le_mul_of_nonneg_left hψr_le hwnn).trans_eq (by dsimp [w]; ring)
      have h1 : ‖∫ r in t..s, deriv y_star r‖ ≤ ∫ r in t..s, w r * ψ r := by
        refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
        refine intervalIntegral.integral_mono_ae_restrict hs.1
          (hy_ac.mono hsub).intervalIntegrable_deriv_of_finiteDimensional.norm
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr hwy_int) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_icc hy_deriv] with r hr_d
        rw [hr_d]
        have h_y : 1 + ‖y_star r‖ ≤ ψ r := by
          dsimp [ψ]; linarith [norm_sub_norm_le (y_star r) x, norm_sub_rev (y_star r) x]
        have h1' : ‖b (y_star r)‖ * ‖u_star r‖ ≤ (θ * ψ r) * ‖u_star r‖ :=
          mul_le_mul_of_nonneg_right ((hb_lg (y_star r)).trans
            (mul_le_mul_of_nonneg_left h_y hθ)) (norm_nonneg _)
        exact (ContinuousLinearMap.le_opNorm (b (y_star r)) (u_star r)).trans
          (h1'.trans_eq (by dsimp [w]; ring))
      rw [hftc, intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo] at h1
      dsimp [ψ]; linarith
    have hgron := ae_le_mul_exp_of_ae_le_add_setIntegral (by positivity : 0 ≤ 1 + ‖x‖)
      hψ_nn hψ_bdd ((hu_int.mono_set Ioo_subset_Icc_self).const_mul θ)
      ((ae_restrict_iff' measurableSet_Ioo).mpr <|
        Filter.Eventually.of_forall fun s hs ↦ hψ_ineq s (Ioo_subset_Icc_self hs))
    have hae_bound : ∀ᵐ s ∂volume.restrict (Ioo t T),
        ψ s ≤ (1 + ‖x‖) * Real.exp (R * θ) := by
      filter_upwards [hgron, ae_restrict_mem measurableSet_Ioo] with s hs_g hsI
      refine hs_g.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      have hmax_eq : ∫ r in Ioo t s, max (w r) 0 = ∫ r in Ioo t s, w r :=
        setIntegral_congr_fun measurableSet_Ioo fun r _ ↦
          max_eq_left (mul_nonneg hθ (norm_nonneg _))
      have hsub_ioo : Ioo t s ⊆ Icc t T :=
        Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hsI.2.le)
      have hint_le : ∫ r in Ioo t s, w r ≤ ∫ r in Icc t T, w r :=
        setIntegral_mono_set (hu_int.const_mul θ)
          (Filter.Eventually.of_forall fun r ↦ mul_nonneg hθ (norm_nonneg _))
          hsub_ioo.eventuallySubset
      rw [hmax_eq]
      calc ∫ r in Ioo t s, w r ≤ θ * ∫ r in Icc t T, ‖u_star r‖ :=
            hint_le.trans_eq (integral_const_mul θ (fun r ↦ ‖u_star r‖))
        _ ≤ θ * R := mul_le_mul_of_nonneg_left hRu hθ
        _ = R * θ := mul_comm θ R
    have hψ_all : ∀ s ∈ Icc t T, ψ s ≤ (1 + ‖x‖) * Real.exp (R * θ) := by
      intro s hs
      by_contra! hlt
      obtain ⟨δ, _, hball⟩ := Metric.continuousWithinAt_iff.mp (hψ_cont s hs)
        ((ψ s - (1 + ‖x‖) * Real.exp (R * θ)) / 2) (by linarith)
      let J : Set ℝ := Ioo (max t (s - δ)) (min T (s + δ))
      have hltm : max t (s - δ) < min T (s + δ) := by
        simp only [lt_min_iff, max_lt_iff]
        exact ⟨⟨htT_lt, by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith⟩⟩
      have hsub_Ioo : J ⊆ Ioo t T := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
      have h_ex_pt : ∃ z ∈ J, ψ z ≤ (1 + ‖x‖) * Real.exp (R * θ) := by
        by_contra hnone
        push Not at hnone
        have hvol0 : volume J = 0 := by
          have hae := ae_iff.mp (hae_bound.mono fun z hz hm ↦ not_le_of_gt (hnone z hm) hz)
          rw [show {z | ¬ z ∉ J} = J by ext; simp only [mem_ofPred_eq, not_not],
            Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub_Ioo] at hae
          exact hae
        exact (Real.volume_Ioo ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hltm)).ne' hvol0
      obtain ⟨z, hz, hz_le⟩ := h_ex_pt
      have hdist : dist z s < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hz.2, min_le_right T (s + δ)],
          by linarith [hz.1, le_max_right t (s - δ)]⟩
      have hball_z := hball (Ioo_subset_Icc_self (hsub_Ioo hz)) hdist
      rw [Real.dist_eq, abs_lt] at hball_z; linarith
    intro s hs
    have h_exp : Real.exp (R * θ) - 1 ≤ (R * θ) * Real.exp (R * θ) := by
      have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(R * θ)))
        (Real.exp_pos (R * θ)).le
      rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1; linarith
    have h1 : ‖y_star s - x‖ ≤ (1 + ‖x‖) * (Real.exp (R * θ) - 1) := by
      have := hψ_all s hs; dsimp [ψ] at this; linarith
    have hdiff : ‖y_star s - x‖ ≤ θ * R * Real.exp (R * θ) * (‖x_star‖ + δ_star + 1) := by
      have h2 := mul_le_mul_of_nonneg_left h_exp (by positivity : 0 ≤ 1 + ‖x‖)
      have h3 := mul_le_mul_of_nonneg_right (by linarith : 1 + ‖x‖ ≤ ‖x_star‖ + δ_star + 1)
        (by positivity : 0 ≤ R * θ * Real.exp (R * θ))
      exact (h1.trans h2).trans (h3.trans_eq (by ring))
    have htr := norm_add_le (y_star s - x) x
    rw [sub_add_cancel] at htr; linarith

private lemma lipschitzOnWith_trajectory_of_ae_norm_le {t T θ K M : ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {y_star : ℝ → EuclideanSpace ℝ (Fin n)} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    (htT : t ≤ T) (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hb_lg : ∀ z, ‖b z‖ ≤ θ * (1 + ‖z‖)) (hy_w11 : MemW11 t T y_star)
    (hy_deriv : ∀ᵐ s ∂volume.restrict (Icc t T), deriv y_star s = b (y_star s) (u_star s))
    (hy_K : ∀ s ∈ Icc t T, ‖y_star s‖ ≤ K)
    (hu_M : ∀ᵐ s ∂volume.restrict (Icc t T), ‖u_star s‖ ≤ M) :
    LipschitzOnWith (Real.toNNReal (θ * (1 + K) * M)) y_star (Icc t T) := by
  have hy_ac : AbsolutelyContinuousOnInterval y_star t T :=
    ((memW11_iff t T y_star).mp hy_w11).1
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s₁ hs₁ s₂ hs₂
  wlog hs12 : s₁ ≤ s₂ generalizing s₁ s₂
  · rw [dist_comm, dist_comm s₁ s₂]
    exact this s₂ hs₂ s₁ hs₁ (le_of_not_ge hs12)
  have hsub : uIcc s₁ s₂ ⊆ uIcc t T :=
    uIcc_subset_uIcc (by rw [uIcc_of_le htT]; exact hs₁) (by rw [uIcc_of_le htT]; exact hs₂)
  have hftc : ∫ r in s₁..s₂, deriv y_star r = y_star s₂ - y_star s₁ :=
    (hy_ac.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
  have hnorm_le : ‖y_star s₂ - y_star s₁‖ ≤ ∫ _ in s₁..s₂, (θ * (1 + K) * M) := by
    rw [← hftc]
    refine (intervalIntegral.norm_integral_le_integral_norm hs12).trans ?_
    refine intervalIntegral.integral_mono_ae_restrict hs12
      (hy_ac.mono hsub).intervalIntegrable_deriv_of_finiteDimensional.norm
      intervalIntegrable_const ?_
    have hsub_icc : Icc s₁ s₂ ⊆ Icc t T := Icc_subset_Icc hs₁.1 hs₂.2
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_icc hy_deriv,
      ae_restrict_of_ae_restrict_of_subset hsub_icc hu_M,
      ae_restrict_mem measurableSet_Icc] with r hrd hru hrI
    rw [hrd]
    have h_y : 1 + ‖y_star r‖ ≤ 1 + K := by linarith [hy_K r (hsub_icc hrI)]
    have h1 : ‖b (y_star r)‖ * ‖u_star r‖ ≤ (θ * (1 + K)) * M :=
      mul_le_mul ((hb_lg (y_star r)).trans (mul_le_mul_of_nonneg_left h_y hθ))
        hru (norm_nonneg _) (by positivity)
    exact (ContinuousLinearMap.le_opNorm (b (y_star r)) (u_star r)).trans
      (h1.trans_eq (by ring))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hnorm_le
  rw [dist_eq_norm, norm_sub_rev, Real.dist_eq, abs_sub_comm s₁ s₂,
    abs_of_nonneg (sub_nonneg.mpr hs12), Real.coe_toNNReal _ (by positivity)]
  linarith

private lemma neg_sub_le_integral_abs_uIoc {t T τ s : ℝ} {p : ℝ → ℝ}
    (hp_ac : AbsolutelyContinuousOnInterval p t T) (hτI : τ ∈ Icc t T) (hsI : s ∈ Icc t T)
    (htT : t ≤ T) :
    p τ - p s ≤ ∫ r in uIoc τ s, |deriv p r| := by
  have hsub_uIcc : uIcc τ s ⊆ uIcc t T :=
    uIcc_subset_uIcc (by rw [uIcc_of_le htT]; exact hτI) (by rw [uIcc_of_le htT]; exact hsI)
  have hftc : ∫ r in τ..s, deriv p r = p s - p τ :=
    (hp_ac.mono hsub_uIcc).integral_deriv_eq_sub_of_finiteDimensional
  rcases le_total τ s with hτs | hsτ
  · have h1 : p τ - p s ≤ |∫ r in τ..s, deriv p r| := by
      rw [hftc, ← neg_sub]; exact neg_le_abs _
    have h2 : |∫ r in τ..s, deriv p r| ≤ ∫ r in τ..s, |deriv p r| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := deriv p) hτs
    rw [uIoc_of_le hτs, ← intervalIntegral.integral_of_le hτs]; exact h1.trans h2
  · have h1 : p τ - p s ≤ |∫ r in s..τ, deriv p r| := by
      rw [intervalIntegral.integral_symm, hftc, neg_sub]; exact le_abs_self _
    have h2 : |∫ r in s..τ, deriv p r| ≤ ∫ r in s..τ, |deriv p r| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := deriv p) hsτ
    rw [uIoc_comm, uIoc_of_le hsτ, ← intervalIntegral.integral_of_le hsτ]; exact h1.trans h2

private theorem uniform_control_bound_of_duBoisReymond {t₀ T t δ α d θ K B κ A νbar c : ℝ}
    {γ : ℝ → ℝ} {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {x : EuclideanSpace ℝ (Fin n)}
    {y_star : ℝ → EuclideanSpace ℝ (Fin n)} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {χ : DistKind}
    (ht₀t : t₀ ≤ t) (htδ : t ≤ δ) (hδT : δ < T)
    (hnb : ∀ s y w, Λ s y w ≠ ⊥) (hmeas : LebesgueBorelMeasurable Λ)
    (hθ : 0 ≤ θ) (hb_lg : ∀ z, ‖b z‖ ≤ θ * (1 + ‖z‖))
    (hlg : HasLinearGrowthBelow t₀ T Λ U α d) (hB : 0 ≤ B)
    (hadm : IsBolzaAdmissible t T Λ b U S g x y_star u_star)
    (hintB : erealSetIntegral (fun s ↦ Λ s (y_star s) (u_star s)) t T ≤ (B : EReal))
    (hy_K : ∀ s ∈ Icc t T, ‖y_star s‖ ≤ K) (hK : 0 ≤ K)
    (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hγ : IntegrableOn γ (Icc t₀ T) volume)
    (hν : 0 < νbar) (hc : cParam δ T α d B < c)
    (hgap : ∀ ρ > 0,
      sSup (highPValues t₀ T Λ U K νbar) + (phiParam t₀ T κ A α d γ B : EReal) <
        sInf (lowPValues t₀ T Λ U χ K c ρ))
    (hc_well : ∀ᵐ s ∂volume.restrict (Icc t T),
      ∃ ρ_s > 0, ENNReal.ofReal ρ_s ≤ distChi Λ t₀ T χ (s, y_star s, u_star s))
    (p : ℝ → ℝ) (hp_w11 : MemW11 t T p)
    (hp_sub : ∀ᵐ s ∂volume.restrict (Icc t T), p s ∈ radialMuSubdiff Λ s (y_star s) (u_star s))
    (hp_deriv : ∀ᵐ s ∂volume.restrict (Icc t T),
      |deriv p s| ≤ κ * (Λ s (y_star s) (u_star s)).toReal + A * ‖u_star s‖ + γ s) :
    (∀ᵐ s ∂volume.restrict (Icc t T), ‖u_star s‖ ≤ νbar) ∧
      LipschitzOnWith (Real.toNNReal (θ * (1 + K) * νbar)) y_star (Icc t T) := by
  have htT : t < T := lt_of_le_of_lt htδ hδT
  have hα : 0 < α := ((hasLinearGrowthBelow_iff t₀ T Λ U α d).mp hlg).1
  have hc_t : cParam t T α d B < c := (cParam_le_cParam htδ hδT hα hB).trans_lt hc
  obtain ⟨hae_top, hintL, hint_u, _, hpos_set, hphi_le⟩ :=
    prop_role_phi_c ht₀t htT hnb hmeas hlg hκ hA hγ hadm hintB
  have hvol_pos : 0 < volume {τ ∈ Icc t T | ‖u_star τ‖ < c} := hpos_set c hc_t
  rcases (isBolzaAdmissible_iff t T Λ b U S g x y_star u_star).mp hadm with
    ⟨hy_w11, _, hy_deriv, _, hu_U, _, _⟩
  have hae_good : ∀ᵐ τ ∂volume, τ ∈ Icc t T →
      u_star τ ∈ U ∧ Λ τ (y_star τ) (u_star τ) < ⊤ ∧
        p τ ∈ radialMuSubdiff Λ τ (y_star τ) (u_star τ) ∧
        ∃ ρ_τ > 0, ENNReal.ofReal ρ_τ ≤ distChi Λ t₀ T χ (τ, y_star τ, u_star τ) :=
    (ae_restrict_iff' measurableSet_Icc).mp (hu_U.and (hae_top.and (hp_sub.and hc_well)))
  have hex_tau : ∃ τ ∈ Icc t T, ‖u_star τ‖ < c ∧ u_star τ ∈ U ∧
      Λ τ (y_star τ) (u_star τ) < ⊤ ∧ p τ ∈ radialMuSubdiff Λ τ (y_star τ) (u_star τ) ∧
      ∃ ρ_τ > 0, ENNReal.ofReal ρ_τ ≤ distChi Λ t₀ T χ (τ, y_star τ, u_star τ) := by
    by_contra hnone
    have hsub : {τ ∈ Icc t T | ‖u_star τ‖ < c} ⊆
        {τ | ¬ (τ ∈ Icc t T → u_star τ ∈ U ∧ Λ τ (y_star τ) (u_star τ) < ⊤ ∧
          p τ ∈ radialMuSubdiff Λ τ (y_star τ) (u_star τ) ∧
          ∃ ρ_τ > 0, ENNReal.ofReal ρ_τ ≤ distChi Λ t₀ T χ (τ, y_star τ, u_star τ))} := by
      rintro τ ⟨hτI, hτc⟩ himp; exact hnone ⟨τ, hτI, hτc, himp hτI⟩
    exact hvol_pos.ne' (le_antisymm ((measure_mono hsub).trans (ae_iff.mp hae_good).le) bot_le)
  obtain ⟨τ, hτI, hτc, hτU, hτ_fin, hτ_sub, ρ_τ, hρ_τ, hτ_dist⟩ := hex_tau
  have hpτ_low : sInf (lowPValues t₀ T Λ U χ K c ρ_τ) ≤ (p τ : EReal) :=
    sInf_le ((mem_lowPValues_iff t₀ T Λ U χ K c ρ_τ (p τ : EReal)).mpr
      ⟨τ, Icc_subset_Icc_left ht₀t hτI, y_star τ,
        by simpa [Metric.mem_closedBall] using hy_K τ hτI, u_star τ, hτU, hτc, hτ_fin,
        hτ_dist, p τ, hτ_sub, rfl⟩)
  have hp_ac : AbsolutelyContinuousOnInterval p t T := ((memW11_iff t T p).mp hp_w11).1
  have hp_int_abs : IntegrableOn (fun r ↦ |deriv p r|) (Icc t T) volume :=
    (memLp_one_iff_integrable.mp ((memW11_iff t T p).mp hp_w11).2).abs
  have hg_int : IntegrableOn
      (fun r ↦ κ * (Λ r (y_star r) (u_star r)).toReal + A * ‖u_star r‖ + γ r)
      (Icc t T) volume :=
    ((hintL.const_mul κ).add (hint_u.const_mul A)).add (hγ.mono_set (Icc_subset_Icc_left ht₀t))
  have hu_le_ae : ∀ᵐ s ∂volume.restrict (Icc t T), ‖u_star s‖ ≤ νbar := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hu_U, hae_top, hp_sub] with
      s hsI hsU hs_fin hs_sub
    by_contra! hν_lt
    have hps_high : (p s : EReal) ≤ sSup (highPValues t₀ T Λ U K νbar) :=
      le_sSup ((mem_highPValues_iff t₀ T Λ U K νbar (p s : EReal)).mpr
        ⟨s, Icc_subset_Icc_left ht₀t hsI, y_star s,
          by simpa [Metric.mem_closedBall] using hy_K s hsI, u_star s, hsU, hν_lt.le, hs_fin,
          p s, hs_sub, rfl⟩)
    have hsub_uIoc : uIoc τ s ⊆ Icc t T := by
      rw [uIoc_eq_union]
      exact union_subset (Ioc_subset_Icc_self.trans (Icc_subset_Icc hτI.1 hsI.2))
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc hsI.1 hτI.2))
    have hp_diff : p τ - p s ≤ phiParam t₀ T κ A α d γ B :=
      (neg_sub_le_integral_abs_uIoc hp_ac hτI hsI htT.le).trans
        ((setIntegral_mono_set hp_int_abs (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          hsub_uIoc.eventuallySubset).trans ((integral_mono_ae hp_int_abs hg_int hp_deriv).trans
            hphi_le))
    have hpτ_le : (p τ : EReal) ≤ (p s : EReal) + (phiParam t₀ T κ A α d γ B : EReal) := by
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
    exact not_lt_of_ge (hpτ_low.trans (hpτ_le.trans (add_le_add hps_high le_rfl)))
      (hgap ρ_τ hρ_τ)
  exact ⟨hu_le_ae, lipschitzOnWith_trajectory_of_ae_norm_le htT.le hθ hK hν.le hb_lg
    hy_w11 hy_deriv hy_K hu_le_ae⟩

end Helpers

section UniformBoundednessMain

variable {n m : ℕ}

/-- Uniform Grönwall bound on optimal state trajectories `y_star` over `[t, T]` depending only on
$B, \alpha, d, T - t_0, \theta, \delta_*, x_*$. -/
theorem gronwall_state_bound {t₀ T t α d θ B δ_star : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EReal}
    {x_star x : EuclideanSpace ℝ (Fin n)}
    {y_star : ℝ → EuclideanSpace ℝ (Fin n)} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    (ht₀t : t₀ ≤ t) (htT : t ≤ T) (hθ : 0 ≤ θ)
    (hb_lg : ∀ z : EuclideanSpace ℝ (Fin n), ‖b z‖ ≤ θ * (1 + ‖z‖))
    (hnb : ∀ s y w, Λ s y w ≠ ⊥) (hmeas : LebesgueBorelMeasurable Λ)
    (hlg : HasLinearGrowthBelow t₀ T Λ U α d) (hB : 0 ≤ B) (hδ_star : 0 ≤ δ_star)
    (hx : x ∈ Metric.closedBall x_star δ_star)
    (hadm : IsBolzaAdmissible t T Λ b U S g x y_star u_star)
    (hintB : erealSetIntegral (fun s ↦ Λ s (y_star s) (u_star s)) t T ≤ (B : EReal)) :
    (let R : ℝ := (B + d * (T - t₀)) / α
    let K : ℝ := ‖x_star‖ + δ_star + θ * R * Real.exp (R * θ) * (‖x_star‖ + δ_star + 1)
    0 ≤ R ∧ 0 ≤ K ∧ ∀ s ∈ Icc t T, ‖y_star s‖ ≤ K) := by
  rcases (hasLinearGrowthBelow_iff t₀ T Λ U α d).mp hlg with ⟨hα, hd, _⟩
  have hconst := state_bound_const_nonneg (ht₀t.trans htT) hα hd hθ hB hδ_star x_star
  refine ⟨hconst.1, hconst.2, ?_⟩
  rcases (isBolzaAdmissible_iff t T Λ b U S g x y_star u_star).mp hadm with
    ⟨hy_w11, _, hy_deriv, hy_t, _, _, _⟩
  rcases htT.eq_or_lt with rfl | htT_lt
  · exact gronwall_state_bound_of_integral_norm_le le_rfl hθ hb_lg hδ_star hx hy_w11
      hy_deriv hy_t (by simp [IntegrableOn]) hconst.1 (by simp [hconst.1])
  · obtain ⟨_, _, hint_u, hu_bound, _⟩ :=
      prop_role_phi_c ht₀t htT_lt hnb hmeas hlg le_rfl le_rfl integrableOn_zero hadm hintB
    have hRu : (∫ s in Icc t T, ‖u_star s‖ ∂volume) ≤ (B + d * (T - t₀)) / α := by
      have hTt : (T - t) * cParam t T α d B = (B + d * (T - t)) / α := by
        simp only [cParam_apply]; field_simp [hα.ne', (sub_pos.mpr htT_lt).ne']
      exact hu_bound.trans (hTt ▸ div_le_div_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left ht₀t T) hd)) hα.le)
    exact gronwall_state_bound_of_integral_norm_le htT hθ hb_lg hδ_star hx hy_w11
      hy_deriv hy_t hint_u hconst.1 hRu

/-- Explicit uniform control bound and equi-Lipschitz rank for finite-valued Lagrangians when a
specific Condition `(H_B^\delta(\chi))` threshold $\overline{\nu} > 0$ and $c > c_\delta(B)$
are given. -/
theorem uniform_boundedness_finite_explicit {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EReal}
    {θ α d κ A : ℝ} {γ : ℝ → ℝ} {ε_star δ B δ_star νbar c : ℝ}
    {x_star : EuclideanSpace ℝ (Fin n)} {χ : DistKind}
    (hb : BasicAssumptions t₀ T Λ b U S g θ α d)
    (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (hS : ConditionSWitness t₀ T Λ κ A γ ε_star)
    (hδ : δ ∈ Ico t₀ T) (hB : 0 ≤ B) (hδ_star : 0 ≤ δ_star)
    (hν : 0 < νbar) (hc : cParam δ T α d B < c)
    (hgap :
      let R : ℝ := (B + d * (T - t₀)) / α
      let K : ℝ := ‖x_star‖ + δ_star + θ * R * Real.exp (R * θ) * (‖x_star‖ + δ_star + 1)
      ∀ ρ > 0,
        sSup (highPValues t₀ T Λ U K νbar) + (phiParam t₀ T κ A α d γ B : EReal) <
          sInf (lowPValues t₀ T Λ U χ K c ρ)) :
    (let R : ℝ := (B + d * (T - t₀)) / α
    let K : ℝ := ‖x_star‖ + δ_star + θ * R * Real.exp (R * θ) * (‖x_star‖ + δ_star + 1)
    ∀ t ∈ Icc t₀ δ, ∀ x ∈ Metric.closedBall x_star δ_star,
      ∀ (y_star : ℝ → EuclideanSpace ℝ (Fin n)) (u_star : ℝ → EuclideanSpace ℝ (Fin m)),
        IsBolzaW11WeakMin t T Λ b U S g x y_star u_star →
        erealSetIntegral (fun s ↦ Λ s (y_star s) (u_star s)) t T ≤ (B : EReal) →
        (∀ᵐ s ∂volume.restrict (Icc t T), ‖u_star s‖ ≤ νbar) ∧
          (∀ s ∈ Icc t T, ‖y_star s‖ ≤ K) ∧
          LipschitzOnWith (Real.toNNReal (θ * (1 + K) * νbar)) y_star (Icc t T)) := by
  intro R K t ht x hx y_star u_star hmin hintB
  rcases (basicAssumptions_iff ..).mp hb with
    ⟨ht₀T, hnb, hmeas, _, hθ, hb_lg, _, hU, hg_bot, _, hlg, _⟩
  rcases (conditionSWitness_iff t₀ T Λ κ A γ ε_star).mp hS with ⟨hκ, hA, _, hγ, _⟩
  have hadm := ((isBolzaW11WeakMin_iff ..).mp hmin).1
  have htT : t < T := lt_of_le_of_lt ht.2 hδ.2
  obtain ⟨_, hK_nn, hy_K⟩ := gronwall_state_bound ht.1 htT.le hθ hb_lg hnb hmeas hlg hB
    hδ_star hx hadm hintB
  obtain ⟨p, hp_w11, hp_sub, hp_deriv⟩ := OptimalControl.duBoisReymond_bolza_of_finite ht₀T
    ⟨ht.1, htT.le⟩ hnb hfin hmeas hU hg_bot hlg (hS.to_literal_of_finite hfin) hmin
  have hc_well : ∀ᵐ s ∂volume.restrict (Icc t T),
      ∃ ρ_s > 0, ENNReal.ofReal ρ_s ≤ distChi Λ t₀ T χ (s, y_star s, u_star s) :=
    Filter.Eventually.of_forall fun s ↦
      ⟨1, zero_lt_one, by rw [distChi_eq_top_of_finite hfin χ]; exact le_top⟩
  have hcb := uniform_control_bound_of_duBoisReymond ht.1 ht.2 hδ.2 hnb hmeas hθ hb_lg hlg hB
    hadm hintB hy_K hK_nn hκ hA hγ hν hc hgap hc_well p hp_w11 hp_sub hp_deriv
  exact ⟨hcb.1, hy_K, hcb.2⟩

/-- **Uniform $L^\infty$ boundedness and equi-Lipschitz rank (finite-valued case)**:
under `BasicAssumptions`, everywhere finiteness of $\Lambda$ on $[t_0, T]$, and Growth Condition
`(H_B^\delta(\chi))`, all $W^{1,1}$-weak optimal pairs on $[t, T]$ with $t \in [t_0, \delta]$,
$x \in \overline{B}_{\delta_*}^n(x_*)$, and running cost at most $B$ share a uniform control
$L^\infty$ bound $\overline{\nu} > 0$, state bound $K_y \ge 0$, and Lipschitz rank $L_y \ge 0$. -/
theorem uniform_boundedness_finite {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EReal}
    {θ α d δ B δ_star : ℝ} {x_star : EuclideanSpace ℝ (Fin n)} {χ : DistKind}
    (hb : BasicAssumptions t₀ T Λ b U S g θ α d)
    (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (hδ : δ ∈ Ico t₀ T) (hB : 0 ≤ B) (hδ_star : 0 ≤ δ_star)
    (hH : ConditionH t₀ T Λ U α d B δ χ) :
    ∃ (νbar K_y L_y : ℝ), 0 < νbar ∧ 0 ≤ K_y ∧ 0 ≤ L_y ∧
      ∀ t ∈ Icc t₀ δ, ∀ x ∈ Metric.closedBall x_star δ_star,
        ∀ (y_star : ℝ → EuclideanSpace ℝ (Fin n)) (u_star : ℝ → EuclideanSpace ℝ (Fin m)),
          IsBolzaW11WeakMin t T Λ b U S g x y_star u_star →
          erealSetIntegral (fun s ↦ Λ s (y_star s) (u_star s)) t T ≤ (B : EReal) →
          (∀ᵐ s ∂volume.restrict (Icc t T), ‖u_star s‖ ≤ νbar) ∧
            (∀ s ∈ Icc t T, ‖y_star s‖ ≤ K_y) ∧
            LipschitzOnWith (Real.toNNReal L_y) y_star (Icc t T) := by
  rcases (basicAssumptions_iff ..).mp hb with ⟨ht₀T, _, _, _, hθ, _, _, _, _, _, hlg, _⟩
  rcases (hasLinearGrowthBelow_iff t₀ T Λ U α d).mp hlg with ⟨hα, hd, _⟩
  rcases (conditionH_iff ..).mp hH with ⟨κ, A, γ, ε_star, hHw⟩
  rcases (conditionHWitness_iff ..).mp hHw with ⟨hS, hH_gap⟩
  set R : ℝ := (B + d * (T - t₀)) / α
  set K_y : ℝ := ‖x_star‖ + δ_star + θ * R * Real.exp (R * θ) * (‖x_star‖ + δ_star + 1)
  have hK_nn : 0 ≤ K_y := (state_bound_const_nonneg ht₀T.le hα hd hθ hB hδ_star x_star).2
  obtain ⟨νbar, hν, c, hc, hgap⟩ := hH_gap K_y hK_nn
  exact ⟨νbar, K_y, θ * (1 + K_y) * νbar, hν, hK_nn, by positivity,
    uniform_boundedness_finite_explicit hb hfin hS hδ hB hδ_star hν hc hgap⟩

/-- Literal-`(S)` variant of `uniform_boundedness_finite_explicit` for finite-valued Lagrangians
(without domain propagation in Condition `(S)`). -/
theorem uniform_boundedness_finite_explicit_literal {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EReal}
    {θ α d κ A : ℝ} {γ : ℝ → ℝ} {ε_star δ B δ_star νbar c : ℝ}
    {x_star : EuclideanSpace ℝ (Fin n)} {χ : DistKind}
    (hb : BasicAssumptions t₀ T Λ b U S g θ α d)
    (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (hS : ConditionSLiteralWitness t₀ T Λ κ A γ ε_star)
    (hδ : δ ∈ Ico t₀ T) (hB : 0 ≤ B) (hδ_star : 0 ≤ δ_star)
    (hν : 0 < νbar) (hc : cParam δ T α d B < c)
    (hgap :
      let R : ℝ := (B + d * (T - t₀)) / α
      let K : ℝ := ‖x_star‖ + δ_star + θ * R * Real.exp (R * θ) * (‖x_star‖ + δ_star + 1)
      ∀ ρ > 0,
        sSup (highPValues t₀ T Λ U K νbar) + (phiParam t₀ T κ A α d γ B : EReal) <
          sInf (lowPValues t₀ T Λ U χ K c ρ)) :
    (let R : ℝ := (B + d * (T - t₀)) / α
    let K : ℝ := ‖x_star‖ + δ_star + θ * R * Real.exp (R * θ) * (‖x_star‖ + δ_star + 1)
    ∀ t ∈ Icc t₀ δ, ∀ x ∈ Metric.closedBall x_star δ_star,
      ∀ (y_star : ℝ → EuclideanSpace ℝ (Fin n)) (u_star : ℝ → EuclideanSpace ℝ (Fin m)),
        IsBolzaW11WeakMin t T Λ b U S g x y_star u_star →
        erealSetIntegral (fun s ↦ Λ s (y_star s) (u_star s)) t T ≤ (B : EReal) →
        (∀ᵐ s ∂volume.restrict (Icc t T), ‖u_star s‖ ≤ νbar) ∧
          (∀ s ∈ Icc t T, ‖y_star s‖ ≤ K) ∧
          LipschitzOnWith (Real.toNNReal (θ * (1 + K) * νbar)) y_star (Icc t T)) :=
  uniform_boundedness_finite_explicit hb hfin
    ((conditionSWitness_iff_literal_of_finite hfin κ A γ ε_star).mpr hS)
    hδ hB hδ_star hν hc hgap

/-- Literal-`(S)` variant of `uniform_boundedness_finite` matching the finite-valued Theorem 4.1
under `ConditionHLiteral` directly (without domain propagation in Condition `(S)`). -/
theorem uniform_boundedness_finite_literal {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EReal}
    {θ α d δ B δ_star : ℝ} {x_star : EuclideanSpace ℝ (Fin n)} {χ : DistKind}
    (hb : BasicAssumptions t₀ T Λ b U S g θ α d)
    (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (hδ : δ ∈ Ico t₀ T) (hB : 0 ≤ B) (hδ_star : 0 ≤ δ_star)
    (hH : ConditionHLiteral t₀ T Λ U α d B δ χ) :
    ∃ (νbar K_y L_y : ℝ), 0 < νbar ∧ 0 ≤ K_y ∧ 0 ≤ L_y ∧
      ∀ t ∈ Icc t₀ δ, ∀ x ∈ Metric.closedBall x_star δ_star,
        ∀ (y_star : ℝ → EuclideanSpace ℝ (Fin n)) (u_star : ℝ → EuclideanSpace ℝ (Fin m)),
          IsBolzaW11WeakMin t T Λ b U S g x y_star u_star →
          erealSetIntegral (fun s ↦ Λ s (y_star s) (u_star s)) t T ≤ (B : EReal) →
          (∀ᵐ s ∂volume.restrict (Icc t T), ‖u_star s‖ ≤ νbar) ∧
            (∀ s ∈ Icc t T, ‖y_star s‖ ≤ K_y) ∧
            LipschitzOnWith (Real.toNNReal L_y) y_star (Icc t T) :=
  uniform_boundedness_finite hb hfin hδ hB hδ_star
    ((conditionH_iff_literal_of_finite hfin U α d B δ χ).mpr hH)

/-- **Uniform $L^\infty$ boundedness and equi-Lipschitz rank (extended-valued case)**:
under `BasicAssumptions`, Growth Condition `(H_B^\delta(\chi))`, open radial effective domains,
and a.e. well-inside membership `(c)` along $(y_*, u_*)$ w.r.t. $\mathrm{dist}_\chi$ (strictly
generalizing the paper statement by omitting the unused lower-semicontinuity assumption `(a)`),
all $W^{1,1}$-weak optimal pairs on $[t, T]$ with $t \in [t_0, \delta]$,
$x \in \overline{B}_{\delta_*}^n(x_*)$, and running cost at most $B$ share a uniform control
$L^\infty$ bound $\overline{\nu} > 0$, state bound $K_y \ge 0$, and Lipschitz rank $L_y \ge 0$. -/
theorem uniform_boundedness_extended {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EReal}
    {θ α d δ B δ_star : ℝ} {x_star : EuclideanSpace ℝ (Fin n)} {χ : DistKind}
    (hb : BasicAssumptions t₀ T Λ b U S g θ α d)
    (hδ : δ ∈ Ico t₀ T) (hB : 0 ≤ B) (hδ_star : 0 ≤ δ_star)
    (hH : ConditionH t₀ T Λ U α d B δ χ)
    (hb_open : ∀ s ∈ Icc t₀ T, ∀ (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
      Λ s y u < ⊤ → IsOpen {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤}) :
    ∃ (νbar K_y L_y : ℝ), 0 < νbar ∧ 0 ≤ K_y ∧ 0 ≤ L_y ∧
      ∀ t ∈ Icc t₀ δ, ∀ x ∈ Metric.closedBall x_star δ_star,
        ∀ (y_star : ℝ → EuclideanSpace ℝ (Fin n)) (u_star : ℝ → EuclideanSpace ℝ (Fin m)),
          IsBolzaW11WeakMin t T Λ b U S g x y_star u_star →
          erealSetIntegral (fun s ↦ Λ s (y_star s) (u_star s)) t T ≤ (B : EReal) →
          (∀ᵐ s ∂volume.restrict (Icc t T),
            ∃ ρ_s > 0, ENNReal.ofReal ρ_s ≤ distChi Λ t₀ T χ (s, y_star s, u_star s)) →
          (∀ᵐ s ∂volume.restrict (Icc t T), ‖u_star s‖ ≤ νbar) ∧
            (∀ s ∈ Icc t T, ‖y_star s‖ ≤ K_y) ∧
            LipschitzOnWith (Real.toNNReal L_y) y_star (Icc t T) := by
  rcases (basicAssumptions_iff ..).mp hb with
    ⟨ht₀T, hnb, hmeas, _, hθ, hb_lg, _, hU, hg_bot, _, hlg, _⟩
  rcases (hasLinearGrowthBelow_iff t₀ T Λ U α d).mp hlg with ⟨hα, hd, _⟩
  rcases (conditionH_iff ..).mp hH with ⟨κ, A, γ, ε_star, hHw⟩
  rcases (conditionHWitness_iff ..).mp hHw with ⟨hS, hH_gap⟩
  rcases (conditionSWitness_iff t₀ T Λ κ A γ ε_star).mp hS with ⟨hκ, hA, _, hγ, _⟩
  set R : ℝ := (B + d * (T - t₀)) / α
  set K_y : ℝ := ‖x_star‖ + δ_star + θ * R * Real.exp (R * θ) * (‖x_star‖ + δ_star + 1)
  have hK_nn : 0 ≤ K_y := (state_bound_const_nonneg ht₀T.le hα hd hθ hB hδ_star x_star).2
  obtain ⟨νbar, hν, c, hc, hgap⟩ := hH_gap K_y hK_nn
  refine ⟨νbar, K_y, θ * (1 + K_y) * νbar, hν, hK_nn, by positivity,
    fun t ht x hx y_star u_star hmin hintB hc_well ↦ ?_⟩
  have hadm := ((isBolzaW11WeakMin_iff ..).mp hmin).1
  have htT : t < T := lt_of_le_of_lt ht.2 hδ.2
  obtain ⟨_, _, hy_K⟩ := gronwall_state_bound ht.1 htT.le hθ hb_lg hnb hmeas hlg hB
    hδ_star hx hadm hintB
  obtain ⟨p, hp_w11, hp_sub, hp_deriv⟩ := OptimalControl.duBoisReymond_bolza ht₀T
    ⟨ht.1, htT.le⟩ hnb hmeas hU hg_bot hlg hS hb_open hmin
  have hcb := uniform_control_bound_of_duBoisReymond ht.1 ht.2 hδ.2 hnb hmeas hθ hb_lg hlg hB
    hadm hintB hy_K hK_nn hκ hA hγ hν hc hgap hc_well p hp_w11 hp_sub hp_deriv
  exact ⟨hcb.1, hy_K, hcb.2⟩

/-- Indicator Lagrangian of a bounded Borel-measurable control set $U_0 \subseteq \{u : \|u\| \le
M\}$ ($M > 0$): without assuming lower semicontinuity or ray openness, $p \equiv 0$ satisfies the
Du Bois--Reymond inclusion and derivative bound a.e., and every admissible pair satisfies $\|u_*\|
\le M$ a.e. with uniform state bound and Lipschitz rank depending only on $M, T - t_0, \theta,
\delta_*, x_*$. -/
theorem uniform_boundedness_indicator_of_bounded {t₀ T : ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EReal}
    {θ δ δ_star M : ℝ} {x_star : EuclideanSpace ℝ (Fin n)}
    {U₀ : Set (EuclideanSpace ℝ (Fin m))}
    (hU₀_meas : MeasurableSet U₀) (hM : 0 < M) (hU₀_bd : ∀ u ∈ U₀, ‖u‖ ≤ M)
    (hδ : δ ∈ Ico t₀ T) (hδ_star : 0 ≤ δ_star)
    (hθ : 0 ≤ θ) (hb_lg : ∀ z : EuclideanSpace ℝ (Fin n), ‖b z‖ ≤ θ * (1 + ‖z‖))
    (hg_bot : ∀ z : EuclideanSpace ℝ (Fin n), g z ≠ ⊥) :
    (let Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal :=
      fun _ _ u ↦ @ite EReal (u ∈ U₀) (Classical.propDecidable _) (0 : EReal) ⊤
    let R_ind : ℝ := M * (T - t₀)
    let K_ind : ℝ :=
      ‖x_star‖ + δ_star + θ * R_ind * Real.exp (R_ind * θ) * (‖x_star‖ + δ_star + 1)
    let p : ℝ → ℝ := fun _ ↦ (0 : ℝ)
    0 ≤ K_ind ∧
      ∀ t ∈ Icc t₀ δ, ∀ x ∈ Metric.closedBall x_star δ_star,
        ∀ (y_star : ℝ → EuclideanSpace ℝ (Fin n)) (u_star : ℝ → EuclideanSpace ℝ (Fin m)),
          IsBolzaAdmissible t T Λ b U S g x y_star u_star →
          MemW11 t T p ∧
            (∀ᵐ s ∂volume.restrict (Icc t T), p s ∈ radialMuSubdiff Λ s (y_star s) (u_star s)) ∧
            (∀ᵐ s ∂volume.restrict (Icc t T), |deriv p s| ≤ 0) ∧
            (∀ᵐ s ∂volume.restrict (Icc t T), ‖u_star s‖ ≤ M) ∧
            (∀ s ∈ Icc t T, ‖y_star s‖ ≤ K_ind) ∧
            LipschitzOnWith (Real.toNNReal (θ * (1 + K_ind) * M)) y_star (Icc t T)) := by
  classical
  intro Λ R_ind K_ind p
  have hTt₀ : 0 ≤ T - t₀ := sub_nonneg.mpr (hδ.1.trans hδ.2.le)
  have hR_nn : 0 ≤ R_ind := mul_nonneg hM.le hTt₀
  have hK_nn : 0 ≤ K_ind := by dsimp [K_ind]; positivity
  refine ⟨hK_nn, fun t ht x hx y_star u_star hadm ↦ ?_⟩
  rcases (isBolzaAdmissible_iff t T Λ b U S g x y_star u_star).mp hadm with
    ⟨hy_w11, hu_meas, hy_deriv, hy_t, _, _, _⟩
  have hp_w11 : MemW11 t T p := by
    rw [memW11_iff]
    refine ⟨(LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
    simp only [p, deriv_const']; exact MemLp.zero
  have hp_deriv : ∀ᵐ s ∂volume.restrict (Icc t T), |deriv p s| ≤ 0 :=
    Filter.Eventually.of_forall fun _ ↦ by simp [p]
  have hmeas_Λ : LebesgueBorelMeasurable Λ :=
    lebesgueBorelMeasurable_of_measurable (by
      dsimp only [Λ]
      exact Measurable.ite (hU₀_meas.preimage continuous_snd.snd.measurable)
        measurable_const measurable_const)
  have hnb : ∀ s y w, Λ s y w ≠ ⊥ := fun _ _ _ ↦ by
    dsimp only [Λ]; split_ifs <;> [exact EReal.coe_ne_bot _; exact top_ne_bot]
  have hneg_lt : ∫⁻ s in Icc t T, (-Λ s (y_star s) (u_star s)).toENNReal ∂volume < ⊤ := by
    have hzero : ∫⁻ s in Icc t T, (-Λ s (y_star s) (u_star s)).toENNReal ∂volume = 0 := by
      refine lintegral_eq_zero_iff' ?_ |>.mpr (Filter.Eventually.of_forall fun s ↦ ?_)
      · exact (aeMeasurable_comp_pair hmeas_Λ hy_w11.continuousOn hu_meas).neg.ereal_toENNReal
      · dsimp only [Λ]; split_ifs <;> simp
    simp [hzero]
  have hae_U₀ : ∀ᵐ s ∂volume.restrict (Icc t T), u_star s ∈ U₀ := by
    filter_upwards [ae_fin_of_neg_lt_top hnb hmeas_Λ hg_bot hadm hneg_lt] with s hs
    by_contra hnot; dsimp only [Λ] at hs
    exact (lt_irrefl ⊤) (ite_eq_right_iff.mpr (fun h ↦ absurd h hnot) ▸ hs)
  have hp_sub :
      ∀ᵐ s ∂volume.restrict (Icc t T), p s ∈ radialMuSubdiff Λ s (y_star s) (u_star s) := by
    filter_upwards [hae_U₀] with s hsU
    rw [mem_radialMuSubdiff_iff]
    dsimp only [Λ]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsU h)]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun μ hμ ↦ ?_⟩
    simp only [p, mul_zero, EReal.coe_zero, add_zero]
    split_ifs
    · simp
    · rw [EReal.top_mul_of_pos (EReal.coe_pos.mpr hμ)]; exact le_top
  have hu_bd : ∀ᵐ s ∂volume.restrict (Icc t T), ‖u_star s‖ ≤ M :=
    hae_U₀.mono fun s hs ↦ hU₀_bd (u_star s) hs
  have hu_int : IntegrableOn (fun s ↦ ‖u_star s‖) (Icc t T) volume :=
    (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono'
      hu_meas.norm.aestronglyMeasurable
      (hu_bd.mono fun s hs ↦ by rwa [Real.norm_of_nonneg (norm_nonneg _)])
  have htT : t ≤ T := ht.2.trans hδ.2.le
  have hRu : (∫ s in Icc t T, ‖u_star s‖ ∂volume) ≤ R_ind := by
    have hmono : ∫ s in Icc t T, ‖u_star s‖ ∂volume ≤ ∫ _ in Icc t T, M ∂volume :=
      integral_mono_ae hu_int (integrableOn_const (hs := measure_Icc_lt_top.ne)) hu_bd
    rw [setIntegral_const, Real.volume_real_Icc_of_le htT, smul_eq_mul,
      mul_comm (T - t) M] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 T) hM.le)
  have hy_K : ∀ s ∈ Icc t T, ‖y_star s‖ ≤ K_ind :=
    gronwall_state_bound_of_integral_norm_le htT hθ hb_lg hδ_star hx hy_w11 hy_deriv hy_t
      hu_int hR_nn hRu
  exact ⟨hp_w11, hp_sub, hp_deriv, hu_bd, hy_K,
    lipschitzOnWith_trajectory_of_ae_norm_le htT hθ hK_nn hM.le hb_lg hy_w11 hy_deriv hy_K hu_bd⟩

/-- In control dimension $m = 1$, if $s \in [t_0, T]$, $u \neq 0$, $\Lambda(s, y, u) < +\infty$,
and $\{r > 0 : \Lambda(s, y, r u) < +\infty\}$ is open, then $(s, y, u)$ is strictly inside
$\mathrm{Dom}(\Lambda)$ with respect to $\mathrm{dist}_u$. -/
theorem wellInside_control_of_open_ray_dim_one {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) → EReal}
    {s : ℝ} {y : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin 1)}
    (hs : s ∈ Icc t₀ T) (hu : u ≠ 0) (hfin : Λ s y u < ⊤)
    (hopen : IsOpen {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤}) :
    ∃ ρ > 0, ENNReal.ofReal ρ ≤ distChi Λ t₀ T .control (s, y, u) := by
  have h1_mem : (1 : ℝ) ∈ {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤} :=
    ⟨zero_lt_one, by simpa [one_smul] using hfin⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 1 h1_mem
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  refine ⟨δ * ‖u‖, mul_pos hδ hu_pos, (le_distChi_control_iff hs).mpr fun v hv ↦ ?_⟩
  rw [mem_domLambda_iff]
  refine ⟨hs, ?_⟩
  set u₀ : ℝ := u.ofLp 0
  set v₀ : ℝ := v.ofLp 0
  have hu_norm : ‖u‖ = |u₀| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  have hv_norm : ‖v‖ = |v₀| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0; rw [hu_norm, h0, abs_zero] at hu_pos; exact lt_irrefl 0 hu_pos
  set r : ℝ := 1 + v₀ / u₀
  have hr_ball : r ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, show r - 1 = v₀ / u₀ by dsimp [r]; ring,
      abs_div, ← hv_norm, ← hu_norm]
    exact (div_lt_iff₀ hu_pos).mpr hv
  have huv_eq : r • u = u + v := by
    ext i; fin_cases i; change r * u₀ = u₀ + v₀; dsimp [r]; field_simp [hu₀_ne]
  exact huv_eq ▸ (hball hr_ball).2

/-- Every admissible pair $(y_*, u_*)$ on $[t, T]$ ($t \in [t_0, T]$) under
`LebesgueBorelMeasurable`, `HasLinearGrowthBelow`, and `g ≠ ⊥` satisfies the well-inside
condition `(c)` with respect to $\mathrm{dist}_\infty$ a.e. on $[t, T]$. -/
theorem wellInside_infty_of_admissible {t₀ T t α d : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {x : EuclideanSpace ℝ (Fin n)}
    {y_star : ℝ → EuclideanSpace ℝ (Fin n)} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    (ht : t ∈ Icc t₀ T) (hnb : ∀ s y w, Λ s y w ≠ ⊥)
    (hmeas : LebesgueBorelMeasurable Λ) (hlg : HasLinearGrowthBelow t₀ T Λ U α d)
    (hg_bot : ∀ z : EuclideanSpace ℝ (Fin n), g z ≠ ⊥)
    (hadm : IsBolzaAdmissible t T Λ b U S g x y_star u_star) :
    ∀ᵐ s ∂volume.restrict (Icc t T),
      ∃ ρ_s > 0, ENNReal.ofReal ρ_s ≤ distChi Λ t₀ T .infty (s, y_star s, u_star s) := by
  have hu_U := ((isBolzaAdmissible_iff t T Λ b U S g x y_star u_star).mp hadm).2.2.2.2.1
  rcases (hasLinearGrowthBelow_iff t₀ T Λ U α d).mp hlg with ⟨hα, _, hlg_ae0⟩
  have hsubI : Icc t T ⊆ Icc t₀ T := Icc_subset_Icc_left ht.1
  have hneg_lt : ∫⁻ s in Icc t T, (-Λ s (y_star s) (u_star s)).toENNReal ∂volume < ⊤ := by
    have hle : ∫⁻ s in Icc t T, (-Λ s (y_star s) (u_star s)).toENNReal ∂volume ≤
        ∫⁻ _ in Icc t T, ENNReal.ofReal d ∂volume := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubI hlg_ae0, hu_U] with s hs hu
      have hbd : ((-d : ℝ) : EReal) ≤ Λ s (y_star s) (u_star s) :=
        (EReal.coe_le_coe_iff.mpr (by linarith [mul_nonneg hα.le (norm_nonneg (u_star s))])).trans
          (hs (y_star s) (u_star s) hu)
      have hneg : -Λ s (y_star s) (u_star s) ≤ (d : EReal) := by
        simpa [EReal.neg_le_neg_iff] using EReal.neg_le_neg_iff.mpr hbd
      simpa [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal hneg
    refine lt_of_le_of_lt hle ?_
    rw [setLIntegral_const, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_fin_of_neg_lt_top hnb hmeas hg_bot hadm hneg_lt] with s hsI hs_fin
  have hmem : (s, y_star s, u_star s) ∈ domLambda t₀ T Λ :=
    (mem_domLambda_iff t₀ T Λ _).mpr ⟨hsubI hsI, hs_fin⟩
  exact ⟨1, zero_lt_one, by rw [distChi_infty_eq_top hmem]; exact le_top⟩

/-- If $\mathrm{Dom}(\Lambda)$ is open in the subspace topology of
$[t_0, T] \times \mathbb{R}^n \times \mathbb{R}^m$, then both the radial domain-openness
hypothesis `(b)` and pointwise strict Euclidean well-inside membership hold on
$\mathrm{Dom}(\Lambda)$. -/
theorem open_domLambda_implies_open_ray_and_wellInside_euclid {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    (hO : ∃ O : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      IsOpen O ∧ domLambda t₀ T Λ = {ω | ω.1 ∈ Icc t₀ T} ∩ O) :
    (∀ s ∈ Icc t₀ T, ∀ (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
      Λ s y u < ⊤ → IsOpen {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤}) ∧
    (∀ ω ∈ domLambda t₀ T Λ,
      ∃ ρ > 0, ENNReal.ofReal ρ ≤ distChi Λ t₀ T .euclid ω) := by
  rcases hO with ⟨O, hO_open, hdom_eq⟩
  have h_iff : ∀ s ∈ Icc t₀ T, ∀ (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
      Λ s y u < ⊤ ↔ (s, y, u) ∈ O := by
    intro s hs y u
    have hmem : (s, y, u) ∈ domLambda t₀ T Λ ↔ (s, y, u) ∈ {ω | ω.1 ∈ Icc t₀ T} ∩ O := by
      rw [hdom_eq]
    rw [mem_domLambda_iff, mem_inter_iff, mem_ofPred_eq] at hmem
    exact ⟨fun hfin ↦ (hmem.mp ⟨hs, hfin⟩).2, fun hmemO ↦ (hmem.mpr ⟨hs, hmemO⟩).2⟩
  refine ⟨fun s hs y u _ ↦ ?_, fun ω hω ↦ ?_⟩
  · have hset : {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤} =
        Ioi (0 : ℝ) ∩ (fun r : ℝ ↦ (s, y, r • u)) ⁻¹' O := by
      ext r; simp only [mem_ofPred_eq, mem_inter_iff, mem_Ioi, mem_preimage, h_iff s hs]
    rw [hset]
    exact isOpen_Ioi.inter (hO_open.preimage
      (continuous_const.prodMk (continuous_const.prodMk (continuous_id.smul continuous_const))))
  · have hω_O : ω ∈ O := by rw [hdom_eq] at hω; exact hω.2
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hO_open ω hω_O
    refine ⟨ρ, hρ, le_distChi_euclid_iff.mpr fun ω' hω'_I hdist ↦ ?_⟩
    have hlt_s : dist ω'.1 ω.1 < ρ := by
      rw [Real.dist_eq, abs_sub_comm, ← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt
        (by linarith [sq_nonneg ‖ω.2.1 - ω'.2.1‖, sq_nonneg ‖ω.2.2 - ω'.2.2‖])).trans_lt hdist
    have hlt_y : dist ω'.2.1 ω.2.1 < ρ := by
      rw [dist_eq_norm, norm_sub_rev, ← Real.sqrt_sq (norm_nonneg _)]
      exact (Real.sqrt_le_sqrt
        (by linarith [sq_nonneg (ω.1 - ω'.1), sq_nonneg ‖ω.2.2 - ω'.2.2‖])).trans_lt hdist
    have hlt_u : dist ω'.2.2 ω.2.2 < ρ := by
      rw [dist_eq_norm, norm_sub_rev, ← Real.sqrt_sq (norm_nonneg _)]
      exact (Real.sqrt_le_sqrt
        (by linarith [sq_nonneg (ω.1 - ω'.1), sq_nonneg ‖ω.2.1 - ω'.2.1‖])).trans_lt hdist
    have hω'_ball : ω' ∈ Metric.ball ω ρ := by
      rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hlt_s (max_lt hlt_y hlt_u)
    rw [hdom_eq]; exact ⟨hω'_I, hball hω'_ball⟩

/-- If $\Lambda(s, z, v) \to +\infty$ uniformly on compact state subsets $K_c$ as
$\mathrm{dist}_\chi((s, z, v), \mathrm{Dom}(\Lambda)^c) \to 0$, then every $W^{1,1}([t, T])$
trajectory $y_*$ with a.e. finite $\Lambda(s, y_*(s), u_*(s))$ satisfies the well-inside condition
`(c)` a.e. on $[t, T]$. -/
theorem wellInside_of_tendsto_top_at_boundary {t₀ T t : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {χ : DistKind}
    (htend : ∀ (K_c : Set (EuclideanSpace ℝ (Fin n))), IsCompact K_c → ∀ M : ℝ, 0 ≤ M →
      ∃ ρ > 0, ∀ᵐ s ∂volume.restrict (Icc t T), ∀ z ∈ K_c, ∀ v : EuclideanSpace ℝ (Fin m),
        distChi Λ t₀ T χ (s, z, v) ≤ ENNReal.ofReal ρ → (M : EReal) ≤ Λ s z v)
    {y_star : ℝ → EuclideanSpace ℝ (Fin n)} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_w11 : MemW11 t T y_star)
    (hae_fin : ∀ᵐ s ∂volume.restrict (Icc t T), Λ s (y_star s) (u_star s) < ⊤) :
    ∀ᵐ s ∂volume.restrict (Icc t T),
      ∃ ρ_s > 0, ENNReal.ofReal ρ_s ≤ distChi Λ t₀ T χ (s, y_star s, u_star s) := by
  have hKc : IsCompact (y_star '' Icc t T) :=
    isCompact_Icc.image_of_continuousOn hy_w11.continuousOn
  choose ρ hρ_pos hρ_ae using
    fun k : ℕ ↦ htend (y_star '' Icc t T) hKc (k : ℝ) (Nat.cast_nonneg k)
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae_fin, ae_all_iff.mpr hρ_ae] with
    s hsI hs_fin hk_all
  obtain ⟨k, hk⟩ := exists_nat_gt (Λ s (y_star s) (u_star s)).toReal
  have hlt_k : Λ s (y_star s) (u_star s) < ((k : ℝ) : EReal) := by
    cases hval : Λ s (y_star s) (u_star s) with
    | bot => exact EReal.bot_lt_coe _
    | top => rw [hval] at hs_fin; exact absurd hs_fin (lt_irrefl ⊤)
    | coe r =>
      rw [hval, EReal.toReal_coe] at hk
      exact EReal.coe_lt_coe_iff.mpr hk
  have hnot_le : ¬ distChi Λ t₀ T χ (s, y_star s, u_star s) ≤ ENNReal.ofReal (ρ k) := by
    intro hle
    exact not_le_of_gt hlt_k (hk_all k (y_star s) ⟨s, hsI, rfl⟩ (u_star s) hle)
  exact ⟨ρ k, hρ_pos k, (lt_of_not_ge hnot_le).le⟩

/-- **Uniform regularity for calculus-of-variations global minimizers**: under `BasicAssumptions`
with $b \equiv \mathrm{id}$, $\mathcal{U} = \mathbb{R}^n$, convex $\mathcal{S}$, finite locally
bounded $\Lambda$, $g$ bounded from below on $\mathcal{S}$, and Condition `(H_B^\delta(\chi))`
for every $B \ge 0$, global minimizers over $t \in [t_0, \delta]$ and
$x \in \overline{B}_{\delta_*}^n(x_*)$ are uniformly bounded and equi-Lipschitz. -/
theorem coro_uniform_boundedness_case1 {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal}
    {S : Set (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {θ α d δ δ_star : ℝ} {x_star : EuclideanSpace ℝ (Fin n)} {χ : DistKind}
    (hb : BasicAssumptions t₀ T Λ (fun _ ↦ ContinuousLinearMap.id ℝ _) univ S g θ α d)
    (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (hbnd : ∀ C ≥ 0, ∃ M ≥ 0, ∀ s ∈ Icc t₀ T,
      ∀ (y u : EuclideanSpace ℝ (Fin n)), ‖y‖ + ‖u‖ ≤ C → |(Λ s y u).toReal| ≤ M)
    (hS_conv : Convex ℝ S)
    (hg_lb : ∃ m_g : ℝ, ∀ z ∈ S, (m_g : EReal) ≤ g z)
    (hδ : δ ∈ Ico t₀ T) (hδ_star : 0 ≤ δ_star)
    (hH : ∀ B : ℝ, 0 ≤ B → ConditionH t₀ T Λ univ α d B δ χ) :
    ∃ (νbar K_y L_y : ℝ), 0 < νbar ∧ 0 ≤ K_y ∧ 0 ≤ L_y ∧
      ∀ t ∈ Icc t₀ δ, ∀ x ∈ Metric.closedBall x_star δ_star,
        ∀ (y_star u_star : ℝ → EuclideanSpace ℝ (Fin n)),
          IsBolzaMin t T Λ (fun _ ↦ ContinuousLinearMap.id ℝ _) univ S g x y_star u_star →
          (∀ᵐ s ∂volume.restrict (Icc t T), ‖u_star s‖ ≤ νbar) ∧
            (∀ s ∈ Icc t T, ‖y_star s‖ ≤ K_y) ∧
            LipschitzOnWith (Real.toNNReal L_y) y_star (Icc t T) := by
  obtain ⟨B, hB, hcostB⟩ :=
    integral_cost_uniform_bound_case1 hb hfin hbnd hS_conv hg_lb hδ hδ_star
  obtain ⟨νbar, K_y, L_y, hν, hKy, hLy, hbound⟩ :=
    uniform_boundedness_finite hb hfin hδ hB hδ_star (hH B hB)
  exact ⟨νbar, K_y, L_y, hν, hKy, hLy, fun t ht x hx y_star u_star hmin ↦
    hbound t ht x hx y_star u_star hmin.isBolzaW11WeakMin (hcostB t ht x hx y_star u_star hmin)⟩

/-- **Uniform regularity for Bolza global minimizers with real-valued endpoint cost**: under
`BasicAssumptions` with finite locally bounded $\Lambda$, real-valued locally bounded $g$ bounded
from below, $0 \in \mathcal{U}$ or $\mathcal{S} = \mathbb{R}^n$, and Condition
`(H_B^\delta(\chi))` for every $B \ge 0$, global minimizers over $t \in [t_0, \delta]$ and
$x \in \overline{B}_{\delta_*}^n(x_*)$ are uniformly bounded and equi-Lipschitz. -/
theorem coro_uniform_boundedness_case2 {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EReal}
    {θ α d δ δ_star : ℝ} {x_star : EuclideanSpace ℝ (Fin n)} {χ : DistKind}
    (hb : BasicAssumptions t₀ T Λ b U S g θ α d)
    (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (hbnd : ∀ C ≥ 0, ∃ M ≥ 0, ∀ s ∈ Icc t₀ T,
      ∀ (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
        ‖y‖ + ‖u‖ ≤ C → |(Λ s y u).toReal| ≤ M)
    (hg_real : ∀ z, g z < ⊤)
    (hg_loc : ∀ z₀ : EuclideanSpace ℝ (Fin n), ∃ r > 0, ∃ M : ℝ, 0 ≤ M ∧
      ∀ z ∈ Metric.ball z₀ r, |(g z).toReal| ≤ M)
    (hg_lb : ∃ m_g : ℝ, ∀ z, (m_g : EReal) ≤ g z)
    (hU_or_S : (0 : EuclideanSpace ℝ (Fin m)) ∈ U ∨ S = univ)
    (hδ : δ ∈ Ico t₀ T) (hδ_star : 0 ≤ δ_star)
    (hH : ∀ B : ℝ, 0 ≤ B → ConditionH t₀ T Λ U α d B δ χ) :
    ∃ (νbar K_y L_y : ℝ), 0 < νbar ∧ 0 ≤ K_y ∧ 0 ≤ L_y ∧
      ∀ t ∈ Icc t₀ δ, ∀ x ∈ Metric.closedBall x_star δ_star,
        ∀ (y_star : ℝ → EuclideanSpace ℝ (Fin n)) (u_star : ℝ → EuclideanSpace ℝ (Fin m)),
          IsBolzaMin t T Λ b U S g x y_star u_star →
          (∀ᵐ s ∂volume.restrict (Icc t T), ‖u_star s‖ ≤ νbar) ∧
            (∀ s ∈ Icc t T, ‖y_star s‖ ≤ K_y) ∧
            LipschitzOnWith (Real.toNNReal L_y) y_star (Icc t T) := by
  obtain ⟨B, hB, hcostB⟩ :=
    integral_cost_uniform_bound_case2 hb hfin hbnd hg_real hg_loc hg_lb hU_or_S hδ hδ_star
  obtain ⟨νbar, K_y, L_y, hν, hKy, hLy, hbound⟩ :=
    uniform_boundedness_finite hb hfin hδ hB hδ_star (hH B hB)
  exact ⟨νbar, K_y, L_y, hν, hKy, hLy, fun t ht x hx y_star u_star hmin ↦
    hbound t ht x hx y_star u_star hmin.isBolzaW11WeakMin (hcostB t ht x hx y_star u_star hmin)⟩

/-- Literal-`(S)` variant of `coro_uniform_boundedness_case1` under `ConditionHLiteral` directly
(without domain propagation in Condition `(S)`). -/
theorem coro_uniform_boundedness_case1_literal {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal}
    {S : Set (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {θ α d δ δ_star : ℝ} {x_star : EuclideanSpace ℝ (Fin n)} {χ : DistKind}
    (hb : BasicAssumptions t₀ T Λ (fun _ ↦ ContinuousLinearMap.id ℝ _) univ S g θ α d)
    (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (hbnd : ∀ C ≥ 0, ∃ M ≥ 0, ∀ s ∈ Icc t₀ T,
      ∀ (y u : EuclideanSpace ℝ (Fin n)), ‖y‖ + ‖u‖ ≤ C → |(Λ s y u).toReal| ≤ M)
    (hS_conv : Convex ℝ S)
    (hg_lb : ∃ m_g : ℝ, ∀ z ∈ S, (m_g : EReal) ≤ g z)
    (hδ : δ ∈ Ico t₀ T) (hδ_star : 0 ≤ δ_star)
    (hH : ∀ B : ℝ, 0 ≤ B → ConditionHLiteral t₀ T Λ univ α d B δ χ) :
    ∃ (νbar K_y L_y : ℝ), 0 < νbar ∧ 0 ≤ K_y ∧ 0 ≤ L_y ∧
      ∀ t ∈ Icc t₀ δ, ∀ x ∈ Metric.closedBall x_star δ_star,
        ∀ (y_star u_star : ℝ → EuclideanSpace ℝ (Fin n)),
          IsBolzaMin t T Λ (fun _ ↦ ContinuousLinearMap.id ℝ _) univ S g x y_star u_star →
          (∀ᵐ s ∂volume.restrict (Icc t T), ‖u_star s‖ ≤ νbar) ∧
            (∀ s ∈ Icc t T, ‖y_star s‖ ≤ K_y) ∧
            LipschitzOnWith (Real.toNNReal L_y) y_star (Icc t T) :=
  coro_uniform_boundedness_case1 hb hfin hbnd hS_conv hg_lb hδ hδ_star
    (fun B hB ↦ (conditionH_iff_literal_of_finite hfin univ α d B δ χ).mpr (hH B hB))

/-- Literal-`(S)` variant of `coro_uniform_boundedness_case2` under `ConditionHLiteral` directly
(without domain propagation in Condition `(S)`). -/
theorem coro_uniform_boundedness_case2_literal {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EReal}
    {θ α d δ δ_star : ℝ} {x_star : EuclideanSpace ℝ (Fin n)} {χ : DistKind}
    (hb : BasicAssumptions t₀ T Λ b U S g θ α d)
    (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (hbnd : ∀ C ≥ 0, ∃ M ≥ 0, ∀ s ∈ Icc t₀ T,
      ∀ (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
        ‖y‖ + ‖u‖ ≤ C → |(Λ s y u).toReal| ≤ M)
    (hg_real : ∀ z, g z < ⊤)
    (hg_loc : ∀ z₀ : EuclideanSpace ℝ (Fin n), ∃ r > 0, ∃ M : ℝ, 0 ≤ M ∧
      ∀ z ∈ Metric.ball z₀ r, |(g z).toReal| ≤ M)
    (hg_lb : ∃ m_g : ℝ, ∀ z, (m_g : EReal) ≤ g z)
    (hU_or_S : (0 : EuclideanSpace ℝ (Fin m)) ∈ U ∨ S = univ)
    (hδ : δ ∈ Ico t₀ T) (hδ_star : 0 ≤ δ_star)
    (hH : ∀ B : ℝ, 0 ≤ B → ConditionHLiteral t₀ T Λ U α d B δ χ) :
    ∃ (νbar K_y L_y : ℝ), 0 < νbar ∧ 0 ≤ K_y ∧ 0 ≤ L_y ∧
      ∀ t ∈ Icc t₀ δ, ∀ x ∈ Metric.closedBall x_star δ_star,
        ∀ (y_star : ℝ → EuclideanSpace ℝ (Fin n)) (u_star : ℝ → EuclideanSpace ℝ (Fin m)),
          IsBolzaMin t T Λ b U S g x y_star u_star →
          (∀ᵐ s ∂volume.restrict (Icc t T), ‖u_star s‖ ≤ νbar) ∧
            (∀ s ∈ Icc t T, ‖y_star s‖ ≤ K_y) ∧
            LipschitzOnWith (Real.toNNReal L_y) y_star (Icc t T) :=
  coro_uniform_boundedness_case2 hb hfin hbnd hg_real hg_loc hg_lb hU_or_S hδ hδ_star
    (fun B hB ↦ (conditionH_iff_literal_of_finite hfin U α d B δ χ).mpr (hH B hB))

end UniformBoundednessMain

end Papers.arxiv_2201_06158

end
