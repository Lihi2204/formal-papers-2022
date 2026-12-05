module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of
   mean field type control system with major agent", arXiv:2212.05736,
   https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of mean
field type control system with major agent", arXiv:2212.05736 (v1),
https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 Yurii Averboukh, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md.
-/

public import Papers.arxiv_2212_05736.MajorStability

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence of Minor-Agent Control Discrepancies under Couplings

This module formalizes Subsection 6.2 (Proposition 6.2) of
Yurii Averboukh, *"Stability analysis of mean field type control system with major agent"*
(`arXiv:2212.05736v1`).

## Main declarations

* `tendsto_integral_minor_coupling`: $L^p(\pi^k)$ convergence to $0$ of
  $\sup_{s \in [0, t]} \hat{a}(s, x_0, \xi, x_0', \xi')$ along couplings $\pi^k$ between $\alpha$
  and $\alpha^k$ with vanishing $L^p$ transport cost (Proposition 6.2).

## Source correspondence

Source file: `averboukh-stability_DI_ab.tex` (`arXiv:2212.05736v1`).

* Subsection 6.2 (`\label{prop:integral_convergence}`, Proposition 6.2):
  `tendsto_integral_minor_coupling`.
-/

public section

noncomputable section

open Filter Set MeasureTheory TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_05736

section MinorIntegralConvergence

/-- Step 2 uniform bound in Proposition 6.2: on `‖x₀‖ ≤ C`, the supremum over `s ∈ [0, t]` of
`hatA` is bounded by `ε / 3 + M_lip * narrowDist net_U ξ ξ'`. -/
private lemma exists_narrowDist_bound_on_ball {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {d d' : ℕ} {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V]
    (hT : 0 < T)
    (f : MinorDynamics T p d d' U V)
    (m : C(TimeInterval T, WassSpace p d)) (y : CurveSpace T d')
    {T₀ : StateSpace d × RelaxedControl T U → CurveSpace T d} (hT₀_cont : Continuous T₀)
    (K_φ : ℝ) (hKφ_nn : 0 ≤ K_φ)
    (hφ_bound : ∀ (r : TimeInterval T) (q : StateSpace d × RelaxedControl T U) (u : U),
      ‖phiMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) r q.1 q.2 u‖ ≤ K_φ * (1 + ‖q.1‖))
    (C : ℕ) (t : TimeInterval T) {ε : ℝ} (hε : 0 < ε) :
    ∃ M_lip : ℝ, 0 ≤ M_lip ∧ ∀ (x₀ : StateSpace d) (ξ ξ' : RelaxedControl T U),
      ‖x₀‖ ≤ (C : ℝ) →
        (⨆ s : subTimeInterval T t,
          hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 x₀ ξ x₀ ξ') ≤
          ε / 3 + M_lip * MeasureTheory.narrowDist
            (MeasureTheory.defaultUnitLipschitzNet (TimeInterval T × U))
            (ξ : FiniteMeasure (TimeInterval T × U))
            (ξ' : FiniteMeasure (TimeInterval T × U)) := by
  let K_C : ℝ := K_φ * (1 + (C : ℝ))
  have hKC_nn : 0 ≤ K_C := by positivity
  let d_pos : ℝ := max (d : ℝ) 1
  obtain ⟨N, hN⟩ := exists_nat_gt (12 * d_pos * (K_C + 1) * T / ε)
  have hN_err : (d : ℝ) * (2 * (K_C * (T / ((N + 1 : ℕ) : ℝ)))) < ε / 6 := by
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hdiv := (div_lt_iff₀ hε).mp hN
    push_cast at hdiv ⊢
    have h1_eq : (d : ℝ) * (2 * (K_C * (T / ((N : ℝ) + 1)))) =
        2 * (d : ℝ) * K_C * T / ((N : ℝ) + 1) := by ring
    rw [h1_eq, div_lt_iff₀ hpos]
    have hd_le : (d : ℝ) ≤ d_pos := le_max_left _ _
    have h2 : 2 * (d : ℝ) * K_C * T ≤ 2 * d_pos * (K_C + 1) * T := by
      have hmul1 : (d : ℝ) * K_C ≤ d_pos * (K_C + 1) :=
        mul_le_mul hd_le (by linarith) hKC_nn (by positivity)
      have hmul2 : 2 * ((d : ℝ) * K_C) * T ≤ 2 * (d_pos * (K_C + 1)) * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul1 zero_le_two) hT.le
      linarith
    linarith [show (0 : ℝ) < ε / 6 by positivity]
  let B_C := stateBall d (C : ℝ)
  have hBC_comp : CompactSpace B_C := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 _)
  let W_prod := TimeInterval T × B_C × RelaxedControl T U × U
  let Φ_scale : Fin (N + 1) → Fin d → C(W_prod, ℝ) := fun n i ↦
    ⟨fun w : W_prod ↦ (K_C + 1)⁻¹ *
      (timeRamp hT (N + 1) n w.1 *
        (phiMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) w.1 w.2.1.1 w.2.2.1 w.2.2.2) i), by
      have hcont_φ : Continuous (fun w : W_prod ↦
          phiMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) w.1 w.2.1.1 w.2.2.1 w.2.2.2) := by
        simp_rw [phiMinor_apply]
        have hev : Continuous (fun w : W_prod ↦ T₀ (w.2.1.1, w.2.2.1) w.1) :=
          continuous_eval.comp ((hT₀_cont.comp ((continuous_subtype_val.comp
            (continuous_fst.comp continuous_snd)).prodMk
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))).prodMk continuous_fst)
        exact f.continuous_fI.comp (continuous_fst.prodMk (hev.prodMk
          ((m.continuous.comp continuous_fst).prodMk ((y.continuous.comp continuous_fst).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
      exact continuous_const.mul (((continuous_timeRamp hT (N + 1) n).comp continuous_fst).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hcont_φ))⟩
  have hΦ_bound : ∀ (n : Fin (N + 1)) (i : Fin d) (w : W_prod), |Φ_scale n i w| ≤ 1 := by
    intro n i w
    change |(K_C + 1)⁻¹ * (timeRamp hT (N + 1) n w.1 *
      (phiMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) w.1 w.2.1.1 w.2.2.1 w.2.2.2) i)| ≤ 1
    have hc_pos : 0 < K_C + 1 := by positivity
    rw [abs_mul, abs_of_pos (inv_pos.mpr hc_pos), abs_mul,
      abs_of_nonneg (timeRamp_nonneg hT (N + 1) n w.1)]
    have hcoord_le : |(phiMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) w.1 w.2.1.1 w.2.2.1 w.2.2.2) i| ≤
        K_C := by
      calc |(phiMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) w.1 w.2.1.1 w.2.2.1 w.2.2.2) i|
          = ‖(phiMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) w.1 w.2.1.1 w.2.2.1 w.2.2.2).ofLp i‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖phiMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) w.1 w.2.1.1 w.2.2.1 w.2.2.2‖ :=
            PiLp.norm_apply_le _ i
        _ ≤ K_φ * (1 + ‖w.2.1.1‖) := hφ_bound w.1 (w.2.1.1, w.2.2.1) w.2.2.2
        _ ≤ K_C := by
            have hxC : ‖w.2.1.1‖ ≤ (C : ℝ) := mem_stateBall_iff.mp w.2.1.2
            dsimp only [K_C]; nlinarith
    calc (K_C + 1)⁻¹ * (timeRamp hT (N + 1) n w.1 *
            |(phiMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) w.1 w.2.1.1 w.2.2.1 w.2.2.2) i|)
        ≤ (K_C + 1)⁻¹ * (1 * K_C) := by
          gcongr
          exact timeRamp_le_one hT (N + 1) n w.1
      _ ≤ (K_C + 1)⁻¹ * (K_C + 1) := by gcongr; linarith
      _ = 1 := inv_mul_cancel₀ hc_pos.ne'
  have hmod_lim : Tendsto (fun l : ℕ ↦ ∑ p_ni : Fin (N + 1) × Fin d,
      Metric.modulusOfContinuity (Φ_scale p_ni.1 p_ni.2) (2 / ((l + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hdiv_zero : Tendsto (fun l : ℕ ↦ 2 / ((l + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa [Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
    have hdiv_pos : Tendsto (fun l : ℕ ↦ 2 / ((l + 1 : ℕ) : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hdiv_zero, Eventually.of_forall fun _ ↦ Set.mem_Ioi.mpr (by positivity)⟩
    have hsum_tendsto : ∀ s : Finset (Fin (N + 1) × Fin d),
        Tendsto (fun l : ℕ ↦ ∑ p_ni ∈ s,
          Metric.modulusOfContinuity (Φ_scale p_ni.1 p_ni.2) (2 / ((l + 1 : ℕ) : ℝ)))
          atTop (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa using ((Metric.tendsto_modulusOfContinuity_nhdsWithin_zero
          (Φ_scale a.1 a.2)).comp hdiv_pos).add ih
    exact hsum_tendsto Finset.univ
  have hpow_lim : Tendsto (fun l : ℕ ↦ (2 : ℝ)⁻¹ ^ (l + 1)) atTop (𝓝 0) := by
    simpa [pow_succ] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
        (by positivity) (by norm_num)).mul_const (2 : ℝ)⁻¹
  have hmod_thresh : 0 < ε / (24 * (d_pos * (K_C + 1) + 1) * (T + 1)) := by positivity
  obtain ⟨l₀, hl₀_mod, hl₀_net⟩ :=
    ((hmod_lim.eventually (gt_mem_nhds hmod_thresh)).and
      (hpow_lim.eventually (gt_mem_nhds hmod_thresh))).exists
  let L_lip : ℕ := l₀ + 1
  have hL_lip_pos : 0 < L_lip := Nat.succ_pos l₀
  have hmod_each : ∀ (n : Fin (N + 1)) (i : Fin d),
      Metric.modulusOfContinuity (Φ_scale n i) (2 / (L_lip : ℝ)) <
        ε / (24 * (d_pos * (K_C + 1) + 1) * (T + 1)) := by
    intro n i
    have hle_sum : Metric.modulusOfContinuity (Φ_scale n i) (2 / (L_lip : ℝ)) ≤
        ∑ p_ni : Fin (N + 1) × Fin d,
          Metric.modulusOfContinuity (Φ_scale p_ni.1 p_ni.2) (2 / ((l₀ + 1 : ℕ) : ℝ)) := by
      have hsub := Finset.single_le_sum
        (f := fun p_ni : Fin (N + 1) × Fin d ↦
          Metric.modulusOfContinuity (Φ_scale p_ni.1 p_ni.2) (2 / ((l₀ + 1 : ℕ) : ℝ)))
        (fun p_ni _ ↦ Metric.modulusOfContinuity_nonneg _ _) (Finset.mem_univ (n, i))
      simpa [L_lip] using hsub
    exact hle_sum.trans_lt hl₀_mod
  let net_U := MeasureTheory.defaultUnitLipschitzNet (TimeInterval T × U)
  let M_lip : ℝ := (d : ℝ) * (K_C + 1) * (2 : ℝ) ^ L_lip
  refine ⟨M_lip, by positivity, fun x₀ ξ ξ' hxC ↦ ?_⟩
  refine ciSup_le fun s ↦ ?_
  rw [hatA_apply]
  let M_grid : ℕ := N + 1
  have hM_grid : (0 : ℝ) < M_grid := by positivity
  let idx : ℕ := min N ⌊s.1.1 * (M_grid : ℝ) / T⌋₊
  let n : Fin (N + 1) := ⟨idx, Nat.lt_succ_of_le (min_le_left _ _)⟩
  have hlo : (n.1 : ℝ) * T / (M_grid : ℝ) ≤ s.1.1 := by
    have hfl : (⌊s.1.1 * (M_grid : ℝ) / T⌋₊ : ℝ) ≤ s.1.1 * (M_grid : ℝ) / T :=
      Nat.floor_le (div_nonneg (mul_nonneg s.1.2.1 hM_grid.le) hT.le)
    have hle_fl : (n.1 : ℝ) ≤ s.1.1 * (M_grid : ℝ) / T :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans hfl
    rw [div_le_iff₀ hM_grid]
    calc (n.1 : ℝ) * T
        ≤ (s.1.1 * (M_grid : ℝ) / T) * T := mul_le_mul_of_nonneg_right hle_fl hT.le
      _ = s.1.1 * (M_grid : ℝ) := div_mul_cancel₀ _ hT.ne'
  have hhi : s.1.1 ≤ ((n.1 + 1 : ℝ) * T) / (M_grid : ℝ) := by
    by_cases hmin : N ≤ ⌊s.1.1 * (M_grid : ℝ) / T⌋₊
    · have hn_eq : (n.1 : ℝ) = N := by simp [n, idx, min_eq_left hmin]
      have h1 : ((n.1 + 1 : ℝ) * T) / (M_grid : ℝ) = T := by
        have hM_eq : (M_grid : ℝ) = (N : ℝ) + 1 := by simp [M_grid]
        rw [hn_eq, hM_eq, mul_div_cancel_left₀ T (by positivity)]
      rw [h1]; exact s.1.2.2
    · push Not at hmin
      have hn_eq : n.1 = ⌊s.1.1 * (M_grid : ℝ) / T⌋₊ := min_eq_right hmin.le
      have hlt_fl : s.1.1 * (M_grid : ℝ) / T < (n.1 : ℝ) + 1 := by
        rw [hn_eq]; exact Nat.lt_floor_add_one _
      rw [le_div_iff₀ hM_grid]
      calc s.1.1 * (M_grid : ℝ)
          = (s.1.1 * (M_grid : ℝ) / T) * T := (div_mul_cancel₀ _ hT.ne').symm
        _ ≤ ((n.1 : ℝ) + 1) * T := mul_le_mul_of_nonneg_right hlt_fl.le hT.le
  let w₁ : B_C := ⟨x₀, mem_stateBall_iff.mpr hxC⟩
  let φ_z : TimeInterval T × U → StateSpace d := fun q ↦
    phiMinor f m y (fun x₀' ξ'' ↦ T₀ (x₀', ξ'')) q.1 x₀ ξ q.2
  have hφz_cont : Continuous φ_z := by
    dsimp only [φ_z]; simp_rw [phiMinor_apply]
    exact f.continuous_fI.comp (continuous_fst.prodMk
      (((T₀ (x₀, ξ)).continuous.comp continuous_fst).prodMk
        ((m.continuous.comp continuous_fst).prodMk
          ((y.continuous.comp continuous_fst).prodMk continuous_snd))))
  have hφz_bound : ∀ q : TimeInterval T × U, ‖φ_z q‖ ≤ K_C := fun q ↦
    (hφ_bound q.1 (x₀, ξ) q.2).trans (by dsimp only [K_C]; nlinarith)
  have hramp1 := norm_setIntegral_sub_timeRamp_le hT ξ hφz_cont hφz_bound N n hlo hhi
  have hramp2 := norm_setIntegral_sub_timeRamp_le hT ξ' hφz_cont hφz_bound N n hlo hhi
  let diff_ramp : StateSpace d :=
    (∫ q : TimeInterval T × U, timeRamp hT (N + 1) n q.1 • φ_z q
      ∂((ξ : FiniteMeasure (TimeInterval T × U)) : Measure _)) -
    (∫ q : TimeInterval T × U, timeRamp hT (N + 1) n q.1 • φ_z q
      ∂((ξ' : FiniteMeasure (TimeInterval T × U)) : Measure _))
  have hdiff_ramp : ‖diff_ramp‖ ≤
      (d : ℝ) * (K_C + 1) * (2 * (ε / (12 * (d_pos * (K_C + 1) + 1)))) +
      M_lip * MeasureTheory.narrowDist net_U
        (ξ : FiniteMeasure (TimeInterval T × U))
        (ξ' : FiniteMeasure (TimeInterval T × U)) := by
    by_cases hd0 : d = 0
    · subst hd0
      have hv0 : diff_ramp = 0 := Subsingleton.elim _ _
      simp [hv0, M_lip]
    · have hcoord_ramp : ∀ i : Fin d,
          |(∫ q : TimeInterval T × U, timeRamp hT (N + 1) n q.1 * (φ_z q) i
              ∂((ξ : FiniteMeasure (TimeInterval T × U)) : Measure _)) -
            (∫ q : TimeInterval T × U, timeRamp hT (N + 1) n q.1 * (φ_z q) i
              ∂((ξ' : FiniteMeasure (TimeInterval T × U)) : Measure _))| ≤
          (K_C + 1) * ((2 : ℝ) ^ L_lip *
            MeasureTheory.narrowDist net_U
              (ξ : FiniteMeasure (TimeInterval T × U))
              (ξ' : FiniteMeasure (TimeInterval T × U)) +
            2 * (ε / (12 * (d_pos * (K_C + 1) + 1)))) := by
        intro i
        let Φ_U : C(TimeInterval T × U, ℝ) :=
          ⟨fun q : TimeInterval T × U ↦ Φ_scale n i (q.1, w₁, ξ, q.2),
            (Φ_scale n i).continuous.comp (continuous_fst.prodMk
              (continuous_const.prodMk (continuous_const.prodMk continuous_snd)))⟩
        have hΦU_bound : ∀ q : TimeInterval T × U, |Φ_U q| ≤ 1 := fun q ↦
          hΦ_bound n i (q.1, w₁, ξ, q.2)
        have hΦU_mod :
            Metric.IsModulusOfContinuity Φ_U (Metric.modulusOfContinuity (Φ_scale n i)) := by
          intro δ hδ q₁ q₂ hdist
          rw [Prod.dist_eq, max_le_iff] at hdist
          obtain ⟨h1, h2⟩ := hdist
          have hprod_dist : dist (q₁.1, w₁, ξ, q₁.2) (q₂.1, w₁, ξ, q₂.2) ≤ δ := by
            simp only [Prod.dist_eq, dist_self, max_le_iff]
            exact ⟨h1, hδ, hδ, h2⟩
          exact Metric.isModulusOfContinuity_modulusOfContinuity (Φ_scale n i) hδ _ _ hprod_dist
        let g_lip : C(TimeInterval T × U, ℝ) := Metric.lipschitzApproxContinuousMap L_lip Φ_U
        have hg_mem : g_lip ∈ MeasureTheory.unitLipschitzBall (TimeInterval T × U) L_lip :=
          ⟨Metric.lipschitzWith_lipschitzApproxContinuousMap L_lip Φ_U,
            fun q ↦ Metric.abs_lipschitzApprox_le Φ_U.continuous hΦU_bound L_lip q⟩
        obtain ⟨g_net, hg_net_mem, hg_net_err⟩ := net_U.exists_norm_sub_le l₀ g_lip hg_mem
        have hg_err : ∀ q : TimeInterval T × U,
            |Φ_U q - g_net q| ≤ ε / (12 * (d_pos * (K_C + 1) + 1) * (T + 1)) := by
          intro q
          have h1 : |Φ_U q - g_lip q| ≤
              Metric.modulusOfContinuity (Φ_scale n i) (2 / (L_lip : ℝ)) := by
            have hraw := Metric.abs_sub_lipschitzApprox_le_modulus Φ_U.continuous hΦU_bound
              hΦU_mod hL_lip_pos q
            change |Φ_U q - Metric.lipschitzApprox L_lip Φ_U q| ≤ _
            simpa only [mul_one] using hraw
          calc |Φ_U q - g_net q|
              ≤ |Φ_U q - g_lip q| + |g_lip q - g_net q| := abs_sub_le _ _ _
            _ ≤ Metric.modulusOfContinuity (Φ_scale n i) (2 / (L_lip : ℝ)) +
                  (2 : ℝ)⁻¹ ^ (l₀ + 1) := add_le_add h1 (hg_net_err q)
            _ ≤ ε / (24 * (d_pos * (K_C + 1) + 1) * (T + 1)) +
                  ε / (24 * (d_pos * (K_C + 1) + 1) * (T + 1)) :=
                add_le_add (hmod_each n i).le hl₀_net.le
            _ = ε / (12 * (d_pos * (K_C + 1) + 1) * (T + 1)) := by
                have hden : (d_pos * (K_C + 1) + 1) * (T + 1) ≠ 0 := by positivity
                field_simp [hden]; ring
        have hlip_nd := MeasureTheory.abs_integral_sub_le_pow_mul_narrowDist net_U
          (ξ : FiniteMeasure (TimeInterval T × U))
          (ξ' : FiniteMeasure (TimeInterval T × U)) hg_net_mem
        have hΦU_int :
            |(∫ q : TimeInterval T × U, Φ_U q
                ∂((ξ : FiniteMeasure (TimeInterval T × U)) : Measure _)) -
              (∫ q : TimeInterval T × U, Φ_U q
                ∂((ξ' : FiniteMeasure (TimeInterval T × U)) : Measure _))| ≤
            (2 : ℝ) ^ L_lip *
              MeasureTheory.narrowDist net_U
                (ξ : FiniteMeasure (TimeInterval T × U))
                (ξ' : FiniteMeasure (TimeInterval T × U)) +
            2 * (ε / (12 * (d_pos * (K_C + 1) + 1))) := by
          let μ₁ : Measure (TimeInterval T × U) :=
            ((ξ : FiniteMeasure (TimeInterval T × U)) : Measure _)
          let μ₂ : Measure (TimeInterval T × U) :=
            ((ξ' : FiniteMeasure (TimeInterval T × U)) : Measure _)
          have hi1 : Integrable Φ_U μ₁ := by
            simpa only [RelaxedControl.measure_def] using
              integrable_of_continuous_relaxedControl ξ Φ_U.continuous
          have hi2 : Integrable Φ_U μ₂ := by
            simpa only [RelaxedControl.measure_def] using
              integrable_of_continuous_relaxedControl ξ' Φ_U.continuous
          have hg1 : Integrable g_net μ₁ := by
            simpa only [RelaxedControl.measure_def] using
              integrable_of_continuous_relaxedControl ξ g_net.continuous
          have hg2 : Integrable g_net μ₂ := by
            simpa only [RelaxedControl.measure_def] using
              integrable_of_continuous_relaxedControl ξ' g_net.continuous
          let δ_mod : ℝ := ε / (12 * (d_pos * (K_C + 1) + 1))
          let δ_T : ℝ := ε / (12 * (d_pos * (K_C + 1) + 1) * (T + 1))
          have hδT_le : δ_T * T ≤ δ_mod := by
            dsimp only [δ_T, δ_mod]
            have hden_pos : 0 < 12 * (d_pos * (K_C + 1) + 1) * (T + 1) := by positivity
            calc ε / (12 * (d_pos * (K_C + 1) + 1) * (T + 1)) * T
                ≤ ε / (12 * (d_pos * (K_C + 1) + 1) * (T + 1)) * (T + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = ε / (12 * (d_pos * (K_C + 1) + 1)) := by
                  have hne : d_pos * (K_C + 1) + 1 ≠ 0 := by positivity
                  have hT1 : T + 1 ≠ 0 := by positivity
                  field_simp [hne, hT1]
          have hb1 : |∫ q : TimeInterval T × U, (Φ_U q - g_net q) ∂μ₁| ≤ δ_mod := by
            have hle := norm_integral_le_of_norm_le_const (μ := ξ.measure)
              (f := fun q ↦ Φ_U q - g_net q) (C := δ_T)
              (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hg_err q)
            have huniv1 : ξ.measure Set.univ = ENNReal.ofReal T := by
              rw [← Set.preimage_univ (f := fun q : TimeInterval T × U ↦ q.1.1),
                ← Measure.map_apply
                  (by fun_prop : Measurable fun q : TimeInterval T × U ↦ q.1.1)
                  MeasurableSet.univ,
                map_fst_val_relaxedControl, Measure.restrict_apply MeasurableSet.univ,
                Set.univ_inter, Real.volume_Icc, sub_zero]
            have huniv : ξ.measure.real Set.univ = T := by
              rw [Measure.real, huniv1, ENNReal.toReal_ofReal hT.le]
            rw [Real.norm_eq_abs, huniv, RelaxedControl.measure_def] at hle
            exact hle.trans hδT_le
          have hb2 : |∫ q : TimeInterval T × U, (Φ_U q - g_net q) ∂μ₂| ≤ δ_mod := by
            have hle := norm_integral_le_of_norm_le_const (μ := ξ'.measure)
              (f := fun q ↦ Φ_U q - g_net q) (C := δ_T)
              (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hg_err q)
            have huniv1 : ξ'.measure Set.univ = ENNReal.ofReal T := by
              rw [← Set.preimage_univ (f := fun q : TimeInterval T × U ↦ q.1.1),
                ← Measure.map_apply
                  (by fun_prop : Measurable fun q : TimeInterval T × U ↦ q.1.1)
                  MeasurableSet.univ,
                map_fst_val_relaxedControl, Measure.restrict_apply MeasurableSet.univ,
                Set.univ_inter, Real.volume_Icc, sub_zero]
            have huniv : ξ'.measure.real Set.univ = T := by
              rw [Measure.real, huniv1, ENNReal.toReal_ofReal hT.le]
            rw [Real.norm_eq_abs, huniv, RelaxedControl.measure_def] at hle
            exact hle.trans hδT_le
          have hsplit : (∫ q, Φ_U q ∂μ₁) - (∫ q, Φ_U q ∂μ₂) =
              ((∫ q, g_net q ∂μ₁) - (∫ q, g_net q ∂μ₂)) +
                ((∫ q, (Φ_U q - g_net q) ∂μ₁) - (∫ q, (Φ_U q - g_net q) ∂μ₂)) := by
            rw [integral_sub hi1 hg1, integral_sub hi2 hg2]; ring
          rw [hsplit]
          calc |((∫ q, g_net q ∂μ₁) - (∫ q, g_net q ∂μ₂)) +
                  ((∫ q, (Φ_U q - g_net q) ∂μ₁) - (∫ q, (Φ_U q - g_net q) ∂μ₂))|
              ≤ |(∫ q, g_net q ∂μ₁) - (∫ q, g_net q ∂μ₂)| +
                  (|∫ q, (Φ_U q - g_net q) ∂μ₁| + |∫ q, (Φ_U q - g_net q) ∂μ₂|) :=
                (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
            _ ≤ (2 : ℝ) ^ L_lip *
                  MeasureTheory.narrowDist net_U
                    (ξ : FiniteMeasure (TimeInterval T × U))
                    (ξ' : FiniteMeasure (TimeInterval T × U)) +
                  (δ_mod + δ_mod) :=
                add_le_add hlip_nd (add_le_add hb1 hb2)
            _ = (2 : ℝ) ^ L_lip *
                  MeasureTheory.narrowDist net_U
                    (ξ : FiniteMeasure (TimeInterval T × U))
                    (ξ' : FiniteMeasure (TimeInterval T × U)) +
                  2 * (ε / (12 * (d_pos * (K_C + 1) + 1))) := by dsimp only [δ_mod]; ring
        have hc_pos : 0 < K_C + 1 := by positivity
        have hscale_eq : ∀ q : TimeInterval T × U,
            timeRamp hT (N + 1) n q.1 * (φ_z q) i = (K_C + 1) * Φ_U q := by
          intro q
          change timeRamp hT (N + 1) n q.1 * (φ_z q) i =
            (K_C + 1) * ((K_C + 1)⁻¹ * (timeRamp hT (N + 1) n q.1 * (φ_z q) i))
          rw [mul_inv_cancel_left₀ hc_pos.ne']
        simp_rw [hscale_eq, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos hc_pos]
        exact mul_le_mul_of_nonneg_left hΦU_int hc_pos.le
      have hv_coord : ∀ i : Fin d,
          diff_ramp i = (∫ q : TimeInterval T × U, timeRamp hT (N + 1) n q.1 * (φ_z q) i
              ∂((ξ : FiniteMeasure (TimeInterval T × U)) : Measure _)) -
            (∫ q : TimeInterval T × U, timeRamp hT (N + 1) n q.1 * (φ_z q) i
              ∂((ξ' : FiniteMeasure (TimeInterval T × U)) : Measure _)) := by
        intro i
        let proj : StateSpace d →L[ℝ] ℝ := PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin d ↦ ℝ) i
        have h1 := proj.integral_comp_comm
          (φ := fun q : TimeInterval T × U ↦ timeRamp hT (N + 1) n q.1 • φ_z q)
          (integrable_of_continuous_relaxedControl ξ
            (((continuous_timeRamp hT (N + 1) n).comp continuous_fst).smul hφz_cont))
        have h2 := proj.integral_comp_comm
          (φ := fun q : TimeInterval T × U ↦ timeRamp hT (N + 1) n q.1 • φ_z q)
          (integrable_of_continuous_relaxedControl ξ'
            (((continuous_timeRamp hT (N + 1) n).comp continuous_fst).smul hφz_cont))
        simp only [RelaxedControl.measure_def] at h1 h2
        change proj diff_ramp = _
        dsimp only [diff_ramp]
        rw [map_sub, ← h1, ← h2]
        rfl
      have hsum_bound : ‖diff_ramp‖ ≤ ∑ i : Fin d,
          (K_C + 1) * ((2 : ℝ) ^ L_lip *
            MeasureTheory.narrowDist net_U
              (ξ : FiniteMeasure (TimeInterval T × U))
              (ξ' : FiniteMeasure (TimeInterval T × U)) +
            2 * (ε / (12 * (d_pos * (K_C + 1) + 1)))) := by
        calc ‖diff_ramp‖
            ≤ ∑ i : Fin d, |diff_ramp i| := stateSpace_norm_le_sum_abs diff_ramp
          _ = ∑ i : Fin d, |(∫ q : TimeInterval T × U, timeRamp hT (N + 1) n q.1 * (φ_z q) i
                ∂((ξ : FiniteMeasure (TimeInterval T × U)) : Measure _)) -
              (∫ q : TimeInterval T × U, timeRamp hT (N + 1) n q.1 * (φ_z q) i
                ∂((ξ' : FiniteMeasure (TimeInterval T × U)) : Measure _))| := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hv_coord i]
          _ ≤ ∑ i : Fin d, (K_C + 1) * ((2 : ℝ) ^ L_lip *
                MeasureTheory.narrowDist net_U
                  (ξ : FiniteMeasure (TimeInterval T × U))
                  (ξ' : FiniteMeasure (TimeInterval T × U)) +
                2 * (ε / (12 * (d_pos * (K_C + 1) + 1)))) :=
              Finset.sum_le_sum fun i _ ↦ hcoord_ramp i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_bound
      calc ‖diff_ramp‖
          ≤ (d : ℝ) * ((K_C + 1) * ((2 : ℝ) ^ L_lip *
              MeasureTheory.narrowDist net_U
                (ξ : FiniteMeasure (TimeInterval T × U))
                (ξ' : FiniteMeasure (TimeInterval T × U)) +
              2 * (ε / (12 * (d_pos * (K_C + 1) + 1))))) := hsum_bound
        _ = (d : ℝ) * (K_C + 1) * (2 * (ε / (12 * (d_pos * (K_C + 1) + 1)))) +
              M_lip * MeasureTheory.narrowDist net_U
                (ξ : FiniteMeasure (TimeInterval T × U))
                (ξ' : FiniteMeasure (TimeInterval T × U)) := by
            dsimp only [M_lip]; ring
  let A1 := ∫ w : TimeInterval T × U in {w | w.1.1 ≤ s.1.1},
    phiMinor f m y (fun x₀' ξ'' ↦ T₀ (x₀', ξ'')) w.1 x₀ ξ w.2
      ∂((ξ : FiniteMeasure (TimeInterval T × U)) : Measure _)
  let B1 := ∫ q : TimeInterval T × U, timeRamp hT (N + 1) n q.1 • φ_z q
    ∂((ξ : FiniteMeasure (TimeInterval T × U)) : Measure _)
  let B2 := ∫ q : TimeInterval T × U, timeRamp hT (N + 1) n q.1 • φ_z q
    ∂((ξ' : FiniteMeasure (TimeInterval T × U)) : Measure _)
  let A2 := ∫ w : TimeInterval T × U in {w | w.1.1 ≤ s.1.1},
    phiMinor f m y (fun x₀' ξ'' ↦ T₀ (x₀', ξ'')) w.1 x₀ ξ w.2
      ∂((ξ' : FiniteMeasure (TimeInterval T × U)) : Measure _)
  have hdecomp : A1 - A2 = (A1 - B1) + diff_ramp + (B2 - A2) := by
    dsimp only [diff_ramp]; abel
  have hmod_le_sixth :
      (d : ℝ) * (K_C + 1) * (2 * (ε / (12 * (d_pos * (K_C + 1) + 1)))) ≤ ε / 6 := by
    have hd_le : (d : ℝ) ≤ d_pos := le_max_left _ _
    have hnum : (d : ℝ) * (K_C + 1) * 2 ≤ 2 * (d_pos * (K_C + 1) + 1) := by
      have hmul : (d : ℝ) * (K_C + 1) ≤ d_pos * (K_C + 1) :=
        mul_le_mul_of_nonneg_right hd_le (by positivity)
      linarith only [hmul]
    calc (d : ℝ) * (K_C + 1) * (2 * (ε / (12 * (d_pos * (K_C + 1) + 1))))
        = ((d : ℝ) * (K_C + 1) * 2) * (ε / (12 * (d_pos * (K_C + 1) + 1))) := by ring
      _ ≤ (2 * (d_pos * (K_C + 1) + 1)) * (ε / (12 * (d_pos * (K_C + 1) + 1))) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = ε / 6 := by
          have hne : d_pos * (K_C + 1) + 1 ≠ 0 := by positivity
          field_simp [hne]; ring
  have hramp_le_sixth : 2 * (K_C * (T / ((N + 1 : ℕ) : ℝ))) ≤ ε / 6 := by
    by_cases hd0 : d = 0
    · have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hdiv := (div_lt_iff₀ hε).mp hN
      push_cast at hdiv ⊢
      have h1_eq : 2 * (K_C * (T / ((N : ℝ) + 1))) = 2 * K_C * T / ((N : ℝ) + 1) := by ring
      rw [h1_eq, div_le_iff₀ hpos]
      have hd_pos1 : (1 : ℝ) ≤ d_pos := le_max_right _ _
      have h2a : 2 * K_C * T ≤ 2 * d_pos * (K_C + 1) * T := by
        have hmul1 : K_C ≤ d_pos * (K_C + 1) := by
          calc K_C ≤ 1 * (K_C + 1) := by linarith
            _ ≤ d_pos * (K_C + 1) := mul_le_mul_of_nonneg_right hd_pos1 (by positivity)
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmul1 zero_le_two) hT.le).trans_eq (by ring)
      have h2b : 2 * d_pos * (K_C + 1) * T ≤ ε / 6 * ((N : ℝ) + 1) := by
        linarith only [hdiv, hε]
      exact h2a.trans h2b
    · have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd0)
      have h1 : 2 * (K_C * (T / ((N + 1 : ℕ) : ℝ))) ≤
          (d : ℝ) * (2 * (K_C * (T / ((N + 1 : ℕ) : ℝ)))) := by
        have hmul := mul_le_mul_of_nonneg_right hd1
          (show 0 ≤ 2 * (K_C * (T / ((N + 1 : ℕ) : ℝ))) by positivity)
        linarith only [hmul]
      exact h1.trans hN_err.le
  have hramp2' : ‖B2 - A2‖ ≤ K_C * (T / ((N + 1 : ℕ) : ℝ)) := by
    rw [norm_sub_rev]
    exact hramp2
  have hstep1 : ‖A1 - A2‖ ≤ ‖A1 - B1‖ + ‖diff_ramp‖ + ‖B2 - A2‖ := by
    calc ‖A1 - A2‖
        = ‖(A1 - B1) + diff_ramp + (B2 - A2)‖ := congrArg norm hdecomp
      _ ≤ ‖(A1 - B1) + diff_ramp‖ + ‖B2 - A2‖ := norm_add_le _ _
      _ ≤ ‖A1 - B1‖ + ‖diff_ramp‖ + ‖B2 - A2‖ := add_le_add (norm_add_le _ _) le_rfl
  have hstep2 : ‖A1 - B1‖ + ‖diff_ramp‖ + ‖B2 - A2‖ ≤
      2 * (K_C * (T / ((N + 1 : ℕ) : ℝ))) +
        (d : ℝ) * (K_C + 1) * (2 * (ε / (12 * (d_pos * (K_C + 1) + 1)))) +
        M_lip * MeasureTheory.narrowDist net_U
          (ξ : FiniteMeasure (TimeInterval T × U))
          (ξ' : FiniteMeasure (TimeInterval T × U)) := by
    have hsum := add_le_add (add_le_add hramp1 hdiff_ramp) hramp2'
    let a := K_C * (T / ((N + 1 : ℕ) : ℝ))
    let b := (d : ℝ) * (K_C + 1) * (2 * (ε / (12 * (d_pos * (K_C + 1) + 1))))
    let c_nd := M_lip * MeasureTheory.narrowDist net_U
      (ξ : FiniteMeasure (TimeInterval T × U))
      (ξ' : FiniteMeasure (TimeInterval T × U))
    have heq : a + (b + c_nd) + a = 2 * a + b + c_nd := by ring
    exact hsum.trans_eq heq
  have hstep3 : 2 * (K_C * (T / ((N + 1 : ℕ) : ℝ))) +
      (d : ℝ) * (K_C + 1) * (2 * (ε / (12 * (d_pos * (K_C + 1) + 1)))) +
      M_lip * MeasureTheory.narrowDist net_U
        (ξ : FiniteMeasure (TimeInterval T × U))
        (ξ' : FiniteMeasure (TimeInterval T × U)) ≤
      ε / 3 +
        M_lip * MeasureTheory.narrowDist net_U
          (ξ : FiniteMeasure (TimeInterval T × U))
          (ξ' : FiniteMeasure (TimeInterval T × U)) := by
    have h12 : 2 * (K_C * (T / ((N + 1 : ℕ) : ℝ))) +
        (d : ℝ) * (K_C + 1) * (2 * (ε / (12 * (d_pos * (K_C + 1) + 1)))) ≤ ε / 3 := by
      linarith only [hramp_le_sixth, hmod_le_sixth]
    exact add_le_add h12 le_rfl
  exact hstep1.trans (hstep2.trans hstep3)

/-- Proposition 6.2: for `1 ≤ p < ∞`, along couplings
`πs k` between `α` and `αs k` with vanishing `L^p` transport cost, the `L^p(πs k)` norm of
`sup_{s ∈ [0, t]} hatA ...` converges to `0`. -/
theorem tendsto_integral_minor_coupling {T A : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp0 : p ≠ 0) (hp : p ≠ ∞) {d d' : ℕ} {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (hT : 0 < T) (hA : 0 ≤ A) {f : MinorDynamics T p d d' U V} (hf : IsSLLL0 A f)
    {m₀ : WassSpace p d} {α : MinorControlDist T p d U m₀}
    {m₀s : ℕ → WassSpace p d} {αs : ∀ k : ℕ, MinorControlDist T p d U (m₀s k)}
    {ζ : RelaxedControl T V} {m : C(TimeInterval T, WassSpace p d)} {y : CurveSpace T d'}
    {T₀ : StateSpace d × RelaxedControl T U → CurveSpace T d}
    (hT₀_meas : Measurable T₀)
    (hT₀_traj : ∀ q : StateSpace d × RelaxedControl T U, IsMinorTraj f m y q.1 q.2 ζ (T₀ q))
    {πs : ℕ → Measure ((StateSpace d × RelaxedControl T U) ×
      (StateSpace d × RelaxedControl T U))}
    (hπs : ∀ k : ℕ, TauCeti.IsCoupling (πs k)
      ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _)
      ((αs k : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _))
    (hW_lim : Tendsto (fun k : ℕ ↦
        (eLpNorm (fun z : (StateSpace d × RelaxedControl T U) ×
          (StateSpace d × RelaxedControl T U) ↦ edist z.1 z.2) p (πs k)).toReal)
      atTop (𝓝 0))
    (t : TimeInterval T) :
    Tendsto (fun k : ℕ ↦
        (eLpNorm (fun z : (StateSpace d × RelaxedControl T U) ×
          (StateSpace d × RelaxedControl T U) ↦
          ENNReal.ofReal (⨆ s : subTimeInterval T t,
            hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2)) p (πs k)).toReal)
      atTop (𝓝 0) := by
  let Ω := (StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U)
  let H : Ω → ℝ := fun z ↦ ⨆ s : subTimeInterval T t,
    hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2
  have hT₀_cont : Continuous T₀ := continuous_minorTraj_family hT hf hT₀_traj
  obtain ⟨z_arb⟩ := nonempty_of_isProbabilityMeasure
    (μ := (α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)).toMeasure)
  have : Nonempty U := nonempty_of_relaxedControl hT z_arb.2
  have : Nonempty V := nonempty_of_relaxedControl hT ζ
  have hcont_m : Continuous (fun r : TimeInterval T ↦ momentNorm p (m r)) := by
    simp_rw [momentNorm_eq_dist_dirac]
    exact continuous_const.dist m.continuous
  have hcont_y : Continuous (fun r : TimeInterval T ↦ ‖y r‖) := continuous_norm.comp y.continuous
  obtain ⟨cm, -, hcm⟩ := isCompact_univ.exists_isMaxOn (⟨⟨0, ⟨le_rfl, hT.le⟩⟩, Set.mem_univ _⟩)
    hcont_m.continuousOn
  obtain ⟨cy, -, hcy⟩ := isCompact_univ.exists_isMaxOn (⟨⟨0, ⟨le_rfl, hT.le⟩⟩, Set.mem_univ _⟩)
    hcont_y.continuousOn
  let c : ℝ := max (momentNorm p (m cm)) ‖y cy‖
  have hc_nn : 0 ≤ c := le_trans (momentNorm_nonneg p _) (le_max_left _ _)
  have hmc : ∀ r : TimeInterval T, momentNorm p (m r) ≤ c := fun r ↦
    (isMaxOn_iff.mp hcm r (Set.mem_univ r)).trans (le_max_left _ _)
  have hyc : ∀ r : TimeInterval T, ‖y r‖ ≤ c := fun r ↦
    (isMaxOn_iff.mp hcy r (Set.mem_univ r)).trans (le_max_right _ _)
  let K_x : ℝ := (1 + A * (1 + 2 * c) * T) * Real.exp (A * T)
  let K_φ : ℝ := A * (1 + K_x + 2 * c)
  have hKφ_nn : 0 ≤ K_φ := by positivity
  have hφ_bound : ∀ (r : TimeInterval T) (q : StateSpace d × RelaxedControl T U) (u : U),
      ‖phiMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) r q.1 q.2 u‖ ≤ K_φ * (1 + ‖q.1‖) := by
    intro r q u
    rw [phiMinor_apply]
    have hx_le := norm_isMinorTraj_le hT hA hc_nn hf hmc hyc (hT₀_traj q) r
    have hxK : ‖T₀ q r‖ ≤ K_x * (1 + ‖q.1‖) := by
      have h1 : ‖q.1‖ + A * (1 + 2 * c) * T ≤ (1 + A * (1 + 2 * c) * T) * (1 + ‖q.1‖) := by
        have hnz : 0 ≤ ‖q.1‖ := norm_nonneg q.1
        have hAT : 0 ≤ A * (1 + 2 * c) * T := by positivity
        calc ‖q.1‖ + A * (1 + 2 * c) * T
            ≤ 1 + ‖q.1‖ + A * (1 + 2 * c) * T + A * (1 + 2 * c) * T * ‖q.1‖ := by
              linarith [mul_nonneg hAT hnz]
          _ = (1 + A * (1 + 2 * c) * T) * (1 + ‖q.1‖) := by ring
      calc ‖T₀ q r‖
          ≤ (‖q.1‖ + A * (1 + 2 * c) * T) * Real.exp (A * T) := hx_le
        _ ≤ ((1 + A * (1 + 2 * c) * T) * (1 + ‖q.1‖)) * Real.exp (A * T) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = K_x * (1 + ‖q.1‖) := by dsimp only [K_x]; ring
    have hsub := hf.1 r (T₀ q r) (m r) (y r) u (Classical.arbitrary V)
    have hnn2 : 0 ≤ ‖f.fII r (T₀ q r) (m r) (y r) (Classical.arbitrary V)‖ := norm_nonneg _
    have hm_le := hmc r
    have hy_le := hyc r
    have harg : 1 + ‖T₀ q r‖ + momentNorm p (m r) + ‖y r‖ ≤ (1 + K_x + 2 * c) * (1 + ‖q.1‖) := by
      have hnz : 0 ≤ ‖q.1‖ := norm_nonneg q.1
      have hc2 : 0 ≤ 2 * c := by positivity
      linarith [mul_nonneg hc2 hnz]
    calc ‖f.fI r (T₀ q r) (m r) (y r) u‖
        ≤ ‖f.fI r (T₀ q r) (m r) (y r) u‖ +
            ‖f.fII r (T₀ q r) (m r) (y r) (Classical.arbitrary V)‖ := le_add_of_nonneg_right hnn2
      _ ≤ A * (1 + ‖T₀ q r‖ + momentNorm p (m r) + ‖y r‖) := hsub
      _ ≤ A * ((1 + K_x + 2 * c) * (1 + ‖q.1‖)) := mul_le_mul_of_nonneg_left harg hA
      _ = K_φ * (1 + ‖q.1‖) := by dsimp only [K_φ]; ring
  let K_H : ℝ := 2 * T * K_φ
  have hKH_nn : 0 ≤ K_H := by positivity
  have hH_lin : ∀ z : Ω, H z ≤ K_H * (1 + ‖z.1.1‖) := by
    intro z
    refine ciSup_le fun s ↦ ?_
    rw [hatA_apply]
    simp_rw [phiMinor_apply]
    have hcont_φ : Continuous (fun w : TimeInterval T × U ↦
        f.fI w.1 (T₀ z.1 w.1) (m w.1) (y w.1) w.2) :=
      f.continuous_fI.comp (continuous_fst.prodMk
        (((T₀ z.1).continuous.comp continuous_fst).prodMk
          ((m.continuous.comp continuous_fst).prodMk
            ((y.continuous.comp continuous_fst).prodMk continuous_snd))))
    have hb1 := norm_setIntegral_relaxedControl_le hT.le z.1.2 s.1 hcont_φ
      (M := fun _ : TimeInterval T ↦ K_φ * (1 + ‖z.1.1‖)) continuous_const fun w ↦ by
        have hb := hφ_bound w.1 z.1 w.2
        rwa [phiMinor_apply] at hb
    have hb2 := norm_setIntegral_relaxedControl_le hT.le z.2.2 s.1 hcont_φ
      (M := fun _ : TimeInterval T ↦ K_φ * (1 + ‖z.1.1‖)) continuous_const fun w ↦ by
        have hb := hφ_bound w.1 z.1 w.2
        rwa [phiMinor_apply] at hb
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at hb1 hb2
    have hs_le : K_φ * (1 + ‖z.1.1‖) * s.1.1 ≤ K_φ * (1 + ‖z.1.1‖) * T :=
      mul_le_mul_of_nonneg_left s.1.2.2 (by positivity)
    calc ‖(∫ w : TimeInterval T × U in {w | w.1.1 ≤ s.1.1},
            f.fI w.1 (T₀ z.1 w.1) (m w.1) (y w.1) w.2
              ∂((z.1.2 : FiniteMeasure (TimeInterval T × U)) : Measure _)) -
          (∫ w : TimeInterval T × U in {w | w.1.1 ≤ s.1.1},
            f.fI w.1 (T₀ z.1 w.1) (m w.1) (y w.1) w.2
              ∂((z.2.2 : FiniteMeasure (TimeInterval T × U)) : Measure _))‖
        ≤ ‖∫ w : TimeInterval T × U in {w | w.1.1 ≤ s.1.1},
              f.fI w.1 (T₀ z.1 w.1) (m w.1) (y w.1) w.2
                ∂((z.1.2 : FiniteMeasure (TimeInterval T × U)) : Measure _)‖ +
            ‖∫ w : TimeInterval T × U in {w | w.1.1 ≤ s.1.1},
              f.fI w.1 (T₀ z.1 w.1) (m w.1) (y w.1) w.2
                ∂((z.2.2 : FiniteMeasure (TimeInterval T × U)) : Measure _)‖ := norm_sub_le _ _
      _ ≤ K_φ * (1 + ‖z.1.1‖) * T + K_φ * (1 + ‖z.1.1‖) * T :=
          add_le_add (hb1.trans hs_le) (hb2.trans hs_le)
      _ = K_H * (1 + ‖z.1.1‖) := by dsimp only [K_H]; ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Step 1: Uniform tail truncation in `x₀` via fixed first marginal `m₀`
  let m₀M : Measure (StateSpace d) := (m₀ : ProbabilityMeasure (StateSpace d)).toMeasure
  have hm₀_fin : eLpNorm (fun x : StateSpace d ↦ ENNReal.ofReal (K_H * (1 + ‖x‖))) p m₀M < ∞ := by
    have htri := @eLpNorm_add_le _ ℝ≥0∞ _ _ _ p m₀M
      (fun _ : StateSpace d ↦ ENNReal.ofReal K_H)
      (fun x : StateSpace d ↦ ENNReal.ofReal K_H * ‖x‖ₑ) _ Fact.out
    have hc1 : eLpNorm (fun _ : StateSpace d ↦ ENNReal.ofReal K_H) p m₀M = ENNReal.ofReal K_H := by
      rw [eLpNorm_const (ENNReal.ofReal K_H) hp0 (IsProbabilityMeasure.ne_zero m₀M),
        measure_univ, ENNReal.one_rpow, mul_one, eNorm_eq_self]
    have hc2 : eLpNorm (fun x : StateSpace d ↦ ENNReal.ofReal K_H * ‖x‖ₑ) p m₀M =
        ENNReal.ofReal K_H * ENNReal.ofReal (momentNorm p m₀) := by
      rw [eLpNorm_const_mul_enorm hp0 hp hKH_nn (by fun_prop), eLpNorm_norm_eq_ofReal_momentNorm m₀]
    have hrew : (fun x : StateSpace d ↦ ENNReal.ofReal (K_H * (1 + ‖x‖))) =
        (fun x : StateSpace d ↦ ENNReal.ofReal K_H + ENNReal.ofReal K_H * ‖x‖ₑ) := by
      funext x
      rw [mul_add, mul_one, ENNReal.ofReal_add hKH_nn (mul_nonneg hKH_nn (norm_nonneg _)),
        ENNReal.ofReal_mul hKH_nn, ofReal_norm]
    rw [hrew]
    exact lt_of_le_of_lt (htri.trans (by rw [hc1, hc2]))
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)
  have htail_lim : Tendsto (fun C : ℕ ↦
      ∫⁻ x : StateSpace d,
        ({x : StateSpace d | (C : ℝ) ≤ ‖x‖}.indicator
          (fun x ↦ ENNReal.ofReal (K_H * (1 + ‖x‖))) x) ^ p.toReal ∂m₀M) atTop (𝓝 0) := by
    have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hdom := tendsto_lintegral_of_dominated_convergence (μ := m₀M)
      (F := fun (C : ℕ) (x : StateSpace d) ↦
        ({x : StateSpace d | (C : ℝ) ≤ ‖x‖}.indicator
          (fun x ↦ ENNReal.ofReal (K_H * (1 + ‖x‖))) x) ^ p.toReal)
      (f := fun _ : StateSpace d ↦ (0 : ℝ≥0∞))
      (fun x : StateSpace d ↦ ENNReal.ofReal (K_H * (1 + ‖x‖)) ^ p.toReal)
      (fun C : ℕ ↦ (((ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_const.add continuous_norm.measurable))).indicator
        (isClosed_le continuous_const continuous_norm).measurableSet).pow_const p.toReal))
      (fun C : ℕ ↦ ae_of_all _ fun x ↦ by
        dsimp only
        by_cases hx : (C : ℝ) ≤ ‖x‖
        · rw [Set.indicator_of_mem (show x ∈ {x | (C : ℝ) ≤ ‖x‖} from hx)]
        · rw [Set.indicator_of_notMem (show x ∉ {x | (C : ℝ) ≤ ‖x‖} from hx),
            ENNReal.zero_rpow_of_pos hq_pos]
          exact bot_le)
      (by
        have hm_lin : AEMeasurable (fun x : StateSpace d ↦ ENNReal.ofReal (K_H * (1 + ‖x‖))) m₀M :=
          (ENNReal.measurable_ofReal.comp
            (measurable_const.mul (measurable_const.add continuous_norm.measurable))).aemeasurable
        rw [← eLpNorm_rpow_eq_lintegral hp0 hp hm_lin]
        exact (ENNReal.rpow_lt_top_of_nonneg hq_pos.le hm₀_fin.ne).ne)
      (ae_of_all _ fun x ↦ by
        obtain ⟨C₀, hC₀⟩ := exists_nat_gt ‖x‖
        have hev : ∀ᶠ C : ℕ in atTop,
            ({x : StateSpace d | (C : ℝ) ≤ ‖x‖}.indicator
              (fun x ↦ ENNReal.ofReal (K_H * (1 + ‖x‖))) x) ^ p.toReal = 0 := by
          filter_upwards [eventually_ge_atTop C₀] with C hC
          have hgt : ‖x‖ < (C : ℝ) := hC₀.trans_le (Nat.cast_le.mpr hC)
          rw [Set.indicator_of_notMem (show x ∉ {x | (C : ℝ) ≤ ‖x‖} from not_le.mpr hgt),
            ENNReal.zero_rpow_of_pos hq_pos]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    simpa only [lintegral_zero] using hdom
  have hε2_rpow : 0 < ENNReal.ofReal (ε / 2) ^ p.toReal :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (half_pos hε)) ENNReal.ofReal_ne_top
  obtain ⟨C, hC_tail⟩ := (htail_lim.eventually (gt_mem_nhds hε2_rpow)).exists
  -- Step 2: Ball bound via time-grid ramps and Pasch–Hausdorff Lipschitz approximation
  let net_U := MeasureTheory.defaultUnitLipschitzNet (TimeInterval T × U)
  obtain ⟨M_lip, hMlip_nn, hH_ball⟩ :=
    exists_narrowDist_bound_on_ball hT f m y hT₀_cont K_φ hKφ_nn hφ_bound C t hε
  -- Step 3: Combine ball bound + narrow metric continuity + tail bound in `L^p(πs k)`
  let nd_fn : RelaxedControl T U × RelaxedControl T U → ℝ := fun q ↦
    MeasureTheory.narrowDist net_U
      (q.1 : FiniteMeasure (TimeInterval T × U))
      (q.2 : FiniteMeasure (TimeInterval T × U))
  have hnd_cont : Continuous nd_fn := by
    have hcoe : Continuous (fun ξ : RelaxedControl T U ↦
        (ξ : FiniteMeasure (TimeInterval T × U))) := continuous_subtype_val
    exact (MeasureTheory.continuous_narrowDist net_U).comp
      ((hcoe.comp continuous_fst).prodMk (hcoe.comp continuous_snd))
  have hnd_nn : ∀ q : RelaxedControl T U × RelaxedControl T U, 0 ≤ nd_fn q := fun q ↦
    MeasureTheory.narrowDist_nonneg net_U _ _
  have hcomp_1 : IsCompact (Set.univ : Set (RelaxedControl T U)) := isCompact_univ
  have hcomp_pair : IsCompact (Set.univ : Set (RelaxedControl T U × RelaxedControl T U)) :=
    Set.univ_prod_univ ▸ hcomp_1.prod hcomp_1
  have hne_pair : (Set.univ : Set (RelaxedControl T U × RelaxedControl T U)).Nonempty :=
    ⟨(z_arb.2, z_arb.2), Set.mem_univ _⟩
  obtain ⟨q_max, -, hq_max⟩ := hcomp_pair.exists_isMaxOn hne_pair hnd_cont.continuousOn
  obtain ⟨D_nd, hDnd_nn, hDnd_bound⟩ :
      ∃ D_nd : ℝ, 0 ≤ D_nd ∧ ∀ q, nd_fn q ≤ D_nd :=
    ⟨nd_fn q_max, hnd_nn q_max, fun q ↦ isMaxOn_iff.mp hq_max q (Set.mem_univ q)⟩
  have hunif_nd := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hnd_cont)
    (ε / (12 * (M_lip + 1))) (by positivity)
  obtain ⟨η, hη, hη_nd⟩ := hunif_nd
  have hη_small : ∀ ξ₁ ξ₂ : RelaxedControl T U, dist ξ₁ ξ₂ < η →
      M_lip * nd_fn (ξ₁, ξ₂) ≤ ε / 12 := by
    intro ξ₁ ξ₂ hdist
    have hd_pair : dist (ξ₁, ξ₂) (ξ₂, ξ₂) < η := by
      simpa [Prod.dist_eq] using hdist
    have hnd_diag : nd_fn (ξ₂, ξ₂) = 0 := MeasureTheory.narrowDist_self net_U _
    have hnd_lt : nd_fn (ξ₁, ξ₂) < ε / (12 * (M_lip + 1)) := by
      have h := hη_nd hd_pair
      rw [Real.dist_eq, hnd_diag, sub_zero, abs_of_nonneg (hnd_nn _)] at h
      exact h
    have hden_pos : 0 < 12 * (M_lip + 1) := by positivity
    calc M_lip * nd_fn (ξ₁, ξ₂)
        ≤ M_lip * (ε / (12 * (M_lip + 1))) := mul_le_mul_of_nonneg_left hnd_lt.le hMlip_nn
      _ ≤ (M_lip + 1) * (ε / (12 * (M_lip + 1))) := by gcongr; linarith
      _ = ε / 12 := by
          have hne : M_lip + 1 ≠ 0 := by positivity
          field_simp [hne]
  let T₁ : Ω → ℝ≥0∞ := fun z ↦
    {x : StateSpace d | (C : ℝ) ≤ ‖x‖}.indicator
      (fun x ↦ ENNReal.ofReal (K_H * (1 + ‖x‖))) z.1.1
  let T₂ : Ω → ℝ≥0∞ := fun _ ↦ ENNReal.ofReal (ε / 3 + ε / 12)
  let S_nd : Set Ω := {z : Ω | η ≤ dist z.1.2 z.2.2}
  let T₃ : Ω → ℝ≥0∞ := S_nd.indicator (fun _ ↦ ENNReal.ofReal (M_lip * D_nd))
  have hS_meas : MeasurableSet S_nd :=
    (isClosed_le continuous_const
      ((continuous_snd.comp continuous_fst).dist
        (continuous_snd.comp continuous_snd))).measurableSet
  have hpt_all : ∀ z : Ω, ENNReal.ofReal (H z) ≤ T₁ z + T₂ z + T₃ z := by
    intro z
    by_cases hxC : (C : ℝ) ≤ ‖z.1.1‖
    · have h1 : ENNReal.ofReal (H z) ≤ T₁ z := by
        dsimp only [T₁]
        rw [Set.indicator_of_mem (show z.1.1 ∈ {x | (C : ℝ) ≤ ‖x‖} from hxC)]
        exact ENNReal.ofReal_le_ofReal (hH_lin z)
      exact h1.trans ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le))
    · push Not at hxC
      have hb : H z ≤ ε / 3 + M_lip * nd_fn (z.1.2, z.2.2) := by
        simpa only [H, hatA_apply] using hH_ball z.1.1 z.1.2 z.2.2 hxC.le
      by_cases hηz : η ≤ dist z.1.2 z.2.2
      · have h3 : ENNReal.ofReal (M_lip * nd_fn (z.1.2, z.2.2)) ≤ T₃ z := by
          dsimp only [T₃]
          rw [Set.indicator_of_mem (show z ∈ S_nd from hηz)]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (hDnd_bound _) hMlip_nn)
        have h2 : ENNReal.ofReal (ε / 3) ≤ T₂ z :=
          ENNReal.ofReal_le_ofReal (by linarith)
        calc ENNReal.ofReal (H z)
            ≤ ENNReal.ofReal (ε / 3 + M_lip * nd_fn (z.1.2, z.2.2)) :=
              ENNReal.ofReal_le_ofReal hb
          _ = ENNReal.ofReal (ε / 3) + ENNReal.ofReal (M_lip * nd_fn (z.1.2, z.2.2)) :=
              ENNReal.ofReal_add (by positivity)
                (mul_nonneg hMlip_nn (hnd_nn _))
          _ ≤ T₂ z + T₃ z := add_le_add h2 h3
          _ ≤ T₁ z + T₂ z + T₃ z := by
              rw [add_assoc]; exact le_add_of_nonneg_left bot_le
      · push Not at hηz
        have h2 : ENNReal.ofReal (H z) ≤ T₂ z :=
          ENNReal.ofReal_le_ofReal (hb.trans (add_le_add le_rfl (hη_small z.1.2 z.2.2 hηz)))
        calc ENNReal.ofReal (H z)
            ≤ T₂ z := h2
          _ ≤ T₁ z + T₂ z := le_add_of_nonneg_left bot_le
          _ ≤ T₁ z + T₂ z + T₃ z := le_add_of_nonneg_right bot_le
  have hS_lim : Tendsto (fun k : ℕ ↦ πs k S_nd) atTop (𝓝 0) := by
    have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hη_pow_pos : (0 : ℝ≥0∞) < ENNReal.ofReal η ^ p.toReal :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hη) ENNReal.ofReal_ne_top
    have hη_pow_ne_top : ENNReal.ofReal η ^ p.toReal ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top
    have hW_eLp :
        Tendsto (fun k : ℕ ↦ eLpNorm (fun z : Ω ↦ edist z.1 z.2) p (πs k)) atTop (𝓝 0) := by
      have hfin_ed : ∀ k : ℕ, eLpNorm (fun z : Ω ↦ edist z.1 z.2) p (πs k) ≠ ∞ := by
        intro k
        have h1 : eLpNorm (fun z : Ω ↦ edist z.1 z.2) p (πs k) ≤
            eLpNorm (fun z : Ω ↦ ‖z.1.1‖ₑ + ‖z.2.1‖ₑ + ENNReal.ofReal
              (Metric.diam (Set.univ : Set (RelaxedControl T U)))) p (πs k) := by
          refine eLpNorm_mono_eNorm (continuous_edist.measurable.aestronglyMeasurable) fun z ↦ ?_
          rw [eNorm_eq_self, Prod.edist_eq, edist_dist, dist_eq_norm, edist_dist]
          have htri : ‖z.1.1 - z.2.1‖ ≤ ‖z.1.1‖ + ‖z.2.1‖ := norm_sub_le _ _
          have hd_le : dist z.1.2 z.2.2 ≤ Metric.diam (Set.univ : Set (RelaxedControl T U)) :=
            Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
          calc max (ENNReal.ofReal ‖z.1.1 - z.2.1‖) (ENNReal.ofReal (dist z.1.2 z.2.2))
              ≤ ENNReal.ofReal ‖z.1.1 - z.2.1‖ + ENNReal.ofReal (dist z.1.2 z.2.2) :=
                max_le (le_add_of_nonneg_right bot_le) (le_add_of_nonneg_left bot_le)
            _ ≤ (‖z.1.1‖ₑ + ‖z.2.1‖ₑ) +
                  ENNReal.ofReal (Metric.diam (Set.univ : Set (RelaxedControl T U))) := by
                refine add_le_add ?_ (ENNReal.ofReal_le_ofReal hd_le)
                rw [← ofReal_norm, ← ofReal_norm,
                  ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
                exact ENNReal.ofReal_le_ofReal htri
        have hα_fst : α.val.toMeasure.map Prod.fst = m₀M := by
          have h : (α.val.map Prod.fst).toMeasure = m₀M :=
            congrArg ProbabilityMeasure.toMeasure α.fst_eq
          rwa [ProbabilityMeasure.toMeasure_map] at h
        have h_fst_map : (πs k).map (Prod.fst ∘ Prod.fst) = m₀M := by
          rw [← Measure.map_map measurable_fst measurable_fst]
          exact (congrArg (Measure.map Prod.fst) (hπs k).fst_eq).trans hα_fst
        have h_snd_map : (πs k).map (Prod.fst ∘ Prod.snd) =
            (m₀s k : ProbabilityMeasure (StateSpace d)).toMeasure := by
          have hαk_fst : (αs k).val.toMeasure.map Prod.fst =
              (m₀s k : ProbabilityMeasure (StateSpace d)).toMeasure := by
            have h : ((αs k).val.map Prod.fst).toMeasure =
                (m₀s k : ProbabilityMeasure (StateSpace d)).toMeasure :=
              congrArg ProbabilityMeasure.toMeasure (αs k).fst_eq
            rwa [ProbabilityMeasure.toMeasure_map] at h
          rw [← Measure.map_map measurable_fst measurable_snd]
          exact (congrArg (Measure.map Prod.fst) (hπs k).snd_eq).trans hαk_fst
        have hn1 : eLpNorm (fun z : Ω ↦ ‖z.1.1‖ₑ) p (πs k) ≠ ∞ := by
          have heq := eLpNorm_map_measure (p := p) (μ := πs k)
            (g := fun x : StateSpace d ↦ ‖x‖ₑ) (f := Prod.fst ∘ Prod.fst)
            continuous_eNorm.aestronglyMeasurable
            (measurable_fst.comp measurable_fst).aemeasurable
          rw [h_fst_map] at heq
          change eLpNorm ((fun x : StateSpace d ↦ ‖x‖ₑ) ∘ Prod.fst ∘ Prod.fst) p (πs k) ≠ ∞
          rw [← heq]
          simpa only [eNorm_eq_self] using
            (show eLpNorm (fun x : StateSpace d ↦ ‖x‖ₑ) p m₀M ≠ ∞ by
              rw [eLpNorm_norm_eq_ofReal_momentNorm m₀]; exact ENNReal.ofReal_ne_top)
        have hn2 : eLpNorm (fun z : Ω ↦ ‖z.2.1‖ₑ) p (πs k) ≠ ∞ := by
          have heq := eLpNorm_map_measure (p := p) (μ := πs k)
            (g := fun x : StateSpace d ↦ ‖x‖ₑ) (f := Prod.fst ∘ Prod.snd)
            continuous_eNorm.aestronglyMeasurable
            (measurable_fst.comp measurable_snd).aemeasurable
          rw [h_snd_map] at heq
          change eLpNorm ((fun x : StateSpace d ↦ ‖x‖ₑ) ∘ Prod.fst ∘ Prod.snd) p (πs k) ≠ ∞
          rw [← heq]
          simpa only [eNorm_eq_self] using
            (show eLpNorm (fun x : StateSpace d ↦ ‖x‖ₑ) p
                (m₀s k : ProbabilityMeasure (StateSpace d)).toMeasure ≠ ∞ by
              rw [eLpNorm_norm_eq_ofReal_momentNorm (m₀s k)]; exact ENNReal.ofReal_ne_top)
        have hn3 : eLpNorm (fun _ : Ω ↦
            ENNReal.ofReal (Metric.diam (Set.univ : Set (RelaxedControl T U)))) p (πs k) ≠ ∞ := by
          have : IsProbabilityMeasure (πs k) :=
            ⟨by rw [← Measure.fst_univ, (hπs k).fst_eq]; exact measure_univ⟩
          rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero (πs k)), measure_univ,
            ENNReal.one_rpow, mul_one, eNorm_eq_self]
          exact ENNReal.ofReal_ne_top
        have ht1 := @eLpNorm_add_le _ ℝ≥0∞ _ _ _ p (πs k)
          (fun z : Ω ↦ ‖z.1.1‖ₑ + ‖z.2.1‖ₑ)
          (fun _ : Ω ↦
            ENNReal.ofReal (Metric.diam (Set.univ : Set (RelaxedControl T U)))) _ Fact.out
        have ht2 := @eLpNorm_add_le _ ℝ≥0∞ _ _ _ p (πs k)
          (fun z : Ω ↦ ‖z.1.1‖ₑ) (fun z : Ω ↦ ‖z.2.1‖ₑ) _ Fact.out
        exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
          ⟨ENNReal.add_ne_top.mpr ⟨hn1, hn2⟩, hn3⟩) (h1.trans (ht1.trans (add_le_add ht2 le_rfl)))
      have hrew_fn : (fun k : ℕ ↦ eLpNorm (fun z : Ω ↦ edist z.1 z.2) p (πs k)) =
          fun k : ℕ ↦ ENNReal.ofReal ((eLpNorm (fun z : Ω ↦ edist z.1 z.2) p (πs k)).toReal) :=
        funext fun k ↦ (ENNReal.ofReal_toReal (hfin_ed k)).symm
      rw [hrew_fn, ← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hW_lim
    have hpow_lim : Tendsto (fun k : ℕ ↦
        (ENNReal.ofReal η ^ p.toReal)⁻¹ *
          eLpNorm (fun z : Ω ↦ edist z.1 z.2) p (πs k) ^ p.toReal) atTop (𝓝 0) := by
      have h0 : (ENNReal.ofReal η ^ p.toReal)⁻¹ * (0 : ℝ≥0∞) ^ p.toReal = 0 := by
        rw [ENNReal.zero_rpow_of_pos hq_pos, mul_zero]
      rw [← h0]
      exact ENNReal.Tendsto.const_mul
        ((ENNReal.continuous_rpow_const (y := p.toReal)).continuousAt.tendsto.comp hW_eLp)
        (Or.inr (ENNReal.inv_ne_top.mpr hη_pow_pos.ne'))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hpow_lim (fun _ ↦ bot_le) (fun k ↦ ?_)
    have hmarkov : ENNReal.ofReal η ^ p.toReal * πs k S_nd ≤
        ∫⁻ z : Ω, edist z.1 z.2 ^ p.toReal ∂(πs k) := by
      calc ENNReal.ofReal η ^ p.toReal * πs k S_nd
          = ∫⁻ _ in S_nd, ENNReal.ofReal η ^ p.toReal ∂(πs k) := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ z in S_nd, edist z.1 z.2 ^ p.toReal ∂(πs k) := by
            refine setLIntegral_mono' hS_meas fun z hz ↦ ?_
            have hle_ed : ENNReal.ofReal η ≤ edist z.1 z.2 := by
              rw [Prod.edist_eq, edist_dist, edist_dist]
              exact (ENNReal.ofReal_le_ofReal hz).trans (le_max_right _ _)
            exact ENNReal.rpow_le_rpow hle_ed hq_pos.le
        _ ≤ ∫⁻ z : Ω, edist z.1 z.2 ^ p.toReal ∂(πs k) := setLIntegral_le_lintegral _ _
    rw [← eLpNorm_rpow_eq_lintegral hp0 hp continuous_edist.measurable.aemeasurable] at hmarkov
    calc πs k S_nd
        = (ENNReal.ofReal η ^ p.toReal)⁻¹ * (ENNReal.ofReal η ^ p.toReal * πs k S_nd) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hη_pow_pos.ne' hη_pow_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal η ^ p.toReal)⁻¹ *
            eLpNorm (fun z : Ω ↦ edist z.1 z.2) p (πs k) ^ p.toReal := by
          gcongr
  have hT₃_lim : Tendsto (fun k : ℕ ↦ eLpNorm T₃ p (πs k)) atTop (𝓝 0) := by
    have hq_inv : 0 < p.toReal⁻¹ := inv_pos.mpr (ENNReal.toReal_pos hp0 hp)
    have hrew : ∀ k : ℕ, eLpNorm T₃ p (πs k) =
        ENNReal.ofReal (M_lip * D_nd) * πs k S_nd ^ p.toReal⁻¹ := by
      intro k
      dsimp only [T₃]
      rw [eLpNorm_indicator_const hS_meas.nullMeasurableSet hp0 hp, eNorm_eq_self, one_div]
    simp_rw [hrew]
    have h0 : ENNReal.ofReal (M_lip * D_nd) * (0 : ℝ≥0∞) ^ p.toReal⁻¹ = 0 := by
      rw [ENNReal.zero_rpow_of_pos hq_inv, mul_zero]
    rw [← h0]
    exact ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_rpow_const (y := p.toReal⁻¹)).continuousAt.tendsto.comp hS_lim)
      (Or.inr ENNReal.ofReal_ne_top)
  have hε12_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 12) := ENNReal.ofReal_pos.mpr (by positivity)
  filter_upwards [hT₃_lim.eventually (gt_mem_nhds hε12_pos)] with k hk_T₃
  have hprob_k : IsProbabilityMeasure (πs k) :=
    ⟨by rw [← Measure.fst_univ, (hπs k).fst_eq]; exact measure_univ⟩
  have hT₁_lt : eLpNorm T₁ p (πs k) < ENNReal.ofReal (ε / 2) := by
    have hα_fst : α.val.toMeasure.map Prod.fst = m₀M := by
      have h : (α.val.map Prod.fst).toMeasure = m₀M :=
        congrArg ProbabilityMeasure.toMeasure α.fst_eq
      rwa [ProbabilityMeasure.toMeasure_map] at h
    have h_fst_map : (πs k).map (Prod.fst ∘ Prod.fst) = m₀M := by
      rw [← Measure.map_map measurable_fst measurable_fst]
      exact (congrArg (Measure.map Prod.fst) (hπs k).fst_eq).trans hα_fst
    have hmeas1 : AEStronglyMeasurable
        ({x : StateSpace d | (C : ℝ) ≤ ‖x‖}.indicator
          (fun x ↦ ENNReal.ofReal (K_H * (1 + ‖x‖)))) m₀M :=
      ((ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_const.add continuous_norm.measurable))).indicator
        (isClosed_le continuous_const continuous_norm).measurableSet).aestronglyMeasurable
    have heq_map : eLpNorm T₁ p (πs k) =
        eLpNorm ({x : StateSpace d | (C : ℝ) ≤ ‖x‖}.indicator
          (fun x ↦ ENNReal.ofReal (K_H * (1 + ‖x‖)))) p m₀M := by
      rw [← h_fst_map]
      exact (eLpNorm_map_measure (p := p) (μ := πs k) (h_fst_map ▸ hmeas1)
        (measurable_fst.comp measurable_fst).aemeasurable).symm
    rw [heq_map]
    have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    refine (ENNReal.rpow_lt_rpow_iff hq_pos).mp ?_
    rw [eLpNorm_rpow_eq_lintegral hp0 hp hmeas1.aemeasurable]
    exact hC_tail
  have hT₂_eq : eLpNorm T₂ p (πs k) = ENNReal.ofReal (ε / 3 + ε / 12) := by
    dsimp only [T₂]
    rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero (πs k)), measure_univ,
      ENNReal.one_rpow, mul_one, eNorm_eq_self]
  have hmeas_H : AEStronglyMeasurable (fun z : Ω ↦ ENNReal.ofReal (H z)) (πs k) := by
    have hH_eq : (fun z : Ω ↦ ENNReal.ofReal (H z)) = fun z : Ω ↦
        ENNReal.ofReal (⨆ s : subTimeInterval T t,
          hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.1.1 z.2.2) := by
      funext z
      simp only [H, hatA_apply]
    rw [hH_eq]
    exact aestronglyMeasurable_sup_hatA_on (π := πs k) hT f m y (T₀ := T₀)
      hT₀_meas (x₀_of := fun q : Ω ↦ q.1.1) (measurable_fst.comp measurable_fst)
      (ξ_of := fun q : Ω ↦ q.1.2) (measurable_snd.comp measurable_fst)
      (ξ'_of := fun q : Ω ↦ q.2.2) (measurable_snd.comp measurable_snd) t
  have ht1 := @eLpNorm_add_le _ ℝ≥0∞ _ _ _ p (πs k) (fun z ↦ T₁ z + T₂ z) T₃ _ Fact.out
  have ht2 := @eLpNorm_add_le _ ℝ≥0∞ _ _ _ p (πs k) T₁ T₂ _ Fact.out
  have htot : eLpNorm (fun z : Ω ↦ ENNReal.ofReal (H z)) p (πs k) <
      ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 3 + ε / 12) + ENNReal.ofReal (ε / 12) := by
    calc eLpNorm (fun z : Ω ↦ ENNReal.ofReal (H z)) p (πs k)
        ≤ eLpNorm (fun z : Ω ↦ T₁ z + T₂ z + T₃ z) p (πs k) :=
          eLpNorm_mono_eNorm hmeas_H fun z ↦ by simpa only [eNorm_eq_self] using hpt_all z
      _ ≤ eLpNorm (fun z ↦ T₁ z + T₂ z) p (πs k) + eLpNorm T₃ p (πs k) := ht1
      _ ≤ eLpNorm T₁ p (πs k) + eLpNorm T₂ p (πs k) + eLpNorm T₃ p (πs k) :=
          add_le_add ht2 le_rfl
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 3 + ε / 12) + ENNReal.ofReal (ε / 12) := by
          have h12 : eLpNorm T₁ p (πs k) + eLpNorm T₂ p (πs k) <
              ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 3 + ε / 12) := by
            rw [hT₂_eq]
            exact ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hT₁_lt
          exact ENNReal.add_lt_add h12 hk_T₃
  have htot_eq : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 3 + ε / 12) +
      ENNReal.ofReal (ε / 12) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [htot_eq] at htot
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top htot).trans_eq
    (ENNReal.toReal_ofReal hε.le)

end MinorIntegralConvergence

end Papers.arxiv_2212_05736
