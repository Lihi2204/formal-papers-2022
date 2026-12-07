module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v2),
   https://arxiv.org/abs/2203.09871v2, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09871.ControllerDesign
public import Papers.arxiv_2203_09871.ParameterComputation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed-Loop Stability and RORP Preservation Under Gain Perturbations

Formalization of the end-to-end closed-loop stability and robust output regulation preservation
results of Subsection 4.3 (`lines 726–750`) of Paunonen and Humaloja (2022)
(`arXiv:2203.09871v2`):

- Scalar Volterra–Gronwall $L^2$-integral inequality (`volterra_l2_gronwall_bound`).
- Uniform finite-horizon perturbation estimate for `canonicalClosedLoop` under unbounded control
  operators $B \in \mathcal{L}(U, X_{-1})$ and small perturbations $\tilde{K}$ of the controller
  output operator $K$, yielding exponential stability preservation
  (`canonicalClosedLoop_isExponentiallyStable_of_norm_outputOp_sub_lt`).
- Preservation of exponential stability and `SolvesRORP` for `generalObserverController` under
  small output gain perturbations (`generalObserver_withOutputOp_solvesRORP_of_norm_sub_lt`),
  full PDE–ODE observer gain perturbations updating both `outputOp` and $\mathcal{G}_1$
  (`generalObserverController_isExponentiallyStable_of_norm_sub_lt`,
  `generalObserverController_solvesRORP_of_norm_sub_lt`),
  small perturbations of $(K_1, H_K)$ (`observerController_perturbed_solvesRORP`), and
  high-order finite-rank orthonormal-basis truncations $H_K^N$
  (`observerController_approxHK_solvesRORP`).

## Main declarations

- `volterra_l2_gronwall_bound`.
- `canonicalClosedLoop_isExponentiallyStable_of_norm_outputOp_sub_lt`.
- `generalObserver_withOutputOp_solvesRORP_of_norm_sub_lt`.
- `generalObserverController_isExponentiallyStable_of_norm_sub_lt`.
- `generalObserverController_solvesRORP_of_norm_sub_lt`.
- `observerController_perturbed_solvesRORP`.
- `observerController_approxHK_solvesRORP`.

## Source correspondence

Compiled source `PauHumCDC22-arXiv-ver2.tex` (`arXiv:2203.09871v2`):
- Subsection 4.3 (`lines 726–750`): Closed-loop exponential stability and RORP preservation for
  sufficiently small perturbations $\tilde{K}$ of $K$, $(\tilde{K}_1, \tilde{H}_K)$ of
  $(K_1, H_K)$, and finite-rank approximations $H_K^N$ ($N$ sufficiently large).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2203_09871

section Gronwall

/-- Scalar integral Gronwall bound: if `g : ℝ → ℝ` is nonnegative and continuous on `[0, ∞)` and
satisfies `g t ≤ A + B * ∫ s in Ioc 0 t, g s` for all `t ∈ [0, T]` (`A, B, T ≥ 0`), then
`g t ≤ A * (1 + B * T * Real.exp (B * T))` on `[0, T]`. -/
theorem volterra_l2_gronwall_bound {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0))
    (_hg_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ g t) {A B T : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hle : ∀ {t : ℝ}, 0 ≤ t → t ≤ T → g t ≤ A + B * ∫ s in Ioc 0 t, g s) :
    ∀ {t : ℝ}, 0 ≤ t → t ≤ T → g t ≤ A * (1 + B * T * Real.exp (B * T)) := by
  intro t ht htT
  have hG_int_T : IntervalIntegrable g volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact ((hg_cont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hG_int : ∀ s ∈ Icc (0 : ℝ) T, IntervalIntegrable g volume 0 s := fun s hs ↦
    hG_int_T.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hs.2)
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  have hG_eq : ∀ {s : ℝ}, 0 ≤ s → G s = ∫ r in Ioc 0 s, g r := fun {s} hs ↦
    intervalIntegral.integral_of_le hs
  have hG_cont : ContinuousOn G (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hG_int_T (left_mem_uIcc (a := 0) (b := T))
  let H : ℝ → ℝ := fun s ↦ G s * Real.exp (-B * s) - A * s
  have hH_cont : ContinuousOn H (Icc 0 T) :=
    (hG_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).sub
      (continuous_const.mul continuous_id).continuousOn
  have hH_deriv : ∀ s ∈ interior (Icc (0 : ℝ) T),
      HasDerivWithinAt H
        ((g s - B * G s) * Real.exp (-B * s) - A) (interior (Icc (0 : ℝ) T)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hsm : StronglyMeasurableAtFilter g (𝓝 s) := by
      have hm : AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
        (hg_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      exact AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hm (isOpen_Ioi.mem_nhds hs.1)
    have hgc : ContinuousAt g s :=
      hg_cont.continuousAt (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hs.1) Ioi_subset_Ici_self)
    have hGd : HasDerivAt G (g s) s :=
      intervalIntegral.integral_hasDerivAt_right (hG_int s ⟨hs.1.le, hs.2.le⟩) hsm hgc
    have hEd : HasDerivAt (fun r ↦ Real.exp (-B * r)) ((-B) * Real.exp (-B * s)) s := by
      convert ((hasDerivAt_id s).const_mul (-B)).exp using 1
      · funext r; simp only [id_eq]
      · simp only [id_eq, mul_one, mul_comm]
    have hAd : HasDerivAt (fun r ↦ A * r) A s := by
      have h := (hasDerivAt_id s).const_mul A
      rwa [mul_one] at h
    have hHd := (hGd.mul hEd).sub hAd
    convert hHd.hasDerivWithinAt using 1
    ring
  have hH_nonpos : ∀ s ∈ interior (Icc (0 : ℝ) T),
      (g s - B * G s) * Real.exp (-B * s) - A ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    have hgs := hle hs.1.le hs.2.le
    rw [← hG_eq hs.1.le] at hgs
    have hexp_le : 1 ≤ Real.exp (B * s) :=
      Real.one_le_exp (mul_nonneg hB hs.1.le)
    have hmul : (g s - B * G s) * Real.exp (-B * s) ≤ A * Real.exp (-B * s) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    have hA_le : A * Real.exp (-B * s) ≤ A := by
      calc A * Real.exp (-B * s)
          ≤ A * 1 := mul_le_mul_of_nonneg_left
              (Real.exp_le_one_iff.mpr (by nlinarith [hs.1])) hA
        _ = A := mul_one A
    linarith
  have hH_antitone : AntitoneOn H (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hH_cont hH_deriv hH_nonpos
  have hHt_le : H t ≤ H 0 := hH_antitone ⟨le_rfl, hT⟩ ⟨ht, htT⟩ ht
  have hH0 : H 0 = 0 := by simp [H, G]
  rw [hH0] at hHt_le
  have hGt_le : G t ≤ A * T * Real.exp (B * T) := by
    have h1 : G t * Real.exp (-B * t) ≤ A * t := by dsimp [H] at hHt_le; linarith
    have h2 : G t ≤ (A * t) * Real.exp (B * t) := by
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (B * t))
      rw [mul_assoc, ← Real.exp_add, show -B * t + B * t = 0 by ring, Real.exp_zero, mul_one] at hm
      exact hm
    calc G t
        ≤ (A * t) * Real.exp (B * t) := h2
      _ ≤ (A * T) * Real.exp (B * T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left htT hA)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hB))
            (Real.exp_nonneg _) (mul_nonneg hA hT)
  have hgoal := hle ht htT
  rw [← hG_eq ht] at hgoal
  calc g t
      ≤ A + B * G t := hgoal
    _ ≤ A + B * (A * T * Real.exp (B * T)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hGt_le hB) A
    _ = A * (1 + B * T * Real.exp (B * T)) := by ring

end Gronwall

section ClosedLoopPerturbation

variable {X U U_d Y Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]

private theorem norm_add_sq_le_two_sq {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (a + b)) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- **Stability preservation under small gain perturbations (`Subsection 4.3`, `lines 726–736`)**:
for any plant and controller whose canonical closed-loop semigroup is exponentially stable, there
exists `ε > 0` such that every perturbed output operator `Ktilde : Z →L[ℂ] U` with
`‖Ktilde - ctrl.outputOp‖ < ε` yields an exponentially stable perturbed closed-loop semigroup
`(canonicalClosedLoop plant (ctrl.withOutputOp Ktilde)).semigroup`. -/
theorem canonicalClosedLoop_isExponentiallyStable_of_norm_outputOp_sub_lt
    (plant : PlantWithDisturbance X U U_d Y) (ctrl : AbstractController Z U Y)
    (hstab : IsExponentiallyStable (canonicalClosedLoop plant ctrl).semigroup) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Ktilde : Z →L[ℂ] U, ‖Ktilde - ctrl.outputOp‖ < ε →
      IsExponentiallyStable (canonicalClosedLoop plant (ctrl.withOutputOp Ktilde)).semigroup := by
  let cl := canonicalClosedLoop plant ctrl
  obtain ⟨M, ω, hM_ge, hω_neg, hb⟩ := hstab
  -- Pick integer horizon `T = N + 1` where `‖T_e(T)‖ ≤ 1 / 2`:
  obtain ⟨N, hNT⟩ : ∃ N : ℕ, M * Real.exp (ω * ((N + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((Real.log (1 / (2 * M))) / ω)
    refine ⟨N, ?_⟩
    have hω_neg' : 0 < -ω := neg_pos.mpr hω_neg
    have hN1 : (Real.log (1 / (2 * M))) / ω < ((N + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hmul : ω * ((N + 1 : ℕ) : ℝ) < Real.log (1 / (2 * M)) := by
      have := (div_lt_iff_of_neg hω_neg).mp hN1
      linarith
    have hexp : Real.exp (ω * ((N + 1 : ℕ) : ℝ)) ≤ 1 / (2 * M) :=
      (Real.exp_lt_exp.mpr hmul).le.trans_eq (Real.exp_log (by positivity))
    calc M * Real.exp (ω * ((N + 1 : ℕ) : ℝ))
        ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 1 / 2 := by field_simp [show M ≠ 0 by linarith]
  let T : ℝ := ((N + 1 : ℕ) : ℝ)
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hT_nn : 0 ≤ T := hT_pos.le
  obtain ⟨C_du, hCdu_nn, hdu_T⟩ := duhamelIntegral_bound_of_le ctrl.semigroup hT_nn
  obtain ⟨C_ioN, hCio_nn, hio_N⟩ :=
    plant.controlChannel.traj_obs_l2_causal_nat plant.unforced_obs_l2 (N + 1)
  obtain ⟨B_inN, hBin_nn, hin_N⟩ := plant.controlChannel.inputMap_bound_nat (N + 1)
  let B_gr : ℝ := 2 * (C_du * ‖ctrl.inputOp‖ * C_ioN) ^ 2 * (‖ctrl.outputOp‖ ^ 2 + 2)
  let A0 : ℝ := 4 * (C_du * ‖ctrl.inputOp‖ * C_ioN) ^ 2 * M ^ 2 * T
  let Cz_sq : ℝ := A0 * (1 + B_gr * T * Real.exp (B_gr * T))
  have hBgr_nn : 0 ≤ B_gr := by positivity
  have hA0_nn : 0 ≤ A0 := by positivity
  have hCzsq_nn : 0 ≤ Cz_sq := by positivity
  let Cz : ℝ := Real.sqrt Cz_sq
  let Cx : ℝ := B_inN * (‖ctrl.outputOp‖ * Real.sqrt T * Cz +
    Real.sqrt T * (Real.sqrt 2 * (Cz + M)))
  let ε : ℝ := min 1 (1 / (4 * (max Cx Cz + 1)))
  have hε_pos : 0 < ε := by positivity
  refine ⟨ε, hε_pos, fun Ktilde hKtilde ↦ ?_⟩
  have hΔK_le1 : ‖Ktilde - ctrl.outputOp‖ ≤ 1 := hKtilde.le.trans (min_le_left _ _)
  let cl_tilde := canonicalClosedLoop plant (ctrl.withOutputOp Ktilde)
  have hnorm_T : ‖cl_tilde.semigroup.realOperator T‖ ≤ 3 / 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
    -- Nominal and perturbed unforced trajectories from `p`:
    obtain ⟨x_nom, z_nom, y_nom, hp_nom, hc_nom, _, hunf_nom⟩ :=
      cl.closedLoop_wellPosed p.1 p.2 0 0 MemL2Loc.zero MemL2Loc.zero
    obtain ⟨x_tilde, z_tilde, y_tilde, hp_tilde, hc_tilde, _, hunf_tilde⟩ :=
      cl_tilde.closedLoop_wellPosed p.1 p.2 0 0 MemL2Loc.zero MemL2Loc.zero
    obtain ⟨hδu_l2, hx_split, hz_split⟩ :=
      closedLoop_mild_perturbation_splitting plant ctrl Ktilde hp_tilde
        (by simpa only [Pi.zero_apply, sub_zero] using hc_tilde) hp_nom
        (by simpa only [Pi.zero_apply, sub_zero] using hc_nom)
    have hnom_norm : ∀ {s : ℝ}, 0 ≤ s → ‖z_nom s‖ ≤ M * ‖p‖ := fun {s} hs ↦ by
      have h1 := hunf_nom rfl rfl s hs
      have hs_le : ‖cl.semigroup.realOperator s‖ ≤ M := by
        calc ‖cl.semigroup.realOperator s‖
            ≤ M * Real.exp (ω * s) := hb.bound s hs
          _ ≤ M * 1 := mul_le_mul_of_nonneg_left
              (Real.exp_le_one_iff.mpr (by nlinarith)) (by positivity)
          _ = M := mul_one M
      have hz_le : ‖z_nom s‖ ≤ ‖cl.semigroup.realOperator s p‖ := by
        rw [← h1]; exact norm_snd_le (x_nom s, z_nom s)
      exact hz_le.trans ((cl.semigroup.realOperator s).le_opNorm p |>.trans
        (mul_le_mul_of_nonneg_right hs_le (norm_nonneg p)))
    -- Set `dz s = z_tilde s - z_nom s` and `dy s = y_tilde s - y_nom s`:
    let dz : ℝ → Z := fun s ↦ z_tilde s - z_nom s
    let dy : ℝ → Y := fun s ↦ y_tilde s - y_nom s
    let du_tot : ℝ → U := fun s ↦ ctrl.outputOp (dz s) + (Ktilde - ctrl.outputOp) (z_tilde s)
    have hdz_cont : ContinuousOn dz (Ici 0) := hc_tilde.2.1.sub hc_nom.2.1
    have hdu_l2 : MemL2Loc du_tot :=
      ((MemL2Loc.of_continuousOn hdz_cont).comp_clm ctrl.outputOp).add hδu_l2
    -- Prove `y_tilde - y_nom` satisfies the `controlChannel.traj_obs_l2` spec for `du_tot`:
    have hdy_ae_yu : ∀ᵐ s ∂(volume.restrict (Ioi 0)),
        ∃ hx : plant.controlChannel.inputMap s du_tot ∈ plant.obsLambda.domain,
          dy s = plant.obsLambda ⟨plant.controlChannel.inputMap s du_tot, hx⟩ +
            plant.controlChannel.feedthrough (du_tot s) := by
      have hx_diff : ∀ {s : ℝ}, 0 ≤ s →
          x_tilde s - x_nom s = plant.controlChannel.inputMap s du_tot := fun {s} hs ↦ by
        rw [hx_split hs]
        exact (plant.controlChannel.inputMap_add s
          ((MemL2Loc.of_continuousOn hdz_cont).comp_clm ctrl.outputOp) hδu_l2).symm
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hp_tilde.2.2.2.2.2.2,
        hp_nom.2.2.2.2.2.2] with s hs_pos ⟨hxt, hyt⟩ ⟨hxn, hyn⟩
      have hdom : plant.controlChannel.inputMap s du_tot ∈ plant.obsLambda.domain := by
        rw [← hx_diff hs_pos.le]; exact plant.obsLambda.domain.sub_mem hxt hxn
      refine ⟨hdom, ?_⟩
      have hsub : (⟨plant.controlChannel.inputMap s du_tot, hdom⟩ : plant.obsLambda.domain) =
          ⟨x_tilde s, hxt⟩ - ⟨x_nom s, hxn⟩ := Subtype.ext (hx_diff hs_pos.le).symm
      have hdu_eq : du_tot s = Ktilde (z_tilde s) - ctrl.outputOp (z_nom s) := by
        dsimp [du_tot, dz]; rw [map_sub, sub_apply]; abel
      dsimp only [dy]
      have hKtilde_eq : (ctrl.withOutputOp Ktilde).outputOp = Ktilde := rfl
      simp only [Pi.zero_apply, map_zero, add_zero] at hyt hyn
      rw [hKtilde_eq] at hyt
      rw [hyt, hyn, hsub, plant.obsLambda.map_sub, ← plant.controlChannel_feedthrough_eq,
        hdu_eq, plant.controlChannel.feedthrough.map_sub]
      abel
    -- Gronwall bound on `g(s) := ‖dz s‖ ^ 2`:
    let g : ℝ → ℝ := fun s ↦ ‖dz s‖ ^ 2
    have hg_cont : ContinuousOn g (Ici 0) :=
      (continuous_norm.comp_continuousOn hdz_cont).pow 2
    have hg_gronwall : ∀ {s : ℝ}, 0 ≤ s → s ≤ T →
        g s ≤ (A0 * ‖Ktilde - ctrl.outputOp‖ ^ 2 * ‖p‖ ^ 2) + B_gr * ∫ r in Ioc 0 s, g r := by
      intro s hs hsT
      have hzd := hz_split hs
      change dz s = duhamelIntegral ctrl.semigroup (fun r ↦ ctrl.inputOp (dy r)) s at hzd
      have hdy_l2 : MemL2Loc dy := hp_tilde.2.2.2.2.2.1.sub hp_nom.2.2.2.2.2.1
      have hdu_b := hdu_T hs hsT (hdy_l2.comp_clm ctrl.inputOp)
      rw [← hzd] at hdu_b
      have hb_in : (∫ r in Ioc 0 s, ‖ctrl.inputOp (dy r)‖ ^ 2) ≤
          ‖ctrl.inputOp‖ ^ 2 * ∫ r in Ioc 0 s, ‖dy r‖ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_mono_ae ((hdy_l2.comp_clm ctrl.inputOp).integrableOn_norm_sq hs)
          ((hdy_l2.integrableOn_norm_sq hs).const_mul _) ?_
        filter_upwards with r
        simpa only [mul_pow] using
          pow_le_pow_left₀ (norm_nonneg _) (ctrl.inputOp.le_opNorm (dy r)) 2
      have hb_io : (∫ r in Ioc 0 s, ‖dy r‖ ^ 2) ≤ C_ioN ^ 2 * ∫ r in Ioc 0 s, ‖du_tot r‖ ^ 2 :=
        hio_N hs (by dsimp [T] at hsT; exact hsT) hdu_l2 hdy_l2 hdy_ae_yu
      have hb_du : (∫ r in Ioc 0 s, ‖du_tot r‖ ^ 2) ≤
          2 * (‖ctrl.outputOp‖ ^ 2 + 2 * ‖Ktilde - ctrl.outputOp‖ ^ 2) *
              (∫ r in Ioc 0 s, g r) +
            4 * ‖Ktilde - ctrl.outputOp‖ ^ 2 * M ^ 2 * T * ‖p‖ ^ 2 := by
        have hint_rhs : IntegrableOn (fun r ↦
              2 * (‖ctrl.outputOp‖ ^ 2 + 2 * ‖Ktilde - ctrl.outputOp‖ ^ 2) * g r +
                4 * ‖Ktilde - ctrl.outputOp‖ ^ 2 * M ^ 2 * ‖p‖ ^ 2) (Ioc 0 s) volume :=
          ((hg_cont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc |>.mono_set
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hsT))).const_mul _ |>.add
            (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        have hm : (∫ r in Ioc 0 s, ‖du_tot r‖ ^ 2) ≤ ∫ r in Ioc 0 s,
              (2 * (‖ctrl.outputOp‖ ^ 2 + 2 * ‖Ktilde - ctrl.outputOp‖ ^ 2) * g r +
                4 * ‖Ktilde - ctrl.outputOp‖ ^ 2 * M ^ 2 * ‖p‖ ^ 2) := by
          refine integral_mono_ae (hdu_l2.integrableOn_norm_sq hs) hint_rhs ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have htri1 := norm_add_sq_le_two_sq (ctrl.outputOp (dz r))
            ((Ktilde - ctrl.outputOp) (z_tilde r))
          have hk1 : ‖ctrl.outputOp (dz r)‖ ^ 2 ≤ ‖ctrl.outputOp‖ ^ 2 * g r := by
            simpa only [mul_pow] using
              pow_le_pow_left₀ (norm_nonneg _) (ctrl.outputOp.le_opNorm (dz r)) 2
          have hz_eq : z_tilde r = dz r + z_nom r := by dsimp [dz]; abel
          have hzt_sq : ‖z_tilde r‖ ^ 2 ≤ 2 * g r + 2 * (M * ‖p‖) ^ 2 := by
            rw [hz_eq]
            have htri2 := norm_add_sq_le_two_sq (dz r) (z_nom r)
            have hzn := pow_le_pow_left₀ (norm_nonneg _) (hnom_norm hr.1.le) 2
            linarith
          have hk2 : ‖(Ktilde - ctrl.outputOp) (z_tilde r)‖ ^ 2 ≤
              ‖Ktilde - ctrl.outputOp‖ ^ 2 * (2 * g r + 2 * (M * ‖p‖) ^ 2) := by
            have h := pow_le_pow_left₀ (norm_nonneg _)
              ((Ktilde - ctrl.outputOp).le_opNorm (z_tilde r)) 2
            rw [mul_pow] at h
            exact h.trans (mul_le_mul_of_nonneg_left hzt_sq (sq_nonneg _))
          dsimp only [du_tot]; linarith [hk1, hk2, htri1]
        have hint_g : IntegrableOn g (Ioc 0 s) volume :=
          (hg_cont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc |>.mono_set
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hsT))
        rw [integral_add (hint_g.const_mul _) (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
          integral_const_mul, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hs, smul_eq_mul] at hm
        have h_const_le : s * (4 * ‖Ktilde - ctrl.outputOp‖ ^ 2 * M ^ 2 * ‖p‖ ^ 2) ≤
            4 * ‖Ktilde - ctrl.outputOp‖ ^ 2 * M ^ 2 * T * ‖p‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_right hsT
            (by positivity : 0 ≤ 4 * ‖Ktilde - ctrl.outputOp‖ ^ 2 * M ^ 2 * ‖p‖ ^ 2)
          linarith
        linarith
      have h_K_sq : 2 * (‖ctrl.outputOp‖ ^ 2 + 2 * ‖Ktilde - ctrl.outputOp‖ ^ 2) ≤
          2 * (‖ctrl.outputOp‖ ^ 2 + 2) := by
        have hΔK_sq : ‖Ktilde - ctrl.outputOp‖ ^ 2 ≤ 1 := by
          simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hΔK_le1 2
        nlinarith
      have hint_g_nn : 0 ≤ ∫ r in Ioc 0 s, g r := integral_nonneg fun _ ↦ sq_nonneg _
      have hb_du' : (∫ r in Ioc 0 s, ‖du_tot r‖ ^ 2) ≤
          2 * (‖ctrl.outputOp‖ ^ 2 + 2) * (∫ r in Ioc 0 s, g r) +
            4 * ‖Ktilde - ctrl.outputOp‖ ^ 2 * M ^ 2 * T * ‖p‖ ^ 2 := by
        linarith [mul_le_mul_of_nonneg_right h_K_sq hint_g_nn]
      calc g s
          ≤ C_du ^ 2 * ∫ r in Ioc 0 s, ‖ctrl.inputOp (dy r)‖ ^ 2 := hdu_b
        _ ≤ C_du ^ 2 * (‖ctrl.inputOp‖ ^ 2 * ∫ r in Ioc 0 s, ‖dy r‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hb_in (sq_nonneg C_du)
        _ ≤ C_du ^ 2 * (‖ctrl.inputOp‖ ^ 2 * (C_ioN ^ 2 * ∫ r in Ioc 0 s, ‖du_tot r‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hb_io (sq_nonneg _)) (sq_nonneg _)
        _ ≤ C_du ^ 2 * (‖ctrl.inputOp‖ ^ 2 * (C_ioN ^ 2 *
              (2 * (‖ctrl.outputOp‖ ^ 2 + 2) * (∫ r in Ioc 0 s, g r) +
                4 * ‖Ktilde - ctrl.outputOp‖ ^ 2 * M ^ 2 * T * ‖p‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hb_du' (sq_nonneg C_ioN)) (sq_nonneg _)) (sq_nonneg _)
        _ = (A0 * ‖Ktilde - ctrl.outputOp‖ ^ 2 * ‖p‖ ^ 2) + B_gr * ∫ r in Ioc 0 s, g r := by
            dsimp [A0, B_gr]; ring
    have hgr_sol : ∀ {s : ℝ}, 0 ≤ s → s ≤ T →
        g s ≤ A0 * ‖Ktilde - ctrl.outputOp‖ ^ 2 * ‖p‖ ^ 2 *
          (1 + B_gr * T * Real.exp (B_gr * T)) :=
      volterra_l2_gronwall_bound hg_cont (fun {_} _ ↦ sq_nonneg _)
        (by positivity) hBgr_nn hT_nn hg_gronwall
    have hdz_le : ∀ {s : ℝ}, 0 ≤ s → s ≤ T → ‖dz s‖ ≤ Cz * ‖Ktilde - ctrl.outputOp‖ * ‖p‖ := by
      intro s hs hsT
      have hs_sq := hgr_sol hs hsT
      have heq : (A0 * ‖Ktilde - ctrl.outputOp‖ ^ 2 * ‖p‖ ^ 2) *
            (1 + B_gr * T * Real.exp (B_gr * T)) =
          (Cz * ‖Ktilde - ctrl.outputOp‖ * ‖p‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hCzsq_nn]; dsimp [Cz_sq]; ring
      rw [heq] at hs_sq
      have hpos : 0 ≤ Cz * ‖Ktilde - ctrl.outputOp‖ * ‖p‖ := by positivity
      exact (sq_le_sq₀ (norm_nonneg _) hpos).mp hs_sq
    have hdz_T := hdz_le hT_nn le_rfl
    have hdx_T : ‖x_tilde T - x_nom T‖ ≤ Cx * ‖Ktilde - ctrl.outputOp‖ * ‖p‖ := by
      rw [hx_split hT_nn]
      have hz_tilde_le : ∀ {s : ℝ}, 0 ≤ s → s ≤ T → ‖z_tilde s‖ ≤ (Cz + M) * ‖p‖ := by
        intro s hs hsT
        have h1 : z_tilde s = dz s + z_nom s := by dsimp [dz]; abel
        calc ‖z_tilde s‖
            ≤ ‖dz s‖ + ‖z_nom s‖ := h1 ▸ norm_add_le _ _
          _ ≤ Cz * ‖Ktilde - ctrl.outputOp‖ * ‖p‖ + M * ‖p‖ :=
              add_le_add (hdz_le hs hsT) (hnom_norm hs)
          _ ≤ Cz * 1 * ‖p‖ + M * ‖p‖ := by
              have hle : Cz * ‖Ktilde - ctrl.outputOp‖ * ‖p‖ ≤ Cz * 1 * ‖p‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hΔK_le1 (Real.sqrt_nonneg _)) (norm_nonneg p)
              linarith
          _ = (Cz + M) * ‖p‖ := by ring
      have hterm1 : ‖plant.controlChannel.inputMap T (fun s ↦ ctrl.outputOp (dz s))‖ ≤
          B_inN * ‖ctrl.outputOp‖ * Real.sqrt T * Cz * ‖Ktilde - ctrl.outputOp‖ * ‖p‖ := by
        have hb1 := hin_N hT_nn le_rfl ((MemL2Loc.of_continuousOn hdz_cont).comp_clm ctrl.outputOp)
        have hb2 : (∫ s in Ioc 0 T, ‖ctrl.outputOp (dz s)‖ ^ 2) ≤
            (‖ctrl.outputOp‖ * Real.sqrt T * Cz * ‖Ktilde - ctrl.outputOp‖ * ‖p‖) ^ 2 := by
          have hm : (∫ s in Ioc 0 T, ‖ctrl.outputOp (dz s)‖ ^ 2) ≤
              ∫ _ in Ioc 0 T, (‖ctrl.outputOp‖ * Cz * ‖Ktilde - ctrl.outputOp‖ * ‖p‖) ^ 2 := by
            refine integral_mono_ae
              (((MemL2Loc.of_continuousOn hdz_cont).comp_clm ctrl.outputOp).integrableOn_norm_sq
                hT_nn)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            have hs_le := (ctrl.outputOp.le_opNorm (dz s)).trans
              (mul_le_mul_of_nonneg_left (hdz_le hs.1.le hs.2) (norm_nonneg _))
            exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [mul_assoc] using hs_le) 2
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hT_nn, smul_eq_mul] at hm
          calc (∫ s in Ioc 0 T, ‖ctrl.outputOp (dz s)‖ ^ 2)
              ≤ T * (‖ctrl.outputOp‖ * Cz * ‖Ktilde - ctrl.outputOp‖ * ‖p‖) ^ 2 := hm
            _ = (‖ctrl.outputOp‖ * Real.sqrt T * Cz * ‖Ktilde - ctrl.outputOp‖ * ‖p‖) ^ 2 := by
                simp only [mul_pow, Real.sq_sqrt hT_nn]; ring
        have hsq : ‖plant.controlChannel.inputMap T (fun s ↦ ctrl.outputOp (dz s))‖ ^ 2 ≤
            (B_inN * ‖ctrl.outputOp‖ * Real.sqrt T * Cz * ‖Ktilde - ctrl.outputOp‖ * ‖p‖) ^ 2 := by
          calc _ ≤ B_inN ^ 2 * ∫ s in Ioc 0 T, ‖ctrl.outputOp (dz s)‖ ^ 2 := hb1
            _ ≤ B_inN ^ 2 * (‖ctrl.outputOp‖ * Real.sqrt T * Cz *
                  ‖Ktilde - ctrl.outputOp‖ * ‖p‖) ^ 2 := mul_le_mul_of_nonneg_left hb2 (sq_nonneg _)
            _ = _ := by ring
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      have hterm2 :
          ‖plant.controlChannel.inputMap T (fun s ↦ (Ktilde - ctrl.outputOp) (z_tilde s))‖ ≤
          B_inN * Real.sqrt T * (Real.sqrt 2 * (Cz + M)) * ‖Ktilde - ctrl.outputOp‖ * ‖p‖ := by
        have hb1 := hin_N hT_nn le_rfl hδu_l2
        have hb2 : (∫ s in Ioc 0 T, ‖(Ktilde - ctrl.outputOp) (z_tilde s)‖ ^ 2) ≤
            (Real.sqrt T * (Cz + M) * ‖Ktilde - ctrl.outputOp‖ * ‖p‖) ^ 2 := by
          have hm : (∫ s in Ioc 0 T, ‖(Ktilde - ctrl.outputOp) (z_tilde s)‖ ^ 2) ≤
              ∫ _ in Ioc 0 T, ((Cz + M) * ‖Ktilde - ctrl.outputOp‖ * ‖p‖) ^ 2 := by
            refine integral_mono_ae (hδu_l2.integrableOn_norm_sq hT_nn)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            have hs_le := ((Ktilde - ctrl.outputOp).le_opNorm (z_tilde s)).trans
              (mul_le_mul_of_nonneg_left (hz_tilde_le hs.1.le hs.2) (norm_nonneg _))
            exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hT_nn, smul_eq_mul] at hm
          calc _ ≤ T * ((Cz + M) * ‖Ktilde - ctrl.outputOp‖ * ‖p‖) ^ 2 := hm
            _ = (Real.sqrt T * (Cz + M) * ‖Ktilde - ctrl.outputOp‖ * ‖p‖) ^ 2 := by
                simp only [mul_pow, Real.sq_sqrt hT_nn]; ring
        have hsq : ‖plant.controlChannel.inputMap T
              (fun s ↦ (Ktilde - ctrl.outputOp) (z_tilde s))‖ ^ 2 ≤
            (B_inN * Real.sqrt T * (Real.sqrt 2 * (Cz + M)) *
              ‖Ktilde - ctrl.outputOp‖ * ‖p‖) ^ 2 := by
          have h12 : (1 : ℝ) ≤ Real.sqrt 2 :=
            Real.one_le_sqrt.mpr (by norm_num)
          have hsq12 : (Real.sqrt T * (Cz + M) * ‖Ktilde - ctrl.outputOp‖ * ‖p‖) ^ 2 ≤
              (Real.sqrt T * (Real.sqrt 2 * (Cz + M)) * ‖Ktilde - ctrl.outputOp‖ * ‖p‖) ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            have h0 : 0 ≤ Real.sqrt T * ‖Ktilde - ctrl.outputOp‖ * ‖p‖ := by positivity
            have hcm : 1 * (Cz + M) ≤ Real.sqrt 2 * (Cz + M) :=
              mul_le_mul_of_nonneg_right h12 (by positivity)
            calc Real.sqrt T * (Cz + M) * ‖Ktilde - ctrl.outputOp‖ * ‖p‖
                = (1 * (Cz + M)) * (Real.sqrt T * ‖Ktilde - ctrl.outputOp‖ * ‖p‖) := by ring
              _ ≤ (Real.sqrt 2 * (Cz + M)) *
                    (Real.sqrt T * ‖Ktilde - ctrl.outputOp‖ * ‖p‖) :=
                  mul_le_mul_of_nonneg_right hcm h0
              _ = _ := by ring
          calc _ ≤ B_inN ^ 2 * ∫ s in Ioc 0 T, ‖(Ktilde - ctrl.outputOp) (z_tilde s)‖ ^ 2 := hb1
            _ ≤ B_inN ^ 2 * (Real.sqrt T * (Real.sqrt 2 * (Cz + M)) *
                  ‖Ktilde - ctrl.outputOp‖ * ‖p‖) ^ 2 :=
                mul_le_mul_of_nonneg_left (hb2.trans hsq12) (sq_nonneg _)
            _ = _ := by ring
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      calc ‖plant.controlChannel.inputMap T (fun s ↦ ctrl.outputOp (dz s)) +
              plant.controlChannel.inputMap T (fun s ↦ (Ktilde - ctrl.outputOp) (z_tilde s))‖
          ≤ ‖plant.controlChannel.inputMap T (fun s ↦ ctrl.outputOp (dz s))‖ +
              ‖plant.controlChannel.inputMap T
                (fun s ↦ (Ktilde - ctrl.outputOp) (z_tilde s))‖ := norm_add_le _ _
        _ ≤ B_inN * ‖ctrl.outputOp‖ * Real.sqrt T * Cz * ‖Ktilde - ctrl.outputOp‖ * ‖p‖ +
              B_inN * Real.sqrt T * (Real.sqrt 2 * (Cz + M)) * ‖Ktilde - ctrl.outputOp‖ * ‖p‖ :=
            add_le_add hterm1 hterm2
        _ = Cx * ‖Ktilde - ctrl.outputOp‖ * ‖p‖ := by dsimp [Cx]; ring
    have hp_diff : ‖cl_tilde.semigroup.realOperator T p - cl.semigroup.realOperator T p‖ ≤
        max Cx Cz * ‖Ktilde - ctrl.outputOp‖ * ‖p‖ := by
      have hpt := hunf_tilde rfl rfl T hT_nn
      have hpn := hunf_nom rfl rfl T hT_nn
      rw [← hpt, ← hpn, Prod.mk_sub_mk, Prod.norm_def]
      exact max_le (hdx_T.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (norm_nonneg _)))
        (hdz_T.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (norm_nonneg _)))
    have hp_nom_le : ‖cl.semigroup.realOperator T p‖ ≤ (1 / 2) * ‖p‖ :=
      (cl.semigroup.realOperator T).le_opNorm p |>.trans
        (mul_le_mul_of_nonneg_right ((hb.bound T hT_nn).trans hNT) (norm_nonneg p))
    have hdiff_quarter : ‖cl_tilde.semigroup.realOperator T p - cl.semigroup.realOperator T p‖ ≤
        (1 / 4) * ‖p‖ := by
      have hε_bound : max Cx Cz * ‖Ktilde - ctrl.outputOp‖ ≤ 1 / 4 := by
        have hK2 : ‖Ktilde - ctrl.outputOp‖ ≤ 1 / (4 * (max Cx Cz + 1)) :=
          hKtilde.le.trans (min_le_right _ _)
        calc max Cx Cz * ‖Ktilde - ctrl.outputOp‖
            ≤ max Cx Cz * (1 / (4 * (max Cx Cz + 1))) :=
              mul_le_mul_of_nonneg_left hK2 (by positivity)
          _ ≤ (max Cx Cz + 1) * (1 / (4 * (max Cx Cz + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 1 / 4 := by field_simp [show max Cx Cz + 1 ≠ 0 by positivity]
      exact hp_diff.trans (mul_le_mul_of_nonneg_right hε_bound (norm_nonneg p))
    calc ‖cl_tilde.semigroup.realOperator T p‖
        = ‖(cl_tilde.semigroup.realOperator T p - cl.semigroup.realOperator T p) +
            cl.semigroup.realOperator T p‖ := by rw [sub_add_cancel]
      _ ≤ ‖cl_tilde.semigroup.realOperator T p - cl.semigroup.realOperator T p‖ +
            ‖cl.semigroup.realOperator T p‖ := norm_add_le _ _
      _ ≤ (1 / 4) * ‖p‖ + (1 / 2) * ‖p‖ := add_le_add hdiff_quarter hp_nom_le
      _ = (3 / 4) * ‖p‖ := by ring
  exact isExponentiallyStable_of_norm_lt_one cl_tilde.semigroup hT_pos
    (hnorm_T.trans_lt (by norm_num))

end ClosedLoopPerturbation

section ObserverPerturbation

variable {X U_d : Type*} {m p q : ℕ}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]

/-- **RORP preservation for general observer-based controllers under small `outputOp`
perturbations (`Subsection 4.3`, `lines 726–736`)**: for `‖Ktilde - ctrl.outputOp‖ < ε`, the
perturbed closed loop remains exponentially stable and solves the Robust Output Regulation Problem
(`SolvesRORP`). -/
theorem generalObserver_withOutputOp_solvesRORP_of_norm_sub_lt
    {Z0 : Type*} [NormedAddCommGroup Z0] [InnerProductSpace ℂ Z0] [CompleteSpace Z0]
    {U Y : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (plant : PlantWithDisturbance X U U_d Y)
    (stab : FeedbackStabilizable plant.toRegularLinearSystem)
    (ω : ExosystemFrequencies q)
    (G1 : Z0 →L[ℂ] Z0) (G2 : Y →L[ℂ] Z0) (G2_inv : Z0 →L[ℂ] Y)
    (hG2_inv : ∀ e : Y, G2_inv (G2 e) = e)
    (B1 : U →L[ℂ] Z0) (HK : X →L[ℂ] Z0) (K1 : Z0 →L[ℂ] U)
    (h_sylv : ∀ (dx X_int : X) (U_int : U) (Y_int : Y),
      (∀ ω₀ : ℝ,
        stab.transferFunPKI ((ω₀ : ℂ) * Complex.I) dx =
          ((ω₀ : ℂ) * Complex.I) • stab.transferFunPKI ((ω₀ : ℂ) * Complex.I) X_int +
            stab.transferFunPK ((ω₀ : ℂ) * Complex.I) U_int - Y_int) →
      HK dx = G1 (HK X_int) + B1 U_int - G2 Y_int)
    (h_im : ∀ (k : Fin (q + 1)) (s : ℝ), s ^ 2 = 1 →
      ∀ (z0 : Z0) (e0 : Y),
        (((s * ω.freq k : ℝ) : ℂ) * Complex.I) • z0 - G1 z0 = G2 e0 → e0 = 0)
    (h_stab : IsExponentiallyStable
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
        ((G1 + B1.comp K1).restrictScalars ℝ))) :
    let K2 := stab.K0 + K1.comp HK
    let ctrl := generalObserverController stab G1 G2 K1 K2
    ∃ ε : ℝ, 0 < ε ∧ ∀ Ktilde : GeneralObserverSpace Z0 X →L[ℂ] U,
      ‖Ktilde - ctrl.outputOp‖ < ε →
      SolvesRORP plant (ctrl.withOutputOp Ktilde)
        (canonicalClosedLoop plant (ctrl.withOutputOp Ktilde)) ω := by
  intro K2 ctrl
  have hnom_stab : IsExponentiallyStable (canonicalClosedLoop plant ctrl).semigroup :=
    generalObserverClosedLoop_isExponentiallyStable plant stab G1 G2 B1 HK K1 h_sylv h_stab
  obtain ⟨ε, hε_pos, hε⟩ :=
    canonicalClosedLoop_isExponentiallyStable_of_norm_outputOp_sub_lt plant ctrl hnom_stab
  refine ⟨ε, hε_pos, fun Ktilde hKtilde ↦ ?_⟩
  exact generalObserver_withOutputOp_solvesRORP plant stab ω G1 G2 G2_inv hG2_inv K1 K2 Ktilde
    h_im (canonicalClosedLoop plant (ctrl.withOutputOp Ktilde)) (hε Ktilde hKtilde)

/-- **Stability preservation under full PDE–ODE observer gain perturbations (`Subsection 4.3`,
`lines 733–736`)**: for any `generalObserverController stab G1 G2 K1 K2` whose canonical
closed-loop semigroup is exponentially stable, there exists `ε > 0` such that every perturbed
gain pair `(K1tilde, K2tilde)` with
`‖generalObserverOutputOp K1tilde K2tilde - generalObserverOutputOp K1 K2‖ < ε` yields an
exponentially stable closed-loop semigroup for the full perturbed PDE–ODE controller
`generalObserverController stab G1 G2 K1tilde K2tilde` (updating both `outputOp`
and $\mathcal{G}_1$). -/
theorem generalObserverController_isExponentiallyStable_of_norm_sub_lt
    {Z0 : Type*} [NormedAddCommGroup Z0] [InnerProductSpace ℂ Z0] [CompleteSpace Z0]
    {U Y : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (plant : PlantWithDisturbance X U U_d Y)
    (stab : FeedbackStabilizable plant.toRegularLinearSystem)
    (G1 : Z0 →L[ℂ] Z0) (G2 : Y →L[ℂ] Z0) (K1 : Z0 →L[ℂ] U) (K2 : X →L[ℂ] U)
    (hstab : IsExponentiallyStable
      (canonicalClosedLoop plant (generalObserverController stab G1 G2 K1 K2)).semigroup) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (K1tilde : Z0 →L[ℂ] U) (K2tilde : X →L[ℂ] U),
      ‖generalObserverOutputOp K1tilde K2tilde - generalObserverOutputOp K1 K2‖ < ε →
      IsExponentiallyStable
        (canonicalClosedLoop plant
          (generalObserverController stab G1 G2 K1tilde K2tilde)).semigroup := by
  let K : GeneralObserverSpace Z0 X →L[ℂ] U := generalObserverOutputOp K1 K2
  let ctrl := generalObserverController stab G1 G2 K1 K2
  let cl := canonicalClosedLoop plant ctrl
  obtain ⟨M, ω, hM_ge, hω_neg, hb⟩ := hstab
  obtain ⟨N, hNT⟩ : ∃ N : ℕ, M * Real.exp (ω * ((N + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((Real.log (1 / (2 * M))) / ω)
    refine ⟨N, ?_⟩
    have hN1 : (Real.log (1 / (2 * M))) / ω < ((N + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hmul : ω * ((N + 1 : ℕ) : ℝ) < Real.log (1 / (2 * M)) := by
      have := (div_lt_iff_of_neg hω_neg).mp hN1
      linarith
    have hexp : Real.exp (ω * ((N + 1 : ℕ) : ℝ)) ≤ 1 / (2 * M) :=
      (Real.exp_lt_exp.mpr hmul).le.trans_eq (Real.exp_log (by positivity))
    calc M * Real.exp (ω * ((N + 1 : ℕ) : ℝ))
        ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 1 / 2 := by field_simp [show M ≠ 0 by linarith]
  let T : ℝ := ((N + 1 : ℕ) : ℝ)
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hT_nn : 0 ≤ T := hT_pos.le
  let S_G1 := TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (G1.restrictScalars ℝ)
  have hSG1_cl : S_G1.IsComplexLinear := (ofBounded_complexLinear_and_generator G1).1
  obtain ⟨C_G1, hCG1_nn, hdu_G1⟩ := duhamelIntegral_bound_of_le S_G1 hT_nn
  obtain ⟨C_TL, hCTL_nn, hdu_TL⟩ := duhamelIntegral_bound_of_le stab.outputInjectionSemigroup hT_nn
  obtain ⟨B_LN, hBLN_nn, hin_LN⟩ := stab.outputInjectionInputMap_bound_nat (N + 1)
  obtain ⟨C_ioN, hCio_nn, hio_N⟩ :=
    plant.controlChannel.traj_obs_l2_causal_nat plant.unforced_obs_l2 (N + 1)
  obtain ⟨B_inN, hBin_nn, hin_N⟩ := plant.controlChannel.inputMap_bound_nat (N + 1)
  let C_vol_sq : ℝ :=
    ((C_G1 * ‖G2‖) ^ 2 + 2 * (C_TL * ‖-stab.L‖) ^ 2) * C_ioN ^ 2 + 2 * B_LN ^ 2
  let B_gr : ℝ := 2 * C_vol_sq * (‖K‖ ^ 2 + 2)
  let A0 : ℝ := 4 * C_vol_sq * M ^ 2 * T
  let Cz_sq : ℝ := A0 * (1 + B_gr * T * Real.exp (B_gr * T))
  have hCvol_nn : 0 ≤ C_vol_sq := by positivity
  have hBgr_nn : 0 ≤ B_gr := by positivity
  have hA0_nn : 0 ≤ A0 := by positivity
  have hCzsq_nn : 0 ≤ Cz_sq := by positivity
  let Cz : ℝ := Real.sqrt Cz_sq
  let Cx : ℝ := B_inN * (‖K‖ * Real.sqrt T * Cz + Real.sqrt T * (Real.sqrt 2 * (Cz + M)))
  let ε : ℝ := min 1 (1 / (4 * (max Cx Cz + 1)))
  have hmax_nn : 0 ≤ max Cx Cz := le_max_of_le_right (Real.sqrt_nonneg _)
  have hε_pos : 0 < ε := lt_min zero_lt_one
    (one_div_pos.mpr (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hmax_nn zero_lt_one)))
  refine ⟨ε, hε_pos, fun K1tilde K2tilde hKtilde ↦ ?_⟩
  let Ktilde : GeneralObserverSpace Z0 X →L[ℂ] U := generalObserverOutputOp K1tilde K2tilde
  have hΔK_le1 : ‖Ktilde - K‖ ≤ 1 := hKtilde.le.trans (min_le_left _ _)
  let ctrl_tilde := generalObserverController stab G1 G2 K1tilde K2tilde
  let cl_tilde := canonicalClosedLoop plant ctrl_tilde
  have hnorm_T : ‖cl_tilde.semigroup.realOperator T‖ ≤ 3 / 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
    obtain ⟨x_nom, z_nom, y_nom, hp_nom, hc_nom, _, hunf_nom⟩ :=
      cl.closedLoop_wellPosed p.1 p.2 0 0 MemL2Loc.zero MemL2Loc.zero
    obtain ⟨x_tilde, z_tilde, y_tilde, hp_tilde, hc_tilde, _, hunf_tilde⟩ :=
      cl_tilde.closedLoop_wellPosed p.1 p.2 0 0 MemL2Loc.zero MemL2Loc.zero
    have hnom_norm : ∀ {s : ℝ}, 0 ≤ s → ‖z_nom s‖ ≤ M * ‖p‖ := fun {s} hs ↦ by
      have h1 := hunf_nom rfl rfl s hs
      have hs_le : ‖cl.semigroup.realOperator s‖ ≤ M := by
        calc ‖cl.semigroup.realOperator s‖
            ≤ M * Real.exp (ω * s) := hb.bound s hs
          _ ≤ M * 1 := mul_le_mul_of_nonneg_left
              (Real.exp_le_one_iff.mpr (by nlinarith)) (by positivity)
          _ = M := mul_one M
      have hz_le : ‖z_nom s‖ ≤ ‖cl.semigroup.realOperator s p‖ := by
        rw [← h1]; exact norm_snd_le (x_nom s, z_nom s)
      exact hz_le.trans ((cl.semigroup.realOperator s).le_opNorm p |>.trans
        (mul_le_mul_of_nonneg_right hs_le (norm_nonneg p)))
    let dz : ℝ → GeneralObserverSpace Z0 X := fun s ↦ z_tilde s - z_nom s
    let dy : ℝ → Y := fun s ↦ y_tilde s - y_nom s
    let du_tot : ℝ → U := fun s ↦ K (dz s) + (Ktilde - K) (z_tilde s)
    have hdz_cont : ContinuousOn dz (Ici 0) := hc_tilde.2.1.sub hc_nom.2.1
    have hδu_l2 : MemL2Loc (fun s ↦ (Ktilde - K) (z_tilde s)) :=
      (MemL2Loc.of_continuousOn hc_tilde.2.1).comp_clm (Ktilde - K)
    have hdu_l2 : MemL2Loc du_tot :=
      ((MemL2Loc.of_continuousOn hdz_cont).comp_clm K).add hδu_l2
    have hdy_l2 : MemL2Loc dy := hp_tilde.2.2.2.2.2.1.sub hp_nom.2.2.2.2.2.1
    have hdu_eq_fun : du_tot = fun r ↦ Ktilde (z_tilde r) - K (z_nom r) := by
      ext r; simp only [du_tot, dz, sub_apply, map_sub]; abel
    have hx_split : ∀ {s : ℝ}, 0 ≤ s →
        x_tilde s - x_nom s = plant.controlChannel.inputMap s du_tot := fun {s} hs ↦ by
      have hx_t := plant.isPlantTrajectory_eq_plantState hp_tilde hs
      have hx_n := plant.isPlantTrajectory_eq_plantState hp_nom hs
      rw [hx_t, hx_n, PlantWithDisturbance.plantState_def, PlantWithDisturbance.plantState_def]
      change plant.semigroup.realOperator s p.1 +
          plant.controlChannel.inputMap s (fun r ↦ Ktilde (z_tilde r)) +
          plant.distChannel.inputMap s (fun _ ↦ 0) -
        (plant.semigroup.realOperator s p.1 +
          plant.controlChannel.inputMap s (fun r ↦ K (z_nom r)) +
          plant.distChannel.inputMap s (fun _ ↦ 0)) = _
      rw [plant.distChannel.inputMap_zero_fun s]
      have hsplit : (fun r ↦ Ktilde (z_tilde r)) = fun r ↦ du_tot r + K (z_nom r) := by
        rw [hdu_eq_fun]; ext r; exact (sub_add_cancel _ _).symm
      have hp_nom_u : MemL2Loc (fun r ↦ K (z_nom r)) := hp_nom.1
      have hadd := plant.controlChannel.inputMap_add s hdu_l2 hp_nom_u
      rw [hsplit, hadd]
      abel
    have hdy_ae_yu : ∀ᵐ s ∂(volume.restrict (Ioi 0)),
        ∃ hx : plant.controlChannel.inputMap s du_tot ∈ plant.obsLambda.domain,
          dy s = plant.obsLambda ⟨plant.controlChannel.inputMap s du_tot, hx⟩ +
            plant.controlChannel.feedthrough (du_tot s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hp_tilde.2.2.2.2.2.2,
        hp_nom.2.2.2.2.2.2] with s hs_pos ⟨hxt, hyt⟩ ⟨hxn, hyn⟩
      have hdom : plant.controlChannel.inputMap s du_tot ∈ plant.obsLambda.domain := by
        rw [← hx_split hs_pos.le]; exact plant.obsLambda.domain.sub_mem hxt hxn
      refine ⟨hdom, ?_⟩
      have hsub : (⟨plant.controlChannel.inputMap s du_tot, hdom⟩ : plant.obsLambda.domain) =
          ⟨x_tilde s, hxt⟩ - ⟨x_nom s, hxn⟩ := Subtype.ext (hx_split hs_pos.le).symm
      have hdu_s : du_tot s = Ktilde (z_tilde s) - K (z_nom s) := congrFun hdu_eq_fun s
      dsimp only [dy]
      have hKtilde_eq : ctrl_tilde.outputOp = Ktilde := rfl
      have hK_eq : ctrl.outputOp = K := rfl
      simp only [Pi.zero_apply, map_zero, add_zero] at hyt hyn
      rw [hKtilde_eq] at hyt
      rw [hK_eq] at hyn
      rw [hyt, hyn, hsub, plant.obsLambda.map_sub, ← plant.controlChannel_feedthrough_eq,
        hdu_s, plant.controlChannel.feedthrough.map_sub]
      abel
    have hdz_split : ∀ {s : ℝ}, 0 ≤ s →
        (WithLp.ofLp (dz s)).1 = duhamelIntegral S_G1 (fun r ↦ G2 (dy r)) s ∧
        (WithLp.ofLp (dz s)).2 =
          duhamelIntegral stab.outputInjectionSemigroup (fun r ↦ (-stab.L) (dy r)) s +
            stab.outputInjectionInputMap s du_tot := by
      intro s hs
      have hc_t_vol := (ctrl_tilde.eq_mildState_of_isControllerTrajectory
        (by simpa only [Pi.zero_apply, sub_zero] using hc_tilde) hs).trans
        (generalObserverController_mildState_eq_volterra stab G1 G2 K1tilde K2tilde p.2
          hp_tilde.2.2.2.2.2.1 hs)
      have hc_n_vol := (ctrl.eq_mildState_of_isControllerTrajectory
        (by simpa only [Pi.zero_apply, sub_zero] using hc_nom) hs).trans
        (generalObserverController_mildState_eq_volterra stab G1 G2 K1 K2 p.2
          hp_nom.2.2.2.2.2.1 hs)
      have hv_t := (observerVolterraMap_spec stab G1 G2 K1tilde K2tilde p.2
        hp_tilde.2.2.2.2.2.1).2.2.1 s hs
      have hv_n := (observerVolterraMap_spec stab G1 G2 K1 K2 p.2
        hp_nom.2.2.2.2.2.1).2.2.1 s hs
      rw [← hc_t_vol] at hv_t
      rw [← hc_n_vol] at hv_n
      have hcongr_t : stab.outputInjectionInputMap s (fun r ↦
            generalObserverOutputOp K1tilde K2tilde
              (observerVolterraMap stab G1 G2 K1tilde K2tilde p.2 y_tilde r)) =
          stab.outputInjectionInputMap s (fun r ↦ Ktilde (z_tilde r)) := by
        refine stab.outputInjectionInputMap_congr hs ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hcr := (ctrl_tilde.eq_mildState_of_isControllerTrajectory
          (by simpa only [Pi.zero_apply, sub_zero] using hc_tilde) hr.1.le).trans
          (generalObserverController_mildState_eq_volterra stab G1 G2 K1tilde K2tilde p.2
            hp_tilde.2.2.2.2.2.1 hr.1.le)
        rw [← hcr]
      have hcongr_n : stab.outputInjectionInputMap s (fun r ↦
            generalObserverOutputOp K1 K2
              (observerVolterraMap stab G1 G2 K1 K2 p.2 y_nom r)) =
          stab.outputInjectionInputMap s (fun r ↦ K (z_nom r)) := by
        refine stab.outputInjectionInputMap_congr hs ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hcr := (ctrl.eq_mildState_of_isControllerTrajectory
          (by simpa only [Pi.zero_apply, sub_zero] using hc_nom) hr.1.le).trans
          (generalObserverController_mildState_eq_volterra stab G1 G2 K1 K2 p.2
            hp_nom.2.2.2.2.2.1 hr.1.le)
        rw [← hcr]
      have h1_t := congrArg (fun w ↦ (WithLp.ofLp w).1) hv_t
      have h1_n := congrArg (fun w ↦ (WithLp.ofLp w).1) hv_n
      have h2_t := congrArg (fun w ↦ (WithLp.ofLp w).2) hv_t
      have h2_n := congrArg (fun w ↦ (WithLp.ofLp w).2) hv_n
      dsimp only [WithLp.ofLp_toLp] at h1_t h1_n h2_t h2_n
      rw [hcongr_t] at h2_t
      rw [hcongr_n] at h2_n
      refine ⟨?_, ?_⟩
      · change (WithLp.ofLp (z_tilde s)).1 - (WithLp.ofLp (z_nom s)).1 = _
        rw [h1_t, h1_n]
        have hsub := duhamelIntegral_sub S_G1 hSG1_cl s
          (hp_tilde.2.2.2.2.2.1.comp_clm G2) (hp_nom.2.2.2.2.2.1.comp_clm G2)
        have hcongr : duhamelIntegral S_G1
              (fun r ↦ G2 (y_tilde r) - G2 (y_nom r)) s =
            duhamelIntegral S_G1 (fun r ↦ G2 (dy r)) s :=
          duhamelIntegral_congr S_G1 (Eventually.of_forall fun r ↦ (map_sub G2 _ _).symm)
        rw [← hcongr, hsub]
        abel
      · change (WithLp.ofLp (z_tilde s)).2 - (WithLp.ofLp (z_nom s)).2 = _
        rw [h2_t, h2_n]
        have hm_t :=
          stab.outputInjectionController.mildState_eq_duhamel (WithLp.ofLp p.2).2 y_tilde s
        have hm_n :=
          stab.outputInjectionController.mildState_eq_duhamel (WithLp.ofLp p.2).2 y_nom s
        simp only [FeedbackStabilizable.outputInjectionController_semigroup,
          FeedbackStabilizable.outputInjectionController_inputOp] at hm_t hm_n
        rw [hm_t, hm_n]
        have hsub_dy := duhamelIntegral_sub stab.outputInjectionSemigroup
          stab.outputInjection_isComplexLinear s
          (hp_tilde.2.2.2.2.2.1.comp_clm (-stab.L)) (hp_nom.2.2.2.2.2.1.comp_clm (-stab.L))
        have hcongr_dy : duhamelIntegral stab.outputInjectionSemigroup
              (fun r ↦ (-stab.L) (y_tilde r) - (-stab.L) (y_nom r)) s =
            duhamelIntegral stab.outputInjectionSemigroup (fun r ↦ (-stab.L) (dy r)) s :=
          duhamelIntegral_congr stab.outputInjectionSemigroup
            (Eventually.of_forall fun r ↦ (map_sub (-stab.L) _ _).symm)
        have hp_tu : MemL2Loc (fun r ↦ Ktilde (z_tilde r)) := hp_tilde.1
        have hp_nu : MemL2Loc (fun r ↦ K (z_nom r)) := hp_nom.1
        have hsub_u := stab.outputInjectionInputMap_sub s hp_tu hp_nu
        rw [← hdu_eq_fun] at hsub_u
        rw [hsub_u, ← hcongr_dy, hsub_dy]
        abel
    let g : ℝ → ℝ := fun s ↦ ‖dz s‖ ^ 2
    have hg_cont : ContinuousOn g (Ici 0) :=
      (continuous_norm.comp_continuousOn hdz_cont).pow 2
    have hg_gronwall : ∀ {s : ℝ}, 0 ≤ s → s ≤ T →
        g s ≤ (A0 * ‖Ktilde - K‖ ^ 2 * ‖p‖ ^ 2) + B_gr * ∫ r in Ioc 0 s, g r := by
      intro s hs hsT
      obtain ⟨hdz1, hdz2⟩ := hdz_split hs
      have hb_G1 := hdu_G1 hs hsT (hdy_l2.comp_clm G2)
      have hb_TL := hdu_TL hs hsT (hdy_l2.comp_clm (-stab.L))
      have hb_LN := hin_LN hs (by dsimp [T] at hsT; exact hsT) hdu_l2
      have hb_io := hio_N hs (by dsimp [T] at hsT; exact hsT) hdu_l2 hdy_l2 hdy_ae_yu
      have hb_G2_in : (∫ r in Ioc 0 s, ‖G2 (dy r)‖ ^ 2) ≤
          ‖G2‖ ^ 2 * ∫ r in Ioc 0 s, ‖dy r‖ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_mono_ae ((hdy_l2.comp_clm G2).integrableOn_norm_sq hs)
          ((hdy_l2.integrableOn_norm_sq hs).const_mul _) ?_
        filter_upwards with r
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (G2.le_opNorm (dy r)) 2
      have hb_L_in : (∫ r in Ioc 0 s, ‖(-stab.L) (dy r)‖ ^ 2) ≤
          ‖-stab.L‖ ^ 2 * ∫ r in Ioc 0 s, ‖dy r‖ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_mono_ae ((hdy_l2.comp_clm (-stab.L)).integrableOn_norm_sq hs)
          ((hdy_l2.integrableOn_norm_sq hs).const_mul _) ?_
        filter_upwards with r
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) ((-stab.L).le_opNorm (dy r)) 2
      have hdz1_sq : ‖(WithLp.ofLp (dz s)).1‖ ^ 2 ≤
          (C_G1 * ‖G2‖) ^ 2 * ∫ r in Ioc 0 s, ‖dy r‖ ^ 2 := by
        rw [hdz1]
        calc ‖duhamelIntegral S_G1 (fun r ↦ G2 (dy r)) s‖ ^ 2
            ≤ C_G1 ^ 2 * ∫ r in Ioc 0 s, ‖G2 (dy r)‖ ^ 2 := hb_G1
          _ ≤ C_G1 ^ 2 * (‖G2‖ ^ 2 * ∫ r in Ioc 0 s, ‖dy r‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hb_G2_in (sq_nonneg C_G1)
          _ = (C_G1 * ‖G2‖) ^ 2 * ∫ r in Ioc 0 s, ‖dy r‖ ^ 2 := by ring
      have hdz2_sq : ‖(WithLp.ofLp (dz s)).2‖ ^ 2 ≤
          2 * ((C_TL * ‖-stab.L‖) ^ 2 * ∫ r in Ioc 0 s, ‖dy r‖ ^ 2) +
            2 * (B_LN ^ 2 * ∫ r in Ioc 0 s, ‖du_tot r‖ ^ 2) := by
        rw [hdz2]
        have htri := norm_add_sq_le_two_sq
          (duhamelIntegral stab.outputInjectionSemigroup (fun r ↦ (-stab.L) (dy r)) s)
          (stab.outputInjectionInputMap s du_tot)
        have htl_sq : ‖duhamelIntegral stab.outputInjectionSemigroup
              (fun r ↦ (-stab.L) (dy r)) s‖ ^ 2 ≤
            (C_TL * ‖-stab.L‖) ^ 2 * ∫ r in Ioc 0 s, ‖dy r‖ ^ 2 := by
          calc _ ≤ C_TL ^ 2 * ∫ r in Ioc 0 s, ‖(-stab.L) (dy r)‖ ^ 2 := hb_TL
            _ ≤ C_TL ^ 2 * (‖-stab.L‖ ^ 2 * ∫ r in Ioc 0 s, ‖dy r‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hb_L_in (sq_nonneg C_TL)
            _ = _ := by ring
        exact htri.trans (add_le_add (mul_le_mul_of_nonneg_left htl_sq (by norm_num))
          (mul_le_mul_of_nonneg_left hb_LN (by norm_num)))
      have hdz_vol : g s ≤ C_vol_sq * ∫ r in Ioc 0 s, ‖du_tot r‖ ^ 2 := by
        set I_dy : ℝ := ∫ r in Ioc 0 s, ‖dy r‖ ^ 2
        set I_du : ℝ := ∫ r in Ioc 0 s, ‖du_tot r‖ ^ 2
        have hsum_12 : ‖(WithLp.ofLp (dz s)).1‖ ^ 2 + ‖(WithLp.ofLp (dz s)).2‖ ^ 2 ≤
            ((C_G1 * ‖G2‖) ^ 2 + 2 * (C_TL * ‖-stab.L‖) ^ 2) * I_dy +
              2 * B_LN ^ 2 * I_du := by
          have h12 := add_le_add hdz1_sq hdz2_sq
          have h_eq : (C_G1 * ‖G2‖) ^ 2 * I_dy +
                (2 * ((C_TL * ‖-stab.L‖) ^ 2 * I_dy) + 2 * (B_LN ^ 2 * I_du)) =
              ((C_G1 * ‖G2‖) ^ 2 + 2 * (C_TL * ‖-stab.L‖) ^ 2) * I_dy +
                2 * B_LN ^ 2 * I_du := by ring
          exact h12.trans_eq h_eq
        have h_dy_coeff : 0 ≤ (C_G1 * ‖G2‖) ^ 2 + 2 * (C_TL * ‖-stab.L‖) ^ 2 := by positivity
        calc g s
            = ‖(WithLp.ofLp (dz s)).1‖ ^ 2 + ‖(WithLp.ofLp (dz s)).2‖ ^ 2 :=
                withLp2_prod_norm_sq (dz s)
          _ ≤ ((C_G1 * ‖G2‖) ^ 2 + 2 * (C_TL * ‖-stab.L‖) ^ 2) * I_dy +
                2 * B_LN ^ 2 * I_du := hsum_12
          _ ≤ ((C_G1 * ‖G2‖) ^ 2 + 2 * (C_TL * ‖-stab.L‖) ^ 2) * (C_ioN ^ 2 * I_du) +
                2 * B_LN ^ 2 * I_du :=
              add_le_add (mul_le_mul_of_nonneg_left hb_io h_dy_coeff) le_rfl
          _ = C_vol_sq * I_du := by dsimp [C_vol_sq]; ring
      have hb_du : (∫ r in Ioc 0 s, ‖du_tot r‖ ^ 2) ≤
          2 * (‖K‖ ^ 2 + 2 * ‖Ktilde - K‖ ^ 2) * (∫ r in Ioc 0 s, g r) +
            4 * ‖Ktilde - K‖ ^ 2 * M ^ 2 * T * ‖p‖ ^ 2 := by
        have hint_rhs : IntegrableOn (fun r ↦
              2 * (‖K‖ ^ 2 + 2 * ‖Ktilde - K‖ ^ 2) * g r +
                4 * ‖Ktilde - K‖ ^ 2 * M ^ 2 * ‖p‖ ^ 2) (Ioc 0 s) volume :=
          ((hg_cont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc |>.mono_set
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hsT))).const_mul _ |>.add
            (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        have hm : (∫ r in Ioc 0 s, ‖du_tot r‖ ^ 2) ≤ ∫ r in Ioc 0 s,
              (2 * (‖K‖ ^ 2 + 2 * ‖Ktilde - K‖ ^ 2) * g r +
                4 * ‖Ktilde - K‖ ^ 2 * M ^ 2 * ‖p‖ ^ 2) := by
          refine integral_mono_ae (hdu_l2.integrableOn_norm_sq hs) hint_rhs ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have htri1 := norm_add_sq_le_two_sq (K (dz r)) ((Ktilde - K) (z_tilde r))
          have hk1 : ‖K (dz r)‖ ^ 2 ≤ ‖K‖ ^ 2 * g r := by
            simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm (dz r)) 2
          have hz_eq : z_tilde r = dz r + z_nom r := by dsimp [dz]; abel
          have hzt_sq : ‖z_tilde r‖ ^ 2 ≤ 2 * g r + 2 * (M * ‖p‖) ^ 2 := by
            rw [hz_eq]
            have htri2 := norm_add_sq_le_two_sq (dz r) (z_nom r)
            have hzn := pow_le_pow_left₀ (norm_nonneg _) (hnom_norm hr.1.le) 2
            exact htri2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hzn (by norm_num)))
          have hk2 : ‖(Ktilde - K) (z_tilde r)‖ ^ 2 ≤
              ‖Ktilde - K‖ ^ 2 * (2 * g r + 2 * (M * ‖p‖) ^ 2) := by
            have h := pow_le_pow_left₀ (norm_nonneg _) ((Ktilde - K).le_opNorm (z_tilde r)) 2
            rw [mul_pow] at h
            exact h.trans (mul_le_mul_of_nonneg_left hzt_sq (sq_nonneg _))
          dsimp only [du_tot]
          exact (htri1.trans (add_le_add (mul_le_mul_of_nonneg_left hk1 (by norm_num))
            (mul_le_mul_of_nonneg_left hk2 (by norm_num)))).trans_eq (by ring)
        have hint_g : IntegrableOn g (Ioc 0 s) volume :=
          (hg_cont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc |>.mono_set
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hsT))
        rw [integral_add (hint_g.const_mul _) (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
          integral_const_mul, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hs, smul_eq_mul] at hm
        have h_const_le : s * (4 * ‖Ktilde - K‖ ^ 2 * M ^ 2 * ‖p‖ ^ 2) ≤
            4 * ‖Ktilde - K‖ ^ 2 * M ^ 2 * T * ‖p‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_right hsT
            (by positivity : 0 ≤ 4 * ‖Ktilde - K‖ ^ 2 * M ^ 2 * ‖p‖ ^ 2)
          exact this.trans_eq (by ring)
        exact hm.trans (add_le_add le_rfl h_const_le)
      have h_K_sq : 2 * (‖K‖ ^ 2 + 2 * ‖Ktilde - K‖ ^ 2) ≤ 2 * (‖K‖ ^ 2 + 2) := by
        have hΔK_sq : ‖Ktilde - K‖ ^ 2 ≤ 1 := by
          simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hΔK_le1 2
        have h_two : 2 * ‖Ktilde - K‖ ^ 2 ≤ 2 :=
          (mul_le_mul_of_nonneg_left hΔK_sq (by norm_num)).trans_eq (mul_one 2)
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h_two) (by norm_num)
      have hint_g_nn : 0 ≤ ∫ r in Ioc 0 s, g r := integral_nonneg fun _ ↦ sq_nonneg _
      have hb_du' : (∫ r in Ioc 0 s, ‖du_tot r‖ ^ 2) ≤
          2 * (‖K‖ ^ 2 + 2) * (∫ r in Ioc 0 s, g r) +
            4 * ‖Ktilde - K‖ ^ 2 * M ^ 2 * T * ‖p‖ ^ 2 :=
        hb_du.trans (add_le_add (mul_le_mul_of_nonneg_right h_K_sq hint_g_nn) le_rfl)
      calc g s
          ≤ C_vol_sq * ∫ r in Ioc 0 s, ‖du_tot r‖ ^ 2 := hdz_vol
        _ ≤ C_vol_sq * (2 * (‖K‖ ^ 2 + 2) * (∫ r in Ioc 0 s, g r) +
              4 * ‖Ktilde - K‖ ^ 2 * M ^ 2 * T * ‖p‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hb_du' hCvol_nn
        _ = (A0 * ‖Ktilde - K‖ ^ 2 * ‖p‖ ^ 2) + B_gr * ∫ r in Ioc 0 s, g r := by
            dsimp [A0, B_gr]; ring
    have hgr_sol : ∀ {s : ℝ}, 0 ≤ s → s ≤ T →
        g s ≤ A0 * ‖Ktilde - K‖ ^ 2 * ‖p‖ ^ 2 *
          (1 + B_gr * T * Real.exp (B_gr * T)) :=
      volterra_l2_gronwall_bound hg_cont (fun {_} _ ↦ sq_nonneg _)
        (by positivity) hBgr_nn hT_nn hg_gronwall
    have hdz_le : ∀ {s : ℝ}, 0 ≤ s → s ≤ T → ‖dz s‖ ≤ Cz * ‖Ktilde - K‖ * ‖p‖ := by
      intro s hs hsT
      have hs_sq := hgr_sol hs hsT
      have heq : (A0 * ‖Ktilde - K‖ ^ 2 * ‖p‖ ^ 2) *
            (1 + B_gr * T * Real.exp (B_gr * T)) =
          (Cz * ‖Ktilde - K‖ * ‖p‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hCzsq_nn]; dsimp [Cz_sq]; ring
      rw [heq] at hs_sq
      have hpos : 0 ≤ Cz * ‖Ktilde - K‖ * ‖p‖ := by positivity
      exact (sq_le_sq₀ (norm_nonneg _) hpos).mp hs_sq
    have hdz_T := hdz_le hT_nn le_rfl
    have hdx_T : ‖x_tilde T - x_nom T‖ ≤ Cx * ‖Ktilde - K‖ * ‖p‖ := by
      rw [hx_split hT_nn]
      have hz_tilde_le : ∀ {s : ℝ}, 0 ≤ s → s ≤ T → ‖z_tilde s‖ ≤ (Cz + M) * ‖p‖ := by
        intro s hs hsT
        have h1 : z_tilde s = dz s + z_nom s := by dsimp [dz]; abel
        calc ‖z_tilde s‖
            ≤ ‖dz s‖ + ‖z_nom s‖ := h1 ▸ norm_add_le _ _
          _ ≤ Cz * ‖Ktilde - K‖ * ‖p‖ + M * ‖p‖ := add_le_add (hdz_le hs hsT) (hnom_norm hs)
          _ ≤ Cz * 1 * ‖p‖ + M * ‖p‖ := by
              have hle : Cz * ‖Ktilde - K‖ * ‖p‖ ≤ Cz * 1 * ‖p‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hΔK_le1 (Real.sqrt_nonneg _)) (norm_nonneg p)
              linarith
          _ = (Cz + M) * ‖p‖ := by ring
      have hterm1 : ‖plant.controlChannel.inputMap T (fun s ↦ K (dz s))‖ ≤
          B_inN * ‖K‖ * Real.sqrt T * Cz * ‖Ktilde - K‖ * ‖p‖ := by
        have hb1 := hin_N hT_nn le_rfl ((MemL2Loc.of_continuousOn hdz_cont).comp_clm K)
        have hb2 : (∫ s in Ioc 0 T, ‖K (dz s)‖ ^ 2) ≤
            (‖K‖ * Real.sqrt T * Cz * ‖Ktilde - K‖ * ‖p‖) ^ 2 := by
          have hm : (∫ s in Ioc 0 T, ‖K (dz s)‖ ^ 2) ≤
              ∫ _ in Ioc 0 T, (‖K‖ * Cz * ‖Ktilde - K‖ * ‖p‖) ^ 2 := by
            refine integral_mono_ae
              (((MemL2Loc.of_continuousOn hdz_cont).comp_clm K).integrableOn_norm_sq hT_nn)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            have hs_le := (K.le_opNorm (dz s)).trans
              (mul_le_mul_of_nonneg_left (hdz_le hs.1.le hs.2) (norm_nonneg _))
            exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [mul_assoc] using hs_le) 2
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hT_nn, smul_eq_mul] at hm
          calc (∫ s in Ioc 0 T, ‖K (dz s)‖ ^ 2)
              ≤ T * (‖K‖ * Cz * ‖Ktilde - K‖ * ‖p‖) ^ 2 := hm
            _ = (‖K‖ * Real.sqrt T * Cz * ‖Ktilde - K‖ * ‖p‖) ^ 2 := by
                simp only [mul_pow, Real.sq_sqrt hT_nn]; ring
        have hsq : ‖plant.controlChannel.inputMap T (fun s ↦ K (dz s))‖ ^ 2 ≤
            (B_inN * ‖K‖ * Real.sqrt T * Cz * ‖Ktilde - K‖ * ‖p‖) ^ 2 := by
          calc _ ≤ B_inN ^ 2 * ∫ s in Ioc 0 T, ‖K (dz s)‖ ^ 2 := hb1
            _ ≤ B_inN ^ 2 * (‖K‖ * Real.sqrt T * Cz * ‖Ktilde - K‖ * ‖p‖) ^ 2 :=
                mul_le_mul_of_nonneg_left hb2 (sq_nonneg _)
            _ = _ := by ring
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      have hterm2 :
          ‖plant.controlChannel.inputMap T (fun s ↦ (Ktilde - K) (z_tilde s))‖ ≤
          B_inN * Real.sqrt T * (Real.sqrt 2 * (Cz + M)) * ‖Ktilde - K‖ * ‖p‖ := by
        have hb1 := hin_N hT_nn le_rfl hδu_l2
        have hb2 : (∫ s in Ioc 0 T, ‖(Ktilde - K) (z_tilde s)‖ ^ 2) ≤
            (Real.sqrt T * (Cz + M) * ‖Ktilde - K‖ * ‖p‖) ^ 2 := by
          have hm : (∫ s in Ioc 0 T, ‖(Ktilde - K) (z_tilde s)‖ ^ 2) ≤
              ∫ _ in Ioc 0 T, ((Cz + M) * ‖Ktilde - K‖ * ‖p‖) ^ 2 := by
            refine integral_mono_ae (hδu_l2.integrableOn_norm_sq hT_nn)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            have hs_le := ((Ktilde - K).le_opNorm (z_tilde s)).trans
              (mul_le_mul_of_nonneg_left (hz_tilde_le hs.1.le hs.2) (norm_nonneg _))
            exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hT_nn, smul_eq_mul] at hm
          calc _ ≤ T * ((Cz + M) * ‖Ktilde - K‖ * ‖p‖) ^ 2 := hm
            _ = (Real.sqrt T * (Cz + M) * ‖Ktilde - K‖ * ‖p‖) ^ 2 := by
                simp only [mul_pow, Real.sq_sqrt hT_nn]; ring
        have hsq : ‖plant.controlChannel.inputMap T
              (fun s ↦ (Ktilde - K) (z_tilde s))‖ ^ 2 ≤
            (B_inN * Real.sqrt T * (Real.sqrt 2 * (Cz + M)) * ‖Ktilde - K‖ * ‖p‖) ^ 2 := by
          have h12 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
          have hsq12 : (Real.sqrt T * (Cz + M) * ‖Ktilde - K‖ * ‖p‖) ^ 2 ≤
              (Real.sqrt T * (Real.sqrt 2 * (Cz + M)) * ‖Ktilde - K‖ * ‖p‖) ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            have h0 : 0 ≤ Real.sqrt T * ‖Ktilde - K‖ * ‖p‖ := by positivity
            have hcm : 1 * (Cz + M) ≤ Real.sqrt 2 * (Cz + M) :=
              mul_le_mul_of_nonneg_right h12 (by positivity)
            calc Real.sqrt T * (Cz + M) * ‖Ktilde - K‖ * ‖p‖
                = (1 * (Cz + M)) * (Real.sqrt T * ‖Ktilde - K‖ * ‖p‖) := by ring
              _ ≤ (Real.sqrt 2 * (Cz + M)) * (Real.sqrt T * ‖Ktilde - K‖ * ‖p‖) :=
                  mul_le_mul_of_nonneg_right hcm h0
              _ = _ := by ring
          calc _ ≤ B_inN ^ 2 * ∫ s in Ioc 0 T, ‖(Ktilde - K) (z_tilde s)‖ ^ 2 := hb1
            _ ≤ B_inN ^ 2 * (Real.sqrt T * (Real.sqrt 2 * (Cz + M)) *
                  ‖Ktilde - K‖ * ‖p‖) ^ 2 :=
                mul_le_mul_of_nonneg_left (hb2.trans hsq12) (sq_nonneg _)
            _ = _ := by ring
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      have hadd := plant.controlChannel.inputMap_add T
        ((MemL2Loc.of_continuousOn hdz_cont).comp_clm K) hδu_l2
      calc ‖plant.controlChannel.inputMap T du_tot‖
          = ‖plant.controlChannel.inputMap T (fun s ↦ K (dz s)) +
              plant.controlChannel.inputMap T (fun s ↦ (Ktilde - K) (z_tilde s))‖ := by rw [hadd]
        _ ≤ ‖plant.controlChannel.inputMap T (fun s ↦ K (dz s))‖ +
              ‖plant.controlChannel.inputMap T (fun s ↦ (Ktilde - K) (z_tilde s))‖ :=
            norm_add_le _ _
        _ ≤ B_inN * ‖K‖ * Real.sqrt T * Cz * ‖Ktilde - K‖ * ‖p‖ +
              B_inN * Real.sqrt T * (Real.sqrt 2 * (Cz + M)) * ‖Ktilde - K‖ * ‖p‖ :=
            add_le_add hterm1 hterm2
        _ = Cx * ‖Ktilde - K‖ * ‖p‖ := by dsimp [Cx]; ring
    have hp_diff : ‖cl_tilde.semigroup.realOperator T p - cl.semigroup.realOperator T p‖ ≤
        max Cx Cz * ‖Ktilde - K‖ * ‖p‖ := by
      have hpt := hunf_tilde rfl rfl T hT_nn
      have hpn := hunf_nom rfl rfl T hT_nn
      rw [← hpt, ← hpn, Prod.mk_sub_mk, Prod.norm_def]
      exact max_le (hdx_T.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (norm_nonneg _)))
        (hdz_T.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (norm_nonneg _)))
    have hp_nom_le : ‖cl.semigroup.realOperator T p‖ ≤ (1 / 2) * ‖p‖ :=
      (cl.semigroup.realOperator T).le_opNorm p |>.trans
        (mul_le_mul_of_nonneg_right ((hb.bound T hT_nn).trans hNT) (norm_nonneg p))
    have hdiff_quarter : ‖cl_tilde.semigroup.realOperator T p - cl.semigroup.realOperator T p‖ ≤
        (1 / 4) * ‖p‖ := by
      have hε_bound : max Cx Cz * ‖Ktilde - K‖ ≤ 1 / 4 := by
        have hK2 : ‖Ktilde - K‖ ≤ 1 / (4 * (max Cx Cz + 1)) :=
          hKtilde.le.trans (min_le_right _ _)
        have hden_pos : 0 < 4 * (max Cx Cz + 1) :=
          mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hmax_nn zero_lt_one)
        calc max Cx Cz * ‖Ktilde - K‖
            ≤ max Cx Cz * (1 / (4 * (max Cx Cz + 1))) :=
              mul_le_mul_of_nonneg_left hK2 hmax_nn
          _ ≤ (max Cx Cz + 1) * (1 / (4 * (max Cx Cz + 1))) :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
                (one_div_nonneg.mpr hden_pos.le)
          _ = 1 / 4 := by
              have hne : max Cx Cz + 1 ≠ 0 :=
                ne_of_gt (add_pos_of_nonneg_of_pos hmax_nn zero_lt_one)
              field_simp [hne]
      exact hp_diff.trans (mul_le_mul_of_nonneg_right hε_bound (norm_nonneg p))
    set v := cl_tilde.semigroup.realOperator T p
    set u := cl.semigroup.realOperator T p
    calc ‖v‖
        = ‖(v - u) + u‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
      _ ≤ (1 / 4) * ‖p‖ + (1 / 2) * ‖p‖ := add_le_add hdiff_quarter hp_nom_le
      _ = (3 / 4) * ‖p‖ := by ring
  exact isExponentiallyStable_of_norm_lt_one cl_tilde.semigroup hT_pos
    (hnorm_T.trans_lt (by norm_num))

/-- **RORP preservation under full PDE–ODE observer gain perturbations (`Subsection 4.3`,
`lines 733–736`)**: for `‖generalObserverOutputOp K1tilde K2tilde -
generalObserverOutputOp K1 (stab.K0 + K1.comp HK)‖ < ε`, the full perturbed PDE–ODE controller
`generalObserverController stab G1 G2 K1tilde K2tilde` (updating both `outputOp`
and $\mathcal{G}_1$) preserves closed-loop exponential stability and solves the
Robust Output Regulation Problem (`SolvesRORP`). -/
theorem generalObserverController_solvesRORP_of_norm_sub_lt
    {Z0 : Type*} [NormedAddCommGroup Z0] [InnerProductSpace ℂ Z0] [CompleteSpace Z0]
    {U Y : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (plant : PlantWithDisturbance X U U_d Y)
    (stab : FeedbackStabilizable plant.toRegularLinearSystem)
    (ω : ExosystemFrequencies q)
    (G1 : Z0 →L[ℂ] Z0) (G2 : Y →L[ℂ] Z0) (G2_inv : Z0 →L[ℂ] Y)
    (hG2_inv : ∀ e : Y, G2_inv (G2 e) = e)
    (B1 : U →L[ℂ] Z0) (HK : X →L[ℂ] Z0) (K1 : Z0 →L[ℂ] U)
    (h_sylv : ∀ (dx X_int : X) (U_int : U) (Y_int : Y),
      (∀ ω₀ : ℝ,
        stab.transferFunPKI ((ω₀ : ℂ) * Complex.I) dx =
          ((ω₀ : ℂ) * Complex.I) • stab.transferFunPKI ((ω₀ : ℂ) * Complex.I) X_int +
            stab.transferFunPK ((ω₀ : ℂ) * Complex.I) U_int - Y_int) →
      HK dx = G1 (HK X_int) + B1 U_int - G2 Y_int)
    (h_im : ∀ (k : Fin (q + 1)) (s : ℝ), s ^ 2 = 1 →
      ∀ (z0 : Z0) (e0 : Y),
        (((s * ω.freq k : ℝ) : ℂ) * Complex.I) • z0 - G1 z0 = G2 e0 → e0 = 0)
    (h_stab : IsExponentiallyStable
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
        ((G1 + B1.comp K1).restrictScalars ℝ))) :
    let K2 := stab.K0 + K1.comp HK
    ∃ ε : ℝ, 0 < ε ∧ ∀ (K1tilde : Z0 →L[ℂ] U) (K2tilde : X →L[ℂ] U),
      ‖generalObserverOutputOp K1tilde K2tilde - generalObserverOutputOp K1 K2‖ < ε →
      let ctrl_tilde := generalObserverController stab G1 G2 K1tilde K2tilde
      SolvesRORP plant ctrl_tilde (canonicalClosedLoop plant ctrl_tilde) ω := by
  intro K2
  have hnom_stab : IsExponentiallyStable
      (canonicalClosedLoop plant (generalObserverController stab G1 G2 K1 K2)).semigroup :=
    generalObserverClosedLoop_isExponentiallyStable plant stab G1 G2 B1 HK K1 h_sylv h_stab
  obtain ⟨ε, hε_pos, hε⟩ :=
    generalObserverController_isExponentiallyStable_of_norm_sub_lt plant stab G1 G2 K1 K2 hnom_stab
  refine ⟨ε, hε_pos, fun K1tilde K2tilde hKtilde ↦ ?_⟩
  exact generalObserver_withOutputOp_solvesRORP plant stab ω G1 G2 G2_inv hG2_inv
    K1tilde K2tilde (generalObserverOutputOp K1tilde K2tilde) h_im
    (canonicalClosedLoop plant (generalObserverController stab G1 G2 K1tilde K2tilde))
    (hε K1tilde K2tilde hKtilde)

/-- **RORP preservation under small approximations of `K₁` and `H_K` (`Subsection 4.3`,
`lines 731–736`)**: for any stabilizing gain `K1` making `G1 + B1 K1` Hurwitz, there exists
`δ > 0` such that whenever `‖K1tilde - K1‖ < δ` and `‖HKtilde - HKOp stab ω‖ < δ`, the full
perturbed PDE–ODE observer controller `generalObserverController stab (G1Op ω p) (G2Op p q)
K1tilde (stab.K0 + K1tilde.comp HKtilde)` (updating both `outputOp` and $\mathcal{G}_1$ without
retaining exact `(K1, HKOp stab ω)`) preserves closed-loop exponential stability and solves the
Robust Output Regulation Problem (`SolvesRORP`). -/
theorem observerController_perturbed_solvesRORP
    (plant : PlantWithDisturbance X (EuclideanSpace ℂ (Fin m)) U_d (EuclideanSpace ℂ (Fin p)))
    (stab : FeedbackStabilizable plant.toRegularLinearSystem)
    (ω : ExosystemFrequencies q)
    (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m))
    (h_hurwitz : ∀ lambda ∈ spectrum ℂ (G1Op ω p + (B1Op stab ω).comp K1), lambda.re < 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (K1tilde : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m))
        (HKtilde : X →L[ℂ] InternalModelSpace p q),
        ‖K1tilde - K1‖ < δ → ‖HKtilde - HKOp stab ω‖ < δ →
        let K2tilde := stab.K0 + K1tilde.comp HKtilde
        let ctrl_tilde := generalObserverController stab (G1Op ω p) (G2Op p q) K1tilde K2tilde
        SolvesRORP plant ctrl_tilde (canonicalClosedLoop plant ctrl_tilde) ω := by
  have h_stab := isExponentiallyStable_ofBounded_of_spectrum_re_neg _ h_hurwitz
  obtain ⟨ε, hε_pos, hε⟩ := generalObserverController_solvesRORP_of_norm_sub_lt plant stab ω
    (G1Op ω p) (G2Op p q) (G2LeftInv p q) (G2LeftInv_G2Op p q)
    (B1Op stab ω) (HKOp stab ω) K1 (HKOp_sylvester plant stab ω)
    (G1Op_G2Op_internalModel ω) h_stab
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_delta_norm_assembledFeedbackGain_sub_lt stab.K0 K1 (HKOp stab ω) hε_pos
  refine ⟨δ, hδ_pos, fun K1tilde HKtilde hK1 hHK ↦ ?_⟩
  let K2tilde := stab.K0 + K1tilde.comp HKtilde
  have hnorm_le : ‖generalObserverOutputOp K1tilde K2tilde -
        generalObserverOutputOp K1 (stab.K0 + K1.comp (HKOp stab ω))‖ ≤
      ‖assembledFeedbackGain stab.K0 K1tilde HKtilde -
        assembledFeedbackGain stab.K0 K1 (HKOp stab ω)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
    have heq : (generalObserverOutputOp K1tilde K2tilde -
          generalObserverOutputOp K1 (stab.K0 + K1.comp (HKOp stab ω))) z =
        (assembledFeedbackGain stab.K0 K1tilde HKtilde -
          assembledFeedbackGain stab.K0 K1 (HKOp stab ω)) (WithLp.ofLp z) := by
      simp only [sub_apply, generalObserverOutputOp_apply, add_apply,
        ContinuousLinearMap.comp_apply, assembledFeedbackGain_apply, K2tilde]
      abel
    have hz_of : ‖WithLp.ofLp z‖ ≤ ‖z‖ := by
      have hsq : ‖z‖ ^ 2 = ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 z
      have h1 : ‖(WithLp.ofLp z).1‖ ≤ ‖z‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖(WithLp.ofLp z).2‖])
      have h2 : ‖(WithLp.ofLp z).2‖ ≤ ‖z‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖(WithLp.ofLp z).1‖])
      exact (Prod.norm_def (WithLp.ofLp z)).symm ▸ max_le h1 h2
    rw [heq]
    exact ((assembledFeedbackGain stab.K0 K1tilde HKtilde -
      assembledFeedbackGain stab.K0 K1 (HKOp stab ω)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hz_of (norm_nonneg _))
  exact hε K1tilde K2tilde (hnorm_le.trans_lt (hδ K1tilde HKtilde hK1 hHK))

/-- **RORP preservation under finite-rank truncation `H_K^N → H_K` (`Subsection 4.3`,
`lines 738–750`)**: for any countable orthonormal basis `b : HilbertBasis ℕ ℂ X` and stabilizing
gain `K1`, replacing `HKOp stab ω` by its `N`-term finite-rank truncation
`approxFiniteRankOp b (HKOp stab ω) N` in the PDE–ODE observer controller
`generalObserverController stab (G1Op ω p) (G2Op p q) K1 (stab.K0 + K1.comp HK_N)` (eliminating
exact `HKOp stab ω` from both `outputOp` and $\mathcal{G}_1$) yields an exponentially stable closed
loop solving the Robust Output Regulation Problem (`SolvesRORP`) for all sufficiently large `N`. -/
theorem observerController_approxHK_solvesRORP
    (plant : PlantWithDisturbance X (EuclideanSpace ℂ (Fin m)) U_d (EuclideanSpace ℂ (Fin p)))
    (stab : FeedbackStabilizable plant.toRegularLinearSystem)
    (ω : ExosystemFrequencies q)
    (b : HilbertBasis ℕ ℂ X)
    (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m))
    (h_hurwitz : ∀ lambda ∈ spectrum ℂ (G1Op ω p + (B1Op stab ω).comp K1), lambda.re < 0) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      let HK_N := approxFiniteRankOp b (HKOp stab ω) N
      let K2_N := stab.K0 + K1.comp HK_N
      let ctrl_N := generalObserverController stab (G1Op ω p) (G2Op p q) K1 K2_N
      SolvesRORP plant ctrl_N (canonicalClosedLoop plant ctrl_N) ω := by
  obtain ⟨δ, hδ_pos, hδ⟩ := observerController_perturbed_solvesRORP plant stab ω K1 h_hurwitz
  have htend := tendsto_norm_approxFiniteRankOp_sub b (HKOp stab ω)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N0, hN0⟩ := htend δ hδ_pos
  refine ⟨N0, fun N hN ↦ ?_⟩
  have hHK : ‖approxFiniteRankOp b (HKOp stab ω) N - HKOp stab ω‖ < δ := by
    simpa only [Real.dist_eq, sub_zero, abs_norm] using hN0 N hN
  exact hδ K1 (approxFiniteRankOp b (HKOp stab ω) N)
    (by simpa only [sub_self, norm_zero] using hδ_pos) hHK

end ObserverPerturbation

end Papers.arxiv_2203_09871
