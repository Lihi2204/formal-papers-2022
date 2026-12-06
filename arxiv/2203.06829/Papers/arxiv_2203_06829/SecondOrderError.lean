module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Ju, Xiao Li, Zhonghua Qiao,
   "Stabilized Exponential-SAV Schemes Preserving Energy Dissipation Law and Maximum Bound
   Principle for The Allen–Cahn Type Equations", arXiv:2203.06829 (arXiv:2203.06829v2),
   https://arxiv.org/abs/2203.06829, DOI: https://doi.org/10.1007/s10915-022-01921-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06829.SecondOrderTruncation
public import Papers.arxiv_2203_06829.SecondOrderPredictorError
public import Papers.arxiv_2203_06829.Potentials

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Error Estimates for the Second-Order Stabilized Exponential-SAV Scheme (`sESAV2`)

Global $O(\tau^2 + h^2)$ fully discrete convergence (Theorem 3.6) and joint intended-domain
non-vacuity witnesses for the second-order predictor–corrector stabilized exponential scalar
auxiliary variable (`sESAV2`) scheme for the two-dimensional periodic Allen–Cahn equation on
$\Omega = (0, L)^2$, following Section 3.2.2 of Ju–Li–Qiao (`arXiv:2203.06829v2`). Fixed-mesh
semidiscrete $O(\tau^2)$ temporal convergence lives in the companion module
`Papers/arxiv_2203_06829/SecondOrderSemidiscrete.lean`.

Both convex open-domain formulations (`U ⊆ ℝ` convex and open with `[-β, β] ⊆ U`, covering
singular potentials such as the Flory–Huggins logarithmic potential on `(-1, 1)`) and global `C^2`
formulations are proved directly under standard Lean axioms using the repaired 2D MBP time-step
threshold `sESAV2TimeStepBound`.

## Main declarations

* **Fully discrete `sESAV2` global $O(\tau^2 + h^2)$ convergence (Theorem 3.6)**:
  `sESAV2_error_estimate_on_open`,
  `sESAV2_error_estimate`.
* **Non-degenerate intended-domain joint witnesses**:
  `exists_decayingMode_sESAV2_error_witness`,
  `exists_doubleWell_sESAV2_error_witness`.

## Source correspondence

* `sESAV_MBP_rev1.tex`:
  * Theorem 3.6 (lines 1724–1973): `sESAV2_error_estimate_on_open`,
    `sESAV2_error_estimate`.

## Formalization Notes

* Theorem 3.6 (`sESAV_MBP_rev1.tex:1729`) invokes the 2D MBP time-step condition Eq. (3.36)
  (`sESAV_MBP_rev1.tex:1402`); accordingly, the formalization uses the sharp 2D periodic threshold
  `sESAV2TimeStepBound` (`(κ G^* / 2 + 2 ε^2 / h^2)⁻¹`) from
  `Papers/arxiv_2203_06829/SecondOrderScheme.lean` (see `README.md#formalization-notes`).
* Theorem 3.6 (`sESAV_MBP_rev1.tex:1727`) assumes qualitatively that $u_e$ is *"smooth enough on
  $[0, T] \times \overline{\Omega}$"*; `sESAV2_error_estimate_on_open` and `sESAV2_error_estimate`
  instantiate this explicitly as `ContDiff ℝ 4 uInit`, `ContDiff ℝ 4 (Function.uncurry uExact)`,
  and `ContDiffOn ℝ 2 f U` on convex open `U ⊇ [-β, β]` (or global `ContDiff ℝ 2 f`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2203_06829

/-! ### 1. Fully Discrete $O(\tau^2 + h^2)$ Error Estimate (Theorem 3.6) -/

section TheoremSix

private lemma abs_sub_le_of_hasDerivAt_Icc_cn {g g' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ r ∈ Set.Icc a b, HasDerivAt g (g' r) r) (hC : ∀ r ∈ Set.Icc a b, |g' r| ≤ C) :
    |g b - g a| ≤ C * (b - a) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr ↦ (hd r hr).hasDerivWithinAt)
    (fun r hr ↦ by simpa only [Real.norm_eq_abs] using hC r hr)
    (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h

private lemma discreteL2Norm_midpoint_sub_le {L β : ℝ} {M : ℕ} [NeZero M] (hL : 0 ≤ L)
    {v1 v0 w : ZMod M × ZMod M → ℝ} (h1 : ‖v1‖ ≤ β) (h0 : ‖v0‖ ≤ β) (hw : ‖w‖ ≤ β) :
    discreteL2Norm L M (discreteMidpoint v1 v0 - w) ≤ L * (2 * max 0 β) :=
  (discreteL2Norm_le_mul_norm hL _).trans (mul_le_mul_of_nonneg_left
    (norm_grid_le_iff.mpr fun p ↦ by
      rw [Pi.sub_apply, discreteMidpoint_apply]
      have a1 := abs_le.mp ((abs_apply_le_norm v1 p).trans (h1.trans (le_max_right 0 β)))
      have a0 := abs_le.mp ((abs_apply_le_norm v0 p).trans (h0.trans (le_max_right 0 β)))
      have aw := abs_le.mp ((abs_apply_le_norm w p).trans (hw.trans (le_max_right 0 β)))
      rw [abs_le]
      constructor <;> linarith) hL)

private lemma exists_exact_timeDiff_l2_bound {L T : ℝ} {uExact : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hu_reg : ContDiff ℝ 4 (Function.uncurry uExact)) :
    ∃ B_ut ≥ 0, ∀ (M : ℕ) [NeZero M], ∀ tk tk1 τ : ℝ,
      0 ≤ tk → 0 < τ → tk1 = tk + τ → tk + τ ≤ T →
        discreteL2Norm L M
          (discreteTimeDiff τ (gridRestrict L M (uExact tk1)) (gridRestrict L M (uExact tk))) ≤
          L * B_ut := by
  let Ufn : ℝ × (ℝ × ℝ) → ℝ := Function.uncurry uExact
  have hut_cont : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ Ufn q (1, (0, 0))) := by
    change Continuous (fun q ↦ (ContinuousLinearMap.apply ℝ ℝ (1, (0, 0))) (fderiv ℝ Ufn q))
    exact ((ContinuousLinearMap.apply ℝ ℝ (1, (0, 0))).contDiff.comp
      (hu_reg.fderiv_right (m := (3 : ℕ)) le_rfl)).continuous
  have hderiv_Ufn : ∀ r : ℝ, ∀ q : ℝ × ℝ, HasDerivAt (fun s ↦ Ufn (s, q))
      (fderiv ℝ Ufn (r, q) (1, (0, 0))) r := fun r q ↦ by
    have hdiff : DifferentiableAt ℝ Ufn (r, q) :=
      (hu_reg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).differentiable (by simp) (r, q)
    have hpair : HasDerivAt (fun s : ℝ ↦ (s, q)) (1, (0, 0)) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r q)
    exact hdiff.hasFDerivAt.comp_hasDerivAt r hpair
  obtain ⟨q₀, _, hq₀⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_isMaxOn
    ⟨(0, (0, 0)), ⟨le_rfl, hT.le⟩, ⟨le_rfl, hL.le⟩, ⟨le_rfl, hL.le⟩⟩ hut_cont.abs.continuousOn
  refine ⟨|fderiv ℝ Ufn q₀ (1, (0, 0))|, abs_nonneg _, fun M _ tk tk1 τ htk0 hτ htk1_eq htk1_leT ↦
    (discreteL2Norm_le_mul_norm hL.le _).trans (mul_le_mul_of_nonneg_left
      (norm_grid_le_iff.mpr fun p ↦ ?_) hL.le)⟩
  have hgp_mem : gridPoint L M p ∈ Set.Icc 0 L ×ˢ Set.Icc 0 L :=
    ⟨⟨by rw [gridPoint_fst]; exact mul_nonneg (Nat.cast_nonneg _) (meshStep_nonneg hL.le),
      by rw [gridPoint_fst]
         exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p.1.val_lt.le)
           (meshStep_nonneg hL.le)).trans_eq (mul_meshStep L M)⟩,
      ⟨by rw [gridPoint_snd]; exact mul_nonneg (Nat.cast_nonneg _) (meshStep_nonneg hL.le),
        by rw [gridPoint_snd]
           exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p.2.val_lt.le)
             (meshStep_nonneg hL.le)).trans_eq (mul_meshStep L M)⟩⟩
  rw [discreteTimeDiff_apply, gridRestrict_apply, gridRestrict_apply, htk1_eq]
  have hd_sub := abs_sub_le_of_hasDerivAt_Icc_cn (by linarith : tk ≤ tk + τ)
    (fun r _ ↦ hderiv_Ufn r (gridPoint L M p))
    (fun r hr ↦ hq₀ ⟨⟨htk0.trans hr.1, hr.2.trans htk1_leT⟩, hgp_mem⟩)
  rw [add_sub_cancel_left] at hd_sub
  rw [abs_div, abs_of_pos hτ]; exact (div_le_iff₀ hτ).mpr hd_sub

/-- **Global $O(\tau^2 + h^2)$ error estimate for `sESAV2` (Theorem 3.6, convex open-domain
version)**: given fixed $0 < T$, $0 < L$, $0 < \varepsilon$, convex open $U \subseteq \mathbb{R}$
with $[-\beta, \beta] \subseteq U$, $f \in C^2(U)$ with $F' = -f$ on $U$,
$f(\beta) \le 0 \le f(-\beta)$, $\kappa \ge \|f'\|_{C[-\beta, \beta]}$, smooth $L$-periodic initial
datum $u_{\mathrm{init}} \in C^4$ with $|u_{\mathrm{init}}| \le \beta$, and $C^4$ classical
Allen–Cahn solution $u_e$ taking values in $U$ on $[0, T]$, there exist constants $\tau_0 > 0$,
$h_0 > 0$, and $C > 0$ (independent of $\tau$, $h$, and $M$) such that whenever
$0 < \tau \le \tau_0$, $\mathrm{meshStep}(L, M) \le h_0$, and
$\tau \le \mathrm{sESAV2TimeStepBound}(L, \varepsilon, \beta, \kappa, M, F, u_{\mathrm{init}})$,
every `sESAV2` rollout $(u^n, s^n, \widehat{u}^{n+1/2}, \widehat{s}^{n+1/2})$ satisfies
$$\|u^n - I_h u_e(t_n)\| + \|\nabla_h (u^n - I_h u_e(t_n))\| + |s^n - E_1(u_e(t_n))|
  \le C (\tau^2 + h^2), \qquad 0 \le n \le \lfloor T / \tau \rfloor.$$ -/
theorem sESAV2_error_estimate_on_open
    {L T ε β κ : ℝ} {U : Set ℝ} {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {uExact : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε)
    (hU_conv : Convex ℝ U) (hU_open : IsOpen U) (hU_sub : Set.Icc (-β) β ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) (hFf : ∀ x ∈ U, HasDerivAt F (-f x) x)
    (hmbp : SatisfiesMBPCondition β f) (hκ : derivSupNorm β f ≤ κ)
    (huInit_c4 : ContDiff ℝ 4 uInit) (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hsol : IsClassicalAllenCahnSolution L T ε f uInit uExact)
    (hu_reg : ContDiff ℝ 4 (Function.uncurry uExact))
    (hu_mem : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, uExact t p ∈ U) :
    ∃ τ₀ > 0, ∃ h₀ > 0, ∃ C > 0, ∀ (M : ℕ) [NeZero M], ∀ τ : ℝ,
      0 < τ → τ ≤ τ₀ → meshStep L M ≤ h₀ →
        τ ≤ sESAV2TimeStepBound L ε β κ M F uInit →
          ∀ u : ℕ → ZMod M × ZMod M → ℝ, ∀ s : ℕ → ℝ,
            ∀ uHat : ℕ → ZMod M × ZMod M → ℝ, ∀ sHat : ℕ → ℝ,
              IsSESAV2Rollout L ε κ τ M F f (gridRestrict L M uInit) u s uHat sHat →
                ∀ n : ℕ, n ≤ Nat.floor (T / τ) →
                  let tn := (n : ℝ) * τ
                  let se := allenCahnPotentialEnergy L F (uExact tn)
                  let eu := u n - gridRestrict L M (uExact tn)
                  discreteL2Norm L M eu + discreteVecL2Norm L M (discreteGrad L M eu) +
                    |s n - se| ≤ C * (τ ^ 2 + (meshStep L M) ^ 2) := by
  have hκ0 : 0 ≤ κ := (derivSupNorm_nonneg β f).trans hκ
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hper_init : IsPeriodic2D L uInit := by
    simpa only [funext hsol.init] using hsol.periodic 0 h0_mem
  have hF_c2_U := contDiffAt_two_F_of_contDiffOn_one_f hU_open (hf.of_le (by norm_num)) hFf
  have hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x := fun x hx ↦ hF_c2_U x (hU_sub hx)
  have hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x :=
    fun x hx ↦ (hf.of_le (by norm_num)).contDiffAt (hU_open.mem_nhds (hU_sub hx))
  have hf_cont : ContinuousOn f (Set.Icc (-β) β) :=
    fun x hx ↦ (hf_reg x hx).continuousAt.continuousWithinAt
  obtain ⟨τ_pred, hτ_pred_pos, Chat, hChat_pos, Ce1, hCe1_pos, hpred_bound⟩ :=
    sESAV2_predictor_error_bound_on_open (ε := ε) (κ := κ) hL hT hU_conv hU_open hU_sub hf hFf
      hmbp hκ0 huInit_c4 hInit_bound hsol hu_reg hu_mem
  obtain ⟨Ce2, _, htrunc2⟩ :=
    exists_secondOrderStep_truncation_bound_on_open (κ := κ) hL hT hU_open hf hFf hsol hu_reg
      hu_mem
  obtain ⟨B_ut, hB_ut_nn, hduRef_bound⟩ := exists_exact_timeDiff_l2_bound hL hT hu_reg
  let Ce : ℝ := max Ce1 Ce2
  have hFu_c2 : ContDiff ℝ 2 (fun p ↦ F (uInit p)) :=
    contDiff_comp_of_contDiffAt_Icc (huInit_c4.of_le (by norm_cast)) hInit_bound hF_reg
  obtain ⟨C_F0, _, hC_F0⟩ :=
    exists_periodic_trapezoidal_bound hL hFu_c2 (fun x y ↦ hper_init.comp F x y)
  let gLower := sESAV2WeightLowerBound L T ε β κ F f uInit
  let gUpper := savWeightUpperBound L ε β F uInit
  let Cg := savNonlinearLipschitzConst L β F f (allenCahnEnergy L ε F uInit + 1) gUpper
  let Mf := supNormIcc β f
  let uDiffBound := L * B_ut
  let uMidRefBound := L * (2 * max 0 β)
  let uStabBound := L * (2 * max 0 β)
  let cHat := 12 * Cg ^ 2 + 12 * (κ * Cg * uMidRefBound) ^ 2 + 12 * (gUpper * κ) ^ 2 +
    Cg * uDiffBound + κ * Cg * uMidRefBound * uDiffBound + κ * gUpper * uDiffBound
  let C1 := cHat * Chat + (18 * (gUpper * κ) ^ 2 + κ * gUpper * uDiffBound + 3)
  let C2 := 2 * Cg * uDiffBound + 2 * κ * Cg * uMidRefBound * uDiffBound +
    3 * (gUpper * (L * Mf + κ * uStabBound)) ^ 2 + 2 * κ * gUpper * uDiffBound + 1
  let cMax := max (max C1 C2) 1
  have hcMax_pos : 0 < cMax := by dsimp only [cMax]; positivity
  let h₀ := initMeshThreshold L ε F uInit
  have hh₀_pos : 0 < h₀ :=
    initMeshThreshold_pos_of_contDiffAt_Icc hL huInit_c4 hper_init hInit_bound hF_reg
  let τ₀ := min (min 1 τ_pred) (1 / (2 * cMax))
  have hτ₀_pos : 0 < τ₀ := lt_min (lt_min zero_lt_one hτ_pred_pos) (by positivity)
  have hgL_pos : 0 < gLower := sESAV2WeightLowerBound_pos L T ε β κ F f uInit
  have hgU_pos : 0 < gUpper := savWeightUpperBound_pos L ε β F uInit
  have hCg_pos : 0 < Cg := savNonlinearLipschitzConst_pos _ _ _ _ _ _
  let Rconst := Real.sqrt
    (Real.exp (4 * cMax * T) * (C_F0 ^ 2 + 2 * T * (cHat * Chat + 7) * Ce ^ 2) + 1)
  have hR_pos : 0 < Rconst := Real.sqrt_pos.mpr
    (by dsimp only [Rconst, cHat, uDiffBound, uMidRefBound]; positivity)
  let C := (1 / min 1 ε) * Real.sqrt 3 * Rconst
  refine ⟨τ₀, hτ₀_pos, h₀, hh₀_pos, C, by positivity,
    fun M _ τ hτ hτ_le hM_le hdt u s uHat sHat hroll n hn ↦ ?_⟩
  have hτ1 : τ ≤ 1 := (hτ_le.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hτ_pr : τ ≤ τ_pred := (hτ_le.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hτ_small : τ ≤ 1 / (2 * cMax) := hτ_le.trans (min_le_right _ _)
  have hroll' : IsSESAV2Rollout L ε κ τ M F f (u 0) u s uHat sHat := by
    simpa only [hroll.initU] using hroll
  refine sESAV2_abstract_error_estimate (gLower := gLower) (gUpper := gUpper) (Cg := Cg)
    (Mf := Mf) (uDiffBound := uDiffBound) (uMidRefBound := uMidRefBound)
    (uStabBound := uStabBound) (Chat := Chat) (Ce := Ce) (C0 := C_F0)
    (δh := (meshStep L M) ^ 2) (uRef := fun t ↦ gridRestrict L M (uExact t))
    (sRef := fun t ↦ allenCahnPotentialEnergy L F (uExact t))
    hT hε hκ0 hτ hτ1 hgL_pos.le hgU_pos.le hCg_pos.le
    (mul_nonneg hL.le hB_ut_nn)
    (by dsimp only [uMidRefBound]; positivity) hChat_pos.le (sq_nonneg (meshStep L M))
    hτ_small ?_ ?_ (fun k hk ↦ ?_) hroll' hn
  · rw [hroll.initU, show uExact 0 = uInit from funext hsol.init]
  · rw [hroll.initS, show uExact 0 = uInit from funext hsol.init,
      discretePotentialEnergy_def, allenCahnPotentialEnergy_def, boxIntegral_def,
      gridRestrict_comp L M F uInit]
    exact hC_F0 M
  · let tk := (k : ℝ) * τ; let tHalf := tk + τ / 2; let tk1 := ((k + 1 : ℕ) : ℝ) * τ
    have htk1_eq : tk1 = tk + τ := by dsimp only [tk, tk1]; push_cast; ring
    have htk1_leT : tk + τ ≤ T := by
      rw [← htk1_eq]
      exact (le_div_iff₀ hτ).mp
        ((Nat.cast_le.mpr hk).trans (Nat.floor_le (div_nonneg hT.le hτ.le)))
    have htHalf_leT : tk + τ / 2 ≤ T := by linarith
    have htk_mem : tk ∈ Set.Icc 0 T := ⟨by positivity, by linarith⟩
    have htHalf_mem : tHalf ∈ Set.Icc 0 T :=
      ⟨by dsimp only [tHalf]; positivity, htHalf_leT⟩
    have htk1_mem : tk1 ∈ Set.Icc 0 T :=
      ⟨by linarith [htk1_eq, htk_mem.1], by linarith [htk1_eq, htk1_leT]⟩
    have hu_k : ‖u k‖ ≤ β := norm_le_of_isSESAV2Rollout hL hτ huInit_c4 hper_init hF_reg hmbp
      hf_reg hκ hInit_bound hM_le hdt hroll k
    have hu_k1 : ‖u (k + 1)‖ ≤ β := norm_le_of_isSESAV2Rollout hL hτ huInit_c4 hper_init hF_reg
      hmbp hf_reg hκ hInit_bound hM_le hdt hroll (k + 1)
    have huHat_k : ‖uHat k‖ ≤ β := norm_uHat_le_of_isSESAV2Rollout hL hτ huInit_c4 hper_init
      hF_reg hmbp hf_reg hκ hInit_bound hM_le hdt hroll k
    have hg_lo : gLower ≤ savWeight L M F (uHat k) (sHat k) :=
      (sESAV2WeightLowerBound_le_savWeight hL hT hε hτ hτ1 huInit_c4 hper_init hF_reg hmbp hf_reg
        hκ hInit_bound hM_le hdt hroll hk.le).2
    have hg_hi : savWeight L M F (uHat k) (sHat k) ≤ gUpper :=
      (savWeight_hat_le_savWeightUpperBound_of_isSESAV2Rollout hL hτ huInit_c4 hper_init hF_reg
        hmbp hf_reg hκ hInit_bound hM_le hdt hroll k).2
    have hfHat_l2 : discreteL2Norm L M (fun p ↦ f (uHat k p)) ≤ L * Mf :=
      (discreteL2Norm_le_mul_norm hL.le _).trans (mul_le_mul_of_nonneg_left
        (norm_grid_le_iff.mpr fun p ↦ abs_le_supNormIcc hf_cont
          (abs_le.mp ((abs_apply_le_norm (uHat k) p).trans huHat_k))) hL.le)
    have hmidStab_l2 : discreteL2Norm L M (discreteMidpoint (u (k + 1)) (u k) - uHat k) ≤
        uStabBound :=
      discreteL2Norm_midpoint_sub_le hL.le hu_k1 hu_k huHat_k
    have hu_e_mbp : ∀ t ∈ Set.Icc 0 T, ‖gridRestrict L M (uExact t)‖ ≤ β := fun t ht ↦
      norm_gridRestrict_le fun p ↦ continuous_allenCahn_mbp_on_interval hL hU_conv hU_open hU_sub
        (hf.of_le (by norm_num)) hmbp hsol hu_mem hInit_bound t ht (gridPoint L M p)
    have hmidRef_l2 : discreteL2Norm L M
        (discreteMidpoint (gridRestrict L M (uExact tk1)) (gridRestrict L M (uExact tk)) -
          gridRestrict L M (uExact tHalf)) ≤ uMidRefBound :=
      discreteL2Norm_midpoint_sub_le hL.le (hu_e_mbp tk1 htk1_mem) (hu_e_mbp tk htk_mem)
        (hu_e_mbp tHalf htHalf_mem)
    have hduRef_l2 : discreteL2Norm L M
        (discreteTimeDiff τ (gridRestrict L M (uExact tk1)) (gridRestrict L M (uExact tk))) ≤
        uDiffBound := hduRef_bound M tk tk1 τ htk_mem.1 hτ htk1_eq htk1_leT
    have hLip := sESAV2_hat_nonlinear_lipschitz_on_open hL hκ0 hτ hU_conv hU_open hU_sub
      (hf.of_le (by norm_num)) hFf hmbp huInit_c4 hInit_bound hsol hu_mem hM_le hroll
      htHalf_leT huHat_k
    have hpred_raw := hpred_bound M τ hτ hτ_pr hM_le u s uHat sHat hroll k htHalf_leT hu_k
    have hCe1_le : Ce1 ^ 2 ≤ Ce ^ 2 :=
      pow_le_pow_left₀ hCe1_pos.le (le_max_left Ce1 Ce2) 2
    have hpred_err : (discreteL2Norm L M (uHat k - gridRestrict L M (uExact tHalf))) ^ 2 +
        (sHat k - allenCahnPotentialEnergy L F (uExact tHalf)) ^ 2 ≤
        Chat * ((discreteL2Norm L M (u k - gridRestrict L M (uExact tk))) ^ 2 +
          (s k - allenCahnPotentialEnergy L F (uExact tk)) ^ 2) +
        Chat * Ce ^ 2 * (τ ^ 2 + τ * (meshStep L M) ^ 2) ^ 2 :=
      hpred_raw.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCe1_le hChat_pos.le) (sq_nonneg _)))
    obtain ⟨hrU2_raw, hrS2_raw⟩ := htrunc2 M tk τ htk_mem.1 hτ htk1_leT
    have hCe2_mul : Ce2 * (τ ^ 2 + (meshStep L M) ^ 2) ≤ Ce * (τ ^ 2 + (meshStep L M) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_right Ce1 Ce2) (by positivity)
    refine ⟨hg_lo, hg_hi, hfHat_l2, hmidStab_l2, hduRef_l2, hmidRef_l2, hLip.1, hLip.2,
      hpred_err, secondOrderStepTruncU L ε κ M F f uExact tk τ,
      secondOrderStepTruncS L κ M F f uExact tk τ,
      hrU2_raw.trans hCe2_mul, hrS2_raw.trans hCe2_mul, ?_, ?_⟩
    · have hex := secondOrderStep_exact_eqU L ε κ M F f uExact tk τ
      rw [← htk1_eq] at hex; ext p
      simpa only [tHalf, discreteTimeDiff_apply, discreteMidpoint_apply, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, gridRestrict_apply, smul_eq_mul] using congrFun hex p
    · have hex := secondOrderStep_exact_eqS L κ M F f uExact tk τ
      rw [← htk1_eq] at hex; exact hex

/-- **Global $O(\tau^2 + h^2)$ error estimate for `sESAV2` (Theorem 3.6)** for globally $C^2$
reactions $f$ with $F' = -f$ on $\mathbb{R}$. -/
theorem sESAV2_error_estimate
    {L T ε β κ : ℝ} {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {uExact : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε)
    (hf : ContDiff ℝ 2 f) (hFf : ∀ x : ℝ, HasDerivAt F (-f x) x)
    (hmbp : SatisfiesMBPCondition β f) (hκ : derivSupNorm β f ≤ κ)
    (huInit_c4 : ContDiff ℝ 4 uInit) (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hsol : IsClassicalAllenCahnSolution L T ε f uInit uExact)
    (hu_reg : ContDiff ℝ 4 (Function.uncurry uExact)) :
    ∃ τ₀ > 0, ∃ h₀ > 0, ∃ C > 0, ∀ (M : ℕ) [NeZero M], ∀ τ : ℝ,
      0 < τ → τ ≤ τ₀ → meshStep L M ≤ h₀ →
        τ ≤ sESAV2TimeStepBound L ε β κ M F uInit →
          ∀ u : ℕ → ZMod M × ZMod M → ℝ, ∀ s : ℕ → ℝ,
            ∀ uHat : ℕ → ZMod M × ZMod M → ℝ, ∀ sHat : ℕ → ℝ,
              IsSESAV2Rollout L ε κ τ M F f (gridRestrict L M uInit) u s uHat sHat →
                ∀ n : ℕ, n ≤ Nat.floor (T / τ) →
                  let tn := (n : ℝ) * τ
                  let se := allenCahnPotentialEnergy L F (uExact tn)
                  let eu := u n - gridRestrict L M (uExact tn)
                  discreteL2Norm L M eu + discreteVecL2Norm L M (discreteGrad L M eu) +
                    |s n - se| ≤ C * (τ ^ 2 + (meshStep L M) ^ 2) :=
  sESAV2_error_estimate_on_open hL hT hε convex_univ isOpen_univ (Set.subset_univ _)
    hf.contDiffOn (fun x _ ↦ hFf x) hmbp hκ huInit_c4 hInit_bound hsol hu_reg
    (fun _ _ _ ↦ trivial)

end TheoremSix

/-! ### 2. Non-Degenerate Intended-Domain Joint Witnesses -/

section JointWitnesses

/-- **Non-degenerate spatially non-constant 2D periodic joint witness for `sESAV2_error_estimate`**:
on the exact spatially non-constant 2D periodic solution `decayingMode2D 1 1` ($L = 1$, $T = 1$,
$\varepsilon = 1$, $\beta = 1$, $\kappa = 2$, $f \equiv 0$, $F \equiv 0$), the hypotheses of
`sESAV2_error_estimate` are jointly satisfied and yield explicit $\tau_0 > 0$, $h_0 > 0$, $C > 0$,
a mesh `M ≥ 4` with spatially non-constant nodal initial values, and an admissible CFL-compliant
$\tau > 0$ along `sESAV2Seq` / `sESAV2HatSeq`. -/
theorem exists_decayingMode_sESAV2_error_witness :
    let uInit : ℝ × ℝ → ℝ := decayingMode2D 1 1 0
    let uExact : ℝ → ℝ × ℝ → ℝ := decayingMode2D 1 1
    uInit (0, 0) ≠ uInit (1 / 2, 0) ∧
    ∃ τ₀ > 0, ∃ h₀ > 0, ∃ C > 0, ∃ (M : ℕ) (_ : NeZero M), ∃ τ : ℝ,
      4 ≤ M ∧ 0 < τ ∧ τ ≤ τ₀ ∧ meshStep 1 M ≤ h₀ ∧
      τ ≤ sESAV2TimeStepBound 1 1 1 2 M (fun _ ↦ 0) uInit ∧
      (∃ p q : ZMod M × ZMod M, gridRestrict 1 M uInit p ≠ gridRestrict 1 M uInit q) ∧
      let u : ℕ → ZMod M × ZMod M → ℝ :=
        fun n ↦ (sESAV2Seq 1 1 2 τ M (fun _ ↦ 0) (fun _ ↦ 0) (gridRestrict 1 M uInit) n).1
      let s : ℕ → ℝ :=
        fun n ↦ (sESAV2Seq 1 1 2 τ M (fun _ ↦ 0) (fun _ ↦ 0) (gridRestrict 1 M uInit) n).2
      let uHat : ℕ → ZMod M × ZMod M → ℝ :=
        fun n ↦ (sESAV2HatSeq 1 1 2 τ M (fun _ ↦ 0) (fun _ ↦ 0) (gridRestrict 1 M uInit) n).1
      let sHat : ℕ → ℝ :=
        fun n ↦ (sESAV2HatSeq 1 1 2 τ M (fun _ ↦ 0) (fun _ ↦ 0) (gridRestrict 1 M uInit) n).2
      IsSESAV2Rollout 1 1 2 τ M (fun _ ↦ 0) (fun _ ↦ 0) (gridRestrict 1 M uInit)
        u s uHat sHat ∧
      ∀ n : ℕ, n ≤ Nat.floor (1 / τ) →
        discreteL2Norm 1 M (u n - gridRestrict 1 M (uExact ((n : ℝ) * τ))) +
          discreteVecL2Norm 1 M
            (discreteGrad 1 M (u n - gridRestrict 1 M (uExact ((n : ℝ) * τ)))) +
          |s n - allenCahnPotentialEnergy 1 (fun _ ↦ 0) (uExact ((n : ℝ) * τ))| ≤
          C * (τ ^ 2 + (meshStep 1 M) ^ 2) := by
  dsimp only
  have hL : (0 : ℝ) < 1 := zero_lt_one
  let uInit : ℝ × ℝ → ℝ := decayingMode2D 1 1 0
  let uExact : ℝ → ℝ × ℝ → ℝ := decayingMode2D 1 1
  have hsol : IsClassicalAllenCahnSolution 1 1 1 (fun _ ↦ 0) uInit uExact :=
    isClassicalAllenCahnSolution_decayingMode2D hL 1 1
  have hu_reg : ContDiff ℝ 4 (Function.uncurry uExact) := by
    have heq : Function.uncurry uExact = fun q : ℝ × (ℝ × ℝ) ↦
        (1 / 2) * Real.exp (-8 * Real.pi ^ 2 * q.1) *
          Real.cos (2 * Real.pi * q.2.1) * Real.cos (2 * Real.pi * q.2.2) := by
      ext ⟨t, x, y⟩; simp [uExact, decayingMode2D_def]
    rw [heq]; fun_prop
  have huInit_c4 : ContDiff ℝ 4 uInit := hu_reg.comp (contDiff_const.prodMk contDiff_id)
  have hmbp : SatisfiesMBPCondition 1 (fun _ ↦ 0) := by
    rw [satisfiesMBPCondition_def]; exact ⟨le_rfl, le_rfl⟩
  have hκ : derivSupNorm 1 (fun _ ↦ 0) ≤ 2 := by
    rw [derivSupNorm_def]
    have h0 : (fun x : ℝ ↦ |deriv (fun _ : ℝ ↦ (0 : ℝ)) x|) '' Set.Icc (-1 : ℝ) 1 = {0} := by
      ext y; simp only [deriv_const', abs_zero, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, ⟨by norm_num, by norm_num⟩, hy.symm⟩⟩
    rw [h0, csSup_singleton]; norm_num
  have hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ 1 :=
    (decayingMode2D_energy_and_mbp hL zero_le_one).2.2 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨τ₀, hτ₀, h₀, hh₀, C, hC, herr⟩ := sESAV2_error_estimate hL hL hL contDiff_const
    (fun _ ↦ (hasDerivAt_const _ (0 : ℝ)).congr_deriv (by ring))
    hmbp hκ huInit_c4 hInit_bound hsol hu_reg
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / h₀)
  let K : ℕ := max 1 K₀
  let M : ℕ := 4 * K
  let instM : NeZero M := ⟨by omega⟩
  have hM_le : meshStep 1 M ≤ h₀ := by
    rw [meshStep_def]
    have hgt : 1 / h₀ < (M : ℝ) :=
      hK₀.trans_le ((Nat.cast_le.mpr (le_max_right 1 K₀)).trans (Nat.cast_le.mpr (by omega)))
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))).mpr ((div_lt_iff₀' hh₀).mp hgt).le
  have hnonconst : ∃ p q : ZMod M × ZMod M,
      gridRestrict 1 M uInit p ≠ gridRestrict 1 M uInit q := by
    refine ⟨(0, 0), (((2 * K : ℕ) : ZMod M), 0), ?_⟩
    have hp0 : gridRestrict 1 M uInit (0, 0) = 1 / 2 := by
      simp [gridRestrict_apply, uInit, decayingMode2D_def]
    have hval : (((2 * K : ℕ) : ZMod M)).val = 2 * K := ZMod.val_natCast_of_lt (by omega)
    have hcoord : ((2 * K : ℕ) : ℝ) * meshStep 1 M = 1 / 2 := by
      rw [meshStep_def, show (M : ℝ) = 4 * (K : ℝ) by dsimp only [M]; push_cast; ring]
      have hK0_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hK0_ne]; ring
    have hq0 : gridRestrict 1 M uInit (((2 * K : ℕ) : ZMod M), 0) = -1 / 2 := by
      simp only [gridRestrict_apply, gridPoint_def, hval, ZMod.val_zero, Nat.cast_zero, zero_mul,
        hcoord, uInit, decayingMode2D_def, mul_zero, zero_div, Real.exp_zero, Real.cos_zero,
        div_one, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
      ring
    rw [hp0, hq0]; norm_num
  have hdt_pos : 0 < sESAV2TimeStepBound 1 1 1 2 M (fun _ ↦ 0) uInit :=
    sESAV2TimeStepBound_pos (fun _ ↦ 0) uInit hL zero_lt_one (by norm_num)
  let τ : ℝ := min (τ₀ / 2) (sESAV2TimeStepBound 1 1 1 2 M (fun _ ↦ 0) uInit)
  have hτ : 0 < τ := lt_min (half_pos hτ₀) hdt_pos
  have hτ_le : τ ≤ τ₀ := (min_le_left _ _).trans (half_le_self hτ₀.le)
  have hτ_cfl : τ ≤ sESAV2TimeStepBound 1 1 1 2 M (fun _ ↦ 0) uInit := min_le_right _ _
  let u : ℕ → ZMod M × ZMod M → ℝ :=
    fun n ↦ (sESAV2Seq 1 1 2 τ M (fun _ ↦ 0) (fun _ ↦ 0) (gridRestrict 1 M uInit) n).1
  let s : ℕ → ℝ :=
    fun n ↦ (sESAV2Seq 1 1 2 τ M (fun _ ↦ 0) (fun _ ↦ 0) (gridRestrict 1 M uInit) n).2
  let uHat : ℕ → ZMod M × ZMod M → ℝ :=
    fun n ↦ (sESAV2HatSeq 1 1 2 τ M (fun _ ↦ 0) (fun _ ↦ 0) (gridRestrict 1 M uInit) n).1
  let sHat : ℕ → ℝ :=
    fun n ↦ (sESAV2HatSeq 1 1 2 τ M (fun _ ↦ 0) (fun _ ↦ 0) (gridRestrict 1 M uInit) n).2
  have hroll := isSESAV2Rollout_sESAV2Seq (ε := 1) (κ := 2) (fun _ ↦ 0) (fun _ ↦ 0)
    (gridRestrict 1 M uInit) hL (by norm_num) hτ
  exact ⟨(decayingMode2D_energy_and_mbp hL zero_le_one).1, τ₀, hτ₀, h₀, hh₀, C, hC, M, instM, τ,
    by omega, hτ, hτ_le, hM_le, hτ_cfl, hnonconst, hroll,
    fun n hn ↦ herr M τ hτ hτ_le hM_le hτ_cfl u s uHat sHat hroll n hn⟩

/-- **Non-degenerate nonlinear cubic double-well joint witness for `sESAV2_error_estimate`**:
on the exact time-evolving nonlinear trajectory
$u_e(t, x, y) = (1 + 3 e^{-2 t})^{-1/2}$ of the cubic double-well Allen–Cahn equation
($F(u) = \frac{1}{4}(u^2 - 1)^2$, $f(u) = u - u^3$, $\beta = 1$, $\kappa = 2 = \|f'\|_{C[-1, 1]}$,
$L = 1$, $T = 1$, $\varepsilon = 1$, with $u_e(0, 0) = 1 / 2 \neq u_e(1, 0)$ and nonzero nonlinear
reaction $f(u_e(0, 0)) = 3 / 8 \neq 0$), `sESAV2_error_estimate` applies and yields a non-degenerate
grid `M ≥ 4` and CFL-compliant time step $\tau > 0$ with $O(\tau^2 + h^2)$ convergence along
`sESAV2Seq` / `sESAV2HatSeq`. -/
theorem exists_doubleWell_sESAV2_error_witness :
    let F := doubleWellPotential
    let f := doubleWellReaction
    let uInit : ℝ × ℝ → ℝ := fun _ ↦ 1 / 2
    let uExact : ℝ → ℝ × ℝ → ℝ := fun t _ ↦ (Real.sqrt (1 + 3 * Real.exp (-2 * t)))⁻¹
    uExact 0 (0, 0) ≠ uExact 1 (0, 0) ∧ f (uInit (0, 0)) ≠ 0 ∧
    ∃ τ₀ > 0, ∃ h₀ > 0, ∃ C > 0, ∃ (M : ℕ) (_ : NeZero M), ∃ τ : ℝ,
      4 ≤ M ∧ 0 < τ ∧ τ ≤ τ₀ ∧ meshStep 1 M ≤ h₀ ∧
      τ ≤ sESAV2TimeStepBound 1 1 1 2 M F uInit ∧
      let u : ℕ → ZMod M × ZMod M → ℝ :=
        fun n ↦ (sESAV2Seq 1 1 2 τ M F f (gridRestrict 1 M uInit) n).1
      let s : ℕ → ℝ :=
        fun n ↦ (sESAV2Seq 1 1 2 τ M F f (gridRestrict 1 M uInit) n).2
      let uHat : ℕ → ZMod M × ZMod M → ℝ :=
        fun n ↦ (sESAV2HatSeq 1 1 2 τ M F f (gridRestrict 1 M uInit) n).1
      let sHat : ℕ → ℝ :=
        fun n ↦ (sESAV2HatSeq 1 1 2 τ M F f (gridRestrict 1 M uInit) n).2
      IsSESAV2Rollout 1 1 2 τ M F f (gridRestrict 1 M uInit) u s uHat sHat ∧
      ∀ n : ℕ, n ≤ Nat.floor (1 / τ) →
        discreteL2Norm 1 M (u n - gridRestrict 1 M (uExact ((n : ℝ) * τ))) +
          discreteVecL2Norm 1 M
            (discreteGrad 1 M (u n - gridRestrict 1 M (uExact ((n : ℝ) * τ)))) +
          |s n - allenCahnPotentialEnergy 1 F (uExact ((n : ℝ) * τ))| ≤
          C * (τ ^ 2 + (meshStep 1 M) ^ 2) := by
  dsimp only
  have hL : (0 : ℝ) < 1 := zero_lt_one
  let uInit : ℝ × ℝ → ℝ := fun _ ↦ 1 / 2
  let uExact : ℝ → ℝ × ℝ → ℝ := fun t _ ↦ (Real.sqrt (1 + 3 * Real.exp (-2 * t)))⁻¹
  have hw_pos : ∀ t : ℝ, 0 < 1 + 3 * Real.exp (-2 * t) := fun t ↦ by positivity
  have hu_reg : ContDiff ℝ 4 (Function.uncurry uExact) := by
    have hw_c : ContDiff ℝ 4 (fun q : ℝ × (ℝ × ℝ) ↦ 1 + 3 * Real.exp (-2 * q.1)) := by fun_prop
    have hsq_c := ContDiff.sqrt hw_c fun q ↦ (hw_pos q.1).ne'
    exact hsq_c.inv fun q ↦ (Real.sqrt_pos.mpr (hw_pos q.1)).ne'
  have hsol : IsClassicalAllenCahnSolution 1 1 1 doubleWellReaction uInit uExact := by
    refine ⟨hu_reg.of_le (by norm_num), fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ?_, fun t _ p ↦ ?_⟩
    · dsimp only [uExact, uInit]
      rw [mul_zero, Real.exp_zero, show (1 : ℝ) + 3 * 1 = 2 ^ 2 by norm_num,
        Real.sqrt_sq zero_le_two]; norm_num
    · have hlap0 : continuousLaplacian (uExact t) p = 0 := by
        rw [continuousLaplacian_def, partialXX_def, partialYY_def]
        have hpx : (fun x ↦ partialX (uExact t) (x, p.2)) = fun _ ↦ 0 :=
          funext fun x ↦ by rw [partialX_def]; exact deriv_const x _
        have hpy : (fun y ↦ partialY (uExact t) (p.1, y)) = fun _ ↦ 0 :=
          funext fun y ↦ by rw [partialY_def]; exact deriv_const y _
        rw [hpx, hpy, deriv_const, deriv_const, add_zero]
      have hd_exp : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t :=
        ((hasDerivAt_id t).const_mul (-2)).congr_deriv (by ring)
      have hd_w : HasDerivAt (fun s : ℝ ↦ 1 + 3 * Real.exp (-2 * s))
          (-6 * Real.exp (-2 * t)) t :=
        ((hd_exp.exp.const_mul 3).const_add 1).congr_deriv (by ring)
      have hd_sq := HasDerivAt.sqrt hd_w (hw_pos t).ne'
      have hd_inv : HasDerivAt (fun s ↦ uExact s p) _ t :=
        hd_sq.inv (Real.sqrt_pos.mpr (hw_pos t)).ne'
      rw [hd_inv.deriv, hlap0, mul_zero, zero_add]
      dsimp only [uExact]; rw [doubleWellReaction_def]
      have hsq_ne : Real.sqrt (1 + 3 * Real.exp (-2 * t)) ≠ 0 :=
        (Real.sqrt_pos.mpr (hw_pos t)).ne'
      have hw_ne : 1 + 3 * Real.exp (-2 * t) ≠ 0 := (hw_pos t).ne'
      field_simp [hsq_ne, hw_ne]
      rw [Real.sq_sqrt (by positivity)]
      ring
  have hne_time : uExact 0 (0, 0) ≠ uExact 1 (0, 0) := by
    dsimp only [uExact]
    intro heq
    have hexp_lt : Real.exp (-2 * (1 : ℝ)) < Real.exp (-2 * (0 : ℝ)) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hsq_lt : Real.sqrt (1 + 3 * Real.exp (-2 * 1)) <
        Real.sqrt (1 + 3 * Real.exp (-2 * 0)) :=
      Real.sqrt_lt_sqrt (hw_pos 1).le (by linarith)
    exact hsq_lt.ne (inv_inj.mp heq).symm
  have hf_nz : doubleWellReaction (uInit (0, 0)) ≠ 0 := by
    rw [doubleWellReaction_def]; dsimp only [uInit]; norm_num
  obtain ⟨τ₀, hτ₀, h₀, hh₀, C, hC, herr⟩ := sESAV2_error_estimate (uInit := uInit) hL hL hL
    contDiff_doubleWellReaction hasDerivAt_doubleWellPotential
    satisfiesMBPCondition_doubleWellReaction derivSupNorm_doubleWellReaction.le
    contDiff_const (fun _ ↦ by norm_num) hsol hu_reg
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / h₀)
  let M : ℕ := max 4 K₀
  let instM : NeZero M := ⟨by omega⟩
  have hM_le : meshStep 1 M ≤ h₀ := by
    rw [meshStep_def]
    have hgt : 1 / h₀ < (M : ℝ) := hK₀.trans_le (Nat.cast_le.mpr (le_max_right 4 K₀))
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))).mpr ((div_lt_iff₀' hh₀).mp hgt).le
  have hdt_pos : 0 < sESAV2TimeStepBound 1 1 1 2 M doubleWellPotential uInit :=
    sESAV2TimeStepBound_pos doubleWellPotential uInit hL zero_lt_one (by norm_num)
  let τ : ℝ := min (τ₀ / 2) (sESAV2TimeStepBound 1 1 1 2 M doubleWellPotential uInit)
  have hτ : 0 < τ := lt_min (half_pos hτ₀) hdt_pos
  have hτ_le : τ ≤ τ₀ := (min_le_left _ _).trans (half_le_self hτ₀.le)
  have hτ_cfl : τ ≤ sESAV2TimeStepBound 1 1 1 2 M doubleWellPotential uInit := min_le_right _ _
  let u : ℕ → ZMod M × ZMod M → ℝ :=
    fun n ↦ (sESAV2Seq 1 1 2 τ M doubleWellPotential doubleWellReaction
      (gridRestrict 1 M uInit) n).1
  let s : ℕ → ℝ :=
    fun n ↦ (sESAV2Seq 1 1 2 τ M doubleWellPotential doubleWellReaction
      (gridRestrict 1 M uInit) n).2
  let uHat : ℕ → ZMod M × ZMod M → ℝ :=
    fun n ↦ (sESAV2HatSeq 1 1 2 τ M doubleWellPotential doubleWellReaction
      (gridRestrict 1 M uInit) n).1
  let sHat : ℕ → ℝ :=
    fun n ↦ (sESAV2HatSeq 1 1 2 τ M doubleWellPotential doubleWellReaction
      (gridRestrict 1 M uInit) n).2
  have hroll := isSESAV2Rollout_sESAV2Seq (ε := 1) (κ := 2) doubleWellPotential
    doubleWellReaction (gridRestrict 1 M uInit) hL (by norm_num) hτ
  exact ⟨hne_time, hf_nz, τ₀, hτ₀, h₀, hh₀, C, hC, M, instM, τ, le_max_left 4 K₀, hτ, hτ_le,
    hM_le, hτ_cfl, hroll,
    fun n hn ↦ herr M τ hτ hτ_le hM_le hτ_cfl u s uHat sHat hroll n hn⟩

end JointWitnesses

end Papers.arxiv_2203_06829
