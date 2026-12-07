module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Ju, Xiao Li, Zhonghua Qiao,
   "Stabilized Exponential-SAV Schemes Preserving Energy Dissipation Law and Maximum Bound
   Principle for The Allen–Cahn Type Equations", arXiv:2203.06829 (arXiv:2203.06829v1),
   https://arxiv.org/abs/2203.06829, DOI: https://doi.org/10.1007/s10915-022-01921-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06829.SecondOrderScheme

/-!
# Second-Order `sESAV2` Uniform Weight, Discrete $H^2$, and Time-Difference Bounds

Uniform upper and lower bounds on the exponential-SAV weight `savWeight`, single-step and
global discrete $H^2$ / time-difference stability (`sESAV2H2Bound`), and joint intended-domain
non-vacuity witness for the second-order stabilized exponential-SAV (`sESAV2`) scheme on
$\Omega = (0, L)^2$, following Ju–Li–Qiao (`arXiv:2203.06829v1`, Section 3.2).

## Main declarations

* **Uniform bounds on `savWeight` and discrete $H^2$ / time-difference norms**:
  `savWeight_le_savWeightUpperBound_of_isSESAV2Rollout`,
  `savWeight_hat_le_savWeightUpperBound_of_isSESAV2Rollout`,
  `discreteLaplacian_sq_le_of_isSESAV2Step`,
  `discreteTimeDiff_l2_le_of_isSESAV2Step`,
  `sESAV2H2Bound`, `sESAV2H2Bound_def`,
  `sESAV2H2Bound_pos`,
  `sESAV2_h2_and_timeDiff_le`,
  `sESAV2_hat_h2_and_timeDiff_le`,
  `sESAV2WeightLowerBound`, `sESAV2WeightLowerBound_def`,
  `sESAV2WeightLowerBound_pos`,
  `sESAV2WeightLowerBound_le_savWeight`.
* **Joint intended-domain non-vacuity witness**:
  `exists_doubleWell_sESAV2_joint_witness`.

## Source correspondence

* `sESAV_MBP_rev1.tex`:
  * Remark 5 (lines 1441–1444):
    `savWeight_le_savWeightUpperBound_of_isSESAV2Rollout`,
    `savWeight_hat_le_savWeightUpperBound_of_isSESAV2Rollout`.
  * Lemma 5 (lines 1464–1511):
    `discreteLaplacian_sq_le_of_isSESAV2Step`, `discreteTimeDiff_l2_le_of_isSESAV2Step`,
    `sESAV2H2Bound`, `sESAV2_h2_and_timeDiff_le`, `sESAV2_hat_h2_and_timeDiff_le`.
  * Corollary 4 (lines 1513–1535):
    `sESAV2WeightLowerBound`, `sESAV2WeightLowerBound_le_savWeight`.

## Formalization Notes

None (builds on the repaired 2D MBP threshold `sESAV2TimeStepBound` from
`Papers/arxiv_2203_06829/SecondOrderScheme.lean`).
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2203_06829

/-! ### 1. Uniform `savWeight` Bounds and Discrete $H^2$ / Time-Difference Stability -/
section UniformWeightAndH2Bounds

/-- **Uniform upper bound on corrector `savWeight` along an `sESAV2` rollout**: under the
hypotheses of `norm_le_of_isSESAV2Rollout`, every iterate satisfies $0 < g(u^n, s^n) \le G^*$. -/
theorem savWeight_le_savWeightUpperBound_of_isSESAV2Rollout
    {L ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (huInit : ContDiff ℝ 4 uInit) (hper : IsPeriodic2D L uInit)
    (hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hM : meshStep L M ≤ initMeshThreshold L ε F uInit)
    (hdt : τ ≤ sESAV2TimeStepBound L ε β κ M F uInit)
    (hroll : IsSESAV2Rollout L ε κ τ M F f (gridRestrict L M uInit) u s uHat sHat) (n : ℕ) :
    0 < savWeight L M F (u n) (s n) ∧
      savWeight L M F (u n) (s n) ≤ savWeightUpperBound L ε β F uInit := by
  have hF_cont : ContinuousOn F (Set.Icc (-β) β) :=
    fun x hx ↦ (hF_reg x hx).continuousAt.continuousWithinAt
  have happrox := (satisfiesInitMeshApprox_of_meshStep_le hL huInit hper
    (contDiff_comp_of_contDiffAt_Icc (huInit.of_le (by norm_cast)) hInit_bound hF_reg) hM).1
  have hs_le := s_le_discreteAllenCahnEnergy_of_isSESAV2Rollout hτ hroll n
  have hpot_ge : -potentialLowerBound L β F ≤ discretePotentialEnergy L M F (u n) := by
    rw [potentialLowerBound_def]
    exact discretePotentialEnergy_ge_neg hF_cont
      (norm_le_of_isSESAV2Rollout hL hτ huInit hper hF_reg hmbp hf_reg hκ hInit_bound hM hdt
        hroll n)
  refine ⟨savWeight_pos L M F (u n) (s n), ?_⟩
  rw [savWeight_eq_exp_sub, savWeightUpperBound_def]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Uniform upper bound on predictor `savWeight` along an `sESAV2` rollout**: under the
hypotheses of `norm_le_of_isSESAV2Rollout`, every half-step predictor satisfies
$0 < g(\widehat{u}^{n+1/2}, \widehat{s}^{n+1/2}) \le G^*$. -/
theorem savWeight_hat_le_savWeightUpperBound_of_isSESAV2Rollout
    {L ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (huInit : ContDiff ℝ 4 uInit) (hper : IsPeriodic2D L uInit)
    (hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hM : meshStep L M ≤ initMeshThreshold L ε F uInit)
    (hdt : τ ≤ sESAV2TimeStepBound L ε β κ M F uInit)
    (hroll : IsSESAV2Rollout L ε κ τ M F f (gridRestrict L M uInit) u s uHat sHat) (n : ℕ) :
    0 < savWeight L M F (uHat n) (sHat n) ∧
      savWeight L M F (uHat n) (sHat n) ≤ savWeightUpperBound L ε β F uInit := by
  have hκ0 : 0 ≤ κ := (derivSupNorm_nonneg β f).trans hκ
  have hF_cont : ContinuousOn F (Set.Icc (-β) β) :=
    fun x hx ↦ (hF_reg x hx).continuousAt.continuousWithinAt
  have happrox := (satisfiesInitMeshApprox_of_meshStep_le hL huInit hper
    (contDiff_comp_of_contDiffAt_Icc (huInit.of_le (by norm_cast)) hInit_bound hF_reg) hM).1
  have hs_le := sHat_le_discreteAllenCahnEnergy_of_isSESAV2Rollout hκ0 hτ hroll n
  have hpot_ge : -potentialLowerBound L β F ≤ discretePotentialEnergy L M F (uHat n) := by
    rw [potentialLowerBound_def]
    exact discretePotentialEnergy_ge_neg hF_cont
      (norm_uHat_le_of_isSESAV2Rollout hL hτ huInit hper hF_reg hmbp hf_reg hκ hInit_bound hM hdt
        hroll n)
  refine ⟨savWeight_pos L M F (uHat n) (sHat n), ?_⟩
  rw [savWeight_eq_exp_sub, savWeightUpperBound_def]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma discreteLaplacian_midpoint_eq {L : ℝ} {M : ℕ} [NeZero M]
    (uNext uCurr : ZMod M × ZMod M → ℝ) :
    discreteLaplacian L M (discreteMidpoint uNext uCurr) =
      (1 / 2 : ℝ) • discreteLaplacian L M uNext + (1 / 2 : ℝ) • discreteLaplacian L M uCurr := by
  rw [discreteMidpoint_def, discreteLaplacian_smul, discreteLaplacian_add, smul_add]

/-- **Single-step discrete $H^2$ growth inequality for `sESAV2`**: if $0 < L$, $0 < \varepsilon$,
$0 \le \kappa$, $0 < \tau$, $f$ is $C^1$ at every point of $[-\beta, \beta]$,
$\|\widehat{u}^{n+1/2}\|_\infty \le \beta$, and $g(\widehat{u}^{n+1/2}, \widehat{s}^{n+1/2}) \le G$,
then
$$\|\Delta_h u^{n+1}\|^2 \le \|\Delta_h u^n\|^2
  + \left(\kappa G + \frac{(2 L G \|f'\|_{C[-\beta, \beta]})^2}{2 \varepsilon^2}\right)
    \tau \|\Delta_h \widehat{u}^{n+1/2}\|^2.$$ -/
theorem discreteLaplacian_sq_le_of_isSESAV2Step
    {L ε β κ τ G : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uCurr : ZMod M × ZMod M → ℝ} {sCurr : ℝ}
    {uHat : ZMod M × ZMod M → ℝ} {sHat : ℝ}
    {uNext : ZMod M × ZMod M → ℝ} {sNext : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x)
    (huHat : ‖uHat‖ ≤ β) (hG : savWeight L M F uHat sHat ≤ G)
    (hstep : IsSESAV2Step L ε κ τ M F f uCurr sCurr uHat sHat uNext sNext) :
    (discreteL2Norm L M (discreteLaplacian L M uNext)) ^ 2 ≤
      (discreteL2Norm L M (discreteLaplacian L M uCurr)) ^ 2 +
        (κ * G + (2 * L * G * derivSupNorm β f) ^ 2 / (2 * ε ^ 2)) * τ *
          (discreteL2Norm L M (discreteLaplacian L M uHat)) ^ 2 := by
  let gHat := savWeight L M F uHat sHat
  have hgHat : 0 < gHat := savWeight_pos L M F uHat sHat
  have h2ε2_pos : 0 < 2 * ε ^ 2 := by positivity
  let lapNext := discreteLaplacian L M uNext
  let lapCurr := discreteLaplacian L M uCurr
  let lapHat := discreteLaplacian L M uHat
  let lapMid := discreteLaplacian L M (discreteMidpoint uNext uCurr)
  let biharm := discreteLaplacian L M lapMid
  have hlapMid_eq : lapMid = discreteMidpoint lapNext lapCurr := by
    ext p
    simp only [lapMid, lapNext, lapCurr, discreteLaplacian_midpoint_eq,
      discreteMidpoint_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hscaled : uNext - uCurr =
      (ε ^ 2 * τ) • lapMid + (gHat * τ) • (fun p ↦ f (uHat p)) -
        (κ * gHat * τ) • (discreteMidpoint uNext uCurr - uHat) := by
    ext p; have hp := congrFun hstep.eqU p
    simp only [discreteTimeDiff_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      gHat, lapMid] at hp ⊢
    linarith [(div_eq_iff hτ.ne').mp hp]
  have hpair := congrArg (fun v ↦ 2 * discreteInner L M v biharm) hscaled
  have hlhs : 2 * discreteInner L M (uNext - uCurr) biharm =
      (discreteL2Norm L M lapNext) ^ 2 - (discreteL2Norm L M lapCurr) ^ 2 := by
    have hcomm : discreteInner L M (uNext - uCurr) biharm =
        discreteInner L M (lapNext - lapCurr) lapMid := by
      dsimp only [biharm, lapNext, lapCurr]
      rw [discreteInner_discreteLaplacian_comm, discreteLaplacian_sub]
    rw [hcomm, hlapMid_eq, two_mul_discreteInner_sub_midpoint]
  have hrhs : 2 * discreteInner L M
        ((ε ^ 2 * τ) • lapMid + (gHat * τ) • (fun p ↦ f (uHat p)) -
          (κ * gHat * τ) • (discreteMidpoint uNext uCurr - uHat)) biharm =
      -2 * ε ^ 2 * τ * (discreteVecL2Norm L M (discreteGrad L M lapMid)) ^ 2 -
        2 * gHat * τ * discreteVecInner L M (discreteGrad L M (fun p ↦ f (uHat p)))
          (discreteGrad L M lapMid) -
        2 * κ * gHat * τ * (discreteL2Norm L M lapMid) ^ 2 +
        2 * κ * gHat * τ * discreteInner L M lapHat lapMid := by
    have hstab_inner : discreteInner L M (discreteMidpoint uNext uCurr - uHat) biharm =
        (discreteL2Norm L M lapMid) ^ 2 - discreteInner L M lapHat lapMid := by
      dsimp only [biharm, lapHat]
      rw [discreteInner_discreteLaplacian_comm, discreteLaplacian_sub, discreteInner_sub_left,
        discreteInner_self_eq_sq]
    rw [discreteInner_sub_left, discreteInner_add_left, discreteInner_smul_left,
      discreteInner_smul_left, discreteInner_smul_left, hstab_inner]
    dsimp only [biharm]
    rw [discreteInner_discreteLaplacian_self, discreteInner_discreteLaplacian_right]
    ring
  let A_norm := discreteVecL2Norm L M (discreteGrad L M (fun p ↦ f (uHat p)))
  let B_norm := discreteVecL2Norm L M (discreteGrad L M lapMid)
  have hcs_f : -2 * gHat * τ * discreteVecInner L M (discreteGrad L M (fun p ↦ f (uHat p)))
        (discreteGrad L M lapMid) ≤ 2 * gHat * τ * (A_norm * B_norm) := by
    have h2 := mul_le_mul_of_nonneg_left
      ((neg_le_abs _).trans (abs_discreteVecInner_le L M
        (discreteGrad L M (fun p ↦ f (uHat p))) (discreteGrad L M lapMid)))
      (by positivity : 0 ≤ 2 * gHat * τ)
    linarith
  have hyoung_f : 2 * gHat * τ * (A_norm * B_norm) ≤
      (gHat ^ 2 / (2 * ε ^ 2)) * τ * A_norm ^ 2 + 2 * ε ^ 2 * τ * B_norm ^ 2 := by
    have hid : (gHat ^ 2 / (2 * ε ^ 2)) * A_norm ^ 2 + 2 * ε ^ 2 * B_norm ^ 2 -
        2 * gHat * (A_norm * B_norm) = (gHat * A_norm - 2 * ε ^ 2 * B_norm) ^ 2 / (2 * ε ^ 2) := by
      field_simp [h2ε2_pos.ne']; ring
    have hbase : 2 * gHat * (A_norm * B_norm) ≤
        (gHat ^ 2 / (2 * ε ^ 2)) * A_norm ^ 2 + 2 * ε ^ 2 * B_norm ^ 2 := by
      linarith [div_nonneg (sq_nonneg (gHat * A_norm - 2 * ε ^ 2 * B_norm)) h2ε2_pos.le]
    linarith [mul_le_mul_of_nonneg_right hbase hτ.le]
  have hstab_bound : -2 * κ * gHat * τ * (discreteL2Norm L M lapMid) ^ 2 +
      2 * κ * gHat * τ * discreteInner L M lapHat lapMid ≤
      κ * gHat * τ * (discreteL2Norm L M lapHat) ^ 2 := by
    have hcs_l : 2 * discreteInner L M lapHat lapMid ≤
        (discreteL2Norm L M lapHat) ^ 2 + (discreteL2Norm L M lapMid) ^ 2 := by
      have h1 := (le_abs_self _).trans (abs_discreteInner_le L M lapHat lapMid)
      nlinarith [sq_nonneg (discreteL2Norm L M lapHat - discreteL2Norm L M lapMid)]
    have hmul := mul_le_mul_of_nonneg_left hcs_l (by positivity : 0 ≤ κ * gHat * τ)
    linarith [mul_nonneg (by positivity : 0 ≤ κ * gHat * τ) (sq_nonneg (discreteL2Norm L M lapMid))]
  have hcomb : (discreteL2Norm L M lapNext) ^ 2 - (discreteL2Norm L M lapCurr) ^ 2 ≤
      κ * gHat * τ * (discreteL2Norm L M lapHat) ^ 2 +
        (gHat ^ 2 / (2 * ε ^ 2)) * τ * A_norm ^ 2 := by
    rw [hlhs, hrhs] at hpair; dsimp only [B_norm] at hcs_f hyoung_f; linarith
  have hcomp_le : A_norm ≤ derivSupNorm β f * discreteVecL2Norm L M (discreteGrad L M uHat) :=
    discreteVecL2Norm_discreteGrad_comp_le hL (derivSupNorm_nonneg β f)
      (fun p ↦ abs_le.mp ((abs_apply_le_norm uHat p).trans huHat))
      (fun x hx y hy ↦ abs_sub_le_derivSupNorm_mul hf_reg hx hy)
  have hgA : gHat * A_norm ≤ (2 * L * G * derivSupNorm β f) * discreteL2Norm L M lapHat := by
    calc gHat * A_norm
        ≤ G * A_norm := mul_le_mul_of_nonneg_right hG (discreteVecL2Norm_nonneg L M _)
      _ ≤ G * (derivSupNorm β f * (2 * L * discreteL2Norm L M lapHat)) :=
          mul_le_mul_of_nonneg_left (hcomp_le.trans (mul_le_mul_of_nonneg_left
            (discreteVecL2Norm_discreteGrad_le_discreteLaplacian hL uHat)
            (derivSupNorm_nonneg β f))) (hgHat.le.trans hG)
      _ = (2 * L * G * derivSupNorm β f) * discreteL2Norm L M lapHat := by ring
  have hgA_sq : gHat ^ 2 * A_norm ^ 2 ≤
      (2 * L * G * derivSupNorm β f) ^ 2 * (discreteL2Norm L M lapHat) ^ 2 := by
    simpa only [mul_pow] using
      pow_le_pow_left₀ (mul_nonneg hgHat.le (discreteVecL2Norm_nonneg L M _)) hgA 2
  have hrhs_bound : (gHat ^ 2 / (2 * ε ^ 2)) * τ * A_norm ^ 2 ≤
      ((2 * L * G * derivSupNorm β f) ^ 2 / (2 * ε ^ 2)) * τ *
        (discreteL2Norm L M lapHat) ^ 2 := by
    calc (gHat ^ 2 / (2 * ε ^ 2)) * τ * A_norm ^ 2
        = (gHat ^ 2 * A_norm ^ 2) / (2 * ε ^ 2) * τ := by ring
      _ ≤ ((2 * L * G * derivSupNorm β f) ^ 2 * (discreteL2Norm L M lapHat) ^ 2) /
            (2 * ε ^ 2) * τ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hgA_sq h2ε2_pos.le) hτ.le
      _ = ((2 * L * G * derivSupNorm β f) ^ 2 / (2 * ε ^ 2)) * τ *
            (discreteL2Norm L M lapHat) ^ 2 := by ring
  have hkg_le : κ * gHat * τ * (discreteL2Norm L M lapHat) ^ 2 ≤
      κ * G * τ * (discreteL2Norm L M lapHat) ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hκ) hτ.le) (sq_nonneg _)
  linarith

/-- **Single-step discrete $L^2$ time-difference bound for `sESAV2`**:
$$\|\delta_t u^{n+1}\| \le \frac{\varepsilon^2}{2} (\|\Delta_h u^{n+1}\| + \|\Delta_h u^n\|)
  + G L \|f\|_{C[-\beta, \beta]} + 2 \kappa G L \beta.$$ -/
theorem discreteTimeDiff_l2_le_of_isSESAV2Step
    {L ε β κ τ G : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uCurr : ZMod M × ZMod M → ℝ} {sCurr : ℝ}
    {uHat : ZMod M × ZMod M → ℝ} {sHat : ℝ}
    {uNext : ZMod M × ZMod M → ℝ} {sNext : ℝ}
    (hL : 0 ≤ L) (hκ : 0 ≤ κ) (hf_cont : ContinuousOn f (Set.Icc (-β) β))
    (huCurr : ‖uCurr‖ ≤ β) (huHat : ‖uHat‖ ≤ β) (huNext : ‖uNext‖ ≤ β)
    (hG : savWeight L M F uHat sHat ≤ G)
    (hstep : IsSESAV2Step L ε κ τ M F f uCurr sCurr uHat sHat uNext sNext) :
    discreteL2Norm L M (discreteTimeDiff τ uNext uCurr) ≤
      (ε ^ 2 / 2) * (discreteL2Norm L M (discreteLaplacian L M uNext) +
        discreteL2Norm L M (discreteLaplacian L M uCurr)) +
      G * L * (supNormIcc β f + 2 * κ * β) := by
  let gHat := savWeight L M F uHat sHat
  have hgHat : 0 < gHat := savWeight_pos L M F uHat sHat
  have hG_nn : 0 ≤ G := hgHat.le.trans hG
  have hlap_mid : discreteL2Norm L M (discreteLaplacian L M (discreteMidpoint uNext uCurr)) ≤
      (1 / 2 : ℝ) * (discreteL2Norm L M (discreteLaplacian L M uNext) +
        discreteL2Norm L M (discreteLaplacian L M uCurr)) := by
    rw [discreteLaplacian_midpoint_eq]
    refine (discreteL2Norm_add_le L M _ _).trans ?_
    rw [discreteL2Norm_smul, discreteL2Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring_nf; exact le_rfl
  have hf_l2 : discreteL2Norm L M (fun p ↦ f (uHat p)) ≤ L * supNormIcc β f :=
    (discreteL2Norm_le_mul_norm hL _).trans (mul_le_mul_of_nonneg_left
      (norm_grid_le_iff.mpr fun p ↦ abs_le_supNormIcc hf_cont
        (abs_le.mp ((abs_apply_le_norm uHat p).trans huHat))) hL)
  have hmid_diff : ‖discreteMidpoint uNext uCurr - uHat‖ ≤ 2 * β :=
    norm_grid_le_iff.mpr fun p ↦ by
      rw [Pi.sub_apply, discreteMidpoint_apply]
      have h1 := (abs_apply_le_norm uNext p).trans huNext
      have h2 := (abs_apply_le_norm uCurr p).trans huCurr
      have h3 := (abs_apply_le_norm uHat p).trans huHat
      rw [abs_le] at h1 h2 h3 ⊢
      constructor <;> linarith
  have hstab_l2 : discreteL2Norm L M (discreteMidpoint uNext uCurr - uHat) ≤ L * (2 * β) :=
    (discreteL2Norm_le_mul_norm hL _).trans (mul_le_mul_of_nonneg_left hmid_diff hL)
  rw [hstep.eqU]
  refine (discreteL2Norm_sub_le L M _ _).trans ?_
  refine (add_le_add (discreteL2Norm_add_le L M _ _) le_rfl).trans ?_
  rw [discreteL2Norm_smul, discreteL2Norm_smul, discreteL2Norm_smul, abs_of_nonneg (sq_nonneg ε),
    abs_of_pos hgHat, abs_of_nonneg (mul_nonneg hκ hgHat.le)]
  have hterm1 : ε ^ 2 * discreteL2Norm L M (discreteLaplacian L M (discreteMidpoint uNext uCurr)) ≤
      (ε ^ 2 / 2) * (discreteL2Norm L M (discreteLaplacian L M uNext) +
        discreteL2Norm L M (discreteLaplacian L M uCurr)) :=
    (mul_le_mul_of_nonneg_left hlap_mid (sq_nonneg ε)).trans_eq (by ring)
  have hterm2 : gHat * discreteL2Norm L M (fun p ↦ f (uHat p)) ≤ G * L * supNormIcc β f :=
    (mul_le_mul hG hf_l2 (discreteL2Norm_nonneg L M _) hG_nn).trans_eq (by ring)
  have hterm3 : κ * gHat * discreteL2Norm L M (discreteMidpoint uNext uCurr - uHat) ≤
      G * L * (2 * κ * β) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hG hκ) hstab_l2 (discreteL2Norm_nonneg L M _)
      (mul_nonneg hκ hG_nn)).trans_eq (by ring)
  linarith

private noncomputable def sESAV2LapFactor (L ε β κ : ℝ) (F f : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) :
    ℝ × ℝ :=
  let G := savWeightUpperBound L ε β F uInit
  let r1 := κ * G + (2 * L * G * derivSupNorm β f) ^ 2 / (2 * ε ^ 2)
  (r1, 1 + r1 / 2)

private noncomputable def sESAV2LapBound (L T ε β κ : ℝ) (F f : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) : ℝ :=
  let fb := sESAV2LapFactor L ε β κ F f uInit
  Real.sqrt fb.2 * Real.exp (fb.1 * fb.2 * T / 2) *
    (continuousL2Norm L (continuousLaplacian uInit) + 1)

private lemma sESAV2LapBound_nonneg (L T ε β κ : ℝ) (F f : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) :
    0 ≤ sESAV2LapBound L T ε β κ F f uInit := by
  dsimp only [sESAV2LapBound, sESAV2LapFactor]
  exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    (add_nonneg (continuousL2Norm_nonneg L _) zero_le_one)

/-- Explicit positive constant bounding `τ⁻¹ ‖u^{n+1} - u^n‖ + ‖Δ_h u^{n+1}‖` and
`τ⁻¹ ‖uHat^n - u^n‖ + ‖Δ_h uHat^n‖` on `0 ≤ n ≤ ⌊T / τ⌋` when `τ ≤ 1`, depending only on
`L`, `T`, `ε`, `β`, `κ`, `C_*`, `‖f‖_{C^1[-β, β]}`, `E(u_init)`, and `‖Δ u_init‖_{L²(Ω)}`. -/
@[expose]
noncomputable def sESAV2H2Bound (L T ε β κ : ℝ) (F f : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) : ℝ :=
  let G := savWeightUpperBound L ε β F uInit
  let r1 := κ * G + (2 * L * G * derivSupNorm β f) ^ 2 / (2 * ε ^ 2)
  let b1 := 1 + r1 / 2
  let rate := r1 * b1
  let lapBound := Real.sqrt b1 * Real.exp (rate * T / 2) *
    (continuousL2Norm L (continuousLaplacian uInit) + 1)
  (1 + 2 * ε ^ 2) * lapBound + G * |L| * (2 * supNormIcc β f + 2 * κ * max 0 β)

/-- Definitional unfolding of `sESAV2H2Bound`. -/
theorem sESAV2H2Bound_def (L T ε β κ : ℝ) (F f : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) :
    sESAV2H2Bound L T ε β κ F f uInit =
      let G := savWeightUpperBound L ε β F uInit
      let r1 := κ * G + (2 * L * G * derivSupNorm β f) ^ 2 / (2 * ε ^ 2)
      let b1 := 1 + r1 / 2
      let rate := r1 * b1
      let lapBound := Real.sqrt b1 * Real.exp (rate * T / 2) *
        (continuousL2Norm L (continuousLaplacian uInit) + 1)
      (1 + 2 * ε ^ 2) * lapBound + G * |L| * (2 * supNormIcc β f + 2 * κ * max 0 β) := rfl

private lemma sESAV2H2Bound_eq_lap (L T ε β κ : ℝ) (F f : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) :
    sESAV2H2Bound L T ε β κ F f uInit =
      (1 + 2 * ε ^ 2) * sESAV2LapBound L T ε β κ F f uInit +
        savWeightUpperBound L ε β F uInit * |L| * (2 * supNormIcc β f + 2 * κ * max 0 β) := rfl

/-- Strict positivity $0 < \mathrm{sESAV2H2Bound}$ whenever $0 \le \kappa$. -/
theorem sESAV2H2Bound_pos {κ : ℝ} (hκ : 0 ≤ κ) (L T ε β : ℝ) (F f : ℝ → ℝ)
    (uInit : ℝ × ℝ → ℝ) : 0 < sESAV2H2Bound L T ε β κ F f uInit := by
  rw [sESAV2H2Bound_eq_lap]
  have hG : 0 < savWeightUpperBound L ε β F uInit := savWeightUpperBound_pos L ε β F uInit
  have hr1 : 0 ≤ (sESAV2LapFactor L ε β κ F f uInit).1 :=
    add_nonneg (mul_nonneg hκ hG.le) (div_nonneg (sq_nonneg _) (by positivity))
  have hb1 : 0 < Real.sqrt (sESAV2LapFactor L ε β κ F f uInit).2 := by
    refine Real.sqrt_pos.mpr ?_
    dsimp only [sESAV2LapFactor] at hr1 ⊢
    linarith
  have hlap : 0 < sESAV2LapBound L T ε β κ F f uInit := by
    dsimp only [sESAV2LapBound]
    exact mul_pos (mul_pos hb1 (Real.exp_pos _))
      (add_pos_of_nonneg_of_pos (continuousL2Norm_nonneg L _) zero_lt_one)
  have hterm2 : 0 ≤ savWeightUpperBound L ε β F uInit * |L| *
      (2 * supNormIcc β f + 2 * κ * max 0 β) :=
    mul_nonneg (mul_nonneg hG.le (abs_nonneg L))
      (add_nonneg (mul_nonneg zero_le_two (supNormIcc_nonneg β f))
        (mul_nonneg (mul_nonneg zero_le_two hκ) (le_max_left 0 β)))
  positivity

private lemma sESAV2_laplacian_growth_rec
    {L T ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (huInit : ContDiff ℝ 4 uInit) (hper : IsPeriodic2D L uInit)
    (hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hM : meshStep L M ≤ initMeshThreshold L ε F uInit)
    (hdt : τ ≤ sESAV2TimeStepBound L ε β κ M F uInit)
    (hroll : IsSESAV2Rollout L ε κ τ M F f (gridRestrict L M uInit) u s uHat sHat) :
    (∀ k : ℕ, k ≤ Nat.floor (T / τ) →
        discreteL2Norm L M (discreteLaplacian L M (uHat k)) ≤
          sESAV2LapBound L T ε β κ F f uInit) ∧
    (∀ k : ℕ, k ≤ Nat.floor (T / τ) →
        discreteL2Norm L M (discreteLaplacian L M (u k)) ≤
          sESAV2LapBound L T ε β κ F f uInit) := by
  have hκ0 : 0 ≤ κ := (derivSupNorm_nonneg β f).trans hκ
  let r1 := (sESAV2LapFactor L ε β κ F f uInit).1
  let b1 := (sESAV2LapFactor L ε β κ F f uInit).2
  let rate := r1 * b1
  have hr1_nn : 0 ≤ r1 := add_nonneg (mul_nonneg hκ0 (savWeightUpperBound_pos L ε β F uInit).le)
    (div_nonneg (sq_nonneg _) (by positivity))
  have hb1_ge1 : 1 ≤ b1 := by
    have hb_eq : b1 = 1 + r1 / 2 := rfl
    linarith
  have hb1_nn : 0 ≤ b1 := by linarith
  have hrate_nn : 0 ≤ rate := mul_nonneg hr1_nn hb1_nn
  have hhat_sq : ∀ k : ℕ, (discreteL2Norm L M (discreteLaplacian L M (uHat k))) ^ 2 ≤
      b1 * (discreteL2Norm L M (discreteLaplacian L M (u k))) ^ 2 := fun k ↦ by
    have hu_k := norm_le_of_isSESAV2Rollout hL hτ huInit hper hF_reg hmbp hf_reg hκ hInit_bound
      hM hdt hroll k
    have hg_k := (savWeight_le_savWeightUpperBound_of_isSESAV2Rollout hL hτ huInit hper hF_reg hmbp
      hf_reg hκ hInit_bound hM hdt hroll k).2
    have hsq := discreteLaplacian_sq_le_of_isSESAV1Step hL hε hκ0 (half_pos hτ) hf_reg hu_k hg_k
      (hroll.step k).predictor
    have hcoeff : 1 + r1 * (τ / 2) ≤ b1 := by
      have hb_eq : b1 = 1 + r1 / 2 := rfl
      have hle : r1 * (τ / 2) ≤ r1 / 2 := by nlinarith
      linarith
    exact hsq.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))
  have hhat_step : ∀ k : ℕ, discreteL2Norm L M (discreteLaplacian L M (uHat k)) ≤
      Real.sqrt b1 * discreteL2Norm L M (discreteLaplacian L M (u k)) := fun k ↦ by
    have hsqrt := Real.sqrt_le_sqrt (hhat_sq k)
    rwa [Real.sqrt_sq (discreteL2Norm_nonneg L M _), Real.sqrt_mul hb1_nn,
      Real.sqrt_sq (discreteL2Norm_nonneg L M _)] at hsqrt
  have hrec : ∀ k : ℕ, (discreteL2Norm L M (discreteLaplacian L M (u k))) ^ 2 ≤
      (1 + rate * τ) ^ k *
        (discreteL2Norm L M (discreteLaplacian L M (gridRestrict L M uInit))) ^ 2 := fun k ↦ by
    induction k with
    | zero => simp [hroll.initU]
    | succ k ih =>
      have huHat_k := norm_uHat_le_of_isSESAV2Rollout hL hτ huInit hper hF_reg hmbp hf_reg hκ
        hInit_bound hM hdt hroll k
      have hgHat_k := (savWeight_hat_le_savWeightUpperBound_of_isSESAV2Rollout hL hτ huInit hper
        hF_reg hmbp hf_reg hκ hInit_bound hM hdt hroll k).2
      have hnext := discreteLaplacian_sq_le_of_isSESAV2Step hL hε hκ0 hτ hf_reg huHat_k hgHat_k
        (hroll.step k)
      have hhat_mul : r1 * τ * (discreteL2Norm L M (discreteLaplacian L M (uHat k))) ^ 2 ≤
          r1 * τ * (b1 * (discreteL2Norm L M (discreteLaplacian L M (u k))) ^ 2) :=
        mul_le_mul_of_nonneg_left (hhat_sq k) (mul_nonneg hr1_nn hτ.le)
      have hfactor : (discreteL2Norm L M (discreteLaplacian L M (u k))) ^ 2 +
          r1 * τ * (b1 * (discreteL2Norm L M (discreteLaplacian L M (u k))) ^ 2) =
          (1 + rate * τ) * (discreteL2Norm L M (discreteLaplacian L M (u k))) ^ 2 := by
        dsimp [rate]; ring
      have hmid : (discreteL2Norm L M (discreteLaplacian L M (u (k + 1)))) ^ 2 ≤
          (1 + rate * τ) * (discreteL2Norm L M (discreteLaplacian L M (u k))) ^ 2 := by
        dsimp only [r1, sESAV2LapFactor] at hhat_mul hfactor
        linarith
      exact hmid.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq
        (by rw [pow_succ']; ring))
  have hinit_lap := (satisfiesInitMeshApprox_of_meshStep_le hL huInit hper
    (contDiff_comp_of_contDiffAt_Icc (huInit.of_le (by norm_cast)) hInit_bound hF_reg) hM).2
  have hraw : ∀ k : ℕ, k ≤ Nat.floor (T / τ) →
      discreteL2Norm L M (discreteLaplacian L M (u k)) ≤
        Real.exp (rate * T / 2) * (continuousL2Norm L (continuousLaplacian uInit) + 1) :=
    fun k hk ↦ by
      have hpow_exp : (1 + rate * τ) ^ k ≤ (Real.exp (rate * T / 2)) ^ 2 := by
        have h2 : (1 + rate * τ) ^ k ≤ Real.exp ((k : ℝ) * (rate * τ)) := by
          rw [Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (rate * τ)]) k
        have hkτ : (k : ℝ) * τ ≤ T := (le_div_iff₀ hτ).mp
          ((Nat.cast_le.mpr hk).trans (Nat.floor_le (div_nonneg hT.le hτ.le)))
        exact h2.trans ((Real.exp_le_exp.mpr (by
          calc (k : ℝ) * (rate * τ) = rate * ((k : ℝ) * τ) := by ring
            _ ≤ rate * T := mul_le_mul_of_nonneg_left hkτ hrate_nn)).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; ring))
      have hsqrt := Real.sqrt_le_sqrt
        ((hrec k).trans (mul_le_mul_of_nonneg_right hpow_exp (sq_nonneg _)))
      rw [Real.sqrt_sq (discreteL2Norm_nonneg L M _), ← mul_pow,
        Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (discreteL2Norm_nonneg L M _))] at hsqrt
      exact hsqrt.trans (mul_le_mul_of_nonneg_left hinit_lap (Real.exp_pos _).le)
  have hb1_sqrt : 1 ≤ Real.sqrt b1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hb1_ge1
  refine ⟨fun k hk ↦ (hhat_step k).trans ?_, fun k hk ↦ (hraw k hk).trans ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left (hraw k hk) (Real.sqrt_nonneg b1)
    simpa only [sESAV2LapBound, b1, rate, r1, mul_assoc] using hmul
  · have hnn : 0 ≤ Real.exp (rate * T / 2) *
        (continuousL2Norm L (continuousLaplacian uInit) + 1) :=
      mul_nonneg (Real.exp_pos _).le (add_nonneg (continuousL2Norm_nonneg L _) zero_le_one)
    simpa only [sESAV2LapBound, b1, rate, r1, mul_assoc] using le_mul_of_one_le_left hnn hb1_sqrt

/-- **Uniform discrete $H^2$ and time-difference stability of `sESAV2` (corrector iterates)**:
for fixed $T > 0$, $0 < L$, $0 < \varepsilon$, $0 < \tau \le 1$, $L$-periodic
$u_{\mathrm{init}} \in C^4(\mathbb{R}^2)$ with $|u_{\mathrm{init}}| \le \beta$, $F$ $C^2$ at every
point of $[-\beta, \beta]$, $f$ satisfying $f(\beta) \le 0 \le f(-\beta)$ and $C^1$ at every point
of $[-\beta, \beta]$, $\|f'\|_{C[-\beta, \beta]} \le \kappa$,
$\mathrm{meshStep}(L, M) \le \mathrm{initMeshThreshold}(L, \varepsilon, F, u_{\mathrm{init}})$,
and $\tau \le \mathrm{sESAV2TimeStepBound}(L, \varepsilon, \beta, \kappa, M, F, u_{\mathrm{init}})$,
every step with $n + 1 \le \lfloor T / \tau \rfloor$ satisfies
$$\tau^{-1} \|u^{n+1} - u^n\| + \|\Delta_h u^{n+1}\| \le \mathrm{sESAV2H2Bound}.$$ -/
theorem sESAV2_h2_and_timeDiff_le
    {L T ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (huInit : ContDiff ℝ 4 uInit) (hper : IsPeriodic2D L uInit)
    (hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hM : meshStep L M ≤ initMeshThreshold L ε F uInit)
    (hdt : τ ≤ sESAV2TimeStepBound L ε β κ M F uInit)
    (hroll : IsSESAV2Rollout L ε κ τ M F f (gridRestrict L M uInit) u s uHat sHat)
    {n : ℕ} (hn : n + 1 ≤ Nat.floor (T / τ)) :
    τ⁻¹ * discreteL2Norm L M (u (n + 1) - u n) +
      discreteL2Norm L M (discreteLaplacian L M (u (n + 1))) ≤
      sESAV2H2Bound L T ε β κ F f uInit := by
  have hκ0 : 0 ≤ κ := (derivSupNorm_nonneg β f).trans hκ
  obtain ⟨_, hlap_u⟩ := sESAV2_laplacian_growth_rec (T := T) hL hT hε hτ hτ1 huInit hper hF_reg
    hmbp hf_reg hκ hInit_bound hM hdt hroll
  have hlap_n1 := hlap_u (n + 1) hn
  have hlap_n := hlap_u n (Nat.le_of_succ_le hn)
  have htd := discreteTimeDiff_l2_le_of_isSESAV2Step hL.le hκ0
    (fun x hx ↦ (hf_reg x hx).continuousAt.continuousWithinAt)
    (norm_le_of_isSESAV2Rollout hL hτ huInit hper hF_reg hmbp hf_reg hκ hInit_bound hM hdt hroll n)
    (norm_uHat_le_of_isSESAV2Rollout hL hτ huInit hper hF_reg hmbp hf_reg hκ hInit_bound hM hdt
      hroll n)
    (norm_le_of_isSESAV2Rollout hL hτ huInit hper hF_reg hmbp hf_reg hκ hInit_bound hM hdt hroll
      (n + 1))
    (savWeight_hat_le_savWeightUpperBound_of_isSESAV2Rollout hL hτ huInit hper hF_reg hmbp hf_reg
      hκ hInit_bound hM hdt hroll n).2
    (hroll.step n)
  have htd_eq : discreteL2Norm L M (discreteTimeDiff τ (u (n + 1)) (u n)) =
      τ⁻¹ * discreteL2Norm L M (u (n + 1) - u n) := by
    rw [discreteTimeDiff_def, discreteL2Norm_smul, abs_of_pos (inv_pos.mpr hτ)]
  have hnl_le : savWeightUpperBound L ε β F uInit * L * (supNormIcc β f + 2 * κ * β) ≤
      savWeightUpperBound L ε β F uInit * |L| * (2 * supNormIcc β f + 2 * κ * max 0 β) := by
    rw [abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (by linarith [supNormIcc_nonneg β f])
        (mul_le_mul_of_nonneg_left (le_max_right 0 β) (by positivity)))
      (mul_nonneg (savWeightUpperBound_pos L ε β F uInit).le hL.le)
  have hε_lap : (ε ^ 2 / 2) * (discreteL2Norm L M (discreteLaplacian L M (u (n + 1))) +
      discreteL2Norm L M (discreteLaplacian L M (u n))) ≤
      2 * ε ^ 2 * sESAV2LapBound L T ε β κ F f uInit := by
    have hsum := add_le_add hlap_n1 hlap_n
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ε ^ 2 / 2)
    have heq2 : (ε ^ 2 / 2) * (sESAV2LapBound L T ε β κ F f uInit +
        sESAV2LapBound L T ε β κ F f uInit) =
        ε ^ 2 * sESAV2LapBound L T ε β κ F f uInit := by ring
    have hnn : 0 ≤ ε ^ 2 * sESAV2LapBound L T ε β κ F f uInit :=
      mul_nonneg (sq_nonneg ε) (sESAV2LapBound_nonneg L T ε β κ F f uInit)
    linarith
  rw [sESAV2H2Bound_eq_lap, ← htd_eq]
  linarith

/-- **Uniform discrete $H^2$ and time-difference stability of `sESAV2` (predictor iterates)**:
under the hypotheses of `sESAV2_h2_and_timeDiff_le`, every step with
$n \le \lfloor T / \tau \rfloor$ satisfies
$$\tau^{-1} \|\widehat{u}^{n+1/2} - u^n\| + \|\Delta_h \widehat{u}^{n+1/2}\|
  \le \mathrm{sESAV2H2Bound}.$$ -/
theorem sESAV2_hat_h2_and_timeDiff_le
    {L T ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (huInit : ContDiff ℝ 4 uInit) (hper : IsPeriodic2D L uInit)
    (hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hM : meshStep L M ≤ initMeshThreshold L ε F uInit)
    (hdt : τ ≤ sESAV2TimeStepBound L ε β κ M F uInit)
    (hroll : IsSESAV2Rollout L ε κ τ M F f (gridRestrict L M uInit) u s uHat sHat)
    {n : ℕ} (hn : n ≤ Nat.floor (T / τ)) :
    τ⁻¹ * discreteL2Norm L M (uHat n - u n) +
      discreteL2Norm L M (discreteLaplacian L M (uHat n)) ≤
      sESAV2H2Bound L T ε β κ F f uInit := by
  have hκ0 : 0 ≤ κ := (derivSupNorm_nonneg β f).trans hκ
  obtain ⟨hhat_u, _⟩ := sESAV2_laplacian_growth_rec (T := T) hL hT hε hτ hτ1 huInit hper
    hF_reg hmbp hf_reg hκ hInit_bound hM hdt hroll
  have hlap_hat := hhat_u n hn
  have htd := discreteTimeDiff_l2_le_of_isSESAV1Step hL.le hκ0 (half_pos hτ)
    (fun x hx ↦ (hf_reg x hx).continuousAt.continuousWithinAt)
    (norm_le_of_isSESAV2Rollout hL hτ huInit hper hF_reg hmbp hf_reg hκ hInit_bound hM hdt hroll n)
    (savWeight_le_savWeightUpperBound_of_isSESAV2Rollout hL hτ huInit hper hF_reg hmbp hf_reg hκ
      hInit_bound hM hdt hroll n).2
    (hroll.step n).predictor
  have htd_eq : discreteL2Norm L M (discreteTimeDiff (τ / 2) (uHat n) (u n)) =
      2 * (τ⁻¹ * discreteL2Norm L M (uHat n - u n)) := by
    rw [discreteTimeDiff_def, discreteL2Norm_smul, abs_of_pos (inv_pos.mpr (half_pos hτ)),
      inv_div, div_eq_mul_inv]; ring
  have htd_le : τ⁻¹ * discreteL2Norm L M (uHat n - u n) ≤
      ε ^ 2 * sESAV2LapBound L T ε β κ F f uInit +
        savWeightUpperBound L ε β F uInit * L * supNormIcc β f := by
    have hmul := mul_le_mul_of_nonneg_left hlap_hat (sq_nonneg ε)
    linarith [htd, htd_eq, mul_nonneg (inv_nonneg.mpr hτ.le)
      (discreteL2Norm_nonneg L M (uHat n - u n))]
  have hnl_le : savWeightUpperBound L ε β F uInit * L * supNormIcc β f ≤
      savWeightUpperBound L ε β F uInit * |L| * (2 * supNormIcc β f + 2 * κ * max 0 β) := by
    rw [abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left
      (by linarith [supNormIcc_nonneg β f, mul_nonneg hκ0 (le_max_left 0 β)])
      (mul_nonneg (savWeightUpperBound_pos L ε β F uInit).le hL.le)
  have hlap_nonneg := sESAV2LapBound_nonneg L T ε β κ F f uInit
  rw [sESAV2H2Bound_eq_lap]
  nlinarith [sq_nonneg ε]

/-- Explicit positive uniform lower bound constant $\widetilde{G}_* > 0$ on `savWeight` for both
corrector iterates `(u n, s n)` and predictor iterates `(uHat n, sHat n)` up to terminal time
$T > 0$:
$$\widetilde{G}_* = \exp\!\bigl(-C_* - G^* |L| (\|f\|_{C[-\beta, \beta]} + 2 \kappa \max(0, \beta))
  \widetilde{M} T - G^* |L| \|f\|_{C[-\beta, \beta]} \widetilde{M}
  - L^2 \|F\|_{C[-\beta, \beta]}\bigr).$$ -/
@[expose]
noncomputable def sESAV2WeightLowerBound (L T ε β κ : ℝ) (F f : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) : ℝ :=
  let G := savWeightUpperBound L ε β F uInit
  let F0 := supNormIcc β f
  let M2 := sESAV2H2Bound L T ε β κ F f uInit
  Real.exp (-potentialLowerBound L β F -
    G * |L| * (F0 + 2 * κ * max 0 β) * M2 * T - G * |L| * F0 * M2 - L ^ 2 * supNormIcc β F)

/-- Definitional unfolding of `sESAV2WeightLowerBound`. -/
theorem sESAV2WeightLowerBound_def (L T ε β κ : ℝ) (F f : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) :
    sESAV2WeightLowerBound L T ε β κ F f uInit =
      let G := savWeightUpperBound L ε β F uInit
      let F0 := supNormIcc β f
      let M2 := sESAV2H2Bound L T ε β κ F f uInit
      Real.exp (-potentialLowerBound L β F -
        G * |L| * (F0 + 2 * κ * max 0 β) * M2 * T - G * |L| * F0 * M2 - L ^ 2 * supNormIcc β F) :=
  rfl

/-- Strict positivity $0 < \widetilde{G}_*$. -/
theorem sESAV2WeightLowerBound_pos (L T ε β κ : ℝ) (F f : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) :
    0 < sESAV2WeightLowerBound L T ε β κ F f uInit := Real.exp_pos _

/-- **Uniform positive lower bound on `savWeight` for `sESAV2` up to terminal time $T > 0$**:
under the hypotheses of `sESAV2_h2_and_timeDiff_le`, for all $n \le \lfloor T / \tau \rfloor$,
$$0 < \widetilde{G}_* \le g(u^n, s^n) \quad\text{and}\quad
  0 < \widetilde{G}_* \le g(\widehat{u}^{n+1/2}, \widehat{s}^{n+1/2}).$$ -/
theorem sESAV2WeightLowerBound_le_savWeight
    {L T ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (huInit : ContDiff ℝ 4 uInit) (hper : IsPeriodic2D L uInit)
    (hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hM : meshStep L M ≤ initMeshThreshold L ε F uInit)
    (hdt : τ ≤ sESAV2TimeStepBound L ε β κ M F uInit)
    (hroll : IsSESAV2Rollout L ε κ τ M F f (gridRestrict L M uInit) u s uHat sHat)
    {n : ℕ} (hn : n ≤ Nat.floor (T / τ)) :
    sESAV2WeightLowerBound L T ε β κ F f uInit ≤ savWeight L M F (u n) (s n) ∧
      sESAV2WeightLowerBound L T ε β κ F f uInit ≤ savWeight L M F (uHat n) (sHat n) := by
  have hκ0 : 0 ≤ κ := (derivSupNorm_nonneg β f).trans hκ
  have hu0 : ‖gridRestrict L M uInit‖ ≤ β :=
    norm_gridRestrict_le fun p ↦ hInit_bound (gridPoint L M p)
  have hF_cont : ContinuousOn F (Set.Icc (-β) β) :=
    fun x hx ↦ (hF_reg x hx).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn f (Set.Icc (-β) β) :=
    fun x hx ↦ (hf_reg x hx).continuousAt.continuousWithinAt
  let G := savWeightUpperBound L ε β F uInit
  let F0 := supNormIcc β f
  let M2 := sESAV2H2Bound L T ε β κ F f uInit
  have hG_pos : 0 < G := savWeightUpperBound_pos L ε β F uInit
  have hF0_nn : 0 ≤ F0 := supNormIcc_nonneg β f
  have hM2_pos : 0 < M2 := sESAV2H2Bound_pos hκ0 L T ε β F f uInit
  have hs_rec : ∀ k : ℕ, k ≤ Nat.floor (T / τ) →
      s 0 - G * L * (F0 + 2 * κ * max 0 β) * M2 * (k : ℝ) * τ ≤ s k := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk1
      have hih := ih (Nat.le_of_succ_le hk1)
      obtain ⟨_, _, hs_step⟩ := (isSESAV2Step_iff_var hτ).mp (hroll.step k)
      have hu_k := norm_le_of_isSESAV2Rollout hL hτ huInit hper hF_reg hmbp hf_reg hκ hInit_bound
        hM hdt hroll k
      have huHat_k := norm_uHat_le_of_isSESAV2Rollout hL hτ huInit hper hF_reg hmbp hf_reg hκ
        hInit_bound hM hdt hroll k
      have hu_k1 := norm_le_of_isSESAV2Rollout hL hτ huInit hper hF_reg hmbp hf_reg hκ
        hInit_bound hM hdt hroll (k + 1)
      have hf_l2 : discreteL2Norm L M (fun p ↦ f (uHat k p)) ≤ L * F0 :=
        (discreteL2Norm_le_mul_norm hL.le _).trans (mul_le_mul_of_nonneg_left
          (norm_grid_le_iff.mpr fun p ↦ abs_le_supNormIcc hf_cont
            (abs_le.mp ((abs_apply_le_norm (uHat k) p).trans huHat_k))) hL.le)
      have hmid_l2 : discreteL2Norm L M (discreteMidpoint (u (k + 1)) (u k) - uHat k) ≤
          L * (2 * max 0 β) :=
        (discreteL2Norm_le_mul_norm hL.le _).trans (mul_le_mul_of_nonneg_left
          (norm_grid_le_iff.mpr fun p ↦ by
            rw [Pi.sub_apply, discreteMidpoint_apply]
            have h1 := (abs_apply_le_norm (u (k + 1)) p).trans (hu_k1.trans (le_max_right 0 β))
            have h2 := (abs_apply_le_norm (u k) p).trans (hu_k.trans (le_max_right 0 β))
            have h3 := (abs_apply_le_norm (uHat k) p).trans (huHat_k.trans (le_max_right 0 β))
            rw [abs_le] at h1 h2 h3 ⊢
            constructor <;> linarith) hL.le)
      have hh2 := sESAV2_h2_and_timeDiff_le hL hT hε hτ hτ1 huInit hper hF_reg hmbp hf_reg hκ
        hInit_bound hM hdt hroll hk1
      have hdiff_le : discreteL2Norm L M (u (k + 1) - u k) ≤ M2 * τ := by
        have h1 : τ⁻¹ * discreteL2Norm L M (u (k + 1) - u k) ≤ M2 := by
          linarith [discreteL2Norm_nonneg L M (discreteLaplacian L M (u (k + 1)))]
        have hmul := mul_le_mul_of_nonneg_right h1 hτ.le
        rw [mul_assoc, mul_comm _ τ, ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul] at hmul
        exact hmul
      have hinner_le : discreteInner L M
            ((fun p ↦ f (uHat k p)) - κ • (discreteMidpoint (u (k + 1)) (u k) - uHat k))
            (u (k + 1) - u k) ≤ L * (F0 + 2 * κ * max 0 β) * M2 * τ := by
        have htri_l2 : discreteL2Norm L M
              ((fun p ↦ f (uHat k p)) - κ • (discreteMidpoint (u (k + 1)) (u k) - uHat k)) ≤
            L * (F0 + 2 * κ * max 0 β) := by
          refine (discreteL2Norm_sub_le L M _ _).trans ?_
          rw [discreteL2Norm_smul, abs_of_nonneg hκ0]
          linarith [mul_le_mul_of_nonneg_left hmid_l2 hκ0]
        calc discreteInner L M _ (u (k + 1) - u k)
            ≤ |discreteInner L M _ (u (k + 1) - u k)| := le_abs_self _
          _ ≤ discreteL2Norm L M _ * discreteL2Norm L M (u (k + 1) - u k) :=
              abs_discreteInner_le L M _ _
          _ ≤ (L * (F0 + 2 * κ * max 0 β)) * (M2 * τ) :=
              mul_le_mul htri_l2 hdiff_le (discreteL2Norm_nonneg L M _)
                (mul_nonneg hL.le (add_nonneg hF0_nn (mul_nonneg (mul_nonneg zero_le_two hκ0)
                  (le_max_left 0 β))))
          _ = L * (F0 + 2 * κ * max 0 β) * M2 * τ := by ring
      obtain ⟨hg_pos, hg_le⟩ := savWeight_hat_le_savWeightUpperBound_of_isSESAV2Rollout hL hτ huInit
        hper hF_reg hmbp hf_reg hκ hInit_bound hM hdt hroll k
      have hterm_le : savWeight L M F (uHat k) (sHat k) *
          discreteInner L M
            ((fun p ↦ f (uHat k p)) - κ • (discreteMidpoint (u (k + 1)) (u k) - uHat k))
            (u (k + 1) - u k) ≤ G * L * (F0 + 2 * κ * max 0 β) * M2 * τ := by
        rcases le_or_gt 0 (discreteInner L M
            ((fun p ↦ f (uHat k p)) - κ • (discreteMidpoint (u (k + 1)) (u k) - uHat k))
            (u (k + 1) - u k)) with hnn | hneg
        · exact (mul_le_mul hg_le hinner_le hnn hG_pos.le).trans_eq (by ring)
        · exact (mul_nonpos_of_nonneg_of_nonpos hg_pos.le hneg.le).trans (by positivity)
      rw [hs_step, Nat.cast_add, Nat.cast_one]; linarith
  have hs_n := hs_rec n hn
  have hnτ : (n : ℝ) * τ ≤ T := (le_div_iff₀ hτ).mp
    ((Nat.cast_le.mpr hn).trans (Nat.floor_le (div_nonneg hT.le hτ.le)))
  have hprod_le : (G * L * (F0 + 2 * κ * max 0 β) * M2) * ((n : ℝ) * τ) ≤
      (G * L * (F0 + 2 * κ * max 0 β) * M2) * T :=
    mul_le_mul_of_nonneg_left hnτ (mul_nonneg (mul_nonneg (mul_nonneg hG_pos.le hL.le)
      (add_nonneg hF0_nn (mul_nonneg (mul_nonneg zero_le_two hκ0) (le_max_left 0 β))))
      hM2_pos.le)
  have hs0_ge : -potentialLowerBound L β F ≤ s 0 := by
    rw [hroll.initS, potentialLowerBound_def]; exact discretePotentialEnergy_ge_neg hF_cont hu0
  have hsn_ge : -potentialLowerBound L β F - G * L * (F0 + 2 * κ * max 0 β) * M2 * T ≤ s n := by
    linarith
  have hE1_u := discretePotentialEnergy_le_mul_supNormIcc L hF_cont
    (norm_le_of_isSESAV2Rollout hL hτ huInit hper hF_reg hmbp hf_reg hκ hInit_bound hM hdt hroll n)
  have hE1_hat := discretePotentialEnergy_le_mul_supNormIcc L hF_cont
    (norm_uHat_le_of_isSESAV2Rollout hL hτ huInit hper hF_reg hmbp hf_reg hκ hInit_bound hM hdt
      hroll n)
  obtain ⟨_, hsHat_eq⟩ := (isSESAV1Step_iff_var (half_pos hτ)).mp (hroll.step n).predictor
  have hu_n := norm_le_of_isSESAV2Rollout hL hτ huInit hper hF_reg hmbp hf_reg hκ hInit_bound
    hM hdt hroll n
  have hf_l2_n : discreteL2Norm L M (fun p ↦ f (u n p)) ≤ L * F0 :=
    (discreteL2Norm_le_mul_norm hL.le _).trans (mul_le_mul_of_nonneg_left
      (norm_grid_le_iff.mpr fun p ↦ abs_le_supNormIcc hf_cont
        (abs_le.mp ((abs_apply_le_norm (u n) p).trans hu_n))) hL.le)
  have hhat_td := sESAV2_hat_h2_and_timeDiff_le hL hT hε hτ hτ1 huInit hper hF_reg hmbp hf_reg hκ
    hInit_bound hM hdt hroll hn
  have hhat_diff : discreteL2Norm L M (uHat n - u n) ≤ M2 := by
    have h1 : τ⁻¹ * discreteL2Norm L M (uHat n - u n) ≤ M2 := by
      linarith [discreteL2Norm_nonneg L M (discreteLaplacian L M (uHat n))]
    have hmul := mul_le_mul_of_nonneg_right h1 hτ.le
    rw [mul_assoc, mul_comm _ τ, ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul] at hmul
    exact hmul.trans (mul_le_of_le_one_right hM2_pos.le hτ1)
  have hinner_hat : discreteInner L M (fun p ↦ f (u n p)) (uHat n - u n) ≤ L * F0 * M2 := by
    calc discreteInner L M (fun p ↦ f (u n p)) (uHat n - u n)
        ≤ |discreteInner L M (fun p ↦ f (u n p)) (uHat n - u n)| := le_abs_self _
      _ ≤ discreteL2Norm L M (fun p ↦ f (u n p)) * discreteL2Norm L M (uHat n - u n) :=
          abs_discreteInner_le L M _ _
      _ ≤ (L * F0) * M2 :=
          mul_le_mul hf_l2_n hhat_diff (discreteL2Norm_nonneg L M _) (mul_nonneg hL.le hF0_nn)
      _ = L * F0 * M2 := by ring
  obtain ⟨hg_u_pos, hg_u_le⟩ := savWeight_le_savWeightUpperBound_of_isSESAV2Rollout hL hτ huInit
    hper hF_reg hmbp hf_reg hκ hInit_bound hM hdt hroll n
  have hterm_hat : savWeight L M F (u n) (s n) *
      discreteInner L M (fun p ↦ f (u n p)) (uHat n - u n) ≤ G * L * F0 * M2 := by
    rcases le_or_gt 0 (discreteInner L M (fun p ↦ f (u n p)) (uHat n - u n)) with hnn | hneg
    · exact (mul_le_mul hg_u_le hinner_hat hnn hG_pos.le).trans_eq (by ring)
    · exact (mul_nonpos_of_nonneg_of_nonpos hg_u_pos.le hneg.le).trans (by positivity)
  have hsHat_ge : s n - G * L * F0 * M2 ≤ sHat n := by rw [hsHat_eq]; linarith
  rw [sESAV2WeightLowerBound_def, abs_of_pos hL, savWeight_eq_exp_sub, savWeight_eq_exp_sub]
  dsimp only [G, F0, M2] at hsn_ge hsHat_ge
  constructor <;> refine Real.exp_le_exp.mpr ?_
  · have hnonneg : 0 ≤ G * L * F0 * M2 := by positivity
    linarith
  · linarith

end UniformWeightAndH2Bounds

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

/-- **Joint intended-domain non-vacuity witness** on the cubic double-well Allen–Cahn equation
($F(u) = \frac{1}{4}(u^2 - 1)^2$, $f(u) = u - u^3$, $\beta = 1$, $\kappa = 2 = \|f'\|_{C[-1, 1]}$,
$L = 1$, $T = 1$, $\varepsilon = 1$) with spatially non-constant smooth periodic initial datum
$u_{\mathrm{init}}(x, y) = \frac{1}{2}\cos(2\pi x)\cos(2\pi y)$: there exist a non-degenerate 2D
periodic mesh (`M ≥ 4`) and CFL-compliant time step `0 < τ ≤ min 1 (sESAV2TimeStepBound ...)`
whose nodal initial state is spatially non-constant and whose canonical `sESAV2` rollout
simultaneously satisfies modified-energy dissipation, the discrete MBP for both `u` and `uHat`,
uniform two-sided `savWeight` bounds for both `u` and `uHat`, and the discrete $H^2$ /
time-difference bounds. -/
theorem exists_doubleWell_sESAV2_joint_witness :
    let F : ℝ → ℝ := fun u ↦ (1 / 4) * (u ^ 2 - 1) ^ 2
    let f : ℝ → ℝ := fun u ↦ u - u ^ 3
    let uInit : ℝ × ℝ → ℝ := decayingMode2D 1 1 0
    ∃ (M : ℕ) (_ : NeZero M) (τ : ℝ), 4 ≤ M ∧ 0 < τ ∧ τ ≤ 1 ∧
      meshStep 1 M ≤ initMeshThreshold 1 1 F uInit ∧
      τ ≤ sESAV2TimeStepBound 1 1 1 2 M F uInit ∧
      (∃ p q : ZMod M × ZMod M, gridRestrict 1 M uInit p ≠ gridRestrict 1 M uInit q) ∧
      let u : ℕ → ZMod M × ZMod M → ℝ :=
        fun n ↦ (sESAV2Seq 1 1 2 τ M F f (gridRestrict 1 M uInit) n).1
      let s : ℕ → ℝ := fun n ↦ (sESAV2Seq 1 1 2 τ M F f (gridRestrict 1 M uInit) n).2
      let uHat : ℕ → ZMod M × ZMod M → ℝ :=
        fun n ↦ (sESAV2HatSeq 1 1 2 τ M F f (gridRestrict 1 M uInit) n).1
      let sHat : ℕ → ℝ := fun n ↦ (sESAV2HatSeq 1 1 2 τ M F f (gridRestrict 1 M uInit) n).2
      IsSESAV2Rollout 1 1 2 τ M F f (gridRestrict 1 M uInit) u s uHat sHat ∧
      Antitone (fun n ↦ savModifiedEnergy 1 M 1 (u n) (s n)) ∧
      (∀ n : ℕ, ‖u n‖ ≤ 1 ∧ ‖uHat n‖ ≤ 1) ∧
      (∀ n : ℕ, n ≤ Nat.floor (1 / τ) →
        (sESAV2WeightLowerBound 1 1 1 1 2 F f uInit ≤ savWeight 1 M F (u n) (s n) ∧
          savWeight 1 M F (u n) (s n) ≤ savWeightUpperBound 1 1 1 F uInit) ∧
        (sESAV2WeightLowerBound 1 1 1 1 2 F f uInit ≤ savWeight 1 M F (uHat n) (sHat n) ∧
          savWeight 1 M F (uHat n) (sHat n) ≤ savWeightUpperBound 1 1 1 F uInit)) ∧
      (∀ n : ℕ, n ≤ Nat.floor (1 / τ) →
        τ⁻¹ * discreteL2Norm 1 M (uHat n - u n) +
          discreteL2Norm 1 M (discreteLaplacian 1 M (uHat n)) ≤
          sESAV2H2Bound 1 1 1 1 2 F f uInit) ∧
      (∀ n : ℕ, n + 1 ≤ Nat.floor (1 / τ) →
        τ⁻¹ * discreteL2Norm 1 M (u (n + 1) - u n) +
          discreteL2Norm 1 M (discreteLaplacian 1 M (u (n + 1))) ≤
          sESAV2H2Bound 1 1 1 1 2 F f uInit) := by
  dsimp only
  let F : ℝ → ℝ := fun u ↦ (1 / 4) * (u ^ 2 - 1) ^ 2
  let f : ℝ → ℝ := fun u ↦ u - u ^ 3
  let uInit : ℝ × ℝ → ℝ := decayingMode2D 1 1 0
  have hL : (0 : ℝ) < 1 := zero_lt_one
  have huInit_c4 : ContDiff ℝ 4 uInit := by
    have heq : uInit = fun p : ℝ × ℝ ↦
        (1 / 2) * Real.cos (2 * Real.pi * p.1) * Real.cos (2 * Real.pi * p.2) := by
      ext p; simp [uInit, decayingMode2D_def]
    rw [heq]; fun_prop
  have hper : IsPeriodic2D 1 uInit :=
    (isClassicalAllenCahnSolution_decayingMode2D zero_lt_one 1 1).periodic 0 ⟨le_rfl, zero_le_one⟩
  have hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ 1 :=
    (decayingMode2D_energy_and_mbp zero_lt_one zero_le_one).2.2 0 ⟨le_rfl, zero_le_one⟩
  have hF_reg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ContDiffAt ℝ 2 F x := fun _ _ ↦ by
    dsimp only [F]; fun_prop
  have hf_reg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ContDiffAt ℝ 1 f x := fun _ _ ↦ by
    dsimp only [f]; fun_prop
  have hmbp : SatisfiesMBPCondition 1 f := by
    rw [satisfiesMBPCondition_def]; dsimp only [f]; norm_num
  have hκ : derivSupNorm 1 f ≤ 2 := derivSupNorm_doubleWell_one.le
  have hh0_pos : 0 < initMeshThreshold 1 1 F uInit :=
    initMeshThreshold_pos_of_contDiffAt_Icc hL huInit_c4 hper hInit_bound hF_reg
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / initMeshThreshold 1 1 F uInit)
  let K : ℕ := max 1 K₀
  have hK_pos : 1 ≤ K := le_max_left 1 K₀
  let M : ℕ := 4 * K
  let instM : NeZero M := ⟨by omega⟩
  have hM_step : meshStep 1 M ≤ initMeshThreshold 1 1 F uInit := by
    rw [meshStep_def]
    have hgt : 1 / initMeshThreshold 1 1 F uInit < (M : ℝ) :=
      hK₀.trans_le ((Nat.cast_le.mpr (le_max_right 1 K₀)).trans (Nat.cast_le.mpr (by omega)))
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))).mpr ((div_lt_iff₀' hh0_pos).mp hgt).le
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
  let τ : ℝ := min 1 (sESAV2TimeStepBound 1 1 1 2 M F uInit)
  have hτ_pos : 0 < τ :=
    lt_min zero_lt_one (sESAV2TimeStepBound_pos F uInit hL zero_lt_one (by norm_num))
  have hτ_le1 : τ ≤ 1 := min_le_left _ _
  have hτ_cfl : τ ≤ sESAV2TimeStepBound 1 1 1 2 M F uInit := min_le_right _ _
  refine ⟨M, instM, τ, by omega, hτ_pos, hτ_le1, hM_step, hτ_cfl, hnonconst, ?_⟩
  let u : ℕ → ZMod M × ZMod M → ℝ :=
    fun n ↦ (sESAV2Seq 1 1 2 τ M F f (gridRestrict 1 M uInit) n).1
  let s : ℕ → ℝ := fun n ↦ (sESAV2Seq 1 1 2 τ M F f (gridRestrict 1 M uInit) n).2
  let uHat : ℕ → ZMod M × ZMod M → ℝ :=
    fun n ↦ (sESAV2HatSeq 1 1 2 τ M F f (gridRestrict 1 M uInit) n).1
  let sHat : ℕ → ℝ := fun n ↦ (sESAV2HatSeq 1 1 2 τ M F f (gridRestrict 1 M uInit) n).2
  have hroll : IsSESAV2Rollout 1 1 2 τ M F f (gridRestrict 1 M uInit) u s uHat sHat :=
    isSESAV2Rollout_sESAV2Seq F f (gridRestrict 1 M uInit) hL (by norm_num) hτ_pos
  refine ⟨hroll, savModifiedEnergy_antitone_of_isSESAV2Rollout hτ_pos hroll, fun n ↦ ⟨?_, ?_⟩,
    fun n hn ↦ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · exact norm_le_of_isSESAV2Rollout hL hτ_pos huInit_c4 hper hF_reg hmbp hf_reg hκ hInit_bound
      hM_step hτ_cfl hroll n
  · exact norm_uHat_le_of_isSESAV2Rollout hL hτ_pos huInit_c4 hper hF_reg hmbp hf_reg hκ
      hInit_bound hM_step hτ_cfl hroll n
  · exact (sESAV2WeightLowerBound_le_savWeight hL hL hL hτ_pos hτ_le1 huInit_c4 hper hF_reg hmbp
      hf_reg hκ hInit_bound hM_step hτ_cfl hroll hn).1
  · exact (savWeight_le_savWeightUpperBound_of_isSESAV2Rollout hL hτ_pos huInit_c4 hper hF_reg
      hmbp hf_reg hκ hInit_bound hM_step hτ_cfl hroll n).2
  · exact (sESAV2WeightLowerBound_le_savWeight hL hL hL hτ_pos hτ_le1 huInit_c4 hper hF_reg hmbp
      hf_reg hκ hInit_bound hM_step hτ_cfl hroll hn).2
  · exact (savWeight_hat_le_savWeightUpperBound_of_isSESAV2Rollout hL hτ_pos huInit_c4 hper
      hF_reg hmbp hf_reg hκ hInit_bound hM_step hτ_cfl hroll n).2
  · exact sESAV2_hat_h2_and_timeDiff_le hL hL hL hτ_pos hτ_le1 huInit_c4 hper hF_reg hmbp hf_reg hκ
      hInit_bound hM_step hτ_cfl hroll hn
  · exact sESAV2_h2_and_timeDiff_le hL hL hL hτ_pos hτ_le1 huInit_c4 hper hF_reg hmbp hf_reg hκ
      hInit_bound hM_step hτ_cfl hroll hn

end JointWitness

end Papers.arxiv_2203_06829
