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

public import Papers.arxiv_2203_06829.FirstOrderError
public import Papers.arxiv_2203_06829.SecondOrderStability

/-!
# Predictor Error Estimate and Crank–Nicolson Error Driver for `sESAV2`

Half-step predictor error analysis, midpoint nonlinear Lipschitz bounds, and Crank–Nicolson
corrector error-energy and discrete Gronwall driver for the second-order stabilized exponential
scalar auxiliary variable (`sESAV2`) scheme for the two-dimensional periodic Allen–Cahn equation on
$\Omega = (0, L)^2$, following Section 3.2.2 of Ju–Li–Qiao (`arXiv:2203.06829v1`).

Both convex open-domain formulations (`U ⊆ ℝ` convex and open with `[-β, β] ⊆ U`, covering
singular potentials such as the Flory–Huggins logarithmic potential on `(-1, 1)`) and global
smoothness formulations are established under standard Lean axioms, together with step-level and
abstract rollout drivers reusable for both fully discrete PDE convergence ($\delta_h = h^2$) and
semidiscrete ODE convergence ($\delta_h = 0$).

## Main declarations

* **Half-step predictor error estimates**:
  `sESAV2_predictor_step_error_bound`, `sESAV2_predictor_error_bound_on_open`,
  `sESAV2_predictor_error_bound`.
* **Midpoint nonlinear Lipschitz bounds along an `sESAV2` rollout**:
  `sESAV2_hat_nonlinear_lipschitz_on_open`, `sESAV2_hat_nonlinear_lipschitz`.
* **Abstract Crank–Nicolson corrector error-energy and Gronwall driver**:
  `sESAV2_abstract_error_estimate`.

## Source correspondence

* `sESAV_MBP_rev1.tex`:
  * Lemma 6 (lines 1574–1718):
    `sESAV2_predictor_step_error_bound`, `sESAV2_predictor_error_bound_on_open`,
    `sESAV2_predictor_error_bound`.
  * Section 3.2.2 (lines 1852–1862):
    `sESAV2_hat_nonlinear_lipschitz_on_open`, `sESAV2_hat_nonlinear_lipschitz`.
  * Theorem 3.6 proof (lines 1740–1973):
    `sESAV2_abstract_error_estimate`.

## Formalization Notes

None (uses the repaired 2D MBP threshold infrastructure imported via
`Papers/arxiv_2203_06829/SecondOrderStability.lean`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2203_06829

/-! ### 1. Midpoint Nonlinear Lipschitz Bounds and Half-Step Predictor Error Estimate -/

section PredictorError

private lemma norm_add_abs_sq_le (L : ℝ) {M : ℕ} [NeZero M] (v : ZMod M × ZMod M → ℝ) (x : ℝ) :
    (discreteL2Norm L M v + |x|) ^ 2 ≤ 2 * ((discreteL2Norm L M v) ^ 2 + x ^ 2) := by
  have h1 := sq_nonneg (discreteL2Norm L M v - |x|)
  have h2 := sq_abs x
  nlinarith only [h1, h2]

private lemma inner_le_quarter_sq {L c B : ℝ} {M : ℕ} [NeZero M]
    {v w : ZMod M × ZMod M → ℝ} (hv : |c| * discreteL2Norm L M v ≤ B) :
    c * discreteInner L M v w ≤ B ^ 2 + (1 / 4) * (discreteL2Norm L M w) ^ 2 := by
  have h1 : c * discreteInner L M v w ≤ B * discreteL2Norm L M w := by
    refine (le_abs_self _).trans ((abs_mul c _).trans_le ?_)
    exact (mul_le_mul_of_nonneg_left (abs_discreteInner_le L M v w) (abs_nonneg c)).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hv
        (discreteL2Norm_nonneg L M w)))
  have hy := sq_nonneg (B - (1 / 2) * discreteL2Norm L M w)
  nlinarith only [h1, hy]

private lemma two_mul_scalar_inner_le {L a c B : ℝ} {M : ℕ} [NeZero M]
    {v w : ZMod M × ZMod M → ℝ}
    (hv : |c| * (discreteL2Norm L M v * discreteL2Norm L M w) ≤ B) :
    2 * a * (c * discreteInner L M v w) ≤ 2 * |a| * B := by
  have h1 := le_abs_self (2 * a * (c * discreteInner L M v w))
  rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_mul c] at h1
  have h2 := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (abs_discreteInner_le L M v w) (abs_nonneg c)).trans hv)
    (mul_nonneg zero_le_two (abs_nonneg a))
  linarith only [h1, h2]

private lemma savWeight_and_reaction_lipschitz_along_exact_on_open
    {L T ε β : ℝ} {M : ℕ} [NeZero M] {U : Set ℝ} {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {uExact : ℝ → ℝ × ℝ → ℝ}
    {v : ZMod M × ZMod M → ℝ} {sVal t : ℝ}
    (hL : 0 < L)
    (hU_conv : Convex ℝ U) (hU_open : IsOpen U) (hU_sub : Set.Icc (-β) β ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (hFf : ∀ x ∈ U, HasDerivAt F (-f x) x)
    (hmbp : SatisfiesMBPCondition β f)
    (huInit_c4 : ContDiff ℝ 4 uInit) (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hsol : IsClassicalAllenCahnSolution L T ε f uInit uExact)
    (hu_mem : ∀ r ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, uExact r p ∈ U)
    (hM : meshStep L M ≤ initMeshThreshold L ε F uInit)
    (ht_mem : t ∈ Set.Icc 0 T) (hv : ‖v‖ ≤ β)
    (hsVal : sVal ≤ discreteAllenCahnEnergy L M ε F (gridRestrict L M uInit)) :
    let se := allenCahnPotentialEnergy L F (uExact t)
    let Cg := savNonlinearLipschitzConst L β F f
      (allenCahnEnergy L ε F uInit + 1) (savWeightUpperBound L ε β F uInit)
    |savWeight L M F v sVal - savWeight L M F (gridRestrict L M (uExact t)) se| ≤
        Cg * (discreteL2Norm L M (v - gridRestrict L M (uExact t)) + |sVal - se|) ∧
      discreteL2Norm L M
          (savWeight L M F v sVal • (fun p ↦ f (v p)) -
            savWeight L M F (gridRestrict L M (uExact t)) se •
              (fun p ↦ f (uExact t (gridPoint L M p)))) ≤
        Cg * (discreteL2Norm L M (v - gridRestrict L M (uExact t)) + |sVal - se|) := by
  dsimp only
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht_mem.1.trans ht_mem.2⟩
  have hper_init : IsPeriodic2D L uInit := by
    simpa only [funext hsol.init] using hsol.periodic 0 h0_mem
  have hF_c2_U := contDiffAt_two_F_of_contDiffOn_one_f hU_open hf hFf
  have hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x := fun x hx ↦ hF_c2_U x (hU_sub hx)
  have hF_cont : ContinuousOn F (Set.Icc (-β) β) :=
    fun x hx ↦ (hF_reg x hx).continuousAt.continuousWithinAt
  have hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x :=
    fun x hx ↦ hf.contDiffAt (hU_open.mem_nhds (hU_sub hx))
  have hs_le : sVal ≤ allenCahnEnergy L ε F uInit + 1 := hsVal.trans
    (satisfiesInitMeshApprox_of_meshStep_le hL huInit_c4 hper_init
      (contDiff_comp_of_contDiffAt_Icc (huInit_c4.of_le (by norm_cast)) hInit_bound hF_reg) hM).1
  have hg_le : savWeight L M F v sVal ≤ savWeightUpperBound L ε β F uInit := by
    have hpot_ge : -potentialLowerBound L β F ≤ discretePotentialEnergy L M F v := by
      rw [potentialLowerBound_def]; exact discretePotentialEnergy_ge_neg hF_cont hv
    rw [savWeight_eq_exp_sub, savWeightUpperBound_def]
    exact Real.exp_le_exp.mpr (by linarith)
  have hu_e_mbp := continuous_allenCahn_mbp_on_interval hL hU_conv hU_open hU_sub hf hmbp hsol
    hu_mem hInit_bound t ht_mem
  have hF_c1_on : ContDiffOn ℝ 1 F U :=
    (contDiffOn_succ_iff_deriv_of_isOpen (n := (0 : ℕ)) hU_open).mpr
      ⟨fun x hx ↦ (hFf x hx).differentiableAt.differentiableWithinAt, by simp,
        (hf.of_le (by norm_num)).neg.congr fun x hx ↦ (hFf x hx).deriv⟩
  have henergy_anti : allenCahnEnergy L ε F (uExact t) ≤ allenCahnEnergy L ε F uInit := by
    simpa only [funext hsol.init] using
      allenCahnEnergy_antitone_on_open hL.le hU_open hF_c1_on hFf hsol hu_mem h0_mem ht_mem
        ht_mem.1
  have hse_le : allenCahnPotentialEnergy L F (uExact t) ≤ allenCahnEnergy L ε F uInit + 1 := by
    have hu_t_c1 : ContDiff ℝ 1 (uExact t) :=
      (hsol.contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_cast)
    have hdir_nn : 0 ≤ boxIntegral L
        (fun p ↦ (partialX (uExact t) p) ^ 2 + (partialY (uExact t) p) ^ 2) := by
      have hmono := boxIntegral_mono hL.le (continuous_const : Continuous fun _ ↦ (0 : ℝ))
        (((Continuous.partialX_of_contDiff hu_t_c1).pow 2).add
          ((Continuous.partialY_of_contDiff hu_t_c1).pow 2))
        (fun p _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      rwa [boxIntegral_const, mul_zero] at hmono
    rw [allenCahnEnergy_def] at henergy_anti
    linarith [mul_nonneg (div_nonneg (sq_nonneg ε) (by norm_num : (0 : ℝ) ≤ 2)) hdir_nn]
  exact savWeight_and_reaction_lipschitz_of_bounds hL hF_cont (fun x hx ↦ hFf x (hU_sub hx))
    hf_reg hv hu_e_mbp hs_le hse_le hg_le

/-- **Midpoint nonlinear Lipschitz estimate along an `sESAV2` rollout (convex open-domain
version)**: when $\mathrm{meshStep}(L, M) \le \mathrm{initMeshThreshold}(L, \varepsilon, F,
u_{\mathrm{init}})$ and $\|\widehat{u}^{n+1/2}\|_\infty \le \beta$ at $t_{n+1/2} = n \tau +
\tau / 2 \le T$, both $|g(\widehat{u}^{n+1/2}, \widehat{s}^{n+1/2}) - g(I_h u_e(t_{n+1/2}),
s_e(t_{n+1/2}))|$ and $\|g(\widehat{u}^{n+1/2}, \widehat{s}^{n+1/2}) f(\widehat{u}^{n+1/2}) -
g(I_h u_e(t_{n+1/2}), s_e(t_{n+1/2})) f(I_h u_e(t_{n+1/2}))\|$ are bounded by
$C_g (\|\widehat{e}_u^{n+1/2}\| + |\widehat{e}_s^{n+1/2}|)$. -/
theorem sESAV2_hat_nonlinear_lipschitz_on_open
    {L T ε β κ τ : ℝ} {M : ℕ} [NeZero M] {U : Set ℝ} {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {uExact : ℝ → ℝ × ℝ → ℝ}
    {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ}
    (hL : 0 < L) (hκ0 : 0 ≤ κ) (hτ : 0 < τ)
    (hU_conv : Convex ℝ U) (hU_open : IsOpen U) (hU_sub : Set.Icc (-β) β ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (hFf : ∀ x ∈ U, HasDerivAt F (-f x) x)
    (hmbp : SatisfiesMBPCondition β f)
    (huInit_c4 : ContDiff ℝ 4 uInit) (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hsol : IsClassicalAllenCahnSolution L T ε f uInit uExact)
    (hu_mem : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, uExact t p ∈ U)
    (hM : meshStep L M ≤ initMeshThreshold L ε F uInit)
    (hroll : IsSESAV2Rollout L ε κ τ M F f (gridRestrict L M uInit) u s uHat sHat)
    {n : ℕ} (htHalf : (n : ℝ) * τ + τ / 2 ≤ T) (huHat_n : ‖uHat n‖ ≤ β) :
    let tHalf := (n : ℝ) * τ + τ / 2
    let seHalf := allenCahnPotentialEnergy L F (uExact tHalf)
    let Cg := savNonlinearLipschitzConst L β F f
      (allenCahnEnergy L ε F uInit + 1) (savWeightUpperBound L ε β F uInit)
    |savWeight L M F (uHat n) (sHat n) -
        savWeight L M F (gridRestrict L M (uExact tHalf)) seHalf| ≤
        Cg * (discreteL2Norm L M (uHat n - gridRestrict L M (uExact tHalf)) +
          |sHat n - seHalf|) ∧
      discreteL2Norm L M
          (savWeight L M F (uHat n) (sHat n) • (fun p ↦ f (uHat n p)) -
            savWeight L M F (gridRestrict L M (uExact tHalf)) seHalf •
              (fun p ↦ f (uExact tHalf (gridPoint L M p)))) ≤
        Cg * (discreteL2Norm L M (uHat n - gridRestrict L M (uExact tHalf)) +
          |sHat n - seHalf|) :=
  savWeight_and_reaction_lipschitz_along_exact_on_open hL hU_conv hU_open hU_sub hf hFf hmbp
    huInit_c4 hInit_bound hsol hu_mem hM ⟨by positivity, htHalf⟩ huHat_n
    (sHat_le_discreteAllenCahnEnergy_of_isSESAV2Rollout hκ0 hτ hroll n)

/-- **Midpoint nonlinear Lipschitz estimate along an `sESAV2` rollout** for globally $C^1$
reactions $f$ with $F' = -f$ on $\mathbb{R}$. -/
theorem sESAV2_hat_nonlinear_lipschitz
    {L T ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {uExact : ℝ → ℝ × ℝ → ℝ}
    {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ}
    (hL : 0 < L) (hκ0 : 0 ≤ κ) (hτ : 0 < τ)
    (hf : ContDiff ℝ 1 f) (hFf : ∀ x : ℝ, HasDerivAt F (-f x) x)
    (hmbp : SatisfiesMBPCondition β f)
    (huInit_c4 : ContDiff ℝ 4 uInit) (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hsol : IsClassicalAllenCahnSolution L T ε f uInit uExact)
    (hM : meshStep L M ≤ initMeshThreshold L ε F uInit)
    (hroll : IsSESAV2Rollout L ε κ τ M F f (gridRestrict L M uInit) u s uHat sHat)
    {n : ℕ} (htHalf : (n : ℝ) * τ + τ / 2 ≤ T) (huHat_n : ‖uHat n‖ ≤ β) :
    let tHalf := (n : ℝ) * τ + τ / 2
    let seHalf := allenCahnPotentialEnergy L F (uExact tHalf)
    let Cg := savNonlinearLipschitzConst L β F f
      (allenCahnEnergy L ε F uInit + 1) (savWeightUpperBound L ε β F uInit)
    |savWeight L M F (uHat n) (sHat n) -
        savWeight L M F (gridRestrict L M (uExact tHalf)) seHalf| ≤
        Cg * (discreteL2Norm L M (uHat n - gridRestrict L M (uExact tHalf)) +
          |sHat n - seHalf|) ∧
      discreteL2Norm L M
          (savWeight L M F (uHat n) (sHat n) • (fun p ↦ f (uHat n p)) -
            savWeight L M F (gridRestrict L M (uExact tHalf)) seHalf •
              (fun p ↦ f (uExact tHalf (gridPoint L M p)))) ≤
        Cg * (discreteL2Norm L M (uHat n - gridRestrict L M (uExact tHalf)) +
          |sHat n - seHalf|) :=
  sESAV2_hat_nonlinear_lipschitz_on_open hL hκ0 hτ convex_univ isOpen_univ (Set.subset_univ _)
    hf.contDiffOn (fun x _ ↦ hFf x) hmbp huInit_c4 hInit_bound hsol (fun _ _ _ ↦ trivial)
    hM hroll htHalf huHat_n

private lemma predictor_partA_bound
    {L ε κ τ gUpper Cg uHalfDiffBound Ce1 δh : ℝ} {M : ℕ} [NeZero M]
    {F f : ℝ → ℝ} {uCurr uHat uRef0 uRefHalf rU1 : ZMod M × ZMod M → ℝ}
    {sCurr sHat sRef0 : ℝ}
    (hκ0 : 0 ≤ κ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hCg : 0 ≤ Cg) (huHalf : 0 ≤ uHalfDiffBound)
    (hpred : IsSESAV1Step L ε κ (τ / 2) M F f uCurr sCurr uHat sHat)
    (hg_hi : savWeight L M F uCurr sCurr ≤ gUpper)
    (huHalf_l2 : discreteL2Norm L M (uRefHalf - uRef0) ≤ uHalfDiffBound * τ)
    (hLipG : |savWeight L M F uCurr sCurr - savWeight L M F uRef0 sRef0| ≤
      Cg * (discreteL2Norm L M (uCurr - uRef0) + |sCurr - sRef0|))
    (hLipF : discreteL2Norm L M
      (savWeight L M F uCurr sCurr • (fun p ↦ f (uCurr p)) -
        savWeight L M F uRef0 sRef0 • (fun p ↦ f (uRef0 p))) ≤
      Cg * (discreteL2Norm L M (uCurr - uRef0) + |sCurr - sRef0|))
    (hrU1 : discreteL2Norm L M rU1 ≤ Ce1 * (τ + δh))
    (hexactU1 : discreteTimeDiff (τ / 2) uRefHalf uRef0 =
      ε ^ 2 • discreteLaplacian L M uRefHalf +
        savWeight L M F uRef0 sRef0 • (fun p ↦ f (uRef0 p)) -
        (κ * savWeight L M F uRef0 sRef0) • (uRefHalf - uRef0) + rU1) :
    let eU0 := uCurr - uRef0
    let eHatU := uHat - uRefHalf
    let eS0 := sCurr - sRef0
    let cA := 4 + 2 * gUpper * κ + 8 * Cg ^ 2 + 8 * Cg ^ 2 * uHalfDiffBound ^ 2 * κ ^ 2
    (discreteL2Norm L M eHatU) ^ 2 + 4 * (discreteL2Norm L M (eHatU - eU0)) ^ 2 ≤
      cA * ((discreteL2Norm L M eU0) ^ 2 + eS0 ^ 2) +
        4 * Ce1 ^ 2 * (τ ^ 2 + τ * δh) ^ 2 := by
  dsimp only
  let eU0 := uCurr - uRef0; let eHatU := uHat - uRefHalf; let eS0 := sCurr - sRef0
  let gCurr := savWeight L M F uCurr sCurr; let gRef0 := savWeight L M F uRef0 sRef0
  let nF := gCurr • (fun p ↦ f (uCurr p)) - gRef0 • (fun p ↦ f (uRef0 p))
  let nG := gRef0 - gCurr
  have hgc_nn : 0 ≤ gCurr := (savWeight_pos L M F uCurr sCurr).le
  have heqU : discreteTimeDiff (τ / 2) eHatU eU0 =
      ε ^ 2 • discreteLaplacian L M eHatU + nF - (κ * gCurr) • (eHatU - eU0) +
        (κ * nG) • (uRefHalf - uRef0) - rU1 := by
    ext p
    have h1 := congrFun hpred.eqU p; have h2 := congrFun hexactU1 p
    have hlap_p := congrFun (discreteLaplacian_sub L M uHat uRefHalf) p
    simp only [eHatU, eU0, gCurr, gRef0, nF, nG, discreteTimeDiff_apply, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 hlap_p ⊢
    rw [show (uHat p - uRefHalf p - (uCurr p - uRef0 p)) / (τ / 2) =
        (uHat p - uCurr p) / (τ / 2) - (uRefHalf p - uRef0 p) / (τ / 2) by ring,
      h1, h2, hlap_p]; ring
  have hpair := congrArg (fun v ↦ τ * discreteInner L M v eHatU) heqU
  have hlhs_td : τ * discreteInner L M (discreteTimeDiff (τ / 2) eHatU eU0) eHatU =
      (discreteL2Norm L M eHatU) ^ 2 - (discreteL2Norm L M eU0) ^ 2 +
        (discreteL2Norm L M (eHatU - eU0)) ^ 2 := by
    have hsub : τ • discreteTimeDiff (τ / 2) eHatU eU0 = (2 : ℝ) • (eHatU - eU0) := by
      ext p; simp only [Pi.smul_apply, Pi.sub_apply, discreteTimeDiff_apply, smul_eq_mul]
      field_simp [hτ.ne']
    rw [← discreteInner_smul_left, hsub, discreteInner_smul_left, two_mul_discreteInner_sub_left]
  rw [hlhs_td, discreteInner_sub_left, discreteInner_add_left, discreteInner_sub_left,
    discreteInner_add_left, discreteInner_smul_left, discreteInner_smul_left,
    discreteInner_smul_left, discreteInner_comm (discreteLaplacian L M eHatU) eHatU,
    discreteInner_discreteLaplacian_self] at hpair
  have hstab_pol : τ * (κ * gCurr * discreteInner L M (eHatU - eU0) eHatU) =
      (κ * gCurr * τ / 2) * ((discreteL2Norm L M eHatU) ^ 2 - (discreteL2Norm L M eU0) ^ 2 +
        (discreteL2Norm L M (eHatU - eU0)) ^ 2) := by
    rw [← two_mul_discreteInner_sub_left]; ring
  rw [mul_sub τ, mul_add τ, mul_sub τ, mul_add τ, hstab_pol] at hpair
  have hsum_sq := norm_add_abs_sq_le L eU0 eS0
  have hy1 : τ * discreteInner L M nF eHatU ≤
      2 * Cg ^ 2 * ((discreteL2Norm L M eU0) ^ 2 + eS0 ^ 2) +
        (1 / 4) * (discreteL2Norm L M eHatU) ^ 2 := by
    have h1 := inner_le_quarter_sq (L := L) (c := τ) (v := nF) (w := eHatU)
      (B := Cg * (discreteL2Norm L M eU0 + |eS0|))
      (by rw [abs_of_pos hτ]
          exact (mul_le_of_le_one_left (discreteL2Norm_nonneg L M _) hτ1).trans hLipF)
    have h2 := mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg Cg)
    linarith only [h1, h2, show (Cg * (discreteL2Norm L M eU0 + |eS0|)) ^ 2 =
      Cg ^ 2 * (discreteL2Norm L M eU0 + |eS0|) ^ 2 by ring,
      show Cg ^ 2 * (2 * ((discreteL2Norm L M eU0) ^ 2 + eS0 ^ 2)) =
        2 * Cg ^ 2 * ((discreteL2Norm L M eU0) ^ 2 + eS0 ^ 2) by ring]
  have hy2 : τ * (κ * nG * discreteInner L M (uRefHalf - uRef0) eHatU) ≤
      2 * Cg ^ 2 * uHalfDiffBound ^ 2 * κ ^ 2 * ((discreteL2Norm L M eU0) ^ 2 + eS0 ^ 2) +
        (1 / 4) * (discreteL2Norm L M eHatU) ^ 2 := by
    have hnG : |nG| ≤ Cg * (discreteL2Norm L M eU0 + |eS0|) := by
      simpa only [nG, abs_sub_comm] using hLipG
    have hprod : |τ * κ * nG| * discreteL2Norm L M (uRefHalf - uRef0) ≤
        Cg * uHalfDiffBound * κ * (discreteL2Norm L M eU0 + |eS0|) := by
      rw [abs_mul, abs_mul, abs_of_pos hτ, abs_of_nonneg hκ0]
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul hnG huHalf_l2 (discreteL2Norm_nonneg L M _)
          (mul_nonneg hCg (add_nonneg (discreteL2Norm_nonneg L M _) (abs_nonneg _))))
        (mul_nonneg hτ.le hκ0)
      have hτ2 : τ * τ ≤ 1 := by nlinarith only [hτ, hτ1]
      have hnn := mul_nonneg (mul_nonneg (mul_nonneg hCg huHalf) hκ0)
        (add_nonneg (discreteL2Norm_nonneg L M eU0) (abs_nonneg eS0))
      linarith only [hm, mul_le_of_le_one_left hnn hτ2,
        show τ * κ * (Cg * (discreteL2Norm L M eU0 + |eS0|) * (uHalfDiffBound * τ)) =
          (τ * τ) * (Cg * uHalfDiffBound * κ * (discreteL2Norm L M eU0 + |eS0|)) by ring]
    have h1 := inner_le_quarter_sq (w := eHatU) hprod
    have h2 : (Cg * uHalfDiffBound * κ) ^ 2 * (discreteL2Norm L M eU0 + |eS0|) ^ 2 ≤
        (Cg * uHalfDiffBound * κ) ^ 2 * (2 * ((discreteL2Norm L M eU0) ^ 2 + eS0 ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg (Cg * uHalfDiffBound * κ))
    linarith only [h1, h2,
      show τ * (κ * nG * discreteInner L M (uRefHalf - uRef0) eHatU) =
        (τ * κ * nG) * discreteInner L M (uRefHalf - uRef0) eHatU by ring,
      show (Cg * uHalfDiffBound * κ * (discreteL2Norm L M eU0 + |eS0|)) ^ 2 =
        (Cg * uHalfDiffBound * κ) ^ 2 * (discreteL2Norm L M eU0 + |eS0|) ^ 2 by ring,
      show (Cg * uHalfDiffBound * κ) ^ 2 * (2 * ((discreteL2Norm L M eU0) ^ 2 + eS0 ^ 2)) =
        2 * Cg ^ 2 * uHalfDiffBound ^ 2 * κ ^ 2 * ((discreteL2Norm L M eU0) ^ 2 + eS0 ^ 2) by ring]
  have hy3 : -(τ * discreteInner L M rU1 eHatU) ≤
      Ce1 ^ 2 * (τ ^ 2 + τ * δh) ^ 2 + (1 / 4) * (discreteL2Norm L M eHatU) ^ 2 := by
    have h1 := inner_le_quarter_sq (c := -τ) (v := rU1) (w := eHatU)
      (B := Ce1 * (τ ^ 2 + τ * δh))
      (by rw [abs_neg, abs_of_pos hτ]
          exact (mul_le_mul_of_nonneg_left hrU1 hτ.le).trans_eq
            (show τ * (Ce1 * (τ + δh)) = Ce1 * (τ ^ 2 + τ * δh) by ring))
    linarith only [h1, show (-τ) * discreteInner L M rU1 eHatU =
      -(τ * discreteInner L M rU1 eHatU) by ring,
      show (Ce1 * (τ ^ 2 + τ * δh)) ^ 2 = Ce1 ^ 2 * (τ ^ 2 + τ * δh) ^ 2 by ring]
  have hkg_nn : 0 ≤ (κ * gCurr * τ / 2) * ((discreteL2Norm L M eHatU) ^ 2 +
      (discreteL2Norm L M (eHatU - eU0)) ^ 2) := by positivity
  have hkg_hi : (κ * gCurr * τ / 2) * (discreteL2Norm L M eU0) ^ 2 ≤
      (gUpper * κ / 2) * (discreteL2Norm L M eU0) ^ 2 := by
    have h1 : κ * gCurr * τ ≤ gUpper * κ :=
      (mul_le_of_le_one_right (mul_nonneg hκ0 hgc_nn) hτ1).trans
        ((mul_le_mul_of_nonneg_left hg_hi hκ0).trans_eq (mul_comm _ _))
    exact mul_le_mul_of_nonneg_right (by linarith only [h1]) (sq_nonneg _)
  have hgrad_nn : 0 ≤ τ * (ε ^ 2 * (discreteVecL2Norm L M (discreteGrad L M eHatU)) ^ 2) :=
    by positivity
  have heS_nn : 0 ≤ (4 + 2 * gUpper * κ) * eS0 ^ 2 :=
    mul_nonneg (by linarith [mul_nonneg (hgc_nn.trans hg_hi) hκ0]) (sq_nonneg _)
  linarith only [hpair, hy1, hy2, hy3, hkg_nn, hkg_hi, hgrad_nn, heS_nn]

private lemma predictor_partB_bound
    {L ε κ τ gUpper Cg Mf uHalfDiffBound Ce1 δh : ℝ} {M : ℕ} [NeZero M]
    {F f : ℝ → ℝ} {uCurr uHat uRef0 uRefHalf : ZMod M × ZMod M → ℝ}
    {sCurr sHat sRef0 sRefHalf rS1 : ℝ}
    (hτ : 0 < τ) (hCg : 0 ≤ Cg) (huHalf : 0 ≤ uHalfDiffBound)
    (hpred : IsSESAV1Step L ε κ (τ / 2) M F f uCurr sCurr uHat sHat)
    (hg_hi : savWeight L M F uCurr sCurr ≤ gUpper)
    (hfCurr_l2 : discreteL2Norm L M (fun p ↦ f (uCurr p)) ≤ L * Mf)
    (huHalf_l2 : discreteL2Norm L M (uRefHalf - uRef0) ≤ uHalfDiffBound * τ)
    (hLipF : discreteL2Norm L M
      (savWeight L M F uCurr sCurr • (fun p ↦ f (uCurr p)) -
        savWeight L M F uRef0 sRef0 • (fun p ↦ f (uRef0 p))) ≤
      Cg * (discreteL2Norm L M (uCurr - uRef0) + |sCurr - sRef0|))
    (hrS1 : |rS1| ≤ Ce1 * (τ + δh))
    (hexactS1 : (sRefHalf - sRef0) / (τ / 2) =
      -savWeight L M F uRef0 sRef0 *
        discreteInner L M (fun p ↦ f (uRef0 p)) (discreteTimeDiff (τ / 2) uRefHalf uRef0) + rS1)
    (hτ_pred : τ ≤ 1 / (4 * (2 * Cg * uHalfDiffBound + 1))) :
    let eU0 := uCurr - uRef0
    let eHatU := uHat - uRefHalf
    let eS0 := sCurr - sRef0
    let eHatS := sHat - sRefHalf
    let C5 := 4 * (gUpper * L * Mf) ^ 2
    eHatS ^ 2 ≤ (discreteL2Norm L M eU0) ^ 2 + 5 * eS0 ^ 2 +
      4 * C5 * (discreteL2Norm L M (eHatU - eU0)) ^ 2 +
      4 * Ce1 ^ 2 * (τ ^ 2 + τ * δh) ^ 2 := by
  dsimp only
  let eU0 := uCurr - uRef0; let eHatU := uHat - uRefHalf
  let eS0 := sCurr - sRef0; let eHatS := sHat - sRefHalf
  let gCurr := savWeight L M F uCurr sCurr; let gRef0 := savWeight L M F uRef0 sRef0
  let fCurr := fun p ↦ f (uCurr p); let fRef0 := fun p ↦ f (uRef0 p)
  let C2 := 2 * Cg * uHalfDiffBound + 1; let C5 := 4 * (gUpper * L * Mf) ^ 2
  have hgc_nn : 0 ≤ gCurr := (savWeight_pos L M F uCurr sCurr).le
  have hhalf_ne : τ / 2 ≠ 0 := (half_pos hτ).ne'
  have hsHat_eq : sHat - sCurr = -gCurr * discreteInner L M fCurr (uHat - uCurr) := by
    have h := ((isSESAV1Step_iff_var (half_pos hτ)).mp hpred).2
    change sHat = sCurr - gCurr * discreteInner L M fCurr (uHat - uCurr) at h
    linarith only [h]
  have hsRef_eq : sRefHalf - sRef0 =
      -gRef0 * discreteInner L M fRef0 (uRefHalf - uRef0) + (τ / 2) * rS1 := by
    have hm := (div_eq_iff hhalf_ne).mp hexactS1
    have hsub_t : (τ / 2) • discreteTimeDiff (τ / 2) uRefHalf uRef0 = uRefHalf - uRef0 := by
      ext p; simp only [Pi.smul_apply, Pi.sub_apply, discreteTimeDiff_apply, smul_eq_mul,
        mul_div_cancel₀ _ hhalf_ne]
    rw [hm, show (-gRef0 * discreteInner L M fRef0 (discreteTimeDiff (τ / 2) uRefHalf uRef0) +
        rS1) * (τ / 2) = -gRef0 * ((τ / 2) * discreteInner L M fRef0
          (discreteTimeDiff (τ / 2) uRefHalf uRef0)) + (τ / 2) * rS1 by ring,
      ← discreteInner_smul_right, hsub_t]
  have heqS : eHatS - eS0 =
      discreteInner L M (gRef0 • fRef0 - gCurr • fCurr) (uRefHalf - uRef0) -
        gCurr * discreteInner L M fCurr (eHatU - eU0) - (τ / 2) * rS1 := by
    have hin_split : discreteInner L M fCurr (uHat - uCurr) =
        discreteInner L M fCurr (eHatU - eU0) + discreteInner L M fCurr (uRefHalf - uRef0) := by
      rw [← discreteInner_add_right]; congr 1; ext p
      simp only [eHatU, eU0, Pi.add_apply, Pi.sub_apply]; ring
    rw [show eHatS - eS0 = (sHat - sCurr) - (sRefHalf - sRef0) by dsimp only [eHatS, eS0]; ring,
      hsHat_eq, hsRef_eq, hin_split, discreteInner_sub_left, discreteInner_smul_left,
      discreteInner_smul_left]; ring
  have hpair := congrArg (fun x ↦ 2 * eHatS * x) heqS
  rw [show 2 * eHatS * (eHatS - eS0) = eHatS ^ 2 - eS0 ^ 2 + (eHatS - eS0) ^ 2 by ring,
    mul_sub, mul_sub] at hpair
  have hb1 : 2 * eHatS * discreteInner L M (gRef0 • fRef0 - gCurr • fCurr) (uRefHalf - uRef0) ≤
      C2 * τ * ((discreteL2Norm L M eU0) ^ 2 + eS0 ^ 2 + eHatS ^ 2) := by
    have h1 := two_mul_scalar_inner_le (a := eHatS) (c := 1)
      (v := gRef0 • fRef0 - gCurr • fCurr) (w := uRefHalf - uRef0)
      (B := Cg * (discreteL2Norm L M eU0 + |eS0|) * (uHalfDiffBound * τ))
      (by rw [abs_one, one_mul, ← neg_sub (gCurr • fCurr), discreteL2Norm_neg]
          exact mul_le_mul hLipF huHalf_l2 (discreteL2Norm_nonneg L M _)
            (mul_nonneg hCg (add_nonneg (discreteL2Norm_nonneg L M _) (abs_nonneg _))))
    have hy : 2 * |eHatS| * (discreteL2Norm L M eU0 + |eS0|) ≤
        (discreteL2Norm L M eU0) ^ 2 + eS0 ^ 2 + 2 * eHatS ^ 2 := by
      have s1 := sq_nonneg (|eHatS| - discreteL2Norm L M eU0)
      have s2 := sq_nonneg (|eHatS| - |eS0|)
      have a1 := sq_abs eHatS; have a2 := sq_abs eS0
      nlinarith only [s1, s2, a1, a2]
    have hm := mul_le_mul_of_nonneg_left hy (mul_nonneg (mul_nonneg hCg huHalf) hτ.le)
    have hnn1 := mul_nonneg (mul_nonneg (mul_nonneg hCg huHalf) hτ.le)
      (add_nonneg (sq_nonneg (discreteL2Norm L M eU0)) (sq_nonneg eS0))
    have hnn2 : 0 ≤ τ * ((discreteL2Norm L M eU0) ^ 2 + eS0 ^ 2 + eHatS ^ 2) :=
      mul_nonneg hτ.le (by positivity)
    dsimp only [C2]; rw [one_mul] at h1
    linarith only [h1, hm, hnn1, hnn2,
      show 2 * |eHatS| * (Cg * (discreteL2Norm L M eU0 + |eS0|) * (uHalfDiffBound * τ)) =
        (Cg * uHalfDiffBound * τ) * (2 * |eHatS| * (discreteL2Norm L M eU0 + |eS0|)) by ring]
  have hb2 : -(2 * eHatS * (gCurr * discreteInner L M fCurr (eHatU - eU0))) ≤
      (1 / 4) * eHatS ^ 2 + C5 * (discreteL2Norm L M (eHatU - eU0)) ^ 2 := by
    have h1 := two_mul_scalar_inner_le (a := eHatS) (c := -gCurr) (v := fCurr) (w := eHatU - eU0)
      (B := (gUpper * L * Mf) * discreteL2Norm L M (eHatU - eU0))
      (by rw [abs_neg, abs_of_nonneg hgc_nn, ← mul_assoc]
          exact (mul_le_mul_of_nonneg_right
            (mul_le_mul hg_hi hfCurr_l2 (discreteL2Norm_nonneg L M _) (hgc_nn.trans hg_hi))
            (discreteL2Norm_nonneg L M _)).trans_eq (by ring))
    have hy := sq_nonneg
      ((1 / 2) * |eHatS| - 2 * (gUpper * L * Mf) * discreteL2Norm L M (eHatU - eU0))
    have hab := sq_abs eHatS
    dsimp only [C5]; nlinarith only [h1, hy, hab]
  have hb3 : -(2 * eHatS * ((τ / 2) * rS1)) ≤
      (1 / 4) * eHatS ^ 2 + Ce1 ^ 2 * (τ ^ 2 + τ * δh) ^ 2 := by
    have h1 : -(2 * eHatS * ((τ / 2) * rS1)) ≤ |eHatS| * (τ * |rS1|) := by
      rw [show -(2 * eHatS * ((τ / 2) * rS1)) = -(eHatS * (τ * rS1)) by ring]
      exact (le_abs_self _).trans_eq (by rw [abs_neg, abs_mul, abs_mul, abs_of_pos hτ])
    have hsq : (τ * |rS1|) ^ 2 ≤ Ce1 ^ 2 * (τ ^ 2 + τ * δh) ^ 2 := by
      have hm := (mul_le_mul_of_nonneg_left hrS1 hτ.le).trans_eq
        (show τ * (Ce1 * (τ + δh)) = Ce1 * (τ ^ 2 + τ * δh) by ring)
      exact (pow_le_pow_left₀ (by positivity) hm 2).trans_eq (by ring)
    have hy := sq_nonneg ((1 / 2) * |eHatS| - τ * |rS1|); have hab := sq_abs eHatS
    nlinarith only [h1, hsq, hy, hab]
  have hC2_pos : 0 < C2 := by dsimp only [C2]; positivity
  have h2C2τ : 2 * C2 * τ ≤ 1 / 2 := by
    change τ ≤ 1 / (4 * C2) at hτ_pred
    have h := (le_div_iff₀ (mul_pos (by norm_num) hC2_pos)).mp hτ_pred
    linarith only [h]
  have hcomb : (1 - 2 * C2 * τ) * eHatS ^ 2 ≤
      2 * eS0 ^ 2 + 2 * C2 * τ * ((discreteL2Norm L M eU0) ^ 2 + eS0 ^ 2) +
        2 * C5 * (discreteL2Norm L M (eHatU - eU0)) ^ 2 +
        2 * Ce1 ^ 2 * (τ ^ 2 + τ * δh) ^ 2 := by
    linarith only [hpair, hb1, hb2, hb3, sq_nonneg (eHatS - eS0)]
  linarith only [hcomb,
    mul_le_mul_of_nonneg_right (by linarith only [h2C2τ] : 1 / 2 ≤ 1 - 2 * C2 * τ)
      (sq_nonneg eHatS),
    mul_le_mul_of_nonneg_right h2C2τ
      (add_nonneg (sq_nonneg (discreteL2Norm L M eU0)) (sq_nonneg eS0))]

/-- **Step-level half-step predictor error estimate**:
reusable across both fully discrete PDE convergence ($\delta_h = h^2$) and semidiscrete ODE
convergence ($\delta_h = 0$). Under $0 \le \kappa$, $0 < \tau \le 1$, and
$\tau \le (4 (2 C_g u_{\mathrm{half}} + 1))^{-1}$, the half-step predictor error satisfies
$$\|\widehat{e}_u^{n+1/2}\|^2 + |\widehat{e}_s^{n+1/2}|^2
  \le \widehat{C} (\|e_u^n\|^2 + |e_s^n|^2)
    + \widehat{C} C_{e,1}^2 (\tau^2 + \tau \delta_h)^2.$$ -/
theorem sESAV2_predictor_step_error_bound
    {L ε κ τ gUpper Cg Mf uHalfDiffBound Ce1 δh : ℝ} {M : ℕ} [NeZero M]
    {F f : ℝ → ℝ} {uCurr uHat uRef0 uRefHalf rU1 : ZMod M × ZMod M → ℝ}
    {sCurr sHat sRef0 sRefHalf rS1 : ℝ}
    (hκ0 : 0 ≤ κ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hCg : 0 ≤ Cg) (huHalf : 0 ≤ uHalfDiffBound)
    (hpred : IsSESAV1Step L ε κ (τ / 2) M F f uCurr sCurr uHat sHat)
    (hg_hi : savWeight L M F uCurr sCurr ≤ gUpper)
    (hfCurr_l2 : discreteL2Norm L M (fun p ↦ f (uCurr p)) ≤ L * Mf)
    (huHalf_l2 : discreteL2Norm L M (uRefHalf - uRef0) ≤ uHalfDiffBound * τ)
    (hLipG : |savWeight L M F uCurr sCurr - savWeight L M F uRef0 sRef0| ≤
      Cg * (discreteL2Norm L M (uCurr - uRef0) + |sCurr - sRef0|))
    (hLipF : discreteL2Norm L M
      (savWeight L M F uCurr sCurr • (fun p ↦ f (uCurr p)) -
        savWeight L M F uRef0 sRef0 • (fun p ↦ f (uRef0 p))) ≤
      Cg * (discreteL2Norm L M (uCurr - uRef0) + |sCurr - sRef0|))
    (hrU1 : discreteL2Norm L M rU1 ≤ Ce1 * (τ + δh))
    (hrS1 : |rS1| ≤ Ce1 * (τ + δh))
    (hexactU1 : discreteTimeDiff (τ / 2) uRefHalf uRef0 =
      ε ^ 2 • discreteLaplacian L M uRefHalf +
        savWeight L M F uRef0 sRef0 • (fun p ↦ f (uRef0 p)) -
        (κ * savWeight L M F uRef0 sRef0) • (uRefHalf - uRef0) + rU1)
    (hexactS1 : (sRefHalf - sRef0) / (τ / 2) =
      -savWeight L M F uRef0 sRef0 *
        discreteInner L M (fun p ↦ f (uRef0 p)) (discreteTimeDiff (τ / 2) uRefHalf uRef0) + rS1)
    (hτ_pred : τ ≤ 1 / (4 * (2 * Cg * uHalfDiffBound + 1))) :
    let cA := 4 + 2 * gUpper * κ + 8 * Cg ^ 2 + 8 * Cg ^ 2 * uHalfDiffBound ^ 2 * κ ^ 2
    let C5 := 4 * (gUpper * L * Mf) ^ 2
    let Chat := (C5 + 1) * cA + 5
    (discreteL2Norm L M (uHat - uRefHalf)) ^ 2 + (sHat - sRefHalf) ^ 2 ≤
      Chat * ((discreteL2Norm L M (uCurr - uRef0)) ^ 2 + (sCurr - sRef0) ^ 2) +
        Chat * Ce1 ^ 2 * (τ ^ 2 + τ * δh) ^ 2 := by
  dsimp only
  let cA := 4 + 2 * gUpper * κ + 8 * Cg ^ 2 + 8 * Cg ^ 2 * uHalfDiffBound ^ 2 * κ ^ 2
  let C5 := 4 * (gUpper * L * Mf) ^ 2
  let Chat := (C5 + 1) * cA + 5
  have hA := predictor_partA_bound hκ0 hτ hτ1 hCg huHalf hpred hg_hi huHalf_l2 hLipG
    hLipF hrU1 hexactU1
  have hB := predictor_partB_bound hτ hCg huHalf hpred hg_hi hfCurr_l2 huHalf_l2
    hLipF hrS1 hexactS1 hτ_pred
  have hC5_nn : 0 ≤ C5 := by dsimp only [C5]; positivity
  have hcA_ge4 : 4 ≤ cA := by
    have hgU_nn : 0 ≤ gUpper := (savWeight_pos L M F uCurr sCurr).le.trans hg_hi
    dsimp only [cA]; linarith [mul_nonneg hgU_nn hκ0, sq_nonneg Cg,
      mul_nonneg (mul_nonneg (sq_nonneg Cg) (sq_nonneg uHalfDiffBound)) (sq_nonneg κ)]
  have hmulA := mul_le_mul_of_nonneg_left hA (by linarith only [hC5_nn] : 0 ≤ C5 + 1)
  have hCe_coeff : 4 * (C5 + 1) + 4 ≤ Chat := by
    change 4 * (C5 + 1) + 4 ≤ (C5 + 1) * cA + 5; nlinarith only [hcA_ge4, hC5_nn]
  have hCe_term := (mul_le_mul_of_nonneg_right hCe_coeff
    (by positivity : 0 ≤ Ce1 ^ 2 * (τ ^ 2 + τ * δh) ^ 2)).trans_eq
    (show Chat * (Ce1 ^ 2 * (τ ^ 2 + τ * δh) ^ 2) = Chat * Ce1 ^ 2 * (τ ^ 2 + τ * δh) ^ 2 by ring)
  change _ ≤ ((C5 + 1) * cA + 5) * _ + Chat * Ce1 ^ 2 * _
  linarith only [hmulA, hB, hCe_term,
    mul_nonneg hC5_nn (sq_nonneg (discreteL2Norm L M (uHat - uRefHalf))),
    sq_nonneg (discreteL2Norm L M ((uHat - uRefHalf) - (uCurr - uRef0))),
    sq_nonneg (discreteL2Norm L M (uCurr - uRef0))]

private lemma abs_sub_le_of_hasDerivAt_Icc_pred {g g' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ r ∈ Set.Icc a b, HasDerivAt g (g' r) r) (hC : ∀ r ∈ Set.Icc a b, |g' r| ≤ C) :
    |g b - g a| ≤ C * (b - a) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr ↦ (hd r hr).hasDerivWithinAt)
    (fun r hr ↦ by simpa only [Real.norm_eq_abs] using hC r hr)
    (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h

/-- **Rollout-level half-step predictor error bound (Lemma 6, convex open-domain version)**:
suppose $\mathrm{meshStep}(L, M) \le \mathrm{initMeshThreshold}(L, \varepsilon, F,
u_{\mathrm{init}})$ and $\|u^n\|_\infty \le \beta$ at $t_n = n \tau$ with
$t_{n+1/2} = n \tau + \tau / 2 \le T$.
There exist $\tau_0 > 0$, $\widehat{C} > 0$, and $C_e > 0$ independent of $M$, $\tau$, and $n$ such
that whenever $0 < \tau \le \tau_0$,
$$\|\widehat{e}_u^{n+1/2}\|^2 + |\widehat{e}_s^{n+1/2}|^2
  \le \widehat{C} (\|e_u^n\|^2 + |e_s^n|^2)
    + \widehat{C} C_e^2 (\tau^2 + \tau h^2)^2.$$ -/
theorem sESAV2_predictor_error_bound_on_open
    {L T ε β κ : ℝ} {U : Set ℝ} {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {uExact : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T)
    (hU_conv : Convex ℝ U) (hU_open : IsOpen U) (hU_sub : Set.Icc (-β) β ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) (hFf : ∀ x ∈ U, HasDerivAt F (-f x) x)
    (hmbp : SatisfiesMBPCondition β f) (hκ0 : 0 ≤ κ)
    (huInit_c4 : ContDiff ℝ 4 uInit) (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hsol : IsClassicalAllenCahnSolution L T ε f uInit uExact)
    (hu_reg : ContDiff ℝ 4 (Function.uncurry uExact))
    (hu_mem : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, uExact t p ∈ U) :
    ∃ τ₀ > 0, ∃ Chat > 0, ∃ Ce > 0, ∀ (M : ℕ) [NeZero M], ∀ τ : ℝ,
      0 < τ → τ ≤ τ₀ → meshStep L M ≤ initMeshThreshold L ε F uInit →
        ∀ u : ℕ → ZMod M × ZMod M → ℝ, ∀ s : ℕ → ℝ,
          ∀ uHat : ℕ → ZMod M × ZMod M → ℝ, ∀ sHat : ℕ → ℝ,
            IsSESAV2Rollout L ε κ τ M F f (gridRestrict L M uInit) u s uHat sHat →
              ∀ n : ℕ, (n : ℝ) * τ + τ / 2 ≤ T → ‖u n‖ ≤ β →
                let tn := (n : ℝ) * τ
                let tHalf := tn + τ / 2
                let eu := u n - gridRestrict L M (uExact tn)
                let es := s n - allenCahnPotentialEnergy L F (uExact tn)
                let eHatU := uHat n - gridRestrict L M (uExact tHalf)
                let eHatS := sHat n - allenCahnPotentialEnergy L F (uExact tHalf)
                (discreteL2Norm L M eHatU) ^ 2 + eHatS ^ 2 ≤
                  Chat * ((discreteL2Norm L M eu) ^ 2 + es ^ 2) +
                    Chat * Ce ^ 2 * (τ ^ 2 + τ * (meshStep L M) ^ 2) ^ 2 := by
  have hper_init : IsPeriodic2D L uInit := by
    simpa only [funext hsol.init] using hsol.periodic 0 ⟨le_rfl, hT.le⟩
  have hF_c2_U := contDiffAt_two_F_of_contDiffOn_one_f hU_open
    (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) hFf
  have hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x := fun x hx ↦ hF_c2_U x (hU_sub hx)
  have hF_cont : ContinuousOn F (Set.Icc (-β) β) :=
    fun x hx ↦ (hF_reg x hx).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn f (Set.Icc (-β) β) := fun x hx ↦
    ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (hU_open.mem_nhds (hU_sub hx))).continuousAt.continuousWithinAt
  obtain ⟨Ce, hCe_pos, htrunc_step⟩ :=
    exists_firstOrderStep_truncation_bound_on_open (L := L) (T := T) (ε := ε) (κ := κ)
      hL hT hU_open hf hFf hsol hu_reg hu_mem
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
  let B_ut := |fderiv ℝ Ufn q₀ (1, (0, 0))|
  let gUpper := savWeightUpperBound L ε β F uInit
  let Cg := savNonlinearLipschitzConst L β F f (allenCahnEnergy L ε F uInit + 1) gUpper
  let Mf := supNormIcc β f
  let uHalfDiffBound := L * B_ut / 2
  let cA := 4 + 2 * gUpper * κ + 8 * Cg ^ 2 + 8 * Cg ^ 2 * uHalfDiffBound ^ 2 * κ ^ 2
  let C5 := 4 * (gUpper * L * Mf) ^ 2
  let Chat := (C5 + 1) * cA + 5
  have hCg_pos : 0 < Cg := savNonlinearLipschitzConst_pos _ _ _ _ _ _
  have huHalf_nn : 0 ≤ uHalfDiffBound := by dsimp only [uHalfDiffBound, B_ut]; positivity
  let τ₀ := min 1 (1 / (4 * (2 * Cg * uHalfDiffBound + 1)))
  have hChat_pos : 0 < Chat := by
    have : 0 < gUpper := savWeightUpperBound_pos L ε β F uInit
    have : 0 < cA := by dsimp only [cA]; positivity
    have : 0 ≤ C5 := by dsimp only [C5]; positivity
    dsimp only [Chat]; positivity
  refine ⟨τ₀, lt_min zero_lt_one (by positivity), Chat, hChat_pos, Ce, hCe_pos,
    fun M _ τ hτ hτ_le hM_le u s uHat sHat hroll n htHalf hu_n ↦ ?_⟩
  dsimp only
  let tn := (n : ℝ) * τ; let tHalf := tn + τ / 2
  have htn_mem : tn ∈ Set.Icc 0 T := ⟨by positivity, by linarith⟩
  have happrox := (satisfiesInitMeshApprox_of_meshStep_le hL huInit_c4 hper_init
    (contDiff_comp_of_contDiffAt_Icc (huInit_c4.of_le (by norm_cast)) hInit_bound hF_reg)
    hM_le).1
  have hs_n := s_le_discreteAllenCahnEnergy_of_isSESAV2Rollout hτ hroll n
  have hg_hi : savWeight L M F (u n) (s n) ≤ gUpper := by
    have hpot_ge : -potentialLowerBound L β F ≤ discretePotentialEnergy L M F (u n) := by
      rw [potentialLowerBound_def]; exact discretePotentialEnergy_ge_neg hF_cont hu_n
    rw [savWeight_eq_exp_sub, show gUpper = savWeightUpperBound L ε β F uInit from rfl,
      savWeightUpperBound_def]
    exact Real.exp_le_exp.mpr (by linarith)
  have hLip := savWeight_and_reaction_lipschitz_along_exact_on_open hL hU_conv hU_open hU_sub
    (hf.of_le (by norm_num)) hFf hmbp huInit_c4 hInit_bound hsol hu_mem hM_le htn_mem hu_n hs_n
  have hfCurr_l2 : discreteL2Norm L M (fun p ↦ f (u n p)) ≤ L * Mf :=
    (discreteL2Norm_le_mul_norm hL.le _).trans (mul_le_mul_of_nonneg_left
      (norm_grid_le_iff.mpr fun p ↦ abs_le_supNormIcc hf_cont
        (abs_le.mp ((abs_apply_le_norm (u n) p).trans hu_n))) hL.le)
  have huHalf_l2 : discreteL2Norm L M
      (gridRestrict L M (uExact tHalf) - gridRestrict L M (uExact tn)) ≤
      uHalfDiffBound * τ := by
    have hgp_mem : ∀ p : ZMod M × ZMod M, gridPoint L M p ∈ Set.Icc 0 L ×ˢ Set.Icc 0 L :=
      fun p ↦ ⟨⟨by rw [gridPoint_fst]; exact mul_nonneg (Nat.cast_nonneg _) (meshStep_nonneg hL.le),
        by rw [gridPoint_fst]
           exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p.1.val_lt.le)
             (meshStep_nonneg hL.le)).trans_eq (mul_meshStep L M)⟩,
        ⟨by rw [gridPoint_snd]; exact mul_nonneg (Nat.cast_nonneg _) (meshStep_nonneg hL.le),
          by rw [gridPoint_snd]
             exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p.2.val_lt.le)
               (meshStep_nonneg hL.le)).trans_eq (mul_meshStep L M)⟩⟩
    have hsup : ‖gridRestrict L M (uExact tHalf) - gridRestrict L M (uExact tn)‖ ≤
        B_ut * (τ / 2) := norm_grid_le_iff.mpr fun p ↦ by
      rw [Pi.sub_apply, gridRestrict_apply, gridRestrict_apply]
      have hd_sub := abs_sub_le_of_hasDerivAt_Icc_pred
        (by dsimp only [tHalf]; linarith : tn ≤ tHalf)
        (fun r _ ↦ hderiv_Ufn r (gridPoint L M p))
        (fun r hr ↦ hq₀ ⟨⟨htn_mem.1.trans hr.1, hr.2.trans htHalf⟩, hgp_mem p⟩)
      simpa only [Ufn, Function.uncurry_apply_pair, tHalf, add_sub_cancel_left] using hd_sub
    exact ((discreteL2Norm_le_mul_norm hL.le _).trans
      (mul_le_mul_of_nonneg_left hsup hL.le)).trans_eq (by dsimp only [uHalfDiffBound]; ring)
  obtain ⟨hrU1_raw, hrS1_raw⟩ := htrunc_step M tn (τ / 2) htn_mem.1 (half_pos hτ) htHalf
  have hhalf_le : Ce * (τ / 2 + (meshStep L M) ^ 2) ≤ Ce * (τ + (meshStep L M) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hCe_pos.le
  exact sESAV2_predictor_step_error_bound (gUpper := gUpper) (Cg := Cg) (Mf := Mf)
    (uHalfDiffBound := uHalfDiffBound) (Ce1 := Ce) (δh := (meshStep L M) ^ 2)
    (rU1 := firstOrderStepTruncU L ε κ M F f uExact tn (τ / 2))
    (rS1 := firstOrderStepTruncS L M F f uExact tn (τ / 2))
    hκ0 hτ (hτ_le.trans (min_le_left _ _)) hCg_pos.le huHalf_nn
    (hroll.step n).predictor hg_hi hfCurr_l2 huHalf_l2 hLip.1 hLip.2
    (hrU1_raw.trans hhalf_le) (hrS1_raw.trans hhalf_le)
    (firstOrderStep_exact_eqU L ε κ M F f uExact tn (τ / 2))
    (firstOrderStep_exact_eqS L M F f uExact tn (τ / 2)) (hτ_le.trans (min_le_right _ _))

/-- **Rollout-level half-step predictor error bound (Lemma 6)** for globally $C^2$ reactions $f$
with $F' = -f$ on $\mathbb{R}$. -/
theorem sESAV2_predictor_error_bound
    {L T ε β κ : ℝ} {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {uExact : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T)
    (hf : ContDiff ℝ 2 f) (hFf : ∀ x : ℝ, HasDerivAt F (-f x) x)
    (hmbp : SatisfiesMBPCondition β f) (hκ0 : 0 ≤ κ)
    (huInit_c4 : ContDiff ℝ 4 uInit) (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hsol : IsClassicalAllenCahnSolution L T ε f uInit uExact)
    (hu_reg : ContDiff ℝ 4 (Function.uncurry uExact)) :
    ∃ τ₀ > 0, ∃ Chat > 0, ∃ Ce > 0, ∀ (M : ℕ) [NeZero M], ∀ τ : ℝ,
      0 < τ → τ ≤ τ₀ → meshStep L M ≤ initMeshThreshold L ε F uInit →
        ∀ u : ℕ → ZMod M × ZMod M → ℝ, ∀ s : ℕ → ℝ,
          ∀ uHat : ℕ → ZMod M × ZMod M → ℝ, ∀ sHat : ℕ → ℝ,
            IsSESAV2Rollout L ε κ τ M F f (gridRestrict L M uInit) u s uHat sHat →
              ∀ n : ℕ, (n : ℝ) * τ + τ / 2 ≤ T → ‖u n‖ ≤ β →
                let tn := (n : ℝ) * τ
                let tHalf := tn + τ / 2
                let eu := u n - gridRestrict L M (uExact tn)
                let es := s n - allenCahnPotentialEnergy L F (uExact tn)
                let eHatU := uHat n - gridRestrict L M (uExact tHalf)
                let eHatS := sHat n - allenCahnPotentialEnergy L F (uExact tHalf)
                (discreteL2Norm L M eHatU) ^ 2 + eHatS ^ 2 ≤
                  Chat * ((discreteL2Norm L M eu) ^ 2 + es ^ 2) +
                    Chat * Ce ^ 2 * (τ ^ 2 + τ * (meshStep L M) ^ 2) ^ 2 :=
  sESAV2_predictor_error_bound_on_open hL hT convex_univ isOpen_univ (Set.subset_univ _)
    hf.contDiffOn (fun x _ ↦ hFf x) hmbp hκ0 huInit_c4 hInit_bound hsol hu_reg
    (fun _ _ _ ↦ trivial)

end PredictorError

/-! ### 2. Crank–Nicolson Corrector Error-Energy and Discrete Gronwall Driver -/

section CrankNicolsonErrorDriver

private lemma two_tau_inner_le_six_sq {L τ c B : ℝ} {M : ℕ} [NeZero M]
    {v w : ZMod M × ZMod M → ℝ} (hτ : 0 ≤ τ) (hv : |c| * discreteL2Norm L M v ≤ B) :
    2 * τ * (c * discreteInner L M v w) ≤
      6 * τ * B ^ 2 + (1 / 6) * τ * (discreteL2Norm L M w) ^ 2 := by
  have h1 : c * discreteInner L M v w ≤ B * discreteL2Norm L M w := by
    refine (le_abs_self _).trans ((abs_mul c _).trans_le ?_)
    exact (mul_le_mul_of_nonneg_left (abs_discreteInner_le L M v w) (abs_nonneg c)).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hv
        (discreteL2Norm_nonneg L M w)))
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hτ)
  have hy := mul_le_mul_of_nonneg_left (sq_nonneg (6 * B - discreteL2Norm L M w)) hτ
  linarith only [h2, hy, show τ * (6 * B - discreteL2Norm L M w) ^ 2 =
    6 * (6 * τ * B ^ 2 + (1 / 6) * τ * (discreteL2Norm L M w) ^ 2 -
      2 * τ * (B * discreteL2Norm L M w)) by ring]

private lemma two_tau_eS_inner_le {L τ eS c B : ℝ} {M : ℕ} [NeZero M]
    {v w : ZMod M × ZMod M → ℝ} (hτ : 0 ≤ τ)
    (hv : |c| * (discreteL2Norm L M v * discreteL2Norm L M w) ≤ B) :
    2 * τ * eS * (c * discreteInner L M v w) ≤ 2 * τ * |eS| * B := by
  have h1 := two_mul_scalar_inner_le (a := τ * eS) hv
  rw [abs_mul, abs_of_nonneg hτ] at h1
  linarith only [h1, show 2 * (τ * eS) * (c * discreteInner L M v w) =
    2 * τ * eS * (c * discreteInner L M v w) by ring,
    show 2 * (τ * |eS|) * B = 2 * τ * |eS| * B by ring]

private lemma cnStep_partA_bound
    {L ε κ τ gLower gUpper Cg uMidRefBound : ℝ} {M : ℕ} [NeZero M]
    {eU0 eU1 eHatU rU2 nF midRefErr : ZMod M × ZMod M → ℝ}
    {eHatS nG gHat : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 < τ) (hgL : 0 ≤ gLower)
    (hg_lo : gLower ≤ gHat) (hg_hi : gHat ≤ gUpper) (hCg : 0 ≤ Cg)
    (hmidRef_l2 : discreteL2Norm L M midRefErr ≤ uMidRefBound)
    (hLipG : |nG| ≤ Cg * (discreteL2Norm L M eHatU + |eHatS|))
    (hLipF : discreteL2Norm L M nF ≤ Cg * (discreteL2Norm L M eHatU + |eHatS|))
    (heqU : discreteTimeDiff τ eU1 eU0 =
      ε ^ 2 • discreteLaplacian L M (discreteMidpoint eU1 eU0) + nF +
        (κ * nG) • midRefErr - (κ * gHat) • (discreteMidpoint eU1 eU0 - eHatU) - rU2) :
    let dU := discreteTimeDiff τ eU1 eU0
    gLower * κ * ((discreteL2Norm L M eU1) ^ 2 - (discreteL2Norm L M eU0) ^ 2) +
      ε ^ 2 * ((discreteVecL2Norm L M (discreteGrad L M eU1)) ^ 2 -
        (discreteVecL2Norm L M (discreteGrad L M eU0)) ^ 2) +
      (7 / 6) * τ * (discreteL2Norm L M dU) ^ 2 ≤
      (12 * Cg ^ 2 + 12 * (κ * Cg * uMidRefBound) ^ 2 + 12 * (gUpper * κ) ^ 2) * τ *
        ((discreteL2Norm L M eHatU) ^ 2 + eHatS ^ 2) +
      18 * (gUpper * κ) ^ 2 * τ * (discreteL2Norm L M eU0) ^ 2 +
      6 * τ * (discreteL2Norm L M rU2) ^ 2 := by
  dsimp only
  let dU := discreteTimeDiff τ eU1 eU0
  have hgHat_nn : 0 ≤ gHat := hgL.trans hg_lo
  have hgU_nn : 0 ≤ gUpper := hgHat_nn.trans hg_hi
  have heU_sub : eU1 - eU0 = τ • dU := by
    ext p; simp only [dU, Pi.sub_apply, Pi.smul_apply, discreteTimeDiff_apply, smul_eq_mul,
      mul_div_cancel₀ _ hτ.ne']
  have hpair := congrArg (fun v ↦ 2 * τ * discreteInner L M v dU) heqU
  rw [discreteInner_self_eq_sq, discreteInner_sub_left, discreteInner_sub_left,
    discreteInner_add_left, discreteInner_add_left, discreteInner_smul_left,
    discreteInner_smul_left, discreteInner_smul_left] at hpair
  have hlap : 2 * τ * (ε ^ 2 * discreteInner L M
        (discreteLaplacian L M (discreteMidpoint eU1 eU0)) dU) =
      -ε ^ 2 * ((discreteVecL2Norm L M (discreteGrad L M eU1)) ^ 2 -
        (discreteVecL2Norm L M (discreteGrad L M eU0)) ^ 2) := by
    have hpol := discreteInner_discreteLaplacian_midpoint_sub L M eU1 eU0
    rw [heU_sub, discreteInner_smul_right] at hpol
    rw [show 2 * τ * (ε ^ 2 * discreteInner L M
        (discreteLaplacian L M (discreteMidpoint eU1 eU0)) dU) =
      2 * ε ^ 2 * (τ * discreteInner L M
        (discreteLaplacian L M (discreteMidpoint eU1 eU0)) dU) by ring, hpol]; ring
  have hstab_split : 2 * τ * (κ * gHat * discreteInner L M (discreteMidpoint eU1 eU0 - eHatU) dU) =
      κ * gHat * (discreteL2Norm L M (eU1 - eU0)) ^ 2 -
        2 * τ * (κ * gHat * discreteInner L M (eHatU - eU0) dU) := by
    have hmid : discreteMidpoint eU1 eU0 - eHatU = (1 / 2 : ℝ) • (eU1 - eU0) - (eHatU - eU0) := by
      ext p; simp only [Pi.sub_apply, Pi.smul_apply, discreteMidpoint_apply, smul_eq_mul]; ring
    have hsq_u : τ * discreteInner L M (eU1 - eU0) dU = (discreteL2Norm L M (eU1 - eU0)) ^ 2 := by
      rw [heU_sub, discreteInner_smul_left, discreteInner_self_eq_sq, discreteL2Norm_smul,
        abs_of_pos hτ, mul_pow]; ring
    rw [hmid, discreteInner_sub_left, discreteInner_smul_left, ← hsq_u]; ring
  have hstab_lo : gLower * κ * ((discreteL2Norm L M eU1) ^ 2 - (discreteL2Norm L M eU0) ^ 2 -
        2 * τ * discreteInner L M eU0 dU) ≤
      κ * gHat * (discreteL2Norm L M (eU1 - eU0)) ^ 2 := by
    have hpol := two_mul_discreteInner_sub_left L M eU1 eU0
    have hsub1 : discreteInner L M (eU1 - eU0) eU1 =
        (discreteL2Norm L M (eU1 - eU0)) ^ 2 + τ * discreteInner L M eU0 dU := by
      rw [show discreteInner L M (eU1 - eU0) eU1 =
        (discreteL2Norm L M (eU1 - eU0)) ^ 2 + discreteInner L M (eU1 - eU0) eU0 by
          rw [← discreteInner_self_eq_sq, ← discreteInner_add_right, sub_add_cancel],
        heU_sub, discreteInner_smul_left, discreteInner_comm]
    rw [show (discreteL2Norm L M eU1) ^ 2 - (discreteL2Norm L M eU0) ^ 2 -
        2 * τ * discreteInner L M eU0 dU = (discreteL2Norm L M (eU1 - eU0)) ^ 2 by
      linarith only [hpol, hsub1]]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_left hg_lo hκ]) (sq_nonneg _)
  rw [mul_sub (2 * τ), mul_sub (2 * τ), mul_add (2 * τ), mul_add (2 * τ), hlap,
    hstab_split] at hpair
  have hhat_sq := norm_add_abs_sq_le L eHatU eHatS
  have hy_d : 2 * τ * discreteInner L M nF dU ≤
      12 * Cg ^ 2 * τ * ((discreteL2Norm L M eHatU) ^ 2 + eHatS ^ 2) +
        (1 / 6) * τ * (discreteL2Norm L M dU) ^ 2 := by
    have h1 := two_tau_inner_le_six_sq (L := L) (c := 1) (v := nF) (w := dU)
      (B := Cg * (discreteL2Norm L M eHatU + |eHatS|)) hτ.le
      (by rw [abs_one, one_mul]; exact hLipF)
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hhat_sq (sq_nonneg Cg)) (by positivity : 0 ≤ 6 * τ)
    rw [one_mul] at h1
    linarith only [h1, h2, show 6 * τ * (Cg * (discreteL2Norm L M eHatU + |eHatS|)) ^ 2 =
      6 * τ * (Cg ^ 2 * (discreteL2Norm L M eHatU + |eHatS|) ^ 2) by ring,
      show 6 * τ * (Cg ^ 2 * (2 * ((discreteL2Norm L M eHatU) ^ 2 + eHatS ^ 2))) =
        12 * Cg ^ 2 * τ * ((discreteL2Norm L M eHatU) ^ 2 + eHatS ^ 2) by ring]
  have hy_e : 2 * τ * (κ * nG * discreteInner L M midRefErr dU) ≤
      12 * (κ * Cg * uMidRefBound) ^ 2 * τ * ((discreteL2Norm L M eHatU) ^ 2 + eHatS ^ 2) +
        (1 / 6) * τ * (discreteL2Norm L M dU) ^ 2 := by
    have h1 := two_tau_inner_le_six_sq (c := κ * nG) (v := midRefErr) (w := dU)
      (B := κ * Cg * uMidRefBound * (discreteL2Norm L M eHatU + |eHatS|)) hτ.le
      (by rw [abs_mul, abs_of_nonneg hκ, mul_assoc]
          exact (mul_le_mul_of_nonneg_left
            (mul_le_mul hLipG hmidRef_l2 (discreteL2Norm_nonneg L M _)
              (mul_nonneg hCg (add_nonneg (discreteL2Norm_nonneg L M _) (abs_nonneg _))))
            hκ).trans_eq (by ring))
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hhat_sq (sq_nonneg (κ * Cg * uMidRefBound)))
      (by positivity : 0 ≤ 6 * τ)
    linarith only [h1, h2, show 6 * τ *
        (κ * Cg * uMidRefBound * (discreteL2Norm L M eHatU + |eHatS|)) ^ 2 =
      6 * τ * ((κ * Cg * uMidRefBound) ^ 2 * (discreteL2Norm L M eHatU + |eHatS|) ^ 2) by ring,
      show 6 * τ * ((κ * Cg * uMidRefBound) ^ 2 *
          (2 * ((discreteL2Norm L M eHatU) ^ 2 + eHatS ^ 2))) =
        12 * (κ * Cg * uMidRefBound) ^ 2 * τ *
          ((discreteL2Norm L M eHatU) ^ 2 + eHatS ^ 2) by ring]
  have hy_b : 2 * (gLower * κ) * τ * discreteInner L M eU0 dU ≤
      6 * (gUpper * κ) ^ 2 * τ * (discreteL2Norm L M eU0) ^ 2 +
        (1 / 6) * τ * (discreteL2Norm L M dU) ^ 2 := by
    have h1 := two_tau_inner_le_six_sq (c := gLower * κ) (v := eU0) (w := dU)
      (B := (gUpper * κ) * discreteL2Norm L M eU0) hτ.le
      (by rw [abs_of_nonneg (mul_nonneg hgL hκ)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hg_lo.trans hg_hi) hκ)
            (discreteL2Norm_nonneg L M eU0))
    linarith only [h1, show 2 * (gLower * κ) * τ * discreteInner L M eU0 dU =
      2 * τ * (gLower * κ * discreteInner L M eU0 dU) by ring,
      show 6 * τ * ((gUpper * κ) * discreteL2Norm L M eU0) ^ 2 =
        6 * (gUpper * κ) ^ 2 * τ * (discreteL2Norm L M eU0) ^ 2 by ring]
  have hy_a : 2 * τ * (κ * gHat * discreteInner L M (eHatU - eU0) dU) ≤
      12 * (gUpper * κ) ^ 2 * τ * ((discreteL2Norm L M eHatU) ^ 2 +
        (discreteL2Norm L M eU0) ^ 2) + (1 / 6) * τ * (discreteL2Norm L M dU) ^ 2 := by
    have h1 := two_tau_inner_le_six_sq (c := κ * gHat) (v := eHatU - eU0) (w := dU)
      (B := (gUpper * κ) * (discreteL2Norm L M eHatU + discreteL2Norm L M eU0)) hτ.le
      (by rw [abs_of_nonneg (mul_nonneg hκ hgHat_nn)]
          exact mul_le_mul ((mul_le_mul_of_nonneg_left hg_hi hκ).trans_eq (mul_comm _ _))
            (discreteL2Norm_sub_le L M eHatU eU0) (discreteL2Norm_nonneg L M _)
            (mul_nonneg hgU_nn hκ))
    have hsub_sq : (discreteL2Norm L M eHatU + discreteL2Norm L M eU0) ^ 2 ≤
        2 * ((discreteL2Norm L M eHatU) ^ 2 + (discreteL2Norm L M eU0) ^ 2) := by
      have s := sq_nonneg (discreteL2Norm L M eHatU - discreteL2Norm L M eU0)
      nlinarith only [s]
    have h2 := mul_le_mul_of_nonneg_left hsub_sq (by positivity : 0 ≤ 6 * (gUpper * κ) ^ 2 * τ)
    linarith only [h1, h2, show 6 * τ *
        ((gUpper * κ) * (discreteL2Norm L M eHatU + discreteL2Norm L M eU0)) ^ 2 =
      6 * (gUpper * κ) ^ 2 * τ *
        (discreteL2Norm L M eHatU + discreteL2Norm L M eU0) ^ 2 by ring,
      show 6 * (gUpper * κ) ^ 2 * τ *
          (2 * ((discreteL2Norm L M eHatU) ^ 2 + (discreteL2Norm L M eU0) ^ 2)) =
        12 * (gUpper * κ) ^ 2 * τ *
          ((discreteL2Norm L M eHatU) ^ 2 + (discreteL2Norm L M eU0) ^ 2) by ring]
  have hy_c : -(2 * τ * discreteInner L M rU2 dU) ≤
      6 * τ * (discreteL2Norm L M rU2) ^ 2 + (1 / 6) * τ * (discreteL2Norm L M dU) ^ 2 := by
    have h1 := two_tau_inner_le_six_sq (c := -1) (v := rU2) (w := dU)
      (B := discreteL2Norm L M rU2) hτ.le (by rw [abs_neg, abs_one, one_mul])
    linarith only [h1, show 2 * τ * ((-1) * discreteInner L M rU2 dU) =
      -(2 * τ * discreteInner L M rU2 dU) by ring]
  linarith only [hpair, hstab_lo, hy_d, hy_e, hy_b, hy_a, hy_c,
    show 0 ≤ 12 * (gUpper * κ) ^ 2 * τ * eHatS ^ 2 by positivity]

private lemma cnStep_partB_bound {L τ : ℝ} {M : ℕ} [NeZero M]
    (hτ : 0 < τ) (eU1 eU0 : ZMod M × ZMod M → ℝ) :
    let dU := discreteTimeDiff τ eU1 eU0
    (discreteL2Norm L M eU1) ^ 2 - (discreteL2Norm L M eU0) ^ 2 ≤
      (1 / 6) * τ * (discreteL2Norm L M dU) ^ 2 +
        3 * τ * ((discreteL2Norm L M eU1) ^ 2 + (discreteL2Norm L M eU0) ^ 2) := by
  dsimp only
  let dU := discreteTimeDiff τ eU1 eU0
  have heU_sub : eU1 - eU0 = τ • dU := by
    ext p; simp only [dU, Pi.sub_apply, Pi.smul_apply, discreteTimeDiff_apply, smul_eq_mul,
      mul_div_cancel₀ _ hτ.ne']
  have hpol : (discreteL2Norm L M eU1) ^ 2 - (discreteL2Norm L M eU0) ^ 2 =
      τ * discreteInner L M dU (eU1 + eU0) := by
    rw [(two_mul_discreteInner_sub_midpoint L M eU1 eU0).symm, heU_sub, discreteMidpoint_def,
      discreteInner_smul_left, discreteInner_smul_right]; ring
  have hcs := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_discreteInner_le L M dU (eU1 + eU0))) hτ.le
  have hsum_sq : (discreteL2Norm L M (eU1 + eU0)) ^ 2 ≤
      2 * ((discreteL2Norm L M eU1) ^ 2 + (discreteL2Norm L M eU0) ^ 2) := by
    have h1 := pow_le_pow_left₀ (discreteL2Norm_nonneg L M _) (discreteL2Norm_add_le L M eU1 eU0) 2
    have h2 := sq_nonneg (discreteL2Norm L M eU1 - discreteL2Norm L M eU0)
    nlinarith only [h1, h2]
  have hy := mul_le_mul_of_nonneg_left
    (sq_nonneg (discreteL2Norm L M dU - 3 * discreteL2Norm L M (eU1 + eU0))) hτ.le
  have hm := mul_le_mul_of_nonneg_left hsum_sq (by positivity : 0 ≤ (3 / 2) * τ)
  nlinarith only [hpol, hcs, hy, hm]

private lemma cnStep_partC_bound
    {L κ τ gUpper Cg Mf uDiffBound uMidRefBound uStabBound : ℝ} {M : ℕ} [NeZero M]
    {eU0 eU1 eHatU fHat midRefErr duRef midStab : ZMod M × ZMod M → ℝ}
    {eS0 eS1 eHatS rS2 gHat gRefHalf : ℝ} {fRefHalf : ZMod M × ZMod M → ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 < τ) (hg_nn : 0 ≤ gHat) (hg_hi : gHat ≤ gUpper)
    (hCg : 0 ≤ Cg) (huD : 0 ≤ uDiffBound) (huMidRef : 0 ≤ uMidRefBound)
    (hfHat_l2 : discreteL2Norm L M fHat ≤ L * Mf)
    (hmidStab_l2 : discreteL2Norm L M midStab ≤ uStabBound)
    (hduRef_l2 : discreteL2Norm L M duRef ≤ uDiffBound)
    (hmidRef_l2 : discreteL2Norm L M midRefErr ≤ uMidRefBound)
    (hLipG : |gHat - gRefHalf| ≤ Cg * (discreteL2Norm L M eHatU + |eHatS|))
    (hLipF : discreteL2Norm L M (gHat • fHat - gRefHalf • fRefHalf) ≤
      Cg * (discreteL2Norm L M eHatU + |eHatS|))
    (heqS : (eS1 - eS0) / τ =
      discreteInner L M (gRefHalf • fRefHalf - gHat • fHat) duRef +
        κ * (gHat - gRefHalf) * discreteInner L M midRefErr duRef -
        gHat * discreteInner L M fHat (discreteTimeDiff τ eU1 eU0) +
        κ * gHat * discreteInner L M midStab (discreteTimeDiff τ eU1 eU0) +
        κ * gHat * discreteInner L M (discreteMidpoint eU1 eU0 - eHatU) duRef - rS2) :
    let dU := discreteTimeDiff τ eU1 eU0
    let cS_hat := Cg * uDiffBound + κ * Cg * uMidRefBound * uDiffBound + κ * gUpper * uDiffBound
    let cS_1 := 2 * Cg * uDiffBound + 2 * κ * Cg * uMidRefBound * uDiffBound +
      3 * (gUpper * (L * Mf + κ * uStabBound)) ^ 2 + 2 * κ * gUpper * uDiffBound + 1
    eS1 ^ 2 - eS0 ^ 2 ≤
      cS_hat * τ * ((discreteL2Norm L M eHatU) ^ 2 + eHatS ^ 2) +
      (κ * gUpper * uDiffBound) * τ *
        ((discreteL2Norm L M eU1) ^ 2 + (discreteL2Norm L M eU0) ^ 2) +
      cS_1 * τ * eS1 ^ 2 +
      (1 / 3) * τ * (discreteL2Norm L M dU) ^ 2 + τ * rS2 ^ 2 := by
  dsimp only
  let dU := discreteTimeDiff τ eU1 eU0
  have hgU_nn : 0 ≤ gUpper := hg_nn.trans hg_hi
  have hpair := congrArg (fun x ↦ 2 * τ * eS1 * x) heqS
  rw [show 2 * τ * eS1 * ((eS1 - eS0) / τ) = eS1 ^ 2 - eS0 ^ 2 + (eS1 - eS0) ^ 2 by
      field_simp [hτ.ne']; ring,
    mul_sub, mul_add, mul_add, mul_sub, mul_add] at hpair
  have hy_hat : 2 * |eS1| * (discreteL2Norm L M eHatU + |eHatS|) ≤
      (discreteL2Norm L M eHatU) ^ 2 + eHatS ^ 2 + 2 * eS1 ^ 2 := by
    have s1 := sq_nonneg (|eS1| - discreteL2Norm L M eHatU)
    have s2 := sq_nonneg (|eS1| - |eHatS|)
    have a1 := sq_abs eS1; have a2 := sq_abs eHatS
    nlinarith only [s1, s2, a1, a2]
  have hc1 : 2 * τ * eS1 * discreteInner L M (gRefHalf • fRefHalf - gHat • fHat) duRef ≤
      (Cg * uDiffBound) * τ *
        ((discreteL2Norm L M eHatU) ^ 2 + eHatS ^ 2 + 2 * eS1 ^ 2) := by
    have h1 := two_tau_eS_inner_le (eS := eS1) (c := 1)
      (v := gRefHalf • fRefHalf - gHat • fHat) (w := duRef)
      (B := Cg * uDiffBound * (discreteL2Norm L M eHatU + |eHatS|)) hτ.le
      (by rw [abs_one, one_mul, ← neg_sub (gHat • fHat), discreteL2Norm_neg]
          exact (mul_le_mul hLipF hduRef_l2 (discreteL2Norm_nonneg L M _)
            (mul_nonneg hCg (add_nonneg (discreteL2Norm_nonneg L M _) (abs_nonneg _)))).trans_eq
            (by ring))
    have h2 := mul_le_mul_of_nonneg_left hy_hat (mul_nonneg (mul_nonneg hCg huD) hτ.le)
    rw [one_mul] at h1
    linarith only [h1, h2,
      show 2 * τ * |eS1| * (Cg * uDiffBound * (discreteL2Norm L M eHatU + |eHatS|)) =
        (Cg * uDiffBound) * τ * (2 * |eS1| * (discreteL2Norm L M eHatU + |eHatS|)) by ring]
  have hc2 : 2 * τ * eS1 * (κ * (gHat - gRefHalf) * discreteInner L M midRefErr duRef) ≤
      (κ * Cg * uMidRefBound * uDiffBound) * τ *
        ((discreteL2Norm L M eHatU) ^ 2 + eHatS ^ 2 + 2 * eS1 ^ 2) := by
    have h1 := two_tau_eS_inner_le (eS := eS1) (c := κ * (gHat - gRefHalf))
      (v := midRefErr) (w := duRef)
      (B := (κ * Cg * uMidRefBound * uDiffBound) * (discreteL2Norm L M eHatU + |eHatS|)) hτ.le
      (by rw [abs_mul, abs_of_nonneg hκ, mul_assoc]
          exact (mul_le_mul_of_nonneg_left
            (mul_le_mul hLipG (mul_le_mul hmidRef_l2 hduRef_l2
              (discreteL2Norm_nonneg L M _) huMidRef)
              (mul_nonneg (discreteL2Norm_nonneg L M _) (discreteL2Norm_nonneg L M _))
              (mul_nonneg hCg (add_nonneg (discreteL2Norm_nonneg L M _) (abs_nonneg _))))
            hκ).trans_eq (by ring))
    have h2 := mul_le_mul_of_nonneg_left hy_hat
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hκ hCg) huMidRef) huD) hτ.le)
    linarith only [h1, h2, show 2 * τ * |eS1| *
        ((κ * Cg * uMidRefBound * uDiffBound) * (discreteL2Norm L M eHatU + |eHatS|)) =
      (κ * Cg * uMidRefBound * uDiffBound) * τ *
        (2 * |eS1| * (discreteL2Norm L M eHatU + |eHatS|)) by ring]
  have hc34 : -(2 * τ * eS1 * (gHat * discreteInner L M fHat dU)) +
        2 * τ * eS1 * (κ * gHat * discreteInner L M midStab dU) ≤
      3 * (gUpper * (L * Mf + κ * uStabBound)) ^ 2 * τ * eS1 ^ 2 +
        (1 / 3) * τ * (discreteL2Norm L M dU) ^ 2 := by
    let Mcomb := gUpper * (L * Mf + κ * uStabBound)
    have hcomb_eq : -(2 * τ * eS1 * (gHat * discreteInner L M fHat dU)) +
        2 * τ * eS1 * (κ * gHat * discreteInner L M midStab dU) =
        2 * τ * eS1 * (gHat * discreteInner L M (κ • midStab - fHat) dU) := by
      rw [discreteInner_sub_left, discreteInner_smul_left]; ring
    have hv_l2 : discreteL2Norm L M (κ • midStab - fHat) ≤ L * Mf + κ * uStabBound := by
      refine (discreteL2Norm_sub_le L M _ _).trans ?_
      rw [discreteL2Norm_smul, abs_of_nonneg hκ]
      linarith only [hfHat_l2, mul_le_mul_of_nonneg_left hmidStab_l2 hκ]
    have h1 := two_tau_eS_inner_le (eS := eS1) (c := gHat) (v := κ • midStab - fHat) (w := dU)
      (B := Mcomb * discreteL2Norm L M dU) hτ.le
      (by rw [abs_of_nonneg hg_nn, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hg_hi hv_l2 (discreteL2Norm_nonneg L M _) hgU_nn)
            (discreteL2Norm_nonneg L M dU))
    have hy : 2 * |eS1| * (Mcomb * discreteL2Norm L M dU) ≤
        3 * Mcomb ^ 2 * eS1 ^ 2 + (1 / 3) * (discreteL2Norm L M dU) ^ 2 := by
      nlinarith only [sq_nonneg (3 * Mcomb * |eS1| - discreteL2Norm L M dU), sq_abs eS1]
    have hyτ := mul_le_mul_of_nonneg_left hy hτ.le
    rw [hcomb_eq]
    linarith only [h1, hyτ,
      show τ * (2 * |eS1| * (Mcomb * discreteL2Norm L M dU)) =
        2 * τ * |eS1| * (Mcomb * discreteL2Norm L M dU) by ring,
      show τ * (3 * Mcomb ^ 2 * eS1 ^ 2 + (1 / 3) * (discreteL2Norm L M dU) ^ 2) =
        3 * (gUpper * (L * Mf + κ * uStabBound)) ^ 2 * τ * eS1 ^ 2 +
          (1 / 3) * τ * (discreteL2Norm L M dU) ^ 2 by dsimp only [Mcomb]; ring]
  have hc5 : 2 * τ * eS1 * (κ * gHat * discreteInner L M (discreteMidpoint eU1 eU0 - eHatU) duRef) ≤
      (κ * gUpper * uDiffBound) * τ *
        ((discreteL2Norm L M eU1) ^ 2 + (discreteL2Norm L M eU0) ^ 2 +
          (discreteL2Norm L M eHatU) ^ 2 + eHatS ^ 2 + 2 * eS1 ^ 2) := by
    let sMid := (1 / 2) * discreteL2Norm L M eU1 + (1 / 2) * discreteL2Norm L M eU0 +
      discreteL2Norm L M eHatU
    have hmid_l2 : discreteL2Norm L M (discreteMidpoint eU1 eU0 - eHatU) ≤ sMid := by
      refine (discreteL2Norm_sub_le L M _ _).trans (add_le_add ?_ le_rfl)
      rw [discreteMidpoint_def, discreteL2Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith only [mul_le_mul_of_nonneg_left (discreteL2Norm_add_le L M eU1 eU0)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 := two_tau_eS_inner_le (eS := eS1) (c := κ * gHat)
      (v := discreteMidpoint eU1 eU0 - eHatU) (w := duRef)
      (B := (κ * gUpper * uDiffBound) * sMid) hτ.le
      (by rw [abs_of_nonneg (mul_nonneg hκ hg_nn)]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left hg_hi hκ)
            (mul_le_mul hmid_l2 hduRef_l2 (discreteL2Norm_nonneg L M _)
              ((discreteL2Norm_nonneg L M _).trans hmid_l2))
            (mul_nonneg (discreteL2Norm_nonneg L M _) (discreteL2Norm_nonneg L M _))
            (mul_nonneg hκ hgU_nn)).trans_eq (by ring))
    have hy_all : 2 * |eS1| * sMid ≤ (discreteL2Norm L M eU1) ^ 2 + (discreteL2Norm L M eU0) ^ 2 +
        (discreteL2Norm L M eHatU) ^ 2 + eHatS ^ 2 + 2 * eS1 ^ 2 := by
      have sq1 := sq_nonneg (|eS1| - discreteL2Norm L M eU1)
      have sq0 := sq_nonneg (|eS1| - discreteL2Norm L M eU0)
      have sqh := sq_nonneg (|eS1| - discreteL2Norm L M eHatU)
      have hab := sq_abs eS1; have hs1 := sq_nonneg (discreteL2Norm L M eU1)
      have hs0 := sq_nonneg (discreteL2Norm L M eU0); have hs3 := sq_nonneg eHatS
      dsimp only [sMid]; nlinarith only [sq1, sq0, sqh, hab, hs1, hs0, hs3]
    have h2 := mul_le_mul_of_nonneg_left hy_all
      (mul_nonneg (mul_nonneg (mul_nonneg hκ hgU_nn) huD) hτ.le)
    linarith only [h1, h2,
      show 2 * τ * |eS1| * ((κ * gUpper * uDiffBound) * sMid) =
        (κ * gUpper * uDiffBound) * τ * (2 * |eS1| * sMid) by ring]
  have hc6 : -(2 * τ * eS1 * rS2) ≤ τ * eS1 ^ 2 + τ * rS2 ^ 2 := by
    nlinarith only [sq_nonneg (eS1 + rS2), hτ]
  linarith only [hpair, hc1, hc2, hc34, hc5, hc6, sq_nonneg (eS1 - eS0)]

private lemma sum_three_nonneg_le_sqrt_cn {a b c aCoeff ε R : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (haC : 1 ≤ aCoeff) (hε : 0 < ε)
    (hbound : aCoeff * a ^ 2 + ε ^ 2 * b ^ 2 + c ^ 2 ≤ R ^ 2) (hR : 0 ≤ R) :
    a + b + c ≤ (1 / min 1 ε) * Real.sqrt 3 * R := by
  let m := min 1 ε
  have hm_pos : 0 < m := lt_min zero_lt_one hε
  have hm1 : m ^ 2 ≤ 1 := pow_le_one₀ hm_pos.le (min_le_left 1 ε)
  have hmε : m ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hm_pos.le (min_le_right 1 ε) 2
  have hsq_sum : (m * (a + b + c)) ^ 2 ≤ (Real.sqrt 3 * R) ^ 2 := by
    have hsum3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    have h1 := mul_le_mul_of_nonneg_right (hm1.trans haC) (sq_nonneg a)
    have h2 := mul_le_mul_of_nonneg_right hmε (sq_nonneg b)
    have h3 := (mul_le_mul_of_nonneg_right hm1 (sq_nonneg c)).trans_eq (one_mul _)
    calc (m * (a + b + c)) ^ 2 = m ^ 2 * (a + b + c) ^ 2 := by ring
      _ ≤ m ^ 2 * (3 * (a ^ 2 + b ^ 2 + c ^ 2)) := mul_le_mul_of_nonneg_left hsum3 (sq_nonneg m)
      _ = 3 * (m ^ 2 * a ^ 2 + m ^ 2 * b ^ 2 + m ^ 2 * c ^ 2) := by ring
      _ ≤ 3 * (aCoeff * a ^ 2 + ε ^ 2 * b ^ 2 + c ^ 2) := by linarith only [h1, h2, h3]
      _ ≤ 3 * R ^ 2 := by linarith only [hbound]
      _ = (Real.sqrt 3 * R) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hlin : m * (a + b + c) ≤ Real.sqrt 3 * R := by
    have hle := Real.sqrt_le_sqrt hsq_sum
    rwa [Real.sqrt_sq (mul_nonneg hm_pos.le (by linarith only [ha, hb, hc])),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 3) hR)] at hle
  calc a + b + c = (1 / m) * (m * (a + b + c)) := by field_simp [hm_pos.ne']
    _ ≤ (1 / m) * (Real.sqrt 3 * R) := mul_le_mul_of_nonneg_left hlin (by positivity)
    _ = (1 / min 1 ε) * Real.sqrt 3 * R := by ring

/-- **Abstract Crank–Nicolson corrector error-energy and Gronwall driver (Theorem 3.6,
Section 3.2.2)**: reusable across both fully discrete PDE convergence ($\delta_h = h^2$)
and semidiscrete ODE convergence ($\delta_h = 0$). Incorporates the unconditional
$(\widetilde{G}_* \kappa + 1) \|e_u^n\|^2$ energy weight so that $0 \le \kappa$ (including
$\kappa = 0$) is handled without degeneracy, yielding
$$\|u^n - u_{\mathrm{ref}}(t_n)\| + \|\nabla_h (u^n - u_{\mathrm{ref}}(t_n))\|
  + |s^n - s_{\mathrm{ref}}(t_n)| \le C (\tau^2 + \delta_h)$$
for all $n \le \lfloor T / \tau \rfloor$. -/
theorem sESAV2_abstract_error_estimate
    {L T ε κ τ gLower gUpper Cg Mf uDiffBound uMidRefBound uStabBound Chat Ce C0 δh : ℝ}
    {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uRef : ℝ → ZMod M × ZMod M → ℝ} {sRef : ℝ → ℝ}
    {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hκ0 : 0 ≤ κ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hgL : 0 ≤ gLower) (hgU : 0 ≤ gUpper) (hCg : 0 ≤ Cg) (huD : 0 ≤ uDiffBound)
    (huMidRef : 0 ≤ uMidRefBound) (hChat : 0 ≤ Chat) (hδh : 0 ≤ δh)
    (hτ_small : τ ≤ 1 / (2 * max (max
      ((12 * Cg ^ 2 + 12 * (κ * Cg * uMidRefBound) ^ 2 + 12 * (gUpper * κ) ^ 2 +
          Cg * uDiffBound + κ * Cg * uMidRefBound * uDiffBound + κ * gUpper * uDiffBound) * Chat +
        (18 * (gUpper * κ) ^ 2 + κ * gUpper * uDiffBound + 3))
      (2 * Cg * uDiffBound + 2 * κ * Cg * uMidRefBound * uDiffBound +
        3 * (gUpper * (L * Mf + κ * uStabBound)) ^ 2 + 2 * κ * gUpper * uDiffBound + 1)) 1))
    (hu0 : u 0 = uRef 0)
    (hs0 : |s 0 - sRef 0| ≤ C0 * δh)
    (hstep : ∀ k : ℕ, k < Nat.floor (T / τ) →
      let tk := (k : ℝ) * τ
      let tHalf := tk + τ / 2
      let tk1 := ((k + 1 : ℕ) : ℝ) * τ
      let gHat := savWeight L M F (uHat k) (sHat k)
      let gRefHalf := savWeight L M F (uRef tHalf) (sRef tHalf)
      gLower ≤ gHat ∧ gHat ≤ gUpper ∧
      discreteL2Norm L M (fun p ↦ f (uHat k p)) ≤ L * Mf ∧
      discreteL2Norm L M (discreteMidpoint (u (k + 1)) (u k) - uHat k) ≤ uStabBound ∧
      discreteL2Norm L M (discreteTimeDiff τ (uRef tk1) (uRef tk)) ≤ uDiffBound ∧
      discreteL2Norm L M (discreteMidpoint (uRef tk1) (uRef tk) - uRef tHalf) ≤ uMidRefBound ∧
      |gHat - gRefHalf| ≤ Cg * (discreteL2Norm L M (uHat k - uRef tHalf) + |sHat k - sRef tHalf|) ∧
      discreteL2Norm L M
        (gHat • (fun p ↦ f (uHat k p)) - gRefHalf • (fun p ↦ f (uRef tHalf p))) ≤
        Cg * (discreteL2Norm L M (uHat k - uRef tHalf) + |sHat k - sRef tHalf|) ∧
      (discreteL2Norm L M (uHat k - uRef tHalf)) ^ 2 + (sHat k - sRef tHalf) ^ 2 ≤
        Chat * ((discreteL2Norm L M (u k - uRef tk)) ^ 2 + (s k - sRef tk) ^ 2) +
          Chat * Ce ^ 2 * (τ ^ 2 + τ * δh) ^ 2 ∧
      ∃ rU2 rS2,
        discreteL2Norm L M rU2 ≤ Ce * (τ ^ 2 + δh) ∧ |rS2| ≤ Ce * (τ ^ 2 + δh) ∧
        discreteTimeDiff τ (uRef tk1) (uRef tk) =
          ε ^ 2 • discreteLaplacian L M (discreteMidpoint (uRef tk1) (uRef tk)) +
            gRefHalf • (fun p ↦ f (uRef tHalf p)) -
            (κ * gRefHalf) • (discreteMidpoint (uRef tk1) (uRef tk) - uRef tHalf) + rU2 ∧
        (sRef tk1 - sRef tk) / τ =
          -gRefHalf * discreteInner L M (fun p ↦ f (uRef tHalf p))
              (discreteTimeDiff τ (uRef tk1) (uRef tk)) +
            κ * gRefHalf * discreteInner L M
              (discreteMidpoint (uRef tk1) (uRef tk) - uRef tHalf)
              (discreteTimeDiff τ (uRef tk1) (uRef tk)) + rS2)
    (hroll : IsSESAV2Rollout L ε κ τ M F f (u 0) u s uHat sHat)
    {n : ℕ} (hn : n ≤ Nat.floor (T / τ)) :
    let tn := (n : ℝ) * τ
    let cHat := 12 * Cg ^ 2 + 12 * (κ * Cg * uMidRefBound) ^ 2 + 12 * (gUpper * κ) ^ 2 +
      Cg * uDiffBound + κ * Cg * uMidRefBound * uDiffBound + κ * gUpper * uDiffBound
    let C1 := cHat * Chat + (18 * (gUpper * κ) ^ 2 + κ * gUpper * uDiffBound + 3)
    let C2 := 2 * Cg * uDiffBound + 2 * κ * Cg * uMidRefBound * uDiffBound +
      3 * (gUpper * (L * Mf + κ * uStabBound)) ^ 2 + 2 * κ * gUpper * uDiffBound + 1
    let cMax := max (max C1 C2) 1
    let Rconst := Real.sqrt
      (Real.exp (4 * cMax * T) * (C0 ^ 2 + 2 * T * (cHat * Chat + 7) * Ce ^ 2) + 1)
    discreteL2Norm L M (u n - uRef tn) +
        discreteVecL2Norm L M (discreteGrad L M (u n - uRef tn)) + |s n - sRef tn| ≤
      (1 / min 1 ε) * Real.sqrt 3 * Rconst * (τ ^ 2 + δh) := by
  dsimp only
  let cHat := 12 * Cg ^ 2 + 12 * (κ * Cg * uMidRefBound) ^ 2 + 12 * (gUpper * κ) ^ 2 +
    Cg * uDiffBound + κ * Cg * uMidRefBound * uDiffBound + κ * gUpper * uDiffBound
  let c0Base := 18 * (gUpper * κ) ^ 2 + κ * gUpper * uDiffBound + 3
  let C1 := cHat * Chat + c0Base
  let C2 := 2 * Cg * uDiffBound + 2 * κ * Cg * uMidRefBound * uDiffBound +
    3 * (gUpper * (L * Mf + κ * uStabBound)) ^ 2 + 2 * κ * gUpper * uDiffBound + 1
  let cMax := max (max C1 C2) 1
  have hcHat_nn : 0 ≤ cHat := by dsimp only [cHat]; positivity
  have hcMax_pos : 0 < cMax := by dsimp only [cMax]; positivity
  have hC1_le : C1 ≤ cMax := (le_max_left C1 C2).trans (le_max_left _ 1)
  have hC2_le : C2 ≤ cMax := (le_max_right C1 C2).trans (le_max_left _ 1)
  let Rconst := Real.sqrt
    (Real.exp (4 * cMax * T) * (C0 ^ 2 + 2 * T * (cHat * Chat + 7) * Ce ^ 2) + 1)
  have hR_pos : 0 < Rconst := Real.sqrt_pos.mpr (by positivity)
  let aCoeff := gLower * κ + 1
  have haCoeff_ge : 1 ≤ aCoeff := by dsimp only [aCoeff]; linarith [mul_nonneg hgL hκ0]
  let W : ℕ → ℝ := fun k ↦
    let ek := u k - uRef ((k : ℝ) * τ)
    let es := s k - sRef ((k : ℝ) * τ)
    aCoeff * (discreteL2Norm L M ek) ^ 2 +
      ε ^ 2 * (discreteVecL2Norm L M (discreteGrad L M ek)) ^ 2 + es ^ 2
  have hW_nn : ∀ k ≤ n, 0 ≤ W k := fun k _ ↦ by dsimp only [W]; positivity
  have hW0 : W 0 ≤ (C0 * δh) ^ 2 := by
    dsimp only [W]
    rw [Nat.cast_zero, zero_mul, hu0, sub_self, discreteL2Norm_zero, discreteGrad_zero,
      discreteVecL2Norm_zero]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hs0 2
    rw [sq_abs] at hsq
    simpa only [sq, zero_mul, mul_zero, add_zero, zero_add] using hsq
  have hrec : ∀ k < n, W (k + 1) ≤ (1 + 4 * cMax * τ) * W k +
      τ * (2 * (cHat * Chat + 7) * Ce ^ 2 * (τ ^ 2 + δh) ^ 2) := by
    intro k hk
    let tk := (k : ℝ) * τ; let tHalf := tk + τ / 2; let tk1 := ((k + 1 : ℕ) : ℝ) * τ
    obtain ⟨hg_lo, hg_hi, hfHat_l2, hmidStab_l2, hduRef_l2, hmidRef_l2, hLipG, hLipF,
      hpred_err, rU2, rS2, hrU2, hrS2, hexactU2, hexactS2⟩ := hstep k (hk.trans_le hn)
    let eU0 := u k - uRef tk; let eU1 := u (k + 1) - uRef tk1
    let eHatU := uHat k - uRef tHalf
    let eS0 := s k - sRef tk; let eS1 := s (k + 1) - sRef tk1
    let eHatS := sHat k - sRef tHalf
    let gHat := savWeight L M F (uHat k) (sHat k)
    let gRefHalf := savWeight L M F (uRef tHalf) (sRef tHalf)
    let fHat := fun p ↦ f (uHat k p); let fRefHalf := fun p ↦ f (uRef tHalf p)
    let midRefErr := discreteMidpoint (uRef tk1) (uRef tk) - uRef tHalf
    let duRef := discreteTimeDiff τ (uRef tk1) (uRef tk)
    let midStab := discreteMidpoint (u (k + 1)) (u k) - uHat k
    have heqU : discreteTimeDiff τ eU1 eU0 =
        ε ^ 2 • discreteLaplacian L M (discreteMidpoint eU1 eU0) +
          (gHat • fHat - gRefHalf • fRefHalf) + (κ * (gRefHalf - gHat)) • midRefErr -
          (κ * gHat) • (discreteMidpoint eU1 eU0 - eHatU) - rU2 := by
      have hmid_sub : discreteMidpoint (u (k + 1)) (u k) -
          discreteMidpoint (uRef tk1) (uRef tk) = discreteMidpoint eU1 eU0 := by
        ext p; simp only [eU1, eU0, Pi.sub_apply, discreteMidpoint_apply]; ring
      ext p
      have h1 := congrFun (hroll.step k).eqU p; have h2 := congrFun hexactU2 p
      have hlap_p := congrFun (discreteLaplacian_sub L M (discreteMidpoint (u (k + 1)) (u k))
        (discreteMidpoint (uRef tk1) (uRef tk))) p
      rw [hmid_sub] at hlap_p
      simp only [eU1, eU0, eHatU, gHat, gRefHalf, fHat, fRefHalf, midRefErr,
        discreteTimeDiff_apply, discreteMidpoint_apply, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at h1 h2 hlap_p ⊢
      rw [show (u (k + 1) p - uRef tk1 p - (u k p - uRef tk p)) / τ =
          (u (k + 1) p - u k p) / τ - (uRef tk1 p - uRef tk p) / τ by ring,
        h1, h2, hlap_p]; ring
    have heqS : (eS1 - eS0) / τ =
        discreteInner L M (gRefHalf • fRefHalf - gHat • fHat) duRef +
          κ * (gHat - gRefHalf) * discreteInner L M midRefErr duRef -
          gHat * discreteInner L M fHat (discreteTimeDiff τ eU1 eU0) +
          κ * gHat * discreteInner L M midStab (discreteTimeDiff τ eU1 eU0) +
          κ * gHat * discreteInner L M (discreteMidpoint eU1 eU0 - eHatU) duRef - rS2 := by
      have htd_split : ∀ v : ZMod M × ZMod M → ℝ,
          discreteInner L M v (discreteTimeDiff τ (u (k + 1)) (u k)) =
            discreteInner L M v (discreteTimeDiff τ eU1 eU0) + discreteInner L M v duRef :=
        fun v ↦ by
          rw [← discreteInner_add_right]; congr 1; ext p
          simp only [eU1, eU0, duRef, discreteTimeDiff_apply, Pi.add_apply, Pi.sub_apply]; ring
      have hmid_split : discreteInner L M midStab duRef =
          discreteInner L M (discreteMidpoint eU1 eU0 - eHatU) duRef +
            discreteInner L M midRefErr duRef := by
        rw [← discreteInner_add_left]; congr 1; ext p
        simp only [midStab, midRefErr, eU1, eU0, eHatU, discreteMidpoint_apply, Pi.add_apply,
          Pi.sub_apply]; ring
      have hs1 := (hroll.step k).eqS
      change (s (k + 1) - s k) / τ = -gHat * discreteInner L M fHat
          (discreteTimeDiff τ (u (k + 1)) (u k)) +
        κ * gHat * discreteInner L M midStab (discreteTimeDiff τ (u (k + 1)) (u k)) at hs1
      have hs2 : (sRef tk1 - sRef tk) / τ =
          -gRefHalf * discreteInner L M fRefHalf duRef +
            κ * gRefHalf * discreteInner L M midRefErr duRef + rS2 := hexactS2
      have hfg_diff : discreteInner L M (gRefHalf • fRefHalf - gHat • fHat) duRef =
          gRefHalf * discreteInner L M fRefHalf duRef - gHat * discreteInner L M fHat duRef := by
        rw [discreteInner_sub_left, discreteInner_smul_left, discreteInner_smul_left]
      rw [show (eS1 - eS0) / τ = (s (k + 1) - s k) / τ - (sRef tk1 - sRef tk) / τ by
          dsimp only [eS1, eS0]; ring,
        hs1, hs2, htd_split fHat, htd_split midStab, hmid_split, hfg_diff]; ring
    have hA := cnStep_partA_bound hκ0 hτ hgL hg_lo hg_hi hCg hmidRef_l2
      (by simpa only [abs_sub_comm] using hLipG) hLipF heqU
    have hB := cnStep_partB_bound (L := L) hτ eU1 eU0
    have hC := cnStep_partC_bound hκ0 hτ (hgL.trans hg_lo) hg_hi hCg huD huMidRef
      hfHat_l2 hmidStab_l2 hduRef_l2 hmidRef_l2 hLipG hLipF heqS
    let a0 := (discreteL2Norm L M eU0) ^ 2; let a1 := (discreteL2Norm L M eU1) ^ 2
    let g0 := ε ^ 2 * (discreteVecL2Norm L M (discreteGrad L M eU0)) ^ 2
    let g1 := ε ^ 2 * (discreteVecL2Norm L M (discreteGrad L M eU1)) ^ 2
    let s0 := eS0 ^ 2; let s1 := eS1 ^ 2
    let w0 := aCoeff * a0 + g0 + s0; let w1 := aCoeff * a1 + g1 + s1
    have ha0_nn : 0 ≤ a0 := sq_nonneg _; have ha1_nn : 0 ≤ a1 := sq_nonneg _
    have hs0_nn : 0 ≤ s0 := sq_nonneg _; have hs1_nn : 0 ≤ s1 := sq_nonneg _
    have hw0_ge : a0 + s0 ≤ w0 := by
      have ha := le_mul_of_one_le_left ha0_nn haCoeff_ge
      have hg0_nn : 0 ≤ g0 := by positivity
      dsimp only [w0]; linarith only [ha, hg0_nn]
    have hw1_ge : a1 + s1 ≤ w1 := by
      have ha := le_mul_of_one_le_left ha1_nn haCoeff_ge
      have hg1_nn : 0 ≤ g1 := by positivity
      dsimp only [w1]; linarith only [ha, hg1_nn]
    have hpred_τ : cHat * τ * ((discreteL2Norm L M eHatU) ^ 2 + eHatS ^ 2) ≤
        (cHat * Chat) * τ * (a0 + s0) + (cHat * Chat) * Ce ^ 2 * τ * (τ ^ 2 + δh) ^ 2 := by
      have hτδ_le : (τ ^ 2 + τ * δh) ^ 2 ≤ (τ ^ 2 + δh) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [mul_le_of_le_one_left hδh hτ1]) 2
      have hm1 := mul_le_mul_of_nonneg_left hpred_err (mul_nonneg hcHat_nn hτ.le)
      have hm2 := mul_le_mul_of_nonneg_left hτδ_le
        (mul_nonneg (mul_nonneg (mul_nonneg hcHat_nn hChat) (sq_nonneg Ce)) hτ.le)
      dsimp only [a0, s0]; linarith only [hm1, hm2,
        show cHat * τ * (Chat * ((discreteL2Norm L M eU0) ^ 2 + eS0 ^ 2) +
            Chat * Ce ^ 2 * (τ ^ 2 + τ * δh) ^ 2) =
          (cHat * Chat) * τ * ((discreteL2Norm L M eU0) ^ 2 + eS0 ^ 2) +
            cHat * Chat * Ce ^ 2 * τ * (τ ^ 2 + τ * δh) ^ 2 by ring]
    have hr_sq : 6 * τ * (discreteL2Norm L M rU2) ^ 2 + τ * rS2 ^ 2 ≤
        7 * Ce ^ 2 * τ * (τ ^ 2 + δh) ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (discreteL2Norm_nonneg L M _) hrU2 2) (by positivity : 0 ≤ 6 * τ)
      have hm2 := mul_le_mul_of_nonneg_left
        ((sq_abs rS2).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hrS2 2)) hτ.le
      linarith only [hm1, hm2,
        show 6 * τ * (Ce * (τ ^ 2 + δh)) ^ 2 + τ * (Ce * (τ ^ 2 + δh)) ^ 2 =
          7 * Ce ^ 2 * τ * (τ ^ 2 + δh) ^ 2 by ring]
    rw [show ε ^ 2 * ((discreteVecL2Norm L M (discreteGrad L M eU1)) ^ 2 -
        (discreteVecL2Norm L M (discreteGrad L M eU0)) ^ 2) = g1 - g0 by
      dsimp only [g1, g0]; ring] at hA
    have hsum_step : w1 - w0 ≤
        C1 * τ * a0 + (cHat * Chat) * τ * s0 +
          (κ * gUpper * uDiffBound + 3) * τ * a1 + C2 * τ * s1 +
          τ * ((cHat * Chat + 7) * Ce ^ 2 * (τ ^ 2 + δh) ^ 2) := by
      have hlhs_eq : (gLower * κ * (a1 - a0) + (g1 - g0)) + (a1 - a0) + (s1 - s0) =
          w1 - w0 := by dsimp only [w1, w0, aCoeff]; ring
      have hdU_nn : 0 ≤ (2 / 3) * τ * (discreteL2Norm L M (discreteTimeDiff τ eU1 eU0)) ^ 2 :=
        by positivity
      dsimp only [a0, a1, s0, s1, cHat, c0Base, C1, C2] at hA hB hC hpred_τ ⊢
      linarith only [hlhs_eq, hA, hB, hC, hpred_τ, hr_sq, hdU_nn]
    have hw0_term : C1 * τ * a0 + (cHat * Chat) * τ * s0 ≤ cMax * τ * w0 := by
      have hc0_s : cHat * Chat ≤ cMax :=
        (by dsimp only [C1, c0Base]; linarith [sq_nonneg (gUpper * κ),
          mul_nonneg (mul_nonneg hκ0 hgU) huD] : cHat * Chat ≤ C1).trans hC1_le
      linarith only [mul_le_mul_of_nonneg_right hC1_le (mul_nonneg hτ.le ha0_nn),
        mul_le_mul_of_nonneg_right hc0_s (mul_nonneg hτ.le hs0_nn),
        mul_le_mul_of_nonneg_left hw0_ge (mul_nonneg hcMax_pos.le hτ.le)]
    have hw1_term : (κ * gUpper * uDiffBound + 3) * τ * a1 + C2 * τ * s1 ≤ cMax * τ * w1 := by
      have hc1_a : κ * gUpper * uDiffBound + 3 ≤ cMax :=
        (by dsimp only [C1, c0Base]; linarith [mul_nonneg hcHat_nn hChat,
          sq_nonneg (gUpper * κ)] : κ * gUpper * uDiffBound + 3 ≤ C1).trans hC1_le
      linarith only [mul_le_mul_of_nonneg_right hc1_a (mul_nonneg hτ.le ha1_nn),
        mul_le_mul_of_nonneg_right hC2_le (mul_nonneg hτ.le hs1_nn),
        mul_le_mul_of_nonneg_left hw1_ge (mul_nonneg hcMax_pos.le hτ.le)]
    have hle_half : cMax * τ ≤ 1 / 2 := by
      have hts : τ ≤ 1 / (2 * cMax) := hτ_small
      have h := (le_div_iff₀ (mul_pos zero_lt_two hcMax_pos)).mp hts
      linarith only [h]
    have h1p_le : 1 + cMax * τ ≤ (1 + 4 * cMax * τ) * (1 - cMax * τ) := by
      have hsq : 0 ≤ cMax * τ * (1 - 2 * (cMax * τ)) :=
        mul_nonneg (mul_nonneg hcMax_pos.le hτ.le) (by linarith only [hle_half])
      linarith only [hsq, show (1 + 4 * cMax * τ) * (1 - cMax * τ) - (1 + cMax * τ) =
        2 * (cMax * τ * (1 - 2 * (cMax * τ))) by ring]
    have hr_le : (cHat * Chat + 7) * Ce ^ 2 * (τ ^ 2 + δh) ^ 2 ≤
        (1 - cMax * τ) * (2 * (cHat * Chat + 7) * Ce ^ 2 * (τ ^ 2 + δh) ^ 2) := by
      have hnn : 0 ≤ 2 * (cHat * Chat + 7) * Ce ^ 2 * (τ ^ 2 + δh) ^ 2 := by positivity
      calc (cHat * Chat + 7) * Ce ^ 2 * (τ ^ 2 + δh) ^ 2
          = (1 / 2 : ℝ) * (2 * (cHat * Chat + 7) * Ce ^ 2 * (τ ^ 2 + δh) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hle_half]) hnn
    have hw0_nn : 0 ≤ w0 := by linarith only [ha0_nn, hs0_nn, hw0_ge]
    have h1m := mul_le_mul_of_nonneg_right h1p_le hw0_nn
    have h2m := mul_le_mul_of_nonneg_left hr_le hτ.le
    exact le_of_mul_le_mul_left (by
      change (1 - cMax * τ) * w1 ≤
        (1 - cMax * τ) * ((1 + 4 * cMax * τ) * w0 +
          τ * (2 * (cHat * Chat + 7) * Ce ^ 2 * (τ ^ 2 + δh) ^ 2))
      linarith only [hsum_step, hw0_term, hw1_term, h1m, h2m,
        show (1 - cMax * τ) * w1 = w1 - cMax * τ * w1 by ring,
        show (1 + cMax * τ) * w0 = w0 + cMax * τ * w0 by ring,
        show (1 - cMax * τ) * ((1 + 4 * cMax * τ) * w0 +
            τ * (2 * (cHat * Chat + 7) * Ce ^ 2 * (τ ^ 2 + δh) ^ 2)) =
          ((1 + 4 * cMax * τ) * (1 - cMax * τ)) * w0 +
            τ * ((1 - cMax * τ) * (2 * (cHat * Chat + 7) * Ce ^ 2 * (τ ^ 2 + δh) ^ 2)) by ring])
      (by linarith only [hle_half])
  have hnτ : (n : ℝ) * τ ≤ T := (le_div_iff₀ hτ).mp
    ((Nat.cast_le.mpr hn).trans (Nat.floor_le (div_nonneg hT.le hτ.le)))
  have hgron := discrete_gronwall_le hW_nn (by positivity)
    (by positivity : 0 ≤ 2 * (cHat * Chat + 7) * Ce ^ 2 * (τ ^ 2 + δh) ^ 2) hτ hnτ hrec
  have hWn_bound : W n ≤ (Rconst * (τ ^ 2 + δh)) ^ 2 := by
    have h0_le : W 0 ≤ C0 ^ 2 * (τ ^ 2 + δh) ^ 2 :=
      hW0.trans ((by ring : (C0 * δh) ^ 2 = C0 ^ 2 * δh ^ 2) ▸
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδh (by linarith [sq_nonneg τ]) 2)
          (sq_nonneg _))
    have hsum_le : W 0 + T * (2 * (cHat * Chat + 7) * Ce ^ 2 * (τ ^ 2 + δh) ^ 2) ≤
        (C0 ^ 2 + 2 * T * (cHat * Chat + 7) * Ce ^ 2) * (τ ^ 2 + δh) ^ 2 := by
      linarith only [h0_le, show T * (2 * (cHat * Chat + 7) * Ce ^ 2 * (τ ^ 2 + δh) ^ 2) =
        (2 * T * (cHat * Chat + 7) * Ce ^ 2) * (τ ^ 2 + δh) ^ 2 by ring]
    have hR_sq : Rconst ^ 2 =
        Real.exp (4 * cMax * T) * (C0 ^ 2 + 2 * T * (cHat * Chat + 7) * Ce ^ 2) + 1 :=
      Real.sq_sqrt (by positivity)
    calc W n ≤ Real.exp (4 * cMax * T) *
            ((C0 ^ 2 + 2 * T * (cHat * Chat + 7) * Ce ^ 2) * (τ ^ 2 + δh) ^ 2) :=
          hgron.trans (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le)
      _ = (Real.exp (4 * cMax * T) * (C0 ^ 2 + 2 * T * (cHat * Chat + 7) * Ce ^ 2)) *
            (τ ^ 2 + δh) ^ 2 := by ring
      _ ≤ Rconst ^ 2 * (τ ^ 2 + δh) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hR_sq]) (sq_nonneg _)
      _ = (Rconst * (τ ^ 2 + δh)) ^ 2 := by ring
  have hWn_bound' :
      aCoeff * (discreteL2Norm L M (u n - uRef ((n : ℝ) * τ))) ^ 2 +
        ε ^ 2 * (discreteVecL2Norm L M (discreteGrad L M (u n - uRef ((n : ℝ) * τ)))) ^ 2 +
        (|s n - sRef ((n : ℝ) * τ)|) ^ 2 ≤ (Rconst * (τ ^ 2 + δh)) ^ 2 := by
    dsimp only [W] at hWn_bound; rwa [sq_abs]
  exact (sum_three_nonneg_le_sqrt_cn
    (discreteL2Norm_nonneg L M (u n - uRef ((n : ℝ) * τ)))
    (discreteVecL2Norm_nonneg L M (discreteGrad L M (u n - uRef ((n : ℝ) * τ))))
    (abs_nonneg (s n - sRef ((n : ℝ) * τ)))
    haCoeff_ge hε hWn_bound' (mul_nonneg hR_pos.le (by positivity))).trans_eq
    (mul_assoc ((1 / min 1 ε) * Real.sqrt 3) Rconst (τ ^ 2 + δh)).symm

end CrankNicolsonErrorDriver

end Papers.arxiv_2203_06829
