module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lili Ju, Xiao Li, and Zhonghua Qiao, "Generalized SAV-Exponential Integrator Schemes for
Allen--Cahn Type Gradient Flows", arXiv:2203.04532, https://arxiv.org/abs/2203.04532
(journal version: SIAM Journal on Numerical Analysis (2022), DOI: 10.1137/21M1446496).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2203_04532.ErrorAnalysisEI1
public import Papers.arxiv_2203_04532.ErrorAnalysisEI2

import Mathlib.Analysis.ODE.ExistUnique

/-!
# Temporal Error Estimate for the Second-Order GSAV-EI2 Scheme (Theorem 3.14)

This module completes the temporal convergence analysis of the second-order generalized
SAV-exponential integrator scheme (GSAV-EI2) from Section 3.2.2 of `arXiv:2203.04532`:

1. **Theorem 3.14**: `gsavEI2_error_estimate` and its floor-index form
   `gsavEI2_error_estimate_of_le_floor`, combining the second-order midpoint truncation bounds
   (`gsavEI2_truncation_bounds_at`, Lemma 3.12 / Appendix A) with the predictor error bound
   (`gsavEI2_pred_error_sq_le`, Lemma 3.13 / Appendix B) and the implicit discrete Gronwall
   inequality (`discrete_gronwall_implicit_zero`) to prove optimal second-order convergence
   $$\|u^n - u_{h,e}(t_n)\| + |s^n - E_{1h}(u_{h,e}(t_n))| \le C_{h,2} \tau^2.$$
2. **Intended-Domain Joint Non-Vacuity Witness**: `doubleWell_error_analysis_witness`, constructing
   a genuine nonconstant semidiscrete double-well Allen--Cahn trajectory $u_{h,e}$ on
   `ZMod 4 × ZMod 4` via Picard--Lindelöf
   (`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt`) and simultaneously instantiating
   Theorem 3.7, Lemma 3.12, Lemma 3.13, and Theorem 3.14.

## Main declarations

* `gsavEI2_error_estimate`, `gsavEI2_error_estimate_of_le_floor`: optimal second-order temporal
  error estimate for GSAV-EI2 (Theorem 3.14).
* `doubleWell_error_analysis_witness`: intended-domain joint non-vacuity witness on a nonconstant
  double-well semidiscrete solution over `ZMod 4 × ZMod 4`.

## Source correspondence

* `GSAV-EI_f.tex` (`arXiv:2203.04532`):
  * Theorem 3.14 (, Eq. (3.38) ):
    `gsavEI2_error_estimate`, `gsavEI2_error_estimate_of_le_floor`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Matrix NNReal Topology

namespace Papers.arxiv_2203_04532

open NumericalAnalysis

/-! ### 1. Exact One-Step Error Identities and Theorem 3.14 -/

section Theorem36

variable {M : ℕ} [NeZero M]

private lemma gsavEI2Step_u_error_eq {h ε κ τ : ℝ} (hτ : τ ≠ 0) {F f σ : ℝ → ℝ}
    (u_e : ℝ → ZMod M × ZMod M → ℝ) (st : (ZMod M × ZMod M → ℝ) × ℝ) (n : ℕ) :
    let t0 := (n : ℝ) * τ
    let t1 := ((n + 1 : ℕ) : ℝ) * τ
    let mid := gsavEI2Mid h ε κ τ F f σ st
    let mid_e := gsavEI2MidExact h F u_e τ n
    let g_mid := gsavFactor h F σ mid.1 mid.2
    let L_mid := gsavLinearOp M h ε κ g_mid
    let u1 := (gsavEI2Step h ε κ τ F f σ st).1
    let e0 := st.1 - u_e t0
    let e1 := u1 - u_e t1
    let dN := gsavNonlinearOp h F f σ κ mid.1 mid.2 mid.1 mid.2 -
      gsavNonlinearOp h F f σ κ mid.1 mid.2 mid_e.1 mid_e.2
    e1 = NormedSpace.exp (-τ • L_mid) *ᵥ e0 +
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L_mid) *ᵥ dN) -
      τ • gsavEI2TruncUAt h ε κ τ g_mid F f σ u_e n := by
  intro t0 t1 mid mid_e g_mid L_mid u1 e0 e1 dN
  have hu1_eq : u1 = NormedSpace.exp (-τ • L_mid) *ᵥ st.1 +
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L_mid) *ᵥ
        gsavNonlinearOp h F f σ κ mid.1 mid.2 mid.1 mid.2) := by
    dsimp only [u1, L_mid, g_mid, mid]
    rw [gsavEI2Step_def]
  have hue_eq : u_e t1 = NormedSpace.exp (-τ • L_mid) *ᵥ u_e t0 +
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L_mid) *ᵥ
        gsavNonlinearOp h F f σ κ mid.1 mid.2 mid_e.1 mid_e.2) +
      τ • gsavEI2TruncUAt h ε κ τ g_mid F f σ u_e n := by
    have h0 := gsavEI2TruncUAt_eq (M := M) (h := h) (ε := ε) (κ := κ) hτ g_mid F f σ u_e n
    have hN_eq : ((fun p ↦ gsavFactor h F σ mid_e.1 mid_e.2 * f (mid_e.1 p)) +
        (κ * g_mid) • mid_e.1) =
        gsavNonlinearOp h F f σ κ mid.1 mid.2 mid_e.1 mid_e.2 := by
      ext p
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gsavNonlinearOp_apply, g_mid]
    simpa only [t0, t1, mid_e, L_mid, hN_eq] using h0
  change u1 - u_e t1 = _
  rw [hu1_eq, hue_eq]
  have h1 : NormedSpace.exp (-τ • L_mid) *ᵥ st.1 - NormedSpace.exp (-τ • L_mid) *ᵥ u_e t0 =
      NormedSpace.exp (-τ • L_mid) *ᵥ e0 := by
    rw [← Matrix.mulVec_sub]
  have h2 : τ • (NumericalAnalysis.phiSeries 1 (-τ • L_mid) *ᵥ
        gsavNonlinearOp h F f σ κ mid.1 mid.2 mid.1 mid.2) -
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L_mid) *ᵥ
        gsavNonlinearOp h F f σ κ mid.1 mid.2 mid_e.1 mid_e.2) =
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L_mid) *ᵥ dN) := by
    rw [← smul_sub, ← Matrix.mulVec_sub]
  calc NormedSpace.exp (-τ • L_mid) *ᵥ st.1 +
        τ • (NumericalAnalysis.phiSeries 1 (-τ • L_mid) *ᵥ
          gsavNonlinearOp h F f σ κ mid.1 mid.2 mid.1 mid.2) -
        (NormedSpace.exp (-τ • L_mid) *ᵥ u_e t0 +
          τ • (NumericalAnalysis.phiSeries 1 (-τ • L_mid) *ᵥ
            gsavNonlinearOp h F f σ κ mid.1 mid.2 mid_e.1 mid_e.2) +
          τ • gsavEI2TruncUAt h ε κ τ g_mid F f σ u_e n)
      = (NormedSpace.exp (-τ • L_mid) *ᵥ st.1 - NormedSpace.exp (-τ • L_mid) *ᵥ u_e t0) +
        (τ • (NumericalAnalysis.phiSeries 1 (-τ • L_mid) *ᵥ
            gsavNonlinearOp h F f σ κ mid.1 mid.2 mid.1 mid.2) -
          τ • (NumericalAnalysis.phiSeries 1 (-τ • L_mid) *ᵥ
            gsavNonlinearOp h F f σ κ mid.1 mid.2 mid_e.1 mid_e.2)) -
        τ • gsavEI2TruncUAt h ε κ τ g_mid F f σ u_e n := by abel
    _ = _ := by rw [h1, h2]

private lemma gsavEI2Step_s_error_sub_eq {h ε κ τ : ℝ} (hτ : τ ≠ 0) {F f σ : ℝ → ℝ}
    (u_e : ℝ → ZMod M × ZMod M → ℝ) (st : (ZMod M × ZMod M → ℝ) × ℝ) (n : ℕ) :
    let t0 := (n : ℝ) * τ
    let t1 := ((n + 1 : ℕ) : ℝ) * τ
    let pred := gsavEI2Pred h ε κ τ F f σ st
    let mid := gsavEI2Mid h ε κ τ F f σ st
    let mid_e := gsavEI2MidExact h F u_e τ n
    let g_mid := gsavFactor h F σ mid.1 mid.2
    let g_mide := gsavFactor h F σ mid_e.1 mid_e.2
    let st1 := gsavEI2Step h ε κ τ F f σ st
    let e0 := st.1 - u_e t0
    let e1 := st1.1 - u_e t1
    let ep1 := pred.1 - u_e t1
    let es0 := st.2 - bulkEnergy h F (u_e t0)
    let es1 := st1.2 - bulkEnergy h F (u_e t1)
    es1 - es0 =
      discInner h (fun p ↦ g_mide * f (mid_e.1 p) - g_mid * f (mid.1 p)) (u_e t1 - u_e t0) -
        g_mid * discInner h (fun p ↦ f (mid.1 p)) (e1 - e0) +
        (κ / 2) * g_mid * discInner h (st1.1 - pred.1) (e1 - e0) +
        (κ / 2) * g_mid * discInner h (e1 - ep1) (u_e t1 - u_e t0) -
        τ * gsavEI2TruncS h τ F f σ u_e n := by
  intro t0 t1 pred mid mid_e g_mid g_mide st1 e0 e1 ep1 es0 es1
  have hs1 : st1.2 - st.2 =
      -g_mid * discInner h (fun p ↦ f (mid.1 p)) (st1.1 - st.1) +
        (κ / 2) * g_mid * discInner h (st1.1 - pred.1) (st1.1 - st.1) := by
    have hdef : st1.2 = st.2 - g_mid * discInner h (fun p ↦ f (mid.1 p)) (st1.1 - st.1) +
        (κ / 2) * g_mid * discInner h (st1.1 - pred.1) (st1.1 - st.1) := by
      dsimp only [st1, pred, mid, g_mid]; rw [gsavEI2Step_def]
    linarith
  have hs_ex : bulkEnergy h F (u_e t1) = bulkEnergy h F (u_e t0) -
      g_mide * discInner h (fun p ↦ f (mid_e.1 p)) (u_e t1 - u_e t0) +
      τ * gsavEI2TruncS h τ F f σ u_e n :=
    gsavEI2TruncS_eq (M := M) (h := h) hτ F f σ u_e n
  have hu_split : st1.1 - st.1 = (e1 - e0) + (u_e t1 - u_e t0) := by
    dsimp only [e1, e0]; abel
  have hup_eq : st1.1 - pred.1 = e1 - ep1 := by
    dsimp only [e1, ep1]; abel
  have hinner_f : g_mid * discInner h (fun p ↦ f (mid.1 p)) (st1.1 - st.1) =
      g_mid * discInner h (fun p ↦ f (mid.1 p)) (e1 - e0) +
        discInner h (fun p ↦ g_mid * f (mid.1 p)) (u_e t1 - u_e t0) := by
    rw [hu_split, discInner_add_right, mul_add]
    congr 1
    have heq : (fun p ↦ g_mid * f (mid.1 p)) = g_mid • (fun p ↦ f (mid.1 p)) := rfl
    rw [heq, discInner_smul_left]
  have hinner_fe : g_mide * discInner h (fun p ↦ f (mid_e.1 p)) (u_e t1 - u_e t0) =
      discInner h (fun p ↦ g_mide * f (mid_e.1 p)) (u_e t1 - u_e t0) := by
    have heq : (fun p ↦ g_mide * f (mid_e.1 p)) = g_mide • (fun p ↦ f (mid_e.1 p)) := rfl
    rw [heq, discInner_smul_left]
  have hinner_sub : discInner h (fun p ↦ g_mide * f (mid_e.1 p)) (u_e t1 - u_e t0) -
      discInner h (fun p ↦ g_mid * f (mid.1 p)) (u_e t1 - u_e t0) =
      discInner h (fun p ↦ g_mide * f (mid_e.1 p) - g_mid * f (mid.1 p)) (u_e t1 - u_e t0) := by
    rw [← discInner_sub_left]; rfl
  have hinner_stab : discInner h (st1.1 - pred.1) (st1.1 - st.1) =
      discInner h (st1.1 - pred.1) (e1 - e0) +
        discInner h (e1 - ep1) (u_e t1 - u_e t0) := by
    rw [hu_split, discInner_add_right, hup_eq]
  have hs1' : st1.2 - st.2 =
      -g_mid * discInner h (fun p ↦ f (mid.1 p)) (e1 - e0) -
        discInner h (fun p ↦ g_mid * f (mid.1 p)) (u_e t1 - u_e t0) +
        (κ / 2) * g_mid * discInner h (st1.1 - pred.1) (e1 - e0) +
        (κ / 2) * g_mid * discInner h (e1 - ep1) (u_e t1 - u_e t0) := by
    rw [hs1, neg_mul, hinner_f, hinner_stab]; ring
  change (st1.2 - bulkEnergy h F (u_e t1)) - (st.2 - bulkEnergy h F (u_e t0)) = _
  linarith [hs1', hs_ex, hinner_fe, hinner_sub]

private lemma discL2Norm_mid_sub_le (h : ℝ) (u0 u1 ue0 ue1 : ZMod M × ZMod M → ℝ) :
    discL2Norm h ((1 / 2 : ℝ) • (u0 + u1) - (1 / 2 : ℝ) • (ue0 + ue1)) ≤
      (1 / 2 : ℝ) * (discL2Norm h (u0 - ue0) + discL2Norm h (u1 - ue1)) := by
  have heq : (1 / 2 : ℝ) • (u0 + u1) - (1 / 2 : ℝ) • (ue0 + ue1) =
      (1 / 2 : ℝ) • ((u0 - ue0) + (u1 - ue1)) := by
    ext p; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, discL2Norm_smul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (discL2Norm_add_le h _ _) (by positivity)

private lemma abs_mid_sub_le (s0 s1 se0 se1 : ℝ) :
    |(s0 + s1) / 2 - (se0 + se1) / 2| ≤ (1 / 2 : ℝ) * (|s0 - se0| + |s1 - se1|) := by
  have heq : (s0 + s1) / 2 - (se0 + se1) / 2 = (1 / 2 : ℝ) * ((s0 - se0) + (s1 - se1)) := by ring
  rw [heq, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

private lemma sq_sum_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private lemma sq_sum_three_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma exact_sol_diff_bound_ei2 {h ε T : ℝ} (hh : 0 ≤ h) (hT : 0 ≤ T)
    {f : ℝ → ℝ} (hf : Continuous f) {u_e : ℝ → ZMod M × ZMod M → ℝ}
    (hu_e : IsSemidiscreteSolutionOn h ε f T u_e) :
    ∃ K_ue ≥ 0, ∀ t0 τ : ℝ, 0 ≤ τ → t0 ∈ Set.Icc 0 T → t0 + τ ∈ Set.Icc 0 T →
      discL2Norm h (u_e (t0 + τ) - u_e t0) ≤ K_ue * τ := by
  obtain ⟨K_u, hK_u, hlip_u⟩ :=
    exists_norm_sub_le_of_contDiffOn_one hT (hu_e.contDiffOn_one hf)
  refine ⟨((M : ℝ) * h) * K_u, by positivity, fun t0 τ hτ ht0 ht1 ↦ ?_⟩
  refine (discL2Norm_le_discLinfNorm_mul hh _).trans ?_
  have hinf : discLinfNorm (u_e (t0 + τ) - u_e t0) ≤ K_u * τ := by
    rw [discLinfNorm_def]
    exact (hlip_u t0 ht0 (t0 + τ) ht1).trans (by
      rw [show t0 + τ - t0 = τ by ring, abs_of_nonneg hτ])
  nlinarith [mul_nonneg (Nat.cast_nonneg M) hh]

private lemma floor_le_iff_mul_le_ei2 {T τ : ℝ} (hτ : 0 < τ) (hT : 0 < T) {n : ℕ} :
    n ≤ Nat.floor (T / τ) → (n : ℝ) * τ ≤ T := fun hn ↦
  (le_div_iff₀ hτ).mp ((Nat.le_floor_iff (div_nonneg hT.le hτ.le)).mp hn)

/-- Optimal second-order temporal error estimate for the GSAV-EI2 scheme: there exist
$\tau$-independent constants $C_{h,2} > 0$ and $\tau_0 > 0$ such that
$\|u^n - u_{h,e}(t_n)\| + |s^n - E_{1h}(u_{h,e}(t_n))| \le C_{h,2} \tau^2$ whenever
$0 < \tau \le \tau_0$ and $n \tau \le T$. -/
theorem gsavEI2_error_estimate {h ε κ β T : ℝ} {F f σ : ℝ → ℝ}
    (hh : 0 < h) (hβ : 0 < β) (hκpos : 0 < κ) (hT : 0 < T) (hσ : IsGSAVSigma σ)
    (hF : ∀ x, HasDerivAt F (-f x) x) (hf : ContDiff ℝ 2 f)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {uInit : ZMod M × ZMod M → ℝ} (hu0 : discLinfNorm uInit ≤ β)
    {u_e : ℝ → ZMod M × ZMod M → ℝ} (hu_e : IsSemidiscreteSolutionOn h ε f T u_e)
    (hu_e0 : u_e 0 = uInit) :
    ∃ C_h2 > 0, ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ n : ℕ, (n : ℝ) * τ ≤ T →
      discL2Norm h ((gsavEI2Iter h ε κ τ F f σ uInit n).1 - u_e ((n : ℝ) * τ)) +
        |(gsavEI2Iter h ε κ τ F f σ uInit n).2 - bulkEnergy h F (u_e ((n : ℝ) * τ))| ≤
          C_h2 * τ ^ 2 := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  set G_low := gsavEI2GLower h ε β κ T F f σ uInit
  set G_up := gsavGUpper h ε β F σ uInit
  set M_h := gsavMh h ε β κ F σ uInit
  set a_lo := G_low * κ
  set F_0 := c0NormOn β f
  have hG_low_pos : 0 < G_low := gsavEI2GLower_pos h ε β κ T F f hσ.pos uInit
  have hG_up_pos : 0 < G_up := gsavGUpper_pos h ε β F hσ.pos uInit
  have hM_h_pos : 0 < M_h := gsavMh_pos h ε β hκpos F hσ.pos uInit
  have ha_lo_pos : 0 < a_lo := mul_pos hG_low_pos hκpos
  have hF0_nn : 0 ≤ F_0 := c0NormOn_nonneg hβ.le f
  let S_min := min (gsavEI2SLower h ε β κ T F f σ uInit) (-bulkEnergyBound M h β F)
  let S_max := max (discEnergy h ε F uInit) (bulkEnergyBound M h β F)
  have hB_nn : 0 ≤ bulkEnergyBound M h β F := bulkEnergyBound_nonneg M h hβ.le F
  have hS : S_min ≤ S_max :=
    (min_le_right _ _).trans ((neg_le_self hB_nn).trans (le_max_right _ _))
  obtain ⟨C_g, hC_g, hlip_gen⟩ :=
    gsav_nonlinear_lipschitz (M := M) hh.le hβ.le hS hF hf1 hσ
  obtain ⟨C_eh2, hC_eh2, htrunc2⟩ := gsavEI2_truncation_bounds_at
    hh hκpos.le hT hG_up_pos.le hF hf hσ hu_e
  obtain ⟨C_tilde, hC_tilde, C_eh1, hC_eh1, τ_pred, hτ_pred, hpred_bd⟩ :=
    gsavEI2_pred_error_sq_le hh hβ hκpos hT hσ hF hf1 hfβ hfnβ hκ hu0 hu_e hu_e0
  obtain ⟨K_ue, hK_ue, hue_diff⟩ := exact_sol_diff_bound_ei2 hh.le hT.le hf.continuous hu_e
  -- Uniform bound on $b_{\mathrm{bd}}$ in the $s$-error equation
  let b_bd := G_up * F_0 * ((M : ℝ) * h) +
    κ * G_up * β * ((M : ℝ) * h) * (M_h + G_up * κ) * T
  have hb_bd_nn : 0 ≤ b_bd := by dsimp only [b_bd]; positivity
  -- Coefficients for the combined one-step quadratic inequality
  let A_f := (1 / 2 : ℝ) * C_g * K_ue
  let A_st := (κ / 2) * G_up * K_ue
  let c_u0_raw := 8 * M_h ^ 2 + 8 * a_lo ^ 2 + 8 * (C_g + G_up * κ) ^ 2 + 12 * A_f ^ 2
  let c_s0_raw := 8 * C_g ^ 2 + 12 * A_f ^ 2
  let c_up_raw := 8 * (C_g + G_up * κ) ^ 2 + 12 * A_f ^ 2 + 6 * A_st ^ 2
  let c_sp_raw := 8 * C_g ^ 2 + 12 * A_f ^ 2
  let c_p := max c_up_raw c_sp_raw
  let c_u1_raw := 6 * A_st ^ 2
  let c_s1_raw := 2 + 2 * b_bd ^ 2
  let c_u_tot := c_u0_raw + c_p * C_tilde
  let c_s_tot := c_s0_raw + c_p * C_tilde
  let C_gron := max (c_u_tot / a_lo + c_s_tot) (c_u1_raw / a_lo + c_s1_raw)
  have hC_gron_nn : 0 ≤ C_gron := by
    have : 0 ≤ c_u1_raw / a_lo + c_s1_raw := by dsimp only [c_u1_raw, c_s1_raw, A_st]; positivity
    exact this.trans (le_max_right _ _)
  let R_coef := c_p * C_tilde * C_eh1 ^ 2 + 9 * C_eh2 ^ 2
  have hR_coef_pos : 0 < R_coef := by
    have h1 : 0 ≤ c_p * C_tilde * C_eh1 ^ 2 := by
      have : 0 ≤ c_p := (by dsimp only [c_sp_raw, A_f]; positivity : 0 ≤ c_sp_raw).trans
        (le_max_right _ _)
      positivity
    have h2 : 0 < 9 * C_eh2 ^ 2 := by positivity
    linarith
  let τ₀ := min τ_pred (min M_h⁻¹ (1 / (2 * max 1 C_gron)))
  have hτ₀_pos : 0 < τ₀ := lt_min hτ_pred (lt_min (inv_pos.mpr hM_h_pos) (by positivity))
  let K := 2 * T * Real.exp (4 * C_gron * T) * R_coef
  have hK_pos : 0 < K := by positivity
  let C_h2 := Real.sqrt (K / a_lo) + Real.sqrt K
  have hC_h2_pos : 0 < C_h2 :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (div_pos hK_pos ha_lo_pos)) (Real.sqrt_nonneg _)
  refine ⟨C_h2, hC_h2_pos, τ₀, hτ₀_pos, fun τ hτ hτ₀ n hn ↦ ?_⟩
  let N := Nat.floor (T / τ)
  have hN_le : (N : ℝ) * τ ≤ T := (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg hT.le hτ.le))
  have hn_le_N : n ≤ N := (Nat.le_floor_iff (div_nonneg hT.le hτ.le)).mpr ((le_div_iff₀ hτ).mpr hn)
  have hτ_le_pred : τ ≤ τ_pred := hτ₀.trans (min_le_left _ _)
  have hτM : τ * M_h ≤ 1 := by
    have h1 : τ ≤ M_h⁻¹ := hτ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc τ * M_h ≤ M_h⁻¹ * M_h := mul_le_mul_of_nonneg_right h1 hM_h_pos.le
      _ = 1 := inv_mul_cancel₀ hM_h_pos.ne'
  have hCgron_τ : C_gron * τ ≤ 1 / 2 := by
    have h1 : τ ≤ 1 / (2 * max 1 C_gron) :=
      hτ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmax_pos : 0 < max 1 C_gron := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    calc C_gron * τ ≤ max 1 C_gron * (1 / (2 * max 1 C_gron)) :=
          mul_le_mul (le_max_right _ _) h1 hτ.le hmax_pos.le
      _ = 1 / 2 := by field_simp [hmax_pos.ne']
  let E : ℕ → ℝ := fun k ↦
    a_lo * discL2Norm h ((gsavEI2Iter h ε κ τ F f σ uInit k).1 - u_e ((k : ℝ) * τ)) ^ 2 +
      ((gsavEI2Iter h ε κ τ F f σ uInit k).2 - bulkEnergy h F (u_e ((k : ℝ) * τ))) ^ 2
  have hE0 : E 0 = 0 := by simp [E, hu_e0]
  have hstep : ∀ k < N, E (k + 1) - E k ≤
      C_gron * τ * (E k + E (k + 1)) + τ * (R_coef * τ ^ 4) := by
    intro k hk
    have hk1_le_T : ((k + 1 : ℕ) : ℝ) * τ ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hτ.le).trans hN_le
    have hk_le_T : (k : ℝ) * τ ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le) hτ.le).trans hN_le
    have hτ_le_T : τ ≤ T := by
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      calc τ = 1 * τ := (one_mul τ).symm
        _ ≤ ((k + 1 : ℕ) : ℝ) * τ := mul_le_mul_of_nonneg_right h1 hτ.le
        _ ≤ T := hk1_le_T
    set st := gsavEI2Iter h ε κ τ F f σ uInit k
    set st1 := gsavEI2Iter h ε κ τ F f σ uInit (k + 1)
    set pred := gsavEI2Pred h ε κ τ F f σ st
    set mid := gsavEI2Mid h ε κ τ F f σ st
    set mid_e := gsavEI2MidExact h F u_e τ k
    set t_k := (k : ℝ) * τ
    set t_k1 := ((k + 1 : ℕ) : ℝ) * τ
    have htk1_eq : t_k1 = t_k + τ := by dsimp only [t_k1, t_k]; push_cast; ring
    have htk_mem : t_k ∈ Set.Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg k) hτ.le, hk_le_T⟩
    have htk1_mem : t_k1 ∈ Set.Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg _) hτ.le, hk1_le_T⟩
    obtain ⟨_, _, hmid_s_lo, _, ⟨hg_lo, hg_hi⟩⟩ :=
      gsavEI2_s_and_g_bounds (ε := ε) hh hβ hκpos hτ hσ hf1 hF_cont hfβ hfnβ hκ hu0 hk1_le_T
    have hun_inf : discLinfNorm st.1 ≤ β :=
      gsavEI2_mbp (F := F) hβ hτ.le hσ.pos hf1 hfβ hfnβ hκ hu0 k
    have hmid_inf : discLinfNorm mid.1 ≤ β :=
      (gsavEI2Step_mbp (F := F) hβ hτ.le hσ.pos hf1 hfβ hfnβ hκ hun_inf).2.2
    have hmid_s_hi : mid.2 ≤ discEnergy h ε F uInit := by
      have ⟨h1, h2⟩ := gsavEI2_s_le_discEnergy (h := h) (ε := ε) hh.ne' hκpos hτ hσ.pos
        (F := F) (f := f) uInit k
      rw [show mid = gsavEI2Mid h ε κ τ F f σ st from rfl, gsavEI2Mid_def]
      dsimp only; linarith
    have hue0_inf : discLinfNorm (u_e t_k) ≤ β :=
      discLinfNorm_le_of_isSemidiscreteSolutionOn hf1 hfβ hfnβ hu_e (hu_e0 ▸ hu0) t_k htk_mem
    have hue1_inf : discLinfNorm (u_e t_k1) ≤ β :=
      discLinfNorm_le_of_isSemidiscreteSolutionOn hf1 hfβ hfnβ hu_e (hu_e0 ▸ hu0) t_k1 htk1_mem
    have hmide_inf : discLinfNorm mid_e.1 ≤ β := by
      rw [show mid_e.1 = (1 / 2 : ℝ) • (u_e t_k + u_e t_k1) from rfl, discLinfNorm_smul,
        abs_of_nonneg (by positivity)]
      have hadd := (discLinfNorm_add_le (u_e t_k) (u_e t_k1)).trans (add_le_add hue0_inf hue1_inf)
      linarith
    have hmid_s_mem : mid.2 ∈ Set.Icc S_min S_max :=
      ⟨(min_le_left _ _).trans hmid_s_lo, hmid_s_hi.trans (le_max_left _ _)⟩
    have hmide_s_mem : mid_e.2 ∈ Set.Icc S_min S_max := by
      have hb0 := abs_le.mp (abs_bulkEnergy_le_bulkEnergyBound h hF_cont hue0_inf)
      have hb1 := abs_le.mp (abs_bulkEnergy_le_bulkEnergyBound h hF_cont hue1_inf)
      have hmid_snd : mid_e.2 = (bulkEnergy h F (u_e t_k) + bulkEnergy h F (u_e t_k1)) / 2 := by
        dsimp only [mid_e]; rw [gsavEI2MidExact_def]
      have hm_lo : -bulkEnergyBound M h β F ≤ mid_e.2 := by linarith [hb0.1, hb1.1, hmid_snd]
      have hm_hi : mid_e.2 ≤ bulkEnergyBound M h β F := by linarith [hb0.2, hb1.2, hmid_snd]
      exact ⟨(min_le_right _ _).trans hm_lo, hm_hi.trans (le_max_right _ _)⟩
    set g_mid := gsavFactor h F σ mid.1 mid.2
    have hg_pos : 0 < g_mid := hG_low_pos.trans_le hg_lo
    have ha_lo_le : a_lo ≤ κ * g_mid := by
      dsimp only [a_lo]; rw [mul_comm κ g_mid]; exact mul_le_mul_of_nonneg_right hg_lo hκpos.le
    have hM_h_ge : κ * g_mid + ε ^ 2 * (8 / h ^ 2) ≤ M_h := by
      dsimp only [M_h]
      rw [gsavMh_def, mul_comm κ g_mid]
      have hmul := mul_le_mul_of_nonneg_right hg_hi hκpos.le
      have hdiv : ε ^ 2 * (8 / h ^ 2) = 8 * ε ^ 2 / h ^ 2 := by ring
      linarith
    set L_mid := gsavLinearOp M h ε κ g_mid
    have hL_psd : L_mid.PosSemidef := posSemidef_gsavLinearOp M (mul_nonneg hκpos.le hg_pos.le)
    have hspec : ∀ μ ∈ spectrum ℝ L_mid, μ ≤ M_h := fun μ hμ ↦ by
      have hb := (spectrum_gsavLinearOp_bounds M h ε κ g_mid μ hμ).2
      have hmul := mul_le_mul_of_nonneg_right hg_hi hκpos.le
      rw [mul_comm κ g_mid] at hb
      dsimp only [M_h]; rw [gsavMh_def]; linarith
    obtain ⟨hR2u_bd, hR2s_bd⟩ := htrunc2 τ hτ g_mid ⟨hg_pos.le, hg_hi⟩ k hk1_le_T
    set e0 := st.1 - u_e t_k
    set e1 := st1.1 - u_e t_k1
    set ep1 := pred.1 - u_e t_k1
    set es0 := st.2 - bulkEnergy h F (u_e t_k)
    set es1 := st1.2 - bulkEnergy h F (u_e t_k1)
    set esp1 := pred.2 - bulkEnergy h F (u_e t_k1)
    set dN := gsavNonlinearOp h F f σ κ mid.1 mid.2 mid.1 mid.2 -
      gsavNonlinearOp h F f σ κ mid.1 mid.2 mid_e.1 mid_e.2
    set res := τ • gsavEI2TruncUAt h ε κ τ g_mid F f σ u_e k
    -- Midpoint error bounds
    have hmid_u_diff : discL2Norm h (mid.1 - mid_e.1) ≤
        (1 / 2 : ℝ) * (discL2Norm h e0 + discL2Norm h ep1) :=
      discL2Norm_mid_sub_le h st.1 pred.1 (u_e t_k) (u_e t_k1)
    have hmid_s_diff : |mid.2 - mid_e.2| ≤ (1 / 2 : ℝ) * (|es0| + |esp1|) :=
      abs_mid_sub_le st.2 pred.2 (bulkEnergy h F (u_e t_k)) (bulkEnergy h F (u_e t_k1))
    -- Nonlinear Lipschitz bound at midpoint
    have hlip_mid : discL2Norm h (fun p ↦
        g_mid * f (mid.1 p) - gsavFactor h F σ mid_e.1 mid_e.2 * f (mid_e.1 p)) ≤
        C_g * (discL2Norm h (mid.1 - mid_e.1) + |mid.2 - mid_e.2|) :=
      hlip_gen mid.1 mid_e.1 mid.2 mid_e.2 hmid_inf hmide_inf hmid_s_mem hmide_s_mem
    have hdN_le : discL2Norm h dN ≤
        ((C_g + G_up * κ) / 2) * (discL2Norm h e0 + discL2Norm h ep1) +
          (C_g / 2) * (|es0| + |esp1|) := by
      have h0 := discL2Norm_gsavNonlinearOp_sub_le hκpos.le hg_pos.le hg_hi hlip_mid
      have h1 : (C_g + G_up * κ) * discL2Norm h (mid.1 - mid_e.1) ≤
          ((C_g + G_up * κ) / 2) * (discL2Norm h e0 + discL2Norm h ep1) := by
        have hm := mul_le_mul_of_nonneg_left hmid_u_diff (by positivity : 0 ≤ C_g + G_up * κ)
        linarith
      have h2 : C_g * |mid.2 - mid_e.2| ≤ (C_g / 2) * (|es0| + |esp1|) := by
        have hm := mul_le_mul_of_nonneg_left hmid_s_diff hC_g.le
        linarith
      exact h0.trans (add_le_add h1 h2)
    have hdN_sq : discL2Norm h dN ^ 2 ≤
        (C_g + G_up * κ) ^ 2 * (discL2Norm h e0 ^ 2 + discL2Norm h ep1 ^ 2) +
          C_g ^ 2 * (es0 ^ 2 + esp1 ^ 2) := by
      have hsq := pow_le_pow_left₀ (discL2Norm_nonneg _ _) hdN_le 2
      have h4 := sq_sum_four_le
        (((C_g + G_up * κ) / 2) * discL2Norm h e0)
        (((C_g + G_up * κ) / 2) * discL2Norm h ep1)
        ((C_g / 2) * |es0|) ((C_g / 2) * |esp1|)
      have hrew : ((C_g + G_up * κ) / 2) * (discL2Norm h e0 + discL2Norm h ep1) +
          (C_g / 2) * (|es0| + |esp1|) =
          ((C_g + G_up * κ) / 2) * discL2Norm h e0 +
            ((C_g + G_up * κ) / 2) * discL2Norm h ep1 +
            (C_g / 2) * |es0| + (C_g / 2) * |esp1| := by ring
      rw [hrew] at hsq
      refine hsq.trans (h4.trans_eq ?_)
      rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]
      ring
    -- One-step $u$-error energy inequality
    have heq_u : e1 = NormedSpace.exp (-τ • ((κ * g_mid) • (1 : Matrix (ZMod M × ZMod M)
        (ZMod M × ZMod M) ℝ) - ε ^ 2 • discreteLaplacian M h)) *ᵥ e0 +
        τ • (NumericalAnalysis.phiSeries 1 (-τ • ((κ * g_mid) • 1 -
          ε ^ 2 • discreteLaplacian M h)) *ᵥ dN) - res := by
      have h0 : e1 = NormedSpace.exp (-τ • L_mid) *ᵥ e0 +
          τ • (NumericalAnalysis.phiSeries 1 (-τ • L_mid) *ᵥ dN) - res :=
        gsavEI2Step_u_error_eq (M := M) (h := h) (ε := ε) (κ := κ) (F := F) (f := f)
          (σ := σ) hτ.ne' u_e st k
      simpa only [L_mid, gsavLinearOp_def] using h0
    have hres_bd : discL2Norm h ((1 + τ • ((κ * g_mid) • 1 - ε ^ 2 • discreteLaplacian M h)) *ᵥ
        res) ≤ 2 * τ * (C_eh2 * τ ^ 2) := by
      open scoped Matrix.Norms.L2Operator in
      have hQ_op : ‖(1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) + τ • L_mid‖ ≤ 2 :=
        (l2_opNorm_one_add_smul_le hL_psd hM_h_pos.le hspec hτ.le).trans (by linarith)
      have hnorm : discL2Norm h ((1 + τ • L_mid) *ᵥ res) ≤ 2 * (τ * (C_eh2 * τ ^ 2)) := by
        calc discL2Norm h ((1 + τ • L_mid) *ᵥ res)
            ≤ (open scoped Matrix.Norms.L2Operator in ‖1 + τ • L_mid‖) * discL2Norm h res :=
              discL2Norm_mulVec_le_l2OpNorm h _ _
          _ ≤ 2 * (τ * (C_eh2 * τ ^ 2)) := by
              refine mul_le_mul hQ_op ?_ (discL2Norm_nonneg _ _) (by norm_num)
              dsimp only [res]
              rw [discL2Norm_smul, abs_of_pos hτ]
              exact mul_le_mul_of_nonneg_left hR2u_bd hτ.le
      simpa only [L_mid, gsavLinearOp_def, mul_assoc] using hnorm
    have hu_step := oneStep_u_error_energy_le hτ ha_lo_pos.le ha_lo_le hM_h_ge hτM heq_u hres_bd
    -- One-step $s$-error inequality
    have hs_diff : |es1 - es0| ≤
        τ * (A_f * (discL2Norm h e0 + discL2Norm h ep1 + |es0| + |esp1|) +
          A_st * (discL2Norm h e1 + discL2Norm h ep1) +
          b_bd * discL2Norm h (τ⁻¹ • (e1 - e0)) + C_eh2 * τ ^ 2) := by
      have hs_eq := gsavEI2Step_s_error_sub_eq (M := M) (h := h) (ε := ε) (κ := κ) (F := F)
        (f := f) (σ := σ) hτ.ne' u_e st k
      change es1 - es0 = _ at hs_eq
      rw [hs_eq]
      have hue_d : discL2Norm h (u_e t_k1 - u_e t_k) ≤ K_ue * τ := by
        rw [htk1_eq]
        exact hue_diff t_k τ hτ.le htk_mem (htk1_eq ▸ htk1_mem)
      have hterm1 : |discInner h (fun p ↦
            gsavFactor h F σ mid_e.1 mid_e.2 * f (mid_e.1 p) - g_mid * f (mid.1 p))
            (u_e t_k1 - u_e t_k)| ≤
          τ * (A_f * (discL2Norm h e0 + discL2Norm h ep1 + |es0| + |esp1|)) := by
        have hneg : (fun p ↦ gsavFactor h F σ mid_e.1 mid_e.2 * f (mid_e.1 p) -
            g_mid * f (mid.1 p)) =
            -(fun p ↦ g_mid * f (mid.1 p) -
              gsavFactor h F σ mid_e.1 mid_e.2 * f (mid_e.1 p)) := by
          ext p; simp only [Pi.neg_apply]; ring
        have hnl_bd : discL2Norm h (fun p ↦
            gsavFactor h F σ mid_e.1 mid_e.2 * f (mid_e.1 p) - g_mid * f (mid.1 p)) ≤
            (C_g / 2) * (discL2Norm h e0 + discL2Norm h ep1 + |es0| + |esp1|) := by
          rw [hneg, discL2Norm_neg]
          refine hlip_mid.trans ?_
          have hsum := add_le_add hmid_u_diff hmid_s_diff
          have hm := mul_le_mul_of_nonneg_left hsum hC_g.le
          linarith
        have hsum_nn : 0 ≤ (C_g / 2) * (discL2Norm h e0 + discL2Norm h ep1 + |es0| + |esp1|) :=
          mul_nonneg (div_nonneg hC_g.le zero_le_two)
            (add_nonneg (add_nonneg (add_nonneg (discL2Norm_nonneg _ _) (discL2Norm_nonneg _ _))
              (abs_nonneg _)) (abs_nonneg _))
        calc |discInner h _ (u_e t_k1 - u_e t_k)|
            ≤ discL2Norm h (fun p ↦ gsavFactor h F σ mid_e.1 mid_e.2 * f (mid_e.1 p) -
                  g_mid * f (mid.1 p)) * discL2Norm h (u_e t_k1 - u_e t_k) :=
              abs_discInner_le h _ _
          _ ≤ ((C_g / 2) * (discL2Norm h e0 + discL2Norm h ep1 + |es0| + |esp1|)) *
                (K_ue * τ) :=
              mul_le_mul hnl_bd hue_d (discL2Norm_nonneg _ _) hsum_nn
          _ = τ * (A_f * (discL2Norm h e0 + discL2Norm h ep1 + |es0| + |esp1|)) := by
              dsimp only [A_f]; ring
      have hterm2 : |g_mid * discInner h (fun p ↦ f (mid.1 p)) (e1 - e0)| ≤
          τ * ((G_up * F_0 * ((M : ℝ) * h)) * discL2Norm h (τ⁻¹ • (e1 - e0))) := by
        have hf_mid : discL2Norm h (fun p ↦ f (mid.1 p)) ≤ F_0 * ((M : ℝ) * h) := by
          refine (discL2Norm_le_discLinfNorm_mul hh.le (fun p ↦ f (mid.1 p))).trans ?_
          refine mul_le_mul_of_nonneg_right ((discLinfNorm_le_iff hF0_nn).mpr fun p ↦
            abs_le_c0NormOn hf.continuous.continuousOn
              (abs_le.mp ((abs_apply_le_discLinfNorm mid.1 p).trans hmid_inf))) (by positivity)
        have he10 : discL2Norm h (e1 - e0) = τ * discL2Norm h (τ⁻¹ • (e1 - e0)) := by
          rw [discL2Norm_smul, abs_inv, abs_of_pos hτ]; field_simp [hτ.ne']
        rw [abs_mul, abs_of_pos hg_pos]
        calc g_mid * |discInner h (fun p ↦ f (mid.1 p)) (e1 - e0)|
            ≤ G_up * (discL2Norm h (fun p ↦ f (mid.1 p)) * discL2Norm h (e1 - e0)) :=
              mul_le_mul hg_hi (abs_discInner_le h _ _) (abs_nonneg _) hG_up_pos.le
          _ ≤ G_up * ((F_0 * ((M : ℝ) * h)) * (τ * discL2Norm h (τ⁻¹ • (e1 - e0)))) := by
              rw [he10]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hf_mid
                  (mul_nonneg hτ.le (discL2Norm_nonneg _ _))) hG_up_pos.le
          _ = τ * ((G_up * F_0 * ((M : ℝ) * h)) * discL2Norm h (τ⁻¹ • (e1 - e0))) := by ring
      have hterm3 : |(κ / 2) * g_mid * discInner h (st1.1 - pred.1) (e1 - e0)| ≤
          τ * ((κ * G_up * β * ((M : ℝ) * h) * (M_h + G_up * κ) * T) *
            discL2Norm h (τ⁻¹ • (e1 - e0))) := by
        have hdiff_up := (gsavEI2_discL2Norm_sub_le (ε := ε) hh hβ hκpos hτ hσ hf1 hF_cont
          hfβ hfnβ hκ hu0 k).2.2
        have hdiff_T : discL2Norm h (st1.1 - pred.1) ≤
            2 * T * β * ((M : ℝ) * h) * (M_h + G_up * κ) := by
          have hfac_nn : 0 ≤ β * ((M : ℝ) * h) * (M_h + G_up * κ) := by positivity
          calc discL2Norm h (st1.1 - pred.1)
              ≤ 2 * (τ * β * ((M : ℝ) * h) * (M_h + G_up * κ)) := hdiff_up
            _ = 2 * τ * (β * ((M : ℝ) * h) * (M_h + G_up * κ)) := by ring
            _ ≤ 2 * T * (β * ((M : ℝ) * h) * (M_h + G_up * κ)) :=
                mul_le_mul_of_nonneg_right (by linarith) hfac_nn
            _ = 2 * T * β * ((M : ℝ) * h) * (M_h + G_up * κ) := by ring
        have he10 : discL2Norm h (e1 - e0) = τ * discL2Norm h (τ⁻¹ • (e1 - e0)) := by
          rw [discL2Norm_smul, abs_inv, abs_of_pos hτ]; field_simp [hτ.ne']
        rw [abs_mul, abs_of_nonneg (mul_nonneg (div_nonneg hκpos.le zero_le_two) hg_pos.le)]
        calc (κ / 2) * g_mid * |discInner h (st1.1 - pred.1) (e1 - e0)|
            ≤ (κ / 2) * G_up * (discL2Norm h (st1.1 - pred.1) * discL2Norm h (e1 - e0)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hg_hi (by positivity))
                (abs_discInner_le h _ _) (abs_nonneg _) (by positivity)
          _ ≤ (κ / 2) * G_up * ((2 * T * β * ((M : ℝ) * h) * (M_h + G_up * κ)) *
                (τ * discL2Norm h (τ⁻¹ • (e1 - e0)))) := by
              rw [he10]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hdiff_T
                  (mul_nonneg hτ.le (discL2Norm_nonneg _ _))) (by positivity)
          _ = τ * ((κ * G_up * β * ((M : ℝ) * h) * (M_h + G_up * κ) * T) *
                discL2Norm h (τ⁻¹ • (e1 - e0))) := by ring
      have hterm4 : |(κ / 2) * g_mid * discInner h (e1 - ep1) (u_e t_k1 - u_e t_k)| ≤
          τ * (A_st * (discL2Norm h e1 + discL2Norm h ep1)) := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (div_nonneg hκpos.le zero_le_two) hg_pos.le)]
        calc (κ / 2) * g_mid * |discInner h (e1 - ep1) (u_e t_k1 - u_e t_k)|
            ≤ (κ / 2) * G_up * (discL2Norm h (e1 - ep1) * discL2Norm h (u_e t_k1 - u_e t_k)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hg_hi (by positivity))
                (abs_discInner_le h _ _) (abs_nonneg _) (by positivity)
          _ ≤ (κ / 2) * G_up * ((discL2Norm h e1 + discL2Norm h ep1) * (K_ue * τ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (discL2Norm_sub_le h e1 ep1) hue_d (discL2Norm_nonneg _ _)
                  (add_nonneg (discL2Norm_nonneg _ _) (discL2Norm_nonneg _ _))) (by positivity)
          _ = τ * (A_st * (discL2Norm h e1 + discL2Norm h ep1)) := by dsimp only [A_st]; ring
      have hterm5 : |τ * gsavEI2TruncS h τ F f σ u_e k| ≤ τ * (C_eh2 * τ ^ 2) := by
        rw [abs_mul, abs_of_pos hτ]
        exact mul_le_mul_of_nonneg_left hR2s_bd hτ.le
      have htri : |discInner h (fun p ↦ gsavFactor h F σ mid_e.1 mid_e.2 * f (mid_e.1 p) -
              g_mid * f (mid.1 p)) (u_e t_k1 - u_e t_k) -
            g_mid * discInner h (fun p ↦ f (mid.1 p)) (e1 - e0) +
            (κ / 2) * g_mid * discInner h (st1.1 - pred.1) (e1 - e0) +
            (κ / 2) * g_mid * discInner h (e1 - ep1) (u_e t_k1 - u_e t_k) -
            τ * gsavEI2TruncS h τ F f σ u_e k| ≤
          |discInner h (fun p ↦ gsavFactor h F σ mid_e.1 mid_e.2 * f (mid_e.1 p) -
              g_mid * f (mid.1 p)) (u_e t_k1 - u_e t_k)| +
            |g_mid * discInner h (fun p ↦ f (mid.1 p)) (e1 - e0)| +
            |(κ / 2) * g_mid * discInner h (st1.1 - pred.1) (e1 - e0)| +
            |(κ / 2) * g_mid * discInner h (e1 - ep1) (u_e t_k1 - u_e t_k)| +
            |τ * gsavEI2TruncS h τ F f σ u_e k| := by
        have h1 := abs_sub (discInner h (fun p ↦ gsavFactor h F σ mid_e.1 mid_e.2 * f (mid_e.1 p) -
              g_mid * f (mid.1 p)) (u_e t_k1 - u_e t_k) -
            g_mid * discInner h (fun p ↦ f (mid.1 p)) (e1 - e0) +
            (κ / 2) * g_mid * discInner h (st1.1 - pred.1) (e1 - e0) +
            (κ / 2) * g_mid * discInner h (e1 - ep1) (u_e t_k1 - u_e t_k))
          (τ * gsavEI2TruncS h τ F f σ u_e k)
        have h2 := abs_add_le
          (discInner h (fun p ↦ gsavFactor h F σ mid_e.1 mid_e.2 * f (mid_e.1 p) -
              g_mid * f (mid.1 p)) (u_e t_k1 - u_e t_k) -
            g_mid * discInner h (fun p ↦ f (mid.1 p)) (e1 - e0) +
            (κ / 2) * g_mid * discInner h (st1.1 - pred.1) (e1 - e0))
          ((κ / 2) * g_mid * discInner h (e1 - ep1) (u_e t_k1 - u_e t_k))
        have h3 := abs_add_le
          (discInner h (fun p ↦ gsavFactor h F σ mid_e.1 mid_e.2 * f (mid_e.1 p) -
              g_mid * f (mid.1 p)) (u_e t_k1 - u_e t_k) -
            g_mid * discInner h (fun p ↦ f (mid.1 p)) (e1 - e0))
          ((κ / 2) * g_mid * discInner h (st1.1 - pred.1) (e1 - e0))
        have h4 := abs_sub (discInner h (fun p ↦ gsavFactor h F σ mid_e.1 mid_e.2 * f (mid_e.1 p) -
              g_mid * f (mid.1 p)) (u_e t_k1 - u_e t_k))
          (g_mid * discInner h (fun p ↦ f (mid.1 p)) (e1 - e0))
        linarith
      calc _ ≤ _ := htri
        _ ≤ τ * (A_f * (discL2Norm h e0 + discL2Norm h ep1 + |es0| + |esp1|)) +
              τ * ((G_up * F_0 * ((M : ℝ) * h)) * discL2Norm h (τ⁻¹ • (e1 - e0))) +
              τ * ((κ * G_up * β * ((M : ℝ) * h) * (M_h + G_up * κ) * T) *
                discL2Norm h (τ⁻¹ • (e1 - e0))) +
              τ * (A_st * (discL2Norm h e1 + discL2Norm h ep1)) +
              τ * (C_eh2 * τ ^ 2) := by linarith [hterm1, hterm2, hterm3, hterm4, hterm5]
        _ = _ := by dsimp only [b_bd]; ring
    have hs_step := oneStep_s_error_sq_sub_sq_le hτ.le (by
      have hgrp : A_f * (discL2Norm h e0 + discL2Norm h ep1 + |es0| + |esp1|) +
            A_st * (discL2Norm h e1 + discL2Norm h ep1) +
            b_bd * discL2Norm h (τ⁻¹ • (e1 - e0)) + C_eh2 * τ ^ 2 =
          (A_f * (discL2Norm h e0 + discL2Norm h ep1 + |es0| + |esp1|) +
            A_st * (discL2Norm h e1 + discL2Norm h ep1)) +
            b_bd * discL2Norm h (τ⁻¹ • (e1 - e0)) + C_eh2 * τ ^ 2 := by ring
      simpa only [hgrp] using hs_diff)
    -- Bound the squared forcing term in `hs_step`
    have habd_sq : (A_f * (discL2Norm h e0 + discL2Norm h ep1 + |es0| + |esp1|) +
          A_st * (discL2Norm h e1 + discL2Norm h ep1)) ^ 2 ≤
        12 * A_f ^ 2 * (discL2Norm h e0 ^ 2 + discL2Norm h ep1 ^ 2 + es0 ^ 2 + esp1 ^ 2) +
          6 * A_st ^ 2 * (discL2Norm h e1 ^ 2 + discL2Norm h ep1 ^ 2) := by
      have h3 := sq_sum_three_le
        (A_f * (discL2Norm h e0 + discL2Norm h ep1 + |es0| + |esp1|))
        (A_st * discL2Norm h e1) (A_st * discL2Norm h ep1)
      have h4 := sq_sum_four_le (discL2Norm h e0) (discL2Norm h ep1) |es0| |esp1|
      have hmul4 : (A_f * (discL2Norm h e0 + discL2Norm h ep1 + |es0| + |esp1|)) ^ 2 ≤
          4 * A_f ^ 2 * (discL2Norm h e0 ^ 2 + discL2Norm h ep1 ^ 2 + es0 ^ 2 + esp1 ^ 2) := by
        rw [mul_pow]
        have hm := mul_le_mul_of_nonneg_left h4 (sq_nonneg A_f)
        rw [sq_abs, sq_abs] at hm
        linarith
      have hrew : A_f * (discL2Norm h e0 + discL2Norm h ep1 + |es0| + |esp1|) +
            A_st * (discL2Norm h e1 + discL2Norm h ep1) =
          A_f * (discL2Norm h e0 + discL2Norm h ep1 + |es0| + |esp1|) +
            A_st * discL2Norm h e1 + A_st * discL2Norm h ep1 := by ring
      rw [hrew]
      have hst1 : (A_st * discL2Norm h e1) ^ 2 = A_st ^ 2 * discL2Norm h e1 ^ 2 := by ring
      have hst2 : (A_st * discL2Norm h ep1) ^ 2 = A_st ^ 2 * discL2Norm h ep1 ^ 2 := by ring
      have hst_nn : 0 ≤ A_st ^ 2 * (discL2Norm h e1 ^ 2 + discL2Norm h ep1 ^ 2) := by positivity
      linarith [h3, hmul4, hst1, hst2, hst_nn]
    -- Combine $u$- and $s$-step inequalities, canceling $(\tau / 2) \|\delta\|^2$
    have hcomb_raw : a_lo * discL2Norm h e1 ^ 2 - a_lo * discL2Norm h e0 ^ 2 + (es1 ^ 2 - es0 ^ 2) ≤
        τ * (c_u0_raw * discL2Norm h e0 ^ 2 + c_s0_raw * es0 ^ 2) +
          τ * (c_p * (discL2Norm h ep1 ^ 2 + esp1 ^ 2)) +
          τ * (c_u1_raw * discL2Norm h e1 ^ 2 + c_s1_raw * es1 ^ 2) +
          τ * (9 * C_eh2 ^ 2 * τ ^ 4) := by
      have hadd := add_le_add hu_step hs_step
      have h8dN := mul_le_mul_of_nonneg_left hdN_sq (by positivity : 0 ≤ 8 * τ)
      have hτabd := mul_le_mul_of_nonneg_left habd_sq hτ.le
      have hcp_u : c_up_raw * discL2Norm h ep1 ^ 2 ≤ c_p * discL2Norm h ep1 ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      have hcp_s : c_sp_raw * esp1 ^ 2 ≤ c_p * esp1 ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      have hcp_sum : τ * (c_up_raw * discL2Norm h ep1 ^ 2 + c_sp_raw * esp1 ^ 2) ≤
          τ * (c_p * (discL2Norm h ep1 ^ 2 + esp1 ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith [hcp_u, hcp_s]) hτ.le
      have h_rhs_id : ((8 * M_h ^ 2 + 8 * a_lo ^ 2) * τ * discL2Norm h e0 ^ 2 +
            8 * τ * ((C_g + G_up * κ) ^ 2 * (discL2Norm h e0 ^ 2 + discL2Norm h ep1 ^ 2) +
              C_g ^ 2 * (es0 ^ 2 + esp1 ^ 2)) +
            8 * τ * (C_eh2 * τ ^ 2) ^ 2) +
            (τ * (2 + 2 * b_bd ^ 2) * es1 ^ 2 +
              τ * (12 * A_f ^ 2 * (discL2Norm h e0 ^ 2 + discL2Norm h ep1 ^ 2 +
                  es0 ^ 2 + esp1 ^ 2) +
                6 * A_st ^ 2 * (discL2Norm h e1 ^ 2 + discL2Norm h ep1 ^ 2)) +
              τ * (C_eh2 * τ ^ 2) ^ 2) =
          τ * (c_u0_raw * discL2Norm h e0 ^ 2 + c_s0_raw * es0 ^ 2) +
            τ * (c_up_raw * discL2Norm h ep1 ^ 2 + c_sp_raw * esp1 ^ 2) +
            τ * (c_u1_raw * discL2Norm h e1 ^ 2 + c_s1_raw * es1 ^ 2) +
            τ * (9 * C_eh2 ^ 2 * τ ^ 4) := by
        dsimp only [c_u0_raw, c_s0_raw, c_up_raw, c_sp_raw, c_u1_raw, c_s1_raw]; ring
      linarith [hadd, h8dN, hτabd, hcp_sum, h_rhs_id]
    -- Substitute Lemma 3.13 / Appendix B predictor error bound
    have hpred_k : discL2Norm h ep1 ^ 2 + esp1 ^ 2 ≤
        C_tilde * (discL2Norm h e0 ^ 2 + es0 ^ 2) + C_tilde * C_eh1 ^ 2 * τ ^ 4 := by
      have h0 := hpred_bd τ hτ hτ_le_pred k hk1_le_T
      dsimp only at h0
      simpa only [ep1, esp1, e0, es0, t_k, t_k1, sq_abs] using h0
    have hcp_nn : 0 ≤ c_p :=
      (by dsimp only [c_sp_raw, A_f]; positivity : 0 ≤ c_sp_raw).trans (le_max_right _ _)
    have hpred_mul : τ * (c_p * (discL2Norm h ep1 ^ 2 + esp1 ^ 2)) ≤
        τ * (c_p * C_tilde * discL2Norm h e0 ^ 2 + c_p * C_tilde * es0 ^ 2) +
          τ * (c_p * C_tilde * C_eh1 ^ 2 * τ ^ 4) := by
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpred_k hcp_nn) hτ.le
      linarith
    -- Pack into $C_{\mathrm{gron}} \tau (E_k + E_{k+1}) + \tau R_{\mathrm{coef}} \tau^4$
    have hE_k : E k = a_lo * discL2Norm h e0 ^ 2 + es0 ^ 2 := rfl
    have hE_k1 : E (k + 1) = a_lo * discL2Norm h e1 ^ 2 + es1 ^ 2 := rfl
    have hbd_k : c_u_tot * discL2Norm h e0 ^ 2 + c_s_tot * es0 ^ 2 ≤ C_gron * E k := by
      have h1 : c_u_tot * discL2Norm h e0 ^ 2 =
          (c_u_tot / a_lo) * (a_lo * discL2Norm h e0 ^ 2) := by
        field_simp [ha_lo_pos.ne']
      have hcs_nn : 0 ≤ c_s_tot := by
        dsimp only [c_s_tot, c_s0_raw, A_f]; positivity
      have hcu_nn : 0 ≤ c_u_tot / a_lo := by
        have : 0 ≤ c_u_tot := by dsimp only [c_u_tot, c_u0_raw, A_f]; positivity
        exact div_nonneg this ha_lo_pos.le
      have h2 : c_u_tot / a_lo ≤ C_gron := (le_add_of_nonneg_right hcs_nn).trans (le_max_left _ _)
      have h3 : c_s_tot ≤ C_gron := (le_add_of_nonneg_left hcu_nn).trans (le_max_left _ _)
      have ha := mul_le_mul_of_nonneg_right h2
        (mul_nonneg ha_lo_pos.le (sq_nonneg (discL2Norm h e0)))
      have hb := mul_le_mul_of_nonneg_right h3 (sq_nonneg es0)
      rw [hE_k, h1]; linarith
    have hbd_k1 : c_u1_raw * discL2Norm h e1 ^ 2 + c_s1_raw * es1 ^ 2 ≤ C_gron * E (k + 1) := by
      have h1 : c_u1_raw * discL2Norm h e1 ^ 2 =
          (c_u1_raw / a_lo) * (a_lo * discL2Norm h e1 ^ 2) := by
        field_simp [ha_lo_pos.ne']
      have hcs1_nn : 0 ≤ c_s1_raw := by dsimp only [c_s1_raw]; positivity
      have hcu1_nn : 0 ≤ c_u1_raw / a_lo := by
        have : 0 ≤ c_u1_raw := by dsimp only [c_u1_raw, A_st]; positivity
        exact div_nonneg this ha_lo_pos.le
      have h2 : c_u1_raw / a_lo ≤ C_gron :=
        (le_add_of_nonneg_right hcs1_nn).trans (le_max_right _ _)
      have h3 : c_s1_raw ≤ C_gron := (le_add_of_nonneg_left hcu1_nn).trans (le_max_right _ _)
      have ha := mul_le_mul_of_nonneg_right h2
        (mul_nonneg ha_lo_pos.le (sq_nonneg (discL2Norm h e1)))
      have hb := mul_le_mul_of_nonneg_right h3 (sq_nonneg es1)
      rw [hE_k1, h1]; linarith
    have htau_k := mul_le_mul_of_nonneg_left hbd_k hτ.le
    have htau_k1 := mul_le_mul_of_nonneg_left hbd_k1 hτ.le
    have hE_diff : E (k + 1) - E k =
        a_lo * discL2Norm h e1 ^ 2 - a_lo * discL2Norm h e0 ^ 2 + (es1 ^ 2 - es0 ^ 2) := by
      rw [hE_k, hE_k1]; ring
    rw [hE_diff]
    have h_pack : τ * (c_u0_raw * discL2Norm h e0 ^ 2 + c_s0_raw * es0 ^ 2) +
          τ * (c_p * C_tilde * discL2Norm h e0 ^ 2 + c_p * C_tilde * es0 ^ 2) =
        τ * (c_u_tot * discL2Norm h e0 ^ 2 + c_s_tot * es0 ^ 2) := by
      dsimp only [c_u_tot, c_s_tot]; ring
    have h_res_pack : τ * (c_p * C_tilde * C_eh1 ^ 2 * τ ^ 4) + τ * (9 * C_eh2 ^ 2 * τ ^ 4) =
        τ * (R_coef * τ ^ 4) := by
      dsimp only [R_coef]; ring
    linarith [hcomb_raw, hpred_mul, h_pack, h_res_pack, htau_k, htau_k1]
  have hgron := discrete_gronwall_implicit_zero (R := R_coef * τ ^ 4)
    hC_gron_nn (by positivity) hτ.le hCgron_τ hE0 hN_le hstep n hn_le_N
  have hgron' : a_lo * discL2Norm h
        ((gsavEI2Iter h ε κ τ F f σ uInit n).1 - u_e ((n : ℝ) * τ)) ^ 2 +
      |(gsavEI2Iter h ε κ τ F f σ uInit n).2 - bulkEnergy h F (u_e ((n : ℝ) * τ))| ^ 2 ≤
      K * (τ ^ 2) ^ 2 := by
    rw [sq_abs]
    refine hgron.trans_eq ?_
    dsimp only [K]; ring
  exact add_le_of_weighted_sq_add_sq_le ha_lo_pos (discL2Norm_nonneg _ _) (abs_nonneg _)
    hK_pos.le (sq_nonneg τ) hgron'

/-- Floor-index form of the second-order temporal error estimate for GSAV-EI2 when
$0 \le n \le \lfloor T / \tau \rfloor$. -/
theorem gsavEI2_error_estimate_of_le_floor {h ε κ β T : ℝ} {F f σ : ℝ → ℝ}
    (hh : 0 < h) (hβ : 0 < β) (hκpos : 0 < κ) (hT : 0 < T) (hσ : IsGSAVSigma σ)
    (hF : ∀ x, HasDerivAt F (-f x) x) (hf : ContDiff ℝ 2 f)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {uInit : ZMod M × ZMod M → ℝ} (hu0 : discLinfNorm uInit ≤ β)
    {u_e : ℝ → ZMod M × ZMod M → ℝ} (hu_e : IsSemidiscreteSolutionOn h ε f T u_e)
    (hu_e0 : u_e 0 = uInit) :
    ∃ C_h2 > 0, ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ n : ℕ, n ≤ Nat.floor (T / τ) →
      discL2Norm h ((gsavEI2Iter h ε κ τ F f σ uInit n).1 - u_e ((n : ℝ) * τ)) +
        |(gsavEI2Iter h ε κ τ F f σ uInit n).2 - bulkEnergy h F (u_e ((n : ℝ) * τ))| ≤
          C_h2 * τ ^ 2 := by
  obtain ⟨C_h2, hC_h2, τ₀, hτ₀, hest⟩ := gsavEI2_error_estimate hh hβ hκpos hT hσ hF hf hfβ hfnβ hκ
    hu0 hu_e hu_e0
  exact ⟨C_h2, hC_h2, τ₀, hτ₀, fun τ hτ hτ₀ n hn ↦
    hest τ hτ hτ₀ n (floor_le_iff_mul_le_ei2 hτ hT hn)⟩

end Theorem36

/-! ### 2. Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuityWitness

private lemma contDiff_two_doubleWellReaction : ContDiff ℝ 2 doubleWellReaction := by
  have heq : doubleWellReaction = fun x : ℝ ↦ x - x ^ 3 := funext doubleWellReaction_def
  rw [heq]
  exact contDiff_id.sub (contDiff_id.pow 3)

private lemma exists_doubleWell_semidiscrete_solution :
    let h : ℝ := 1 / 4
    let ε : ℝ := 1 / 100
    let uInit : ZMod 4 × ZMod 4 → ℝ := fun p ↦ if p.1 = 0 then 1 / 2 else -(1 / 2)
    ∃ T > 0, ∃ u_e : ℝ → ZMod 4 × ZMod 4 → ℝ,
      u_e 0 = uInit ∧ IsSemidiscreteSolutionOn h ε doubleWellReaction T u_e := by
  intro h ε uInit
  let V : (ZMod 4 × ZMod 4 → ℝ) → (ZMod 4 × ZMod 4 → ℝ) := fun v ↦
    ε ^ 2 • (discreteLaplacian 4 h *ᵥ v) + fun p ↦ doubleWellReaction (v p)
  have hV_cd : ContDiff ℝ 1 V := by
    refine ContDiff.add ?_ ?_
    · rw [contDiff_pi]
      intro p
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      exact contDiff_const.mul (ContDiff.sum fun q _ ↦
        contDiff_const.mul (contDiff_apply ℝ (fun _ : ZMod 4 × ZMod 4 ↦ ℝ) q))
    · rw [contDiff_pi]
      intro p
      exact contDiff_doubleWellReaction.comp (contDiff_apply ℝ (fun _ : ZMod 4 × ZMod 4 ↦ ℝ) p)
  obtain ⟨δ, hδ, a, r, L, K, _hr, hpl⟩ :=
    IsPicardLindelof.of_contDiffAt_one (f := V) (x₀ := uInit) hV_cd.contDiffAt
  have hpl0 := hpl (0 : ℝ)
  obtain ⟨u_e, hu_e0, hu_deriv⟩ :=
    hpl0.exists_eq_forall_mem_Icc_hasDerivWithinAt (Metric.mem_closedBall_self r.coe_nonneg)
  refine ⟨δ / 2, half_pos hδ, u_e, hu_e0, fun t ht ↦ ?_⟩
  have ht_Ioo : t ∈ Set.Ioo (0 - δ) (0 + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hnhds : Set.Icc (0 - δ) (0 + δ) ∈ 𝓝 t :=
    Icc_mem_nhds ht_Ioo.1 ht_Ioo.2
  have hd_within := hu_deriv t ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩
  exact hd_within.hasDerivAt hnhds

/-- Intended-domain joint non-vacuity witness for the temporal convergence theorems on a genuine
nonconstant semidiscrete double-well Allen--Cahn trajectory over `ZMod 4 × ZMod 4` ($h = 1/4$,
$\varepsilon = 1/100$, $\kappa = 2$, $\beta = 1$, $\sigma(x) = e^{a x}$ with $a > 0$),
simultaneously instantiating the GSAV-EI1 convergence estimate, the GSAV-EI2 second-order
truncation bounds, the GSAV-EI2 predictor error bound, and the GSAV-EI2 second-order
convergence estimate. -/
theorem doubleWell_error_analysis_witness {a : ℝ} (ha : 0 < a) :
    let h : ℝ := 1 / 4
    let ε : ℝ := 1 / 100
    let κ : ℝ := 2
    let β : ℝ := 1
    let F := doubleWellPotential
    let f := doubleWellReaction
    let σ : ℝ → ℝ := fun x ↦ Real.exp (a * x)
    let uInit : ZMod 4 × ZMod 4 → ℝ := fun p ↦ if p.1 = 0 then 1 / 2 else -(1 / 2)
    uInit (0, 0) ≠ uInit (1, 0) ∧
      discLinfNorm uInit ≤ β ∧
      ∃ T > 0, ∃ u_e : ℝ → ZMod 4 × ZMod 4 → ℝ,
        u_e 0 = uInit ∧
        IsSemidiscreteSolutionOn h ε f T u_e ∧
        (∃ C_h1 > 0, ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ n : ℕ, n ≤ Nat.floor (T / τ) →
          discL2Norm h ((gsavEI1Iter h ε κ τ F f σ uInit n).1 - u_e ((n : ℝ) * τ)) +
            |(gsavEI1Iter h ε κ τ F f σ uInit n).2 - bulkEnergy h F (u_e ((n : ℝ) * τ))| ≤
              C_h1 * τ) ∧
        (∃ C_eh > 0, ∀ τ : ℝ, 0 < τ → ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * τ ≤ T →
          discL2Norm h (gsavEI2TruncU h ε κ τ F f σ u_e n) ≤ C_eh * τ ^ 2 ∧
            |gsavEI2TruncS h τ F f σ u_e n| ≤ C_eh * τ ^ 2) ∧
        (∃ C_tilde > 0, ∃ C_eh > 0, ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
          ∀ n : ℕ, n + 1 ≤ Nat.floor (T / τ) →
            let st := gsavEI2Iter h ε κ τ F f σ uInit n
            let pred := gsavEI2Pred h ε κ τ F f σ st
            discL2Norm h (pred.1 - u_e (((n + 1 : ℕ) : ℝ) * τ)) ^ 2 +
                |pred.2 - bulkEnergy h F (u_e (((n + 1 : ℕ) : ℝ) * τ))| ^ 2 ≤
              C_tilde * (discL2Norm h (st.1 - u_e ((n : ℝ) * τ)) ^ 2 +
                  |st.2 - bulkEnergy h F (u_e ((n : ℝ) * τ))| ^ 2) +
                C_tilde * C_eh ^ 2 * τ ^ 4) ∧
        (∃ C_h2 > 0, ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ n : ℕ, n ≤ Nat.floor (T / τ) →
          discL2Norm h ((gsavEI2Iter h ε κ τ F f σ uInit n).1 - u_e ((n : ℝ) * τ)) +
            |(gsavEI2Iter h ε κ τ F f σ uInit n).2 - bulkEnergy h F (u_e ((n : ℝ) * τ))| ≤
              C_h2 * τ ^ 2) := by
  intro h ε κ β F f σ uInit
  have hne : uInit (0, 0) ≠ uInit (1, 0) := by
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    simp only [uInit, ite_true, h10, ite_false]; norm_num
  have hh : (0 : ℝ) < h := by norm_num
  have hβ : (0 : ℝ) < β := by norm_num
  have hκpos : (0 : ℝ) < κ := by norm_num
  have hσ : IsGSAVSigma σ := isGSAVSigma_exp_mul ha.le
  have hκ_le : c0NormOn β (deriv f) ≤ κ := c0NormOn_deriv_doubleWellReaction_le
  have hu0 : discLinfNorm uInit ≤ β := by
    rw [discLinfNorm_le_iff hβ.le]
    intro p; dsimp only [uInit]; split_ifs <;> norm_num [β]
  obtain ⟨T, hT, u_e, hu_e0, hu_e⟩ := exists_doubleWell_semidiscrete_solution
  refine ⟨hne, hu0, T, hT, u_e, hu_e0, hu_e, ?_, ?_, ?_, ?_⟩
  · exact gsavEI1_error_estimate_of_le_floor hh hβ hκpos hT hσ
      hasDerivAt_doubleWellPotential contDiff_doubleWellReaction
      doubleWellReaction_one_le doubleWellReaction_neg_one_nonneg hκ_le hu0 hu_e hu_e0
  · exact gsavEI2_truncation_bounds hh hκpos.le hT
      hasDerivAt_doubleWellPotential contDiff_two_doubleWellReaction hσ hu_e
  · exact gsavEI2_pred_error_sq_le_of_le_floor hh hβ hκpos hT hσ
      hasDerivAt_doubleWellPotential contDiff_doubleWellReaction
      doubleWellReaction_one_le doubleWellReaction_neg_one_nonneg hκ_le hu0 hu_e hu_e0
  · exact gsavEI2_error_estimate_of_le_floor hh hβ hκpos hT hσ
      hasDerivAt_doubleWellPotential contDiff_two_doubleWellReaction
      doubleWellReaction_one_le doubleWellReaction_neg_one_nonneg hκ_le hu0 hu_e hu_e0

end NonVacuityWitness

end Papers.arxiv_2203_04532
