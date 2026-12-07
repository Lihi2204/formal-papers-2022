module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narayanaswamy Balakrishnan, Elena Castilla,
   María Jaenada, Leandro Pardo, "Robust inference for non-destructive one-shot device testing
   under step-stress model with exponential lifetimes", arXiv:2204.11560 (v1),
   https://arxiv.org/abs/2204.11560v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2204_11560.EstimatingEquationsAndInformation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2204_11560.ModelAndDivergence
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Influence Function and Robustness Analysis of the SSALT MDPDE

Implicit-function derivation of the influence function of the minimum density power divergence
estimator (MDPDE) in the multiple step-stress accelerated life test (SSALT) cumulative exposure
exponential model, together with boundedness against vertical outliers and inspection-time /
stress-level leverage asymptotics (`arXiv:2204.11560v1`, Section 4 and Appendix Proof of Result 5;
see `README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2204_11560.mdpdeInfluenceFun`, `mdpdeInfluenceFun_eq`,
  `dpdEstimatingVec_eq_sum_secondFactor`, `dpdEstimatingVec_single_eq`,
  `dpdEstimatingVec_zero_single_eq`: Influence function (`eq:IF`), second-factor cell-sum
  decomposition (`eq:secondfactorIF`), and single-cell point-mass specialization.
- `Papers.arxiv_2204_11560.contaminatedMdpdeCurve`, `hasDerivAt_contaminatedMdpdeCurve`,
  `exists_contaminated_mdpde_curve_and_hasDerivAt`,
  `hasDerivAt_of_dpdEstimatingVec_contaminated_eq_zero`,
  `hasDerivAt_of_isLocalMin_dpdLoss_contaminated`: Implicit-function existence, optimality
  differentiation, and Gateaux derivative (`thm:IF`).
- `Papers.arxiv_2204_11560.exists_norm_mdpdeInfluenceFun_le_of_abs_le`,
  `exists_norm_mdpdeInfluenceFun_le_simplex`: Uniform boundedness under vertical cell outliers.
- `Papers.arxiv_2204_11560.simplePlanWithEndTime`, `twoStepThreeInspectPlan`,
  `extendTerminalTimePlan`, `tendsto_terminalFailureCell_extendTerminalTimePlan`,
  `tendsto_failureCell_simplePlanWithEndTime_zero`,
  `tendsto_survivalCell_zero_extendTerminalTimePlan_atBot`,
  `tendsto_norm_dpdEstimatingVec_zero_survival_atTop`, `tendsto_infoJ_twoStepThreeInspectPlan`,
  `tendsto_norm_mdpdeInfluenceFun_zero_survival_atTop`,
  `exists_norm_mdpdeInfluenceFun_pos_twoStepThreeInspectPlan_le`: Inspection-time leverage
  asymptotics ($t_L \to \infty$) for $\beta = 0$ and $\beta > 0$.
- `Papers.arxiv_2204_11560.replaceLastStressPlan`, `counterexample_rate_tendsto_zero_theta1_zero`,
  `tendsto_stageLast_failureCell_zero_pos_theta1_atBot`,
  `tendsto_survivalCell_zero_pos_theta1_atBot`,
  `tendsto_initialStageLast_failureCell_pos_theta1`,
  `exists_norm_dpdEstimatingVec_pos_beta_pos_theta1_le`,
  `tendsto_stageLast_failureCell_coord0_nonneg_neg_theta1`,
  `tendsto_stageLast_failureCell_coord1_zero_neg_theta1_atTop`,
  `exists_norm_dpdEstimatingVec_pos_beta_neg_theta1_le`: Stress-level leverage asymptotics
  ($x_k \to \infty$) for $\theta_1 > 0$, $\theta_1 = 0$, and $\theta_1 < 0$.

## Source correspondence

Formalizes Section 4 (`sec:IF`) and Appendix Proof of Result 5 of `arXiv:2204.11560v1`
(`ssalt_exponential_paper.tex`): `thm:IF`, `eq:IF`, `eq:secondfactorIF`, and Remark 6.

## Formalization Notes

In Remark 6 (`ssalt_exponential_paper.tex`, L364–L483):
1. At $t_j \to \infty$ with $\beta = 0$, the terminal failure cell $j = L$ has a finite limit
   (`tendsto_failureCell_simplePlanWithEndTime_zero`), while divergence to $-\infty$ occurs in the
   survival cell $j = L + 1$ (`tendsto_survivalCell_zero_extendTerminalTimePlan_atBot`,
   `tendsto_norm_mdpdeInfluenceFun_zero_survival_atTop`); boundedness of $J_\beta^{-1}(T)$ requires
   $L \ge 3$ (e.g., `twoStepThreeInspectPlan`, since $L = 2$ yields singular limit rank); and
   $a_{i-1}^\ast < 0$ for $i \ge 2$ rather than positive.
2. At $x_i \to \infty$, $\lambda_i \to \theta_0 > 0$ when $\theta_1 = 0$ rather than $0$
   (`counterexample_rate_tendsto_zero_theta1_zero`).
See `README.md#formalization-notes`.
-/

open scoped Matrix RealInnerProductSpace Topology
open Filter Real Set

namespace Papers.arxiv_2204_11560

/-! ### Private Helpers -/
private noncomputable def stageWeight (θ : EuclideanSpace ℝ (Fin 2)) (r : Fin 2) (x : ℝ) : ℝ :=
  if r = 0 then Real.exp (θ 1 * x) else rate θ x * x
private lemma zVec_apply_eq {k L : ℕ} (P : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2))
    (m : Fin (L + 1)) (r : Fin 2) : zVec P θ m r = Real.exp (-cumHazard P θ (P.inspect m)) *
      ∑ i : Fin k, stageExposure P i (P.inspect m) * stageWeight θ r (P.stress i) := by
  fin_cases r <;> simp [stageWeight, stageRate_def, rate_def, mul_assoc]
private lemma infoJ_apply {k L : ℕ} (P : StepStressPlan k L) (β : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin 2)) (r c : Fin 2) : infoJ P β θ₀ r c = ∑ m : Fin (L + 1),
      (cellProb P θ₀ m ^ (β - 1) • cellGrad P θ₀ m) r * cellGrad P θ₀ m c := by
  simp only [infoJ_def, Matrix.mul_apply, Matrix.transpose_apply, jacobianW_apply, diagProbPow_def,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    PiLp.smul_apply, smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma dpdEstimatingVec_eq_sum_smul {k L : ℕ} (P : StepStressPlan k L) (β : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin 2)) (δ : Fin (L + 1) → ℝ) : dpdEstimatingVec P β δ θ₀ =
      ∑ m : Fin (L + 1), (δ m - cellProb P θ₀ m) •
        (cellProb P θ₀ m ^ (β - 1) • cellGrad P θ₀ m) := by
  ext; simp only [dpdEstimatingVec_apply, Finset.sum_apply, WithLp.ofLp_sum, PiLp.smul_apply,
    smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma isInvertible_contamDerivCLM_inr {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    (β : ℝ) (δ : Fin (L + 1) → ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) :
    let L₀ := (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).smulRight
        (dpdEstimatingVec plan β δ θ₀) - (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (infoJ plan β θ₀)).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))
    (L₀ ∘L ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))).IsInvertible ∧
    (L₀ ∘L ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))).inverse =
      -Matrix.toEuclideanCLM (𝕜 := ℝ) ((infoJ plan β θ₀)⁻¹) := by
  intro L₀; have hu := (Matrix.isUnit_iff_isUnit_det _).mp (infoJ_posDef plan hk β hθ₀).isUnit
  have hc {A B : Matrix (Fin 2) (Fin 2) ℝ} (h : A * B = 1) : (-Matrix.toEuclideanCLM (𝕜 := ℝ) A) ∘L
      (-Matrix.toEuclideanCLM (𝕜 := ℝ) B) = ContinuousLinearMap.id ℝ _ := by
    rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, neg_neg,
      ← ContinuousLinearMap.mul_def, ← map_mul, h, map_one]; rfl
  have h1 := hc (Matrix.mul_nonsing_inv _ hu); have h2 := hc (Matrix.nonsing_inv_mul _ hu)
  rw [show L₀ ∘L ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2)) =
    -Matrix.toEuclideanCLM (𝕜 := ℝ) (infoJ plan β θ₀) by ext; simp [L₀]]
  exact ⟨.of_inverse h1 h2, ContinuousLinearMap.inverse_eq h1 h2⟩
private lemma tendsto_euclidean2_iff {α : Type*} {l : Filter α}
    {f : α → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)} :
    Tendsto f l (𝓝 v) ↔ ∀ r : Fin 2, Tendsto (fun x ↦ f x r) l (𝓝 (v r)) :=
  ⟨fun h r ↦ (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.tendsto v |>.comp h, fun h ↦
    (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.tendsto _).comp
      (tendsto_pi_nhds.mpr h)).congr fun _ ↦ rfl⟩
private lemma tendsto_max_atTop (c : ℝ) : Tendsto (fun x : ℝ ↦ max c x) atTop atTop :=
  tendsto_id.congr' <| eventually_ge_atTop c |>.mono fun _ hx ↦ (max_eq_right hx).symm
private lemma tendsto_pow_mul_exp_neg_const_mul {α : Type*} {l : Filter α} {g : α → ℝ}
    (hg : Tendsto g l atTop) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Tendsto (fun x ↦ g x ^ n * Real.exp (-(c * g x))) l (𝓝 0) := by
  simpa only [Function.comp_def, mul_zero] using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero
    n).comp (hg.atTop_mul_const hc)).const_mul (c ^ n)⁻¹).congr fun x ↦ by
      dsimp; rw [mul_pow, mul_comm (g x) c]; field_simp [pow_ne_zero n hc.ne']
private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : c < 0) (x₀ : ℝ) :
    Tendsto (fun X : ℝ ↦ Real.exp (c * max x₀ X)) atTop (𝓝 0) := by
  simpa using tendsto_pow_mul_exp_neg_const_mul (tendsto_max_atTop x₀) (neg_pos.mpr hc) 0
private lemma tendsto_pos_mul_atTop {α : Type*} {l : Filter α} {f g : α → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : Tendsto f l (𝓝 c)) (hg : Tendsto g l atTop) :
    Tendsto (fun x ↦ f x * g x) l atTop :=
  tendsto_atTop_mono' l (by
    filter_upwards [hf.eventually (le_mem_nhds (half_lt_self hc)), hg.eventually
      (eventually_ge_atTop 0)] with x _ _; nlinarith) (hg.const_mul_atTop (half_pos hc))
private lemma tendsto_exp_sub_exp_div (a b : ℝ) :
    Tendsto (fun u : ℝ ↦ (Real.exp (a * u) - Real.exp (b * u)) / u) (𝓝[≠] 0) (𝓝 (a - b)) := by
  have hd c : HasDerivAt (fun u ↦ Real.exp (c * u)) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).exp
  simpa [div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp ((hd a).sub (hd b))
private lemma exists_norm_le_of_continuousOn_of_tendsto_atTop {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {t₀ : ℝ} {y : E} (hcont : ContinuousOn f (Ici t₀)) (hlim : Tendsto f atTop (𝓝 y)) :
    ∃ B ≥ 0, ∀ t ≥ t₀, ‖f t‖ ≤ B := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.norm.eventually (ge_mem_nhds (lt_add_one _)))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := t₀) (b := max t₀ M) |>.image_of_continuousOn
    (hcont.mono Icc_subset_Ici_self).norm).bddAbove
  exact ⟨max (‖y‖ + 1) C, le_trans (by positivity) (le_max_left _ _), fun t ht ↦
    (le_total t (max t₀ M)).elim (fun h ↦ (hC ⟨t, ⟨ht, h⟩, rfl⟩).trans (le_max_right _ _))
      fun h ↦ (hM t ((le_max_right _ _).trans h)).trans (le_max_left _ _)⟩
private lemma continuousAt_toEuclideanCLM_inv {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0) :
    ContinuousAt (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) N⁻¹) M :=
  (Matrix.continuous_toEuclideanCLM.continuousAt.comp ((continuous_id.matrix_det.continuousAt.inv₀
    hM).smul continuous_id.matrix_adjugate.continuousAt)).congr <| Eventually.of_forall fun N ↦ by
      congr 1; ext; simp [Matrix.inv_def, Ring.inverse_eq_inv']
private lemma sum_stageExposure_of_ge_last {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {t : ℝ} (ht : plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc ≤ t)
    {w w' : Fin k → ℝ} (hw : ∀ i : Fin k, i.val + 1 ≠ k → w' i = w i) :
    let iL : Fin k := ⟨k - 1, by omega⟩; let τ := plan.stressChange iL.castSucc
    ∑ i : Fin k, stageExposure plan i t * w' i =
      (∑ i : Fin k, stageExposure plan i τ * w i) + (t - τ) * w' iL := by
  intro iL τ; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iL),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ stageExposure plan i τ * w i) (Finset.mem_univ iL),
    stageExposure_eq_sub_of_mem plan ht (Or.inl (Nat.sub_add_cancel hk)),
    stageExposure_eq_zero_of_le plan (le_refl τ), zero_mul, zero_add, add_comm]
  refine congrArg (· + (t - τ) * w' iL) (Finset.sum_congr rfl fun l hl ↦ ?_)
  have hlt : l < iL :=
    Fin.lt_def.mpr (by have := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hl); dsimp [iL] at *; omega)
  have hlk : l.val + 1 ≠ k := ne_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) iL.isLt)
  have hτ := plan.stressChange_strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
  rw [stageExposure_eq_duration_of_ge plan hlk (hτ.trans ht),
    stageExposure_eq_duration_of_ge plan hlk hτ, hw l hlk]
private lemma exp_neg_sub_split (H τ t₁ t₂ r : ℝ) : Real.exp (-(H + (t₂ - τ) * r)) =
    Real.exp (-(H + (t₁ - τ) * r)) * Real.exp (-((t₂ - t₁) * r)) := by
  rw [← Real.exp_add]; congr 1; ring
private lemma tendsto_cell_rpow_smul {k L : ℕ} {P : ℝ → StepStressPlan k L}
    {θ₀ : EuclideanSpace ℝ (Fin 2)} {m : Fin (L + 1)} {c : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (β : ℝ) (hc : 0 < c) (hp : Tendsto (fun s ↦ cellProb (P s) θ₀ m) atTop (𝓝 c))
    (hg : Tendsto (fun s ↦ cellGrad (P s) θ₀ m) atTop (𝓝 v)) :
    Tendsto (fun s ↦ cellProb (P s) θ₀ m ^ (β - 1) • cellGrad (P s) θ₀ m) atTop
      (𝓝 (c ^ (β - 1) • v)) :=
  ((Real.continuousAt_rpow_const _ (β - 1) (Or.inl hc.ne')).tendsto.comp hp).smul hg
private lemma dpdEstimatingVec_self_zero {k L : ℕ} (P : StepStressPlan k L) (β : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin 2)) : dpdEstimatingVec P β (cellProb P θ₀) θ₀ = 0 := by
  ext; simp [dpdEstimatingVec_apply]
private lemma continuous_parametric_plan {k L : ℕ} (P : ℝ → StepStressPlan k L) (hk : 0 < k)
    (hs : ∀ i, Continuous (fun s ↦ (P s).stress i))
    (hsc : ∀ i, Continuous (fun s ↦ (P s).stressChange i))
    (hin : ∀ j, Continuous (fun s ↦ (P s).inspect j)) (β : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) :
    (∀ m, Continuous (fun s ↦ cellProb (P s) θ₀ m ^ (β - 1) • cellGrad (P s) θ₀ m)) ∧
    (∀ δ, Continuous (fun s ↦ dpdEstimatingVec (P s) β δ θ₀)) ∧
    Continuous (fun s ↦ infoJ (P s) β θ₀) := by
  have hexp i j : Continuous (fun s ↦ stageExposure (P s) i ((P s).inspect j)) := by
    by_cases hi : i.val + 1 = k <;> simp only [stageExposure_def, hi, ↓reduceIte] <;> fun_prop
  have hcdf j : Continuous (fun s ↦ cumExpCdf (P s) θ₀ ((P s).inspect j)) := by
    simp only [cumExpCdf_def, cumHazard_def, stageRate_def]; fun_prop
  have hprob : ∀ m, Continuous (fun s ↦ cellProb (P s) θ₀ m) := Fin.lastCases
    ((continuous_const.sub (hcdf _)).congr fun s ↦ (cellProb_last (P s) θ₀).symm)
    fun j ↦ ((hcdf _).sub (hcdf _)).congr fun s ↦ (cellProb_castSucc (P s) θ₀ j).symm
  have hz j : Continuous (fun s ↦ zVec (P s) θ₀ j) := continuous_iff_continuousAt.mpr fun _ ↦
    tendsto_euclidean2_iff.mpr fun r ↦ Continuous.continuousAt <| by
      simp_rw [zVec_apply_eq, cumHazard_def, stageRate_def]; fin_cases r
      · simp only [Fin.isValue, Fin.zero_eta, stageWeight, ↓reduceIte]; fun_prop
      · simp only [Fin.isValue, Fin.mk_one, stageWeight, one_ne_zero, ↓reduceIte, rate_def]
        fun_prop
  have hgrad : ∀ m, Continuous (fun s ↦ cellGrad (P s) θ₀ m) := Fin.lastCases
    ((hz _).neg.congr fun s ↦ (cellGrad_last (P s) θ₀).symm)
    fun j ↦ ((hz _).sub (hz _)).congr fun s ↦ (cellGrad_castSucc (P s) θ₀ j).symm
  have hterm m : Continuous (fun s ↦ cellProb (P s) θ₀ m ^ (β - 1) • cellGrad (P s) θ₀ m) :=
    (continuous_iff_continuousAt.mpr fun s₀ ↦ (hprob m).continuousAt.rpow_const
      (Or.inl (cellProb_pos (P s₀) hk hθ₀ m).ne')).smul (hgrad m)
  refine ⟨hterm, fun δ ↦ (continuous_finsetSum _ fun m _ ↦ (continuous_const.sub
      (hprob m)).smul (hterm m)).congr fun s ↦ (dpdEstimatingVec_eq_sum_smul (P s) β θ₀ δ).symm,
    continuous_pi fun r ↦ continuous_pi fun c ↦ (continuous_finsetSum _ fun m _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp (hterm m)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp (hgrad m))).congr fun s ↦
          (infoJ_apply (P s) β θ₀ r c).symm⟩
private lemma exists_norm_dpdEstimatingVec_le_of_tendsto_cells {k L : ℕ}
    (P : ℝ → StepStressPlan k L) (β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2)) (δ : Fin (L + 1) → ℝ)
    (s₀ : ℝ) (hcont : Continuous (fun s ↦ dpdEstimatingVec (P s) β δ θ₀))
    (hcdf : ∀ m, ∃ c, Tendsto (fun s ↦ cumExpCdf (P s) θ₀ ((P s).inspect m)) atTop (𝓝 c))
    (hcell : ∀ m, ∃ v, Tendsto (fun s ↦ cellProb (P s) θ₀ m ^ (β - 1) •
      cellGrad (P s) θ₀ m) atTop (𝓝 v)) :
    ∃ B ≥ 0, ∀ s ≥ s₀, ‖dpdEstimatingVec (P s) β δ θ₀‖ ≤ B := by
  choose c hc using hcdf; choose v hv using hcell
  let p : Fin (L + 1) → ℝ := Fin.lastCases (1 - c (Fin.last L)) fun j ↦ c j.succ - c j.castSucc
  have hp : ∀ m, Tendsto (fun s ↦ cellProb (P s) θ₀ m) atTop (𝓝 (p m)) := Fin.lastCases
    (by simpa [p] using ((hc (Fin.last L)).const_sub 1).congr fun s ↦ (cellProb_last (P s) θ₀).symm)
    fun j ↦ by simpa [p] using ((hc j.succ).sub (hc j.castSucc)).congr fun s ↦
      (cellProb_castSucc (P s) θ₀ j).symm
  exact exists_norm_le_of_continuousOn_of_tendsto_atTop hcont.continuousOn <|
    (tendsto_finsetSum _ fun m _ ↦ (tendsto_const_nhds.sub (hp m)).smul (hv m)).congr
      fun s ↦ (dpdEstimatingVec_eq_sum_smul (P s) β θ₀ δ).symm

public section

/-! ### Section 1: Influence Function Definition and Matrix/Cell-Sum Identities -/
/-- Influence function (`eq:IF`) $\mathrm{IF}(\boldsymbol{\delta}, \boldsymbol{T}_\beta,
F_{\boldsymbol{\theta}_0})$. -/
@[expose] noncomputable def mdpdeInfluenceFun {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin 2)) (δ : Fin (L + 1) → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin ((infoJ plan β θ₀)⁻¹) (dpdEstimatingVec plan β δ θ₀)
/-- Definitional unfolding of `mdpdeInfluenceFun`. -/
lemma mdpdeInfluenceFun_def {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin 2)) (δ : Fin (L + 1) → ℝ) : mdpdeInfluenceFun plan β θ₀ δ =
      Matrix.toEuclideanLin ((infoJ plan β θ₀)⁻¹) (dpdEstimatingVec plan β δ θ₀) := rfl
/-- Coordinatewise matrix-vector identity (`eq:IF`) for `mdpdeInfluenceFun`. -/
theorem mdpdeInfluenceFun_eq {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin 2)) (δ : Fin (L + 1) → ℝ) : (mdpdeInfluenceFun plan β θ₀ δ).ofLp =
      ((infoJ plan β θ₀)⁻¹ * (jacobianW plan θ₀)ᵀ * diagProbPow plan (β - 1) θ₀).mulVec
        (fun j ↦ -cellProb plan θ₀ j + δ j) := by
  ext s; rw [mdpdeInfluenceFun_def plan, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec]; simp only [Matrix.mulVec, dotProduct, dpdEstimatingVec_apply,
    Matrix.mul_apply, Matrix.transpose_apply, jacobianW_apply, diagProbPow_def,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun r _ ↦ congrArg _ <| Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Cell-sum decomposition (`eq:secondfactorIF`) of the second factor of the influence function. -/
theorem dpdEstimatingVec_eq_sum_secondFactor {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin 2)) (δ : Fin (L + 1) → ℝ) : dpdEstimatingVec plan β δ θ₀ =
      ∑ j : Fin (L + 1), (cellProb plan θ₀ j ^ (β - 1) * (-cellProb plan θ₀ j + δ j)) •
        cellGrad plan θ₀ j := by
  ext
  simp only [dpdEstimatingVec_apply plan, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Single-cell point-mass specialization at $\boldsymbol{\delta} = \boldsymbol{e}_{j_0}$. -/
theorem dpdEstimatingVec_single_eq {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k) (β : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (j₀ : Fin (L + 1)) :
    dpdEstimatingVec plan β (Pi.single j₀ (1 : ℝ)) θ₀ =
      cellProb plan θ₀ j₀ ^ (β - 1) • cellGrad plan θ₀ j₀ -
        ∑ j : Fin (L + 1), cellProb plan θ₀ j ^ β • cellGrad plan θ₀ j := by
  ext; simp only [dpdEstimatingVec_apply, PiLp.sub_apply, PiLp.smul_apply, Finset.sum_apply,
    WithLp.ofLp_sum, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]; congr 1
  · rw [Finset.sum_eq_single j₀] <;> simp +contextual [mul_comm, Pi.single_eq_of_ne]
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_assoc, ← Real.rpow_add_one (cellProb_pos plan hk hθ₀ j).ne', sub_add_cancel, mul_comm]
/-- At $\beta = 0$ (MLE), single-cell contamination reduces `dpdEstimatingVec` to `logScoreVec`. -/
theorem dpdEstimatingVec_zero_single_eq {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (j₀ : Fin (L + 1)) :
    dpdEstimatingVec plan 0 (Pi.single j₀ (1 : ℝ)) θ₀ = logScoreVec plan θ₀ j₀ := by
  simp [dpdEstimatingVec_single_eq plan hk 0 hθ₀ j₀, logScoreVec_def, sum_cellGrad,
    Real.rpow_neg_one]

/-! ### Section 2: Implicit Function Theorem and Influence Function of the MDPDE -/
/-- Local $\varepsilon$-contaminated MDPDE curve via `implicitFunctionOfProdDomain`. -/
noncomputable def contaminatedMdpdeCurve {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (δ : Fin (L + 1) → ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 2) :=
  (hasStrictFDerivAt_dpdEstimatingVec_contaminated plan (by omega) β δ
    hθ₀).implicitFunctionOfProdDomain (isInvertible_contamDerivCLM_inr plan hk β δ hθ₀).1
/-- At $\varepsilon = 0$, `contaminatedMdpdeCurve` equals $\boldsymbol{\theta}_0$. -/
@[simp] theorem contaminatedMdpdeCurve_zero {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (δ : Fin (L + 1) → ℝ) :
    contaminatedMdpdeCurve plan hk β hθ₀ δ 0 = θ₀ :=
  (((hasStrictFDerivAt_dpdEstimatingVec_contaminated plan (by omega) β δ hθ₀
    ).eventually_apply_eq_iff_implicitFunctionOfProdDomain
      (isInvertible_contamDerivCLM_inr plan hk β δ hθ₀).1).self_of_nhds).mp rfl
/-- Local uniqueness of the contaminated estimating equation near $(0, \boldsymbol{\theta}_0)$. -/
theorem eventually_eq_iff_contaminatedMdpdeCurve {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 2 ≤ k) (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (δ : Fin (L + 1) → ℝ) :
    ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin 2) in 𝓝 (0, θ₀),
      dpdEstimatingVec plan β ((1 - p.1) • cellProb plan θ₀ + p.1 • δ) p.2 = 0 ↔
        contaminatedMdpdeCurve plan hk β hθ₀ δ p.1 = p.2 := by
  simpa [contaminatedMdpdeCurve, dpdEstimatingVec_self_zero] using
    (hasStrictFDerivAt_dpdEstimatingVec_contaminated plan (by omega) β δ
      hθ₀).eventually_apply_eq_iff_implicitFunctionOfProdDomain
      (isInvertible_contamDerivCLM_inr plan hk β δ hθ₀).1
/-- Near $\varepsilon = 0$, `contaminatedMdpdeCurve` preserves $\theta_0 > 0$ and solves the eqs. -/
theorem eventually_contaminatedMdpdeCurve_pos_and_eq_zero {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 2 ≤ k) (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (δ : Fin (L + 1) → ℝ) :
    ∀ᶠ ε in 𝓝 0, 0 < contaminatedMdpdeCurve plan hk β hθ₀ δ ε 0 ∧
      dpdEstimatingVec plan β ((1 - ε) • cellProb plan θ₀ + ε • δ)
        (contaminatedMdpdeCurve plan hk β hθ₀ δ ε) = 0 := by
  have hst := hasStrictFDerivAt_dpdEstimatingVec_contaminated plan (by omega) β δ hθ₀
  have hinv := (isInvertible_contamDerivCLM_inr plan hk β δ hθ₀).1
  filter_upwards [((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.tendsto θ₀ |>.comp
      (hst.tendsto_implicitFunctionOfProdDomain hinv)).eventually (Ioi_mem_nhds hθ₀),
    hst.eventually_apply_implicitFunctionOfProdDomain hinv] with ε hp he
  exact ⟨hp, by simpa [contaminatedMdpdeCurve, dpdEstimatingVec_self_zero] using he⟩
/-- `contaminatedMdpdeCurve` has derivative `mdpdeInfluenceFun` at $\varepsilon = 0$ (`thm:IF`). -/
theorem hasDerivAt_contaminatedMdpdeCurve {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (δ : Fin (L + 1) → ℝ) :
    HasDerivAt (contaminatedMdpdeCurve plan hk β hθ₀ δ) (mdpdeInfluenceFun plan β θ₀ δ) 0 := by
  refine ((hasStrictFDerivAt_dpdEstimatingVec_contaminated plan (by omega) β δ hθ₀
    ).hasStrictFDerivAt_implicitFunctionOfProdDomain
    (isInvertible_contamDerivCLM_inr plan hk β δ hθ₀).1).hasStrictDerivAt.hasDerivAt.congr_deriv ?_
  rw [(isInvertible_contamDerivCLM_inr plan hk β δ hθ₀).2]; simp [mdpdeInfluenceFun_def]
/-- Local existence, uniqueness, and influence-function package for the contaminated MDPDE. -/
theorem exists_contaminated_mdpde_curve_and_hasDerivAt {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 2 ≤ k) (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (δ : Fin (L + 1) → ℝ) :
    ∃ T : ℝ → EuclideanSpace ℝ (Fin 2), T 0 = θ₀ ∧
      (∀ᶠ ε in 𝓝 0, 0 < T ε 0 ∧
        dpdEstimatingVec plan β ((1 - ε) • cellProb plan θ₀ + ε • δ) (T ε) = 0) ∧
      (∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin 2) in 𝓝 (0, θ₀),
        dpdEstimatingVec plan β ((1 - p.1) • cellProb plan θ₀ + p.1 • δ) p.2 = 0 ↔ T p.1 = p.2) ∧
      HasDerivAt T (mdpdeInfluenceFun plan β θ₀ δ) 0 :=
  ⟨_, contaminatedMdpdeCurve_zero plan hk β hθ₀ δ,
    eventually_contaminatedMdpdeCurve_pos_and_eq_zero plan hk β hθ₀ δ,
    eventually_eq_iff_contaminatedMdpdeCurve plan hk β hθ₀ δ,
    hasDerivAt_contaminatedMdpdeCurve plan hk β hθ₀ δ⟩
/-- Implicit differentiation of any continuous root curve $T$ of the contaminated estimating eqs. -/
theorem hasDerivAt_of_dpdEstimatingVec_contaminated_eq_zero {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 2 ≤ k) (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    (δ : Fin (L + 1) → ℝ) {T : ℝ → EuclideanSpace ℝ (Fin 2)} (hT₀ : T 0 = θ₀)
    (hT_cont : ContinuousAt T 0) (hT_est : ∀ᶠ ε in 𝓝 0,
      dpdEstimatingVec plan β ((1 - ε) • cellProb plan θ₀ + ε • δ) (T ε) = 0) :
    HasDerivAt T (mdpdeInfluenceFun plan β θ₀ δ) 0 :=
  (hasDerivAt_contaminatedMdpdeCurve plan hk β hθ₀ δ).congr_of_eventuallyEq <| by
    filter_upwards [hT_est, (continuousAt_id.tendsto.prodMk_nhds (hT₀ ▸ hT_cont.tendsto)).eventually
      (eventually_eq_iff_contaminatedMdpdeCurve plan hk β hθ₀ δ)] with ε hε hiff
    exact (hiff.mp hε).symm
/-- Implicit differentiation of any continuous curve $T$ of local minimizers of contaminated DPD. -/
theorem hasDerivAt_of_isLocalMin_dpdLoss_contaminated {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 2 ≤ k) {β : ℝ} (hβ : 0 ≤ β) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    (δ : Fin (L + 1) → ℝ) {T : ℝ → EuclideanSpace ℝ (Fin 2)} (hT₀ : T 0 = θ₀)
    (hT_cont : ContinuousAt T 0) (hT_min : ∀ᶠ ε in 𝓝 0, IsLocalMin
      (fun θ ↦ dpdLoss β ((1 - ε) • cellProb plan θ₀ + ε • δ) (cellProb plan θ)) (T ε)) :
    HasDerivAt T (mdpdeInfluenceFun plan β θ₀ δ) 0 :=
  hasDerivAt_of_dpdEstimatingVec_contaminated_eq_zero plan hk β hθ₀ δ hT₀ hT_cont <| by
    filter_upwards [((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.tendsto θ₀ |>.comp
      (hT₀ ▸ hT_cont.tendsto)).eventually (Ioi_mem_nhds hθ₀), hT_min] with ε hp hm
    exact mdpde_estimating_equations plan (by omega) hβ _ hp hm
/-- Single-cell point-mass specialization of `hasDerivAt_contaminatedMdpdeCurve`. -/
theorem hasDerivAt_contaminatedMdpdeCurve_single {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 2 ≤ k) (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (j₀ : Fin (L + 1)) :
    HasDerivAt (contaminatedMdpdeCurve plan hk β hθ₀ (Pi.single j₀ (1 : ℝ)))
      (mdpdeInfluenceFun plan β θ₀ (Pi.single j₀ (1 : ℝ))) 0 :=
  hasDerivAt_contaminatedMdpdeCurve plan hk β hθ₀ _

/-! ### Section 3: Robustness Against Vertical Outliers (Fixed Experimental Plan) -/
/-- Uniform boundedness of `mdpdeInfluenceFun` over all vectors with $|\delta_j| \le M$. -/
theorem exists_norm_mdpdeInfluenceFun_le_of_abs_le {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin 2)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ B ≥ 0, ∀ δ : Fin (L + 1) → ℝ, (∀ j, |δ j| ≤ M) → ‖mdpdeInfluenceFun plan β θ₀ δ‖ ≤ B := by
  let Jinv := Matrix.toEuclideanCLM (𝕜 := ℝ) ((infoJ plan β θ₀)⁻¹)
  refine ⟨‖Jinv‖ * ∑ j : Fin (L + 1), |cellProb plan θ₀ j ^ (β - 1)| *
      (|cellProb plan θ₀ j| + M) * ‖cellGrad plan θ₀ j‖, by positivity, fun δ hδ ↦ ?_⟩
  rw [mdpdeInfluenceFun_def, ← Matrix.toEuclideanCLM_apply, dpdEstimatingVec_eq_sum_secondFactor]
  refine (Jinv.le_opNorm _).trans <| mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <|
    Finset.sum_le_sum fun j _ ↦ ?_) (norm_nonneg _)
  rw [norm_smul, Real.norm_eq_abs, abs_mul]; gcongr
  exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hδ j])
/-- Uniform boundedness of `mdpdeInfluenceFun` over all probability vectors in the simplex. -/
theorem exists_norm_mdpdeInfluenceFun_le_simplex {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin 2)) : ∃ B ≥ 0, ∀ δ : Fin (L + 1) → ℝ, (∀ j, 0 ≤ δ j) →
      ∑ j, δ j = 1 → ‖mdpdeInfluenceFun plan β θ₀ δ‖ ≤ B :=
  have ⟨B, hB₀, hB⟩ := exists_norm_mdpdeInfluenceFun_le_of_abs_le plan β θ₀ zero_le_one
  ⟨B, hB₀, fun _ hnn hsum ↦ hB _ fun j ↦ by
    rw [abs_of_nonneg (hnn j), ← hsum]; exact Finset.single_le_sum (fun i _ ↦ hnn i) (by simp)⟩

/-! ### Section 4: Inspection-Time Leverage Asymptotics ($t_j \to \infty$) -/
/-- Parametric two-step, two-inspection SSALT plan with $x = (1, 2)$ and $t = \tau = (0, 1, T)$. -/
@[expose] def simplePlanWithEndTime (T : ℝ) (hT : 1 < T) : StepStressPlan 2 2 where
  stress := ![1, 2]
  stress_strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num
  stressChange := ![0, 1, T]; stressChange_zero := rfl
  stressChange_strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i; exacts [zero_lt_one, hT]
  inspect := ![0, 1, T]; inspect_zero := rfl
  inspect_strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i; exacts [zero_lt_one, hT]
  inspect_last := rfl; stressChange_mem_inspect := fun i ↦ ⟨i, by fin_cases i <;> rfl⟩
/-- Two-step, three-inspection SSALT plan ($x = (1, 2)$, $\tau = (0, 1, 3)$, $t = (0, 1, 2, 3)$). -/
@[expose] def twoStepThreeInspectPlan : StepStressPlan 2 3 where
  stress := ![1, 2]
  stress_strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num
  stressChange := ![0, 1, 3]; stressChange_zero := rfl
  stressChange_strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num
  inspect := ![0, 1, 2, 3]; inspect_zero := rfl
  inspect_strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num
  inspect_last := rfl
  stressChange_mem_inspect := fun i ↦ by fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩]
/-- Parametric terminal-time extension replacing $t_L = \tau_k$ with $\max(t_L, T)$. -/
@[expose] def extendTerminalTimePlan {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k) (T : ℝ) :
    StepStressPlan k L where
  stress := plan.stress; stress_strictMono := plan.stress_strictMono
  stressChange :=
    Fin.lastCases (max (plan.stressChange (Fin.last k)) T) (plan.stressChange ·.castSucc)
  stressChange_zero := (Fin.lastCases_castSucc (⟨0, hk⟩ : Fin k)).trans plan.stressChange_zero
  stressChange_strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    rw [Fin.lastCases_castSucc]; by_cases h : i.val + 1 = k
    · have hs : i.succ = Fin.last k := Fin.ext h; rw [hs, Fin.lastCases_last]
      exact (hs ▸ plan.stressChange_strictMono Fin.castSucc_lt_succ).trans_le (le_max_left _ _)
    · rw [show i.succ = (⟨i.val + 1, by omega⟩ : Fin k).castSucc from Fin.ext rfl,
        Fin.lastCases_castSucc]
      exact plan.stressChange_strictMono Fin.castSucc_lt_succ
  inspect := Fin.lastCases (max (plan.inspect (Fin.last L)) T) (plan.inspect ·.castSucc)
  inspect_zero :=
    (Fin.lastCases_castSucc (⟨0, plan.pos_inspect_of_pos hk⟩ : Fin L)).trans plan.inspect_zero
  inspect_strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    rw [Fin.lastCases_castSucc]; by_cases h : i.val + 1 = L
    · have hs : i.succ = Fin.last L := Fin.ext h; rw [hs, Fin.lastCases_last]
      exact (hs ▸ plan.inspect_strictMono Fin.castSucc_lt_succ).trans_le (le_max_left _ _)
    · rw [show i.succ = (⟨i.val + 1, by omega⟩ : Fin L).castSucc from Fin.ext rfl,
        Fin.lastCases_castSucc]
      exact plan.inspect_strictMono Fin.castSucc_lt_succ
  inspect_last := by simp only [Fin.lastCases_last, plan.inspect_last]
  stressChange_mem_inspect := fun i ↦ by
    have hL := plan.pos_inspect_of_pos hk; by_cases hlast : i.val + 1 = k
    · exact ⟨⟨L - 1, by omega⟩, by rw [show (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L from
        Fin.ext (Nat.sub_add_cancel hL), show i.succ = Fin.last k from Fin.ext hlast,
        Fin.lastCases_last, Fin.lastCases_last, plan.inspect_last]⟩
    · obtain ⟨j, hj⟩ := plan.stressChange_mem_inspect i
      have hj_ne : j.val + 1 ≠ L := fun hjl ↦ (plan.stressChange_strictMono (Fin.lt_def.mpr
        (show i.succ.val < (Fin.last k).val by dsimp [Fin.last]; omega))).ne
        (plan.inspect_last.symm.trans
          (by rw [← show j.succ = Fin.last L from Fin.ext hjl, hj])).symm
      exact ⟨j, by rw [show j.succ = (⟨j.val + 1, by omega⟩ : Fin L).castSucc from Fin.ext rfl,
        show i.succ = (⟨i.val + 1, by omega⟩ : Fin k).castSucc from Fin.ext rfl,
        Fin.lastCases_castSucc, Fin.lastCases_castSucc]; exact hj⟩
/-- Stress levels of `extendTerminalTimePlan` agree with `plan.stress`. -/
@[simp] lemma extendTerminalTimePlan_stress {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    (T : ℝ) : (extendTerminalTimePlan plan hk T).stress = plan.stress := rfl
/-- Non-terminal stress-change times of `extendTerminalTimePlan` agree with `plan`. -/
@[simp] lemma extendTerminalTimePlan_stressChange_castSucc {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (T : ℝ) (i : Fin k) :
    (extendTerminalTimePlan plan hk T).stressChange i.castSucc = plan.stressChange i.castSucc :=
  @Fin.lastCases_castSucc k (fun _ ↦ ℝ)
    (max (plan.stressChange (Fin.last k)) T) (plan.stressChange ·.castSucc) i
/-- Terminal inspection time of `extendTerminalTimePlan` equals
`max (plan.inspect (Fin.last L)) T`. -/
@[simp] lemma extendTerminalTimePlan_inspect_last {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (T : ℝ) : (extendTerminalTimePlan plan hk T).inspect (Fin.last L) =
      max (plan.inspect (Fin.last L)) T :=
  @Fin.lastCases_last L (fun _ ↦ ℝ) (max (plan.inspect (Fin.last L)) T) (plan.inspect ·.castSucc)
/-- Non-terminal inspection times of `extendTerminalTimePlan` agree with `plan`. -/
@[simp] lemma extendTerminalTimePlan_inspect_castSucc {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (T : ℝ) (j : Fin L) :
    (extendTerminalTimePlan plan hk T).inspect j.castSucc = plan.inspect j.castSucc :=
  @Fin.lastCases_castSucc L (fun _ ↦ ℝ) (max (plan.inspect (Fin.last L)) T)
    (plan.inspect ·.castSucc) j
@[simp] private lemma stageExposure_extendTerminalTimePlan {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (T : ℝ) (i : Fin k) (t : ℝ) :
    stageExposure (extendTerminalTimePlan plan hk T) i t = stageExposure plan i t := by
  rw [stageExposure_def, stageExposure_def, extendTerminalTimePlan_stressChange_castSucc]
  split_ifs; · rfl
  · rw [show i.succ = (⟨i.val + 1, by omega⟩ : Fin k).castSucc from Fin.ext rfl,
      extendTerminalTimePlan_stressChange_castSucc]
@[simp] private lemma cumExpCdf_extendTerminalTimePlan {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (T : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    cumExpCdf (extendTerminalTimePlan plan hk T) θ t = cumExpCdf plan θ t := by
  rw [cumExpCdf_def (extendTerminalTimePlan plan hk T), cumExpCdf_def plan]
  simp [cumHazard_def, stageRate_def]
@[simp] private lemma zVec_extendTerminalTimePlan_castSucc {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (T : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (j : Fin L) :
    zVec (extendTerminalTimePlan plan hk T) θ j.castSucc = zVec plan θ j.castSucc := by
  ext; rw [zVec_apply_eq (extendTerminalTimePlan plan hk T), zVec_apply_eq plan]
  simp [cumHazard_def, stageRate_def]
private lemma continuous_extendTerminalTimePlan {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) :
    (∀ m, Continuous (fun T ↦ cellProb (extendTerminalTimePlan plan hk T) θ₀ m ^ (β - 1) •
      cellGrad (extendTerminalTimePlan plan hk T) θ₀ m)) ∧
    (∀ δ, Continuous (fun T ↦ dpdEstimatingVec (extendTerminalTimePlan plan hk T) β δ θ₀)) ∧
    Continuous (fun T ↦ infoJ (extendTerminalTimePlan plan hk T) β θ₀) :=
  continuous_parametric_plan (extendTerminalTimePlan plan hk) hk (fun _ ↦ continuous_const)
    (Fin.lastCases ((continuous_const.max continuous_id).congr fun _ ↦
        (Fin.lastCases_last (motive := fun _ ↦ ℝ)).symm) fun i ↦ continuous_const.congr
      fun T ↦ (extendTerminalTimePlan_stressChange_castSucc plan hk T i).symm)
    (Fin.lastCases ((continuous_const.max continuous_id).congr fun T ↦
        (extendTerminalTimePlan_inspect_last plan hk T).symm) fun j ↦ continuous_const.congr
      fun T ↦ (extendTerminalTimePlan_inspect_castSucc plan hk T j).symm) β hθ₀
private lemma tendsto_exp_neg_mul_cumHazard_poly {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) {γ : ℝ} (hγ : 0 < γ)
    (w : Fin k → ℝ) : Tendsto (fun t ↦ Real.exp (-(γ * cumHazard plan θ₀ t)) *
      ∑ i : Fin k, stageExposure plan i t * w i) atTop (𝓝 0) := by
  let iL : Fin k := ⟨k - 1, by omega⟩; let τ := plan.stressChange iL.castSucc
  have hu := tendsto_id.atTop_add (tendsto_const_nhds (x := -τ))
  have hr := mul_pos hγ (stageRate_pos plan hθ₀ iL)
  refine ((((tendsto_pow_mul_exp_neg_const_mul hu hr 0).const_mul (Real.exp (-(γ * cumHazard
    plan θ₀ τ)) * ∑ i : Fin k, stageExposure plan i τ * w i)).add
    ((tendsto_pow_mul_exp_neg_const_mul hu hr 1).const_mul
      (Real.exp (-(γ * cumHazard plan θ₀ τ)) * w iL))).congr' ?_).trans (by simp)
  filter_upwards [eventually_ge_atTop τ] with t ht
  have h1 := cumHazard_eq_stageRate_mul_shifted plan hθ₀ ht (Or.inl (Nat.sub_add_cancel hk))
  have h2 := cumHazard_eq_stageRate_mul_shifted plan hθ₀ (le_refl τ)
    (Or.inl (Nat.sub_add_cancel hk))
  rw [sum_stageExposure_of_ge_last plan hk ht (w := w) (fun _ _ ↦ rfl),
    show cumHazard plan θ₀ t = cumHazard plan θ₀ τ + (t - τ) * stageRate plan θ₀ iL by linarith,
    show Real.exp (-(γ * (cumHazard plan θ₀ τ + (t - τ) * stageRate plan θ₀ iL))) = Real.exp
      (-(γ * cumHazard plan θ₀ τ)) * Real.exp (-(γ * stageRate plan θ₀ iL * (t - τ))) by
        rw [← Real.exp_add]; congr 1; ring]
  dsimp only [id_eq, τ, iL]; simp only [pow_zero, pow_one, one_mul, ← sub_eq_add_neg]; ring
private lemma tendsto_zVec_last_extendTerminalTimePlan {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) :
    Tendsto (fun T ↦ zVec (extendTerminalTimePlan plan hk T) θ₀ (Fin.last L)) atTop (𝓝 0) :=
  tendsto_euclidean2_iff.mpr fun r ↦ by
    simpa only [PiLp.zero_apply, zVec_apply_eq, extendTerminalTimePlan_inspect_last, cumHazard_def,
      stageRate_def, stageExposure_extendTerminalTimePlan, extendTerminalTimePlan_stress, one_mul,
      Function.comp_def] using (tendsto_exp_neg_mul_cumHazard_poly plan hk hθ₀ zero_lt_one
        (fun i ↦ stageWeight θ₀ r (plan.stress i))).comp
          (tendsto_max_atTop (plan.inspect (Fin.last L)))
/-- Terminal failure cell $j = L$ (`(t_{L-1}, T]`): $\pi_L(T)^{\beta - 1} \boldsymbol{w}_L(T) \to
-(1 - G_T(t_{L-1}))^{\beta - 1} \boldsymbol{z}_{L-1}$ for all $\beta \in \mathbb{R}$. -/
theorem tendsto_terminalFailureCell_extendTerminalTimePlan {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) :
    let jLast : Fin L := ⟨L - 1, Nat.sub_lt (plan.pos_inspect_of_pos hk) Nat.one_pos⟩
    Tendsto (fun T ↦ cellProb (extendTerminalTimePlan plan hk T) θ₀ jLast.castSucc ^ (β - 1) •
      cellGrad (extendTerminalTimePlan plan hk T) θ₀ jLast.castSucc) atTop
      (𝓝 (-((1 - cumExpCdf plan θ₀ (plan.inspect jLast.castSucc)) ^ (β - 1)) •
        zVec plan θ₀ jLast.castSucc)) := by
  intro jLast; have hs : jLast.succ = Fin.last L := Fin.ext (Nat.sub_add_cancel
    (plan.pos_inspect_of_pos hk))
  have hsurv : 0 < 1 - cumExpCdf plan θ₀ (plan.inspect jLast.castSucc) := by
    rw [cumExpCdf_def, sub_sub_cancel]; exact Real.exp_pos _
  rw [neg_smul, ← smul_neg]; refine tendsto_cell_rpow_smul β hsurv ?_ ?_
  · simpa only [cellProb_castSucc, hs, extendTerminalTimePlan_inspect_last,
      extendTerminalTimePlan_inspect_castSucc, cumExpCdf_extendTerminalTimePlan,
      Function.comp_def] using ((tendsto_cumExpCdf_atTop plan hk hθ₀).comp
        (tendsto_max_atTop (plan.inspect (Fin.last L)))).sub tendsto_const_nhds
  · simpa only [cellGrad_castSucc, hs, zVec_extendTerminalTimePlan_castSucc, zero_sub] using
      (tendsto_zVec_last_extendTerminalTimePlan plan hk hθ₀).sub tendsto_const_nhds
/-- Counterexample on `simplePlanWithEndTime T` for cell $j = L$ at $\beta = 0$: finite limit. -/
theorem tendsto_failureCell_simplePlanWithEndTime_zero {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : 0 < θ₀ 0) : let P₂ := simplePlanWithEndTime 2 one_lt_two
    (Tendsto (fun T ↦ cellProb (extendTerminalTimePlan P₂ (by decide) T) θ₀ ⟨1, by decide⟩ ^
        ((0 : ℝ) - 1) • cellGrad (extendTerminalTimePlan P₂ (by decide) T) θ₀ ⟨1, by decide⟩)
      atTop (𝓝 (-((1 - cumExpCdf P₂ θ₀ 1)⁻¹) • zVec P₂ θ₀ (⟨1, by decide⟩ : Fin 3)))) ∧
    (∃ B ≥ 0, ∀ T (hT : 2 ≤ T), ‖cellProb (simplePlanWithEndTime T (by linarith)) θ₀
        ⟨1, by decide⟩ ^ ((0 : ℝ) - 1) •
      cellGrad (simplePlanWithEndTime T (by linarith)) θ₀ ⟨1, by decide⟩‖ ≤ B) := by
  intro P₂
  have hlim' : Tendsto (fun T ↦ cellProb (extendTerminalTimePlan P₂ (by decide) T) θ₀
      ⟨1, by decide⟩ ^ ((0 : ℝ) - 1) • cellGrad (extendTerminalTimePlan P₂ (by decide) T) θ₀
        ⟨1, by decide⟩) atTop
      (𝓝 (-((1 - cumExpCdf P₂ θ₀ 1)⁻¹) • zVec P₂ θ₀ (⟨1, by decide⟩ : Fin 3))) := by
    simpa only [show (⟨2 - 1, _⟩ : Fin 2).castSucc = (⟨1, by decide⟩ : Fin 3) from rfl,
      show P₂.inspect ⟨1, by decide⟩ = 1 from rfl, zero_sub, Real.rpow_neg_one] using
      tendsto_terminalFailureCell_extendTerminalTimePlan P₂ (by decide) 0 hθ₀
  obtain ⟨B, hB₀, hB⟩ := exists_norm_le_of_continuousOn_of_tendsto_atTop (t₀ := 2)
    ((continuous_extendTerminalTimePlan P₂ (by decide) 0 hθ₀).1 ⟨1, by decide⟩).continuousOn hlim'
  refine ⟨hlim', B, hB₀, fun T hT ↦ ?_⟩
  rw [show simplePlanWithEndTime T (by linarith) = extendTerminalTimePlan P₂ (by decide) T by
    ext i <;> [rfl; fin_cases i <;> [rfl; rfl; exact (max_eq_right hT).symm];
      fin_cases i <;> [rfl; rfl; exact (max_eq_right hT).symm]]]; exact hB T hT
/-- Survival cell `Fin.last L` at $\beta = 0$: $\theta_0$-entry diverges to $-\infty$. -/
theorem tendsto_survivalCell_zero_extendTerminalTimePlan_atBot {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 0 < k) (θ₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun T ↦ cellGrad (extendTerminalTimePlan plan hk T) θ₀ (Fin.last L) 0 *
      cellProb (extendTerminalTimePlan plan hk T) θ₀ (Fin.last L) ^ ((0 : ℝ) - 1))
      atTop atBot := by
  let iL : Fin k := ⟨k - 1, by omega⟩; let τ := plan.stressChange iL.castSucc
  have hτ : τ ≤ plan.inspect (Fin.last L) :=
    plan.inspect_last ▸ plan.stressChange_strictMono.monotone (Fin.le_last _)
  refine tendsto_atBot_mono' atTop ?_ (tendsto_neg_atTop_atBot.comp ((tendsto_id.atTop_add
    (tendsto_const_nhds (x := -τ))).atTop_mul_const (Real.exp_pos (θ₀ 1 * plan.stress iL))))
  filter_upwards [eventually_ge_atTop (plan.inspect (Fin.last L))] with T hT
  simp only [cellGrad_last, PiLp.neg_apply, zVec_apply_zero, cellProb_last, cumExpCdf_def,
    sub_sub_cancel, zero_sub, Real.rpow_neg_one, extendTerminalTimePlan_inspect_last,
    max_eq_right hT, stageExposure_extendTerminalTimePlan, extendTerminalTimePlan_stress,
    Function.comp_apply, id_eq, show cumHazard (extendTerminalTimePlan plan hk T) θ₀ T =
      cumHazard plan θ₀ T by simp [cumHazard_def, stageRate_def]]
  rw [neg_mul, mul_assoc, mul_comm _ (Real.exp (-cumHazard plan θ₀ T))⁻¹,
    mul_inv_cancel_left₀ (Real.exp_pos _).ne', neg_le_neg_iff, ← sub_eq_add_neg,
    ← stageExposure_eq_sub_of_mem plan (hτ.trans hT) (Or.inl (Nat.sub_add_cancel hk))]
  exact Finset.single_le_sum (f := fun i ↦ stageExposure plan i T * Real.exp (θ₀ 1 * plan.stress i))
    (fun r _ ↦ mul_nonneg (stageExposure_nonneg plan r T) (Real.exp_pos _).le) (Finset.mem_univ iL)
/-- Under survival contamination $\boldsymbol{\delta} = \boldsymbol{e}_{L+1}$ at $\beta = 0$,
`‖dpdEstimatingVec‖ → +∞` as $T \to \infty$. -/
theorem tendsto_norm_dpdEstimatingVec_zero_survival_atTop {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) :
    Tendsto (fun T ↦ ‖dpdEstimatingVec (extendTerminalTimePlan plan hk T) 0
      (Pi.single (Fin.last L) (1 : ℝ)) θ₀‖) atTop atTop := by
  refine tendsto_atTop_mono (fun T ↦ ?_) (tendsto_neg_atBot_atTop.comp
    (tendsto_survivalCell_zero_extendTerminalTimePlan_atBot plan hk θ₀))
  rw [dpdEstimatingVec_zero_single_eq (extendTerminalTimePlan plan hk T) hk hθ₀ (Fin.last L)]
  exact (show -(cellGrad (extendTerminalTimePlan plan hk T) θ₀ (Fin.last L) 0 *
      cellProb (extendTerminalTimePlan plan hk T) θ₀ (Fin.last L) ^ ((0 : ℝ) - 1)) ≤
      |logScoreVec (extendTerminalTimePlan plan hk T) θ₀ (Fin.last L) 0| by
    rw [logScoreVec_apply, zero_sub, Real.rpow_neg_one, mul_comm]; exact neg_le_abs _).trans
      (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 0)
/-- For $\beta > 0$, on `Fin.last L`, $\pi_{L+1}(T)^{\beta - 1} \boldsymbol{w}_{L+1}(T) \to 0$. -/
theorem tendsto_survivalCell_pos_extendTerminalTimePlan_zero {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) {β : ℝ} (hβ : 0 < β) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) :
    Tendsto (fun T ↦ cellProb (extendTerminalTimePlan plan hk T) θ₀ (Fin.last L) ^ (β - 1) •
      cellGrad (extendTerminalTimePlan plan hk T) θ₀ (Fin.last L)) atTop (𝓝 0) := by
  rw [tendsto_euclidean2_iff]; intro r
  refine Tendsto.congr (fun T ↦ ?_) (neg_zero (G := ℝ) ▸ ((tendsto_exp_neg_mul_cumHazard_poly plan
    hk hθ₀ hβ (fun i ↦ stageWeight θ₀ r (plan.stress i))).comp
      (tendsto_max_atTop (plan.inspect (Fin.last L)))).neg)
  simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul, cellGrad_last, PiLp.neg_apply,
    zVec_apply_eq, cellProb_last, cumExpCdf_def, sub_sub_cancel,
    extendTerminalTimePlan_inspect_last, cumHazard_def, stageRate_def,
    stageExposure_extendTerminalTimePlan, extendTerminalTimePlan_stress, ← Real.exp_mul]
  rw [mul_neg, ← mul_assoc, ← Real.exp_add]; congr 2; congr 1; ring
/-- On `extendTerminalTimePlan twoStepThreeInspectPlan _ T`, for $\beta > -1$, `infoJ` converges
as $T \to \infty$ to `infoJ (simplePlanWithEndTime 2 one_lt_two) β θ₀`. -/
theorem tendsto_infoJ_twoStepThreeInspectPlan {β : ℝ} (hβ : -1 < β)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) :
    Tendsto (fun T ↦ infoJ (extendTerminalTimePlan twoStepThreeInspectPlan (by decide) T) β θ₀)
      atTop (𝓝 (infoJ (simplePlanWithEndTime 2 one_lt_two) β θ₀)) := by
  let P₂ := simplePlanWithEndTime 2 one_lt_two; let Q := twoStepThreeInspectPlan
  let pT := extendTerminalTimePlan Q (by decide)
  have hse i t : stageExposure Q i t = stageExposure P₂ i t := by
    rw [stageExposure_def, stageExposure_def]; fin_cases i <;> rfl
  have hexp t : cumHazard Q θ₀ t = cumHazard P₂ θ₀ t := by
    simp only [cumHazard_def, hse, stageRate_def]; rfl
  have hpi T (m : Fin 3) : cumExpCdf (pT T) θ₀ ((pT T).inspect m.castSucc) =
      cumExpCdf P₂ θ₀ (P₂.inspect m) := by
    rw [extendTerminalTimePlan_inspect_castSucc, cumExpCdf_extendTerminalTimePlan, cumExpCdf_def,
      hexp, ← cumExpCdf_def]; fin_cases m <;> rfl
  have hzi T (m : Fin 3) : zVec (pT T) θ₀ m.castSucc = zVec P₂ θ₀ m := by
    rw [zVec_extendTerminalTimePlan_castSucc]; ext r
    simp only [zVec_apply_eq, hexp, hse]; fin_cases m <;> rfl
  refine tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun s ↦ ?_
  have h01 (j : Fin 2) T : (cellProb (pT T) θ₀ j.castSucc.castSucc ^ (β - 1) •
      cellGrad (pT T) θ₀ j.castSucc.castSucc) r * cellGrad (pT T) θ₀ j.castSucc.castSucc s =
      (cellProb P₂ θ₀ j.castSucc ^ (β - 1) • cellGrad P₂ θ₀ j.castSucc) r *
        cellGrad P₂ θ₀ j.castSucc s := by
    simp only [PiLp.smul_apply, smul_eq_mul, cellGrad_castSucc, cellProb_castSucc,
      show (j.castSucc.succ : Fin 4) = (⟨j.val + 1, by omega⟩ : Fin 3).castSucc from Fin.ext rfl,
      PiLp.sub_apply, hpi, hzi]; rfl
  have h2 : Tendsto (fun T ↦ (cellProb (pT T) θ₀ 2 ^ (β - 1) • cellGrad (pT T) θ₀ 2) r *
      cellGrad (pT T) θ₀ 2 s) atTop (𝓝 ((cellProb P₂ θ₀ 2 ^ (β - 1) •
        cellGrad P₂ θ₀ 2) r * cellGrad P₂ θ₀ 2 s)) := by
    have hz := (tendsto_euclidean2_iff.mp (tendsto_zVec_last_extendTerminalTimePlan Q (by decide)
        hθ₀) s).sub (tendsto_const_nhds (x := zVec P₂ θ₀ (Fin.last 2) s))
    rw [PiLp.zero_apply, zero_sub] at hz
    have hg : Tendsto (fun T ↦ cellGrad (pT T) θ₀ 2 s) atTop (𝓝 (cellGrad P₂ θ₀ (Fin.last 2) s)) :=
      (show -(zVec P₂ θ₀ (Fin.last 2) s) = cellGrad P₂ θ₀ (Fin.last 2) s by
        rw [cellGrad_last]; rfl) ▸ hz.congr fun T ↦ by
          simp only [cellGrad_castSucc, show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
            show (Fin.last 2).succ = Fin.last 3 from rfl, PiLp.sub_apply, hzi T (Fin.last 2)]; rfl
    have heq : (-((1 - cumExpCdf Q θ₀ (Q.inspect (2 : Fin 3).castSucc)) ^ (β - 1)) •
          zVec Q θ₀ (2 : Fin 3).castSucc) r * cellGrad P₂ θ₀ (Fin.last 2) s =
        (cellProb P₂ θ₀ (Fin.last 2) ^ (β - 1) • cellGrad P₂ θ₀ (Fin.last 2)) r *
          cellGrad P₂ θ₀ (Fin.last 2) s := by
      simp only [cellGrad_last, cellProb_last, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
        cumExpCdf_def, hexp, show zVec Q θ₀ (2 : Fin 3).castSucc = zVec P₂ θ₀ (Fin.last 2) from
          (zVec_extendTerminalTimePlan_castSucc Q (by decide) 0 θ₀ (Fin.last 2)).symm.trans
            (hzi 0 (Fin.last 2)), show Q.inspect (2 : Fin 3).castSucc = P₂.inspect (Fin.last 2)
              from rfl]; ring
    exact heq ▸ (tendsto_euclidean2_iff.mp
      (tendsto_terminalFailureCell_extendTerminalTimePlan Q (by decide) β hθ₀) r).mul hg
  have h3 : Tendsto (fun T ↦ (cellProb (pT T) θ₀ 3 ^ (β - 1) • cellGrad (pT T) θ₀ 3) r *
      cellGrad (pT T) θ₀ 3 s) atTop (𝓝 0) := by
    have hsv := tendsto_euclidean2_iff.mp (tendsto_survivalCell_pos_extendTerminalTimePlan_zero
      Q (by decide) (by linarith : 0 < (β + 1) / 2) hθ₀)
    refine Tendsto.congr (fun T ↦ ?_) (mul_zero (0 : ℝ) ▸ (hsv r).mul (hsv s))
    have hp := (Real.rpow_add (cellProb_pos (pT T) (by decide) hθ₀ (Fin.last 3))
      ((β + 1) / 2 - 1) ((β + 1) / 2 - 1)).symm
    rw [show (β + 1) / 2 - 1 + ((β + 1) / 2 - 1) = β - 1 by ring] at hp
    change _ * _ = (cellProb (pT T) θ₀ (Fin.last 3) ^ (β - 1) •
      cellGrad (pT T) θ₀ (Fin.last 3)) r * cellGrad (pT T) θ₀ (Fin.last 3) s
    simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination cellGrad (pT T) θ₀ (Fin.last 3) r * cellGrad (pT T) θ₀ (Fin.last 3) s * hp
  simp only [infoJ_apply]; rw [Fin.sum_univ_three]
  refine Tendsto.congr (fun T ↦ ?_) (((tendsto_const_nhds.add h2).add h3).trans (by rw [add_zero]))
  rw [Fin.sum_univ_four]; exact congrArg (· + _ + _)
    (congrArg₂ (· + ·) (h01 ⟨0, by decide⟩ T).symm (h01 ⟨1, by decide⟩ T).symm)
/-- On `extendTerminalTimePlan twoStepThreeInspectPlan _ T`, at $\beta = 0$ with
$\boldsymbol{\delta} = \boldsymbol{e}_4$, `‖mdpdeInfluenceFun‖ → +∞`. -/
theorem tendsto_norm_mdpdeInfluenceFun_zero_survival_atTop {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : 0 < θ₀ 0) : Tendsto (fun T ↦ ‖mdpdeInfluenceFun (extendTerminalTimePlan
      twoStepThreeInspectPlan (by decide) T) 0 θ₀ (Pi.single (Fin.last 3) (1 : ℝ))‖)
      atTop atTop := by
  let pT := extendTerminalTimePlan twoStepThreeInspectPlan (by decide)
  let C := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (infoJ (simplePlanWithEndTime 2 one_lt_two) 0 θ₀)‖ + 1
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_norm_dpdEstimatingVec_zero_survival_atTop
    twoStepThreeInspectPlan (by decide) hθ₀).atTop_mul_const (inv_pos.mpr (by positivity : 0 < C)))
  filter_upwards [((Matrix.continuous_toEuclideanCLM.tendsto _ |>.comp
    (tendsto_infoJ_twoStepThreeInspectPlan (β := 0) (by norm_num) hθ₀)).norm).eventually
      (ge_mem_nhds (lt_add_one _))] with T hT_op
  have hid : Matrix.toEuclideanCLM (𝕜 := ℝ) (infoJ (pT T) 0 θ₀) (mdpdeInfluenceFun (pT T) 0 θ₀
      (Pi.single (Fin.last 3) 1)) = dpdEstimatingVec (pT T) 0 (Pi.single (Fin.last 3) 1) θ₀ := by
    rw [mdpdeInfluenceFun_def, ← Matrix.toEuclideanCLM_apply,
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply
        (infoJ_posDef (pT T) (by decide) 0 hθ₀).det_pos.ne']
  have hle := ((Matrix.toEuclideanCLM (𝕜 := ℝ) (infoJ (pT T) 0 θ₀)).le_opNorm
    (mdpdeInfluenceFun (pT T) 0 θ₀ (Pi.single (Fin.last 3) (1 : ℝ)))).trans
    (mul_le_mul_of_nonneg_right hT_op (norm_nonneg _))
  rw [hid] at hle; exact (div_le_iff₀' (by positivity : 0 < C)).mpr hle |>.trans_eq'
    (by rw [mul_comm, div_eq_inv_mul])
/-- For $\beta > 0$, every cell $m$ of $\pi_m(T)^{\beta - 1} \boldsymbol{w}_m(T)$ on
`extendTerminalTimePlan plan hk T` converges finitely as $T \to \infty$. -/
theorem exists_tendsto_cell_pos_extendTerminalTimePlan {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) {β : ℝ} (hβ : 0 < β) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    (m : Fin (L + 1)) : ∃ v : EuclideanSpace ℝ (Fin 2), Tendsto (fun T ↦
      cellProb (extendTerminalTimePlan plan hk T) θ₀ m ^ (β - 1) •
        cellGrad (extendTerminalTimePlan plan hk T) θ₀ m) atTop (𝓝 v) := by
  refine Fin.lastCases ⟨0, tendsto_survivalCell_pos_extendTerminalTimePlan_zero plan hk hβ hθ₀⟩
    (fun j ↦ ?_) m
  by_cases hlast : j.val + 1 = L
  · rw [show j = ⟨L - 1, Nat.sub_lt (plan.pos_inspect_of_pos hk) Nat.one_pos⟩ from
      Fin.ext (by dsimp; omega)]
    exact ⟨_, tendsto_terminalFailureCell_extendTerminalTimePlan plan hk β hθ₀⟩
  · refine ⟨cellProb plan θ₀ j.castSucc ^ (β - 1) • cellGrad plan θ₀ j.castSucc,
      Tendsto.congr (fun T ↦ ?_) tendsto_const_nhds⟩
    simp only [cellProb_castSucc, cellGrad_castSucc,
      show j.succ = (⟨j.val + 1, by omega⟩ : Fin L).castSucc from Fin.ext rfl,
      extendTerminalTimePlan_inspect_castSucc, cumExpCdf_extendTerminalTimePlan,
      zVec_extendTerminalTimePlan_castSucc]
/-- For $\beta > 0$, `‖dpdEstimatingVec (extendTerminalTimePlan plan hk T) β δ θ₀‖` stays
bounded for $T \ge t_L$. -/
theorem exists_norm_dpdEstimatingVec_pos_extendTerminalTimePlan_le {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 0 < k) {β : ℝ} (hβ : 0 < β)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (δ : Fin (L + 1) → ℝ) :
    ∃ B ≥ 0, ∀ T ≥ plan.inspect (Fin.last L),
      ‖dpdEstimatingVec (extendTerminalTimePlan plan hk T) β δ θ₀‖ ≤ B :=
  exists_norm_dpdEstimatingVec_le_of_tendsto_cells (extendTerminalTimePlan plan hk) β θ₀ δ
    (plan.inspect (Fin.last L)) ((continuous_extendTerminalTimePlan plan hk β hθ₀).2.1 δ)
    (Fin.lastCases ⟨1, Tendsto.congr (fun _ ↦ by simp [Function.comp_apply])
      ((tendsto_cumExpCdf_atTop plan hk hθ₀).comp (tendsto_max_atTop (plan.inspect
        (Fin.last L))))⟩ fun j ↦ ⟨cumExpCdf plan θ₀ (plan.inspect j.castSucc),
      Tendsto.congr (fun _ ↦ by simp) tendsto_const_nhds⟩)
    (exists_tendsto_cell_pos_extendTerminalTimePlan plan hk hβ hθ₀)
/-- For $\beta > 0$, on `extendTerminalTimePlan twoStepThreeInspectPlan _ T`,
`‖mdpdeInfluenceFun‖` stays uniformly bounded for all $T \ge 3$. -/
theorem exists_norm_mdpdeInfluenceFun_pos_twoStepThreeInspectPlan_le {β : ℝ} (hβ : 0 < β)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (δ : Fin 4 → ℝ) : ∃ B ≥ 0, ∀ T ≥ 3,
      ‖mdpdeInfluenceFun (extendTerminalTimePlan twoStepThreeInspectPlan (by decide) T) β θ₀
        δ‖ ≤ B := by
  let P₂ := simplePlanWithEndTime 2 one_lt_two
  let pT := extendTerminalTimePlan twoStepThreeInspectPlan (by decide)
  obtain ⟨B₁, hB₁₀, hB₁⟩ := exists_norm_le_of_continuousOn_of_tendsto_atTop (t₀ := 3)
    (continuous_iff_continuousAt.mpr fun T ↦ (continuousAt_toEuclideanCLM_inv
      (infoJ_posDef (pT T) (by decide) β hθ₀).det_pos.ne').tendsto.comp
      ((continuous_extendTerminalTimePlan twoStepThreeInspectPlan (by decide) β
        hθ₀).2.2.continuousAt)).continuousOn
    ((continuousAt_toEuclideanCLM_inv (infoJ_posDef P₂ (by decide) β hθ₀).det_pos.ne').tendsto.comp
      (tendsto_infoJ_twoStepThreeInspectPlan (by linarith : -1 < β) hθ₀))
  obtain ⟨B₂, hB₂₀, hB₂⟩ := exists_norm_dpdEstimatingVec_pos_extendTerminalTimePlan_le
    twoStepThreeInspectPlan (by decide) hβ hθ₀ δ
  refine ⟨B₁ * B₂, mul_nonneg hB₁₀ hB₂₀, fun T hT ↦ ?_⟩
  rw [mdpdeInfluenceFun_def, ← Matrix.toEuclideanCLM_apply]
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) ((infoJ (pT T) β θ₀)⁻¹)).le_opNorm _).trans
    (mul_le_mul (hB₁ T hT) (hB₂ T hT) (norm_nonneg _) hB₁₀)
/-! ### Section 5: Stress-Level Leverage Asymptotics ($x_i \to \infty$) -/
/-- When $\theta_1 < 0$, $\lambda(\boldsymbol{\theta}, x) \to 0$ as $x \to \infty$. -/
theorem tendsto_rate_atTop_nhds_zero {θ : EuclideanSpace ℝ (Fin 2)} (hθ₁ : θ 1 < 0) :
    Tendsto (rate θ) atTop (𝓝 0) :=
  ((mul_zero (θ 0)) ▸ (tendsto_exp_neg_mul_atTop hθ₁ 0).const_mul (θ 0)).congr' <|
    (eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦ by rw [rate_def, max_eq_right hx]
/-- When $\theta_0 > 0$ and $\theta_1 > 0$, $\lambda(\boldsymbol{\theta}, x) \to +\infty$. -/
theorem tendsto_rate_atTop_atTop {θ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ 0) (hθ₁ : 0 < θ 1) :
    Tendsto (rate θ) atTop atTop :=
  Tendsto.congr (fun x ↦ (rate_def θ x).symm)
    ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hθ₁)).const_mul_atTop hθ₀)
/-- When $\theta_1 = 0$, $\lambda(\boldsymbol{\theta}, x) \to \theta_0$ as $x \to \infty$. -/
theorem tendsto_rate_atTop_of_eq_zero {θ : EuclideanSpace ℝ (Fin 2)} (hθ₁ : θ 1 = 0) :
    Tendsto (rate θ) atTop (𝓝 (θ 0)) :=
  Tendsto.congr (fun x ↦ by simp [rate_def, hθ₁]) tendsto_const_nhds
/-- Counterexample at $\boldsymbol{\theta} = (1, 0)$:
$\lambda(\boldsymbol{\theta}, x) \to 1 \ne 0$. -/
theorem counterexample_rate_tendsto_zero_theta1_zero :
    let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    0 < θ 0 ∧ θ 1 = 0 ∧ Tendsto (rate θ) atTop (𝓝 1) ∧ ¬ Tendsto (rate θ) atTop (𝓝 0) :=
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have ht : Tendsto (rate θ) atTop (𝓝 1) := tendsto_rate_atTop_of_eq_zero (θ := θ) rfl
  ⟨zero_lt_one, rfl, ht, fun h ↦ one_ne_zero (tendsto_nhds_unique ht h)⟩
/-- Parametric terminal-stress extension replacing $x_k$ with $\max(x_k, X)$. -/
@[expose] def replaceLastStressPlan {k L : ℕ} (plan : StepStressPlan k L) (X : ℝ) :
    StepStressPlan k L where
  stress := fun i ↦ if i.val + 1 = k then max (plan.stress i) X else plan.stress i
  stress_strictMono := fun i₁ i₂ hlt ↦ by
    have hne : i₁.val + 1 ≠ k := ne_of_lt (Nat.lt_of_le_of_lt hlt i₂.isLt)
    dsimp only; simp only [hne, ↓reduceIte]; split_ifs
    exacts [(plan.stress_strictMono hlt).trans_le (le_max_left _ _), plan.stress_strictMono hlt]
  stressChange := plan.stressChange; stressChange_zero := plan.stressChange_zero
  stressChange_strictMono := plan.stressChange_strictMono; inspect := plan.inspect
  inspect_zero := plan.inspect_zero; inspect_strictMono := plan.inspect_strictMono
  inspect_last := plan.inspect_last; stressChange_mem_inspect := plan.stressChange_mem_inspect
/-- Stress-change times of `replaceLastStressPlan` agree with `plan.stressChange`. -/
@[simp] lemma replaceLastStressPlan_stressChange {k L : ℕ} (plan : StepStressPlan k L) (X : ℝ) :
    (replaceLastStressPlan plan X).stressChange = plan.stressChange := rfl
/-- Inspection times of `replaceLastStressPlan` agree with `plan.inspect`. -/
@[simp] lemma replaceLastStressPlan_inspect {k L : ℕ} (plan : StepStressPlan k L) (X : ℝ) :
    (replaceLastStressPlan plan X).inspect = plan.inspect := rfl
/-- Non-terminal stress levels of `replaceLastStressPlan` agree with `plan.stress`. -/
lemma replaceLastStressPlan_stress_of_ne {k L : ℕ} (plan : StepStressPlan k L) (X : ℝ) {i : Fin k}
    (hi : i.val + 1 ≠ k) : (replaceLastStressPlan plan X).stress i = plan.stress i := by
  change (if i.val + 1 = k then max (plan.stress i) X else plan.stress i) = _; simp [hi]
/-- Terminal stress level of `replaceLastStressPlan` equals `max (plan.stress i) X`. -/
lemma replaceLastStressPlan_stress_of_eq {k L : ℕ} (plan : StepStressPlan k L) (X : ℝ) {i : Fin k}
    (hi : i.val + 1 = k) : (replaceLastStressPlan plan X).stress i = max (plan.stress i) X := by
  change (if i.val + 1 = k then max (plan.stress i) X else plan.stress i) = _; simp [hi]
@[simp] private lemma stageExposure_replaceLastStressPlan {k L : ℕ} (plan : StepStressPlan k L)
    (X : ℝ) (i : Fin k) (t : ℝ) : stageExposure (replaceLastStressPlan plan X) i t =
      stageExposure plan i t := by simp only [stageExposure_def, replaceLastStressPlan_stressChange]
private lemma inspect_le_or_ge_lastStressChange {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    (j : Fin L) : plan.inspect j.succ ≤ plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc ∨
      plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc ≤ plan.inspect j.castSucc := by
  obtain ⟨hlo, hhi⟩ := plan.inspect_mem_stage hk j; let i := plan.inspectStage hk j
  by_cases hlast : i.val + 1 = k
  · exact Or.inr ((Fin.ext (by dsimp [i]; omega) : ⟨k - 1, _⟩ = i) ▸ hlo)
  · exact Or.inl (hhi.trans (plan.stressChange_strictMono.monotone
      (Fin.succ_le_castSucc_iff.mpr (Fin.lt_def.mpr (by dsimp [i]; omega)))))
private lemma sum_stageExposure_replaceLastStressPlan_of_le {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (X : ℝ) {t : ℝ} (ht : t ≤ plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc)
    (w : ℝ → ℝ) : ∑ i : Fin k, stageExposure (replaceLastStressPlan plan X) i t *
      w ((replaceLastStressPlan plan X).stress i) =
        ∑ i : Fin k, stageExposure plan i t * w (plan.stress i) :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [stageExposure_replaceLastStressPlan]; by_cases hi : i.val + 1 = k
    · rw [show i = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp; omega),
        stageExposure_eq_zero_of_le plan ht, zero_mul, zero_mul]
    · rw [replaceLastStressPlan_stress_of_ne plan X hi]
private lemma cumHazard_replaceLastStressPlan_of_le {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (X : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : t ≤ plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc) :
    cumHazard (replaceLastStressPlan plan X) θ t = cumHazard plan θ t := by
  simpa only [cumHazard_def, stageRate_def, ← rate_def] using
    sum_stageExposure_replaceLastStressPlan_of_le plan hk X ht (rate θ)
private lemma cumHazard_replaceLastStressPlan_of_ge {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (X : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc ≤ t) :
    cumHazard (replaceLastStressPlan plan X) θ t =
      cumHazard plan θ (plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc) +
        (t - plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc) *
          rate θ (max (plan.stress ⟨k - 1, by omega⟩) X) := by
  simp only [cumHazard_def, stageRate_def, rate_def, stageExposure_replaceLastStressPlan]
  rw [sum_stageExposure_of_ge_last plan hk ht (w := fun i ↦ θ 0 * Real.exp (θ 1 * plan.stress i))
    fun i hi ↦ by rw [replaceLastStressPlan_stress_of_ne plan X hi],
    replaceLastStressPlan_stress_of_eq plan X (Nat.sub_add_cancel hk)]
private lemma zVec_replaceLastStressPlan_of_ge {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    (X : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) {m : Fin (L + 1)}
    (hm : plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc ≤ plan.inspect m) (r : Fin 2) :
    let iL : Fin k := ⟨k - 1, by omega⟩; let τ := plan.stressChange iL.castSucc
    zVec (replaceLastStressPlan plan X) θ m r = Real.exp (-(cumHazard plan θ τ +
      (plan.inspect m - τ) * rate θ (max (plan.stress iL) X))) * ((∑ i : Fin k,
      stageExposure plan i τ * stageWeight θ r (plan.stress i)) +
      (plan.inspect m - τ) * stageWeight θ r (max (plan.stress iL) X)) := by
  simp only [zVec_apply_eq, replaceLastStressPlan_inspect, stageExposure_replaceLastStressPlan,
    cumHazard_replaceLastStressPlan_of_ge plan hk X θ hm]
  rw [sum_stageExposure_of_ge_last plan hk hm (w := fun i ↦ stageWeight θ r (plan.stress i))
      fun i hi ↦ by rw [replaceLastStressPlan_stress_of_ne plan X hi],
    replaceLastStressPlan_stress_of_eq plan X (Nat.sub_add_cancel hk)]
private lemma cellProb_replaceLastStressPlan_of_ge {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (X : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2)) {j : Fin L}
    (hj : plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc ≤ plan.inspect j.castSucc) :
    let iL : Fin k := ⟨k - 1, by omega⟩; let τ := plan.stressChange iL.castSucc
    let mx := max (plan.stress iL) X
    cellProb (replaceLastStressPlan plan X) θ₀ j.castSucc =
      Real.exp (-(cumHazard plan θ₀ τ + (plan.inspect j.castSucc - τ) * rate θ₀ mx)) *
        (1 - Real.exp (-((plan.inspect j.succ - plan.inspect j.castSucc) * rate θ₀ mx))) := by
  simp only [cellProb_castSucc, replaceLastStressPlan_inspect, cumExpCdf_def,
    cumHazard_replaceLastStressPlan_of_ge plan hk X θ₀ hj, cumHazard_replaceLastStressPlan_of_ge
      plan hk X θ₀ (hj.trans (plan.inspect_strictMono Fin.castSucc_lt_succ).le)]
  rw [exp_neg_sub_split]; ring
private lemma cellGrad_replaceLastStressPlan_of_ge {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (X : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2)) {j : Fin L}
    (hj : plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc ≤ plan.inspect j.castSucc)
    (r : Fin 2) : let iL : Fin k := ⟨k - 1, by omega⟩; let τ := plan.stressChange iL.castSucc
    let mx := max (plan.stress iL) X
    let A := ∑ i : Fin k, stageExposure plan i τ * stageWeight θ₀ r (plan.stress i)
    cellGrad (replaceLastStressPlan plan X) θ₀ j.castSucc r =
      Real.exp (-(cumHazard plan θ₀ τ + (plan.inspect j.castSucc - τ) * rate θ₀ mx)) *
        (Real.exp (-((plan.inspect j.succ - plan.inspect j.castSucc) * rate θ₀ mx)) *
          (A + (plan.inspect j.succ - τ) * stageWeight θ₀ r mx) -
          (A + (plan.inspect j.castSucc - τ) * stageWeight θ₀ r mx)) := by
  simp only [cellGrad_castSucc, PiLp.sub_apply]
  rw [zVec_replaceLastStressPlan_of_ge plan hk X θ₀
      (hj.trans (plan.inspect_strictMono Fin.castSucc_lt_succ).le) r,
    zVec_replaceLastStressPlan_of_ge plan hk X θ₀ hj r, exp_neg_sub_split]; ring
private lemma cell_replaceLastStressPlan_of_le {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    (β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2)) {j : Fin L}
    (hle : plan.inspect j.succ ≤ plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc) :
    Tendsto (fun X ↦ cellProb (replaceLastStressPlan plan X) θ₀ j.castSucc ^ (β - 1) •
      cellGrad (replaceLastStressPlan plan X) θ₀ j.castSucc) atTop
      (𝓝 (cellProb plan θ₀ j.castSucc ^ (β - 1) • cellGrad plan θ₀ j.castSucc)) := by
  have hlo := (plan.inspect_strictMono Fin.castSucc_lt_succ).le.trans hle
  have hZ {m} (hm : plan.inspect m ≤ plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc) X :
      zVec (replaceLastStressPlan plan X) θ₀ m = zVec plan θ₀ m := by
    ext r; simp only [zVec_apply_eq, replaceLastStressPlan_inspect,
      cumHazard_replaceLastStressPlan_of_le plan hk X θ₀ hm,
      sum_stageExposure_replaceLastStressPlan_of_le plan hk X hm]
  refine Tendsto.congr (fun X ↦ ?_) tendsto_const_nhds
  simp only [cellProb_castSucc, cellGrad_castSucc, cumExpCdf_def, replaceLastStressPlan_inspect,
    cumHazard_replaceLastStressPlan_of_le plan hk X θ₀ hle,
    cumHazard_replaceLastStressPlan_of_le plan hk X θ₀ hlo, hZ hle X, hZ hlo X]
private lemma exists_norm_dpdEstimatingVec_replaceLastStressPlan_le {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 0 < k) (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : 0 < θ₀ 0) (δ : Fin (L + 1) → ℝ)
    (hcdf_gt : ∀ m, plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc < plan.inspect m →
      ∃ c, Tendsto (fun X ↦ cumExpCdf (replaceLastStressPlan plan X) θ₀
        ((replaceLastStressPlan plan X).inspect m)) atTop (𝓝 c))
    (hcell : ∀ m, ∃ v, Tendsto (fun X ↦ cellProb (replaceLastStressPlan plan X) θ₀ m ^ (β - 1) •
      cellGrad (replaceLastStressPlan plan X) θ₀ m) atTop (𝓝 v)) :
    ∃ B ≥ 0, ∀ X ≥ plan.stress ⟨k - 1, by omega⟩,
      ‖dpdEstimatingVec (replaceLastStressPlan plan X) β δ θ₀‖ ≤ B :=
  exists_norm_dpdEstimatingVec_le_of_tendsto_cells (replaceLastStressPlan plan) β θ₀ δ
    (plan.stress ⟨k - 1, by omega⟩) ((continuous_parametric_plan (replaceLastStressPlan plan) hk
      (fun i ↦ by
        by_cases hi : i.val + 1 = k
        · exact (continuous_const.max continuous_id).congr fun X ↦
            (replaceLastStressPlan_stress_of_eq plan X hi).symm
        · exact continuous_const.congr fun X ↦ (replaceLastStressPlan_stress_of_ne plan X hi).symm)
      (fun _ ↦ continuous_const) (fun _ ↦ continuous_const) β hθ₀).2.1 δ)
    (fun m ↦ (le_or_gt (plan.inspect m) (plan.stressChange (⟨k - 1, by omega⟩ :
        Fin k).castSucc)).elim (fun hle ↦ ⟨cumExpCdf plan θ₀ (plan.inspect m), Tendsto.congr
      (fun X ↦ by simp [cumExpCdf_def, cumHazard_replaceLastStressPlan_of_le plan hk X θ₀ hle])
      tendsto_const_nhds⟩) (hcdf_gt m)) hcell
private lemma tendsto_exp_neg_const_mul_rate_stageWeight {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : 0 < θ₀ 0) (hθ₁ : 0 < θ₀ 1) (x₀ : ℝ) {c : ℝ} (hc : 0 < c) (a b : ℝ) (r : Fin 2) :
    Tendsto (fun X ↦ Real.exp (-(c * rate θ₀ (max x₀ X))) *
      (a + b * stageWeight θ₀ r (max x₀ X))) atTop (𝓝 0) := by
  let xX := fun X : ℝ ↦ max x₀ X; let E := fun X : ℝ ↦ Real.exp (θ₀ 1 * xX X)
  have hE := Real.tendsto_exp_atTop.comp ((tendsto_max_atTop x₀).const_mul_atTop hθ₁)
  have hc0 := mul_pos hc hθ₀; fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have h0 := ((tendsto_pow_mul_exp_neg_const_mul hE hc0 0).const_mul a).add
      ((tendsto_pow_mul_exp_neg_const_mul hE hc0 1).const_mul b)
    simp only [mul_zero, add_zero] at h0; refine Tendsto.congr (fun X ↦ ?_) h0
    simp only [Function.comp_apply, rate_def, stageWeight, ite_eq_left, pow_zero, pow_one, one_mul]
    rw [show -(c * (θ₀ 0 * E X)) = -(c * θ₀ 0 * E X) by ring]; ring
  · have hlim := ((tendsto_pow_mul_exp_neg_const_mul hE hc0 0).const_mul |a|).add
      ((tendsto_pow_mul_exp_neg_const_mul hE hc0 2).const_mul (|b| * θ₀ 0 / θ₀ 1))
    simp only [mul_zero, add_zero] at hlim; refine squeeze_zero_norm' ?_ hlim
    filter_upwards [(tendsto_max_atTop x₀).eventually (eventually_ge_atTop 0)] with X hX₀
    have hexp := Real.exp_pos (-((c * θ₀ 0) * E X))
    have hx_le : xX X ≤ E X / θ₀ 1 := (le_div_iff₀ hθ₁).mpr
      (by rw [mul_comm]; exact le_trans (by linarith) (Real.add_one_le_exp _))
    have hw : |b * stageWeight θ₀ 1 (xX X)| ≤ |b| * θ₀ 0 / θ₀ 1 * E X ^ 2 := by
      simp only [stageWeight, one_ne_zero, ↓reduceIte, rate_def, abs_mul, abs_of_pos hθ₀,
        abs_of_pos (Real.exp_pos _)]; rw [abs_of_nonneg hX₀]
      calc |b| * (θ₀ 0 * E X * xX X) ≤ |b| * (θ₀ 0 * E X * (E X / θ₀ 1)) := by gcongr
        _ = |b| * θ₀ 0 / θ₀ 1 * E X ^ 2 := by ring
    have htri := (abs_add_le a (b * stageWeight θ₀ 1 (xX X))).trans (add_le_add_right hw _)
    dsimp only [Real.norm_eq_abs, xX] at htri ⊢
    rw [rate_def, show -(c * (θ₀ 0 * E X)) = -((c * θ₀ 0) * E X) by ring, abs_mul,
      abs_of_pos hexp]; refine (mul_le_mul_of_nonneg_left htri hexp.le).trans_eq ?_
    dsimp only [Function.comp_apply, pow_zero, one_mul, E, xX]; ring
private lemma tendsto_exp_neg_const_mul_rate {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : 0 < θ₀ 0) (hθ₁ : 0 < θ₀ 1) (x₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun X ↦ Real.exp (-(c * rate θ₀ (max x₀ X)))) atTop (𝓝 0) := by
  simpa using tendsto_exp_neg_const_mul_rate_stageWeight hθ₀ hθ₁ x₀ hc 1 0 0
private lemma tendsto_stageWeight_pos_atTop {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    (hθ₁ : 0 < θ₀ 1) (x₀ : ℝ) (r : Fin 2) :
    Tendsto (fun X ↦ stageWeight θ₀ r (max x₀ X)) atTop atTop := by
  fin_cases r
  · exact Real.tendsto_exp_atTop.comp ((tendsto_max_atTop x₀).const_mul_atTop hθ₁)
  · exact ((tendsto_rate_atTop_atTop hθ₀ hθ₁).comp (tendsto_max_atTop x₀)).atTop_mul_atTop₀
      (tendsto_max_atTop x₀)
private lemma tendsto_cumHazard_replaceLastStressPlan_neg_theta1 {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 0 < k) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₁ : θ₀ 1 < 0)
    {t : ℝ} (ht : plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc ≤ t) :
    Tendsto (fun X ↦ cumHazard (replaceLastStressPlan plan X) θ₀ t) atTop
      (𝓝 (cumHazard plan θ₀ (plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc))) := by
  let iL : Fin k := ⟨k - 1, by omega⟩; let τ := plan.stressChange iL.castSucc
  refine Tendsto.congr (fun X ↦ by
      rw [cumHazard_replaceLastStressPlan_of_ge plan hk X θ₀ ht, rate_def]; ring)
    (add_zero (cumHazard plan θ₀ τ) ▸ (tendsto_const_nhds (x := cumHazard plan θ₀ τ)).add
      (mul_zero ((t - τ) * θ₀ 0) ▸ (tendsto_exp_neg_mul_atTop hθ₁ (plan.stress iL)).const_mul
        ((t - τ) * θ₀ 0)))
/-- For $\theta_0 > 0$, $\theta_1 > 0$, and $\beta = 0$ (MLE), on any non-initial stage-$k$
failure interval ($\tau_{k-1} < t_{j-1}$), both coordinates $r = 0, 1$ diverge to $-\infty$. -/
theorem tendsto_stageLast_failureCell_zero_pos_theta1_atBot {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (hθ₁ : 0 < θ₀ 1) {j : Fin L}
    (hj : plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc < plan.inspect j.castSucc)
    (r : Fin 2) : Tendsto (fun X ↦ cellGrad (replaceLastStressPlan plan X) θ₀ j.castSucc r *
      cellProb (replaceLastStressPlan plan X) θ₀ j.castSucc ^ ((0 : ℝ) - 1)) atTop atBot := by
  let iL : Fin k := ⟨k - 1, by omega⟩; let τ := plan.stressChange iL.castSucc
  let t₁ := plan.inspect j.castSucc; let t₂ := plan.inspect j.succ
  let A := ∑ i : Fin k, stageExposure plan i τ * stageWeight θ₀ r (plan.stress i)
  have hδt : 0 < t₂ - t₁ := plan.inspectDuration_pos j
  refine Tendsto.congr (fun X ↦ ?_) (tendsto_neg_atTop_atBot.comp (tendsto_pos_mul_atTop zero_lt_one
    (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_exp_neg_const_mul_rate hθ₀ hθ₁ (plan.stress iL) hδt)).inv₀ (by norm_num))
    (by simpa only [sub_eq_add_neg, add_comm] using ((tendsto_exp_neg_const_mul_rate_stageWeight
      hθ₀ hθ₁ (plan.stress iL) hδt A (t₂ - τ) r).neg.add_atTop ((tendsto_const_nhds
        (x := A)).add_atTop ((tendsto_stageWeight_pos_atTop hθ₀ hθ₁
          (plan.stress iL) r).const_mul_atTop (sub_pos.mpr hj)))))))
  rw [cellGrad_replaceLastStressPlan_of_ge plan hk X θ₀ hj.le r,
    cellProb_replaceLastStressPlan_of_ge plan hk X θ₀ hj.le, zero_sub, Real.rpow_neg_one]
  have hd : 1 - Real.exp (-((t₂ - t₁) * rate θ₀ (max (plan.stress iL) X))) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hδt (rate_pos hθ₀ _))))).ne'
  dsimp only [Function.comp_apply, t₁, t₂, τ, A, iL] at hd ⊢
  field_simp [(Real.exp_pos _).ne', hd]
  rw [show rate θ₀ (max (plan.stress ⟨k - 1, by omega⟩) X) *
      (-plan.inspect j.castSucc + plan.inspect j.succ) =
      (plan.inspect j.succ - plan.inspect j.castSucc) *
        rate θ₀ (max (plan.stress ⟨k - 1, by omega⟩) X) by ring]
  ring
/-- For $\theta_0 > 0$, $\theta_1 > 0$, and $\beta = 0$, on `Fin.last L`, both coordinates
$r = 0, 1$ of $\pi_{L+1}(X)^{-1} \boldsymbol{w}_{L+1}(X)$ diverge to $-\infty$. -/
theorem tendsto_survivalCell_zero_pos_theta1_atBot {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (hθ₁ : 0 < θ₀ 1) (r : Fin 2) :
    Tendsto (fun X ↦ cellGrad (replaceLastStressPlan plan X) θ₀ (Fin.last L) r *
      cellProb (replaceLastStressPlan plan X) θ₀ (Fin.last L) ^ ((0 : ℝ) - 1)) atTop atBot := by
  let iL : Fin k := ⟨k - 1, by omega⟩
  let A := ∑ i : Fin k, stageExposure plan i (plan.stressChange iL.castSucc) *
    stageWeight θ₀ r (plan.stress i)
  have hΔ : 0 < plan.inspect (Fin.last L) - plan.stressChange iL.castSucc := by
    rw [plan.inspect_last, show Fin.last k = iL.succ from Fin.ext (Nat.sub_add_cancel hk).symm]
    exact plan.stageDuration_pos _
  refine Tendsto.congr (fun X ↦ ?_) (tendsto_neg_atTop_atBot.comp ((tendsto_const_nhds
    (x := A)).add_atTop ((tendsto_stageWeight_pos_atTop hθ₀ hθ₁ (plan.stress iL) r).const_mul_atTop
      hΔ)))
  simp only [Function.comp_apply, A, iL, cellGrad_last, PiLp.neg_apply, cellProb_last,
    replaceLastStressPlan_inspect, cumExpCdf_def, sub_sub_cancel, zero_sub, Real.rpow_neg_one]
  rw [zVec_replaceLastStressPlan_of_ge plan hk X θ₀ (sub_pos.mp hΔ).le r,
    cumHazard_replaceLastStressPlan_of_ge plan hk X θ₀ (sub_pos.mp hΔ).le]
  field_simp [(Real.exp_pos _).ne']
/-- On an initial stage-$k$ failure interval ($t_{j-1} = \tau_{k-1} < t_j$) with $\theta_0,
\theta_1 > 0$, $\pi_j(X)^{\beta - 1} \boldsymbol{w}_j(X) \to
-(\exp(-H_T(\tau_{k-1})))^{\beta - 1} \boldsymbol{z}_{j-1}$. -/
theorem tendsto_initialStageLast_failureCell_pos_theta1 {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (hθ₁ : 0 < θ₀ 1)
    {j : Fin L}
    (hj : plan.inspect j.castSucc = plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc) :
    let τ := plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc
    Tendsto (fun X ↦ cellProb (replaceLastStressPlan plan X) θ₀ j.castSucc ^ (β - 1) •
      cellGrad (replaceLastStressPlan plan X) θ₀ j.castSucc) atTop
      (𝓝 (-(Real.exp (-cumHazard plan θ₀ τ) ^ (β - 1)) • zVec plan θ₀ j.castSucc)) := by
  intro τ; let iL : Fin k := ⟨k - 1, by omega⟩
  have ht₂ : τ < plan.inspect j.succ := by
    dsimp only [τ]; rw [← hj]; exact plan.inspect_strictMono Fin.castSucc_lt_succ
  have hΔ₂ : 0 < plan.inspect j.succ - τ := sub_pos.mpr ht₂
  have hp : Tendsto (fun X ↦ cellProb (replaceLastStressPlan plan X) θ₀ j.castSucc) atTop
      (𝓝 (Real.exp (-cumHazard plan θ₀ τ))) := by
    refine Tendsto.congr (fun X ↦ ?_) ((sub_zero (Real.exp (-cumHazard plan θ₀ τ))) ▸
      tendsto_const_nhds.sub ((mul_zero (Real.exp (-cumHazard plan θ₀ τ))) ▸
        (tendsto_exp_neg_const_mul_rate hθ₀ hθ₁ (plan.stress iL) hΔ₂).const_mul _))
    simp only [cellProb_castSucc, replaceLastStressPlan_inspect, cumExpCdf_def,
      cumHazard_replaceLastStressPlan_of_ge plan hk X θ₀ ht₂.le, hj,
      cumHazard_replaceLastStressPlan_of_le plan hk X θ₀ (le_refl _), neg_add, Real.exp_add]
    dsimp only [τ, iL]; ring
  have hg : Tendsto (fun X ↦ cellGrad (replaceLastStressPlan plan X) θ₀ j.castSucc) atTop
      (𝓝 (-zVec plan θ₀ j.castSucc)) := by
    have hz₀ (X) : zVec (replaceLastStressPlan plan X) θ₀ j.castSucc = zVec plan θ₀ j.castSucc := by
      ext r; simp only [zVec_apply_eq, replaceLastStressPlan_inspect]
      rw [hj, cumHazard_replaceLastStressPlan_of_le plan hk X θ₀ (le_refl τ),
        sum_stageExposure_replaceLastStressPlan_of_le plan hk X (le_refl τ)]
    have hzs : Tendsto (fun X ↦ zVec (replaceLastStressPlan plan X) θ₀ j.succ) atTop (𝓝 0) :=
      tendsto_euclidean2_iff.mpr fun r ↦ Tendsto.congr (fun X ↦ by
          rw [zVec_replaceLastStressPlan_of_ge plan hk X θ₀ ht₂.le r, neg_add, Real.exp_add,
            mul_assoc])
        ((mul_zero (Real.exp (-cumHazard plan θ₀ τ))) ▸ (tendsto_exp_neg_const_mul_rate_stageWeight
          hθ₀ hθ₁ (plan.stress iL) hΔ₂ _ (plan.inspect j.succ - τ) r).const_mul _)
    simpa only [cellGrad_castSucc, hz₀, zero_sub] using hzs.sub tendsto_const_nhds
  simpa only [smul_neg, neg_smul] using tendsto_cell_rpow_smul β (Real.exp_pos _) hp hg
/-- For $\theta_0 > 0$, $\theta_1 > 0$, and $\beta > 0$, every cell $m$ of
$\pi_m(X)^{\beta - 1} \boldsymbol{w}_m(X)$ on `replaceLastStressPlan plan X` converges finitely. -/
theorem exists_tendsto_cell_pos_beta_pos_theta1 {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {β : ℝ} (hβ : 0 < β) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (hθ₁ : 0 < θ₀ 1)
    (m : Fin (L + 1)) : ∃ v : EuclideanSpace ℝ (Fin 2), Tendsto (fun X ↦
      cellProb (replaceLastStressPlan plan X) θ₀ m ^ (β - 1) •
        cellGrad (replaceLastStressPlan plan X) θ₀ m) atTop (𝓝 v) := by
  let iL : Fin k := ⟨k - 1, by omega⟩; let τ := plan.stressChange iL.castSucc
  let H₀ := cumHazard plan θ₀ τ; let xX := fun X : ℝ ↦ max (plan.stress iL) X
  let A := fun r : Fin 2 ↦ ∑ i : Fin k, stageExposure plan i τ * stageWeight θ₀ r (plan.stress i)
  refine Fin.lastCases ⟨0, tendsto_euclidean2_iff.mpr fun r ↦ ?_⟩ (fun j ↦ ?_) m
  · have hΔ : 0 < plan.inspect (Fin.last L) - τ := by
      rw [plan.inspect_last, show Fin.last k = iL.succ from Fin.ext (Nat.sub_add_cancel hk).symm]
      exact plan.stageDuration_pos _
    refine Tendsto.congr (fun X ↦ ?_) (by simpa using
      ((tendsto_exp_neg_const_mul_rate_stageWeight hθ₀ hθ₁ (plan.stress iL) (mul_pos hβ hΔ)
        (A r) (plan.inspect (Fin.last L) - τ) r).const_mul (Real.exp (-(β * H₀)))).neg)
    simp only [PiLp.smul_apply, smul_eq_mul, cellGrad_last, PiLp.neg_apply, cellProb_last,
      replaceLastStressPlan_inspect, cumExpCdf_def, sub_sub_cancel]
    rw [zVec_replaceLastStressPlan_of_ge plan hk X θ₀ (sub_pos.mp hΔ).le r,
      cumHazard_replaceLastStressPlan_of_ge plan hk X θ₀ (sub_pos.mp hΔ).le, ← Real.exp_mul,
      mul_neg, ← mul_assoc, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
    dsimp only [τ, H₀, A, iL]; exact congrArg Neg.neg (congrArg₂ (· * ·) (by congr 1; ring) rfl)
  · rcases inspect_le_or_ge_lastStressChange plan hk j with hle | hge
    · exact ⟨_, cell_replaceLastStressPlan_of_le plan hk β θ₀ hle⟩
    · rcases eq_or_lt_of_le hge with heq | hgt
      · exact ⟨_, tendsto_initialStageLast_failureCell_pos_theta1 plan hk β hθ₀ hθ₁ heq.symm⟩
      · refine ⟨0, tendsto_euclidean2_iff.mpr fun r ↦ ?_⟩
        let t₁ := plan.inspect j.castSucc; let t₂ := plan.inspect j.succ
        have hΔ₁ : 0 < t₁ - τ := sub_pos.mpr hgt
        have hδt : 0 < t₂ - t₁ := plan.inspectDuration_pos j
        have hd_lim : Tendsto (fun X ↦ (1 - Real.exp (-((t₂ - t₁) * rate θ₀ (xX X)))) ^ (β - 1))
            atTop (𝓝 1) := by
          have h1 : Tendsto (fun X ↦ 1 - Real.exp (-((t₂ - t₁) * rate θ₀ (xX X)))) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
              (tendsto_exp_neg_const_mul_rate hθ₀ hθ₁ (plan.stress iL) hδt)
          simpa [Function.comp_def] using
            (Real.continuousAt_rpow_const 1 (β - 1) (Or.inl one_ne_zero)).tendsto.comp h1
        have hz2 := (tendsto_exp_neg_const_mul_rate_stageWeight hθ₀ hθ₁ (plan.stress iL)
          (add_pos (mul_pos hβ hΔ₁) hδt) (A r) (t₂ - τ) r).const_mul (Real.exp (-(β * H₀)))
        have hz1 := (tendsto_exp_neg_const_mul_rate_stageWeight hθ₀ hθ₁ (plan.stress iL)
          (mul_pos hβ hΔ₁) (A r) (t₁ - τ) r).const_mul (Real.exp (-(β * H₀)))
        refine Tendsto.congr (fun X ↦ ?_) (by simpa using hd_lim.mul (hz2.sub hz1))
        have hd_pos : 0 < 1 - Real.exp (-((t₂ - t₁) * rate θ₀ (xX X))) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hδt (rate_pos hθ₀ _))))
        simp only [PiLp.smul_apply, smul_eq_mul]
        rw [cellProb_replaceLastStressPlan_of_ge plan hk X θ₀ hgt.le,
          cellGrad_replaceLastStressPlan_of_ge plan hk X θ₀ hgt.le r,
          Real.mul_rpow (Real.exp_pos _).le hd_pos.le, ← Real.exp_mul]
        have he (c w : ℝ) : Real.exp (-(β * H₀)) * (Real.exp (-((β * (t₁ - τ) + c) *
              rate θ₀ (xX X))) * w) = Real.exp (-(H₀ + (t₁ - τ) * rate θ₀ (xX X)) * (β - 1)) *
            (Real.exp (-(H₀ + (t₁ - τ) * rate θ₀ (xX X))) *
              (Real.exp (-(c * rate θ₀ (xX X))) * w)) := by
          rw [← mul_assoc, ← Real.exp_add, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
        have h1 := he 0 (A r + (t₁ - τ) * stageWeight θ₀ r (xX X))
        simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, add_zero] at h1
        rw [he (t₂ - t₁) (A r + (t₂ - τ) * stageWeight θ₀ r (xX X)), h1, ← mul_sub, ← mul_assoc]
        dsimp only [xX, A, H₀, τ, t₁, t₂, iL]; ring
/-- For $\theta_0 > 0$, $\theta_1 > 0$, and $\beta > 0$,
`‖dpdEstimatingVec (replaceLastStressPlan plan X) β δ θ₀‖` stays bounded for $X \ge x_k$. -/
theorem exists_norm_dpdEstimatingVec_pos_beta_pos_theta1_le {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) {β : ℝ} (hβ : 0 < β) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    (hθ₁ : 0 < θ₀ 1) (δ : Fin (L + 1) → ℝ) :
    let iLast : Fin k := ⟨k - 1, by omega⟩
    ∃ B ≥ 0, ∀ X ≥ plan.stress iLast,
      ‖dpdEstimatingVec (replaceLastStressPlan plan X) β δ θ₀‖ ≤ B := by
  let iL : Fin k := ⟨k - 1, by omega⟩; let τ := plan.stressChange iL.castSucc
  refine exists_norm_dpdEstimatingVec_replaceLastStressPlan_le plan hk β hθ₀ δ (fun _ hgt ↦
    ⟨1, Tendsto.congr (fun X ↦ by
        simp only [replaceLastStressPlan_inspect, cumExpCdf_def,
          cumHazard_replaceLastStressPlan_of_ge plan hk X θ₀ hgt.le, neg_add, Real.exp_add]
        dsimp only [τ, iL])
      (sub_zero (1 : ℝ) ▸ (tendsto_const_nhds (x := (1 : ℝ))).sub ((mul_zero (Real.exp
        (-cumHazard plan θ₀ τ))) ▸ (tendsto_exp_neg_const_mul_rate hθ₀ hθ₁ (plan.stress iL)
          (sub_pos.mpr hgt)).const_mul (Real.exp (-cumHazard plan θ₀ τ))))⟩)
    (exists_tendsto_cell_pos_beta_pos_theta1 plan hk hβ hθ₀ hθ₁)
private lemma stageLast_neg_theta1_quotients {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₁ : θ₀ 1 < 0) {j : Fin L}
    (hj : plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc ≤ plan.inspect j.castSucc) :
    let iLast : Fin k := ⟨k - 1, by omega⟩; let τ := plan.stressChange iLast.castSucc
    let H₀ := cumHazard plan θ₀ τ; let δt := plan.inspect j.succ - plan.inspect j.castSucc
    let xX := fun X : ℝ ↦ max (plan.stress iLast) X; let E := fun X : ℝ ↦ Real.exp (θ₀ 1 * xX X)
    let A₁ := ∑ i : Fin k, stageExposure plan i τ * stageWeight θ₀ 1 (plan.stress i)
    Tendsto (fun X ↦ cellProb (replaceLastStressPlan plan X) θ₀ j.castSucc / E X)
      atTop (𝓝 (Real.exp (-H₀) * (δt * θ₀ 0))) ∧
    Tendsto (fun X ↦ cellGrad (replaceLastStressPlan plan X) θ₀ j.castSucc 0 / E X)
      atTop (𝓝 (Real.exp (-H₀) * (δt * (1 - H₀)))) ∧
    ∃ g₁ g₂ : ℝ → ℝ,
      (∀ X, cellGrad (replaceLastStressPlan plan X) θ₀ j.castSucc 1 / E X = g₁ X + g₂ X * xX X) ∧
      Tendsto g₁ atTop (𝓝 (Real.exp (-H₀) * A₁ * (-δt * θ₀ 0))) ∧
      Tendsto g₂ atTop (𝓝 (Real.exp (-H₀) * θ₀ 0 * δt)) := by
  intro iL τ H₀ δt xX E A₁; let t₁ := plan.inspect j.castSucc; let t₂ := plan.inspect j.succ
  have ht₂ : τ ≤ t₂ := hj.trans (plan.inspect_strictMono Fin.castSucc_lt_succ).le
  have hE0 : Tendsto E atTop (𝓝 0) := tendsto_exp_neg_mul_atTop hθ₁ (plan.stress iL)
  have hEn : Tendsto E atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hE0, Eventually.of_forall fun _ ↦ (Real.exp_pos _).ne'⟩
  have hel (c : ℝ) : Tendsto (fun X ↦ Real.exp (c * E X)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_exp.tendsto 0).comp ((mul_zero c) ▸ hE0.const_mul c)
  have hsl := (tendsto_exp_sub_exp_div (-(t₂ - τ) * θ₀ 0) (-(t₁ - τ) * θ₀ 0)).comp hEn
  have hH (X t : ℝ) (ht : τ ≤ t) : Real.exp (-cumHazard (replaceLastStressPlan plan X) θ₀ t) =
      Real.exp (-H₀) * Real.exp ((-(t - τ) * θ₀ 0) * E X) := by
    rw [cumHazard_replaceLastStressPlan_of_ge plan hk X θ₀ ht, rate_def, ← Real.exp_add]
    congr 1; dsimp [H₀, τ, E, xX, iL]; ring
  have hz (X : ℝ) {m : Fin (L + 1)} (hm : τ ≤ plan.inspect m) (r : Fin 2) :
      zVec (replaceLastStressPlan plan X) θ₀ m r = Real.exp (-H₀) *
        Real.exp ((-(plan.inspect m - τ) * θ₀ 0) * E X) * ((∑ i : Fin k, stageExposure plan i τ *
          stageWeight θ₀ r (plan.stress i)) + (plan.inspect m - τ) * stageWeight θ₀ r (xX X)) := by
    rw [zVec_replaceLastStressPlan_of_ge plan hk X θ₀ hm r,
      ← cumHazard_replaceLastStressPlan_of_ge plan hk X θ₀ hm, hH X _ hm]
  refine ⟨?_, ?_, ?_⟩
  · have h12 := ((tendsto_exp_sub_exp_div (-(t₁ - τ) * θ₀ 0) (-(t₂ - τ) * θ₀ 0)).comp hEn).const_mul
      (Real.exp (-H₀))
    rw [show -(t₁ - τ) * θ₀ 0 - -(t₂ - τ) * θ₀ 0 = δt * θ₀ 0 by dsimp [δt, t₁, t₂]; ring] at h12
    refine Tendsto.congr (fun X ↦ ?_) h12
    simp only [Function.comp_apply, cellProb_castSucc, replaceLastStressPlan_inspect,
      cumExpCdf_def]
    rw [hH X _ hj, hH X _ ht₂]; dsimp only [t₁, t₂, E]; ring
  · let A₀ := ∑ i : Fin k, stageExposure plan i τ * stageWeight θ₀ 0 (plan.stress i)
    have hA₀ : θ₀ 0 * A₀ = H₀ := by
      simp only [H₀, cumHazard_def, stageRate_def, A₀, stageWeight, ite_eq_left, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcomb := ((hsl.const_mul A₀).add (((hel (-(t₂ - τ) * θ₀ 0)).const_mul (t₂ - τ)).sub
      ((hel (-(t₁ - τ) * θ₀ 0)).const_mul (t₁ - τ)))).const_mul (Real.exp (-H₀))
    rw [show Real.exp (-H₀) * (A₀ * (-(t₂ - τ) * θ₀ 0 - -(t₁ - τ) * θ₀ 0) +
      ((t₂ - τ) * 1 - (t₁ - τ) * 1)) = Real.exp (-H₀) * (δt * (1 - H₀)) by
        rw [← hA₀]; dsimp [δt, t₁, t₂]; ring] at hcomb
    refine Tendsto.congr (fun X ↦ ?_) hcomb
    simp only [Function.comp_apply, cellGrad_castSucc, PiLp.sub_apply, hz X ht₂ 0, hz X hj 0]
    dsimp only [t₁, t₂, τ, H₀, E, xX, A₀, iL]; simp only [stageWeight, ite_eq_left]
    field_simp [(Real.exp_pos _).ne']; ring
  · refine ⟨fun X ↦ Real.exp (-H₀) * A₁ *
        ((Real.exp ((-(t₂ - τ) * θ₀ 0) * E X) - Real.exp ((-(t₁ - τ) * θ₀ 0) * E X)) / E X),
      fun X ↦ Real.exp (-H₀) * θ₀ 0 * ((t₂ - τ) * Real.exp ((-(t₂ - τ) * θ₀ 0) * E X) -
        (t₁ - τ) * Real.exp ((-(t₁ - τ) * θ₀ 0) * E X)), fun X ↦ ?_, by
        have hg1 := hsl.const_mul (Real.exp (-H₀) * A₁)
        rwa [show -(t₂ - τ) * θ₀ 0 - -(t₁ - τ) * θ₀ 0 = -δt * θ₀ 0 by
          dsimp [δt, t₁, t₂]; ring] at hg1, by
        have hg2 := (((hel (-(t₂ - τ) * θ₀ 0)).const_mul (t₂ - τ)).sub
          ((hel (-(t₁ - τ) * θ₀ 0)).const_mul (t₁ - τ))).const_mul (Real.exp (-H₀) * θ₀ 0)
        rwa [show (t₂ - τ) * 1 - (t₁ - τ) * 1 = δt by dsimp [δt, t₁, t₂]; ring] at hg2⟩
    simp only [cellGrad_castSucc, PiLp.sub_apply, hz X ht₂ 1, hz X hj 1]
    dsimp only [t₁, t₂, τ, H₀, E, xX, A₁, iL]; simp only [stageWeight, one_ne_zero, ↓reduceIte,
      rate_def]; field_simp [(Real.exp_pos _).ne']; ring
/-- For $\theta_0 > 0$, $\theta_1 < 0$, and $\beta = 0$, on any stage-$k$ failure interval
($\tau_{k-1} \le t_{j-1}$), $r = 0$ converges to $(1 - H_T(\tau_{k-1})) / \theta_{0,0}$. -/
theorem tendsto_stageLast_failureCell_coord0_zero_neg_theta1 {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (hθ₁ : θ₀ 1 < 0) {j : Fin L}
    (hj : plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc ≤ plan.inspect j.castSucc) :
    let τ := plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc
    Tendsto (fun X ↦ cellGrad (replaceLastStressPlan plan X) θ₀ j.castSucc 0 *
      cellProb (replaceLastStressPlan plan X) θ₀ j.castSucc ^ ((0 : ℝ) - 1))
      atTop (𝓝 ((1 - cumHazard plan θ₀ τ) / θ₀ 0)) := by
  intro τ; obtain ⟨hp, hg0, _⟩ := stageLast_neg_theta1_quotients plan hk hθ₁ hj
  have hdiv := hg0.div hp
    (mul_ne_zero (Real.exp_pos _).ne' (mul_pos (plan.inspectDuration_pos j) hθ₀).ne')
  rw [show (Real.exp (-cumHazard plan θ₀ τ) *
      ((plan.inspect j.succ - plan.inspect j.castSucc) * (1 - cumHazard plan θ₀ τ))) /
    (Real.exp (-cumHazard plan θ₀ τ) * ((plan.inspect j.succ - plan.inspect j.castSucc) * θ₀ 0)) =
    (1 - cumHazard plan θ₀ τ) / θ₀ 0 by
      field_simp [(Real.exp_pos _).ne', (plan.inspectDuration_pos j).ne', hθ₀.ne']] at hdiv
  refine Tendsto.congr (fun X ↦ ?_) hdiv
  dsimp only [Pi.div_apply]; rw [zero_sub, Real.rpow_neg_one]
  field_simp [(Real.exp_pos _).ne', (cellProb_pos (replaceLastStressPlan plan X) hk hθ₀ _).ne']
/-- For $\theta_0 > 0$, $\theta_1 < 0$, and $\beta > 0$, on any stage-$k$ failure interval
($\tau_{k-1} \le t_{j-1}$), the $r = 0$ coordinate converges to $0$. -/
theorem tendsto_stageLast_failureCell_coord0_pos_neg_theta1 {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) {β : ℝ} (hβ : 0 < β) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    (hθ₁ : θ₀ 1 < 0) {j : Fin L}
    (hj : plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc ≤ plan.inspect j.castSucc) :
    Tendsto (fun X ↦ cellGrad (replaceLastStressPlan plan X) θ₀ j.castSucc 0 *
      cellProb (replaceLastStressPlan plan X) θ₀ j.castSucc ^ (β - 1)) atTop (𝓝 0) := by
  obtain ⟨hp, _, _⟩ := stageLast_neg_theta1_quotients plan hk hθ₁ hj
  let τ := plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc
  have hp0 : Tendsto (fun X ↦ cellProb (replaceLastStressPlan plan X) θ₀ j.castSucc) atTop (𝓝 0) :=
    Tendsto.congr (fun X ↦ div_mul_cancel₀ _ (Real.exp_pos _).ne')
      (mul_zero (Real.exp (-cumHazard plan θ₀ τ) *
          ((plan.inspect j.succ - plan.inspect j.castSucc) * θ₀ 0)) ▸
        hp.mul (tendsto_exp_neg_mul_atTop hθ₁ (plan.stress ⟨k - 1, by omega⟩)))
  refine Tendsto.congr (fun X ↦ by
      dsimp only; rw [mul_assoc, ← Real.rpow_add (cellProb_pos _ hk hθ₀ _)]; congr 2; ring)
    (mul_zero ((1 - cumHazard plan θ₀ τ) / θ₀ 0) ▸
      (tendsto_stageLast_failureCell_coord0_zero_neg_theta1 plan hk hθ₀ hθ₁ hj).mul (by
        simpa [Real.zero_rpow hβ.ne', Function.comp_def] using
          (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto.comp hp0))
/-- For $\theta_0 > 0$, $\theta_1 < 0$, and **all** $\beta \ge 0$, on any stage-$k$ failure
interval ($\tau_{k-1} \le t_{j-1}$), the $r = 0$ coordinate converges finitely as $X \to \infty$. -/
theorem tendsto_stageLast_failureCell_coord0_nonneg_neg_theta1 {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 0 < k) {β : ℝ} (hβ : 0 ≤ β)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (hθ₁ : θ₀ 1 < 0) {j : Fin L}
    (hj : plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc ≤ plan.inspect j.castSucc) :
    let τ := plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc
    Tendsto (fun X ↦ cellGrad (replaceLastStressPlan plan X) θ₀ j.castSucc 0 *
      cellProb (replaceLastStressPlan plan X) θ₀ j.castSucc ^ (β - 1))
      atTop (𝓝 (if β = 0 then (1 - cumHazard plan θ₀ τ) / θ₀ 0 else 0)) := by
  intro τ; rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simpa only [↓reduceIte] using
      tendsto_stageLast_failureCell_coord0_zero_neg_theta1 plan hk hθ₀ hθ₁ hj
  · simpa only [hβ_pos.ne', ↓reduceIte] using
      tendsto_stageLast_failureCell_coord0_pos_neg_theta1 plan hk hβ_pos hθ₀ hθ₁ hj
/-- For $\theta_0 > 0$, $\theta_1 < 0$, and $\beta = 0$, on any stage-$k$ failure interval
($\tau_{k-1} \le t_{j-1}$), the $r = 1$ coordinate diverges to $+\infty$ as $X \to \infty$. -/
theorem tendsto_stageLast_failureCell_coord1_zero_neg_theta1_atTop {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 0 < k) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    (hθ₁ : θ₀ 1 < 0) {j : Fin L}
    (hj : plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc ≤ plan.inspect j.castSucc) :
    Tendsto (fun X ↦ cellGrad (replaceLastStressPlan plan X) θ₀ j.castSucc 1 *
      cellProb (replaceLastStressPlan plan X) θ₀ j.castSucc ^ ((0 : ℝ) - 1)) atTop atTop := by
  let iL : Fin k := ⟨k - 1, by omega⟩
  obtain ⟨hp, _, g₁, g₂, hg_eq, hg₁, hg₂⟩ := stageLast_neg_theta1_quotients plan hk hθ₁ hj
  have hc : 0 < Real.exp (-cumHazard plan θ₀ (plan.stressChange iL.castSucc)) *
      ((plan.inspect j.succ - plan.inspect j.castSucc) * θ₀ 0) :=
    mul_pos (Real.exp_pos _) (mul_pos (plan.inspectDuration_pos j) hθ₀)
  refine Tendsto.congr (fun X ↦ by
    dsimp only; rw [← hg_eq X, zero_sub, Real.rpow_neg_one]
    field_simp [(Real.exp_pos _).ne', (cellProb_pos (replaceLastStressPlan plan X) hk hθ₀ _).ne'])
    (tendsto_pos_mul_atTop (inv_pos.mpr hc) (hp.inv₀ hc.ne') (hg₁.add_atTop (tendsto_pos_mul_atTop
      (mul_pos (mul_pos (Real.exp_pos _) hθ₀) (plan.inspectDuration_pos j)) hg₂
      (tendsto_max_atTop (plan.stress iL)))))
/-- For $\theta_0 > 0$, $\theta_1 < 0$, and $\beta > 0$, on any stage-$k$ failure interval
($\tau_{k-1} \le t_{j-1}$), the $r = 1$ coordinate converges to $0$ as $X \to \infty$. -/
theorem tendsto_stageLast_failureCell_coord1_pos_neg_theta1_zero {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 0 < k) {β : ℝ} (hβ : 0 < β)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (hθ₁ : θ₀ 1 < 0) {j : Fin L}
    (hj : plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc ≤ plan.inspect j.castSucc) :
    Tendsto (fun X ↦ cellGrad (replaceLastStressPlan plan X) θ₀ j.castSucc 1 *
      cellProb (replaceLastStressPlan plan X) θ₀ j.castSucc ^ (β - 1)) atTop (𝓝 0) := by
  let iL : Fin k := ⟨k - 1, by omega⟩; let xX := fun X : ℝ ↦ max (plan.stress iL) X
  obtain ⟨hp, _, g₁, g₂, hg_eq, hg₁, hg₂⟩ := stageLast_neg_theta1_quotients plan hk hθ₁ hj
  have hc : 0 < Real.exp (-cumHazard plan θ₀ (plan.stressChange iL.castSucc)) *
      ((plan.inspect j.succ - plan.inspect j.castSucc) * θ₀ 0) :=
    mul_pos (Real.exp_pos _) (mul_pos (plan.inspectDuration_pos j) hθ₀)
  have hmx := tendsto_max_atTop (plan.stress iL)
  have hdec : 0 < β * (-θ₀ 1) := mul_pos hβ (neg_pos.mpr hθ₁)
  have hmul := ((Real.continuousAt_rpow_const _ (β - 1) (Or.inl hc.ne')).tendsto.comp hp).mul
    ((hg₁.mul (tendsto_pow_mul_exp_neg_const_mul hmx hdec 0)).add
      (hg₂.mul (tendsto_pow_mul_exp_neg_const_mul hmx hdec 1)))
  simp only [mul_zero, add_zero] at hmul; refine Tendsto.congr (fun X ↦ ?_) hmul
  dsimp only [Function.comp_apply]; have hE := Real.exp_pos (θ₀ 1 * xX X)
  have hpow : Real.exp (θ₀ 1 * xX X) ^ β =
      Real.exp (θ₀ 1 * xX X) * Real.exp (θ₀ 1 * xX X) ^ (β - 1) := by
    rw [mul_comm (Real.exp _) _, ← Real.rpow_add_one hE.ne', sub_add_cancel]
  have hdist : g₁ X * (xX X ^ 0 * Real.exp (-(β * -θ₀ 1 * xX X))) +
      g₂ X * (xX X ^ 1 * Real.exp (-(β * -θ₀ 1 * xX X))) =
      (g₁ X + g₂ X * xX X) * Real.exp (θ₀ 1 * xX X) ^ β := by
    rw [show Real.exp (-(β * -θ₀ 1 * xX X)) = Real.exp (θ₀ 1 * xX X) ^ β by
      rw [← Real.exp_mul]; congr 1; ring]; simp only [pow_zero, pow_one, one_mul]; ring
  dsimp only [xX, iL] at hE hpow hdist ⊢
  rw [hdist, ← hg_eq X, Real.div_rpow (cellProb_pos _ hk hθ₀ _).le hE.le, hpow]
  field_simp [hE.ne', (Real.rpow_pos_of_pos hE (β - 1)).ne']
/-- For $\theta_0 > 0$, $\theta_1 < 0$, and $\beta > 0$, every cell $m$ of
$\pi_m(X)^{\beta - 1} \boldsymbol{w}_m(X)$ on `replaceLastStressPlan plan X` converges finitely. -/
theorem exists_tendsto_cell_pos_beta_neg_theta1 {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {β : ℝ} (hβ : 0 < β) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (hθ₁ : θ₀ 1 < 0)
    (m : Fin (L + 1)) : ∃ v : EuclideanSpace ℝ (Fin 2), Tendsto (fun X ↦
      cellProb (replaceLastStressPlan plan X) θ₀ m ^ (β - 1) •
        cellGrad (replaceLastStressPlan plan X) θ₀ m) atTop (𝓝 v) := by
  let iL : Fin k := ⟨k - 1, by omega⟩; let τ := plan.stressChange iL.castSucc
  let H₀ := cumHazard plan θ₀ τ
  let A := fun r : Fin 2 ↦ ∑ i : Fin k, stageExposure plan i τ * stageWeight θ₀ r (plan.stress i)
  refine Fin.lastCases ?_ (fun j ↦ ?_) m
  · let tL := plan.inspect (Fin.last L)
    have htL : τ ≤ tL := by
      simpa [tL, plan.inspect_last] using plan.stressChange_strictMono.monotone (Fin.le_last _)
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_cumHazard_replaceLastStressPlan_neg_theta1 plan hk hθ₁ htL).neg
    refine ⟨-(Real.exp (-H₀) ^ (β - 1)) •
      WithLp.toLp 2 ![Real.exp (-H₀) * A 0, Real.exp (-H₀) * A 1],
      tendsto_euclidean2_iff.mpr fun r ↦ ?_⟩
    have hw : Tendsto (fun X ↦ stageWeight θ₀ r (max (plan.stress iL) X)) atTop (𝓝 0) := by
      fin_cases r
      · exact tendsto_exp_neg_mul_atTop hθ₁ _
      · exact Tendsto.congr (fun X ↦ by simp [stageWeight, rate_def]; ring)
          (mul_zero (θ₀ 0) ▸ (tendsto_pow_mul_exp_neg_const_mul (tendsto_max_atTop
            (plan.stress iL)) (neg_pos.mpr hθ₁) 1).const_mul (θ₀ 0))
    have hl := ((Real.continuousAt_rpow_const _ (β - 1) (Or.inl (Real.exp_pos _).ne')).tendsto.comp
      hexp).mul (hexp.mul ((tendsto_const_nhds (x := A r)).add (hw.const_mul (tL - τ)))).neg
    rw [show Real.exp (-H₀) ^ (β - 1) * -(Real.exp (-H₀) * (A r + (tL - τ) * 0)) =
      (-(Real.exp (-H₀) ^ (β - 1)) • WithLp.toLp 2 ![Real.exp (-H₀) * A 0,
        Real.exp (-H₀) * A 1]) r by fin_cases r <;> simp] at hl
    refine Tendsto.congr (fun X ↦ ?_) hl
    simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul, cellGrad_last, PiLp.neg_apply,
      cellProb_last, replaceLastStressPlan_inspect, cumExpCdf_def, sub_sub_cancel]
    rw [zVec_replaceLastStressPlan_of_ge plan hk X θ₀ htL r,
      cumHazard_replaceLastStressPlan_of_ge plan hk X θ₀ htL]
  · rcases inspect_le_or_ge_lastStressChange plan hk j with hle | hge
    · exact ⟨_, cell_replaceLastStressPlan_of_le plan hk β θ₀ hle⟩
    · refine ⟨0, tendsto_euclidean2_iff.mpr fun r ↦ ?_⟩
      fin_cases r
      · exact Tendsto.congr (fun _ ↦ by simp [PiLp.smul_apply, smul_eq_mul, mul_comm])
          (tendsto_stageLast_failureCell_coord0_pos_neg_theta1 plan hk hβ hθ₀ hθ₁ hge)
      · exact Tendsto.congr (fun _ ↦ by simp [PiLp.smul_apply, smul_eq_mul, mul_comm])
          (tendsto_stageLast_failureCell_coord1_pos_neg_theta1_zero plan hk hβ hθ₀ hθ₁ hge)
/-- For $\theta_0 > 0$, $\theta_1 < 0$, and $\beta > 0$,
`‖dpdEstimatingVec (replaceLastStressPlan plan X) β δ θ₀‖` stays bounded for $X \ge x_k$. -/
theorem exists_norm_dpdEstimatingVec_pos_beta_neg_theta1_le {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) {β : ℝ} (hβ : 0 < β) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    (hθ₁ : θ₀ 1 < 0) (δ : Fin (L + 1) → ℝ) :
    let iLast : Fin k := ⟨k - 1, by omega⟩
    ∃ B ≥ 0, ∀ X ≥ plan.stress iLast,
      ‖dpdEstimatingVec (replaceLastStressPlan plan X) β δ θ₀‖ ≤ B :=
  exists_norm_dpdEstimatingVec_replaceLastStressPlan_le plan hk β hθ₀ δ (fun _ hgt ↦
    ⟨1 - Real.exp (-cumHazard plan θ₀ (plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc)),
      Tendsto.congr (fun X ↦ by simp [cumExpCdf_def]) (tendsto_const_nhds.sub
        ((Real.continuous_exp.tendsto _).comp (tendsto_cumHazard_replaceLastStressPlan_neg_theta1
          plan hk hθ₁ hgt.le).neg))⟩)
    (exists_tendsto_cell_pos_beta_neg_theta1 plan hk hβ hθ₀ hθ₁)

end

end Papers.arxiv_2204_11560
