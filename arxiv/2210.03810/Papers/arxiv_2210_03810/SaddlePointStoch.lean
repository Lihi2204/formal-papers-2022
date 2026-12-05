module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kuruzov, Mohammad Alkousa, Fedor
   Stonyakin, Alexander Gasnikov, "Gradient-Type Methods For Decentralized Optimization Problems
   With Polyak-{\L}ojasiewicz Condition Over Time-Varying Networks", arXiv:2210.03810 (v1),
   https://arxiv.org/abs/2210.03810. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2210_03810.Consensus
public import Papers.arxiv_2210_03810.Defs
public import Papers.arxiv_2210_03810.MinimizationDet
public import Papers.arxiv_2210_03810.MinimizationStoch
public import Papers.arxiv_2210_03810.Oracles
public import Papers.arxiv_2210_03810.RobustLeastSquares
public import Papers.arxiv_2210_03810.SaddleEnvelope
public import Papers.arxiv_2210_03810.SaddleInnerGuarantee
public import Papers.arxiv_2210_03810.SaddleInnerStoch
public import Papers.arxiv_2210_03810.SaddleNoise
public import Papers.arxiv_2210_03810.SaddlePointDet
public import Papers.arxiv_2210_03810.Witnesses

import PaperLib.Optimization.Minimax.InexactDescent
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Stochastic Decentralized Multi-Step Gradient Descent Ascent (MGDA)

Formalizes the outer expected Polyak–Łojasiewicz descent and displacement second-moment bounds,
the expected inner-gap drift across outer iterations, the repaired uniform outer pre-consensus
second-moment disagreement bound, the consensus-invariance and convergence theorem
(`mgdaIterStoch_invariance_and_rate`), the main stochastic decentralized MGDA complexity theorem
(`theorem_main_theorem_sp_stoch`), the Remarks 4–5 comparisons, and an end-to-end joint
non-vacuity witness on the 3-node rank-deficient Robust Least Squares problem under standard Lean
axioms (`arXiv:2210.03810v1`).

## Main declarations

* **Outer step, inner-gap drift, and pre-consensus bounds**:
  `stoch_outer_pl_step_and_displacement_le`, `integral_inner_gap_drift_le`,
  `norm_stackedGradY_opt_sq_le`, `integral_norm_outer_preStep_sub_consensusProj_sq_le`.
* **Invariance and main stochastic MGDA theorem**: `mgdaIterStoch_invariance_and_rate`,
  `theorem_main_theorem_sp_stoch`.
* **Remarks 4–5 and joint non-vacuity witness**: `stoch_outer_grad_count_eq_det`,
  `stoch_inner_grad_count_eq_det`, `stoch_total_clock_with_polish_eq_det`,
  `detInnerGapBound_le_stochInnerGapBound`, `detInnerGapBound_lt_stochInnerGapBound_of_pos`,
  `witness_main_theorem_sp_stoch`.

## Source correspondence

Read against `main.tex` (`arXiv:2210.03810v1`, §2.5 and §3):
* `\label{theorem:main_theorem_sp_full}`, `\label{quality_sp_full1}`, `\label{quality_sp_full2}`
  (lines 733–767): `mgdaIterStoch_invariance_and_rate`, `theorem_main_theorem_sp_stoch`.
* Remarks 4–5 (lines 769–775): `stoch_outer_grad_count_eq_det`, `stoch_inner_grad_count_eq_det`,
  `stoch_total_clock_with_polish_eq_det`, `detInnerGapBound_le_stochInnerGapBound`,
  `detInnerGapBound_lt_stochInnerGapBound_of_pos`.
* Section 3 (lines 792–802): `witness_main_theorem_sp_stoch`.

## Formalization notes

See `SaddleEnvelope.lean`, `SaddlePointDet.lean`, `SaddleNoise.lean`, and
`README.md#formalization-notes` for verified
source discrepancies and counterexamples (`Erratum 2`, `Erratum 3`, and `Erratum 4`).
-/

public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2210_03810

/-! ### 1. Outer Step, Inner-Gap Drift, and Outer Pre-Consensus Disagreement Bounds -/

section OuterStepAndDrift

private lemma add_sq_le_two_mul_sp (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma norm_add_sq_le_two_mul_sp {F : Type*} [SeminormedAddCommGroup F] (u v : F) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2, sq_nonneg (‖u‖ - ‖v‖)]

private lemma norm_add_three_sq_le_sp {F : Type*} [SeminormedAddCommGroup F] (u v w : F) :
    ‖u + v + w‖ ^ 2 ≤ 3 * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 + 3 * ‖w‖ ^ 2 := by
  have htri : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ :=
    (norm_add_le (u + v) w).trans (by linarith [norm_add_le u v])
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
    sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖u‖ - ‖w‖), sq_nonneg (‖v‖ - ‖w‖)]

private lemma add_three_sq_le_sp (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma le_of_forall_mem_dist_sp {E : Type*} [PseudoMetricSpace E] {s : Set E}
    (hs : s.Nonempty) {a b C : ℝ} (hC : 0 ≤ C) {x : E}
    (h : ∀ y ∈ s, a ≤ b + C * dist x y) : a ≤ b + C * infDist x s := by
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨y, hy, hlt⟩ := (infDist_lt_iff hs).mp (lt_add_of_pos_right _ (div_pos hη hC1))
  have h3 : C * (η / (C + 1)) < η := by
    rw [← mul_div_assoc, div_lt_iff₀ hC1]
    exact (mul_lt_mul_of_pos_right (by linarith) hη).trans_eq (mul_comm _ _)
  linarith [h y hy, (mul_le_mul_of_nonneg_left hlt.le hC).trans_eq (mul_add _ _ _)]

private lemma le_of_forall_mem_dist_sq_sp {E : Type*} [PseudoMetricSpace E] {s : Set E}
    (hs : s.Nonempty) {a b C : ℝ} (hC : 0 ≤ C) {x : E}
    (h : ∀ y ∈ s, a ≤ b + C * dist x y ^ 2) : a ≤ b + C * infDist x s ^ 2 := by
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  set d := infDist x s; have hd_nn : 0 ≤ d := infDist_nonneg
  let δ_eps := min 1 (η / ((C + 1) * (2 * d + 1)))
  have hδ_pos : 0 < δ_eps := lt_min zero_lt_one (div_pos hη (by positivity))
  obtain ⟨y, hy, hdist_lt⟩ := (infDist_lt_iff hs).mp (lt_add_of_pos_right d hδ_pos)
  have hδ_le_one : δ_eps ≤ 1 := min_le_left _ _
  have hsq_lt : dist x y ^ 2 ≤ d ^ 2 + (2 * d + 1) * δ_eps := by
    have h1 := pow_le_pow_left₀ dist_nonneg hdist_lt.le 2; nlinarith [sq_nonneg δ_eps]
  have hC_err : (C * (2 * d + 1)) * δ_eps < η := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right 1 (η / ((C + 1) * (2 * d + 1))))
      (mul_nonneg hC (by positivity : 0 ≤ 2 * d + 1))
    have hd1_ne : (2 * d + 1 : ℝ) ≠ 0 := by positivity
    have hC1_pos : 0 < C + 1 := by positivity
    have hlt_strict : (C * (2 * d + 1)) * (η / ((C + 1) * (2 * d + 1))) < η := by
      rw [show (C * (2 * d + 1)) * (η / ((C + 1) * (2 * d + 1))) = C * η / (C + 1) by field_simp,
        div_lt_iff₀ hC1_pos]
      exact (mul_lt_mul_of_pos_right (by linarith) hη).trans_eq (mul_comm _ _)
    exact hmul.trans_lt hlt_strict
  linarith [h y hy, mul_le_mul_of_nonneg_left hsq_lt hC]

private lemma integral_norm_le_sqrt_of_sq_le_sp {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup F] {Y : Ω → F} {δ' : ℝ}
    (hδ' : 0 < δ') (hY2 : MemLp Y 2 P) (hsq : ∫ ω, ‖Y ω‖ ^ 2 ∂P ≤ δ') :
    ∫ ω, ‖Y ω‖ ∂P ≤ Real.sqrt δ' := by
  set s := Real.sqrt δ'; have hs_pos : 0 < s := Real.sqrt_pos.mpr hδ'
  have hs_sq : s ^ 2 = δ' := Real.sq_sqrt hδ'.le
  have hY2_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := hY2.integrable_norm_pow (by decide)
  have hint : ∫ ω, (2 * s * ‖Y ω‖) ∂P ≤ ∫ ω, (‖Y ω‖ ^ 2 + δ') ∂P :=
    integral_mono ((hY2.norm.integrable one_le_two).const_mul (2 * s))
      (hY2_int.add (integrable_const δ')) fun ω ↦ by
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖Y ω‖ - s), hs_sq]
  rw [integral_const_mul, integral_add hY2_int (integrable_const δ'), integral_const,
    probReal_univ, one_smul] at hint
  exact le_of_mul_le_mul_left (by nlinarith [hs_sq] : 2 * s * ∫ ω, ‖Y ω‖ ∂P ≤ 2 * s * s)
    (by positivity)

private lemma pow_one_sub_mul_sub_le_self_sp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L μ fStar γ : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hL_pos : 0 < L)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g) (hγ₀ : 0 ≤ γ) (hγL : γ ≤ L⁻¹)
    (x₀ : E) (k : ℕ) : (1 - γ * μ) ^ k * (f x₀ - fStar) ≤ f x₀ - fStar := by
  by_cases hne : ∃ y : E, f y ≠ fStar
  · obtain ⟨xStar, hxStar⟩ := optSet_nonempty hL hPL
    have hμL := mu_le_of_hasLipschitzGrad_of_isPolyakLojasiewicz hL hPL hxStar hne
    have h1_nn : 0 ≤ 1 - γ * μ := by
      have hγμ : γ * μ ≤ L⁻¹ * L := mul_le_mul hγL hμL hPL.pos.le (inv_pos.mpr hL_pos).le
      rw [inv_mul_cancel₀ hL_pos.ne'] at hγμ; linarith
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (n := k) h1_nn
      (by linarith [mul_nonneg hγ₀ hPL.pos.le])) (hPL.sub_nonneg x₀)).trans_eq (one_mul _)
  · push Not at hne; simp [hne x₀]

@[instance_reducible]
private noncomputable def avgComapSp {Ω E : Type*} [MeasurableSpace E] (x : Ω → E) :
    MeasurableSpace Ω := MeasurableSpace.comap x inferInstance

section StochOuterStep
variable {n : ℕ} [NeZero n] {Ex Ey Ξx Ω : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
  [MeasurableSpace Ex] [BorelSpace Ex] [SecondCountableTopology Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
  [MeasurableSpace Ey] [BorelSpace Ey] [SecondCountableTopology Ey]
  [MeasurableSpace Ξx] [mΩ : MeasurableSpace Ω] {P : Measure Ω} {Dx : Measure Ξx}
  [IsProbabilityMeasure P]

/-- Single outer stochastic MGDA expected primal PL descent inequality and expected squared
average-iterate displacement bound `𝔼‖x̄_{k+1} - x̄_k‖²`. -/
theorem stoch_outer_pl_step_and_displacement_le
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {μx μy δ σ δ'x δ'y εy ΔySq γx : ℝ}
    {gxTil : NetSpace n Ex → NetSpace n Ey → Ξx → NetSpace n Ex}
    {X XNext : Ω → NetSpace n Ex} {Y : Ω → NetSpace n Ey} {ξ : Ω → Ξx}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    (hOracleX : IsBiasedGradOracle δ σ (Function.uncurry (stackedGradX gx)) Dx
      (Function.uncurry gxTil))
    (hgxTil : StronglyMeasurable (Function.uncurry (Function.uncurry gxTil)))
    (hγx₀ : 0 ≤ γx) (hγxL : γx ≤ (saddleEnvelopeLip Lxx Lxy Lyx μy)⁻¹)
    (hXm : Measurable X) (hYm : Measurable Y) (hX2 : MemLp X 2 P) (hY2 : MemLp Y 2 P)
    (hξm : Measurable ξ) (hξ_law : Measure.map ξ P = Dx)
    (hindep : ProbabilityTheory.IndepFun (fun ω ↦ (X ω, Y ω)) ξ P)
    (hδ'x : 0 ≤ δ'x) (hδ'y : 0 ≤ δ'y) (hεy : 0 ≤ εy) (hΔy : 0 ≤ ΔySq)
    (hconsX : ∫ ω, ‖X ω - consensusProj (X ω)‖ ^ 2 ∂P ≤ δ'x)
    (hconsY : ∫ ω, ‖Y ω - consensusProj (Y ω)‖ ^ 2 ∂P ≤ δ'y)
    (hgapY : ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
        sumSaddle φ (netAvg (X ω)) (netAvg (Y ω))) ∂P ≤ εy + ΔySq / (2 * μy * (n : ℝ)))
    (hstep_avg : ∀ ω, netAvg (XNext ω) =
      netAvg (X ω) - γx • netAvg (gxTil (X ω) (Y ω) (ξ ω))) :
    let f := primalEnvelope (sumSaddle φ)
    let fStar := sInf (Set.range f)
    let Lx := saddleEnvelopeLip Lxx Lxy Lyx μy
    let ΔxSq := stochSaddleDeltaXSq n Lxx Lxy μy δ σ δ'x δ'y εy ΔySq
    ∫ ω, (f (netAvg (XNext ω)) - fStar) ∂P ≤
        (1 - γx * μx) * ∫ ω, (f (netAvg (X ω)) - fStar) ∂P + (γx / 2) * (ΔxSq / (n : ℝ)) ∧
      ∫ ω, ‖netAvg (XNext ω) - netAvg (X ω)‖ ^ 2 ∂P ≤
        2 * γx ^ 2 * (2 * Lx * ∫ ω, (f (netAvg (X ω)) - fStar) ∂P + ΔxSq / (n : ℝ)) := by
  intro f fStar Lx ΔxSq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hLx_pos : 0 < Lx := by
    have := globalLip_pos fun i ↦ (hS i).1; have := globalLip_nonneg fun i ↦ (hS i).2.1.le
    have := globalLip_nonneg fun i ↦ (hS i).2.2.1.le; have := hPL.muy_pos
    dsimp only [Lx]; rw [saddleEnvelopeLip_apply]; positivity
  have hL_env : TauCeti.HasLipschitzGrad Lx f (primalEnvelopeGrad (sumSaddle φ) (sumGradX gx)) := by
    dsimp only [Lx]; rw [saddleEnvelopeLip_apply]
    exact hasLipschitzGrad_primalEnvelope_sumSaddle hS hPL
  have hPL_env := isPolyakLojasiewicz_primalEnvelope_sumSaddle hS hPL
  obtain ⟨hhX_L2, _, htot_le, hbias_le, hnoise_le, hsum_le⟩ :=
    est_noise_saddle_X_le hS hPL hOracleX hgxTil hXm hYm hX2 hY2 hξm hξ_law hindep
      hδ'x hδ'y hεy hΔy hconsX hconsY hgapY
  set hX : Ω → Ex := fun ω ↦ netAvg (gxTil (X ω) (Y ω) (ξ ω))
  set x : Ω → Ex := fun ω ↦ netAvg (X ω)
  set xNext : Ω → Ex := fun ω ↦ netAvg (XNext ω)
  set gradF := primalEnvelopeGrad (sumSaddle φ) (sumGradX gx)
  have hmX : avgComapSp x ≤ mΩ := (continuous_netAvg.measurable.comp hXm).comap_le
  have hx_m : StronglyMeasurable[avgComapSp x] x :=
    continuous_id.stronglyMeasurable.comp_measurable (comap_measurable x)
  have hx_L2 : MemLp x 2 P := (netAvgCLM n Ex).comp_memLp' hX2
  have hgradF_m : StronglyMeasurable[avgComapSp x] (fun ω ↦ gradF (x ω)) :=
    hL_env.continuous_grad.comp_stronglyMeasurable hx_m
  have hgradF_L2 : MemLp (fun ω ↦ gradF (x ω)) 2 P := memLp_grad_comp_of_memLp_two hL_env hx_L2
  have hce_L2 : MemLp (P[hX | avgComapSp x]) 2 P := MemLp.condExp one_le_two hhX_L2
  set b : Ω → Ex := fun ω ↦ (P[hX | avgComapSp x]) ω - gradF (x ω)
  set noise : Ω → Ex := fun ω ↦ hX ω - (P[hX | avgComapSp x]) ω
  have hb_m : StronglyMeasurable[avgComapSp x] b := stronglyMeasurable_condExp.sub hgradF_m
  have hb_L2 : MemLp b 2 P := hce_L2.sub hgradF_L2
  have hnoise_L2 : MemLp noise 2 P := hhX_L2.sub hce_L2
  have hnoise_ce : P[noise | avgComapSp x] =ᵐ[P] 0 :=
    condExp_sub_self_ae_eq_zero hmX (hhX_L2.integrable one_le_two)
  set bSq := ∫ ω, ‖b ω‖ ^ 2 ∂P
  set sSq := ∫ ω, ‖(P[hX | avgComapSp x]) ω - hX ω‖ ^ 2 ∂P
  have hbSq_nn : 0 ≤ bSq := integral_nonneg fun _ ↦ sq_nonneg _
  have hsSq_nn : 0 ≤ sSq := integral_nonneg fun _ ↦ sq_nonneg _
  have hnoise_eq : ∫ ω, ‖noise ω‖ ^ 2 ∂P = sSq :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp [noise]; rw [norm_sub_rev])
  have hstep' : ∀ ω, xNext ω = x ω - γx • (gradF (x ω) + b ω + noise ω) := fun ω ↦ by
    change netAvg (XNext ω) = netAvg (X ω) - γx • (gradF (x ω) + b ω + noise ω)
    rw [hstep_avg ω]
    exact congrArg (fun v ↦ netAvg (X ω) - γx • v) (by dsimp only [b, noise, hX]; abel)
  have hpl := stoch_inexact_pl_descent_step_le (x := x) (xNext := xNext) hmX hL_env hLx_pos hPL_env
    hγx₀ hγxL hx_m hx_L2 hb_m hb_L2 hnoise_L2 hnoise_ce hstep'
    (by rw [Real.sq_sqrt hbSq_nn]) (by rw [hnoise_eq, Real.sq_sqrt hsSq_nn])
  rw [Real.sq_sqrt hbSq_nn, Real.sq_sqrt hsSq_nn] at hpl
  have hLγ : Lx * γx ≤ 1 :=
    (mul_le_mul_of_nonneg_left hγxL hLx_pos.le).trans_eq (mul_inv_cancel₀ hLx_pos.ne')
  have hpl_err : (γx / 2) * bSq + (Lx * γx ^ 2 / 2) * sSq ≤ (γx / 2) * (ΔxSq / (n : ℝ)) := by
    have h1 : Lx * γx ^ 2 / 2 * sSq ≤ γx / 2 * sSq := by
      have := mul_le_mul_of_nonneg_right hLγ (by positivity : 0 ≤ γx / 2); nlinarith
    have h2 : γx / 2 * (bSq + sSq) ≤ γx / 2 * (ΔxSq / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ γx / 2)
    linarith
  have hpl_step : ∫ ω, (f (xNext ω) - fStar) ∂P ≤
      (1 - γx * μx) * ∫ ω, (f (x ω) - fStar) ∂P + (γx / 2) * (ΔxSq / (n : ℝ)) := by linarith
  refine ⟨hpl_step, ?_⟩
  obtain ⟨xStar, hxStar⟩ := optSet_nonempty hL_env hPL_env
  have hmin := isMinOn_of_mem_optSet hPL_env hxStar
  have hfxStar : f xStar = fStar := mem_optSet_iff.mp hxStar
  have htot_Δx : ∫ ω, ‖hX ω - gradF (x ω)‖ ^ 2 ∂P ≤ ΔxSq / (n : ℝ) := by
    refine htot_le.trans (div_le_div_of_nonneg_right ?_ hn_pos.le)
    have hxy_nn := mul_nonneg (sq_nonneg (localLip Lxy)) hδ'y
    have hxx_nn := mul_nonneg (sq_nonneg (localLip Lxx)) hδ'x
    dsimp only [ΔxSq]; rw [stochSaddleDeltaXSq_apply]; nlinarith [sq_nonneg σ, sq_nonneg δ]
  have hpt_step : ∀ ω, ‖xNext ω - x ω‖ ^ 2 ≤
      2 * γx ^ 2 * (2 * Lx * (f (x ω) - fStar) + ‖hX ω - gradF (x ω)‖ ^ 2) := fun ω ↦ by
    have heq : xNext ω - x ω = -(γx • hX ω) := by
      dsimp only [xNext, x, hX]; rw [hstep_avg ω]; abel
    have hnorm_sq : ‖xNext ω - x ω‖ ^ 2 = γx ^ 2 * ‖hX ω‖ ^ 2 := by
      rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg hγx₀, mul_pow]
    have hsplit : ‖hX ω‖ ^ 2 ≤ 2 * ‖gradF (x ω)‖ ^ 2 + 2 * ‖hX ω - gradF (x ω)‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_le_two_mul_sp (gradF (x ω)) (hX ω - gradF (x ω))
    have hgrad_bnd : ‖gradF (x ω)‖ ^ 2 ≤ 2 * Lx * (f (x ω) - fStar) := by
      simpa only [hfxStar] using hL_env.norm_grad_sq_le_two_mul_sub_of_isMin hmin (x ω)
    rw [hnorm_sq]; nlinarith [sq_nonneg γx]
  have hI_step : Integrable (fun ω ↦ ‖xNext ω - x ω‖ ^ 2) P := by
    rw [show (fun ω ↦ ‖xNext ω - x ω‖ ^ 2) = fun ω ↦ ‖-(γx • hX ω)‖ ^ 2 from
      funext fun ω ↦ by rw [show xNext ω - x ω = -(γx • hX ω) by
        dsimp only [xNext, x, hX]; rw [hstep_avg ω]; abel]]
    exact (hhX_L2.const_smul γx).neg.integrable_norm_pow (by decide)
  have hIf : Integrable (fun ω ↦ 2 * Lx * (f (x ω) - fStar)) P :=
    (integrable_comp_sub_of_memLp_two hL_env hx_L2 fStar).const_mul (2 * Lx)
  have hIdiff : Integrable (fun ω ↦ ‖hX ω - gradF (x ω)‖ ^ 2) P :=
    (hhX_L2.sub hgradF_L2).integrable_norm_pow (by decide)
  have hint := integral_mono hI_step ((hIf.add hIdiff).const_mul (2 * γx ^ 2)) hpt_step
  rw [integral_const_mul] at hint; dsimp only [Pi.add_apply] at hint
  rw [integral_add hIf hIdiff, integral_const_mul] at hint
  linarith [mul_le_mul_of_nonneg_left htot_Δx (by positivity : 0 ≤ 2 * γx ^ 2)]

omit [NeZero n] [CompleteSpace Ex] [MeasurableSpace Ex] [BorelSpace Ex]
  [SecondCountableTopology Ex] [MeasurableSpace Ey] [BorelSpace Ey]
  [SecondCountableTopology Ey] in
/-- Expected inner-gap drift across one outer primal step from `(x, y)` to `(xNext, y)`. -/
theorem integral_inner_gap_drift_le
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {μx μy γx εy ΔxSq ΔySq gap_x0 gap_y0 : ℝ}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    {x xNext : Ω → Ex} {y : Ω → Ey}
    (hx2 : MemLp x 2 P) (hxNext2 : MemLp xNext 2 P) (hy2 : MemLp y 2 P)
    (hy_gap : ∫ ω, (primalEnvelope (sumSaddle φ) (x ω) - sumSaddle φ (x ω) (y ω)) ∂P ≤
      εy + ΔySq / (2 * μy * (n : ℝ)))
    (hstep_sq : ∫ ω, ‖xNext ω - x ω‖ ^ 2 ∂P ≤
      2 * γx ^ 2 * (2 * saddleEnvelopeLip Lxx Lxy Lyx μy *
        (gap_x0 + ΔxSq / (2 * μx * (n : ℝ))) + ΔxSq / (n : ℝ))) :
    ∫ ω, (primalEnvelope (sumSaddle φ) (xNext ω) - sumSaddle φ (xNext ω) (y ω)) ∂P ≤
      stochInnerGapBound n Lxx Lxy Lyx Lyy μx μy γx εy ΔxSq ΔySq gap_x0 gap_y0 := by
  let f := primalEnvelope (sumSaddle φ)
  have hS_sum := hS.isBlockSmooth_sumSaddle
  have hμy_pos : 0 < μy := hPL.muy_pos
  have hLyy_nn : 0 ≤ globalLip Lyy := globalLip_nonneg fun i ↦ (hS i).2.2.2.1.le
  have hLyx_nn : 0 ≤ globalLip Lyx := globalLip_nonneg fun i ↦ (hS i).2.2.1.le
  have hpt : ∀ ω : Ω, f (xNext ω) - sumSaddle φ (xNext ω) (y ω) ≤
      globalLip Lyy * ((2 / μy) * (f (x ω) - sumSaddle φ (x ω) (y ω)) +
        (globalLip Lyx / μy) ^ 2 * ‖xNext ω - x ω‖ ^ 2) := fun ω ↦ by
    have hgap_pt : ∀ y2 ∈ optSet (fun y' ↦ -sumSaddle φ (xNext ω) y') (-f (xNext ω)),
        f (xNext ω) - sumSaddle φ (xNext ω) (y ω) ≤
          0 + (globalLip Lyy / 2) * dist (y ω) y2 ^ 2 := fun y2 hy2 ↦ by
      have hy2_eq : sumSaddle φ (xNext ω) y2 = f (xNext ω) := by
        rw [mem_optSet_iff] at hy2; linarith
      have hgrad0 : sumGradY gy (xNext ω) y2 = 0 :=
        gradY_eq_zero_of_eq_primalEnvelope hS_sum hPL hy2_eq
      have hquad := (hS_sum.hasLipschitzGrad_neg_snd (xNext ω)).apply_le_add_inner_add_div_norm_sq
        y2 (y ω)
      rw [hgrad0, neg_zero, inner_zero_left, add_zero, hy2_eq, ← dist_eq_norm] at hquad
      linarith
    have hinf_y' := le_of_forall_mem_dist_sq_sp (hPL.primalArgmax_nonempty hS_sum (xNext ω))
      (div_nonneg hLyy_nn zero_le_two) hgap_pt
    have hdist_tri : infDist (y ω) (optSet (fun y' ↦ -sumSaddle φ (xNext ω) y') (-f (xNext ω))) ≤
        infDist (y ω) (optSet (fun y' ↦ -sumSaddle φ (x ω) y') (-f (x ω))) +
          (globalLip Lyx / μy) * ‖xNext ω - x ω‖ := by
      have hpt1 : ∀ y1 ∈ optSet (fun y' ↦ -sumSaddle φ (x ω) y') (-f (x ω)),
          infDist (y ω) (optSet (fun y' ↦ -sumSaddle φ (xNext ω) y') (-f (xNext ω))) ≤
            (globalLip Lyx / μy) * ‖xNext ω - x ω‖ + 1 * dist (y ω) y1 := fun y1 hy1 ↦ by
        have hy1_eq : sumSaddle φ (x ω) y1 = f (x ω) := by rw [mem_optSet_iff] at hy1; linarith
        have hstab := (primalArgmax_infDist_le hS_sum hPL (xNext ω) hy1_eq).trans_eq
          (by rw [norm_sub_rev])
        have htri := infDist_le_infDist_add_dist (x := y ω) (y := y1)
          (s := optSet (fun y' ↦ -sumSaddle φ (xNext ω) y') (-f (xNext ω)))
        linarith
      linarith [le_of_forall_mem_dist_sp (hPL.primalArgmax_nonempty hS_sum (x ω)) zero_le_one hpt1]
    have hsq_tri := pow_le_pow_left₀ infDist_nonneg hdist_tri 2
    have h2sq := add_sq_le_two_mul_sp
      (infDist (y ω) (optSet (fun y' ↦ -sumSaddle φ (x ω) y') (-f (x ω))))
      ((globalLip Lyx / μy) * ‖xNext ω - x ω‖)
    rw [mul_pow] at h2sq
    have hqg := infDist_optSet_sq_le (hS_sum.hasLipschitzGrad_neg_snd (x ω))
      (hPL.isPolyakLojasiewicz_neg_snd hS_sum (x ω)) (y ω)
    rw [show -sumSaddle φ (x ω) (y ω) - -f (x ω) = f (x ω) - sumSaddle φ (x ω) (y ω) by ring] at hqg
    have hmul : (globalLip Lyy / 2) *
        infDist (y ω) (optSet (fun y' ↦ -sumSaddle φ (xNext ω) y') (-f (xNext ω))) ^ 2 ≤
        globalLip Lyy * ((2 / μy) * (f (x ω) - sumSaddle φ (x ω) (y ω)) +
          (globalLip Lyx / μy) ^ 2 * ‖xNext ω - x ω‖ ^ 2) := by
      have hmid := mul_le_mul_of_nonneg_left (hsq_tri.trans h2sq) (div_nonneg hLyy_nn zero_le_two)
      have hqg_mul := mul_le_mul_of_nonneg_left hqg hLyy_nn
      linarith
    linarith
  have hI_lhs : Integrable (fun ω ↦ f (xNext ω) - sumSaddle φ (xNext ω) (y ω)) P :=
    integrable_primalEnvelope_sub_sumSaddle hS hPL hxNext2 hy2
  have hI1 : Integrable (fun ω ↦ (2 / μy) * (f (x ω) - sumSaddle φ (x ω) (y ω))) P :=
    (integrable_primalEnvelope_sub_sumSaddle hS hPL hx2 hy2).const_mul (2 / μy)
  have hI2 : Integrable (fun ω ↦ (globalLip Lyx / μy) ^ 2 * ‖xNext ω - x ω‖ ^ 2) P :=
    ((hxNext2.sub hx2).integrable_norm_pow (by decide)).const_mul _
  have hI12 : Integrable (fun ω ↦ (2 / μy) * (f (x ω) - sumSaddle φ (x ω) (y ω)) +
      (globalLip Lyx / μy) ^ 2 * ‖xNext ω - x ω‖ ^ 2) P := hI1.add hI2
  have hint := integral_mono hI_lhs (hI12.const_mul (globalLip Lyy)) hpt
  rw [integral_const_mul, integral_add hI1 hI2, integral_const_mul, integral_const_mul] at hint
  have hy_mul := mul_le_mul_of_nonneg_left hy_gap (div_pos two_pos hμy_pos).le
  have hs_mul := mul_le_mul_of_nonneg_left hstep_sq (sq_nonneg (globalLip Lyx / μy))
  have hcomb := mul_le_mul_of_nonneg_left (add_le_add hy_mul hs_mul) hLyy_nn
  rw [stochInnerGapBound_apply]
  exact (hint.trans hcomb).trans (le_max_right _ _)

omit [MeasurableSpace Ex] [BorelSpace Ex] [SecondCountableTopology Ex]
  [MeasurableSpace Ey] [BorelSpace Ey] [SecondCountableTopology Ey]
  [MeasurableSpace Ω] in
/-- Pointwise squared norm bound on the stacked dual gradient at a dual maximizer `yStar` of `x`.
-/
theorem norm_stackedGradY_opt_sq_le
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey} {μx μy Gy_opt : ℝ}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    (hGy_opt : ∀ xStar ∈ optSet (primalEnvelope (sumSaddle φ))
        (sInf (Set.range (primalEnvelope (sumSaddle φ)))),
      ∀ yStar : Ey, sumSaddle φ xStar yStar = sInf (Set.range (primalEnvelope (sumSaddle φ))) →
        ‖stackedGradY gy (consensusLift n xStar) (consensusLift n yStar)‖ ≤ Gy_opt)
    {x : Ex} {yStar : Ey} (hyStar : sumSaddle φ x yStar = primalEnvelope (sumSaddle φ) x) :
    ‖stackedGradY gy (consensusLift n x) (consensusLift n yStar)‖ ^ 2 ≤
      2 * Gy_opt ^ 2 + 2 * saddleStackedLipY Lyx Lyy μy ^ 2 * (n : ℝ) *
        ((2 / μx) * (primalEnvelope (sumSaddle φ) x -
          sInf (Set.range (primalEnvelope (sumSaddle φ))))) := by
  let f := primalEnvelope (sumSaddle φ)
  let fStar := sInf (Set.range f)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hS_sum := hS.isBlockSmooth_sumSaddle
  have hS_stack := hS.isBlockSmooth_stackedSaddle
  have hL_env := hasLipschitzGrad_primalEnvelope_sumSaddle hS hPL
  have hPL_env := isPolyakLojasiewicz_primalEnvelope_sumSaddle hS hPL
  have hLyy_nn : 0 ≤ localLip Lyy := localLip_nonneg fun i ↦ (hS i).2.2.2.1.le
  have hLipY_nn : 0 ≤ saddleStackedLipY Lyx Lyy μy := by
    have := localLip_nonneg fun i ↦ (hS i).2.2.1.le
    have := globalLip_nonneg fun i ↦ (hS i).2.2.1.le
    have := hPL.muy_pos; rw [saddleStackedLipY_apply]; positivity
  have hGy_opt_nn : 0 ≤ Gy_opt := by
    obtain ⟨xStar₀, hxStar₀⟩ := optSet_nonempty hL_env hPL_env
    obtain ⟨yStar₀, hyStar₀⟩ := hPL.exists_eq_primalEnvelope hS_sum xStar₀
    exact (norm_nonneg _).trans
      (hGy_opt xStar₀ hxStar₀ yStar₀ (hyStar₀.trans (mem_optSet_iff.mp hxStar₀)))
  have hpt : ∀ xStar ∈ optSet f fStar,
      ‖stackedGradY gy (consensusLift n x) (consensusLift n yStar)‖ ^ 2 ≤
        2 * Gy_opt ^ 2 + 2 * saddleStackedLipY Lyx Lyy μy ^ 2 * (n : ℝ) * dist x xStar ^ 2 := by
    intro xStar hxStar
    have hpt_y : ∀ y0 ∈ optSet (fun y ↦ -sumSaddle φ xStar y) (-f xStar),
        ‖stackedGradY gy (consensusLift n x) (consensusLift n yStar)‖ ≤
          (Gy_opt + localLip Lyx * Real.sqrt n * dist x xStar) +
          (localLip Lyy * Real.sqrt n) * dist yStar y0 := by
      intro y0 hy0
      have hy0_eq : sumSaddle φ xStar y0 = fStar := by
        have h1 : sumSaddle φ xStar y0 = f xStar := by rw [mem_optSet_iff] at hy0; linarith
        rw [h1, mem_optSet_iff.mp hxStar]
      have htri := norm_le_norm_sub_add
        (stackedGradY gy (consensusLift n x) (consensusLift n yStar))
        (stackedGradY gy (consensusLift n xStar) (consensusLift n y0))
      have hlip := (isBlockSmooth_iff.1 hS_stack).2.2.2.2.2.2.2
        (consensusLift n x) (consensusLift n xStar) (consensusLift n yStar) (consensusLift n y0)
      have hcx : ‖consensusLift n x - consensusLift n xStar‖ = Real.sqrt n * dist x xStar := by
        rw [← consensusLift_sub, norm_consensusLift, dist_eq_norm]
      have hcy : ‖consensusLift n yStar - consensusLift n y0‖ = Real.sqrt n * dist yStar y0 := by
        rw [← consensusLift_sub, norm_consensusLift, dist_eq_norm]
      rw [hcx, hcy] at hlip
      have hGy0 := hGy_opt xStar hxStar y0 hy0_eq
      linarith
    have hinf := le_of_forall_mem_dist_sp (hPL.primalArgmax_nonempty hS_sum xStar)
      (mul_nonneg hLyy_nn (Real.sqrt_nonneg (n : ℝ))) hpt_y
    have hstab := primalArgmax_infDist_le hS_sum hPL xStar hyStar
    rw [← dist_eq_norm] at hstab
    have hmul := mul_le_mul_of_nonneg_left hstab (mul_nonneg hLyy_nn (Real.sqrt_nonneg (n : ℝ)))
    have halg : localLip Lyx * Real.sqrt n * dist x xStar +
        localLip Lyy * Real.sqrt n * (globalLip Lyx / μy * dist x xStar) =
        saddleStackedLipY Lyx Lyy μy * Real.sqrt n * dist x xStar := by
      rw [saddleStackedLipY_apply]; ring
    have hnorm_le : ‖stackedGradY gy (consensusLift n x) (consensusLift n yStar)‖ ≤
        Gy_opt + saddleStackedLipY Lyx Lyy μy * Real.sqrt n * dist x xStar := by linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have h2sq := add_sq_le_two_mul_sp Gy_opt
      (saddleStackedLipY Lyx Lyy μy * Real.sqrt n * dist x xStar)
    rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le] at h2sq
    linarith
  have hinf_sq := le_of_forall_mem_dist_sq_sp (optSet_nonempty hL_env hPL_env)
    (by positivity : 0 ≤ 2 * saddleStackedLipY Lyx Lyy μy ^ 2 * (n : ℝ)) hpt
  have hqg := infDist_optSet_sq_le hL_env hPL_env x
  have hmul := mul_le_mul_of_nonneg_left hqg
    (by positivity : 0 ≤ 2 * saddleStackedLipY Lyx Lyy μy ^ 2 * (n : ℝ))
  linarith

/-- Uniform second-moment pre-consensus disagreement bound `𝔼‖Z - consensusProj Z‖² ≤ D_X` for
the stochastic outer primal step `Z = X - γx • gxTil X Y ξ`. -/
theorem integral_norm_outer_preStep_sub_consensusProj_sq_le
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {μx μy δ σ δ'x δ'y εy ΔySq γx gap_x0 Gx_opt : ℝ}
    {gxTil : NetSpace n Ex → NetSpace n Ey → Ξx → NetSpace n Ex}
    {X : Ω → NetSpace n Ex} {Y : Ω → NetSpace n Ey} {ξ : Ω → Ξx}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    (hOracleX : IsBiasedGradOracle δ σ (Function.uncurry (stackedGradX gx)) Dx
      (Function.uncurry gxTil))
    (hgxTil : StronglyMeasurable (Function.uncurry (Function.uncurry gxTil)))
    (hγx₀ : 0 ≤ γx) (hXm : Measurable X) (hYm : Measurable Y)
    (hX2 : MemLp X 2 P) (hY2 : MemLp Y 2 P)
    (hξm : Measurable ξ) (hξ_law : Measure.map ξ P = Dx)
    (hindep : ProbabilityTheory.IndepFun (fun ω ↦ (X ω, Y ω)) ξ P)
    (hδ'x : 0 ≤ δ'x) (hδ'y : 0 ≤ δ'y)
    (hGx_opt : ∀ xStar ∈ optSet (primalEnvelope (sumSaddle φ))
        (sInf (Set.range (primalEnvelope (sumSaddle φ)))),
      ∀ yStar : Ey, sumSaddle φ xStar yStar = sInf (Set.range (primalEnvelope (sumSaddle φ))) →
        ‖stackedGradX gx (consensusLift n xStar) (consensusLift n yStar)‖ ≤ Gx_opt)
    (hconsX : ∫ ω, ‖X ω - consensusProj (X ω)‖ ^ 2 ∂P ≤ δ'x)
    (hconsY : ∫ ω, ‖Y ω - consensusProj (Y ω)‖ ^ 2 ∂P ≤ δ'y)
    (hx_gap : ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
        sInf (Set.range (primalEnvelope (sumSaddle φ)))) ∂P ≤
      gap_x0 + stochSaddleDeltaXSq n Lxx Lxy μy δ σ δ'x δ'y εy ΔySq / (2 * μx * (n : ℝ)))
    (hy_gap : ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
        sumSaddle φ (netAvg (X ω)) (netAvg (Y ω))) ∂P ≤ εy + ΔySq / (2 * μy * (n : ℝ))) :
    let ΔxSq := stochSaddleDeltaXSq n Lxx Lxy μy δ σ δ'x δ'y εy ΔySq
    let Z : Ω → NetSpace n Ex := fun ω ↦ X ω - γx • gxTil (X ω) (Y ω) (ξ ω)
    MemLp Z 2 P ∧
      ∫ ω, ‖Z ω - consensusProj (Z ω)‖ ^ 2 ∂P ≤
        stochOuterConsensusBound n Lxx Lxy Lyx μx μy δ'x γx ΔxSq gap_x0 Gx_opt := by
  intro ΔxSq Z
  have : IsProbabilityMeasure Dx :=
    hξ_law ▸ (Measure.isProbabilityMeasure_map_iff hξm.aemeasurable).2 inferInstance
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hμx_pos : 0 < μx := hPL.mux_pos
  have hμy_pos : 0 < μy := hPL.muy_pos
  have hS_sum := hS.isBlockSmooth_sumSaddle
  have hS_stack := hS.isBlockSmooth_stackedSaddle
  have hL_env := hasLipschitzGrad_primalEnvelope_sumSaddle hS hPL
  have hPL_env := isPolyakLojasiewicz_primalEnvelope_sumSaddle hS hPL
  have hLxx_nn : 0 ≤ localLip Lxx := localLip_nonneg fun i ↦ (hS i).1.le
  have hLxy_nn : 0 ≤ localLip Lxy := localLip_nonneg fun i ↦ (hS i).2.1.le
  have hLipX_nn : 0 ≤ saddleStackedLipX Lxx Lxy Lyx μy := by
    have := globalLip_nonneg fun i ↦ (hS i).2.2.1.le
    rw [saddleStackedLipX_apply]; positivity
  have hgx_L2 := memLp_gxTil_comp hS hOracleX hgxTil hXm hYm hX2 hY2 hξm hξ_law hindep
  have hZ_L2 : MemLp Z 2 P := hX2.sub (hgx_L2.const_smul γx)
  refine ⟨hZ_L2, ?_⟩
  let f := primalEnvelope (sumSaddle φ)
  let fStar := sInf (Set.range f)
  let Lx_l := saddleStackedLipX Lxx Lxy Lyx μy
  let M : Ω → NetSpace n Ex := fun ω ↦ oracleMean Dx (Function.uncurry gxTil) (X ω, Y ω)
  have hM_L2 : MemLp M 2 P :=
    (hOracleX.memLp_oracleMean_comp hgxTil (hXm.prodMk hYm) (memLp_stackedGradX_comp hS hX2 hY2)).1
  have hpyth := hOracleX.integral_norm_sub_sq_eq hgxTil
    hS_stack.continuous_gradX.stronglyMeasurable (hXm.prodMk hYm) hξm hξ_law hindep
    (memLp_stackedGradX_comp hS hX2 hY2) (u := fun _ ↦ (0 : NetSpace n Ex))
    stronglyMeasurable_const (memLp_const 0)
  have hnoise := hOracleX.integral_noise_sq_le hgxTil (hXm.prodMk hYm) hξm hξ_law hindep
  simp only [Function.uncurry, sub_zero] at hpyth hnoise
  have hgx_sq_le : ∫ ω, ‖gxTil (X ω) (Y ω) (ξ ω)‖ ^ 2 ∂P ≤ σ ^ 2 + ∫ ω, ‖M ω‖ ^ 2 ∂P := by
    linarith
  have hM_pt : ∀ ω : Ω, ‖M ω‖ ^ 2 ≤
      3 * (3 * δ ^ 2 + 3 * localLip Lxx ^ 2 * ‖X ω - consensusProj (X ω)‖ ^ 2 +
        6 * localLip Lxy ^ 2 * ‖Y ω - consensusProj (Y ω)‖ ^ 2 +
        6 * localLip Lxy ^ 2 * (n : ℝ) * ((2 / μy) *
          (f (netAvg (X ω)) - sumSaddle φ (netAvg (X ω)) (netAvg (Y ω))))) +
      3 * Lx_l ^ 2 * (n : ℝ) * ((2 / μx) * (f (netAvg (X ω)) - fStar)) +
      3 * Gx_opt ^ 2 := fun ω ↦ by
    have hM_xStar : ∀ xStar ∈ optSet f fStar, ‖M ω‖ ^ 2 ≤
        3 * (3 * δ ^ 2 + 3 * localLip Lxx ^ 2 * ‖X ω - consensusProj (X ω)‖ ^ 2 +
          6 * localLip Lxy ^ 2 * ‖Y ω - consensusProj (Y ω)‖ ^ 2 +
          6 * localLip Lxy ^ 2 * (n : ℝ) * ((2 / μy) *
            (f (netAvg (X ω)) - sumSaddle φ (netAvg (X ω)) (netAvg (Y ω))))) +
        (3 * Lx_l ^ 2 * (n : ℝ)) * dist (netAvg (X ω)) xStar ^ 2 +
        3 * Gx_opt ^ 2 := fun xStar hxStar ↦ by
      have hM_yk : ∀ yk ∈ optSet (fun y ↦ -sumSaddle φ (netAvg (X ω)) y) (-f (netAvg (X ω))),
          ‖M ω‖ ^ 2 ≤
            3 * ‖M ω - stackedGradX gx (consensusProj (X ω)) (consensusLift n yk)‖ ^ 2 +
            3 * (Lx_l * Real.sqrt n * dist (netAvg (X ω)) xStar) ^ 2 + 3 * Gx_opt ^ 2 := by
        intro yk hyk
        have hyk_eq : sumSaddle φ (netAvg (X ω)) yk = f (netAvg (X ω)) := by
          rw [mem_optSet_iff] at hyk; linarith
        let u1 := M ω - stackedGradX gx (consensusProj (X ω)) (consensusLift n yk)
        have hstab := primalArgmax_infDist_le hS_sum hPL xStar hyk_eq
        rw [← dist_eq_norm] at hstab
        refine le_of_forall_pos_lt_add fun η hη ↦ ?_
        let A0 := localLip Lxx * Real.sqrt n * dist (netAvg (X ω)) xStar
        let C1 := localLip Lxy * Real.sqrt n
        let r := globalLip Lyx / μy * dist (netAvg (X ω)) xStar
        have hr_nn : 0 ≤ r := mul_nonneg (div_nonneg (globalLip_nonneg fun i ↦ (hS i).2.2.1.le)
          hμy_pos.le) dist_nonneg
        have hA0_nn : 0 ≤ A0 := by positivity
        have hC1_nn : 0 ≤ C1 := by positivity
        let den := 3 * C1 ^ 2 + 6 * A0 * C1 + 6 * C1 ^ 2 * r + 1
        have hden_pos : 0 < den := by dsimp only [den]; positivity
        let ε_y0 := min 1 (η / den)
        have hε_pos : 0 < ε_y0 := lt_min zero_lt_one (div_pos hη hden_pos)
        obtain ⟨y0, hy0, hdist_lt⟩ := (infDist_lt_iff (hPL.primalArgmax_nonempty hS_sum xStar)).mp
          (lt_of_le_of_lt hstab (lt_add_of_pos_right r hε_pos))
        have hy0_eq : sumSaddle φ xStar y0 = fStar := by
          have h1 : sumSaddle φ xStar y0 = f xStar := by rw [mem_optSet_iff] at hy0; linarith
          rw [h1, mem_optSet_iff.mp hxStar]
        let u2 := stackedGradX gx (consensusProj (X ω)) (consensusLift n yk) -
          stackedGradX gx (consensusLift n xStar) (consensusLift n y0)
        let u3 := stackedGradX gx (consensusLift n xStar) (consensusLift n y0)
        have h3 := norm_add_three_sq_le_sp u1 u2 u3
        rw [show u1 + u2 + u3 = M ω by dsimp [u1, u2, u3]; abel] at h3
        have hu2 : ‖u2‖ ≤ A0 + C1 * (r + ε_y0) := by
          have hl := (isBlockSmooth_iff.1 hS_stack).2.2.2.2.2.2.1
            (consensusProj (X ω)) (consensusLift n xStar) (consensusLift n yk) (consensusLift n y0)
          have hcx : ‖consensusProj (X ω) - consensusLift n xStar‖ =
              Real.sqrt n * dist (netAvg (X ω)) xStar := by
            rw [consensusProj_def, ← consensusLift_sub, norm_consensusLift, dist_eq_norm]
          have hcy : ‖consensusLift n yk - consensusLift n y0‖ = Real.sqrt n * dist yk y0 := by
            rw [← consensusLift_sub, norm_consensusLift, dist_eq_norm]
          rw [hcx, hcy] at hl
          have hcm : localLip Lxy * (Real.sqrt n * dist yk y0) ≤ C1 * (r + ε_y0) := by
            dsimp only [C1]; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hdist_lt.le hC1_nn
          dsimp only [u2, A0]; linarith
        have hu3_sq : ‖u3‖ ^ 2 ≤ Gx_opt ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hGx_opt xStar hxStar y0 hy0_eq) 2
        have hu2_sq := pow_le_pow_left₀ (norm_nonneg _) hu2 2
        have hid_cx : A0 + C1 * r = Lx_l * Real.sqrt n * dist (netAvg (X ω)) xStar := by
          dsimp only [A0, C1, r, Lx_l]; rw [saddleStackedLipX_apply]; ring
        have hε_sq : ε_y0 ^ 2 ≤ ε_y0 := by
          simpa only [sq] using mul_le_of_le_one_right hε_pos.le (min_le_left _ _)
        have hsq_exp : (A0 + C1 * (r + ε_y0)) ^ 2 ≤
            (Lx_l * Real.sqrt n * dist (netAvg (X ω)) xStar) ^ 2 +
              (2 * A0 * C1 + 2 * C1 ^ 2 * r + C1 ^ 2) * ε_y0 := by
          rw [← hid_cx]; linarith [show (A0 + C1 * (r + ε_y0)) ^ 2 = (A0 + C1 * r) ^ 2 +
              (2 * A0 * C1 + 2 * C1 ^ 2 * r) * ε_y0 + C1 ^ 2 * ε_y0 ^ 2 by ring,
            mul_le_mul_of_nonneg_left hε_sq (sq_nonneg C1)]
        have herr_lt : 3 * ((2 * A0 * C1 + 2 * C1 ^ 2 * r + C1 ^ 2) * ε_y0) < η := by
          have hcoeff_nn : 0 ≤ 3 * (2 * A0 * C1 + 2 * C1 ^ 2 * r + C1 ^ 2) := by positivity
          have hmul : 3 * ((2 * A0 * C1 + 2 * C1 ^ 2 * r + C1 ^ 2) * ε_y0) ≤
              3 * (2 * A0 * C1 + 2 * C1 ^ 2 * r + C1 ^ 2) * (η / den) :=
            (mul_assoc _ _ _).symm.trans_le
              (mul_le_mul_of_nonneg_left (min_le_right 1 (η / den)) hcoeff_nn)
          have hlt_c : 3 * (2 * A0 * C1 + 2 * C1 ^ 2 * r + C1 ^ 2) < den := by
            dsimp only [den]; linarith
          have hlt : 3 * (2 * A0 * C1 + 2 * C1 ^ 2 * r + C1 ^ 2) * (η / den) < η := by
            rw [← mul_div_assoc, div_lt_iff₀ hden_pos]
            exact (mul_lt_mul_of_pos_right hlt_c hη).trans_eq (mul_comm _ _)
          exact hmul.trans_lt hlt
        change ‖M ω‖ ^ 2 < 3 * ‖u1‖ ^ 2 +
          3 * (Lx_l * Real.sqrt n * dist (netAvg (X ω)) xStar) ^ 2 + 3 * Gx_opt ^ 2 + η
        linarith [h3, hu2_sq.trans hsq_exp, hu3_sq, herr_lt]
      have hM_inf_yk : ∀ yk ∈ optSet (fun y ↦ -sumSaddle φ (netAvg (X ω)) y) (-f (netAvg (X ω))),
          ‖M ω‖ ^ 2 ≤
            (3 * (3 * δ ^ 2 + 3 * localLip Lxx ^ 2 * ‖X ω - consensusProj (X ω)‖ ^ 2 +
              6 * localLip Lxy ^ 2 * ‖Y ω - consensusProj (Y ω)‖ ^ 2) +
              3 * (Lx_l * Real.sqrt n * dist (netAvg (X ω)) xStar) ^ 2 + 3 * Gx_opt ^ 2) +
            (18 * localLip Lxy ^ 2 * (n : ℝ)) * dist (netAvg (Y ω)) yk ^ 2 := by
        intro yk hyk
        have h1 : ‖M ω - stackedGradX gx (X ω) (Y ω)‖ ≤ δ := by
          dsimp only [M]; rw [oracleMean_apply]; exact hOracleX.2.2.2.1 (X ω, Y ω)
        have h2 : ‖stackedGradX gx (X ω) (Y ω) -
            stackedGradX gx (consensusProj (X ω)) (consensusProj (Y ω))‖ ≤
            localLip Lxx * ‖X ω - consensusProj (X ω)‖ +
              localLip Lxy * ‖Y ω - consensusProj (Y ω)‖ := by
          simpa using (isBlockSmooth_iff.1 hS_stack).2.2.2.2.2.2.1 (X ω) (consensusProj (X ω))
            (Y ω) (consensusProj (Y ω))
        have h3 : ‖stackedGradX gx (consensusProj (X ω)) (consensusProj (Y ω)) -
            stackedGradX gx (consensusProj (X ω)) (consensusLift n yk)‖ ≤
            localLip Lxy * (Real.sqrt n * dist (netAvg (Y ω)) yk) := by
          have hl := (isBlockSmooth_iff.1 hS_stack).2.2.2.2.2.2.1
            (consensusProj (X ω)) (consensusProj (X ω)) (consensusProj (Y ω)) (consensusLift n yk)
          rw [sub_self, norm_zero, mul_zero, zero_add, consensusProj_def (Y ω),
            ← consensusLift_sub, norm_consensusLift] at hl
          exact hl.trans_eq (by rw [dist_eq_norm])
        have htri : ‖M ω - stackedGradX gx (consensusProj (X ω)) (consensusLift n yk)‖ ≤
            δ + localLip Lxx * ‖X ω - consensusProj (X ω)‖ +
              (localLip Lxy * ‖Y ω - consensusProj (Y ω)‖ +
                localLip Lxy * (Real.sqrt n * dist (netAvg (Y ω)) yk)) := by
          linarith [norm_sub_le_norm_sub_add_norm_sub (M ω) (stackedGradX gx (X ω) (Y ω))
              (stackedGradX gx (consensusProj (X ω)) (consensusProj (Y ω))),
            norm_sub_le_norm_sub_add_norm_sub (M ω)
              (stackedGradX gx (consensusProj (X ω)) (consensusProj (Y ω)))
              (stackedGradX gx (consensusProj (X ω)) (consensusLift n yk))]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h3sq := add_three_sq_le_sp δ (localLip Lxx * ‖X ω - consensusProj (X ω)‖)
          (localLip Lxy * ‖Y ω - consensusProj (Y ω)‖ +
            localLip Lxy * (Real.sqrt n * dist (netAvg (Y ω)) yk))
        have h2sq := add_sq_le_two_mul_sp (localLip Lxy * ‖Y ω - consensusProj (Y ω)‖)
          (localLip Lxy * (Real.sqrt n * dist (netAvg (Y ω)) yk))
        rw [mul_pow] at h3sq
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le] at h2sq
        linarith [hM_yk yk hyk]
      have hinf_yk := le_of_forall_mem_dist_sq_sp
        (hPL.primalArgmax_nonempty hS_sum (netAvg (X ω)))
        (by positivity : 0 ≤ 18 * localLip Lxy ^ 2 * (n : ℝ)) hM_inf_yk
      have hqg_y := infDist_optSet_sq_le (hS_sum.hasLipschitzGrad_neg_snd (netAvg (X ω)))
        (hPL.isPolyakLojasiewicz_neg_snd hS_sum (netAvg (X ω))) (netAvg (Y ω))
      rw [show -sumSaddle φ (netAvg (X ω)) (netAvg (Y ω)) - -f (netAvg (X ω)) =
        f (netAvg (X ω)) - sumSaddle φ (netAvg (X ω)) (netAvg (Y ω)) by ring] at hqg_y
      have hmul_y := mul_le_mul_of_nonneg_left hqg_y
        (by positivity : 0 ≤ 18 * localLip Lxy ^ 2 * (n : ℝ))
      have hsq_x : (Lx_l * Real.sqrt n * dist (netAvg (X ω)) xStar) ^ 2 =
          Lx_l ^ 2 * (n : ℝ) * dist (netAvg (X ω)) xStar ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      linarith
    have hinf_x := le_of_forall_mem_dist_sq_sp (optSet_nonempty hL_env hPL_env)
      (by positivity : 0 ≤ 3 * Lx_l ^ 2 * (n : ℝ))
      fun xStar hxStar ↦ (hM_xStar xStar hxStar).trans_eq (add_right_comm _ _ _)
    have hqg_x := infDist_optSet_sq_le hL_env hPL_env (netAvg (X ω))
    have hmul_x := mul_le_mul_of_nonneg_left hqg_x (by positivity : 0 ≤ 3 * Lx_l ^ 2 * (n : ℝ))
    linarith
  have havgX_L2 : MemLp (fun ω ↦ netAvg (X ω)) 2 P := (netAvgCLM n Ex).comp_memLp' hX2
  have havgY_L2 : MemLp (fun ω ↦ netAvg (Y ω)) 2 P := (netAvgCLM n Ey).comp_memLp' hY2
  have hdiffX_int : Integrable (fun ω ↦ ‖X ω - consensusProj (X ω)‖ ^ 2) P :=
    (hX2.sub ((consensusProjCLM n Ex).comp_memLp' hX2)).integrable_norm_pow (by decide)
  have hdiffY_int : Integrable (fun ω ↦ ‖Y ω - consensusProj (Y ω)‖ ^ 2) P :=
    (hY2.sub ((consensusProjCLM n Ey).comp_memLp' hY2)).integrable_norm_pow (by decide)
  have hgapY_int : Integrable (fun ω ↦
      f (netAvg (X ω)) - sumSaddle φ (netAvg (X ω)) (netAvg (Y ω))) P :=
    integrable_primalEnvelope_sub_sumSaddle hS hPL havgX_L2 havgY_L2
  have hgapX_int : Integrable (fun ω ↦ f (netAvg (X ω)) - fStar) P :=
    integrable_comp_sub_of_memLp_two hL_env havgX_L2 fStar
  let g1 : Ω → ℝ := fun ω ↦ 9 * δ ^ 2 + 9 * localLip Lxx ^ 2 * ‖X ω - consensusProj (X ω)‖ ^ 2 +
    18 * localLip Lxy ^ 2 * ‖Y ω - consensusProj (Y ω)‖ ^ 2 +
    18 * localLip Lxy ^ 2 * (n : ℝ) * ((2 / μy) *
      (f (netAvg (X ω)) - sumSaddle φ (netAvg (X ω)) (netAvg (Y ω))))
  let g2 : Ω → ℝ := fun ω ↦ 3 * Lx_l ^ 2 * (n : ℝ) * ((2 / μx) * (f (netAvg (X ω)) - fStar))
  have hIg1 : Integrable g1 P :=
    (((integrable_const _).add (hdiffX_int.const_mul _)).add (hdiffY_int.const_mul _)).add
      ((hgapY_int.const_mul _).const_mul _)
  have hIg2 : Integrable g2 P := (hgapX_int.const_mul _).const_mul _
  have hIM : Integrable (fun ω ↦ ‖M ω‖ ^ 2) P := hM_L2.integrable_norm_pow (by decide)
  have hint_M : ∫ ω, ‖M ω‖ ^ 2 ∂P ≤ ∫ ω, (g1 ω + g2 ω + 3 * Gx_opt ^ 2) ∂P :=
    integral_mono hIM ((hIg1.add hIg2).add (integrable_const (3 * Gx_opt ^ 2)))
      fun ω ↦ by have hpt := hM_pt ω; dsimp only [Pi.add_apply, g1, g2]; linarith
  rw [integral_add (show Integrable (fun ω ↦ g1 ω + g2 ω) P from hIg1.add hIg2)
    (integrable_const (3 * Gx_opt ^ 2)), integral_add hIg1 hIg2] at hint_M
  have hIg1_eq : ∫ ω, g1 ω ∂P = 9 * δ ^ 2 +
      9 * localLip Lxx ^ 2 * ∫ ω, ‖X ω - consensusProj (X ω)‖ ^ 2 ∂P +
      18 * localLip Lxy ^ 2 * ∫ ω, ‖Y ω - consensusProj (Y ω)‖ ^ 2 ∂P +
      18 * localLip Lxy ^ 2 * (n : ℝ) * ((2 / μy) * ∫ ω,
        (f (netAvg (X ω)) - sumSaddle φ (netAvg (X ω)) (netAvg (Y ω))) ∂P) := by
    dsimp only [g1]
    have hI1 : Integrable (fun ω ↦ 9 * δ ^ 2 +
        9 * localLip Lxx ^ 2 * ‖X ω - consensusProj (X ω)‖ ^ 2) P :=
      (integrable_const _).add (hdiffX_int.const_mul _)
    have hI2 : Integrable (fun ω ↦ 18 * localLip Lxy ^ 2 * ‖Y ω - consensusProj (Y ω)‖ ^ 2) P :=
      hdiffY_int.const_mul _
    have hI12 : Integrable (fun ω ↦ 9 * δ ^ 2 +
        9 * localLip Lxx ^ 2 * ‖X ω - consensusProj (X ω)‖ ^ 2 +
        18 * localLip Lxy ^ 2 * ‖Y ω - consensusProj (Y ω)‖ ^ 2) P := hI1.add hI2
    rw [integral_add hI12 ((hgapY_int.const_mul _).const_mul _), integral_add hI1 hI2,
      integral_add (integrable_const _) (hdiffX_int.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have hIg2_eq : ∫ ω, g2 ω ∂P =
      3 * Lx_l ^ 2 * (n : ℝ) * ((2 / μx) * ∫ ω, (f (netAvg (X ω)) - fStar) ∂P) := by
    dsimp only [g2]; rw [integral_const_mul, integral_const_mul]
  rw [hIg1_eq, hIg2_eq, integral_const, probReal_univ, one_smul] at hint_M
  have hg1_bnd : ∫ ω, g1 ω ∂P ≤ 3 * ΔxSq - σ ^ 2 := by
    rw [hIg1_eq]
    have hgy_term : 18 * localLip Lxy ^ 2 * (n : ℝ) * ((2 / μy) * ∫ ω,
        (f (netAvg (X ω)) - sumSaddle φ (netAvg (X ω)) (netAvg (Y ω))) ∂P) ≤
        18 * localLip Lxy ^ 2 * (2 * (n : ℝ) * εy / μy + ΔySq / μy ^ 2) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_gap
        (div_pos two_pos hμy_pos).le) (by positivity)).trans_eq ?_
      have := hn_pos.ne'; have := hμy_pos.ne'; field_simp
    have hxx_mul := mul_le_mul_of_nonneg_left hconsX (by positivity : 0 ≤ 9 * localLip Lxx ^ 2)
    have hyy_mul := mul_le_mul_of_nonneg_left hconsY (by positivity : 0 ≤ 18 * localLip Lxy ^ 2)
    dsimp only [ΔxSq]; rw [stochSaddleDeltaXSq_apply]
    have hxy_nn := mul_nonneg (sq_nonneg (localLip Lxy)) hδ'y
    have hxx_nn := mul_nonneg (sq_nonneg (localLip Lxx)) hδ'x
    nlinarith [sq_nonneg σ, sq_nonneg δ]
  have hg2_bnd : ∫ ω, g2 ω ∂P ≤ 3 * (Lx_l / μx) ^ 2 * ΔxSq +
      (6 * Lx_l ^ 2 / μx) * ((n : ℝ) * gap_x0) := by
    rw [hIg2_eq]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_gap
      (div_pos two_pos hμx_pos).le) (by positivity)).trans_eq ?_
    have := hμx_pos.ne'; have := hn_pos.ne'; field_simp; ring
  have hgx_int_bnd : ∫ ω, ‖gxTil (X ω) (Y ω) (ξ ω)‖ ^ 2 ∂P ≤
      3 * Gx_opt ^ 2 + 3 * (1 + (Lx_l / μx) ^ 2) * ΔxSq +
        (6 * Lx_l ^ 2 / μx) * ((n : ℝ) * gap_x0) := by linarith
  have hpt_Z : ∀ ω : Ω, ‖Z ω - consensusProj (Z ω)‖ ^ 2 ≤
      2 * ‖X ω - consensusProj (X ω)‖ ^ 2 + 2 * γx ^ 2 * ‖gxTil (X ω) (Y ω) (ξ ω)‖ ^ 2 := fun ω ↦ by
    have hproj_le := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_consensusProj_le_of_mem_consensusSubspace (Z ω)
        (consensusProj_mem_consensusSubspace (X ω))) 2
    have hsplit : ‖Z ω - consensusProj (X ω)‖ ^ 2 ≤
        2 * ‖X ω - consensusProj (X ω)‖ ^ 2 + 2 * γx ^ 2 * ‖gxTil (X ω) (Y ω) (ξ ω)‖ ^ 2 := by
      rw [show Z ω - consensusProj (X ω) =
          (X ω - consensusProj (X ω)) + (-(γx • gxTil (X ω) (Y ω) (ξ ω))) by dsimp only [Z]; abel]
      refine (norm_add_sq_le_two_mul_sp _ _).trans ?_
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hγx₀, mul_pow, mul_assoc]
    exact hproj_le.trans hsplit
  have hIZ : Integrable (fun ω ↦ ‖Z ω - consensusProj (Z ω)‖ ^ 2) P :=
    (hZ_L2.sub ((consensusProjCLM n Ex).comp_memLp' hZ_L2)).integrable_norm_pow (by decide)
  have hIgx := (hgx_L2.integrable_norm_pow (by decide)).const_mul (2 * γx ^ 2)
  have hint_Z : ∫ ω, ‖Z ω - consensusProj (Z ω)‖ ^ 2 ∂P ≤
      ∫ ω, (2 * ‖X ω - consensusProj (X ω)‖ ^ 2 + 2 * γx ^ 2 * ‖gxTil (X ω) (Y ω) (ξ ω)‖ ^ 2) ∂P :=
    integral_mono hIZ ((hdiffX_int.const_mul 2).add hIgx) fun ω ↦ by
      dsimp only [Pi.add_apply]; exact hpt_Z ω
  rw [integral_add (hdiffX_int.const_mul 2) hIgx, integral_const_mul, integral_const_mul] at hint_Z
  rw [stochOuterConsensusBound_apply]
  have h1 := mul_le_mul_of_nonneg_left hconsX zero_le_two
  have h2 := mul_le_mul_of_nonneg_left hgx_int_bnd (by positivity : 0 ≤ 2 * γx ^ 2)
  dsimp only [Lx_l] at h2
  exact (by linarith : ∫ ω, ‖Z ω - consensusProj (Z ω)‖ ^ 2 ∂P ≤ 2 * δ'x + 2 * γx ^ 2 *
    (3 * Gx_opt ^ 2 + 3 * (1 + (saddleStackedLipX Lxx Lxy Lyx μy / μx) ^ 2) * ΔxSq +
      (6 * saddleStackedLipX Lxx Lxy Lyx μy ^ 2 / μx) * ((n : ℝ) * gap_x0))).trans_eq (by ring)

end StochOuterStep
end OuterStepAndDrift

/-! ### 2. Stochastic MGDA Consensus Invariance and Main Convergence Theorem -/

section MainTheoremSPStoch

private lemma integrable_optGradY_aux_le {n : ℕ} [NeZero n] {Ex Ey Ω : Type*}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey} {μx μy ΔxSq gap_x0 Gy_opt : ℝ}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    {X : Ω → NetSpace n Ex} (hX2 : MemLp X 2 P)
    (hgap : ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
        sInf (Set.range (primalEnvelope (sumSaddle φ)))) ∂P ≤
      gap_x0 + ΔxSq / (2 * μx * (n : ℝ))) :
    Integrable (fun ω ↦ 2 * Gy_opt ^ 2 + 2 * saddleStackedLipY Lyx Lyy μy ^ 2 * (n : ℝ) *
        ((2 / μx) * (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
          sInf (Set.range (primalEnvelope (sumSaddle φ)))))) P ∧
      ∫ ω, (2 * Gy_opt ^ 2 + 2 * saddleStackedLipY Lyx Lyy μy ^ 2 * (n : ℝ) *
        ((2 / μx) * (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
          sInf (Set.range (primalEnvelope (sumSaddle φ)))))) ∂P ≤
        stochInnerOptGradSqBound n Lyx Lyy μx μy ΔxSq gap_x0 Gy_opt := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hμx_pos : 0 < μx := hPL.mux_pos
  have hL_env := hasLipschitzGrad_primalEnvelope_sumSaddle hS hPL
  have havgX2 : MemLp (fun ω ↦ netAvg (X ω)) 2 P := (netAvgCLM n Ex).comp_memLp' hX2
  have hIf : Integrable (fun ω ↦ 2 * saddleStackedLipY Lyx Lyy μy ^ 2 * (n : ℝ) *
      ((2 / μx) * (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
        sInf (Set.range (primalEnvelope (sumSaddle φ)))))) P :=
    (((integrable_comp_sub_of_memLp_two hL_env havgX2 _).const_mul (2 / μx)).const_mul _)
  refine ⟨(integrable_const _).add hIf, ?_⟩
  rw [integral_add (integrable_const _) hIf, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul]
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hgap (div_pos two_pos hμx_pos).le)
    (by positivity : 0 ≤ 2 * saddleStackedLipY Lyx Lyy μy ^ 2 * (n : ℝ))
  rw [stochInnerOptGradSqBound_apply]
  refine (add_le_add le_rfl hmul).trans_eq ?_
  have := hμx_pos.ne'; have := hn_pos.ne'; field_simp

/-- Joint outer/inner consensus-accuracy invariance (`L²` and `L¹`), uniform inner-gap bound, and
outer expected convergence rate of `mgdaIterStoch` under `commSteps` communication rounds. -/
theorem mgdaIterStoch_invariance_and_rate {n : ℕ} [NeZero n] {Ex Ey Ξx Ξy Ω : Type*}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
    [MeasurableSpace Ex] [BorelSpace Ex] [SecondCountableTopology Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
    [MeasurableSpace Ey] [BorelSpace Ey] [SecondCountableTopology Ey]
    [MeasurableSpace Ξx] [MeasurableSpace Ξy] [MeasurableSpace Ω]
    {P : Measure Ω} {Dx : Measure Ξx} {Dy : Measure Ξy} [IsProbabilityMeasure P]
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {μx μy δ σ δ'x δ'y γx γy εy Gx_opt Gy_opt : ℝ}
    {gxTil : NetSpace n Ex → NetSpace n Ey → Ξx → NetSpace n Ex}
    {gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey}
    {G : ℕ → SimpleGraph (Fin n)} {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {τ : ℕ} {lam : ℝ}
    {Ny : ℕ} {Tx : ℕ → ℕ} {Ty : ℕ → ℕ → ℕ}
    {X₀ : NetSpace n Ex} {Y₀ : NetSpace n Ey} {ξx : ℕ → Ω → Ξx} {ξy : ℕ → ℕ → Ω → Ξy}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    (hOracleX : IsBiasedGradOracle δ σ (Function.uncurry (stackedGradX gx)) Dx
      (Function.uncurry gxTil))
    (hOracleY : IsBiasedGradOracle δ σ (Function.uncurry (stackedGradY gy)) Dy
      (Function.uncurry gyTil))
    (hgxTil : StronglyMeasurable (Function.uncurry (Function.uncurry gxTil)))
    (hgyTil : StronglyMeasurable (Function.uncurry (Function.uncurry gyTil)))
    (hW : IsMixingMatrixSeq G W τ lam)
    (hδ'x : 0 < δ'x) (hδ'y : 0 < δ'y) (hεy : 0 < εy)
    (hγx₀ : 0 ≤ γx) (hγxL : γx ≤ (saddleEnvelopeLip Lxx Lxy Lyx μy)⁻¹)
    (hγy₀ : 0 < γy) (hγyL : γy ≤ (globalLip Lyy)⁻¹)
    (hX₀ : ‖X₀ - consensusProj X₀‖ ^ 2 ≤ δ'x) (hY₀ : ‖Y₀ - consensusProj Y₀‖ ^ 2 ≤ δ'y)
    (hGx_opt : ∀ xStar ∈ optSet (primalEnvelope (sumSaddle φ))
        (sInf (Set.range (primalEnvelope (sumSaddle φ)))),
      ∀ yStar : Ey, sumSaddle φ xStar yStar = sInf (Set.range (primalEnvelope (sumSaddle φ))) →
        ‖stackedGradX gx (consensusLift n xStar) (consensusLift n yStar)‖ ≤ Gx_opt)
    (hGy_opt : ∀ xStar ∈ optSet (primalEnvelope (sumSaddle φ))
        (sInf (Set.range (primalEnvelope (sumSaddle φ)))),
      ∀ yStar : Ey, sumSaddle φ xStar yStar = sInf (Set.range (primalEnvelope (sumSaddle φ))) →
        ‖stackedGradY gy (consensusLift n xStar) (consensusLift n yStar)‖ ≤ Gy_opt)
    (hξx_meas : ∀ k, Measurable (ξx k)) (hξy_meas : ∀ k j, Measurable (ξy k j))
    (hξx_law : ∀ k, Measure.map (ξx k) P = Dx) (hξy_law : ∀ k j, Measure.map (ξy k j) P = Dy)
    (h_indep : ProbabilityTheory.iIndepFun (mgdaJointNoise ξx ξy) P)
    (hNy : let f := primalEnvelope (sumSaddle φ); let fStar := sInf (Set.range f)
      let ΔySq := stochSaddleDeltaYSq Lyx Lyy δ σ δ'x δ'y
      let ΔxSq := stochSaddleDeltaXSq n Lxx Lxy μy δ σ δ'x δ'y εy ΔySq
      let gap_y := stochInnerGapBound n Lxx Lxy Lyx Lyy μx μy γx εy ΔxSq ΔySq
        (f (netAvg X₀) - fStar) (f (netAvg X₀) - sumSaddle φ (netAvg X₀) (netAvg Y₀))
      gradSteps γy⁻¹ μy gap_y εy ≤ Ny)
    (hdvdX : ∀ k : ℕ, τ ∣ Tx k) (hdvdY : ∀ k j : ℕ, τ ∣ Ty k j)
    (hTx : ∀ k : ℕ,
      let f := primalEnvelope (sumSaddle φ); let fStar := sInf (Set.range f)
      let ΔySq := stochSaddleDeltaYSq Lyx Lyy δ σ δ'x δ'y
      let ΔxSq := stochSaddleDeltaXSq n Lxx Lxy μy δ σ δ'x δ'y εy ΔySq
      commSteps τ lam
        (stochOuterConsensusBound n Lxx Lxy Lyx μx μy δ'x γx ΔxSq (f (netAvg X₀) - fStar) Gx_opt)
        δ'x ≤ Tx k)
    (hTy : ∀ k j : ℕ,
      let f := primalEnvelope (sumSaddle φ); let fStar := sInf (Set.range f)
      let ΔySq := stochSaddleDeltaYSq Lyx Lyy δ σ δ'x δ'y
      let ΔxSq := stochSaddleDeltaXSq n Lxx Lxy μy δ σ δ'x δ'y εy ΔySq
      commSteps τ lam
        (stochInnerConsensusBound n Lxx Lxy Lyx Lyy μx μy δ'y γx γy εy ΔxSq ΔySq
          (f (netAvg X₀) - fStar) (f (netAvg X₀) - sumSaddle φ (netAvg X₀) (netAvg Y₀)) Gy_opt)
        δ'y ≤ Ty k j) :
    let f := primalEnvelope (sumSaddle φ); let fStar := sInf (Set.range f)
    let ΔySq := stochSaddleDeltaYSq Lyx Lyy δ σ δ'x δ'y
    let ΔxSq := stochSaddleDeltaXSq n Lxx Lxy μy δ σ δ'x δ'y εy ΔySq
    let gap_x0 := f (netAvg X₀) - fStar
    let gap_y0 := f (netAvg X₀) - sumSaddle φ (netAvg X₀) (netAvg Y₀)
    let gap_y := stochInnerGapBound n Lxx Lxy Lyx Lyy μx μy γx εy ΔxSq ΔySq gap_x0 gap_y0
    let iter := mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy
    (∀ k : ℕ, ∫ ω, ‖(iter k ω).1 - consensusProj (iter k ω).1‖ ^ 2 ∂P ≤ δ'x) ∧
      (∀ k : ℕ, ∫ ω, ‖(iter k ω).2 - consensusProj (iter k ω).2‖ ^ 2 ∂P ≤ δ'y) ∧
      (∀ k : ℕ, ∫ ω, (f (netAvg (iter k ω).1) - fStar) ∂P ≤
        (1 - γx * μx) ^ k * gap_x0 + ΔxSq / (2 * μx * (n : ℝ))) ∧
      (∀ k : ℕ, ∫ ω, (f (netAvg (iter k ω).1) -
        sumSaddle φ (netAvg (iter k ω).1) (netAvg (iter k ω).2)) ∂P ≤ gap_y) := by
  intro f fStar ΔySq ΔxSq gap_x0 gap_y0 gap_y iter
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hμx_pos : 0 < μx := hPL.mux_pos
  have hμy_pos : 0 < μy := hPL.muy_pos
  have hS_sum := hS.isBlockSmooth_sumSaddle
  have hL_env : TauCeti.HasLipschitzGrad (saddleEnvelopeLip Lxx Lxy Lyx μy)
      (primalEnvelope (sumSaddle φ)) (primalEnvelopeGrad (sumSaddle φ) (sumGradX gx)) := by
    rw [saddleEnvelopeLip_apply]; exact hasLipschitzGrad_primalEnvelope_sumSaddle hS hPL
  have hPL_env := isPolyakLojasiewicz_primalEnvelope_sumSaddle hS hPL
  have hLyy_pos : 0 < globalLip Lyy := globalLip_pos fun i ↦ (hS i).2.2.2.1
  have hLx_pos : 0 < saddleEnvelopeLip Lxx Lxy Lyx μy := by
    have := globalLip_pos fun i ↦ (hS i).1; have := globalLip_nonneg fun i ↦ (hS i).2.1.le
    have := globalLip_nonneg fun i ↦ (hS i).2.2.1.le
    rw [saddleEnvelopeLip_apply]; positivity
  have hΔy_nn : 0 ≤ ΔySq := stochSaddleDeltaYSq_nonneg hδ'x.le hδ'y.le
  have hΔx_nn : 0 ≤ ΔxSq :=
    stochSaddleDeltaXSq_nonneg hδ'x.le hδ'y.le hεy.le hμy_pos hΔy_nn
  have hgap_x0_nn : 0 ≤ gap_x0 := hPL_env.sub_nonneg (netAvg X₀)
  have hgap_y0_nn : 0 ≤ gap_y0 := sub_nonneg.2 (le_primalEnvelope hPL (netAvg X₀) (netAvg Y₀))
  have hmLp_outer := memLp_mgdaIterStoch W γx γy Ny Tx Ty X₀ Y₀ hS hOracleX hOracleY hgxTil hgyTil
    hξx_meas hξy_meas hξx_law hξy_law h_indep
  have hinv : ∀ k : ℕ,
      ∫ ω, ‖(iter k ω).1 - consensusProj (iter k ω).1‖ ^ 2 ∂P ≤ δ'x ∧
      ∫ ω, ‖(iter k ω).2 - consensusProj (iter k ω).2‖ ^ 2 ∂P ≤ δ'y ∧
      ∫ ω, (f (netAvg (iter k ω).1) - fStar) ∂P ≤
        (1 - γx * μx) ^ k * gap_x0 + ΔxSq / (2 * μx * (n : ℝ)) ∧
      ∫ ω, (f (netAvg (iter k ω).1) -
        sumSaddle φ (netAvg (iter k ω).1) (netAvg (iter k ω).2)) ∂P ≤ gap_y := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [iter, mgdaIterStoch_zero, integral_const, probReal_univ, one_smul] using hX₀
      · simpa only [iter, mgdaIterStoch_zero, integral_const, probReal_univ, one_smul] using hY₀
      · simp only [iter, mgdaIterStoch_zero, integral_const, probReal_univ, one_smul, pow_zero,
          one_mul]
        linarith [show 0 ≤ ΔxSq / (2 * μx * (n : ℝ)) by positivity]
      · simp only [iter, mgdaIterStoch_zero, integral_const, probReal_univ, one_smul]
        dsimp only [gap_y]; rw [stochInnerGapBound_apply]; exact le_max_left _ _
    | succ k ih =>
      obtain ⟨hXk_cons, hYk_cons, hfxk_rate, hgap_yk⟩ := ih
      set Xk : Ω → NetSpace n Ex := fun ω ↦ (iter k ω).1
      set Yk : Ω → NetSpace n Ey := fun ω ↦ (iter k ω).2
      have hk_meas := measurable_mgdaIterStoch W γx γy Ny Tx Ty X₀ Y₀ hgxTil hgyTil hξx_meas
        hξy_meas k
      have hXk_m : Measurable Xk := measurable_fst.comp hk_meas
      have hYk_m : Measurable Yk := measurable_snd.comp hk_meas
      have hXk2 : MemLp Xk 2 P := (hmLp_outer.1 k).1
      have hYk2 : MemLp Yk 2 P := (hmLp_outer.1 k).2
      have hfxk_gap : ∫ ω, (f (netAvg (Xk ω)) - fStar) ∂P ≤
          gap_x0 + ΔxSq / (2 * μx * (n : ℝ)) := by
        have hself := pow_one_sub_mul_sub_le_self_sp hL_env hLx_pos hPL_env hγx₀ hγxL
          (netAvg X₀) k
        linarith
      let B : Ω → ℝ := fun ω ↦ 2 * Gy_opt ^ 2 + 2 * saddleStackedLipY Lyx Lyy μy ^ 2 * (n : ℝ) *
        ((2 / μx) * (f (netAvg (Xk ω)) - fStar))
      obtain ⟨hB_int, hB_le⟩ := integrable_optGradY_aux_le hS hPL hXk2 hfxk_gap
      have hB_pt : ∀ ω (yStar : Ey), sumSaddle φ (netAvg (Xk ω)) yStar = f (netAvg (Xk ω)) →
          ‖stackedGradY gy (consensusProj (Xk ω)) (consensusLift n yStar)‖ ^ 2 ≤ B ω :=
        fun ω yStar hyStar ↦ by
          rw [consensusProj_def]; exact norm_stackedGradY_opt_sq_le hS hPL hGy_opt hyStar
      have hTy_k : ∀ j : ℕ, commSteps τ lam
          (6 * γy ^ 2 * stochInnerOptGradSqBound n Lyx Lyy μx μy ΔxSq gap_x0 Gy_opt + 2 * δ'y +
            6 * γy ^ 2 * (1 + (localLip Lyy / μy) ^ 2) * ΔySq +
            (12 * γy ^ 2 * localLip Lyy ^ 2 / μy) * ((n : ℝ) * gap_y)) δ'y ≤ Ty k j := by
        intro j
        have heq : 6 * γy ^ 2 * stochInnerOptGradSqBound n Lyx Lyy μx μy ΔxSq gap_x0 Gy_opt +
            2 * δ'y + 6 * γy ^ 2 * (1 + (localLip Lyy / μy) ^ 2) * ΔySq +
            (12 * γy ^ 2 * localLip Lyy ^ 2 / μy) * ((n : ℝ) * gap_y) =
            stochInnerConsensusBound n Lxx Lxy Lyx Lyy μx μy δ'y γx γy εy ΔxSq ΔySq
              gap_x0 gap_y0 Gy_opt := by rw [stochInnerConsensusBound_apply]
        rw [heq]; exact hTy k j
      obtain ⟨hY'_cons_all, _, hY'_rate_all⟩ := mgdaInnerStoch_invariance_and_rate
        (mgdaOuterClock Ny Tx Ty k) hS hPL hOracleY hgyTil hW hδ'x.le hδ'y hγy₀.le hγyL
        hXk_m hYk_m hXk2 hYk2 (hξy_meas k) (hξy_law k)
        (fun j ↦ indepFun_mgdaInnerStoch_at W γx γy Ny Tx Ty X₀ Y₀ hgxTil hgyTil hξx_meas
          hξy_meas h_indep k j)
        hXk_cons hYk_cons hgap_yk hB_int hB_le hB_pt (hdvdY k) hTy_k
      set Y' : Ω → NetSpace n Ey := fun ω ↦ (iter (k + 1) ω).2
      have hY'_eq : ∀ ω, mgdaInnerStoch W gyTil γy (Ty k) (mgdaOuterClock Ny Tx Ty k)
          Xk Yk (ξy k) Ny ω = Y' ω := fun ω ↦ by dsimp only [Y', iter]; rw [mgdaIterStoch_succ]
      have hY'_cons : ∫ ω, ‖Y' ω - consensusProj (Y' ω)‖ ^ 2 ∂P ≤ δ'y := by
        simpa only [hY'_eq] using hY'_cons_all Ny
      have hY'_gap : ∫ ω, (f (netAvg (Xk ω)) -
          sumSaddle φ (netAvg (Xk ω)) (netAvg (Y' ω))) ∂P ≤ εy + ΔySq / (2 * μy * (n : ℝ)) := by
        by_cases hne_y : ∃ x y, -sumSaddle φ x y ≠ -f x
        · obtain ⟨x₀, y₀, hne_xy⟩ := hne_y
          obtain ⟨yStar, hyStar⟩ := hPL.primalArgmax_nonempty hS_sum x₀
          have hμyL := mu_le_of_hasLipschitzGrad_of_isPolyakLojasiewicz
            (hS_sum.hasLipschitzGrad_neg_snd x₀) (hPL.isPolyakLojasiewicz_neg_snd hS_sum x₀)
            hyStar ⟨y₀, hne_xy⟩
          have hLyy_γy : globalLip Lyy * γy ≤ 1 :=
            (mul_le_mul_of_nonneg_left hγyL hLyy_pos.le).trans_eq (mul_inv_cancel₀ hLyy_pos.ne')
          have hLyy_inv : globalLip Lyy ≤ γy⁻¹ := by
            have hm := mul_le_mul_of_nonneg_right hLyy_γy (inv_pos.mpr hγy₀).le
            rwa [one_mul, mul_inv_cancel_right₀ hγy₀.ne'] at hm
          have hdecay := pow_one_sub_div_mul_le_of_gradSteps_le (inv_pos.mpr hγy₀) hμy_pos
            (hμyL.trans hLyy_inv) (stochInnerGapBound_nonneg hgap_y0_nn) hεy hNy
          rw [div_inv_eq_mul, mul_comm μy γy] at hdecay
          have h1_nn : 0 ≤ 1 - γy * μy := by
            have hγμ : γy * μy ≤ (globalLip Lyy)⁻¹ * globalLip Lyy :=
              mul_le_mul hγyL hμyL hμy_pos.le (inv_pos.mpr hLyy_pos).le
            rw [inv_mul_cancel₀ hLyy_pos.ne'] at hγμ; linarith
          have hrate_Ny := hY'_rate_all Ny
          simp_rw [hY'_eq] at hrate_Ny
          have hgap0_mul : (1 - γy * μy) ^ Ny * ∫ ω, (f (netAvg (Xk ω)) -
              sumSaddle φ (netAvg (Xk ω)) (netAvg (Yk ω))) ∂P ≤ (1 - γy * μy) ^ Ny * gap_y :=
            mul_le_mul_of_nonneg_left hgap_yk (pow_nonneg h1_nn Ny)
          linarith
        · push Not at hne_y
          have hzero : ∫ ω, (f (netAvg (Xk ω)) -
              sumSaddle φ (netAvg (Xk ω)) (netAvg (Y' ω))) ∂P = 0 := by
            simp_rw [show ∀ ω, f (netAvg (Xk ω)) -
                sumSaddle φ (netAvg (Xk ω)) (netAvg (Y' ω)) = 0 from
              fun ω ↦ by linarith [hne_y (netAvg (Xk ω)) (netAvg (Y' ω))]]
            exact integral_zero _ _
          rw [hzero]; positivity
      have hY'_m : Measurable Y' := measurable_snd.comp
        (measurable_mgdaIterStoch W γx γy Ny Tx Ty X₀ Y₀ hgxTil hgyTil hξx_meas hξy_meas (k + 1))
      have hY'2 : MemLp Y' 2 P := (hmLp_outer.1 (k + 1)).2
      have hind_outer := indepFun_mgdaOuterStoch W γx γy Ny Tx Ty X₀ Y₀ hgxTil hgyTil hξx_meas
        hξy_meas h_indep k
      have hind_outer' : ProbabilityTheory.IndepFun (fun ω ↦ (Xk ω, Y' ω)) (ξx k) P := by
        rw [show (fun ω ↦ (Xk ω, Y' ω)) = fun ω ↦ (Xk ω, mgdaInnerStoch W gyTil γy (Ty k)
            (mgdaOuterClock Ny Tx Ty k) Xk Yk (ξy k) Ny ω) from
          funext fun ω ↦ Prod.ext rfl (hY'_eq ω).symm]
        exact hind_outer
      set Xnext : Ω → NetSpace n Ex := fun ω ↦ (iter (k + 1) ω).1
      have hXnext2 : MemLp Xnext 2 P := (hmLp_outer.1 (k + 1)).1
      obtain ⟨houter_step, hdisp_sq⟩ := stoch_outer_pl_step_and_displacement_le
        (XNext := Xnext) hS hPL hOracleX hgxTil hγx₀ hγxL hXk_m hY'_m hXk2 hY'2
        (hξx_meas k) (hξx_law k) hind_outer' hδ'x.le hδ'y.le hεy.le hΔy_nn hXk_cons hY'_cons
        hY'_gap (fun ω ↦ netAvg_mgdaIterStoch_fst_succ hW.one_vecMul gxTil gyTil γx γy Ny Tx Ty
          X₀ Y₀ ξx ξy k ω)
      have hfx_next_rate : ∫ ω, (f (netAvg (Xnext ω)) - fStar) ∂P ≤
          (1 - γx * μx) ^ (k + 1) * gap_x0 + ΔxSq / (2 * μx * (n : ℝ)) := by
        by_cases hne_x : ∃ x : Ex, f x ≠ fStar
        · obtain ⟨xStar, hxStar⟩ := optSet_nonempty hL_env hPL_env
          have hμxL := mu_le_of_hasLipschitzGrad_of_isPolyakLojasiewicz hL_env hPL_env hxStar hne_x
          have h1_nn : 0 ≤ 1 - γx * μx := by
            have hγμ : γx * μx ≤ (saddleEnvelopeLip Lxx Lxy Lyx μy)⁻¹ *
                saddleEnvelopeLip Lxx Lxy Lyx μy :=
              mul_le_mul hγxL hμxL hμx_pos.le (inv_pos.mpr hLx_pos).le
            rw [inv_mul_cancel₀ hLx_pos.ne'] at hγμ; linarith
          have hfp : (1 - γx * μx) * (ΔxSq / (2 * μx * (n : ℝ))) + (γx / 2) * (ΔxSq / (n : ℝ)) =
              ΔxSq / (2 * μx * (n : ℝ)) := by
            have := hμx_pos.ne'; have := hn_pos.ne'; field_simp; ring
          have hmul := mul_le_mul_of_nonneg_left hfxk_rate h1_nn
          have halg : (1 - γx * μx) ^ (k + 1) * gap_x0 + ΔxSq / (2 * μx * (n : ℝ)) =
              (1 - γx * μx) * ((1 - γx * μx) ^ k * gap_x0 + ΔxSq / (2 * μx * (n : ℝ))) +
                (γx / 2) * (ΔxSq / (n : ℝ)) := by
            rw [mul_add, ← mul_assoc, ← pow_succ', add_assoc, hfp]
          linarith
        · push Not at hne_x
          have hzero : ∫ ω, (f (netAvg (Xnext ω)) - fStar) ∂P = 0 := by
            simp_rw [show ∀ ω, f (netAvg (Xnext ω)) - fStar = 0 from fun ω ↦ by
              simp [hne_x (netAvg (Xnext ω))]]
            exact integral_zero _ _
          have hgap0_z : gap_x0 = 0 := by dsimp [gap_x0]; simp [hne_x (netAvg X₀)]
          rw [hzero, hgap0_z, mul_zero, zero_add]; positivity
      have hdisp_bnd : ∫ ω, ‖netAvg (Xnext ω) - netAvg (Xk ω)‖ ^ 2 ∂P ≤
          2 * γx ^ 2 * (2 * saddleEnvelopeLip Lxx Lxy Lyx μy *
            (gap_x0 + ΔxSq / (2 * μx * (n : ℝ))) + ΔxSq / (n : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hfxk_gap (mul_nonneg zero_le_two hLx_pos.le)
        exact hdisp_sq.trans (mul_le_mul_of_nonneg_left
          (add_le_add h1 (le_rfl : ΔxSq / (n : ℝ) ≤ _)) (by positivity : 0 ≤ 2 * γx ^ 2))
      have hgap_next : ∫ ω, (f (netAvg (Xnext ω)) -
          sumSaddle φ (netAvg (Xnext ω)) (netAvg (Y' ω))) ∂P ≤ gap_y :=
        integral_inner_gap_drift_le hS hPL ((netAvgCLM n Ex).comp_memLp' hXk2)
          ((netAvgCLM n Ex).comp_memLp' hXnext2) ((netAvgCLM n Ey).comp_memLp' hY'2)
          hY'_gap hdisp_bnd
      obtain ⟨hZ_L2, hZ_sq⟩ := integral_norm_outer_preStep_sub_consensusProj_sq_le hS hPL hOracleX
        hgxTil hγx₀ hXk_m hY'_m hXk2 hY'2 (hξx_meas k) (hξx_law k) hind_outer'
        hδ'x.le hδ'y.le hGx_opt hXk_cons hY'_cons hfxk_gap hY'_gap
      have hZ_eq : (fun ω ↦ Xk ω - γx • gxTil (Xk ω) (Y' ω) (ξx k ω)) =
          mgdaOuterStochPreStep W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k := by
        ext ω; rw [mgdaOuterStochPreStep_apply]; dsimp only; rw [hY'_eq]
      rw [hZ_eq] at hZ_L2 hZ_sq
      have hZk_int := (hZ_L2.sub ((consensusProjCLM n Ex).comp_memLp' hZ_L2)).integrable_norm_pow
        (by decide)
      have heq_Xnext : (fun ω ↦ ‖Xnext ω - consensusProj (Xnext ω)‖ ^ 2) = fun ω ↦
          ‖consensusRun W (mgdaOuterClock Ny Tx Ty k + commClock (Ty k) Ny) (Tx k)
              (mgdaOuterStochPreStep W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω) -
            consensusProj (mgdaOuterStochPreStep W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀
              ξx ξy k ω)‖ ^ 2 := by
        ext ω; dsimp only [Xnext, iter]
        rw [mgdaIterStoch_fst_succ_eq_preStep, consensusProj_consensusRun hW.one_vecMul]
      have hX_next_cons : ∫ ω, ‖Xnext ω - consensusProj (Xnext ω)‖ ^ 2 ∂P ≤ δ'x := by
        rw [heq_Xnext]
        exact hW.integral_norm_consensusRun_sub_consensusProj_sq_le_of_commSteps_le
          (mgdaOuterClock Ny Tx Ty k + commClock (Ty k) Ny) hδ'x (hdvdX k) (hTx k)
          hZ_L2.aestronglyMeasurable hZk_int hZ_sq
      exact ⟨hX_next_cons, hY'_cons, hfx_next_rate, hgap_next⟩
  exact ⟨fun k ↦ (hinv k).1, fun k ↦ (hinv k).2.1, fun k ↦ (hinv k).2.2.1, fun k ↦ (hinv k).2.2.2⟩

/-- **Main Stochastic Decentralized MGDA Convergence Theorem:** under local block smoothness,
two-sided Polyak–Łojasiewicz conditions, independent inner and outer `(δ, σ²)`-biased stochastic
gradient oracles, and a time-varying mixing sequence `W`, multi-step gradient descent ascent with
repaired envelope smoothness `Lx`, uniform inner-gap drift bound `stochInnerGapBound`, uniform
consensus bounds `D_X` and `D_Y`, and final stochastic inner-loop polish at `X^{Nx}` satisfies both
expected primal and dual accuracy and expected `L²`/`L¹` consensus guarantees. -/
theorem theorem_main_theorem_sp_stoch {n : ℕ} [NeZero n] {Ex Ey Ξx Ξy Ω : Type*}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
    [MeasurableSpace Ex] [BorelSpace Ex] [SecondCountableTopology Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
    [MeasurableSpace Ey] [BorelSpace Ey] [SecondCountableTopology Ey]
    [MeasurableSpace Ξx] [MeasurableSpace Ξy] [MeasurableSpace Ω]
    {P : Measure Ω} {Dx : Measure Ξx} {Dy : Measure Ξy} [IsProbabilityMeasure P]
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {μx μy δ σ δ'x δ'y εx εy Gx_opt Gy_opt : ℝ}
    {gxTil : NetSpace n Ex → NetSpace n Ey → Ξx → NetSpace n Ex}
    {gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey}
    {G : ℕ → SimpleGraph (Fin n)} {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {τ : ℕ} {lam : ℝ}
    {X₀ : NetSpace n Ex} {Y₀ : NetSpace n Ey} {ξx : ℕ → Ω → Ξx} {ξy : ℕ → ℕ → Ω → Ξy}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    (hOracleX : IsBiasedGradOracle δ σ (Function.uncurry (stackedGradX gx)) Dx
      (Function.uncurry gxTil))
    (hOracleY : IsBiasedGradOracle δ σ (Function.uncurry (stackedGradY gy)) Dy
      (Function.uncurry gyTil))
    (hgxTil : StronglyMeasurable (Function.uncurry (Function.uncurry gxTil)))
    (hgyTil : StronglyMeasurable (Function.uncurry (Function.uncurry gyTil)))
    (hW : IsMixingMatrixSeq G W τ lam)
    (hδ'x : 0 < δ'x) (hδ'y : 0 < δ'y) (hεx : 0 < εx) (hεy : 0 < εy)
    (hX₀ : X₀ ∈ consensusSubspace n Ex) (hY₀ : Y₀ ∈ consensusSubspace n Ey)
    (hGx_opt : ∀ xStar ∈ optSet (primalEnvelope (sumSaddle φ))
        (sInf (Set.range (primalEnvelope (sumSaddle φ)))),
      ∀ yStar : Ey, sumSaddle φ xStar yStar = sInf (Set.range (primalEnvelope (sumSaddle φ))) →
        ‖stackedGradX gx (consensusLift n xStar) (consensusLift n yStar)‖ ≤ Gx_opt)
    (hGy_opt : ∀ xStar ∈ optSet (primalEnvelope (sumSaddle φ))
        (sInf (Set.range (primalEnvelope (sumSaddle φ)))),
      ∀ yStar : Ey, sumSaddle φ xStar yStar = sInf (Set.range (primalEnvelope (sumSaddle φ))) →
        ‖stackedGradY gy (consensusLift n xStar) (consensusLift n yStar)‖ ≤ Gy_opt)
    (hξx_meas : ∀ k, Measurable (ξx k)) (hξy_meas : ∀ k j, Measurable (ξy k j))
    (hξx_law : ∀ k, Measure.map (ξx k) P = Dx) (hξy_law : ∀ k j, Measure.map (ξy k j) P = Dy)
    (h_indep : ProbabilityTheory.iIndepFun (mgdaJointNoise ξx ξy) P) :
    let f := primalEnvelope (sumSaddle φ); let fStar := sInf (Set.range f)
    let Lx := saddleEnvelopeLip Lxx Lxy Lyx μy; let γx := Lx⁻¹; let γy := (globalLip Lyy)⁻¹
    let ΔySq := stochSaddleDeltaYSq Lyx Lyy δ σ δ'x δ'y
    let ΔxSq := stochSaddleDeltaXSq n Lxx Lxy μy δ σ δ'x δ'y εy ΔySq
    let gap_x0 := f (netAvg X₀) - fStar
    let gap_y0 := f (netAvg X₀) - sumSaddle φ (netAvg X₀) (netAvg Y₀)
    let gap_y := stochInnerGapBound n Lxx Lxy Lyx Lyy μx μy γx εy ΔxSq ΔySq gap_x0 gap_y0
    let D_Y := stochInnerConsensusBound n Lxx Lxy Lyx Lyy μx μy δ'y γx γy εy ΔxSq ΔySq
      gap_x0 gap_y0 Gy_opt
    let D_X := stochOuterConsensusBound n Lxx Lxy Lyx μx μy δ'x γx ΔxSq gap_x0 Gx_opt
    let Nx := gradSteps Lx μx gap_x0 εx; let Ny := gradSteps (globalLip Lyy) μy gap_y εy
    let Tx := commSteps τ lam D_X δ'x; let Ty := commSteps τ lam D_Y δ'y
    let iter := mgdaIterStoch W gxTil gyTil γx γy Ny (fun _ ↦ Tx) (fun _ _ ↦ Ty) X₀ Y₀ ξx ξy
    let X_out : Ω → NetSpace n Ex := fun ω ↦ (iter Nx ω).1
    let Y_out : Ω → NetSpace n Ey :=
      mgdaFinalDualStoch W gxTil gyTil γx γy Nx Ny (fun _ ↦ Tx) (fun _ _ ↦ Ty) X₀ Y₀ ξx ξy
    (∫ ω, (f (netAvg (X_out ω)) - fStar) ∂P ≤ εx + ΔxSq / (2 * μx * (n : ℝ)) ∧
      ∫ ω, ‖X_out ω - consensusProj (X_out ω)‖ ^ 2 ∂P ≤ δ'x ∧
      ∫ ω, ‖X_out ω - consensusProj (X_out ω)‖ ∂P ≤ Real.sqrt δ'x) ∧
    (∫ ω, (f (netAvg (X_out ω)) - sumSaddle φ (netAvg (X_out ω)) (netAvg (Y_out ω))) ∂P ≤
      εy + ΔySq / (2 * μy * (n : ℝ)) ∧
      ∫ ω, ‖Y_out ω - consensusProj (Y_out ω)‖ ^ 2 ∂P ≤ δ'y ∧
      ∫ ω, ‖Y_out ω - consensusProj (Y_out ω)‖ ∂P ≤ Real.sqrt δ'y) := by
  intro f fStar Lx γx γy ΔySq ΔxSq gap_x0 gap_y0 gap_y D_Y D_X Nx Ny Tx Ty iter X_out Y_out
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hμx_pos : 0 < μx := hPL.mux_pos
  have hμy_pos : 0 < μy := hPL.muy_pos
  have hS_sum := hS.isBlockSmooth_sumSaddle
  have hL_env : TauCeti.HasLipschitzGrad Lx f (primalEnvelopeGrad (sumSaddle φ) (sumGradX gx)) := by
    dsimp only [Lx]; rw [saddleEnvelopeLip_apply]
    exact hasLipschitzGrad_primalEnvelope_sumSaddle hS hPL
  have hPL_env := isPolyakLojasiewicz_primalEnvelope_sumSaddle hS hPL
  have hLyy_pos : 0 < globalLip Lyy := globalLip_pos fun i ↦ (hS i).2.2.2.1
  have hLx_pos : 0 < Lx := by
    have := globalLip_pos fun i ↦ (hS i).1; have := globalLip_nonneg fun i ↦ (hS i).2.1.le
    have := globalLip_nonneg fun i ↦ (hS i).2.2.1.le
    dsimp only [Lx]; rw [saddleEnvelopeLip_apply]; positivity
  have hΔy_nn : 0 ≤ ΔySq := stochSaddleDeltaYSq_nonneg hδ'x.le hδ'y.le
  have hΔx_nn : 0 ≤ ΔxSq :=
    stochSaddleDeltaXSq_nonneg hδ'x.le hδ'y.le hεy.le hμy_pos hΔy_nn
  have hgap_x0_nn : 0 ≤ gap_x0 := hPL_env.sub_nonneg (netAvg X₀)
  have hgap_y0_nn : 0 ≤ gap_y0 := sub_nonneg.2 (le_primalEnvelope hPL (netAvg X₀) (netAvg Y₀))
  have hX₀_sq : ‖X₀ - consensusProj X₀‖ ^ 2 ≤ δ'x := by
    rw [mem_consensusSubspace_iff.mp hX₀, sub_self, norm_zero, sq, zero_mul]; exact hδ'x.le
  have hY₀_sq : ‖Y₀ - consensusProj Y₀‖ ^ 2 ≤ δ'y := by
    rw [mem_consensusSubspace_iff.mp hY₀, sub_self, norm_zero, sq, zero_mul]; exact hδ'y.le
  have hNy_inv : gradSteps γy⁻¹ μy gap_y εy ≤ Ny := by
    dsimp only [γy]; rw [inv_inv]
  obtain ⟨hconsX_all, hconsY_all, hrate_all, hgapY_all⟩ := mgdaIterStoch_invariance_and_rate
    hS hPL hOracleX hOracleY hgxTil hgyTil hW hδ'x hδ'y hεy (inv_pos.mpr hLx_pos).le le_rfl
    (inv_pos.mpr hLyy_pos) le_rfl hX₀_sq hY₀_sq hGx_opt hGy_opt hξx_meas hξy_meas hξx_law hξy_law
    h_indep hNy_inv (fun _ ↦ dvd_commSteps τ lam D_X δ'x) (fun _ _ ↦ dvd_commSteps τ lam D_Y δ'y)
    (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
  have hmLp := memLp_mgdaIterStoch W γx γy Ny (fun _ ↦ Tx) (fun _ _ ↦ Ty) X₀ Y₀
    hS hOracleX hOracleY hgxTil hgyTil hξx_meas hξy_meas hξx_law hξy_law h_indep
  have hXout_L2 : MemLp X_out 2 P := (hmLp.1 Nx).1
  have hXout_cons_sq : ∫ ω, ‖X_out ω - consensusProj (X_out ω)‖ ^ 2 ∂P ≤ δ'x := hconsX_all Nx
  have hXout_cons_l1 := integral_norm_le_sqrt_of_sq_le_sp hδ'x
    (hXout_L2.sub ((consensusProjCLM n Ex).comp_memLp' hXout_L2)) hXout_cons_sq
  have hprimal_out : ∫ ω, (f (netAvg (X_out ω)) - fStar) ∂P ≤ εx + ΔxSq / (2 * μx * (n : ℝ)) := by
    have hrate_N := hrate_all Nx; rw [inv_mul_eq_div Lx μx] at hrate_N
    have hdecay : (1 - μx / Lx) ^ Nx * gap_x0 ≤ εx := by
      by_cases hne_x : ∃ x : Ex, f x ≠ fStar
      · obtain ⟨xStar, hxStar⟩ := optSet_nonempty hL_env hPL_env
        exact pow_one_sub_div_mul_le_of_gradSteps_le hLx_pos hμx_pos
          (mu_le_of_hasLipschitzGrad_of_isPolyakLojasiewicz hL_env hPL_env hxStar hne_x)
          hgap_x0_nn hεx le_rfl
      · push Not at hne_x
        rw [show gap_x0 = 0 by dsimp [gap_x0]; simp [hne_x (netAvg X₀)], mul_zero]; exact hεx.le
    linarith
  have hXN_m := measurable_mgdaIterStoch W γx γy Ny (fun _ ↦ Tx) (fun _ _ ↦ Ty) X₀ Y₀
    hgxTil hgyTil hξx_meas hξy_meas Nx
  have hfxN_gap : ∫ ω, (f (netAvg (X_out ω)) - fStar) ∂P ≤ gap_x0 + ΔxSq / (2 * μx * (n : ℝ)) := by
    have hself := pow_one_sub_mul_sub_le_self_sp hL_env hLx_pos hPL_env
      (inv_pos.mpr hLx_pos).le le_rfl (netAvg X₀) Nx
    linarith [hrate_all Nx]
  let B : Ω → ℝ := fun ω ↦ 2 * Gy_opt ^ 2 + 2 * saddleStackedLipY Lyx Lyy μy ^ 2 * (n : ℝ) *
    ((2 / μx) * (f (netAvg (X_out ω)) - fStar))
  obtain ⟨hB_int, hB_le⟩ := integrable_optGradY_aux_le hS hPL hXout_L2 hfxN_gap
  have hB_pt : ∀ ω (yStar : Ey), sumSaddle φ (netAvg (X_out ω)) yStar = f (netAvg (X_out ω)) →
      ‖stackedGradY gy (consensusProj (X_out ω)) (consensusLift n yStar)‖ ^ 2 ≤ B ω :=
    fun ω yStar hyStar ↦ by
      rw [consensusProj_def]; exact norm_stackedGradY_opt_sq_le hS hPL hGy_opt hyStar
  have hTy_final : ∀ j : ℕ, commSteps τ lam
      (6 * γy ^ 2 * stochInnerOptGradSqBound n Lyx Lyy μx μy ΔxSq gap_x0 Gy_opt + 2 * δ'y +
        6 * γy ^ 2 * (1 + (localLip Lyy / μy) ^ 2) * ΔySq +
        (12 * γy ^ 2 * localLip Lyy ^ 2 / μy) * ((n : ℝ) * gap_y)) δ'y ≤ Ty := fun _ ↦ by
    have heq : 6 * γy ^ 2 * stochInnerOptGradSqBound n Lyx Lyy μx μy ΔxSq gap_x0 Gy_opt +
        2 * δ'y + 6 * γy ^ 2 * (1 + (localLip Lyy / μy) ^ 2) * ΔySq +
        (12 * γy ^ 2 * localLip Lyy ^ 2 / μy) * ((n : ℝ) * gap_y) = D_Y := by
      dsimp only [D_Y]; rw [stochInnerConsensusBound_apply]
    rw [heq]
  obtain ⟨hYf_cons_sq, hYf_cons_l1, hYf_rate⟩ := mgdaInnerStoch_invariance_and_rate
    (γy := γy) (X := X_out) (Y₀ := fun ω' ↦ (iter Nx ω').2)
    (mgdaOuterClock Ny (fun _ ↦ Tx) (fun _ _ ↦ Ty) Nx) hS hPL hOracleY hgyTil hW
    hδ'x.le hδ'y (inv_pos.mpr hLyy_pos).le le_rfl (measurable_fst.comp hXN_m)
    (measurable_snd.comp hXN_m) (hmLp.1 Nx).1 (hmLp.1 Nx).2 (hξy_meas Nx) (hξy_law Nx)
    (fun j ↦ indepFun_mgdaInnerStoch_at W γx γy Ny (fun _ ↦ Tx) (fun _ _ ↦ Ty) X₀ Y₀ hgxTil
      hgyTil hξx_meas hξy_meas h_indep Nx j)
    (hconsX_all Nx) (hconsY_all Nx) (hgapY_all Nx) hB_int hB_le hB_pt
    (fun _ ↦ dvd_commSteps τ lam D_Y δ'y) hTy_final
  have hYout_eq : ∀ ω, mgdaInnerStoch W gyTil γy (fun _ ↦ Ty)
      (mgdaOuterClock Ny (fun _ ↦ Tx) (fun _ _ ↦ Ty) Nx) X_out
      (fun ω' ↦ (iter Nx ω').2) (ξy Nx) Ny ω = Y_out ω := fun ω ↦ by
    dsimp only [Y_out]; rw [mgdaFinalDualStoch_def]
  have hYout_gap : ∫ ω, (f (netAvg (X_out ω)) -
      sumSaddle φ (netAvg (X_out ω)) (netAvg (Y_out ω))) ∂P ≤ εy + ΔySq / (2 * μy * (n : ℝ)) := by
    by_cases hne_y : ∃ x y, -sumSaddle φ x y ≠ -f x
    · obtain ⟨x₀, y₀, hne_xy⟩ := hne_y
      obtain ⟨yStar, hyStar⟩ := hPL.primalArgmax_nonempty hS_sum x₀
      have hμyL := mu_le_of_hasLipschitzGrad_of_isPolyakLojasiewicz
        (hS_sum.hasLipschitzGrad_neg_snd x₀) (hPL.isPolyakLojasiewicz_neg_snd hS_sum x₀)
        hyStar ⟨y₀, hne_xy⟩
      have h1_nn : 0 ≤ 1 - μy / globalLip Lyy := sub_nonneg.2 ((div_le_one hLyy_pos).2 hμyL)
      have hrate_Ny := hYf_rate Ny; simp_rw [hYout_eq] at hrate_Ny
      dsimp only [γy] at hrate_Ny; rw [inv_mul_eq_div (globalLip Lyy) μy] at hrate_Ny
      have hdecay : (1 - μy / globalLip Lyy) ^ Ny * gap_y ≤ εy :=
        pow_one_sub_div_mul_le_of_gradSteps_le hLyy_pos hμy_pos hμyL
          (stochInnerGapBound_nonneg hgap_y0_nn) hεy le_rfl
      have hmul := mul_le_mul_of_nonneg_left (hgapY_all Nx) (pow_nonneg h1_nn Ny)
      linarith
    · push Not at hne_y
      have hzero : ∫ ω, (f (netAvg (X_out ω)) -
          sumSaddle φ (netAvg (X_out ω)) (netAvg (Y_out ω))) ∂P = 0 := by
        simp_rw [show ∀ ω, f (netAvg (X_out ω)) -
            sumSaddle φ (netAvg (X_out ω)) (netAvg (Y_out ω)) = 0 from
          fun ω ↦ by linarith [hne_y (netAvg (X_out ω)) (netAvg (Y_out ω))]]
        exact integral_zero _ _
      rw [hzero]; positivity
  exact ⟨⟨hprimal_out, hXout_cons_sq, hXout_cons_l1⟩,
    ⟨hYout_gap, by simpa only [hYout_eq] using hYf_cons_sq Ny,
      by simpa only [hYout_eq] using hYf_cons_l1 Ny⟩⟩

end MainTheoremSPStoch

/-! ### 3. Remarks 4–5 and Joint Stochastic End-to-End Witness -/

section RemarksAndWitness

/-- Under identical `(Lx, μx, gap_x0, εx)` tolerances, the stochastic outer gradient evaluation
count `gradSteps` matches the deterministic outer count. -/
theorem stoch_outer_grad_count_eq_det {n : ℕ} (Lxx Lxy Lyx : Fin n → ℝ) (μx μy gap_x0 εx : ℝ) :
    let Lx := saddleEnvelopeLip Lxx Lxy Lyx μy
    mgdaOuterGradCount (gradSteps Lx μx gap_x0 εx) = gradSteps Lx μx gap_x0 εx := by
  simp [mgdaOuterGradCount_apply]

/-- Total stochastic inner gradient evaluations before final polish equal `Nx * Ny`, matching the
deterministic inner count. -/
theorem stoch_inner_grad_count_eq_det (Nx Ny : ℕ) :
    mgdaInnerGradCount Nx Ny = Nx * Ny := mgdaInnerGradCount_apply Nx Ny

/-- Total stochastic communication rounds across `Nx` outer steps with `Ny` inner steps each and
final dual polish equal `Nx * T_x + (Nx + 1) * Ny * T_y`, matching the deterministic clock. -/
theorem stoch_total_clock_with_polish_eq_det (Ny T_x T_y Nx : ℕ) :
    mgdaOuterClock Ny (fun _ ↦ T_x) (fun _ _ ↦ T_y) Nx + commClock (fun _ ↦ T_y) Ny =
      Nx * T_x + (Nx + 1) * Ny * T_y := mgdaTotalClockWithPolish_const Ny T_x T_y Nx

/-- Even when stochastic noise vanishes almost everywhere (`σ = 0`), the squared Cauchy–Schwarz
relaxation in `stochInnerGapBound` makes it at least as large as `detInnerGapBound` (complementing
`detSaddleDeltaY_sq_le_stochSaddleDeltaYSq` and `detSaddleDeltaX_sq_le_stochSaddleDeltaXSq`). -/
theorem detInnerGapBound_le_stochInnerGapBound {n : ℕ} [NeZero n]
    (Lxx Lxy Lyx Lyy : Fin n → ℝ) {μx μy δ δ'x δ'y γx εy gap_x0 gap_y0 : ℝ}
    (hLxx : ∀ i, 0 < Lxx i) (hLxy : ∀ i, 0 ≤ Lxy i) (hLyx : ∀ i, 0 ≤ Lyx i) (hLyy : ∀ i, 0 ≤ Lyy i)
    (hμx : 0 < μx) (hμy : 0 < μy) (hδ : 0 ≤ δ) (hδ'x : 0 ≤ δ'x) (hδ'y : 0 ≤ δ'y)
    (hεy : 0 ≤ εy) (hgap_x0 : 0 ≤ gap_x0) :
    let Δy := detSaddleDeltaY Lyx Lyy δ δ'x δ'y
    let Δx := detSaddleDeltaX n Lxx Lxy μy δ δ'x δ'y εy Δy
    let ΔySq := stochSaddleDeltaYSq Lyx Lyy δ 0 δ'x δ'y
    let ΔxSq := stochSaddleDeltaXSq n Lxx Lxy μy δ 0 δ'x δ'y εy ΔySq
    detInnerGapBound n Lxx Lxy Lyx Lyy μx μy γx εy Δx Δy gap_x0 gap_y0 ≤
      stochInnerGapBound n Lxx Lxy Lyx Lyy μx μy γx εy ΔxSq ΔySq gap_x0 gap_y0 := by
  intro Δy Δx ΔySq ΔxSq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hLx_nn : 0 ≤ saddleEnvelopeLip Lxx Lxy Lyx μy := by
    have := globalLip_pos hLxx; have := globalLip_nonneg hLxy; have := globalLip_nonneg hLyx
    rw [saddleEnvelopeLip_apply]; positivity
  have hLyx_nn : 0 ≤ globalLip Lyx := globalLip_nonneg hLyx
  have hLyy_nn : 0 ≤ globalLip Lyy := globalLip_nonneg hLyy
  have hΔy_nn : 0 ≤ Δy := by
    have := localLip_nonneg hLyx; have := localLip_nonneg hLyy
    dsimp [Δy]; rw [detSaddleDeltaY_apply]; positivity
  have hΔx_nn : 0 ≤ Δx := by
    have := localLip_nonneg fun i ↦ (hLxx i).le; have := localLip_nonneg hLxy
    dsimp [Δx]; rw [detSaddleDeltaX_apply]; positivity
  have hΔy_le := detSaddleDeltaY_sq_le_stochSaddleDeltaYSq Lyx Lyy (δ := δ) hδ'x hδ'y
  have hΔx_le := detSaddleDeltaX_sq_le_stochSaddleDeltaXSq n Lxx Lxy Lyx Lyy (δ := δ) hδ'x hδ'y
    hεy hμy
  rw [detInnerGapBound_apply, stochInnerGapBound_apply]
  refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
  set A := (2 / μy) * (εy + Δy ^ 2 / (2 * μy * (n : ℝ)))
  set B := 2 * saddleEnvelopeLip Lxx Lxy Lyx μy * (gap_x0 + Δx ^ 2 / (2 * μx * (n : ℝ)))
  set C := Δx / Real.sqrt n
  have h1 := add_sq_le_two_mul_sp (Real.sqrt A) ((globalLip Lyx / μy) * (γx * (Real.sqrt B + C)))
  have h2 := add_sq_le_two_mul_sp (Real.sqrt B) C
  rw [Real.sq_sqrt (by positivity : 0 ≤ A), mul_pow, mul_pow] at h1
  rw [Real.sq_sqrt (by positivity : 0 ≤ B), show C ^ 2 = Δx ^ 2 / (n : ℝ) by
    dsimp [C]; rw [div_pow, Real.sq_sqrt hn_pos.le]] at h2
  have h3 : (globalLip Lyy / 2) *
      (Real.sqrt A + (globalLip Lyx / μy) * (γx * (Real.sqrt B + C))) ^ 2 ≤
      globalLip Lyy * (A + (globalLip Lyx / μy) ^ 2 * (2 * γx ^ 2 * (B + Δx ^ 2 / (n : ℝ)))) := by
    have hm1 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (globalLip Lyx / μy) ^ 2 * γx ^ 2)
    have hm2 := mul_le_mul_of_nonneg_left (by linarith :
      (Real.sqrt A + (globalLip Lyx / μy) * (γx * (Real.sqrt B + C))) ^ 2 ≤
        2 * (A + (globalLip Lyx / μy) ^ 2 * (2 * γx ^ 2 * (B + Δx ^ 2 / (n : ℝ)))))
      (div_nonneg hLyy_nn zero_le_two)
    linarith
  have hA_le : A ≤ (2 / μy) * (εy + ΔySq / (2 * μy * (n : ℝ))) := mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right hΔy_le (by positivity))) (by positivity)
  have hB_le : B + Δx ^ 2 / (n : ℝ) ≤
      2 * saddleEnvelopeLip Lxx Lxy Lyx μy * (gap_x0 + ΔxSq / (2 * μx * (n : ℝ))) +
        ΔxSq / (n : ℝ) :=
    add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right hΔx_le (by positivity))) (mul_nonneg zero_le_two hLx_nn))
      (div_le_div_of_nonneg_right hΔx_le hn_pos.le)
  have hcomb := add_le_add hA_le (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hB_le (by positivity : 0 ≤ 2 * γx ^ 2))
    (sq_nonneg (globalLip Lyx / μy)))
  exact h3.trans (mul_le_mul_of_nonneg_left hcomb hLyy_nn)

/-- When oracle noise vanishes (`σ = 0`) and bias `δ > 0`, the stochastic steady-state outer and
inner accuracy floors in `theorem_main_theorem_sp_stoch` strictly exceed the deterministic floors in
`theorem_main_theorem_sp_det`. -/
theorem detInnerGapBound_lt_stochInnerGapBound_of_pos {n : ℕ} [NeZero n]
    (Lxx Lxy Lyx Lyy : Fin n → ℝ) {μx μy δ δ'x δ'y εx εy : ℝ}
    (hμx : 0 < μx) (hμy : 0 < μy) (hδ : 0 < δ) (hδ'x : 0 ≤ δ'x) (hδ'y : 0 ≤ δ'y) (hεy : 0 ≤ εy) :
    let Δy := detSaddleDeltaY Lyx Lyy δ δ'x δ'y
    let Δx := detSaddleDeltaX n Lxx Lxy μy δ δ'x δ'y εy Δy
    let ΔySq := stochSaddleDeltaYSq Lyx Lyy δ 0 δ'x δ'y
    let ΔxSq := stochSaddleDeltaXSq n Lxx Lxy μy δ 0 δ'x δ'y εy ΔySq
    εx + Δx ^ 2 / (2 * μx * (n : ℝ)) < εx + ΔxSq / (2 * μx * (n : ℝ)) ∧
      εy + Δy ^ 2 / (2 * μy * (n : ℝ)) < εy + ΔySq / (2 * μy * (n : ℝ)) := by
  intro Δy Δx ΔySq ΔxSq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  exact ⟨add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right
    (detSaddleDeltaX_sq_lt_stochSaddleDeltaXSq n Lxx Lxy Lyx Lyy hδ hδ'x hδ'y hεy hμy)
    (by positivity)), add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right
      (detSaddleDeltaY_sq_lt_stochSaddleDeltaYSq Lyx Lyy hδ hδ'x hδ'y) (by positivity))⟩

private def mgdaCoinIdx : ℕ ⊕ (ℕ × ℕ) → ℕ
  | Sum.inl k => 2 * k
  | Sum.inr p => 2 * Nat.pair p.1 p.2 + 1

private lemma injective_mgdaCoinIdx : Function.Injective mgdaCoinIdx := by
  rintro (k₁ | ⟨a₁, b₁⟩) (k₂ | ⟨a₂, b₂⟩) h <;> simp only [mgdaCoinIdx] at h
  · exact congrArg Sum.inl (by omega)
  · omega
  · omega
  · have hp : Nat.pair a₁ b₁ = Nat.pair a₂ b₂ := by omega
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 hp; rfl

/-- Joint end-to-end instantiation of stochastic decentralized MGDA on the 3-node rank-deficient
RLS saddle problem with singular Hessians, non-strongly-convex/non-strongly-concave slices,
disconnected Metropolis weights, non-singleton primal optimal set, product probability measure
`coinMeasure`, and strictly positive oracle bias (`δ = 1 / 2 > 0`) and noise (`σ = 1 > 0`). -/
theorem witness_main_theorem_sp_stoch :
    let Lxx := rlsLipXX rlsThreeA; let Lxy := rlsLipXY rlsThreeA rlsThreeB
    let Lyx := rlsLipYX rlsThreeA rlsThreeB; let Lyy := rlsLipYY rlsThreeB 2
    let φ := rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2
    let gx := rlsLocalGradX rlsThreeA rlsThreeB rlsThreeY₀
    let gy := rlsLocalGradY rlsThreeA rlsThreeB rlsThreeY₀ 2
    let μx : ℝ := 2; let μy : ℝ := 2
    let δ := ‖rlsThreeBiasVec‖; let σ := ‖rlsThreeNoiseVec‖
    let gxTil := Function.curry
      (pertOracle (Function.uncurry (stackedGradX gx)) rlsThreeBiasVec rlsThreeNoiseVec)
    let gyTil := Function.curry
      (pertOracle (Function.uncurry (stackedGradY gy)) rlsThreeBiasVec rlsThreeNoiseVec)
    let W := fun k ↦ metropolisMatrix (lazyPeriodicGraphFinThree k)
    let τ : ℕ := 2; let lam : ℝ := 1 / 144
    let δ'x : ℝ := 1; let δ'y : ℝ := 1; let εx : ℝ := 1 / 10; let εy : ℝ := 1 / 10
    let X₀ : NetSpace 3 (NodeVec 2) := 0; let Y₀ : NetSpace 3 (NodeVec 2) := 0
    let Gx_opt : ℝ := 2 * Real.sqrt 3; let Gy_opt : ℝ := 2 * Real.sqrt 3
    let ξx : ℕ → coinSpace → Bool := fun k ↦ coinDraw (2 * k)
    let ξy : ℕ → ℕ → coinSpace → Bool := fun k j ↦ coinDraw (2 * Nat.pair k j + 1)
    let f := primalEnvelope (sumSaddle φ); let fStar := sInf (Set.range f)
    let Lx := saddleEnvelopeLip Lxx Lxy Lyx μy; let γx := Lx⁻¹; let γy := (globalLip Lyy)⁻¹
    let ΔySq := stochSaddleDeltaYSq Lyx Lyy δ σ δ'x δ'y
    let ΔxSq := stochSaddleDeltaXSq 3 Lxx Lxy μy δ σ δ'x δ'y εy ΔySq
    let gap_x0 := f (netAvg X₀) - fStar
    let gap_y0 := f (netAvg X₀) - sumSaddle φ (netAvg X₀) (netAvg Y₀)
    let gap_y := stochInnerGapBound 3 Lxx Lxy Lyx Lyy μx μy γx εy ΔxSq ΔySq gap_x0 gap_y0
    let D_Y := stochInnerConsensusBound 3 Lxx Lxy Lyx Lyy μx μy δ'y γx γy εy ΔxSq ΔySq
      gap_x0 gap_y0 Gy_opt
    let D_X := stochOuterConsensusBound 3 Lxx Lxy Lyx μx μy δ'x γx ΔxSq gap_x0 Gx_opt
    let Nx := gradSteps Lx μx gap_x0 εx; let Ny := gradSteps (globalLip Lyy) μy gap_y εy
    let Tx := commSteps τ lam D_X δ'x; let Ty := commSteps τ lam D_Y δ'y
    let iter := mgdaIterStoch W gxTil gyTil γx γy Ny (fun _ ↦ Tx) (fun _ _ ↦ Ty) X₀ Y₀ ξx ξy
    let X_out : coinSpace → NetSpace 3 (NodeVec 2) := fun ω ↦ (iter Nx ω).1
    let Y_out : coinSpace → NetSpace 3 (NodeVec 2) :=
      mgdaFinalDualStoch W gxTil gyTil γx γy Nx Ny (fun _ ↦ Tx) (fun _ _ ↦ Ty) X₀ Y₀ ξx ξy
    (∀ k : ℕ, ¬ (lazyPeriodicGraphFinThree k).Connected) ∧
      (rlsHessX rlsThreeA).det = 0 ∧ (rlsHessY rlsThreeB 2).det = 0 ∧
      (∀ y : NodeVec 2, ∀ m : ℝ, 0 < m → ¬ StrongConvexOn univ m (fun x ↦ sumSaddle φ x y)) ∧
      (∀ x : NodeVec 2, ∀ m : ℝ, 0 < m → ¬ StrongConcaveOn univ m (fun y ↦ sumSaddle φ x y)) ∧
      (∃ x₁ x₂ : NodeVec 2, x₁ ≠ x₂ ∧ x₁ ∈ optSet f fStar ∧ x₂ ∈ optSet f fStar) ∧
      0 < δ ∧ 0 < σ ∧
      (∫ ω, (f (netAvg (X_out ω)) - fStar) ∂coinMeasure ≤ εx + ΔxSq / (2 * μx * (3 : ℝ)) ∧
        ∫ ω, ‖X_out ω - consensusProj (X_out ω)‖ ^ 2 ∂coinMeasure ≤ δ'x ∧
        ∫ ω, ‖X_out ω - consensusProj (X_out ω)‖ ∂coinMeasure ≤ Real.sqrt δ'x) ∧
      (∫ ω, (f (netAvg (X_out ω)) - sumSaddle φ (netAvg (X_out ω)) (netAvg (Y_out ω)))
          ∂coinMeasure ≤ εy + ΔySq / (2 * μy * (3 : ℝ)) ∧
        ∫ ω, ‖Y_out ω - consensusProj (Y_out ω)‖ ^ 2 ∂coinMeasure ≤ δ'y ∧
        ∫ ω, ‖Y_out ω - consensusProj (Y_out ω)‖ ∂coinMeasure ≤ Real.sqrt δ'y) := by
  intro Lxx Lxy Lyx Lyy φ gx gy μx μy δ σ gxTil gyTil W τ lam δ'x δ'y εx εy X₀ Y₀ Gx_opt Gy_opt
    ξx ξy f fStar Lx γx γy ΔySq ΔxSq gap_x0 gap_y0 gap_y D_Y D_X Nx Ny Tx Ty iter X_out Y_out
  have hfStar : fStar = 1 := sInf_range_primalEnvelope_rlsThree
  have hOracleX := isBiasedGradOracle_pertOracle (Function.uncurry (stackedGradX gx))
    rlsThreeBiasVec rlsThreeNoiseVec
  have hOracleY := isBiasedGradOracle_pertOracle (Function.uncurry (stackedGradY gy))
    rlsThreeBiasVec rlsThreeNoiseVec
  have hS_st := isLocalBlockSmoothFamily_rlsThree.isBlockSmooth_stackedSaddle
  have hgxTil_sm := stronglyMeasurable_pertOracle hS_st.continuous_gradX.stronglyMeasurable
    rlsThreeBiasVec rlsThreeNoiseVec
  have hgyTil_sm := stronglyMeasurable_pertOracle hS_st.continuous_gradY.stronglyMeasurable
    rlsThreeBiasVec rlsThreeNoiseVec
  have hGx_opt : ∀ xStar ∈ optSet f fStar, ∀ yStar : NodeVec 2, sumSaddle φ xStar yStar = fStar →
      ‖stackedGradX gx (consensusLift 3 xStar) (consensusLift 3 yStar)‖ ≤ Gx_opt := by
    intro xStar hxStar yStar hyStar; rw [hfStar] at hxStar hyStar
    exact (norm_stackedGradX_rlsThree_eq (mem_optSet_iff.mp hxStar) hyStar).le
  have hGy_opt : ∀ xStar ∈ optSet f fStar, ∀ yStar : NodeVec 2, sumSaddle φ xStar yStar = fStar →
      ‖stackedGradY gy (consensusLift 3 xStar) (consensusLift 3 yStar)‖ ≤ Gy_opt := by
    intro xStar hxStar yStar hyStar; rw [hfStar] at hxStar hyStar
    exact (norm_stackedGradY_rlsThree_eq (mem_optSet_iff.mp hxStar) hyStar).le
  have h_indep : ProbabilityTheory.iIndepFun (mgdaJointNoise ξx ξy) coinMeasure := by
    let f_map : (s : ℕ ⊕ (ℕ × ℕ)) → Bool → Bool ⊕ Bool :=
      Sum.elim (fun _ ↦ Sum.inl) (fun _ ↦ Sum.inr)
    have hcomp := (iIndepFun_coinDraw.precomp injective_mgdaCoinIdx).comp
      f_map (fun _ ↦ measurable_of_countable _)
    have heq : (fun (s : ℕ ⊕ (ℕ × ℕ)) ↦ f_map s ∘ (fun i ↦ coinDraw (mgdaCoinIdx i)) s) =
        mgdaJointNoise ξx ξy := by
      ext1 s; rcases s with k | ⟨k, j⟩ <;>
        (ext1 ω; simp [f_map, mgdaCoinIdx, mgdaJointNoise_inl, mgdaJointNoise_inr, ξx, ξy])
    rwa [heq] at hcomp
  have hmain := theorem_main_theorem_sp_stoch (gxTil := gxTil) (gyTil := gyTil)
    isLocalBlockSmoothFamily_rlsThree isTwoSidedPL_rlsThree
    hOracleX hOracleY hgxTil_sm hgyTil_sm isMixingMatrixSeq_metropolis_lazyPeriodicGraphFinThree
    (by norm_num : (0 : ℝ) < δ'x) (by norm_num : (0 : ℝ) < δ'y)
    (by norm_num : (0 : ℝ) < εx) (by norm_num : (0 : ℝ) < εy)
    (consensusSubspace 3 (NodeVec 2)).zero_mem (consensusSubspace 3 (NodeVec 2)).zero_mem
    hGx_opt hGy_opt (fun k ↦ measurable_coinDraw (2 * k))
    (fun k j ↦ measurable_coinDraw (2 * Nat.pair k j + 1))
    (fun k ↦ map_coinDraw_coinMeasure (2 * k))
    (fun k j ↦ map_coinDraw_coinMeasure (2 * Nat.pair k j + 1)) h_indep
  exact ⟨not_connected_lazyPeriodicGraphFinThree, det_rlsHessX_rlsThree.1,
    det_rlsHessY_rlsThree.1, fun y _ hm ↦ not_strongConvexOn_rlsThree_fst y hm,
    fun x _ hm ↦ not_strongConcaveOn_rlsThree_snd x hm,
    by simpa only [hfStar] using optSet_primalEnvelope_rlsThree_nontrivial,
    by dsimp only [δ]; rw [norm_rlsThreeBiasVec]; norm_num,
    by dsimp only [σ]; rw [norm_rlsThreeNoiseVec]; norm_num, hmain.1, hmain.2⟩

end RemarksAndWitness

end Papers.arxiv_2210_03810
