module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kuruzov, Mohammad Alkousa, Fedor
   Stonyakin, Alexander Gasnikov, "Gradient-Type Methods For Decentralized Optimization Problems
   With Polyak-{\L}ojasiewicz Condition Over Time-Varying Networks", arXiv:2210.03810 (v2),
   https://arxiv.org/abs/2210.03810. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2210_03810.Consensus
public import Papers.arxiv_2210_03810.Defs
public import Papers.arxiv_2210_03810.MinimizationDet
public import Papers.arxiv_2210_03810.MinimizationStoch
public import Papers.arxiv_2210_03810.Oracles
public import Papers.arxiv_2210_03810.SaddleEnvelope
public import Papers.arxiv_2210_03810.SaddleInnerStoch
public import Papers.arxiv_2210_03810.SaddleNoise
public import Papers.arxiv_2210_03810.SaddlePointDet

import PaperLib.Optimization.Minimax.InexactDescent
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Stochastic Inner-Loop MGDA Descent, Consensus Invariance, and A-Priori Bounds

Formalizes the stochastic Polyak–Łojasiewicz single-step inner ascent inequality
(`stoch_inner_pl_step_le`), uniform a-priori inner gap and consensus disagreement bounds
(`stochInnerGapBound`, `stochInnerOptGradSqBound`, `stochInnerConsensusBound`,
`stochOuterConsensusBound`), and the combined inner-loop consensus-accuracy invariance and
expected convergence rate theorem (`mgdaInnerStoch_invariance_and_rate`) under standard Lean axioms
(`arXiv:2210.03810v2`).

## Main declarations

* **A-priori stochastic saddle bounds**: `stochInnerGapBound`, `stochInnerOptGradSqBound`,
  `stochInnerConsensusBound`, `stochOuterConsensusBound`.
* **Random-`X` inner-loop PL descent and invariance**: `stoch_inner_pl_step_le`,
  `mgdaInnerStoch_invariance_and_rate`.

## Source correspondence

Read against `main.tex` (`arXiv:2210.03810v2`, §2.5):
* Theorem `\label{theorem:main_theorem_sp_full}` (lines 733–767): stochastic inner-loop
  invariance, repaired uniform inner gap / pre-consensus bounds, and expected dual-gap rate
  `mgdaInnerStoch_invariance_and_rate`.
-/

public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2210_03810

/-! ### 1. Uniform A-Priori Stochastic Saddle Bounds -/

section StochSaddleBoundDefs

/-- Uniform a-priori bound on the inner suboptimality gap `𝔼[f(x̄^k) - φ(x̄^k, ȳ^k)]` across all
outer iterations `k` for stochastic MGDA. -/
noncomputable def stochInnerGapBound (n : ℕ) (Lxx Lxy Lyx Lyy : Fin n → ℝ)
    (μx μy γx εy ΔxSq ΔySq gap_x0 gap_y0 : ℝ) : ℝ :=
  let Lx := saddleEnvelopeLip Lxx Lxy Lyx μy
  let stepXSq := 2 * γx ^ 2 * (2 * Lx * (gap_x0 + ΔxSq / (2 * μx * (n : ℝ))) + ΔxSq / (n : ℝ))
  max gap_y0 ((globalLip Lyy) *
    ((2 / μy) * (εy + ΔySq / (2 * μy * (n : ℝ))) + (globalLip Lyx / μy) ^ 2 * stepXSq))

/-- Defining formula for `stochInnerGapBound`. -/
theorem stochInnerGapBound_def (n : ℕ) (Lxx Lxy Lyx Lyy : Fin n → ℝ)
    (μx μy γx εy ΔxSq ΔySq gap_x0 gap_y0 : ℝ) :
    stochInnerGapBound n Lxx Lxy Lyx Lyy μx μy γx εy ΔxSq ΔySq gap_x0 gap_y0 =
      max gap_y0 ((globalLip Lyy) *
        ((2 / μy) * (εy + ΔySq / (2 * μy * (n : ℝ))) +
          (globalLip Lyx / μy) ^ 2 * (2 * γx ^ 2 *
            (2 * saddleEnvelopeLip Lxx Lxy Lyx μy * (gap_x0 + ΔxSq / (2 * μx * (n : ℝ))) +
              ΔxSq / (n : ℝ))))) := by rfl

/-- Evaluation lemma for `stochInnerGapBound`. -/
@[simp, grind =] theorem stochInnerGapBound_apply (n : ℕ) (Lxx Lxy Lyx Lyy : Fin n → ℝ)
    (μx μy γx εy ΔxSq ΔySq gap_x0 gap_y0 : ℝ) :
    stochInnerGapBound n Lxx Lxy Lyx Lyy μx μy γx εy ΔxSq ΔySq gap_x0 gap_y0 =
      max gap_y0 ((globalLip Lyy) *
        ((2 / μy) * (εy + ΔySq / (2 * μy * (n : ℝ))) +
          (globalLip Lyx / μy) ^ 2 * (2 * γx ^ 2 *
            (2 * saddleEnvelopeLip Lxx Lxy Lyx μy * (gap_x0 + ΔxSq / (2 * μx * (n : ℝ))) +
              ΔxSq / (n : ℝ))))) := by rfl

/-- Nonnegativity of `stochInnerGapBound` when `0 ≤ gap_y0`. -/
theorem stochInnerGapBound_nonneg {n : ℕ} {Lxx Lxy Lyx Lyy : Fin n → ℝ}
    {μx μy γx εy ΔxSq ΔySq gap_x0 gap_y0 : ℝ} (hgap_y0 : 0 ≤ gap_y0) :
    0 ≤ stochInnerGapBound n Lxx Lxy Lyx Lyy μx μy γx εy ΔxSq ΔySq gap_x0 gap_y0 :=
  hgap_y0.trans (le_max_left _ _)

/-- Uniform a-priori bound on `𝔼‖stackedGradY gy (consensusLift n x̄^k) (consensusLift n yStar)‖²`
across all outer iterations `k` for stochastic MGDA. -/
noncomputable def stochInnerOptGradSqBound (n : ℕ) (Lyx Lyy : Fin n → ℝ)
    (μx μy ΔxSq gap_x0 Gy_opt : ℝ) : ℝ :=
  2 * Gy_opt ^ 2 + 2 * saddleStackedLipY Lyx Lyy μy ^ 2 *
    ((2 / μx) * ((n : ℝ) * gap_x0) + ΔxSq / μx ^ 2)

/-- Defining formula for `stochInnerOptGradSqBound`. -/
theorem stochInnerOptGradSqBound_def (n : ℕ) (Lyx Lyy : Fin n → ℝ)
    (μx μy ΔxSq gap_x0 Gy_opt : ℝ) :
    stochInnerOptGradSqBound n Lyx Lyy μx μy ΔxSq gap_x0 Gy_opt =
      2 * Gy_opt ^ 2 + 2 * saddleStackedLipY Lyx Lyy μy ^ 2 *
        ((2 / μx) * ((n : ℝ) * gap_x0) + ΔxSq / μx ^ 2) := by rfl

/-- Evaluation lemma for `stochInnerOptGradSqBound`. -/
@[simp, grind =] theorem stochInnerOptGradSqBound_apply (n : ℕ) (Lyx Lyy : Fin n → ℝ)
    (μx μy ΔxSq gap_x0 Gy_opt : ℝ) :
    stochInnerOptGradSqBound n Lyx Lyy μx μy ΔxSq gap_x0 Gy_opt =
      2 * Gy_opt ^ 2 + 2 * saddleStackedLipY Lyx Lyy μy ^ 2 *
        ((2 / μx) * ((n : ℝ) * gap_x0) + ΔxSq / μx ^ 2) := by rfl

/-- Nonnegativity of `stochInnerOptGradSqBound` under nonnegative parameters. -/
theorem stochInnerOptGradSqBound_nonneg {n : ℕ} {Lyx Lyy : Fin n → ℝ}
    {μx μy ΔxSq gap_x0 Gy_opt : ℝ} (hμx : 0 ≤ μx) (hΔx : 0 ≤ ΔxSq) (hgap_x0 : 0 ≤ gap_x0) :
    0 ≤ stochInnerOptGradSqBound n Lyx Lyy μx μy ΔxSq gap_x0 Gy_opt := by
  rw [stochInnerOptGradSqBound_apply]; positivity

/-- Uniform a-priori squared pre-consensus disagreement bound `D_Y` for stochastic MGDA inner
ascent loops. -/
noncomputable def stochInnerConsensusBound (n : ℕ) (Lxx Lxy Lyx Lyy : Fin n → ℝ)
    (μx μy δ'y γx γy εy ΔxSq ΔySq gap_x0 gap_y0 Gy_opt : ℝ) : ℝ :=
  6 * γy ^ 2 * stochInnerOptGradSqBound n Lyx Lyy μx μy ΔxSq gap_x0 Gy_opt +
    2 * δ'y + 6 * γy ^ 2 * (1 + (localLip Lyy / μy) ^ 2) * ΔySq +
    (12 * γy ^ 2 * localLip Lyy ^ 2 / μy) *
      ((n : ℝ) * stochInnerGapBound n Lxx Lxy Lyx Lyy μx μy γx εy ΔxSq ΔySq gap_x0 gap_y0)

/-- Defining formula for `stochInnerConsensusBound`. -/
theorem stochInnerConsensusBound_def (n : ℕ) (Lxx Lxy Lyx Lyy : Fin n → ℝ)
    (μx μy δ'y γx γy εy ΔxSq ΔySq gap_x0 gap_y0 Gy_opt : ℝ) :
    stochInnerConsensusBound n Lxx Lxy Lyx Lyy μx μy δ'y γx γy εy ΔxSq ΔySq gap_x0 gap_y0 Gy_opt =
      6 * γy ^ 2 * stochInnerOptGradSqBound n Lyx Lyy μx μy ΔxSq gap_x0 Gy_opt +
        2 * δ'y + 6 * γy ^ 2 * (1 + (localLip Lyy / μy) ^ 2) * ΔySq +
        (12 * γy ^ 2 * localLip Lyy ^ 2 / μy) *
          ((n : ℝ) * stochInnerGapBound n Lxx Lxy Lyx Lyy μx μy γx εy ΔxSq ΔySq gap_x0 gap_y0) := by
  rfl

/-- Evaluation lemma for `stochInnerConsensusBound`. -/
@[simp, grind =] theorem stochInnerConsensusBound_apply (n : ℕ) (Lxx Lxy Lyx Lyy : Fin n → ℝ)
    (μx μy δ'y γx γy εy ΔxSq ΔySq gap_x0 gap_y0 Gy_opt : ℝ) :
    stochInnerConsensusBound n Lxx Lxy Lyx Lyy μx μy δ'y γx γy εy ΔxSq ΔySq gap_x0 gap_y0 Gy_opt =
      6 * γy ^ 2 * stochInnerOptGradSqBound n Lyx Lyy μx μy ΔxSq gap_x0 Gy_opt +
        2 * δ'y + 6 * γy ^ 2 * (1 + (localLip Lyy / μy) ^ 2) * ΔySq +
        (12 * γy ^ 2 * localLip Lyy ^ 2 / μy) *
          ((n : ℝ) * stochInnerGapBound n Lxx Lxy Lyx Lyy μx μy γx εy ΔxSq ΔySq gap_x0 gap_y0) := by
  rfl

/-- Nonnegativity of `stochInnerConsensusBound` under nonnegative parameters. -/
theorem stochInnerConsensusBound_nonneg {n : ℕ} {Lxx Lxy Lyx Lyy : Fin n → ℝ}
    {μx μy δ'y γx γy εy ΔxSq ΔySq gap_x0 gap_y0 Gy_opt : ℝ} (hμx : 0 ≤ μx) (hμy : 0 < μy)
    (hδ'y : 0 ≤ δ'y) (hΔx : 0 ≤ ΔxSq) (hΔy : 0 ≤ ΔySq)
    (hgap_x0 : 0 ≤ gap_x0) (hgap_y0 : 0 ≤ gap_y0) :
    0 ≤ stochInnerConsensusBound n Lxx Lxy Lyx Lyy μx μy δ'y γx γy εy ΔxSq ΔySq gap_x0 gap_y0
      Gy_opt := by
  have hG := stochInnerOptGradSqBound_nonneg (Lyx := Lyx) (Lyy := Lyy) (Gy_opt := Gy_opt)
    (μy := μy) (n := n) hμx hΔx hgap_x0
  have hg := stochInnerGapBound_nonneg (n := n) (Lxx := Lxx) (Lxy := Lxy) (Lyx := Lyx)
    (Lyy := Lyy) (μx := μx) (μy := μy) (γx := γx) (εy := εy) (ΔxSq := ΔxSq) (ΔySq := ΔySq)
    (gap_x0 := gap_x0) hgap_y0
  rw [stochInnerConsensusBound_apply]; positivity

/-- Uniform a-priori squared pre-consensus disagreement bound `D_X` for stochastic MGDA outer
descent steps. -/
noncomputable def stochOuterConsensusBound (n : ℕ) (Lxx Lxy Lyx : Fin n → ℝ)
    (μx μy δ'x γx ΔxSq gap_x0 Gx_opt : ℝ) : ℝ :=
  let Lx_l := saddleStackedLipX Lxx Lxy Lyx μy
  6 * γx ^ 2 * Gx_opt ^ 2 + 2 * δ'x + 6 * γx ^ 2 * (1 + (Lx_l / μx) ^ 2) * ΔxSq +
    (12 * γx ^ 2 * Lx_l ^ 2 / μx) * ((n : ℝ) * gap_x0)

/-- Defining formula for `stochOuterConsensusBound`. -/
theorem stochOuterConsensusBound_def (n : ℕ) (Lxx Lxy Lyx : Fin n → ℝ)
    (μx μy δ'x γx ΔxSq gap_x0 Gx_opt : ℝ) :
    stochOuterConsensusBound n Lxx Lxy Lyx μx μy δ'x γx ΔxSq gap_x0 Gx_opt =
      6 * γx ^ 2 * Gx_opt ^ 2 + 2 * δ'x +
        6 * γx ^ 2 * (1 + (saddleStackedLipX Lxx Lxy Lyx μy / μx) ^ 2) * ΔxSq +
        (12 * γx ^ 2 * saddleStackedLipX Lxx Lxy Lyx μy ^ 2 / μx) * ((n : ℝ) * gap_x0) := by rfl

/-- Evaluation lemma for `stochOuterConsensusBound`. -/
@[simp, grind =] theorem stochOuterConsensusBound_apply (n : ℕ) (Lxx Lxy Lyx : Fin n → ℝ)
    (μx μy δ'x γx ΔxSq gap_x0 Gx_opt : ℝ) :
    stochOuterConsensusBound n Lxx Lxy Lyx μx μy δ'x γx ΔxSq gap_x0 Gx_opt =
      6 * γx ^ 2 * Gx_opt ^ 2 + 2 * δ'x +
        6 * γx ^ 2 * (1 + (saddleStackedLipX Lxx Lxy Lyx μy / μx) ^ 2) * ΔxSq +
        (12 * γx ^ 2 * saddleStackedLipX Lxx Lxy Lyx μy ^ 2 / μx) * ((n : ℝ) * gap_x0) := by rfl

/-- Nonnegativity of `stochOuterConsensusBound` under nonnegative parameters. -/
theorem stochOuterConsensusBound_nonneg {n : ℕ} {Lxx Lxy Lyx : Fin n → ℝ}
    {μx μy δ'x γx ΔxSq gap_x0 Gx_opt : ℝ} (hμx : 0 < μx) (hδ'x : 0 ≤ δ'x) (hΔx : 0 ≤ ΔxSq)
    (hgap_x0 : 0 ≤ gap_x0) :
    0 ≤ stochOuterConsensusBound n Lxx Lxy Lyx μx μy δ'x γx ΔxSq gap_x0 Gx_opt := by
  rw [stochOuterConsensusBound_apply]; positivity

end StochSaddleBoundDefs

/-! ### 2. Random-`X` Single-Step Inner PL Ascent Inequality -/

private lemma memLp_comp₂_of_lip_ig {A B C Ω : Type*} [NormedAddCommGroup A]
    [NormedAddCommGroup B] [NormedAddCommGroup C] [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {G : A → B → C} {L₁ L₂ : ℝ} (hcont : Continuous (Function.uncurry G))
    (hlip : ∀ a b, ‖G a b - G 0 0‖ ≤ L₁ * ‖a‖ + L₂ * ‖b‖) {x : Ω → A} {y : Ω → B}
    (hx2 : MemLp x 2 P) (hy2 : MemLp y 2 P) : MemLp (fun ω ↦ G (x ω) (y ω)) 2 P := by
  refine ((hx2.norm.const_mul L₁).add ((hy2.norm.const_mul L₂).add (memLp_const ‖G 0 0‖))).mono'
    (hcont.comp_aestronglyMeasurable (hx2.aestronglyMeasurable.prodMk hy2.aestronglyMeasurable))
    (Eventually.of_forall fun ω ↦ ?_)
  change ‖G (x ω) (y ω)‖ ≤ L₁ * ‖x ω‖ + (L₂ * ‖y ω‖ + ‖G 0 0‖)
  linarith [norm_le_norm_sub_add (G (x ω) (y ω)) (G 0 0), hlip (x ω) (y ω)]

section StochInnerPLAux
variable {n : ℕ} [NeZero n] {Ex Ey Ω : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [MeasurableSpace Ex] [BorelSpace Ex] [SecondCountableTopology Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
  [MeasurableSpace Ey] [BorelSpace Ey] [SecondCountableTopology Ey]
  {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [NeZero n] [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [MeasurableSpace Ex] [BorelSpace Ex] [SecondCountableTopology Ex]
  [MeasurableSpace Ey] [BorelSpace Ey] [SecondCountableTopology Ey] in
private lemma integral_inner_eq_zero_of_condExp_eq_zero_ig (hm : m ≤ mΩ)
    {u v : Ω → Ey} (hu_m : StronglyMeasurable[m] u) (hu2 : MemLp u 2 P) (hv2 : MemLp v 2 P)
    (hv_ce : P[v | m] =ᵐ[P] 0) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫) P ∧ ∫ ω, ⟪u ω, v ω⟫ ∂P = 0 := by
  have hint : Integrable (fun ω ↦ ⟪u ω, v ω⟫) P := by
    refine (hu2.norm.integrable_mul hv2.norm).mono
      (hu2.aestronglyMeasurable.inner hv2.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
    have hpos : 0 ≤ ‖u ω‖ * ‖v ω‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    change |⟪u ω, v ω⟫| ≤ ‖‖u ω‖ * ‖v ω‖‖
    rw [Real.norm_of_nonneg hpos]; exact abs_real_inner_le_norm _ _
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hu_m hint
    (hv2.integrable one_le_two)
  have hce_zero : P[fun ω ↦ ⟪u ω, v ω⟫ | m] =ᵐ[P] 0 := by
    filter_upwards [hpull, hv_ce] with ω h1 h2
    have h1' : (P[fun ω' ↦ ((innerSL ℝ) (u ω')) (v ω') | m]) ω =
        ((innerSL ℝ) (u ω)) ((P[v | m]) ω) := h1
    have h2' : (P[v | m]) ω = 0 := h2
    change (P[fun ω' ↦ ((innerSL ℝ) (u ω')) (v ω') | m]) ω = 0
    rw [h1', h2', map_zero]
  refine ⟨hint, ?_⟩
  calc ∫ ω, ⟪u ω, v ω⟫ ∂P
      = ∫ ω, (P[fun ω' ↦ ⟪u ω', v ω'⟫ | m]) ω ∂P := (integral_condExp hm).symm
    _ = 0 := by rw [integral_congr_ae hce_zero]; exact integral_zero _ _

omit [MeasurableSpace Ex] [BorelSpace Ex] [SecondCountableTopology Ex]
  [MeasurableSpace Ey] [BorelSpace Ey] [SecondCountableTopology Ey] in
private lemma stoch_inner_pl_step_le_aux
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {μx μy γy : ℝ}
    (hm : m ≤ mΩ)
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    (hγy₀ : 0 ≤ γy) (hγyL : γy ≤ (globalLip Lyy)⁻¹)
    {x : Ω → Ex} {y yNext gY : Ω → Ey}
    (hx_m : StronglyMeasurable[m] x) (hx2 : MemLp x 2 P)
    (hy_m : StronglyMeasurable[m] y) (hy2 : MemLp y 2 P)
    (hyNext2 : MemLp yNext 2 P) (hgY2 : MemLp gY 2 P)
    (hstep : ∀ ω, yNext ω = y ω + γy • gY ω) :
    let f := primalEnvelope (sumSaddle φ)
    ∫ ω, (f (x ω) - sumSaddle φ (x ω) (yNext ω)) ∂P ≤
      (1 - γy * μy) * ∫ ω, (f (x ω) - sumSaddle φ (x ω) (y ω)) ∂P +
        (γy / 2) * ∫ ω, ‖(P[gY | m]) ω - sumGradY gy (x ω) (y ω)‖ ^ 2 ∂P +
        (globalLip Lyy * γy ^ 2 / 2) * ∫ ω, ‖(P[gY | m]) ω - gY ω‖ ^ 2 ∂P := by
  intro f
  have hLyy_pos : 0 < globalLip Lyy := globalLip_pos fun i ↦ (hS i).2.2.2.1
  have hS_sum := hS.isBlockSmooth_sumSaddle
  let gradY : Ω → Ey := fun ω ↦ sumGradY gy (x ω) (y ω)
  let b : Ω → Ey := fun ω ↦ (P[gY | m]) ω - gradY ω
  let noise : Ω → Ey := fun ω ↦ gY ω - (P[gY | m]) ω
  have hxy_m : StronglyMeasurable[m] (fun ω ↦ (x ω, y ω)) := hx_m.prodMk hy_m
  have hgradY_m : StronglyMeasurable[m] gradY :=
    hS_sum.continuous_gradY.comp_stronglyMeasurable hxy_m
  have hgradY2 : MemLp gradY 2 P := memLp_comp₂_of_lip_ig hS_sum.continuous_gradY
    (fun a c ↦ by simpa using (isBlockSmooth_iff.1 hS_sum).2.2.2.2.2.2.2 a 0 c 0) hx2 hy2
  have hce2 : MemLp (P[gY | m]) 2 P := MemLp.condExp one_le_two hgY2
  have hb_m : StronglyMeasurable[m] b := stronglyMeasurable_condExp.sub hgradY_m
  have hb2 : MemLp b 2 P := hce2.sub hgradY2
  have hnoise2 : MemLp noise 2 P := hgY2.sub hce2
  have hnoise_ce : P[noise | m] =ᵐ[P] 0 :=
    condExp_sub_self_ae_eq_zero hm (hgY2.integrable one_le_two)
  let u : Ω → Ey := fun ω ↦ (globalLip Lyy * γy ^ 2) • (gradY ω + b ω) - γy • gradY ω
  have hu_m : StronglyMeasurable[m] u :=
    ((hgradY_m.add hb_m).const_smul (globalLip Lyy * γy ^ 2)).sub (hgradY_m.const_smul γy)
  have hu2 : MemLp u 2 P :=
    ((hgradY2.add hb2).const_smul (globalLip Lyy * γy ^ 2)).sub (hgradY2.const_smul γy)
  obtain ⟨hinner_int, hinner_zero⟩ :=
    integral_inner_eq_zero_of_condExp_eq_zero_ig hm hu_m hu2 hnoise2 hnoise_ce
  have hLγ : globalLip Lyy * γy ≤ 1 :=
    (mul_le_mul_of_nonneg_left hγyL hLyy_pos.le).trans_eq (mul_inv_cancel₀ hLyy_pos.ne')
  have hpt : ∀ ω : Ω, f (x ω) - sumSaddle φ (x ω) (yNext ω) ≤
      (1 - γy * μy) * (f (x ω) - sumSaddle φ (x ω) (y ω)) +
        (γy / 2) * ‖b ω‖ ^ 2 + (globalLip Lyy * γy ^ 2 / 2) * ‖noise ω‖ ^ 2 +
        ⟪u ω, noise ω⟫ := fun ω ↦ by
    have hL_y := hS_sum.hasLipschitzGrad_neg_snd (x ω)
    have hPL_y := hPL.isPolyakLojasiewicz_neg_snd hS_sum (x ω)
    have hdesc := Optimization.inexact_descent_step_le hL_y γy (y ω) (-gY ω)
    have hstep_neg : yNext ω = y ω - γy • (-gY ω) := by
      rw [hstep ω, smul_neg, sub_neg_eq_add]
    have hgY_eq : gY ω = gradY ω + b ω + noise ω := by dsimp only [b, noise]; abel
    have hnsq : ‖gradY ω + b ω + noise ω‖ ^ 2 =
        ‖gradY ω + b ω‖ ^ 2 + 2 * ⟪gradY ω + b ω, noise ω⟫ + ‖noise ω‖ ^ 2 :=
      norm_add_sq_real (gradY ω + b ω) (noise ω)
    have hbsq : ‖gradY ω + b ω‖ ^ 2 = ‖gradY ω‖ ^ 2 + 2 * ⟪gradY ω, b ω⟫ + ‖b ω‖ ^ 2 :=
      norm_add_sq_real (gradY ω) (b ω)
    have hin1 : ⟪-gradY ω, -(gradY ω + b ω + noise ω)⟫ =
        ‖gradY ω‖ ^ 2 + ⟪gradY ω, b ω⟫ + ⟪gradY ω, noise ω⟫ := by
      rw [inner_neg_neg, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
    have hin_u : ⟪u ω, noise ω⟫ =
        globalLip Lyy * γy ^ 2 * ⟪gradY ω + b ω, noise ω⟫ - γy * ⟪gradY ω, noise ω⟫ := by
      dsimp only [u]; rw [inner_sub_left, inner_smul_left, inner_smul_left]; simp
    rw [← hstep_neg, norm_neg, hgY_eq, hnsq] at hdesc
    change -sumSaddle φ (x ω) (yNext ω) ≤
      -sumSaddle φ (x ω) (y ω) - γy * ⟪-gradY ω, -(gradY ω + b ω + noise ω)⟫ +
        globalLip Lyy / 2 * γy ^ 2 *
          (‖gradY ω + b ω‖ ^ 2 + 2 * ⟪gradY ω + b ω, noise ω⟫ + ‖noise ω‖ ^ 2) at hdesc
    rw [hin1] at hdesc
    have hquad : (globalLip Lyy / 2) * γy ^ 2 * ‖gradY ω + b ω‖ ^ 2 ≤
        (γy / 2) * ‖gradY ω + b ω‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have hid : -γy * (‖gradY ω‖ ^ 2 + ⟪gradY ω, b ω⟫ + ⟪gradY ω, noise ω⟫) +
        (globalLip Lyy / 2) * γy ^ 2 * (2 * ⟪gradY ω + b ω, noise ω⟫ + ‖noise ω‖ ^ 2) +
        (γy / 2) * ‖gradY ω + b ω‖ ^ 2 =
        -(γy / 2) * ‖gradY ω‖ ^ 2 + (γy / 2) * ‖b ω‖ ^ 2 +
          (globalLip Lyy * γy ^ 2 / 2) * ‖noise ω‖ ^ 2 + ⟪u ω, noise ω⟫ := by
      rw [hbsq, hin_u]; ring
    have hpl_raw := hPL_y.two_mul_sub_le_norm_sq (y ω)
    rw [norm_neg] at hpl_raw
    change 2 * μy * (-sumSaddle φ (x ω) (y ω) - -f (x ω)) ≤ ‖gradY ω‖ ^ 2 at hpl_raw
    have hpl := mul_le_mul_of_nonneg_left hpl_raw (by positivity : 0 ≤ γy / 2)
    have hgap_eq : -sumSaddle φ (x ω) (y ω) - -f (x ω) = f (x ω) - sumSaddle φ (x ω) (y ω) := by
      ring
    linarith
  have hI_next := integrable_primalEnvelope_sub_sumSaddle hS hPL hx2 hyNext2
  have hI_cur := (integrable_primalEnvelope_sub_sumSaddle hS hPL hx2 hy2).const_mul (1 - γy * μy)
  have hI_b := (hb2.integrable_norm_pow (by decide)).const_mul (γy / 2)
  have hI_n := (hnoise2.integrable_norm_pow (by decide)).const_mul (globalLip Lyy * γy ^ 2 / 2)
  have hI12 : Integrable (fun ω ↦
      (1 - γy * μy) * (f (x ω) - sumSaddle φ (x ω) (y ω)) + (γy / 2) * ‖b ω‖ ^ 2) P :=
    hI_cur.add hI_b
  have hI123 : Integrable (fun ω ↦
      (1 - γy * μy) * (f (x ω) - sumSaddle φ (x ω) (y ω)) + (γy / 2) * ‖b ω‖ ^ 2 +
        (globalLip Lyy * γy ^ 2 / 2) * ‖noise ω‖ ^ 2) P := hI12.add hI_n
  have hI_rhs := hI123.add hinner_int
  have hnoise_rev : ∫ ω, ‖noise ω‖ ^ 2 ∂P = ∫ ω, ‖(P[gY | m]) ω - gY ω‖ ^ 2 ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦
      show ‖noise ω‖ ^ 2 = ‖(P[gY | m]) ω - gY ω‖ ^ 2 by dsimp only [noise]; rw [norm_sub_rev])
  calc ∫ ω, (f (x ω) - sumSaddle φ (x ω) (yNext ω)) ∂P
      ≤ ∫ ω, ((1 - γy * μy) * (f (x ω) - sumSaddle φ (x ω) (y ω)) +
          (γy / 2) * ‖b ω‖ ^ 2 + (globalLip Lyy * γy ^ 2 / 2) * ‖noise ω‖ ^ 2 +
          ⟪u ω, noise ω⟫) ∂P := integral_mono hI_next hI_rhs hpt
    _ = (1 - γy * μy) * ∫ ω, (f (x ω) - sumSaddle φ (x ω) (y ω)) ∂P +
          (γy / 2) * ∫ ω, ‖(P[gY | m]) ω - sumGradY gy (x ω) (y ω)‖ ^ 2 ∂P +
          (globalLip Lyy * γy ^ 2 / 2) * ∫ ω, ‖(P[gY | m]) ω - gY ω‖ ^ 2 ∂P := by
        rw [integral_add hI123 hinner_int, integral_add hI12 hI_n, integral_add hI_cur hI_b,
          integral_const_mul, integral_const_mul, integral_const_mul, hinner_zero, add_zero,
          hnoise_rev]

end StochInnerPLAux

section StochInnerPL
variable {n : ℕ} [NeZero n] {Ex Ey Ω : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [MeasurableSpace Ex] [BorelSpace Ex] [SecondCountableTopology Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
  [MeasurableSpace Ey] [BorelSpace Ey] [SecondCountableTopology Ey]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Single-step expected Polyak–Łojasiewicz ascent inequality for random primal state `x` and
inexact stochastic dual direction `gY` with conditional bias and variance terms. -/
theorem stoch_inner_pl_step_le
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {μx μy γy : ℝ}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    (hγy₀ : 0 ≤ γy) (hγyL : γy ≤ (globalLip Lyy)⁻¹)
    {x : Ω → Ex} {y yNext gY : Ω → Ey}
    (hxm : Measurable x) (hx2 : MemLp x 2 P)
    (hym : Measurable y) (hy2 : MemLp y 2 P)
    (hyNext2 : MemLp yNext 2 P) (hgY2 : MemLp gY 2 P)
    (hstep : ∀ ω, yNext ω = y ω + γy • gY ω) :
    let f := primalEnvelope (sumSaddle φ)
    let mXY := MeasurableSpace.comap (fun ω ↦ (x ω, y ω)) inferInstance
    ∫ ω, (f (x ω) - sumSaddle φ (x ω) (yNext ω)) ∂P ≤
      (1 - γy * μy) * ∫ ω, (f (x ω) - sumSaddle φ (x ω) (y ω)) ∂P +
        (γy / 2) * ∫ ω, ‖(P[gY | mXY]) ω - sumGradY gy (x ω) (y ω)‖ ^ 2 ∂P +
        (globalLip Lyy * γy ^ 2 / 2) * ∫ ω, ‖(P[gY | mXY]) ω - gY ω‖ ^ 2 ∂P := by
  have hxy_m : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (x ω, y ω)) inferInstance]
      (fun ω ↦ (x ω, y ω)) :=
    continuous_id.stronglyMeasurable.comp_measurable (comap_measurable _)
  exact stoch_inner_pl_step_le_aux (hxm.prodMk hym).comap_le hS hPL hγy₀ hγyL
    (continuous_fst.comp_stronglyMeasurable hxy_m) hx2
    (continuous_snd.comp_stronglyMeasurable hxy_m) hy2 hyNext2 hgY2 hstep

end StochInnerPL

/-! ### 3. Inner-Loop Consensus Invariance and Convergence Rate -/

section StochInnerGuarantee
variable {n : ℕ} [NeZero n] {Ex Ey Ξy Ω : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [MeasurableSpace Ex] [BorelSpace Ex] [SecondCountableTopology Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
  [MeasurableSpace Ey] [BorelSpace Ey] [SecondCountableTopology Ey]
  [MeasurableSpace Ξy] [MeasurableSpace Ω] {P : Measure Ω} {Dy : Measure Ξy}
  [IsProbabilityMeasure P]

private lemma norm_add_sq_le_two_mul_ig {F : Type*} [SeminormedAddCommGroup F] (u v : F) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2, sq_nonneg (‖u‖ - ‖v‖)]

private lemma norm_add_three_sq_le_ig {F : Type*} [SeminormedAddCommGroup F] (u v w : F) :
    ‖u + v + w‖ ^ 2 ≤ 3 * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 + 3 * ‖w‖ ^ 2 := by
  have htri : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ :=
    (norm_add_le (u + v) w).trans (by linarith [norm_add_le u v])
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
    sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖u‖ - ‖w‖), sq_nonneg (‖v‖ - ‖w‖)]

private lemma add_three_sq_le_ig (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma le_of_forall_mem_dist_sq_ig {E : Type*} [PseudoMetricSpace E] {s : Set E}
    (hs : s.Nonempty) {a b C : ℝ} (hC : 0 ≤ C) {x : E}
    (h : ∀ y ∈ s, a ≤ b + C * dist x y ^ 2) : a ≤ b + C * infDist x s ^ 2 := by
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  set d := infDist x s
  have hd_nn : 0 ≤ d := infDist_nonneg
  let δ_eps := min 1 (η / ((C + 1) * (2 * d + 1)))
  have hδ_pos : 0 < δ_eps := lt_min zero_lt_one (div_pos hη (by positivity))
  obtain ⟨y, hy, hdist_lt⟩ := (infDist_lt_iff hs).mp (lt_add_of_pos_right d hδ_pos)
  have hδ_le_one : δ_eps ≤ 1 := min_le_left _ _
  have hsq_lt : dist x y ^ 2 ≤ d ^ 2 + (2 * d + 1) * δ_eps := by
    have h1 := pow_le_pow_left₀ dist_nonneg hdist_lt.le 2
    nlinarith [sq_nonneg δ_eps]
  have hC_err : (C * (2 * d + 1)) * δ_eps < η := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right 1 (η / ((C + 1) * (2 * d + 1))))
      (mul_nonneg hC (by positivity : 0 ≤ 2 * d + 1))
    have hlt_strict : (C * (2 * d + 1)) * (η / ((C + 1) * (2 * d + 1))) < η := by
      have hd1_ne : (2 * d + 1 : ℝ) ≠ 0 := by positivity
      have hC1_pos : 0 < C + 1 := by positivity
      rw [show (C * (2 * d + 1)) * (η / ((C + 1) * (2 * d + 1))) = C * η / (C + 1) by field_simp,
        div_lt_iff₀ hC1_pos]
      nlinarith
    exact hmul.trans_lt hlt_strict
  linarith [h y hy, mul_le_mul_of_nonneg_left hsq_lt hC]

private lemma inner_oracle_sub_consensusProj_sq_le
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {δ σ δ'x δ'y : ℝ} {gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey}
    {X : Ω → NetSpace n Ex} {Y : Ω → NetSpace n Ey} {ξy : Ω → Ξy}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hOracle : IsBiasedGradOracle δ σ (Function.uncurry (stackedGradY gy)) Dy
      (Function.uncurry gyTil))
    (hgyTil : StronglyMeasurable (Function.uncurry (Function.uncurry gyTil)))
    (hXm : Measurable X) (hYm : Measurable Y) (hX2 : MemLp X 2 P) (hY2 : MemLp Y 2 P)
    (hξm : Measurable ξy) (hξ_law : Measure.map ξy P = Dy)
    (hindep : ProbabilityTheory.IndepFun (fun ω ↦ (X ω, Y ω)) ξy P)
    (hconsX : ∫ ω, ‖X ω - consensusProj (X ω)‖ ^ 2 ∂P ≤ δ'x)
    (hconsY : ∫ ω, ‖Y ω - consensusProj (Y ω)‖ ^ 2 ∂P ≤ δ'y) :
    ∫ ω, ‖gyTil (X ω) (Y ω) (ξy ω) -
        stackedGradY gy (consensusProj (X ω)) (consensusProj (Y ω))‖ ^ 2 ∂P ≤
      stochSaddleDeltaYSq Lyx Lyy δ σ δ'x δ'y := by
  have : IsProbabilityMeasure Dy :=
    hξ_law ▸ (Measure.isProbabilityMeasure_map_iff hξm.aemeasurable).2 inferInstance
  have hS_iff := isBlockSmooth_iff.1 hS.isBlockSmooth_stackedSaddle
  have hg_sm : StronglyMeasurable (Function.uncurry (stackedGradY gy)) :=
    hS.isBlockSmooth_stackedSaddle.continuous_gradY.stronglyMeasurable
  let Z : Ω → NetSpace n Ex × NetSpace n Ey := fun ω ↦ (X ω, Y ω)
  let u : NetSpace n Ex × NetSpace n Ey → NetSpace n Ey :=
    fun p ↦ stackedGradY gy (consensusProj p.1) (consensusProj p.2)
  have hu_sm : StronglyMeasurable u :=
    (hS.isBlockSmooth_stackedSaddle.continuous_gradY.comp
      (continuous_consensusProj.prodMap continuous_consensusProj)).stronglyMeasurable
  have hgZ := memLp_stackedGradY_comp hS hX2 hY2
  have huZ : MemLp (u ∘ Z) 2 P := memLp_stackedGradY_comp hS
    ((consensusProjCLM n Ex).comp_memLp' hX2) ((consensusProjCLM n Ey).comp_memLp' hY2)
  have hfub := hOracle.integral_norm_sub_sq_eq hgyTil hg_sm (hXm.prodMk hYm) hξm hξ_law hindep
    hgZ hu_sm huZ
  have hnoise := hOracle.integral_noise_sq_le hgyTil (hXm.prodMk hYm) hξm hξ_law hindep
  have hM2 := (hOracle.memLp_oracleMean_comp hgyTil (hXm.prodMk hYm) hgZ).1
  have hdiffX_int : Integrable (fun ω ↦ ‖X ω - consensusProj (X ω)‖ ^ 2) P :=
    (hX2.sub ((consensusProjCLM n Ex).comp_memLp' hX2)).integrable_norm_pow (by decide)
  have hdiffY_int : Integrable (fun ω ↦ ‖Y ω - consensusProj (Y ω)‖ ^ 2) P :=
    (hY2.sub ((consensusProjCLM n Ey).comp_memLp' hY2)).integrable_norm_pow (by decide)
  have hdom : Integrable (fun ω ↦ 3 * δ ^ 2 +
      3 * localLip Lyy ^ 2 * ‖Y ω - consensusProj (Y ω)‖ ^ 2 +
      3 * localLip Lyx ^ 2 * ‖X ω - consensusProj (X ω)‖ ^ 2) P :=
    ((integrable_const _).add (hdiffY_int.const_mul _)).add (hdiffX_int.const_mul _)
  have hpt : ∀ ω : Ω, ‖oracleMean Dy (Function.uncurry gyTil) (Z ω) - u (Z ω)‖ ^ 2 ≤
      3 * δ ^ 2 + 3 * localLip Lyy ^ 2 * ‖Y ω - consensusProj (Y ω)‖ ^ 2 +
        3 * localLip Lyx ^ 2 * ‖X ω - consensusProj (X ω)‖ ^ 2 := fun ω ↦ by
    have h1 : ‖oracleMean Dy (Function.uncurry gyTil) (Z ω) -
        stackedGradY gy (X ω) (Y ω)‖ ≤ δ := by
      rw [oracleMean_apply]; exact hOracle.2.2.2.1 (Z ω)
    have h2 : ‖stackedGradY gy (X ω) (Y ω) -
        stackedGradY gy (X ω) (consensusProj (Y ω))‖ ≤
        localLip Lyy * ‖Y ω - consensusProj (Y ω)‖ := by
      simpa using hS_iff.2.2.2.2.2.2.2 (X ω) (X ω) (Y ω) (consensusProj (Y ω))
    have h3 : ‖stackedGradY gy (X ω) (consensusProj (Y ω)) - u (Z ω)‖ ≤
        localLip Lyx * ‖X ω - consensusProj (X ω)‖ := by
      simpa [u] using hS_iff.2.2.2.2.2.2.2 (X ω) (consensusProj (X ω))
        (consensusProj (Y ω)) (consensusProj (Y ω))
    have htri : ‖oracleMean Dy (Function.uncurry gyTil) (Z ω) - u (Z ω)‖ ≤
        δ + localLip Lyy * ‖Y ω - consensusProj (Y ω)‖ +
          localLip Lyx * ‖X ω - consensusProj (X ω)‖ := by
      linarith [norm_sub_le_norm_sub_add_norm_sub (oracleMean Dy (Function.uncurry gyTil) (Z ω))
          (stackedGradY gy (X ω) (Y ω)) (stackedGradY gy (X ω) (consensusProj (Y ω))),
        norm_sub_le_norm_sub_add_norm_sub (oracleMean Dy (Function.uncurry gyTil) (Z ω))
          (stackedGradY gy (X ω) (consensusProj (Y ω))) (u (Z ω))]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h3sq := add_three_sq_le_ig δ (localLip Lyy * ‖Y ω - consensusProj (Y ω)‖)
      (localLip Lyx * ‖X ω - consensusProj (X ω)‖)
    rw [mul_pow, mul_pow] at h3sq; linarith
  have hbias_le : ∫ ω, ‖oracleMean Dy (Function.uncurry gyTil) (Z ω) - u (Z ω)‖ ^ 2 ∂P ≤
      3 * δ ^ 2 + 3 * localLip Lyy ^ 2 * δ'y + 3 * localLip Lyx ^ 2 * δ'x := by
    calc ∫ ω, ‖oracleMean Dy (Function.uncurry gyTil) (Z ω) - u (Z ω)‖ ^ 2 ∂P
        ≤ ∫ ω, (3 * δ ^ 2 + 3 * localLip Lyy ^ 2 * ‖Y ω - consensusProj (Y ω)‖ ^ 2 +
            3 * localLip Lyx ^ 2 * ‖X ω - consensusProj (X ω)‖ ^ 2) ∂P :=
          integral_mono ((hM2.sub huZ).integrable_norm_pow (by decide)) hdom hpt
      _ = 3 * δ ^ 2 + 3 * localLip Lyy ^ 2 * ∫ ω, ‖Y ω - consensusProj (Y ω)‖ ^ 2 ∂P +
            3 * localLip Lyx ^ 2 * ∫ ω, ‖X ω - consensusProj (X ω)‖ ^ 2 ∂P := by
          have hI1 : Integrable (fun ω ↦
              3 * δ ^ 2 + 3 * localLip Lyy ^ 2 * ‖Y ω - consensusProj (Y ω)‖ ^ 2) P :=
            (integrable_const _).add (hdiffY_int.const_mul _)
          rw [integral_add hI1 (hdiffX_int.const_mul _),
            integral_add (integrable_const _) (hdiffY_int.const_mul _), integral_const,
            integral_const_mul, integral_const_mul, probReal_univ, one_smul]
      _ ≤ _ := by
          linarith [mul_le_mul_of_nonneg_left hconsY (by positivity : 0 ≤ 3 * localLip Lyy ^ 2),
            mul_le_mul_of_nonneg_left hconsX (by positivity : 0 ≤ 3 * localLip Lyx ^ 2)]
  change ∫ ω, ‖gyTil (X ω) (Y ω) (ξy ω) - u (Z ω)‖ ^ 2 ∂P ≤ _
  dsimp only [Z, Function.uncurry] at hfub hbias_le hnoise
  rw [hfub, stochSaddleDeltaYSq_apply]
  have hδ'x : 0 ≤ δ'x := (integral_nonneg fun _ ↦ sq_nonneg _).trans hconsX
  have hδ'y : 0 ≤ δ'y := (integral_nonneg fun _ ↦ sq_nonneg _).trans hconsY
  nlinarith [sq_nonneg δ, sq_nonneg σ, mul_nonneg (sq_nonneg (localLip Lyy)) hδ'y,
    mul_nonneg (sq_nonneg (localLip Lyx)) hδ'x]

private lemma integral_norm_le_sqrt_of_sq_le {F : Type*} [NormedAddCommGroup F] {Y : Ω → F}
    {δ' : ℝ} (hδ' : 0 < δ') (hY2 : MemLp Y 2 P) (hsq : ∫ ω, ‖Y ω‖ ^ 2 ∂P ≤ δ') :
    ∫ ω, ‖Y ω‖ ∂P ≤ Real.sqrt δ' := by
  set s := Real.sqrt δ'
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hδ'
  have hs_sq : s ^ 2 = δ' := Real.sq_sqrt hδ'.le
  have hY1 : Integrable (fun ω ↦ ‖Y ω‖) P := hY2.norm.integrable one_le_two
  have hY2_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := hY2.integrable_norm_pow (by decide)
  have hint : ∫ ω, (2 * s * ‖Y ω‖) ∂P ≤ ∫ ω, (‖Y ω‖ ^ 2 + δ') ∂P :=
    integral_mono (hY1.const_mul (2 * s)) (hY2_int.add (integrable_const δ')) fun ω ↦ by
      nlinarith [sq_nonneg (‖Y ω‖ - s), hs_sq]
  rw [integral_const_mul, integral_add hY2_int (integrable_const δ'), integral_const,
    probReal_univ, one_smul] at hint
  exact le_of_mul_le_mul_left (by nlinarith [hs_sq] : 2 * s * ∫ ω, ‖Y ω‖ ∂P ≤ 2 * s * s)
    (by positivity)

private lemma integral_norm_inner_preStep_sub_consensusProj_sq_le
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {μx μy δ σ δ'x δ'y γy gap_y_bnd GySq_bnd : ℝ}
    {gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {Ty : ℕ → ℕ} (t₀ : ℕ)
    {X : Ω → NetSpace n Ex} {Y₀ : Ω → NetSpace n Ey} {ξy : ℕ → Ω → Ξy} {B : Ω → ℝ}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    (hOracleY : IsBiasedGradOracle δ σ (Function.uncurry (stackedGradY gy)) Dy
      (Function.uncurry gyTil))
    (hgyTil : StronglyMeasurable (Function.uncurry (Function.uncurry gyTil)))
    (hγy₀ : 0 ≤ γy) (hXm : Measurable X) (hYm : Measurable Y₀)
    (hX2 : MemLp X 2 P) (hY₀2 : MemLp Y₀ 2 P)
    (hξy_meas : ∀ l, Measurable (ξy l)) (hξy_law : ∀ l, Measure.map (ξy l) P = Dy)
    (h_indep : ∀ l : ℕ, ProbabilityTheory.IndepFun
      (fun ω ↦ (X ω, mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy l ω)) (ξy l) P)
    (hX_cons : ∫ ω, ‖X ω - consensusProj (X ω)‖ ^ 2 ∂P ≤ δ'x)
    (hB_int : Integrable B P) (hB_le : ∫ ω, B ω ∂P ≤ GySq_bnd)
    (hB_pt : ∀ ω (yStar : Ey),
      sumSaddle φ (netAvg (X ω)) yStar = primalEnvelope (sumSaddle φ) (netAvg (X ω)) →
        ‖stackedGradY gy (consensusProj (X ω)) (consensusLift n yStar)‖ ^ 2 ≤ B ω)
    (j : ℕ)
    (hY_cons : ∫ ω, ‖mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j ω -
      consensusProj (mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j ω)‖ ^ 2 ∂P ≤ δ'y)
    (hgap_j : ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
        sumSaddle φ (netAvg (X ω))
          (netAvg (mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j ω))) ∂P ≤
      gap_y_bnd + stochSaddleDeltaYSq Lyx Lyy δ σ δ'x δ'y / (2 * μy * (n : ℝ))) :
    let ΔySq := stochSaddleDeltaYSq Lyx Lyy δ σ δ'x δ'y
    let Zj := mgdaInnerStochPreStep W gyTil γy Ty t₀ X Y₀ ξy j
    ∫ ω, ‖Zj ω - consensusProj (Zj ω)‖ ^ 2 ∂P ≤
      6 * γy ^ 2 * GySq_bnd + 2 * δ'y + 6 * γy ^ 2 * (1 + (localLip Lyy / μy) ^ 2) * ΔySq +
        (12 * γy ^ 2 * localLip Lyy ^ 2 / μy) * ((n : ℝ) * gap_y_bnd) := by
  intro ΔySq Zj
  set Yj := mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j
  have : IsProbabilityMeasure Dy :=
    hξy_law 0 ▸ (Measure.isProbabilityMeasure_map_iff (hξy_meas 0).aemeasurable).2 inferInstance
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hμy_pos : 0 < μy := hPL.muy_pos
  have hS_sum := hS.isBlockSmooth_sumSaddle
  have hS_stack := hS.isBlockSmooth_stackedSaddle
  have hLyy_nn : 0 ≤ localLip Lyy := localLip_nonneg fun i ↦ (hS i).2.2.2.1.le
  have hYj_m : Measurable Yj :=
    measurable_mgdaInnerStoch W γy Ty t₀ hgyTil hXm hYm hξy_meas j
  have hmLp := memLp_mgdaInnerStoch W γy Ty t₀ hS hOracleY hgyTil hXm hYm hX2 hY₀2
    hξy_meas hξy_law h_indep
  have hYj2 : MemLp Yj 2 P := hmLp.1 j
  have hZj2 : MemLp Zj 2 P := hmLp.2 j
  have hpt : ∀ ω : Ω, ‖Zj ω - consensusProj (Zj ω)‖ ^ 2 ≤
      2 * ‖Yj ω - consensusProj (Yj ω)‖ ^ 2 +
        6 * γy ^ 2 * ‖gyTil (X ω) (Yj ω) (ξy j ω) -
          stackedGradY gy (consensusProj (X ω)) (consensusProj (Yj ω))‖ ^ 2 +
        6 * γy ^ 2 * localLip Lyy ^ 2 * (n : ℝ) * ((2 / μy) *
          (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
            sumSaddle φ (netAvg (X ω)) (netAvg (Yj ω)))) +
        6 * γy ^ 2 * B ω := fun ω ↦ by
    have hproj_le : ‖Zj ω - consensusProj (Zj ω)‖ ^ 2 ≤ ‖Zj ω - consensusProj (Yj ω)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_consensusProj_le_of_mem_consensusSubspace (Zj ω)
          (consensusProj_mem_consensusSubspace (Yj ω))) 2
    have hstep1 : ‖Zj ω - consensusProj (Yj ω)‖ ^ 2 ≤
        2 * ‖Yj ω - consensusProj (Yj ω)‖ ^ 2 + 2 * γy ^ 2 * ‖gyTil (X ω) (Yj ω) (ξy j ω)‖ ^ 2 := by
      rw [show Zj ω - consensusProj (Yj ω) =
          (Yj ω - consensusProj (Yj ω)) + γy • gyTil (X ω) (Yj ω) (ξy j ω) by
        dsimp only [Zj, Yj]; rw [mgdaInnerStochPreStep_apply]; abel]
      refine (norm_add_sq_le_two_mul_ig _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hγy₀, mul_pow, mul_assoc]
    have hyStar_all : ∀ yStar ∈ optSet (fun y ↦ -sumSaddle φ (netAvg (X ω)) y)
          (-primalEnvelope (sumSaddle φ) (netAvg (X ω))),
        ‖gyTil (X ω) (Yj ω) (ξy j ω)‖ ^ 2 ≤
          3 * ‖gyTil (X ω) (Yj ω) (ξy j ω) -
              stackedGradY gy (consensusProj (X ω)) (consensusProj (Yj ω))‖ ^ 2 +
            3 * B ω +
            3 * localLip Lyy ^ 2 * (n : ℝ) * dist (netAvg (Yj ω)) yStar ^ 2 := fun yStar hyS ↦ by
      have hyS_eq : sumSaddle φ (netAvg (X ω)) yStar =
          primalEnvelope (sumSaddle φ) (netAvg (X ω)) := by
        rw [mem_optSet_iff] at hyS; linarith
      let u1 := gyTil (X ω) (Yj ω) (ξy j ω) -
        stackedGradY gy (consensusProj (X ω)) (consensusProj (Yj ω))
      let u2 := stackedGradY gy (consensusProj (X ω)) (consensusProj (Yj ω)) -
        stackedGradY gy (consensusProj (X ω)) (consensusLift n yStar)
      let u3 := stackedGradY gy (consensusProj (X ω)) (consensusLift n yStar)
      have h3 := norm_add_three_sq_le_ig u1 u2 u3
      rw [show u1 + u2 + u3 = gyTil (X ω) (Yj ω) (ξy j ω) by dsimp [u1, u2, u3]; abel] at h3
      have hu2 : ‖u2‖ ^ 2 ≤ localLip Lyy ^ 2 * (n : ℝ) * dist (netAvg (Yj ω)) yStar ^ 2 := by
        have hlip : ‖u2‖ ≤ localLip Lyy * (Real.sqrt n * ‖netAvg (Yj ω) - yStar‖) := by
          have hl := (isBlockSmooth_iff.1 hS_stack).2.2.2.2.2.2.2 (consensusProj (X ω))
            (consensusProj (X ω)) (consensusProj (Yj ω)) (consensusLift n yStar)
          rw [sub_self, norm_zero, mul_zero, zero_add] at hl
          rwa [consensusProj_def (Yj ω), ← consensusLift_sub, norm_consensusLift] at hl
        rw [dist_eq_norm]
        exact (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans_eq
          (by rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring)
      linarith [hB_pt ω yStar hyS_eq]
    have hinf_sq := le_of_forall_mem_dist_sq_ig (hPL.primalArgmax_nonempty hS_sum (netAvg (X ω)))
      (by positivity : 0 ≤ 3 * localLip Lyy ^ 2 * (n : ℝ)) hyStar_all
    have hqg := infDist_optSet_sq_le (hS_sum.hasLipschitzGrad_neg_snd (netAvg (X ω)))
      (hPL.isPolyakLojasiewicz_neg_snd hS_sum (netAvg (X ω))) (netAvg (Yj ω))
    rw [show -sumSaddle φ (netAvg (X ω)) (netAvg (Yj ω)) -
        -primalEnvelope (sumSaddle φ) (netAvg (X ω)) =
        primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
          sumSaddle φ (netAvg (X ω)) (netAvg (Yj ω)) by ring] at hqg
    have hmul_qg := mul_le_mul_of_nonneg_left hqg
      (by positivity : 0 ≤ 3 * localLip Lyy ^ 2 * (n : ℝ))
    have hgy_qg : ‖gyTil (X ω) (Yj ω) (ξy j ω)‖ ^ 2 ≤
        3 * ‖gyTil (X ω) (Yj ω) (ξy j ω) -
          stackedGradY gy (consensusProj (X ω)) (consensusProj (Yj ω))‖ ^ 2 +
        3 * localLip Lyy ^ 2 * (n : ℝ) * ((2 / μy) *
          (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
            sumSaddle φ (netAvg (X ω)) (netAvg (Yj ω)))) +
        3 * B ω := by linarith
    linarith [mul_le_mul_of_nonneg_left hgy_qg (by positivity : 0 ≤ 2 * γy ^ 2)]
  have hprojX2 : MemLp (fun ω ↦ consensusProj (X ω)) 2 P :=
    (consensusProjCLM n Ex).comp_memLp' hX2
  have hprojYj2 : MemLp (fun ω ↦ consensusProj (Yj ω)) 2 P :=
    (consensusProjCLM n Ey).comp_memLp' hYj2
  have hgyTil2 : MemLp (fun ω ↦ gyTil (X ω) (Yj ω) (ξy j ω)) 2 P :=
    memLp_gyTil_comp hS hOracleY hgyTil hXm hYj_m hX2 hYj2 (hξy_meas j) (hξy_law j) (h_indep j)
  have hIZ : Integrable (fun ω ↦ ‖Zj ω - consensusProj (Zj ω)‖ ^ 2) P :=
    (hZj2.sub ((consensusProjCLM n Ey).comp_memLp' hZj2)).integrable_norm_pow (by decide)
  let f1 : Ω → ℝ := fun ω ↦ 2 * ‖Yj ω - consensusProj (Yj ω)‖ ^ 2
  let f2 : Ω → ℝ := fun ω ↦ 6 * γy ^ 2 * ‖gyTil (X ω) (Yj ω) (ξy j ω) -
    stackedGradY gy (consensusProj (X ω)) (consensusProj (Yj ω))‖ ^ 2
  let f3 : Ω → ℝ := fun ω ↦ 6 * γy ^ 2 * localLip Lyy ^ 2 * (n : ℝ) * ((2 / μy) *
    (primalEnvelope (sumSaddle φ) (netAvg (X ω)) - sumSaddle φ (netAvg (X ω)) (netAvg (Yj ω))))
  let f4 : Ω → ℝ := fun ω ↦ 6 * γy ^ 2 * B ω
  have hI1 : Integrable f1 P := ((hYj2.sub hprojYj2).integrable_norm_pow (by decide)).const_mul 2
  have hI2 : Integrable f2 P :=
    ((hgyTil2.sub (memLp_stackedGradY_comp hS hprojX2 hprojYj2)).integrable_norm_pow
      (by decide)).const_mul _
  have hI3 : Integrable f3 P :=
    ((integrable_primalEnvelope_sub_sumSaddle hS hPL ((netAvgCLM n Ex).comp_memLp' hX2)
      ((netAvgCLM n Ey).comp_memLp' hYj2)).const_mul (2 / μy)).const_mul _
  have hI4 : Integrable f4 P := hB_int.const_mul _
  have hI12 : Integrable (fun ω ↦ f1 ω + f2 ω) P := hI1.add hI2
  have hI123 : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω) P := hI12.add hI3
  have hI1234 : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω + f4 ω) P := hI123.add hI4
  have hint := integral_mono hIZ hI1234 hpt
  rw [integral_add hI123 hI4, integral_add hI12 hI3, integral_add hI1 hI2] at hint
  dsimp only [f1, f2, f3, f4] at hint
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul] at hint
  have horacle_err : ∫ ω, ‖gyTil (X ω) (Yj ω) (ξy j ω) -
      stackedGradY gy (consensusProj (X ω)) (consensusProj (Yj ω))‖ ^ 2 ∂P ≤ ΔySq :=
    inner_oracle_sub_consensusProj_sq_le hS hOracleY hgyTil hXm hYj_m hX2 hYj2
      (hξy_meas j) (hξy_law j) (h_indep j) hX_cons hY_cons
  have hterm3 : 6 * γy ^ 2 * localLip Lyy ^ 2 * (n : ℝ) * ((2 / μy) * ∫ ω,
      (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
        sumSaddle φ (netAvg (X ω)) (netAvg (Yj ω))) ∂P) ≤
      6 * γy ^ 2 * (localLip Lyy / μy) ^ 2 * ΔySq +
        (12 * γy ^ 2 * localLip Lyy ^ 2 / μy) * ((n : ℝ) * gap_y_bnd) := by
    calc 6 * γy ^ 2 * localLip Lyy ^ 2 * (n : ℝ) * ((2 / μy) * ∫ ω,
          (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
            sumSaddle φ (netAvg (X ω)) (netAvg (Yj ω))) ∂P)
        ≤ 6 * γy ^ 2 * localLip Lyy ^ 2 * (n : ℝ) *
            ((2 / μy) * (gap_y_bnd + ΔySq / (2 * μy * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hgap_j (div_pos two_pos hμy_pos).le) (by positivity)
      _ = 6 * γy ^ 2 * (localLip Lyy / μy) ^ 2 * ΔySq +
            (12 * γy ^ 2 * localLip Lyy ^ 2 / μy) * ((n : ℝ) * gap_y_bnd) := by
          have := hμy_pos.ne'; have := hn_pos.ne'; field_simp; ring
  have hB_mul := mul_le_mul_of_nonneg_left hB_le (by positivity : 0 ≤ 6 * γy ^ 2)
  have hor_mul := mul_le_mul_of_nonneg_left horacle_err (by positivity : 0 ≤ 6 * γy ^ 2)
  have hcons_mul := mul_le_mul_of_nonneg_left hY_cons zero_le_two
  linarith

/-- Uniform stochastic inner-loop consensus invariance and expected dual-gap convergence rate from
random `(X, Y₀)` states under `commSteps` communication rounds. -/
theorem mgdaInnerStoch_invariance_and_rate
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {μx μy δ σ δ'x δ'y γy gap_y_bnd GySq_bnd : ℝ}
    {gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey}
    {G : ℕ → SimpleGraph (Fin n)} {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {τ : ℕ} {lam : ℝ}
    {Ty : ℕ → ℕ} (t₀ : ℕ) {X : Ω → NetSpace n Ex} {Y₀ : Ω → NetSpace n Ey}
    {ξy : ℕ → Ω → Ξy} {B : Ω → ℝ}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    (hOracleY : IsBiasedGradOracle δ σ (Function.uncurry (stackedGradY gy)) Dy
      (Function.uncurry gyTil))
    (hgyTil : StronglyMeasurable (Function.uncurry (Function.uncurry gyTil)))
    (hW : IsMixingMatrixSeq G W τ lam) (hδ'x : 0 ≤ δ'x) (hδ'y : 0 < δ'y)
    (hγy₀ : 0 ≤ γy) (hγyL : γy ≤ (globalLip Lyy)⁻¹)
    (hXm : Measurable X) (hYm : Measurable Y₀) (hX2 : MemLp X 2 P) (hY2 : MemLp Y₀ 2 P)
    (hξy_meas : ∀ j, Measurable (ξy j)) (hξy_law : ∀ j, Measure.map (ξy j) P = Dy)
    (h_indep : ∀ j : ℕ, ProbabilityTheory.IndepFun
      (fun ω ↦ (X ω, mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j ω)) (ξy j) P)
    (hX_cons : ∫ ω, ‖X ω - consensusProj (X ω)‖ ^ 2 ∂P ≤ δ'x)
    (hY₀_cons : ∫ ω, ‖Y₀ ω - consensusProj (Y₀ ω)‖ ^ 2 ∂P ≤ δ'y)
    (hgap_y0 : ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
        sumSaddle φ (netAvg (X ω)) (netAvg (Y₀ ω))) ∂P ≤ gap_y_bnd)
    (hB_int : Integrable B P)
    (hB_le : ∫ ω, B ω ∂P ≤ GySq_bnd)
    (hB_pt : ∀ ω (yStar : Ey),
      sumSaddle φ (netAvg (X ω)) yStar = primalEnvelope (sumSaddle φ) (netAvg (X ω)) →
        ‖stackedGradY gy (consensusProj (X ω)) (consensusLift n yStar)‖ ^ 2 ≤ B ω)
    (hdvd : ∀ j : ℕ, τ ∣ Ty j)
    (hTy : ∀ j : ℕ,
      let ΔySq := stochSaddleDeltaYSq Lyx Lyy δ σ δ'x δ'y
      commSteps τ lam
        (6 * γy ^ 2 * GySq_bnd + 2 * δ'y + 6 * γy ^ 2 * (1 + (localLip Lyy / μy) ^ 2) * ΔySq +
          (12 * γy ^ 2 * localLip Lyy ^ 2 / μy) * ((n : ℝ) * gap_y_bnd))
        δ'y ≤ Ty j) :
    let Y := mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy
    let ΔySq := stochSaddleDeltaYSq Lyx Lyy δ σ δ'x δ'y
    (∀ j : ℕ, ∫ ω, ‖Y j ω - consensusProj (Y j ω)‖ ^ 2 ∂P ≤ δ'y) ∧
      (∀ j : ℕ, ∫ ω, ‖Y j ω - consensusProj (Y j ω)‖ ∂P ≤ Real.sqrt δ'y) ∧
      (∀ j : ℕ, ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
          sumSaddle φ (netAvg (X ω)) (netAvg (Y j ω))) ∂P ≤
        (1 - γy * μy) ^ j * ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
            sumSaddle φ (netAvg (X ω)) (netAvg (Y₀ ω))) ∂P +
          ΔySq / (2 * μy * (n : ℝ))) := by
  intro Y ΔySq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hμy_pos : 0 < μy := hPL.muy_pos
  have hLyy_pos : 0 < globalLip Lyy := globalLip_pos fun i ↦ (hS i).2.2.2.1
  have hΔy_nn : 0 ≤ ΔySq := stochSaddleDeltaYSq_nonneg hδ'x hδ'y.le
  have hS_sum := hS.isBlockSmooth_sumSaddle
  have hmLp := memLp_mgdaInnerStoch W γy Ty t₀ hS hOracleY hgyTil hXm hYm hX2 hY2
    hξy_meas hξy_law h_indep
  have hgap0_nn : 0 ≤ ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
      sumSaddle φ (netAvg (X ω)) (netAvg (Y₀ ω))) ∂P :=
    integral_nonneg fun ω ↦ sub_nonneg.2 (le_primalEnvelope hPL _ _)
  have hinv_next : ∀ j : ℕ,
      ∫ ω, ‖Y j ω - consensusProj (Y j ω)‖ ^ 2 ∂P ≤ δ'y →
      ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
        sumSaddle φ (netAvg (X ω)) (netAvg (Y j ω))) ∂P ≤
        gap_y_bnd + ΔySq / (2 * μy * (n : ℝ)) →
      ∫ ω, ‖Y (j + 1) ω - consensusProj (Y (j + 1) ω)‖ ^ 2 ∂P ≤ δ'y := fun j hcons_j hgap_j ↦ by
    have hZ_sq := integral_norm_inner_preStep_sub_consensusProj_sq_le t₀ hS hPL hOracleY hgyTil
      hγy₀ hXm hYm hX2 hY2 hξy_meas hξy_law h_indep hX_cons hB_int hB_le hB_pt j hcons_j hgap_j
    have hZj2 := hmLp.2 j
    have hZj_int : Integrable (fun ω ↦
        ‖mgdaInnerStochPreStep W gyTil γy Ty t₀ X Y₀ ξy j ω -
          consensusProj (mgdaInnerStochPreStep W gyTil γy Ty t₀ X Y₀ ξy j ω)‖ ^ 2) P :=
      (hZj2.sub ((consensusProjCLM n Ey).comp_memLp' hZj2)).integrable_norm_pow (by decide)
    have heq : (fun ω ↦ ‖Y (j + 1) ω - consensusProj (Y (j + 1) ω)‖ ^ 2) = fun ω ↦
        ‖consensusRun W (t₀ + commClock Ty j) (Ty j)
            (mgdaInnerStochPreStep W gyTil γy Ty t₀ X Y₀ ξy j ω) -
          consensusProj (mgdaInnerStochPreStep W gyTil γy Ty t₀ X Y₀ ξy j ω)‖ ^ 2 := by
      ext ω; dsimp only [Y]
      rw [mgdaInnerStoch_preStep, consensusProj_consensusRun hW.one_vecMul]
    rw [heq]
    exact hW.integral_norm_consensusRun_sub_consensusProj_sq_le_of_commSteps_le
      (t₀ + commClock Ty j) hδ'y (hdvd j) (hTy j) hZj2.aestronglyMeasurable hZj_int hZ_sq
  have hmain : ∀ j : ℕ,
      ∫ ω, ‖Y j ω - consensusProj (Y j ω)‖ ^ 2 ∂P ≤ δ'y ∧
      ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
        sumSaddle φ (netAvg (X ω)) (netAvg (Y j ω))) ∂P ≤
        (1 - γy * μy) ^ j * ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
            sumSaddle φ (netAvg (X ω)) (netAvg (Y₀ ω))) ∂P +
          ΔySq / (2 * μy * (n : ℝ)) := by
    by_cases hne : ∃ x y, -sumSaddle φ x y ≠ -primalEnvelope (sumSaddle φ) x
    · obtain ⟨x₀, y₀, hne_xy⟩ := hne
      obtain ⟨yStar, hyStar⟩ := hPL.primalArgmax_nonempty hS_sum x₀
      have hμyL : μy ≤ globalLip Lyy := mu_le_of_hasLipschitzGrad_of_isPolyakLojasiewicz
        (hS_sum.hasLipschitzGrad_neg_snd x₀) (hPL.isPolyakLojasiewicz_neg_snd hS_sum x₀)
        hyStar ⟨y₀, hne_xy⟩
      have h1_nn : 0 ≤ 1 - γy * μy := by
        have hγμ : γy * μy ≤ (globalLip Lyy)⁻¹ * globalLip Lyy :=
          mul_le_mul hγyL hμyL hμy_pos.le (inv_pos.mpr hLyy_pos).le
        rw [inv_mul_cancel₀ hLyy_pos.ne'] at hγμ; linarith
      have h1_le : 1 - γy * μy ≤ 1 := by linarith [mul_nonneg hγy₀ hμy_pos.le]
      intro j
      induction j with
      | zero =>
        refine ⟨by simpa only [Y, mgdaInnerStoch_zero] using hY₀_cons, ?_⟩
        simp only [Y, mgdaInnerStoch_zero, pow_zero, one_mul]
        linarith [show 0 ≤ ΔySq / (2 * μy * (n : ℝ)) by positivity]
      | succ j ih =>
        have hgap_j_bnd : ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
            sumSaddle φ (netAvg (X ω)) (netAvg (Y j ω))) ∂P ≤
            gap_y_bnd + ΔySq / (2 * μy * (n : ℝ)) := by
          have hm := (mul_le_mul_of_nonneg_right (pow_le_one₀ (n := j) h1_nn h1_le) hgap0_nn).trans
            (by simpa only [one_mul] using hgap_y0)
          linarith [ih.2]
        have hcons_next := hinv_next j ih.1 hgap_j_bnd
        have hYj_m : Measurable (Y j) :=
          measurable_mgdaInnerStoch W γy Ty t₀ hgyTil hXm hYm hξy_meas j
        have hest := est_noise_saddle_Y_le hS hOracleY hgyTil hXm hYj_m hX2 (hmLp.1 j)
          (hξy_meas j) (hξy_law j) (h_indep j) hδ'x hδ'y.le hX_cons ih.1
        set gY := fun ω ↦ netAvg (gyTil (X ω) (Y j ω) (ξy j ω))
        set bSq := ∫ ω, ‖(P[gY | MeasurableSpace.comap
          (fun ω ↦ (netAvg (X ω), netAvg (Y j ω))) inferInstance]) ω -
          sumGradY gy (netAvg (X ω)) (netAvg (Y j ω))‖ ^ 2 ∂P
        set sSq := ∫ ω, ‖(P[gY | MeasurableSpace.comap
          (fun ω ↦ (netAvg (X ω), netAvg (Y j ω))) inferInstance]) ω - gY ω‖ ^ 2 ∂P
        have hstep_pl : ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
              sumSaddle φ (netAvg (X ω)) (netAvg (Y (j + 1) ω))) ∂P ≤
            (1 - γy * μy) * ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
              sumSaddle φ (netAvg (X ω)) (netAvg (Y j ω))) ∂P +
              (γy / 2) * bSq + (globalLip Lyy * γy ^ 2 / 2) * sSq :=
          stoch_inner_pl_step_le hS hPL hγy₀ hγyL
            (continuous_netAvg.measurable.comp hXm) ((netAvgCLM n Ex).comp_memLp' hX2)
            (continuous_netAvg.measurable.comp hYj_m) ((netAvgCLM n Ey).comp_memLp' (hmLp.1 j))
            ((netAvgCLM n Ey).comp_memLp' (hmLp.1 (j + 1))) hest.1
            (fun ω ↦ netAvg_mgdaInnerStoch_succ hW.one_vecMul gyTil γy Ty t₀ X Y₀ ξy j ω)
        have hLγ : globalLip Lyy * γy ≤ 1 :=
          (mul_le_mul_of_nonneg_left hγyL hLyy_pos.le).trans_eq (mul_inv_cancel₀ hLyy_pos.ne')
        have herr : (γy / 2) * bSq + (globalLip Lyy * γy ^ 2 / 2) * sSq ≤
            (γy / 2) * (ΔySq / (n : ℝ)) := by
          have hs_nn : 0 ≤ sSq := integral_nonneg fun _ ↦ sq_nonneg _
          have h1 : globalLip Lyy * γy ^ 2 / 2 * sSq ≤ γy / 2 * sSq := by
            have := mul_le_mul_of_nonneg_right hLγ (by positivity : 0 ≤ γy / 2)
            nlinarith
          have h2 : γy / 2 * (bSq + sSq) ≤ γy / 2 * (ΔySq / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hest.2.2.2.2 (by positivity : 0 ≤ γy / 2)
          linarith
        have hfp : (1 - γy * μy) * (ΔySq / (2 * μy * (n : ℝ))) + (γy / 2) * (ΔySq / (n : ℝ)) =
            ΔySq / (2 * μy * (n : ℝ)) := by
          have := hμy_pos.ne'; have := hn_pos.ne'; field_simp; ring
        have hmul := mul_le_mul_of_nonneg_left ih.2 h1_nn
        have halg : (1 - γy * μy) ^ (j + 1) * ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
              sumSaddle φ (netAvg (X ω)) (netAvg (Y₀ ω))) ∂P +
            ΔySq / (2 * μy * (n : ℝ)) =
            (1 - γy * μy) * ((1 - γy * μy) ^ j *
              ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
                sumSaddle φ (netAvg (X ω)) (netAvg (Y₀ ω))) ∂P +
              ΔySq / (2 * μy * (n : ℝ))) + (γy / 2) * (ΔySq / (n : ℝ)) := by
          rw [mul_add, ← mul_assoc, ← pow_succ', add_assoc, hfp]
        exact ⟨hcons_next, by linarith⟩
    · push Not at hne
      have hgap_zero : ∀ j : ℕ, ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
          sumSaddle φ (netAvg (X ω)) (netAvg (Y j ω))) ∂P = 0 := fun j ↦ by
        simp_rw [show ∀ ω, primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
            sumSaddle φ (netAvg (X ω)) (netAvg (Y j ω)) = 0 from
          fun ω ↦ by linarith [hne (netAvg (X ω)) (netAvg (Y j ω))]]
        exact integral_zero _ _
      have hgap_zero0 : ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
          sumSaddle φ (netAvg (X ω)) (netAvg (Y₀ ω))) ∂P = 0 := by
        simp_rw [show ∀ ω, primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
            sumSaddle φ (netAvg (X ω)) (netAvg (Y₀ ω)) = 0 from
          fun ω ↦ by linarith [hne (netAvg (X ω)) (netAvg (Y₀ ω))]]
        exact integral_zero _ _
      intro j
      induction j with
      | zero =>
        refine ⟨by simpa only [Y, mgdaInnerStoch_zero] using hY₀_cons, ?_⟩
        rw [hgap_zero 0, hgap_zero0, mul_zero, zero_add]; positivity
      | succ j ih =>
        have hgap_j_bnd : ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
            sumSaddle φ (netAvg (X ω)) (netAvg (Y j ω))) ∂P ≤
            gap_y_bnd + ΔySq / (2 * μy * (n : ℝ)) := by
          rw [hgap_zero]; linarith [show 0 ≤ ΔySq / (2 * μy * (n : ℝ)) by positivity]
        refine ⟨hinv_next j ih.1 hgap_j_bnd, ?_⟩
        rw [hgap_zero (j + 1), hgap_zero0, mul_zero, zero_add]; positivity
  refine ⟨fun j ↦ (hmain j).1, fun j ↦ ?_, fun j ↦ (hmain j).2⟩
  exact integral_norm_le_sqrt_of_sq_le hδ'y
    ((hmLp.1 j).sub ((consensusProjCLM n Ey).comp_memLp' (hmLp.1 j))) (hmain j).1

end StochInnerGuarantee

end Papers.arxiv_2210_03810
