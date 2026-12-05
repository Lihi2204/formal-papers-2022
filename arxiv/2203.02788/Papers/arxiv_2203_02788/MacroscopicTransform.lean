module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iasson Karafyllis, Dionysis Theodosis,
   Markos Papageorgiou, "Constructing Artificial Traffic Fluids by Designing Cruise
   Controllers", arXiv:2203.02788 (v1), https://arxiv.org/abs/2203.02788. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2203_02788.MacroscopicModels

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Speed-Like Coordinate Transformation and Isentropic-Like PRCC System (`arXiv:2203.02788`)

Formalizes the speed-like diffeomorphism $w = g(v) = \int_{v^*}^v q(s)\,ds : (0, v_{\max}) \to
\mathbb{R}$, its exact rational-plus-logarithmic closed form, boundary blow-ups, smooth inverse
$g^{-1} : \mathbb{R} \to (0, v_{\max})$, equivalence between the PRCC macroscopic PDE system and
the transformed isentropic-like compressible-fluid PDE system, and a genuine-carrier counterexample
to the literal printed relaxation argument in equation `(4.10)` under standard Lean axioms.

## Main declarations

In `namespace Papers.arxiv_2203_02788`:
* `macroSpeedMap`, `macroSpeedMap_self`, `macroSpeedMap_eq_closedForm`,
  `hasDerivAt_macroSpeedMap`, `contDiffOn_macroSpeedMap`, `strictMonoOn_macroSpeedMap`,
  `tendsto_macroSpeedMap_nhdsGT_zero`, `tendsto_macroSpeedMap_nhdsLT_vMax`,
  `surjOn_macroSpeedMap`: speed-like coordinate transformation $g(v) = \int_{v^*}^v q(s)\,ds$.
* `macroSpeedInv`, `macroSpeedInv_mem_Ioo`, `macroSpeedMap_macroSpeedInv`,
  `macroSpeedInv_macroSpeedMap`, `macroSpeedInv_zero`, `strictMono_macroSpeedInv`,
  `hasDerivAt_macroSpeedInv`, `contDiff_macroSpeedInv`: smooth inverse diffeomorphism
  $g^{-1} : \mathbb{R} \to (0, v_{\max})$.
* `SatisfiesTransformedMacroPRCC`, `SatisfiesPrintedEq410`, `satisfiesMacroPRCC_iff_transformed`,
  `satisfiesTransformedMacroPRCC_iff_macroPRCC`: equivalence between `(4.3)`–`(4.4)` and `(4.9)`
  plus repaired `(4.10)`.
* `not_satisfiesPrintedEq410_of_equilibrium`, `erratum_4_10_counterexample`: genuine-carrier
  refutation of the literal printed relaxation term $-\rho f(g^{-1}(w))$ in `(4.10)` at uniform
  free-flow equilibrium.

## Source correspondence

From `2-D_ACC_SCL.tex` (`arXiv:2203.02788v1`, 2022):
* Section 4 (`\eqref{GrindEQ__4_7_}`–`\eqref{GrindEQ__4_10_}`): `macroSpeedMap`, `macroSpeedInv`,
  `SatisfiesTransformedMacroPRCC`, `satisfiesMacroPRCC_iff_transformed`,
  `erratum_4_10_counterexample`.

## Formalization Notes

* Section 4, equation `\eqref{GrindEQ__4_10_}` (`2-D_ACC_SCL.tex`, line 412 of
  `arXiv:2203.02788v1`): the relaxation term on the right-hand side is printed as
  $-\rho f(g^{-1}(w))$ instead of $-\rho f(g^{-1}(w) - v^*)$. Substituting $v = g^{-1}(w)$ into
  `\eqref{GrindEQ__4_4_}` (which has $-f(v - v^*)$) yields $-\rho f(g^{-1}(w) - v^*)$, verified in
  `satisfiesMacroPRCC_iff_transformed`; at the stationary equilibrium $\rho \equiv \bar{\rho}$,
  $v \equiv v^*$ ($w \equiv 0$, $g^{-1}(0) = v^* > 0$), any admissible relaxation function $f$
  with $x f(x) > 0$ for $x \neq 0$ gives $-\bar{\rho} f(v^*) < 0 \neq 0$, formalized in
  `not_satisfiesPrintedEq410_of_equilibrium` and `erratum_4_10_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_02788

open Filter MeasureTheory Set Topology

/-! ### 1. Speed-Like Coordinate Map `w = g(v)` and Smooth Inverse `g⁻¹(w)` -/

section SpeedTransformation

/-- Speed-like coordinate `g(v) = ∫ s in vStar..v, macroQ vMax vStar s` (`(4.7)`–`(4.8)`). -/
def macroSpeedMap (vMax vStar v : ℝ) : ℝ :=
  ∫ s in vStar..v, macroQ vMax vStar s

lemma macroSpeedMap_def (vMax vStar v : ℝ) :
    macroSpeedMap vMax vStar v = ∫ s in vStar..v, macroQ vMax vStar s := by rfl

@[simp, grind =] theorem macroSpeedMap_self (vMax vStar : ℝ) :
    macroSpeedMap vMax vStar vStar = 0 :=
  intervalIntegral.integral_same

private def macroSpeedAntideriv (vMax vStar s : ℝ) : ℝ :=
  (s - vStar) / (2 * s * (vMax - s)) +
    (1 / (2 * vMax)) * (Real.log (s / (vMax - s)) - Real.log (vStar / (vMax - vStar)))

private lemma macroSpeedAntideriv_vStar (vMax vStar : ℝ) :
    macroSpeedAntideriv vMax vStar vStar = 0 := by
  simp [macroSpeedAntideriv]

private lemma hasDerivAt_macroSpeedAntideriv {vMax vStar s : ℝ} (hvStar : 0 < vStar)
    (hvMax : vStar < vMax) (hs : s ∈ Ioo 0 vMax) :
    HasDerivAt (macroSpeedAntideriv vMax vStar) (macroQ vMax vStar s) s := by
  have hvMax_pos : 0 < vMax := hvStar.trans hvMax
  have hs_ne : s ≠ 0 := hs.1.ne'
  have hsub_pos : 0 < vMax - s := sub_pos.mpr hs.2
  have hsub_ne : vMax - s ≠ 0 := hsub_pos.ne'
  have hden1_ne : 2 * s * (vMax - s) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hs_ne) hsub_ne
  have hsub_der : HasDerivAt (fun x ↦ vMax - x) (-1) s :=
    ((hasDerivAt_const s vMax).sub (hasDerivAt_id' s)).congr_deriv (by ring)
  have hden1_der : HasDerivAt (fun x ↦ 2 * x * (vMax - x)) (2 * (vMax - 2 * s)) s :=
    (((hasDerivAt_id' s).const_mul 2).mul hsub_der).congr_deriv (by ring)
  have hrat : HasDerivAt (fun x ↦ (x - vStar) / (2 * x * (vMax - x)))
      ((s ^ 2 - 2 * vStar * s + vStar * vMax) / (2 * (vMax - s) ^ 2 * s ^ 2)) s := by
    refine (((hasDerivAt_id' s).sub_const vStar).div hden1_der hden1_ne).congr_deriv ?_
    field_simp [hs_ne, hsub_ne]; ring
  have hquot_der : HasDerivAt (fun x ↦ x / (vMax - x)) (vMax / (vMax - s) ^ 2) s := by
    refine ((hasDerivAt_id' s).div hsub_der hsub_ne).congr_deriv ?_
    field_simp [hsub_ne]; ring
  have hlog : HasDerivAt
      (fun x ↦ (1 / (2 * vMax)) * (Real.log (x / (vMax - x)) -
        Real.log (vStar / (vMax - vStar))))
      ((vMax * s - s ^ 2) / (2 * (vMax - s) ^ 2 * s ^ 2)) s := by
    have h1 := ((hquot_der.log (div_pos hs.1 hsub_pos).ne').sub_const
      (Real.log (vStar / (vMax - vStar)))).const_mul (1 / (2 * vMax))
    refine h1.congr_deriv ?_
    have hvMax_ne : vMax ≠ 0 := hvMax_pos.ne'
    field_simp [hs_ne, hsub_ne, hvMax_ne]
  exact (hrat.add hlog).congr_deriv (by rw [macroQ_def]; ring)

/-- Exact closed-form evaluation of `macroSpeedMap vMax vStar v` on `(0, vMax)`. -/
theorem macroSpeedMap_eq_closedForm {vMax vStar v : ℝ} (hvStar : 0 < vStar) (hvMax : vStar < vMax)
    (hv : v ∈ Ioo 0 vMax) :
    macroSpeedMap vMax vStar v =
      (v - vStar) / (2 * v * (vMax - v)) +
        (1 / (2 * vMax)) * (Real.log (v / (vMax - v)) - Real.log (vStar / (vMax - vStar))) := by
  have huIcc : uIcc vStar v ⊆ Ioo 0 vMax := fun s hs ↦
    ⟨(lt_min hvStar hv.1).trans_le hs.1, hs.2.trans_lt (max_lt hvMax hv.2)⟩
  have hint : IntervalIntegrable (macroQ vMax vStar) volume vStar v :=
    ((contDiffOn_macroQ vMax vStar).continuousOn.mono huIcc).intervalIntegrable
  rw [macroSpeedMap_def, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hasDerivAt_macroSpeedAntideriv hvStar hvMax (huIcc hs)) hint,
    macroSpeedAntideriv_vStar, sub_zero, macroSpeedAntideriv]

/-- `macroSpeedMap vMax vStar` has derivative `macroQ vMax vStar v` at every `v ∈ (0, vMax)`. -/
theorem hasDerivAt_macroSpeedMap {vMax vStar v : ℝ} (hvStar : 0 < vStar) (hvMax : vStar < vMax)
    (hv : v ∈ Ioo 0 vMax) :
    HasDerivAt (macroSpeedMap vMax vStar) (macroQ vMax vStar v) v :=
  (hasDerivAt_macroSpeedAntideriv hvStar hvMax hv).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hv) fun s hs ↦
      show macroSpeedMap vMax vStar s = macroSpeedAntideriv vMax vStar s from
        macroSpeedMap_eq_closedForm hvStar hvMax hs)

/-- Pointwise derivative identity `deriv (macroSpeedMap vMax vStar) v = macroQ vMax vStar v` on
`(0, vMax)`. -/
theorem deriv_macroSpeedMap {vMax vStar v : ℝ} (hvStar : 0 < vStar) (hvMax : vStar < vMax)
    (hv : v ∈ Ioo 0 vMax) :
    deriv (macroSpeedMap vMax vStar) v = macroQ vMax vStar v :=
  (hasDerivAt_macroSpeedMap hvStar hvMax hv).deriv

/-- Smoothness (`ContDiffOn ℝ (⊤ : ℕ∞)`) of `macroSpeedMap vMax vStar` on `(0, vMax)`. -/
theorem contDiffOn_macroSpeedMap {vMax vStar : ℝ} (hvStar : 0 < vStar) (hvMax : vStar < vMax) :
    ContDiffOn ℝ (⊤ : ℕ∞) (macroSpeedMap vMax vStar) (Ioo 0 vMax) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun v hv ↦
      (hasDerivAt_macroSpeedMap hvStar hvMax hv).differentiableAt.differentiableWithinAt,
    (contDiffOn_macroQ vMax vStar).congr fun v hv ↦ deriv_macroSpeedMap hvStar hvMax hv⟩

/-- Strict monotonicity of `macroSpeedMap vMax vStar` on `(0, vMax)`. -/
theorem strictMonoOn_macroSpeedMap {vMax vStar : ℝ} (hvStar : 0 < vStar) (hvMax : vStar < vMax) :
    StrictMonoOn (macroSpeedMap vMax vStar) (Ioo 0 vMax) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 vMax)
    (contDiffOn_macroSpeedMap hvStar hvMax).continuousOn fun v hv ↦ ?_
  rw [interior_Ioo] at hv
  rw [deriv_macroSpeedMap hvStar hvMax hv]
  exact macroQ_pos hvStar hvMax hv

/-- Lower boundary blow-down `lim_{v → 0⁺} g(v) = -∞`. -/
theorem tendsto_macroSpeedMap_nhdsGT_zero {vMax vStar : ℝ} (hvStar : 0 < vStar)
    (hvMax : vStar < vMax) :
    Tendsto (macroSpeedMap vMax vStar) (𝓝[>] 0) atBot := by
  rw [tendsto_atBot]
  intro B
  let M : ℝ := max 1 (-B)
  have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
  have hvMax_pos : 0 < vMax := hvStar.trans hvMax
  let δ : ℝ := min (vStar / 2) (vStar / (4 * vMax * M))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hvStar) (div_pos hvStar (mul_pos (mul_pos (by norm_num) hvMax_pos) hM_pos))
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ_pos, fun v hv ↦ ?_⟩
  change macroSpeedMap vMax vStar v ≤ B
  have hv_pos : 0 < v := hv.2
  have hv_lt_δ : v < δ := by
    have := Metric.mem_ball.mp hv.1
    rwa [Real.dist_eq, sub_zero, abs_of_pos hv_pos] at this
  have hv_lt_half : v < vStar / 2 := hv_lt_δ.trans_le (min_le_left _ _)
  have hv_lt_vStar : v < vStar := by linarith
  have hv_mem : v ∈ Ioo 0 vMax := ⟨hv_pos, hv_lt_vStar.trans hvMax⟩
  rw [macroSpeedMap_eq_closedForm hvStar hvMax hv_mem]
  have hlog_le : (1 / (2 * vMax)) * (Real.log (v / (vMax - v)) -
      Real.log (vStar / (vMax - vStar))) ≤ 0 := by
    have hquot_le : v / (vMax - v) ≤ vStar / (vMax - vStar) := by
      rw [div_le_div_iff₀ (sub_pos.mpr hv_mem.2) (sub_pos.mpr hvMax)]; nlinarith
    have hlog := Real.log_le_log (div_pos hv_pos (sub_pos.mpr hv_mem.2)) hquot_le
    exact mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (by linarith)) (sub_nonpos.mpr hlog)
  have hrat_le : (v - vStar) / (2 * v * (vMax - v)) ≤ -M := by
    have hden_pos : 0 < 2 * v * (vMax - v) :=
      mul_pos (mul_pos zero_lt_two hv_pos) (sub_pos.mpr hv_mem.2)
    rw [div_le_iff₀ hden_pos]
    have hv_bound : v < vStar / (4 * vMax * M) := hv_lt_δ.trans_le (min_le_right _ _)
    have h1 : v * (4 * vMax * M) < vStar := (lt_div_iff₀ (by positivity)).mp hv_bound
    have h2 : (-M) * (2 * v * (vMax - v)) = -(2 * M * v * (vMax - v)) := by ring
    have h3 : 2 * M * v * (vMax - v) ≤ 2 * M * v * vMax :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : 2 * (v * (4 * vMax * M)) = 8 * (M * v * vMax) := by ring
    linarith
  have hB : -M ≤ B := neg_le_iff_add_nonneg.mpr (by have : -B ≤ M := le_max_right _ _; linarith)
  linarith

/-- Upper boundary blow-up `lim_{v → vMax⁻} g(v) = +∞`. -/
theorem tendsto_macroSpeedMap_nhdsLT_vMax {vMax vStar : ℝ} (hvStar : 0 < vStar)
    (hvMax : vStar < vMax) :
    Tendsto (macroSpeedMap vMax vStar) (𝓝[<] vMax) atTop := by
  rw [tendsto_atTop]
  intro B
  let M : ℝ := max 1 B
  have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
  have hvMax_pos : 0 < vMax := hvStar.trans hvMax
  let δ : ℝ := min ((vMax - vStar) / 2) ((vMax - vStar) / (4 * vMax * M))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos (sub_pos.mpr hvMax))
      (div_pos (sub_pos.mpr hvMax) (mul_pos (mul_pos (by norm_num) hvMax_pos) hM_pos))
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ_pos, fun v hv ↦ ?_⟩
  change B ≤ macroSpeedMap vMax vStar v
  have hv_lt : v < vMax := hv.2
  have hsub_lt_δ : vMax - v < δ := by
    have := Metric.mem_ball.mp hv.1
    rwa [Real.dist_eq, abs_of_neg (sub_neg.mpr hv_lt), neg_sub] at this
  have hsub_lt_half : vMax - v < (vMax - vStar) / 2 := hsub_lt_δ.trans_le (min_le_left _ _)
  have hv_gt_vStar : vStar < v := by linarith
  have hv_mem : v ∈ Ioo 0 vMax := ⟨hvStar.trans hv_gt_vStar, hv_lt⟩
  rw [macroSpeedMap_eq_closedForm hvStar hvMax hv_mem]
  have hlog_ge : 0 ≤ (1 / (2 * vMax)) * (Real.log (v / (vMax - v)) -
      Real.log (vStar / (vMax - vStar))) := by
    have hquot_ge : vStar / (vMax - vStar) ≤ v / (vMax - v) := by
      rw [div_le_div_iff₀ (sub_pos.mpr hvMax) (sub_pos.mpr hv_lt)]; nlinarith
    have hlog := Real.log_le_log (div_pos hvStar (sub_pos.mpr hvMax)) hquot_ge
    exact mul_nonneg (one_div_nonneg.mpr (by linarith)) (sub_nonneg.mpr hlog)
  have hrat_ge : M ≤ (v - vStar) / (2 * v * (vMax - v)) := by
    have hden_pos : 0 < 2 * v * (vMax - v) :=
      mul_pos (mul_pos zero_lt_two hv_mem.1) (sub_pos.mpr hv_lt)
    rw [le_div_iff₀ hden_pos]
    have hbound : vMax - v < (vMax - vStar) / (4 * vMax * M) :=
      hsub_lt_δ.trans_le (min_le_right _ _)
    have h1 : (vMax - v) * (4 * vMax * M) < vMax - vStar :=
      (lt_div_iff₀ (by positivity)).mp hbound
    have h2 : M * (2 * (vMax - v)) * v ≤ M * (2 * (vMax - v)) * vMax :=
      mul_le_mul_of_nonneg_left hv_lt.le (by positivity)
    have h3 : M * (2 * v * (vMax - v)) = M * (2 * (vMax - v)) * v := by ring
    have h4 : (vMax - v) * (4 * vMax * M) = 2 * (M * (2 * (vMax - v)) * vMax) := by ring
    linarith
  have hB : B ≤ M := le_max_right _ _
  linarith

/-- Surjectivity of `macroSpeedMap vMax vStar` from `(0, vMax)` onto `ℝ`. -/
theorem surjOn_macroSpeedMap {vMax vStar : ℝ} (hvStar : 0 < vStar) (hvMax : vStar < vMax) :
    SurjOn (macroSpeedMap vMax vStar) (Ioo 0 vMax) univ := by
  intro w _
  have hbot : ∀ᶠ v in 𝓝[>] 0, macroSpeedMap vMax vStar v ≤ w :=
    (tendsto_macroSpeedMap_nhdsGT_zero hvStar hvMax).eventually (tendsto_atBot.mp tendsto_id w)
  rcases Metric.mem_nhdsWithin_iff.mp hbot with ⟨δ₁, hδ₁, hball₁⟩
  let v₁ : ℝ := min (vStar / 2) (δ₁ / 2)
  have hv₁_pos : 0 < v₁ := lt_min (half_pos hvStar) (half_pos hδ₁)
  have hv₁_lt_vStar : v₁ < vStar := (min_le_left _ _).trans_lt (by linarith)
  have hv₁_le : macroSpeedMap vMax vStar v₁ ≤ w := hball₁ ⟨Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hv₁_pos]
    exact (min_le_right _ _).trans_lt (by linarith)), hv₁_pos⟩
  have htop : ∀ᶠ v in 𝓝[<] vMax, w ≤ macroSpeedMap vMax vStar v :=
    (tendsto_macroSpeedMap_nhdsLT_vMax hvStar hvMax).eventually (tendsto_atTop.mp tendsto_id w)
  rcases Metric.mem_nhdsWithin_iff.mp htop with ⟨δ₂, hδ₂, hball₂⟩
  let v₂ : ℝ := max ((vStar + vMax) / 2) (vMax - δ₂ / 2)
  have hv₂_lt : v₂ < vMax := max_lt (by linarith) (by linarith)
  have hv₂_gt_vStar : vStar < v₂ := (show vStar < (vStar + vMax) / 2 by linarith).trans_le
    (le_max_left _ _)
  have hv₂_ge : w ≤ macroSpeedMap vMax vStar v₂ := hball₂ ⟨Metric.mem_ball.mpr (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hv₂_lt)]
    have : vMax - δ₂ / 2 ≤ v₂ := le_max_right _ _; linarith), hv₂_lt⟩
  have hIcc_sub : Icc v₁ v₂ ⊆ Ioo 0 vMax := fun x hx ↦
    ⟨hv₁_pos.trans_le hx.1, hx.2.trans_lt hv₂_lt⟩
  obtain ⟨v, hv_Icc, hv_eq⟩ := intermediate_value_Icc (hv₁_lt_vStar.le.trans hv₂_gt_vStar.le)
    ((contDiffOn_macroSpeedMap hvStar hvMax).continuousOn.mono hIcc_sub) ⟨hv₁_le, hv₂_ge⟩
  exact ⟨v, hIcc_sub hv_Icc, hv_eq⟩

/-- Inverse speed map `g⁻¹ : ℝ → (0, vMax)` of `macroSpeedMap vMax vStar`. -/
def macroSpeedInv (vMax vStar w : ℝ) : ℝ := by
  classical
  exact if h : ∃ v ∈ Ioo 0 vMax, macroSpeedMap vMax vStar v = w then Classical.choose h else vStar

/-- `macroSpeedInv vMax vStar w` takes values in `(0, vMax)` for all `w : ℝ`. -/
theorem macroSpeedInv_mem_Ioo {vMax vStar : ℝ} (hvStar : 0 < vStar) (hvMax : vStar < vMax)
    (w : ℝ) : macroSpeedInv vMax vStar w ∈ Ioo 0 vMax := by
  classical
  have hex : ∃ v ∈ Ioo 0 vMax, macroSpeedMap vMax vStar v = w :=
    surjOn_macroSpeedMap hvStar hvMax (mem_univ w)
  unfold macroSpeedInv
  split_ifs
  exact (Classical.choose_spec hex).1

/-- Right-inverse identity `g(g⁻¹(w)) = w` for all `w : ℝ`. -/
@[simp, grind =] theorem macroSpeedMap_macroSpeedInv {vMax vStar : ℝ} (hvStar : 0 < vStar)
    (hvMax : vStar < vMax) (w : ℝ) :
    macroSpeedMap vMax vStar (macroSpeedInv vMax vStar w) = w := by
  classical
  have hex : ∃ v ∈ Ioo 0 vMax, macroSpeedMap vMax vStar v = w :=
    surjOn_macroSpeedMap hvStar hvMax (mem_univ w)
  have hdef : macroSpeedInv vMax vStar w = Classical.choose hex := by
    unfold macroSpeedInv; split_ifs; rfl
  rw [hdef]
  exact (Classical.choose_spec hex).2

/-- Left-inverse identity `g⁻¹(g(v)) = v` for all `v ∈ (0, vMax)`. -/
theorem macroSpeedInv_macroSpeedMap {vMax vStar v : ℝ} (hvStar : 0 < vStar) (hvMax : vStar < vMax)
    (hv : v ∈ Ioo 0 vMax) :
    macroSpeedInv vMax vStar (macroSpeedMap vMax vStar v) = v :=
  (strictMonoOn_macroSpeedMap hvStar hvMax).injOn
    (macroSpeedInv_mem_Ioo hvStar hvMax _) hv (macroSpeedMap_macroSpeedInv hvStar hvMax _)

/-- At `w = 0`, `macroSpeedInv vMax vStar 0 = vStar`. -/
@[simp, grind =] theorem macroSpeedInv_zero {vMax vStar : ℝ} (hvStar : 0 < vStar)
    (hvMax : vStar < vMax) :
    macroSpeedInv vMax vStar 0 = vStar := by
  simpa using macroSpeedInv_macroSpeedMap hvStar hvMax ⟨hvStar, hvMax⟩

/-- Strict monotonicity of `macroSpeedInv vMax vStar` on `ℝ`. -/
theorem strictMono_macroSpeedInv {vMax vStar : ℝ} (hvStar : 0 < vStar) (hvMax : vStar < vMax) :
    StrictMono (macroSpeedInv vMax vStar) := by
  intro w₁ w₂ hw
  by_contra hle
  have hmono := (strictMonoOn_macroSpeedMap hvStar hvMax).monotoneOn
    (macroSpeedInv_mem_Ioo hvStar hvMax w₂) (macroSpeedInv_mem_Ioo hvStar hvMax w₁)
    (le_of_not_gt hle)
  rw [macroSpeedMap_macroSpeedInv hvStar hvMax, macroSpeedMap_macroSpeedInv hvStar hvMax] at hmono
  linarith

/-- Derivative formula `(g⁻¹)'(w) = (q(g⁻¹(w)))⁻¹` on `ℝ`. -/
theorem hasDerivAt_macroSpeedInv {vMax vStar : ℝ} (hvStar : 0 < vStar) (hvMax : vStar < vMax)
    (w : ℝ) :
    HasDerivAt (macroSpeedInv vMax vStar)
      (macroQ vMax vStar (macroSpeedInv vMax vStar w))⁻¹ w := by
  let v : ℝ := macroSpeedInv vMax vStar w
  have hv : v ∈ Ioo 0 vMax := macroSpeedInv_mem_Ioo hvStar hvMax w
  have hstrict : HasStrictDerivAt (macroSpeedMap vMax vStar) (macroQ vMax vStar v) v :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hv) fun y hy ↦
        hasDerivAt_macroSpeedMap hvStar hvMax hy)
      ((contDiffOn_macroQ vMax vStar).continuousOn.continuousAt (isOpen_Ioo.mem_nhds hv))
  have hleft : ∀ᶠ y in 𝓝 v, macroSpeedInv vMax vStar (macroSpeedMap vMax vStar y) = y :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hv) fun y hy ↦
      macroSpeedInv_macroSpeedMap hvStar hvMax hy
  have hinv := hstrict.to_local_left_inverse (macroQ_pos hvStar hvMax hv).ne' hleft
  simpa [v, macroSpeedMap_macroSpeedInv hvStar hvMax w] using hinv.hasDerivAt

private lemma contDiff_nat_macroSpeedInv {vMax vStar : ℝ} (hvStar : 0 < vStar)
    (hvMax : vStar < vMax) : ∀ m : ℕ, ContDiff ℝ m (macroSpeedInv vMax vStar)
  | 0 => by
    rw [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous fun w ↦
      (hasDerivAt_macroSpeedInv hvStar hvMax w).differentiableAt
  | m + 1 => by
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    have hdiff : Differentiable ℝ (macroSpeedInv vMax vStar) := fun w ↦
      (hasDerivAt_macroSpeedInv hvStar hvMax w).differentiableAt
    refine ⟨hdiff, fun h ↦ by simp at h, ?_⟩
    have hder : deriv (macroSpeedInv vMax vStar) =
        (fun v ↦ (macroQ vMax vStar v)⁻¹) ∘ macroSpeedInv vMax vStar := by
      ext w; exact (hasDerivAt_macroSpeedInv hvStar hvMax w).deriv
    rw [hder]
    have hq_inv : ContDiffOn ℝ m (fun v ↦ (macroQ vMax vStar v)⁻¹) (Ioo 0 vMax) :=
      ((contDiffOn_macroQ vMax vStar).inv fun v hv ↦ (macroQ_pos hvStar hvMax hv).ne').of_le
        (WithTop.coe_le_coe.mpr le_top)
    exact hq_inv.comp_contDiff (contDiff_nat_macroSpeedInv hvStar hvMax m) fun w ↦
      macroSpeedInv_mem_Ioo hvStar hvMax w

/-- Global smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `macroSpeedInv vMax vStar` on `ℝ`. -/
theorem contDiff_macroSpeedInv {vMax vStar : ℝ} (hvStar : 0 < vStar) (hvMax : vStar < vMax) :
    ContDiff ℝ (⊤ : ℕ∞) (macroSpeedInv vMax vStar) :=
  contDiff_infty.mpr (contDiff_nat_macroSpeedInv hvStar hvMax)

end SpeedTransformation

/-! ### 2. Transformed Isentropic-Like PDE System and `(4.10)` Erratum Counterexample -/

section TransformedPDE

/-- Transformed isentropic-like PRCC macroscopic PDE system (`(4.9)` and repaired `(4.10)` with
relaxation argument `macroSpeedInv vMax vStar (w t x) - vStar`). -/
def SatisfiesTransformedMacroPRCC (ρMax vMax vStar : ℝ) (μ P f : ℝ → ℝ) (ρ w : ℝ → ℝ → ℝ)
    (I : ℝ → Set ℝ) : Prop :=
  (∀ t > 0, ∀ x ∈ I t, ρ t x ∈ Ioo 0 ρMax) ∧
  SatisfiesContinuityPDE ρ (fun t x ↦ macroSpeedInv vMax vStar (w t x)) I ∧
  (∀ t > 0, ∀ x ∈ I t,
    ρ t x * deriv (fun τ ↦ w τ x) t +
      ρ t x * macroSpeedInv vMax vStar (w t x) * deriv (fun ξ ↦ w t ξ) x =
    deriv (fun ξ ↦ μ (ρ t ξ) * deriv (w t) ξ - P (ρ t ξ)) x -
      ρ t x * f (macroSpeedInv vMax vStar (w t x) - vStar))

@[simp, grind =] theorem satisfiesTransformedMacroPRCC_iff (ρMax vMax vStar : ℝ) (μ P f : ℝ → ℝ)
    (ρ w : ℝ → ℝ → ℝ) (I : ℝ → Set ℝ) :
    SatisfiesTransformedMacroPRCC ρMax vMax vStar μ P f ρ w I ↔
      (∀ t > 0, ∀ x ∈ I t, ρ t x ∈ Ioo 0 ρMax) ∧
      SatisfiesContinuityPDE ρ (fun t x ↦ macroSpeedInv vMax vStar (w t x)) I ∧
      (∀ t > 0, ∀ x ∈ I t,
        ρ t x * deriv (fun τ ↦ w τ x) t +
          ρ t x * macroSpeedInv vMax vStar (w t x) * deriv (fun ξ ↦ w t ξ) x =
        deriv (fun ξ ↦ μ (ρ t ξ) * deriv (w t) ξ - P (ρ t ξ)) x -
          ρ t x * f (macroSpeedInv vMax vStar (w t x) - vStar)) := by rfl

/-- Literal printed equation `(4.9)`–`(4.10)` with unshifted relaxation argument
`- ρ t x * f (macroSpeedInv vMax vStar (w t x))`. -/
def SatisfiesPrintedEq410 (ρMax vMax vStar : ℝ) (μ P f : ℝ → ℝ) (ρ w : ℝ → ℝ → ℝ)
    (I : ℝ → Set ℝ) : Prop :=
  (∀ t > 0, ∀ x ∈ I t, ρ t x ∈ Ioo 0 ρMax) ∧
  SatisfiesContinuityPDE ρ (fun t x ↦ macroSpeedInv vMax vStar (w t x)) I ∧
  (∀ t > 0, ∀ x ∈ I t,
    ρ t x * deriv (fun τ ↦ w τ x) t +
      ρ t x * macroSpeedInv vMax vStar (w t x) * deriv (fun ξ ↦ w t ξ) x =
    deriv (fun ξ ↦ μ (ρ t ξ) * deriv (w t) ξ - P (ρ t ξ)) x -
      ρ t x * f (macroSpeedInv vMax vStar (w t x)))

@[simp, grind =] theorem satisfiesPrintedEq410_iff (ρMax vMax vStar : ℝ) (μ P f : ℝ → ℝ)
    (ρ w : ℝ → ℝ → ℝ) (I : ℝ → Set ℝ) :
    SatisfiesPrintedEq410 ρMax vMax vStar μ P f ρ w I ↔
      (∀ t > 0, ∀ x ∈ I t, ρ t x ∈ Ioo 0 ρMax) ∧
      SatisfiesContinuityPDE ρ (fun t x ↦ macroSpeedInv vMax vStar (w t x)) I ∧
      (∀ t > 0, ∀ x ∈ I t,
        ρ t x * deriv (fun τ ↦ w τ x) t +
          ρ t x * macroSpeedInv vMax vStar (w t x) * deriv (fun ξ ↦ w t ξ) x =
        deriv (fun ξ ↦ μ (ρ t ξ) * deriv (w t) ξ - P (ρ t ξ)) x -
          ρ t x * f (macroSpeedInv vMax vStar (w t x))) := by rfl

/-- Exact equivalence between the PRCC macroscopic PDE system `(4.3)`–`(4.4)` with
`g = macroSpeedMap vMax vStar` and the transformed system `(4.9)` plus repaired `(4.10)` under
`w t x = macroSpeedMap vMax vStar (v t x)`. -/
theorem satisfiesMacroPRCC_iff_transformed {ρMax ρBar vMax vStar : ℝ} {μ P f : ℝ → ℝ}
    {ρ v : ℝ → ℝ → ℝ} {I : ℝ → Set ℝ} (hFluid : IsAdmissibleTrafficFluid ρMax ρBar μ P)
    (hvStar : 0 < vStar) (hvMax : vStar < vMax) (hOpen : ∀ t > 0, IsOpen (I t))
    (hρ_mem : ∀ t > 0, ∀ x ∈ I t, ρ t x ∈ Ioo 0 ρMax)
    (hv_mem : ∀ t > 0, ∀ x ∈ I t, v t x ∈ Ioo 0 vMax)
    (hρ_reg : ∀ t > 0, ContDiffOn ℝ 1 (ρ t) (I t))
    (hv_t : ∀ t > 0, ∀ x ∈ I t, DifferentiableAt ℝ (fun τ ↦ v τ x) t)
    (hv_x : ∀ t > 0, ContDiffOn ℝ 2 (v t) (I t)) :
    SatisfiesMacroPRCC ρMax vMax vStar μ P f (macroSpeedMap vMax vStar) ρ v I ↔
      SatisfiesTransformedMacroPRCC ρMax vMax vStar μ P f ρ
        (fun t x ↦ macroSpeedMap vMax vStar (v t x)) I := by
  let g := macroSpeedMap vMax vStar
  let w : ℝ → ℝ → ℝ := fun t x ↦ g (v t x)
  have hcont_iff : SatisfiesContinuityPDE ρ v I ↔
      SatisfiesContinuityPDE ρ (fun t x ↦ macroSpeedInv vMax vStar (w t x)) I := by
    rw [satisfiesContinuityPDE_iff, satisfiesContinuityPDE_iff]
    refine forall₂_congr fun t ht ↦ forall₂_congr fun x hx ↦ ?_
    have hev : (fun ξ ↦ ρ t ξ * v t ξ) =ᶠ[𝓝 x]
        fun ξ ↦ ρ t ξ * macroSpeedInv vMax vStar (w t ξ) :=
      Filter.eventuallyEq_of_mem ((hOpen t ht).mem_nhds hx) fun ξ hξ ↦ by
        rw [show w t ξ = g (v t ξ) from rfl,
          macroSpeedInv_macroSpeedMap hvStar hvMax (hv_mem t ht ξ hξ)]
    rw [hev.deriv_eq]
  have hmom_iff : ∀ t > 0, ∀ x ∈ I t,
      (macroQ vMax vStar (v t x) * deriv (fun τ ↦ v τ x) t +
          macroQ vMax vStar (v t x) * v t x * deriv (fun ξ ↦ v t ξ) x +
          (deriv P (ρ t x) / ρ t x) * deriv (fun ξ ↦ ρ t ξ) x =
        (1 / ρ t x) * deriv (fun ξ ↦ deriv (v t) ξ * deriv g (v t ξ) * μ (ρ t ξ)) x -
          f (v t x - vStar)) ↔
      (ρ t x * deriv (fun τ ↦ w τ x) t +
          ρ t x * macroSpeedInv vMax vStar (w t x) * deriv (fun ξ ↦ w t ξ) x =
        deriv (fun ξ ↦ μ (ρ t ξ) * deriv (w t) ξ - P (ρ t ξ)) x -
          ρ t x * f (macroSpeedInv vMax vStar (w t x) - vStar)) := by
    intro t ht x hx
    have hρ_pos : 0 < ρ t x := (hρ_mem t ht x hx).1
    have hρ_ne : ρ t x ≠ 0 := hρ_pos.ne'
    have hinv_v : macroSpeedInv vMax vStar (w t x) = v t x :=
      macroSpeedInv_macroSpeedMap hvStar hvMax (hv_mem t ht x hx)
    have hwt : deriv (fun τ ↦ w τ x) t = macroQ vMax vStar (v t x) * deriv (fun τ ↦ v τ x) t := by
      have hc := (hasDerivAt_macroSpeedMap hvStar hvMax (hv_mem t ht x hx)).comp t
        (hv_t t ht x hx).hasDerivAt
      exact hc.deriv
    have hwx_on : ∀ ξ ∈ I t, deriv (w t) ξ = macroQ vMax vStar (v t ξ) * deriv (v t) ξ := by
      intro ξ hξ
      have hvξ_diff : DifferentiableAt ℝ (v t) ξ :=
        ((hv_x t ht).contDiffAt ((hOpen t ht).mem_nhds hξ)).differentiableAt (by norm_num)
      have hc := (hasDerivAt_macroSpeedMap hvStar hvMax (hv_mem t ht ξ hξ)).comp ξ
        hvξ_diff.hasDerivAt
      exact hc.deriv
    have hwx : deriv (fun ξ ↦ w t ξ) x = macroQ vMax vStar (v t x) * deriv (fun ξ ↦ v t ξ) x :=
      hwx_on x hx
    have hflux_ev : (fun ξ ↦ μ (ρ t ξ) * deriv (w t) ξ) =ᶠ[𝓝 x]
        fun ξ ↦ deriv (v t) ξ * deriv g (v t ξ) * μ (ρ t ξ) :=
      Filter.eventuallyEq_of_mem ((hOpen t ht).mem_nhds hx) fun ξ hξ ↦ by
        rw [hwx_on ξ hξ, show deriv g (v t ξ) = macroQ vMax vStar (v t ξ) from
          deriv_macroSpeedMap hvStar hvMax (hv_mem t ht ξ hξ)]
        ring
    have hρx_diff : DifferentiableAt ℝ (ρ t) x :=
      ((hρ_reg t ht).contDiffAt ((hOpen t ht).mem_nhds hx)).differentiableAt (by norm_num)
    have hP_comp : HasDerivAt (fun ξ ↦ P (ρ t ξ)) (deriv P (ρ t x) * deriv (ρ t) x) x :=
      (((hFluid.contDiffOn_P.contDiffAt
        (isOpen_Ioo.mem_nhds (hρ_mem t ht x hx))).differentiableAt (by norm_num)).hasDerivAt).comp
        x hρx_diff.hasDerivAt
    have hμ_comp : DifferentiableAt ℝ (fun ξ ↦ μ (ρ t ξ)) x :=
      (((hFluid.contDiffOn_μ.contDiffAt
        (isOpen_Ioo.mem_nhds (hρ_mem t ht x hx))).differentiableAt (by norm_num)).comp
        x hρx_diff)
    have hw_c2 : ContDiffOn ℝ 2 (w t) (I t) :=
      ((contDiffOn_macroSpeedMap hvStar hvMax).of_le
        (WithTop.coe_le_coe.mpr le_top)).comp (hv_x t ht) (hv_mem t ht)
    have hdw_diff : DifferentiableAt ℝ (deriv (w t)) x :=
      ((hw_c2.deriv_of_isOpen (hOpen t ht) (m := 1) (by norm_num)).contDiffAt
        ((hOpen t ht).mem_nhds hx)).differentiableAt (by norm_num)
    have hsub_deriv : deriv (fun ξ ↦ μ (ρ t ξ) * deriv (w t) ξ - P (ρ t ξ)) x =
        deriv (fun ξ ↦ deriv (v t) ξ * deriv g (v t ξ) * μ (ρ t ξ)) x -
          deriv P (ρ t x) * deriv (ρ t) x := by
      have hdiff_sub : deriv (fun ξ ↦ μ (ρ t ξ) * deriv (w t) ξ - P (ρ t ξ)) x =
          deriv (fun ξ ↦ μ (ρ t ξ) * deriv (w t) ξ) x - deriv P (ρ t x) * deriv (ρ t) x :=
        ((hμ_comp.mul hdw_diff).hasDerivAt.sub hP_comp).deriv
      rw [hdiff_sub, hflux_ev.deriv_eq]
    rw [hinv_v, hwt, hwx, hsub_deriv]
    constructor <;> intro h
    · have hm := congrArg (fun z ↦ ρ t x * z) h
      field_simp [hρ_ne] at hm ⊢
      linarith
    · field_simp [hρ_ne] at h ⊢
      linarith
  rw [satisfiesMacroPRCC_iff, satisfiesTransformedMacroPRCC_iff]
  exact ⟨fun h ↦ ⟨hρ_mem, hcont_iff.mp h.2.1,
      fun t ht x hx ↦ (hmom_iff t ht x hx).mp (h.2.2 t ht x hx)⟩,
    fun h ↦ ⟨fun t ht x hx ↦ ⟨h.1 t ht x hx, hv_mem t ht x hx⟩, hcont_iff.mpr h.2.1,
      fun t ht x hx ↦ (hmom_iff t ht x hx).mpr (h.2.2 t ht x hx)⟩⟩

/-- Dual equivalence phrased directly on `(ρ, w)` via `v t x = macroSpeedInv vMax vStar (w t x)`. -/
theorem satisfiesTransformedMacroPRCC_iff_macroPRCC {ρMax ρBar vMax vStar : ℝ} {μ P f : ℝ → ℝ}
    {ρ w : ℝ → ℝ → ℝ} {I : ℝ → Set ℝ} (hFluid : IsAdmissibleTrafficFluid ρMax ρBar μ P)
    (hvStar : 0 < vStar) (hvMax : vStar < vMax) (hOpen : ∀ t > 0, IsOpen (I t))
    (hρ_mem : ∀ t > 0, ∀ x ∈ I t, ρ t x ∈ Ioo 0 ρMax)
    (hρ_reg : ∀ t > 0, ContDiffOn ℝ 1 (ρ t) (I t))
    (hw_t : ∀ t > 0, ∀ x ∈ I t, DifferentiableAt ℝ (fun τ ↦ w τ x) t)
    (hw_x : ∀ t > 0, ContDiffOn ℝ 2 (w t) (I t)) :
    SatisfiesTransformedMacroPRCC ρMax vMax vStar μ P f ρ w I ↔
      SatisfiesMacroPRCC ρMax vMax vStar μ P f (macroSpeedMap vMax vStar) ρ
        (fun t x ↦ macroSpeedInv vMax vStar (w t x)) I := by
  let v : ℝ → ℝ → ℝ := fun t x ↦ macroSpeedInv vMax vStar (w t x)
  have hv_mem : ∀ t > 0, ∀ x ∈ I t, v t x ∈ Ioo 0 vMax := fun _ _ _ _ ↦
    macroSpeedInv_mem_Ioo hvStar hvMax _
  have hv_t : ∀ t > 0, ∀ x ∈ I t, DifferentiableAt ℝ (fun τ ↦ v τ x) t := fun t ht x hx ↦ by
    have hc := (hasDerivAt_macroSpeedInv hvStar hvMax (w t x)).comp t (hw_t t ht x hx).hasDerivAt
    exact hc.differentiableAt
  have hv_x : ∀ t > 0, ContDiffOn ℝ 2 (v t) (I t) := fun t ht ↦
    ((contDiff_macroSpeedInv hvStar hvMax).of_le
      (WithTop.coe_le_coe.mpr le_top)).comp_contDiffOn (hw_x t ht)
  have hmap_v : (fun t x ↦ macroSpeedMap vMax vStar (v t x)) = w := by
    ext t x; exact macroSpeedMap_macroSpeedInv hvStar hvMax (w t x)
  simpa [hmap_v] using (satisfiesMacroPRCC_iff_transformed hFluid hvStar hvMax hOpen hρ_mem
    hv_mem hρ_reg hv_t hv_x).symm

/-- For every admissible traffic fluid, every `0 < vStar < vMax`, every admissible relaxation
function `f` (`f 0 = 0` and `∀ x ≠ 0, 0 < x * f x`), and every equilibrium density
`ρ₀ ∈ (0, ρBar]`, the uniform equilibrium `ρ ≡ ρ₀`, `v ≡ vStar` (`w ≡ 0`) satisfies both
`SatisfiesMacroPRCC` and `SatisfiesTransformedMacroPRCC` while violating the literal printed
`SatisfiesPrintedEq410`. -/
theorem not_satisfiesPrintedEq410_of_equilibrium {ρMax ρBar vMax vStar ρ₀ : ℝ} {μ P f : ℝ → ℝ}
    (hFluid : IsAdmissibleTrafficFluid ρMax ρBar μ P) (hvStar : 0 < vStar) (hvMax : vStar < vMax)
    (hf0 : f 0 = 0) (hf_pos : ∀ x ≠ 0, 0 < x * f x) (hρ₀ : ρ₀ ∈ Ioc 0 ρBar) :
    SatisfiesMacroPRCC ρMax vMax vStar μ P f (macroSpeedMap vMax vStar)
        (fun _ _ ↦ ρ₀) (fun _ _ ↦ vStar) (fun _ ↦ univ) ∧
      SatisfiesTransformedMacroPRCC ρMax vMax vStar μ P f
        (fun _ _ ↦ ρ₀) (fun _ _ ↦ 0) (fun _ ↦ univ) ∧
      ¬ SatisfiesPrintedEq410 ρMax vMax vStar μ P f
        (fun _ _ ↦ ρ₀) (fun _ _ ↦ 0) (fun _ ↦ univ) := by
  have hPRCC := stationary_equilibrium_macroPRCC (f := f) (g := macroSpeedMap vMax vStar)
    hFluid hvStar hvMax hf0 hρ₀
  have hTrans : SatisfiesTransformedMacroPRCC ρMax vMax vStar μ P f
      (fun _ _ ↦ ρ₀) (fun _ _ ↦ 0) (fun _ ↦ univ) := by
    have heq := (satisfiesMacroPRCC_iff_transformed (ρ := fun _ _ ↦ ρ₀) (v := fun _ _ ↦ vStar)
      (I := fun _ ↦ univ) hFluid hvStar hvMax (fun _ _ ↦ isOpen_univ)
      (fun _ _ _ _ ↦ ⟨hρ₀.1, hρ₀.2.trans_lt hFluid.ρBar_lt_ρMax⟩)
      (fun _ _ _ _ ↦ ⟨hvStar, hvMax⟩) (fun _ _ ↦ contDiffOn_const)
      (fun _ _ _ _ ↦ differentiableAt_const vStar) (fun _ _ ↦ contDiffOn_const)).mp hPRCC
    simpa [macroSpeedMap_self] using heq
  refine ⟨hPRCC, hTrans, fun hPrint ↦ ?_⟩
  have hmom := hPrint.2.2 1 zero_lt_one 0 (mem_univ 0)
  simp only [deriv_const, mul_zero, add_zero, zero_sub, macroSpeedInv_zero hvStar hvMax] at hmom
  have hvf : 0 < vStar * f vStar := hf_pos vStar hvStar.ne'
  have hf_vStar : 0 < f vStar := pos_of_mul_pos_right hvf hvStar.le
  have hprod : 0 < ρ₀ * f vStar := mul_pos hρ₀.1 hf_vStar
  linarith

/-- Unconditional genuine-carrier counterexample to the literal printed relaxation term in
equation `(4.10)`: with `ρMax = 2`, `ρBar = 1`, `vMax = 4`, `vStar = 2`, `μ = 0`, admissible
smooth cutoff pressure `P = inducedPressure 2 0 (artificialFluidPotential 1 2)`, and `f = id`,
the uniform equilibrium `ρ ≡ 1`, `v ≡ 2` (`w ≡ 0`) satisfies `(4.3)`–`(4.4)` and `(4.9)` plus
repaired `(4.10)`, whereas `SatisfiesPrintedEq410` is false. -/
theorem erratum_4_10_counterexample :
    let P := inducedPressure 2 0 (artificialFluidPotential 1 2)
    IsAdmissibleTrafficFluid 2 1 (fun _ ↦ 0) P ∧
      SatisfiesMacroPRCC 2 4 2 (fun _ ↦ 0) P id (macroSpeedMap 4 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 2) (fun _ ↦ univ) ∧
      SatisfiesTransformedMacroPRCC 2 4 2 (fun _ ↦ 0) P id
        (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ univ) ∧
      ¬ SatisfiesPrintedEq410 2 4 2 (fun _ ↦ 0) P id
        (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ univ) := by
  intro P
  have hFluid_visc := (artificialFluid_nonmonotone (m := 2) (L := 1) (lam := 2)
    (by norm_num) (by norm_num) (by norm_num)).1
  have hFluid : IsAdmissibleTrafficFluid 2 1 (fun _ ↦ 0) P := by
    rw [isAdmissibleTrafficFluid_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, contDiffOn_const, ?_,
      fun ρ hρ ↦ ⟨le_rfl, ?_⟩, ?_, fun ρ hρ ↦ ⟨rfl, ?_⟩⟩
    · simpa [P] using hFluid_visc.contDiffOn_P
    · have hρ' : ρ ∈ Ioo 0 (2 / 1) := by simpa using hρ
      exact hFluid_visc.P_nonneg hρ'
    · intro M
      simpa [P] using hFluid_visc.frequently_le_P M
    · have hρ' : ρ ∈ Ioc 0 (2 / 2) := by simpa using hρ
      exact hFluid_visc.P_eq_zero_of_mem_Ioc hρ'
  have heq := not_satisfiesPrintedEq410_of_equilibrium (vMax := 4) (vStar := 2)
    (f := id) (ρ₀ := 1) hFluid (by norm_num) (by norm_num) rfl
    (fun x hx ↦ mul_self_pos.mpr hx) ⟨by norm_num, le_rfl⟩
  exact ⟨hFluid, heq.1, heq.2.1, heq.2.2⟩

end TransformedPDE

end Papers.arxiv_2203_02788
