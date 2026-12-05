module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana C. Briozzo, Colin Rogers, Domingo
   A. Tarzia, "A Class of Moving Boundary Problems with a Source Term. Application of a
   Reciprocal Transformation", arXiv:2207.08907, https://arxiv.org/abs/2207.08907. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08907.Defs
public import Papers.arxiv_2207_08907.ReciprocalCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Forward Reciprocal Transformation from Burgers to Nonlinear Evolution Problems

Formalization of the forward reciprocal transformation (Theorem 3.1 of Briozzo, Rogers, and
Tarzia, `arXiv:2207.08907`) under standard Lean axioms:
* `Papers.arxiv_2207_08907.burgersLeftBoundary`,
  `Papers.arxiv_2207_08907.burgersRightBoundary`, and
  `Papers.arxiv_2207_08907.burgersToEvolutionPsi`: free boundaries `X0*(t) = x*(0, t)`,
  `X1*(t) = x*(S(t), t)` (`\eqref{c5}`) and reciprocal dependent variable
  `Ψ(x*, t) = 1 / x*_y(y(x*, t), t)` (`\eqref{c1}`–`\eqref{c2}`).
* `Papers.arxiv_2207_08907.theorem_3_1_on` and `Papers.arxiv_2207_08907.theorem_3_1`:
  basepoint-`t0` (`t0 > 0`) forward reciprocal transformation sending a regular Burgers
  moving-boundary solution `(x*, S)` with `x*_y > 0` to a solution `(Ψ, X0*, X1*)` of
  `Ψ_t = (Ψ_{x*} / Ψ^2)_{x*} + 2 δ` (`IsEvolutionSourceSolutionFrom t0`, `\eqref{C}`,
  `\eqref{c4}`–`\eqref{ache}`).
* `Papers.arxiv_2207_08907.theorem_3_1_basepoint_zero_impossible_on`,
  `Papers.arxiv_2207_08907.theorem_3_1_basepoint_zero_impossible`,
  `Papers.arxiv_2207_08907.not_isEvolutionSourceSolution_of_burgers_on`,
  `Papers.arxiv_2207_08907.not_isEvolutionSourceSolution_of_burgers`,
  `Papers.arxiv_2207_08907.theorem_3_1_improper_basepoint_zero_impossible_on`, and
  `Papers.arxiv_2207_08907.theorem_3_1_improper_basepoint_zero_impossible`: impossibility of
  the basepoint-`0` `IsEvolutionSourceSolution` formulation (both Bochner and improper Riemann
  interpretations of `\eqref{c5}`) for any `C^2` (`C^3` for the improper-integral form) Burgers
  moving-boundary solution with `x*_y > 0` on an open neighborhood `U` of
  `{(y, t) | 0 < t ∧ 0 ≤ y ≤ S(t)}` or on `{p : ℝ × ℝ | 0 < p.2}`.
* `Papers.arxiv_2207_08907.intervalIntegrable_evolutionSourceAux_of_continuousOn`: automatic
  continuity and interval integrability of the auxiliary integrand `evolutionSourceAux` on
  `(0, ∞)` when `L` and `Tm` are continuous and `L` is nonvanishing.
  See `Papers.arxiv_2207_08907.ReciprocalInverse` for Theorems 3.2 and 3.3.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_08907

open MeasureTheory Set Filter
open scoped Topology Interval ContDiff

/-! ### Reciprocal transformation from Burgers to evolution equation (Theorem 3.1) -/

/-- Left moving boundary `X0*(t) = x*(0, t)` (`\eqref{c5}`) for `t > 0` (`0` for `t ≤ 0`). -/
def burgersLeftBoundary (xStar : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := if t ≤ 0 then 0 else xStar 0 t
theorem burgersLeftBoundary_def (xStar : ℝ → ℝ → ℝ) (t : ℝ) :
    burgersLeftBoundary xStar t = if t ≤ 0 then 0 else xStar 0 t := rfl
theorem burgersLeftBoundary_of_pos {xStar : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    burgersLeftBoundary xStar t = xStar 0 t := ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.mpr h)

/-- Right moving boundary `X1*(t) = x*(S(t), t)` (`\eqref{c5}`) for `t > 0` (`0` for `t ≤ 0`). -/
def burgersRightBoundary (xStar : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else xStar (S t) t
theorem burgersRightBoundary_def (xStar : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (t : ℝ) :
    burgersRightBoundary xStar S t = if t ≤ 0 then 0 else xStar (S t) t := rfl
theorem burgersRightBoundary_of_pos {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    burgersRightBoundary xStar S t = xStar (S t) t :=
  ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.mpr h)

/-- Reciprocal dependent variable `Ψ(x*, t) = 1 / x*_y(y(x*, t), t)` (`\eqref{c1}`–`\eqref{c2}`). -/
def burgersToEvolutionPsi (xStar : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (xStarVal t : ℝ) : ℝ :=
  1 / deriv (fun z ↦ xStar z t) (spatialInvOn xStar (fun _ ↦ 0) S xStarVal t)
theorem burgersToEvolutionPsi_def (xStar : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (xStarVal t : ℝ) :
    burgersToEvolutionPsi xStar S xStarVal t =
      1 / deriv (fun z ↦ xStar z t) (spatialInvOn xStar (fun _ ↦ 0) S xStarVal t) := rfl
theorem burgersToEvolutionPsi_apply {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {t y : ℝ}
    (hpos : ∀ w ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) w) (hy : y ∈ Icc 0 (S t)) :
    burgersToEvolutionPsi xStar S (xStar y t) t = 1 / deriv (fun z ↦ xStar z t) y := by
  simp only [burgersToEvolutionPsi_def]; rw [spatialInvOn_left_inv hpos hy]

private lemma burgers_pde_on_Icc_of_at {δ : ℝ} {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {t y : ℝ}
    (ht : 0 < t) (hS_pos : 0 < S t)
    (hx_at : ∀ u ∈ Icc 0 (S t), ContDiffAt ℝ 2 (Function.uncurry xStar) (u, t))
    (hburgers : ∀ u τ, InMovingDomain S u τ →
      deriv (fun r ↦ xStar u r) τ =
        deriv (fun z ↦ deriv (fun w ↦ xStar w τ) z) u -
          2 * δ * xStar u τ * deriv (fun z ↦ xStar z τ) u)
    (hy : y ∈ Icc 0 (S t)) :
    deriv (fun r ↦ xStar y r) t =
      deriv (fun z ↦ deriv (fun w ↦ xStar w t) z) y -
        2 * δ * xStar y t * deriv (fun z ↦ xStar z t) y := by
  have hy2 := hx_at y hy
  have hy1 := hy2.of_le one_le_two
  have hxy1 := contDiffAt_partial_space (n := 1) hy2
  have hrhs_at : ContinuousAt (fun u ↦
      deriv (fun z ↦ deriv (fun w ↦ xStar w t) z) u -
        2 * δ * xStar u t * deriv (fun z ↦ xStar z t) u) y :=
    (continuousAt_space_of_at (x := y) (t := t)
      (contDiffAt_partial_space (n := 0) hxy1)).sub
      ((continuousAt_const.mul
        (continuousAt_space_of_at (x := y) (t := t) (hy1.of_le zero_le_one))).mul
        (continuousAt_space_of_at (x := y) (t := t) (hxy1.of_le zero_le_one)))
  rcases mem_closure_iff_seq_limit.mp (by rw [closure_Ioo hS_pos.ne]; exact hy) with
    ⟨seq, hseq_mem, hseq_tendsto⟩
  exact tendsto_nhds_unique
    ((continuousAt_partial_time_of_at hy1).tendsto.comp hseq_tendsto)
    ((hrhs_at.tendsto.comp hseq_tendsto).congr fun n ↦
      (hburgers (seq n) t ⟨ht, (hseq_mem n).1, (hseq_mem n).2⟩).symm)

private lemma hasDerivAt_burgersToEvolutionPsi_space_of_at {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    {t xStarVal : ℝ} (hS_nonneg : 0 ≤ S t)
    (hx_at : ∀ y ∈ Icc 0 (S t), ContDiffAt ℝ 3 (Function.uncurry xStar) (y, t))
    (hpos : ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y)
    (hx : xStarVal ∈ Icc (xStar 0 t) (xStar (S t) t)) :
    HasDerivAt (fun z ↦ burgersToEvolutionPsi xStar S z t)
      (-deriv (fun z ↦ deriv (fun w ↦ xStar w t) z)
          (spatialInvOn xStar (fun _ ↦ 0) S xStarVal t) *
        burgersToEvolutionPsi xStar S xStarVal t ^ 3) xStarVal := by
  obtain ⟨hy_mem, _⟩ := spatialInvOn_mem_and_apply (a := fun _ ↦ 0) (b := S) hS_nonneg hpos hx
  set y := spatialInvOn xStar (fun _ ↦ 0) S xStarVal t
  have hfy_pos : 0 < deriv (fun w ↦ xStar w t) y := hpos y hy_mem
  have hd_comp := (hasDerivAt_space_of_at
    ((contDiffAt_partial_space (n := 2) (hx_at y hy_mem)).of_le one_le_two)).comp xStarVal
    (hasDerivAt_spatialInvOn_space_of_at (a := fun _ ↦ 0) (b := S) hS_nonneg
      (fun u hu ↦ contDiffAt_space ((hx_at u hu).of_le (by norm_num))) hpos hx)
  simpa only [Function.comp_def, one_div, Pi.inv_def, burgersToEvolutionPsi_def] using
    (hd_comp.inv hfy_pos.ne').congr_deriv (by
      change -(deriv (fun z ↦ deriv (fun w ↦ xStar w t) z) y *
          (1 / deriv (fun w ↦ xStar w t) y)) / deriv (fun w ↦ xStar w t) y ^ 2 =
        -deriv (fun z ↦ deriv (fun w ↦ xStar w t) z) y * (deriv (fun z ↦ xStar z t) y)⁻¹ ^ 3
      field_simp [hfy_pos.ne'])

private lemma differentiableAt_burgersToEvolutionPsi_flux_of_at {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    {t xStarVal : ℝ} (hS_nonneg : 0 ≤ S t)
    (hx_at : ∀ y ∈ Icc 0 (S t), ContDiffAt ℝ 3 (Function.uncurry xStar) (y, t))
    (hpos : ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y)
    (hx : xStarVal ∈ Ioo (xStar 0 t) (xStar (S t) t)) :
    DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ burgersToEvolutionPsi xStar S w t) z /
      burgersToEvolutionPsi xStar S z t ^ 2) xStarVal := by
  have hx_cd1 : ∀ u ∈ Icc 0 (S t), ContDiffAt ℝ 1 (fun z ↦ xStar z t) u :=
    fun u hu ↦ contDiffAt_space ((hx_at u hu).of_le (by norm_num))
  have hev : (fun z ↦ deriv (fun w ↦ burgersToEvolutionPsi xStar S w t) z /
        burgersToEvolutionPsi xStar S z t ^ 2) =ᶠ[𝓝 xStarVal]
      (fun z ↦ -deriv (fun u ↦ deriv (fun w ↦ xStar w t) u)
          (spatialInvOn xStar (fun _ ↦ 0) S z t) *
        burgersToEvolutionPsi xStar S z t) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    obtain ⟨hy_mem, _⟩ := spatialInvOn_mem_and_apply (a := fun _ ↦ 0) (b := S) hS_nonneg
      hpos (Ioo_subset_Icc_self hz)
    have hΨ_pos : 0 < burgersToEvolutionPsi xStar S z t := by
      simp only [burgersToEvolutionPsi_def]; exact one_div_pos.mpr (hpos _ hy_mem)
    rw [(hasDerivAt_burgersToEvolutionPsi_space_of_at hS_nonneg hx_at hpos
      (Ioo_subset_Icc_self hz)).deriv]; field_simp [hΨ_pos.ne']
  obtain ⟨hy₀_mem, _⟩ := spatialInvOn_mem_and_apply (a := fun _ ↦ 0) (b := S) hS_nonneg
    hpos (Ioo_subset_Icc_self hx)
  exact (((differentiableAt_space_of_at
    (contDiffAt_partial_space (n := 1) (contDiffAt_partial_space (n := 2) (hx_at _ hy₀_mem)))).comp
    xStarVal (hasDerivAt_spatialInvOn_space_of_at (a := fun _ ↦ 0) (b := S) hS_nonneg hx_cd1 hpos
      (Ioo_subset_Icc_self hx)).differentiableAt).neg.mul
    (hasDerivAt_burgersToEvolutionPsi_space_of_at hS_nonneg hx_at hpos
      (Ioo_subset_Icc_self hx)).differentiableAt).congr_of_eventuallyEq hev

private lemma burgers_xStar_mono_of_at {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {t : ℝ}
    (hx_at : ∀ y ∈ Icc 0 (S t), ContDiffAt ℝ 1 (Function.uncurry xStar) (y, t))
    (hpos : ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y) :
    StrictMonoOn (fun y ↦ xStar y t) (Icc 0 (S t)) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 (S t))
    (fun y hy ↦ (differentiableAt_space_of_at (hx_at y hy)).continuousAt.continuousWithinAt)
    (fun y hy ↦ hpos y (interior_subset hy))

private lemma burgersToEvolutionPsi_left_eq {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hS_nonneg : 0 ≤ S t) (hpos : ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y) :
    burgersToEvolutionPsi xStar S (burgersLeftBoundary xStar t) t =
      1 / deriv (fun z ↦ xStar z t) 0 := by
  rw [burgersLeftBoundary_of_pos ht]
  exact burgersToEvolutionPsi_apply hpos (left_mem_Icc.mpr hS_nonneg)

private lemma burgersToEvolutionPsi_right_eq {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hS_nonneg : 0 ≤ S t) (hpos : ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y) :
    burgersToEvolutionPsi xStar S (burgersRightBoundary xStar S t) t =
      1 / deriv (fun z ↦ xStar z t) (S t) := by
  rw [burgersRightBoundary_of_pos ht]
  exact burgersToEvolutionPsi_apply hpos (right_mem_Icc.mpr hS_nonneg)

private lemma deriv_S_eq_evolution_flux_of_at {δ : ℝ} {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hS_pos : 0 < S t) (hS_diff : DifferentiableAt ℝ S t)
    (hx_at : ∀ y ∈ Icc 0 (S t), ContDiffAt ℝ 3 (Function.uncurry xStar) (y, t))
    (hpos : ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y)
    (hburgers : ∀ u τ, InMovingDomain S u τ →
      deriv (fun r ↦ xStar u r) τ =
        deriv (fun z ↦ deriv (fun w ↦ xStar w τ) z) u -
          2 * δ * xStar u τ * deriv (fun z ↦ xStar z τ) u) :
    deriv S t =
      burgersToEvolutionPsi xStar S (burgersRightBoundary xStar S t) t *
        deriv (burgersRightBoundary xStar S) t +
        deriv (fun z ↦ burgersToEvolutionPsi xStar S z t)
          (burgersRightBoundary xStar S t) /
          burgersToEvolutionPsi xStar S (burgersRightBoundary xStar S t) t ^ 2 +
        2 * δ * burgersRightBoundary xStar S t := by
  have hx_1 : ∀ y ∈ Icc 0 (S t), ContDiffAt ℝ 1 (Function.uncurry xStar) (y, t) :=
    fun y hy ↦ (hx_at y hy).of_le (by norm_num)
  have hX1_deriv : HasDerivAt (burgersRightBoundary xStar S)
      (deriv (fun z ↦ xStar z t) (S t) * deriv S t + deriv (fun r ↦ xStar (S t) r) t) t :=
    (hasDerivAt_uncurry_comp_of_at (hx_1 (S t) (right_mem_Icc.mpr hS_pos.le))
      hS_diff.hasDerivAt).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds ht] with τ hτ; exact burgersRightBoundary_of_pos hτ)
  have hxR_mem : burgersRightBoundary xStar S t ∈ Icc (xStar 0 t) (xStar (S t) t) := by
    rw [burgersRightBoundary_of_pos ht]
    exact right_mem_Icc.mpr ((burgers_xStar_mono_of_at hx_1 hpos)
      (left_mem_Icc.mpr hS_pos.le) (right_mem_Icc.mpr hS_pos.le) hS_pos).le
  have hdΨ1 := (hasDerivAt_burgersToEvolutionPsi_space_of_at hS_pos.le hx_at hpos hxR_mem).deriv
  have hinv_S : spatialInvOn xStar (fun _ ↦ 0) S (burgersRightBoundary xStar S t) t = S t := by
    rw [burgersRightBoundary_of_pos ht]
    exact spatialInvOn_left_inv hpos (right_mem_Icc.mpr hS_pos.le)
  rw [hinv_S] at hdΨ1
  rw [hX1_deriv.deriv,
    burgers_pde_on_Icc_of_at ht hS_pos
      (fun u hu ↦ (hx_at u hu).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
      hburgers (right_mem_Icc.mpr hS_pos.le),
    hdΨ1, burgersToEvolutionPsi_right_eq ht hS_pos.le hpos, burgersRightBoundary_of_pos ht]
  field_simp [(hpos (S t) (right_mem_Icc.mpr hS_pos.le)).ne']; ring

private lemma integral_mul_burgersToEvolutionPsi_eq_of_at {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hS_nonneg : 0 ≤ S t)
    (hx_at : ∀ y ∈ Icc 0 (S t), ContDiffAt ℝ 2 (Function.uncurry xStar) (y, t))
    (hpos : ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y) :
    ∫ σ in burgersLeftBoundary xStar t..burgersRightBoundary xStar S t,
      σ * burgersToEvolutionPsi xStar S σ t = ∫ y in (0 : ℝ)..S t, xStar y t := by
  rw [burgersLeftBoundary_of_pos ht, burgersRightBoundary_of_pos ht]
  have hS_Icc : uIcc (0 : ℝ) (S t) = Icc 0 (S t) := uIcc_of_le hS_nonneg
  have hf_deriv : ∀ y ∈ uIcc (0 : ℝ) (S t),
      HasDerivAt (fun z ↦ xStar z t) (deriv (fun z ↦ xStar z t) y) y :=
    fun y hy ↦ hasDerivAt_space_of_at ((hx_at y (hS_Icc ▸ hy)).of_le one_le_two)
  have hf'_cont : ContinuousOn (fun y ↦ deriv (fun z ↦ xStar z t) y) (uIcc (0 : ℝ) (S t)) :=
    fun y hy ↦ (continuousAt_space_of_at (x := y) (t := t)
      ((contDiffAt_partial_space (n := 1) (hx_at y (hS_Icc ▸ hy))).of_le
        zero_le_one)).continuousWithinAt
  have hg_cont : Continuous (fun σ ↦
      let c := max (xStar 0 t) (min (xStar (S t) t) σ)
      c * burgersToEvolutionPsi xStar S c t) := by
    have hm := (burgers_xStar_mono_of_at (fun u hu ↦ (hx_at u hu).of_le one_le_two) hpos).monotoneOn
    have hx01 : xStar 0 t ≤ xStar (S t) t :=
      hm (left_mem_Icc.mpr hS_nonneg) (right_mem_Icc.mpr hS_nonneg) hS_nonneg
    let clamp : ℝ → ℝ := fun σ ↦ max (xStar 0 t) (min (xStar (S t) t) σ)
    have hclamp_cont : Continuous clamp :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ σ : ℝ, clamp σ ∈ Icc (xStar 0 t) (xStar (S t) t) := fun σ ↦
      ⟨le_max_left _ _, max_le hx01 (min_le_left _ _)⟩
    have hinv_cont : Continuous (fun σ ↦ spatialInvOn xStar (fun _ ↦ 0) S (clamp σ) t) := by
      rw [continuous_iff_continuousAt]; intro σ
      have hd := hasDerivAt_spatialInvOn_space_of_at (a := fun _ ↦ 0) (b := S) hS_nonneg
        (fun u hu ↦ contDiffAt_space ((hx_at u hu).of_le one_le_two)) hpos (hclamp_mem σ)
      exact hd.continuousAt.comp (hclamp_cont.continuousAt)
    have hxy_cont : Continuous (fun σ ↦
        deriv (fun z ↦ xStar z t) (spatialInvOn xStar (fun _ ↦ 0) S (clamp σ) t)) := by
      rw [continuous_iff_continuousAt]; intro σ
      obtain ⟨hy_mem, _⟩ := spatialInvOn_mem_and_apply (a := fun _ ↦ 0) (b := S) hS_nonneg
        hpos (hclamp_mem σ)
      have hxy_c : ContinuousAt (fun y ↦ deriv (fun z ↦ xStar z t) y)
          (spatialInvOn xStar (fun _ ↦ 0) S (clamp σ) t) :=
        continuousAt_space_of_at (x := spatialInvOn xStar (fun _ ↦ 0) S (clamp σ) t) (t := t)
          ((contDiffAt_partial_space (n := 1) (hx_at _ hy_mem)).of_le zero_le_one)
      exact ContinuousAt.comp
        (f := fun r ↦ spatialInvOn xStar (fun _ ↦ 0) S (clamp r) t) (x := σ)
        hxy_c hinv_cont.continuousAt
    have hne : ∀ σ : ℝ,
        deriv (fun z ↦ xStar z t) (spatialInvOn xStar (fun _ ↦ 0) S (clamp σ) t) ≠ 0 := by
      intro σ
      obtain ⟨hy_mem, _⟩ := spatialInvOn_mem_and_apply (a := fun _ ↦ 0) (b := S) hS_nonneg
        hpos (hclamp_mem σ)
      exact (hpos _ hy_mem).ne'
    exact (hclamp_cont.mul ((continuous_const (y := (1 : ℝ))).div hxy_cont hne)).congr fun σ ↦ by
      simp [clamp, burgersToEvolutionPsi_def]
  have hsub := intervalIntegral.integral_comp_mul_deriv hf_deriv hf'_cont hg_cont
  have hm := (burgers_xStar_mono_of_at (fun u hu ↦ (hx_at u hu).of_le one_le_two) hpos).monotoneOn
  have hx01 : xStar 0 t ≤ xStar (S t) t :=
    hm (left_mem_Icc.mpr hS_nonneg) (right_mem_Icc.mpr hS_nonneg) hS_nonneg
  have hcongr_l : ∫ σ in xStar 0 t..xStar (S t) t,
      (let c := max (xStar 0 t) (min (xStar (S t) t) σ); c * burgersToEvolutionPsi xStar S c t) =
      ∫ σ in xStar 0 t..xStar (S t) t, σ * burgersToEvolutionPsi xStar S σ t := by
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [uIcc_of_le hx01] at hσ
    dsimp only
    rw [min_eq_right hσ.2, max_eq_right hσ.1]
  rw [← hcongr_l, ← hsub]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [hS_Icc] at hy
  have hy_img : xStar y t ∈ Icc (xStar 0 t) (xStar (S t) t) :=
    ⟨hm (left_mem_Icc.mpr hS_nonneg) hy hy.1, hm hy (right_mem_Icc.mpr hS_nonneg) hy.2⟩
  dsimp only [Function.comp_def]
  rw [min_eq_right hy_img.2, max_eq_right hy_img.1, burgersToEvolutionPsi_apply hpos hy]
  field_simp [(hpos y hy).ne']

/-- Basepoint-`t0` (`t0 > 0`) version of Theorem 3.1 (`\eqref{b4}`, `\eqref{b6}`–`\eqref{b9}` ⟹
`\eqref{C}`, `\eqref{c4}`, `\eqref{c5}`, `\eqref{ache}`): sends a positive-slope `C^3` Burgers
solution `(x*, S)` on an open neighborhood `U` of `{(y, t) | 0 < t ∧ y ∈ [0, S(t)]}` to
`IsEvolutionSourceSolutionFrom t0 δ q L Tm C Ψ X0 X1` without requiring `t → 0⁺` decay of
`x*(0, t)`. -/
theorem theorem_3_1_on {t0 δ q : ℝ} {L Tm C : ℝ → ℝ} {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    {U : Set (ℝ × ℝ)}
    (ht0 : 0 < t0)
    (hBurgers : IsBurgersMovingBoundarySolution δ q L Tm C xStar S)
    (hU_open : IsOpen U)
    (hU_sub : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), (y, t) ∈ U)
    (hx_reg : ContDiffOn ℝ 3 (Function.uncurry xStar) U)
    (hx_y_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y)
    (hL_ne : ∀ t, 0 < t → L t ≠ 0)
    (hH_integrable : ∀ t, 0 < t →
      IntervalIntegrable (evolutionSourceAux δ L Tm C (burgersToEvolutionPsi xStar S)
        (burgersLeftBoundary xStar) (burgersRightBoundary xStar S)) volume t0 t) :
    IsEvolutionSourceSolutionFrom t0 δ q L Tm C (burgersToEvolutionPsi xStar S)
      (burgersLeftBoundary xStar) (burgersRightBoundary xStar S) := by
  let Spos := hBurgers.hS_pos; let xpos := hx_y_pos
  let Ψ := burgersToEvolutionPsi xStar S
  let X0 := burgersLeftBoundary xStar; let X1 := burgersRightBoundary xStar S
  have hx_at : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), ContDiffAt ℝ 3 (Function.uncurry xStar) (y, t) :=
    fun t ht y hy ↦ (hx_reg (y, t) (hU_sub t ht y hy)).contDiffAt
      (hU_open.mem_nhds (hU_sub t ht y hy))
  have hx_at1 : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), ContDiffAt ℝ 1 (Function.uncurry xStar) (y, t) :=
    fun t ht y hy ↦ (hx_at t ht y hy).of_le (by norm_num)
  have hev_X0 : ∀ {t : ℝ}, 0 < t → X0 =ᶠ[𝓝 t] fun τ ↦ xStar 0 τ :=
    fun ht ↦ by filter_upwards [Ioi_mem_nhds ht] with τ hτ; exact burgersLeftBoundary_of_pos hτ
  have hev_X1 : ∀ {t : ℝ}, 0 < t → X1 =ᶠ[𝓝 t] fun τ ↦ xStar (S τ) τ :=
    fun ht ↦ by filter_upwards [Ioi_mem_nhds ht] with τ hτ; exact burgersRightBoundary_of_pos hτ
  have hX0_hd : ∀ {t : ℝ}, 0 < t → HasDerivAt X0
      (deriv (fun z ↦ deriv (fun w ↦ xStar w t) z) 0 -
        2 * δ * xStar 0 t * deriv (fun z ↦ xStar z t) 0) t := fun {t} ht ↦ by
    have hd := hasDerivAt_time_of_at (hx_at1 t ht 0 (left_mem_Icc.mpr (Spos t ht).le))
    rw [burgers_pde_on_Icc_of_at ht (Spos t ht)
      (fun u hu ↦ (hx_at t ht u hu).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
      hBurgers.hburgers (left_mem_Icc.mpr (Spos t ht).le)] at hd
    exact hd.congr_of_eventuallyEq (hev_X0 ht)
  have hX1_hd : ∀ {t : ℝ}, 0 < t → HasDerivAt X1
      (deriv (fun z ↦ xStar z t) (S t) * deriv S t + deriv (fun r ↦ xStar (S t) r) t) t :=
    fun {t} ht ↦
      (hasDerivAt_uncurry_comp_of_at (hx_at1 t ht (S t) (right_mem_Icc.mpr (Spos t ht).le))
        (hBurgers.hS_diff t ht).hasDerivAt).congr_of_eventuallyEq (hev_X1 ht)
  have hinv_2d : ∀ {z t : ℝ}, 0 < t → z ∈ Ioo (xStar 0 t) (xStar (S t) t) →
      ContDiffAt ℝ 3 (Function.uncurry (spatialInvOn xStar (fun _ ↦ 0) S)) (z, t) :=
    fun {z t} ht hz ↦ by
      obtain ⟨hy_mem, _⟩ := spatialInvOn_mem_and_apply (a := fun _ ↦ 0) (b := S)
        (Spos t ht).le (xpos t ht) (Ioo_subset_Icc_self hz)
      exact contDiffAt_spatialInvOn_2d_of_at (by norm_num) (hx_at t ht _ hy_mem)
        continuousAt_const (hBurgers.hS_diff t ht).continuousAt
        (by filter_upwards [Ioi_mem_nhds ht] with τ hτ; exact (Spos τ hτ).le)
        (by filter_upwards [Ioi_mem_nhds ht] with τ hτ; exact xpos τ hτ) hz
  refine
    { ht0 := ht0, hδ := hBurgers.hδ, hq := hBurgers.hq, hC_pos := hBurgers.hC_pos
      hC_diff := hBurgers.hC_diff
      hX_lt := fun t ht ↦ by
        rw [burgersLeftBoundary_of_pos ht, burgersRightBoundary_of_pos ht]
        exact (burgers_xStar_mono_of_at (hx_at1 t ht) (xpos t ht))
          (left_mem_Icc.mpr (Spos t ht).le) (right_mem_Icc.mpr (Spos t ht).le) (Spos t ht)
      hX0_diff := fun t ht ↦ (hX0_hd ht).differentiableAt
      hX1_diff := fun t ht ↦ (hX1_hd ht).differentiableAt
      hΨ_nonzero := fun t ht xStarVal hx ↦ by
        rw [burgersLeftBoundary_of_pos ht, burgersRightBoundary_of_pos ht] at hx
        obtain ⟨hy_mem, _⟩ := spatialInvOn_mem_and_apply (a := fun _ ↦ 0) (b := S)
          (Spos t ht).le (xpos t ht) hx
        simp only [burgersToEvolutionPsi_def]; exact one_div_ne_zero (xpos t ht _ hy_mem).ne'
      hΨ_x_diff := fun t ht xStarVal hx ↦ by
        rw [burgersLeftBoundary_of_pos ht, burgersRightBoundary_of_pos ht] at hx
        exact (hasDerivAt_burgersToEvolutionPsi_space_of_at (Spos t ht).le (hx_at t ht)
          (xpos t ht) hx).differentiableAt
      hΨ_flux_diff := fun t ht xStarVal hx ↦ by
        rw [burgersLeftBoundary_of_pos ht, burgersRightBoundary_of_pos ht] at hx
        exact differentiableAt_burgersToEvolutionPsi_flux_of_at (Spos t ht).le (hx_at t ht)
          (xpos t ht) hx
      hΨ_t_diff := ?_, hpde := ?_
      hbc_i := fun t ht ↦ by
        rw [← deriv_S_eq_evolution_flux_of_at ht (Spos t ht) (hBurgers.hS_diff t ht)
          (hx_at t ht) (xpos t ht) hBurgers.hburgers,
          burgersToEvolutionPsi_right_eq ht (Spos t ht).le (xpos t ht), one_div_one_div,
          burgersRightBoundary_of_pos ht, hBurgers.hbc_S_flux t ht]
        ring
      hbc_ii := ?_
      hbc_iii := fun t ht ↦ by
        rw [← deriv_S_eq_evolution_flux_of_at ht (Spos t ht) (hBurgers.hS_diff t ht)
          (hx_at t ht) (xpos t ht) hBurgers.hburgers]; exact hBurgers.hC_ode t ht
      hX0_int := ?_
      hX1_eq := fun t ht ↦ by rw [burgersRightBoundary_of_pos ht, hBurgers.hbc_S_val t ht] }
  · intro xStarVal t ht hlt1 hlt2
    rw [burgersLeftBoundary_of_pos ht] at hlt1; rw [burgersRightBoundary_of_pos ht] at hlt2
    have hinv_t : DifferentiableAt ℝ (fun τ ↦ spatialInvOn xStar (fun _ ↦ 0) S xStarVal τ) t :=
      ((hinv_2d ht ⟨hlt1, hlt2⟩).differentiableAt (by norm_num)).comp t
        ((differentiableAt_const xStarVal).prodMk differentiableAt_id)
    obtain ⟨hy_mem, _⟩ := spatialInvOn_mem_and_apply (a := fun _ ↦ 0) (b := S)
      (Spos t ht).le (xpos t ht) ⟨hlt1.le, hlt2.le⟩
    exact (((hasDerivAt_uncurry_comp_of_at
      ((contDiffAt_partial_space (n := 2) (hx_at t ht _ hy_mem)).of_le one_le_two)
      hinv_t.hasDerivAt).differentiableAt).inv (xpos t ht _ hy_mem).ne').congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [burgersToEvolutionPsi_def, one_div])
  · intro xStarVal t ht hlt1 hlt2
    rw [burgersLeftBoundary_of_pos ht] at hlt1; rw [burgersRightBoundary_of_pos ht] at hlt2
    let yInv := spatialInvOn xStar (fun _ ↦ 0) S
    have hmix := deriv_time_deriv_space_eq ((hinv_2d ht ⟨hlt1, hlt2⟩).of_le (by norm_num))
    have hX0_c := (hX0_hd ht).continuousAt
    have hX1_c := (hX1_hd ht).continuousAt
    have hev_space : (fun τ ↦ deriv (fun z ↦ yInv z τ) xStarVal) =ᶠ[𝓝 t]
        (fun τ ↦ Ψ xStarVal τ) := by
      have hlt1_X0 : X0 t - xStarVal < 0 := by
        dsimp only [X0]; rw [burgersLeftBoundary_of_pos ht]; linarith
      have hlt2_X1 : xStarVal - X1 t < 0 := by
        dsimp only [X1]; rw [burgersRightBoundary_of_pos ht]; linarith
      filter_upwards [Ioi_mem_nhds ht,
        (hX0_c.sub continuousAt_const).eventually (Iio_mem_nhds hlt1_X0),
        (continuousAt_const.sub hX1_c).eventually (Iio_mem_nhds hlt2_X1)] with
        τ hτ h1 h2
      have h1' : xStar 0 τ < xStarVal := by
        have : X0 τ - xStarVal < 0 := h1
        dsimp only [X0] at this; rw [burgersLeftBoundary_of_pos hτ] at this; linarith
      have h2' : xStarVal < xStar (S τ) τ := by
        have : xStarVal - X1 τ < 0 := h2
        dsimp only [X1] at this; rw [burgersRightBoundary_of_pos hτ] at this; linarith
      exact (hasDerivAt_spatialInvOn_space_of_at (a := fun _ ↦ 0) (b := S) (Spos τ hτ).le
        (fun u hu ↦ contDiffAt_space (hx_at1 τ hτ u hu)) (xpos τ hτ)
        ⟨h1'.le, h2'.le⟩).deriv
    have hev_time : ∀ᶠ z in 𝓝 xStarVal, deriv (fun τ ↦ yInv z τ) t =
        deriv (fun w ↦ Ψ w t) z / Ψ z t ^ 2 + 2 * δ * z := by
      filter_upwards [Ioo_mem_nhds hlt1 hlt2] with z hz
      have hy_ioo := spatialInvOn_mem_Ioo (a := fun _ ↦ 0) (b := S) (Spos t ht).le (xpos t ht) hz
      obtain ⟨hy_mem, happly⟩ := spatialInvOn_mem_and_apply (a := fun _ ↦ 0) (b := S)
        (Spos t ht).le (xpos t ht) (Ioo_subset_Icc_self hz)
      have hy_t_diff : DifferentiableAt ℝ (fun τ ↦ yInv z τ) t :=
        ((hinv_2d ht hz).differentiableAt (by norm_num)).comp t
          ((differentiableAt_const z).prodMk differentiableAt_id)
      have hzero : deriv (fun w ↦ xStar w t) (yInv z t) * deriv (fun τ ↦ yInv z τ) t +
          deriv (fun r ↦ xStar (yInv z t) r) t = 0 := by
        have hconst_t : (fun τ ↦ xStar (yInv z τ) τ) =ᶠ[𝓝 t] fun _ ↦ z := by
          have hz1_X0 : X0 t - z < 0 := by
            dsimp only [X0]; rw [burgersLeftBoundary_of_pos ht]; linarith [hz.1]
          have hz2_X1 : z - X1 t < 0 := by
            dsimp only [X1]; rw [burgersRightBoundary_of_pos ht]; linarith [hz.2]
          filter_upwards [Ioi_mem_nhds ht,
            (hX0_c.sub continuousAt_const).eventually (Iio_mem_nhds hz1_X0),
            (continuousAt_const.sub hX1_c).eventually (Iio_mem_nhds hz2_X1)] with
            τ hτ h1 h2
          have h1' : xStar 0 τ < z := by
            have : X0 τ - z < 0 := h1
            dsimp only [X0] at this; rw [burgersLeftBoundary_of_pos hτ] at this; linarith
          have h2' : z < xStar (S τ) τ := by
            have : z - X1 τ < 0 := h2
            dsimp only [X1] at this; rw [burgersRightBoundary_of_pos hτ] at this; linarith
          exact (spatialInvOn_mem_and_apply (a := fun _ ↦ 0) (b := S) (Spos τ hτ).le
            (xpos τ hτ) ⟨h1'.le, h2'.le⟩).2
        have hd0 := ((hasDerivAt_uncurry_comp_of_at (hx_at1 t ht _ hy_mem)
          hy_t_diff.hasDerivAt).congr_of_eventuallyEq hconst_t.symm).deriv
        rw [deriv_const, eq_comm] at hd0
        exact hd0
      have hfy_pos := xpos t ht (yInv z t) hy_mem
      have hΨ_pos : 0 < Ψ z t := by
        simp only [Ψ, burgersToEvolutionPsi_def]; exact one_div_pos.mpr hfy_pos
      have hrel : deriv (fun τ ↦ yInv z τ) t =
          -deriv (fun r ↦ xStar (yInv z t) r) t / deriv (fun w ↦ xStar w t) (yInv z t) := by
        rw [eq_div_iff hfy_pos.ne']; linarith
      rw [hrel, hBurgers.hburgers (yInv z t) t ⟨ht, hy_ioo.1, hy_ioo.2⟩, happly,
        (hasDerivAt_burgersToEvolutionPsi_space_of_at (Spos t ht).le (hx_at t ht) (xpos t ht)
          (Ioo_subset_Icc_self hz)).deriv]
      dsimp only [yInv, Ψ, burgersToEvolutionPsi_def] at hfy_pos ⊢
      field_simp [hfy_pos.ne', hΨ_pos.ne']; ring
    rw [← Filter.EventuallyEq.deriv_eq hev_space, hmix, Filter.EventuallyEq.deriv_eq hev_time]
    exact ((differentiableAt_burgersToEvolutionPsi_flux_of_at (Spos t ht).le (hx_at t ht)
      (xpos t ht) ⟨hlt1, hlt2⟩).hasDerivAt.add
      (by simpa using (hasDerivAt_id xStarVal).const_mul (2 * δ))).deriv
  · intro t ht
    have hd_aux : ∀ τ, 0 < τ → HasDerivAt (fun r ↦ -δ * ∫ σ in (0 : ℝ)..S r, xStar σ r)
        (evolutionSourceAux δ L Tm C Ψ X0 X1 τ) τ := fun τ hτ ↦ by
      have hΨ1_ne : Ψ (X1 τ) τ ≠ 0 := by
        dsimp only [Ψ, X1]
        rw [burgersToEvolutionPsi_right_eq hτ (Spos τ hτ).le (xpos τ hτ)]
        exact one_div_ne_zero (xpos τ hτ (S τ) (right_mem_Icc.mpr (Spos τ hτ).le)).ne'
      exact hasDerivAt_neg_delta_integral_xStar_of_at hτ hBurgers.hδ.ne' (hBurgers.hC_pos τ hτ).ne'
        (hL_ne τ hτ) hΨ1_ne
        (fun y hy ↦ (hx_at τ hτ y hy).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
        (Spos τ hτ) (hBurgers.hS_diff τ hτ)
        (fun y hy ↦ hBurgers.hburgers y τ hy) (hBurgers.hbc_S_flux τ hτ) (hBurgers.hbc_S_val τ hτ)
        (burgersLeftBoundary_of_pos hτ) (burgersRightBoundary_of_pos hτ)
        (by dsimp only [Ψ, X0]
            rw [burgersToEvolutionPsi_left_eq hτ (Spos τ hτ).le (xpos τ hτ), one_div_one_div])
        (by dsimp only [Ψ, X1]
            rw [burgersToEvolutionPsi_right_eq hτ (Spos τ hτ).le (xpos τ hτ), one_div_one_div])
    have huIcc_pos : ∀ τ ∈ uIcc t0 t, 0 < τ := fun τ hτ ↦
      lt_of_lt_of_le (lt_min ht0 ht) hτ.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hd_aux τ (huIcc_pos τ hτ)) (hH_integrable t ht)
    have hcov := integral_mul_burgersToEvolutionPsi_eq_of_at ht0 (Spos t0 ht0).le
      (fun y hy ↦ (hx_at t0 ht0 y hy).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) (xpos t0 ht0)
    have hsymm : δ * ∫ σ in S t..0, xStar σ t = -δ * ∫ σ in (0 : ℝ)..S t, xStar σ t := by
      rw [intervalIntegral.integral_symm 0 (S t)]; ring
    have hcov' : -δ * ∫ σ in X0 t0..X1 t0, σ * Ψ σ t0 = -δ * ∫ y in (0 : ℝ)..S t0, xStar y t0 := by
      dsimp only [Ψ, X0, X1]; rw [hcov]
    dsimp only [Ψ, X0, X1] at hftc ⊢
    rw [burgersToEvolutionPsi_left_eq ht (Spos t ht).le (xpos t ht), one_div_one_div,
      burgersLeftBoundary_of_pos ht, hBurgers.hbc_zero t ht, hsymm, hcov, hftc]; ring_nf
  · intro t ht
    let g_b : ℝ → ℝ := fun τ ↦ deriv (fun z ↦ deriv (fun w ↦ xStar w τ) z) 0 -
      2 * δ * xStar 0 τ * deriv (fun z ↦ xStar z τ) 0
    let g_e : ℝ → ℝ := fun τ ↦
      deriv (fun z ↦ Ψ z τ) (X0 τ) / Ψ (X0 τ) τ ^ 3 + 2 * δ * (X0 τ / Ψ (X0 τ) τ)
    have huIcc_pos : ∀ τ ∈ uIcc t0 t, 0 < τ := fun τ hτ ↦
      lt_of_lt_of_le (lt_min ht0 ht) hτ.1
    have hcongr : ∀ τ ∈ uIcc t0 t, g_e τ = -g_b τ := fun τ hτ ↦ by
      have hτpos := huIcc_pos τ hτ
      have hxL_mem : X0 τ ∈ Icc (xStar 0 τ) (xStar (S τ) τ) := by
        dsimp only [X0]
        rw [burgersLeftBoundary_of_pos hτpos]
        exact left_mem_Icc.mpr ((burgers_xStar_mono_of_at (hx_at1 τ hτpos) (xpos τ hτpos))
          (left_mem_Icc.mpr (Spos τ hτpos).le) (right_mem_Icc.mpr (Spos τ hτpos).le)
          (Spos τ hτpos)).le
      have hdΨ0 := (hasDerivAt_burgersToEvolutionPsi_space_of_at (Spos τ hτpos).le
        (hx_at τ hτpos) (xpos τ hτpos) hxL_mem).deriv
      have hinv_0 : spatialInvOn xStar (fun _ ↦ 0) S (X0 τ) τ = 0 := by
        dsimp only [X0]
        rw [burgersLeftBoundary_of_pos hτpos]
        exact spatialInvOn_left_inv (xpos τ hτpos) (left_mem_Icc.mpr (Spos τ hτpos).le)
      rw [hinv_0] at hdΨ0; dsimp only [g_e, g_b, Ψ, X0]
      rw [hdΨ0, burgersToEvolutionPsi_left_eq hτpos (Spos τ hτpos).le (xpos τ hτpos),
        burgersLeftBoundary_of_pos hτpos]
      field_simp [(xpos τ hτpos 0 (left_mem_Icc.mpr (Spos τ hτpos).le)).ne']; ring
    have hgb_cont : ContinuousOn g_b (uIcc t0 t) := by
      intro τ hτ
      have hτpos := huIcc_pos τ hτ
      have h03 := hx_at τ hτpos 0 (left_mem_Icc.mpr (Spos τ hτpos).le)
      have h01 := hx_at1 τ hτpos 0 (left_mem_Icc.mpr (Spos τ hτpos).le)
      have hxy2 := contDiffAt_partial_space (n := 2) h03
      have hxyy1 := contDiffAt_partial_space (n := 1) hxy2
      have hc0 : ContinuousAt (fun r ↦ xStar 0 r) τ :=
        (h01.comp τ (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
      have hc1 : ContinuousAt (fun r ↦ deriv (fun z ↦ xStar z r) 0) τ :=
        ((hxy2.of_le one_le_two).comp τ (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
      have hc2 : ContinuousAt (fun r ↦ deriv (fun z ↦ deriv (fun w ↦ xStar w r) z) 0) τ :=
        (hxyy1.comp τ (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
      exact (hc2.sub ((continuousAt_const.mul hc0).mul hc1)).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hX0_hd (huIcc_pos τ hτ)) hgb_cont.intervalIntegrable
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg, hftc]; ring

/-- Theorem 3.1 (`\eqref{b4}`, `\eqref{b6}`–`\eqref{b9}` ⟹ `\eqref{C}`, `\eqref{c4}`,
`\eqref{c5}`, `\eqref{ache}`): upper-half-plane basepoint-`t0` (`t0 > 0`) specialization of
`theorem_3_1_on`. A `C^3` Burgers moving-boundary solution `(x*, S)` on `{p : ℝ × ℝ | 0 < p.2}`
with `x*_y > 0` on `[0, S(t)]` yields a basepoint-`t0` solution `(Ψ, X0*, X1*)` of the
two-free-boundary nonlinear evolution problem. -/
theorem theorem_3_1 {t0 δ q : ℝ} {L Tm C : ℝ → ℝ} {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    (ht0 : 0 < t0)
    (hBurgers : IsBurgersMovingBoundarySolution δ q L Tm C xStar S)
    (hx_reg : ContDiffOn ℝ 3 (Function.uncurry xStar) {p : ℝ × ℝ | 0 < p.2})
    (hx_y_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y)
    (hL_ne : ∀ t, 0 < t → L t ≠ 0)
    (hH_integrable : ∀ t, 0 < t →
      IntervalIntegrable (evolutionSourceAux δ L Tm C (burgersToEvolutionPsi xStar S)
        (burgersLeftBoundary xStar) (burgersRightBoundary xStar S)) volume t0 t) :
    IsEvolutionSourceSolutionFrom t0 δ q L Tm C (burgersToEvolutionPsi xStar S)
      (burgersLeftBoundary xStar) (burgersRightBoundary xStar S) :=
  theorem_3_1_on ht0 hBurgers (isOpen_lt continuous_const continuous_snd)
    (fun _ ht _ _ ↦ ht) hx_reg hx_y_pos hL_ne hH_integrable

/-- Impossibility of `t → 0⁺` decay `x*(0, t) → 0` for any positive-slope `C^2` Burgers
moving-boundary solution `(x*, S)` on an open neighborhood `U` of
`{(y, t) | 0 < t ∧ 0 ≤ y ≤ S(t)}`. Defining `Φ0(t) := C(t) exp(δ ∫_0^{S(t)} x*(σ, t) dσ)`, the
Burgers PDE and boundary conditions force `Φ0'(t) = q` for all `t > 0`, so
`Φ0(t) = (Φ0(1) - q) + q t`, while `x*_y(0, t) > 0` and `\eqref{b9}` yield
`Φ0(t) x*(0, t)^2 > q / δ^2 > 0`, which cannot hold as `x*(0, t) → 0`. -/
theorem theorem_3_1_basepoint_zero_impossible_on {δ q : ℝ} {L Tm C : ℝ → ℝ}
    {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hBurgers : IsBurgersMovingBoundarySolution δ q L Tm C xStar S)
    (hU_open : IsOpen U)
    (hU_sub : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), (y, t) ∈ U)
    (hx_reg : ContDiffOn ℝ 2 (Function.uncurry xStar) U)
    (hx_y_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y)
    (hX0_tendsto : Tendsto (fun t ↦ xStar 0 t) (𝓝[>] 0) (𝓝 0)) : False := by
  let I : ℝ → ℝ := fun t ↦ ∫ σ in (0 : ℝ)..S t, xStar σ t
  let Φ0 : ℝ → ℝ := fun t ↦ C t * Real.exp (δ * I t)
  have hΦ0_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt Φ0 q t := fun {t} ht ↦ by
    have hS_pos := hBurgers.hS_pos t ht
    have hC_pos := hBurgers.hC_pos t ht
    have hδ := hBurgers.hδ
    have hx_at : ∀ y ∈ Icc 0 (S t), ContDiffAt ℝ 2 (Function.uncurry xStar) (y, t) :=
      fun y hy ↦ (hx_reg (y, t) (hU_sub t ht y hy)).contDiffAt
        (hU_open.mem_nhds (hU_sub t ht y hy))
    have h0S : uIcc (0 : ℝ) (S t) = Icc 0 (S t) := uIcc_of_le hS_pos.le
    have hI_deriv := hasDerivAt_integral_zero_to_moving_of_at
      (fun σ hσ ↦ (hx_at σ (h0S ▸ hσ)).of_le one_le_two) (hBurgers.hS_diff t ht).hasDerivAt
    have hftc_deriv : ∀ σ ∈ uIcc (0 : ℝ) (S t),
        HasDerivAt (fun w ↦ deriv (fun z ↦ xStar z t) w - δ * xStar w t ^ 2)
          (deriv (fun z ↦ deriv (fun w ↦ xStar w t) z) σ -
            2 * δ * xStar σ t * deriv (fun z ↦ xStar z t) σ) σ := fun σ hσ ↦ by
      have hσ_icc : σ ∈ Icc 0 (S t) := h0S ▸ hσ
      convert (hasDerivAt_space_of_at (contDiffAt_partial_space (n := 1) (hx_at σ hσ_icc))).sub
        (((hasDerivAt_space_of_at ((hx_at σ hσ_icc).of_le one_le_two)).pow 2).const_mul δ)
        using 1
      simp only [Nat.add_one_sub_one, pow_one]; ring
    have hftc_cont : ContinuousOn
        (fun σ ↦ deriv (fun z ↦ deriv (fun w ↦ xStar w t) z) σ -
          2 * δ * xStar σ t * deriv (fun z ↦ xStar z t) σ) (uIcc (0 : ℝ) (S t)) := by
      intro σ hσ
      have hσ_icc : σ ∈ Icc 0 (S t) := h0S ▸ hσ
      have h2 : ContDiffAt ℝ 2 (Function.uncurry xStar) (σ, t) := hx_at σ hσ_icc
      have h1 : ContDiffAt ℝ 1 (Function.uncurry xStar) (σ, t) := h2.of_le one_le_two
      have hxy1 : ContDiffAt ℝ 1 (Function.uncurry fun w r ↦ deriv (fun z ↦ xStar z r) w)
          (σ, t) :=
        contDiffAt_partial_space (n := 1) h2
      exact ((continuousAt_space_of_at (contDiffAt_partial_space (n := 0) hxy1)).sub
        ((continuousAt_const.mul (continuousAt_space_of_at (h1.of_le zero_le_one))).mul
          (continuousAt_space_of_at (hxy1.of_le zero_le_one)))).continuousWithinAt
    have hftc : ∫ σ in (0 : ℝ)..S t, deriv (fun r ↦ xStar σ r) t =
        (deriv (fun z ↦ xStar z t) (S t) - δ * xStar (S t) t ^ 2) -
          (deriv (fun z ↦ xStar z t) 0 - δ * xStar 0 t ^ 2) := by
      rw [intervalIntegral.integral_congr fun σ hσ ↦
        burgers_pde_on_Icc_of_at ht hS_pos hx_at hBurgers.hburgers (h0S ▸ hσ)]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_deriv hftc_cont.intervalIntegrable
    have hΦ0_hd := (hBurgers.hC_diff t ht).hasDerivAt.mul ((hI_deriv.const_mul δ).exp)
    refine hΦ0_hd.congr_deriv ?_
    change deriv C t * Real.exp (δ * I t) +
        C t * (Real.exp (δ * I t) *
          (δ * ((∫ σ in (0 : ℝ)..S t, deriv (fun r ↦ xStar σ r) t) +
            deriv S t * xStar (S t) t))) = q
    rw [hftc, hBurgers.hbc_S_flux t ht, hBurgers.hbc_zero t ht, hBurgers.hbc_S_val t ht,
      hBurgers.hC_ode t ht, intervalIntegral.integral_symm 0 (S t), mul_neg, Real.exp_neg]
    dsimp only [I]
    field_simp [hδ.ne', hC_pos.ne', (Real.exp_pos (δ * ∫ σ in (0 : ℝ)..S t, xStar σ t)).ne']
    ring
  have hΦ0_eq : ∀ {t : ℝ}, 0 < t → Φ0 t = (Φ0 1 - q) + q * t := fun {t} ht ↦ by
    rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope Φ0 (fun _ ↦ q) ht1
        (fun τ hτ ↦ (hΦ0_deriv (lt_of_lt_of_le ht hτ.1)).continuousAt.continuousWithinAt)
        (fun τ hτ ↦ hΦ0_deriv (lt_trans ht hτ.1))
      have hmul := (eq_div_iff (sub_pos.mpr ht1).ne').mp hc
      linarith
    · ring
    · obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope Φ0 (fun _ ↦ q) ht1
        (fun τ hτ ↦ (hΦ0_deriv (lt_of_lt_of_le zero_lt_one hτ.1)).continuousAt.continuousWithinAt)
        (fun τ hτ ↦ hΦ0_deriv (lt_trans zero_lt_one hτ.1))
      have hmul := (eq_div_iff (sub_pos.mpr ht1).ne').mp hc
      linarith
  have hlt : ∀ {t : ℝ}, 0 < t → q / δ ^ 2 < ((Φ0 1 - q) + q * t) * xStar 0 t ^ 2 :=
    fun {t} ht ↦ by
      have hxy0_pos : 0 < deriv (fun z ↦ xStar z t) 0 :=
        hx_y_pos t ht 0 (left_mem_Icc.mpr (hBurgers.hS_pos t ht).le)
      have hbc0 := hBurgers.hbc_zero t ht
      rw [intervalIntegral.integral_symm 0 (S t), mul_neg, Real.exp_neg, neg_mul, neg_div] at hbc0
      change deriv (fun z ↦ xStar z t) 0 - δ * xStar 0 t ^ 2 =
          -(q * (Real.exp (δ * I t))⁻¹ / (δ * C t)) at hbc0
      have hI_ineq :
          q * (Real.exp (δ * I t))⁻¹ / (δ * C t) < δ * xStar 0 t ^ 2 := by
        linarith
      have hΦ0_pos : 0 < Φ0 t := mul_pos (hBurgers.hC_pos t ht) (Real.exp_pos _)
      have hmul := mul_lt_mul_of_pos_left hI_ineq (div_pos hΦ0_pos hBurgers.hδ)
      have hlhs : (Φ0 t / δ) * (q * (Real.exp (δ * I t))⁻¹ / (δ * C t)) = q / δ ^ 2 := by
        dsimp only [Φ0]
        field_simp [hBurgers.hδ.ne', (hBurgers.hC_pos t ht).ne', (Real.exp_pos (δ * I t)).ne']
      have hrhs : (Φ0 t / δ) * (δ * xStar 0 t ^ 2) = Φ0 t * xStar 0 t ^ 2 := by
        field_simp [hBurgers.hδ.ne']
      rw [hlhs, hrhs, hΦ0_eq ht] at hmul
      exact hmul
  have h_lim_coeff :
      Tendsto (fun t : ℝ ↦ (Φ0 1 - q) + q * t) (𝓝[>] 0) (𝓝 (Φ0 1 - q)) := by
    have htend : Tendsto (fun t : ℝ ↦ (Φ0 1 - q) + q * t) (𝓝 0) (𝓝 ((Φ0 1 - q) + q * 0)) :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto
    simpa only [mul_zero, add_zero] using htend.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h_lim : Tendsto (fun t ↦ ((Φ0 1 - q) + q * t) * xStar 0 t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, mul_zero] using h_lim_coeff.mul (hX0_tendsto.pow 2)
  have h_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), q / δ ^ 2 ≤ ((Φ0 1 - q) + q * t) * xStar 0 t ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (hlt ht).le
  have hle : q / δ ^ 2 ≤ 0 := ge_of_tendsto h_lim h_ev
  have hpos : 0 < q / δ ^ 2 := div_pos hBurgers.hq (sq_pos_of_pos hBurgers.hδ)
  linarith

/-- Upper-half-plane specialization of `theorem_3_1_basepoint_zero_impossible_on`: impossibility
of `t → 0⁺` decay `x*(0, t) → 0` for any positive-slope `C^2` Burgers moving-boundary solution
`(x*, S)` on `{p : ℝ × ℝ | 0 < p.2}`. -/
theorem theorem_3_1_basepoint_zero_impossible {δ q : ℝ} {L Tm C : ℝ → ℝ}
    {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    (hBurgers : IsBurgersMovingBoundarySolution δ q L Tm C xStar S)
    (hx_reg : ContDiffOn ℝ 2 (Function.uncurry xStar) {p : ℝ × ℝ | 0 < p.2})
    (hx_y_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y)
    (hX0_tendsto : Tendsto (fun t ↦ xStar 0 t) (𝓝[>] 0) (𝓝 0)) : False :=
  theorem_3_1_basepoint_zero_impossible_on hBurgers (isOpen_lt continuous_const continuous_snd)
    (fun _ ht _ _ ↦ ht) hx_reg hx_y_pos hX0_tendsto

/-- No `C^2` Burgers moving-boundary solution `(x*, S)` with `x*_y > 0` on an open neighborhood
`U` of `{(y, t) | 0 < t ∧ 0 ≤ y ≤ S(t)}` can map to a basepoint-`0` evolution solution
`IsEvolutionSourceSolution` under the reciprocal transformation, since `\eqref{c5}` forces
`x*(0, t) → 0` as `t → 0⁺`, contradicting `theorem_3_1_basepoint_zero_impossible_on`. -/
theorem not_isEvolutionSourceSolution_of_burgers_on {δ q : ℝ} {L Tm C : ℝ → ℝ}
    {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hBurgers : IsBurgersMovingBoundarySolution δ q L Tm C xStar S)
    (hU_open : IsOpen U)
    (hU_sub : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), (y, t) ∈ U)
    (hx_reg : ContDiffOn ℝ 2 (Function.uncurry xStar) U)
    (hx_y_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y) :
    ¬ IsEvolutionSourceSolution δ q L Tm C (burgersToEvolutionPsi xStar S)
      (burgersLeftBoundary xStar) (burgersRightBoundary xStar S) := by
  intro hSol
  let Ψ := burgersToEvolutionPsi xStar S
  let X0 := burgersLeftBoundary xStar
  let f : ℝ → ℝ := fun τ ↦
    deriv (fun z ↦ Ψ z τ) (X0 τ) / Ψ (X0 τ) τ ^ 3 + 2 * δ * (X0 τ / Ψ (X0 τ) τ)
  have hX0_tendsto : Tendsto (fun t ↦ xStar 0 t) (𝓝[>] 0) (𝓝 0) := by
    by_cases h_int : ∃ t0 : ℝ, 0 < t0 ∧ IntervalIntegrable f volume 0 t0
    · obtain ⟨t0, ht0, hf_int⟩ := h_int
      have hcont : ContinuousOn (fun t ↦ -∫ τ in (0 : ℝ)..t, f τ) (uIcc 0 t0) :=
        (intervalIntegral.continuousOn_primitive_interval' hf_int left_mem_uIcc).neg
      have hlim_int : Tendsto (fun t ↦ -∫ τ in (0 : ℝ)..t, f τ) (𝓝[>] 0) (𝓝 0) := by
        have htend := (hcont 0 left_mem_uIcc).tendsto.mono_left (nhdsWithin_le_iff.mpr
          (mem_of_superset (Ioo_mem_nhdsGT ht0)
            (by rw [uIcc_of_le ht0.le]; exact Ioo_subset_Icc_self)))
        simpa only [intervalIntegral.integral_same, neg_zero] using htend
      refine hlim_int.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [← burgersLeftBoundary_of_pos (xStar := xStar) ht]
      exact (hSol.hX0_int t ht).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hnot : ¬ IntervalIntegrable f volume 0 t := fun h ↦ h_int ⟨t, ht, h⟩
      have hX0_eq : xStar 0 t = -∫ τ in (0 : ℝ)..t, f τ := by
        rw [← burgersLeftBoundary_of_pos (xStar := xStar) ht]
        exact hSol.hX0_int t ht
      rw [hX0_eq, intervalIntegral.integral_undef hnot, neg_zero]
  exact theorem_3_1_basepoint_zero_impossible_on hBurgers hU_open hU_sub hx_reg hx_y_pos
    hX0_tendsto

/-- Upper-half-plane specialization of `not_isEvolutionSourceSolution_of_burgers_on`: no `C^2`
Burgers moving-boundary solution `(x*, S)` on `{p : ℝ × ℝ | 0 < p.2}` with `x*_y > 0` can map to
a basepoint-`0` evolution solution `IsEvolutionSourceSolution` under the reciprocal
transformation. -/
theorem not_isEvolutionSourceSolution_of_burgers {δ q : ℝ} {L Tm C : ℝ → ℝ}
    {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    (hBurgers : IsBurgersMovingBoundarySolution δ q L Tm C xStar S)
    (hx_reg : ContDiffOn ℝ 2 (Function.uncurry xStar) {p : ℝ × ℝ | 0 < p.2})
    (hx_y_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y) :
    ¬ IsEvolutionSourceSolution δ q L Tm C (burgersToEvolutionPsi xStar S)
      (burgersLeftBoundary xStar) (burgersRightBoundary xStar S) :=
  not_isEvolutionSourceSolution_of_burgers_on hBurgers (isOpen_lt continuous_const continuous_snd)
    (fun _ ht _ _ ↦ ht) hx_reg hx_y_pos

/-- Continuity on `(0, ∞)` and interval integrability on `[t0, t]` (`t0 > 0`, `t > 0`) of the
auxiliary integrand `evolutionSourceAux` (`\eqref{ache}`) associated with any positive-slope
`C^3` Burgers moving-boundary solution `(x*, S)` when `L` and `Tm` are continuous on `(0, ∞)` and
`L` is nonvanishing on `(0, ∞)`. -/
theorem intervalIntegrable_evolutionSourceAux_of_continuousOn {δ q : ℝ} {L Tm C : ℝ → ℝ}
    {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hBurgers : IsBurgersMovingBoundarySolution δ q L Tm C xStar S)
    (hU_open : IsOpen U)
    (hU_sub : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), (y, t) ∈ U)
    (hx_reg : ContDiffOn ℝ 3 (Function.uncurry xStar) U)
    (hx_y_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y)
    (hL_cont : ContinuousOn L (Ioi (0 : ℝ)))
    (hL_ne : ∀ t, 0 < t → L t ≠ 0)
    (hTm_cont : ContinuousOn Tm (Ioi (0 : ℝ))) :
    ContinuousOn (evolutionSourceAux δ L Tm C (burgersToEvolutionPsi xStar S)
        (burgersLeftBoundary xStar) (burgersRightBoundary xStar S)) (Ioi (0 : ℝ)) ∧
      ∀ {t0 t : ℝ}, 0 < t0 → 0 < t →
        IntervalIntegrable (evolutionSourceAux δ L Tm C (burgersToEvolutionPsi xStar S)
          (burgersLeftBoundary xStar) (burgersRightBoundary xStar S)) volume t0 t := by
  let Ψ := burgersToEvolutionPsi xStar S
  let X0 := burgersLeftBoundary xStar
  let X1 := burgersRightBoundary xStar S
  let H := evolutionSourceAux δ L Tm C Ψ X0 X1
  have hC_cont : ContinuousOn C (Ioi (0 : ℝ)) :=
    fun t (ht : 0 < t) ↦ (hBurgers.hC_diff t ht).continuousAt.continuousWithinAt
  have hS_cont : ContinuousOn S (Ioi (0 : ℝ)) :=
    fun t (ht : 0 < t) ↦ (hBurgers.hS_diff t ht).continuousAt.continuousWithinAt
  have hx_at : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), ContDiffAt ℝ 3 (Function.uncurry xStar) (y, t) :=
    fun t ht y hy ↦ (hx_reg (y, t) (hU_sub t ht y hy)).contDiffAt
      (hU_open.mem_nhds (hU_sub t ht y hy))
  have hX0_cont : ContinuousOn X0 (Ioi (0 : ℝ)) := by
    intro t (ht : 0 < t)
    have h0_mem : (0 : ℝ) ∈ Icc 0 (S t) := left_mem_Icc.mpr (hBurgers.hS_pos t ht).le
    have hcd1 := (hx_at t ht 0 h0_mem).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    have hca : ContinuousAt (fun τ ↦ xStar 0 τ) t :=
      (hcd1.comp t (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
    have hev : (fun τ ↦ xStar 0 τ) =ᶠ[𝓝 t] X0 := by
      filter_upwards [Ioi_mem_nhds ht] with τ hτ
      exact (burgersLeftBoundary_of_pos (xStar := xStar) hτ).symm
    exact (hca.congr hev).continuousWithinAt
  have hψ0_inv_cont : ContinuousOn (fun τ ↦ 1 / Ψ (X0 τ) τ) (Ioi (0 : ℝ)) := by
    have hxy0_cont : ContinuousOn (fun τ ↦ deriv (fun z ↦ xStar z τ) 0) (Ioi (0 : ℝ)) := by
      intro t (ht : 0 < t)
      have h0_mem : (0 : ℝ) ∈ Icc 0 (S t) := left_mem_Icc.mpr (hBurgers.hS_pos t ht).le
      have hxy := contDiffAt_partial_space (n := 0)
        ((hx_at t ht 0 h0_mem).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3))
      exact (hxy.comp t (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt
    refine hxy0_cont.congr fun τ (hτ : 0 < τ) ↦ ?_
    dsimp only [Ψ, X0]
    rw [burgersToEvolutionPsi_left_eq hτ (hBurgers.hS_pos τ hτ).le (hx_y_pos τ hτ),
      one_div_one_div]
  have hψ1_inv_cont : ContinuousOn (fun τ ↦ 1 / Ψ (X1 τ) τ) (Ioi (0 : ℝ)) := by
    have hxyS_cont : ContinuousOn (fun τ ↦ deriv (fun z ↦ xStar z τ) (S τ)) (Ioi (0 : ℝ)) := by
      intro t (ht : 0 < t)
      have hS_mem : S t ∈ Icc 0 (S t) := right_mem_Icc.mpr (hBurgers.hS_pos t ht).le
      have hxy := contDiffAt_partial_space (n := 0)
        ((hx_at t ht (S t) hS_mem).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3))
      have hS_at : ContinuousAt S t := (hBurgers.hS_diff t ht).continuousAt
      exact (ContinuousAt.comp (f := fun τ ↦ (S τ, τ)) (x := t)
        hxy.continuousAt (hS_at.prodMk continuousAt_id)).continuousWithinAt
    refine hxyS_cont.congr fun τ (hτ : 0 < τ) ↦ ?_
    dsimp only [Ψ, X1]
    rw [burgersToEvolutionPsi_right_eq hτ (hBurgers.hS_pos τ hτ).le (hx_y_pos τ hτ),
      one_div_one_div]
  have hH_cont : ContinuousOn H (Ioi (0 : ℝ)) := by
    have hC_ne : ∀ τ ∈ Ioi (0 : ℝ), C τ ≠ 0 := fun τ (hτ : 0 < τ) ↦ (hBurgers.hC_pos τ hτ).ne'
    have hLC2_ne : ∀ τ ∈ Ioi (0 : ℝ), L τ * C τ ^ 2 ≠ 0 :=
      fun τ hτ ↦ mul_ne_zero (hL_ne τ hτ) (pow_ne_zero 2 (hC_ne τ hτ))
    have hC2_ne : ∀ τ ∈ Ioi (0 : ℝ), C τ ^ 2 ≠ 0 :=
      fun τ hτ ↦ pow_ne_zero 2 (hC_ne τ hτ)
    have ht1 : ContinuousOn (fun τ ↦ -(Tm τ ^ 3 / (L τ * C τ ^ 2))) (Ioi (0 : ℝ)) :=
      ((hTm_cont.pow 3).div (hL_cont.mul (hC_cont.pow 2)) hLC2_ne).neg
    have ht2 : ContinuousOn (fun τ ↦ δ * (Tm τ / L τ) * (1 / Ψ (X1 τ) τ)) (Ioi (0 : ℝ)) :=
      (continuousOn_const.mul (hTm_cont.div hL_cont hL_ne)).mul hψ1_inv_cont
    have ht3 : ContinuousOn (fun τ ↦ δ * (1 / Ψ (X1 τ) τ)) (Ioi (0 : ℝ)) :=
      continuousOn_const.mul hψ1_inv_cont
    have ht4 : ContinuousOn (fun τ ↦ Tm τ ^ 2 / C τ ^ 2) (Ioi (0 : ℝ)) :=
      (hTm_cont.pow 2).div (hC_cont.pow 2) hC2_ne
    have ht5 : ContinuousOn (fun τ ↦ δ * (1 / Ψ (X0 τ) τ)) (Ioi (0 : ℝ)) :=
      continuousOn_const.mul hψ0_inv_cont
    have ht6 : ContinuousOn (fun τ ↦ δ ^ 2 * X0 τ ^ 2) (Ioi (0 : ℝ)) :=
      continuousOn_const.mul (hX0_cont.pow 2)
    refine (((((ht1.add ht2).sub ht3).add ht4).add ht5).sub ht6).congr fun τ _ ↦ ?_
    dsimp only [H]
    simp only [evolutionSourceAux_def, Pi.add_apply, Pi.sub_apply, div_eq_mul_inv]
    ring
  refine ⟨hH_cont, fun {t0 t} ht0 ht ↦ ?_⟩
  have huIcc_sub : uIcc t0 t ⊆ Ioi (0 : ℝ) := fun τ hτ ↦
    lt_of_lt_of_le (lt_min ht0 ht) hτ.1
  exact (hH_cont.mono huIcc_sub).intervalIntegrable

/-- Even if the basepoint-`0` integral law `\eqref{c5}` (`main.tex:195`) is interpreted as an
improper Riemann integral `Tendsto (fun ε ↦ ∫ τ in ε..t, ...) (𝓝[>] 0) (𝓝 (-X0 t))` (rather than
a Bochner integral on `[0, t]`), NO `C^3` Burgers moving-boundary solution `(x*, S)` with
`x*_y > 0` on an open neighborhood `U` of `{(y, t) | 0 < t ∧ 0 ≤ y ≤ S(t)}` can satisfy it:
the improper integral evaluates to `X0(t) - lim_{ε → 0⁺} X0(ε)`, forcing `lim_{ε → 0⁺} X0(ε) = 0`
and contradicting `theorem_3_1_basepoint_zero_impossible_on`. -/
theorem theorem_3_1_improper_basepoint_zero_impossible_on {δ q : ℝ} {L Tm C : ℝ → ℝ}
    {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hBurgers : IsBurgersMovingBoundarySolution δ q L Tm C xStar S)
    (hU_open : IsOpen U)
    (hU_sub : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), (y, t) ∈ U)
    (hx_reg : ContDiffOn ℝ 3 (Function.uncurry xStar) U)
    (hx_y_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y)
    (hX0_improper : ∀ t, 0 < t →
      let Ψ := burgersToEvolutionPsi xStar S
      let X0 := burgersLeftBoundary xStar
      Tendsto (fun ε ↦
        ∫ τ in ε..t, (deriv (fun z ↦ Ψ z τ) (X0 τ) / Ψ (X0 τ) τ ^ 3 + 2 * δ * (X0 τ / Ψ (X0 τ) τ)))
        (𝓝[>] 0) (𝓝 (-X0 t))) : False := by
  let Ψ := burgersToEvolutionPsi xStar S
  let X0 := burgersLeftBoundary xStar
  let g_e : ℝ → ℝ := fun τ ↦
    deriv (fun z ↦ Ψ z τ) (X0 τ) / Ψ (X0 τ) τ ^ 3 + 2 * δ * (X0 τ / Ψ (X0 τ) τ)
  let g_b : ℝ → ℝ := fun τ ↦
    deriv (fun z ↦ deriv (fun w ↦ xStar w τ) z) 0 -
      2 * δ * xStar 0 τ * deriv (fun z ↦ xStar z τ) 0
  have hx_at : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), ContDiffAt ℝ 3 (Function.uncurry xStar) (y, t) :=
    fun t ht y hy ↦ (hx_reg (y, t) (hU_sub t ht y hy)).contDiffAt
      (hU_open.mem_nhds (hU_sub t ht y hy))
  have hx_at1 : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), ContDiffAt ℝ 1 (Function.uncurry xStar) (y, t) :=
    fun t ht y hy ↦ (hx_at t ht y hy).of_le (by norm_num)
  have hev_X0 : ∀ {t : ℝ}, 0 < t → X0 =ᶠ[𝓝 t] fun τ ↦ xStar 0 τ :=
    fun ht ↦ by filter_upwards [Ioi_mem_nhds ht] with τ hτ; exact burgersLeftBoundary_of_pos hτ
  have hX0_hd : ∀ {t : ℝ}, 0 < t → HasDerivAt X0 (g_b t) t := fun {t} ht ↦ by
    have hSpos := hBurgers.hS_pos t ht
    have hd := hasDerivAt_time_of_at (hx_at1 t ht 0 (left_mem_Icc.mpr hSpos.le))
    rw [burgers_pde_on_Icc_of_at ht hSpos
      (fun u hu ↦ (hx_at t ht u hu).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
      hBurgers.hburgers (left_mem_Icc.mpr hSpos.le)] at hd
    exact hd.congr_of_eventuallyEq (hev_X0 ht)
  have h_eq_sub : ∀ {ε : ℝ}, 0 < ε →
      ∫ τ in ε..1, g_e τ = X0 ε - X0 1 := fun {ε} hε ↦ by
    have huIcc_pos : ∀ τ ∈ uIcc ε 1, 0 < τ := fun τ hτ ↦
      lt_of_lt_of_le (lt_min hε zero_lt_one) hτ.1
    have hcongr : ∀ τ ∈ uIcc ε 1, g_e τ = -g_b τ := fun τ hτ ↦ by
      have hτpos := huIcc_pos τ hτ
      have hSτ := hBurgers.hS_pos τ hτpos
      have hxL_mem : X0 τ ∈ Icc (xStar 0 τ) (xStar (S τ) τ) := by
        dsimp only [X0]
        rw [burgersLeftBoundary_of_pos (xStar := xStar) hτpos]
        exact left_mem_Icc.mpr ((burgers_xStar_mono_of_at (hx_at1 τ hτpos) (hx_y_pos τ hτpos))
          (left_mem_Icc.mpr hSτ.le) (right_mem_Icc.mpr hSτ.le) hSτ).le
      have hdΨ0 := (hasDerivAt_burgersToEvolutionPsi_space_of_at hSτ.le
        (hx_at τ hτpos) (hx_y_pos τ hτpos) hxL_mem).deriv
      have hinv_0 : spatialInvOn xStar (fun _ ↦ 0) S (X0 τ) τ = 0 := by
        dsimp only [X0]
        rw [burgersLeftBoundary_of_pos (xStar := xStar) hτpos]
        exact spatialInvOn_left_inv (hx_y_pos τ hτpos) (left_mem_Icc.mpr hSτ.le)
      rw [hinv_0] at hdΨ0
      dsimp only [g_e, g_b, Ψ, X0]
      rw [hdΨ0, burgersToEvolutionPsi_left_eq hτpos hSτ.le (hx_y_pos τ hτpos),
        burgersLeftBoundary_of_pos (xStar := xStar) hτpos]
      field_simp [(hx_y_pos τ hτpos 0 (left_mem_Icc.mpr hSτ.le)).ne']; ring
    have hgb_cont : ContinuousOn g_b (uIcc ε 1) := by
      intro τ hτ
      have hτpos := huIcc_pos τ hτ
      have h03 := hx_at τ hτpos 0 (left_mem_Icc.mpr (hBurgers.hS_pos τ hτpos).le)
      have h01 := hx_at1 τ hτpos 0 (left_mem_Icc.mpr (hBurgers.hS_pos τ hτpos).le)
      have hxy2 := contDiffAt_partial_space (n := 2) h03
      have hxyy1 := contDiffAt_partial_space (n := 1) hxy2
      have hc0 : ContinuousAt (fun r ↦ xStar 0 r) τ :=
        (h01.comp τ (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
      have hc1 : ContinuousAt (fun r ↦ deriv (fun z ↦ xStar z r) 0) τ :=
        ((hxy2.of_le one_le_two).comp τ (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
      have hc2 : ContinuousAt (fun r ↦ deriv (fun z ↦ deriv (fun w ↦ xStar w r) z) 0) τ :=
        (hxyy1.comp τ (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
      exact (hc2.sub ((continuousAt_const.mul hc0).mul hc1)).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hX0_hd (huIcc_pos τ hτ)) hgb_cont.intervalIntegrable
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg, hftc]; ring
  have hlim_sub : Tendsto (fun ε ↦ X0 ε - X0 1) (𝓝[>] 0) (𝓝 (-X0 1)) := by
    refine (hX0_improper 1 zero_lt_one).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact h_eq_sub hε
  have hX0_tendsto : Tendsto (fun t ↦ xStar 0 t) (𝓝[>] 0) (𝓝 0) := by
    have hlim_X0 : Tendsto X0 (𝓝[>] 0) (𝓝 0) := by
      have h := hlim_sub.add (tendsto_const_nhds (x := X0 1))
      simpa only [sub_add_cancel, neg_add_cancel] using h
    refine hlim_X0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact burgersLeftBoundary_of_pos (xStar := xStar) ht
  exact theorem_3_1_basepoint_zero_impossible_on hBurgers hU_open hU_sub
    (hx_reg.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) hx_y_pos hX0_tendsto

/-- Upper-half-plane specialization of `theorem_3_1_improper_basepoint_zero_impossible_on`:
no `C^3` Burgers moving-boundary solution `(x*, S)` on `{p : ℝ × ℝ | 0 < p.2}` with `x*_y > 0`
can satisfy the improper-Riemann-integral basepoint-`0` formulation of `\eqref{c5}`. -/
theorem theorem_3_1_improper_basepoint_zero_impossible {δ q : ℝ} {L Tm C : ℝ → ℝ}
    {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    (hBurgers : IsBurgersMovingBoundarySolution δ q L Tm C xStar S)
    (hx_reg : ContDiffOn ℝ 3 (Function.uncurry xStar) {p : ℝ × ℝ | 0 < p.2})
    (hx_y_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y)
    (hX0_improper : ∀ t, 0 < t →
      let Ψ := burgersToEvolutionPsi xStar S
      let X0 := burgersLeftBoundary xStar
      Tendsto (fun ε ↦
        ∫ τ in ε..t, (deriv (fun z ↦ Ψ z τ) (X0 τ) / Ψ (X0 τ) τ ^ 3 + 2 * δ * (X0 τ / Ψ (X0 τ) τ)))
        (𝓝[>] 0) (𝓝 (-X0 t))) : False :=
  theorem_3_1_improper_basepoint_zero_impossible_on hBurgers
    (isOpen_lt continuous_const continuous_snd) (fun _ ht _ _ ↦ ht) hx_reg hx_y_pos hX0_improper

end Papers.arxiv_2207_08907
