module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott W McCue, Bronwyn H Bradshaw-Hajek,
   Matthew J Simpson, "Exact time-dependent solutions of a Fisher-KPP-like equation obtained
   with nonclassical symmetry analysis", arXiv:2202.08915 (v1),
   https://arxiv.org/abs/2202.08915. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08915.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Small-`u`, Large-`β`, Small-`β`, and Late-Time Asymptotics (`arxiv-2202.08915`)

Formalizes the asymptotic limits from Sections 2.2 and 2.3 of `McCue__arXiv2020.tex`:

* Small-`u` linearization (`sec:oneparameter`): `D(u) → 1` and `R(u) / u → 1` as `u → 0`.
* Large-`β` asymptotics (`sec:limits`):
  * Exact algebraic identity `D(u) - (1 - u / β) = u^2 / (β (u + β))` and first/second-order
    limits `D(u) → 1`, `β (D(u) - 1) → -u`, `β^2 (D(u) - (1 - u / β)) → u^2` as `β → ∞`.
  * Reaction limits `R(u) → u (1 - u)`, `β (R(u) - u (1 - u)) → -u^2 (1 - u) / 2`, and
    `O(1 / β^2)` remainder bound as `β → ∞`, together with a refutation of the `+` sign printed
    in the source paper.
  * Uniform asymptotic approximation `u(x, t) ~ u₀ exp(-β t) cos(√(1 + β) x)` on `t ≥ 0` and
    `0 ≤ x < L(β)` as `β → ∞`, and the corresponding rescaled limit in `θ = √(1 + β) x`.
* Small-`β` and late-time asymptotics (`sec:limits`):
  * Domain length limits `L(β) → π / 2⁻` as `β → 0⁺` and `L(β) → 0` as `β → ∞`, plus
    `D(u) → 0` as `β → 0⁺` for fixed `u > 0`.
  * Late-time asymptotic `u(x, t) ~ β ln(1 + u₀ / β) exp(-β t) cos(√(1 + β) x)`, proved
    uniformly in the regime `β t ≥ K` (covering `β ≪ 1` with `t ≫ 1 / β`) and specialized to
    fixed `β > 0`.

## Main declarations

* `Papers.arxiv_2202_08915.tendsto_nonlinDiffusivity_zero`
* `Papers.arxiv_2202_08915.tendsto_nonlinReaction_div_zero`
* `Papers.arxiv_2202_08915.nonlinDiffusivity_sub_linear_eq`
* `Papers.arxiv_2202_08915.tendsto_nonlinDiffusivity_atTop`
* `Papers.arxiv_2202_08915.tendsto_nonlinDiffusivity_sub_one_atTop`
* `Papers.arxiv_2202_08915.tendsto_nonlinDiffusivity_second_order_atTop`
* `Papers.arxiv_2202_08915.tendsto_nonlinReaction_atTop`
* `Papers.arxiv_2202_08915.tendsto_nonlinReaction_second_order_atTop`
* `Papers.arxiv_2202_08915.exists_abs_nonlinReaction_sub_second_order_le`
* `Papers.arxiv_2202_08915.not_tendsto_nonlinReaction_second_order_plus_atTop`
* `Papers.arxiv_2202_08915.exactSolution_asymptotic_atTop`
* `Papers.arxiv_2202_08915.tendsto_exactSolution_div_rescaled_atTop`
* `Papers.arxiv_2202_08915.tendsto_exactDomainLength_nhdsGT_zero`
* `Papers.arxiv_2202_08915.tendsto_exactDomainLength_atTop`
* `Papers.arxiv_2202_08915.exactSolution_lateTime_uniform`
* `Papers.arxiv_2202_08915.exactSolution_lateTime_fixed`

## Source correspondence

* `McCue__arXiv2020.tex` (`arXiv:2202.08915v1`):
  Section 2.2 (, line 143) and Section 2.3 (,
  lines 157–170), plus the late-time decay form `\eqref{eq:latetime}` (line 204).

## Formalization Notes

* In Section 2.3 (, line 162 of `arXiv:2202.08915v1`), the large-`β`
  expansion of `R(u)` is printed as `R(u) ~ u(1 - u) + u^2(1 - u)/(2β)`. Because
  `ln(1 + u/β) = u/β - u^2/(2β^2) + O(1/β^3)`, the second-order term has the opposite sign:
  `R(u) = u(1 - u) - u^2(1 - u)/(2β) + O(1/β^2)` (`tendsto_nonlinReaction_second_order_atTop`,
  `exists_abs_nonlinReaction_sub_second_order_le`). Counterexamples to the printed `+` sign are
  given in `nonlinReaction_lt_logistic` and `not_tendsto_nonlinReaction_second_order_plus_atTop`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_08915

open Filter Set
open scoped Topology Real

/-! ### Private analytic helpers -/

private theorem abs_log_one_add_sub_quadratic_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ 2 / 3 * |x| ^ 3 := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  let g : ℝ → ℝ := fun t ↦ 2 / 3 * t ^ 3 - f t
  have hf_cont : ContinuousOn f (Ici (-1 / 2 : ℝ)) := by
    refine ContinuousOn.sub ?_ (continuousOn_id.sub (continuousOn_id.pow 2 |>.div_const 2))
    refine ContinuousOn.log (continuousOn_const.add continuousOn_id) fun t ht ↦ ?_
    have : -1 / 2 ≤ t := mem_Ici.mp ht
    linarith
  have hg_cont : ContinuousOn g (Ici (-1 / 2 : ℝ)) :=
    (continuousOn_const.mul (continuousOn_id.pow 3)).sub hf_cont
  have hf_deriv : ∀ t ∈ interior (Ici (-1 / 2 : ℝ)),
      HasDerivAt f (t ^ 2 / (1 + t)) t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht1 : 1 + t ≠ 0 := by linarith [mem_Ioi.mp ht]
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      simpa using h1.log ht1
    have hpoly : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      exact (hasDerivAt_id t).sub hsq
    refine (hlog.sub hpoly).congr_deriv ?_
    field_simp [ht1]
    ring
  have hf_mono : MonotoneOn f (Ici (-1 / 2 : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ t ^ 2 / (1 + t))
      (convex_Ici (-1 / 2)) hf_cont ?_ ?_
    · intro t ht
      exact (hf_deriv t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hpos : 0 < 1 + t := by linarith [mem_Ioi.mp ht]
      exact div_nonneg (sq_nonneg t) hpos.le
  have hg_mono : MonotoneOn g (Ici (-1 / 2 : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ 2 * t ^ 2 - t ^ 2 / (1 + t))
      (convex_Ici (-1 / 2)) hg_cont ?_ ?_
    · intro t ht
      have h3 : HasDerivAt (fun s : ℝ ↦ 2 / 3 * s ^ 3) (2 * t ^ 2) t := by
        simpa using ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)).congr_deriv (by ring)
      exact (h3.sub (hf_deriv t ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hpos1 : 0 < 1 + t := by linarith [mem_Ioi.mp ht]
      have hpos2 : 0 < 1 + 2 * t := by linarith [mem_Ioi.mp ht]
      have hid : 2 * t ^ 2 - t ^ 2 / (1 + t) = t ^ 2 * (1 + 2 * t) / (1 + t) := by
        field_simp [hpos1.ne']
        ring
      rw [hid]
      positivity
  have hx_mem : x ∈ Ici (-1 / 2 : ℝ) := by
    rw [mem_Ici]
    linarith [(abs_le.mp hx).1]
  have h0_mem : (0 : ℝ) ∈ Ici (-1 / 2 : ℝ) := by
    rw [mem_Ici]
    norm_num
  have hf0 : f 0 = 0 := by simp [f]
  have hg0 : g 0 = 0 := by simp [g, hf0]
  rcases le_total 0 x with hx0 | hx0
  · have h1 : 0 ≤ f x := hf0 ▸ hf_mono h0_mem hx_mem hx0
    have h2 : 0 ≤ g x := hg0 ▸ hg_mono h0_mem hx_mem hx0
    have hfx_le : f x ≤ 2 / 3 * x ^ 3 := by dsimp [g] at h2; linarith
    dsimp [f] at h1 hfx_le
    rw [abs_of_nonneg h1, abs_of_nonneg hx0]
    exact hfx_le
  · have h1 : f x ≤ 0 := hf0 ▸ hf_mono hx_mem h0_mem hx0
    have h2 : g x ≤ 0 := hg0 ▸ hg_mono hx_mem h0_mem hx0
    have hle_fx : 2 / 3 * x ^ 3 ≤ f x := by dsimp [g] at h2; linarith
    dsimp [f] at h1 hle_fx
    rw [abs_of_nonpos h1, abs_of_nonpos hx0]
    nlinarith

private theorem abs_log_one_add_sub_self_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ x ^ 2 := by
  have hquad := abs_log_one_add_sub_quadratic_le hx
  have hid : Real.log (1 + x) - x =
      (Real.log (1 + x) - (x - x ^ 2 / 2)) - x ^ 2 / 2 := by ring
  rw [hid]
  have htri : |(Real.log (1 + x) - (x - x ^ 2 / 2)) - x ^ 2 / 2| ≤
      |Real.log (1 + x) - (x - x ^ 2 / 2)| + |x ^ 2 / 2| := abs_sub _ _
  have hsq : |x ^ 2 / 2| = x ^ 2 / 2 := abs_of_nonneg (by positivity)
  have hcube : |x| ^ 3 ≤ 1 / 2 * x ^ 2 := by
    have h1 : |x| ^ 3 = |x| * x ^ 2 := by
      rw [pow_succ', sq_abs]
    rw [h1]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg x)
  have hcube2 : 2 / 3 * |x| ^ 3 ≤ 1 / 3 * x ^ 2 := by linarith
  linarith [sq_nonneg x]

private theorem abs_nonlinReaction_sub_second_order_le {β u : ℝ}
    (hβ : 2 * |u| + 1 ≤ β) :
    |nonlinReaction β u - (u * (1 - u) - u ^ 2 * (1 - u) / (2 * β))| ≤
      2 / 3 * |1 - u| * |u| ^ 3 / β ^ 2 := by
  have hβ_pos : 0 < β := by linarith [abs_nonneg u]
  have hx : |u / β| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hβ_pos, div_le_iff₀ hβ_pos]
    linarith [abs_nonneg u]
  have hquad := abs_log_one_add_sub_quadratic_le hx
  have hid : nonlinReaction β u - (u * (1 - u) - u ^ 2 * (1 - u) / (2 * β)) =
      β * (1 - u) * (Real.log (1 + u / β) - (u / β - (u / β) ^ 2 / 2)) := by
    rw [nonlinReaction_apply]
    field_simp [hβ_pos.ne']
  rw [hid, abs_mul, abs_mul, abs_of_pos hβ_pos]
  calc β * |1 - u| * |Real.log (1 + u / β) - (u / β - (u / β) ^ 2 / 2)|
      ≤ β * |1 - u| * (2 / 3 * |u / β| ^ 3) :=
        mul_le_mul_of_nonneg_left hquad (by positivity)
    _ = 2 / 3 * |1 - u| * |u| ^ 3 / β ^ 2 := by
        rw [abs_div, abs_of_pos hβ_pos]
        field_simp [hβ_pos.ne']

private theorem abs_exp_sub_one_div_sub_one_le {A : ℝ} (hA0 : A ≠ 0) (hA1 : |A| ≤ 1) :
    |(Real.exp A - 1) / A - 1| ≤ |A| := by
  have hid : (Real.exp A - 1) / A - 1 = (Real.exp A - 1 - A) / A := by
    field_simp [hA0]
  rw [hid, abs_div]
  have hbound : |Real.exp A - 1 - A| ≤ A ^ 2 := Real.abs_exp_sub_one_sub_id_le hA1
  have hAabs : 0 < |A| := abs_pos.mpr hA0
  calc |Real.exp A - 1 - A| / |A|
      ≤ A ^ 2 / |A| := div_le_div_of_nonneg_right hbound hAabs.le
    _ = |A| ^ 2 / |A| := by rw [sq_abs]
    _ = |A| := by field_simp [hAabs.ne']

private theorem cos_sqrt_one_add_pos_le_one {β x : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ico (0 : ℝ) (exactDomainLength β)) :
    0 < Real.cos (Real.sqrt (1 + β) * x) ∧ Real.cos (Real.sqrt (1 + β) * x) ≤ 1 := by
  have hs_pos : 0 < Real.sqrt (1 + β) := Real.sqrt_pos.mpr (by linarith)
  have hL : exactDomainLength β = Real.pi / (2 * Real.sqrt (1 + β)) :=
    exactDomainLength_apply β
  have hx0 : 0 ≤ Real.sqrt (1 + β) * x := mul_nonneg hs_pos.le hx.1
  have hx1 : Real.sqrt (1 + β) * x < Real.pi / 2 := by
    have hlt : x < Real.pi / (2 * Real.sqrt (1 + β)) := hL ▸ hx.2
    calc Real.sqrt (1 + β) * x
        < Real.sqrt (1 + β) * (Real.pi / (2 * Real.sqrt (1 + β))) :=
          mul_lt_mul_of_pos_left hlt hs_pos
      _ = Real.pi / 2 := by field_simp [hs_pos.ne']
  have hmem : Real.sqrt (1 + β) * x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hx1⟩
  exact ⟨Real.cos_pos_of_mem_Ioo hmem, Real.cos_le_one _⟩

/-! ### Small-`u` linearization (`sec:oneparameter`) -/

/-- As `u → 0` for `β > 0`, the nonlinear diffusivity satisfies `D(u) → 1`. -/
theorem tendsto_nonlinDiffusivity_zero {β : ℝ} (hβ : 0 < β) :
    Tendsto (nonlinDiffusivity β) (𝓝 0) (𝓝 1) := by
  rw [nonlinDiffusivity_def]
  have hne : (0 : ℝ) + β ≠ 0 := by linarith
  have hcont : ContinuousAt (fun u : ℝ ↦ β / (u + β)) 0 :=
    continuousAt_const.div (continuousAt_id.add continuousAt_const) hne
  simpa [hβ.ne'] using hcont.tendsto

/-- For `β > 0`, the derivative of `nonlinReaction β` at `u = 0` is `1`. -/
theorem hasDerivAt_nonlinReaction_zero {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (nonlinReaction β) 1 0 := by
  have hd := hasDerivAt_nonlinReaction hβ (by linarith : -β < (0 : ℝ))
  refine hd.congr_deriv ?_
  simp [hβ.ne']

/-- As `u → 0` for `β > 0`, the nonlinear reaction satisfies `R(u) / u → 1` (`R(u) ~ u`). -/
theorem tendsto_nonlinReaction_div_zero {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun u ↦ nonlinReaction β u / u) (𝓝[≠] 0) (𝓝 1) := by
  have hslope : Tendsto (slope (nonlinReaction β) 0) (𝓝[≠] 0) (𝓝 1) :=
    hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_nonlinReaction_zero hβ)
  refine hslope.congr fun u ↦ ?_
  simp [slope, div_eq_inv_mul]

/-! ### Large-`β` asymptotics of `D(u)` and `R(u)` (`sec:limits`) -/

/-- Exact algebraic remainder for the two-term large-`β` expansion of `nonlinDiffusivity`:
`D(u) - (1 - u / β) = u^2 / (β (u + β))`. -/
theorem nonlinDiffusivity_sub_linear_eq {β u : ℝ} (hβ : β ≠ 0) (hub : u + β ≠ 0) :
    nonlinDiffusivity β u - (1 - u / β) = u ^ 2 / (β * (u + β)) := by
  rw [nonlinDiffusivity_apply]
  field_simp [hβ, hub]
  ring

/-- For fixed `u`, `D(u) → 1` as `β → ∞`. -/
theorem tendsto_nonlinDiffusivity_atTop (u : ℝ) :
    Tendsto (fun β ↦ nonlinDiffusivity β u) atTop (𝓝 1) := by
  have hlim : Tendsto (fun β : ℝ ↦ 1 / (u / β + 1)) atTop (𝓝 (1 / (0 + 1))) :=
    tendsto_const_nhds.div
      ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds) (by norm_num)
  rw [zero_add, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (|u| + 1)] with β hβ
  have hβ0 : β ≠ 0 := by linarith [abs_nonneg u]
  have hub : u + β ≠ 0 := by linarith [neg_abs_le u, abs_nonneg u]
  rw [nonlinDiffusivity_apply]
  field_simp [hβ0, hub]

/-- First-order correction for `D(u)`: `β (D(u) - 1) → -u` as `β → ∞`. -/
theorem tendsto_nonlinDiffusivity_sub_one_atTop (u : ℝ) :
    Tendsto (fun β ↦ β * (nonlinDiffusivity β u - 1)) atTop (𝓝 (-u)) := by
  have hlim : Tendsto (fun β ↦ -u * nonlinDiffusivity β u) atTop (𝓝 (-u * 1)) :=
    tendsto_const_nhds.mul (tendsto_nonlinDiffusivity_atTop u)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (|u| + 1)] with β hβ
  have hub : u + β ≠ 0 := by linarith [neg_abs_le u, abs_nonneg u]
  rw [nonlinDiffusivity_apply]
  field_simp [hub]
  ring

/-- Second-order remainder limit for `D(u)`: `β^2 (D(u) - (1 - u / β)) → u^2` as `β → ∞`. -/
theorem tendsto_nonlinDiffusivity_second_order_atTop (u : ℝ) :
    Tendsto (fun β ↦ β ^ 2 * (nonlinDiffusivity β u - (1 - u / β))) atTop (𝓝 (u ^ 2)) := by
  have hlim : Tendsto (fun β ↦ u ^ 2 * nonlinDiffusivity β u) atTop (𝓝 (u ^ 2 * 1)) :=
    tendsto_const_nhds.mul (tendsto_nonlinDiffusivity_atTop u)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (|u| + 1)] with β hβ
  have hβ0 : β ≠ 0 := by linarith [abs_nonneg u]
  have hub : u + β ≠ 0 := by linarith [neg_abs_le u, abs_nonneg u]
  rw [nonlinDiffusivity_sub_linear_eq hβ0 hub, nonlinDiffusivity_apply]
  field_simp [hβ0, hub]

/-- Quantitative `O(1 / β^2)` bound for `D(u) - (1 - u / β)` as `β → ∞`. -/
theorem exists_abs_nonlinDiffusivity_sub_linear_le (u : ℝ) :
    ∃ C > 0, ∀ᶠ β in atTop, |nonlinDiffusivity β u - (1 - u / β)| ≤ C / β ^ 2 := by
  refine ⟨2 * u ^ 2 + 1, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (2 * |u| + 1)] with β hβ
  have hβ0 : 0 < β := by linarith [abs_nonneg u]
  have hub : β / 2 ≤ u + β := by linarith [neg_abs_le u]
  have hub_pos : 0 < u + β := by linarith
  rw [nonlinDiffusivity_sub_linear_eq hβ0.ne' hub_pos.ne', abs_of_nonneg (by positivity)]
  have h1 : β ^ 2 / 2 ≤ β * (u + β) := by
    calc β ^ 2 / 2 = β * (β / 2) := by ring
      _ ≤ β * (u + β) := mul_le_mul_of_nonneg_left hub hβ0.le
  calc u ^ 2 / (β * (u + β))
      ≤ u ^ 2 / (β ^ 2 / 2) := div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) h1
    _ = 2 * u ^ 2 / β ^ 2 := by ring
    _ ≤ (2 * u ^ 2 + 1) / β ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg β)

/-- Leading-order Fisher-KPP reaction limit: `R(u) → u (1 - u)` as `β → ∞`. -/
theorem tendsto_nonlinReaction_atTop (u : ℝ) :
    Tendsto (fun β ↦ nonlinReaction β u) atTop (𝓝 (u * (1 - u))) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun β : ℝ ↦ |1 - u| * u ^ 2 / β) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop (2 * |u| + 1)] with β hβ
  have hβ_pos : 0 < β := by linarith [abs_nonneg u]
  have hx : |u / β| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hβ_pos, div_le_iff₀ hβ_pos]
    linarith [abs_nonneg u]
  have hid : nonlinReaction β u - u * (1 - u) =
      β * (1 - u) * (Real.log (1 + u / β) - u / β) := by
    rw [nonlinReaction_apply]
    field_simp [hβ_pos.ne']
  rw [hid, abs_mul, abs_mul, abs_of_pos hβ_pos]
  calc β * |1 - u| * |Real.log (1 + u / β) - u / β|
      ≤ β * |1 - u| * (u / β) ^ 2 :=
        mul_le_mul_of_nonneg_left (abs_log_one_add_sub_self_le hx) (by positivity)
    _ = |1 - u| * u ^ 2 / β := by field_simp [hβ_pos.ne']

/-- Second-order large-`β` asymptotic for the reaction term (corrected sign):
`β (R(u) - u (1 - u)) → -u^2 (1 - u) / 2` as `β → ∞`. -/
theorem tendsto_nonlinReaction_second_order_atTop (u : ℝ) :
    Tendsto (fun β ↦ β * (nonlinReaction β u - u * (1 - u))) atTop
      (𝓝 (-(u ^ 2 * (1 - u) / 2))) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun β : ℝ ↦ 2 / 3 * |1 - u| * |u| ^ 3 / β) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop (2 * |u| + 1)] with β hβ
  have hβ_pos : 0 < β := by linarith [abs_nonneg u]
  have hid : β * (nonlinReaction β u - u * (1 - u)) - (-(u ^ 2 * (1 - u) / 2)) =
      β * (nonlinReaction β u - (u * (1 - u) - u ^ 2 * (1 - u) / (2 * β))) := by
    field_simp [hβ_pos.ne']
    ring
  rw [hid, abs_mul, abs_of_pos hβ_pos]
  calc β * |nonlinReaction β u - (u * (1 - u) - u ^ 2 * (1 - u) / (2 * β))|
      ≤ β * (2 / 3 * |1 - u| * |u| ^ 3 / β ^ 2) :=
        mul_le_mul_of_nonneg_left (abs_nonlinReaction_sub_second_order_le hβ) hβ_pos.le
    _ = 2 / 3 * |1 - u| * |u| ^ 3 / β := by field_simp [hβ_pos.ne']

/-- Quantitative `O(1 / β^2)` remainder bound for the corrected two-term large-`β` expansion
`R(u) = u (1 - u) - u^2 (1 - u) / (2 β) + O(1 / β^2)`. -/
theorem exists_abs_nonlinReaction_sub_second_order_le (u : ℝ) :
    ∃ C > 0, ∀ᶠ β in atTop,
      |nonlinReaction β u - (u * (1 - u) - u ^ 2 * (1 - u) / (2 * β))| ≤ C / β ^ 2 := by
  refine ⟨2 / 3 * |1 - u| * |u| ^ 3 + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * |u| + 1)] with β hβ
  have hle := abs_nonlinReaction_sub_second_order_le hβ
  exact hle.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg β))

/-- For all `β > 0` and `0 < u < 1`, `R(u) < u (1 - u)`, refuting the positive sign in
`R(u) ~ u (1 - u) + u^2 (1 - u) / (2 β)` from line 162 of the source paper. -/
theorem nonlinReaction_lt_logistic {β u : ℝ} (hβ : 0 < β) (hu0 : 0 < u) (hu1 : u < 1) :
    nonlinReaction β u < u * (1 - u) := by
  rw [nonlinReaction_apply]
  have hpos : 0 < 1 + u / β := by positivity
  have hne1 : 1 + u / β ≠ 1 := by linarith [div_pos hu0 hβ]
  have hlog : Real.log (1 + u / β) < u / β := by linarith [Real.log_lt_sub_one_of_pos hpos hne1]
  have h1u : 0 < 1 - u := by linarith
  calc β * (1 - u) * Real.log (1 + u / β)
      < β * (1 - u) * (u / β) := mul_lt_mul_of_pos_left hlog (by positivity)
    _ = u * (1 - u) := by field_simp [hβ.ne']

/-- Refutation of the `+` sign in the source paper's large-`β` reaction expansion (line 162):
whenever `u ≠ 0` and `u ≠ 1`, `β (R(u) - u (1 - u))` does not converge to `+u^2 (1 - u) / 2`. -/
theorem not_tendsto_nonlinReaction_second_order_plus_atTop {u : ℝ}
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    ¬ Tendsto (fun β ↦ β * (nonlinReaction β u - u * (1 - u))) atTop
        (𝓝 (u ^ 2 * (1 - u) / 2)) := by
  intro h
  have heq : -(u ^ 2 * (1 - u) / 2) = u ^ 2 * (1 - u) / 2 :=
    tendsto_nhds_unique (tendsto_nonlinReaction_second_order_atTop u) h
  have hzero : u ^ 2 * (1 - u) = 0 := by linarith
  rcases mul_eq_zero.mp hzero with hsq | hsub
  · exact hu0 (sq_eq_zero_iff.mp hsq)
  · exact hu1 (by linarith)

/-! ### Large-`β` asymptotic of `exactSolution` (`sec:limits`, line 166) -/

/-- Uniform large-`β` asymptotic `u(x, t) ~ u₀ exp(-β t) cos(√(1 + β) x)` on `t ≥ 0` and
`0 ≤ x < L(β)` for any `u₀ ≠ 0`. -/
theorem exactSolution_asymptotic_atTop {u₀ : ℝ} (hu₀ : u₀ ≠ 0) :
    ∀ ε > 0, ∃ B > 0, ∀ β ≥ B, ∀ t ≥ 0,
      ∀ x ∈ Ico (0 : ℝ) (exactDomainLength β),
        |exactSolution β u₀ x t /
          (u₀ * Real.exp (-β * t) * Real.cos (Real.sqrt (1 + β) * x)) - 1| < ε := by
  intro ε hε
  refine ⟨max (2 * |u₀| + 1) (4 * |u₀| / ε + 1), by positivity, ?_⟩
  intro β hβ t ht x hx
  have hβ_ge1 : 2 * |u₀| + 1 ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_ge2 : 4 * |u₀| / ε + 1 ≤ β := le_trans (le_max_right _ _) hβ
  have hβ_pos : 0 < β := by linarith [abs_nonneg u₀]
  set r : ℝ := u₀ / β
  have hr0 : r ≠ 0 := div_ne_zero hu₀ hβ_pos.ne'
  have hr_abs : |r| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hβ_pos, div_le_iff₀ hβ_pos]
    linarith [abs_nonneg u₀]
  have hcos := cos_sqrt_one_add_pos_le_one hβ_pos hx
  have hexp_pos : 0 < Real.exp (-β * t) := Real.exp_pos _
  have hexp_le : Real.exp (-β * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  set c : ℝ := Real.exp (-β * t) * Real.cos (Real.sqrt (1 + β) * x)
  have hc_pos : 0 < c := mul_pos hexp_pos hcos.1
  have hc_le : c ≤ 1 := by
    calc c ≤ 1 * Real.cos (Real.sqrt (1 + β) * x) :=
          mul_le_mul_of_nonneg_right hexp_le hcos.1.le
      _ ≤ 1 := by linarith [hcos.2]
  set L : ℝ := Real.log (1 + r)
  set A : ℝ := L * c
  have hlog_err : |L - r| ≤ r ^ 2 := abs_log_one_add_sub_self_le hr_abs
  have hL_abs : |L| ≤ 3 / 2 * |r| := by
    have htri : |L| ≤ |L - r| + |r| := by
      calc |L| = |(L - r) + r| := by ring_nf
        _ ≤ |L - r| + |r| := abs_add_le _ _
    have hr2 : r ^ 2 ≤ 1 / 2 * |r| := by
      calc r ^ 2 = |r| * |r| := by rw [← sq_abs, sq]
        _ ≤ (1 / 2) * |r| := mul_le_mul_of_nonneg_right hr_abs (abs_nonneg r)
    linarith
  have hA_abs : |A| ≤ 1 := by
    calc |A| = |L| * c := by rw [abs_mul, abs_of_pos hc_pos]
      _ ≤ (3 / 2 * |r|) * 1 := mul_le_mul hL_abs hc_le hc_pos.le (by positivity)
      _ ≤ 3 / 2 * (1 / 2) := by linarith
      _ ≤ 1 := by norm_num
  have hexpA : |Real.exp A - 1 - A| ≤ A ^ 2 := Real.abs_exp_sub_one_sub_id_le hA_abs
  have hid : exactSolution β u₀ x t /
      (u₀ * Real.exp (-β * t) * Real.cos (Real.sqrt (1 + β) * x)) - 1 =
      (Real.exp A - 1 - A) / (r * c) + (L - r) / r := by
    have hA_eq : Real.log (1 + u₀ / β) * Real.exp (-β * t) * Real.cos (Real.sqrt (1 + β) * x) =
        A := by dsimp [A, L, c, r]; ring
    rw [exactSolution_apply, hA_eq]
    dsimp only [r, c, A]
    field_simp [hβ_pos.ne', hu₀, hexp_pos.ne', hcos.1.ne']
    ring
  rw [hid]
  have hterm1 : |(Real.exp A - 1 - A) / (r * c)| ≤ 9 / 4 * |r| := by
    rw [abs_div, abs_mul, abs_of_pos hc_pos]
    have hA2 : A ^ 2 ≤ 9 / 4 * r ^ 2 * c ^ 2 := by
      have h1 : A ^ 2 = L ^ 2 * c ^ 2 := by dsimp [A]; ring
      have hL2 : L ^ 2 ≤ (3 / 2 * |r|) ^ 2 := by
        rw [← sq_abs L]
        exact pow_le_pow_left₀ (abs_nonneg L) hL_abs 2
      rw [h1]
      calc L ^ 2 * c ^ 2 ≤ (3 / 2 * |r|) ^ 2 * c ^ 2 :=
            mul_le_mul_of_nonneg_right hL2 (sq_nonneg c)
        _ = 9 / 4 * r ^ 2 * c ^ 2 := by rw [mul_pow, sq_abs]; ring
    have hr_pos : 0 < |r| := abs_pos.mpr hr0
    calc |Real.exp A - 1 - A| / (|r| * c)
        ≤ A ^ 2 / (|r| * c) := div_le_div_of_nonneg_right hexpA (by positivity)
      _ ≤ (9 / 4 * r ^ 2 * c ^ 2) / (|r| * c) :=
            div_le_div_of_nonneg_right hA2 (by positivity)
      _ = 9 / 4 * |r| * c := by
            rw [← sq_abs r]
            field_simp [hr_pos.ne', hc_pos.ne']
      _ ≤ 9 / 4 * |r| * 1 := mul_le_mul_of_nonneg_left hc_le (by positivity)
      _ = 9 / 4 * |r| := mul_one _
  have hterm2 : |(L - r) / r| ≤ |r| := by
    rw [abs_div]
    have hr_pos : 0 < |r| := abs_pos.mpr hr0
    calc |L - r| / |r| ≤ r ^ 2 / |r| := div_le_div_of_nonneg_right hlog_err hr_pos.le
      _ = |r| := by rw [← sq_abs r]; field_simp [hr_pos.ne']
  have htri : |(Real.exp A - 1 - A) / (r * c) + (L - r) / r| ≤
      |(Real.exp A - 1 - A) / (r * c)| + |(L - r) / r| := abs_add_le _ _
  have hr_lt : 4 * |r| < ε := by
    rw [abs_div, abs_of_pos hβ_pos]
    have hlt : 4 * |u₀| / ε < β := by linarith
    rw [div_lt_iff₀ hε] at hlt
    calc 4 * (|u₀| / β) = (4 * |u₀|) / β := by ring
      _ < ε := (div_lt_iff₀ hβ_pos).mpr (by linarith)
  linarith

/-- Rescaled large-`β` limit at fixed `t ≥ 0` and `θ = √(1 + β) x ∈ [0, π / 2)`:
`u(θ / √(1 + β), t) / (u₀ exp(-β t) cos θ) → 1` as `β → ∞`. -/
theorem tendsto_exactSolution_div_rescaled_atTop {u₀ t θ : ℝ} (hu₀ : u₀ ≠ 0)
    (ht : 0 ≤ t) (hθ : θ ∈ Ico (0 : ℝ) (Real.pi / 2)) :
    Tendsto (fun β ↦ exactSolution β u₀ (θ / Real.sqrt (1 + β)) t /
      (u₀ * Real.exp (-β * t) * Real.cos θ)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, hB_pos, hB⟩ := exactSolution_asymptotic_atTop hu₀ ε hε
  refine ⟨B, fun β hβ ↦ ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le hB_pos hβ
  have hs_pos : 0 < Real.sqrt (1 + β) := Real.sqrt_pos.mpr (by linarith)
  have hx_mem : θ / Real.sqrt (1 + β) ∈ Ico (0 : ℝ) (exactDomainLength β) := by
    refine ⟨div_nonneg hθ.1 hs_pos.le, ?_⟩
    rw [exactDomainLength_apply]
    calc θ / Real.sqrt (1 + β)
        < (Real.pi / 2) / Real.sqrt (1 + β) := div_lt_div_of_pos_right hθ.2 hs_pos
      _ = Real.pi / (2 * Real.sqrt (1 + β)) := by ring
  have harg : Real.sqrt (1 + β) * (θ / Real.sqrt (1 + β)) = θ := by
    field_simp [hs_pos.ne']
  simpa [Real.dist_eq, harg] using hB β hβ t ht (θ / Real.sqrt (1 + β)) hx_mem

/-! ### Small-`β` limits and late-time asymptotics (`sec:limits`, line 169) -/

/-- As `β → 0⁺`, the exact domain length satisfies `L(β) → (π / 2)⁻`. -/
theorem tendsto_exactDomainLength_nhdsGT_zero :
    Tendsto exactDomainLength (𝓝[>] 0) (𝓝[<] (Real.pi / 2)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousAt exactDomainLength 0 := by
      rw [exactDomainLength_def]
      refine continuousAt_const.div ?_ (by norm_num)
      exact continuousAt_const.mul ((continuous_id.const_add 1).sqrt.continuousAt)
    have h0 : exactDomainLength 0 = Real.pi / 2 := by
      simp [exactDomainLength_apply]
    exact tendsto_nhdsWithin_of_tendsto_nhds (h0 ▸ hcont.tendsto)
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    exact exactDomainLength_lt_pi_div_two hβ

/-- As `β → ∞`, the exact domain length shrinks to `0`: `L(β) → 0`. -/
theorem tendsto_exactDomainLength_atTop :
    Tendsto exactDomainLength atTop (𝓝 0) := by
  simp_rw [exactDomainLength_def]
  refine tendsto_const_nhds.div_atTop ?_
  refine Tendsto.const_mul_atTop two_pos ?_
  exact Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)

/-- For fixed `u > 0`, `D(u) → 0` as `β → 0⁺`, contrasting with `D(0) = 1`. -/
theorem tendsto_nonlinDiffusivity_nhdsGT_zero {u : ℝ} (hu : 0 < u) :
    Tendsto (fun β ↦ nonlinDiffusivity β u) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun β ↦ nonlinDiffusivity β u) 0 := by
    simp_rw [nonlinDiffusivity_def]
    exact continuousAt_id.div (continuousAt_const.add continuousAt_id) (by linarith)
  have h0 : nonlinDiffusivity 0 u = 0 := by simp [nonlinDiffusivity_apply]
  have ht := hcont.tendsto
  rw [h0] at ht
  exact tendsto_nhdsWithin_of_tendsto_nhds ht

/-- Uniform late-time asymptotic `u(x, t) ~ β ln(1 + u₀ / β) exp(-β t) cos(√(1 + β) x)` in the
regime `β t ≥ K` (valid across `β > 0` and `-β < u₀`, including small `β` with `t ≫ 1 / β`).
The domain assumption `-β < u₀` ensures `1 + u₀ / β > 0` so `ln(1 + u₀ / β)` is nondegenerate. -/
theorem exactSolution_lateTime_uniform :
    ∀ M > 0, ∀ ε > 0, ∃ K > 0, ∀ β > 0, ∀ u₀ : ℝ,
      -β < u₀ → u₀ ≠ 0 → |Real.log (1 + u₀ / β)| ≤ M →
      ∀ t : ℝ, K ≤ β * t →
      ∀ x ∈ Ico (0 : ℝ) (exactDomainLength β),
        |exactSolution β u₀ x t /
          (β * Real.log (1 + u₀ / β) * Real.exp (-β * t) *
            Real.cos (Real.sqrt (1 + β) * x)) - 1| < ε := by
  intro M hM ε hε
  set δ : ℝ := min 1 ε
  have hδ_pos : 0 < δ := lt_min zero_lt_one hε
  refine ⟨max 1 (Real.log (2 * M / δ) + 1), by positivity, ?_⟩
  intro β hβ u₀ hu₀_dom hu₀ hlog_bd t ht x hx
  have hK1 : Real.log (2 * M / δ) + 1 ≤ max 1 (Real.log (2 * M / δ) + 1) := le_max_right _ _
  have hexpK : Real.exp (-max 1 (Real.log (2 * M / δ) + 1)) < δ / (2 * M) := by
    have hlt : Real.log (2 * M / δ) < max 1 (Real.log (2 * M / δ) + 1) := by linarith
    have h2M : 0 < 2 * M / δ := by positivity
    have hlt_exp : 2 * M / δ < Real.exp (max 1 (Real.log (2 * M / δ) + 1)) :=
      (Real.log_lt_iff_lt_exp h2M).mp hlt
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by positivity)]
    calc (δ / (2 * M))⁻¹ = 2 * M / δ := by field_simp
      _ < Real.exp (max 1 (Real.log (2 * M / δ) + 1)) := hlt_exp
  have h1u : 0 < 1 + u₀ / β := by
    rw [one_add_div hβ.ne']
    exact div_pos (by linarith) hβ
  have h1u_ne : 1 + u₀ / β ≠ 1 := by
    intro h
    have : u₀ / β = 0 := by linarith
    exact hu₀ ((div_eq_zero_iff.mp this).resolve_right hβ.ne')
  have hlog_ne : Real.log (1 + u₀ / β) ≠ 0 := by
    rw [ne_eq, Real.log_eq_zero]
    rintro (h0 | h1 | hm1)
    · exact h1u.ne' h0
    · exact h1u_ne h1
    · linarith
  have hcos := cos_sqrt_one_add_pos_le_one hβ hx
  have hexp_pos : 0 < Real.exp (-β * t) := Real.exp_pos _
  set A : ℝ := Real.log (1 + u₀ / β) * Real.exp (-β * t) * Real.cos (Real.sqrt (1 + β) * x)
  have hA_ne : A ≠ 0 := mul_ne_zero (mul_ne_zero hlog_ne hexp_pos.ne') hcos.1.ne'
  have hexp_le : Real.exp (-β * t) ≤ Real.exp (-max 1 (Real.log (2 * M / δ) + 1)) := by
    refine Real.exp_le_exp.mpr ?_
    linarith
  have hA_abs_lt : |A| < δ / 2 := by
    have hcos_abs : |Real.cos (Real.sqrt (1 + β) * x)| ≤ 1 := abs_le.mpr ⟨by linarith, hcos.2⟩
    have hA_le : |A| ≤ M * Real.exp (-max 1 (Real.log (2 * M / δ) + 1)) := by
      dsimp [A]
      rw [abs_mul, abs_mul, abs_of_pos hexp_pos]
      calc |Real.log (1 + u₀ / β)| * Real.exp (-β * t) * |Real.cos (Real.sqrt (1 + β) * x)|
          ≤ (M * Real.exp (-max 1 (Real.log (2 * M / δ) + 1))) * 1 := by
            refine mul_le_mul (mul_le_mul hlog_bd hexp_le hexp_pos.le hM.le)
              hcos_abs (abs_nonneg _) (by positivity)
        _ = M * Real.exp (-max 1 (Real.log (2 * M / δ) + 1)) := mul_one _
    calc |A| ≤ M * Real.exp (-max 1 (Real.log (2 * M / δ) + 1)) := hA_le
      _ < M * (δ / (2 * M)) := mul_lt_mul_of_pos_left hexpK hM
      _ = δ / 2 := by field_simp [hM.ne']
  have hA1 : |A| ≤ 1 := by
    have : δ ≤ 1 := min_le_left 1 ε
    linarith
  have hid : exactSolution β u₀ x t /
      (β * Real.log (1 + u₀ / β) * Real.exp (-β * t) * Real.cos (Real.sqrt (1 + β) * x)) - 1 =
      (Real.exp A - 1) / A - 1 := by
    rw [exactSolution_apply]
    dsimp only [A]
    field_simp [hβ.ne', hlog_ne, hexp_pos.ne', hcos.1.ne']
  rw [hid]
  have hle := abs_exp_sub_one_div_sub_one_le hA_ne hA1
  have hδ_le : δ ≤ ε := min_le_right 1 ε
  linarith

/-- Fixed-`β` late-time asymptotic `u(x, t) ~ β ln(1 + u₀ / β) exp(-β t) cos(√(1 + β) x)`
uniformly on `0 ≤ x < L(β)` as `t → ∞`. -/
theorem exactSolution_lateTime_fixed {β u₀ : ℝ} (hβ : 0 < β)
    (hu₀_dom : -β < u₀) (hu₀ : u₀ ≠ 0) :
    ∀ ε > 0, ∃ T : ℝ, ∀ t ≥ T,
      ∀ x ∈ Ico (0 : ℝ) (exactDomainLength β),
        |exactSolution β u₀ x t /
          (β * Real.log (1 + u₀ / β) * Real.exp (-β * t) *
            Real.cos (Real.sqrt (1 + β) * x)) - 1| < ε := by
  intro ε hε
  set M : ℝ := |Real.log (1 + u₀ / β)| + 1
  obtain ⟨K, _, hK⟩ := exactSolution_lateTime_uniform M (by positivity) ε hε
  refine ⟨K / β, fun t ht x hx ↦ ?_⟩
  have hbt : K ≤ β * t := by
    calc K = β * (K / β) := by field_simp [hβ.ne']
      _ ≤ β * t := mul_le_mul_of_nonneg_left ht hβ.le
  exact hK β hβ u₀ hu₀_dom hu₀ (by linarith) t hbt x hx

/-- Pointwise late-time limit `u(x, t) / (β ln(1 + u₀ / β) exp(-β t) cos(√(1 + β) x)) → 1`
as `t → ∞` for fixed `β > 0`, `u₀ > -β` (`u₀ ≠ 0`), and `0 ≤ x < L(β)`. -/
theorem tendsto_exactSolution_div_lateTime_atTop {β u₀ x : ℝ} (hβ : 0 < β)
    (hu₀_dom : -β < u₀) (hu₀ : u₀ ≠ 0) (hx : x ∈ Ico (0 : ℝ) (exactDomainLength β)) :
    Tendsto (fun t ↦ exactSolution β u₀ x t /
      (β * Real.log (1 + u₀ / β) * Real.exp (-β * t) *
        Real.cos (Real.sqrt (1 + β) * x))) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := exactSolution_lateTime_fixed hβ hu₀_dom hu₀ ε hε
  exact ⟨T, fun t ht ↦ by simpa [Real.dist_eq] using hT t ht x hx⟩

end Papers.arxiv_2202_08915

end
