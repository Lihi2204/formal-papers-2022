module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iason Efraimidis, Alejandro Mas, Dragan
   Vukotić, "Estimates for truncated area functionals on the Bloch space", arXiv:2208.10626,
   https://arxiv.org/abs/2208.10626, DOI: https://doi.org/10.1090/proc/16382. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.BergmanProjection
public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import PaperLib.Analysis.Complex.DiskSpace.Dirichlet

import PaperLib.Analysis.Complex.AnalyticBesov.Parseval
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.Conformal.Montel.Basic

/-!
# Foundational Bloch Space Estimates, Parseval Inequalities, and Truncated Area Functionals

This module develops, under standard Lean axioms, the foundational analytic infrastructure on
`Complex.DiskBlochSpace` ($\mathcal{B}$) and `Complex.DiskDirichletSpace 2` ($\mathcal{D}$)
underlying the study of truncated area functionals in Efraimidis, Mas, and Vukotić,
*Estimates for truncated area functionals on the Bloch space* (`arXiv:2208.10626v2`).

## Main declarations

* `Papers.arxiv_2208_10626.wirthsBound`, `Papers.arxiv_2208_10626.wirthsRadius`,
  `Papers.arxiv_2208_10626.strictMonoOn_wirthsBound`,
  `Papers.arxiv_2208_10626.seminorm_monomial`,
  `Papers.arxiv_2208_10626.norm_monomial_of_pos`,
  `Papers.arxiv_2208_10626.norm_wirthsBound_smul_monomial`:
  Wirths' sharp $n$-th Taylor coefficient constant $B_n$, strict monotonicity of $(B_n)_{n \ge 1}$,
  the extremal radius $r_n = \sqrt{(n - 1)/(n + 1)}$, and exact Bloch norms of monomials.
* `Papers.arxiv_2208_10626.hasSum_deriv_taylorCoeff`,
  `Papers.arxiv_2208_10626.summable_sq_mul_norm_taylorCoeff_sq_mul_pow`,
  `Papers.arxiv_2208_10626.tsum_sq_mul_norm_taylorCoeff_sq_mul_pow_le_seminorm`,
  `Papers.arxiv_2208_10626.sum_sq_mul_norm_taylorCoeff_sq_mul_pow_le`:
  termwise derivative Taylor expansion and radial Parseval inequalities for Bloch functions.
* `Papers.arxiv_2208_10626.norm_taylorCoeff_le_wirthsBound_mul_seminorm`,
  `Papers.arxiv_2208_10626.norm_taylorCoeff_le_wirthsBound`,
  `Papers.arxiv_2208_10626.sSup_norm_taylorCoeff_eq_wirthsBound`:
  Wirths' sharp $n$-th Taylor coefficient theorem on the normalized Bloch unit ball.
* `Papers.arxiv_2208_10626.integral_norm_deriv_sq_diskArea_eq_tsum`,
  `Papers.arxiv_2208_10626.ofDirichlet`, `Papers.arxiv_2208_10626.ofDirichlet_injective`,
  `Papers.arxiv_2208_10626.not_surjective_ofDirichlet`,
  `Papers.arxiv_2208_10626.not_summable_mul_norm_taylorCoeff_sq_negLogOneSub`:
  Dirichlet area-integral identity and strict continuous inclusion $\mathcal{D} \subsetneq
  \mathcal{B}$.
* `Papers.arxiv_2208_10626.truncatedArea`, `Papers.arxiv_2208_10626.weightedTruncatedArea`,
  `Papers.arxiv_2208_10626.taylorPoly`, `Papers.arxiv_2208_10626.truncatedArea_le_of_le_five`,
  `Papers.arxiv_2208_10626.truncatedArea_eq_iff_of_le_five`:
  the truncated area functionals $\Phi_n$ and $\Phi_n^t$, Taylor polynomials $p_n$, and Kayumov's
  sharp estimate $\Phi_n(f) \le n B_n^2$ with equality characterization for $2 \le n \le 5$.
* `Papers.arxiv_2208_10626.IsNormalizedBlochBall`, `Papers.arxiv_2208_10626.maxTruncatedArea`,
  `Papers.arxiv_2208_10626.IsExtremalTruncatedArea`,
  `Papers.arxiv_2208_10626.exists_bloch_subseq_limit`,
  `Papers.arxiv_2208_10626.exists_isExtremalTruncatedArea`,
  `Papers.arxiv_2208_10626.norm_eq_one_of_isExtremalTruncatedArea`,
  `Papers.arxiv_2208_10626.rotateBloch`:
  Montel normal-family compactness, existence and unit-norm property of extremal functions for
  $M_n$, and isometric rotation invariance on $\mathcal{B}$.

## Source correspondence

Corresponds to `arXiv:2208.10626v2`:
* Section 1: Wirths' constant $B_n$, Dirichlet inclusion, Kayumov's
  inequality, and the extremal constant $M_n$.
* Subsection 2.1: scaling/unit-norm property and rotation invariance
  of extremal functions.
* Subsection 4.1: radial Parseval inequality for Bloch derivatives.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_10626

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

/-! ### Section 1: Wirths' Sharp Coefficient Constant and Monomial Bloch Norms -/

/-- Wirths' sharp $n$-th Taylor coefficient bound $B_n$ on the normalized Bloch unit ball:
$B_0 = 0$, $B_1 = 1$, and $B_n = \frac{n + 1}{2n}\left(\frac{n + 1}{n - 1}\right)^{(n - 1)/2}$
for $n \ge 2$. -/
noncomputable def wirthsBound (n : ℕ) : ℝ :=
  if n = 0 then 0
  else if n = 1 then 1
  else ((n : ℝ) + 1) / (2 * (n : ℝ)) * (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ (((n : ℝ) - 1) / 2)

/-- Definitional unfolding of `wirthsBound`. -/
theorem wirthsBound_def (n : ℕ) :
    wirthsBound n =
      if n = 0 then 0 else if n = 1 then 1
      else ((n : ℝ) + 1) / (2 * (n : ℝ)) *
        (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ (((n : ℝ) - 1) / 2) := by rfl

/-- At index `0`, `wirthsBound 0 = 0`. -/
@[simp] theorem wirthsBound_zero : wirthsBound 0 = 0 := by rfl

/-- At index `1`, `wirthsBound 1 = 1`. -/
@[simp] theorem wirthsBound_one : wirthsBound 1 = 1 := by rfl

/-- Explicit formula for `wirthsBound n` when `2 ≤ n`. -/
theorem wirthsBound_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    wirthsBound n = ((n : ℝ) + 1) / (2 * (n : ℝ)) *
      (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ (((n : ℝ) - 1) / 2) := by
  rw [wirthsBound_def]; split_ifs with h0 h1 <;> first | omega | rfl

private lemma two_le_cast_aux {n : ℕ} (hn : 2 ≤ n) :
    (0 : ℝ) < (n : ℝ) ∧ (0 : ℝ) < (n : ℝ) - 1 ∧ (0 : ℝ) < (n : ℝ) + 1 ∧
      ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact ⟨by linarith, by linarith, by linarith, by rw [Nat.cast_sub (by omega), Nat.cast_one]⟩

/-- Rational power identity for `wirthsBound n ^ 2` when `2 ≤ n`:
$B_n^2 = \frac{(n + 1)^{n + 1}}{4 n^2 (n - 1)^{n - 1}}$. -/
theorem wirthsBound_sq_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    wirthsBound n ^ 2 =
      ((n : ℝ) + 1) ^ (n + 1) / (4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ (n - 1)) := by
  obtain ⟨hn_pos, hn1_pos, hnp1_pos, hsub_cast⟩ := two_le_cast_aux hn
  rw [wirthsBound_of_two_le hn, mul_pow,
    ← Real.rpow_natCast ((((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ (((n : ℝ) - 1) / 2)),
    ← Real.rpow_mul (div_pos hnp1_pos hn1_pos).le]
  have hexp : ((n : ℝ) - 1) / 2 * ((2 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    rw [hsub_cast]; push_cast; ring
  have hp : ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ (n - 1) = ((n : ℝ) + 1) ^ (n + 1) := by
    rw [← pow_add, show 2 + (n - 1) = n + 1 by omega]
  rw [hexp, Real.rpow_natCast, div_pow, div_pow]
  field_simp [hn_pos.ne', (pow_pos hn1_pos (n - 1)).ne']
  rw [← hp]; ring

/-- Positivity of `wirthsBound n` for `1 ≤ n`. -/
theorem wirthsBound_pos {n : ℕ} (hn : 1 ≤ n) : 0 < wirthsBound n := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simp
  · rw [wirthsBound_of_two_le hlt]
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt
    exact mul_pos (div_pos (by linarith) (by linarith))
      (Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _)

/-- Nonnegativity of `wirthsBound n` for every `n : ℕ`. -/
theorem wirthsBound_nonneg (n : ℕ) : 0 ≤ wirthsBound n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (wirthsBound_pos hn).le

private noncomputable def wirthsLogAux (x : ℝ) : ℝ :=
  (x + 1) * Real.log (x + 1) - 2 * Real.log x - (x - 1) * Real.log (x - 1)

private noncomputable def wirthsLogDerivAux (x : ℝ) : ℝ :=
  Real.log ((x + 1) / (x - 1)) - 2 / x

private lemma hasDerivAt_wirthsLogDerivAux {x : ℝ} (hx : 1 < x) :
    HasDerivAt wirthsLogDerivAux (-2 / (x ^ 2 * (x ^ 2 - 1))) x := by
  have hx0 : x ≠ 0 := by linarith
  have hxm1 : 0 < x - 1 := by linarith
  have hxp1 : 0 < x + 1 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (t + 1)) (1 / (x + 1)) x := by
    simpa [one_div] using ((hasDerivAt_id' x).add_const 1).log hxp1.ne'
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (t - 1)) (1 / (x - 1)) x := by
    simpa [one_div] using ((hasDerivAt_id' x).sub_const 1).log hxm1.ne'
  have h3 : HasDerivAt (fun t : ℝ ↦ 2 / t) (-2 / x ^ 2) x := by
    convert (hasDerivAt_const x (2 : ℝ)).fun_div (hasDerivAt_id' x) hx0 using 1; ring
  have hcongr : wirthsLogDerivAux =ᶠ[𝓝 x]
      fun t ↦ (Real.log (t + 1) - Real.log (t - 1)) - 2 / t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have htm1 : 0 < t - 1 := by linarith [mem_Ioi.mp ht]
    have htp1 : 0 < t + 1 := by linarith [mem_Ioi.mp ht]
    simp only [wirthsLogDerivAux, Real.log_div htp1.ne' htm1.ne']
  refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
  convert (h1.fun_sub h2).fun_sub h3 using 1
  have hxsq1 : x ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [hxp1.ne', hxm1.ne', hx0, hxsq1]; ring

private lemma wirthsLogDerivAux_pos {x : ℝ} (hx : 1 < x) : 0 < wirthsLogDerivAux x := by
  have hanti : StrictAntiOn wirthsLogDerivAux (Ioi 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 1)
      (fun t ht ↦ (hasDerivAt_wirthsLogDerivAux (mem_Ioi.mp ht)).continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ioi] at ht
    have ht1 : 1 < t := mem_Ioi.mp ht
    rw [(hasDerivAt_wirthsLogDerivAux ht1).deriv]
    exact div_neg_of_neg_of_pos (by norm_num)
      (mul_pos (sq_pos_of_pos (by linarith)) (by nlinarith))
  have htend : Tendsto wirthsLogDerivAux atTop (𝓝 0) := by
    have hrat : Tendsto (fun t : ℝ ↦ (1 + t⁻¹) / (1 - t⁻¹)) atTop (𝓝 ((1 + 0) / (1 - 0))) :=
      (tendsto_const_nhds.add tendsto_inv_atTop_zero).div
        (tendsto_const_nhds.sub tendsto_inv_atTop_zero) (by norm_num)
    have hrat' : Tendsto (fun t : ℝ ↦ (t + 1) / (t - 1)) atTop (𝓝 1) := by
      rw [show ((1 : ℝ) + 0) / (1 - 0) = 1 by norm_num] at hrat
      refine hrat.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have ht0 : t ≠ 0 := by linarith
      field_simp [ht0]
    have hlog : Tendsto (fun t : ℝ ↦ Real.log ((t + 1) / (t - 1))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hrat'
    have hinv : Tendsto (fun t : ℝ ↦ 2 / t) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
    change Tendsto (fun t : ℝ ↦ Real.log ((t + 1) / (t - 1)) - 2 / t) atTop (𝓝 0)
    simpa using hlog.sub hinv
  have hlt : wirthsLogDerivAux (x + 1) < wirthsLogDerivAux x :=
    hanti hx (show 1 < x + 1 by linarith) (by linarith)
  have hnonneg : 0 ≤ wirthsLogDerivAux (x + 1) := by
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_gt_atTop (x + 1)] with y hy
    exact le_of_lt (hanti (show 1 < x + 1 by linarith) (lt_trans (by linarith) hy) hy)
  linarith

private lemma hasDerivAt_wirthsLogAux {x : ℝ} (hx : 1 < x) :
    HasDerivAt wirthsLogAux (wirthsLogDerivAux x) x := by
  have hx0 : 0 < x := by linarith
  have hxm1 : 0 < x - 1 := by linarith
  have hxp1 : 0 < x + 1 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ (t + 1) * Real.log (t + 1)) (Real.log (x + 1) + 1) x := by
    convert ((hasDerivAt_id' x).add_const 1).fun_mul
      (((hasDerivAt_id' x).add_const 1).log hxp1.ne') using 1
    field_simp [hxp1.ne']
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * Real.log t) (2 / x) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' x).log hx0.ne').const_mul (2 : ℝ)
  have h3 : HasDerivAt (fun t : ℝ ↦ (t - 1) * Real.log (t - 1)) (Real.log (x - 1) + 1) x := by
    convert ((hasDerivAt_id' x).sub_const 1).fun_mul
      (((hasDerivAt_id' x).sub_const 1).log hxm1.ne') using 1
    field_simp [hxm1.ne']
  change HasDerivAt
    (fun t : ℝ ↦ ((t + 1) * Real.log (t + 1) - 2 * Real.log t) - (t - 1) * Real.log (t - 1))
    (wirthsLogDerivAux x) x
  convert (h1.fun_sub h2).fun_sub h3 using 1
  rw [wirthsLogDerivAux, Real.log_div hxp1.ne' hxm1.ne']; ring

private lemma strictMonoOn_wirthsLogAux : StrictMonoOn wirthsLogAux (Ioi 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1)
    (fun x hx ↦ (hasDerivAt_wirthsLogAux (mem_Ioi.mp hx)).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_wirthsLogAux (mem_Ioi.mp hx)).deriv]
  exact wirthsLogDerivAux_pos (mem_Ioi.mp hx)

private lemma log_four_mul_wirthsBound_sq {n : ℕ} (hn : 2 ≤ n) :
    Real.log (4 * wirthsBound n ^ 2) = wirthsLogAux (n : ℝ) := by
  obtain ⟨hn_pos, hn1_pos, hnp1_pos, hsub_cast⟩ := two_le_cast_aux hn
  have h4sq : 4 * wirthsBound n ^ 2 =
      ((n : ℝ) + 1) ^ (n + 1) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ (n - 1)) := by
    rw [wirthsBound_sq_of_two_le hn]; field_simp [hn_pos.ne', (pow_pos hn1_pos (n - 1)).ne']
  rw [h4sq, Real.log_div (pow_pos hnp1_pos _).ne'
      (mul_pos (sq_pos_of_pos hn_pos) (pow_pos hn1_pos _)).ne',
    Real.log_mul (sq_pos_of_pos hn_pos).ne' (pow_pos hn1_pos _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow]
  simp only [wirthsLogAux, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, hsub_cast]; ring

/-- The sequence `wirthsBound` is strictly increasing on `{n : ℕ | 1 ≤ n}`. -/
theorem strictMonoOn_wirthsBound : StrictMonoOn wirthsBound (Set.Ici 1) := by
  intro m hm n hn hmn
  have hm1 : 1 ≤ m := mem_Ici.mp hm
  have h12 : wirthsBound 1 < wirthsBound 2 := by
    have hsq : wirthsBound 2 ^ 2 = 27 / 16 := by rw [wirthsBound_sq_of_two_le le_rfl]; norm_num
    nlinarith [wirthsBound_pos (by decide : 1 ≤ 2), wirthsBound_one]
  have htwo : ∀ {a b : ℕ}, 2 ≤ a → a < b → wirthsBound a < wirthsBound b := by
    intro a b ha hab
    have hb : 2 ≤ b := by omega
    have hlog : Real.log (4 * wirthsBound a ^ 2) < Real.log (4 * wirthsBound b ^ 2) := by
      rw [log_four_mul_wirthsBound_sq ha, log_four_mul_wirthsBound_sq hb]
      exact strictMonoOn_wirthsLogAux
        (show (1 : ℝ) < (a : ℝ) by exact_mod_cast (by omega : 1 < a))
        (show (1 : ℝ) < (b : ℝ) by exact_mod_cast (by omega : 1 < b)) (by exact_mod_cast hab)
    have h4lt := (Real.log_lt_log_iff
      (mul_pos (by norm_num) (sq_pos_of_pos (wirthsBound_pos (by omega))))
      (mul_pos (by norm_num) (sq_pos_of_pos (wirthsBound_pos (by omega))))).mp hlog
    nlinarith [wirthsBound_pos (show 1 ≤ a by omega), wirthsBound_pos (show 1 ≤ b by omega)]
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn2
    · exact h12
    · exact h12.trans (htwo le_rfl hn2)
  · exact htwo hm2 hmn

/-- Strict monotonicity of `wirthsBound` for `1 ≤ m` and `m < n`. -/
theorem wirthsBound_lt_wirthsBound {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    wirthsBound m < wirthsBound n :=
  strictMonoOn_wirthsBound hm (hm.trans hmn.le) hmn

/-- Monotonicity of `wirthsBound` for `1 ≤ m` and `m ≤ n`. -/
theorem wirthsBound_le_wirthsBound {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    wirthsBound m ≤ wirthsBound n :=
  strictMonoOn_wirthsBound.monotoneOn hm (hm.trans hmn) hmn

/-- Every `wirthsBound n` with `1 ≤ n` satisfies `1 ≤ wirthsBound n`. -/
theorem one_le_wirthsBound {n : ℕ} (hn : 1 ≤ n) : 1 ≤ wirthsBound n := by
  simpa using wirthsBound_le_wirthsBound le_rfl hn

/-- The extremal radius $r_n = \sqrt{\frac{n - 1}{n + 1}}$ at which the Bloch derivative weight of
the monomial $z^n$ attains its maximum for $n \ge 2$. -/
noncomputable def wirthsRadius (n : ℕ) : ℝ :=
  Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) + 1))

/-- Definitional unfolding of `wirthsRadius`. -/
theorem wirthsRadius_def (n : ℕ) :
    wirthsRadius n = Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by rfl

/-- Square of `wirthsRadius n` for `1 ≤ n`. -/
theorem wirthsRadius_sq {n : ℕ} (hn : 1 ≤ n) :
    wirthsRadius n ^ 2 = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [wirthsRadius_def, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]

/-- Positivity of `wirthsRadius n` for `2 ≤ n`. -/
theorem wirthsRadius_pos {n : ℕ} (hn : 2 ≤ n) : 0 < wirthsRadius n := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [wirthsRadius_def]; exact Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))

/-- Strict upper bound `wirthsRadius n < 1` for `1 ≤ n`. -/
theorem wirthsRadius_lt_one {n : ℕ} (hn : 1 ≤ n) : wirthsRadius n < 1 := by
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : wirthsRadius n ^ 2 < 1 := by
    rw [wirthsRadius_sq hn]; exact (div_lt_one (by linarith)).mpr (by linarith)
  have hnn : 0 ≤ wirthsRadius n := by rw [wirthsRadius_def]; exact Real.sqrt_nonneg _
  nlinarith

/-- Extremal radius identity $(1 - r_n^2) \, n B_n r_n^{n - 1} = 1$ for `2 ≤ n`. -/
theorem one_sub_wirthsRadius_sq_mul_eq_one {n : ℕ} (hn : 2 ≤ n) :
    (1 - wirthsRadius n ^ 2) * ((n : ℝ) * wirthsBound n * wirthsRadius n ^ (n - 1)) = 1 := by
  obtain ⟨hn_pos, hn1_pos, hnp1_pos, _⟩ := two_le_cast_aux hn
  have hr_pos : 0 < wirthsRadius n := wirthsRadius_pos hn
  have hr_lt : wirthsRadius n < 1 := wirthsRadius_lt_one (by omega)
  have hlhs_pos : 0 < (1 - wirthsRadius n ^ 2) *
      ((n : ℝ) * wirthsBound n * wirthsRadius n ^ (n - 1)) :=
    mul_pos (by nlinarith) (mul_pos (mul_pos hn_pos (wirthsBound_pos (by omega)))
      (pow_pos hr_pos _))
  have hsq : ((1 - wirthsRadius n ^ 2) *
      ((n : ℝ) * wirthsBound n * wirthsRadius n ^ (n - 1))) ^ 2 = 1 := by
    have hpow_sq : (wirthsRadius n ^ (n - 1)) ^ 2 = (wirthsRadius n ^ 2) ^ (n - 1) := by ring
    have h1sub : 1 - ((n : ℝ) - 1) / ((n : ℝ) + 1) = 2 / ((n : ℝ) + 1) := by
      field_simp [hnp1_pos.ne']; ring
    have hp : ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ (n - 1) = ((n : ℝ) + 1) ^ (n + 1) := by
      rw [← pow_add, show 2 + (n - 1) = n + 1 by omega]
    rw [mul_pow, mul_pow, mul_pow, hpow_sq, wirthsRadius_sq (by omega),
      wirthsBound_sq_of_two_le hn, div_pow, h1sub, div_pow]
    field_simp [hn_pos.ne', hnp1_pos.ne', (pow_pos hn1_pos (n - 1)).ne',
      (pow_pos hnp1_pos (n - 1)).ne']
    rw [← hp]; ring
  nlinarith

private lemma weight_monomial_le_inv_wirthsBound {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - r ^ 2) * ((n : ℝ) * r ^ (n - 1)) ≤ (wirthsBound n)⁻¹ := by
  obtain ⟨hn_pos, hn1_pos, hnp1_pos, hsub_cast⟩ := two_le_cast_aux hn
  set s : ℝ := r ^ 2
  have hs0 : 0 ≤ s := sq_nonneg r
  have hs1 : s ≤ 1 := by dsimp [s]; nlinarith
  set x₁ : ℝ := ((n : ℝ) + 1) * (1 - s) / 2
  set x₂ : ℝ := ((n : ℝ) + 1) * s / ((n : ℝ) - 1)
  have hx₁ : 0 ≤ x₁ := div_nonneg (mul_nonneg hnp1_pos.le (by linarith)) zero_le_two
  have hx₂ : 0 ≤ x₂ := div_nonneg (mul_nonneg hnp1_pos.le hs0) hn1_pos.le
  have hexp₁ : x₁ ^ 2 ≤ Real.exp (2 * (x₁ - 1)) := by
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ hx₁
      (by linarith [Real.add_one_le_exp (x₁ - 1)] : x₁ ≤ Real.exp (x₁ - 1)) 2
  have hexp₂ : x₂ ^ (n - 1) ≤ Real.exp (((n - 1 : ℕ) : ℝ) * (x₂ - 1)) := by
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ hx₂
      (by linarith [Real.add_one_le_exp (x₂ - 1)] : x₂ ≤ Real.exp (x₂ - 1)) (n - 1)
  have hprod_le : x₁ ^ 2 * x₂ ^ (n - 1) ≤ 1 := by
    have hzero : 2 * (x₁ - 1) + ((n - 1 : ℕ) : ℝ) * (x₂ - 1) = 0 := by
      rw [hsub_cast]; dsimp [x₁, x₂]; field_simp [hn1_pos.ne']; ring
    exact (mul_le_mul hexp₁ hexp₂ (pow_nonneg hx₂ _) (Real.exp_nonneg _)).trans_eq
      ((Real.exp_add _ _).symm.trans (by rw [hzero, Real.exp_zero]))
  have hprod_eq : x₁ ^ 2 * x₂ ^ (n - 1) =
      ((1 - r ^ 2) * ((n : ℝ) * r ^ (n - 1)) * wirthsBound n) ^ 2 := by
    have hp : ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ (n - 1) = ((n : ℝ) + 1) ^ (n + 1) := by
      rw [← pow_add, show 2 + (n - 1) = n + 1 by omega]
    have hrs : s ^ (n - 1) = (r ^ (n - 1)) ^ 2 := by dsimp [s]; ring
    dsimp [x₁, x₂]
    rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, hrs, wirthsBound_sq_of_two_le hn]
    field_simp [hn_pos.ne', (pow_pos hn1_pos (n - 1)).ne']
    dsimp [s]; rw [← hp]; ring
  rw [hprod_eq] at hprod_le
  have hb_pos : 0 < wirthsBound n := wirthsBound_pos (by omega)
  have hlhs_nn : 0 ≤ (1 - r ^ 2) * ((n : ℝ) * r ^ (n - 1)) * wirthsBound n :=
    mul_nonneg (mul_nonneg (by dsimp [s] at hs1; linarith)
      (mul_nonneg hn_pos.le (pow_nonneg hr0 _))) hb_pos.le
  rw [← one_div, le_div_iff₀ hb_pos]
  nlinarith

/-- Exact Bloch seminorm of the monomial $z^n$ for `1 ≤ n`:
`(monomial n).seminorm = (wirthsBound n)⁻¹`. -/
theorem seminorm_monomial {n : ℕ} (hn : 1 ≤ n) :
    (DiskBlochSpace.monomial n).seminorm = (wirthsBound n)⁻¹ := by
  have hderiv_mon : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      deriv (DiskBlochSpace.monomial n) z = (n : ℂ) * z ^ (n - 1) := fun {z} hz ↦ by
    have hev : (DiskBlochSpace.monomial n : ℂ → ℂ) =ᶠ[𝓝 z] fun w : ℂ ↦ w ^ n :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz,
        fun _ hw ↦ DiskBlochSpace.monomial_apply_of_mem n hw⟩
    rw [hev.deriv_eq]; simp
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [wirthsBound_one, inv_one]
    refine le_antisymm ((DiskBlochSpace.seminorm_le_iff _).mpr fun z hz ↦ ?_) ?_
    · rw [hderiv_mon hz]
      simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, norm_one]
      nlinarith [norm_nonneg z]
    · have h0 := (DiskBlochSpace.monomial 1).one_sub_sq_mul_norm_deriv_le_seminorm
        (mem_ball_self one_pos)
      rw [hderiv_mon (mem_ball_self one_pos)] at h0; simpa using h0
  · refine le_antisymm ((DiskBlochSpace.seminorm_le_iff _).mpr fun z hz ↦ ?_) ?_
    · rw [hderiv_mon hz, norm_mul, Complex.norm_natCast, norm_pow]
      exact weight_monomial_le_inv_wirthsBound hn2 (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
    · have hr0 : 0 ≤ wirthsRadius n := (wirthsRadius_pos hn2).le
      have hr_mem : (wirthsRadius n : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0]; exact wirthsRadius_lt_one hn
      have hle := (DiskBlochSpace.monomial n).one_sub_sq_mul_norm_deriv_le_seminorm hr_mem
      rw [hderiv_mon hr_mem, norm_mul, Complex.norm_natCast, norm_pow,
        Complex.norm_of_nonneg hr0] at hle
      rw [inv_le_iff_one_le_mul₀ (wirthsBound_pos hn)]
      nlinarith [one_sub_wirthsRadius_sq_mul_eq_one hn2, wirthsBound_pos hn]

/-- Exact Bloch norm of the monomial $z^n$ for `1 ≤ n`:
`‖monomial n‖ = (wirthsBound n)⁻¹`. -/
theorem norm_monomial_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ‖DiskBlochSpace.monomial n‖ = (wirthsBound n)⁻¹ := by
  rw [DiskBlochSpace.norm_eq_norm_zero_add_seminorm,
    DiskBlochSpace.monomial_apply_of_mem n (mem_ball_self one_pos),
    zero_pow (by omega), norm_zero, zero_add, seminorm_monomial hn]

/-- The scaled monomial `wirthsBound n • monomial n` has unit Bloch norm for `1 ≤ n`. -/
theorem norm_wirthsBound_smul_monomial {n : ℕ} (hn : 1 ≤ n) :
    ‖(wirthsBound n : ℂ) • DiskBlochSpace.monomial n‖ = 1 := by
  rw [norm_smul, Complex.norm_of_nonneg (wirthsBound_nonneg n), norm_monomial_of_pos hn,
    mul_inv_cancel₀ (wirthsBound_pos hn).ne']

/-! ### Section 2: Derivative Taylor Series and Radial Parseval Inequality -/

/-- Termwise power-series expansion of `deriv f` on the open unit disc for any
`f : DiskBlochSpace`. -/
theorem hasSum_deriv_taylorCoeff (f : DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * DiskBlochSpace.taylorCoeffCLM (k + 1) f * z ^ k)
      (deriv f z) :=
  (Complex.hasSum_taylorSeries_on_ball f.analyticOnNhd.deriv.differentiableOn hz).congr_fun
    fun k ↦ by
      rw [DiskBlochSpace.taylorCoeffCLM_apply, iteratedDeriv_succ', Nat.factorial_succ,
        Nat.cast_mul, sub_zero, smul_eq_mul, smul_eq_mul]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
        Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)]

private lemma summable_norm_mul_pow_of_hasSum_ball {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hhas : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → HasSum (fun k : ℕ ↦ c k * z ^ k) (g z))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ ‖c k‖ * r ^ k := by
  set R : ℝ := (r + 1) / 2
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hrR : r < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hR_mem : (R : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hR0.le]; exact hR1
  have hlim := (hhas hR_mem).summable.tendsto_atTop_zero.norm
  rw [norm_zero] at hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _))
    (fun m ↦ ?_) ((summable_nat_add_iff N).mpr
      (summable_geometric_of_lt_one (div_nonneg hr0 hR0.le) ((div_lt_one hR0).mpr hrR)))
  have hm := hN (m + N) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
    Complex.norm_of_nonneg hR0.le] at hm
  rw [div_pow, show ‖c (m + N)‖ * r ^ (m + N) =
      (‖c (m + N)‖ * R ^ (m + N)) * (r ^ (m + N) / R ^ (m + N)) by
      field_simp [(pow_pos hR0 (m + N)).ne']]
  exact (mul_le_mul_of_nonneg_right hm.le (div_nonneg (pow_nonneg hr0 _) (pow_nonneg hR0.le _)))
    |>.trans_eq (one_mul _)

private lemma eq_zero_of_hasSum_pow_zero {d : ℕ → ℂ}
    (hd : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → HasSum (fun k : ℕ ↦ d k * z ^ k) 0) (m : ℕ) :
    d m = 0 := by
  have hd_sum : Summable fun k : ℕ ↦ ‖d k‖ * (1 / 2 : ℝ) ^ k :=
    summable_norm_mul_pow_of_hasSum_ball (g := fun _ ↦ 0) hd (by norm_num) (by norm_num)
  have hpars := Complex.radialMean_two_eq_tsum_of_hasSum (g := fun _ ↦ (0 : ℂ)) (c := d)
    (r := 1 / 2) (by norm_num) hd_sum fun θ ↦ hd (by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        PolydiscHardyCore.norm_circleChar, mul_one]; norm_num)
  have hrm0 : DiskHardySpace.radialMean 2 (fun _ ↦ (0 : ℂ)) (1 / 2) = 0 := by
    simp [DiskHardySpace.radialMean_def]
  rw [hrm0] at hpars
  have hs_sq : Summable fun k : ℕ ↦ ‖d k‖ ^ 2 * (1 / 2 : ℝ) ^ (2 * k) := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd_sum.tendsto_atTop_zero 1 zero_lt_one
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      ((summable_nat_add_iff N).mpr hd_sum)
    set u : ℝ := ‖d (j + N)‖ * (1 / 2 : ℝ) ^ (j + N)
    have hu_nn : 0 ≤ u := mul_nonneg (norm_nonneg _) (pow_nonneg (by norm_num) _)
    have hj := hN (j + N) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu_nn] at hj
    rw [show ‖d (j + N)‖ ^ 2 * (1 / 2 : ℝ) ^ (2 * (j + N)) = u ^ 2 by dsimp [u]; ring]
    nlinarith
  have hle0 : ‖d m‖ ^ 2 * (1 / 2 : ℝ) ^ (2 * m) ≤ 0 :=
    hpars.symm ▸ hs_sq.le_tsum m fun _ _ ↦ by positivity
  by_contra hne
  exact not_lt_of_ge hle0 (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) (pow_pos (by norm_num) _))

/-- Summability of the radial Parseval series $\sum_{k=0}^\infty (k+1)^2 |b_{k+1}|^2 \rho^k$
for any `f : DiskBlochSpace` and `0 ≤ ρ < 1`. -/
theorem summable_sq_mul_norm_taylorCoeff_sq_mul_pow (f : DiskBlochSpace) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) ^ 2 * ‖DiskBlochSpace.taylorCoeffCLM (k + 1) f‖ ^ 2 * ρ ^ k := by
  set r : ℝ := Real.sqrt ρ
  have hr0 : 0 ≤ r := Real.sqrt_nonneg ρ
  have hrsq : r ^ 2 = ρ := Real.sq_sqrt hρ0
  have hr1 : r < 1 := by nlinarith
  have hs := summable_norm_mul_pow_of_hasSum_ball (fun hz ↦ hasSum_deriv_taylorCoeff f hz) hr0 hr1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs.tendsto_atTop_zero 1 zero_lt_one
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((summable_nat_add_iff N).mpr hs)
  set u : ℝ :=
    ‖((m + N + 1 : ℕ) : ℂ) * DiskBlochSpace.taylorCoeffCLM (m + N + 1) f‖ * r ^ (m + N)
  have hu_nn : 0 ≤ u := mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)
  have hm := hN (m + N) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hu_nn] at hm
  rw [show ((m + N + 1 : ℕ) : ℝ) ^ 2 *
      ‖DiskBlochSpace.taylorCoeffCLM (m + N + 1) f‖ ^ 2 * ρ ^ (m + N) = u ^ 2 by
      dsimp [u]; rw [norm_mul, Complex.norm_natCast, ← hrsq]; ring]
  nlinarith

/-- Infinite radial Parseval inequality for `f : DiskBlochSpace` and `0 ≤ ρ < 1`:
$\sum_{k=0}^\infty (k+1)^2 |b_{k+1}|^2 \rho^k \le \frac{\beta(f)^2}{(1 - \rho)^2}$. -/
theorem tsum_sq_mul_norm_taylorCoeff_sq_mul_pow_le_seminorm (f : DiskBlochSpace) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * ‖DiskBlochSpace.taylorCoeffCLM (k + 1) f‖ ^ 2 * ρ ^ k ≤
      f.seminorm ^ 2 / (1 - ρ) ^ 2 := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  set r : ℝ := Real.sqrt ρ
  have hr0 : 0 ≤ r := Real.sqrt_nonneg ρ
  have hrsq : r ^ 2 = ρ := Real.sq_sqrt hρ0
  have hr1 : r < 1 := by nlinarith
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  set c : ℕ → ℂ := fun k ↦ ((k + 1 : ℕ) : ℂ) * DiskBlochSpace.taylorCoeffCLM (k + 1) f
  have hmem_circ : ∀ θ : AddCircle (1 : ℝ),
      (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0,
      PolydiscHardyCore.norm_circleChar, mul_one]; exact hr1
  have hpars := Complex.radialMean_two_eq_tsum_of_hasSum (g := deriv f) (c := c) hr0
    (summable_norm_mul_pow_of_hasSum_ball (fun hz ↦ hasSum_deriv_taylorCoeff f hz) hr0 hr1)
    (fun θ ↦ hasSum_deriv_taylorCoeff f (hmem_circ θ))
  have htsum_eq : (∑' k : ℕ, ‖c k‖ ^ 2 * r ^ (2 * k)) =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * ‖DiskBlochSpace.taylorCoeffCLM (k + 1) f‖ ^ 2 * ρ ^ k :=
    tsum_congr fun k ↦ by dsimp [c]; rw [norm_mul, Complex.norm_natCast, mul_pow, pow_mul, hrsq]
  rw [← htsum_eq, ← hpars, DiskHardySpace.radialMean_def]
  have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦
      ‖deriv f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (2 : ℝ) :=
    ((f.analyticOnNhd.deriv.continuousOn.comp_continuous
      (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
      hmem_circ).norm).rpow_const fun _ ↦ Or.inr zero_le_two
  refine (integral_mono (hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
      (integrable_const (f.seminorm ^ 2 / (1 - ρ) ^ 2)) fun θ ↦ ?_).trans_eq ?_
  · have hbd := f.one_sub_sq_mul_norm_deriv_le_seminorm (hmem_circ θ)
    rw [norm_mul, Complex.norm_of_nonneg hr0, PolydiscHardyCore.norm_circleChar,
      mul_one, hrsq] at hbd
    rw [Real.rpow_two, ← div_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀' h1ρ).mpr hbd) 2
  · rw [integral_const, PolydiscHardyCore.unitCircleMeasure_def, probReal_univ, one_smul]

private lemma sum_Icc_one_eq_sum_range (n : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 n, g k = ∑ m ∈ Finset.range n, g (m + 1) := by
  induction n with
  | zero => simp
  | succ m ihm => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ihm]

/-- Truncated radial Parseval inequality in terms of `f.seminorm`:
$\sum_{k=1}^n k^2 |b_k|^2 \rho^{k - 1} \le \frac{\beta(f)^2}{(1 - \rho)^2}$ for `0 ≤ ρ < 1`. -/
theorem sum_sq_mul_norm_taylorCoeff_sq_mul_pow_le_seminorm (f : DiskBlochSpace) (n : ℕ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑ k ∈ Finset.Icc 1 n,
        (k : ℝ) ^ 2 * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 * ρ ^ (k - 1) ≤
      f.seminorm ^ 2 / (1 - ρ) ^ 2 := by
  rw [sum_Icc_one_eq_sum_range n
    (fun k ↦ (k : ℝ) ^ 2 * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 * ρ ^ (k - 1))]
  exact ((summable_sq_mul_norm_taylorCoeff_sq_mul_pow f hρ0 hρ1).sum_le_tsum
    (Finset.range n) fun _ _ ↦ by positivity).trans
    (tsum_sq_mul_norm_taylorCoeff_sq_mul_pow_le_seminorm f hρ0 hρ1)

/-- Truncated radial Parseval inequality for `f : DiskBlochSpace` with `‖f‖ ≤ 1`:
$\sum_{k=1}^n k^2 |b_k|^2 \rho^{k - 1} \le \frac{1}{(1 - \rho)^2}$ for `0 ≤ ρ < 1`. -/
theorem sum_sq_mul_norm_taylorCoeff_sq_mul_pow_le {f : DiskBlochSpace} (hf : ‖f‖ ≤ 1) (n : ℕ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑ k ∈ Finset.Icc 1 n,
        (k : ℝ) ^ 2 * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 * ρ ^ (k - 1) ≤
      1 / (1 - ρ) ^ 2 := by
  have hsem : f.seminorm ≤ 1 := by linarith [f.norm_eq_norm_zero_add_seminorm, norm_nonneg (f 0)]
  exact (sum_sq_mul_norm_taylorCoeff_sq_mul_pow_le_seminorm f n hρ0 hρ1).trans
    (div_le_div_of_nonneg_right (by nlinarith [f.seminorm_nonneg]) (sq_nonneg _))

/-! ### Section 3: Wirths' Sharp $n$-th Taylor Coefficient Theorem -/

/-- Wirths' sharp seminorm coefficient estimate: for any `f : DiskBlochSpace` and `1 ≤ n`,
`‖taylorCoeffCLM n f‖ ≤ wirthsBound n * f.seminorm`. -/
theorem norm_taylorCoeff_le_wirthsBound_mul_seminorm (f : DiskBlochSpace) {n : ℕ} (hn : 1 ≤ n) :
    ‖DiskBlochSpace.taylorCoeffCLM n f‖ ≤ wirthsBound n * f.seminorm := by
  have hsingle : ∀ {ρ : ℝ}, 0 ≤ ρ → ρ < 1 →
      (n : ℝ) ^ 2 * ‖DiskBlochSpace.taylorCoeffCLM n f‖ ^ 2 * ρ ^ (n - 1) ≤
        f.seminorm ^ 2 / (1 - ρ) ^ 2 := fun {ρ} hρ0 hρ1 ↦ by
    have hterm := (summable_sq_mul_norm_taylorCoeff_sq_mul_pow f hρ0 hρ1).le_tsum (n - 1)
      fun _ _ ↦ by positivity
    rw [show n - 1 + 1 = n by omega] at hterm
    exact hterm.trans (tsum_sq_mul_norm_taylorCoeff_sq_mul_pow_le_seminorm f hρ0 hρ1)
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h0 := hsingle le_rfl zero_lt_one
    simp only [Nat.cast_one, one_pow, one_mul, Nat.sub_self, pow_zero, mul_one, sub_zero,
      div_one] at h0
    rw [wirthsBound_one, one_mul]
    nlinarith [norm_nonneg (DiskBlochSpace.taylorCoeffCLM 1 f), f.seminorm_nonneg]
  · set ρ : ℝ := wirthsRadius n ^ 2
    have hρ0 : 0 ≤ ρ := sq_nonneg _
    have hρ1 : ρ < 1 := by
      dsimp [ρ]; nlinarith [wirthsRadius_lt_one hn, (wirthsRadius_pos hn2).le]
    have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.ne'
    have hbd := hsingle hρ0 hρ1
    have hid_sq : (1 - ρ) ^ 2 * ((n : ℝ) ^ 2 * wirthsBound n ^ 2 * ρ ^ (n - 1)) = 1 := by
      dsimp [ρ]
      rw [show (1 - wirthsRadius n ^ 2) ^ 2 *
          ((n : ℝ) ^ 2 * wirthsBound n ^ 2 * (wirthsRadius n ^ 2) ^ (n - 1)) =
          ((1 - wirthsRadius n ^ 2) *
            ((n : ℝ) * wirthsBound n * wirthsRadius n ^ (n - 1))) ^ 2 by ring,
        one_sub_wirthsRadius_sq_mul_eq_one hn2, one_pow]
    have hmul : ‖DiskBlochSpace.taylorCoeffCLM n f‖ ^ 2 ≤ (wirthsBound n * f.seminorm) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hbd
        (mul_nonneg (sq_nonneg (1 - ρ)) (sq_nonneg (wirthsBound n)))
      calc ‖DiskBlochSpace.taylorCoeffCLM n f‖ ^ 2
          = ((1 - ρ) ^ 2 * ((n : ℝ) ^ 2 * wirthsBound n ^ 2 * ρ ^ (n - 1))) *
              ‖DiskBlochSpace.taylorCoeffCLM n f‖ ^ 2 := by rw [hid_sq, one_mul]
        _ = ((1 - ρ) ^ 2 * wirthsBound n ^ 2) *
              ((n : ℝ) ^ 2 * ‖DiskBlochSpace.taylorCoeffCLM n f‖ ^ 2 * ρ ^ (n - 1)) := by ring
        _ ≤ ((1 - ρ) ^ 2 * wirthsBound n ^ 2) * (f.seminorm ^ 2 / (1 - ρ) ^ 2) := h1
        _ = (wirthsBound n * f.seminorm) ^ 2 := by field_simp [h1ρ]
    nlinarith [norm_nonneg (DiskBlochSpace.taylorCoeffCLM n f),
      mul_nonneg (wirthsBound_nonneg n) f.seminorm_nonneg]

/-- Wirths' sharp Taylor coefficient estimate on the Bloch unit ball: if `‖f‖ ≤ 1` and `1 ≤ n`,
then `‖taylorCoeffCLM n f‖ ≤ wirthsBound n`. -/
theorem norm_taylorCoeff_le_wirthsBound {f : DiskBlochSpace} (hf : ‖f‖ ≤ 1) {n : ℕ}
    (hn : 1 ≤ n) :
    ‖DiskBlochSpace.taylorCoeffCLM n f‖ ≤ wirthsBound n := by
  have hsem : f.seminorm ≤ 1 := by linarith [f.norm_eq_norm_zero_add_seminorm, norm_nonneg (f 0)]
  exact (norm_taylorCoeff_le_wirthsBound_mul_seminorm f hn).trans
    ((mul_le_mul_of_nonneg_left hsem (wirthsBound_nonneg n)).trans_eq (mul_one _))

/-- Wirths' theorem: for every `1 ≤ n`, the supremum of `|b_n|` over `f ∈ B` with `f(0) = 0`
and `‖f‖ ≤ 1` equals `wirthsBound n`. -/
theorem sSup_norm_taylorCoeff_eq_wirthsBound {n : ℕ} (hn : 1 ≤ n) :
    sSup ((fun f : DiskBlochSpace ↦ ‖DiskBlochSpace.taylorCoeffCLM n f‖) ''
      {f | f 0 = 0 ∧ ‖f‖ ≤ 1}) = wirthsBound n := by
  let S : Set ℝ :=
    (fun f : DiskBlochSpace ↦ ‖DiskBlochSpace.taylorCoeffCLM n f‖) '' {f | f 0 = 0 ∧ ‖f‖ ≤ 1}
  let g : DiskBlochSpace := (wirthsBound n : ℂ) • DiskBlochSpace.monomial n
  have hg_mem : g ∈ {f : DiskBlochSpace | f 0 = 0 ∧ ‖f‖ ≤ 1} := ⟨by
    change ((wirthsBound n : ℂ) • DiskBlochSpace.monomial n) 0 = 0
    rw [DiskBlochSpace.smul_apply, DiskBlochSpace.monomial_apply_of_mem n (mem_ball_self one_pos),
      zero_pow (by omega), mul_zero], (norm_wirthsBound_smul_monomial hn).le⟩
  have hg_val : ‖DiskBlochSpace.taylorCoeffCLM n g‖ = wirthsBound n := by
    change ‖DiskBlochSpace.taylorCoeffCLM n ((wirthsBound n : ℂ) • DiskBlochSpace.monomial n)‖ = _
    rw [(DiskBlochSpace.taylorCoeffCLM n).map_smul (wirthsBound n : ℂ), smul_eq_mul,
      DiskBlochSpace.taylorCoeffCLM_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one,
      Complex.norm_of_nonneg (wirthsBound_nonneg n)]
  have hbdd : BddAbove S := ⟨wirthsBound n, by
    rintro _ ⟨f, ⟨_, hf⟩, rfl⟩; exact norm_taylorCoeff_le_wirthsBound hf hn⟩
  refine le_antisymm (csSup_le ⟨wirthsBound n, g, hg_mem, hg_val⟩ ?_)
    (le_csSup hbdd ⟨g, hg_mem, hg_val⟩)
  rintro _ ⟨f, ⟨_, hf⟩, rfl⟩
  exact norm_taylorCoeff_le_wirthsBound hf hn

/-! ### Section 4: Dirichlet Space Area Identity and Strict Inclusion $\mathcal{D} \subsetneq
\mathcal{B}$ -/

/-- Area-integral Parseval identity for `f : DiskDirichletSpace 2`:
$\int_{\mathbb{D}} |f'(z)|^2 \, \mathrm{d}A(z) = \sum_{n=0}^\infty (n+1) |b_{n+1}|^2$. -/
theorem integral_norm_deriv_sq_diskArea_eq_tsum (f : DiskDirichletSpace 2) :
    ∫ z, ‖deriv f z‖ ^ 2 ∂diskArea =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖DiskDirichletSpace.taylorCoeffCLM 2 (n + 1) f‖ ^ 2 := by
  have hmeas_eq : diskArea = diskAreaMeasure := by
    rw [Complex.diskArea_def, Complex.diskAreaMeasure_def]
  have hae : (fun z : ℂ ↦ ‖deriv f z‖ ^ 2) =ᵐ[diskAreaMeasure]
      fun z : ℂ ↦ ‖f.derivBergman z‖ ^ (2 : ℝ) := by
    filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
    rw [f.deriv_eq_derivBergman hz, Real.rpow_two]
  rw [hmeas_eq, integral_congr_ae hae, ← f.derivBergman.norm_rpow_eq_integral, Real.rpow_two,
    ← DiskBergmanSpace.tsum_norm_sq_taylorCoeffCLM f.derivBergman]
  refine tsum_congr fun n ↦ ?_
  rw [f.taylorCoeffCLM_derivBergman n, norm_mul,
    show ‖((n : ℂ) + 1)‖ = ((n + 1 : ℕ) : ℝ) by exact_mod_cast Complex.norm_natCast (n + 1),
    mul_pow]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  push_cast; field_simp [hpos.ne']

private lemma dirichlet_two_one_sub_sq_mul_norm_deriv_le (f : DiskDirichletSpace 2) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ ‖f.derivBergman‖ := by
  have hev := f.derivBergman.norm_eval_le hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  rw [f.deriv_eq_derivBergman hz]
  rwa [show -(2 / (2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one, inv_mul_eq_div,
    le_div_iff₀' h1z] at hev

/-- Continuous linear embedding $\mathcal{D} \hookrightarrow \mathcal{B}$ from
`DiskDirichletSpace 2` into `DiskBlochSpace`. -/
noncomputable def ofDirichlet : DiskDirichletSpace 2 →L[ℂ] DiskBlochSpace :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨f, f.differentiableOn, fun _ hz ↦ f.apply_of_notMem hz,
          ⟨‖f.derivBergman‖, fun _ hz ↦ dirichlet_two_one_sub_sq_mul_norm_deriv_le f hz⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    2 fun f ↦ by
      let F : DiskBlochSpace :=
        ⟨f, f.differentiableOn, fun _ hz ↦ f.apply_of_notMem hz,
          ⟨‖f.derivBergman‖, fun _ hz ↦ dirichlet_two_one_sub_sq_mul_norm_deriv_le f hz⟩⟩
      change ‖F‖ ≤ 2 * ‖f‖
      have hsem : F.seminorm ≤ ‖f.derivBergman‖ :=
        F.seminorm_le_iff.mpr fun _ hz ↦ dirichlet_two_one_sub_sq_mul_norm_deriv_le f hz
      rw [F.norm_eq_norm_zero_add_seminorm]
      change ‖f 0‖ + F.seminorm ≤ 2 * ‖f‖
      linarith [f.norm_apply_zero_le, f.norm_derivBergman_le]

/-- Definitional unfolding of `ofDirichlet` at a point `z : ℂ`. -/
theorem ofDirichlet_def (f : DiskDirichletSpace 2) (z : ℂ) : ofDirichlet f z = f z := by rfl

/-- Pointwise evaluation of `ofDirichlet f` agrees with `f`. -/
@[simp] theorem ofDirichlet_apply (f : DiskDirichletSpace 2) (z : ℂ) : ofDirichlet f z = f z := by
  rfl

/-- `ofDirichlet` preserves all Taylor coefficients at the origin. -/
@[simp] theorem taylorCoeffCLM_ofDirichlet (n : ℕ) (f : DiskDirichletSpace 2) :
    DiskBlochSpace.taylorCoeffCLM n (ofDirichlet f) =
      DiskDirichletSpace.taylorCoeffCLM 2 n f := by
  rw [DiskBlochSpace.taylorCoeffCLM_apply, DiskDirichletSpace.taylorCoeffCLM_apply]; rfl

/-- The continuous inclusion `ofDirichlet : DiskDirichletSpace 2 →L[ℂ] DiskBlochSpace` is
injective. -/
theorem ofDirichlet_injective : Function.Injective ofDirichlet :=
  fun _ _ hfg ↦ DiskDirichletSpace.ext fun z _ ↦ DFunLike.congr_fun hfg z

private lemma taylorCoeffCLM_negLogOneSub_succ (m : ℕ) :
    DiskBlochSpace.taylorCoeffCLM (m + 1) DiskBlochSpace.negLogOneSub =
      ((m + 1 : ℕ) : ℂ)⁻¹ := by
  have hderiv_eq : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      deriv DiskBlochSpace.negLogOneSub z = (1 - z)⁻¹ := fun {z} hz ↦ by
    have hev : (DiskBlochSpace.negLogOneSub : ℂ → ℂ) =ᶠ[𝓝 z] fun w ↦ -Complex.log (1 - w) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz,
        fun _ hw ↦ DiskBlochSpace.negLogOneSub_apply_of_mem hw⟩
    rw [hev.deriv_eq]
    have hslit : 1 - z ∈ slitPlane := Or.inl (by
      simp only [sub_re, one_re]; linarith [mem_ball_zero_iff.mp hz, Complex.re_le_norm z])
    simpa [Function.comp_def] using
      ((Complex.hasDerivAt_log hslit).comp z ((hasDerivAt_id z).const_sub 1)).fun_neg.deriv
  have hdm0 := eq_zero_of_hasSum_pow_zero
    (d := fun k ↦ ((k + 1 : ℕ) : ℂ) *
      DiskBlochSpace.taylorCoeffCLM (k + 1) DiskBlochSpace.negLogOneSub - 1)
    (fun {z} hz ↦ by
      have h1 := hasSum_deriv_taylorCoeff DiskBlochSpace.negLogOneSub hz
      rw [hderiv_eq hz] at h1
      have h2 : HasSum (fun k : ℕ ↦ (1 : ℂ) * z ^ k) ((1 - z)⁻¹) := by
        simpa using hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hz)
      simpa [sub_mul] using h1.sub h2) m
  exact eq_inv_of_mul_eq_one_right (sub_eq_zero.mp hdm0)

/-- The Bloch function $-\log(1 - z)$ (`DiskBlochSpace.negLogOneSub`) has infinite area
functional $\sum_{k=0}^\infty k |b_k|^2 = +\infty$. -/
theorem not_summable_mul_norm_taylorCoeff_sq_negLogOneSub :
    ¬ Summable fun k : ℕ ↦
      (k : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM k DiskBlochSpace.negLogOneSub‖ ^ 2 := by
  intro hs
  have hs1 := (summable_nat_add_iff 1).mpr hs
  have hcongr : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) *
        ‖DiskBlochSpace.taylorCoeffCLM (m + 1) DiskBlochSpace.negLogOneSub‖ ^ 2) =
      fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹ := by
    ext m; rw [taylorCoeffCLM_negLogOneSub_succ m, norm_inv, Complex.norm_natCast]
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    field_simp [hpos.ne']
  rw [hcongr] at hs1
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hs1)

/-- Strictness of the inclusion $\mathcal{D} \subsetneq \mathcal{B}$: `ofDirichlet` is not
surjective (witnessed by `DiskBlochSpace.negLogOneSub`). -/
theorem not_surjective_ofDirichlet : ¬ Function.Surjective ofDirichlet := by
  intro hsurj
  obtain ⟨f, hf⟩ := hsurj DiskBlochSpace.negLogOneSub
  have hsum_dir : Summable fun m : ℕ ↦
      ((m + 1 : ℕ) : ℝ) *
        ‖DiskBlochSpace.taylorCoeffCLM (m + 1) DiskBlochSpace.negLogOneSub‖ ^ 2 := by
    refine (DiskBergmanSpace.summable_norm_sq_taylorCoeffCLM f.derivBergman).congr fun m ↦ ?_
    rw [← hf, taylorCoeffCLM_ofDirichlet, f.taylorCoeffCLM_derivBergman m, norm_mul,
      show ‖((m : ℂ) + 1)‖ = ((m + 1 : ℕ) : ℝ) by exact_mod_cast Complex.norm_natCast (m + 1),
      mul_pow]
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    push_cast; field_simp [hpos.ne']
  exact not_summable_mul_norm_taylorCoeff_sq_negLogOneSub ((summable_nat_add_iff 1).mp hsum_dir)

/-! ### Section 5: Truncated Area Functionals, Taylor Polynomials, and Kayumov's Bound -/

/-- The $n$-th truncated area functional $\Phi_n(f) = \sum_{k=1}^n k |b_k|^2$ on
`DiskBlochSpace`. -/
noncomputable def truncatedArea (n : ℕ) (f : DiskBlochSpace) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2

/-- The generalized $t$-weighted truncated area functional
$\Phi_n^t(f) = \sum_{k=1}^n k^t |b_k|^2$ on `DiskBlochSpace`. -/
noncomputable def weightedTruncatedArea (t : ℝ) (n : ℕ) (f : DiskBlochSpace) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ t * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2

/-- The $n$-th homogeneous Taylor polynomial $p_n(z) = \sum_{k=1}^n b_k z^k$ of `f : DiskBlochSpace`
(omitting the constant term $b_0$), viewed as an element of `DiskBlochSpace`. -/
noncomputable def taylorPoly (n : ℕ) (f : DiskBlochSpace) : DiskBlochSpace :=
  ∑ k ∈ Finset.Icc 1 n, DiskBlochSpace.taylorCoeffCLM k f • DiskBlochSpace.monomial k

/-- Definitional unfolding of `truncatedArea`. -/
theorem truncatedArea_def (n : ℕ) (f : DiskBlochSpace) :
    truncatedArea n f =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 := by rfl

/-- Definitional unfolding of `weightedTruncatedArea`. -/
theorem weightedTruncatedArea_def (t : ℝ) (n : ℕ) (f : DiskBlochSpace) :
    weightedTruncatedArea t n f =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ t * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 := by rfl

/-- Definitional unfolding of `taylorPoly`. -/
theorem taylorPoly_def (n : ℕ) (f : DiskBlochSpace) :
    taylorPoly n f =
      ∑ k ∈ Finset.Icc 1 n, DiskBlochSpace.taylorCoeffCLM k f • DiskBlochSpace.monomial k := by
  rfl

/-- At weight `t = 1`, `weightedTruncatedArea 1 n f` coincides with `truncatedArea n f`. -/
@[simp] theorem weightedTruncatedArea_one (n : ℕ) (f : DiskBlochSpace) :
    weightedTruncatedArea 1 n f = truncatedArea n f := by
  simp [weightedTruncatedArea_def, truncatedArea_def]

/-- At order `0`, `truncatedArea 0 f = 0`. -/
@[simp] theorem truncatedArea_zero (f : DiskBlochSpace) : truncatedArea 0 f = 0 := by
  simp [truncatedArea_def]

/-- Step recurrence for `truncatedArea (n + 1) f`. -/
theorem truncatedArea_succ (n : ℕ) (f : DiskBlochSpace) :
    truncatedArea (n + 1) f =
      truncatedArea n f +
        ((n + 1 : ℕ) : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM (n + 1) f‖ ^ 2 := by
  rw [truncatedArea_def, truncatedArea_def, Finset.sum_Icc_succ_top (by omega)]

/-- Quadratic homogeneity of `truncatedArea` under complex scalar multiplication. -/
@[simp] theorem truncatedArea_smul (n : ℕ) (c : ℂ) (f : DiskBlochSpace) :
    truncatedArea n (c • f) = ‖c‖ ^ 2 * truncatedArea n f := by
  rw [truncatedArea_def, truncatedArea_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(DiskBlochSpace.taylorCoeffCLM k).map_smul c f, smul_eq_mul, norm_mul, mul_pow]; ring

/-- Quadratic homogeneity of `weightedTruncatedArea` under complex scalar multiplication. -/
@[simp] theorem weightedTruncatedArea_smul (t : ℝ) (n : ℕ) (c : ℂ) (f : DiskBlochSpace) :
    weightedTruncatedArea t n (c • f) = ‖c‖ ^ 2 * weightedTruncatedArea t n f := by
  rw [weightedTruncatedArea_def, weightedTruncatedArea_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(DiskBlochSpace.taylorCoeffCLM k).map_smul c f, smul_eq_mul, norm_mul, mul_pow]; ring

/-- Nonnegativity of `truncatedArea n f`. -/
theorem truncatedArea_nonneg (n : ℕ) (f : DiskBlochSpace) : 0 ≤ truncatedArea n f :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Nonnegativity of `weightedTruncatedArea t n f`. -/
theorem weightedTruncatedArea_nonneg (t : ℝ) (n : ℕ) (f : DiskBlochSpace) :
    0 ≤ weightedTruncatedArea t n f :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) t) (sq_nonneg _)

/-- Evaluation of `truncatedArea n` on `DiskBlochSpace.monomial m`. -/
@[simp] theorem truncatedArea_monomial (n m : ℕ) :
    truncatedArea n (DiskBlochSpace.monomial m) = if 1 ≤ m ∧ m ≤ n then (m : ℝ) else 0 := by
  rw [truncatedArea_def]
  have hcongr : ∑ k ∈ Finset.Icc 1 n,
        (k : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM k (DiskBlochSpace.monomial m)‖ ^ 2 =
      ∑ k ∈ Finset.Icc 1 n, if k = m then (m : ℝ) else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [DiskBlochSpace.taylorCoeffCLM_monomial]; split_ifs with hkm <;> simp [hkm]
  rw [hcongr, Finset.sum_ite_eq' (Finset.Icc 1 n) m (fun _ ↦ (m : ℝ))]; simp only [Finset.mem_Icc]

/-- Evaluation of `weightedTruncatedArea t n` on `DiskBlochSpace.monomial m`. -/
@[simp] theorem weightedTruncatedArea_monomial (t : ℝ) (n m : ℕ) :
    weightedTruncatedArea t n (DiskBlochSpace.monomial m) =
      if 1 ≤ m ∧ m ≤ n then (m : ℝ) ^ t else 0 := by
  rw [weightedTruncatedArea_def]
  have hcongr : ∑ k ∈ Finset.Icc 1 n,
        (k : ℝ) ^ t * ‖DiskBlochSpace.taylorCoeffCLM k (DiskBlochSpace.monomial m)‖ ^ 2 =
      ∑ k ∈ Finset.Icc 1 n, if k = m then (m : ℝ) ^ t else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [DiskBlochSpace.taylorCoeffCLM_monomial]; split_ifs with hkm <;> simp [hkm]
  rw [hcongr, Finset.sum_ite_eq' (Finset.Icc 1 n) m (fun _ ↦ (m : ℝ) ^ t)]
  simp only [Finset.mem_Icc]

private lemma bloch_sum_apply (s : Finset ℕ) (g : ℕ → DiskBlochSpace) (z : ℂ) :
    (∑ k ∈ s, g k) z = ∑ k ∈ s, g k z := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, DiskBlochSpace.add_apply, ih]

/-- The truncated Taylor polynomial `taylorPoly n f` vanishes at the origin. -/
@[simp] theorem taylorPoly_zero_apply (n : ℕ) (f : DiskBlochSpace) : taylorPoly n f 0 = 0 := by
  rw [taylorPoly_def, bloch_sum_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [DiskBlochSpace.smul_apply, DiskBlochSpace.monomial_apply_of_mem k (mem_ball_self one_pos),
    zero_pow (by omega), mul_zero]

/-- Pointwise evaluation of `taylorPoly n f` on `Metric.ball (0 : ℂ) 1`. -/
theorem taylorPoly_apply_of_mem (n : ℕ) (f : DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    taylorPoly n f z = ∑ k ∈ Finset.Icc 1 n, DiskBlochSpace.taylorCoeffCLM k f * z ^ k := by
  rw [taylorPoly_def, bloch_sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [DiskBlochSpace.smul_apply, DiskBlochSpace.monomial_apply_of_mem k hz]

/-- Taylor coefficients of `taylorPoly n f`: preserved for `1 ≤ k ≤ n` and `0` otherwise. -/
@[simp] theorem taylorCoeffCLM_taylorPoly (k n : ℕ) (f : DiskBlochSpace) :
    DiskBlochSpace.taylorCoeffCLM k (taylorPoly n f) =
      if 1 ≤ k ∧ k ≤ n then DiskBlochSpace.taylorCoeffCLM k f else 0 := by
  rw [taylorPoly_def, map_sum]
  have hcongr : ∑ j ∈ Finset.Icc 1 n,
        DiskBlochSpace.taylorCoeffCLM k
          (DiskBlochSpace.taylorCoeffCLM j f • DiskBlochSpace.monomial j) =
      ∑ j ∈ Finset.Icc 1 n, if j = k then DiskBlochSpace.taylorCoeffCLM k f else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(DiskBlochSpace.taylorCoeffCLM k).map_smul, smul_eq_mul,
      DiskBlochSpace.taylorCoeffCLM_monomial]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [hcongr, Finset.sum_ite_eq' (Finset.Icc 1 n) k (fun _ ↦ DiskBlochSpace.taylorCoeffCLM k f)]
  simp only [Finset.mem_Icc]

/-- `taylorPoly n f` has the same `truncatedArea n` as `f`. -/
@[simp] theorem truncatedArea_taylorPoly (n : ℕ) (f : DiskBlochSpace) :
    truncatedArea n (taylorPoly n f) = truncatedArea n f := by
  rw [truncatedArea_def, truncatedArea_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [taylorCoeffCLM_taylorPoly, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- `taylorPoly n f` has the same `weightedTruncatedArea t n` as `f`. -/
@[simp] theorem weightedTruncatedArea_taylorPoly (t : ℝ) (n : ℕ) (f : DiskBlochSpace) :
    weightedTruncatedArea t n (taylorPoly n f) = weightedTruncatedArea t n f := by
  rw [weightedTruncatedArea_def, weightedTruncatedArea_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [taylorCoeffCLM_taylorPoly, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- Uniform boundedness of each truncated area functional $\Phi_n(f) \le C_n \|f\|_{\mathcal{B}}^2$
with a positive constant $C_n > 0$ independent of $f$. -/
theorem truncatedArea_le_const_mul_norm_sq (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : DiskBlochSpace, truncatedArea n f ≤ C * ‖f‖ ^ 2 := by
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * wirthsBound k ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨1 + ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * wirthsBound k ^ 2, by linarith, fun f ↦ ?_⟩
  have hsem : f.seminorm ≤ ‖f‖ := by
    rw [f.norm_eq_norm_zero_add_seminorm]; linarith [norm_nonneg (f 0)]
  calc truncatedArea n f
      ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (wirthsBound k * ‖f‖) ^ 2 := by
        rw [truncatedArea_def]; refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hbd := (norm_taylorCoeff_le_wirthsBound_mul_seminorm f hk.1).trans
          (mul_le_mul_of_nonneg_left hsem (wirthsBound_nonneg k))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbd 2) (by positivity)
    _ = (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * wirthsBound k ^ 2) * ‖f‖ ^ 2 := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (1 + ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * wirthsBound k ^ 2) * ‖f‖ ^ 2 := by
        nlinarith [sq_nonneg ‖f‖]

private noncomputable def kayumovWeight (n k : ℕ) : ℝ :=
  let ρ : ℝ := ((n : ℝ) - 1) / ((n : ℝ) + 1)
  (k : ℝ) ^ 2 * ρ ^ (k - 1) / ((n : ℝ) * ρ ^ (n - 1))

private lemma kayumovWeight_self {n : ℕ} (hn2 : 2 ≤ n) : kayumovWeight n n = (n : ℝ) := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hρ_pos : (0 : ℝ) < ((n : ℝ) - 1) / ((n : ℝ) + 1) := div_pos (by linarith) (by linarith)
  dsimp [kayumovWeight]
  field_simp [mul_ne_zero (by linarith : (n : ℝ) ≠ 0) (pow_pos hρ_pos _).ne']

private lemma kayumovWeight_pos {n : ℕ} (hn2 : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    0 < kayumovWeight n k := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hρ_pos : (0 : ℝ) < ((n : ℝ) - 1) / ((n : ℝ) + 1) := div_pos (by linarith) (by linarith)
  exact div_pos (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hk)) (pow_pos hρ_pos _))
    (mul_pos (by linarith) (pow_pos hρ_pos _))

private lemma kayumovWeight_gt {n k : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) (hk1 : 1 ≤ k)
    (hkn : k < n) : (k : ℝ) < kayumovWeight n k := by
  dsimp [kayumovWeight]; interval_cases n <;> interval_cases k <;> norm_num

private lemma kayumov_parseval_decomp {n : ℕ} (hn2 : 2 ≤ n) {f : DiskBlochSpace}
    (hf : ‖f‖ ≤ 1) (hf0 : f 0 = 0) :
    Summable (fun j : ℕ ↦
      kayumovWeight n (j + n + 1) * ‖DiskBlochSpace.taylorCoeffCLM (j + n + 1) f‖ ^ 2) ∧
      (∑ k ∈ Finset.Icc 1 n, kayumovWeight n k * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2) +
        (∑' j : ℕ,
          kayumovWeight n (j + n + 1) * ‖DiskBlochSpace.taylorCoeffCLM (j + n + 1) f‖ ^ 2) ≤
        (n : ℝ) * wirthsBound n ^ 2 := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set ρ : ℝ := ((n : ℝ) - 1) / ((n : ℝ) + 1)
  have hρ_eq : ρ = wirthsRadius n ^ 2 := (wirthsRadius_sq (by omega)).symm
  have hρ_pos : 0 < ρ := div_pos (by linarith) (by linarith)
  have hρ_lt : ρ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hsem : f.seminorm ≤ 1 := by
    rw [f.norm_eq_norm_zero_add_seminorm, hf0, norm_zero, zero_add] at hf; exact hf
  have hden_pos : 0 < (n : ℝ) * ρ ^ (n - 1) := mul_pos hn_pos (pow_pos hρ_pos _)
  have hs_base := summable_sq_mul_norm_taylorCoeff_sq_mul_pow f hρ_pos.le hρ_lt
  have hs_w : Summable fun m : ℕ ↦
      kayumovWeight n (m + 1) * ‖DiskBlochSpace.taylorCoeffCLM (m + 1) f‖ ^ 2 :=
    (hs_base.mul_left ((n : ℝ) * ρ ^ (n - 1))⁻¹).congr fun m ↦ by dsimp [kayumovWeight, ρ]; ring
  refine ⟨((summable_nat_add_iff n).mpr hs_w).congr fun j ↦ by simp [Nat.add_assoc], ?_⟩
  rw [sum_Icc_one_eq_sum_range n _,
    show (∑ m ∈ Finset.range n,
          kayumovWeight n (m + 1) * ‖DiskBlochSpace.taylorCoeffCLM (m + 1) f‖ ^ 2) +
        (∑' j : ℕ,
          kayumovWeight n (j + n + 1) * ‖DiskBlochSpace.taylorCoeffCLM (j + n + 1) f‖ ^ 2) =
        ∑' m : ℕ, kayumovWeight n (m + 1) * ‖DiskBlochSpace.taylorCoeffCLM (m + 1) f‖ ^ 2 by
      simpa [Nat.add_assoc] using hs_w.sum_add_tsum_nat_add n,
    show (∑' m : ℕ, kayumovWeight n (m + 1) * ‖DiskBlochSpace.taylorCoeffCLM (m + 1) f‖ ^ 2) =
        ((n : ℝ) * ρ ^ (n - 1))⁻¹ * ∑' m : ℕ,
          ((m + 1 : ℕ) : ℝ) ^ 2 * ‖DiskBlochSpace.taylorCoeffCLM (m + 1) f‖ ^ 2 * ρ ^ m by
      rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by dsimp [kayumovWeight, ρ]; ring]
  have hbd := (tsum_sq_mul_norm_taylorCoeff_sq_mul_pow_le_seminorm f hρ_pos.le hρ_lt).trans
    (div_le_div_of_nonneg_right (by nlinarith [f.seminorm_nonneg] : f.seminorm ^ 2 ≤ 1)
      (sq_nonneg _))
  have hid_sq : (1 - ρ) ^ 2 * ((n : ℝ) ^ 2 * wirthsBound n ^ 2 * ρ ^ (n - 1)) = 1 := by
    rw [hρ_eq, show (1 - wirthsRadius n ^ 2) ^ 2 *
        ((n : ℝ) ^ 2 * wirthsBound n ^ 2 * (wirthsRadius n ^ 2) ^ (n - 1)) =
        ((1 - wirthsRadius n ^ 2) *
          ((n : ℝ) * wirthsBound n * wirthsRadius n ^ (n - 1))) ^ 2 by ring,
      one_sub_wirthsRadius_sq_mul_eq_one hn2, one_pow]
  refine (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hden_pos.le)).trans_eq ?_
  field_simp [hden_pos.ne', sub_ne_zero.mpr hρ_lt.ne']; linarith [hid_sq]

/-- Kayumov's sharp truncated area inequality for `2 ≤ n ≤ 5`: for every `f : DiskBlochSpace`
with `‖f‖ ≤ 1` and `f 0 = 0`, $\Phi_n(f) \le n B_n^2$. -/
theorem truncatedArea_le_of_le_five {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {f : DiskBlochSpace}
    (hf : ‖f‖ ≤ 1) (hf0 : f 0 = 0) :
    truncatedArea n f ≤ (n : ℝ) * wirthsBound n ^ 2 := by
  obtain ⟨_, hdecomp⟩ := kayumov_parseval_decomp hn2 hf hf0
  have htail_nn : 0 ≤ ∑' j : ℕ,
      kayumovWeight n (j + n + 1) * ‖DiskBlochSpace.taylorCoeffCLM (j + n + 1) f‖ ^ 2 :=
    tsum_nonneg fun j ↦ mul_nonneg (kayumovWeight_pos hn2 (by omega)).le (sq_nonneg _)
  have hfin_le : truncatedArea n f ≤
      ∑ k ∈ Finset.Icc 1 n, kayumovWeight n k * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 := by
    rw [truncatedArea_def]; refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rcases eq_or_lt_of_le hk.2 with hkn_eq | hkn
    · subst hkn_eq; rw [kayumovWeight_self hn2]
    · exact mul_le_mul_of_nonneg_right (kayumovWeight_gt hn2 hn5 hk.1 hkn).le (sq_nonneg _)
  linarith

/-- Equality characterization in Kayumov's bound for `2 ≤ n ≤ 5`: under `‖f‖ ≤ 1` and `f 0 = 0`,
`truncatedArea n f = n * wirthsBound n ^ 2` holds if and only if `f = c • monomial n` for some
`c : ℂ` with `‖c‖ = wirthsBound n`. -/
theorem truncatedArea_eq_iff_of_le_five {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5)
    {f : DiskBlochSpace} (hf : ‖f‖ ≤ 1) (hf0 : f 0 = 0) :
    truncatedArea n f = (n : ℝ) * wirthsBound n ^ 2 ↔
      ∃ c : ℂ, ‖c‖ = wirthsBound n ∧ f = c • DiskBlochSpace.monomial n := by
  constructor
  · intro heq
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨hs_tail, hdecomp⟩ := kayumov_parseval_decomp hn2 hf hf0
    have hterm_nn : ∀ k ∈ Finset.Icc 1 n,
        0 ≤ (kayumovWeight n k - (k : ℝ)) * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 :=
      fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rcases eq_or_lt_of_le hk.2 with hkn_eq | hkn
        · subst hkn_eq; rw [kayumovWeight_self hn2, sub_self, zero_mul]
        · exact mul_nonneg (sub_nonneg.mpr (kayumovWeight_gt hn2 hn5 hk.1 hkn).le) (sq_nonneg _)
    have hdiff_nn := Finset.sum_nonneg hterm_nn
    have hdiff_eq : ∑ k ∈ Finset.Icc 1 n,
          (kayumovWeight n k - (k : ℝ)) * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 =
        (∑ k ∈ Finset.Icc 1 n, kayumovWeight n k * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2) -
          truncatedArea n f := by
      rw [truncatedArea_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have htail_term_nn : ∀ j : ℕ, 0 ≤
        kayumovWeight n (j + n + 1) * ‖DiskBlochSpace.taylorCoeffCLM (j + n + 1) f‖ ^ 2 :=
      fun j ↦ mul_nonneg (kayumovWeight_pos hn2 (by omega)).le (sq_nonneg _)
    have htail_nn : 0 ≤ ∑' j : ℕ,
        kayumovWeight n (j + n + 1) * ‖DiskBlochSpace.taylorCoeffCLM (j + n + 1) f‖ ^ 2 :=
      tsum_nonneg htail_term_nn
    have hdiff_zero : ∑ k ∈ Finset.Icc 1 n,
        (kayumovWeight n k - (k : ℝ)) * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 = 0 := by linarith
    have htail_zero : ∑' j : ℕ,
        kayumovWeight n (j + n + 1) * ‖DiskBlochSpace.taylorCoeffCLM (j + n + 1) f‖ ^ 2 = 0 := by
      linarith
    have hlow_zero : ∀ {k : ℕ}, 1 ≤ k → k < n → DiskBlochSpace.taylorCoeffCLM k f = 0 :=
      fun {k} hk1 hkn ↦ by
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff_zero k
          (Finset.mem_Icc.mpr ⟨hk1, hkn.le⟩)
        have hw_pos : 0 < kayumovWeight n k - (k : ℝ) :=
          sub_pos.mpr (kayumovWeight_gt hn2 hn5 hk1 hkn)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hw_pos.ne'))
    have hhigh_zero : ∀ j : ℕ, DiskBlochSpace.taylorCoeffCLM (j + n + 1) f = 0 := fun j ↦ by
      have hj_le := htail_zero ▸ hs_tail.le_tsum j fun i _ ↦ htail_term_nn i
      by_contra hne
      exact not_lt_of_ge hj_le (mul_pos (kayumovWeight_pos hn2 (by omega))
        (sq_pos_of_pos (norm_pos_iff.mpr hne)))
    let c : ℂ := DiskBlochSpace.taylorCoeffCLM n f
    have hf_eq : f = c • DiskBlochSpace.monomial n := by
      refine DiskBlochSpace.ext_of_taylorCoeffCLM_eq fun k ↦ ?_
      rw [(DiskBlochSpace.taylorCoeffCLM k).map_smul c, smul_eq_mul,
        DiskBlochSpace.taylorCoeffCLM_monomial]
      split_ifs with hkn
      · subst hkn; simp [c]
      · rw [mul_zero]
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simpa using hf0
        · rcases lt_trichotomy k n with hlt | hEq | hgt
          · exact hlow_zero hk_pos hlt
          · exact absurd hEq hkn
          · rw [show k = (k - n - 1) + n + 1 by omega]; exact hhigh_zero (k - n - 1)
    refine ⟨c, ?_, hf_eq⟩
    rw [hf_eq, truncatedArea_smul, truncatedArea_monomial,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, le_rfl⟩ h] at heq
    have hsq_eq : ‖c‖ ^ 2 = wirthsBound n ^ 2 := sub_eq_zero.mp
      ((mul_eq_zero.mp (by linarith : (n : ℝ) * (‖c‖ ^ 2 - wirthsBound n ^ 2) = 0)).resolve_left
        hn_pos.ne')
    nlinarith [norm_nonneg c, wirthsBound_nonneg n]
  · rintro ⟨c, hc_norm, rfl⟩
    rw [truncatedArea_smul, hc_norm, truncatedArea_monomial,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, le_rfl⟩ h, mul_comm]

/-! ### Section 6: Extremal Problem, Montel Compactness, Unit Norm, and Rotation Invariance -/

/-- Membership in the origin-normalized closed unit ball of the Bloch space:
`f 0 = 0` and `‖f‖ ≤ 1`. -/
def IsNormalizedBlochBall (f : DiskBlochSpace) : Prop := f 0 = 0 ∧ ‖f‖ ≤ 1

/-- Definitional unfolding of `IsNormalizedBlochBall`. -/
theorem isNormalizedBlochBall_def (f : DiskBlochSpace) :
    IsNormalizedBlochBall f = (f 0 = 0 ∧ ‖f‖ ≤ 1) := by rfl

/-- Logical equivalence unfolding `IsNormalizedBlochBall`. -/
@[simp] theorem isNormalizedBlochBall_iff {f : DiskBlochSpace} :
    IsNormalizedBlochBall f ↔ f 0 = 0 ∧ ‖f‖ ≤ 1 := Iff.rfl

/-- Supremum $M_n = \sup\{\Phi_n(f) : f(0) = 0, \, \|f\|_{\mathcal{B}} \le 1\}$ of the $n$-th
truncated area functional over the normalized Bloch unit ball. -/
noncomputable def maxTruncatedArea (n : ℕ) : ℝ :=
  sSup (truncatedArea n '' {f | IsNormalizedBlochBall f})

/-- Definitional unfolding of `maxTruncatedArea`. -/
theorem maxTruncatedArea_def (n : ℕ) :
    maxTruncatedArea n = sSup (truncatedArea n '' {f | IsNormalizedBlochBall f}) := by rfl

/-- Predicate stating that `f` is an extremal function for `maxTruncatedArea n` on the normalized
Bloch unit ball. -/
def IsExtremalTruncatedArea (n : ℕ) (f : DiskBlochSpace) : Prop :=
  IsNormalizedBlochBall f ∧ truncatedArea n f = maxTruncatedArea n

/-- Definitional unfolding of `IsExtremalTruncatedArea`. -/
theorem isExtremalTruncatedArea_def (n : ℕ) (f : DiskBlochSpace) :
    IsExtremalTruncatedArea n f =
      (IsNormalizedBlochBall f ∧ truncatedArea n f = maxTruncatedArea n) := by rfl

/-- Logical equivalence unfolding `IsExtremalTruncatedArea`. -/
@[simp] theorem isExtremalTruncatedArea_iff {n : ℕ} {f : DiskBlochSpace} :
    IsExtremalTruncatedArea n f ↔
      IsNormalizedBlochBall f ∧ truncatedArea n f = maxTruncatedArea n := Iff.rfl

/-- Normal-family sequential compactness of the normalized Bloch unit ball: every sequence in
`{f : DiskBlochSpace | IsNormalizedBlochBall f}` admits a subsequence whose Taylor coefficients
converge pointwise to those of some `F` in `{f : DiskBlochSpace | IsNormalizedBlochBall f}`. -/
theorem exists_bloch_subseq_limit (u : ℕ → DiskBlochSpace)
    (hu : ∀ m, IsNormalizedBlochBall (u m)) :
    ∃ (φ : ℕ → ℕ) (F : DiskBlochSpace),
      StrictMono φ ∧ IsNormalizedBlochBall F ∧
        ∀ k : ℕ, Tendsto (fun m ↦ DiskBlochSpace.taylorCoeffCLM k (u (φ m))) atTop
          (𝓝 (DiskBlochSpace.taylorCoeffCLM k F)) := by
  have hloc_bdd : TauCeti.IsLocallyBoundedOn (fun m (z : ℂ) ↦ u m z) (ball (0 : ℂ) 1) := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K hKsub hKcomp
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ _ hz ↦ False.elim hz⟩
    · obtain ⟨z₀, hz₀, hmax⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
      have hR1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hKsub hz₀)
      set C : ℝ := 1 + (1 / 2 : ℝ) * Real.log ((1 + ‖z₀‖) / (1 - ‖z₀‖))
      have hC_nn : 0 ≤ C := by
        dsimp [C]; linarith [Real.log_nonneg ((one_le_div (by linarith)).mpr
          (by linarith [norm_nonneg z₀] : 1 - ‖z₀‖ ≤ 1 + ‖z₀‖))]
      exact ⟨C, fun m z hz ↦ ((u m).norm_apply_le_of_mem_closedBall hR1
        (mem_closedBall_zero_iff.mpr (hmax hz))).trans
        ((mul_le_mul_of_nonneg_left (hu m).2 hC_nn).trans_eq (mul_one _))⟩
  obtain ⟨φ, g, hφ, hg_diff, hconv⟩ :=
    TauCeti.montel isOpen_ball (fun m ↦ (u m).differentiableOn) hloc_bdd
  have hg0 : g 0 = 0 := by
    have ht0 := hconv.tendsto_at (mem_ball_self one_pos)
    rw [show (fun m ↦ u (φ m) 0) = fun _ ↦ (0 : ℂ) from funext fun m ↦ (hu (φ m)).1] at ht0
    exact tendsto_nhds_unique ht0 tendsto_const_nhds
  have hg_wt : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv g z‖ ≤ 1 := fun z hz ↦ by
    have hd_lim := (hconv.deriv
      (Eventually.of_forall fun m ↦ (u (φ m)).differentiableOn) isOpen_ball).tendsto_at hz
    exact le_of_tendsto' (tendsto_const_nhds.mul hd_lim.norm) fun m ↦
      ((u (φ m)).one_sub_sq_mul_norm_deriv_le hz).trans (hu (φ m)).2
  let F : DiskBlochSpace :=
    DiskBlochSpace.mkOfDifferentiableOn g hg_diff (satisfiesBlochBound_iff.mpr ⟨1, hg_wt⟩)
  have hF0 : F 0 = 0 :=
    (DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ (mem_ball_self one_pos)).trans hg0
  have hF_norm : ‖F‖ ≤ 1 := by
    rw [F.norm_le_iff, hF0, norm_zero, sub_zero]
    exact fun z hz ↦ (DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hz).symm ▸ hg_wt z hz
  refine ⟨φ, F, hφ, ⟨hF0, hF_norm⟩, fun k ↦ ?_⟩
  have hsub_sph : sphere (0 : ℂ) (1 / 2) ⊆ ball (0 : ℂ) 1 :=
    sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
  have hunif_sph : TendstoUniformlyOn (fun m z ↦ u (φ m) z) g atTop (sphere (0 : ℂ) (1 / 2)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hconv _ hsub_sph
      (isCompact_sphere 0 (1 / 2))
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / ((2 : ℝ) ^ k + 1)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_sph δ hδ_pos] with m hm
  rw [dist_eq_norm, ← map_sub]
  set H : DiskBlochSpace := u (φ m) - F
  have hH_diff : DiffContOnCl ℂ (H : ℂ → ℂ) (ball (0 : ℂ) (1 / 2)) :=
    (H.differentiableOn.mono (closedBall_subset_ball (by norm_num))).diffContOnCl_ball subset_rfl
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (R := 1 / 2)
    (C := δ) (by norm_num) hH_diff fun w hw ↦ by
      have hdist := hm w hw
      rw [dist_eq_norm, norm_sub_rev] at hdist
      rw [DiskBlochSpace.sub_apply,
        show F w = g w from DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ (hsub_sph hw)]
      exact hdist.le
  rw [DiskBlochSpace.taylorCoeffCLM_apply, norm_mul, norm_inv, Complex.norm_natCast]
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k H 0‖
      ≤ (k.factorial : ℝ)⁻¹ * (k.factorial * δ / (1 / 2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hfac.le)
    _ = (2 : ℝ) ^ k * δ := by rw [one_div, inv_pow, div_inv_eq_mul]; field_simp [hfac.ne']
    _ < ((2 : ℝ) ^ k + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ_pos
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma bddAbove_truncatedArea_normalizedBlochBall (n : ℕ) :
    BddAbove (truncatedArea n '' {f | IsNormalizedBlochBall f}) := by
  obtain ⟨C, hC_pos, hC⟩ := truncatedArea_le_const_mul_norm_sq n
  refine ⟨C, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ (hC f).trans
    ((mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg f, hf.2]) hC_pos.le).trans_eq
      (mul_one _))⟩

/-- Every function in the normalized Bloch unit ball satisfies
`truncatedArea n f ≤ maxTruncatedArea n`. -/
theorem truncatedArea_le_maxTruncatedArea {n : ℕ} {f : DiskBlochSpace}
    (hf : IsNormalizedBlochBall f) :
    truncatedArea n f ≤ maxTruncatedArea n :=
  le_csSup (bddAbove_truncatedArea_normalizedBlochBall n) ⟨f, hf, rfl⟩

private lemma tendsto_finset_sum_real (s : Finset ℕ) (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (ha : ∀ k ∈ s, Tendsto (fun m ↦ a k m) atTop (𝓝 (b k))) :
    Tendsto (fun m ↦ ∑ k ∈ s, a k m) atTop (𝓝 (∑ k ∈ s, b k)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hks ih =>
    simp only [Finset.sum_insert hks]
    exact (ha k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))

/-- Existence of an extremal function attaining $M_n$ on the normalized Bloch unit ball for every
`n : ℕ`. -/
theorem exists_isExtremalTruncatedArea (n : ℕ) :
    ∃ F : DiskBlochSpace, IsExtremalTruncatedArea n F := by
  set S : Set ℝ := truncatedArea n '' {f | IsNormalizedBlochBall f}
  have hS_ne : S.Nonempty := ⟨truncatedArea n 0, 0, ⟨rfl, by simp⟩, rfl⟩
  have hex_seq : ∀ m : ℕ, ∃ f : DiskBlochSpace, IsNormalizedBlochBall f ∧
      maxTruncatedArea n - ((m : ℝ) + 1)⁻¹ < truncatedArea n f := fun m ↦ by
    have hlt : maxTruncatedArea n - ((m : ℝ) + 1)⁻¹ < sSup S := by
      rw [← maxTruncatedArea_def]; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    obtain ⟨_, ⟨f, hf, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact ⟨f, hf, hy⟩
  choose u hu_ball hu_gt using hex_seq
  obtain ⟨φ, F, hφ, hF_ball, hF_coeff⟩ := exists_bloch_subseq_limit u hu_ball
  have hF_lim : Tendsto (fun m ↦ truncatedArea n (u (φ m))) atTop (𝓝 (truncatedArea n F)) := by
    simp only [truncatedArea_def]
    exact tendsto_finset_sum_real _ _ _ fun k _ ↦
      tendsto_const_nhds.mul (((hF_coeff k).norm).pow 2)
  have hinv_lim : Tendsto (fun m : ℕ ↦ maxTruncatedArea n - ((φ m : ℝ) + 1)⁻¹) atTop
      (𝓝 (maxTruncatedArea n)) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((φ m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h1
  have hM_lim : Tendsto (fun m ↦ truncatedArea n (u (φ m))) atTop (𝓝 (maxTruncatedArea n)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hinv_lim tendsto_const_nhds
      (fun m ↦ (hu_gt (φ m)).le) (fun m ↦ truncatedArea_le_maxTruncatedArea (hu_ball (φ m)))
  exact ⟨F, hF_ball, tendsto_nhds_unique hF_lim hM_lim⟩

/-- Monomial lower bound $n B_n^2 \le M_n$ for `1 ≤ n`. -/
theorem mul_wirthsBound_sq_le_maxTruncatedArea {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * wirthsBound n ^ 2 ≤ maxTruncatedArea n := by
  let g : DiskBlochSpace := (wirthsBound n : ℂ) • DiskBlochSpace.monomial n
  have hg_ball : IsNormalizedBlochBall g := ⟨by
    change ((wirthsBound n : ℂ) • DiskBlochSpace.monomial n) 0 = 0
    rw [DiskBlochSpace.smul_apply, DiskBlochSpace.monomial_apply_of_mem n (mem_ball_self one_pos),
      zero_pow (by omega), mul_zero], (norm_wirthsBound_smul_monomial hn).le⟩
  have hg_val : truncatedArea n g = (n : ℝ) * wirthsBound n ^ 2 := by
    change truncatedArea n ((wirthsBound n : ℂ) • DiskBlochSpace.monomial n) = _
    rw [truncatedArea_smul, Complex.norm_of_nonneg (wirthsBound_nonneg n),
      truncatedArea_monomial, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn, le_rfl⟩ h, mul_comm]
  exact hg_val ▸ truncatedArea_le_maxTruncatedArea hg_ball

/-- At `n = 0`, `maxTruncatedArea 0 = 0`. -/
@[simp] theorem maxTruncatedArea_zero : maxTruncatedArea 0 = 0 := by
  obtain ⟨F, _, hF_eq⟩ := exists_isExtremalTruncatedArea 0; rw [← hF_eq, truncatedArea_zero]

/-- At `n = 1`, `maxTruncatedArea 1 = 1`. -/
@[simp] theorem maxTruncatedArea_one : maxTruncatedArea 1 = 1 := by
  obtain ⟨F, hF_ball, hF_eq⟩ := exists_isExtremalTruncatedArea 1
  refine le_antisymm ?_ (by simpa using mul_wirthsBound_sq_le_maxTruncatedArea le_rfl)
  rw [← hF_eq, truncatedArea_def, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul]
  have hbd := norm_taylorCoeff_le_wirthsBound hF_ball.2 le_rfl
  rw [wirthsBound_one] at hbd
  nlinarith [norm_nonneg (DiskBlochSpace.taylorCoeffCLM 1 F)]

/-- Exact value $M_n = n B_n^2$ for `2 ≤ n ≤ 5` (Kayumov's theorem). -/
theorem maxTruncatedArea_eq_of_le_five {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    maxTruncatedArea n = (n : ℝ) * wirthsBound n ^ 2 := by
  obtain ⟨F, hF_ball, hF_eq⟩ := exists_isExtremalTruncatedArea n
  exact le_antisymm (hF_eq ▸ truncatedArea_le_of_le_five hn2 hn5 hF_ball.2 hF_ball.1)
    (mul_wirthsBound_sq_le_maxTruncatedArea (by omega))

/-- Every extremal function `F` for `maxTruncatedArea n` (`1 ≤ n`) has unit Bloch norm
`‖F‖ = 1`. -/
theorem norm_eq_one_of_isExtremalTruncatedArea {n : ℕ} {F : DiskBlochSpace} (hn : 1 ≤ n)
    (hF : IsExtremalTruncatedArea n F) : ‖F‖ = 1 := by
  rcases hF with ⟨⟨hF0, hF_le⟩, hF_max⟩
  rcases eq_or_lt_of_le hF_le with hEq | hlt
  · exact hEq
  · exfalso
    have hM_pos : 0 < maxTruncatedArea n :=
      (mul_pos (Nat.cast_pos.mpr (by omega)) (sq_pos_of_pos (wirthsBound_pos hn))).trans_le
        (mul_wirthsBound_sq_le_maxTruncatedArea hn)
    have hF_pos_area : 0 < truncatedArea n F := hF_max.symm ▸ hM_pos
    have hF_ne : F ≠ 0 := by rintro rfl; simp [truncatedArea_def] at hF_pos_area
    have hF_norm_pos : 0 < ‖F‖ := norm_pos_iff.mpr hF_ne
    let G : DiskBlochSpace := ((‖F‖ : ℂ)⁻¹) • F
    have hG_ball : IsNormalizedBlochBall G := ⟨by
      change (((‖F‖ : ℂ)⁻¹) • F) 0 = 0; rw [DiskBlochSpace.smul_apply, hF0, mul_zero], by
      change ‖((‖F‖ : ℂ)⁻¹) • F‖ ≤ 1
      rw [norm_smul, norm_inv, Complex.norm_of_nonneg hF_norm_pos.le,
        inv_mul_cancel₀ hF_norm_pos.ne']⟩
    have hG_area : truncatedArea n G = (‖F‖⁻¹) ^ 2 * truncatedArea n F := by
      change truncatedArea n (((‖F‖ : ℂ)⁻¹) • F) = _
      rw [truncatedArea_smul, norm_inv, Complex.norm_of_nonneg hF_norm_pos.le]
    have h1 : 1 < ‖F‖⁻¹ := (one_lt_inv₀ hF_norm_pos).mpr hlt
    have hinv_gt : 1 < (‖F‖⁻¹) ^ 2 := by nlinarith
    exact not_le_of_gt (by rw [hG_area, ← hF_max]; nlinarith :
      maxTruncatedArea n < truncatedArea n G) (truncatedArea_le_maxTruncatedArea hG_ball)

private lemma hasDerivAt_rotate_aux (w : ℂ) (f : DiskBlochSpace) {z : ℂ} (hw : ‖w‖ = 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun u : ℂ ↦ f (w * u)) (deriv f (w * z) * w) z := by
  have hwz : w * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hw, one_mul]; exact mem_ball_zero_iff.mp hz
  exact (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hwz)).hasDerivAt.comp z
    (by simpa using (hasDerivAt_id z).const_mul w)

private lemma rotate_weight_le_seminorm (w : ℂ) (hw : ‖w‖ = 1) (f : DiskBlochSpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv (fun u : ℂ ↦ f (w * u)) z‖ ≤ f.seminorm := by
  have hwz : w * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hw, one_mul]; exact mem_ball_zero_iff.mp hz
  rw [(hasDerivAt_rotate_aux w f hw hz).deriv, norm_mul, hw, mul_one,
    show ‖z‖ = ‖w * z‖ by rw [norm_mul, hw, one_mul]]
  exact f.one_sub_sq_mul_norm_deriv_le_seminorm hwz

private lemma differentiableOn_rotate_aux (w : ℂ) (hw : ‖w‖ = 1) (f : DiskBlochSpace) :
    DifferentiableOn ℂ (fun u : ℂ ↦ f (w * u)) (ball (0 : ℂ) 1) :=
  fun _ hz ↦ (hasDerivAt_rotate_aux w f hw hz).differentiableAt.differentiableWithinAt

/-- Rotation operator $f_w(z) = f(w z)$ on `DiskBlochSpace` for unimodular `w : ℂ` (`‖w‖ = 1`). -/
noncomputable def rotateBloch (w : ℂ) (hw : ‖w‖ = 1) (f : DiskBlochSpace) : DiskBlochSpace :=
  DiskBlochSpace.mkOfDifferentiableOn (fun u : ℂ ↦ f (w * u)) (differentiableOn_rotate_aux w hw f)
    (satisfiesBlochBound_iff.mpr ⟨f.seminorm, fun _ hz ↦ rotate_weight_le_seminorm w hw f hz⟩)

/-- Definitional unfolding of `rotateBloch`. -/
theorem rotateBloch_def (w : ℂ) (hw : ‖w‖ = 1) (f : DiskBlochSpace) (z : ℂ) :
    rotateBloch w hw f z =
      by classical exact if z ∈ ball (0 : ℂ) 1 then f (w * z) else 0 := by rfl

/-- Pointwise evaluation of `rotateBloch w hw f` on `Metric.ball (0 : ℂ) 1`. -/
@[simp] theorem rotateBloch_apply_of_mem (w : ℂ) (hw : ‖w‖ = 1) (f : DiskBlochSpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : rotateBloch w hw f z = f (w * z) :=
  DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz

/-- Rotation preserves the value at the origin. -/
theorem rotateBloch_zero_apply (w : ℂ) (hw : ‖w‖ = 1) (f : DiskBlochSpace) :
    rotateBloch w hw f 0 = f 0 := by
  rw [rotateBloch_apply_of_mem w hw f (mem_ball_self one_pos), mul_zero]

private lemma seminorm_rotateBloch_le (w : ℂ) (hw : ‖w‖ = 1) (f : DiskBlochSpace) :
    (rotateBloch w hw f).seminorm ≤ f.seminorm :=
  (DiskBlochSpace.seminorm_le_iff _).mpr fun _ hz ↦ by
    rw [rotateBloch, DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hz]
    exact rotate_weight_le_seminorm w hw f hz

/-- Rotation preserves the Bloch seminorm. -/
@[simp] theorem seminorm_rotateBloch (w : ℂ) (hw : ‖w‖ = 1) (f : DiskBlochSpace) :
    (rotateBloch w hw f).seminorm = f.seminorm := by
  have hsw : ‖star w‖ = 1 := by rw [norm_star, hw]
  have hinv : rotateBloch (star w) hsw (rotateBloch w hw f) = f :=
    DiskBlochSpace.ext_on_ball fun z hz ↦ by
      have hswz : star w * z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, hsw, one_mul]; exact mem_ball_zero_iff.mp hz
      rw [rotateBloch_apply_of_mem _ hsw _ hz, rotateBloch_apply_of_mem _ hw _ hswz, ← mul_assoc]
      simp [Complex.mul_conj', hw]
  refine le_antisymm (seminorm_rotateBloch_le w hw f) ?_
  calc f.seminorm = (rotateBloch (star w) hsw (rotateBloch w hw f)).seminorm := by rw [hinv]
    _ ≤ (rotateBloch w hw f).seminorm := seminorm_rotateBloch_le (star w) hsw _

/-- Rotation preserves the Bloch norm. -/
@[simp] theorem norm_rotateBloch (w : ℂ) (hw : ‖w‖ = 1) (f : DiskBlochSpace) :
    ‖rotateBloch w hw f‖ = ‖f‖ := by
  rw [DiskBlochSpace.norm_eq_norm_zero_add_seminorm,
    DiskBlochSpace.norm_eq_norm_zero_add_seminorm, rotateBloch_zero_apply, seminorm_rotateBloch]

/-- Action of `rotateBloch w hw` on the `k`-th Taylor coefficient:
`taylorCoeffCLM k (rotateBloch w hw f) = w ^ k * taylorCoeffCLM k f`. -/
@[simp] theorem taylorCoeffCLM_rotateBloch (w : ℂ) (hw : ‖w‖ = 1) (f : DiskBlochSpace) (k : ℕ) :
    DiskBlochSpace.taylorCoeffCLM k (rotateBloch w hw f) =
      w ^ k * DiskBlochSpace.taylorCoeffCLM k f := by
  refine sub_eq_zero.mp <| eq_zero_of_hasSum_pow_zero
    (d := fun m ↦ DiskBlochSpace.taylorCoeffCLM m (rotateBloch w hw f) -
      w ^ m * DiskBlochSpace.taylorCoeffCLM m f) (fun {z} hz ↦ ?_) k
  have hwz : w * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hw, one_mul]; exact mem_ball_zero_iff.mp hz
  have h1 := (rotateBloch w hw f).hasSum_taylorCoeffCLM_mul_pow hz
  rw [rotateBloch_apply_of_mem w hw f hz] at h1
  have h2 : HasSum (fun m : ℕ ↦ (w ^ m * DiskBlochSpace.taylorCoeffCLM m f) * z ^ m) (f (w * z)) :=
    (f.hasSum_taylorCoeffCLM_mul_pow hwz).congr_fun fun m ↦ by rw [mul_pow]; ring
  simpa [sub_mul] using h1.sub h2

/-- Rotation invariance of `truncatedArea`. -/
@[simp] theorem truncatedArea_rotateBloch (w : ℂ) (hw : ‖w‖ = 1) (n : ℕ) (f : DiskBlochSpace) :
    truncatedArea n (rotateBloch w hw f) = truncatedArea n f := by
  rw [truncatedArea_def, truncatedArea_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [taylorCoeffCLM_rotateBloch, norm_mul, norm_pow, hw, one_pow, one_mul]

/-- Rotation invariance of `weightedTruncatedArea`. -/
@[simp] theorem weightedTruncatedArea_rotateBloch (w : ℂ) (hw : ‖w‖ = 1) (t : ℝ) (n : ℕ)
    (f : DiskBlochSpace) :
    weightedTruncatedArea t n (rotateBloch w hw f) = weightedTruncatedArea t n f := by
  rw [weightedTruncatedArea_def, weightedTruncatedArea_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [taylorCoeffCLM_rotateBloch, norm_mul, norm_pow, hw, one_pow, one_mul]

/-- Rotation preserves extremality for `maxTruncatedArea n`. -/
theorem isExtremalTruncatedArea_rotateBloch {w : ℂ} (hw : ‖w‖ = 1) {n : ℕ} {f : DiskBlochSpace}
    (hf : IsExtremalTruncatedArea n f) :
    IsExtremalTruncatedArea n (rotateBloch w hw f) := by
  rcases hf with ⟨⟨hf0, hfnorm⟩, hfmax⟩
  exact ⟨⟨by rw [rotateBloch_zero_apply, hf0], by rw [norm_rotateBloch]; exact hfnorm⟩,
    by rw [truncatedArea_rotateBloch, hfmax]⟩

end Papers.arxiv_2208_10626
