module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bobkov, Gennadiy Chistyakov,
   Friedrich Götze, "Richter's local limit theorem, its refinement, and related results",
   arXiv:2208.09534 (arXiv:2208.09534v2), https://arxiv.org/abs/2208.09534, DOI:
   https://doi.org/10.1007/s10986-023-09598-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09534.CumulantAndSaddlePoint

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# Cramér's Series and Taylor Expansions Around the Saddle Point

This module formalizes the middle part of Section 5 ("Saddle Point and Taylor Expansions", lines
1098–1257) of S. G. Bobkov, G. P. Chistyakov, and F. Götze, *Richter's local limit theorem, its
refinement, and related results* (`arXiv:2208.09534v2`), under standard Lean axioms.

We prove the leading-cumulant asymptotic expansions for $K(z)$, $K'(z)$, $K''(z)$, and the saddle
point $z_0(\tau)$ (`Equation (5.7)`–`(5.9)`), establish the Taylor series expansion of
$K(z) - \tau z$ around $z_0(\tau)$ (`Equation (5.10)`) and of $K(z_0(\tau)) - \tau z_0(\tau)$
(`Equation (5.11)`), define Cramér's series $\lambda(\tau)$ (`cramerSeries`) via
iterated divided
differences of $\psi(\tau) = K(z_0(\tau)) - \tau z_0(\tau) + \tau^2 / 2$
(`cramerPsi`), prove holomorphy of $\lambda$ on $|\tau| \le \alpha^3 / 32$
(`Proposition 5.3`) and its power-series expansion (`Definition 5.4`), deduce the leading-cumulant
expansion (5.13), and establish the quantitative Cauchy bound $|\lambda(\tau)| \le 700\,\alpha^{-3}$
on $|\tau| \le \alpha^3 / 64$ (`Proposition 5.5`).

## Main declarations

- `isBigO_complexCGF_sub_cumulant`,
  `isBigO_deriv_complexCGF_sub_cumulant`,
  `isBigO_iteratedDeriv_two_complexCGF_sub_cumulant`,
  `isBigO_saddlePoint_sub_cumulant`: leading-cumulant asymptotic expansions
  (5.7)–(5.9).
- `hasSum_complexCGF_sub_saddlePoint`,
  `hasSum_complexCGF_saddlePoint_sub_mul`: Taylor expansions (5.10)–(5.11) around
  the saddle point.
- `cramerPsi`, `cramerSeries`,
  `analyticOnNhd_cramerSeries_closedBall`,
  `hasSum_cramerSeries`,
  `isBigO_cramerSeries_sub_cumulant`,
  `norm_iteratedDeriv_two_saddlePoint_le`,
  `norm_cramerPsi_le`,
  `norm_cramerSeries_le`: Cramér's series $\lambda(\tau)$, analyticity,
  leading-cumulant asymptotics (5.13), and the quantitative bound
  $\|\lambda(\tau)\| \le 700\,\alpha^{-3}$ on $\|\tau\| \le \alpha^3 / 64$.

## Source correspondence

- `main.tex`, Section 5 (lines 1098–1257):
  - Leading-cumulant Taylor expansions and Equations (5.7)–(5.12) (lines 1098–1180):
    `isBigO_complexCGF_sub_cumulant`,
    `isBigO_deriv_complexCGF_sub_cumulant`,
    `isBigO_iteratedDeriv_two_complexCGF_sub_cumulant`,
    `isBigO_saddlePoint_sub_cumulant`,
    `hasSum_complexCGF_sub_saddlePoint`,
    `hasSum_complexCGF_saddlePoint_sub_mul`,
    `complexCGF_saddlePoint_sub_mul_eq`.
  - Proposition 5.3, Definition 5.4, and Proposition 5.5 (lines 1185–1257):
    `cramerPsi`,
    `cramerSeries`,
    `analyticOnNhd_cramerSeries_closedBall`,
    `isBigO_cramerSeries_sub_cumulant`,
    `hasSum_cramerSeries`,
    `norm_iteratedDeriv_two_saddlePoint_le`,
    `norm_cramerPsi_le`,
    `norm_cramerSeries_le`.

## Formalization Notes

- On line 1219 in the proof of Proposition 5.5, Cauchy's second-derivative integral writes prefactor
  $4 / (2 \pi i)$ in place of $2! / (2 \pi i) = 2 / (2 \pi i)$, yielding $2^{12} \alpha^{-3}$ in
  (5.15) instead of the sharp $2^9 \alpha^{-3}$; because this overestimates the upper bound, the
  stated inequality $|\lambda(\tau)| \le 700\,\alpha^{-3}$ remains valid as stated.
-/

@[expose] public section

open Asymptotics Complex Filter Function MeasureTheory Metric Real Set
open scoped ENNReal NNReal Nat ProbabilityTheory Topology

namespace Papers.arxiv_2208_09534

open ProbabilityTheory

/-! ### Private analytic and power-series helpers -/

section AnalyticHelpers

private lemma exists_ball_analyticOnNhd_of_closedBall {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R)) :
    ∃ R' > R, AnalyticOnNhd ℂ f (Metric.ball c R') := by
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_closedBall c R).exists_thickening_subset_open (isOpen_analyticAt ℂ f) hf
  refine ⟨R + δ, by linarith, fun w hw ↦ hthick ?_⟩
  rw [Metric.mem_ball] at hw
  rw [Metric.mem_thickening_iff]
  by_cases hle : dist w c ≤ R
  · exact ⟨w, hle, by simpa using hδ⟩
  · push Not at hle
    have hdist_pos : 0 < dist w c := lt_of_le_of_lt hR hle
    refine ⟨c + ((R / dist w c : ℝ) : ℂ) * (w - c), ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hR hdist_pos.le), ← dist_eq_norm,
        div_mul_cancel₀ _ hdist_pos.ne']
    · have hsub : w - (c + ((R / dist w c : ℝ) : ℂ) * (w - c)) =
          ((1 - R / dist w c : ℝ) : ℂ) * (w - c) := by push_cast; ring
      have hpos1 : 0 ≤ 1 - R / dist w c := sub_nonneg.mpr (div_le_one_of_le₀ hle.le hdist_pos.le)
      rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos1,
        ← dist_eq_norm, sub_mul, one_mul, div_mul_cancel₀ _ hdist_pos.ne']
      linarith

private lemma hasSum_and_summable_taylor_of_analyticOnNhd_closedBall {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R)) {z : ℂ}
    (hz : z ∈ Metric.closedBall c R) :
    Summable (fun k : ℕ ↦ ‖iteratedDeriv k f c / (k.factorial : ℂ) * (z - c) ^ k‖) ∧
      HasSum (fun k : ℕ ↦ iteratedDeriv k f c / (k.factorial : ℂ) * (z - c) ^ k) (f z) := by
  obtain ⟨R', hRR', hball⟩ := exists_ball_analyticOnNhd_of_closedBall hR hf
  have hzb : z ∈ Metric.ball c R' := Metric.closedBall_subset_ball hRR' hz
  have hsum_raw := Complex.hasSum_taylorSeries_on_ball hball.differentiableOn hzb
  have hsum : HasSum (fun k : ℕ ↦ iteratedDeriv k f c / (k.factorial : ℂ) * (z - c) ^ k) (f z) := by
    refine hsum_raw.congr_fun fun k ↦ ?_
    simp only [smul_eq_mul]
    ring
  set r := (R + R') / 2
  have hrR : R < r := by dsimp only [r]; linarith
  have hrR' : r < R' := by dsimp only [r]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt hR hrR
  have hsub_r : Metric.closedBall c r ⊆ Metric.ball c R' := Metric.closedBall_subset_ball hrR'
  have hcont_sp : ContinuousOn (fun w ↦ ‖f w‖) (Metric.sphere c r) :=
    continuous_norm.comp_continuousOn ((hball.mono hsub_r).continuousOn.mono
      Metric.sphere_subset_closedBall)
  obtain ⟨M, hM⟩ := (isCompact_sphere c r).bddAbove_image hcont_sp
  have hM_sp : ∀ w ∈ Metric.sphere c r, ‖f w‖ ≤ max M 0 := fun w hw ↦
    (hM ⟨w, hw, rfl⟩).trans (le_max_left M 0)
  have hdcc : DiffContOnCl ℂ f (Metric.ball c r) :=
    ((hball.mono hsub_r).differentiableOn.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  have hzc : ‖z - c‖ ≤ R := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
  have hq0 : 0 ≤ R / r := div_nonneg hR hr_pos.le
  have hq1 : R / r < 1 := (div_lt_one hr_pos).mpr hrR
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left (max M 0)), hsum⟩
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr_pos hdcc hM_sp
  have hkf_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow]
  calc ‖iteratedDeriv k f c‖ / (k.factorial : ℝ) * ‖z - c‖ ^ k
      ≤ ((k.factorial : ℝ) * max M 0 / r ^ k) / (k.factorial : ℝ) * R ^ k := by
        gcongr
    _ = max M 0 * (R / r) ^ k := by
        simp only [r, div_pow]; field_simp [hkf_pos.ne', (by linarith : R + R' ≠ 0)]

private lemma isBigO_norm_pow_of_natCast_le_analyticOrderAt {f : ℂ → ℂ} {n : ℕ}
    (hf : AnalyticAt ℂ f 0) (hn : (n : ℕ∞) ≤ analyticOrderAt f 0) :
    f =O[𝓝 0] fun z : ℂ ↦ ‖z‖ ^ n := by
  obtain ⟨g, hg, hfg⟩ := (natCast_le_analyticOrderAt hf).mp hn
  have hgO : g =O[𝓝 0] fun _ : ℂ ↦ (1 : ℝ) := hg.continuousAt.norm.isBoundedUnder_le.isBigO_const
    (one_ne_zero : (1 : ℝ) ≠ 0)
  have hpow : (fun z : ℂ ↦ z ^ n) =O[𝓝 0] fun z : ℂ ↦ ‖z‖ ^ n :=
    Asymptotics.isBigO_of_le _ fun z ↦ by simp
  refine ((hpow.mul hgO).congr' ?_ (Eventually.of_forall fun z ↦ by simp)).trans
    (Asymptotics.isBigO_refl _ _)
  filter_upwards [hfg] with z hz
  simp only [sub_zero, smul_eq_mul] at hz
  exact hz.symm

end AnalyticHelpers

/-! ### Leading-cumulant expansions and Taylor series around the saddle point -/

section LeadingCumulantAndTaylor

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {α : ℝ}

/-- Leading-cumulant Taylor expansion of `complexCGF X μ` at zero: if $m \ge 3$ and
$\gamma_k = 0$ for $3 \le k < m$, then
$K(z) - \left(\frac{1}{2} z^2 + \frac{\gamma_m}{m!} z^m\right) = O(\|z\|^{m+1})$ as $z \to 0$. -/
theorem isBigO_complexCGF_sub_cumulant (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {m : ℕ} (hm : 3 ≤ m)
    (hzero : ∀ k, 3 ≤ k → k < m → cumulant X k μ = 0) :
    (fun z : ℂ ↦ complexCGF X μ z -
      (z ^ 2 / 2 + (cumulant X m μ : ℂ) / (m.factorial : ℂ) * z ^ m)) =O[𝓝 0]
      (fun z : ℂ ↦ ‖z‖ ^ (m + 1)) := by
  have h0 := zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint
  have hA := analyticAt_complexCGF_zero h0
  let P : ℂ → ℂ := fun z ↦ z ^ 2 / 2 + (cumulant X m μ : ℂ) / (m.factorial : ℂ) * z ^ m
  have hAP : AnalyticAt ℂ P 0 := by fun_prop
  have hord : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z ↦ complexCGF X μ z - P z) 0 := by
    change ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (complexCGF X μ - P) 0
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hA.sub hAP)]
    intro i hi
    change iteratedDeriv i (fun z ↦ complexCGF X μ z - P z) 0 = 0
    rw [iteratedDeriv_fun_sub hA.contDiffAt hAP.contDiffAt,
      iteratedDeriv_complexCGF_zero_eq_cumulant h0 i]
    have hPi : iteratedDeriv i P 0 =
        (if i = 2 then 1 else 0) +
          (if i = m then (cumulant X m μ : ℂ) else 0) := by
      dsimp only [P]
      rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_div_const,
        iteratedDeriv_fun_pow_zero, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      split_ifs with h2 hm_eq
      · exfalso; omega
      · norm_num
      · have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        simp [hmf]
      · simp
    rw [hPi]
    rcases eq_or_ne i 0 with rfl | hi0
    · have h0m : (0 : ℕ) ≠ m := by omega
      simp [h0m]
    · rcases eq_or_ne i 1 with rfl | hi1
      · have h1m : (1 : ℕ) ≠ m := by omega
        simp [cumulant_one_of_integral_eq_zero hX hα hint hmean, h1m]
      · rcases eq_or_ne i 2 with rfl | hi2
        · have h2m : (2 : ℕ) ≠ m := by omega
          simp [cumulant_two_of_integral_sq_eq_one hX hα hint hmean hsq, h2m]
        · rcases eq_or_ne i m with rfl | him
          · have h2m : i ≠ 2 := by omega
            simp [h2m]
          · have hi3 : 3 ≤ i := by omega
            have him' : i < m := by omega
            simp [hzero i hi3 him', hi2, him]
  exact isBigO_norm_pow_of_natCast_le_analyticOrderAt (hA.sub hAP) hord

/-- **Equation (5.7)**: if $m \ge 3$ and $\gamma_k = 0$ for $3 \le k < m$, then
$K'(z) - \left(z + \frac{\gamma_m}{(m-1)!} z^{m-1}\right) = O(\|z\|^m)$ as $z \to 0$. -/
theorem isBigO_deriv_complexCGF_sub_cumulant (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {m : ℕ} (hm : 3 ≤ m)
    (hzero : ∀ k, 3 ≤ k → k < m → cumulant X k μ = 0) :
    (fun z : ℂ ↦ deriv (complexCGF X μ) z -
      (z + (cumulant X m μ : ℂ) / ((m - 1).factorial : ℂ) * z ^ (m - 1))) =O[𝓝 0]
      (fun z : ℂ ↦ ‖z‖ ^ m) := by
  have h0 := zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint
  have hA := (analyticAt_complexCGF_zero h0).deriv
  let P : ℂ → ℂ := fun z ↦ z + (cumulant X m μ : ℂ) / ((m - 1).factorial : ℂ) * z ^ (m - 1)
  have hAP : AnalyticAt ℂ P 0 := by fun_prop
  have hord : (m : ℕ∞) ≤ analyticOrderAt (fun z ↦ deriv (complexCGF X μ) z - P z) 0 := by
    change (m : ℕ∞) ≤ analyticOrderAt (deriv (complexCGF X μ) - P) 0
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hA.sub hAP)]
    intro i hi
    change iteratedDeriv i (fun z ↦ deriv (complexCGF X μ) z - P z) 0 = 0
    rw [iteratedDeriv_fun_sub hA.contDiffAt hAP.contDiffAt, ← iteratedDeriv_succ',
      iteratedDeriv_complexCGF_zero_eq_cumulant h0]
    have hPi : iteratedDeriv i P 0 =
        (if i = 1 then 1 else 0) +
          (if i = m - 1 then (cumulant X m μ : ℂ) else 0) := by
      dsimp only [P]
      rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_fun_id_zero,
        iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      split_ifs with h1 hm1
      · exfalso; omega
      · simp
      · have hmf : ((m - 1).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))
        simp [hmf]
      · simp
    rw [hPi]
    rcases eq_or_ne i 0 with rfl | hi0
    · have hm1_ne : 0 ≠ m - 1 := by omega
      simp [cumulant_one_of_integral_eq_zero hX hα hint hmean, hm1_ne]
    · rcases eq_or_ne i 1 with rfl | hi1
      · have hm1_ne : 1 ≠ m - 1 := by omega
        simp [cumulant_two_of_integral_sq_eq_one hX hα hint hmean hsq, hm1_ne]
      · rcases eq_or_ne i (m - 1) with hi_m1 | him1
        · rw [hi_m1, show m - 1 + 1 = m by omega]
          have h1m : m - 1 ≠ 1 := by omega
          simp [h1m]
        · have hi3 : 3 ≤ i + 1 := by omega
          have him : i + 1 < m := by omega
          simp [hzero (i + 1) hi3 him, hi1, him1]
  exact isBigO_norm_pow_of_natCast_le_analyticOrderAt (hA.sub hAP) hord

/-- **Equation (5.8)**: if $m \ge 3$ and $\gamma_k = 0$ for $3 \le k < m$, then
$K''(z) - \left(1 + \frac{\gamma_m}{(m-2)!} z^{m-2}\right) = O(\|z\|^{m-1})$ as $z \to 0$. -/
theorem isBigO_iteratedDeriv_two_complexCGF_sub_cumulant (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {m : ℕ} (hm : 3 ≤ m)
    (hzero : ∀ k, 3 ≤ k → k < m → cumulant X k μ = 0) :
    (fun z : ℂ ↦ iteratedDeriv 2 (complexCGF X μ) z -
      (1 + (cumulant X m μ : ℂ) / ((m - 2).factorial : ℂ) * z ^ (m - 2))) =O[𝓝 0]
      (fun z : ℂ ↦ ‖z‖ ^ (m - 1)) := by
  have h0 := zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint
  have hA : AnalyticAt ℂ (iteratedDeriv 2 (complexCGF X μ)) 0 := by
    rw [iteratedDeriv_eq_iterate]; exact (analyticAt_complexCGF_zero h0).iterated_deriv 2
  let P : ℂ → ℂ := fun z ↦ 1 + (cumulant X m μ : ℂ) / ((m - 2).factorial : ℂ) * z ^ (m - 2)
  have hAP : AnalyticAt ℂ P 0 := by fun_prop
  have hord : ((m - 1 : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z ↦ iteratedDeriv 2 (complexCGF X μ) z - P z) 0 := by
    change ((m - 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (iteratedDeriv 2 (complexCGF X μ) - P) 0
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hA.sub hAP)]
    intro i hi
    change iteratedDeriv i (fun z ↦ iteratedDeriv 2 (complexCGF X μ) z - P z) 0 = 0
    rw [iteratedDeriv_fun_sub hA.contDiffAt hAP.contDiffAt]
    have hd2i : iteratedDeriv i (iteratedDeriv 2 (complexCGF X μ)) 0 =
        (cumulant X (i + 2) μ : ℂ) := by
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
        ← iteratedDeriv_eq_iterate, iteratedDeriv_complexCGF_zero_eq_cumulant h0]
    have hPi : iteratedDeriv i P 0 =
        (if i = 0 then 1 else 0) +
          (if i = m - 2 then (cumulant X m μ : ℂ) else 0) := by
      dsimp only [P]
      rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const,
        iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      split_ifs with h0i hm2
      · exfalso; omega
      · simp
      · have hmf : ((m - 2).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 2))
        simp [hmf]
      · simp
    rw [hd2i, hPi]
    rcases eq_or_ne i 0 with rfl | hi0
    · have hm2_ne : 0 ≠ m - 2 := by omega
      simp [cumulant_two_of_integral_sq_eq_one hX hα hint hmean hsq, hm2_ne]
    · rcases eq_or_ne i (m - 2) with hi_m2 | him2
      · rw [hi_m2, show m - 2 + 2 = m by omega]
        have hm2_ne : m - 2 ≠ 0 := by omega
        simp [hm2_ne]
      · have hi3 : 3 ≤ i + 2 := by omega
        have him : i + 2 < m := by omega
        simp [hzero (i + 2) hi3 him, hi0, him2]
  exact isBigO_norm_pow_of_natCast_le_analyticOrderAt (hA.sub hAP) hord

/-- **Equation (5.9)**: if $m \ge 3$ and $\gamma_k = 0$ for $3 \le k < m$, then
$z_0(\tau) - \left(\tau - \frac{\gamma_m}{(m-1)!} \tau^{m-1}\right) = O(\|\tau\|^m)$ as
$\tau \to 0$. -/
theorem isBigO_saddlePoint_sub_cumulant (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {m : ℕ} (hm : 3 ≤ m)
    (hzero : ∀ k, 3 ≤ k → k < m → cumulant X k μ = 0) :
    (fun τ : ℂ ↦ saddlePoint X μ τ -
      (τ - (cumulant X m μ : ℂ) / ((m - 1).factorial : ℂ) * τ ^ (m - 1))) =O[𝓝 0]
      (fun τ : ℂ ↦ ‖τ‖ ^ m) := by
  have hz₀_tend : Tendsto (saddlePoint X μ) (𝓝 0) (𝓝 0) := by
    have hc := (analyticOnNhd_saddlePoint_closedBall hX hα hint hbound hmean hsq 0
      (Metric.mem_closedBall_self (by positivity))).continuousAt
    simpa [saddlePoint_zero hX hα hint hmean hsq] using hc.tendsto
  have hz₀_O : saddlePoint X μ =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ := by
    refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (by positivity : 0 < α ^ 3 / 32)] with τ hτ
    rw [Metric.mem_closedBall, dist_zero_right] at hτ
    simpa using (norm_saddlePoint_le_two_mul_norm hX hα hint hbound hmean hsq hτ).1
  have hpow_m : (fun τ : ℂ ↦ ‖saddlePoint X μ τ‖ ^ m) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ m := by
    simpa only [norm_pow, norm_norm] using hz₀_O.norm_left.pow m
  have h1 : (fun τ : ℂ ↦ deriv (complexCGF X μ) (saddlePoint X μ τ) -
      (saddlePoint X μ τ +
        (cumulant X m μ : ℂ) / ((m - 1).factorial : ℂ) * saddlePoint X μ τ ^ (m - 1))) =O[𝓝 0]
      fun τ : ℂ ↦ ‖τ‖ ^ m :=
    ((isBigO_deriv_complexCGF_sub_cumulant hX hα hint hmean hsq hm hzero).comp_tendsto
      hz₀_tend).trans hpow_m
  have h2 : (fun τ : ℂ ↦ τ - (saddlePoint X μ τ +
      (cumulant X m μ : ℂ) / ((m - 1).factorial : ℂ) * saddlePoint X μ τ ^ (m - 1))) =O[𝓝 0]
      fun τ : ℂ ↦ ‖τ‖ ^ m := by
    refine h1.congr' ?_ EventuallyEq.rfl
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (by positivity : 0 < α ^ 3 / 32)] with τ hτ
    rw [Metric.mem_closedBall, dist_zero_right] at hτ
    rw [deriv_complexCGF_saddlePoint hX hα hint hbound hmean hsq hτ]
  have hz_diff_O2 : (fun τ : ℂ ↦ saddlePoint X μ τ - τ) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ 2 := by
    have h3 : (fun τ : ℂ ↦ deriv (complexCGF X μ) (saddlePoint X μ τ) -
        (saddlePoint X μ τ +
          (cumulant X 3 μ : ℂ) / (2 : ℂ) * saddlePoint X μ τ ^ 2)) =O[𝓝 0]
        fun τ : ℂ ↦ ‖τ‖ ^ 3 := by
      have hk := (isBigO_deriv_complexCGF_sub_cumulant hX hα hint hmean hsq (m := 3) le_rfl
        fun k hk3 hklt ↦ by omega).comp_tendsto hz₀_tend
      have hp3 : (fun τ : ℂ ↦ ‖saddlePoint X μ τ‖ ^ 3) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ 3 := by
        simpa only [norm_pow, norm_norm] using hz₀_O.norm_left.pow 3
      refine (hk.trans hp3).congr' (Eventually.of_forall fun τ ↦ ?_) EventuallyEq.rfl
      norm_num [Nat.factorial]
    have hquad_saddle : (fun τ : ℂ ↦ (cumulant X 3 μ : ℂ) / 2 * saddlePoint X μ τ ^ 2) =O[𝓝 0]
        fun τ : ℂ ↦ ‖τ‖ ^ 2 :=
      (Asymptotics.isBigO_const_mul_self _ (fun τ : ℂ ↦ saddlePoint X μ τ ^ 2) (𝓝 0)).trans
        (by simpa only [norm_pow] using hz₀_O.pow 2)
    have hpow32 : (fun τ : ℂ ↦ ‖τ‖ ^ 3) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ 2 := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with τ hτ
      rw [Metric.mem_closedBall, dist_zero_right] at hτ
      have hnonneg : 0 ≤ ‖τ‖ := norm_nonneg τ
      calc ‖‖τ‖ ^ 3‖ = ‖τ‖ * ‖τ‖ ^ 2 := by rw [norm_pow, Real.norm_of_nonneg hnonneg]; ring
        _ ≤ 1 * ‖τ‖ ^ 2 := by gcongr
        _ = 1 * ‖‖τ‖ ^ 2‖ := by rw [norm_pow, Real.norm_of_nonneg hnonneg]
    have h4 : (fun τ : ℂ ↦ τ - saddlePoint X μ τ) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ 2 := by
      have hs := (h3.trans hpow32).add hquad_saddle
      refine hs.congr' ?_ EventuallyEq.rfl
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (by positivity : 0 < α ^ 3 / 32)]
        with τ hτ
      rw [Metric.mem_closedBall, dist_zero_right] at hτ
      rw [deriv_complexCGF_saddlePoint hX hα hint hbound hmean hsq hτ]
      ring
    simpa using h4.neg_left
  have hpow_sub : (fun τ : ℂ ↦ saddlePoint X μ τ ^ (m - 1) - τ ^ (m - 1)) =O[𝓝 0]
      fun τ : ℂ ↦ ‖τ‖ ^ m := by
    have hnorm_sum :
        (fun τ : ℂ ↦ ∑ i ∈ Finset.range (m - 1), saddlePoint X μ τ ^ i * τ ^ (m - 2 - i)) =O[𝓝 0]
          fun τ : ℂ ↦ ‖τ‖ ^ (m - 2) := by
      refine Asymptotics.IsBigO.fun_sum
        (A := fun i τ ↦ saddlePoint X μ τ ^ i * τ ^ (m - 2 - i)) (fun i hi ↦ ?_)
      have him2 : i ≤ m - 2 := by have := Finset.mem_range.mp hi; omega
      have hterm1 : (fun τ : ℂ ↦ saddlePoint X μ τ ^ i) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ i := by
        simpa only [norm_pow] using hz₀_O.pow i
      have hterm2 : (fun τ : ℂ ↦ τ ^ (m - 2 - i)) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m - 2 - i) :=
        Asymptotics.isBigO_of_le _ fun τ ↦ by simp
      refine (hterm1.mul hterm2).congr' EventuallyEq.rfl (Eventually.of_forall fun τ ↦ ?_)
      change (‖τ‖ : ℝ) ^ i * ‖τ‖ ^ (m - 2 - i) = ‖τ‖ ^ (m - 2)
      rw [← pow_add, show i + (m - 2 - i) = m - 2 by omega]
    have hprod := hz_diff_O2.mul hnorm_sum
    refine hprod.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun τ ↦ ?_)
    · change (saddlePoint X μ τ - τ) *
          ∑ i ∈ Finset.range (m - 1), saddlePoint X μ τ ^ i * τ ^ (m - 2 - i) =
        saddlePoint X μ τ ^ (m - 1) - τ ^ (m - 1)
      have hgm := geom_sum₂_mul (saddlePoint X μ τ) τ (m - 1)
      simp only [show m - 1 - 1 = m - 2 by omega] at hgm
      rw [mul_comm, hgm]
    · change ‖τ‖ ^ 2 * ‖τ‖ ^ (m - 2) = ‖τ‖ ^ m
      rw [← pow_add, show 2 + (m - 2) = m by omega]
  have hcoeff : (fun τ : ℂ ↦ (cumulant X m μ : ℂ) / ((m - 1).factorial : ℂ) *
      (saddlePoint X μ τ ^ (m - 1) - τ ^ (m - 1))) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ m :=
    hpow_sub.const_mul_left _
  have hcomb := (h2.neg_left).sub hcoeff
  refine hcomb.congr' (Eventually.of_forall fun τ ↦ ?_) EventuallyEq.rfl
  ring

/-- **Equation (5.10)** (Taylor expansion of $K(z) - \tau z$ around the saddle point $z_0(\tau)$):
for $\|\tau\| \le \alpha^3 / 32$ and $\|z - \mathrm{saddlePoint}\,X\,\mu\,\tau\| < \alpha / 4$,
$K(z) - \tau z = K(z_0(\tau)) - \tau z_0(\tau) +
\sum_{k=0}^\infty \frac{K^{(k+2)}(z_0(\tau))}{(k+2)!} (z - z_0(\tau))^{k+2}$. -/
theorem hasSum_complexCGF_sub_saddlePoint (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ z : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32)
    (hz : z ∈ Metric.ball (saddlePoint X μ τ) (α / 4)) :
    HasSum (fun k : ℕ ↦ iteratedDeriv (k + 2) (complexCGF X μ) (saddlePoint X μ τ) /
        ((k + 2).factorial : ℂ) * (z - saddlePoint X μ τ) ^ (k + 2))
      ((complexCGF X μ z - τ * z) -
        (complexCGF X μ (saddlePoint X μ τ) - τ * saddlePoint X μ τ)) := by
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα2 : α ^ 2 ≤ α := by nlinarith
  have hα3 : α ^ 3 ≤ α := by nlinarith
  set z₀ := saddlePoint X μ τ
  have hz₀_norm : ‖z₀‖ ≤ α ^ 3 / 16 := norm_saddlePoint_le hX hα hint hbound hmean hsq hτ
  have hsub : Metric.ball z₀ (α / 4) ⊆ Metric.closedBall 0 (α / 2) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri := norm_add_le (w - z₀) z₀
    rw [sub_add_cancel] at htri
    linarith
  have hA_ball : DifferentiableOn ℂ (fun w ↦ complexCGF X μ w - τ * w) (Metric.ball z₀ (α / 4)) :=
    ((analyticOnNhd_complexCGF_closedBall hX hα hint hbound).mono hsub).differentiableOn.sub
      (differentiable_id.const_mul τ).differentiableOn
  have hsum_all : HasSum
      (fun k : ℕ ↦ iteratedDeriv k (fun w ↦ complexCGF X μ w - τ * w) z₀ / (k.factorial : ℂ) *
        (z - z₀) ^ k)
      (complexCGF X μ z - τ * z) := by
    refine (Complex.hasSum_taylorSeries_on_ball hA_ball hz).congr_fun fun k ↦ ?_
    simp only [smul_eq_mul]; ring
  have hsum_shift := (hasSum_nat_add_iff' 2).mpr hsum_all
  have hd0 : (fun w ↦ complexCGF X μ w - τ * w) z₀ = complexCGF X μ z₀ - τ * z₀ := rfl
  have hd1 : deriv (fun w ↦ complexCGF X μ w - τ * w) z₀ = 0 := by
    have hz₀_in : z₀ ∈ Metric.closedBall (0 : ℂ) (α / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hdK : HasDerivAt (complexCGF X μ) (deriv (complexCGF X μ) z₀) z₀ :=
      (analyticOnNhd_complexCGF_closedBall hX hα hint hbound z₀ hz₀_in).differentiableAt.hasDerivAt
    have hd_lin : HasDerivAt (fun w ↦ τ * w) τ z₀ := by
      simpa using (hasDerivAt_id z₀).const_mul τ
    have hder := (hdK.sub hd_lin).deriv
    change deriv (fun w ↦ complexCGF X μ w - τ * w) z₀ = deriv (complexCGF X μ) z₀ - τ at hder
    rw [hder, deriv_complexCGF_saddlePoint hX hα hint hbound hmean hsq hτ, sub_self]
  have hpre : (complexCGF X μ z - τ * z) -
      ∑ i ∈ Finset.range 2,
        iteratedDeriv i (fun w ↦ complexCGF X μ w - τ * w) z₀ / (i.factorial : ℂ) *
          (z - z₀) ^ i =
      (complexCGF X μ z - τ * z) - (complexCGF X μ z₀ - τ * z₀) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [iteratedDeriv_zero, iteratedDeriv_one, hd1, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, div_one, pow_zero, mul_one, zero_mul, add_zero]
  have hk_deriv : ∀ k : ℕ,
      iteratedDeriv (k + 2) (fun w ↦ complexCGF X μ w - τ * w) z₀ =
        iteratedDeriv (k + 2) (complexCGF X μ) z₀ := fun k ↦ by
    have hz₀_in : z₀ ∈ Metric.closedBall (0 : ℂ) (α / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hc1 : ContDiffAt ℂ (k + 2) (complexCGF X μ) z₀ :=
      (analyticOnNhd_complexCGF_closedBall hX hα hint hbound z₀ hz₀_in).contDiffAt
    have hc2 : ContDiffAt ℂ (k + 2) (fun w : ℂ ↦ τ * w) z₀ := by fun_prop
    rw [iteratedDeriv_fun_sub hc1 hc2, iteratedDeriv_const_mul_field, iteratedDeriv_fun_id]
    have hne1 : k + 2 ≠ 1 := by omega
    simp [hne1]
  rw [hpre] at hsum_shift
  exact hsum_shift.congr_fun fun k ↦ by rw [hk_deriv k]

/-- **Equation (5.11)**: for $\|\tau\| \le \alpha^3 / 32$,
$K(z_0(\tau)) - \tau z_0(\tau) =
-\sum_{k=0}^\infty \frac{k + 1}{(k + 2)!} \gamma_{k+2} z_0(\tau)^{k+2}$. -/
theorem hasSum_complexCGF_saddlePoint_sub_mul (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) :
    HasSum (fun k : ℕ ↦ -(((k + 1 : ℕ) : ℂ) / ((k + 2).factorial : ℂ) *
        (cumulant X (k + 2) μ : ℂ) * saddlePoint X μ τ ^ (k + 2)))
      (complexCGF X μ (saddlePoint X μ τ) - τ * saddlePoint X μ τ) := by
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα2 : α ^ 2 ≤ α := by nlinarith
  have hα3 : α ^ 3 ≤ α := by nlinarith
  set z₀ := saddlePoint X μ τ
  have hz₀_half : ‖z₀‖ ≤ α / 2 := by
    have := norm_saddlePoint_le hX hα hint hbound hmean hsq hτ
    linarith
  have hK := (hasSum_nat_add_iff' 2).mpr (hasSum_complexCGF hX hα hint hbound hz₀_half)
  have hK_pre : complexCGF X μ z₀ -
      ∑ i ∈ Finset.range 2, (cumulant X i μ : ℂ) / (i.factorial : ℂ) * z₀ ^ i =
      complexCGF X μ z₀ := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [cumulant_one_of_integral_eq_zero hX hα hint hmean]
  rw [hK_pre] at hK
  have hK' := (hasSum_nat_add_iff' 1).mpr (hasSum_deriv_complexCGF hX hα hint hbound hz₀_half)
  have hK'_pre : deriv (complexCGF X μ) z₀ -
      ∑ i ∈ Finset.range 1, (cumulant X (i + 1) μ : ℂ) / (i.factorial : ℂ) * z₀ ^ i = τ := by
    rw [Finset.sum_range_one, deriv_complexCGF_saddlePoint hX hα hint hbound hmean hsq hτ]
    simp [cumulant_one_of_integral_eq_zero hX hα hint hmean]
  rw [hK'_pre] at hK'
  have hzK' : HasSum (fun k : ℕ ↦ (cumulant X (k + 2) μ : ℂ) / ((k + 1).factorial : ℂ) *
      z₀ ^ (k + 2)) (τ * z₀) := by
    have hmul := hK'.mul_left z₀
    rw [mul_comm z₀ τ] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    rw [show k + 1 + 1 = k + 2 by omega, pow_succ]
    ring
  have hdiff := hK.sub hzK'
  refine hdiff.congr_fun fun k ↦ ?_
  rw [Nat.factorial_succ (k + 1), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hkf : ((k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk2 : ((k : ℂ) + 1 + 1) ≠ 0 := by
    have : (k : ℂ) + 1 + 1 = ((k + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
  field_simp [hkf, hk2]
  push_cast
  ring

end LeadingCumulantAndTaylor

/-! ### Cramér's series, Proposition 5.3, Definition 5.4, and Proposition 5.5 -/

section CramerSeries

section Definitions

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}

/-- Auxiliary function $\psi(\tau) = K(z_0(\tau)) - \tau z_0(\tau) + \frac{1}{2} \tau^2$
such that `cramerSeries` extracts the quotient $\psi(\tau) / \tau^3$. -/
noncomputable def cramerPsi (X : Ω → ℝ) (μ : Measure Ω) (τ : ℂ) : ℂ :=
  complexCGF X μ (saddlePoint X μ τ) - τ * saddlePoint X μ τ + τ ^ 2 / 2

/-- Definitional unfolding of `cramerPsi`. -/
theorem cramerPsi_def (X : Ω → ℝ) (μ : Measure Ω) (τ : ℂ) :
    cramerPsi X μ τ =
      complexCGF X μ (saddlePoint X μ τ) - τ * saddlePoint X μ τ + τ ^ 2 / 2 := rfl

/-- **Cramér's series** $\lambda(\tau)$, constructed globally and independently of $\alpha$ as the
triple divided difference at the origin of `cramerPsi X μ`, so that
$\tau^3 \lambda(\tau) = K(z_0(\tau)) - \tau z_0(\tau) + \frac{1}{2}\tau^2$ everywhere on the disc
$\|\tau\| \le \alpha^3 / 32$ and $\lambda(0) = \gamma_3 / 6$. -/
noncomputable def cramerSeries (X : Ω → ℝ) (μ : Measure Ω) : ℂ → ℂ :=
  dslope (dslope (dslope (cramerPsi X μ) 0) 0) 0

/-- Definitional unfolding of `cramerSeries`. -/
theorem cramerSeries_def (X : Ω → ℝ) (μ : Measure Ω) :
    cramerSeries X μ = dslope (dslope (dslope (cramerPsi X μ) 0) 0) 0 := rfl

/-- Under the zero measure, `cramerPsi` equals `fun τ ↦ τ ^ 2 / 2`. -/
@[simp, grind =]
theorem cramerPsi_zero_measure (X : Ω → ℝ) (τ : ℂ) :
    cramerPsi X (0 : Measure Ω) τ = τ ^ 2 / 2 := by
  simp [cramerPsi_def]

/-- Almost-everywhere equal random variables have identical `cramerPsi` functions. -/
theorem cramerPsi_congr_ae {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    cramerPsi X μ = cramerPsi Y μ := by
  ext τ
  simp only [cramerPsi_def, complexCGF_congr_ae hXY, saddlePoint_congr_ae hXY]

/-- Almost-everywhere equal random variables have identical `cramerSeries` functions. -/
theorem cramerSeries_congr_ae {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    cramerSeries X μ = cramerSeries Y μ := by
  rw [cramerSeries_def, cramerSeries_def, cramerPsi_congr_ae hXY]

/-- Pushforward invariance of `cramerPsi` for an almost-everywhere measurable variable. -/
theorem cramerPsi_id_map {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    cramerPsi id (μ.map X) = cramerPsi X μ := by
  ext τ
  simp only [cramerPsi_def, complexCGF_id_map hX, saddlePoint_id_map hX]

/-- Pushforward invariance of `cramerSeries` for an almost-everywhere measurable variable. -/
theorem cramerSeries_id_map {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    cramerSeries id (μ.map X) = cramerSeries X μ := by
  rw [cramerSeries_def, cramerSeries_def, cramerPsi_id_map hX]

/-- Identically distributed random variables have identical `cramerPsi` functions. -/
theorem cramerPsi_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure Ω}
    {μ' : Measure Ω'} (h : IdentDistrib X Y μ μ') :
    cramerPsi X μ = cramerPsi Y μ' := by
  ext τ
  simp only [cramerPsi_def, complexCGF_congr_identDistrib h, saddlePoint_congr_identDistrib h]

/-- Identically distributed random variables have identical `cramerSeries` functions. -/
theorem cramerSeries_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure Ω}
    {μ' : Measure Ω'} (h : IdentDistrib X Y μ μ') :
    cramerSeries X μ = cramerSeries Y μ' := by
  rw [cramerSeries_def, cramerSeries_def, cramerPsi_congr_identDistrib h]

end Definitions

section Proposition53And55

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {α : ℝ}

/-- Analyticity of `cramerPsi X μ` on a neighborhood of `Metric.closedBall 0 (α ^ 3 / 32)`. -/
theorem analyticOnNhd_cramerPsi_closedBall (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) :
    AnalyticOnNhd ℂ (cramerPsi X μ) (Metric.closedBall 0 (α ^ 3 / 32)) := by
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα2 : α ^ 2 ≤ α := by nlinarith
  have hα3 : α ^ 3 ≤ α := by nlinarith
  intro τ hτ
  rw [Metric.mem_closedBall, dist_zero_right] at hτ
  have hA_sad : AnalyticAt ℂ (saddlePoint X μ) τ :=
    analyticOnNhd_saddlePoint_closedBall hX hα hint hbound hmean hsq τ (by simpa using hτ)
  have hA_cgf : AnalyticAt ℂ (complexCGF X μ) (saddlePoint X μ τ) :=
    analyticOnNhd_complexCGF_closedBall hX hα hint hbound (saddlePoint X μ τ)
      (by
        rw [Metric.mem_closedBall, dist_zero_right]
        have := norm_saddlePoint_le hX hα hint hbound hmean hsq hτ
        linarith)
  exact (((hA_cgf.comp hA_sad).sub (analyticAt_id.mul hA_sad)).add
    ((analyticAt_id.pow 2).div analyticAt_const (by norm_num : (2 : ℂ) ≠ 0))).congr
    (Eventually.of_forall fun w ↦ by simp [cramerPsi_def])

/-- First derivative of `cramerPsi X μ` on $\|\tau\| \le \alpha^3 / 32$:
$\psi'(\tau) = \tau - z_0(\tau)$. -/
theorem deriv_cramerPsi (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) :
    deriv (cramerPsi X μ) τ = τ - saddlePoint X μ τ := by
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα2 : α ^ 2 ≤ α := by nlinarith
  have hα3 : α ^ 3 ≤ α := by nlinarith
  have hA_sad : AnalyticAt ℂ (saddlePoint X μ) τ :=
    analyticOnNhd_saddlePoint_closedBall hX hα hint hbound hmean hsq τ (by simpa using hτ)
  have hd_sad : HasDerivAt (saddlePoint X μ) (deriv (saddlePoint X μ) τ) τ :=
    hA_sad.differentiableAt.hasDerivAt
  have hA_cgf : AnalyticAt ℂ (complexCGF X μ) (saddlePoint X μ τ) :=
    analyticOnNhd_complexCGF_closedBall hX hα hint hbound (saddlePoint X μ τ)
      (by
        rw [Metric.mem_closedBall, dist_zero_right]
        have := norm_saddlePoint_le hX hα hint hbound hmean hsq hτ
        linarith)
  have hd_cgf : HasDerivAt (complexCGF X μ) τ (saddlePoint X μ τ) := by
    have h := hA_cgf.differentiableAt.hasDerivAt
    rwa [deriv_complexCGF_saddlePoint hX hα hint hbound hmean hsq hτ] at h
  have hd_comp : HasDerivAt (fun w ↦ complexCGF X μ (saddlePoint X μ w))
      (τ * deriv (saddlePoint X μ) τ) τ := hd_cgf.comp τ hd_sad
  have hd_mul : HasDerivAt (fun w ↦ w * saddlePoint X μ w)
      (1 * saddlePoint X μ τ + τ * deriv (saddlePoint X μ) τ) τ :=
    (hasDerivAt_id τ).mul hd_sad
  have hd_sq : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) τ τ := by
    convert ((hasDerivAt_pow 2 τ).div_const (2 : ℂ)) using 1
    simp
  have hd_psi : HasDerivAt (cramerPsi X μ)
      (τ * deriv (saddlePoint X μ) τ -
        (1 * saddlePoint X μ τ + τ * deriv (saddlePoint X μ) τ) + τ) τ := by
    have h := (hd_comp.sub hd_mul).add hd_sq
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by rfl)
  rw [hd_psi.deriv]
  ring

/-- Second derivative of `cramerPsi X μ` on $\|\tau\| \le \alpha^3 / 32$:
$\psi''(\tau) = 1 - z_0'(\tau)$. -/
theorem iteratedDeriv_two_cramerPsi (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) :
    iteratedDeriv 2 (cramerPsi X μ) τ = 1 - deriv (saddlePoint X μ) τ := by
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα2 : α ^ 2 ≤ α := by nlinarith
  have hα3 : α ^ 3 ≤ α := by nlinarith
  obtain ⟨hanal, hinv⟩ :=
    analyticAt_and_eventually_deriv_complexCGF_saddlePoint hX hα hint hbound hmean hsq hτ
  have hev : deriv (cramerPsi X μ) =ᶠ[𝓝 τ] fun w ↦ w - saddlePoint X μ w := by
    filter_upwards [hinv, hanal.continuousAt.eventually
        (Metric.isOpen_ball.mem_nhds (show saddlePoint X μ τ ∈ Metric.ball 0 (α / 2) by
          rw [Metric.mem_ball, dist_zero_right]
          have := norm_saddlePoint_le hX hα hint hbound hmean hsq hτ
          linarith)),
      isOpen_analyticAt ℂ (saddlePoint X μ) |>.mem_nhds hanal] with w hw_inv hw_ball hw_anal
    have hw_in : saddlePoint X μ w ∈ Metric.closedBall (0 : ℂ) (α / 2) :=
      Metric.ball_subset_closedBall hw_ball
    have hd_sad : HasDerivAt (saddlePoint X μ) (deriv (saddlePoint X μ) w) w :=
      hw_anal.differentiableAt.hasDerivAt
    have hd_cgf : HasDerivAt (complexCGF X μ) w (saddlePoint X μ w) := by
      have h := (analyticOnNhd_complexCGF_closedBall hX hα hint hbound _
        hw_in).differentiableAt.hasDerivAt
      rwa [hw_inv] at h
    have hd_sq : HasDerivAt (fun u : ℂ ↦ u ^ 2 / 2) w w := by
      convert ((hasDerivAt_pow 2 w).div_const (2 : ℂ)) using 1
      simp
    have hd_psi : HasDerivAt (cramerPsi X μ)
        (w * deriv (saddlePoint X μ) w -
          (1 * saddlePoint X μ w + w * deriv (saddlePoint X μ) w) + w) w := by
      have h := ((hd_cgf.comp w hd_sad).sub ((hasDerivAt_id w).mul hd_sad)).add hd_sq
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by rfl)
    rw [hd_psi.deriv]
    ring
  have hd_sad : DifferentiableAt ℂ (saddlePoint X μ) τ :=
    (analyticOnNhd_saddlePoint_closedBall hX hα hint hbound hmean hsq τ
      (by simpa using hτ)).differentiableAt
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  exact ((hasDerivAt_id τ).sub hd_sad.hasDerivAt).deriv

/-- Third derivative of `cramerPsi X μ` on $\|\tau\| \le \alpha^3 / 32$:
$\psi'''(\tau) = -z_0''(\tau)$. -/
theorem iteratedDeriv_three_cramerPsi (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) :
    iteratedDeriv 3 (cramerPsi X μ) τ = -iteratedDeriv 2 (saddlePoint X μ) τ := by
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα2 : α ^ 2 ≤ α := by nlinarith
  have hα3 : α ^ 3 ≤ α := by nlinarith
  obtain ⟨hanal, hinv⟩ :=
    analyticAt_and_eventually_deriv_complexCGF_saddlePoint hX hα hint hbound hmean hsq hτ
  have hev : deriv (cramerPsi X μ) =ᶠ[𝓝 τ] fun w ↦ w - saddlePoint X μ w := by
    filter_upwards [hinv, hanal.continuousAt.eventually
        (Metric.isOpen_ball.mem_nhds (show saddlePoint X μ τ ∈ Metric.ball 0 (α / 2) by
          rw [Metric.mem_ball, dist_zero_right]
          have := norm_saddlePoint_le hX hα hint hbound hmean hsq hτ
          linarith)),
      isOpen_analyticAt ℂ (saddlePoint X μ) |>.mem_nhds hanal] with w hw_inv hw_ball hw_anal
    have hw_in : saddlePoint X μ w ∈ Metric.closedBall (0 : ℂ) (α / 2) :=
      Metric.ball_subset_closedBall hw_ball
    have hd_sad : HasDerivAt (saddlePoint X μ) (deriv (saddlePoint X μ) w) w :=
      hw_anal.differentiableAt.hasDerivAt
    have hd_cgf : HasDerivAt (complexCGF X μ) w (saddlePoint X μ w) := by
      have h := (analyticOnNhd_complexCGF_closedBall hX hα hint hbound _
        hw_in).differentiableAt.hasDerivAt
      rwa [hw_inv] at h
    have hd_sq : HasDerivAt (fun u : ℂ ↦ u ^ 2 / 2) w w := by
      convert ((hasDerivAt_pow 2 w).div_const (2 : ℂ)) using 1
      simp
    have hd_psi : HasDerivAt (cramerPsi X μ)
        (w * deriv (saddlePoint X μ) w -
          (1 * saddlePoint X μ w + w * deriv (saddlePoint X μ) w) + w) w := by
      have h := ((hd_cgf.comp w hd_sad).sub ((hasDerivAt_id w).mul hd_sad)).add hd_sq
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by rfl)
    rw [hd_psi.deriv]
    ring
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', hev.iteratedDeriv_eq 2,
    iteratedDeriv_fun_sub (by fun_prop) hanal.contDiffAt, iteratedDeriv_fun_id]
  simp

/-- Value of `cramerPsi X μ` at zero: `cramerPsi X μ 0 = 0`. -/
theorem cramerPsi_zero (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) :
    cramerPsi X μ 0 = 0 := by
  simp [cramerPsi_def, saddlePoint_zero hX hα hint hmean hsq]

private lemma cramerPsi_triple_zero (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) :
    ∀ k < 3, (swap dslope 0)^[k] (cramerPsi X μ) 0 = 0 := by
  have hA : AnalyticAt ℂ (cramerPsi X μ) 0 :=
    analyticOnNhd_cramerPsi_closedBall hX hα hint hbound hmean hsq 0
      (Metric.mem_closedBall_self (by positivity))
  have hord : (3 : ℕ∞) ≤ analyticOrderAt (cramerPsi X μ) 0 := by
    rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl,
      natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hA]
    intro i hi
    rcases i with _ | _ | _ | _
    · simpa [iteratedDeriv_zero] using cramerPsi_zero hX hα hint hmean hsq
    · rw [iteratedDeriv_one, deriv_cramerPsi hX hα hint hbound hmean hsq
        (by rw [norm_zero]; positivity), saddlePoint_zero hX hα hint hmean hsq, sub_self]
    · rw [iteratedDeriv_two_cramerPsi hX hα hint hbound hmean hsq
        (by rw [norm_zero]; positivity), deriv_saddlePoint_zero hX hα hint hbound hmean hsq,
        sub_self]
    · omega
  exact fun k hk ↦ TauCeti.iterate_dslope_apply_eq_zero_of_lt hord hk

/-- Factorization identity $\tau^3 \lambda(\tau) = \psi(\tau)$ holding identically for all
$\tau \in \mathbb{C}$. -/
theorem pow_three_mul_cramerSeries_eq (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) (τ : ℂ) :
    τ ^ 3 * cramerSeries X μ τ = cramerPsi X μ τ := by
  have h := pow_sub_smul_iterate_dslope_of_zero 3
    (cramerPsi_triple_zero hX hα hint hbound hmean hsq) τ
  simpa [cramerSeries_def, Function.iterate_succ_apply'] using h

/-- **Equation (5.12)** (`complexCGF` at the saddle point in terms of Cramér's series):
$K(z_0(\tau)) - \tau z_0(\tau) = -\frac{1}{2}\tau^2 + \tau^3 \lambda(\tau)$. -/
theorem complexCGF_saddlePoint_sub_mul_eq (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) (τ : ℂ) :
    complexCGF X μ (saddlePoint X μ τ) - τ * saddlePoint X μ τ =
      -τ ^ 2 / 2 + τ ^ 3 * cramerSeries X μ τ := by
  have h := pow_three_mul_cramerSeries_eq hX hα hint hbound hmean hsq τ
  rw [cramerPsi_def] at h
  linear_combination -h

/-- Explicit quotient formula for `cramerSeries X μ τ` away from $\tau = 0$:
$\lambda(\tau) = \frac{1}{\tau^3}
\left(K(z_0(\tau)) - \tau z_0(\tau) + \frac{1}{2}\tau^2\right)$. -/
theorem cramerSeries_of_ne_zero (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℂ} (hτ : τ ≠ 0) :
    cramerSeries X μ τ =
      (complexCGF X μ (saddlePoint X μ τ) - τ * saddlePoint X μ τ + τ ^ 2 / 2) / τ ^ 3 := by
  have h := pow_three_mul_cramerSeries_eq hX hα hint hbound hmean hsq τ
  rw [cramerPsi_def] at h
  exact eq_div_of_mul_eq (pow_ne_zero 3 hτ) (by rw [mul_comm]; exact h)

/-- Value of Cramér's series at the origin: $\lambda(0) = \gamma_3 / 6$. -/
theorem cramerSeries_zero (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) :
    cramerSeries X μ 0 = (cumulant X 3 μ : ℂ) / 6 := by
  have hA := analyticOnNhd_cramerPsi_closedBall hX hα hint hbound hmean hsq 0
    (Metric.mem_closedBall_self (by positivity))
  have hp := hA.hasFPowerSeriesAt
  have hcoeff := hp.iterate_dslope_apply_eq_coeff 3
  have h3 := iteratedDeriv_three_cramerPsi hX hα hint hbound hmean hsq
    (by rw [norm_zero]; positivity)
  have hp3 : (FormalMultilinearSeries.ofScalars ℂ
      (fun n ↦ iteratedDeriv n (cramerPsi X μ) 0 / (n.factorial : ℂ))).coeff 3 =
      iteratedDeriv 3 (cramerPsi X μ) 0 / 6 := by
    rw [FormalMultilinearSeries.coeff_ofScalars]
    norm_num [Nat.factorial]
  -- Compute `z₀''(0) = -γ_3` from `(K'(z₀(τ)))'' = 0` at `τ = 0`.
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα2 : α ^ 2 ≤ α := by nlinarith
  have hα3 : α ^ 3 ≤ α := by nlinarith
  have h0 := zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint
  obtain ⟨hanal_z₀, _⟩ :=
    analyticAt_and_eventually_deriv_complexCGF_saddlePoint hX hα hint hbound hmean hsq
      (by rw [norm_zero]; positivity)
  have hev_dz₀ : deriv (saddlePoint X μ) =ᶠ[𝓝 0]
      fun τ ↦ (iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ τ))⁻¹ := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (by positivity : 0 < α ^ 3 / 32)] with τ hτ
    rw [Metric.mem_closedBall, dist_zero_right] at hτ
    exact deriv_saddlePoint hX hα hint hbound hmean hsq hτ
  have hd2_K : HasDerivAt (iteratedDeriv 2 (complexCGF X μ))
      (iteratedDeriv 3 (complexCGF X μ) 0) 0 := by
    have hA2 : DifferentiableAt ℂ (iteratedDeriv 2 (complexCGF X μ)) 0 := by
      rw [iteratedDeriv_eq_iterate]
      exact ((analyticOnNhd_complexCGF_closedBall hX hα hint hbound).iterated_deriv 2 0
        (Metric.mem_closedBall_self (by positivity))).differentiableAt
    have hd_eq : deriv (iteratedDeriv 2 (complexCGF X μ)) 0 =
        iteratedDeriv 3 (complexCGF X μ) 0 := by
      have hs := congrFun (iteratedDeriv_succ (n := 2) (f := complexCGF X μ)) 0
      exact hs.symm
    exact hd_eq ▸ hA2.hasDerivAt
  have hd_z₀ : HasDerivAt (saddlePoint X μ) 1 0 := by
    rw [← deriv_saddlePoint_zero hX hα hint hbound hmean hsq]
    exact hanal_z₀.differentiableAt.hasDerivAt
  have hd_comp : HasDerivAt (fun τ ↦ iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ τ))
      (iteratedDeriv 3 (complexCGF X μ) 0 * 1) 0 := by
    have hs0 := (saddlePoint_zero hX hα hint hmean hsq).symm
    exact hd2_K.comp_of_eq 0 hd_z₀ hs0
  have hd_inv : HasDerivAt (fun τ ↦ (iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ τ))⁻¹)
      (-(iteratedDeriv 3 (complexCGF X μ) 0 * 1) /
        (iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ 0)) ^ 2) 0 :=
    hd_comp.inv (by
      rw [saddlePoint_zero hX hα hint hmean hsq,
        iteratedDeriv_two_complexCGF_zero hX hα hint hmean hsq]
      exact one_ne_zero)
  have hz₀_2 : iteratedDeriv 2 (saddlePoint X μ) 0 = -(cumulant X 3 μ : ℂ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_dz₀.deriv_eq, hd_inv.deriv,
      saddlePoint_zero hX hα hint hmean hsq, iteratedDeriv_two_complexCGF_zero hX hα hint hmean hsq,
      iteratedDeriv_complexCGF_zero_eq_cumulant h0 3]
    simp
  rw [cramerSeries_def]
  have heq : dslope (dslope (dslope (cramerPsi X μ) 0) 0) 0 0 =
      (swap dslope 0)^[3] (cramerPsi X μ) 0 := by
    simp [Function.iterate_succ_apply']
  rw [heq, hcoeff, hp3, h3, hz₀_2, neg_neg]

/-- **Analyticity of Cramér's series**: `cramerSeries X μ` is complex-analytic on a neighborhood
of `Metric.closedBall 0 (α ^ 3 / 32)`. -/
theorem analyticOnNhd_cramerSeries_closedBall (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) :
    AnalyticOnNhd ℂ (cramerSeries X μ) (Metric.closedBall 0 (α ^ 3 / 32)) := by
  intro τ hτ
  have hA := analyticOnNhd_cramerPsi_closedBall hX hα hint hbound hmean hsq τ hτ
  simpa [cramerSeries_def] using ((hA.dslope 0).dslope 0).dslope 0

/-- **Power-series expansion of Cramér's series** on $\|\tau\| \le \alpha^3 / 32$. -/
theorem hasSum_cramerSeries (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) :
    HasSum (fun k : ℕ ↦ iteratedDeriv k (cramerSeries X μ) 0 / (k.factorial : ℂ) * τ ^ k)
      (cramerSeries X μ τ) := by
  have h := (hasSum_and_summable_taylor_of_analyticOnNhd_closedBall (by positivity)
    (analyticOnNhd_cramerSeries_closedBall hX hα hint hbound hmean hsq)
    (by simpa using hτ)).2
  simpa using h

/-- For real $t \in [-\alpha^3 / 32, \alpha^3 / 32]$, `cramerSeries X μ (t : ℂ)` is real
(`(cramerSeries X μ (t : ℂ)).im = 0`). -/
theorem im_cramerSeries_ofReal (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {t : ℝ} (ht : t ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32)) :
    (cramerSeries X μ (t : ℂ)).im = 0 := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [cramerSeries_zero hX hα hint hbound hmean hsq]
  · have ht_norm : ‖(t : ℂ)‖ ≤ α ^ 3 / 32 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ht
    have hre : saddlePoint X μ (t : ℂ) = ((saddlePoint X μ (t : ℂ)).re : ℂ) :=
      saddlePoint_ofReal_eq_re hX hα hint hbound hmean hsq ht
    rw [cramerSeries_of_ne_zero hX hα hint hbound hmean hsq (Complex.ofReal_ne_zero.mpr ht0),
      hre, complexCGF_ofReal]
    set s : ℝ := (saddlePoint X μ (t : ℂ)).re
    have hreal : ((cgf X μ s - t * s + t ^ 2 / 2) / t ^ 3 : ℝ) =
        ((cgf X μ s : ℂ) - (t : ℂ) * (s : ℂ) + (t : ℂ) ^ 2 / 2) / (t : ℂ) ^ 3 := by
      push_cast; rfl
    rw [← hreal, Complex.ofReal_im]

/-- **Leading-cumulant asymptotic for Cramér's series**: if $m \ge 3$ and
$\gamma_k = 0$ for $3 \le k < m$, then
$\lambda(\tau) - \frac{\gamma_m}{m!} \tau^{m-3} = O(\|\tau\|^{m-2})$ as $\tau \to 0$. -/
theorem isBigO_cramerSeries_sub_cumulant (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {m : ℕ} (hm : 3 ≤ m)
    (hzero : ∀ k, 3 ≤ k → k < m → cumulant X k μ = 0) :
    (fun τ : ℂ ↦ cramerSeries X μ τ -
      (cumulant X m μ : ℂ) / (m.factorial : ℂ) * τ ^ (m - 3)) =O[𝓝 0]
      (fun τ : ℂ ↦ ‖τ‖ ^ (m - 2)) := by
  have hz₀_tend : Tendsto (saddlePoint X μ) (𝓝 0) (𝓝 0) := by
    have hc := (analyticOnNhd_saddlePoint_closedBall hX hα hint hbound hmean hsq 0
      (Metric.mem_closedBall_self (by positivity))).continuousAt
    simpa [saddlePoint_zero hX hα hint hmean hsq] using hc.tendsto
  have hz₀_O : saddlePoint X μ =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ := by
    refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (by positivity : 0 < α ^ 3 / 32)] with τ hτ
    rw [Metric.mem_closedBall, dist_zero_right] at hτ
    simpa using (norm_saddlePoint_le_two_mul_norm hX hα hint hbound hmean hsq hτ).1
  have hK_z₀ : (fun τ : ℂ ↦ complexCGF X μ (saddlePoint X μ τ) -
      (saddlePoint X μ τ ^ 2 / 2 +
        (cumulant X m μ : ℂ) / (m.factorial : ℂ) * saddlePoint X μ τ ^ m)) =O[𝓝 0]
      fun τ : ℂ ↦ ‖τ‖ ^ (m + 1) := by
    have hpow : (fun τ : ℂ ↦ ‖saddlePoint X μ τ‖ ^ (m + 1)) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m + 1) := by
      simpa only [norm_pow, norm_norm] using hz₀_O.norm_left.pow (m + 1)
    exact ((isBigO_complexCGF_sub_cumulant hX hα hint hmean hsq hm hzero).comp_tendsto
      hz₀_tend).trans hpow
  have hsad_exp := isBigO_saddlePoint_sub_cumulant hX hα hint hbound hmean hsq hm hzero
  set c : ℂ := (cumulant X m μ : ℂ) / ((m - 1).factorial : ℂ)
  -- Express `z₀ = τ - c * τ^(m-1) + e` with `e = O(‖τ‖^m)`:
  -- `K(z₀) - τ z₀ + τ^2/2 = (z₀ - τ)^2 / 2 + γ_m / m! * z₀^m + O(‖τ‖^(m+1))`.
  have hsq_diff : (fun τ : ℂ ↦ (saddlePoint X μ τ - τ) ^ 2 / 2) =O[𝓝 0]
      fun τ : ℂ ↦ ‖τ‖ ^ (m + 1) := by
    have hz_m1 : (fun τ : ℂ ↦ saddlePoint X μ τ - τ) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m - 1) := by
      have hpow_le : (fun τ : ℂ ↦ ‖τ‖ ^ m) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m - 1) := by
        refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
        filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with τ hτ
        rw [Metric.mem_closedBall, dist_zero_right] at hτ
        have hn : 0 ≤ ‖τ‖ := norm_nonneg τ
        rw [norm_pow, Real.norm_of_nonneg hn, one_mul, norm_pow, Real.norm_of_nonneg hn]
        calc ‖τ‖ ^ m = ‖τ‖ ^ (m - 1) * ‖τ‖ := by rw [← pow_succ, show m - 1 + 1 = m by omega]
          _ ≤ ‖τ‖ ^ (m - 1) * 1 := by gcongr
          _ = ‖τ‖ ^ (m - 1) := mul_one _
      have hsub := ((hsad_exp.trans hpow_le).sub
        ((Asymptotics.isBigO_const_mul_self c (fun τ : ℂ ↦ τ ^ (m - 1)) (𝓝 0)).trans
          (Asymptotics.isBigO_of_le _ fun τ : ℂ ↦ by simp)))
      refine hsub.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun τ ↦ rfl)
      dsimp only [c]; ring
    have h2 : (fun τ : ℂ ↦ (saddlePoint X μ τ - τ) ^ 2) =O[𝓝 0]
        fun τ : ℂ ↦ ‖τ‖ ^ (2 * (m - 1)) := by
      simpa only [norm_pow, mul_comm 2 (m - 1), pow_mul] using hz_m1.pow 2
    have hpow_cmp : (fun τ : ℂ ↦ ‖τ‖ ^ (2 * (m - 1))) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m + 1) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with τ hτ
      rw [Metric.mem_closedBall, dist_zero_right] at hτ
      have hn : 0 ≤ ‖τ‖ := norm_nonneg τ
      rw [norm_pow, Real.norm_of_nonneg hn, one_mul, norm_pow, Real.norm_of_nonneg hn]
      exact pow_le_pow_of_le_one hn hτ (by omega)
    exact ((h2.trans hpow_cmp).const_mul_left (1 / 2 : ℂ)).congr'
      (Eventually.of_forall fun τ ↦ by ring) (Eventually.of_forall fun τ ↦ rfl)
  -- Also `z₀^m - τ^m = O(‖τ‖^(m+1))`.
  have hz_m_diff : (fun τ : ℂ ↦ saddlePoint X μ τ ^ m - τ ^ m) =O[𝓝 0]
      fun τ : ℂ ↦ ‖τ‖ ^ (m + 1) := by
    have hz_diff_O1 : (fun τ : ℂ ↦ saddlePoint X μ τ - τ) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ 2 := by
      have hz_O2 : (fun τ : ℂ ↦ saddlePoint X μ τ - τ) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m - 1) := by
        have hpow_le : (fun τ : ℂ ↦ ‖τ‖ ^ m) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m - 1) := by
          refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
          filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with τ hτ
          rw [Metric.mem_closedBall, dist_zero_right] at hτ
          have hn : 0 ≤ ‖τ‖ := norm_nonneg τ
          rw [norm_pow, Real.norm_of_nonneg hn, one_mul, norm_pow, Real.norm_of_nonneg hn]
          exact pow_le_pow_of_le_one hn hτ (by omega)
        refine ((hsad_exp.trans hpow_le).sub
          ((Asymptotics.isBigO_const_mul_self c (fun τ : ℂ ↦ τ ^ (m - 1)) (𝓝 0)).trans
            (Asymptotics.isBigO_of_le _ fun τ : ℂ ↦ by simp))).congr'
          (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun τ ↦ rfl)
        dsimp only [c]; ring
      refine hz_O2.trans ?_
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with τ hτ
      rw [Metric.mem_closedBall, dist_zero_right] at hτ
      have hn : 0 ≤ ‖τ‖ := norm_nonneg τ
      rw [norm_pow, Real.norm_of_nonneg hn, one_mul, norm_pow, Real.norm_of_nonneg hn]
      exact pow_le_pow_of_le_one hn hτ (by omega)
    have hnorm_sum :
        (fun τ : ℂ ↦ ∑ i ∈ Finset.range m, saddlePoint X μ τ ^ i * τ ^ (m - 1 - i)) =O[𝓝 0]
          fun τ : ℂ ↦ ‖τ‖ ^ (m - 1) := by
      refine Asymptotics.IsBigO.fun_sum
        (A := fun i τ ↦ saddlePoint X μ τ ^ i * τ ^ (m - 1 - i)) (fun i hi ↦ ?_)
      have him1 : i ≤ m - 1 := by have := Finset.mem_range.mp hi; omega
      have hterm1 : (fun τ : ℂ ↦ saddlePoint X μ τ ^ i) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ i := by
        simpa only [norm_pow] using hz₀_O.pow i
      have hterm2 : (fun τ : ℂ ↦ τ ^ (m - 1 - i)) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m - 1 - i) :=
        Asymptotics.isBigO_of_le _ fun τ ↦ by simp
      refine (hterm1.mul hterm2).congr' EventuallyEq.rfl (Eventually.of_forall fun τ ↦ ?_)
      change (‖τ‖ : ℝ) ^ i * ‖τ‖ ^ (m - 1 - i) = ‖τ‖ ^ (m - 1)
      rw [← pow_add, show i + (m - 1 - i) = m - 1 by omega]
    have hprod := hz_diff_O1.mul hnorm_sum
    refine hprod.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun τ ↦ ?_)
    · change (saddlePoint X μ τ - τ) *
          ∑ i ∈ Finset.range m, saddlePoint X μ τ ^ i * τ ^ (m - 1 - i) =
        saddlePoint X μ τ ^ m - τ ^ m
      rw [mul_comm, geom_sum₂_mul (saddlePoint X μ τ) τ m]
    · change ‖τ‖ ^ 2 * ‖τ‖ ^ (m - 1) = ‖τ‖ ^ (m + 1)
      rw [← pow_add, show 2 + (m - 1) = m + 1 by omega]
  have hz_m_coeff : (fun τ : ℂ ↦ (cumulant X m μ : ℂ) / (m.factorial : ℂ) *
      (saddlePoint X μ τ ^ m - τ ^ m)) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m + 1) :=
    hz_m_diff.const_mul_left _
  have hpsi_O : (fun τ : ℂ ↦ cramerPsi X μ τ -
      (cumulant X m μ : ℂ) / (m.factorial : ℂ) * τ ^ m) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m + 1) := by
    have hcomb := (hK_z₀.add hsq_diff).add hz_m_coeff
    refine hcomb.congr' (Eventually.of_forall fun τ ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [cramerPsi_def]; ring
  -- Divide out `τ ^ 3` on `𝓝 0` using
  -- `τ ^ 3 * (λ(τ) - γ_m / m! * τ^(m-3)) = ψ(τ) - γ_m / m! * τ^m`.
  obtain ⟨C, hC_ev⟩ := hpsi_O.bound
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  have hev_cont : ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
      ‖cramerSeries X μ τ - (cumulant X m μ : ℂ) / (m.factorial : ℂ) * τ ^ (m - 3)‖ ≤
        C * ‖τ‖ ^ (m - 2) := by
    filter_upwards [nhdsWithin_le_nhds hC_ev, self_mem_nhdsWithin] with τ hτC (hτ0 : τ ≠ 0)
    have hmul : τ ^ 3 * (cramerSeries X μ τ -
        (cumulant X m μ : ℂ) / (m.factorial : ℂ) * τ ^ (m - 3)) =
        cramerPsi X μ τ - (cumulant X m μ : ℂ) / (m.factorial : ℂ) * τ ^ m := by
      rw [mul_sub, pow_three_mul_cramerSeries_eq hX hα hint hbound hmean hsq τ]
      congr 1
      rw [← mul_assoc, mul_comm (τ ^ 3), mul_assoc, ← pow_add, show 3 + (m - 3) = m by omega]
    have hnorm_lhs : ‖τ ^ 3 * (cramerSeries X μ τ -
        (cumulant X m μ : ℂ) / (m.factorial : ℂ) * τ ^ (m - 3))‖ =
        ‖τ‖ ^ 3 * ‖cramerSeries X μ τ -
          (cumulant X m μ : ℂ) / (m.factorial : ℂ) * τ ^ (m - 3)‖ := by
      rw [norm_mul, norm_pow]
    change ‖cramerPsi X μ τ - (cumulant X m μ : ℂ) / (m.factorial : ℂ) * τ ^ m‖ ≤
        C * ‖‖τ‖ ^ (m + 1)‖ at hτC
    rw [← hmul, hnorm_lhs, norm_pow, Real.norm_of_nonneg (norm_nonneg τ)] at hτC
    have hτ3_pos : 0 < ‖τ‖ ^ 3 := pow_pos (norm_pos_iff.mpr hτ0) 3
    have hsplit : C * ‖τ‖ ^ (m + 1) = ‖τ‖ ^ 3 * (C * ‖τ‖ ^ (m - 2)) := by
      rw [mul_left_comm, ← pow_add, show 3 + (m - 2) = m + 1 by omega]
    rw [hsplit] at hτC
    have hle := le_of_mul_le_mul_left hτC hτ3_pos
    simpa [norm_pow, Real.norm_of_nonneg (norm_nonneg τ)] using hle
  -- Extend from `𝓝[≠] 0` to `𝓝 0` by continuity of both sides.
  have hcont_lhs : ContinuousAt (fun τ : ℂ ↦
      ‖cramerSeries X μ τ - (cumulant X m μ : ℂ) / (m.factorial : ℂ) * τ ^ (m - 3)‖) 0 :=
    ((analyticOnNhd_cramerSeries_closedBall hX hα hint hbound hmean hsq 0
      (Metric.mem_closedBall_self (by positivity))).continuousAt.sub
      (continuous_const.mul (continuous_pow (m - 3))).continuousAt).norm
  have hcont_rhs : ContinuousAt (fun τ : ℂ ↦ C * ‖‖τ‖ ^ (m - 2)‖) 0 :=
    (continuous_const.mul (continuous_norm.pow (m - 2)).norm).continuousAt
  have hlim : ‖cramerSeries X μ 0 - (cumulant X m μ : ℂ) / (m.factorial : ℂ) * (0 : ℂ) ^ (m - 3)‖ ≤
      C * ‖‖(0 : ℂ)‖ ^ (m - 2)‖ := by
    have h1 : Tendsto (fun τ : ℂ ↦
        ‖cramerSeries X μ τ - (cumulant X m μ : ℂ) / (m.factorial : ℂ) * τ ^ (m - 3)‖)
        (𝓝[≠] 0) (𝓝 _) := hcont_lhs.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun τ : ℂ ↦ C * ‖‖τ‖ ^ (m - 2)‖) (𝓝[≠] 0) (𝓝 _) :=
      hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto h1 h2 (hev_cont.mono fun τ hτ ↦ by
      simpa [norm_pow, Real.norm_of_nonneg (norm_nonneg τ)] using hτ)
  filter_upwards [eventually_nhdsWithin_iff.mp hev_cont] with τ hτ
  rcases eq_or_ne τ 0 with rfl | hτ0
  · exact hlim
  · simpa [norm_pow, Real.norm_of_nonneg (norm_nonneg τ)] using hτ hτ0

/-- **Cauchy second-derivative bound for `saddlePoint`**:
for $\|\tau\| \le \alpha^3 / 64$, $\|z_0''(\tau)\| \le 2^{12} \alpha^{-3}$. -/
theorem norm_iteratedDeriv_two_saddlePoint_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 64) :
    ‖iteratedDeriv 2 (saddlePoint X μ) τ‖ ≤ 2 ^ 12 * α⁻¹ ^ 3 := by
  set r : ℝ := α ^ 3 / 64
  have hr_pos : 0 < r := by positivity
  have hsub : Metric.closedBall τ r ⊆ Metric.closedBall 0 (α ^ 3 / 32) := fun ξ hξ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri := norm_add_le (ξ - τ) τ
    rw [sub_add_cancel] at htri
    have hτ' : ‖τ‖ ≤ r := hτ
    have h1 : ‖ξ - τ‖ ≤ r := hξ
    have h2 : r + r = α ^ 3 / 32 := by dsimp only [r]; ring
    linarith
  have hdcc : DiffContOnCl ℂ (saddlePoint X μ) (Metric.ball τ r) :=
    (((analyticOnNhd_saddlePoint_closedBall hX hα hint hbound hmean hsq).mono
      hsub).differentiableOn.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  have hC : ∀ ξ ∈ Metric.sphere τ r, ‖saddlePoint X μ ξ‖ ≤ α ^ 3 / 16 := fun ξ hξ ↦ by
    have hξ_mem := hsub (Metric.sphere_subset_closedBall hξ)
    rw [Metric.mem_closedBall, dist_zero_right] at hξ_mem
    exact norm_saddlePoint_le hX hα hint hbound hmean hsq hξ_mem
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr_pos hdcc hC
  calc ‖iteratedDeriv 2 (saddlePoint X μ) τ‖
      ≤ ((2 : ℕ).factorial : ℝ) * (α ^ 3 / 16) / r ^ 2 := hcauchy
    _ = 2 ^ 9 * α⁻¹ ^ 3 := by
        dsimp only [r]
        norm_num [Nat.factorial]
        field_simp [hα.ne']
        ring
    _ ≤ 2 ^ 12 * α⁻¹ ^ 3 := by
        have hpos : 0 ≤ α⁻¹ ^ 3 := by positivity
        have h912 : (2 ^ 9 : ℝ) ≤ 2 ^ 12 := by norm_num
        exact mul_le_mul_of_nonneg_right h912 hpos

/-- **Bound on `cramerPsi`** on $\|\tau\| \le \alpha^3 / 64$:
$\|\psi(\tau)\| \le 700\,\alpha^{-3} \|\tau\|^3$. -/
theorem norm_cramerPsi_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 64) :
    ‖cramerPsi X μ τ‖ ≤ 700 * α⁻¹ ^ 3 * ‖τ‖ ^ 3 := by
  have hA_psi := analyticOnNhd_cramerPsi_closedBall hX hα hint hbound hmean hsq
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * τ ∈ Metric.closedBall (0 : ℂ) (α ^ 3 / 64) := by
    rintro s ⟨hs0, hs1⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs0]
    exact (mul_le_of_le_one_left (norm_nonneg τ) hs1).trans hτ
  have hsub64 : Metric.closedBall (0 : ℂ) (α ^ 3 / 64) ⊆ Metric.closedBall 0 (α ^ 3 / 32) :=
    Metric.closedBall_subset_closedBall (by have : 0 < α ^ 3 := pow_pos hα 3; linarith)
  have hd_path : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ) * τ) τ s := fun s ↦ by
    simpa using ((hasDerivAt_id (s : ℂ)).mul_const τ).comp_ofReal
  have hcont_path : Continuous (fun t : ℝ ↦ (t : ℂ) * τ) :=
    Complex.continuous_ofReal.mul continuous_const
  set M := 2 ^ 12 * α⁻¹ ^ 3 * ‖τ‖ ^ 3
  let h₂ : ℝ → ℂ := fun s ↦ τ ^ 2 * iteratedDeriv 2 (cramerPsi X μ) ((s : ℂ) * τ)
  have hh₂_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h₂ s‖ ≤ M * s ^ 1 / 1! :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := h₂) (f' := fun s ↦ τ ^ 3 * iteratedDeriv 3 (cramerPsi X μ) ((s : ℂ) * τ))
      (B := fun s ↦ M * s ^ 1 / 1!) (B' := fun s ↦ M * 1 / 1!)
      (fun s hs ↦ by
        have hdiff2 : DifferentiableAt ℂ (iteratedDeriv 2 (cramerPsi X μ)) ((s : ℂ) * τ) := by
          rw [iteratedDeriv_eq_iterate]
          exact (hA_psi.iterated_deriv 2 _ (hsub64 (hmem s hs))).differentiableAt
        exact ((hdiff2.continuousAt.comp_of_eq hcont_path.continuousAt rfl).const_mul
          (τ ^ 2)).continuousWithinAt)
      (fun s hs ↦ by
        have hD : DifferentiableAt ℂ (iteratedDeriv 2 (cramerPsi X μ)) ((s : ℂ) * τ) := by
          rw [iteratedDeriv_eq_iterate]
          exact (hA_psi.iterated_deriv 2 _
            (hsub64 (hmem s (Set.Ico_subset_Icc_self hs)))).differentiableAt
        have hdiff2 : HasDerivAt (iteratedDeriv 2 (cramerPsi X μ))
            (iteratedDeriv 3 (cramerPsi X μ) ((s : ℂ) * τ)) ((s : ℂ) * τ) := by
          have hd_eq : deriv (iteratedDeriv 2 (cramerPsi X μ)) ((s : ℂ) * τ) =
              iteratedDeriv 3 (cramerPsi X μ) ((s : ℂ) * τ) := by
            have hs := congrFun (iteratedDeriv_succ (n := 2) (f := cramerPsi X μ)) ((s : ℂ) * τ)
            exact hs.symm
          exact hd_eq ▸ hD.hasDerivAt
        have hc : HasDerivAt (fun t : ℝ ↦ τ ^ 2 * iteratedDeriv 2 (cramerPsi X μ) ((t : ℂ) * τ))
            (τ ^ 3 * iteratedDeriv 3 (cramerPsi X μ) ((s : ℂ) * τ)) s := by
          have h1 := (hdiff2.comp s (hd_path s)).const_mul (τ ^ 2)
          refine h1.congr_deriv ?_
          change τ ^ 2 * (iteratedDeriv 3 (cramerPsi X μ) (↑s * τ) * τ) = _
          ring
        exact hc.hasDerivWithinAt)
      (by
        have h0 := iteratedDeriv_two_cramerPsi hX hα hint hbound hmean hsq
          (by rw [norm_zero]; positivity)
        have hd0 := deriv_saddlePoint_zero hX hα hint hbound hmean hsq
        simp only [h₂, Complex.ofReal_zero, zero_mul, h0, hd0, sub_self, mul_zero, norm_zero,
          pow_one, Nat.factorial_one, Nat.cast_one, div_one, le_refl])
      (fun s ↦ by
        convert (((hasDerivAt_pow 1 s).const_mul M).div_const (1! : ℝ)) using 1
        simp)
      (fun s hs ↦ by
        have hs_norm : ‖(s : ℂ) * τ‖ ≤ α ^ 3 / 64 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hmem s (Set.Ico_subset_Icc_self hs)
        have hs_norm32 : ‖(s : ℂ) * τ‖ ≤ α ^ 3 / 32 :=
          hs_norm.trans (by have : 0 < α ^ 3 := pow_pos hα 3; linarith)
        rw [norm_mul, norm_pow,
          iteratedDeriv_three_cramerPsi hX hα hint hbound hmean hsq hs_norm32, norm_neg]
        have hbd := norm_iteratedDeriv_two_saddlePoint_le hX hα hint hbound hmean hsq hs_norm
        have h1 : ‖τ‖ ^ 3 * ‖iteratedDeriv 2 (saddlePoint X μ) ((s : ℂ) * τ)‖ ≤
            ‖τ‖ ^ 3 * (2 ^ 12 * α⁻¹ ^ 3) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
        have heq : ‖τ‖ ^ 3 * (2 ^ 12 * α⁻¹ ^ 3) = M * 1 / (1! : ℝ) := by
          simp only [M, Nat.factorial_one, Nat.cast_one, div_one]; ring
        exact h1.trans_eq heq)
  let h₁ : ℝ → ℂ := fun s ↦ τ * deriv (cramerPsi X μ) ((s : ℂ) * τ)
  have hh₁_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h₁ s‖ ≤ M * s ^ 2 / 2! :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := h₁) (f' := h₂) (B := fun s ↦ M * s ^ 2 / 2!) (B' := fun s ↦ M * s ^ 1 / 1!)
      (fun s hs ↦ by
        have hdiff1 : DifferentiableAt ℂ (deriv (cramerPsi X μ)) ((s : ℂ) * τ) :=
          (hA_psi.deriv _ (hsub64 (hmem s hs))).differentiableAt
        exact ((hdiff1.continuousAt.comp_of_eq hcont_path.continuousAt rfl).const_mul
          τ).continuousWithinAt)
      (fun s hs ↦ by
        have hdiff1 : HasDerivAt (deriv (cramerPsi X μ))
            (iteratedDeriv 2 (cramerPsi X μ) ((s : ℂ) * τ)) ((s : ℂ) * τ) := by
          have hd_eq : deriv (deriv (cramerPsi X μ)) ((s : ℂ) * τ) =
              iteratedDeriv 2 (cramerPsi X μ) ((s : ℂ) * τ) := by
            rw [iteratedDeriv_succ, iteratedDeriv_one]
          have h := (hA_psi.deriv _
            (hsub64 (hmem s (Set.Ico_subset_Icc_self hs)))).differentiableAt.hasDerivAt
          rwa [← hd_eq]
        have hc : HasDerivAt (fun t : ℝ ↦ τ * deriv (cramerPsi X μ) ((t : ℂ) * τ)) (h₂ s) s := by
          refine ((hdiff1.comp s (hd_path s)).const_mul τ).congr_deriv ?_
          dsimp only [h₂]; ring
        exact hc.hasDerivWithinAt)
      (by simp only [h₁, Complex.ofReal_zero, zero_mul,
        deriv_cramerPsi hX hα hint hbound hmean hsq (by rw [norm_zero]; positivity),
        saddlePoint_zero hX hα hint hmean hsq, sub_self, mul_zero, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, le_refl])
      (fun s ↦ by
        convert (((hasDerivAt_pow 2 s).const_mul M).div_const (2! : ℝ)) using 1
        norm_num [Nat.factorial]; ring)
      (fun s hs ↦ hh₂_bound s (Set.Ico_subset_Icc_self hs))
  let h₀ : ℝ → ℂ := fun s ↦ cramerPsi X μ ((s : ℂ) * τ)
  have hh₀_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h₀ s‖ ≤ M * s ^ 3 / 3! :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := h₀) (f' := h₁) (B := fun s ↦ M * s ^ 3 / 3!) (B' := fun s ↦ M * s ^ 2 / 2!)
      (fun s hs ↦ by
        have hdiff0 : DifferentiableAt ℂ (cramerPsi X μ) ((s : ℂ) * τ) :=
          (hA_psi _ (hsub64 (hmem s hs))).differentiableAt
        exact (hdiff0.continuousAt.comp_of_eq hcont_path.continuousAt rfl).continuousWithinAt)
      (fun s hs ↦ by
        have hdiff0 : HasDerivAt (cramerPsi X μ) (deriv (cramerPsi X μ) ((s : ℂ) * τ))
            ((s : ℂ) * τ) :=
          (hA_psi _ (hsub64 (hmem s (Set.Ico_subset_Icc_self hs)))).differentiableAt.hasDerivAt
        have hc : HasDerivAt (fun t : ℝ ↦ cramerPsi X μ ((t : ℂ) * τ)) (h₁ s) s := by
          refine (hdiff0.comp s (hd_path s)).congr_deriv ?_
          dsimp only [h₁]; ring
        exact hc.hasDerivWithinAt)
      (by simp [h₀, cramerPsi_zero hX hα hint hmean hsq])
      (fun s ↦ by
        convert (((hasDerivAt_pow 3 s).const_mul M).div_const (3! : ℝ)) using 1
        norm_num [Nat.factorial]; ring)
      (fun s hs ↦ hh₁_bound s (Set.Ico_subset_Icc_self hs))
  have h1 := hh₀_bound 1 ⟨zero_le_one, le_rfl⟩
  simp only [h₀, Complex.ofReal_one, one_mul, one_pow, mul_one] at h1
  norm_num [M, Nat.factorial] at h1
  have hnon : 0 ≤ α⁻¹ ^ 3 * ‖τ‖ ^ 3 := by positivity
  calc ‖cramerPsi X μ τ‖ ≤ 4096 * (α ^ 3)⁻¹ * ‖τ‖ ^ 3 / 6 := h1
    _ = (4096 / 6 : ℝ) * (α⁻¹ ^ 3 * ‖τ‖ ^ 3) := by rw [← inv_pow]; ring
    _ ≤ 700 * (α⁻¹ ^ 3 * ‖τ‖ ^ 3) := by gcongr; norm_num
    _ = 700 * α⁻¹ ^ 3 * ‖τ‖ ^ 3 := by ring

/-- **Quantitative bound on Cramér's series**: for every $\tau \in \mathbb{C}$
with $\|\tau\| \le \alpha^3 / 64$, $\|\lambda(\tau)\| \le 700\,\alpha^{-3}$. -/
theorem norm_cramerSeries_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 64) :
    ‖cramerSeries X μ τ‖ ≤ 700 * α⁻¹ ^ 3 := by
  by_cases hτ0 : τ = 0
  · subst hτ0
    have h0 : ‖(0 : ℂ)‖ ≤ α / 16 := by rw [norm_zero]; positivity
    have hK3 := norm_iteratedDeriv_three_complexCGF_le hX hα hint hbound h0
    have h0_int := zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint
    rw [iteratedDeriv_complexCGF_zero_eq_cumulant h0_int 3] at hK3
    rw [cramerSeries_zero hX hα hint hbound hmean hsq, norm_div, Complex.norm_ofNat]
    have hnorm3 : ‖(cumulant X 3 μ : ℂ)‖ ≤ 8 * α⁻¹ ^ 3 := by
      simpa [div_eq_mul_inv, inv_pow] using hK3
    linarith [show (0 : ℝ) ≤ α⁻¹ ^ 3 by positivity]
  · have hpsi := norm_cramerPsi_le hX hα hint hbound hmean hsq hτ
    have hmul : ‖cramerSeries X μ τ‖ * ‖τ‖ ^ 3 = ‖cramerPsi X μ τ‖ := by
      rw [mul_comm, ← norm_pow, ← norm_mul,
        pow_three_mul_cramerSeries_eq hX hα hint hbound hmean hsq τ]
    rw [← hmul] at hpsi
    have hτ3_pos : 0 < ‖τ‖ ^ 3 := pow_pos (norm_pos_iff.mpr hτ0) 3
    exact le_of_mul_le_mul_right hpsi hτ3_pos

end Proposition53And55

end CramerSeries

end Papers.arxiv_2208_09534
