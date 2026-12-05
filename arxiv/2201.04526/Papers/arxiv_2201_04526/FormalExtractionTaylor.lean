module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Nikolaev, "Borel Summability for
   Nonlinear Differential Systems on Characteristic Domains", arXiv:2201.04526 (v4),
   https://arxiv.org/abs/2201.04526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelDisc
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Taylor-Coefficient and Composition-Truncation Helpers for Formal Extraction

Provides the Cauchy/Taylor uniform Gevrey-$1$ bound (`hasUniformGevrey1On_analytic_taylor`) and
degree-$d$ polynomial composition truncation invariance (`iteratedDeriv_comp_trunc_eq`) used by
`FormalExtraction`.
-/

public section

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped BigOperators Complex

namespace Papers.arxiv_2201_04526

open Finset (range sum_congr sum_range_succ')
open Complex (norm_real norm_natCast)

section FormalExtractionTaylor

private lemma norm_iteratedDeriv_le_of_closedBall' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {φ : ℂ → E} {w₀ : ℂ} {r K : ℝ} (hr : 0 < r)
    (hφ : DifferentiableOn ℂ φ (Metric.closedBall w₀ r))
    (hb : ∀ w ∈ Metric.sphere w₀ r, ‖φ w‖ ≤ K) (n : ℕ) :
    ‖iteratedDeriv n φ w₀‖ ≤ (n.factorial : ℝ) * K / r ^ n := by
  have hcauchy := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hr n hφ
  have hnorm_circ : ‖∮ w in C(w₀, r), (1 / (w - w₀) ^ (n + 1)) • φ w‖ ≤
      2 * Real.pi * r * (K / r ^ (n + 1)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun w hw ↦ ?_
    have hw_norm : ‖w - w₀‖ = r := by simpa [dist_eq_norm] using hw
    rw [norm_smul, one_div, norm_inv, norm_pow, hw_norm, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hb w hw) (by positivity)
  have hnorm_lhs : ‖(2 * (Real.pi : ℂ) * Complex.I / (n.factorial : ℂ)) • iteratedDeriv n φ w₀‖ =
      (2 * Real.pi / (n.factorial : ℝ)) * ‖iteratedDeriv n φ w₀‖ := by
    rw [norm_smul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast]
  rw [hcauchy, hnorm_lhs] at hnorm_circ
  have hrhs_eq : 2 * Real.pi * r * (K / r ^ (n + 1)) =
      (2 * Real.pi / (n.factorial : ℝ)) * ((n.factorial : ℝ) * K / r ^ n) := by
    rw [pow_succ']; field_simp [hr.ne', (Nat.cast_pos.mpr n.factorial_pos).ne', Real.two_pi_pos.ne']
  rw [hrhs_eq] at hnorm_circ
  exact le_of_mul_le_mul_left hnorm_circ (by positivity)

private lemma analyticAt_of_diff_on {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set E} (hU : IsOpen U) {g : E → F} (hg : DifferentiableOn ℂ g U) {x : E} (hx : x ∈ U) :
    AnalyticAt ℂ g x :=
  hg.analyticAt_of_finiteDimensional (hU.mem_nhds hx)

/-- A holomorphic function on `Metric.ball 0 r` admits its Taylor series as a uniform Gevrey-$1$
expansion on `Metric.ball 0 (r / 2)`. -/
theorem hasUniformGevrey1On_analytic_taylor {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {g : ℂ → E} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) :
    HasUniformGevrey1On (Metric.ball 0 (r / 2)) g
      (fun k ↦ (k.factorial : ℂ)⁻¹ • iteratedDeriv k g 0) := by
  have hr34 : r * (3 / 4 : ℝ) < r := by linarith
  have hmem34 : ((r * (3 / 4 : ℝ) : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hr34
  have hsum := Complex.hasSum_taylorSeries_on_ball hg hmem34
  obtain ⟨B, _, hB⟩ := (Metric.isBounded_range_of_tendsto _
    hsum.summable.tendsto_atTop_zero).subset_closedBall_lt 0 0
  have hterm (k : ℕ) : ‖((k.factorial : ℂ)⁻¹ • iteratedDeriv k g 0)‖ ≤ B * (4 / (3 * r)) ^ k := by
    have hb := hB ⟨k, rfl⟩; rw [mem_closedBall_zero_iff] at hb
    simp only [sub_zero, norm_smul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ r * (3 / 4))] at hb ⊢
    have hpow : (r * (3 / 4)) ^ k * (4 / (3 * r)) ^ k = 1 := by
      rw [← mul_pow]; convert one_pow k using 2; field_simp [hr.ne']
    calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k g 0‖
        = (k.factorial : ℝ)⁻¹ * (((r * (3 / 4)) ^ k * (4 / (3 * r)) ^ k) *
            ‖iteratedDeriv k g 0‖) := by rw [hpow, one_mul]
      _ = ((k.factorial : ℝ)⁻¹ * (r * (3 / 4)) ^ k * ‖iteratedDeriv k g 0‖) *
            (4 / (3 * r)) ^ k := by ring
      _ ≤ B * (4 / (3 * r)) ^ k := by
          gcongr; simpa [mul_assoc, mul_left_comm ((r * (3 / 4)) ^ k)] using hb
  rw [hasUniformGevrey1On_iff]
  refine ⟨3 * max B 1, by positivity, 4 / (3 * r), by positivity, fun n z hz ↦ ?_⟩
  have hz_lt : ‖z‖ < r := (mem_ball_zero_iff.mp hz).trans (half_lt_self hr)
  have hsz := Complex.hasSum_taylorSeries_on_ball hg (mem_ball_zero_iff.mpr hz_lt)
  have hrem := (hsz.summable.sum_add_tsum_nat_add n).trans hsz.tsum_eq
  have hsub : g z - ∑ k ∈ range n, z ^ k • ((k.factorial : ℂ)⁻¹ • iteratedDeriv k g 0) =
      ∑' j : ℕ, z ^ (j + n) • (((j + n).factorial : ℂ)⁻¹ • iteratedDeriv (j + n) g 0) := by
    simp only [sub_zero] at hrem
    have hrem' : (∑ k ∈ range n, z ^ k • ((k.factorial : ℂ)⁻¹ • iteratedDeriv k g 0)) +
        ∑' j : ℕ, z ^ (j + n) • (((j + n).factorial : ℂ)⁻¹ • iteratedDeriv (j + n) g 0) = g z := by
      rw [← hrem]
      refine congrArg₂ (· + ·) (sum_congr rfl fun k _ ↦ smul_comm _ _ _)
        (tsum_congr fun j ↦ smul_comm _ _ _)
    exact sub_eq_of_eq_add' hrem'.symm
  have hrq : ‖z‖ * (4 / (3 * r)) ≤ 2 / 3 := by
    have hz2 := (mem_ball_zero_iff.mp hz).le
    calc ‖z‖ * (4 / (3 * r)) ≤ (r / 2) * (4 / (3 * r)) :=
          mul_le_mul_of_nonneg_right hz2 (by positivity)
      _ = 2 / 3 := by field_simp [hr.ne']; norm_num
  have hgeom : Summable fun j : ℕ ↦ (max B 1 * (4 / (3 * r)) ^ n * ‖z‖ ^ n) * (2 / 3 : ℝ) ^ j :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hbd_j (j : ℕ) : ‖z ^ (j + n) • (((j + n).factorial : ℂ)⁻¹ • iteratedDeriv (j + n) g 0)‖ ≤
      (max B 1 * (4 / (3 * r)) ^ n * ‖z‖ ^ n) * (2 / 3 : ℝ) ^ j := by
    rw [norm_smul, norm_pow]
    calc ‖z‖ ^ (j + n) * ‖((j + n).factorial : ℂ)⁻¹ • iteratedDeriv (j + n) g 0‖
        ≤ ‖z‖ ^ (j + n) * (B * (4 / (3 * r)) ^ (j + n)) :=
          mul_le_mul_of_nonneg_left (hterm (j + n)) (by positivity)
      _ ≤ ‖z‖ ^ (j + n) * (max B 1 * (4 / (3 * r)) ^ (j + n)) := by gcongr; exact le_max_left B 1
      _ = (max B 1 * (4 / (3 * r)) ^ n * ‖z‖ ^ n) * (‖z‖ * (4 / (3 * r))) ^ j := by
          rw [pow_add, pow_add, mul_pow]; ring
      _ ≤ (max B 1 * (4 / (3 * r)) ^ n * ‖z‖ ^ n) * (2 / 3 : ℝ) ^ j := by gcongr
  have hs_n := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd_j
  rw [hsub]
  refine (norm_tsum_le_tsum_norm hs_n).trans ((hs_n.tsum_le_tsum hbd_j hgeom).trans ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num),
    show (1 - 2 / 3 : ℝ)⁻¹ = 3 by norm_num]
  have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  calc max B 1 * (4 / (3 * r)) ^ n * ‖z‖ ^ n * 3
      = (3 * max B 1) * (4 / (3 * r)) ^ n * 1 * ‖z‖ ^ n := by ring
    _ ≤ (3 * max B 1) * (4 / (3 * r)) ^ n * (n.factorial : ℝ) * ‖z‖ ^ n := by gcongr

/-- The `d`-th derivative at `0` of `h ↦ G (∑ j ≤ m, h^j • c j)` depends only on `j ≤ d`. -/
theorem iteratedDeriv_comp_trunc_eq {N : ℕ} {U_y : Set (Fin N → ℂ)} (hUy : IsOpen U_y)
    {G : (Fin N → ℂ) → (Fin N → ℂ)} (hG : DifferentiableOn ℂ G U_y)
    {c : ℕ → Fin N → ℂ} (hc0 : c 0 ∈ U_y) {d m : ℕ} (hdm : d ≤ m) :
    iteratedDeriv d (fun h : ℂ ↦ G (∑ j ∈ range (m + 1), h ^ j • c j)) 0 =
      iteratedDeriv d (fun h : ℂ ↦ G (∑ j ∈ range (d + 1), h ^ j • c j)) 0 := by
  let P_m (h : ℂ) := ∑ j ∈ range (m + 1), h ^ j • c j
  let P_d (h : ℂ) := ∑ j ∈ range (d + 1), h ^ j • c j
  let P_tail (h : ℂ) := ∑ j ∈ Finset.Ico (d + 1) (m + 1), h ^ (j - (d + 1)) • c j
  have hP_split (h : ℂ) : P_m h = P_d h + h ^ (d + 1) • P_tail h := by
    dsimp [P_m, P_d, P_tail]
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hdm), Finset.smul_sum]
    congr 1; refine sum_congr rfl fun j hj ↦ ?_
    have hj1 := (Finset.mem_Ico.mp hj).1
    rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hj1]
  have hP_m0 : P_m 0 = c 0 := by simp [P_m, sum_range_succ']
  have hP_d0 : P_d 0 = c 0 := by simp [P_d, sum_range_succ']
  have hG_an : AnalyticAt ℂ G (c 0) := analyticAt_of_diff_on hUy hG hc0
  have hPm_an : AnalyticAt ℂ (fun h ↦ G (P_m h)) 0 := hG_an.comp_of_eq
    (Finset.analyticAt_fun_sum _ fun j _ ↦ (analyticAt_id.pow j).smul analyticAt_const) hP_m0
  have hPd_an : AnalyticAt ℂ (fun h ↦ G (P_d h)) 0 := hG_an.comp_of_eq
    (Finset.analyticAt_fun_sum _ fun j _ ↦ (analyticAt_id.pow j).smul analyticAt_const) hP_d0
  let diff := fun h : ℂ ↦ G (P_m h) - G (P_d h)
  have hdiff_an : AnalyticAt ℂ diff 0 := hPm_an.sub hPd_an
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (hdiff_an.eventually_analyticAt.mono
    fun _ h ↦ h.differentiableAt)
  let K_G : ℝ := 1
  have hK_G := hG_an.hasStrictFDerivAt.isLittleO.bound zero_lt_one
  obtain ⟨δ₂, hδ₂, hK₂⟩ := Metric.mem_nhds_iff.mp (by
    have ht1 : Tendsto P_m (𝓝 0) (𝓝 (c 0)) :=
      hP_m0 ▸ (by fun_prop : Continuous P_m).continuousAt.tendsto
    have ht2 : Tendsto P_d (𝓝 0) (𝓝 (c 0)) :=
      hP_d0 ▸ (by fun_prop : Continuous P_d).continuousAt.tendsto
    have ht : Tendsto (fun h : ℂ ↦ (P_m h, P_d h)) (𝓝 0) (𝓝 (c 0, c 0)) :=
      ht1.prodMk_nhds ht2
    exact ht.eventually hK_G : ∀ᶠ h in 𝓝 (0 : ℂ),
      ‖G (P_m h) - G (P_d h) - fderiv ℂ G (c 0) (P_m h - P_d h)‖ ≤ K_G * ‖P_m h - P_d h‖)
  obtain ⟨B_t, hB_t⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (by fun_prop : Continuous P_tail).continuousOn
  have hdiff_bd : ‖iteratedDeriv d diff 0‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ρ := min (r₁ / 2) (min (δ₂ / 2) (min 1 (ε / ((d.factorial : ℝ) *
      ((‖fderiv ℂ G (c 0)‖ + K_G) * max B_t 0 + 1) + 1))))
    have hρ : 0 < ρ := lt_min (half_pos hr₁) (lt_min (half_pos hδ₂) (lt_min zero_lt_one (by
      positivity)))
    have hcl : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) r₁ :=
      closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₁))
    have hsp : ∀ w ∈ sphere (0 : ℂ) ρ,
        ‖diff w‖ ≤ ((‖fderiv ℂ G (c 0)‖ + K_G) * max B_t 0 + 1) * ρ ^ (d + 1) := fun w hw ↦ by
      have hwρ : ‖w‖ = ρ := mem_sphere_zero_iff_norm.mp hw
      have hw1 : w ∈ closedBall (0 : ℂ) 1 :=
        mem_closedBall_zero_iff.mpr (hwρ.le.trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
      have hw2 : w ∈ ball (0 : ℂ) δ₂ :=
        mem_ball_zero_iff.mpr (hwρ.trans_lt ((min_le_right _ _).trans_lt
          ((min_le_left _ _).trans_lt (half_lt_self hδ₂))))
      have hsub_bd : ‖P_m w - P_d w‖ ≤ max B_t 0 * ρ ^ (d + 1) := by
        rw [hP_split w, add_sub_cancel_left, norm_smul, norm_pow, hwρ, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hB_t w hw1).trans (le_max_left _ _)) (by positivity)
      have h1 := hK₂ hw2
      have h2 : ‖G (P_m w) - G (P_d w)‖ ≤ (‖fderiv ℂ G (c 0)‖ + K_G) * ‖P_m w - P_d w‖ :=
        calc ‖G (P_m w) - G (P_d w)‖
            = ‖(G (P_m w) - G (P_d w) - fderiv ℂ G (c 0) (P_m w - P_d w)) +
                fderiv ℂ G (c 0) (P_m w - P_d w)‖ := by abel_nf
          _ ≤ ‖G (P_m w) - G (P_d w) - fderiv ℂ G (c 0) (P_m w - P_d w)‖ +
                ‖fderiv ℂ G (c 0) (P_m w - P_d w)‖ := norm_add_le _ _
          _ ≤ K_G * ‖P_m w - P_d w‖ + ‖fderiv ℂ G (c 0)‖ * ‖P_m w - P_d w‖ :=
                add_le_add h1 (ContinuousLinearMap.le_opNorm _ _)
          _ = (‖fderiv ℂ G (c 0)‖ + K_G) * ‖P_m w - P_d w‖ := by ring
      exact h2.trans ((mul_le_mul_of_nonneg_left hsub_bd (by positivity)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    have hca := norm_iteratedDeriv_le_of_closedBall' hρ
      (fun _ hw ↦ (hball₁ (hcl hw)).differentiableWithinAt) hsp d
    have hle : d.factorial * (((‖fderiv ℂ G (c 0)‖ + K_G) * max B_t 0 + 1) * ρ ^ (d + 1)) /
        ρ ^ d ≤ ε := by
      rw [pow_succ, div_eq_mul_inv,
        show d.factorial * (((‖fderiv ℂ G (c 0)‖ + K_G) * max B_t 0 + 1) * (ρ ^ d * ρ)) *
            (ρ ^ d)⁻¹ =
          (d.factorial * ((‖fderiv ℂ G (c 0)‖ + K_G) * max B_t 0 + 1)) * ρ by
          field_simp [hρ.ne']]
      have hρ_le :
          ρ ≤ ε / ((d.factorial : ℝ) * ((‖fderiv ℂ G (c 0)‖ + K_G) * max B_t 0 + 1) + 1) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      calc _ ≤ ((d.factorial : ℝ) * ((‖fderiv ℂ G (c 0)‖ + K_G) * max B_t 0 + 1) + 1) * ρ := by
            nlinarith [hρ]
        _ ≤ ε := (mul_le_mul_of_nonneg_left hρ_le (by positivity)).trans_eq (mul_div_cancel₀ _
            (by positivity))
    exact hca.trans (hle.trans (by linarith))
  have hd0 : iteratedDeriv d diff 0 = 0 := norm_eq_zero.mp (le_antisymm hdiff_bd (norm_nonneg _))
  have hsub_d : iteratedDeriv d diff 0 =
      iteratedDeriv d (fun h ↦ G (P_m h)) 0 - iteratedDeriv d (fun h ↦ G (P_d h)) 0 :=
    iteratedDeriv_fun_sub (hPm_an.contDiffAt.of_le le_top) (hPd_an.contDiffAt.of_le le_top)
  exact sub_eq_zero.mp (hsub_d.symm.trans hd0)

end FormalExtractionTaylor

end Papers.arxiv_2201_04526
