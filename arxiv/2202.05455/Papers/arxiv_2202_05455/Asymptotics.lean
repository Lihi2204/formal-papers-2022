module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Deepest nodes in marked
   ordered trees", arXiv:2202.05455 (v2), https://arxiv.org/abs/2202.05455. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05455.DeltaAnalysis
public import Papers.arxiv_2202_05455.Trees

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Singularity Transfer and Asymptotic Average Number of Deepest Nodes

This module bridges the formal power series generating functions of `GeneratingFunctions` and
`Trees` with the complex-analytic $\Delta$-domain expansions of `DeltaAnalysis`, applies
Flajolet–Odlyzko singularity transfer
(`Combinatorics.Analytic.isEquivalent_coeff_of_deltaDomain_real`)
to establish the main asymptotic theorems of Helmut Prodinger's paper
*"Deepest nodes in marked ordered trees"* (`arXiv:2202.05455v2`, Section 4), and verifies the
illustrative example in Figures 1–3.

## Main declarations

- `Papers.arxiv_2202_05455.ball_one_fifth_subset_deltaOpt`: the open disc
  $\{z \in \mathbb{C} : |z| < 1/5\}$ is contained in `Δ_opt`.
- `Papers.arxiv_2202_05455.hasSum_AComplex_treesOfSize` and
  `Papers.arxiv_2202_05455.hasSum_DComplex_deepestNodes`: Taylor series convergence of
  `AComplex z` and `DComplex z` on $\{z \in \mathbb{C} : |z| < 1/5\}$ to the exact tree counts
  and total deepest-node sums.
- `Papers.arxiv_2202_05455.treesOfSize_card_asymptotic` and
  `Papers.arxiv_2202_05455.skewDyckPath_card_asymptotic`:
  $|\mathcal{T}_n| \sim \frac{5^n}{2\sqrt{5\pi}\, n^{3/2}}$ and
  $|\mathcal{S}_n| \sim \frac{5^{n+1}}{2\sqrt{5\pi}\, n^{3/2}}$.
- `Papers.arxiv_2202_05455.sum_deepestNodes_asymptotic`:
  $\sum_{T \in \mathcal{T}_n} \mathrm{deep}(T) \sim \frac{\sqrt{5}\, 5^n}{6\sqrt{\pi}\, n^{3/2}}$.
- `Papers.arxiv_2202_05455.tendsto_avgDeepestNodes_atTop`: Prodinger's Theorem 2, proving that
  the average number of deepest nodes across marked ordered trees of size $n$ converges to
  $\frac{5}{3}$ as $n \to \infty$.
- `Papers.arxiv_2202_05455.bigtreeExample` and
  `Papers.arxiv_2202_05455.fig_bigtree_witness`: formal verification of the 16-node marked
  ordered tree and corresponding decorated and skew Dyck paths in Figures 1–3 of
  `arXiv:2202.05455v2`.

## Source correspondence

- Section 1 (`Figures 1–3`): `bigtreeExample`, `fig_bigtree_witness`.
- Section 4 (`Asymptotics`, Theorem 2): `ball_one_fifth_subset_deltaOpt`,
  `hasSum_AComplex_treesOfSize`, `hasSum_DComplex_deepestNodes`,
  `treesOfSize_card_asymptotic`, `skewDyckPath_card_asymptotic`, `sum_deepestNodes_asymptotic`,
  `tendsto_avgDeepestNodes_atTop`.

## Formalization Notes

None in this module; see `Papers.arxiv_2202_05455.section4_lambert_constant_limit` and
`Papers.arxiv_2202_05455.section4_intermediate_expansion_counterexample` for the Mellin $s = 2$
pole residue in the intermediate Section 4 expansion.
-/

public section

open Asymptotics Combinatorics Combinatorics.Analytic Complex Filter Metric Real
open scoped Nat Polynomial PowerSeries Topology Asymptotics

namespace Papers.arxiv_2202_05455

/-! ### Part 1: Analytic Taylor Series Algebra and Disc Inclusion -/

section TaylorBridge

private noncomputable def taylorSeries (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n : ℕ ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n f 0

private lemma coeff_taylorSeries (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (taylorSeries f) = (n ! : ℂ)⁻¹ * iteratedDeriv n f 0 :=
  PowerSeries.coeff_mk _ _

private lemma constantCoeff_taylorSeries (f : ℂ → ℂ) :
    PowerSeries.constantCoeff (taylorSeries f) = f 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_taylorSeries]
  simp

private lemma taylorSeries_congr {f g : ℂ → ℂ} (hfg : f =ᶠ[𝓝 (0 : ℂ)] g) :
    taylorSeries f = taylorSeries g := by
  ext n
  rw [coeff_taylorSeries, coeff_taylorSeries, hfg.iteratedDeriv_eq n]

private lemma taylorSeries_const (c : ℂ) :
    taylorSeries (fun _ : ℂ ↦ c) = PowerSeries.C c := by
  ext n
  rcases n with _ | n
  · simp [coeff_taylorSeries]
  · simp [coeff_taylorSeries, iteratedDeriv_const]

private lemma taylorSeries_id :
    taylorSeries (fun z : ℂ ↦ z) = PowerSeries.X := by
  ext n
  rw [coeff_taylorSeries, PowerSeries.coeff_X]
  have hid : (fun z : ℂ ↦ z) = id := rfl
  rw [hid, iteratedDeriv_id]
  rcases n with _ | _ | n <;> simp

private lemma analyticAt_fun_id : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 :=
  analyticAt_id

private lemma taylorSeries_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (fun z ↦ f z + g z) = taylorSeries f + taylorSeries g := by
  ext n
  simp only [coeff_taylorSeries, map_add]
  have hfg : (fun z ↦ f z + g z) = f + g := rfl
  rw [hfg, iteratedDeriv_add (hf.contDiffAt (n := n)) (hg.contDiffAt (n := n)), mul_add]

private lemma taylorSeries_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (fun z ↦ f z - g z) = taylorSeries f - taylorSeries g := by
  ext n
  simp only [coeff_taylorSeries, map_sub]
  have hfg : (fun z ↦ f z - g z) = f - g := rfl
  rw [hfg, iteratedDeriv_sub (hf.contDiffAt (n := n)) (hg.contDiffAt (n := n)), mul_sub]

private lemma taylorSeries_const_mul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) :
    taylorSeries (fun z ↦ c * f z) = PowerSeries.C c * taylorSeries f := by
  ext n
  simp only [coeff_taylorSeries, PowerSeries.coeff_C_mul]
  rw [iteratedDeriv_const_mul c (hf.contDiffAt (n := n))]
  ring

private lemma taylorSeries_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (fun z ↦ f z * g z) = taylorSeries f * taylorSeries g := by
  ext n
  have hfg : (fun z ↦ f z * g z) = f * g := rfl
  rw [coeff_taylorSeries, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    hfg, iteratedDeriv_mul (hf.contDiffAt (n := n)) (hg.contDiffAt (n := n)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coeff_taylorSeries, coeff_taylorSeries]
  have hchoose :
      (n.choose i : ℂ) * (i ! : ℂ) * ((n - i)! : ℂ) = (n ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.mp hi)
  have hn0 : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hi0 : (i ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  field_simp [hn0, hi0, hni0]
  rw [← hchoose]
  ring

private lemma taylorSeries_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    taylorSeries (fun z ↦ f z ^ k) = (taylorSeries f) ^ k := by
  induction k with
  | zero => simp [taylorSeries_const]
  | succ k ih =>
    simp only [pow_succ]
    rw [taylorSeries_mul (hf.fun_pow k) hf, ih]

private lemma taylorSeries_inv {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 ≠ 0) :
    taylorSeries (fun z ↦ (f z)⁻¹) = Ring.inverse (taylorSeries f) := by
  have hinv : AnalyticAt ℂ (fun z ↦ (f z)⁻¹) 0 := hf.fun_inv hf0
  have hmul_fn : (fun z ↦ (f z)⁻¹ * f z) =ᶠ[𝓝 (0 : ℂ)] (fun _ ↦ 1) :=
    (hf.continuousAt.eventually_ne hf0).mono fun z hz ↦ inv_mul_cancel₀ hz
  have hmul : taylorSeries (fun z ↦ (f z)⁻¹) * taylorSeries f = 1 := by
    rw [← taylorSeries_mul hinv hf, taylorSeries_congr hmul_fn, taylorSeries_const, map_one]
  have hu : IsUnit (taylorSeries f) := PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [constantCoeff_taylorSeries]; exact Ne.isUnit hf0)
  rw [← one_mul (Ring.inverse (taylorSeries f)), ← hmul, mul_assoc,
    Ring.mul_inverse_cancel _ hu, mul_one]

private lemma taylorSeries_eq_const_add_X_mul_dslope {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) :
    taylorSeries F = PowerSeries.C (F 0) + PowerSeries.X * taylorSeries (dslope F 0) := by
  have hdecomp : F = fun w ↦ F 0 + w * dslope F 0 w := by
    ext w
    linear_combination -sub_smul_dslope F 0 w
  conv_lhs => rw [hdecomp]
  rw [taylorSeries_add analyticAt_const (analyticAt_fun_id.fun_mul (hF.dslope 0)),
    taylorSeries_const, taylorSeries_mul analyticAt_fun_id (hF.dslope 0), taylorSeries_id]

private lemma taylorSeries_comp {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) :
    taylorSeries (fun z ↦ F (g z)) = (taylorSeries F).subst (taylorSeries g) := by
  have hg_cc : (taylorSeries g).constantCoeff = 0 := by rw [constantCoeff_taylorSeries, hg0]
  have hs : PowerSeries.HasSubst (taylorSeries g) := .of_constantCoeff_zero' hg_cc
  have hcoeff : ∀ (n : ℕ) (G : ℂ → ℂ), AnalyticAt ℂ G 0 →
      PowerSeries.coeff n (taylorSeries (fun z ↦ G (g z))) =
        PowerSeries.coeff n ((taylorSeries G).subst (taylorSeries g)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro G hG
      rcases n with _ | m
      · rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_taylorSeries]
        change G (g 0) = MvPowerSeries.constantCoeff ((taylorSeries G).subst (taylorSeries g))
        rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hg_cc,
          Algebra.algebraMap_self_apply, constantCoeff_taylorSeries, hg0]
      · have hdG : AnalyticAt ℂ (dslope G 0) 0 := hG.dslope 0
        have hcomp1 : AnalyticAt ℂ (fun z ↦ dslope G 0 (g z)) 0 :=
          hdG.comp_of_eq hg hg0
        have hGg : (fun z ↦ G (g z)) = fun z ↦ G 0 + g z * dslope G 0 (g z) := by
          ext z
          linear_combination -sub_smul_dslope G 0 (g z)
        have hts1 : taylorSeries (fun z ↦ G (g z)) =
            PowerSeries.C (G 0) + taylorSeries g * taylorSeries (fun z ↦ dslope G 0 (g z)) := by
          rw [hGg, taylorSeries_add analyticAt_const (hg.fun_mul hcomp1), taylorSeries_const,
            taylorSeries_mul hg hcomp1]
        have hts2 : (taylorSeries G).subst (taylorSeries g) =
            PowerSeries.C (G 0) + taylorSeries g * (taylorSeries (dslope G 0)).subst
              (taylorSeries g) := by
          rw [taylorSeries_eq_const_add_X_mul_dslope hG, PowerSeries.subst_add hs,
            PowerSeries.subst_C, PowerSeries.subst_mul hs, PowerSeries.subst_X hs]
          rfl
        have hg_c0 : PowerSeries.coeff 0 (taylorSeries g) = 0 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_taylorSeries, hg0]
        rw [hts1, hts2, map_add, map_add, PowerSeries.coeff_C,
          ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Nat.succ_ne_zero m)),
          zero_add, zero_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          ← Nat.Ico_zero_eq_range,
          Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (m + 1)),
          Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (m + 1))]
        simp only [hg_c0, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        congr 1
        exact ih (m + 1 - i) (by omega) (dslope G 0) hdG
  ext n
  exact hcoeff n F hF

private lemma hasSum_taylorSeries_on_ball_zero {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) r) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (taylorSeries f) * z ^ n) (f z) := by
  have hs := Complex.hasSum_taylorSeries_on_ball hf hz
  refine hs.congr_fun fun n ↦ ?_
  rw [coeff_taylorSeries, sub_zero, smul_eq_mul, smul_eq_mul]
  ring

/-- The open disc `{z : ℂ | ‖z‖ < 1 / 5}` is contained in the optimal $\Delta$-domain `Δ_opt`. -/
theorem ball_one_fifth_subset_deltaOpt :
    Metric.ball (0 : ℂ) (1 / 5) ⊆ Δ_opt := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [Δ_opt_def, mem_rescaledDeltaDomain_iff]
  refine ball_subset_deltaDomain (by linarith [Real.pi_pos]) R_delta_mem_Ioo.1.le ?_
  rw [Metric.mem_ball, dist_zero_right, show z / (1 / 5 : ℂ) = 5 * z by ring, norm_mul,
    Complex.norm_ofNat]
  linarith

private lemma analyticAt_vComplex_zero : AnalyticAt ℂ vComplex 0 :=
  ((differentiableOn_vComplex R_delta_mem_Ioo).mono ball_one_fifth_subset_deltaOpt).analyticAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))

private lemma vComplex_zero : vComplex 0 = 0 := by
  simp [vComplex_def]

private lemma taylorSeries_vComplex :
    taylorSeries vComplex = vSeriesOfX ℂ := by
  refine eq_vSeriesOfX_of_eq (by rw [constantCoeff_taylorSeries, vComplex_zero]) ?_
  have hv_an : AnalyticAt ℂ vComplex 0 := analyticAt_vComplex_zero
  have heq : vComplex = fun z : ℂ ↦ z * (1 + 3 * vComplex z + vComplex z ^ 2) :=
    funext vComplex_eq
  conv_lhs => rw [heq]
  rw [taylorSeries_mul analyticAt_fun_id
      ((analyticAt_const.fun_add (analyticAt_const.fun_mul hv_an)).fun_add (hv_an.fun_pow 2)),
    taylorSeries_id,
    taylorSeries_add (analyticAt_const.fun_add (analyticAt_const.fun_mul hv_an)) (hv_an.fun_pow 2),
    taylorSeries_add analyticAt_const (analyticAt_const.fun_mul hv_an),
    taylorSeries_const, taylorSeries_const_mul hv_an 3, taylorSeries_pow hv_an 2, map_one,
    map_ofNat]

private lemma taylorSeries_AComplex :
    taylorSeries AComplex = univariateTreeSeries ℂ := by
  have hv_an : AnalyticAt ℂ vComplex 0 := analyticAt_vComplex_zero
  have hA : AComplex = fun z : ℂ ↦ z * (1 + vComplex z) := funext AComplex_def
  rw [hA, taylorSeries_mul analyticAt_fun_id (analyticAt_const.fun_add hv_an), taylorSeries_id,
    taylorSeries_add analyticAt_const hv_an, taylorSeries_const, map_one,
    taylorSeries_vComplex, univariateTreeSeries_def]

/-- Power-series convergence of `AComplex z` to the marked-tree counts `|(treesOfSize n)|` on
the open disc `ball 0 (1 / 5)`. -/
theorem hasSum_AComplex_treesOfSize {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 5)) :
    HasSum (fun n : ℕ ↦ ((treesOfSize n).card : ℂ) * z ^ n) (AComplex z) := by
  have hdiff : DifferentiableOn ℂ AComplex (Metric.ball (0 : ℂ) (1 / 5)) :=
    (differentiableOn_AComplex R_delta_mem_Ioo).mono ball_one_fifth_subset_deltaOpt
  have hsum := hasSum_taylorSeries_on_ball_zero hdiff hz
  refine hsum.congr_fun fun n ↦ ?_
  rw [taylorSeries_AComplex]
  rcases n with _ | m
  · simp
  · rw [coeff_univariateTreeSeries_eq_card ℂ (Nat.succ_pos m)]

end TaylorBridge

/-! ### Part 2: Taylor Series Identification for `DComplex` -/

section DComplexBridge

private noncomputable def qFun (v : ℂ) : ℂ :=
  v * (v + 2) / (2 * v + 1)

private noncomputable def lambertTermFun (k : ℕ) (v : ℂ) : ℂ :=
  (k + 1 : ℂ) * v ^ (2 * k + 1) * qFun v ^ (k + 1) / (1 - qFun v ^ (k + 1))

private noncomputable def lambertFun (v : ℂ) : ℂ :=
  ∑' k : ℕ, lambertTermFun k v

private noncomputable def tailTermFun (N k : ℕ) (v : ℂ) : ℂ :=
  (N + k + 1 : ℂ) * v ^ (3 * k) * ((v + 2) / (2 * v + 1)) ^ (N + k + 1) /
    (1 - qFun v ^ (N + k + 1))

private noncomputable def tailFun (N : ℕ) (v : ℂ) : ℂ :=
  ∑' k : ℕ, tailTermFun N k v

private lemma ball_eighth_bounds {v : ℂ} (hv : v ∈ Metric.ball (0 : ℂ) (1 / 8)) :
    v + 2 ≠ 0 ∧ 2 * v + 1 ≠ 0 ∧ ‖qFun v‖ ≤ 1 / 2 ∧
      ‖(v + 2) / (2 * v + 1)‖ ≤ 3 ∧
      ‖v ^ 3 * ((v + 2) / (2 * v + 1))‖ ≤ 1 / 2 ∧
      ∀ m : ℕ, 1 / 2 ≤ ‖1 - qFun v ^ (m + 1)‖ ∧ 1 - qFun v ^ (m + 1) ≠ 0 := by
  rw [Metric.mem_ball, dist_zero_right] at hv
  have hv2_ge : (15 / 8 : ℝ) ≤ ‖v + 2‖ := by
    have h1 := norm_sub_norm_le (2 : ℂ) (-v)
    rw [sub_neg_eq_add, add_comm, Complex.norm_ofNat, norm_neg] at h1
    linarith
  have hv2_le : ‖v + 2‖ ≤ 17 / 8 := by
    have h1 := norm_add_le v (2 : ℂ)
    rw [Complex.norm_ofNat] at h1
    linarith
  have hv2_ne : v + 2 ≠ 0 := norm_pos_iff.mp (by linarith)
  have h2v1_ge : (3 / 4 : ℝ) ≤ ‖2 * v + 1‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (-(2 * v))
    rw [sub_neg_eq_add, add_comm, norm_one, norm_neg, norm_mul, Complex.norm_ofNat] at h1
    linarith
  have h2v1_ne : 2 * v + 1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hq_le : ‖qFun v‖ ≤ 1 / 2 := by
    rw [qFun, norm_div, norm_mul]
    have hnum : ‖v‖ * ‖v + 2‖ ≤ (1 / 8) * (17 / 8) :=
      mul_le_mul hv.le hv2_le (norm_nonneg _) (by positivity)
    calc ‖v‖ * ‖v + 2‖ / ‖2 * v + 1‖
        ≤ ((1 / 8) * (17 / 8)) / (3 / 4) :=
          div_le_div₀ (by positivity) hnum (by positivity) h2v1_ge
      _ = 17 / 48 := by norm_num
      _ ≤ 1 / 2 := by norm_num
  have hrat_le : ‖(v + 2) / (2 * v + 1)‖ ≤ 3 := by
    rw [norm_div]
    calc ‖v + 2‖ / ‖2 * v + 1‖
        ≤ (17 / 8) / (3 / 4) :=
          div_le_div₀ (by positivity) hv2_le (by positivity) h2v1_ge
      _ = 17 / 6 := by norm_num
      _ ≤ 3 := by norm_num
  have hv3_le : ‖v ^ 3 * ((v + 2) / (2 * v + 1))‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_pow]
    calc ‖v‖ ^ 3 * ‖(v + 2) / (2 * v + 1)‖
        ≤ (1 / 8) ^ 3 * 3 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv.le 3) hrat_le (norm_nonneg _)
            (by positivity)
      _ = 3 / 512 := by norm_num
      _ ≤ 1 / 2 := by norm_num
  refine ⟨hv2_ne, h2v1_ne, hq_le, hrat_le, hv3_le, fun m ↦ ?_⟩
  have hqm_le : ‖qFun v ^ (m + 1)‖ ≤ 1 / 2 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hq_le (m + 1)).trans
      (pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero m))
  have hden_ge : (1 / 2 : ℝ) ≤ ‖1 - qFun v ^ (m + 1)‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (qFun v ^ (m + 1))
    rw [norm_one] at h1
    linarith
  exact ⟨hden_ge, norm_pos_iff.mp (by linarith)⟩

private lemma summable_tail_majorant (N : ℕ) :
    Summable (fun k : ℕ ↦ (2 * (3 : ℝ) ^ (N + 1)) * ((N + k + 1 : ℝ) * (1 / 2 : ℝ) ^ k)) := by
  have hs1 : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs2 : Summable (fun k : ℕ ↦ (k + 1 : ℝ) * (1 / 2 : ℝ) ^ k) := by
    have hs := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ))
      (by norm_num)).summable
    refine ((summable_nat_add_iff 1).mpr hs).mul_left 2 |>.congr fun k ↦ ?_
    rw [pow_succ']
    push_cast
    ring
  have hsum : Summable (fun k : ℕ ↦ (N + k + 1 : ℝ) * (1 / 2 : ℝ) ^ k) := by
    refine ((hs1.mul_left (N : ℝ)).add hs2).congr fun k ↦ ?_
    ring
  exact hsum.mul_left (2 * (3 : ℝ) ^ (N + 1))

private lemma norm_tailTermFun_le (N k : ℕ) {v : ℂ} (hv : v ∈ Metric.ball (0 : ℂ) (1 / 8)) :
    ‖tailTermFun N k v‖ ≤ (2 * (3 : ℝ) ^ (N + 1)) * ((N + k + 1 : ℝ) * (1 / 2 : ℝ) ^ k) := by
  obtain ⟨_, _, _, hrat_le, hv3_le, hden⟩ := ball_eighth_bounds hv
  obtain ⟨hden_ge, _⟩ := hden (N + k)
  have hsplit : v ^ (3 * k) * ((v + 2) / (2 * v + 1)) ^ (N + k + 1) =
      ((v + 2) / (2 * v + 1)) ^ (N + 1) * (v ^ 3 * ((v + 2) / (2 * v + 1))) ^ k := by
    have hexp : N + k + 1 = (N + 1) + k := by omega
    rw [hexp, pow_add, mul_pow, ← pow_mul]
    ring
  have hk_norm : ‖(N + k + 1 : ℂ)‖ = (N + k + 1 : ℝ) := by
    have heq : ((N + k + 1 : ℝ) : ℂ) = (N + k + 1 : ℂ) := by push_cast; ring
    rw [← heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [tailTermFun, norm_div, mul_assoc, hsplit, norm_mul, norm_mul, hk_norm, norm_pow, norm_pow]
  have hnum : (N + k + 1 : ℝ) *
      (‖(v + 2) / (2 * v + 1)‖ ^ (N + 1) * ‖v ^ 3 * ((v + 2) / (2 * v + 1))‖ ^ k) ≤
      (N + k + 1 : ℝ) * ((3 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) hrat_le _)
      (pow_le_pow_left₀ (norm_nonneg _) hv3_le _)
      (by positivity) (by positivity)) (by positivity)
  calc (N + k + 1 : ℝ) *
        (‖(v + 2) / (2 * v + 1)‖ ^ (N + 1) * ‖v ^ 3 * ((v + 2) / (2 * v + 1))‖ ^ k) /
        ‖1 - qFun v ^ (N + k + 1)‖
      ≤ ((N + k + 1 : ℝ) * ((3 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k)) / (1 / 2 : ℝ) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden_ge
    _ = (2 * (3 : ℝ) ^ (N + 1)) * ((N + k + 1 : ℝ) * (1 / 2 : ℝ) ^ k) := by ring

private lemma differentiableOn_tailFun (N : ℕ) :
    DifferentiableOn ℂ (tailFun N) (Metric.ball (0 : ℂ) (1 / 8)) := by
  refine Complex.differentiableOn_tsum_of_summable_norm (summable_tail_majorant N)
    (fun k ↦ ?_) Metric.isOpen_ball (fun k v hv ↦ norm_tailTermFun_le N k hv)
  have hrat_diff : DifferentiableOn ℂ (fun v : ℂ ↦ (v + 2) / (2 * v + 1))
      (Metric.ball (0 : ℂ) (1 / 8)) :=
    (differentiableOn_id.add (differentiableOn_const 2)).div
      (((differentiableOn_const 2).mul differentiableOn_id).add (differentiableOn_const 1))
      fun v hv ↦ (ball_eighth_bounds hv).2.1
  have hq_diff : DifferentiableOn ℂ qFun (Metric.ball (0 : ℂ) (1 / 8)) :=
    ((differentiableOn_id.mul (differentiableOn_id.add (differentiableOn_const 2))).div
      (((differentiableOn_const 2).mul differentiableOn_id).add (differentiableOn_const 1))
      fun v hv ↦ (ball_eighth_bounds hv).2.1)
  exact (((differentiableOn_const (N + k + 1 : ℂ)).mul (differentiableOn_id.pow _)).mul
    (hrat_diff.pow _)).div ((differentiableOn_const 1).sub (hq_diff.pow _))
    fun v hv ↦ ((ball_eighth_bounds hv).2.2.2.2.2 (N + k)).2

private lemma analyticAt_tailFun_zero (N : ℕ) : AnalyticAt ℂ (tailFun N) 0 :=
  (differentiableOn_tailFun N).analyticAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))

private lemma lambertTermFun_eq_tailTermFun (N k : ℕ) {v : ℂ}
    (hv : v ∈ Metric.ball (0 : ℂ) (1 / 8)) :
    lambertTermFun (N + k) v = v ^ (3 * N + 2) * tailTermFun N k v := by
  have _h2v1 : 2 * v + 1 ≠ 0 := (ball_eighth_bounds hv).2.1
  dsimp only [lambertTermFun, tailTermFun, qFun]
  have hpow_q : (v * (v + 2) / (2 * v + 1)) ^ (N + k + 1) =
      v ^ (N + k + 1) * ((v + 2) / (2 * v + 1)) ^ (N + k + 1) := by
    rw [mul_div_assoc, mul_pow]
  have hpow_v : v ^ (2 * (N + k) + 1) * v ^ (N + k + 1) =
      v ^ (3 * N + 2) * v ^ (3 * k) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  nth_rw 1 [hpow_q]
  calc (↑(N + k) + 1 : ℂ) * v ^ (2 * (N + k) + 1) *
        (v ^ (N + k + 1) * ((v + 2) / (2 * v + 1)) ^ (N + k + 1)) /
        (1 - (v * (v + 2) / (2 * v + 1)) ^ (N + k + 1))
      = (↑(N + k) + 1 : ℂ) * (v ^ (2 * (N + k) + 1) * v ^ (N + k + 1)) *
          ((v + 2) / (2 * v + 1)) ^ (N + k + 1) /
          (1 - (v * (v + 2) / (2 * v + 1)) ^ (N + k + 1)) := by ring
    _ = v ^ (3 * N + 2) * ((↑N + ↑k + 1 : ℂ) * v ^ (3 * k) *
          ((v + 2) / (2 * v + 1)) ^ (N + k + 1) /
          (1 - (v * (v + 2) / (2 * v + 1)) ^ (N + k + 1))) := by
        rw [hpow_v]
        push_cast
        ring

private lemma summable_lambertTermFun {v : ℂ} (hv : v ∈ Metric.ball (0 : ℂ) (1 / 8)) :
    Summable (fun k : ℕ ↦ lambertTermFun k v) := by
  have hs0 : Summable (fun k : ℕ ↦ v ^ 2 * tailTermFun 0 k v) := by
    refine ((summable_tail_majorant 0).mul_left ‖v ^ 2‖).of_norm_bounded fun k ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_tailTermFun_le 0 k hv) (norm_nonneg _)
  refine hs0.congr fun k ↦ ?_
  have h := lambertTermFun_eq_tailTermFun 0 k hv
  simpa using h.symm

private lemma analyticAt_lambertFun_zero : AnalyticAt ℂ lambertFun 0 := by
  have hcongr : lambertFun =ᶠ[𝓝 (0 : ℂ)] (fun v : ℂ ↦ v ^ 2 * tailFun 0 v) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 8)] with v hv
    rw [lambertFun, tailFun, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simpa using lambertTermFun_eq_tailTermFun 0 k hv
  exact ((analyticAt_fun_id.fun_pow 2).fun_mul (analyticAt_tailFun_zero 0)).congr hcongr.symm

private lemma taylorSeries_qFun : taylorSeries qFun = qSubV ℂ := by
  have h2v1 : AnalyticAt ℂ (fun v : ℂ ↦ 2 * v + 1) 0 :=
    (analyticAt_const.fun_mul analyticAt_fun_id).fun_add analyticAt_const
  have h2v1_0 : (2 * (0 : ℂ) + 1) ≠ 0 := by norm_num
  have hnum : AnalyticAt ℂ (fun v : ℂ ↦ v * (2 + v)) 0 :=
    analyticAt_fun_id.fun_mul (analyticAt_const.fun_add analyticAt_fun_id)
  have hq_eq : qFun = fun v : ℂ ↦ (v * (2 + v)) * (2 * v + 1)⁻¹ := by
    ext v
    rw [qFun, div_eq_mul_inv]
    ring
  rw [hq_eq, taylorSeries_mul hnum (h2v1.fun_inv h2v1_0),
    taylorSeries_mul analyticAt_fun_id (analyticAt_const.fun_add analyticAt_fun_id),
    taylorSeries_inv h2v1 h2v1_0,
    taylorSeries_add (analyticAt_const.fun_mul analyticAt_fun_id) analyticAt_const,
    taylorSeries_add analyticAt_const analyticAt_fun_id,
    taylorSeries_const_mul analyticAt_fun_id 2, taylorSeries_id, taylorSeries_const,
    taylorSeries_const, map_one, map_ofNat, qSubV_def, add_comm (2 * PowerSeries.X) 1]

private lemma taylorSeries_lambertTermFun (k : ℕ) :
    taylorSeries (lambertTermFun k) = derivAtOneTTermV ℂ (k + 1) := by
  have h2v1 : AnalyticAt ℂ (fun v : ℂ ↦ 2 * v + 1) 0 :=
    (analyticAt_const.fun_mul analyticAt_fun_id).fun_add analyticAt_const
  have hq : AnalyticAt ℂ qFun 0 :=
    (analyticAt_fun_id.fun_mul (analyticAt_fun_id.fun_add analyticAt_const)).fun_div h2v1
      (by norm_num)
  have hden : AnalyticAt ℂ (fun v : ℂ ↦ 1 - qFun v ^ (k + 1)) 0 :=
    analyticAt_const.fun_sub (hq.fun_pow (k + 1))
  have hden0 : 1 - qFun 0 ^ (k + 1) ≠ 0 := by simp [qFun]
  have hnum1 : AnalyticAt ℂ (fun v : ℂ ↦ (k + 1 : ℂ) * v ^ (2 * k + 1)) 0 :=
    analyticAt_const.fun_mul (analyticAt_fun_id.fun_pow (2 * k + 1))
  have hnum : AnalyticAt ℂ (fun v : ℂ ↦ ((k + 1 : ℂ) * v ^ (2 * k + 1)) * qFun v ^ (k + 1)) 0 :=
    hnum1.fun_mul (hq.fun_pow (k + 1))
  have hterm_eq : lambertTermFun k =
      fun v : ℂ ↦ ((k + 1 : ℂ) * v ^ (2 * k + 1)) * qFun v ^ (k + 1) *
        (1 - qFun v ^ (k + 1))⁻¹ := by
    ext v
    rw [lambertTermFun, div_eq_mul_inv]
  rw [hterm_eq, taylorSeries_mul hnum (hden.fun_inv hden0),
    taylorSeries_mul hnum1 (hq.fun_pow (k + 1)),
    taylorSeries_const_mul (analyticAt_fun_id.fun_pow _) _,
    taylorSeries_pow analyticAt_fun_id _, taylorSeries_id, taylorSeries_pow hq _, taylorSeries_qFun,
    taylorSeries_inv hden hden0, taylorSeries_sub analyticAt_const (hq.fun_pow (k + 1)),
    taylorSeries_const, map_one, taylorSeries_pow hq _, taylorSeries_qFun, derivAtOneTTermV_def,
    show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  push_cast
  simp

private lemma taylorSeries_lambertFun :
    taylorSeries lambertFun = derivAtOneTLambertV ℂ := by
  ext n
  have hsplit : lambertFun =ᶠ[𝓝 (0 : ℂ)]
      (fun v : ℂ ↦ (∑ k ∈ Finset.range (n + 1), lambertTermFun k v) +
        v ^ (3 * (n + 1) + 2) * tailFun (n + 1) v) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 8)] with v hv
    have hs := summable_lambertTermFun hv
    have hsum_split := (hs.sum_add_tsum_nat_add (n + 1)).symm
    have htail_eq : ∑' k : ℕ, lambertTermFun (k + (n + 1)) v =
        v ^ (3 * (n + 1) + 2) * tailFun (n + 1) v := by
      rw [tailFun, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [add_comm k (n + 1)]
      exact lambertTermFun_eq_tailTermFun (n + 1) k hv
    rw [lambertFun, hsum_split, htail_eq]
  have hterm_an : ∀ k : ℕ, AnalyticAt ℂ (lambertTermFun k) 0 := by
    intro k
    have h2v1 : AnalyticAt ℂ (fun v : ℂ ↦ 2 * v + 1) 0 :=
      (analyticAt_const.fun_mul analyticAt_fun_id).fun_add analyticAt_const
    have hq : AnalyticAt ℂ qFun 0 :=
      (analyticAt_fun_id.fun_mul (analyticAt_fun_id.fun_add analyticAt_const)).fun_div h2v1
        (by norm_num)
    exact ((analyticAt_const.fun_mul (analyticAt_fun_id.fun_pow _)).fun_mul (hq.fun_pow _)).fun_div
      (analyticAt_const.fun_sub (hq.fun_pow _)) (by simp [qFun])
  have hfin_an : AnalyticAt ℂ (fun v : ℂ ↦ ∑ k ∈ Finset.range (n + 1), lambertTermFun k v) 0 :=
    Finset.analyticAt_fun_sum (Finset.range (n + 1)) fun k _ ↦ hterm_an k
  have hfin_ts : ∀ m : ℕ, taylorSeries (fun v : ℂ ↦ ∑ k ∈ Finset.range m, lambertTermFun k v) =
      ∑ k ∈ Finset.range m, taylorSeries (lambertTermFun k) := by
    intro m
    induction m with
    | zero => simp [taylorSeries_const]
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      rw [← ih]
      exact taylorSeries_add
        (Finset.analyticAt_fun_sum (Finset.range m) fun k _ ↦ hterm_an k) (hterm_an m)
  have htail_ts : taylorSeries (fun v : ℂ ↦ v ^ (3 * (n + 1) + 2) * tailFun (n + 1) v) =
      PowerSeries.X ^ (3 * (n + 1) + 2) * taylorSeries (tailFun (n + 1)) := by
    rw [taylorSeries_mul (analyticAt_fun_id.fun_pow _) (analyticAt_tailFun_zero (n + 1)),
      taylorSeries_pow analyticAt_fun_id _, taylorSeries_id]
  have htail_coeff : PowerSeries.coeff n
      (PowerSeries.X ^ (3 * (n + 1) + 2) * taylorSeries (tailFun (n + 1))) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega)
  rw [taylorSeries_congr hsplit,
    taylorSeries_add hfin_an
      ((analyticAt_fun_id.fun_pow _).fun_mul (analyticAt_tailFun_zero (n + 1))),
    hfin_ts (n + 1), htail_ts, map_add, htail_coeff, add_zero, map_sum]
  rw [derivAtOneTLambertV_def, PowerSeries.coeff_mk]
  have hbij : Finset.Ico 1 (n + 1) = (Finset.range n).image (· + 1) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩,
      fun ⟨a, ha, heq⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [Finset.sum_range_succ]
  have hlast_zero : PowerSeries.coeff n (taylorSeries (lambertTermFun n)) = 0 := by
    rw [taylorSeries_lambertTermFun]
    have hdvd : (PowerSeries.X : ℂ⟦X⟧) ^ (2 * n + 1) ∣ derivAtOneTTermV ℂ (n + 1) := by
      rw [derivAtOneTTermV_def, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
      exact ⟨((n + 1 : ℕ) : ℂ⟦X⟧) * qSubV ℂ ^ (n + 1) * Ring.inverse (1 - qSubV ℂ ^ (n + 1)),
        by ring⟩
    exact (PowerSeries.X_pow_dvd_iff.mp hdvd) n (by omega)
  rw [hlast_zero, add_zero, hbij, Finset.sum_image (fun a _ b _ heq ↦ by omega)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [taylorSeries_lambertTermFun]

private lemma taylorSeries_DComplex :
    taylorSeries DComplex = evalTRingHom 1 (partialDerivT ℂ (bivariateDeepestSeries ℂ)) := by
  have hD_eq : DComplex =ᶠ[𝓝 (0 : ℂ)] (fun z : ℂ ↦
      z + ((1 - vComplex z ^ 2) ^ 2 / ((vComplex z + 2) * (2 * vComplex z + 1))) *
        lambertFun (vComplex z)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 5)] with z hz
    have _hz_opt : z ∈ Δ_opt := ball_one_fifth_subset_deltaOpt hz
    rw [DComplex_def]
    have hsum_v : ∑' k : ℕ, (k + 1 : ℂ) * vComplex z ^ (2 * k + 1) * qComplex z ^ (k + 1) /
        (1 - qComplex z ^ (k + 1)) = lambertFun (vComplex z) := by
      rw [lambertFun]
      refine tsum_congr fun k ↦ ?_
      rw [lambertTermFun, qFun, qComplex_def]
    rw [hsum_v]
  have hv_an : AnalyticAt ℂ vComplex 0 := analyticAt_vComplex_zero
  have hv0 : vComplex 0 = 0 := vComplex_zero
  have h2v1_an : AnalyticAt ℂ (fun z : ℂ ↦ (vComplex z + 2) * (2 * vComplex z + 1)) 0 :=
    (hv_an.fun_add analyticAt_const).fun_mul
      ((analyticAt_const.fun_mul hv_an).fun_add analyticAt_const)
  have h2v1_0 : (vComplex 0 + 2) * (2 * vComplex 0 + 1) ≠ 0 := by
    rw [hv0]
    norm_num
  have hnum_an : AnalyticAt ℂ (fun z : ℂ ↦ (1 - vComplex z ^ 2) ^ 2) 0 :=
    (analyticAt_const.fun_sub (hv_an.fun_pow 2)).fun_pow 2
  have hpre_an : AnalyticAt ℂ
      (fun z : ℂ ↦ (1 - vComplex z ^ 2) ^ 2 / ((vComplex z + 2) * (2 * vComplex z + 1))) 0 :=
    hnum_an.fun_div h2v1_an h2v1_0
  have hpre_eq :
      (fun z : ℂ ↦ (1 - vComplex z ^ 2) ^ 2 / ((vComplex z + 2) * (2 * vComplex z + 1))) =
      fun z : ℂ ↦ (1 - vComplex z ^ 2) ^ 2 * ((vComplex z + 2) * (2 * vComplex z + 1))⁻¹ := by
    ext z
    rw [div_eq_mul_inv]
  have hlam_comp : AnalyticAt ℂ (fun z : ℂ ↦ lambertFun (vComplex z)) 0 :=
    analyticAt_lambertFun_zero.comp_of_eq hv_an hv0
  have hts_pre : taylorSeries
      (fun z : ℂ ↦ (1 - vComplex z ^ 2) ^ 2 / ((vComplex z + 2) * (2 * vComplex z + 1))) =
      (1 - vSeriesOfX ℂ ^ 2) ^ 2 *
        Ring.inverse ((vSeriesOfX ℂ + 2) * (2 * vSeriesOfX ℂ + 1)) := by
    rw [hpre_eq, taylorSeries_mul hnum_an (h2v1_an.fun_inv h2v1_0),
      taylorSeries_pow (analyticAt_const.fun_sub (hv_an.fun_pow 2)) 2,
      taylorSeries_sub analyticAt_const (hv_an.fun_pow 2), taylorSeries_const, map_one,
      taylorSeries_pow hv_an 2, taylorSeries_vComplex,
      taylorSeries_inv h2v1_an h2v1_0,
      taylorSeries_mul (hv_an.fun_add analyticAt_const)
        ((analyticAt_const.fun_mul hv_an).fun_add analyticAt_const),
      taylorSeries_add hv_an analyticAt_const, taylorSeries_const, map_ofNat,
      taylorSeries_add (analyticAt_const.fun_mul hv_an) analyticAt_const,
      taylorSeries_const_mul hv_an 2, taylorSeries_const, map_one, map_ofNat,
      taylorSeries_vComplex]
  have hts_lam : taylorSeries (fun z : ℂ ↦ lambertFun (vComplex z)) =
      (derivAtOneTLambertV ℂ).subst (vSeriesOfX ℂ) := by
    rw [taylorSeries_comp hv_an hv0 analyticAt_lambertFun_zero,
      taylorSeries_lambertFun, taylorSeries_vComplex]
  have hts_D : taylorSeries DComplex =
      PowerSeries.X + ((1 - vSeriesOfX ℂ ^ 2) ^ 2 *
        Ring.inverse ((vSeriesOfX ℂ + 2) * (2 * vSeriesOfX ℂ + 1))) *
        (derivAtOneTLambertV ℂ).subst (vSeriesOfX ℂ) := by
    rw [taylorSeries_congr hD_eq, taylorSeries_add analyticAt_fun_id (hpre_an.fun_mul hlam_comp),
      taylorSeries_id, taylorSeries_mul hpre_an hlam_comp, hts_pre, hts_lam]
  have hv_cc : PowerSeries.constantCoeff (vSeriesOfX ℂ) = 0 := constantCoeff_vSeriesOfX ℂ
  have hs_v : PowerSeries.HasSubst (vSeriesOfX ℂ) := .of_constantCoeff_zero' hv_cc
  have hinv_subst :
      (Ring.inverse ((PowerSeries.X + 2 : ℂ⟦X⟧) * (2 * PowerSeries.X + 1))).subst
        (vSeriesOfX ℂ) =
      Ring.inverse ((vSeriesOfX ℂ + 2) * (2 * vSeriesOfX ℂ + 1)) := by
    have hu : IsUnit ((PowerSeries.X + 2 : ℂ⟦X⟧) * (2 * PowerSeries.X + 1)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, map_add, map_add, map_mul,
        PowerSeries.constantCoeff_X, map_one, map_ofNat]
      norm_num
    have hmul : ((PowerSeries.X + 2 : ℂ⟦X⟧) * (2 * PowerSeries.X + 1)).subst (vSeriesOfX ℂ) *
        (Ring.inverse ((PowerSeries.X + 2 : ℂ⟦X⟧) * (2 * PowerSeries.X + 1))).subst
          (vSeriesOfX ℂ) = 1 := by
      rw [← PowerSeries.subst_mul hs_v, Ring.mul_inverse_cancel _ hu, PowerSeries.subst_one]
    have hsub2 : ((2 : ℂ⟦X⟧).subst (vSeriesOfX ℂ)) = 2 := by
      change (PowerSeries.C (2 : ℂ)).subst (vSeriesOfX ℂ) = 2
      rw [PowerSeries.subst_C]
      rfl
    have hden_eq : ((PowerSeries.X + 2 : ℂ⟦X⟧) * (2 * PowerSeries.X + 1)).subst (vSeriesOfX ℂ) =
        (vSeriesOfX ℂ + 2) * (2 * vSeriesOfX ℂ + 1) := by
      rw [PowerSeries.subst_mul hs_v, PowerSeries.subst_add hs_v, PowerSeries.subst_add hs_v,
        PowerSeries.subst_mul hs_v, PowerSeries.subst_X hs_v, hsub2, PowerSeries.subst_one]
    rw [hden_eq] at hmul
    have hu_v : IsUnit ((vSeriesOfX ℂ + 2) * (2 * vSeriesOfX ℂ + 1)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, map_add, map_add, map_mul, hv_cc,
        map_one, map_ofNat]
      norm_num
    have hcancel := congrArg (Ring.inverse ((vSeriesOfX ℂ + 2) * (2 * vSeriesOfX ℂ + 1)) * ·) hmul
    rw [← mul_assoc, Ring.inverse_mul_cancel _ hu_v, one_mul, mul_one] at hcancel
    exact hcancel
  rw [hts_D, derivAtOneT_deepest_zSeries ℂ, PowerSeries.subst_mul hs_v,
    PowerSeries.subst_mul hs_v, PowerSeries.subst_pow hs_v, PowerSeries.subst_sub hs_v,
    PowerSeries.subst_one, PowerSeries.subst_pow hs_v, PowerSeries.subst_X hs_v, hinv_subst]

/-- Power-series convergence of `DComplex z` to the deepest-node sum
`∑_{T ∈ treesOfSize n} deepestNodes T` on the open disc `ball 0 (1 / 5)`. -/
theorem hasSum_DComplex_deepestNodes {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 5)) :
    HasSum (fun n : ℕ ↦ ((∑ T ∈ treesOfSize n, (T.deepestNodes : ℝ)) : ℂ) * z ^ n)
      (DComplex z) := by
  have hdiff : DifferentiableOn ℂ DComplex (Metric.ball (0 : ℂ) (1 / 5)) :=
    differentiableOn_DComplex.mono ball_one_fifth_subset_deltaOpt
  have hsum := hasSum_taylorSeries_on_ball_zero hdiff hz
  refine hsum.congr_fun fun n ↦ ?_
  rw [taylorSeries_DComplex, coeff_evalTRingHom_one_partialDerivT_eq_sum_deepestNodes ℂ n]
  push_cast
  rfl

end DComplexBridge

/-! ### Part 3: Singularity Transfer, Asymptotics, and Theorem 2 -/

section MainAsymptotics

private lemma Gamma_neg_one_half : Real.Gamma (-1 / 2 : ℝ) = -2 * Real.sqrt Real.pi := by
  have h1 := Real.Gamma_add_one (s := (-1 / 2 : ℝ)) (by norm_num)
  have h2 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [h2, Real.Gamma_one_half_eq] at h1
  linarith

private lemma treesOfSize_card_asymptotic_aux :
    (fun n : ℕ ↦ ((treesOfSize n).card : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (-1 / Real.sqrt 5 : ℝ) / Real.Gamma (-1 / 2 : ℝ) *
        (n : ℝ) ^ ((-1 / 2 : ℝ) - 1) * ((1 / 5 : ℝ) ^ n)⁻¹) := by
  refine @isEquivalent_coeff_of_deltaDomain_real (Real.pi / 3) R_delta
    (by positivity) (by linarith [Real.pi_pos]) R_delta_mem_Ioo.1
    (-1 / Real.sqrt 5) (1 / 5) (-1 / 2) (2 / 5)
    (ne_of_lt (div_neg_of_neg_of_pos (by norm_num) (by positivity)))
    (by norm_num)
    (fun k hk ↦ by
      rcases k with _ | k
      · norm_num at hk
      · have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        linarith)
    (fun n : ℕ ↦ ((treesOfSize n).card : ℝ)) AComplex
    (by
      rw [Metric.eventually_nhds_iff]
      refine ⟨1 / 5, by norm_num, fun z hz ↦ ?_⟩
      simpa using hasSum_AComplex_treesOfSize hz)
    (by
      have hdom : rescaledDeltaDomain ((1 / 5 : ℝ) : ℂ) (Real.pi / 3) R_delta = Δ_opt := by
        rw [Δ_opt_def]
        norm_num
      rw [hdom]
      exact differentiableOn_AComplex R_delta_mem_Ioo)
    (by
      have hdom : rescaledDeltaDomain ((1 / 5 : ℝ) : ℂ) (Real.pi / 3) R_delta = Δ_opt := by
        rw [Δ_opt_def]
        norm_num
      have hpt : ((1 / 5 : ℝ) : ℂ) = (1 / 5 : ℂ) := by norm_num
      rw [hdom, hpt]
      refine AComplex_delta_expansion.congr' ?_ ?_
      · refine Filter.Eventually.of_forall fun z ↦ ?_
        dsimp only
        have h15 : 1 - z / (1 / 5 : ℂ) = 1 - 5 * z := by ring
        have he : -((-1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; norm_num
        rw [h15, he]
        push_cast
        ring
      · refine Filter.Eventually.of_forall fun z ↦ ?_
        dsimp only
        have h15 : 1 - z / (1 / 5 : ℂ) = 1 - 5 * z := by ring
        have he : -(-1 / 2 : ℝ) = (1 / 2 : ℝ) := by norm_num
        rw [h15, he])

/-- Asymptotic growth of marked ordered trees of size $n$:
$$|\mathcal{T}_n| \sim \frac{5^n}{2\sqrt{5\pi}\, n^{3/2}} \quad (n \to \infty).$$ -/
theorem treesOfSize_card_asymptotic :
    (fun n : ℕ ↦ ((treesOfSize n).card : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (5 : ℝ) ^ n / (2 * Real.sqrt (5 * Real.pi) * (n : ℝ) ^ (3 / 2 : ℝ))) := by
  refine treesOfSize_card_asymptotic_aux.trans_eventuallyEq ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt : Real.sqrt 5 * Real.sqrt Real.pi = Real.sqrt (5 * Real.pi) :=
    (Real.sqrt_mul (by norm_num) Real.pi).symm
  have hrpow : (n : ℝ) ^ ((-1 / 2 : ℝ) - 1) = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [show ((-1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hn_pos.le]
  have h5pow : ((1 / 5 : ℝ) ^ n)⁻¹ = (5 : ℝ) ^ n := by
    rw [one_div, inv_pow, inv_inv]
  rw [Gamma_neg_one_half, hrpow, h5pow]
  have h5_ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hnr_ne : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  rw [← hsqrt]
  field_simp [h5_ne, hpi_ne, hnr_ne]

/-- Asymptotic growth of skew Dyck paths of semilength $n$:
$$|\mathcal{S}_n| = |\mathcal{T}_{n+1}| \sim \frac{5^{n+1}}{2\sqrt{5\pi}\, n^{3/2}}
\quad (n \to \infty).$$ -/
theorem skewDyckPath_card_asymptotic :
    (fun n : ℕ ↦ (Fintype.card {p : SkewDyckPath // p.semilength = n} : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (5 : ℝ) ^ (n + 1) / (2 * Real.sqrt (5 * Real.pi) * (n : ℝ) ^ (3 / 2 : ℝ))) := by
  have hcard : (fun n : ℕ ↦ (Fintype.card {p : SkewDyckPath // p.semilength = n} : ℝ)) =
      fun n : ℕ ↦ ((treesOfSize (n + 1)).card : ℝ) := by
    ext n
    exact_mod_cast card_subtype_skewSemilength_eq n
  rw [hcard]
  have hshift := treesOfSize_card_asymptotic.comp_tendsto (tendsto_add_atTop_nat 1)
  have hratio : (fun n : ℕ ↦
      (5 : ℝ) ^ (n + 1) /
        (2 * Real.sqrt (5 * Real.pi) * ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) ~[atTop]
      (fun n : ℕ ↦
        (5 : ℝ) ^ (n + 1) / (2 * Real.sqrt (5 * Real.pi) * (n : ℝ) ^ (3 / 2 : ℝ))) := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hbase : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hinv := h1.inv₀ one_ne_zero
      rw [inv_one] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      push_cast
      field_simp [hn_pos.ne']
    have hrpow_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ))
        atTop (𝓝 1) := by
      have hc : ContinuousAt (fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) 1 :=
        Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)
      have hval : ((1 : ℝ) ^ (3 / 2 : ℝ)) = 1 := by simp
      exact (hval ▸ hc.tendsto).comp hbase
    refine hrpow_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiv : ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) =
        (n : ℝ) ^ (3 / 2 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
      Real.div_rpow hn_pos.le (by positivity) _
    rw [Pi.div_apply, hdiv]
    have h5pi_ne : 2 * Real.sqrt (5 * Real.pi) ≠ 0 := by positivity
    have hn3_ne : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hn13_ne : ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
    have h5p_ne : (5 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    field_simp [h5pi_ne, hn3_ne, hn13_ne, h5p_ne]
  exact hshift.trans hratio

private lemma sum_deepestNodes_asymptotic_aux :
    (fun n : ℕ ↦ ∑ T ∈ treesOfSize n, (T.deepestNodes : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (-Real.sqrt 5 / 3 : ℝ) / Real.Gamma (-1 / 2 : ℝ) *
        (n : ℝ) ^ ((-1 / 2 : ℝ) - 1) * ((1 / 5 : ℝ) ^ n)⁻¹) := by
  refine @isEquivalent_coeff_of_deltaDomain_real (Real.pi / 3) R_delta
    (by positivity) (by linarith [Real.pi_pos]) R_delta_mem_Ioo.1
    (-Real.sqrt 5 / 3) (1 / 5) (-1 / 2) a₀_deepest
    (ne_of_lt (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by norm_num)))
    (by norm_num)
    (fun k hk ↦ by
      rcases k with _ | k
      · norm_num at hk
      · have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        linarith)
    (fun n : ℕ ↦ ∑ T ∈ treesOfSize n, (T.deepestNodes : ℝ)) DComplex
    (by
      rw [Metric.eventually_nhds_iff]
      refine ⟨1 / 5, by norm_num, fun z hz ↦ ?_⟩
      simpa only [Complex.ofReal_sum, Complex.ofReal_natCast] using
        hasSum_DComplex_deepestNodes hz)
    (by
      have hdom : rescaledDeltaDomain ((1 / 5 : ℝ) : ℂ) (Real.pi / 3) R_delta = Δ_opt := by
        rw [Δ_opt_def]
        norm_num
      rw [hdom]
      exact differentiableOn_DComplex)
    (by
      have hdom : rescaledDeltaDomain ((1 / 5 : ℝ) : ℂ) (Real.pi / 3) R_delta = Δ_opt := by
        rw [Δ_opt_def]
        norm_num
      have hpt : ((1 / 5 : ℝ) : ℂ) = (1 / 5 : ℂ) := by norm_num
      rw [hdom, hpt]
      refine DComplex_delta_expansion.congr' ?_ ?_
      · refine Filter.Eventually.of_forall fun z ↦ ?_
        dsimp only
        have h15 : 1 - z / (1 / 5 : ℂ) = 1 - 5 * z := by ring
        have he : -((-1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; norm_num
        rw [h15, he]
        push_cast
        ring
      · refine Filter.Eventually.of_forall fun z ↦ ?_
        dsimp only
        have h15 : 1 - z / (1 / 5 : ℂ) = 1 - 5 * z := by ring
        have he : -(-1 / 2 : ℝ) = (1 / 2 : ℝ) := by norm_num
        rw [h15, he])

/-- Asymptotic growth of the total number of deepest nodes across marked ordered trees of size $n$:
$$\sum_{T \in \mathcal{T}_n} \mathrm{deep}(T)
\sim \frac{\sqrt{5}\, 5^n}{6\sqrt{\pi}\, n^{3/2}} \quad (n \to \infty).$$ -/
theorem sum_deepestNodes_asymptotic :
    (fun n : ℕ ↦ ∑ T ∈ treesOfSize n, (T.deepestNodes : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        (Real.sqrt 5 * (5 : ℝ) ^ n) / (6 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ))) := by
  refine sum_deepestNodes_asymptotic_aux.trans_eventuallyEq ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow : (n : ℝ) ^ ((-1 / 2 : ℝ) - 1) = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [show ((-1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hn_pos.le]
  have h5pow : ((1 / 5 : ℝ) ^ n)⁻¹ = (5 : ℝ) ^ n := by
    rw [one_div, inv_pow, inv_inv]
  rw [Gamma_neg_one_half, hrpow, h5pow]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hnr_ne : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  field_simp [hpi_ne, hnr_ne]
  ring

/-- The average number of deepest nodes across marked ordered trees with $n$ nodes converges to
$\frac{5}{3}$ as $n \to \infty$:
$$\lim_{n \to \infty} \mathrm{avgDeepestNodes}(n) = \frac{5}{3}.$$ -/
theorem tendsto_avgDeepestNodes_atTop :
    Tendsto avgDeepestNodes atTop (𝓝 (5 / 3 : ℝ)) := by
  have hdiv : avgDeepestNodes = fun n : ℕ ↦
      (∑ T ∈ treesOfSize n, (T.deepestNodes : ℝ)) / ((treesOfSize n).card : ℝ) :=
    funext avgDeepestNodes_def
  have hratio : (fun n : ℕ ↦
      ((Real.sqrt 5 * (5 : ℝ) ^ n) / (6 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ))) /
        ((5 : ℝ) ^ n / (2 * Real.sqrt (5 * Real.pi) * (n : ℝ) ^ (3 / 2 : ℝ)))) ~[atTop]
      (fun _ : ℕ ↦ (5 / 3 : ℝ)) := by
    refine Filter.EventuallyEq.isEquivalent ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt : Real.sqrt (5 * Real.pi) = Real.sqrt 5 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) Real.pi
    have h5_ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hnr_ne : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have h5n_ne : (5 : ℝ) ^ n ≠ 0 := by positivity
    rw [hsqrt]
    field_simp [h5_ne, hpi_ne, hnr_ne, h5n_ne]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have heq := (sum_deepestNodes_asymptotic.div treesOfSize_card_asymptotic).trans hratio
  rw [hdiv]
  exact heq.tendsto_const

end MainAsymptotics

/-! ### Part 4: Illustrative 16-Node Tree Example (Figures 1–3) -/

section FiguresExample

/-- Representative 16-node marked ordered tree `\bigtree` encoded by
`\bn{\bn{\bn{\bn{}\bn{}}\rn{\bn{}}} \bn{\bn{}\bn{}}\rn{\bn{}\bn{\bn{}\rn{\bn{}}}}}`. -/
def bigtreeExample : MarkedOrderedTree :=
  .node (.marked
    [.node (.marked [.node (.unmarked .leaf [.leaf])] (.unmarked .leaf [])),
     .node (.unmarked .leaf [.leaf])]
    (.unmarked
      .leaf
      [.node (.marked [.leaf] (.unmarked .leaf []))]))

/-- Exact verification of the invariants of `bigtreeExample` and its corresponding decorated
and skew Dyck paths: 16 nodes, height 5, 1 deepest node, skew Dyck semilength 15, maximum path
height 4, and 1 peak at height 4. -/
theorem fig_bigtree_witness :
    bigtreeExample.size = 16 ∧
    bigtreeExample.height = 5 ∧
    bigtreeExample.deepestNodes = 1 ∧
    bigtreeExample.toDecoratedDyckPath.semilength = 15 ∧
    bigtreeExample.toSkewDyckPath.semilength = 15 ∧
    bigtreeExample.toSkewDyckPath.maxHeight = 4 ∧
    bigtreeExample.toSkewDyckPath.peakCountAt 4 = 1 := by
  have hsize : bigtreeExample.size = 16 := by decide +kernel
  have hht : bigtreeExample.height = 5 := by decide +kernel
  have hdeep : bigtreeExample.deepestNodes = 1 := by decide +kernel
  have hne : bigtreeExample ≠ .leaf := by simp [bigtreeExample]
  have hdec_sl : bigtreeExample.toDecoratedDyckPath.semilength = 15 := by
    have := bigtreeExample.size_eq_semilength_add_one
    omega
  have hskew_sl : bigtreeExample.toSkewDyckPath.semilength = 15 := by
    have := bigtreeExample.size_eq_skew_semilength_add_one
    omega
  have hskew_mh : bigtreeExample.toSkewDyckPath.maxHeight = 4 := by
    have := bigtreeExample.height_eq_skew_maxHeight_add_one
    omega
  have hskew_pk : bigtreeExample.toSkewDyckPath.peakCountAt 4 = 1 := by
    rw [← hskew_mh, ← bigtreeExample.deepestNodes_eq_skew_peakCountAt_maxHeight hne, hdeep]
  exact ⟨hsize, hht, hdeep, hdec_sl, hskew_sl, hskew_mh, hskew_pk⟩

end FiguresExample

end Papers.arxiv_2202_05455

