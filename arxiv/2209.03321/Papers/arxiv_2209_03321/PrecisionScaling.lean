module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Callison, Dan E. Browne, "Improved
   maximum-likelihood quantum amplitude estimation", arXiv:2209.03321,
   https://arxiv.org/abs/2209.03321. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2209_03321.FisherInformation
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Precision Targeting, Depth-Limited Speedup, and Exponential Schedule Base Analysis

Formalizes Section 2.5.1 (`main.tex:345-401`), Section 3 (`main.tex:403-506`, `sec:reqNshot`,
`ssec:depthlimited`), and Appendix B (`main.tex:871-907`, `secapp:nubase`) of Callison and Browne,
*Improved maximum-likelihood quantum amplitude estimation* (`arXiv:2209.03321`).

## Main definitions

* `Papers.arxiv_2209_03321.expSchedule`: the exponential Grover-depth schedule
  `D_EXP = {0} ∪ {2^{j-1}}_{j=1}^{q-1}` (`main.tex:380`, `eq:expsched`).
* `Papers.arxiv_2209_03321.requiredFisherInfo`, `requiredShotsAt`, `requiredShots`,
  `requiredCalls`, `speedupFactor`: prescriptive precision-targeting formulas under the asymptotic
  Gaussian approximation (`main.tex:418-501`).
* `Papers.arxiv_2209_03321.expScheduleNu`, `IsOptimalExpBase`, `nuLower`, `nuUpper`:
  generalized exponential schedule `D_{EXP, ν}` for arbitrary maximum depth `d` and the bounding
  sequences `ν_lower = 2^{(q-3)/(q-2)}`, `ν_upper = 2^{(q-1)/(q-2)}` (`main.tex:473-478, 878-904`).

## Main results

* `Papers.arxiv_2209_03321.scheduleSum1_expSchedule` and `scheduleSum2_expSchedule`: exact closed
  forms `S_{D_EXP}^{(1)} = 4d + log₂ d` and `S_{D_EXP}^{(2)} = √(16d²/3 + 8d + log₂ d - 10/3)`
  for `d = 2^m` (`main.tex:387-390`), plus `expSchedule_index_typo_counterexample` noting the
  index typo `d ≡ d_{q-2}` at `main.tex:384`.
* `Papers.arxiv_2209_03321.gaussian_rmse_eq_mlqae`: exact RMSE under `N(a, I(a)⁻¹)`
  (`main.tex:349-350, 373`).
* `Papers.arxiv_2209_03321.gaussian_precision_prob_eq_iff` and
  `requiredShots_worstCase_guarantee`: exact inversion
  `P(|ã - a| ≤ ε) = 1 - δ ↔ I = 2 erfinv²(1 - δ) / ε²` (`eq:fisher_info_from_eps_delta`) and
  amplitude-independent maximization at `a = 1/2` (`eq:req_Nshot`).
* `Papers.arxiv_2209_03321.erfInv_sq_le_log_inv` and `tendsto_erfInv_sq_div_log_sqrt_pi_div`:
  global upper bound `erfinv²(1 - δ) ≤ ln(1 / δ)` and small-`δ` asymptotic equivalence
  `erfinv²(1 - δ) ~ ln(√π / δ)` (`main.tex:438-443`, `eq:epsilondeltascaling`).
* `Papers.arxiv_2209_03321.depthLimited_calls_bound` and `speedupFactor_expSchedule_bounds`:
  depth-limited `O(ε^{-(1+β)})` call trade-off (`eq:kpscaling`) and fixed-depth `Θ(d)` speedup
  factor `R_d` with `R_d / d → 4/3` (`main.tex:488-502`).
* `Papers.arxiv_2209_03321.optimalExpBase_bounds` and `tendsto_optimalExpBase`: strict sandwich
  `ν_lower < ν < ν_upper` and convergence `ν → 2` as `d → ∞` (`main.tex:889-906`, Appendix B).
-/

public section

namespace Papers.arxiv_2209_03321

open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open scoped NNReal

/-! ### Exponential Grover-depth schedule `D_EXP` (`eq:expsched`–`eq:epsilonscaling`) -/

/-- The standard exponential Grover-depth schedule `D_EXP = [0, 1, 2, 4, ..., 2^{q-2}]` of length
`q` (`main.tex:380`, `eq:expsched`). -/
def expSchedule (q : ℕ) : List ℕ :=
  List.ofFn fun j : Fin q => if j.1 = 0 then 0 else 2 ^ (j.1 - 1)

private theorem expSchedule_succ (q : ℕ) :
    expSchedule (q + 1) = expSchedule q ++ [if q = 0 then 0 else 2 ^ (q - 1)] := by
  unfold expSchedule
  rw [List.ofFn_succ']
  simp only [Fin.val_last, Fin.val_castSucc]
  cases q with
  | zero => simp
  | succ k => simp

/-- Exact formula for `S_{D_EXP}^{(1)}` (`main.tex:387`, `eq:SD1exp`): for `q = m + 2` depths with
maximum depth `d = 2^m`, `S_{D_EXP}^{(1)} = 4 d + m`. -/
theorem scheduleSum1_expSchedule_pow (m : ℕ) :
    scheduleSum1 (expSchedule (m + 2)) = 4 * (2 : ℝ) ^ m + (m : ℝ) := by
  induction m with
  | zero =>
    unfold expSchedule
    rw [scheduleSum1_eq_sum]
    norm_num [List.ofFn_succ]
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, expSchedule_succ]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      show m + 2 - 1 = m + 1 by omega]
    rw [scheduleSum1_append, scheduleSum1_cons, scheduleSum1_nil, add_zero, ih]
    push_cast
    ring

/-- Exact formula `S_{D_EXP}^{(1)} = 4 d + log₂ d` (`main.tex:387`, `eq:SD1exp`) for `d = 2^m`. -/
theorem scheduleSum1_expSchedule (m : ℕ) :
    scheduleSum1 (expSchedule (m + 2)) =
      4 * ((2 ^ m : ℕ) : ℝ) + Real.logb 2 ((2 ^ m : ℕ) : ℝ) := by
  rw [scheduleSum1_expSchedule_pow]
  have hlog : Real.logb 2 ((2 ^ m : ℕ) : ℝ) = (m : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlog]
  push_cast
  ring

/-- Exact squared formula for `S_{D_EXP}^{(2)}` (`main.tex:389`, `eq:SD2exp`): for `q = m + 2`
depths with maximum depth `d = 2^m`, `(S_{D_EXP}^{(2)})² = 16 d² / 3 + 8 d + m - 10 / 3`. -/
theorem scheduleSum2_sq_expSchedule_pow (m : ℕ) :
    (scheduleSum2 (expSchedule (m + 2))) ^ 2 =
      16 * ((2 : ℝ) ^ m) ^ 2 / 3 + 8 * (2 : ℝ) ^ m + (m : ℝ) - 10 / 3 := by
  induction m with
  | zero =>
    rw [scheduleSum2_sq]
    unfold expSchedule
    norm_num [List.ofFn_succ]
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, expSchedule_succ]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      show m + 2 - 1 = m + 1 by omega]
    have hadd : (scheduleSum2 (expSchedule (m + 2) ++ [2 ^ (m + 1)])) ^ 2 =
        (scheduleSum2 (expSchedule (m + 2))) ^ 2 + (2 * ((2 ^ (m + 1) : ℕ) : ℝ) + 1) ^ 2 := by
      rw [scheduleSum2_sq, scheduleSum2_sq]
      simp
    rw [hadd, ih]
    push_cast
    ring

/-- Exact formula `S_{D_EXP}^{(2)} = √(16 d² / 3 + 8 d + log₂ d - 10 / 3)` (`main.tex:389`,
`eq:SD2exp`) for `d = 2^m`. -/
theorem scheduleSum2_expSchedule (m : ℕ) :
    scheduleSum2 (expSchedule (m + 2)) =
      Real.sqrt (16 * ((2 ^ m : ℕ) : ℝ) ^ 2 / 3 + 8 * ((2 ^ m : ℕ) : ℝ) +
        Real.logb 2 ((2 ^ m : ℕ) : ℝ) - 10 / 3) := by
  have hlog : Real.logb 2 ((2 ^ m : ℕ) : ℝ) = (m : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlog]
  have hsq := scheduleSum2_sq_expSchedule_pow m
  rw [← Real.sqrt_sq (scheduleSum2_nonneg (expSchedule (m + 2))), hsq]
  push_cast
  rfl

/-- Formalization note counterexample (`main.tex:384`): for
`D_EXP = {d_0 = 0} ∪ {2^{j-1}}_{j=1}^{q-1}`, the maximum depth is `d_{q-1} = 2^{q-2}`, not
`d_{q-2}` as printed in `main.tex:384`. At `q = 3` (`D_EXP = [0, 1, 2]`), `S_{D_EXP}^{(1)} = 9`,
whereas substituting `d = d_{3-2} = d_1 = 1` into `4 d + log₂ d` gives `4 ≠ 9`. -/
theorem expSchedule_index_typo_counterexample :
    scheduleSum1 (expSchedule 3) = 9 ∧
      4 * ((expSchedule 3)[1]! : ℝ) + Real.logb 2 ((expSchedule 3)[1]! : ℝ) = 4 := by
  refine ⟨?_, ?_⟩
  · have h := scheduleSum1_expSchedule_pow 1
    norm_num at h
    exact h
  · have h1 : (expSchedule 3)[1]! = 1 := by decide
    rw [h1]
    simp

/-- Two-sided linear bounds `4 d ≤ S_{D_EXP}^{(1)} ≤ 5 d` (`main.tex:388`, `eq:SD1exp_scaling`). -/
theorem scheduleSum1_expSchedule_bounds (m : ℕ) :
    4 * (2 : ℝ) ^ m ≤ scheduleSum1 (expSchedule (m + 2)) ∧
      scheduleSum1 (expSchedule (m + 2)) ≤ 5 * (2 : ℝ) ^ m := by
  rw [scheduleSum1_expSchedule_pow]
  have hm : (m : ℝ) ≤ (2 : ℝ) ^ m := by
    have hnat : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
    exact_mod_cast hnat
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact ⟨by linarith, by linarith⟩

/-- Two-sided quadratic bounds `16/3 · d² ≤ (S_{D_EXP}^{(2)})² ≤ 10 d²` (`main.tex:390`,
`eq:SD2exp_scaling`). -/
theorem scheduleSum2_sq_expSchedule_bounds (m : ℕ) :
    16 / 3 * ((2 : ℝ) ^ m) ^ 2 ≤ (scheduleSum2 (expSchedule (m + 2))) ^ 2 ∧
      (scheduleSum2 (expSchedule (m + 2))) ^ 2 ≤ 10 * ((2 : ℝ) ^ m) ^ 2 := by
  rw [scheduleSum2_sq_expSchedule_pow]
  have hm : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hd1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  refine ⟨by linarith, ?_⟩
  rcases m with _ | m'
  · norm_num
  · have hd2 : (2 : ℝ) ≤ (2 : ℝ) ^ (m' + 1) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (m' + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    nlinarith

/-- Two-sided linear bounds `(4 / √3) d ≤ S_{D_EXP}^{(2)} ≤ √10 · d` (`main.tex:390`). -/
theorem scheduleSum2_expSchedule_bounds (m : ℕ) :
    4 / Real.sqrt 3 * (2 : ℝ) ^ m ≤ scheduleSum2 (expSchedule (m + 2)) ∧
      scheduleSum2 (expSchedule (m + 2)) ≤ Real.sqrt 10 * (2 : ℝ) ^ m := by
  have ⟨hlo, hhi⟩ := scheduleSum2_sq_expSchedule_bounds m
  have hS : 0 ≤ scheduleSum2 (expSchedule (m + 2)) := scheduleSum2_nonneg _
  have hd : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  refine ⟨?_, ?_⟩
  · have hsq : (4 / Real.sqrt 3 * (2 : ℝ) ^ m) ^ 2 = 16 / 3 * ((2 : ℝ) ^ m) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    have hnonneg : 0 ≤ 4 / Real.sqrt 3 * (2 : ℝ) ^ m := by positivity
    nlinarith
  · have hsq : (Real.sqrt 10 * (2 : ℝ) ^ m) ^ 2 = 10 * ((2 : ℝ) ^ m) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
    have hnonneg : 0 ≤ Real.sqrt 10 * (2 : ℝ) ^ m := by positivity
    nlinarith

/-- Schedule efficiency ratio `√(S_{D_EXP}^{(1)}) / S_{D_EXP}^{(2)} ≤ √(15 / (16 d))`
(`main.tex:396`, `eq:epsilonscaling`). -/
theorem sqrt_sum1_div_sum2_expSchedule_le (m : ℕ) :
    Real.sqrt (scheduleSum1 (expSchedule (m + 2))) / scheduleSum2 (expSchedule (m + 2)) ≤
      Real.sqrt (15 / (16 * (2 : ℝ) ^ m)) := by
  have h1 := (scheduleSum1_expSchedule_bounds m).2
  have h2 := (scheduleSum2_sq_expSchedule_bounds m).1
  have hS1 : 0 ≤ scheduleSum1 (expSchedule (m + 2)) := scheduleSum1_nonneg _
  have hS2 : 0 < scheduleSum2 (expSchedule (m + 2)) :=
    scheduleSum2_pos (by unfold expSchedule; simp)
  have hd : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [← Real.sqrt_sq hS2.le, ← Real.sqrt_div hS1]
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ (sq_pos_of_pos hS2) (by positivity)]
  nlinarith

/-! ### Asymptotic Gaussian RMSE and precision-targeting formulas (Section 3) -/

/-- Exact RMSE under the asymptotic Gaussian law `ã ~ N(a, I(a)⁻¹)` (`main.tex:349-350, 373`,
`eq:mlqae_avgerror_from_Nshot`, `eq:mlqae_avgerror_from_Ncalls`). -/
theorem gaussian_rmse_eq_mlqae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {aHat : Ω → ℝ} {D : List ℕ} {N_shot : ℕ} {a : ℝ}
    (hD : D ≠ []) (hN : 0 < N_shot) (ha0 : 0 < a) (ha1 : a < 1)
    (hLaw : HasLaw aHat
      (gaussianReal a ⟨(mlqaeFisherInfo D N_shot a)⁻¹,
        inv_nonneg.mpr (mlqaeFisherInfo_pos hD hN ha0 ha1).le⟩) P) :
    Real.sqrt (∫ ω, (aHat ω - a) ^ 2 ∂P) =
        Real.sqrt (a * (1 - a) / (N_shot : ℝ)) * (1 / scheduleSum2 D) ∧
      Real.sqrt (∫ ω, (aHat ω - a) ^ 2 ∂P) =
        Real.sqrt (a * (1 - a) / mlqaeCalls D N_shot) *
          (Real.sqrt (scheduleSum1 D) / scheduleSum2 D) := by
  set v : ℝ≥0 := ⟨(mlqaeFisherInfo D N_shot a)⁻¹,
    inv_nonneg.mpr (mlqaeFisherInfo_pos hD hN ha0 ha1).le⟩
  have hvar : ∫ ω, (aHat ω - a) ^ 2 ∂P = (v : ℝ) := by
    have hmean : ∫ ω, aHat ω ∂P = a := by
      rw [hLaw.integral_eq]
      exact integral_id_gaussianReal
    have hv := hLaw.variance_eq
    rw [variance_id_gaussianReal] at hv
    rw [variance_eq_integral hLaw.aemeasurable, hmean] at hv
    exact hv
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hS1 : 0 < scheduleSum1 D := scheduleSum1_pos hD
  have hS2 : 0 < scheduleSum2 D := scheduleSum2_pos hD
  have hNR : (0 : ℝ) < (N_shot : ℝ) := by positivity
  have hv_eq : (v : ℝ) = a * (1 - a) / (N_shot : ℝ) * (1 / (scheduleSum2 D) ^ 2) := by
    change (mlqaeFisherInfo D N_shot a)⁻¹ = _
    rw [mlqaeFisherInfo_eq]
    field_simp [hNR.ne', hS2.ne', ha0.ne', h1a.ne']
  refine ⟨?_, ?_⟩
  · rw [hvar, hv_eq, Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_sq hS2.le]
  · rw [hvar, hv_eq, Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_sq hS2.le, mlqaeCalls_eq, Real.sqrt_div (by positivity),
      Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    have hS1_sq : Real.sqrt (scheduleSum1 D) ≠ 0 := (Real.sqrt_pos.mpr hS1).ne'
    have hNR_sq : Real.sqrt (N_shot : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNR).ne'
    field_simp [hNR_sq, hS1_sq, hS2.ne']
    rw [Real.sqrt_mul (by positivity)]

/-- Required Fisher information `I = 2 erfinv²(1 - δ) / ε²` to target precision `ε` with
probability `1 - δ` (`main.tex:418`, `eq:fisher_info_from_eps_delta`). -/
noncomputable def requiredFisherInfo (ε δ : ℝ) : ℝ :=
  2 * (Real.erfInv (1 - δ)) ^ 2 / ε ^ 2

/-- Amplitude-dependent required shot count
`N_shot(a) = a(1 - a) · 2 erfinv²(1 - δ) / ((S_D^{(2)})² ε²)` (`main.tex:426`,
`eq:req_Nshot_inc_a`). -/
noncomputable def requiredShotsAt (D : List ℕ) (a ε δ : ℝ) : ℝ :=
  a * (1 - a) * (2 * (Real.erfInv (1 - δ)) ^ 2 / ((scheduleSum2 D) ^ 2 * ε ^ 2))

/-- Worst-case (amplitude-independent) required shot count
`N_shot = erfinv²(1 - δ) / (2 (S_D^{(2)})² ε²)` (`main.tex:434`, `eq:req_Nshot`). -/
noncomputable def requiredShots (D : List ℕ) (ε δ : ℝ) : ℝ :=
  (Real.erfInv (1 - δ)) ^ 2 / (2 * (scheduleSum2 D) ^ 2 * ε ^ 2)

/-- Formula for `requiredShots`. -/
theorem requiredShots_eq (D : List ℕ) (ε δ : ℝ) :
    requiredShots D ε δ = (Real.erfInv (1 - δ)) ^ 2 / (2 * (scheduleSum2 D) ^ 2 * ε ^ 2) := by
  rfl

/-- Required total oracle calls `N_calls = (S_D^{(1)} / (S_D^{(2)})²) · erfinv²(1 - δ) / (2 ε²)`
(`main.tex:488`). -/
noncomputable def requiredCalls (D : List ℕ) (ε δ : ℝ) : ℝ :=
  requiredShots D ε δ * scheduleSum1 D

/-- Formula for `requiredCalls`. -/
theorem requiredCalls_eq (D : List ℕ) (ε δ : ℝ) :
    requiredCalls D ε δ = requiredShots D ε δ * scheduleSum1 D := by
  rfl

/-- Speedup factor `R_D = (S_D^{(2)})² / S_D^{(1)}` relative to classical sampling `d = 0`
(`main.tex:494`). -/
noncomputable def speedupFactor (D : List ℕ) : ℝ :=
  (scheduleSum2 D) ^ 2 / scheduleSum1 D

/-- Exact Gaussian interval probability `P_{N(a, v)}(|X - a| ≤ ε) = erf(ε / √(2 v))`
(`main.tex:412`). -/
theorem gaussianReal_Icc_precision_eq_erf (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (gaussianReal a v).real (Set.Icc (a - ε) (a + ε)) =
      TauCeti.Real.erf (ε / Real.sqrt (2 * (v : ℝ))) := by
  have hle : a - ε ≤ a + ε := by linarith
  rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one a hv hle Set.Ioo_subset_Icc_self
    Set.Subset.rfl]
  rw [show (a + ε - a) / Real.sqrt (v : ℝ) = ε / Real.sqrt (v : ℝ) by ring,
    show (a - ε - a) / Real.sqrt (v : ℝ) = -(ε / Real.sqrt (v : ℝ)) by ring,
    TauCeti.Probability.cdf_gaussianReal_zero_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one,
    neg_div, TauCeti.Real.erf_neg, div_div, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (v : ℝ)),
    mul_comm (v : ℝ) 2]
  ring

/-- **Exact inversion of the Gaussian precision probability** (`main.tex:415-420`,
`eq:fisher_info_from_eps_delta`): for `I > 0`, `ε > 0`, and `δ ∈ (0, 1)`,
`P_{N(a, I⁻¹)}(|X - a| ≤ ε) = 1 - δ ↔ I = 2 erfinv²(1 - δ) / ε²`. -/
theorem gaussian_precision_prob_eq_iff (a : ℝ) {I ε δ : ℝ}
    (hI : 0 < I) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (gaussianReal a ⟨I⁻¹, inv_nonneg.mpr hI.le⟩).real (Set.Icc (a - ε) (a + ε)) = 1 - δ ↔
      I = requiredFisherInfo ε δ := by
  have hv_ne : (⟨I⁻¹, inv_nonneg.mpr hI.le⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have h0 : I⁻¹ = 0 := congrArg NNReal.toReal h
    exact (inv_pos.mpr hI).ne' h0
  rw [gaussianReal_Icc_precision_eq_erf a hv_ne hε.le]
  change TauCeti.Real.erf (ε / Real.sqrt (2 * I⁻¹)) = 1 - δ ↔ _
  have hy : 1 - δ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have herf_pos : 0 < Real.erfInv (1 - δ) := Real.erfInv_pos_iff.mpr ⟨by linarith, by linarith⟩
  have harg_pos : 0 < ε / Real.sqrt (2 * I⁻¹) := by positivity
  rw [← Real.erfInv_eq_iff hy, eq_comm]
  constructor
  · intro heq
    have hsq : (ε / Real.sqrt (2 * I⁻¹)) ^ 2 = (Real.erfInv (1 - δ)) ^ 2 :=
      congrArg (· ^ 2) heq
    rw [div_pow, Real.sq_sqrt (by positivity)] at hsq
    unfold requiredFisherInfo
    have h2I : 2 * I⁻¹ ≠ 0 := by positivity
    field_simp [hI.ne', hε.ne', h2I] at hsq ⊢
    linarith
  · intro hIeq
    have hsq : (ε / Real.sqrt (2 * I⁻¹)) ^ 2 = (Real.erfInv (1 - δ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), hIeq, requiredFisherInfo]
      field_simp [herf_pos.ne', hε.ne']
    nlinarith

/-- Monotonicity version of `gaussian_precision_prob_eq_iff`: achieving probability `≥ 1 - δ`
is equivalent to `I ≥ 2 erfinv²(1 - δ) / ε²`. -/
theorem gaussian_precision_prob_ge_iff (a : ℝ) {I ε δ : ℝ}
    (hI : 0 < I) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (gaussianReal a ⟨I⁻¹, inv_nonneg.mpr hI.le⟩).real (Set.Icc (a - ε) (a + ε)) ↔
      requiredFisherInfo ε δ ≤ I := by
  have hv_ne : (⟨I⁻¹, inv_nonneg.mpr hI.le⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have h0 : I⁻¹ = 0 := congrArg NNReal.toReal h
    exact (inv_pos.mpr hI).ne' h0
  rw [gaussianReal_Icc_precision_eq_erf a hv_ne hε.le]
  change 1 - δ ≤ TauCeti.Real.erf (ε / Real.sqrt (2 * I⁻¹)) ↔ _
  have hy : 1 - δ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have herf_pos : 0 < Real.erfInv (1 - δ) := Real.erfInv_pos_iff.mpr ⟨by linarith, by linarith⟩
  have harg_pos : 0 < ε / Real.sqrt (2 * I⁻¹) := by positivity
  rw [← Real.erfInv_le_iff hy]
  constructor
  · intro hle
    have hsq : (Real.erfInv (1 - δ)) ^ 2 ≤ (ε / Real.sqrt (2 * I⁻¹)) ^ 2 := by nlinarith
    rw [div_pow, Real.sq_sqrt (by positivity)] at hsq
    unfold requiredFisherInfo
    rw [div_le_iff₀ (sq_pos_of_pos hε)]
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * I⁻¹)).mp hsq
    have hIpos : 0 < I := hI
    have hcalc : (Real.erfInv (1 - δ)) ^ 2 * (2 * I⁻¹) * I ≤ ε ^ 2 * I :=
      mul_le_mul_of_nonneg_right hmul hIpos.le
    have hsimp : (Real.erfInv (1 - δ)) ^ 2 * (2 * I⁻¹) * I = 2 * (Real.erfInv (1 - δ)) ^ 2 := by
      field_simp [hI.ne']
    linarith
  · intro hle
    unfold requiredFisherInfo at hle
    have hsq : (Real.erfInv (1 - δ)) ^ 2 ≤ (ε / Real.sqrt (2 * I⁻¹)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
      have h1 : 2 * (Real.erfInv (1 - δ)) ^ 2 ≤ I * ε ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hε)).mp hle
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hI).le
      have hsimp1 : 2 * (Real.erfInv (1 - δ)) ^ 2 * I⁻¹ =
          (Real.erfInv (1 - δ)) ^ 2 * (2 * I⁻¹) := by ring
      have hsimp2 : I * ε ^ 2 * I⁻¹ = ε ^ 2 := by field_simp [hI.ne']
      linarith
    nlinarith

/-- Combining `I(a) = (N_shot / (a (1 - a))) (S_D^{(2)})²` with `requiredFisherInfo` yields
`eq:req_Nshot_inc_a` (`main.tex:426`). -/
theorem mlqaeFisherInfo_eq_required_iff {D : List ℕ} {N_shot : ℕ} {a ε δ : ℝ}
    (hD : D ≠ []) (ha0 : 0 < a) (ha1 : a < 1) :
    mlqaeFisherInfo D N_shot a = requiredFisherInfo ε δ ↔
      (N_shot : ℝ) = requiredShotsAt D a ε δ := by
  rw [mlqaeFisherInfo_eq]
  unfold requiredFisherInfo requiredShotsAt
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hS2 : 0 < scheduleSum2 D := scheduleSum2_pos hD
  constructor <;> intro h <;> field_simp [ha0.ne', h1a.ne', hS2.ne'] at h ⊢ <;> linarith

/-- Maximization over unknown `a ∈ [0, 1]` (`main.tex:430-436`, `eq:req_Nshot`):
`requiredShotsAt D a ε δ ≤ requiredShots D ε δ` for all `a`, with equality at `a = 1 / 2`. -/
theorem requiredShotsAt_le_requiredShots (D : List ℕ) (a ε δ : ℝ) :
    requiredShotsAt D a ε δ ≤ requiredShots D ε δ := by
  unfold requiredShotsAt requiredShots
  have ha : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
  have hnonneg : 0 ≤ 2 * (Real.erfInv (1 - δ)) ^ 2 / ((scheduleSum2 D) ^ 2 * ε ^ 2) := by
    positivity
  calc a * (1 - a) * (2 * (Real.erfInv (1 - δ)) ^ 2 / ((scheduleSum2 D) ^ 2 * ε ^ 2))
      ≤ (1 / 4) * (2 * (Real.erfInv (1 - δ)) ^ 2 / ((scheduleSum2 D) ^ 2 * ε ^ 2)) :=
        mul_le_mul_of_nonneg_right ha hnonneg
    _ = (Real.erfInv (1 - δ)) ^ 2 / (2 * (scheduleSum2 D) ^ 2 * ε ^ 2) := by ring

/-- Exact attainment of the worst-case shot count at `a = 1 / 2` (`main.tex:431`). -/
theorem requiredShotsAt_half (D : List ℕ) (ε δ : ℝ) :
    requiredShotsAt D (1 / 2) ε δ = requiredShots D ε δ := by
  unfold requiredShotsAt requiredShots
  ring

/-- Worst-case Gaussian precision guarantee (`main.tex:430-436`): choosing
`N_shot ≥ requiredShots D ε δ` achieves `P_{N(a, I(a)⁻¹)}(|ã - a| ≤ ε) ≥ 1 - δ` uniformly for
every target amplitude `a ∈ (0, 1)`. -/
theorem requiredShots_worstCase_guarantee {D : List ℕ} {N_shot : ℕ} {a ε δ : ℝ}
    (hD : D ≠ []) (hN0 : 0 < N_shot) (ha0 : 0 < a) (ha1 : a < 1)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : requiredShots D ε δ ≤ (N_shot : ℝ)) :
    1 - δ ≤ (gaussianReal a ⟨(mlqaeFisherInfo D N_shot a)⁻¹,
      inv_nonneg.mpr (mlqaeFisherInfo_pos hD hN0 ha0 ha1).le⟩).real (Set.Icc (a - ε) (a + ε)) := by
  rw [gaussian_precision_prob_ge_iff a (mlqaeFisherInfo_pos hD hN0 ha0 ha1) hε hδ0 hδ1]
  have hle : requiredShotsAt D a ε δ ≤ (N_shot : ℝ) :=
    (requiredShotsAt_le_requiredShots D a ε δ).trans hN
  unfold requiredShotsAt at hle
  rw [mlqaeFisherInfo_eq]
  unfold requiredFisherInfo
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hS2 : 0 < scheduleSum2 D := scheduleSum2_pos hD
  have hmul := mul_le_mul_of_nonneg_right hle
    (by positivity : 0 ≤ (scheduleSum2 D) ^ 2 / (a * (1 - a)))
  calc 2 * (Real.erfInv (1 - δ)) ^ 2 / ε ^ 2
      = a * (1 - a) * (2 * (Real.erfInv (1 - δ)) ^ 2 / ((scheduleSum2 D) ^ 2 * ε ^ 2)) *
          ((scheduleSum2 D) ^ 2 / (a * (1 - a))) := by
        field_simp [ha0.ne', h1a.ne', hS2.ne', hε.ne']
    _ ≤ (N_shot : ℝ) * ((scheduleSum2 D) ^ 2 / (a * (1 - a))) := hmul
    _ = (N_shot : ℝ) / (a * (1 - a)) * (scheduleSum2 D) ^ 2 := by ring

/-! ### Small-`δ` bounds and asymptotics for `erfinv²(1 - δ)` (`main.tex:438-445`) -/

private theorem integral_Ioi_exp_neg_sq (x : ℝ) :
    ∫ t in Set.Ioi x, rexp (-t ^ 2) = √π / 2 * TauCeti.Real.erfc x := by
  have hint : Integrable (fun t : ℝ => rexp (-t ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (μ := volume)
    (f := fun t : ℝ => rexp (-t ^ 2)) x hint.integrableOn tendsto_id
  have hlim2 : Tendsto (fun b : ℝ => ∫ t in x..b, rexp (-t ^ 2)) atTop
      (𝓝 (√π / 2 * TauCeti.Real.erfc x)) := by
    have hsplit : ∀ b : ℝ, (∫ t in x..b, rexp (-t ^ 2)) =
        (∫ t in (0 : ℝ)..b, rexp (-t ^ 2)) - ∫ t in (0 : ℝ)..x, rexp (-t ^ 2) := fun b =>
      (intervalIntegral.integral_interval_sub_left
        ((by fun_prop : Continuous fun t : ℝ => rexp (-t ^ 2)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => rexp (-t ^ 2)).intervalIntegrable _ _)).symm
    have herf_b : ∀ z : ℝ, (∫ t in (0 : ℝ)..z, rexp (-t ^ 2)) = √π / 2 * TauCeti.Real.erf z := by
      intro z
      rw [TauCeti.Real.erf_def]
      have hπ : √π ≠ 0 := by positivity
      field_simp [hπ]
    have ht : Tendsto (fun b : ℝ => √π / 2 * TauCeti.Real.erf b - √π / 2 * TauCeti.Real.erf x)
        atTop (𝓝 (√π / 2 * 1 - √π / 2 * TauCeti.Real.erf x)) :=
      (TauCeti.Real.tendsto_erf_atTop.const_mul (√π / 2)).sub tendsto_const_nhds
    have hval : √π / 2 * 1 - √π / 2 * TauCeti.Real.erf x = √π / 2 * TauCeti.Real.erfc x := by
      rw [TauCeti.Real.erfc_def]; ring
    rw [hval] at ht
    exact ht.congr fun b => by rw [hsplit b, herf_b b, herf_b x]
  exact tendsto_nhds_unique hlim hlim2

/-- Elementary global upper bound `erfc(x) ≤ exp(-x²)` for all `x ≥ 0`. -/
theorem erfc_le_exp_neg_sq {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.Real.erfc x ≤ rexp (-x ^ 2) := by
  have hint_all : Integrable (fun t : ℝ => rexp (-t ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hint_pos : IntegrableOn (fun s : ℝ => rexp (-s ^ 2)) (Set.Ioi (0 : ℝ)) volume :=
    hint_all.integrableOn
  have hshift : ∫ t in Set.Ioi x, rexp (-t ^ 2) = ∫ s in Set.Ioi (0 : ℝ), rexp (-(s + x) ^ 2) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (μ := volume) _ x]
    congr 1
    funext s
    by_cases hs : (0 : ℝ) < s
    · have hsx : x < s + x := by linarith
      simp [Set.indicator_of_mem (show s ∈ Set.Ioi (0 : ℝ) from hs),
        Set.indicator_of_mem (show s + x ∈ Set.Ioi x from hsx)]
    · have hsx : ¬ (x < s + x) := by linarith
      simp [Set.indicator_of_notMem (show s ∉ Set.Ioi (0 : ℝ) from hs),
        Set.indicator_of_notMem (show s + x ∉ Set.Ioi x from hsx)]
  have hle : ∫ s in Set.Ioi (0 : ℝ), rexp (-(s + x) ^ 2) ≤
      ∫ s in Set.Ioi (0 : ℝ), rexp (-x ^ 2) * rexp (-s ^ 2) := by
    refine setIntegral_mono_on ?_ (hint_pos.const_mul _) measurableSet_Ioi fun s hs => ?_
    · exact (hint_all.comp_add_right x).integrableOn
    · rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hs0 : (0 : ℝ) < s := hs
      nlinarith
  rw [integral_const_mul, show ∫ s in Set.Ioi (0 : ℝ), rexp (-s ^ 2) = √π / 2 by
    simpa using integral_gaussian_Ioi 1] at hle
  rw [← hshift, integral_Ioi_exp_neg_sq] at hle
  have hπ : 0 < √π / 2 := by positivity
  nlinarith

/-- Elementary lower bound `(2 / √π) exp(-(x + 1)²) ≤ erfc(x)` for all `x ≥ 0`. -/
theorem exp_neg_add_one_sq_le_erfc {x : ℝ} (hx : 0 ≤ x) :
    2 / √π * rexp (-(x + 1) ^ 2) ≤ TauCeti.Real.erfc x := by
  have hint : IntegrableOn (fun t : ℝ => rexp (-t ^ 2)) (Set.Ioi x) volume := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn
  have hsub : Set.Ioc x (x + 1) ⊆ Set.Ioi x := fun _ ht => ht.1
  have h1 : rexp (-(x + 1) ^ 2) ≤ ∫ t in Set.Ioc x (x + 1), rexp (-t ^ 2) := by
    have hconst : ∫ _t in Set.Ioc x (x + 1), rexp (-(x + 1) ^ 2) = rexp (-(x + 1) ^ 2) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
      ring
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
      measurableSet_Ioc fun t ht => ?_
    apply Real.exp_le_exp.mpr
    have ht1 : x ≤ t := ht.1.le
    have ht2 : t ≤ x + 1 := ht.2
    nlinarith
  have h2 : ∫ t in Set.Ioc x (x + 1), rexp (-t ^ 2) ≤ ∫ t in Set.Ioi x, rexp (-t ^ 2) :=
    setIntegral_mono_set hint (ae_of_all _ fun t => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall hsub)
  rw [integral_Ioi_exp_neg_sq] at h2
  have hπ : 0 < √π := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hπ]
  linarith

/-- Global upper bound `erfinv²(1 - δ) ≤ ln(1 / δ)` for every `δ ∈ (0, 1)` (`main.tex:438-441`). -/
theorem erfInv_sq_le_log_inv {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (Real.erfInv (1 - δ)) ^ 2 ≤ Real.log (1 / δ) := by
  have hx : 0 < Real.erfInv (1 - δ) := Real.erfInv_pos_iff.mpr ⟨by linarith, by linarith⟩
  have herfc : TauCeti.Real.erfc (Real.erfInv (1 - δ)) = δ := by
    rw [TauCeti.Real.erfc_def, Real.erf_erfInv ⟨by linarith, by linarith⟩]
    ring
  have hle : δ ≤ rexp (-(Real.erfInv (1 - δ)) ^ 2) :=
    herfc.symm.trans_le (erfc_le_exp_neg_sq hx.le)
  have hlog := Real.log_le_log hδ0 hle
  rw [Real.log_exp] at hlog
  rw [one_div, Real.log_inv]
  linarith

/-- Small-`δ` asymptotic equivalence `erfinv²(1 - δ) ~ ln(1 / δ)` as `δ → 0⁺`
(`main.tex:438-443`). -/
theorem tendsto_erfInv_sq_div_log_inv :
    Tendsto (fun δ : ℝ => (Real.erfInv (1 - δ)) ^ 2 / Real.log (1 / δ)) (𝓝[>] 0) (𝓝 1) := by
  have h1sub : Tendsto (fun δ : ℝ => 1 - δ) (𝓝[>] (0 : ℝ)) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun δ : ℝ => (1 : ℝ) - δ) (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) - 0)) :=
        (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
      simpa using h0
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      change 1 - δ < 1
      linarith
  have hE_top : Tendsto (fun δ : ℝ => Real.erfInv (1 - δ)) (𝓝[>] 0) atTop :=
    Real.tendsto_erfInv_nhdsLT_one.comp h1sub
  have hlog_top : Tendsto (fun δ : ℝ => Real.log (1 / δ)) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun δ : ℝ => δ⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    exact (Real.tendsto_log_atTop.comp hinv).congr fun δ => by simp [one_div]
  have hinvE : Tendsto (fun δ : ℝ => (Real.erfInv (1 - δ))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hE_top
  have hratio_sq : Tendsto (fun δ : ℝ => (1 + (Real.erfInv (1 - δ))⁻¹) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)).add hinvE).pow 2
    simpa using h
  have hlog_const : Tendsto (fun δ : ℝ => Real.log (2 / √π) / Real.log (1 / δ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hlow_lim :
      Tendsto (fun δ : ℝ => (1 + Real.log (2 / √π) / Real.log (1 / δ)) /
          (1 + (Real.erfInv (1 - δ))⁻¹) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)).add hlog_const).div hratio_sq one_ne_zero
    rw [add_zero, div_one] at h
    exact h.congr fun _ => rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · have hmem : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hmem] with δ hδ
    have hδ0 : 0 < δ := hδ.1
    have hδ1 : δ < 1 := by linarith [hδ.2]
    have hlog_pos : 0 < Real.log (1 / δ) :=
      Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hδ0).mpr hδ1)
    have hE_pos : 0 < Real.erfInv (1 - δ) :=
      Real.erfInv_pos_iff.mpr ⟨by linarith, by linarith⟩
    have herfc : TauCeti.Real.erfc (Real.erfInv (1 - δ)) = δ := by
      rw [TauCeti.Real.erfc_def, Real.erf_erfInv ⟨by linarith, by linarith⟩]
      ring
    have hlo_erfc : 2 / √π * rexp (-(Real.erfInv (1 - δ) + 1) ^ 2) ≤ δ :=
      (exp_neg_add_one_sq_le_erfc hE_pos.le).trans_eq herfc
    have hlo_log := Real.log_le_log (by positivity) hlo_erfc
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlo_log
    have hbound : Real.log (1 / δ) + Real.log (2 / √π) ≤ (Real.erfInv (1 - δ) + 1) ^ 2 := by
      rw [one_div, Real.log_inv]
      linarith
    have hfac : (Real.erfInv (1 - δ) + 1) ^ 2 =
        (Real.erfInv (1 - δ)) ^ 2 * (1 + (Real.erfInv (1 - δ))⁻¹) ^ 2 := by
      field_simp [hE_pos.ne']
    rw [hfac] at hbound
    have hpos1 : 0 < (1 + (Real.erfInv (1 - δ))⁻¹) ^ 2 := by positivity
    rw [div_le_div_iff₀ hpos1 hlog_pos]
    have hrew : (1 + Real.log (2 / √π) / Real.log (1 / δ)) * Real.log (1 / δ) =
        Real.log (1 / δ) + Real.log (2 / √π) := by
      field_simp [hlog_pos.ne']
    linarith
  · have hmem : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hmem] with δ hδ
    have hδ0 : 0 < δ := hδ.1
    have hδ1 : δ < 1 := by linarith [hδ.2]
    have hlog_pos : 0 < Real.log (1 / δ) :=
      Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hδ0 |>.mpr hδ1)
    exact (div_le_one hlog_pos).mpr (erfInv_sq_le_log_inv hδ0 hδ1)

/-- Small-`δ` asymptotic equivalence `erfinv²(1 - δ) ~ ln(√π / δ)` as `δ → 0⁺` (`main.tex:438`). -/
theorem tendsto_erfInv_sq_div_log_sqrt_pi_div :
    Tendsto (fun δ : ℝ => (Real.erfInv (1 - δ)) ^ 2 / Real.log (√π / δ)) (𝓝[>] 0) (𝓝 1) := by
  have hlog_top : Tendsto (fun δ : ℝ => Real.log (1 / δ)) (𝓝[>] 0) atTop :=
    (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).congr fun δ => by simp [one_div]
  have hlog_ratio :
      Tendsto (fun δ : ℝ => Real.log (√π / δ) / Real.log (1 / δ)) (𝓝[>] 0) (𝓝 1) := by
    have hlim : Tendsto (fun δ : ℝ => 1 + Real.log (√π) / Real.log (1 / δ)) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds (x := (1 : ℝ)).add (tendsto_const_nhds.div_atTop hlog_top)
    refine hlim.congr' ?_
    have hmem : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hmem] with δ hδ
    have hδ0 : 0 < δ := hδ.1
    have hδ1 : δ < 1 := by linarith [hδ.2]
    have hlog_pos : 0 < Real.log (1 / δ) :=
      Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hδ0).mpr hδ1)
    have hsplit : Real.log (√π / δ) = Real.log (√π) + Real.log (1 / δ) := by
      rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]
    rw [hsplit]
    field_simp [hlog_pos.ne']
    ring
  have hdiv : Tendsto
      (fun δ : ℝ => ((Real.erfInv (1 - δ)) ^ 2 / Real.log (1 / δ)) /
        (Real.log (√π / δ) / Real.log (1 / δ))) (𝓝[>] 0) (𝓝 1) := by
    have h := tendsto_erfInv_sq_div_log_inv.div hlog_ratio one_ne_zero
    rw [div_one] at h
    exact h.congr fun _ => rfl
  refine hdiv.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hmem] with δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ < 1 := by linarith [hδ.2]
  have hlog_pos : 0 < Real.log (1 / δ) :=
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hδ0).mpr hδ1)
  have hlog_pi_pos : 0 < Real.log (√π / δ) := by
    apply Real.log_pos
    have hpi : (1 : ℝ) < √π := by
      rw [Real.lt_sqrt zero_le_one]
      linarith [Real.two_le_pi]
    rw [one_lt_div hδ0]
    linarith
  field_simp [hlog_pos.ne', hlog_pi_pos.ne']

/-- Explicit precision-call scaling bound for `D_EXP` (`main.tex:441`, `eq:epsilondeltascaling`):
`ε √N_calls ≤ √(15 / 32 · ln(1 / δ) / d)`. -/
theorem eps_sqrt_requiredCalls_expSchedule_le (m : ℕ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ε * Real.sqrt (requiredCalls (expSchedule (m + 2)) ε δ) ≤
      Real.sqrt (15 / 32 * (Real.log (1 / δ) / (2 : ℝ) ^ m)) := by
  have hS1 := (scheduleSum1_expSchedule_bounds m).2
  have hS2 := (scheduleSum2_sq_expSchedule_bounds m).1
  have herf := erfInv_sq_le_log_inv hδ0 hδ1
  have hcalls_nonneg : 0 ≤ requiredCalls (expSchedule (m + 2)) ε δ := by
    unfold requiredCalls requiredShots
    have := scheduleSum1_nonneg (expSchedule (m + 2))
    positivity
  have hmul_sq : ε * Real.sqrt (requiredCalls (expSchedule (m + 2)) ε δ) =
      Real.sqrt (ε ^ 2 * requiredCalls (expSchedule (m + 2)) ε δ) := by
    rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
  rw [hmul_sq]
  apply Real.sqrt_le_sqrt
  unfold requiredCalls requiredShots
  have hS2_pos : 0 < (scheduleSum2 (expSchedule (m + 2))) ^ 2 := by
    have : 0 < scheduleSum2 (expSchedule (m + 2)) :=
      scheduleSum2_pos (by unfold expSchedule; simp)
    positivity
  have hsimp : ε ^ 2 * ((Real.erfInv (1 - δ)) ^ 2 /
      (2 * (scheduleSum2 (expSchedule (m + 2))) ^ 2 * ε ^ 2) *
      scheduleSum1 (expSchedule (m + 2))) =
      (Real.erfInv (1 - δ)) ^ 2 * scheduleSum1 (expSchedule (m + 2)) /
        (2 * (scheduleSum2 (expSchedule (m + 2))) ^ 2) := by
    field_simp [hε.ne', hS2_pos.ne']
  rw [hsimp]
  have hd : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_iff₀ (by positivity)]
  have hlog_nonneg : 0 ≤ Real.log (1 / δ) :=
    (Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hδ0).mpr hδ1)).le
  have hstep1 : (Real.erfInv (1 - δ)) ^ 2 * scheduleSum1 (expSchedule (m + 2)) ≤
      Real.log (1 / δ) * (5 * (2 : ℝ) ^ m) :=
    mul_le_mul herf hS1 (scheduleSum1_nonneg _) hlog_nonneg
  have hstep2 : 15 / 32 * (Real.log (1 / δ) / (2 : ℝ) ^ m) *
      (2 * (16 / 3 * ((2 : ℝ) ^ m) ^ 2)) = Real.log (1 / δ) * (5 * (2 : ℝ) ^ m) := by
    field_simp [hd.ne']; ring
  have hstep3 : 15 / 32 * (Real.log (1 / δ) / (2 : ℝ) ^ m) *
      (2 * (16 / 3 * ((2 : ℝ) ^ m) ^ 2)) ≤
      15 / 32 * (Real.log (1 / δ) / (2 : ℝ) ^ m) *
        (2 * (scheduleSum2 (expSchedule (m + 2))) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-! ### Depth-limited trade-off and fixed-depth speedup factor (`ssec:depthlimited`) -/

/-- **Depth-limited trade-off with the exponential schedule** (`main.tex:462, 468-469`,
`eq:kpscaling`): for `0 ≤ β ≤ 1`, if the maximum depth `d = 2^m` satisfies `d ≥ c₀ ε^{-(1-β)}`,
then `N_calls ≤ (15 / (32 c₀)) ln(1 / δ) ε^{-(1 + β)} = O(ε^{-(1 + β)})`. -/
theorem depthLimited_calls_bound (m : ℕ) {β c₀ ε δ : ℝ}
    (hc₀ : 0 < c₀) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hd : c₀ * ε ^ (-(1 - β)) ≤ (2 : ℝ) ^ m) :
    requiredCalls (expSchedule (m + 2)) ε δ ≤
      15 / (32 * c₀) * Real.log (1 / δ) * ε ^ (-(1 + β)) := by
  have hbase := eps_sqrt_requiredCalls_expSchedule_le m hε hδ0 hδ1
  have hcalls_nonneg : 0 ≤ requiredCalls (expSchedule (m + 2)) ε δ := by
    unfold requiredCalls requiredShots
    have := scheduleSum1_nonneg (expSchedule (m + 2))
    positivity
  have hlog_nonneg : 0 ≤ Real.log (1 / δ) :=
    (Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hδ0).mpr hδ1)).le
  have hsq : ε ^ 2 * requiredCalls (expSchedule (m + 2)) ε δ ≤
      15 / 32 * (Real.log (1 / δ) / (2 : ℝ) ^ m) := by
    have h1 : (ε * Real.sqrt (requiredCalls (expSchedule (m + 2)) ε δ)) ^ 2 ≤
        (Real.sqrt (15 / 32 * (Real.log (1 / δ) / (2 : ℝ) ^ m))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hε.le (Real.sqrt_nonneg _)) hbase 2
    rw [mul_pow, Real.sq_sqrt hcalls_nonneg, Real.sq_sqrt (by positivity)] at h1
    exact h1
  have hd_pos : 0 < c₀ * ε ^ (-(1 - β)) := by positivity
  have hinv_d : 1 / ((2 : ℝ) ^ m) ≤ 1 / (c₀ * ε ^ (-(1 - β))) :=
    one_div_le_one_div_of_le hd_pos hd
  have hbound1 : requiredCalls (expSchedule (m + 2)) ε δ ≤
      15 / 32 * (Real.log (1 / δ) / (c₀ * ε ^ (-(1 - β)))) / ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε)]
    calc requiredCalls (expSchedule (m + 2)) ε δ * ε ^ 2
        = ε ^ 2 * requiredCalls (expSchedule (m + 2)) ε δ := mul_comm _ _
      _ ≤ 15 / 32 * (Real.log (1 / δ) / (2 : ℝ) ^ m) := hsq
      _ = 15 / 32 * Real.log (1 / δ) * (1 / (2 : ℝ) ^ m) := by ring
      _ ≤ 15 / 32 * Real.log (1 / δ) * (1 / (c₀ * ε ^ (-(1 - β)))) :=
          mul_le_mul_of_nonneg_left hinv_d (by positivity)
      _ = 15 / 32 * (Real.log (1 / δ) / (c₀ * ε ^ (-(1 - β)))) := by ring
  refine hbound1.trans_eq ?_
  have hrpow : (ε ^ (-(1 - β)) * ε ^ 2)⁻¹ = ε ^ (-(1 + β)) := by
    rw [show ε ^ (2 : ℕ) = ε ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hε, ← Real.rpow_neg hε.le]
    congr 1; ring
  calc 15 / 32 * (Real.log (1 / δ) / (c₀ * ε ^ (-(1 - β)))) / ε ^ 2
      = 15 / (32 * c₀) * Real.log (1 / δ) * (ε ^ (-(1 - β)) * ε ^ 2)⁻¹ := by
        field_simp [hc₀.ne', hε.ne', (Real.rpow_pos_of_pos hε _).ne']
    _ = 15 / (32 * c₀) * Real.log (1 / δ) * ε ^ (-(1 + β)) := by rw [hrpow]

/-- Classical sampling schedule `D = [0]` satisfies `S_{[0]}^{(1)} = S_{[0]}^{(2)} = 1`
(`main.tex:491`). -/
theorem classical_scheduleSums :
    scheduleSum1 [0] = 1 ∧ scheduleSum2 [0] = 1 := by
  rw [scheduleSum1_cons, scheduleSum1_nil, scheduleSum2_eq_sqrt]
  norm_num

/-- Ratio of classical-sampling calls to schedule-`D` calls equals the speedup factor
`R_D = (S_D^{(2)})² / S_D^{(1)}` (`main.tex:491-495`). -/
theorem requiredCalls_classical_div_eq_speedupFactor {D : List ℕ} {ε δ : ℝ}
    (hD : D ≠ []) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    requiredCalls [0] ε δ / requiredCalls D ε δ = speedupFactor D := by
  unfold requiredCalls requiredShots speedupFactor
  rw [classical_scheduleSums.1, classical_scheduleSums.2]
  have hS1 : 0 < scheduleSum1 D := scheduleSum1_pos hD
  have hS2 : 0 < scheduleSum2 D := scheduleSum2_pos hD
  have herf : 0 < Real.erfInv (1 - δ) := Real.erfInv_pos_iff.mpr ⟨by linarith, by linarith⟩
  field_simp [hS1.ne', hS2.ne', hε.ne', herf.ne']

/-- Exact formula for the speedup factor `R_d` when `d = 2^m` (`main.tex:500`). -/
theorem speedupFactor_expSchedule (m : ℕ) :
    speedupFactor (expSchedule (m + 2)) =
      (16 * ((2 ^ m : ℕ) : ℝ) ^ 2 / 3 + 8 * ((2 ^ m : ℕ) : ℝ) +
          Real.logb 2 ((2 ^ m : ℕ) : ℝ) - 10 / 3) /
        (4 * ((2 ^ m : ℕ) : ℝ) + Real.logb 2 ((2 ^ m : ℕ) : ℝ)) := by
  unfold speedupFactor
  rw [scheduleSum1_expSchedule, scheduleSum2_sq_expSchedule_pow]
  have hlog : Real.logb 2 ((2 ^ m : ℕ) : ℝ) = (m : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlog]
  push_cast
  rfl

/-- Two-sided linear bounds `(16 / 15) d ≤ R_d ≤ (5 / 2) d`, proving `R_d = Θ(d)`
(`main.tex:501`, `eq:speedupfactorscaling`). -/
theorem speedupFactor_expSchedule_bounds (m : ℕ) :
    16 / 15 * (2 : ℝ) ^ m ≤ speedupFactor (expSchedule (m + 2)) ∧
      speedupFactor (expSchedule (m + 2)) ≤ 5 / 2 * (2 : ℝ) ^ m := by
  unfold speedupFactor
  have ⟨h1lo, h1hi⟩ := scheduleSum1_expSchedule_bounds m
  have ⟨h2lo, h2hi⟩ := scheduleSum2_sq_expSchedule_bounds m
  have hd : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hS1 : 0 < scheduleSum1 (expSchedule (m + 2)) := by linarith
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hS1]; nlinarith
  · rw [div_le_iff₀ hS1]; nlinarith

/-- Asymptotic speedup constant `R_d / d → 4 / 3` as `d = 2^m → ∞` (`main.tex:500-501`). -/
theorem tendsto_speedupFactor_expSchedule_div :
    Tendsto (fun m : ℕ => speedupFactor (expSchedule (m + 2)) / (2 : ℝ) ^ m) atTop (𝓝 (4 / 3)) := by
  have hd_top : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hinv : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hd_top
  have hm_div : Tendsto (fun m : ℕ => (m : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
    have hpow := tendsto_pow_const_div_const_pow_of_one_lt (k := 1) (r := (2 : ℝ)) (by norm_num)
    simpa only [pow_one] using hpow
  have hnum : Tendsto (fun m : ℕ =>
      16 / 3 + 8 * ((2 : ℝ) ^ m)⁻¹ + ((m : ℝ) / (2 : ℝ) ^ m) * ((2 : ℝ) ^ m)⁻¹ -
        10 / 3 * (((2 : ℝ) ^ m)⁻¹) ^ 2) atTop (𝓝 (16 / 3)) := by
    have h := (((tendsto_const_nhds (x := (16 / 3 : ℝ))).add (hinv.const_mul 8)).add
      (hm_div.mul hinv)).sub ((hinv.pow 2).const_mul (10 / 3))
    simpa using h
  have hden : Tendsto (fun m : ℕ => 4 + (m : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 4) := by
    simpa using tendsto_const_nhds.add hm_div
  have hquot : Tendsto (fun m : ℕ =>
      (16 / 3 + 8 * ((2 : ℝ) ^ m)⁻¹ + ((m : ℝ) / (2 : ℝ) ^ m) * ((2 : ℝ) ^ m)⁻¹ -
        10 / 3 * (((2 : ℝ) ^ m)⁻¹) ^ 2) / (4 + (m : ℝ) / (2 : ℝ) ^ m)) atTop (𝓝 (4 / 3)) := by
    have h := hnum.div hden (by norm_num : (4 : ℝ) ≠ 0)
    rw [show (16 / 3 : ℝ) / 4 = 4 / 3 by norm_num] at h
    exact h.congr fun _ => rfl
  refine hquot.congr fun m => ?_
  unfold speedupFactor
  rw [scheduleSum1_expSchedule_pow, scheduleSum2_sq_expSchedule_pow]
  have hd : ((2 : ℝ) ^ m) ≠ 0 := by positivity
  have hden_ne : 4 * (2 : ℝ) ^ m + (m : ℝ) ≠ 0 := by positivity
  have hden2_ne : 4 + (m : ℝ) / (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hd, hden_ne, hden2_ne]

/-! ### Appendix B: Generalized exponential schedule base `ν → 2` (`secapp:nubase`) -/

/-- Generalized exponential Grover-depth schedule `D_{EXP, ν} = {0} ∪ {Round(ν^{j-1})}_{j=1}^{q-1}`
(`main.tex:473, 878`, `eq:expschednu`). -/
noncomputable def expScheduleNu (q : ℕ) (ν : ℝ) : List ℕ :=
  List.ofFn fun j : Fin q => if j.1 = 0 then 0 else (round (ν ^ (j.1 - 1))).toNat

/-- Optimality condition for the generalized exponential schedule base `ν` and depth count `q ≥ 3`
supporting `ν^{q-2} = d` (`main.tex:477, 881`): `ν` is the closest positive real to `2` among all
`d^{1/(q'-2)}` with `q' ≥ 3`. -/
def IsOptimalExpBase (d q : ℕ) (ν : ℝ) : Prop :=
  3 ≤ q ∧ 0 < ν ∧ ν ^ (q - 2) = (d : ℝ) ∧
    ∀ q' : ℕ, 3 ≤ q' → |ν - 2| ≤ |(d : ℝ) ^ ((1 : ℝ) / ((q' - 2 : ℕ) : ℝ)) - 2|

/-- Lower bounding sequence `ν_lower(q) = 2^{(q - 3) / (q - 2)}` (`main.tex:902`). -/
noncomputable def nuLower (q : ℕ) : ℝ :=
  (2 : ℝ) ^ (((q : ℝ) - 3) / ((q : ℝ) - 2))

/-- Upper bounding sequence `ν_upper(q) = 2^{(q - 1) / (q - 2)}` (`main.tex:903`). -/
noncomputable def nuUpper (q : ℕ) : ℝ :=
  (2 : ℝ) ^ (((q : ℝ) - 1) / ((q : ℝ) - 2))

/-- Defining power identity `ν_lower(q)^{q - 2} = 2^{q - 3}` (`main.tex:895`). -/
theorem nuLower_pow {q : ℕ} (hq : 3 ≤ q) :
    nuLower q ^ (q - 2) = (2 : ℝ) ^ (q - 3) := by
  unfold nuLower
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  have hq2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := Nat.cast_sub (by omega)
  have hq3 : ((q - 3 : ℕ) : ℝ) = (q : ℝ) - 3 := Nat.cast_sub hq
  have hne : (q : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [hq2, div_mul_cancel₀ _ hne, ← hq3, Real.rpow_natCast]

/-- Defining power identity `ν_upper(q)^{q - 2} = 2^{q - 1}` (`main.tex:896`). -/
theorem nuUpper_pow {q : ℕ} (hq : 3 ≤ q) :
    nuUpper q ^ (q - 2) = (2 : ℝ) ^ (q - 1) := by
  unfold nuUpper
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  have hq2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := Nat.cast_sub (by omega)
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ q)
  have hne : (q : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [hq2, div_mul_cancel₀ _ hne, ← hq1, Real.rpow_natCast]

private theorem rpow_inv_strictAnti {d : ℕ} (hd : 2 ≤ d) :
    StrictAnti (fun m : ℕ => (d : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) := by
  intro m₁ m₂ hm
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  apply Real.rpow_lt_rpow_of_exponent_lt hd1
  have hpos1 : (0 : ℝ) < ((m₁ + 1 : ℕ) : ℝ) := by positivity
  have hlt : ((m₁ + 1 : ℕ) : ℝ) < ((m₂ + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m₁ + 1 < m₂ + 1)
  exact one_div_lt_one_div_of_lt hpos1 hlt

/-- Existence of an optimal base `(q, ν)` for every target maximum depth `d ≥ 2`
(`main.tex:477, 881`). -/
theorem exists_optimalExpBase {d : ℕ} (hd : 2 ≤ d) :
    ∃ q ν, IsOptimalExpBase d q ν := by
  set k : ℕ := Nat.log 2 d
  have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by simpa using hd)
  have hpow_le : 2 ^ k ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : d < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set ν₁ : ℝ := (d : ℝ) ^ ((1 : ℝ) / (k : ℝ))
  set ν₂ : ℝ := (d : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))
  have hν₁_ge : 2 ≤ ν₁ := by
    have hpowR : (2 : ℝ) ^ k ≤ (d : ℝ) := by exact_mod_cast hpow_le
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    calc (2 : ℝ) = ((2 : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
            mul_one_div_cancel hk_pos.ne', Real.rpow_one]
      _ ≤ (d : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hpowR (by positivity)
  have hν₂_lt : ν₂ < 2 := by
    have hpowR : (d : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hlt_pow
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    calc (d : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))
        < ((2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
          Real.rpow_lt_rpow hd_pos.le hpowR (by positivity)
      _ = 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
            mul_one_div_cancel hk1_pos.ne', Real.rpow_one]
  have hanti := rpow_inv_strictAnti hd
  have hmin : ∀ q' : ℕ, 3 ≤ q' →
      min |ν₁ - 2| |ν₂ - 2| ≤ |(d : ℝ) ^ ((1 : ℝ) / ((q' - 2 : ℕ) : ℝ)) - 2| := by
    intro q' hq'
    set m := q' - 2
    have hm1 : 1 ≤ m := by omega
    rcases le_or_gt m k with hle | hgt
    · have hge : ν₁ ≤ (d : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq]
        · have h := hanti (show m - 1 < k - 1 by omega)
          dsimp only at h
          rw [show m - 1 + 1 = m by omega, show k - 1 + 1 = k by omega] at h
          exact h.le
      have habs1 : |ν₁ - 2| = ν₁ - 2 := abs_of_nonneg (by linarith)
      have habs2 : |(d : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 2| = (d : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 2 :=
        abs_of_nonneg (by linarith)
      exact (min_le_left _ _).trans (by rw [habs1, habs2]; linarith)
    · have hle2 : (d : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ ν₂ := by
        rcases eq_or_lt_of_le (show k + 1 ≤ m by omega) with heq | hlt
        · rw [← heq]
        · have h := hanti (show k < m - 1 by omega)
          dsimp only at h
          rw [show m - 1 + 1 = m by omega] at h
          exact h.le
      have habs1 : |ν₂ - 2| = 2 - ν₂ := by rw [abs_of_neg (by linarith)]; ring
      have habs2 : |(d : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 2| = 2 - (d : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
        rw [abs_of_neg (by linarith)]; ring
      exact (min_le_right _ _).trans (by rw [habs1, habs2]; linarith)
  rcases le_total |ν₁ - 2| |ν₂ - 2| with h12 | h21
  · refine ⟨k + 2, ν₁, by omega, by positivity, ?_, fun q' hq' => ?_⟩
    · rw [show k + 2 - 2 = k by omega, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le,
        one_div_mul_cancel (by positivity), Real.rpow_one]
    · exact (min_eq_left h12 ▸ hmin q' hq')
  · refine ⟨k + 3, ν₂, by omega, by positivity, ?_, fun q' hq' => ?_⟩
    · rw [show k + 3 - 2 = k + 1 by omega, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le,
        one_div_mul_cancel (by positivity), Real.rpow_one]
    · exact (min_eq_right h21 ▸ hmin q' hq')

/-- **Appendix B strict sandwich theorem** (`main.tex:889-904`): for every target maximum depth
`d ≥ 2` and optimal `(q, ν)` supporting `ν^{q - 2} = d`,
`ν_lower(q) < ν < ν_upper(q)` and `Nat.log 2 d + 2 ≤ q`. -/
theorem optimalExpBase_bounds {d q : ℕ} {ν : ℝ} (hd : 2 ≤ d) (hopt : IsOptimalExpBase d q ν) :
    nuLower q < ν ∧ ν < nuUpper q ∧ Nat.log 2 d + 2 ≤ q := by
  rcases hopt with ⟨hq3, hν0, hνpow, hmin⟩
  set k : ℕ := Nat.log 2 d
  have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by simpa using hd)
  have hpow_le : 2 ^ k ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : d < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set m := q - 2
  have hm1 : 1 ≤ m := by omega
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hν_eq : ν = (d : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
    rw [← hνpow, ← Real.rpow_natCast, ← Real.rpow_mul hν0.le,
      mul_one_div_cancel hm_ne, Real.rpow_one]
  have hanti := rpow_inv_strictAnti hd
  have hν_k_ge : 2 ≤ (d : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    have hpowR : (2 : ℝ) ^ k ≤ (d : ℝ) := by exact_mod_cast hpow_le
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    calc (2 : ℝ) = ((2 : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
            mul_one_div_cancel hk_pos.ne', Real.rpow_one]
      _ ≤ (d : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hpowR (by positivity)
  have hν_k1_lt : (d : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) < 2 := by
    have hpowR : (d : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hlt_pow
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    calc (d : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))
        < ((2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
          Real.rpow_lt_rpow hd_pos.le hpowR (by positivity)
      _ = 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
            mul_one_div_cancel hk1_pos.ne', Real.rpow_one]
  have hm_ge : k ≤ m := by
    by_contra hlt
    push Not at hlt
    have hstrict := hanti (show m - 1 < k - 1 by omega)
    dsimp only at hstrict
    rw [show m - 1 + 1 = m by omega, show k - 1 + 1 = k by omega] at hstrict
    have hopt_k := hmin (k + 2) (by omega)
    rw [show k + 2 - 2 = k by omega, hν_eq] at hopt_k
    have habs1 : |(d : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 2| = (d : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 2 :=
      abs_of_pos (by linarith)
    have habs2 : |(d : ℝ) ^ ((1 : ℝ) / (k : ℝ)) - 2| = (d : ℝ) ^ ((1 : ℝ) / (k : ℝ)) - 2 :=
      abs_of_nonneg (by linarith)
    linarith
  have hm_le : m ≤ k + 1 := by
    by_contra hgt
    push Not at hgt
    have hstrict := hanti (show k < m - 1 by omega)
    dsimp only at hstrict
    rw [show m - 1 + 1 = m by omega] at hstrict
    have hopt_k1 := hmin (k + 3) (by omega)
    rw [show k + 3 - 2 = k + 1 by omega, hν_eq] at hopt_k1
    have habs1 : |(d : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 2| = 2 - (d : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
      rw [abs_of_neg (by linarith)]; ring
    have habs2 : |(d : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) - 2| =
        2 - (d : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      rw [abs_of_neg (by linarith)]; ring
    linarith
  have hpow_lo : (2 : ℝ) ^ (q - 3) < (d : ℝ) := by
    have hnat : 2 ^ (q - 3) < d := by
      rcases eq_or_lt_of_le hm_ge with hmk | hmk
      · have hq3_eq : q - 3 = k - 1 := by omega
        rw [hq3_eq]
        have hlt2 : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
        exact lt_of_lt_of_le hlt2 hpow_le
      · have hmk1 : m = k + 1 := by omega
        have hq3_eq : q - 3 = k := by omega
        rw [hq3_eq]
        rcases eq_or_lt_of_le hpow_le with heq | hlt2
        · -- If `d = 2^k`, then `m = k` achieves `|ν - 2| = 0`, contradicting `m = k + 1`.
          exfalso
          have hopt_k := hmin (k + 2) (by omega)
          rw [show k + 2 - 2 = k by omega, hν_eq, hmk1] at hopt_k
          have h0 : ((2 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) = 2 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
              mul_one_div_cancel (by positivity), Real.rpow_one]
          rw [← heq, h0, sub_self, abs_zero] at hopt_k
          have hne : (d : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) - 2 ≠ 0 := by linarith
          have hpos : 0 < |(d : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) - 2| := abs_pos.mpr hne
          rw [heq] at hopt_k
          linarith
        · exact hlt2
    exact_mod_cast hnat
  have hpow_hi : (d : ℝ) < (2 : ℝ) ^ (q - 1) := by
    have hnat : d < 2 ^ (q - 1) := by
      have h1 : k + 1 ≤ q - 1 := by omega
      exact lt_of_lt_of_le hlt_pow (Nat.pow_le_pow_right (by norm_num) h1)
    exact_mod_cast hnat
  have hlo : nuLower q < ν := by
    have h1 : nuLower q ^ (q - 2) < ν ^ (q - 2) := by
      rw [nuLower_pow hq3, hνpow]; exact hpow_lo
    by_contra hge
    push Not at hge
    have h2 : ν ^ (q - 2) ≤ nuLower q ^ (q - 2) := pow_le_pow_left₀ hν0.le hge (q - 2)
    linarith
  have hhi : ν < nuUpper q := by
    have h1 : ν ^ (q - 2) < nuUpper q ^ (q - 2) := by
      rw [nuUpper_pow hq3, hνpow]; exact hpow_hi
    by_contra hge
    push Not at hge
    have hnu : 0 ≤ nuUpper q := by unfold nuUpper; positivity
    have h2 : nuUpper q ^ (q - 2) ≤ ν ^ (q - 2) := pow_le_pow_left₀ hnu hge (q - 2)
    linarith
  exact ⟨hlo, hhi, by omega⟩

/-- `ν_lower(q) = 2^{(q-3)/(q-2)} → 2` as `q → ∞` (`main.tex:906`). -/
theorem tendsto_nuLower : Tendsto nuLower atTop (𝓝 2) := by
  have hexp : Tendsto (fun q : ℕ => ((q : ℝ) - 3) / ((q : ℝ) - 2)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun q : ℕ => 1 - 1 / ((q : ℝ) - 2)) atTop (𝓝 1) := by
      have hden : Tendsto (fun q : ℕ => (q : ℝ) - 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with q hq
    have hne : (q : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    field_simp [hne]; ring
  have hcont : ContinuousAt (fun x : ℝ => (2 : ℝ) ^ x) 1 :=
    Real.continuousAt_const_rpow two_ne_zero
  have h := hcont.tendsto.comp hexp
  rw [Real.rpow_one] at h
  exact h.congr fun _ => rfl

/-- `ν_upper(q) = 2^{(q-1)/(q-2)} → 2` as `q → ∞` (`main.tex:906`). -/
theorem tendsto_nuUpper : Tendsto nuUpper atTop (𝓝 2) := by
  have hexp : Tendsto (fun q : ℕ => ((q : ℝ) - 1) / ((q : ℝ) - 2)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun q : ℕ => 1 + 1 / ((q : ℝ) - 2)) atTop (𝓝 1) := by
      have hden : Tendsto (fun q : ℕ => (q : ℝ) - 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with q hq
    have hne : (q : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    field_simp [hne]; ring
  have hcont : ContinuousAt (fun x : ℝ => (2 : ℝ) ^ x) 1 :=
    Real.continuousAt_const_rpow two_ne_zero
  have h := hcont.tendsto.comp hexp
  rw [Real.rpow_one] at h
  exact h.congr fun _ => rfl

/-- **Appendix B main convergence theorem** (`main.tex:478, 883, 906`): for any family of optimal
bases `(q(d), ν(d))` supporting `ν(d)^{q(d) - 2} = d`, `ν(d) → 2` as the maximum Grover depth
`d → ∞`. -/
theorem tendsto_optimalExpBase {q : ℕ → ℕ} {ν : ℕ → ℝ}
    (hopt : ∀ d : ℕ, 2 ≤ d → IsOptimalExpBase d (q d) (ν d)) :
    Tendsto ν atTop (𝓝 2) := by
  have hq_top : Tendsto q atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨max 2 (2 ^ B), fun d hd => ?_⟩
    have hd2 : 2 ≤ d := le_trans (le_max_left _ _) hd
    have hpow : 2 ^ B ≤ d := le_trans (le_max_right _ _) hd
    have hlog : B ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by norm_num) hpow
    have hq_ge := (optimalExpBase_bounds hd2 (hopt d hd2)).2.2
    omega
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_nuLower.comp hq_top)
    (tendsto_nuUpper.comp hq_top) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with d hd
    exact (optimalExpBase_bounds hd (hopt d hd)).1.le
  · filter_upwards [Filter.eventually_ge_atTop 2] with d hd
    exact (optimalExpBase_bounds hd (hopt d hd)).2.1.le

/-- Concrete verification of the paper's `d = 50` generalized exponential schedule
`D_{EXP, ν} = [0, 1, 2, 4, 7, 14, 26, 50]` (`main.tex:690`) with `q = 8` and `ν = 50^{1/6}`. -/
theorem expScheduleNu_fifty :
    IsOptimalExpBase 50 8 ((50 : ℝ) ^ ((1 : ℝ) / 6)) ∧
      expScheduleNu 8 ((50 : ℝ) ^ ((1 : ℝ) / 6)) = [0, 1, 2, 4, 7, 14, 26, 50] := by
  set ν : ℝ := (50 : ℝ) ^ ((1 : ℝ) / 6)
  have hν_pos : 0 < ν := by positivity
  have hν6 : ν ^ 6 = 50 := by
    dsimp only [ν]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 50)]
    norm_num
  have hpow_le_iff : ∀ (r : ℝ) (k : ℕ), 0 ≤ r → (r ≤ ν ^ k ↔ r ^ 6 ≤ (50 : ℝ) ^ k) := by
    intro r k hr
    have hνk : (ν ^ k) ^ 6 = (50 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 6, pow_mul, hν6]
    constructor
    · intro h
      calc r ^ 6 ≤ (ν ^ k) ^ 6 := pow_le_pow_left₀ hr h 6
        _ = (50 : ℝ) ^ k := hνk
    · intro h
      by_contra hgt
      push Not at hgt
      have : (ν ^ k) ^ 6 < r ^ 6 := pow_lt_pow_left₀ hgt (pow_nonneg hν_pos.le k) (by norm_num)
      linarith
  have hpow_lt_iff : ∀ (r : ℝ) (k : ℕ), 0 ≤ r → (ν ^ k < r ↔ (50 : ℝ) ^ k < r ^ 6) := by
    intro r k hr
    have hνk : (ν ^ k) ^ 6 = (50 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 6, pow_mul, hν6]
    constructor
    · intro h
      calc (50 : ℝ) ^ k = (ν ^ k) ^ 6 := hνk.symm
        _ < r ^ 6 := pow_lt_pow_left₀ h (pow_nonneg hν_pos.le k) (by norm_num)
    · intro h
      by_contra hle
      push Not at hle
      have : r ^ 6 ≤ (ν ^ k) ^ 6 := pow_le_pow_left₀ hr hle 6
      linarith
  have hround_nat : ∀ (k n : ℕ), ((n : ℝ) - 1 / 2) ^ 6 ≤ (50 : ℝ) ^ k →
      (50 : ℝ) ^ k < ((n : ℝ) + 1 / 2) ^ 6 → 1 ≤ n → (round (ν ^ k)).toNat = n := by
    intro k n hlo hhi hn1
    have hnn : 0 ≤ (n : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    have h1 : (n : ℝ) - 1 / 2 ≤ ν ^ k := (hpow_le_iff ((n : ℝ) - 1 / 2) k hnn).mpr hlo
    have h2 : ν ^ k < (n : ℝ) + 1 / 2 :=
      (hpow_lt_iff ((n : ℝ) + 1 / 2) k (by positivity)).mpr hhi
    have hfl : ⌊ν ^ k + 1 / 2⌋ = (n : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [round_eq, hfl]
    simp
  refine ⟨?_, ?_⟩
  · -- Optimality of `q = 8, ν = 50^{1/6}`: `|50^{1/6} - 2| < |50^{1/5} - 2|`.
    have hν_lt2 : ν < 2 := by
      simpa only [pow_one] using (hpow_lt_iff 2 1 (by norm_num)).mpr (by norm_num)
    have hν_gt : (19 : ℝ) / 10 < ν := by
      have h1 : ((19 : ℝ) / 10) ^ 6 < 50 := by norm_num
      have h2 : (19 : ℝ) / 10 ≤ ν := by
        simpa only [pow_one] using
          (hpow_le_iff ((19 : ℝ) / 10) 1 (by norm_num)).mpr (by simpa using h1.le)
      have hne : (19 : ℝ) / 10 ≠ ν := by
        intro heq
        have : ((19 : ℝ) / 10) ^ 6 = ν ^ 6 := congrArg (· ^ 6) heq
        rw [hν6] at this; norm_num at this
      exact lt_of_le_of_ne h2 hne
    have h5_gt : (21 : ℝ) / 10 < (50 : ℝ) ^ ((1 : ℝ) / 5) := by
      have hpow5 : ((50 : ℝ) ^ ((1 : ℝ) / 5)) ^ 5 = 50 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 50)]
        norm_num
      by_contra hle
      push Not at hle
      have : ((50 : ℝ) ^ ((1 : ℝ) / 5)) ^ 5 ≤ ((21 : ℝ) / 10) ^ 5 :=
        pow_le_pow_left₀ (by positivity) hle 5
      rw [hpow5] at this
      norm_num at this
    have hanti := rpow_inv_strictAnti (d := 50) (by norm_num)
    refine ⟨by norm_num, hν_pos, by simpa using hν6, fun q' hq' => ?_⟩
    set m := q' - 2
    have hm1 : 1 ≤ m := by omega
    have habs_ν : |ν - 2| = 2 - ν := by rw [abs_of_neg (by linarith)]; ring
    rcases le_or_gt m 5 with hle5 | hgt5
    · have hge : (50 : ℝ) ^ ((1 : ℝ) / 5) ≤ (50 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
        rcases eq_or_lt_of_le hle5 with heq | hlt5
        · rw [heq]; norm_num
        · have h := hanti (show m - 1 < 4 by omega)
          dsimp only at h
          rw [show m - 1 + 1 = m by omega] at h
          exact h.le
      have habs_m : |(50 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 2| =
          (50 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 2 := abs_of_pos (by linarith)
      linarith
    · have hle6 : (50 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ ν := by
        rcases eq_or_lt_of_le (show 6 ≤ m by omega) with heq | hlt6
        · rw [← heq]; dsimp only [ν]; norm_num
        · have h := hanti (show 5 < m - 1 by omega)
          dsimp only at h
          rw [show m - 1 + 1 = m by omega] at h
          exact h.le
      have habs_m : |(50 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 2| =
          2 - (50 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
        rw [abs_of_neg (by linarith)]; ring
      linarith
  · -- Exact list equality `[0, 1, 2, 4, 7, 14, 26, 50]`.
    have h1 : (round ν).toNat = 2 := by
      simpa only [pow_one] using hround_nat 1 2 (by norm_num) (by norm_num) (by omega)
    have h2 : (round (ν ^ 2)).toNat = 4 := hround_nat 2 4 (by norm_num) (by norm_num) (by omega)
    have h3 : (round (ν ^ 3)).toNat = 7 := hround_nat 3 7 (by norm_num) (by norm_num) (by omega)
    have h4 : (round (ν ^ 4)).toNat = 14 := hround_nat 4 14 (by norm_num) (by norm_num) (by omega)
    have h5 : (round (ν ^ 5)).toNat = 26 := hround_nat 5 26 (by norm_num) (by norm_num) (by omega)
    have h6 : (round (ν ^ 6)).toNat = 50 := by rw [hν6]; simp
    unfold expScheduleNu
    simp [List.ofFn_succ, h1, h2, h3, h4, h5, h6]

end Papers.arxiv_2209_03321
