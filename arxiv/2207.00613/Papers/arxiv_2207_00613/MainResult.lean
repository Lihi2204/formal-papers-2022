module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Anshelevich, Austin Pritchett,
   "Product of exponentials concentrates around the exponential of the sum", arXiv:2207.00613v2,
   https://arxiv.org/abs/2207.00613. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2207_00613.MatrixEstimates
public import Papers.arxiv_2207_00613.WordsAndPaths
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Continuity of Exponential Word Products and Main Concentration Theorems

Formalization of `Thm:Continuity` (Section 3) and Section 4 (`The main result`: `Thm:Main`,
Borel-Cantelli lemma, almost-sure convergence in the infinite product space, and the
large-deviation rate function `H(ε)`) of Michael Anshelevich and Austin Pritchett,
*Product of exponentials concentrates around the exponential of the sum* (`arXiv:2207.00613v2`,
`Revision3-arXiv.tex`, lines 110–117 and 450–565).

## Main declarations

* `Papers.«arxiv-2207.00613».instMetricSpaceBalancedWord2`: metric space structure on
  `BalancedWord2 n` induced by the lattice-path area metric `rho1`.
* `Papers.«arxiv-2207.00613».norm_wordExpProd_sub_le_rho1`,
  `Papers.«arxiv-2207.00613».lipschitzWith_wordExpProd`,
  `Papers.«arxiv-2207.00613».matrix_operator_lipschitzWith_wordExpProd`,
  `Papers.«arxiv-2207.00613».matrix_frobenius_lipschitzWith_wordExpProd`,
  `Papers.«arxiv-2207.00613».exists_seminorm_matrix_wordExpProd_sub_le_rho1`: uniform Lipschitz
  continuity of `wordExpProd A B` with respect to `rho1` (`Thm:Continuity`).
* `Papers.«arxiv-2207.00613».norm_wordExpProd_sub_exp_add_le`,
  `Papers.«arxiv-2207.00613».eventually_norm_wordExpProd_sub_exp_add_le`,
  `Papers.«arxiv-2207.00613».tendsto_proportion_wordExpProd_lt_sqrt_log_div`,
  `Papers.«arxiv-2207.00613».tendsto_uniformWordMeasure2_wordExpProd_lt_sqrt_log_div`,
  `Papers.«arxiv-2207.00613».tendsto_proportion_matrix_operator_wordExpProd_lt_sqrt_log_div`,
  `Papers.«arxiv-2207.00613».tendsto_proportion_matrix_frobenius_wordExpProd_lt_sqrt_log_div`,
  `Papers.«arxiv-2207.00613».tendsto_proportion_seminorm_matrix_wordExpProd_lt_sqrt_log_div`,
  and `tendsto_uniformWordMeasure2_seminorm_matrix_wordExpProd_lt_sqrt_log_div`: concentration
  of `wordExpProd A B w` within `(log n / n) ^ (1 / 2)` of `exp (A + B)` (`Thm:Main`).
* `Papers.«arxiv-2207.00613».borel_cantelli_eventually_notMem`,
  `Papers.«arxiv-2207.00613».borel_cantelli_finite`: first Borel-Cantelli lemma.
* `Papers.«arxiv-2207.00613».ae_eventually_norm_wordExpProd_sub_exp_add_le`,
  `Papers.«arxiv-2207.00613».ae_tendsto_wordExpProd`,
  `Papers.«arxiv-2207.00613».ae_tendsto_matrix_wordExpProd`,
  `Papers.«arxiv-2207.00613».ae_tendsto_seminorm_matrix_wordExpProd`: almost-sure convergence
  in `WordSeq2` under `productWordMeasure2`.
* `Papers.«arxiv-2207.00613».largeDevRate`,
  `Papers.«arxiv-2207.00613».largeDevRate_nonneg`,
  `Papers.«arxiv-2207.00613».largeDevRate_pos`,
  `Papers.«arxiv-2207.00613».summable_exp_neg_largeDevRate_mul`: large-deviation entropy rate
  `H(ε)` and exponential series convergence.

## Source correspondence

* `Revision3-arXiv.tex:450-471` (`\label{Thm:Continuity}`, `\label{Eq:Distance-matrices}`) ->
  `instMetricSpaceBalancedWord2`, `norm_wordExpProd_sub_le_rho1`, `lipschitzWith_wordExpProd`,
  `matrix_operator_lipschitzWith_wordExpProd`, `matrix_frobenius_lipschitzWith_wordExpProd`,
  `exists_seminorm_matrix_wordExpProd_sub_le_rho1`
* `Revision3-arXiv.tex:110-117, 485-526` (`\label{Thm:Main}`, `\label{Eq:Distance-Exp}`) ->
  `norm_wordExpProd_sub_exp_add_le`, `eventually_norm_wordExpProd_sub_exp_add_le`,
  `tendsto_proportion_wordExpProd_lt_sqrt_log_div`,
  `tendsto_uniformWordMeasure2_wordExpProd_lt_sqrt_log_div`,
  `tendsto_proportion_matrix_operator_wordExpProd_lt_sqrt_log_div`,
  `tendsto_proportion_matrix_frobenius_wordExpProd_lt_sqrt_log_div`,
  `tendsto_proportion_seminorm_matrix_wordExpProd_lt_sqrt_log_div`,
  `tendsto_uniformWordMeasure2_seminorm_matrix_wordExpProd_lt_sqrt_log_div`,
  `nonvacuity_matrix_fin_two_noncommuting`
* `Revision3-arXiv.tex:531-533` (Borel-Cantelli lemma) ->
  `borel_cantelli_eventually_notMem`, `borel_cantelli_finite`
* `Revision3-arXiv.tex:536-551` (Corollary: a.s. convergence on `\mathcal{W}`) ->
  `ae_eventually_norm_wordExpProd_sub_exp_add_le`, `ae_tendsto_wordExpProd`,
  `ae_tendsto_matrix_wordExpProd`, `ae_tendsto_seminorm_matrix_wordExpProd`
* `Revision3-arXiv.tex:554-564` (Remark: large-deviation rate `H(ε)`) ->
  `largeDevRate`, `largeDevRate_nonneg`, `largeDevRate_pos`,
  `summable_exp_neg_largeDevRate_mul`

## Formalization notes

See `README.md#formalization-notes`. Note that in `Revision3-arXiv.tex:563`, the
non-negativity remark `H(ε) ≥ 0` alone is noted in conjunction with `0 < ε < 1`, under which
strict convexity of `x ↦ x * log x` yields `H(ε) > 0` and hence summability of `exp (-H(ε) * n)`.
-/

public section

namespace Papers.arxiv_2207_00613

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Topology

/-! ### Metric structure on `BalancedWord2` and uniform Lipschitz continuity (`Thm:Continuity`) -/

section Continuity

/-- Metric space structure on `BalancedWord2 n` induced by the lattice-path area distance `rho1`. -/
noncomputable instance instMetricSpaceBalancedWord2 (n : ℕ) : MetricSpace (BalancedWord2 n) where
  dist := rho1
  dist_self := rho1_self
  dist_comm := rho1_comm
  dist_triangle := rho1_triangle
  eq_of_dist_eq_zero {w v} h := by
    rcases eq_or_ne n 0 with rfl | hn
    · ext i; exact i.elim0
    · exact (rho1_eq_zero_iff (Nat.pos_of_ne_zero hn)).mp h

@[simp]
theorem dist_balancedWord2 {n : ℕ} (w v : BalancedWord2 n) : dist w v = rho1 w v := by rfl

/-- **Equation (`\label{Eq:Distance-matrices}`, `Revision3-arXiv.tex:463-469`)**:
in any complete real normed algebra, `‖wordExpProd A B w - wordExpProd A B v‖` is bounded by
`2 * ‖A * B - B * A‖ * exp (‖A‖ + ‖B‖) * rho1 w v` for all `n : ℕ` and `w, v : BalancedWord2 n`.
-/
theorem norm_wordExpProd_sub_le_rho1 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A B : 𝔸) {n : ℕ} (w v : BalancedWord2 n) :
    ‖wordExpProd A B w - wordExpProd A B v‖ ≤
      2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖) * rho1 w v := by
  have hswap := norm_wordExpProd_sub_le_swapDist2 A B (exists_swapSteps2 w v)
  rw [rho1_eq_inv_sq_mul_swapDist2]
  refine hswap.trans_eq ?_
  ring

/-- **Theorem (`\label{Thm:Continuity}`, `Revision3-arXiv.tex:450-457`)**:
for fixed elements `A, B` in a complete real normed algebra, `wordExpProd A B` is Lipschitz
continuous from `(BalancedWord2 n, rho1)` with Lipschitz constant
`2 * ‖A * B - B * A‖ * exp (‖A‖ + ‖B‖)` independent of `n`. -/
theorem lipschitzWith_wordExpProd {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A B : 𝔸) (n : ℕ) :
    LipschitzWith ⟨2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖), by positivity⟩
      (wordExpProd A B : BalancedWord2 n → 𝔸) :=
  LipschitzWith.of_dist_le_mul fun w v ↦ by
    rw [dist_eq_norm, dist_balancedWord2]
    exact norm_wordExpProd_sub_le_rho1 A B w v

open scoped Matrix.Norms.Operator in
/-- Specialization of `Thm:Continuity` to complex square matrices equipped with the operator norm
(`Matrix.Norms.Operator`). -/
theorem matrix_operator_lipschitzWith_wordExpProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (n : ℕ) :
    LipschitzWith ⟨2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖), by positivity⟩
      (wordExpProd A B : BalancedWord2 n → Matrix ι ι ℂ) :=
  lipschitzWith_wordExpProd A B n

open scoped Matrix.Norms.Frobenius in
/-- Specialization of `Thm:Continuity` to complex square matrices equipped with the Frobenius
norm (`Matrix.Norms.Frobenius`). -/
theorem matrix_frobenius_lipschitzWith_wordExpProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (n : ℕ) :
    LipschitzWith ⟨2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖), by positivity⟩
      (wordExpProd A B : BalancedWord2 n → Matrix ι ι ℂ) :=
  lipschitzWith_wordExpProd A B n

private lemma seminorm_matrix_le_sum_mul_linftyOpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Seminorm ℂ (Matrix ι ι ℂ)) (M : Matrix ι ι ℂ) :
    open scoped Matrix.Norms.Operator in
    ν M ≤ (∑ i : ι, ∑ j : ι, ν (Matrix.single i j 1)) * ‖M‖ := by
  open scoped Matrix.Norms.Operator in
  calc
    ν M = ν (∑ i : ι, ∑ j : ι, M i j • Matrix.single i j (1 : ℂ)) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single M]
      simp [Matrix.smul_single]
    _ ≤ ∑ i : ι, ν (∑ j : ι, M i j • Matrix.single i j (1 : ℂ)) :=
      Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _
    _ ≤ ∑ i : ι, ∑ j : ι, ν (M i j • Matrix.single i j (1 : ℂ)) :=
      Finset.sum_le_sum fun i _ ↦
        Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _
    _ = ∑ i : ι, ∑ j : ι, ‖M i j‖ * ν (Matrix.single i j (1 : ℂ)) := by
      simp only [map_smul_eq_mul]
    _ ≤ ∑ i : ι, ∑ j : ι, ‖M‖ * ν (Matrix.single i j (1 : ℂ)) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (Matrix.norm_apply_le_linfty_opNorm M i j) (apply_nonneg ν _)
    _ = (∑ i : ι, ∑ j : ι, ν (Matrix.single i j (1 : ℂ))) * ‖M‖ := by
      simp only [← Finset.mul_sum]
      rw [mul_comm]

/-- Uniform `rho1`-Lipschitz continuity of `wordExpProd A B` on complex square matrices with
respect to any seminorm `ν : Seminorm ℂ (Matrix ι ι ℂ)`, with constant independent of `n`. -/
theorem exists_seminorm_matrix_wordExpProd_sub_le_rho1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Seminorm ℂ (Matrix ι ι ℂ)) (A B : Matrix ι ι ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} (w v : BalancedWord2 n),
      ν (wordExpProd A B w - wordExpProd A B v) ≤ K * rho1 w v := by
  open scoped Matrix.Norms.Operator in
  let C : ℝ := ∑ i : ι, ∑ j : ι, ν (Matrix.single i j (1 : ℂ))
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg ν _
  refine ⟨C * (2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)), by positivity, fun {n} w v ↦ ?_⟩
  calc
    ν (wordExpProd A B w - wordExpProd A B v) ≤
        C * ‖wordExpProd A B w - wordExpProd A B v‖ :=
      seminorm_matrix_le_sum_mul_linftyOpNorm ν _
    _ ≤ C * (2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖) * rho1 w v) :=
      mul_le_mul_of_nonneg_left (norm_wordExpProd_sub_le_rho1 A B w v) hC
    _ = C * (2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)) * rho1 w v := by ring

end Continuity

/-! ### Main concentration theorem (`Thm:Main`, `Eq:Distance-Exp`) -/

section MainTheorem

private noncomputable def sqrtLogScale (c : ℝ) (n : ℕ) : ℝ :=
  if n ≤ 1 then 1 else Real.sqrt (c * Real.log n)

private lemma sqrtLogScale_pos {c : ℝ} (hc : 0 < c) (n : ℕ) : 0 < sqrtLogScale c n := by
  unfold sqrtLogScale
  split_ifs with hn
  · exact zero_lt_one
  · have hn2 : 2 ≤ n := by omega
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    exact Real.sqrt_pos.mpr (mul_pos hc hlog)

private lemma sqrtLogScale_eq_of_two_le (c : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    sqrtLogScale c n = Real.sqrt (c * Real.log n) := by
  unfold sqrtLogScale
  split_ifs <;> [omega; rfl]

private lemma tendsto_sqrtLogScale_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (sqrtLogScale c) Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ c * Real.log n) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsqrt :
      Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (c * Real.log n)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hlog ((max b 0) ^ 2)
    refine ⟨N, fun n hn ↦ ?_⟩
    exact le_trans (le_max_left b 0) (Real.le_sqrt_of_sq_le (hN n hn))
  refine hsqrt.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact (sqrtLogScale_eq_of_two_le c hn).symm

private lemma isLittleO_sqrtLogScale {c : ℝ} (_hc : 0 < c) :
    sqrtLogScale c =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 6) := by
  have hlog : (fun x : ℝ ↦ c * Real.log x) =o[Filter.atTop] fun x : ℝ ↦ x ^ ((1 : ℝ) / 3) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul_left c
  have hsqrt : (fun x : ℝ ↦ Real.sqrt (c * Real.log x)) =o[Filter.atTop]
      fun x : ℝ ↦ Real.sqrt (x ^ ((1 : ℝ) / 3)) :=
    hlog.sqrt (Filter.eventually_ge_atTop 0 |>.mono fun x hx ↦ Real.rpow_nonneg hx _)
  have hcomp := hsqrt.comp_tendsto tendsto_natCast_atTop_atTop
  refine hcomp.congr' ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    exact (sqrtLogScale_eq_of_two_le c hn).symm
  · filter_upwards [Filter.eventually_ge_atTop 1] with n _
    have hnpos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [Function.comp_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul hnpos]
    norm_num

private lemma eventually_inv_two_mul_lt_sqrt_log_div {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop,
      1 / (2 * (n : ℝ)) < Real.sqrt (c * Real.log n / n) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ c * Real.log n) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 2, hlog.eventually_gt_atTop 1] with n hn hgt
  have hnpos : (0 : ℝ) < n := by positivity
  rw [Real.lt_sqrt (by positivity), div_pow]
  have hsq : (2 * (n : ℝ)) ^ 2 = 4 * (n : ℝ) ^ 2 := by ring
  rw [hsq, one_pow, div_lt_div_iff₀ (by positivity) hnpos]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : (n : ℝ) < 4 * (n : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- Pointwise bound behind `\label{Eq:Distance-Exp}` (`Revision3-arXiv.tex:506-511`):
for `0 < n` and `w : BalancedWord2 n`,
`‖wordExpProd A B w - exp (A + B)‖ ≤ (rhoInfty w (stdWord2 n) + 1 / (2 * n)) *`
`(2 * ‖[A, B]‖ * exp (‖A‖ + ‖B‖))`. -/
theorem norm_wordExpProd_sub_exp_add_le {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) {n : ℕ} (hn : 0 < n)
    (w : BalancedWord2 n) :
    ‖wordExpProd A B w - NormedSpace.exp (A + B)‖ ≤
      (rhoInfty w (stdWord2 n) + 1 / (2 * (n : ℝ))) *
        (2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)) := by
  have h1 : ‖wordExpProd A B w - wordExpProd A B (stdWord2 n)‖ ≤
      2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖) * rhoInfty w (stdWord2 n) :=
    (norm_wordExpProd_sub_le_rho1 A B w (stdWord2 n)).trans
      (mul_le_mul_of_nonneg_left (rho1_le_rhoInfty w (stdWord2 n)) (by positivity))
  have h2 : ‖wordExpProd A B (stdWord2 n) - NormedSpace.exp (A + B)‖ ≤
      (1 / (n : ℝ)) * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖) := by
    rw [wordExpProd_stdWord2]
    exact norm_lieTrotter_sub_exp_add_le A B hn
  have htri : ‖wordExpProd A B w - NormedSpace.exp (A + B)‖ ≤
      ‖wordExpProd A B w - wordExpProd A B (stdWord2 n)‖ +
        ‖wordExpProd A B (stdWord2 n) - NormedSpace.exp (A + B)‖ := by
    simpa [sub_add_sub_cancel] using
      norm_add_le (wordExpProd A B w - wordExpProd A B (stdWord2 n))
        (wordExpProd A B (stdWord2 n) - NormedSpace.exp (A + B))
  refine htri.trans ((add_le_add h1 h2).trans_eq ?_)
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hne]

/-- **Equation (`\label{Eq:Distance-Exp}`, `Revision3-arXiv.tex:508-515`)**:
for any `c > 0`, for all sufficiently large `n`, every `w : BalancedWord2 n` with
`rhoInfty w (stdWord2 n) < Real.sqrt (c * Real.log n / n)` satisfies
`‖wordExpProd A B w - exp (A + B)‖ ≤ 4 * Real.sqrt (c * Real.log n / n) * ‖[A, B]‖ *
exp (‖A‖ + ‖B‖)`. -/
theorem eventually_norm_wordExpProd_sub_exp_add_le {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ w : BalancedWord2 n,
        rhoInfty w (stdWord2 n) < Real.sqrt (c * Real.log n / n) →
          ‖wordExpProd A B w - NormedSpace.exp (A + B)‖ ≤
            4 * Real.sqrt (c * Real.log n / n) * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖) := by
  filter_upwards [Filter.eventually_ge_atTop 2, eventually_inv_two_mul_lt_sqrt_log_div hc]
    with n hn hlt w hw
  have hpt := norm_wordExpProd_sub_exp_add_le A B (by omega : 0 < n) w
  have hpos : 0 ≤ 2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖) := by positivity
  calc
    ‖wordExpProd A B w - NormedSpace.exp (A + B)‖ ≤
        (rhoInfty w (stdWord2 n) + 1 / (2 * (n : ℝ))) *
          (2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)) := hpt
    _ ≤ (Real.sqrt (c * Real.log n / n) + 1 / (2 * (n : ℝ))) *
          (2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)) := by
        gcongr
    _ ≤ (2 * Real.sqrt (c * Real.log n / n)) *
          (2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)) := by
        gcongr; linarith
    _ = 4 * Real.sqrt (c * Real.log n / n) * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖) := by
        ring

private lemma eventually_norm_wordExpProd_sub_exp_add_lt_of_ne {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {A B : 𝔸} (hcomm : A * B ≠ B * A) {c : ℝ}
    (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ w : BalancedWord2 n,
        rhoInfty w (stdWord2 n) < Real.sqrt (c * Real.log n / n) →
          ‖wordExpProd A B w - NormedSpace.exp (A + B)‖ <
            4 * Real.sqrt (c * Real.log n / n) * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖) := by
  have hcomm_pos : 0 < ‖A * B - B * A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcomm)
  have hfac_pos : 0 < 2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖) := by positivity
  filter_upwards [Filter.eventually_ge_atTop 2, eventually_inv_two_mul_lt_sqrt_log_div hc]
    with n hn hlt w hw
  have hpt := norm_wordExpProd_sub_exp_add_le A B (by omega : 0 < n) w
  have hsum_lt : rhoInfty w (stdWord2 n) + 1 / (2 * (n : ℝ)) <
      2 * Real.sqrt (c * Real.log n / n) := by linarith
  calc
    ‖wordExpProd A B w - NormedSpace.exp (A + B)‖ ≤
        (rhoInfty w (stdWord2 n) + 1 / (2 * (n : ℝ))) *
          (2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)) := hpt
    _ < (2 * Real.sqrt (c * Real.log n / n)) *
          (2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)) :=
        mul_lt_mul_of_pos_right hsum_lt hfac_pos
    _ = 4 * Real.sqrt (c * Real.log n / n) * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖) := by
        ring

private lemma uniformWordMeasure2_real_eq {n : ℕ} (p : BalancedWord2 n → Prop)
    [DecidablePred p] :
    (uniformWordMeasure2 n).real {w : BalancedWord2 n | p w} =
      (#{w : BalancedWord2 n | p w} : ℝ) / ((2 * n).choose n : ℝ) := by
  let s : Finset (BalancedWord2 n) := Finset.univ.filter p
  have hs_coe : (s : Set (BalancedWord2 n)) = {w : BalancedWord2 n | p w} := by
    ext w; simp [s]
  have huniv : ((Finset.univ : Finset (BalancedWord2 n)) : Set (BalancedWord2 n)) = Set.univ := by
    simp
  rw [Measure.real, uniformWordMeasure2_def, ← hs_coe, ← huniv,
    ProbabilityTheory.uniformOn_apply_finset, Finset.univ_inter, card_univ, card_balancedWord2,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma tendsto_proportion_wordExpProd_lt_mul_sqrt_log_div {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (#{w : BalancedWord2 n |
          ‖wordExpProd A B w - NormedSpace.exp (A + B)‖ <
            δ * Real.sqrt (Real.log n / n)} : ℝ) /
          ((2 * n).choose n : ℝ))
      Filter.atTop (nhds 1) := by
  classical
  by_cases hcomm : A * B = B * A
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hsqrt : 0 < δ * Real.sqrt (Real.log n / n) :=
      mul_pos hδ (Real.sqrt_pos.mpr (by positivity))
    have hfilt :
        (Finset.univ.filter fun w : BalancedWord2 n ↦
          ‖wordExpProd A B w - NormedSpace.exp (A + B)‖ < δ * Real.sqrt (Real.log n / n)) =
          (Finset.univ : Finset (BalancedWord2 n)) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, iff_true]
      rw [wordExpProd_of_commute hcomm (by omega : 0 < n) w, sub_self, norm_zero]
      exact hsqrt
    have hden : ((2 * n).choose n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_eq_two_mul_choose n ▸ Nat.centralBinom_ne_zero n)
    rw [hfilt, card_univ, card_balancedWord2, div_self hden]
  · have hcomm_pos : 0 < ‖A * B - B * A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcomm)
    let M : ℝ := 4 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)
    have hM : 0 < M := by positivity
    let c : ℝ := (δ / M) ^ 2
    have hc : 0 < c := by positivity
    have htail := eventually_card_rhoInfty_stdWord2_div_le (sqrtLogScale_pos hc)
      (tendsto_sqrtLogScale_atTop hc) (isLittleO_sqrtLogScale hc) zero_lt_one
    have hdist := eventually_norm_wordExpProd_sub_exp_add_lt_of_ne hcomm hc
    have hpow :
        Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 4 * (n : ℝ) ^ (-c)) Filter.atTop (nhds 1) := by
      have hr : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-c)) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub (hr.const_mul 4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hpow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2, htail, hdist] with n hn htail_n hdist_n
      have hnpos : (0 : ℝ) < n := by positivity
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
      have hden_pos : (0 : ℝ) < (2 * n).choose n :=
        Nat.cast_pos.mpr (Nat.centralBinom_eq_two_mul_choose n ▸ Nat.centralBinom_pos n)
      have hscale_div : sqrtLogScale c n / Real.sqrt n = Real.sqrt (c * Real.log n / n) := by
        rw [sqrtLogScale_eq_of_two_le c hn, ← Real.sqrt_div (mul_nonneg hc.le hlog.le)]
      have hexp_eq : Real.exp (-(sqrtLogScale c n) ^ 2) = (n : ℝ) ^ (-c) := by
        rw [sqrtLogScale_eq_of_two_le c hn, Real.sq_sqrt (mul_nonneg hc.le hlog.le),
          Real.rpow_def_of_pos hnpos, mul_comm (Real.log n) (-c), neg_mul]
      have htail' :
          (#{w : BalancedWord2 n | Real.sqrt (c * Real.log n / n) ≤ rhoInfty w (stdWord2 n)} : ℝ) /
              ((2 * n).choose n : ℝ) ≤ 4 * (n : ℝ) ^ (-c) := by
        simp_rw [hscale_div] at htail_n
        rw [hexp_eq] at htail_n
        linarith
      have hsub_compl :
          #{w : BalancedWord2 n |
              ¬ (‖wordExpProd A B w - NormedSpace.exp (A + B)‖ <
                δ * Real.sqrt (Real.log n / n))} ≤
            #{w : BalancedWord2 n | Real.sqrt (c * Real.log n / n) ≤ rhoInfty w (stdWord2 n)} := by
        refine Finset.card_le_card fun w hw ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        by_contra hlt
        push Not at hlt
        have hlt_w := hdist_n w hlt
        have hmul_eq : 4 * Real.sqrt (c * Real.log n / n) * ‖A * B - B * A‖ *
            Real.exp (‖A‖ + ‖B‖) = δ * Real.sqrt (Real.log n / n) := by
          rw [mul_div_assoc c (Real.log n) n, Real.sqrt_mul hc.le,
            Real.sqrt_sq (div_pos hδ hM).le]
          dsimp [M]
          field_simp [hM.ne']
        rw [hmul_eq] at hlt_w
        exact hw hlt_w
      have hcard_sum :
          #{w : BalancedWord2 n |
              ‖wordExpProd A B w - NormedSpace.exp (A + B)‖ < δ * Real.sqrt (Real.log n / n)} +
            #{w : BalancedWord2 n |
              ¬ (‖wordExpProd A B w - NormedSpace.exp (A + B)‖ <
                δ * Real.sqrt (Real.log n / n))} = (2 * n).choose n := by
        rw [Finset.card_filter_add_card_filter_not, card_univ, card_balancedWord2]
      have hcast_ge :
          ((2 * n).choose n : ℝ) -
              (#{w : BalancedWord2 n |
                Real.sqrt (c * Real.log n / n) ≤ rhoInfty w (stdWord2 n)} : ℝ) ≤
            (#{w : BalancedWord2 n |
              ‖wordExpProd A B w - NormedSpace.exp (A + B)‖ <
                δ * Real.sqrt (Real.log n / n)} : ℝ) := by
        have h1 : (#{w : BalancedWord2 n |
            ‖wordExpProd A B w - NormedSpace.exp (A + B)‖ < δ * Real.sqrt (Real.log n / n)} : ℝ) +
            (#{w : BalancedWord2 n |
              ¬ (‖wordExpProd A B w - NormedSpace.exp (A + B)‖ <
                δ * Real.sqrt (Real.log n / n))} : ℝ) = ((2 * n).choose n : ℝ) := by
          exact_mod_cast hcard_sum
        have h2 : (#{w : BalancedWord2 n |
            ¬ (‖wordExpProd A B w - NormedSpace.exp (A + B)‖ <
              δ * Real.sqrt (Real.log n / n))} : ℝ) ≤
            (#{w : BalancedWord2 n |
              Real.sqrt (c * Real.log n / n) ≤ rhoInfty w (stdWord2 n)} : ℝ) := by
          exact_mod_cast hsub_compl
        linarith
      rw [le_div_iff₀ hden_pos, sub_mul, one_mul]
      have htail_mul := (div_le_iff₀ hden_pos).mp htail'
      linarith
    · refine Filter.Eventually.of_forall fun n ↦ ?_
      have hden_pos : (0 : ℝ) < (2 * n).choose n :=
        Nat.cast_pos.mpr (Nat.centralBinom_eq_two_mul_choose n ▸ Nat.centralBinom_pos n)
      rw [div_le_one hden_pos]
      have hle : #{w : BalancedWord2 n |
          ‖wordExpProd A B w - NormedSpace.exp (A + B)‖ < δ * Real.sqrt (Real.log n / n)} ≤
          (Finset.univ : Finset (BalancedWord2 n)).card := Finset.card_filter_le _ _
      rw [card_univ, card_balancedWord2] at hle
      exact_mod_cast hle

/-- **Theorem (`\label{Thm:Main}`, `Revision3-arXiv.tex:110-117, 485-526`)**:
in any complete real normed algebra, the proportion of balanced words `w : BalancedWord2 n`
satisfying `‖wordExpProd A B w - exp (A + B)‖ < Real.sqrt (Real.log n / n)` tends to `1` as
`n → ∞`. -/
theorem tendsto_proportion_wordExpProd_lt_sqrt_log_div {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (#{w : BalancedWord2 n |
          ‖wordExpProd A B w - NormedSpace.exp (A + B)‖ <
            Real.sqrt (Real.log n / n)} : ℝ) /
          ((2 * n).choose n : ℝ))
      Filter.atTop (nhds 1) := by
  simpa using tendsto_proportion_wordExpProd_lt_mul_sqrt_log_div A B one_pos

/-- Probability-measure formulation of `Thm:Main` with respect to `uniformWordMeasure2 n`. -/
theorem tendsto_uniformWordMeasure2_wordExpProd_lt_sqrt_log_div {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (uniformWordMeasure2 n).real
          {w : BalancedWord2 n |
            ‖wordExpProd A B w - NormedSpace.exp (A + B)‖ <
              Real.sqrt (Real.log n / n)})
      Filter.atTop (nhds 1) := by
  classical
  refine (tendsto_proportion_wordExpProd_lt_sqrt_log_div A B).congr fun n ↦ ?_
  exact (uniformWordMeasure2_real_eq _).symm

open scoped Matrix.Norms.Operator in
/-- Specialization of `Thm:Main` to complex square matrices under the operator norm
(`Matrix.Norms.Operator`). -/
theorem tendsto_proportion_matrix_operator_wordExpProd_lt_sqrt_log_div {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (#{w : BalancedWord2 n |
          ‖wordExpProd A B w - NormedSpace.exp (A + B)‖ <
            Real.sqrt (Real.log n / n)} : ℝ) /
          ((2 * n).choose n : ℝ))
      Filter.atTop (nhds 1) :=
  tendsto_proportion_wordExpProd_lt_sqrt_log_div A B

open scoped Matrix.Norms.Frobenius in
/-- Specialization of `Thm:Main` to complex square matrices under the Frobenius norm
(`Matrix.Norms.Frobenius`). -/
theorem tendsto_proportion_matrix_frobenius_wordExpProd_lt_sqrt_log_div {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (#{w : BalancedWord2 n |
          ‖wordExpProd A B w - NormedSpace.exp (A + B)‖ <
            Real.sqrt (Real.log n / n)} : ℝ) /
          ((2 * n).choose n : ℝ))
      Filter.atTop (nhds 1) :=
  tendsto_proportion_wordExpProd_lt_sqrt_log_div A B

/-- **Theorem (`\label{Thm:Main}`, arbitrary matrix norm / seminorm)**:
for any `ν : Seminorm ℂ (Matrix ι ι ℂ)`, the proportion of words `w : BalancedWord2 n` with
`ν (wordExpProd A B w - exp (A + B)) < Real.sqrt (Real.log n / n)` tends to `1` as `n → ∞`. -/
theorem tendsto_proportion_seminorm_matrix_wordExpProd_lt_sqrt_log_div {ι : Type*} [Fintype ι]
    [DecidableEq ι] (ν : Seminorm ℂ (Matrix ι ι ℂ)) (A B : Matrix ι ι ℂ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (#{w : BalancedWord2 n |
          ν (wordExpProd A B w - NormedSpace.exp (A + B)) <
            Real.sqrt (Real.log n / n)} : ℝ) /
          ((2 * n).choose n : ℝ))
      Filter.atTop (nhds 1) := by
  classical
  open scoped Matrix.Norms.Operator in
  let C : ℝ := ∑ i : ι, ∑ j : ι, ν (Matrix.single i j (1 : ℂ))
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg ν _
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hsqrt : 0 < Real.sqrt (Real.log n / n) := Real.sqrt_pos.mpr (by positivity)
    have hfilt :
        (Finset.univ.filter fun w : BalancedWord2 n ↦
          ν (wordExpProd A B w - NormedSpace.exp (A + B)) < Real.sqrt (Real.log n / n)) =
          (Finset.univ : Finset (BalancedWord2 n)) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, iff_true]
      have hle : ν (wordExpProd A B w - NormedSpace.exp (A + B)) ≤ 0 := by
        have h0 := seminorm_matrix_le_sum_mul_linftyOpNorm ν
          (wordExpProd A B w - NormedSpace.exp (A + B))
        change ν _ ≤ C * _ at h0
        rw [← hC0, zero_mul] at h0
        exact h0
      exact lt_of_le_of_lt hle hsqrt
    have hden : ((2 * n).choose n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_eq_two_mul_choose n ▸ Nat.centralBinom_ne_zero n)
    rw [hfilt, card_univ, card_balancedWord2, div_self hden]
  · have hscaled := tendsto_proportion_wordExpProd_lt_mul_sqrt_log_div A B (inv_pos.mpr hCpos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hscaled tendsto_const_nhds ?_ ?_
    · filter_upwards with n
      have hden_pos : (0 : ℝ) < (2 * n).choose n :=
        Nat.cast_pos.mpr (Nat.centralBinom_eq_two_mul_choose n ▸ Nat.centralBinom_pos n)
      refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun w hw ↦ ?_))
        hden_pos.le
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      have hν_le := seminorm_matrix_le_sum_mul_linftyOpNorm ν
        (wordExpProd A B w - NormedSpace.exp (A + B))
      calc
        ν (wordExpProd A B w - NormedSpace.exp (A + B)) ≤
            C * ‖wordExpProd A B w - NormedSpace.exp (A + B)‖ := hν_le
        _ < C * (C⁻¹ * Real.sqrt (Real.log n / n)) := mul_lt_mul_of_pos_left hw hCpos
        _ = Real.sqrt (Real.log n / n) := by
            rw [← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul]
    · refine Filter.Eventually.of_forall fun n ↦ ?_
      have hden_pos : (0 : ℝ) < (2 * n).choose n :=
        Nat.cast_pos.mpr (Nat.centralBinom_eq_two_mul_choose n ▸ Nat.centralBinom_pos n)
      rw [div_le_one hden_pos]
      have hle : #{w : BalancedWord2 n |
          ν (wordExpProd A B w - NormedSpace.exp (A + B)) < Real.sqrt (Real.log n / n)} ≤
          (Finset.univ : Finset (BalancedWord2 n)).card := Finset.card_filter_le _ _
      rw [card_univ, card_balancedWord2] at hle
      exact_mod_cast hle

/-- Uniform-measure version of `Thm:Main` for an arbitrary seminorm on complex square matrices. -/
theorem tendsto_uniformWordMeasure2_seminorm_matrix_wordExpProd_lt_sqrt_log_div {ι : Type*}
    [Fintype ι] [DecidableEq ι] (ν : Seminorm ℂ (Matrix ι ι ℂ)) (A B : Matrix ι ι ℂ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (uniformWordMeasure2 n).real
          {w : BalancedWord2 n |
            ν (wordExpProd A B w - NormedSpace.exp (A + B)) <
              Real.sqrt (Real.log n / n)})
      Filter.atTop (nhds 1) := by
  classical
  refine (tendsto_proportion_seminorm_matrix_wordExpProd_lt_sqrt_log_div ν A B).congr fun n ↦ ?_
  exact (uniformWordMeasure2_real_eq _).symm

end MainTheorem

/-! ### Borel-Cantelli lemma and almost-sure convergence (`Revision3-arXiv.tex:531-551`) -/

section BorelCantelliAndAS

open scoped ENNReal NNReal

private lemma tsum_measure_ne_top_of_summable_real {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (E : ℕ → Set Ω)
    (hsum : Summable (fun n : ℕ ↦ P.real (E n))) :
    ∑' n : ℕ, P (E n) ≠ ⊤ := by
  let f : ℕ → ℝ≥0 := fun n ↦ (P (E n)).toNNReal
  have hf_coe : (fun n : ℕ ↦ (f n : ℝ≥0∞)) = fun n ↦ P (E n) :=
    funext fun n ↦ ENNReal.coe_toNNReal (measure_ne_top P (E n))
  have hf_real : (fun n : ℕ ↦ (f n : ℝ)) = fun n ↦ P.real (E n) := rfl
  rw [← hf_coe]
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr (hf_real ▸ hsum)

/-- **Lemma (Borel-Cantelli, `Revision3-arXiv.tex:531-533`)**:
if `P` is a finite (in particular, probability) measure and `∑' n, P.real (E n)` converges, then
`P`-almost surely `x ∉ E n` for all sufficiently large `n`. -/
theorem borel_cantelli_eventually_notMem {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (E : ℕ → Set Ω)
    (hsum : Summable (fun n : ℕ ↦ P.real (E n))) :
    ∀ᵐ x ∂P, ∀ᶠ n : ℕ in Filter.atTop, x ∉ E n := by
  have hlim : P (Filter.limsup E Filter.atTop) = 0 :=
    MeasureTheory.measure_limsup_atTop_eq_zero (tsum_measure_ne_top_of_summable_real P E hsum)
  rw [MeasureTheory.ae_iff]
  convert hlim using 2
  ext x
  simp [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]

/-- **Lemma (Borel-Cantelli, `Revision3-arXiv.tex:531-533`)**:
if `P` is a finite (in particular, probability) measure and `∑' n, P.real (E n)` converges, then
`P`-almost surely `{n : ℕ | x ∈ E n}` is finite. -/
theorem borel_cantelli_finite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (E : ℕ → Set Ω)
    (hsum : Summable (fun n : ℕ ↦ P.real (E n))) :
    ∀ᵐ x ∂P, {n : ℕ | x ∈ E n}.Finite := by
  filter_upwards [borel_cantelli_eventually_notMem P E hsum] with x hx
  rw [Filter.eventually_atTop] at hx
  rcases hx with ⟨N, hN⟩
  refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
  by_contra hge
  exact hN n (Nat.not_lt.mp hge) hn

/-- **Corollary intermediate bound (`Revision3-arXiv.tex:548`)**:
for any `c > 1`, `productWordMeasure2`-almost every sequence `w : WordSeq2` satisfies
`‖wordExpProd A B (w n) - exp (A + B)‖ ≤ 4 * Real.sqrt (c * Real.log n / n) * ‖[A, B]‖ *`
`exp (‖A‖ + ‖B‖)` for all sufficiently large `n`. -/
theorem ae_eventually_norm_wordExpProd_sub_exp_add_le {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) {c : ℝ} (hc : 1 < c) :
    ∀ᵐ w ∂productWordMeasure2, ∀ᶠ n : ℕ in Filter.atTop,
      ‖wordExpProd A B (w n) - NormedSpace.exp (A + B)‖ ≤
        4 * Real.sqrt (c * Real.log n / n) * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  let B_set (n : ℕ) : Set (BalancedWord2 n) :=
    {u : BalancedWord2 n | Real.sqrt (c * Real.log n / n) ≤ rhoInfty u (stdWord2 n)}
  let E : ℕ → Set WordSeq2 := fun n ↦ {w : WordSeq2 | w n ∈ B_set n}
  have htail := eventually_card_rhoInfty_stdWord2_div_le (sqrtLogScale_pos hc0)
    (tendsto_sqrtLogScale_atTop hc0) (isLittleO_sqrtLogScale hc0) zero_lt_one
  have hprob_eq (n : ℕ) :
      productWordMeasure2.real (E n) =
        (#{u : BalancedWord2 n | Real.sqrt (c * Real.log n / n) ≤ rhoInfty u (stdWord2 n)} : ℝ) /
          ((2 * n).choose n : ℝ) := by
    have hE_pre : E n = (fun w : WordSeq2 ↦ w n) ⁻¹' B_set n := rfl
    have hmap : productWordMeasure2.map (fun w : WordSeq2 ↦ w n) = uniformWordMeasure2 n := by
      rw [productWordMeasure2_def]
      exact Measure.infinitePi_map_eval uniformWordMeasure2 n
    have hreal : productWordMeasure2.real (E n) = (uniformWordMeasure2 n).real (B_set n) := by
      rw [hE_pre, ← map_measureReal_apply (measurable_pi_apply n) (MeasurableSet.of_discrete), hmap]
    rw [hreal]
    classical
    exact uniformWordMeasure2_real_eq _
  have hev_le : ∀ᶠ n : ℕ in Filter.atTop,
      productWordMeasure2.real (E n) ≤ 4 * ((n : ℝ) ^ c)⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop 2, htail] with n hn htail_n
    have hnpos : (0 : ℝ) < n := by positivity
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hscale_div : sqrtLogScale c n / Real.sqrt n = Real.sqrt (c * Real.log n / n) := by
      rw [sqrtLogScale_eq_of_two_le c hn, ← Real.sqrt_div (mul_nonneg hc0.le hlog.le)]
    have hexp_eq : Real.exp (-(sqrtLogScale c n) ^ 2) = ((n : ℝ) ^ c)⁻¹ := by
      rw [sqrtLogScale_eq_of_two_le c hn, Real.sq_sqrt (mul_nonneg hc0.le hlog.le),
        ← Real.rpow_neg hnpos.le, Real.rpow_def_of_pos hnpos, mul_comm (Real.log n) (-c), neg_mul]
    rw [hprob_eq n]
    simp_rw [hscale_div] at htail_n
    rw [hexp_eq] at htail_n
    linarith
  have hsum_bound : Summable (fun n : ℕ ↦ 4 * ((n : ℝ) ^ c)⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hc).mul_left 4
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_le
  have hsum_shift : Summable (fun k : ℕ ↦ productWordMeasure2.real (E (k + N))) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun k ↦ hN (k + N) (Nat.le_add_left _ _))
      ((summable_nat_add_iff N).mpr hsum_bound)
  have hsum_E : Summable (fun n : ℕ ↦ productWordMeasure2.real (E n)) :=
    (summable_nat_add_iff N).mp hsum_shift
  have hae_notMem := borel_cantelli_eventually_notMem productWordMeasure2 E hsum_E
  have hdist := eventually_norm_wordExpProd_sub_exp_add_le A B hc0
  filter_upwards [hae_notMem] with w hw
  filter_upwards [hw, hdist] with n hn_not hdist_n
  have hlt : rhoInfty (w n) (stdWord2 n) < Real.sqrt (c * Real.log n / n) := by
    by_contra hge
    push Not at hge
    exact hn_not (by simpa [E, B_set] using hge)
  exact hdist_n (w n) hlt

/-- **Corollary (`Revision3-arXiv.tex:536-551`)**:
in any complete real normed algebra, `productWordMeasure2`-almost surely
`wordExpProd A B (w n) → NormedSpace.exp (A + B)` as `n → ∞`. -/
theorem ae_tendsto_wordExpProd {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A B : 𝔸) :
    ∀ᵐ w ∂productWordMeasure2,
      Filter.Tendsto (fun n : ℕ ↦ wordExpProd A B (w n))
        Filter.atTop (nhds (NormedSpace.exp (A + B))) := by
  have hrate := ae_eventually_norm_wordExpProd_sub_exp_add_le A B (by norm_num : (1 : ℝ) < 2)
  have hbound_zero :
      Filter.Tendsto
        (fun n : ℕ ↦ 4 * Real.sqrt (2 * Real.log n / n) * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖))
        Filter.atTop (nhds 0) := by
    have hsqrt2 : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (2 * Real.log n / n))
        Filter.atTop (nhds 0) := by
      have hdiv :
          Filter.Tendsto (fun n : ℕ ↦ 2 * (Real.log n / (n : ℝ))) Filter.atTop (nhds 0) := by
        simpa using ((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop).const_mul 2
      have hdiv' : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.log n / (n : ℝ)) Filter.atTop (nhds 0) :=
        hdiv.congr fun n ↦ by ring
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hdiv'
    simpa using ((hsqrt2.const_mul 4).mul_const ‖A * B - B * A‖).mul_const (Real.exp (‖A‖ + ‖B‖))
  filter_upwards [hrate] with w hw
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hw hbound_zero

/-- Almost-sure convergence of `wordExpProd A B (w n)` to `exp (A + B)` for complex square
matrices `A B : Matrix ι ι ℂ` (`Revision3-arXiv.tex:536-542`). -/
theorem ae_tendsto_matrix_wordExpProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    ∀ᵐ w ∂productWordMeasure2,
      Filter.Tendsto (fun n : ℕ ↦ wordExpProd A B (w n))
        Filter.atTop (nhds (NormedSpace.exp (A + B))) := by
  open scoped Matrix.Norms.Operator in
  exact ae_tendsto_wordExpProd A B

/-- Almost-sure convergence of `wordExpProd A B (w n)` to `exp (A + B)` with respect to any
matrix seminorm `ν : Seminorm ℂ (Matrix ι ι ℂ)`. -/
theorem ae_tendsto_seminorm_matrix_wordExpProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Seminorm ℂ (Matrix ι ι ℂ)) (A B : Matrix ι ι ℂ) :
    ∀ᵐ w ∂productWordMeasure2,
      Filter.Tendsto (fun n : ℕ ↦ ν (wordExpProd A B (w n) - NormedSpace.exp (A + B)))
        Filter.atTop (nhds 0) := by
  open scoped Matrix.Norms.Operator in
  let C : ℝ := ∑ i : ι, ∑ j : ι, ν (Matrix.single i j (1 : ℂ))
  filter_upwards [ae_tendsto_matrix_wordExpProd A B] with w hw
  have hnorm : Filter.Tendsto
      (fun n : ℕ ↦ C * ‖wordExpProd A B (w n) - NormedSpace.exp (A + B)‖)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hw).const_mul C
  exact squeeze_zero (fun _ ↦ apply_nonneg ν _)
    (fun n ↦ seminorm_matrix_le_sum_mul_linftyOpNorm ν _) hnorm

end BorelCantelliAndAS

/-! ### Large-deviation rate function `H(ε)` (`Revision3-arXiv.tex:554-564`) -/

section LargeDeviationRate

/-- Large-deviation entropy rate `H(ε) = (1 + ε) * log (1 + ε) + (1 - ε) * log (1 - ε)` from
`Revision3-arXiv.tex:561`. -/
noncomputable def largeDevRate (ε : ℝ) : ℝ :=
  (1 + ε) * Real.log (1 + ε) + (1 - ε) * Real.log (1 - ε)

theorem largeDevRate_def (ε : ℝ) :
    largeDevRate ε = (1 + ε) * Real.log (1 + ε) + (1 - ε) * Real.log (1 - ε) := by rfl

@[simp]
theorem largeDevRate_zero : largeDevRate 0 = 0 := by
  simp [largeDevRate]

theorem largeDevRate_neg (ε : ℝ) : largeDevRate (-ε) = largeDevRate ε := by
  simp only [largeDevRate, sub_eq_add_neg, neg_neg]
  ring

/-- Non-negativity `0 ≤ largeDevRate ε` for `|ε| ≤ 1` (in particular `|ε| < 1`), by convexity of
`x ↦ x * Real.log x` on `[0, ∞)`. -/
theorem largeDevRate_nonneg {ε : ℝ} (hε : |ε| ≤ 1) : 0 ≤ largeDevRate ε := by
  have hle := abs_le.mp hε
  have h1 : 1 + ε ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
  have h2 : 1 - ε ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
  have hconv := Real.convexOn_mul_log.2 h1 h2
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (1 + ε) + (1 / 2 : ℝ) • (1 - ε) = 1 := by
    simp only [smul_eq_mul]; ring
  rw [hmid] at hconv
  change (1 : ℝ) * Real.log 1 ≤
      (1 / 2 : ℝ) * ((1 + ε) * Real.log (1 + ε)) + (1 / 2 : ℝ) * ((1 - ε) * Real.log (1 - ε))
    at hconv
  rw [Real.log_one, mul_zero] at hconv
  rw [largeDevRate_def]
  linarith

/-- Strict positivity `0 < largeDevRate ε` for `ε ∈ Set.Ioo 0 1`, by strict convexity of
`x ↦ x * Real.log x` on `[0, ∞)`. -/
theorem largeDevRate_pos {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) : 0 < largeDevRate ε := by
  have h1 : 1 + ε ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith [hε.1, hε.2])
  have h2 : 1 - ε ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith [hε.1, hε.2])
  have hne : 1 + ε ≠ 1 - ε := by linarith [hε.1]
  have hsconv := Real.strictConvexOn_mul_log.2 h1 h2 hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (1 + ε) + (1 / 2 : ℝ) • (1 - ε) = 1 := by
    simp only [smul_eq_mul]; ring
  rw [hmid] at hsconv
  change (1 : ℝ) * Real.log 1 <
      (1 / 2 : ℝ) * ((1 + ε) * Real.log (1 + ε)) + (1 / 2 : ℝ) * ((1 - ε) * Real.log (1 - ε))
    at hsconv
  rw [Real.log_one, mul_zero] at hsconv
  rw [largeDevRate_def]
  linarith

/-- For `ε ∈ Set.Ioo 0 1`, the large-deviation geometric series `∑ n, exp (-largeDevRate ε * n)`
converges. -/
theorem summable_exp_neg_largeDevRate_mul {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    Summable (fun n : ℕ ↦ Real.exp (-largeDevRate ε * (n : ℝ))) := by
  have hpos := largeDevRate_pos hε
  have hlt1 : Real.exp (-largeDevRate ε) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
  have hgeom : Summable (fun n : ℕ ↦ (Real.exp (-largeDevRate ε)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hlt1
  refine hgeom.congr fun n ↦ ?_
  rw [← Real.exp_nat_mul, mul_comm]

/-- At `ε = 0`, `largeDevRate 0 = 0`, so `∑ n, exp (-largeDevRate 0 * n)` diverges (`H(ε) ≥ 0`
in `Revision3-arXiv.tex:563` requires `0 < ε < 1`). -/
theorem not_summable_exp_neg_largeDevRate_zero :
    ¬ Summable (fun n : ℕ ↦ Real.exp (-largeDevRate 0 * (n : ℝ))) := by
  simp only [largeDevRate_zero, neg_zero, zero_mul, Real.exp_zero]
  exact fun h ↦ absurd h.tendsto_atTop_zero (by simp)

/-- For every `ε ∈ Set.Ioo 0 1`, the large-deviation central-binomial tail ratio
`(2 * n).choose (n - ⌊n * ε⌋₊) / (2 * n).choose n` is summable over `n : ℕ`. -/
theorem summable_choose_two_mul_sub_div_centralBinom_of_pos {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    Summable (fun n : ℕ ↦ ((2 * n).choose (n - ⌊(n : ℝ) * ε⌋₊) : ℝ) / ((2 * n).choose n : ℝ)) := by
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  let r : ℝ := Real.exp (-(ε ^ 2 / 8))
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hgeom : Summable (fun n : ℕ ↦ r ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt
  let N : ℕ := ⌈2 / ε⌉₊ + 1
  have hbound : ∀ k : ℕ,
      ((2 * (k + N)).choose ((k + N) - ⌊((k + N : ℕ) : ℝ) * ε⌋₊) : ℝ) /
          ((2 * (k + N)).choose (k + N) : ℝ) ≤ r ^ (k + N) := fun k ↦ by
    let m : ℕ := k + N
    have hm1 : 1 ≤ m := by omega
    have hN_ge : 2 / ε ≤ (m : ℝ) :=
      (Nat.le_ceil (2 / ε)).trans (by exact_mod_cast (by omega : ⌈2 / ε⌉₊ ≤ m))
    have hm_eps_ge2 : 2 ≤ (m : ℝ) * ε := by
      have := mul_le_mul_of_nonneg_right hN_ge hε0.le
      rwa [div_mul_cancel₀ _ hε0.ne'] at this
    have hk_le : ⌊(m : ℝ) * ε⌋₊ ≤ m :=
      Nat.floor_le_of_le (by nlinarith)
    have hk_ge : (m : ℝ) * ε / 2 ≤ (⌊(m : ℝ) * ε⌋₊ : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((m : ℝ) * ε)
      linarith
    have hsq_ge : (ε ^ 2 / 8) * (m : ℝ) ≤
        ((⌊(m : ℝ) * ε⌋₊ : ℝ) ^ 2) / ((m : ℝ) + 1 / 2) := by
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm2 : (m : ℝ) + 1 / 2 ≤ 2 * (m : ℝ) := by linarith
      have hk_sq : ((m : ℝ) * ε / 2) ^ 2 ≤ (⌊(m : ℝ) * ε⌋₊ : ℝ) ^ 2 := by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        gcongr
      rw [le_div_iff₀ (by positivity : 0 < (m : ℝ) + 1 / 2)]
      nlinarith
    have hpow : r ^ (k + N) = Real.exp (-(ε ^ 2 / 8) * (m : ℝ)) := by
      dsimp [r, m]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow]
    exact (choose_two_mul_sub_div_centralBinom_le_exp hk_le).trans
      (Real.exp_le_exp.mpr (by rw [neg_div]; linarith))
  exact (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound
    ((summable_nat_add_iff N).mpr hgeom))

private lemma tendsto_factorial_sq_div_even :
    Filter.Tendsto
      (fun m : ℕ ↦ ((Nat.factorial (2 * m) : ℝ) ^ 2 /
          ((Nat.factorial m : ℝ) * (Nat.factorial (3 * m) : ℝ))) /
        ((2 / Real.sqrt 3) * (16 / 27 : ℝ) ^ m))
      Filter.atTop (nhds 1) := by
  let g (k : ℕ) : ℝ := Real.sqrt (2 * k * Real.pi) * ((k : ℝ) / Real.exp 1) ^ k
  have hg_pos : ∀ᶠ k : ℕ in Filter.atTop, g k ≠ 0 :=
    Filter.eventually_ge_atTop 1 |>.mono fun k hk ↦ by
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hpi : 0 < Real.pi := Real.pi_pos
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      dsimp [g]; positivity
  have ht1 : Filter.Tendsto (fun k : ℕ ↦ (Nat.factorial k : ℝ) / g k) Filter.atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hg_pos).mp Stirling.factorial_isEquivalent_stirling
  have ht2 : Filter.Tendsto (fun m : ℕ ↦ (Nat.factorial (2 * m) : ℝ) / g (2 * m))
      Filter.atTop (nhds 1) :=
    ht1.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hm ↦ by omega⟩)
  have ht3 : Filter.Tendsto (fun m : ℕ ↦ (Nat.factorial (3 * m) : ℝ) / g (3 * m))
      Filter.atTop (nhds 1) :=
    ht1.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hm ↦ by omega⟩)
  have hcomb : Filter.Tendsto
      (fun m : ℕ ↦ ((Nat.factorial (2 * m) : ℝ) / g (2 * m) *
          ((Nat.factorial (2 * m) : ℝ) / g (2 * m))) /
        (((Nat.factorial m : ℝ) / g m) * ((Nat.factorial (3 * m) : ℝ) / g (3 * m))))
      Filter.atTop (nhds ((1 * 1) / (1 * 1))) :=
    (ht2.mul ht2).div (ht1.mul ht3) (by norm_num)
  rw [mul_one, div_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpi : 0 < Real.pi := Real.pi_pos
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hsqrt_num : Real.sqrt (2 * ((2 * m : ℕ) : ℝ) * Real.pi) *
      Real.sqrt (2 * ((2 * m : ℕ) : ℝ) * Real.pi) = 4 * (m : ℝ) * Real.pi := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
    push_cast; ring
  have hsqrt_den : Real.sqrt (2 * (m : ℝ) * Real.pi) *
      Real.sqrt (2 * ((3 * m : ℕ) : ℝ) * Real.pi) = 2 * (m : ℝ) * Real.pi * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : 2 * (m : ℝ) * Real.pi * (2 * ((3 * m : ℕ) : ℝ) * Real.pi) =
        (2 * (m : ℝ) * Real.pi) ^ 2 * 3 := by push_cast; ring
    rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hpow_num : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) *
      (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) =
      2 ^ (4 * m) * ((m : ℝ) / Real.exp 1) ^ (4 * m) := by
    push_cast; rw [← pow_add, show 2 * m + 2 * m = 4 * m by omega, mul_div_assoc, mul_pow]
  have hpow_den : ((m : ℝ) / Real.exp 1) ^ m *
      (((3 * m : ℕ) : ℝ) / Real.exp 1) ^ (3 * m) =
      3 ^ (3 * m) * ((m : ℝ) / Real.exp 1) ^ (4 * m) := by
    push_cast; rw [mul_div_assoc, mul_pow, mul_left_comm, ← pow_add,
      show m + 3 * m = 4 * m by omega]
  have hpow_ratio : (2 : ℝ) ^ (4 * m) / (3 : ℝ) ^ (3 * m) = (16 / 27 : ℝ) ^ m := by
    rw [pow_mul, pow_mul, ← div_pow]; norm_num
  have hmexp : ((m : ℝ) / Real.exp 1) ^ (4 * m) ≠ 0 := pow_ne_zero _ (by positivity)
  have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hg_ratio : (g (2 * m) * g (2 * m)) / (g m * g (3 * m)) =
      (2 / Real.sqrt 3) * (16 / 27 : ℝ) ^ m := by
    dsimp [g]
    calc
      (Real.sqrt (2 * ((2 * m : ℕ) : ℝ) * Real.pi) *
            (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) *
          (Real.sqrt (2 * ((2 * m : ℕ) : ℝ) * Real.pi) *
            (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m))) /
          (Real.sqrt (2 * (m : ℝ) * Real.pi) * ((m : ℝ) / Real.exp 1) ^ m *
          (Real.sqrt (2 * ((3 * m : ℕ) : ℝ) * Real.pi) *
            (((3 * m : ℕ) : ℝ) / Real.exp 1) ^ (3 * m))) =
          ((Real.sqrt (2 * ((2 * m : ℕ) : ℝ) * Real.pi) *
              Real.sqrt (2 * ((2 * m : ℕ) : ℝ) * Real.pi)) /
            (Real.sqrt (2 * (m : ℝ) * Real.pi) *
              Real.sqrt (2 * ((3 * m : ℕ) : ℝ) * Real.pi))) *
            ((((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) *
              (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m)) /
            (((m : ℝ) / Real.exp 1) ^ m * (((3 * m : ℕ) : ℝ) / Real.exp 1) ^ (3 * m)) := by ring
      _ = ((4 * (m : ℝ) * Real.pi) / (2 * (m : ℝ) * Real.pi * Real.sqrt 3)) *
            ((2 ^ (4 * m) * ((m : ℝ) / Real.exp 1) ^ (4 * m)) /
              (3 ^ (3 * m) * ((m : ℝ) / Real.exp 1) ^ (4 * m))) := by
          rw [hsqrt_num, hsqrt_den, hpow_num, hpow_den]; ring
      _ = (2 / Real.sqrt 3) * (16 / 27 : ℝ) ^ m := by
          rw [mul_div_mul_right _ _ hmexp, hpow_ratio]
          field_simp [hm_pos.ne', hpi.ne', hsqrt3]; norm_num
  have hg1 : g m ≠ 0 := by dsimp [g]; positivity
  have hg2 : g (2 * m) ≠ 0 := by dsimp [g]; push_cast; positivity
  have hg3 : g (3 * m) ≠ 0 := by dsimp [g]; push_cast; positivity
  rw [← hg_ratio]
  field_simp [hg1, hg2, hg3]

private lemma exp_neg_largeDevRate_half_eq (n : ℕ) :
    Real.exp (-largeDevRate (1 / 2) * (n : ℝ)) = ((16 / 27 : ℝ) ^ ((1 / 2 : ℝ))) ^ n := by
  have hlog : Real.log (16 / 27 : ℝ) = -2 * largeDevRate (1 / 2) := by
    rw [largeDevRate_def]
    have h32 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have hpow : (16 / 27 : ℝ) = (3 / 2) ^ (-3 : ℤ) * (1 / 2) ^ (-1 : ℤ) := by norm_num
    rw [h32, h12, hpow, Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_zpow]
    push_cast; ring
  have hbase : Real.exp (-largeDevRate (1 / 2)) = (16 / 27 : ℝ) ^ ((1 / 2 : ℝ)) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 16 / 27), Real.rpow_def_of_pos (by positivity),
      Real.exp_log (by positivity), hlog]
    congr 1; ring
  rw [← hbase, ← Real.exp_nat_mul, mul_comm]

/-- **Erratum counterexample for `Revision3-arXiv.tex:557`**:
The remark displays `(2n).choose (n - [nε]) ~ √(1 - ε²) * exp (-H(ε) * n) * (2n).choose n`.
At `ε = 1 / 2`, along `n = 2 * m` the normalized ratio tends to `2 / √3 = 1 / √(1 - (1/2)²)`,
while along `n = 2 * m + 1` it tends to `2`; hence both the literal `√(1 - ε²)` asymptotic
and any single-constant prefactor `c * exp (-H(1/2) * n)` fail across all `n : ℕ`. -/
theorem erratum_remark_largeDev_stirling_counterexample :
    Filter.Tendsto
        (fun m : ℕ ↦ ((2 * (2 * m)).choose (2 * m - ⌊((2 * m : ℕ) : ℝ) * (1 / 2)⌋₊) : ℝ) /
          (((2 * (2 * m)).choose (2 * m) : ℝ) *
            Real.exp (-largeDevRate (1 / 2) * ((2 * m : ℕ) : ℝ))))
        Filter.atTop (nhds (2 / Real.sqrt 3)) ∧
      Filter.Tendsto
        (fun m : ℕ ↦ ((2 * (2 * m + 1)).choose
            (2 * m + 1 - ⌊((2 * m + 1 : ℕ) : ℝ) * (1 / 2)⌋₊) : ℝ) /
          (((2 * (2 * m + 1)).choose (2 * m + 1) : ℝ) *
            Real.exp (-largeDevRate (1 / 2) * ((2 * m + 1 : ℕ) : ℝ))))
        Filter.atTop (nhds 2) ∧
      ∀ c : ℝ,
        ¬ ((fun n : ℕ ↦ ((2 * n).choose (n - ⌊(n : ℝ) * (1 / 2)⌋₊) : ℝ)) ~[Filter.atTop]
          fun n : ℕ ↦ c * Real.exp (-largeDevRate (1 / 2) * (n : ℝ)) *
            ((2 * n).choose n : ℝ)) := by
  have heven_floor (m : ℕ) : ⌊((2 * m : ℕ) : ℝ) * (1 / 2)⌋₊ = m := by
    rw [Nat.floor_eq_iff (by positivity)]
    push_cast; constructor <;> linarith
  have hodd_floor (m : ℕ) : ⌊((2 * m + 1 : ℕ) : ℝ) * (1 / 2)⌋₊ = m := by
    rw [Nat.floor_eq_iff (by positivity)]
    push_cast; constructor <;> linarith
  have hchoose_even (m : ℕ) :
      ((2 * (2 * m)).choose (2 * m - m) : ℝ) / ((2 * (2 * m)).choose (2 * m) : ℝ) =
        (Nat.factorial (2 * m) : ℝ) ^ 2 /
          ((Nat.factorial m : ℝ) * (Nat.factorial (3 * m) : ℝ)) := by
    have h1 : ((4 * m).choose m : ℝ) *
        ((Nat.factorial m : ℝ) * (Nat.factorial (3 * m) : ℝ)) =
        (Nat.factorial (4 * m) : ℝ) := by
      have hn : (4 * m).choose m * Nat.factorial m * Nat.factorial (3 * m) =
          Nat.factorial (4 * m) := by
        simpa [show 4 * m - m = 3 * m by omega] using
          Nat.choose_mul_factorial_mul_factorial (show m ≤ 4 * m by omega)
      exact_mod_cast (mul_assoc _ _ _).symm.trans hn
    have h2 : ((4 * m).choose (2 * m) : ℝ) * (Nat.factorial (2 * m) : ℝ) ^ 2 =
        (Nat.factorial (4 * m) : ℝ) := by
      have hn : (4 * m).choose (2 * m) * Nat.factorial (2 * m) * Nat.factorial (2 * m) =
          Nat.factorial (4 * m) := by
        simpa [show 4 * m - 2 * m = 2 * m by omega] using
          Nat.choose_mul_factorial_mul_factorial (show 2 * m ≤ 4 * m by omega)
      have hsq : (4 * m).choose (2 * m) * Nat.factorial (2 * m) ^ 2 = Nat.factorial (4 * m) := by
        rw [sq, ← mul_assoc]; exact hn
      exact_mod_cast hsq
    have hf1 : ((Nat.factorial m : ℝ) * (Nat.factorial (3 * m) : ℝ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hc2 : ((4 * m).choose (2 * m) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : 2 * m ≤ 4 * m)).ne'
    rw [show 2 * (2 * m) = 4 * m by omega, show 2 * m - m = m by omega, div_eq_div_iff hc2 hf1]
    linear_combination h1 - h2
  have hexp_even (m : ℕ) :
      Real.exp (-largeDevRate (1 / 2) * ((2 * m : ℕ) : ℝ)) = (16 / 27 : ℝ) ^ m := by
    rw [exp_neg_largeDevRate_half_eq, pow_mul, ← Real.rpow_two,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 16 / 27)]
    norm_num
  have ht_even : Filter.Tendsto
      (fun m : ℕ ↦ ((2 * (2 * m)).choose (2 * m - ⌊((2 * m : ℕ) : ℝ) * (1 / 2)⌋₊) : ℝ) /
        (((2 * (2 * m)).choose (2 * m) : ℝ) *
          Real.exp (-largeDevRate (1 / 2) * ((2 * m : ℕ) : ℝ))))
      Filter.atTop (nhds (2 / Real.sqrt 3)) := by
    have hlim := tendsto_factorial_sq_div_even.const_mul (2 / Real.sqrt 3)
    rw [mul_one] at hlim
    refine hlim.congr fun m ↦ ?_
    have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpow : (16 / 27 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcomb :
        ((2 * (2 * m)).choose (2 * m - ⌊((2 * m : ℕ) : ℝ) * (1 / 2)⌋₊) : ℝ) /
            (((2 * (2 * m)).choose (2 * m) : ℝ) *
              Real.exp (-largeDevRate (1 / 2) * ((2 * m : ℕ) : ℝ))) =
          ((Nat.factorial (2 * m) : ℝ) ^ 2 /
              ((Nat.factorial m : ℝ) * (Nat.factorial (3 * m) : ℝ))) /
            (16 / 27 : ℝ) ^ m := by
      rw [heven_floor, div_mul_eq_div_div, hchoose_even, hexp_even]
    rw [hcomb]
    field_simp [hsqrt3, hpow]
  have ht_odd : Filter.Tendsto
      (fun m : ℕ ↦ ((2 * (2 * m + 1)).choose
          (2 * m + 1 - ⌊((2 * m + 1 : ℕ) : ℝ) * (1 / 2)⌋₊) : ℝ) /
        (((2 * (2 * m + 1)).choose (2 * m + 1) : ℝ) *
          Real.exp (-largeDevRate (1 / 2) * ((2 * m + 1 : ℕ) : ℝ))))
      Filter.atTop (nhds 2) := by
    have hfac_lim : Filter.Tendsto (fun m : ℕ ↦ ((2 * m + 1 : ℝ) ^ 2 /
        ((m + 1 : ℝ) * (3 * m + 1 : ℝ)))) Filter.atTop (nhds (4 / 3)) := by
      have hratio : Filter.Tendsto (fun m : ℕ ↦
          ((2 : ℝ) + 1 / (m : ℝ)) ^ 2 / (((1 : ℝ) + 1 / (m : ℝ)) * ((3 : ℝ) + 1 / (m : ℝ))))
          Filter.atTop (nhds (4 / 3)) := by
        have hinv : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hlim := (((tendsto_const_nhds (x := (2 : ℝ))).add hinv).pow 2).div
          (((tendsto_const_nhds (x := (1 : ℝ))).add hinv).mul
            ((tendsto_const_nhds (x := (3 : ℝ))).add hinv)) (by norm_num)
        rw [show ((2 + (0 : ℝ)) ^ 2 / ((1 + 0) * (3 + 0)) : ℝ) = 4 / 3 by norm_num] at hlim
        exact hlim
      refine hratio.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
      field_simp [hm_ne]
    have hexp1 : Real.exp (-largeDevRate (1 / 2) * ((1 : ℕ) : ℝ)) = 4 / (3 * Real.sqrt 3) := by
      rw [exp_neg_largeDevRate_half_eq, pow_one, ← Real.sqrt_eq_rpow]
      have hsq : (4 / (3 * Real.sqrt 3)) ^ 2 = 16 / 27 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 / (3 * Real.sqrt 3)), hsq]
    have hprod := (hfac_lim.mul ht_even).div_const (4 / (3 * Real.sqrt 3))
    have htarget : ((4 / 3 : ℝ) * (2 / Real.sqrt 3)) / (4 / (3 * Real.sqrt 3)) = 2 := by
      have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsqrt3]
    rw [htarget] at hprod
    refine hprod.congr fun m ↦ ?_
    have h1 : ((4 * m + 2).choose (m + 1) : ℝ) *
        ((Nat.factorial (m + 1) : ℝ) * (Nat.factorial (3 * m + 1) : ℝ)) =
        (Nat.factorial (4 * m + 2) : ℝ) := by
      have hn : (4 * m + 2).choose (m + 1) * Nat.factorial (m + 1) * Nat.factorial (3 * m + 1) =
          Nat.factorial (4 * m + 2) := by
        simpa [show 4 * m + 2 - (m + 1) = 3 * m + 1 by omega] using
          Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 4 * m + 2 by omega)
      exact_mod_cast (mul_assoc _ _ _).symm.trans hn
    have h2 : ((4 * m + 2).choose (2 * m + 1) : ℝ) *
        (Nat.factorial (2 * m + 1) : ℝ) ^ 2 = (Nat.factorial (4 * m + 2) : ℝ) := by
      have hn : (4 * m + 2).choose (2 * m + 1) * Nat.factorial (2 * m + 1) *
            Nat.factorial (2 * m + 1) =
          Nat.factorial (4 * m + 2) := by
        simpa [show 4 * m + 2 - (2 * m + 1) = 2 * m + 1 by omega] using
          Nat.choose_mul_factorial_mul_factorial (show 2 * m + 1 ≤ 4 * m + 2 by omega)
      have hsq : (4 * m + 2).choose (2 * m + 1) * Nat.factorial (2 * m + 1) ^ 2 =
          Nat.factorial (4 * m + 2) := by
        rw [sq, ← mul_assoc]; exact hn
      exact_mod_cast hsq
    have hf1 : ((Nat.factorial (m + 1) : ℝ) * (Nat.factorial (3 * m + 1) : ℝ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hc2 : ((4 * m + 2).choose (2 * m + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : 2 * m + 1 ≤ 4 * m + 2)).ne'
    have hchoose_odd :
        ((4 * m + 2).choose (m + 1) : ℝ) / ((4 * m + 2).choose (2 * m + 1) : ℝ) =
          (Nat.factorial (2 * m + 1) : ℝ) ^ 2 /
            ((Nat.factorial (m + 1) : ℝ) * (Nat.factorial (3 * m + 1) : ℝ)) := by
      rw [div_eq_div_iff hc2 hf1]; linear_combination h1 - h2
    have heven_rewrite :
        ((2 * (2 * m)).choose (2 * m - ⌊((2 * m : ℕ) : ℝ) * (1 / 2)⌋₊) : ℝ) /
            (((2 * (2 * m)).choose (2 * m) : ℝ) *
              Real.exp (-largeDevRate (1 / 2) * ((2 * m : ℕ) : ℝ))) =
          ((Nat.factorial (2 * m) : ℝ) ^ 2 /
              ((Nat.factorial m : ℝ) * (Nat.factorial (3 * m) : ℝ))) /
            Real.exp (-largeDevRate (1 / 2) * ((2 * m : ℕ) : ℝ)) := by
      rw [heven_floor, div_mul_eq_div_div, hchoose_even]
    have hexp_split : Real.exp (-largeDevRate (1 / 2) * ((2 * m + 1 : ℕ) : ℝ)) =
        Real.exp (-largeDevRate (1 / 2) * ((2 * m : ℕ) : ℝ)) * (4 / (3 * Real.sqrt 3)) := by
      rw [← hexp1, ← Real.exp_add]; congr 1; push_cast; ring
    have hrhs_odd :
        ((2 * (2 * m + 1)).choose (2 * m + 1 - ⌊((2 * m + 1 : ℕ) : ℝ) * (1 / 2)⌋₊) : ℝ) /
            (((2 * (2 * m + 1)).choose (2 * m + 1) : ℝ) *
              Real.exp (-largeDevRate (1 / 2) * ((2 * m + 1 : ℕ) : ℝ))) =
          ((Nat.factorial (2 * m + 1) : ℝ) ^ 2 /
              ((Nat.factorial (m + 1) : ℝ) * (Nat.factorial (3 * m + 1) : ℝ))) /
            (Real.exp (-largeDevRate (1 / 2) * ((2 * m : ℕ) : ℝ)) * (4 / (3 * Real.sqrt 3))) := by
      rw [hodd_floor, div_mul_eq_div_div, show 2 * (2 * m + 1) = 4 * m + 2 by omega,
        show 2 * m + 1 - m = m + 1 by omega, hchoose_odd, hexp_split]
    rw [heven_rewrite, hrhs_odd]
    have hfac_rec :
        (Nat.factorial (2 * m + 1) : ℝ) ^ 2 /
            ((Nat.factorial (m + 1) : ℝ) * (Nat.factorial (3 * m + 1) : ℝ)) =
          ((2 * m + 1 : ℝ) ^ 2 / ((m + 1 : ℝ) * (3 * m + 1 : ℝ))) *
            ((Nat.factorial (2 * m) : ℝ) ^ 2 /
              ((Nat.factorial m : ℝ) * (Nat.factorial (3 * m) : ℝ))) := by
      rw [Nat.factorial_succ (2 * m), Nat.factorial_succ m, Nat.factorial_succ (3 * m)]
      push_cast
      have hf_m : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hf_3m : (Nat.factorial (3 * m) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h3m1 : 3 * (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hf_m, hf_3m, hm1, h3m1]
    rw [hfac_rec]
    have hexp_pos : Real.exp (-largeDevRate (1 / 2) * ((2 * m : ℕ) : ℝ)) ≠ 0 :=
      (Real.exp_pos _).ne'
    have h4 : (4 / (3 * Real.sqrt 3) : ℝ) ≠ 0 := by
      have : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; positivity
    field_simp [hexp_pos, h4]
  refine ⟨ht_even, ht_odd, fun c hc ↦ ?_⟩
  by_cases hc0 : c = 0
  · subst hc0
    simp only [zero_mul] at hc
    have hzero : ((fun n : ℕ ↦ ((2 * n).choose (n - ⌊(n : ℝ) * (1 / 2)⌋₊) : ℝ)) -
        fun _ : ℕ ↦ (0 : ℝ)) =ᶠ[Filter.atTop] (0 : ℕ → ℝ) := by
      simpa using hc.isLittleO
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hzero
    have h0 : ((2 * N).choose (N - ⌊(N : ℝ) * (1 / 2)⌋₊) : ℝ) = 0 := by
      simpa using hN N le_rfl
    have hpos : (0 : ℝ) < (2 * N).choose (N - ⌊(N : ℝ) * (1 / 2)⌋₊) := by
      exact_mod_cast Nat.choose_pos (by omega : N - ⌊(N : ℝ) * (1 / 2)⌋₊ ≤ 2 * N)
    exact absurd h0 hpos.ne'
  · have hne_v : ∀ n : ℕ, c * Real.exp (-largeDevRate (1 / 2) * (n : ℝ)) *
        ((2 * n).choose n : ℝ) ≠ 0 := fun n ↦ by
      have hcb : ((2 * n).choose n : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : n ≤ 2 * n)).ne'
      exact mul_ne_zero (mul_ne_zero hc0 (Real.exp_pos _).ne') hcb
    have ht1 : Filter.Tendsto (fun n : ℕ ↦ ((2 * n).choose (n - ⌊(n : ℝ) * (1 / 2)⌋₊) : ℝ) /
        (c * Real.exp (-largeDevRate (1 / 2) * (n : ℝ)) * ((2 * n).choose n : ℝ)))
        Filter.atTop (nhds 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one (Filter.Eventually.of_forall hne_v)).mp hc
    have htc : Filter.Tendsto (fun n : ℕ ↦ ((2 * n).choose (n - ⌊(n : ℝ) * (1 / 2)⌋₊) : ℝ) /
        (((2 * n).choose n : ℝ) * Real.exp (-largeDevRate (1 / 2) * (n : ℝ))))
        Filter.atTop (nhds c) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ ((2 * n).choose (n - ⌊(n : ℝ) * (1 / 2)⌋₊) : ℝ) /
          (((2 * n).choose n : ℝ) * Real.exp (-largeDevRate (1 / 2) * (n : ℝ))))
          Filter.atTop (nhds (c * 1)) := by
        refine (ht1.const_mul c).congr fun n ↦ ?_
        have hcb : ((2 * n).choose n : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : n ≤ 2 * n)).ne'
        have hexp : Real.exp (-largeDevRate (1 / 2) * (n : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hc0, hcb, hexp]
      rwa [mul_one] at h1
    have hce : c = 2 / Real.sqrt 3 :=
      tendsto_nhds_unique (htc.comp (Filter.tendsto_atTop_atTop.mpr
        fun b ↦ ⟨b, fun _ hm ↦ by omega⟩)) ht_even
    have hco : c = 2 :=
      tendsto_nhds_unique (htc.comp (Filter.tendsto_atTop_atTop.mpr
        fun b ↦ ⟨b, fun _ hm ↦ by omega⟩)) ht_odd
    have hsq : Real.sqrt 3 = 1 := by
      have heq : 2 / Real.sqrt 3 = 2 := hce.symm.trans hco
      have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [div_eq_iff hsqrt3] at heq; linarith
    have hsq3 := congrArg (fun x : ℝ ↦ x ^ 2) hsq
    rw [Real.sq_sqrt (by norm_num), one_pow] at hsq3
    norm_num at hsq3

end LargeDeviationRate

/-! ### Non-vacuity check on non-commuting `2 × 2` complex matrices -/

section NonVacuity

/-- Concrete intended-domain non-vacuity check on non-commuting `2 × 2` complex matrices
`A = Matrix.single 0 1 1` and `B = Matrix.single 0 0 1`: verifies `A * B ≠ B * A` together with
joint satisfiability of `Thm:Continuity`, `Thm:Main`, and almost-sure convergence. -/
theorem nonvacuity_matrix_fin_two_noncommuting :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
    A * B ≠ B * A ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          (#{w : BalancedWord2 n |
            (open scoped Matrix.Norms.Operator in
            ‖wordExpProd A B w - NormedSpace.exp (A + B)‖) <
              Real.sqrt (Real.log n / n)} : ℝ) /
            ((2 * n).choose n : ℝ))
        Filter.atTop (nhds 1) ∧
      (∀ᵐ w ∂productWordMeasure2,
        Filter.Tendsto (fun n : ℕ ↦ wordExpProd A B (w n))
          Filter.atTop (nhds (NormedSpace.exp (A + B)))) := by
  intro A B
  refine ⟨?_, ?_, ae_tendsto_matrix_wordExpProd A B⟩
  · intro hcomm
    have h0 : (A * B) 0 1 = 0 := by simp [A, B]
    have h1 : (B * A) 0 1 = 1 := by simp [A, B]
    have heq := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hcomm
    rw [h0, h1] at heq
    exact zero_ne_one heq
  · exact tendsto_proportion_matrix_operator_wordExpProd_lt_sqrt_log_div A B

end NonVacuity

end Papers.arxiv_2207_00613
