module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Engsig, Qingjie Yang,
   "Generalization of Higher Order Methods for Fast Iterative Matrix Inversion Suitable for GPU
   Acceleration", arXiv:2212.02406 (v3), https://arxiv.org/abs/2212.02406. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02406.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Optimal Inception Depth and Computational Complexity

This module formalizes the continuous and discrete optimality analysis for the Nested Neumann
inception depth `L`, together with the operation-count identities and complexity comparisons
between Nested Neumann, stored dense factorized Neumann series, memory-free sparse factorized
Neumann series, and unfactorized Neumann series.

## Main declarations

- `nnOrderBudget`: effective Neumann truncation order `(L + 1) ^ (K / (L + 1)) - 1` achievable
  under a fixed `K * N^3` matrix-multiplication budget.
- `hasDerivAt_nnOrderBudget`, `deriv_nnOrderBudget_eq_zero_iff`: derivative of `nnOrderBudget`
  with respect to `L` and characterization of the unique stationary point `L = Real.exp 1 - 1`.
- `nnOrderBudget_strictMonoOn`, `nnOrderBudget_strictAntiOn`, `nnOrderBudget_le_exp_sub_one`:
  strict unimodality and global maximum at `L = Real.exp 1 - 1`.
- `nnOrderBudget_one_lt_two`, `three_pow_succ_gt_succ_cube`, `isStrictMaxOn_nnOrderBudget_two`:
  discrete optimality proving `L = 2` (third-order Chebyshev iteration) strictly maximizes
  `nnOrderBudget K L` over all positive integers `L ≥ 1`.
- `sum_range_eq_mul_pred_div_two`, `sparseFactorizedNSMatMuls_eq_sum`,
  `denseNNMatMuls_lt_unfactorized`, `denseFactorizedNSOps_lt_unfactorized`,
  `sparseFactorizedNSMatMuls_lt_unfactorized`, `sparseFactorizedNSOps_lt_unfactorized`,
  `pow_fourteen_addition_chain`: operation-count identities, complexity comparisons against
  unfactorized Neumann series, and the squaring/doubling addition chain for `a ^ 14`.

## Source correspondence

- `nestedNeumann.tex` (`arXiv:2212.02406v3`):
  - `Corollary 2` (lines 140–148) & `6. Proof: Optimal Inception Depth` (Eqs. (47)–(50),
    lines 549–578): `nnOrderBudget`, `hasDerivAt_nnOrderBudget`,
    `deriv_nnOrderBudget_eq_zero_iff`, `nnOrderBudget_strictMonoOn`,
    `nnOrderBudget_strictAntiOn`, `nnOrderBudget_le_exp_sub_one`, `nnOrderBudget_one_lt_two`,
    `three_pow_succ_gt_succ_cube`, `nnOrderBudget_lt_two_of_three_le`,
    `isStrictMaxOn_nnOrderBudget_two`.
  - `Corollary 6` (Eqs. (22)–(24),
    lines 209–225) & `8. Demonstration` (lines 597–618): `sum_range_eq_mul_pred_div_two`,
    `sparseFactorizedNSMatMuls_eq_sum`, `denseNNMatMuls_lt_unfactorized`,
    `denseFactorizedNSOps_lt_unfactorized`, `sparseFactorizedNSMatMuls_lt_unfactorized`,
    `sparseFactorizedNSOps_lt_unfactorized`, `pow_fourteen_addition_chain`.
-/

public section

namespace Papers.arxiv_2212_02406

/-! ### Continuous optimal inception depth -/

/-- Effective Neumann truncation order `(L + 1) ^ (K / (L + 1)) - 1` achieved by `i = K / (L + 1)`
nested iterations of inception depth `L` under a fixed `K * N^3` multiplication budget. -/
noncomputable def nnOrderBudget (K L : ℝ) : ℝ :=
  (L + 1) ^ (K / (L + 1)) - 1

/-- Definitional expansion of `nnOrderBudget`. -/
theorem nnOrderBudget_def (K L : ℝ) :
    nnOrderBudget K L = (L + 1) ^ (K / (L + 1)) - 1 := by rfl

/-- Derivative of `nnOrderBudget K` with respect to the continuous inception depth `L > -1`. -/
theorem hasDerivAt_nnOrderBudget {K L : ℝ} (hL : -1 < L) :
    HasDerivAt (nnOrderBudget K)
      (K * (L + 1) ^ (K / (L + 1) - 2) * (1 - Real.log (L + 1))) L := by
  have hL1 : 0 < L + 1 := by linarith
  have hL1_ne : L + 1 ≠ 0 := hL1.ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 L := (hasDerivAt_id L).add_const 1
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x + 1)) (1 / (L + 1)) L :=
    h1.log hL1_ne
  have hnum : HasDerivAt (fun x : ℝ ↦ K * Real.log (x + 1)) (K * (1 / (L + 1))) L :=
    hlog.const_mul K
  have hquot : HasDerivAt (fun x : ℝ ↦ K * Real.log (x + 1) / (x + 1))
      ((K * (1 / (L + 1)) * (L + 1) - K * Real.log (L + 1) * 1) / (L + 1) ^ 2) L :=
    hnum.div h1 hL1_ne
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (K * Real.log (x + 1) / (x + 1)) - 1)
      (Real.exp (K * Real.log (L + 1) / (L + 1)) *
        ((K * (1 / (L + 1)) * (L + 1) - K * Real.log (L + 1) * 1) / (L + 1) ^ 2)) L :=
    (hquot.exp).sub_const 1
  have hev : nnOrderBudget K =ᶠ[nhds L]
      fun x : ℝ ↦ Real.exp (K * Real.log (x + 1) / (x + 1)) - 1 := by
    filter_upwards [Ioi_mem_nhds hL] with x (hx : -1 < x)
    have hx1 : 0 < x + 1 := by linarith
    rw [nnOrderBudget_def, Real.rpow_def_of_pos hx1]
    congr 2
    ring
  have hderiv := hexp.congr_of_eventuallyEq hev
  convert hderiv using 1
  rw [Real.rpow_sub hL1, Real.rpow_def_of_pos hL1]
  have hmul : Real.log (L + 1) * (K / (L + 1)) = K * Real.log (L + 1) / (L + 1) := by ring
  rw [hmul]
  field_simp
  norm_cast

/-- For `K > 0` and `L > -1`, the derivative of `nnOrderBudget K` vanishes if and only if
`L = Real.exp 1 - 1`. -/
theorem deriv_nnOrderBudget_eq_zero_iff {K L : ℝ} (hK : 0 < K) (hL : -1 < L) :
    K * (L + 1) ^ (K / (L + 1) - 2) * (1 - Real.log (L + 1)) = 0 ↔ L = Real.exp 1 - 1 := by
  have hL1 : 0 < L + 1 := by linarith
  have hpow : 0 < (L + 1) ^ (K / (L + 1) - 2) := Real.rpow_pos_of_pos hL1 _
  have hpref : K * (L + 1) ^ (K / (L + 1) - 2) ≠ 0 := (mul_pos hK hpow).ne'
  rw [mul_eq_zero, or_iff_right hpref, sub_eq_zero, eq_comm]
  constructor
  · intro hlog
    have hexp : Real.exp (Real.log (L + 1)) = Real.exp 1 := congrArg Real.exp hlog
    rw [Real.exp_log hL1] at hexp
    linarith
  · intro hLe
    have hL1e : L + 1 = Real.exp 1 := by linarith
    rw [hL1e, Real.log_exp]

/-- For `K > 0`, `nnOrderBudget K` is strictly increasing on `(-1, Real.exp 1 - 1]`. -/
theorem nnOrderBudget_strictMonoOn {K : ℝ} (hK : 0 < K) :
    StrictMonoOn (nnOrderBudget K) (Set.Ioc (-1 : ℝ) (Real.exp 1 - 1)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc (-1 : ℝ) (Real.exp 1 - 1))
  · intro x hx
    exact (hasDerivAt_nnOrderBudget hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hx1 : 0 < x + 1 := by linarith [hx.1]
    have hx2 : x + 1 < Real.exp 1 := by linarith [hx.2]
    have hlog : Real.log (x + 1) < 1 := by
      calc
        Real.log (x + 1) < Real.log (Real.exp 1) := Real.log_lt_log hx1 hx2
        _ = 1 := Real.log_exp 1
    rw [(hasDerivAt_nnOrderBudget hx.1).deriv]
    have hpow : 0 < (x + 1) ^ (K / (x + 1) - 2) := Real.rpow_pos_of_pos hx1 _
    have hsub : 0 < 1 - Real.log (x + 1) := sub_pos.mpr hlog
    positivity

/-- For `K > 0`, `nnOrderBudget K` is strictly decreasing on `[Real.exp 1 - 1, ∞)`. -/
theorem nnOrderBudget_strictAntiOn {K : ℝ} (hK : 0 < K) :
    StrictAntiOn (nnOrderBudget K) (Set.Ici (Real.exp 1 - 1)) := by
  have he : -1 < Real.exp 1 - 1 := by linarith [Real.exp_pos 1]
  apply strictAntiOn_of_deriv_neg (convex_Ici (Real.exp 1 - 1))
  · intro x hx
    have hx_gt : -1 < x := lt_of_lt_of_le he hx
    exact (hasDerivAt_nnOrderBudget hx_gt).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hx_gt : -1 < x := lt_trans he hx
    have hx1 : 0 < x + 1 := by linarith
    have hx2 : Real.exp 1 < x + 1 := by linarith
    have hlog : 1 < Real.log (x + 1) := by
      calc
        1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (x + 1) := Real.log_lt_log (Real.exp_pos 1) hx2
    rw [(hasDerivAt_nnOrderBudget hx_gt).deriv]
    have hpow : 0 < (x + 1) ^ (K / (x + 1) - 2) := Real.rpow_pos_of_pos hx1 _
    have hsub : 1 - Real.log (x + 1) < 0 := sub_neg.mpr hlog
    exact mul_neg_of_pos_of_neg (mul_pos hK hpow) hsub

/-- Strict global optimality of `L = Real.exp 1 - 1` among all `L > -1` with `L ≠ Real.exp 1 - 1`.
-/
theorem nnOrderBudget_lt_exp_sub_one {K L : ℝ} (hK : 0 < K) (hL : -1 < L)
    (hL_ne : L ≠ Real.exp 1 - 1) :
    nnOrderBudget K L < nnOrderBudget K (Real.exp 1 - 1) := by
  have he : -1 < Real.exp 1 - 1 := by linarith [Real.exp_pos 1]
  rcases lt_or_gt_of_ne hL_ne with hlt | hgt
  · exact nnOrderBudget_strictMonoOn hK ⟨hL, hlt.le⟩ ⟨he, le_rfl⟩ hlt
  · exact nnOrderBudget_strictAntiOn hK le_rfl hgt.le hgt

/-- Global optimality of the continuous inception depth `L = Real.exp 1 - 1` over all `L > -1`. -/
theorem nnOrderBudget_le_exp_sub_one {K L : ℝ} (hK : 0 < K) (hL : -1 < L) :
    nnOrderBudget K L ≤ nnOrderBudget K (Real.exp 1 - 1) := by
  rcases eq_or_ne L (Real.exp 1 - 1) with rfl | hne
  · exact le_rfl
  · exact (nnOrderBudget_lt_exp_sub_one hK hL hne).le

/-! ### Discrete optimal integer inception depth -/

/-- For any positive budget `K > 0`, depth `L = 2` (third-order Chebyshev iteration) strictly
outperforms depth `L = 1` (second-order Newton iteration), reflecting `2^3 < 3^2`. -/
theorem nnOrderBudget_one_lt_two {K : ℝ} (hK : 0 < K) :
    nnOrderBudget K 1 < nnOrderBudget K 2 := by
  rw [nnOrderBudget_def, nnOrderBudget_def]
  have h1 : ((1 : ℝ) + 1) ^ (K / ((1 : ℝ) + 1)) = (8 : ℝ) ^ (K / 6) := by
    have h2 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h2, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have h2 : ((2 : ℝ) + 1) ^ (K / ((2 : ℝ) + 1)) = (9 : ℝ) ^ (K / 6) := by
    have h3 : (2 : ℝ) + 1 = 3 := by norm_num
    rw [h3, show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [h1, h2]
  have hp : 0 < K / 6 := by positivity
  have hlt : (8 : ℝ) ^ (K / 6) < (9 : ℝ) ^ (K / 6) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) hp
  linarith

/-- Exponential domination `(L + 1) ^ 3 < 3 ^ (L + 1)` for every natural number `L ≥ 3`. -/
theorem three_pow_succ_gt_succ_cube (L : ℕ) (hL : 3 ≤ L) :
    (L + 1) ^ 3 < 3 ^ (L + 1) := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    have hstep : (3 + k + 1 + 1) ^ 3 < 3 * (3 + k + 1) ^ 3 := by
      have hk2 : 0 ≤ k ^ 2 := Nat.zero_le _
      have hk3 : 0 ≤ k ^ 3 := Nat.zero_le _
      have hexp1 : (3 + k + 1 + 1) ^ 3 = 125 + 75 * k + 15 * k ^ 2 + k ^ 3 := by ring
      have hexp2 : 3 * (3 + k + 1) ^ 3 = 192 + 144 * k + 36 * k ^ 2 + 3 * k ^ 3 := by ring
      omega
    calc
      (3 + k + 1 + 1) ^ 3 < 3 * (3 + k + 1) ^ 3 := hstep
      _ < 3 * 3 ^ (3 + k + 1) := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 3 ^ (3 + k + 1 + 1) := by ring

/-- For any positive budget `K > 0` and integer depth `L ≥ 3`, `nnOrderBudget K L` is strictly
smaller than `nnOrderBudget K 2`. -/
theorem nnOrderBudget_lt_two_of_three_le {K : ℝ} (hK : 0 < K) {L : ℕ} (hL : 3 ≤ L) :
    nnOrderBudget K L < nnOrderBudget K 2 := by
  rw [nnOrderBudget_def, nnOrderBudget_def]
  have hnat : ((L : ℝ) + 1) ^ 3 < (3 : ℝ) ^ (L + 1) := by
    exact_mod_cast three_pow_succ_gt_succ_cube L hL
  have hL_pos : 0 < (L : ℝ) + 1 := by positivity
  have hp : 0 < K / (3 * ((L : ℝ) + 1)) := by positivity
  have hrpow := Real.rpow_lt_rpow (by positivity) hnat hp
  have hlhs : (((L : ℝ) + 1) ^ 3) ^ (K / (3 * ((L : ℝ) + 1))) =
      ((L : ℝ) + 1) ^ (K / ((L : ℝ) + 1)) := by
    rw [← Real.rpow_natCast ((L : ℝ) + 1) 3, ← Real.rpow_mul hL_pos.le]
    congr 1
    push_cast
    field_simp
  have hrhs : ((3 : ℝ) ^ (L + 1)) ^ (K / (3 * ((L : ℝ) + 1))) =
      ((2 : ℝ) + 1) ^ (K / ((2 : ℝ) + 1)) := by
    have h23 : (2 : ℝ) + 1 = 3 := by norm_num
    rw [h23, ← Real.rpow_natCast (3 : ℝ) (L + 1), ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    field_simp
  rw [hlhs, hrhs] at hrpow
  linarith

/-- Discrete global optimality of `L = 2`: among all positive integers `L ≥ 1` with `L ≠ 2`,
depth `L = 2` strictly maximizes `nnOrderBudget K L` for every `K > 0`. -/
theorem isStrictMaxOn_nnOrderBudget_two {K : ℝ} (hK : 0 < K) {L : ℕ}
    (hL1 : 1 ≤ L) (hL2 : L ≠ 2) :
    nnOrderBudget K L < nnOrderBudget K 2 := by
  have hcases : L = 1 ∨ 3 ≤ L := by omega
  rcases hcases with rfl | hL3
  · rw [Nat.cast_one]
    exact nnOrderBudget_one_lt_two hK
  · exact nnOrderBudget_lt_two_of_three_le hK hL3

/-! ### Operation counts and complexity comparisons -/

/-- Arithmetic-progression sum `∑_{k=0}^{s-1} k = s * (s - 1) / 2`. -/
theorem sum_range_eq_mul_pred_div_two (s : ℕ) :
    ∑ k ∈ Finset.range s, k = s * (s - 1) / 2 :=
  Finset.sum_range_id s

/-- For `s ≥ 1` binary squaring stages, the memory-free sparse factorized Neumann series
matrix-multiplication count decomposes as `1 + s + ∑_{k=0}^{s-1} k`. -/
theorem sparseFactorizedNSMatMuls_eq_sum (s : ℕ) (hs : 1 ≤ s) :
    sparseFactorizedNSMatMuls s = 1 + s + ∑ k ∈ Finset.range s, k := by
  rw [sparseFactorizedNSMatMuls_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
    sum_range_eq_mul_pred_div_two]

/-- For positive inception depth `L ≥ 1`, `denseNNMatMuls i L` simplifies to `i * (L + 1)`. -/
theorem denseNNMatMuls_of_pos {i L : ℕ} (hL : 1 ≤ L) :
    denseNNMatMuls i L = i * (L + 1) := by
  rw [denseNNMatMuls_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- For positive inception depth `L ≥ 1`, the scalar operation count `denseNNOps N i L` factors
as `denseNNMatMuls i L * (N ^ 3 + N ^ 2)`. -/
theorem denseNNOps_eq_matMuls {N i L : ℕ} (hL : 1 ≤ L) :
    denseNNOps N i L = denseNNMatMuls i L * (N ^ 3 + N ^ 2) := by
  rw [denseNNOps_def, denseNNMatMuls_of_pos hL]
  ring

/-- Exponential versus linear matrix-multiplication complexity: for any positive depth `L ≥ 1`
and `i ≥ 3` nests, `denseNNMatMuls i L` is strictly smaller than the unfactorized Neumann
series order `(L + 1) ^ i - 1`. -/
theorem denseNNMatMuls_lt_unfactorized {i L : ℕ} (hL : 1 ≤ L) (hi : 3 ≤ i) :
    denseNNMatMuls i L < (L + 1) ^ i - 1 := by
  rw [denseNNMatMuls_of_pos hL]
  induction i, hi using Nat.le_induction with
  | base =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
    have hm2 : 0 ≤ m ^ 2 := Nat.zero_le _
    have hm3 : 0 ≤ m ^ 3 := Nat.zero_le _
    have hexp : (1 + m + 1) ^ 3 = 8 + 12 * m + 6 * m ^ 2 + m ^ 3 := by ring
    omega
  | succ d hd ih =>
    have hbase : 2 ≤ L + 1 := by omega
    have hpow : 4 ≤ (L + 1) ^ d := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left hbase 2
        _ ≤ (L + 1) ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    have hle1 : L + 1 ≤ (L + 1) ^ d := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ L + 1) (by omega : 1 ≤ d)
    have hmul : 2 * (L + 1) ^ d ≤ (L + 1) * (L + 1) ^ d :=
      Nat.mul_le_mul_right _ hbase
    have hstep : (L + 1) ^ (d + 1) = (L + 1) * (L + 1) ^ d := by ring
    have hlin : (d + 1) * (L + 1) = d * (L + 1) + (L + 1) := by ring
    omega

/-- Linear versus exponential bound `2 * s < 2 ^ s - 1` for all `s ≥ 3`. -/
theorem two_mul_lt_two_pow_sub_one {s : ℕ} (hs : 3 ≤ s) :
    2 * s < 2 ^ s - 1 := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have hpow : 4 ≤ 2 ^ d := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hstep : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    omega

/-- Stored dense factorized Neumann series (`s ≥ 3` factors, order `2 ^ s - 1`) requires strictly
fewer scalar operations than evaluating the unfactorized `(2 ^ s - 1)`-term Neumann series. -/
theorem denseFactorizedNSOps_lt_unfactorized {N s : ℕ} (hN : 1 ≤ N) (hs : 3 ≤ s) :
    denseFactorizedNSOps N s < (2 ^ s - 1) * N ^ 3 + (2 ^ s - 1) * N ^ 2 := by
  rw [denseFactorizedNSOps_def]
  have h1 : 2 * s < 2 ^ s - 1 := two_mul_lt_two_pow_sub_one hs
  have h2 : s + 1 ≤ 2 ^ s - 1 := by omega
  have hN3 : 0 < N ^ 3 := Nat.pow_pos hN
  have hlt : 2 * s * N ^ 3 < (2 ^ s - 1) * N ^ 3 := Nat.mul_lt_mul_of_pos_right h1 hN3
  have hle : (s + 1) * N ^ 2 ≤ (2 ^ s - 1) * N ^ 2 := Nat.mul_le_mul_right _ h2
  omega

/-- Memory-free sparse factorized Neumann series (`s ≥ 4` squaring stages, order `2 ^ s - 1`)
requires strictly fewer matrix multiplications than the unfactorized Neumann series. -/
theorem sparseFactorizedNSMatMuls_lt_unfactorized {s : ℕ} (hs : 4 ≤ s) :
    sparseFactorizedNSMatMuls s < 2 ^ s - 1 := by
  induction s, hs using Nat.le_induction with
  | base =>
    rw [sparseFactorizedNSMatMuls_def]
    norm_num
  | succ d hd ih =>
    rw [sparseFactorizedNSMatMuls_def, ite_eq_right_iff.mpr (fun h ↦ by omega)] at ih ⊢
    have hdiv : (d + 1) * d / 2 = d * (d - 1) / 2 + d := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
      have h1 : (4 + m + 1) * (4 + m) = (4 + m) * (4 + m - 1) + 2 * (4 + m) := by
        have hsub : 4 + m - 1 = 3 + m := by omega
        rw [hsub]
        ring
      omega
    have hpow : d + 1 ≤ 2 ^ d := by
      have h1 : 2 * d < 2 ^ d - 1 := two_mul_lt_two_pow_sub_one (by omega)
      omega
    have hstep : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have hsub : d + 1 - 1 = d := Nat.add_sub_cancel d 1
    rw [hsub, hdiv]
    omega

/-- Memory-free sparse factorized Neumann series (`s ≥ 4` squaring stages, order `2 ^ s - 1`)
requires strictly fewer scalar operations than evaluating the unfactorized `(2 ^ s - 1)`-term
Neumann series. -/
theorem sparseFactorizedNSOps_lt_unfactorized {N s : ℕ} (hN : 1 ≤ N) (hs : 4 ≤ s) :
    sparseFactorizedNSOps N s < (2 ^ s - 1) * N ^ 3 + (2 ^ s - 1) * N ^ 2 := by
  rw [sparseFactorizedNSOps_def]
  have h1 : sparseFactorizedNSMatMuls s < 2 ^ s - 1 := sparseFactorizedNSMatMuls_lt_unfactorized hs
  have h2 : s + 1 ≤ 2 ^ s - 1 := by
    have hlin : 2 * s < 2 ^ s - 1 := two_mul_lt_two_pow_sub_one (by omega)
    omega
  have hN3 : 0 < N ^ 3 := Nat.pow_pos hN
  have hlt : sparseFactorizedNSMatMuls s * N ^ 3 < (2 ^ s - 1) * N ^ 3 :=
    Nat.mul_lt_mul_of_pos_right h1 hN3
  have hle : (s + 1) * N ^ 2 ≤ (2 ^ s - 1) * N ^ 2 := Nat.mul_le_mul_right _ h2
  omega

/-- Binary squaring-and-doubling addition chain computing `a ^ 14` in five multiplications
(`a → a^2 → a^3 → a^6 → a^7 → a^14`) for any monoid element `a`. -/
theorem pow_fourteen_addition_chain {M : Type*} [Monoid M] (a : M) :
    let a2 := a * a
    let a3 := a2 * a
    let a6 := a3 * a3
    let a7 := a6 * a
    let a14 := a7 * a7
    a14 = a ^ 14 := by
  dsimp only
  calc
    (((a * a * a) * (a * a * a)) * a) * (((a * a * a) * (a * a * a)) * a)
      = ((a ^ 3 * a ^ 3) * a) * ((a ^ 3 * a ^ 3) * a) := by
        rw [← pow_two a, ← pow_succ a 2]
    _ = a ^ 7 * a ^ 7 := by
        rw [← pow_add a 3 3, ← pow_succ a 6]
    _ = a ^ 14 := by
        rw [← pow_add a 7 7]

end Papers.arxiv_2212_02406
