module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitri Martila, Stefan Groote, "Evaluation
   of the Gauss integral", arXiv:2202.12394 (v2), https://arxiv.org/abs/2202.12394, DOI:
   https://doi.org/10.3390/stats5020032. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12394.Defs
import Papers.arxiv_2202_12394.OctagonProcedure
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Order.Interval.Finset.Nat

/-!
# Sections 5 and 6 (Part I): Half-Step Construction, Uniform Partitions, and Exact Node System

Formalizes Section 5 (`gauss.tex` lines 229–333) of Dmitri Martila and Stefan Groote,
*Evaluation of the Gauss integral* (`arXiv:2202.12394v2`, *Stats* 2022, 5(2), 538–545), under
standard Lean axioms:

- Half-step 3-parameter formula (`gaussApproxHalfStepSq_eq_avg`, `gaussApprox4_same_first`,
  `gaussApprox_four`), uniform partition monotonicity and bounds (`partitionKMin_lt_partitionKMax`,
  `one_le_partitionKMin`, `partitionKMax_le_sqrt_two`, `partitionKMax_self`, `binaryUpperK_last`),
  exact $N = 2, 4$ angle identities (`cos_pi_div_sixteen_sq`, `cos_three_pi_div_sixteen_sq`,
  `partitionKMax_two_one_eq`, `partitionKMin_four_three_eq`, `partitionKMax_four_chain`), and
  interval membership (`halfStep_params_mem_intervals`, `section5_four_params_mem_intervals`).
- Exact node equation system $Q(1) = Q(\sqrt{2}) = Q(2) = 0$ (`nodeResidualQ_eq_zero_iff`,
  `exp_neg_sq_div_two_of_nodeResidualQ_one_eq_zero`, `sq_eq_of_nodeResidualQ_one_eq_zero`,
  `nodeResidualQ_sqrt_two_elimination`, `nodeResidualQ_quadratic_in_exp_k3`), existence of the two
  positive quadratic roots $v_- < v_+$ with rejection of the spurious branch $\tilde{k}_3 < 1$
  (`nodeEquation_branches_and_spurious_rejection`), and existence of an exact solution
  $(k_2, k_3, k_4)$ inside the Section 5 half-step intervals
  (`exists_nodeResidualQ_solution_mem_intervals`).
- Shared polar geometry and general $N$-square iterated construction helpers reused by
  `Papers.«arxiv-2202.12394».IteratedSquares`.
-/

public section

namespace Papers.arxiv_2202_12394

open MeasureTheory ProbabilityTheory Real Set
open scoped Real NNReal

/-! ### Section 5: Half-step 3-parameter approximation and uniform partition properties -/

/-- Double application of the inclusion-exclusion averaging rule Eq. (14) yields the squared
half-step 3-parameter formula (`gauss.tex` Eq. (23), lines 268–273). -/
theorem gaussApproxHalfStepSq_eq_avg {k₂ k₃ k₄ t : ℝ} :
    ((1 - Real.exp (-k₂ ^ 2 * t ^ 2 / 2)) +
      ((1 - Real.exp (-k₃ ^ 2 * t ^ 2 / 2)) +
        (1 - Real.exp (-k₄ ^ 2 * t ^ 2 / 2))) / 2) / 2 =
      gaussApproxHalfStepSq k₂ k₃ k₄ t := by
  rw [gaussApproxHalfStepSq_def]; ring

/-- When $k_1 = k_2$, the 4-exponential formula `gaussApprox4` degenerates to `gaussApproxHalfStep`
(`gauss.tex` lines 242–246 and Appendix A, lines 381–384). -/
theorem gaussApprox4_same_first (k₂ k₃ k₄ t : ℝ) :
    gaussApprox4 k₂ k₂ k₃ k₄ t = gaussApproxHalfStep k₂ k₃ k₄ t := by
  rw [gaussApprox4_def, gaussApproxHalfStep_def, gaussApproxHalfStepSq_def]
  congr 1; ring

/-- The general $N$-exponential approximation `gaussApprox` for $N = 4$ coincides with
`gaussApprox4` (`gauss.tex` Section 5, lines 281–322). -/
theorem gaussApprox_four (k : ℕ → ℝ) (t : ℝ) :
    gaussApprox 4 k t = gaussApprox4 (k 1) (k 2) (k 3) (k 4) t := by
  rw [gaussApprox_def, gaussApproxSq_def, gaussApprox4_def]
  congr 1
  rw [show (Finset.Icc 1 4 : Finset ℕ) = insert 1 (insert 2 (insert 3 {4})) by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; ring

private theorem angle_partitionKMax_nonneg (N n : ℕ) :
    0 ≤ Real.pi * (n : ℝ) / (4 * (N : ℝ)) := by positivity

/-- Upper bound $\pi n / (4 N) \le \pi / 4$ for $N > 0$ and $n \le N$. -/
theorem angle_partitionKMax_le_pi_div_four {N n : ℕ} (hN : 0 < N) (hnN : n ≤ N) :
    Real.pi * (n : ℝ) / (4 * (N : ℝ)) ≤ Real.pi / 4 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hn_le : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hnN
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]

/-- Positivity of $\cos(\pi n / (4 N))$ for $N > 0$ and $n \le N$. -/
theorem cos_angle_partitionKMax_pos {N n : ℕ} (hN : 0 < N) (hnN : n ≤ N) :
    0 < Real.cos (Real.pi * (n : ℝ) / (4 * (N : ℝ))) := by
  apply Real.cos_pos_of_mem_Ioo
  have h0 := angle_partitionKMax_nonneg N n
  have h1 := angle_partitionKMax_le_pi_div_four hN hnN
  constructor <;> linarith [Real.pi_pos]

/-- Strict inequality $k_n^{\min}(N) < k_n^{\max}(N)$ for $1 \le n \le N$ (`gauss.tex` Eq. (25)). -/
theorem partitionKMin_lt_partitionKMax {N n : ℕ} (hN : 0 < N) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    partitionKMin N n < partitionKMax N n := by
  rw [partitionKMin_def, partitionKMax_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [inv_lt_inv₀ (cos_angle_partitionKMax_pos hN (Nat.sub_le n 1 |>.trans hnN))
    (cos_angle_partitionKMax_pos hN hnN)]
  apply Real.strictAntiOn_cos
  · refine ⟨angle_partitionKMax_nonneg N (n - 1), ?_⟩
    linarith [angle_partitionKMax_le_pi_div_four hN (Nat.sub_le n 1 |>.trans hnN), Real.pi_pos]
  · refine ⟨angle_partitionKMax_nonneg N n, ?_⟩
    linarith [angle_partitionKMax_le_pi_div_four hN hnN, Real.pi_pos]
  · have hlt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by
      exact_mod_cast Nat.sub_lt (Nat.one_le_iff_ne_zero.mp hn1 |> Nat.pos_of_ne_zero) zero_lt_one
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt Real.pi_pos) (by positivity)

/-- Every lower partition bound satisfies $1 \le k_n^{\min}(N)$ for $n \le N$ (`gauss.tex`
Eqs. (24)–(25), line 316). -/
theorem one_le_partitionKMin {N n : ℕ} (hN : 0 < N) (hnN : n ≤ N) :
    1 ≤ partitionKMin N n := by
  rw [partitionKMin_def, le_inv_comm₀ zero_lt_one
    (cos_angle_partitionKMax_pos hN (Nat.sub_le n 1 |>.trans hnN)), inv_one]
  exact Real.cos_le_one _

/-- Every upper partition bound satisfies $k_n^{\max}(N) \le \sqrt{2}$ for $n \le N$ (`gauss.tex`
Eqs. (21), (24)–(25)). -/
theorem partitionKMax_le_sqrt_two {N n : ℕ} (hN : 0 < N) (hnN : n ≤ N) :
    partitionKMax N n ≤ Real.sqrt 2 := by
  rw [partitionKMax_def]
  have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi * (n : ℝ) / (4 * (N : ℝ))) := by
    apply Real.strictAntiOn_cos.antitoneOn
    · exact ⟨angle_partitionKMax_nonneg N n,
        (angle_partitionKMax_le_pi_div_four hN hnN).trans (by linarith [Real.pi_pos])⟩
    · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
    · exact angle_partitionKMax_le_pi_div_four hN hnN
  have hcos_pi_four_pos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hsqrt : (Real.cos (Real.pi / 4))⁻¹ = Real.sqrt 2 := by
    rw [Real.cos_pi_div_four, inv_div]
    exact div_eq_of_eq_mul (by positivity) ((Real.sq_sqrt zero_le_two).symm.trans (sq _))
  exact (inv_anti₀ hcos_pi_four_pos hcos_ge).trans_eq hsqrt

/-- The last upper partition bound equals $\sqrt{2}$: $k_N^{\max}(N) = 1 / \cos(\pi / 4) = \sqrt{2}$
(`gauss.tex` Eq. (21)). -/
theorem partitionKMax_self {N : ℕ} (hN : 0 < N) :
    partitionKMax N N = Real.sqrt 2 := by
  rw [partitionKMax_def, mul_div_mul_right Real.pi 4 (Nat.cast_ne_zero.mpr hN.ne'),
    Real.cos_pi_div_four, inv_div]
  exact div_eq_of_eq_mul (by positivity) ((Real.sq_sqrt zero_le_two).symm.trans (sq _))

/-- For the binary partition $N = 2^p$, the last upper boundary parameter is
$k_{2^p}^{\max}(2^p) = \sqrt{2}$ (`gauss.tex` line 287). -/
@[simp]
theorem binaryUpperK_last (p : ℕ) : binaryUpperK p (2 ^ p) = Real.sqrt 2 := by
  rw [binaryUpperK_def]; exact partitionKMax_self (by positivity)

/-- Exact half-step boundary $k_1^{\max}(2) = 1 / \cos(\pi / 8)$ (`gauss.tex` line 249). -/
theorem partitionKMax_two_one_eq : partitionKMax 2 1 = (Real.cos (Real.pi / 8))⁻¹ := by
  rw [partitionKMax_def]; congr 2; push_cast; ring

/-- Exact $N = 4$ lower boundary $k_3^{\min}(4) = 1 / \cos(\pi / 8)$
(`gauss.tex` lines 253, 282). -/
theorem partitionKMin_four_three_eq : partitionKMin 4 3 = (Real.cos (Real.pi / 8))⁻¹ := by
  rw [partitionKMin_def]; congr 2; norm_num; ring

private theorem sqrt_two_bounds : (1.414 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 1.415 := by
  refine ⟨?_, ?_⟩
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- Exact half-angle value $\cos^2(\pi / 16) = \frac{2 + \sqrt{2 + \sqrt{2}}}{4}$ (`gauss.tex`
Eq. (24)). -/
theorem cos_pi_div_sixteen_sq :
    Real.cos (Real.pi / 16) ^ 2 = (2 + Real.sqrt (2 + Real.sqrt 2)) / 4 := by
  have hcos8 : Real.cos (Real.pi / 8) = Real.sqrt (2 + Real.sqrt 2) / 2 := by
    rw [← Real.sqrt_sq cos_pi_div_eight_pos.le, cos_pi_div_eight_sq,
      Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hangle : 2 * (Real.pi / 16) = Real.pi / 8 := by ring
  rw [Real.cos_sq, hangle, hcos8]; ring

/-- Exact value $\cos^2(3\pi / 16) = \frac{2 + \sqrt{2 - \sqrt{2}}}{4}$ (`gauss.tex` Eq. (24)). -/
theorem cos_three_pi_div_sixteen_sq :
    Real.cos (3 * Real.pi / 16) ^ 2 = (2 + Real.sqrt (2 - Real.sqrt 2)) / 4 := by
  have hsin_nn : 0 ≤ Real.sin (Real.pi / 8) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_sq : Real.sin (Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
    linear_combination Real.sin_sq_add_cos_sq (Real.pi / 8) - cos_pi_div_eight_sq
  have hsub_nn : 0 ≤ 2 - Real.sqrt 2 := by linarith [sqrt_two_bounds.2]
  have hcos38 : Real.cos (3 * Real.pi / 8) = Real.sqrt (2 - Real.sqrt 2) / 2 := by
    rw [show (3 * Real.pi / 8 : ℝ) = Real.pi / 2 - Real.pi / 8 by ring,
      Real.cos_pi_div_two_sub, ← Real.sqrt_sq hsin_nn, hsin_sq, Real.sqrt_div hsub_nn,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hangle : 2 * (3 * Real.pi / 16) = 3 * Real.pi / 8 := by ring
  rw [Real.cos_sq, hangle, hcos38]; ring

private theorem partitionKMax_strictMono {N m n : ℕ} (hN : 0 < N) (hmn : m < n) (hnN : n ≤ N) :
    partitionKMax N m < partitionKMax N n := by
  have hmN : m ≤ N := hmn.le.trans hnN
  rw [partitionKMax_def, partitionKMax_def,
    inv_lt_inv₀ (cos_angle_partitionKMax_pos hN hmN) (cos_angle_partitionKMax_pos hN hnN)]
  apply Real.strictAntiOn_cos
  · exact ⟨angle_partitionKMax_nonneg N m,
      (angle_partitionKMax_le_pi_div_four hN hmN).trans (by linarith [Real.pi_pos])⟩
  · exact ⟨angle_partitionKMax_nonneg N n,
      (angle_partitionKMax_le_pi_div_four hN hnN).trans (by linarith [Real.pi_pos])⟩
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt Real.pi_pos) (by positivity)

/-- Strict chain of $N = 4$ uniform partition endpoints
$1 < k_1^{\max}(4) < k_2^{\max}(4) < k_3^{\max}(4) < k_4^{\max}(4) = \sqrt{2}$ (`gauss.tex`
Eq. (24)). -/
theorem partitionKMax_four_chain :
    1 < partitionKMax 4 1 ∧ partitionKMax 4 1 < partitionKMax 4 2 ∧
      partitionKMax 4 2 < partitionKMax 4 3 ∧ partitionKMax 4 3 < partitionKMax 4 4 ∧
      partitionKMax 4 4 = Real.sqrt 2 :=
  ⟨partitionKMax_zero 4 ▸ partitionKMax_strictMono (by decide) (by decide) (by decide),
    partitionKMax_strictMono (by decide) (by decide) (by decide),
    partitionKMax_strictMono (by decide) (by decide) (by decide),
    partitionKMax_strictMono (by decide) (by decide) (by decide),
    partitionKMax_self (by decide)⟩

private theorem le_of_sq_le_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  have habs := sq_le_sq.mp h
  rwa [abs_of_nonneg ha, abs_of_nonneg hb] at habs

private theorem partitionKMax_four_one_bounds :
    (1.00725 : ℝ) ≤ partitionKMax 4 1 ∧ partitionKMax 4 1 ≤ 1.04665 := by
  obtain ⟨h2_lo, h2_hi⟩ := sqrt_two_bounds
  have hs_lo : (1.84 : ℝ) ≤ Real.sqrt (2 + Real.sqrt 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hs_hi : Real.sqrt (2 + Real.sqrt 2) ≤ 1.85 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hk_pos : 0 < partitionKMax 4 1 := by
    rw [partitionKMax_def]; exact inv_pos.mpr (cos_angle_partitionKMax_pos (by decide) (by decide))
  have hk_sq : (partitionKMax 4 1) ^ 2 = 4 / (2 + Real.sqrt (2 + Real.sqrt 2)) := by
    rw [partitionKMax_def,
      show Real.pi * (1 : ℕ) / (4 * (4 : ℕ)) = Real.pi / 16 by push_cast; ring,
      inv_pow, cos_pi_div_sixteen_sq, inv_div]
  refine ⟨le_of_sq_le_sq_nonneg (by norm_num) hk_pos.le ?_,
      le_of_sq_le_sq_nonneg hk_pos.le (by norm_num) ?_⟩
  · rw [hk_sq, le_div_iff₀ (by positivity)]; nlinarith
  · rw [hk_sq, div_le_iff₀ (by positivity)]; nlinarith

private theorem inv_cos_pi_div_eight_bounds :
    (1.04665 : ℝ) ≤ (Real.cos (Real.pi / 8))⁻¹ ∧ (Real.cos (Real.pi / 8))⁻¹ ≤ 1.12192 := by
  obtain ⟨h2_lo, h2_hi⟩ := sqrt_two_bounds
  have hk_pos : 0 < (Real.cos (Real.pi / 8))⁻¹ := inv_pos.mpr cos_pi_div_eight_pos
  have hk_sq : ((Real.cos (Real.pi / 8))⁻¹) ^ 2 = 4 - 2 * Real.sqrt 2 := by
    rw [inv_pow, inv_cos_pi_div_eight_sq]
  refine ⟨le_of_sq_le_sq_nonneg (by norm_num) hk_pos.le ?_,
      le_of_sq_le_sq_nonneg hk_pos.le (by norm_num) ?_⟩
  · rw [hk_sq]; linarith [show (1.04665 : ℝ) ^ 2 ≤ 4 - 2 * 1.415 by norm_num]
  · rw [hk_sq]; linarith [show 4 - 2 * (1.414 : ℝ) ≤ 1.12192 ^ 2 by norm_num]

private theorem partitionKMax_four_three_bounds :
    (1.1249 : ℝ) ≤ partitionKMax 4 3 ∧ partitionKMax 4 3 ≤ 1.3129 := by
  obtain ⟨h2_lo, h2_hi⟩ := sqrt_two_bounds
  have hsub_nn : 0 ≤ 2 - Real.sqrt 2 := by linarith
  have hs_lo : (0.76 : ℝ) ≤ Real.sqrt (2 - Real.sqrt 2) := by
    rw [Real.le_sqrt (by norm_num) hsub_nn]; linarith
  have hs_hi : Real.sqrt (2 - Real.sqrt 2) ≤ 0.77 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hk_pos : 0 < partitionKMax 4 3 := by
    rw [partitionKMax_def]; exact inv_pos.mpr (cos_angle_partitionKMax_pos (by decide) (by decide))
  have hk_sq : (partitionKMax 4 3) ^ 2 = 4 / (2 + Real.sqrt (2 - Real.sqrt 2)) := by
    rw [partitionKMax_def,
      show Real.pi * (3 : ℕ) / (4 * (4 : ℕ)) = 3 * Real.pi / 16 by push_cast; ring,
      inv_pow, cos_three_pi_div_sixteen_sq, inv_div]
  refine ⟨le_of_sq_le_sq_nonneg (by norm_num) hk_pos.le ?_,
      le_of_sq_le_sq_nonneg hk_pos.le (by norm_num) ?_⟩
  · rw [hk_sq, le_div_iff₀ (by positivity)]; nlinarith
  · rw [hk_sq, div_le_iff₀ (by positivity)]; nlinarith

/-- Verification that $(1.025187, 1.1249, 1.31336)$ belong to the half-step intervals
(`gauss.tex` Eqs. (19)–(21), line 275). -/
theorem halfStep_params_mem_intervals :
    1 ≤ (1.025187 : ℝ) ∧ 1.025187 ≤ partitionKMax 2 1 ∧
      partitionKMin 4 3 ≤ 1.1249 ∧ 1.1249 ≤ partitionKMax 4 3 ∧
      partitionKMin 4 4 ≤ 1.31336 ∧ 1.31336 ≤ partitionKMax 4 4 := by
  obtain ⟨hc_lo, _⟩ := inv_cos_pi_div_eight_bounds
  obtain ⟨h3_lo, _⟩ := partitionKMax_four_three_bounds
  have h44 : partitionKMax 4 4 = Real.sqrt 2 := partitionKMax_self (by decide)
  have h34 : partitionKMin 4 4 = partitionKMax 4 3 := partitionKMin_succ 4 3
  refine ⟨by norm_num, ?_, ?_, h3_lo, ?_, ?_⟩
  · rw [partitionKMax_two_one_eq]; linarith
  · rw [partitionKMin_four_three_eq]; linarith
  · rw [h34]; linarith
  · rw [h44, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

/-- Verification that $(1.00725, 1.04665, 1.12192, 1.3129)$ belong to the $N = 4$ uniform
partition intervals (`gauss.tex` Eq. (24), line 320). -/
theorem section5_four_params_mem_intervals :
    1 ≤ (1.00725 : ℝ) ∧ 1.00725 ≤ partitionKMax 4 1 ∧
      partitionKMax 4 1 ≤ 1.04665 ∧ 1.04665 ≤ partitionKMax 4 2 ∧
      partitionKMax 4 2 ≤ 1.12192 ∧ 1.12192 ≤ partitionKMax 4 3 ∧
      partitionKMax 4 3 ≤ 1.3129 ∧ 1.3129 ≤ partitionKMax 4 4 := by
  obtain ⟨h1_lo, h1_hi⟩ := partitionKMax_four_one_bounds
  obtain ⟨hc_lo, hc_hi⟩ := inv_cos_pi_div_eight_bounds
  obtain ⟨_, h3_hi⟩ := partitionKMax_four_three_bounds
  have h42 : partitionKMax 4 2 = (Real.cos (Real.pi / 8))⁻¹ := by
    rw [← partitionKMin_succ 4 2, partitionKMin_four_three_eq]
  have h44 : partitionKMax 4 4 = Real.sqrt 2 := partitionKMax_self (by decide)
  refine ⟨by norm_num, h1_lo, h1_hi, ?_, ?_, ?_, h3_hi, ?_⟩
  · rw [h42]; exact hc_lo
  · rw [h42]; exact hc_hi
  · linarith
  · rw [h44, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

/-! ### Section 5: Node equations $Q(1) = Q(\sqrt{2}) = Q(2) = 0$, branches, and exact root -/

/-- A node $t$ satisfies $Q(t) = 0$ iff $P_{\mathrm{half}}^2(k_2, k_3, k_4, t) = P^2(t)$. -/
theorem nodeResidualQ_eq_zero_iff (k₂ k₃ k₄ t : ℝ) :
    nodeResidualQ k₂ k₃ k₄ t = 0 ↔ gaussApproxHalfStepSq k₂ k₃ k₄ t = gaussProb t ^ 2 := by
  rw [nodeResidualQ_def, sub_eq_zero]

/-- From $Q(1) = 0$, $e^{-k_2^2 / 2}$ is uniquely determined as a function of $k_3, k_4$
(`gauss.tex` line 310). -/
theorem exp_neg_sq_div_two_of_nodeResidualQ_one_eq_zero {k₂ k₃ k₄ : ℝ}
    (hQ1 : nodeResidualQ k₂ k₃ k₄ 1 = 0) :
    Real.exp (-k₂ ^ 2 / 2) =
      2 * (1 - gaussProb 1 ^ 2) -
        (1 / 2 : ℝ) * (Real.exp (-k₃ ^ 2 / 2) + Real.exp (-k₄ ^ 2 / 2)) := by
  rw [nodeResidualQ_def, gaussApproxHalfStepSq_def] at hQ1
  simp only [one_pow, mul_one] at hQ1; linarith

/-- Explicit logarithmic extraction of $k_2^2$ from $Q(1) = 0$ (`gauss.tex` line 310). -/
theorem sq_eq_of_nodeResidualQ_one_eq_zero {k₂ k₃ k₄ : ℝ}
    (hQ1 : nodeResidualQ k₂ k₃ k₄ 1 = 0) :
    k₂ ^ 2 =
      -2 * Real.log (2 * (1 - gaussProb 1 ^ 2) -
        (1 / 2 : ℝ) * (Real.exp (-k₃ ^ 2 / 2) + Real.exp (-k₄ ^ 2 / 2))) := by
  have hlog := congr_arg Real.log (exp_neg_sq_div_two_of_nodeResidualQ_one_eq_zero hQ1)
  rw [Real.log_exp] at hlog; linarith

/-- Eliminating $k_2$ via $Q(1) = 0$ evaluates $Q(\sqrt{2})$ in terms of $e^{-k_3^2/2}$ and
$e^{-k_4^2/2}$ (`gauss.tex` lines 311–312). -/
theorem nodeResidualQ_sqrt_two_elimination {k₂ k₃ k₄ : ℝ}
    (hQ1 : nodeResidualQ k₂ k₃ k₄ 1 = 0) :
    nodeResidualQ k₂ k₃ k₄ (Real.sqrt 2) =
      1 - (1 / 2 : ℝ) *
        (2 * (1 - gaussProb 1 ^ 2) -
          (1 / 2 : ℝ) * (Real.exp (-k₃ ^ 2 / 2) + Real.exp (-k₄ ^ 2 / 2))) ^ 2 -
        (1 / 4 : ℝ) * (Real.exp (-k₃ ^ 2 / 2) ^ 2 + Real.exp (-k₄ ^ 2 / 2) ^ 2) -
        gaussProb (Real.sqrt 2) ^ 2 := by
  have hexp := exp_neg_sq_div_two_of_nodeResidualQ_one_eq_zero hQ1
  have hsq (k : ℝ) : Real.exp (-k ^ 2 * Real.sqrt 2 ^ 2 / 2) = Real.exp (-k ^ 2 / 2) ^ 2 := by
    rw [Real.sq_sqrt zero_le_two, sq (Real.exp (-k ^ 2 / 2)), ← Real.exp_add]
    congr 1; ring
  rw [nodeResidualQ_def, gaussApproxHalfStepSq_def, hsq k₂, hsq k₃, hsq k₄, hexp]; ring

/-- Eliminating $k_2$ between $Q(1) = 0$ and $Q(\sqrt{2}) = 0$ yields the quadratic equation in
$v = e^{-k_3^2 / 2}$ (`gauss.tex` lines 311–312). -/
theorem nodeResidualQ_quadratic_in_exp_k3 {k₂ k₃ k₄ : ℝ}
    (hQ1 : nodeResidualQ k₂ k₃ k₄ 1 = 0)
    (hQ2 : nodeResidualQ k₂ k₃ k₄ (Real.sqrt 2) = 0) :
    let v := Real.exp (-k₃ ^ 2 / 2)
    let w := Real.exp (-k₄ ^ 2 / 2)
    let A := 2 * (1 - gaussProb 1 ^ 2)
    let B := 4 * (1 - gaussProb (Real.sqrt 2) ^ 2)
    (3 / 2 : ℝ) * v ^ 2 - (2 * A - w) * v +
      (2 * A ^ 2 - 2 * A * w + (3 / 2 : ℝ) * w ^ 2 - B) = 0 := by
  have helim := nodeResidualQ_sqrt_two_elimination hQ1
  rw [hQ2] at helim
  dsimp only
  linear_combination 4 * helim

private theorem gaussProb_one_bounds :
    (0.6826882 : ℝ) < gaussProb 1 ∧ gaussProb 1 < 0.6826896 := by
  have h1 : (∫ u in (0 : ℝ)..1, stdNormalDensity u) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2 / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ stdNormalDensity_apply x
  have hP : gaussProb 1 =
      2 * ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2 / 2)) := by
    rw [gaussProb_eq_two_mul_integral_zero, h1]
  have hpoly_nn : 0 ≤ Real.gaussianTailTaylorPoly (2 * 3) 1 := by
    simp only [Real.gaussianTailTaylorPoly_def, show 2 * 3 = 6 by norm_num,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hlo_int := Real.gaussianTailTaylorPoly_even_lt_integral 3 zero_lt_one
  have hhi_int := Real.integral_lt_gaussianTailTaylorPoly_odd 3 zero_lt_one
  have hlo_val : (0.6826882 : ℝ) <
      2 * ((0.3989422804 : ℝ) * Real.gaussianTailTaylorPoly (2 * 3) 1) := by
    simp only [Real.gaussianTailTaylorPoly_def, show 2 * 3 = 6 by norm_num,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hhi_val : 2 * ((0.3989422805 : ℝ) * Real.gaussianTailTaylorPoly (2 * 3 + 1) 1) <
      0.6826896 := by
    simp only [Real.gaussianTailTaylorPoly_def, show 2 * 3 + 1 = 7 by norm_num,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hint_pos : 0 < ∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2 / 2) := hpoly_nn.trans_lt hlo_int
  refine ⟨?_, ?_⟩
  · have hm : (0.3989422804 : ℝ) * Real.gaussianTailTaylorPoly (2 * 3) 1 <
        (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2 / 2) :=
      mul_lt_mul'' Real.inv_sqrt_two_pi_gt hlo_int (by norm_num) hpoly_nn
    linarith
  · have hm : (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2 / 2) <
        (0.3989422805 : ℝ) * Real.gaussianTailTaylorPoly (2 * 3 + 1) 1 :=
      mul_lt_mul'' Real.inv_sqrt_two_pi_lt hhi_int (by positivity) hint_pos.le
    linarith

private theorem sqrt_two_fine_bounds :
    (1.41421356 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41421357 := by
  refine ⟨?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private noncomputable def taylorRoot2 (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / ((k.factorial * (2 * k + 1) : ℕ) : ℝ)

private theorem gaussianTailTaylorPoly_sqrt_two (n : ℕ) :
    Real.gaussianTailTaylorPoly n (Real.sqrt 2) = Real.sqrt 2 * taylorRoot2 n := by
  rw [Real.gaussianTailTaylorPoly_def, taylorRoot2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : Real.sqrt 2 ^ (2 * k + 1) = Real.sqrt 2 * (2 : ℝ) ^ k := by
    rw [pow_add, pow_one, pow_mul, Real.sq_sqrt zero_le_two, mul_comm]
  rw [hpow, show ((2 ^ k * k.factorial * (2 * k + 1) : ℕ) : ℝ) =
    (2 : ℝ) ^ k * ((k.factorial * (2 * k + 1) : ℕ) : ℝ) by push_cast; ring]
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h2k]

private theorem gaussProb_sqrt_two_bounds :
    (0.8427007 : ℝ) < gaussProb (Real.sqrt 2) ∧ gaussProb (Real.sqrt 2) < 0.8427009 := by
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have h1 : (∫ u in (0 : ℝ)..Real.sqrt 2, stdNormalDensity u) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..Real.sqrt 2, Real.exp (-u ^ 2 / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ stdNormalDensity_apply x
  have hP : gaussProb (Real.sqrt 2) =
      2 * ((Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ u in (0 : ℝ)..Real.sqrt 2, Real.exp (-u ^ 2 / 2)) := by
    rw [gaussProb_eq_two_mul_integral_zero, h1]
  have hlo_int := Real.gaussianTailTaylorPoly_even_lt_integral 5 hs_pos
  have hhi_int := Real.integral_lt_gaussianTailTaylorPoly_odd 5 hs_pos
  rw [gaussianTailTaylorPoly_sqrt_two] at hlo_int hhi_int
  have ht10 : (0.74682411 : ℝ) < taylorRoot2 (2 * 5) := by
    simp only [taylorRoot2, show 2 * 5 = 10 by norm_num, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have ht11 : taylorRoot2 (2 * 5 + 1) < 0.74682415 := by
    simp only [taylorRoot2, show 2 * 5 + 1 = 11 by norm_num, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have ht11_nn : 0 ≤ taylorRoot2 (2 * 5 + 1) := by
    simp only [taylorRoot2, show 2 * 5 + 1 = 11 by norm_num, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt_two_fine_bounds
  have hint_lo : 1.41421356 * (0.74682411 : ℝ) <
      ∫ u in (0 : ℝ)..Real.sqrt 2, Real.exp (-u ^ 2 / 2) :=
    (mul_lt_mul'' hs2_lo ht10 (by norm_num) (by norm_num)).trans hlo_int
  have hint_hi : (∫ u in (0 : ℝ)..Real.sqrt 2, Real.exp (-u ^ 2 / 2)) <
      1.41421357 * (0.74682415 : ℝ) :=
    hhi_int.trans (mul_lt_mul'' hs2_hi ht11 hs_pos.le ht11_nn)
  refine ⟨?_, ?_⟩
  · have hm : (0.3989422804 : ℝ) * (1.41421356 * 0.74682411) <
        (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..Real.sqrt 2, Real.exp (-u ^ 2 / 2) :=
      mul_lt_mul'' Real.inv_sqrt_two_pi_gt hint_lo (by norm_num) (by norm_num)
    linarith
  · have hm : (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..Real.sqrt 2, Real.exp (-u ^ 2 / 2) <
        (0.3989422805 : ℝ) * (1.41421357 * 0.74682415) :=
      mul_lt_mul'' Real.inv_sqrt_two_pi_lt hint_hi (by positivity)
        (hint_lo.le.trans' (by norm_num))
    linarith

private theorem gaussProb_two_bounds :
    (0.9544992 : ℝ) < gaussProb 2 ∧ gaussProb 2 < 0.9544999 := by
  have h1 : (∫ u in (0 : ℝ)..2, stdNormalDensity u) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..2, Real.exp (-u ^ 2 / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ stdNormalDensity_apply x
  have hP : gaussProb 2 =
      2 * ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..2, Real.exp (-u ^ 2 / 2)) := by
    rw [gaussProb_eq_two_mul_integral_zero, h1]
  have hlo_int := Real.gaussianTailTaylorPoly_even_lt_integral 6 (by norm_num : (0 : ℝ) < 2)
  have hhi_int := Real.integral_lt_gaussianTailTaylorPoly_odd 6 (by norm_num : (0 : ℝ) < 2)
  have hlo_val : (0.9544992 : ℝ) <
      2 * ((0.3989422804 : ℝ) * Real.gaussianTailTaylorPoly (2 * 6) 2) := by
    simp only [Real.gaussianTailTaylorPoly_def, show 2 * 6 = 12 by norm_num,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hhi_val : 2 * ((0.3989422805 : ℝ) * Real.gaussianTailTaylorPoly (2 * 6 + 1) 2) <
      0.9544999 := by
    simp only [Real.gaussianTailTaylorPoly_def, show 2 * 6 + 1 = 13 by norm_num,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hpoly_nn : 0 ≤ Real.gaussianTailTaylorPoly (2 * 6) 2 := by
    have : 0 < 2 * ((0.3989422804 : ℝ) * Real.gaussianTailTaylorPoly (2 * 6) 2) := by linarith
    nlinarith
  have hint_pos : 0 < ∫ u in (0 : ℝ)..2, Real.exp (-u ^ 2 / 2) := hpoly_nn.trans_lt hlo_int
  refine ⟨?_, ?_⟩
  · have hm : (0.3989422804 : ℝ) * Real.gaussianTailTaylorPoly (2 * 6) 2 <
        (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..2, Real.exp (-u ^ 2 / 2) :=
      mul_lt_mul'' Real.inv_sqrt_two_pi_gt hlo_int (by norm_num) hpoly_nn
    linarith
  · have hm : (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..2, Real.exp (-u ^ 2 / 2) <
        (0.3989422805 : ℝ) * Real.gaussianTailTaylorPoly (2 * 6 + 1) 2 :=
      mul_lt_mul'' Real.inv_sqrt_two_pi_lt hhi_int (by positivity) hint_pos.le
    linarith

private noncomputable def nodeA : ℝ := 2 * (1 - gaussProb 1 ^ 2)
private noncomputable def nodeB : ℝ := 4 * (1 - gaussProb (Real.sqrt 2) ^ 2)

private noncomputable def nodeDisc (w : ℝ) : ℝ :=
  6 * (nodeB - nodeA ^ 2) - 2 * (nodeA - 2 * w) ^ 2

private noncomputable def nodeVMinus (w : ℝ) : ℝ :=
  ((2 * nodeA - w) - Real.sqrt (nodeDisc w)) / 3

private noncomputable def nodeVPlus (w : ℝ) : ℝ :=
  ((2 * nodeA - w) + Real.sqrt (nodeDisc w)) / 3

private noncomputable def nodeUMinus (w : ℝ) : ℝ :=
  nodeA - (1 / 2 : ℝ) * (nodeVMinus w + w)

private theorem nodeAB_bounds :
    (1.067869 : ℝ) < nodeA ∧ nodeA < 1.067874 ∧
      (1.159420 : ℝ) < nodeB ∧ nodeB < 1.159423 ∧
      (0.911068 : ℝ) < gaussProb 2 ^ 2 ∧ gaussProb 2 ^ 2 < 0.911071 := by
  obtain ⟨p1_lo, p1_hi⟩ := gaussProb_one_bounds
  obtain ⟨p2_lo, p2_hi⟩ := gaussProb_sqrt_two_bounds
  obtain ⟨p4_lo, p4_hi⟩ := gaussProb_two_bounds
  have hp1_sq_lo : (0.6826882 : ℝ) ^ 2 < gaussProb 1 ^ 2 := by nlinarith
  have hp1_sq_hi : gaussProb 1 ^ 2 < 0.6826896 ^ 2 := by nlinarith
  have hp2_sq_lo : (0.8427007 : ℝ) ^ 2 < gaussProb (Real.sqrt 2) ^ 2 := by nlinarith
  have hp2_sq_hi : gaussProb (Real.sqrt 2) ^ 2 < 0.8427009 ^ 2 := by nlinarith
  have hp4_sq_lo : (0.9544992 : ℝ) ^ 2 < gaussProb 2 ^ 2 := by nlinarith
  have hp4_sq_hi : gaussProb 2 ^ 2 < 0.9544999 ^ 2 := by nlinarith
  rw [nodeA, nodeB]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem nodeVMinus_nodeVPlus_roots (w : ℝ) (hw : 0 ≤ nodeDisc w) :
    (nodeVMinus w < nodeVPlus w ↔ 0 < nodeDisc w) ∧
      ((3 / 2 : ℝ) * (nodeVMinus w) ^ 2 - (2 * nodeA - w) * nodeVMinus w +
          (2 * nodeA ^ 2 - 2 * nodeA * w + (3 / 2 : ℝ) * w ^ 2 - nodeB) = 0) ∧
      ((3 / 2 : ℝ) * (nodeVPlus w) ^ 2 - (2 * nodeA - w) * nodeVPlus w +
          (2 * nodeA ^ 2 - 2 * nodeA * w + (3 / 2 : ℝ) * w ^ 2 - nodeB) = 0) := by
  have hsq : Real.sqrt (nodeDisc w) ^ 2 = nodeDisc w := Real.sq_sqrt hw
  have hdisc_def : nodeDisc w = 6 * (nodeB - nodeA ^ 2) - 2 * (nodeA - 2 * w) ^ 2 := rfl
  refine ⟨⟨fun hlt ↦ ?_, fun hpos ↦ ?_⟩, ?_, ?_⟩
  · rw [nodeVMinus, nodeVPlus] at hlt
    have hs : 0 < Real.sqrt (nodeDisc w) := by linarith
    simpa [Real.sqrt_pos] using hs
  · rw [nodeVMinus, nodeVPlus]
    have hs : 0 < Real.sqrt (nodeDisc w) := Real.sqrt_pos.mpr hpos
    linarith
  · rw [nodeVMinus]; linear_combination (1 / 6 : ℝ) * hsq + (1 / 6 : ℝ) * hdisc_def
  · rw [nodeVPlus]; linear_combination (1 / 6 : ℝ) * hsq + (1 / 6 : ℝ) * hdisc_def

private theorem nodeEquation_branches_of_exp_mem {w : ℝ}
    (hw_lo : (0.4207 : ℝ) ≤ w) (hw_hi : w ≤ 0.4240) :
    let A := 2 * (1 - gaussProb 1 ^ 2)
    let B := 4 * (1 - gaussProb (Real.sqrt 2) ^ 2)
    0 < 6 * (B - A ^ 2) - 2 * (A - 2 * w) ^ 2 ∧
      (∃ v₁ v₂ : ℝ, 0 < v₁ ∧ v₁ < v₂ ∧ v₂ < 1 ∧
        (3 / 2 : ℝ) * v₁ ^ 2 - (2 * A - w) * v₁ +
          (2 * A ^ 2 - 2 * A * w + (3 / 2 : ℝ) * w ^ 2 - B) = 0 ∧
        (3 / 2 : ℝ) * v₂ ^ 2 - (2 * A - w) * v₂ +
          (2 * A ^ 2 - 2 * A * w + (3 / 2 : ℝ) * w ^ 2 - B) = 0 ∧
        Real.exp (-(1 : ℝ) ^ 2 / 2) < v₂ ∧
        ∀ k₃ : ℝ, 0 ≤ k₃ → Real.exp (-k₃ ^ 2 / 2) = v₂ → k₃ < 1) := by
  obtain ⟨hA_lo, hA_hi, hB_lo, hB_hi, _, _⟩ := nodeAB_bounds
  have hdisc_lo : (0.0118 : ℝ) < nodeDisc w := by
    rw [nodeDisc]
    have h1 : nodeA ^ 2 < 1.067874 ^ 2 := by nlinarith
    have h2 : (nodeA - 2 * w) ^ 2 ≤ (1.067874 - 2 * 0.4207) ^ 2 := by nlinarith
    linarith
  have hdisc_hi : nodeDisc w < 0.0179 := by
    rw [nodeDisc]
    have h1 : (1.067869 : ℝ) ^ 2 < nodeA ^ 2 := by nlinarith
    have h2 : (1.067869 - 2 * 0.4240) ^ 2 ≤ (nodeA - 2 * w) ^ 2 := by nlinarith
    linarith
  have hs_lo : (0.1086 : ℝ) < Real.sqrt (nodeDisc w) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hs_hi : Real.sqrt (nodeDisc w) < 0.1338 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  obtain ⟨hlt_iff, hroot1, hroot2⟩ := nodeVMinus_nodeVPlus_roots w (by linarith : 0 ≤ nodeDisc w)
  have hexp_half : Real.exp (-(1 : ℝ) ^ 2 / 2) < 0.60654 := by
    have htay := Real.exp_neg_lt_expNegTaylorPoly_odd 3 (by norm_num : (0 : ℝ) < 1 / 2)
    have htay_val : Real.expNegTaylorPoly (2 * 3 + 1) (1 / 2) < 0.60654 := by
      simp only [Real.expNegTaylorPoly_def, show 2 * 3 + 1 = 7 by norm_num,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    rw [show -(1 : ℝ) ^ 2 / 2 = -(1 / 2 : ℝ) by norm_num]; exact htay.trans htay_val
  have hv1_pos : 0 < nodeVMinus w := by rw [nodeVMinus]; linarith
  have hv2_lt_one : nodeVPlus w < 1 := by rw [nodeVPlus]; linarith
  have hv2_gt_half : Real.exp (-(1 : ℝ) ^ 2 / 2) < nodeVPlus w := by rw [nodeVPlus]; linarith
  have hdisc_pos : 0 < nodeDisc w := by linarith
  refine ⟨hdisc_pos, nodeVMinus w, nodeVPlus w, hv1_pos, hlt_iff.mpr hdisc_pos, hv2_lt_one,
    hroot1, hroot2, hv2_gt_half, ?_⟩
  intro k₃ _ hk₃_eq
  by_contra hk₃_ge
  push Not at hk₃_ge
  have hexp_le : Real.exp (-k₃ ^ 2 / 2) ≤ Real.exp (-(1 : ℝ) ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  linarith

/-- For every $k_4 \in [1.310, 1.315]$ (covering the benchmark root near $1.31336$), with
$w = e^{-k_4^2 / 2}$, the quadratic in $v = e^{-k_3^2 / 2}$ from
`nodeResidualQ_quadratic_in_exp_k3` has two distinct positive roots $0 < v_- < v_+ < 1$, and the
spurious branch $v_+$ corresponds to $\tilde{k}_3 < 1$ (`gauss.tex` lines 311–317). -/
theorem nodeEquation_branches_and_spurious_rejection {k₄ : ℝ}
    (hk₄_lo : (1.310 : ℝ) ≤ k₄) (hk₄_hi : k₄ ≤ 1.315) :
    let w := Real.exp (-k₄ ^ 2 / 2)
    let A := 2 * (1 - gaussProb 1 ^ 2)
    let B := 4 * (1 - gaussProb (Real.sqrt 2) ^ 2)
    0 < 6 * (B - A ^ 2) - 2 * (A - 2 * w) ^ 2 ∧
      (∃ v₁ v₂ : ℝ, 0 < v₁ ∧ v₁ < v₂ ∧ v₂ < 1 ∧
        (3 / 2 : ℝ) * v₁ ^ 2 - (2 * A - w) * v₁ +
          (2 * A ^ 2 - 2 * A * w + (3 / 2 : ℝ) * w ^ 2 - B) = 0 ∧
        (3 / 2 : ℝ) * v₂ ^ 2 - (2 * A - w) * v₂ +
          (2 * A ^ 2 - 2 * A * w + (3 / 2 : ℝ) * w ^ 2 - B) = 0 ∧
        Real.exp (-(1 : ℝ) ^ 2 / 2) < v₂ ∧
        ∀ k₃ : ℝ, 0 ≤ k₃ → Real.exp (-k₃ ^ 2 / 2) = v₂ → k₃ < 1) := by
  have hlo_tay : (0.4207 : ℝ) ≤ Real.expNegTaylorPoly (2 * 4) ((1.315 : ℝ) ^ 2 / 2) := by
    simp only [Real.expNegTaylorPoly_def, show 2 * 4 = 8 by norm_num,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hlo : (0.4207 : ℝ) ≤ Real.exp (-k₄ ^ 2 / 2) := by
    have h1 := hlo_tay.trans (Real.expNegTaylorPoly_even_le_exp_neg 4 (by norm_num))
    have h2 : Real.exp (-((1.315 : ℝ) ^ 2 / 2)) ≤ Real.exp (-k₄ ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact h1.trans h2
  have hhi_tay : Real.expNegTaylorPoly (2 * 5 + 1) ((1.310 : ℝ) ^ 2 / 2) ≤ 0.4240 := by
    simp only [Real.expNegTaylorPoly_def, show 2 * 5 + 1 = 11 by norm_num,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hhi : Real.exp (-k₄ ^ 2 / 2) ≤ 0.4240 := by
    have h1 : Real.exp (-k₄ ^ 2 / 2) ≤ Real.exp (-((1.310 : ℝ) ^ 2 / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact (h1.trans (Real.exp_neg_le_expNegTaylorPoly_odd 5 (by norm_num))).trans hhi_tay
  exact nodeEquation_branches_of_exp_mem hlo hhi

private theorem nodeDisc_pos_Icc {w : ℝ} (hw : w ∈ Set.Icc (0.4207 : ℝ) 0.4240) :
    0 < nodeDisc w :=
  (nodeEquation_branches_of_exp_mem hw.1 hw.2).1

private theorem nodeG_lo (hA_lo : (1.067869 : ℝ) < nodeA) (hA_hi : nodeA < 1.067874)
    (hB_lo : (1.159420 : ℝ) < nodeB) (hB_hi : nodeB < 1.159423)
    (hp4_hi : gaussProb 2 ^ 2 < 0.911071) :
    0 < 1 - (1 / 2 : ℝ) * (nodeUMinus 0.4207) ^ 4 - (1 / 4 : ℝ) * (nodeVMinus 0.4207) ^ 4 -
      (1 / 4 : ℝ) * (0.4207 : ℝ) ^ 4 - gaussProb 2 ^ 2 := by
  have hd_lo : (0.1086 : ℝ) ^ 2 < nodeDisc 0.4207 := by
    rw [nodeDisc]
    have h1 : nodeA ^ 2 < 1.067874 ^ 2 := by nlinarith
    have h2 : (nodeA - 2 * 0.4207) ^ 2 < (1.067874 - 2 * 0.4207) ^ 2 := by nlinarith
    linarith
  have hd_hi : nodeDisc 0.4207 < (0.1091 : ℝ) ^ 2 := by
    rw [nodeDisc]
    have h1 : (1.067869 : ℝ) ^ 2 < nodeA ^ 2 := by nlinarith
    have h2 : (1.067869 - 2 * 0.4207) ^ 2 < (nodeA - 2 * 0.4207) ^ 2 := by nlinarith
    linarith
  have hs_lo : (0.1086 : ℝ) < Real.sqrt (nodeDisc 0.4207) := (Real.lt_sqrt (by norm_num)).mpr hd_lo
  have hs_hi : Real.sqrt (nodeDisc 0.4207) < 0.1091 := (Real.sqrt_lt' (by norm_num)).mpr hd_hi
  have hvm_lo : 0 < nodeVMinus 0.4207 := by rw [nodeVMinus]; linarith
  have hvm_hi : nodeVMinus 0.4207 < 0.53549 := by rw [nodeVMinus]; linarith
  have hum_lo : 0 < nodeUMinus 0.4207 := by rw [nodeUMinus, nodeVMinus]; linarith
  have hum_hi : nodeUMinus 0.4207 < 0.58987 := by rw [nodeUMinus, nodeVMinus]; linarith
  have hum4 : (nodeUMinus 0.4207) ^ 4 < 0.58987 ^ 4 :=
    pow_lt_pow_left₀ hum_hi hum_lo.le (by norm_num)
  have hvm4 : (nodeVMinus 0.4207) ^ 4 < 0.53549 ^ 4 :=
    pow_lt_pow_left₀ hvm_hi hvm_lo.le (by norm_num)
  linarith

private theorem nodeG_hi (hA_lo : (1.067869 : ℝ) < nodeA) (hA_hi : nodeA < 1.067874)
    (hB_lo : (1.159420 : ℝ) < nodeB) (hB_hi : nodeB < 1.159423)
    (hp4_lo : (0.911068 : ℝ) < gaussProb 2 ^ 2) :
    1 - (1 / 2 : ℝ) * (nodeUMinus 0.4240) ^ 4 - (1 / 4 : ℝ) * (nodeVMinus 0.4240) ^ 4 -
      (1 / 4 : ℝ) * (0.4240 : ℝ) ^ 4 - gaussProb 2 ^ 2 < 0 := by
  have hd_lo : (0.1330 : ℝ) ^ 2 < nodeDisc 0.4240 := by
    rw [nodeDisc]
    have h1 : nodeA ^ 2 < 1.067874 ^ 2 := by nlinarith
    have h2 : (nodeA - 2 * 0.4240) ^ 2 < (1.067874 - 2 * 0.4240) ^ 2 := by nlinarith
    linarith
  have hd_hi : nodeDisc 0.4240 < (0.1334 : ℝ) ^ 2 := by
    rw [nodeDisc]
    have h1 : (1.067869 : ℝ) ^ 2 < nodeA ^ 2 := by nlinarith
    have h2 : (1.067869 - 2 * 0.4240) ^ 2 < (nodeA - 2 * 0.4240) ^ 2 := by nlinarith
    linarith
  have hs_lo : (0.1330 : ℝ) < Real.sqrt (nodeDisc 0.4240) := (Real.lt_sqrt (by norm_num)).mpr hd_lo
  have hs_hi : Real.sqrt (nodeDisc 0.4240) < 0.1334 := (Real.sqrt_lt' (by norm_num)).mpr hd_hi
  have hvm_lo : (0.52611 : ℝ) < nodeVMinus 0.4240 := by rw [nodeVMinus]; linarith
  have hum_lo : (0.59274 : ℝ) < nodeUMinus 0.4240 := by rw [nodeUMinus, nodeVMinus]; linarith
  have hum4 : (0.59274 : ℝ) ^ 4 < (nodeUMinus 0.4240) ^ 4 :=
    pow_lt_pow_left₀ hum_lo (by norm_num) (by norm_num)
  have hvm4 : (0.52611 : ℝ) ^ 4 < (nodeVMinus 0.4240) ^ 4 :=
    pow_lt_pow_left₀ hvm_lo (by norm_num) (by norm_num)
  linarith

private theorem halfStep_exp_interval_bounds :
    (0.60651 : ℝ) < Real.exp (-(1 : ℝ) ^ 2 / 2) ∧
      ((0.55661 : ℝ) < Real.exp (-((Real.cos (Real.pi / 8))⁻¹) ^ 2 / 2) ∧
        Real.exp (-((Real.cos (Real.pi / 8))⁻¹) ^ 2 / 2) < 0.55668) ∧
      ((0.4849 : ℝ) < Real.exp (-(partitionKMax 4 3) ^ 2 / 2) ∧
        Real.exp (-(partitionKMax 4 3) ^ 2 / 2) < 0.4853) ∧
      Real.exp (-(Real.sqrt 2) ^ 2 / 2) < 0.3751 := by
  have hexp_half : (0.60651 : ℝ) < Real.exp (-(1 : ℝ) ^ 2 / 2) := by
    have h1 := Real.expNegTaylorPoly_even_lt_exp_neg 3 (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 : (0.60651 : ℝ) < Real.expNegTaylorPoly (2 * 3) (1 / 2) := by
      simp only [Real.expNegTaylorPoly_def, show 2 * 3 = 6 by norm_num,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    rw [show -(1 : ℝ) ^ 2 / 2 = -(1 / 2 : ℝ) by norm_num]; linarith
  have hexp_inv8_val : (1.1715728 : ℝ) < (Real.cos (Real.pi / 8))⁻¹ ^ 2 ∧
      (Real.cos (Real.pi / 8))⁻¹ ^ 2 < 1.1715730 := by
    obtain ⟨hs2_lo, hs2_hi⟩ := sqrt_two_fine_bounds
    rw [inv_pow, inv_cos_pi_div_eight_sq]; constructor <;> linarith
  have hexp_inv8_lo : (0.55661 : ℝ) < Real.exp (-((Real.cos (Real.pi / 8))⁻¹) ^ 2 / 2) := by
    have h1 := Real.expNegTaylorPoly_even_lt_exp_neg 3 (by norm_num : (0 : ℝ) < 0.58579)
    have h2 : (0.55661 : ℝ) < Real.expNegTaylorPoly (2 * 3) 0.58579 := by
      simp only [Real.expNegTaylorPoly_def, show 2 * 3 = 6 by norm_num,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    have h3 : Real.exp (-0.58579) ≤ Real.exp (-((Real.cos (Real.pi / 8))⁻¹) ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by linarith [hexp_inv8_val.2])
    linarith
  have hexp_inv8_hi : Real.exp (-((Real.cos (Real.pi / 8))⁻¹) ^ 2 / 2) < 0.55668 := by
    have h1 := Real.exp_neg_lt_expNegTaylorPoly_odd 3 (by norm_num : (0 : ℝ) < 0.58578)
    have h2 : Real.expNegTaylorPoly (2 * 3 + 1) 0.58578 < 0.55668 := by
      simp only [Real.expNegTaylorPoly_def, show 2 * 3 + 1 = 7 by norm_num,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    have h3 : Real.exp (-((Real.cos (Real.pi / 8))⁻¹) ^ 2 / 2) ≤ Real.exp (-0.58578) :=
      Real.exp_le_exp.mpr (by linarith [hexp_inv8_val.1])
    linarith
  have hpart43_sq : (partitionKMax 4 3) ^ 2 = 4 / (2 + Real.sqrt (2 - Real.sqrt 2)) := by
    rw [partitionKMax_def,
      show Real.pi * (3 : ℕ) / (4 * (4 : ℕ)) = 3 * Real.pi / 16 by push_cast; ring,
      inv_pow, cos_three_pi_div_sixteen_sq, inv_div]
  have hs2m_bounds : (0.7653 : ℝ) < Real.sqrt (2 - Real.sqrt 2) ∧
      Real.sqrt (2 - Real.sqrt 2) < 0.7654 := by
    obtain ⟨hs2_lo, hs2_hi⟩ := sqrt_two_fine_bounds
    exact ⟨(Real.lt_sqrt (by norm_num)).mpr (by linarith),
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩
  have hpart43_val : (1.4464 : ℝ) < (partitionKMax 4 3) ^ 2 ∧
      (partitionKMax 4 3) ^ 2 < 1.4465 := by
    rw [hpart43_sq]; constructor
    · rw [lt_div_iff₀ (by positivity)]; nlinarith [hs2m_bounds.2]
    · rw [div_lt_iff₀ (by positivity)]; nlinarith [hs2m_bounds.1]
  have hexp_p43_lo : (0.4849 : ℝ) < Real.exp (-(partitionKMax 4 3) ^ 2 / 2) := by
    have h1 := Real.expNegTaylorPoly_even_lt_exp_neg 3 (by norm_num : (0 : ℝ) < 0.7234)
    have h2 : (0.4849 : ℝ) < Real.expNegTaylorPoly (2 * 3) 0.7234 := by
      simp only [Real.expNegTaylorPoly_def, show 2 * 3 = 6 by norm_num,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    have h3 : Real.exp (-0.7234) ≤ Real.exp (-(partitionKMax 4 3) ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by linarith [hpart43_val.2])
    linarith
  have hexp_p43_hi : Real.exp (-(partitionKMax 4 3) ^ 2 / 2) < 0.4853 := by
    have h1 := Real.exp_neg_lt_expNegTaylorPoly_odd 3 (by norm_num : (0 : ℝ) < 0.7232)
    have h2 : Real.expNegTaylorPoly (2 * 3 + 1) 0.7232 < 0.4853 := by
      simp only [Real.expNegTaylorPoly_def, show 2 * 3 + 1 = 7 by norm_num,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    have h3 : Real.exp (-(partitionKMax 4 3) ^ 2 / 2) ≤ Real.exp (-0.7232) :=
      Real.exp_le_exp.mpr (by linarith [hpart43_val.1])
    linarith
  have hexp_s2_lo : Real.exp (-(Real.sqrt 2) ^ 2 / 2) < 0.3751 := by
    have h1 := Real.exp_neg_lt_expNegTaylorPoly_odd 2 (by norm_num : (0 : ℝ) < 1)
    have h2 : Real.expNegTaylorPoly (2 * 2 + 1) 1 < 0.3751 := by
      simp only [Real.expNegTaylorPoly_def, show 2 * 2 + 1 = 5 by norm_num,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    rw [Real.sq_sqrt zero_le_two, show -(2 : ℝ) / 2 = -1 by norm_num]; linarith
  exact ⟨hexp_half, ⟨hexp_inv8_lo, hexp_inv8_hi⟩, ⟨hexp_p43_lo, hexp_p43_hi⟩, hexp_s2_lo⟩

/-- Existence of an exact solution $(k_2, k_3, k_4)$ to the Section 5 three-node system
$Q(1) = Q(\sqrt{2}) = Q(2) = 0$ inside the Section 5 half-step intervals (`gauss.tex` Eq. (26),
lines 299–317). -/
theorem exists_nodeResidualQ_solution_mem_intervals :
    ∃ k₂ k₃ k₄ : ℝ,
      1 < k₂ ∧ k₂ < partitionKMax 2 1 ∧
      partitionKMin 4 3 < k₃ ∧ k₃ < partitionKMax 4 3 ∧
      partitionKMin 4 4 < k₄ ∧ k₄ < partitionKMax 4 4 ∧
      nodeResidualQ k₂ k₃ k₄ 1 = 0 ∧
      nodeResidualQ k₂ k₃ k₄ (Real.sqrt 2) = 0 ∧
      nodeResidualQ k₂ k₃ k₄ 2 = 0 := by
  obtain ⟨hA_lo, hA_hi, hB_lo, hB_hi, hp4_lo, hp4_hi⟩ := nodeAB_bounds
  set G : ℝ → ℝ := fun w ↦
    1 - (1 / 2 : ℝ) * (nodeUMinus w) ^ 4 - (1 / 4 : ℝ) * (nodeVMinus w) ^ 4 -
      (1 / 4 : ℝ) * w ^ 4 - gaussProb 2 ^ 2
  have hG_cont : ContinuousOn G (Set.Icc (0.4207 : ℝ) 0.4240) := by
    have hdisc_cont : ContinuousOn nodeDisc (Set.Icc (0.4207 : ℝ) 0.4240) := by
      rw [show nodeDisc = fun w : ℝ ↦ 6 * (nodeB - nodeA ^ 2) - 2 * (nodeA - 2 * w) ^ 2 from rfl]
      fun_prop
    have hvm_cont : ContinuousOn nodeVMinus (Set.Icc (0.4207 : ℝ) 0.4240) :=
      ((continuousOn_const.sub continuousOn_id).sub hdisc_cont.sqrt).div_const 3
    have hum_cont : ContinuousOn nodeUMinus (Set.Icc (0.4207 : ℝ) 0.4240) :=
      continuousOn_const.sub (continuousOn_const.mul (hvm_cont.add continuousOn_id))
    exact (((continuousOn_const.sub (continuousOn_const.mul (hum_cont.pow 4))).sub
      (continuousOn_const.mul (hvm_cont.pow 4))).sub
        (continuousOn_const.mul (continuousOn_id.pow 4))).sub continuousOn_const
  have hG_lo : 0 < G 0.4207 := nodeG_lo hA_lo hA_hi hB_lo hB_hi hp4_hi
  have hG_hi : G 0.4240 < 0 := nodeG_hi hA_lo hA_hi hB_lo hB_hi hp4_lo
  obtain ⟨w, hw_mem, hw_zero⟩ := intermediate_value_Icc' (by norm_num : (0.4207 : ℝ) ≤ 0.4240)
    hG_cont ⟨hG_hi.le, hG_lo.le⟩
  have hd_lo : (0.108 : ℝ) ^ 2 < nodeDisc w := by
    rw [nodeDisc]
    have h1 : nodeA ^ 2 < 1.067874 ^ 2 := by nlinarith
    have h2 : (nodeA - 2 * w) ^ 2 ≤ (1.067874 - 2 * 0.4207) ^ 2 := by
      nlinarith [hw_mem.1, hw_mem.2]
    linarith
  have hd_hi : nodeDisc w < (0.134 : ℝ) ^ 2 := by
    rw [nodeDisc]
    have h1 : (1.067869 : ℝ) ^ 2 < nodeA ^ 2 := by nlinarith
    have h2 : (1.067869 - 2 * 0.4240) ^ 2 ≤ (nodeA - 2 * w) ^ 2 := by
      nlinarith [hw_mem.1, hw_mem.2]
    linarith
  have hs_lo : (0.108 : ℝ) < Real.sqrt (nodeDisc w) := (Real.lt_sqrt (by norm_num)).mpr hd_lo
  have hs_hi : Real.sqrt (nodeDisc w) < 0.134 := (Real.sqrt_lt' (by norm_num)).mpr hd_hi
  set u := nodeUMinus w
  set v := nodeVMinus w
  have hu_lo : (0.5880 : ℝ) < u := by
    dsimp only [u, nodeUMinus, nodeVMinus]; linarith [hw_mem.1, hw_mem.2]
  have hu_hi : u < 0.5948 := by
    dsimp only [u, nodeUMinus, nodeVMinus]; linarith [hw_mem.1, hw_mem.2]
  have hv_lo : (0.5255 : ℝ) < v := by dsimp only [v, nodeVMinus]; linarith [hw_mem.1, hw_mem.2]
  have hv_hi : v < 0.5357 := by dsimp only [v, nodeVMinus]; linarith [hw_mem.1, hw_mem.2]
  set k₂ : ℝ := Real.sqrt (-2 * Real.log u)
  set k₃ : ℝ := Real.sqrt (-2 * Real.log v)
  set k₄ : ℝ := Real.sqrt (-2 * Real.log w)
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hw_pos : 0 < w := by linarith [hw_mem.1]
  have hk2_nn : 0 ≤ k₂ := Real.sqrt_nonneg _
  have hk3_nn : 0 ≤ k₃ := Real.sqrt_nonneg _
  have hk4_nn : 0 ≤ k₄ := Real.sqrt_nonneg _
  have hk2_sq : k₂ ^ 2 = -2 * Real.log u :=
    Real.sq_sqrt (by linarith [Real.log_nonpos hu_pos.le (by linarith : u ≤ 1)])
  have hk3_sq : k₃ ^ 2 = -2 * Real.log v :=
    Real.sq_sqrt (by linarith [Real.log_nonpos hv_pos.le (by linarith : v ≤ 1)])
  have hk4_sq : k₄ ^ 2 = -2 * Real.log w :=
    Real.sq_sqrt (by linarith [Real.log_nonpos hw_pos.le (by linarith [hw_mem.2] : w ≤ 1)])
  have heu : Real.exp (-k₂ ^ 2 / 2) = u := by
    rw [show -k₂ ^ 2 / 2 = Real.log u by linarith, Real.exp_log hu_pos]
  have hev : Real.exp (-k₃ ^ 2 / 2) = v := by
    rw [show -k₃ ^ 2 / 2 = Real.log v by linarith, Real.exp_log hv_pos]
  have hew : Real.exp (-k₄ ^ 2 / 2) = w := by
    rw [show -k₄ ^ 2 / 2 = Real.log w by linarith, Real.exp_log hw_pos]
  have hQ1 : nodeResidualQ k₂ k₃ k₄ 1 = 0 := by
    rw [nodeResidualQ_def, gaussApproxHalfStepSq_def]
    simp only [one_pow, mul_one, heu, hev, hew]
    dsimp only [u, nodeUMinus, nodeA]; ring
  have hQ2 : nodeResidualQ k₂ k₃ k₄ (Real.sqrt 2) = 0 := by
    rw [nodeResidualQ_sqrt_two_elimination hQ1, hev, hew]
    have hroot := (nodeVMinus_nodeVPlus_roots w (nodeDisc_pos_Icc hw_mem).le).2.1
    change 1 - (1 / 2 : ℝ) * (nodeA - (1 / 2 : ℝ) * (v + w)) ^ 2 -
        (1 / 4 : ℝ) * (v ^ 2 + w ^ 2) - gaussProb (Real.sqrt 2) ^ 2 = 0
    have hB : gaussProb (Real.sqrt 2) ^ 2 = 1 - nodeB / 4 := by rw [nodeB]; ring
    rw [hB]; linarith [hroot]
  have hQ4 : nodeResidualQ k₂ k₃ k₄ 2 = 0 := by
    rw [nodeResidualQ_def, gaussApproxHalfStepSq_def]
    have hpow4 (k : ℝ) : Real.exp (-k ^ 2 * (2 : ℝ) ^ 2 / 2) = Real.exp (-k ^ 2 / 2) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hpow4 k₂, hpow4 k₃, hpow4 k₄, heu, hev, hew]; exact hw_zero
  obtain ⟨hexp_half, ⟨hexp_inv8_lo, hexp_inv8_hi⟩, ⟨hexp_p43_lo, hexp_p43_hi⟩, hexp_s2_lo⟩ :=
    halfStep_exp_interval_bounds
  have hlt_of_exp : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      Real.exp (-b ^ 2 / 2) < Real.exp (-a ^ 2 / 2) → a < b := by
    intro a b ha hb h
    have hsq : a ^ 2 < b ^ 2 := by linarith [Real.exp_lt_exp.mp h]
    have habs := sq_lt_sq.mp hsq
    rwa [abs_of_nonneg ha, abs_of_nonneg hb] at habs
  have hp21_nn : 0 ≤ partitionKMax 2 1 :=
    zero_le_one.trans ((one_le_partitionKMin (by decide) (by decide : 1 ≤ 2)).trans
      (partitionKMin_lt_partitionKMax (by decide) le_rfl (by decide : 1 ≤ 2)).le)
  have hp43_nn : 0 ≤ partitionKMax 4 3 :=
    zero_le_one.trans ((one_le_partitionKMin (by decide) (by decide : 3 ≤ 4)).trans
      (partitionKMin_lt_partitionKMax (by decide) (by decide) (by decide : 3 ≤ 4)).le)
  refine ⟨k₂, k₃, k₄, ?_, ?_, ?_, ?_, ?_, ?_, hQ1, hQ2, hQ4⟩
  · exact hlt_of_exp zero_le_one hk2_nn (by rw [heu]; linarith)
  · exact hlt_of_exp hk2_nn hp21_nn (by rw [heu, partitionKMax_two_one_eq]; linarith)
  · rw [partitionKMin_four_three_eq]
    exact hlt_of_exp (inv_nonneg.mpr cos_pi_div_eight_pos.le) hk3_nn (by rw [hev]; linarith)
  · exact hlt_of_exp hk3_nn hp43_nn (by rw [hev]; linarith)
  · rw [partitionKMin_succ]
    exact hlt_of_exp hp43_nn hk4_nn (by rw [hew]; linarith [hw_mem.2])
  · rw [partitionKMax_self (by decide)]
    exact hlt_of_exp hk4_nn (Real.sqrt_nonneg 2) (by rw [hew]; linarith [hw_mem.1])

/-! ### Shared polar and $N$-square geometric helpers -/

/-- Polar action of planar rotation $R_\theta$. -/
theorem planarRotate_polar (θ r φ : ℝ) :
    planarRotate θ (r * Real.cos φ, r * Real.sin φ) =
      (r * Real.cos (φ + θ), r * Real.sin (φ + θ)) := by
  ext <;> simp only [planarRotate_def, Real.cos_add, Real.sin_add] <;> ring

/-- Every point $p \in \mathbb{R}^2$ admits a polar representation $(r\cos\varphi, r\sin\varphi)$
with $r \ge 0$ and $r^2 = p_1^2 + p_2^2$. -/
theorem exists_polar_rep (p : ℝ × ℝ) :
    ∃ r φ : ℝ, 0 ≤ r ∧ r ^ 2 = p.1 ^ 2 + p.2 ^ 2 ∧ p = (r * Real.cos φ, r * Real.sin φ) := by
  set r := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · refine ⟨0, 0, le_rfl, ?_, ?_⟩
    · rw [hr0]; exact hr_sq
    · have hp : p.1 ^ 2 + p.2 ^ 2 = 0 := by rw [← hr_sq, ← hr0]; norm_num
      have hx : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have hy : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      ext <;> simp [hx, hy]
  · have hcos_abs : |p.1 / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
      have hsq : p.1 ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg p.2]
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_pos hr_pos] at habs
    obtain ⟨hc1, hc2⟩ := abs_le.mp hcos_abs
    set φ₀ := Real.arccos (p.1 / r)
    have hcos_φ₀ : Real.cos φ₀ = p.1 / r := Real.cos_arccos hc1 hc2
    have hsin_φ₀ : Real.sin φ₀ = |p.2| / r := by
      rw [Real.sin_arccos, show 1 - (p.1 / r) ^ 2 = (p.2 / r) ^ 2 by
          field_simp [hr_pos.ne']; linarith [hr_sq],
        Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr_pos]
    by_cases hy : 0 ≤ p.2
    · refine ⟨r, φ₀, hr_nn, hr_sq, ?_⟩
      ext
      · dsimp only; rw [hcos_φ₀, mul_div_cancel₀ _ hr_pos.ne']
      · dsimp only; rw [hsin_φ₀, abs_of_nonneg hy, mul_div_cancel₀ _ hr_pos.ne']
    · push Not at hy
      refine ⟨r, -φ₀, hr_nn, hr_sq, ?_⟩
      ext
      · dsimp only; rw [Real.cos_neg, hcos_φ₀, mul_div_cancel₀ _ hr_pos.ne']
      · dsimp only
        rw [Real.sin_neg, hsin_φ₀, abs_of_neg hy, mul_neg, mul_div_cancel₀ _ hr_pos.ne', neg_neg]

/-- A rotated square vanishes for negative $t < 0$. -/
theorem rotatedSquare_eq_empty_of_neg {t : ℝ} (ht : t < 0) (θ : ℝ) :
    rotatedSquare θ t = ∅ := by
  ext p
  simp only [rotatedSquare_def, Set.mem_ofPred_eq, mem_integrationSquare_iff,
    Set.mem_empty_iff_false, iff_false]
  intro h; linarith [h.1.1, h.1.2]

/-- Exponential probability recovery from canonical logarithmic effective widths for $t > 0$. -/
theorem prob_eq_one_sub_exp_of_width {P w t : ℝ} (ht : 0 < t)
    (hP0 : 0 ≤ P) (hP1 : P < 1) (hw : w = Real.sqrt (-2 * Real.log (1 - P)) / |t|) :
    P = 1 - Real.exp (-w ^ 2 * t ^ 2 / 2) := by
  have h1 : 0 < 1 - P := sub_pos.mpr hP1
  have hlog : Real.log (1 - P) ≤ 0 := Real.log_nonpos h1.le (by linarith)
  have hsq : w ^ 2 * t ^ 2 / 2 = -Real.log (1 - P) := by
    rw [hw, div_pow, Real.sq_sqrt (by linarith), sq_abs, div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne')]
    ring
  rw [show -w ^ 2 * t ^ 2 / 2 = Real.log (1 - P) by linarith, Real.exp_log h1, sub_sub_cancel]

/-- Strict integral comparison via an open box inside the set difference $B \setminus A$. -/
theorem setIntegral_lt_of_openBox_subset_sdiff {A B : Set (ℝ × ℝ)}
    (hAB : A ⊆ B) (hA : MeasurableSet A) (hB : MeasurableSet B)
    {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂)
    (hBox : Set.Ioo x₁ x₂ ×ˢ Set.Ioo y₁ y₂ ⊆ B \ A) :
    (∫ p in A, gaussDensity2D p) < ∫ p in B, gaussDensity2D p := by
  have hsplit :
      (∫ p in B, gaussDensity2D p) =
        (∫ p in A, gaussDensity2D p) + ∫ p in B \ A, gaussDensity2D p := by
    have hB_eq : A ∪ (B \ A) = B := Set.union_sdiff_cancel hAB
    have h := setIntegral_union disjoint_sdiff_self_right (hB.diff hA)
      integrable_gaussDensity2D.integrableOn integrable_gaussDensity2D.integrableOn
    rwa [hB_eq] at h
  set U : Set (ℝ × ℝ) := Set.Ioo x₁ x₂ ×ˢ Set.Ioo y₁ y₂
  have hU_le : (∫ p in U, gaussDensity2D p) ≤ ∫ p in B \ A, gaussDensity2D p :=
    setIntegral_mono_set integrable_gaussDensity2D.integrableOn
      (Filter.Eventually.of_forall gaussDensity2D_nonneg) hBox.eventuallySubset
  have hU_pos : 0 < ∫ p in U, gaussDensity2D p := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall gaussDensity2D_nonneg) integrable_gaussDensity2D.integrableOn]
    have hsupp : Function.support gaussDensity2D ∩ U = U := by
      ext p; simp [(gaussDensity2D_pos p).ne']
    rw [hsupp, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hx)).ne'
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hy)).ne'
  linarith

end Papers.arxiv_2202_12394
