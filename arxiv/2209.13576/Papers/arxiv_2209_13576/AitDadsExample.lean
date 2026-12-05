module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Chaouchi, M. Kostić, D. Velinov,
   "Metrical almost periodicity: Levitan and Bebutov concepts", arXiv:2209.13576,
   https://arxiv.org/abs/2209.13576. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2209_13576.Defs
public import Papers.arxiv_2209_13576.SeriesExamples

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Example 2.12: The Ait Dads–Es-sebbar–Lhachimi Function

Formalization of Example 2.12 (`main.tex:511–542`) of B. Chaouchi, M. Kostić, and D. Velinov
(`arXiv:2209.13576v1`): Lipschitz continuity, compact-uniform convergence along `± 2^(l+1)`,
comparison with the Haraux–Souplet series, surjectivity onto `[0, ∞)`, Bebutov uniform
recurrence, and uniform Poisson `(1, c)`-stability of compositions `p ∘ φ`.

## Main declarations

- `aitDadsVarphi`, `aitDadsVarphi_one_pos`, `lipschitzWith_aitDadsVarphi`,
  `continuous_aitDadsVarphi`: Ait Dads–Es-sebbar–Lhachimi series and regularity.
- `tendstoUniformlyOn_aitDadsVarphi_add_two_pow`,
  `tendstoUniformlyOn_aitDadsVarphi_sub_two_pow`: compact-uniform limits along `± 2^(l+1)`.
- `harauxSouplet_le_aitDadsVarphi`, `range_aitDadsVarphi`: pointwise bound and range `[0, ∞)`.
- `aitDadsVarphi_bebutovUniformlyRecurrent`, `comp_aitDadsVarphi_isUniformlyPoissonCStable`,
  `sin_aitDadsVarphi_isUniformlyPoissonStable`: Bebutov recurrence and Poisson stability.

## Source correspondence

- `main.tex` lines 511–542.
-/

public section

namespace Papers.arxiv_2209_13576

open Filter Metric Set Topology
open scoped NNReal

section Helpers

private def euclidOne (s : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ s
private lemma euclidOne_apply (s : ℝ) (j : Fin 1) : euclidOne s j = s := rfl
private lemma norm_euclidOne (s : ℝ) : ‖euclidOne s‖ = |s| := by
  rw [EuclideanSpace.norm_eq]; simp [euclidOne, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma nat_add_one_le_pow (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    (n : ℝ) + 1 ≤ (b : ℝ) ^ (n + 1) := by
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  induction n with
  | zero => norm_num; linarith
  | succ m ih =>
    have hpos : (1 : ℝ) ≤ (b : ℝ) ^ (m + 1) := one_le_pow₀ (by linarith)
    push_cast; rw [pow_succ _ (m + 1)]; nlinarith

private lemma abs_sin_sq_sub_sin_sq_le (a b : ℝ) :
    |(Real.sin a) ^ 2 - (Real.sin b) ^ 2| ≤ |a - b| := by
  have hid : (Real.sin a) ^ 2 - (Real.sin b) ^ 2 = Real.sin (a - b) * Real.sin (a + b) := by
    rw [Real.sin_sub, Real.sin_add]
    have ha : (Real.cos a) ^ 2 = 1 - (Real.sin a) ^ 2 := Real.cos_sq' a
    have hb : (Real.cos b) ^ 2 = 1 - (Real.sin b) ^ 2 := Real.cos_sq' b
    nlinarith
  rw [hid, abs_mul]
  exact (mul_le_mul Real.abs_sin_le_abs (Real.abs_sin_le_one _) (abs_nonneg _)
    (abs_nonneg _)).trans_eq (mul_one _)

private lemma tsum_inv_two_pow_succ : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
  have h1 : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
    simp_rw [pow_succ', tsum_mul_left]
  rw [h1, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]; norm_num

end Helpers

/-! ### Example 2.12: Ait Dads–Es-sebbar–Lhachimi Function (`main.tex:511–542`) -/

section Example212

/-- `φ(t) = ∑_{k=1}^∞ sin²(π t / 2^k)` (`Example 2.12`, `main.tex:512–515`). -/
noncomputable def aitDadsVarphi (t : ℝ) : ℝ :=
  ∑' k : ℕ, (Real.sin (Real.pi * t / 2 ^ (k + 1))) ^ 2

theorem aitDadsVarphi_def : aitDadsVarphi =
    fun t : ℝ ↦ ∑' k : ℕ, (Real.sin (Real.pi * t / 2 ^ (k + 1))) ^ 2 := by rfl

@[simp] theorem aitDadsVarphi_apply (t : ℝ) :
    aitDadsVarphi t = ∑' k : ℕ, (Real.sin (Real.pi * t / 2 ^ (k + 1))) ^ 2 := by rfl

private lemma summable_aitDadsVarphi (t : ℝ) :
    Summable (fun k : ℕ ↦ (Real.sin (Real.pi * t / 2 ^ (k + 1))) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    (((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
      (1 / 4)).mul_left ((Real.pi * |t|) ^ 2))
  have hsin : |Real.sin (Real.pi * t / 2 ^ (k + 1))| ≤ Real.pi * |t| / 2 ^ (k + 1) := by
    refine Real.abs_sin_le_abs.trans_eq ?_
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 1))]
  have hsq : (Real.sin (Real.pi * t / 2 ^ (k + 1))) ^ 2 ≤ (Real.pi * |t| / 2 ^ (k + 1)) ^ 2 := by
    rw [← sq_abs (Real.sin _)]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (Real.pi * t / 2 ^ (k + 1)))]) hsin
  refine hsq.trans_eq ?_
  rw [div_pow, show ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * (4 : ℝ) ^ k by
    rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, pow_succ']; norm_num]
  rw [div_eq_mul_inv, mul_inv, ← inv_pow]; simp only [one_div]

theorem aitDadsVarphi_nonneg (t : ℝ) : 0 ≤ aitDadsVarphi t :=
  tsum_nonneg fun _ ↦ sq_nonneg _

theorem aitDadsVarphi_zero : aitDadsVarphi 0 = 0 := by simp [aitDadsVarphi_apply]

theorem one_le_aitDadsVarphi_one : 1 ≤ aitDadsVarphi 1 := by
  rw [aitDadsVarphi_apply]
  simpa [Real.sin_pi_div_two] using (summable_aitDadsVarphi 1).le_tsum 0 fun _ _ ↦ sq_nonneg _

theorem aitDadsVarphi_one_pos : 0 < aitDadsVarphi 1 := by linarith [one_le_aitDadsVarphi_one]

theorem lipschitzWith_aitDadsVarphi : LipschitzWith Real.pi.toNNReal aitDadsVarphi := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ Real.pi_nonneg, aitDadsVarphi_apply,
    aitDadsVarphi_apply, ← (summable_aitDadsVarphi x).tsum_sub (summable_aitDadsVarphi y)]
  have hterm : ∀ k : ℕ, |(Real.sin (Real.pi * x / 2 ^ (k + 1))) ^ 2 -
      (Real.sin (Real.pi * y / 2 ^ (k + 1))) ^ 2| ≤
      Real.pi * |x - y| * (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    refine (abs_sin_sq_sub_sin_sq_le _ _).trans_eq ?_
    rw [show Real.pi * x / 2 ^ (k + 1) - Real.pi * y / 2 ^ (k + 1) =
        Real.pi * (x - y) * (1 / 2 : ℝ) ^ (k + 1) by
          rw [← sub_div, ← mul_sub, div_eq_mul_inv, one_div, inv_pow],
      abs_mul, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1))]
  have hsum_maj : Summable (fun k : ℕ ↦ Real.pi * |x - y| * (1 / 2 : ℝ) ^ (k + 1)) := by
    have hs :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (1 / 2)).mul_left (Real.pi * |x - y|)
    exact hs.congr fun k ↦ by rw [pow_succ']
  have hsum_abs : Summable (fun k : ℕ ↦ |(Real.sin (Real.pi * x / 2 ^ (k + 1))) ^ 2 -
      (Real.sin (Real.pi * y / 2 ^ (k + 1))) ^ 2|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm hsum_maj
  have hsum_norm : Summable (fun k : ℕ ↦ ‖(Real.sin (Real.pi * x / 2 ^ (k + 1))) ^ 2 -
      (Real.sin (Real.pi * y / 2 ^ (k + 1))) ^ 2‖) := by
    simpa only [Real.norm_eq_abs] using hsum_abs
  have hle1 : |∑' k : ℕ, ((Real.sin (Real.pi * x / 2 ^ (k + 1))) ^ 2 -
      (Real.sin (Real.pi * y / 2 ^ (k + 1))) ^ 2)| ≤
      ∑' k : ℕ, |(Real.sin (Real.pi * x / 2 ^ (k + 1))) ^ 2 -
        (Real.sin (Real.pi * y / 2 ^ (k + 1))) ^ 2| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
  refine hle1.trans ((hsum_abs.tsum_le_tsum hterm hsum_maj).trans_eq ?_)
  rw [tsum_mul_left, tsum_inv_two_pow_succ, mul_one]

theorem continuous_aitDadsVarphi : Continuous aitDadsVarphi :=
  lipschitzWith_aitDadsVarphi.continuous

private lemma aitDads_shift_arg_eq (t s : ℝ) (k l : ℕ) :
    Real.pi * (t + s * (2 : ℝ) ^ (l + 1)) / 2 ^ (k + (l + 1) + 1) =
      Real.pi * t / 2 ^ (k + l + 2) + s * Real.pi / 2 ^ (k + 1) := by
  have h1 : (2 : ℝ) ^ (k + (l + 1) + 1) = 2 ^ (k + l + 2) := by ring_nf
  have h2 : (2 : ℝ) ^ (k + (l + 1) + 1) = 2 ^ (l + 1) * 2 ^ (k + 1) := by
    rw [← pow_add]; ring_nf
  rw [mul_add, add_div, h1]; congr 1; rw [← h1, h2]; field_simp

private lemma aitDads_head_sum_eq {s : ℝ} (hs : s = 1 ∨ s = -1) (t : ℝ) (l : ℕ) :
    ∑ k ∈ Finset.range (l + 1),
        (Real.sin (Real.pi * (t + s * (2 : ℝ) ^ (l + 1)) / 2 ^ (k + 1))) ^ 2 =
      ∑ k ∈ Finset.range (l + 1), (Real.sin (Real.pi * t / 2 ^ (k + 1))) ^ 2 := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k + 1 ≤ l + 1 := Finset.mem_range.mp hk
  have hpow : (2 : ℝ) ^ (l + 1) = (2 ^ (l - k) : ℕ) * 2 ^ (k + 1) := by
    push_cast; rw [← pow_add]; congr 1; omega
  rcases hs with rfl | rfl
  · have harg : Real.pi * (t + 1 * (2 : ℝ) ^ (l + 1)) / 2 ^ (k + 1) =
        Real.pi * t / 2 ^ (k + 1) + ((2 ^ (l - k) : ℕ) : ℝ) * Real.pi := by
      rw [one_mul, mul_add, add_div, hpow]; congr 1; field_simp
    rw [harg, Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq,
      one_pow, one_mul]
  · have harg : Real.pi * (t + (-1 : ℝ) * (2 : ℝ) ^ (l + 1)) / 2 ^ (k + 1) =
        Real.pi * t / 2 ^ (k + 1) + ((-((2 ^ (l - k) : ℕ) : ℤ) : ℤ) : ℝ) * Real.pi := by
      rw [mul_add, add_div, hpow]; push_cast; congr 1; field_simp
    rw [harg, Real.sin_add_int_mul_pi, mul_pow, zpow_neg, inv_pow, zpow_natCast, ← pow_mul,
      mul_comm _ 2, pow_mul, neg_one_sq, one_pow, inv_one, one_mul]

private lemma aitDads_tail_t_bound {R : ℝ} {t : ℝ} (ht : |t| ≤ R) (l : ℕ) :
    ∑' k : ℕ, (Real.sin (Real.pi * t / 2 ^ (k + l + 2))) ^ 2 ≤
      (Real.pi * R) ^ 2 * (1 / 2 : ℝ) ^ l := by
  have hs2 : Summable (fun k : ℕ ↦ (Real.sin (Real.pi * t / 2 ^ (k + l + 2))) ^ 2) :=
    ((summable_aitDadsVarphi t).comp_injective (add_left_injective (l + 1))).congr fun k ↦ by
      simp only [Function.comp_def]; ring_nf
  have hm_le : ∀ k : ℕ, (Real.sin (Real.pi * t / 2 ^ (k + l + 2))) ^ 2 ≤
      (Real.pi * R) ^ 2 * (1 / 2 : ℝ) ^ l * (1 / 4 : ℝ) ^ (k + 1) := fun k ↦ by
    have hsin : |Real.sin (Real.pi * t / 2 ^ (k + l + 2))| ≤ Real.pi * R / 2 ^ (k + l + 2) :=
      Real.abs_sin_le_abs.trans (by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos,
          abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + l + 2))]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht Real.pi_nonneg)
          (by positivity))
    have hsq : (Real.sin (Real.pi * t / 2 ^ (k + l + 2))) ^ 2 ≤
        (Real.pi * R / 2 ^ (k + l + 2)) ^ 2 := by
      rw [← sq_abs (Real.sin _)]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (Real.pi * t / 2 ^ (k + l + 2)))]) hsin
    have h4l : (1 / 4 : ℝ) ^ (l + 1) ≤ (1 / 2 : ℝ) ^ l :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ l)).trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num) l)
    refine hsq.trans ?_
    rw [div_pow, ← pow_mul, mul_comm (k + l + 2) 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
      show k + l + 2 = (k + 1) + (l + 1) by omega, pow_add, div_eq_mul_inv, mul_inv]
    have := mul_le_mul_of_nonneg_left h4l
      (by positivity : 0 ≤ (Real.pi * R) ^ 2 * (1 / 4 : ℝ) ^ (k + 1))
    simpa [one_div, mul_assoc, mul_left_comm, mul_comm] using this
  have hsm : Summable (fun k : ℕ ↦
      (Real.pi * R) ^ 2 * (1 / 2 : ℝ) ^ l * (1 / 4 : ℝ) ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).comp_injective
      Nat.succ_injective).mul_left _
  refine (hs2.tsum_le_tsum hm_le hsm).trans ?_
  rw [tsum_mul_left]
  have h14 : ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) * ∑' k : ℕ, (1 / 4 : ℝ) ^ k := by
    simp_rw [pow_succ', tsum_mul_left]
  rw [h14, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

private lemma aitDads_tail_one_bound {s : ℝ} (hs : s = 1 ∨ s = -1) {R : ℝ}
    {t : ℝ} (ht : |t| ≤ R) (l : ℕ) :
    |(∑' k : ℕ, (Real.sin (Real.pi * t / 2 ^ (k + l + 2) + s * Real.pi / 2 ^ (k + 1))) ^ 2) -
        aitDadsVarphi 1| ≤
      Real.pi * R * (1 / 2 : ℝ) ^ l := by
  have hs1 : Summable (fun k : ℕ ↦ (Real.sin (Real.pi * t / 2 ^ (k + l + 2) +
      s * Real.pi / 2 ^ (k + 1))) ^ 2) :=
    ((summable_aitDadsVarphi (t + s * (2 : ℝ) ^ (l + 1))).comp_injective
      (add_left_injective (l + 1))).congr fun k ↦ by
        simp only [Function.comp_def, aitDads_shift_arg_eq]
  have hone_eq : aitDadsVarphi 1 = ∑' k : ℕ, (Real.sin (s * Real.pi / 2 ^ (k + 1))) ^ 2 := by
    rw [aitDadsVarphi_apply]; refine tsum_congr fun k ↦ ?_
    rcases hs with rfl | rfl <;> simp [neg_div, Real.sin_neg]
  have hs_one : Summable (fun k : ℕ ↦ (Real.sin (s * Real.pi / 2 ^ (k + 1))) ^ 2) := by
    simpa [show ∀ k, (Real.sin (s * Real.pi / 2 ^ (k + 1))) ^ 2 =
      (Real.sin (Real.pi * 1 / 2 ^ (k + 1))) ^ 2 from fun k ↦ by
      rcases hs with rfl | rfl <;> simp [neg_div, Real.sin_neg]] using summable_aitDadsVarphi 1
  rw [hone_eq, ← hs1.tsum_sub hs_one]
  have hm_le : ∀ k : ℕ,
      |(Real.sin (Real.pi * t / 2 ^ (k + l + 2) + s * Real.pi / 2 ^ (k + 1))) ^ 2 -
        (Real.sin (s * Real.pi / 2 ^ (k + 1))) ^ 2| ≤
        Real.pi * R * (1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    refine (abs_sin_sq_sub_sin_sq_le _ _).trans ?_
    rw [add_sub_cancel_right, abs_div, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + l + 2)),
      show k + l + 2 = (k + 1) + (l + 1) by omega, pow_add, div_eq_mul_inv, mul_inv]
    have hhalf : (1 / 2 : ℝ) ^ (l + 1) ≤ (1 / 2 : ℝ) ^ l :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ l)
    have h1 : Real.pi * |t| * ((2 ^ (k + 1))⁻¹ * (2 ^ (l + 1))⁻¹) ≤
        Real.pi * R * (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (l + 1) := by
      simpa [one_div, inv_pow, mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht Real.pi_nonneg)
        (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ (k + 1) * (2 : ℝ)⁻¹ ^ (l + 1))
    have hR : 0 ≤ R := (abs_nonneg t).trans ht
    exact h1.trans (by simpa [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ Real.pi * R * (1 / 2 : ℝ) ^ (k + 1)))
  have hsm : Summable (fun k : ℕ ↦ Real.pi * R * (1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
      Nat.succ_injective).mul_left _
  have habs_sm : Summable (fun k : ℕ ↦
      |(Real.sin (Real.pi * t / 2 ^ (k + l + 2) + s * Real.pi / 2 ^ (k + 1))) ^ 2 -
        (Real.sin (s * Real.pi / 2 ^ (k + 1))) ^ 2|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hm_le hsm
  have hnorm_sm : Summable (fun k : ℕ ↦
      ‖(Real.sin (Real.pi * t / 2 ^ (k + l + 2) + s * Real.pi / 2 ^ (k + 1))) ^ 2 -
        (Real.sin (s * Real.pi / 2 ^ (k + 1))) ^ 2‖) := by
    simpa only [Real.norm_eq_abs] using habs_sm
  have hle1 : |∑' k : ℕ, ((Real.sin (Real.pi * t / 2 ^ (k + l + 2) +
        s * Real.pi / 2 ^ (k + 1))) ^ 2 - (Real.sin (s * Real.pi / 2 ^ (k + 1))) ^ 2)| ≤
      ∑' k : ℕ, |(Real.sin (Real.pi * t / 2 ^ (k + l + 2) + s * Real.pi / 2 ^ (k + 1))) ^ 2 -
        (Real.sin (s * Real.pi / 2 ^ (k + 1))) ^ 2| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sm
  refine hle1.trans ((habs_sm.tsum_le_tsum hm_le hsm).trans_eq ?_)
  rw [tsum_mul_left, tsum_inv_two_pow_succ, mul_one]

private lemma aitDads_shift_bound {s : ℝ} (hs : s = 1 ∨ s = -1) {R : ℝ}
    {t : ℝ} (ht : |t| ≤ R) (l : ℕ) :
    |aitDadsVarphi (t + s * (2 : ℝ) ^ (l + 1)) - (aitDadsVarphi t + aitDadsVarphi 1)| ≤
      ((Real.pi * R) ^ 2 + Real.pi * R + 1) * (1 / 2 : ℝ) ^ l := by
  have hsplit_shift : aitDadsVarphi (t + s * (2 : ℝ) ^ (l + 1)) =
      (∑ k ∈ Finset.range (l + 1), (Real.sin (Real.pi * t / 2 ^ (k + 1))) ^ 2) +
        ∑' k : ℕ, (Real.sin (Real.pi * t / 2 ^ (k + l + 2) + s * Real.pi / 2 ^ (k + 1))) ^ 2 := by
    rw [aitDadsVarphi_apply,
      ← (summable_aitDadsVarphi (t + s * (2 : ℝ) ^ (l + 1))).sum_add_tsum_nat_add (l + 1),
      aitDads_head_sum_eq hs t l]
    exact congrArg _ (tsum_congr fun k ↦ by rw [aitDads_shift_arg_eq])
  have hsplit_t : aitDadsVarphi t =
      (∑ k ∈ Finset.range (l + 1), (Real.sin (Real.pi * t / 2 ^ (k + 1))) ^ 2) +
        ∑' k : ℕ, (Real.sin (Real.pi * t / 2 ^ (k + l + 2))) ^ 2 := by
    rw [aitDadsVarphi_apply, ← (summable_aitDadsVarphi t).sum_add_tsum_nat_add (l + 1)]
    exact congrArg _ (tsum_congr fun k ↦ by ring_nf)
  rw [hsplit_shift, hsplit_t]
  have hdiff_eq :
      (∑ k ∈ Finset.range (l + 1), (Real.sin (Real.pi * t / 2 ^ (k + 1))) ^ 2 +
        ∑' k : ℕ, (Real.sin (Real.pi * t / 2 ^ (k + l + 2) + s * Real.pi / 2 ^ (k + 1))) ^ 2) -
      (∑ k ∈ Finset.range (l + 1), (Real.sin (Real.pi * t / 2 ^ (k + 1))) ^ 2 +
        ∑' k : ℕ, (Real.sin (Real.pi * t / 2 ^ (k + l + 2))) ^ 2 + aitDadsVarphi 1) =
      ((∑' k : ℕ, (Real.sin (Real.pi * t / 2 ^ (k + l + 2) + s * Real.pi / 2 ^ (k + 1))) ^ 2) -
        aitDadsVarphi 1) -
      ∑' k : ℕ, (Real.sin (Real.pi * t / 2 ^ (k + l + 2))) ^ 2 := by ring
  rw [hdiff_eq]
  have ht1 := aitDads_tail_one_bound hs ht l
  have ht2 := aitDads_tail_t_bound ht l
  have hnn : |∑' k : ℕ, (Real.sin (Real.pi * t / 2 ^ (k + l + 2))) ^ 2| =
      ∑' k : ℕ, (Real.sin (Real.pi * t / 2 ^ (k + l + 2))) ^ 2 :=
    abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)
  have h12 : (Real.pi * R) ^ 2 * (1 / 2 : ℝ) ^ l + Real.pi * R * (1 / 2 : ℝ) ^ l ≤
      ((Real.pi * R) ^ 2 + Real.pi * R + 1) * (1 / 2 : ℝ) ^ l := by
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) l]
  linarith [abs_sub ((∑' k : ℕ, (Real.sin (Real.pi * t / 2 ^ (k + l + 2) +
      s * Real.pi / 2 ^ (k + 1))) ^ 2) - aitDadsVarphi 1)
    (∑' k : ℕ, (Real.sin (Real.pi * t / 2 ^ (k + l + 2))) ^ 2)]

private lemma aitDads_tendsto_shift (s : ℝ) (hs : s = 1 ∨ s = -1) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun l t ↦ aitDadsVarphi (t + s * (2 : ℝ) ^ (l + 1)))
      (fun t ↦ aitDadsVarphi t + aitDadsVarphi 1) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  rcases hK.isBounded.subset_closedBall 0 with ⟨R₀, hR₀⟩
  let R : ℝ := max R₀ 0
  let C : ℝ := (Real.pi * R) ^ 2 + Real.pi * R + 1
  have hC_pos : 0 < C := by positivity
  rcases eventually_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).eventually
        (gt_mem_nhds (div_pos hε hC_pos))) with ⟨l₀, hl₀⟩
  filter_upwards [Ici_mem_atTop l₀] with l hl t ht
  have htR : |t| ≤ R := (mem_closedBall_zero_iff.mp (hR₀ ht)).trans (le_max_left _ _)
  rw [dist_comm, Real.dist_eq]
  have hC_lt : C * (1 / 2 : ℝ) ^ l < ε :=
    (mul_lt_mul_of_pos_left (hl₀ l hl) hC_pos).trans_eq (mul_div_cancel₀ ε hC_pos.ne')
  exact (aitDads_shift_bound hs htR l).trans_lt hC_lt

theorem tendstoUniformlyOn_aitDadsVarphi_add_two_pow {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun l t ↦ aitDadsVarphi (t + (2 : ℝ) ^ (l + 1)))
      (fun t ↦ aitDadsVarphi t + aitDadsVarphi 1) atTop K := by
  simpa using aitDads_tendsto_shift 1 (Or.inl rfl) hK

theorem tendstoUniformlyOn_aitDadsVarphi_sub_two_pow {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun l t ↦ aitDadsVarphi (t - (2 : ℝ) ^ (l + 1)))
      (fun t ↦ aitDadsVarphi t + aitDadsVarphi 1) atTop K := by
  simpa [sub_eq_add_neg] using aitDads_tendsto_shift (-1) (Or.inr rfl) hK

theorem harauxSouplet_le_aitDadsVarphi (t : ℝ) :
    harauxSoupletFun (Real.pi * t) ≤ aitDadsVarphi t := by
  rw [harauxSoupletFun_apply, aitDadsVarphi_apply]
  have hhs : Summable (fun m : ℕ ↦
      (1 / ((m : ℝ) + 1)) * (Real.sin (Real.pi * t / 2 ^ (m + 1))) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by
      have hc : (1 / ((m : ℝ) + 1)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq (one_mul _))
      (summable_aitDadsVarphi t)
  refine hhs.tsum_le_tsum (fun m ↦ ?_) (summable_aitDadsVarphi t)
  have hc : (1 / ((m : ℝ) + 1)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq (one_mul _)

theorem range_aitDadsVarphi : Set.range aitDadsVarphi = Set.Ici 0 := by
  ext y; refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨t, rfl⟩; exact aitDadsVarphi_nonneg t
  · obtain ⟨M, hM⟩ := exists_nat_gt (4 / 3 * y)
    let T : ℝ := (2 : ℝ) ^ M / 3
    have hT_ge : y ≤ aitDadsVarphi T := by
      have hterm : ∀ k ∈ Finset.range M,
          (3 / 4 : ℝ) = Real.sin (Real.pi * T / 2 ^ (k + 1)) ^ 2 := fun k hk ↦ by
        have hk_lt : k < M := Finset.mem_range.mp hk
        let m : ℕ := 2 ^ (M - (k + 1))
        have hcop : Nat.Coprime m 3 := Nat.Coprime.pow_left _ (by decide)
        have hm_mod : m % 3 = 1 ∨ m % 3 = 2 := by
          have hnd : ¬ 3 ∣ m := fun hd ↦ by have := Nat.dvd_gcd hd (dvd_refl 3); omega
          omega
        have hdiv : Real.pi * T / 2 ^ (k + 1) =
            Real.pi * ((m % 3 : ℕ) : ℝ) / 3 + ((m / 3 : ℕ) : ℝ) * Real.pi := by
          have hm_r : (m : ℝ) = (2 : ℝ) ^ M / 2 ^ (k + 1) := by
            dsimp [m]; push_cast
            rw [eq_div_iff (by positivity : (2 : ℝ) ^ (k + 1) ≠ 0), ← pow_add,
              Nat.sub_add_cancel (Nat.succ_le_of_lt hk_lt)]
          have hm_div : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
          have hcast : (m : ℝ) = 3 * ((m / 3 : ℕ) : ℝ) + ((m % 3 : ℕ) : ℝ) := by
            exact_mod_cast hm_div
          have hT_div : Real.pi * T / 2 ^ (k + 1) = (m : ℝ) * Real.pi / 3 := by
            dsimp [T]; rw [hm_r]; ring
          rw [hT_div, hcast]; ring
        rw [hdiv, Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq,
          one_pow, one_mul]
        rcases hm_mod with h1 | h2
        · rw [h1, Nat.cast_one, mul_one, Real.sq_sin_pi_div_three]
        · rw [h2, Nat.cast_ofNat, show Real.pi * 2 / 3 = Real.pi - Real.pi / 3 by ring,
            Real.sin_pi_sub, Real.sq_sin_pi_div_three]
      have hsum : (3 / 4 : ℝ) * (M : ℝ) =
          ∑ k ∈ Finset.range M, Real.sin (Real.pi * T / 2 ^ (k + 1)) ^ 2 := by
        rw [← Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have htsum := (summable_aitDadsVarphi T).sum_le_tsum (Finset.range M) fun _ _ ↦ sq_nonneg _
      rw [← aitDadsVarphi_apply, ← hsum] at htsum; linarith
    have hiv := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ T)
      continuous_aitDadsVarphi.continuousOn ⟨aitDadsVarphi_zero.le.trans hy, hT_ge⟩
    rcases hiv with ⟨t, _, rfl⟩; exact ⟨t, rfl⟩

theorem aitDadsVarphi_bebutovUniformlyRecurrent :
    IsBebutovUniformlyRecurrent (univ : Set (EuclideanSpace ℝ (Fin 1)))
      {t : EuclideanSpace ℝ (Fin 1) | ∃ l : ℕ, t 0 = (2 : ℝ) ^ (l + 1)} id (fun _ _ _ ↦ 1)
      ({univ} : Set (Set PUnit)) {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.2 = q.1 + aitDadsVarphi 1}
      (fun K _ ↦ supContinuousPseudometric univ K)
      (fun (t : EuclideanSpace ℝ (Fin 1)) (_ : PUnit) ↦ aitDadsVarphi (t 0)) := by
  refine isBebutovUniformlyRecurrent_iff.mpr fun B hB K hK ↦ ?_; subst hB
  let τ : ℕ → EuclideanSpace ℝ (Fin 1) := fun l ↦ euclidOne ((2 : ℝ) ^ (l + 1))
  have hnorm : Tendsto (fun l ↦ ‖τ l‖) atTop atTop := by
    refine tendsto_atTop_mono (fun l ↦ ?_) tendsto_natCast_atTop_atTop
    rw [norm_euclidOne, abs_of_pos (by positivity)]
    have hle : (l : ℝ) + 1 ≤ (2 : ℝ) ^ (l + 1) := by
      simpa using nat_add_one_le_pow 2 (by norm_num) l
    linarith
  have _ : CompactSpace ↥(K ∩ univ) :=
    isCompact_iff_compactSpace.mp (hK.isCompact.inter_right isClosed_univ)
  have hmem : ∀ l, ∀ _x ∈ (univ : Set PUnit),
      weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
        (fun t ↦ aitDadsVarphi ((t + τ l) 0)) (fun t ↦ aitDadsVarphi (t 0) + aitDadsVarphi 1) ∈
        (supContinuousPseudometric univ K).carrier := fun l _ _ ↦
    mem_supContinuousPseudometric_of_compact.mpr (by
      have heq : weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
          (fun t ↦ aitDadsVarphi ((t + τ l) 0))
          (fun t ↦ aitDadsVarphi (t 0) + aitDadsVarphi 1) =
          fun t ↦ ‖aitDadsVarphi ((t.1 + τ l) 0) -
            (aitDadsVarphi (t.1 0) + aitDadsVarphi 1)‖₊ := by ext; simp
      rw [heq]
      exact continuous_nnNorm.comp ((continuous_aitDadsVarphi.comp
        ((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.add continuous_const))).sub
        ((continuous_aitDadsVarphi.comp ((PiLp.continuous_apply 2 _ 0).comp
          continuous_subtype_val)).add continuous_const)))
  refine ⟨τ, fun l ↦ ⟨l, rfl⟩, hnorm, fun t _ ↦ aitDadsVarphi (t 0) + aitDadsVarphi 1,
    bebutovConvergesOn_iff.mpr ⟨fun _ t _ _ _ ↦ by
      rw [mem_relImage_iff]; exact ⟨aitDadsVarphi_nonneg (t 0), rfl⟩, hmem,
      tendsto_supPseudonormOn_zero_iff.mpr fun ε hε ↦ ?_⟩⟩
  have hK₀ : IsCompact ((fun t : EuclideanSpace ℝ (Fin 1) ↦ t 0) '' K) :=
    hK.isCompact.image (PiLp.continuous_apply 2 _ 0)
  rcases eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_aitDadsVarphi_add_two_pow hK₀) (ε / 2) (half_pos hε)) with ⟨l₀, hl₀⟩
  refine ⟨l₀, fun l hl x hx ↦ ((pseudonorm_supBoundedPseudometric_le_iff (hmem l x hx)
    (half_pos hε).le).mpr fun t ↦ ?_).trans_lt (half_lt_self hε)⟩
  have hd := hl₀ l hl (t.1 0) ⟨t.1, t.2.1, rfl⟩
  simpa [weightedPhiDiff_apply, τ, PiLp.add_apply, euclidOne_apply, Real.dist_eq, abs_sub_comm]
    using hd.le

theorem comp_aitDadsVarphi_isUniformlyPoissonCStable {c : ℂ} {p : ℝ → ℂ} (hp_cont : Continuous p)
    (hp_per : ∀ t : ℝ, p (t + aitDadsVarphi 1) = c * p t) :
    (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn
      (fun l t ↦ p (aitDadsVarphi (t + (2 : ℝ) ^ (l + 1))))
      (fun t ↦ c * p (aitDadsVarphi t)) atTop K) ∧
    IsUniformlyPoissonCStable univ c
      (fun t : EuclideanSpace ℝ (Fin 1) ↦ p (aitDadsVarphi (t 0))) := by
  have hunif : ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn
      (fun l t ↦ p (aitDadsVarphi (t + (2 : ℝ) ^ (l + 1))))
      (fun t ↦ c * p (aitDadsVarphi t)) atTop K := fun K hK ↦ by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact Eventually.of_forall fun _ _ h ↦ False.elim h
    have hlim_img : IsCompact ((fun t ↦ aitDadsVarphi t + aitDadsVarphi 1) '' K) :=
      hK.image (continuous_aitDadsVarphi.add continuous_const)
    rcases hlim_img.isBounded.subset_closedBall 0 with ⟨a₀, ha₀⟩
    let a : ℝ := max a₀ 0 + 1
    rcases Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := -a) (b := a)).uniformContinuousOn_of_continuous hp_cont.continuousOn)
      ε hε with ⟨δ, hδ, hp_uc⟩
    rcases eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_aitDadsVarphi_add_two_pow hK) (min 1 δ) (lt_min zero_lt_one hδ))
      with ⟨l₀, hl₀⟩
    refine eventually_atTop.mpr ⟨l₀, fun l hl t ht ↦ ?_⟩
    have hdiff := hl₀ l hl t ht
    have h1 : |aitDadsVarphi t + aitDadsVarphi 1| ≤ a₀ :=
      mem_closedBall_zero_iff.mp (ha₀ ⟨t, ht, rfl⟩)
    have h1' : -(max a₀ 0) ≤ aitDadsVarphi t + aitDadsVarphi 1 ∧
        aitDadsVarphi t + aitDadsVarphi 1 ≤ max a₀ 0 :=
      abs_le.mp (h1.trans (le_max_left a₀ 0))
    have hmem1 : aitDadsVarphi t + aitDadsVarphi 1 ∈ Icc (-a) a :=
      ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
    have hd1 :
        |aitDadsVarphi t + aitDadsVarphi 1 - aitDadsVarphi (t + (2 : ℝ) ^ (l + 1))| < 1 := by
      rw [Real.dist_eq] at hdiff
      exact hdiff.trans_le (min_le_left _ _)
    have hd1' := abs_le.mp hd1.le
    have hmem2 : aitDadsVarphi (t + (2 : ℝ) ^ (l + 1)) ∈ Icc (-a) a :=
      ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
    have hdist_lt :
        dist (aitDadsVarphi t + aitDadsVarphi 1) (aitDadsVarphi (t + (2 : ℝ) ^ (l + 1))) < δ :=
      hdiff.trans_le (min_le_right _ _)
    have hres := hp_uc _ hmem1 _ hmem2 hdist_lt
    rwa [hp_per (aitDadsVarphi t)] at hres
  refine ⟨hunif, isUniformlyPoissonCStable_iff.mpr ⟨hp_cont.comp
    (continuous_aitDadsVarphi.comp (PiLp.continuous_apply 2 _ 0)), fun K hK _ ↦ ?_⟩⟩
  let τ : ℕ → EuclideanSpace ℝ (Fin 1) := fun l ↦ euclidOne ((2 : ℝ) ^ (l + 1))
  have hnorm : Tendsto (fun l ↦ ‖τ l‖) atTop atTop :=
    tendsto_atTop_mono (fun l ↦ by
      rw [norm_euclidOne, abs_of_pos (by positivity)]
      have hle : (l : ℝ) + 1 ≤ (2 : ℝ) ^ (l + 1) := by
        simpa using nat_add_one_le_pow 2 (by norm_num) l
      linarith)
      tendsto_natCast_atTop_atTop
  refine ⟨τ, fun _ ↦ trivial, hnorm, fun ε hε ↦ ?_⟩
  rcases eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (hunif ((fun t : EuclideanSpace ℝ (Fin 1) ↦ t 0) '' K)
      (hK.image (PiLp.continuous_apply 2 _ 0))) ε hε) with ⟨l₀, hl₀⟩
  exact ⟨l₀, fun l hl t ht ↦ by
    simpa [τ, PiLp.add_apply, euclidOne_apply, dist_eq_norm, norm_sub_rev] using
      (hl₀ l hl (t 0) ⟨t, ht, rfl⟩).le⟩

theorem sin_aitDadsVarphi_isUniformlyPoissonStable :
    IsUniformlyPoissonStable (fun t : EuclideanSpace ℝ (Fin 1) ↦
      ((Real.sin (2 * Real.pi * aitDadsVarphi (t 0) / aitDadsVarphi 1) : ℝ) : ℂ)) := by
  let p : ℝ → ℂ := fun u ↦ ((Real.sin (2 * Real.pi * u / aitDadsVarphi 1) : ℝ) : ℂ)
  have hpos : aitDadsVarphi 1 ≠ 0 := by linarith [one_le_aitDadsVarphi_one]
  have hper : ∀ u : ℝ, p (u + aitDadsVarphi 1) = (1 : ℂ) * p u := fun u ↦ by
    dsimp [p]; rw [one_mul]
    have harg : 2 * Real.pi * (u + aitDadsVarphi 1) / aitDadsVarphi 1 =
        2 * Real.pi * u / aitDadsVarphi 1 + 2 * Real.pi := by field_simp [hpos]
    rw [harg, Real.sin_add_two_pi]
  have hp_cont : Continuous p :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp (by fun_prop))
  exact isUniformlyPoissonCStable_univ_one_iff.mp
    (comp_aitDadsVarphi_isUniformlyPoissonCStable (p := p) hp_cont hper).2

end Example212
end Papers.arxiv_2209_13576
